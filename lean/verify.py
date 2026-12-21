"""Build the audited theorem from a new project cache using pinned local tools."""

import argparse
from concurrent import futures
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import time

ROOTS = ("ReleaseAudit", "KernelAudit", "Audit", "NativeAudit")
LEAN_VERSION = "version 4.35.0,"
MATHLIB_REVISION = "56a005855ea17e0b0958f73ec801ae140b0a1679"
ALLOWED_AXIOMS = frozenset(("propext", "Classical.choice", "Quot.sound"))
REQUIRED_AXIOM_REPORTS = {
    "TP144.candidates_distinct", "TP144.iso_iff", "TP144.classify_iff",
    "TotalProduct.estimates_all", "TotalProduct.global_sharp",
    "TotalProduct.score_le_Cstar", "TotalProduct.least_score_bound",
    "TotalProduct.unique_max_of_sharp", "TotalProduct.attained",
    "spin_computation", "rot_computation", "TP144.Rot.uniformGridSum8_checked",
    "TP144.Rot.uniformGridSum10_checked", "TP144.Rot.uniformGridSum12_checked",
    "TP144.Rot.rotationGridChecksNative", "TP144.Qu.tetraHalfLoad_through_960",
    "TP144.Rot.Symmetric.symmetric_check_native",
}
DISALLOWED = re.compile(
    r"\b(?:native_decide|sorry|admit|sorryAx)\b|\bdecide\s+\+native\b|"
    r"^\s*(?:(?:private|protected|noncomputable)\s+)*(?:axiom|unsafe)\s+", re.M
)
AXIOM_REPORT = re.compile(
    r"^'(.+?)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)\s*$",
    re.M,
)


def utc():
    return datetime.now(timezone.utc).isoformat()


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def record(path, report):
    path.write_text(json.dumps(report, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")


def graph():
    dependencies, sources, audit_counts = {}, {}, {}
    visiting = set()

    def visit(name):
        if name in visiting:
            raise RuntimeError(f"Import cycle at {name}")
        if name in dependencies:
            return
        visiting.add(name)
        path = Path(name + ".lean")
        original = path.read_bytes()
        sources[name] = hashlib.sha256(original).hexdigest()
        body = original.decode("utf-8-sig")
        if match := DISALLOWED.search(body):
            line = body.count("\n", 0, match.start()) + 1
            raise RuntimeError(f"Disallowed source at {path}:{line}: {match.group().strip()}")
        audit_counts[name] = len(re.findall(r"^\s*#print\s+axioms\s+", body, re.M))
        dependencies[name] = [
            m for m in re.findall(r"^import\s+([\w.]+)", body, re.M)
            if m.split(".")[0] not in {"Mathlib", "Std", "Lean", "Init"}
        ]
        for dep in dependencies[name]:
            visit(dep)
        visiting.remove(name)

    for root in ROOTS:
        visit(root)
    for path in sorted(Path().glob("*.lean")):
        visit(path.stem)
    return dependencies, sources, audit_counts


def statement_block(output, first_axiom_report):
    pattern = rf"^'{re.escape(first_axiom_report)}' "
    return re.split(pattern, output, maxsplit=1, flags=re.M)[0]


def read_axiom_reports(output):
    return {
        theorem: sorted(parts.strip() for parts in axioms.split(",") if parts.strip())
        for theorem, axioms in AXIOM_REPORT.findall(output)
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", type=Path, required=True)
    parser.add_argument("--packages", type=Path, required=True)
    parser.add_argument("--jobs", type=int, default=6)
    parser.add_argument("--id", default=datetime.now().strftime("%Y%m%d-%H%M%S"))
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    if not re.fullmatch(r"[a-zA-Z0-9_-]+", args.id):
        parser.error("invalid run ID")

    lean, packages = args.lean.resolve(), args.packages.resolve()
    os.chdir(Path(__file__).resolve().parent)
    t0, started = time.perf_counter(), utc()
    deps, sources, audit_counts = graph()
    baseline = Path("records/baseline")
    release_baseline = (baseline / "ReleaseAudit.log").read_text(encoding="utf-8")
    signature_baseline = (baseline / "KernelSignatures.log").read_text(encoding="utf-8")
    release_axioms = set(read_axiom_reports(release_baseline)["TotalProduct.global_sharp"])
    old_native_axioms = release_axioms - ALLOWED_AXIOMS
    if len(old_native_axioms) != 6:
        raise RuntimeError("The release audit must record the six original dependencies")
    definition_hashes = json.loads((baseline / "definition-hashes.json").read_text(encoding="utf-8"))
    if any(digest(Path(p)) != expected for p, expected in definition_hashes.items()):
        raise RuntimeError("A source file recording the original definitions or conclusions changed")

    build, logs = Path(".verify") / args.id, Path("records") / args.id
    if build.exists() or logs.exists():
        raise RuntimeError(f"Choose a new run ID for an empty project cache: {args.id}")

    external = [p / ".lake/build/lib/lean" for p in sorted(packages.iterdir()) if p.is_dir()]
    external = [p.resolve() for p in external if p.is_dir()]
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(build.resolve()), *map(str, external)]),
               LEAN_NUM_THREADS="2")
    version = subprocess.check_output([lean, "--version"], env=env, text=True).strip()
    revision = subprocess.check_output(
        ["git", "-C", packages / "mathlib", "rev-parse", "HEAD"], text=True
    ).strip()
    if revision != MATHLIB_REVISION or LEAN_VERSION not in version:
        raise RuntimeError("Check the pinned Lean and mathlib versions")

    build.mkdir(parents=True, exist_ok=False)
    logs.mkdir(parents=True, exist_ok=False)
    print(version, revision, len(deps), "modules", flush=True)

    def work(name):
        start = time.perf_counter()
        cmd = [str(lean), "-o", str(build / (name + ".olean")), name + ".lean"]
        result = subprocess.run(cmd, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        output = result.stdout.decode("utf-8", errors="replace").replace("\r\n", "\n")
        (logs / (name + ".log")).write_text(output, encoding="utf-8")
        reports = read_axiom_reports(output)
        unapproved = sorted({a for axioms in reports.values() for a in axioms} - ALLOWED_AXIOMS)
        report_count = len(AXIOM_REPORT.findall(output))
        ok = (result.returncode == 0 and "sorryAx" not in output and "declaration uses" not in output
              and not unapproved and report_count == audit_counts[name])
        return dict(ok=ok, returncode=result.returncode, seconds=round(time.perf_counter() - start, 3),
                    start_offset=round(start - t0, 3), command=cmd, source_sha256=sources[name],
                    imports=deps[name], warnings=output.count("warning:"), axioms=reports,
                    unexpected_axioms=unapproved, expected_report_count=audit_counts[name],
                    actual_report_count=report_count)

    done, running, ready = {}, {}, set(deps)
    with futures.ThreadPoolExecutor(max_workers=args.jobs) as pool:
        while running or ready:
            available = sorted(
                (m for m in ready if all(n in done and done[n]["ok"] for n in deps[m])),
                key=lambda m: (m not in ("Model", "Sparse", "Regular", "Witness", "Polar"), m)
            )
            for name in available[:args.jobs - len(running)]:
                running[pool.submit(work, name)] = name
                ready.remove(name)
            if not running:
                break
            completed, _ = futures.wait(running, return_when=futures.FIRST_COMPLETED)
            for task in completed:
                name = running.pop(task)
                done[name] = stats = task.result()
                print(round(time.perf_counter() - t0, 2), name, stats["seconds"],
                      "OK" if stats["ok"] else "FAILED", flush=True)

    bad = [m for m in deps if digest(Path(m + ".lean")) != sources[m] or not done.get(m, {}).get("ok")]
    missing_reports = REQUIRED_AXIOM_REPORTS - done.get("KernelAudit", {}).get("axioms", {}).keys()
    release_log = logs / "ReleaseAudit.log"
    kernel_log = logs / "KernelAudit.log"
    statements_match = release_log.exists() and (
        statement_block(release_log.read_text(encoding="utf-8"), "TP144.iso_iff")
        == statement_block(release_baseline, "TP144.iso_iff")
    )
    kernel_signatures_match = kernel_log.exists() and (
        statement_block(kernel_log.read_text(encoding="utf-8"), "TP144.candidates_distinct")
        == signature_baseline
    )
    definitions_match = all(digest(Path(p)) == expected for p, expected in definition_hashes.items())
    ok = not bad and not missing_reports and statements_match and kernel_signatures_match and definitions_match
    report = dict(
        ok=ok, started=started, finished=utc(), wall_seconds=round(time.perf_counter() - t0, 3),
        lean=version, mathlib_commit=revision, workers=args.jobs, lean_path=env["LEAN_PATH"],
        roots=ROOTS, cache=str(build), failed_blocked_or_changed=bad,
        missing_axiom_reports=sorted(missing_reports), original_signatures_and_definitions_match=statements_match,
        kernel_audit_signatures_match=kernel_signatures_match,
        original_source_hashes_match=definitions_match, allowed_axioms=sorted(ALLOWED_AXIOMS),
        released_global_sharp_native_axioms=sorted(old_native_axioms),
        warnings=sum(stats["warnings"] for stats in done.values()), modules=done
    )
    record(logs / "build.json", report)
    print("Recorded", logs, report["wall_seconds"], "seconds", "issues", bad, flush=True)
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())

