"""Generate exact integer data for the Lean certificate checks.

The build verifies the data with Lean. This generator is only needed when
regenerating the checked-in numerals.
"""

import math
from functools import cache
from itertools import product
from pathlib import Path

HERE = Path(__file__).resolve().parent


def array_literal(values, width=8):
    rows = [values[i:i + width] for i in range(0, len(values), width)]
    return "#[\n" + ",\n".join("  " + ", ".join(map(str, row)) for row in rows) + "\n]"


def rows_literal(values, width, display_width=8):
    rows = [array_literal(values[i:i + width], display_width)
            for i in range(0, len(values), width)]
    return "#[\n" + ",\n".join("  " + row.replace("\n", "\n  ") for row in rows) + "\n]"


def write_module(name, lines):
    path = HERE / f"{name}.lean"
    content = "\n".join(lines) + "\n"
    if not path.exists() or path.read_text(encoding="utf-8") != content:
        path.write_text(content, encoding="utf-8")


def arithmetic_data():
    facts = [math.factorial(n) for n in range(448)]
    odds = [1]
    for n in range(447):
        odds.append((2 * n + 1) * odds[-1])
    write_module("KernelFactorialData", [
        "/-! Exact input arrays. The equalities to the arithmetic definitions are checked separately. -/",
        "namespace TotalProduct.KernelArithmetic",
        f"def factorialData : Array (Array Nat) := {rows_literal(facts, 16, 2)}",
        f"def oddData : Array (Array Nat) := {rows_literal(odds, 16, 2)}",
        "end TotalProduct.KernelArithmetic",
    ])


def rotation_tables():
    width = 25
    tables = [[1] * (width ** 2)]
    terms = [(2, 0, 0, 1), (0, 2, 0, 1), (0, 0, 2, 1),
             (1, 1, 0, -2), (1, 0, 1, -2), (0, 1, 1, -2)]
    for q in range(1, 13):
        previous = tables[-1]
        current = []
        for offset in range(width ** 2):
            i, j = offset % width, offset // width
            k = max(0, 2 * q - i - j)
            current.append(sum(
                coefficient * previous[i - x + width * (j - y)]
                for x, y, z, coefficient in terms if i >= x and j >= y and k >= z
            ))
        tables.append(current)
    return tables


def triples(n):
    return [(a, b, n - a - b) for a in range(n + 1) for b in range(n - a + 1)]


def rotation_weight(a, b, c, x, y, z):
    r, s, t = 2 * (a + x + y), 2 * (b + y + z), 2 * (c + z + x)
    fact = math.factorial
    r0, s0, t0 = fact(r), fact(s), fact(t)
    r1, s1, t1 = fact(max(r - 1, 0)), fact(max(s - 1, 0)), fact(max(t - 1, 0))
    return (3 * r0 * s0 * t0
            - 2 * (2 * a * r1 * s0 * t0 + 2 * b * r0 * s1 * t0 + 2 * c * r0 * s0 * t1)
            + 4 * ((a * b - y * y) * r1 * s1 * t0 + (a * c - x * x) * r1 * s0 * t1
                   + (b * c - z * z) * r0 * s1 * t1))


def rotation_data():
    tables = rotation_tables()
    lines = ["import KernelRotationGridShape", "",
             "/-! Integer tables for the triangular recurrence. -/",
             "namespace TP144.Rot.KernelData", "",
             "def grid0 : RowTable := Array.replicate 25 (Array.replicate 25 1)"]
    for q in range(1, 13):
        lines.append(f"def grid{q} : RowTable := {rows_literal(tables[q], 25)}")
    for q in range(1, 13):
        lines.extend([
            f"set_option maxRecDepth 30000 in",
            f"set_option maxHeartbeats 8000000 in",
            f"theorem grid{q}_recurrence : tabulateRows {2*q}",
            f"    (step (lookupRows grid{q-1})) = grid{q} := by decide +kernel",
        ])
    lines.extend(["", "theorem grid0_correct : evaluateGrid 0 = grid0 := by decide +kernel"])
    for q in range(1, 13):
        lines.extend([
            f"theorem grid{q}_correct : evaluateGrid {q} = grid{q} := by",
            f"  rw [evaluateGrid, grid{q-1}_correct]",
            f"  exact grid{q}_recurrence",
        ])
    lines.extend(["end TP144.Rot.KernelData", "", "#print axioms TP144.Rot.KernelData.grid12_correct"])
    write_module("KernelRotationGridData", lines)

    return tables


def rotation_checks(tables):
    pair_lines = ["import KernelRotationGridData", "import KernelRotationEvaluation", "",
                  "namespace TP144.Rot.KernelData", ""]
    for q in (8, 10, 12):
        table = tables[q]
        pairs = [
            table[i + 25 * j] * table[j + 25 * max(0, 2 * q - i - j)]
            for j in range(25) for i in range(25)
        ]
        pair_lines.extend([
            f"def pairGrid{q} : RowTable := {rows_literal(pairs, 25)}",
            "set_option maxRecDepth 30000 in",
            "set_option maxHeartbeats 8000000 in",
            f"theorem pairGrid{q}_correct : pairRows {q} grid{q} = pairGrid{q} := by decide +kernel",
            "",
        ])
        entries = triples(2 * q)
        values = [0] * (2 * q + 1)
        for a, b, c in entries:
            lead = table[a + 25 * b]
            if not lead:
                continue
            for x, y, z in entries:
                factor = lead * table[x + 25 * y] * table[y + 25 * z]
                if factor:
                    values[a] += rotation_weight(a, b, c, x, y, z) * factor
        shards = 1 + q // 2
        for shard in range(shards):
            lines = ["import KernelRotationPairData", "", "namespace TP144.Rot",
                     "open KernelData", ""]
            for a in range(shard, len(values), shards):
                lines.extend([
                    "set_option maxRecDepth 30000 in",
                    "set_option maxHeartbeats 10000000 in",
                    f"theorem q{q}_chunk_{a} : gridChunk {q} grid{q} pairGrid{q} {a} = {values[a]} := by",
                    "  decide +kernel",
                ])
            lines.append("end TP144.Rot")
            write_module(f"KernelRotationSum{q}Part{shard}", lines)
        lines = [*[f"import KernelRotationSum{q}Part{s}" for s in range(shards)], "",
                 "namespace TP144.Rot", "open KernelData"]
        lines.extend([
            "", f"theorem uniformGridSum{q}_checked : uniformGridSum {q} = {sum(values)} := by",
            f"  let values : Fin {len(values)} → ℤ := ![{','.join(map(str, values))}]",
            f"  have h (i : Fin {len(values)}) : gridChunk {q} grid{q} pairGrid{q} i.val = values i := by",
            "    fin_cases i",
            *[f"    · exact q{q}_chunk_{a}" for a in range(len(values))],
            f"  rw [← gridSumFrom_eq (q := {q}) (by decide), grid{q}_correct, gridSumFrom]",
            f"  simp only [pairGrid{q}_correct]",
            "  simp_rw [h]",
            "  decide +kernel",
            "", "end TP144.Rot", "", f"#print axioms TP144.Rot.uniformGridSum{q}_checked",
        ])
        write_module(f"KernelRotationSum{q}", lines)
    pair_lines.append("end TP144.Rot.KernelData")
    write_module("KernelRotationPairData", pair_lines)


def symmetric_checks():
    permutations = [(0, 1, 2), (1, 0, 2), (2, 1, 0),
                    (0, 2, 1), (1, 2, 0), (2, 0, 1)]
    degrees = [(4, 0, 0), (0, 4, 0), (0, 0, 4),
               (2, 2, 0), (2, 0, 2), (0, 2, 2)]
    coefficients = [1, 1, 1, -2, -2, -2]
    chunks = [[0] * 6 for _ in range(6)]
    for choices in product(range(6), repeat=6):
        counts = [[0] * 3 for _ in range(3)]
        for pattern, choice in zip(permutations, choices):
            for column, row in enumerate(pattern):
                counts[row][column] += degrees[choice][row]
        rows = [sum(row) for row in counts]
        if rows != [sum(col) for col in zip(*counts)]:
            continue
        f0 = [math.factorial(n) for n in rows]
        f1 = [math.factorial(max(n - 1, 0)) for n in rows]
        value = 3 * math.prod(f0)
        for i in range(3):
            value -= 2 * counts[i][i] * f1[i] * math.prod(f0[j] for j in range(3) if j != i)
        for i, j, k in [(0, 1, 2), (0, 2, 1), (1, 2, 0)]:
            value += (counts[i][i] * counts[j][j] - counts[i][j] * counts[j][i]) * f1[i] * f1[j] * f0[k]
        chunks[choices[0]][choices[1]] += value * math.prod(coefficients[t] for t in choices)
    total = sum(map(sum, chunks))
    assert total == 6645797093376000
    for a in range(6):
        lines = ["import WGThreeSymmetricNumerator", "", "namespace TP144.Rot.Symmetric", ""]
        for b, value in enumerate(chunks[a]):
            lines.extend([
                "set_option maxRecDepth 30000 in",
                "set_option maxHeartbeats 10000000 in",
                f"private theorem chunk_{a}_{b} : symmetricChunk {a} {b} = {value} := by",
                "  decide +kernel",
            ])
        lines.extend([
            "", f"theorem symmetricRow{a}_checked : (∑ j : Fin 6, symmetricChunk {a} j) = {sum(chunks[a])} := by",
            "  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,",
            "    Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]",
            f"  change symmetricChunk {a} 0 + (symmetricChunk {a} 1 + (symmetricChunk {a} 2 +",
            f"    (symmetricChunk {a} 3 + (symmetricChunk {a} 4 + symmetricChunk {a} 5)))) = _",
            f"  rw [{', '.join(f'chunk_{a}_{b}' for b in range(6))}]",
            "  decide +kernel",
            "", "end TP144.Rot.Symmetric",
        ])
        write_module(f"KernelSymmetricRow{a}", lines)
    lines = [*[f"import KernelSymmetricRow{a}" for a in range(6)], "",
             "namespace TP144.Rot.Symmetric", "",
             "theorem symmetricNumerator_checked : symmetricNumerator = 6645797093376000 := by",
             f"  let values : Fin 6 → ℤ := ![{','.join(str(sum(row)) for row in chunks)}]",
             "  have h (i : Fin 6) : (∑ j, symmetricChunk i j) = values i := by",
             "    fin_cases i",
             *[f"    · exact symmetricRow{a}_checked" for a in range(6)],
             "  rw [symmetricNumerator_chunks]",
             "  simp_rw [h]",
             "  decide +kernel",
             "", "end TP144.Rot.Symmetric", "", "#print axioms TP144.Rot.Symmetric.symmetricNumerator_checked"]
    write_module("KernelSymmetricSum", lines)


def tetra_checks():
    odds = [1]
    for i in range(495):
        odds.append((2 * i + 1) * odds[-1])
    facts = [math.factorial(i) for i in range(496)]

    @cache
    def monomial(a, b):
        return sum(
            math.comb(b, j) * odds[a + j] ** 2 * odds[a + b - j]
            * (2 ** (b - j)) * (facts[2 * a + b + j] // facts[2 * (a + j)])
            for j in range(b + 1)
        )

    def complement(limit, a, b):
        return sum(
            (-1) ** j * math.comb(b, j) * monomial(a, j)
            * (odds[limit] // odds[3 * a + 2 * j + 1])
            for j in range(b + 1)
        )

    def tetra_addend(r, j):
        lim, a, b = 11 * r + 1, r + j, 4 * r - 2 * j
        return math.comb(2 * r - 1, j) * 4 ** j * (
            (1 + 22 * r) * complement(lim, a, b)
            - 8 * r * complement(lim, a, b - 1)
            + (4 + 72 * r) * complement(lim, a + 1, b - 2)
        )

    for group in range(16):
        lines = ["import KernelTetraMonomialTable", "", "namespace TP144.Qu.Kernel", ""]
        members = list(range(8 * group, 8 * (group + 1)))
        for a in members:
            # Outside the rows needed by the main sum, the Lean reader uses its fallback.
            last = min(4 * a, 240 - 2 * a)
            blocks = max(0, last // 16 + 1)
            entries = [monomial(a, b) for b in range(16 * blocks)]
            if blocks:
                literal = rows_literal(entries, 16, 1)
            else:
                literal = "#[]"
            lines.extend([
                f"private def momentRow{a} : MonomialRow := {literal}",
                "set_option maxRecDepth 30000 in",
                "set_option maxHeartbeats 12000000 in",
                f"private theorem momentRow{a}_checked : makeMonomialRow {a} {blocks} = momentRow{a} := by",
                "  decide +kernel",
                "",
            ])
        names = ",".join(f"momentRow{a}" for a in members)
        lines.extend([
            f"def momentGroup{group} : Fin 8 → MonomialRow := ![{names}]",
            f"theorem momentGroup{group}_checked (i : Fin 8) (b : ℕ) :",
            f"    readMonomialRow (8*{group}+i.val) (momentGroup{group} i) b = monomialNumerator (8*{group}+i.val) b := by",
            "  fin_cases i",
            *[f"  · exact readMonomialRow_checked momentRow{a}_checked b" for a in members],
            "",
            "end TP144.Qu.Kernel",
        ])
        write_module(f"KernelTetraMonomialData{group:02}", lines)

    groups = ",".join(f"momentGroup{group}" for group in range(16))
    lines = [
        *[f"import KernelTetraMonomialData{group:02}" for group in range(16)],
        "",
        "namespace TP144.Qu.Kernel",
        "",
        f"private def momentGroups : Fin 16 → Fin 8 → MonomialRow := ![{groups}]",
        "",
        "private theorem momentGroups_checked (i : Fin 16) (j : Fin 8) (b : ℕ) :",
        "    readMonomialRow (8*i.val+j.val) (momentGroups i j) b = monomialNumerator (8*i.val+j.val) b := by",
        "  fin_cases i",
        *[f"  · exact momentGroup{group}_checked j b" for group in range(16)],
        "",
        "def monomialLookup (a b : ℕ) : ℕ :=",
        "  if h : a < 128 then",
        "    readMonomialRow a (momentGroups ⟨a/8, by omega⟩ ⟨a%8, by omega⟩) b",
        "  else fastMonomialNumerator a b",
        "",
        "theorem monomialLookup_eq (a b : ℕ) : monomialLookup a b = monomialNumerator a b := by",
        "  unfold monomialLookup",
        "  split_ifs with h",
        "  · have he : 8*(a/8)+a%8 = a := Nat.div_add_mod a 8",
        "    have hm := momentGroups_checked ⟨a/8, by omega⟩ ⟨a%8, by omega⟩ b",
        "    exact (by simpa only [he] using hm)",
        "  · exact fastMonomialNumerator_eq a b",
        "",
        "end TP144.Qu.Kernel",
        "",
        "#print axioms TP144.Qu.Kernel.monomialLookup_eq",
    ]
    write_module("KernelTetraMonomialLookup", lines)

    for group in range(10):
        header = [
            "import KernelTetraMonomialLookup",
            "",
            "namespace TP144.Qu",
            "open TotalProduct Kernel TotalProduct.KernelArithmetic",
            "",
            "set_option maxRecDepth 30000",
            "set_option maxHeartbeats 12000000",
            "",
        ]
        row_proofs = []
        for r in range(4 * group + 1, 4 * group + 5):
            lines = []
            addends = [tetra_addend(r, j) for j in range(2 * r)]
            chunk_size = 8
            chunks = [addends[i:i + chunk_size] for i in range(0, len(addends), chunk_size)]
            for i, chunk in enumerate(chunks):
                lines.extend([
                    f"private theorem chunk_{r}_{i} : tetraChunk monomialLookup {r} {chunk_size*i} {len(chunk)} =",
                    f"    {sum(chunk)} := by decide +kernel",
                ])
            lines.extend([
                "",
                f"private theorem numerator{r} : tetraNumerator monomialLookup {r} = {sum(addends)} := by",
                "  rw [tetraNumerator_eq_chunk]",
                f"  change tetraChunk monomialLookup {r} 0 {len(addends)} = _",
            ])
            for i, chunk in enumerate(chunks[:-1]):
                lo, length = i * chunk_size, len(chunk)
                end, remain = lo + length, len(addends) - lo - length
                lines.extend([
                    f"  rw [show tetraChunk monomialLookup {r} {lo} {length + remain} =",
                    f"    tetraChunk monomialLookup {r} {lo} {length} + tetraChunk monomialLookup {r} {end} {remain} from",
                    f"      tetraChunk_append monomialLookup {r} {lo} {length} {remain}]",
                ])
            rewrites = ", ".join(f"chunk_{r}_{i}" for i in range(len(chunks)))
            lines.extend([
                f"  rw [{rewrites}]",
                *(["  decide +kernel"] if len(chunks) > 1 else []),
                "",
                f"theorem tetraRow{r}_checked : 0 < (row (24*{r})).2 ∧",
                f"    tetraHalfLoad {r} (tetraMoment {r}) = ((row (24*{r})).1 : ℚ) / ((row (24*{r})).2 : ℚ) := by",
                f"  rw [halfLoad_of_exact_numerator monomialLookup monomialLookup_eq (by decide) numerator{r},",
                "    ← cachedOddProduct_eq]",
                "  decide +kernel",
                "",
            ])
            row_proofs.append(lines)
        name = f"KernelTetraRows{group}"
        if group < 6:
            write_module(name, [*header, *(line for row in row_proofs for line in row), "end TP144.Qu"])
        else:
            parts = [f"{name}Part{i}" for i in range(len(row_proofs))]
            for part, row_proof in zip(parts, row_proofs):
                write_module(part, [*header, *row_proof, "end TP144.Qu"])
            write_module(name, [f"import {part}" for part in parts])

    lines = [
        *[f"import KernelTetraRows{group}" for group in range(10)],
        "",
        "namespace TP144.Qu",
        "open TotalProduct",
        "",
        "theorem tetraRows_checked (i : Fin 40) : 0 < (row (24*(i.val+1))).2 ∧",
        "    tetraHalfLoad (i.val+1) (tetraMoment (i.val+1)) =",
        "      ((row (24*(i.val+1))).1 : ℚ) / ((row (24*(i.val+1))).2 : ℚ) := by",
        "  fin_cases i",
        *[f"  · exact tetraRow{r}_checked" for r in range(1, 41)],
        "",
        "end TP144.Qu",
        "",
        "#print axioms TP144.Qu.tetraRows_checked",
    ]
    write_module("KernelTetraRows", lines)


if __name__ == "__main__":
    arithmetic_data()
    rotation_checks(rotation_data())
    symmetric_checks()
    tetra_checks()
