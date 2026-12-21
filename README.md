# A sharp global bound for the product of all elements of a finite group in random order

**convariance · 21 December 2026 · Lean kernel edition**

[Final Lean theorems](lean/WGIcosahedralComplete.lean) · [Public signatures and axioms](results/ReleaseAudit.log) · [Kernel audit](results/KernelAudit.log) · [Build record](results/build-summary.json)

For a uniformly random ordering of all elements of a finite group, let D be the largest absolute difference between a point probability and the uniform probability on the allowed coset. The maximum of 3^(3|G|/8) D over all finite groups is 2.02194542914471267357… . Exactly four isomorphism classes attain it, all of order 144. The exact fraction is defined in [FiniteChecks.lean](lean/FiniteChecks.lean).

## Reading the formal proof

| Paper statement | Lean entry points |
| --- | --- |
| Uniform ordering, ordered product, allowed coset, absolute point error | [Model.lean](lean/Model.lean) defines Ordering, outcome, allowed, ways, prob, point and D. Theorems orders_card and allowed_card give the denominators. |
| Scaling and the exact rational constant | [Upper.lean](lean/Upper.lean) defines scale and score. [Sharp.lean](lean/Sharp.lean) defines Cstar using the numerator and denominator in [FiniteChecks.lean](lean/FiniteChecks.lean). |
| The four constructions in Appendix A | [Witness.lean](lean/Witness.lean) defines W c t. The bit c selects a split group of order nine or a cyclic one. The bit t selects whether the extra central generator squares to 1 or to the central involution. TP144.iso_iff separates the four types. [WGSyl.lean](lean/WGSyl.lean) gives TP144.classify_iff. |
| Attainment and uniqueness at each witness | [NativeCore.lean](lean/NativeCore.lean), TotalProduct.attained |
| Upper bound, all equality cases and strict gap away from order 144 | [WGIcosahedralComplete.lean](lean/WGIcosahedralComplete.lean), TotalProduct.global_sharp, score_le_Cstar, unique_max_of_sharp and least_score_bound |

The theorem global_sharp uses an eighth power to avoid fractional exponents. The theorem score_le_Cstar gives the unsquared statement directly. An earlier comment in NativeCore describes the proof at the conditional reduction stage. The later theorem estimates_all supplies that input universally. The formal equality criterion uses the explicit groups W c t. No separate claim of a formal equivalence with every representation-theoretic description in the paper is intended.

The Lean development covers the global theorem. The general fixed-order formulas, all-orders asymptotic expansion and individual steps of the written argument have separate mathematical content. 

## Reproduction

Use Python 3.12 with assertions enabled. For the formal proof use Git, Lean 4.35.0 and mathlib commit 56a005855ea17e0b0958f73ec801ae140b0a1679. The package includes version pins. With Elan and network access, a setup starting in the package root is

~~~sh
cd lean
lake exe cache get
python verify.py --lean "$(lean --print-prefix)/bin/lean" --packages .lake/packages --jobs 4
~~~

In PowerShell on Windows, use the following command in the lean directory after obtaining the dependency cache.

~~~powershell
python verify.py --lean (Join-Path (lean --print-prefix) 'bin/lean.exe') --packages .lake/packages --jobs 4
~~~

The local run used an existing Git checkout of the pinned dependencies and their compiled library files. To use an existing setup, substitute the absolute path to the Lean executable and the directory containing mathlib, batteries and the other package checkouts. The driver creates a new empty output directory for each run, compiles the local imports and writes per-module logs and build.json under records/. Lower the job count on machines with limited memory. The Lake configuration pins dependencies only. Run verify.py to check the local theorems.

The clean build checked all 297 modules, with 508 axiom reports and zero warnings, in 925.471 seconds on the test machine. The [build summary](results/build-summary.json) preserves the hashes and per-module results, omitting local command lines and machine paths. The local test reused compiled external dependencies. It did not test downloading them on a new machine.

## Kernel verification

All finite computations supporting the global theorem are checked by the Lean kernel. The final statements depend only on propositional extensionality, classical choice and quotient soundness. The [audit entry point](lean/KernelAudit.lean) covers the public conclusions and the integer checks.

* [Rotation sums](lean/KernelRotationEvaluation.lean) certify the comparisons at orders 96, 120 and 144.
* [Symmetric numerator](lean/WGThreeSymmetricNumerator.lean) eliminates unbalanced terms at order 24.
* [Tetrahedral rows](lean/KernelTetraRows.lean) and [the order-144 calculation](lean/WGSpinKernelSix.lean) certify the moment values by integer recurrences and finite sums.

The numerals are included. The optional generate_certificates.py script regenerates data files in place and is unnecessary for verification. The kernel checks the generated data. Historical names such as NativeCore are retained for compatibility. The files under lean/records/baseline/ are comparison inputs from the earlier proof and include its six former native dependencies. The current reports are under results/. The verifier checks the original statements and definition hashes as well as the current axiom lists.

## Attribution

OpenAI language models in Codex developed the mathematical arguments, software, manuscript and formalization. The checks were internal. The manuscript has not undergone human peer review.

## Citation and license

Companion formalization to convariance, *A sharp global bound for the product of all elements of a finite group in random order*, submitted as hexagon:2612.05356. The submission identifier does not imply acceptance. Please cite the proof release and the paper separately.

The repository is distributed under the [MIT license](LICENSE). The paper and TeX manuscript are separate and are not distributed in this repository. The repository does not include Lean or mathlib.
