# A sharp global bound for the product of all elements of a finite group in random order

For a finite group $G$ of order $n$, take a uniformly random ordering of its elements and multiply them from left to right. Write $p_G(y)$ for the probability of the product $y$. In the abelianization all orderings give the same product, which determines a coset $C$ of the commutator subgroup $H=[G,G]$. The statistic is the maximum of $\lvert p_G(y)-1/\lvert H\rvert\rvert$ over $y\in C$. The normalization multiplies this deviation by $3^{3n/8}$.

[Challenge.lean](Challenge.lean) gives the full probability and group definitions and the seven selected statements. It imports mathlib. The statements in [Solution.lean](Solution.lean) are proved using the substantive development in [Proof/](Proof/).

| Lean declaration in `FiniteGroupTotalProduct` | Claim |
| --- | --- |
| `global_sharp` | The eighth-power upper bound, the exact equality classification up to group isomorphism, and normalized deviation strictly below $2021551/1000000$ at every order other than 144. |
| `score_le_Cstar` | The normalized deviation is at most the exact constant $C_*$. |
| `least_score_bound` | $C_*$ is the least universal upper bound. Its exact numerator and denominator are given in Lean. |
| `unique_max_of_sharp` | In each equality group the deviation on $C$ is maximized only at the identity. |
| `attained` | All four concrete witnesses have order 144 and attain the bound, with the stated unique maximizing point. |
| `iso_iff` | Two witnesses are isomorphic exactly when both Boolean parameters agree. |
| `classify_iff` | The witnesses exhaust the groups of order 144 whose commutator subgroup is isomorphic to the quaternion group of order eight. |

The first Boolean parameter chooses the order-nine factor $C_3\times C_3$ or $C_9$. The second specifies the square of a central lift of order two modulo the quaternion subgroup. The order-nine factor acts through its quotient of order three by the rotation of the quaternion coordinates. In the proof, the coordinate map from each displayed group to the corresponding witness of the original development is checked as a multiplicative equivalence.

Product multiplicities were asked about by Ostrov. Dénes and Hermann studied the set of possible products. The sharp estimate and its equality groups concern the distribution on that set and are of interest in finite-group theory and probability on groups. Novelty has not been independently established. [MathOverflow question on product multiplicities](https://mathoverflow.net/questions/353905/multiplying-all-the-elements-in-a-group) · [Dénes and Hermann](https://doi.org/10.1016/S0304-0208(08)73257-2)

The mathematical source is the manuscript of the same title credited to **convariance**, identified as **Hexagon 2612.05356** and reported as submitted for review. This repository contains the substantive Lean proof of the global result. The source also treats fixed-order optima and asymptotic expansions, which are outside the scope of this submission. The model includes the trivial group. OpenAI models in Codex generated the original mathematical arguments, the Lean development and this port. The work has not undergone human verification.

## Build

```sh
lake exe cache get
lake build Challenge Solution
```

`lean-toolchain` and `lake-manifest.json` fix the Lean and dependency versions. The seven proof bodies in `Challenge.lean` are the deliberate statement-side holes for Comparator. The selected proofs in `Solution.lean` depend only on `propext`, `Quot.sound` and `Classical.choice`. The large integer tables in `Proof/` are checked against their mathematical formulas in Lean.

`comparator.json` selects the compared statements and the permitted axioms. The repository snapshot is licensed under MIT. [License](LICENSE)

## Earlier version

[The original v1.0.0 development](https://github.com/convarianceco-create/finite-group-total-product/tree/3f4dca4c943d2a70b86fbbccf93f0f1cc53b1b66) includes the generation scripts and audit logs. This branch carries the complete proof adapted for Palomar. It uses the same definitions and constants.
