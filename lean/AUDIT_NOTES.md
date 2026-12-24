# Notes on scope

## Hypotheses

No step of the paper is a hypothesis. The two published results that are hypotheses, `GaussianUniversalOptimality` and `GaussianPeriodicUniqueness`, are named in [WHAT_TO_READ.md](WHAT_TO_READ.md) with their sources. They are ordinary hypotheses of the theorems that use them, and there are no axioms besides Lean's three. All other hypotheses are conditions on the objects.

- `GaussianUniversalOptimality Λ` compares $\Lambda$ with a union of finitely many translates of a lattice, at density 1, for each Gaussian. The translates are different modulo the lattice. The energy includes the term of each point with itself, on both sides of the inequality.
- `GaussianPeriodicUniqueness Λ` compares $\Lambda$ with other lattices only.
- Both are hypotheses for $d \neq 2$ only. For $d = 2$ universal optimality is the theorem `gaussianUniversalOptimality_triangularLattice` in `Periodic/UniversalOptimality`.
- Seven compared theorems have neither hypothesis: `epstein_zeta_continuation`, `leech_lattice_exists`, `theorem_1_1_hexagonal`, `corollary_1_2_gruber_sphere`, `equation_1_12`, `theorem_1_4_critical_energy_sphere` and `proposition_1_5_disk`.

## Reading the main theorems

- In Theorems 1.1 and 1.4 the dimension $d$ is not restricted by a hypothesis of its own. `IsMagicLattice d Λ` holds for $d = 2, 8, 24$ only.
- `isSmoothSubmanifold_unitSphere` and `isExtrinsicallyHomogeneous_unitSphere` in `Manifold/SphereExample` say that the unit spheres $S^d$ are examples of $M$, and `surfaceArea_unitSphere_two` says that $S^2$ has area $4\pi$.
- `NearOptimalAny M d X` allows a different exponent for each sequence, but one exponent for all $N$ in a sequence.
- In `theorem_1_1_local_crystallization` the sequences `T`, `δ` and `E` may depend on the choice `L` of the inverse exponential map and on $\rho_0$.
- `theorem_1_4_critical_energy` says in its second part that the limit exists that defines $C_{d,d}(M)$. This limit exists because the poles of $I_s(M)$ and of $Z_\Lambda$ at $s = d$ cancel.
- `equation_1_12` has the same limit as `theorem_1_4_critical_energy` for $M = S^2$ and the triangular lattice. So its value is the constant $C_{2,2}(S^2)$, and `theorem_1_4_critical_energy_sphere` puts the two together.

## Conventions

- **Values outside of the domain.** Lean gives a quotient with denominator zero, the logarithm of zero, a sum or an integral that does not converge, and the infimum of the empty set the value zero. In the compared theorems this does not matter for the following reasons. The points of a configuration are different, so no distance is zero. For every $N$ there are $N$ different points of $M$, the optimal energies are bounded on the relevant side, and the area of $M$ is positive and finite. The integral $I_s(M)$ is used for $s$ below $d$, and `theorem_1_4_critical_energy` and, for $S^2$, `equation_1_12` say that it converges for $0 < s < d$. The sum `epsteinZetaDirect` is used for $s > d$, and `epsteinZeta` for $s \neq d$. That the sum, the theta series and the integral in `epsteinZeta` converge is a part of `epstein_zeta_continuation`. The first terms of a sequence, where $N$ is 0 or 1, do not change a limit.
- **The limit** in `stieltjesOne` exists for $a > 0$. This is a part of `equation_1_12`.
- **The infimum for $s > 0$ and the supremum for $s < 0$** are both called `optRieszEnergy`, as in the paper. At $s = 0$ the definition has a value, but $s \neq 0$ in all theorems.
- **Distances.** `geodesicDist` has values in $[0, \infty]$. For the chordal distance the same type is used in `IsAsymptoticallyHexagonalOn`, so that one condition covers both. The numbers $(1 \pm \varepsilon_N)\sigma_N$ are not negative for large $N$. A negative one counts as zero there.
- **Ordered pairs.** All energies are sums over ordered pairs of different points, as in the paper. Gruber counts each pair once, which gives half the energy and the same minimizers.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `../LICENSE`.
