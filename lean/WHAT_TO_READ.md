# What to read

This guide explains what the Lean files prove about *Gruber's Hexagonal Conjecture Holds on Spheres and Fails on Disks* and where to look. Section, theorem and equation numbers are those of version 2 of the paper ([doi:10.5281/zenodo.25542443](https://doi.org/10.5281/zenodo.25542443)). Version 3 has the same section, theorem and equation numbers. Its Figure 1 is new, and the point sets of the old Figure 1 are in its Figure 3.

## The short version

1. Theorem 1.1, Corollary 1.2, Theorem 1.4 with the constant (1.12) and Proposition 1.5 are proved. Together with two facts on the lattices of Section 1.1 they are eleven theorems in Lean.
2. No step of the paper is a hypothesis. For $d = 2$ there is no hypothesis at all. For $d = 8$ and $d = 24$ two published results of others are hypotheses, and only where a theorem needs them. The next section says which.
3. To trust the result you need to read `RegistryChallenge.lean`. It has all definitions and the eleven statements in one file, and it imports Mathlib only. Lean checks the rest.

## The two published hypotheses

| Name in Lean | What it says | Source | Used in |
| --- | --- | --- | --- |
| `GaussianUniversalOptimality Λ` | Among all periodic sets of density 1 in $\mathbb{R}^d$ the lattice $\Lambda$ has the smallest energy for every Gaussian | $d = 8, 24$: Cohn, Kumar, Miller, Radchenko, Viazovska, [Ann. of Math. 196 (2022)](https://doi.org/10.4007/annals.2022.196.3.3), Theorem 1.4 | Theorem 1.1 (1) and (2), Theorem 1.4 (1) and (2), for $d = 8$ and $d = 24$ only |
| `GaussianPeriodicUniqueness Λ` | Among all lattices of covolume 1 the lattice $\Lambda$ has the smallest value of the theta series at every $t > 0$, and only its rotated and reflected copies have the same value at any $t > 0$ | $d = 8, 24$: the same paper in Ann. of Math., Corollary 1.5 | Theorem 1.1 (2), for $d = 8$ and $d = 24$ only |

For $d = 2$ universal optimality is proved, as `gaussianUniversalOptimality_triangularLattice` in `Periodic/UniversalOptimality`. The second result is not needed there: the library proves another uniqueness up to an isometry, `t07_part3_dim2_uniqueness`, for lattices of covolume 1 with all $\sqrt{3}\,|v|^2$ even. The proof of universal optimality rests on the public Lean proof of *An atomic certificate for triangular-lattice universal optimality* (Theorem 1.1) at https://github.com/openai/math, which speaks about all sets of density 1 in the plane and lower limits of averages over disks. The folder `Periodic` deduces the statement for periodic sets.

## The compared statements

`RegistryChallenge.lean` repeats the definitions of `SphericalCrystallization/Defs.lean` and states the theorems with open proofs. The library proves the same statements under the same names, in `SphericalCrystallization/MainTheorems.lean`, and `RegistrySolution.lean` collects them. All names begin with `SphericalCrystallization.`

| Paper | Lean |
| --- | --- |
| Section 1.1 (the continuation of Z_Lambda) | `epstein_zeta_continuation` |
| Section 1.1 (the Leech lattice) | `leech_lattice_exists` |
| Theorem 1.1 (1) | `theorem_1_1_uniform_distribution` |
| Theorem 1.1 (2) | `theorem_1_1_local_crystallization` |
| Theorem 1.1 (3) | `theorem_1_1_hexagonal` |
| Corollary 1.2 | `corollary_1_2_gruber_sphere` |
| Theorem 1.4 (1) | `theorem_1_4_critical_energy` |
| Theorem 1.4 (1), the value (1.12) | `equation_1_12` |
| Theorem 1.4 (1) for the unit sphere S^2 | `theorem_1_4_critical_energy_sphere` |
| Theorem 1.4 (2) | `theorem_1_4_hypersingular_energy` |
| Proposition 1.5 | `proposition_1_5_disk` |

## The definitions

All are in `SphericalCrystallization/Defs.lean`.

1. **The manifold.** `Euc n` is $\mathbb{R}^n$. `IsSmoothSubmanifold d M` says that near each of its points $M$ is the image of an open set of $\mathbb{R}^d$ under a smooth embedding. `IsExtrinsicallyHomogeneous M` says that the isometries of $\mathbb{R}^m$ that preserve $M$ act transitively on it. `surfaceMeasure`, `surfaceArea` and `surfaceProb` are $\mathcal{H}^d$ on $M$, $A$ and $\sigma_M$. `geodesicDist` is $\varrho_M$, the infimum of the lengths of paths in $M$, and it is infinite between different components.
2. **Lattices.** A `UnitLattice d` is a matrix with determinant $\pm 1$, whose columns are a basis. `triangularLattice` and `e8Lattice` are given by their matrices. `IsMagicLattice d Λ` says that $\Lambda$ is $\Lambda_d$. For $d = 24$ it lists the properties that characterize the Leech lattice.
3. **Theta series and zeta function.** `thetaSeries` is $\Theta_\Lambda$, and `epsteinZetaDirect` is the sum in (1.3), which converges for $s > d$. For $d \ge 2$, `epsteinZeta` is the continued function $Z_\Lambda$ at real $s \neq d$, as an integral of theta series.
4. **Energies.** A `Config M N` is a list of $N$ different points of $M$. `rieszEnergy` and `logEnergy` are the sums (1.5) over ordered pairs of different points. `optRieszEnergy` is $E_s(M; N)$ and `contRieszEnergy` is $I_s$. `NearOptimalAny M d X` says that the sets `X N` are near-optimal in the sense of (1.7) for some $s > -2$, $s \neq 0$, or for the logarithmic energy.
5. **The inverse exponential map.** `IsInverseExp M ρ₀ L` says that for points at a geodesic distance less than $\rho_0$ the vector `L x y` is the velocity at $x$ of a shortest path from $x$ to $y$ with constant speed that takes time 1. `rescaledWindow` is the set $\Xi_{N,x,T}$ of (1.8).
6. **Hexagonal order.** `IsAsymptoticallyHexagonalOn M σ X` is Gruber's property, for the geodesic and for the chordal distance together. `IsGruberGood` is the same condition at one point for one distance. It is used for the disk.
7. **The sphere.** `IsOptimalSequence` lists the energies of Corollary 1.2. `l2CapDiscrepancySq` is the square of the $L^2$ spherical cap discrepancy. `stieltjesOne a` is $\gamma_1(a)$, and `sphereEnergyConstant` is the expression for $C_{2,2}(S^2)$ in (1.12).

## Where the statements differ from version 2 of the paper

1. **The manifold** is assumed to be nonempty. That $m > d$ is not a hypothesis, because it follows.
2. **Theorem 1.1, range.** The paper states the theorem for $s \ge d$ or $M = S^d$ and refers to its companion for the rest (Remark 1.3 (a)). In Lean it is proved for every $s > -2$, $s \neq 0$, and for the logarithmic energy on every $M$.
3. **Theorem 1.1 (2), the exponential map.** In Lean $\exp_x^{-1}(y)$ is the initial velocity of a shortest path with constant speed that takes time 1. The theorem holds for every choice of such velocities and for every positive number $\rho_0$, and it says that a choice exists. If $\rho_0$ is the injectivity radius, there is only one shortest path, so the choice is the map of the paper. This last fact is standard and not proved.
4. **Theorem 1.1 (2), coordinates.** The window is a subset of the tangent space in $\mathbb{R}^m$, not of $\mathbb{R}^d$. In place of $\iota_x$ and $O_x$ there is one linear isometry `O` of $\mathbb{R}^d$ onto the tangent space at $x$. The tangent space is Mathlib's `tangentConeAt`, which for these $M$ is a linear space of dimension $d$.
5. **Theorem 1.1 (2), radii.** For every $N \ge 2$ the radius $T_N$ is positive and $T_N / R < \rho_0$ with $R = (N/A)^{1/d}$, so the window is always defined. For small $N$ the exceptional set may contain all points.
6. **Theorem 1.1 (3).** The six neighbors are the same for the two distances, and one tolerance $\varepsilon_N$ belongs to all points. So the terms $o(1)$ in (1.2) are uniform.
7. **Corollary 1.2.** One energy belongs to the whole sequence. In the $L^2$ spherical cap discrepancy the centers of the caps have the normalized area measure, and their heights $t \in [-1, 1]$ have Lebesgue measure. The theorem also says that optimal sets exist for each of these energies and every $N \ge 2$.
8. **Theorem 1.4 (1).** The theorem includes that the limit $C_{d,d}(M)$ exists, and that the double integral $I_s(M)$ converges for $0 < s < d$.
9. **The value (1.12).** The theorem says that the double integral $I_s(S^2)$ converges for $0 < s < 2$. Lean defines $\gamma_1(a)$ as the limit of $`\sum_{k=0}^{n} \frac{\log(k+a)}{k+a} - \frac{1}{2}\log^2(n+a)`$, and proves that it exists for $a > 0$. The decimal value is checked too: $C_{2,2}(S^2)$ differs from $-0.0857684103$ by less than $\frac{1}{2} \cdot 10^{-10}$, so this is the value rounded to ten decimals.
10. **Proposition 1.5** says that there are no tolerances $\varepsilon_N \to 0$ and exceptional sets of $o(N)$ points with Gruber's property outside of them, for the edge length $\sqrt{2\pi/(\sqrt{3}N)}$ that belongs to the area of the disk. It also says that minimizers exist for both energies and every $N$.
11. **The continuation of $Z_\Lambda$** in Section 1.1 is a theorem in Lean, for $d \ge 2$, because the definition there is an integral. The theorem also says that the theta series for $t > 0$, the sum for $s > d$ and the integral converge.
12. **The Leech lattice.** The theorems for $d = 24$ hold for every lattice of covolume 1 that is equal to its dual, has even squared lengths, and has shortest length 2. `leech_lattice_exists` says that there is one. That it is unique up to an isometry is a theorem of Conway, which is not needed.

The footnote on the first page of version 2 describes an earlier and smaller Lean library. It says that Theorem 1.1, Corollary 1.2 and Theorem 1.4 with the value (1.12) are not formalized as stated. Here they are. Version 3 has taken over some of the points above, for example that $M$ is nonempty (1) and the bounds for the radii (5).

## What is not formalized

- That a shortest path between two points is unique if their distance is below the injectivity radius.
- The residue $d\,\omega_d$ of $Z_\Lambda$ at $s = d$.
- Theorem 5.1 as a theorem of its own. Given the universal optimality of $\Lambda$, the library proves the energy expansions of Definition 3.2 for the optimal energies on every $M$ (`CLAIM_MAP.tsv` names them). So the sequences of Theorem 5.1 are the near-optimal ones, and the theorem says the same as Theorem 1.1 in its Lean form.
- The last remark of Theorem 5.7: the quotient of the cap discrepancies tends to 1.
- The numerical point sets (Figure 1 of version 2, Figure 3 of version 3), the bound 77.6% in Figure 1 of version 3, and the remarks and questions of Section 7.

## How the proofs are organized

All folders are in `SphericalCrystallization`. `MainTheorems.lean` collects the compared theorems in the order of the paper.

| Result | Files |
| --- | --- |
| The geometry of $M$ (Section 2, Appendix A) | `Manifold/`: `Graph`, `Tangent`, `Density`, `VolChart`, `Geodesic`, `LogMap`, `GramSchmidt`, `Coordinates`, `Step`, `Shift`, `Recenter`, `Assembly`; `Sphere/`: `Atlas`, `Local`, `RadialAvg`, `Expand`, `Scale`; `External/`: `AreaFormula`, `NormDet`, `HaarLipschitz` |
| Lemma A.3, equation (3.2) | `Theorems/T01_RowIntegralBochner` |
| Lemma B.1, theta series, zeta function | `Theorems/T02_ScalarMellin`, `T02_LatticePoisson`, `T02_MellinEpstein`; `Lattice/ZetaContinuation` |
| Propositions 3.1 and 3.3 | `Theorems/T03_Periodization`, `T03_GaussianSaturation` |
| Section 4, Theorem 1.4 | `Theorems/T04_PatchRecovery`, `T04_PatchConfig`, `T04_CriticalHypersingular` |
| Energies for $s < d$ and the logarithm | `Theorems/T05_DualFloorBoxDisc` and the files `Theorems/T06_…` |
| Theorem 1.1 (1), Lemmas 5.2, 5.5 | `Theorems/T07_EquidistRigidity` |
| Theorem 1.1 (2), Lemmas 5.3 to 5.6, Theorem 5.7 | the files `Theorems/T08_…` |
| Corollary 5.8, Lemma D.1 | `Theorems/T09_GruberStolarsky` |
| Theorems 1.1 and 1.4 as printed | `Manifold/Main` |
| Universal optimality for $d = 2$ | `Periodic/`: `Definitions`, `Counting`, `Gaussian`, `Energy`, `DensityOne`, `UniversalOptimality`; the files in `External/Triangular`; `FastIntervals` (quick interval arithmetic for these files) |
| Corollary 1.2 | `Sphere/Gruber`, `Sphere/Optimizers`, `Manifold/SphereExample`; `Sphere/`: `Defs`, `Frame`, `Step`, `Measure`, `Angle`, `Lambert`, `LambertMap`, `LambertArea` |
| The value (1.12) | `Sphere/Constant`, `Sphere/Energy`, `Lattice/HexagonalZeta`, `Lattice/Stieltjes`; `External/`: `EisensteinPrimes`, `EisensteinNorm`, `EisensteinZeta`; `Digits/`: `Gamma`, `StieltjesDifference`, `LogValue`, `Value` |
| The Leech lattice | `Lattice/Leech` |
| Proposition 1.5 | `Disk/Gruber`, `Theorems/T10_DiskMeasure`, `T10_DiskCounterexamples` |

The files in `Theorems` prove the results for a structure `HomogeneousManifold`, which has the geometric estimates for $M$ as fields. `exists_homogeneousManifold` in `Manifold/Assembly` constructs this structure for every $M$ of the paper, so no estimate is left as an assumption.

## Where the Lean proof differs from the paper

1. **Geometry.** The paper uses the exponential map and normal coordinates. The Lean proof writes $M$ near each point as a graph over the tangent space, with constants that do not depend on the point, because $M$ is homogeneous. The density of the surface measure in these coordinates comes from the area formula of Tau Ceti. Shortest paths come from compactness, and their initial velocity exists because geodesic and chordal distances agree up to a term of third order.
2. **Theorem 1.1 for $s < d$ and for the logarithm.** The paper cites the energy expansion on spheres from K. Kitamura and refers to its companion for other $M$. The Lean proof does not use Kitamura's theorem. It proves the expansion on every $M$ from universal optimality: the lower bound as in Proposition 3.3, the upper bound with random sets of points that follow a lattice close to $\Lambda$ in small cubes of $M$.
3. **Universal optimality for $d = 2$** is cited in the paper. The library contains the public Lean proof of it. The paper passes from sets of density 1 to periodic sets by the source; the Lean proof counts lattice points in large disks.
4. **Uniqueness.** For $d = 2$ the reduction of binary quadratic forms shows, as in the paper, that up to an isometry only the triangular lattice has covolume 1 and all $\sqrt{3}\,|v|^2$ even. For $d = 8$ and $d = 24$ uniqueness is the hypothesis `GaussianPeriodicUniqueness`.
5. **The value (1.12).** The zeta function of the triangular lattice is $6 (\sqrt{3}/2)^{s/2} \zeta(s/2) L(s/2, \chi_{-3})$. The count of the solutions of $a^2 + ab + b^2 = n$ behind this formula comes from Google DeepMind's Formal Papers. The energy $I_s(S^2)$ is computed with Lambert's equal-area map.
6. **The Leech lattice** is given by an explicit basis. The shortest length follows from the minimum weight 8 of the binary Golay code, which Lean's kernel checks over all 4096 words.
7. **The disk.** As in the paper: the maximum principle for the logarithmic energy, and M. Riesz's equilibrium measure for the Coulomb energy. That this measure is the only one of smallest energy, among the probability measures on the disk without atoms and with finite energy, is proved here.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `../LICENSE`. The files in `SphericalCrystallization/External` are by other authors, see `../NOTICE`.
