# Gruber's Hexagonal Conjecture Holds on Spheres and Fails on Disks

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Release:** `v1.17` (December 16, 2026)  
**Preprint (Hexagon):** [hexagon:2612.02883](https://hexagonmath.org/2612.02883)  
**Archive (Zenodo, all versions):** [doi:10.5281/zenodo.25290764](https://doi.org/10.5281/zenodo.25290764)

This repository contains the frozen manuscript (`v1.17`), public LaTeX source, figures, and shared Lean 4 / Mathlib formalization (`lean/`) for *Gruber's Hexagonal Conjecture Holds on Spheres and Fails on Disks*.

**Companion paper:** *Repelling Points' Energy Correction Solved Beyond Spheres in Dimensions 2, 8 and 24* (`v1.12`), [`david44hello/paper_riesz-energy-homogeneous-manifolds`](https://github.com/david44hello/paper_riesz-energy-homogeneous-manifolds), Hexagon [2612.02884](https://hexagonmath.org/2612.02884), Zenodo [doi:10.5281/zenodo.25290783](https://doi.org/10.5281/zenodo.25290783). Both repositories carry the same byte-identical shared `lean/` formalization.

## Summary

Thomson's problem asks how $N$ repelling charges arrange themselves on the sphere `S^2`. In 2000 Gruber conjectured that, as `N -> ∞`, the minimizers form an asymptotically regular hexagonal pattern. We prove this conjecture and its analogues in dimensions `2`, `8`, and `24`:

- **Theorem 1.1 & Corollary 1.2** (`thm:cryst`, `cor:gruber`): Universal local lattice crystallization into `A_2`, `E_8`, or the Leech lattice `Λ_24` for nearly optimal `N`-point configurations of the Riesz `s`-energy (`s > -2`) or logarithmic energy on `S^d` (`d ∈ {2, 8, 24}`), and for the Riesz `s`-energy with `s >= d` on every compact smooth extrinsically homogeneous `d`-dimensional submanifold `M ⊂ R^m`; resolution of Gruber's hexagonal conjecture on `S^2` and crystallization of optimal `L^2` spherical-cap discrepancy configurations via Stolarsky's invariance principle.
- **Theorem 1.4** (`thm:crit`): Exact `N^2` constant of the critical Riesz energy at `s = d` (Brauchart–Hardin–Saff Conjecture 5, remainder `o(N^2)`) and sharp hypersingular leading asymptotic (`s > d`) on every compact smooth extrinsically homogeneous `d`-manifold (`d ∈ {2, 8, 24}`).
- **Proposition 1.5** (`prop:disk`): Refutation of Gruber's analogous conjecture for planar domains on the closed unit disk for both logarithmic and Coulomb equilibrium configurations.

## Repository Contents

| Path | Description |
| --- | --- |
| `paper/goel_161A_spherical_crystallization_v1.17.pdf` | Frozen `v1.17` manuscript PDF (29 pages) |
| `paper/goel_161A_spherical_crystallization_v1.17.tex` | Public LaTeX source for `v1.17` (with `paper/fig1_landscape_A.pdf` and `paper/fig2_mechanism_A.pdf`) |
| `lean/` | Shared pure-Mathlib Lean 4 (`v4.35.0`, `module` mode) formalization (10 frozen comparator targets `T01`–`T10` + non-vacuity witnesses `NV`, checked with `lake comparator` using `nanoda 0.4.32`) |
| `SHA256SUMS` | SHA-256 checksums for the manuscript, source, figures, metadata, and frozen Lean statement files |

## Lean 4 Verification Scope & Manuscript Crosswalk (`v1.17`)

- **Verified deductions:** We verify in Lean 4 the deductions of Theorems 1.1 and 1.4, Corollary 1.2, and Proposition 1.5 (together with the companion paper's subcritical and logarithmic bounds in `T05`–`T06`, which `T07`–`T09` import so that the Lean form of Theorem 1.1 covers every `M` carrying the geometric data and every `s > -2`).
- **Explicit hypotheses (zero custom axioms):** All 11 audited declarations depend strictly on `[propext, Classical.choice, Quot.sound]`. Geometric inputs on `M` (bi-Lipschitz chart atlases, tangent/chord estimates, and Section 5 normal-coordinate radial-averaging, shift-invariance, and recentering estimates) are packaged in the `HomogeneousManifold` structure. The cited Euclidean Gaussian universal optimality (`OpenAI 2026` Thm. 1.1 for `d = 2`; `CKMRV 2022` Thm. 1.4 for `d ∈ {8, 24}`) and periodic uniqueness (`CKMRV 2022` Thm. 1.4 / Cor. 1.5, used only in `d ∈ {8, 24}`; `d = 2` uniqueness is proved unconditionally in `T07`) theorems enter as explicit theorem hypotheses.
- **Explicit boundaries:** The flat Clifford torus `T^2 ⊂ R^4` is verified as a full `HomogeneousManifold 2 4` instance, and concrete `A_2` and `E_8` witnesses are constructed (`NV`). For `S^2`, only selected facts are checked (compactness, nonemptiness, `unitBallVol 2 = π`, `stolarskyKappa 2 = 1 / 4`, and the 1D height integral in `T04`); no `HomogeneousManifold` instance is constructed for `S^2`, and the Leech lattice `Λ_24`, the identification of the 1D height integral with `I_s(S^2)`, and the explicit Stieltjes-constant value `C_{2,2}(S^2)` are not formalized. In `T02`, pole cancellation is proved as the real limit from below (`s -> d^-`). Proposition 1.5 (`T10`) uses zero external Gaussian hypotheses.

| Target | Lean Declaration (`SphericalCrystallization.*`) | Paper A (`v1.17`) Location | Status |
| --- | --- | --- | --- |
| `T01` | `t01_charts_row_integral_and_bochner` | Lemmas A.1 (core), A.3; eq. (3.2) | `PROVED GIVEN` (`HomogeneousManifold` data; Jacobian & segment bound unconditional) |
| `T02` | `t02_exact_mellin_identities_and_pole_cancellation` | Lemma B.1 | `PROVED GIVEN` (`HomogeneousManifold` data; lattice Poisson & Epstein formulas unconditional) |
| `T03` | `t03_universal_gaussian_lower_bound_and_shell_saturation` | Propositions 3.1, 3.3 | `PROVED GIVEN` (`HomogeneousManifold` data + `GaussianUniversalOptimality`) |
| `T04` | `t04_critical_and_hypersingular_asymptotics` | Theorem 1.4, Lemmas 4.1, C.1 | `PROVED GIVEN` (`HomogeneousManifold` data + `GaussianUniversalOptimality`; mixed-Hessian & scalar `S^2` checks unconditional) |
| `T05` | `t05_dual_lattice_floor_and_box_discrepancy` | Companion Paper B Lemmas 3.1–3.2 | `PROVED` (unconditional) |
| `T06` | `t06_double_box_ibp_and_subcritical_log_asymptotics` | Companion Paper B Theorem 1.2 (and Thm. 1.1 internal lemmas) | `PROVED GIVEN` (`HomogeneousManifold` data + `GaussianUniversalOptimality`; 1D IBP unconditional) |
| `T07` | `t07_macroscopic_equidistribution_and_even_lattice_rigidity` | Theorem 1.1(1), Lemmas 5.2, 5.4, 5.5 | `PROVED GIVEN` (parts 2–4 incl. `d = 2` uniqueness `PROVED`; `GaussianPeriodicUniqueness` in `d ∈ {8, 24}` only) |
| `T08` | `t08_universal_local_lattice_crystallization` | Theorem 1.1(2), Lemmas 5.3, 5.4, 5.6, Theorem 5.7 | `PROVED GIVEN` (`HomogeneousManifold` data + `GaussianUniversalOptimality` + `GaussianPeriodicUniqueness` in `d ∈ {8, 24}` only) |
| `T09` | `t09_gruber_hexagonal_conjecture_and_stolarsky_discrepancy` | Theorem 1.1(3)–(4), Corollaries 1.2, 5.8, Lemma D.1 | `PROVED GIVEN` (parts 2–4 `PROVED`; part 5 uses sphere carrier/rotation invariance + Gaussian hypotheses) |
| `T10` | `t10_disk_counterexamples_gruber_refutation` | Proposition 1.5 (Section 6) | `PROVED` (zero external Gaussian hypotheses) |
| `NV` | `nv_lattice_and_manifold_witnesses` | Shared non-vacuity witnesses (`A_2`, `E_8`, Clifford torus `T^2`, selected `S^2` checks) | `PROVED` (unconditional) |

## How to Verify

```bash
cd lean
./scripts/check.sh
```

See [`lean/README.md`](lean/README.md) and [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv) for full architecture, scope details, and `lake comparator` (`nanoda 0.4.32`) verification instructions.

## License

- Manuscript and figures (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- Lean 4 formalization, comparator configuration, and repository documentation (`lean/` and root documentation): Copyright (C) Dave Goel 2026–now. Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE), [`LICENSE-APACHE`](LICENSE-APACHE), and [`lean/LICENSE`](lean/LICENSE).
