# Lean 4 Formalization: Spherical Crystallization and Homogeneous-Manifold Riesz & Logarithmic Energies

Pure Lean 4 / Mathlib (`v4.35.0`, `module` mode) formalization shared by two companion manuscripts by Dave Goel:

1. *Gruber's Hexagonal Conjecture Holds on Spheres and Fails on Disks* (`v1.17`, [`david44hello/paper_spherical-crystallization`](https://github.com/david44hello/paper_spherical-crystallization))
2. *Repelling Points' Energy Correction Solved Beyond Spheres in Dimensions 2, 8 and 24* (`v1.12`, [`david44hello/paper_riesz-energy-homogeneous-manifolds`](https://github.com/david44hello/paper_riesz-energy-homogeneous-manifolds))

## How to Verify

From this `lean/` directory, run the end-to-end verification script:

```bash
./scripts/check.sh
```

This checks the frozen statement SHA-256 digests (`FROZEN_STATEMENTS_SHA256SUMS`), runs the banned-word scan (`sorry`, `admit`, `native_decide`, `axiom`, `unsafe`, `implemented_by`, `extern`, `csimp`, `debug.skipKernelTC`), builds the full library and comparator entry points (`lake build` and `lake build Challenge Solution`), and confirms that all 11 audited declarations in `PrintAxioms.lean` depend strictly on `[propext, Classical.choice, Quot.sound]`.

To replay the frozen comparator check with `lake comparator` (verified with `nanoda 0.4.32`), run `lake comparator` from this `lean/` directory against `comparator.json`.

## Architecture

- `SphericalCrystallization/Core/Basic.lean`: Core definitions (`UnitLattice`, `triangularLattice`, `e8Lattice`, `IsMagicLattice`, `thetaSeries`, `epsteinZeta`, `epsteinZetaDerivZero`, `rieszEnergy`, `logEnergy`, `optRieszEnergy`, `optLogEnergy`, `NearOptimalRiesz`, `NearOptimalLog`, `HomogeneousManifold`, `IsGruberGood`, `IsGruberGoodPair`, `l2CapDiscrepancySq`, `closedUnitDisk`, `rieszDiskMeasure`, and explicit external prior hypotheses `GaussianUniversalOptimality` and `GaussianPeriodicUniqueness`). Uses targeted `Mathlib.*` imports only.
- `SphericalCrystallization/Theorems/`: Complete proofs of all 10 compared targets (`T01`–`T10`) plus non-vacuity witnesses (`NonVacuity_CliffordTorus.lean`, `NonVacuity.lean`), using targeted `Mathlib.*` imports via `Theorems/Prelude.lean`.
- `comparator/Challenge.lean`: Frozen signatures for all 10 compared targets (`t01`–`t10`).
- `comparator/Solution.lean`: Solution entry point importing `SphericalCrystallization`.
- `PrintAxioms.lean`: Public `#check` and `#print axioms` audit covering all 10 compared targets plus `nv_lattice_and_manifold_witnesses`.
- `CLAIM_MAP.tsv`: Target-by-target crosswalk to Paper A (`v1.17`) and Paper B (`v1.12`) with explicit `PROVED` vs `PROVED GIVEN` status labels.
- `scripts/check.sh`: End-to-end verification script checking frozen SHA-256 hashes, banned-word scan, full build (`lake build`, `lake build Challenge Solution`), and axiom purity (`[propext, Classical.choice, Quot.sound]`).

## Scope & Non-Vacuity Witnesses

- All geometric inputs on compact smooth extrinsically homogeneous submanifolds (bi-Lipschitz chart atlases, tangent-graph bounds, Ahlfors regularity, short-chord geodesic equivalence, and normal-coordinate radial averaging, shift invariance, and recentering) are packaged in the `HomogeneousManifold` structure. Applications to arbitrary smooth homogeneous manifolds rely on the manuscript's construction of these geometric data.
- `nv_lattice_and_manifold_witnesses` supplies concrete unconditional witnesses for `IsMagicLattice 2 triangularLattice` (`A_2`), `IsMagicLattice 8 e8Lattice` (`E_8`), a full `HomogeneousManifold 2 4` instance for the flat Clifford torus `T^2 ⊂ R^4` (volume `4π^2`), and selected checks for `S^2` (compactness, nonemptiness, `unitBallVol 2 = π`, and `stolarskyKappa 2 = 1 / 4`). No `HomogeneousManifold` instance is constructed for `S^2` in Lean, and no explicit Leech lattice (`Λ_24`) is constructed here.
- In `t04_critical_and_hypersingular_asymptotics`, the `S^2` specialization proves `unitBallVol 2 = π`, leading coefficient `1 / 4`, and the 1D height integral `(1/2) ∫_{-1}^1 (√(2(1-t)))^(-s) dt = 2^(1 - s) / (2 - s)` (`0 < s < 2`); the identification of this height integral with the two-point area integral `I_s(S^2)` and the explicit Stieltjes-constant evaluation of `C_{2,2}(S^2)` lie outside that signature. The critical remainder proved is `o(N^2)`.
- In `t02_exact_mellin_identities_and_pole_cancellation`, the pole-cancellation limit as `s -> d` is formalized as the real limit from below (`s -> d^-`).
- In `T06_SubcriticalLog.lean`, Paper B's Theorem 1.1 (upper/lower bounds for an arbitrary covolume-one lattice in any dimension `d >= 2`) is proved as three kernel-checked internal lemmas (`optRiesz_upper_subcrit`, `optRiesz_lower_neg`, `optLog_upper`) using `HomogeneousManifold` data alone (no `GaussianUniversalOptimality` hypothesis).

## External Prior Inputs

Zero custom axioms (`axiom` declarations) are used. The two published Euclidean Gaussian universal optimality inputs cited in the manuscripts appear purely as explicit theorem hypotheses:

1. `GaussianUniversalOptimality`: Euclidean Gaussian universal optimality of `Λ_d` among periodic density-one configurations (OpenAI 2026, Theorem 1.1 for `d = 2`; Cohn–Kumar–Miller–Radchenko–Viazovska 2022, Theorem 1.4 for `d ∈ {8, 24}`).
2. `GaussianPeriodicUniqueness`: Uniqueness of `Λ_d` among unit-covolume lattices minimizing Gaussian theta energy (Cohn–Kumar–Miller–Radchenko–Viazovska 2022, Theorem 1.4 & Corollary 1.5; used only in dimensions `d ∈ {8, 24}`, never in `d = 2`, where uniqueness of `A_2` is proved unconditionally via binary quadratic-form reduction in `t07`).

Targets `t05`, `t07` (parts 2–4 including `d = 2` lattice uniqueness), `t09` (parts 2–4), `t10` (Paper A Proposition 1.5 on the closed unit disk), and `nv_lattice_and_manifold_witnesses` require zero external hypotheses and zero `HomogeneousManifold` data. Targets `t01` (row-integral and Bochner parts) and `t02` (continuous Mellin terms) require `HomogeneousManifold` geometric data but zero external Gaussian hypotheses.

## License

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE).
