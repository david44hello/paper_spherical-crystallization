-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SphericalCrystallization.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Measure.Prod
import SphericalCrystallization.Digits.Value
import SphericalCrystallization.Disk.Gruber
import SphericalCrystallization.Lattice.Leech
import SphericalCrystallization.Lattice.ZetaContinuation
import SphericalCrystallization.Manifold.Main
import SphericalCrystallization.Manifold.SphereExample
import SphericalCrystallization.Periodic.UniversalOptimality
import SphericalCrystallization.Sphere.Constant
import SphericalCrystallization.Sphere.Gruber
import SphericalCrystallization.Theorems.T02_MellinEpstein

/-!
# The main theorems, in the order of the paper

`M ⊂ ℝ^m` is a nonempty compact smooth submanifold of dimension `d ∈ {2, 8, 24}` on which the isometries of
`ℝ^m` that preserve `M` act transitively, and `Λ` is the lattice `Λ_d`. The hypotheses `huo` (universal
optimality) and `huniq` (uniqueness, used in one theorem) are published results of others. Both are used for `d = 8`
and `d = 24` only. Everything else is proved, also the universal optimality of the triangular lattice, `d = 2`.
-/

public section

namespace SphericalCrystallization

open scoped Topology ENNReal
open MeasureTheory Filter

/-! ### The setting -/

/-- **The function `epsteinZeta` is the analytic continuation of the Epstein zeta function,** Section 1.1: for
every lattice of covolume `1` in dimension `d ≥ 2` there is an analytic function on `ℂ` without the point `d` that agrees with the convergent sum of `‖v‖^(-s)` over the
nonzero lattice vectors for real `s > d`, and with `epsteinZeta` for all real `s ≠ d`. Since `ℂ` without a point
is connected, there is only one such function. (This is standard and not a part of the theorem.) The first three parts say that everything converges: the theta series
for `t > 0`, the sum for `s > d`, and the integral in the definition of `epsteinZeta` for every real `s`. -/
theorem epstein_zeta_continuation {d : ℕ} (hd : 2 ≤ d) (Λ : UnitLattice d) :
    (∀ t : ℝ, 0 < t → Summable fun n : Fin d → ℤ => Real.exp (-Real.pi * t * ‖Λ.point n‖ ^ 2)) ∧
    (∀ s : ℝ, (d : ℝ) < s → Summable fun n : Fin d → ℤ => if n = 0 then 0 else ‖Λ.point n‖ ^ (-s)) ∧
    (∀ s : ℝ, IntegrableOn (fun t : ℝ => (Λ.thetaSeries t - 1) * t ^ (s / 2 - 1) +
      (Λ.dual.thetaSeries t - 1) * t ^ ((d : ℝ) / 2 - s / 2 - 1)) (Set.Ioi 1)) ∧
    ∃ Z : ℂ → ℂ, DifferentiableOn ℂ Z {(d : ℂ)}ᶜ ∧
      (∀ s : ℝ, (d : ℝ) < s → Z s = (Λ.epsteinZetaDirect s : ℂ)) ∧
      ∀ s : ℝ, s ≠ d → Z s = (Λ.epsteinZeta s : ℂ) :=
  ⟨fun _ ht => unitLattice_theta_summable Λ ht, fun _ hs => summable_epsteinZetaDirect hd Λ hs,
    integrableOn_epsteinZeta Λ, epsteinZeta_continuation hd Λ⟩

/-- **The Leech lattice exists,** Section 1.1: there is a lattice of covolume `1` in `ℝ^24` that is equal to its
dual, in which all squared lengths are even integers and the shortest nonzero vectors have length `2`. So the
condition on `Λ` in the theorems below can be satisfied for `d = 24`. -/
theorem leech_lattice_exists : ∃ Λ : UnitLattice 24, IsMagicLattice 24 Λ :=
  exists_isMagicLattice_twentyFour

/-! ### Theorem 1.1 and Corollary 1.2: local crystallization -/

variable {d m : ℕ} {M : Set (Euc m)}

/-- **Theorem 1.1 (1).** Given the published universal optimality of `Λ` for `d = 8` and `d = 24` (`huo`), near-optimal point sets are
uniformly distributed on `M`: the averages over the points of every continuous function tend to its integral over
the normalized surface measure. The paper states Theorem 1.1 for `s ≥ d` or `M = S^d` and refers to its
companion for the rest (Remark 1.3 (a)). Here all three parts are proved for every `s > -2`, `s ≠ 0`, and for the
logarithmic energy on every `M`. -/
theorem theorem_1_1_uniform_distribution (hs : IsSmoothSubmanifold d M) (hh : IsExtrinsicallyHomogeneous M)
    (hc : IsCompact M) (hne : M.Nonempty) {Λ : UnitLattice d} (hΛ : IsMagicLattice d Λ)
    (huo : d ≠ 2 → GaussianUniversalOptimality Λ) (X : ∀ N : ℕ, Config M N) (hX : NearOptimalAny M d X)
    (f : Euc m → ℝ) (hf : Continuous f) :
    Tendsto (fun N : ℕ => (1 / (N : ℝ)) * ∑ i : Fin N, f ((X N).1 i)) atTop
      (𝓝 (∫ x, f x ∂surfaceProb d M)) :=
  uniform_distribution hs hh hc hne hΛ (hΛ.gaussianUniversalOptimality huo) X hX f hf

/-- **Theorem 1.1 (2).** Given, for `d = 8` and `d = 24`, the published universal optimality of `Λ` (`huo`) and
the uniqueness in Corollary 1.5 of [CKMRV22] (`huniq`): around all but `o(N)` of its points a near-optimal point
set looks like a rotated or reflected copy of the lattice `Λ`. Let `ρ₀ > 0`, and let `L x y` be the initial velocity
of a shortest path of constant speed from `x` to `y` in time `1`, for all points `x`, `y` of `M` at a geodesic
distance less than `ρ₀`. Such an `L` exists. If `ρ₀` is the injectivity radius of `M`, it is the inverse exponential map
(standard, not proved here). There are radii `T_N → ∞`, tolerances `δ_N → 0` and exceptional sets `E_N` with `o(N)`
elements such that for every `N ≥ 2` and every other point `x` there are a linear isometry `O` of `ℝ^d` onto the tangent space of `M` at `x` and a bijection from the
rescaled window (1.8) around `x` to the points of `O Λ` in the closed ball of radius `T_N`, which moves every
point by at most `δ_N`, as in (1.9). Here `R = (N / A)^(1/d)`. -/
theorem theorem_1_1_local_crystallization (hs : IsSmoothSubmanifold d M) (hh : IsExtrinsicallyHomogeneous M)
    (hc : IsCompact M) (hne : M.Nonempty) {Λ : UnitLattice d} (hΛ : IsMagicLattice d Λ)
    (huo : d ≠ 2 → GaussianUniversalOptimality Λ) (huniq : d ≠ 2 → GaussianPeriodicUniqueness Λ)
    (X : ∀ N : ℕ, Config M N) (hX : NearOptimalAny M d X) {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) :
    (∃ L : Euc m → Euc m → Euc m, IsInverseExp M ρ₀ L) ∧
    ∀ L : Euc m → Euc m → Euc m, IsInverseExp M ρ₀ L →
      ∃ (T δ : ℕ → ℝ) (E : ∀ N : ℕ, Finset (Fin N)),
        Tendsto T atTop atTop ∧ Tendsto δ atTop (𝓝 0) ∧
        Tendsto (fun N : ℕ => ((E N).card : ℝ) / (N : ℝ)) atTop (𝓝 0) ∧
        ∀ N : ℕ, 2 ≤ N →
          0 < T N ∧ T N / ((N : ℝ) / surfaceArea d M) ^ (1 / (d : ℝ)) < ρ₀ ∧
          ∀ i : Fin N, i ∉ E N →
            ∃ (O : Euc d →ₗᵢ[ℝ] Euc m) (φ : Euc m → Euc m),
              Set.range O = tangentConeAt ℝ M ((X N).1 i) ∧
              Set.BijOn φ
                (rescaledWindow M L (((N : ℝ) / surfaceArea d M) ^ (1 / (d : ℝ))) (T N) (X N).1 ((X N).1 i))
                (O '' (Λ.pointSet ∩ Metric.closedBall 0 (T N))) ∧
              ∀ v ∈ rescaledWindow M L (((N : ℝ) / surfaceArea d M) ^ (1 / (d : ℝ))) (T N) (X N).1
                ((X N).1 i), ‖φ v - v‖ ≤ δ N :=
  ⟨exists_isInverseExp hs hh hc ρ₀,
    fun L hL => local_crystallization hs hh hc hne hΛ (hΛ.gaussianUniversalOptimality huo) huniq X hX hρ₀ L hL⟩

/-- **Theorem 1.1 (3).** Near-optimal point sets on a surface `M` of area `A` are asymptotically regular hexagonal of edge length
`σ_N = √(2A / (√3 N))`, (1.10), for the geodesic and for the chordal distance. -/
theorem theorem_1_1_hexagonal (hs : IsSmoothSubmanifold 2 M) (hh : IsExtrinsicallyHomogeneous M)
    (hc : IsCompact M) (hne : M.Nonempty)
    (X : ∀ N : ℕ, Config M N) (hX : NearOptimalAny M 2 X) :
    IsAsymptoticallyHexagonalOn M (fun N => Real.sqrt (2 * surfaceArea 2 M / (Real.sqrt 3 * N))) X :=
  hexagonal_on_surface hs hh hc hne gaussianUniversalOptimality_triangularLattice X hX

/-- **Corollary 1.2, Gruber's conjecture on the sphere.** Let `X N` be an optimal set of `N` points on the unit sphere of `ℝ^3` for every
`N ≥ 2`, for one of the energies in `IsOptimalSequence`, for example with minimal Coulomb energy. Then `(X N)` is
asymptotically regular hexagonal of edge length `√(8π / (√3 N))`, (1.1), for the geodesic and for the chordal
distance. The second part says that optimal sets exist for all these energies and every `N ≥ 2`. -/
theorem corollary_1_2_gruber_sphere :
    (∀ X : ∀ N : ℕ, Config (unitSphere 2) N, IsOptimalSequence X →
      IsAsymptoticallyHexagonalOn (unitSphere 2) (fun N => Real.sqrt (8 * Real.pi / (Real.sqrt 3 * N))) X) ∧
    ∀ N : ℕ, 2 ≤ N →
      (∀ s : ℝ, 0 < s → ∃ X : Config (unitSphere 2) N, ∀ Y : Config (unitSphere 2) N,
        rieszEnergy s X.1 ≤ rieszEnergy s Y.1) ∧
      (∃ X : Config (unitSphere 2) N, ∀ Y : Config (unitSphere 2) N, logEnergy X.1 ≤ logEnergy Y.1) ∧
      (∀ s : ℝ, -2 < s → s < 0 → ∃ X : Config (unitSphere 2) N, ∀ Y : Config (unitSphere 2) N,
        rieszEnergy s Y.1 ≤ rieszEnergy s X.1) ∧
      ∃ X : Config (unitSphere 2) N, ∀ Y : Config (unitSphere 2) N,
        l2CapDiscrepancySq 2 (surfaceProb 2 (unitSphere 2)) X.1 ≤
          l2CapDiscrepancySq 2 (surfaceProb 2 (unitSphere 2)) Y.1 :=
  ⟨gruber_conjecture_sphere gaussianUniversalOptimality_triangularLattice, exists_optimal_sets_sphere⟩

/-! ### Theorem 1.4: critical and hypersingular energies -/

/-- **Theorem 1.4 (1).** Given the published universal optimality of `Λ` for `d = 8` and `d = 24` (`huo`), the expansion (1.11) of the
optimal energy at the critical exponent `s = d`:
`E_d(M; N) = (ω_d / A) N² log N + C N² + o(N²)`. The constant `C = C_{d,d}(M)` is the limit of
`I_s(M) + A^(-s/d) Z_Λ(s)` as `s` tends to `d` from below. The first part says that the double integral `I_s(M)`
converges for `0 < s < d`. -/
theorem theorem_1_4_critical_energy (hs : IsSmoothSubmanifold d M) (hh : IsExtrinsicallyHomogeneous M)
    (hc : IsCompact M) (hne : M.Nonempty) {Λ : UnitLattice d} (hΛ : IsMagicLattice d Λ)
    (huo : d ≠ 2 → GaussianUniversalOptimality Λ) :
    (∀ s : ℝ, 0 < s → s < d → Integrable (fun p : Euc m × Euc m => ‖p.1 - p.2‖ ^ (-s))
      ((surfaceProb d M).prod (surfaceProb d M))) ∧
    ∃ C : ℝ,
      Tendsto (fun s : ℝ => contRieszEnergy (surfaceProb d M) s +
        surfaceArea d M ^ (-s / (d : ℝ)) * Λ.epsteinZeta s) (𝓝[<] (d : ℝ)) (𝓝 C) ∧
      Tendsto (fun N : ℕ => (optRieszEnergy M (d : ℝ) N -
        unitBallVol d / surfaceArea d M * (N : ℝ) ^ 2 * Real.log N) / (N : ℝ) ^ 2) atTop (𝓝 C) :=
  critical_energy hs hh hc hne hΛ (hΛ.gaussianUniversalOptimality huo)

/-- **The value (1.12) in Theorem 1.4 (1).** The constant `C_{2,2}(S²)`, the limit of `I_s(S²) + A^(-s/2) Z(s)` as
`s` tends to `2` from below, where `A = 4π` is the area of `S²` and `Z` belongs to the triangular lattice, is
`(γ - log(2√3 π)) / 4 + √3 / (4π) · (γ₁(2/3) - γ₁(1/3))`. The first part says that the limits that define the
Stieltjes constants `γ₁(a)` exist for `a > 0`. The second part says that the double integral `I_s(S²)` converges for
`0 < s < 2`. The last part says that `-0.0857684103` is the value rounded to ten decimals. -/
theorem equation_1_12 :
    (∀ a : ℝ, 0 < a → Tendsto (stieltjesSum a) atTop (𝓝 (stieltjesOne a))) ∧
    (∀ s : ℝ, 0 < s → s < 2 → Integrable (fun p : Euc 3 × Euc 3 => ‖p.1 - p.2‖ ^ (-s))
      ((surfaceProb 2 (unitSphere 2)).prod (surfaceProb 2 (unitSphere 2)))) ∧
    Tendsto (fun s : ℝ => contRieszEnergy (surfaceProb 2 (unitSphere 2)) s +
      surfaceArea 2 (unitSphere 2) ^ (-s / 2) * triangularLattice.epsteinZeta s) (𝓝[<] 2)
      (𝓝 sphereEnergyConstant) ∧
    |sphereEnergyConstant + 0.0857684103| < 1 / (2 * 10 ^ 10) := by
  refine ⟨fun a ha => tendsto_stieltjesOne ha, fun s hs0 hs2 => ?_, ?_, abs_sphereEnergyConstant_add_lt⟩
  · exact integrable_riesz_surfaceProb (isSmoothSubmanifold_unitSphere 2) (isExtrinsicallyHomogeneous_unitSphere 2)
      (isCompact_sphere _ _) (unitSphere_nonempty 2) le_rfl hs0 (by exact_mod_cast hs2)
  have h := tendsto_energy_unitSphere_two
  rwa [Nat.cast_ofNat] at h

/-- **Theorem 1.4 (1) for the unit sphere in `ℝ^3`, with the value (1.12).** The minimal energy `E_2(S²; N)` of `N` points is
`N² log N / 4 + C N² + o(N²)` with `C = (γ - log(2√3 π)) / 4 + √3 / (4π) · (γ₁(2/3) - γ₁(1/3))`. -/
theorem theorem_1_4_critical_energy_sphere :
    Tendsto (fun N : ℕ => (optRieszEnergy (unitSphere 2) 2 N - (N : ℝ) ^ 2 * Real.log N / 4) / (N : ℝ) ^ 2)
      atTop (𝓝 sphereEnergyConstant) :=
  critical_energy_unitSphere_two gaussianUniversalOptimality_triangularLattice

/-- **Theorem 1.4 (2).** Given the published universal optimality of `Λ` for `d = 8` and `d = 24` (`huo`), the optimal energy (1.13) for
`s > d`: `E_s(M; N) = A^(-s/d) Z_Λ(s) N^(1 + s/d) + o(N^(1 + s/d))`. Here `Z_Λ(s)` is the convergent sum of
`‖v‖^(-s)` over the nonzero lattice vectors. -/
theorem theorem_1_4_hypersingular_energy (hs : IsSmoothSubmanifold d M) (hh : IsExtrinsicallyHomogeneous M)
    (hc : IsCompact M) (hne : M.Nonempty) {Λ : UnitLattice d} (hΛ : IsMagicLattice d Λ)
    (huo : d ≠ 2 → GaussianUniversalOptimality Λ) {s : ℝ} (hsd : (d : ℝ) < s) :
    Tendsto (fun N : ℕ => optRieszEnergy M s N / (N : ℝ) ^ (1 + s / (d : ℝ))) atTop
      (𝓝 (surfaceArea d M ^ (-s / (d : ℝ)) * Λ.epsteinZetaDirect s)) :=
  hypersingular_energy hs hh hc hne hΛ (hΛ.gaussianUniversalOptimality huo) hsd

/-! ### Proposition 1.5: the disk -/

/-- **Proposition 1.5, Gruber's conjecture fails on the disk.** On the closed unit disk `D` no sequence of
minimizers of the logarithmic energy and no sequence of minimizers of the Coulomb energy is asymptotically
regular hexagonal with the spacing `√(2π / (√3 N))` that belongs to the area `π` of `D`: there are no `ε_N → 0`
and no exceptional sets `E N` of `o(N)` points such that every other point has exactly six other points within
`11/10` of the spacing, in cyclic order, with all distances to it and between neighbors within the factor
`1 ± ε_N` of the spacing. The second part says that minimizers exist for both energies and every `N`. This
proposition uses no hypothesis. -/
theorem proposition_1_5_disk :
    (∀ X : ∀ N : ℕ, Config closedUnitDisk N, IsDiskMinimizingSequence X →
      ¬ ∃ (ε : ℕ → ℝ) (E : ∀ N : ℕ, Finset (Fin N)),
        Tendsto ε atTop (𝓝 0) ∧
        Tendsto (fun N : ℕ => ((E N).card : ℝ) / (N : ℝ)) atTop (𝓝 0) ∧
        ∀ N : ℕ, ∀ i : Fin N, i ∉ E N →
          IsGruberGood (fun x y => ‖x - y‖) (X N).1 (Real.sqrt (2 * Real.pi / (Real.sqrt 3 * N))) (ε N) i) ∧
    ∀ N : ℕ,
      (∃ X : Config closedUnitDisk N, ∀ Y : Config closedUnitDisk N, logEnergy X.1 ≤ logEnergy Y.1) ∧
      ∃ X : Config closedUnitDisk N, ∀ Y : Config closedUnitDisk N, rieszEnergy 1 X.1 ≤ rieszEnergy 1 Y.1 :=
  ⟨gruber_conjecture_fails_on_disk, exists_disk_minimizers⟩

end SphericalCrystallization
