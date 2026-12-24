-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SphericalCrystallization.Core.Basic
import SphericalCrystallization.Manifold.Main
import SphericalCrystallization.Manifold.SphereExample
import SphericalCrystallization.Sphere.Measure
import SphericalCrystallization.Sphere.Optimizers
import SphericalCrystallization.Theorems.T09_GruberStolarsky

/-!
# Gruber's conjecture on the sphere (Corollary 1.2)

Optimal sets of points on the unit sphere `S^2 ⊂ ℝ^3` are near-optimal, so they are asymptotically regular
hexagonal by Theorem 1.1 (3). This holds for the Riesz energies with every exponent `s > 0`, for the logarithmic
energy, for the sums of powers of distances with `-2 < s < 0`, and for the `L^2` spherical cap discrepancy.
-/

public section

namespace SphericalCrystallization

open scoped Topology ENNReal
open MeasureTheory Filter

private theorem optRieszEnergy_eq_of_isLeast {m N : ℕ} {M : Set (Euc m)} {s : ℝ} (hs : 0 < s) {X : Config M N}
    (hX : ∀ Y : Config M N, rieszEnergy s X.1 ≤ rieszEnergy s Y.1) :
    optRieszEnergy M s N = rieszEnergy s X.1 := by
  rw [optRieszEnergy, ite_eq_left hs]
  refine IsLeast.csInf_eq ⟨⟨X, rfl⟩, ?_⟩
  rintro _ ⟨Y, rfl⟩
  exact hX Y

private theorem optRieszEnergy_eq_of_isGreatest {m N : ℕ} {M : Set (Euc m)} {s : ℝ} (hs : s < 0)
    {X : Config M N} (hX : ∀ Y : Config M N, rieszEnergy s Y.1 ≤ rieszEnergy s X.1) :
    optRieszEnergy M s N = rieszEnergy s X.1 := by
  rw [optRieszEnergy, ite_eq_right hs.le.not_gt]
  refine IsGreatest.csSup_eq ⟨⟨X, rfl⟩, ?_⟩
  rintro _ ⟨Y, rfl⟩
  exact hX Y

/-- Exact optimizers are near-optimal. -/
private theorem nearOptimalRiesz_of_eq {m : ℕ} {M : Set (Euc m)} (d : ℕ) (s : ℝ) {X : ∀ N : ℕ, Config M N}
    (h : ∀ N : ℕ, 2 ≤ N → optRieszEnergy M s N = rieszEnergy s (X N).1) :
    NearOptimalRiesz M d s X := by
  unfold NearOptimalRiesz
  split_ifs
  all_goals
    refine Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [eventually_ge_atTop 2] with N hN
    rw [h N hN, sub_self, zero_div]

private theorem surfaceProb_eq :
    surfaceProb 2 (unitSphere 2) = (sphereVol 2 (unitSphere 2))⁻¹ • sphereVol 2 := by
  rw [surfaceProb, surfaceMeasure_unitSphere_two]

private theorem surfaceProb_compl : surfaceProb 2 (unitSphere 2) (unitSphere 2)ᶜ = 0 := by
  rw [surfaceProb_eq, Measure.smul_apply, sphereVol_compl, smul_zero]

private theorem surfaceProb_map (U : Euc (2 + 1) ≃ₗᵢ[ℝ] Euc (2 + 1)) :
    Measure.map U (surfaceProb 2 (unitSphere 2)) = surfaceProb 2 (unitSphere 2) := by
  rw [surfaceProb_eq, Measure.map_smul _ U.continuous.measurable.aemeasurable, sphereVol_map_isometry]

private theorem isProbabilityMeasure_surfaceProb : IsProbabilityMeasure (surfaceProb 2 (unitSphere 2)) := by
  refine ⟨?_⟩
  have huniv : sphereVol 2 Set.univ = sphereVol 2 (unitSphere 2) := by
    rw [← Set.union_compl_self (unitSphere 2)]
    refine le_antisymm ((measure_union_le _ _).trans ?_) (measure_mono Set.subset_union_left)
    rw [sphereVol_compl, add_zero]
  have hfin := isFiniteMeasure_sphereVol 2
  rw [surfaceProb_eq, Measure.smul_apply, huniv, smul_eq_mul,
    ENNReal.inv_mul_cancel (sphereVol_unitSphere_pos 2).ne' (measure_ne_top _ _)]

/-- Small cap discrepancy means near-optimal sums of distances. -/
private theorem nearOptimalRiesz_of_capDiscrepancy
    {S : Set (Euc (2 + 1))} (hS : S = unitSphere 2) {σ : Measure (Euc (2 + 1))}
    (hσ : ∀ U : Euc (2 + 1) ≃ₗᵢ[ℝ] Euc (2 + 1), Measure.map U σ = σ) (H : HomogeneousManifold 2 (2 + 1))
    (hcar : H.carrier = S) (hH : H.probMeasure = σ) (X : ∀ N : ℕ, Config S N)
    (h : ∀ N : ℕ, 2 ≤ N → optL2CapDiscrepancySq 2 σ N = l2CapDiscrepancySq 2 σ (X N).1) :
    NearOptimalRiesz S 2 (-1) X := by
  subst hcar hH
  refine t09_part5_discrepancy_to_near_optimal 2 triangularLattice H X rfl hS hσ
    (Tendsto.congr' ?_ tendsto_const_nhds)
  filter_upwards [eventually_ge_atTop 2] with N hN
  rw [h N hN, sub_self, zero_mul]

/-- Optimal sequences on `S^2` are near-optimal. -/
theorem IsOptimalSequence.nearOptimalAny {X : ∀ N : ℕ, Config (unitSphere 2) N}
    (hX : IsOptimalSequence X) :
    NearOptimalAny (unitSphere 2) 2 X := by
  rcases hX with ⟨s, hs, h⟩ | h | ⟨s, hs2, hs, h⟩ | h
  · exact Or.inl ⟨s, by linarith, hs.ne', nearOptimalRiesz_of_eq 2 s fun N hN =>
      optRieszEnergy_eq_of_isLeast hs (h N hN)⟩
  · refine Or.inr (Tendsto.congr' ?_ tendsto_const_nhds)
    filter_upwards [eventually_ge_atTop 2] with N hN
    have h1 : optLogEnergy (unitSphere 2) N = logEnergy (X N).1 := by
      refine IsLeast.csInf_eq ⟨⟨X N, rfl⟩, ?_⟩
      rintro _ ⟨Y, rfl⟩
      exact h N hN Y
    rw [h1, sub_self, zero_div]
  · exact Or.inl ⟨s, hs2, hs.ne, nearOptimalRiesz_of_eq 2 s fun N hN =>
      optRieszEnergy_eq_of_isGreatest hs (h N hN)⟩
  · obtain ⟨-, -, H, hcar, hvol, -⟩ := exists_homogeneousManifold one_le_two (isSmoothSubmanifold_unitSphere 2)
      (isExtrinsicallyHomogeneous_unitSphere 2) (isCompact_sphere _ _) (unitSphere_nonempty 2)
    refine Or.inl ⟨-1, by norm_num, by norm_num, nearOptimalRiesz_of_capDiscrepancy rfl surfaceProb_map H hcar
      (by rw [H.probMeasure_eq (by rw [hcar, hvol]), hcar]) X fun N hN => ?_⟩
    refine IsLeast.csInf_eq ⟨⟨X N, rfl⟩, ?_⟩
    rintro _ ⟨Y, rfl⟩
    exact h N hN Y

/-- **Corollary 1.2.** Optimal sets of points on the unit sphere of `ℝ^3` are asymptotically regular hexagonal of
edge length `√(8π / (√3 N))`. -/
theorem gruber_conjecture_sphere (huo : GaussianUniversalOptimality triangularLattice)
    (X : ∀ N : ℕ, Config (unitSphere 2) N) (hX : IsOptimalSequence X) :
    IsAsymptoticallyHexagonalOn (unitSphere 2) (fun N => Real.sqrt (8 * Real.pi / (Real.sqrt 3 * N))) X := by
  have h := hexagonal_on_surface (isSmoothSubmanifold_unitSphere 2) (isExtrinsicallyHomogeneous_unitSphere 2)
    (isCompact_sphere _ _) (unitSphere_nonempty 2) huo X hX.nearOptimalAny
  rw [surfaceArea_unitSphere_two, ← mul_assoc, show (2 : ℝ) * 4 = 8 by norm_num] at h
  exact h

private theorem exists_minimizer_capDiscrepancy {N : ℕ} (hN : 2 ≤ N) :
    ∃ X : Config (unitSphere 2) N, ∀ Y : Config (unitSphere 2) N,
      l2CapDiscrepancySq 2 (surfaceProb 2 (unitSphere 2)) X.1 ≤
        l2CapDiscrepancySq 2 (surfaceProb 2 (unitSphere 2)) Y.1 := by
  have := isProbabilityMeasure_surfaceProb
  obtain ⟨X, hX⟩ := exists_maximizer_riesz one_le_two (s := -1) (by norm_num) (by norm_num) N
  have h := t09_part4_stolarsky 2 (surfaceProb 2 (unitSphere 2)) le_rfl surfaceProb_compl surfaceProb_map
  have hκ : 0 < stolarskyKappa 2 := by
    unfold stolarskyKappa
    have h1 : 0 < Real.Gamma (((2 : ℕ) + 1 : ℝ) / 2) := Real.Gamma_pos_of_pos (by norm_num)
    have h2 : 0 < Real.Gamma (((2 : ℕ) : ℝ) / 2) := Real.Gamma_pos_of_pos (by norm_num)
    positivity
  refine ⟨X, fun Y => ?_⟩
  rw [(h N X hN).1, (h N Y hN).1]
  gcongr
  exact hX Y

/-- Optimal sets of `N` points exist for all energies of Corollary 1.2, for every `N ≥ 2`. -/
theorem exists_optimal_sets_sphere (N : ℕ) (hN : 2 ≤ N) :
    (∀ s : ℝ, 0 < s → ∃ X : Config (unitSphere 2) N, ∀ Y : Config (unitSphere 2) N,
      rieszEnergy s X.1 ≤ rieszEnergy s Y.1) ∧
    (∃ X : Config (unitSphere 2) N, ∀ Y : Config (unitSphere 2) N, logEnergy X.1 ≤ logEnergy Y.1) ∧
    (∀ s : ℝ, -2 < s → s < 0 → ∃ X : Config (unitSphere 2) N, ∀ Y : Config (unitSphere 2) N,
      rieszEnergy s Y.1 ≤ rieszEnergy s X.1) ∧
    ∃ X : Config (unitSphere 2) N, ∀ Y : Config (unitSphere 2) N,
      l2CapDiscrepancySq 2 (surfaceProb 2 (unitSphere 2)) X.1 ≤
        l2CapDiscrepancySq 2 (surfaceProb 2 (unitSphere 2)) Y.1 :=
  ⟨fun _ hs => exists_minimizer_riesz one_le_two hs N, exists_minimizer_log one_le_two N,
    fun _ hs2 hs => exists_maximizer_riesz one_le_two hs2 hs N, exists_minimizer_capDiscrepancy hN⟩

end SphericalCrystallization
