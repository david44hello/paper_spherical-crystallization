-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SphericalCrystallization.Sphere.Defs
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! # The surface measure of the unit sphere -/

public section

namespace SphericalCrystallization

open scoped BigOperators Topology ENNReal Pointwise
open MeasureTheory Filter

private theorem sphere_cone_eq (d : ℕ) (A : Set (Euc (d + 1))) :
    Set.Ioo (0 : ℝ) 1 •
        (Subtype.val '' (Subtype.val ⁻¹' A :
          Set (Metric.sphere (0 : Euc (d + 1)) 1))) =
      {x : Euc (d + 1) | x ≠ 0 ∧ ‖x‖ < 1 ∧ ‖x‖⁻¹ • x ∈ A} := by
  ext x
  constructor
  · rintro ⟨r, hr, y, ⟨z, hz, rfl⟩, rfl⟩
    have hnz : ‖(z : Euc (d + 1))‖ = 1 := by
      simpa only [Metric.mem_sphere, dist_zero_right] using z.property
    have hnorm : ‖r • (z : Euc (d + 1))‖ = r := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr.1, hnz, mul_one]
    refine ⟨?_, ?_, ?_⟩
    · apply norm_ne_zero_iff.mp
      rw [hnorm]
      exact ne_of_gt hr.1
    · simpa only [hnorm] using hr.2
    · rw [hnorm, smul_smul, inv_mul_cancel₀ (ne_of_gt hr.1), one_smul]
      exact hz
  · rintro ⟨hx0, hlt, hxA⟩
    refine ⟨‖x‖, ⟨norm_pos_iff.mpr hx0, hlt⟩, ‖x‖⁻¹ • x, ?_, ?_⟩
    · have hnorm : ‖‖x‖⁻¹ • x‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (inv_nonneg.mpr (norm_nonneg x)),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx0)]
      refine ⟨⟨‖x‖⁻¹ • x, ?_⟩, ?_, rfl⟩
      · simpa only [Metric.mem_sphere, dist_zero_right] using hnorm
      · exact hxA
    · change ‖x‖ • (‖x‖⁻¹ • x) = x
      rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx0), one_smul]

/-- The surface measure of `A` is `d + 1` times the volume of the open cone over `A` in the unit ball. -/
theorem sphereVol_apply (d : ℕ) {A : Set (Euc (d + 1))} (hA : MeasurableSet A) :
    sphereVol d A =
      ((d + 1 : ℕ) : ℝ≥0∞) * volume {x : Euc (d + 1) | x ≠ 0 ∧ ‖x‖ < 1 ∧ ‖x‖⁻¹ • x ∈ A} := by
  unfold sphereVol
  rw [Measure.map_apply measurable_subtype_coe hA]
  rw [(volume : Measure (Euc (d + 1))).toSphere_apply'
    (hA.preimage measurable_subtype_coe)]
  rw [finrank_euclideanSpace_fin, sphere_cone_eq d A]

theorem isFiniteMeasure_sphereVol (d : ℕ) : IsFiniteMeasure (sphereVol d) := by
  unfold sphereVol
  infer_instance

theorem sphereVol_compl (d : ℕ) : sphereVol d (unitSphere d)ᶜ = 0 := by
  have hS : MeasurableSet (unitSphere d) := by
    exact Metric.isClosed_sphere.measurableSet
  unfold sphereVol
  rw [Measure.map_apply measurable_subtype_coe hS.compl]
  have hpre :
      (Subtype.val ⁻¹' (unitSphere d)ᶜ :
        Set (Metric.sphere (0 : Euc (d + 1)) 1)) = ∅ := by
    ext x
    constructor
    · intro hx
      exact (hx x.property).elim
    · intro hx
      exact hx.elim
  rw [hpre, measure_empty]

private theorem sphere_unit_cone_eq (d : ℕ) :
    {x : Euc (d + 1) | x ≠ 0 ∧ ‖x‖ < 1 ∧ ‖x‖⁻¹ • x ∈ unitSphere d} =
      Metric.ball (0 : Euc (d + 1)) 1 \ {0} := by
  ext x
  constructor
  · rintro ⟨hx, hlt, _⟩
    constructor
    · simpa only [Metric.mem_ball, dist_zero_right] using hlt
    · simpa only [Set.mem_singleton_iff] using hx
  · rintro ⟨hball, hx⟩
    have hx0 : x ≠ 0 := by
      simpa only [Set.mem_singleton_iff] using hx
    refine ⟨hx0, ?_, ?_⟩
    · simpa only [Metric.mem_ball, dist_zero_right] using hball
    · have hnorm : ‖‖x‖⁻¹ • x‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (inv_nonneg.mpr (norm_nonneg x)),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx0)]
      simpa only [unitSphere, Metric.mem_sphere, dist_zero_right] using hnorm

theorem sphereVol_unitSphere_pos (d : ℕ) : 0 < sphereVol d (unitSphere d) := by
  have hS : MeasurableSet (unitSphere d) := by
    exact Metric.isClosed_sphere.measurableSet
  have hzero : (volume : Measure (Euc (d + 1))) {0} = 0 := by
    simp
  have hball :
      0 < (volume : Measure (Euc (d + 1))) (Metric.ball (0 : Euc (d + 1)) 1) := by
    apply bot_lt_iff_ne_bot.mpr
    exact Metric.isOpen_ball.measure_ne_zero volume
      ⟨0, Metric.mem_ball_self zero_lt_one⟩
  rw [sphereVol_apply d hS, sphere_unit_cone_eq d, measure_diff_null hzero]
  positivity

/-- The area of the unit sphere in `ℝ^3` is `4π`. -/
theorem sphereVol_two_unitSphere : sphereVol 2 (unitSphere 2) = ENNReal.ofReal (4 * Real.pi) := by
  have hS : MeasurableSet (unitSphere 2) := by
    exact Metric.isClosed_sphere.measurableSet
  have hzero : (volume : Measure (Euc 3)) {0} = 0 := by
    simp
  calc
    sphereVol 2 (unitSphere 2) =
        (3 : ℝ≥0∞) * ENNReal.ofReal (Real.pi * 4 / 3) := by
      rw [sphereVol_apply 2 hS, sphere_unit_cone_eq 2, measure_diff_null hzero,
        EuclideanSpace.volume_ball_fin_three]
      norm_num
    _ = ENNReal.ofReal ((3 : ℝ) * (Real.pi * 4 / 3)) := by
      rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3)]
      norm_num
    _ = ENNReal.ofReal (4 * Real.pi) := by
      congr 1
      ring

/-- The surface measure is invariant under linear isometries. -/
theorem sphereVol_map_isometry (d : ℕ) (U : Euc (d + 1) ≃ₗᵢ[ℝ] Euc (d + 1)) :
    Measure.map U (sphereVol d) = sphereVol d := by
  have hU : MeasurePreserving U
      (volume : Measure (Euc (d + 1))) (volume : Measure (Euc (d + 1))) :=
    U.measurePreserving
  apply Measure.ext
  intro A hA
  rw [Measure.map_apply U.continuous.measurable hA,
    sphereVol_apply d (hA.preimage U.continuous.measurable),
    sphereVol_apply d hA]
  apply congrArg (fun v : ℝ≥0∞ => ((d + 1 : ℕ) : ℝ≥0∞) * v)
  have hm : Measurable (fun x : Euc (d + 1) => ‖x‖⁻¹ • x) :=
    measurable_norm.inv.smul measurable_id
  have hB :
      MeasurableSet {x : Euc (d + 1) | x ≠ 0 ∧ ‖x‖ < 1 ∧ ‖x‖⁻¹ • x ∈ A} := by
    exact isClosed_singleton.measurableSet.compl.inter
      ((isOpen_lt continuous_norm continuous_const).measurableSet.inter
        (hA.preimage hm))
  have hcone :
      {x : Euc (d + 1) | x ≠ 0 ∧ ‖x‖ < 1 ∧ ‖x‖⁻¹ • x ∈ U ⁻¹' A} =
        U ⁻¹' {x : Euc (d + 1) | x ≠ 0 ∧ ‖x‖ < 1 ∧ ‖x‖⁻¹ • x ∈ A} := by
    ext x
    have hzero : U x ≠ 0 ↔ x ≠ 0 := by
      constructor
      · intro hx hx0
        apply hx
        rw [hx0, map_zero]
      · intro hx hUx
        apply hx
        apply U.injective
        simpa only [map_zero] using hUx
    simp only [Set.mem_setOf_eq, Set.mem_preimage, U.norm_map, hzero, map_smul]
  rw [hcone, ← Measure.map_apply U.continuous.measurable hB, hU.map_eq]

theorem image_unitSphere (d : ℕ) (U : Euc (d + 1) ≃ₗᵢ[ℝ] Euc (d + 1)) :
    U '' unitSphere d = unitSphere d := by
  have hmem : ∀ z : Euc (d + 1), z ∈ unitSphere d ↔ ‖z‖ = 1 := by
    intro z
    simp only [unitSphere, Metric.mem_sphere, dist_zero_right]
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    apply (hmem _).2
    rw [U.norm_map]
    exact (hmem _).1 hw
  · intro hz
    refine ⟨U.symm z, ?_, U.apply_symm_apply z⟩
    apply (hmem _).2
    rw [U.symm.norm_map]
    exact (hmem _).1 hz

/-- Linear isometries act transitively on the unit sphere. -/
theorem exists_isometry_apply_eq (d : ℕ) {x y : Euc (d + 1)} (hx : x ∈ unitSphere d)
    (hy : y ∈ unitSphere d) : ∃ U : Euc (d + 1) ≃ₗᵢ[ℝ] Euc (d + 1), U x = y := by
  refine ⟨(ℝ ∙ (x - y))ᗮ.reflection, ?_⟩
  apply Submodule.reflection_sub
  have hxnorm : ‖x‖ = 1 := by
    simpa only [unitSphere, Metric.mem_sphere, dist_zero_right] using hx
  have hynorm : ‖y‖ = 1 := by
    simpa only [unitSphere, Metric.mem_sphere, dist_zero_right] using hy
  exact hxnorm.trans hynorm.symm

end SphericalCrystallization
