-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SphericalCrystallization.Sphere.Defs
import SphericalCrystallization.Sphere.Measure
import SphericalCrystallization.Sphere.Frame
import Mathlib.Analysis.Real.Sqrt

/-! # Lambert's map from the plane to the two-dimensional sphere -/

public section

namespace SphericalCrystallization

open scoped Topology ENNReal
open MeasureTheory Filter

theorem lambert_apply_zero (w : Euc 2) : lambert w 0 = w 0 * Real.sqrt (1 - ‖w‖ ^ 2 / 4) := by
  simp [lambert]

theorem lambert_apply_one (w : Euc 2) : lambert w 1 = w 1 * Real.sqrt (1 - ‖w‖ ^ 2 / 4) := by
  simp [lambert]

theorem lambert_apply_two (w : Euc 2) : lambert w 2 = 1 - ‖w‖ ^ 2 / 2 := by
  simp [lambert]

theorem norm_sq_two (w : Euc 2) : ‖w‖ ^ 2 = w 0 ^ 2 + w 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp

private theorem norm_sq_three (y : Euc 3) : ‖y‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp

private theorem pole_apply : pole 2 0 = 0 ∧ pole 2 1 = 0 ∧ pole 2 2 = 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [pole, Fin.last]

private theorem sq_sqrt_height {w : Euc 2} (hw : ‖w‖ ≤ 2) :
    Real.sqrt (1 - ‖w‖ ^ 2 / 4) ^ 2 = 1 - ‖w‖ ^ 2 / 4 :=
  Real.sq_sqrt (by nlinarith [norm_nonneg w])

/-- The inverse of Lambert's map. -/
private noncomputable def lambertInv (y : Euc 3) : Euc 2 :=
  (Real.sqrt ((1 + y 2) / 2))⁻¹ • !₂[y 0, y 1]

private theorem lambertInv_lambert {w : Euc 2} (hw : ‖w‖ < 2) : lambertInv (lambert w) = w := by
  have h1 : (1 + lambert w 2) / 2 = 1 - ‖w‖ ^ 2 / 4 := by rw [lambert_apply_two]; ring
  have h2 : 0 < Real.sqrt (1 - ‖w‖ ^ 2 / 4) := Real.sqrt_pos.mpr (by nlinarith [norm_nonneg w])
  rw [lambertInv, h1]
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, lambert_apply_zero]
    rw [mul_comm (w 0), ← mul_assoc, inv_mul_cancel₀ h2.ne', one_mul]
  · simp only [Fin.mk_one, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_one, Matrix.cons_val_zero,
      lambert_apply_one]
    rw [mul_comm (w 1), ← mul_assoc, inv_mul_cancel₀ h2.ne', one_mul]

private theorem lambert_lambertInv {y : Euc 3} (hy : y ∈ unitSphere 2) (hne : y 2 ≠ -1) :
    ‖lambertInv y‖ < 2 ∧ lambert (lambertInv y) = y := by
  have hy1 : ‖y‖ = 1 := by simpa [unitSphere] using hy
  have hs := norm_sq_three y
  rw [hy1] at hs
  have hy2 : -1 < y 2 := by
    refine lt_of_le_of_ne ?_ hne.symm
    nlinarith [sq_nonneg (y 0), sq_nonneg (y 1)]
  have hg0 : 0 < (1 + y 2) / 2 := by linarith
  have hg : 0 < Real.sqrt ((1 + y 2) / 2) := Real.sqrt_pos.mpr hg0
  have hg2 : Real.sqrt ((1 + y 2) / 2) ^ 2 = (1 + y 2) / 2 := Real.sq_sqrt hg0.le
  have hn : ‖lambertInv y‖ ^ 2 = 2 * (1 - y 2) := by
    rw [norm_sq_two]
    simp only [lambertInv, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [mul_pow, mul_pow, ← mul_add, inv_pow, hg2, inv_mul_eq_div, div_eq_iff hg0.ne']
    nlinarith
  have h4 : 1 - ‖lambertInv y‖ ^ 2 / 4 = (1 + y 2) / 2 := by rw [hn]; ring
  refine ⟨by nlinarith [norm_nonneg (lambertInv y)], ?_⟩
  ext i
  fin_cases i
  · change lambert (lambertInv y) 0 = y 0
    rw [lambert_apply_zero, h4]
    simp only [lambertInv, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero]
    field_simp
  · change lambert (lambertInv y) 1 = y 1
    rw [lambert_apply_one, h4]
    simp only [lambertInv, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_one, Matrix.cons_val_zero]
    field_simp
  · change lambert (lambertInv y) 2 = y 2
    rw [lambert_apply_two, hn]; ring

theorem lambert_zero : lambert 0 = pole 2 := by
  obtain ⟨h0, h1, h2⟩ := pole_apply
  ext i
  fin_cases i
  · change lambert 0 0 = pole 2 0; rw [lambert_apply_zero, h0]; simp
  · change lambert 0 1 = pole 2 1; rw [lambert_apply_one, h1]; simp
  · change lambert 0 2 = pole 2 2; rw [lambert_apply_two, h2]; simp

theorem lambert_mem {w : Euc 2} (hw : ‖w‖ ≤ 2) : lambert w ∈ unitSphere 2 := by
  have h := norm_sq_three (lambert w)
  rw [lambert_apply_zero, lambert_apply_one, lambert_apply_two, mul_pow, mul_pow, sq_sqrt_height hw] at h
  have h1 := norm_sq_two w
  have h2 : ‖lambert w‖ ^ 2 = 1 := by
    rw [h]
    have : w 0 ^ 2 * (1 - ‖w‖ ^ 2 / 4) + w 1 ^ 2 * (1 - ‖w‖ ^ 2 / 4) = ‖w‖ ^ 2 * (1 - ‖w‖ ^ 2 / 4) := by
      rw [← add_mul, ← h1]
    rw [this]; ring
  simp only [unitSphere, mem_sphere_zero_iff_norm]
  nlinarith [norm_nonneg (lambert w)]

/-- The chordal distance of `lambert w` from the pole is the norm of `w`. -/
theorem norm_pole_sub_lambert {w : Euc 2} (hw : ‖w‖ ≤ 2) : ‖pole 2 - lambert w‖ = ‖w‖ := by
  have h1 : ‖lambert w‖ = 1 := by simpa [unitSphere] using lambert_mem hw
  have h2 := norm_sub_sq_real (pole 2) (lambert w)
  have h3 : @inner ℝ _ _ (pole 2) (lambert w) = 1 - ‖w‖ ^ 2 / 2 := by
    rw [← lambert_apply_two]; simp [pole, EuclideanSpace.inner_single_left, Fin.last]
  have h4 : ‖pole 2‖ = 1 := by simp [pole]
  rw [h1, h3, h4] at h2
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [h2]; ring

theorem exists_lambert_eq {y : Euc 3} (hy : y ∈ unitSphere 2) (hne : y 2 ≠ -1) :
    ∃ w : Euc 2, ‖w‖ < 2 ∧ lambert w = y := by
  exact ⟨lambertInv y, lambert_lambertInv hy hne⟩

theorem lambert_injOn : Set.InjOn lambert (Metric.ball (0 : Euc 2) 2) := by
  intro w hw w' hw' h
  rw [← lambertInv_lambert (mem_ball_zero_iff.mp hw), h, lambertInv_lambert (mem_ball_zero_iff.mp hw')]

/-- The image of an open set is relatively open in the sphere. -/
theorem lambert_open_image {U : Set (Euc 2)} (hU : IsOpen U) (hU2 : U ⊆ Metric.ball (0 : Euc 2) 2) :
    ∃ V, IsOpen V ∧ lambert '' U = unitSphere 2 ∩ V := by
  have hopen : IsOpen {y : Euc 3 | -1 < y 2} :=
    isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous
  have hcont : ContinuousOn lambertInv {y : Euc 3 | -1 < y 2} := by
    unfold lambertInv
    have hc : Continuous fun y : Euc 3 => y 2 := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous
    have h1 : Continuous fun y : Euc 3 => Real.sqrt ((1 + y 2) / 2) := by fun_prop
    have h2 : Continuous fun y : Euc 3 => (!₂[y 0, y 1] : Euc 2) := by
      refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
      fin_cases i <;> simp <;> fun_prop
    refine (h1.continuousOn.inv₀ fun y hy => ?_).smul h2.continuousOn
    exact (Real.sqrt_pos.mpr (by have : -1 < y 2 := hy; linarith)).ne'
  refine ⟨{y : Euc 3 | -1 < y 2} ∩ lambertInv ⁻¹' U, hcont.isOpen_inter_preimage hopen hU, ?_⟩
  ext y
  constructor
  · rintro ⟨w, hw, rfl⟩
    have hw2 := mem_ball_zero_iff.mp (hU2 hw)
    refine ⟨lambert_mem hw2.le, ?_, ?_⟩
    · change -1 < lambert w 2
      rw [lambert_apply_two]; nlinarith [norm_nonneg w]
    · change lambertInv (lambert w) ∈ U
      rwa [lambertInv_lambert hw2]
  · rintro ⟨hy, hy2, hyU⟩
    exact ⟨lambertInv y, hyU, (lambert_lambertInv hy (ne_of_gt hy2)).2⟩

/-- Near the pole Lambert's map is close to an isometry. -/
theorem lambert_near_isometry {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1 / 2) {w w' : Euc 2} (hw : ‖w‖ ≤ a)
    (hw' : ‖w'‖ ≤ a) :
    (1 - 2 * a) * ‖w - w'‖ ≤ ‖lambert w - lambert w'‖ ∧
      ‖lambert w - lambert w'‖ ≤ (1 + 2 * a) * ‖w - w'‖ := by
  have hw2 : ‖w‖ ≤ 2 := by linarith
  have hw2' : ‖w'‖ ≤ 2 := by linarith
  set g := Real.sqrt (1 - ‖w‖ ^ 2 / 4) with hg
  set g' := Real.sqrt (1 - ‖w'‖ ^ 2 / 4) with hg'
  have hgs : g ^ 2 = 1 - ‖w‖ ^ 2 / 4 := sq_sqrt_height hw2
  have hgs' : g' ^ 2 = 1 - ‖w'‖ ^ 2 / 4 := sq_sqrt_height hw2'
  have hn := norm_nonneg w
  have hn' := norm_nonneg w'
  have hg0 : 0 ≤ g := Real.sqrt_nonneg _
  have hg0' : 0 ≤ g' := Real.sqrt_nonneg _
  have hD := norm_nonneg (w - w')
  have hwa : ‖w‖ ^ 2 ≤ a ^ 2 := by gcongr
  have hwa' : ‖w'‖ ^ 2 ≤ a ^ 2 := by gcongr
  have ha2 : a ^ 2 ≤ a / 2 := by nlinarith
  have hg1 : g ≤ 1 := by nlinarith [sq_nonneg ‖w‖]
  have hglow : 1 - a ^ 2 / 4 ≤ g := by nlinarith
  have hglow' : 1 - a ^ 2 / 4 ≤ g' := by nlinarith
  have hdn : |‖w‖ - ‖w'‖| ≤ ‖w - w'‖ := abs_norm_sub_norm_le w w'
  have hdsq : |‖w‖ ^ 2 - ‖w'‖ ^ 2| ≤ 2 * a * ‖w - w'‖ := by
    rw [sq_sub_sq, abs_mul, abs_of_nonneg (by linarith)]
    exact mul_le_mul (by linarith) hdn (abs_nonneg _) (by linarith)
  have hgg : |g - g'| ≤ a / 2 * ‖w - w'‖ := by
    have h1 : (g + g') * (g - g') = -(‖w‖ ^ 2 - ‖w'‖ ^ 2) / 4 := by
      rw [← sq_sub_sq, hgs, hgs']; ring
    have h2 : (g + g') * |g - g'| = |‖w‖ ^ 2 - ‖w'‖ ^ 2| / 4 := by
      rw [← abs_of_nonneg (by linarith : 0 ≤ g + g'), ← abs_mul, h1, abs_div, abs_neg]; norm_num
    nlinarith [abs_nonneg (g - g')]
  -- compare with the flat inclusion of the plane
  have e : lambert w - lambert w' - addZero 2 (w - w') =
      addZero 2 ((g - 1) • (w - w') + (g - g') • w') +
        (-(‖w‖ ^ 2 - ‖w'‖ ^ 2) / 2) • pole 2 := by
    obtain ⟨h0, h1, h2⟩ := pole_apply
    have a0 : ∀ u : Euc 2, addZero 2 u 0 = u 0 := fun u => addZero_castSucc u 0
    have a1 : ∀ u : Euc 2, addZero 2 u 1 = u 1 := fun u => addZero_castSucc u 1
    have a2 : ∀ u : Euc 2, addZero 2 u 2 = 0 := fun u => addZero_last u
    ext i
    fin_cases i
    · change lambert w 0 - lambert w' 0 - addZero 2 (w - w') 0 =
        addZero 2 ((g - 1) • (w - w') + (g - g') • w') 0 + (-(‖w‖ ^ 2 - ‖w'‖ ^ 2) / 2) * pole 2 0
      rw [lambert_apply_zero, lambert_apply_zero, a0, a0, h0, ← hg, ← hg']
      simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    · change lambert w 1 - lambert w' 1 - addZero 2 (w - w') 1 =
        addZero 2 ((g - 1) • (w - w') + (g - g') • w') 1 + (-(‖w‖ ^ 2 - ‖w'‖ ^ 2) / 2) * pole 2 1
      rw [lambert_apply_one, lambert_apply_one, a1, a1, h1, ← hg, ← hg']
      simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    · change lambert w 2 - lambert w' 2 - addZero 2 (w - w') 2 =
        addZero 2 ((g - 1) • (w - w') + (g - g') • w') 2 + (-(‖w‖ ^ 2 - ‖w'‖ ^ 2) / 2) * pole 2 2
      rw [lambert_apply_two, lambert_apply_two, a2, a2, h2]
      ring
  have hbound : ‖lambert w - lambert w' - addZero 2 (w - w')‖ ≤ 2 * a * ‖w - w'‖ := by
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_addZero, norm_smul, norm_pole, mul_one, Real.norm_eq_abs, abs_div, abs_neg, abs_two]
    have h3 := norm_add_le ((g - 1) • (w - w')) ((g - g') • w')
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonpos (by linarith)] at h3
    have h4 : -(g - 1) * ‖w - w'‖ ≤ a ^ 2 / 4 * ‖w - w'‖ := by gcongr; linarith
    have h5 : |g - g'| * ‖w'‖ ≤ a / 2 * ‖w - w'‖ * a :=
      mul_le_mul hgg hw' hn' (by positivity)
    nlinarith
  have h6 : ‖addZero 2 (w - w')‖ = ‖w - w'‖ := norm_addZero _
  constructor
  · have h7 := norm_sub_norm_le (addZero 2 (w - w')) (addZero 2 (w - w') - (lambert w - lambert w'))
    rw [sub_sub_cancel, norm_sub_rev (addZero 2 (w - w')) (lambert w - lambert w'), h6] at h7
    linarith
  · have h7 := norm_le_norm_sub_add (lambert w - lambert w') (addZero 2 (w - w'))
    rw [h6] at h7
    linarith

end SphericalCrystallization
