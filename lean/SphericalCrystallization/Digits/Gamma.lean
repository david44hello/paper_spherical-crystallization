-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

/-! # Euler's constant to eleven digits -/

public section

noncomputable section

namespace SphericalCrystallization

open Filter
open scoped Topology

private def eulerCorrection (x : ℝ) : ℝ :=
  1 / (2 * x) - 1 / (12 * x ^ 2) +
    1 / (120 * x ^ 4) - 1 / (252 * x ^ 6)

private lemma harmonic_sixteen_rat :
    harmonic 16 = (2436559 : ℚ) / 720720 := by
  norm_num [harmonic, Finset.sum_range_succ]

private lemma harmonic_sixteen_real :
    (harmonic 16 : ℝ) = (2436559 : ℝ) / 720720 := by
  rw [harmonic_sixteen_rat]
  norm_num

private lemma log_sixteen :
    Real.log 16 = 4 * Real.log 2 := by
  calc
    Real.log (16 : ℝ) = Real.log ((2 : ℝ) ^ (4 : ℕ)) := by norm_num
    _ = 4 * Real.log 2 := by
      rw [Real.log_pow] <;> norm_num

private lemma remainder_sixteen_lt :
    (1 : ℝ) / (240 * 16 ^ 8) < 1 / 10 ^ 12 := by
  norm_num

private lemma eulerCorrection_hasDerivAt {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt eulerCorrection
      (-1 / (2 * x ^ 2) + 1 / (6 * x ^ 3) -
        1 / (30 * x ^ 5) + 1 / (42 * x ^ 7)) x := by
  have h2 := (hasDerivAt_const x (1 : ℝ)).div
    ((hasDerivAt_id x).const_mul (2 : ℝ))
    (mul_ne_zero (by norm_num) hx)
  have h12 := (hasDerivAt_const x (1 : ℝ)).div
    ((hasDerivAt_pow 2 x).const_mul (12 : ℝ))
    (mul_ne_zero (by norm_num) (pow_ne_zero 2 hx))
  have h120 := (hasDerivAt_const x (1 : ℝ)).div
    ((hasDerivAt_pow 4 x).const_mul (120 : ℝ))
    (mul_ne_zero (by norm_num) (pow_ne_zero 4 hx))
  have h252 := (hasDerivAt_const x (1 : ℝ)).div
    ((hasDerivAt_pow 6 x).const_mul (252 : ℝ))
    (mul_ne_zero (by norm_num) (pow_ne_zero 6 hx))
  convert ((h2.sub h12).add h120).sub h252 using 1 <;>
    first
    | (funext y; rfl)
    | (dsimp [eulerCorrection]; field_simp [hx] <;> ring)

private lemma eulerCorrection_tendsto_zero :
    Tendsto eulerCorrection atTop (𝓝 0) := by
  have h : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero
  have hsum := (((h.div_const (2 : ℝ)).sub
    ((h.pow 2).div_const (12 : ℝ))).add
    ((h.pow 4).div_const (120 : ℝ))).sub
    ((h.pow 6).div_const (252 : ℝ))
  convert hsum using 1 <;>
    first
    | (funext x
       simp only [eulerCorrection, div_eq_mul_inv, mul_inv_rev, inv_pow, one_mul] <;>
         ring)
    | norm_num

/-- The drop in the upper corrected harmonic sequence. -/
private def eulerStep (x : ℝ) : ℝ :=
  Real.log (x + 1) - Real.log x - 1 / (x + 1) +
    eulerCorrection (x + 1) - eulerCorrection x

/-- The drop in the lower corrected harmonic sequence. -/
private def eulerLowerStep (x : ℝ) : ℝ :=
  eulerStep x + 1 / (240 * (x + 1) ^ 8) - 1 / (240 * x ^ 8)

private lemma eulerStep_hasDerivAt {x : ℝ} (hx : 0 < x) :
    HasDerivAt eulerStep
      (-(63 * x ^ 4 + 126 * x ^ 3 + 98 * x ^ 2 + 35 * x + 5) /
        (210 * x ^ 7 * (x + 1) ^ 7)) x := by
  have hx0 : x ≠ 0 := ne_of_gt hx
  have hx1 : x + 1 ≠ 0 := ne_of_gt (by linarith)
  have hlog1 := ((hasDerivAt_id x).add_const (1 : ℝ)).log hx1
  have hlog0 := (hasDerivAt_id x).log hx0
  have hrecip := (hasDerivAt_const x (1 : ℝ)).div
    ((hasDerivAt_id x).add_const (1 : ℝ)) hx1
  have hcorr1 := (eulerCorrection_hasDerivAt hx1).comp x
    ((hasDerivAt_id x).add_const (1 : ℝ))
  have hcorr0 := eulerCorrection_hasDerivAt hx0
  convert (((hlog1.sub hlog0).sub hrecip).add hcorr1).sub hcorr0 using 1 <;>
    first
    | (funext y; rfl)
    | (dsimp [eulerStep]; field_simp [hx0, hx1] <;> ring)

private lemma eulerLowerStep_hasDerivAt {x : ℝ} (hx : 0 < x) :
    HasDerivAt eulerLowerStep
      ((175 * x ^ 6 + 525 * x ^ 5 + 709 * x ^ 4 +
          543 * x ^ 3 + 247 * x ^ 2 + 63 * x + 7) /
        (210 * x ^ 9 * (x + 1) ^ 9)) x := by
  have hx0 : x ≠ 0 := ne_of_gt hx
  have hx1 : x + 1 ≠ 0 := ne_of_gt (by linarith)
  have hpow1 := ((hasDerivAt_pow 8 (x + 1)).comp x
    ((hasDerivAt_id x).add_const (1 : ℝ))).const_mul (240 : ℝ)
  have hpow0 := (hasDerivAt_pow 8 x).const_mul (240 : ℝ)
  have hrecip1 := (hasDerivAt_const x (1 : ℝ)).div hpow1
    (mul_ne_zero (by norm_num) (pow_ne_zero 8 hx1))
  have hrecip0 := (hasDerivAt_const x (1 : ℝ)).div hpow0
    (mul_ne_zero (by norm_num) (pow_ne_zero 8 hx0))
  convert ((eulerStep_hasDerivAt hx).add hrecip1).sub hrecip0 using 1 <;>
    first
    | (funext y; rfl)
    | (dsimp [eulerLowerStep]; field_simp [hx0, hx1] <;> ring)

private lemma eulerStep_deriv_nonpos {x : ℝ} (hx : 0 < x) :
    deriv eulerStep x ≤ 0 := by
  rw [(eulerStep_hasDerivAt hx).deriv]
  apply div_nonpos_of_nonpos_of_nonneg
  · exact neg_nonpos.mpr (by positivity)
  · positivity

private lemma eulerLowerStep_deriv_nonneg {x : ℝ} (hx : 0 < x) :
    0 ≤ deriv eulerLowerStep x := by
  rw [(eulerLowerStep_hasDerivAt hx).deriv]
  exact div_nonneg (by positivity) (by positivity)

private lemma eulerRemainder_tendsto_zero :
    Tendsto (fun x : ℝ => 1 / (240 * x ^ 8)) atTop (𝓝 0) := by
  have h : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero
  have hdiv := (h.pow 8).div_const (240 : ℝ)
  convert hdiv using 1 <;>
    first
    | (funext x
       simp only [div_eq_mul_inv, mul_inv_rev, inv_pow, one_mul] <;> ring)
    | norm_num

private lemma eulerStep_tendsto_zero :
    Tendsto eulerStep atTop (𝓝 0) := by
  have hinv : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero
  have hone : Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (𝓝 1) :=
    tendsto_const_nhds
  have harg : Tendsto (fun x : ℝ => 1 + x⁻¹) atTop (𝓝 1) := by
    simpa only [add_zero] using hone.add hinv
  have hlog : Tendsto (fun x : ℝ => Real.log (1 + x⁻¹)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.log_one] using
      (Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp harg
  have hlogdiff :
      Tendsto (fun x : ℝ => Real.log (x + 1) - Real.log x) atTop (𝓝 0) := by
    apply Filter.Tendsto.congr' ?_ hlog
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hx0 : x ≠ 0 := ne_of_gt hx
    have hx1 : x + 1 ≠ 0 := ne_of_gt (by linarith)
    have heq : Real.log (x + 1) - Real.log x = Real.log (1 + x⁻¹) := by
      rw [← Real.log_div hx1 hx0]
      congr 1
      field_simp [hx0] <;> ring
    first
    | exact heq
    | exact heq.symm
  have hshift : Tendsto (fun x : ℝ => x + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_id
  have hrecip := hinv.comp hshift
  have h := (((hlogdiff.sub hrecip).add
    (eulerCorrection_tendsto_zero.comp hshift)).sub
    eulerCorrection_tendsto_zero)
  change Tendsto
    (fun x : ℝ => Real.log (x + 1) - Real.log x - 1 / (x + 1) +
      eulerCorrection (x + 1) - eulerCorrection x) atTop (𝓝 0)
  simpa only [Function.comp_def, one_div, sub_zero, add_zero] using h

private lemma eulerLowerStep_tendsto_zero :
    Tendsto eulerLowerStep atTop (𝓝 0) := by
  have hshift : Tendsto (fun x : ℝ => x + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_id
  have h := (eulerStep_tendsto_zero.add
    (eulerRemainder_tendsto_zero.comp hshift)).sub
    eulerRemainder_tendsto_zero
  change Tendsto
    (fun x : ℝ => eulerStep x + 1 / (240 * (x + 1) ^ 8) -
      1 / (240 * x ^ 8)) atTop (𝓝 0)
  simpa only [Function.comp_def, add_zero, sub_zero] using h

private lemma eulerStep_nonneg {x : ℝ} (hx : 0 < x) :
    0 ≤ eulerStep x := by
  have hdiff : DifferentiableOn ℝ eulerStep (Set.Ioi (0 : ℝ)) :=
    fun y hy =>
      (eulerStep_hasDerivAt hy).differentiableAt.differentiableWithinAt
  have hanti : AntitoneOn eulerStep (Set.Ioi (0 : ℝ)) :=
    antitoneOn_of_deriv_nonpos (convex_Ioi (0 : ℝ))
      hdiff.continuousOn (hdiff.mono interior_subset)
      (fun y hy => eulerStep_deriv_nonpos (interior_subset hy))
  apply le_of_tendsto eulerStep_tendsto_zero
  filter_upwards [eventually_ge_atTop x] with y hy
  exact hanti hx (lt_of_lt_of_le hx hy) hy

private lemma eulerLowerStep_nonpos {x : ℝ} (hx : 0 < x) :
    eulerLowerStep x ≤ 0 := by
  have hdiff : DifferentiableOn ℝ eulerLowerStep (Set.Ioi (0 : ℝ)) :=
    fun y hy =>
      (eulerLowerStep_hasDerivAt hy).differentiableAt.differentiableWithinAt
  have hmono : MonotoneOn eulerLowerStep (Set.Ioi (0 : ℝ)) :=
    monotoneOn_of_deriv_nonneg (convex_Ioi (0 : ℝ))
      hdiff.continuousOn (hdiff.mono interior_subset)
      (fun y hy => eulerLowerStep_deriv_nonneg (interior_subset hy))
  apply ge_of_tendsto eulerLowerStep_tendsto_zero
  filter_upwards [eventually_ge_atTop x] with y hy
  exact hmono hx (lt_of_lt_of_le hx hy) hy

/-- The upper corrected harmonic sequence, starting at sixteen. -/
private def eulerUpper (n : ℕ) : ℝ :=
  (harmonic (n + 16) : ℝ) - Real.log (n + 16 : ℕ) -
    eulerCorrection (n + 16 : ℕ)

/-- The lower corrected harmonic sequence, starting at sixteen. -/
private def eulerLower (n : ℕ) : ℝ :=
  eulerUpper n - 1 / (240 * ((n + 16 : ℕ) : ℝ) ^ 8)

private lemma eulerUpper_sub_succ (n : ℕ) :
    eulerUpper n - eulerUpper (n + 1) = eulerStep (n + 16 : ℕ) := by
  have hn : n + 1 + 16 = n + 16 + 1 := by omega
  simp only [eulerUpper, hn, eulerStep]
  rw [harmonic_succ (n + 16)]
  push_cast <;> ring

private lemma eulerLower_sub_succ (n : ℕ) :
    eulerLower n - eulerLower (n + 1) = eulerLowerStep (n + 16 : ℕ) := by
  have hn : ((n + 1 + 16 : ℕ) : ℝ) = ((n + 16 : ℕ) : ℝ) + 1 := by
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
    ring
  simp only [eulerLower, eulerLowerStep]
  rw [← eulerUpper_sub_succ n, hn]
  ring

private lemma eulerShift_tendsto :
    Tendsto (fun n : ℕ => n + 16) atTop atTop := by
  refine Filter.tendsto_atTop.2 ?_
  intro b
  filter_upwards [eventually_ge_atTop b] with n hn
  omega

private lemma eulerUpper_tendsto :
    Tendsto eulerUpper atTop (𝓝 Real.eulerMascheroniConstant) := by
  have hnat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop
  have hcast :
      Tendsto (fun n : ℕ => ((n + 16 : ℕ) : ℝ)) atTop atTop := by
    simpa only [Function.comp_def] using hnat.comp eulerShift_tendsto
  have h := (Real.tendsto_harmonic_sub_log.comp eulerShift_tendsto).sub
    (eulerCorrection_tendsto_zero.comp hcast)
  change Tendsto
    (fun n : ℕ => (harmonic (n + 16) : ℝ) - Real.log (n + 16 : ℕ) -
      eulerCorrection (n + 16 : ℕ)) atTop (𝓝 Real.eulerMascheroniConstant)
  simpa only [Function.comp_def, sub_zero] using h

private lemma eulerLower_tendsto :
    Tendsto eulerLower atTop (𝓝 Real.eulerMascheroniConstant) := by
  have hnat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop
  have hcast :
      Tendsto (fun n : ℕ => ((n + 16 : ℕ) : ℝ)) atTop atTop := by
    simpa only [Function.comp_def] using hnat.comp eulerShift_tendsto
  have h := eulerUpper_tendsto.sub
    (eulerRemainder_tendsto_zero.comp hcast)
  change Tendsto
    (fun n : ℕ => eulerUpper n - 1 / (240 * ((n + 16 : ℕ) : ℝ) ^ 8))
    atTop (𝓝 Real.eulerMascheroniConstant)
  simpa only [Function.comp_def, sub_zero] using h

private lemma eulerUpper_antitone :
    Antitone eulerUpper := by
  apply antitone_nat_of_succ_le
  intro n
  have h := eulerStep_nonneg
    (show (0 : ℝ) < ((n + 16 : ℕ) : ℝ) by positivity)
  rw [← eulerUpper_sub_succ n] at h
  linarith

private lemma eulerLower_monotone :
    Monotone eulerLower := by
  apply monotone_nat_of_le_succ
  intro n
  have h := eulerLowerStep_nonpos
    (show (0 : ℝ) < ((n + 16 : ℕ) : ℝ) by positivity)
  rw [← eulerLower_sub_succ n] at h
  linarith

/-- The alternating Euler–Maclaurin remainder at sixteen. -/
private lemma eulerMascheroni_enclosure_sixteen :
    (harmonic 16 : ℝ) - Real.log 16 - eulerCorrection 16 -
        1 / (240 * 16 ^ 8) ≤ Real.eulerMascheroniConstant ∧
      Real.eulerMascheroniConstant ≤
        (harmonic 16 : ℝ) - Real.log 16 - eulerCorrection 16 := by
  have hLower : eulerLower 0 ≤ Real.eulerMascheroniConstant := by
    apply ge_of_tendsto eulerLower_tendsto
    exact Eventually.of_forall fun n =>
      eulerLower_monotone (Nat.zero_le n)
  have hUpper : Real.eulerMascheroniConstant ≤ eulerUpper 0 := by
    apply le_of_tendsto eulerUpper_tendsto
    exact Eventually.of_forall fun n =>
      eulerUpper_antitone (Nat.zero_le n)
  simpa only [eulerLower, eulerUpper, Nat.zero_add, Nat.cast_ofNat] using
    And.intro hLower hUpper

private lemma log_two_enclosure :
    (6931471805599 : ℝ) / 10 ^ 13 ≤ Real.log 2 ∧
      Real.log 2 ≤ (6931471805600 : ℝ) / 10 ^ 13 := by
  have h := Real.abs_log_sub_add_sum_range_le
    (show |(2⁻¹ : ℝ)| < 1 by norm_num) 45
  have hlog : Real.log (1 - (2 : ℝ)⁻¹) = -Real.log 2 := by
    rw [show (1 : ℝ) - (2 : ℝ)⁻¹ = (2 : ℝ)⁻¹ by norm_num,
      Real.log_inv]
  rw [hlog, abs_le] at h
  norm_num [Finset.sum_range_succ] at h
  constructor <;> linarith [h.1, h.2]

theorem abs_eulerMascheroniConstant_sub_lt :
    |Real.eulerMascheroniConstant - 0.5772156649015| < 1 / 10 ^ 11 := by
  obtain ⟨hLower, hUpper⟩ := eulerMascheroni_enclosure_sixteen
  rw [harmonic_sixteen_real, log_sixteen] at hLower hUpper
  obtain ⟨hLogLower, hLogUpper⟩ := log_two_enclosure
  rw [abs_lt]
  norm_num [eulerCorrection] at hLower hUpper hLogLower hLogUpper ⊢
  constructor <;> linarith

end SphericalCrystallization
