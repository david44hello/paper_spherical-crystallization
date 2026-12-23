-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

/-! # The logarithm of `2√3 π` to ten digits -/

noncomputable section

public section

namespace SphericalCrystallization

set_option maxRecDepth 4096
set_option maxHeartbeats 800000

private def logSeries (x : ℝ) (n : ℕ) : ℝ :=
  2 * ∑ k ∈ Finset.range n,
    ((x - 1) / (x + 1)) ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ)

private def logRemainder (x : ℝ) (n : ℕ) : ℝ :=
  2 * ((x - 1) / (x + 1)) ^ (2 * n + 1) /
    (((2 * n + 1 : ℕ) : ℝ) * (1 - ((x - 1) / (x + 1)) ^ 2))

/-- A sharp upper bound for the remainder of the half-logarithm series. -/
private lemma half_log_series_remainder_le {t : ℝ}
    (ht₀ : 0 ≤ t) (ht₁ : t < 1) (n : ℕ) :
    1 / 2 * Real.log ((1 + t) / (1 - t)) -
        (∑ k ∈ Finset.range n,
          t ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ)) ≤
      t ^ (2 * n + 1) /
        (((2 * n + 1 : ℕ) : ℝ) * (1 - t ^ 2)) := by
  have ht_sq : t ^ 2 < 1 := by nlinarith
  have hc : ((2 * n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hd : 1 - t ^ 2 ≠ 0 := ne_of_gt (sub_pos.mpr ht_sq)
  let F : ℝ → ℝ := fun y =>
    y ^ (2 * n + 1) /
        (((2 * n + 1 : ℕ) : ℝ) * (1 - t ^ 2)) -
      (1 / 2 * Real.log ((1 + y) / (1 - y)) -
        (∑ k ∈ Finset.range n,
          y ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ)))
  have hderiv : ∀ y ∈ Set.Icc 0 t,
      HasDerivAt F
        ((y ^ 2) ^ n / (1 - t ^ 2) -
          (y ^ 2) ^ n / (1 - y ^ 2)) y := by
    intro y hy
    have hp :
        HasDerivAt
          (fun z : ℝ =>
            z ^ (2 * n + 1) /
              (((2 * n + 1 : ℕ) : ℝ) * (1 - t ^ 2)))
          ((y ^ 2) ^ n / (1 - t ^ 2)) y := by
      convert (hasDerivAt_pow (2 * n + 1) y).div_const
        (((2 * n + 1 : ℕ) : ℝ) * (1 - t ^ 2)) using 1
      simp only [Nat.add_sub_cancel, pow_mul]
      field_simp [hc, hd] <;> ring
    have hlog :=
      Real.hasDerivAt_half_log_one_add_div_one_sub_sub_sum_range
        n (by linarith [hy.1] : -1 < y) (lt_of_le_of_lt hy.2 ht₁)
    set_option backward.isDefEq.respectTransparency false in
      convert hp.sub hlog using 1 <;>
        simp [F, Pi.sub_apply, Nat.cast_add, Nat.cast_mul,
          Nat.cast_one, Nat.cast_ofNat] <;>
        rfl
  have hmono : MonotoneOn F (Set.Icc 0 t) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 t)
      (fun y hy => (hderiv y hy).continuousAt.continuousWithinAt)
      (fun y hy => (hderiv y (interior_subset hy)).hasDerivWithinAt) ?_
    intro y hy
    have hyc : y ∈ Set.Icc 0 t := interior_subset hy
    have hy_sq : y ^ 2 ≤ t ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hyc.2)
        (add_nonneg ht₀ hyc.1)]
    apply sub_nonneg.mpr
    exact div_le_div_of_nonneg_left
      (pow_nonneg (sq_nonneg y) n) (sub_pos.mpr ht_sq) (by linarith)
  have h := hmono ⟨le_rfl, ht₀⟩ ⟨ht₀, le_rfl⟩ ht₀
  have hzero : F 0 = 0 := by
    simp [F]
  rw [hzero] at h
  dsimp only [F] at h
  linarith

/-- Bounds obtained by truncating the nonnegative artanh series for the logarithm. -/
private lemma logSeries_bounds (x : ℝ) (hx : 1 ≤ x) (n : ℕ) :
    logSeries x n ≤ Real.log x ∧
      Real.log x ≤ logSeries x n + logRemainder x n := by
  let t : ℝ := (x - 1) / (x + 1)
  have hxden : 0 < x + 1 := by linarith
  have ht₀ : 0 ≤ t :=
    div_nonneg (sub_nonneg.mpr hx) (le_of_lt hxden)
  have ht₁ : t < 1 := by
    apply (div_lt_one hxden).2
    linarith
  have hratio : (1 + t) / (1 - t) = x := by
    apply (div_eq_iff (ne_of_gt (sub_pos.mpr ht₁))).2
    dsimp [t]
    field_simp [ne_of_gt hxden] <;> ring
  have hlower :
      (∑ k ∈ Finset.range n,
        t ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ)) ≤
        1 / 2 * Real.log x := by
    have h := Real.sum_range_le_log_div ht₀ ht₁ n
    rw [hratio] at h
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat]
      using h
  have hupper := half_log_series_remainder_le ht₀ ht₁ n
  rw [hratio] at hupper
  constructor
  · change
      2 * (∑ k ∈ Finset.range n,
        t ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ)) ≤ Real.log x
    linarith
  · change
      Real.log x ≤
        2 * (∑ k ∈ Finset.range n,
          t ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ)) +
          2 * t ^ (2 * n + 1) /
            (((2 * n + 1 : ℕ) : ℝ) * (1 - t ^ 2))
    rw [mul_div_assoc]
    linarith

private lemma log_two_bounds :
    (0.69314718055 : ℝ) < Real.log 2 ∧
      Real.log 2 < 0.69314718057 := by
  obtain ⟨hlower, hupper⟩ := logSeries_bounds 2 (by norm_num) 12
  have hnum_lower : (0.69314718055 : ℝ) < logSeries 2 12 := by
    norm_num [logSeries, Finset.sum_range_succ]
  have hnum_upper :
      logSeries 2 12 + logRemainder 2 12 < (0.69314718057 : ℝ) := by
    norm_num [logSeries, logRemainder, Finset.sum_range_succ]
  exact ⟨lt_of_lt_of_le hnum_lower hlower, lt_of_le_of_lt hupper hnum_upper⟩

private lemma log_three_bounds :
    (1.09861228866 : ℝ) < Real.log 3 ∧
      Real.log 3 < 1.09861228868 := by
  obtain ⟨hlower, hupper⟩ := logSeries_bounds 3 (by norm_num) 18
  have hnum_lower : (1.09861228866 : ℝ) < logSeries 3 18 := by
    norm_num [logSeries, Finset.sum_range_succ]
  have hnum_upper :
      logSeries 3 18 + logRemainder 3 18 < (1.09861228868 : ℝ) := by
    norm_num [logSeries, logRemainder, Finset.sum_range_succ]
  exact ⟨lt_of_lt_of_le hnum_lower hlower, lt_of_le_of_lt hupper hnum_upper⟩

private lemma log_pi_bounds :
    (1.14472988584 : ℝ) < Real.log Real.pi ∧
      Real.log Real.pi < 1.14472988586 := by
  have hlower :
      logSeries (3.141592653589 : ℝ) 20 ≤ Real.log (3.141592653589 : ℝ) :=
    (logSeries_bounds (3.141592653589 : ℝ) (by norm_num) 20).1
  have hupper :
      Real.log (3.141592653590 : ℝ) ≤
        logSeries (3.141592653590 : ℝ) 20 +
          logRemainder (3.141592653590 : ℝ) 20 :=
    (logSeries_bounds (3.141592653590 : ℝ) (by norm_num) 20).2
  have hnum_lower :
      (1.14472988584 : ℝ) < logSeries (3.141592653589 : ℝ) 20 := by
    norm_num [logSeries, Finset.sum_range_succ]
  have hnum_upper :
      logSeries (3.141592653590 : ℝ) 20 +
          logRemainder (3.141592653590 : ℝ) 20 <
        (1.14472988586 : ℝ) := by
    norm_num [logSeries, logRemainder, Finset.sum_range_succ]
  have hpi_lower :
      Real.log (3.141592653589 : ℝ) ≤ Real.log Real.pi := by
    apply Real.log_le_log (by norm_num)
    linarith [Real.pi_gt_d20]
  have hpi_upper :
      Real.log Real.pi ≤ Real.log (3.141592653590 : ℝ) := by
    apply Real.log_le_log Real.pi_pos
    linarith [Real.pi_lt_d20]
  exact
    ⟨lt_of_lt_of_le (lt_of_lt_of_le hnum_lower hlower) hpi_lower,
      lt_of_le_of_lt hpi_upper (lt_of_le_of_lt hupper hnum_upper)⟩

private lemma log_two_sqrt_three_pi :
    Real.log (2 * Real.sqrt 3 * Real.pi) =
      Real.log 2 + Real.log 3 / 2 + Real.log Real.pi := by
  have hsqrt_pos : 0 < Real.sqrt (3 : ℝ) :=
    Real.sqrt_pos.2 (by norm_num)
  have hsqrt_ne : Real.sqrt (3 : ℝ) ≠ 0 := ne_of_gt hsqrt_pos
  have hlog_sqrt :
      Real.log (Real.sqrt (3 : ℝ)) = Real.log 3 / 2 := by
    have h := Real.log_mul hsqrt_ne hsqrt_ne
    rw [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)] at h
    linarith
  rw [Real.log_mul
      (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) hsqrt_ne)
      (ne_of_gt Real.pi_pos),
    Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hsqrt_ne,
    hlog_sqrt]

theorem abs_log_two_sqrt_three_pi_sub_lt :
    |Real.log (2 * Real.sqrt 3 * Real.pi) - 2.38718321074| < 1 / 10 ^ 10 := by
  obtain ⟨h2lower, h2upper⟩ := log_two_bounds
  obtain ⟨h3lower, h3upper⟩ := log_three_bounds
  obtain ⟨hpi_lower, hpi_upper⟩ := log_pi_bounds
  rw [log_two_sqrt_three_pi, abs_lt]
  constructor <;> linarith

end SphericalCrystallization
