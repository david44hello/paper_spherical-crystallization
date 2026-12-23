-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SphericalCrystallization.Sphere.Constant
import SphericalCrystallization.Digits.Gamma
import SphericalCrystallization.Digits.StieltjesDifference
import SphericalCrystallization.Digits.LogValue
import Mathlib.Tactic

/-! # The digits of the constant (1.12) -/

public section

namespace SphericalCrystallization

/-- The digits in eq. (1.12): `-0.0857684103` is the value of `C_{2,2}(S^2)`, rounded to ten decimals. -/
theorem abs_sphereEnergyConstant_add_lt : |sphereEnergyConstant + 0.0857684103| < 1 / (2 * 10 ^ 10) := by
  have hg := abs_lt.mp abs_eulerMascheroniConstant_sub_lt
  have hl := abs_lt.mp abs_log_two_sqrt_three_pi_sub_lt
  have hd := abs_lt.mp abs_stieltjesOne_sub_lt
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h30 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  have h3l : (1.73205080756 : ℝ) < Real.sqrt 3 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have h3u : Real.sqrt 3 < 1.73205080757 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hpl := Real.pi_gt_d20
  have hpu := Real.pi_lt_d20
  have hpi := Real.pi_pos
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = Real.sqrt 3 / (4 * Real.pi) := ⟨_, rfl⟩
  have hwl : (0.137832223854 : ℝ) < w := by
    rw [hw, lt_div_iff₀ (by positivity)]; linarith
  have hwu : w < 0.137832223857 := by
    rw [hw, div_lt_iff₀ (by positivity)]; linarith
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = stieltjesOne (2 / 3) - stieltjesOne (1 / 3) := ⟨_, rfl⟩
  rw [← hD] at hd
  have h1 : 0.137832223854 * 2.66065123153 < w * D := by nlinarith
  have h2 : w * D < 0.137832223857 * 2.66065123173 := by nlinarith
  rw [sphereEnergyConstant, ← hw, ← hD, abs_lt]
  constructor <;> linarith

end SphericalCrystallization
