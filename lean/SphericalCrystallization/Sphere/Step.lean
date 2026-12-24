-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SphericalCrystallization.Sphere.Defs
import SphericalCrystallization.Sphere.Frame
import SphericalCrystallization.Sphere.Measure
import Mathlib.Geometry.Euclidean.Volume.Measure
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import SphericalCrystallization.Sphere.Expand

/-! # Short steps on the unit sphere -/

public section

namespace SphericalCrystallization

open scoped Topology ENNReal
open MeasureTheory Filter

theorem inner_frame_addZero {d : ℕ} (v : Euc d) {z : Euc (d + 1)} (hz : z ∈ unitSphere d) :
    @inner ℝ _ _ z (frameIso z (addZero d v)) = 0 := by
  rw [← LinearIsometryEquiv.inner_map_map (frameIso z), frameIso_frameIso, frameIso_self hz,
    real_inner_smul_left, inner_pole, addZero_last, mul_zero]

private theorem le_inv_aux {a b : ℝ} (hb : 0 < b) : a ≤ b⁻¹ ↔ a * b ≤ 1 := by
  rw [← one_div, le_div_iff₀ hb]

theorem inv_sqrt_bounds (t : ℝ) (ht : 0 ≤ t) :
    1 - t / 2 ≤ (Real.sqrt (1 + t ^ 2))⁻¹ ∧ (Real.sqrt (1 + t ^ 2))⁻¹ ≤ 1 ∧
      1 - t ^ 2 / 2 ≤ (Real.sqrt (1 + t ^ 2))⁻¹ := by
  have h1 : 1 ≤ Real.sqrt (1 + t ^ 2) := Real.one_le_sqrt.mpr (by nlinarith)
  have h3 : Real.sqrt (1 + t ^ 2) ≤ 1 + t ^ 2 / 2 := by
    rw [Real.sqrt_le_left (by positivity)]; nlinarith [sq_nonneg (t ^ 2)]
  have h0 : 0 < Real.sqrt (1 + t ^ 2) := by linarith
  have h4 : 1 - t ^ 2 / 2 ≤ (Real.sqrt (1 + t ^ 2))⁻¹ := by
    rw [le_inv_aux h0]
    by_cases h : 1 - t ^ 2 / 2 ≤ 0
    · nlinarith
    · nlinarith [mul_le_mul_of_nonneg_left h3 (not_le.mp h).le, sq_nonneg (t ^ 2)]
  refine ⟨?_, inv_le_one_of_one_le₀ h1, h4⟩
  by_cases h : t ≤ 1
  · nlinarith
  · have h5 : Real.sqrt (1 + t ^ 2) ≤ 1 + t := by
      rw [Real.sqrt_le_left (by positivity)]; nlinarith
    rw [le_inv_aux h0]
    by_cases h6 : 1 - t / 2 ≤ 0
    · nlinarith
    · nlinarith [mul_le_mul_of_nonneg_left h5 (not_le.mp h6).le]

end SphericalCrystallization
