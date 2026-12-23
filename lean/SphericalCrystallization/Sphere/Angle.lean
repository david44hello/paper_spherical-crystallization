-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SphericalCrystallization.Sphere.Defs
import SphericalCrystallization.Sphere.Frame
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality

/-! # Angles, chords and normal coordinates on the unit sphere -/

public section

namespace SphericalCrystallization

open scoped Topology ENNReal
open MeasureTheory Filter

variable {d : ℕ}

private theorem norm_eq_one {x : Euc (d + 1)} (hx : x ∈ unitSphere d) : ‖x‖ = 1 := by
  simpa [unitSphere] using hx

/-! ### The inverse exponential map -/

/-- Two points of the sphere at distance at most one are joined by a path in the sphere that stays close
to the first point. -/
theorem exists_sphere_path {x y : Euc (d + 1)} (hx : x ∈ unitSphere d) (hy : y ∈ unitSphere d)
    (hxy : ‖x - y‖ ≤ 1) :
    ∃ γ : ℝ → Euc (d + 1), ContinuousOn γ (Set.Icc 0 1) ∧ γ 0 = x ∧ γ 1 = y ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ unitSphere d ∧ ‖x - γ t‖ ≤ 2 * ‖x - y‖ := by
  have hx1 := norm_eq_one hx
  have hy1 := norm_eq_one hy
  have hp : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖x - (x + t • (y - x))‖ ≤ ‖x - y‖ := by
    intro t ht
    rw [sub_add_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1, norm_sub_rev y x]
    exact mul_le_of_le_one_left (norm_nonneg _) ht.2
  have hpos : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < ‖x + t • (y - x)‖ := by
    intro t ht
    have h1 : @inner ℝ _ _ x (y - x) = -(‖x - y‖ ^ 2) / 2 := by
      have h2 := norm_sub_sq_real x y
      rw [inner_sub_right, real_inner_self_eq_norm_sq]
      rw [hx1, hy1] at h2
      rw [hx1]; linarith
    have h2 := norm_add_sq_real x (t • (y - x))
    rw [real_inner_smul_right, h1, norm_smul, hx1, Real.norm_eq_abs, mul_pow, sq_abs, norm_sub_rev y x] at h2
    have h3 : ‖x - y‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hxy
    have h4 : 0 ≤ t * (1 - t) := mul_nonneg ht.1 (by linarith [ht.2])
    have h5 : t * (1 - t) ≤ 1 / 4 := by nlinarith [sq_nonneg (t - 1 / 2)]
    have h6 : t * (1 - t) * ‖x - y‖ ^ 2 ≤ 1 / 4 * 1 :=
      mul_le_mul h5 h3 (sq_nonneg _) (by norm_num)
    have h7 : 0 < ‖x + t • (y - x)‖ ^ 2 := by rw [h2]; nlinarith
    refine (norm_nonneg _).lt_of_ne' fun h0 => ?_
    rw [h0] at h7
    norm_num at h7
  refine ⟨fun t => ‖x + t • (y - x)‖⁻¹ • (x + t • (y - x)), ?_, ?_, ?_, fun t ht => ⟨?_, ?_⟩⟩
  · have hc : Continuous fun t : ℝ => x + t • (y - x) := by fun_prop
    exact (hc.norm.continuousOn.inv₀ fun t ht => (hpos t ht).ne').smul hc.continuousOn
  · simp [hx1]
  · simp [hy1]
  · have h := hpos t ht
    simp only [unitSphere, mem_sphere_zero_iff_norm]
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h.ne']
  · have h := hpos t ht
    set p := x + t • (y - x) with hpdef
    have h1 : ‖p - ‖p‖⁻¹ • p‖ ≤ ‖x - p‖ := by
      have e : p - ‖p‖⁻¹ • p = (1 - ‖p‖⁻¹) • p := by rw [sub_smul, one_smul]
      have e2 : (1 - ‖p‖⁻¹) * ‖p‖ = ‖p‖ - ‖x‖ := by rw [hx1]; field_simp
      rw [e, norm_smul, Real.norm_eq_abs, ← abs_of_pos h, ← abs_mul, abs_of_pos h, e2, abs_sub_comm]
      exact abs_norm_sub_norm_le x p
    have h2 := hp t ht
    have h3 := norm_sub_le_norm_sub_add_norm_sub x p (‖p‖⁻¹ • p)
    linarith

end SphericalCrystallization
