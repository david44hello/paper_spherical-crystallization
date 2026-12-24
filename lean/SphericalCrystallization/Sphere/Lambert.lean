-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SphericalCrystallization.Sphere.Defs
import SphericalCrystallization.Sphere.Measure
import SphericalCrystallization.Sphere.Local
import SphericalCrystallization.Sphere.Frame
import SphericalCrystallization.Sphere.LambertArea
public import SphericalCrystallization.Sphere.LambertMap
import Mathlib.Analysis.Real.Sqrt

/-! # Lambert's equal area chart of the two-dimensional sphere -/

public section

namespace SphericalCrystallization

open scoped Topology ENNReal
open MeasureTheory Filter

theorem isVolChart_lambert {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1 / 2) :
    IsVolChart (unitSphere 2) (sphereVol 2) (pole 2) a (2 * a) lambert := by
  have hsub : Metric.ball (0 : Euc 2) a ⊆ Metric.ball 0 2 := Metric.ball_subset_ball (by linarith)
  refine ⟨lambert_zero, fun w hw => lambert_mem (mem_ball_zero_iff.mp (hsub hw)).le,
    fun E hE hEm => sphereVol_image_lambert hEm (hE.trans hsub),
    fun w hw w' hw' => (lambert_near_isometry ha ha1 (mem_ball_zero_iff.mp hw).le
      (mem_ball_zero_iff.mp hw').le).1,
    fun w hw w' hw' => (lambert_near_isometry ha ha1 (mem_ball_zero_iff.mp hw).le
      (mem_ball_zero_iff.mp hw').le).2, fun y hy hyp => ?_,
    fun U hU hUo => lambert_open_image hUo (hU.trans hsub)⟩
  have hne : y 2 ≠ -1 := by
    intro h
    have hy1 : ‖y‖ = 1 := by simpa [unitSphere] using hy
    have h3 : @inner ℝ _ _ y (pole 2) = -1 := by
      rw [real_inner_comm, ← h]; simp [pole, EuclideanSpace.inner_single_left, Fin.last]
    have h2 := norm_sub_sq_real y (pole 2)
    rw [hy1, h3, norm_pole] at h2
    nlinarith [norm_nonneg (y - pole 2)]
  obtain ⟨w, hw, rfl⟩ := exists_lambert_eq hy hne
  rw [norm_sub_rev, norm_pole_sub_lambert hw.le] at hyp
  exact ⟨w, mem_ball_zero_iff.mpr (by linarith), rfl⟩

theorem IsVolChart.weaken {d m : ℕ} {S : Set (Euc m)} {μ : Measure (Euc m)} {x : Euc m} {a η η' : ℝ}
    {ψ : Euc d → Euc m} (hψ : IsVolChart S μ x a η ψ) (h : η ≤ η') : IsVolChart S μ x a η' ψ where
  map_zero := hψ.map_zero
  mem := hψ.mem
  vol := hψ.vol
  lower w hw w' hw' := le_trans (by gcongr) (hψ.lower w hw w' hw')
  upper w hw w' hw' := (hψ.upper w hw w' hw').trans (by gcongr)
  surj := hψ.surj
  open_image := hψ.open_image

/-- The two-dimensional sphere has volume preserving charts around every point. -/
theorem hasVolCharts_unitSphere_two : HasVolCharts 2 (unitSphere 2) (sphereVol 2) := by
  intro η hη
  refine ⟨min (η / 2) (1 / 2), by positivity, fun x hx => ?_⟩
  have h1 : 2 * min (η / 2) (1 / 2) ≤ η := by linarith [min_le_left (η / 2) (1 / 2 : ℝ)]
  have hc := isVolChart_lambert (a := min (η / 2) (1 / 2)) (by positivity) (min_le_right _ _)
  have hp : pole 2 ∈ unitSphere 2 := by simp [unitSphere, pole]
  obtain ⟨U, rfl⟩ := exists_isometry_apply_eq 2 hp hx
  exact ⟨_, (hc.weaken h1).comp_isometry U.toIsometryEquiv (image_unitSphere 2 U)
    (sphereVol_map_isometry 2 U)⟩

end SphericalCrystallization
