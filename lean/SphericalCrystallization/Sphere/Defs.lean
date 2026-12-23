-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SphericalCrystallization.Core.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# The round sphere: surface measure, tangent frames, normal coordinates, charts

The unit sphere `S^d ⊂ ℝ^(d+1)` with its surface measure, its geodesic distance `arccos ⟨x, y⟩`,
a measurable field of orthonormal tangent frames, and the inverse of its exponential map.
The last definitions describe volume preserving charts of a subset of `ℝ^m`.
-/

@[expose] public section

namespace SphericalCrystallization

open scoped Topology ENNReal
open MeasureTheory Filter

/-- Surface measure of the unit sphere `S^d`, as a measure on `ℝ^(d+1)`. A set `A ⊂ S^d` has measure
`d + 1` times the volume of the cone `{r x : 0 < r < 1, x ∈ A}`. -/
noncomputable def sphereVol (d : ℕ) : Measure (Euc (d + 1)) :=
  Measure.map Subtype.val (volume : Measure (Euc (d + 1))).toSphere

/-- The last standard basis vector of `ℝ^(d+1)`. -/
noncomputable def pole (d : ℕ) : Euc (d + 1) :=
  EuclideanSpace.single (Fin.last d) 1

/-- The first `d` coordinates of a vector of `ℝ^(d+1)`. -/
noncomputable def dropLast (d : ℕ) : Euc (d + 1) →ₗ[ℝ] Euc d where
  toFun x := (EuclideanSpace.equiv (Fin d) ℝ).symm fun i => x i.castSucc
  map_add' x y := by ext i; simp
  map_smul' c x := by ext i; simp

/-- The vector of `ℝ^(d+1)` with the given first `d` coordinates and last coordinate `0`. -/
noncomputable def addZero (d : ℕ) : Euc d →ₗ[ℝ] Euc (d + 1) where
  toFun u := (EuclideanSpace.equiv (Fin (d + 1)) ℝ).symm (Fin.snoc (α := fun _ => ℝ) (fun i => u i) 0)
  map_add' u v := by
    ext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
  map_smul' c u := by
    ext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp

/-- `1` on the closed upper half space, `-1` on the open lower half space. -/
noncomputable def sideSign {d : ℕ} (z : Euc (d + 1)) : ℝ :=
  if 0 ≤ z (Fin.last d) then 1 else -1

/-- The reflection of `ℝ^(d+1)` that takes a unit vector `z` to `pole d` or `-pole d`, whichever is farther
from `z`. It takes the tangent space of the sphere at `z` to the first `d` coordinates. -/
noncomputable def frameIso {d : ℕ} (z : Euc (d + 1)) : Euc (d + 1) ≃ₗᵢ[ℝ] Euc (d + 1) :=
  (ℝ ∙ (z - (-sideSign z) • pole d))ᗮ.reflection

/-- Coordinates in an orthonormal frame of the tangent space at `z` of the orthogonal projection of `x`
to this tangent space. -/
noncomputable def tanCoord {d : ℕ} (z x : Euc (d + 1)) : Euc d :=
  dropLast d (frameIso z x)

/-- `ψ` maps the ball of radius `a` in `ℝ^d` to a neighborhood of `x` in `S`, takes `0` to `x`, preserves
volume, and changes distances by factors between `1 - η` and `1 + η`. -/
structure IsVolChart {d m : ℕ} (S : Set (Euc m)) (μ : Measure (Euc m)) (x : Euc m) (a η : ℝ)
    (ψ : Euc d → Euc m) : Prop where
  map_zero : ψ 0 = x
  mem : ∀ w ∈ Metric.ball (0 : Euc d) a, ψ w ∈ S
  vol : ∀ E ⊆ Metric.ball (0 : Euc d) a, MeasurableSet E → μ (ψ '' E) = volume E
  lower : ∀ w ∈ Metric.ball (0 : Euc d) a, ∀ w' ∈ Metric.ball (0 : Euc d) a,
    (1 - η) * ‖w - w'‖ ≤ ‖ψ w - ψ w'‖
  upper : ∀ w ∈ Metric.ball (0 : Euc d) a, ∀ w' ∈ Metric.ball (0 : Euc d) a,
    ‖ψ w - ψ w'‖ ≤ (1 + η) * ‖w - w'‖
  surj : ∀ y ∈ S, ‖y - x‖ < a / 2 → ∃ w ∈ Metric.ball (0 : Euc d) a, ψ w = y
  open_image : ∀ U ⊆ Metric.ball (0 : Euc d) a, IsOpen U → ∃ V, IsOpen V ∧ ψ '' U = S ∩ V

/-- Around each point of `S` there are volume preserving charts that are as close to isometries as we
like, on balls whose radius does not depend on the point. -/
def HasVolCharts (d : ℕ) {m : ℕ} (S : Set (Euc m)) (μ : Measure (Euc m)) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ a : ℝ, 0 < a ∧ ∀ x ∈ S, ∃ ψ : Euc d → Euc m, IsVolChart S μ x a η ψ

/-- Lambert's equal area map of the plane to the unit sphere, centered at the pole. -/
noncomputable def lambert (w : Euc 2) : Euc 3 :=
  !₂[w 0 * Real.sqrt (1 - ‖w‖ ^ 2 / 4), w 1 * Real.sqrt (1 - ‖w‖ ^ 2 / 4), 1 - ‖w‖ ^ 2 / 2]

end SphericalCrystallization
