-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SphericalCrystallization.Core.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.Topology.EMetricSpace.BoundedVariation

/-! # Smooth submanifolds of Euclidean space, surface measure, geodesic distance -/

@[expose] public section

namespace SphericalCrystallization

open scoped Topology ENNReal ContDiff
open MeasureTheory Filter

/-- Near `x` the set `M` is the graph `G` over the ball of radius `r` in its tangent space at `x`, which
is the image of the linear isometry `ι`. The derivative of `G` is Lipschitz with constant `K`. -/
structure IsGraphAt {d m : ℕ} (M : Set (Euc m)) (r K : ℝ) (x : Euc m) (ι : Euc d →ₗᵢ[ℝ] Euc m)
    (G : Euc d → Euc m) : Prop where
  map_zero : G 0 = x
  mem : ∀ v ∈ Metric.ball (0 : Euc d) r, G v ∈ M
  inner_eq : ∀ v ∈ Metric.ball (0 : Euc d) r, ∀ u : Euc d, @inner ℝ _ _ (ι u) (G v - x) = @inner ℝ _ _ u v
  contDiffOn : ContDiffOn ℝ ∞ G (Metric.ball (0 : Euc d) r)
  fderiv_zero : fderiv ℝ G 0 = ι.toContinuousLinearMap
  fderiv_lip : ∀ v ∈ Metric.ball (0 : Euc d) r, ∀ w ∈ Metric.ball (0 : Euc d) r,
    ‖fderiv ℝ G v - fderiv ℝ G w‖ ≤ K * ‖v - w‖
  surj : ∀ y ∈ M, ‖y - x‖ < r → ∃ v ∈ Metric.ball (0 : Euc d) r, G v = y
  open_image : ∀ W ⊆ Metric.ball (0 : Euc d) r, IsOpen W → ∃ V, IsOpen V ∧ G '' W = M ∩ V

/-- Graphs over the tangent spaces at all points of `M`, with the same radius and the same constant. -/
structure GraphSystem (d : ℕ) {m : ℕ} (M : Set (Euc m)) where
  r : ℝ
  K : ℝ
  r_pos : 0 < r
  K_pos : 0 < K
  ι : Euc m → (Euc d →ₗᵢ[ℝ] Euc m)
  G : Euc m → Euc d → Euc m
  spec : ∀ x ∈ M, IsGraphAt M r K x (ι x) (G x)

/-- The orthogonal projection to the tangent space at `x`, in the coordinates of `ι x`. -/
noncomputable def GraphSystem.coord {d m : ℕ} {M : Set (Euc m)} (𝔾 : GraphSystem d M) (x : Euc m) :
    Euc m →L[ℝ] Euc d :=
  ContinuousLinearMap.adjoint (𝔾.ι x).toContinuousLinearMap

end SphericalCrystallization
