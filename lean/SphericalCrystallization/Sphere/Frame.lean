-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SphericalCrystallization.Sphere.Defs
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

/-! # Tangent frames of the unit sphere -/

public section

namespace SphericalCrystallization

open scoped Topology ENNReal
open MeasureTheory Filter

variable {d : ℕ}

@[simp] theorem dropLast_apply (x : Euc (d + 1)) (i : Fin d) : dropLast d x i = x i.castSucc := by
  simp [dropLast]

@[simp] theorem addZero_castSucc (u : Euc d) (i : Fin d) : addZero d u i.castSucc = u i := by
  simp [addZero]

@[simp] theorem addZero_last (u : Euc d) : addZero d u (Fin.last d) = 0 := by
  simp [addZero]

theorem norm_addZero (u : Euc d) : ‖addZero d u‖ = ‖u‖ := by
  have h : ‖addZero d u‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
    simp
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

theorem dropLast_addZero (u : Euc d) : dropLast d (addZero d u) = u := by
  ext i; simp

theorem addZero_dropLast (x : Euc (d + 1)) :
    addZero d (dropLast d x) = x - x (Fin.last d) • pole d := by
  ext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [pole]
  · simp [pole, Fin.castSucc_ne_last]

theorem dropLast_pole : dropLast d (pole d) = 0 := by
  ext i; simp [pole, Fin.castSucc_ne_last]

theorem norm_pole : ‖pole d‖ = 1 := by
  simp [pole]

theorem norm_dropLast_sq (x : Euc (d + 1)) :
    ‖dropLast d x‖ ^ 2 = ‖x‖ ^ 2 - x (Fin.last d) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
  simp

theorem frameIso_frameIso (z x : Euc (d + 1)) : frameIso z (frameIso z x) = x := by
  exact Submodule.reflection_reflection _ x

theorem frameIso_self {z : Euc (d + 1)} (hz : z ∈ unitSphere d) :
    frameIso z z = (-sideSign z) • pole d := by
  have hz1 : ‖z‖ = 1 := by simpa [unitSphere] using hz
  refine Submodule.reflection_sub ?_
  rw [hz1, norm_smul, norm_pole, mul_one, norm_neg]
  unfold sideSign
  split_ifs <;> simp

private theorem side_sq (z : Euc (d + 1)) : sideSign z ^ 2 = 1 := by
  unfold sideSign
  split_ifs <;> norm_num

theorem inner_pole (x : Euc (d + 1)) : @inner ℝ _ _ (pole d) x = x (Fin.last d) := by
  simp [pole, EuclideanSpace.inner_single_left]

theorem tanCoord_add (z x y : Euc (d + 1)) : tanCoord z (x + y) = tanCoord z x + tanCoord z y := by
  simp only [tanCoord, map_add]

theorem tanCoord_smul (z : Euc (d + 1)) (c : ℝ) (x : Euc (d + 1)) :
    tanCoord z (c • x) = c • tanCoord z x := by
  simp only [tanCoord, map_smul]

theorem tanCoord_self {z : Euc (d + 1)} (hz : z ∈ unitSphere d) : tanCoord z z = 0 := by
  rw [tanCoord, frameIso_self hz, map_smul, dropLast_pole, smul_zero]

theorem norm_tanCoord_sq {z x : Euc (d + 1)} (hz : z ∈ unitSphere d) (hx : x ∈ unitSphere d) :
    ‖tanCoord z x‖ ^ 2 = 1 - (@inner ℝ _ _ z x) ^ 2 := by
  have hx1 : ‖x‖ = 1 := by simpa [unitSphere] using hx
  have h1 : @inner ℝ _ _ z x = -sideSign z * frameIso z x (Fin.last d) := by
    rw [← LinearIsometryEquiv.inner_map_map (frameIso z) z x, frameIso_self hz, real_inner_smul_left,
      inner_pole]
  rw [tanCoord, norm_dropLast_sq, LinearIsometryEquiv.norm_map, hx1, h1, mul_pow, neg_sq, side_sq]
  ring

end SphericalCrystallization
