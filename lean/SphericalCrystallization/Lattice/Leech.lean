-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SphericalCrystallization.Core.Basic
import Mathlib.Tactic

/-!
# The Leech lattice

A basis of the Leech lattice, written as `8^(-1/2)` times an integer matrix. The lattice has covolume `1`,
it is even and equal to its dual, and its shortest nonzero vectors have length `2`.
-/

@[expose] public section

namespace SphericalCrystallization

open scoped BigOperators Matrix

set_option maxRecDepth 100000

/-- The rows are the vectors of a basis of the Leech lattice, multiplied by `√8`. -/
def leechRows : List (List ℤ) :=
  [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 5],
    [0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 0, 2, 2, 2, 0, 0, 0, 2, 0],
    [0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 0, 2, 2, 2, 0, 0, 0, 2, 0, 2],
    [0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 2, 2, 2, 0, 0, 0, 2, 0, 2, 2],
    [0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 0, 0, 0, 2, 0, 2, 2, 0],
    [0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 2, 2, 2, 0, 0, 0, 2, 0, 2, 2, 0, 2],
    [0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 2, 2, 0, 0, 0, 2, 0, 2, 2, 0, 2, 2],
    [0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 2, 0, 0, 0, 2, 0, 2, 2, 0, 2, 2, 2],
    [0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 2, 0, 0, 2, 0, 2, 2, 0, 2, 2, 2, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 2, 0, 2, 0, 2, 2, 0, 2, 2, 2, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 2, 2, 0, 2, 2, 0, 2, 2, 2, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 0, 2, 2, 0, 2, 2, 2, 0, 0, 0, 2],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 4],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 4],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 4],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 4],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 4],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 4],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 4],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 4],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 4],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8]]

/-- The integer matrix whose columns are the basis vectors, multiplied by `√8`. -/
def leechInt : Matrix (Fin 24) (Fin 24) ℤ :=
  Matrix.of fun i j => ((leechRows.getD j []).getD i 0)

/-- The basis of the Leech lattice `Λ_24`. -/
noncomputable def leechBasis : Matrix (Fin 24) (Fin 24) ℝ :=
  (Real.sqrt 8)⁻¹ • leechInt.map (Int.cast : ℤ → ℝ)

set_option maxHeartbeats 0 in
private theorem leechInt_transpose_upper :
    (leechIntᵀ).BlockTriangular id := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem leechInt_det :
    leechInt.det = (8 : ℤ) ^ 12 := by
  calc
    leechInt.det = (leechIntᵀ).det := (Matrix.det_transpose leechInt).symm
    _ = ∏ i : Fin 24, leechIntᵀ i i :=
      Matrix.det_of_isUpperTriangular leechInt_transpose_upper
    _ = (8 : ℤ) ^ 12 := by decide +kernel

theorem abs_det_leechBasis : |leechBasis.det| = 1 := by
  have hcast :
      (leechInt.map (Int.cast : ℤ → ℝ)).det = (8 : ℝ) ^ 12 := by
    exact_mod_cast leechInt_det
  have hsqrt : Real.sqrt (8 : ℝ) ≠ 0 := by positivity
  have hsq : (Real.sqrt (8 : ℝ)) ^ 2 = 8 :=
    Real.sq_sqrt (by norm_num)
  have hpow : (Real.sqrt (8 : ℝ)) ^ 24 = (8 : ℝ) ^ 12 := by
    calc
      (Real.sqrt (8 : ℝ)) ^ 24 = ((Real.sqrt (8 : ℝ)) ^ 2) ^ 12 := by ring
      _ = (8 : ℝ) ^ 12 := by rw [hsq]
  rw [leechBasis, Matrix.det_smul, Fintype.card_fin, hcast]
  rw [← hpow, ← mul_pow, inv_mul_cancel₀ hsqrt, one_pow, abs_one]

/-- The Leech lattice. -/
noncomputable def leechLattice : UnitLattice 24 where
  basis := leechBasis
  det_abs_one := abs_det_leechBasis

/-- The integral Gram matrix of the displayed basis. -/
private def leechGramRows : List (List ℤ) :=
  [[6, 2, 3, 3, 2, 3, 3, 3, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 5],
    [2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 0, 1, 1, 1, 0, 0, 0, 1, 0],
    [3, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 2, 2, 2, 1, 1, 1, 2, 1, 2],
    [3, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 2, 2, 2, 1, 1, 1, 2, 1, 2, 2],
    [2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 0, 0, 0, 1, 0, 1, 1, 0],
    [3, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 1, 2, 2, 1, 2],
    [3, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 1, 2, 2, 1, 2, 2],
    [3, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 1, 1, 1, 2, 1, 2, 2, 1, 2, 2, 2],
    [2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 1, 0, 0, 1, 0, 1, 1, 0, 1, 1, 1, 0],
    [2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 1, 0, 1, 0, 1, 1, 0, 1, 1, 1, 0, 0],
    [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 1, 1, 0, 1, 1, 0, 1, 1, 1, 0, 0, 0],
    [3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 1, 2, 2, 1, 2, 2, 2, 1, 1, 1, 2],
    [3, 1, 2, 2, 1, 2, 2, 2, 1, 1, 1, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4],
    [3, 1, 2, 1, 1, 2, 2, 1, 0, 0, 1, 1, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4],
    [3, 1, 1, 2, 1, 2, 1, 1, 0, 1, 0, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 4],
    [3, 0, 2, 2, 1, 1, 1, 1, 1, 0, 1, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 4],
    [3, 1, 2, 2, 0, 1, 1, 2, 0, 1, 1, 1, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 4],
    [3, 1, 2, 1, 0, 1, 2, 1, 1, 1, 0, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 4],
    [3, 1, 1, 1, 0, 2, 1, 2, 1, 0, 1, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 4],
    [3, 0, 1, 1, 1, 1, 2, 2, 0, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 4],
    [3, 0, 1, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 4],
    [3, 0, 2, 1, 1, 2, 1, 2, 1, 1, 0, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 4],
    [3, 1, 1, 2, 1, 1, 2, 2, 1, 0, 0, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 4],
    [5, 0, 2, 2, 0, 2, 2, 2, 0, 0, 0, 2, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 8]]

private def leechGram : Matrix (Fin 24) (Fin 24) ℤ :=
  Matrix.of fun i j => ((leechGramRows.getD i []).getD j 0)

/-- An integral upper-triangular half of the Gram matrix. -/
private def leechHalfGram : Matrix (Fin 24) (Fin 24) ℤ :=
  fun i j =>
    if i < j then leechGram i j
    else if i = j then leechGram i i / 2
    else 0

set_option maxHeartbeats 0 in
private theorem leechInt_gram :
    ∀ i j : Fin 24,
      (∑ k : Fin 24, leechInt k i * leechInt k j) =
        8 * leechGram i j := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem leechGram_split :
    ∀ i j : Fin 24,
      leechGram i j = leechHalfGram i j + leechHalfGram j i := by
  have h : ∀ i j : Fin 24, leechHalfGram i j + leechHalfGram j i - leechGram i j = 0 := by
    decide +kernel
  exact fun i j => (sub_eq_zero.mp (h i j)).symm

set_option maxHeartbeats 0 in
private theorem leechGram_second_diag :
    leechGram (1 : Fin 24) 1 = 4 := by
  decide +kernel

private theorem leechBasis_gram (i j : Fin 24) :
    (∑ k : Fin 24, leechBasis k i * leechBasis k j) =
      (leechGram i j : ℝ) := by
  have hinv : ((Real.sqrt (8 : ℝ))⁻¹) ^ 2 = (1 / 8 : ℝ) := by
    rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 8)]
    norm_num
  have hcast :
      (∑ k : Fin 24, (leechInt k i : ℝ) * (leechInt k j : ℝ)) =
        8 * (leechGram i j : ℝ) := by
    exact_mod_cast leechInt_gram i j
  calc
    (∑ k : Fin 24, leechBasis k i * leechBasis k j) =
        ((Real.sqrt (8 : ℝ))⁻¹) ^ 2 *
          (∑ k : Fin 24, (leechInt k i : ℝ) * (leechInt k j : ℝ)) := by
      change
        (∑ k : Fin 24,
          ((Real.sqrt (8 : ℝ))⁻¹ * (leechInt k i : ℝ)) *
            ((Real.sqrt (8 : ℝ))⁻¹ * (leechInt k j : ℝ))) = _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      ring
    _ = (leechGram i j : ℝ) := by
      rw [hinv, hcast]
      ring

private theorem leech_point_norm_sq (n : Fin 24 → ℤ) :
    ‖leechLattice.point n‖ ^ 2 =
      ∑ i : Fin 24, ∑ j : Fin 24,
        (n i : ℝ) * (leechGram i j : ℝ) * (n j : ℝ) := by
  have hcoords (k : Fin 24) :
      leechLattice.point n k =
        ∑ i : Fin 24, leechBasis k i * (n i : ℝ) := by
    rfl
  calc
    ‖leechLattice.point n‖ ^ 2 =
        ∑ k : Fin 24, (∑ i : Fin 24, leechBasis k i * (n i : ℝ)) ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, hcoords, Real.norm_eq_abs, sq_abs]
    _ = ∑ k : Fin 24, ∑ i : Fin 24, ∑ j : Fin 24,
        (leechBasis k i * (n i : ℝ)) * (leechBasis k j * (n j : ℝ)) := by
      simp_rw [pow_two, Finset.sum_mul, Finset.mul_sum]
    _ = ∑ i : Fin 24, ∑ j : Fin 24,
        (n i : ℝ) * (∑ k : Fin 24, leechBasis k i * leechBasis k j) *
          (n j : ℝ) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k hk
      ring
    _ = ∑ i : Fin 24, ∑ j : Fin 24,
        (n i : ℝ) * (leechGram i j : ℝ) * (n j : ℝ) := by
      simp_rw [leechBasis_gram]

private theorem leechLattice_even :
    ∀ n : Fin 24 → ℤ,
      ∃ k : ℤ, ‖leechLattice.point n‖ ^ 2 = 2 * (k : ℝ) := by
  intro n
  refine ⟨∑ i : Fin 24, ∑ j : Fin 24,
    n i * leechHalfGram i j * n j, ?_⟩
  rw [leech_point_norm_sq]
  simp only [Int.cast_sum, Int.cast_mul]
  have hsplit (i j : Fin 24) :
      (leechGram i j : ℝ) =
        (leechHalfGram i j : ℝ) + (leechHalfGram j i : ℝ) := by
    exact_mod_cast leechGram_split i j
  have hswap :
      (∑ i : Fin 24, ∑ j : Fin 24,
        (n i : ℝ) * (leechHalfGram j i : ℝ) * (n j : ℝ)) =
      ∑ i : Fin 24, ∑ j : Fin 24,
        (n i : ℝ) * (leechHalfGram i j : ℝ) * (n j : ℝ) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    ring
  simp_rw [hsplit, mul_add, add_mul, Finset.sum_add_distrib]
  rw [hswap]
  ring

private theorem leechLattice_norm_four :
    ∃ n : Fin 24 → ℤ, ‖leechLattice.point n‖ ^ 2 = 4 := by
  refine ⟨fun i => if i = (1 : Fin 24) then (1 : ℤ) else 0, ?_⟩
  rw [leech_point_norm_sq]
  simp [ite_mul, mul_ite, leechGram_second_diag]

private theorem leechBasis_gram_matrix :
    leechBasisᵀ * leechBasis = leechGram.map (Int.cast : ℤ → ℝ) := by
  ext i j
  exact leechBasis_gram i j

private theorem leechGram_det :
    leechGram.det = 1 := by
  have hreal :
      (leechGram.map (Int.cast : ℤ → ℝ)).det = (1 : ℝ) := by
    rw [← leechBasis_gram_matrix, Matrix.det_mul, Matrix.det_transpose]
    have habs := abs_det_leechBasis
    nlinarith [sq_abs leechBasis.det]
  exact_mod_cast hreal

private theorem leech_cast_mulVec
    (A : Matrix (Fin 24) (Fin 24) ℤ) (n : Fin 24 → ℤ) :
    (fun i => ((A.mulVec n) i : ℝ)) =
      (A.map (Int.cast : ℤ → ℝ)).mulVec (fun i => (n i : ℝ)) := by
  funext i
  change ((∑ j : Fin 24, A i j * n j : ℤ) : ℝ) =
    ∑ j : Fin 24, (A i j : ℝ) * (n j : ℝ)
  simp only [Int.cast_sum, Int.cast_mul]

private theorem leechGram_mul_inv_cast :
    leechGram.map (Int.cast : ℤ → ℝ) *
      (leechGram⁻¹).map (Int.cast : ℤ → ℝ) = 1 := by
  have hunit : IsUnit leechGram.det := by
    rw [leechGram_det]
    exact isUnit_one
  have hinv : leechGram * leechGram⁻¹ = 1 :=
    Matrix.mul_nonsing_inv leechGram hunit
  ext i j
  have hij :
      (∑ k : Fin 24, leechGram i k * (leechGram⁻¹) k j) =
        (if i = j then (1 : ℤ) else 0) :=
    congrFun (congrFun hinv i) j
  change
    (∑ k : Fin 24, (leechGram i k : ℝ) * ((leechGram⁻¹) k j : ℝ)) =
      (if i = j then (1 : ℝ) else 0)
  exact_mod_cast hij

private theorem leechBasis_inv_transpose_mul :
    (leechBasis⁻¹)ᵀ * leechBasisᵀ = 1 := by
  have hunit : IsUnit leechBasis.det := by
    apply isUnit_iff_ne_zero.mpr
    intro hz
    have habs := abs_det_leechBasis
    rw [hz, abs_zero] at habs
    norm_num at habs
  rw [← Matrix.transpose_mul, Matrix.mul_nonsing_inv leechBasis hunit,
    Matrix.transpose_one]

private theorem leechBasis_dual_matrix :
    (leechBasis⁻¹)ᵀ =
      leechBasis * (leechGram⁻¹).map (Int.cast : ℤ → ℝ) := by
  have hright :
      leechBasisᵀ *
        (leechBasis * (leechGram⁻¹).map (Int.cast : ℤ → ℝ)) = 1 := by
    rw [← Matrix.mul_assoc, leechBasis_gram_matrix, leechGram_mul_inv_cast]
  calc
    (leechBasis⁻¹)ᵀ = (leechBasis⁻¹)ᵀ * 1 := by
      rw [Matrix.mul_one]
    _ = (leechBasis⁻¹)ᵀ *
        (leechBasisᵀ *
          (leechBasis * (leechGram⁻¹).map (Int.cast : ℤ → ℝ))) := by
      rw [hright]
    _ = leechBasis * (leechGram⁻¹).map (Int.cast : ℤ → ℝ) := by
      rw [← Matrix.mul_assoc, leechBasis_inv_transpose_mul, Matrix.one_mul]

private theorem leechBasis_dual_mul_gram :
    (leechBasis⁻¹)ᵀ * leechGram.map (Int.cast : ℤ → ℝ) = leechBasis := by
  rw [← leechBasis_gram_matrix, ← Matrix.mul_assoc,
    leechBasis_inv_transpose_mul, Matrix.one_mul]

private theorem leechLattice_self_dual :
    leechLattice.dual.pointSet = leechLattice.pointSet := by
  change Set.range leechLattice.dual.point = Set.range leechLattice.point
  apply Set.ext
  intro x
  constructor
  · rintro ⟨n, rfl⟩
    refine ⟨(leechGram⁻¹).mulVec n, ?_⟩
    change
      (EuclideanSpace.equiv (Fin 24) ℝ).symm
        (leechBasis.mulVec
          (fun i => (((leechGram⁻¹).mulVec n) i : ℝ))) =
      (EuclideanSpace.equiv (Fin 24) ℝ).symm
        (((leechBasis⁻¹)ᵀ).mulVec (fun i => (n i : ℝ)))
    rw [leech_cast_mulVec, leechBasis_dual_matrix]
    simp only [Matrix.mulVec_mulVec]
  · rintro ⟨n, rfl⟩
    refine ⟨leechGram.mulVec n, ?_⟩
    change
      (EuclideanSpace.equiv (Fin 24) ℝ).symm
        (((leechBasis⁻¹)ᵀ).mulVec
          (fun i => ((leechGram.mulVec n) i : ℝ))) =
      (EuclideanSpace.equiv (Fin 24) ℝ).symm
        (leechBasis.mulVec (fun i => (n i : ℝ)))
    rw [leech_cast_mulVec]
    simpa only [Matrix.mulVec_mulVec] using
      congrArg
        (fun A : Matrix (Fin 24) (Fin 24) ℝ =>
          (EuclideanSpace.equiv (Fin 24) ℝ).symm
            (A.mulVec (fun i => (n i : ℝ))))
        leechBasis_dual_mul_gram

/-- The right-hand block of a systematic generator of the extended Golay code. -/
private def leechGolayRows : List (List ℤ) :=
  [[0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
    [1, 1, 1, 0, 1, 1, 1, 0, 0, 0, 1, 0],
    [1, 1, 0, 1, 1, 1, 0, 0, 0, 1, 0, 1],
    [1, 0, 1, 1, 1, 0, 0, 0, 1, 0, 1, 1],
    [1, 1, 1, 1, 0, 0, 0, 1, 0, 1, 1, 0],
    [1, 1, 1, 0, 0, 0, 1, 0, 1, 1, 0, 1],
    [1, 1, 0, 0, 0, 1, 0, 1, 1, 0, 1, 1],
    [1, 0, 0, 0, 1, 0, 1, 1, 0, 1, 1, 1],
    [1, 0, 0, 1, 0, 1, 1, 0, 1, 1, 1, 0],
    [1, 0, 1, 0, 1, 1, 0, 1, 1, 1, 0, 0],
    [1, 1, 0, 1, 1, 0, 1, 1, 1, 0, 0, 0],
    [1, 0, 1, 1, 0, 1, 1, 1, 0, 0, 0, 1]]

private def leechGolayB : Matrix (Fin 12) (Fin 12) ℤ :=
  Matrix.of fun i j => ((leechGolayRows.getD i []).getD j 0)

/-- The integral parity-check matrix `[Bᵀ | 1]`. -/
private def leechParityCheck : Matrix (Fin 12) (Fin 24) ℤ :=
  fun r i =>
    if hi : i.1 < 12 then leechGolayB ⟨i.1, hi⟩ r
    else if i.1 = 12 + r.1 then 1 else 0

/-- Removing the common parity of each column leaves twice an integral matrix. -/
private def leechZ : Matrix (Fin 24) (Fin 24) ℤ :=
  fun i j => (leechInt i j - if j = 0 then 1 else 0) / 2

/-- The integral correction in the column sums of `leechZ`. -/
private def leechZColQuarter (j : Fin 24) : ℤ :=
  if j = 0 then 0 else if j.1 < 12 then 2 else 1

set_option maxHeartbeats 0 in
private theorem leechInt_Z_decompose :
    ∀ i j : Fin 24,
      leechInt i j = (if j = 0 then 1 else 0) + 2 * leechZ i j := by
  have h : ∀ i j : Fin 24, (if j = 0 then 1 else 0) + 2 * leechZ i j - leechInt i j = 0 := by
    decide +kernel
  exact fun i j => (sub_eq_zero.mp (h i j)).symm

set_option maxHeartbeats 0 in
private theorem leechParityCheck_Z_even :
    ∀ (r : Fin 12) (j : Fin 24),
      (2 : ℤ) ∣ ∑ i : Fin 24, leechParityCheck r i * leechZ i j := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem leechParityCheck_ones_even :
    ∀ r : Fin 12, (2 : ℤ) ∣ ∑ i : Fin 24, leechParityCheck r i := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem leechZ_col_sum :
    ∀ j : Fin 24,
      (∑ i : Fin 24, leechZ i j) =
        (if j = 0 then 2 else 0) + 4 * leechZColQuarter j := by
  decide +kernel

private theorem leech_sum_mulVec
    (A : Matrix (Fin 24) (Fin 24) ℤ) (n : Fin 24 → ℤ) :
    (∑ i : Fin 24, A.mulVec n i) =
      ∑ j : Fin 24, (∑ i : Fin 24, A i j) * n j := by
  change (∑ i : Fin 24, ∑ j : Fin 24, A i j * n j) = _
  rw [Finset.sum_comm]
  simp only [Finset.sum_mul]

private theorem leechInt_mulVec_decompose
    (n : Fin 24 → ℤ) (i : Fin 24) :
    leechInt.mulVec n i = n 0 + 2 * leechZ.mulVec n i := by
  change (∑ j : Fin 24, leechInt i j * n j) =
    n 0 + 2 * (∑ j : Fin 24, leechZ i j * n j)
  calc
    (∑ j : Fin 24, leechInt i j * n j) =
        (∑ j : Fin 24, (if j = 0 then 1 else 0) * n j) +
          ∑ j : Fin 24, 2 * leechZ i j * n j := by
      simp_rw [leechInt_Z_decompose, add_mul]
      rw [Finset.sum_add_distrib]
    _ = n 0 + 2 * (∑ j : Fin 24, leechZ i j * n j) := by
      have hfirst :
          (∑ j : Fin 24, (if j = 0 then (1 : ℤ) else 0) * n j) = n 0 := by
        simp [ite_mul]
      rw [hfirst, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro j hj
      ring

private theorem leechParityCheck_mulVec
    (n : Fin 24 → ℤ) (r : Fin 12) :
    (∑ i : Fin 24, leechParityCheck r i * leechZ.mulVec n i) =
      ∑ j : Fin 24,
        (∑ i : Fin 24, leechParityCheck r i * leechZ i j) * n j := by
  calc
    (∑ i : Fin 24, leechParityCheck r i * leechZ.mulVec n i) =
        ∑ i : Fin 24, ∑ j : Fin 24,
          (leechParityCheck r i * leechZ i j) * n j := by
      apply Finset.sum_congr rfl
      intro i hi
      change leechParityCheck r i * (∑ j : Fin 24, leechZ i j * n j) = _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      ring
    _ = ∑ j : Fin 24,
        (∑ i : Fin 24, leechParityCheck r i * leechZ i j) * n j := by
      rw [Finset.sum_comm]
      simp only [Finset.sum_mul]

private theorem leechZ_sum_mulVec (n : Fin 24 → ℤ) :
    (∑ i : Fin 24, leechZ.mulVec n i) =
      2 * n 0 + 4 * (∑ j : Fin 24, leechZColQuarter j * n j) := by
  rw [leech_sum_mulVec]
  calc
    (∑ j : Fin 24, (∑ i : Fin 24, leechZ i j) * n j) =
        (∑ j : Fin 24, (if j = 0 then 2 else 0) * n j) +
          ∑ j : Fin 24, 4 * leechZColQuarter j * n j := by
      simp_rw [leechZ_col_sum, add_mul]
      rw [Finset.sum_add_distrib]
    _ = 2 * n 0 + 4 * (∑ j : Fin 24, leechZColQuarter j * n j) := by
      have hfirst :
          (∑ j : Fin 24, (if j = 0 then (2 : ℤ) else 0) * n j) =
            2 * n 0 := by
        simp [ite_mul]
      rw [hfirst, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro j hj
      ring

private theorem leech_point_integer_coordinates
    (n : Fin 24 → ℤ) (i : Fin 24) :
    leechLattice.point n i =
      (Real.sqrt 8)⁻¹ * (leechInt.mulVec n i : ℝ) := by
  change
    (∑ j : Fin 24,
      ((Real.sqrt 8)⁻¹ * (leechInt i j : ℝ)) * (n j : ℝ)) =
    (Real.sqrt 8)⁻¹ * ((∑ j : Fin 24, leechInt i j * n j : ℤ) : ℝ)
  simp only [Int.cast_sum, Int.cast_mul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  ring

private theorem leech_point_norm_sq_integer (n : Fin 24 → ℤ) :
    ‖leechLattice.point n‖ ^ 2 =
      ((∑ i : Fin 24, (leechInt.mulVec n i) ^ 2 : ℤ) : ℝ) / 8 := by
  have hinv : ((Real.sqrt (8 : ℝ))⁻¹) ^ 2 = (1 / 8 : ℝ) := by
    rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 8)]
    norm_num
  calc
    ‖leechLattice.point n‖ ^ 2 =
        ∑ i : Fin 24,
          ((Real.sqrt 8)⁻¹ * (leechInt.mulVec n i : ℝ)) ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, leech_point_integer_coordinates,
        Real.norm_eq_abs, sq_abs]
    _ = (1 / 8 : ℝ) * ∑ i : Fin 24, (leechInt.mulVec n i : ℝ) ^ 2 := by
      simp_rw [mul_pow, hinv]
      rw [Finset.mul_sum]
    _ = ((∑ i : Fin 24, (leechInt.mulVec n i) ^ 2 : ℤ) : ℝ) / 8 := by
      push_cast
      ring

private theorem leech_point_ne_zero
    (n : Fin 24 → ℤ) (hn : n ≠ 0) :
    leechLattice.point n ≠ 0 := by
  intro hpoint
  apply hn
  have hunit : IsUnit leechBasis.det := by
    apply isUnit_iff_ne_zero.mpr
    intro hz
    have habs := abs_det_leechBasis
    rw [hz, abs_zero] at habs
    norm_num at habs
  have hv : leechBasis.mulVec (fun i => (n i : ℝ)) = 0 := by
    funext i
    exact congrArg (fun x : Euc 24 => x i) hpoint
  have hw : (fun i => (n i : ℝ)) = 0 := by
    calc
      (fun i => (n i : ℝ)) =
          (1 : Matrix (Fin 24) (Fin 24) ℝ).mulVec
            (fun i => (n i : ℝ)) := by
        simp
      _ = (leechBasis⁻¹ * leechBasis).mulVec
          (fun i => (n i : ℝ)) := by
        rw [Matrix.nonsing_inv_mul leechBasis hunit]
      _ = (leechBasis⁻¹).mulVec
          (leechBasis.mulVec (fun i => (n i : ℝ))) := by
        simp only [Matrix.mulVec_mulVec]
      _ = 0 := by
        rw [hv]
        simp
  funext i
  have hi : (n i : ℝ) = 0 := congrFun hw i
  change n i = 0
  exact_mod_cast hi

private theorem leechInt_mulVec_ne_zero
    (n : Fin 24 → ℤ) (hn : n ≠ 0) :
    leechInt.mulVec n ≠ 0 := by
  intro hx
  apply leech_point_ne_zero n hn
  ext i
  rw [leech_point_integer_coordinates]
  have hi : leechInt.mulVec n i = 0 := congrFun hx i
  simp [hi]

private theorem leech_int_sq_parity (a : ℤ) :
    (2 : ℤ) ∣ a ^ 2 - a := by
  let q : ℤ := a / 2
  have ha : a = 2 * q ∨ a = 2 * q + 1 := by
    dsimp only [q]
    omega
  rcases ha with ha | ha
  · refine ⟨2 * q ^ 2 - q, ?_⟩
    rw [ha]
    ring
  · refine ⟨2 * q ^ 2 + q, ?_⟩
    rw [ha]
    ring

private theorem leech_int_mod_two_le_sq (a : ℤ) :
    a % 2 ≤ a ^ 2 := by
  by_cases ha : a = 0
  · simp [ha]
  · have hpos : (0 : ℤ) < a ^ 2 := sq_pos_of_ne_zero ha
    omega

private def leechFirst (i : Fin 12) : Fin 24 :=
  ⟨i.val, by omega⟩

private def leechLast (i : Fin 12) : Fin 24 :=
  ⟨12 + i.val, by omega⟩

private theorem leech_sum_split (f : Fin 24 → ℤ) :
    (∑ i : Fin 24, f i) =
      (∑ i : Fin 12, f (leechFirst i)) +
        ∑ i : Fin 12, f (leechLast i) := by
  simp [Fin.sum_univ_succ, leechFirst, leechLast]
  abel

private theorem leechParityCheck_split
    (b : Fin 24 → Fin 2) (r : Fin 12) :
    (∑ i : Fin 24, leechParityCheck r i * ((b i).val : ℤ)) =
      (∑ j : Fin 12, leechGolayB j r * ((b (leechFirst j)).val : ℤ)) +
        ((b (leechLast r)).val : ℤ) := by
  have hfirst (j : Fin 12) :
      leechParityCheck r (leechFirst j) = leechGolayB j r := by
    simp [leechParityCheck, leechFirst, j.isLt]
  have hlast (j : Fin 12) :
      leechParityCheck r (leechLast j) = if j = r then 1 else 0 := by
    have hnot : ¬12 + j.val < 12 := by omega
    have heq : (12 + j.val = 12 + r.val) ↔ j = r := by
      constructor
      · intro h
        apply Fin.ext
        omega
      · rintro rfl
        rfl
    simp [leechParityCheck, leechLast, hnot, heq, Fin.ext_iff]
  rw [leech_sum_split]
  simp_rw [hfirst, hlast]
  simp [ite_mul]

/-- The rows of `leechGolayRows` as binary numbers. -/
private def golayWords : List ℕ :=
  [4094, 1143, 2619, 3357, 1679, 2887, 3491, 3793, 1897, 949, 475, 2285]

/-- The number of ones among the first `n` binary digits of `W`. -/
private def bitCount : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, W => W % 2 + bitCount n (W / 2)

/-- All sums of `W` with some of the given words, where `w` words have been taken before: either no word
was taken, or the number of words and the number of ones are together at least `8`. -/
private def golayCheck : List ℕ → ℕ → ℕ → Bool
  | [], W, w => Nat.beq w 0 || Nat.ble 8 (w + bitCount 12 W)
  | g :: gs, W, w => golayCheck gs W w && golayCheck gs (W ^^^ g) (w + 1)

private theorem bitCount_eq (n W : ℕ) :
    bitCount n W = ∑ r ∈ Finset.range n, (W.testBit r).toNat := by
  induction n generalizing W with
  | zero => simp [bitCount]
  | succ n ih =>
    rw [bitCount, ih, Finset.sum_range_succ']
    have h0 : (W.testBit 0).toNat = W % 2 := by
      rw [Nat.testBit_zero]
      rcases Nat.mod_two_eq_zero_or_one W with h | h <;> simp [h]
    simp_rw [Nat.testBit_succ, h0]
    omega

private theorem golayCheck_spec (gs : List ℕ) : ∀ W w : ℕ, golayCheck gs W w = true →
    ∀ a : ℕ → ℕ, (∀ j, a j < 2) →
      w + ∑ j ∈ Finset.range gs.length, a j = 0 ∨
      8 ≤ w + ∑ j ∈ Finset.range gs.length, a j + ∑ r ∈ Finset.range 12,
        ((W.testBit r).toNat + ∑ j ∈ Finset.range gs.length, ((gs.getD j 0).testBit r).toNat * a j) % 2 := by
  induction gs with
  | nil =>
    intro W w h a _
    simp only [golayCheck, Bool.or_eq_true, Nat.beq_eq_true_eq, Nat.ble_eq] at h
    rcases h with h | h
    · left; simpa using h
    · right
      rw [bitCount_eq] at h
      have hb : ∀ r ∈ Finset.range 12, (W.testBit r).toNat % 2 = (W.testBit r).toNat := fun r _ => by
        cases W.testBit r <;> rfl
      simp only [List.length_nil, Finset.range_zero, Finset.sum_empty, add_zero]
      rw [Finset.sum_congr rfl hb]
      exact h
  | cons g gs ih =>
    intro W w h a ha
    rw [golayCheck, Bool.and_eq_true] at h
    have hsum : ∑ j ∈ Finset.range (g :: gs).length, a j =
        (∑ j ∈ Finset.range gs.length, a (j + 1)) + a 0 := by
      rw [List.length_cons, Finset.sum_range_succ']
    have hsum2 : ∀ r, ∑ j ∈ Finset.range (g :: gs).length, (((g :: gs).getD j 0).testBit r).toNat * a j =
        (∑ j ∈ Finset.range gs.length, ((gs.getD j 0).testBit r).toNat * a (j + 1)) +
          (g.testBit r).toNat * a 0 := by
      intro r
      rw [List.length_cons, Finset.sum_range_succ']
      simp only [List.getD_cons_succ, List.getD_cons_zero]
    simp_rw [hsum, hsum2]
    have ha0 := ha 0
    obtain h0 | h1 : a 0 = 0 ∨ a 0 = 1 := by omega
    · have := ih W w h.1 (fun j => a (j + 1)) (fun j => ha _)
      simpa only [h0, mul_zero, add_zero] using this
    · right
      have h2 := ih (W ^^^ g) (w + 1) h.2 (fun j => a (j + 1)) (fun j => ha _)
      rcases h2 with h2 | h2
      · omega
      · have hmod : ∀ r ∈ Finset.range 12,
            (((W ^^^ g).testBit r).toNat +
              ∑ j ∈ Finset.range gs.length, ((gs.getD j 0).testBit r).toNat * a (j + 1)) % 2 =
            ((W.testBit r).toNat + ((∑ j ∈ Finset.range gs.length,
              ((gs.getD j 0).testBit r).toNat * a (j + 1)) + (g.testBit r).toNat * a 0)) % 2 := by
          intro r _
          rw [Nat.testBit_xor, h1, mul_one]
          generalize (∑ j ∈ Finset.range gs.length, ((gs.getD j 0).testBit r).toNat * a (j + 1)) = S
          cases W.testBit r <;> cases g.testBit r <;>
            simp only [Bool.xor_false, Bool.xor_true, Bool.false_xor, Bool.not_true, Bool.not_false,
              Bool.toNat_true, Bool.toNat_false] <;> omega
        rw [Finset.sum_congr rfl hmod] at h2
        omega

private theorem golayCheck_words : golayCheck golayWords 0 0 = true := by
  decide +kernel

private theorem golayWords_testBit : ∀ j r : Fin 12,
    leechGolayB j r = (((golayWords.getD j 0).testBit r).toNat : ℤ) := by
  have h : ∀ j r : Fin 12, (((golayWords.getD j 0).testBit r).toNat : ℤ) - leechGolayB j r = 0 := by
    decide +kernel
  exact fun j r => (sub_eq_zero.mp (h j r)).symm

/-- The 4096 binary messages give either the zero word or a word of weight at least eight. -/
private theorem leech_golay_message_weight (a : Fin 12 → Fin 2) (ha : a ≠ 0) :
      (8 : ℤ) ≤
        (∑ i : Fin 12, ((a i).val : ℤ)) +
          ∑ r : Fin 12,
            (∑ j : Fin 12, leechGolayB j r * ((a j).val : ℤ)) % 2 := by
  obtain ⟨c, hc⟩ : ∃ c : ℕ → ℕ, c = fun j => if h : j < 12 then (a ⟨j, h⟩).val else 0 := ⟨_, rfl⟩
  have hcv : ∀ j : Fin 12, c j = (a j).val := fun j => by rw [hc]; simp
  have hc2 : ∀ j, c j < 2 := fun j => by
    rw [hc]; dsimp only
    split_ifs with h
    · exact (a ⟨j, h⟩).isLt
    · exact two_pos
  have hlen : golayWords.length = 12 := rfl
  have hspec := golayCheck_spec golayWords 0 0 golayCheck_words c hc2
  simp only [hlen, Nat.zero_testBit, Bool.toNat_false, zero_add] at hspec
  rw [Finset.sum_range, Finset.sum_range] at hspec
  simp_rw [Finset.sum_range, hcv] at hspec
  rcases hspec with h | h
  · exfalso
    apply ha
    funext i
    have := (Finset.sum_eq_zero_iff.mp h) i (Finset.mem_univ i)
    exact Fin.ext this
  · simp_rw [golayWords_testBit]
    exact_mod_cast h

set_option maxHeartbeats 0 in
/-- Every nonzero binary word satisfying the Golay parity checks has weight at least eight. -/
private theorem leech_golay_binary_weight_bound
    (b : Fin 24 → Fin 2) (hb : b ≠ 0)
    (hcheck : ∀ r : Fin 12,
      (2 : ℤ) ∣ ∑ i : Fin 24, leechParityCheck r i * ((b i).val : ℤ)) :
    (8 : ℤ) ≤ ∑ i : Fin 24, ((b i).val : ℤ) := by
  let a : Fin 12 → Fin 2 := fun j => b (leechFirst j)
  have hlast (r : Fin 12) :
      ((b (leechLast r)).val : ℤ) =
        (∑ j : Fin 12,
          leechGolayB j r * ((b (leechFirst j)).val : ℤ)) % 2 := by
    have hr := hcheck r
    rw [leechParityCheck_split] at hr
    obtain ⟨t, ht⟩ := hr
    have hv := (b (leechLast r)).isLt
    omega
  have ha : a ≠ 0 := by
    intro ha0
    have hfirst0 (j : Fin 12) : b (leechFirst j) = 0 := by
      exact congrFun ha0 j
    have hval0 (j : Fin 12) :
        ((b (leechFirst j)).val : ℤ) = 0 := by
      rw [hfirst0 j]
      rfl
    have hlast0 (r : Fin 12) : b (leechLast r) = 0 := by
      have hv : ((b (leechLast r)).val : ℤ) = 0 := by
        simpa [hval0] using hlast r
      apply Fin.ext
      change (b (leechLast r)).val = 0
      exact_mod_cast hv
    apply hb
    funext i
    change b i = 0
    by_cases hi : i.val < 12
    · have hi' : leechFirst ⟨i.val, hi⟩ = i := by rfl
      rw [← hi']
      exact hfirst0 _
    · let j : Fin 12 := ⟨i.val - 12, by omega⟩
      have hj : leechLast j = i := by
        apply Fin.ext
        change 12 + (i.val - 12) = i.val
        omega
      rw [← hj]
      exact hlast0 j
  calc
    (8 : ℤ) ≤
        (∑ i : Fin 12, ((a i).val : ℤ)) +
          ∑ r : Fin 12,
            (∑ j : Fin 12, leechGolayB j r * ((a j).val : ℤ)) % 2 :=
      leech_golay_message_weight a ha
    _ = ∑ i : Fin 24, ((b i).val : ℤ) := by
      rw [leech_sum_split]
      exact congrArg (HAdd.hAdd _) (Finset.sum_congr rfl fun r _ => (hlast r).symm)

/-- The Golay parity checks and the coordinate-sum congruence force integral squared
length at least eight. -/
private theorem leech_golay_norm_bound
    (z : Fin 24 → ℤ) (hz : z ≠ 0)
    (hcheck : ∀ r : Fin 12,
      (2 : ℤ) ∣ ∑ i : Fin 24, leechParityCheck r i * z i)
    (hsum : (4 : ℤ) ∣ ∑ i : Fin 24, z i) :
    (8 : ℤ) ≤ ∑ i : Fin 24, z i ^ 2 := by
  classical
  by_cases heven : ∀ i : Fin 24, (2 : ℤ) ∣ z i
  · let y : Fin 24 → ℤ := fun i => z i / 2
    have hy (i : Fin 24) : z i = 2 * y i := by
      obtain ⟨t, ht⟩ := heven i
      dsimp only [y]
      omega
    have hy_ne : y ≠ 0 := by
      intro hy0
      apply hz
      funext i
      change z i = 0
      have hi : y i = 0 := congrFun hy0 i
      rw [hy i, hi, mul_zero]
    have hysum : (2 : ℤ) ∣ ∑ i : Fin 24, y i := by
      obtain ⟨t, ht⟩ := hsum
      have hrel :
          (∑ i : Fin 24, z i) = 2 * (∑ i : Fin 24, y i) := by
        simp_rw [hy, Finset.mul_sum]
      refine ⟨t, ?_⟩
      omega
    have hysq_even : (2 : ℤ) ∣ ∑ i : Fin 24, y i ^ 2 := by
      have hdiff :
          (2 : ℤ) ∣
            (∑ i : Fin 24, y i ^ 2) - ∑ i : Fin 24, y i := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.dvd_sum fun i _ => leech_int_sq_parity (y i)
      have hadd := dvd_add hdiff hysum
      simpa only [sub_add_cancel] using hadd
    have hy_sq_pos : (0 : ℤ) < ∑ i : Fin 24, y i ^ 2 := by
      have hsome : ∃ i : Fin 24, y i ≠ 0 := by
        by_contra hnone
        apply hy_ne
        funext i
        change y i = 0
        by_contra hi
        exact hnone ⟨i, hi⟩
      obtain ⟨i, hi⟩ := hsome
      have hsingle :
          y i ^ 2 ≤ ∑ j : Fin 24, y j ^ 2 :=
        Finset.single_le_sum (fun j _ => sq_nonneg (y j)) (Finset.mem_univ i)
      exact lt_of_lt_of_le (sq_pos_of_ne_zero hi) hsingle
    have hy_bound : (2 : ℤ) ≤ ∑ i : Fin 24, y i ^ 2 := by
      obtain ⟨t, ht⟩ := hysq_even
      omega
    calc
      (8 : ℤ) = 4 * 2 := by norm_num
      _ ≤ 4 * (∑ i : Fin 24, y i ^ 2) := by omega
      _ = ∑ i : Fin 24, z i ^ 2 := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        rw [hy i]
        ring
  · let b : Fin 24 → Fin 2 :=
      fun i => ⟨(z i % 2).toNat, by omega⟩
    have hbval (i : Fin 24) : ((b i).val : ℤ) = z i % 2 := by
      dsimp only [b]
      omega
    have hb : b ≠ 0 := by
      intro hb0
      apply heven
      intro i
      have hi : ((b i).val : ℤ) = 0 := by
        have hbi : b i = 0 := congrFun hb0 i
        rw [hbi]
        rfl
      rw [hbval i] at hi
      refine ⟨z i / 2, ?_⟩
      omega
    have hcheck_b : ∀ r : Fin 12,
        (2 : ℤ) ∣ ∑ i : Fin 24, leechParityCheck r i * ((b i).val : ℤ) := by
      intro r
      have hdiff :
          (2 : ℤ) ∣
            (∑ i : Fin 24, leechParityCheck r i * z i) -
              ∑ i : Fin 24, leechParityCheck r i * ((b i).val : ℤ) := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.dvd_sum
        intro i hi
        have hcoord : (2 : ℤ) ∣ z i - ((b i).val : ℤ) := by
          refine ⟨z i / 2, ?_⟩
          rw [hbval i]
          omega
        rw [← mul_sub]
        exact dvd_mul_of_dvd_right hcoord (leechParityCheck r i)
      convert dvd_sub (hcheck r) hdiff using 1 <;> ring
    calc
      (8 : ℤ) ≤ ∑ i : Fin 24, ((b i).val : ℤ) :=
        leech_golay_binary_weight_bound b hb hcheck_b
      _ ≤ ∑ i : Fin 24, z i ^ 2 := by
        apply Finset.sum_le_sum
        intro i hi
        rw [hbval i]
        exact leech_int_mod_two_le_sq (z i)

private theorem leechLattice_min_norm_sq
    (n : Fin 24 → ℤ) (hn : n ≠ 0) :
    (4 : ℝ) ≤ ‖leechLattice.point n‖ ^ 2 := by
  by_cases hzero : n 0 % 2 = 0
  · let k : ℤ := n 0 / 2
    have hk : n 0 = 2 * k := by
      dsimp only [k]
      omega
    let z : Fin 24 → ℤ := fun i => leechZ.mulVec n i + k
    have hx (i : Fin 24) : leechInt.mulVec n i = 2 * z i := by
      rw [leechInt_mulVec_decompose n i, hk]
      dsimp only [z]
      ring
    have hz_ne : z ≠ 0 := by
      intro hz
      apply leechInt_mulVec_ne_zero n hn
      funext i
      rw [hx i]
      have hi : z i = 0 := congrFun hz i
      simp [hi]
    have hcheck : ∀ r : Fin 12,
        (2 : ℤ) ∣ ∑ i : Fin 24, leechParityCheck r i * z i := by
      intro r
      change (2 : ℤ) ∣
        ∑ i : Fin 24, leechParityCheck r i * (leechZ.mulVec n i + k)
      simp_rw [mul_add]
      rw [Finset.sum_add_distrib]
      apply dvd_add
      · rw [leechParityCheck_mulVec]
        exact Finset.dvd_sum fun j _ =>
          dvd_mul_of_dvd_left (leechParityCheck_Z_even r j) (n j)
      · rw [← Finset.sum_mul]
        exact dvd_mul_of_dvd_left (leechParityCheck_ones_even r) k
    have hsum : (4 : ℤ) ∣ ∑ i : Fin 24, z i := by
      refine ⟨(∑ j : Fin 24, leechZColQuarter j * n j) + 7 * k, ?_⟩
      change (∑ i : Fin 24, (leechZ.mulVec n i + k)) =
        4 * ((∑ j : Fin 24, leechZColQuarter j * n j) + 7 * k)
      rw [Finset.sum_add_distrib, leechZ_sum_mulVec, hk]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    have hzb : (8 : ℤ) ≤ ∑ i : Fin 24, z i ^ 2 :=
      leech_golay_norm_bound z hz_ne hcheck hsum
    have hxsum :
        (∑ i : Fin 24, (leechInt.mulVec n i) ^ 2) =
          4 * (∑ i : Fin 24, z i ^ 2) := by
      calc
        (∑ i : Fin 24, (leechInt.mulVec n i) ^ 2) =
            ∑ i : Fin 24, 4 * z i ^ 2 := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [hx i]
          ring
        _ = 4 * (∑ i : Fin 24, z i ^ 2) := by
          rw [Finset.mul_sum]
    have hbig : (32 : ℤ) ≤ ∑ i : Fin 24, (leechInt.mulVec n i) ^ 2 := by
      rw [hxsum]
      omega
    have hbigR :
        (32 : ℝ) ≤ ((∑ i : Fin 24, (leechInt.mulVec n i) ^ 2 : ℤ) : ℝ) := by
      exact_mod_cast hbig
    rw [leech_point_norm_sq_integer]
    linarith
  · have hxne (i : Fin 24) : leechInt.mulVec n i ≠ 0 := by
      intro hi
      have hdecomp := leechInt_mulVec_decompose n i
      rw [hi] at hdecomp
      omega
    have hone (i : Fin 24) : (1 : ℤ) ≤ (leechInt.mulVec n i) ^ 2 := by
      have hpos : (0 : ℤ) < (leechInt.mulVec n i) ^ 2 :=
        sq_pos_of_ne_zero (hxne i)
      omega
    have hsum : (24 : ℤ) ≤ ∑ i : Fin 24, (leechInt.mulVec n i) ^ 2 := by
      calc
        (24 : ℤ) = ∑ _i : Fin 24, (1 : ℤ) := by norm_num
        _ ≤ ∑ i : Fin 24, (leechInt.mulVec n i) ^ 2 :=
          Finset.sum_le_sum fun i _ => hone i
    have hsumR :
        (24 : ℝ) ≤ ((∑ i : Fin 24, (leechInt.mulVec n i) ^ 2 : ℤ) : ℝ) := by
      exact_mod_cast hsum
    have hge3 : (3 : ℝ) ≤ ‖leechLattice.point n‖ ^ 2 := by
      rw [leech_point_norm_sq_integer]
      linarith
    obtain ⟨k, hk⟩ := leechLattice_even n
    have hki : (3 : ℤ) ≤ 2 * k := by
      have hkr : (3 : ℝ) ≤ 2 * (k : ℝ) := by
        linarith
      exact_mod_cast hkr
    have hk2 : (2 : ℤ) ≤ k := by omega
    have hk2R : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
    linarith

/-- The lattice is equal to its dual, all squared lengths are even integers, the shortest nonzero vectors
have squared length `4`. -/
theorem isMagicLattice_leechLattice : IsMagicLattice 24 leechLattice := by
  exact ⟨leechLattice_self_dual, leechLattice_even,
    leechLattice_min_norm_sq, leechLattice_norm_four⟩

/-- The published universal optimality and uniqueness in dimension `24` concern a lattice that exists: there
is a lattice of covolume `1` in `ℝ^24` that is equal to its dual, in which all squared lengths are even
integers, and whose shortest nonzero vectors have length `2`. -/
theorem exists_isMagicLattice_twentyFour : ∃ Λ : UnitLattice 24, IsMagicLattice 24 Λ :=
  ⟨leechLattice, isMagicLattice_leechLattice⟩

end SphericalCrystallization
