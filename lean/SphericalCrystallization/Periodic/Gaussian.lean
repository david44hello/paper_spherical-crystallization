-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SphericalCrystallization.Periodic.Definitions
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.PSeries
import Mathlib.Tactic

/-! # Gaussian sums over lattices converge -/

public section

namespace SphericalCrystallization

open scoped BigOperators Topology ENNReal
open Filter

set_option maxHeartbeats 1000000

private def gaussianFinSuccEquiv {α : Type*} (n : ℕ) :
    (Fin (n + 1) → α) ≃ α × (Fin n → α) where
  toFun k := (k 0, fun i => k i.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv k := by
    ext i
    cases i using Fin.cases <;> rfl
  right_inv p := by
    ext <;> rfl

private lemma gaussian_summable_int {a : ℝ} (ha : 0 < a) :
    Summable (fun k : ℤ => Real.exp (-a * (k : ℝ) ^ 2)) := by
  have hnat : Summable (fun n : ℕ => Real.exp (-a * (n : ℝ) ^ 2)) := by
    have hgeom : Summable (fun n : ℕ => (Real.exp (-a)) ^ n) := by
      refine summable_geometric_of_lt_one (Real.exp_nonneg _) ?_
      exact Real.exp_lt_one_iff.mpr (by linarith)
    refine Summable.of_nonneg_of_le
      (fun _ => Real.exp_nonneg _) (fun n => ?_) hgeom
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have hnsq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
      rcases n with _ | n
      · simp
      · push_cast
        nlinarith [Nat.cast_nonneg (α := ℝ) n]
    nlinarith
  rw [summable_int_iff_summable_nat_and_neg]
  refine ⟨by simpa using hnat, ?_⟩
  refine hnat.congr fun n => ?_
  simp

private lemma gaussian_summable_integer_coordinates :
    ∀ (n : ℕ) {a : ℝ}, 0 < a →
      Summable
        (fun k : Fin n → ℤ =>
          Real.exp (-a * ∑ i : Fin n, (k i : ℝ) ^ 2))
  | 0, _, _ => Summable.of_finite
  | n + 1, a, ha => by
      let e := gaussianFinSuccEquiv (α := ℤ) n
      rw [← e.symm.summable_iff]
      have hprod :
          Summable
            (fun p : ℤ × (Fin n → ℤ) =>
              Real.exp (-a * (p.1 : ℝ) ^ 2) *
                Real.exp (-a * ∑ i : Fin n, (p.2 i : ℝ) ^ 2)) :=
        (gaussian_summable_int ha).mul_of_nonneg
          (gaussian_summable_integer_coordinates n ha)
          (fun _ => Real.exp_nonneg _)
          (fun _ => Real.exp_nonneg _)
      refine hprod.congr fun p => ?_
      rw [← Real.exp_add]
      congr 1
      have hsum :
          (∑ i : Fin (n + 1), (e.symm p i : ℝ) ^ 2) =
            (p.1 : ℝ) ^ 2 + ∑ i : Fin n, (p.2 i : ℝ) ^ 2 := by
        rw [Fin.sum_univ_succ]
        rfl
      rw [hsum]
      ring

private lemma periodVector_norm_sq
    (LBasis : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℤ) :
    ‖periodVector LBasis v‖ ^ 2 =
      (LBasis 0 0 * (v 0 : ℝ) + LBasis 0 1 * (v 1 : ℝ)) ^ 2 +
        (LBasis 1 0 * (v 0 : ℝ) + LBasis 1 1 * (v 1 : ℝ)) ^ 2 := by
  simpa [periodVector, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Real.norm_eq_abs, sq_abs] using
    (EuclideanSpace.norm_sq_eq (periodVector LBasis v))

private lemma periodVector_sq_lower_bound
    {LBasis : Matrix (Fin 2) (Fin 2) ℝ} (hdet : LBasis.det ≠ 0) :
    ∃ c : ℝ, 0 < c ∧
      ∀ v : Fin 2 → ℤ,
        c * (∑ i : Fin 2, (v i : ℝ) ^ 2) ≤
          ‖periodVector LBasis v‖ ^ 2 := by
  let A : ℝ := LBasis 0 0
  let B : ℝ := LBasis 0 1
  let C : ℝ := LBasis 1 0
  let D : ℝ := LBasis 1 1
  let δ : ℝ := A * D - B * C
  let S : ℝ := A ^ 2 + B ^ 2 + C ^ 2 + D ^ 2
  let K : ℝ := S + 1
  have hδ : δ ≠ 0 := by
    simpa only [δ, A, B, C, D, Matrix.det_fin_two] using hdet
  have hS : 0 ≤ S := by
    dsimp only [S]
    positivity
  have hK : 0 < K := by
    dsimp only [K]
    linarith only [hS]
  refine ⟨δ ^ 2 / K, div_pos (sq_pos_of_ne_zero hδ) hK, ?_⟩
  intro v
  let x : ℝ := (v 0 : ℝ)
  let y : ℝ := (v 1 : ℝ)
  let u : ℝ := A * x + B * y
  let w : ℝ := C * x + D * y
  have hnorm :
      ‖periodVector LBasis v‖ ^ 2 = u ^ 2 + w ^ 2 := by
    exact periodVector_norm_sq LBasis v
  have hidentity :
      δ ^ 2 * (x ^ 2 + y ^ 2) +
          (B * u + D * w) ^ 2 + (A * u + C * w) ^ 2 =
        S * (u ^ 2 + w ^ 2) := by
    dsimp only [δ, S, u, w]
    ring
  have hsmall :
      δ ^ 2 * (x ^ 2 + y ^ 2) ≤ S * (u ^ 2 + w ^ 2) := by
    nlinarith only [
      hidentity,
      sq_nonneg (B * u + D * w),
      sq_nonneg (A * u + C * w)]
  rw [Fin.sum_univ_two, hnorm, div_mul_eq_mul_div]
  change δ ^ 2 * (x ^ 2 + y ^ 2) / K ≤ u ^ 2 + w ^ 2
  apply (div_le_iff₀ hK).2
  calc
    δ ^ 2 * (x ^ 2 + y ^ 2) ≤ S * (u ^ 2 + w ^ 2) := hsmall
    _ ≤ (u ^ 2 + w ^ 2) * K := by
      dsimp only [K]
      nlinarith only [sq_nonneg u, sq_nonneg w]

private lemma summable_gaussian_unshiftedLattice
    {LBasis : Matrix (Fin 2) (Fin 2) ℝ} (hdet : LBasis.det ≠ 0)
    {t : ℝ} (ht : 0 < t) :
    Summable fun v : Fin 2 → ℤ =>
      Real.exp (-Real.pi * t * ‖periodVector LBasis v‖ ^ 2) := by
  obtain ⟨c, hc, hbound⟩ := periodVector_sq_lower_bound hdet
  have hpt : 0 < Real.pi * t := mul_pos Real.pi_pos ht
  have hsum :
      Summable
        (fun v : Fin 2 → ℤ =>
          Real.exp (-(Real.pi * t * c) *
            ∑ i : Fin 2, (v i : ℝ) ^ 2)) :=
    gaussian_summable_integer_coordinates 2 (mul_pos hpt hc)
  refine Summable.of_nonneg_of_le
    (fun _ => Real.exp_nonneg _) (fun v => ?_) hsum
  apply Real.exp_le_exp.mpr
  have hv :=
    mul_le_mul_of_nonneg_left (hbound v) (le_of_lt hpt)
  nlinarith only [hv]

/-- The Gaussian sum over a shifted lattice converges. -/
theorem summable_gaussian_shiftedLattice {LBasis : Matrix (Fin 2) (Fin 2) ℝ} (hdet : LBasis.det ≠ 0) (a : Euc 2)
    {t : ℝ} (ht : 0 < t) :
    Summable fun v : Fin 2 → ℤ => Real.exp (-Real.pi * t * ‖a - periodVector LBasis v‖ ^ 2) := by
  have hsum :
      Summable fun v : Fin 2 → ℤ =>
        Real.exp (Real.pi * t * ‖a‖ ^ 2) *
          Real.exp (-Real.pi * (t / 2) * ‖periodVector LBasis v‖ ^ 2) :=
    (summable_gaussian_unshiftedLattice hdet (half_pos ht)).mul_left _
  refine Summable.of_nonneg_of_le
    (fun v => (Real.exp_pos _).le) (fun v => ?_) hsum
  have hnorm :
      ‖periodVector LBasis v‖ ≤ ‖a‖ + ‖a - periodVector LBasis v‖ := by
    calc
      ‖periodVector LBasis v‖ =
          ‖a - (a - periodVector LBasis v)‖ := by
            congr 1
            abel
      _ ≤ ‖a‖ + ‖a - periodVector LBasis v‖ := norm_sub_le _ _
  have hprod :
      0 ≤
        (‖a‖ + ‖a - periodVector LBasis v‖ - ‖periodVector LBasis v‖) *
          (‖a‖ + ‖a - periodVector LBasis v‖ + ‖periodVector LBasis v‖) :=
    mul_nonneg (sub_nonneg.mpr hnorm)
      (add_nonneg
        (add_nonneg (norm_nonneg a) (norm_nonneg (a - periodVector LBasis v)))
        (norm_nonneg (periodVector LBasis v)))
  have hsq :
      ‖periodVector LBasis v‖ ^ 2 ≤
        2 * ‖a‖ ^ 2 + 2 * ‖a - periodVector LBasis v‖ ^ 2 := by
    nlinarith only [hprod, sq_nonneg (‖a‖ - ‖a - periodVector LBasis v‖)]
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  nlinarith only [
    mul_le_mul_of_nonneg_left hsq (le_of_lt (mul_pos Real.pi_pos ht))]

private lemma periodVector_injective
    {LBasis : Matrix (Fin 2) (Fin 2) ℝ} (hdet : LBasis.det ≠ 0) :
    Function.Injective (periodVector LBasis) := by
  intro v w hvw
  have hvec :
      LBasis.mulVec (fun i => (v i : ℝ)) =
        LBasis.mulVec (fun i => (w i : ℝ)) := by
    simpa [periodVector] using
      congrArg (EuclideanSpace.equiv (Fin 2) ℝ) hvw
  have h₀ := congrFun hvec (0 : Fin 2)
  have h₁ := congrFun hvec (1 : Fin 2)
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h₀ h₁
  have hd :
      LBasis 0 0 * LBasis 1 1 - LBasis 0 1 * LBasis 1 0 ≠ 0 := by
    simpa only [Matrix.det_fin_two] using hdet
  have hp₀ :
      (LBasis 0 0 * LBasis 1 1 - LBasis 0 1 * LBasis 1 0) *
        ((v 0 : ℝ) - (w 0 : ℝ)) = 0 := by
    linear_combination LBasis 1 1 * h₀ - LBasis 0 1 * h₁
  have hp₁ :
      (LBasis 0 0 * LBasis 1 1 - LBasis 0 1 * LBasis 1 0) *
        ((v 1 : ℝ) - (w 1 : ℝ)) = 0 := by
    linear_combination LBasis 0 0 * h₁ - LBasis 1 0 * h₀
  have heq₀ : (v 0 : ℝ) = (w 0 : ℝ) :=
    sub_eq_zero.mp ((mul_eq_zero.mp hp₀).resolve_left hd)
  have heq₁ : (v 1 : ℝ) = (w 1 : ℝ) :=
    sub_eq_zero.mp ((mul_eq_zero.mp hp₁).resolve_left hd)
  funext i
  fin_cases i
  · exact_mod_cast heq₀
  · exact_mod_cast heq₁

private lemma unitLattice_gaussian_energy
    (Λ : UnitLattice 2) {t : ℝ} (ht : 0 < t) :
    (∑' x : {x : Euc 2 // x ∈ Λ.pointSet ∧ x ≠ 0},
      ENNReal.ofReal (gaussPotential t (‖x.1‖ ^ 2))) =
        ENNReal.ofReal (Λ.thetaSeries t - 1) := by
  classical
  have hdet : Λ.basis.det ≠ 0 := by
    intro h
    have habs := Λ.det_abs_one
    rw [h, abs_zero] at habs
    norm_num at habs
  have hinj : Function.Injective Λ.point := by
    change Function.Injective (periodVector Λ.basis)
    exact periodVector_injective hdet
  have hpoint_zero :
      Λ.point (0 : Fin 2 → ℤ) = 0 := by
    have hz :
        Λ.basis.mulVec (fun _ : Fin 2 => (0 : ℝ)) = 0 := by
      funext i
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        mul_zero, add_zero, Pi.zero_apply]
    simp only [UnitLattice.point, Pi.zero_apply, Int.cast_zero]
    rw [hz]
    simp
  let f : (Fin 2 → ℤ) → ℝ :=
    fun v => Real.exp (-Real.pi * t * ‖Λ.point v‖ ^ 2)
  have hf : Summable f := by
    change
      Summable
        (fun v : Fin 2 → ℤ =>
          Real.exp (-Real.pi * t *
            ‖periodVector Λ.basis v‖ ^ 2))
    exact summable_gaussian_unshiftedLattice hdet ht
  have hf_nonneg (v : Fin 2 → ℤ) : 0 ≤ f v := by
    exact (Real.exp_pos _).le
  have hfsub :
      Summable (fun v : {v : Fin 2 → ℤ // v ≠ 0} => f v.1) :=
    hf.subtype _
  have hofReal :
      (∑' v : {v : Fin 2 → ℤ // v ≠ 0}, ENNReal.ofReal (f v.1)) =
        ENNReal.ofReal (∑' v : {v : Fin 2 → ℤ // v ≠ 0}, f v.1) := by
    symm
    exact ENNReal.ofReal_tsum_of_nonneg
      (fun v : {v : Fin 2 → ℤ // v ≠ 0} => hf_nonneg v.1)
      hfsub
  have hf0 : f (0 : Fin 2 → ℤ) = 1 := by
    simp [f, hpoint_zero]
  have hsplit :
      1 + (∑' v : {v : Fin 2 → ℤ // v ≠ 0}, f v.1) =
        Λ.thetaSeries t := by
    let e0 :
        {v : Fin 2 → ℤ // v ≠ 0} ≃
          {v : Fin 2 → ℤ // v ∉ ({0} : Finset (Fin 2 → ℤ))} :=
      { toFun := fun v =>
          ⟨v.1, by
            simpa only [Finset.mem_singleton] using v.2⟩
        invFun := fun v =>
          ⟨v.1, by
            simpa only [Finset.mem_singleton] using v.2⟩
        left_inv := by
          intro v
          apply Subtype.ext
          rfl
        right_inv := by
          intro v
          apply Subtype.ext
          rfl }
    have hreindex :
        (∑' v : {v : Fin 2 → ℤ // v ≠ 0}, f v.1) =
          ∑' v : {v : Fin 2 → ℤ // v ∉ ({0} : Finset (Fin 2 → ℤ))},
            f v.1 := by
      exact e0.tsum_eq (fun v => f v.1)
    have hs :
        (∑ v ∈ ({0} : Finset (Fin 2 → ℤ)), f v) +
            (∑' v : {v : Fin 2 → ℤ // v ∉ ({0} : Finset (Fin 2 → ℤ))},
              f v.1) =
          ∑' v, f v := by
      exact hf.sum_add_tsum_subtype_compl _
    rw [← hreindex] at hs
    change
      1 + (∑' v : {v : Fin 2 → ℤ // v ≠ 0}, f v.1) =
        ∑' v, f v
    simpa only [Finset.sum_singleton, hf0] using hs
  have htail :
      (∑' v : {v : Fin 2 → ℤ // v ≠ 0}, f v.1) =
        Λ.thetaSeries t - 1 := by
    apply (eq_sub_iff_add_eq).2
    exact (add_comm _ _).trans hsplit
  let e :
      {v : Fin 2 → ℤ // v ≠ 0} ≃
        {x : Euc 2 // x ∈ Λ.pointSet ∧ x ≠ 0} :=
    Equiv.ofBijective
      (fun v =>
        ⟨Λ.point v.1,
          ⟨⟨v.1, rfl⟩, by
            intro hv
            exact v.2 (hinj (hv.trans hpoint_zero.symm))⟩⟩)
      (by
        constructor
        · intro v w hvw
          apply Subtype.ext
          exact hinj (congrArg Subtype.val hvw)
        · intro x
          rcases x.2.1 with ⟨v, hv⟩
          have hv0 : v ≠ 0 := by
            intro hv0
            apply x.2.2
            rw [← hv, hv0, hpoint_zero]
          refine ⟨⟨v, hv0⟩, ?_⟩
          exact Subtype.ext hv)
  have heval (v : {v : Fin 2 → ℤ // v ≠ 0}) :
      (e v).1 = Λ.point v.1 := by
    rfl
  let g :
      {x : Euc 2 // x ∈ Λ.pointSet ∧ x ≠ 0} → ℝ≥0∞ :=
    fun x => ENNReal.ofReal (gaussPotential t (‖x.1‖ ^ 2))
  change (∑' x : {x : Euc 2 // x ∈ Λ.pointSet ∧ x ≠ 0}, g x) = _
  calc
    (∑' x : {x : Euc 2 // x ∈ Λ.pointSet ∧ x ≠ 0}, g x) =
        ∑' v : {v : Fin 2 → ℤ // v ≠ 0}, g (e v) := by
      exact (e.tsum_eq g).symm
    _ = ∑' v : {v : Fin 2 → ℤ // v ≠ 0}, ENNReal.ofReal (f v.1) := by
      apply tsum_congr
      intro v
      change
        ENNReal.ofReal (gaussPotential t (‖(e v).1‖ ^ 2)) =
          ENNReal.ofReal (f v.1)
      rw [heval]
      rfl
    _ = ENNReal.ofReal (∑' v : {v : Fin 2 → ℤ // v ≠ 0}, f v.1) :=
      hofReal
    _ = ENNReal.ofReal (Λ.thetaSeries t - 1) :=
      congrArg ENNReal.ofReal htail

/-- The energy of the triangular lattice is its theta series without the term of the zero vector. -/
theorem triangularEnergy_gaussPotential {t : ℝ} (ht : 0 < t) :
    triangularEnergy (gaussPotential t) = ENNReal.ofReal (triangularLattice.thetaSeries t - 1) := by
  exact unitLattice_gaussian_energy triangularLattice ht

end SphericalCrystallization
