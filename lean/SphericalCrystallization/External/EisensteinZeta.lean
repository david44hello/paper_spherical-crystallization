/-
Copyright (c) 2026 Google LLC and the contributors of the repository google-deepmind/formal-papers.
Released under the Apache License 2.0; see LICENSE.
Source: https://github.com/google-deepmind/formal-papers, the formalization of arXiv:2510.24271 (Papers/arxiv_2510_24271/EisensteinZeta.lean) and PaperLib/NumberTheory/LSeries/HurwitzDirichlet.lean.
Changes: the part up to the factorization, adapted to Lean 4.35.
-/
module

public import SphericalCrystallization.External.EisensteinPrimes
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Mathlib.NumberTheory.LSeries.HurwitzZeta
import SphericalCrystallization.External.EisensteinNorm
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.LSeries.ZMod
import Mathlib.Tactic

/-! # The zeta function of the Eisenstein integers is 6 ζ(s) L(s, χ₋₃) -/

public section

namespace Papers.arxiv_2510_24271

open Complex
open QuadraticAlgebra (EisensteinInt)
open scoped QuadraticAlgebra Topology

private lemma zmod_three_cases (x : ZMod 3) : x = 0 ∨ x = 1 ∨ x = 2 := by revert x; decide

/-- The unique odd (quadratic, primitive) complex Dirichlet character modulo `3`, sending `0 ↦ 0`,
`1 ↦ 1`, and `2 ↦ -1`. -/
noncomputable def chi3 : DirichletCharacter ℂ 3 where
  toFun x := if x = 0 then 0 else if x = 1 then 1 else -1
  map_one' := by simp
  map_mul' x y := by
    have h20 : (2 : ZMod 3) ≠ 0 := by decide
    have h21 : (2 : ZMod 3) ≠ 1 := by decide
    have h22 : (2 : ZMod 3) * 2 = 1 := by decide
    rcases zmod_three_cases x with rfl | rfl | rfl <;>
      rcases zmod_three_cases y with rfl | rfl | rfl <;> simp [h20, h21, h22]
  map_nonunit' x hx := by
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    rw [ite_eq_left (Classical.not_not.mp (mt isUnit_iff_ne_zero.mpr hx))]

/-- Pointwise evaluation formula for `chi3` on `ZMod 3`. -/
theorem chi3_apply (x : ZMod 3) :
    chi3 x = if x = 0 then 0 else if x = 1 then 1 else -1 := by rfl

/-- `chi3 0 = 0`. -/
@[simp] theorem chi3_zero : chi3 0 = 0 := chi3.map_zero' (by decide)

/-- `chi3 1 = 1`. -/
theorem chi3_one : chi3 1 = 1 := map_one chi3

/-- `chi3 2 = -1`. -/
@[simp] theorem chi3_two : chi3 2 = -1 := by
  rw [chi3_apply]; simp [show (2 : ZMod 3) ≠ 0 by decide, show (2 : ZMod 3) ≠ 1 by decide]

/-- The continued Dirichlet `L`-function `L_3(s) = L(s, chi3)`. -/
noncomputable def L3 (s : ℂ) : ℂ := DirichletCharacter.LFunction chi3 s

/-- Pointwise evaluation formula for `L3`. -/
@[simp] theorem L3_apply (s : ℂ) : L3 s = DirichletCharacter.LFunction chi3 s := by rfl

/-- Hurwitz zeta representation of `L3`: for every `s : ℂ`,
`L3 s = 3 ^ (-s) * (hurwitzZeta (1 / 3) s - hurwitzZeta (2 / 3) s)`. -/
theorem L3_eq_sub_hurwitzZeta (s : ℂ) :
    L3 s = (3 : ℂ) ^ (-s) *
      (HurwitzZeta.hurwitzZeta ((1 / 3 : ℝ) : UnitAddCircle) s -
        HurwitzZeta.hurwitzZeta ((2 / 3 : ℝ) : UnitAddCircle) s) := by
  rw [L3_apply, DirichletCharacter.LFunction, ZMod.LFunction]
  have huniv : (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} := by decide
  have h01 : (0 : ZMod 3) ∉ ({1, 2} : Finset (ZMod 3)) := by decide
  have h12 : (1 : ZMod 3) ∉ ({2} : Finset (ZMod 3)) := by decide
  rw [huniv, Finset.sum_insert h01, Finset.sum_insert h12, Finset.sum_singleton]
  have hz1 : ZMod.toAddCircle (1 : ZMod 3) = ((1 / 3 : ℝ) : UnitAddCircle) := by
    rw [show (1 : ZMod 3) = ((1 : ℕ) : ZMod 3) by rfl, ZMod.toAddCircle_natCast]
    norm_num
  have hz2 : ZMod.toAddCircle (2 : ZMod 3) = ((2 / 3 : ℝ) : UnitAddCircle) := by
    rw [show (2 : ZMod 3) = ((2 : ℕ) : ZMod 3) by rfl, ZMod.toAddCircle_natCast]
    norm_num
  rw [chi3_zero, chi3_one, chi3_two, hz1, hz2]
  simp only [Nat.cast_ofNat, zero_mul, zero_add, one_mul, neg_one_mul, ← sub_eq_add_neg]

/-- The Dedekind zeta series of `QuadraticAlgebra.EisensteinInt`, summed over nonzero
Eisenstein integers. -/
noncomputable def zeta3Sum (s : ℂ) : ℂ :=
  ∑' z : {z : EisensteinInt // z ≠ 0}, (z.1.natNorm : ℂ) ^ (-s)

/-- Pointwise evaluation formula for `zeta3Sum`. -/
@[simp] theorem zeta3Sum_apply (s : ℂ) :
    zeta3Sum s = ∑' z : {z : EisensteinInt // z ≠ 0}, (z.1.natNorm : ℂ) ^ (-s) := by rfl

/-- Analytic continuation of the Dedekind zeta function of `EisensteinInt`:
`zeta3 s = 6 * riemannZeta s * L3 s`. -/
noncomputable def zeta3 (s : ℂ) : ℂ := 6 * riemannZeta s * L3 s

/-- Pointwise evaluation formula for `zeta3`. -/
@[simp] theorem zeta3_apply (s : ℂ) : zeta3 s = 6 * riemannZeta s * L3 s := by rfl

private lemma chi3_zetaMul_prime_pow (p k : ℕ) (hp : p.Prime) :
    chi3.zetaMul (p ^ k) =
      if p = 3 then 1
      else if p % 3 = 1 then (k + 1 : ℂ)
      else if Even k then 1 else 0 := by
  simp only [DirichletCharacter.zetaMul, ArithmeticFunction.coe_zeta_mul_apply,
    Nat.sum_divisors_prime_pow hp]
  have hpow : ∀ i : ℕ, toArithmeticFunction (chi3 ·) (p ^ i) = (chi3 p) ^ i := by
    intro i
    dsimp [toArithmeticFunction]
    rw [ite_eq_right (pow_ne_zero i hp.ne_zero), Nat.cast_pow, map_pow]
  simp_rw [hpow]
  by_cases hp3 : p = 3
  · subst hp3
    have h3 : chi3 (3 : ℕ) = 0 := by
      rw [show ((3 : ℕ) : ZMod 3) = 0 by decide, chi3_zero]
    simp only [↓reduceIte, h3]
    rw [Finset.sum_range_succ', pow_zero]
    simp
  · simp only [hp3, ↓reduceIte]
    have hmod : p % 3 = 1 ∨ p % 3 = 2 := by
      have hdiv : ¬ 3 ∣ p := fun h ↦
        hp3 (((hp.eq_one_or_self_of_dvd 3 h).resolve_left (by decide)).symm)
      omega
    rcases hmod with h1 | h2
    · have hp_one : (p : ZMod 3) = 1 := by
        rw [← ZMod.natCast_mod, h1]; rfl
      simp [h1, hp_one, chi3_one]
    · have hp_two : (p : ZMod 3) = 2 := by
        rw [← ZMod.natCast_mod, h2]; rfl
      have hne1 : p % 3 ≠ 1 := by omega
      simp only [hne1, ↓reduceIte, hp_two, chi3_two, neg_one_geom_sum, Nat.even_add_one, ite_not]

private lemma normRepCount_eq_six_mul_zetaMul {n : ℕ} (hn : 0 < n) :
    (EisensteinInt.normRepCount n : ℂ) = 6 * chi3.zetaMul n := by
  have hmult : chi3.zetaMul n = ∏ p ∈ n.primeFactors, chi3.zetaMul (p ^ n.factorization p) := by
    have hm := DirichletCharacter.isMultiplicative_zetaMul chi3
    have hprod : ∀ (S : Finset ℕ) (f : ℕ → ℕ),
        (∀ p ∈ S, ∀ q ∈ S, p ≠ q → Nat.Coprime (f p) (f q)) →
        chi3.zetaMul (∏ p ∈ S, f p) = ∏ p ∈ S, chi3.zetaMul (f p) := by
      classical
      intro S f hcop
      induction S using Finset.induction with
      | empty => simp [hm.1]
      | insert a S ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha,
          hm.2 (Nat.Coprime.prod_right fun b hb ↦
            hcop a (Finset.mem_insert_self a S) b (Finset.mem_insert_of_mem hb)
              (fun h ↦ ha (h ▸ hb))),
          ih (fun p hp q hq hpq ↦
            hcop p (Finset.mem_insert_of_mem hp) q (Finset.mem_insert_of_mem hq) hpq)]
    conv_lhs =>
      rw [← Nat.prod_factorization_pow_eq_self hn.ne', Finsupp.prod, Nat.support_factorization]
    exact hprod _ _ fun p hp q hq hpq ↦ Nat.coprime_pow_primes _ _
      (Nat.prime_of_mem_primeFactors hp) (Nat.prime_of_mem_primeFactors hq) hpq
  by_cases heven : ∀ q : ℕ, q.Prime → q % 3 = 2 → Even (n.factorization q)
  · rw [EisensteinInt.normRepCount_eq_six_mul_prod hn heven, hmult]
    push_cast
    congr 1
    rw [← Finset.prod_filter_mul_prod_filter_not n.primeFactors (fun p ↦ p % 3 = 1)]
    have hrest :
        ∏ p ∈ n.primeFactors with ¬ p % 3 = 1, chi3.zetaMul (p ^ n.factorization p) = 1 := by
      refine Finset.prod_eq_one fun p hp ↦ ?_
      rw [Finset.mem_filter] at hp
      have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp.1
      rw [chi3_zetaMul_prime_pow p (n.factorization p) hprime]
      by_cases hp3 : p = 3
      · simp [hp3]
      · have hp2 : p % 3 = 2 := by
          have hdiv : ¬ 3 ∣ p := fun h ↦
            hp3 (((hprime.eq_one_or_self_of_dvd 3 h).resolve_left (by decide)).symm)
          omega
        simp [hp3, hp2, heven p hprime hp2]
    rw [hrest, mul_one]
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    rw [Finset.mem_filter] at hp
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp.1
    rw [chi3_zetaMul_prime_pow p (n.factorization p) hprime]
    have hp3 : p ≠ 3 := by intro h; subst h; omega
    simp [hp3, hp.2]
  · push Not at heven
    obtain ⟨q, hq, hq2, hq_even⟩ := heven
    have hq_odd := Nat.not_even_iff_odd.mp hq_even
    have hq_nodd : ¬ Even (n.factorization q) := Nat.not_even_iff_odd.mpr hq_odd
    rw [EisensteinInt.normRepCount_eq_zero_of_odd_mod_three_eq_two hn hq hq2 hq_odd,
      Nat.cast_zero, hmult]
    have hq_mem : q ∈ n.primeFactors := by
      rw [Nat.mem_primeFactors]
      refine ⟨hq, ?_, hn.ne'⟩
      exact Nat.dvd_of_factorization_pos (by rcases hq_odd with ⟨t, ht⟩; omega)
    have hq3 : q ≠ 3 := by intro h; subst h; omega
    have hq_zero : chi3.zetaMul (q ^ n.factorization q) = 0 := by
      rw [chi3_zetaMul_prime_pow q (n.factorization q) hq]
      simp [hq3, hq2, hq_nodd]
    rw [Finset.prod_eq_zero hq_mem hq_zero, mul_zero]

private lemma card_natNorm_fiber {n : ℕ} (hn : 0 < n) :
    Finite {z : {z : EisensteinInt // z ≠ 0} // z.1.natNorm = n} ∧
      ∑' _ : {z : {z : EisensteinInt // z ≠ 0} // z.1.natNorm = n}, (1 : ℝ) =
        (EisensteinInt.normRepCount n : ℝ) := by
  let S := EisensteinInt.normElementSet n
  have hS_fin : S.Finite := EisensteinInt.normElementSet_finite hn
  let e : {z : {z : EisensteinInt // z ≠ 0} // z.1.natNorm = n} ≃ S :=
    { toFun z := ⟨z.1.1, z.2⟩
      invFun w := ⟨⟨w.1, fun h0 ↦ by
        have hw : w.1.natNorm = n := w.2
        rw [h0, map_zero] at hw
        exact hn.ne' hw.symm⟩, w.2⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  have : Fintype S := hS_fin.fintype
  have hfin : Finite {z : {z : EisensteinInt // z ≠ 0} // z.1.natNorm = n} :=
    Finite.of_equiv S e.symm
  refine ⟨hfin, ?_⟩
  let : Fintype {z : {z : EisensteinInt // z ≠ 0} // z.1.natNorm = n} := Fintype.ofFinite _
  rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    Fintype.card_congr e, EisensteinInt.normRepCount_eq_ncard_normElementSet,
    Set.ncard_eq_toFinset_card' S, Set.toFinset_card]

/-- The Dedekind zeta series `zeta3Sum` is absolutely summable for `1 < s.re`. -/
theorem summable_zeta3Sum {s : ℂ} (hs : 1 < s.re) :
    Summable (fun z : {z : EisensteinInt // z ≠ 0} ↦ (z.1.natNorm : ℂ) ^ (-s)) := by
  let Z := {z : EisensteinInt // z ≠ 0}
  let π : Z → ℕ := fun z ↦ z.1.natNorm
  let g : Z → ℂ := fun z ↦ (z.1.natNorm : ℂ) ^ (-s)
  refine Summable.of_norm ?_
  rw [← (Equiv.sigmaFiberEquiv π).summable_iff]
  refine summable_sigma_of_nonneg (fun _ ↦ norm_nonneg _) |>.mpr ⟨?_, ?_⟩
  · intro n
    rcases eq_or_ne n 0 with rfl | hn
    · have : IsEmpty {z : Z // π z = 0} :=
        ⟨fun z ↦ z.1.2 (EisensteinInt.natNorm_eq_zero_iff.mp z.2)⟩
      exact summable_empty
    · have := (card_natNorm_fiber (Nat.pos_of_ne_zero hn)).1
      exact Summable.of_finite
  · have hsum_zetaMul : Summable (fun n : ℕ ↦ 6 * ‖LSeries.term chi3.zetaMul s n‖) :=
      ((summable_norm_iff.mpr (chi3.LSeriesSummable_zetaMul hs)).mul_left 6)
    refine hsum_zetaMul.congr fun n ↦ ?_
    rcases eq_or_ne n 0 with rfl | hn
    · have : IsEmpty {z : Z // π z = 0} :=
        ⟨fun z ↦ z.1.2 (EisensteinInt.natNorm_eq_zero_iff.mp z.2)⟩
      rw [tsum_empty, LSeries.term_zero, _root_.norm_zero, mul_zero]
    · have hfib := card_natNorm_fiber (Nat.pos_of_ne_zero hn)
      have := hfib.1
      have hterm : ∀ z : {z : Z // π z = n},
          ‖(((Equiv.sigmaFiberEquiv π ⟨n, z⟩).1 : EisensteinInt).natNorm : ℂ) ^ (-s)‖ =
            ‖(n : ℂ) ^ (-s)‖ * (1 : ℝ) := fun z ↦ by
        rw [Equiv.sigmaFiberEquiv_apply, show z.1.1.natNorm = n from z.2, mul_one]
      have hrhs : (∑' z : {z : Z // π z = n},
          ‖(((Equiv.sigmaFiberEquiv π ⟨n, z⟩).1 : EisensteinInt).natNorm : ℂ) ^ (-s)‖) =
            (EisensteinInt.normRepCount n : ℝ) * ‖(n : ℂ) ^ (-s)‖ := by
        rw [tsum_congr hterm, tsum_mul_left, hfib.2, mul_comm]
      rw [hrhs, LSeries.term_of_ne_zero hn, Complex.cpow_neg, div_eq_mul_inv, norm_mul,
        ← norm_mul, ← Complex.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 6), ← norm_mul,
        ← mul_assoc, Complex.ofReal_ofNat,
        show (6 : ℂ) * chi3.zetaMul n = (EisensteinInt.normRepCount n : ℂ) from
          (normRepCount_eq_six_mul_zetaMul (Nat.pos_of_ne_zero hn)).symm,
        norm_mul, Complex.norm_natCast]

/-- Factorization of the Eisenstein Dedekind zeta function (`1 < s.re`):
`zeta3Sum s = 6 * riemannZeta s * L3 s`. -/
theorem zeta3Sum_eq_zeta3 {s : ℂ} (hs : 1 < s.re) : zeta3Sum s = zeta3 s := by
  let Z := {z : EisensteinInt // z ≠ 0}
  let π : Z → ℕ := fun z ↦ z.1.natNorm
  let g : Z → ℂ := fun z ↦ (z.1.natNorm : ℂ) ^ (-s)
  have hsum_g : Summable g := summable_zeta3Sum hs
  have hsum_sig : Summable (g ∘ Equiv.sigmaFiberEquiv π) :=
    (Equiv.sigmaFiberEquiv π).summable_iff.mpr hsum_g
  have hfib_sum : ∀ n : ℕ,
      Summable (fun z : {z : Z // π z = n} ↦ g (Equiv.sigmaFiberEquiv π ⟨n, z⟩)) := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · have : IsEmpty {z : Z // π z = 0} :=
        ⟨fun z ↦ z.1.2 (EisensteinInt.natNorm_eq_zero_iff.mp z.2)⟩
      exact summable_empty
    · have := (card_natNorm_fiber (Nat.pos_of_ne_zero hn)).1
      exact Summable.of_finite
  have hzeta3Sum : zeta3Sum s = 6 * LSeries chi3.zetaMul s := by
    have hsig := hsum_sig.tsum_sigma' hfib_sum
    simp only [Function.comp_apply] at hsig
    rw [zeta3Sum_apply, ← (Equiv.sigmaFiberEquiv π).tsum_eq g, hsig,
      LSeries, ← (chi3.LSeriesSummable_zetaMul hs).tsum_mul_left 6]
    refine tsum_congr fun n ↦ ?_
    rcases eq_or_ne n 0 with rfl | hn
    · have : IsEmpty {z : Z // π z = 0} :=
        ⟨fun z ↦ z.1.2 (EisensteinInt.natNorm_eq_zero_iff.mp z.2)⟩
      rw [tsum_empty, LSeries.term_zero, mul_zero]
    · have hfib := card_natNorm_fiber (Nat.pos_of_ne_zero hn)
      have := hfib.1
      have hterm : ∀ z : {z : Z // π z = n},
          g (Equiv.sigmaFiberEquiv π ⟨n, z⟩) = (n : ℂ) ^ (-s) := fun z ↦ by
        dsimp [g, Equiv.sigmaFiberEquiv]
        rw [show z.1.1.natNorm = n from z.2]
      simp_rw [hterm]
      have hcard := congrArg (fun x : ℝ ↦ (x : ℂ)) hfib.2
      simp only [Complex.ofReal_tsum, Complex.ofReal_one, Complex.ofReal_natCast] at hcard
      have hsum_one : ∑' _ : {z : Z // π z = n}, (n : ℂ) ^ (-s) =
          (EisensteinInt.normRepCount n : ℂ) * (n : ℂ) ^ (-s) := by
        rw [← mul_one ((n : ℂ) ^ (-s)), tsum_mul_left, hcard, mul_one, mul_comm]
      rw [hsum_one, normRepCount_eq_six_mul_zetaMul (Nat.pos_of_ne_zero hn),
        LSeries.term_of_ne_zero hn, Complex.cpow_neg, div_eq_mul_inv]
      ring
  have hconv : LSeries chi3.zetaMul s = riemannZeta s * L3 s := by
    rw [DirichletCharacter.zetaMul, ← ArithmeticFunction.coe_mul, LSeries_convolution',
      L3_apply, chi3.LFunction_eq_LSeries hs]
    · congr 1
      · simp_rw [← ArithmeticFunction.LSeries_zeta_eq_riemannZeta hs,
          ← ArithmeticFunction.natCoe_apply]
      · exact (LSeries_congr chi3.apply_eq_toArithmeticFunction_apply s).symm
    · exact ArithmeticFunction.LSeriesSummable_zeta_iff.mpr hs
    · exact (LSeriesSummable_congr _ fun hn ↦
        (chi3.apply_eq_toArithmeticFunction_apply hn).symm).mpr <|
        ZMod.LSeriesSummable_of_one_lt_re chi3 hs
  rw [hzeta3Sum, hconv, zeta3_apply, mul_assoc]

end Papers.arxiv_2510_24271
