-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SphericalCrystallization.Core.Basic
public import SphericalCrystallization.Theorems.Prelude

@[expose] public section

namespace SphericalCrystallization

open scoped BigOperators Topology ENNReal Matrix Classical FourierTransform
open MeasureTheory Filter

/-! ### Part 1: Eisenstein irreducibility and `d` distinct real roots (Lemma 5.1, eq. 5.3) -/

private noncomputable def eisensteinProd (d m₀ : ℕ) : Polynomial ℤ :=
  ∏ j : Fin d, (Polynomial.X - Polynomial.C (2 * (m₀ : ℤ) * ((j.1 : ℤ) + 1)))

private noncomputable def eisensteinPoly (d m₀ : ℕ) : Polynomial ℤ :=
  eisensteinProd d m₀ - Polynomial.C 2

private lemma eisensteinProd_monic (d m₀ : ℕ) : (eisensteinProd d m₀).Monic := by
  unfold eisensteinProd
  exact Polynomial.monic_prod_of_monic _ _ fun j _ => Polynomial.monic_X_sub_C _

private lemma eisensteinProd_natDegree (d m₀ : ℕ) : (eisensteinProd d m₀).natDegree = d := by
  unfold eisensteinProd
  rw [Polynomial.natDegree_prod_of_monic _ _ fun j _ => Polynomial.monic_X_sub_C _]
  simp_rw [Polynomial.natDegree_X_sub_C]
  simp

private lemma eisensteinPoly_monic (d m₀ : ℕ) (hd : 2 ≤ d) : (eisensteinPoly d m₀).Monic := by
  unfold eisensteinPoly
  have hdeg : (Polynomial.C (2 : ℤ)).degree < (eisensteinProd d m₀).degree := by
    rw [Polynomial.degree_eq_natDegree (eisensteinProd_monic d m₀).ne_zero, eisensteinProd_natDegree]
    calc (Polynomial.C (2 : ℤ)).degree ≤ 0 := Polynomial.degree_C_le
      _ < (d : WithBot ℕ) := by exact_mod_cast (by omega : 0 < d)
  exact (eisensteinProd_monic d m₀).sub_of_left hdeg

private lemma eisensteinPoly_natDegree (d m₀ : ℕ) (hd : 2 ≤ d) :
    (eisensteinPoly d m₀).natDegree = d := by
  unfold eisensteinPoly
  rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
  · exact eisensteinProd_natDegree d m₀
  · rw [eisensteinProd_natDegree, Polynomial.natDegree_C]
    omega

private lemma eisensteinPoly_irreducible_rat (d m₀ : ℕ) (hd : 2 ≤ d) :
    Irreducible (Polynomial.map (Int.castRingHom ℚ) (eisensteinPoly d m₀)) := by
  have hmonic := eisensteinPoly_monic d m₀ hd
  have hdeg := eisensteinPoly_natDegree d m₀ hd
  have hprim : (eisensteinPoly d m₀).IsPrimitive := hmonic.isPrimitive
  refine (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hprim).mp ?_
  let I : Ideal ℤ := Ideal.span {(2 : ℤ)}
  have hI_prime : I.IsPrime := by
    rw [Ideal.span_singleton_prime (by norm_num : (2 : ℤ) ≠ 0)]
    exact Int.prime_two
  have hlead : (eisensteinPoly d m₀).leadingCoeff ∉ I := by
    rw [hmonic.leadingCoeff, Ideal.mem_span_singleton]
    omega
  have hdeg_pos : 0 < (eisensteinPoly d m₀).degree := by
    rw [Polynomial.degree_eq_natDegree hmonic.ne_zero, hdeg]
    exact_mod_cast (by omega : 0 < d)
  have hcoeff_mem : ∀ n : ℕ, (n : WithBot ℕ) < (eisensteinPoly d m₀).degree →
      (eisensteinPoly d m₀).coeff n ∈ I := by
    intro n hn
    rw [Polynomial.degree_eq_natDegree hmonic.ne_zero, hdeg] at hn
    have hnd : n < d := by exact_mod_cast hn
    rw [Ideal.mem_span_singleton]
    have hmap : Polynomial.map (Int.castRingHom (ZMod 2)) (eisensteinProd d m₀) =
        Polynomial.X ^ d := by
      unfold eisensteinProd
      rw [Polynomial.map_prod]
      have hfac : ∀ j : Fin d,
          Polynomial.map (Int.castRingHom (ZMod 2))
            (Polynomial.X - Polynomial.C (2 * (m₀ : ℤ) * ((j.1 : ℤ) + 1))) = Polynomial.X := by
        intro j
        rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
        have hzero : Int.castRingHom (ZMod 2) (2 * (m₀ : ℤ) * ((j.1 : ℤ) + 1)) = 0 := by
          have h2 : (2 : ZMod 2) = 0 := rfl
          simp [h2]
        rw [hzero, map_zero, sub_zero]
      simp_rw [hfac]
      simp
    have hq_zero : (((eisensteinProd d m₀).coeff n : ℤ) : ZMod 2) = 0 := by
      have h1 := congr_arg (fun p => p.coeff n) hmap
      simp only [Polynomial.coeff_map, eq_intCast, Polynomial.coeff_X_pow] at h1
      rw [h1]
      simp [hnd.ne]
    have h2dvd_q : (2 : ℤ) ∣ (eisensteinProd d m₀).coeff n := by
      have h := (ZMod.intCast_zmod_eq_zero_iff_dvd ((eisensteinProd d m₀).coeff n) 2).mp hq_zero
      exact_mod_cast h
    have h2dvd_c : (2 : ℤ) ∣ (Polynomial.C (2 : ℤ)).coeff n := by
      by_cases hn0 : n = 0
      · subst hn0; simp
      · rw [Polynomial.coeff_C_of_ne_zero hn0]; exact dvd_zero 2
    simpa [eisensteinPoly, Polynomial.coeff_sub] using dvd_sub h2dvd_q h2dvd_c
  have hconst : (eisensteinPoly d m₀).coeff 0 ∉ I ^ 2 := by
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    have hq0 : (eisensteinProd d m₀).coeff 0 =
        ∏ j : Fin d, (-(2 * (m₀ : ℤ) * ((j.1 : ℤ) + 1))) := by
      rw [Polynomial.coeff_zero_eq_eval_zero]
      unfold eisensteinProd
      rw [Polynomial.eval_prod]
      simp [Polynomial.eval_sub, Polynomial.eval_X]
    have h4dvd_q0 : ((2 : ℤ) ^ 2) ∣ (eisensteinProd d m₀).coeff 0 := by
      rw [hq0]
      have h2d : (2 : ℤ) ^ d ∣ ∏ j : Fin d, (-(2 * (m₀ : ℤ) * ((j.1 : ℤ) + 1))) := by
        have : (2 : ℤ) ^ d = ∏ _j : Fin d, (2 : ℤ) := by simp
        rw [this]
        refine Finset.prod_dvd_prod_of_dvd _ _ fun j _ => ?_
        exact ⟨-(m₀ * ((j.1 : ℤ) + 1)), by ring⟩
      exact dvd_trans (pow_dvd_pow 2 hd) h2d
    intro hdvd
    have h4dvd2 : ((2 : ℤ) ^ 2) ∣ (2 : ℤ) := by
      have hsub : (eisensteinProd d m₀).coeff 0 - (eisensteinPoly d m₀).coeff 0 = 2 := by
        simp [eisensteinPoly, Polynomial.coeff_sub]
      have htmp : ((2 : ℤ) ^ 2) ∣ ((eisensteinProd d m₀).coeff 0 - (eisensteinPoly d m₀).coeff 0) :=
        dvd_sub h4dvd_q0 hdvd
      rwa [hsub] at htmp
    norm_num at h4dvd2
  exact Polynomial.irreducible_of_eisenstein_criterion hI_prime hlead hcoeff_mem hdeg_pos hconst hprim

private lemma eisensteinPoly_real_roots (d m₀ : ℕ) (hd : 2 ≤ d) (hm : 2 ≤ m₀) :
    ∃ r : Fin d → ℝ, StrictMono r ∧
      ∀ j : Fin d, Polynomial.aeval (r j) (eisensteinPoly d m₀) = 0 := by
  let f : ℝ → ℝ := fun x => Polynomial.aeval x (eisensteinPoly d m₀)
  have hf_eq : ∀ x : ℝ,
      f x = (∏ j : Fin d, (x - 2 * (m₀ : ℝ) * ((j.1 : ℝ) + 1))) - 2 := by
    intro x
    simp only [f, eisensteinPoly, eisensteinProd, map_sub, map_prod, Polynomial.aeval_X,
      Polynomial.aeval_C]
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    simp [Int.cast_mul, Int.cast_add]
  let pt : ℕ → ℝ := fun r => 2 * (m₀ : ℝ) * (r : ℝ) + 1
  have hsign : ∀ r : ℕ, r ≤ d →
      (1 : ℝ) ≤ (-1 : ℝ) ^ (d - r) * f (pt r) := by
    intro r hr
    rw [hf_eq]
    have hprod_sign :
        (-1 : ℝ) ^ (d - r) * (∏ j : Fin d, (pt r - 2 * (m₀ : ℝ) * ((j.1 : ℝ) + 1))) =
          ∏ j : Fin d, |pt r - 2 * (m₀ : ℝ) * ((j.1 : ℝ) + 1)| := by
      have hcard : (Finset.univ.filter (fun j : Fin d => r ≤ j.1)).card = d - r := by
        have hbi : (Finset.univ.filter (fun j : Fin d => r ≤ j.1)) =
            (Finset.Ico r d).attach.image (fun x => ⟨x.1, (Finset.mem_Ico.mp x.2).2⟩) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_attach, Subtype.exists, Finset.mem_Ico]
          constructor
          · intro h; exact ⟨j.1, ⟨h, j.2⟩, rfl⟩
          · rintro ⟨a, ⟨ha1, _⟩, hja⟩; cases hja; exact ha1
        rw [hbi, Finset.card_image_of_injective]
        · simp [Nat.card_Ico]
        · intro a b hab; exact Subtype.ext (congr_arg Fin.val hab)
      have hfactor : ∀ j : Fin d,
          (if r ≤ j.1 then (-1 : ℝ) else 1) * (pt r - 2 * (m₀ : ℝ) * ((j.1 : ℝ) + 1)) =
            |pt r - 2 * (m₀ : ℝ) * ((j.1 : ℝ) + 1)| := by
        intro j
        by_cases hj : r ≤ j.1
        · simp only [hj, ↓reduceIte]
          have hneg : pt r - 2 * (m₀ : ℝ) * ((j.1 : ℝ) + 1) ≤ 0 := by
            have h1 : (r : ℝ) ≤ (j.1 : ℝ) := by exact_mod_cast hj
            have h2 : (2 : ℝ) ≤ (m₀ : ℝ) := by exact_mod_cast hm
            dsimp [pt]; nlinarith
          rw [abs_of_nonpos hneg]; ring
        · simp only [hj, ↓reduceIte, one_mul]
          have hpos : 0 ≤ pt r - 2 * (m₀ : ℝ) * ((j.1 : ℝ) + 1) := by
            have h1 : (j.1 : ℝ) + 1 ≤ (r : ℝ) := by exact_mod_cast (by omega : j.1 + 1 ≤ r)
            have h2 : (2 : ℝ) ≤ (m₀ : ℝ) := by exact_mod_cast hm
            dsimp [pt]; nlinarith
          rw [abs_of_nonneg hpos]
      have hpow : (-1 : ℝ) ^ (d - r) = ∏ j : Fin d, (if r ≤ j.1 then (-1 : ℝ) else 1) := by
        rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one, hcard]
      rw [hpow, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun j _ => hfactor j
    have hge1 : ∀ j : Fin d, (1 : ℝ) ≤ |pt r - 2 * (m₀ : ℝ) * ((j.1 : ℝ) + 1)| := by
      intro j
      have h2 : (2 : ℝ) ≤ (m₀ : ℝ) := by exact_mod_cast hm
      by_cases hj : r ≤ j.1
      · have h1 : (r : ℝ) ≤ (j.1 : ℝ) := by exact_mod_cast hj
        have hneg : pt r - 2 * (m₀ : ℝ) * ((j.1 : ℝ) + 1) ≤ -3 := by dsimp [pt]; nlinarith
        rw [abs_of_nonpos (by linarith)]; linarith
      · have h1 : (j.1 : ℝ) + 1 ≤ (r : ℝ) := by exact_mod_cast (by omega : j.1 + 1 ≤ r)
        have hpos : 1 ≤ pt r - 2 * (m₀ : ℝ) * ((j.1 : ℝ) + 1) := by dsimp [pt]; nlinarith
        rw [abs_of_nonneg (by linarith)]; exact hpos
    have hex3 : ∃ j₀ : Fin d, (3 : ℝ) ≤ |pt r - 2 * (m₀ : ℝ) * ((j₀.1 : ℝ) + 1)| := by
      have h2 : (2 : ℝ) ≤ (m₀ : ℝ) := by exact_mod_cast hm
      by_cases hrd : r < d
      · refine ⟨⟨r, hrd⟩, ?_⟩
        have hneg : pt r - 2 * (m₀ : ℝ) * ((r : ℝ) + 1) ≤ -3 := by dsimp [pt]; nlinarith
        rw [abs_of_nonpos (by linarith)]; linarith
      · have hreq : r = d := by omega
        rw [hreq]
        refine ⟨⟨0, by omega⟩, ?_⟩
        have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
        have hpos : (3 : ℝ) ≤ pt d - 2 * (m₀ : ℝ) * (((⟨0, by omega⟩ : Fin d).1 : ℝ) + 1) := by
          dsimp [pt]; push_cast; nlinarith
        rw [abs_of_nonneg (by linarith)]; exact hpos
    rcases hex3 with ⟨j₀, hj₀⟩
    have hprod_ge3 : (3 : ℝ) ≤ ∏ j : Fin d, |pt r - 2 * (m₀ : ℝ) * ((j.1 : ℝ) + 1)| := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j₀)]
      have hrest : (1 : ℝ) ≤ ∏ j ∈ Finset.univ.erase j₀, |pt r - 2 * (m₀ : ℝ) * ((j.1 : ℝ) + 1)| := by
        calc (1 : ℝ) = ∏ _j ∈ Finset.univ.erase j₀, (1 : ℝ) := by simp
          _ ≤ ∏ j ∈ Finset.univ.erase j₀, |pt r - 2 * (m₀ : ℝ) * ((j.1 : ℝ) + 1)| :=
              Finset.prod_le_prod₀ (fun _ _ => zero_le_one) (fun j _ => hge1 j)
      nlinarith
    have hpow_le : (-1 : ℝ) ^ (d - r) * 2 ≤ 2 := by
      rcases neg_one_pow_eq_or ℝ (d - r) with h | h <;> rw [h] <;> norm_num
    calc (1 : ℝ) = 3 - 2 := by norm_num
      _ ≤ (∏ j : Fin d, |pt r - 2 * (m₀ : ℝ) * ((j.1 : ℝ) + 1)|) - (-1 : ℝ) ^ (d - r) * 2 := by
          linarith
      _ = (-1 : ℝ) ^ (d - r) *
            ((∏ j : Fin d, (pt r - 2 * (m₀ : ℝ) * ((j.1 : ℝ) + 1))) - 2) := by
          rw [mul_sub, hprod_sign]
  have hf_cont : Continuous f := by
    have : f = fun x => (Polynomial.map (Int.castRingHom ℝ) (eisensteinPoly d m₀)).eval x := by
      ext x; simp [f, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
    rw [this]
    exact Polynomial.continuous _
  have hroot_in : ∀ j : Fin d, ∃ x ∈ Set.Ioo (pt j.1) (pt (j.1 + 1)), f x = 0 := by
    intro j
    have hlt : pt j.1 < pt (j.1 + 1) := by
      have hm_pos : (0 : ℝ) < (m₀ : ℝ) := by exact_mod_cast (by omega : 0 < m₀)
      dsimp [pt]; push_cast; linarith
    have hs1 := hsign j.1 (by omega)
    have hs2 := hsign (j.1 + 1) (by omega)
    have hexp : (-1 : ℝ) ^ (d - j.1) = -((-1 : ℝ) ^ (d - (j.1 + 1))) := by
      have hsub : d - j.1 = (d - (j.1 + 1)) + 1 := by omega
      rw [hsub, pow_succ]; ring
    rcases neg_one_pow_eq_or ℝ (d - (j.1 + 1)) with hp | hp
    · have h1 : f (pt j.1) < 0 := by rw [hexp, hp] at hs1; linarith
      have h2 : 0 < f (pt (j.1 + 1)) := by rw [hp] at hs2; linarith
      exact intermediate_value_Ioo hlt.le hf_cont.continuousOn ⟨h1, h2⟩
    · have h1 : 0 < f (pt j.1) := by rw [hexp, hp] at hs1; linarith
      have h2 : f (pt (j.1 + 1)) < 0 := by rw [hp] at hs2; linarith
      exact intermediate_value_Ioo' hlt.le hf_cont.continuousOn ⟨h2, h1⟩
  choose r hr_mem hr_zero using hroot_in
  refine ⟨r, ?_, hr_zero⟩
  intro i j hij
  have h1 : r i < pt (i.1 + 1) := (hr_mem i).2
  have h2 : pt (i.1 + 1) ≤ pt j.1 := by
    have hle : ((i.1 + 1 : ℕ) : ℝ) ≤ (j.1 : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hij)
    have hm_nonneg : (0 : ℝ) ≤ (m₀ : ℝ) := Nat.cast_nonneg m₀
    dsimp [pt]; nlinarith
  have h3 : pt j.1 < r j := (hr_mem j).1
  linarith

/-! ### Part 2: Companion matrix norm floor and density of dual-floor lattices (Lemma 5.1) -/

private noncomputable def companionMatrix (d : ℕ) (P : Polynomial ℤ) : Matrix (Fin d) (Fin d) ℤ :=
  Matrix.of fun i j =>
    if j.1 + 1 = d then -P.coeff i.1
    else if i.1 = j.1 + 1 then 1
    else 0

private lemma vandermonde_mul_companion (d : ℕ) (P : Polynomial ℤ) (r : Fin d → ℝ)
    (hmonic : P.Monic) (hdeg : P.natDegree = d)
    (hroot : ∀ i : Fin d, Polynomial.aeval (r i) P = 0) :
    Matrix.vandermonde r * (companionMatrix d P).map (Int.castRingHom ℝ) =
      Matrix.diagonal r * Matrix.vandermonde r := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.vandermonde_apply, Matrix.map_apply]
  have hdiag : (∑ k : Fin d, Matrix.diagonal r i k * r k ^ j.1) = r i * r i ^ j.1 := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hki; simp [Matrix.diagonal_apply_ne _ hki.symm]
    · intro h; exact absurd (Finset.mem_univ i) h
  rw [hdiag]
  by_cases hj : j.1 + 1 = d
  · simp only [companionMatrix, Matrix.of_apply, hj, ↓reduceIte, map_neg, eq_intCast]
    have hP0 : Polynomial.aeval (r i) P = 0 := hroot i
    rw [Polynomial.aeval_eq_sum_range, hdeg, Finset.sum_range_succ,
      ← hdeg, Polynomial.coeff_natDegree, hmonic.leadingCoeff, one_smul, hdeg] at hP0
    have hsum : ∑ k : Fin d, r i ^ k.1 * (-(P.coeff k.1 : ℝ)) =
        -(∑ k ∈ Finset.range d, (P.coeff k : ℝ) * r i ^ k) := by
      rw [← Fin.sum_univ_eq_sum_range, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hsum]
    have hpow : r i ^ d = r i * r i ^ j.1 := by
      rw [← pow_succ', show j.1 + 1 = d from hj]
    have hP0' : (∑ k ∈ Finset.range d, (P.coeff k : ℝ) * r i ^ k) + r i ^ d = 0 := by
      simpa [zsmul_eq_mul] using hP0
    linarith
  · have hjlt : j.1 + 1 < d := by omega
    let j' : Fin d := ⟨j.1 + 1, hjlt⟩
    rw [Finset.sum_eq_single j']
    · simp only [companionMatrix, Matrix.of_apply, hj, ↓reduceIte, j', map_one, mul_one]
      rw [pow_succ']
    · intro k _ hk
      have hne : k.1 ≠ j.1 + 1 := fun h => hk (Fin.ext h)
      simp [companionMatrix, hj, hne]
    · intro h; exact absurd (Finset.mem_univ j') h

private lemma vandermonde_mul_companion_pow (d : ℕ) (P : Polynomial ℤ) (r : Fin d → ℝ)
    (hmonic : P.Monic) (hdeg : P.natDegree = d)
    (hroot : ∀ i : Fin d, Polynomial.aeval (r i) P = 0) (k : ℕ) :
    Matrix.vandermonde r * ((companionMatrix d P).map (Int.castRingHom ℝ)) ^ k =
      Matrix.diagonal (fun i => r i ^ k) * Matrix.vandermonde r := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    rw [pow_succ, ← Matrix.mul_assoc, ih, Matrix.mul_assoc,
      vandermonde_mul_companion d P r hmonic hdeg hroot, ← Matrix.mul_assoc,
      Matrix.diagonal_mul_diagonal]
    simp [pow_succ]

private lemma vandermonde_mul_aeval_companion (d : ℕ) (P g : Polynomial ℤ) (r : Fin d → ℝ)
    (hmonic : P.Monic) (hdeg : P.natDegree = d)
    (hroot : ∀ i : Fin d, Polynomial.aeval (r i) P = 0) :
    Matrix.vandermonde r *
        ((Polynomial.aeval (companionMatrix d P) g).map (Int.castRingHom ℝ)) =
      Matrix.diagonal (fun i => Polynomial.aeval (r i) g) * Matrix.vandermonde r := by
  induction g using Polynomial.induction_on' with
  | add p q hp hq =>
    have hma : ((Polynomial.aeval (companionMatrix d P) p +
        Polynomial.aeval (companionMatrix d P) q).map (Int.castRingHom ℝ)) =
        (Polynomial.aeval (companionMatrix d P) p).map (Int.castRingHom ℝ) +
        (Polynomial.aeval (companionMatrix d P) q).map (Int.castRingHom ℝ) := by
      ext i j; simp
    rw [map_add, hma, Matrix.mul_add, hp, hq, ← Matrix.add_mul]
    congr 1
    ext i j
    by_cases hij : i = j
    · subst hij; simp [map_add]
    · simp [hij]
  | monomial n c =>
    have hmap :
        (Polynomial.aeval (companionMatrix d P) (Polynomial.monomial n c)).map
          (Int.castRingHom ℝ) =
        (c : ℝ) • ((companionMatrix d P).map (Int.castRingHom ℝ)) ^ n := by
      have hpow : (((companionMatrix d P) ^ n).map (Int.castRingHom ℝ)) =
          ((companionMatrix d P).map (Int.castRingHom ℝ)) ^ n := by
        simpa using (RingHom.mapMatrix (m := Fin d) (Int.castRingHom ℝ)).map_pow (companionMatrix d P) n
      conv_lhs => rw [Polynomial.aeval_monomial, Matrix.algebraMap_eq_diagonal]
      rw [← hpow]
      ext i j
      simp only [Matrix.map_apply, Matrix.diagonal_mul, Matrix.smul_apply, smul_eq_mul,
        map_mul, eq_intCast]
      rfl
    rw [hmap, Matrix.mul_smul, vandermonde_mul_companion_pow d P r hmonic hdeg hroot n,
      ← Matrix.smul_mul]
    congr 1
    ext i j
    by_cases hij : i = j
    · subst hij; simp [Polynomial.aeval_monomial]
    · simp [hij]

private lemma prod_aeval_ge_one_of_irreducible (d : ℕ) (P : Polynomial ℤ) (r : Fin d → ℝ)
    (hmonic : P.Monic) (hdeg : P.natDegree = d)
    (hirr : Irreducible (Polynomial.map (Int.castRingHom ℚ) P))
    (hr_inj : Function.Injective r)
    (hroot : ∀ i : Fin d, Polynomial.aeval (r i) P = 0)
    (v : Fin d → ℤ) (hv : v ≠ 0) :
    (1 : ℝ) ≤ ∏ i : Fin d, |∑ j : Fin d, (v j : ℝ) * r i ^ j.1| := by
  let g : Polynomial ℤ := ∑ j : Fin d, Polynomial.monomial j.1 (v j)
  have hg_eval : ∀ i : Fin d,
      Polynomial.aeval (r i) g = ∑ j : Fin d, (v j : ℝ) * r i ^ j.1 := by
    intro i
    simp [g, map_sum, Polynomial.aeval_monomial]
  let A : Matrix (Fin d) (Fin d) ℤ := Polynomial.aeval (companionMatrix d P) g
  have hconj := vandermonde_mul_aeval_companion d P g r hmonic hdeg hroot
  have hdet_eq : ((A.det : ℤ) : ℝ) = ∏ i : Fin d, Polynomial.aeval (r i) g := by
    have hdet := congr_arg Matrix.det hconj
    simp only [Matrix.det_mul, Matrix.det_diagonal] at hdet
    have hvand_ne : (Matrix.vandermonde r).det ≠ 0 :=
      Matrix.det_vandermonde_ne_zero_iff.mpr hr_inj
    have hmap_det : (A.map (Int.castRingHom ℝ)).det = ((A.det : ℤ) : ℝ) := by
      simpa using (RingHom.map_det (Int.castRingHom ℝ) A).symm
    rw [hmap_det] at hdet
    exact mul_right_cancel₀ hvand_ne (by linarith)
  have hdet_ne : A.det ≠ 0 := by
    intro hzero
    have hprod0 : ∏ i : Fin d, Polynomial.aeval (r i) g = 0 := by
      rw [← hdet_eq, hzero, Int.cast_zero]
    rw [Finset.prod_eq_zero_iff] at hprod0
    rcases hprod0 with ⟨i, -, hi⟩
    let Pq : Polynomial ℚ := Polynomial.map (Int.castRingHom ℚ) P
    let gq : Polynomial ℚ := Polynomial.map (Int.castRingHom ℚ) g
    have hg_coeff : ∀ k : Fin d, g.coeff k.1 = v k := by
      intro k
      simp only [g, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
      rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hjk
        have : j.1 ≠ k.1 := fun h => hjk (Fin.ext h)
        simp [this]
      · intro h; exact absurd (Finset.mem_univ k) h
    have hgq_ne : gq ≠ 0 := by
      intro h0
      apply hv; ext k
      have hk := congr_arg (fun p => p.coeff k.1) h0
      simp only [gq, Polynomial.coeff_map, Polynomial.coeff_zero, eq_intCast, hg_coeff,
        Int.cast_eq_zero] at hk
      exact hk
    have hdeg_gq : gq.natDegree < d := by
      have hle : g.natDegree ≤ d - 1 := by
        refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
        exact (Polynomial.natDegree_monomial_le _).trans (by omega)
      have hmap_le : gq.natDegree ≤ g.natDegree := Polynomial.natDegree_map_le
      have hd_pos : 0 < d := Fin.pos i
      omega
    have hdeg_Pq : Pq.natDegree = d := by
      rw [Polynomial.natDegree_map_eq_of_injective (Int.cast_injective), hdeg]
    have hmin_root_P : Polynomial.aeval (r i) Pq = 0 := by
      have hcast : Pq = Polynomial.map (algebraMap ℤ ℚ) P := rfl
      rw [hcast, Polynomial.aeval_map_algebraMap]
      exact hroot i
    have hmin_root_g : Polynomial.aeval (r i) gq = 0 := by
      have hcast : gq = Polynomial.map (algebraMap ℤ ℚ) g := rfl
      rw [hcast, Polynomial.aeval_map_algebraMap]
      exact hi
    have hgcd_root : Polynomial.aeval (r i) (EuclideanDomain.gcd Pq gq) = 0 := by
      rw [EuclideanDomain.gcd_eq_gcd_ab, map_add, map_mul, map_mul,
        hmin_root_P, hmin_root_g, zero_mul, zero_mul, add_zero]
    have hgcd_not_unit : ¬ IsUnit (EuclideanDomain.gcd Pq gq) := by
      intro hu
      rcases Polynomial.isUnit_iff.mp hu with ⟨c, hc_unit, hc_eq⟩
      rw [← hc_eq, Polynomial.aeval_C] at hgcd_root
      have hc0 : c = 0 := by
        have h1 : (c : ℝ) = 0 := by simpa using hgcd_root
        exact Rat.cast_eq_zero.mp h1
      exact hc_unit.ne_zero hc0
    rcases EuclideanDomain.gcd_dvd_left Pq gq with ⟨q, hq⟩
    have hq_unit : IsUnit q := (hirr.isUnit_or_isUnit hq).resolve_left hgcd_not_unit
    have hPq_dvd_gcd : Pq ∣ EuclideanDomain.gcd Pq gq := by
      rcases isUnit_iff_exists_inv.mp hq_unit with ⟨qinv, hqinv⟩
      refine ⟨qinv, ?_⟩
      calc EuclideanDomain.gcd Pq gq = EuclideanDomain.gcd Pq gq * (q * qinv) := by rw [hqinv, mul_one]
        _ = Pq * qinv := by rw [← mul_assoc, ← hq]
    have hPq_dvd_gq : Pq ∣ gq :=
      dvd_trans hPq_dvd_gcd (EuclideanDomain.gcd_dvd_right Pq gq)
    have hle := Polynomial.natDegree_le_of_dvd hPq_dvd_gq hgq_ne
    omega
  have h1 : (1 : ℝ) ≤ |(A.det : ℝ)| := by
    have : (1 : ℤ) ≤ |A.det| := Int.one_le_abs hdet_ne
    exact_mod_cast this
  calc (1 : ℝ) ≤ |(A.det : ℝ)| := h1
    _ = |∏ i : Fin d, Polynomial.aeval (r i) g| := by rw [hdet_eq]
    _ = ∏ i : Fin d, |Polynomial.aeval (r i) g| := Finset.abs_prod _ _
    _ = ∏ i : Fin d, |∑ j : Fin d, (v j : ℝ) * r i ^ j.1| := by
        refine Finset.prod_congr rfl fun i _ => by rw [hg_eval i]

private lemma t05_part2 (d : ℕ) (B : Matrix (Fin d) (Fin d) ℝ) (ε : ℝ)
    (hd : 2 ≤ d) (hB : |B.det| = 1) (hε : 0 < ε) :
    ∃ (Γ : UnitLattice d) (cΓ : ℝ), 0 < cΓ ∧
      (∀ i j : Fin d, |Γ.basis i j - B i j| < ε) ∧
      (∀ n : Fin d → ℤ, n ≠ 0 → cΓ ≤ ∏ j : Fin d, |(Γ.dual.point n) j|) := by
  let P := eisensteinPoly d 2
  have hmonic := eisensteinPoly_monic d 2 hd
  have hdeg := eisensteinPoly_natDegree d 2 hd
  have hirr := eisensteinPoly_irreducible_rat d 2 hd
  rcases eisensteinPoly_real_roots d 2 hd (le_refl 2) with ⟨r, hr_mono, hroot⟩
  let E : Matrix (Fin d) (Fin d) ℝ := Matrix.vandermonde r
  have hE_det : E.det ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.mpr hr_mono.injective
  have hE_unit : IsUnit E.det := isUnit_iff_ne_zero.mpr hE_det
  have hB_det : B.det ≠ 0 := by
    intro h; rw [h, abs_zero] at hB; norm_num at hB
  have hB_unit : IsUnit B.det := isUnit_iff_ne_zero.mpr hB_det
  let target : Matrix (Fin d) (Fin d) ℝ := E⁻¹ * (B⁻¹)ᵀ
  let F : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ := fun X =>
    let M := E * X
    let s := |M.det| ^ (-(1 : ℝ) / (d : ℝ))
    ((s • M)⁻¹)ᵀ
  have hE_target : E * target = (B⁻¹)ᵀ := by
    simp [target, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv E hE_unit]
  have htarget_det : |(E * target).det| = 1 := by
    rw [hE_target, Matrix.det_transpose, Matrix.det_nonsing_inv, Ring.inverse_eq_inv',
      abs_inv, hB, inv_one]
  have hF_target : F target = B := by
    simp only [F, hE_target, Matrix.det_transpose, Matrix.det_nonsing_inv,
      Ring.inverse_eq_inv', abs_inv, hB, inv_one, Real.one_rpow, one_smul]
    rw [← Matrix.transpose_nonsing_inv, Matrix.transpose_transpose,
      Matrix.nonsing_inv_nonsing_inv B hB_unit]
  have hF_cont : ContinuousAt F target := by
    have hM_cont : ContinuousAt (fun X : Matrix (Fin d) (Fin d) ℝ => E * X) target :=
      (continuous_const.mul continuous_id).continuousAt
    have hdet_cont : ContinuousAt (fun X : Matrix (Fin d) (Fin d) ℝ => (E * X).det) target :=
      (continuous_id.matrix_det.comp (continuous_const.mul continuous_id)).continuousAt
    have habs_ne : |(E * target).det| ≠ 0 := by rw [htarget_det]; norm_num
    have hs_cont : ContinuousAt
        (fun X : Matrix (Fin d) (Fin d) ℝ => |(E * X).det| ^ (-(1 : ℝ) / (d : ℝ))) target := by
      have h1 : ContinuousAt (fun X => |(E * X).det|) target :=
        continuous_abs.continuousAt.comp hdet_cont
      exact h1.rpow_const (Or.inl habs_ne)
    have hsmul_cont : ContinuousAt
        (fun X : Matrix (Fin d) (Fin d) ℝ =>
          (|(E * X).det| ^ (-(1 : ℝ) / (d : ℝ))) • (E * X)) target :=
      hs_cont.smul hM_cont
    have hsmul_unit : IsUnit ((|(E * target).det| ^ (-(1 : ℝ) / (d : ℝ))) • (E * target)).det := by
      rw [htarget_det, Real.one_rpow, one_smul]
      rw [isUnit_iff_ne_zero]
      intro h; rw [h, abs_zero] at htarget_det; norm_num at htarget_det
    have hinv_cont : ContinuousAt
        (fun X : Matrix (Fin d) (Fin d) ℝ =>
          ((|(E * X).det| ^ (-(1 : ℝ) / (d : ℝ))) • (E * X))⁻¹) target := by
      have hdet_ne : ((|(E * target).det| ^ (-(1 : ℝ) / (d : ℝ))) • (E * target)).det ≠ 0 :=
        isUnit_iff_ne_zero.mp hsmul_unit
      have hinv_ring : ContinuousAt Ring.inverse
          ((|(E * target).det| ^ (-(1 : ℝ) / (d : ℝ))) • (E * target)).det := by
        simpa [Ring.inverse_eq_inv'] using continuousAt_inv₀ hdet_ne
      have hinv_at : ContinuousAt (Inv.inv : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ)
          ((|(E * target).det| ^ (-(1 : ℝ) / (d : ℝ))) • (E * target)) :=
        continuousAt_matrix_inv _ hinv_ring
      exact ContinuousAt.comp (g := Inv.inv) hinv_at hsmul_cont
    have htr_cont : Continuous (Matrix.transpose : Matrix (Fin d) (Fin d) ℝ → _) := by
      refine continuous_pi fun i => continuous_pi fun j => ?_
      exact (continuous_apply i).comp (continuous_apply j)
    exact htr_cont.continuousAt.comp hinv_cont
  have hopen1 : ∀ᶠ X in nhds target, ∀ i j : Fin d, |F X i j - B i j| < ε := by
    have hnbhd : { Y : Matrix (Fin d) (Fin d) ℝ | ∀ i j : Fin d, |Y i j - B i j| < ε } ∈ nhds B := by
      have : { Y : Matrix (Fin d) (Fin d) ℝ | ∀ i j : Fin d, |Y i j - B i j| < ε } =
          ⋂ i : Fin d, ⋂ j : Fin d, { Y | |Y i j - B i j| < ε } := by
        ext Y; simp
      rw [this]
      refine Filter.iInter_mem.mpr fun i => Filter.iInter_mem.mpr fun j => ?_
      have hentry : Continuous (fun Y : Matrix (Fin d) (Fin d) ℝ => Y i j) :=
        (continuous_apply j).comp (continuous_apply i)
      have hcont : Continuous (fun Y : Matrix (Fin d) (Fin d) ℝ => |Y i j - B i j|) :=
        (hentry.sub continuous_const).abs
      exact (isOpen_lt hcont continuous_const).mem_nhds (by simp [hε])
    have hnbhd' : { Y : Matrix (Fin d) (Fin d) ℝ | ∀ i j : Fin d, |Y i j - B i j| < ε } ∈ nhds (F target) := by
      rwa [hF_target]
    exact hF_cont.preimage_mem_nhds hnbhd'
  have hopen2 : ∀ᶠ X in nhds target, (E * X).det ≠ 0 := by
    have hcont : Continuous (fun X : Matrix (Fin d) (Fin d) ℝ => (E * X).det) :=
      continuous_id.matrix_det.comp (continuous_const.mul continuous_id)
    have hne : (E * target).det ≠ 0 := by
      intro h; rw [h, abs_zero] at htarget_det; norm_num at htarget_det
    exact (isOpen_ne.preimage hcont).mem_nhds hne
  have hopen : ∀ᶠ X in nhds target,
      (∀ i j : Fin d, |F X i j - B i j| < ε) ∧ (E * X).det ≠ 0 :=
    hopen1.and hopen2
  -- Extract entrywise open neighborhoods via `nhds_pi`
  let target' : Fin d → Fin d → ℝ := target
  have hmem_pi : { X : Fin d → Fin d → ℝ |
      (∀ i j : Fin d, |F (Matrix.of X) i j - B i j| < ε) ∧ (E * Matrix.of X).det ≠ 0 } ∈
      Filter.pi (fun i : Fin d => nhds (target' i)) := by
    have h1 : { X : Fin d → Fin d → ℝ |
        (∀ i j : Fin d, |F (Matrix.of X) i j - B i j| < ε) ∧ (E * Matrix.of X).det ≠ 0 } ∈
        nhds target' := hopen
    rwa [nhds_pi] at h1
  rcases Filter.mem_pi.mp hmem_pi with ⟨I, -, t, ht, hsub⟩
  have ht_entry : ∀ i : Fin d, ∃ s : Fin d → Set ℝ,
      (∀ j : Fin d, s j ∈ nhds (target' i j)) ∧ Set.univ.pi s ⊆ t i := by
    intro i
    have hti : t i ∈ nhds (target' i) := ht i
    rw [nhds_pi] at hti
    rcases Filter.mem_pi.mp hti with ⟨J, -, s, hs, hs_sub⟩
    exact ⟨fun j => if j ∈ J then s j else Set.univ,
      fun j => by by_cases hj : j ∈ J <;> simp [hj, hs, Filter.univ_mem],
      fun v hv => hs_sub (fun j hj => by simpa [hj] using hv j (Set.mem_univ j))⟩
  choose s hs_mem hs_sub using ht_entry
  have hQ_exists : ∀ i j : Fin d, ∃ q : ℚ, (q : ℝ) ∈ s i j := by
    intro i j
    rcases Metric.mem_nhds_iff.mp (hs_mem i j) with ⟨δ, hδ_pos, hball⟩
    rcases exists_rat_btwn (sub_lt_self (target i j) hδ_pos) with ⟨q, hq1, hq2⟩
    refine ⟨q, hball ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith
  choose Q hQ using hQ_exists
  let QR : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i j => (Q i j : ℝ)
  have hQR_mem : QR ∈ { X : Matrix (Fin d) (Fin d) ℝ |
      (∀ i j : Fin d, |F X i j - B i j| < ε) ∧ (E * X).det ≠ 0 } := by
    refine hsub fun i _ => hs_sub i fun j _ => hQ i j
  have ⟨hclose, hEQ_det⟩ := hQR_mem
  let lam : ℝ := |(E * QR).det| ^ (-(1 : ℝ) / (d : ℝ))
  have hlam_pos : 0 < lam := Real.rpow_pos_of_pos (abs_pos.mpr hEQ_det) _
  let Astar : Matrix (Fin d) (Fin d) ℝ := lam • (E * QR)
  have hAstar_det : |Astar.det| = 1 := by
    rw [Matrix.det_smul, Fintype.card_fin, abs_mul, abs_pow, abs_of_pos hlam_pos]
    dsimp [lam]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]
    have hd_ne : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
    have hexp : -(1 : ℝ) / (d : ℝ) * (d : ℝ) = -1 := by field_simp [hd_ne]
    rw [hexp, Real.rpow_neg_one, inv_mul_cancel₀ (abs_ne_zero.mpr hEQ_det)]
  have hAstar_unit : IsUnit Astar.det := by
    rw [isUnit_iff_ne_zero]
    intro h; rw [h, abs_zero] at hAstar_det; norm_num at hAstar_det
  let Γ : UnitLattice d := {
    basis := (Astar⁻¹)ᵀ
    det_abs_one := by
      rw [Matrix.det_transpose, Matrix.det_nonsing_inv, Ring.inverse_eq_inv',
        abs_inv, hAstar_det, inv_one]
  }
  have hΓ_dual : Γ.dual.basis = Astar := by
    simp only [UnitLattice.dual, Γ]
    rw [← Matrix.transpose_nonsing_inv, Matrix.transpose_transpose,
      Matrix.nonsing_inv_nonsing_inv Astar hAstar_unit]
  let D : ℕ := ∏ i : Fin d, ∏ j : Fin d, (Q i j).den
  have hD_pos : 0 < D := Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => (Q i j).pos
  have hD_dvd : ∀ i j : Fin d, (Q i j).den ∣ D := fun i j =>
    dvd_trans (Finset.dvd_prod_of_mem (fun l : Fin d => (Q i l).den) (Finset.mem_univ j))
      (Finset.dvd_prod_of_mem (fun k : Fin d => ∏ l : Fin d, (Q k l).den) (Finset.mem_univ i))
  let M_int : Matrix (Fin d) (Fin d) ℤ := Matrix.of fun i j =>
    (Q i j).num * ((D / (Q i j).den : ℕ) : ℤ)
  have hM_cast : ∀ i j : Fin d, (M_int i j : ℝ) = (D : ℝ) * (Q i j : ℝ) := by
    intro i j
    simp only [M_int, Matrix.of_apply, Int.cast_mul, Int.cast_natCast]
    have hdiv : ((D / (Q i j).den : ℕ) : ℝ) * ((Q i j).den : ℝ) = (D : ℝ) := by
      exact_mod_cast Nat.div_mul_cancel (hD_dvd i j)
    have hq_eq : (Q i j : ℝ) = ((Q i j).num : ℝ) / ((Q i j).den : ℝ) := by
      rw [Rat.cast_def]
    have hden_ne : ((Q i j).den : ℝ) ≠ 0 := by exact_mod_cast (Q i j).pos.ne'
    rw [hq_eq]
    field_simp [hden_ne]
    rw [mul_assoc, hdiv]
  have hM_det_map : (M_int.map (Int.castRingHom ℝ)).det = (M_int.det : ℝ) := by
    simpa using (RingHom.map_det (Int.castRingHom ℝ) M_int).symm
  have hM_det_ne : M_int.det ≠ 0 := by
    intro h0
    have hMR : (M_int.map (Int.castRingHom ℝ)) = (D : ℝ) • QR := by
      ext i j; simp [QR, hM_cast]
    have hdet0 : ((D : ℝ) • QR).det = 0 := by
      rw [← hMR, hM_det_map, h0, Int.cast_zero]
    rw [Matrix.det_smul, Fintype.card_fin] at hdet0
    have hD_ne : (D : ℝ) ^ d ≠ 0 := pow_ne_zero d (by exact_mod_cast hD_pos.ne')
    have hQR_det0 : QR.det = 0 := (mul_eq_zero.mp hdet0).resolve_left hD_ne
    apply hEQ_det
    rw [Matrix.det_mul, hQR_det0, mul_zero]
  let cΓ : ℝ := lam ^ d * ((D : ℝ) ^ d)⁻¹
  have hcΓ_pos : 0 < cΓ := mul_pos (pow_pos hlam_pos d)
    (inv_pos.mpr (pow_pos (by exact_mod_cast hD_pos) d))
  refine ⟨Γ, cΓ, hcΓ_pos, hclose, ?_⟩
  intro n hn
  let v : Fin d → ℤ := M_int.mulVec n
  have hv_ne : v ≠ 0 := by
    intro h0
    apply hn
    have hrat : (M_int.map (Int.castRingHom ℝ)).mulVec (fun j => (n j : ℝ)) = 0 := by
      ext i
      have hi := congr_fun h0 i
      simp only [v, Matrix.mulVec, dotProduct, Pi.zero_apply] at hi ⊢
      simpa using (congr_arg (Int.cast : ℤ → ℝ) hi)
    have hunit : IsUnit (M_int.map (Int.castRingHom ℝ)).det := by
      rw [isUnit_iff_ne_zero, hM_det_map]
      exact Int.cast_ne_zero.mpr hM_det_ne
    have hinv := congr_arg ((M_int.map (Int.castRingHom ℝ))⁻¹).mulVec hrat
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec,
      Matrix.mulVec_zero] at hinv
    ext j
    have := congr_fun hinv j
    simpa using this
  have hcoord : ∀ i : Fin d,
      (Γ.dual.point n) i = (lam / (D : ℝ)) * (∑ j : Fin d, (v j : ℝ) * r i ^ j.1) := by
    intro i
    have hpt_eq : (Γ.dual.point n) i = lam * ∑ j : Fin d, (E * QR) i j * (n j : ℝ) := by
      change (Γ.dual.basis.mulVec (fun j => (n j : ℝ))) i = _
      rw [hΓ_dual]
      simp only [Astar, Matrix.mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul, mul_assoc,
        Finset.mul_sum]
    rw [hpt_eq]
    have hD_ne : (D : ℝ) ≠ 0 := by exact_mod_cast hD_pos.ne'
    have hinner : ∑ j : Fin d, (E * QR) i j * (n j : ℝ) =
        (D : ℝ)⁻¹ * ∑ j : Fin d, (v j : ℝ) * r i ^ j.1 := by
      have h1 : ∀ k : Fin d, (v k : ℝ) = (D : ℝ) * ∑ j : Fin d, QR k j * (n j : ℝ) := by
        intro k
        simp only [v, Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul, hM_cast, QR,
          Matrix.of_apply]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      simp_rw [h1, Matrix.mul_apply, E, Matrix.vandermonde_apply]
      calc ∑ j : Fin d, (∑ k : Fin d, r i ^ k.1 * QR k j) * (n j : ℝ)
          = ∑ k : Fin d, r i ^ k.1 * ∑ j : Fin d, QR k j * (n j : ℝ) := by
              simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
              rw [Finset.sum_comm]
        _ = (D : ℝ)⁻¹ * ∑ k : Fin d, ((D : ℝ) * ∑ j : Fin d, QR k j * (n j : ℝ)) * r i ^ k.1 := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ => by
                field_simp [hD_ne]
    rw [hinner]
    ring
  have hfloor := prod_aeval_ge_one_of_irreducible d P r hmonic hdeg hirr hr_mono.injective
    hroot v hv_ne
  calc cΓ = (lam / (D : ℝ)) ^ d * 1 := by
        simp only [cΓ, div_eq_mul_inv, mul_pow, inv_pow, mul_one]
    _ ≤ (lam / (D : ℝ)) ^ d * ∏ i : Fin d, |∑ j : Fin d, (v j : ℝ) * r i ^ j.1| := by
        gcongr
    _ = ∏ i : Fin d, |(lam / (D : ℝ)) * ∑ j : Fin d, (v j : ℝ) * r i ^ j.1| := by
        have hpos : 0 ≤ lam / (D : ℝ) := div_nonneg hlam_pos.le (Nat.cast_nonneg D)
        have hconst : (lam / (D : ℝ)) ^ d = ∏ _i : Fin d, (lam / (D : ℝ)) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        rw [hconst, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ => by rw [abs_mul, abs_of_nonneg hpos]
    _ = ∏ i : Fin d, |(Γ.dual.point n) i| := by
        refine Finset.prod_congr rfl fun i _ => by rw [hcoord i]

/-! ### Part 3: Mollifier, `d`-dimensional Poisson summation, and polylog box discrepancy (Lemma 5.2) -/

private lemma summable_of_finite_support {ι α : Type*} [AddCommMonoid α] [TopologicalSpace α]
    {f : ι → α} (hf : (Function.support f).Finite) : Summable f :=
  summable_of_ne_finset_zero (s := hf.toFinset) fun x hx => by
    by_contra h; exact hx (hf.mem_toFinset.mpr h)

private noncomputable def fourier1D (f : ℝ → ℂ) (ξ : ℝ) : ℂ :=
  ∫ x : ℝ, Complex.exp (-2 * Real.pi * Complex.I * (x * ξ)) * f x

private lemma fourier1D_eq_mathlib (f : ℝ → ℂ) (ξ : ℝ) :
    fourier1D f ξ = 𝓕 f ξ := by
  rw [Real.fourier_real_eq_integral_exp_smul, fourier1D]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [smul_eq_mul]
  congr 2; push_cast; ring

private noncomputable def tentFn (u : ℝ) : ℝ := max 0 (2 - 4 * |u|)

private lemma tentFn_nonneg (u : ℝ) : 0 ≤ tentFn u := le_max_left _ _

private lemma tentFn_le_two (u : ℝ) : tentFn u ≤ 2 := by
  unfold tentFn; exact max_le (by norm_num) (by linarith [abs_nonneg u])

private lemma tentFn_continuous : Continuous tentFn :=
  continuous_const.max (continuous_const.sub (continuous_const.mul continuous_abs))

private lemma tentFn_eq_zero_of_abs_ge (u : ℝ) (hu : (1 / 2 : ℝ) ≤ |u|) : tentFn u = 0 := by
  unfold tentFn; exact max_eq_left (by linarith)

private lemma tentFn_hasCompactSupport : HasCompactSupport tentFn := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a := -(1 / 2 : ℝ)) (b := 1 / 2)) ?_
  intro u hu
  by_contra h
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at h
  have habs : (1 / 2 : ℝ) ≤ |u| := by
    rcases h with h | h
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith
  exact hu (tentFn_eq_zero_of_abs_ge u habs)

private lemma tentFn_eq_conv_box (u : ℝ) :
    tentFn u = ∫ v : ℝ,
      (Set.Icc (-(1 / 4 : ℝ)) (1 / 4)).indicator (fun _ => (2 : ℝ)) (u - v) *
      (Set.Icc (-(1 / 4 : ℝ)) (1 / 4)).indicator (fun _ => (2 : ℝ)) v := by
  let s1 := Set.Icc (-(1 / 4 : ℝ)) (1 / 4)
  let s2 := Set.Icc (u - 1 / 4) (u + 1 / 4)
  have hpt : ∀ v : ℝ,
      s1.indicator (fun _ => (2 : ℝ)) (u - v) * s1.indicator (fun _ => (2 : ℝ)) v =
        (s1 ∩ s2).indicator (fun _ => (4 : ℝ)) v := by
    intro v
    by_cases hv1 : v ∈ s1 <;> by_cases hv2 : u - v ∈ s1
    · have hmem : v ∈ s1 ∩ s2 := by
        refine ⟨hv1, ?_⟩
        simp only [s1, s2, Set.mem_Icc] at hv2 ⊢
        constructor <;> linarith
      simp [hv1, hv2, hmem]; norm_num
    · have hmem : v ∉ s1 ∩ s2 := by
        rintro ⟨_, h2⟩
        apply hv2
        simp only [s1, s2, Set.mem_Icc] at h2 ⊢
        constructor <;> linarith
      simp [hv1, hv2, hmem]
    · have hmem : v ∉ s1 ∩ s2 := fun h => hv1 h.1
      simp [hv1, hv2, hmem]
    · have hmem : v ∉ s1 ∩ s2 := fun h => hv1 h.1
      simp [hv1, hv2, hmem]
  have hpt_eq : (fun v : ℝ =>
      (Set.Icc (-(1 / 4 : ℝ)) (1 / 4)).indicator (fun _ => (2 : ℝ)) (u - v) *
      (Set.Icc (-(1 / 4 : ℝ)) (1 / 4)).indicator (fun _ => (2 : ℝ)) v) =
      fun v => (s1 ∩ s2).indicator (fun _ => (4 : ℝ)) v := funext hpt
  rw [hpt_eq]
  have hinter : s1 ∩ s2 = Set.Icc (max (-(1 / 4 : ℝ)) (u - 1 / 4)) (min (1 / 4) (u + 1 / 4)) := by
    ext v; simp [s1, s2, Set.mem_Icc]; tauto
  rw [hinter, integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
    Real.volume_real_Icc]
  have hdiff : min (1 / 4 : ℝ) (u + 1 / 4) - max (-(1 / 4 : ℝ)) (u - 1 / 4) =
      (1 / 2 : ℝ) - |u| := by
    rcases le_total 0 u with hu | hu
    · rw [abs_of_nonneg hu, min_eq_left (by linarith), max_eq_right (by linarith)]; ring
    · rw [abs_of_nonpos hu, min_eq_right (by linarith), max_eq_left (by linarith)]; ring
  rw [hdiff]
  unfold tentFn
  rcases le_total (1 / 2 : ℝ) |u| with h | h
  · rw [max_eq_left (by linarith : (2 : ℝ) - 4 * |u| ≤ 0),
      max_eq_right (by linarith : (1 / 2 : ℝ) - |u| ≤ 0), zero_mul]
  · rw [max_eq_right (by linarith : (0 : ℝ) ≤ 2 - 4 * |u|),
      max_eq_left (by linarith : (0 : ℝ) ≤ 1 / 2 - |u|)]; ring

private lemma tentFn_integral : ∫ u : ℝ, tentFn u = 1 := by
  have hsupp : ∫ u : ℝ, tentFn u = ∫ u in Set.Icc (-(1 / 2 : ℝ)) (1 / 2), tentFn u := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero]
    intro u hu
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hu
    apply tentFn_eq_zero_of_abs_ge
    rcases hu with h | h
    · rw [abs_of_neg (lt_trans h (by norm_num))]; linarith
    · rw [abs_of_pos (lt_trans (by norm_num) h)]; linarith
  rw [hsupp, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : -(1 / 2 : ℝ) ≤ 1 / 2)]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (tentFn_continuous.intervalIntegrable _ _) (tentFn_continuous.intervalIntegrable _ _)]
  have hleft : ∫ u in -(1 / 2 : ℝ)..0, tentFn u = 1 / 2 := by
    have heq : Set.EqOn tentFn (fun u => 2 + 4 * u) (Set.uIcc (-(1 / 2 : ℝ)) 0) := by
      intro u hu
      rw [Set.uIcc_of_le (by norm_num)] at hu
      simp only [tentFn, abs_of_nonpos hu.2]
      have h1 : 0 ≤ 2 + 4 * u := by linarith [hu.1]
      have h2 : 2 - 4 * -u = 2 + 4 * u := by ring
      rw [h2, max_eq_right h1]
    rw [intervalIntegral.integral_congr heq]
    have hderiv : ∀ x ∈ Set.uIcc (-(1 / 2 : ℝ)) 0,
        HasDerivAt (fun t : ℝ => 2 * t + 2 * t ^ 2) (2 + 4 * x) x := fun x _ => by
      have h1 : HasDerivAt (fun t : ℝ => 2 * t) 2 x := by simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
      have h2 : HasDerivAt (fun t : ℝ => 2 * t ^ 2) (4 * x) x := by
        convert (hasDerivAt_pow 2 x).const_mul (2 : ℝ) using 1; ring
      exact h1.add h2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((continuous_const.add (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
    norm_num
  have hright : ∫ u in (0 : ℝ)..(1 / 2 : ℝ), tentFn u = 1 / 2 := by
    have heq : Set.EqOn tentFn (fun u => 2 - 4 * u) (Set.uIcc 0 (1 / 2 : ℝ)) := by
      intro u hu
      rw [Set.uIcc_of_le (by norm_num)] at hu
      simp only [tentFn, abs_of_nonneg hu.1]
      exact max_eq_right (by linarith [hu.2])
    rw [intervalIntegral.integral_congr heq]
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) (1 / 2 : ℝ),
        HasDerivAt (fun t : ℝ => 2 * t - 2 * t ^ 2) (2 - 4 * x) x := fun x _ => by
      have h1 : HasDerivAt (fun t : ℝ => 2 * t) 2 x := by simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
      have h2 : HasDerivAt (fun t : ℝ => 2 * t ^ 2) (4 * x) x := by
        convert (hasDerivAt_pow 2 x).const_mul (2 : ℝ) using 1; ring
      exact h1.sub h2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((continuous_const.sub (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
    norm_num
  linarith

private noncomputable def mollifier (u : ℝ) : ℝ :=
  ∫ v : ℝ, tentFn (u - v) * tentFn v

private lemma mollifier_nonneg (u : ℝ) : 0 ≤ mollifier u :=
  integral_nonneg fun _ => mul_nonneg (tentFn_nonneg _) (tentFn_nonneg _)

private lemma mollifier_le_two (u : ℝ) : mollifier u ≤ 2 := by
  calc mollifier u = ∫ v : ℝ, tentFn (u - v) * tentFn v := rfl
    _ ≤ ∫ v : ℝ, 2 * tentFn v := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun v =>
          mul_nonneg (tentFn_nonneg _) (tentFn_nonneg _))
          ((tentFn_continuous.integrable_of_hasCompactSupport tentFn_hasCompactSupport).const_mul 2)
          (Filter.Eventually.of_forall fun v =>
            mul_le_mul_of_nonneg_right (tentFn_le_two _) (tentFn_nonneg v))
    _ = 2 := by rw [integral_const_mul, tentFn_integral, mul_one]

private lemma mollifier_eq_zero_of_abs_ge (u : ℝ) (hu : (1 : ℝ) ≤ |u|) : mollifier u = 0 := by
  unfold mollifier
  apply integral_eq_zero_of_ae
  filter_upwards with v
  show tentFn (u - v) * tentFn v = 0
  by_cases hv : (1 / 2 : ℝ) ≤ |v|
  · rw [tentFn_eq_zero_of_abs_ge v hv, mul_zero]
  · push Not at hv
    have huv : (1 / 2 : ℝ) ≤ |u - v| := by
      have htri := abs_sub_abs_le_abs_sub u v
      linarith
    rw [tentFn_eq_zero_of_abs_ge (u - v) huv, zero_mul]

private lemma mollifier_continuous : Continuous mollifier := by
  refine continuous_of_dominated (bound := fun v => 2 * tentFn v) ?_ ?_ ?_ ?_
  · intro u
    exact ((tentFn_continuous.comp (continuous_const.sub continuous_id)).mul
      tentFn_continuous).aestronglyMeasurable
  · intro u
    filter_upwards with v
    rw [Real.norm_of_nonneg (mul_nonneg (tentFn_nonneg _) (tentFn_nonneg _))]
    exact mul_le_mul_of_nonneg_right (tentFn_le_two _) (tentFn_nonneg v)
  · exact (tentFn_continuous.integrable_of_hasCompactSupport tentFn_hasCompactSupport).const_mul 2
  · filter_upwards with v
    exact (tentFn_continuous.comp (continuous_id.sub continuous_const)).mul continuous_const

private lemma mollifier_hasCompactSupport : HasCompactSupport mollifier := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -(1 : ℝ)) (b := 1)) ?_
  intro u hu
  by_contra h
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at h
  have habs : (1 : ℝ) ≤ |u| := by
    rcases h with h | h
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith
  exact hu (mollifier_eq_zero_of_abs_ge u habs)

private lemma mollifier_integral : ∫ u : ℝ, mollifier u = 1 := by
  have hint_prod : Integrable (fun p : ℝ × ℝ => tentFn (p.1 - p.2) * tentFn p.2) := by
    have hcont : Continuous (fun p : ℝ × ℝ => tentFn (p.1 - p.2) * tentFn p.2) :=
      (tentFn_continuous.comp (continuous_fst.sub continuous_snd)).mul
        (tentFn_continuous.comp continuous_snd)
    refine hcont.integrable_of_hasCompactSupport ?_
    refine HasCompactSupport.of_support_subset_isCompact
      ((isCompact_Icc (a := -(1 : ℝ)) (b := 1)).prod
        (isCompact_Icc (a := -(1 / 2 : ℝ)) (b := 1 / 2))) ?_
    rintro ⟨u, v⟩ huv
    simp only [Function.mem_support, ne_eq, mul_eq_zero, not_or] at huv
    have hv : |v| < 1 / 2 := by
      by_contra h; push Not at h; exact huv.2 (tentFn_eq_zero_of_abs_ge v h)
    have huv' : |u - v| < 1 / 2 := by
      by_contra h; push Not at h; exact huv.1 (tentFn_eq_zero_of_abs_ge (u - v) h)
    have hu : |u| ≤ 1 := by
      have := abs_add_le (u - v) v; simp only [sub_add_cancel] at this; linarith
    refine ⟨?_, ?_⟩
    · rw [Set.mem_Icc]; exact ⟨by linarith [(abs_le.mp hu).1], by linarith [(abs_le.mp hu).2]⟩
    · rw [Set.mem_Icc]; exact ⟨by linarith [(abs_lt.mp hv).1], by linarith [(abs_lt.mp hv).2]⟩
  unfold mollifier
  rw [integral_integral_swap hint_prod]
  simp_rw [integral_mul_const, integral_sub_right_eq_self, tentFn_integral, one_mul, tentFn_integral]

private lemma norm_exp_neg_two_pi_I (t : ℝ) :
    ‖Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ))‖ = 1 := by
  have : -2 * Real.pi * Complex.I * (t : ℂ) = ↑(-2 * Real.pi * t) * Complex.I := by
    push_cast; ring
  rw [this, Complex.norm_exp_ofReal_mul_I]

private lemma fourier_indicator_Icc_bound (a b ξ : ℝ) (hab : a ≤ b) :
    ‖fourier1D (fun x => ((Set.Icc a b).indicator (fun _ => (1 : ℝ)) x : ℂ)) ξ‖ ≤
      b - a ∧
    (ξ ≠ 0 →
      ‖fourier1D (fun x => ((Set.Icc a b).indicator (fun _ => (1 : ℝ)) x : ℂ)) ξ‖ ≤
        (Real.pi * |ξ|)⁻¹) := by
  unfold fourier1D
  have heq : (∫ x : ℝ, Complex.exp (-2 * Real.pi * Complex.I * (x * ξ)) *
      ((Set.Icc a b).indicator (fun _ => (1 : ℝ)) x : ℂ)) =
      ∫ x in a..b, Complex.exp ((-2 * Real.pi * Complex.I * ξ) * (x : ℂ)) := by
    have hpt : ∀ x : ℝ, Complex.exp (-2 * Real.pi * Complex.I * (x * ξ)) *
        ((Set.Icc a b).indicator (fun _ => (1 : ℝ)) x : ℂ) =
        (Set.Icc a b).indicator (fun x => Complex.exp ((-2 * Real.pi * Complex.I * ξ) * (x : ℂ))) x := by
      intro x
      by_cases hx : x ∈ Set.Icc a b
      · simp only [hx, Set.indicator_of_mem, Complex.ofReal_one, mul_one]; congr 1; ring
      · simp [hx]
    simp_rw [hpt, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
      intervalIntegral.integral_of_le hab]
  rw [heq]
  constructor
  · have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (C := 1)
      (f := fun x : ℝ => Complex.exp ((-2 * Real.pi * Complex.I * ξ) * (x : ℂ))) (a := a) (b := b)
      (fun x _ => by
        have : (-2 * Real.pi * Complex.I * ξ) * (x : ℂ) = ↑(-2 * Real.pi * ξ * x) * Complex.I := by
          push_cast; ring
        rw [this, Complex.norm_exp_ofReal_mul_I])
    simpa [abs_of_nonneg (sub_nonneg.mpr hab)] using h1
  · intro hξ
    let c : ℂ := -2 * Real.pi * Complex.I * ξ
    have hc : c ≠ 0 := by simp [c, Real.pi_ne_zero, Complex.I_ne_zero, hξ]
    have hderiv : ∀ x ∈ Set.uIcc a b,
        HasDerivAt (fun t : ℝ => Complex.exp (c * (t : ℂ)) / c)
          (Complex.exp (c * (x : ℂ))) x := by
      intro x _
      have h1 : HasDerivAt (fun t : ℝ => c * (t : ℂ)) c x := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul c
      have h2 := h1.cexp.div_const c
      simpa [mul_div_cancel_right₀ _ hc] using h2
    have hint : IntervalIntegrable (fun x : ℝ => Complex.exp (c * (x : ℂ))) volume a b :=
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hnorm_num : ‖Complex.exp (c * (b : ℂ)) - Complex.exp (c * (a : ℂ))‖ ≤ 2 := by
      have hnb : ‖Complex.exp (c * (b : ℂ))‖ = 1 := by
        have : c * (b : ℂ) = ↑(-2 * Real.pi * ξ * b) * Complex.I := by simp [c]; ring
        rw [this, Complex.norm_exp_ofReal_mul_I]
      have hna : ‖Complex.exp (c * (a : ℂ))‖ = 1 := by
        have : c * (a : ℂ) = ↑(-2 * Real.pi * ξ * a) * Complex.I := by simp [c]; ring
        rw [this, Complex.norm_exp_ofReal_mul_I]
      calc ‖Complex.exp (c * (b : ℂ)) - Complex.exp (c * (a : ℂ))‖
          ≤ ‖Complex.exp (c * (b : ℂ))‖ + ‖Complex.exp (c * (a : ℂ))‖ := norm_sub_le _ _
        _ = 2 := by rw [hnb, hna]; norm_num
    have hnorm_c : ‖c‖ = 2 * Real.pi * |ξ| := by
      simp [c, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    rw [← sub_div, norm_div, hnorm_c]
    have hden_pos : 0 < 2 * Real.pi * |ξ| := by positivity
    calc ‖Complex.exp (c * (b : ℂ)) - Complex.exp (c * (a : ℂ))‖ / (2 * Real.pi * |ξ|)
        ≤ 2 / (2 * Real.pi * |ξ|) := div_le_div_of_nonneg_right hnorm_num hden_pos.le
      _ = (Real.pi * |ξ|)⁻¹ := by field_simp [Real.pi_ne_zero, abs_ne_zero.mpr hξ]

private lemma fourier1D_conv_eq_mul (f g : ℝ → ℝ) (M : ℝ)
    (hf : Integrable f) (hg : Integrable g) (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf_bdd : ∀ x, |f x| ≤ M) (ξ : ℝ) :
    fourier1D (fun x => ((∫ y : ℝ, f (x - y) * g y : ℝ) : ℂ)) ξ =
      fourier1D (fun x => (f x : ℂ)) ξ * fourier1D (fun y => (g y : ℂ)) ξ := by
  have hprod_meas : Measurable (fun p : ℝ × ℝ =>
      Complex.exp (-2 * Real.pi * Complex.I * (p.1 * ξ)) * ((f (p.1 - p.2) * g p.2 : ℝ) : ℂ)) := by
    refine (Complex.continuous_exp.measurable.comp ?_).mul ?_
    · exact measurable_const.mul ((Complex.continuous_ofReal.measurable.comp measurable_fst).mul measurable_const)
    · exact Complex.continuous_ofReal.measurable.comp
        ((hf_meas.comp (measurable_fst.sub measurable_snd)).mul (hg_meas.comp measurable_snd))
  have hint_prod : Integrable (fun p : ℝ × ℝ =>
      Complex.exp (-2 * Real.pi * Complex.I * (p.1 * ξ)) * ((f (p.1 - p.2) * g p.2 : ℝ) : ℂ)) := by
    rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl]
    rw [integrable_prod_iff' hprod_meas.aestronglyMeasurable]
    constructor
    · refine Filter.Eventually.of_forall fun y => ?_
      have heq : (fun x : ℝ => ‖Complex.exp (-2 * Real.pi * Complex.I * (x * ξ)) *
          ((f (x - y) * g y : ℝ) : ℂ)‖) = fun x => |f (x - y)| * |g y| := by
        ext x
        rw [norm_mul, show (-2 * Real.pi * Complex.I * ((x : ℂ) * (ξ : ℂ))) =
          -2 * Real.pi * Complex.I * ((x * ξ : ℝ) : ℂ) by push_cast; ring,
          norm_exp_neg_two_pi_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
      refine Integrable.mono' ((hf.comp_sub_right y).norm.mul_const |g y|) ?_
        (Filter.Eventually.of_forall fun x => ?_)
      · exact (hprod_meas.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      · rw [show ‖Complex.exp (-2 * Real.pi * Complex.I * ((x : ℂ) * (ξ : ℂ))) *
          ((f (x - y) * g y : ℝ) : ℂ)‖ = |f (x - y)| * |g y| from congr_fun heq x]
        simp [Real.norm_eq_abs]
    · have hnorm_int : ∀ y : ℝ,
          ∫ x : ℝ, ‖Complex.exp (-2 * Real.pi * Complex.I * ((x : ℂ) * (ξ : ℂ))) *
              ((f (x - y) * g y : ℝ) : ℂ)‖ =
            (∫ x : ℝ, |f x|) * |g y| := by
        intro y
        have heq : (fun x : ℝ => ‖Complex.exp (-2 * Real.pi * Complex.I * ((x : ℂ) * (ξ : ℂ))) *
            ((f (x - y) * g y : ℝ) : ℂ)‖) = fun x => |f (x - y)| * |g y| := by
          ext x
          rw [norm_mul, show (-2 * Real.pi * Complex.I * ((x : ℂ) * (ξ : ℂ))) =
            -2 * Real.pi * Complex.I * ((x * ξ : ℝ) : ℂ) by push_cast; ring,
            norm_exp_neg_two_pi_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
        rw [heq, integral_mul_const]
        congr 1
        exact integral_sub_right_eq_self (μ := (volume : Measure ℝ)) (f := fun x : ℝ => |f x|) y
      simp_rw [hnorm_int]
      exact (hg.norm).const_mul _
  have hpush : ∀ x : ℝ,
      Complex.exp (-2 * Real.pi * Complex.I * ((x : ℂ) * (ξ : ℂ))) *
        ((∫ y : ℝ, f (x - y) * g y : ℝ) : ℂ) =
      ∫ y : ℝ, Complex.exp (-2 * Real.pi * Complex.I * ((x : ℂ) * (ξ : ℂ))) *
        ((f (x - y) * g y : ℝ) : ℂ) := by
    intro x
    have hy_int : Integrable (fun y : ℝ => f (x - y) * g y) := by
      refine Integrable.mono' (hg.norm.const_mul (max M 0)) ?_ (Filter.Eventually.of_forall fun y => ?_)
      · exact ((hf_meas.comp (measurable_const.sub measurable_id)).mul hg_meas).aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right ((hf_bdd _).trans (le_max_left _ _)) (abs_nonneg _)
    have hcomm := Complex.ofRealCLM.integral_comp_comm hy_int
    simp only [Complex.ofRealCLM_apply] at hcomm
    rw [← hcomm, ← integral_const_mul]
  unfold fourier1D
  simp_rw [hpush]
  rw [integral_integral_swap hint_prod]
  have hinner : ∀ y : ℝ,
      (∫ x : ℝ, Complex.exp (-2 * Real.pi * Complex.I * ((x : ℂ) * (ξ : ℂ))) *
          ((f (x - y) * g y : ℝ) : ℂ)) =
        (∫ x : ℝ, Complex.exp (-2 * Real.pi * Complex.I * ((x : ℂ) * (ξ : ℂ))) * (f x : ℂ)) *
        (Complex.exp (-2 * Real.pi * Complex.I * ((y : ℂ) * (ξ : ℂ))) * (g y : ℂ)) := by
    intro y
    have hshift : (∫ x : ℝ, Complex.exp (-2 * Real.pi * Complex.I * ((x : ℂ) * (ξ : ℂ))) *
        ((f (x - y) * g y : ℝ) : ℂ)) =
        ∫ x : ℝ, Complex.exp (-2 * Real.pi * Complex.I * (((x + y : ℝ) : ℂ) * (ξ : ℂ))) *
          ((f x * g y : ℝ) : ℂ) := by
      have h1 := integral_add_right_eq_self (μ := volume) (f := fun x : ℝ =>
        Complex.exp (-2 * Real.pi * Complex.I * ((x : ℂ) * (ξ : ℂ))) *
          ((f (x - y) * g y : ℝ) : ℂ)) y
      simpa [add_sub_cancel_right] using h1.symm
    rw [hshift]
    have hsplit : ∀ x : ℝ,
        Complex.exp (-2 * Real.pi * Complex.I * (((x + y : ℝ) : ℂ) * (ξ : ℂ))) *
          ((f x * g y : ℝ) : ℂ) =
        (Complex.exp (-2 * Real.pi * Complex.I * ((x : ℂ) * (ξ : ℂ))) * (f x : ℂ)) *
        (Complex.exp (-2 * Real.pi * Complex.I * ((y : ℂ) * (ξ : ℂ))) * (g y : ℂ)) := by
      intro x
      have hexp : -2 * Real.pi * Complex.I * (((x + y : ℝ) : ℂ) * (ξ : ℂ)) =
          (-2 * Real.pi * Complex.I * ((x : ℂ) * (ξ : ℂ))) +
          (-2 * Real.pi * Complex.I * ((y : ℂ) * (ξ : ℂ))) := by push_cast; ring
      rw [hexp, Complex.exp_add, Complex.ofReal_mul]; ring
    simp_rw [hsplit, integral_mul_const]
  simp_rw [hinner, integral_const_mul]

private lemma fourier1D_mollifier_bound (ξ : ℝ) :
    ‖fourier1D (fun u => (mollifier u : ℂ)) ξ‖ ≤ 1 ∧
    ‖fourier1D (fun u => (mollifier u : ℂ)) ξ‖ ≤ 16 * (1 + |ξ|) ^ (-(3 : ℝ)) := by
  let s : ℝ → ℝ := (Set.Icc (-(1 / 4 : ℝ)) (1 / 4)).indicator (fun _ => (2 : ℝ))
  have hs_meas : Measurable s := measurable_const.indicator measurableSet_Icc
  have hs_int : Integrable s := (integrableOn_const (by simp)).integrable_indicator measurableSet_Icc
  have hs_bdd : ∀ x, |s x| ≤ 2 := by
    intro x
    by_cases hx : x ∈ Set.Icc (-(1 / 4 : ℝ)) (1 / 4)
    · have hsx : s x = 2 := Set.indicator_of_mem hx _
      rw [hsx]; norm_num
    · have hsx : s x = 0 := Set.indicator_of_notMem hx _
      rw [hsx]; norm_num
  have hs_fourier_le1 : ‖fourier1D (fun x => (s x : ℂ)) ξ‖ ≤ 1 := by
    have h1 := (fourier_indicator_Icc_bound (-(1 / 4 : ℝ)) (1 / 4) ξ (by norm_num)).1
    have hmul : fourier1D (fun x => (s x : ℂ)) ξ =
        2 * fourier1D (fun x => ((Set.Icc (-(1 / 4 : ℝ)) (1 / 4)).indicator (fun _ => (1 : ℝ)) x : ℂ)) ξ := by
      unfold fourier1D
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      dsimp only
      by_cases hx : x ∈ Set.Icc (-(1 / 4 : ℝ)) (1 / 4)
      · have hsx : s x = 2 := Set.indicator_of_mem hx _
        rw [hsx, Set.indicator_of_mem hx]; push_cast; ring
      · have hsx : s x = 0 := Set.indicator_of_notMem hx _
        rw [hsx, Set.indicator_of_notMem hx]; simp
    rw [hmul, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
    linarith
  have hs_fourier_decay : ‖fourier1D (fun x => (s x : ℂ)) ξ‖ ≤ 2 / (1 + |ξ|) := by
    by_cases hξ : |ξ| ≤ 1
    · have hpos : 0 < 1 + |ξ| := by positivity
      rw [le_div_iff₀ hpos]
      nlinarith [hs_fourier_le1]
    · push Not at hξ
      have hξ_ne : ξ ≠ 0 := fun h => by rw [h, abs_zero] at hξ; linarith
      have h2 := (fourier_indicator_Icc_bound (-(1 / 4 : ℝ)) (1 / 4) ξ (by norm_num)).2 hξ_ne
      have hmul : fourier1D (fun x => (s x : ℂ)) ξ =
          2 * fourier1D (fun x => ((Set.Icc (-(1 / 4 : ℝ)) (1 / 4)).indicator (fun _ => (1 : ℝ)) x : ℂ)) ξ := by
        unfold fourier1D
        rw [← integral_const_mul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        dsimp only
        by_cases hx : x ∈ Set.Icc (-(1 / 4 : ℝ)) (1 / 4)
        · have hsx : s x = 2 := Set.indicator_of_mem hx _
          rw [hsx, Set.indicator_of_mem hx]; push_cast; ring
        · have hsx : s x = 0 := Set.indicator_of_notMem hx _
          rw [hsx, Set.indicator_of_notMem hx]; simp
      rw [hmul, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
      have hpi : (2 : ℝ) < Real.pi := by linarith [Real.pi_gt_three]
      have hpos1 : 0 < 1 + |ξ| := by positivity
      have hpos2 : 0 < Real.pi * |ξ| := by positivity
      calc 2 * ‖fourier1D (fun x => ((Set.Icc (-(1 / 4 : ℝ)) (1 / 4)).indicator (fun _ => (1 : ℝ)) x : ℂ)) ξ‖
          ≤ 2 * (Real.pi * |ξ|)⁻¹ := by linarith
        _ = 2 / (Real.pi * |ξ|) := by rw [div_eq_mul_inv]
        _ ≤ 2 / (1 + |ξ|) := by
            rw [div_le_div_iff₀ hpos2 hpos1]
            nlinarith
  have htent_eq : fourier1D (fun u => (tentFn u : ℂ)) ξ =
      fourier1D (fun x => (s x : ℂ)) ξ * fourier1D (fun x => (s x : ℂ)) ξ := by
    have hpt : (fun u => (tentFn u : ℂ)) = fun u => ((∫ v : ℝ, s (u - v) * s v : ℝ) : ℂ) := by
      ext u; exact congr_arg Complex.ofReal (tentFn_eq_conv_box u)
    rw [hpt]
    exact fourier1D_conv_eq_mul s s 2 hs_int hs_int hs_meas hs_meas hs_bdd ξ
  have htent_int : Integrable tentFn :=
    tentFn_continuous.integrable_of_hasCompactSupport tentFn_hasCompactSupport
  have htent_bdd : ∀ x, |tentFn x| ≤ 2 := fun x => by
    rw [abs_of_nonneg (tentFn_nonneg x)]; exact tentFn_le_two x
  have hmoll_eq : fourier1D (fun u => (mollifier u : ℂ)) ξ =
      fourier1D (fun u => (tentFn u : ℂ)) ξ * fourier1D (fun u => (tentFn u : ℂ)) ξ :=
    fourier1D_conv_eq_mul tentFn tentFn 2 htent_int htent_int
      tentFn_continuous.measurable tentFn_continuous.measurable htent_bdd ξ
  have hmoll_pow : ‖fourier1D (fun u => (mollifier u : ℂ)) ξ‖ =
      ‖fourier1D (fun x => (s x : ℂ)) ξ‖ ^ 4 := by
    rw [hmoll_eq, htent_eq, norm_mul, norm_mul]; ring
  rw [hmoll_pow]
  constructor
  · calc ‖fourier1D (fun x => (s x : ℂ)) ξ‖ ^ 4 ≤ 1 ^ 4 := by gcongr
      _ = 1 := one_pow 4
  · have hpos : 0 < 1 + |ξ| := by positivity
    have hge1 : 1 ≤ 1 + |ξ| := by linarith [abs_nonneg ξ]
    calc ‖fourier1D (fun x => (s x : ℂ)) ξ‖ ^ 4
        ≤ (2 / (1 + |ξ|)) ^ 4 := by gcongr
      _ = 16 / (1 + |ξ|) ^ 4 := by rw [div_pow]; norm_num
      _ ≤ 16 / (1 + |ξ|) ^ 3 := by
          have hpow : (1 + |ξ|) ^ 3 ≤ (1 + |ξ|) ^ 4 := by
            rw [pow_succ]; nlinarith [pow_pos hpos 3]
          exact div_le_div_of_nonneg_left (by norm_num) (pow_pos hpos 3) hpow
      _ = 16 * (1 + |ξ|) ^ (-(3 : ℝ)) := by
          rw [Real.rpow_neg hpos.le, ← div_eq_mul_inv]
          norm_cast

private lemma fourier1D_mollifier_zero :
    fourier1D (fun u => (mollifier u : ℂ)) 0 = 1 := by
  unfold fourier1D
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul]
  have hcomm := Complex.ofRealCLM.integral_comp_comm
    (mollifier_continuous.integrable_of_hasCompactSupport (μ := volume) mollifier_hasCompactSupport)
  simp only [Complex.ofRealCLM_apply] at hcomm
  rw [hcomm, mollifier_integral, Complex.ofReal_one]

/-! ### `d`-dimensional Poisson summation for compactly supported continuous functions -/

private noncomputable def fourierPi {d : ℕ} (F : (Fin d → ℝ) → ℂ) (k : Fin d → ℝ) : ℂ :=
  ∫ u : Fin d → ℝ,
    Complex.exp (-2 * Real.pi * Complex.I * (∑ j : Fin d, (u j : ℂ) * (k j : ℂ))) * F u

private lemma summable_tsum_prod_left {α β : Type*} (g : α × β → ℝ)
    (hnn : ∀ p, 0 ≤ g p) (hg : Summable g) :
    Summable (fun a : α => ∑' b : β, g (a, b)) := by
  refine summable_of_sum_le (c := ∑' p, g p) (fun _ => tsum_nonneg fun _ => hnn _) fun s => ?_
  have hslice : ∀ a : α, Summable (fun b : β => g (a, b)) := fun a =>
    hg.comp_injective (fun b₁ b₂ h => (Prod.mk.inj h).2)
  have hsum_ite : ∀ a : α, Summable (fun p : α × β => if p.1 = a then g p else 0) := fun a =>
    Summable.of_nonneg_of_le (fun p => by split_ifs; exact hnn p; exact le_rfl)
      (fun p => by split_ifs; exact le_rfl; exact hnn p) hg
  have hpart : ∀ a ∈ s, ∀ t : Finset β,
      (∑ b ∈ t, g (a, b)) ≤ ∑' p : α × β, if p.1 = a then g p else 0 := by
    intro a _ t
    have hsum_eq : ∑ b ∈ t, g (a, b) = ∑ p ∈ t.image (Prod.mk a), if p.1 = a then g p else 0 := by
      rw [Finset.sum_image (fun x _ y _ h => (Prod.mk.inj h).2)]
      refine Finset.sum_congr rfl fun b _ => by simp
    rw [hsum_eq]
    exact (hsum_ite a).sum_le_tsum _ fun p _ => by split_ifs; exact hnn p; exact le_rfl
  have h1 : ∀ a ∈ s, (∑' b : β, g (a, b)) ≤ ∑' p : α × β, if p.1 = a then g p else 0 := fun a ha =>
    (hslice a).tsum_le_of_sum_le (hpart a ha)
  calc ∑ a ∈ s, ∑' b : β, g (a, b)
      ≤ ∑ a ∈ s, ∑' p : α × β, if p.1 = a then g p else 0 := Finset.sum_le_sum h1
    _ = ∑' p : α × β, ∑ a ∈ s, if p.1 = a then g p else 0 :=
        (Summable.tsum_finsetSum fun a _ => hsum_ite a).symm
    _ ≤ ∑' p : α × β, g p := by
        refine Summable.tsum_le_tsum (fun p => ?_) (summable_sum fun a _ => hsum_ite a) hg
        by_cases hp : p.1 ∈ s
        · rw [Finset.sum_eq_single p.1]
          · simp
          · intro a _ hne; simp [hne.symm]
          · intro h; exact absurd hp h
        · rw [Finset.sum_eq_zero]
          · exact hnn p
          · intro a ha; have : p.1 ≠ a := fun h => hp (h ▸ ha); simp [this]

private lemma volume_fin0_univ : (volume : Measure (Fin 0 → ℝ)).real Set.univ = 1 := by
  have h1 : (volume : Measure (Fin 0 → ℝ)) Set.univ = 1 := by
    change (Measure.pi fun _ : Fin 0 => (volume : Measure ℝ)) Set.univ = 1
    rw [Measure.pi_univ]; simp
  simp [Measure.real, h1]

set_option maxHeartbeats 600000 in
private lemma poisson_summation_pi : ∀ (d : ℕ) (F : (Fin d → ℝ) → ℂ),
    Continuous F → HasCompactSupport F →
    Summable (fun k : Fin d → ℤ => ‖fourierPi F (fun j => (k j : ℝ))‖) →
    (∑' n : Fin d → ℤ, F (fun j => (n j : ℝ))) =
      ∑' k : Fin d → ℤ, fourierPi F (fun j => (k j : ℝ))
  | 0, F, _, _, _ => by
    have h1 : (∑' n : Fin 0 → ℤ, F (fun j => (n j : ℝ))) = F Fin.elim0 := by
      rw [tsum_fintype]
      have : (Finset.univ : Finset (Fin 0 → ℤ)) = {Fin.elim0} := by
        ext f; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        exact Subsingleton.elim f Fin.elim0
      rw [this, Finset.sum_singleton]
      congr 1; ext j; exact j.elim0
    have h2 : (∑' k : Fin 0 → ℤ, fourierPi F (fun j => (k j : ℝ))) = F Fin.elim0 := by
      rw [tsum_fintype]
      have : (Finset.univ : Finset (Fin 0 → ℤ)) = {Fin.elim0} := by
        ext f; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        exact Subsingleton.elim f Fin.elim0
      rw [this, Finset.sum_singleton]
      unfold fourierPi
      simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero, Complex.exp_zero, one_mul]
      rw [MeasureTheory.integral_unique, volume_fin0_univ, one_smul]
      exact congr_arg F (Subsingleton.elim _ _)
    rw [h1, h2]
  | d + 1, F, hF_cont, hF_supp, hF_sum => by
    -- Extract a bounding cube `[-R, R]^(d+1)` for `supp F`
    have hbdd : ∃ R : ℕ, ∀ u : Fin (d + 1) → ℝ, F u ≠ 0 → ∀ j : Fin (d + 1), |u j| ≤ (R : ℝ) := by
      rcases hF_supp.isBounded.subset_closedBall (0 : Fin (d + 1) → ℝ) with ⟨r, hr⟩
      refine ⟨Nat.ceil (max r 0) + 1, fun u hu j => ?_⟩
      have hmem : u ∈ Metric.closedBall (0 : Fin (d + 1) → ℝ) r := hr (subset_tsupport F hu)
      have hnorm : ‖u‖ ≤ r := by simpa [Metric.mem_closedBall, dist_zero_right] using hmem
      have hj : |u j| ≤ ‖u‖ := by
        simpa [Real.norm_eq_abs] using norm_le_pi_norm u j
      have hceil : max r 0 ≤ (Nat.ceil (max r 0) : ℝ) := Nat.le_ceil _
      have hrle : r ≤ max r 0 := le_max_left _ _
      push_cast; linarith
    rcases hbdd with ⟨R, hR⟩
    let boxInt : Finset (Fin d → ℤ) :=
      Fintype.piFinset fun _ : Fin d => Finset.Icc (-(R : ℤ)) (R : ℤ)
    have hsupp_tail : ∀ (x : ℝ) (n' : Fin d → ℤ), n' ∉ boxInt →
        F (Fin.cons x (fun j => (n' j : ℝ))) = 0 := by
      intro x n' hn'
      by_contra hne
      apply hn'
      rw [Fintype.mem_piFinset]
      intro j
      have hj := hR _ hne j.succ
      simp only [Fin.cons_succ] at hj
      have hj' : |n' j| ≤ (R : ℤ) := by exact_mod_cast hj
      rw [Finset.mem_Icc]
      exact abs_le.mp hj'
    let H : ℝ → ℂ := fun x => ∑ n' ∈ boxInt, F (Fin.cons x (fun j => (n' j : ℝ)))
    have hH_cont : Continuous H := by
      refine continuous_finsetSum _ fun n' _ => hF_cont.comp ?_
      refine continuous_pi fun j => Fin.cases continuous_id (fun _ => continuous_const) j
    have hH_zero : ∀ x : ℝ, (R : ℝ) < |x| → H x = 0 := by
      intro x hx
      refine Finset.sum_eq_zero fun n' _ => ?_
      by_contra hne
      have h0 := hR _ hne 0
      simp only [Fin.cons_zero] at h0
      linarith
    -- For each `k₀ : ℤ`, define `G k₀ : (Fin d → ℝ) → ℂ`
    let G : ℤ → (Fin d → ℝ) → ℂ := fun k₀ y =>
      ∫ x : ℝ, Complex.exp (-2 * Real.pi * Complex.I * ((x : ℂ) * (k₀ : ℂ))) * F (Fin.cons x y)
    have hG_cont : ∀ k₀ : ℤ, Continuous (G k₀) := by
      intro k₀
      rcases hF_supp.exists_bound_of_continuous hF_cont with ⟨M, hM⟩
      refine continuous_of_dominated
        (bound := fun x : ℝ => (Set.Icc (-(R : ℝ)) (R : ℝ)).indicator (fun _ => max M 0) x) ?_ ?_ ?_ ?_
      · intro y
        refine ((Complex.continuous_exp.comp (continuous_const.mul
          (Complex.continuous_ofReal.mul continuous_const))).mul
          (hF_cont.comp (continuous_pi fun j =>
            Fin.cases continuous_id (fun _ => continuous_const) j))).aestronglyMeasurable
      · intro y
        filter_upwards with x
        by_cases hx : x ∈ Set.Icc (-(R : ℝ)) (R : ℝ)
        · simp only [hx, Set.indicator_of_mem]
          rw [norm_mul, show (-2 * Real.pi * Complex.I * ((x : ℂ) * (k₀ : ℂ))) =
            -2 * Real.pi * Complex.I * ((x * (k₀ : ℝ) : ℝ) : ℂ) by push_cast; ring,
            norm_exp_neg_two_pi_I, one_mul]
          exact (hM _).trans (le_max_left _ _)
        · rw [Set.indicator_of_notMem hx]
          have hgt : (R : ℝ) < |x| := by
            rw [Set.mem_Icc, not_and_or, not_le, not_le] at hx
            rcases hx with h | h
            · rw [abs_of_neg (by linarith)]; linarith
            · rw [abs_of_pos (by linarith)]; linarith
          have hF0 : F (Fin.cons x y) = 0 := by
            by_contra hne
            have h0 := hR _ hne 0
            simp only [Fin.cons_zero] at h0
            linarith
          simp [hF0]
      · exact (integrableOn_const (by simp)).integrable_indicator measurableSet_Icc
      · filter_upwards with x
        refine continuous_const.mul (hF_cont.comp ?_)
        refine continuous_pi fun j => Fin.cases continuous_const (fun j' => continuous_apply j') j
    have hG_supp : ∀ k₀ : ℤ, HasCompactSupport (G k₀) := by
      intro k₀
      refine HasCompactSupport.of_support_subset_isCompact
        (isCompact_univ_pi fun _ : Fin d => isCompact_Icc (a := -(R : ℝ)) (b := R)) ?_
      intro y hy
      by_contra hnot
      apply hy
      simp only [Set.mem_univ_pi, Set.mem_Icc, not_forall] at hnot
      rcases hnot with ⟨j, hj⟩
      have hgt : (R : ℝ) < |y j| := by
        rw [not_and_or, not_le, not_le] at hj
        rcases hj with h | h
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      dsimp [G]
      refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun x => ?_)
      have hF0 : F (Fin.cons x y) = 0 := by
        by_contra hne
        have h1 := hR _ hne j.succ
        simp only [Fin.cons_succ] at h1
        linarith
      simp [hF0]
    -- Relate `fourierPi (G k₀) k'` to `fourierPi F (Fin.cons k₀ k')` via Fubini
    have hG_fourier : ∀ (k₀ : ℤ) (k' : Fin d → ℤ),
        fourierPi (G k₀) (fun j => (k' j : ℝ)) =
          fourierPi F (fun j => ((Fin.cons k₀ k' : Fin (d + 1) → ℤ) j : ℝ)) := by
      intro k₀ k'
      unfold fourierPi
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) (0 : Fin (d + 1))
      have hmp : MeasurePreserving e volume volume :=
        MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0
      have hF_int : Integrable (fun u : Fin (d + 1) → ℝ =>
          Complex.exp (-2 * Real.pi * Complex.I *
            (∑ j : Fin (d + 1), (u j : ℂ) * (((Fin.cons k₀ k' : Fin (d + 1) → ℤ) j : ℝ) : ℂ))) * F u) := by
        have hcont : Continuous (fun u : Fin (d + 1) → ℝ =>
            Complex.exp (-2 * Real.pi * Complex.I *
              (∑ j : Fin (d + 1), (u j : ℂ) * (((Fin.cons k₀ k' : Fin (d + 1) → ℤ) j : ℝ) : ℂ))) * F u) :=
          (Complex.continuous_exp.comp (continuous_const.mul
            (continuous_finsetSum _ fun j _ =>
              (Complex.continuous_ofReal.comp (continuous_apply j)).mul continuous_const))).mul hF_cont
        exact hcont.integrable_of_hasCompactSupport (hF_supp.mul_left)
      have hprod_int : Integrable (fun p : ℝ × (Fin d → ℝ) =>
          Complex.exp (-2 * Real.pi * Complex.I *
            (∑ j : Fin (d + 1), (((Fin.cons p.1 p.2 : Fin (d + 1) → ℝ) j : ℝ) : ℂ) *
              (((Fin.cons k₀ k' : Fin (d + 1) → ℤ) j : ℝ) : ℂ))) * F (Fin.cons p.1 p.2))
          (volume.prod volume) := by
        have he_symm : ∀ p : ℝ × (Fin d → ℝ), e.symm p = Fin.cons p.1 p.2 := by
          intro ⟨x, y⟩; ext j; refine Fin.cases ?_ ?_ j <;> simp [e]
        have hcomp := (hmp.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hF_int
        exact hcomp.congr (Filter.Eventually.of_forall fun p => by simp [he_symm])
      have hF_eq : (∫ u : Fin (d + 1) → ℝ,
          Complex.exp (-2 * Real.pi * Complex.I *
            (∑ j : Fin (d + 1), (u j : ℂ) * (((Fin.cons k₀ k' : Fin (d + 1) → ℤ) j : ℝ) : ℂ))) * F u) =
          ∫ p : ℝ × (Fin d → ℝ),
            Complex.exp (-2 * Real.pi * Complex.I *
              (∑ j : Fin (d + 1), (((Fin.cons p.1 p.2 : Fin (d + 1) → ℝ) j : ℝ) : ℂ) *
                (((Fin.cons k₀ k' : Fin (d + 1) → ℤ) j : ℝ) : ℂ))) * F (Fin.cons p.1 p.2)
            ∂(volume.prod volume) := by
        have he_symm : ∀ p : ℝ × (Fin d → ℝ), e.symm p = Fin.cons p.1 p.2 := by
          intro ⟨x, y⟩; ext j; refine Fin.cases ?_ ?_ j <;> simp [e]
        rw [← hmp.symm.integral_comp' (g := fun u => _)]
        refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
        simp [he_symm]
      rw [hF_eq, integral_prod_symm _ hprod_int]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      dsimp [G]
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      dsimp only
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      have hexp :
          -2 * Real.pi * Complex.I *
            ((x : ℂ) * (k₀ : ℂ) + ∑ j : Fin d, (y j : ℂ) * (k' j : ℂ)) =
          (-2 * Real.pi * Complex.I * (∑ j : Fin d, (y j : ℂ) * (k' j : ℂ))) +
          (-2 * Real.pi * Complex.I * ((x : ℂ) * (k₀ : ℂ))) := by ring
      rw [hexp, Complex.exp_add]; ring
    -- Apply induction hypothesis to each `G k₀`
    have hG_sum : ∀ k₀ : ℤ, Summable (fun k' : Fin d → ℤ => ‖fourierPi (G k₀) (fun j => (k' j : ℝ))‖) := by
      intro k₀
      simp_rw [hG_fourier k₀]
      have hinj : Function.Injective (fun k' : Fin d → ℤ => (Fin.cons k₀ k' : Fin (d + 1) → ℤ)) := by
        intro a b hab
        ext j
        have := congr_fun hab j.succ
        simpa using this
      exact hF_sum.comp_injective hinj
    have hIH : ∀ k₀ : ℤ,
        (∑' n' : Fin d → ℤ, G k₀ (fun j => (n' j : ℝ))) =
          ∑' k' : Fin d → ℤ, fourierPi F (fun j => ((Fin.cons k₀ k' : Fin (d + 1) → ℤ) j : ℝ)) := by
      intro k₀
      rw [poisson_summation_pi d (G k₀) (hG_cont k₀) (hG_supp k₀) (hG_sum k₀)]
      exact tsum_congr fun k' => hG_fourier k₀ k'
    -- Compute `𝓕 H k₀`
    have hH_fourier : ∀ k₀ : ℤ,
        𝓕 H k₀ = ∑' k' : Fin d → ℤ, fourierPi F (fun j => ((Fin.cons k₀ k' : Fin (d + 1) → ℤ) j : ℝ)) := by
      intro k₀
      rw [← fourier1D_eq_mathlib]
      unfold fourier1D
      have hH_eq : (fun x : ℝ =>
          Complex.exp (-2 * Real.pi * Complex.I * ((x : ℂ) * ((k₀ : ℝ) : ℂ))) * H x) =
          fun x : ℝ => ∑ n' ∈ boxInt, Complex.exp (-2 * Real.pi * Complex.I * ((x : ℂ) * (k₀ : ℂ))) *
            F (Fin.cons x (fun j => (n' j : ℝ))) := by
        ext x; simp [H, Finset.mul_sum]
      rw [hH_eq]
      rw [integral_finsetSum]
      · have hG_tsum : ∑ n' ∈ boxInt, G k₀ (fun j => (n' j : ℝ)) =
            ∑' n' : Fin d → ℤ, G k₀ (fun j => (n' j : ℝ)) := by
          rw [tsum_eq_sum]
          intro n' hn'
          dsimp [G]
          refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun x => ?_)
          show Complex.exp (-2 * Real.pi * Complex.I * ((x : ℂ) * (k₀ : ℂ))) *
            F (Fin.cons x (fun j => (n' j : ℝ))) = 0
          rw [hsupp_tail x n' hn', mul_zero]
        simpa [G] using hG_tsum.trans (hIH k₀)
      · intro n' _
        have hcont : Continuous (fun x : ℝ =>
            Complex.exp (-2 * Real.pi * Complex.I * ((x : ℂ) * (k₀ : ℂ))) *
              F (Fin.cons x (fun j => (n' j : ℝ)))) :=
          (Complex.continuous_exp.comp (continuous_const.mul
            (Complex.continuous_ofReal.mul continuous_const))).mul
            (hF_cont.comp (continuous_pi fun j =>
              Fin.cases continuous_id (fun _ => continuous_const) j))
        refine hcont.integrable_of_hasCompactSupport ?_
        refine HasCompactSupport.of_support_subset_isCompact
          (isCompact_Icc (a := -(R : ℝ)) (b := R)) ?_
        intro x hx
        by_contra hnot
        apply hx
        have hgt : (R : ℝ) < |x| := by
          rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
          rcases hnot with h | h
          · rw [abs_of_neg (by linarith)]; linarith
          · rw [abs_of_pos (by linarith)]; linarith
        have hF0 : F (Fin.cons x (fun j => (n' j : ℝ))) = 0 := by
          by_contra hne
          have h0 := hR _ hne 0
          simp only [Fin.cons_zero] at h0
          linarith
        simp [hF0]
    -- Apply 1D Poisson summation `Real.tsum_eq_tsum_fourier` to `H` at `0`
    let eInt : (ℤ × (Fin d → ℤ)) ≃ (Fin (d + 1) → ℤ) :=
      Fin.consEquiv (fun _ : Fin (d + 1) => ℤ)
    have hF_sum_prod : Summable (fun p : ℤ × (Fin d → ℤ) =>
        ‖fourierPi F (fun j => ((eInt p) j : ℝ))‖) :=
      hF_sum.comp_injective eInt.injective
    have hH_fourier_sum : Summable (fun k₀ : ℤ => 𝓕 H k₀) := by
      refine Summable.of_norm ?_
      have hdom := summable_tsum_prod_left _ (fun _ => norm_nonneg _) hF_sum_prod
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k₀ => ?_) hdom
      rw [hH_fourier k₀]
      have hrow : Summable (fun k' : Fin d → ℤ =>
          ‖fourierPi F (fun j => ((Fin.cons k₀ k' : Fin (d + 1) → ℤ) j : ℝ))‖) :=
        hF_sum.comp_injective (fun a b h => by ext j; simpa using congr_fun h j.succ)
      exact norm_tsum_le_tsum_norm hrow
    let Hc : C(ℝ, ℂ) := ⟨H, hH_cont⟩
    have hH_norm : ∀ K : TopologicalSpace.Compacts ℝ,
        Summable fun n : ℤ => ‖(Hc.comp (ContinuousMap.addRight n)).restrict K‖ := by
      intro K
      rcases K.isCompact.isBounded.subset_closedBall (0 : ℝ) with ⟨r, hr⟩
      have hfin : (Function.support fun n : ℤ => ‖(Hc.comp (ContinuousMap.addRight n)).restrict K‖).Finite := by
        refine (Set.finite_Icc (-(Nat.ceil (max r 0) + R + 1 : ℤ))
          (Nat.ceil (max r 0) + R + 1 : ℤ)).subset ?_
        intro n hn
        simp only [Function.mem_support, ne_eq, norm_eq_zero] at hn
        by_contra hnot
        apply hn
        ext ⟨x, hx⟩
        change H (x + (n : ℝ)) = 0
        apply hH_zero
        have hxr : |x| ≤ r := by
          simpa [Metric.mem_closedBall, Real.norm_eq_abs] using hr hx
        have hceil : max r 0 ≤ (Nat.ceil (max r 0) : ℝ) := Nat.le_ceil _
        rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
        have hn_gt : (Nat.ceil (max r 0) : ℝ) + (R : ℝ) + 1 < |(n : ℝ)| := by
          rcases hnot with h | h
          · have h' : (n : ℝ) < -((Nat.ceil (max r 0) : ℝ) + (R : ℝ) + 1) := by exact_mod_cast h
            rw [abs_of_neg (by linarith)]; linarith
          · have h' : (Nat.ceil (max r 0) : ℝ) + (R : ℝ) + 1 < (n : ℝ) := by exact_mod_cast h
            rw [abs_of_pos (by linarith)]; linarith
        have htri : |(n : ℝ)| ≤ |x + (n : ℝ)| + |x| := by
          have h1 := abs_add_le (x + (n : ℝ)) (-x)
          simpa [abs_neg] using h1
        have hmax : r ≤ max r 0 := le_max_left _ _
        linarith
      exact summable_of_finite_support hfin
    have h1D := Real.tsum_eq_tsum_fourier hH_norm hH_fourier_sum 0
    simp only [Hc, ContinuousMap.coe_mk, zero_add, QuotientAddGroup.mk_zero] at h1D
    have hfourier0 : ∀ n : ℤ, fourier (T := (1 : ℝ)) n 0 = 1 := fun n => by
      rw [← QuotientAddGroup.mk_zero, fourier_coe_apply]; simp
    simp_rw [hfourier0, mul_one] at h1D
    -- Left-hand side equals `∑' n : Fin (d + 1) → ℤ, F n`
    have hLHS : (∑' n : Fin (d + 1) → ℤ, F (fun j => (n j : ℝ))) = ∑' n₀ : ℤ, H n₀ := by
      have hfin : (Function.support fun n : Fin (d + 1) → ℤ => F (fun j => (n j : ℝ))).Finite := by
        let bigBox : Finset (Fin (d + 1) → ℤ) :=
          Fintype.piFinset fun _ : Fin (d + 1) => Finset.Icc (-(R : ℤ)) (R : ℤ)
        refine bigBox.finite_toSet.subset ?_
        intro n hn
        simp only [Function.mem_support, ne_eq] at hn
        simp only [Finset.mem_coe, bigBox, Fintype.mem_piFinset, Finset.mem_Icc]
        intro j
        have hj : |(n j : ℝ)| ≤ (R : ℝ) := hR _ hn j
        have hj' : |n j| ≤ (R : ℤ) := by exact_mod_cast hj
        exact abs_le.mp hj'
      have hsum_n : Summable (fun p : ℤ × (Fin d → ℤ) =>
          F (fun j => ((Fin.cons p.1 p.2 : Fin (d + 1) → ℤ) j : ℝ))) :=
        ((summable_of_finite_support hfin).comp_injective eInt.injective).congr fun _ => rfl
      have hswap : (∑' n : Fin (d + 1) → ℤ, F (fun j => (n j : ℝ))) =
          ∑' p : ℤ × (Fin d → ℤ), F (fun j => ((Fin.cons p.1 p.2 : Fin (d + 1) → ℤ) j : ℝ)) := by
        simpa [eInt] using (eInt.tsum_eq (fun n : Fin (d + 1) → ℤ => F (fun j => (n j : ℝ)))).symm
      rw [hswap, hsum_n.tsum_prod]
      refine tsum_congr fun n₀ => ?_
      have hcons : ∀ n' : Fin d → ℤ,
          (fun j => ((Fin.cons n₀ n' : Fin (d + 1) → ℤ) j : ℝ)) =
            Fin.cons (n₀ : ℝ) (fun j => (n' j : ℝ)) := by
        intro n'; ext j; refine Fin.cases ?_ ?_ j <;> simp
      simp_rw [hcons]
      rw [tsum_eq_sum (s := boxInt)]
      intro n' hn'
      exact hsupp_tail (n₀ : ℝ) n' hn'
    -- Right-hand side equals `∑' k : Fin (d + 1) → ℤ, fourierPi F k`
    have hRHS : (∑' k₀ : ℤ, 𝓕 H k₀) =
        ∑' k : Fin (d + 1) → ℤ, fourierPi F (fun j => (k j : ℝ)) := by
      simp_rw [hH_fourier]
      have hsum_k : Summable (fun p : ℤ × (Fin d → ℤ) =>
          fourierPi F (fun j => ((Fin.cons p.1 p.2 : Fin (d + 1) → ℤ) j : ℝ))) :=
        hF_sum_prod.of_norm
      rw [← hsum_k.tsum_prod]
      simpa [eInt] using eInt.tsum_eq (fun k : Fin (d + 1) → ℤ => fourierPi F (fun j => (k j : ℝ)))
    rw [hLHS, h1D, hRHS]

/-- Factorized `d`-dimensional Fourier transform of a product of compactly supported continuous
functions on `ℝ`. -/
private lemma fourierPi_prod : ∀ (d : ℕ) (g : Fin d → ℝ → ℂ),
    (∀ j, Continuous (g j)) → (∀ j, HasCompactSupport (g j)) →
    ∀ k : Fin d → ℝ,
      fourierPi (fun u : Fin d → ℝ => ∏ j : Fin d, g j (u j)) k =
        ∏ j : Fin d, fourier1D (g j) (k j)
  | 0, g, _, _, k => by
    unfold fourierPi
    simp only [Finset.univ_eq_empty, Finset.sum_empty, Finset.prod_empty, mul_zero,
      Complex.exp_zero, mul_one]
    rw [MeasureTheory.integral_unique, volume_fin0_univ, one_smul]
  | d + 1, g, hg_cont, hg_supp, k => by
    unfold fourierPi
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) (0 : Fin (d + 1))
    have hmp : MeasurePreserving e volume volume :=
      MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0
    have he_symm : ∀ p : ℝ × (Fin d → ℝ), e.symm p = Fin.cons p.1 p.2 := by
      intro ⟨x, y⟩; ext j; refine Fin.cases ?_ ?_ j <;> simp [e]
    rw [← hmp.symm.integral_comp' (g := fun u => _)]
    simp only [he_symm]
    have hsplit : (fun p : ℝ × (Fin d → ℝ) =>
        Complex.exp (-2 * Real.pi * Complex.I *
          (∑ j : Fin (d + 1), (((Fin.cons p.1 p.2 : Fin (d + 1) → ℝ) j : ℝ) : ℂ) * (k j : ℂ))) *
          (∏ j : Fin (d + 1), g j ((Fin.cons p.1 p.2 : Fin (d + 1) → ℝ) j))) =
        fun p =>
        (Complex.exp (-2 * Real.pi * Complex.I * ((p.1 : ℂ) * (k 0 : ℂ))) * g 0 p.1) *
        (Complex.exp (-2 * Real.pi * Complex.I *
          (∑ j : Fin d, (p.2 j : ℂ) * (k j.succ : ℂ))) * ∏ j : Fin d, g j.succ (p.2 j)) := by
      ext ⟨x, y⟩
      rw [Fin.sum_univ_succ, Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      have hexp :
          -2 * Real.pi * Complex.I * ((x : ℂ) * (k 0 : ℂ) + ∑ j : Fin d, (y j : ℂ) * (k j.succ : ℂ)) =
          (-2 * Real.pi * Complex.I * ((x : ℂ) * (k 0 : ℂ))) +
          (-2 * Real.pi * Complex.I * (∑ j : Fin d, (y j : ℂ) * (k j.succ : ℂ))) := by ring
      rw [hexp, Complex.exp_add]; ring
    rw [hsplit, show (volume : Measure (ℝ × (Fin d → ℝ))) = volume.prod volume from rfl]
    rw [MeasureTheory.integral_prod_mul
      (f := fun x : ℝ => Complex.exp (-2 * Real.pi * Complex.I * ((x : ℂ) * (k 0 : ℂ))) * g 0 x)
      (g := fun y : Fin d → ℝ => Complex.exp (-2 * Real.pi * Complex.I *
        (∑ j : Fin d, (y j : ℂ) * (k j.succ : ℂ))) * ∏ j : Fin d, g j.succ (y j))]
    rw [Fin.prod_univ_succ]
    congr 1
    exact fourierPi_prod d (fun j => g j.succ) (fun j => hg_cont j.succ)
      (fun j => hg_supp j.succ) (fun j => k j.succ)

/-- Pullback of `fourierPi` along a unimodular matrix `B` (`|det B| = 1`). -/
private lemma fourierPi_comp_mulVec {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ) (hB : |B.det| = 1)
    (G : (Fin d → ℝ) → ℂ) (k : Fin d → ℝ) :
    fourierPi (fun u => G (B.mulVec u)) k =
      fourierPi G ((B⁻¹)ᵀ.mulVec k) := by
  have hB_det : B.det ≠ 0 := by intro h; rw [h, abs_zero] at hB; norm_num at hB
  have hB_unit : IsUnit B.det := isUnit_iff_ne_zero.mpr hB_det
  let L : (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ) := Matrix.toLin'OfInv
    (Matrix.nonsing_inv_mul B hB_unit) (Matrix.mul_nonsing_inv B hB_unit)
  let eL : (Fin d → ℝ) ≃ᵐ (Fin d → ℝ) := L.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  have hL_apply : ∀ u : Fin d → ℝ, L u = B.mulVec u := fun _ => rfl
  have heL_apply : ∀ u : Fin d → ℝ, eL u = L u := fun _ => rfl
  have hdetL : |(LinearMap.det (L : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)))| = 1 := by
    have hlin : (L : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)) = Matrix.toLin' B := by
      apply LinearMap.ext; intro u; rfl
    rw [hlin, LinearMap.det_toLin', hB]
  have hmp : MeasurePreserving eL volume volume := by
    refine ⟨eL.measurable, ?_⟩
    ext s hs
    rw [Measure.map_apply eL.measurable hs]
    have hpre : eL ⁻¹' s = L.symm '' s := by
      ext x
      simp only [Set.mem_preimage, Set.mem_image, heL_apply]
      constructor
      · intro hx; exact ⟨L x, hx, L.symm_apply_apply x⟩
      · rintro ⟨y, hy, rfl⟩; simpa using hy
    rw [hpre]
    have himg := Measure.addHaar_image_linearMap (volume : Measure (Fin d → ℝ))
      (L.symm : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)) s
    have hdet_symm : |(LinearMap.det (L.symm : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)))| = 1 := by
      have h1 : LinearMap.det (L.symm : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)) *
          LinearMap.det (L : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)) = 1 := by
        rw [← LinearMap.det_comp]
        have : (L.symm : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)).comp (L : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)) =
            LinearMap.id := by apply LinearMap.ext; intro x; simp
        rw [this, LinearMap.det_id]
      have h2 := congr_arg abs h1
      rw [abs_mul, hdetL, mul_one, abs_one] at h2
      exact h2
    change volume ((L.symm : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)) '' s) = volume s
    rw [himg, hdet_symm, ENNReal.ofReal_one, one_mul]
  unfold fourierPi
  rw [← hmp.integral_comp' (g := fun v =>
    Complex.exp (-2 * Real.pi * Complex.I * (∑ j : Fin d, (v j : ℂ) * (((B⁻¹)ᵀ.mulVec k) j : ℂ))) * G v)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  dsimp only
  have hLu : eL u = B.mulVec u := rfl
  rw [hLu]
  congr 1
  congr 1
  have hdot : ∑ j : Fin d, (B.mulVec u) j * ((B⁻¹)ᵀ.mulVec k) j = ∑ j : Fin d, u j * k j := by
    have h1 : dotProduct (B.mulVec u) ((B⁻¹)ᵀ.mulVec k) =
        dotProduct (B⁻¹.mulVec (B.mulVec u)) k := by
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul B hB_unit, Matrix.one_mulVec] at h1
    simpa [dotProduct] using h1
  have hdotC : (∑ j : Fin d, (u j : ℂ) * (k j : ℂ)) =
      ∑ j : Fin d, (((B.mulVec u) j : ℝ) : ℂ) * ((((B⁻¹)ᵀ.mulVec k) j : ℝ) : ℂ) := by
    have := congr_arg Complex.ofReal hdot.symm
    simpa [Complex.ofReal_sum, Complex.ofReal_mul] using this
  rw [hdotC]

/-- Smoothed 1D interval indicator `g_{a,b,h}(u) = (1_{[a, b]} * η_h)(u)`. -/
private noncomputable def smoothBox1D (a b h u : ℝ) : ℝ :=
  ∫ y : ℝ, (Set.Icc a b).indicator (fun _ => (1 : ℝ)) (u - y) * (h⁻¹ * mollifier (y / h))

private lemma smoothBox1D_continuous (a b h : ℝ) (hh : 0 < h) :
    Continuous (smoothBox1D a b h) := by
  have heq : ∀ u : ℝ, smoothBox1D a b h u =
      ∫ y in Set.Icc a b, h⁻¹ * mollifier ((u - y) / h) := by
    intro u
    unfold smoothBox1D
    have hshift := integral_sub_left_eq_self
      (f := fun y : ℝ => (Set.Icc a b).indicator (fun _ => (1 : ℝ)) y * (h⁻¹ * mollifier ((u - y) / h)))
      (μ := volume) u
    have h1 : (fun y : ℝ => (Set.Icc a b).indicator (fun _ => (1 : ℝ)) (u - y) * (h⁻¹ * mollifier (y / h))) =
        fun y : ℝ => (Set.Icc a b).indicator (fun _ => (1 : ℝ)) (u - y) * (h⁻¹ * mollifier ((u - (u - y)) / h)) := by
      ext y; ring_nf
    rw [h1, hshift]
    have hpt : ∀ y : ℝ, (Set.Icc a b).indicator (fun _ => (1 : ℝ)) y * (h⁻¹ * mollifier ((u - y) / h)) =
        (Set.Icc a b).indicator (fun y => h⁻¹ * mollifier ((u - y) / h)) y := by
      intro y; by_cases hy : y ∈ Set.Icc a b <;> simp [hy]
    simp_rw [hpt, integral_indicator measurableSet_Icc]
  have hcont : Continuous (fun u : ℝ => ∫ y in Set.Icc a b, h⁻¹ * mollifier ((u - y) / h)) := by
    refine continuous_of_dominated (bound := fun _ : ℝ => h⁻¹ * 2) ?_ ?_ ?_ ?_
    · intro u
      exact (continuous_const.mul (mollifier_continuous.comp
        ((continuous_const.sub continuous_id).div_const h))).aestronglyMeasurable
    · intro u
      filter_upwards with y
      rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr hh.le) (mollifier_nonneg _))]
      exact mul_le_mul_of_nonneg_left (mollifier_le_two _) (inv_nonneg.mpr hh.le)
    · exact integrableOn_const (by simp)
    · filter_upwards with y
      exact continuous_const.mul (mollifier_continuous.comp
        ((continuous_id.sub continuous_const).div_const h))
  simpa [funext heq] using hcont

private lemma smoothBox1D_hasCompactSupport (a b h : ℝ) (hh : 0 < h) :
    HasCompactSupport (smoothBox1D a b h) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := a - h) (b := b + h)) ?_
  intro u hu
  by_contra hnot
  apply hu
  unfold smoothBox1D
  refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun y => ?_)
  show (Set.Icc a b).indicator (fun _ => (1 : ℝ)) (u - y) * (h⁻¹ * mollifier (y / h)) = 0
  by_cases hy : h ≤ |y|
  · have hdiv : (1 : ℝ) ≤ |y / h| := by
      rw [abs_div, abs_of_pos hh, one_le_div hh]; exact hy
    rw [mollifier_eq_zero_of_abs_ge _ hdiv, mul_zero, mul_zero]
  · push Not at hy
    have hnotmem : u - y ∉ Set.Icc a b := by
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot ⊢
      have hy_abs := abs_lt.mp hy
      rcases hnot with h1 | h2
      · left; linarith
      · right; linarith
    simp [hnotmem]

private lemma smoothBox1D_le_one_and_sandwich (a b h : ℝ) (hh : 0 < h) (_hab : a ≤ b) :
    (∀ u : ℝ, u ∈ Set.Icc a b → 1 ≤ smoothBox1D (a - h) (b + h) h u) ∧
    (∀ u : ℝ, 0 ≤ smoothBox1D a b h u) ∧
    (∀ u : ℝ, a + h ≤ b - h → smoothBox1D (a + h) (b - h) h u ≤
      (Set.Icc a b).indicator (fun _ => (1 : ℝ)) u) := by
  have hint_moll : ∫ y : ℝ, h⁻¹ * mollifier (y / h) = 1 := by
    rw [integral_const_mul, Measure.integral_comp_div, abs_of_pos hh, smul_eq_mul,
      mollifier_integral, mul_one, inv_mul_cancel₀ hh.ne']
  have hint_moll_int : Integrable (fun y : ℝ => h⁻¹ * mollifier (y / h)) := by
    have h1 := mollifier_continuous.integrable_of_hasCompactSupport (μ := volume) mollifier_hasCompactSupport
    exact (h1.comp_div hh.ne').const_mul h⁻¹
  refine ⟨?_, ?_, ?_⟩
  · intro u hu
    unfold smoothBox1D
    calc (1 : ℝ) = ∫ y : ℝ, h⁻¹ * mollifier (y / h) := hint_moll.symm
      _ ≤ ∫ y : ℝ, (Set.Icc (a - h) (b + h)).indicator (fun _ => (1 : ℝ)) (u - y) *
            (h⁻¹ * mollifier (y / h)) := by
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun y =>
            mul_nonneg (inv_nonneg.mpr hh.le) (mollifier_nonneg _)) ?_ (Filter.Eventually.of_forall fun y => ?_)
          · refine Integrable.mono' hint_moll_int ?_ (Filter.Eventually.of_forall fun y => ?_)
            · exact (((measurable_const.indicator measurableSet_Icc).comp
                (measurable_const.sub measurable_id)).mul
                (measurable_const.mul (mollifier_continuous.measurable.comp
                  (measurable_id.div_const h)))).aestronglyMeasurable
            · by_cases hmem : u - y ∈ Set.Icc (a - h) (b + h)
              · simp only [hmem, Set.indicator_of_mem, one_mul, Real.norm_of_nonneg
                  (mul_nonneg (inv_nonneg.mpr hh.le) (mollifier_nonneg _))]
                exact le_rfl
              · rw [Set.indicator_of_notMem hmem, zero_mul, norm_zero]
                exact mul_nonneg (inv_nonneg.mpr hh.le) (mollifier_nonneg _)
          · show h⁻¹ * mollifier (y / h) ≤
                (Set.Icc (a - h) (b + h)).indicator (fun _ => (1 : ℝ)) (u - y) * (h⁻¹ * mollifier (y / h))
            by_cases hy : h ≤ |y|
            · have hdiv : (1 : ℝ) ≤ |y / h| := by
                rw [abs_div, abs_of_pos hh, one_le_div hh]; exact hy
              rw [mollifier_eq_zero_of_abs_ge _ hdiv, mul_zero, mul_zero]
            · push Not at hy
              have hmem : u - y ∈ Set.Icc (a - h) (b + h) := by
                have hy' := abs_lt.mp hy
                exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
              rw [Set.indicator_of_mem hmem, one_mul]
  · intro u
    unfold smoothBox1D
    refine integral_nonneg fun y => mul_nonneg ?_ (mul_nonneg (inv_nonneg.mpr hh.le) (mollifier_nonneg _))
    by_cases hmem : u - y ∈ Set.Icc a b <;> simp [hmem]
  · intro u _
    by_cases hu : u ∈ Set.Icc a b
    · simp only [hu, Set.indicator_of_mem]
      unfold smoothBox1D
      calc (∫ y : ℝ, (Set.Icc (a + h) (b - h)).indicator (fun _ => (1 : ℝ)) (u - y) *
              (h⁻¹ * mollifier (y / h)))
          ≤ ∫ y : ℝ, h⁻¹ * mollifier (y / h) := by
            refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun y => ?_) hint_moll_int
              (Filter.Eventually.of_forall fun y => ?_)
            · refine mul_nonneg ?_ (mul_nonneg (inv_nonneg.mpr hh.le) (mollifier_nonneg _))
              by_cases hmem : u - y ∈ Set.Icc (a + h) (b - h) <;> simp [hmem]
            · show (Set.Icc (a + h) (b - h)).indicator (fun _ => (1 : ℝ)) (u - y) *
                  (h⁻¹ * mollifier (y / h)) ≤ h⁻¹ * mollifier (y / h)
              by_cases hmem : u - y ∈ Set.Icc (a + h) (b - h)
              · rw [Set.indicator_of_mem hmem, one_mul]
              · rw [Set.indicator_of_notMem hmem, zero_mul]
                exact mul_nonneg (inv_nonneg.mpr hh.le) (mollifier_nonneg _)
        _ = 1 := hint_moll
    · rw [Set.indicator_of_notMem hu]
      unfold smoothBox1D
      have hzero : ∫ y : ℝ, (Set.Icc (a + h) (b - h)).indicator (fun _ => (1 : ℝ)) (u - y) *
          (h⁻¹ * mollifier (y / h)) = 0 := by
        refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun y => ?_)
        show (Set.Icc (a + h) (b - h)).indicator (fun _ => (1 : ℝ)) (u - y) *
            (h⁻¹ * mollifier (y / h)) = 0
        by_cases hy : h ≤ |y|
        · have hdiv : (1 : ℝ) ≤ |y / h| := by
            rw [abs_div, abs_of_pos hh, one_le_div hh]; exact hy
          rw [mollifier_eq_zero_of_abs_ge _ hdiv, mul_zero, mul_zero]
        · push Not at hy
          have hnot : u - y ∉ Set.Icc (a + h) (b - h) := by
            intro hmem
            apply hu
            have hy' := abs_lt.mp hy
            exact ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
          simp [hnot]
      rw [hzero]

private lemma fourier1D_smoothBox1D (a b h ξ : ℝ) (hh : 0 < h) :
    fourier1D (fun u => (smoothBox1D a b h u : ℂ)) ξ =
      fourier1D (fun x => ((Set.Icc a b).indicator (fun _ => (1 : ℝ)) x : ℂ)) ξ *
      fourier1D (fun u => (mollifier u : ℂ)) (h * ξ) := by
  let f := (Set.Icc a b).indicator (fun _ : ℝ => (1 : ℝ))
  let g := fun y : ℝ => h⁻¹ * mollifier (y / h)
  have hf_meas : Measurable f := measurable_const.indicator measurableSet_Icc
  have hf_int : Integrable f := (integrableOn_const (by simp)).integrable_indicator measurableSet_Icc
  have hf_bdd : ∀ x, |f x| ≤ 1 := fun x => by by_cases hx : x ∈ Set.Icc a b <;> simp [f, hx]
  have hg_meas : Measurable g :=
    measurable_const.mul (mollifier_continuous.measurable.comp (measurable_id.div_const h))
  have hg_int : Integrable g :=
    ((mollifier_continuous.integrable_of_hasCompactSupport (μ := volume)
      mollifier_hasCompactSupport).comp_div hh.ne').const_mul h⁻¹
  have hconv := fourier1D_conv_eq_mul f g 1 hf_int hg_int hf_meas hg_meas hf_bdd ξ
  have hg_fourier : fourier1D (fun y => (g y : ℂ)) ξ =
      fourier1D (fun u => (mollifier u : ℂ)) (h * ξ) := by
    unfold fourier1D
    have hcomp := Measure.integral_comp_div
      (g := fun u : ℝ => Complex.exp (-2 * Real.pi * Complex.I * ((u : ℂ) * ((h * ξ : ℝ) : ℂ))) *
        (mollifier u : ℂ)) h
    have hpt : ∀ y : ℝ,
        Complex.exp (-2 * Real.pi * Complex.I * ((y : ℂ) * (ξ : ℂ))) * ((h⁻¹ * mollifier (y / h) : ℝ) : ℂ) =
        (h⁻¹ : ℝ) • (Complex.exp (-2 * Real.pi * Complex.I * (((y / h : ℝ) : ℂ) * ((h * ξ : ℝ) : ℂ))) *
          (mollifier (y / h) : ℂ)) := by
      intro y
      rw [Complex.real_smul, Complex.ofReal_mul]
      have harg : ((y / h : ℝ) : ℂ) * ((h * ξ : ℝ) : ℂ) = (y : ℂ) * (ξ : ℂ) := by
        push_cast; field_simp [hh.ne']
      rw [harg]; ring
    simp_rw [g, hpt, integral_smul, hcomp, abs_of_pos hh, smul_smul, inv_mul_cancel₀ hh.ne', one_smul]
  rw [hg_fourier] at hconv
  have hpt_ind : (fun x : ℝ => (f x : ℂ)) =
      fun x => (Set.Icc a b).indicator (fun _ => ((1 : ℝ) : ℂ)) x := by
    ext x; by_cases hx : x ∈ Set.Icc a b <;> simp [f, hx]
  rw [hpt_ind] at hconv
  exact hconv

/-- Helper: convergence of `∑' r : ℕ, (1 / 8 : ℝ) ^ (r + 1) * (r + 1 : ℝ) ^ k`. -/
private lemma summable_eighth_mul_pow (k : ℕ) :
    Summable (fun r : ℕ => ((1 / 8 : ℝ) ^ (r + 1)) * ((r + 1 : ℝ) ^ k)) := by
  have h1 : Summable (fun n : ℕ => ((n : ℝ) ^ k) * (1 / 8 : ℝ) ^ n) :=
    summable_pow_mul_geometric_of_norm_lt_one k (r := (1 / 8 : ℝ)) (by norm_num)
  have h3 := h1.comp_injective Nat.succ_injective
  refine h3.congr fun r => ?_
  simp only [Function.comp_apply, Nat.cast_succ, mul_comm]

set_option maxHeartbeats 600000 in
/-- Core smoothed-box discrepancy estimate (eqs. 5.7--5.10) for any box with sides in `[0, 2T]`. -/
private lemma smooth_box_discrepancy_bound (d : ℕ) (Γ : UnitLattice d) (cΓ : ℝ)
    (hd : 2 ≤ d) (hcΓ : 0 < cΓ)
    (hfloor : ∀ n : Fin d → ℤ, n ≠ 0 → cΓ ≤ ∏ j : Fin d, |(Γ.dual.point n) j|) :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ (T : ℝ) (a b : Fin d → ℝ),
        2 ≤ T → (∀ j : Fin d, 0 ≤ b j - a j ∧ b j - a j ≤ 2 * T) →
        let h : ℝ := (T ^ d)⁻¹
        |(∑' n : Fin d → ℤ, ∏ j : Fin d, smoothBox1D (a j) (b j) h ((Γ.point n) j)) -
          ∏ j : Fin d, (b j - a j)| ≤
          C₀ * (Real.log (2 * T)) ^ d := by
  -- Construct pure `d, cΓ`-dependent constant
  let tailSum : ℝ := ∑' r : ℕ, ((1 / 8 : ℝ) ^ (r + 1)) * ((r + 1 : ℝ) ^ (d - 1))
  have htail_nonneg : 0 ≤ tailSum := tsum_nonneg fun r => by positivity
  let α_d : ℝ := ((d + 1 : ℝ) / Real.log 2 + 2)
  have hα_pos : 0 < α_d := by positivity
  let baseC : ℝ := (3 * (4 : ℝ) ^ d * 16 / cΓ) * (1 + 8 * (d : ℝ) * (2 : ℝ) ^ (d - 1) * tailSum)
  let C₀ : ℝ := baseC * α_d ^ d + 1
  have hC₀_pos : 0 < C₀ := by positivity
  refine ⟨C₀, hC₀_pos, ?_⟩
  intro T a b hT hside
  have hT_pos : 0 < T := by linarith
  let h : ℝ := (T ^ d)⁻¹
  have hh_pos : 0 < h := inv_pos.mpr (pow_pos hT_pos d)
  let G : (Fin d → ℝ) → ℂ := fun v => ∏ j : Fin d, (smoothBox1D (a j) (b j) h (v j) : ℂ)
  have hG_cont : Continuous G :=
    continuous_finsetProd _ fun j _ =>
      Complex.continuous_ofReal.comp ((smoothBox1D_continuous (a j) (b j) h hh_pos).comp
        (continuous_apply j))
  have hG_supp : HasCompactSupport G := by
    have hcomp : IsCompact (Set.univ.pi fun j : Fin d => Set.Icc (a j - h) (b j + h)) :=
      isCompact_univ_pi fun _ => isCompact_Icc
    refine HasCompactSupport.of_support_subset_isCompact hcomp ?_
    intro v hv
    simp only [Set.mem_univ_pi]
    intro j
    by_contra hnot
    apply hv
    simp only [G]
    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    have h0 : smoothBox1D (a j) (b j) h (v j) = 0 := by
      by_contra hne
      have := (smoothBox1D_hasCompactSupport (a j) (b j) h hh_pos)
      -- Use direct support check
      have hsupp : Function.support (smoothBox1D (a j) (b j) h) ⊆ Set.Icc (a j - h) (b j + h) := by
        intro u hu
        by_contra hnotu
        apply hu
        unfold smoothBox1D
        refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun y => ?_)
        show (Set.Icc (a j) (b j)).indicator (fun _ => (1 : ℝ)) (u - y) *
            (h⁻¹ * mollifier (y / h)) = 0
        by_cases hy : h ≤ |y|
        · have hdiv : (1 : ℝ) ≤ |y / h| := by
            rw [abs_div, abs_of_pos hh_pos, one_le_div hh_pos]; exact hy
          rw [mollifier_eq_zero_of_abs_ge _ hdiv, mul_zero, mul_zero]
        · push Not at hy
          have hnotmem : u - y ∉ Set.Icc (a j) (b j) := by
            rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnotu ⊢
            have hy_abs := abs_lt.mp hy
            rcases hnotu with h1 | h2
            · left; linarith
            · right; linarith
          simp [hnotmem]
      exact hnot (hsupp hne)
    simp [h0]
  -- Fourier transform of `G` at `k : Fin d → ℝ`
  have hG_fourier : ∀ k : Fin d → ℝ,
      fourierPi G k = ∏ j : Fin d,
        (fourier1D (fun x => ((Set.Icc (a j) (b j)).indicator (fun _ => (1 : ℝ)) x : ℂ)) (k j) *
         fourier1D (fun u => (mollifier u : ℂ)) (h * k j)) := by
    intro k
    rw [fourierPi_prod d (fun j u => (smoothBox1D (a j) (b j) h u : ℂ))
      (fun j => Complex.continuous_ofReal.comp (smoothBox1D_continuous (a j) (b j) h hh_pos))
      (fun j => (smoothBox1D_hasCompactSupport (a j) (b j) h hh_pos).comp_left Complex.ofReal_zero) k]
    refine Finset.prod_congr rfl fun j _ => fourier1D_smoothBox1D (a j) (b j) h (k j) hh_pos
  have hG_fourier_zero : fourierPi G 0 = ((∏ j : Fin d, (b j - a j) : ℝ) : ℂ) := by
    rw [hG_fourier, Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp only [Pi.zero_apply, mul_zero, fourier1D_mollifier_zero, mul_one]
    unfold fourier1D
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul]
    have h1 : (∫ x : ℝ, (Set.Icc (a j) (b j)).indicator (fun _ : ℝ => ((1 : ℝ) : ℂ)) x) =
        ((b j - a j : ℝ) : ℂ) := by
      rw [integral_indicator measurableSet_Icc, setIntegral_const, Complex.real_smul,
        Real.volume_real_Icc, max_eq_left (hside j).1, Complex.ofReal_one, mul_one]
    have hpt_ind : (fun x : ℝ => ((Set.Icc (a j) (b j)).indicator (fun _ : ℝ => (1 : ℝ)) x : ℂ)) =
        fun x => (Set.Icc (a j) (b j)).indicator (fun _ : ℝ => ((1 : ℝ) : ℂ)) x := by
      ext x; by_cases hx : x ∈ Set.Icc (a j) (b j) <;> simp [hx]
    rw [hpt_ind]
    exact h1
  -- Dyadic shell decomposition of nonzero dual points
  let dyad : ℕ → ℝ := fun m => (2 : ℝ) ^ m / T
  have hdyad_pos : ∀ m : ℕ, 0 < dyad m := fun m => div_pos (pow_pos (by norm_num) m) hT_pos
  let inShell1D : ℕ → ℝ → Prop := fun m u =>
    if m = 0 then |u| ≤ dyad 0 else dyad (m - 1) < |u| ∧ |u| ≤ dyad m
  have hshell_exists : ∀ u : ℝ, ∃ m : ℕ, inShell1D m u := by
    intro u
    by_cases h0 : |u| ≤ dyad 0
    · exact ⟨0, by simp [inShell1D, h0]⟩
    · push Not at h0
      have hgt1 : 1 < T * |u| := by
        dsimp [dyad] at h0; rw [pow_zero, div_lt_iff₀ hT_pos] at h0; linarith
      let m := Nat.clog 2 (Nat.ceil (T * |u|))
      have hm_pos : 0 < m := by
        have hceil_gt1 : 1 < Nat.ceil (T * |u|) := by
          rw [Nat.lt_ceil]; simpa using hgt1
        exact Nat.clog_pos (by norm_num) hceil_gt1
      refine ⟨m, ?_⟩
      simp only [inShell1D, hm_pos.ne', ↓reduceIte]
      have hupper : T * |u| ≤ (2 : ℝ) ^ m := by
        calc T * |u| ≤ (Nat.ceil (T * |u|) : ℝ) := Nat.le_ceil _
          _ ≤ ((2 ^ m : ℕ) : ℝ) := by exact_mod_cast (Nat.le_pow_clog (by norm_num) _)
          _ = (2 : ℝ) ^ m := by norm_cast
      have hlower : (2 : ℝ) ^ (m - 1) < T * |u| := by
        have hlt_ceil : 2 ^ (m - 1) < Nat.ceil (T * |u|) :=
          Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) (x := Nat.ceil (T * |u|))
            (by rw [Nat.lt_ceil]; simpa using hgt1)
        have hle_nat : 2 ^ (m - 1) + 1 ≤ Nat.ceil (T * |u|) := hlt_ceil
        have hnot_le : ¬ (T * |u| ≤ (2 ^ (m - 1) : ℕ)) := by
          intro hle
          have := Nat.ceil_le.mpr hle
          omega
        push Not at hnot_le
        simpa using hnot_le
      constructor
      · dsimp [dyad]; rwa [div_lt_iff₀ hT_pos, mul_comm]
      · dsimp [dyad]; rwa [le_div_iff₀ hT_pos, mul_comm]
  let shellIdx1D : ℝ → ℕ := fun u => Classical.choose (hshell_exists u)
  have hshellIdx1D : ∀ u : ℝ, inShell1D (shellIdx1D u) u := fun u =>
    Classical.choose_spec (hshell_exists u)
  let shellIdx : (Fin d → ℤ) → (Fin d → ℕ) := fun n j => shellIdx1D ((Γ.dual.point n) j)
  -- Bound on each term in cell `m : Fin d → ℕ`
  have hbox_bound : ∀ (n : Fin d → ℤ) (j : Fin d),
      ‖fourier1D (fun x => ((Set.Icc (a j) (b j)).indicator (fun _ => (1 : ℝ)) x : ℂ))
          ((Γ.dual.point n) j)‖ ≤ 2 / dyad (shellIdx n j) := by
    intro n j
    have hs := hshellIdx1D ((Γ.dual.point n) j)
    have hfb := fourier_indicator_Icc_bound (a j) (b j) ((Γ.dual.point n) j)
      (by linarith [(hside j).1])
    by_cases hm0 : shellIdx n j = 0
    · rw [hm0]
      dsimp [dyad]
      rw [pow_zero, div_div_eq_mul_div, div_one]
      exact hfb.1.trans (hside j).2
    · have hs' : dyad (shellIdx n j - 1) < |(Γ.dual.point n) j| ∧
          |(Γ.dual.point n) j| ≤ dyad (shellIdx n j) := by
        simpa [inShell1D, shellIdx, hm0] using hs
      have hkne : (Γ.dual.point n) j ≠ 0 := by
        intro h0; rw [h0, abs_zero] at hs'; linarith [hdyad_pos (shellIdx n j - 1), hs'.1]
      have hgt : dyad (shellIdx n j) / 2 < |(Γ.dual.point n) j| := by
        have hpow : dyad (shellIdx n j) / 2 = dyad (shellIdx n j - 1) := by
          dsimp [dyad]
          have hsub : (2 : ℝ) ^ (shellIdx n j) = (2 : ℝ) ^ (shellIdx n j - 1) * 2 := by
            rw [← pow_succ, show shellIdx n j - 1 + 1 = shellIdx n j by omega]
          rw [hsub]; ring
        linarith [hs'.1]
      have hpi1 : (1 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
      calc ‖fourier1D (fun x => ((Set.Icc (a j) (b j)).indicator (fun _ => (1 : ℝ)) x : ℂ))
              ((Γ.dual.point n) j)‖
          ≤ (Real.pi * |(Γ.dual.point n) j|)⁻¹ := hfb.2 hkne
        _ ≤ (1 * (dyad (shellIdx n j) / 2))⁻¹ := by
            refine inv_anti₀ (by positivity) ?_
            nlinarith [abs_nonneg ((Γ.dual.point n) j)]
        _ = 2 / dyad (shellIdx n j) := by field_simp [(hdyad_pos _).ne']
  -- Cardinality bound on each shell `S m = {n ≠ 0 | shellIdx n = m}`
  let S : (Fin d → ℕ) → Set (Fin d → ℤ) := fun m => { n : Fin d → ℤ | n ≠ 0 ∧ shellIdx n = m }
  have hS_bound : ∀ m : Fin d → ℕ,
      (S m).Finite ∧ ((S m).ncard : ℝ) ≤ (3 * (2 : ℝ) ^ d / cΓ) * ∏ j : Fin d, dyad (m j) := by
    intro m
    by_cases hprod : ∏ j : Fin d, dyad (m j) < cΓ
    · have hempty : S m = ∅ := by
        ext n; simp only [S, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        intro hn hm_eq
        have hfl := hfloor n hn
        have hle : ∏ j : Fin d, |(Γ.dual.point n) j| ≤ ∏ j : Fin d, dyad (m j) := by
          refine Finset.prod_le_prod₀ (fun j _ => abs_nonneg _) fun j _ => ?_
          have hs := hshellIdx1D ((Γ.dual.point n) j)
          have hmj : shellIdx1D ((Γ.dual.point n) j) = m j := congr_fun hm_eq j
          rw [hmj] at hs
          by_cases h0 : m j = 0 <;> simp only [inShell1D, h0, ↓reduceIte] at hs
          · rw [h0]; exact hs
          · exact hs.2
        linarith
      rw [hempty]
      refine ⟨Set.finite_empty, ?_⟩
      simp only [Set.ncard_empty, Nat.cast_zero]
      exact mul_nonneg (by positivity) (Finset.prod_nonneg fun j _ => (hdyad_pos _).le)
    · push Not at hprod
      let Nm : ℕ := Nat.floor (2 * cΓ⁻¹ * ∏ j : Fin d, dyad (m j)) + 1
      have hNm_pos : 0 < Nm := Nat.succ_pos _
      let j0 : Fin d := ⟨0, by omega⟩
      let enc : (Fin d → ℤ) → (Fin d → Bool) × Fin Nm := fun n =>
        (fun j => decide (0 ≤ (Γ.dual.point n) j),
         ⟨min (Nm - 1) (Nat.floor (|(Γ.dual.point n) j0| * (Nm : ℝ) / dyad (m j0))),
          by omega⟩)
      have henc_inj : Set.InjOn enc (S m) := by
        intro n₁ hn₁ n₂ hn₂ heq
        have hsign : ∀ j : Fin d, decide (0 ≤ (Γ.dual.point n₁) j) = decide (0 ≤ (Γ.dual.point n₂) j) :=
          fun j => congr_fun (congr_arg Prod.fst heq) j
        have hslab : min (Nm - 1) (Nat.floor (|(Γ.dual.point n₁) j0| * (Nm : ℝ) / dyad (m j0))) =
            min (Nm - 1) (Nat.floor (|(Γ.dual.point n₂) j0| * (Nm : ℝ) / dyad (m j0))) :=
          congr_arg Fin.val (congr_arg Prod.snd heq)
        have hle_m : ∀ (n : Fin d → ℤ), n ∈ S m → ∀ j : Fin d, |(Γ.dual.point n) j| ≤ dyad (m j) := by
          intro n hn j
          have hs := hshellIdx1D ((Γ.dual.point n) j)
          have hmj : shellIdx1D ((Γ.dual.point n) j) = m j := congr_fun hn.2 j
          rw [hmj] at hs
          by_cases h0 : m j = 0 <;> simp only [inShell1D, h0, ↓reduceIte] at hs
          · rw [h0]; exact hs
          · exact hs.2
        have hdiff_same_sign : ∀ j : Fin d,
            |(Γ.dual.point (n₁ - n₂)) j| = |(|(Γ.dual.point n₁) j| - |(Γ.dual.point n₂) j|)| := by
          intro j
          have hsub : (Γ.dual.point (n₁ - n₂)) j = (Γ.dual.point n₁) j - (Γ.dual.point n₂) j := by
            simp [UnitLattice.point, Matrix.mulVec, dotProduct, ← Finset.sum_sub_distrib, mul_sub]
          rw [hsub]
          by_cases h1 : 0 ≤ (Γ.dual.point n₁) j
          · have h2 : 0 ≤ (Γ.dual.point n₂) j := by
              have := hsign j; simp [h1] at this; exact this
            rw [abs_of_nonneg h1, abs_of_nonneg h2]
          · have h2 : ¬ 0 ≤ (Γ.dual.point n₂) j := by
              have := hsign j; simp [h1] at this; exact not_le.mpr this
            push Not at h1 h2
            rw [abs_of_neg h1, abs_of_neg h2]
            have : (Γ.dual.point n₁) j - (Γ.dual.point n₂) j =
                -(-(Γ.dual.point n₁) j - -(Γ.dual.point n₂) j) := by ring
            rw [this, abs_neg]
        have hdiff_j : ∀ j : Fin d, |(Γ.dual.point (n₁ - n₂)) j| ≤ dyad (m j) := by
          intro j
          rw [hdiff_same_sign j]
          have h1 := hle_m n₁ hn₁ j
          have h2 := hle_m n₂ hn₂ j
          rw [abs_le]; constructor <;> linarith [abs_nonneg ((Γ.dual.point n₁) j),
            abs_nonneg ((Γ.dual.point n₂) j)]
        have hdiff_j0 : |(Γ.dual.point (n₁ - n₂)) j0| ≤ dyad (m j0) / (Nm : ℝ) := by
          rw [hdiff_same_sign j0]
          let t₁ := |(Γ.dual.point n₁) j0| * (Nm : ℝ) / dyad (m j0)
          let t₂ := |(Γ.dual.point n₂) j0| * (Nm : ℝ) / dyad (m j0)
          have ht₁_le : t₁ ≤ (Nm : ℝ) := by
            dsimp [t₁]; rw [div_le_iff₀ (hdyad_pos _), mul_comm (Nm : ℝ)]
            exact mul_le_mul_of_nonneg_right (hle_m n₁ hn₁ j0) (Nat.cast_nonneg _)
          have ht₂_le : t₂ ≤ (Nm : ℝ) := by
            dsimp [t₂]; rw [div_le_iff₀ (hdyad_pos _), mul_comm (Nm : ℝ)]
            exact mul_le_mul_of_nonneg_right (hle_m n₂ hn₂ j0) (Nat.cast_nonneg _)
          have ht₁_nn : 0 ≤ t₁ := by positivity
          have ht₂_nn : 0 ≤ t₂ := by positivity
          -- `|t₁ - t₂| ≤ 1` since `min (Nm - 1) ⌊t₁⌋ = min (Nm - 1) ⌊t₂⌋` and `0 ≤ t₁, t₂ ≤ Nm`
          have hdiff_t : |t₁ - t₂| ≤ 1 := by
            let q := min (Nm - 1) (Nat.floor t₁)
            have hq₁ : (q : ℝ) ≤ t₁ ∧ t₁ ≤ (q : ℝ) + 1 := by
              by_cases hlt : Nat.floor t₁ ≤ Nm - 1
              · have hqe : q = Nat.floor t₁ := min_eq_right hlt
                rw [hqe]
                exact ⟨Nat.floor_le ht₁_nn, (Nat.lt_floor_add_one t₁).le⟩
              · push Not at hlt
                have hqe : q = Nm - 1 := min_eq_left hlt.le
                rw [hqe]
                have hge : (Nm - 1 : ℕ) ≤ Nat.floor t₁ := by omega
                have h1 : ((Nm - 1 : ℕ) : ℝ) ≤ t₁ :=
                  (Nat.cast_le.mpr hge).trans (Nat.floor_le ht₁_nn)
                have h2 : ((Nm - 1 : ℕ) : ℝ) + 1 = (Nm : ℝ) := by
                  have : (Nm - 1) + 1 = Nm := by omega
                  exact_mod_cast this
                exact ⟨h1, by linarith⟩
            have hq₂ : (q : ℝ) ≤ t₂ ∧ t₂ ≤ (q : ℝ) + 1 := by
              have hqe : q = min (Nm - 1) (Nat.floor t₂) := hslab
              by_cases hlt : Nat.floor t₂ ≤ Nm - 1
              · have hq2 : q = Nat.floor t₂ := hqe.trans (min_eq_right hlt)
                rw [hq2]
                exact ⟨Nat.floor_le ht₂_nn, (Nat.lt_floor_add_one t₂).le⟩
              · push Not at hlt
                have hq2 : q = Nm - 1 := hqe.trans (min_eq_left hlt.le)
                rw [hq2]
                have hge : (Nm - 1 : ℕ) ≤ Nat.floor t₂ := by omega
                have h1 : ((Nm - 1 : ℕ) : ℝ) ≤ t₂ :=
                  (Nat.cast_le.mpr hge).trans (Nat.floor_le ht₂_nn)
                have h2 : ((Nm - 1 : ℕ) : ℝ) + 1 = (Nm : ℝ) := by
                  have : (Nm - 1) + 1 = Nm := by omega
                  exact_mod_cast this
                exact ⟨h1, by linarith⟩
            rw [abs_le]; constructor <;> linarith
          have hscale : |t₁ - t₂| = |(|(Γ.dual.point n₁) j0| - |(Γ.dual.point n₂) j0|)| *
              ((Nm : ℝ) / dyad (m j0)) := by
            dsimp [t₁, t₂]
            rw [← sub_div, ← sub_mul, abs_div, abs_mul,
              abs_of_pos (by exact_mod_cast hNm_pos : (0 : ℝ) < Nm),
              abs_of_pos (hdyad_pos (m j0)), mul_div_assoc]
          rw [hscale] at hdiff_t
          rw [le_div_iff₀ (by exact_mod_cast hNm_pos : (0 : ℝ) < Nm)]
          have h3 : |(|(Γ.dual.point n₁) j0| - |(Γ.dual.point n₂) j0|)| * (Nm : ℝ) ≤ dyad (m j0) := by
            rw [← mul_div_assoc] at hdiff_t
            have h4 := (div_le_iff₀ (hdyad_pos (m j0))).mp hdiff_t
            linarith
          linarith
        -- Now product over `j` is `< cΓ`, forcing `n₁ - n₂ = 0`
        have hprod_lt : ∏ j : Fin d, |(Γ.dual.point (n₁ - n₂)) j| < cΓ := by
          have hle1 : ∏ j : Fin d, |(Γ.dual.point (n₁ - n₂)) j| ≤
              (∏ j : Fin d, dyad (m j)) / (Nm : ℝ) := by
            rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j0),
              ← Finset.mul_prod_erase _ (fun j => dyad (m j)) (Finset.mem_univ j0)]
            have hrest : ∏ j ∈ Finset.univ.erase j0, |(Γ.dual.point (n₁ - n₂)) j| ≤
                ∏ j ∈ Finset.univ.erase j0, dyad (m j) :=
              Finset.prod_le_prod₀ (fun j _ => abs_nonneg _) fun j _ => hdiff_j j
            calc |(Γ.dual.point (n₁ - n₂)) j0| *
                  ∏ j ∈ Finset.univ.erase j0, |(Γ.dual.point (n₁ - n₂)) j|
                ≤ (dyad (m j0) / (Nm : ℝ)) * ∏ j ∈ Finset.univ.erase j0, dyad (m j) := by
                  exact mul_le_mul hdiff_j0 hrest
                    (Finset.prod_nonneg fun _ _ => abs_nonneg _) (by positivity)
              _ = (dyad (m j0) * ∏ j ∈ Finset.univ.erase j0, dyad (m j)) / (Nm : ℝ) := by ring
          have hNm_gt : 2 * cΓ⁻¹ * (∏ j : Fin d, dyad (m j)) < (Nm : ℝ) := by
            dsimp [Nm]; push_cast; exact Nat.lt_floor_add_one _
          have hdiv_lt : (∏ j : Fin d, dyad (m j)) / (Nm : ℝ) < cΓ / 2 := by
            rw [div_lt_iff₀ (by exact_mod_cast hNm_pos : (0 : ℝ) < Nm)]
            have hpos : 0 < cΓ := hcΓ
            have hmul := mul_lt_mul_of_pos_left hNm_gt (half_pos hpos)
            have hsimp : cΓ / 2 * (2 * cΓ⁻¹ * ∏ j : Fin d, dyad (m j)) =
                ∏ j : Fin d, dyad (m j) := by field_simp [hcΓ.ne']
            linarith
          linarith
        by_contra hne
        have hsub_ne : n₁ - n₂ ≠ 0 := sub_ne_zero.mpr hne
        linarith [hfloor (n₁ - n₂) hsub_ne]
      have hfin : (S m).Finite := by
        let f : S m → (Fin d → Bool) × Fin Nm := fun x => enc x.1
        have hf_inj : Function.Injective f := fun x y hxy => Subtype.ext (henc_inj x.2 y.2 hxy)
        have : Finite (S m) := Finite.of_injective f hf_inj
        exact Set.toFinite (S m)
      refine ⟨hfin, ?_⟩
      have hcard_le : (S m).ncard ≤ Fintype.card ((Fin d → Bool) × Fin Nm) := by
        let f : S m → (Fin d → Bool) × Fin Nm := fun x => enc x.1
        have hf_inj : Function.Injective f := fun x y hxy => Subtype.ext (henc_inj x.2 y.2 hxy)
        have : Finite (S m) := Finite.of_injective f hf_inj
        rw [Set.ncard_def]
        exact (Nat.card_le_card_of_injective f hf_inj).trans (by rw [Nat.card_eq_fintype_card])
      have hcard_fintype : Fintype.card ((Fin d → Bool) × Fin Nm) = 2 ^ d * Nm := by
        simp [Fintype.card_prod, Fintype.card_pi, Fintype.card_bool, Fintype.card_fin]
      have hNm_le : (Nm : ℝ) ≤ 3 * cΓ⁻¹ * ∏ j : Fin d, dyad (m j) := by
        have hfl_le : (Nat.floor (2 * cΓ⁻¹ * ∏ j : Fin d, dyad (m j)) : ℝ) ≤
            2 * cΓ⁻¹ * ∏ j : Fin d, dyad (m j) :=
          Nat.floor_le (by positivity)
        have h1_le : (1 : ℝ) ≤ cΓ⁻¹ * ∏ j : Fin d, dyad (m j) := by
          rw [← div_eq_inv_mul, one_le_div hcΓ]; exact hprod
        dsimp [Nm]; push_cast; linarith
      calc ((S m).ncard : ℝ) ≤ ((2 ^ d * Nm : ℕ) : ℝ) := by
            exact_mod_cast hcard_fintype ▸ hcard_le
        _ = (2 : ℝ) ^ d * (Nm : ℝ) := by push_cast; ring
        _ ≤ (2 : ℝ) ^ d * (3 * cΓ⁻¹ * ∏ j : Fin d, dyad (m j)) := by gcongr
        _ = (3 * (2 : ℝ) ^ d / cΓ) * ∏ j : Fin d, dyad (m j) := by ring
  -- Bound the sum over each shell `S m`
  let M₀ : ℕ := Nat.ceil ((d + 1 : ℝ) * Real.log T / Real.log 2)
  have hM₀_pow : T / h ≤ (2 : ℝ) ^ M₀ := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h1 : (d + 1 : ℝ) * Real.log T ≤ (M₀ : ℝ) * Real.log 2 := by
      have := Nat.le_ceil ((d + 1 : ℝ) * Real.log T / Real.log 2)
      rwa [div_le_iff₀ hlog2] at this
    have h2 : Real.exp ((d + 1 : ℝ) * Real.log T) ≤ Real.exp ((M₀ : ℝ) * Real.log 2) :=
      Real.exp_le_exp.mpr h1
    have hlhs : Real.exp ((d + 1 : ℝ) * Real.log T) = T / h := by
      dsimp [h]
      rw [div_inv_eq_mul, ← pow_succ', ← Real.rpow_natCast, Real.rpow_def_of_pos hT_pos]
      push_cast; ring_nf
    have hrhs : Real.exp ((M₀ : ℝ) * Real.log 2) = (2 : ℝ) ^ M₀ := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      ring_nf
    linarith
  let shellWeight : (Fin d → ℕ) → ℝ := fun m =>
    if ∀ j, m j ≤ M₀ then (3 * (4 : ℝ) ^ d * 16 / cΓ)
    else
      let r := (Finset.univ.sup m) - M₀
      (3 * (4 : ℝ) ^ d * 16 / cΓ) * (8 * (1 / 8 : ℝ) ^ r)
  have hterm_in_shell : ∀ (m : Fin d → ℕ) (n : Fin d → ℤ), n ∈ S m →
      ‖fourierPi G (Γ.dual.point n)‖ ≤
        (16 * (2 : ℝ) ^ d * (∏ j : Fin d, dyad (m j))⁻¹) *
        (if ∀ j, m j ≤ M₀ then 1 else 8 * (1 / 8 : ℝ) ^ ((Finset.univ.sup m) - M₀)) := by
    intro m n hn
    rw [hG_fourier, norm_prod]
    simp_rw [norm_mul]
    rw [Finset.prod_mul_distrib]
    have hbox_prod :
        ∏ j : Fin d, ‖fourier1D (fun x => ((Set.Icc (a j) (b j)).indicator (fun _ => (1 : ℝ)) x : ℂ))
            ((Γ.dual.point n) j)‖ ≤ (2 : ℝ) ^ d * (∏ j : Fin d, dyad (m j))⁻¹ := by
      calc ∏ j : Fin d, _ ≤ ∏ j : Fin d, (2 / dyad (m j)) := by
            refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ => ?_
            have hmj : shellIdx n j = m j := congr_fun hn.2 j
            rw [← hmj]; exact hbox_bound n j
        _ = (2 : ℝ) ^ d * (∏ j : Fin d, dyad (m j))⁻¹ := by
            simp_rw [div_eq_mul_inv]
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
              Finset.prod_inv_distrib]
    have hmoll_prod :
        ∏ j : Fin d, ‖fourier1D (fun u => (mollifier u : ℂ)) (h * (Γ.dual.point n) j)‖ ≤
          16 * (if ∀ j, m j ≤ M₀ then 1 else 8 * (1 / 8 : ℝ) ^ ((Finset.univ.sup m) - M₀)) := by
      by_cases hall : ∀ j, m j ≤ M₀
      · have hite : (if ∀ j, m j ≤ M₀ then (1 : ℝ) else 8 * (1 / 8 : ℝ) ^ (Finset.univ.sup m - M₀)) = 1 :=
          ite_eq_left_iff.mpr fun h => absurd hall h
        rw [hite, mul_one]
        calc ∏ j : Fin d, ‖fourier1D (fun u => (mollifier u : ℂ)) (h * (Γ.dual.point n) j)‖
            ≤ ∏ _j : Fin d, (1 : ℝ) := Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
              fun j _ => (fourier1D_mollifier_bound _).1
          _ = 1 := by simp
          _ ≤ 16 := by norm_num
      · simp only [hall, ↓reduceIte]
        have hne_univ : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
        rcases Finset.exists_mem_eq_sup Finset.univ hne_univ m with ⟨jmax, -, hjmax⟩
        have hsup_gt : M₀ < Finset.univ.sup m := by
          push Not at hall
          rcases hall with ⟨j, hj⟩
          exact lt_of_lt_of_le hj (Finset.le_sup (f := m) (Finset.mem_univ j))
        have hm_jmax_gt : M₀ < m jmax := by omega
        let r : ℕ := Finset.univ.sup m - M₀
        have hr_pos : 0 < r := by omega
        have hm_jmax_eq : m jmax = M₀ + r := by omega
        have hs := hshellIdx1D ((Γ.dual.point n) jmax)
        have hmj : shellIdx1D ((Γ.dual.point n) jmax) = m jmax := congr_fun hn.2 jmax
        rw [hmj] at hs
        have hm_ne0 : m jmax ≠ 0 := by omega
        simp only [inShell1D, hm_ne0, ↓reduceIte] at hs
        have hhk : (2 : ℝ) ^ (r - 1) ≤ |h * (Γ.dual.point n) jmax| := by
          rw [abs_mul, abs_of_pos hh_pos]
          have h1 : dyad (m jmax - 1) < |(Γ.dual.point n) jmax| := hs.1
          have hsub : m jmax - 1 = M₀ + (r - 1) := by omega
          rw [hsub] at h1
          dsimp [dyad] at h1
          have h2 : (2 : ℝ) ^ (r - 1) ≤ h * ((2 : ℝ) ^ (M₀ + (r - 1)) / T) := by
            rw [pow_add]
            have hT_ne : T ≠ 0 := hT_pos.ne'
            have h3 : 1 ≤ h * ((2 : ℝ) ^ M₀ / T) := by
              have := div_le_div_of_nonneg_right hM₀_pow hT_pos.le
              rw [div_div_cancel_left' hT_ne] at this
              have := mul_le_mul_of_nonneg_left this hh_pos.le
              rwa [mul_inv_cancel₀ hh_pos.ne'] at this
            calc (2 : ℝ) ^ (r - 1) = 1 * (2 : ℝ) ^ (r - 1) := (one_mul _).symm
              _ ≤ (h * ((2 : ℝ) ^ M₀ / T)) * (2 : ℝ) ^ (r - 1) := by gcongr
              _ = h * ((2 : ℝ) ^ M₀ * (2 : ℝ) ^ (r - 1) / T) := by ring
          linarith [mul_lt_mul_of_pos_left h1 hh_pos]
        have hpow_le : (1 + |h * (Γ.dual.point n) jmax|) ^ (-(3 : ℝ)) ≤ 8 * (1 / 8 : ℝ) ^ r := by
          have hpos1 : 0 < (2 : ℝ) ^ (r - 1) := by positivity
          have hle1 : (2 : ℝ) ^ (r - 1) ≤ 1 + |h * (Γ.dual.point n) jmax| := by linarith
          calc (1 + |h * (Γ.dual.point n) jmax|) ^ (-(3 : ℝ))
              ≤ ((2 : ℝ) ^ (r - 1)) ^ (-(3 : ℝ)) :=
                Real.rpow_le_rpow_of_nonpos hpos1 hle1 (by norm_num)
            _ = 8 * (1 / 8 : ℝ) ^ r := by
                rw [Real.rpow_neg hpos1.le]
                have h3 : ((2 : ℝ) ^ (r - 1)) ^ (3 : ℝ) = ((2 : ℝ) ^ (r - 1)) ^ (3 : ℕ) := by norm_cast
                rw [h3, ← pow_mul, mul_comm (r - 1) 3, pow_mul, show (2 : ℝ) ^ 3 = 8 by norm_num]
                have hsub : (1 / 8 : ℝ) ^ r = (1 / 8 : ℝ) ^ (r - 1) * (1 / 8 : ℝ) := by
                  rw [← pow_succ, show r - 1 + 1 = r by omega]
                rw [hsub, one_div, inv_pow]; field_simp
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ jmax)]
        have hrest : ∏ j ∈ Finset.univ.erase jmax,
            ‖fourier1D (fun u => (mollifier u : ℂ)) (h * (Γ.dual.point n) j)‖ ≤ 1 := by
          calc ∏ j ∈ Finset.univ.erase jmax, _
              ≤ ∏ _j ∈ Finset.univ.erase jmax, (1 : ℝ) :=
                Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
                  fun j _ => (fourier1D_mollifier_bound _).1
            _ = 1 := by simp
        have hlead := (fourier1D_mollifier_bound (h * (Γ.dual.point n) jmax)).2
        calc ‖fourier1D (fun u => (mollifier u : ℂ)) (h * (Γ.dual.point n) jmax)‖ *
              ∏ j ∈ Finset.univ.erase jmax, _
            ≤ (16 * (8 * (1 / 8 : ℝ) ^ r)) * 1 := by
              refine mul_le_mul (hlead.trans ?_) hrest
                (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity)
              exact mul_le_mul_of_nonneg_left hpow_le (by norm_num)
          _ = 16 * (8 * (1 / 8 : ℝ) ^ r) := mul_one _
    calc (∏ j : Fin d, _) * (∏ j : Fin d, _)
        ≤ ((2 : ℝ) ^ d * (∏ j : Fin d, dyad (m j))⁻¹) *
          (16 * (if ∀ j, m j ≤ M₀ then 1 else 8 * (1 / 8 : ℝ) ^ ((Finset.univ.sup m) - M₀))) :=
          mul_le_mul hbox_prod hmoll_prod
            (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity)
      _ = (16 * (2 : ℝ) ^ d * (∏ j : Fin d, dyad (m j))⁻¹) *
          (if ∀ j, m j ≤ M₀ then 1 else 8 * (1 / 8 : ℝ) ^ ((Finset.univ.sup m) - M₀)) := by ring
  -- Summability and bound of `shellWeight` over `m : Fin d → ℕ`
  have hshellWeight_sum : Summable shellWeight ∧
      (∑' m : Fin d → ℕ, shellWeight m) ≤ baseC * ((M₀ + 1 : ℝ) ^ d) := by
    -- Split `m : Fin d → ℕ` by `k := Finset.univ.sup m`
    let layer (k : ℕ) : Finset (Fin d → ℕ) :=
      (Fintype.piFinset fun _ : Fin d => Finset.range (k + 1)).filter
        (fun m => Finset.univ.sup m = k)
    have hlayer_card_le : ∀ k : ℕ, k ≤ M₀ →
        (∑ m ∈ (Fintype.piFinset fun _ : Fin d => Finset.range (M₀ + 1)),
          (3 * (4 : ℝ) ^ d * 16 / cΓ)) =
        (3 * (4 : ℝ) ^ d * 16 / cΓ) * ((M₀ + 1 : ℝ) ^ d) := by
      intro _ _
      rw [Finset.sum_const, nsmul_eq_mul, Fintype.card_piFinset_const, Finset.card_range]
      push_cast; ring
    have hlayer_outer_card : ∀ r : ℕ,
        ((layer (M₀ + r + 1)).card : ℝ) ≤ (d : ℝ) * ((M₀ + r + 2 : ℝ) ^ (d - 1)) := by
      intro r
      let k := M₀ + r + 1
      have hsub : layer k ⊆ Finset.univ.biUnion fun j₀ : Fin d =>
          (Fintype.piFinset fun _ : Fin d => Finset.range (k + 1)).filter (fun m => m j₀ = k) := by
        intro m hm
        simp only [layer, Finset.mem_filter] at hm
        have hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
        rcases Finset.exists_mem_eq_sup Finset.univ hne m with ⟨j₀, -, hj₀⟩
        exact Finset.mem_biUnion.mpr ⟨j₀, Finset.mem_univ _,
          Finset.mem_filter.mpr ⟨hm.1, hj₀.symm.trans hm.2⟩⟩
      have hcard_j₀ : ∀ j₀ : Fin d,
          (((Fintype.piFinset fun _ : Fin d => Finset.range (k + 1)).filter
            (fun m => m j₀ = k)).card : ℕ) ≤ (k + 1) ^ (d - 1) := by
        intro j₀
        let f : (Fin d → ℕ) → ({j : Fin d // j ≠ j₀} → Fin (k + 1)) := fun m j =>
          ⟨min k (m j.1), by omega⟩
        have hinj : Set.InjOn f
            (((Fintype.piFinset fun _ : Fin d => Finset.range (k + 1)).filter
              (fun m => m j₀ = k)) : Set (Fin d → ℕ)) := by
          intro m₁ hm₁ m₂ hm₂ heq
          simp only [Finset.mem_coe, Finset.mem_filter, Fintype.mem_piFinset,
            Finset.mem_range] at hm₁ hm₂
          ext j
          by_cases hj : j = j₀
          · subst hj; exact hm₁.2.trans hm₂.2.symm
          · have h1 := congr_arg Fin.val (congr_fun heq ⟨j, hj⟩)
            dsimp [f] at h1
            have hm1j : m₁ j ≤ k := by have := hm₁.1 j; omega
            have hm2j : m₂ j ≤ k := by have := hm₂.1 j; omega
            rw [min_eq_right hm1j, min_eq_right hm2j] at h1
            exact h1
        have hle := Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_univ _) hinj
        have hcard_rhs : (Finset.univ : Finset ({j : Fin d // j ≠ j₀} → Fin (k + 1))).card = (k + 1) ^ (d - 1) := by
          simp [Fintype.card_pi, Fintype.card_fin, Fintype.card_subtype_compl]
        rwa [hcard_rhs] at hle
      have hcard_total : (layer k).card ≤ d * (k + 1) ^ (d - 1) := by
        calc (layer k).card
            ≤ (Finset.univ.biUnion fun j₀ : Fin d =>
                (Fintype.piFinset fun _ : Fin d => Finset.range (k + 1)).filter
                  (fun m => m j₀ = k)).card := Finset.card_le_card hsub
          _ ≤ ∑ j₀ : Fin d, ((Fintype.piFinset fun _ : Fin d => Finset.range (k + 1)).filter
                (fun m => m j₀ = k)).card := Finset.card_biUnion_le
          _ ≤ ∑ _j₀ : Fin d, (k + 1) ^ (d - 1) := Finset.sum_le_sum fun j₀ _ => hcard_j₀ j₀
          _ = d * (k + 1) ^ (d - 1) := by simp
      have hcast : ((layer k).card : ℝ) ≤ (d : ℝ) * ((k + 1 : ℝ) ^ (d - 1)) := by
        exact_mod_cast hcard_total
      have hk_eq : (k + 1 : ℝ) = (M₀ + r + 2 : ℝ) := by dsimp [k]; push_cast; ring
      rwa [hk_eq] at hcast
    -- Compare `shellWeight` with a summable fibered sum over `r : ℕ`
    let B : ℝ := 3 * (4 : ℝ) ^ d * 16 / cΓ
    have hB_pos : 0 < B := by positivity
    let innerBox : Finset (Fin d → ℕ) :=
      Fintype.piFinset fun _ : Fin d => Finset.range (M₀ + 1)
    have houter_sum : Summable (fun r : ℕ =>
        ∑ m ∈ layer (M₀ + r + 1), shellWeight m) := by
      refine Summable.of_nonneg_of_le (fun r => Finset.sum_nonneg fun m _ => by
          dsimp [shellWeight]; split_ifs <;> positivity)
        (fun r => ?_)
        ((summable_eighth_mul_pow (d - 1)).mul_left
          (B * 8 * (d : ℝ) * (2 * (M₀ + 1 : ℝ)) ^ (d - 1)))
      have hval : ∀ m ∈ layer (M₀ + r + 1), shellWeight m = B * (8 * (1 / 8 : ℝ) ^ (r + 1)) := by
        intro m hm
        simp only [layer, Finset.mem_filter] at hm
        have hnot : ¬ ∀ j, m j ≤ M₀ := by
          intro hall
          have hsup : Finset.univ.sup m ≤ M₀ := Finset.sup_le fun j _ => hall j
          omega
        simp only [shellWeight, hnot, ↓reduceIte, hm.2, B]
        have : M₀ + r + 1 - M₀ = r + 1 := by omega
        rw [this]
      rw [Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul]
      have hstep1 : ((layer (M₀ + r + 1)).card : ℝ) * (B * (8 * (1 / 8 : ℝ) ^ (r + 1))) ≤
          ((d : ℝ) * (M₀ + r + 2 : ℝ) ^ (d - 1)) * (B * (8 * (1 / 8 : ℝ) ^ (r + 1))) :=
        mul_le_mul_of_nonneg_right (hlayer_outer_card r) (by positivity)
      have hlin : (M₀ + r + 2 : ℝ) ≤ (2 * (M₀ + 1 : ℝ)) * (r + 1 : ℝ) := by
        have hM0 : (0 : ℝ) ≤ (M₀ : ℝ) := Nat.cast_nonneg M₀
        have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
        nlinarith
      have hpow : (M₀ + r + 2 : ℝ) ^ (d - 1) ≤
          (2 * (M₀ + 1 : ℝ)) ^ (d - 1) * (r + 1 : ℝ) ^ (d - 1) := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (by positivity) hlin (d - 1)
      calc ((layer (M₀ + r + 1)).card : ℝ) * (B * (8 * (1 / 8 : ℝ) ^ (r + 1)))
          ≤ ((d : ℝ) * (M₀ + r + 2 : ℝ) ^ (d - 1)) * (B * (8 * (1 / 8 : ℝ) ^ (r + 1))) := hstep1
        _ ≤ ((d : ℝ) * ((2 * (M₀ + 1 : ℝ)) ^ (d - 1) * (r + 1 : ℝ) ^ (d - 1))) *
            (B * (8 * (1 / 8 : ℝ) ^ (r + 1))) := by gcongr
        _ = (B * 8 * (d : ℝ) * (2 * (M₀ + 1 : ℝ)) ^ (d - 1)) *
            ((1 / 8 : ℝ) ^ (r + 1) * (r + 1 : ℝ) ^ (d - 1)) := by ring
    -- Prove `Summable shellWeight` and bound `∑' m, shellWeight m` via finite sums
    have hsw_nn : ∀ m, 0 ≤ shellWeight m := fun m => by dsimp [shellWeight]; split_ifs <;> positivity
    have hfin_bound : ∀ s : Finset (Fin d → ℕ),
        (∑ m ∈ s, shellWeight m) ≤ baseC * ((M₀ + 1 : ℝ) ^ d) := by
      intro s
      let K := s.sup (fun m => Finset.univ.sup m)
      have hsub : s ⊆ innerBox ∪ (Finset.range (K + 1)).biUnion (fun r => layer (M₀ + r + 1)) := by
        intro m hm
        by_cases hall : ∀ j, m j ≤ M₀
        · exact Finset.mem_union_left _ (Fintype.mem_piFinset.mpr fun j =>
            Finset.mem_range.mpr (by have := hall j; omega))
        · apply Finset.mem_union_right
          push Not at hall
          rcases hall with ⟨j, hj⟩
          have hsup_gt : M₀ < Finset.univ.sup m :=
            lt_of_lt_of_le hj (Finset.le_sup (f := m) (Finset.mem_univ j))
          have hsup_le_K : Finset.univ.sup m ≤ K := Finset.le_sup hm
          let r := Finset.univ.sup m - M₀ - 1
          refine Finset.mem_biUnion.mpr ⟨r, Finset.mem_range.mpr (by omega), ?_⟩
          simp only [layer, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
          refine ⟨fun i => ?_, by omega⟩
          have := Finset.le_sup (f := m) (Finset.mem_univ i)
          omega
      have hinner_val : ∑ m ∈ innerBox, shellWeight m = B * ((M₀ + 1 : ℝ) ^ d) := by
        have h1 : ∀ m ∈ innerBox, shellWeight m = B := by
          intro m hm
          have hall : ∀ j, m j ≤ M₀ := fun j => by
            have := Finset.mem_range.mp (Fintype.mem_piFinset.mp hm j); omega
          simp [shellWeight, hall, B]
        rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul,
          Fintype.card_piFinset_const, Finset.card_range]
        push_cast; ring
      have houter_le : ∑ r ∈ Finset.range (K + 1), ∑ m ∈ layer (M₀ + r + 1), shellWeight m ≤
          (B * 8 * (d : ℝ) * (2 * (M₀ + 1 : ℝ)) ^ (d - 1)) * tailSum := by
        have h1 := houter_sum.sum_le_tsum (Finset.range (K + 1)) (fun r _ =>
          Finset.sum_nonneg fun m _ => hsw_nn m)
        have h2 : (∑' r : ℕ, ∑ m ∈ layer (M₀ + r + 1), shellWeight m) ≤
            (B * 8 * (d : ℝ) * (2 * (M₀ + 1 : ℝ)) ^ (d - 1)) * tailSum := by
          rw [← tsum_mul_left]
          refine Summable.tsum_le_tsum (fun r => ?_) houter_sum
            ((summable_eighth_mul_pow (d - 1)).mul_left _)
          have hval : ∀ m ∈ layer (M₀ + r + 1), shellWeight m = B * (8 * (1 / 8 : ℝ) ^ (r + 1)) := by
            intro m hm
            simp only [layer, Finset.mem_filter] at hm
            have hnot : ¬ ∀ j, m j ≤ M₀ := by
              intro hall
              have hsup : Finset.univ.sup m ≤ M₀ := Finset.sup_le fun j _ => hall j
              omega
            simp only [shellWeight, hnot, ↓reduceIte, hm.2, B]
            have : M₀ + r + 1 - M₀ = r + 1 := by omega
            rw [this]
          rw [Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul]
          have hstep1 : ((layer (M₀ + r + 1)).card : ℝ) * (B * (8 * (1 / 8 : ℝ) ^ (r + 1))) ≤
              ((d : ℝ) * (M₀ + r + 2 : ℝ) ^ (d - 1)) * (B * (8 * (1 / 8 : ℝ) ^ (r + 1))) :=
            mul_le_mul_of_nonneg_right (hlayer_outer_card r) (by positivity)
          have hlin : (M₀ + r + 2 : ℝ) ≤ (2 * (M₀ + 1 : ℝ)) * (r + 1 : ℝ) := by
            have hM0 : (0 : ℝ) ≤ (M₀ : ℝ) := Nat.cast_nonneg M₀
            have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
            nlinarith
          have hpow : (M₀ + r + 2 : ℝ) ^ (d - 1) ≤
              (2 * (M₀ + 1 : ℝ)) ^ (d - 1) * (r + 1 : ℝ) ^ (d - 1) := by
            rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hlin (d - 1)
          calc ((layer (M₀ + r + 1)).card : ℝ) * (B * (8 * (1 / 8 : ℝ) ^ (r + 1)))
              ≤ ((d : ℝ) * (M₀ + r + 2 : ℝ) ^ (d - 1)) * (B * (8 * (1 / 8 : ℝ) ^ (r + 1))) := hstep1
            _ ≤ ((d : ℝ) * ((2 * (M₀ + 1 : ℝ)) ^ (d - 1) * (r + 1 : ℝ) ^ (d - 1))) *
                (B * (8 * (1 / 8 : ℝ) ^ (r + 1))) := by gcongr
            _ = (B * 8 * (d : ℝ) * (2 * (M₀ + 1 : ℝ)) ^ (d - 1)) *
                ((1 / 8 : ℝ) ^ (r + 1) * (r + 1 : ℝ) ^ (d - 1)) := by ring
        linarith
      have hpow_M₀ : (M₀ + 1 : ℝ) ^ (d - 1) ≤ (M₀ + 1 : ℝ) ^ d := by
        have hge1 : (1 : ℝ) ≤ (M₀ + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) M₀]
        have hpow : (M₀ + 1 : ℝ) ^ d = (M₀ + 1 : ℝ) ^ (d - 1) * (M₀ + 1 : ℝ) := by
          rw [← pow_succ, show d - 1 + 1 = d by omega]
        rw [hpow]
        nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ M₀ + 1) (d - 1)]
      calc ∑ m ∈ s, shellWeight m
          ≤ ∑ m ∈ innerBox ∪ (Finset.range (K + 1)).biUnion (fun r => layer (M₀ + r + 1)),
              shellWeight m := Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => hsw_nn _
        _ ≤ (∑ m ∈ innerBox, shellWeight m) +
            ∑ m ∈ (Finset.range (K + 1)).biUnion (fun r => layer (M₀ + r + 1)), shellWeight m := by
            have hun := Finset.sum_union_inter (s₁ := innerBox)
              (s₂ := (Finset.range (K + 1)).biUnion (fun r => layer (M₀ + r + 1))) (f := shellWeight)
            have hinter_nn : 0 ≤ ∑ m ∈ innerBox ∩ (Finset.range (K + 1)).biUnion (fun r => layer (M₀ + r + 1)),
                shellWeight m := Finset.sum_nonneg fun m _ => hsw_nn m
            linarith
        _ ≤ B * ((M₀ + 1 : ℝ) ^ d) +
            ∑ r ∈ Finset.range (K + 1), ∑ m ∈ layer (M₀ + r + 1), shellWeight m := by
            rw [hinner_val]
            gcongr
            have hbi : ∀ t : Finset ℕ,
                (∑ m ∈ t.biUnion (fun r => layer (M₀ + r + 1)), shellWeight m) ≤
                  ∑ r ∈ t, ∑ m ∈ layer (M₀ + r + 1), shellWeight m := by
              intro t
              induction t using Finset.induction_on with
              | empty => simp
              | @insert a t hat ih =>
                rw [Finset.biUnion_insert, Finset.sum_insert hat]
                have hun := Finset.sum_union_inter (s₁ := layer (M₀ + a + 1))
                  (s₂ := t.biUnion (fun r => layer (M₀ + r + 1))) (f := shellWeight)
                have hinter_nn : 0 ≤ ∑ m ∈ layer (M₀ + a + 1) ∩ t.biUnion (fun r => layer (M₀ + r + 1)),
                    shellWeight m := Finset.sum_nonneg fun m _ => hsw_nn m
                linarith
            exact hbi (Finset.range (K + 1))
        _ ≤ B * ((M₀ + 1 : ℝ) ^ d) + (B * 8 * (d : ℝ) * (2 * (M₀ + 1 : ℝ)) ^ (d - 1)) * tailSum := by
            linarith
        _ ≤ B * ((M₀ + 1 : ℝ) ^ d) +
            (B * 8 * (d : ℝ) * (2 : ℝ) ^ (d - 1) * (M₀ + 1 : ℝ) ^ d) * tailSum := by
            rw [mul_pow]
            have : B * 8 * (d : ℝ) * ((2 : ℝ) ^ (d - 1) * (M₀ + 1 : ℝ) ^ (d - 1)) * tailSum ≤
                B * 8 * (d : ℝ) * (2 : ℝ) ^ (d - 1) * (M₀ + 1 : ℝ) ^ d * tailSum := by
              have hnonneg : 0 ≤ B * 8 * (d : ℝ) * (2 : ℝ) ^ (d - 1) * tailSum := by positivity
              nlinarith
            linarith
        _ = baseC * ((M₀ + 1 : ℝ) ^ d) := by dsimp [baseC, B]; ring
    have hsw_summable : Summable shellWeight :=
      summable_of_sum_le hsw_nn hfin_bound
    exact ⟨hsw_summable, hsw_summable.tsum_le_of_sum_le hfin_bound⟩
  -- Deduce summability and bound of `∑'_{n ≠ 0} ‖fourierPi G (Γ.dual.point n)‖`
  have hnonzero_fin_bound : ∀ s : Finset (Fin d → ℤ),
      (∑ n ∈ s, if n = 0 then (0 : ℝ) else ‖fourierPi G (Γ.dual.point n)‖) ≤
        baseC * ((M₀ + 1 : ℝ) ^ d) := by
    intro s
    let s' := s.filter (fun n => n ≠ 0)
    have h1 : (∑ n ∈ s, if n = 0 then (0 : ℝ) else ‖fourierPi G (Γ.dual.point n)‖) =
        ∑ n ∈ s', ‖fourierPi G (Γ.dual.point n)‖ := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun n _ => by by_cases h0 : n = 0 <;> simp [h0]
    rw [h1]
    let shells := s'.image shellIdx
    rw [← Finset.sum_fiberwise_of_maps_to (g := shellIdx) (t := shells) (fun n hn => Finset.mem_image_of_mem _ hn)]
    have hfiber : ∀ m ∈ shells,
        (∑ n ∈ s'.filter (fun n => shellIdx n = m), ‖fourierPi G (Γ.dual.point n)‖) ≤ shellWeight m := by
      intro m _
      have hsub : ((s'.filter (fun n => shellIdx n = m)) : Set (Fin d → ℤ)) ⊆ S m := by
        intro n hn
        simp only [Finset.mem_coe, Finset.mem_filter, s'] at hn
        exact ⟨hn.1.2, hn.2⟩
      have hcard_le : ((s'.filter (fun n => shellIdx n = m)).card : ℝ) ≤
          (3 * (2 : ℝ) ^ d / cΓ) * ∏ j : Fin d, dyad (m j) := by
        have hle := Set.ncard_le_ncard hsub (hS_bound m).1
        rw [Set.ncard_coe_finset] at hle
        exact (Nat.cast_le.mpr hle).trans (hS_bound m).2
      calc ∑ n ∈ s'.filter (fun n => shellIdx n = m), ‖fourierPi G (Γ.dual.point n)‖
          ≤ ∑ _n ∈ s'.filter (fun n => shellIdx n = m),
              ((16 * (2 : ℝ) ^ d * (∏ j : Fin d, dyad (m j))⁻¹) *
                (if ∀ j, m j ≤ M₀ then 1 else 8 * (1 / 8 : ℝ) ^ ((Finset.univ.sup m) - M₀))) :=
            Finset.sum_le_sum fun n hn => hterm_in_shell m n (hsub hn)
        _ = ((s'.filter (fun n => shellIdx n = m)).card : ℝ) *
              ((16 * (2 : ℝ) ^ d * (∏ j : Fin d, dyad (m j))⁻¹) *
                (if ∀ j, m j ≤ M₀ then 1 else 8 * (1 / 8 : ℝ) ^ ((Finset.univ.sup m) - M₀))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((3 * (2 : ℝ) ^ d / cΓ) * ∏ j : Fin d, dyad (m j)) *
              ((16 * (2 : ℝ) ^ d * (∏ j : Fin d, dyad (m j))⁻¹) *
                (if ∀ j, m j ≤ M₀ then 1 else 8 * (1 / 8 : ℝ) ^ ((Finset.univ.sup m) - M₀))) := by
            refine mul_le_mul_of_nonneg_right hcard_le ?_
            have hinv_nn : 0 ≤ (∏ j : Fin d, dyad (m j))⁻¹ :=
              inv_nonneg.mpr (Finset.prod_nonneg fun _ _ => (hdyad_pos _).le)
            split_ifs <;> positivity
        _ = shellWeight m := by
            have hprod_ne : (∏ j : Fin d, dyad (m j)) ≠ 0 :=
              Finset.prod_ne_zero_iff.mpr fun j _ => (hdyad_pos _).ne'
            have h24 : (2 : ℝ) ^ d * (2 : ℝ) ^ d = (4 : ℝ) ^ d := by
              rw [← mul_pow]; norm_num
            dsimp [shellWeight]
            split_ifs
            · calc ((3 * (2 : ℝ) ^ d / cΓ) * ∏ j : Fin d, dyad (m j)) *
                    (16 * (2 : ℝ) ^ d * (∏ j : Fin d, dyad (m j))⁻¹ * 1)
                  = (3 * ((2 : ℝ) ^ d * (2 : ℝ) ^ d) * 16 / cΓ) *
                    ((∏ j : Fin d, dyad (m j)) * (∏ j : Fin d, dyad (m j))⁻¹) := by ring
                _ = 3 * (4 : ℝ) ^ d * 16 / cΓ := by rw [h24, mul_inv_cancel₀ hprod_ne, mul_one]
            · calc ((3 * (2 : ℝ) ^ d / cΓ) * ∏ j : Fin d, dyad (m j)) *
                    (16 * (2 : ℝ) ^ d * (∏ j : Fin d, dyad (m j))⁻¹ *
                      (8 * (1 / 8 : ℝ) ^ (Finset.univ.sup m - M₀)))
                  = (3 * ((2 : ℝ) ^ d * (2 : ℝ) ^ d) * 16 / cΓ) *
                    ((∏ j : Fin d, dyad (m j)) * (∏ j : Fin d, dyad (m j))⁻¹) *
                    (8 * (1 / 8 : ℝ) ^ (Finset.univ.sup m - M₀)) := by ring
                _ = (3 * (4 : ℝ) ^ d * 16 / cΓ) * (8 * (1 / 8 : ℝ) ^ (Finset.univ.sup m - M₀)) := by
                    rw [h24, mul_inv_cancel₀ hprod_ne, mul_one]
    calc ∑ m ∈ shells, ∑ n ∈ s'.filter (fun n => shellIdx n = m), ‖fourierPi G (Γ.dual.point n)‖
        ≤ ∑ m ∈ shells, shellWeight m := Finset.sum_le_sum hfiber
      _ ≤ ∑' m : Fin d → ℕ, shellWeight m :=
          hshellWeight_sum.1.sum_le_tsum shells (fun m _ => by dsimp [shellWeight]; split_ifs <;> positivity)
      _ ≤ baseC * ((M₀ + 1 : ℝ) ^ d) := hshellWeight_sum.2
  have hnonzero_sum : Summable (fun n : Fin d → ℤ =>
      if n = 0 then (0 : ℝ) else ‖fourierPi G (Γ.dual.point n)‖) :=
    summable_of_sum_le (fun n => by split_ifs <;> positivity) hnonzero_fin_bound
  have hfull_norm_sum : Summable (fun n : Fin d → ℤ => ‖fourierPi G (Γ.dual.point n)‖) := by
    have hdiff : (fun n : Fin d → ℤ => ‖fourierPi G (Γ.dual.point n)‖) =
        (fun n => (if n = 0 then (0 : ℝ) else ‖fourierPi G (Γ.dual.point n)‖) +
          (if n = 0 then ‖fourierPi G (Γ.dual.point 0)‖ else 0)) := by
      ext n; by_cases h0 : n = 0 <;> simp [h0]
    rw [hdiff]
    exact hnonzero_sum.add (summable_of_finite_support (Set.finite_singleton 0 |>.subset fun n hn => by
      simp only [Function.mem_support, ne_eq] at hn
      by_contra hne; exact hn (by simp [Set.mem_singleton_iff.not.mp hne])))
  -- Apply `d`-dimensional Poisson summation to `F u := G (Γ.basis.mulVec u)`
  let F : (Fin d → ℝ) → ℂ := fun u => G (Γ.basis.mulVec u)
  have hF_cont : Continuous F := hG_cont.comp (Matrix.toLin' Γ.basis).continuous_of_finiteDimensional
  have hF_supp : HasCompactSupport F := by
    have hB_det : Γ.basis.det ≠ 0 := by
      intro h0; have := Γ.det_abs_one; rw [h0, abs_zero] at this; norm_num at this
    have hB_unit : IsUnit Γ.basis.det := isUnit_iff_ne_zero.mpr hB_det
    let L : (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ) := Matrix.toLin'OfInv
      (Matrix.nonsing_inv_mul _ hB_unit) (Matrix.mul_nonsing_inv _ hB_unit)
    exact hG_supp.comp_homeomorph L.toContinuousLinearEquiv.toHomeomorph
  have hF_fourier : ∀ k : Fin d → ℤ,
      fourierPi F (fun j => (k j : ℝ)) = fourierPi G (Γ.dual.point k) := by
    intro k
    have h1 := fourierPi_comp_mulVec Γ.basis Γ.det_abs_one G (fun j => (k j : ℝ))
    have hpt : ((Γ.basis⁻¹)ᵀ.mulVec fun j => (k j : ℝ)) = fun j => (Γ.dual.point k) j := by
      ext j; simp [UnitLattice.dual, UnitLattice.point]
    simpa [F, hpt] using h1
  have hF_sum : Summable (fun k : Fin d → ℤ => ‖fourierPi F (fun j => (k j : ℝ))‖) := by
    simpa [hF_fourier] using hfull_norm_sum
  have hPoisson := poisson_summation_pi d F hF_cont hF_supp hF_sum
  -- Split off `k = 0` on the right-hand side
  have hPoisson_sub :
      (∑' n : Fin d → ℤ, G (Γ.point n)) - ((∏ j : Fin d, (b j - a j) : ℝ) : ℂ) =
        ∑' k : Fin d → ℤ, if k = 0 then (0 : ℂ) else fourierPi G (Γ.dual.point k) := by
    have hLHS_eq : (∑' n : Fin d → ℤ, F (fun j => (n j : ℝ))) = ∑' n : Fin d → ℤ, G (Γ.point n) := by
      refine tsum_congr fun n => ?_
      dsimp [F, G, UnitLattice.point]; rfl
    have hRHS_eq : (∑' k : Fin d → ℤ, fourierPi F (fun j => (k j : ℝ))) =
        ∑' k : Fin d → ℤ, fourierPi G (Γ.dual.point k) := tsum_congr hF_fourier
    rw [hLHS_eq, hRHS_eq] at hPoisson
    have hsplit : (∑' k : Fin d → ℤ, fourierPi G (Γ.dual.point k)) =
        fourierPi G (Γ.dual.point 0) +
          ∑' k : Fin d → ℤ, if k = 0 then (0 : ℂ) else fourierPi G (Γ.dual.point k) := by
      have hsum_nz : Summable (fun k : Fin d → ℤ =>
          if k = 0 then (0 : ℂ) else fourierPi G (Γ.dual.point k)) := by
        refine Summable.of_norm ?_
        simpa [apply_ite norm] using hnonzero_sum
      have hsum_0 : Summable (fun k : Fin d → ℤ =>
          if k = 0 then fourierPi G (Γ.dual.point 0) else 0) :=
        summable_of_finite_support ((Set.finite_singleton 0).subset fun k hk => by
          simp only [Function.mem_support, ne_eq] at hk
          by_contra hne; exact hk (by simp [Set.mem_singleton_iff.not.mp hne]))
      have hite0 : (∑' k : Fin d → ℤ, if k = 0 then fourierPi G (Γ.dual.point 0) else 0) =
          fourierPi G (Γ.dual.point 0) :=
        tsum_ite_eq (0 : Fin d → ℤ) (fun _ => fourierPi G (Γ.dual.point 0))
      rw [← hite0, ← hsum_0.tsum_add hsum_nz]
      refine tsum_congr fun k => by by_cases h0 : k = 0 <;> simp [h0]
    have hpt0 : (Γ.dual.point 0 : Fin d → ℝ) = 0 := by
      ext j; simp [UnitLattice.point, Matrix.mulVec, dotProduct]
    have hval0 : fourierPi G (Γ.dual.point 0) = ((∏ j : Fin d, (b j - a j) : ℝ) : ℂ) := by
      simpa [hpt0] using hG_fourier_zero
    rw [hPoisson, hsplit, hval0, add_sub_cancel_left]
  -- Take norms and relate `M₀ + 1` to `log (2 * T)`
  have hreal_lhs :
      (((∑' n : Fin d → ℤ, ∏ j : Fin d, smoothBox1D (a j) (b j) h ((Γ.point n) j)) -
          ∏ j : Fin d, (b j - a j) : ℝ) : ℂ) =
        (∑' n : Fin d → ℤ, G (Γ.point n)) - ((∏ j : Fin d, (b j - a j) : ℝ) : ℂ) := by
    have hG_real : ∀ n : Fin d → ℤ,
        G (Γ.point n) = ((∏ j : Fin d, smoothBox1D (a j) (b j) h ((Γ.point n) j) : ℝ) : ℂ) := by
      intro n; simp [G, Complex.ofReal_prod]
    simp_rw [hG_real, Complex.ofReal_sub]
    congr 1
    have hfin_F : (Function.support fun n : Fin d → ℤ => F (fun j => (n j : ℝ))).Finite := by
      rcases hF_supp.isBounded.subset_closedBall (0 : Fin d → ℝ) with ⟨r, hr⟩
      let R' : ℕ := Nat.ceil (max r 0) + 1
      let bigBox : Finset (Fin d → ℤ) :=
        Fintype.piFinset fun _ : Fin d => Finset.Icc (-(R' : ℤ)) (R' : ℤ)
      refine bigBox.finite_toSet.subset ?_
      intro n hn
      simp only [Function.mem_support, ne_eq] at hn
      simp only [Finset.mem_coe, bigBox, Fintype.mem_piFinset, Finset.mem_Icc]
      intro j
      have hmem := hr (subset_tsupport F hn)
      have hnorm : ‖(fun i : Fin d => (n i : ℝ))‖ ≤ r := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hmem
      have hle_pi : |(n j : ℝ)| ≤ ‖(fun i : Fin d => (n i : ℝ))‖ := by
        simpa [Real.norm_eq_abs] using norm_le_pi_norm (fun i : Fin d => (n i : ℝ)) j
      have hj : |(n j : ℝ)| ≤ r := hle_pi.trans hnorm
      have hceil : max r 0 ≤ (Nat.ceil (max r 0) : ℝ) := Nat.le_ceil _
      have hrle : r ≤ max r 0 := le_max_left _ _
      have hj' : |n j| ≤ (R' : ℤ) := by
        have : |(n j : ℝ)| ≤ (R' : ℝ) := by dsimp [R']; push_cast; linarith
        exact_mod_cast this
      exact abs_le.mp hj'
    have hsumm : Summable (fun n : Fin d → ℤ =>
        ∏ j : Fin d, smoothBox1D (a j) (b j) h ((Γ.point n) j)) := by
      refine summable_of_finite_support (hfin_F.subset fun n hn => ?_)
      simp only [Function.mem_support, ne_eq] at hn ⊢
      intro h0; apply hn
      have h1 : G (Γ.point n) = 0 := by simpa [F, UnitLattice.point] using h0
      rw [hG_real] at h1
      exact Complex.ofReal_eq_zero.mp h1
    have hmap := Complex.ofRealCLM.map_tsum hsumm
    simpa [Complex.ofRealCLM_apply] using hmap
  have hM₀_le_log : (M₀ + 1 : ℝ) ≤ α_d * Real.log (2 * T) := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog2T_ge1 : (1 : ℝ) ≤ Real.log (2 * T) := by
      have h4 : (4 : ℝ) ≤ 2 * T := by linarith
      calc (1 : ℝ) ≤ Real.log 4 := by
            have := Real.exp_one_lt_d9
            rw [Real.le_log_iff_exp_le (by norm_num)]; linarith
        _ ≤ Real.log (2 * T) := Real.log_le_log (by norm_num) h4
    have hlogT_nn : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
    have hlogT_le : Real.log T ≤ Real.log (2 * T) :=
      Real.log_le_log hT_pos (by linarith)
    have hceil_lt : (M₀ : ℝ) < (d + 1 : ℝ) * Real.log T / Real.log 2 + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    dsimp [α_d]
    have hstep : (d + 1 : ℝ) * Real.log T / Real.log 2 ≤ ((d + 1 : ℝ) / Real.log 2) * Real.log (2 * T) := by
      rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right (by gcongr) hlog2.le
    calc (M₀ + 1 : ℝ) ≤ ((d + 1 : ℝ) / Real.log 2) * Real.log (2 * T) + 2 := by linarith
      _ ≤ ((d + 1 : ℝ) / Real.log 2) * Real.log (2 * T) + 2 * Real.log (2 * T) := by linarith
      _ = ((d + 1 : ℝ) / Real.log 2 + 2) * Real.log (2 * T) := by ring
  have hnorm_le :
      |(∑' n : Fin d → ℤ, ∏ j : Fin d, smoothBox1D (a j) (b j) h ((Γ.point n) j)) -
          ∏ j : Fin d, (b j - a j)| ≤
        baseC * ((M₀ + 1 : ℝ) ^ d) := by
    have h1 : |(∑' n : Fin d → ℤ, ∏ j : Fin d, smoothBox1D (a j) (b j) h ((Γ.point n) j)) -
        ∏ j : Fin d, (b j - a j)| =
        ‖∑' k : Fin d → ℤ, if k = 0 then (0 : ℂ) else fourierPi G (Γ.dual.point k)‖ := by
      rw [← Real.norm_eq_abs, ← Complex.norm_real, hreal_lhs, hPoisson_sub]
    rw [h1]
    have hsum_nz_norm : Summable (fun k : Fin d → ℤ =>
        ‖if k = 0 then (0 : ℂ) else fourierPi G (Γ.dual.point k)‖) := by
      simpa [apply_ite norm] using hnonzero_sum
    calc ‖∑' k : Fin d → ℤ, if k = 0 then (0 : ℂ) else fourierPi G (Γ.dual.point k)‖
        ≤ ∑' k : Fin d → ℤ, ‖if k = 0 then (0 : ℂ) else fourierPi G (Γ.dual.point k)‖ :=
          norm_tsum_le_tsum_norm hsum_nz_norm
      _ = ∑' k : Fin d → ℤ, if k = 0 then (0 : ℝ) else ‖fourierPi G (Γ.dual.point k)‖ := by
          refine tsum_congr fun k => by split_ifs <;> simp
      _ ≤ baseC * ((M₀ + 1 : ℝ) ^ d) := hnonzero_sum.tsum_le_of_sum_le hnonzero_fin_bound
  have hlog_nn : 0 ≤ Real.log (2 * T) := Real.log_nonneg (by linarith)
  calc |(∑' n : Fin d → ℤ, ∏ j : Fin d, smoothBox1D (a j) (b j) h ((Γ.point n) j)) -
          ∏ j : Fin d, (b j - a j)|
      ≤ baseC * ((M₀ + 1 : ℝ) ^ d) := hnorm_le
    _ ≤ baseC * ((α_d * Real.log (2 * T)) ^ d) := by gcongr
    _ = (baseC * α_d ^ d) * (Real.log (2 * T)) ^ d := by rw [mul_pow]; ring
    _ ≤ C₀ * (Real.log (2 * T)) ^ d := by
        dsimp [C₀]; nlinarith [pow_nonneg hlog_nn d]

private lemma t05_part3 (d : ℕ) (Γ : UnitLattice d) (cΓ : ℝ)
    (hd : 2 ≤ d) (hcΓ : 0 < cΓ)
    (hfloor : ∀ n : Fin d → ℤ, n ≠ 0 → cΓ ≤ ∏ j : Fin d, |(Γ.dual.point n) j|) :
    ∃ C₁ : ℝ, 0 < C₁ ∧
      ∀ (T α : ℝ) (x : Euc d) (a b : Fin d → ℝ),
        2 ≤ T → 1 ≤ α →
        (∀ j : Fin d, 0 ≤ b j - a j ∧ b j - a j ≤ T) →
        |((Set.ncard { n : Fin d → ℤ |
            ∀ j : Fin d, a j ≤ α * (Γ.point n) j + x j ∧
              α * (Γ.point n) j + x j ≤ b j } : ℝ) -
          α ^ (-(d : ℝ)) * ∏ j : Fin d, (b j - a j))| ≤
          C₁ * (Real.log (2 * T)) ^ d := by
  rcases smooth_box_discrepancy_bound d Γ cΓ hd hcΓ hfloor with ⟨C₀, hC₀_pos, hC₀⟩
  let C₁ : ℝ := C₀ + (3 : ℝ) ^ d + 1
  have hC₁_pos : 0 < C₁ := by positivity
  refine ⟨C₁, hC₁_pos, ?_⟩
  intro T α x a b hT hα hside
  have hα_pos : 0 < α := by linarith
  have hT_pos : 0 < T := by linarith
  -- Reduce to `α = 1`, `x = 0` by rescaling the box
  let a' : Fin d → ℝ := fun j => α⁻¹ * (a j - x j)
  let b' : Fin d → ℝ := fun j => α⁻¹ * (b j - x j)
  have hset_eq : { n : Fin d → ℤ |
      ∀ j : Fin d, a j ≤ α * (Γ.point n) j + x j ∧ α * (Γ.point n) j + x j ≤ b j } =
      { n : Fin d → ℤ | ∀ j : Fin d, (Γ.point n) j ∈ Set.Icc (a' j) (b' j) } := by
    ext n; simp only [Set.mem_ofPred_eq, Set.mem_Icc, a', b']
    refine forall_congr' fun j => ?_
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by rw [inv_mul_le_iff₀ hα_pos]; linarith, by rw [le_inv_mul_iff₀ hα_pos]; linarith⟩
    · rintro ⟨h1, h2⟩
      rw [inv_mul_le_iff₀ hα_pos] at h1
      rw [le_inv_mul_iff₀ hα_pos] at h2
      exact ⟨by linarith, by linarith⟩
  have hvol_eq : α ^ (-(d : ℝ)) * ∏ j : Fin d, (b j - a j) = ∏ j : Fin d, (b' j - a' j) := by
    have hdiff : ∀ j : Fin d, b' j - a' j = α⁻¹ * (b j - a j) := fun j => by
      dsimp [a', b']; ring
    simp_rw [hdiff, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1
    rw [Real.rpow_neg hα_pos.le, Real.rpow_natCast, inv_pow]
  have hside' : ∀ j : Fin d, 0 ≤ b' j - a' j ∧ b' j - a' j ≤ T := by
    intro j
    have hdiff : b' j - a' j = α⁻¹ * (b j - a j) := by dsimp [a', b']; ring
    rw [hdiff]
    refine ⟨mul_nonneg (inv_nonneg.mpr hα_pos.le) (hside j).1, ?_⟩
    have hinv_le : α⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hα
    calc α⁻¹ * (b j - a j) ≤ 1 * (b j - a j) := mul_le_mul_of_nonneg_right hinv_le (hside j).1
      _ = b j - a j := one_mul _
      _ ≤ T := (hside j).2
  rw [hset_eq, hvol_eq]
  -- Now work on `B = ∏ [a' j, b' j]` with sides `∈ [0, T]`
  let S_B : Set (Fin d → ℤ) := { n : Fin d → ℤ | ∀ j : Fin d, (Γ.point n) j ∈ Set.Icc (a' j) (b' j) }
  have hS_B_fin : S_B.Finite := by
    have hB_det : Γ.basis.det ≠ 0 := by
      intro h0; have := Γ.det_abs_one; rw [h0, abs_zero] at this; norm_num at this
    have hB_unit : IsUnit Γ.basis.det := isUnit_iff_ne_zero.mpr hB_det
    let L : (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ) := Matrix.toLin'OfInv
      (Matrix.nonsing_inv_mul _ hB_unit) (Matrix.mul_nonsing_inv _ hB_unit)
    have hcomp : IsCompact (L.toContinuousLinearEquiv.toHomeomorph ⁻¹'
        (Set.univ.pi fun j : Fin d => Set.Icc (a' j) (b' j))) :=
      L.toContinuousLinearEquiv.toHomeomorph.isCompact_preimage.mpr
        (isCompact_univ_pi fun _ => isCompact_Icc)
    rcases hcomp.isBounded.subset_closedBall (0 : Fin d → ℝ) with ⟨r, hr⟩
    let R' : ℕ := Nat.ceil (max r 0) + 1
    let bigBox : Finset (Fin d → ℤ) :=
      Fintype.piFinset fun _ : Fin d => Finset.Icc (-(R' : ℤ)) (R' : ℤ)
    refine bigBox.finite_toSet.subset ?_
    intro n hn
    have hmem : (fun i : Fin d => (n i : ℝ)) ∈ L.toContinuousLinearEquiv.toHomeomorph ⁻¹'
        (Set.univ.pi fun j : Fin d => Set.Icc (a' j) (b' j)) := by
      simp only [Set.mem_preimage, Set.mem_univ_pi]
      intro j; exact hn j
    have hnorm : ‖(fun i : Fin d => (n i : ℝ))‖ ≤ r := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hr hmem
    simp only [Finset.mem_coe, bigBox, Fintype.mem_piFinset, Finset.mem_Icc]
    intro j
    have hle_pi : |(n j : ℝ)| ≤ ‖(fun i : Fin d => (n i : ℝ))‖ := by
      simpa [Real.norm_eq_abs] using norm_le_pi_norm (fun i : Fin d => (n i : ℝ)) j
    have hj : |(n j : ℝ)| ≤ r := hle_pi.trans hnorm
    have hceil : max r 0 ≤ (Nat.ceil (max r 0) : ℝ) := Nat.le_ceil _
    have hrle : r ≤ max r 0 := le_max_left _ _
    have hj' : |n j| ≤ (R' : ℤ) := by
      have : |(n j : ℝ)| ≤ (R' : ℝ) := by dsimp [R']; push_cast; linarith
      exact_mod_cast this
    exact abs_le.mp hj'
  let h : ℝ := (T ^ d)⁻¹
  have hh_pos : 0 < h := inv_pos.mpr (pow_pos hT_pos d)
  have h2h_le : 2 * h ≤ T := by
    have hTd : (2 : ℝ) ≤ T ^ d := by
      calc (2 : ℝ) ≤ T := hT
        _ = T ^ 1 := (pow_one T).symm
        _ ≤ T ^ d := pow_le_pow_right₀ (by linarith) (by omega)
    dsimp [h]
    rw [mul_inv_le_iff₀ (pow_pos hT_pos d)]
    nlinarith
  have hlog2T_ge1 : (1 : ℝ) ≤ Real.log (2 * T) := by
    have h4 : (4 : ℝ) ≤ 2 * T := by linarith
    calc (1 : ℝ) ≤ Real.log 4 := by
          have := Real.exp_one_lt_d9
          rw [Real.le_log_iff_exp_le (by norm_num)]; linarith
      _ ≤ Real.log (2 * T) := Real.log_le_log (by norm_num) h4
  have hlog_pow_ge1 : (1 : ℝ) ≤ (Real.log (2 * T)) ^ d := one_le_pow₀ hlog2T_ge1
  -- Helper: volume difference `|(∏ (ℓ_j + δ_j)) - ∏ ℓ_j| ≤ 3^d` when `|δ_j| ≤ 2h`
  have hvol_diff : ∀ (u v : Fin d → ℝ),
      (∀ j, 0 ≤ u j ∧ u j ≤ T) → (∀ j, 0 ≤ v j ∧ v j ≤ T + 2 * h) →
      (∀ j, |v j - u j| ≤ 2 * h) →
      |(∏ j : Fin d, v j) - ∏ j : Fin d, u j| ≤ (3 : ℝ) ^ d := by
    intro u v hu hv hdv
    -- Telescope over coordinates `Fin d`
    have htele : ∀ (k : ℕ) (hk : k ≤ d),
        |(∏ j : Fin d, if j.1 < k then v j else u j) - ∏ j : Fin d, u j| ≤
          (k : ℝ) * (2 * h) * (2 * T) ^ (d - 1) := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
        have hk' : k < d := by omega
        let jk : Fin d := ⟨k, hk'⟩
        have hstep :
            (∏ j : Fin d, if j.1 < k + 1 then v j else u j) -
            (∏ j : Fin d, if j.1 < k then v j else u j) =
            (v jk - u jk) * ∏ j ∈ Finset.univ.erase jk, (if j.1 < k then v j else u j) := by
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ jk),
            ← Finset.mul_prod_erase _ (fun j => if j.1 < k then v j else u j) (Finset.mem_univ jk)]
          have h1 : (if jk.1 < k + 1 then v jk else u jk) = v jk := by simp [jk]
          have h2 : (if jk.1 < k then v jk else u jk) = u jk := by simp [jk]
          have hrest : ∏ j ∈ Finset.univ.erase jk, (if j.1 < k + 1 then v j else u j) =
              ∏ j ∈ Finset.univ.erase jk, (if j.1 < k then v j else u j) := by
            refine Finset.prod_congr rfl fun j hj => ?_
            have hne : j.1 ≠ k := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
            have hiff : j.1 < k + 1 ↔ j.1 < k := by omega
            simp [hiff]
          rw [h1, h2, hrest]; ring
        have hprod_le : |∏ j ∈ Finset.univ.erase jk, (if j.1 < k then v j else u j)| ≤
            (2 * T) ^ (d - 1) := by
          rw [Finset.abs_prod]
          calc ∏ j ∈ Finset.univ.erase jk, |if j.1 < k then v j else u j|
              ≤ ∏ _j ∈ Finset.univ.erase jk, (2 * T) := by
                refine Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun j _ => ?_
                split_ifs
                · rw [abs_of_nonneg (hv j).1]; linarith [(hv j).2]
                · rw [abs_of_nonneg (hu j).1]; linarith [(hu j).2]
            _ = (2 * T) ^ (d - 1) := by
                rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _),
                  Finset.card_univ, Fintype.card_fin]
        have htri := abs_add_le
          ((∏ j : Fin d, if j.1 < k + 1 then v j else u j) -
            ∏ j : Fin d, if j.1 < k then v j else u j)
          ((∏ j : Fin d, if j.1 < k then v j else u j) - ∏ j : Fin d, u j)
        simp only [sub_add_sub_cancel] at htri
        have hterm : |(∏ j : Fin d, if j.1 < k + 1 then v j else u j) -
            ∏ j : Fin d, if j.1 < k then v j else u j| ≤ (2 * h) * (2 * T) ^ (d - 1) := by
          rw [hstep, abs_mul]
          exact mul_le_mul (hdv jk) hprod_le (abs_nonneg _) (by positivity)
        have ih' := ih (by omega)
        push_cast; linarith
    have hd_case := htele d (le_refl d)
    have heq : (∏ j : Fin d, if j.1 < d then v j else u j) = ∏ j : Fin d, v j :=
      Finset.prod_congr rfl fun j _ => by simp [j.2]
    rw [heq] at hd_case
    have hbound : (d : ℝ) * (2 * h) * (2 * T) ^ (d - 1) ≤ (3 : ℝ) ^ d := by
      have hTd : h * T ^ (d - 1) = T⁻¹ := by
        dsimp [h]
        have hpow : T ^ d = T ^ (d - 1) * T := by
          rw [← pow_succ, show d - 1 + 1 = d by omega]
        rw [hpow, mul_inv]
        field_simp [hT_pos.ne']
      have h1 : (d : ℝ) * (2 * h) * (2 * T) ^ (d - 1) = (d : ℝ) * (2 : ℝ) ^ d * T⁻¹ := by
        rw [mul_pow]
        have h2d : (2 : ℝ) * (2 : ℝ) ^ (d - 1) = (2 : ℝ) ^ d := by
          rw [← pow_succ', show d - 1 + 1 = d by omega]
        calc (d : ℝ) * (2 * h) * ((2 : ℝ) ^ (d - 1) * T ^ (d - 1))
            = (d : ℝ) * (2 * (2 : ℝ) ^ (d - 1)) * (h * T ^ (d - 1)) := by ring
          _ = (d : ℝ) * (2 : ℝ) ^ d * T⁻¹ := by rw [h2d, hTd]
      rw [h1]
      have hTinv : T⁻¹ ≤ (1 / 2 : ℝ) := by
        rw [inv_le_comm₀ hT_pos (by norm_num)]; linarith
      have hd_le : (d : ℝ) * (2 : ℝ) ^ d * (1 / 2 : ℝ) ≤ (3 : ℝ) ^ d := by
        have h2d_eq : (d : ℝ) * (2 : ℝ) ^ d * (1 / 2 : ℝ) = (d : ℝ) * (2 : ℝ) ^ (d - 1) := by
          have hpow : (2 : ℝ) ^ d = (2 : ℝ) ^ (d - 1) * 2 := by
            rw [← pow_succ, show d - 1 + 1 = d by omega]
          rw [hpow]; ring
        rw [h2d_eq]
        have hind : ∀ n : ℕ, (n : ℝ) * (2 : ℝ) ^ (n - 1) ≤ (3 : ℝ) ^ n := by
          intro n
          induction n with
          | zero => norm_num
          | succ n ihn =>
            cases n with
            | zero => norm_num
            | succ m =>
              cases m with
              | zero => norm_num
              | succ k =>
                have hsub1 : (2 : ℝ) ^ (k + 1 + 1 + 1 - 1) = (2 : ℝ) ^ (k + 1 + 1 - 1) * 2 := by
                  rw [← pow_succ, show k + 1 + 1 - 1 + 1 = k + 1 + 1 + 1 - 1 by omega]
                have hsub2 : (3 : ℝ) ^ (k + 1 + 1 + 1) = (3 : ℝ) ^ (k + 1 + 1) * 3 := pow_succ _ _
                rw [hsub1, hsub2]
                have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
                have hpow_nn : 0 ≤ (2 : ℝ) ^ (k + 1 + 1 - 1) := by positivity
                have h1' : ((k + 1 + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (k + 1 + 1 - 1) ≤ (3 : ℝ) ^ (k + 1 + 1) := ihn
                have hcoeff : ((k + 1 + 1 + 1 : ℕ) : ℝ) * 2 ≤ ((k + 1 + 1 : ℕ) : ℝ) * 3 := by
                  push_cast; linarith
                have h2' : ((k + 1 + 1 + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ (k + 1 + 1 - 1) * 2) ≤
                    (((k + 1 + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (k + 1 + 1 - 1)) * 3 := by
                  nlinarith
                nlinarith
        exact hind d
      have hstep2 : (d : ℝ) * (2 : ℝ) ^ d * T⁻¹ ≤ (d : ℝ) * (2 : ℝ) ^ d * (1 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_left hTinv (by positivity)
      linarith
    linarith
  -- Upper bound on `S_B.ncard` via outer box `B^+ = ∏ [a' j - h, b' j + h]`
  have hupper : (S_B.ncard : ℝ) - ∏ j : Fin d, (b' j - a' j) ≤ C₁ * (Real.log (2 * T)) ^ d := by
    let aP : Fin d → ℝ := fun j => a' j - h
    let bP : Fin d → ℝ := fun j => b' j + h
    have hsideP : ∀ j : Fin d, 0 ≤ bP j - aP j ∧ bP j - aP j ≤ 2 * T := fun j => by
      dsimp [aP, bP]
      exact ⟨by linarith [(hside' j).1], by linarith [(hside' j).2]⟩
    have hdiscP := hC₀ T aP bP hT hsideP
    have hsum_ge : (S_B.ncard : ℝ) ≤
        ∑' n : Fin d → ℤ, ∏ j : Fin d, smoothBox1D (aP j) (bP j) h ((Γ.point n) j) := by
      have hterm_nn : ∀ n : Fin d → ℤ, 0 ≤ ∏ j : Fin d, smoothBox1D (aP j) (bP j) h ((Γ.point n) j) :=
        fun n => Finset.prod_nonneg fun j _ =>
          (smoothBox1D_le_one_and_sandwich (aP j) (bP j) h hh_pos (by linarith [(hsideP j).1])).2.1 _
      have hsum_fin : (S_B.ncard : ℝ) ≤
          ∑ n ∈ hS_B_fin.toFinset, ∏ j : Fin d, smoothBox1D (aP j) (bP j) h ((Γ.point n) j) := by
        calc (S_B.ncard : ℝ) = ∑ _n ∈ hS_B_fin.toFinset, (1 : ℝ) := by
              rw [Finset.sum_const, nsmul_eq_mul, mul_one, ← Set.ncard_coe_finset,
                Set.Finite.coe_toFinset]
          _ ≤ ∑ n ∈ hS_B_fin.toFinset, ∏ j : Fin d, smoothBox1D (aP j) (bP j) h ((Γ.point n) j) := by
              refine Finset.sum_le_sum fun n hn => ?_
              have hn' : n ∈ S_B := hS_B_fin.mem_toFinset.mp hn
              rw [← Finset.prod_const_one]
              refine Finset.prod_le_prod₀ (fun _ _ => zero_le_one) fun j _ => ?_
              exact (smoothBox1D_le_one_and_sandwich (a' j) (b' j) h hh_pos
                (by linarith [(hside' j).1])).1 ((Γ.point n) j) (hn' j)
      have hsummable : Summable (fun n : Fin d → ℤ =>
          ∏ j : Fin d, smoothBox1D (aP j) (bP j) h ((Γ.point n) j)) := by
        -- Compactly supported function on discrete lattice `Γ`
        have hB_det : Γ.basis.det ≠ 0 := by
          intro h0; have := Γ.det_abs_one; rw [h0, abs_zero] at this; norm_num at this
        have hB_unit : IsUnit Γ.basis.det := isUnit_iff_ne_zero.mpr hB_det
        let L : (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ) := Matrix.toLin'OfInv
          (Matrix.nonsing_inv_mul _ hB_unit) (Matrix.mul_nonsing_inv _ hB_unit)
        have hcomp : IsCompact (L.toContinuousLinearEquiv.toHomeomorph ⁻¹'
            (Set.univ.pi fun j : Fin d => Set.Icc (aP j - h) (bP j + h))) :=
          L.toContinuousLinearEquiv.toHomeomorph.isCompact_preimage.mpr
            (isCompact_univ_pi fun _ => isCompact_Icc)
        rcases hcomp.isBounded.subset_closedBall (0 : Fin d → ℝ) with ⟨r, hr⟩
        let R' : ℕ := Nat.ceil (max r 0) + 1
        let bigBox : Finset (Fin d → ℤ) :=
          Fintype.piFinset fun _ : Fin d => Finset.Icc (-(R' : ℤ)) (R' : ℤ)
        refine summable_of_ne_finset_zero (s := bigBox) fun n hn => ?_
        by_contra hne0
        apply hn
        have hmem_box : ∀ j : Fin d, (Γ.point n) j ∈ Set.Icc (aP j - h) (bP j + h) := by
          intro j
          have hne : smoothBox1D (aP j) (bP j) h ((Γ.point n) j) ≠ 0 := by
            intro h0; exact hne0 (Finset.prod_eq_zero (Finset.mem_univ j) h0)
          by_contra hnotu
          apply hne
          unfold smoothBox1D
          refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun y => ?_)
          show (Set.Icc (aP j) (bP j)).indicator (fun _ => (1 : ℝ)) ((Γ.point n) j - y) *
              (h⁻¹ * mollifier (y / h)) = 0
          by_cases hy : h ≤ |y|
          · have hdiv : (1 : ℝ) ≤ |y / h| := by
              rw [abs_div, abs_of_pos hh_pos, one_le_div hh_pos]; exact hy
            rw [mollifier_eq_zero_of_abs_ge _ hdiv, mul_zero, mul_zero]
          · push Not at hy
            have hnotmem : (Γ.point n) j - y ∉ Set.Icc (aP j) (bP j) := by
              rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnotu ⊢
              have hy_abs := abs_lt.mp hy
              rcases hnotu with h1 | h2
              · left; linarith
              · right; linarith
            simp [hnotmem]
        have hnorm : ‖(fun i : Fin d => (n i : ℝ))‖ ≤ r := by
          simpa [Metric.mem_closedBall, dist_zero_right] using
            hr (by simp only [Set.mem_preimage, Set.mem_univ_pi]; exact hmem_box)
        simp only [bigBox, Fintype.mem_piFinset, Finset.mem_Icc]
        intro j
        have hle_pi : |(n j : ℝ)| ≤ ‖(fun i : Fin d => (n i : ℝ))‖ := by
          simpa [Real.norm_eq_abs] using norm_le_pi_norm (fun i : Fin d => (n i : ℝ)) j
        have hj : |(n j : ℝ)| ≤ r := hle_pi.trans hnorm
        have hceil : max r 0 ≤ (Nat.ceil (max r 0) : ℝ) := Nat.le_ceil _
        have hrle : r ≤ max r 0 := le_max_left _ _
        have hj' : |n j| ≤ (R' : ℤ) := by
          have : |(n j : ℝ)| ≤ (R' : ℝ) := by dsimp [R']; push_cast; linarith
          exact_mod_cast this
        exact abs_le.mp hj'
      exact hsum_fin.trans (hsummable.sum_le_tsum _ fun n _ => hterm_nn n)
    have hvolP := hvol_diff (fun j => b' j - a' j) (fun j => bP j - aP j) hside'
      (fun j => ⟨by linarith [(hside' j).1], by dsimp [aP, bP]; linarith [(hside' j).2]⟩)
      (fun j => by
        have : (bP j - aP j) - (b' j - a' j) = 2 * h := by dsimp [aP, bP]; ring
        rw [this, abs_of_pos (by positivity)])
    have hdiscP' := (abs_le.mp hdiscP).2
    have hvolP' := (abs_le.mp hvolP).2
    have h3d : (3 : ℝ) ^ d ≤ (3 : ℝ) ^ d * (Real.log (2 * T)) ^ d :=
      le_mul_of_one_le_right (by positivity) hlog_pow_ge1
    dsimp [C₁]
    nlinarith [pow_nonneg (by linarith : 0 ≤ Real.log (2 * T)) d]
  -- Lower bound on `S_B.ncard`
  have hlower : -(C₁ * (Real.log (2 * T)) ^ d) ≤ (S_B.ncard : ℝ) - ∏ j : Fin d, (b' j - a' j) := by
    by_cases hthin : ∃ j₀ : Fin d, b' j₀ - a' j₀ ≤ 2 * h
    · rcases hthin with ⟨j₀, hj₀⟩
      have hvol_le1 : ∏ j : Fin d, (b' j - a' j) ≤ 1 := by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j₀)]
        have hrest : ∏ j ∈ Finset.univ.erase j₀, (b' j - a' j) ≤ T ^ (d - 1) := by
          calc ∏ j ∈ Finset.univ.erase j₀, (b' j - a' j)
              ≤ ∏ _j ∈ Finset.univ.erase j₀, T :=
                Finset.prod_le_prod₀ (fun j _ => (hside' j).1) fun j _ => (hside' j).2
            _ = T ^ (d - 1) := by
                rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _),
                  Finset.card_univ, Fintype.card_fin]
        have hTd : (2 * h) * T ^ (d - 1) = 2 / T := by
          dsimp [h]
          have hpow : T ^ d = T ^ (d - 1) * T := by
            rw [← pow_succ, show d - 1 + 1 = d by omega]
          rw [hpow, mul_inv]
          field_simp [hT_pos.ne']
        have h2T : 2 / T ≤ 1 := by rw [div_le_one hT_pos]; exact hT
        calc (b' j₀ - a' j₀) * ∏ j ∈ Finset.univ.erase j₀, (b' j - a' j)
            ≤ (2 * h) * T ^ (d - 1) :=
              mul_le_mul hj₀ hrest (Finset.prod_nonneg fun j _ => (hside' j).1) (by positivity)
          _ = 2 / T := hTd
          _ ≤ 1 := h2T
      have hC1_ge1 : (1 : ℝ) ≤ C₁ * (Real.log (2 * T)) ^ d := by
        have hC1_gt1 : 1 ≤ C₁ := by dsimp [C₁]; linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 3) d]
        exact one_le_mul_of_one_le_of_one_le hC1_gt1 hlog_pow_ge1
      linarith [Nat.cast_nonneg (α := ℝ) S_B.ncard]
    · push Not at hthin
      let aM : Fin d → ℝ := fun j => a' j + h
      let bM : Fin d → ℝ := fun j => b' j - h
      have hsideM : ∀ j : Fin d, 0 ≤ bM j - aM j ∧ bM j - aM j ≤ 2 * T := fun j => by
        dsimp [aM, bM]
        exact ⟨by linarith [hthin j], by linarith [(hside' j).2]⟩
      have hdiscM := hC₀ T aM bM hT hsideM
      have hsum_le :
          (∑' n : Fin d → ℤ, ∏ j : Fin d, smoothBox1D (aM j) (bM j) h ((Γ.point n) j)) ≤
            (S_B.ncard : ℝ) := by
        rw [tsum_eq_sum (s := hS_B_fin.toFinset)]
        · calc ∑ n ∈ hS_B_fin.toFinset, ∏ j : Fin d, smoothBox1D (aM j) (bM j) h ((Γ.point n) j)
              ≤ ∑ _n ∈ hS_B_fin.toFinset, (1 : ℝ) := by
                refine Finset.sum_le_sum fun n hn => ?_
                have hn' : n ∈ S_B := hS_B_fin.mem_toFinset.mp hn
                rw [← Finset.prod_const_one]
                refine Finset.prod_le_prod₀ (fun j _ =>
                  (smoothBox1D_le_one_and_sandwich (aM j) (bM j) h hh_pos
                    (by linarith [(hsideM j).1])).2.1 _) fun j _ => ?_
                have hle := (smoothBox1D_le_one_and_sandwich (a' j) (b' j) h hh_pos
                  (by linarith [(hside' j).1])).2.2 ((Γ.point n) j) (by linarith [hthin j])
                have hmem : (Γ.point n) j ∈ Set.Icc (a' j) (b' j) := hn' j
                simpa [aM, bM, hmem] using hle
            _ = (S_B.ncard : ℝ) := by
                rw [Finset.sum_const, nsmul_eq_mul, mul_one, ← Set.ncard_coe_finset,
                  Set.Finite.coe_toFinset]
        · intro n hn
          have hnot : n ∉ S_B := fun hmem => hn (hS_B_fin.mem_toFinset.mpr hmem)
          simp only [S_B, Set.mem_ofPred_eq, not_forall] at hnot
          rcases hnot with ⟨j, hj⟩
          refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
          have hle := (smoothBox1D_le_one_and_sandwich (a' j) (b' j) h hh_pos
            (by linarith [(hside' j).1])).2.2 ((Γ.point n) j) (by linarith [hthin j])
          have hle0 : smoothBox1D (aM j) (bM j) h ((Γ.point n) j) ≤ 0 := by
            simpa [aM, bM, hj] using hle
          have hnn := (smoothBox1D_le_one_and_sandwich (aM j) (bM j) h hh_pos
            (by linarith [(hsideM j).1])).2.1 ((Γ.point n) j)
          linarith
      have hvolM := hvol_diff (fun j => b' j - a' j) (fun j => bM j - aM j) hside'
        (fun j => ⟨by linarith [hthin j], by dsimp [aM, bM]; linarith [(hside' j).2]⟩)
        (fun j => by
          have : (bM j - aM j) - (b' j - a' j) = -(2 * h) := by dsimp [aM, bM]; ring
          rw [this, abs_neg, abs_of_pos (by positivity)])
      have hdiscM' := (abs_le.mp hdiscM).1
      have hvolM' := (abs_le.mp hvolM).1
      have h3d : (3 : ℝ) ^ d ≤ (3 : ℝ) ^ d * (Real.log (2 * T)) ^ d :=
        le_mul_of_one_le_right (by positivity) hlog_pow_ge1
      dsimp [C₁]
      nlinarith [pow_nonneg (by linarith : 0 ≤ Real.log (2 * T)) d]
  exact abs_le.mpr ⟨hlower, hupper⟩

/-- Target 05 (Lemmas 5.1 and 5.2, eqs. (5.2)--(5.10), 100% unconditional):
(1) For every `d ≥ 2` and `m₀ ≥ 2`, the monic integer polynomial
    `P_{m₀}(X) = ∏_{j=1}^d (X - 2 m₀ j) - 2` is irreducible over `ℚ` (Eisenstein at `p = 2`)
    and has `d` distinct real roots;
(2) Density in `SL_d^±(ℝ)` of unit-covolume lattices `Γ ⊂ ℝ^d` whose dual lattice `Γ^*`
    obeys a uniform coordinate-product floor `∏_{j=1}^d |k_j| ≥ c_Γ > 0` for all `k ∈ Γ^* \ {0}`;
(3) Uniform polylogarithmic box discrepancy `|#((α Γ + x) ∩ B) - α^(-d) |B|| ≤ C_1 log^d(2 T)`
    for all `T ≥ 2`, `α ≥ 1`, `x ∈ ℝ^d`, and axis-aligned boxes `B` of side lengths in `[0, T]`. -/
theorem t05_dual_lattice_floor_and_box_discrepancy :
    (∀ (d m₀ : ℕ), 2 ≤ d → 2 ≤ m₀ →
      let P : Polynomial ℤ :=
        (∏ j : Fin d, (Polynomial.X - Polynomial.C (2 * (m₀ : ℤ) * ((j.1 : ℤ) + 1)))) -
          Polynomial.C 2
      Irreducible (Polynomial.map (Int.castRingHom ℚ) P) ∧
      ∃ r : Fin d → ℝ, StrictMono r ∧
        ∀ j : Fin d, Polynomial.aeval (r j) P = 0) ∧
    (∀ (d : ℕ) (B : Matrix (Fin d) (Fin d) ℝ) (ε : ℝ),
      2 ≤ d → |B.det| = 1 → 0 < ε →
      ∃ (Γ : UnitLattice d) (cΓ : ℝ), 0 < cΓ ∧
        (∀ i j : Fin d, |Γ.basis i j - B i j| < ε) ∧
        (∀ n : Fin d → ℤ, n ≠ 0 → cΓ ≤ ∏ j : Fin d, |(Γ.dual.point n) j|)) ∧
    (∀ (d : ℕ) (Γ : UnitLattice d) (cΓ : ℝ),
      2 ≤ d → 0 < cΓ →
      (∀ n : Fin d → ℤ, n ≠ 0 → cΓ ≤ ∏ j : Fin d, |(Γ.dual.point n) j|) →
      ∃ C₁ : ℝ, 0 < C₁ ∧
        ∀ (T α : ℝ) (x : Euc d) (a b : Fin d → ℝ),
          2 ≤ T → 1 ≤ α →
          (∀ j : Fin d, 0 ≤ b j - a j ∧ b j - a j ≤ T) →
          |((Set.ncard { n : Fin d → ℤ |
              ∀ j : Fin d, a j ≤ α * (Γ.point n) j + x j ∧
                α * (Γ.point n) j + x j ≤ b j } : ℝ) -
            α ^ (-(d : ℝ)) * ∏ j : Fin d, (b j - a j))| ≤
            C₁ * (Real.log (2 * T)) ^ d) := by
  refine ⟨?_, t05_part2, t05_part3⟩
  intro d m₀ hd hm
  exact ⟨eisensteinPoly_irreducible_rat d m₀ hd, eisensteinPoly_real_roots d m₀ hd hm⟩

end SphericalCrystallization
