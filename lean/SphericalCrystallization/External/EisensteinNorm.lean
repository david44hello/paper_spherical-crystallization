/-
Copyright (c) 2026 Google LLC and the contributors of the repository google-deepmind/formal-papers.
Released under the Apache License 2.0; see LICENSE.
Source: https://github.com/google-deepmind/formal-papers, PaperLib/NumberTheory/Zsqrtd/EisensteinNormRepresentation.lean.
Changes: one theorem left out, adapted to Lean 4.35.
-/
module

public import SphericalCrystallization.External.EisensteinPrimes
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Set.Card
import Mathlib.Tactic

/-! # The number of representations of an integer by a² + ab + b² -/

public section

namespace QuadraticAlgebra.EisensteinInt

/-! ### Representation sets, finiteness, and norm-element correspondence -/

/-- The set of integer solutions $(a, b) \in \mathbb{Z}^2$ to $a^2 + ab + b^2 = n$. -/
@[expose] def normRepSet (n : ℕ) : Set (ℤ × ℤ) :=
  {p : ℤ × ℤ | p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2 = n}

/-- Membership characterization for `EisensteinInt.normRepSet`. -/
@[simp] theorem mem_normRepSet {n : ℕ} {p : ℤ × ℤ} :
    p ∈ normRepSet n ↔ p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2 = n := Iff.rfl

/-- The set of Eisenstein integers $z \in \mathbb{Z}[\omega]$ with natural norm
$N_{\mathbb{N}}(z) = n$. -/
@[expose] def normElementSet (n : ℕ) : Set EisensteinInt :=
  {z : EisensteinInt | natNorm z = n}

/-- Membership characterization for `EisensteinInt.normElementSet`. -/
@[simp] theorem mem_normElementSet {n : ℕ} {z : EisensteinInt} :
    z ∈ normElementSet n ↔ natNorm z = n := Iff.rfl

/-- The number of integer solutions $(a, b) \in \mathbb{Z}^2$ to $a^2 + ab + b^2 = n$. -/
@[expose] noncomputable def normRepCount (n : ℕ) : ℕ :=
  (normRepSet n).ncard

/-- Definitional formula for `EisensteinInt.normRepCount`. -/
lemma normRepCount_def (n : ℕ) : normRepCount n = (normRepSet n).ncard := rfl

private lemma abs_le_four_mul_of_sq_le_four_mul {t : ℤ} {n : ℕ} (h : t ^ 2 ≤ 4 * (n : ℤ)) :
    -4 * (n : ℤ) ≤ t ∧ t ≤ 4 * (n : ℤ) := by
  have h1 : |t| ≤ |t| ^ 2 := by
    rcases eq_or_ne |t| 0 with h0 | hne
    · simp [h0]
    · have hpos : 1 ≤ |t| := by
        have := abs_nonneg t
        omega
      nlinarith
  have h2 : |t| ^ 2 ≤ 4 * (n : ℤ) := by rw [sq_abs]; exact h
  have h3 : |t| ≤ 4 * (n : ℤ) := le_trans h1 h2
  rcases abs_cases t with ⟨ht, _⟩ | ⟨ht, _⟩ <;> omega

/-- For every positive $n \in \mathbb{N}$, `normRepSet n` is finite. -/
theorem normRepSet_finite {n : ℕ} (hn : 0 < n) : (normRepSet n).Finite := by
  let B : Finset (ℤ × ℤ) :=
    (Finset.Icc (-4 * (n : ℤ)) (4 * (n : ℤ))) ×ˢ (Finset.Icc (-4 * (n : ℤ)) (4 * (n : ℤ)))
  refine B.finite_toSet.subset fun p hp ↦ ?_
  rw [mem_normRepSet] at hp
  have h4 : (2 * p.1 + p.2) ^ 2 + 3 * p.2 ^ 2 = 4 * (n : ℤ) := by
    have := four_mul_norm_eq ⟨p.1, p.2⟩
    rw [norm_mk] at this
    linarith
  have hb_sq : p.2 ^ 2 ≤ 4 * (n : ℤ) := by nlinarith [sq_nonneg (2 * p.1 + p.2)]
  have hab_sq : (2 * p.1 + p.2) ^ 2 ≤ 4 * (n : ℤ) := by nlinarith [sq_nonneg p.2]
  have hb := abs_le_four_mul_of_sq_le_four_mul hb_sq
  have hab := abs_le_four_mul_of_sq_le_four_mul hab_sq
  simp only [B, Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_Icc]
  exact ⟨⟨by omega, by omega⟩, hb⟩

/-- Equivalence between `normRepSet n` and `normElementSet n` via `(a, b) ↦ ⟨a, b⟩`. -/
def normRepEquivNormElement (n : ℕ) : normRepSet n ≃ normElementSet n where
  toFun p := ⟨⟨p.val.1, p.val.2⟩, by
    rw [mem_normElementSet, ← Int.ofNat_inj, coe_natNorm, norm_mk]
    exact p.property⟩
  invFun z := ⟨(z.val.re, z.val.im), by
    rw [mem_normRepSet, ← norm_eq, ← coe_natNorm]
    exact congr_arg Nat.cast z.property⟩
  left_inv p := by ext <;> rfl
  right_inv z := by ext <;> rfl

/-- For every positive $n \in \mathbb{N}$, `normElementSet n` is finite. -/
theorem normElementSet_finite {n : ℕ} (hn : 0 < n) : (normElementSet n).Finite :=
  (normRepSet_finite hn).of_equiv _ (normRepEquivNormElement n)

/-- `normRepCount n` equals `(normElementSet n).ncard`. -/
theorem normRepCount_eq_ncard_normElementSet (n : ℕ) :
    normRepCount n = (normElementSet n).ncard := by
  rw [normRepCount_def]
  exact Set.ncard_congr (fun p _ ↦ (⟨p.1, p.2⟩ : EisensteinInt))
    (fun p hp ↦ by
      rw [mem_normElementSet, ← Int.ofNat_inj, coe_natNorm, norm_mk]
      exact hp)
    (fun p q _ _ hpq ↦ by
      ext
      · exact congr_arg QuadraticAlgebra.re hpq
      · exact congr_arg QuadraticAlgebra.im hpq)
    (fun z hz ↦ ⟨(z.re, z.im), by
      rw [mem_normRepSet, ← norm_eq, ← coe_natNorm]
      exact congr_arg Nat.cast hz, by ext <;> rfl⟩)

/-! ### Prime-power reduction laws -/

/-- There are $6$ representations of $1$ as $a^2 + ab + b^2$. -/
theorem normRepCount_one : normRepCount 1 = 6 := by
  rw [normRepCount_eq_ncard_normElementSet]
  have hset : normElementSet 1 = (unitFinset : Set EisensteinInt) := by
    ext z
    simp only [mem_normElementSet, natNorm_eq_one_iff, Finset.mem_coe, mem_unitFinset_iff_isUnit]
  rw [hset, Set.ncard_coe_finset, card_unitFinset]

private lemma one_add_omega_dvd_of_three_dvd_natNorm {w : EisensteinInt}
    (h3 : 3 ∣ natNorm w) : (1 + (ω : EisensteinInt)) ∣ w := by
  let := isDomain
  let := uniqueFactorizationMonoid
  have hdvd_norm : (1 + (ω : EisensteinInt)) ∣ ((natNorm w : ℕ) : EisensteinInt) := by
    have h1 : (1 + (ω : EisensteinInt)) ∣ (3 : EisensteinInt) := by
      rw [three_eq_mul_sq]
      exact dvd_mul_of_dvd_right (dvd_pow_self _ (by decide)) _
    rcases h3 with ⟨k, hk⟩
    refine h1.trans ⟨(k : EisensteinInt), ?_⟩
    calc
      ((natNorm w : ℕ) : EisensteinInt) = ((3 * k : ℕ) : EisensteinInt) := by rw [hk]
      _ = (3 : EisensteinInt) * (k : EisensteinInt) := Nat.cast_mul 3 k
  have hprod : ((natNorm w : ℕ) : EisensteinInt) = w * star w := by
    rw [← Int.cast_natCast, coe_natNorm, mul_star_eq_norm]
  rw [hprod] at hdvd_norm
  rcases prime_one_add_omega.dvd_or_dvd hdvd_norm with h1 | h2
  · exact h1
  · rcases h2 with ⟨u, hu⟩
    have hstar : w = star (1 + (ω : EisensteinInt)) * star u := by
      have := congr_arg star hu
      simpa [star_mul, mul_comm] using this
    have hconj_eq : star (1 + (ω : EisensteinInt)) =
        (1 + (ω : EisensteinInt)) * (-(ω : EisensteinInt) ^ 2) := by
      ext <;> decide
    refine ⟨-(ω : EisensteinInt) ^ 2 * star u, ?_⟩
    rw [hstar, hconj_eq]; ring

/-- Multiplying $m \in \mathbb{N}$ by $3$ preserves `normRepCount`:
`normRepCount (3 * m) = normRepCount m`. -/
theorem normRepCount_three_mul (m : ℕ) :
    normRepCount (3 * m) = normRepCount m := by
  let := isDomain
  rw [normRepCount_eq_ncard_normElementSet, normRepCount_eq_ncard_normElementSet]
  have h1ω_norm : natNorm (1 + (ω : EisensteinInt)) = 3 := by decide
  have h1ω_ne : (1 + (ω : EisensteinInt)) ≠ 0 := prime_one_add_omega.ne_zero
  symm
  refine Set.ncard_congr (fun z _ ↦ (1 + (ω : EisensteinInt)) * z)
    (fun z hz ↦ by
      rw [mem_normElementSet, map_mul, h1ω_norm, hz])
    (fun z₁ z₂ _ _ h ↦ mul_left_cancel₀ h1ω_ne h)
    (fun w hw ↦ ?_)
  rw [mem_normElementSet] at hw
  obtain ⟨z, rfl⟩ := one_add_omega_dvd_of_three_dvd_natNorm ⟨m, hw⟩
  refine ⟨z, ?_, rfl⟩
  rw [mem_normElementSet]
  rw [map_mul, h1ω_norm] at hw
  exact Nat.mul_left_cancel (by decide : 0 < 3) hw

private lemma inert_prime_dvd_of_dvd_natNorm {q : ℕ} (hq : q.Prime) (hq3 : q % 3 = 2)
    {w : EisensteinInt} (hqw : q ∣ natNorm w) : (q : EisensteinInt) ∣ w := by
  let := isDomain
  let := uniqueFactorizationMonoid
  have hdvd_norm : (q : EisensteinInt) ∣ ((natNorm w : ℕ) : EisensteinInt) := by
    rcases hqw with ⟨k, hk⟩
    refine ⟨(k : EisensteinInt), ?_⟩
    calc
      ((natNorm w : ℕ) : EisensteinInt) = ((q * k : ℕ) : EisensteinInt) := by rw [hk]
      _ = (q : EisensteinInt) * (k : EisensteinInt) := Nat.cast_mul q k
  have hprod : ((natNorm w : ℕ) : EisensteinInt) = w * star w := by
    rw [← Int.cast_natCast, coe_natNorm, mul_star_eq_norm]
  rw [hprod] at hdvd_norm
  rcases (prime_intCast_of_mod_three_eq_two hq hq3).dvd_or_dvd hdvd_norm with h1 | h2
  · exact h1
  · rcases h2 with ⟨u, hu⟩
    refine ⟨star u, ?_⟩
    have := congr_arg star hu
    simpa [star_mul, mul_comm] using this

/-- If a prime $q \equiv 2 \pmod 3$ divides $m > 0$ with $q^2 \nmid m$, then
`normRepCount m = 0`. -/
theorem normRepCount_eq_zero_of_inert_dvd_of_not_sq_dvd {q m : ℕ} (hm : 0 < m)
    (hq : q.Prime) (hq3 : q % 3 = 2) (hqm : q ∣ m) (hq2m : ¬ q ^ 2 ∣ m) :
    normRepCount m = 0 := by
  rw [normRepCount_eq_ncard_normElementSet, Set.ncard_eq_zero (normElementSet_finite hm)]
  ext w
  simp only [mem_normElementSet, Set.mem_empty_iff_false, iff_false]
  intro hw
  have hqw : q ∣ natNorm w := hw ▸ hqm
  obtain ⟨z, rfl⟩ := inert_prime_dvd_of_dvd_natNorm hq hq3 hqw
  apply hq2m
  refine ⟨natNorm z, ?_⟩
  rw [← hw, map_mul, natNorm_natCast]

/-- Multiplying $m \in \mathbb{N}$ by $q^2$ for a prime $q \equiv 2 \pmod 3$ preserves
`normRepCount`. -/
theorem normRepCount_inert_sq_mul {q : ℕ} (hq : q.Prime) (hq3 : q % 3 = 2) (m : ℕ) :
    normRepCount (q ^ 2 * m) = normRepCount m := by
  let := isDomain
  rw [normRepCount_eq_ncard_normElementSet, normRepCount_eq_ncard_normElementSet]
  have hq_ne : (q : EisensteinInt) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
  symm
  refine Set.ncard_congr (fun z _ ↦ (q : EisensteinInt) * z)
    (fun z hz ↦ by
      rw [mem_normElementSet, map_mul, natNorm_natCast, hz])
    (fun z₁ z₂ _ _ h ↦ mul_left_cancel₀ hq_ne h)
    (fun w hw ↦ ?_)
  rw [mem_normElementSet] at hw
  have hqw : q ∣ natNorm w := ⟨q * m, by rw [hw]; ring⟩
  obtain ⟨z, rfl⟩ := inert_prime_dvd_of_dvd_natNorm hq hq3 hqw
  refine ⟨z, ?_, rfl⟩
  rw [mem_normElementSet]
  rw [map_mul, natNorm_natCast] at hw
  exact Nat.mul_left_cancel (pow_pos hq.pos 2) hw

private lemma split_prime_pow_dvd_of_pow_dvd_natNorm {p : ℕ} (hp : p.Prime)
    {ρ : EisensteinInt} (hρ_prime : Prime ρ) (hρ_norm : ρ.norm = p) :
    ∀ (r : ℕ) {w : EisensteinInt}, p ^ r ∣ natNorm w →
      ∃ a b : ℕ, a + b = r ∧ ρ ^ a * star ρ ^ b ∣ w := by
  let := isDomain
  let := uniqueFactorizationMonoid
  have hρ_nat : natNorm ρ = p := by
    rw [← Int.ofNat_inj, coe_natNorm, hρ_norm]
  have hstar_nat : natNorm (star ρ) = p := by
    rw [← Int.ofNat_inj, coe_natNorm, norm_star, hρ_norm]
  have hp_eq : (p : EisensteinInt) = ρ * star ρ := by
    rw [mul_star_eq_norm, hρ_norm]; rfl
  intro r
  induction r with
  | zero =>
    intro w _
    exact ⟨0, 0, rfl, by simp⟩
  | succ r ih =>
    intro w hpr1
    have hpr : p ^ r ∣ natNorm w := dvd_trans (pow_dvd_pow p (Nat.le_succ r)) hpr1
    obtain ⟨a, b, hab, w', hw'⟩ := ih hpr
    have hnorm_w : natNorm w = p ^ r * natNorm w' := by
      rw [hw', map_mul, map_mul, map_pow, map_pow, hρ_nat, hstar_nat, ← pow_add, hab]
    have hp_dvd_w' : p ∣ natNorm w' := by
      rcases hpr1 with ⟨c, hc⟩
      refine ⟨c, ?_⟩
      have hmul : p ^ r * natNorm w' = p ^ r * (p * c) := by
        calc
          p ^ r * natNorm w' = natNorm w := hnorm_w.symm
          _ = p ^ (r + 1) * c := hc
          _ = p ^ r * (p * c) := by rw [pow_succ]; ring
      exact Nat.mul_left_cancel (pow_pos hp.pos r) hmul
    have hρ_dvd_prod : ρ ∣ w' * star w' := by
      have hdvd1 : ρ ∣ (p : EisensteinInt) := ⟨star ρ, hp_eq⟩
      rcases hp_dvd_w' with ⟨c, hc⟩
      have hdvd3 : (p : EisensteinInt) ∣ ((natNorm w' : ℕ) : EisensteinInt) := by
        refine ⟨(c : EisensteinInt), ?_⟩
        calc
          ((natNorm w' : ℕ) : EisensteinInt) = ((p * c : ℕ) : EisensteinInt) := by rw [hc]
          _ = (p : EisensteinInt) * (c : EisensteinInt) := Nat.cast_mul p c
      have hprod : ((natNorm w' : ℕ) : EisensteinInt) = w' * star w' := by
        rw [← Int.cast_natCast, coe_natNorm, mul_star_eq_norm]
      rw [← hprod]
      exact hdvd1.trans hdvd3
    rcases hρ_prime.dvd_or_dvd hρ_dvd_prod with h1 | h2
    · rcases h1 with ⟨u, rfl⟩
      refine ⟨a + 1, b, by omega, ⟨u, ?_⟩⟩
      calc
        w = (ρ ^ a * ρ) * star ρ ^ b * u := by rw [hw']; ring
        _ = ρ ^ (a + 1) * star ρ ^ b * u := by simp only [pow_succ]
    · rcases h2 with ⟨u, hu⟩
      have hw'_eq : w' = star ρ * star u := by
        have := congr_arg star hu
        simpa [star_mul, mul_comm] using this
      refine ⟨a, b + 1, by omega, ⟨star u, ?_⟩⟩
      calc
        w = ρ ^ a * (star ρ ^ b * star ρ) * star u := by rw [hw', hw'_eq]; ring
        _ = ρ ^ a * star ρ ^ (b + 1) * star u := by simp only [pow_succ]

/-- Multiplying $m > 0$ ($p \nmid m$) by $p^k$ for a prime $p \equiv 1 \pmod 3$ multiplies
`normRepCount` by $k + 1$. -/
theorem normRepCount_split_prime_pow_mul {p k m : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1)
    (hpm : ¬ p ∣ m) (hm : 0 < m) :
    normRepCount (p ^ k * m) = (k + 1) * normRepCount m := by
  let := isDomain
  let := uniqueFactorizationMonoid
  rw [normRepCount_eq_ncard_normElementSet, normRepCount_eq_ncard_normElementSet]
  obtain ⟨ρ, hρ_prime, hρ_norm, _, hnot_assoc⟩ :=
    exists_prime_splitting_of_mod_three_eq_one hp hp3
  have hρ_nat : natNorm ρ = p := by
    rw [← Int.ofNat_inj, coe_natNorm, hρ_norm]
  have hstar_nat : natNorm (star ρ) = p := by
    rw [← Int.ofNat_inj, coe_natNorm, norm_star, hρ_norm]
  have hstar_prime : Prime (star ρ) := prime_of_prime_natNorm (hstar_nat ▸ hp)
  have hρ_ne : ρ ≠ 0 := hρ_prime.ne_zero
  have hstar_ne : star ρ ≠ 0 := hstar_prime.ne_zero
  let S : Set (Fin (k + 1) × EisensteinInt) := Set.univ ×ˢ normElementSet m
  have hS_fin : S.Finite := Set.finite_univ.prod (normElementSet_finite hm)
  have hS_card : S.ncard = (k + 1) * (normElementSet m).ncard := by
    rw [Set.ncard_prod]
    simp
  rw [← hS_card]
  symm
  refine Set.ncard_congr
    (fun pair _ ↦ ρ ^ (pair.fst : ℕ) * star ρ ^ (k - (pair.fst : ℕ)) * pair.snd)
    (fun pair hpair ↦ ?_)
    (fun pair₁ pair₂ hpair₁ hpair₂ heq ↦ ?_)
    (fun w hw ↦ ?_)
  · simp only [S, Set.mem_prod, Set.mem_univ, true_and, mem_normElementSet] at hpair ⊢
    rw [map_mul, map_mul, map_pow, map_pow, hρ_nat, hstar_nat, hpair, ← pow_add,
      Nat.add_sub_of_le (Nat.le_of_lt_succ pair.fst.isLt)]
  · simp only [S, Set.mem_prod, Set.mem_univ, true_and, mem_normElementSet] at hpair₁ hpair₂
    have hnot_dvd_ρ : ∀ z : EisensteinInt, natNorm z = m → ¬ (ρ ∣ z) := by
      intro z hz hρz
      rcases hρz with ⟨u, rfl⟩
      apply hpm
      refine ⟨natNorm u, ?_⟩
      rw [← hz, map_mul, hρ_nat]
    have hi_eq : (pair₁.fst : ℕ) = (pair₂.fst : ℕ) := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hcancel : star ρ ^ ((pair₂.fst : ℕ) - (pair₁.fst : ℕ)) * pair₁.snd =
            ρ ^ ((pair₂.fst : ℕ) - (pair₁.fst : ℕ)) * pair₂.snd := by
          have hpow1 :
              (pair₁.fst : ℕ) + ((pair₂.fst : ℕ) - (pair₁.fst : ℕ)) = (pair₂.fst : ℕ) := by
            omega
          have hpow2 :
              (k - (pair₂.fst : ℕ)) + ((pair₂.fst : ℕ) - (pair₁.fst : ℕ)) =
                k - (pair₁.fst : ℕ) := by
            omega
          have hmul : (ρ ^ (pair₁.fst : ℕ) * star ρ ^ (k - (pair₂.fst : ℕ))) *
              (star ρ ^ ((pair₂.fst : ℕ) - (pair₁.fst : ℕ)) * pair₁.snd) =
              (ρ ^ (pair₁.fst : ℕ) * star ρ ^ (k - (pair₂.fst : ℕ))) *
              (ρ ^ ((pair₂.fst : ℕ) - (pair₁.fst : ℕ)) * pair₂.snd) := by
            calc
              (ρ ^ (pair₁.fst : ℕ) * star ρ ^ (k - (pair₂.fst : ℕ))) *
                  (star ρ ^ ((pair₂.fst : ℕ) - (pair₁.fst : ℕ)) * pair₁.snd)
                = ρ ^ (pair₁.fst : ℕ) * (star ρ ^ (k - (pair₂.fst : ℕ)) *
                    star ρ ^ ((pair₂.fst : ℕ) - (pair₁.fst : ℕ))) * pair₁.snd := by ring
              _ = ρ ^ (pair₁.fst : ℕ) * star ρ ^ (k - (pair₁.fst : ℕ)) * pair₁.snd := by
                    rw [← pow_add, hpow2]
              _ = ρ ^ (pair₂.fst : ℕ) * star ρ ^ (k - (pair₂.fst : ℕ)) * pair₂.snd := heq
              _ = (ρ ^ (pair₁.fst : ℕ) * ρ ^ ((pair₂.fst : ℕ) - (pair₁.fst : ℕ))) *
                    star ρ ^ (k - (pair₂.fst : ℕ)) * pair₂.snd := by rw [← pow_add, hpow1]
              _ = (ρ ^ (pair₁.fst : ℕ) * star ρ ^ (k - (pair₂.fst : ℕ))) *
                    (ρ ^ ((pair₂.fst : ℕ) - (pair₁.fst : ℕ)) * pair₂.snd) := by ring
          exact mul_left_cancel₀ (mul_ne_zero (pow_ne_zero _ hρ_ne) (pow_ne_zero _ hstar_ne)) hmul
        have hρ_dvd : ρ ∣ star ρ ^ ((pair₂.fst : ℕ) - (pair₁.fst : ℕ)) * pair₁.snd := by
          rw [hcancel]
          exact dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
        rcases hρ_prime.dvd_or_dvd hρ_dvd with hpow | hq1
        · exact hnot_assoc (hρ_prime.associated_of_dvd hstar_prime (hρ_prime.dvd_of_dvd_pow hpow))
        · exact hnot_dvd_ρ pair₁.snd hpair₁ hq1
      · have hcancel : ρ ^ ((pair₁.fst : ℕ) - (pair₂.fst : ℕ)) * pair₁.snd =
            star ρ ^ ((pair₁.fst : ℕ) - (pair₂.fst : ℕ)) * pair₂.snd := by
          have hpow1 :
              (pair₂.fst : ℕ) + ((pair₁.fst : ℕ) - (pair₂.fst : ℕ)) = (pair₁.fst : ℕ) := by
            omega
          have hpow2 :
              (k - (pair₁.fst : ℕ)) + ((pair₁.fst : ℕ) - (pair₂.fst : ℕ)) =
                k - (pair₂.fst : ℕ) := by
            omega
          have hmul : (ρ ^ (pair₂.fst : ℕ) * star ρ ^ (k - (pair₁.fst : ℕ))) *
              (ρ ^ ((pair₁.fst : ℕ) - (pair₂.fst : ℕ)) * pair₁.snd) =
              (ρ ^ (pair₂.fst : ℕ) * star ρ ^ (k - (pair₁.fst : ℕ))) *
              (star ρ ^ ((pair₁.fst : ℕ) - (pair₂.fst : ℕ)) * pair₂.snd) := by
            calc
              (ρ ^ (pair₂.fst : ℕ) * star ρ ^ (k - (pair₁.fst : ℕ))) *
                  (ρ ^ ((pair₁.fst : ℕ) - (pair₂.fst : ℕ)) * pair₁.snd)
                = (ρ ^ (pair₂.fst : ℕ) * ρ ^ ((pair₁.fst : ℕ) - (pair₂.fst : ℕ))) *
                    star ρ ^ (k - (pair₁.fst : ℕ)) * pair₁.snd := by ring
              _ = ρ ^ (pair₁.fst : ℕ) * star ρ ^ (k - (pair₁.fst : ℕ)) * pair₁.snd := by
                    rw [← pow_add, hpow1]
              _ = ρ ^ (pair₂.fst : ℕ) * star ρ ^ (k - (pair₂.fst : ℕ)) * pair₂.snd := heq
              _ = ρ ^ (pair₂.fst : ℕ) * (star ρ ^ (k - (pair₁.fst : ℕ)) *
                    star ρ ^ ((pair₁.fst : ℕ) - (pair₂.fst : ℕ))) * pair₂.snd := by
                    rw [← pow_add, hpow2]
              _ = (ρ ^ (pair₂.fst : ℕ) * star ρ ^ (k - (pair₁.fst : ℕ))) *
                    (star ρ ^ ((pair₁.fst : ℕ) - (pair₂.fst : ℕ)) * pair₂.snd) := by ring
          exact mul_left_cancel₀ (mul_ne_zero (pow_ne_zero _ hρ_ne) (pow_ne_zero _ hstar_ne)) hmul
        have hρ_dvd : ρ ∣ star ρ ^ ((pair₁.fst : ℕ) - (pair₂.fst : ℕ)) * pair₂.snd := by
          rw [← hcancel]
          exact dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
        rcases hρ_prime.dvd_or_dvd hρ_dvd with hpow | hq2
        · exact hnot_assoc (hρ_prime.associated_of_dvd hstar_prime (hρ_prime.dvd_of_dvd_pow hpow))
        · exact hnot_dvd_ρ pair₂.snd hpair₂ hq2
    have hfin_eq : pair₁.fst = pair₂.fst := Fin.ext hi_eq
    rw [hfin_eq] at heq
    have hz_eq : pair₁.snd = pair₂.snd :=
      mul_left_cancel₀ (mul_ne_zero (pow_ne_zero _ hρ_ne) (pow_ne_zero _ hstar_ne)) heq
    exact Prod.ext hfin_eq hz_eq
  · rw [mem_normElementSet] at hw
    obtain ⟨a, b, hab, z₀, hz₀⟩ := split_prime_pow_dvd_of_pow_dvd_natNorm hp hρ_prime hρ_norm k
      ⟨m, hw⟩
    have hb_eq : b = k - a := by omega
    subst hb_eq
    have ha_lt : a < k + 1 := by omega
    have hz₀_norm : natNorm z₀ = m := by
      have hmul : p ^ k * natNorm z₀ = p ^ k * m := by
        calc
          p ^ k * natNorm z₀ = p ^ (a + (k - a)) * natNorm z₀ := by rw [hab]
          _ = natNorm (ρ ^ a * star ρ ^ (k - a) * z₀) := by
                rw [map_mul, map_mul, map_pow, map_pow, hρ_nat, hstar_nat, pow_add]
          _ = natNorm w := by rw [← hz₀]
          _ = p ^ k * m := hw
      exact Nat.mul_left_cancel (pow_pos hp.pos k) hmul
    refine ⟨(⟨a, ha_lt⟩, z₀), ?_, hz₀.symm⟩
    simp [S, hz₀_norm]

/-! ### Euler–Gauss norm representation theorem -/

private lemma normRepCount_three_pow_mul (k m : ℕ) :
    normRepCount (3 ^ k * m) = normRepCount m := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      normRepCount (3 ^ (k + 1) * m) = normRepCount (3 * (3 ^ k * m)) := by
        rw [pow_succ]; ring_nf
      _ = normRepCount (3 ^ k * m) := normRepCount_three_mul _
      _ = normRepCount m := ih

private lemma normRepCount_inert_even_pow_mul {q : ℕ} (hq : q.Prime) (hq3 : q % 3 = 2)
    (t m : ℕ) :
    normRepCount (q ^ (2 * t) * m) = normRepCount m := by
  induction t with
  | zero => simp
  | succ t ih =>
    calc
      normRepCount (q ^ (2 * (t + 1)) * m) = normRepCount (q ^ 2 * (q ^ (2 * t) * m)) := by
        have : q ^ (2 * (t + 1)) = q ^ 2 * q ^ (2 * t) := by
          rw [← pow_add]; ring_nf
        rw [this, mul_assoc]
      _ = normRepCount (q ^ (2 * t) * m) := normRepCount_inert_sq_mul hq hq3 _
      _ = normRepCount m := ih

/-- If a prime $q \equiv 2 \pmod 3$ divides $n > 0$ to an odd power, then `normRepCount n = 0`. -/
theorem normRepCount_eq_zero_of_odd_mod_three_eq_two {n q : ℕ} (hn : 0 < n)
    (hq : q.Prime) (hq3 : q % 3 = 2) (hodd : Odd (n.factorization q)) :
    normRepCount n = 0 := by
  let k := n.factorization q
  let m := n / q ^ k
  have hqk_dvd : q ^ k ∣ n := Nat.ordProj_dvd n q
  have hn_eq : q ^ k * m = n := Nat.mul_div_cancel' hqk_dvd
  have hm_pos : 0 < m := Nat.div_pos (Nat.le_of_dvd hn hqk_dvd) (pow_pos hq.pos k)
  have hqm_not_dvd : ¬ q ∣ m := Nat.not_dvd_ordCompl hq hn.ne'
  rcases hodd with ⟨t, ht⟩
  have hk_val : k = 2 * t + 1 := ht
  have h2t1 : q ^ k * m = q ^ (2 * t) * (q * m) := by
    rw [hk_val, pow_add, pow_one]; ring
  rw [← hn_eq, h2t1, normRepCount_inert_even_pow_mul hq hq3 t (q * m)]
  refine normRepCount_eq_zero_of_inert_dvd_of_not_sq_dvd (mul_pos hq.pos hm_pos)
    hq hq3 (dvd_mul_right q m) ?_
  rintro ⟨c, hc⟩
  apply hqm_not_dvd
  refine ⟨c, ?_⟩
  have : q * m = q * (q * c) := by linarith [sq q]
  exact Nat.mul_left_cancel hq.pos this

/-- Euler–Gauss representation count formula: if $n > 0$ and every prime $q \equiv 2 \pmod 3$
appears with even exponent in the prime factorization of $n$, then the number of integer
solutions $(a, b) \in \mathbb{Z}^2$ to $a^2 + ab + b^2 = n$ is
$6 \prod_{p \mid n,\, p \equiv 1 \pmod 3} (v_p(n) + 1)$. -/
theorem normRepCount_eq_six_mul_prod {n : ℕ} (hn : 0 < n)
    (heven : ∀ q : ℕ, q.Prime → q % 3 = 2 → Even (n.factorization q)) :
    normRepCount n =
      6 * ∏ p ∈ n.primeFactors with p % 3 = 1, (n.factorization p + 1) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn) with h1 | hn1
    · subst h1
      simp [normRepCount_one]
    · let r := n.minFac
      have hr : r.Prime := Nat.minFac_prime (by omega)
      have hr_dvd : r ∣ n := Nat.minFac_dvd n
      let k := n.factorization r
      have hk1 : 1 ≤ k := hr.factorization_pos_of_dvd hn.ne' hr_dvd
      let m := n / r ^ k
      have hrk_dvd : r ^ k ∣ n := Nat.ordProj_dvd n r
      have hn_eq : r ^ k * m = n := Nat.mul_div_cancel' hrk_dvd
      have hm_pos : 0 < m := Nat.div_pos (Nat.le_of_dvd hn hrk_dvd) (pow_pos hr.pos k)
      have hrm_not_dvd : ¬ r ∣ m := Nat.not_dvd_ordCompl hr hn.ne'
      have hm_lt : m < n := by
        have hrk_gt : 1 < r ^ k := one_lt_pow₀ hr.one_lt (by omega)
        nlinarith
      have hfac_n : n.factorization = (r ^ k).factorization + m.factorization := by
        rw [← hn_eq]
        exact Nat.factorization_mul (pow_ne_zero k hr.ne_zero) hm_pos.ne'
      have hfac_rk : (r ^ k).factorization = Finsupp.single r k := hr.factorization_pow
      have heven_m : ∀ q : ℕ, q.Prime → q % 3 = 2 → Even (m.factorization q) := by
        intro q hq hq3
        have hq_n := heven q hq hq3
        rw [hfac_n, hfac_rk, Finsupp.add_apply, Finsupp.single_apply] at hq_n
        by_cases hrq : r = q
        · subst hrq
          have hm_r0 : m.factorization r = 0 := Nat.factorization_eq_zero_of_not_dvd hrm_not_dvd
          simp [hm_r0]
        · simpa [hrq] using hq_n
      have ih_m := ih m hm_lt hm_pos heven_m
      have hpf_n : n.primeFactors = insert r m.primeFactors := by
        rw [← hn_eq, Nat.primeFactors_mul (pow_ne_zero k hr.ne_zero) hm_pos.ne',
          Nat.primeFactors_prime_pow (by omega : k ≠ 0) hr, Finset.singleton_union]
      have hr_not_mem_m : r ∉ m.primeFactors := by
        rw [Nat.mem_primeFactors]
        exact fun ⟨_, hd, _⟩ ↦ hrm_not_dvd hd
      have hr_mod : r = 3 ∨ r % 3 = 2 ∨ r % 3 = 1 := by
        have : r % 3 = 0 ∨ r % 3 = 1 ∨ r % 3 = 2 := by omega
        rcases this with h0 | h1 | h2
        · left
          exact ((hr.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h0)).resolve_left
            (by decide)).symm
        · right; right; exact h1
        · right; left; exact h2
      have hprod_eq :
          (∏ p ∈ n.primeFactors with p % 3 = 1, (n.factorization p + 1)) =
            (if r % 3 = 1 then k + 1 else 1) *
              (∏ p ∈ m.primeFactors with p % 3 = 1, (m.factorization p + 1)) := by
        rw [hpf_n, Finset.filter_insert]
        by_cases hr1 : r % 3 = 1
        · simp only [hr1, ↓reduceIte]
          have hr_not_filt : r ∉ m.primeFactors.filter (fun p ↦ p % 3 = 1) := by
            simp [hr_not_mem_m]
          rw [Finset.prod_insert hr_not_filt]
          have hk_eq : n.factorization r = k := rfl
          rw [hk_eq]
          congr 1
          refine Finset.prod_congr rfl fun p hp ↦ ?_
          have hp_ne : p ≠ r := fun hpr ↦ hr_not_filt (hpr ▸ hp)
          simp [hfac_n, hfac_rk, hp_ne.symm]
        · simp only [hr1, ↓reduceIte, one_mul]
          refine Finset.prod_congr rfl fun p hp ↦ ?_
          have hp_ne : p ≠ r := by
            intro hpr
            have hmod : p % 3 = 1 := (Finset.mem_filter.mp hp).2
            exact hr1 (hpr ▸ hmod)
          simp [hfac_n, hfac_rk, hp_ne.symm]
      rw [hprod_eq]
      rcases hr_mod with hr3_eq | hr2 | hr1
      · rw [← hn_eq, hr3_eq, normRepCount_three_pow_mul k m, ih_m]
        simp
      · have hk_even : Even k := heven r hr hr2
        rcases hk_even with ⟨t, ht⟩
        have h2t : k = 2 * t := by omega
        rw [← hn_eq, h2t, normRepCount_inert_even_pow_mul hr hr2 t m, ih_m]
        simp [hr2]
      · rw [← hn_eq, normRepCount_split_prime_pow_mul hr hr1 hrm_not_dvd hm_pos, ih_m]
        simp only [hr1, ↓reduceIte]
        ring

end QuadraticAlgebra.EisensteinInt
