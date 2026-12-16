-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SphericalCrystallization.Core.Basic
public import SphericalCrystallization.Theorems.T05_DualFloorBoxDisc
public import SphericalCrystallization.Theorems.T06_FlatCubeModel
public import SphericalCrystallization.Theorems.T06_RandomCube
public import SphericalCrystallization.Theorems.T06_FlatCubeBounds

@[expose] public section

namespace SphericalCrystallization

open scoped BigOperators Topology ENNReal Matrix Classical
open MeasureTheory Filter

/-! ### Part 1: Elementary calculus and Gaussian tail helpers -/

/-- `log(2L) / L ≤ 2 * log(2U) / U` for all `1 ≤ U ≤ L` with `2 ≤ L`. -/
lemma log_two_mul_div_le {U L : ℝ} (hU1 : 1 ≤ U) (hUL : U ≤ L) (hL2 : 2 ≤ L) :
    Real.log (2 * L) / L ≤ 2 * (Real.log (2 * U) / U) := by
  have hanti : AntitoneOn (fun x : ℝ => Real.log (2 * x) / x) (Set.Ici (2 : ℝ)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 2)
    · refine ContinuousOn.div ?_ continuousOn_id (fun x hx => ne_of_gt (by have : (2 : ℝ) ≤ x := hx; linarith))
      exact Real.continuousOn_log.comp (continuousOn_const.mul continuousOn_id)
        (fun x hx => ne_of_gt (by have : (2 : ℝ) ≤ x := hx; linarith))
    · intro x hx
      have hx2 : (2 : ℝ) < x := by rwa [interior_Ici] at hx
      have hx0 : (0 : ℝ) < x := by linarith
      have h1 : HasDerivAt (fun t : ℝ => Real.log (2 * t)) x⁻¹ x := by
        have hmul : HasDerivAt (fun t : ℝ => 2 * t) 2 x := by simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
        convert hmul.log (by linarith) using 1; field_simp [hx0.ne']
      exact (h1.div (hasDerivAt_id x) hx0.ne').differentiableAt.differentiableWithinAt
    · intro x hx
      have hx2 : (2 : ℝ) < x := by rwa [interior_Ici] at hx
      have hx0 : (0 : ℝ) < x := by linarith
      have h1 : HasDerivAt (fun t : ℝ => Real.log (2 * t)) x⁻¹ x := by
        have hmul : HasDerivAt (fun t : ℝ => 2 * t) 2 x := by simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
        convert hmul.log (by linarith) using 1; field_simp [hx0.ne']
      have hd : HasDerivAt (fun t : ℝ => Real.log (2 * t) / t) ((1 - Real.log (2 * x)) / x ^ 2) x := by
        convert h1.div (hasDerivAt_id x) hx0.ne' using 1
        · ext t; rfl
        · simp only [id_eq]; field_simp [hx0.ne']
      rw [hd.deriv]
      have hlog : 1 ≤ Real.log (2 * x) := by
        have he : Real.exp 1 < 2 * x := by linarith [Real.exp_one_lt_d9]
        have := Real.log_lt_log (Real.exp_pos 1) he
        rw [Real.log_exp] at this; exact this.le
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg x)
  by_cases hU2 : 2 ≤ U
  · have hle := hanti hU2 hL2 hUL
    have hnn : 0 ≤ Real.log (2 * U) / U :=
      div_nonneg (Real.log_nonneg (by linarith)) (by linarith)
    linarith
  · push Not at hU2
    have hle := hanti (le_refl (2 : ℝ)) hL2 hL2
    have h2eq : Real.log (2 * (2 : ℝ)) / 2 = Real.log 2 := by
      have : (2 : ℝ) * 2 = 2 ^ 2 := by norm_num
      rw [this, Real.log_pow]; push_cast; ring
    dsimp only at hle
    rw [h2eq] at hle
    have hlogU : Real.log 2 ≤ Real.log (2 * U) := Real.log_le_log (by norm_num) (by linarith)
    have hUpos : 0 < U := by linarith
    have h2U : Real.log 2 ≤ 2 * (Real.log (2 * U) / U) := by
      rw [show 2 * (Real.log (2 * U) / U) = (2 * Real.log (2 * U)) / U by ring,
        le_div_iff₀ hUpos]
      nlinarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
    exact hle.trans h2U

/-- `log(2 * max 2 U) ≤ 2 * log(2 * U)` for all `1 ≤ U`. -/
lemma log_two_mul_max_le {U : ℝ} (hU1 : 1 ≤ U) :
    Real.log (2 * max 2 U) ≤ 2 * Real.log (2 * U) := by
  by_cases hU2 : U ≤ 2
  · rw [max_eq_left hU2]
    have h4 : Real.log (2 * (2 : ℝ)) = 2 * Real.log 2 := by
      have : (2 : ℝ) * 2 = 2 ^ 2 := by norm_num
      rw [this, Real.log_pow]; push_cast; ring
    rw [h4]
    have hle : Real.log 2 ≤ Real.log (2 * U) := Real.log_le_log (by norm_num) (by linarith)
    linarith
  · push Not at hU2
    rw [max_eq_right hU2.le]
    linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ 2 * U)]

/-- `1 / 2 ≤ Real.log (2 * U)` for all `1 ≤ U`. -/
lemma half_le_log_two_mul {U : ℝ} (hU1 : 1 ≤ U) : (1 / 2 : ℝ) ≤ Real.log (2 * U) := by
  have h1 : Real.log 2 ≤ Real.log (2 * U) := Real.log_le_log (by norm_num) (by linarith)
  have h2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have hsq : Real.exp 1 < (2 : ℝ) ^ 2 := by linarith [Real.exp_one_lt_d9]
    have hlog := Real.log_lt_log (Real.exp_pos 1) hsq
    rw [Real.log_exp, Real.log_pow] at hlog
    push_cast at hlog; linarith
  linarith

/-- Elementary 1D discrete Gaussian sum bound:
for any `M : ℕ` and `i : Fin M`,
`∑ j : Fin M, exp(-(π / 8) * (max (|i - j| - 1) 0)^2) ≤ 11`. -/
lemma fin_sum_exp_sep_le (M : ℕ) (i : Fin M) :
    ∑ j : Fin M, Real.exp (-(Real.pi / 8) *
        ((max (|(i.1 : ℤ) - (j.1 : ℤ)| - 1) 0 : ℤ) : ℝ) ^ 2) ≤ 11 := by
  let r : ℝ := Real.exp (-(Real.pi / 8))
  have hr_nn : 0 ≤ r := Real.exp_nonneg _
  have hr_le : r ≤ 3 / 4 := by
    have h1 : (4 / 3 : ℝ) ≤ Real.exp (Real.pi / 8) := by
      have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
      linarith [Real.add_one_le_exp (Real.pi / 8)]
    have hinv : (Real.exp (Real.pi / 8))⁻¹ ≤ (4 / 3 : ℝ)⁻¹ :=
      inv_anti₀ (by norm_num) h1
    rw [← Real.exp_neg] at hinv
    simpa [r] using hinv.trans (by norm_num)
  have hterm_le : ∀ j : Fin M,
      Real.exp (-(Real.pi / 8) * ((max (|(i.1 : ℤ) - (j.1 : ℤ)| - 1) 0 : ℤ) : ℝ) ^ 2) ≤
      r ^ (max (|(i.1 : ℤ) - (j.1 : ℤ)| - 1) 0).toNat := by
    intro j
    set k : ℕ := (max (|(i.1 : ℤ) - (j.1 : ℤ)| - 1) 0).toNat
    have hk_eq : ((max (|(i.1 : ℤ) - (j.1 : ℤ)| - 1) 0 : ℤ) : ℝ) = (k : ℝ) := by
      have hnn : 0 ≤ max (|(i.1 : ℤ) - (j.1 : ℤ)| - 1) 0 := le_max_right _ _
      dsimp only [k]; exact_mod_cast (Int.toNat_of_nonneg hnn).symm
    rw [hk_eq, ← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have hk_le : (k : ℝ) ≤ (k : ℝ) ^ 2 := by
      rcases k with _ | k
      · simp
      · push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) k]
    nlinarith [Real.pi_pos]
  -- Partition `Fin M` into `|i - j| ≤ 1` (at most 3 elements), `j ≥ i + 2`, and `j + 2 ≤ i`
  let S0 : Finset (Fin M) := Finset.univ.filter fun j => |(i.1 : ℤ) - (j.1 : ℤ)| ≤ 1
  let Spos : Finset (Fin M) := Finset.univ.filter fun j => i.1 + 2 ≤ j.1
  let Sneg : Finset (Fin M) := Finset.univ.filter fun j => j.1 + 2 ≤ i.1
  have hcover : (Finset.univ : Finset (Fin M)) ⊆ S0 ∪ (Spos ∪ Sneg) := by
    intro j _
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, S0, Spos, Sneg]
    by_cases h1 : |(i.1 : ℤ) - (j.1 : ℤ)| ≤ 1
    · exact Or.inl h1
    · right
      have hgt : 1 < |(i.1 : ℤ) - (j.1 : ℤ)| := not_le.mp h1
      rcases le_or_gt (i.1 : ℤ) (j.1 : ℤ) with hij | hij
      · left; rw [abs_of_nonpos (by linarith)] at hgt; omega
      · right; rw [abs_of_pos (by linarith)] at hgt; omega
  have hS0_card : S0.card ≤ 3 := by
    have hsub : S0.image (fun j : Fin M => j.1) ⊆ ({i.1 - 1, i.1, i.1 + 1} : Finset ℕ) := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
      have h1 : |(i.1 : ℤ) - (j.1 : ℤ)| ≤ 1 := (Finset.mem_filter.mp hj).2
      rw [abs_le] at h1
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ Fin.val_injective] at h1
    exact h1.trans (by
      calc ({i.1 - 1, i.1, i.1 + 1} : Finset ℕ).card
          ≤ ({i.1, i.1 + 1} : Finset ℕ).card + 1 := Finset.card_insert_le _ _
        _ ≤ ({i.1 + 1} : Finset ℕ).card + 1 + 1 := by linarith [Finset.card_insert_le i.1 {i.1 + 1}]
        _ = 3 := by simp)
  have hS0_sum : ∑ j ∈ S0, r ^ (max (|(i.1 : ℤ) - (j.1 : ℤ)| - 1) 0).toNat ≤ 3 := by
    calc _ ≤ ∑ _j ∈ S0, (1 : ℝ) := Finset.sum_le_sum fun j _ =>
          pow_le_one₀ hr_nn (hr_le.trans (by norm_num))
      _ = (S0.card : ℝ) := by simp
      _ ≤ 3 := by exact_mod_cast hS0_card
  have hgeom_sum : ∀ n : ℕ, ∑ k ∈ Finset.range n, r ^ k ≤ 4 := by
    intro n
    have hr_lt1 : r < 1 := lt_of_le_of_lt hr_le (by norm_num)
    rw [geom_sum_eq hr_lt1.ne]
    have hnum : 0 ≤ 1 - r ^ n := by linarith [pow_le_one₀ hr_nn hr_lt1.le (n := n)]
    have hden : (1 / 4 : ℝ) ≤ 1 - r := by linarith
    have hrew : (r ^ n - 1) / (r - 1) = (1 - r ^ n) / (1 - r) := by
      have : r - 1 = -(1 - r) := by ring
      have : r ^ n - 1 = -(1 - r ^ n) := by ring
      field_simp [sub_ne_zero.mpr hr_lt1.ne, sub_ne_zero.mpr hr_lt1.ne']; ring
    rw [hrew, div_le_iff₀ (by linarith : 0 < 1 - r)]
    nlinarith [pow_nonneg hr_nn n]
  have hSpos_sum : ∑ j ∈ Spos, r ^ (max (|(i.1 : ℤ) - (j.1 : ℤ)| - 1) 0).toNat ≤ 4 := by
    have hinj : ∀ j₁ ∈ Spos, ∀ j₂ ∈ Spos,
        (max (|(i.1 : ℤ) - (j₁.1 : ℤ)| - 1) 0).toNat =
        (max (|(i.1 : ℤ) - (j₂.1 : ℤ)| - 1) 0).toNat → j₁ = j₂ := by
      intro j₁ hj₁ j₂ hj₂ h
      have h1 : i.1 + 2 ≤ j₁.1 := (Finset.mem_filter.mp hj₁).2
      have h2 : i.1 + 2 ≤ j₂.1 := (Finset.mem_filter.mp hj₂).2
      have ha1 : |(i.1 : ℤ) - (j₁.1 : ℤ)| = (j₁.1 : ℤ) - (i.1 : ℤ) := by rw [abs_of_nonpos (by omega)]; ring
      have ha2 : |(i.1 : ℤ) - (j₂.1 : ℤ)| = (j₂.1 : ℤ) - (i.1 : ℤ) := by rw [abs_of_nonpos (by omega)]; ring
      rw [ha1, ha2] at h
      exact Fin.ext (by omega)
    have hle : ∑ j ∈ Spos, r ^ (max (|(i.1 : ℤ) - (j.1 : ℤ)| - 1) 0).toNat ≤
        ∑ k ∈ Finset.range (M + 1), r ^ k := by
      let f : Fin M → ℕ := fun j => (max (|(i.1 : ℤ) - (j.1 : ℤ)| - 1) 0).toNat
      have hsub : Spos.image f ⊆ Finset.range (M + 1) := by
        intro k hk
        rcases Finset.mem_image.mp hk with ⟨j, _, rfl⟩
        rw [Finset.mem_range]
        have hi := i.2; have hj := j.2
        have habs : |(i.1 : ℤ) - (j.1 : ℤ)| ≤ (M : ℤ) := by
          rw [abs_le]; constructor <;> omega
        dsimp [f]; omega
      rw [← Finset.sum_image (f := fun k : ℕ => r ^ k) (g := f) (fun a ha b hb h => hinj a ha b hb h)]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => pow_nonneg hr_nn k
    exact hle.trans (hgeom_sum (M + 1))
  have hSneg_sum : ∑ j ∈ Sneg, r ^ (max (|(i.1 : ℤ) - (j.1 : ℤ)| - 1) 0).toNat ≤ 4 := by
    have hinj : ∀ j₁ ∈ Sneg, ∀ j₂ ∈ Sneg,
        (max (|(i.1 : ℤ) - (j₁.1 : ℤ)| - 1) 0).toNat =
        (max (|(i.1 : ℤ) - (j₂.1 : ℤ)| - 1) 0).toNat → j₁ = j₂ := by
      intro j₁ hj₁ j₂ hj₂ h
      have h1 : j₁.1 + 2 ≤ i.1 := (Finset.mem_filter.mp hj₁).2
      have h2 : j₂.1 + 2 ≤ i.1 := (Finset.mem_filter.mp hj₂).2
      have ha1 : |(i.1 : ℤ) - (j₁.1 : ℤ)| = (i.1 : ℤ) - (j₁.1 : ℤ) := abs_of_pos (by omega)
      have ha2 : |(i.1 : ℤ) - (j₂.1 : ℤ)| = (i.1 : ℤ) - (j₂.1 : ℤ) := abs_of_pos (by omega)
      rw [ha1, ha2] at h
      exact Fin.ext (by omega)
    have hle : ∑ j ∈ Sneg, r ^ (max (|(i.1 : ℤ) - (j.1 : ℤ)| - 1) 0).toNat ≤
        ∑ k ∈ Finset.range (M + 1), r ^ k := by
      let f : Fin M → ℕ := fun j => (max (|(i.1 : ℤ) - (j.1 : ℤ)| - 1) 0).toNat
      have hsub : Sneg.image f ⊆ Finset.range (M + 1) := by
        intro k hk
        rcases Finset.mem_image.mp hk with ⟨j, _, rfl⟩
        rw [Finset.mem_range]
        have hi := i.2; have hj := j.2
        have habs : |(i.1 : ℤ) - (j.1 : ℤ)| ≤ (M : ℤ) := by
          rw [abs_le]; constructor <;> omega
        dsimp [f]; omega
      rw [← Finset.sum_image (f := fun k : ℕ => r ^ k) (g := f) (fun a ha b hb h => hinj a ha b hb h)]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => pow_nonneg hr_nn k
    exact hle.trans (hgeom_sum (M + 1))
  have hunion_le : ∀ (A B : Finset (Fin M)),
      (∑ j ∈ A ∪ B, r ^ (max (|(i.1 : ℤ) - (j.1 : ℤ)| - 1) 0).toNat) ≤
      (∑ j ∈ A, r ^ (max (|(i.1 : ℤ) - (j.1 : ℤ)| - 1) 0).toNat) +
      (∑ j ∈ B, r ^ (max (|(i.1 : ℤ) - (j.1 : ℤ)| - 1) 0).toNat) := by
    intro A B
    have h1 := Finset.sum_union_inter (s₁ := A) (s₂ := B)
      (f := fun j : Fin M => r ^ (max (|(i.1 : ℤ) - (j.1 : ℤ)| - 1) 0).toNat)
    have h2 : 0 ≤ ∑ j ∈ A ∩ B, r ^ (max (|(i.1 : ℤ) - (j.1 : ℤ)| - 1) 0).toNat :=
      Finset.sum_nonneg fun _ _ => pow_nonneg hr_nn _
    linarith
  calc ∑ j : Fin M, Real.exp (-(Real.pi / 8) *
          ((max (|(i.1 : ℤ) - (j.1 : ℤ)| - 1) 0 : ℤ) : ℝ) ^ 2)
      ≤ ∑ j : Fin M, r ^ (max (|(i.1 : ℤ) - (j.1 : ℤ)| - 1) 0).toNat :=
        Finset.sum_le_sum fun j _ => hterm_le j
    _ ≤ ∑ j ∈ S0 ∪ (Spos ∪ Sneg), r ^ (max (|(i.1 : ℤ) - (j.1 : ℤ)| - 1) 0).toNat :=
        Finset.sum_le_sum_of_subset_of_nonneg hcover fun _ _ _ => pow_nonneg hr_nn _
    _ ≤ (∑ j ∈ S0, r ^ (max (|(i.1 : ℤ) - (j.1 : ℤ)| - 1) 0).toNat) +
        (∑ j ∈ Spos ∪ Sneg, r ^ (max (|(i.1 : ℤ) - (j.1 : ℤ)| - 1) 0).toNat) :=
        hunion_le S0 (Spos ∪ Sneg)
    _ ≤ (∑ j ∈ S0, r ^ (max (|(i.1 : ℤ) - (j.1 : ℤ)| - 1) 0).toNat) +
        ((∑ j ∈ Spos, r ^ (max (|(i.1 : ℤ) - (j.1 : ℤ)| - 1) 0).toNat) +
         (∑ j ∈ Sneg, r ^ (max (|(i.1 : ℤ) - (j.1 : ℤ)| - 1) 0).toNat)) := by
        gcongr; exact hunion_le Spos Sneg
    _ ≤ 3 + (4 + 4) := by linarith
    _ = 11 := by norm_num

/-! ### Part 2: Lemma 5.4(2) — Intermediate low-frequency bound (`L^{-2} ≤ t ≤ 1`, eq. 5.18) -/

namespace FlatCubeParams

variable {d : ℕ} (P : FlatCubeParams d)

/-- Exact second moment of the added-point count `N_B(ω)` inside a sub-box `B ⊆ [0, L]^d`. -/
lemma addCount_sq_integral (a b : Fin d → ℝ)
    (hsub : ∀ r : Fin d, 0 ≤ a r ∧ a r ≤ b r ∧ b r ≤ (P.L : ℝ)) :
    let p : ℝ := (∏ r : Fin d, (b r - a r)) / (P.L : ℝ) ^ d
    ∀ u ∈ axisBox (fun _ => (0 : ℝ)) (fun _ => 1),
      (∫ w, (((Finset.univ.filter fun k : Fin P.rMax =>
          k.1 < P.rCount u ∧ w k ∈ axisBox a b).card : ℝ) ^ 2) ∂P.muAdd) ≤
        (P.rCount u : ℝ) * p + ((P.rCount u : ℝ) * p) ^ 2 := by
  intro p u hu
  let B : Set (Fin d → ℝ) := axisBox a b
  have hB_meas : MeasurableSet B := measurableSet_axisBox a b
  have hB_sub : B ⊆ axisBox (fun _ => (0 : ℝ)) (fun _ => (P.L : ℝ)) := fun x hx r _ => by
    have hxr := hx r (Set.mem_univ r); simp only [Set.mem_Icc] at hxr ⊢
    exact ⟨(hsub r).1.trans hxr.1, hxr.2.trans (hsub r).2.2⟩
  have hmuBox_B : (P.muBox B).toReal = p := by
    rw [muBox, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hB_meas,
      Set.inter_eq_left.mpr hB_sub, volume_axisBox a b (fun r => (hsub r).2.1),
      ENNReal.toReal_mul, ENNReal.toReal_inv,
      ENNReal.toReal_ofReal (pow_nonneg P.L_pos.le d),
      ENNReal.toReal_ofReal (Finset.prod_nonneg fun r _ => sub_nonneg.mpr (hsub r).2.1),
      inv_mul_eq_div]
  have hp_nn : 0 ≤ p := div_nonneg (Finset.prod_nonneg fun r _ => sub_nonneg.mpr (hsub r).2.1)
    (pow_nonneg P.L_pos.le d)
  let ind : Fin P.rMax → (Fin P.rMax → Fin d → ℝ) → ℝ := fun k w =>
    if k.1 < P.rCount u ∧ w k ∈ B then 1 else 0
  have hind_meas : ∀ k : Fin P.rMax, Measurable (ind k) := fun k =>
    measurable_const.ite ((MeasurableSet.const _).inter (hB_meas.preimage (measurable_pi_apply k)))
      measurable_const
  have hind_int : ∀ k₁ k₂ : Fin P.rMax, Integrable (fun w => ind k₁ w * ind k₂ w) P.muAdd := fun k₁ k₂ =>
    (integrable_const (1 : ℝ)).mono' ((hind_meas k₁).mul (hind_meas k₂)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun w => by dsimp [ind]; split_ifs <;> norm_num)
  have hcard_sq : ∀ w : Fin P.rMax → Fin d → ℝ,
      (((Finset.univ.filter fun k : Fin P.rMax => k.1 < P.rCount u ∧ w k ∈ B).card : ℝ) ^ 2) =
      ∑ k₁ : Fin P.rMax, ∑ k₂ : Fin P.rMax, ind k₁ w * ind k₂ w := by
    intro w
    have h1 : ((Finset.univ.filter fun k : Fin P.rMax => k.1 < P.rCount u ∧ w k ∈ B).card : ℝ) =
        ∑ k : Fin P.rMax, ind k w := by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun k _ => by dsimp [ind]; split_ifs <;> simp
    rw [h1, sq, Finset.sum_mul_sum]
  dsimp only [B] at hcard_sq
  simp_rw [hcard_sq]
  rw [integral_finsetSum _ fun k₁ _ => integrable_finsetSum _ fun k₂ _ => hind_int k₁ k₂]
  have hterm : ∀ k₁ k₂ : Fin P.rMax,
      (∫ w, ind k₁ w * ind k₂ w ∂P.muAdd) =
      if k₁.1 < P.rCount u ∧ k₂.1 < P.rCount u then (if k₁ = k₂ then p else p ^ 2) else 0 := by
    intro k₁ k₂
    by_cases h12 : k₁.1 < P.rCount u ∧ k₂.1 < P.rCount u
    · simp only [h12.1, h12.2, and_self, ↓reduceIte]
      by_cases heq : k₁ = k₂
      · subst heq; simp only [↓reduceIte]
        have hpt : (fun w => ind k₁ w * ind k₁ w) =
            ((Function.eval k₁) ⁻¹' B).indicator (fun _ => (1 : ℝ)) := by
          ext w; dsimp [ind]
          by_cases hw : w k₁ ∈ B <;> simp [h12.1, hw]
        rw [hpt, integral_indicator (hB_meas.preimage (measurable_pi_apply k₁)),
          setIntegral_const, smul_eq_mul, mul_one, Measure.real]
        have hmp : MeasurePreserving (Function.eval k₁) P.muAdd P.muBox :=
          MeasureTheory.measurePreserving_eval (fun _ : Fin P.rMax => P.muBox) k₁
        rw [hmp.measure_preimage hB_meas.nullMeasurableSet, hmuBox_B]
      · simp only [heq, ↓reduceIte]
        have hpt : (fun w => ind k₁ w * ind k₂ w) =
            (Set.univ.pi fun k : Fin P.rMax => if k = k₁ ∨ k = k₂ then B else Set.univ).indicator
              (fun _ => (1 : ℝ)) := by
          ext w; dsimp [ind]
          by_cases h1 : w k₁ ∈ B <;> by_cases h2 : w k₂ ∈ B
          · simp only [h12.1, h12.2, h1, h2, and_self, ↓reduceIte, mul_one]
            have hmem : w ∈ Set.univ.pi fun k : Fin P.rMax => if k = k₁ ∨ k = k₂ then B else Set.univ := by
              intro k _
              by_cases hk : k = k₁ ∨ k = k₂
              · simp only [hk, ↓reduceIte]; rcases hk with rfl | rfl <;> assumption
              · simp [hk]
            exact (Set.indicator_of_mem hmem (fun _ => (1 : ℝ))).symm
          · simp only [h12.1, h12.2, h1, h2, and_self, and_false, ↓reduceIte, mul_zero]
            symm; refine Set.indicator_of_notMem (fun h => h2 ?_) _
            have := h k₂ (Set.mem_univ k₂); simpa using this
          · simp only [h12.1, h12.2, h1, h2, and_self, and_false, ↓reduceIte, zero_mul]
            symm; refine Set.indicator_of_notMem (fun h => h1 ?_) _
            have := h k₁ (Set.mem_univ k₁); simpa using this
          · simp only [h12.1, h12.2, h1, h2, and_false, ↓reduceIte, mul_zero]
            symm; refine Set.indicator_of_notMem (fun h => h1 ?_) _
            have := h k₁ (Set.mem_univ k₁); simpa using this
        have hmeas_pi : MeasurableSet (Set.univ.pi fun k : Fin P.rMax => if k = k₁ ∨ k = k₂ then B else Set.univ) :=
          MeasurableSet.univ_pi fun k => by split_ifs <;> [exact hB_meas; exact MeasurableSet.univ]
        rw [hpt, integral_indicator hmeas_pi, setIntegral_const, smul_eq_mul, mul_one,
          Measure.real, muAdd, Measure.pi_pi]
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k₁)]
        have hk2_mem : k₂ ∈ Finset.univ.erase k₁ := Finset.mem_erase.mpr ⟨Ne.symm heq, Finset.mem_univ k₂⟩
        rw [← Finset.mul_prod_erase _ _ hk2_mem]
        have hrest : ∏ k ∈ (Finset.univ.erase k₁).erase k₂,
            P.muBox (if k = k₁ ∨ k = k₂ then B else Set.univ) = 1 := by
          refine Finset.prod_eq_one fun k hk => ?_
          have hk2 : k ≠ k₂ := (Finset.mem_erase.mp hk).1
          have hk1 : k ≠ k₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
          simp [hk1, hk2]
        simp only [true_or, or_true, ↓reduceIte, hrest, mul_one, ENNReal.toReal_mul, hmuBox_B, sq]
    · simp only [h12, ↓reduceIte]
      have hzero : ∀ w, ind k₁ w * ind k₂ w = 0 := fun w => by
        dsimp [ind]; by_cases h1 : k₁.1 < P.rCount u
        · have h2 : ¬ k₂.1 < P.rCount u := fun h => h12 ⟨h1, h⟩
          simp [h2]
        · simp [h1]
      simp [hzero]
  have hsum_eval : ∀ k₁ : Fin P.rMax,
      (∫ w, ∑ k₂ : Fin P.rMax, ind k₁ w * ind k₂ w ∂P.muAdd) =
      ∑ k₂ : Fin P.rMax, if k₁.1 < P.rCount u ∧ k₂.1 < P.rCount u then (if k₁ = k₂ then p else p ^ 2) else 0 :=
    fun k₁ => by rw [integral_finsetSum _ fun k₂ _ => hind_int k₁ k₂]; exact Finset.sum_congr rfl fun k₂ _ => hterm k₁ k₂
  simp_rw [hsum_eval]
  -- Evaluate the finite sum over `{k : Fin rMax | k.1 < rCount u}`
  let Kset : Finset (Fin P.rMax) := Finset.univ.filter fun k => k.1 < P.rCount u
  have hKcard : Kset.card = P.rCount u := by
    have hrc := (P.rCount_bounds u hu).2.2.2
    have hbij : Kset.card = (Finset.range (P.rCount u)).card := by
      refine Finset.card_bij (fun k _ => k.1) ?_ ?_ ?_
      · intro k hk; exact Finset.mem_range.mpr (Finset.mem_filter.mp hk).2
      · intro k₁ _ k₂ _ h; exact Fin.ext h
      · intro m hm
        have hlt : m < P.rCount u := Finset.mem_range.mp hm
        exact ⟨⟨m, lt_of_lt_of_le hlt hrc⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
    rw [hbij, Finset.card_range]
  have hrew : (∑ k₁ : Fin P.rMax, ∑ k₂ : Fin P.rMax,
        if k₁.1 < P.rCount u ∧ k₂.1 < P.rCount u then (if k₁ = k₂ then p else p ^ 2) else 0) =
      ∑ k₁ ∈ Kset, ∑ k₂ ∈ Kset, if k₁ = k₂ then p else p ^ 2 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k₁ _ => ?_
    by_cases h1 : k₁.1 < P.rCount u
    · simp only [h1, true_and, ↓reduceIte]
      exact (Finset.sum_filter _ _).symm
    · simp [h1]
  rw [hrew]
  calc ∑ k₁ ∈ Kset, ∑ k₂ ∈ Kset, (if k₁ = k₂ then p else p ^ 2)
      ≤ ∑ k₁ ∈ Kset, ∑ k₂ ∈ Kset, ((if k₁ = k₂ then p else 0) + p ^ 2) := by
        refine Finset.sum_le_sum fun k₁ _ => Finset.sum_le_sum fun k₂ _ => ?_
        by_cases h : k₁ = k₂
        · simp only [h, ↓reduceIte]; linarith [sq_nonneg p]
        · simp [h]
    _ = (P.rCount u : ℝ) * p + ((P.rCount u : ℝ) * p) ^ 2 := by
        simp_rw [Finset.sum_add_distrib]
        have hdiag : (∑ k₁ ∈ Kset, ∑ k₂ ∈ Kset, if k₁ = k₂ then p else 0) = (P.rCount u : ℝ) * p := by
          have heach : ∀ k₁ ∈ Kset, (∑ k₂ ∈ Kset, if k₁ = k₂ then p else 0) = p := fun k₁ hk₁ => by
            rw [Finset.sum_ite_eq, ite_eq_left_iff.mpr fun h => False.elim (h hk₁)]
          rw [Finset.sum_congr rfl heach, Finset.sum_const, hKcard, nsmul_eq_mul]
        rw [hdiag]
        simp only [Finset.sum_const, hKcard, nsmul_eq_mul]
        ring

set_option maxHeartbeats 600000 in
/-- Lemma 5.4(2) (eq. 5.18): for `L^{-2} ≤ t ≤ 1`,
`D_{L,Γ}^{flat}(t) ≤ C_3(d, C_1) * t^(d/2) * (log(2 * t^(-1/2)))^(2d)`. -/
theorem D_flat_intermediate_freq (t : ℝ) (ht0 : 0 < t)
    (htL : 1 ≤ t * (P.L : ℝ) ^ 2) (ht1 : t ≤ 1) :
    P.D_flat t ≤
      ((880 * Real.pi) ^ d * (2 * (3 * (2 : ℝ) ^ d * P.C₁) ^ 2 +
        2 * (3 * (4 : ℝ) ^ d * P.C₁ + (3 * (2 : ℝ) ^ d * P.C₁) ^ 2))) *
        t ^ ((d : ℝ) / 2) * (Real.log (2 * t ^ (-(1 : ℝ) / 2))) ^ (2 * d) := by
  let U : ℝ := t ^ (-(1 : ℝ) / 2)
  have hU_pos : 0 < U := Real.rpow_pos_of_pos ht0 _
  have htU : t * U ^ 2 = 1 := by
    dsimp [U]
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht0.le]
    have : -(1 : ℝ) / 2 * ((2 : ℕ) : ℝ) = -1 := by norm_num
    rw [this, Real.rpow_neg_one, mul_inv_cancel₀ ht0.ne']
  have hU_ge1 : 1 ≤ U := by
    dsimp [U]
    exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht0 ht1 (by norm_num)
  have hU_leL : U ≤ (P.L : ℝ) := by
    have hsq : U ^ 2 ≤ (P.L : ℝ) ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_right htL (sq_nonneg U)
      rw [mul_comm (t * (P.L : ℝ) ^ 2), ← mul_assoc, mul_comm (U ^ 2) t, htU, one_mul, one_mul] at h1
      exact h1
    nlinarith [hU_pos, P.L_pos]
  have hLdivU_ge1 : 1 ≤ (P.L : ℝ) / U := (one_le_div hU_pos).mpr hU_leL
  let M₀ : ℕ := Nat.ceil ((P.L : ℝ) / U)
  have hM₀_ge1 : 1 ≤ M₀ := Nat.one_le_iff_ne_zero.mpr (by
    intro h0; have : (P.L : ℝ) / U ≤ (M₀ : ℝ) := Nat.le_ceil _; rw [h0] at this; push_cast at this; linarith)
  have hM₀_pos : (0 : ℝ) < (M₀ : ℝ) := by exact_mod_cast (by omega : 0 < M₀)
  have hM₀_le : (M₀ : ℝ) ≤ 2 * (P.L : ℝ) / U := by
    have hlt : (M₀ : ℝ) < (P.L : ℝ) / U + 1 := Nat.ceil_lt_add_one (by linarith)
    linarith [show 2 * (P.L : ℝ) / U = (P.L : ℝ) / U + (P.L : ℝ) / U by ring]
  let ell : ℝ := (P.L : ℝ) / (M₀ : ℝ)
  have hell_pos : 0 < ell := div_pos P.L_pos hM₀_pos
  have hell_le_U : ell ≤ U := by
    dsimp [ell]
    rw [div_le_iff₀ hM₀_pos]
    have h1 : (P.L : ℝ) / U ≤ (M₀ : ℝ) := Nat.le_ceil _
    have h2 := (div_le_iff₀ hU_pos).mp h1
    linarith
  have hU_le_2ell : U / 2 ≤ ell := by
    dsimp [ell]
    rw [div_le_div_iff₀ (by norm_num) hM₀_pos]
    have h1 := (le_div_iff₀ hU_pos).mp hM₀_le
    linarith
  -- Define congruent sub-cubes `B α = ∏ r, [a α r, b α r]` of side `ell`
  let aSub : (Fin d → Fin M₀) → Fin d → ℝ := fun α r => ((α r).1 : ℝ) * ell
  let bSub : (Fin d → Fin M₀) → Fin d → ℝ := fun α r => (((α r).1 : ℝ) + 1) * ell
  have hab_sub : ∀ (α : Fin d → Fin M₀) (r : Fin d),
      0 ≤ aSub α r ∧ aSub α r ≤ bSub α r ∧ bSub α r ≤ (P.L : ℝ) ∧ bSub α r - aSub α r = ell := by
    intro α r; dsimp [aSub, bSub]
    have h1 : (((α r).1 : ℝ) + 1) ≤ (M₀ : ℝ) := by
      have : (α r).1 + 1 ≤ M₀ := (α r).2
      exact_mod_cast this
    have h2 : (((α r).1 : ℝ) + 1) * ell ≤ (P.L : ℝ) := by
      calc (((α r).1 : ℝ) + 1) * ell ≤ (M₀ : ℝ) * ell := mul_le_mul_of_nonneg_right h1 hell_pos.le
        _ = (P.L : ℝ) := by dsimp [ell]; field_simp [hM₀_pos.ne']
    exact ⟨mul_nonneg (Nat.cast_nonneg _) hell_pos.le, by linarith, h2, by ring⟩
  -- Half-open sub-cubes partition `[0, L)^d` disjointly
  let hSub : (Fin d → Fin M₀) → Set (Fin d → ℝ) := fun α =>
    Set.univ.pi fun r => Set.Ico (aSub α r) (bSub α r)
  have hhSub_meas : ∀ α, MeasurableSet (hSub α) := fun _ => MeasurableSet.univ_pi fun _ => measurableSet_Ico
  have hhSub_disj : Pairwise fun α β : Fin d → Fin M₀ => Disjoint (hSub α) (hSub β) := by
    intro α β hne
    rw [Set.disjoint_left]; intro x h1 h2
    apply hne; ext r
    have hr1 := h1 r (Set.mem_univ r); have hr2 := h2 r (Set.mem_univ r)
    simp only [Set.mem_Ico, aSub, bSub] at hr1 hr2
    have hlt1 : ((α r).1 : ℝ) < ((β r).1 : ℝ) + 1 := by
      have := lt_of_le_of_lt hr1.1 hr2.2
      exact (mul_lt_mul_iff_left₀ hell_pos).mp this
    have hlt2 : ((β r).1 : ℝ) < ((α r).1 : ℝ) + 1 := by
      have := lt_of_le_of_lt hr2.1 hr1.2
      exact (mul_lt_mul_iff_left₀ hell_pos).mp this
    have h1' : (α r).1 < (β r).1 + 1 := by exact_mod_cast hlt1
    have h2' : (β r).1 < (α r).1 + 1 := by exact_mod_cast hlt2
    omega
  have hhSub_ae_eq : ∀ α, (hSub α : Set (Fin d → ℝ)) =ᵐ[volume] axisBox (aSub α) (bSub α) := by
    intro α
    have hsub : hSub α ⊆ axisBox (aSub α) (bSub α) := fun x hx r _ => by
      have hr := hx r (Set.mem_univ r); exact ⟨hr.1, hr.2.le⟩
    have hdiff_sub : axisBox (aSub α) (bSub α) \ hSub α ⊆
        ⋃ r : Fin d, { x : Fin d → ℝ | x r = bSub α r } := by
      intro x ⟨hx1, hx2⟩
      simp only [hSub, Set.mem_univ_pi, Set.mem_Ico, not_forall] at hx2
      rcases hx2 with ⟨r, hr⟩
      have hxr := hx1 r (Set.mem_univ r)
      refine Set.mem_iUnion.mpr ⟨r, ?_⟩
      simp only [Set.mem_ofPred_eq]
      by_contra hne; exact hr ⟨hxr.1, lt_of_le_of_ne hxr.2 hne⟩
    have hnull1 := measure_mono_null hdiff_sub (measure_iUnion_null fun r => volume_hyperplane_zero r (bSub α r))
    have hnull2 : volume (hSub α \ axisBox (aSub α) (bSub α)) = 0 := by
      rw [Set.sdiff_eq_empty.mpr hsub, measure_empty]
    exact Filter.EventuallyEq.symm (ae_eq_set.mpr ⟨hnull1, hnull2⟩)
  have hunion_ae : (⋃ α : Fin d → Fin M₀, hSub α : Set (Fin d → ℝ)) =ᵐ[volume]
      axisBox (fun _ => (0 : ℝ)) (fun _ => (P.L : ℝ)) := by
    have hsub : (⋃ α : Fin d → Fin M₀, hSub α) ⊆ axisBox (fun _ => (0 : ℝ)) (fun _ => (P.L : ℝ)) := by
      intro x hx r _
      rcases Set.mem_iUnion.mp hx with ⟨α, hα⟩
      have hr := hα r (Set.mem_univ r)
      exact ⟨(hab_sub α r).1.trans hr.1, hr.2.le.trans (hab_sub α r).2.2.1⟩
    have hdiff_sub : axisBox (fun _ => (0 : ℝ)) (fun _ => (P.L : ℝ)) \ (⋃ α : Fin d → Fin M₀, hSub α) ⊆
        ⋃ r : Fin d, { x : Fin d → ℝ | x r = (P.L : ℝ) } := by
      intro x ⟨hx1, hx2⟩
      by_contra hnot
      apply hx2
      have hltL : ∀ r : Fin d, x r < (P.L : ℝ) := by
        intro r
        have hxr := hx1 r (Set.mem_univ r)
        refine lt_of_le_of_ne hxr.2 fun heq => hnot (Set.mem_iUnion.mpr ⟨r, heq⟩)
      have hα_idx : ∀ r : Fin d, Nat.floor (x r / ell) < M₀ := by
        intro r
        have h1 : x r / ell < (M₀ : ℝ) := by
          rw [div_lt_iff₀ hell_pos]
          have hMell : (M₀ : ℝ) * ell = (P.L : ℝ) := by dsimp [ell]; field_simp [hM₀_pos.ne']
          linarith [hltL r]
        exact (Nat.floor_lt (div_nonneg (hx1 r (Set.mem_univ r)).1 hell_pos.le)).mpr h1
      let α : Fin d → Fin M₀ := fun r => ⟨Nat.floor (x r / ell), hα_idx r⟩
      refine Set.mem_iUnion.mpr ⟨α, fun r _ => ?_⟩
      simp only [Set.mem_Ico, aSub, bSub, α]
      have hnn : 0 ≤ x r / ell := div_nonneg (hx1 r (Set.mem_univ r)).1 hell_pos.le
      exact ⟨(le_div_iff₀ hell_pos).mp (Nat.floor_le hnn),
        (div_lt_iff₀ hell_pos).mp (Nat.lt_floor_add_one (x r / ell))⟩
    have hnull1 := measure_mono_null hdiff_sub (measure_iUnion_null fun r => volume_hyperplane_zero r (P.L : ℝ))
    have hnull2 : volume ((⋃ α : Fin d → Fin M₀, hSub α) \ axisBox (fun _ => (0 : ℝ)) (fun _ => (P.L : ℝ))) = 0 := by
      rw [Set.sdiff_eq_empty.mpr hsub, measure_empty]
    exact Filter.EventuallyEq.symm (ae_eq_set.mpr ⟨hnull1, hnull2⟩)
  -- Almost surely no point of `flatPts ω` hits any sub-cube grid hyperplane
  let gridVals : Finset ℝ := (Finset.range (M₀ + 1)).image fun k : ℕ => (k : ℝ) * ell
  have hgrid_ae : ∀ᵐ ω ∂P.muFlat, ∀ r : Fin d, ∀ x ∈ P.flatPts ω, x r ∉ gridVals := by
    rw [ae_all_iff]
    exact fun r => P.flatPts_ae_avoid_hyperplanes r gridVals
  -- Define `M_α(ω)` upper bound on `|boxDisc|` inside sub-cube `B_α`
  let A₀ : ℝ := 3 * (2 : ℝ) ^ d * P.C₁ * (Real.log (2 * U)) ^ d
  have hA₀_nn : 0 ≤ A₀ := by
    have hlog : 0 ≤ Real.log (2 * U) := Real.log_nonneg (by linarith)
    have := P.hC₁; positivity
  let Nsub : (Fin d → Fin M₀) → P.Omega → ℝ := fun α ω =>
    ((Finset.univ.filter fun k : Fin P.rMax => k.1 < P.rCount ω.1 ∧ ω.2 k ∈ axisBox (aSub α) (bSub α)).card : ℝ)
  let Msub : (Fin d → Fin M₀) → P.Omega → ℝ := fun α ω => A₀ + Nsub α ω
  -- Bound `E[(Msub α ω)^2]` uniformly in `α`
  let C_Msq : ℝ := (2 * (3 * (2 : ℝ) ^ d * P.C₁) ^ 2 +
      2 * (3 * (4 : ℝ) ^ d * P.C₁ + (3 * (2 : ℝ) ^ d * P.C₁) ^ 2)) * (Real.log (2 * U)) ^ (2 * d)
  have hMsub_meas : ∀ α, Measurable (Msub α) := by
    intro α
    refine measurable_const.add ?_
    have heq : Nsub α = fun ω => ∑ k : Fin P.rMax,
        if k.1 < P.rCount ω.1 ∧ ω.2 k ∈ axisBox (aSub α) (bSub α) then (1 : ℝ) else 0 := by
      ext ω; dsimp [Nsub]; rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun k _ => by split_ifs <;> simp
    rw [heq]
    refine Finset.measurable_sum _ fun k _ =>
      measurable_const.ite
        ((measurableSet_lt measurable_const (P.measurable_rCount.comp measurable_fst)).inter
          ((measurableSet_axisBox _ _).preimage ((measurable_pi_apply k).comp measurable_snd)))
        measurable_const
  have hMsub_sq_int : ∀ α, Integrable (fun ω => (Msub α ω) ^ 2) P.muFlat := by
    intro α
    refine (integrable_const ((A₀ + (P.rMax : ℝ)) ^ 2)).mono'
      ((hMsub_meas α).pow_const 2).aestronglyMeasurable (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hN_le : Nsub α ω ≤ (P.rMax : ℝ) := by
      dsimp [Nsub]
      have h1 : (Finset.univ.filter fun k : Fin P.rMax => k.1 < P.rCount ω.1 ∧ ω.2 k ∈ axisBox (aSub α) (bSub α)).card ≤
          Fintype.card (Fin P.rMax) := Finset.card_filter_le _ _
      rw [Fintype.card_fin] at h1; exact_mod_cast h1
    have hN_nn : 0 ≤ Nsub α ω := Nat.cast_nonneg _
    nlinarith
  have hMsub_sq_exp : ∀ α, (∫ ω, (Msub α ω) ^ 2 ∂P.muFlat) ≤ C_Msq := by
    intro α
    have hN_int : Integrable (fun ω => (Nsub α ω) ^ 2) P.muFlat := by
      have hN_meas : Measurable (Nsub α) := by
        have heq : Nsub α = fun ω => Msub α ω - A₀ := by ext ω; dsimp [Msub]; ring
        rw [heq]; exact (hMsub_meas α).sub measurable_const
      refine (integrable_const ((P.rMax : ℝ) ^ 2)).mono'
        (hN_meas.pow_const 2).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω => ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have hN_le : Nsub α ω ≤ (P.rMax : ℝ) := by
        dsimp [Nsub]
        have h1 := Finset.card_filter_le (Finset.univ : Finset (Fin P.rMax))
          (fun k => k.1 < P.rCount ω.1 ∧ ω.2 k ∈ axisBox (aSub α) (bSub α))
        rw [Finset.card_univ, Fintype.card_fin] at h1; exact_mod_cast h1
      nlinarith [show (0 : ℝ) ≤ Nsub α ω from Nat.cast_nonneg _]
    have hN_exp : (∫ ω, (Nsub α ω) ^ 2 ∂P.muFlat) ≤
        (3 * (4 : ℝ) ^ d * P.C₁ + (3 * (2 : ℝ) ^ d * P.C₁) ^ 2) * (Real.log (2 * U)) ^ (2 * d) := by
      rw [muFlat, integral_prod _ hN_int]
      let p_box : ℝ := (∏ r : Fin d, (bSub α r - aSub α r)) / (P.L : ℝ) ^ d
      have hp_eq : p_box = (ell / (P.L : ℝ)) ^ d := by
        dsimp [p_box]
        have hprod : (∏ r : Fin d, (bSub α r - aSub α r)) = ell ^ d := by
          rw [Finset.prod_congr rfl fun r _ => (hab_sub α r).2.2.2, Finset.prod_const,
            Finset.card_univ, Fintype.card_fin]
        rw [hprod, ← div_pow]
      have hm_le : ∀ u ∈ axisBox (fun _ => (0 : ℝ)) (fun _ => 1),
          (P.rCount u : ℝ) * p_box ≤ 3 * (2 : ℝ) ^ d * P.C₁ * (Real.log (2 * U)) ^ d := by
        intro u hu
        have hrc := (P.rCount_bounds u hu).2.2.1
        have hlog_div : (Real.log (2 * (P.L : ℝ)) / (P.L : ℝ)) ^ d ≤
            (2 * (Real.log (2 * U) / U)) ^ d :=
          pow_le_pow_left₀ (div_nonneg P.log2L_pos.le P.L_pos.le)
            (log_two_mul_div_le hU_ge1 hU_leL (by exact_mod_cast P.hL2)) d
        have hell_pow : ell ^ d ≤ U ^ d := pow_le_pow_left₀ hell_pos.le hell_le_U d
        have h1 : (P.rCount u : ℝ) * p_box ≤ 3 * P.C₁ * (Real.log (2 * (P.L : ℝ)) / (P.L : ℝ)) ^ d * ell ^ d := by
          calc (P.rCount u : ℝ) * p_box
              = (P.rCount u : ℝ) * (ell ^ d / (P.L : ℝ) ^ d) := by rw [hp_eq, div_pow]
            _ ≤ (3 * P.C₁ * (Real.log (2 * (P.L : ℝ))) ^ d) * (ell ^ d / (P.L : ℝ) ^ d) :=
                mul_le_mul_of_nonneg_right hrc (by positivity)
            _ = 3 * P.C₁ * (Real.log (2 * (P.L : ℝ)) / (P.L : ℝ)) ^ d * ell ^ d := by
                rw [div_pow]; ring
        have h2 : 3 * P.C₁ * (Real.log (2 * (P.L : ℝ)) / (P.L : ℝ)) ^ d * ell ^ d ≤
            3 * P.C₁ * (2 * (Real.log (2 * U) / U)) ^ d * U ^ d := by
          refine mul_le_mul ?_ hell_pow (pow_nonneg hell_pos.le d) (by
            have := P.hC₁; have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ 2 * U); positivity)
          exact mul_le_mul_of_nonneg_left hlog_div (by have := P.hC₁; positivity)
        have h3 : 3 * P.C₁ * (2 * (Real.log (2 * U) / U)) ^ d * U ^ d =
            3 * (2 : ℝ) ^ d * P.C₁ * (Real.log (2 * U)) ^ d := by
          rw [mul_pow, div_pow]; field_simp [pow_ne_zero d hU_pos.ne']
        linarith
      have h1_le_log : (1 : ℝ) ≤ (2 : ℝ) ^ d * (Real.log (2 * U)) ^ d := by
        rw [← mul_pow]
        exact one_le_pow₀ (by linarith [half_le_log_two_mul hU_ge1])
      have hsec_le : ∀ᵐ u ∂P.muU,
          (∫ w, (Nsub α (u, w)) ^ 2 ∂P.muAdd) ≤
            (3 * (4 : ℝ) ^ d * P.C₁ + (3 * (2 : ℝ) ^ d * P.C₁) ^ 2) * (Real.log (2 * U)) ^ (2 * d) := by
        filter_upwards [ae_restrict_mem (measurableSet_axisBox _ _)] with u hu
        have hadd2 := P.addCount_sq_integral (aSub α) (bSub α)
          (fun r => ⟨(hab_sub α r).1, (hab_sub α r).2.1, (hab_sub α r).2.2.1⟩) u hu
        have hm := hm_le u hu
        have hm_nn : 0 ≤ (P.rCount u : ℝ) * p_box :=
          mul_nonneg (Nat.cast_nonneg _) (by rw [hp_eq]; positivity)
        have hsq : ((P.rCount u : ℝ) * p_box) ^ 2 ≤ (3 * (2 : ℝ) ^ d * P.C₁) ^ 2 * (Real.log (2 * U)) ^ (2 * d) := by
          calc ((P.rCount u : ℝ) * p_box) ^ 2
              ≤ (3 * (2 : ℝ) ^ d * P.C₁ * (Real.log (2 * U)) ^ d) ^ 2 := pow_le_pow_left₀ hm_nn hm 2
            _ = (3 * (2 : ℝ) ^ d * P.C₁) ^ 2 * (Real.log (2 * U)) ^ (2 * d) := by
                rw [mul_pow, ← pow_mul, mul_comm d 2]
        have hlin : (P.rCount u : ℝ) * p_box ≤ 3 * (4 : ℝ) ^ d * P.C₁ * (Real.log (2 * U)) ^ (2 * d) := by
          calc (P.rCount u : ℝ) * p_box
              ≤ (3 * (2 : ℝ) ^ d * P.C₁ * (Real.log (2 * U)) ^ d) * 1 := by linarith
            _ ≤ (3 * (2 : ℝ) ^ d * P.C₁ * (Real.log (2 * U)) ^ d) * ((2 : ℝ) ^ d * (Real.log (2 * U)) ^ d) :=
                mul_le_mul_of_nonneg_left h1_le_log hA₀_nn
            _ = 3 * (4 : ℝ) ^ d * P.C₁ * (Real.log (2 * U)) ^ (2 * d) := by
                have h4 : (2 : ℝ) ^ d * (2 : ℝ) ^ d = (4 : ℝ) ^ d := by rw [← mul_pow]; norm_num
                have hlog2 : (Real.log (2 * U)) ^ d * (Real.log (2 * U)) ^ d = (Real.log (2 * U)) ^ (2 * d) := by
                  rw [← pow_add, ← two_mul d]
                calc (3 * (2 : ℝ) ^ d * P.C₁ * (Real.log (2 * U)) ^ d) * ((2 : ℝ) ^ d * (Real.log (2 * U)) ^ d)
                    = 3 * ((2 : ℝ) ^ d * (2 : ℝ) ^ d) * P.C₁ * ((Real.log (2 * U)) ^ d * (Real.log (2 * U)) ^ d) := by ring
                  _ = 3 * (4 : ℝ) ^ d * P.C₁ * (Real.log (2 * U)) ^ (2 * d) := by rw [h4, hlog2]
        calc (∫ w, (Nsub α (u, w)) ^ 2 ∂P.muAdd)
            ≤ (P.rCount u : ℝ) * p_box + ((P.rCount u : ℝ) * p_box) ^ 2 := hadd2
          _ ≤ 3 * (4 : ℝ) ^ d * P.C₁ * (Real.log (2 * U)) ^ (2 * d) +
                (3 * (2 : ℝ) ^ d * P.C₁) ^ 2 * (Real.log (2 * U)) ^ (2 * d) := add_le_add hlin hsq
          _ = (3 * (4 : ℝ) ^ d * P.C₁ + (3 * (2 : ℝ) ^ d * P.C₁) ^ 2) * (Real.log (2 * U)) ^ (2 * d) := by ring
      calc (∫ u, ∫ w, (Nsub α (u, w)) ^ 2 ∂P.muAdd ∂P.muU)
          ≤ ∫ _u, ((3 * (4 : ℝ) ^ d * P.C₁ + (3 * (2 : ℝ) ^ d * P.C₁) ^ 2) *
              (Real.log (2 * U)) ^ (2 * d)) ∂P.muU :=
            integral_mono_ae hN_int.integral_prod_left (integrable_const _) hsec_le
        _ = (3 * (4 : ℝ) ^ d * P.C₁ + (3 * (2 : ℝ) ^ d * P.C₁) ^ 2) * (Real.log (2 * U)) ^ (2 * d) := by
            rw [integral_const, probReal_univ, one_smul]
    have hpt2 : ∀ ω, (Msub α ω) ^ 2 ≤ 2 * A₀ ^ 2 + 2 * (Nsub α ω) ^ 2 := fun ω => by
      dsimp [Msub]; nlinarith [sq_nonneg (A₀ - Nsub α ω)]
    calc (∫ ω, (Msub α ω) ^ 2 ∂P.muFlat)
        ≤ ∫ ω, (2 * A₀ ^ 2 + 2 * (Nsub α ω) ^ 2) ∂P.muFlat :=
          integral_mono (hMsub_sq_int α) ((integrable_const _).add (hN_int.const_mul 2)) hpt2
      _ = 2 * A₀ ^ 2 + 2 * ∫ ω, (Nsub α ω) ^ 2 ∂P.muFlat := by
          rw [integral_add (integrable_const _) (hN_int.const_mul 2), integral_const, probReal_univ,
            one_smul, integral_const_mul]
      _ ≤ 2 * A₀ ^ 2 + 2 * ((3 * (4 : ℝ) ^ d * P.C₁ + (3 * (2 : ℝ) ^ d * P.C₁) ^ 2) *
            (Real.log (2 * U)) ^ (2 * d)) := by gcongr
      _ = C_Msq := by
          dsimp [C_Msq, A₀]
          have hlog2 : ((Real.log (2 * U)) ^ d) ^ 2 = (Real.log (2 * U)) ^ (2 * d) := by
            rw [← pow_mul, mul_comm d 2]
          rw [mul_pow, hlog2]; ring
  -- Pointwise a.e. sub-cube decomposition and double-box IBP bound
  let sepFn : (Fin d → Fin M₀) → (Fin d → Fin M₀) → Fin d → ℝ := fun α β r =>
    ((max (|((α r).1 : ℤ) - ((β r).1 : ℤ)| - 1) 0 : ℤ) : ℝ)
  have hpointwise_ae : ∀ᵐ ω ∂P.muFlat,
      boxGaussEnergy (fun _ => (0 : ℝ)) (fun _ => (P.L : ℝ))
        (fun _ => (0 : ℝ)) (fun _ => (P.L : ℝ)) (P.flatPts ω) (P.flatPts ω) t ≤
      ∑ α : Fin d → Fin M₀, ∑ β : Fin d → Fin M₀,
        ((40 * Real.pi) ^ d * (∏ r : Fin d, Real.exp (-(Real.pi / 8) * (sepFn α β r) ^ 2))) *
          ((1 / 2 : ℝ) * ((Msub α ω) ^ 2 + (Msub β ω) ^ 2)) := by
    filter_upwards [P.flatPts_ae_good, hgrid_ae] with ω ⟨hu, hw, hinj, hdisj, _⟩ hgrid
    let Psub : (Fin d → Fin M₀) → Finset (Fin d → ℝ) := fun α =>
      (P.flatPts ω).filter fun x => x ∈ axisBox (aSub α) (bSub α)
    have hsub_all : ∀ p ∈ P.flatPts ω, p ∈ axisBox (fun _ => (0 : ℝ)) (fun _ => (P.L : ℝ)) := by
      intro p hp; unfold flatPts at hp
      rcases Finset.mem_union.mp hp with hp1 | hp2
      · rcases Finset.mem_image.mp hp1 with ⟨n, hn, rfl⟩; exact (Finset.mem_filter.mp hn).2
      · rcases Finset.mem_image.mp hp2 with ⟨k, _, rfl⟩; exact hw k
    -- Every `p ∈ flatPts ω` lies in a unique `Psub α` (since it misses all grid hyperplanes)
    have hPsub_disj : Pairwise fun α β : Fin d → Fin M₀ => Disjoint (Psub α) (Psub β) := by
      intro α β hne
      rw [Finset.disjoint_left]; intro p hp1 hp2
      have h1 := Finset.mem_filter.mp hp1
      have h2 := Finset.mem_filter.mp hp2
      have hp_open : ∀ γ, p ∈ axisBox (aSub γ) (bSub γ) → p ∈ hSub γ := by
        intro γ hγ r _
        have hr := hγ r (Set.mem_univ r)
        refine ⟨hr.1, lt_of_le_of_ne hr.2 fun heq => ?_⟩
        apply hgrid r p h1.1
        refine Finset.mem_image.mpr ⟨(γ r).1 + 1, Finset.mem_range.mpr (by have := (γ r).2; omega), ?_⟩
        push_cast; exact heq.symm
      exact Set.disjoint_left.mp (hhSub_disj hne) (hp_open α h1.2) (hp_open β h2.2)
    have hPsub_union : (Finset.univ.biUnion Psub) = P.flatPts ω := by
      ext p
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Psub, Finset.mem_filter]
      constructor
      · rintro ⟨_, hp, _⟩; exact hp
      · intro hp
        have hpL := hsub_all p hp
        have hltL : ∀ r : Fin d, p r < (P.L : ℝ) := fun r =>
          lt_of_le_of_ne (hpL r (Set.mem_univ r)).2 fun heq => by
            apply hgrid r p hp
            refine Finset.mem_image.mpr ⟨M₀, Finset.mem_range.mpr (Nat.lt_succ_self M₀), ?_⟩
            have hMell : (M₀ : ℝ) * ell = (P.L : ℝ) := by dsimp [ell]; field_simp [hM₀_pos.ne']
            linarith
        have hidx : ∀ r : Fin d, Nat.floor (p r / ell) < M₀ := fun r =>
          (Nat.floor_lt (div_nonneg (hpL r (Set.mem_univ r)).1 hell_pos.le)).mpr (by
            rw [div_lt_iff₀ hell_pos]
            have hMell : (M₀ : ℝ) * ell = (P.L : ℝ) := by dsimp [ell]; field_simp [hM₀_pos.ne']
            linarith [hltL r])
        refine ⟨fun r => ⟨Nat.floor (p r / ell), hidx r⟩, hp, fun r _ => ?_⟩
        simp only [Set.mem_Icc, aSub, bSub]
        have hnn : 0 ≤ p r / ell := div_nonneg (hpL r (Set.mem_univ r)).1 hell_pos.le
        exact ⟨(le_div_iff₀ hell_pos).mp (Nat.floor_le hnn),
          ((div_lt_iff₀ hell_pos).mp (Nat.lt_floor_add_one (p r / ell))).le⟩
    -- Bilinear decomposition of `boxGaussEnergy` over sub-cube pairs `(α, β)`
    have hdecomp : boxGaussEnergy (fun _ => (0 : ℝ)) (fun _ => (P.L : ℝ))
        (fun _ => (0 : ℝ)) (fun _ => (P.L : ℝ)) (P.flatPts ω) (P.flatPts ω) t =
        ∑ α : Fin d → Fin M₀, ∑ β : Fin d → Fin M₀,
          boxGaussEnergy (aSub α) (bSub α) (aSub β) (bSub β) (Psub α) (Psub β) t := by
      have hint_gp : ∀ x : Fin d → ℝ,
          IntegrableOn (fun y : Fin d → ℝ => gaussProd t x y)
            (axisBox (fun _ => (0 : ℝ)) (fun _ => (P.L : ℝ))) := fun x =>
        (by unfold gaussProd gauss1D; refine continuous_finsetProd _ fun _ _ => by fun_prop :
          Continuous fun y => gaussProd t x y).continuousOn.integrableOn_compact (isCompact_axisBox _ _)
      have hsplit_int : ∀ (f : (Fin d → ℝ) → ℝ),
          IntegrableOn f (axisBox (fun _ => (0 : ℝ)) (fun _ => (P.L : ℝ))) →
          (∫ x : Fin d → ℝ in axisBox (fun _ => (0 : ℝ)) (fun _ => (P.L : ℝ)), f x) =
          ∑ α : Fin d → Fin M₀, ∫ x : Fin d → ℝ in axisBox (aSub α) (bSub α), f x := by
        intro f hf
        rw [← Measure.restrict_congr_set hunion_ae]
        have hun_fin : (⋃ α : Fin d → Fin M₀, hSub α) = ⋃ α ∈ (Finset.univ : Finset (Fin d → Fin M₀)), hSub α := by
          simp
        rw [hun_fin, integral_biUnion_finset Finset.univ (fun α _ => hhSub_meas α)
          (fun α _ β _ h => hhSub_disj h) (fun α _ => hf.mono_set fun x hx r _ => by
            have hr := hx r (Set.mem_univ r); exact ⟨(hab_sub α r).1.trans hr.1, hr.2.le.trans (hab_sub α r).2.2.1⟩)]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [Measure.restrict_congr_set (hhSub_ae_eq α)]
      have hinner_split : ∀ x : Fin d → ℝ,
          ((∑ q ∈ P.flatPts ω, gaussProd t x q) -
            ∫ y : Fin d → ℝ in axisBox (fun _ => (0 : ℝ)) (fun _ => (P.L : ℝ)), gaussProd t x y) =
          ∑ β : Fin d → Fin M₀, ((∑ q ∈ Psub β, gaussProd t x q) -
            ∫ y : Fin d → ℝ in axisBox (aSub β) (bSub β), gaussProd t x y) := by
        intro x
        rw [← hPsub_union, Finset.sum_biUnion (fun α _ β _ h => hPsub_disj h),
          hsplit_int _ (hint_gp x), ← Finset.sum_sub_distrib]
      unfold boxGaussEnergy
      simp_rw [hinner_split]
      rw [← hPsub_union, Finset.sum_biUnion (fun α _ β _ h => hPsub_disj h)]
      have hint_inner : ∀ β : Fin d → Fin M₀,
          IntegrableOn (fun x : Fin d → ℝ => (∑ q ∈ Psub β, gaussProd t x q) -
            ∫ y : Fin d → ℝ in axisBox (aSub β) (bSub β), gaussProd t x y)
            (axisBox (fun _ => (0 : ℝ)) (fun _ => (P.L : ℝ))) := by
        intro β
        have h1 : IntegrableOn (fun x => ∑ q ∈ Psub β, gaussProd t x q)
            (axisBox (fun _ => (0 : ℝ)) (fun _ => (P.L : ℝ))) :=
          integrable_finsetSum _ fun q _ =>
            (by unfold gaussProd gauss1D; refine continuous_finsetProd _ fun _ _ => by fun_prop :
              Continuous fun x => gaussProd t x q).continuousOn.integrableOn_compact (isCompact_axisBox _ _)
        have h2 : IntegrableOn (fun x => ∫ y : Fin d → ℝ in axisBox (aSub β) (bSub β), gaussProd t x y)
            (axisBox (fun _ => (0 : ℝ)) (fun _ => (P.L : ℝ))) := by
          have : IsFiniteMeasure (volume.restrict (axisBox (fun _ : Fin d => (0 : ℝ)) (fun _ => (P.L : ℝ)))) :=
            ⟨by rw [Measure.restrict_apply_univ, volume_cubeL P.L_pos.le]; exact ENNReal.ofReal_lt_top⟩
          have : IsFiniteMeasure (volume.restrict (axisBox (aSub β) (bSub β))) :=
            ⟨by rw [Measure.restrict_apply_univ]; exact (isCompact_axisBox _ _).measure_lt_top⟩
          have hgp_c : Continuous (fun p : (Fin d → ℝ) × (Fin d → ℝ) => gaussProd t p.1 p.2) := by
            unfold gaussProd gauss1D; refine continuous_finsetProd _ fun _ _ => by fun_prop
          have hprod : Integrable (fun p : (Fin d → ℝ) × (Fin d → ℝ) => gaussProd t p.1 p.2)
              ((volume.restrict (axisBox (fun _ => (0 : ℝ)) (fun _ => (P.L : ℝ)))).prod
                (volume.restrict (axisBox (aSub β) (bSub β)))) :=
            (integrable_const (1 : ℝ)).mono' hgp_c.measurable.aestronglyMeasurable
              (Filter.Eventually.of_forall fun p => by
                rw [gaussProd_eq_exp_norm_sq, Real.norm_of_nonneg (Real.exp_nonneg _)]
                exact Real.exp_le_one_iff.mpr (by rw [neg_mul, neg_mul]; linarith [show 0 ≤ Real.pi * t *
                  ‖(EuclideanSpace.equiv (Fin d) ℝ).symm p.1 - (EuclideanSpace.equiv (Fin d) ℝ).symm p.2‖ ^ 2 by positivity]))
          exact hprod.integral_prod_left
        exact h1.sub h2
      rw [hsplit_int _ (integrable_finsetSum _ fun β _ => hint_inner β), ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [Finset.sum_comm, integral_finsetSum _ fun β _ => (hint_inner β).mono_set fun x hx r _ => by
        have hr := hx r (Set.mem_univ r); exact ⟨(hab_sub α r).1.trans hr.1, hr.2.trans (hab_sub α r).2.2.1⟩,
        ← Finset.sum_sub_distrib]
    -- Bound `|boxDisc|` on each sub-cube `B_α` by `Msub α ω`
    have hdisc_sub : ∀ (α : Fin d → Fin M₀) (I : Finset (Fin d)),
        ∀ u ∈ boxI (aSub α) (bSub α) I,
          |boxDisc (aSub α) (bSub α) (Psub α) I u| ≤ Msub α ω := by
      intro α I u huI
      let b' : Fin d → ℝ := fun r => if r ∈ I then u r else bSub α r
      have hb'_sub : ∀ r : Fin d, 0 ≤ aSub α r ∧ aSub α r ≤ b' r ∧ b' r ≤ (P.L : ℝ) ∧ b' r - aSub α r ≤ max 2 U := by
        intro r; dsimp [b']
        have hsr := hab_sub α r
        by_cases hr : r ∈ I
        · have hur := huI r (Set.mem_univ r)
          simp only [hr, ↓reduceIte, Set.mem_Icc] at hur ⊢
          exact ⟨hsr.1, hur.1, hur.2.trans hsr.2.2.1,
            (by linarith [hsr.2.2.2] : u r - aSub α r ≤ ell).trans (hell_le_U.trans (le_max_right 2 U))⟩
        · simp only [hr, ↓reduceIte]
          exact ⟨hsr.1, hsr.2.1, hsr.2.2.1, hsr.2.2.2 ▸ hell_le_U.trans (le_max_right 2 U)⟩
      have hlat_d := P.latPts_box_discrepancy ω.1 hu (max 2 U) (aSub α) b' (le_max_left 2 U) hb'_sub
      have hlog_max : P.C₁ * (Real.log (2 * max 2 U)) ^ d ≤ P.C₁ * (2 : ℝ) ^ d * (Real.log (2 * U)) ^ d := by
        have h1 : (Real.log (2 * max 2 U)) ^ d ≤ (2 * Real.log (2 * U)) ^ d :=
          pow_le_pow_left₀ (Real.log_nonneg (by linarith [le_max_left (2 : ℝ) U])) (log_two_mul_max_le hU_ge1) d
        rw [mul_pow] at h1
        have := mul_le_mul_of_nonneg_left h1 P.hC₁.le
        linarith
      have hfilt_lat : ((P.latPts ω.1).filter fun x => x ∈ axisBox (aSub α) b') =
          ((P.latPts ω.1).filter fun x => x ∈ axisBox (aSub α) (bSub α)).filter fun x => ∀ r ∈ I, x r ≤ u r := by
        ext x
        simp only [Finset.mem_filter, axisBox, Set.mem_univ_pi, Set.mem_Icc, b']
        constructor
        · rintro ⟨hx, h⟩
          refine ⟨⟨hx, fun r => ?_⟩, fun r hr => ?_⟩
          · have hr' := h r
            by_cases hri : r ∈ I
            · simp only [hri, ↓reduceIte] at hr'
              have hur := huI r (Set.mem_univ r); simp only [hri, ↓reduceIte, Set.mem_Icc] at hur
              exact ⟨hr'.1, hr'.2.trans hur.2⟩
            · simpa [hri] using hr'
          · have := h r; simp only [hr, ↓reduceIte] at this; exact this.2
        · rintro ⟨⟨hx, h1⟩, h2⟩
          refine ⟨hx, fun r => ?_⟩
          by_cases hri : r ∈ I
          · simp only [hri, ↓reduceIte]; exact ⟨(h1 r).1, h2 r hri⟩
          · simp only [hri, ↓reduceIte]; exact h1 r
      let addSet := (Finset.univ.filter fun k : Fin P.rMax => k.1 < P.rCount ω.1).image ω.2
      have hPsub_split : Psub α = ((P.latPts ω.1).filter fun x => x ∈ axisBox (aSub α) (bSub α)) ∪
          (addSet.filter fun x => x ∈ axisBox (aSub α) (bSub α)) := by
        unfold Psub flatPts; exact Finset.filter_union _ _ _
      have hdisj_sub : Disjoint
          (((P.latPts ω.1).filter fun x => x ∈ axisBox (aSub α) (bSub α)).filter fun x => ∀ r ∈ I, x r ≤ u r)
          ((addSet.filter fun x => x ∈ axisBox (aSub α) (bSub α)).filter fun x => ∀ r ∈ I, x r ≤ u r) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        rcases Finset.mem_image.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx2).1).1 with ⟨k, _, rfl⟩
        exact hdisj k (Finset.mem_filter.mp (Finset.mem_filter.mp hx1).1).1
      have hcard_split : ((Psub α).filter fun x => ∀ r ∈ I, x r ≤ u r).card =
          ((P.latPts ω.1).filter fun x => x ∈ axisBox (aSub α) b').card +
          ((addSet.filter fun x => x ∈ axisBox (aSub α) (bSub α)).filter fun x => ∀ r ∈ I, x r ≤ u r).card := by
        rw [hfilt_lat, hPsub_split, Finset.filter_union, Finset.card_union_of_disjoint hdisj_sub]
      have hadd_le_N : (((addSet.filter fun x => x ∈ axisBox (aSub α) (bSub α)).filter fun x => ∀ r ∈ I, x r ≤ u r).card : ℝ) ≤
          Nsub α ω := by
        have h1 : ((addSet.filter fun x => x ∈ axisBox (aSub α) (bSub α)).filter fun x => ∀ r ∈ I, x r ≤ u r).card ≤
            (addSet.filter fun x => x ∈ axisBox (aSub α) (bSub α)).card := Finset.card_filter_le _ _
        have h2 : (addSet.filter fun x => x ∈ axisBox (aSub α) (bSub α)).card =
            (Finset.univ.filter fun k : Fin P.rMax => k.1 < P.rCount ω.1 ∧ ω.2 k ∈ axisBox (aSub α) (bSub α)).card := by
          dsimp [addSet]
          rw [Finset.filter_image, Finset.card_image_of_injective _ hinj, Finset.filter_filter]
        dsimp only [Nsub]; exact_mod_cast (h2 ▸ h1)
      have hvol_eq : (∏ r : Fin d, if r ∈ I then u r - aSub α r else bSub α r - aSub α r) =
          ∏ r : Fin d, (b' r - aSub α r) :=
        Finset.prod_congr rfl fun r _ => by by_cases hr : r ∈ I <;> simp [b', hr]
      have hvol_nn : 0 ≤ ∏ r : Fin d, (b' r - aSub α r) :=
        Finset.prod_nonneg fun r _ => sub_nonneg.mpr (hb'_sub r).2.1
      have hvol_le : (∏ r : Fin d, (b' r - aSub α r)) ≤ U ^ d := by
        have hpow : U ^ d = ∏ _r : Fin d, U := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        rw [hpow]
        refine Finset.prod_le_prod₀ (fun r _ => sub_nonneg.mpr (hb'_sub r).2.1) fun r _ => ?_
        dsimp [b']; by_cases hr : r ∈ I
        · have hur := huI r (Set.mem_univ r); simp only [hr, ↓reduceIte, Set.mem_Icc] at hur ⊢
          linarith [(hab_sub α r).2.2.2, hell_le_U]
        · simp only [hr, ↓reduceIte, (hab_sub α r).2.2.2]; exact hell_le_U
      have h1mrho : (1 - P.rho) * (∏ r : Fin d, (b' r - aSub α r)) ≤
          2 * (2 : ℝ) ^ d * P.C₁ * (Real.log (2 * U)) ^ d := by
        have h1 : 1 - P.rho = 2 * P.C₁ * (Real.log (2 * (P.L : ℝ)) / (P.L : ℝ)) ^ d := by
          unfold rho; rw [div_pow]; ring
        rw [h1]
        have hlog_div : (Real.log (2 * (P.L : ℝ)) / (P.L : ℝ)) ^ d ≤ (2 * (Real.log (2 * U) / U)) ^ d :=
          pow_le_pow_left₀ (div_nonneg P.log2L_pos.le P.L_pos.le)
            (log_two_mul_div_le hU_ge1 hU_leL (by exact_mod_cast P.hL2)) d
        have h2 : (2 * P.C₁ * (Real.log (2 * (P.L : ℝ)) / (P.L : ℝ)) ^ d) * (∏ r : Fin d, (b' r - aSub α r)) ≤
            (2 * P.C₁ * (2 * (Real.log (2 * U) / U)) ^ d) * U ^ d :=
          mul_le_mul (mul_le_mul_of_nonneg_left hlog_div (by have := P.hC₁; positivity))
            hvol_le hvol_nn (by have := P.hC₁; have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ 2 * U); positivity)
        have h3 : (2 * P.C₁ * (2 * (Real.log (2 * U) / U)) ^ d) * U ^ d =
            2 * (2 : ℝ) ^ d * P.C₁ * (Real.log (2 * U)) ^ d := by
          rw [mul_pow, div_pow]; field_simp [pow_ne_zero d hU_pos.ne']
        linarith
      unfold boxDisc
      rw [hcard_split, Nat.cast_add, hvol_eq]
      have hsplit_num :
          (((P.latPts ω.1).filter fun x => x ∈ axisBox (aSub α) b').card : ℝ) +
            (((addSet.filter fun x => x ∈ axisBox (aSub α) (bSub α)).filter fun x => ∀ r ∈ I, x r ≤ u r).card : ℝ) -
            ∏ r : Fin d, (b' r - aSub α r) =
          ((((P.latPts ω.1).filter fun x => x ∈ axisBox (aSub α) b').card : ℝ) -
            P.rho * ∏ r : Fin d, (b' r - aSub α r)) +
          (((addSet.filter fun x => x ∈ axisBox (aSub α) (bSub α)).filter fun x => ∀ r ∈ I, x r ≤ u r).card : ℝ) -
          (1 - P.rho) * ∏ r : Fin d, (b' r - aSub α r) := by ring
      rw [hsplit_num]
      have htri1 := abs_sub
        ((((P.latPts ω.1).filter fun x => x ∈ axisBox (aSub α) b').card : ℝ) -
          P.rho * ∏ r : Fin d, (b' r - aSub α r) +
          (((addSet.filter fun x => x ∈ axisBox (aSub α) (bSub α)).filter fun x => ∀ r ∈ I, x r ≤ u r).card : ℝ))
        ((1 - P.rho) * ∏ r : Fin d, (b' r - aSub α r))
      have htri2 := abs_add_le
        ((((P.latPts ω.1).filter fun x => x ∈ axisBox (aSub α) b').card : ℝ) -
          P.rho * ∏ r : Fin d, (b' r - aSub α r))
        (((addSet.filter fun x => x ∈ axisBox (aSub α) (bSub α)).filter fun x => ∀ r ∈ I, x r ≤ u r).card : ℝ)
      have habs_add : |(((addSet.filter fun x => x ∈ axisBox (aSub α) (bSub α)).filter fun x => ∀ r ∈ I, x r ≤ u r).card : ℝ)| =
          (((addSet.filter fun x => x ∈ axisBox (aSub α) (bSub α)).filter fun x => ∀ r ∈ I, x r ≤ u r).card : ℝ) :=
        abs_of_nonneg (Nat.cast_nonneg _)
      have habs_rho : |(1 - P.rho) * ∏ r : Fin d, (b' r - aSub α r)| =
          (1 - P.rho) * ∏ r : Fin d, (b' r - aSub α r) :=
        abs_of_nonneg (mul_nonneg (by linarith [P.rho_lt_one]) hvol_nn)
      dsimp [Msub, A₀]; linarith
    -- Apply `boxGaussEnergy_subcube_bound` to every pair `(α, β)`
    rw [hdecomp]
    refine Finset.sum_le_sum fun α _ => Finset.sum_le_sum fun β _ => ?_
    have hsep : ∀ r : Fin d, ∀ x ∈ Set.Icc (aSub α r) (bSub α r),
        ∀ y ∈ Set.Icc (aSub β r) (bSub β r), (1 / 2 : ℝ) * sepFn α β r * U ≤ |x - y| := by
      intro r x hx y hy
      dsimp [sepFn]
      have h1 : ((max (|((α r).1 : ℤ) - ((β r).1 : ℤ)| - 1) 0 : ℤ) : ℝ) * ell ≤ |x - y| := by
        by_cases hclose : |((α r).1 : ℤ) - ((β r).1 : ℤ)| ≤ 1
        · rw [max_eq_right (by omega : |((α r).1 : ℤ) - ((β r).1 : ℤ)| - 1 ≤ 0)]
          simp [abs_nonneg]
        · rw [max_eq_left (by omega : 0 ≤ |((α r).1 : ℤ) - ((β r).1 : ℤ)| - 1)]
          simp only [aSub, bSub, Set.mem_Icc] at hx hy
          rcases le_or_gt (α r).1 (β r).1 with hle | hgt
          · have habs : |((α r).1 : ℤ) - ((β r).1 : ℤ)| = ((β r).1 : ℤ) - ((α r).1 : ℤ) := by
              rw [abs_of_nonpos (by omega)]; ring
            rw [habs]; push_cast
            have hlt : (((β r).1 : ℝ) - ((α r).1 : ℝ) - 1) * ell ≤ y - x := by nlinarith [hx.2, hy.1]
            exact hlt.trans (by rw [← abs_neg, neg_sub]; exact le_abs_self _)
          · have habs : |((α r).1 : ℤ) - ((β r).1 : ℤ)| = ((α r).1 : ℤ) - ((β r).1 : ℤ) := abs_of_pos (by omega)
            rw [habs]; push_cast
            have hlt : (((α r).1 : ℝ) - ((β r).1 : ℝ) - 1) * ell ≤ x - y := by nlinarith [hx.1, hy.2]
            exact hlt.trans (le_abs_self _)
      have hnn : 0 ≤ ((max (|((α r).1 : ℤ) - ((β r).1 : ℤ)| - 1) 0 : ℤ) : ℝ) := by
        exact_mod_cast le_max_right (|((α r).1 : ℤ) - ((β r).1 : ℤ)| - 1) 0
      calc (1 / 2 : ℝ) * ((max (|((α r).1 : ℤ) - ((β r).1 : ℤ)| - 1) 0 : ℤ) : ℝ) * U
          = ((max (|((α r).1 : ℤ) - ((β r).1 : ℤ)| - 1) 0 : ℤ) : ℝ) * (U / 2) := by ring
        _ ≤ ((max (|((α r).1 : ℤ) - ((β r).1 : ℤ)| - 1) 0 : ℤ) : ℝ) * ell :=
            mul_le_mul_of_nonneg_left hU_le_2ell hnn
        _ ≤ |x - y| := h1
    have hbd := boxGaussEnergy_subcube_bound (aSub α) (bSub α) (aSub β) (bSub β) (sepFn α β)
      t U (Msub α ω) (Msub β ω) (Psub α) (Psub β) ht0 hU_pos htU
      (fun r => ⟨(hab_sub α r).2.1, (hab_sub α r).2.2.2 ▸ hell_le_U⟩)
      (fun r => ⟨(hab_sub β r).2.1, (hab_sub β r).2.2.2 ▸ hell_le_U⟩)
      (fun r => by dsimp [sepFn]; exact_mod_cast le_max_right _ (0 : ℤ))
      hsep
      (fun p hp => (Finset.mem_filter.mp hp).2)
      (fun q hq => (Finset.mem_filter.mp hq).2)
      (add_nonneg hA₀_nn (Nat.cast_nonneg _)) (add_nonneg hA₀_nn (Nat.cast_nonneg _))
      (hdisc_sub α) (hdisc_sub β)
    have hamgm : Msub α ω * Msub β ω ≤ (1 / 2 : ℝ) * ((Msub α ω) ^ 2 + (Msub β ω) ^ 2) := by
      nlinarith [sq_nonneg (Msub α ω - Msub β ω)]
    calc boxGaussEnergy (aSub α) (bSub α) (aSub β) (bSub β) (Psub α) (Psub β) t
        ≤ (40 * Real.pi) ^ d * Msub α ω * Msub β ω *
            ∏ r : Fin d, Real.exp (-(Real.pi / 8) * (sepFn α β r) ^ 2) := (le_abs_self _).trans hbd
      _ = ((40 * Real.pi) ^ d * ∏ r : Fin d, Real.exp (-(Real.pi / 8) * (sepFn α β r) ^ 2)) *
            (Msub α ω * Msub β ω) := by ring
      _ ≤ ((40 * Real.pi) ^ d * ∏ r : Fin d, Real.exp (-(Real.pi / 8) * (sepFn α β r) ^ 2)) *
            ((1 / 2 : ℝ) * ((Msub α ω) ^ 2 + (Msub β ω) ^ 2)) :=
          mul_le_mul_of_nonneg_left hamgm (by
            have : 0 ≤ ∏ r : Fin d, Real.exp (-(Real.pi / 8) * (sepFn α β r) ^ 2) :=
              Finset.prod_nonneg fun _ _ => Real.exp_nonneg _
            positivity)
  -- Integrate `hpointwise_ae` over `P.muFlat` and sum over `α, β`
  have hint_pair : ∀ (α β : Fin d → Fin M₀),
      Integrable (fun ω => ((40 * Real.pi) ^ d * (∏ r : Fin d, Real.exp (-(Real.pi / 8) * (sepFn α β r) ^ 2))) *
        ((1 / 2 : ℝ) * ((Msub α ω) ^ 2 + (Msub β ω) ^ 2))) P.muFlat := fun α β =>
    (((hMsub_sq_int α).add (hMsub_sq_int β)).const_mul (1 / 2)).const_mul _
  have hint_rhs : Integrable (fun ω => ∑ α : Fin d → Fin M₀, ∑ β : Fin d → Fin M₀,
      ((40 * Real.pi) ^ d * (∏ r : Fin d, Real.exp (-(Real.pi / 8) * (sepFn α β r) ^ 2))) *
        ((1 / 2 : ℝ) * ((Msub α ω) ^ 2 + (Msub β ω) ^ 2))) P.muFlat :=
    integrable_finsetSum _ fun α _ => integrable_finsetSum _ fun β _ => hint_pair α β
  have hint_le : (∫ ω, boxGaussEnergy (fun _ => (0 : ℝ)) (fun _ => (P.L : ℝ))
      (fun _ => (0 : ℝ)) (fun _ => (P.L : ℝ)) (P.flatPts ω) (P.flatPts ω) t ∂P.muFlat) ≤
      ((440 * Real.pi) ^ d * (M₀ : ℝ) ^ d) * C_Msq := by
    have h1 := integral_mono_ae (P.boxGaussEnergy_flatPts_integrable t ht0) hint_rhs hpointwise_ae
    rw [integral_finsetSum _ fun α _ => integrable_finsetSum _ fun β _ => hint_pair α β] at h1
    have heach : ∀ α : Fin d → Fin M₀,
        (∫ ω, ∑ β : Fin d → Fin M₀,
          ((40 * Real.pi) ^ d * (∏ r : Fin d, Real.exp (-(Real.pi / 8) * (sepFn α β r) ^ 2))) *
            ((1 / 2 : ℝ) * ((Msub α ω) ^ 2 + (Msub β ω) ^ 2)) ∂P.muFlat) ≤
        (440 * Real.pi) ^ d * C_Msq := by
      intro α
      rw [integral_finsetSum _ fun β _ => hint_pair α β]
      have hterm : ∀ β : Fin d → Fin M₀,
          (∫ ω, ((40 * Real.pi) ^ d * (∏ r : Fin d, Real.exp (-(Real.pi / 8) * (sepFn α β r) ^ 2))) *
            ((1 / 2 : ℝ) * ((Msub α ω) ^ 2 + (Msub β ω) ^ 2)) ∂P.muFlat) ≤
          ((40 * Real.pi) ^ d * (∏ r : Fin d, Real.exp (-(Real.pi / 8) * (sepFn α β r) ^ 2))) * C_Msq := by
        intro β
        rw [integral_const_mul, integral_const_mul, integral_add (hMsub_sq_int α) (hMsub_sq_int β)]
        have havg : (1 / 2 : ℝ) * ((∫ ω, (Msub α ω) ^ 2 ∂P.muFlat) + ∫ ω, (Msub β ω) ^ 2 ∂P.muFlat) ≤ C_Msq := by
          linarith [hMsub_sq_exp α, hMsub_sq_exp β]
        exact mul_le_mul_of_nonneg_left havg (mul_nonneg (by positivity)
          (Finset.prod_nonneg fun _ _ => Real.exp_nonneg _))
      have hsum_β : (∑ β : Fin d → Fin M₀, ∏ r : Fin d, Real.exp (-(Real.pi / 8) * (sepFn α β r) ^ 2)) ≤
          (11 : ℝ) ^ d := by
        rw [← Fintype.prod_sum (fun r (j : Fin M₀) =>
          Real.exp (-(Real.pi / 8) * ((max (|((α r).1 : ℤ) - (j.1 : ℤ)| - 1) 0 : ℤ) : ℝ) ^ 2))]
        have hpow11 : (11 : ℝ) ^ d = ∏ _r : Fin d, (11 : ℝ) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        rw [hpow11]
        exact Finset.prod_le_prod₀ (fun r _ => Finset.sum_nonneg fun _ _ => Real.exp_nonneg _)
          (fun r _ => fin_sum_exp_sep_le M₀ (α r))
      calc ∑ β : Fin d → Fin M₀, ∫ ω, ((40 * Real.pi) ^ d * (∏ r : Fin d, Real.exp (-(Real.pi / 8) * (sepFn α β r) ^ 2))) *
              ((1 / 2 : ℝ) * ((Msub α ω) ^ 2 + (Msub β ω) ^ 2)) ∂P.muFlat
          ≤ ∑ β : Fin d → Fin M₀, ((40 * Real.pi) ^ d * (∏ r : Fin d, Real.exp (-(Real.pi / 8) * (sepFn α β r) ^ 2))) * C_Msq :=
            Finset.sum_le_sum fun β _ => hterm β
        _ = (40 * Real.pi) ^ d * (∑ β : Fin d → Fin M₀, ∏ r : Fin d, Real.exp (-(Real.pi / 8) * (sepFn α β r) ^ 2)) * C_Msq := by
            rw [← Finset.sum_mul, ← Finset.mul_sum]
        _ ≤ (40 * Real.pi) ^ d * (11 : ℝ) ^ d * C_Msq := by
            have hC_nn : 0 ≤ C_Msq := by
              dsimp [C_Msq]; have := P.hC₁; have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ 2 * U); positivity
            gcongr
        _ = (440 * Real.pi) ^ d * C_Msq := by
            rw [← mul_pow]; congr 2; ring
    have htot := h1.trans (Finset.sum_le_sum fun α _ => heach α)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_fin,
      Finset.prod_const, nsmul_eq_mul, Nat.cast_pow] at htot
    linarith
  -- Divide by `L^d` and use `M₀^d / L^d ≤ 2^d / U^d = 2^d * t^(d/2)`
  unfold D_flat
  have hM₀_pow : (M₀ : ℝ) ^ d / (P.L : ℝ) ^ d ≤ (2 : ℝ) ^ d * t ^ ((d : ℝ) / 2) := by
    have h1 : (M₀ : ℝ) ^ d ≤ (2 * (P.L : ℝ) / U) ^ d := pow_le_pow_left₀ hM₀_pos.le hM₀_le d
    have hU_pow : (U ^ d)⁻¹ = t ^ ((d : ℝ) / 2) := by
      dsimp [U]
      rw [← Real.rpow_natCast, ← Real.rpow_mul ht0.le, ← Real.rpow_neg ht0.le]
      congr 1; ring
    rw [div_le_iff₀ (pow_pos P.L_pos d)]
    calc (M₀ : ℝ) ^ d ≤ (2 * (P.L : ℝ) / U) ^ d := h1
      _ = (2 : ℝ) ^ d * (U ^ d)⁻¹ * (P.L : ℝ) ^ d := by rw [div_pow, mul_pow, div_eq_mul_inv]; ring
      _ = (2 : ℝ) ^ d * t ^ ((d : ℝ) / 2) * (P.L : ℝ) ^ d := by rw [hU_pow]
  have hC_nn : 0 ≤ C_Msq := by
    dsimp [C_Msq]; have := P.hC₁; have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ 2 * U); positivity
  calc (1 / (P.L : ℝ) ^ d) * ∫ ω, boxGaussEnergy (fun _ => (0 : ℝ)) (fun _ => (P.L : ℝ))
        (fun _ => (0 : ℝ)) (fun _ => (P.L : ℝ)) (P.flatPts ω) (P.flatPts ω) t ∂P.muFlat
      ≤ (1 / (P.L : ℝ) ^ d) * (((440 * Real.pi) ^ d * (M₀ : ℝ) ^ d) * C_Msq) :=
        mul_le_mul_of_nonneg_left hint_le (by positivity)
    _ = (440 * Real.pi) ^ d * ((M₀ : ℝ) ^ d / (P.L : ℝ) ^ d) * C_Msq := by ring
    _ ≤ (440 * Real.pi) ^ d * ((2 : ℝ) ^ d * t ^ ((d : ℝ) / 2)) * C_Msq := by gcongr
    _ = ((880 * Real.pi) ^ d * (2 * (3 * (2 : ℝ) ^ d * P.C₁) ^ 2 +
          2 * (3 * (4 : ℝ) ^ d * P.C₁ + (3 * (2 : ℝ) ^ d * P.C₁) ^ 2))) *
          t ^ ((d : ℝ) / 2) * (Real.log (2 * t ^ (-(1 : ℝ) / 2))) ^ (2 * d) := by
        dsimp [C_Msq, U]
        have h880 : (440 * Real.pi) ^ d * (2 : ℝ) ^ d = (880 * Real.pi) ^ d := by
          rw [← mul_pow]; congr 1; ring
        calc (440 * Real.pi) ^ d * ((2 : ℝ) ^ d * t ^ ((d : ℝ) / 2)) *
              ((2 * (3 * (2 : ℝ) ^ d * P.C₁) ^ 2 +
                2 * (3 * (4 : ℝ) ^ d * P.C₁ + (3 * (2 : ℝ) ^ d * P.C₁) ^ 2)) *
                Real.log (2 * t ^ (-(1 : ℝ) / 2)) ^ (2 * d))
            = ((440 * Real.pi) ^ d * (2 : ℝ) ^ d) *
              (2 * (3 * (2 : ℝ) ^ d * P.C₁) ^ 2 +
                2 * (3 * (4 : ℝ) ^ d * P.C₁ + (3 * (2 : ℝ) ^ d * P.C₁) ^ 2)) *
              t ^ ((d : ℝ) / 2) * Real.log (2 * t ^ (-(1 : ℝ) / 2)) ^ (2 * d) := by ring
          _ = _ := by rw [h880]

end FlatCubeParams

end SphericalCrystallization
