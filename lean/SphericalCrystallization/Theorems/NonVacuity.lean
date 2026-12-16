-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SphericalCrystallization.Core.Basic
public import SphericalCrystallization.Theorems.NonVacuity_CliffordTorus
public import SphericalCrystallization.Theorems.T10_DiskCounterexamples
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup

@[expose] public section

namespace SphericalCrystallization

open scoped BigOperators Topology ENNReal Matrix Classical Pointwise
open MeasureTheory Filter

/-! ### Part 1: Explicit volume-preserving `(1 + ε)`-bi-Lipschitz chart atlas for the Clifford torus -/

/-- Standalone bi-Lipschitz bound for `cliffordMap` on any box of side `4 h < ε < 1/2`. -/
lemma cliffordMap_biLipschitz_small {ε h : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (h4h_lt_eps : 4 * h < ε) (c w w' : Euc 2)
    (hw : ∀ r : Fin 2, |w r| ≤ 2 * h) (hw' : ∀ r : Fin 2, |w' r| ≤ 2 * h) :
    (1 + ε)⁻¹ * ‖w - w'‖ ≤ ‖cliffordMap (c + w) - cliffordMap (c + w')‖ ∧
    ‖cliffordMap (c + w) - cliffordMap (c + w')‖ ≤ (1 + ε) * ‖w - w'‖ := by
  have hdiff0 : |w 0 - w' 0| ≤ 4 * h := by
    calc |w 0 - w' 0| ≤ |w 0| + |w' 0| := abs_sub _ _
      _ ≤ 2 * h + 2 * h := add_le_add (hw 0) (hw' 0)
      _ = 4 * h := by ring
  have hdiff1 : |w 1 - w' 1| ≤ 4 * h := by
    calc |w 1 - w' 1| ≤ |w 1| + |w' 1| := abs_sub _ _
      _ ≤ 2 * h + 2 * h := add_le_add (hw 1) (hw' 1)
      _ = 4 * h := by ring
  have hchord_sq : ‖cliffordMap (c + w) - cliffordMap (c + w')‖ ^ 2 =
      4 * Real.sin ((w 0 - w' 0) / 2) ^ 2 + 4 * Real.sin ((w 1 - w' 1) / 2) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    obtain ⟨a0, a1, a2, a3⟩ := cliffordMap_apply (c + w)
    obtain ⟨b0, b1, b2, b3⟩ := cliffordMap_apply (c + w')
    rw [a0, a1, a2, a3, b0, b1, b2, b3]
    have h1 := chord_sq_circle ((c + w) 0) ((c + w') 0)
    have h2 := chord_sq_circle ((c + w) 1) ((c + w') 1)
    simp only [PiLp.add_apply, add_sub_add_left_eq_sub] at h1 h2 ⊢
    linarith
  have hww'_sq : ‖w - w'‖ ^ 2 = (w 0 - w' 0) ^ 2 + (w 1 - w' 1) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs]
  constructor
  · have h1d : ∀ t : ℝ, |t| ≤ 4 * h → (1 + ε)⁻¹ ^ 2 * t ^ 2 ≤ 4 * Real.sin (t / 2) ^ 2 := by
      intro t ht
      have ht1 : |t| ≤ 1 := by linarith
      have hsin := sin_ge_sub_cube_div_six (x := |t| / 2) (by positivity)
      have habs_sin : |Real.sin (t / 2)| = Real.sin (|t| / 2) := by
        rcases le_total 0 t with ht0 | ht0
        · rw [abs_of_nonneg ht0, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [(abs_le.mp ht1).2, Real.pi_gt_three]))]
        · have hle : -t / 2 ≤ Real.pi := by linarith [Real.pi_gt_three, (abs_le.mp ht1).1]
          rw [abs_of_nonpos ht0, show (-t) / 2 = -(t / 2) by ring, Real.sin_neg]
          have hsn : 0 ≤ -Real.sin (t / 2) := by
            have := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) hle
            rwa [show (-t) / 2 = -(t / 2) by ring, Real.sin_neg] at this
          rw [abs_of_nonpos (by linarith)]
      have hnn : 0 ≤ |t| / 2 - (|t| / 2) ^ 3 / 6 := by
        have ht2 : |t| ^ 2 ≤ 1 := by nlinarith [abs_nonneg t]
        have : |t| / 2 - (|t| / 2) ^ 3 / 6 = (|t| / 2) * (1 - |t| ^ 2 / 24) := by ring
        rw [this]; exact mul_nonneg (by positivity) (by linarith)
      have hsq : 4 * (|t| / 2 - (|t| / 2) ^ 3 / 6) ^ 2 ≤ 4 * Real.sin (t / 2) ^ 2 := by
        rw [← sq_abs (Real.sin (t / 2)), habs_sin]; nlinarith
      have hlb : t ^ 2 * (1 - ε ^ 2 / 12) ≤ 4 * Real.sin (t / 2) ^ 2 := by
        have hexp : 4 * (|t| / 2 - (|t| / 2) ^ 3 / 6) ^ 2 = |t| ^ 2 - |t| ^ 4 / 12 + |t| ^ 6 / 576 := by ring
        have hsqt : |t| ^ 2 = t ^ 2 := sq_abs t
        have h4t : |t| ^ 4 = t ^ 4 := by
          calc |t| ^ 4 = (|t| ^ 2) ^ 2 := by ring
            _ = (t ^ 2) ^ 2 := by rw [hsqt]
            _ = t ^ 4 := by ring
        have h6t : 0 ≤ |t| ^ 6 := by positivity
        have ht2_eps : t ^ 2 ≤ ε ^ 2 := by
          have : |t| ≤ ε := le_trans ht h4h_lt_eps.le
          nlinarith [sq_abs t, abs_nonneg t]
        have ht4_le : t ^ 4 ≤ t ^ 2 * ε ^ 2 := by nlinarith [sq_nonneg t]
        linarith
      have hinv_le : (1 + ε)⁻¹ ^ 2 ≤ 1 - ε ^ 2 / 12 := by
        have hpos1 : 0 < (1 + ε) ^ 2 := by positivity
        have hpos2 : 0 < 1 - ε ^ 2 / 12 := by nlinarith [sq_nonneg ε]
        rw [inv_pow, inv_le_iff_one_le_mul₀ hpos1]
        have h1 : (1 + ε) ^ 2 * (1 - ε ^ 2 / 12) =
            1 + 2 * ε + (11 / 12) * ε ^ 2 - (1 / 6) * ε ^ 3 - (1 / 12) * ε ^ 4 := by ring
        have h3 : ε ^ 3 ≤ ε ^ 2 := by nlinarith [sq_nonneg ε]
        have h4 : ε ^ 4 ≤ ε ^ 2 := by
          have h2 : ε ^ 2 ≤ 1 := by nlinarith
          have : ε ^ 4 = ε ^ 2 * ε ^ 2 := by ring
          nlinarith [sq_nonneg ε]
        have hmul_ge : 1 ≤ (1 + ε) ^ 2 * (1 - ε ^ 2 / 12) := by linarith [sq_nonneg ε]
        linarith [mul_comm ((1 + ε) ^ 2) (1 - ε ^ 2 / 12)]
      rw [mul_comm] at hlb
      exact le_trans (mul_le_mul_of_nonneg_right hinv_le (sq_nonneg t)) hlb
    have hsq_le : ((1 + ε)⁻¹ * ‖w - w'‖) ^ 2 ≤ ‖cliffordMap (c + w) - cliffordMap (c + w')‖ ^ 2 := by
      rw [mul_pow, hww'_sq, hchord_sq]
      linarith [h1d (w 0 - w' 0) hdiff0, h1d (w 1 - w' 1) hdiff1]
    exact le_of_pow_le_pow_left₀ (by norm_num) (norm_nonneg _) hsq_le
  · have hle_ww' : ‖cliffordMap (c + w) - cliffordMap (c + w')‖ ≤ ‖w - w'‖ := by
      have hsq : ‖cliffordMap (c + w) - cliffordMap (c + w')‖ ^ 2 ≤ ‖w - w'‖ ^ 2 := by
        rw [hchord_sq, hww'_sq]
        have h0 : 4 * Real.sin ((w 0 - w' 0) / 2) ^ 2 ≤ (w 0 - w' 0) ^ 2 := by
          rw [← chord_sq_circle (w 0) (w' 0)]; exact chord_circle_le_abs (w 0) (w' 0)
        have h1 : 4 * Real.sin ((w 1 - w' 1) / 2) ^ 2 ≤ (w 1 - w' 1) ^ 2 := by
          rw [← chord_sq_circle (w 1) (w' 1)]; exact chord_circle_le_abs (w 1) (w' 1)
        linarith
      exact le_of_pow_le_pow_left₀ (by norm_num) (norm_nonneg _) hsq
    exact le_trans hle_ww' (le_mul_of_one_le_left (norm_nonneg _) (by linarith))

lemma abs_s1Diff_le_imp_wrap_dist {w c r : ℝ}
    (hw : w ∈ Set.Ico (0 : ℝ) (2 * Real.pi)) (hc : c ∈ Set.Ico (0 : ℝ) (2 * Real.pi))
    (hr : r < Real.pi)
    (hd : |s1Diff (Real.cos w) (Real.sin w) (Real.cos c) (Real.sin c)| ≤ r) :
    |w - c| ≤ r ∨ |(w - 2 * Real.pi) - c| ≤ r ∨ |(w + 2 * Real.pi) - c| ≤ r := by
  have hne_pi : |c - w| ≠ Real.pi := by
    intro habs
    have hcos_sub : Real.cos (c - w) = -1 := by
      rcases eq_or_eq_neg_of_abs_eq habs with h | h <;> simp [h, Real.cos_pi, Real.cos_neg]
    have hsin_sub : Real.sin (c - w) = 0 := by
      rcases eq_or_eq_neg_of_abs_eq habs with h | h <;> simp [h, Real.sin_pi, Real.sin_neg]
    have hz : (⟨Real.cos w * Real.cos c + Real.sin w * Real.sin c,
        Real.cos w * Real.sin c - Real.sin w * Real.cos c⟩ : ℂ) = -1 := by
      apply Complex.ext
      · calc Real.cos w * Real.cos c + Real.sin w * Real.sin c
            = Real.cos (c - w) := by rw [Real.cos_sub]; ring
          _ = -1 := hcos_sub
      · simp only [Complex.neg_im, Complex.one_im, neg_zero]
        calc Real.cos w * Real.sin c - Real.sin w * Real.cos c
            = Real.sin (c - w) := by rw [Real.sin_sub]; ring
          _ = 0 := hsin_sub
    have harg : s1Diff (Real.cos w) (Real.sin w) (Real.cos c) (Real.sin c) = Real.pi := by
      unfold s1Diff; rw [hz, Complex.arg_neg_one]
    rw [harg, abs_of_pos Real.pi_pos] at hd
    linarith
  by_cases hlt : |c - w| < Real.pi
  · left
    rw [s1Diff_cos_sin _ _ hlt] at hd
    rwa [abs_sub_comm]
  · have hgt : Real.pi < |c - w| := lt_of_le_of_ne (not_lt.mp hlt) hne_pi.symm
    rcases lt_or_ge (c - w) 0 with hneg | hpos
    · right; left
      rw [abs_of_neg hneg] at hgt
      have hlt' : |c - (w - 2 * Real.pi)| < Real.pi := by
        rw [abs_lt]; exact ⟨by linarith [hw.2, hc.1, Real.pi_pos], by linarith⟩
      have hcs : Real.cos (w - 2 * Real.pi) = Real.cos w ∧ Real.sin (w - 2 * Real.pi) = Real.sin w :=
        ⟨Real.cos_sub_two_pi _, Real.sin_sub_two_pi _⟩
      rw [← hcs.1, ← hcs.2, s1Diff_cos_sin _ _ hlt'] at hd
      rwa [abs_sub_comm]
    · right; right
      rw [abs_of_nonneg hpos] at hgt
      have hlt' : |c - (w + 2 * Real.pi)| < Real.pi := by
        rw [abs_lt]; exact ⟨by linarith, by linarith [hw.1, hc.2, Real.pi_pos]⟩
      have hcs : Real.cos (w + 2 * Real.pi) = Real.cos w ∧ Real.sin (w + 2 * Real.pi) = Real.sin w :=
        ⟨Real.cos_add_two_pi _, Real.sin_add_two_pi _⟩
      rw [← hcs.1, ← hcs.2, s1Diff_cos_sin _ _ hlt'] at hd
      rwa [abs_sub_comm]

lemma tendsto_clifford_microScale :
    Tendsto (fun N : ℕ => microScale (4 * Real.pi ^ 2) 2 N) atTop atTop := by
  have hdiv : Tendsto (fun N : ℕ => (N : ℝ) / (4 * Real.pi ^ 2)) atTop atTop :=
    Tendsto.atTop_div_const (by positivity) tendsto_natCast_atTop_atTop
  have hrp : Tendsto (fun t : ℝ => t ^ ((1 : ℝ) / ((2 : ℕ) : ℝ))) atTop atTop :=
    tendsto_rpow_atTop (by norm_num)
  exact hrp.comp hdiv

/-- Any measurable subset of `cliffordSquare` maps under `cliffordMap` to a measurable set in `Euc 4`. -/
lemma measurableSet_cliffordMap_image {S : Set (Euc 2)}
    (hS_meas : MeasurableSet S) (hS_sub : S ⊆ cliffordSquare) :
    MeasurableSet (cliffordMap '' S) := by
  let invM : Euc 4 → Euc 2 := fun x =>
    euc2ToProd.symm (wrap2pi (Complex.arg ⟨x 0, x 1⟩), wrap2pi (Complex.arg ⟨x 2, x 3⟩))
  have hinv_meas : Measurable invM := by
    unfold invM
    have harg : ∀ i j : Fin 4, Measurable (fun x : Euc 4 => wrap2pi (Complex.arg ⟨x i, x j⟩)) := by
      intro i j
      have hpair : Measurable (fun x : Euc 4 => (⟨x i, x j⟩ : ℂ)) :=
        Complex.measurableEquivRealProd.symm.measurable.comp
          ((EuclideanSpace.proj i).continuous.measurable.prodMk
            (EuclideanSpace.proj j).continuous.measurable)
      exact measurable_wrap2pi.comp (Complex.measurable_arg.comp hpair)
    exact euc2ToProd.symm.measurable.comp ((harg 0 1).prodMk (harg 2 3))
  have hinv_left : ∀ w ∈ cliffordSquare, invM (cliffordMap w) = w := by
    intro w hw
    have hmem : invM (cliffordMap w) ∈ cliffordSquare := by
      obtain ⟨e0, e1⟩ := euc2ToProd_symm_apply
        (wrap2pi (Complex.arg ⟨(cliffordMap w) 0, (cliffordMap w) 1⟩),
         wrap2pi (Complex.arg ⟨(cliffordMap w) 2, (cliffordMap w) 3⟩))
      exact ⟨by rw [e0]; exact wrap2pi_mem_Ico _, by rw [e1]; exact wrap2pi_mem_Ico _⟩
    refine cliffordMap_injOn_square hmem hw ?_
    have hx := cliffordMap_mem w
    obtain ⟨e0, e1⟩ := euc2ToProd_symm_apply
      (wrap2pi (Complex.arg ⟨(cliffordMap w) 0, (cliffordMap w) 1⟩),
       wrap2pi (Complex.arg ⟨(cliffordMap w) 2, (cliffordMap w) 3⟩))
    have hz1 : ‖(⟨(cliffordMap w) 0, (cliffordMap w) 1⟩ : ℂ)‖ = 1 := by
      rw [Complex.norm_def, Complex.normSq_apply]; simpa [sq] using congrArg Real.sqrt hx.1
    have hz2 : ‖(⟨(cliffordMap w) 2, (cliffordMap w) 3⟩ : ℂ)‖ = 1 := by
      rw [Complex.norm_def, Complex.normSq_apply]; simpa [sq] using congrArg Real.sqrt hx.2
    have hz1_ne : (⟨(cliffordMap w) 0, (cliffordMap w) 1⟩ : ℂ) ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hz1; norm_num at hz1
    have hz2_ne : (⟨(cliffordMap w) 2, (cliffordMap w) 3⟩ : ℂ) ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hz2; norm_num at hz2
    have hc1 := Complex.cos_arg hz1_ne
    have hs1 := Complex.sin_arg (⟨(cliffordMap w) 0, (cliffordMap w) 1⟩ : ℂ)
    have hc2 := Complex.cos_arg hz2_ne
    have hs2 := Complex.sin_arg (⟨(cliffordMap w) 2, (cliffordMap w) 3⟩ : ℂ)
    rw [hz1, div_one] at hc1 hs1; rw [hz2, div_one] at hc2 hs2
    obtain ⟨c0, c1, c2, c3⟩ := cliffordMap_apply (invM (cliffordMap w))
    ext i; fin_cases i
    · change (cliffordMap (invM (cliffordMap w))) 0 = (cliffordMap w) 0
      rw [c0]; dsimp only [invM]; rw [e0, cos_wrap2pi, hc1]
    · change (cliffordMap (invM (cliffordMap w))) 1 = (cliffordMap w) 1
      rw [c1]; dsimp only [invM]; rw [e0, sin_wrap2pi, hs1]
    · change (cliffordMap (invM (cliffordMap w))) 2 = (cliffordMap w) 2
      rw [c2]; dsimp only [invM]; rw [e1, cos_wrap2pi, hc2]
    · change (cliffordMap (invM (cliffordMap w))) 3 = (cliffordMap w) 3
      rw [c3]; dsimp only [invM]; rw [e1, sin_wrap2pi, hs2]
  have hset_eq : cliffordMap '' S = cliffordCarrier ∩ invM ⁻¹' S := by
    ext x
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨cliffordMap_mem w, by simp [hinv_left w (hS_sub hw), hw]⟩
    · rintro ⟨hx, hinvx⟩
      obtain ⟨w, hw, rfl⟩ := exists_cliffordMap_eq hx
      rw [Set.mem_preimage, hinv_left w hw] at hinvx
      exact ⟨w, hinvx, rfl⟩
  rw [hset_eq]
  exact isCompact_cliffordCarrier.isClosed.measurableSet.inter (hinv_meas hS_meas)

/-- For `K ≥ 8` with `4 π / K < ε`, the `K × K` grid atlas on `T^2 = S^1 × S^1 ⊂ ℝ^4`. -/
noncomputable def cliffordAtlas (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    BiLipschitzAtlas 2 4 cliffordCarrier cliffordVolMeasure ε := by
  let K : ℕ := max 8 (Nat.ceil (4 * Real.pi / ε) + 1)
  have hK8 : 8 ≤ K := le_max_left _ _
  have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
  have hK_gt : 4 * Real.pi / ε < (K : ℝ) := by
    have h1 : (Nat.ceil (4 * Real.pi / ε) : ℝ) < (Nat.ceil (4 * Real.pi / ε) + 1 : ℕ) := by
      exact_mod_cast Nat.lt_succ_self _
    have h2 : 4 * Real.pi / ε ≤ (Nat.ceil (4 * Real.pi / ε) : ℝ) := Nat.le_ceil _
    have h3 : ((Nat.ceil (4 * Real.pi / ε) + 1 : ℕ) : ℝ) ≤ (K : ℝ) := by
      exact_mod_cast le_max_right 8 (Nat.ceil (4 * Real.pi / ε) + 1)
    linarith
  let h : ℝ := Real.pi / (K : ℝ)
  have hh_pos : 0 < h := div_pos Real.pi_pos hK_pos
  have h4h_lt_eps : 4 * h < ε := by
    have hmul : 4 * Real.pi < (K : ℝ) * ε := (div_lt_iff₀ hε0).mp hK_gt
    dsimp [h]
    rw [show 4 * (Real.pi / (K : ℝ)) = (4 * Real.pi) / (K : ℝ) by ring]
    exact (div_lt_iff₀ hK_pos).mpr (by linarith)
  have h2Kh : 2 * (K : ℝ) * h = 2 * Real.pi := by
    dsimp [h]; field_simp [hK_pos.ne']
  have h4h_lt_pi : 4 * h < Real.pi := by
    have : (8 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK8
    dsimp [h]
    rw [show 4 * (Real.pi / (K : ℝ)) = (4 * Real.pi) / (K : ℝ) by ring, div_lt_iff₀ hK_pos]
    nlinarith [Real.pi_pos]
  let aIdx : Fin (K * K) → ℕ := fun k => k.1 / K
  let bIdx : Fin (K * K) → ℕ := fun k => k.1 % K
  have ha_lt : ∀ k : Fin (K * K), aIdx k < K := fun k => Nat.div_lt_of_lt_mul k.2
  have hb_lt : ∀ k : Fin (K * K), bIdx k < K := fun k => Nat.mod_lt _ (by omega)
  let center : Fin (K * K) → Euc 2 := fun k =>
    euc2ToProd.symm ((2 * (aIdx k : ℝ) + 1) * h, (2 * (bIdx k : ℝ) + 1) * h)
  let cellSq : Fin (K * K) → Set (Euc 2) := fun k =>
    { w : Euc 2 | w 0 ∈ Set.Ico (2 * (aIdx k : ℝ) * h) ((2 * (aIdx k : ℝ) + 2) * h) ∧
                  w 1 ∈ Set.Ico (2 * (bIdx k : ℝ) * h) ((2 * (bIdx k : ℝ) + 2) * h) }
  let chartFn : Fin (K * K) → Euc 2 → Euc 4 := fun k w => cliffordMap (center k + w)
  let pieceFn : Fin (K * K) → Set (Euc 4) := fun k => cliffordMap '' cellSq k
  let seamSet : Set (Euc 4) :=
    (⋃ m : Fin K, cliffordMap '' { w : Euc 2 | w 0 = 2 * (m.1 : ℝ) * h ∧ w 1 ∈ Set.Icc (0 : ℝ) (2 * Real.pi) }) ∪
    (⋃ m : Fin K, cliffordMap '' { w : Euc 2 | w 0 ∈ Set.Icc (0 : ℝ) (2 * Real.pi) ∧ w 1 = 2 * (m.1 : ℝ) * h })
  -- Helper: any `cliffordMap u` with `u 0 = 2 * m * h` (`m ≤ K`) or `u 1 = 2 * m * h` (`m ≤ K`) lies in `seamSet`
  have hgrid_mem_seam : ∀ (u : Euc 2),
      ((∃ m : ℕ, m ≤ K ∧ u 0 = 2 * (m : ℝ) * h) ∨ (∃ m : ℕ, m ≤ K ∧ u 1 = 2 * (m : ℝ) * h)) →
      cliffordMap u ∈ seamSet := by
    intro u hgrid
    rcases hgrid with ⟨m, hm, hu0⟩ | ⟨m, hm, hu1⟩
    · refine Or.inl ?_
      let m' : Fin K := ⟨m % K, Nat.mod_lt _ (by omega)⟩
      refine Set.mem_iUnion.mpr ⟨m', ?_⟩
      refine ⟨euc2ToProd.symm (2 * (m'.1 : ℝ) * h, wrap2pi (u 1)), ?_, ?_⟩
      · obtain ⟨e0, e1⟩ := euc2ToProd_symm_apply (2 * (m'.1 : ℝ) * h, wrap2pi (u 1))
        have hw := wrap2pi_mem_Ico (u 1)
        exact ⟨e0, by rw [e1]; exact ⟨hw.1, hw.2.le⟩⟩
      · obtain ⟨e0, e1⟩ := euc2ToProd_symm_apply (2 * (m'.1 : ℝ) * h, wrap2pi (u 1))
        obtain ⟨c0, c1, c2, c3⟩ := cliffordMap_apply (euc2ToProd.symm (2 * (m'.1 : ℝ) * h, wrap2pi (u 1)))
        obtain ⟨d0, d1, d2, d3⟩ := cliffordMap_apply u
        have hangle0 : Real.cos (2 * (m'.1 : ℝ) * h) = Real.cos (u 0) ∧
            Real.sin (2 * (m'.1 : ℝ) * h) = Real.sin (u 0) := by
          rw [hu0]
          rcases lt_or_eq_of_le hm with hlt | rfl
          · simp [m', Nat.mod_eq_of_lt hlt]
          · simp only [m', Nat.mod_self, Nat.cast_zero, mul_zero, zero_mul, h2Kh,
              Real.cos_zero, Real.cos_two_pi, Real.sin_zero, Real.sin_two_pi, and_self]
        ext i; fin_cases i
        · change (cliffordMap _) 0 = (cliffordMap u) 0; rw [c0, d0, e0, hangle0.1]
        · change (cliffordMap _) 1 = (cliffordMap u) 1; rw [c1, d1, e0, hangle0.2]
        · change (cliffordMap _) 2 = (cliffordMap u) 2; rw [c2, d2, e1, cos_wrap2pi]
        · change (cliffordMap _) 3 = (cliffordMap u) 3; rw [c3, d3, e1, sin_wrap2pi]
    · refine Or.inr ?_
      let m' : Fin K := ⟨m % K, Nat.mod_lt _ (by omega)⟩
      refine Set.mem_iUnion.mpr ⟨m', ?_⟩
      refine ⟨euc2ToProd.symm (wrap2pi (u 0), 2 * (m'.1 : ℝ) * h), ?_, ?_⟩
      · obtain ⟨e0, e1⟩ := euc2ToProd_symm_apply (wrap2pi (u 0), 2 * (m'.1 : ℝ) * h)
        have hw := wrap2pi_mem_Ico (u 0)
        exact ⟨by rw [e0]; exact ⟨hw.1, hw.2.le⟩, e1⟩
      · obtain ⟨e0, e1⟩ := euc2ToProd_symm_apply (wrap2pi (u 0), 2 * (m'.1 : ℝ) * h)
        obtain ⟨c0, c1, c2, c3⟩ := cliffordMap_apply (euc2ToProd.symm (wrap2pi (u 0), 2 * (m'.1 : ℝ) * h))
        obtain ⟨d0, d1, d2, d3⟩ := cliffordMap_apply u
        have hangle1 : Real.cos (2 * (m'.1 : ℝ) * h) = Real.cos (u 1) ∧
            Real.sin (2 * (m'.1 : ℝ) * h) = Real.sin (u 1) := by
          rw [hu1]
          rcases lt_or_eq_of_le hm with hlt | rfl
          · simp [m', Nat.mod_eq_of_lt hlt]
          · simp only [m', Nat.mod_self, Nat.cast_zero, mul_zero, zero_mul, h2Kh,
              Real.cos_zero, Real.cos_two_pi, Real.sin_zero, Real.sin_two_pi, and_self]
        ext i; fin_cases i
        · change (cliffordMap _) 0 = (cliffordMap u) 0; rw [c0, d0, e0, cos_wrap2pi]
        · change (cliffordMap _) 1 = (cliffordMap u) 1; rw [c1, d1, e0, sin_wrap2pi]
        · change (cliffordMap _) 2 = (cliffordMap u) 2; rw [c2, d2, e1, hangle1.1]
        · change (cliffordMap _) 3 = (cliffordMap u) 3; rw [c3, d3, e1, hangle1.2]
  -- Helper: `cellSq k ⊆ cliffordSquare`
  have hcell_sub_sq : ∀ k : Fin (K * K), cellSq k ⊆ cliffordSquare := by
    intro k w hw
    have ha_le : (aIdx k : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast ha_lt k
    have hb_le : (bIdx k : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast hb_lt k
    exact ⟨⟨le_trans (by positivity) hw.1.1, lt_of_lt_of_le hw.1.2 (by nlinarith [h2Kh])⟩,
      ⟨le_trans (by positivity) hw.2.1, lt_of_lt_of_le hw.2.2 (by nlinarith [h2Kh])⟩⟩
  -- Helper: `(aIdx, bIdx)` uniquely determines `k`
  have hidx_inj : ∀ j k : Fin (K * K), aIdx j = aIdx k → bIdx j = bIdx k → j = k := by
    intro j k ha hb
    apply Fin.ext
    dsimp [aIdx, bIdx] at ha hb
    calc j.1 = K * (j.1 / K) + j.1 % K := (Nat.div_add_mod j.1 K).symm
      _ = K * (k.1 / K) + k.1 % K := by rw [ha, hb]
      _ = k.1 := Nat.div_add_mod k.1 K
  have hpiece_meas : ∀ k : Fin (K * K), MeasurableSet (pieceFn k) := fun k =>
    measurableSet_cliffordMap_image
      ((measurableSet_Ico.preimage (EuclideanSpace.proj (0 : Fin 2)).continuous.measurable).inter
       (measurableSet_Ico.preimage (EuclideanSpace.proj (1 : Fin 2)).continuous.measurable))
      (hcell_sub_sq k)
  -- Helper: `piece_disjoint`
  have hpiece_disj : Pairwise fun j k => Disjoint (pieceFn j) (pieceFn k) := by
    intro j k hjk
    rw [Set.disjoint_left]
    rintro _ ⟨w₁, hw₁, rfl⟩ ⟨w₂, hw₂, heq⟩
    have hweq := cliffordMap_injOn_square (hcell_sub_sq j hw₁) (hcell_sub_sq k hw₂) heq.symm
    subst hweq
    have ha_eq : aIdx j = aIdx k := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : (aIdx j : ℝ) + 1 ≤ (aIdx k : ℝ) := by exact_mod_cast hlt
        nlinarith [hw₁.1.2, hw₂.1.1, hh_pos]
      · have hle : (aIdx k : ℝ) + 1 ≤ (aIdx j : ℝ) := by exact_mod_cast hgt
        nlinarith [hw₂.1.2, hw₁.1.1, hh_pos]
    have hb_eq : bIdx j = bIdx k := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : (bIdx j : ℝ) + 1 ≤ (bIdx k : ℝ) := by exact_mod_cast hlt
        nlinarith [hw₁.2.2, hw₂.2.1, hh_pos]
      · have hle : (bIdx k : ℝ) + 1 ≤ (bIdx j : ℝ) := by exact_mod_cast hgt
        nlinarith [hw₂.2.2, hw₁.2.1, hh_pos]
    exact hjk (hidx_inj j k ha_eq hb_eq)
  -- Helper: `seamSet` is compact
  have hseam_compact : IsCompact seamSet := by
    refine IsCompact.union ?_ ?_
    · refine isCompact_iUnion fun m => ?_
      have hcomp_seg : IsCompact { w : Euc 2 | w 0 = 2 * (m.1 : ℝ) * h ∧ w 1 ∈ Set.Icc (0 : ℝ) (2 * Real.pi) } := by
        have hpre : { w : Euc 2 | w 0 = 2 * (m.1 : ℝ) * h ∧ w 1 ∈ Set.Icc (0 : ℝ) (2 * Real.pi) } =
            euc2ToProd.symm '' ({2 * (m.1 : ℝ) * h} ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)) := by
          ext w
          constructor
          · intro ⟨hw0, hw1⟩
            refine ⟨(w 0, w 1), ⟨hw0, hw1⟩, ?_⟩
            rw [← euc2ToProd_apply, euc2ToProd.symm_apply_apply]
          · rintro ⟨⟨u, v⟩, ⟨rfl, hv⟩, rfl⟩
            obtain ⟨e0, e1⟩ := euc2ToProd_symm_apply (2 * (m.1 : ℝ) * h, v)
            exact ⟨e0, by rwa [e1]⟩
        rw [hpre]
        exact (isCompact_singleton.prod isCompact_Icc).image continuous_euc2ToProd_symm
      exact hcomp_seg.image continuous_cliffordMap
    · refine isCompact_iUnion fun m => ?_
      have hcomp_seg : IsCompact { w : Euc 2 | w 0 ∈ Set.Icc (0 : ℝ) (2 * Real.pi) ∧ w 1 = 2 * (m.1 : ℝ) * h } := by
        have hpre : { w : Euc 2 | w 0 ∈ Set.Icc (0 : ℝ) (2 * Real.pi) ∧ w 1 = 2 * (m.1 : ℝ) * h } =
            euc2ToProd.symm '' (Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ {2 * (m.1 : ℝ) * h}) := by
          ext w
          constructor
          · intro ⟨hw0, hw1⟩
            refine ⟨(w 0, w 1), ⟨hw0, hw1⟩, ?_⟩
            rw [← euc2ToProd_apply, euc2ToProd.symm_apply_apply]
          · rintro ⟨⟨u, v⟩, ⟨hu, rfl⟩, rfl⟩
            obtain ⟨e0, e1⟩ := euc2ToProd_symm_apply (u, 2 * (m.1 : ℝ) * h)
            exact ⟨by rwa [e0], e1⟩
        rw [hpre]
        exact (isCompact_Icc.prod isCompact_singleton).image continuous_euc2ToProd_symm
      exact hcomp_seg.image continuous_cliffordMap
  -- Construct the `BiLipschitzAtlas` structure
  refine
    { numCharts := K * K
      numCharts_pos := by positivity
      halfSide := fun _ => h
      halfSide_pos := fun _ => hh_pos
      chart := chartFn
      piece := pieceFn
      seam := seamSet
      seam_compact := hseam_compact
      seamConst := 12 * (K : ℝ) * Real.pi ^ 2 + 4 * Real.pi ^ 2
      seamConst_pos := by positivity
      piece_measurable := hpiece_meas
      piece_disjoint := hpiece_disj
      piece_cover := ?_
      piece_subset_chart := ?_
      chart_maps_to := fun _ _ _ => cliffordMap_mem _
      chart_injOn := ?_
      chart_continuousOn := fun k =>
        (continuous_cliffordMap.comp (continuous_const.add continuous_id)).continuousOn
      chart_vol_preserving := ?_
      chart_biLipschitz := ?_
      rel_frontier_subset_seam := ?_
      face_subset_seam := ?_
      seam_tubular_bound := ?_
      crossRadius := h / 2
      crossRadius_pos := by positivity
      cross_piece_hits_seam := ?_ }
  · -- `piece_cover`
    ext x
    constructor
    · rintro ⟨_, ⟨k, rfl⟩, w, _, rfl⟩
      exact cliffordMap_mem w
    · intro hx
      obtain ⟨w, hw, rfl⟩ := exists_cliffordMap_eq hx
      have h2h_pos : 0 < 2 * h := by positivity
      let a : ℕ := Nat.floor (w 0 / (2 * h))
      let b : ℕ := Nat.floor (w 1 / (2 * h))
      have haK : a < K := by
        rw [Nat.floor_lt (div_nonneg hw.1.1 h2h_pos.le), div_lt_iff₀ h2h_pos]
        linarith [hw.1.2, h2Kh]
      have hbK : b < K := by
        rw [Nat.floor_lt (div_nonneg hw.2.1 h2h_pos.le), div_lt_iff₀ h2h_pos]
        linarith [hw.2.2, h2Kh]
      let k : Fin (K * K) := ⟨K * a + b, by nlinarith⟩
      have hak : aIdx k = a := by
        dsimp [aIdx, k]
        rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hbK, add_zero]
      have hbk : bIdx k = b := by
        dsimp [bIdx, k]
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hbK]
      refine Set.mem_iUnion.mpr ⟨k, w, ?_, rfl⟩
      have h1_lo : 2 * (a : ℝ) * h ≤ w 0 := by
        have := Nat.floor_le (div_nonneg hw.1.1 h2h_pos.le)
        rw [le_div_iff₀ h2h_pos] at this; linarith
      have h1_hi : w 0 < (2 * (a : ℝ) + 2) * h := by
        have := Nat.lt_floor_add_one (w 0 / (2 * h))
        rw [div_lt_iff₀ h2h_pos] at this; linarith
      have h2_lo : 2 * (b : ℝ) * h ≤ w 1 := by
        have := Nat.floor_le (div_nonneg hw.2.1 h2h_pos.le)
        rw [le_div_iff₀ h2h_pos] at this; linarith
      have h2_hi : w 1 < (2 * (b : ℝ) + 2) * h := by
        have := Nat.lt_floor_add_one (w 1 / (2 * h))
        rw [div_lt_iff₀ h2h_pos] at this; linarith
      exact ⟨by rw [hak]; exact ⟨h1_lo, h1_hi⟩, by rw [hbk]; exact ⟨h2_lo, h2_hi⟩⟩
  · -- `piece_subset_chart`
    intro k x hx
    rcases hx with ⟨u, hu, rfl⟩
    refine ⟨u - center k, ?_, ?_⟩
    · intro r
      obtain ⟨c0, c1⟩ := euc2ToProd_symm_apply ((2 * (aIdx k : ℝ) + 1) * h, (2 * (bIdx k : ℝ) + 1) * h)
      fin_cases r
      · change |u 0 - (center k) 0| ≤ h
        dsimp only [center]; rw [c0, abs_le]; exact ⟨by linarith [hu.1.1], by linarith [hu.1.2]⟩
      · change |u 1 - (center k) 1| ≤ h
        dsimp only [center]; rw [c1, abs_le]; exact ⟨by linarith [hu.2.1], by linarith [hu.2.2]⟩
    · simp [chartFn]
  · -- `chart_injOn`
    intro k w₁ hw₁ w₂ hw₂ heq
    have hd0 : |(center k + w₂) 0 - (center k + w₁) 0| < Real.pi := by
      have h1 := hw₁ 0; have h2 := hw₂ 0
      simp only [PiLp.add_apply, add_sub_add_left_eq_sub]
      calc |w₂ 0 - w₁ 0| ≤ |w₂ 0| + |w₁ 0| := abs_sub _ _
        _ ≤ 2 * h + 2 * h := add_le_add h2 h1
        _ = 4 * h := by ring
        _ < Real.pi := h4h_lt_pi
    have hd1 : |(center k + w₂) 1 - (center k + w₁) 1| < Real.pi := by
      have h1 := hw₁ 1; have h2 := hw₂ 1
      simp only [PiLp.add_apply, add_sub_add_left_eq_sub]
      calc |w₂ 1 - w₁ 1| ≤ |w₂ 1| + |w₁ 1| := abs_sub _ _
        _ ≤ 2 * h + 2 * h := add_le_add h2 h1
        _ = 4 * h := by ring
        _ < Real.pi := h4h_lt_pi
    have hinv := cliffordInvExp_cliffordMap_eq_sub hd0 hd1
    rw [show cliffordMap (center k + w₁) = cliffordMap (center k + w₂) from heq] at hinv
    have hself : cliffordInvExp (cliffordMap (center k + w₂)) (cliffordMap (center k + w₂)) = 0 := by
      have hm := cliffordMap_mem (center k + w₂)
      unfold cliffordInvExp
      rw [s1Diff_self hm.1, s1Diff_self hm.2]
      ext i; obtain ⟨e0, e1⟩ := euc2ToProd_symm_apply ((0 : ℝ), (0 : ℝ))
      fin_cases i
      · change (euc2ToProd.symm (0, 0)) 0 = 0; exact e0
      · change (euc2ToProd.symm (0, 0)) 1 = 0; exact e1
    rw [hself] at hinv
    have hsub : w₂ - w₁ = 0 := by
      have : (center k + w₂) - (center k + w₁) = w₂ - w₁ := by abel
      rw [← this, ← hinv]
    exact (sub_eq_zero.mp hsub).symm
  · -- `chart_vol_preserving`
    intro k E hE_meas hE_sub
    let a0 : Euc 2 := center k - euc2ToProd.symm (2 * h, 2 * h)
    let E' : Set (Euc 2) := (fun w => center k + w) '' E
    have hE'_pre : E' = (fun u => u + (-center k)) ⁻¹' E := by
      ext u; constructor
      · rintro ⟨w, hw, rfl⟩; simpa using hw
      · intro hu; exact ⟨u + (-center k), hu, by abel_nf⟩
    have hE'_meas : MeasurableSet E' := by
      rw [hE'_pre]; exact hE_meas.preimage (measurable_id.add measurable_const)
    have hE'_sub : E' ⊆ { u : Euc 2 | ∀ r : Fin 2, a0 r ≤ u r ∧ u r < a0 r + 2 * Real.pi } := by
      rintro _ ⟨w, hw, rfl⟩ r
      have hwr0 := abs_le.mp (hE_sub hw 0)
      have hwr1 := abs_le.mp (hE_sub hw 1)
      obtain ⟨e0, e1⟩ := euc2ToProd_symm_apply (2 * h, 2 * h)
      fin_cases r
      · change (center k) 0 - (euc2ToProd.symm (2 * h, 2 * h)) 0 ≤ (center k) 0 + w 0 ∧
          (center k) 0 + w 0 < (center k) 0 - (euc2ToProd.symm (2 * h, 2 * h)) 0 + 2 * Real.pi
        rw [e0]; exact ⟨by linarith [hwr0.1], by linarith [hwr0.2, h4h_lt_pi, Real.pi_pos]⟩
      · change (center k) 1 - (euc2ToProd.symm (2 * h, 2 * h)) 1 ≤ (center k) 1 + w 1 ∧
          (center k) 1 + w 1 < (center k) 1 - (euc2ToProd.symm (2 * h, 2 * h)) 1 + 2 * Real.pi
        rw [e1]; exact ⟨by linarith [hwr1.1], by linarith [hwr1.2, h4h_lt_pi, Real.pi_pos]⟩
    have himg : chartFn k '' E = cliffordMap '' E' := by
      ext y; constructor
      · rintro ⟨w, hw, rfl⟩; exact ⟨center k + w, ⟨w, hw, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩; exact ⟨w, hw, rfl⟩
    rw [himg, cliffordVolMeasure_image_eq_volume hE'_meas hE'_sub, hE'_pre,
      MeasureTheory.measure_preimage_add_right]
  · -- `chart_biLipschitz`
    intro k w w' hw hw'
    exact cliffordMap_biLipschitz_small hε0 hε1 h4h_lt_eps (center k) w w' hw hw'
  · -- `rel_frontier_subset_seam`
    intro k x ⟨⟨hx_car, hx_cl1⟩, hx_cl2⟩
    let closedCell : Set (Euc 2) :=
      { u : Euc 2 | u 0 ∈ Set.Icc (2 * (aIdx k : ℝ) * h) ((2 * (aIdx k : ℝ) + 2) * h) ∧
                    u 1 ∈ Set.Icc (2 * (bIdx k : ℝ) * h) ((2 * (bIdx k : ℝ) + 2) * h) }
    have hcomp_cell : IsCompact closedCell := by
      have hpre : closedCell = euc2ToProd.symm ''
          (Set.Icc (2 * (aIdx k : ℝ) * h) ((2 * (aIdx k : ℝ) + 2) * h) ×ˢ
           Set.Icc (2 * (bIdx k : ℝ) * h) ((2 * (bIdx k : ℝ) + 2) * h)) := by
        ext u; constructor
        · intro ⟨h0, h1⟩; refine ⟨(u 0, u 1), ⟨h0, h1⟩, ?_⟩; rw [← euc2ToProd_apply, euc2ToProd.symm_apply_apply]
        · rintro ⟨⟨p, q⟩, ⟨hp, hq⟩, rfl⟩; obtain ⟨e0, e1⟩ := euc2ToProd_symm_apply (p, q)
          exact ⟨by rwa [e0], by rwa [e1]⟩
      rw [hpre]; exact (isCompact_Icc.prod isCompact_Icc).image continuous_euc2ToProd_symm
    have hcl_sub : closure (pieceFn k) ⊆ cliffordMap '' closedCell := by
      refine closure_minimal ?_ (hcomp_cell.image continuous_cliffordMap).isClosed
      rintro _ ⟨u, hu, rfl⟩
      exact ⟨u, ⟨⟨hu.1.1, hu.1.2.le⟩, ⟨hu.2.1, hu.2.2.le⟩⟩, rfl⟩
    obtain ⟨u, hu, rfl⟩ := hcl_sub hx_cl1
    -- If `u` were strictly interior to `closedCell`, then `cliffordMap u` couldn't lie in `closure (carrier \ pieceFn k)`
    by_contra hnot_seam
    have hu0_gt : 2 * (aIdx k : ℝ) * h < u 0 := lt_of_le_of_ne hu.1.1 fun heq =>
      hnot_seam (hgrid_mem_seam u (Or.inl ⟨aIdx k, (ha_lt k).le, heq.symm⟩))
    have hu0_lt : u 0 < (2 * (aIdx k : ℝ) + 2) * h := lt_of_le_of_ne hu.1.2 fun heq =>
      hnot_seam (hgrid_mem_seam u (Or.inl ⟨aIdx k + 1, ha_lt k, by push_cast; linarith⟩))
    have hu1_gt : 2 * (bIdx k : ℝ) * h < u 1 := lt_of_le_of_ne hu.2.1 fun heq =>
      hnot_seam (hgrid_mem_seam u (Or.inr ⟨bIdx k, (hb_lt k).le, heq.symm⟩))
    have hu1_lt : u 1 < (2 * (bIdx k : ℝ) + 2) * h := lt_of_le_of_ne hu.2.2 fun heq =>
      hnot_seam (hgrid_mem_seam u (Or.inr ⟨bIdx k + 1, hb_lt k, by push_cast; linarith⟩))
    let mdist : ℝ := min (min (u 0 - 2 * (aIdx k : ℝ) * h) ((2 * (aIdx k : ℝ) + 2) * h - u 0))
      (min (u 1 - 2 * (bIdx k : ℝ) * h) ((2 * (bIdx k : ℝ) + 2) * h - u 1))
    have hmdist_pos : 0 < mdist := lt_min (lt_min (by linarith) (by linarith)) (lt_min (by linarith) (by linarith))
    let δ : ℝ := (2 / Real.pi) * mdist
    have hδ_pos : 0 < δ := by positivity
    rw [Metric.mem_closure_iff] at hx_cl2
    obtain ⟨y, ⟨hy_car, hy_not⟩, hy_dist⟩ := hx_cl2 δ hδ_pos
    have hinv_lt : ‖cliffordInvExp (cliffordMap u) y‖ < mdist := by
      have h1 := cliffordInvExp_norm_le_pi_div_two_mul_chord (cliffordMap_mem u) hy_car
      rw [dist_eq_norm] at hy_dist
      have hmul : (Real.pi / 2) * ‖cliffordMap u - y‖ < (Real.pi / 2) * δ :=
        mul_lt_mul_of_pos_left hy_dist (by positivity)
      have hcancel : (Real.pi / 2) * δ = mdist := by dsimp [δ]; field_simp [Real.pi_pos.ne']
      linarith
    let v : Euc 2 := u + cliffordInvExp (cliffordMap u) y
    have hv_eq : cliffordMap v = y := cliffordMap_add_invExp hy_car
    have hv_in : v ∈ cellSq k := by
      have hd0 : |cliffordInvExp (cliffordMap u) y 0| < mdist :=
        lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (cliffordInvExp (cliffordMap u) y) 0) hinv_lt
      have hd1 : |cliffordInvExp (cliffordMap u) y 1| < mdist :=
        lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (cliffordInvExp (cliffordMap u) y) 1) hinv_lt
      have hm1 : mdist ≤ u 0 - 2 * (aIdx k : ℝ) * h := le_trans (min_le_left _ _) (min_le_left _ _)
      have hm2 : mdist ≤ (2 * (aIdx k : ℝ) + 2) * h - u 0 := le_trans (min_le_left _ _) (min_le_right _ _)
      have hm3 : mdist ≤ u 1 - 2 * (bIdx k : ℝ) * h := le_trans (min_le_right _ _) (min_le_left _ _)
      have hm4 : mdist ≤ (2 * (bIdx k : ℝ) + 2) * h - u 1 := le_trans (min_le_right _ _) (min_le_right _ _)
      exact ⟨⟨by simp only [v, PiLp.add_apply]; linarith [(abs_lt.mp hd0).1],
          by simp only [v, PiLp.add_apply]; linarith [(abs_lt.mp hd0).2]⟩,
        ⟨by simp only [v, PiLp.add_apply]; linarith [(abs_lt.mp hd1).1],
          by simp only [v, PiLp.add_apply]; linarith [(abs_lt.mp hd1).2]⟩⟩
    exact hy_not ⟨v, hv_in, hv_eq⟩
  · -- `face_subset_seam`
    intro k x hx
    rcases hx with ⟨w, hw_fr, rfl⟩
    have hw_cl : ∀ r : Fin 2, |w r| ≤ h := by
      have hclosed : IsClosed { u : Euc 2 | ∀ r : Fin 2, |u r| ≤ h } := by
        have : { u : Euc 2 | ∀ r : Fin 2, |u r| ≤ h } =
            { u : Euc 2 | |u 0| ≤ h } ∩ { u : Euc 2 | |u 1| ≤ h } := by
          ext u; simp [Fin.forall_fin_two]
        rw [this]
        exact (isClosed_le (continuous_abs.comp (EuclideanSpace.proj (0 : Fin 2)).continuous) continuous_const).inter
          (isClosed_le (continuous_abs.comp (EuclideanSpace.proj (1 : Fin 2)).continuous) continuous_const)
      have hmem := hw_fr.1
      rw [hclosed.closure_eq] at hmem
      exact hmem
    have hnot_int : ¬ (|w 0| < h ∧ |w 1| < h) := by
      intro ⟨h0, h1⟩
      have hopen : IsOpen { u : Euc 2 | |u 0| < h ∧ |u 1| < h } :=
        (isOpen_lt (continuous_abs.comp (EuclideanSpace.proj (0 : Fin 2)).continuous) continuous_const).inter
          (isOpen_lt (continuous_abs.comp (EuclideanSpace.proj (1 : Fin 2)).continuous) continuous_const)
      have hsub : { u : Euc 2 | |u 0| < h ∧ |u 1| < h } ⊆ { u : Euc 2 | ∀ r : Fin 2, |u r| ≤ h } := by
        intro u ⟨hu0, hu1⟩ r; fin_cases r
        · exact hu0.le
        · exact hu1.le
      exact hw_fr.2 (interior_maximal hsub hopen ⟨h0, h1⟩)
    obtain ⟨c0, c1⟩ := euc2ToProd_symm_apply ((2 * (aIdx k : ℝ) + 1) * h, (2 * (bIdx k : ℝ) + 1) * h)
    refine hgrid_mem_seam (center k + w) ?_
    by_cases h0 : |w 0| = h
    · left
      rcases eq_or_eq_neg_of_abs_eq h0 with hw0 | hw0
      · refine ⟨aIdx k + 1, ha_lt k, ?_⟩
        simp only [PiLp.add_apply, center, c0, hw0]; push_cast; ring
      · refine ⟨aIdx k, (ha_lt k).le, ?_⟩
        simp only [PiLp.add_apply, center, c0, hw0]; ring
    · right
      have h1 : |w 1| = h := by
        by_contra h1ne
        exact hnot_int ⟨lt_of_le_of_ne (hw_cl 0) h0, lt_of_le_of_ne (hw_cl 1) h1ne⟩
      rcases eq_or_eq_neg_of_abs_eq h1 with hw1 | hw1
      · refine ⟨bIdx k + 1, hb_lt k, ?_⟩
        simp only [PiLp.add_apply, center, c1, hw1]; push_cast; ring
      · refine ⟨bIdx k, (hb_lt k).le, ?_⟩
        simp only [PiLp.add_apply, center, c1, hw1]; ring
  · -- `seam_tubular_bound`
    intro δ hδ
    by_cases hδ1 : 1 ≤ δ
    · have hle : (cliffordVolMeasure { x ∈ cliffordCarrier | Metric.infDist x seamSet ≤ δ }).toReal ≤
          (cliffordVolMeasure cliffordCarrier).toReal :=
        ENNReal.toReal_mono (by rw [cliffordVolMeasure_carrier]; exact ENNReal.ofReal_ne_top)
          (measure_mono fun x hx => hx.1)
      rw [cliffordVolMeasure_carrier, ENNReal.toReal_ofReal (by positivity)] at hle
      have hpos1 : (0 : ℝ) ≤ 12 * (K : ℝ) * Real.pi ^ 2 := by positivity
      nlinarith [sq_nonneg Real.pi]
    · push Not at hδ1
      -- Every `x = cliffordMap w` (`w ∈ cliffordSquare`) with `infDist x seamSet ≤ δ` lies within
      -- `(π / 2) * δ` of one of the `K` horizontal or `K` vertical grid lines (mod `2π`).
      let r := (Real.pi / 2) * δ
      let Hstrip : Fin K → Set (Euc 2) := fun m =>
        { w ∈ cliffordSquare |
          |w 0 - 2 * (m.1 : ℝ) * h| ≤ r ∨ |(w 0 - 2 * Real.pi) - 2 * (m.1 : ℝ) * h| ≤ r ∨
          |(w 0 + 2 * Real.pi) - 2 * (m.1 : ℝ) * h| ≤ r }
      let Vstrip : Fin K → Set (Euc 2) := fun m =>
        { w ∈ cliffordSquare |
          |w 1 - 2 * (m.1 : ℝ) * h| ≤ r ∨ |(w 1 - 2 * Real.pi) - 2 * (m.1 : ℝ) * h| ≤ r ∨
          |(w 1 + 2 * Real.pi) - 2 * (m.1 : ℝ) * h| ≤ r }
      let U : Set (Euc 2) := (⋃ m : Fin K, Hstrip m) ∪ (⋃ m : Fin K, Vstrip m)
      have hsub_img : { x ∈ cliffordCarrier | Metric.infDist x seamSet ≤ δ } ⊆ cliffordMap '' U := by
        intro x ⟨hx_car, hx_dist⟩
        obtain ⟨w, hw, rfl⟩ := exists_cliffordMap_eq hx_car
        have hseam_ne : seamSet.Nonempty := by
          refine ⟨cliffordMap 0, hgrid_mem_seam 0 (Or.inl ⟨0, Nat.zero_le _, by simp⟩)⟩
        obtain ⟨s, hs_mem, hs_eq⟩ := hseam_compact.exists_infDist_eq_dist hseam_ne (cliffordMap w)
        have hdist_le : ‖cliffordMap w - s‖ ≤ δ := by rwa [← dist_eq_norm, ← hs_eq]
        have hs_car : s ∈ cliffordCarrier := by
          rcases hs_mem with hs1 | hs2
          · rcases Set.mem_iUnion.mp hs1 with ⟨_, _, _, rfl⟩; exact cliffordMap_mem _
          · rcases Set.mem_iUnion.mp hs2 with ⟨_, _, _, rfl⟩; exact cliffordMap_mem _
        have hinv_le : ‖cliffordInvExp (cliffordMap w) s‖ ≤ r :=
          le_trans (cliffordInvExp_norm_le_pi_div_two_mul_chord (cliffordMap_mem w) hs_car)
            (mul_le_mul_of_nonneg_left hdist_le (by positivity))
        refine ⟨w, ?_, rfl⟩
        rcases hs_mem with hs1 | hs2
        · left
          rcases Set.mem_iUnion.mp hs1 with ⟨m, u, ⟨hu0, _⟩, rfl⟩
          refine Set.mem_iUnion.mpr ⟨m, hw, ?_⟩
          have hd0 : |s1Diff (Real.cos (w 0)) (Real.sin (w 0)) (Real.cos (2 * (m.1 : ℝ) * h)) (Real.sin (2 * (m.1 : ℝ) * h))| ≤ r := by
            have hle := PiLp.norm_apply_le (cliffordInvExp (cliffordMap w) (cliffordMap u)) 0
            obtain ⟨a0, a1, _, _⟩ := cliffordMap_apply w
            obtain ⟨b0, b1, _, _⟩ := cliffordMap_apply u
            obtain ⟨e0, _⟩ := euc2ToProd_symm_apply
              (s1Diff (cliffordMap w 0) (cliffordMap w 1) (cliffordMap u 0) (cliffordMap u 1),
               s1Diff (cliffordMap w 2) (cliffordMap w 3) (cliffordMap u 2) (cliffordMap u 3))
            have h0' : (cliffordInvExp (cliffordMap w) (cliffordMap u)) 0 =
                s1Diff (Real.cos (w 0)) (Real.sin (w 0)) (Real.cos (2 * (m.1 : ℝ) * h)) (Real.sin (2 * (m.1 : ℝ) * h)) := by
              unfold cliffordInvExp; rw [e0, a0, a1, b0, b1, hu0]
            rw [h0', Real.norm_eq_abs] at hle
            exact le_trans hle hinv_le
          have hm_ge : 0 ≤ 2 * (m.1 : ℝ) * h := by positivity
          have hm_lt : 2 * (m.1 : ℝ) * h < 2 * Real.pi := by
            have : (m.1 : ℝ) < (K : ℝ) := by exact_mod_cast m.2
            nlinarith [h2Kh, hh_pos]
          have hr_lt_pi : r < Real.pi := by dsimp [r]; nlinarith [Real.pi_pos]
          exact abs_s1Diff_le_imp_wrap_dist hw.1 ⟨hm_ge, hm_lt⟩ hr_lt_pi hd0
        · right
          rcases Set.mem_iUnion.mp hs2 with ⟨m, u, ⟨_, hu1⟩, rfl⟩
          refine Set.mem_iUnion.mpr ⟨m, hw, ?_⟩
          have hd1 : |s1Diff (Real.cos (w 1)) (Real.sin (w 1)) (Real.cos (2 * (m.1 : ℝ) * h)) (Real.sin (2 * (m.1 : ℝ) * h))| ≤ r := by
            have hle := PiLp.norm_apply_le (cliffordInvExp (cliffordMap w) (cliffordMap u)) 1
            obtain ⟨_, _, a2, a3⟩ := cliffordMap_apply w
            obtain ⟨_, _, b2, b3⟩ := cliffordMap_apply u
            obtain ⟨_, e1⟩ := euc2ToProd_symm_apply
              (s1Diff (cliffordMap w 0) (cliffordMap w 1) (cliffordMap u 0) (cliffordMap u 1),
               s1Diff (cliffordMap w 2) (cliffordMap w 3) (cliffordMap u 2) (cliffordMap u 3))
            have h1' : (cliffordInvExp (cliffordMap w) (cliffordMap u)) 1 =
                s1Diff (Real.cos (w 1)) (Real.sin (w 1)) (Real.cos (2 * (m.1 : ℝ) * h)) (Real.sin (2 * (m.1 : ℝ) * h)) := by
              unfold cliffordInvExp; rw [e1, a2, a3, b2, b3, hu1]
            rw [h1', Real.norm_eq_abs] at hle
            exact le_trans hle hinv_le
          have hm_ge : 0 ≤ 2 * (m.1 : ℝ) * h := by positivity
          have hm_lt : 2 * (m.1 : ℝ) * h < 2 * Real.pi := by
            have : (m.1 : ℝ) < (K : ℝ) := by exact_mod_cast m.2
            nlinarith [h2Kh, hh_pos]
          have hr_lt_pi : r < Real.pi := by dsimp [r]; nlinarith [Real.pi_pos]
          exact abs_s1Diff_le_imp_wrap_dist hw.2 ⟨hm_ge, hm_lt⟩ hr_lt_pi hd1
      -- Volume of each `Hstrip m` and `Vstrip m` is `≤ 6 * r * (2 π)` = `6 π² δ`
      -- Wait: `Hstrip m` has only 2 intervals intersecting `[0, 2π)` (actually ≤ 3 intervals of length `2 r` each,
      -- wait: `3 * (2 r) * (2 π) = 6 π² δ`, so `2 K` strips give `12 K π² δ`! Let's bound cleanly by `6 r * 2π` -> use `seamConst` large enough!)
      -- Actually let's check: each `Hstrip m` is a subset of `[0, 2π)²`, and `m = 0` hits `[0, r] ∪ [2π - r, 2π)` (total 1D length `2 r`),
      -- and `m > 0` hits `[2 m h - r, 2 m h + r]` (total 1D length `2 r`) when `r < 2 h`, OR for general `r`,
      -- the 3 shifts `c, c + 2π, c - 2π` of `[c - r, c + r]` intersect `[0, 2π)` in total length `≤ 2 r` (since `r = (π/2) δ < π/2 < π`)!
      -- Even simpler: bound `|w 0 - c| ≤ r` on `ℝ` by `volume (Icc (c - r) (c + r)) = 2 r`, so 3 copies give `≤ 6 r * (2 π) = 6 π² δ`!
      -- Wait: we set `seamConst := 4 * K * π² + 4 * π²` above — let's bump `seamConst` to `16 * K * π² + 4 * π²`!
      -- First prove the clean 1D strip bound `volume (Hstrip m) ≤ ENNReal.ofReal (6 * r * (2 * Real.pi))`:
      have hr_pos : 0 < r := by positivity
      have hstrip1 : ∀ c : ℝ, volume { w ∈ cliffordSquare | |w 0 - c| ≤ r } ≤ ENNReal.ofReal (2 * r * (2 * Real.pi)) := by
        intro c
        have hsub : { w ∈ cliffordSquare | |w 0 - c| ≤ r } ⊆
            euc2ToProd ⁻¹' (Set.Icc (c - r) (c + r) ×ˢ Set.Ico (0 : ℝ) (2 * Real.pi)) := by
          intro w ⟨hw, hc⟩
          simp only [Set.mem_preimage, euc2ToProd_apply, Set.mem_prod, Set.mem_Icc]
          exact ⟨⟨by linarith [(abs_le.mp hc).1], by linarith [(abs_le.mp hc).2]⟩, hw.2⟩
        calc volume { w ∈ cliffordSquare | |w 0 - c| ≤ r }
            ≤ volume (euc2ToProd ⁻¹' (Set.Icc (c - r) (c + r) ×ˢ Set.Ico (0 : ℝ) (2 * Real.pi))) := measure_mono hsub
          _ = volume (Set.Icc (c - r) (c + r) ×ˢ Set.Ico (0 : ℝ) (2 * Real.pi)) :=
              euc2ToProd_measurePreserving.measure_preimage (measurableSet_Icc.prod measurableSet_Ico).nullMeasurableSet
          _ = ENNReal.ofReal (2 * r * (2 * Real.pi)) := by
              rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Ico,
                sub_zero, ← ENNReal.ofReal_mul (by linarith)]
              congr 1; ring
      have hstrip2 : ∀ c : ℝ, volume { w ∈ cliffordSquare | |w 1 - c| ≤ r } ≤ ENNReal.ofReal (2 * r * (2 * Real.pi)) := by
        intro c
        have hsub : { w ∈ cliffordSquare | |w 1 - c| ≤ r } ⊆
            euc2ToProd ⁻¹' (Set.Ico (0 : ℝ) (2 * Real.pi) ×ˢ Set.Icc (c - r) (c + r)) := by
          intro w ⟨hw, hc⟩
          simp only [Set.mem_preimage, euc2ToProd_apply, Set.mem_prod, Set.mem_Icc]
          exact ⟨hw.1, ⟨by linarith [(abs_le.mp hc).1], by linarith [(abs_le.mp hc).2]⟩⟩
        calc volume { w ∈ cliffordSquare | |w 1 - c| ≤ r }
            ≤ volume (euc2ToProd ⁻¹' (Set.Ico (0 : ℝ) (2 * Real.pi) ×ˢ Set.Icc (c - r) (c + r))) := measure_mono hsub
          _ = volume (Set.Ico (0 : ℝ) (2 * Real.pi) ×ˢ Set.Icc (c - r) (c + r)) :=
              euc2ToProd_measurePreserving.measure_preimage (measurableSet_Ico.prod measurableSet_Icc).nullMeasurableSet
          _ = ENNReal.ofReal (2 * r * (2 * Real.pi)) := by
              rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Ico,
                sub_zero, ← ENNReal.ofReal_mul (by positivity)]
              congr 1; ring
      have hH_le : ∀ m : Fin K, volume (Hstrip m) ≤ ENNReal.ofReal (6 * r * (2 * Real.pi)) := by
        intro m
        let c := 2 * (m.1 : ℝ) * h
        have hsub : Hstrip m ⊆ { w ∈ cliffordSquare | |w 0 - c| ≤ r } ∪
            ({ w ∈ cliffordSquare | |w 0 - (c + 2 * Real.pi)| ≤ r } ∪
             { w ∈ cliffordSquare | |w 0 - (c - 2 * Real.pi)| ≤ r }) := by
          intro w ⟨hw, h3⟩
          rcases h3 with h1 | h2 | h3
          · exact Or.inl ⟨hw, h1⟩
          · exact Or.inr (Or.inl ⟨hw, by simpa [show w 0 - (c + 2 * Real.pi) = (w 0 - 2 * Real.pi) - c by ring] using h2⟩)
          · exact Or.inr (Or.inr ⟨hw, by simpa [show w 0 - (c - 2 * Real.pi) = (w 0 + 2 * Real.pi) - c by ring] using h3⟩)
        calc volume (Hstrip m)
            ≤ volume ({ w ∈ cliffordSquare | |w 0 - c| ≤ r } ∪
                ({ w ∈ cliffordSquare | |w 0 - (c + 2 * Real.pi)| ≤ r } ∪
                 { w ∈ cliffordSquare | |w 0 - (c - 2 * Real.pi)| ≤ r })) := measure_mono hsub
          _ ≤ volume { w ∈ cliffordSquare | |w 0 - c| ≤ r } +
              (volume { w ∈ cliffordSquare | |w 0 - (c + 2 * Real.pi)| ≤ r } +
               volume { w ∈ cliffordSquare | |w 0 - (c - 2 * Real.pi)| ≤ r }) :=
              le_trans (measure_union_le _ _) (add_le_add le_rfl (measure_union_le _ _))
          _ ≤ ENNReal.ofReal (2 * r * (2 * Real.pi)) +
              (ENNReal.ofReal (2 * r * (2 * Real.pi)) + ENNReal.ofReal (2 * r * (2 * Real.pi))) :=
              add_le_add (hstrip1 c) (add_le_add (hstrip1 _) (hstrip1 _))
          _ = ENNReal.ofReal (6 * r * (2 * Real.pi)) := by
              rw [← ENNReal.ofReal_add (by positivity) (by positivity),
                ← ENNReal.ofReal_add (by positivity) (by positivity)]
              congr 1; ring
      have hV_le : ∀ m : Fin K, volume (Vstrip m) ≤ ENNReal.ofReal (6 * r * (2 * Real.pi)) := by
        intro m
        let c := 2 * (m.1 : ℝ) * h
        have hsub : Vstrip m ⊆ { w ∈ cliffordSquare | |w 1 - c| ≤ r } ∪
            ({ w ∈ cliffordSquare | |w 1 - (c + 2 * Real.pi)| ≤ r } ∪
             { w ∈ cliffordSquare | |w 1 - (c - 2 * Real.pi)| ≤ r }) := by
          intro w ⟨hw, h3⟩
          rcases h3 with h1 | h2 | h3
          · exact Or.inl ⟨hw, h1⟩
          · exact Or.inr (Or.inl ⟨hw, by simpa [show w 1 - (c + 2 * Real.pi) = (w 1 - 2 * Real.pi) - c by ring] using h2⟩)
          · exact Or.inr (Or.inr ⟨hw, by simpa [show w 1 - (c - 2 * Real.pi) = (w 1 + 2 * Real.pi) - c by ring] using h3⟩)
        calc volume (Vstrip m)
            ≤ volume ({ w ∈ cliffordSquare | |w 1 - c| ≤ r } ∪
                ({ w ∈ cliffordSquare | |w 1 - (c + 2 * Real.pi)| ≤ r } ∪
                 { w ∈ cliffordSquare | |w 1 - (c - 2 * Real.pi)| ≤ r })) := measure_mono hsub
          _ ≤ volume { w ∈ cliffordSquare | |w 1 - c| ≤ r } +
              (volume { w ∈ cliffordSquare | |w 1 - (c + 2 * Real.pi)| ≤ r } +
               volume { w ∈ cliffordSquare | |w 1 - (c - 2 * Real.pi)| ≤ r }) :=
              le_trans (measure_union_le _ _) (add_le_add le_rfl (measure_union_le _ _))
          _ ≤ ENNReal.ofReal (2 * r * (2 * Real.pi)) +
              (ENNReal.ofReal (2 * r * (2 * Real.pi)) + ENNReal.ofReal (2 * r * (2 * Real.pi))) :=
              add_le_add (hstrip2 c) (add_le_add (hstrip2 _) (hstrip2 _))
          _ = ENNReal.ofReal (6 * r * (2 * Real.pi)) := by
              rw [← ENNReal.ofReal_add (by positivity) (by positivity),
                ← ENNReal.ofReal_add (by positivity) (by positivity)]
              congr 1; ring
      have hU_meas : MeasurableSet U := by
        have hH_m : ∀ m : Fin K, MeasurableSet (Hstrip m) := fun m =>
          measurableSet_cliffordSquare.inter
            (((measurableSet_le (continuous_abs.comp ((EuclideanSpace.proj (0 : Fin 2)).continuous.sub continuous_const)).measurable measurable_const).union
              ((measurableSet_le (continuous_abs.comp (((EuclideanSpace.proj (0 : Fin 2)).continuous.sub continuous_const).sub continuous_const)).measurable measurable_const).union
               (measurableSet_le (continuous_abs.comp (((EuclideanSpace.proj (0 : Fin 2)).continuous.add continuous_const).sub continuous_const)).measurable measurable_const))))
        have hV_m : ∀ m : Fin K, MeasurableSet (Vstrip m) := fun m =>
          measurableSet_cliffordSquare.inter
            (((measurableSet_le (continuous_abs.comp ((EuclideanSpace.proj (1 : Fin 2)).continuous.sub continuous_const)).measurable measurable_const).union
              ((measurableSet_le (continuous_abs.comp (((EuclideanSpace.proj (1 : Fin 2)).continuous.sub continuous_const).sub continuous_const)).measurable measurable_const).union
               (measurableSet_le (continuous_abs.comp (((EuclideanSpace.proj (1 : Fin 2)).continuous.add continuous_const).sub continuous_const)).measurable measurable_const))))
        exact (MeasurableSet.iUnion hH_m).union (MeasurableSet.iUnion hV_m)
      have hU_sub : U ⊆ cliffordSquare := by
        rintro w (hw | hw)
        · rcases Set.mem_iUnion.mp hw with ⟨_, hm⟩; exact hm.1
        · rcases Set.mem_iUnion.mp hw with ⟨_, hm⟩; exact hm.1
      have hU_vol : volume U ≤ ENNReal.ofReal (12 * (K : ℝ) * Real.pi ^ 2 * δ) := by
        have h1 : volume (⋃ m : Fin K, Hstrip m) ≤ ENNReal.ofReal ((K : ℝ) * (6 * r * (2 * Real.pi))) := by
          calc volume (⋃ m : Fin K, Hstrip m)
              ≤ ∑' m : Fin K, volume (Hstrip m) := measure_iUnion_le _
            _ = ∑ m : Fin K, volume (Hstrip m) := tsum_fintype _
            _ ≤ ∑ _m : Fin K, ENNReal.ofReal (6 * r * (2 * Real.pi)) := Finset.sum_le_sum fun m _ => hH_le m
            _ = ENNReal.ofReal ((K : ℝ) * (6 * r * (2 * Real.pi))) := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                  ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        have h2 : volume (⋃ m : Fin K, Vstrip m) ≤ ENNReal.ofReal ((K : ℝ) * (6 * r * (2 * Real.pi))) := by
          calc volume (⋃ m : Fin K, Vstrip m)
              ≤ ∑' m : Fin K, volume (Vstrip m) := measure_iUnion_le _
            _ = ∑ m : Fin K, volume (Vstrip m) := tsum_fintype _
            _ ≤ ∑ _m : Fin K, ENNReal.ofReal (6 * r * (2 * Real.pi)) := Finset.sum_le_sum fun m _ => hV_le m
            _ = ENNReal.ofReal ((K : ℝ) * (6 * r * (2 * Real.pi))) := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                  ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        calc volume U ≤ volume (⋃ m : Fin K, Hstrip m) + volume (⋃ m : Fin K, Vstrip m) := measure_union_le _ _
          _ ≤ ENNReal.ofReal ((K : ℝ) * (6 * r * (2 * Real.pi))) +
              ENNReal.ofReal ((K : ℝ) * (6 * r * (2 * Real.pi))) := add_le_add h1 h2
          _ = ENNReal.ofReal (12 * (K : ℝ) * Real.pi ^ 2 * δ) := by
              rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
              congr 1; dsimp [r]; ring
      have hvol_img : cliffordVolMeasure (cliffordMap '' U) = volume U :=
        cliffordVolMeasure_image_eq_volume (a := 0) hU_meas fun w hw s => by
          have hs := hU_sub hw
          fin_cases s
          · simpa using hs.1
          · simpa using hs.2
      have hmeas_le : cliffordVolMeasure { x ∈ cliffordCarrier | Metric.infDist x seamSet ≤ δ } ≤
          ENNReal.ofReal (12 * (K : ℝ) * Real.pi ^ 2 * δ) := by
        calc cliffordVolMeasure { x ∈ cliffordCarrier | Metric.infDist x seamSet ≤ δ }
            ≤ cliffordVolMeasure (cliffordMap '' U) := measure_mono hsub_img
          _ = volume U := hvol_img
          _ ≤ ENNReal.ofReal (12 * (K : ℝ) * Real.pi ^ 2 * δ) := hU_vol
      have htoReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmeas_le
      rw [ENNReal.toReal_ofReal (by positivity)] at htoReal
      have hpos2 : (0 : ℝ) ≤ 4 * Real.pi ^ 2 * δ := by positivity
      linarith
  · -- `cross_piece_hits_seam`
    intro j k hjk x hx y hy hdist
    obtain ⟨u, hu, rfl⟩ := hx
    have hy_car : y ∈ cliffordCarrier := by
      rcases hy with ⟨v, _, rfl⟩; exact cliffordMap_mem v
    let Δ : Euc 2 := cliffordInvExp (cliffordMap u) y
    have hΔ_le : ‖Δ‖ ≤ (Real.pi / 2) * ‖cliffordMap u - y‖ :=
      cliffordInvExp_norm_le_pi_div_two_mul_chord (cliffordMap_mem u) hy_car
    have hy_eq : cliffordMap (u + Δ) = y := cliffordMap_add_invExp hy_car
    have hnot_in : u + Δ ∉ cellSq j := by
      intro hin
      have hmem_j : y ∈ pieceFn j := ⟨u + Δ, hin, hy_eq⟩
      exact Set.disjoint_left.mp (hpiece_disj hjk) hmem_j hy
    -- Since `u ∈ cellSq j` and `u + Δ ∉ cellSq j`, linear interpolation `u + t • Δ` hits a grid line for some `t ∈ [0, 1]`!
    have hexists_t : ∃ t ∈ Set.Icc (0 : ℝ) 1, cliffordMap (u + t • Δ) ∈ seamSet := by
      by_cases h0_lo : (u + Δ) 0 < 2 * (aIdx j : ℝ) * h
      · have hneg : Δ 0 < 0 := by simp only [PiLp.add_apply] at h0_lo; linarith [hu.1.1]
        let t : ℝ := (2 * (aIdx j : ℝ) * h - u 0) / Δ 0
        have ht0 : 0 ≤ t := div_nonneg_of_nonpos (by linarith [hu.1.1]) hneg.le
        have ht1 : t ≤ 1 := by
          dsimp [t]; rw [div_le_iff_of_neg hneg]; simp only [PiLp.add_apply] at h0_lo; linarith
        refine ⟨t, ⟨ht0, ht1⟩, hgrid_mem_seam (u + t • Δ) (Or.inl ⟨aIdx j, (ha_lt j).le, ?_⟩)⟩
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, t]
        rw [div_mul_cancel₀ _ hneg.ne]; ring
      · by_cases h0_hi : (2 * (aIdx j : ℝ) + 2) * h ≤ (u + Δ) 0
        · have hpos : 0 < Δ 0 := by simp only [PiLp.add_apply] at h0_hi; linarith [hu.1.2]
          let t : ℝ := ((2 * (aIdx j : ℝ) + 2) * h - u 0) / Δ 0
          have ht0 : 0 ≤ t := div_nonneg (by linarith [hu.1.2]) hpos.le
          have ht1 : t ≤ 1 := by
            dsimp [t]; rw [div_le_one hpos]; simp only [PiLp.add_apply] at h0_hi; linarith
          refine ⟨t, ⟨ht0, ht1⟩, hgrid_mem_seam (u + t • Δ) (Or.inl ⟨aIdx j + 1, ha_lt j, ?_⟩)⟩
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, t]
          rw [div_mul_cancel₀ _ hpos.ne']; push_cast; ring
        · by_cases h1_lo : (u + Δ) 1 < 2 * (bIdx j : ℝ) * h
          · have hneg : Δ 1 < 0 := by simp only [PiLp.add_apply] at h1_lo; linarith [hu.2.1]
            let t : ℝ := (2 * (bIdx j : ℝ) * h - u 1) / Δ 1
            have ht0 : 0 ≤ t := div_nonneg_of_nonpos (by linarith [hu.2.1]) hneg.le
            have ht1 : t ≤ 1 := by
              dsimp [t]; rw [div_le_iff_of_neg hneg]; simp only [PiLp.add_apply] at h1_lo; linarith
            refine ⟨t, ⟨ht0, ht1⟩, hgrid_mem_seam (u + t • Δ) (Or.inr ⟨bIdx j, (hb_lt j).le, ?_⟩)⟩
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, t]
            rw [div_mul_cancel₀ _ hneg.ne]; ring
          · have h1_hi : (2 * (bIdx j : ℝ) + 2) * h ≤ (u + Δ) 1 := by
              by_contra hlt
              push Not at h0_lo h0_hi h1_lo hlt
              exact hnot_in ⟨⟨h0_lo, h0_hi⟩, ⟨h1_lo, hlt⟩⟩
            have hpos : 0 < Δ 1 := by simp only [PiLp.add_apply] at h1_hi; linarith [hu.2.2]
            let t : ℝ := ((2 * (bIdx j : ℝ) + 2) * h - u 1) / Δ 1
            have ht0 : 0 ≤ t := div_nonneg (by linarith [hu.2.2]) hpos.le
            have ht1 : t ≤ 1 := by
              dsimp [t]; rw [div_le_one hpos]; simp only [PiLp.add_apply] at h1_hi; linarith
            refine ⟨t, ⟨ht0, ht1⟩, hgrid_mem_seam (u + t • Δ) (Or.inr ⟨bIdx j + 1, hb_lt j, ?_⟩)⟩
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, t]
            rw [div_mul_cancel₀ _ hpos.ne']; push_cast; ring
    obtain ⟨t, ht, hs_mem⟩ := hexists_t
    have hdist_s : dist (cliffordMap u) (cliffordMap (u + t • Δ)) ≤ 2 * ‖cliffordMap u - y‖ := by
      rw [dist_eq_norm]
      have hchord_le : ‖cliffordMap u - cliffordMap (u + t • Δ)‖ ≤ ‖t • Δ‖ := by
        have hsq : ‖cliffordMap u - cliffordMap (u + t • Δ)‖ ^ 2 ≤ ‖t • Δ‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]
          simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
          obtain ⟨a0, a1, a2, a3⟩ := cliffordMap_apply u
          obtain ⟨b0, b1, b2, b3⟩ := cliffordMap_apply (u + t • Δ)
          rw [a0, a1, a2, a3, b0, b1, b2, b3]
          have h0 := chord_circle_le_abs (u 0) ((u + t • Δ) 0)
          have h1 := chord_circle_le_abs (u 1) ((u + t • Δ) 1)
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h0 h1 ⊢
          have h0' : (Real.cos (u 0) - Real.cos (u 0 + t * Δ 0)) ^ 2 +
              (Real.sin (u 0) - Real.sin (u 0 + t * Δ 0)) ^ 2 ≤ (t * Δ 0) ^ 2 := by
            have heq : (u 0 - (u 0 + t * Δ 0)) ^ 2 = (t * Δ 0) ^ 2 := by ring
            rwa [heq] at h0
          have h1' : (Real.cos (u 1) - Real.cos (u 1 + t * Δ 1)) ^ 2 +
              (Real.sin (u 1) - Real.sin (u 1 + t * Δ 1)) ^ 2 ≤ (t * Δ 1) ^ 2 := by
            have heq : (u 1 - (u 1 + t * Δ 1)) ^ 2 = (t * Δ 1) ^ 2 := by ring
            rwa [heq] at h1
          have hadd := add_le_add h0' h1'
          rw [add_assoc]
          exact hadd
        exact le_of_pow_le_pow_left₀ (by norm_num) (norm_nonneg _) hsq
      have ht_le : ‖t • Δ‖ ≤ ‖Δ‖ := by
        rw [norm_smul, Real.norm_of_nonneg ht.1]
        exact mul_le_of_le_one_left (norm_nonneg Δ) ht.2
      have hpi_le : Real.pi / 2 ≤ 2 := by linarith [Real.pi_lt_four]
      calc ‖cliffordMap u - cliffordMap (u + t • Δ)‖
          ≤ ‖t • Δ‖ := hchord_le
        _ ≤ ‖Δ‖ := ht_le
        _ ≤ (Real.pi / 2) * ‖cliffordMap u - y‖ := hΔ_le
        _ ≤ 2 * ‖cliffordMap u - y‖ := mul_le_mul_of_nonneg_right hpi_le (norm_nonneg _)
    exact le_trans (Metric.infDist_le_dist_of_mem hs_mem) hdist_s

/-! ### Part 2: Complete `HomogeneousManifold 2 4` witness (flat Clifford torus `T^2 ⊂ ℝ^4`) -/

/-- Standalone exterior separation lemma for `cliffordGraphMap` on `ball 0 (1/2)`. -/
lemma cliffordGraphExt_sep :
    ∀ y ∈ cliffordCarrier \ (cliffordGraphMap '' Metric.ball (0 : Euc 2) (1 / 2)),
      (1 / 2 : ℝ) ≤ ‖cliffordBase - y‖ := by
  intro y ⟨hy_car, hy_not⟩
  by_contra hlt
  push Not at hlt
  have hsq : (1 - y 0) ^ 2 + y 1 ^ 2 + (1 - y 2) ^ 2 + y 3 ^ 2 < 1 / 4 := by
    have hns := EuclideanSpace.norm_sq_eq (cliffordBase - y)
    rw [Fin.sum_univ_four] at hns
    obtain ⟨b0, b1, b2, b3⟩ := cliffordMap_apply (0 : Euc 2)
    simp only [PiLp.zero_apply, Real.cos_zero, Real.sin_zero] at b0 b1 b2 b3
    simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs] at hns
    have h0' : cliffordBase 0 = 1 := b0
    have h1' : cliffordBase 1 = 0 := b1
    have h2' : cliffordBase 2 = 1 := b2
    have h3' : cliffordBase 3 = 0 := b3
    rw [h0', h1', h2', h3'] at hns
    nlinarith [norm_nonneg (cliffordBase - y)]
  let v : Euc 2 := euc2ToProd.symm (y 1, y 3)
  obtain ⟨v0, v1⟩ := euc2ToProd_symm_apply (y 1, y 3)
  have hv_ball : v ∈ Metric.ball (0 : Euc 2) (1 / 2) := by
    rw [Metric.mem_ball, dist_zero_right]
    have hv_sq : ‖v‖ ^ 2 = y 1 ^ 2 + y 3 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, v0, v1]
      simp [Real.norm_eq_abs, sq_abs]
    have hlt_sq : ‖v‖ ^ 2 < (1 / 2 : ℝ) ^ 2 := by
      rw [hv_sq]; nlinarith [sq_nonneg (1 - y 0), sq_nonneg (1 - y 2)]
    nlinarith [norm_nonneg v]
  have hy0_pos : 0 ≤ y 0 := by nlinarith [sq_nonneg (y 1), sq_nonneg (1 - y 2), sq_nonneg (y 3)]
  have hy2_pos : 0 ≤ y 2 := by nlinarith [sq_nonneg (1 - y 0), sq_nonneg (y 1), sq_nonneg (y 3)]
  have hy0_eq : Real.sqrt (1 - y 1 ^ 2) = y 0 := by
    have h1 : 1 - y 1 ^ 2 = y 0 ^ 2 := by linarith [hy_car.1]
    rw [h1, Real.sqrt_sq hy0_pos]
  have hy2_eq : Real.sqrt (1 - y 3 ^ 2) = y 2 := by
    have h1 : 1 - y 3 ^ 2 = y 2 ^ 2 := by linarith [hy_car.2]
    rw [h1, Real.sqrt_sq hy2_pos]
  apply hy_not
  refine ⟨v, hv_ball, ?_⟩
  ext i; fin_cases i
  · change Real.sqrt (1 - v 0 ^ 2) = y 0; rw [v0, hy0_eq]
  · change v 0 = y 1; exact v0
  · change Real.sqrt (1 - v 1 ^ 2) = y 2; rw [v1, hy2_eq]
  · change v 1 = y 3; exact v1

lemma clifford_normal_coord_radial_avg :
    ∀ f : Euc 2 → ℝ, Continuous f → HasCompactSupport f →
      (∀ u v : Euc 2, ‖u‖ = ‖v‖ → f u = f v) →
      Tendsto (fun N : ℕ =>
        sSup { e : ℝ | ∃ x ∈ cliffordCarrier,
          e = |((N : ℝ) / (4 * Real.pi ^ 2)) *
                (∫ z in { z ∈ cliffordCarrier | cliffordGeodDist z x ≠ ⊤ ∧ (cliffordGeodDist z x).toReal < 1 },
                  f (microScale (4 * Real.pi ^ 2) 2 N • cliffordInvExp z x) ∂cliffordVolMeasure) -
              ∫ u : Euc 2, f u ∂volume| })
        atTop (nhds 0) := by
  intro f hf hsupp _
  obtain ⟨R₀, hR₀_sub⟩ := hsupp.isBounded.subset_closedBall (0 : Euc 2)
  have hR₀_pos : 0 < max R₀ 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let R1 : ℝ := max R₀ 1 + 1
  have hR1_pos : 0 < R1 := by dsimp [R1]; linarith
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [tendsto_clifford_microScale.eventually_gt_atTop R1, Filter.eventually_ge_atTop 1] with N hRN hN1
  have hRpos : 0 < microScale (4 * Real.pi ^ 2) 2 N := lt_trans hR1_pos hRN
  have hRsq : (microScale (4 * Real.pi ^ 2) 2 N) ^ 2 = (N : ℝ) / (4 * Real.pi ^ 2) := by
    unfold microScale
    have hnn : 0 ≤ (N : ℝ) / (4 * Real.pi ^ 2) := div_nonneg (Nat.cast_nonneg N) (by positivity)
    rw [← Real.rpow_natCast, ← Real.rpow_mul hnn]
    norm_num
  have herr_zero : ∀ x ∈ cliffordCarrier,
      ((N : ℝ) / (4 * Real.pi ^ 2)) *
        (∫ z in { z ∈ cliffordCarrier | cliffordGeodDist z x ≠ ⊤ ∧ (cliffordGeodDist z x).toReal < 1 },
          f (microScale (4 * Real.pi ^ 2) 2 N • cliffordInvExp z x) ∂cliffordVolMeasure) =
        ∫ u : Euc 2, f u ∂volume := by
    intro x hx
    obtain ⟨wx, _, rfl⟩ := exists_cliffordMap_eq hx
    let B1 : Set (Euc 2) := Metric.ball wx 1
    have hset_eq : { z ∈ cliffordCarrier | cliffordGeodDist z (cliffordMap wx) ≠ ⊤ ∧
          (cliffordGeodDist z (cliffordMap wx)).toReal < 1 } = cliffordMap '' B1 := by
      ext z
      constructor
      · rintro ⟨hz_car, _, hlt⟩
        unfold cliffordGeodDist at hlt
        rw [ENNReal.toReal_ofReal (norm_nonneg _)] at hlt
        have hsymm : ‖cliffordInvExp (cliffordMap wx) z‖ = ‖cliffordInvExp z (cliffordMap wx)‖ := by
          have hsq : ‖cliffordInvExp (cliffordMap wx) z‖ ^ 2 = ‖cliffordInvExp z (cliffordMap wx)‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
            obtain ⟨a0, a1⟩ := euc2ToProd_symm_apply
              (s1Diff (cliffordMap wx 0) (cliffordMap wx 1) (z 0) (z 1),
               s1Diff (cliffordMap wx 2) (cliffordMap wx 3) (z 2) (z 3))
            obtain ⟨b0, b1⟩ := euc2ToProd_symm_apply
              (s1Diff (z 0) (z 1) (cliffordMap wx 0) (cliffordMap wx 1),
               s1Diff (z 2) (z 3) (cliffordMap wx 2) (cliffordMap wx 3))
            simp only [Real.norm_eq_abs, cliffordInvExp, a0, a1, b0, b1,
              s1Diff_abs_symm (cliffordMap_mem wx).1 hz_car.1,
              s1Diff_abs_symm (cliffordMap_mem wx).2 hz_car.2]
          nlinarith [norm_nonneg (cliffordInvExp (cliffordMap wx) z),
            norm_nonneg (cliffordInvExp z (cliffordMap wx))]
        refine ⟨wx + cliffordInvExp (cliffordMap wx) z, ?_, cliffordMap_add_invExp hz_car⟩
        simpa [B1, Metric.mem_ball, dist_eq_norm, hsymm] using hlt
      · rintro ⟨w, hw, rfl⟩
        have hd : ‖w - wx‖ < 1 := by simpa [B1, Metric.mem_ball, dist_eq_norm] using hw
        have hc0 : |wx 0 - w 0| < Real.pi := by
          have h0 := PiLp.norm_apply_le (w - wx) 0
          rw [PiLp.sub_apply, Real.norm_eq_abs, abs_sub_comm] at h0
          linarith [Real.pi_gt_three]
        have hc1 : |wx 1 - w 1| < Real.pi := by
          have h1 := PiLp.norm_apply_le (w - wx) 1
          rw [PiLp.sub_apply, Real.norm_eq_abs, abs_sub_comm] at h1
          linarith [Real.pi_gt_three]
        have hinv := cliffordInvExp_cliffordMap_eq_sub hc0 hc1
        refine ⟨cliffordMap_mem w, ENNReal.ofReal_ne_top, ?_⟩
        unfold cliffordGeodDist
        rw [ENNReal.toReal_ofReal (norm_nonneg _), hinv, norm_sub_rev]
        exact hd
    let a0 : Euc 2 := wx - euc2ToProd.symm (1, 1)
    have hB1_sub : B1 ⊆ { w : Euc 2 | ∀ s : Fin 2, a0 s ≤ w s ∧ w s < a0 s + 2 * Real.pi } := by
      intro w hw s
      have hd : ‖w - wx‖ < 1 := by simpa [B1, Metric.mem_ball, dist_eq_norm] using hw
      have hc0 : |w 0 - wx 0| < 1 :=
        lt_of_le_of_lt (by simpa [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (w - wx) 0) hd
      have hc1 : |w 1 - wx 1| < 1 :=
        lt_of_le_of_lt (by simpa [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (w - wx) 1) hd
      obtain ⟨e0, e1⟩ := euc2ToProd_symm_apply ((1 : ℝ), (1 : ℝ))
      have hpi := Real.pi_gt_three
      fin_cases s
      · change wx 0 - (euc2ToProd.symm (1, 1)) 0 ≤ w 0 ∧
          w 0 < wx 0 - (euc2ToProd.symm (1, 1)) 0 + 2 * Real.pi
        rw [e0]; exact ⟨by linarith [(abs_lt.mp hc0).1], by linarith [(abs_lt.mp hc0).2]⟩
      · change wx 1 - (euc2ToProd.symm (1, 1)) 1 ≤ w 1 ∧
          w 1 < wx 1 - (euc2ToProd.symm (1, 1)) 1 + 2 * Real.pi
        rw [e1]; exact ⟨by linarith [(abs_lt.mp hc1).1], by linarith [(abs_lt.mp hc1).2]⟩
    have hmap_B1 : Measure.map cliffordMap (volume.restrict B1) =
        cliffordVolMeasure.restrict (cliffordMap '' B1) := by
      refine Measure.ext fun s hs => ?_
      rw [Measure.map_apply continuous_cliffordMap.measurable hs,
        Measure.restrict_apply (continuous_cliffordMap.measurable hs),
        Measure.restrict_apply hs]
      let E : Set (Euc 2) := cliffordMap ⁻¹' s ∩ B1
      have hE_meas : MeasurableSet E := (continuous_cliffordMap.measurable hs).inter Metric.isOpen_ball.measurableSet
      have hE_sub : E ⊆ { w : Euc 2 | ∀ r : Fin 2, a0 r ≤ w r ∧ w r < a0 r + 2 * Real.pi } :=
        Set.inter_subset_right.trans hB1_sub
      have himg : s ∩ cliffordMap '' B1 = cliffordMap '' E := by
        ext y; constructor
        · rintro ⟨hys, w, hw, rfl⟩; exact ⟨w, ⟨hys, hw⟩, rfl⟩
        · rintro ⟨w, ⟨hys, hw⟩, rfl⟩; exact ⟨hys, w, hw, rfl⟩
      rw [himg, cliffordVolMeasure_image_eq_volume hE_meas hE_sub]
    let R : ℝ := microScale (4 * Real.pi ^ 2) 2 N
    have hmeas_g : Measurable (fun z : Euc 4 => f (R • cliffordInvExp z (cliffordMap wx))) :=
      hf.measurable.comp ((measurable_cliffordInvExp _).const_smul R)
    have hstep1 : (∫ z in cliffordMap '' B1, f (R • cliffordInvExp z (cliffordMap wx)) ∂cliffordVolMeasure) =
        ∫ w in B1, f (R • (wx - w)) ∂volume := by
      rw [← hmap_B1, integral_map continuous_cliffordMap.measurable.aemeasurable hmeas_g.aestronglyMeasurable]
      refine setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun w hw => ?_
      have hd : ‖w - wx‖ < 1 := by simpa [B1, Metric.mem_ball, dist_eq_norm] using hw
      have hc0 : |wx 0 - w 0| < Real.pi := by
        have h0 := PiLp.norm_apply_le (w - wx) 0
        rw [PiLp.sub_apply, Real.norm_eq_abs, abs_sub_comm] at h0; linarith [Real.pi_gt_three]
      have hc1 : |wx 1 - w 1| < Real.pi := by
        have h1 := PiLp.norm_apply_le (w - wx) 1
        rw [PiLp.sub_apply, Real.norm_eq_abs, abs_sub_comm] at h1; linarith [Real.pi_gt_three]
      rw [cliffordInvExp_cliffordMap_eq_sub hc0 hc1]
    have hstep2 : (∫ w in B1, f (R • (wx - w)) ∂volume) =
        ∫ y in Metric.ball (0 : Euc 2) 1, f (R • y) ∂volume := by
      rw [← integral_indicator Metric.isOpen_ball.measurableSet,
        ← integral_indicator Metric.isOpen_ball.measurableSet]
      rw [← MeasureTheory.integral_sub_left_eq_self
        (fun y : Euc 2 => (Metric.ball (0 : Euc 2) 1).indicator (fun z => f (R • z)) y) (μ := volume) wx]
      congr 1; ext w
      have hiff : wx - w ∈ Metric.ball (0 : Euc 2) 1 ↔ w ∈ B1 := by
        simp [B1, Metric.mem_ball, dist_eq_norm, norm_sub_rev]
      by_cases hw : w ∈ B1
      · rw [Set.indicator_of_mem hw, Set.indicator_of_mem (hiff.mpr hw)]
      · rw [Set.indicator_of_notMem hw, Set.indicator_of_notMem (mt hiff.mp hw)]
    have hstep3 : R ^ 2 * (∫ y in Metric.ball (0 : Euc 2) 1, f (R • y) ∂volume) =
        ∫ u in Metric.ball (0 : Euc 2) R, f u ∂volume := by
      have hmap_scale : Measure.map (fun y : Euc 2 => R • y) volume =
          ENNReal.ofReal (R ^ 2)⁻¹ • volume := by
        refine Measure.ext fun s hs => ?_
        rw [Measure.map_apply (measurable_const_smul R) hs, Measure.smul_apply, smul_eq_mul]
        have hpre : (fun y : Euc 2 => R • y) ⁻¹' s = R⁻¹ • s := by
          ext y
          constructor
          · intro hy
            exact ⟨R • y, hy, by dsimp only; rw [smul_smul, inv_mul_cancel₀ hRpos.ne', one_smul]⟩
          · rintro ⟨z, hz, rfl⟩
            change R • (R⁻¹ • z) ∈ s
            rwa [smul_smul, mul_inv_cancel₀ hRpos.ne', one_smul]
        have hfin : Module.finrank ℝ (Euc 2) = 2 := by simp [Euc]
        have hRpos' : 0 < R := hRpos
        rw [hpre, Measure.addHaar_smul volume R⁻¹ s, hfin, inv_pow, abs_of_pos (inv_pos.mpr (pow_pos hRpos' 2))]
      have hch : (∫ y : Euc 2, (Metric.ball (0 : Euc 2) R).indicator f (R • y) ∂volume) =
          (R ^ 2)⁻¹ * ∫ u : Euc 2, (Metric.ball (0 : Euc 2) R).indicator f u ∂volume := by
        rw [← integral_map (measurable_const_smul R).aemeasurable
            ((hf.measurable.indicator Metric.isOpen_ball.measurableSet).aestronglyMeasurable),
          hmap_scale, integral_smul_measure, smul_eq_mul, ENNReal.toReal_ofReal (by positivity)]
      have hind_eq : (fun y : Euc 2 => (Metric.ball (0 : Euc 2) 1).indicator (fun z => f (R • z)) y) =
          fun y : Euc 2 => (Metric.ball (0 : Euc 2) R).indicator f (R • y) := by
        ext y
        have hRpos' : 0 < R := hRpos
        have hiff : y ∈ Metric.ball (0 : Euc 2) 1 ↔ R • y ∈ Metric.ball (0 : Euc 2) R := by
          simp only [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hRpos'.le]
          constructor
          · intro h; nlinarith
          · intro h; nlinarith
        by_cases hy : y ∈ Metric.ball (0 : Euc 2) 1
        · rw [Set.indicator_of_mem hy, Set.indicator_of_mem (hiff.mp hy)]
        · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem (mt hiff.mpr hy)]
      rw [← integral_indicator Metric.isOpen_ball.measurableSet,
        ← integral_indicator Metric.isOpen_ball.measurableSet, hind_eq, hch, ← mul_assoc,
        mul_inv_cancel₀ (pow_pos hRpos 2).ne', one_mul]
    have hstep4 : (∫ u in Metric.ball (0 : Euc 2) R, f u ∂volume) = ∫ u : Euc 2, f u ∂volume := by
      rw [← integral_indicator Metric.isOpen_ball.measurableSet]
      congr 1; ext u
      by_cases hu : u ∈ Metric.ball (0 : Euc 2) R
      · rw [Set.indicator_of_mem hu]
      · rw [Set.indicator_of_notMem hu]
        by_contra hne
        have hmem_supp : u ∈ Function.support f := fun h0 => hne h0.symm
        have hcl : u ∈ Metric.closedBall (0 : Euc 2) R₀ := hR₀_sub (subset_tsupport f hmem_supp)
        have hle_R0 : ‖u‖ ≤ R₀ := by simpa [Metric.mem_closedBall, dist_zero_right] using hcl
        have hlt_R : ‖u‖ < R := lt_of_le_of_lt (le_trans hle_R0 (le_max_left R₀ 1)) (by linarith [hRN])
        exact hu (by simpa [Metric.mem_ball, dist_zero_right] using hlt_R)
    rw [hset_eq]
    change ((N : ℝ) / (4 * Real.pi ^ 2)) *
      (∫ z in cliffordMap '' B1, f (R • cliffordInvExp z (cliffordMap wx)) ∂cliffordVolMeasure) = _
    rw [← hRsq, hstep1, hstep2, hstep3, hstep4]
  have hset0 : { e : ℝ | ∃ x ∈ cliffordCarrier,
      e = |((N : ℝ) / (4 * Real.pi ^ 2)) *
            (∫ z in { z ∈ cliffordCarrier | cliffordGeodDist z x ≠ ⊤ ∧ (cliffordGeodDist z x).toReal < 1 },
              f (microScale (4 * Real.pi ^ 2) 2 N • cliffordInvExp z x) ∂cliffordVolMeasure) -
          ∫ u : Euc 2, f u ∂volume| } = {0} := by
    ext e
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [herr_zero x hx, sub_self, abs_zero]
    · rintro rfl
      exact ⟨cliffordBase, cliffordBase_mem, by rw [herr_zero cliffordBase cliffordBase_mem, sub_self, abs_zero]⟩
  rw [hset0, csSup_singleton]

lemma clifford_normal_coord_shift_invariance :
    ∀ (v : Euc 2) (L : ℝ), 0 < L →
      ∃ (C : ℝ) (N₀ : ℕ), 0 < C ∧
        ∀ (N : ℕ), N₀ ≤ N →
          ∃ (T : Euc 4 → Euc 4) (bad : Set (Euc 4)),
            Measurable T ∧ MeasurableSet bad ∧
            (cliffordVolMeasure bad).toReal ≤ C / microScale (4 * Real.pi ^ 2) 2 N ∧
            (∀ z ∈ cliffordCarrier \ bad, T z ∈ cliffordCarrier) ∧
            (∀ g : Euc 4 → ℝ, Measurable g → ∀ B : ℝ, 0 ≤ B →
              (∀ z ∈ cliffordCarrier, |g z| ≤ B) →
              |(∫ z, g (T z) ∂cliffordVolMeasure) - ∫ z, g z ∂cliffordVolMeasure| ≤
                (C / microScale (4 * Real.pi ^ 2) 2 N) * B) ∧
            (∀ z ∈ cliffordCarrier \ bad, ∀ x ∈ cliffordCarrier,
              cliffordGeodDist z x ≠ ⊤ → (cliffordGeodDist z x).toReal < 1 →
              ‖microScale (4 * Real.pi ^ 2) 2 N • cliffordInvExp z x‖ ≤ L →
              cliffordGeodDist (T z) x ≠ ⊤ ∧ (cliffordGeodDist (T z) x).toReal < 1 ∧
              ‖microScale (4 * Real.pi ^ 2) 2 N • cliffordInvExp (T z) x -
                (microScale (4 * Real.pi ^ 2) 2 N • cliffordInvExp z x - v)‖ ≤
                C / microScale (4 * Real.pi ^ 2) 2 N) := by
  intro v L hL
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp
    (tendsto_clifford_microScale.eventually_gt_atTop (2 * (L + ‖v‖ + 1)))
  refine ⟨1, N₀, zero_lt_one, fun N hN => ?_⟩
  let R := microScale (4 * Real.pi ^ 2) 2 N
  have hR : 2 * (L + ‖v‖ + 1) < R := hN₀ N hN
  have hR_pos : 0 < R := lt_trans (by positivity) hR
  let T := cliffordRot (v 0 / R) (v 1 / R)
  refine ⟨T, ∅, T.continuous.measurable, MeasurableSet.empty,
    by simp only [measure_empty, ENNReal.toReal_zero]; exact div_nonneg zero_le_one hR_pos.le, ?_, ?_, ?_⟩
  · intro z hz
    exact (cliffordRot_mem_iff _ _ z).mpr hz.1
  · intro g _ B hB _
    have hmp : MeasurePreserving T cliffordVolMeasure cliffordVolMeasure :=
      ⟨T.continuous.measurable, cliffordRot_map_volMeasure _ _⟩
    rw [hmp.integral_comp T.toHomeomorph.measurableEmbedding, sub_self, abs_zero]
    positivity
  · intro z hz x hx _ _ hleL
    obtain ⟨wz, _, rfl⟩ := exists_cliffordMap_eq hz.1
    obtain ⟨wx, _, rfl⟩ := exists_cliffordMap_eq hx
    have hΔ : ‖cliffordInvExp (cliffordMap wz) (cliffordMap wx)‖ ≤ L / R := by
      rw [norm_smul, Real.norm_of_nonneg hR_pos.le] at hleL
      exact (le_div_iff₀' hR_pos).mpr hleL
    let Δ := cliffordInvExp (cliffordMap wz) (cliffordMap wx)
    have hwx_eq : cliffordMap (wz + Δ) = cliffordMap wx := cliffordMap_add_invExp (cliffordMap_mem wx)
    have hTz_eq : T (cliffordMap wz) = cliffordMap (wz + R⁻¹ • v) := by
      dsimp [T]; rw [cliffordRot_cliffordMap]
      congr 1; ext i
      obtain ⟨e0, e1⟩ := euc2ToProd_symm_apply (wz 0 + v 0 / R, wz 1 + v 1 / R)
      fin_cases i
      · change (euc2ToProd.symm _) 0 = wz 0 + R⁻¹ * v 0; rw [e0]; ring
      · change (euc2ToProd.symm _) 1 = wz 1 + R⁻¹ * v 1; rw [e1]; ring
    have hnorm_sub : ‖Δ - R⁻¹ • v‖ < 1 := by
      calc ‖Δ - R⁻¹ • v‖ ≤ ‖Δ‖ + ‖R⁻¹ • v‖ := norm_sub_le _ _
        _ = ‖Δ‖ + R⁻¹ * ‖v‖ := by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR_pos.le)]
        _ ≤ L / R + ‖v‖ / R := by rw [inv_mul_eq_div]; linarith
        _ = (L + ‖v‖) / R := by ring
        _ < 1 := (div_lt_one hR_pos).mpr (by linarith)
    have hc0 : |(wz + Δ) 0 - (wz + R⁻¹ • v) 0| < Real.pi := by
      have h1 : |(Δ - R⁻¹ • v) 0| < 1 :=
        lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (Δ - R⁻¹ • v) 0) hnorm_sub
      have hrew : (wz + Δ) 0 - (wz + R⁻¹ • v) 0 = (Δ - R⁻¹ • v) 0 := by simp [PiLp.add_apply, PiLp.sub_apply]
      rw [hrew]; linarith [Real.pi_gt_three]
    have hc1 : |(wz + Δ) 1 - (wz + R⁻¹ • v) 1| < Real.pi := by
      have h1 : |(Δ - R⁻¹ • v) 1| < 1 :=
        lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (Δ - R⁻¹ • v) 1) hnorm_sub
      have hrew : (wz + Δ) 1 - (wz + R⁻¹ • v) 1 = (Δ - R⁻¹ • v) 1 := by simp [PiLp.add_apply, PiLp.sub_apply]
      rw [hrew]; linarith [Real.pi_gt_three]
    have hinv_T : cliffordInvExp (T (cliffordMap wz)) (cliffordMap wx) = Δ - R⁻¹ • v := by
      rw [hTz_eq, ← hwx_eq, cliffordInvExp_cliffordMap_eq_sub hc0 hc1]
      abel
    refine ⟨ENNReal.ofReal_ne_top, ?_, ?_⟩
    · unfold cliffordGeodDist
      rw [ENNReal.toReal_ofReal (norm_nonneg _), hinv_T]
      exact hnorm_sub
    · rw [hinv_T, smul_sub, smul_smul, mul_inv_cancel₀ hR_pos.ne', one_smul, sub_self, norm_zero]
      positivity

lemma clifford_normal_coord_recenter :
    ∀ (b T : ℝ), 0 < b → 0 < T →
      ∃ (C : ℝ) (N₀ : ℕ), 0 < C ∧
        ∀ (N : ℕ), N₀ ≤ N →
          ∀ z ∈ cliffordCarrier, ∀ x ∈ cliffordCarrier,
            cliffordGeodDist z x ≠ ⊤ → (cliffordGeodDist z x).toReal < 1 →
            ‖microScale (4 * Real.pi ^ 2) 2 N • cliffordInvExp z x‖ ≤ b →
            ∃ P : Euc 2 ≃ₗᵢ[ℝ] Euc 2,
              ∀ y ∈ cliffordCarrier,
                cliffordGeodDist z y ≠ ⊤ → (cliffordGeodDist z y).toReal < 1 →
                ‖microScale (4 * Real.pi ^ 2) 2 N • cliffordInvExp z y‖ ≤ b + 2 * T + 3 →
                cliffordGeodDist x y ≠ ⊤ ∧ (cliffordGeodDist x y).toReal < 1 ∧
                ‖microScale (4 * Real.pi ^ 2) 2 N • cliffordInvExp x y -
                  P (microScale (4 * Real.pi ^ 2) 2 N • cliffordInvExp z y -
                    microScale (4 * Real.pi ^ 2) 2 N • cliffordInvExp z x)‖ ≤
                  C / microScale (4 * Real.pi ^ 2) 2 N := by
  intro b T hb hT
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp
    (tendsto_clifford_microScale.eventually_gt_atTop (4 * (b + 2 * T + 3)))
  refine ⟨1, N₀, zero_lt_one, fun N hN z hz x hx _ _ hbx => ?_⟩
  let R := microScale (4 * Real.pi ^ 2) 2 N
  have hR : 4 * (b + 2 * T + 3) < R := hN₀ N hN
  have hR_pos : 0 < R := lt_trans (by positivity) hR
  refine ⟨LinearIsometryEquiv.refl ℝ (Euc 2), fun y hy _ _ hby => ?_⟩
  obtain ⟨wz, _, rfl⟩ := exists_cliffordMap_eq hz
  let Δx := cliffordInvExp (cliffordMap wz) x
  let Δy := cliffordInvExp (cliffordMap wz) y
  have hx_eq : cliffordMap (wz + Δx) = x := cliffordMap_add_invExp hx
  have hy_eq : cliffordMap (wz + Δy) = y := cliffordMap_add_invExp hy
  have hΔx : ‖Δx‖ ≤ b / R := by
    rw [norm_smul, Real.norm_of_nonneg hR_pos.le] at hbx
    exact (le_div_iff₀' hR_pos).mpr hbx
  have hΔy : ‖Δy‖ ≤ (b + 2 * T + 3) / R := by
    rw [norm_smul, Real.norm_of_nonneg hR_pos.le] at hby
    exact (le_div_iff₀' hR_pos).mpr hby
  have hdiff_lt : ‖Δy - Δx‖ < 1 := by
    calc ‖Δy - Δx‖ ≤ ‖Δy‖ + ‖Δx‖ := norm_sub_le _ _
      _ ≤ (b + 2 * T + 3) / R + b / R := add_le_add hΔy hΔx
      _ = (2 * b + 2 * T + 3) / R := by ring
      _ < 1 := (div_lt_one hR_pos).mpr (by linarith)
  have hc0 : |(wz + Δy) 0 - (wz + Δx) 0| < Real.pi := by
    have h1 : |(Δy - Δx) 0| < 1 :=
      lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (Δy - Δx) 0) hdiff_lt
    have hrew : (wz + Δy) 0 - (wz + Δx) 0 = (Δy - Δx) 0 := by simp [PiLp.add_apply, PiLp.sub_apply]
    rw [hrew]; linarith [Real.pi_gt_three]
  have hc1 : |(wz + Δy) 1 - (wz + Δx) 1| < Real.pi := by
    have h1 : |(Δy - Δx) 1| < 1 :=
      lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (Δy - Δx) 1) hdiff_lt
    have hrew : (wz + Δy) 1 - (wz + Δx) 1 = (Δy - Δx) 1 := by simp [PiLp.add_apply, PiLp.sub_apply]
    rw [hrew]; linarith [Real.pi_gt_three]
  have hinv_xy : cliffordInvExp x y = Δy - Δx := by
    rw [← hx_eq, ← hy_eq, cliffordInvExp_cliffordMap_eq_sub hc0 hc1]
    abel
  refine ⟨ENNReal.ofReal_ne_top, ?_, ?_⟩
  · unfold cliffordGeodDist
    rw [ENNReal.toReal_ofReal (norm_nonneg _), hinv_xy]
    exact hdiff_lt
  · rw [hinv_xy]
    change ‖R • (Δy - Δx) - (R • Δy - R • Δx)‖ ≤ 1 / R
    rw [smul_sub, sub_self, norm_zero]
    exact div_nonneg zero_le_one hR_pos.le

/-- Genuine `HomogeneousManifold 2 4` instance: the flat Clifford torus `T^2 = S^1 × S^1 ⊂ ℝ^4`
of surface area `4 π^2`. -/
noncomputable def cliffordTorus : HomogeneousManifold 2 4 where
  carrier := cliffordCarrier
  isCompact := isCompact_cliffordCarrier
  nonempty := ⟨cliffordBase, cliffordBase_mem⟩
  volMeasure := cliffordVolMeasure
  isFiniteMeasure := cliffordVolMeasure_isFinite
  vol_compl_zero := cliffordVolMeasure_compl
  vol := 4 * Real.pi ^ 2
  vol_pos := by positivity
  vol_eq := cliffordVolMeasure_carrier
  extrinsic_homog := by
    intro x hx y hy
    obtain ⟨wx, _, rfl⟩ := exists_cliffordMap_eq hx
    obtain ⟨wy, _, rfl⟩ := exists_cliffordMap_eq hy
    let T := cliffordRot (wy 0 - wx 0) (wy 1 - wx 1)
    refine ⟨T.toIsometryEquiv, cliffordRot_image_carrier _ _, ?_, cliffordRot_map_volMeasure _ _⟩
    change cliffordRot (wy 0 - wx 0) (wy 1 - wx 1) (cliffordMap wx) = cliffordMap wy
    rw [cliffordRot_cliffordMap]
    congr 1; ext i
    obtain ⟨e0, e1⟩ := euc2ToProd_symm_apply (wx 0 + (wy 0 - wx 0), wx 1 + (wy 1 - wx 1))
    fin_cases i
    · change (euc2ToProd.symm _) 0 = wy 0; rw [e0]; ring
    · change (euc2ToProd.symm _) 1 = wy 1; rw [e1]; ring
  geodDist := cliffordGeodDist
  geodDist_self := by
    intro x hx
    unfold cliffordGeodDist cliffordInvExp
    rw [s1Diff_self hx.1, s1Diff_self hx.2]
    have h0 : euc2ToProd.symm ((0 : ℝ), (0 : ℝ)) = 0 := by
      ext i; obtain ⟨e0, e1⟩ := euc2ToProd_symm_apply ((0 : ℝ), (0 : ℝ))
      fin_cases i
      · change (euc2ToProd.symm (0, 0)) 0 = 0; exact e0
      · change (euc2ToProd.symm (0, 0)) 1 = 0; exact e1
    rw [h0, norm_zero, ENNReal.ofReal_zero]
  geodDist_symm := by
    intro x hx y hy
    unfold cliffordGeodDist
    congr 1
    have hsq : ‖cliffordInvExp x y‖ ^ 2 = ‖cliffordInvExp y x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
      obtain ⟨a0, a1⟩ := euc2ToProd_symm_apply (s1Diff (x 0) (x 1) (y 0) (y 1), s1Diff (x 2) (x 3) (y 2) (y 3))
      obtain ⟨b0, b1⟩ := euc2ToProd_symm_apply (s1Diff (y 0) (y 1) (x 0) (x 1), s1Diff (y 2) (y 3) (x 2) (x 3))
      simp only [Real.norm_eq_abs, cliffordInvExp, a0, a1, b0, b1,
        s1Diff_abs_symm hx.1 hy.1, s1Diff_abs_symm hx.2 hy.2]
    nlinarith [norm_nonneg (cliffordInvExp x y), norm_nonneg (cliffordInvExp y x)]
  geodDist_triangle := by
    intro x hx y hy z hz
    unfold cliffordGeodDist
    rw [← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    obtain ⟨a0, a1⟩ := euc2ToProd_symm_apply (s1Diff (x 0) (x 1) (z 0) (z 1), s1Diff (x 2) (x 3) (z 2) (z 3))
    obtain ⟨b0, b1⟩ := euc2ToProd_symm_apply (s1Diff (x 0) (x 1) (y 0) (y 1), s1Diff (x 2) (x 3) (y 2) (y 3))
    obtain ⟨c0, c1⟩ := euc2ToProd_symm_apply (s1Diff (y 0) (y 1) (z 0) (z 1), s1Diff (y 2) (y 3) (z 2) (z 3))
    let u : Euc 2 := euc2ToProd.symm (|s1Diff (x 0) (x 1) (y 0) (y 1)|, |s1Diff (x 2) (x 3) (y 2) (y 3)|)
    let v : Euc 2 := euc2ToProd.symm (|s1Diff (y 0) (y 1) (z 0) (z 1)|, |s1Diff (y 2) (y 3) (z 2) (z 3)|)
    obtain ⟨u0, u1⟩ := euc2ToProd_symm_apply (|s1Diff (x 0) (x 1) (y 0) (y 1)|, |s1Diff (x 2) (x 3) (y 2) (y 3)|)
    obtain ⟨v0, v1⟩ := euc2ToProd_symm_apply (|s1Diff (y 0) (y 1) (z 0) (z 1)|, |s1Diff (y 2) (y 3) (z 2) (z 3)|)
    have hu_norm : ‖u‖ = ‖cliffordInvExp x y‖ := by
      have hsq : ‖u‖ ^ 2 = ‖cliffordInvExp x y‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
        simp only [Real.norm_eq_abs, u, cliffordInvExp, u0, u1, b0, b1, abs_abs]
      nlinarith [norm_nonneg u, norm_nonneg (cliffordInvExp x y)]
    have hv_norm : ‖v‖ = ‖cliffordInvExp y z‖ := by
      have hsq : ‖v‖ ^ 2 = ‖cliffordInvExp y z‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
        simp only [Real.norm_eq_abs, v, cliffordInvExp, v0, v1, c0, c1, abs_abs]
      nlinarith [norm_nonneg v, norm_nonneg (cliffordInvExp y z)]
    have hle_uv : ‖cliffordInvExp x z‖ ≤ ‖u + v‖ := by
      have hsq : ‖cliffordInvExp x z‖ ^ 2 ≤ ‖u + v‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
        simp only [Real.norm_eq_abs, PiLp.add_apply, cliffordInvExp, u, v, a0, a1, u0, u1, v0, v1]
        have h1 := s1Diff_triangle hx.1 hy.1 hz.1
        have h2 := s1Diff_triangle hx.2 hy.2 hz.2
        have hnn1 : 0 ≤ |s1Diff (x 0) (x 1) (y 0) (y 1)| + |s1Diff (y 0) (y 1) (z 0) (z 1)| := by positivity
        have hnn2 : 0 ≤ |s1Diff (x 2) (x 3) (y 2) (y 3)| + |s1Diff (y 2) (y 3) (z 2) (z 3)| := by positivity
        rw [abs_of_nonneg hnn1, abs_of_nonneg hnn2]
        nlinarith [abs_nonneg (s1Diff (x 0) (x 1) (z 0) (z 1)), abs_nonneg (s1Diff (x 2) (x 3) (z 2) (z 3))]
      nlinarith [norm_nonneg (cliffordInvExp x z), norm_nonneg (u + v)]
    calc ‖cliffordInvExp x z‖ ≤ ‖u + v‖ := hle_uv
      _ ≤ ‖u‖ + ‖v‖ := norm_add_le u v
      _ = ‖cliffordInvExp x y‖ + ‖cliffordInvExp y z‖ := by rw [hu_norm, hv_norm]
  norm_le_geodDist := by
    intro x hx y hy _
    unfold cliffordGeodDist
    rw [ENNReal.toReal_ofReal (norm_nonneg _)]
    exact cliffordInvExp_norm_ge_chord hx hy
  ahlforsUpperConst := 4 * Real.pi ^ 3
  ahlforsLowerConst := Real.pi
  ahlforsRadius := 1
  ahlforsUpperConst_pos := by positivity
  ahlforsLowerConst_pos := Real.pi_pos
  ahlforsRadius_pos := zero_lt_one
  ahlfors_upper := by
    intro z r hr
    by_cases hr1 : 1 ≤ r
    · have hle : (cliffordVolMeasure (cliffordCarrier ∩ Metric.ball z r)).toReal ≤
          (cliffordVolMeasure cliffordCarrier).toReal :=
        ENNReal.toReal_mono (by rw [cliffordVolMeasure_carrier]; exact ENNReal.ofReal_ne_top)
          (measure_mono Set.inter_subset_left)
      rw [cliffordVolMeasure_carrier, ENNReal.toReal_ofReal (by positivity)] at hle
      have h1 : 4 * Real.pi ^ 2 ≤ 4 * Real.pi ^ 3 := by nlinarith [Real.pi_gt_three, sq_nonneg Real.pi]
      have hr2 : 1 ≤ r ^ 2 := by nlinarith
      nlinarith [sq_nonneg Real.pi]
    · push Not at hr1
      by_cases hne : (cliffordCarrier ∩ Metric.ball z r).Nonempty
      · obtain ⟨x₀, hx₀_car, hx₀_ball⟩ := hne
        obtain ⟨w₀, _, rfl⟩ := exists_cliffordMap_eq hx₀_car
        have hsub : cliffordCarrier ∩ Metric.ball z r ⊆
            cliffordMap '' Metric.ball w₀ (Real.pi * r) := by
          intro y ⟨hy_car, hy_ball⟩
          have hdist : ‖cliffordMap w₀ - y‖ < 2 * r := by
            have d1 : ‖cliffordMap w₀ - z‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hx₀_ball
            have d2 : ‖y - z‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hy_ball
            have htri : ‖cliffordMap w₀ - y‖ ≤ ‖cliffordMap w₀ - z‖ + ‖y - z‖ := by
              have : cliffordMap w₀ - y = (cliffordMap w₀ - z) - (y - z) := by abel
              rw [this]; exact norm_sub_le _ _
            linarith
          have hinv : ‖cliffordInvExp (cliffordMap w₀) y‖ < Real.pi * r := by
            have h1 := cliffordInvExp_norm_le_pi_div_two_mul_chord (cliffordMap_mem w₀) hy_car
            nlinarith [Real.pi_pos]
          refine ⟨w₀ + cliffordInvExp (cliffordMap w₀) y, ?_, cliffordMap_add_invExp hy_car⟩
          simpa [Metric.mem_ball, dist_eq_norm] using hinv
        let a0 : Euc 2 := w₀ - euc2ToProd.symm (Real.pi, Real.pi)
        have hball_sub : Metric.ball w₀ (Real.pi * r) ⊆
            { w : Euc 2 | ∀ s : Fin 2, a0 s ≤ w s ∧ w s < a0 s + 2 * Real.pi } := by
          intro w hw s
          have hdist : ‖w - w₀‖ < Real.pi * r := by simpa [Metric.mem_ball, dist_eq_norm] using hw
          have hc0 : |w 0 - w₀ 0| < Real.pi * r :=
            lt_of_le_of_lt (by simpa [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (w - w₀) 0) hdist
          have hc1 : |w 1 - w₀ 1| < Real.pi * r :=
            lt_of_le_of_lt (by simpa [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (w - w₀) 1) hdist
          obtain ⟨e0, e1⟩ := euc2ToProd_symm_apply (Real.pi, Real.pi)
          have hpir : Real.pi * r < Real.pi := by nlinarith [Real.pi_pos]
          fin_cases s
          · change w₀ 0 - (euc2ToProd.symm (Real.pi, Real.pi)) 0 ≤ w 0 ∧
              w 0 < w₀ 0 - (euc2ToProd.symm (Real.pi, Real.pi)) 0 + 2 * Real.pi
            rw [e0]; exact ⟨by linarith [(abs_lt.mp hc0).1], by linarith [(abs_lt.mp hc0).2]⟩
          · change w₀ 1 - (euc2ToProd.symm (Real.pi, Real.pi)) 1 ≤ w 1 ∧
              w 1 < w₀ 1 - (euc2ToProd.symm (Real.pi, Real.pi)) 1 + 2 * Real.pi
            rw [e1]; exact ⟨by linarith [(abs_lt.mp hc1).1], by linarith [(abs_lt.mp hc1).2]⟩
        have hmeas_le : cliffordVolMeasure (cliffordCarrier ∩ Metric.ball z r) ≤
            ENNReal.ofReal (Real.pi * (Real.pi * r) ^ 2) := by
          calc cliffordVolMeasure (cliffordCarrier ∩ Metric.ball z r)
              ≤ cliffordVolMeasure (cliffordMap '' Metric.ball w₀ (Real.pi * r)) := measure_mono hsub
            _ = volume (Metric.ball w₀ (Real.pi * r)) :=
                cliffordVolMeasure_image_eq_volume Metric.isOpen_ball.measurableSet hball_sub
            _ = ENNReal.ofReal (Real.pi * (Real.pi * r) ^ 2) :=
                volume_ball_euc2 w₀ (by positivity)
        have htoReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmeas_le
        rw [ENNReal.toReal_ofReal (by positivity)] at htoReal
        have hrew : Real.pi * (Real.pi * r) ^ 2 = Real.pi ^ 3 * r ^ 2 := by ring
        nlinarith [pow_nonneg Real.pi_pos.le 3, sq_nonneg r]
      · rw [Set.not_nonempty_iff_eq_empty.mp hne, measure_empty, ENNReal.toReal_zero]
        positivity
  ahlfors_lower := by
    intro x hx r hr hr1
    obtain ⟨w₀, _, rfl⟩ := exists_cliffordMap_eq hx
    have hsub : cliffordMap '' Metric.ball w₀ r ⊆ cliffordCarrier ∩ Metric.ball (cliffordMap w₀) r := by
      rintro _ ⟨w, hw, rfl⟩
      refine ⟨cliffordMap_mem w, ?_⟩
      have hdist : ‖w - w₀‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hw
      have hsq : ‖cliffordMap w - cliffordMap w₀‖ ^ 2 ≤ ‖w - w₀‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]
        simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
        obtain ⟨a0, a1, a2, a3⟩ := cliffordMap_apply w
        obtain ⟨b0, b1, b2, b3⟩ := cliffordMap_apply w₀
        rw [a0, a1, a2, a3, b0, b1, b2, b3]
        linarith [chord_circle_le_abs (w 0) (w₀ 0), chord_circle_le_abs (w 1) (w₀ 1)]
      have hle : ‖cliffordMap w - cliffordMap w₀‖ ≤ ‖w - w₀‖ := by
        nlinarith [norm_nonneg (cliffordMap w - cliffordMap w₀), norm_nonneg (w - w₀)]
      simpa [Metric.mem_ball, dist_eq_norm] using lt_of_le_of_lt hle hdist
    let a0 : Euc 2 := w₀ - euc2ToProd.symm (1, 1)
    have hball_sub : Metric.ball w₀ r ⊆
        { w : Euc 2 | ∀ s : Fin 2, a0 s ≤ w s ∧ w s < a0 s + 2 * Real.pi } := by
      intro w hw s
      have hdist : ‖w - w₀‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hw
      have hc0 : |w 0 - w₀ 0| < r :=
        lt_of_le_of_lt (by simpa [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (w - w₀) 0) hdist
      have hc1 : |w 1 - w₀ 1| < r :=
        lt_of_le_of_lt (by simpa [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (w - w₀) 1) hdist
      obtain ⟨e0, e1⟩ := euc2ToProd_symm_apply ((1 : ℝ), (1 : ℝ))
      have hpi := Real.pi_gt_three
      fin_cases s
      · change w₀ 0 - (euc2ToProd.symm (1, 1)) 0 ≤ w 0 ∧
          w 0 < w₀ 0 - (euc2ToProd.symm (1, 1)) 0 + 2 * Real.pi
        rw [e0]; exact ⟨by linarith [(abs_lt.mp hc0).1], by linarith [(abs_lt.mp hc0).2]⟩
      · change w₀ 1 - (euc2ToProd.symm (1, 1)) 1 ≤ w 1 ∧
          w 1 < w₀ 1 - (euc2ToProd.symm (1, 1)) 1 + 2 * Real.pi
        rw [e1]; exact ⟨by linarith [(abs_lt.mp hc1).1], by linarith [(abs_lt.mp hc1).2]⟩
    have hmeas_ge : ENNReal.ofReal (Real.pi * r ^ 2) ≤
        cliffordVolMeasure (cliffordCarrier ∩ Metric.ball (cliffordMap w₀) r) := by
      rw [← volume_ball_euc2 w₀ hr.le, ← cliffordVolMeasure_image_eq_volume Metric.isOpen_ball.measurableSet hball_sub]
      exact measure_mono hsub
    have hfin : cliffordVolMeasure (cliffordCarrier ∩ Metric.ball (cliffordMap w₀) r) ≠ ⊤ :=
      ne_top_of_le_ne_top (by rw [cliffordVolMeasure_carrier]; exact ENNReal.ofReal_ne_top)
        (measure_mono Set.inter_subset_left)
    have htoReal := ENNReal.toReal_mono hfin hmeas_ge
    rwa [ENNReal.toReal_ofReal (by positivity)] at htoReal
  basePoint := cliffordBase
  basePoint_mem := cliffordBase_mem
  graphRadius := 1 / 2
  graphExtSep := 1 / 2
  graphConst := 4
  graphRadius_pos := by norm_num
  graphExtSep_pos := by norm_num
  graphConst_pos := by norm_num
  graphMap := cliffordGraphMap
  graphHeightSq := cliffordGraphHeightSq
  graphJac := cliffordGraphJac
  graphMap_mem := by
    intro v hv
    have hn : ‖v‖ < 1 / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hv
    have hsq : v 0 ^ 2 + v 1 ^ 2 < 1 / 4 := by
      have := EuclideanSpace.norm_sq_eq v
      rw [Fin.sum_univ_two] at this; simp only [Real.norm_eq_abs, sq_abs] at this
      nlinarith [norm_nonneg v]
    have h0 : 0 ≤ 1 - v 0 ^ 2 := by nlinarith [sq_nonneg (v 1)]
    have h1 : 0 ≤ 1 - v 1 ^ 2 := by nlinarith [sq_nonneg (v 0)]
    simp only [cliffordCarrier, Set.mem_ofPred_eq, cliffordGraphMap]
    exact ⟨by simp [Real.sq_sqrt h0], by simp [Real.sq_sqrt h1]⟩
  graphMap_dist_sq := by
    intro v _
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, cliffordBase, cliffordMap, cliffordGraphMap,
      cliffordGraphHeightSq, PiLp.zero_apply, Real.cos_zero, Real.sin_zero]
    change (1 - Real.sqrt (1 - v 0 ^ 2)) ^ 2 + (0 - v 0) ^ 2 + (1 - Real.sqrt (1 - v 1 ^ 2)) ^ 2 +
        (0 - v 1) ^ 2 = v 0 ^ 2 + v 1 ^ 2 + ((1 - Real.sqrt (1 - v 0 ^ 2)) ^ 2 + (1 - Real.sqrt (1 - v 1 ^ 2)) ^ 2)
    ring
  graphHeightSq_nonneg := fun v _ => by unfold cliffordGraphHeightSq; positivity
  graphHeightSq_bound := by
    intro v hv
    have hn : ‖v‖ < 1 / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hv
    have hsq : v 0 ^ 2 + v 1 ^ 2 < 1 / 4 := by
      have := EuclideanSpace.norm_sq_eq v
      rw [Fin.sum_univ_two] at this; simp only [Real.norm_eq_abs, sq_abs] at this
      nlinarith [norm_nonneg v]
    have h1d : ∀ t : ℝ, t ^ 2 < 1 / 4 → (1 - Real.sqrt (1 - t ^ 2)) ^ 2 ≤ t ^ 4 := by
      intro t ht
      have hnn : 0 ≤ 1 - t ^ 2 := by linarith
      have hrt : 0 ≤ Real.sqrt (1 - t ^ 2) := Real.sqrt_nonneg _
      have hle1 : Real.sqrt (1 - t ^ 2) ≤ 1 := by
        rw [Real.sqrt_le_one]; nlinarith [sq_nonneg t]
      have hdiff : 1 - Real.sqrt (1 - t ^ 2) ≤ t ^ 2 := by
        have hmul : (1 - Real.sqrt (1 - t ^ 2)) * (1 + Real.sqrt (1 - t ^ 2)) = t ^ 2 := by
          have := Real.sq_sqrt hnn; nlinarith
        nlinarith
      nlinarith [sq_nonneg t]
    have hnv : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
    have hnv4 : ‖v‖ ^ 4 = (v 0 ^ 2 + v 1 ^ 2) ^ 2 := by
      calc ‖v‖ ^ 4 = (‖v‖ ^ 2) ^ 2 := by ring
        _ = (v 0 ^ 2 + v 1 ^ 2) ^ 2 := by rw [hnv]
    unfold cliffordGraphHeightSq
    have h0 := h1d (v 0) (by nlinarith [sq_nonneg (v 1)])
    have h1 := h1d (v 1) (by nlinarith [sq_nonneg (v 0)])
    nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), hnv4]
  graphJac_nonneg := fun v _ => by unfold cliffordGraphJac; positivity
  graphJac_bound := by
    intro v hv
    have hn : ‖v‖ < 1 / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hv
    have hnv : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
    have hsq : v 0 ^ 2 + v 1 ^ 2 < 1 / 4 := by nlinarith [norm_nonneg v]
    have h0 : 3 / 4 ≤ 1 - v 0 ^ 2 := by nlinarith [sq_nonneg (v 1)]
    have h1 : 3 / 4 ≤ 1 - v 1 ^ 2 := by nlinarith [sq_nonneg (v 0)]
    let P : ℝ := Real.sqrt (1 - v 0 ^ 2) * Real.sqrt (1 - v 1 ^ 2)
    have hP_pos : 0 < P := mul_pos (Real.sqrt_pos.mpr (by linarith)) (Real.sqrt_pos.mpr (by linarith))
    have hP_le1 : P ≤ 1 := by
      have s0 : Real.sqrt (1 - v 0 ^ 2) ≤ 1 := Real.sqrt_le_one.mpr (by nlinarith [sq_nonneg (v 0)])
      have s1 : Real.sqrt (1 - v 1 ^ 2) ≤ 1 := Real.sqrt_le_one.mpr (by nlinarith [sq_nonneg (v 1)])
      nlinarith [Real.sqrt_nonneg (1 - v 0 ^ 2), Real.sqrt_nonneg (1 - v 1 ^ 2)]
    have hP_sq : P ^ 2 = (1 - v 0 ^ 2) * (1 - v 1 ^ 2) := by
      dsimp [P]; rw [mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]
    have hP_ge : 1 / 2 ≤ P := by
      have : (1 / 2 : ℝ) ^ 2 ≤ P ^ 2 := by rw [hP_sq]; nlinarith
      nlinarith
    have h1subP : 1 - P ≤ ‖v‖ ^ 2 := by
      have hmul : (1 - P) * (1 + P) = 1 - P ^ 2 := by ring
      have h1subP2 : 1 - P ^ 2 ≤ v 0 ^ 2 + v 1 ^ 2 := by rw [hP_sq]; nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
      nlinarith
    have hge0 : 0 ≤ cliffordGraphJac v - 1 := by
      change 0 ≤ 1 / P - 1
      rw [sub_nonneg, le_div_iff₀ hP_pos]; linarith
    rw [abs_of_nonneg hge0]
    change 1 / P - 1 ≤ 4 * ‖v‖ ^ 2
    rw [div_sub_one hP_pos.ne', div_le_iff₀ hP_pos]
    nlinarith [sq_nonneg ‖v‖]
  graphExt_sep := cliffordGraphExt_sep
  graph_change_of_vars := cliffordGraph_change_of_vars
  atlas := cliffordAtlas
  shortChordRadius := 1 / 2
  chordGeodConst := 2
  injRadius := 1
  shortChordRadius_pos := by norm_num
  chordGeodConst_pos := by norm_num
  injRadius_pos := zero_lt_one
  invExp := cliffordInvExp
  tanProj := cliffordTanProj
  chord_to_geod := by
    intro x hx y hy hshort
    refine ⟨ENNReal.ofReal_ne_top, ?_⟩
    unfold cliffordGeodDist
    rw [ENNReal.toReal_ofReal (norm_nonneg _)]
    exact cliffordInvExp_chord_refine hx hy hshort
  invExp_norm := by
    intro x _ y _ _ _
    unfold cliffordGeodDist
    rw [ENNReal.toReal_ofReal (norm_nonneg _)]
  invExp_tanProj := by
    intro x hx y hy _ _
    exact cliffordInvExp_tanProj_bound hx hy
  invExp_self := by
    intro x hx
    unfold cliffordInvExp
    rw [s1Diff_self hx.1, s1Diff_self hx.2]
    ext i; obtain ⟨e0, e1⟩ := euc2ToProd_symm_apply ((0 : ℝ), (0 : ℝ))
    fin_cases i
    · change (euc2ToProd.symm (0, 0)) 0 = 0; exact e0
    · change (euc2ToProd.symm (0, 0)) 1 = 0; exact e1
  invExp_injOn := cliffordInvExp_injOn
  invExp_measurable := fun x _ => measurable_cliffordInvExp x
  geodDist_measurable := fun x _ =>
    ENNReal.continuous_ofReal.measurable.comp (continuous_norm.measurable.comp (measurable_cliffordInvExp x))
  normal_coord_radial_avg := clifford_normal_coord_radial_avg
  normal_coord_shift_invariance := clifford_normal_coord_shift_invariance
  normal_coord_recenter := clifford_normal_coord_recenter

/-! ### Part 3: Concrete lattice (`A_2`, `E_8`) and `S^2` geometry witnesses -/

lemma triangularLattice_even_integral (n : Fin 2 → ℤ) :
    ∃ k : ℤ, ‖evenScale 2 • triangularLattice.point n‖ ^ 2 = 2 * (k : ℝ) := by
  refine ⟨n 0 ^ 2 + n 0 * n 1 + n 1 ^ 2, ?_⟩
  have hsqrt3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h2_pos : (0 : ℝ) ≤ 2 / Real.sqrt 3 := by positivity
  have hscale : (evenScale 2) ^ 2 = Real.sqrt 3 := by
    unfold evenScale
    simp only [↓reduceIte]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num [Real.sqrt_eq_rpow]
  have hhex_sq : hexMinDist ^ 2 = 2 / Real.sqrt 3 := Real.sq_sqrt h2_pos
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hscale, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  have hp0 : (triangularLattice.point n) 0 = hexMinDist * (n 0 : ℝ) + hexMinDist / 2 * (n 1 : ℝ) := by
    simp [UnitLattice.point, triangularLattice, triangularBasis, dotProduct, Fin.sum_univ_two]
  have hp1 : (triangularLattice.point n) 1 = hexMinDist * Real.sqrt 3 / 2 * (n 1 : ℝ) := by
    simp [UnitLattice.point, triangularLattice, triangularBasis, dotProduct, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs, hp0, hp1]
  have hsqrt3_sq : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hcalc : (hexMinDist * (n 0 : ℝ) + hexMinDist / 2 * (n 1 : ℝ)) ^ 2 +
      (hexMinDist * Real.sqrt 3 / 2 * (n 1 : ℝ)) ^ 2 =
      hexMinDist ^ 2 * ((n 0 : ℝ) ^ 2 + (n 0 : ℝ) * (n 1 : ℝ) + (n 1 : ℝ) ^ 2) := by
    have : (hexMinDist * (n 0 : ℝ) + hexMinDist / 2 * (n 1 : ℝ)) ^ 2 +
        (hexMinDist * Real.sqrt 3 / 2 * (n 1 : ℝ)) ^ 2 =
        hexMinDist ^ 2 * ((n 0 : ℝ) ^ 2 + (n 0 : ℝ) * (n 1 : ℝ) + (1 / 4 + (Real.sqrt 3) ^ 2 / 4) * (n 1 : ℝ) ^ 2) := by
      ring
    rw [this, hsqrt3_sq]; ring
  rw [hcalc, hhex_sq]
  push_cast
  field_simp [hsqrt3_pos.ne']

lemma triangularLattice_shortest_witness :
    ‖triangularLattice.point ![1, 0]‖ = hexMinDist := by
  have hsq : ‖triangularLattice.point ![1, 0]‖ ^ 2 = hexMinDist ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    have hp0 : (triangularLattice.point ![1, 0]) 0 = hexMinDist := by
      simp [UnitLattice.point, triangularLattice, triangularBasis, dotProduct, Fin.sum_univ_two]
    have hp1 : (triangularLattice.point ![1, 0]) 1 = 0 := by
      simp [UnitLattice.point, triangularLattice, triangularBasis, dotProduct, Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs, hp0, hp1]
  have hhex_nn : 0 ≤ hexMinDist := Real.sqrt_nonneg _
  nlinarith [norm_nonneg (triangularLattice.point ![1, 0]), hhex_nn]

lemma e8Lattice_point_coords (n : Fin 8 → ℤ) :
    (e8Lattice.point n) 0 = 2 * (n 0 : ℝ) - (n 1 : ℝ) + (1 / 2 : ℝ) * (n 7 : ℝ) ∧
    (e8Lattice.point n) 1 = (n 1 : ℝ) - (n 2 : ℝ) + (1 / 2 : ℝ) * (n 7 : ℝ) ∧
    (e8Lattice.point n) 2 = (n 2 : ℝ) - (n 3 : ℝ) + (1 / 2 : ℝ) * (n 7 : ℝ) ∧
    (e8Lattice.point n) 3 = (n 3 : ℝ) - (n 4 : ℝ) + (1 / 2 : ℝ) * (n 7 : ℝ) ∧
    (e8Lattice.point n) 4 = (n 4 : ℝ) - (n 5 : ℝ) + (1 / 2 : ℝ) * (n 7 : ℝ) ∧
    (e8Lattice.point n) 5 = (n 5 : ℝ) - (n 6 : ℝ) + (1 / 2 : ℝ) * (n 7 : ℝ) ∧
    (e8Lattice.point n) 6 = (n 6 : ℝ) + (1 / 2 : ℝ) * (n 7 : ℝ) ∧
    (e8Lattice.point n) 7 = (1 / 2 : ℝ) * (n 7 : ℝ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (simp [UnitLattice.point, e8Lattice, e8Basis, Matrix.mulVec, dotProduct, Fin.sum_univ_eight]; try ring)

lemma e8Lattice_even_integral (n : Fin 8 → ℤ) :
    ∃ k : ℤ, ‖e8Lattice.point n‖ ^ 2 = 2 * (k : ℝ) := by
  refine ⟨2 * n 0 ^ 2 - 2 * n 0 * n 1 + n 1 ^ 2 - n 1 * n 2 + n 2 ^ 2 - n 2 * n 3 +
    n 3 ^ 2 - n 3 * n 4 + n 4 ^ 2 - n 4 * n 5 + n 5 ^ 2 - n 5 * n 6 + n 6 ^ 2 +
    n 0 * n 7 + n 7 ^ 2, ?_⟩
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7⟩ := e8Lattice_point_coords n
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_eight]
  simp only [Real.norm_eq_abs, sq_abs, c0, c1, c2, c3, c4, c5, c6, c7]
  push_cast
  ring

lemma e8Lattice_root_witness :
    ‖e8Lattice.point ![0, 0, 0, 0, 0, 0, 1, 0]‖ ^ 2 = 2 := by
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7⟩ := e8Lattice_point_coords ![0, 0, 0, 0, 0, 0, 1, 0]
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_eight]
  simp only [Real.norm_eq_abs, sq_abs, c0, c1, c2, c3, c4, c5, c6, c7]
  norm_num

lemma stolarskyKappa_two : stolarskyKappa 2 = 1 / 4 := by
  unfold stolarskyKappa
  have h32 : (((2 : ℕ) : ℝ) + 1) / 2 = 1 / 2 + 1 := by norm_num
  have h22 : ((2 : ℕ) : ℝ) / 2 = 1 := by norm_num
  rw [h32, h22, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq, Real.Gamma_one]
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  push_cast
  field_simp [hpi]
  ring

/-! ### Main Non-Vacuity Theorem -/

/-- Non-vacuity witnesses (`A_2`, `E_8`, genuine `HomogeneousManifold 2 4` flat Clifford torus
`T^2 ⊂ ℝ^4`, and `S^2` geometry), 100% unconditional with zero external hypotheses. -/
theorem nv_lattice_and_manifold_witnesses :
    (IsMagicLattice 2 triangularLattice ∧
      (∀ n : Fin 2 → ℤ, ∃ k : ℤ, ‖evenScale 2 • triangularLattice.point n‖ ^ 2 = 2 * (k : ℝ)) ∧
      ‖triangularLattice.point ![1, 0]‖ = hexMinDist) ∧
    (IsMagicLattice 8 e8Lattice ∧
      (∀ n : Fin 8 → ℤ, ∃ k : ℤ, ‖e8Lattice.point n‖ ^ 2 = 2 * (k : ℝ)) ∧
      ‖e8Lattice.point ![0, 0, 0, 0, 0, 0, 1, 0]‖ ^ 2 = 2) ∧
    (∃ M : HomogeneousManifold 2 4,
      M.vol = 4 * Real.pi ^ 2 ∧
      M.carrier = { x : Euc 4 | x 0 ^ 2 + x 1 ^ 2 = 1 ∧ x 2 ^ 2 + x 3 ^ 2 = 1 }) ∧
    (IsCompact (unitSphere 2) ∧ (unitSphere 2).Nonempty ∧
      unitBallVol 2 = Real.pi ∧
      stolarskyKappa 2 = 1 / 4) := by
  refine ⟨⟨rfl, triangularLattice_even_integral, triangularLattice_shortest_witness⟩,
    ⟨rfl, e8Lattice_even_integral, e8Lattice_root_witness⟩,
    ⟨cliffordTorus, rfl, rfl⟩,
    ⟨isCompact_sphere (0 : Euc 3) 1,
      ⟨(EuclideanSpace.equiv (Fin 3) ℝ).symm ![1, 0, 0], by
        simp [unitSphere, EuclideanSpace.norm_eq, Fin.sum_univ_three]⟩,
      ?_, stolarskyKappa_two⟩⟩
  unfold unitBallVol
  norm_num [Real.Gamma_two]

end SphericalCrystallization
