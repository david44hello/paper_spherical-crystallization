-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SphericalCrystallization.Core.Basic
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Orthogonal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # Orthonormal vectors close to almost orthonormal vectors -/

public section

namespace SphericalCrystallization

open scoped Topology ENNReal ContDiff
open MeasureTheory Filter

private theorem norm_bounds_of_sq {m : ℕ} {u : Euc m} (h : |‖u‖ ^ 2 - 1| ≤ 1 / 4) :
    1 / 2 ≤ ‖u‖ ∧ ‖u‖ ≤ 2 := by
  have h1 := abs_le.mp h
  have h2 := norm_nonneg u
  exact ⟨by nlinarith, by nlinarith⟩

private theorem norm_normalize_sub_le {m : ℕ} {u v : Euc m} (hu : 1 / 2 ≤ ‖u‖) (hv : 1 / 2 ≤ ‖v‖) :
    ‖‖u‖⁻¹ • u - ‖v‖⁻¹ • v‖ ≤ 4 * ‖u - v‖ := by
  have hu0 : 0 < ‖u‖ := by linarith
  have hv0 : 0 < ‖v‖ := by linarith
  have h1 : ‖u‖⁻¹ • u - ‖v‖⁻¹ • v = ‖u‖⁻¹ • ((u - v) + ((‖v‖ - ‖u‖) * ‖v‖⁻¹) • v) := by
    have h2 : ‖v‖⁻¹ = ‖u‖⁻¹ * (‖u‖ * ‖v‖⁻¹) := by field_simp
    have h3 : (‖v‖ - ‖u‖) * ‖v‖⁻¹ = 1 - ‖u‖ * ‖v‖⁻¹ := by field_simp
    rw [h3]
    conv_lhs => rw [h2]
    module
  have h4 : ‖((‖v‖ - ‖u‖) * ‖v‖⁻¹) • v‖ ≤ ‖u - v‖ := by
    rw [norm_smul, norm_mul, norm_inv, norm_norm, mul_assoc, inv_mul_cancel₀ hv0.ne', mul_one,
      Real.norm_eq_abs, norm_sub_rev u v]
    exact abs_norm_sub_norm_le _ _
  have h5 : ‖u‖⁻¹ ≤ 2 := by rw [inv_le_comm₀ hu0 two_pos]; linarith
  rw [h1, norm_smul, norm_inv, norm_norm]
  calc _ ≤ 2 * (‖u - v‖ + ‖u - v‖) := by
        gcongr
        exact (norm_add_le _ _).trans (by gcongr)
    _ = _ := by ring

private theorem norm_normalize_sub_self_le {m : ℕ} {u : Euc m} {η : ℝ} (hu : 1 / 2 ≤ ‖u‖)
    (h : |‖u‖ ^ 2 - 1| ≤ η) : ‖‖u‖⁻¹ • u - u‖ ≤ η := by
  have hu0 : 0 < ‖u‖ := by linarith
  have h1 : ‖u‖⁻¹ • u - u = ((1 - ‖u‖) * ‖u‖⁻¹) • u := by
    have h3 : (1 - ‖u‖) * ‖u‖⁻¹ = ‖u‖⁻¹ - 1 := by field_simp
    rw [h3]; module
  rw [h1, norm_smul, norm_mul, norm_inv, norm_norm, mul_assoc, inv_mul_cancel₀ hu0.ne', mul_one,
    Real.norm_eq_abs]
  refine le_trans ?_ h
  have h4 : ‖u‖ ^ 2 - 1 = -(1 - ‖u‖) * (1 + ‖u‖) := by ring
  rw [h4, abs_mul, abs_neg, abs_of_pos (by linarith : (0 : ℝ) < 1 + ‖u‖)]
  nlinarith [abs_nonneg (1 - ‖u‖)]

private theorem inner_reject {m : ℕ} {b : Euc m} (hb : ‖b‖ = 1) (u v : Euc m) :
    @inner ℝ _ _ (u - (@inner ℝ _ _ b u) • b) (v - (@inner ℝ _ _ b v) • b) =
      @inner ℝ _ _ u v - @inner ℝ _ _ b u * @inner ℝ _ _ b v := by
  rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_left, real_inner_smul_left,
    real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hb, real_inner_comm b u]
  ring

private theorem gram_step {g s t e η : ℝ} (hg : |g - e| ≤ η) (hs : |s| ≤ 2 * η) (ht : |t| ≤ 2 * η)
    (hη : η ≤ 1 / 4) : |g - s * t - e| ≤ 2 * η := by
  have hη0 : 0 ≤ η := (abs_nonneg _).trans hg
  have h1 : |s * t| ≤ 2 * η * (2 * η) := by
    rw [abs_mul]; exact mul_le_mul hs ht (abs_nonneg _) (by positivity)
  have h2 : g - s * t - e = (g - e) - s * t := by ring
  rw [h2]
  refine (abs_sub _ _).trans ?_
  nlinarith

private theorem norm_reject_sub_le {m : ℕ} {b c u v : Euc m} {β ε : ℝ} (hb : ‖b‖ = 1) (hc : ‖c‖ = 1)
    (hu : ‖u‖ ≤ 2) (hv : ‖v‖ ≤ 2) (hbc : ‖b - c‖ ≤ β) (huv : ‖u - v‖ ≤ ε) (hβ : 0 ≤ β) :
    ‖(u - (@inner ℝ _ _ b u) • b) - (v - (@inner ℝ _ _ c v) • c)‖ ≤ 2 * ε + 4 * β := by
  have h1 : (u - (@inner ℝ _ _ b u) • b) - (v - (@inner ℝ _ _ c v) • c) =
      (u - v) - ((@inner ℝ _ _ (b - c) u + @inner ℝ _ _ c (u - v)) • b +
        (@inner ℝ _ _ c v) • (b - c)) := by
    have h2 : @inner ℝ _ _ (b - c) u + @inner ℝ _ _ c (u - v) = @inner ℝ _ _ b u - @inner ℝ _ _ c v := by
      rw [inner_sub_left, inner_sub_right]; ring
    rw [h2]; module
  have h3 : |@inner ℝ _ _ (b - c) u| ≤ β * 2 :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul hbc hu (norm_nonneg _) hβ)
  have h4 : |@inner ℝ _ _ c (u - v)| ≤ ε := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [hc, one_mul]; exact huv
  have h5 : |@inner ℝ _ _ c v| ≤ 2 := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [hc, one_mul]; exact hv
  have h6 : ‖(@inner ℝ _ _ (b - c) u + @inner ℝ _ _ c (u - v)) • b‖ ≤ β * 2 + ε := by
    rw [norm_smul, hb, mul_one, Real.norm_eq_abs]
    exact (abs_add_le _ _).trans (add_le_add h3 h4)
  have h7 : ‖(@inner ℝ _ _ c v) • (b - c)‖ ≤ 2 * β := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul h5 hbc (norm_nonneg _) zero_le_two
  rw [h1]
  refine (norm_sub_le _ _).trans ?_
  have h8 := norm_add_le ((@inner ℝ _ _ (b - c) u + @inner ℝ _ _ c (u - v)) • b)
    ((@inner ℝ _ _ c v) • (b - c))
  linarith

/-- Vectors that are almost orthonormal can be made orthonormal by a small change in their span. If the
vectors depend on a parameter in a Lipschitz way, so do the new ones. -/
theorem exists_orthonormal_near (d m : ℕ) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ (S : Set (Euc m)) (a : Fin d → Euc m → Euc m) (L : ℝ), 0 ≤ L →
      (∀ x ∈ S, ∀ i j, |@inner ℝ _ _ (a i x) (a j x) - if i = j then 1 else 0| ≤ δ) →
      (∀ i, ∀ x ∈ S, ∀ y ∈ S, ‖a i x - a i y‖ ≤ L * ‖x - y‖) →
      ∃ b : Fin d → Euc m → Euc m, (∀ x ∈ S, Orthonormal ℝ fun i => b i x) ∧
        (∀ i, ∀ x ∈ S, b i x ∈ Submodule.span ℝ (Set.range fun j => a j x)) ∧
        (∀ i, ∀ x ∈ S, ∀ y ∈ S, ‖b i x - b i y‖ ≤ C * L * ‖x - y‖) ∧
        ∀ i, ∀ x ∈ S, ∀ η : ℝ, (∀ k l, |@inner ℝ _ _ (a k x) (a l x) - if k = l then 1 else 0| ≤ η) →
          ‖b i x - a i x‖ ≤ C * η := by
  induction d with
  | zero =>
    refine ⟨1, 1, one_pos, one_pos, fun S a L _ _ _ => ⟨a, fun x _ => ?_, fun i => i.elim0,
      fun i => i.elim0, fun i => i.elim0⟩⟩
    exact ⟨fun i => i.elim0, fun i => i.elim0⟩
  | succ d ih =>
    obtain ⟨C, δ, hC, hδ, ih⟩ := ih
    refine ⟨18 * C + 4, min (1 / 4) (δ / 2), by positivity, by positivity, fun S a L hL hg hl => ?_⟩
    have hg4 : ∀ x ∈ S, ∀ i j, |@inner ℝ _ _ (a i x) (a j x) - if i = j then 1 else 0| ≤ 1 / 4 :=
      fun x hx i j => (hg x hx i j).trans (min_le_left _ _)
    have hn : ∀ x ∈ S, ∀ i, 1 / 2 ≤ ‖a i x‖ ∧ ‖a i x‖ ≤ 2 := fun x hx i =>
      norm_bounds_of_sq (by simpa using hg4 x hx i i)
    set b₀ : Euc m → Euc m := fun x => ‖a 0 x‖⁻¹ • a 0 x with hb₀
    have hb₀n : ∀ x ∈ S, ‖b₀ x‖ = 1 := fun x hx => by
      have := (hn x hx 0).1
      rw [hb₀]; simp only
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (by linarith)]
    have hb₀l : ∀ x ∈ S, ∀ y ∈ S, ‖b₀ x - b₀ y‖ ≤ 4 * L * ‖x - y‖ := fun x hx y hy => by
      have h1 := norm_normalize_sub_le (hn x hx 0).1 (hn y hy 0).1
      have h2 := hl 0 x hx y hy
      calc _ ≤ 4 * ‖a 0 x - a 0 y‖ := h1
        _ ≤ 4 * (L * ‖x - y‖) := by gcongr
        _ = _ := by ring
    set a' : Fin d → Euc m → Euc m := fun i x =>
      a i.succ x - (@inner ℝ _ _ (b₀ x) (a i.succ x)) • b₀ x with ha'
    -- the Gram matrix of the new vectors
    have hc : ∀ x ∈ S, ∀ η : ℝ,
        (∀ k l, |@inner ℝ _ _ (a k x) (a l x) - if k = l then 1 else 0| ≤ η) → ∀ i : Fin d,
        |@inner ℝ _ _ (b₀ x) (a i.succ x)| ≤ 2 * η := fun x hx η h i => by
      have h1 := h 0 i.succ
      rw [if_neg (Fin.succ_ne_zero i).symm, sub_zero] at h1
      have h2 := (hn x hx 0).1
      rw [hb₀]; simp only
      rw [real_inner_smul_left, abs_mul, abs_inv, abs_norm]
      have h3 : ‖a 0 x‖⁻¹ ≤ 2 := by
        rw [inv_le_comm₀ (by linarith) two_pos]; linarith
      exact mul_le_mul h3 h1 (abs_nonneg _) zero_le_two
    have hgram : ∀ x ∈ S, ∀ η : ℝ, η ≤ 1 / 4 →
        (∀ k l, |@inner ℝ _ _ (a k x) (a l x) - if k = l then 1 else 0| ≤ η) → ∀ i j : Fin d,
        |@inner ℝ _ _ (a' i x) (a' j x) - if i = j then 1 else 0| ≤ 2 * η := fun x hx η hη h i j => by
      have h1 := h i.succ j.succ
      have h2 := hc x hx η h i
      have h3 := hc x hx η h j
      have h4 : @inner ℝ _ _ (a' i x) (a' j x) = @inner ℝ _ _ (a i.succ x) (a j.succ x) -
          @inner ℝ _ _ (b₀ x) (a i.succ x) * @inner ℝ _ _ (b₀ x) (a j.succ x) := by
        rw [ha']; exact inner_reject (hb₀n x hx) _ _
      simp only [Fin.succ_inj] at h1
      rw [h4]
      exact gram_step h1 h2 h3 hη
    have hlip : ∀ i, ∀ x ∈ S, ∀ y ∈ S, ‖a' i x - a' i y‖ ≤ (18 * L) * ‖x - y‖ := fun i x hx y hy => by
      have h1 := norm_reject_sub_le (hb₀n x hx) (hb₀n y hy) (hn x hx i.succ).2 (hn y hy i.succ).2
        (hb₀l x hx y hy) (hl i.succ x hx y hy) (by positivity)
      refine h1.trans (le_of_eq ?_)
      ring
    obtain ⟨b', hb'o, hb's, hb'l, hb'c⟩ := ih S a' (18 * L) (by positivity)
      (fun x hx i j => (hgram x hx _ (min_le_left _ _) (hg x hx) i j).trans
        (by linarith [min_le_right (1 / 4 : ℝ) (δ / 2)])) hlip
    have horth : ∀ x ∈ S, ∀ i, @inner ℝ _ _ (b₀ x) (b' i x) = 0 := fun x hx i => by
      have h1 : Submodule.span ℝ (Set.range fun j => a' j x) ≤ (ℝ ∙ b₀ x)ᗮ := by
        rw [Submodule.span_le]
        rintro _ ⟨j, rfl⟩
        rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_right, ha']
        simp only
        rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hb₀n x hx]
        ring
      exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp (h1 (hb's i x hx))
    have hspan₀ : ∀ x, b₀ x ∈ Submodule.span ℝ (Set.range fun j => a j x) := fun x =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
    refine ⟨Fin.cons b₀ b', fun x hx => ?_, fun i x hx => ?_, fun i x hx y hy => ?_,
      fun i x hx η h => ?_⟩
    · rw [orthonormal_iff_ite]
      intro i j
      refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
      · simp only [Fin.cons_zero, if_true]
        rw [real_inner_self_eq_norm_sq, hb₀n x hx, one_pow]
      · simp only [Fin.cons_zero, Fin.cons_succ]
        rw [horth x hx, if_neg (Fin.succ_ne_zero j).symm]
      · simp only [Fin.cons_zero, Fin.cons_succ]
        rw [real_inner_comm, horth x hx, if_neg (Fin.succ_ne_zero i)]
      · simp only [Fin.cons_succ, Fin.succ_inj]
        exact orthonormal_iff_ite.mp (hb'o x hx) i j
    · refine Fin.cases ?_ (fun i => ?_) i
      · simpa only [Fin.cons_zero] using hspan₀ x
      · simp only [Fin.cons_succ]
        refine (Submodule.span_le.mpr ?_) (hb's i x hx)
        rintro _ ⟨j, rfl⟩
        exact Submodule.sub_mem _ (Submodule.subset_span ⟨j.succ, rfl⟩)
          (Submodule.smul_mem _ _ (hspan₀ x))
    · have hxy := norm_nonneg (x - y)
      refine Fin.cases ?_ (fun i => ?_) i
      · simp only [Fin.cons_zero]
        refine (hb₀l x hx y hy).trans ?_
        gcongr
        linarith
      · simp only [Fin.cons_succ]
        refine (hb'l i x hx y hy).trans ?_
        have h1 : 0 ≤ 4 * L * ‖x - y‖ := by positivity
        linarith
    · set η' := min η (1 / 4) with hη'
      have hη'0 : ∀ k l, |@inner ℝ _ _ (a k x) (a l x) - if k = l then 1 else 0| ≤ η' :=
        fun k l => le_min (h k l) (hg4 x hx k l)
      have hη0 : 0 ≤ η' := (abs_nonneg _).trans (hη'0 0 0)
      have hfin : ∀ s : ℝ, s ≤ (18 * C + 4) * η' → s ≤ (18 * C + 4) * η := fun s hs =>
        hs.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity))
      apply hfin
      have hCη : 0 ≤ C * η' := by positivity
      refine Fin.cases ?_ (fun i => ?_) i
      · simp only [Fin.cons_zero]
        have h1 := norm_normalize_sub_self_le (hn x hx 0).1 (by simpa using hη'0 0 0)
        exact h1.trans (by nlinarith)
      · simp only [Fin.cons_succ]
        have h1 := hb'c i x hx (2 * η') (hgram x hx η' (min_le_right _ _) hη'0)
        have h2 : ‖a' i x - a i.succ x‖ ≤ 2 * η' := by
          rw [ha']; simp only
          rw [sub_sub_cancel_left, norm_neg, norm_smul, hb₀n x hx, mul_one]
          exact hc x hx η' hη'0 i
        have h3 := norm_add_le (b' i x - a' i x) (a' i x - a i.succ x)
        rw [sub_add_sub_cancel] at h3
        nlinarith

/-- An almost orthogonal linear map of `ℝ^d` is close to an orthogonal one. -/
theorem exists_isometry_near (d : ℕ) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ (Q : Euc d →L[ℝ] Euc d) (η : ℝ), η ≤ δ →
      (∀ u v : Euc d, |@inner ℝ _ _ (Q u) (Q v) - @inner ℝ _ _ u v| ≤ η * ‖u‖ * ‖v‖) →
      ∃ P : Euc d ≃ₗᵢ[ℝ] Euc d, ∀ u : Euc d, ‖P u - Q u‖ ≤ C * η * ‖u‖ := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine ⟨1, 1, one_pos, one_pos, fun Q η _ _ => ⟨LinearIsometryEquiv.refl ℝ _, fun u => ?_⟩⟩
    have h1 : u = 0 := Subsingleton.elim _ _
    simp [h1]
  obtain ⟨C, δ, hC, hδ, h⟩ := exists_orthonormal_near d d
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  refine ⟨d * C, δ, by positivity, hδ, fun Q η hη hQ => ?_⟩
  set e : Fin d → Euc d := fun i => EuclideanSpace.single i 1 with he
  have hen : ∀ i, ‖e i‖ = 1 := fun i => by simp [he]
  have hee : ∀ i j, @inner ℝ _ _ (e i) (e j) = if i = j then 1 else 0 := fun i j => by
    simp [he, EuclideanSpace.inner_single_left, Pi.single_apply, eq_comm]
  have hgram : ∀ i j, |@inner ℝ _ _ (Q (e i)) (Q (e j)) - if i = j then 1 else 0| ≤ η := fun i j => by
    have h1 := hQ (e i) (e j)
    rwa [hen, hen, mul_one, mul_one, hee] at h1
  obtain ⟨b, hbo, -, -, hbc⟩ := h {0} (fun i _ => Q (e i)) 0 le_rfl
    (fun _ _ i j => (hgram i j).trans hη) (fun i x _ y _ => by simp)
  have h0 : (0 : Euc d) ∈ ({0} : Set (Euc d)) := rfl
  have hon := hbo 0 h0
  have hspan : ⊤ ≤ Submodule.span ℝ (Set.range fun i => b i 0) :=
    (hon.linearIndependent.span_eq_top_of_card_eq_finrank' (by simp)).ge
  let B : OrthonormalBasis (Fin d) ℝ (Euc d) := OrthonormalBasis.mk hon hspan
  have hB : ∀ i, B i = b i 0 := fun i => by simp [B]
  refine ⟨B.repr.symm, fun u => ?_⟩
  have h1 : B.repr.symm u = ∑ i, u i • b i 0 := by
    rw [← B.sum_repr_symm]; simp only [hB]
  have h2 : Q u = ∑ i, u i • Q (e i) := by
    have h3 : u = ∑ i, u i • e i := by
      ext k; simp [he, Pi.single_apply]
    conv_lhs => rw [h3]
    simp only [map_sum, map_smul]
  have hη0 : 0 ≤ C * η := (norm_nonneg _).trans (hbc ⟨0, hd⟩ 0 h0 η hgram)
  rw [h1, h2, ← Finset.sum_sub_distrib]
  calc ‖∑ i, (u i • b i 0 - u i • Q (e i))‖ ≤ ∑ _i : Fin d, ‖u‖ * (C * η) := by
        refine norm_sum_le_of_le _ fun i _ => ?_
        rw [← smul_sub, norm_smul]
        exact mul_le_mul (PiLp.norm_apply_le u i) (hbc i 0 h0 η hgram) (norm_nonneg _)
          (norm_nonneg _)
    _ = _ := by simp; ring

end SphericalCrystallization
