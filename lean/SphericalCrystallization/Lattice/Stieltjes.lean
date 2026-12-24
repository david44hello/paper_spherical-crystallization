-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SphericalCrystallization.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.LSeries.HurwitzZeta
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Monotone
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-! # The first generalized Stieltjes constants

`γ₁(a) = lim (∑_{k ≤ n} log(k + a) / (k + a) - log²(n + a) / 2)`, and the derivative of
`ζ(s, 1/3) - ζ(s, 2/3)` at `s = 1`, which is `γ₁(2/3) - γ₁(1/3)`. -/

@[expose] public section

namespace SphericalCrystallization

open Filter Set
open scoped Topology

private theorem exists_log_sq_sub {x t : ℝ} (hx : 0 < x) (ht : 0 < t) :
    ∃ c ∈ Ioo x (x + t), Real.log (x + t) ^ 2 / 2 - Real.log x ^ 2 / 2 = t * (Real.log c / c) := by
  have hd : ∀ y ∈ Icc x (x + t), HasDerivAt (fun y => Real.log y ^ 2 / 2) (Real.log y / y) y := by
    intro y hy
    have hy0 : y ≠ 0 := (hx.trans_le hy.1).ne'
    have h := ((Real.hasDerivAt_log hy0).pow 2).div_const 2
    refine h.congr_deriv ?_
    field_simp
    simp
  obtain ⟨c, hc, h⟩ := exists_hasDerivAt_eq_slope (fun y => Real.log y ^ 2 / 2) (fun y => Real.log y / y)
    (by linarith : x < x + t) (fun y hy => (hd y hy).continuousAt.continuousWithinAt)
    (fun y hy => hd y (Ioo_subset_Icc_self hy))
  refine ⟨c, hc, ?_⟩
  rw [h, add_sub_cancel_left, mul_div_cancel₀ _ ht.ne']

private theorem exp_one_le_three_add (n : ℕ) {a : ℝ} (ha : 0 < a) : Real.exp 1 ≤ ((n + 3 : ℕ) : ℝ) + a := by
  have h1 := Real.exp_one_lt_d9
  have h2 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  push_cast
  linarith

theorem tendsto_stieltjesOne {a : ℝ} (ha : 0 < a) :
    Tendsto (stieltjesSum a) atTop (𝓝 (stieltjesOne a)) := by
  have hstep : ∀ n : ℕ, ∃ c : ℝ, ((n + 3 : ℕ) : ℝ) + a < c ∧ c < ((n + 3 : ℕ) : ℝ) + a + 1 ∧
      stieltjesSum a (n + 1 + 3) - stieltjesSum a (n + 3) =
        Real.log (((n + 3 : ℕ) : ℝ) + a + 1) / (((n + 3 : ℕ) : ℝ) + a + 1) - Real.log c / c := by
    intro n
    have hx : 0 < ((n + 3 : ℕ) : ℝ) + a := by positivity
    obtain ⟨c, hc, h⟩ := exists_log_sq_sub hx one_pos
    refine ⟨c, hc.1, hc.2, ?_⟩
    have hcast : ((n + 1 + 3 : ℕ) : ℝ) + a = ((n + 3 : ℕ) : ℝ) + a + 1 := by push_cast; ring
    unfold stieltjesSum
    rw [show n + 1 + 3 + 1 = (n + 3 + 1) + 1 by ring, Finset.sum_range_succ _ (n + 3 + 1),
      show ((n + 3 + 1 : ℕ) : ℝ) = ((n + 1 + 3 : ℕ) : ℝ) by push_cast; ring, hcast]
    rw [one_mul] at h
    linarith
  have hanti := Real.log_div_self_antitoneOn
  have hmono : Antitone fun n : ℕ => stieltjesSum a (n + 3) := by
    refine antitone_nat_of_succ_le fun n => ?_
    obtain ⟨c, hc1, hc2, h⟩ := hstep n
    have h1 := exp_one_le_three_add n ha
    have h2 := hanti (a := c) (b := ((n + 3 : ℕ) : ℝ) + a + 1) (show Real.exp 1 ≤ c by linarith)
      (show Real.exp 1 ≤ _ by linarith) hc2.le
    simp only at h2
    linarith
  have hlow : ∀ n : ℕ, stieltjesSum a 3 - Real.log (((3 : ℕ) : ℝ) + a) / (((3 : ℕ) : ℝ) + a) ≤
      stieltjesSum a (n + 3) - Real.log (((n + 3 : ℕ) : ℝ) + a) / (((n + 3 : ℕ) : ℝ) + a) := by
    intro n
    induction n with
    | zero => rw [Nat.zero_add]
    | succ n ih =>
      refine ih.trans ?_
      obtain ⟨c, hc1, hc2, h⟩ := hstep n
      have h1 := exp_one_le_three_add n ha
      have h2 := hanti (a := ((n + 3 : ℕ) : ℝ) + a) (b := c) (show Real.exp 1 ≤ _ by linarith)
        (show Real.exp 1 ≤ c by linarith) hc1.le
      simp only at h2
      have hcast : ((n + 1 + 3 : ℕ) : ℝ) + a = ((n + 3 : ℕ) : ℝ) + a + 1 := by push_cast; ring
      rw [hcast]
      linarith
  have hbdd : BddBelow (range fun n : ℕ => stieltjesSum a (n + 3)) := by
    refine ⟨stieltjesSum a 3 - Real.log (((3 : ℕ) : ℝ) + a) / (((3 : ℕ) : ℝ) + a), ?_⟩
    rintro _ ⟨n, rfl⟩
    have h1 := hlow n
    have h2 := exp_one_le_three_add n ha
    have h3 : 1 ≤ ((n + 3 : ℕ) : ℝ) + a := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h4 : 0 ≤ Real.log (((n + 3 : ℕ) : ℝ) + a) / (((n + 3 : ℕ) : ℝ) + a) :=
      div_nonneg (Real.log_nonneg h3) (by linarith)
    simp only
    linarith
  have h := (tendsto_add_atTop_iff_nat 3).mp (tendsto_atTop_ciInf hmono hbdd)
  exact tendsto_nhds_limUnder ⟨_, h⟩

/-- The terms `(k + 1/3)^(-q) - (k + 2/3)^(-q)`. -/
private noncomputable def term (k : ℕ) (q : ℝ) : ℝ :=
  ((k : ℝ) + 1 / 3) ^ (-q) - ((k : ℝ) + 2 / 3) ^ (-q)

private noncomputable def term' (k : ℕ) (q : ℝ) : ℝ :=
  Real.log ((k : ℝ) + 2 / 3) * ((k : ℝ) + 2 / 3) ^ (-q) -
    Real.log ((k : ℝ) + 1 / 3) * ((k : ℝ) + 1 / 3) ^ (-q)

private theorem hasDerivAt_rpow_neg {x : ℝ} (hx : 0 < x) (q : ℝ) :
    HasDerivAt (fun q : ℝ => x ^ (-q)) (-(Real.log x * x ^ (-q))) q := by
  have h := (hasDerivAt_neg q).const_rpow hx
  refine h.congr_deriv ?_
  ring

private theorem hasDerivAt_term (k : ℕ) (q : ℝ) : HasDerivAt (term k) (term' k q) q := by
  have h1 : (0 : ℝ) < (k : ℝ) + 1 / 3 := by positivity
  have h2 : (0 : ℝ) < (k : ℝ) + 2 / 3 := by positivity
  refine ((hasDerivAt_rpow_neg h1 q).sub (hasDerivAt_rpow_neg h2 q)).congr_deriv ?_
  unfold term'
  ring

/-- The derivative of `x ↦ log x · x^(-q)` for `x ≥ 1`. -/
private theorem abs_log_mul_rpow_sub_le {x y q : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) (hq : 1 / 2 < q) (hq3 : q < 3) :
    |Real.log y * y ^ (-q) - Real.log x * x ^ (-q)| ≤ 13 * x ^ (-(5 / 4 : ℝ)) * (y - x) := by
  have hd : ∀ z ∈ Icc x y, HasDerivWithinAt (fun z => Real.log z * z ^ (-q))
      (z⁻¹ * z ^ (-q) + Real.log z * (-q * z ^ (-q - 1))) (Icc x y) z := by
    intro z hz
    have hz0 : z ≠ 0 := by have := hz.1; intro h; linarith
    exact ((Real.hasDerivAt_log hz0).mul (Real.hasDerivAt_rpow_const (Or.inl hz0))).hasDerivWithinAt
  have hb : ∀ z ∈ Icc x y, ‖z⁻¹ * z ^ (-q) + Real.log z * (-q * z ^ (-q - 1))‖ ≤ 13 * x ^ (-(5 / 4 : ℝ)) := by
    intro z hz
    have hz1 : 1 ≤ z := hx.trans hz.1
    have hz0 : 0 < z := by linarith
    have hlog0 : 0 ≤ Real.log z := Real.log_nonneg hz1
    have hlog : Real.log z ≤ z ^ (1 / 4 : ℝ) / (1 / 4) := Real.log_le_rpow_div hz0.le (by norm_num)
    have he : z⁻¹ * z ^ (-q) + Real.log z * (-q * z ^ (-q - 1)) = z ^ (-q - 1) * (1 - q * Real.log z) := by
      rw [Real.rpow_sub hz0, Real.rpow_one]; field_simp; ring
    rw [he, norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg hz0.le _)]
    have h1 : ‖1 - q * Real.log z‖ ≤ 13 * z ^ (1 / 4 : ℝ) := by
      have h2 : 1 ≤ z ^ (1 / 4 : ℝ) := Real.one_le_rpow hz1 (by norm_num)
      have h3 : q * Real.log z ≤ 3 * (z ^ (1 / 4 : ℝ) / (1 / 4)) := by gcongr
      have h4 : 0 ≤ q * Real.log z := by positivity
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith
    have h5 : z ^ (-q - 1) ≤ z ^ (-(3 / 2) : ℝ) := Real.rpow_le_rpow_of_exponent_le hz1 (by linarith)
    calc z ^ (-q - 1) * ‖1 - q * Real.log z‖ ≤ z ^ (-(3 / 2) : ℝ) * (13 * z ^ (1 / 4 : ℝ)) := by gcongr
      _ = 13 * (z ^ (-(3 / 2) : ℝ) * z ^ (1 / 4 : ℝ)) := by ring
      _ = 13 * z ^ (-(5 / 4) : ℝ) := by rw [← Real.rpow_add hz0]; norm_num
      _ ≤ 13 * x ^ (-(5 / 4) : ℝ) := by
          have := Real.rpow_le_rpow_of_nonpos (by linarith : 0 < x) hz.1 (by norm_num : (-(5 / 4) : ℝ) ≤ 0)
          linarith
  have h := (convex_Icc x y).norm_image_sub_le_of_norm_hasDerivWithin_le hd hb (left_mem_Icc.mpr hxy)
    (right_mem_Icc.mpr hxy)
  rwa [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ y - x)] at h

private theorem summable_bound : Summable fun k : ℕ => 13 * ((k : ℝ) + 1) ^ (-(5 / 4 : ℝ)) := by
  have h1 : Summable fun k : ℕ => (k : ℝ) ^ (-(5 / 4 : ℝ)) := Real.summable_nat_rpow.mpr (by norm_num)
  have h2 := (summable_nat_add_iff 1).mpr h1
  refine (h2.mul_left 13).congr fun k => ?_
  push_cast
  rfl

private theorem term'_succ_le (k : ℕ) {q : ℝ} (hq : q ∈ Ioo (1 / 2 : ℝ) 3) :
    ‖term' (k + 1) q‖ ≤ 13 * ((k : ℝ) + 1) ^ (-(5 / 4 : ℝ)) := by
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h := abs_log_mul_rpow_sub_le (x := ((k + 1 : ℕ) : ℝ) + 1 / 3) (y := ((k + 1 : ℕ) : ℝ) + 2 / 3)
    (by push_cast; linarith) (by linarith) hq.1 hq.2
  rw [Real.norm_eq_abs]
  refine h.trans ?_
  have h1 : (((k + 1 : ℕ) : ℝ) + 1 / 3) ^ (-(5 / 4 : ℝ)) ≤ ((k : ℝ) + 1) ^ (-(5 / 4 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (by push_cast; linarith) (by norm_num)
  have h2 : 0 ≤ (((k + 1 : ℕ) : ℝ) + 1 / 3) ^ (-(5 / 4 : ℝ)) := by positivity
  have h3 : ((k + 1 : ℕ) : ℝ) + 2 / 3 - (((k + 1 : ℕ) : ℝ) + 1 / 3) = 1 / 3 := by ring
  rw [h3]
  linarith

private theorem hasSum_cterm {q : ℝ} (hq : 1 < q) :
    HasSum (fun k => ((term k q : ℝ) : ℂ))
      (HurwitzZeta.hurwitzZeta ((1 / 3 : ℝ) : UnitAddCircle) q -
        HurwitzZeta.hurwitzZeta ((2 / 3 : ℝ) : UnitAddCircle) q) := by
  have hre : 1 < (q : ℂ).re := by rwa [Complex.ofReal_re]
  have h1 := HurwitzZeta.hasSum_hurwitzZeta_of_one_lt_re (a := 1 / 3) ⟨by norm_num, by norm_num⟩ hre
  have h2 := HurwitzZeta.hasSum_hurwitzZeta_of_one_lt_re (a := 2 / 3) ⟨by norm_num, by norm_num⟩ hre
  have hc : ∀ (k : ℕ) (a : ℝ), 0 < a → (1 : ℂ) / ((k : ℂ) + (a : ℂ)) ^ (q : ℂ) = ((((k : ℝ) + a) ^ (-q) : ℝ) : ℂ) := by
    intro k a ha
    have h0 : (0 : ℝ) ≤ (k : ℝ) + a := by positivity
    rw [Complex.ofReal_cpow h0, Complex.ofReal_neg, Complex.cpow_neg, one_div]
    push_cast
    rfl
  refine (h1.sub h2).congr_fun fun k => ?_
  rw [hc k _ (by norm_num), hc k _ (by norm_num), term, Complex.ofReal_sub]

private theorem summable_term {q : ℝ} (hq : 1 < q) : Summable fun k => term k q :=
  Complex.summable_ofReal.mp (hasSum_cterm hq).summable

private theorem hasDerivAt_tsum_term {q : ℝ} (hq : q ∈ Ioo (1 / 2 : ℝ) 3) :
    HasDerivAt (fun q => term 0 q + ∑' k, term (k + 1) q) (term' 0 q + ∑' k, term' (k + 1) q) q := by
  refine (hasDerivAt_term 0 q).add ?_
  exact hasDerivAt_tsum_of_isPreconnected summable_bound isOpen_Ioo isPreconnected_Ioo
    (fun k y _ => hasDerivAt_term (k + 1) y) (fun k y hy => term'_succ_le k hy)
    (y₀ := 2) ⟨by norm_num, by norm_num⟩ ((summable_nat_add_iff 1).mpr (summable_term one_lt_two)) hq

/-- The derivatives at `q = 1` add up to the difference of two Stieltjes constants. -/
private theorem sum_term'_one :
    term' 0 1 + ∑' k, term' (k + 1) 1 = stieltjesOne (2 / 3) - stieltjesOne (1 / 3) := by
  have hs : Summable fun k => term' (k + 1) 1 :=
    Summable.of_norm_bounded summable_bound fun k => term'_succ_le k ⟨by norm_num, by norm_num⟩
  have hs' : Summable fun k => term' k 1 := (summable_nat_add_iff 1).mp hs
  rw [← hs'.tsum_eq_zero_add]
  have h1 : Tendsto (fun n : ℕ => ∑ k ∈ Finset.range (n + 1), term' k 1) atTop (𝓝 (∑' k, term' k 1)) :=
    (tendsto_add_atTop_iff_nat 1).mpr hs'.hasSum.tendsto_sum_nat
  have h2 := (tendsto_stieltjesOne (by norm_num : (0 : ℝ) < 2 / 3)).sub
    (tendsto_stieltjesOne (by norm_num : (0 : ℝ) < 1 / 3))
  have h3 : Tendsto (fun n : ℕ => Real.log ((n : ℝ) + 2 / 3) ^ 2 / 2 - Real.log ((n : ℝ) + 1 / 3) ^ 2 / 2)
      atTop (𝓝 0) := by
    have hlim : Tendsto (fun n : ℕ => Real.log ((n : ℝ) + 1 / 3) / ((n : ℝ) + 1 / 3)) atTop (𝓝 0) := by
      have h4 : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
        simpa using Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
      exact h4.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    refine squeeze_zero' (g := fun n : ℕ => Real.log ((n : ℝ) + 1 / 3) / ((n : ℝ) + 1 / 3)) ?_ ?_ hlim
    all_goals
      filter_upwards [eventually_ge_atTop 3] with n hn
      have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
      have he := Real.exp_one_lt_d9
      obtain ⟨c, hc, h⟩ := exists_log_sq_sub (x := (n : ℝ) + 1 / 3) (t := 1 / 3) (by linarith) (by norm_num)
      have h5 : (n : ℝ) + 1 / 3 + 1 / 3 = (n : ℝ) + 2 / 3 := by ring
      rw [h5] at h
      rw [h]
      have h6 : 0 ≤ Real.log c / c := div_nonneg (Real.log_nonneg (by linarith [hc.1])) (by linarith [hc.1])
    · positivity
    · have h7 := Real.log_div_self_antitoneOn (a := (n : ℝ) + 1 / 3) (b := c)
        (show Real.exp 1 ≤ _ by linarith) (show Real.exp 1 ≤ c by linarith [hc.1]) hc.1.le
      simp only at h7
      linarith
  have h4 := h2.add h3
  rw [add_zero] at h4
  refine tendsto_nhds_unique h1 (h4.congr fun n => ?_)
  have h5 : ∑ k ∈ Finset.range (n + 1), term' k 1 =
      ∑ k ∈ Finset.range (n + 1), Real.log ((k : ℝ) + 2 / 3) / ((k : ℝ) + 2 / 3) -
        ∑ k ∈ Finset.range (n + 1), Real.log ((k : ℝ) + 1 / 3) / ((k : ℝ) + 1 / 3) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [term', Real.rpow_neg_one, div_eq_mul_inv (Real.log _)]
  rw [h5]
  unfold stieltjesSum
  ring

/-- If `D` is differentiable at `1` and equal to `ζ(s, 1/3) - ζ(s, 2/3)` for real `s > 1`, then
`D'(1) = γ₁(2/3) - γ₁(1/3)`. -/
theorem hasDerivAt_hurwitzZeta_sub {D : ℂ → ℂ} (hD : DifferentiableAt ℂ D 1)
    (hDeq : ∀ q : ℝ, 1 < q → D q = HurwitzZeta.hurwitzZeta ((1 / 3 : ℝ) : UnitAddCircle) q -
      HurwitzZeta.hurwitzZeta ((2 / 3 : ℝ) : UnitAddCircle) q) :
    HasDerivAt D ((stieltjesOne (2 / 3) - stieltjesOne (1 / 3) : ℝ) : ℂ) 1 := by
  have h1 : HasDerivAt (fun q : ℝ => D q) (deriv D 1) 1 := by
    have h := hD.hasDerivAt
    rw [← Complex.ofReal_one] at h
    have h2 := h.comp_ofReal
    rwa [Complex.ofReal_one] at h2
  have h2 : HasDerivAt (fun q : ℝ => ((term 0 q + ∑' k, term (k + 1) q : ℝ) : ℂ))
      ((term' 0 1 + ∑' k, term' (k + 1) 1 : ℝ) : ℂ) 1 :=
    (hasDerivAt_tsum_term ⟨by norm_num, by norm_num⟩).ofReal_comp
  have heq : ∀ q ∈ Ioi (1 : ℝ), D q = ((term 0 q + ∑' k, term (k + 1) q : ℝ) : ℂ) := by
    intro q hq
    rw [hDeq q hq, ← (hasSum_cterm hq).tsum_eq, ← Complex.ofReal_tsum, (summable_term hq).tsum_eq_zero_add]
  have h1val : D ((1 : ℝ) : ℂ) = ((term 0 1 + ∑' k, term (k + 1) 1 : ℝ) : ℂ) := by
    have h3 : Tendsto (fun q : ℝ => D q) (𝓝[>] 1) (𝓝 (D ((1 : ℝ) : ℂ))) :=
      h1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have h4 : Tendsto (fun q : ℝ => ((term 0 q + ∑' k, term (k + 1) q : ℝ) : ℂ)) (𝓝[>] 1)
        (𝓝 ((term 0 1 + ∑' k, term (k + 1) 1 : ℝ) : ℂ)) :=
      h2.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    refine tendsto_nhds_unique h3 (h4.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with q hq using (heq q hq).symm
  have h5 : HasDerivWithinAt (fun q : ℝ => D q) ((term' 0 1 + ∑' k, term' (k + 1) 1 : ℝ) : ℂ) (Ioi 1) 1 :=
    h2.hasDerivWithinAt.congr heq h1val
  have h6 := (uniqueDiffWithinAt_Ioi (1 : ℝ)).eq_deriv _ h1.hasDerivWithinAt h5
  rw [← sum_term'_one, ← h6]
  exact hD.hasDerivAt

end SphericalCrystallization
