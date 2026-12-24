-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SphericalCrystallization.Lattice.Stieltjes
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-! # The difference of two generalized Stieltjes constants to ten digits -/

public section

namespace SphericalCrystallization

open Filter Set
open scoped Topology

private theorem stieltjes_abs_sub_le (a b : ℝ) :
    |a - b| ≤ |a| + |b| := by
  apply abs_le.mpr
  constructor
  · linarith only [neg_abs_le a, le_abs_self b]
  · linarith only [le_abs_self a, neg_abs_le b]

private noncomputable def stieltjesDifferenceTerm (k : ℕ) : ℝ :=
  Real.log ((k : ℝ) + 2 / 3) / ((k : ℝ) + 2 / 3) -
    Real.log ((k : ℝ) + 1 / 3) / ((k : ℝ) + 1 / 3)

private noncomputable def stieltjesDifferencePrefix (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n, stieltjesDifferenceTerm k

private noncomputable def stieltjesDifferenceApprox (n : ℕ) : ℝ :=
  stieltjesDifferencePrefix (n + 1) -
    (Real.log ((n : ℝ) + 2 / 3) ^ 2 -
      Real.log ((n : ℝ) + 1 / 3) ^ 2) / 2

private theorem stieltjesDifferencePrefix_succ (n : ℕ) :
    stieltjesDifferencePrefix (n + 1) =
      stieltjesDifferencePrefix n + stieltjesDifferenceTerm n := by
  simp only [stieltjesDifferencePrefix, Finset.sum_range_succ]

private theorem stieltjesDifferenceApprox_eq (n : ℕ) :
    stieltjesDifferenceApprox n =
      stieltjesSum (2 / 3) n - stieltjesSum (1 / 3) n := by
  simp only [stieltjesDifferenceApprox, stieltjesDifferencePrefix,
    stieltjesDifferenceTerm, stieltjesSum, Finset.sum_sub_distrib]
  ring

private theorem tendsto_stieltjesDifferenceApprox :
    Tendsto stieltjesDifferenceApprox atTop
      (𝓝 (stieltjesOne (2 / 3) - stieltjesOne (1 / 3))) := by
  have h₂ :=
    tendsto_stieltjesOne (by norm_num : (0 : ℝ) < 2 / 3)
  have h₁ :=
    tendsto_stieltjesOne (by norm_num : (0 : ℝ) < 1 / 3)
  have hfun :
      stieltjesDifferenceApprox =
        fun n : ℕ => stieltjesSum (2 / 3) n - stieltjesSum (1 / 3) n := by
    funext n
    exact stieltjesDifferenceApprox_eq n
  rw [hfun]
  exact h₂.sub h₁

private theorem stieltjesDifferenceTerm_zero :
    stieltjesDifferenceTerm 0 =
      (3 / 2 : ℝ) * (Real.log 2 + Real.log 3) := by
  simp only [stieltjesDifferenceTerm, Nat.cast_zero, zero_add]
  rw [Real.log_div (by norm_num : (2 : ℝ) ≠ 0)
      (by norm_num : (3 : ℝ) ≠ 0),
    Real.log_div (by norm_num : (1 : ℝ) ≠ 0)
      (by norm_num : (3 : ℝ) ≠ 0),
    Real.log_one]
  ring

private theorem hasDerivAt_stieltjesKernel {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y : ℝ => Real.log y / y)
      ((1 - Real.log x) / x ^ 2) x := by
  have h :=
    (Real.hasDerivAt_log (ne_of_gt hx)).div
      (hasDerivAt_id x) (ne_of_gt hx)
  change HasDerivAt (fun y : ℝ => Real.log y / y)
    ((x⁻¹ * x - Real.log x * 1) / x ^ 2) x at h
  simpa only [inv_mul_cancel₀ (ne_of_gt hx), mul_one] using h

/-- The finite telescoping identity for a proposed tail correction `Φ`. -/
private theorem stieltjesDifferencePrefix_add_eq
    (Φ : ℕ → ℝ) (n : ℕ) :
    stieltjesDifferencePrefix n + Φ n =
      Φ 0 - ∑ k ∈ Finset.range n,
        (Φ k - Φ (k + 1) - stieltjesDifferenceTerm k) := by
  induction n with
  | zero =>
      simp [stieltjesDifferencePrefix]
  | succ n ih =>
      rw [stieltjesDifferencePrefix_succ, Finset.sum_range_succ]
      linarith

/-- Writing the summands using logarithms of integers. -/
private theorem stieltjesDifferenceTerm_eq_log_nat (k : ℕ) :
    stieltjesDifferenceTerm k =
      3 * ((Real.log (3 * (k : ℝ) + 2) - Real.log 3) /
          (3 * (k : ℝ) + 2) -
        (Real.log (3 * (k : ℝ) + 1) - Real.log 3) /
          (3 * (k : ℝ) + 1)) := by
  have h₁ : 3 * (k : ℝ) + 1 ≠ 0 := by positivity
  have h₂ : 3 * (k : ℝ) + 2 ≠ 0 := by positivity
  unfold stieltjesDifferenceTerm
  rw [show (k : ℝ) + 2 / 3 = (3 * (k : ℝ) + 2) / 3 by ring,
    show (k : ℝ) + 1 / 3 = (3 * (k : ℝ) + 1) / 3 by ring,
    Real.log_div h₂ (by norm_num : (3 : ℝ) ≠ 0),
    Real.log_div h₁ (by norm_num : (3 : ℝ) ≠ 0)]
  field_simp [h₁, h₂]

/-- A rational enclosure obtained from the Taylor expansion at `1`. -/
private theorem stieltjes_log_two_mem :
    Real.log 2 ∈
      Icc (0.693147180559945 : ℝ) 0.693147180559946 := by
  have h := Real.abs_log_sub_add_sum_range_le
    (x := (1 / 2 : ℝ)) (by norm_num) 52
  rw [show (1 - (1 / 2 : ℝ)) = (2 : ℝ)⁻¹ by norm_num,
    Real.log_inv] at h
  norm_num [Finset.sum_range_succ] at h
  rcases abs_le.mp h with ⟨hlo, hhi⟩
  constructor <;> linarith only [hlo, hhi]

/-- Taylor expansion of `log (p / 2^m)`, combined with the enclosure of `log 2`. -/
private theorem stieltjes_log_mem_of_taylor_two
    {p x l u : ℝ} (m n : ℕ)
    (hp : p ≠ 0) (hx : |x| < 1)
    (harg : 1 - x = p / (2 : ℝ) ^ m)
    (hlo :
      l ≤ (m : ℝ) * 0.693147180559945 -
        (∑ i ∈ Finset.range n, x ^ (i + 1) / (i + 1)) -
        |x| ^ (n + 1) / (1 - |x|))
    (hhi :
      (m : ℝ) * 0.693147180559946 -
        (∑ i ∈ Finset.range n, x ^ (i + 1) / (i + 1)) +
        |x| ^ (n + 1) / (1 - |x|) ≤ u) :
    Real.log p ∈ Icc l u := by
  have h := Real.abs_log_sub_add_sum_range_le hx n
  rw [harg,
    Real.log_div hp (pow_ne_zero m (by norm_num : (2 : ℝ) ≠ 0)),
    Real.log_pow] at h
  rcases abs_le.mp h with ⟨ha, hb⟩
  have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hml := mul_le_mul_of_nonneg_left stieltjes_log_two_mem.1 hm
  have hmu := mul_le_mul_of_nonneg_left stieltjes_log_two_mem.2 hm
  constructor <;> linarith only [ha, hb, hlo, hhi, hml, hmu]

private theorem stieltjes_log_three_mem :
    Real.log 3 ∈
      Icc (1.098612288668108 : ℝ) 1.098612288668112 := by
  apply stieltjes_log_mem_of_taylor_two
    (m := 2) (n := 26) (x := (1 / 4 : ℝ))
    (by norm_num) (by norm_num) (by norm_num)
  all_goals norm_num [Finset.sum_range_succ]

private theorem stieltjes_log_five_mem :
    Real.log 5 ∈
      Icc (1.609437912434099 : ℝ) 1.609437912434103 := by
  apply stieltjes_log_mem_of_taylor_two
    (m := 2) (n := 26) (x := (-(1 / 4) : ℝ))
    (by norm_num) (by norm_num) (by norm_num)
  all_goals norm_num [Finset.sum_range_succ]

private theorem stieltjes_log_seven_mem :
    Real.log 7 ∈
      Icc (1.945910149055312 : ℝ) 1.945910149055317 := by
  apply stieltjes_log_mem_of_taylor_two
    (m := 3) (n := 18) (x := (1 / 8 : ℝ))
    (by norm_num) (by norm_num) (by norm_num)
  all_goals norm_num [Finset.sum_range_succ]

private theorem stieltjes_log_eleven_mem :
    Real.log 11 ∈
      Icc (2.397895272798369 : ℝ) 2.397895272798375 := by
  apply stieltjes_log_mem_of_taylor_two
    (m := 3) (n := 38) (x := (-(3 / 8) : ℝ))
    (by norm_num) (by norm_num) (by norm_num)
  all_goals norm_num [Finset.sum_range_succ]

private theorem stieltjes_log_thirteen_mem :
    Real.log 13 ∈
      Icc (2.564949357461535 : ℝ) 2.564949357461542 := by
  apply stieltjes_log_mem_of_taylor_two
    (m := 4) (n := 22) (x := (3 / 16 : ℝ))
    (by norm_num) (by norm_num) (by norm_num)
  all_goals norm_num [Finset.sum_range_succ]

private theorem stieltjes_log_seventeen_mem :
    Real.log 17 ∈
      Icc (2.833213344056214 : ℝ) 2.833213344056222 := by
  apply stieltjes_log_mem_of_taylor_two
    (m := 4) (n := 14) (x := (-(1 / 16) : ℝ))
    (by norm_num) (by norm_num) (by norm_num)
  all_goals norm_num [Finset.sum_range_succ]

private theorem stieltjes_log_nineteen_mem :
    Real.log 19 ∈
      Icc (2.944438979166438 : ℝ) 2.944438979166446 := by
  apply stieltjes_log_mem_of_taylor_two
    (m := 4) (n := 22) (x := (-(3 / 16) : ℝ))
    (by norm_num) (by norm_num) (by norm_num)
  all_goals norm_num [Finset.sum_range_succ]

private theorem stieltjes_log_twentyThree_mem :
    Real.log 23 ∈
      Icc (3.135494215929146 : ℝ) 3.135494215929155 := by
  apply stieltjes_log_mem_of_taylor_two
    (m := 5) (n := 30) (x := (9 / 32 : ℝ))
    (by norm_num) (by norm_num) (by norm_num)
  all_goals norm_num [Finset.sum_range_succ]

private theorem stieltjes_log_twentyNine_mem :
    Real.log 29 ∈
      Icc (3.367295829986470 : ℝ) 3.367295829986479 := by
  apply stieltjes_log_mem_of_taylor_two
    (m := 5) (n := 16) (x := (3 / 32 : ℝ))
    (by norm_num) (by norm_num) (by norm_num)
  all_goals norm_num [Finset.sum_range_succ]

/-- The correction using the Bernoulli terms of orders `1, 3, 5, 7, 9`. -/
private noncomputable def stieltjesDifferenceTailModel (x : ℝ) : ℝ :=
  -Real.log x / (3 * x) +
    2 * (Real.log x - 3 / 2) / (81 * x ^ 3) -
    2 * (Real.log x - 25 / 12) / (243 * x ^ 5) +
    14 * (Real.log x - 49 / 20) / (2187 * x ^ 7) -
    1618 * (Real.log x - 761 / 280) / (177147 * x ^ 9)

/-- The corrected finite sum requires only logarithms of primes below `30`. -/
private theorem stieltjesDifferenceModel_ten_mem :
    stieltjesDifferencePrefix 10 + stieltjesDifferenceTailModel 10 ∈
      Icc (2.660651231630 : ℝ) 2.660651231634 := by
  have h8 : Real.log (8 : ℝ) = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.log_pow]
    norm_num
  have h14 : Real.log (14 : ℝ) = Real.log 2 + Real.log 7 := by
    rw [show (14 : ℝ) = 2 * 7 by norm_num,
      Real.log_mul (by norm_num : (2 : ℝ) ≠ 0)
        (by norm_num : (7 : ℝ) ≠ 0)]
  have h16 : Real.log (16 : ℝ) = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = 2 ^ (4 : ℕ) by norm_num, Real.log_pow]
    norm_num
  have h20 : Real.log (20 : ℝ) = 2 * Real.log 2 + Real.log 5 := by
    rw [show (20 : ℝ) = 4 * 5 by norm_num,
      Real.log_mul (by norm_num : (4 : ℝ) ≠ 0)
        (by norm_num : (5 : ℝ) ≠ 0),
      Real.log_four_eq]
  have h22 : Real.log (22 : ℝ) = Real.log 2 + Real.log 11 := by
    rw [show (22 : ℝ) = 2 * 11 by norm_num,
      Real.log_mul (by norm_num : (2 : ℝ) ≠ 0)
        (by norm_num : (11 : ℝ) ≠ 0)]
  have h25 : Real.log (25 : ℝ) = 2 * Real.log 5 := by
    rw [show (25 : ℝ) = 5 ^ (2 : ℕ) by norm_num, Real.log_pow]
    norm_num
  have h26 : Real.log (26 : ℝ) = Real.log 2 + Real.log 13 := by
    rw [show (26 : ℝ) = 2 * 13 by norm_num,
      Real.log_mul (by norm_num : (2 : ℝ) ≠ 0)
        (by norm_num : (13 : ℝ) ≠ 0)]
  have h28 : Real.log (28 : ℝ) = 2 * Real.log 2 + Real.log 7 := by
    rw [show (28 : ℝ) = 4 * 7 by norm_num,
      Real.log_mul (by norm_num : (4 : ℝ) ≠ 0)
        (by norm_num : (7 : ℝ) ≠ 0),
      Real.log_four_eq]
  obtain ⟨h2l, h2u⟩ := stieltjes_log_two_mem
  obtain ⟨h3l, h3u⟩ := stieltjes_log_three_mem
  obtain ⟨h5l, h5u⟩ := stieltjes_log_five_mem
  obtain ⟨h7l, h7u⟩ := stieltjes_log_seven_mem
  obtain ⟨h11l, h11u⟩ := stieltjes_log_eleven_mem
  obtain ⟨h13l, h13u⟩ := stieltjes_log_thirteen_mem
  obtain ⟨h17l, h17u⟩ := stieltjes_log_seventeen_mem
  obtain ⟨h19l, h19u⟩ := stieltjes_log_nineteen_mem
  obtain ⟨h23l, h23u⟩ := stieltjes_log_twentyThree_mem
  obtain ⟨h29l, h29u⟩ := stieltjes_log_twentyNine_mem
  constructor <;>
    norm_num [stieltjesDifferencePrefix, Finset.sum_range_succ,
      stieltjesDifferenceTerm_eq_log_nat, stieltjesDifferenceTailModel,
      Real.log_four_eq, Real.log_ten_eq,
      h8, h14, h16, h20, h22, h25, h26, h28] <;>
    linarith only [
      h2l, h2u, h3l, h3u, h5l, h5u, h7l, h7u,
      h11l, h11u, h13l, h13u, h17l, h17u, h19l, h19u,
      h23l, h23u, h29l, h29u]

/-- Each term of the tail model tends to zero. -/
private theorem tendsto_stieltjesDifferenceTailModel :
    Tendsto stieltjesDifferenceTailModel atTop (𝓝 0) := by
  have hi : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero
  have hl : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
    simpa using Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have hp (c : ℝ) (m : ℕ) :
      Tendsto (fun x : ℝ => (Real.log x - c) / x ^ (m + 1))
        atTop (𝓝 0) := by
    have h :
        Tendsto
          (fun x : ℝ =>
            (Real.log x / x - c * x⁻¹) * (x⁻¹) ^ m)
          atTop (𝓝 0) := by
      simpa only [mul_zero, sub_zero, zero_mul] using
        (hl.sub (hi.const_mul c)).mul (hi.pow m)
    refine h.congr fun x => ?_
    simp only [pow_succ, div_eq_mul_inv, mul_inv_rev, inv_pow]
    ring
  have h0 := (hp 0 0).const_mul (-(1 / 3 : ℝ))
  have h2 := (hp (3 / 2) 2).const_mul (2 / 81 : ℝ)
  have h4 := (hp (25 / 12) 4).const_mul (2 / 243 : ℝ)
  have h6 := (hp (49 / 20) 6).const_mul (14 / 2187 : ℝ)
  have h8 := (hp (761 / 280) 8).const_mul (1618 / 177147 : ℝ)
  have h := (((h0.add h2).sub h4).add h6).sub h8
  convert h using 1
  · funext x
    simp only [stieltjesDifferenceTailModel, Nat.reduceAdd, sub_zero,
      pow_one, div_eq_mul_inv, mul_inv_rev]
    ring
  · norm_num

/-- The logarithmic normalizing terms cancel in the limit. -/
private theorem tendsto_stieltjesDifferenceLogCorrection :
    Tendsto
      (fun n : ℕ =>
        (Real.log ((n : ℝ) + 2 / 3) ^ 2 -
          Real.log ((n : ℝ) + 1 / 3) ^ 2) / 2)
      atTop (𝓝 0) := by
  have hy :
      Tendsto (fun n : ℕ => (n : ℝ) + 1 / 3) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hi :
      Tendsto (fun n : ℕ => ((n : ℝ) + 1 / 3)⁻¹)
        atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hy
  have hl :
      Tendsto
        (fun n : ℕ =>
          Real.log ((n : ℝ) + 1 / 3) / ((n : ℝ) + 1 / 3))
        atTop (𝓝 0) := by
    have h :
        Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
      simpa using Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
    exact h.comp hy
  have hlim :
      Tendsto
        (fun n : ℕ =>
          Real.log ((n : ℝ) + 1 / 3) / ((n : ℝ) + 1 / 3) +
            (((n : ℝ) + 1 / 3)⁻¹) ^ 2)
        atTop (𝓝 0) := by
    simpa using hl.add (hi.pow 2)
  have hb :
      ∀ᶠ n : ℕ in atTop,
        0 ≤
            (Real.log ((n : ℝ) + 2 / 3) ^ 2 -
              Real.log ((n : ℝ) + 1 / 3) ^ 2) / 2 ∧
          (Real.log ((n : ℝ) + 2 / 3) ^ 2 -
              Real.log ((n : ℝ) + 1 / 3) ^ 2) / 2 ≤
            Real.log ((n : ℝ) + 1 / 3) / ((n : ℝ) + 1 / 3) +
              (((n : ℝ) + 1 / 3)⁻¹) ^ 2 := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    let y : ℝ := (n : ℝ) + 1 / 3
    let z : ℝ := (n : ℝ) + 2 / 3
    have hy1 : 1 ≤ y := by
      dsimp [y]
      linarith
    have hy0 : 0 < y := by linarith
    have hyz : y ≤ z := by
      dsimp [y, z]
      linarith
    have hz0 : 0 < z := lt_of_lt_of_le hy0 hyz
    have hly : 0 ≤ Real.log y := Real.log_nonneg hy1
    have hd : 0 ≤ Real.log z - Real.log y :=
      sub_nonneg.mpr (Real.log_le_log hy0 hyz)
    have hlz : 0 ≤ Real.log z := by linarith
    have hi0 : 0 ≤ y⁻¹ := inv_nonneg.mpr hy0.le
    have ht := Real.log_le_sub_one_of_pos (div_pos hz0 hy0)
    rw [Real.log_div (ne_of_gt hz0) (ne_of_gt hy0)] at ht
    have hratio : z / y - 1 = (1 / 3 : ℝ) * y⁻¹ := by
      rw [show z = y + 1 / 3 by dsimp [y, z]; ring]
      field_simp [ne_of_gt hy0]
      ring
    rw [hratio] at ht
    have hu : Real.log z - Real.log y ≤ y⁻¹ := by
      linarith only [ht, hi0]
    have hmul :
        0 ≤ Real.log y * (y⁻¹ - (Real.log z - Real.log y)) :=
      mul_nonneg hly (sub_nonneg.mpr hu)
    have hsq :
        0 ≤
          (y⁻¹ - (Real.log z - Real.log y)) *
            (y⁻¹ + (Real.log z - Real.log y)) :=
      mul_nonneg (sub_nonneg.mpr hu) (add_nonneg hi0 hd)
    constructor
    · change 0 ≤ (Real.log z ^ 2 - Real.log y ^ 2) / 2
      nlinarith only [mul_nonneg hd (add_nonneg hlz hly)]
    · change
        (Real.log z ^ 2 - Real.log y ^ 2) / 2 ≤
          Real.log y / y + (y⁻¹) ^ 2
      rw [div_eq_mul_inv (Real.log y) y]
      nlinarith only [hmul, hsq, sq_nonneg (y⁻¹)]
  exact squeeze_zero'
    (hb.mono fun _ h => h.1)
    (hb.mono fun _ h => h.2)
    hlim

/-- The Taylor polynomial of degree twelve of `log (1 + t)`. -/
private noncomputable def stieltjesLogPoly (t : ℝ) : ℝ :=
  t - t ^ 2 / 2 + t ^ 3 / 3 - t ^ 4 / 4 + t ^ 5 / 5 - t ^ 6 / 6 + t ^ 7 / 7 - t ^ 8 / 8 + t ^ 9 / 9 -
    t ^ 10 / 10 + t ^ 11 / 11 - t ^ 12 / 12

private theorem abs_log_one_add_sub_stieltjesLogPoly_le {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ 1 / 10) :
    |Real.log (1 + t) - stieltjesLogPoly t| ≤ 10 / 9 * t ^ 13 := by
  have habs : |-t| = t := by rw [abs_neg, abs_of_nonneg ht0]
  have h := Real.abs_log_sub_add_sum_range_le (x := -t) (by rw [habs]; linarith) 12
  rw [habs, sub_neg_eq_add] at h
  have hs : (∑ i ∈ Finset.range 12, (-t) ^ (i + 1) / ((i : ℝ) + 1)) = -stieltjesLogPoly t := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, stieltjesLogPoly]
    push_cast
    ring
  rw [hs, neg_add_eq_sub] at h
  refine h.trans ?_
  rw [div_le_iff₀ (by linarith)]
  nlinarith [pow_nonneg ht0 13, mul_nonneg (pow_nonneg ht0 13) (sub_nonneg.mpr ht)]

private theorem stieltjesResidual_logCoeff {y : ℝ} (hy : 0 ≤ y) :
    (-1 / (3 * (10 + y)) + 2 / (81 * (10 + y) ^ 3) - 2 / (243 * (10 + y) ^ 5) + 14 / (2187 * (10 + y) ^ 7) -
        1618 / (177147 * (10 + y) ^ 9) + 1 / (3 * (11 + y)) - 2 / (81 * (11 + y) ^ 3) + 2 / (243 * (11 + y)
          ^ 5) -
        14 / (2187 * (11 + y) ^ 7) + 1618 / (177147 * (11 + y) ^ 9) - 1 / (10 + y + 2 / 3) + 1 / (10 + y + 1
          / 3)) =
      -((365706 * y ^ 8 + 30719304 * y ^ 7 + 1129032888 * y ^ 6 + 23713826220 * y ^ 5 + 311325393384 * y ^ 4
        + 2616045371856 * y ^ 3 + 13740224785128 * y ^ 2 + 41242231525446 * y + 54163448760896) /
        (177147 * (10 + y) ^ 9 * (11 + y) ^ 9 * (3 * y + 31) * (3 * y + 32))) := by
  have h10 : 10 + y ≠ 0 := by positivity
  have h11 : 11 + y ≠ 0 := by positivity
  have h31 : 3 * y + 31 ≠ 0 := by positivity
  have h32 : 3 * y + 32 ≠ 0 := by positivity
  rw [show 10 + y + 2 / 3 = (3 * y + 32) / 3 by ring, show 10 + y + 1 / 3 = (3 * y + 31) / 3 by ring]
  field_simp
  ring

private theorem stieltjesResidual_shiftCoeff {y : ℝ} (hy : 0 ≤ y) :
    (1 / (3 * (11 + y)) - 2 / (81 * (11 + y) ^ 3) + 2 / (243 * (11 + y) ^ 5) - 14 / (2187 * (11 + y) ^ 7) +
        1618 / (177147 * (11 + y) ^ 9)) =
      (59049 * y ^ 8 + 5196312 * y ^ 7 + 200053638 * y ^ 6 + 4400987580 * y ^ 5 + 60509611278 * y ^ 4 +
        532438056216 * y ^ 3 + 2928089815056 * y ^ 2 + 9201364798032 * y + 12649949967337) / (177147 * (11 +
        y) ^ 9) := by
  have h11 : 11 + y ≠ 0 := by positivity
  field_simp
  ring

private theorem stieltjesResidual_upper {y : ℝ} (hy : 0 ≤ y) :
    (1 / (200 * (10 + y) ^ 10) - 1 / (200 * (11 + y) ^ 10)) -
        (-(2 * (3 / 2)) / (81 * (10 + y) ^ 3) + 2 * (25 / 12) / (243 * (10 + y) ^ 5) - 14 * (49 / 20) /
          (2187 * (10 + y) ^ 7) + 1618 * (761 / 280) / (177147 * (10 + y) ^ 9) -
        (-(2 * (3 / 2)) / (81 * (11 + y) ^ 3) + 2 * (25 / 12) / (243 * (11 + y) ^ 5) - 14 * (49 / 20) /
          (2187 * (11 + y) ^ 7) + 1618 * (761 / 280) / (177147 * (11 + y) ^ 9))) -
        1 / (10 + y + 1 / 3) * (stieltjesLogPoly (1 / 3 / (10 + y)) + 10 / 9 * (1 / 3 / (10 + y)) ^ 13) +
        1 / (10 + y + 2 / 3) * (stieltjesLogPoly (2 / 3 / (10 + y)) - 10 / 9 * (2 / 3 / (10 + y)) ^ 13) -
        (1 / (3 * (11 + y)) - 2 / (81 * (11 + y) ^ 3) + 2 / (243 * (11 + y) ^ 5) - 14 / (2187 * (11 + y) ^ 7) +
        1618 / (177147 * (11 + y) ^ 9)) *
          (stieltjesLogPoly (1 / (10 + y)) + 10 / 9 * (1 / (10 + y)) ^ 13) -
        (-1 / (3 * (10 + y)) + 2 / (81 * (10 + y) ^ 3) - 2 / (243 * (10 + y) ^ 5) + 14 / (2187 * (10 + y) ^ 7) -
        1618 / (177147 * (10 + y) ^ 9) + 1 / (3 * (11 + y)) - 2 / (81 * (11 + y) ^ 3) + 2 / (243 * (11 + y)
          ^ 5) -
        14 / (2187 * (11 + y) ^ 7) + 1618 / (177147 * (11 + y) ^ 9) - 1 / (10 + y + 2 / 3) + 1 / (10 + y + 1
          / 3)) * (23 / 10) =
      (33145975170 * y ^ 14 + 4713274438785 * y ^ 13 + 311180282892765 * y ^ 12 + 12643188163057080 * y ^ 11
        + 353164255326587174 * y ^ 10 + 7174454974488377614 * y ^ 9 + 109306474049590022412 * y ^ 8 +
        1268739001677084253185 * y ^ 7 + 11273649151960410417285 * y ^ 6 + 76310289887939349081267 * y ^ 5 +
        387309997552430348705607 * y ^ 4 + 1429191826185851841861486 * y ^ 3 + 3624173459942458270176480 * y
        ^ 2 + 5652407140671196156454800 * y + 4090126225678091268032000) /
        (73657722600 * (10 + y) ^ 13 * (11 + y) ^ 10 * (3 * y + 31) * (3 * y + 32)) := by
  have h10 : 10 + y ≠ 0 := by positivity
  have h11 : 11 + y ≠ 0 := by positivity
  have h31 : 3 * y + 31 ≠ 0 := by positivity
  have h32 : 3 * y + 32 ≠ 0 := by positivity
  rw [show 10 + y + 2 / 3 = (3 * y + 32) / 3 by ring, show 10 + y + 1 / 3 = (3 * y + 31) / 3 by ring]
  simp only [stieltjesLogPoly]
  field_simp
  ring

private theorem stieltjesResidual_lower {y : ℝ} (hy : 0 ≤ y) :
    (1 / (200 * (10 + y) ^ 10) - 1 / (200 * (11 + y) ^ 10)) +
        (-(2 * (3 / 2)) / (81 * (10 + y) ^ 3) + 2 * (25 / 12) / (243 * (10 + y) ^ 5) - 14 * (49 / 20) /
          (2187 * (10 + y) ^ 7) + 1618 * (761 / 280) / (177147 * (10 + y) ^ 9) -
        (-(2 * (3 / 2)) / (81 * (11 + y) ^ 3) + 2 * (25 / 12) / (243 * (11 + y) ^ 5) - 14 * (49 / 20) /
          (2187 * (11 + y) ^ 7) + 1618 * (761 / 280) / (177147 * (11 + y) ^ 9))) +
        1 / (10 + y + 1 / 3) * (stieltjesLogPoly (1 / 3 / (10 + y)) - 10 / 9 * (1 / 3 / (10 + y)) ^ 13) -
        1 / (10 + y + 2 / 3) * (stieltjesLogPoly (2 / 3 / (10 + y)) + 10 / 9 * (2 / 3 / (10 + y)) ^ 13) +
        (1 / (3 * (11 + y)) - 2 / (81 * (11 + y) ^ 3) + 2 / (243 * (11 + y) ^ 5) - 14 / (2187 * (11 + y) ^ 7) +
        1618 / (177147 * (11 + y) ^ 9)) *
          (stieltjesLogPoly (1 / (10 + y)) - 10 / 9 * (1 / (10 + y)) ^ 13) +
        (-1 / (3 * (10 + y)) + 2 / (81 * (10 + y) ^ 3) - 2 / (243 * (10 + y) ^ 5) + 14 / (2187 * (10 + y) ^ 7) -
        1618 / (177147 * (10 + y) ^ 9) + 1 / (3 * (11 + y)) - 2 / (81 * (11 + y) ^ 3) + 2 / (243 * (11 + y)
          ^ 5) -
        14 / (2187 * (11 + y) ^ 7) + 1618 / (177147 * (11 + y) ^ 9) - 1 / (10 + y + 2 / 3) + 1 / (10 + y + 1
          / 3)) *
          (1303 / 1000 + (10 + y) / 10) =
      (89699598450 * y ^ 14 + 14394653321103 * y ^ 13 + 1063099735181055 * y ^ 12 + 47960699321554416 * y ^
        11 + 1478207488535109754 * y ^ 10 + 32954895730459004882 * y ^ 9 + 548402460362657245080 * y ^ 8 +
        6923926934389063695597 * y ^ 7 + 66679126407896712662307 * y ^ 6 + 487592422719414962821041 * y ^ 5
        + 2665920598880684527011603 * y ^ 4 + 10570785091361699352574350 * y ^ 3 +
        28741165953589876873348200 * y ^ 2 + 47972119635369802258676000 * y + 37090490667584159597440000) /
        (368288613000 * (10 + y) ^ 13 * (11 + y) ^ 10 * (3 * y + 31) * (3 * y + 32)) := by
  have h10 : 10 + y ≠ 0 := by positivity
  have h11 : 11 + y ≠ 0 := by positivity
  have h31 : 3 * y + 31 ≠ 0 := by positivity
  have h32 : 3 * y + 32 ≠ 0 := by positivity
  rw [show 10 + y + 2 / 3 = (3 * y + 32) / 3 by ring, show 10 + y + 1 / 3 = (3 * y + 31) / 3 by ring]
  simp only [stieltjesLogPoly]
  field_simp
  ring

/-- The estimate with the four logarithms as free numbers in their intervals. -/
private theorem stieltjesResidual_bound {y L l₁ l₂ l₃ : ℝ} (hy : 0 ≤ y)
    (hL : 23 / 10 ≤ L) (hL' : L ≤ 1303 / 1000 + (10 + y) / 10)
    (h₁ : |l₁ - stieltjesLogPoly (1 / 3 / (10 + y))| ≤ 10 / 9 * (1 / 3 / (10 + y)) ^ 13)
    (h₂ : |l₂ - stieltjesLogPoly (2 / 3 / (10 + y))| ≤ 10 / 9 * (2 / 3 / (10 + y)) ^ 13)
    (h₃ : |l₃ - stieltjesLogPoly (1 / (10 + y))| ≤ 10 / 9 * (1 / (10 + y)) ^ 13) :
    |(-L / (3 * (10 + y)) + 2 * (L - 3 / 2) / (81 * (10 + y) ^ 3) - 2 * (L - 25 / 12) / (243 * (10 + y) ^ 5) +
      14 * (L - 49 / 20) / (2187 * (10 + y) ^ 7) - 1618 * (L - 761 / 280) / (177147 * (10 + y) ^ 9)) -
      (-(L + l₃) / (3 * (11 + y)) + 2 * ((L + l₃) - 3 / 2) / (81 * (11 + y) ^ 3) - 2 * ((L + l₃) - 25 / 12)
        / (243 * (11 + y) ^ 5) +
      14 * ((L + l₃) - 49 / 20) / (2187 * (11 + y) ^ 7) - 1618 * ((L + l₃) - 761 / 280) / (177147 * (11 + y)
        ^ 9)) -
      ((L + l₂) / (10 + y + 2 / 3) - (L + l₁) / (10 + y + 1 / 3))| ≤
    1 / (200 * (10 + y) ^ 10) - 1 / (200 * (11 + y) ^ 10) := by
  have hk := stieltjesResidual_logCoeff hy
  have hc := stieltjesResidual_shiftCoeff hy
  have hu := stieltjesResidual_upper hy
  have hl := stieltjesResidual_lower hy
  have hR : (-L / (3 * (10 + y)) + 2 * (L - 3 / 2) / (81 * (10 + y) ^ 3) - 2 * (L - 25 / 12) / (243 * (10 +
    y) ^ 5) +
      14 * (L - 49 / 20) / (2187 * (10 + y) ^ 7) - 1618 * (L - 761 / 280) / (177147 * (10 + y) ^ 9)) -
      (-(L + l₃) / (3 * (11 + y)) + 2 * ((L + l₃) - 3 / 2) / (81 * (11 + y) ^ 3) - 2 * ((L + l₃) - 25 / 12)
        / (243 * (11 + y) ^ 5) +
      14 * ((L + l₃) - 49 / 20) / (2187 * (11 + y) ^ 7) - 1618 * ((L + l₃) - 761 / 280) / (177147 * (11 + y)
        ^ 9)) -
      ((L + l₂) / (10 + y + 2 / 3) - (L + l₁) / (10 + y + 1 / 3)) =
      (-1 / (3 * (10 + y)) + 2 / (81 * (10 + y) ^ 3) - 2 / (243 * (10 + y) ^ 5) + 14 / (2187 * (10 + y) ^ 7) -
        1618 / (177147 * (10 + y) ^ 9) + 1 / (3 * (11 + y)) - 2 / (81 * (11 + y) ^ 3) + 2 / (243 * (11 + y)
          ^ 5) -
        14 / (2187 * (11 + y) ^ 7) + 1618 / (177147 * (11 + y) ^ 9) - 1 / (10 + y + 2 / 3) + 1 / (10 + y + 1
          / 3)) * L +
        1 / (10 + y + 1 / 3) * l₁ - 1 / (10 + y + 2 / 3) * l₂ +
        (1 / (3 * (11 + y)) - 2 / (81 * (11 + y) ^ 3) + 2 / (243 * (11 + y) ^ 5) - 14 / (2187 * (11 + y) ^ 7) +
        1618 / (177147 * (11 + y) ^ 9)) * l₃ +
        (-(2 * (3 / 2)) / (81 * (10 + y) ^ 3) + 2 * (25 / 12) / (243 * (10 + y) ^ 5) - 14 * (49 / 20) /
          (2187 * (10 + y) ^ 7) + 1618 * (761 / 280) / (177147 * (10 + y) ^ 9) -
        (-(2 * (3 / 2)) / (81 * (11 + y) ^ 3) + 2 * (25 / 12) / (243 * (11 + y) ^ 5) - 14 * (49 / 20) /
          (2187 * (11 + y) ^ 7) + 1618 * (761 / 280) / (177147 * (11 + y) ^ 9))) := by
    ring
  rw [hR]
  have hk0 : (-1 / (3 * (10 + y)) + 2 / (81 * (10 + y) ^ 3) - 2 / (243 * (10 + y) ^ 5) + 14 / (2187 * (10 +
    y) ^ 7) -
        1618 / (177147 * (10 + y) ^ 9) + 1 / (3 * (11 + y)) - 2 / (81 * (11 + y) ^ 3) + 2 / (243 * (11 + y)
          ^ 5) -
        14 / (2187 * (11 + y) ^ 7) + 1618 / (177147 * (11 + y) ^ 9) - 1 / (10 + y + 2 / 3) + 1 / (10 + y + 1
          / 3)) ≤ 0 := by
    rw [hk]
    exact neg_nonpos.mpr (by positivity)
  have hc0 : 0 ≤ (1 / (3 * (11 + y)) - 2 / (81 * (11 + y) ^ 3) + 2 / (243 * (11 + y) ^ 5) - 14 / (2187 * (11
    + y) ^ 7) +
        1618 / (177147 * (11 + y) ^ 9)) := by
    rw [hc]
    positivity
  have hu0 := hu.symm ▸ (show 0 ≤ (33145975170 * y ^ 14 + 4713274438785 * y ^ 13 + 311180282892765 * y ^ 12
    + 12643188163057080 * y ^ 11 + 353164255326587174 * y ^ 10 + 7174454974488377614 * y ^ 9 +
    109306474049590022412 * y ^ 8 + 1268739001677084253185 * y ^ 7 + 11273649151960410417285 * y ^ 6 +
    76310289887939349081267 * y ^ 5 + 387309997552430348705607 * y ^ 4 + 1429191826185851841861486 * y ^ 3 +
    3624173459942458270176480 * y ^ 2 + 5652407140671196156454800 * y + 4090126225678091268032000) /
        (73657722600 * (10 + y) ^ 13 * (11 + y) ^ 10 * (3 * y + 31) * (3 * y + 32)) by positivity)
  have hl0 := hl.symm ▸ (show 0 ≤ (89699598450 * y ^ 14 + 14394653321103 * y ^ 13 + 1063099735181055 * y ^
    12 + 47960699321554416 * y ^ 11 + 1478207488535109754 * y ^ 10 + 32954895730459004882 * y ^ 9 +
    548402460362657245080 * y ^ 8 + 6923926934389063695597 * y ^ 7 + 66679126407896712662307 * y ^ 6 +
    487592422719414962821041 * y ^ 5 + 2665920598880684527011603 * y ^ 4 + 10570785091361699352574350 * y ^
    3 + 28741165953589876873348200 * y ^ 2 + 47972119635369802258676000 * y + 37090490667584159597440000) /
        (368288613000 * (10 + y) ^ 13 * (11 + y) ^ 10 * (3 * y + 31) * (3 * y + 32)) by positivity)
  have hp1 : 0 ≤ 1 / (10 + y + 1 / 3) := by positivity
  have hp2 : 0 ≤ 1 / (10 + y + 2 / 3) := by positivity
  clear hk hc hu hl hR
  generalize (-1 / (3 * (10 + y)) + 2 / (81 * (10 + y) ^ 3) - 2 / (243 * (10 + y) ^ 5) + 14 / (2187 * (10 +
    y) ^ 7) -
        1618 / (177147 * (10 + y) ^ 9) + 1 / (3 * (11 + y)) - 2 / (81 * (11 + y) ^ 3) + 2 / (243 * (11 + y)
          ^ 5) -
        14 / (2187 * (11 + y) ^ 7) + 1618 / (177147 * (11 + y) ^ 9) - 1 / (10 + y + 2 / 3) + 1 / (10 + y + 1
          / 3)) = cL at *
  generalize (1 / (3 * (11 + y)) - 2 / (81 * (11 + y) ^ 3) + 2 / (243 * (11 + y) ^ 5) - 14 / (2187 * (11 +
    y) ^ 7) +
        1618 / (177147 * (11 + y) ^ 9)) = c₃ at *
  generalize (-(2 * (3 / 2)) / (81 * (10 + y) ^ 3) + 2 * (25 / 12) / (243 * (10 + y) ^ 5) - 14 * (49 / 20) /
    (2187 * (10 + y) ^ 7) + 1618 * (761 / 280) / (177147 * (10 + y) ^ 9) -
        (-(2 * (3 / 2)) / (81 * (11 + y) ^ 3) + 2 * (25 / 12) / (243 * (11 + y) ^ 5) - 14 * (49 / 20) /
          (2187 * (11 + y) ^ 7) + 1618 * (761 / 280) / (177147 * (11 + y) ^ 9))) = r₀ at *
  generalize 1 / (10 + y + 1 / 3) = c₁ at *
  generalize 1 / (10 + y + 2 / 3) = c₂ at *
  generalize (1 / (200 * (10 + y) ^ 10) - 1 / (200 * (11 + y) ^ 10)) = B at *
  generalize stieltjesLogPoly (1 / 3 / (10 + y)) = p₁ at *
  generalize stieltjesLogPoly (2 / 3 / (10 + y)) = p₂ at *
  generalize stieltjesLogPoly (1 / (10 + y)) = p₃ at *
  generalize 10 / 9 * (1 / 3 / (10 + y)) ^ 13 = e₁ at *
  generalize 10 / 9 * (2 / 3 / (10 + y)) ^ 13 = e₂ at *
  generalize 10 / 9 * (1 / (10 + y)) ^ 13 = e₃ at *
  rw [abs_le] at h₁ h₂ h₃ ⊢
  constructor
  · linarith [mul_nonneg (neg_nonneg.mpr hk0) (sub_nonneg.mpr hL'), mul_nonneg hp1 (sub_nonneg.mpr h₁.1),
      mul_nonneg hp2 (sub_nonneg.mpr h₂.2), mul_nonneg hc0 (sub_nonneg.mpr h₃.1)]
  · linarith [mul_nonneg (neg_nonneg.mpr hk0) (sub_nonneg.mpr hL), mul_nonneg hp1 (sub_nonneg.mpr h₁.2),
      mul_nonneg hp2 (sub_nonneg.mpr h₂.1), mul_nonneg hc0 (sub_nonneg.mpr h₃.2)]

/-- A summable, telescoping majorant for the local error of the tail model. -/
private theorem stieltjesDifferenceTailModel_residual_le
    (k : ℕ) (hk : 10 ≤ k) :
    |stieltjesDifferenceTailModel (k : ℝ) -
        stieltjesDifferenceTailModel ((k : ℝ) + 1) -
        stieltjesDifferenceTerm k| ≤
      1 / (200 * (k : ℝ) ^ 10) -
        1 / (200 * ((k : ℝ) + 1) ^ 10) := by
  have hk' : (10 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  obtain ⟨y, hky⟩ : ∃ y : ℝ, (k : ℝ) = 10 + y := ⟨(k : ℝ) - 10, by ring⟩
  have hy : 0 ≤ y := by linarith
  have hpos : (0 : ℝ) < 10 + y := by linarith
  have h10 : Real.log (10 : ℝ) = Real.log 2 + Real.log 5 := by
    rw [show (10 : ℝ) = 2 * 5 by norm_num,
      Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by norm_num : (5 : ℝ) ≠ 0)]
  have hlo2 := stieltjes_log_two_mem.1
  have hhi2 := stieltjes_log_two_mem.2
  have hlo5 := stieltjes_log_five_mem.1
  have hhi5 := stieltjes_log_five_mem.2
  have hL : 23 / 10 ≤ Real.log (10 + y) := by
    have := Real.log_le_log (by norm_num : (0 : ℝ) < 10) (by linarith : (10 : ℝ) ≤ 10 + y)
    linarith
  have hL' : Real.log (10 + y) ≤ 1303 / 1000 + (10 + y) / 10 := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (10 + y) / 10)
    rw [Real.log_div hpos.ne' (by norm_num)] at this
    linarith
  have hlog : ∀ a : ℝ, 0 ≤ a → Real.log (10 + y + a) = Real.log (10 + y) + Real.log (1 + a / (10 + y)) := by
    intro a ha
    rw [← Real.log_mul hpos.ne' (by positivity)]
    congr 1
    field_simp
  have hsmall : ∀ a : ℝ, 0 ≤ a → a ≤ 1 → a / (10 + y) ≤ 1 / 10 := by
    intro a ha ha1
    rw [div_le_div_iff₀ hpos (by norm_num)]
    linarith
  have h := stieltjesResidual_bound hy hL hL'
    (abs_log_one_add_sub_stieltjesLogPoly_le (by positivity) (hsmall (1 / 3) (by norm_num) (by norm_num)))
    (abs_log_one_add_sub_stieltjesLogPoly_le (by positivity) (hsmall (2 / 3) (by norm_num) (by norm_num)))
    (abs_log_one_add_sub_stieltjesLogPoly_le (by positivity) (hsmall 1 (by norm_num) le_rfl))
  rw [← hlog _ (by norm_num), ← hlog _ (by norm_num), ← hlog _ (by norm_num)] at h
  rw [show (11 : ℝ) + y = 10 + y + 1 by ring] at h
  rw [stieltjesDifferenceTailModel, stieltjesDifferenceTailModel, stieltjesDifferenceTerm, hky]
  exact h

/-- The local majorant telescopes without an infinite-sum interchange. -/
private theorem stieltjesDifferencePrefix_model_bound
    (n : ℕ) (hn : 10 ≤ n) :
    |stieltjesDifferencePrefix n + stieltjesDifferenceTailModel (n : ℝ) -
        (stieltjesDifferencePrefix 10 + stieltjesDifferenceTailModel 10)| ≤
      1 / (200 * (10 : ℝ) ^ 10) -
        1 / (200 * (n : ℝ) ^ 10) := by
  induction n, hn using Nat.le_induction with
  | base =>
      norm_num
  | succ n hn ih =>
      have ht := stieltjesDifferenceTailModel_residual_le n hn
      have hid :
          stieltjesDifferencePrefix (n + 1) +
              stieltjesDifferenceTailModel ((n + 1 : ℕ) : ℝ) -
              (stieltjesDifferencePrefix 10 + stieltjesDifferenceTailModel 10) =
            (stieltjesDifferencePrefix n +
                stieltjesDifferenceTailModel (n : ℝ) -
                (stieltjesDifferencePrefix 10 + stieltjesDifferenceTailModel 10)) -
              (stieltjesDifferenceTailModel (n : ℝ) -
                stieltjesDifferenceTailModel ((n : ℝ) + 1) -
                stieltjesDifferenceTerm n) := by
        rw [stieltjesDifferencePrefix_succ, Nat.cast_add, Nat.cast_one]
        ring
      have habs :
          |(stieltjesDifferencePrefix n +
                stieltjesDifferenceTailModel (n : ℝ) -
                (stieltjesDifferencePrefix 10 + stieltjesDifferenceTailModel 10)) -
              (stieltjesDifferenceTailModel (n : ℝ) -
                stieltjesDifferenceTailModel ((n : ℝ) + 1) -
                stieltjesDifferenceTerm n)| ≤
            |stieltjesDifferencePrefix n +
                stieltjesDifferenceTailModel (n : ℝ) -
                (stieltjesDifferencePrefix 10 + stieltjesDifferenceTailModel 10)| +
              |stieltjesDifferenceTailModel (n : ℝ) -
                stieltjesDifferenceTailModel ((n : ℝ) + 1) -
                stieltjesDifferenceTerm n| := by
        exact stieltjes_abs_sub_le _ _
      rw [hid]
      simp only [Nat.cast_add, Nat.cast_one]
      linarith only [habs, ih, ht]

/-- The analytic error of the corrected finite sum at `N = 10`. -/
private theorem eventually_stieltjesDifferenceApprox_sub_model_le :
    ∀ᶠ n in atTop,
      |stieltjesDifferenceApprox n -
        (stieltjesDifferencePrefix 10 + stieltjesDifferenceTailModel 10)| ≤
          1 / 10 ^ 12 := by
  have hp :
      Tendsto
        (fun n : ℕ => stieltjesDifferenceTailModel ((n : ℝ) + 1))
        atTop (𝓝 0) :=
    tendsto_stieltjesDifferenceTailModel.comp
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have hz :
      Tendsto
        (fun n : ℕ =>
          stieltjesDifferenceTailModel ((n : ℝ) + 1) +
            (Real.log ((n : ℝ) + 2 / 3) ^ 2 -
              Real.log ((n : ℝ) + 1 / 3) ^ 2) / 2)
        atTop (𝓝 0) := by
    simpa only [add_zero] using
      hp.add tendsto_stieltjesDifferenceLogCorrection
  have hzabs :
      Tendsto
        (fun n : ℕ =>
          |stieltjesDifferenceTailModel ((n : ℝ) + 1) +
            (Real.log ((n : ℝ) + 2 / 3) ^ 2 -
              Real.log ((n : ℝ) + 1 / 3) ^ 2) / 2|)
        atTop (𝓝 0) := by
    simpa only [abs_zero] using hz.abs
  have hs :
      ∀ᶠ n : ℕ in atTop,
        |stieltjesDifferenceTailModel ((n : ℝ) + 1) +
          (Real.log ((n : ℝ) + 2 / 3) ^ 2 -
            Real.log ((n : ℝ) + 1 / 3) ^ 2) / 2| <
          (1 : ℝ) / (2 * 10 ^ 12) :=
    hzabs.eventually (Iio_mem_nhds (by norm_num))
  filter_upwards [hs, eventually_ge_atTop (10 : ℕ)] with n hs hn
  have hb := stieltjesDifferencePrefix_model_bound (n + 1) (by omega)
  have hw : 0 ≤ 1 / (200 * (((n + 1 : ℕ) : ℝ)) ^ 10) := by
    positivity
  have hc :
      (1 : ℝ) / (200 * 10 ^ 10) = 1 / (2 * 10 ^ 12) := by
    norm_num
  have hb' :
      |stieltjesDifferencePrefix (n + 1) +
          stieltjesDifferenceTailModel ((n : ℝ) + 1) -
          (stieltjesDifferencePrefix 10 + stieltjesDifferenceTailModel 10)| ≤
        (1 : ℝ) / (2 * 10 ^ 12) := by
    simpa only [Nat.cast_add, Nat.cast_one, hc] using
      hb.trans (sub_le_self _ hw)
  have hid :
      stieltjesDifferenceApprox n -
          (stieltjesDifferencePrefix 10 + stieltjesDifferenceTailModel 10) =
        (stieltjesDifferencePrefix (n + 1) +
            stieltjesDifferenceTailModel ((n : ℝ) + 1) -
            (stieltjesDifferencePrefix 10 + stieltjesDifferenceTailModel 10)) -
          (stieltjesDifferenceTailModel ((n : ℝ) + 1) +
            (Real.log ((n : ℝ) + 2 / 3) ^ 2 -
              Real.log ((n : ℝ) + 1 / 3) ^ 2) / 2) := by
    unfold stieltjesDifferenceApprox
    ring
  rw [hid]
  calc
    |(stieltjesDifferencePrefix (n + 1) +
          stieltjesDifferenceTailModel ((n : ℝ) + 1) -
          (stieltjesDifferencePrefix 10 + stieltjesDifferenceTailModel 10)) -
        (stieltjesDifferenceTailModel ((n : ℝ) + 1) +
          (Real.log ((n : ℝ) + 2 / 3) ^ 2 -
            Real.log ((n : ℝ) + 1 / 3) ^ 2) / 2)| ≤
        |stieltjesDifferencePrefix (n + 1) +
            stieltjesDifferenceTailModel ((n : ℝ) + 1) -
            (stieltjesDifferencePrefix 10 + stieltjesDifferenceTailModel 10)| +
          |stieltjesDifferenceTailModel ((n : ℝ) + 1) +
            (Real.log ((n : ℝ) + 2 / 3) ^ 2 -
              Real.log ((n : ℝ) + 1 / 3) ^ 2) / 2| := by
      exact stieltjes_abs_sub_le _ _
    _ ≤ 1 / 10 ^ 12 := by
      norm_num at hb' hs ⊢
      linarith only [hb', hs]

/-- A rational enclosure for the normalized finite sums. -/
private theorem eventually_stieltjesDifferenceApprox_mem :
    ∀ᶠ n in atTop,
      stieltjesDifferenceApprox n ∈
        Icc (2.66065123162 : ℝ) 2.66065123164 := by
  filter_upwards [eventually_stieltjesDifferenceApprox_sub_model_le] with n hn
  rcases abs_le.mp hn with ⟨hlo, hhi⟩
  rcases stieltjesDifferenceModel_ten_mem with ⟨hml, hmu⟩
  constructor <;> norm_num at hlo hhi ⊢ <;>
    linarith only [hlo, hhi, hml, hmu]

theorem abs_stieltjesOne_sub_lt :
    |stieltjesOne (2 / 3) - stieltjesOne (1 / 3) - 2.66065123163| < 1 / 10 ^ 10 := by
  have hb :
      stieltjesOne (2 / 3) - stieltjesOne (1 / 3) ∈
        Icc (2.66065123162 : ℝ) 2.66065123164 :=
    isClosed_Icc.mem_of_tendsto
      tendsto_stieltjesDifferenceApprox
      eventually_stieltjesDifferenceApprox_mem
  apply abs_lt.mpr
  constructor <;> norm_num <;> linarith [hb.1, hb.2]

end SphericalCrystallization
