-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SphericalCrystallization.Core.Basic
public import SphericalCrystallization.Theorems.T02_MellinEpstein
public import SphericalCrystallization.Theorems.T03_GaussianSaturation
public import SphericalCrystallization.Theorems.T05_DualFloorBoxDisc
public import SphericalCrystallization.Theorems.T06_RandomTiling
public import SphericalCrystallization.Theorems.T06_LatticeContinuity

/-! # The optimal energy for `-2 < s < d` and for the logarithm -/

@[expose] public section

namespace SphericalCrystallization

open scoped BigOperators Topology ENNReal Matrix Classical
open MeasureTheory Filter

/-! ### Exact 1D integration-by-parts identity for atomic minus Lebesgue signed measure -/

theorem t06_part1_box_ibp_1d (a b : ℝ) (f f' : ℝ → ℝ) (P : Finset ℝ)
    (hab : a ≤ b) (hP : ∀ p ∈ P, p ∈ Set.Icc a b)
    (hf'_cont : ContinuousOn f' (Set.Icc a b))
    (hderiv : ∀ x ∈ Set.Icc a b, HasDerivAt f (f' x) x) :
    (∑ p ∈ P, f p) - (∫ x in Set.Icc a b, f x) =
      f b * ((P.card : ℝ) - (b - a)) -
        ∫ x in Set.Icc a b, f' x * (((P.filter (fun p => p ≤ x)).card : ℝ) - (x - a)) := by
  have hf_cont : ContinuousOn f (Set.Icc a b) := fun x hx =>
    (hderiv x hx).continuousAt.continuousWithinAt
  have hint_f' : IntegrableOn f' (Set.Icc a b) :=
    hf'_cont.integrableOn_Icc
  have hint_f : IntegrableOn f (Set.Icc a b) :=
    hf_cont.integrableOn_Icc
  have hatomic : (∑ p ∈ P, f p) =
      f b * (P.card : ℝ) -
        ∫ x in Set.Icc a b, f' x * ((P.filter (fun p => p ≤ x)).card : ℝ) := by
    have hpt : ∀ p ∈ P, f b - f p =
        ∫ x in Set.Icc a b, f' x * (if p ≤ x then (1 : ℝ) else 0) := by
      intro p hp
      have hp_mem := hP p hp
      have hsub : Set.uIcc p b ⊆ Set.Icc a b := by
        rw [Set.uIcc_of_le hp_mem.2]
        exact Set.Icc_subset_Icc_left hp_mem.1
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x hx => hderiv x (hsub hx))
        ((hf'_cont.mono (Set.Icc_subset_Icc_left hp_mem.1)).intervalIntegrable_of_Icc hp_mem.2)
      rw [← hftc, intervalIntegral.integral_of_le hp_mem.2, ← integral_Icc_eq_integral_Ioc]
      have hind : (fun x : ℝ => f' x * (if p ≤ x then (1 : ℝ) else 0)) =
          (Set.Ici p).indicator f' := by
        ext x; by_cases h : p ≤ x <;> simp [h]
      rw [hind, setIntegral_indicator measurableSet_Ici,
        show Set.Icc a b ∩ Set.Ici p = Set.Icc p b by
          ext x; simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Ici]
          exact ⟨fun ⟨⟨_, h2⟩, h3⟩ => ⟨h3, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨hp_mem.1.trans h1, h2⟩, h1⟩⟩]
    have hint_p : ∀ p ∈ P, IntegrableOn (fun x : ℝ => f' x * (if p ≤ x then (1 : ℝ) else 0)) (Set.Icc a b) := by
      intro p _
      have hind : (fun x : ℝ => f' x * (if p ≤ x then (1 : ℝ) else 0)) =
          (Set.Ici p).indicator f' := by ext x; by_cases h : p ≤ x <;> simp [h]
      rw [hind]
      exact hint_f'.indicator measurableSet_Ici
    have hsum_eq : ∑ p ∈ P, (f b - f p) =
        ∫ x in Set.Icc a b, f' x * ((P.filter (fun p => p ≤ x)).card : ℝ) := by
      rw [Finset.sum_congr rfl hpt, ← integral_finsetSum _ hint_p]
      refine setIntegral_congr_fun measurableSet_Icc fun x _ => ?_
      rw [← Finset.mul_sum, Finset.card_filter, Nat.cast_sum]
      congr 1; refine Finset.sum_congr rfl fun p _ => by by_cases h : p ≤ x <;> simp [h]
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_comm (P.card : ℝ)] at hsum_eq
    linarith
  have hlebesgue : (∫ x in Set.Icc a b, f x) =
      f b * (b - a) - ∫ x in Set.Icc a b, f' x * (x - a) := by
    have hprod_deriv : ∀ x ∈ Set.uIcc a b,
        HasDerivAt (fun t : ℝ => (t - a) * f t) (f x + (x - a) * f' x) x := by
      intro x hx
      rw [Set.uIcc_of_le hab] at hx
      have h1 : HasDerivAt (fun t : ℝ => t - a) 1 x := (hasDerivAt_id x).sub_const a
      convert h1.mul (hderiv x hx) using 1; ring
    have hcont_rhs : ContinuousOn (fun x : ℝ => f x + (x - a) * f' x) (Set.Icc a b) :=
      hf_cont.add ((continuousOn_id.sub continuousOn_const).mul hf'_cont)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hprod_deriv
      (hcont_rhs.intervalIntegrable_of_Icc hab)
    simp only [sub_self, zero_mul, sub_zero] at hftc
    rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc] at hftc
    have hint_lin : IntegrableOn (fun x : ℝ => (x - a) * f' x) (Set.Icc a b) :=
      ((continuousOn_id.sub continuousOn_const).mul hf'_cont).integrableOn_Icc
    rw [integral_add hint_f hint_lin] at hftc
    have hcomm : (∫ x in Set.Icc a b, (x - a) * f' x) = ∫ x in Set.Icc a b, f' x * (x - a) :=
      setIntegral_congr_fun measurableSet_Icc fun x _ => mul_comm _ _
    rw [hcomm] at hftc
    linarith
  have hint_at : IntegrableOn (fun x : ℝ => f' x * ((P.filter (fun p => p ≤ x)).card : ℝ)) (Set.Icc a b) := by
    have heq : (fun x : ℝ => f' x * ((P.filter (fun p => p ≤ x)).card : ℝ)) =
        fun x => ∑ p ∈ P, f' x * (if p ≤ x then (1 : ℝ) else 0) := by
      ext x; rw [← Finset.mul_sum, Finset.card_filter, Nat.cast_sum]
      congr 1; refine Finset.sum_congr rfl fun p _ => by by_cases h : p ≤ x <;> simp [h]
    rw [heq]
    refine integrable_finsetSum P fun p _ => ?_
    have hind : (fun x : ℝ => f' x * (if p ≤ x then (1 : ℝ) else 0)) =
        (Set.Ici p).indicator f' := by ext x; by_cases h : p ≤ x <;> simp [h]
    rw [hind]
    exact hint_f'.indicator measurableSet_Ici
  have hint_leb : IntegrableOn (fun x : ℝ => f' x * (x - a)) (Set.Icc a b) :=
    (hf'_cont.mul (continuousOn_id.sub continuousOn_const)).integrableOn_Icc
  have hsub_int : (∫ x in Set.Icc a b, f' x * (((P.filter (fun p => p ≤ x)).card : ℝ) - (x - a))) =
      (∫ x in Set.Icc a b, f' x * ((P.filter (fun p => p ≤ x)).card : ℝ)) -
      (∫ x in Set.Icc a b, f' x * (x - a)) := by
    have hpt : (fun x : ℝ => f' x * (((P.filter (fun p => p ≤ x)).card : ℝ) - (x - a))) =
        fun x => f' x * ((P.filter (fun p => p ≤ x)).card : ℝ) - f' x * (x - a) := by
      ext x; ring
    rw [hpt, integral_sub hint_at hint_leb]
  rw [hatomic, hlebesgue, hsub_int]
  ring

/-! ### First-moment helpers and residual Mellin integrals -/

/-- First-moment upper bound on a probability space: if `f` is integrable and `∫ f ∂μ ≤ B`,
then there exists a valid `ω` with `f ω ≤ B`. -/
lemma exists_valid_le_of_integral_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {P : Ω → Prop} (hP : ∀ᵐ ω ∂μ, P ω)
    {f : Ω → ℝ} (hf : Integrable f μ) {B : ℝ} (hB : ∫ ω, f ω ∂μ ≤ B) :
    ∃ ω, P ω ∧ f ω ≤ B := by
  by_contra hall
  push Not at hall
  have hgt : ∀ᵐ ω ∂μ, 0 < f ω - B := hP.mono fun ω hω => sub_pos.mpr (hall ω hω)
  have hpos : 0 < ∫ ω, (f ω - B) ∂μ := by
    rw [integral_pos_iff_support_of_nonneg_ae (hgt.mono fun _ h => h.le) (hf.sub (integrable_const B))]
    have hsup_eq : Function.support (fun ω => f ω - B) =ᵐ[μ] (Set.univ : Set Ω) := by
      filter_upwards [hgt] with ω hω
      simp [Function.mem_support, hω.ne']
    rw [measure_congr hsup_eq, measure_univ]
    exact zero_lt_one
  rw [integral_sub hf (integrable_const B), integral_const, probReal_univ, one_smul] at hpos
  linarith

/-- First-moment lower bound on a probability space: if `f` is integrable and `B ≤ ∫ f ∂μ`,
then there exists a valid `ω` with `B ≤ f ω`. -/
lemma exists_valid_ge_of_integral_ge {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {P : Ω → Prop} (hP : ∀ᵐ ω ∂μ, P ω)
    {f : Ω → ℝ} (hf : Integrable f μ) {B : ℝ} (hB : B ≤ ∫ ω, f ω ∂μ) :
    ∃ ω, P ω ∧ B ≤ f ω := by
  have h1 : ∫ ω, (-f ω) ∂μ ≤ -B := by rw [integral_neg]; linarith
  rcases exists_valid_le_of_integral_le μ hP hf.neg h1 with ⟨ω, hω, hle⟩
  dsimp only [Pi.neg_apply] at hle
  exact ⟨ω, hω, by linarith⟩

/-- Residual Mellin integral bound for `-2 < s < 0`:
`∫ t in Ioi 0, t^(s/2 - 1) * min 1 (π t a^2) ≤ (1/(s/2 + 1) + 1/(-s/2)) * π^(-s/2) * a^(-s)`. -/
lemma residual_mellin_bound_neg {s : ℝ} (hs0 : -2 < s) (hs1 : s < 0) {a : ℝ} (ha : 0 ≤ a) :
    IntegrableOn (fun t : ℝ => t ^ (s / 2 - 1) * min 1 (Real.pi * t * a ^ 2)) (Set.Ioi 0) volume ∧
    (∫ t in Set.Ioi (0 : ℝ), t ^ (s / 2 - 1) * min 1 (Real.pi * t * a ^ 2)) ≤
      (1 / (s / 2 + 1) + 1 / (-(s / 2))) * Real.pi ^ (-(s / 2)) * a ^ (-s) := by
  have hq0 : -1 < s / 2 := by linarith
  have hq1 : s / 2 < 0 := by linarith
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hzero : ∀ t ∈ Set.Ioi (0 : ℝ), t ^ (s / 2 - 1) * min 1 (Real.pi * t * (0 : ℝ) ^ 2) = 0 := by
      intro t _; simp
    refine ⟨(integrableOn_zero : IntegrableOn (fun _ : ℝ => (0 : ℝ)) (Set.Ioi 0) volume).congr_fun
      (fun t ht => (hzero t ht).symm) measurableSet_Ioi, ?_⟩
    rw [setIntegral_congr_fun measurableSet_Ioi hzero, integral_zero]
    rw [Real.zero_rpow (by linarith : -s ≠ 0), mul_zero]
  · let t₀ : ℝ := (Real.pi * a ^ 2)⁻¹
    have ht₀_pos : 0 < t₀ := inv_pos.mpr (mul_pos Real.pi_pos (pow_pos ha_pos 2))
    have hcont : ContinuousOn (fun t : ℝ => t ^ (s / 2 - 1) * min 1 (Real.pi * t * a ^ 2)) (Set.Ioi 0) :=
      (continuousOn_id.rpow_const fun t ht => Or.inl ht.ne').mul
        (continuousOn_const.inf ((continuousOn_const.mul continuousOn_id).mul continuousOn_const))
    -- On `Ioc 0 t₀`: `t^(s/2 - 1) * min 1 (π t a^2) = (π a^2) * t^(s/2)`
    have h0_eq : ∀ t ∈ Set.Ioc (0 : ℝ) t₀,
        t ^ (s / 2 - 1) * min 1 (Real.pi * t * a ^ 2) = (Real.pi * a ^ 2) * t ^ (s / 2) := by
      intro t ht
      have hle : Real.pi * t * a ^ 2 ≤ 1 := by
        have h1 : t * (Real.pi * a ^ 2) ≤ 1 := (le_div_iff₀ (mul_pos Real.pi_pos (pow_pos ha_pos 2))).mp (by rw [one_div]; exact ht.2)
        linarith
      rw [min_eq_right hle]
      calc t ^ (s / 2 - 1) * (Real.pi * t * a ^ 2)
          = (Real.pi * a ^ 2) * (t ^ (s / 2 - 1) * t ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
        _ = (Real.pi * a ^ 2) * t ^ (s / 2) := by rw [← Real.rpow_add ht.1]; congr 2; ring
    -- On `Ioi t₀`: `t^(s/2 - 1) * min 1 (π t a^2) = t^(s/2 - 1)`
    have h1_eq : ∀ t ∈ Set.Ioi t₀,
        t ^ (s / 2 - 1) * min 1 (Real.pi * t * a ^ 2) = t ^ (s / 2 - 1) := by
      intro t ht
      have hge : 1 ≤ Real.pi * t * a ^ 2 := by
        have h1 : 1 ≤ t * (Real.pi * a ^ 2) := (inv_le_iff_one_le_mul₀ (mul_pos Real.pi_pos (pow_pos ha_pos 2))).mp ht.le
        linarith
      rw [min_eq_left hge, mul_one]
    have hint_0 : IntegrableOn (fun t : ℝ => (Real.pi * a ^ 2) * t ^ (s / 2)) (Set.Ioc 0 t₀) volume := by
      have h := intervalIntegral.intervalIntegrable_rpow' hq0 (a := 0) (b := t₀)
      exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht₀_pos.le).mp h).const_mul _
    have hint_1 : IntegrableOn (fun t : ℝ => t ^ (s / 2 - 1)) (Set.Ioi t₀) volume :=
      integrableOn_Ioi_rpow_of_lt (by linarith : s / 2 - 1 < -1) ht₀_pos
    have hint_0' : IntegrableOn (fun t : ℝ => t ^ (s / 2 - 1) * min 1 (Real.pi * t * a ^ 2)) (Set.Ioc 0 t₀) volume :=
      hint_0.congr_fun (fun t ht => (h0_eq t ht).symm) measurableSet_Ioc
    have hint_1' : IntegrableOn (fun t : ℝ => t ^ (s / 2 - 1) * min 1 (Real.pi * t * a ^ 2)) (Set.Ioi t₀) volume :=
      hint_1.congr_fun (fun t ht => (h1_eq t ht).symm) measurableSet_Ioi
    have hsplit : Set.Ioi (0 : ℝ) = Set.Ioc 0 t₀ ∪ Set.Ioi t₀ := (Set.Ioc_union_Ioi_eq_Ioi ht₀_pos.le).symm
    refine ⟨by rw [hsplit]; exact hint_0'.union hint_1', ?_⟩
    rw [hsplit, setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi hint_0' hint_1',
      setIntegral_congr_fun measurableSet_Ioc h0_eq, setIntegral_congr_fun measurableSet_Ioi h1_eq,
      integral_const_mul, ← intervalIntegral.integral_of_le ht₀_pos.le,
      integral_rpow (Or.inl hq0), Real.zero_rpow (by linarith), sub_zero,
      integral_Ioi_rpow_of_lt (by linarith : s / 2 - 1 < -1) ht₀_pos]
    have ht₀_pow : t₀ ^ (s / 2) = Real.pi ^ (-(s / 2)) * a ^ (-s) := by
      dsimp [t₀]
      rw [Real.inv_rpow (by positivity), Real.mul_rpow Real.pi_pos.le (sq_nonneg a),
        mul_inv, ← Real.rpow_neg Real.pi_pos.le, ← Real.rpow_neg (sq_nonneg a),
        ← Real.rpow_natCast a 2, ← Real.rpow_mul ha_pos.le]
      congr 2; push_cast; ring
    have ht₀_pow1 : (Real.pi * a ^ 2) * (t₀ ^ (s / 2 + 1) / (s / 2 + 1)) =
        (1 / (s / 2 + 1)) * (Real.pi ^ (-(s / 2)) * a ^ (-s)) := by
      rw [Real.rpow_add ht₀_pos, Real.rpow_one, ht₀_pow]
      have hcancel : (Real.pi * a ^ 2) * t₀ = 1 := mul_inv_cancel₀ (mul_pos Real.pi_pos (pow_pos ha_pos 2)).ne'
      calc (Real.pi * a ^ 2) * (Real.pi ^ (-(s / 2)) * a ^ (-s) * t₀ / (s / 2 + 1))
          = ((Real.pi * a ^ 2) * t₀) * (Real.pi ^ (-(s / 2)) * a ^ (-s) / (s / 2 + 1)) := by ring
        _ = 1 * (Real.pi ^ (-(s / 2)) * a ^ (-s) / (s / 2 + 1)) := by rw [hcancel]
        _ = (1 / (s / 2 + 1)) * (Real.pi ^ (-(s / 2)) * a ^ (-s)) := by ring
    have h2_eq : -t₀ ^ (s / 2 - 1 + 1) / (s / 2 - 1 + 1) =
        (1 / (-(s / 2))) * (Real.pi ^ (-(s / 2)) * a ^ (-s)) := by
      rw [show s / 2 - 1 + 1 = s / 2 by ring, ht₀_pow]
      field_simp [hq1.ne]
    rw [ht₀_pow1, h2_eq]; ring_nf; exact le_rfl

/-- Residual Mellin integral bound for `log` on `(0, 1]`:
`∫ t in Ioc 0 1, min 1 (π t a^2) / t ≤ 2 * √π * a`. -/
lemma residual_mellin_bound_log {a : ℝ} (ha : 0 ≤ a) :
    IntegrableOn (fun t : ℝ => min 1 (Real.pi * t * a ^ 2) / t) (Set.Ioc 0 1) volume ∧
    (∫ t in Set.Ioc (0 : ℝ) 1, min 1 (Real.pi * t * a ^ 2) / t) ≤ 2 * Real.sqrt Real.pi * a := by
  have hdom : IntegrableOn (fun t : ℝ => (Real.sqrt Real.pi * a) * t ^ (-(1 : ℝ) / 2)) (Set.Ioc 0 1) volume :=
    (integral_Ioc_zero_one_rpow (by norm_num : (-1 : ℝ) < -(1 : ℝ) / 2)).1.const_mul _
  have hle_pt : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      min 1 (Real.pi * t * a ^ 2) / t ≤ (Real.sqrt Real.pi * a) * t ^ (-(1 : ℝ) / 2) := by
    intro t ht
    have ht0 : 0 < t := ht.1
    have hu_nn : 0 ≤ Real.pi * t * a ^ 2 := by positivity
    have hmin_sqrt : min 1 (Real.pi * t * a ^ 2) ≤ Real.sqrt (Real.pi * t * a ^ 2) := by
      rcases le_total 1 (Real.pi * t * a ^ 2) with h | h
      · rw [min_eq_left h]; exact Real.one_le_sqrt.mpr h
      · rw [min_eq_right h]
        have hsq : Real.sqrt (Real.pi * t * a ^ 2) ≤ 1 := Real.sqrt_le_one.mpr h
        nlinarith [Real.mul_self_sqrt hu_nn, Real.sqrt_nonneg (Real.pi * t * a ^ 2)]
    have hsqrt_eq : Real.sqrt (Real.pi * t * a ^ 2) = Real.sqrt Real.pi * Real.sqrt t * a := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul Real.pi_pos.le, Real.sqrt_sq ha]
    have hdiv_t : Real.sqrt t / t = t ^ (-(1 : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add ht.1]
      congr 1; ring
    calc min 1 (Real.pi * t * a ^ 2) / t
        ≤ (Real.sqrt Real.pi * Real.sqrt t * a) / t := by
          rw [← hsqrt_eq]; exact div_le_div_of_nonneg_right hmin_sqrt ht.1.le
      _ = (Real.sqrt Real.pi * a) * (Real.sqrt t / t) := by ring
      _ = (Real.sqrt Real.pi * a) * t ^ (-(1 : ℝ) / 2) := by rw [hdiv_t]
  have hint : IntegrableOn (fun t : ℝ => min 1 (Real.pi * t * a ^ 2) / t) (Set.Ioc 0 1) volume := by
    refine Integrable.mono' hdom ?_ ?_
    · exact ((continuousOn_const.inf ((continuousOn_const.mul continuousOn_id).mul continuousOn_const)).div
        continuousOn_id (fun t ht => ht.1.ne')).aestronglyMeasurable measurableSet_Ioc
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have ht0 : 0 < t := ht.1
      rw [Real.norm_of_nonneg (div_nonneg (le_min zero_le_one (by positivity)) ht0.le)]
      exact hle_pt t ht
  refine ⟨hint, ?_⟩
  calc (∫ t in Set.Ioc (0 : ℝ) 1, min 1 (Real.pi * t * a ^ 2) / t)
      ≤ ∫ t in Set.Ioc (0 : ℝ) 1, (Real.sqrt Real.pi * a) * t ^ (-(1 : ℝ) / 2) :=
        setIntegral_mono_on hint hdom measurableSet_Ioc hle_pt
    _ = 2 * Real.sqrt Real.pi * a := by
        rw [integral_const_mul, (integral_Ioc_zero_one_rpow (by norm_num : (-1 : ℝ) < -(1 : ℝ) / 2)).2]
        ring

/-! ### Upper bounds in all three regimes (`0 < s < d`, `-2 < s < 0`, `log`) via `exists_tiling_random_config` -/

/-- Subcritical (`0 < s < d`) asymptotic upper bound on `optRieszEnergy M.carrier s N`. -/
lemma optRiesz_upper_subcrit {d m : ℕ} (Λ : UnitLattice d) (M : HomogeneousManifold d m)
    (hd : 2 ≤ d) {s : ℝ} (hs0 : 0 < s) (hsd : s < (d : ℝ)) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ N : ℕ in atTop,
      (optRieszEnergy M.carrier s N - contRieszEnergy M.probMeasure s * (N : ℝ) ^ 2) /
        (M.vol ^ (-s / (d : ℝ)) * (N : ℝ) ^ (1 + s / (d : ℝ))) ≤ Λ.epsteinZeta s + η := by
  have hd_pos : 0 < d := by omega
  have hK_pos : 0 < mellinK (s / 2) := div_pos (Real.rpow_pos_of_pos Real.pi_pos _) (Real.Gamma_pos_of_pos (by linarith))
  -- Step 4: pick a lattice `Γ` with `|Γ.epsteinZeta s - Λ.epsteinZeta s| < η / 4`
  rcases exists_t05_lattice_epstein_close hd Λ s hs0.ne' hsd.ne (η / 4) (by linarith) with
    ⟨Γ, cΓ, C₁, hcΓ, hC₁, hfloor, hdisc, hZ_close, _⟩
  -- Step 3: pick `L ≥ L₀` with `mellinK(s/2) * ∫ t^(s/2 - 1) (D_flat_L - 1) < Γ.epsteinZeta s + η / 4`
  rcases FlatCubeParams.exists_flatCubeParams_family hd Γ cΓ hcΓ hfloor C₁ hC₁ hdisc with
    ⟨L₀, hL₀2, hL_thresh⟩
  let Pfam : ∀ L : ℕ, L₀ ≤ L → FlatCubeParams d := fun L hL =>
    { hd := hd, Γ := Γ, cΓ := cΓ, hcΓ := hcΓ, hfloor := hfloor,
      C₁ := C₁, hC₁ := hC₁, hdisc := hdisc, L := L, hL2 := le_trans hL₀2 hL,
      hL_thresh := hL_thresh L hL }
  have hL_lim := (mellin_D_flat_tendsto hd Γ C₁ hC₁ L₀ Pfam (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)).1 s hs0 hsd
  have hL_ev := (Metric.tendsto_atTop.mp hL_lim) (η / 4) (by linarith)
  rcases hL_ev with ⟨L₁, hL₁⟩
  let L : ℕ := max L₀ L₁
  let P : FlatCubeParams d := Pfam L (le_max_left _ _)
  have hL_close : mellinK (s / 2) * ∫ t in Set.Ioi (0 : ℝ), t ^ (s / 2 - 1) * (P.D_flat t - 1) <
      Γ.epsteinZeta s + η / 4 := by
    have h1 := hL₁ L (le_max_right _ _)
    have hL0L : L₀ ≤ L := le_max_left _ _
    rw [Real.dist_eq, abs_lt] at h1
    simp only [hL0L, ↓reduceDIte] at h1
    linarith [h1.2]
  -- Step 2: pick `ε = 1 / (k + 4) ∈ (0, 1/2)` using `mellin_curved_bound_le_D_flat_of_eps_small`
  rcases mellin_curved_bound_le_D_flat_of_eps_small P with ⟨hU_int, hU01_lim, hU1i_lim⟩
  let U : ℝ → ℝ → ℝ := fun ε t =>
    if t ≤ 1 then
      min (16 * Real.pi * (d : ℝ) * (P.L : ℝ) ^ (d + 2) * t)
        (1 + P.S_flat (t * (1 + ε)⁻¹ ^ 2) - P.I_flat (t * (1 + ε) ^ 2))
    else
      1 + P.S_flat (t * (1 + ε)⁻¹ ^ 2) - P.I_flat (t * (1 + ε) ^ 2)
  rcases hU01_lim (s / 2 - 1) (by linarith) with ⟨lim01, hlim01_le, hlim01_tend⟩
  have hlim1i_tend := hU1i_lim (s / 2 - 1) (by linarith)
  have hsub01 := (integral_Ioc_zero_one_rpow (by linarith : -1 < s / 2 - 1)).1
  have hcomb_eps : Tendsto (fun k : ℕ =>
      mellinK (s / 2) * ((∫ t in Set.Ioc (0 : ℝ) 1, t ^ (s / 2 - 1) * U (1 / ((k : ℝ) + 4)) t) -
        (∫ t in Set.Ioc (0 : ℝ) 1, t ^ (s / 2 - 1)) +
        (∫ t in Set.Ioi (1 : ℝ), t ^ (s / 2 - 1) * (U (1 / ((k : ℝ) + 4)) t - 1))))
      atTop (nhds (mellinK (s / 2) * (lim01 - (∫ t in Set.Ioc (0 : ℝ) 1, t ^ (s / 2 - 1)) +
        (∫ t in Set.Ioi (1 : ℝ), t ^ (s / 2 - 1) * (P.D_flat t - 1))))) :=
    ((hlim01_tend.sub tendsto_const_nhds).add hlim1i_tend).const_mul (mellinK (s / 2))
  rcases (Metric.tendsto_atTop.mp hcomb_eps) (η / 4) (by linarith) with ⟨k₀, hk₀⟩
  let ε : ℝ := 1 / ((k₀ : ℝ) + 4)
  have hε0 : 0 < ε := by dsimp [ε]; positivity
  have hε1 : ε < 1 / 2 := by
    dsimp [ε]; rw [one_div_lt_one_div (by positivity) (by norm_num)]; linarith [Nat.cast_nonneg (α := ℝ) k₀]
  let I_U : ℝ := (∫ t in Set.Ioc (0 : ℝ) 1, t ^ (s / 2 - 1) * (U ε t - 1)) +
    (∫ t in Set.Ioi (1 : ℝ), t ^ (s / 2 - 1) * (U ε t - 1))
  have hI_U_eq : I_U = (∫ t in Set.Ioc (0 : ℝ) 1, t ^ (s / 2 - 1) * U ε t) -
      (∫ t in Set.Ioc (0 : ℝ) 1, t ^ (s / 2 - 1)) +
      (∫ t in Set.Ioi (1 : ℝ), t ^ (s / 2 - 1) * (U ε t - 1)) := by
    dsimp [I_U]; congr 1
    rw [← integral_sub ((hU_int ε hε0 hε1).1 (s / 2 - 1) (by linarith)) hsub01]
    exact setIntegral_congr_fun measurableSet_Ioc fun t _ => by ring
  have hI_U_le : mellinK (s / 2) * I_U < Λ.epsteinZeta s + 3 * η / 4 := by
    have h1 := hk₀ k₀ le_rfl
    rw [Real.dist_eq, abs_lt] at h1
    have hD_split : (∫ t in Set.Ioi (0 : ℝ), t ^ (s / 2 - 1) * (P.D_flat t - 1)) =
        (∫ t in Set.Ioc (0 : ℝ) 1, t ^ (s / 2 - 1) * P.D_flat t) -
        (∫ t in Set.Ioc (0 : ℝ) 1, t ^ (s / 2 - 1)) +
        (∫ t in Set.Ioi (1 : ℝ), t ^ (s / 2 - 1) * (P.D_flat t - 1)) := by
      have hD01 : IntegrableOn (fun t : ℝ => t ^ (s / 2 - 1) * P.D_flat t) (Set.Ioc 0 1) volume := by
        have hL_pos := P.L_pos
        have hL1 : (1 : ℝ) ≤ (P.L : ℝ) := by exact_mod_cast (by have := P.hL2; omega : 1 ≤ P.L)
        have hinv_le1 : ((P.L : ℝ) ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
        have hinv_pos : 0 < ((P.L : ℝ) ^ 2)⁻¹ := inv_pos.mpr (pow_pos hL_pos 2)
        let K_L : ℝ := ((4 : ℝ) ^ d * (2 * Real.pi + 4 * Real.pi ^ 2) ^ d * (6 * P.C₁) ^ 2) *
          (P.L : ℝ) ^ (2 - (d : ℝ)) * (Real.log (2 * (P.L : ℝ))) ^ (2 * d) + 1
        have ha : IntegrableOn (fun t : ℝ => t ^ (s / 2 - 1) * P.D_flat t) (Set.Ioc 0 ((P.L : ℝ) ^ 2)⁻¹) volume := by
          refine Integrable.mono' (((integral_Ioc_zero_one_rpow (by linarith : -1 < s / 2)).1.mono_set
            (Set.Ioc_subset_Ioc_right hinv_le1)).const_mul K_L)
            (((continuousOn_id.rpow_const fun t ht => Or.inl ht.1.ne').mul
              (P.continuousOn_D_flat.mono fun t ht => ht.1)).aestronglyMeasurable measurableSet_Ioc) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
          rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg ht.1.le _) (P.D_flat_nonneg t ht.1))]
          have hv := P.D_flat_very_low_freq t ht.1 ((le_div_iff₀ (pow_pos hL_pos 2)).mp (by rw [one_div]; exact ht.2))
          have hle_K : P.D_flat t ≤ K_L * t := by dsimp [K_L]; nlinarith [ht.1]
          calc t ^ (s / 2 - 1) * P.D_flat t ≤ t ^ (s / 2 - 1) * (K_L * t) :=
                mul_le_mul_of_nonneg_left hle_K (Real.rpow_nonneg ht.1.le _)
            _ = K_L * (t ^ (s / 2 - 1) * t ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
            _ = K_L * t ^ (s / 2) := by rw [← Real.rpow_add ht.1]; congr 2; ring
        have hb : IntegrableOn (fun t : ℝ => t ^ (s / 2 - 1) * P.D_flat t) (Set.Ioc ((P.L : ℝ) ^ 2)⁻¹ 1) volume :=
          ((continuousOn_id.rpow_const fun t ht => Or.inl (lt_of_lt_of_le hinv_pos ht.1).ne').mul
            (P.continuousOn_D_flat.mono fun t ht => lt_of_lt_of_le hinv_pos ht.1)).integrableOn_Icc.mono_set
            Set.Ioc_subset_Icc_self
        rw [← Set.Ioc_union_Ioc_eq_Ioc hinv_pos.le hinv_le1]; exact ha.union hb
      have hD01_sub : IntegrableOn (fun t : ℝ => t ^ (s / 2 - 1) * (P.D_flat t - 1)) (Set.Ioc 0 1) volume :=
        (hD01.sub hsub01).congr_fun (fun t _ => by dsimp only [Pi.sub_apply]; ring) measurableSet_Ioc
      have hD1i : IntegrableOn (fun t : ℝ => t ^ (s / 2 - 1) * (P.D_flat t - 1)) (Set.Ioi 1) volume := by
        rcases FlatCubeParams.large_t_uniform_bounds P.Γ hd with ⟨C₄, _, hlarge⟩
        refine Integrable.mono' ((integral_Ioi_one_rpow (by linarith : s / 2 - 1 - (d : ℝ) / 2 < -1)).1.const_mul C₄)
          (((continuousOn_id.rpow_const fun t ht => Or.inl (lt_trans zero_lt_one ht).ne').mul
            ((P.continuousOn_D_flat.mono (Set.Ioi_subset_Ioi zero_le_one)).sub continuousOn_const)).aestronglyMeasurable
            measurableSet_Ioi) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have ht0 : 0 < t := lt_trans zero_lt_one ht
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg ht0.le _)]
        have hb := (hlarge P rfl (1 / 4) t (by norm_num) (by norm_num) ht.le).2
        calc t ^ (s / 2 - 1) * |P.D_flat t - 1|
            ≤ t ^ (s / 2 - 1) * (C₄ * t ^ (-(d : ℝ) / 2)) := mul_le_mul_of_nonneg_left hb (Real.rpow_nonneg ht0.le _)
          _ = C₄ * (t ^ (s / 2 - 1) * t ^ (-(d : ℝ) / 2)) := by ring
          _ = C₄ * t ^ (s / 2 - 1 - (d : ℝ) / 2) := by rw [← Real.rpow_add ht0]; congr 2; ring
      rw [← Set.Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1),
        setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi hD01_sub hD1i]
      congr 1
      rw [← integral_sub hD01 hsub01]
      exact setIntegral_congr_fun measurableSet_Ioc fun t _ => by ring
    rw [hI_U_eq]
    have hZ_lt : Γ.epsteinZeta s < Λ.epsteinZeta s + η / 4 := by linarith [(abs_lt.mp hZ_close).2]
    have hlim_le : mellinK (s / 2) * (lim01 - (∫ t in Set.Ioc (0 : ℝ) 1, t ^ (s / 2 - 1)) +
          (∫ t in Set.Ioi (1 : ℝ), t ^ (s / 2 - 1) * (P.D_flat t - 1))) ≤
        mellinK (s / 2) * (∫ t in Set.Ioi (0 : ℝ), t ^ (s / 2 - 1) * (P.D_flat t - 1)) := by
      rw [hD_split]; nlinarith [hlim01_le, hK_pos]
    linarith [h1.2]
  -- Step 1: apply `exists_tiling_random_config` for large `N`
  rcases exists_tiling_random_config M hd ε hε0 hε1 P with ⟨N₀, C_res, C_fn, hN₀2, hC_res, _, hrand⟩
  -- Pick `N₁ ≥ N₀` large enough that `|(K * L^d / N) - 1| * |mellinK(s/2) * I_U| ≤ η / 4`
  have hR_tend : Tendsto (fun N : ℕ => microScale M.vol d N) atTop atTop := by
    have h1 : Tendsto (fun N : ℕ => (N : ℝ) / M.vol) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_div_const M.vol_pos
    exact (tendsto_rpow_atTop (by positivity : (0 : ℝ) < 1 / (d : ℝ))).comp h1
  have hN_ev := (((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hR_tend).const_mul (C_res / M.vol * |mellinK (s / 2) * I_U|)).eventually
    (Iio_mem_nhds (by rw [mul_zero]; linarith : C_res / M.vol * |mellinK (s / 2) * I_U| * 0 < η / 4))
  filter_upwards [eventually_ge_atTop N₀, hN_ev] with N hN hsmall
  have hN2 : 2 ≤ N := le_trans hN₀2 hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  let R : ℝ := microScale M.vol d N
  have hR_pos : 0 < R := microScale_pos M.vol_pos (by omega)
  rcases hrand N hN with ⟨hR1, Ω, _, μ, _, X, K, m_res, diam, hKm, hm_res_bd, _, _, hX_meas, hX_valid, hExp_D⟩
  -- Apply Tonelli to `rieszEnergy s (X ω)`.
  have hscale_pos : 0 < M.vol ^ (-s / (d : ℝ)) * (N : ℝ) ^ (1 + s / (d : ℝ)) := by
    have := M.vol_pos; positivity
  let cFac : ℝ := M.vol ^ (-s / (d : ℝ)) * (N : ℝ) ^ (1 + s / (d : ℝ)) * mellinK (s / 2)
  have hcFac_pos : 0 < cFac := mul_pos hscale_pos hK_pos
  have hH_sub1_nn : ∀ (ω : Ω) (t : ℝ), 0 ≤ gaussH M.vol d (X ω) t - 1 := fun ω t => by
    rw [gaussH_sub_one M.vol d (X ω) t (by omega)]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)
  have hB_int : IntegrableOn (fun t : ℝ => t ^ (s / 2 - 1) * gaussB M.volMeasure M.basePoint M.vol d N t)
      (Set.Ioi 0) volume := by
    -- From `T02_MellinEpstein`: `contRieszEnergy * N^2 = cFac * ∫ t^(s/2 - 1) gaussB t`
    have hC := contRieszEnergy_mellin_subcrit M hd hs0 hsd
    have hchg := (integrableOn_Ioi_comp_mul_left (sq_pos_of_pos hR_pos) hC.1).1
    have hrew : ∀ t ∈ Set.Ioi (0 : ℝ),
        t ^ (s / 2 - 1) * gaussB M.volMeasure M.basePoint M.vol d N t =
        ((N : ℝ) / M.vol * (R ^ 2) ^ (-(s / 2 - 1))) *
          ((R ^ 2 * t) ^ (s / 2 - 1) * rowIntegral M.volMeasure M.basePoint (R ^ 2 * t)) := fun t ht => by
      unfold gaussB
      rw [Real.mul_rpow (sq_nonneg R) ht.le]
      have hcanc : (R ^ 2) ^ (-(s / 2 - 1)) * (R ^ 2) ^ (s / 2 - 1) = 1 := by
        rw [← Real.rpow_add (sq_pos_of_pos hR_pos), neg_add_cancel, Real.rpow_zero]
      calc t ^ (s / 2 - 1) * ((N : ℝ) / M.vol * rowIntegral M.volMeasure M.basePoint (R ^ 2 * t))
          = (N : ℝ) / M.vol * 1 * (t ^ (s / 2 - 1) * rowIntegral M.volMeasure M.basePoint (R ^ 2 * t)) := by ring
        _ = (N : ℝ) / M.vol * ((R ^ 2) ^ (-(s / 2 - 1)) * (R ^ 2) ^ (s / 2 - 1)) *
              (t ^ (s / 2 - 1) * rowIntegral M.volMeasure M.basePoint (R ^ 2 * t)) := by rw [hcanc]
        _ = _ := by ring
    exact IntegrableOn.congr_fun (hchg.const_mul _) (fun t ht => (hrew t ht).symm) measurableSet_Ioi
  have hB_eq : contRieszEnergy M.probMeasure s * (N : ℝ) ^ 2 =
      cFac * ∫ t in Set.Ioi (0 : ℝ), t ^ (s / 2 - 1) * gaussB M.volMeasure M.basePoint M.vol d N t := by
    -- Pick any `X₀ : Config M.carrier N` from `hX_valid` and subtract `rieszEnergy_mellin_pos` and `rieszEnergy_mellin_subcrit`.
    rcases hX_valid.exists with ⟨ω₀, hω₀⟩
    let X₀ : Config M.carrier N := ⟨X ω₀, hω₀⟩
    have h1 := rieszEnergy_mellin_pos M X₀ hN2 hs0
    have h2 := rieszEnergy_mellin_subcrit M X₀ hd hN2 hs0 hsd
    have hsub := integral_sub h1.1 hB_int
    have hrew : (∫ t in Set.Ioi (0 : ℝ), (t ^ (s / 2 - 1) * (gaussH M.vol d X₀.1 t - 1) -
          t ^ (s / 2 - 1) * gaussB M.volMeasure M.basePoint M.vol d N t)) =
        ∫ t in Set.Ioi (0 : ℝ), t ^ (s / 2 - 1) * (gaussD M.volMeasure M.basePoint M.vol d X₀.1 t - 1) :=
      setIntegral_congr_fun measurableSet_Ioi fun t _ => by unfold gaussD; ring
    rw [hrew] at hsub
    have hmul := congrArg (cFac * ·) hsub
    dsimp [cFac] at hmul ⊢
    linarith [h1.2, h2, hmul]
  -- Pointwise upper bound on `E[gaussD t] - 1`: `E[gaussD t] - 1 ≤ (K L^d / N) * (U ε t - 1)` for all `t > 0`.
  let frac : ℝ := ((K * P.L ^ d : ℕ) : ℝ) / (N : ℝ)
  have hfrac_nn : 0 ≤ frac := by dsimp [frac]; positivity
  have hfrac_le1 : frac ≤ 1 := by
    dsimp [frac]; rw [div_le_one hN_pos]; exact_mod_cast (by omega : K * P.L ^ d ≤ N)
  have hED_sub1_le : ∀ t : ℝ, 0 < t →
      (∫ ω, gaussD M.volMeasure M.basePoint M.vol d (X ω) t ∂μ) - 1 ≤ frac * (U ε t - 1) := by
    intro t ht
    have hb := hExp_D t ht
    have hres_le : (1 / (N : ℝ)) * ∑ j : Fin m_res, min 1 (Real.pi * t * (R * diam j) ^ 2) ≤
        (m_res : ℝ) / (N : ℝ) := by
      calc _ ≤ (1 / (N : ℝ)) * ∑ _j : Fin m_res, (1 : ℝ) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ => min_le_left _ _) (by positivity)
        _ = (m_res : ℝ) / (N : ℝ) := by simp [Finset.sum_const, Fintype.card_fin]; ring
    have hfrac_add : frac + (m_res : ℝ) / (N : ℝ) = 1 := by
      dsimp [frac]; rw [← add_div]; exact (div_eq_one_iff_eq hN_pos.ne').mpr (by exact_mod_cast hKm)
    have hU_ge : (∫ ω, gaussD M.volMeasure M.basePoint M.vol d (X ω) t ∂μ) ≤
        frac * U ε t + (m_res : ℝ) / (N : ℝ) := by
      dsimp only [U]
      split_ifs with ht1
      · rcases le_total (16 * Real.pi * (d : ℝ) * (P.L : ℝ) ^ (d + 2) * t)
            (1 + P.S_flat (t * (1 + ε)⁻¹ ^ 2) - P.I_flat (t * (1 + ε) ^ 2)) with hmin | hmin
        · rw [min_eq_left hmin]; linarith [hb.2.2.2, hres_le]
        · rw [min_eq_right hmin]; linarith [hb.2.2.1, hres_le]
      · linarith [hb.2.2.1, hres_le]
    linarith
  -- Tonelli upper bound on `∫⁻ ω, ENNReal.ofReal (rieszEnergy s (X ω)) ∂μ`.
  let F : Ω → ℝ → ℝ≥0∞ := fun ω t => ENNReal.ofReal (t ^ (s / 2 - 1) * (gaussH M.vol d (X ω) t - 1))
  have hF_meas : Measurable (Function.uncurry F) := by
    refine ENNReal.continuous_ofReal.measurable.comp ?_
    refine ((measurable_snd.pow_const _).mul ?_)
    refine ((measurable_const.mul (Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => ?_)).sub measurable_const)
    exact Real.continuous_exp.measurable.comp
      (((measurable_const.mul measurable_snd).mul
        ((measurable_const.mul (((hX_meas i).comp measurable_fst).sub ((hX_meas j).comp measurable_fst)).norm).pow_const 2)))
  have hswap := lintegral_lintegral_swap hF_meas.aemeasurable (μ := μ) (ν := volume.restrict (Set.Ioi (0 : ℝ)))
  have hLHS : (∫⁻ ω, (∫⁻ t in Set.Ioi (0 : ℝ), F ω t) ∂μ) =
      ENNReal.ofReal cFac⁻¹ * ∫⁻ ω, ENNReal.ofReal (rieszEnergy s (X ω)) ∂μ := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr_ae ?_
    filter_upwards [hX_valid] with ω hω
    let Xω : Config M.carrier N := ⟨X ω, hω⟩
    have hm := rieszEnergy_mellin_pos M Xω hN2 hs0
    dsimp [F]
    rw [← ofReal_integral_eq_lintegral_ofReal hm.1
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          exact mul_nonneg (Real.rpow_nonneg ht.le _) (hH_sub1_nn ω t)),
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hcFac_pos.le)]
    congr 1
    rw [hm.2]
    change _ = cFac⁻¹ * (cFac * _)
    rw [inv_mul_cancel_left₀ hcFac_pos.ne']
  have hRHS_le : 0 ≤ (∫ t in Set.Ioi (0 : ℝ), t ^ (s / 2 - 1) * gaussB M.volMeasure M.basePoint M.vol d N t) +
        frac * I_U ∧
      (∫⁻ t in Set.Ioi (0 : ℝ), ∫⁻ ω, F ω t ∂μ) ≤
      ENNReal.ofReal ((∫ t in Set.Ioi (0 : ℝ), t ^ (s / 2 - 1) * gaussB M.volMeasure M.basePoint M.vol d N t) +
        frac * I_U) := by
    have hinner : ∀ t ∈ Set.Ioi (0 : ℝ), (∫⁻ ω, F ω t ∂μ) =
        ENNReal.ofReal (t ^ (s / 2 - 1) * ((∫ ω, gaussD M.volMeasure M.basePoint M.vol d (X ω) t ∂μ) - 1 +
          gaussB M.volMeasure M.basePoint M.vol d N t)) := by
      intro t ht
      have hH_int : Integrable (fun ω => t ^ (s / 2 - 1) * (gaussH M.vol d (X ω) t - 1)) μ := by
        have h1 := ((hExp_D t ht).1.add (integrable_const (gaussB M.volMeasure M.basePoint M.vol d N t - 1))).const_mul (t ^ (s / 2 - 1))
        refine h1.congr (Eventually.of_forall fun ω => by dsimp only [Pi.add_apply]; unfold gaussD; ring)
      dsimp [F]
      rw [← ofReal_integral_eq_lintegral_ofReal hH_int
        (Eventually.of_forall fun ω => mul_nonneg (Real.rpow_nonneg ht.le _) (hH_sub1_nn ω t)),
        integral_const_mul]
      congr 2
      have heq : (fun ω => gaussH M.vol d (X ω) t - 1) =
          fun ω => gaussD M.volMeasure M.basePoint M.vol d (X ω) t +
            (gaussB M.volMeasure M.basePoint M.vol d N t - 1) := by ext ω; unfold gaussD; ring
      rw [heq, integral_add (hExp_D t ht).1 (integrable_const _), integral_const, probReal_univ, one_smul]
      ring
    rw [setLIntegral_congr_fun measurableSet_Ioi hinner]
    let gU : ℝ → ℝ := fun t => t ^ (s / 2 - 1) * (frac * (U ε t - 1)) +
      t ^ (s / 2 - 1) * gaussB M.volMeasure M.basePoint M.vol d N t
    have hgU_int : IntegrableOn gU (Set.Ioi 0) volume := by
      have hU01 : IntegrableOn (fun t : ℝ => t ^ (s / 2 - 1) * (U ε t - 1)) (Set.Ioc 0 1) volume :=
        IntegrableOn.congr_fun (((hU_int ε hε0 hε1).1 (s / 2 - 1) (by linarith)).sub hsub01)
          (fun _ _ => by dsimp only [Pi.sub_apply]; ring) measurableSet_Ioc
      have hU_all : IntegrableOn (fun t : ℝ => t ^ (s / 2 - 1) * (U ε t - 1)) (Set.Ioi 0) volume := by
        rw [← Set.Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1)]
        exact hU01.union ((hU_int ε hε0 hε1).2 (s / 2 - 1) (by linarith))
      have h1 : IntegrableOn (fun t : ℝ => t ^ (s / 2 - 1) * (frac * (U ε t - 1))) (Set.Ioi 0) volume :=
        IntegrableOn.congr_fun (hU_all.const_mul frac) (fun _ _ => by ring) measurableSet_Ioi
      exact h1.add hB_int
    have hgU_nn : ∀ᵐ t ∂(volume.restrict (Set.Ioi (0 : ℝ))), 0 ≤ gU t := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have h0 : 0 ≤ (∫ ω, gaussD M.volMeasure M.basePoint M.vol d (X ω) t ∂μ) - 1 +
          gaussB M.volMeasure M.basePoint M.vol d N t := by
        have heq : (∫ ω, (gaussH M.vol d (X ω) t - 1) ∂μ) =
            (∫ ω, gaussD M.volMeasure M.basePoint M.vol d (X ω) t ∂μ) - 1 +
              gaussB M.volMeasure M.basePoint M.vol d N t := by
          have hrew : (fun ω => gaussH M.vol d (X ω) t - 1) =
              fun ω => gaussD M.volMeasure M.basePoint M.vol d (X ω) t +
                (gaussB M.volMeasure M.basePoint M.vol d N t - 1) := by ext ω; unfold gaussD; ring
          rw [hrew, integral_add (hExp_D t ht).1 (integrable_const _), integral_const, probReal_univ, one_smul]; ring
        rw [← heq]; exact integral_nonneg fun ω => hH_sub1_nn ω t
      have hle := hED_sub1_le t ht
      dsimp [gU]
      have h1 : 0 ≤ t ^ (s / 2 - 1) * (frac * (U ε t - 1) + gaussB M.volMeasure M.basePoint M.vol d N t) :=
        mul_nonneg (Real.rpow_nonneg ht.le _) (by linarith)
      linarith
    have hgU_eval : (∫ t in Set.Ioi (0 : ℝ), gU t) =
        (∫ t in Set.Ioi (0 : ℝ), t ^ (s / 2 - 1) * gaussB M.volMeasure M.basePoint M.vol d N t) + frac * I_U := by
      have hU01 : IntegrableOn (fun t : ℝ => t ^ (s / 2 - 1) * (U ε t - 1)) (Set.Ioc 0 1) volume :=
        IntegrableOn.congr_fun (((hU_int ε hε0 hε1).1 (s / 2 - 1) (by linarith)).sub hsub01)
          (fun _ _ => by dsimp only [Pi.sub_apply]; ring) measurableSet_Ioc
      have hU1i := (hU_int ε hε0 hε1).2 (s / 2 - 1) (by linarith)
      have hU_all : IntegrableOn (fun t : ℝ => t ^ (s / 2 - 1) * (U ε t - 1)) (Set.Ioi 0) volume := by
        rw [← Set.Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1)]; exact hU01.union hU1i
      have h1 : IntegrableOn (fun t : ℝ => t ^ (s / 2 - 1) * (frac * (U ε t - 1))) (Set.Ioi 0) volume :=
        IntegrableOn.congr_fun (hU_all.const_mul frac) (fun _ _ => by ring) measurableSet_Ioi
      dsimp [gU]
      rw [integral_add h1 hB_int, add_comm]
      congr 1
      have hpull : (∫ t in Set.Ioi (0 : ℝ), t ^ (s / 2 - 1) * (frac * (U ε t - 1))) =
          frac * ∫ t in Set.Ioi (0 : ℝ), t ^ (s / 2 - 1) * (U ε t - 1) := by
        rw [← integral_const_mul]; exact setIntegral_congr_fun measurableSet_Ioi fun _ _ => by ring
      rw [hpull, ← Set.Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1),
        setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi hU01 hU1i]
    rw [← hgU_eval]
    refine ⟨integral_nonneg_of_ae hgU_nn, ?_⟩
    rw [ofReal_integral_eq_lintegral_ofReal hgU_int hgU_nn]
    refine setLIntegral_mono' measurableSet_Ioi fun t ht => ?_
    apply ENNReal.ofReal_le_ofReal
    dsimp [gU]
    have h1 := mul_le_mul_of_nonneg_left (hED_sub1_le t ht) (Real.rpow_nonneg ht.le (s / 2 - 1))
    linarith
  -- Deduce `Integrable (rieszEnergy s ∘ X) μ` and first-moment witness `ω`.
  rw [hLHS] at hswap
  have hlint_le : (∫⁻ ω, ENNReal.ofReal (rieszEnergy s (X ω)) ∂μ) ≤
      ENNReal.ofReal (contRieszEnergy M.probMeasure s * (N : ℝ) ^ 2 + cFac * (frac * I_U)) := by
    have h1 := mul_le_mul_of_nonneg_left (hswap.le.trans hRHS_le.2) (zero_le (a := ENNReal.ofReal cFac))
    rw [← mul_assoc, ← ENNReal.ofReal_mul hcFac_pos.le, mul_inv_cancel₀ hcFac_pos.ne',
      ENNReal.ofReal_one, one_mul, ← ENNReal.ofReal_mul hcFac_pos.le] at h1
    refine h1.trans_eq ?_
    congr 1; rw [mul_add, hB_eq]
  have hE_nn : ∀ ω : Ω, 0 ≤ rieszEnergy s (X ω) := fun ω =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
  have hE_meas : Measurable (fun ω : Ω => rieszEnergy s (X ω)) := by
    unfold rieszEnergy
    refine Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => ?_
    by_cases h : i = j
    · simp only [h, ↓reduceIte]; exact measurable_const
    · simp only [h, ↓reduceIte]; exact (((hX_meas i).sub (hX_meas j)).norm).pow_const _
  have hE_int : Integrable (fun ω : Ω => rieszEnergy s (X ω)) μ := by
    refine ⟨hE_meas.aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    have hnorm_eq : (∫⁻ ω, ‖rieszEnergy s (X ω)‖ₑ ∂μ) = ∫⁻ ω, ENNReal.ofReal (rieszEnergy s (X ω)) ∂μ :=
      lintegral_congr fun ω => by rw [Real.enorm_eq_ofReal (hE_nn ω)]
    rw [hnorm_eq]
    exact hlint_le.trans_lt ENNReal.ofReal_lt_top
  have hE_exp_le : (∫ ω, rieszEnergy s (X ω) ∂μ) ≤
      contRieszEnergy M.probMeasure s * (N : ℝ) ^ 2 + cFac * (frac * I_U) := by
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint_le
    rw [← ofReal_integral_eq_lintegral_ofReal hE_int (Eventually.of_forall hE_nn),
      ENNReal.toReal_ofReal (integral_nonneg hE_nn)] at h1
    have hB_nn : 0 ≤ contRieszEnergy M.probMeasure s * (N : ℝ) ^ 2 + cFac * (frac * I_U) := by
      rw [hB_eq, ← mul_add]; exact mul_nonneg hcFac_pos.le hRHS_le.1
    rwa [ENNReal.toReal_ofReal hB_nn] at h1
  rcases exists_valid_le_of_integral_le μ hX_valid hE_int hE_exp_le with ⟨ω, hω_valid, hω_le⟩
  have hopt_le : optRieszEnergy M.carrier s N ≤ rieszEnergy s (X ω) := by
    simp only [optRieszEnergy, hs0, ↓reduceIte]
    refine csInf_le ⟨0, ?_⟩ ⟨⟨X ω, hω_valid⟩, rfl⟩
    rintro E ⟨X', rfl⟩
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
  have hquot_le : (optRieszEnergy M.carrier s N - contRieszEnergy M.probMeasure s * (N : ℝ) ^ 2) /
        (M.vol ^ (-s / (d : ℝ)) * (N : ℝ) ^ (1 + s / (d : ℝ))) ≤ frac * (mellinK (s / 2) * I_U) := by
    rw [div_le_iff₀ hscale_pos]
    have h1 : optRieszEnergy M.carrier s N - contRieszEnergy M.probMeasure s * (N : ℝ) ^ 2 ≤
        cFac * (frac * I_U) := by linarith
    dsimp [cFac] at h1; linarith
  -- Bound `frac * (mellinK(s/2) * I_U) ≤ mellinK(s/2) * I_U + η / 4`.
  have h1mfrac : 1 - frac ≤ (C_res / M.vol) / R := by
    have h1 : 1 - frac = (m_res : ℝ) / (N : ℝ) := by
      dsimp [frac]; field_simp [hN_pos.ne']
      have : ((K * P.L ^ d : ℕ) : ℝ) + (m_res : ℝ) = (N : ℝ) := by exact_mod_cast hKm
      linarith
    have hRd : R ^ d = (N : ℝ) / M.vol := by
      have h := microScale_rpow_d M.vol_pos hd_pos (by omega : 0 < N)
      simpa [R, Real.rpow_natCast] using h
    have hRd_split : R ^ d = R ^ (d - 1) * R := by rw [← pow_succ, Nat.sub_add_cancel hd_pos]
    rw [h1]
    calc (m_res : ℝ) / (N : ℝ)
        ≤ (C_res * R ^ (d - 1)) / (N : ℝ) := div_le_div_of_nonneg_right hm_res_bd hN_pos.le
      _ = (C_res / M.vol) / R := by
          have hN_eq : (N : ℝ) = M.vol * (R ^ (d - 1) * R) := by
            rw [← hRd_split, hRd]; field_simp [M.vol_pos.ne']
          rw [hN_eq]
          have hRd1_ne : R ^ (d - 1) ≠ 0 := pow_ne_zero _ hR_pos.ne'
          field_simp [M.vol_pos.ne', hR_pos.ne', hRd1_ne]
  have hdiff_small : frac * (mellinK (s / 2) * I_U) - mellinK (s / 2) * I_U ≤ η / 4 := by
    have h1 : frac * (mellinK (s / 2) * I_U) - mellinK (s / 2) * I_U ≤
        (1 - frac) * |mellinK (s / 2) * I_U| := by
      have habs : -(mellinK (s / 2) * I_U) ≤ |mellinK (s / 2) * I_U| := neg_le_abs _
      have hnn : 0 ≤ 1 - frac := sub_nonneg.mpr hfrac_le1
      have h2 := mul_le_mul_of_nonneg_left habs hnn
      linarith
    have h2 : (1 - frac) * |mellinK (s / 2) * I_U| ≤ (C_res / M.vol * |mellinK (s / 2) * I_U|) * (1 / R) := by
      have h3 := mul_le_mul_of_nonneg_right h1mfrac (abs_nonneg (mellinK (s / 2) * I_U))
      linarith [show (C_res / M.vol) / R * |mellinK (s / 2) * I_U| =
        C_res / M.vol * |mellinK (s / 2) * I_U| * (1 / R) by ring]
    have h3 : C_res / M.vol * |mellinK (s / 2) * I_U| * (1 / R) < η / 4 := by
      simpa [R] using hsmall
    linarith
  linarith

set_option maxHeartbeats 600000 in
/-- Negative-exponent (`-2 < s < 0`) asymptotic lower bound on `optRieszEnergy M.carrier s N`. -/
lemma optRiesz_lower_neg {d m : ℕ} (Λ : UnitLattice d) (M : HomogeneousManifold d m)
    (hd : 2 ≤ d) {s : ℝ} (hs0 : -2 < s) (hs1 : s < 0) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ N : ℕ in atTop,
      Λ.epsteinZeta s - η ≤
        (optRieszEnergy M.carrier s N - contRieszEnergy M.probMeasure s * (N : ℝ) ^ 2) /
          (M.vol ^ (-s / (d : ℝ)) * (N : ℝ) ^ (1 + s / (d : ℝ))) := by
  have hd_pos : 0 < d := by omega
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hsd : s ≠ (d : ℝ) := by linarith
  have hK_neg : mellinK (s / 2) < 0 := by
    unfold mellinK
    have hG_neg : Real.Gamma (s / 2) < 0 := by
      have hrec : Real.Gamma (s / 2 + 1) = (s / 2) * Real.Gamma (s / 2) := Real.Gamma_add_one (by linarith)
      have hpos : 0 < Real.Gamma (s / 2 + 1) := Real.Gamma_pos_of_pos (by linarith)
      nlinarith
    exact div_neg_of_pos_of_neg (Real.rpow_pos_of_pos Real.pi_pos _) hG_neg
  have hnegK_pos : 0 < -mellinK (s / 2) := neg_pos.mpr hK_neg
  -- Step 4: pick a lattice `Γ` within `η / 4`
  rcases exists_t05_lattice_epstein_close hd Λ s hs1.ne hsd (η / 4) (by linarith) with
    ⟨Γ, cΓ, C₁, hcΓ, hC₁, hfloor, hdisc, hZ_close, _⟩
  -- Step 3: pick `L ≥ L₀` within `η / 4`
  rcases FlatCubeParams.exists_flatCubeParams_family hd Γ cΓ hcΓ hfloor C₁ hC₁ hdisc with
    ⟨L₀, hL₀2, hL_thresh⟩
  let Pfam : ∀ L : ℕ, L₀ ≤ L → FlatCubeParams d := fun L hL =>
    { hd := hd, Γ := Γ, cΓ := cΓ, hcΓ := hcΓ, hfloor := hfloor,
      C₁ := C₁, hC₁ := hC₁, hdisc := hdisc, L := L, hL2 := le_trans hL₀2 hL,
      hL_thresh := hL_thresh L hL }
  have hL_lim := (mellin_D_flat_tendsto hd Γ C₁ hC₁ L₀ Pfam (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)).2.1 s hs0 hs1
  rcases (Metric.tendsto_atTop.mp hL_lim) (η / 4) (by linarith) with ⟨L₁, hL₁⟩
  let L : ℕ := max L₀ L₁
  let P : FlatCubeParams d := Pfam L (le_max_left _ _)
  have hL_close : Γ.epsteinZeta s - η / 4 <
      mellinK (s / 2) * ∫ t in Set.Ioi (0 : ℝ), t ^ (s / 2 - 1) * P.D_flat t := by
    have h1 := hL₁ L (le_max_right _ _)
    have hL0L : L₀ ≤ L := le_max_left _ _
    rw [Real.dist_eq, abs_lt] at h1
    simp only [hL0L, ↓reduceDIte] at h1
    linarith [h1.1]
  -- Step 2: pick `ε = 1 / (k + 4) ∈ (0, 1/2)`
  rcases mellin_curved_bound_le_D_flat_of_eps_small P with ⟨hU_int, hU01_lim, hU1i_lim⟩
  let U : ℝ → ℝ → ℝ := fun ε t =>
    if t ≤ 1 then
      min (16 * Real.pi * (d : ℝ) * (P.L : ℝ) ^ (d + 2) * t)
        (1 + P.S_flat (t * (1 + ε)⁻¹ ^ 2) - P.I_flat (t * (1 + ε) ^ 2))
    else
      1 + P.S_flat (t * (1 + ε)⁻¹ ^ 2) - P.I_flat (t * (1 + ε) ^ 2)
  rcases hU01_lim (s / 2 - 1) (by linarith) with ⟨lim01, hlim01_le, hlim01_tend⟩
  have hlim1i_tend := hU1i_lim (s / 2 - 1) (by linarith)
  have hadd1i := (integral_Ioi_one_rpow (by linarith : s / 2 - 1 < -1)).1
  have hcomb_eps : Tendsto (fun k : ℕ =>
      mellinK (s / 2) * ((∫ t in Set.Ioc (0 : ℝ) 1, t ^ (s / 2 - 1) * U (1 / ((k : ℝ) + 4)) t) +
        ((∫ t in Set.Ioi (1 : ℝ), t ^ (s / 2 - 1) * (U (1 / ((k : ℝ) + 4)) t - 1)) +
          (∫ t in Set.Ioi (1 : ℝ), t ^ (s / 2 - 1)))))
      atTop (nhds (mellinK (s / 2) * (lim01 +
        ((∫ t in Set.Ioi (1 : ℝ), t ^ (s / 2 - 1) * (P.D_flat t - 1)) +
          (∫ t in Set.Ioi (1 : ℝ), t ^ (s / 2 - 1)))))) :=
    (hlim01_tend.add (hlim1i_tend.add tendsto_const_nhds)).const_mul (mellinK (s / 2))
  rcases (Metric.tendsto_atTop.mp hcomb_eps) (η / 4) (by linarith) with ⟨k₀, hk₀⟩
  let ε : ℝ := 1 / ((k₀ : ℝ) + 4)
  have hε0 : 0 < ε := by dsimp [ε]; positivity
  have hε1 : ε < 1 / 2 := by
    dsimp [ε]; rw [one_div_lt_one_div (by positivity) (by norm_num)]; linarith [Nat.cast_nonneg (α := ℝ) k₀]
  let I_U : ℝ := (∫ t in Set.Ioc (0 : ℝ) 1, t ^ (s / 2 - 1) * U ε t) +
    (∫ t in Set.Ioi (1 : ℝ), t ^ (s / 2 - 1) * U ε t)
  have hI_U_eq : I_U = (∫ t in Set.Ioc (0 : ℝ) 1, t ^ (s / 2 - 1) * U ε t) +
      ((∫ t in Set.Ioi (1 : ℝ), t ^ (s / 2 - 1) * (U ε t - 1)) +
        (∫ t in Set.Ioi (1 : ℝ), t ^ (s / 2 - 1))) := by
    dsimp [I_U]; congr 1
    rw [← integral_add ((hU_int ε hε0 hε1).2 (s / 2 - 1) (by linarith)) hadd1i]
    exact setIntegral_congr_fun measurableSet_Ioi fun t _ => by ring
  have hI_U_ge : Λ.epsteinZeta s - 3 * η / 4 < mellinK (s / 2) * I_U := by
    have h1 := hk₀ k₀ le_rfl
    rw [Real.dist_eq, abs_lt] at h1
    have hD_split : (∫ t in Set.Ioi (0 : ℝ), t ^ (s / 2 - 1) * P.D_flat t) =
        (∫ t in Set.Ioc (0 : ℝ) 1, t ^ (s / 2 - 1) * P.D_flat t) +
        ((∫ t in Set.Ioi (1 : ℝ), t ^ (s / 2 - 1) * (P.D_flat t - 1)) +
          (∫ t in Set.Ioi (1 : ℝ), t ^ (s / 2 - 1))) := by
      have hD01 : IntegrableOn (fun t : ℝ => t ^ (s / 2 - 1) * P.D_flat t) (Set.Ioc 0 1) volume := by
        have hL_pos := P.L_pos
        have hL1 : (1 : ℝ) ≤ (P.L : ℝ) := by exact_mod_cast (by have := P.hL2; omega : 1 ≤ P.L)
        have hinv_le1 : ((P.L : ℝ) ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
        have hinv_pos : 0 < ((P.L : ℝ) ^ 2)⁻¹ := inv_pos.mpr (pow_pos hL_pos 2)
        let K_L : ℝ := ((4 : ℝ) ^ d * (2 * Real.pi + 4 * Real.pi ^ 2) ^ d * (6 * P.C₁) ^ 2) *
          (P.L : ℝ) ^ (2 - (d : ℝ)) * (Real.log (2 * (P.L : ℝ))) ^ (2 * d) + 1
        have ha : IntegrableOn (fun t : ℝ => t ^ (s / 2 - 1) * P.D_flat t) (Set.Ioc 0 ((P.L : ℝ) ^ 2)⁻¹) volume := by
          refine Integrable.mono' (((integral_Ioc_zero_one_rpow (by linarith : -1 < s / 2)).1.mono_set
            (Set.Ioc_subset_Ioc_right hinv_le1)).const_mul K_L)
            (((continuousOn_id.rpow_const fun t ht => Or.inl ht.1.ne').mul
              (P.continuousOn_D_flat.mono fun t ht => ht.1)).aestronglyMeasurable measurableSet_Ioc) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
          rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg ht.1.le _) (P.D_flat_nonneg t ht.1))]
          have hv := P.D_flat_very_low_freq t ht.1 ((le_div_iff₀ (pow_pos hL_pos 2)).mp (by rw [one_div]; exact ht.2))
          have hle_K : P.D_flat t ≤ K_L * t := by dsimp [K_L]; nlinarith [ht.1]
          calc t ^ (s / 2 - 1) * P.D_flat t ≤ t ^ (s / 2 - 1) * (K_L * t) :=
                mul_le_mul_of_nonneg_left hle_K (Real.rpow_nonneg ht.1.le _)
            _ = K_L * (t ^ (s / 2 - 1) * t ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
            _ = K_L * t ^ (s / 2) := by rw [← Real.rpow_add ht.1]; congr 2; ring
        have hb : IntegrableOn (fun t : ℝ => t ^ (s / 2 - 1) * P.D_flat t) (Set.Ioc ((P.L : ℝ) ^ 2)⁻¹ 1) volume :=
          ((continuousOn_id.rpow_const fun t ht => Or.inl (lt_of_lt_of_le hinv_pos ht.1).ne').mul
            (P.continuousOn_D_flat.mono fun t ht => lt_of_lt_of_le hinv_pos ht.1)).integrableOn_Icc.mono_set
            Set.Ioc_subset_Icc_self
        rw [← Set.Ioc_union_Ioc_eq_Ioc hinv_pos.le hinv_le1]; exact ha.union hb
      have hD1i_sub : IntegrableOn (fun t : ℝ => t ^ (s / 2 - 1) * (P.D_flat t - 1)) (Set.Ioi 1) volume := by
        rcases FlatCubeParams.large_t_uniform_bounds P.Γ hd with ⟨C₄, _, hlarge⟩
        refine Integrable.mono' ((integral_Ioi_one_rpow (by linarith : s / 2 - 1 - (d : ℝ) / 2 < -1)).1.const_mul C₄)
          (((continuousOn_id.rpow_const fun t ht => Or.inl (lt_trans zero_lt_one ht).ne').mul
            ((P.continuousOn_D_flat.mono (Set.Ioi_subset_Ioi zero_le_one)).sub continuousOn_const)).aestronglyMeasurable
            measurableSet_Ioi) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have ht0 : 0 < t := lt_trans zero_lt_one ht
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg ht0.le _)]
        have hb := (hlarge P rfl (1 / 4) t (by norm_num) (by norm_num) ht.le).2
        calc t ^ (s / 2 - 1) * |P.D_flat t - 1|
            ≤ t ^ (s / 2 - 1) * (C₄ * t ^ (-(d : ℝ) / 2)) := mul_le_mul_of_nonneg_left hb (Real.rpow_nonneg ht0.le _)
          _ = C₄ * (t ^ (s / 2 - 1) * t ^ (-(d : ℝ) / 2)) := by ring
          _ = C₄ * t ^ (s / 2 - 1 - (d : ℝ) / 2) := by rw [← Real.rpow_add ht0]; congr 2; ring
      have hD1i : IntegrableOn (fun t : ℝ => t ^ (s / 2 - 1) * P.D_flat t) (Set.Ioi 1) volume :=
        (hD1i_sub.add hadd1i).congr_fun (fun _ _ => by dsimp only [Pi.add_apply]; ring) measurableSet_Ioi
      rw [← Set.Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1),
        setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi hD01 hD1i]
      congr 1
      rw [← integral_add hD1i_sub hadd1i]
      exact setIntegral_congr_fun measurableSet_Ioi fun _ _ => by ring
    rw [hI_U_eq]
    have hZ_gt : Λ.epsteinZeta s - η / 4 < Γ.epsteinZeta s := by linarith [(abs_lt.mp hZ_close).1]
    have hlim_ge : mellinK (s / 2) * (∫ t in Set.Ioi (0 : ℝ), t ^ (s / 2 - 1) * P.D_flat t) ≤
        mellinK (s / 2) * (lim01 + ((∫ t in Set.Ioi (1 : ℝ), t ^ (s / 2 - 1) * (P.D_flat t - 1)) +
          (∫ t in Set.Ioi (1 : ℝ), t ^ (s / 2 - 1)))) := by
      rw [hD_split]; nlinarith [hlim01_le, hK_neg]
    linarith [h1.1]
  -- Step 1: apply `exists_tiling_random_config` for large `N`
  rcases exists_tiling_random_config M hd ε hε0 hε1 P with ⟨N₀, C_res, C_fn, hN₀2, hC_res, hC_fn, hrand⟩
  have hR_tend : Tendsto (fun N : ℕ => microScale M.vol d N) atTop atTop :=
    (tendsto_rpow_atTop (by positivity : (0 : ℝ) < 1 / (d : ℝ))).comp
      (tendsto_natCast_atTop_atTop.atTop_div_const M.vol_pos)
  let Cres_neg : ℝ := (-mellinK (s / 2)) * ((1 / (s / 2 + 1) + 1 / (-(s / 2))) * Real.pi ^ (-(s / 2))) *
    (C_fn (-s) * (1 + C_res))
  have hexp_neg : 0 < 1 - (-s) / (d : ℝ) := by
    have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hd_pos' : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
    rw [sub_pos, div_lt_one hd_pos']; linarith
  have hN_ev1 := (((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hR_tend).const_mul (C_res / M.vol * |mellinK (s / 2) * I_U|)).eventually
    (Iio_mem_nhds (by rw [mul_zero]; linarith : C_res / M.vol * |mellinK (s / 2) * I_U| * 0 < η / 8))
  have hN_ev2 := (((tendsto_rpow_neg_atTop hexp_neg).comp hR_tend).const_mul Cres_neg).eventually
    (Iio_mem_nhds (by rw [mul_zero]; linarith : Cres_neg * 0 < η / 8))
  obtain ⟨D_M, hD_M_pos, hD_M⟩ := manifold_diameter M
  filter_upwards [eventually_ge_atTop N₀, hN_ev1, hN_ev2] with N hN hsmall1 hsmall2
  have hN2 : 2 ≤ N := le_trans hN₀2 hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  let R : ℝ := microScale M.vol d N
  have hR_pos : 0 < R := microScale_pos M.vol_pos (by omega)
  rcases hrand N hN with ⟨hR1, Ω, _, μ, _, X, K, m_res, diam, hKm, hm_res_bd, hdiam_nn, hdiam_mom, hX_meas, hX_valid, hExp_D⟩
  have hscale_pos : 0 < M.vol ^ (-s / (d : ℝ)) * (N : ℝ) ^ (1 + s / (d : ℝ)) := by
    have := M.vol_pos; positivity
  let cFac : ℝ := M.vol ^ (-s / (d : ℝ)) * (N : ℝ) ^ (1 + s / (d : ℝ)) * (-mellinK (s / 2))
  have hcFac_pos : 0 < cFac := mul_pos hscale_pos hnegK_pos
  -- Tonelli on `N - gaussH(X ω, t) ≥ 0`.
  have hN_sub_H_nn : ∀ (ω : Ω) (t : ℝ), 0 ≤ t → 0 ≤ (N : ℝ) - gaussH M.vol d (X ω) t := fun ω t ht => by
    rw [sub_gaussH M.vol d (X ω) t (by omega)]
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_)
    exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by rw [neg_mul, neg_mul]; linarith [show 0 ≤ Real.pi * t * (R * ‖X ω i - X ω j‖) ^ 2 by positivity]))
  have hB_sub_int : IntegrableOn (fun t : ℝ => t ^ (s / 2 - 1) * ((N : ℝ) - gaussB M.volMeasure M.basePoint M.vol d N t))
      (Set.Ioi 0) volume := by
    have hC := contRieszEnergy_mellin_neg M hs0 hs1
    have hchg := (integrableOn_Ioi_comp_mul_left (sq_pos_of_pos hR_pos) hC.1).1
    have hrew : ∀ t ∈ Set.Ioi (0 : ℝ),
        t ^ (s / 2 - 1) * ((N : ℝ) - gaussB M.volMeasure M.basePoint M.vol d N t) =
        ((N : ℝ) / M.vol * (R ^ 2) ^ (-(s / 2 - 1))) *
          ((R ^ 2 * t) ^ (s / 2 - 1) * (M.vol - rowIntegral M.volMeasure M.basePoint (R ^ 2 * t))) := fun t ht => by
      unfold gaussB
      rw [Real.mul_rpow (sq_nonneg R) ht.le]
      have hcanc : (R ^ 2) ^ (-(s / 2 - 1)) * (R ^ 2) ^ (s / 2 - 1) = 1 := by
        rw [← Real.rpow_add (sq_pos_of_pos hR_pos), neg_add_cancel, Real.rpow_zero]
      have hN_sub : (N : ℝ) - (N : ℝ) / M.vol * rowIntegral M.volMeasure M.basePoint (R ^ 2 * t) =
          (N : ℝ) / M.vol * (M.vol - rowIntegral M.volMeasure M.basePoint (R ^ 2 * t)) := by
        field_simp [M.vol_pos.ne']
      rw [hN_sub]
      calc t ^ (s / 2 - 1) * ((N : ℝ) / M.vol * (M.vol - rowIntegral M.volMeasure M.basePoint (R ^ 2 * t)))
          = (N : ℝ) / M.vol * 1 * (t ^ (s / 2 - 1) * (M.vol - rowIntegral M.volMeasure M.basePoint (R ^ 2 * t))) := by ring
        _ = (N : ℝ) / M.vol * ((R ^ 2) ^ (-(s / 2 - 1)) * (R ^ 2) ^ (s / 2 - 1)) *
              (t ^ (s / 2 - 1) * (M.vol - rowIntegral M.volMeasure M.basePoint (R ^ 2 * t))) := by rw [hcanc]
        _ = _ := by ring
    exact IntegrableOn.congr_fun (hchg.const_mul _) (fun t ht => (hrew t ht).symm) measurableSet_Ioi
  have hB_eq : contRieszEnergy M.probMeasure s * (N : ℝ) ^ 2 =
      cFac * ∫ t in Set.Ioi (0 : ℝ), t ^ (s / 2 - 1) * ((N : ℝ) - gaussB M.volMeasure M.basePoint M.vol d N t) := by
    rcases hX_valid.exists with ⟨ω₀, hω₀⟩
    let X₀ : Config M.carrier N := ⟨X ω₀, hω₀⟩
    have h2 := rieszEnergy_mellin_neg M X₀ hN2 hs0 hs1
    -- Direct computation of `rieszEnergy s X₀.1` via `mellin_rpow_neg` + `h2`
    have hH_int : IntegrableOn (fun t : ℝ => t ^ (s / 2 - 1) * ((N : ℝ) - gaussH M.vol d X₀.1 t)) (Set.Ioi 0) volume := by
      have hterm_int : ∀ i j : Fin N, IntegrableOn (fun t : ℝ =>
          t ^ (s / 2 - 1) * (1 - Real.exp (-Real.pi * t * (R * ‖X₀.1 i - X₀.1 j‖) ^ 2))) (Set.Ioi 0) volume :=
        fun i j => (mellin_rpow_neg (by linarith : -1 < s / 2) (by linarith : s / 2 < 0) (mul_nonneg hR_pos.le (norm_nonneg _))).1
      have hsum_int : IntegrableOn (fun t : ℝ => (1 / (N : ℝ)) * ∑ i : Fin N, ∑ j : Fin N,
          t ^ (s / 2 - 1) * (1 - Real.exp (-Real.pi * t * (R * ‖X₀.1 i - X₀.1 j‖) ^ 2))) (Set.Ioi 0) volume :=
        (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hterm_int i j).const_mul (1 / (N : ℝ))
      exact IntegrableOn.congr_fun hsum_int
        (fun t _ => by
          rw [sub_gaussH M.vol d X₀.1 t (by omega)]
          simp_rw [← Finset.mul_sum]; ring) measurableSet_Ioi
    have hH_eq : rieszEnergy s X₀.1 =
        cFac * ∫ t in Set.Ioi (0 : ℝ), t ^ (s / 2 - 1) * ((N : ℝ) - gaussH M.vol d X₀.1 t) := by
      have hI : (∫ t in Set.Ioi (0 : ℝ), t ^ (s / 2 - 1) * ((N : ℝ) - gaussH M.vol d X₀.1 t)) =
          (1 / (N : ℝ)) * ∑ i : Fin N, ∑ j : Fin N,
            ∫ t in Set.Ioi (0 : ℝ), t ^ (s / 2 - 1) * (1 - Real.exp (-Real.pi * t * (R * ‖X₀.1 i - X₀.1 j‖) ^ 2)) := by
        have hrew : ∀ t ∈ Set.Ioi (0 : ℝ), t ^ (s / 2 - 1) * ((N : ℝ) - gaussH M.vol d X₀.1 t) =
            (1 / (N : ℝ)) * ∑ i : Fin N, ∑ j : Fin N,
              t ^ (s / 2 - 1) * (1 - Real.exp (-Real.pi * t * (R * ‖X₀.1 i - X₀.1 j‖) ^ 2)) := fun t _ => by
          rw [sub_gaussH M.vol d X₀.1 t (by omega), ← mul_assoc, mul_comm (t ^ (s / 2 - 1)), mul_assoc, Finset.mul_sum]
          congr 1; exact Finset.sum_congr rfl fun _ _ => Finset.mul_sum _ _ _
        rw [setIntegral_congr_fun measurableSet_Ioi hrew, integral_const_mul,
          integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
            (mellin_rpow_neg (by linarith : -1 < s / 2) (by linarith : s / 2 < 0) (by positivity)).1]
        congr 1; refine Finset.sum_congr rfl fun i _ =>
          integral_finsetSum _ fun j _ =>
            (mellin_rpow_neg (by linarith : -1 < s / 2) (by linarith : s / 2 < 0) (by positivity)).1
      rw [hI]
      have heach : ∀ i j : Fin N,
          (∫ t in Set.Ioi (0 : ℝ), t ^ (s / 2 - 1) * (1 - Real.exp (-Real.pi * t * (R * ‖X₀.1 i - X₀.1 j‖) ^ 2))) =
          (-mellinK (s / 2))⁻¹ * (if i = j then 0 else (R * ‖X₀.1 i - X₀.1 j‖) ^ (-s)) := by
        intro i j
        have hm := (mellin_rpow_neg (by linarith : -1 < s / 2) (by linarith : s / 2 < 0)
          (mul_nonneg hR_pos.le (norm_nonneg (X₀.1 i - X₀.1 j)))).2
        rw [show -2 * (s / 2) = -s by ring] at hm
        by_cases h : i = j
        · subst h; simp only [sub_self, norm_zero, mul_zero, Real.zero_rpow (by linarith : -s ≠ 0), ↓reduceIte, mul_zero] at hm ⊢
          exact (mul_eq_zero.mp hm.symm).resolve_left hnegK_pos.ne'
        · simp only [h, ↓reduceIte]
          rw [hm, inv_mul_cancel_left₀ hnegK_pos.ne']
      simp_rw [heach, ← Finset.mul_sum]
      dsimp [cFac, rieszEnergy]
      have hRs : M.vol ^ (-s / (d : ℝ)) * (N : ℝ) ^ (1 + s / (d : ℝ)) * (1 / (N : ℝ)) * R ^ (-s) = 1 := by
        have h1 := microScale_mul_rpow_neg (d := d) M.vol_pos (by omega : 0 < N) s
        have h2' : R ^ s * R ^ (-s) = 1 := by rw [← Real.rpow_add hR_pos, add_neg_cancel, Real.rpow_zero]
        dsimp [R] at h2' ⊢
        calc M.vol ^ (-s / (d : ℝ)) * (N : ℝ) ^ (1 + s / (d : ℝ)) * (1 / (N : ℝ)) * (microScale M.vol d N) ^ (-s)
            = ((N : ℝ) * (microScale M.vol d N) ^ s) * (1 / (N : ℝ)) * (microScale M.vol d N) ^ (-s) := by rw [h1]
          _ = ((N : ℝ) * (1 / (N : ℝ))) * ((microScale M.vol d N) ^ s * (microScale M.vol d N) ^ (-s)) := by ring
          _ = 1 := by rw [h2', mul_one_div_cancel hN_pos.ne', one_mul]
      have hsum_R : (∑ i : Fin N, ∑ j : Fin N, if i = j then (0 : ℝ) else (R * ‖X₀.1 i - X₀.1 j‖) ^ (-s)) =
          R ^ (-s) * ∑ i : Fin N, ∑ j : Fin N, if i = j then (0 : ℝ) else ‖X₀.1 i - X₀.1 j‖ ^ (-s) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
        by_cases h : i = j
        · simp [h]
        · simp only [h, ↓reduceIte, Real.mul_rpow hR_pos.le (norm_nonneg _)]
      rw [hsum_R]
      symm
      calc M.vol ^ (-s / (d : ℝ)) * (N : ℝ) ^ (1 + s / (d : ℝ)) * -mellinK (s / 2) *
            (1 / (N : ℝ) * ((-mellinK (s / 2))⁻¹ * (R ^ (-s) * ∑ i : Fin N, ∑ j : Fin N, if i = j then (0 : ℝ) else ‖X₀.1 i - X₀.1 j‖ ^ (-s))))
          = (-mellinK (s / 2) * (-mellinK (s / 2))⁻¹) *
            (M.vol ^ (-s / (d : ℝ)) * (N : ℝ) ^ (1 + s / (d : ℝ)) * (1 / (N : ℝ)) * R ^ (-s)) *
            (∑ i : Fin N, ∑ j : Fin N, if i = j then (0 : ℝ) else ‖X₀.1 i - X₀.1 j‖ ^ (-s)) := by ring
        _ = _ := by rw [mul_inv_cancel₀ hnegK_pos.ne', hRs, one_mul, one_mul]
    have hsub := integral_sub hB_sub_int hH_int
    have hrew : (∫ t in Set.Ioi (0 : ℝ), (t ^ (s / 2 - 1) * ((N : ℝ) - gaussB M.volMeasure M.basePoint M.vol d N t) -
          t ^ (s / 2 - 1) * ((N : ℝ) - gaussH M.vol d X₀.1 t))) =
        ∫ t in Set.Ioi (0 : ℝ), t ^ (s / 2 - 1) * gaussD M.volMeasure M.basePoint M.vol d X₀.1 t :=
      setIntegral_congr_fun measurableSet_Ioi fun _ _ => by unfold gaussD; ring
    rw [hrew] at hsub
    have hmul := congrArg (cFac * ·) hsub
    dsimp [cFac] at hH_eq hmul ⊢; linarith [h2, hH_eq, hmul]
  -- Tonelli on `F ω t = ofReal (t^(s/2 - 1) * (N - gaussH(X ω, t)))`.
  let F : Ω → ℝ → ℝ≥0∞ := fun ω t => ENNReal.ofReal (t ^ (s / 2 - 1) * ((N : ℝ) - gaussH M.vol d (X ω) t))
  have hF_meas : Measurable (Function.uncurry F) := by
    refine ENNReal.continuous_ofReal.measurable.comp ?_
    refine ((measurable_snd.pow_const _).mul ?_)
    refine (measurable_const.sub (measurable_const.mul (Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => ?_)))
    exact Real.continuous_exp.measurable.comp
      (((measurable_const.mul measurable_snd).mul
        ((measurable_const.mul (((hX_meas i).comp measurable_fst).sub ((hX_meas j).comp measurable_fst)).norm).pow_const 2)))
  have hswap := lintegral_lintegral_swap hF_meas.aemeasurable (μ := μ) (ν := volume.restrict (Set.Ioi (0 : ℝ)))
  have hE_nn : ∀ ω : Ω, 0 ≤ rieszEnergy s (X ω) := fun ω =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
  have hE_meas : Measurable (fun ω : Ω => rieszEnergy s (X ω)) := by
    unfold rieszEnergy
    refine Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => ?_
    by_cases h : i = j
    · simp only [h, ↓reduceIte]; exact measurable_const
    · simp only [h, ↓reduceIte]; exact (((hX_meas i).sub (hX_meas j)).norm).pow_const _
  have hE_int : Integrable (fun ω : Ω => rieszEnergy s (X ω)) μ := by
    refine (integrable_const ((N : ℝ) ^ 2 * D_M ^ (-s))).mono' hE_meas.aestronglyMeasurable ?_
    filter_upwards [hX_valid] with ω ⟨hmem, _⟩
    rw [Real.norm_of_nonneg (hE_nn ω)]
    unfold rieszEnergy
    calc ∑ i : Fin N, ∑ j : Fin N, (if i = j then (0 : ℝ) else ‖X ω i - X ω j‖ ^ (-s))
        ≤ ∑ _i : Fin N, ∑ _j : Fin N, D_M ^ (-s) := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          split_ifs
          · positivity
          · exact Real.rpow_le_rpow (norm_nonneg _) (hD_M _ (hmem i) _ (hmem j)) (by linarith)
      _ = (N : ℝ) ^ 2 * D_M ^ (-s) := by simp [Finset.sum_const, Fintype.card_fin, sq, mul_assoc]
  -- Evaluate `∫ ω, rieszEnergy s (X ω) ∂μ` via `hswap`.
  have hLHS : (∫⁻ ω, (∫⁻ t in Set.Ioi (0 : ℝ), F ω t) ∂μ) =
      ENNReal.ofReal (cFac⁻¹ * ∫ ω, rieszEnergy s (X ω) ∂μ) := by
    rw [← integral_const_mul, ofReal_integral_eq_lintegral_ofReal (hE_int.const_mul _)
      (Eventually.of_forall fun ω => mul_nonneg (inv_nonneg.mpr hcFac_pos.le) (hE_nn ω))]
    refine lintegral_congr_ae ?_
    filter_upwards [hX_valid] with ω hω
    let Xω : Config M.carrier N := ⟨X ω, hω⟩
    have hH_int : IntegrableOn (fun t : ℝ => t ^ (s / 2 - 1) * ((N : ℝ) - gaussH M.vol d Xω.1 t)) (Set.Ioi 0) volume := by
      have hsum_int : IntegrableOn (fun t : ℝ => (1 / (N : ℝ)) * ∑ i : Fin N, ∑ j : Fin N,
          t ^ (s / 2 - 1) * (1 - Real.exp (-Real.pi * t * (R * ‖Xω.1 i - Xω.1 j‖) ^ 2))) (Set.Ioi 0) volume :=
        (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
          (mellin_rpow_neg (by linarith : -1 < s / 2) (by linarith : s / 2 < 0) (mul_nonneg hR_pos.le (norm_nonneg _))).1).const_mul (1 / (N : ℝ))
      exact IntegrableOn.congr_fun hsum_int
        (fun t _ => by
          rw [sub_gaussH M.vol d Xω.1 t (by omega)]
          simp_rw [← Finset.mul_sum]; ring) measurableSet_Ioi
    have h2 := rieszEnergy_mellin_neg M Xω hN2 hs0 hs1
    have hsub := integral_sub hB_sub_int hH_int
    have hrew : (∫ t in Set.Ioi (0 : ℝ), (t ^ (s / 2 - 1) * ((N : ℝ) - gaussB M.volMeasure M.basePoint M.vol d N t) -
          t ^ (s / 2 - 1) * ((N : ℝ) - gaussH M.vol d Xω.1 t))) =
        ∫ t in Set.Ioi (0 : ℝ), t ^ (s / 2 - 1) * gaussD M.volMeasure M.basePoint M.vol d Xω.1 t :=
      setIntegral_congr_fun measurableSet_Ioi fun _ _ => by unfold gaussD; ring
    rw [hrew] at hsub
    have hH_val : rieszEnergy s Xω.1 =
        cFac * ∫ t in Set.Ioi (0 : ℝ), t ^ (s / 2 - 1) * ((N : ℝ) - gaussH M.vol d Xω.1 t) := by
      have hmul := congrArg (cFac * ·) hsub
      dsimp [cFac] at hB_eq hmul ⊢; linarith [h2, hB_eq, hmul]
    dsimp [F]
    rw [← ofReal_integral_eq_lintegral_ofReal hH_int
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          exact mul_nonneg (Real.rpow_nonneg ht.le _) (hN_sub_H_nn ω t ht.le))]
    congr 1; rw [hH_val]; field_simp [hcFac_pos.ne']
  -- Lower bound `∫⁻ t in Ioi 0, ∫⁻ ω, F ω t ∂μ` using `E[gaussD t] ≤ frac * U ε t + residual(t)`.
  let frac : ℝ := ((K * P.L ^ d : ℕ) : ℝ) / (N : ℝ)
  let Rsum : ℝ := (1 / (N : ℝ)) * ∑ j : Fin m_res,
    ((1 / (s / 2 + 1) + 1 / (-(s / 2))) * Real.pi ^ (-(s / 2)) * (R * diam j) ^ (-s))
  have hRHS_ge : ENNReal.ofReal ((∫ t in Set.Ioi (0 : ℝ), t ^ (s / 2 - 1) * ((N : ℝ) - gaussB M.volMeasure M.basePoint M.vol d N t)) -
        (frac * I_U + Rsum)) ≤
      ∫⁻ t in Set.Ioi (0 : ℝ), ∫⁻ ω, F ω t ∂μ := by
    have hinner : ∀ t ∈ Set.Ioi (0 : ℝ), (∫⁻ ω, F ω t ∂μ) =
        ENNReal.ofReal (t ^ (s / 2 - 1) * (((N : ℝ) - gaussB M.volMeasure M.basePoint M.vol d N t) -
          ∫ ω, gaussD M.volMeasure M.basePoint M.vol d (X ω) t ∂μ)) := by
      intro t ht
      have hH_int : Integrable (fun ω => t ^ (s / 2 - 1) * ((N : ℝ) - gaussH M.vol d (X ω) t)) μ :=
        (((integrable_const ((N : ℝ) - gaussB M.volMeasure M.basePoint M.vol d N t)).sub (hExp_D t ht).1).const_mul (t ^ (s / 2 - 1))).congr
          (Eventually.of_forall fun ω => by dsimp only [Pi.sub_apply]; unfold gaussD; ring)
      dsimp [F]
      rw [← ofReal_integral_eq_lintegral_ofReal hH_int
        (Eventually.of_forall fun ω => mul_nonneg (Real.rpow_nonneg ht.le _) (hN_sub_H_nn ω t ht.le)),
        integral_const_mul]
      congr 2
      have hrew : (fun ω => (N : ℝ) - gaussH M.vol d (X ω) t) =
          fun ω => ((N : ℝ) - gaussB M.volMeasure M.basePoint M.vol d N t) - gaussD M.volMeasure M.basePoint M.vol d (X ω) t := by
        ext ω; unfold gaussD; ring
      rw [hrew, integral_sub (integrable_const _) (hExp_D t ht).1, integral_const, probReal_univ, one_smul]
    rw [setLIntegral_congr_fun measurableSet_Ioi hinner]
    let resFn : ℝ → ℝ := fun t => (1 / (N : ℝ)) * ∑ j : Fin m_res, t ^ (s / 2 - 1) * min 1 (Real.pi * t * (R * diam j) ^ 2)
    have hres_int : IntegrableOn resFn (Set.Ioi 0) volume :=
      (integrable_finsetSum _ fun j _ => (residual_mellin_bound_neg hs0 hs1 (mul_nonneg hR_pos.le (hdiam_nn j))).1).const_mul _
    have hres_le : (∫ t in Set.Ioi (0 : ℝ), resFn t) ≤ Rsum := by
      dsimp [resFn, Rsum]
      rw [integral_const_mul, integral_finsetSum _ fun j _ =>
        (residual_mellin_bound_neg hs0 hs1 (mul_nonneg hR_pos.le (hdiam_nn j))).1]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ =>
        (residual_mellin_bound_neg hs0 hs1 (mul_nonneg hR_pos.le (hdiam_nn j))).2) (by positivity)
    have hU_int_all : IntegrableOn (fun t : ℝ => t ^ (s / 2 - 1) * U ε t) (Set.Ioi 0) volume := by
      have h1i : IntegrableOn (fun t : ℝ => t ^ (s / 2 - 1) * U ε t) (Set.Ioi 1) volume :=
        IntegrableOn.congr_fun (((hU_int ε hε0 hε1).2 (s / 2 - 1) (by linarith)).add hadd1i)
          (fun _ _ => by dsimp only [Pi.add_apply]; ring) measurableSet_Ioi
      rw [← Set.Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1)]
      exact ((hU_int ε hε0 hε1).1 (s / 2 - 1) (by linarith)).union h1i
    have hU_eval : (∫ t in Set.Ioi (0 : ℝ), t ^ (s / 2 - 1) * U ε t) = I_U := by
      have h1i : IntegrableOn (fun t : ℝ => t ^ (s / 2 - 1) * U ε t) (Set.Ioi 1) volume :=
        IntegrableOn.congr_fun (((hU_int ε hε0 hε1).2 (s / 2 - 1) (by linarith)).add hadd1i)
          (fun _ _ => by dsimp only [Pi.add_apply]; ring) measurableSet_Ioi
      rw [← Set.Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1),
        setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi ((hU_int ε hε0 hε1).1 (s / 2 - 1) (by linarith)) h1i]
    let lowFn : ℝ → ℝ := fun t =>
      t ^ (s / 2 - 1) * ((N : ℝ) - gaussB M.volMeasure M.basePoint M.vol d N t) -
        (frac * (t ^ (s / 2 - 1) * U ε t) + resFn t)
    have hU_mul_int : IntegrableOn (fun t : ℝ => frac * (t ^ (s / 2 - 1) * U ε t)) (Set.Ioi 0) volume :=
      hU_int_all.const_mul frac
    have hU_res_int : IntegrableOn (fun t : ℝ => frac * (t ^ (s / 2 - 1) * U ε t) + resFn t) (Set.Ioi 0) volume :=
      hU_mul_int.add hres_int
    have hlow_int : IntegrableOn lowFn (Set.Ioi 0) volume :=
      hB_sub_int.sub hU_res_int
    have hlow_le : (∫ t in Set.Ioi (0 : ℝ), t ^ (s / 2 - 1) * ((N : ℝ) - gaussB M.volMeasure M.basePoint M.vol d N t)) -
        (frac * I_U + Rsum) ≤ ∫ t in Set.Ioi (0 : ℝ), lowFn t := by
      dsimp [lowFn]
      rw [integral_sub hB_sub_int hU_res_int, integral_add hU_mul_int hres_int, integral_const_mul, hU_eval]
      linarith
    have hED_le_U : ∀ t ∈ Set.Ioi (0 : ℝ),
        t ^ (s / 2 - 1) * (∫ ω, gaussD M.volMeasure M.basePoint M.vol d (X ω) t ∂μ) ≤
        frac * (t ^ (s / 2 - 1) * U ε t) + resFn t := by
      intro t ht
      have hb := hExp_D t ht
      have h1 : (∫ ω, gaussD M.volMeasure M.basePoint M.vol d (X ω) t ∂μ) ≤
          frac * U ε t + (1 / (N : ℝ)) * ∑ j : Fin m_res, min 1 (Real.pi * t * (R * diam j) ^ 2) := by
        dsimp only [U]
        split_ifs with ht1
        · rcases le_total (16 * Real.pi * (d : ℝ) * (P.L : ℝ) ^ (d + 2) * t)
              (1 + P.S_flat (t * (1 + ε)⁻¹ ^ 2) - P.I_flat (t * (1 + ε) ^ 2)) with hmin | hmin
          · rw [min_eq_left hmin]; exact hb.2.2.2
          · rw [min_eq_right hmin]; exact hb.2.2.1
        · exact hb.2.2.1
      have h2 := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg ht.le (s / 2 - 1))
      have hres_rw : t ^ (s / 2 - 1) * ((1 / (N : ℝ)) * ∑ j : Fin m_res, min 1 (Real.pi * t * (R * diam j) ^ 2)) = resFn t := by
        dsimp [resFn]; rw [← mul_assoc, mul_comm (t ^ (s / 2 - 1)), mul_assoc, Finset.mul_sum]
      linarith
    -- Compare `ENNReal.ofReal (∫ lowFn)` with `∫⁻ ofReal (...)` via `le_trans (ENNReal.ofReal_le_ofReal hlow_le)`.
    have hED_int_pos : IntegrableOn (fun t : ℝ => t ^ (s / 2 - 1) *
        (((N : ℝ) - gaussB M.volMeasure M.basePoint M.vol d N t) -
          ∫ ω, gaussD M.volMeasure M.basePoint M.vol d (X ω) t ∂μ)) (Set.Ioi 0) volume := by
      have hmeas_t : AEStronglyMeasurable (fun t : ℝ => t ^ (s / 2 - 1) *
          (((N : ℝ) - gaussB M.volMeasure M.basePoint M.vol d N t) -
            ∫ ω, gaussD M.volMeasure M.basePoint M.vol d (X ω) t ∂μ)) (volume.restrict (Set.Ioi (0 : ℝ))) := by
        -- Equal a.e. to `t ↦ (∫⁻ ω, F ω t ∂μ).toReal`
        have h1 : ∀ t ∈ Set.Ioi (0 : ℝ), t ^ (s / 2 - 1) *
            (((N : ℝ) - gaussB M.volMeasure M.basePoint M.vol d N t) -
              ∫ ω, gaussD M.volMeasure M.basePoint M.vol d (X ω) t ∂μ) = (∫⁻ ω, F ω t ∂μ).toReal := fun t ht => by
          rw [hinner t ht, ENNReal.toReal_ofReal ?_]
          have hnn : 0 ≤ ∫ ω, ((N : ℝ) - gaussH M.vol d (X ω) t) ∂μ :=
            integral_nonneg fun ω => hN_sub_H_nn ω t ht.le
          have hrew : (fun ω => (N : ℝ) - gaussH M.vol d (X ω) t) =
              fun ω => ((N : ℝ) - gaussB M.volMeasure M.basePoint M.vol d N t) - gaussD M.volMeasure M.basePoint M.vol d (X ω) t := by
            ext ω; unfold gaussD; ring
          rw [hrew, integral_sub (integrable_const _) (hExp_D t ht).1, integral_const, probReal_univ, one_smul] at hnn
          exact mul_nonneg (Real.rpow_nonneg ht.le _) hnn
        refine ((hF_meas.lintegral_prod_left (μ := μ)).ennreal_toReal.aestronglyMeasurable).congr ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht; exact (h1 t ht).symm
      refine Integrable.mono' hB_sub_int hmeas_t ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have hD_nn := (hExp_D t ht).2.1
      have hsub_nn : 0 ≤ ((N : ℝ) - gaussB M.volMeasure M.basePoint M.vol d N t) -
          ∫ ω, gaussD M.volMeasure M.basePoint M.vol d (X ω) t ∂μ := by
        have hnn : 0 ≤ ∫ ω, ((N : ℝ) - gaussH M.vol d (X ω) t) ∂μ :=
          integral_nonneg fun ω => hN_sub_H_nn ω t ht.le
        have hrew : (fun ω => (N : ℝ) - gaussH M.vol d (X ω) t) =
            fun ω => ((N : ℝ) - gaussB M.volMeasure M.basePoint M.vol d N t) - gaussD M.volMeasure M.basePoint M.vol d (X ω) t := by
          ext ω; unfold gaussD; ring
        rw [hrew, integral_sub (integrable_const _) (hExp_D t ht).1, integral_const, probReal_univ, one_smul] at hnn
        exact hnn
      rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg ht.le _) hsub_nn)]
      exact mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg ht.le _)
    have hnn_ae : ∀ᵐ t ∂(volume.restrict (Set.Ioi (0 : ℝ))),
        0 ≤ t ^ (s / 2 - 1) * (((N : ℝ) - gaussB M.volMeasure M.basePoint M.vol d N t) -
          ∫ ω, gaussD M.volMeasure M.basePoint M.vol d (X ω) t ∂μ) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have hnn : 0 ≤ ∫ ω, ((N : ℝ) - gaussH M.vol d (X ω) t) ∂μ :=
        integral_nonneg fun ω => hN_sub_H_nn ω t ht.le
      have hrew : (fun ω => (N : ℝ) - gaussH M.vol d (X ω) t) =
          fun ω => ((N : ℝ) - gaussB M.volMeasure M.basePoint M.vol d N t) - gaussD M.volMeasure M.basePoint M.vol d (X ω) t := by
        ext ω; unfold gaussD; ring
      rw [hrew, integral_sub (integrable_const _) (hExp_D t ht).1, integral_const, probReal_univ, one_smul] at hnn
      exact mul_nonneg (Real.rpow_nonneg ht.le _) hnn
    rw [← ofReal_integral_eq_lintegral_ofReal hED_int_pos hnn_ae]
    apply ENNReal.ofReal_le_ofReal
    refine hlow_le.trans (setIntegral_mono_on hlow_int hED_int_pos measurableSet_Ioi fun t ht => ?_)
    dsimp [lowFn]; linarith [hED_le_U t ht]
  -- Extract the lower bound on `∫ ω, rieszEnergy s (X ω) ∂μ`.
  rw [hLHS] at hswap
  have hE_exp_ge : contRieszEnergy M.probMeasure s * (N : ℝ) ^ 2 +
      M.vol ^ (-s / (d : ℝ)) * (N : ℝ) ^ (1 + s / (d : ℝ)) * (mellinK (s / 2) * (frac * I_U + Rsum)) ≤
      ∫ ω, rieszEnergy s (X ω) ∂μ := by
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hRHS_ge.trans hswap.symm.le)
    rw [ENNReal.toReal_ofReal (mul_nonneg (inv_nonneg.mpr hcFac_pos.le) (integral_nonneg hE_nn))] at h1
    have h2 : (∫ t in Set.Ioi (0 : ℝ), t ^ (s / 2 - 1) * ((N : ℝ) - gaussB M.volMeasure M.basePoint M.vol d N t)) -
        (frac * I_U + Rsum) ≤ cFac⁻¹ * ∫ ω, rieszEnergy s (X ω) ∂μ := by
      by_cases hnn : 0 ≤ (∫ t in Set.Ioi (0 : ℝ), t ^ (s / 2 - 1) * ((N : ℝ) - gaussB M.volMeasure M.basePoint M.vol d N t)) -
          (frac * I_U + Rsum)
      · rwa [ENNReal.toReal_ofReal hnn] at h1
      · linarith [mul_nonneg (inv_nonneg.mpr hcFac_pos.le) (integral_nonneg (μ := μ) hE_nn)]
    have h3 := mul_le_mul_of_nonneg_left h2 hcFac_pos.le
    rw [mul_inv_cancel_left₀ hcFac_pos.ne', mul_sub, ← hB_eq] at h3
    dsimp [cFac] at h3; linarith
  rcases exists_valid_ge_of_integral_ge μ hX_valid hE_int hE_exp_ge with ⟨ω, hω_valid, hω_ge⟩
  have hle_opt : rieszEnergy s (X ω) ≤ optRieszEnergy M.carrier s N := by
    simp only [optRieszEnergy, not_lt.mpr hs1.le, ↓reduceIte]
    refine le_csSup ⟨(N : ℝ) ^ 2 * D_M ^ (-s), ?_⟩ ⟨⟨X ω, hω_valid⟩, rfl⟩
    rintro E ⟨X', rfl⟩
    unfold rieszEnergy
    calc ∑ i : Fin N, ∑ j : Fin N, (if i = j then (0 : ℝ) else ‖X'.1 i - X'.1 j‖ ^ (-s))
        ≤ ∑ _i : Fin N, ∑ _j : Fin N, D_M ^ (-s) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
            split_ifs
            · positivity
            · exact Real.rpow_le_rpow (norm_nonneg _) (hD_M _ (X'.2.1 i) _ (X'.2.1 j)) (by linarith)
      _ = (N : ℝ) ^ 2 * D_M ^ (-s) := by simp [Finset.sum_const, Fintype.card_fin, sq, mul_assoc]
  have hquot_ge : frac * (mellinK (s / 2) * I_U) - (-mellinK (s / 2)) * Rsum ≤
      (optRieszEnergy M.carrier s N - contRieszEnergy M.probMeasure s * (N : ℝ) ^ 2) /
        (M.vol ^ (-s / (d : ℝ)) * (N : ℝ) ^ (1 + s / (d : ℝ))) := by
    rw [le_div_iff₀ hscale_pos]; linarith
  -- Bound the two error terms by `η / 8` each.
  have hfrac_le1 : frac ≤ 1 := by
    dsimp [frac]; rw [div_le_one hN_pos]; exact_mod_cast (by omega : K * P.L ^ d ≤ N)
  have h1mfrac : 1 - frac ≤ (C_res / M.vol) / R := by
    have h1 : 1 - frac = (m_res : ℝ) / (N : ℝ) := by
      dsimp [frac]; field_simp [hN_pos.ne']
      have : ((K * P.L ^ d : ℕ) : ℝ) + (m_res : ℝ) = (N : ℝ) := by exact_mod_cast hKm
      linarith
    have hRd : R ^ d = (N : ℝ) / M.vol := by
      have h := microScale_rpow_d M.vol_pos hd_pos (by omega : 0 < N)
      simpa [R, Real.rpow_natCast] using h
    have hRd_split : R ^ d = R ^ (d - 1) * R := by rw [← pow_succ, Nat.sub_add_cancel hd_pos]
    rw [h1]
    calc (m_res : ℝ) / (N : ℝ) ≤ (C_res * R ^ (d - 1)) / (N : ℝ) := div_le_div_of_nonneg_right hm_res_bd hN_pos.le
      _ = (C_res / M.vol) / R := by
          have hN_eq : (N : ℝ) = M.vol * (R ^ (d - 1) * R) := by rw [← hRd_split, hRd]; field_simp [M.vol_pos.ne']
          rw [hN_eq]; have hRd1_ne : R ^ (d - 1) ≠ 0 := pow_ne_zero _ hR_pos.ne'
          field_simp [M.vol_pos.ne', hR_pos.ne', hRd1_ne]
  have herr1 : mellinK (s / 2) * I_U - frac * (mellinK (s / 2) * I_U) ≤ η / 8 := by
    have h1 : mellinK (s / 2) * I_U - frac * (mellinK (s / 2) * I_U) ≤
        (1 - frac) * |mellinK (s / 2) * I_U| := by
      have h2 := mul_le_mul_of_nonneg_left (le_abs_self (mellinK (s / 2) * I_U)) (sub_nonneg.mpr hfrac_le1)
      linarith
    have h2 := mul_le_mul_of_nonneg_right h1mfrac (abs_nonneg (mellinK (s / 2) * I_U))
    have h3 : C_res / M.vol * |mellinK (s / 2) * I_U| * (1 / R) < η / 8 := by simpa [R] using hsmall1
    linarith [show (C_res / M.vol) / R * |mellinK (s / 2) * I_U| =
      C_res / M.vol * |mellinK (s / 2) * I_U| * (1 / R) by ring]
  have herr2 : (-mellinK (s / 2)) * Rsum ≤ η / 8 := by
    have hmom := hdiam_mom (-s) (by linarith) (by linarith)
    have hcoeff_nn : 0 ≤ (-mellinK (s / 2)) * ((1 / (s / 2 + 1) + 1 / (-(s / 2))) * Real.pi ^ (-(s / 2))) := by
      have : 0 < s / 2 + 1 := by linarith
      have : 0 < -(s / 2) := by linarith
      positivity
    have hRsum_eq : (-mellinK (s / 2)) * Rsum =
        ((-mellinK (s / 2)) * ((1 / (s / 2 + 1) + 1 / (-(s / 2))) * Real.pi ^ (-(s / 2)))) *
          ((1 / (N : ℝ)) * ∑ j : Fin m_res, (R * diam j) ^ (-s)) := by
      dsimp [Rsum]; rw [← Finset.mul_sum]; ring
    rw [hRsum_eq]
    have h1 := mul_le_mul_of_nonneg_left hmom hcoeff_nn
    have h2 : Cres_neg * R ^ (-(1 - (-s) / (d : ℝ))) < η / 8 := by simpa [R] using hsmall2
    have hexp_eq : (-s) / (d : ℝ) - 1 = -(1 - (-s) / (d : ℝ)) := by ring
    rw [hexp_eq] at h1
    have h3 : ((-mellinK (s / 2)) * ((1 / (s / 2 + 1) + 1 / (-(s / 2))) * Real.pi ^ (-(s / 2)))) *
        (C_fn (-s) * (1 + C_res) * R ^ (-(1 - (-s) / (d : ℝ)))) =
        Cres_neg * R ^ (-(1 - (-s) / (d : ℝ))) := by dsimp [Cres_neg]; ring
    linarith
  linarith

set_option maxHeartbeats 600000 in
/-- Logarithmic asymptotic upper bound on `optLogEnergy M.carrier N`. -/
lemma optLog_upper {d m : ℕ} (Λ : UnitLattice d) (M : HomogeneousManifold d m)
    (hd : 2 ≤ d) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ N : ℕ in atTop,
      (optLogEnergy M.carrier N - contLogEnergy M.probMeasure * (N : ℝ) ^ 2 +
        (1 / (d : ℝ)) * (N : ℝ) * Real.log (N : ℝ) -
        (Real.log M.vol / (d : ℝ)) * (N : ℝ)) / (N : ℝ) ≤ Λ.epsteinZetaDerivZero + η := by
  have hd_pos : 0 < d := by omega
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  -- Step 4: pick a lattice `Γ` within `η / 4` of `Λ.epsteinZetaDerivZero`
  rcases exists_t05_lattice_epstein_close hd Λ 1 one_ne_zero (by linarith)
      (η / 4) (by linarith) with ⟨Γ, cΓ, C₁, hcΓ, hC₁, hfloor, hdisc, _, hZ'_close⟩
  -- Step 3: pick `L ≥ L₀` within `η / 4`
  rcases FlatCubeParams.exists_flatCubeParams_family hd Γ cΓ hcΓ hfloor C₁ hC₁ hdisc with
    ⟨L₀, hL₀2, hL_thresh⟩
  let Pfam : ∀ L : ℕ, L₀ ≤ L → FlatCubeParams d := fun L hL =>
    { hd := hd, Γ := Γ, cΓ := cΓ, hcΓ := hcΓ, hfloor := hfloor,
      C₁ := C₁, hC₁ := hC₁, hdisc := hdisc, L := L, hL2 := le_trans hL₀2 hL,
      hL_thresh := hL_thresh L hL }
  have hL_lim := (mellin_D_flat_tendsto hd Γ C₁ hC₁ L₀ Pfam (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)).2.2
  rcases (Metric.tendsto_atTop.mp hL_lim) (η / 4) (by linarith) with ⟨L₁, hL₁⟩
  let L : ℕ := max L₀ L₁
  let P : FlatCubeParams d := Pfam L (le_max_left _ _)
  have hL_close : (1 / 2 : ℝ) * ∫ t in Set.Ioi (0 : ℝ), (P.D_flat t - 1 + Real.exp (-Real.pi * t)) / t <
      Γ.epsteinZetaDerivZero + η / 4 := by
    have h1 := hL₁ L (le_max_right _ _)
    have hL0L : L₀ ≤ L := le_max_left _ _
    rw [Real.dist_eq, abs_lt] at h1
    simp only [hL0L, ↓reduceDIte] at h1
    linarith [h1.2]
  -- Step 2: pick `ε = 1 / (k + 4) ∈ (0, 1/2)`
  rcases mellin_curved_bound_le_D_flat_of_eps_small P with ⟨hU_int, hU01_lim, hU1i_lim⟩
  let U : ℝ → ℝ → ℝ := fun ε t =>
    if t ≤ 1 then
      min (16 * Real.pi * (d : ℝ) * (P.L : ℝ) ^ (d + 2) * t)
        (1 + P.S_flat (t * (1 + ε)⁻¹ ^ 2) - P.I_flat (t * (1 + ε) ^ 2))
    else
      1 + P.S_flat (t * (1 + ε)⁻¹ ^ 2) - P.I_flat (t * (1 + ε) ^ 2)
  rcases hU01_lim (-1 : ℝ) (by norm_num) with ⟨lim01, hlim01_le, hlim01_tend⟩
  have hlim1i_tend := hU1i_lim (-1 : ℝ) (by linarith)
  have hh01 : IntegrableOn (fun t : ℝ => (Real.exp (-Real.pi * t) - 1) / t) (Set.Ioc 0 1) volume := by
    refine Integrable.mono' (integrableOn_const (by simp) : IntegrableOn (fun _ : ℝ => Real.pi) (Set.Ioc 0 1) volume)
      ((((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.sub continuousOn_const).div
        continuousOn_id (fun t ht => ht.1.ne')).aestronglyMeasurable measurableSet_Ioc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_eq_abs, abs_div, abs_of_pos ht.1]
    have h1 : Real.exp (-Real.pi * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos, ht.1])
    have h2 : 1 - Real.pi * t ≤ Real.exp (-Real.pi * t) := by have := Real.add_one_le_exp (-Real.pi * t); linarith
    rw [abs_of_nonpos (by linarith), neg_sub, div_le_iff₀ ht.1]; linarith
  have hh1i : IntegrableOn (fun t : ℝ => Real.exp (-Real.pi * t) / t) (Set.Ioi 1) volume := by
    refine Integrable.mono' ((integral_Ioi_one_rpow (by norm_num : (-2 : ℝ) < -1)).1.const_mul (1 / Real.pi))
      (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.div
        continuousOn_id (fun t ht => (lt_trans zero_lt_one ht).ne')).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := lt_trans zero_lt_one ht
    rw [Real.norm_of_nonneg (div_nonneg (Real.exp_nonneg _) ht0.le)]
    have h1 : Real.pi * t ≤ Real.exp (Real.pi * t) := by have := Real.add_one_le_exp (Real.pi * t); linarith
    have hexp_le : Real.exp (-Real.pi * t) ≤ 1 / (Real.pi * t) := by
      rw [show -Real.pi * t = -(Real.pi * t) by ring, Real.exp_neg, one_div]; exact inv_anti₀ (mul_pos Real.pi_pos ht0) h1
    calc Real.exp (-Real.pi * t) / t ≤ (1 / (Real.pi * t)) / t := div_le_div_of_nonneg_right hexp_le ht0.le
      _ = (1 / Real.pi) * t ^ (-2 : ℝ) := by
          rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg ht0.le, Real.rpow_natCast]
          field_simp [Real.pi_pos.ne', ht0.ne']
  let C_exp : ℝ := (∫ t in Set.Ioc (0 : ℝ) 1, (Real.exp (-Real.pi * t) - 1) / t) +
    (∫ t in Set.Ioi (1 : ℝ), Real.exp (-Real.pi * t) / t)
  have hcomb_eps : Tendsto (fun k : ℕ =>
      (1 / 2 : ℝ) * (((∫ t in Set.Ioc (0 : ℝ) 1, t ^ (-1 : ℝ) * U (1 / ((k : ℝ) + 4)) t) +
        (∫ t in Set.Ioi (1 : ℝ), t ^ (-1 : ℝ) * (U (1 / ((k : ℝ) + 4)) t - 1))) + C_exp))
      atTop (nhds ((1 / 2 : ℝ) * ((lim01 + ∫ t in Set.Ioi (1 : ℝ), t ^ (-1 : ℝ) * (P.D_flat t - 1)) + C_exp))) :=
    (((hlim01_tend.add hlim1i_tend).add tendsto_const_nhds)).const_mul (1 / 2 : ℝ)
  rcases (Metric.tendsto_atTop.mp hcomb_eps) (η / 4) (by linarith) with ⟨k₀, hk₀⟩
  let ε : ℝ := 1 / ((k₀ : ℝ) + 4)
  have hε0 : 0 < ε := by dsimp [ε]; positivity
  have hε1 : ε < 1 / 2 := by
    dsimp [ε]; rw [one_div_lt_one_div (by positivity) (by norm_num)]; linarith [Nat.cast_nonneg (α := ℝ) k₀]
  let I_U : ℝ := (∫ t in Set.Ioc (0 : ℝ) 1, t ^ (-1 : ℝ) * U ε t) +
    (∫ t in Set.Ioi (1 : ℝ), t ^ (-1 : ℝ) * (U ε t - 1))
  have hI_U_le : (1 / 2 : ℝ) * (I_U + C_exp) < Λ.epsteinZetaDerivZero + 3 * η / 4 := by
    have h1 := hk₀ k₀ le_rfl
    rw [Real.dist_eq, abs_lt] at h1
    have hD_split : (∫ t in Set.Ioi (0 : ℝ), (P.D_flat t - 1 + Real.exp (-Real.pi * t)) / t) =
        ((∫ t in Set.Ioc (0 : ℝ) 1, t ^ (-1 : ℝ) * P.D_flat t) +
         (∫ t in Set.Ioi (1 : ℝ), t ^ (-1 : ℝ) * (P.D_flat t - 1))) + C_exp := by
      have hD01 : IntegrableOn (fun t : ℝ => t ^ (-1 : ℝ) * P.D_flat t) (Set.Ioc 0 1) volume := by
        have hL_pos := P.L_pos
        have hL1 : (1 : ℝ) ≤ (P.L : ℝ) := by exact_mod_cast (by have := P.hL2; omega : 1 ≤ P.L)
        have hinv_le1 : ((P.L : ℝ) ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
        have hinv_pos : 0 < ((P.L : ℝ) ^ 2)⁻¹ := inv_pos.mpr (pow_pos hL_pos 2)
        let K_L : ℝ := ((4 : ℝ) ^ d * (2 * Real.pi + 4 * Real.pi ^ 2) ^ d * (6 * P.C₁) ^ 2) *
          (P.L : ℝ) ^ (2 - (d : ℝ)) * (Real.log (2 * (P.L : ℝ))) ^ (2 * d) + 1
        have ha : IntegrableOn (fun t : ℝ => t ^ (-1 : ℝ) * P.D_flat t) (Set.Ioc 0 ((P.L : ℝ) ^ 2)⁻¹) volume := by
          refine Integrable.mono' (((integrableOn_const (by simp) : IntegrableOn (fun _ : ℝ => K_L) (Set.Ioc 0 1) volume).mono_set
            (Set.Ioc_subset_Ioc_right hinv_le1)))
            (((continuousOn_id.rpow_const fun t ht => Or.inl ht.1.ne').mul
              (P.continuousOn_D_flat.mono fun t ht => ht.1)).aestronglyMeasurable measurableSet_Ioc) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
          rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg ht.1.le _) (P.D_flat_nonneg t ht.1))]
          have hv := P.D_flat_very_low_freq t ht.1 ((le_div_iff₀ (pow_pos hL_pos 2)).mp (by rw [one_div]; exact ht.2))
          have hle_K : P.D_flat t ≤ K_L * t := by dsimp [K_L]; nlinarith [ht.1]
          rw [Real.rpow_neg_one]
          calc t⁻¹ * P.D_flat t ≤ t⁻¹ * (K_L * t) := mul_le_mul_of_nonneg_left hle_K (inv_nonneg.mpr ht.1.le)
            _ = K_L := by field_simp [ht.1.ne']
        have hb : IntegrableOn (fun t : ℝ => t ^ (-1 : ℝ) * P.D_flat t) (Set.Ioc ((P.L : ℝ) ^ 2)⁻¹ 1) volume :=
          ((continuousOn_id.rpow_const fun t ht => Or.inl (lt_of_lt_of_le hinv_pos ht.1).ne').mul
            (P.continuousOn_D_flat.mono fun t ht => lt_of_lt_of_le hinv_pos ht.1)).integrableOn_Icc.mono_set
            Set.Ioc_subset_Icc_self
        rw [← Set.Ioc_union_Ioc_eq_Ioc hinv_pos.le hinv_le1]; exact ha.union hb
      have hD1i : IntegrableOn (fun t : ℝ => t ^ (-1 : ℝ) * (P.D_flat t - 1)) (Set.Ioi 1) volume := by
        rcases FlatCubeParams.large_t_uniform_bounds P.Γ hd with ⟨C₄, _, hlarge⟩
        refine Integrable.mono' ((integral_Ioi_one_rpow (by linarith : (-1 : ℝ) - (d : ℝ) / 2 < -1)).1.const_mul C₄)
          (((continuousOn_id.rpow_const fun t ht => Or.inl (lt_trans zero_lt_one ht).ne').mul
            ((P.continuousOn_D_flat.mono (Set.Ioi_subset_Ioi zero_le_one)).sub continuousOn_const)).aestronglyMeasurable
            measurableSet_Ioi) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have ht0 : 0 < t := lt_trans zero_lt_one ht
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg ht0.le _)]
        have hb := (hlarge P rfl (1 / 4) t (by norm_num) (by norm_num) ht.le).2
        calc t ^ (-1 : ℝ) * |P.D_flat t - 1|
            ≤ t ^ (-1 : ℝ) * (C₄ * t ^ (-(d : ℝ) / 2)) := mul_le_mul_of_nonneg_left hb (Real.rpow_nonneg ht0.le _)
          _ = C₄ * (t ^ (-1 : ℝ) * t ^ (-(d : ℝ) / 2)) := by ring
          _ = C₄ * t ^ ((-1 : ℝ) - (d : ℝ) / 2) := by rw [← Real.rpow_add ht0]; congr 2; ring
      have h01' : IntegrableOn (fun t : ℝ => (P.D_flat t - 1 + Real.exp (-Real.pi * t)) / t) (Set.Ioc 0 1) volume :=
        (hD01.add hh01).congr_fun (fun t ht => by dsimp only [Pi.add_apply]; rw [Real.rpow_neg_one]; field_simp [ht.1.ne']; ring) measurableSet_Ioc
      have h1i' : IntegrableOn (fun t : ℝ => (P.D_flat t - 1 + Real.exp (-Real.pi * t)) / t) (Set.Ioi 1) volume :=
        (hD1i.add hh1i).congr_fun (fun t ht => by dsimp only [Pi.add_apply]; rw [Real.rpow_neg_one]; field_simp [(lt_trans zero_lt_one ht).ne']) measurableSet_Ioi
      rw [← Set.Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1),
        setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi h01' h1i']
      have heq01 : (∫ t in Set.Ioc (0 : ℝ) 1, (P.D_flat t - 1 + Real.exp (-Real.pi * t)) / t) =
          (∫ t in Set.Ioc (0 : ℝ) 1, t ^ (-1 : ℝ) * P.D_flat t) + ∫ t in Set.Ioc (0 : ℝ) 1, (Real.exp (-Real.pi * t) - 1) / t := by
        rw [← integral_add hD01 hh01]; exact setIntegral_congr_fun measurableSet_Ioc fun t ht => by
          rw [Real.rpow_neg_one]; field_simp [ht.1.ne']; ring
      have heq1i : (∫ t in Set.Ioi (1 : ℝ), (P.D_flat t - 1 + Real.exp (-Real.pi * t)) / t) =
          (∫ t in Set.Ioi (1 : ℝ), t ^ (-1 : ℝ) * (P.D_flat t - 1)) + ∫ t in Set.Ioi (1 : ℝ), Real.exp (-Real.pi * t) / t := by
        rw [← integral_add hD1i hh1i]; exact setIntegral_congr_fun measurableSet_Ioi fun t ht => by
          rw [Real.rpow_neg_one]; field_simp [(lt_trans zero_lt_one ht).ne']
      rw [heq01, heq1i]; dsimp [C_exp]; ring
    have hZ'_lt : Γ.epsteinZetaDerivZero < Λ.epsteinZetaDerivZero + η / 4 := by linarith [(abs_lt.mp hZ'_close).2]
    dsimp [I_U]
    linarith [h1.2, hlim01_le, hD_split]
  -- Step 1: apply `exists_tiling_random_config` for large `N`
  rcases exists_tiling_random_config M hd ε hε0 hε1 P with ⟨N₀, C_res, C_fn, hN₀2, hC_res, hC_fn, hrand⟩
  have hR_tend : Tendsto (fun N : ℕ => microScale M.vol d N) atTop atTop :=
    (tendsto_rpow_atTop (by positivity : (0 : ℝ) < 1 / (d : ℝ))).comp
      (tendsto_natCast_atTop_atTop.atTop_div_const M.vol_pos)
  let Cres_log : ℝ := Real.sqrt Real.pi * (C_fn 1 * (1 + C_res))
  have hexp_log : 0 < 1 - 1 / (d : ℝ) := by
    have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hd_pos' : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
    rw [sub_pos, div_lt_one hd_pos']; linarith
  have hN_ev1 := (((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hR_tend).const_mul (C_res / M.vol * ((1 / 2 : ℝ) * |I_U|))).eventually
    (Iio_mem_nhds (by rw [mul_zero]; linarith : C_res / M.vol * ((1 / 2 : ℝ) * |I_U|) * 0 < η / 8))
  have hN_ev2 := (((tendsto_rpow_neg_atTop hexp_log).comp hR_tend).const_mul Cres_log).eventually
    (Iio_mem_nhds (by rw [mul_zero]; linarith : Cres_log * 0 < η / 8))
  obtain ⟨D_M, hD_M_pos, hD_M⟩ := manifold_diameter M
  filter_upwards [eventually_ge_atTop N₀, hN_ev1, hN_ev2] with N hN hsmall1 hsmall2
  have hN2 : 2 ≤ N := le_trans hN₀2 hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  let R : ℝ := microScale M.vol d N
  have hR_pos : 0 < R := microScale_pos M.vol_pos (by omega)
  rcases hrand N hN with ⟨hR1, Ω, _, μ, _, X, K, m_res, diam, hKm, hm_res_bd, hdiam_nn, hdiam_mom, hX_meas, hX_valid, hExp_D⟩
  -- For any valid `ω`, `logEnergy (X ω) + N * (N - 1) * log (D_M + 1) ≥ 0`.
  -- Split the integral of `logEnergy_mellin` into `Ioc 0 1` (bounded uniformly in `ω`) and `Ioi 1` (Tonelli, since `(gaussH - 1)/t ≥ 0`).
  let frac : ℝ := ((K * P.L ^ d : ℕ) : ℝ) / (N : ℝ)
  have hfrac_nn : 0 ≤ frac := by dsimp [frac]; positivity
  have hfrac_le1 : frac ≤ 1 := by
    dsimp [frac]; rw [div_le_one hN_pos]; exact_mod_cast (by omega : K * P.L ^ d ≤ N)
  have hH_sub1_nn : ∀ (ω : Ω) (t : ℝ), 0 ≤ gaussH M.vol d (X ω) t - 1 := fun ω t => by
    rw [gaussH_sub_one M.vol d (X ω) t (by omega)]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)
  -- `Ioc 0 1` part of `(gaussD(X ω, t) - 1 + exp(-π t)) / t`: bounded uniformly in `(ω, t) ∈ Ω × (0, 1]`.
  let f01 : Ω → ℝ → ℝ := fun ω t => (gaussD M.volMeasure M.basePoint M.vol d (X ω) t - 1 + Real.exp (-Real.pi * t)) / t
  have hf01_bd : ∀ ω : Ω, (∀ i : Fin N, X ω i ∈ M.carrier) → ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      |f01 ω t| ≤ Real.pi * ((N : ℝ) * (R * D_M) ^ 2 + (N : ℝ) * (R * D_M) ^ 2 + 1) := by
    intro ω hmem t ht
    have ht0 : 0 < t := ht.1
    -- Write `gaussD - 1 + exp(-π t) = (gaussH - N) + (N - gaussB) + (exp(-π t) - 1)`.
    have hH_diff : |gaussH M.vol d (X ω) t - (N : ℝ)| ≤ (N : ℝ) * Real.pi * t * (R * D_M) ^ 2 := by
      rw [abs_sub_comm, abs_of_nonneg (by
        rw [sub_gaussH M.vol d (X ω) t (by omega)]
        exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
          sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by rw [neg_mul, neg_mul]; linarith [show 0 ≤ Real.pi * t * (R * ‖X ω i - X ω j‖) ^ 2 by positivity]))))]
      rw [sub_gaussH M.vol d (X ω) t (by omega)]
      calc (1 / (N : ℝ)) * ∑ i : Fin N, ∑ j : Fin N, (1 - Real.exp (-Real.pi * t * (R * ‖X ω i - X ω j‖) ^ 2))
          ≤ (1 / (N : ℝ)) * ∑ _i : Fin N, ∑ _j : Fin N, (Real.pi * t * (R * D_M) ^ 2) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_) (by positivity)
            have h1 : 1 - Real.exp (-Real.pi * t * (R * ‖X ω i - X ω j‖) ^ 2) ≤
                Real.pi * t * (R * ‖X ω i - X ω j‖) ^ 2 := by
              have := Real.add_one_le_exp (-Real.pi * t * (R * ‖X ω i - X ω j‖) ^ 2); linarith
            have h2 : (R * ‖X ω i - X ω j‖) ^ 2 ≤ (R * D_M) ^ 2 :=
              pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (hD_M _ (hmem i) _ (hmem j)) hR_pos.le) 2
            exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
        _ = (N : ℝ) * Real.pi * t * (R * D_M) ^ 2 := by
            simp [Finset.sum_const, Fintype.card_fin]; field_simp [hN_pos.ne']
    have hB_diff : |(N : ℝ) - gaussB M.volMeasure M.basePoint M.vol d N t| ≤ (N : ℝ) * Real.pi * t * (R * D_M) ^ 2 := by
      have : IsFiniteMeasure M.volMeasure := M.isFiniteMeasure
      have hnn : 0 ≤ (N : ℝ) - gaussB M.volMeasure M.basePoint M.vol d N t := by
        unfold gaussB
        have h1 : rowIntegral M.volMeasure M.basePoint (R ^ 2 * t) ≤ M.vol :=
          rowIntegral_le_vol M M.basePoint (by positivity)
        have h2 := mul_le_mul_of_nonneg_left h1 (div_nonneg hN_pos.le M.vol_pos.le)
        rw [div_mul_cancel₀ _ M.vol_pos.ne'] at h2; linarith
      rw [abs_of_nonneg hnn]
      unfold gaussB rowIntegral
      have h1 : M.vol - ∫ y, Real.exp (-Real.pi * (R ^ 2 * t) * ‖M.basePoint - y‖ ^ 2) ∂M.volMeasure ≤
          M.vol * (Real.pi * t * (R * D_M) ^ 2) := by
        have hM1 : M.vol = ∫ _y, (1 : ℝ) ∂M.volMeasure := by rw [integral_const_volMeasure]; ring
        conv_lhs => rw [hM1]
        rw [← integral_sub (integrable_const (1 : ℝ)) (integrable_exp_volMeasure M M.basePoint (by positivity))]
        calc ∫ y, (1 - Real.exp (-Real.pi * (R ^ 2 * t) * ‖M.basePoint - y‖ ^ 2)) ∂M.volMeasure
            ≤ ∫ _y, (Real.pi * t * (R * D_M) ^ 2) ∂M.volMeasure := by
              refine integral_mono_ae ((integrable_const (1 : ℝ)).sub (integrable_exp_volMeasure M M.basePoint (by positivity)))
                (integrable_const _) ?_
              filter_upwards [ae_iff.mpr M.vol_compl_zero] with y hy
              have h1' : 1 - Real.exp (-Real.pi * (R ^ 2 * t) * ‖M.basePoint - y‖ ^ 2) ≤
                  Real.pi * (R ^ 2 * t) * ‖M.basePoint - y‖ ^ 2 := by
                have := Real.add_one_le_exp (-Real.pi * (R ^ 2 * t) * ‖M.basePoint - y‖ ^ 2); linarith
              have h2' : ‖M.basePoint - y‖ ^ 2 ≤ D_M ^ 2 :=
                pow_le_pow_left₀ (norm_nonneg _) (hD_M _ M.basePoint_mem _ hy) 2
              calc _ ≤ Real.pi * (R ^ 2 * t) * D_M ^ 2 := h1'.trans (mul_le_mul_of_nonneg_left h2' (by positivity))
                _ = Real.pi * t * (R * D_M) ^ 2 := by ring
          _ = M.vol * (Real.pi * t * (R * D_M) ^ 2) := by rw [integral_const_volMeasure]
      have hmul := mul_le_mul_of_nonneg_left h1 (div_nonneg hN_pos.le M.vol_pos.le)
      have hlhs : (N : ℝ) / M.vol * (M.vol - ∫ y, Real.exp (-Real.pi * (R ^ 2 * t) * ‖M.basePoint - y‖ ^ 2) ∂M.volMeasure) =
          (N : ℝ) - (N : ℝ) / M.vol * ∫ y, Real.exp (-Real.pi * (R ^ 2 * t) * ‖M.basePoint - y‖ ^ 2) ∂M.volMeasure := by
        field_simp [M.vol_pos.ne']
      have hrhs : (N : ℝ) / M.vol * (M.vol * (Real.pi * t * (R * D_M) ^ 2)) = (N : ℝ) * Real.pi * t * (R * D_M) ^ 2 := by
        field_simp [M.vol_pos.ne']
      linarith
    have hexp_diff : |Real.exp (-Real.pi * t) - 1| ≤ Real.pi * t := by
      have h1 : Real.exp (-Real.pi * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos, ht.1])
      have h2 : 1 - Real.pi * t ≤ Real.exp (-Real.pi * t) := by have := Real.add_one_le_exp (-Real.pi * t); linarith
      rw [abs_of_nonpos (by linarith)]; linarith
    dsimp [f01]
    rw [abs_div, abs_of_pos ht.1, div_le_iff₀ ht.1]
    have htri : |gaussD M.volMeasure M.basePoint M.vol d (X ω) t - 1 + Real.exp (-Real.pi * t)| ≤
        |gaussH M.vol d (X ω) t - (N : ℝ)| + |(N : ℝ) - gaussB M.volMeasure M.basePoint M.vol d N t| +
          |Real.exp (-Real.pi * t) - 1| := by
      have hrew : gaussD M.volMeasure M.basePoint M.vol d (X ω) t - 1 + Real.exp (-Real.pi * t) =
          ((gaussH M.vol d (X ω) t - (N : ℝ)) + ((N : ℝ) - gaussB M.volMeasure M.basePoint M.vol d N t)) +
            (Real.exp (-Real.pi * t) - 1) := by unfold gaussD; ring
      rw [hrew]
      linarith [abs_add_le ((gaussH M.vol d (X ω) t - (N : ℝ)) + ((N : ℝ) - gaussB M.volMeasure M.basePoint M.vol d N t))
        (Real.exp (-Real.pi * t) - 1),
        abs_add_le (gaussH M.vol d (X ω) t - (N : ℝ)) ((N : ℝ) - gaussB M.volMeasure M.basePoint M.vol d N t)]
    linarith
  have hf01_prod_int : Integrable (Function.uncurry f01) (μ.prod (volume.restrict (Set.Ioc (0 : ℝ) 1))) := by
    have : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
    refine (integrable_const (Real.pi * ((N : ℝ) * (R * D_M) ^ 2 + (N : ℝ) * (R * D_M) ^ 2 + 1))).mono' ?_ ?_
    · have hH_meas : Measurable (fun p : Ω × ℝ => gaussH M.vol d (X p.1) p.2) := by
        unfold gaussH
        refine measurable_const.mul (Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => ?_)
        exact Real.continuous_exp.measurable.comp
          ((measurable_const.mul measurable_snd).mul
            ((measurable_const.mul (((hX_meas i).comp measurable_fst).sub ((hX_meas j).comp measurable_fst)).norm).pow_const 2))
      have hB_asm : AEStronglyMeasurable (fun p : Ω × ℝ => gaussB M.volMeasure M.basePoint M.vol d N p.2)
          (μ.prod (volume.restrict (Set.Ioc (0 : ℝ) 1))) := by
        have hB_cont : ContinuousOn (fun t : ℝ => gaussB M.volMeasure M.basePoint M.vol d N t) (Set.Ioc 0 1) := by
          unfold gaussB
          exact continuousOn_const.mul ((rowIntegral_continuousOn M).comp
            (continuousOn_const.mul continuousOn_id) fun t ht => mul_pos (sq_pos_of_pos hR_pos) ht.1)
        exact (hB_cont.aestronglyMeasurable measurableSet_Ioc).comp_snd
      have hexp_asm : AEStronglyMeasurable (fun p : Ω × ℝ => Real.exp (-Real.pi * p.2))
          (μ.prod (volume.restrict (Set.Ioc (0 : ℝ) 1))) :=
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable.comp_snd
      have hinv_asm : AEStronglyMeasurable (fun p : Ω × ℝ => (p.2)⁻¹)
          (μ.prod (volume.restrict (Set.Ioc (0 : ℝ) 1))) :=
        ((continuousOn_inv₀.mono fun t (ht : t ∈ Set.Ioc (0 : ℝ) 1) => ht.1.ne').aestronglyMeasurable measurableSet_Ioc).comp_snd
      have hnum : AEStronglyMeasurable (fun p : Ω × ℝ => gaussD M.volMeasure M.basePoint M.vol d (X p.1) p.2 - 1 + Real.exp (-Real.pi * p.2))
          (μ.prod (volume.restrict (Set.Ioc (0 : ℝ) 1))) :=
        ((hH_meas.aestronglyMeasurable.sub hB_asm).sub aestronglyMeasurable_const).add hexp_asm
      exact (hnum.mul hinv_asm).congr (Eventually.of_forall fun p => by dsimp [Function.uncurry, f01]; rw [div_eq_mul_inv])
    · have hae1 : ∀ᵐ p : Ω × ℝ ∂(μ.prod (volume.restrict (Set.Ioc (0 : ℝ) 1))),
          ∀ i : Fin N, X p.1 i ∈ M.carrier :=
        Measure.quasiMeasurePreserving_fst.ae (hX_valid.mono fun _ h => h.1)
      have hae2 : ∀ᵐ p : Ω × ℝ ∂(μ.prod (volume.restrict (Set.Ioc (0 : ℝ) 1))),
          p.2 ∈ Set.Ioc (0 : ℝ) 1 :=
        Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)
      filter_upwards [hae1, hae2] with p hmem ht
      rw [Real.norm_eq_abs]; exact hf01_bd p.1 hmem p.2 ht
  -- Fubini on `Ioc 0 1`.
  have hExp_01 : (∫ ω, (∫ t in Set.Ioc (0 : ℝ) 1, f01 ω t) ∂μ) ≤
      frac * (∫ t in Set.Ioc (0 : ℝ) 1, t ^ (-1 : ℝ) * U ε t) +
      (1 / (N : ℝ)) * (∑ j : Fin m_res, 2 * Real.sqrt Real.pi * (R * diam j)) +
      (∫ t in Set.Ioc (0 : ℝ) 1, (Real.exp (-Real.pi * t) - 1) / t) := by
    rw [integral_integral_swap hf01_prod_int]
    have hinner : ∀ t ∈ Set.Ioc (0 : ℝ) 1, (∫ ω, f01 ω t ∂μ) =
        ((∫ ω, gaussD M.volMeasure M.basePoint M.vol d (X ω) t ∂μ) - 1 + Real.exp (-Real.pi * t)) / t := by
      intro t ht
      dsimp [f01]
      have hsub1 : Integrable (fun ω => gaussD M.volMeasure M.basePoint M.vol d (X ω) t - 1) μ :=
        (hExp_D t ht.1).1.sub (integrable_const 1)
      rw [integral_div, integral_add hsub1 (integrable_const _),
        integral_sub (hExp_D t ht.1).1 (integrable_const 1), integral_const, integral_const,
        probReal_univ, one_smul, one_smul]
    rw [setIntegral_congr_fun measurableSet_Ioc hinner]
    let res01 : ℝ → ℝ := fun t => (1 / (N : ℝ)) * ∑ j : Fin m_res, min 1 (Real.pi * t * (R * diam j) ^ 2) / t
    have hres01_int : IntegrableOn res01 (Set.Ioc 0 1) volume :=
      (integrable_finsetSum _ fun j _ => (residual_mellin_bound_log (mul_nonneg hR_pos.le (hdiam_nn j))).1).const_mul _
    have hres01_le : (∫ t in Set.Ioc (0 : ℝ) 1, res01 t) ≤
        (1 / (N : ℝ)) * ∑ j : Fin m_res, 2 * Real.sqrt Real.pi * (R * diam j) := by
      dsimp [res01]
      rw [integral_const_mul, integral_finsetSum _ fun j _ =>
        (residual_mellin_bound_log (mul_nonneg hR_pos.le (hdiam_nn j))).1]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ =>
        (residual_mellin_bound_log (mul_nonneg hR_pos.le (hdiam_nn j))).2) (by positivity)
    have hU01_int := (hU_int ε hε0 hε1).1 (-1 : ℝ) (by norm_num)
    have hU01_mul : IntegrableOn (fun t : ℝ => frac * (t ^ (-1 : ℝ) * U ε t)) (Set.Ioc 0 1) volume :=
      hU01_int.const_mul frac
    have hU01_add : IntegrableOn (fun t : ℝ => frac * (t ^ (-1 : ℝ) * U ε t) + res01 t) (Set.Ioc 0 1) volume :=
      hU01_mul.add hres01_int
    have hrhs_int : IntegrableOn (fun t : ℝ => frac * (t ^ (-1 : ℝ) * U ε t) + res01 t +
        (Real.exp (-Real.pi * t) - 1) / t) (Set.Ioc 0 1) volume :=
      hU01_add.add hh01
    have hlhs_int : IntegrableOn (fun t : ℝ =>
        ((∫ ω, gaussD M.volMeasure M.basePoint M.vol d (X ω) t ∂μ) - 1 + Real.exp (-Real.pi * t)) / t)
        (Set.Ioc 0 1) volume :=
      IntegrableOn.congr_fun hf01_prod_int.integral_prod_right (fun t ht => hinner t ht) measurableSet_Ioc
    have hmono := setIntegral_mono_on hlhs_int hrhs_int measurableSet_Ioc fun t ht => by
      have hb := hExp_D t ht.1
      have hED_le : (∫ ω, gaussD M.volMeasure M.basePoint M.vol d (X ω) t ∂μ) ≤
          frac * U ε t + (1 / (N : ℝ)) * ∑ j : Fin m_res, min 1 (Real.pi * t * (R * diam j) ^ 2) := by
        simp only [U, ht.2, ↓reduceIte]
        rcases le_total (16 * Real.pi * (d : ℝ) * (P.L : ℝ) ^ (d + 2) * t)
            (1 + P.S_flat (t * (1 + ε)⁻¹ ^ 2) - P.I_flat (t * (1 + ε) ^ 2)) with hmin | hmin
        · rw [min_eq_left hmin]; exact hb.2.2.2
        · rw [min_eq_right hmin]; exact hb.2.2.1
      have hdiv := div_le_div_of_nonneg_right hED_le ht.1.le
      have hres_rw : ((1 / (N : ℝ)) * ∑ j : Fin m_res, min 1 (Real.pi * t * (R * diam j) ^ 2)) / t = res01 t := by
        dsimp [res01]; rw [mul_div_assoc, Finset.sum_div]
      have hU_rw : (frac * U ε t) / t = frac * (t ^ (-1 : ℝ) * U ε t) := by
        rw [Real.rpow_neg_one]; field_simp [ht.1.ne']
      calc ((∫ ω, gaussD M.volMeasure M.basePoint M.vol d (X ω) t ∂μ) - 1 + Real.exp (-Real.pi * t)) / t
          = (∫ ω, gaussD M.volMeasure M.basePoint M.vol d (X ω) t ∂μ) / t + (Real.exp (-Real.pi * t) - 1) / t := by
            field_simp [ht.1.ne']; ring
        _ ≤ (frac * U ε t + (1 / (N : ℝ)) * ∑ j : Fin m_res, min 1 (Real.pi * t * (R * diam j) ^ 2)) / t +
              (Real.exp (-Real.pi * t) - 1) / t := by linarith
        _ = frac * (t ^ (-1 : ℝ) * U ε t) + res01 t + (Real.exp (-Real.pi * t) - 1) / t := by
            rw [add_div, hU_rw, hres_rw]
    rw [integral_add hU01_add hh01, integral_add hU01_mul hres01_int, integral_const_mul] at hmono
    linarith
  -- `Ioi 1` part via Tonelli on `F ω t = ENNReal.ofReal ((gaussH(X ω, t) - 1) / t)`.
  obtain ⟨C₀, hC₀, _, hB_le⟩ := (t01_charts_row_integral_and_bochner.2.2.1 d m M hd).2.1
  have hB1i_int : IntegrableOn (fun t : ℝ => gaussB M.volMeasure M.basePoint M.vol d N t / t) (Set.Ioi 1) volume := by
    have hdom : IntegrableOn (fun t : ℝ => C₀ * t ^ (-(d : ℝ) / 2 - 1)) (Set.Ioi 1) volume :=
      (integral_Ioi_one_rpow (by linarith : -(d : ℝ) / 2 - 1 < -1)).1.const_mul C₀
    refine Integrable.mono' hdom ?_ ?_
    · unfold gaussB
      exact ((continuousOn_const.mul ((rowIntegral_continuousOn M).comp
        (continuousOn_const.mul continuousOn_id) fun t ht => mul_pos (sq_pos_of_pos hR_pos) (lt_trans zero_lt_one ht))).div
        continuousOn_id (fun t ht => (lt_trans zero_lt_one ht).ne')).aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : 0 < t := lt_trans zero_lt_one ht
      have hB_nn : 0 ≤ gaussB M.volMeasure M.basePoint M.vol d N t :=
        mul_nonneg (div_nonneg hN_pos.le M.vol_pos.le) (integral_nonneg fun _ => Real.exp_nonneg _)
      rw [Real.norm_of_nonneg (div_nonneg hB_nn ht0.le)]
      have hB_bd : gaussB M.volMeasure M.basePoint M.vol d N t ≤ C₀ * t ^ (-(d : ℝ) / 2) :=
        (hB_le N hN2 t ht0).trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hC₀.le)
      calc gaussB M.volMeasure M.basePoint M.vol d N t / t
          ≤ (C₀ * t ^ (-(d : ℝ) / 2)) / t := div_le_div_of_nonneg_right hB_bd ht0.le
        _ = C₀ * t ^ (-(d : ℝ) / 2 - 1) := by
            rw [mul_div_assoc, div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add ht0, sub_eq_add_neg]
  let F1i : Ω → ℝ → ℝ≥0∞ := fun ω t => ENNReal.ofReal ((gaussH M.vol d (X ω) t - 1) / t)
  have hF1i_meas : Measurable (Function.uncurry F1i) := by
    refine ENNReal.continuous_ofReal.measurable.comp ?_
    refine (((measurable_const.mul (Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
      Real.continuous_exp.measurable.comp ((measurable_const.mul measurable_snd).mul
        ((measurable_const.mul (((hX_meas i).comp measurable_fst).sub ((hX_meas j).comp measurable_fst)).norm).pow_const 2)))).sub
      measurable_const).div measurable_snd)
  have hswap1i := lintegral_lintegral_swap hF1i_meas.aemeasurable (μ := μ) (ν := volume.restrict (Set.Ioi (1 : ℝ)))
  have hED_sub1_le_1i : ∀ t ∈ Set.Ioi (1 : ℝ),
      (∫ ω, gaussD M.volMeasure M.basePoint M.vol d (X ω) t ∂μ) - 1 ≤ frac * (U ε t - 1) := by
    intro t ht
    have hb := hExp_D t (lt_trans zero_lt_one ht)
    have hres_le : (1 / (N : ℝ)) * ∑ j : Fin m_res, min 1 (Real.pi * t * (R * diam j) ^ 2) ≤ (m_res : ℝ) / (N : ℝ) := by
      calc _ ≤ (1 / (N : ℝ)) * ∑ _j : Fin m_res, (1 : ℝ) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ => min_le_left _ _) (by positivity)
        _ = (m_res : ℝ) / (N : ℝ) := by simp [Finset.sum_const, Fintype.card_fin]; ring
    have hfrac_add : frac + (m_res : ℝ) / (N : ℝ) = 1 := by
      dsimp [frac]; rw [← add_div]; exact (div_eq_one_iff_eq hN_pos.ne').mpr (by exact_mod_cast hKm)
    have hU_eq : U ε t = 1 + P.S_flat (t * (1 + ε)⁻¹ ^ 2) - P.I_flat (t * (1 + ε) ^ 2) := by
      simp only [U, not_le.mpr ht, ↓reduceIte]
    have hD_le : (∫ ω, gaussD M.volMeasure M.basePoint M.vol d (X ω) t ∂μ) ≤ frac * U ε t + (m_res : ℝ) / (N : ℝ) := by
      have h1 := hb.2.2.1
      change (∫ ω, gaussD M.volMeasure M.basePoint M.vol d (X ω) t ∂μ) ≤
        frac * (1 + P.S_flat (t * (1 + ε)⁻¹ ^ 2) - P.I_flat (t * (1 + ε) ^ 2)) +
          (1 / (N : ℝ)) * ∑ j : Fin m_res, min 1 (Real.pi * t * (R * diam j) ^ 2) at h1
      rw [← hU_eq] at h1
      linarith
    linarith
  have hRHS1i_le : 0 ≤ frac * (∫ t in Set.Ioi (1 : ℝ), t ^ (-1 : ℝ) * (U ε t - 1)) +
        (∫ t in Set.Ioi (1 : ℝ), gaussB M.volMeasure M.basePoint M.vol d N t / t) ∧
      (∫⁻ t in Set.Ioi (1 : ℝ), ∫⁻ ω, F1i ω t ∂μ) ≤
      ENNReal.ofReal (frac * (∫ t in Set.Ioi (1 : ℝ), t ^ (-1 : ℝ) * (U ε t - 1)) +
        ∫ t in Set.Ioi (1 : ℝ), gaussB M.volMeasure M.basePoint M.vol d N t / t) := by
    have hinner : ∀ t ∈ Set.Ioi (1 : ℝ), (∫⁻ ω, F1i ω t ∂μ) =
        ENNReal.ofReal (((∫ ω, gaussD M.volMeasure M.basePoint M.vol d (X ω) t ∂μ) - 1 +
          gaussB M.volMeasure M.basePoint M.vol d N t) / t) := by
      intro t ht
      have ht0 : 0 < t := lt_trans zero_lt_one ht
      have hH_int : Integrable (fun ω => (gaussH M.vol d (X ω) t - 1) / t) μ :=
        (((hExp_D t ht0).1.add (integrable_const (gaussB M.volMeasure M.basePoint M.vol d N t - 1))).div_const t).congr
          (Eventually.of_forall fun ω => by dsimp only [Pi.add_apply]; unfold gaussD; ring)
      dsimp [F1i]
      rw [← ofReal_integral_eq_lintegral_ofReal hH_int
        (Eventually.of_forall fun ω => div_nonneg (hH_sub1_nn ω t) ht0.le), integral_div]
      congr 2
      have hrew : (fun ω => gaussH M.vol d (X ω) t - 1) =
          fun ω => gaussD M.volMeasure M.basePoint M.vol d (X ω) t +
            (gaussB M.volMeasure M.basePoint M.vol d N t - 1) := by ext ω; unfold gaussD; ring
      rw [hrew, integral_add (hExp_D t ht0).1 (integrable_const _), integral_const, probReal_univ, one_smul]; ring
    rw [setLIntegral_congr_fun measurableSet_Ioi hinner]
    have hU1i_int := (hU_int ε hε0 hε1).2 (-1 : ℝ) (by linarith)
    let g1i : ℝ → ℝ := fun t => frac * (t ^ (-1 : ℝ) * (U ε t - 1)) +
      gaussB M.volMeasure M.basePoint M.vol d N t / t
    have hg1i_int : IntegrableOn g1i (Set.Ioi 1) volume := (hU1i_int.const_mul frac).add hB1i_int
    have hg1i_nn : ∀ᵐ t ∂(volume.restrict (Set.Ioi (1 : ℝ))), 0 ≤ g1i t := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : 0 < t := lt_trans zero_lt_one ht
      have h0 : 0 ≤ ((∫ ω, gaussD M.volMeasure M.basePoint M.vol d (X ω) t ∂μ) - 1 +
          gaussB M.volMeasure M.basePoint M.vol d N t) / t := by
        have heq : (∫ ω, (gaussH M.vol d (X ω) t - 1) ∂μ) =
            (∫ ω, gaussD M.volMeasure M.basePoint M.vol d (X ω) t ∂μ) - 1 +
              gaussB M.volMeasure M.basePoint M.vol d N t := by
          have hrew : (fun ω => gaussH M.vol d (X ω) t - 1) =
              fun ω => gaussD M.volMeasure M.basePoint M.vol d (X ω) t +
                (gaussB M.volMeasure M.basePoint M.vol d N t - 1) := by ext ω; unfold gaussD; ring
          rw [hrew, integral_add (hExp_D t ht0).1 (integrable_const _), integral_const, probReal_univ, one_smul]; ring
        exact div_nonneg (by rw [← heq]; exact integral_nonneg fun ω => hH_sub1_nn ω t) ht0.le
      have hle := div_le_div_of_nonneg_right (hED_sub1_le_1i t ht) ht0.le
      dsimp [g1i]
      rw [Real.rpow_neg_one]; rw [add_div] at h0
      have hrew : frac * (t⁻¹ * (U ε t - 1)) = frac * (U ε t - 1) / t := by ring
      linarith
    have hg1i_eval : (∫ t in Set.Ioi (1 : ℝ), g1i t) =
        frac * (∫ t in Set.Ioi (1 : ℝ), t ^ (-1 : ℝ) * (U ε t - 1)) +
        ∫ t in Set.Ioi (1 : ℝ), gaussB M.volMeasure M.basePoint M.vol d N t / t := by
      dsimp [g1i]; rw [integral_add (hU1i_int.const_mul frac) hB1i_int, integral_const_mul]
    rw [← hg1i_eval]
    refine ⟨integral_nonneg_of_ae hg1i_nn, ?_⟩
    rw [ofReal_integral_eq_lintegral_ofReal hg1i_int hg1i_nn]
    refine setLIntegral_mono' measurableSet_Ioi fun t ht => ?_
    have ht0 : 0 < t := lt_trans zero_lt_one ht
    apply ENNReal.ofReal_le_ofReal
    dsimp [g1i]; rw [Real.rpow_neg_one, add_div]
    have h1 := div_le_div_of_nonneg_right (hED_sub1_le_1i t ht) ht0.le
    have hrew : frac * (t⁻¹ * (U ε t - 1)) = frac * (U ε t - 1) / t := by ring
    linarith
  -- Deduce `Integrable (fun ω => ∫ t in Ioi 1, (gaussH - 1)/t) μ` and combine with `Ioc 0 1`.
  let H1i : Ω → ℝ := fun ω => ∫ t in Set.Ioi (1 : ℝ), (gaussH M.vol d (X ω) t - 1) / t
  have hH1i_ae_eq : ∀ᵐ ω ∂μ, (∫⁻ t in Set.Ioi (1 : ℝ), F1i ω t) = ENNReal.ofReal (H1i ω) := by
    filter_upwards [hX_valid] with ω hω
    let Xω : Config M.carrier N := ⟨X ω, hω⟩
    have hH_int1i : IntegrableOn (fun t : ℝ => (gaussH M.vol d Xω.1 t - 1) / t) (Set.Ioi 1) volume := by
      have hlog := (mellin_integrands_integrableOn M Xω hd hN2).2.2.1.mono_set (Set.Ioi_subset_Ioi zero_le_one)
      have hrew : ∀ t ∈ Set.Ioi (1 : ℝ), (gaussH M.vol d Xω.1 t - 1) / t =
          (gaussD M.volMeasure M.basePoint M.vol d Xω.1 t - 1 + Real.exp (-Real.pi * t)) / t +
            gaussB M.volMeasure M.basePoint M.vol d N t / t - Real.exp (-Real.pi * t) / t := fun t ht => by
        unfold gaussD; field_simp [(lt_trans zero_lt_one ht).ne']; ring
      exact IntegrableOn.congr_fun ((hlog.add hB1i_int).sub hh1i) (fun t ht => (hrew t ht).symm) measurableSet_Ioi
    dsimp [F1i, H1i]
    rw [← ofReal_integral_eq_lintegral_ofReal hH_int1i
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          exact div_nonneg (hH_sub1_nn ω t) (lt_trans zero_lt_one ht).le)]
  have hH1i_nn : ∀ ω : Ω, 0 ≤ H1i ω := fun ω =>
    setIntegral_nonneg measurableSet_Ioi fun t ht => div_nonneg (hH_sub1_nn ω t) (lt_trans zero_lt_one ht).le
  have hH1i_int : Integrable H1i μ := by
    have hH1i_asm : AEStronglyMeasurable H1i μ := by
      have h1 : ∀ᵐ ω ∂μ, H1i ω = (∫⁻ t in Set.Ioi (1 : ℝ), F1i ω t).toReal :=
        hH1i_ae_eq.mono fun ω h => by rw [h, ENNReal.toReal_ofReal (hH1i_nn ω)]
      exact (hF1i_meas.lintegral_prod_right.ennreal_toReal.aestronglyMeasurable).congr (h1.mono fun _ h => h.symm)
    refine ⟨hH1i_asm, ?_⟩
    unfold HasFiniteIntegral
    have h1 : (∫⁻ ω, ‖H1i ω‖ₑ ∂μ) = ∫⁻ ω, (∫⁻ t in Set.Ioi (1 : ℝ), F1i ω t) ∂μ :=
      lintegral_congr_ae (hH1i_ae_eq.mono fun ω h => by dsimp only; rw [Real.enorm_eq_ofReal (hH1i_nn ω), h])
    rw [h1, hswap1i]
    exact hRHS1i_le.2.trans_lt ENNReal.ofReal_lt_top
  have hH1i_exp_le : (∫ ω, H1i ω ∂μ) ≤
      frac * (∫ t in Set.Ioi (1 : ℝ), t ^ (-1 : ℝ) * (U ε t - 1)) +
      ∫ t in Set.Ioi (1 : ℝ), gaussB M.volMeasure M.basePoint M.vol d N t / t := by
    have h1 : ENNReal.ofReal (∫ ω, H1i ω ∂μ) ≤
        ENNReal.ofReal (frac * (∫ t in Set.Ioi (1 : ℝ), t ^ (-1 : ℝ) * (U ε t - 1)) +
          ∫ t in Set.Ioi (1 : ℝ), gaussB M.volMeasure M.basePoint M.vol d N t / t) := by
      rw [ofReal_integral_eq_lintegral_ofReal hH1i_int (Eventually.of_forall hH1i_nn),
        lintegral_congr_ae (hH1i_ae_eq.mono fun _ h => h.symm), hswap1i]
      exact hRHS1i_le.2
    have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
    rw [ENNReal.toReal_ofReal (integral_nonneg hH1i_nn), ENNReal.toReal_ofReal hRHS1i_le.1] at h2
    exact h2
  -- Combine `Ioc 0 1` and `Ioi 1` into the normalized log energy functional `Lfn ω`.
  let Lfn : Ω → ℝ := fun ω =>
    (1 / 2 : ℝ) * ((∫ t in Set.Ioc (0 : ℝ) 1, f01 ω t) +
      (H1i ω - (∫ t in Set.Ioi (1 : ℝ), gaussB M.volMeasure M.basePoint M.vol d N t / t) +
        ∫ t in Set.Ioi (1 : ℝ), Real.exp (-Real.pi * t) / t))
  have hH1i_sub : Integrable (fun ω => H1i ω - ∫ t in Set.Ioi (1 : ℝ), gaussB M.volMeasure M.basePoint M.vol d N t / t) μ :=
    hH1i_int.sub (integrable_const _)
  have hH1i_tail : Integrable (fun ω => H1i ω - (∫ t in Set.Ioi (1 : ℝ), gaussB M.volMeasure M.basePoint M.vol d N t / t) +
      ∫ t in Set.Ioi (1 : ℝ), Real.exp (-Real.pi * t) / t) μ :=
    hH1i_sub.add (integrable_const _)
  have hf01_int_left : Integrable (fun ω => ∫ t in Set.Ioc (0 : ℝ) 1, f01 ω t) μ :=
    hf01_prod_int.integral_prod_left
  have hLfn_int : Integrable Lfn μ :=
    (hf01_int_left.add hH1i_tail).const_mul _
  have hLfn_eq_ae : ∀ᵐ ω ∂μ, Lfn ω =
      (logEnergy (X ω) - contLogEnergy M.probMeasure * (N : ℝ) ^ 2 +
        (1 / (d : ℝ)) * (N : ℝ) * Real.log (N : ℝ) -
        (Real.log M.vol / (d : ℝ)) * (N : ℝ)) / (N : ℝ) := by
    filter_upwards [hX_valid] with ω hω
    let Xω : Config M.carrier N := ⟨X ω, hω⟩
    have hm := logEnergy_mellin M Xω hd hN2
    have hlog_int := (mellin_integrands_integrableOn M Xω hd hN2).2.2.1
    have h1i_eq : (∫ t in Set.Ioi (1 : ℝ), (gaussD M.volMeasure M.basePoint M.vol d Xω.1 t - 1 + Real.exp (-Real.pi * t)) / t) =
        H1i ω - (∫ t in Set.Ioi (1 : ℝ), gaussB M.volMeasure M.basePoint M.vol d N t / t) +
        ∫ t in Set.Ioi (1 : ℝ), Real.exp (-Real.pi * t) / t := by
      have hH_int1i : IntegrableOn (fun t : ℝ => (gaussH M.vol d Xω.1 t - 1) / t) (Set.Ioi 1) volume := by
        have hrew : ∀ t ∈ Set.Ioi (1 : ℝ), (gaussH M.vol d Xω.1 t - 1) / t =
            (gaussD M.volMeasure M.basePoint M.vol d Xω.1 t - 1 + Real.exp (-Real.pi * t)) / t +
              gaussB M.volMeasure M.basePoint M.vol d N t / t - Real.exp (-Real.pi * t) / t := fun t ht => by
          unfold gaussD; field_simp [(lt_trans zero_lt_one ht).ne']; ring
        exact IntegrableOn.congr_fun (((hlog_int.mono_set (Set.Ioi_subset_Ioi zero_le_one)).add hB1i_int).sub hh1i)
          (fun t ht => (hrew t ht).symm) measurableSet_Ioi
      have hHB_sub : IntegrableOn (fun t : ℝ => (gaussH M.vol d Xω.1 t - 1) / t - gaussB M.volMeasure M.basePoint M.vol d N t / t)
          (Set.Ioi 1) volume := hH_int1i.sub hB1i_int
      dsimp [H1i]
      rw [← integral_sub hH_int1i hB1i_int, ← integral_add hHB_sub hh1i]
      exact setIntegral_congr_fun measurableSet_Ioi fun t ht => by
        unfold gaussD; field_simp [(lt_trans zero_lt_one ht).ne']; ring
    rw [hm, ← Set.Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1),
      setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hlog_int.mono_set Set.Ioc_subset_Ioi_self) (hlog_int.mono_set (Set.Ioi_subset_Ioi zero_le_one))]
    simp_rw [neg_mul] at h1i_eq ⊢
    rw [h1i_eq]
    dsimp [Lfn, f01, Xω]; simp_rw [neg_mul]; field_simp [hN_pos.ne']
  have hLfn_exp_le : (∫ ω, Lfn ω ∂μ) ≤ Λ.epsteinZetaDerivZero + η := by
    have h1 : (∫ ω, Lfn ω ∂μ) = (1 / 2 : ℝ) * ((∫ ω, (∫ t in Set.Ioc (0 : ℝ) 1, f01 ω t) ∂μ) +
        ((∫ ω, H1i ω ∂μ) - (∫ t in Set.Ioi (1 : ℝ), gaussB M.volMeasure M.basePoint M.vol d N t / t) +
          ∫ t in Set.Ioi (1 : ℝ), Real.exp (-Real.pi * t) / t)) := by
      dsimp [Lfn]
      rw [integral_const_mul, integral_add hf01_int_left hH1i_tail,
        integral_add hH1i_sub (integrable_const _),
        integral_sub hH1i_int (integrable_const _), integral_const, integral_const,
        probReal_univ, one_smul, one_smul]
    -- Bound the `1 - frac` error and residual `a = 1` error by `η / 8` each.
    have h1mfrac : 1 - frac ≤ (C_res / M.vol) / R := by
      have h1' : 1 - frac = (m_res : ℝ) / (N : ℝ) := by
        dsimp [frac]; field_simp [hN_pos.ne']
        have : ((K * P.L ^ d : ℕ) : ℝ) + (m_res : ℝ) = (N : ℝ) := by exact_mod_cast hKm
        linarith
      have hRd : R ^ d = (N : ℝ) / M.vol := by
        have h := microScale_rpow_d M.vol_pos hd_pos (by omega : 0 < N)
        simpa [R, Real.rpow_natCast] using h
      have hRd_split : R ^ d = R ^ (d - 1) * R := by rw [← pow_succ, Nat.sub_add_cancel hd_pos]
      rw [h1']
      calc (m_res : ℝ) / (N : ℝ) ≤ (C_res * R ^ (d - 1)) / (N : ℝ) := div_le_div_of_nonneg_right hm_res_bd hN_pos.le
        _ = (C_res / M.vol) / R := by
            have hN_eq : (N : ℝ) = M.vol * (R ^ (d - 1) * R) := by rw [← hRd_split, hRd]; field_simp [M.vol_pos.ne']
            rw [hN_eq]; have hRd1_ne : R ^ (d - 1) ≠ 0 := pow_ne_zero _ hR_pos.ne'
            field_simp [M.vol_pos.ne', hR_pos.ne', hRd1_ne]
    have herr1 : (1 / 2 : ℝ) * (frac * I_U) - (1 / 2 : ℝ) * I_U ≤ η / 8 := by
      have h2 := mul_le_mul_of_nonneg_left (neg_le_abs I_U) (sub_nonneg.mpr hfrac_le1)
      have h3 := mul_le_mul_of_nonneg_right h1mfrac (show 0 ≤ (1 / 2 : ℝ) * |I_U| by positivity)
      have h4 : C_res / M.vol * ((1 / 2 : ℝ) * |I_U|) * (1 / R) < η / 8 := by simpa [R] using hsmall1
      linarith [show (C_res / M.vol) / R * ((1 / 2 : ℝ) * |I_U|) = C_res / M.vol * ((1 / 2 : ℝ) * |I_U|) * (1 / R) by ring]
    have herr2 : (1 / 2 : ℝ) * ((1 / (N : ℝ)) * ∑ j : Fin m_res, 2 * Real.sqrt Real.pi * (R * diam j)) ≤ η / 8 := by
      have hmom := hdiam_mom 1 zero_lt_one (by norm_num)
      have hrew : (1 / 2 : ℝ) * ((1 / (N : ℝ)) * ∑ j : Fin m_res, 2 * Real.sqrt Real.pi * (R * diam j)) =
          Real.sqrt Real.pi * ((1 / (N : ℝ)) * ∑ j : Fin m_res, (R * diam j) ^ (1 : ℝ)) := by
        simp_rw [Real.rpow_one, ← Finset.mul_sum]; ring
      rw [hrew]
      have h2 := mul_le_mul_of_nonneg_left hmom (Real.sqrt_nonneg Real.pi)
      have h3 : Cres_log * R ^ (-(1 - 1 / (d : ℝ))) < η / 8 := by simpa [R] using hsmall2
      rw [show (1 : ℝ) / (d : ℝ) - 1 = -(1 - 1 / (d : ℝ)) by ring] at h2
      have h4 : Real.sqrt Real.pi * (C_fn 1 * (1 + C_res) * R ^ (-(1 - 1 / (d : ℝ)))) =
          Cres_log * R ^ (-(1 - 1 / (d : ℝ))) := by dsimp [Cres_log]; ring
      linarith
    have hsum_bd : (∫ ω, (∫ t in Set.Ioc (0 : ℝ) 1, f01 ω t) ∂μ) +
        ((∫ ω, H1i ω ∂μ) - (∫ t in Set.Ioi (1 : ℝ), gaussB M.volMeasure M.basePoint M.vol d N t / t) +
          ∫ t in Set.Ioi (1 : ℝ), Real.exp (-Real.pi * t) / t) ≤
        frac * I_U + (1 / (N : ℝ)) * (∑ j : Fin m_res, 2 * Real.sqrt Real.pi * (R * diam j)) + C_exp := by
      have hIU : frac * I_U = frac * (∫ t in Set.Ioc (0 : ℝ) 1, t ^ (-1 : ℝ) * U ε t) +
          frac * (∫ t in Set.Ioi (1 : ℝ), t ^ (-1 : ℝ) * (U ε t - 1)) := by dsimp [I_U]; ring
      have hCE : C_exp = (∫ t in Set.Ioc (0 : ℝ) 1, (Real.exp (-Real.pi * t) - 1) / t) +
          ∫ t in Set.Ioi (1 : ℝ), Real.exp (-Real.pi * t) / t := rfl
      linarith [hExp_01, hH1i_exp_le, hIU, hCE]
    rw [h1]
    linarith [hsum_bd, herr1, herr2, hI_U_le]
  rcases exists_valid_le_of_integral_le μ (hX_valid.and hLfn_eq_ae) hLfn_int hLfn_exp_le with
    ⟨ω, ⟨hω_valid, hω_eq⟩, hω_le⟩
  have hopt_le : optLogEnergy M.carrier N ≤ logEnergy (X ω) := by
    unfold optLogEnergy
    refine csInf_le ?_ ⟨⟨X ω, hω_valid⟩, rfl⟩
    refine ⟨-((N : ℝ) ^ 2 * Real.log (max D_M 1)), fun E ⟨X', hX'⟩ => ?_⟩
    rw [hX']; unfold logEnergy
    have hsum_le : (∑ i : Fin N, ∑ j : Fin N, if i = j then (0 : ℝ) else Real.log ‖X'.1 i - X'.1 j‖) ≤
        (N : ℝ) ^ 2 * Real.log (max D_M 1) := by
      calc _ ≤ ∑ _i : Fin N, ∑ _j : Fin N, Real.log (max D_M 1) := by
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
            split_ifs with hij
            · exact Real.log_nonneg (le_max_right D_M 1)
            · have hpos : 0 < ‖X'.1 i - X'.1 j‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h => hij (X'.2.2 h))
              exact Real.log_le_log hpos ((hD_M _ (X'.2.1 i) _ (X'.2.1 j)).trans (le_max_left D_M 1))
        _ = (N : ℝ) ^ 2 * Real.log (max D_M 1) := by simp [Finset.sum_const, Fintype.card_fin, sq, mul_assoc]
    linarith
  have hquot_le : (optLogEnergy M.carrier N - contLogEnergy M.probMeasure * (N : ℝ) ^ 2 +
        (1 / (d : ℝ)) * (N : ℝ) * Real.log (N : ℝ) -
        (Real.log M.vol / (d : ℝ)) * (N : ℝ)) / (N : ℝ) ≤ Lfn ω := by
    rw [hω_eq]; exact div_le_div_of_nonneg_right (by linarith) hN_pos.le
  exact hquot_le.trans hω_le

/-! ### The expansions of the optimal energy -/

/-- The expansions of the optimal energy for `0 < s < d`, for `-2 < s < 0` and for the logarithm, given the universal
optimality of `Λ`. -/
theorem t06_double_box_ibp_and_subcritical_log_asymptotics :
    (∀ (a b : ℝ) (f f' : ℝ → ℝ) (P : Finset ℝ),
      a ≤ b → (∀ p ∈ P, p ∈ Set.Icc a b) →
      ContinuousOn f' (Set.Icc a b) →
      (∀ x ∈ Set.Icc a b, HasDerivAt f (f' x) x) →
      (∑ p ∈ P, f p) - (∫ x in Set.Icc a b, f x) =
        f b * ((P.card : ℝ) - (b - a)) -
          ∫ x in Set.Icc a b, f' x * (((P.filter (fun p => p ≤ x)).card : ℝ) - (x - a))) ∧
    (∀ (d m : ℕ) (Λ : UnitLattice d) (M : HomogeneousManifold d m),
      IsMagicLattice d Λ → GaussianUniversalOptimality Λ →
      (∀ s : ℝ, -2 < s → s < (d : ℝ) → s ≠ 0 →
        Tendsto
          (fun N : ℕ =>
            (optRieszEnergy M.carrier s N - contRieszEnergy M.probMeasure s * (N : ℝ) ^ 2) /
              (M.vol ^ (-s / (d : ℝ)) * (N : ℝ) ^ (1 + s / (d : ℝ))))
          atTop
          (nhds (Λ.epsteinZeta s))) ∧
      Tendsto
        (fun N : ℕ =>
          (optLogEnergy M.carrier N - contLogEnergy M.probMeasure * (N : ℝ) ^ 2 +
            (1 / (d : ℝ)) * (N : ℝ) * Real.log (N : ℝ)) / (N : ℝ))
        atTop
        (nhds (Real.log M.vol / (d : ℝ) + Λ.epsteinZetaDerivZero))) := by
  refine ⟨t06_part1_box_ibp_1d, fun d m Λ M hmag huo => ?_⟩
  have hd : 2 ≤ d := two_le_of_isMagicLattice hmag
  have hT03 := t03_universal_gaussian_lower_bound_and_shell_saturation d m Λ M hmag huo
  constructor
  · intro s hs0 hsd hsne
    rw [Metric.tendsto_atTop]
    intro η hη
    rcases lt_or_gt_of_ne hsne with hs_neg | hs_pos
    · have hlo := optRiesz_lower_neg Λ M hd hs0 hs_neg (half_pos hη)
      have hhi := hT03.2.2.1 s hs0 hs_neg (η / 2) (half_pos hη)
      rcases (Filter.eventually_atTop.mp (hlo.and hhi)) with ⟨N₀, hN₀⟩
      refine ⟨N₀, fun N hN => ?_⟩
      rcases hN₀ N hN with ⟨h1, h2⟩
      rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩
    · have hlo := hT03.2.1 s hs_pos hsd (η / 2) (half_pos hη)
      have hhi := optRiesz_upper_subcrit Λ M hd hs_pos hsd (half_pos hη)
      rcases (Filter.eventually_atTop.mp (hlo.and hhi)) with ⟨N₀, hN₀⟩
      refine ⟨N₀, fun N hN => ?_⟩
      rcases hN₀ N hN with ⟨h1, h2⟩
      rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩
  · rw [Metric.tendsto_atTop]
    intro η hη
    have hlo := hT03.2.2.2.1 (η / 2) (half_pos hη)
    have hhi := optLog_upper Λ M hd (half_pos hη)
    rcases (Filter.eventually_atTop.mp ((hlo.and hhi).and (eventually_ge_atTop 1))) with ⟨N₀, hN₀⟩
    refine ⟨N₀, fun N hN => ?_⟩
    rcases hN₀ N hN with ⟨⟨h1, h2⟩, hN1⟩
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
    have hrew : (optLogEnergy M.carrier N - contLogEnergy M.probMeasure * (N : ℝ) ^ 2 +
          (1 / (d : ℝ)) * (N : ℝ) * Real.log (N : ℝ)) / (N : ℝ) -
        (Real.log M.vol / (d : ℝ) + Λ.epsteinZetaDerivZero) =
        (optLogEnergy M.carrier N - contLogEnergy M.probMeasure * (N : ℝ) ^ 2 +
          (1 / (d : ℝ)) * (N : ℝ) * Real.log (N : ℝ) - (Real.log M.vol / (d : ℝ)) * (N : ℝ)) / (N : ℝ) -
        Λ.epsteinZetaDerivZero := by
      field_simp [hN_pos.ne']; ring
    rw [Real.dist_eq, hrew, abs_lt]
    exact ⟨by linarith, by linarith⟩

end SphericalCrystallization
