-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SphericalCrystallization.Theorems.T01_RowIntegralBochner

/-! # Mellin integrals on the half line -/

@[expose] public section

namespace SphericalCrystallization

open scoped BigOperators Topology ENNReal Matrix Classical
open MeasureTheory Filter

/-! ### Scalar Mellin Identities on `(0, ∞)` -/

/-- Universal improper-integral limit: for any `f` integrable on `(0, ∞)`,
`∫ t in (1/(n+1))..(n+1), f t → ∫ t in Ioi 0, f t` as `n → ∞`. -/
lemma tendsto_intervalIntegral_Ioi_zero {f : ℝ → ℝ} (hf : IntegrableOn f (Set.Ioi 0) volume) :
    Tendsto (fun n : ℕ => ∫ t in (1 / ((n : ℝ) + 1))..((n : ℝ) + 1), f t)
      atTop (nhds (∫ t in Set.Ioi (0 : ℝ), f t)) := by
  let F : ℕ → ℝ → ℝ := fun n => Set.indicator (Set.Ioc (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1)) f
  have hF_eq : ∀ n : ℕ,
      (∫ t in (1 / ((n : ℝ) + 1))..((n : ℝ) + 1), f t) = ∫ t in Set.Ioi (0 : ℝ), F n t := by
    intro n
    have hle : 1 / ((n : ℝ) + 1) ≤ (n : ℝ) + 1 := by
      have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      exact le_trans (div_le_one_of_le₀ h1 (by positivity)) h1
    have hsub : Set.Ioc (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1) ⊆ Set.Ioi (0 : ℝ) := by
      intro t ht; exact lt_trans (by positivity) ht.1
    rw [intervalIntegral.integral_of_le hle,
      integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
      Set.inter_eq_left.mpr hsub]
  simp_rw [hF_eq]
  refine tendsto_integral_of_dominated_convergence (fun t => ‖f t‖)
    (fun n => hf.aestronglyMeasurable.indicator measurableSet_Ioc) hf.norm
    (fun n => Filter.Eventually.of_forall fun t => by
      dsimp only [F]
      by_cases ht : t ∈ Set.Ioc (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1)
      · rw [Set.indicator_of_mem ht]
      · rw [Set.indicator_of_notMem ht, norm_zero]; exact norm_nonneg _) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : 0 < t := ht
  have hev : ∀ᶠ n : ℕ in atTop, t ∈ Set.Ioc (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1) := by
    have h1 : ∀ᶠ n : ℕ in atTop, 1 / ((n : ℝ) + 1) < t :=
      tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds ht0)
    have h2 : ∀ᶠ n : ℕ in atTop, t ≤ (n : ℝ) + 1 :=
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop t)
    filter_upwards [h1, h2] with n hn1 hn2
    exact ⟨hn1, hn2⟩
  exact tendsto_const_nhds.congr' (hev.mono fun n hn => (Set.indicator_of_mem hn f).symm)

/-- Positive Mellin identity (`q > 0`, `r > 0`):
`r^(-2q) = K(q) * ∫_0^∞ t^(q - 1) exp(-π t r^2) dt`. -/
lemma mellin_rpow_pos {q r : ℝ} (hq : 0 < q) (hr : 0 < r) :
    IntegrableOn (fun t : ℝ => t ^ (q - 1) * Real.exp (-Real.pi * t * r ^ 2)) (Set.Ioi 0) volume ∧
    r ^ (-2 * q) =
      mellinK q * ∫ t in Set.Ioi (0 : ℝ), t ^ (q - 1) * Real.exp (-Real.pi * t * r ^ 2) := by
  let a : ℝ := Real.pi * r ^ 2
  have ha : 0 < a := by positivity
  have hgam_int : IntegrableOn (fun u : ℝ => Real.exp (-u) * u ^ (q - 1)) (Set.Ioi 0) volume :=
    Real.GammaIntegral_convergent hq
  have hgam_eq : ∫ u in Set.Ioi (0 : ℝ), Real.exp (-u) * u ^ (q - 1) = Real.Gamma q :=
    (Real.Gamma_eq_integral hq).symm
  have hrew : ∀ t : ℝ, 0 < t →
      t ^ (q - 1) * Real.exp (-Real.pi * t * r ^ 2) =
        a ^ (-(q - 1)) * (Real.exp (-(a * t)) * (a * t) ^ (q - 1)) := by
    intro t ht
    rw [Real.mul_rpow ha.le ht.le]
    have hcanc : a ^ (-(q - 1)) * a ^ (q - 1) = 1 := by
      rw [← Real.rpow_add ha, neg_add_cancel, Real.rpow_zero]
    have hrearr :
        a ^ (-(q - 1)) * (Real.exp (-(a * t)) * (a ^ (q - 1) * t ^ (q - 1))) =
          (a ^ (-(q - 1)) * a ^ (q - 1)) * (t ^ (q - 1) * Real.exp (-(a * t))) := by ring
    rw [hrearr, hcanc, one_mul]
    congr 2; dsimp only [a]; ring
  have hcomp_int : IntegrableOn (fun t : ℝ => Real.exp (-(a * t)) * (a * t) ^ (q - 1))
      (Set.Ioi 0) volume := by
    have hind : Integrable (Set.indicator (Set.Ioi 0) (fun u : ℝ => Real.exp (-u) * u ^ (q - 1))) volume :=
      (integrable_indicator_iff measurableSet_Ioi).mpr hgam_int
    have hcomp := hind.comp_mul_left' ha.ne'
    rw [← integrable_indicator_iff measurableSet_Ioi]
    refine hcomp.congr (Filter.Eventually.of_forall fun t => ?_)
    dsimp only
    by_cases ht : t ∈ Set.Ioi (0 : ℝ)
    · have hat : a * t ∈ Set.Ioi (0 : ℝ) := mul_pos ha ht
      rw [Set.indicator_of_mem ht, Set.indicator_of_mem hat]
    · have hat : a * t ∉ Set.Ioi (0 : ℝ) := fun h => ht (pos_of_mul_pos_right h ha.le)
      rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem hat]
  have hint : IntegrableOn (fun t : ℝ => t ^ (q - 1) * Real.exp (-Real.pi * t * r ^ 2))
      (Set.Ioi 0) volume := by
    have h1 : IntegrableOn (fun t : ℝ => a ^ (-(q - 1)) * (Real.exp (-(a * t)) * (a * t) ^ (q - 1)))
        (Set.Ioi 0) volume := hcomp_int.const_mul (a ^ (-(q - 1)))
    exact h1.congr_fun (fun t ht => (hrew t ht).symm) measurableSet_Ioi
  refine ⟨hint, ?_⟩
  have hchg :
      (∫ t in Set.Ioi (0 : ℝ), Real.exp (-(a * t)) * (a * t) ^ (q - 1)) =
        a⁻¹ * ∫ u in Set.Ioi (0 : ℝ), Real.exp (-u) * u ^ (q - 1) := by
    have h := integral_comp_mul_left_Ioi (fun u : ℝ => Real.exp (-u) * u ^ (q - 1)) 0 ha
    simpa [mul_zero, smul_eq_mul] using h
  have hint_eq :
      (∫ t in Set.Ioi (0 : ℝ), t ^ (q - 1) * Real.exp (-Real.pi * t * r ^ 2)) =
        a ^ (-q) * Real.Gamma q := by
    have h1 : (∫ t in Set.Ioi (0 : ℝ), t ^ (q - 1) * Real.exp (-Real.pi * t * r ^ 2)) =
        ∫ t in Set.Ioi (0 : ℝ), a ^ (-(q - 1)) * (Real.exp (-(a * t)) * (a * t) ^ (q - 1)) :=
      setIntegral_congr_fun measurableSet_Ioi hrew
    rw [h1, integral_const_mul, hchg, hgam_eq, ← mul_assoc]
    congr 1
    calc a ^ (-(q - 1)) * a⁻¹ = a ^ (-(q - 1)) * a ^ (-1 : ℝ) := by rw [Real.rpow_neg_one]
      _ = a ^ (-(q - 1) + -1) := (Real.rpow_add ha _ _).symm
      _ = a ^ (-q) := by congr 1; ring
  rw [hint_eq]
  unfold mellinK
  have hGne : Real.Gamma q ≠ 0 := (Real.Gamma_pos_of_pos hq).ne'
  have ha_pow : a ^ (-q) = Real.pi ^ (-q) * r ^ (-2 * q) := by
    dsimp only [a]
    rw [Real.mul_rpow Real.pi_pos.le (sq_nonneg r)]
    congr 1
    rw [show (r ^ 2 : ℝ) = r ^ (2 : ℝ) by norm_cast, ← Real.rpow_mul hr.le]
    congr 1; ring
  rw [ha_pow]
  have hpi_canc : Real.pi ^ q * Real.pi ^ (-q) = 1 := by
    rw [← Real.rpow_add Real.pi_pos, add_neg_cancel, Real.rpow_zero]
  calc r ^ (-2 * q) = 1 * r ^ (-2 * q) := (one_mul _).symm
    _ = (Real.pi ^ q * Real.pi ^ (-q)) * r ^ (-2 * q) := by rw [hpi_canc]
    _ = Real.pi ^ q / Real.Gamma q * (Real.pi ^ (-q) * r ^ (-2 * q) * Real.Gamma q) := by
        field_simp [hGne]

/-- Negative Mellin identity (`-1 < q < 0`, `r ≥ 0`):
`r^(-2q) = -K(q) * ∫_0^∞ t^(q - 1) (1 - exp(-π t r^2)) dt`. -/
lemma mellin_rpow_neg {q r : ℝ} (hq0 : -1 < q) (hq1 : q < 0) (hr : 0 ≤ r) :
    IntegrableOn (fun t : ℝ => t ^ (q - 1) * (1 - Real.exp (-Real.pi * t * r ^ 2)))
      (Set.Ioi 0) volume ∧
    r ^ (-2 * q) =
      -mellinK q * ∫ t in Set.Ioi (0 : ℝ), t ^ (q - 1) * (1 - Real.exp (-Real.pi * t * r ^ 2)) := by
  by_cases hr0 : r = 0
  · subst hr0
    simp only [sq, mul_zero, Real.exp_zero, sub_self, integral_zero]
    refine ⟨integrableOn_zero, ?_⟩
    exact Real.zero_rpow (by linarith)
  have hr_pos : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
  let a : ℝ := Real.pi * r ^ 2
  have ha : 0 < a := by positivity
  have hint_01 : IntegrableOn (fun t : ℝ => t ^ (q - 1) * (1 - Real.exp (-a * t)))
      (Set.Ioc 0 1) volume := by
    have hpow : IntegrableOn (fun t : ℝ => a * t ^ q) (Set.Ioc 0 1) volume :=
      (intervalIntegral.intervalIntegrable_rpow' hq0).1.const_mul a
    refine Integrable.mono' hpow (ContinuousOn.aestronglyMeasurable (by
      refine ContinuousOn.mul ?_ (by fun_prop)
      exact continuousOn_id.rpow_const fun t ht => Or.inl (ne_of_gt ht.1)) measurableSet_Ioc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have h1me : 0 ≤ 1 - Real.exp (-a * t) := by
      have : Real.exp (-a * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [ht.1])
      linarith
    have hle : 1 - Real.exp (-a * t) ≤ a * t := by
      have := Real.add_one_le_exp (-a * t)
      linarith
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg ht.1.le _) h1me)]
    calc t ^ (q - 1) * (1 - Real.exp (-a * t))
        ≤ t ^ (q - 1) * (a * t) := mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg ht.1.le _)
      _ = a * (t ^ (q - 1) * t ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
      _ = a * t ^ q := by rw [← Real.rpow_add ht.1]; congr 2; ring
  have hint_1inf : IntegrableOn (fun t : ℝ => t ^ (q - 1) * (1 - Real.exp (-a * t)))
      (Set.Ioi 1) volume := by
    have hpow : IntegrableOn (fun t : ℝ => t ^ (q - 1)) (Set.Ioi 1) volume :=
      integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
    refine Integrable.mono' hpow (ContinuousOn.aestronglyMeasurable (by
      refine ContinuousOn.mul ?_ (by fun_prop)
      exact continuousOn_id.rpow_const fun t ht => Or.inl (ne_of_gt (lt_trans zero_lt_one ht)))
      measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := lt_trans zero_lt_one ht
    have h1me_nn : 0 ≤ 1 - Real.exp (-a * t) := by
      have : Real.exp (-a * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      linarith
    have h1me_le : 1 - Real.exp (-a * t) ≤ 1 := by linarith [Real.exp_pos (-a * t)]
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg ht0.le _) h1me_nn)]
    exact mul_le_of_le_one_right (Real.rpow_nonneg ht0.le _) h1me_le
  have hint_a : IntegrableOn (fun t : ℝ => t ^ (q - 1) * (1 - Real.exp (-a * t)))
      (Set.Ioi 0) volume := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one]
    exact hint_01.union hint_1inf
  have hfun_eq : (fun t : ℝ => t ^ (q - 1) * (1 - Real.exp (-Real.pi * t * r ^ 2))) =
      (fun t : ℝ => t ^ (q - 1) * (1 - Real.exp (-a * t))) := by
    ext t; dsimp only [a]; congr 3; ring
  rw [hfun_eq]
  refine ⟨hint_a, ?_⟩
  have hibp : ∀ ε T : ℝ, 0 < ε → ε ≤ T →
      (∫ t in ε..T, t ^ (q - 1) * (1 - Real.exp (-a * t))) =
        (T ^ q / q * (1 - Real.exp (-a * T)) - ε ^ q / q * (1 - Real.exp (-a * ε))) -
        (a / q) * ∫ t in ε..T, t ^ q * Real.exp (-a * t) := by
    intro ε T hε hεT
    let u : ℝ → ℝ := fun t => t ^ q / q
    let u' : ℝ → ℝ := fun t => t ^ (q - 1)
    let v : ℝ → ℝ := fun t => 1 - Real.exp (-a * t)
    let v' : ℝ → ℝ := fun t => a * Real.exp (-a * t)
    have hu : ∀ t ∈ Set.uIcc ε T, HasDerivAt u (u' t) t := by
      intro t ht
      have ht_lo : ε ≤ t := (Set.uIcc_of_le hεT ▸ ht).1
      have ht_pos : 0 < t := lt_of_lt_of_le hε ht_lo
      have h1 := (Real.hasDerivAt_rpow_const (p := q) (Or.inl ht_pos.ne')).div_const q
      convert h1 using 1
      dsimp only [u']; field_simp [hq1.ne]
    have hv : ∀ t ∈ Set.uIcc ε T, HasDerivAt v (v' t) t := by
      intro t _
      have h1 : HasDerivAt (fun s => -a * s) (-a) t := by
        simpa using (hasDerivAt_id t).const_mul (-a)
      have h2 := (hasDerivAt_const t (1 : ℝ)).sub (h1.exp)
      convert h2 using 1
      dsimp only [v']; ring
    have hu'_int : IntervalIntegrable u' volume ε T := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hεT]
      exact continuousOn_id.rpow_const fun t ht => Or.inl (lt_of_lt_of_le hε ht.1).ne'
    have hv'_int : IntervalIntegrable v' volume ε T := by
      refine ContinuousOn.intervalIntegrable ?_
      dsimp only [v']; fun_prop
    have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu'_int hv'_int
    have hrew_uv' : (∫ t in ε..T, u t * v' t) = (a / q) * ∫ t in ε..T, t ^ q * Real.exp (-a * t) := by
      rw [← intervalIntegral.integral_const_mul]
      congr 1; ext t; dsimp only [u, v']; ring
    have hrew_u'v : (∫ t in ε..T, u' t * v t) = ∫ t in ε..T, t ^ (q - 1) * (1 - Real.exp (-a * t)) := rfl
    rw [hrew_uv', hrew_u'v] at hparts
    linarith
  have hqp1 : 0 < q + 1 := by linarith
  have hpos := mellin_rpow_pos hqp1 hr_pos
  have hint_q : IntegrableOn (fun t : ℝ => t ^ q * Real.exp (-a * t)) (Set.Ioi 0) volume := by
    have h1 := hpos.1
    refine h1.congr_fun (fun t _ => ?_) measurableSet_Ioi
    dsimp only [a]; congr 2 <;> ring
  have hlim_lhs := tendsto_intervalIntegral_Ioi_zero hint_a
  have hlim_rhs_int := tendsto_intervalIntegral_Ioi_zero hint_q
  have hlim_T : Tendsto (fun n : ℕ => ((n : ℝ) + 1) ^ q / q * (1 - Real.exp (-a * ((n : ℝ) + 1))))
      atTop (nhds 0) := by
    refine squeeze_zero_norm' (a := fun n : ℕ => ((n : ℝ) + 1) ^ q / |q|)
      (Filter.Eventually.of_forall fun n => ?_) ?_
    · rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
      have hnp : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have h1me_nn : 0 ≤ 1 - Real.exp (-a * ((n : ℝ) + 1)) := by
        have : Real.exp (-a * ((n : ℝ) + 1)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
        linarith
      have h1me_le : |1 - Real.exp (-a * ((n : ℝ) + 1))| ≤ 1 := by
        rw [abs_of_nonneg h1me_nn]; linarith [Real.exp_pos (-a * ((n : ℝ) + 1))]
      exact mul_le_of_le_one_right (div_nonneg (Real.rpow_nonneg hnp.le _) (abs_nonneg q)) h1me_le
    · have hrp : Tendsto (fun n : ℕ => ((n : ℝ) + 1) ^ q) atTop (nhds 0) := by
        have h := (tendsto_rpow_neg_atTop (show 0 < -q by linarith)).comp
          (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
        simpa [Function.comp_def, neg_neg] using h
      simpa using hrp.div_const |q|
  have hlim_eps : Tendsto
      (fun n : ℕ => (1 / ((n : ℝ) + 1)) ^ q / q * (1 - Real.exp (-a * (1 / ((n : ℝ) + 1)))))
      atTop (nhds 0) := by
    refine squeeze_zero_norm' (a := fun n : ℕ => (a / |q|) * ((n : ℝ) + 1) ^ (-(q + 1)))
      (Filter.Eventually.of_forall fun n => ?_) ?_
    · have hnp : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hinv : (1 / ((n : ℝ) + 1)) ^ q = ((n : ℝ) + 1) ^ (-q) := by
        rw [one_div, Real.inv_rpow hnp.le, ← Real.rpow_neg hnp.le]
      rw [Real.norm_eq_abs, abs_mul, abs_div, hinv, abs_of_nonneg (Real.rpow_nonneg hnp.le _)]
      have hprod_nn : 0 ≤ a * (1 / ((n : ℝ) + 1)) := by positivity
      have h1me_nn : 0 ≤ 1 - Real.exp (-a * (1 / ((n : ℝ) + 1))) := by
        have : Real.exp (-a * (1 / ((n : ℝ) + 1))) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by linarith)
        linarith
      have h1me_le : 1 - Real.exp (-a * (1 / ((n : ℝ) + 1))) ≤ a * (1 / ((n : ℝ) + 1)) := by
        have := Real.add_one_le_exp (-a * (1 / ((n : ℝ) + 1)))
        linarith
      rw [abs_of_nonneg h1me_nn]
      calc ((n : ℝ) + 1) ^ (-q) / |q| * (1 - Real.exp (-a * (1 / ((n : ℝ) + 1))))
          ≤ ((n : ℝ) + 1) ^ (-q) / |q| * (a * (1 / ((n : ℝ) + 1))) := by gcongr
        _ = (a / |q|) * (((n : ℝ) + 1) ^ (-q) * ((n : ℝ) + 1) ^ (-1 : ℝ)) := by
            rw [Real.rpow_neg_one, one_div]; ring
        _ = (a / |q|) * ((n : ℝ) + 1) ^ (-(q + 1)) := by
            rw [← Real.rpow_add hnp]; congr 2; ring
    · have hrp : Tendsto (fun n : ℕ => ((n : ℝ) + 1) ^ (-(q + 1))) atTop (nhds 0) :=
        (tendsto_rpow_neg_atTop hqp1).comp
          (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
      simpa using hrp.const_mul (a / |q|)
  have hlim_rhs : Tendsto
      (fun n : ℕ =>
        (((n : ℝ) + 1) ^ q / q * (1 - Real.exp (-a * ((n : ℝ) + 1))) -
          (1 / ((n : ℝ) + 1)) ^ q / q * (1 - Real.exp (-a * (1 / ((n : ℝ) + 1))))) -
        (a / q) * ∫ t in (1 / ((n : ℝ) + 1))..((n : ℝ) + 1), t ^ q * Real.exp (-a * t))
      atTop (nhds (-(a / q) * ∫ t in Set.Ioi (0 : ℝ), t ^ q * Real.exp (-a * t))) := by
    have h1 := (hlim_T.sub hlim_eps).sub (hlim_rhs_int.const_mul (a / q))
    simpa [sub_zero, zero_sub, neg_mul] using h1
  have heq_seq : ∀ n : ℕ,
      (∫ t in (1 / ((n : ℝ) + 1))..((n : ℝ) + 1), t ^ (q - 1) * (1 - Real.exp (-a * t))) =
      (((n : ℝ) + 1) ^ q / q * (1 - Real.exp (-a * ((n : ℝ) + 1))) -
        (1 / ((n : ℝ) + 1)) ^ q / q * (1 - Real.exp (-a * (1 / ((n : ℝ) + 1))))) -
      (a / q) * ∫ t in (1 / ((n : ℝ) + 1))..((n : ℝ) + 1), t ^ q * Real.exp (-a * t) := fun n =>
    hibp (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1) (by positivity) (by
      have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      calc 1 / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ h1 (by positivity)
        _ ≤ (n : ℝ) + 1 := h1)
  have hint_rel :
      (∫ t in Set.Ioi (0 : ℝ), t ^ (q - 1) * (1 - Real.exp (-a * t))) =
        -(a / q) * ∫ t in Set.Ioi (0 : ℝ), t ^ q * Real.exp (-a * t) :=
    tendsto_nhds_unique hlim_lhs (hlim_rhs.congr fun n => (heq_seq n).symm)
  rw [hint_rel]
  have hpos_int_eq :
      (∫ t in Set.Ioi (0 : ℝ), t ^ q * Real.exp (-a * t)) =
        (mellinK (q + 1))⁻¹ * r ^ (-2 * (q + 1)) := by
    have hKpos : 0 < mellinK (q + 1) := div_pos (Real.rpow_pos_of_pos Real.pi_pos _) (Real.Gamma_pos_of_pos hqp1)
    have hpeq : (∫ t in Set.Ioi (0 : ℝ), t ^ q * Real.exp (-a * t)) =
        ∫ t in Set.Ioi (0 : ℝ), t ^ ((q + 1) - 1) * Real.exp (-Real.pi * t * r ^ 2) := by
      congr 1; ext t; dsimp only [a]; congr 2 <;> ring
    rw [hpeq]
    have h2 := hpos.2
    rw [h2, inv_mul_cancel_left₀ hKpos.ne']
  rw [hpos_int_eq]
  unfold mellinK
  have hG_rec : Real.Gamma (q + 1) = q * Real.Gamma q := Real.Gamma_add_one hq1.ne
  have hG_ne : Real.Gamma q ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hG_rec; exact (Real.Gamma_pos_of_pos hqp1).ne' hG_rec
  have hpi_add : Real.pi ^ (q + 1) = Real.pi ^ q * Real.pi := by
    rw [Real.rpow_add Real.pi_pos, Real.rpow_one]
  have hr_add : r ^ (-2 * (q + 1)) = r ^ (-2 * q) * (r ^ 2)⁻¹ := by
    rw [show -2 * (q + 1) = -2 * q + (-2 : ℝ) by ring, Real.rpow_add hr_pos,
      show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hr_pos.le, Real.rpow_natCast]
  rw [hG_rec, hpi_add, hr_add]
  dsimp only [a]
  have hpi_p : Real.pi ^ q ≠ 0 := (Real.rpow_pos_of_pos Real.pi_pos q).ne'
  field_simp [hq1.ne, hG_ne, Real.pi_pos.ne', hr_pos.ne', hpi_p]

/-- Frullani logarithmic identity (`r > 0`):
`-log r = (1 / 2) * ∫_0^∞ (exp(-π t r^2) - exp(-π t)) / t dt`. -/
lemma frullani_log {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun t : ℝ => (Real.exp (-Real.pi * t * r ^ 2) - Real.exp (-Real.pi * t)) / t)
      (Set.Ioi 0) volume ∧
    -Real.log r =
      (1 / 2 : ℝ) * ∫ t in Set.Ioi (0 : ℝ),
        (Real.exp (-Real.pi * t * r ^ 2) - Real.exp (-Real.pi * t)) / t := by
  let a : ℝ := Real.pi * r ^ 2
  have ha : 0 < a := by positivity
  have hint_01 : IntegrableOn (fun t : ℝ => (Real.exp (-a * t) - Real.exp (-Real.pi * t)) / t)
      (Set.Ioc 0 1) volume := by
    have hconst : IntegrableOn (fun _ : ℝ => |a - Real.pi|) (Set.Ioc 0 1) volume :=
      integrableOn_const (hs := measure_Ioc_lt_top.ne)
    refine Integrable.mono' hconst
      (ContinuousOn.aestronglyMeasurable (by
        refine ContinuousOn.div (by fun_prop) continuousOn_id fun t ht => ne_of_gt ht.1)
        measurableSet_Ioc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_eq_abs, abs_div, abs_of_pos ht.1, div_le_iff₀ ht.1]
    have hlip : ∀ x y : ℝ, x ≤ 0 → y ≤ 0 → |Real.exp x - Real.exp y| ≤ |x - y| := by
      intro x y hx hy
      have hconv : Convex ℝ (Set.Iic (0 : ℝ)) := convex_Iic 0
      have hmv := hconv.norm_image_sub_le_of_norm_deriv_le (f := Real.exp)
        (fun z _ => Real.differentiableAt_exp) (fun z hz => by
          rw [Real.deriv_exp, Real.norm_of_nonneg (Real.exp_nonneg _)]
          exact Real.exp_le_one_iff.mpr hz) hy hx
      simpa [Real.norm_eq_abs] using hmv
    have h1 := hlip (-a * t) (-Real.pi * t) (by nlinarith [ht.1]) (by nlinarith [ht.1, Real.pi_pos])
    have h2 : |-a * t - -Real.pi * t| = |a - Real.pi| * t := by
      rw [show -a * t - -Real.pi * t = -(a - Real.pi) * t by ring, abs_mul, abs_neg,
        abs_of_pos ht.1]
    linarith
  have hint_1inf : IntegrableOn (fun t : ℝ => (Real.exp (-a * t) - Real.exp (-Real.pi * t)) / t)
      (Set.Ioi 1) volume := by
    let c : ℝ := min a Real.pi
    have hc : 0 < c := lt_min ha Real.pi_pos
    have hexp_int : IntegrableOn (fun t : ℝ => 2 * Real.exp (-c * t)) (Set.Ioi 1) volume :=
      (integrableOn_exp_mul_Ioi (show -c < 0 by linarith) 1).const_mul 2
    refine Integrable.mono' hexp_int (ContinuousOn.aestronglyMeasurable (by
      refine ContinuousOn.div (by fun_prop) continuousOn_id fun t ht =>
        ne_of_gt (lt_trans zero_lt_one ht)) measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht1 : (1 : ℝ) < t := ht
    have ht0 : 0 < t := lt_trans zero_lt_one ht1
    rw [Real.norm_eq_abs, abs_div, abs_of_pos ht0]
    have h1 : |Real.exp (-a * t) - Real.exp (-Real.pi * t)| ≤ 2 * Real.exp (-c * t) := by
      calc |Real.exp (-a * t) - Real.exp (-Real.pi * t)|
          ≤ |Real.exp (-a * t)| + |Real.exp (-Real.pi * t)| := abs_sub _ _
        _ = Real.exp (-a * t) + Real.exp (-Real.pi * t) := by
            rw [abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
        _ ≤ Real.exp (-c * t) + Real.exp (-c * t) := add_le_add
            (Real.exp_le_exp.mpr (by nlinarith [min_le_left a Real.pi]))
            (Real.exp_le_exp.mpr (by nlinarith [min_le_right a Real.pi]))
        _ = 2 * Real.exp (-c * t) := by ring
    exact le_trans (div_le_self (abs_nonneg _) ht1.le) h1
  have hint_a : IntegrableOn (fun t : ℝ => (Real.exp (-a * t) - Real.exp (-Real.pi * t)) / t)
      (Set.Ioi 0) volume := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one]
    exact hint_01.union hint_1inf
  have hfun_eq : (fun t : ℝ => (Real.exp (-Real.pi * t * r ^ 2) - Real.exp (-Real.pi * t)) / t) =
      (fun t : ℝ => (Real.exp (-a * t) - Real.exp (-Real.pi * t)) / t) := by
    ext t; dsimp only [a]; congr 3; ring
  rw [hfun_eq]
  refine ⟨hint_a, ?_⟩
  have hfrul : ∀ ε T : ℝ, 0 < ε → ε ≤ T →
      (∫ t in ε..T, (Real.exp (-a * t) - Real.exp (-Real.pi * t)) / t) =
        (∫ u in (Real.pi * T)..(a * T), Real.exp (-u) / u) -
        (∫ u in (Real.pi * ε)..(a * ε), Real.exp (-u) / u) := by
    intro ε T hε hεT
    have hT : 0 < T := lt_of_lt_of_le hε hεT
    have hcont : ∀ c : ℝ, 0 < c → IntervalIntegrable (fun t : ℝ => Real.exp (-c * t) / t) volume ε T := by
      intro c _
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hεT]
      exact ContinuousOn.div (by fun_prop) continuousOn_id fun t ht => (lt_of_lt_of_le hε ht.1).ne'
    have hsub : (∫ t in ε..T, (Real.exp (-a * t) - Real.exp (-Real.pi * t)) / t) =
        (∫ t in ε..T, Real.exp (-a * t) / t) - (∫ t in ε..T, Real.exp (-Real.pi * t) / t) := by
      rw [← intervalIntegral.integral_sub (hcont a ha) (hcont Real.pi Real.pi_pos)]
      congr 1; ext t; ring
    have hscale : ∀ c : ℝ, 0 < c →
        (∫ t in ε..T, Real.exp (-c * t) / t) = ∫ u in (c * ε)..(c * T), Real.exp (-u) / u := by
      intro c hc
      have h := intervalIntegral.integral_comp_mul_left (f := fun u : ℝ => Real.exp (-u) / u) (a := ε) (b := T) hc.ne'
      have hrew : (∫ t in ε..T, Real.exp (-c * t) / t) =
          c * ∫ t in ε..T, Real.exp (-(c * t)) / (c * t) := by
        rw [← intervalIntegral.integral_const_mul]
        congr 1; ext t
        by_cases ht0 : t = 0
        · simp [ht0]
        · rw [show -(c * t) = -c * t by ring]; field_simp [hc.ne', ht0]
      rw [hrew, h, smul_eq_mul, mul_inv_cancel_left₀ hc.ne']
    rw [hsub, hscale a ha, hscale Real.pi Real.pi_pos]
    have hint_g : ∀ x y : ℝ, 0 < x → 0 < y →
        IntervalIntegrable (fun u : ℝ => Real.exp (-u) / u) volume x y := by
      intro x y hx hy
      refine ContinuousOn.intervalIntegrable ?_
      refine ContinuousOn.div (by fun_prop) continuousOn_id fun u hu => ?_
      have hpos : min x y ≤ u := (Set.mem_Icc.mp hu).1
      exact (lt_of_lt_of_le (lt_min hx hy) hpos).ne'
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hint_g (Real.pi * ε) (a * ε) (mul_pos Real.pi_pos hε) (mul_pos ha hε))
      (hint_g (a * ε) (a * T) (mul_pos ha hε) (mul_pos ha hT))
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hint_g (Real.pi * ε) (Real.pi * T) (mul_pos Real.pi_pos hε) (mul_pos Real.pi_pos hT))
      (hint_g (Real.pi * T) (a * T) (mul_pos Real.pi_pos hT) (mul_pos ha hT))
    linarith
  have hlim_lhs := tendsto_intervalIntegral_Ioi_zero hint_a
  have hlim_top : Tendsto
      (fun n : ℕ => ∫ u in (Real.pi * ((n : ℝ) + 1))..(a * ((n : ℝ) + 1)), Real.exp (-u) / u)
      atTop (nhds 0) := by
    let c : ℝ := min a Real.pi
    have hc : 0 < c := lt_min ha Real.pi_pos
    refine squeeze_zero_norm'
      (a := fun n : ℕ => (|a - Real.pi| / c) * Real.exp (-c * ((n : ℝ) + 1)))
      (Filter.Eventually.of_forall fun n => ?_) ?_
    · have hnp : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hbd : ∀ u ∈ Set.uIoc (Real.pi * ((n : ℝ) + 1)) (a * ((n : ℝ) + 1)),
          ‖Real.exp (-u) / u‖ ≤ Real.exp (-c * ((n : ℝ) + 1)) / (c * ((n : ℝ) + 1)) := by
        intro u hu
        have hu_lo : c * ((n : ℝ) + 1) ≤ u := by
          have hmem : min (Real.pi * ((n : ℝ) + 1)) (a * ((n : ℝ) + 1)) ≤ u :=
            (Set.Ioc_subset_Icc_self hu).1
          have hmin : c * ((n : ℝ) + 1) = min (Real.pi * ((n : ℝ) + 1)) (a * ((n : ℝ) + 1)) := by
            dsimp only [c]; rw [min_comm, min_mul_of_nonneg _ _ hnp.le]
          linarith
        have hu_pos : 0 < u := lt_of_lt_of_le (by positivity) hu_lo
        rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.exp_pos _), abs_of_pos hu_pos]
        exact div_le_div₀ (Real.exp_nonneg _)
          (Real.exp_le_exp.mpr (by linarith)) (by positivity) hu_lo
      calc ‖∫ u in (Real.pi * ((n : ℝ) + 1))..(a * ((n : ℝ) + 1)), Real.exp (-u) / u‖
          ≤ (Real.exp (-c * ((n : ℝ) + 1)) / (c * ((n : ℝ) + 1))) *
              |a * ((n : ℝ) + 1) - Real.pi * ((n : ℝ) + 1)| :=
            intervalIntegral.norm_integral_le_of_norm_le_const hbd
        _ = (|a - Real.pi| / c) * Real.exp (-c * ((n : ℝ) + 1)) := by
            rw [show a * ((n : ℝ) + 1) - Real.pi * ((n : ℝ) + 1) = (a - Real.pi) * ((n : ℝ) + 1) by ring,
              abs_mul, abs_of_pos hnp]
            field_simp [hc.ne', hnp.ne']
    · have hexp0 : Tendsto (fun n : ℕ => Real.exp (-c * ((n : ℝ) + 1))) atTop (nhds 0) :=
        Real.tendsto_exp_atBot.comp
          (Tendsto.const_mul_atTop_of_neg (show -c < 0 by linarith)
            (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop))
      simpa using hexp0.const_mul (|a - Real.pi| / c)
  have hlim_bot : Tendsto
      (fun n : ℕ => ∫ u in (Real.pi * (1 / ((n : ℝ) + 1)))..(a * (1 / ((n : ℝ) + 1))), Real.exp (-u) / u)
      atTop (nhds (2 * Real.log r)) := by
    have hlog_eq : ∀ n : ℕ,
        (∫ u in (Real.pi * (1 / ((n : ℝ) + 1)))..(a * (1 / ((n : ℝ) + 1))), (1 : ℝ) / u) =
          2 * Real.log r := by
      intro n
      have hnp : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have h1 : 0 < Real.pi * (1 / ((n : ℝ) + 1)) := by positivity
      have h2 : 0 < a * (1 / ((n : ℝ) + 1)) := by positivity
      rw [integral_one_div_of_pos h1 h2]
      have hdiv : a * (1 / ((n : ℝ) + 1)) / (Real.pi * (1 / ((n : ℝ) + 1))) = r ^ 2 := by
        dsimp only [a]; field_simp [Real.pi_pos.ne', hnp.ne']
      rw [hdiv, Real.log_pow]; norm_num
    have hdiff0 : Tendsto
        (fun n : ℕ =>
          (∫ u in (Real.pi * (1 / ((n : ℝ) + 1)))..(a * (1 / ((n : ℝ) + 1))), Real.exp (-u) / u) -
          2 * Real.log r)
        atTop (nhds 0) := by
      refine squeeze_zero_norm'
        (a := fun n : ℕ => |a - Real.pi| * (1 / ((n : ℝ) + 1)))
        (Filter.Eventually.of_forall fun n => ?_) ?_
      · rw [← hlog_eq n]
        have hnp : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have hpos_lo : 0 < min (Real.pi * (1 / ((n : ℝ) + 1))) (a * (1 / ((n : ℝ) + 1))) :=
          lt_min (by positivity) (by positivity)
        have hint1 : IntervalIntegrable (fun u : ℝ => Real.exp (-u) / u) volume
            (Real.pi * (1 / ((n : ℝ) + 1))) (a * (1 / ((n : ℝ) + 1))) := by
          refine ContinuousOn.intervalIntegrable ?_
          refine ContinuousOn.div (by fun_prop) continuousOn_id fun u hu =>
            (lt_of_lt_of_le hpos_lo (Set.mem_Icc.mp hu).1).ne'
        have hint2 : IntervalIntegrable (fun u : ℝ => (1 : ℝ) / u) volume
            (Real.pi * (1 / ((n : ℝ) + 1))) (a * (1 / ((n : ℝ) + 1))) := by
          refine ContinuousOn.intervalIntegrable ?_
          refine ContinuousOn.div continuousOn_const continuousOn_id fun u hu =>
            (lt_of_lt_of_le hpos_lo (Set.mem_Icc.mp hu).1).ne'
        rw [← intervalIntegral.integral_sub hint1 hint2]
        have hbd : ∀ u ∈ Set.uIoc (Real.pi * (1 / ((n : ℝ) + 1))) (a * (1 / ((n : ℝ) + 1))),
            ‖Real.exp (-u) / u - 1 / u‖ ≤ 1 := by
          intro u hu
          have hu_pos : 0 < u := lt_of_lt_of_le hpos_lo (Set.Ioc_subset_Icc_self hu).1
          rw [show Real.exp (-u) / u - 1 / u = (Real.exp (-u) - 1) / u by ring,
            Real.norm_eq_abs, abs_div, abs_of_pos hu_pos, div_le_one hu_pos]
          have hle1 : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
          have hge : 1 - u ≤ Real.exp (-u) := by have := Real.add_one_le_exp (-u); linarith
          rw [abs_of_nonpos (by linarith)]; linarith
        have hinv_pos : 0 < 1 / ((n : ℝ) + 1) := by positivity
        calc ‖∫ u in (Real.pi * (1 / ((n : ℝ) + 1)))..(a * (1 / ((n : ℝ) + 1))),
                (Real.exp (-u) / u - 1 / u)‖
            ≤ 1 * |a * (1 / ((n : ℝ) + 1)) - Real.pi * (1 / ((n : ℝ) + 1))| :=
              intervalIntegral.norm_integral_le_of_norm_le_const hbd
          _ = |a - Real.pi| * (1 / ((n : ℝ) + 1)) := by
              rw [one_mul, show a * (1 / ((n : ℝ) + 1)) - Real.pi * (1 / ((n : ℝ) + 1)) =
                (a - Real.pi) * (1 / ((n : ℝ) + 1)) by ring, abs_mul, abs_of_pos hinv_pos]
      · simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul |a - Real.pi|
    simpa [sub_add_cancel] using hdiff0.add_const (2 * Real.log r)
  have hlim_rhs : Tendsto
      (fun n : ℕ =>
        (∫ u in (Real.pi * ((n : ℝ) + 1))..(a * ((n : ℝ) + 1)), Real.exp (-u) / u) -
        (∫ u in (Real.pi * (1 / ((n : ℝ) + 1)))..(a * (1 / ((n : ℝ) + 1))), Real.exp (-u) / u))
      atTop (nhds (-(2 * Real.log r))) := by
    simpa [zero_sub] using hlim_top.sub hlim_bot
  have heq_seq : ∀ n : ℕ,
      (∫ t in (1 / ((n : ℝ) + 1))..((n : ℝ) + 1), (Real.exp (-a * t) - Real.exp (-Real.pi * t)) / t) =
      (∫ u in (Real.pi * ((n : ℝ) + 1))..(a * ((n : ℝ) + 1)), Real.exp (-u) / u) -
      (∫ u in (Real.pi * (1 / ((n : ℝ) + 1)))..(a * (1 / ((n : ℝ) + 1))), Real.exp (-u) / u) := fun n =>
    hfrul (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1) (by positivity) (by
      have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      calc 1 / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ h1 (by positivity)
        _ ≤ (n : ℝ) + 1 := h1)
  have hint_eq : (∫ t in Set.Ioi (0 : ℝ), (Real.exp (-a * t) - Real.exp (-Real.pi * t)) / t) =
      -(2 * Real.log r) :=
    tendsto_nhds_unique hlim_lhs (hlim_rhs.congr fun n => (heq_seq n).symm)
  rw [hint_eq]; ring

end SphericalCrystallization
