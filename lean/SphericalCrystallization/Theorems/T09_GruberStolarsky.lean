-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SphericalCrystallization.Core.Basic
public import SphericalCrystallization.Theorems.Prelude
public import SphericalCrystallization.Theorems.T08_LocalCrystallization

@[expose] public section

namespace SphericalCrystallization

open scoped BigOperators Topology ENNReal Matrix Classical
open MeasureTheory Filter

/-! ### Part 2: Gruber spacing on `S^2` (eq. 6.23) -/

theorem t09_part2_gruberSpacing (N : ℕ) :
    gruberSpacing (4 * Real.pi) N = Real.sqrt (8 * Real.pi / (Real.sqrt 3 * (N : ℝ))) := by
  unfold gruberSpacing
  congr 1
  ring

/-! ### Part 3: Spherical geodesic vs. chordal distance on `S^2` (eq. 6.25) -/

theorem t09_part3_spherical_geod (x y : Euc 3)
    (hx : x ∈ unitSphere 2) (hy : y ∈ unitSphere 2) :
    Real.arccos (@inner ℝ _ _ x y) = 2 * Real.arcsin (‖x - y‖ / 2) := by
  have hnx : ‖x‖ = 1 := by simpa [unitSphere, Metric.mem_sphere, dist_zero_right] using hx
  have hny : ‖y‖ = 1 := by simpa [unitSphere, Metric.mem_sphere, dist_zero_right] using hy
  have hdiff_sq : ‖x - y‖ ^ 2 = 2 - 2 * @inner ℝ _ _ x y := by
    rw [norm_sub_sq_real, hnx, hny]; ring
  have hdiff_nn : 0 ≤ ‖x - y‖ / 2 := by positivity
  have hdiff_le1 : ‖x - y‖ / 2 ≤ 1 := by
    have htri : ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
    linarith
  let θ : ℝ := Real.arcsin (‖x - y‖ / 2)
  have hθ_nn : 0 ≤ θ := Real.arcsin_nonneg.mpr hdiff_nn
  have hθ_le : θ ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two _
  have hsin : Real.sin θ = ‖x - y‖ / 2 := Real.sin_arcsin (by linarith) hdiff_le1
  have hcos : Real.cos (2 * θ) = @inner ℝ _ _ x y := by
    rw [Real.cos_two_mul', hsin]
    have h1 : Real.cos θ ^ 2 = 1 - (‖x - y‖ / 2) ^ 2 := by
      have := Real.sin_sq_add_cos_sq θ
      rw [hsin] at this; linarith
    rw [h1]
    linarith
  rw [← hcos, Real.arccos_cos (by linarith) (by linarith)]

/-! ### Part 4: Stolarsky's invariance principle on `S^d` (`d ≥ 2`, Lemma 6.6) -/

/-- Householder reflection sending unit vector `a` to unit vector `b` in `ℝ^n`. -/
private noncomputable def householderIsom {n : ℕ} (a b : Euc n)
    (_ha : ‖a‖ = 1) (_hb : ‖b‖ = 1) : Euc n ≃ₗᵢ[ℝ] Euc n :=
  if hab : a = b then
    LinearIsometryEquiv.refl ℝ (Euc n)
  else
    let u : Euc n := a - b
    let c : ℝ := 2 / ‖u‖ ^ 2
    let f : Euc n →ₗ[ℝ] Euc n :=
      LinearMap.id - ((c • innerSL ℝ u).toLinearMap).smulRight u
    have hu_ne : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hab)
    have hu_sq_ne : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 hu_ne
    have hf_apply : ∀ v : Euc n, f v = v - (c * @inner ℝ _ _ u v) • u := fun v => by
      simp [f, LinearMap.smulRight_apply]
    have hf_invol : ∀ v : Euc n, f (f v) = v := by
      intro v
      rw [hf_apply, hf_apply, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
      have hc : c * ‖u‖ ^ 2 = 2 := by dsimp [c]; field_simp [hu_sq_ne]
      have h1 : c * (@inner ℝ _ _ u v - c * @inner ℝ _ _ u v * ‖u‖ ^ 2) =
          -(c * @inner ℝ _ _ u v) := by
        calc c * (@inner ℝ _ _ u v - c * @inner ℝ _ _ u v * ‖u‖ ^ 2)
            = c * @inner ℝ _ _ u v * (1 - c * ‖u‖ ^ 2) := by ring
          _ = c * @inner ℝ _ _ u v * (1 - 2) := by rw [hc]
          _ = -(c * @inner ℝ _ _ u v) := by ring
      rw [h1, neg_smul, sub_neg_eq_add, sub_add_cancel]
    have hf_norm : ∀ v : Euc n, ‖f v‖ = ‖v‖ := by
      intro v
      have hsq : ‖f v‖ ^ 2 = ‖v‖ ^ 2 := by
        rw [hf_apply, norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs,
          mul_pow, sq_abs]
        have hvu : @inner ℝ _ _ v u = @inner ℝ _ _ u v := real_inner_comm u v
        rw [hvu]
        have hc : c * ‖u‖ ^ 2 = 2 := by dsimp [c]; field_simp [hu_sq_ne]
        calc ‖v‖ ^ 2 - 2 * (c * @inner ℝ _ _ u v * @inner ℝ _ _ u v) +
              (c * @inner ℝ _ _ u v) ^ 2 * ‖u‖ ^ 2
            = ‖v‖ ^ 2 + c * (@inner ℝ _ _ u v) ^ 2 * (c * ‖u‖ ^ 2 - 2) := by ring
          _ = ‖v‖ ^ 2 + c * (@inner ℝ _ _ u v) ^ 2 * (2 - 2) := by rw [hc]
          _ = ‖v‖ ^ 2 := by ring
      nlinarith [norm_nonneg (f v), norm_nonneg v]
    { toFun := f
      map_add' := f.map_add
      map_smul' := f.map_smul
      invFun := f
      left_inv := hf_invol
      right_inv := hf_invol
      norm_map' := hf_norm }

private lemma householderIsom_apply {n : ℕ} (a b : Euc n) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    householderIsom a b ha hb a = b := by
  unfold householderIsom
  split_ifs with hab
  · simpa using hab
  · have hu_ne : ‖a - b‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hab)
    have hu_sq_ne : ‖a - b‖ ^ 2 ≠ 0 := pow_ne_zero 2 hu_ne
    have hinner : 2 * @inner ℝ _ _ (a - b) a = ‖a - b‖ ^ 2 := by
      rw [norm_sub_sq_real, inner_sub_left, real_inner_self_eq_norm_sq, real_inner_comm b a,
        ha, hb]; ring
    have hcoeff : (2 / ‖a - b‖ ^ 2) * @inner ℝ _ _ (a - b) a = 1 := by
      field_simp [hu_sq_ne]; linarith
    change a - ((2 / ‖a - b‖ ^ 2) * @inner ℝ _ _ (a - b) a) • (a - b) = b
    rw [hcoeff, one_smul, sub_sub_cancel]

private lemma integral_abs_mul_exp_neg_sq :
    ∫ x : ℝ, |x| * Real.exp (-x ^ 2) = 1 := by
  have heven : ∀ x : ℝ, |-x| * Real.exp (-(-x) ^ 2) = |x| * Real.exp (-x ^ 2) := by
    intro x; simp
  have hderiv_all : ∀ x : ℝ,
      HasDerivAt (fun t : ℝ => -(1 / 2 : ℝ) * Real.exp (-t ^ 2))
        (x * Real.exp (-x ^ 2)) x := by
    intro x
    have h1 : HasDerivAt (fun t : ℝ => -t ^ 2) (-(2 * x)) x := by
      convert (hasDerivAt_pow 2 x).neg using 1; ring
    convert h1.exp.const_mul (-(1 / 2 : ℝ)) using 1; ring
  have htend : Tendsto (fun t : ℝ => -(1 / 2 : ℝ) * Real.exp (-t ^ 2)) atTop (nhds 0) := by
    have h1 : Tendsto (fun t : ℝ => -t ^ 2) atTop atBot :=
      Filter.tendsto_neg_atTop_atBot.comp (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
    simpa using (Real.tendsto_exp_atBot.comp h1).const_mul (-(1 / 2 : ℝ))
  have hint_pos : IntegrableOn (fun x : ℝ => x * Real.exp (-x ^ 2)) (Set.Ioi 0) :=
    integrableOn_Ioi_deriv_of_nonneg
      (g := fun t : ℝ => -(1 / 2 : ℝ) * Real.exp (-t ^ 2))
      (g' := fun x : ℝ => x * Real.exp (-x ^ 2))
      (by fun_prop : Continuous fun t : ℝ => -(1 / 2 : ℝ) * Real.exp (-t ^ 2)).continuousWithinAt
      (fun x _ => hderiv_all x)
      (fun x hx => mul_nonneg hx.le (Real.exp_nonneg _)) htend
  have hval_pos : ∫ x in Set.Ioi (0 : ℝ), x * Real.exp (-x ^ 2) = 1 / 2 := by
    have h := integral_Ioi_of_hasDerivAt_of_tendsto
      (f := fun t : ℝ => -(1 / 2 : ℝ) * Real.exp (-t ^ 2))
      (f' := fun x : ℝ => x * Real.exp (-x ^ 2))
      (by fun_prop : Continuous fun t : ℝ => -(1 / 2 : ℝ) * Real.exp (-t ^ 2)).continuousWithinAt
      (fun x _ => hderiv_all x) hint_pos htend
    simpa using h
  have hIoi : ∫ x in Set.Ioi (0 : ℝ), |x| * Real.exp (-x ^ 2) = 1 / 2 := by
    rw [setIntegral_congr_fun measurableSet_Ioi fun x hx => by rw [abs_of_pos hx]]
    exact hval_pos
  have hIio : ∫ x in Set.Iio (0 : ℝ), |x| * Real.exp (-x ^ 2) = 1 / 2 := by
    have h1 := integral_comp_neg_Ioi (c := (0 : ℝ)) (f := fun x : ℝ => |x| * Real.exp (-x ^ 2))
    simp only [neg_zero] at h1
    rw [← integral_Iic_eq_integral_Iio, ← h1]
    rw [setIntegral_congr_fun measurableSet_Ioi fun x _ => heven x]
    exact hIoi
  have hint_Ioi : IntegrableOn (fun x : ℝ => |x| * Real.exp (-x ^ 2)) (Set.Ioi 0) :=
    hint_pos.congr_fun (fun x hx => by rw [abs_of_pos hx]) measurableSet_Ioi
  have hint_Iio : IntegrableOn (fun x : ℝ => |x| * Real.exp (-x ^ 2)) (Set.Iio 0) := by
    have hcomp := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (MeasurableEquiv.neg ℝ).measurableEmbedding (s := Set.Ioi 0)
      (f := fun x : ℝ => |x| * Real.exp (-x ^ 2))
    have hpre : Neg.neg ⁻¹' Set.Ioi (0 : ℝ) = Set.Iio 0 := by ext x; simp
    rw [hpre] at hcomp
    exact (hcomp.mpr hint_Ioi).congr_fun (fun x _ => by simp) measurableSet_Iio
  have hunion : ∫ x : ℝ, |x| * Real.exp (-x ^ 2) =
      (∫ x in Set.Iio (0 : ℝ), |x| * Real.exp (-x ^ 2)) +
      (∫ x in Set.Ioi (0 : ℝ), |x| * Real.exp (-x ^ 2)) := by
    have hcompl : (Set.Iio (0 : ℝ) ∪ Set.Ioi 0)ᶜ = {0} := by
      ext x; simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_Iio, Set.mem_Ioi,
        Set.mem_singleton_iff, not_or, not_lt]; exact ⟨fun ⟨h1, h2⟩ => le_antisymm h2 h1, fun h => by rw [h]; exact ⟨le_rfl, le_rfl⟩⟩
    have hdisj : Disjoint (Set.Iio (0 : ℝ)) (Set.Ioi 0) :=
      Set.disjoint_left.mpr fun x h1 h2 => lt_asymm h1 h2
    rw [← setIntegral_univ, ← setIntegral_congr_set (ae_eq_univ.mpr (by rw [hcompl]; simp))]
    exact setIntegral_union hdisj measurableSet_Ioi hint_Iio hint_Ioi
  rw [hunion, hIio, hIoi]; norm_num

private lemma integral_sq_mul_exp_neg_mul_sq (a : ℝ) (ha : 0 < a) :
    ∫ x : ℝ, x ^ 2 * Real.exp (-a * x ^ 2) = (1 / (2 * a)) * Real.sqrt (Real.pi / a) := by
  -- Integration by parts on `(-∞, ∞)` via `d/dx (-(1/(2a)) x exp(-a x^2)) = x^2 exp(-a x^2) - (1/(2a)) exp(-a x^2)`
  let F : ℝ → ℝ := fun x => -(1 / (2 * a)) * x * Real.exp (-a * x ^ 2)
  have hderiv : ∀ x : ℝ, HasDerivAt F
      (x ^ 2 * Real.exp (-a * x ^ 2) - (1 / (2 * a)) * Real.exp (-a * x ^ 2)) x := by
    intro x
    have h1 : HasDerivAt (fun t : ℝ => -(1 / (2 * a)) * t) (-(1 / (2 * a))) x := by
      simpa using (hasDerivAt_id x).const_mul (-(1 / (2 * a)))
    have h2 : HasDerivAt (fun t : ℝ => Real.exp (-a * t ^ 2))
        (-(2 * a * x) * Real.exp (-a * x ^ 2)) x := by
      have hexp : HasDerivAt (fun t : ℝ => -a * t ^ 2) (-(2 * a * x)) x := by
        convert (hasDerivAt_pow 2 x).const_mul (-a) using 1; ring
      simpa [mul_comm] using hexp.exp
    convert h1.mul h2 using 1
    field_simp [ha.ne']
    ring
  have hF_top : Tendsto F atTop (nhds 0) := by
      have h1 : ∀ᶠ x : ℝ in atTop, |F x| ≤ (1 / (2 * a)) * (x * Real.exp (-a * x)) := by
        filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
        have hx_pos : 0 < x := by linarith
        have hsq : x ≤ x ^ 2 := by nlinarith
        have hexp_le : Real.exp (-a * x ^ 2) ≤ Real.exp (-a * x) :=
          Real.exp_le_exp.mpr (by nlinarith)
        dsimp [F]
        rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < 1 / (2 * a)),
          abs_of_pos hx_pos, abs_of_pos (Real.exp_pos _)]
        have hnn : 0 ≤ 1 / (2 * a) * x := by positivity
        calc 1 / (2 * a) * x * Real.exp (-a * x ^ 2)
            ≤ 1 / (2 * a) * x * Real.exp (-a * x) := mul_le_mul_of_nonneg_left hexp_le hnn
          _ = 1 / (2 * a) * (x * Real.exp (-a * x)) := by ring
      have hlim : Tendsto (fun x : ℝ => (1 / (2 * a)) * (x * Real.exp (-a * x))) atTop (nhds 0) := by
        have h0 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
        have hcomp := h0.comp (tendsto_id.const_mul_atTop ha)
        have heq : (fun x : ℝ => (1 / (2 * a)) * (x * Real.exp (-a * x))) =
            fun x => (1 / (2 * a ^ 2)) * ((a * x) ^ 1 * Real.exp (-(a * x))) := by
          ext x; field_simp [ha.ne']
        rw [heq]
        have hmul := hcomp.const_mul (1 / (2 * a ^ 2))
        simpa [Function.comp_apply] using hmul
      exact squeeze_zero_norm' h1 hlim
  have hF_bot : Tendsto F atBot (nhds 0) := by
    have hodd : ∀ x : ℝ, F (-x) = -F x := fun x => by dsimp [F]; rw [neg_sq]; ring
    have h1 : Tendsto (fun x : ℝ => -F x) atTop (nhds 0) := by simpa using hF_top.neg
    have h2 := h1.comp Filter.tendsto_neg_atBot_atTop
    exact h2.congr fun x => by simp [hodd]
  have hint_sq : Integrable (fun x : ℝ => x ^ 2 * Real.exp (-a * x ^ 2)) := by
    have hbound : ∀ x : ℝ, ‖x ^ 2 * Real.exp (-a * x ^ 2)‖ ≤
        (2 / a) * Real.exp (-(a / 2) * x ^ 2) := by
      intro x
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg x) (Real.exp_nonneg _))]
      have h1 : (a / 2) * x ^ 2 ≤ Real.exp ((a / 2) * x ^ 2) :=
        (Real.add_one_le_exp _).trans' (by linarith)
      have h2 : Real.exp (-a * x ^ 2) = Real.exp (-(a / 2) * x ^ 2) * Real.exp (-(a / 2) * x ^ 2) := by
        rw [← Real.exp_add]; congr 1; ring
      have h3 : (a / 2) * x ^ 2 * Real.exp (-(a / 2) * x ^ 2) ≤ 1 := by
        calc (a / 2) * x ^ 2 * Real.exp (-(a / 2) * x ^ 2)
            ≤ Real.exp ((a / 2) * x ^ 2) * Real.exp (-(a / 2) * x ^ 2) := by gcongr
          _ = 1 := by rw [← Real.exp_add]; simp
      have h4 : x ^ 2 * Real.exp (-(a / 2) * x ^ 2) ≤ 2 / a := by
        have := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 2 / a)
        have hlhs : (2 / a) * ((a / 2) * x ^ 2 * Real.exp (-(a / 2) * x ^ 2)) =
            x ^ 2 * Real.exp (-(a / 2) * x ^ 2) := by field_simp [ha.ne']
        linarith
      rw [h2, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right h4 (Real.exp_nonneg _)
    exact ((integrable_exp_neg_mul_sq (by linarith : 0 < a / 2)).const_mul (2 / a)).mono'
      (by fun_prop) (Filter.Eventually.of_forall hbound)
  have hint_g : Integrable (fun x : ℝ => (1 / (2 * a)) * Real.exp (-a * x ^ 2)) :=
    (integrable_exp_neg_mul_sq ha).const_mul _
  have hftc := integral_of_hasDerivAt_of_tendsto hderiv (hint_sq.sub hint_g) hF_bot hF_top
  rw [sub_self, integral_sub hint_sq hint_g, integral_const_mul, integral_gaussian a] at hftc
  linarith

private lemma gamma_mul_gamma_eq_integral_Ioi (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    Real.Gamma a * Real.Gamma b =
      Real.Gamma (a + b) * ∫ t in Set.Ioi (0 : ℝ), t ^ (a - 1) * (1 + t) ^ (-(a + b)) := by
  rw [Real.Gamma_eq_integral ha, Real.Gamma_eq_integral hb]
  -- Rewrite LHS as `∫ v in Ioi 0, v^(b-1) e^(-v) * ∫ t in Ioi 0, (v*t)^(a-1) e^(-v*t) * v`
  have hinner : ∀ v ∈ Set.Ioi (0 : ℝ),
      (∫ u in Set.Ioi (0 : ℝ), Real.exp (-u) * u ^ (a - 1)) =
      ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(v * t)) * (v * t) ^ (a - 1) * v := by
    intro v hv
    have hv_pos : 0 < v := hv
    have hcomp := MeasureTheory.integral_comp_mul_left_Ioi
      (g := fun u : ℝ => Real.exp (-u) * u ^ (a - 1)) (a := 0) hv_pos
    simp only [mul_zero, smul_eq_mul] at hcomp
    rw [integral_mul_const]
    have hinv := congr_arg (fun x => v * x) hcomp
    simp only [← mul_assoc, mul_inv_cancel₀ hv_pos.ne', one_mul] at hinv
    linarith
  have hLHS :
      (∫ u in Set.Ioi (0 : ℝ), Real.exp (-u) * u ^ (a - 1)) *
      (∫ v in Set.Ioi (0 : ℝ), Real.exp (-v) * v ^ (b - 1)) =
      ∫ v in Set.Ioi (0 : ℝ), ∫ t in Set.Ioi (0 : ℝ),
        Real.exp (-((1 + t) * v)) * v ^ (a + b - 1) * t ^ (a - 1) := by
    rw [mul_comm, ← integral_mul_const]
    refine setIntegral_congr_fun measurableSet_Ioi fun v hv => ?_
    rw [hinner v hv, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have hv_pos : 0 < v := hv
    have ht_pos : 0 < t := ht
    rw [Real.mul_rpow hv_pos.le ht_pos.le]
    have hexp : Real.exp (-v) * Real.exp (-(v * t)) = Real.exp (-((1 + t) * v)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hvpow : v ^ (b - 1) * v ^ (a - 1) * v = v ^ (a + b - 1) := by
      have h1 : v = v ^ (1 : ℝ) := (Real.rpow_one v).symm
      conv_lhs => rhs; rw [h1]
      rw [← Real.rpow_add hv_pos, ← Real.rpow_add hv_pos]; congr 1; ring
    calc Real.exp (-v) * v ^ (b - 1) * (Real.exp (-(v * t)) * (v ^ (a - 1) * t ^ (a - 1)) * v)
        = (Real.exp (-v) * Real.exp (-(v * t))) * (v ^ (b - 1) * v ^ (a - 1) * v) * t ^ (a - 1) := by ring
      _ = Real.exp (-((1 + t) * v)) * v ^ (a + b - 1) * t ^ (a - 1) := by rw [hexp, hvpow]
  -- Swap integrals via Tonelli (`lintegral_lintegral_swap` via `Integrable` on `Ioi 0 × Ioi 0`)
  let μ₀ : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
  have hint_prod : Integrable
      (fun p : ℝ × ℝ => Real.exp (-((1 + p.2) * p.1)) * p.1 ^ (a + b - 1) * p.2 ^ (a - 1))
      (μ₀.prod μ₀) := by
    rw [integrable_prod_iff]
    · constructor
      · refine ae_restrict_of_forall_mem measurableSet_Ioi fun v hv => ?_
        have hv_pos : 0 < v := hv
        have hcomp : IntegrableOn (fun t : ℝ => Real.exp (-(v * t)) * (v * t) ^ (a - 1) * v) (Set.Ioi 0) := by
          have h1 : IntegrableOn (fun u : ℝ => Real.exp (-u) * u ^ (a - 1)) (Set.Ioi 0) :=
            Real.GammaIntegral_convergent ha
          have h2 := (MeasureTheory.integrableOn_Ioi_comp_mul_left_iff
            (f := fun u : ℝ => Real.exp (-u) * u ^ (a - 1)) (c := 0) hv_pos).mpr (by simpa using h1)
          exact h2.mul_const v
        have h3 : IntegrableOn (fun t : ℝ => Real.exp (-v) * v ^ (b - 1) *
            (Real.exp (-(v * t)) * (v * t) ^ (a - 1) * v)) (Set.Ioi 0) :=
          hcomp.const_mul (Real.exp (-v) * v ^ (b - 1))
        refine h3.congr_fun (fun t ht => ?_) measurableSet_Ioi
        dsimp only
        have ht_pos : 0 < t := ht
        rw [Real.mul_rpow hv_pos.le ht_pos.le]
        have hexp : Real.exp (-v) * Real.exp (-(v * t)) = Real.exp (-((1 + t) * v)) := by
          rw [← Real.exp_add]; congr 1; ring
        have hvpow : v ^ (b - 1) * v ^ (a - 1) * v = v ^ (a + b - 1) := by
          have h1 : v = v ^ (1 : ℝ) := (Real.rpow_one v).symm
          conv_lhs => rhs; rw [h1]
          rw [← Real.rpow_add hv_pos, ← Real.rpow_add hv_pos]; congr 1; ring
        calc Real.exp (-v) * v ^ (b - 1) * (Real.exp (-(v * t)) * (v ^ (a - 1) * t ^ (a - 1)) * v)
            = (Real.exp (-v) * Real.exp (-(v * t))) * (v ^ (b - 1) * v ^ (a - 1) * v) * t ^ (a - 1) := by ring
          _ = Real.exp (-((1 + t) * v)) * v ^ (a + b - 1) * t ^ (a - 1) := by rw [hexp, hvpow]
      · have hnorm_eq : ∀ v ∈ Set.Ioi (0 : ℝ),
            (∫ t : ℝ, ‖Real.exp (-((1 + t) * v)) * v ^ (a + b - 1) * t ^ (a - 1)‖ ∂μ₀) =
              Real.exp (-v) * v ^ (b - 1) * Real.Gamma a := by
          intro v hv
          have hv_pos : 0 < v := hv
          rw [setIntegral_congr_fun measurableSet_Ioi fun t ht => by
            have ht_pos : 0 < t := ht
            rw [Real.norm_of_nonneg (by positivity)]]
          rw [Real.Gamma_eq_integral ha, hinner v hv, ← integral_const_mul]
          refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
          have ht_pos : 0 < t := ht
          rw [Real.mul_rpow hv_pos.le ht_pos.le]
          have hexp : Real.exp (-v) * Real.exp (-(v * t)) = Real.exp (-((1 + t) * v)) := by
            rw [← Real.exp_add]; congr 1; ring
          have hvpow : v ^ (b - 1) * v ^ (a - 1) * v = v ^ (a + b - 1) := by
            have h1 : v = v ^ (1 : ℝ) := (Real.rpow_one v).symm
            conv_lhs => rhs; rw [h1]
            rw [← Real.rpow_add hv_pos, ← Real.rpow_add hv_pos]; congr 1; ring
          calc Real.exp (-((1 + t) * v)) * v ^ (a + b - 1) * t ^ (a - 1)
              = (Real.exp (-v) * Real.exp (-(v * t))) * (v ^ (b - 1) * v ^ (a - 1) * v) * t ^ (a - 1) := by
                  rw [hexp, hvpow]
            _ = Real.exp (-v) * v ^ (b - 1) * (Real.exp (-(v * t)) * (v ^ (a - 1) * t ^ (a - 1)) * v) := by ring
        have hint_v : IntegrableOn (fun v : ℝ => Real.exp (-v) * v ^ (b - 1) * Real.Gamma a) (Set.Ioi 0) :=
          (Real.GammaIntegral_convergent hb).mul_const (Real.Gamma a)
        exact hint_v.congr_fun (fun v hv => (hnorm_eq v hv).symm) measurableSet_Ioi
    · refine ((Real.continuous_exp.measurable.comp ?_).mul ?_).mul ?_ |>.aestronglyMeasurable
      · exact ((measurable_const.add measurable_snd).mul measurable_fst).neg
      · exact measurable_fst.pow_const _
      · exact measurable_snd.pow_const _
  rw [hLHS]
  change (∫ v : ℝ, ∫ t : ℝ, Real.exp (-((1 + t) * v)) * v ^ (a + b - 1) * t ^ (a - 1) ∂μ₀ ∂μ₀) = _
  rw [integral_integral_swap hint_prod]
  rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have ht_pos : 0 < t := ht
  have h1t_pos : 0 < 1 + t := by linarith
  rw [integral_mul_const]
  have hv_int : (∫ v in Set.Ioi (0 : ℝ), Real.exp (-((1 + t) * v)) * v ^ (a + b - 1)) =
      (1 + t) ^ (-(a + b)) * Real.Gamma (a + b) := by
    rw [Real.Gamma_eq_integral (by linarith)]
    have hcomp := MeasureTheory.integral_comp_mul_left_Ioi
      (g := fun u : ℝ => Real.exp (-u) * u ^ (a + b - 1)) (a := 0) h1t_pos
    simp only [mul_zero, smul_eq_mul] at hcomp
    have hpt : ∀ v ∈ Set.Ioi (0 : ℝ),
        Real.exp (-((1 + t) * v)) * ((1 + t) * v) ^ (a + b - 1) =
        (1 + t) ^ (a + b - 1) * (Real.exp (-((1 + t) * v)) * v ^ (a + b - 1)) := by
      intro v hv
      rw [Real.mul_rpow h1t_pos.le (le_of_lt hv)]; ring
    rw [setIntegral_congr_fun measurableSet_Ioi hpt, integral_const_mul] at hcomp
    have hpow_ne : (1 + t) ^ (a + b - 1) ≠ 0 := (Real.rpow_pos_of_pos h1t_pos _).ne'
    have hinv_eq : (1 + t)⁻¹ * ((1 + t) ^ (a + b - 1))⁻¹ = (1 + t) ^ (-(a + b)) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_neg h1t_pos.le, ← Real.rpow_add h1t_pos]
      congr 1; ring
    calc ∫ v in Set.Ioi (0 : ℝ), Real.exp (-((1 + t) * v)) * v ^ (a + b - 1)
        = ((1 + t) ^ (a + b - 1))⁻¹ * ((1 + t) ^ (a + b - 1) *
            ∫ v in Set.Ioi (0 : ℝ), Real.exp (-((1 + t) * v)) * v ^ (a + b - 1)) := by
          rw [inv_mul_cancel_left₀ hpow_ne]
      _ = ((1 + t) ^ (a + b - 1))⁻¹ * ((1 + t)⁻¹ *
            ∫ u in Set.Ioi (0 : ℝ), Real.exp (-u) * u ^ (a + b - 1)) := by rw [hcomp]
      _ = (1 + t)⁻¹ * ((1 + t) ^ (a + b - 1))⁻¹ *
            ∫ u in Set.Ioi (0 : ℝ), Real.exp (-u) * u ^ (a + b - 1) := by ring
      _ = (1 + t) ^ (-(a + b)) * ∫ u in Set.Ioi (0 : ℝ), Real.exp (-u) * u ^ (a + b - 1) := by
          rw [hinv_eq]
  change (∫ v in Set.Ioi (0 : ℝ), Real.exp (-((1 + t) * v)) * v ^ (a + b - 1)) * t ^ (a - 1) = _
  rw [hv_int]; ring

/-- Product Gaussian integral on `Fin n → ℝ`. -/
private lemma integral_pi_prod_eq : ∀ (n : ℕ) (f : Fin n → ℝ → ℝ),
    (∫ u : Fin n → ℝ, ∏ i : Fin n, f i (u i)) = ∏ i : Fin n, ∫ x : ℝ, f i x
  | 0, _ => by
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
    rw [MeasureTheory.integral_unique]
    have h1 : (volume : Measure (Fin 0 → ℝ)) Set.univ = 1 := by
      change (Measure.pi fun _ : Fin 0 => (volume : Measure ℝ)) Set.univ = 1
      rw [Measure.pi_univ]; simp
    simp [Measure.real, h1]
  | n + 1, f => by
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) (0 : Fin (n + 1))
    have hmp : MeasurePreserving e volume volume :=
      MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
    have he_symm : ∀ p : ℝ × (Fin n → ℝ), e.symm p = Fin.cons p.1 p.2 := by
      intro ⟨x, y⟩; ext j; refine Fin.cases ?_ ?_ j <;> simp [e]
    rw [← hmp.symm.integral_comp' (g := fun u : Fin (n + 1) → ℝ => ∏ i : Fin (n + 1), f i (u i))]
    have hsplit : (fun p : ℝ × (Fin n → ℝ) => ∏ i : Fin (n + 1), f i (e.symm p i)) =
        fun p => f 0 p.1 * ∏ i : Fin n, f i.succ (p.2 i) := by
      ext ⟨x, y⟩; rw [he_symm, Fin.prod_univ_succ]; simp
    rw [hsplit, show (volume : Measure (ℝ × (Fin n → ℝ))) = volume.prod volume from rfl,
      MeasureTheory.integral_prod_mul (f := fun x : ℝ => f 0 x)
        (g := fun y : Fin n → ℝ => ∏ i : Fin n, f i.succ (y i)),
      Fin.prod_univ_succ, integral_pi_prod_eq n (fun i => f i.succ)]

private lemma integral_euc_eq_pi {n : ℕ} (f : Euc n → ℝ) :
    (∫ w : Euc n, f w) = ∫ u : Fin n → ℝ, f ((EuclideanSpace.equiv (Fin n) ℝ).symm u) := by
  have hmp := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)).symm
  exact (hmp.integral_comp' f).symm

private lemma integral_euc_coord_abs_exp (d : ℕ) :
    (∫ w : Euc (d + 1), |w 0| * Real.exp (-‖w‖ ^ 2)) = Real.pi ^ ((d : ℝ) / 2) := by
  rw [integral_euc_eq_pi]
  have hpt : (fun u : Fin (d + 1) → ℝ =>
      |((EuclideanSpace.equiv (Fin (d + 1)) ℝ).symm u) 0| *
        Real.exp (-‖(EuclideanSpace.equiv (Fin (d + 1)) ℝ).symm u‖ ^ 2)) =
      fun u => ∏ i : Fin (d + 1), (if i = 0 then |u i| * Real.exp (-(u i) ^ 2) else Real.exp (-(u i) ^ 2)) := by
    ext u
    have hnorm : ‖(EuclideanSpace.equiv (Fin (d + 1)) ℝ).symm u‖ ^ 2 = ∑ i : Fin (d + 1), (u i) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ => ?_
      change |u i| ^ 2 = (u i) ^ 2
      exact sq_abs _
    rw [hnorm, ← Finset.sum_neg_distrib, Real.exp_sum, Fin.prod_univ_succ, Fin.prod_univ_succ]
    simp only [↓reduceIte, Fin.succ_ne_zero]
    change |u 0| * (Real.exp (-(u 0) ^ 2) * _) = (|u 0| * Real.exp (-(u 0) ^ 2)) * _
    ring
  rw [hpt, integral_pi_prod_eq (d + 1)
    (fun i x => if i = 0 then |x| * Real.exp (-x ^ 2) else Real.exp (-x ^ 2)), Fin.prod_univ_succ]
  simp only [↓reduceIte, Fin.succ_ne_zero, integral_abs_mul_exp_neg_sq, one_mul]
  have hgauss : ∫ x : ℝ, Real.exp (-x ^ 2) = Real.sqrt Real.pi := by
    simpa using integral_gaussian (1 : ℝ)
  simp_rw [hgauss, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le]
  ring_nf

private lemma integral_euc_norm_sq_exp (n : ℕ) (a : ℝ) (ha : 0 < a) :
    (∫ w : Euc n, ‖w‖ ^ 2 * Real.exp (-a * ‖w‖ ^ 2)) =
      ((n : ℝ) / (2 * a)) * (Real.pi / a) ^ ((n : ℝ) / 2) := by
  rw [integral_euc_eq_pi]
  have hpt : ∀ u : Fin n → ℝ,
      ‖(EuclideanSpace.equiv (Fin n) ℝ).symm u‖ ^ 2 *
        Real.exp (-a * ‖(EuclideanSpace.equiv (Fin n) ℝ).symm u‖ ^ 2) =
      ∑ k : Fin n, ∏ i : Fin n,
        (if i = k then (u i) ^ 2 * Real.exp (-a * (u i) ^ 2) else Real.exp (-a * (u i) ^ 2)) := by
    intro u
    have hnorm : ‖(EuclideanSpace.equiv (Fin n) ℝ).symm u‖ ^ 2 = ∑ i : Fin n, (u i) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ => ?_
      change |u i| ^ 2 = (u i) ^ 2
      exact sq_abs _
    rw [hnorm, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    have hexp : Real.exp (∑ i : Fin n, (-a * (u i) ^ 2)) = ∏ i : Fin n, Real.exp (-a * (u i) ^ 2) :=
      Real.exp_sum _ _
    rw [hexp, ← Finset.mul_prod_erase _ _ (Finset.mem_univ k),
      ← Finset.mul_prod_erase _ (fun i => if i = k then (u i) ^ 2 * Real.exp (-a * (u i) ^ 2)
        else Real.exp (-a * (u i) ^ 2)) (Finset.mem_univ k)]
    simp only [↓reduceIte, ← mul_assoc]
    congr 1
    refine Finset.prod_congr rfl fun i hi => ?_
    simp [(Finset.mem_erase.mp hi).1]
  simp_rw [hpt]
  have hint_k : ∀ k : Fin n, Integrable (fun u : Fin n → ℝ => ∏ i : Fin n,
      (if i = k then (u i) ^ 2 * Real.exp (-a * (u i) ^ 2) else Real.exp (-a * (u i) ^ 2))) := by
    intro k
    have h1d : ∀ i : Fin n, Integrable (fun x : ℝ =>
        if i = k then x ^ 2 * Real.exp (-a * x ^ 2) else Real.exp (-a * x ^ 2)) := by
      intro i
      by_cases hik : i = k
      · subst hik; simp only [↓reduceIte]
        have hbound : ∀ x : ℝ, ‖x ^ 2 * Real.exp (-a * x ^ 2)‖ ≤
            (2 / a) * Real.exp (-(a / 2) * x ^ 2) := by
          intro x
          rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg x) (Real.exp_nonneg _))]
          have h1 : (a / 2) * x ^ 2 ≤ Real.exp ((a / 2) * x ^ 2) :=
            (Real.add_one_le_exp _).trans' (by linarith)
          have h2 : Real.exp (-a * x ^ 2) =
              Real.exp (-(a / 2) * x ^ 2) * Real.exp (-(a / 2) * x ^ 2) := by
            rw [← Real.exp_add]; congr 1; ring
          have h3 : (a / 2) * x ^ 2 * Real.exp (-(a / 2) * x ^ 2) ≤ 1 := by
            calc (a / 2) * x ^ 2 * Real.exp (-(a / 2) * x ^ 2)
                ≤ Real.exp ((a / 2) * x ^ 2) * Real.exp (-(a / 2) * x ^ 2) := by gcongr
              _ = 1 := by rw [← Real.exp_add]; simp
          have h4 : x ^ 2 * Real.exp (-(a / 2) * x ^ 2) ≤ 2 / a := by
            have := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 2 / a)
            have hlhs : (2 / a) * ((a / 2) * x ^ 2 * Real.exp (-(a / 2) * x ^ 2)) =
                x ^ 2 * Real.exp (-(a / 2) * x ^ 2) := by field_simp [ha.ne']
            linarith
          rw [h2, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right h4 (Real.exp_nonneg _)
        exact ((integrable_exp_neg_mul_sq (by linarith : 0 < a / 2)).const_mul (2 / a)).mono'
          (by fun_prop) (Filter.Eventually.of_forall hbound)
      · simp only [hik, ↓reduceIte]; exact integrable_exp_neg_mul_sq ha
    exact Integrable.fintype_prod h1d
  rw [integral_finsetSum _ fun k _ => hint_k k]
  have heval_k : ∀ k : Fin n,
      (∫ u : Fin n → ℝ, ∏ i : Fin n,
        (if i = k then (u i) ^ 2 * Real.exp (-a * (u i) ^ 2) else Real.exp (-a * (u i) ^ 2))) =
      (1 / (2 * a)) * (Real.pi / a) ^ ((n : ℝ) / 2) := by
    intro k
    rw [integral_pi_prod_eq n (fun i x =>
        if i = k then x ^ 2 * Real.exp (-a * x ^ 2) else Real.exp (-a * x ^ 2)),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
    simp only [↓reduceIte, integral_sq_mul_exp_neg_mul_sq a ha]
    have hrest : ∏ i ∈ Finset.univ.erase k,
        (∫ x : ℝ, if i = k then x ^ 2 * Real.exp (-a * x ^ 2) else Real.exp (-a * x ^ 2)) =
        (Real.sqrt (Real.pi / a)) ^ (n - 1) := by
      have hcongr : ∀ i ∈ Finset.univ.erase k,
          (∫ x : ℝ, if i = k then x ^ 2 * Real.exp (-a * x ^ 2) else Real.exp (-a * x ^ 2)) =
          Real.sqrt (Real.pi / a) := fun i hi => by
        simp only [(Finset.mem_erase.mp hi).1, ↓reduceIte]
        exact integral_gaussian a
      rw [Finset.prod_congr rfl hcongr, Finset.prod_const,
        Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin]
    rw [hrest, mul_assoc, ← pow_succ', show n - 1 + 1 = n by have := Fin.pos k; omega]
    congr 1
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    congr 1; ring
  simp_rw [heval_k, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

private lemma integral_euc_norm_exp (d : ℕ) (hd : 2 ≤ d) :
    (∫ w : Euc (d + 1), ‖w‖ * Real.exp (-‖w‖ ^ 2)) =
      Real.pi ^ (((d + 1 : ℕ) : ℝ) / 2) * ((d : ℝ) / 2) *
        Real.Gamma ((d : ℝ) / 2) / Real.Gamma (((d : ℝ) + 1) / 2) := by
  -- Use `‖w‖ = (1 / √π) * ∫ t in Ioi 0, t^(-1/2) * ‖w‖^2 * exp(-t ‖w‖^2)` for `w ≠ 0`
  have hnorm_mellin : ∀ w : Euc (d + 1), w ≠ 0 →
      ‖w‖ * Real.exp (-‖w‖ ^ 2) =
      (Real.sqrt Real.pi)⁻¹ *
        ∫ t in Set.Ioi (0 : ℝ), t ^ (-(1 / 2 : ℝ)) * (‖w‖ ^ 2 * Real.exp (-(1 + t) * ‖w‖ ^ 2)) := by
    intro w hw
    have hnw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
    have hnw_sq_pos : 0 < ‖w‖ ^ 2 := sq_pos_of_pos hnw_pos
    have hcomp := MeasureTheory.integral_comp_mul_left_Ioi
      (g := fun u : ℝ => Real.exp (-u) * u ^ ((1 / 2 : ℝ) - 1)) (a := 0) hnw_sq_pos
    simp only [mul_zero, smul_eq_mul] at hcomp
    have hgam : ∫ u in Set.Ioi (0 : ℝ), Real.exp (-u) * u ^ ((1 / 2 : ℝ) - 1) = Real.sqrt Real.pi := by
      rw [← Real.Gamma_eq_integral (by norm_num : (0 : ℝ) < 1 / 2), Real.Gamma_one_half_eq]
    rw [hgam] at hcomp
    have hpt : ∀ t ∈ Set.Ioi (0 : ℝ),
        Real.exp (-(‖w‖ ^ 2 * t)) * (‖w‖ ^ 2 * t) ^ ((1 / 2 : ℝ) - 1) =
        ‖w‖⁻¹ * (t ^ (-(1 / 2 : ℝ)) * Real.exp (-(t * ‖w‖ ^ 2))) := by
      intro t ht
      rw [Real.mul_rpow hnw_sq_pos.le (le_of_lt ht)]
      have h1 : (‖w‖ ^ 2) ^ ((1 / 2 : ℝ) - 1) = ‖w‖⁻¹ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hnw_pos.le]
        norm_num
        exact Real.rpow_neg_one ‖w‖
      rw [h1, show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, mul_comm (‖w‖ ^ 2) t]
      ring
    rw [setIntegral_congr_fun measurableSet_Ioi hpt, integral_const_mul] at hcomp
    have hinv : (∫ t in Set.Ioi (0 : ℝ), t ^ (-(1 / 2 : ℝ)) * Real.exp (-(t * ‖w‖ ^ 2))) =
        Real.sqrt Real.pi * ‖w‖⁻¹ := by
      have hmul := congr_arg (fun x => ‖w‖ * x) hcomp
      simp only [← mul_assoc, mul_inv_cancel₀ hnw_pos.ne', one_mul] at hmul
      rw [hmul]
      field_simp [hnw_pos.ne']
    have hpull : (∫ t in Set.Ioi (0 : ℝ), t ^ (-(1 / 2 : ℝ)) * (‖w‖ ^ 2 * Real.exp (-(1 + t) * ‖w‖ ^ 2))) =
        ‖w‖ ^ 2 * Real.exp (-‖w‖ ^ 2) *
          ∫ t in Set.Ioi (0 : ℝ), t ^ (-(1 / 2 : ℝ)) * Real.exp (-(t * ‖w‖ ^ 2)) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
      have hexp : Real.exp (-(1 + t) * ‖w‖ ^ 2) = Real.exp (-‖w‖ ^ 2) * Real.exp (-(t * ‖w‖ ^ 2)) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hexp]; ring
    rw [hpull, hinv]
    have hsp_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    field_simp [hsp_ne, hnw_pos.ne']
  -- Swap `w` and `t` integrals via Fubini on `Euc (d + 1) × Ioi 0`
  let μt : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
  have hprod_int : Integrable (fun p : Euc (d + 1) × ℝ =>
      p.2 ^ (-(1 / 2 : ℝ)) * (‖p.1‖ ^ 2 * Real.exp (-(1 + p.2) * ‖p.1‖ ^ 2)))
      (volume.prod μt) := by
    rw [integrable_prod_iff']
    · constructor
      · refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_
        have h1t_pos : 0 < 1 + t := by have : 0 < t := ht; linarith
        -- Integrability in `w`
        have h1 : Integrable (fun w : Euc (d + 1) => ‖w‖ ^ 2 * Real.exp (-(1 + t) * ‖w‖ ^ 2)) := by
          let e : (Fin (d + 1) → ℝ) ≃ᵐ Euc (d + 1) :=
            (MeasurableEquiv.toLp 2 (Fin (d + 1) → ℝ))
          have hmp : MeasurePreserving e volume volume :=
            (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (d + 1))).symm
          rw [← hmp.integrable_comp_emb e.measurableEmbedding]
          have hbound : ∀ u : Fin (d + 1) → ℝ,
              ‖‖(EuclideanSpace.equiv (Fin (d + 1)) ℝ).symm u‖ ^ 2 *
                Real.exp (-(1 + t) * ‖(EuclideanSpace.equiv (Fin (d + 1)) ℝ).symm u‖ ^ 2)‖ ≤
              (2 / (1 + t)) * ∏ i : Fin (d + 1), Real.exp (-((1 + t) / 2) * (u i) ^ 2) := by
            intro u
            set r2 := ‖(EuclideanSpace.equiv (Fin (d + 1)) ℝ).symm u‖ ^ 2
            rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_nonneg _))]
            have hsum : r2 = ∑ i : Fin (d + 1), (u i) ^ 2 := by
              dsimp [r2]; rw [EuclideanSpace.norm_sq_eq]
              refine Finset.sum_congr rfl fun i _ => ?_
              change |u i| ^ 2 = (u i) ^ 2; exact sq_abs _
            have hprod : ∏ i : Fin (d + 1), Real.exp (-((1 + t) / 2) * (u i) ^ 2) =
                Real.exp (-((1 + t) / 2) * r2) := by
              rw [← Real.exp_sum, hsum, Finset.mul_sum]
            rw [hprod]
            have h1' : ((1 + t) / 2) * r2 ≤ Real.exp (((1 + t) / 2) * r2) :=
              (Real.add_one_le_exp _).trans' (by linarith)
            have h2' : Real.exp (-(1 + t) * r2) =
                Real.exp (-((1 + t) / 2) * r2) * Real.exp (-((1 + t) / 2) * r2) := by
              rw [← Real.exp_add]; congr 1; ring
            have h3' : ((1 + t) / 2) * r2 * Real.exp (-((1 + t) / 2) * r2) ≤ 1 := by
              calc ((1 + t) / 2) * r2 * Real.exp (-((1 + t) / 2) * r2)
                  ≤ Real.exp (((1 + t) / 2) * r2) * Real.exp (-((1 + t) / 2) * r2) := by gcongr
                _ = 1 := by rw [← Real.exp_add]; simp
            have h4' : r2 * Real.exp (-((1 + t) / 2) * r2) ≤ 2 / (1 + t) := by
              have := mul_le_mul_of_nonneg_left h3' (by positivity : (0 : ℝ) ≤ 2 / (1 + t))
              have hlhs : (2 / (1 + t)) * (((1 + t) / 2) * r2 * Real.exp (-((1 + t) / 2) * r2)) =
                  r2 * Real.exp (-((1 + t) / 2) * r2) := by field_simp [h1t_pos.ne']
              linarith
            rw [h2', ← mul_assoc]
            exact mul_le_mul_of_nonneg_right h4' (Real.exp_nonneg _)
          have hint_prod_u : Integrable (fun u : Fin (d + 1) → ℝ =>
              (2 / (1 + t)) * ∏ i : Fin (d + 1), Real.exp (-((1 + t) / 2) * (u i) ^ 2)) :=
            (Integrable.fintype_prod fun _ => integrable_exp_neg_mul_sq (by linarith)).const_mul _
          exact hint_prod_u.mono' (by fun_prop) (Filter.Eventually.of_forall hbound)
        exact h1.const_mul (t ^ (-(1 / 2 : ℝ)))
      · have hnorm_w : ∀ t ∈ Set.Ioi (0 : ℝ),
            (∫ w : Euc (d + 1), ‖t ^ (-(1 / 2 : ℝ)) * (‖w‖ ^ 2 * Real.exp (-(1 + t) * ‖w‖ ^ 2))‖) =
            ((d + 1 : ℕ) : ℝ) / 2 * Real.pi ^ (((d + 1 : ℕ) : ℝ) / 2) *
              (t ^ (-(1 / 2 : ℝ)) * (1 + t) ^ (-(((d + 1 : ℕ) : ℝ) / 2 + 1))) := by
          intro t ht
          have ht_pos : 0 < t := ht
          have h1t_pos : 0 < 1 + t := by linarith
          have hpt_nn : ∀ w : Euc (d + 1),
              ‖t ^ (-(1 / 2 : ℝ)) * (‖w‖ ^ 2 * Real.exp (-(1 + t) * ‖w‖ ^ 2))‖ =
              t ^ (-(1 / 2 : ℝ)) * (‖w‖ ^ 2 * Real.exp (-(1 + t) * ‖w‖ ^ 2)) := fun w =>
            Real.norm_of_nonneg (by positivity)
          simp_rw [hpt_nn, integral_const_mul, integral_euc_norm_sq_exp (d + 1) (1 + t) h1t_pos]
          rw [Real.div_rpow Real.pi_pos.le h1t_pos.le]
          have hpow : (1 + t) ^ (-(((d + 1 : ℕ) : ℝ) / 2 + 1)) =
              (1 + t)⁻¹ * ((1 + t) ^ (((d + 1 : ℕ) : ℝ) / 2))⁻¹ := by
            rw [neg_add, Real.rpow_add h1t_pos, Real.rpow_neg h1t_pos.le, Real.rpow_neg_one]; ring
          rw [hpow]
          have h2 : (2 * (1 + t))⁻¹ = (1 + t)⁻¹ * (1 / 2) := by field_simp [h1t_pos.ne']
          rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, h2]
          ring
        -- Integrability of `t^(-1/2) * (1 + t)^(-(d+3)/2)` on `Ioi 0`
        have hint_beta : IntegrableOn (fun t : ℝ =>
            t ^ (-(1 / 2 : ℝ)) * (1 + t) ^ (-(((d + 1 : ℕ) : ℝ) / 2 + 1))) (Set.Ioi 0) := by
          have hexp_neg : -(((d + 1 : ℕ) : ℝ) / 2 + 1) ≤ 0 := by
            have : (0 : ℝ) ≤ (((d + 1 : ℕ) : ℝ) / 2 + 1) := by positivity
            linarith
          have h1 : IntegrableOn (fun t : ℝ =>
              t ^ (-(1 / 2 : ℝ)) * (1 + t) ^ (-(((d + 1 : ℕ) : ℝ) / 2 + 1))) (Set.Ioc 0 1) := by
            refine (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ))).1.mono'
              (by fun_prop) (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht => ?_)
            have ht_pos : 0 < t := ht.1
            have h1t_pos : 0 < 1 + t := by linarith
            rw [Real.norm_of_nonneg (by positivity)]
            have hle1 : (1 + t) ^ (-(((d + 1 : ℕ) : ℝ) / 2 + 1)) ≤ 1 :=
              Real.rpow_le_one_of_one_le_of_nonpos (by linarith) hexp_neg
            nlinarith [Real.rpow_nonneg ht_pos.le (-(1 / 2 : ℝ))]
          have h2 : IntegrableOn (fun t : ℝ =>
              t ^ (-(1 / 2 : ℝ)) * (1 + t) ^ (-(((d + 1 : ℕ) : ℝ) / 2 + 1))) (Set.Ioi 1) := by
            refine (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) (by norm_num : (0 : ℝ) < 1)).mono'
              (by fun_prop) (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_)
            have ht_gt1 : (1 : ℝ) < t := ht
            have ht_pos : 0 < t := by linarith
            have h1t_pos : 0 < 1 + t := by linarith
            rw [Real.norm_of_nonneg (by positivity)]
            have h1t : (1 + t) ^ (-(((d + 1 : ℕ) : ℝ) / 2 + 1)) ≤ t ^ (-(((d + 1 : ℕ) : ℝ) / 2 + 1)) :=
              Real.rpow_le_rpow_of_nonpos ht_pos (by linarith) hexp_neg
            calc t ^ (-(1 / 2 : ℝ)) * (1 + t) ^ (-(((d + 1 : ℕ) : ℝ) / 2 + 1))
                ≤ t ^ (-(1 / 2 : ℝ)) * t ^ (-(((d + 1 : ℕ) : ℝ) / 2 + 1)) := by gcongr
              _ = t ^ (-(1 / 2 : ℝ) + -(((d + 1 : ℕ) : ℝ) / 2 + 1)) := (Real.rpow_add ht_pos _ _).symm
              _ ≤ t ^ (-2 : ℝ) := by
                  refine Real.rpow_le_rpow_of_exponent_le (le_of_lt ht_gt1) ?_
                  have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
                  push_cast; linarith
          have hunion : Set.Ioi (0 : ℝ) = Set.Ioc 0 1 ∪ Set.Ioi 1 := (Set.Ioc_union_Ioi_eq_Ioi zero_le_one).symm
          rw [hunion]
          exact h1.union h2
        have hint_beta_c : IntegrableOn (fun t : ℝ =>
            ((d + 1 : ℕ) : ℝ) / 2 * Real.pi ^ (((d + 1 : ℕ) : ℝ) / 2) *
              (t ^ (-(1 / 2 : ℝ)) * (1 + t) ^ (-(((d + 1 : ℕ) : ℝ) / 2 + 1)))) (Set.Ioi 0) :=
          hint_beta.const_mul _
        exact hint_beta_c.congr_fun (fun t ht => (hnorm_w t ht).symm) measurableSet_Ioi
    · refine ((measurable_snd.pow_const _).mul
        ((measurable_fst.norm.pow_const 2).mul
          (Real.continuous_exp.measurable.comp
            (((measurable_const.add measurable_snd).neg).mul (measurable_fst.norm.pow_const 2))))).aestronglyMeasurable
  -- Now evaluate `∫ w, ‖w‖ exp(-‖w‖^2)` using `hnorm_mellin` and `integral_integral_swap`
  have hae_ne0 : ∀ᵐ w : Euc (d + 1) ∂volume, w ≠ 0 := by
    rw [ae_iff]; simp
  have hstep1 : (∫ w : Euc (d + 1), ‖w‖ * Real.exp (-‖w‖ ^ 2)) =
      (Real.sqrt Real.pi)⁻¹ *
        ∫ w : Euc (d + 1), ∫ t : ℝ,
          t ^ (-(1 / 2 : ℝ)) * (‖w‖ ^ 2 * Real.exp (-(1 + t) * ‖w‖ ^ 2)) ∂μt := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hae_ne0] with w hw
    exact hnorm_mellin w hw
  rw [hstep1, integral_integral_swap hprod_int]
  have hstep2 : (∫ t : ℝ, ∫ w : Euc (d + 1),
        t ^ (-(1 / 2 : ℝ)) * (‖w‖ ^ 2 * Real.exp (-(1 + t) * ‖w‖ ^ 2)) ∂volume ∂μt) =
      ((d + 1 : ℕ) : ℝ) / 2 * Real.pi ^ (((d + 1 : ℕ) : ℝ) / 2) *
        ∫ t in Set.Ioi (0 : ℝ), t ^ ((1 / 2 : ℝ) - 1) * (1 + t) ^ (-((1 / 2 : ℝ) + ((d : ℝ) / 2 + 1))) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have h1t_pos : 0 < 1 + t := by have : 0 < t := ht; linarith
    rw [integral_const_mul, integral_euc_norm_sq_exp (d + 1) (1 + t) h1t_pos,
      Real.div_rpow Real.pi_pos.le h1t_pos.le]
    have hexp1 : -(1 / 2 : ℝ) = (1 / 2 : ℝ) - 1 := by norm_num
    have hexp2 : (1 + t) ^ (-((1 / 2 : ℝ) + ((d : ℝ) / 2 + 1))) =
        (1 + t)⁻¹ * ((1 + t) ^ (((d + 1 : ℕ) : ℝ) / 2))⁻¹ := by
      have hsum : -((1 / 2 : ℝ) + ((d : ℝ) / 2 + 1)) = (-1 : ℝ) + -(((d + 1 : ℕ) : ℝ) / 2) := by
        push_cast; ring
      rw [hsum, Real.rpow_add h1t_pos, Real.rpow_neg_one, Real.rpow_neg h1t_pos.le]
    rw [hexp1, hexp2]
    have h2 : (2 * (1 + t))⁻¹ = (1 + t)⁻¹ * (1 / 2) := by field_simp [h1t_pos.ne']
    rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, h2]; ring
  rw [hstep2]
  have hbeta := gamma_mul_gamma_eq_integral_Ioi (1 / 2 : ℝ) ((d : ℝ) / 2 + 1)
    (by norm_num) (by positivity)
  have hgam_half : Real.Gamma (1 / 2 : ℝ) = Real.sqrt Real.pi := Real.Gamma_one_half_eq
  have hgam_d2 : Real.Gamma ((d : ℝ) / 2 + 1) = ((d : ℝ) / 2) * Real.Gamma ((d : ℝ) / 2) :=
    Real.Gamma_add_one (by positivity)
  have hgam_d3 : Real.Gamma ((1 / 2 : ℝ) + ((d : ℝ) / 2 + 1)) =
      (((d + 1 : ℕ) : ℝ) / 2) * Real.Gamma (((d : ℝ) + 1) / 2) := by
    have heq : (1 / 2 : ℝ) + ((d : ℝ) / 2 + 1) = (((d : ℝ) + 1) / 2) + 1 := by ring
    rw [heq, Real.Gamma_add_one (by positivity)]
    push_cast; ring
  have hgam_d3_ne : Real.Gamma ((1 / 2 : ℝ) + ((d : ℝ) / 2 + 1)) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hint_beta_val :
      (∫ t in Set.Ioi (0 : ℝ), t ^ ((1 / 2 : ℝ) - 1) * (1 + t) ^ (-((1 / 2 : ℝ) + ((d : ℝ) / 2 + 1)))) =
      Real.sqrt Real.pi * (((d : ℝ) / 2) * Real.Gamma ((d : ℝ) / 2)) /
        ((((d + 1 : ℕ) : ℝ) / 2) * Real.Gamma (((d : ℝ) + 1) / 2)) := by
    rw [← hgam_half, ← hgam_d2, ← hgam_d3, eq_div_iff hgam_d3_ne, mul_comm _ (Real.Gamma _)]
    exact hbeta.symm
  rw [hint_beta_val]
  have hsp_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hd1_ne : (((d + 1 : ℕ) : ℝ) / 2) ≠ 0 := by positivity
  have hgam_ne : Real.Gamma (((d : ℝ) + 1) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  field_simp [hsp_ne, hd1_ne, hgam_ne]

private lemma integral_abs_inner_sphere_eq (d : ℕ) (σ : Measure (Euc (d + 1)))
    [IsProbabilityMeasure σ] (hd : 2 ≤ d) (hsupp : σ (unitSphere d)ᶜ = 0)
    (hrot : ∀ U : Euc (d + 1) ≃ₗᵢ[ℝ] Euc (d + 1), Measure.map U σ = σ)
    (v : Euc (d + 1)) :
    (∫ z, |@inner ℝ _ _ v z| ∂σ) = 2 * stolarskyKappa d * ‖v‖ := by
  let e0 : Euc (d + 1) := EuclideanSpace.single (0 : Fin (d + 1)) 1
  have he0_norm : ‖e0‖ = 1 := by simp [e0]
  have hrot_inner : ∀ w : Euc (d + 1),
      (∫ z, |@inner ℝ _ _ w z| ∂σ) = ‖w‖ * (∫ z, |@inner ℝ _ _ e0 z| ∂σ) := by
    intro w
    by_cases hw : w = 0
    · subst hw; simp
    · have hnw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
      let u : Euc (d + 1) := ‖w‖⁻¹ • w
      have hu_norm : ‖u‖ = 1 := by
        simp [u, norm_smul, inv_mul_cancel₀ hnw_pos.ne']
      let U : Euc (d + 1) ≃ₗᵢ[ℝ] Euc (d + 1) := householderIsom u e0 hu_norm he0_norm
      have hUu : U u = e0 := householderIsom_apply u e0 hu_norm he0_norm
      let eU : Euc (d + 1) ≃ᵐ Euc (d + 1) := U.toHomeomorph.toMeasurableEquiv
      have hmp : MeasurePreserving eU σ σ := ⟨eU.measurable, hrot U⟩
      have h1 : (∫ z, |@inner ℝ _ _ u z| ∂σ) = ∫ z, |@inner ℝ _ _ e0 z| ∂σ := by
        rw [← hmp.integral_comp' (g := fun z => |@inner ℝ _ _ e0 z|)]
        refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
        change |@inner ℝ _ _ u z| = |@inner ℝ _ _ e0 (U z)|
        rw [← hUu, U.inner_map_map]
      have hw_eq : w = ‖w‖ • u := by simp [u, smul_smul, mul_inv_cancel₀ hnw_pos.ne']
      conv_lhs => rw [hw_eq]
      simp_rw [inner_smul_left, RCLike.conj_to_real, abs_mul, abs_of_pos hnw_pos,
        integral_const_mul, h1]
  -- Compute `c_d := ∫ z, |⟨e0, z⟩| ∂σ` via Gaussian Fubini
  let cd : ℝ := ∫ z, |@inner ℝ _ _ e0 z| ∂σ
  have hprod_int : Integrable (fun p : Euc (d + 1) × Euc (d + 1) =>
      |@inner ℝ _ _ p.1 p.2| * Real.exp (-‖p.1‖ ^ 2)) (volume.prod σ) := by
    have hae_sph : ∀ᵐ z ∂σ, z ∈ unitSphere d := by rwa [ae_iff]
    rw [integrable_prod_iff']
    · constructor
      · filter_upwards [hae_sph] with z hz
        have hnz : ‖z‖ = 1 := by simpa [unitSphere, Metric.mem_sphere, dist_zero_right] using hz
        have hle : ∀ w : Euc (d + 1),
            ‖|@inner ℝ _ _ w z| * Real.exp (-‖w‖ ^ 2)‖ ≤ ‖w‖ * Real.exp (-‖w‖ ^ 2) := by
          intro w
          rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (Real.exp_nonneg _))]
          have hcs := abs_real_inner_le_norm w z
          rw [hnz, mul_one] at hcs
          exact mul_le_mul_of_nonneg_right hcs (Real.exp_nonneg _)
        -- `w ↦ ‖w‖ exp(-‖w‖^2)` is integrable since `‖w‖ ≤ 1 + ‖w‖^2`
        have hint_dom : Integrable (fun w : Euc (d + 1) => ‖w‖ * Real.exp (-‖w‖ ^ 2)) := by
          let e : (Fin (d + 1) → ℝ) ≃ᵐ Euc (d + 1) :=
            (MeasurableEquiv.toLp 2 (Fin (d + 1) → ℝ))
          have hmp : MeasurePreserving e volume volume :=
            (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (d + 1))).symm
          rw [← hmp.integrable_comp_emb e.measurableEmbedding]
          have hbound : ∀ u : Fin (d + 1) → ℝ,
              ‖‖(EuclideanSpace.equiv (Fin (d + 1)) ℝ).symm u‖ *
                Real.exp (-‖(EuclideanSpace.equiv (Fin (d + 1)) ℝ).symm u‖ ^ 2)‖ ≤
              2 * ∏ i : Fin (d + 1), Real.exp (-(1 / 2 : ℝ) * (u i) ^ 2) := by
            intro u
            set r := ‖(EuclideanSpace.equiv (Fin (d + 1)) ℝ).symm u‖
            rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (Real.exp_nonneg _))]
            have hsum : r ^ 2 = ∑ i : Fin (d + 1), (u i) ^ 2 := by
              dsimp [r]; rw [EuclideanSpace.norm_sq_eq]
              refine Finset.sum_congr rfl fun i _ => ?_
              change |u i| ^ 2 = (u i) ^ 2; exact sq_abs _
            have hprod : ∏ i : Fin (d + 1), Real.exp (-(1 / 2 : ℝ) * (u i) ^ 2) =
                Real.exp (-(1 / 2 : ℝ) * r ^ 2) := by
              rw [← Real.exp_sum, hsum, Finset.mul_sum]
            rw [hprod]
            have h1 : (1 / 2 : ℝ) * r ^ 2 + 1 ≤ Real.exp ((1 / 2 : ℝ) * r ^ 2) :=
              (Real.add_one_le_exp _).trans' (by linarith)
            have hr_le : r ≤ 2 * ((1 / 2 : ℝ) * r ^ 2 + 1) := by nlinarith [sq_nonneg (r - 1)]
            have hexp : Real.exp (-r ^ 2) = Real.exp (-(1 / 2 : ℝ) * r ^ 2) * Real.exp (-(1 / 2 : ℝ) * r ^ 2) := by
              rw [← Real.exp_add]; congr 1; ring
            rw [hexp, ← mul_assoc]
            have h2 : r * Real.exp (-(1 / 2 : ℝ) * r ^ 2) ≤ 2 := by
              calc r * Real.exp (-(1 / 2 : ℝ) * r ^ 2)
                  ≤ (2 * Real.exp ((1 / 2 : ℝ) * r ^ 2)) * Real.exp (-(1 / 2 : ℝ) * r ^ 2) := by
                    gcongr; linarith
                _ = 2 * (Real.exp ((1 / 2 : ℝ) * r ^ 2) * Real.exp (-(1 / 2 : ℝ) * r ^ 2)) := by ring
                _ = 2 := by rw [← Real.exp_add]; simp
            exact mul_le_mul_of_nonneg_right h2 (Real.exp_nonneg _)
          exact ((Integrable.fintype_prod fun _ => integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul 2).mono'
            (by fun_prop) (Filter.Eventually.of_forall hbound)
        exact hint_dom.mono' (by fun_prop) (Filter.Eventually.of_forall hle)
      · have hconst_z : ∀ᵐ z ∂σ,
            (∫ w : Euc (d + 1), ‖|@inner ℝ _ _ w z| * Real.exp (-‖w‖ ^ 2)‖) =
            Real.pi ^ ((d : ℝ) / 2) := by
          filter_upwards [hae_sph] with z hz
          have hnz : ‖z‖ = 1 := by simpa [unitSphere, Metric.mem_sphere, dist_zero_right] using hz
          let U := householderIsom z e0 hnz he0_norm
          have hUz : U z = e0 := householderIsom_apply z e0 hnz he0_norm
          let eU : Euc (d + 1) ≃ᵐ Euc (d + 1) := U.toHomeomorph.toMeasurableEquiv
          have hmp : MeasurePreserving eU volume volume := U.measurePreserving
          simp_rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (Real.exp_nonneg _))]
          have heq : (∫ w : Euc (d + 1), |@inner ℝ _ _ w z| * Real.exp (-‖w‖ ^ 2)) =
              ∫ w : Euc (d + 1), |@inner ℝ _ _ (eU w) e0| * Real.exp (-‖eU w‖ ^ 2) := by
            refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
            change |@inner ℝ _ _ w z| * Real.exp (-‖w‖ ^ 2) =
              |@inner ℝ _ _ (U w) e0| * Real.exp (-‖U w‖ ^ 2)
            rw [← hUz, U.inner_map_map, U.norm_map]
          rw [heq, hmp.integral_comp' (g := fun w => |@inner ℝ _ _ w e0| * Real.exp (-‖w‖ ^ 2))]
          have he0_inner : ∀ w : Euc (d + 1), |@inner ℝ _ _ w e0| = |w 0| := fun w => by
            simp [e0, EuclideanSpace.inner_single_right]
          simp_rw [he0_inner]
          exact integral_euc_coord_abs_exp d
        exact (integrable_const (Real.pi ^ ((d : ℝ) / 2))).congr (hconst_z.mono fun z hz => hz.symm)
    · exact (by fun_prop : Continuous fun p : Euc (d + 1) × Euc (d + 1) =>
        |@inner ℝ _ _ p.1 p.2| * Real.exp (-‖p.1‖ ^ 2)).aestronglyMeasurable
  have hLHS : (∫ z : Euc (d + 1), ∫ w : Euc (d + 1), |@inner ℝ _ _ w z| * Real.exp (-‖w‖ ^ 2) ∂volume ∂σ) =
      Real.pi ^ ((d : ℝ) / 2) := by
    have hae_sph : ∀ᵐ z ∂σ, z ∈ unitSphere d := by rwa [ae_iff]
    have hconst : ∀ᵐ z ∂σ,
        (∫ w : Euc (d + 1), |@inner ℝ _ _ w z| * Real.exp (-‖w‖ ^ 2)) = Real.pi ^ ((d : ℝ) / 2) := by
      filter_upwards [hae_sph] with z hz
      have hnz : ‖z‖ = 1 := by simpa [unitSphere, Metric.mem_sphere, dist_zero_right] using hz
      let U := householderIsom z e0 hnz he0_norm
      have hUz : U z = e0 := householderIsom_apply z e0 hnz he0_norm
      let eU : Euc (d + 1) ≃ᵐ Euc (d + 1) := U.toHomeomorph.toMeasurableEquiv
      have hmp : MeasurePreserving eU volume volume := U.measurePreserving
      have h1 : (∫ w : Euc (d + 1), |@inner ℝ _ _ w z| * Real.exp (-‖w‖ ^ 2)) =
          ∫ w : Euc (d + 1), |@inner ℝ _ _ (eU w) e0| * Real.exp (-‖eU w‖ ^ 2) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
        change |@inner ℝ _ _ w z| * Real.exp (-‖w‖ ^ 2) =
          |@inner ℝ _ _ (U w) e0| * Real.exp (-‖U w‖ ^ 2)
        rw [← hUz, U.inner_map_map, U.norm_map]
      rw [h1, hmp.integral_comp' (g := fun w => |@inner ℝ _ _ w e0| * Real.exp (-‖w‖ ^ 2))]
      have he0_inner : ∀ w : Euc (d + 1), |@inner ℝ _ _ w e0| = |w 0| := fun w => by
        simp [e0, EuclideanSpace.inner_single_right]
      simp_rw [he0_inner]
      exact integral_euc_coord_abs_exp d
    rw [integral_congr_ae hconst, integral_const, probReal_univ, one_smul]
  have hRHS : (∫ w : Euc (d + 1), ∫ z : Euc (d + 1), |@inner ℝ _ _ w z| * Real.exp (-‖w‖ ^ 2) ∂σ ∂volume) =
      cd * (∫ w : Euc (d + 1), ‖w‖ * Real.exp (-‖w‖ ^ 2)) := by
    have hpt : ∀ w : Euc (d + 1),
        (∫ z : Euc (d + 1), |@inner ℝ _ _ w z| * Real.exp (-‖w‖ ^ 2) ∂σ) =
        cd * (‖w‖ * Real.exp (-‖w‖ ^ 2)) := by
      intro w
      rw [integral_mul_const, hrot_inner w]; ring
    simp_rw [hpt, integral_const_mul]
  have hswap := integral_integral_swap (f := fun w z : Euc (d + 1) =>
    |@inner ℝ _ _ w z| * Real.exp (-‖w‖ ^ 2)) hprod_int
  have heq_cd : cd * (Real.pi ^ (((d + 1 : ℕ) : ℝ) / 2) * ((d : ℝ) / 2) *
      Real.Gamma ((d : ℝ) / 2) / Real.Gamma (((d : ℝ) + 1) / 2)) = Real.pi ^ ((d : ℝ) / 2) := by
    rw [← integral_euc_norm_exp d hd, ← hRHS, hswap, hLHS]
  have hcd_val : cd = 2 * stolarskyKappa d := by
    unfold stolarskyKappa
    have hpi_split : Real.pi ^ (((d + 1 : ℕ) : ℝ) / 2) =
        Real.pi ^ ((d : ℝ) / 2) * Real.sqrt Real.pi := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add Real.pi_pos]
      congr 1; push_cast; ring
    rw [hpi_split] at heq_cd
    have hpi_ne : Real.pi ^ ((d : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos Real.pi_pos _).ne'
    have hsp_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hd_ne : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
    have hgd_ne : Real.Gamma ((d : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
    have hgd1_ne : Real.Gamma (((d : ℝ) + 1) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
    field_simp [hpi_ne, hsp_ne, hd_ne, hgd_ne, hgd1_ne] at heq_cd ⊢
    linarith
  rw [hrot_inner v]
  change ‖v‖ * cd = _
  rw [hcd_val]; ring

private lemma cap_kernel_integral (d : ℕ) (σ : Measure (Euc (d + 1))) [IsProbabilityMeasure σ]
    (hd : 2 ≤ d) (hsupp : σ (unitSphere d)ᶜ = 0)
    (hrot : ∀ U : Euc (d + 1) ≃ₗᵢ[ℝ] Euc (d + 1), Measure.map U σ = σ)
    (x y : Euc (d + 1)) (hx : x ∈ unitSphere d) (hy : y ∈ unitSphere d) :
    (∫ z, (∫ t in Set.Icc (-1 : ℝ) 1,
        ((if t ≤ @inner ℝ _ _ x z then (1 : ℝ) else 0) *
         (if t ≤ @inner ℝ _ _ y z then (1 : ℝ) else 0))) ∂σ) =
      1 - stolarskyKappa d * ‖x - y‖ := by
  have hnx : ‖x‖ = 1 := by simpa [unitSphere, Metric.mem_sphere, dist_zero_right] using hx
  have hny : ‖y‖ = 1 := by simpa [unitSphere, Metric.mem_sphere, dist_zero_right] using hy
  have hae_sph : ∀ᵐ z ∂σ, z ∈ unitSphere d := by rwa [ae_iff]
  have hinner_t : ∀ᵐ z ∂σ,
      (∫ t in Set.Icc (-1 : ℝ) 1,
        ((if t ≤ @inner ℝ _ _ x z then (1 : ℝ) else 0) *
         (if t ≤ @inner ℝ _ _ y z then (1 : ℝ) else 0))) =
      1 + (@inner ℝ _ _ x z + @inner ℝ _ _ y z - |@inner ℝ _ _ (x - y) z|) / 2 := by
    filter_upwards [hae_sph] with z hz
    have hnz : ‖z‖ = 1 := by simpa [unitSphere, Metric.mem_sphere, dist_zero_right] using hz
    let a := @inner ℝ _ _ x z
    let b := @inner ℝ _ _ y z
    have ha_bd : -1 ≤ a ∧ a ≤ 1 := by
      have h := abs_real_inner_le_norm x z; rw [hnx, hnz, mul_one] at h; exact abs_le.mp h
    have hb_bd : -1 ≤ b ∧ b ≤ 1 := by
      have h := abs_real_inner_le_norm y z; rw [hny, hnz, mul_one] at h; exact abs_le.mp h
    have hmin_ge : -1 ≤ min a b := le_min ha_bd.1 hb_bd.1
    have hmin_le : min a b ≤ 1 := min_le_of_left_le ha_bd.2
    have hpt : ∀ t ∈ Set.Icc (-1 : ℝ) 1,
        (if t ≤ a then (1 : ℝ) else 0) * (if t ≤ b then (1 : ℝ) else 0) =
        (Set.Icc (-1 : ℝ) (min a b)).indicator (fun _ => (1 : ℝ)) t := by
      intro t ht
      by_cases h1 : t ≤ min a b
      · have ha1 : t ≤ a := h1.trans (min_le_left _ _)
        have hb1 : t ≤ b := h1.trans (min_le_right _ _)
        have hmem : t ∈ Set.Icc (-1 : ℝ) (min a b) := ⟨ht.1, h1⟩
        simp [ha1, hb1, hmem]
      · have hnot : t ∉ Set.Icc (-1 : ℝ) (min a b) := fun hm => h1 hm.2
        have hnot_and : ¬ (t ≤ a ∧ t ≤ b) := fun ⟨h1a, h1b⟩ => h1 (le_min h1a h1b)
        by_cases ha1 : t ≤ a
        · have hb1 : ¬ t ≤ b := fun hb1 => hnot_and ⟨ha1, hb1⟩
          simp [ha1, hb1, hnot]
        · simp [ha1, hnot]
    rw [setIntegral_congr_fun measurableSet_Icc hpt,
      setIntegral_indicator measurableSet_Icc,
      Set.inter_eq_right.mpr (Set.Icc_subset_Icc_right hmin_le),
      setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Icc,
      max_eq_left (by linarith)]
    have hmin_eq : min a b = (a + b - |a - b|) / 2 := by
      rcases le_total a b with h | h
      · rw [min_eq_left h, abs_of_nonpos (by linarith)]; ring
      · rw [min_eq_right h, abs_of_nonneg (by linarith)]; ring
    have hsub : a - b = @inner ℝ _ _ (x - y) z := (inner_sub_left x y z).symm
    rw [hmin_eq, hsub]; ring
  rw [integral_congr_ae hinner_t]
  have hint_inner : ∀ w : Euc (d + 1), Integrable (fun z : Euc (d + 1) => @inner ℝ _ _ w z) σ := by
    intro w
    refine Integrable.mono' (integrable_const ‖w‖) (by fun_prop) ?_
    filter_upwards [hae_sph] with z hz
    have hnz : ‖z‖ = 1 := by simpa [unitSphere, Metric.mem_sphere, dist_zero_right] using hz
    simpa [Real.norm_eq_abs, hnz] using abs_real_inner_le_norm w z
  have hzero_inner : ∀ w : Euc (d + 1), ∫ z, @inner ℝ _ _ w z ∂σ = 0 := by
    intro w
    let U : Euc (d + 1) ≃ₗᵢ[ℝ] Euc (d + 1) := LinearIsometryEquiv.neg ℝ
    let eU : Euc (d + 1) ≃ᵐ Euc (d + 1) := U.toHomeomorph.toMeasurableEquiv
    have hmp : MeasurePreserving eU σ σ := ⟨eU.measurable, hrot U⟩
    have h1 := hmp.integral_comp' (g := fun z : Euc (d + 1) => @inner ℝ _ _ w z)
    have hneg : (∫ z, @inner ℝ _ _ w (eU z) ∂σ) = -(∫ z, @inner ℝ _ _ w z ∂σ) := by
      change (∫ z, @inner ℝ _ _ w (-z) ∂σ) = _
      simp [inner_neg_right, integral_neg]
    linarith
  have hint_abs : Integrable (fun z : Euc (d + 1) => |@inner ℝ _ _ (x - y) z|) σ :=
    (hint_inner (x - y)).abs
  have hsplit : (∫ z, (1 + (@inner ℝ _ _ x z + @inner ℝ _ _ y z - |@inner ℝ _ _ (x - y) z|) / 2) ∂σ) =
      1 + ((∫ z, @inner ℝ _ _ x z ∂σ) + (∫ z, @inner ℝ _ _ y z ∂σ) -
        (∫ z, |@inner ℝ _ _ (x - y) z| ∂σ)) / 2 := by
    have hint_xy : Integrable (fun z : Euc (d + 1) => @inner ℝ _ _ x z + @inner ℝ _ _ y z) σ :=
      (hint_inner x).add (hint_inner y)
    have hint_sub : Integrable (fun z : Euc (d + 1) => @inner ℝ _ _ x z + @inner ℝ _ _ y z - |@inner ℝ _ _ (x - y) z|) σ :=
      hint_xy.sub hint_abs
    have hint_half : Integrable (fun z : Euc (d + 1) => (@inner ℝ _ _ x z + @inner ℝ _ _ y z - |@inner ℝ _ _ (x - y) z|) / 2) σ :=
      hint_sub.div_const 2
    rw [integral_add (integrable_const (1 : ℝ)) hint_half, integral_const, probReal_univ, one_smul,
      integral_div, integral_sub hint_xy hint_abs, integral_add (hint_inner x) (hint_inner y)]
  rw [hsplit, hzero_inner x, hzero_inner y, integral_abs_inner_sphere_eq d σ hd hsupp hrot (x - y)]
  ring

theorem t09_part4_stolarsky (d : ℕ) (σ : Measure (Euc (d + 1))) [IsProbabilityMeasure σ]
    (hd : 2 ≤ d) (hsupp : σ (unitSphere d)ᶜ = 0)
    (hrot : ∀ U : Euc (d + 1) ≃ₗᵢ[ℝ] Euc (d + 1), Measure.map U σ = σ)
    (N : ℕ) (X : Config (unitSphere d) N) (hN : 2 ≤ N) :
    l2CapDiscrepancySq d σ X.1 =
      stolarskyKappa d * (contRieszEnergy σ (-1) - (1 / (N : ℝ) ^ 2) * rieszEnergy (-1) X.1) ∧
    l2CapDiscrepancySq d σ X.1 - optL2CapDiscrepancySq d σ N =
      (stolarskyKappa d / (N : ℝ) ^ 2) *
        (optRieszEnergy (unitSphere d) (-1) N - rieszEnergy (-1) X.1) := by
  have hae_sph : ∀ᵐ w ∂σ, w ∈ unitSphere d := by rwa [ae_iff]
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  -- First prove the Stolarsky identity for ANY `Y : Config (unitSphere d) N`
  have hid : ∀ Y : Config (unitSphere d) N,
      l2CapDiscrepancySq d σ Y.1 =
        stolarskyKappa d * (contRieszEnergy σ (-1) - (1 / (N : ℝ) ^ 2) * rieszEnergy (-1) Y.1) := by
    intro Y
    -- Rewrite `σ (sphericalCap d z t).toReal` as `∫ y, if t ≤ ⟨y, z⟩ then 1 else 0 ∂σ`
    have hcap_meas : ∀ (z : Euc (d + 1)) (t : ℝ),
        (σ (sphericalCap d z t)).toReal = ∫ y, (if t ≤ @inner ℝ _ _ y z then (1 : ℝ) else 0) ∂σ := by
      intro z t
      have hset : MeasurableSet { y : Euc (d + 1) | t ≤ @inner ℝ _ _ y z } :=
        measurableSet_le measurable_const (by fun_prop)
      have hae_eq : ∀ᵐ y ∂σ,
          (if t ≤ @inner ℝ _ _ y z then (1 : ℝ) else 0) =
          (sphericalCap d z t).indicator (fun _ => (1 : ℝ)) y := by
        filter_upwards [hae_sph] with y hy
        by_cases h : t ≤ @inner ℝ _ _ y z
        · have hmem : y ∈ sphericalCap d z t := ⟨hy, h⟩
          simp [h, hmem]
        · have hnot : y ∉ sphericalCap d z t := fun hm => h hm.2
          simp [h, hnot]
      have hcap_mset : MeasurableSet (sphericalCap d z t) :=
        (Metric.isClosed_sphere.measurableSet).inter hset
      rw [integral_congr_ae hae_eq, integral_indicator hcap_mset, setIntegral_const,
        smul_eq_mul, mul_one, Measure.real]
    have hcard_eq : ∀ (z : Euc (d + 1)) (t : ℝ),
        ((Finset.univ.filter (fun i : Fin N => Y.1 i ∈ sphericalCap d z t)).card : ℝ) =
        ∑ i : Fin N, if t ≤ @inner ℝ _ _ (Y.1 i) z then (1 : ℝ) else 0 := by
      intro z t
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hi : Y.1 i ∈ unitSphere d := Y.2.1 i
      by_cases h : t ≤ @inner ℝ _ _ (Y.1 i) z
      · have hmem : Y.1 i ∈ sphericalCap d z t := ⟨hi, h⟩
        simp [h, hmem]
      · have hnot : Y.1 i ∉ sphericalCap d z t := fun hm => h hm.2
        simp [h, hnot]
    let g : Euc (d + 1) → Euc (d + 1) → ℝ → ℝ :=
      fun w z t => if t ≤ @inner ℝ _ _ w z then 1 else 0
    have hmeas_g : Measurable (fun p : (Euc (d + 1) × Euc (d + 1)) × ℝ => g p.1.1 p.1.2 p.2) := by
      refine Measurable.ite ?_ measurable_const measurable_const
      exact measurableSet_le measurable_snd (Continuous.measurable (by fun_prop))
    have hbd_g : ∀ w z t, ‖g w z t‖ ≤ 1 := fun w z t => by
      dsimp [g]; split_ifs <;> norm_num
    let μI : Measure ℝ := volume.restrict (Set.Icc (-1 : ℝ) 1)
    have : IsFiniteMeasure μI := ⟨by simp [μI]⟩
    -- Constant potential `∫ y, ‖x - y‖ ∂σ = contRieszEnergy σ (-1)` for every `x ∈ unitSphere d`
    have hpot_const : ∀ x ∈ unitSphere d,
        (∫ y, ‖x - y‖ ∂σ) = contRieszEnergy σ (-1) := by
      intro x hx
      have hnx : ‖x‖ = 1 := by simpa [unitSphere, Metric.mem_sphere, dist_zero_right] using hx
      have hsame : ∀ x' ∈ unitSphere d, (∫ y, ‖x' - y‖ ∂σ) = ∫ y, ‖x - y‖ ∂σ := by
        intro x' hx'
        have hnx' : ‖x'‖ = 1 := by simpa [unitSphere, Metric.mem_sphere, dist_zero_right] using hx'
        let U := householderIsom x' x hnx' hnx
        have hUx' : U x' = x := householderIsom_apply x' x hnx' hnx
        let eU : Euc (d + 1) ≃ᵐ Euc (d + 1) := U.toHomeomorph.toMeasurableEquiv
        have hmp : MeasurePreserving eU σ σ := ⟨eU.measurable, hrot U⟩
        rw [← hmp.integral_comp' (g := fun y => ‖x - y‖)]
        refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
        change ‖x' - y‖ = ‖x - U y‖
        rw [← hUx', ← U.map_sub, U.norm_map]
      unfold contRieszEnergy
      have hrpow : ∀ a b : Euc (d + 1), ‖a - b‖ ^ (-(-1 : ℝ)) = ‖a - b‖ := fun a b => by
        rw [neg_neg, Real.rpow_one]
      simp_rw [hrpow]
      have hae_eq : ∀ᵐ x' ∂σ, (∫ y, ‖x' - y‖ ∂σ) = ∫ y, ‖x - y‖ ∂σ :=
        hae_sph.mono hsame
      rw [integral_congr_ae hae_eq, integral_const, probReal_univ, one_smul]
    -- Expand `l2CapDiscrepancySq` into three pieces: `T1 - 2 * T2 + T3`
    let F_disc : Euc (d + 1) → ℝ → ℝ := fun z t =>
      (∑ i : Fin N, g (Y.1 i) z t) / (N : ℝ)
    let F_cont : Euc (d + 1) → ℝ → ℝ := fun z t =>
      ∫ y, g y z t ∂σ
    have hrew : l2CapDiscrepancySq d σ Y.1 =
        ∫ z, (∫ t, (F_disc z t - F_cont z t) ^ 2 ∂μI) ∂σ := by
      unfold l2CapDiscrepancySq
      refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
      refine setIntegral_congr_fun measurableSet_Icc fun t _ => ?_
      rw [hcard_eq, hcap_meas]
    have hint_F_disc : Integrable (fun p : Euc (d + 1) × ℝ => (F_disc p.1 p.2) ^ 2) (σ.prod μI) := by
      refine Integrable.mono' (integrable_const 1) ?_ (Filter.Eventually.of_forall fun p => ?_)
      · refine (((Finset.measurable_sum _ fun i _ =>
          hmeas_g.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)).div_const _).pow_const 2).aestronglyMeasurable
      · rw [Real.norm_of_nonneg (sq_nonneg _)]
        have h1 : 0 ≤ F_disc p.1 p.2 ∧ F_disc p.1 p.2 ≤ 1 := by
          dsimp [F_disc]
          constructor
          · exact div_nonneg (Finset.sum_nonneg fun i _ => by dsimp [g]; split_ifs <;> norm_num) hN_pos.le
          · rw [div_le_one hN_pos]
            calc ∑ i : Fin N, g (Y.1 i) p.1 p.2 ≤ ∑ _i : Fin N, (1 : ℝ) :=
                  Finset.sum_le_sum fun i _ => by dsimp [g]; split_ifs <;> norm_num
              _ = (N : ℝ) := by simp
        nlinarith
    have hint_F_cont : Integrable (fun p : Euc (d + 1) × ℝ => (F_cont p.1 p.2) ^ 2) (σ.prod μI) := by
      have hmeas_c : StronglyMeasurable (fun p : Euc (d + 1) × ℝ => F_cont p.1 p.2) := by
        dsimp [F_cont]
        exact StronglyMeasurable.integral_prod_left
          (hmeas_g.comp ((measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk
            (measurable_snd.comp measurable_snd))).stronglyMeasurable
      refine Integrable.mono' (integrable_const 1) (hmeas_c.pow 2).aestronglyMeasurable
        (Filter.Eventually.of_forall fun p => ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have h1 : 0 ≤ F_cont p.1 p.2 ∧ F_cont p.1 p.2 ≤ 1 := by
        dsimp [F_cont]
        constructor
        · exact integral_nonneg fun y => by dsimp [g]; split_ifs <;> norm_num
        · calc ∫ y, g y p.1 p.2 ∂σ ≤ ∫ _y, (1 : ℝ) ∂σ :=
                integral_mono_of_nonneg (Filter.Eventually.of_forall fun y => by dsimp [g]; split_ifs <;> norm_num)
                  (integrable_const 1) (Filter.Eventually.of_forall fun y => by dsimp [g]; split_ifs <;> norm_num)
            _ = 1 := by simp
      nlinarith
    have hint_cross : Integrable (fun p : Euc (d + 1) × ℝ => F_disc p.1 p.2 * F_cont p.1 p.2) (σ.prod μI) := by
      have hmeas_d : StronglyMeasurable (fun p : Euc (d + 1) × ℝ => F_disc p.1 p.2) :=
        ((Finset.measurable_sum _ fun i _ =>
          hmeas_g.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)).div_const _).stronglyMeasurable
      have hmeas_c : StronglyMeasurable (fun p : Euc (d + 1) × ℝ => F_cont p.1 p.2) :=
        StronglyMeasurable.integral_prod_left
          (hmeas_g.comp ((measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk
            (measurable_snd.comp measurable_snd))).stronglyMeasurable
      refine Integrable.mono' (integrable_const 1) (hmeas_d.mul hmeas_c).aestronglyMeasurable
        (Filter.Eventually.of_forall fun p => ?_)
      have h1 : 0 ≤ F_disc p.1 p.2 ∧ F_disc p.1 p.2 ≤ 1 := by
        dsimp [F_disc]
        refine ⟨div_nonneg (Finset.sum_nonneg fun i _ => by dsimp [g]; split_ifs <;> norm_num) hN_pos.le,
          (div_le_one hN_pos).mpr ?_⟩
        calc ∑ i : Fin N, g (Y.1 i) p.1 p.2 ≤ ∑ _i : Fin N, (1 : ℝ) :=
              Finset.sum_le_sum fun i _ => by dsimp [g]; split_ifs <;> norm_num
          _ = (N : ℝ) := by simp
      have h2 : 0 ≤ F_cont p.1 p.2 ∧ F_cont p.1 p.2 ≤ 1 := by
        dsimp [F_cont]
        refine ⟨integral_nonneg fun y => by dsimp [g]; split_ifs <;> norm_num, ?_⟩
        calc ∫ y, g y p.1 p.2 ∂σ ≤ ∫ _y, (1 : ℝ) ∂σ :=
              integral_mono_of_nonneg (Filter.Eventually.of_forall fun y => by dsimp [g]; split_ifs <;> norm_num)
                (integrable_const 1) (Filter.Eventually.of_forall fun y => by dsimp [g]; split_ifs <;> norm_num)
          _ = 1 := by simp
      rw [Real.norm_of_nonneg (mul_nonneg h1.1 h2.1)]
      nlinarith
    have hsplit_sq : (∫ z, (∫ t, (F_disc z t - F_cont z t) ^ 2 ∂μI) ∂σ) =
        (∫ z, (∫ t, (F_disc z t) ^ 2 ∂μI) ∂σ) -
        2 * (∫ z, (∫ t, F_disc z t * F_cont z t ∂μI) ∂σ) +
        (∫ z, (∫ t, (F_cont z t) ^ 2 ∂μI) ∂σ) := by
      have hpt : (fun p : Euc (d + 1) × ℝ => (F_disc p.1 p.2 - F_cont p.1 p.2) ^ 2) =
          fun p => ((F_disc p.1 p.2) ^ 2 - 2 * (F_disc p.1 p.2 * F_cont p.1 p.2)) + (F_cont p.1 p.2) ^ 2 := by
        ext p; ring
      have hint_sq : Integrable (fun p : Euc (d + 1) × ℝ => (F_disc p.1 p.2 - F_cont p.1 p.2) ^ 2) (σ.prod μI) := by
        rw [hpt]; exact (hint_F_disc.sub (hint_cross.const_mul 2)).add hint_F_cont
      have h1 : (∫ p : Euc (d + 1) × ℝ, (F_disc p.1 p.2 - F_cont p.1 p.2) ^ 2 ∂(σ.prod μI)) =
          (∫ p : Euc (d + 1) × ℝ, (F_disc p.1 p.2) ^ 2 ∂(σ.prod μI)) -
          2 * (∫ p : Euc (d + 1) × ℝ, F_disc p.1 p.2 * F_cont p.1 p.2 ∂(σ.prod μI)) +
          (∫ p : Euc (d + 1) × ℝ, (F_cont p.1 p.2) ^ 2 ∂(σ.prod μI)) := by
        rw [hpt]
        have hint_2c : Integrable (fun p : Euc (d + 1) × ℝ => 2 * (F_disc p.1 p.2 * F_cont p.1 p.2)) (σ.prod μI) :=
          hint_cross.const_mul 2
        have hint_sub : Integrable (fun p : Euc (d + 1) × ℝ =>
            (F_disc p.1 p.2) ^ 2 - 2 * (F_disc p.1 p.2 * F_cont p.1 p.2)) (σ.prod μI) :=
          hint_F_disc.sub hint_2c
        rw [integral_add hint_sub hint_F_cont, integral_sub hint_F_disc hint_2c, integral_const_mul]
      rw [← integral_prod (fun p : Euc (d + 1) × ℝ => (F_disc p.1 p.2 - F_cont p.1 p.2) ^ 2) hint_sq,
        h1, integral_prod _ hint_F_disc, integral_prod _ hint_cross, integral_prod _ hint_F_cont]
    -- Evaluate Term 1
    have hT1 : (∫ z, (∫ t, (F_disc z t) ^ 2 ∂μI) ∂σ) =
        1 - (stolarskyKappa d / (N : ℝ) ^ 2) * rieszEnergy (-1) Y.1 := by
      have hpt : ∀ z t, (F_disc z t) ^ 2 =
          (1 / (N : ℝ) ^ 2) * ∑ i : Fin N, ∑ j : Fin N, g (Y.1 i) z t * g (Y.1 j) z t := by
        intro z t
        dsimp [F_disc]
        rw [div_pow, sq, Finset.sum_mul_sum, div_eq_inv_mul, one_div]
      have hpt_z : ∀ z : Euc (d + 1),
          (∫ t, (F_disc z t) ^ 2 ∂μI) =
          (1 / (N : ℝ) ^ 2) * ∫ t, ∑ i : Fin N, ∑ j : Fin N, g (Y.1 i) z t * g (Y.1 j) z t ∂μI := fun z => by
        simp_rw [hpt]; exact integral_const_mul _ _
      simp_rw [hpt_z]
      rw [integral_const_mul]
      have hint_ij : ∀ (i j : Fin N),
          Integrable (fun p : Euc (d + 1) × ℝ => g (Y.1 i) p.1 p.2 * g (Y.1 j) p.1 p.2) (σ.prod μI) := by
        intro i j
        refine Integrable.mono' (integrable_const 1) ?_ (Filter.Eventually.of_forall fun p => ?_)
        · exact ((hmeas_g.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)).mul
            (hmeas_g.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd))).aestronglyMeasurable
        · rw [norm_mul]; nlinarith [hbd_g (Y.1 i) p.1 p.2, hbd_g (Y.1 j) p.1 p.2,
            norm_nonneg (g (Y.1 i) p.1 p.2), norm_nonneg (g (Y.1 j) p.1 p.2)]
      have hswap_sum : (∫ z, (∫ t, ∑ i : Fin N, ∑ j : Fin N, g (Y.1 i) z t * g (Y.1 j) z t ∂μI) ∂σ) =
          ∑ i : Fin N, ∑ j : Fin N, ∫ z, (∫ t, g (Y.1 i) z t * g (Y.1 j) z t ∂μI) ∂σ := by
        rw [← integral_prod _ (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint_ij i j),
          integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint_ij i j]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [integral_finsetSum _ fun j _ => hint_ij i j]
        refine Finset.sum_congr rfl fun j _ => integral_prod _ (hint_ij i j)
      rw [hswap_sum]
      have hkern : ∀ i j : Fin N,
          (∫ z, (∫ t, g (Y.1 i) z t * g (Y.1 j) z t ∂μI) ∂σ) =
          1 - stolarskyKappa d * ‖Y.1 i - Y.1 j‖ := fun i j =>
        cap_kernel_integral d σ hd hsupp hrot (Y.1 i) (Y.1 j) (Y.2.1 i) (Y.2.1 j)
      simp_rw [hkern]
      have hriesz : ∑ i : Fin N, ∑ j : Fin N, ‖Y.1 i - Y.1 j‖ = rieszEnergy (-1) Y.1 := by
        unfold rieszEnergy
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        by_cases hij : i = j
        · subst hij; simp
        · simp [hij, neg_neg, Real.rpow_one]
      have hsum_eval : ∑ i : Fin N, ∑ j : Fin N, (1 - stolarskyKappa d * ‖Y.1 i - Y.1 j‖) =
          (N : ℝ) ^ 2 - stolarskyKappa d * rieszEnergy (-1) Y.1 := by
        simp_rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one, ← Finset.mul_sum, hriesz]
        ring
      rw [hsum_eval]
      field_simp [hN_pos.ne']
    -- Evaluate Term 2
    have hT2 : (∫ z, (∫ t, F_disc z t * F_cont z t ∂μI) ∂σ) =
        1 - stolarskyKappa d * contRieszEnergy σ (-1) := by
      have hpt : ∀ z t, F_disc z t * F_cont z t =
          (1 / (N : ℝ)) * ∑ i : Fin N, ∫ y, g (Y.1 i) z t * g y z t ∂σ := by
        intro z t
        dsimp [F_disc, F_cont]
        rw [div_eq_inv_mul, mul_assoc, Finset.sum_mul, one_div]
        congr 1
        refine Finset.sum_congr rfl fun i _ => (integral_const_mul _ _).symm
      have hpt_z : ∀ z : Euc (d + 1),
          (∫ t, F_disc z t * F_cont z t ∂μI) =
          (1 / (N : ℝ)) * ∫ t, ∑ i : Fin N, ∫ y, g (Y.1 i) z t * g y z t ∂σ ∂μI := fun z => by
        simp_rw [hpt]; exact integral_const_mul _ _
      simp_rw [hpt_z]
      rw [integral_const_mul]
      have hswap_i : ∀ i : Fin N,
          (∫ z, (∫ t, ∫ y, g (Y.1 i) z t * g y z t ∂σ ∂μI) ∂σ) =
          1 - stolarskyKappa d * contRieszEnergy σ (-1) := by
        intro i
        have hint3 : Integrable (fun q : (Euc (d + 1) × ℝ) × Euc (d + 1) =>
            g (Y.1 i) q.1.1 q.1.2 * g q.2 q.1.1 q.1.2) ((σ.prod μI).prod σ) := by
          refine Integrable.mono' (integrable_const 1) ?_ (Filter.Eventually.of_forall fun q => ?_)
          · exact ((hmeas_g.comp ((measurable_const.prodMk (measurable_fst.comp measurable_fst)).prodMk
                (measurable_snd.comp measurable_fst))).mul
              (hmeas_g.comp ((measurable_snd.prodMk (measurable_fst.comp measurable_fst)).prodMk
                (measurable_snd.comp measurable_fst)))).aestronglyMeasurable
          · rw [norm_mul]; nlinarith [hbd_g (Y.1 i) q.1.1 q.1.2, hbd_g q.2 q.1.1 q.1.2,
              norm_nonneg (g (Y.1 i) q.1.1 q.1.2), norm_nonneg (g q.2 q.1.1 q.1.2)]
        have hstep1 : (∫ z, (∫ t, ∫ y, g (Y.1 i) z t * g y z t ∂σ ∂μI) ∂σ) =
            ∫ y, (∫ z, (∫ t, g (Y.1 i) z t * g y z t ∂μI) ∂σ) ∂σ := by
          rw [← integral_prod _ hint3.integral_prod_left, integral_integral_swap hint3]
          refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
          exact integral_prod _ (by
            refine Integrable.mono' (integrable_const 1) ?_ (Filter.Eventually.of_forall fun p => ?_)
            · exact ((hmeas_g.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)).mul
                (hmeas_g.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd))).aestronglyMeasurable
            · rw [norm_mul]; nlinarith [hbd_g (Y.1 i) p.1 p.2, hbd_g y p.1 p.2,
                norm_nonneg (g (Y.1 i) p.1 p.2), norm_nonneg (g y p.1 p.2)])
        rw [hstep1]
        have hae_y : ∀ᵐ y ∂σ,
            (∫ z, (∫ t, g (Y.1 i) z t * g y z t ∂μI) ∂σ) =
            1 - stolarskyKappa d * ‖Y.1 i - y‖ :=
          hae_sph.mono fun y hy => cap_kernel_integral d σ hd hsupp hrot (Y.1 i) y (Y.2.1 i) hy
        rw [integral_congr_ae hae_y]
        have hint_norm : Integrable (fun y : Euc (d + 1) => ‖Y.1 i - y‖) σ := by
          refine Integrable.mono' (integrable_const 2) (by fun_prop) ?_
          filter_upwards [hae_sph] with y hy
          have hi : ‖Y.1 i‖ = 1 := by simpa [unitSphere, Metric.mem_sphere, dist_zero_right] using Y.2.1 i
          have hy' : ‖y‖ = 1 := by simpa [unitSphere, Metric.mem_sphere, dist_zero_right] using hy
          rw [Real.norm_of_nonneg (norm_nonneg _)]
          calc ‖Y.1 i - y‖ ≤ ‖Y.1 i‖ + ‖y‖ := norm_sub_le _ _
            _ = 2 := by rw [hi, hy']; norm_num
        rw [integral_sub (integrable_const 1) (hint_norm.const_mul _),
          integral_const, probReal_univ, one_smul, integral_const_mul,
          hpot_const (Y.1 i) (Y.2.1 i)]
      have hint_term_i : ∀ i : Fin N,
          Integrable (fun p : Euc (d + 1) × ℝ => ∫ y, g (Y.1 i) p.1 p.2 * g y p.1 p.2 ∂σ) (σ.prod μI) := by
        intro i
        have hint3 : Integrable (fun q : (Euc (d + 1) × ℝ) × Euc (d + 1) =>
            g (Y.1 i) q.1.1 q.1.2 * g q.2 q.1.1 q.1.2) ((σ.prod μI).prod σ) := by
          refine Integrable.mono' (integrable_const 1) ?_ (Filter.Eventually.of_forall fun q => ?_)
          · exact ((hmeas_g.comp ((measurable_const.prodMk (measurable_fst.comp measurable_fst)).prodMk
                (measurable_snd.comp measurable_fst))).mul
              (hmeas_g.comp ((measurable_snd.prodMk (measurable_fst.comp measurable_fst)).prodMk
                (measurable_snd.comp measurable_fst)))).aestronglyMeasurable
          · rw [norm_mul]; nlinarith [hbd_g (Y.1 i) q.1.1 q.1.2, hbd_g q.2 q.1.1 q.1.2,
              norm_nonneg (g (Y.1 i) q.1.1 q.1.2), norm_nonneg (g q.2 q.1.1 q.1.2)]
        exact hint3.integral_prod_left
      have hT2_eq : (∫ z, (∫ t, ∑ i : Fin N, ∫ y, g (Y.1 i) z t * g y z t ∂σ ∂μI) ∂σ) =
          ∫ p : Euc (d + 1) × ℝ, ∑ i : Fin N, ∫ y, g (Y.1 i) p.1 p.2 * g y p.1 p.2 ∂σ ∂(σ.prod μI) :=
        (integral_prod (fun p : Euc (d + 1) × ℝ => ∑ i : Fin N, ∫ y, g (Y.1 i) p.1 p.2 * g y p.1 p.2 ∂σ)
          (integrable_finsetSum _ fun i _ => hint_term_i i)).symm
      rw [hT2_eq, integral_finsetSum _ fun i _ => hint_term_i i]
      have heach : ∀ i : Fin N,
          (∫ p : Euc (d + 1) × ℝ, ∫ y, g (Y.1 i) p.1 p.2 * g y p.1 p.2 ∂σ ∂(σ.prod μI)) =
          1 - stolarskyKappa d * contRieszEnergy σ (-1) := fun i => by
        rw [integral_prod _ (hint_term_i i)]; exact hswap_i i
      simp_rw [heach, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hN_pos.ne']
    -- Evaluate Term 3
    have hT3 : (∫ z, (∫ t, (F_cont z t) ^ 2 ∂μI) ∂σ) =
        1 - stolarskyKappa d * contRieszEnergy σ (-1) := by
      have hpt : ∀ z t, (F_cont z t) ^ 2 = ∫ x, ∫ y, g x z t * g y z t ∂σ ∂σ := by
        intro z t
        dsimp [F_cont]
        rw [sq, ← integral_mul_const]
        refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        dsimp only
        rw [← integral_const_mul]
      simp_rw [hpt]
      have hint4 : Integrable (fun q : (Euc (d + 1) × ℝ) × (Euc (d + 1) × Euc (d + 1)) =>
          g q.2.1 q.1.1 q.1.2 * g q.2.2 q.1.1 q.1.2) ((σ.prod μI).prod (σ.prod σ)) := by
        refine Integrable.mono' (integrable_const 1) ?_ (Filter.Eventually.of_forall fun q => ?_)
        · exact ((hmeas_g.comp (((measurable_fst.comp measurable_snd).prodMk
              (measurable_fst.comp measurable_fst)).prodMk (measurable_snd.comp measurable_fst))).mul
            (hmeas_g.comp (((measurable_snd.comp measurable_snd).prodMk
              (measurable_fst.comp measurable_fst)).prodMk (measurable_snd.comp measurable_fst)))).aestronglyMeasurable
        · rw [norm_mul]; nlinarith [hbd_g q.2.1 q.1.1 q.1.2, hbd_g q.2.2 q.1.1 q.1.2,
            norm_nonneg (g q.2.1 q.1.1 q.1.2), norm_nonneg (g q.2.2 q.1.1 q.1.2)]
      have hstep : (∫ z, (∫ t, ∫ x, ∫ y, g x z t * g y z t ∂σ ∂σ ∂μI) ∂σ) =
          ∫ x, ∫ y, (∫ z, (∫ t, g x z t * g y z t ∂μI) ∂σ) ∂σ ∂σ := by
        have h1 : ∀ p : Euc (d + 1) × ℝ,
            (∫ x, ∫ y, g x p.1 p.2 * g y p.1 p.2 ∂σ ∂σ) =
            ∫ xy : Euc (d + 1) × Euc (d + 1), g xy.1 p.1 p.2 * g xy.2 p.1 p.2 ∂(σ.prod σ) := fun p =>
          (integral_prod (fun xy : Euc (d + 1) × Euc (d + 1) => g xy.1 p.1 p.2 * g xy.2 p.1 p.2) (by
            refine Integrable.mono' (integrable_const 1) ?_ (Filter.Eventually.of_forall fun xy => ?_)
            · exact ((hmeas_g.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_const)).mul
                (hmeas_g.comp ((measurable_snd.prodMk measurable_const).prodMk measurable_const))).aestronglyMeasurable
            · rw [norm_mul]; nlinarith [hbd_g xy.1 p.1 p.2, hbd_g xy.2 p.1 p.2,
                norm_nonneg (g xy.1 p.1 p.2), norm_nonneg (g xy.2 p.1 p.2)])).symm
        calc (∫ z, (∫ t, ∫ x, ∫ y, g x z t * g y z t ∂σ ∂σ ∂μI) ∂σ)
            = ∫ p : Euc (d + 1) × ℝ,
                ∫ xy : Euc (d + 1) × Euc (d + 1), g xy.1 p.1 p.2 * g xy.2 p.1 p.2 ∂(σ.prod σ)
                ∂(σ.prod μI) := by
              rw [integral_prod _ hint4.integral_prod_left]
              refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
              refine integral_congr_ae (Filter.Eventually.of_forall fun t => h1 (z, t))
          _ = ∫ xy : Euc (d + 1) × Euc (d + 1),
                ∫ p : Euc (d + 1) × ℝ, g xy.1 p.1 p.2 * g xy.2 p.1 p.2 ∂(σ.prod μI)
                ∂(σ.prod σ) := integral_integral_swap hint4
          _ = ∫ x, ∫ y, (∫ z, (∫ t, g x z t * g y z t ∂μI) ∂σ) ∂σ ∂σ := by
              rw [integral_prod _ hint4.integral_prod_right]
              refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
              refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
              exact integral_prod _ (by
                refine Integrable.mono' (integrable_const 1) ?_ (Filter.Eventually.of_forall fun p => ?_)
                · exact ((hmeas_g.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)).mul
                    (hmeas_g.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd))).aestronglyMeasurable
                · rw [norm_mul]; nlinarith [hbd_g x p.1 p.2, hbd_g y p.1 p.2,
                    norm_nonneg (g x p.1 p.2), norm_nonneg (g y p.1 p.2)])
      rw [hstep]
      have hae_x : ∀ᵐ x ∂σ,
          (∫ y, (∫ z, (∫ t, g x z t * g y z t ∂μI) ∂σ) ∂σ) =
          1 - stolarskyKappa d * contRieszEnergy σ (-1) := by
        filter_upwards [hae_sph] with x hx
        have hae_y : ∀ᵐ y ∂σ,
            (∫ z, (∫ t, g x z t * g y z t ∂μI) ∂σ) = 1 - stolarskyKappa d * ‖x - y‖ :=
          hae_sph.mono fun y hy => cap_kernel_integral d σ hd hsupp hrot x y hx hy
        rw [integral_congr_ae hae_y]
        have hint_norm : Integrable (fun y : Euc (d + 1) => ‖x - y‖) σ := by
          refine Integrable.mono' (integrable_const 2) (by fun_prop) ?_
          filter_upwards [hae_sph] with y hy
          have hx' : ‖x‖ = 1 := by simpa [unitSphere, Metric.mem_sphere, dist_zero_right] using hx
          have hy' : ‖y‖ = 1 := by simpa [unitSphere, Metric.mem_sphere, dist_zero_right] using hy
          rw [Real.norm_of_nonneg (norm_nonneg _)]
          calc ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le _ _
            _ = 2 := by rw [hx', hy']; norm_num
        rw [integral_sub (integrable_const 1) (hint_norm.const_mul _),
          integral_const, probReal_univ, one_smul, integral_const_mul, hpot_const x hx]
      rw [integral_congr_ae hae_x, integral_const, probReal_univ, one_smul]
    rw [hrew, hsplit_sq, hT1, hT2, hT3]
    ring
  refine ⟨hid X, ?_⟩
  -- Relate `optL2CapDiscrepancySq` and `optRieszEnergy (unitSphere d) (-1) N`
  have hkap_pos : 0 < stolarskyKappa d := by
    unfold stolarskyKappa
    exact div_pos (Real.Gamma_pos_of_pos (by positivity))
      (mul_pos (mul_pos (by exact_mod_cast (by omega : 0 < d)) (Real.sqrt_pos.mpr Real.pi_pos))
        (Real.Gamma_pos_of_pos (by positivity)))
  have hopt_riesz : optRieszEnergy (unitSphere d) (-1) N =
      sSup { E : ℝ | ∃ Y : Config (unitSphere d) N, E = rieszEnergy (-1) Y.1 } := by
    unfold optRieszEnergy; simp
  let S_E : Set ℝ := { E : ℝ | ∃ Y : Config (unitSphere d) N, E = rieszEnergy (-1) Y.1 }
  let S_D : Set ℝ := { D : ℝ | ∃ Y : Config (unitSphere d) N, D = l2CapDiscrepancySq d σ Y.1 }
  have hS_E_ne : S_E.Nonempty := ⟨rieszEnergy (-1) X.1, X, rfl⟩
  have hS_D_ne : S_D.Nonempty := ⟨l2CapDiscrepancySq d σ X.1, X, rfl⟩
  have hS_E_bdd : BddAbove S_E := by
    refine ⟨(N : ℝ) ^ 2 * 2, ?_⟩
    rintro _ ⟨Y, rfl⟩
    unfold rieszEnergy
    have hle : ∀ i j : Fin N, (if i = j then (0 : ℝ) else ‖Y.1 i - Y.1 j‖ ^ (-(-1 : ℝ))) ≤ 2 := by
      intro i j
      by_cases hij : i = j
      · simp [hij]
      · simp only [hij, ↓reduceIte, neg_neg, Real.rpow_one]
        have hi : ‖Y.1 i‖ = 1 := by simpa [unitSphere, Metric.mem_sphere, dist_zero_right] using Y.2.1 i
        have hj : ‖Y.1 j‖ = 1 := by simpa [unitSphere, Metric.mem_sphere, dist_zero_right] using Y.2.1 j
        calc ‖Y.1 i - Y.1 j‖ ≤ ‖Y.1 i‖ + ‖Y.1 j‖ := norm_sub_le _ _
          _ = 2 := by rw [hi, hj]; norm_num
    calc ∑ i : Fin N, ∑ j : Fin N, (if i = j then (0 : ℝ) else ‖Y.1 i - Y.1 j‖ ^ (-(-1 : ℝ)))
        ≤ ∑ _i : Fin N, ∑ _j : Fin N, (2 : ℝ) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hle i j
      _ = (N : ℝ) ^ 2 * 2 := by simp [sq]; ring
  have hS_D_bdd : BddBelow S_D := by
    refine ⟨0, ?_⟩
    rintro _ ⟨Y, rfl⟩
    unfold l2CapDiscrepancySq
    exact integral_nonneg fun z => setIntegral_nonneg measurableSet_Icc fun t _ => sq_nonneg _
  have hopt_eq : optL2CapDiscrepancySq d σ N =
      stolarskyKappa d * (contRieszEnergy σ (-1) - (1 / (N : ℝ) ^ 2) * optRieszEnergy (unitSphere d) (-1) N) := by
    unfold optL2CapDiscrepancySq
    rw [hopt_riesz]
    apply le_antisymm
    · have hle : ∀ E ∈ S_E,
          sInf S_D ≤ stolarskyKappa d * (contRieszEnergy σ (-1) - (1 / (N : ℝ) ^ 2) * E) := by
        rintro _ ⟨Y, rfl⟩
        rw [← hid Y]
        exact csInf_le hS_D_bdd ⟨Y, rfl⟩
      have hsup_le : sSup S_E ≤ (N : ℝ) ^ 2 * (contRieszEnergy σ (-1) - sInf S_D / stolarskyKappa d) := by
        refine csSup_le hS_E_ne fun E hE => ?_
        have h1 := hle E hE
        have h2 : sInf S_D / stolarskyKappa d ≤ contRieszEnergy σ (-1) - (1 / (N : ℝ) ^ 2) * E := by
          rwa [div_le_iff₀ hkap_pos, mul_comm]
        have h3 : (1 / (N : ℝ) ^ 2) * E ≤ contRieszEnergy σ (-1) - sInf S_D / stolarskyKappa d := by linarith
        have h4 := mul_le_mul_of_nonneg_left h3 (sq_nonneg (N : ℝ))
        have hlhs : (N : ℝ) ^ 2 * ((1 / (N : ℝ) ^ 2) * E) = E := by field_simp [hN_pos.ne']
        linarith
      have h5 : (1 / (N : ℝ) ^ 2) * sSup S_E ≤ contRieszEnergy σ (-1) - sInf S_D / stolarskyKappa d := by
        have := mul_le_mul_of_nonneg_left hsup_le (by positivity : (0 : ℝ) ≤ 1 / (N : ℝ) ^ 2)
        have hrhs : (1 / (N : ℝ) ^ 2) * ((N : ℝ) ^ 2 * (contRieszEnergy σ (-1) - sInf S_D / stolarskyKappa d)) =
            contRieszEnergy σ (-1) - sInf S_D / stolarskyKappa d := by field_simp [hN_pos.ne']
        linarith
      have h6 : sInf S_D / stolarskyKappa d ≤ contRieszEnergy σ (-1) - (1 / (N : ℝ) ^ 2) * sSup S_E := by linarith
      rwa [div_le_iff₀ hkap_pos, mul_comm] at h6
    · refine le_csInf hS_D_ne ?_
      rintro _ ⟨Y, rfl⟩
      rw [hid Y]
      have hle : rieszEnergy (-1) Y.1 ≤ sSup S_E := le_csSup hS_E_bdd ⟨Y, rfl⟩
      have hpos : 0 ≤ stolarskyKappa d * (1 / (N : ℝ) ^ 2) := by positivity
      nlinarith
  rw [hid X, hopt_eq]
  ring

/-! ### Part 5: `L^2` cap discrepancy optimality implies `s = -1` Riesz near-optimality -/

theorem t09_part5_discrepancy_to_near_optimal (d : ℕ) (Λ : UnitLattice d)
    (M : HomogeneousManifold d (d + 1)) (X : ∀ N : ℕ, Config M.carrier N)
    (hmag : IsMagicLattice d Λ) (_huo : GaussianUniversalOptimality Λ)
    (_huniq : d ≠ 2 → GaussianPeriodicUniqueness Λ)
    (hcarrier : M.carrier = unitSphere d)
    (hrot : ∀ U : Euc (d + 1) ≃ₗᵢ[ℝ] Euc (d + 1), Measure.map U M.probMeasure = M.probMeasure)
    (htend : Tendsto
      (fun N : ℕ =>
        (l2CapDiscrepancySq d M.probMeasure (X N).1 -
          optL2CapDiscrepancySq d M.probMeasure N) * (N : ℝ) ^ (1 + 1 / (d : ℝ)))
      atTop (nhds 0)) :
    NearOptimalRiesz M.carrier d (-1) X := by
  have hd : 2 ≤ d := by
    rcases eq_or_ne d 2 with rfl | h2
    · omega
    · rcases eq_or_ne d 8 with rfl | h8
      · omega
      · rcases eq_or_ne d 24 with rfl | h24
        · omega
        · cases d with
          | zero => simp [IsMagicLattice] at hmag
          | succ n =>
            unfold IsMagicLattice at hmag
            split at hmag <;> first | exact False.elim hmag | omega
  have hprob : IsProbabilityMeasure M.probMeasure := by
    refine ⟨?_⟩
    unfold HomogeneousManifold.probMeasure
    rw [Measure.smul_apply, smul_eq_mul]
    have huniv : M.volMeasure Set.univ = ENNReal.ofReal M.vol := by
      have h1 : M.volMeasure Set.univ = M.volMeasure M.carrier + M.volMeasure M.carrierᶜ := by
        rw [← measure_union disjoint_compl_right M.isCompact.isClosed.measurableSet.compl,
          Set.union_compl_self]
      rw [h1, M.vol_eq, M.vol_compl_zero, add_zero]
    rw [huniv, ENNReal.inv_mul_cancel (by simp [M.vol_pos]) ENNReal.ofReal_ne_top]
  have hsupp : M.probMeasure (unitSphere d)ᶜ = 0 := by
    rw [← hcarrier]
    unfold HomogeneousManifold.probMeasure
    rw [Measure.smul_apply, M.vol_compl_zero, smul_zero]
  have hkap_pos : 0 < stolarskyKappa d := by
    unfold stolarskyKappa
    exact div_pos (Real.Gamma_pos_of_pos (by positivity))
      (mul_pos (mul_pos (by exact_mod_cast (by omega : 0 < d)) (Real.sqrt_pos.mpr Real.pi_pos))
        (Real.Gamma_pos_of_pos (by positivity)))
  have hne_d : (-1 : ℝ) ≠ (d : ℝ) := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  unfold NearOptimalRiesz
  simp only [hne_d, ↓reduceIte]
  have hscaled : Tendsto (fun N : ℕ =>
      -(1 / stolarskyKappa d) *
        ((l2CapDiscrepancySq d M.probMeasure (X N).1 -
          optL2CapDiscrepancySq d M.probMeasure N) * (N : ℝ) ^ (1 + 1 / (d : ℝ))))
      atTop (nhds 0) := by
    simpa using htend.const_mul (-(1 / stolarskyKappa d))
  refine hscaled.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with N hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  let X' : Config (unitSphere d) N := ⟨(X N).1, fun i => hcarrier ▸ (X N).2.1 i, (X N).2.2⟩
  have hst := (t09_part4_stolarsky d M.probMeasure hd hsupp hrot N X' hN).2
  have hopt_eq : optRieszEnergy M.carrier (-1) N = optRieszEnergy (unitSphere d) (-1) N := by
    rw [hcarrier]
  have hE_eq : rieszEnergy (-1) X'.1 = rieszEnergy (-1) (X N).1 := rfl
  have hD_eq : l2CapDiscrepancySq d M.probMeasure X'.1 = l2CapDiscrepancySq d M.probMeasure (X N).1 := rfl
  rw [hopt_eq, ← hD_eq, hst, hE_eq]
  have hexp : (N : ℝ) ^ (1 + 1 / (d : ℝ)) / (N : ℝ) ^ 2 = ((N : ℝ) ^ (1 + (-1 : ℝ) / (d : ℝ)))⁻¹ := by
    rw [← Real.rpow_natCast (N : ℝ) 2, ← Real.rpow_sub hN_pos, ← Real.rpow_neg hN_pos.le]
    congr 1; push_cast; ring
  calc -(1 / stolarskyKappa d) *
        (stolarskyKappa d / (N : ℝ) ^ 2 *
          (optRieszEnergy (unitSphere d) (-1) N - rieszEnergy (-1) (X N).1) *
          (N : ℝ) ^ (1 + 1 / (d : ℝ)))
      = (rieszEnergy (-1) (X N).1 - optRieszEnergy (unitSphere d) (-1) N) *
          ((N : ℝ) ^ (1 + 1 / (d : ℝ)) / (N : ℝ) ^ 2) := by
          field_simp [hkap_pos.ne', hN_pos.ne']; ring
    _ = (rieszEnergy (-1) (X N).1 - optRieszEnergy (unitSphere d) (-1) N) /
          (N : ℝ) ^ (1 + (-1 : ℝ) / (d : ℝ)) := by
          rw [hexp, ← div_eq_mul_inv]

/-! ### Part 1: Gruber's hexagonal crystallization from Target 08 (Corollary 6.8, eqs. 1.9, 6.24) -/

private lemma hexMinDist_pos : 0 < hexMinDist := by
  unfold hexMinDist
  exact Real.sqrt_pos.mpr (div_pos two_pos (Real.sqrt_pos.mpr (by norm_num)))

private def a2Cycle : Fin 6 → (Fin 2 → ℤ)
  | ⟨0, _⟩ => ![1, 0]
  | ⟨1, _⟩ => ![0, 1]
  | ⟨2, _⟩ => ![-1, 1]
  | ⟨3, _⟩ => ![-1, 0]
  | ⟨4, _⟩ => ![0, -1]
  | ⟨5, _⟩ => ![1, -1]

private lemma a2Cycle_injective : Function.Injective a2Cycle := by
  intro k₁ k₂ h
  fin_cases k₁ <;> fin_cases k₂ <;> first
    | rfl
    | (exfalso
       have h0 := congr_fun h 0
       have h1 := congr_fun h 1
       simp [a2Cycle] at h0 h1)

private lemma a2Cycle_ne_zero (k : Fin 6) : a2Cycle k ≠ 0 := by
  fin_cases k <;> intro h <;>
    (have h0 := congr_fun h 0; have h1 := congr_fun h 1; simp [a2Cycle] at h0 h1)

private lemma euc_ofLp_symm_apply (f : Fin 2 → ℝ) (i : Fin 2) :
    ((EuclideanSpace.equiv (Fin 2) ℝ).symm f).ofLp i = f i := rfl

private lemma triangularLattice_point_sub (n₁ n₂ : Fin 2 → ℤ) :
    triangularLattice.point n₁ - triangularLattice.point n₂ =
      triangularLattice.point (n₁ - n₂) := by
  ext i
  simp only [UnitLattice.point, PiLp.sub_apply, euc_ofLp_symm_apply,
    Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.sub_apply, Int.cast_sub]
  ring

private lemma triangularLattice_point_norm_sq (n : Fin 2 → ℤ) :
    ‖triangularLattice.point n‖ ^ 2 =
      hexMinDist ^ 2 * ((n 0 : ℝ) ^ 2 + (n 0 : ℝ) * (n 1 : ℝ) + (n 1 : ℝ) ^ 2) := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [UnitLattice.point, triangularLattice, triangularBasis,
    euc_ofLp_symm_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  have h00 : (!![hexMinDist, hexMinDist / 2; 0, hexMinDist * Real.sqrt 3 / 2] :
      Matrix (Fin 2) (Fin 2) ℝ) 0 0 = hexMinDist := rfl
  have h01 : (!![hexMinDist, hexMinDist / 2; 0, hexMinDist * Real.sqrt 3 / 2] :
      Matrix (Fin 2) (Fin 2) ℝ) 0 1 = hexMinDist / 2 := rfl
  have h10 : (!![hexMinDist, hexMinDist / 2; 0, hexMinDist * Real.sqrt 3 / 2] :
      Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0 := rfl
  have h11 : (!![hexMinDist, hexMinDist / 2; 0, hexMinDist * Real.sqrt 3 / 2] :
      Matrix (Fin 2) (Fin 2) ℝ) 1 1 = hexMinDist * Real.sqrt 3 / 2 := rfl
  rw [h00, h01, h10, h11]
  have hsq3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  nlinarith [hsq3, sq_nonneg (hexMinDist * (n 1 : ℝ))]

private lemma a2Cycle_norm (k : Fin 6) :
    ‖triangularLattice.point (a2Cycle k)‖ = hexMinDist := by
  have hsq : ‖triangularLattice.point (a2Cycle k)‖ ^ 2 = hexMinDist ^ 2 := by
    rw [triangularLattice_point_norm_sq]
    fin_cases k <;> simp [a2Cycle]
  nlinarith [norm_nonneg (triangularLattice.point (a2Cycle k)), hexMinDist_pos]

private lemma a2Cycle_diff_norm (k : Fin 6) :
    ‖triangularLattice.point (a2Cycle k) - triangularLattice.point (a2Cycle (k + 1))‖ =
      hexMinDist := by
  rw [triangularLattice_point_sub]
  have hsq : ‖triangularLattice.point (a2Cycle k - a2Cycle (k + 1))‖ ^ 2 = hexMinDist ^ 2 := by
    rw [triangularLattice_point_norm_sq]
    fin_cases k <;> simp [a2Cycle]
  nlinarith [norm_nonneg (triangularLattice.point (a2Cycle k - a2Cycle (k + 1))), hexMinDist_pos]

private lemma triangularLattice_shell_gap (n : Fin 2 → ℤ)
    (hn0 : n ≠ 0) (hn6 : ∀ k : Fin 6, n ≠ a2Cycle k) :
    Real.sqrt 3 * hexMinDist ≤ ‖triangularLattice.point n‖ := by
  set a : ℤ := n 0
  set b : ℤ := n 1
  have hq : (3 : ℤ) ≤ a ^ 2 + a * b + b ^ 2 := by
    by_contra hlt
    push Not at hlt
    have h4 : (2 * a + b) ^ 2 + 3 * b ^ 2 ≤ 8 := by nlinarith
    have h4' : (2 * b + a) ^ 2 + 3 * a ^ 2 ≤ 8 := by nlinarith
    have hb1 : -1 ≤ b := by nlinarith [sq_nonneg (2 * a + b)]
    have hb2 : b ≤ 1 := by nlinarith [sq_nonneg (2 * a + b)]
    have ha1 : -1 ≤ a := by nlinarith [sq_nonneg (2 * b + a)]
    have ha2 : a ≤ 1 := by nlinarith [sq_nonneg (2 * b + a)]
    have heq_fn : ∀ u v : ℤ, a = u → b = v → n = ![u, v] := by
      intro u v hu hv
      funext i; fin_cases i
      · exact hu
      · exact hv
    interval_cases a <;> interval_cases b
    · omega
    · exact hn6 3 (heq_fn (-1) 0 rfl rfl)
    · exact hn6 2 (heq_fn (-1) 1 rfl rfl)
    · exact hn6 4 (heq_fn 0 (-1) rfl rfl)
    · exact hn0 (by rw [heq_fn 0 0 rfl rfl]; funext i; fin_cases i <;> rfl)
    · exact hn6 1 (heq_fn 0 1 rfl rfl)
    · exact hn6 5 (heq_fn 1 (-1) rfl rfl)
    · exact hn6 0 (heq_fn 1 0 rfl rfl)
    · omega
  have hqR : (3 : ℝ) ≤ (a : ℝ) ^ 2 + (a : ℝ) * (b : ℝ) + (b : ℝ) ^ 2 := by
    exact_mod_cast hq
  have hsq : (Real.sqrt 3 * hexMinDist) ^ 2 ≤ ‖triangularLattice.point n‖ ^ 2 := by
    rw [triangularLattice_point_norm_sq, mul_pow, Real.sq_sqrt (by norm_num)]
    nlinarith [sq_nonneg hexMinDist]
  have hnn : 0 ≤ Real.sqrt 3 * hexMinDist := mul_nonneg (Real.sqrt_nonneg 3) hexMinDist_pos.le
  nlinarith [norm_nonneg (triangularLattice.point n)]

private lemma microScale_mul_gruberSpacing (A : ℝ) (hA : 0 < A) (N : ℕ) (hN : 0 < N) :
    microScale A 2 N * gruberSpacing A N = hexMinDist := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hsq3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hR_eq : microScale A 2 N = Real.sqrt ((N : ℝ) / A) := by
    unfold microScale
    rw [Real.sqrt_eq_rpow]
    norm_num
  rw [hR_eq]
  unfold gruberSpacing hexMinDist
  rw [← Real.sqrt_mul (div_nonneg hNpos.le hA.le)]
  congr 1
  field_simp [hA.ne', hNpos.ne', hsq3.ne']

private lemma tendsto_microScale_atTop (A : ℝ) (hA : 0 < A) :
    Tendsto (fun N : ℕ => microScale A 2 N) atTop atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro b
  refine ⟨Nat.ceil (A * (max b 0) ^ 2) + 1, fun N hN => ?_⟩
  have hNge : A * (max b 0) ^ 2 ≤ (N : ℝ) := by
    have h1 : Nat.ceil (A * (max b 0) ^ 2) ≤ N := le_trans (Nat.le_succ _) hN
    exact le_trans (Nat.le_ceil _) (Nat.cast_le.mpr h1)
  have hdiv : (max b 0) ^ 2 ≤ (N : ℝ) / A := (le_div_iff₀ hA).mpr (by linarith)
  have hR_eq : microScale A 2 N = Real.sqrt ((N : ℝ) / A) := by
    unfold microScale; rw [Real.sqrt_eq_rpow]; norm_num
  rw [hR_eq]
  calc b ≤ max b 0 := le_max_left _ _
    _ = Real.sqrt ((max b 0) ^ 2) := (Real.sqrt_sq (le_max_right _ _)).symm
    _ ≤ Real.sqrt ((N : ℝ) / A) := Real.sqrt_le_sqrt hdiv

/-- Target 09 Part 1 from Target 08's local `A_2` crystallization on a 2-manifold. -/
theorem t09_part1_of_t08 (m : ℕ) (M : HomogeneousManifold 2 m) (X : ∀ N : ℕ, Config M.carrier N)
    (ht08 :
      ∃ (T δ : ℕ → ℝ) (E : ∀ N : ℕ, Finset (Fin N)),
        Tendsto T atTop atTop ∧
        (∀ N : ℕ, T N ∉ triangularLattice.shellRadii) ∧
        Tendsto (fun N : ℕ => T N / Real.sqrt (microScale M.vol 2 N)) atTop (nhds 0) ∧
        Tendsto δ atTop (nhds 0) ∧
        (∀ N : ℕ, 0 < δ N) ∧
        Tendsto (fun N : ℕ => ((E N).card : ℝ) / (N : ℝ)) atTop (nhds 0) ∧
        ∀ᶠ N : ℕ in atTop, ∀ i : Fin N, i ∉ E N →
          M.intrinsicWindowIdx (X N).1 (T N) i = M.chordalWindowIdx (X N).1 (T N) i ∧
          (∀ j ∈ M.intrinsicWindowIdx (X N).1 (T N) i,
            (M.geodDist ((X N).1 i) ((X N).1 j)).toReal < T N / microScale M.vol 2 N ∧
            microScale M.vol 2 N * ‖(X N).1 i - (X N).1 j‖ < T N) ∧
          ∃ (O : Euc 2 ≃ₗᵢ[ℝ] Euc 2) (φ : Fin N → (Fin 2 → ℤ)),
            φ i = 0 ∧
            Set.InjOn φ (M.intrinsicWindowIdx (X N).1 (T N) i : Set (Fin N)) ∧
            φ '' (M.intrinsicWindowIdx (X N).1 (T N) i : Set (Fin N)) =
              { n : Fin 2 → ℤ | ‖triangularLattice.point n‖ ≤ T N } ∧
            ∀ j ∈ M.intrinsicWindowIdx (X N).1 (T N) i,
              ‖microScale M.vol 2 N • M.invExp ((X N).1 i) ((X N).1 j) -
                O (triangularLattice.point (φ j))‖ ≤ δ N ∧
              ‖microScale M.vol 2 N • M.tanProj ((X N).1 i) ((X N).1 j - (X N).1 i) -
                O (triangularLattice.point (φ j))‖ ≤ δ N) :
    ∃ (ε : ℕ → ℝ) (E : ∀ N : ℕ, Finset (Fin N)),
      Tendsto ε atTop (nhds 0) ∧ (∀ N : ℕ, 0 < ε N) ∧
      Tendsto (fun N : ℕ => ((E N).card : ℝ) / (N : ℝ)) atTop (nhds 0) ∧
      ∀ᶠ N : ℕ in atTop, ∀ i : Fin N, i ∉ E N →
        IsGruberGoodPair M.geodDist (fun x y => ‖x - y‖) (X N).1
          (gruberSpacing M.vol N) (ε N) i := by
  obtain ⟨T, δ, E, hT_top, _hT_shell, hT_sqrt, hδ_zero, hδ_pos, hE_zero, hmain⟩ := ht08
  have hℓ_pos : 0 < hexMinDist := hexMinDist_pos
  obtain ⟨C_rec, N_rec, hC_rec_pos, hrec⟩ :=
    M.normal_coord_recenter (2 * hexMinDist) (2 * hexMinDist) (by positivity) (by positivity)
  let R : ℕ → ℝ := fun N => microScale M.vol 2 N
  have hR_top : Tendsto R atTop atTop := tendsto_microScale_atTop M.vol M.vol_pos
  let ε : ℕ → ℝ := fun N =>
    (2 * δ N + C_rec / max (R N) 1 +
      M.chordGeodConst * (2 * hexMinDist) ^ 3 / (max (R N) 1) ^ 2) / hexMinDist
  have hε_pos : ∀ N : ℕ, 0 < ε N := fun N => by
    have hmax_pos : (0 : ℝ) < max (R N) 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hδN : 0 < δ N := hδ_pos N
    have hcg : 0 < M.chordGeodConst := M.chordGeodConst_pos
    exact div_pos (by positivity) hℓ_pos
  have hmax_top : Tendsto (fun N : ℕ => max (R N) 1) atTop atTop :=
    Filter.tendsto_atTop_mono (fun N => le_max_left (R N) 1) hR_top
  have hinv_zero : Tendsto (fun N : ℕ => (max (R N) 1)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp hmax_top
  have hε_zero : Tendsto ε atTop (nhds 0) := by
    have h1 : Tendsto (fun N : ℕ => 2 * δ N) atTop (nhds 0) := by
      simpa using hδ_zero.const_mul 2
    have h2 : Tendsto (fun N : ℕ => C_rec / max (R N) 1) atTop (nhds 0) := by
      simpa [div_eq_mul_inv] using hinv_zero.const_mul C_rec
    have h3 : Tendsto (fun N : ℕ =>
        M.chordGeodConst * (2 * hexMinDist) ^ 3 / (max (R N) 1) ^ 2) atTop (nhds 0) := by
      have hsq_inv : Tendsto (fun N : ℕ => ((max (R N) 1) ^ 2)⁻¹) atTop (nhds 0) := by
        have := hinv_zero.mul hinv_zero
        simpa [sq, mul_inv] using this
      simpa [div_eq_mul_inv] using hsq_inv.const_mul (M.chordGeodConst * (2 * hexMinDist) ^ 3)
    have hsum := (h1.add h2).add h3
    simpa [ε] using hsum.div_const hexMinDist
  refine ⟨ε, E, hε_zero, hε_pos, hE_zero, ?_⟩
  -- Eventual thresholds on N, R N, T N, δ N, and ε N
  have hT_over_R : Tendsto (fun N : ℕ => T N / R N) atTop (nhds 0) := by
    have hsqrt_inv : Tendsto (fun N : ℕ => (Real.sqrt (R N))⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hR_top)
    have hprod := hT_sqrt.mul hsqrt_inv
    rw [mul_zero] at hprod
    refine hprod.congr' ?_
    filter_upwards [hR_top.eventually_ge_atTop 1] with N hRN
    have hRnn : 0 ≤ R N := le_trans zero_le_one hRN
    rw [div_eq_mul_inv, mul_assoc, ← mul_inv, Real.mul_self_sqrt hRnn, div_eq_mul_inv]
  have hEv_N : ∀ᶠ N : ℕ in atTop, max 2 N_rec ≤ N := eventually_ge_atTop (max 2 N_rec)
  have hEv_R : ∀ᶠ N : ℕ in atTop,
      max 1 (max (2 * hexMinDist / M.shortChordRadius) (2 * hexMinDist / M.injRadius)) ≤ R N :=
    hR_top.eventually_ge_atTop _
  have hEv_T : ∀ᶠ N : ℕ in atTop, 2 * hexMinDist ≤ T N :=
    hT_top.eventually_ge_atTop (2 * hexMinDist)
  have hEv_TR : ∀ᶠ N : ℕ in atTop, T N / R N < M.injRadius :=
    hT_over_R.eventually (gt_mem_nhds M.injRadius_pos)
  have hEv_δ : ∀ᶠ N : ℕ in atTop, δ N < (1 / 20 : ℝ) * hexMinDist :=
    hδ_zero.eventually (gt_mem_nhds (by positivity))
  have hEv_ε : ∀ᶠ N : ℕ in atTop, ε N < (1 / 20 : ℝ) :=
    hε_zero.eventually (gt_mem_nhds (by norm_num))
  have hEv_cg : ∀ᶠ N : ℕ in atTop,
      M.chordGeodConst * (2 * hexMinDist) ^ 3 / (R N) ^ 2 < (1 / 10 : ℝ) * hexMinDist := by
    have ht : Tendsto (fun N : ℕ =>
        M.chordGeodConst * (2 * hexMinDist) ^ 3 / (R N) ^ 2) atTop (nhds 0) := by
      have hRinv : Tendsto (fun N : ℕ => (R N)⁻¹) atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp hR_top
      have hsq : Tendsto (fun N : ℕ => ((R N) ^ 2)⁻¹) atTop (nhds 0) := by
        simpa [sq, mul_inv] using hRinv.mul hRinv
      simpa [div_eq_mul_inv] using hsq.const_mul (M.chordGeodConst * (2 * hexMinDist) ^ 3)
    exact ht.eventually (gt_mem_nhds (by positivity))
  filter_upwards [hmain, hEv_N, hEv_R, hEv_T, hEv_TR, hEv_δ, hEv_ε, hEv_cg] with
    N hmainN hN_ge hR_ge hT_ge hTR_lt hδ_lt hε_lt hcg_lt
  intro i hi
  have hN_pos : 0 < N := lt_of_lt_of_le (by norm_num) (le_trans (le_max_left _ _) hN_ge)
  have hN_rec : N_rec ≤ N := le_trans (le_max_right _ _) hN_ge
  have hR_ge1 : 1 ≤ R N := le_trans (le_max_left _ _) hR_ge
  have hR_pos : 0 < R N := lt_of_lt_of_le zero_lt_one hR_ge1
  have hmax_eq : max (R N) 1 = R N := max_eq_left hR_ge1
  have hR_sc : 2 * hexMinDist / R N ≤ M.shortChordRadius := by
    have h1 : 2 * hexMinDist / M.shortChordRadius ≤ R N :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hR_ge)
    rw [div_le_iff₀ hR_pos]
    have := (div_le_iff₀ M.shortChordRadius_pos).mp h1
    linarith
  have hR_inj : 2 * hexMinDist / R N ≤ M.injRadius := by
    have h1 : 2 * hexMinDist / M.injRadius ≤ R N :=
      le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hR_ge)
    rw [div_le_iff₀ hR_pos]
    have := (div_le_iff₀ M.injRadius_pos).mp h1
    linarith
  set σ : ℝ := gruberSpacing M.vol N
  have hRσ : R N * σ = hexMinDist := microScale_mul_gruberSpacing M.vol M.vol_pos N hN_pos
  have hσ_pos : 0 < σ := by
    have : 0 < R N * σ := by rw [hRσ]; exact hℓ_pos
    exact pos_of_mul_pos_right this hR_pos.le
  obtain ⟨hwin_eq, hwin_strict, O, φ, hφi, hφ_inj, hφ_img, hφ_approx⟩ := hmainN i hi
  -- Pull back the 6 cyclic A_2 nearest neighbors via the bijection φ
  have hnbr_exists : ∀ k : Fin 6,
      ∃ j ∈ M.intrinsicWindowIdx (X N).1 (T N) i, φ j = a2Cycle k := by
    intro k
    have hmem : a2Cycle k ∈ { n : Fin 2 → ℤ | ‖triangularLattice.point n‖ ≤ T N } := by
      show ‖triangularLattice.point (a2Cycle k)‖ ≤ T N
      rw [a2Cycle_norm k]
      linarith
    rw [← hφ_img] at hmem
    obtain ⟨j, hj, hφj⟩ := hmem
    exact ⟨j, hj, hφj⟩
  choose nbr hnbr_win hnbr_φ using hnbr_exists
  -- Helper: scaled geodesic distance equals ‖R • invExp (x i) (x j)‖ inside the window
  have hgeod_eq_norm : ∀ j ∈ M.intrinsicWindowIdx (X N).1 (T N) i,
      M.geodDist ((X N).1 i) ((X N).1 j) ≠ ⊤ ∧
      (M.geodDist ((X N).1 i) ((X N).1 j)).toReal < M.injRadius ∧
      R N * (M.geodDist ((X N).1 i) ((X N).1 j)).toReal =
        ‖R N • M.invExp ((X N).1 i) ((X N).1 j)‖ := by
    intro j hj
    have hj_mem := (Finset.mem_filter.mp hj).2
    have hlt_inj : (M.geodDist ((X N).1 i) ((X N).1 j)).toReal < M.injRadius :=
      lt_trans (hwin_strict j hj).1 hTR_lt
    refine ⟨hj_mem.1, hlt_inj, ?_⟩
    rw [norm_smul, Real.norm_of_nonneg hR_pos.le,
      M.invExp_norm ((X N).1 i) ((X N).2.1 i) ((X N).1 j) ((X N).2.1 j) hj_mem.1 hlt_inj.le]
  -- Helper: |R * geod(x i, x j) - ‖Λ(φ j)‖| ≤ δ N for j in the window
  have hgeod_approx : ∀ j ∈ M.intrinsicWindowIdx (X N).1 (T N) i,
      |R N * (M.geodDist ((X N).1 i) ((X N).1 j)).toReal -
        ‖triangularLattice.point (φ j)‖| ≤ δ N := by
    intro j hj
    have hgn := (hgeod_eq_norm j hj).2.2
    rw [hgn]
    have hO : ‖O (triangularLattice.point (φ j))‖ = ‖triangularLattice.point (φ j)‖ :=
      O.norm_map _
    rw [← hO]
    exact le_trans (abs_norm_sub_norm_le _ _) (hφ_approx j hj).1
  -- Helper: chordal vs geodesic comparison for any pair with geodDist ≤ 2 ℓ / R
  have hgeod_chord_gap : ∀ a b : Fin N,
      M.geodDist ((X N).1 a) ((X N).1 b) ≠ ⊤ →
      R N * (M.geodDist ((X N).1 a) ((X N).1 b)).toReal ≤ 2 * hexMinDist →
      0 ≤ R N * (M.geodDist ((X N).1 a) ((X N).1 b)).toReal - R N * ‖(X N).1 a - (X N).1 b‖ ∧
      R N * (M.geodDist ((X N).1 a) ((X N).1 b)).toReal - R N * ‖(X N).1 a - (X N).1 b‖ ≤
        M.chordGeodConst * (2 * hexMinDist) ^ 3 / (R N) ^ 2 := by
    intro a b hne hle
    have hle_gd : ‖(X N).1 a - (X N).1 b‖ ≤ (M.geodDist ((X N).1 a) ((X N).1 b)).toReal :=
      M.norm_le_geodDist _ ((X N).2.1 a) _ ((X N).2.1 b) hne
    have hgd_le : (M.geodDist ((X N).1 a) ((X N).1 b)).toReal ≤ 2 * hexMinDist / R N :=
      (le_div_iff₀ hR_pos).mpr (by linarith)
    have hchord_sc : ‖(X N).1 a - (X N).1 b‖ ≤ M.shortChordRadius :=
      le_trans hle_gd (le_trans hgd_le hR_sc)
    have hcg := (M.chord_to_geod _ ((X N).2.1 a) _ ((X N).2.1 b) hchord_sc).2
    refine ⟨by nlinarith, ?_⟩
    have hcube : ‖(X N).1 a - (X N).1 b‖ ^ 3 ≤ (2 * hexMinDist / R N) ^ 3 :=
      pow_le_pow_left₀ (norm_nonneg _) (le_trans hle_gd hgd_le) 3
    have hdiff : (M.geodDist ((X N).1 a) ((X N).1 b)).toReal - ‖(X N).1 a - (X N).1 b‖ ≤
        M.chordGeodConst * (2 * hexMinDist / R N) ^ 3 := by
      have h1 : (M.geodDist ((X N).1 a) ((X N).1 b)).toReal - ‖(X N).1 a - (X N).1 b‖ ≤
          M.chordGeodConst * ‖(X N).1 a - (X N).1 b‖ ^ 3 := by
        nlinarith [M.chordGeodConst_pos]
      exact le_trans h1 (mul_le_mul_of_nonneg_left hcube M.chordGeodConst_pos.le)
    calc R N * (M.geodDist ((X N).1 a) ((X N).1 b)).toReal - R N * ‖(X N).1 a - (X N).1 b‖
        = R N * ((M.geodDist ((X N).1 a) ((X N).1 b)).toReal - ‖(X N).1 a - (X N).1 b‖) := by ring
      _ ≤ R N * (M.chordGeodConst * (2 * hexMinDist / R N) ^ 3) :=
          mul_le_mul_of_nonneg_left hdiff hR_pos.le
      _ = M.chordGeodConst * (2 * hexMinDist) ^ 3 / (R N) ^ 2 := by
          field_simp [hR_pos.ne']
  -- Check ε N * hexMinDist formula
  have hεℓ : ε N * hexMinDist =
      2 * δ N + C_rec / R N + M.chordGeodConst * (2 * hexMinDist) ^ 3 / (R N) ^ 2 := by
    simp only [ε, hmax_eq]
    field_simp [hℓ_pos.ne']
  -- Radial estimates for each neighbor k : Fin 6
  have hradial : ∀ k : Fin 6,
      M.geodDist ((X N).1 i) ((X N).1 (nbr k)) ≠ ⊤ ∧
      |(M.geodDist ((X N).1 i) ((X N).1 (nbr k))).toReal - σ| ≤ ε N * σ ∧
      |‖(X N).1 i - (X N).1 (nbr k)‖ - σ| ≤ ε N * σ := by
    intro k
    have hgn := hgeod_eq_norm (nbr k) (hnbr_win k)
    have hap := hgeod_approx (nbr k) (hnbr_win k)
    rw [hnbr_φ k, a2Cycle_norm k] at hap
    have hgd_le2 : R N * (M.geodDist ((X N).1 i) ((X N).1 (nbr k))).toReal ≤ 2 * hexMinDist := by
      have := (abs_le.mp hap).2
      linarith
    have hgap := hgeod_chord_gap i (nbr k) hgn.1 hgd_le2
    have hR_gd_err : |R N * (M.geodDist ((X N).1 i) ((X N).1 (nbr k))).toReal - hexMinDist| ≤
        ε N * hexMinDist := by
      have hC_nn : 0 ≤ C_rec / R N := div_nonneg hC_rec_pos.le hR_pos.le
      have hcg_nn : 0 ≤ M.chordGeodConst * (2 * hexMinDist) ^ 3 / (R N) ^ 2 := by
        have := M.chordGeodConst_pos; positivity
      rw [hεℓ]; linarith [hδ_pos N]
    have hR_ch_err : |R N * ‖(X N).1 i - (X N).1 (nbr k)‖ - hexMinDist| ≤ ε N * hexMinDist := by
      have hC_nn : 0 ≤ C_rec / R N := div_nonneg hC_rec_pos.le hR_pos.le
      rw [hεℓ, abs_le]
      have hap' := abs_le.mp hap
      constructor <;> linarith [hδ_pos N, hgap.1, hgap.2]
    refine ⟨hgn.1, ?_, ?_⟩
    · have h1 : R N * |(M.geodDist ((X N).1 i) ((X N).1 (nbr k))).toReal - σ| ≤
          R N * (ε N * σ) := by
        calc R N * |(M.geodDist ((X N).1 i) ((X N).1 (nbr k))).toReal - σ|
            = |R N * (M.geodDist ((X N).1 i) ((X N).1 (nbr k))).toReal - R N * σ| := by
                rw [← mul_sub, abs_mul, abs_of_pos hR_pos]
          _ = |R N * (M.geodDist ((X N).1 i) ((X N).1 (nbr k))).toReal - hexMinDist| := by
                rw [hRσ]
          _ ≤ ε N * hexMinDist := hR_gd_err
          _ = R N * (ε N * σ) := by rw [← hRσ]; ring
      exact le_of_mul_le_mul_left h1 hR_pos
    · have h1 : R N * |‖(X N).1 i - (X N).1 (nbr k)‖ - σ| ≤ R N * (ε N * σ) := by
        calc R N * |‖(X N).1 i - (X N).1 (nbr k)‖ - σ|
            = |R N * ‖(X N).1 i - (X N).1 (nbr k)‖ - R N * σ| := by
                rw [← mul_sub, abs_mul, abs_of_pos hR_pos]
          _ = |R N * ‖(X N).1 i - (X N).1 (nbr k)‖ - hexMinDist| := by rw [hRσ]
          _ ≤ ε N * hexMinDist := hR_ch_err
          _ = R N * (ε N * σ) := by rw [← hRσ]; ring
      exact le_of_mul_le_mul_left h1 hR_pos
  -- Consecutive edge estimates via M.normal_coord_recenter
  have hedge : ∀ k : Fin 6,
      M.geodDist ((X N).1 (nbr k)) ((X N).1 (nbr (k + 1))) ≠ ⊤ ∧
      |(M.geodDist ((X N).1 (nbr k)) ((X N).1 (nbr (k + 1)))).toReal - σ| ≤ ε N * σ ∧
      |‖(X N).1 (nbr k) - (X N).1 (nbr (k + 1))‖ - σ| ≤ ε N * σ := by
    intro k
    have hgn_k := hgeod_eq_norm (nbr k) (hnbr_win k)
    have hgn_k1 := hgeod_eq_norm (nbr (k + 1)) (hnbr_win (k + 1))
    have hap_k := hφ_approx (nbr k) (hnbr_win k)
    have hap_k1 := hφ_approx (nbr (k + 1)) (hnbr_win (k + 1))
    have hnorm_k_le : ‖R N • M.invExp ((X N).1 i) ((X N).1 (nbr k))‖ ≤ 2 * hexMinDist := by
      have h1 := hgeod_approx (nbr k) (hnbr_win k)
      rw [hnbr_φ k, a2Cycle_norm k, hgn_k.2.2] at h1
      linarith [(abs_le.mp h1).2]
    have hnorm_k1_le : ‖R N • M.invExp ((X N).1 i) ((X N).1 (nbr (k + 1)))‖ ≤
        2 * hexMinDist + 2 * (2 * hexMinDist) + 3 := by
      have h1 := hgeod_approx (nbr (k + 1)) (hnbr_win (k + 1))
      rw [hnbr_φ (k + 1), a2Cycle_norm (k + 1), hgn_k1.2.2] at h1
      linarith [(abs_le.mp h1).2]
    obtain ⟨P, hP⟩ := hrec N hN_rec ((X N).1 i) ((X N).2.1 i)
      ((X N).1 (nbr k)) ((X N).2.1 (nbr k)) hgn_k.1 hgn_k.2.1 hnorm_k_le
    obtain ⟨hgd_ne, hgd_lt, hrec_err⟩ :=
      hP ((X N).1 (nbr (k + 1))) ((X N).2.1 (nbr (k + 1))) hgn_k1.1 hgn_k1.2.1 hnorm_k1_le
    have hgd_norm : R N * (M.geodDist ((X N).1 (nbr k)) ((X N).1 (nbr (k + 1)))).toReal =
        ‖R N • M.invExp ((X N).1 (nbr k)) ((X N).1 (nbr (k + 1)))‖ := by
      rw [norm_smul, Real.norm_of_nonneg hR_pos.le,
        M.invExp_norm _ ((X N).2.1 (nbr k)) _ ((X N).2.1 (nbr (k + 1))) hgd_ne hgd_lt.le]
    let v_diff : Euc 2 :=
      O (triangularLattice.point (a2Cycle (k + 1))) - O (triangularLattice.point (a2Cycle k))
    have hv_diff_norm : ‖P v_diff‖ = hexMinDist := by
      rw [P.norm_map]
      show ‖O (triangularLattice.point (a2Cycle (k + 1))) -
        O (triangularLattice.point (a2Cycle k))‖ = hexMinDist
      rw [← map_sub, O.norm_map, norm_sub_rev, a2Cycle_diff_norm k]
    have hvec_err :
        ‖R N • M.invExp ((X N).1 (nbr k)) ((X N).1 (nbr (k + 1))) - P v_diff‖ ≤
          2 * δ N + C_rec / R N := by
      have hdecomp :
          R N • M.invExp ((X N).1 (nbr k)) ((X N).1 (nbr (k + 1))) - P v_diff =
          (R N • M.invExp ((X N).1 (nbr k)) ((X N).1 (nbr (k + 1))) -
            P (R N • M.invExp ((X N).1 i) ((X N).1 (nbr (k + 1))) -
               R N • M.invExp ((X N).1 i) ((X N).1 (nbr k)))) +
          P ((R N • M.invExp ((X N).1 i) ((X N).1 (nbr (k + 1))) -
              O (triangularLattice.point (a2Cycle (k + 1)))) -
             (R N • M.invExp ((X N).1 i) ((X N).1 (nbr k)) -
              O (triangularLattice.point (a2Cycle k)))) := by
        rw [map_sub, map_sub, map_sub]
        simp only [map_sub]
        abel
      rw [hdecomp]
      calc _ ≤ ‖R N • M.invExp ((X N).1 (nbr k)) ((X N).1 (nbr (k + 1))) -
                  P (R N • M.invExp ((X N).1 i) ((X N).1 (nbr (k + 1))) -
                     R N • M.invExp ((X N).1 i) ((X N).1 (nbr k)))‖ +
                ‖P ((R N • M.invExp ((X N).1 i) ((X N).1 (nbr (k + 1))) -
                    O (triangularLattice.point (a2Cycle (k + 1)))) -
                   (R N • M.invExp ((X N).1 i) ((X N).1 (nbr k)) -
                    O (triangularLattice.point (a2Cycle k))))‖ := norm_add_le _ _
        _ ≤ C_rec / R N +
              (‖R N • M.invExp ((X N).1 i) ((X N).1 (nbr (k + 1))) -
                  O (triangularLattice.point (a2Cycle (k + 1)))‖ +
               ‖R N • M.invExp ((X N).1 i) ((X N).1 (nbr k)) -
                  O (triangularLattice.point (a2Cycle k))‖) := by
            gcongr
            rw [P.norm_map]
            exact norm_sub_le _ _
        _ ≤ C_rec / R N + (δ N + δ N) := by
            have h1 := hap_k1.1; rw [hnbr_φ (k + 1)] at h1
            have h2 := hap_k.1; rw [hnbr_φ k] at h2
            linarith
        _ = 2 * δ N + C_rec / R N := by ring
    have hR_gd_core :
        |R N * (M.geodDist ((X N).1 (nbr k)) ((X N).1 (nbr (k + 1)))).toReal - hexMinDist| ≤
          2 * δ N + C_rec / R N := by
      rw [hgd_norm, ← hv_diff_norm]
      exact le_trans (abs_norm_sub_norm_le _ _) hvec_err
    have hgd_le2 :
        R N * (M.geodDist ((X N).1 (nbr k)) ((X N).1 (nbr (k + 1)))).toReal ≤ 2 * hexMinDist := by
      have h1 := (abs_le.mp hR_gd_core).2
      have hcg_nn : 0 ≤ M.chordGeodConst * (2 * hexMinDist) ^ 3 / (R N) ^ 2 := by
        have := M.chordGeodConst_pos; positivity
      have h2 : 2 * δ N + C_rec / R N ≤ ε N * hexMinDist := by rw [hεℓ]; linarith
      nlinarith
    have hgap := hgeod_chord_gap (nbr k) (nbr (k + 1)) hgd_ne hgd_le2
    have hR_gd_err :
        |R N * (M.geodDist ((X N).1 (nbr k)) ((X N).1 (nbr (k + 1)))).toReal - hexMinDist| ≤
          ε N * hexMinDist := by
      have hcg_nn : 0 ≤ M.chordGeodConst * (2 * hexMinDist) ^ 3 / (R N) ^ 2 := by
        have := M.chordGeodConst_pos; positivity
      rw [hεℓ]; linarith
    have hR_ch_err :
        |R N * ‖(X N).1 (nbr k) - (X N).1 (nbr (k + 1))‖ - hexMinDist| ≤ ε N * hexMinDist := by
      rw [hεℓ, abs_le]
      have hc := abs_le.mp hR_gd_core
      constructor <;> linarith [hgap.1, hgap.2]
    refine ⟨hgd_ne, ?_, ?_⟩
    · have h1 : R N * |(M.geodDist ((X N).1 (nbr k)) ((X N).1 (nbr (k + 1)))).toReal - σ| ≤
          R N * (ε N * σ) := by
        calc R N * |(M.geodDist ((X N).1 (nbr k)) ((X N).1 (nbr (k + 1)))).toReal - σ|
            = |R N * (M.geodDist ((X N).1 (nbr k)) ((X N).1 (nbr (k + 1)))).toReal -
                R N * σ| := by rw [← mul_sub, abs_mul, abs_of_pos hR_pos]
          _ = |R N * (M.geodDist ((X N).1 (nbr k)) ((X N).1 (nbr (k + 1)))).toReal -
                hexMinDist| := by rw [hRσ]
          _ ≤ ε N * hexMinDist := hR_gd_err
          _ = R N * (ε N * σ) := by rw [← hRσ]; ring
      exact le_of_mul_le_mul_left h1 hR_pos
    · have h1 : R N * |‖(X N).1 (nbr k) - (X N).1 (nbr (k + 1))‖ - σ| ≤ R N * (ε N * σ) := by
        calc R N * |‖(X N).1 (nbr k) - (X N).1 (nbr (k + 1))‖ - σ|
            = |R N * ‖(X N).1 (nbr k) - (X N).1 (nbr (k + 1))‖ - R N * σ| := by
                rw [← mul_sub, abs_mul, abs_of_pos hR_pos]
          _ = |R N * ‖(X N).1 (nbr k) - (X N).1 (nbr (k + 1))‖ - hexMinDist| := by rw [hRσ]
          _ ≤ ε N * hexMinDist := hR_ch_err
          _ = R N * (ε N * σ) := by rw [← hRσ]; ring
      exact le_of_mul_le_mul_left h1 hR_pos
  -- Assemble IsGruberGoodPair
  refine ⟨nbr, ?_, ?_, ?_, ?_, hradial, hedge⟩
  · -- Injectivity of nbr
    intro k₁ k₂ h
    apply a2Cycle_injective
    rw [← hnbr_φ k₁, ← hnbr_φ k₂, h]
  · -- nbr k ≠ i
    intro k h
    have h0 := hnbr_φ k
    rw [h, hφi] at h0
    exact a2Cycle_ne_zero k h0.symm
  · -- Closed 1.1 σ geodesic ball = {i} ∪ range nbr
    intro j
    constructor
    · intro hj
      have hne : M.geodDist ((X N).1 i) ((X N).1 j) ≠ ⊤ :=
        ne_top_of_le_ne_top ENNReal.ofReal_ne_top hj
      have htoReal : (M.geodDist ((X N).1 i) ((X N).1 j)).toReal ≤ (11 / 10 : ℝ) * σ := by
        have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hj
        rwa [ENNReal.toReal_ofReal (by positivity)] at this
      have hj_win : j ∈ M.intrinsicWindowIdx (X N).1 (T N) i := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne, ?_⟩
        calc (M.geodDist ((X N).1 i) ((X N).1 j)).toReal
            ≤ (11 / 10 : ℝ) * σ := htoReal
          _ = (11 / 10 : ℝ) * hexMinDist / R N := by
              rw [← hRσ]; field_simp [hR_pos.ne']
          _ ≤ T N / R N := div_le_div_of_nonneg_right (by linarith) hR_pos.le
      have hi_win : i ∈ M.intrinsicWindowIdx (X N).1 (T N) i := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_, ?_⟩
        · rw [M.geodDist_self _ ((X N).2.1 i)]; exact ENNReal.zero_ne_top
        · rw [M.geodDist_self _ ((X N).2.1 i), ENNReal.toReal_zero]
          exact div_nonneg (by linarith) hR_pos.le
      by_cases hφ0 : φ j = 0
      · left
        exact hφ_inj hj_win hi_win (hφ0.trans hφi.symm)
      · by_cases hφ6 : ∃ k : Fin 6, φ j = a2Cycle k
        · right
          obtain ⟨k, hk⟩ := hφ6
          exact ⟨k, hφ_inj hj_win (hnbr_win k) (hk.trans (hnbr_φ k).symm)⟩
        · exfalso
          push Not at hφ6
          have hgap := triangularLattice_shell_gap (φ j) hφ0 hφ6
          have hap := (abs_le.mp (hgeod_approx j hj_win)).1
          have hR_le : R N * (M.geodDist ((X N).1 i) ((X N).1 j)).toReal ≤
              (11 / 10 : ℝ) * hexMinDist := by
            calc _ ≤ R N * ((11 / 10 : ℝ) * σ) := mul_le_mul_of_nonneg_left htoReal hR_pos.le
              _ = (11 / 10 : ℝ) * hexMinDist := by rw [← hRσ]; ring
          have hsq3_gt : (3 / 2 : ℝ) < Real.sqrt 3 := by
            rw [show (3 / 2 : ℝ) = Real.sqrt (9 / 4) by norm_num]
            exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
          have hmul : (3 / 2 : ℝ) * hexMinDist < Real.sqrt 3 * hexMinDist :=
            mul_lt_mul_of_pos_right hsq3_gt hℓ_pos
          linarith
    · intro hj
      rcases hj with hji | ⟨k, hjk⟩
      · subst hji; rw [M.geodDist_self _ ((X N).2.1 j)]; exact bot_le
      · subst hjk
        have hr := hradial k
        have hle : (M.geodDist ((X N).1 i) ((X N).1 (nbr k))).toReal ≤ (11 / 10 : ℝ) * σ := by
          have := (abs_le.mp hr.2.1).2
          have hε_mul : ε N * σ < (1 / 20 : ℝ) * σ := mul_lt_mul_of_pos_right hε_lt hσ_pos
          linarith
        rw [← ENNReal.ofReal_toReal hr.1]
        exact ENNReal.ofReal_le_ofReal hle
  · -- Closed 1.1 σ chordal ball = {i} ∪ range nbr
    intro j
    constructor
    · intro hj
      have hj_ch_win : j ∈ M.chordalWindowIdx (X N).1 (T N) i := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩
        calc R N * ‖(X N).1 i - (X N).1 j‖
            ≤ R N * ((11 / 10 : ℝ) * σ) := mul_le_mul_of_nonneg_left hj hR_pos.le
          _ = (11 / 10 : ℝ) * hexMinDist := by rw [← hRσ]; ring
          _ ≤ T N := by linarith
      have hj_win : j ∈ M.intrinsicWindowIdx (X N).1 (T N) i := by rwa [hwin_eq]
      have hi_win : i ∈ M.intrinsicWindowIdx (X N).1 (T N) i := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_, ?_⟩
        · rw [M.geodDist_self _ ((X N).2.1 i)]; exact ENNReal.zero_ne_top
        · rw [M.geodDist_self _ ((X N).2.1 i), ENNReal.toReal_zero]
          exact div_nonneg (by linarith) hR_pos.le
      by_cases hφ0 : φ j = 0
      · left
        exact hφ_inj hj_win hi_win (hφ0.trans hφi.symm)
      · by_cases hφ6 : ∃ k : Fin 6, φ j = a2Cycle k
        · right
          obtain ⟨k, hk⟩ := hφ6
          exact ⟨k, hφ_inj hj_win (hnbr_win k) (hk.trans (hnbr_φ k).symm)⟩
        · exfalso
          push Not at hφ6
          have hgap := triangularLattice_shell_gap (φ j) hφ0 hφ6
          have hap := (abs_le.mp (hgeod_approx j hj_win)).1
          have hj_le_2 : ‖(X N).1 i - (X N).1 j‖ ≤ 2 * hexMinDist / R N := by
            calc ‖(X N).1 i - (X N).1 j‖ ≤ (11 / 10 : ℝ) * σ := hj
              _ = (11 / 10 : ℝ) * hexMinDist / R N := by
                  rw [← hRσ]; field_simp [hR_pos.ne']
              _ ≤ 2 * hexMinDist / R N := div_le_div_of_nonneg_right (by linarith) hR_pos.le
          have hcg := (M.chord_to_geod _ ((X N).2.1 i) _ ((X N).2.1 j)
            (le_trans hj_le_2 hR_sc)).2
          have hcube : ‖(X N).1 i - (X N).1 j‖ ^ 3 ≤ (2 * hexMinDist / R N) ^ 3 :=
            pow_le_pow_left₀ (norm_nonneg _) hj_le_2 3
          have hR_gd_le : R N * (M.geodDist ((X N).1 i) ((X N).1 j)).toReal ≤
              (11 / 10 : ℝ) * hexMinDist + M.chordGeodConst * (2 * hexMinDist) ^ 3 / (R N) ^ 2 := by
            have h1 : (M.geodDist ((X N).1 i) ((X N).1 j)).toReal ≤
                ‖(X N).1 i - (X N).1 j‖ + M.chordGeodConst * (2 * hexMinDist / R N) ^ 3 := by
              have hcg1 : (M.geodDist ((X N).1 i) ((X N).1 j)).toReal ≤
                  ‖(X N).1 i - (X N).1 j‖ + M.chordGeodConst * ‖(X N).1 i - (X N).1 j‖ ^ 3 := by
                have := hcg; ring_nf at this ⊢; linarith
              exact le_trans hcg1 (add_le_add_right
                (mul_le_mul_of_nonneg_left hcube M.chordGeodConst_pos.le) _)
            have h2 := mul_le_mul_of_nonneg_left h1 hR_pos.le
            have h3 : R N * ‖(X N).1 i - (X N).1 j‖ ≤ (11 / 10 : ℝ) * hexMinDist := by
              calc _ ≤ R N * ((11 / 10 : ℝ) * σ) := mul_le_mul_of_nonneg_left hj hR_pos.le
                _ = (11 / 10 : ℝ) * hexMinDist := by rw [← hRσ]; ring
            have h4 : R N * (M.chordGeodConst * (2 * hexMinDist / R N) ^ 3) =
                M.chordGeodConst * (2 * hexMinDist) ^ 3 / (R N) ^ 2 := by
              field_simp [hR_pos.ne']
            linarith
          have hsq3_gt : (3 / 2 : ℝ) < Real.sqrt 3 := by
            rw [show (3 / 2 : ℝ) = Real.sqrt (9 / 4) by norm_num]
            exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
          have hmul : (3 / 2 : ℝ) * hexMinDist < Real.sqrt 3 * hexMinDist :=
            mul_lt_mul_of_pos_right hsq3_gt hℓ_pos
          linarith
    · intro hj
      rcases hj with hji | ⟨k, hjk⟩
      · subst hji; simp only [sub_self, norm_zero]; positivity
      · subst hjk
        have hr := hradial k
        have h1 := (abs_le.mp hr.2.2).2
        have hε_mul : ε N * σ < (1 / 20 : ℝ) * σ := mul_lt_mul_of_pos_right hε_lt hσ_pos
        linarith

/-- Target 09 (Theorem 1.1(3)--(4), Lemma 6.6, and Corollary 6.8, eqs. (1.9), (6.19)--(6.25)). -/
theorem t09_gruber_hexagonal_conjecture_and_stolarsky_discrepancy :
    (∀ (m : ℕ) (M : HomogeneousManifold 2 m) (X : ∀ N : ℕ, Config M.carrier N),
      GaussianUniversalOptimality triangularLattice → NearOptimalAny M.carrier 2 X →
      ∃ (ε : ℕ → ℝ) (E : ∀ N : ℕ, Finset (Fin N)),
        Tendsto ε atTop (nhds 0) ∧ (∀ N : ℕ, 0 < ε N) ∧
        Tendsto (fun N : ℕ => ((E N).card : ℝ) / (N : ℝ)) atTop (nhds 0) ∧
        ∀ᶠ N : ℕ in atTop, ∀ i : Fin N, i ∉ E N →
          IsGruberGoodPair M.geodDist (fun x y => ‖x - y‖) (X N).1
            (gruberSpacing M.vol N) (ε N) i) ∧
    (∀ (N : ℕ), gruberSpacing (4 * Real.pi) N = Real.sqrt (8 * Real.pi / (Real.sqrt 3 * (N : ℝ)))) ∧
    (∀ x y : Euc 3, x ∈ unitSphere 2 → y ∈ unitSphere 2 →
      Real.arccos (@inner ℝ _ _ x y) = 2 * Real.arcsin (‖x - y‖ / 2)) ∧
    (∀ (d : ℕ) (σ : Measure (Euc (d + 1))) [IsProbabilityMeasure σ],
      2 ≤ d → σ (unitSphere d)ᶜ = 0 →
      (∀ U : Euc (d + 1) ≃ₗᵢ[ℝ] Euc (d + 1), Measure.map U σ = σ) →
      (∀ (N : ℕ) (X : Config (unitSphere d) N), 2 ≤ N →
        l2CapDiscrepancySq d σ X.1 =
          stolarskyKappa d * (contRieszEnergy σ (-1) - (1 / (N : ℝ) ^ 2) * rieszEnergy (-1) X.1) ∧
        l2CapDiscrepancySq d σ X.1 - optL2CapDiscrepancySq d σ N =
          (stolarskyKappa d / (N : ℝ) ^ 2) *
            (optRieszEnergy (unitSphere d) (-1) N - rieszEnergy (-1) X.1))) ∧
    (∀ (d : ℕ) (Λ : UnitLattice d) (M : HomogeneousManifold d (d + 1))
      (X : ∀ N : ℕ, Config M.carrier N),
      IsMagicLattice d Λ → GaussianUniversalOptimality Λ →
      (d ≠ 2 → GaussianPeriodicUniqueness Λ) →
      M.carrier = unitSphere d →
      (∀ U : Euc (d + 1) ≃ₗᵢ[ℝ] Euc (d + 1), Measure.map U M.probMeasure = M.probMeasure) →
      Tendsto
        (fun N : ℕ =>
          (l2CapDiscrepancySq d M.probMeasure (X N).1 -
            optL2CapDiscrepancySq d M.probMeasure N) * (N : ℝ) ^ (1 + 1 / (d : ℝ)))
        atTop (nhds 0) →
      NearOptimalRiesz M.carrier d (-1) X) :=
  ⟨fun m M X huo hnear =>
      t09_part1_of_t08 m M X
        (t08_universal_local_lattice_crystallization 2 m triangularLattice M X rfl huo
          (fun h => absurd rfl h) hnear),
    t09_part2_gruberSpacing,
    t09_part3_spherical_geod,
    t09_part4_stolarsky,
    t09_part5_discrepancy_to_near_optimal⟩

end SphericalCrystallization
