-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SphericalCrystallization.Core.Basic
public import SphericalCrystallization.Theorems.T10_DiskMeasure

@[expose] public section

namespace SphericalCrystallization

open scoped BigOperators Topology ENNReal Matrix Classical
open MeasureTheory Filter

/-! ### Elementary 1D trigonometric and circle-angle helpers -/

lemma sin_ge_sub_cube_div_six {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 3 / 6 ≤ Real.sin x := by
  have h1 : ∀ t : ℝ, 0 ≤ t → 0 ≤ t - Real.sin t := fun t ht =>
    sub_nonneg.mpr (Real.sin_le ht)
  have h2 : ∀ t : ℝ, 0 ≤ t → 0 ≤ Real.cos t - 1 + t ^ 2 / 2 := by
    intro t ht
    let g : ℝ → ℝ := fun s => Real.cos s - 1 + s ^ 2 / 2
    have hg0 : g 0 = 0 := by simp [g]
    have hderiv : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivAt g (s - Real.sin s) s := by
      intro s _
      have hd := ((Real.hasDerivAt_cos s).sub_const 1).add ((hasDerivAt_pow 2 s).div_const 2)
      convert hd using 1; ring
    have hmono : MonotoneOn g (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (by fun_prop : Continuous g).continuousOn
        (fun s hs => (hderiv s (interior_subset hs)).differentiableAt.differentiableWithinAt)
        (fun s hs => by
          rw [(hderiv s (interior_subset hs)).deriv]
          exact h1 s (interior_subset hs))
    rw [← hg0]
    exact hmono (Set.mem_Ici.mpr le_rfl) ht ht
  let f : ℝ → ℝ := fun s => Real.sin s - s + s ^ 3 / 6
  have hf0 : f 0 = 0 := by simp [f]
  have hderiv : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivAt f (Real.cos s - 1 + s ^ 2 / 2) s := by
    intro s _
    have hd := ((Real.hasDerivAt_sin s).sub (hasDerivAt_id s)).add ((hasDerivAt_pow 3 s).div_const 6)
    have hfn : (fun s : ℝ => Real.sin s - s + s ^ 3 / 6) = (Real.sin - id) + fun x : ℝ => x ^ 3 / 6 := rfl
    have hval : Real.cos s - 1 + (3 : ℝ) * s ^ (3 - 1) / 6 = Real.cos s - 1 + s ^ 2 / 2 := by
      norm_num; ring
    rw [← hval]
    exact hd
  have hmono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (by fun_prop : Continuous f).continuousOn
      (fun s hs => (hderiv s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      (fun s hs => by
        rw [(hderiv s (interior_subset hs)).deriv]
        exact h2 s (interior_subset hs))
  have hle : f 0 ≤ f x := hmono (Set.mem_Ici.mpr le_rfl) hx hx
  rw [hf0] at hle
  dsimp [f] at hle
  linarith

lemma abs_sub_sin_le_cube_div_six (x : ℝ) : |x - Real.sin x| ≤ |x| ^ 3 / 6 := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx, abs_of_nonneg (sub_nonneg.mpr (Real.sin_le hx))]
    linarith [sin_ge_sub_cube_div_six hx]
  · have hnx : 0 ≤ -x := neg_nonneg.mpr hx
    have h1 := sin_ge_sub_cube_div_six hnx
    rw [Real.sin_neg] at h1
    have h2 : x - Real.sin x ≤ 0 := by linarith [Real.sin_le hnx, Real.sin_neg x]
    rw [abs_of_nonpos hx, abs_of_nonpos h2]
    linarith

lemma chord_sq_circle (a b : ℝ) :
    (Real.cos a - Real.cos b) ^ 2 + (Real.sin a - Real.sin b) ^ 2 =
      4 * Real.sin ((a - b) / 2) ^ 2 := by
  have h1 : (Real.cos a - Real.cos b) ^ 2 + (Real.sin a - Real.sin b) ^ 2 =
      2 - 2 * Real.cos (a - b) := by
    rw [Real.cos_sub]
    have ha := Real.sin_sq_add_cos_sq a
    have hb := Real.sin_sq_add_cos_sq b
    nlinarith
  have h2 : Real.cos (a - b) = 1 - 2 * Real.sin ((a - b) / 2) ^ 2 := by
    have := Real.cos_two_mul ((a - b) / 2)
    have hsq := Real.sin_sq_add_cos_sq ((a - b) / 2)
    have hmul : 2 * ((a - b) / 2) = a - b := by ring
    rw [hmul] at this
    linarith
  linarith

lemma chord_circle_le_abs (a b : ℝ) :
    (Real.cos a - Real.cos b) ^ 2 + (Real.sin a - Real.sin b) ^ 2 ≤ (a - b) ^ 2 := by
  rw [chord_sq_circle]
  have hsin : |Real.sin ((a - b) / 2)| ≤ |(a - b) / 2| := Real.abs_sin_le_abs
  have hsq : Real.sin ((a - b) / 2) ^ 2 ≤ ((a - b) / 2) ^ 2 := by
    nlinarith [sq_abs (Real.sin ((a - b) / 2)), sq_abs ((a - b) / 2), abs_nonneg (Real.sin ((a - b) / 2)),
      abs_nonneg ((a - b) / 2)]
  linarith

lemma chord_circle_ge_linear {u : ℝ} (hu : |u| ≤ Real.pi) :
    (2 / Real.pi) * |u| ≤ 2 * |Real.sin (u / 2)| := by
  have hhalf : |u / 2| ≤ Real.pi / 2 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have h := Real.mul_le_sin (abs_nonneg (u / 2)) hhalf
  have hsin_eq : Real.sin |u / 2| = |Real.sin (u / 2)| := by
    rcases le_total 0 (u / 2) with h0 | h0
    · rw [abs_of_nonneg h0, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [abs_of_nonneg h0]))]
    · have hle : -(u / 2) ≤ Real.pi := by linarith [abs_of_nonpos h0, Real.pi_pos]
      have hsn : 0 ≤ -Real.sin (u / 2) := by
        have := Real.sin_nonneg_of_nonneg_of_le_pi (neg_nonneg.mpr h0) hle
        rwa [Real.sin_neg] at this
      rw [abs_of_nonpos h0, Real.sin_neg, abs_of_nonpos (by linarith)]
  rw [hsin_eq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h
  linarith

lemma abs_arg_mul_le {z₁ z₂ : ℂ} (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0) :
    |Complex.arg (z₁ * z₂)| ≤ |Complex.arg z₁| + |Complex.arg z₂| := by
  have hle_pi : |Complex.arg (z₁ * z₂)| ≤ Real.pi := Complex.abs_arg_le_pi _
  by_cases h1 : Real.pi < Complex.arg z₁ + Complex.arg z₂
  · have : |Complex.arg z₁| + |Complex.arg z₂| ≥ Complex.arg z₁ + Complex.arg z₂ :=
      add_le_add (le_abs_self _) (le_abs_self _)
    linarith
  · by_cases h2 : Complex.arg z₁ + Complex.arg z₂ ≤ -Real.pi
    · have : |Complex.arg z₁| + |Complex.arg z₂| ≥ -(Complex.arg z₁ + Complex.arg z₂) := by
        linarith [neg_le_abs (Complex.arg z₁), neg_le_abs (Complex.arg z₂)]
      linarith
    · push Not at h1 h2
      have harg := Complex.arg_mul hz₁ hz₂
      have hmem : Complex.arg z₁ + Complex.arg z₂ ∈ Set.Ioc (-Real.pi) Real.pi := ⟨h2, h1⟩
      -- Since `z₁ * z₂ = ‖z₁ * z₂‖ * exp ((arg z₁ + arg z₂) * I)` and `arg z₁ + arg z₂ ∈ (-π, π]`
      have heq : Complex.arg (z₁ * z₂) = Complex.arg z₁ + Complex.arg z₂ := by
        have hcoe : ((Complex.arg (z₁ * z₂) : ℝ) : Real.Angle) =
            ((Complex.arg z₁ + Complex.arg z₂ : ℝ) : Real.Angle) := by
          rw [Complex.arg_mul_coe_angle hz₁ hz₂, Real.Angle.coe_add]
        have htr := congrArg Real.Angle.toReal hcoe
        rw [Real.Angle.toReal_coe_eq_self_iff.mpr ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩,
          Real.Angle.toReal_coe_eq_self_iff.mpr hmem] at htr
        exact htr
      rw [heq]
      exact abs_add_le _ _

/-! ### Wrap-mod-`2π` measure-preserving shift on `[0, 2π)` -/

/-- Wrap any real angle into `[0, 2π)` modulo `2π`. -/
noncomputable def wrap2pi (t : ℝ) : ℝ :=
  Int.fract (t / (2 * Real.pi)) * (2 * Real.pi)

lemma wrap2pi_mem_Ico (t : ℝ) : wrap2pi t ∈ Set.Ico (0 : ℝ) (2 * Real.pi) := by
  unfold wrap2pi
  have h2pi : 0 < 2 * Real.pi := by positivity
  exact ⟨mul_nonneg (Int.fract_nonneg _) h2pi.le,
    by nlinarith [Int.fract_lt_one (t / (2 * Real.pi))]⟩

lemma wrap2pi_eq_self {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) (2 * Real.pi)) : wrap2pi t = t := by
  unfold wrap2pi
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hdiv0 : 0 ≤ t / (2 * Real.pi) := div_nonneg ht.1 h2pi.le
  have hdiv1 : t / (2 * Real.pi) < 1 := (div_lt_one h2pi).mpr ht.2
  rw [Int.fract_eq_self.mpr ⟨hdiv0, hdiv1⟩, div_mul_cancel₀ _ h2pi.ne']

lemma cos_wrap2pi (t : ℝ) : Real.cos (wrap2pi t) = Real.cos t := by
  unfold wrap2pi
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hsub : Int.fract (t / (2 * Real.pi)) * (2 * Real.pi) =
      t - (⌊t / (2 * Real.pi)⌋ : ℤ) * (2 * Real.pi) := by
    rw [Int.fract, sub_mul, div_mul_cancel₀ _ h2pi.ne']
  rw [hsub, sub_eq_add_neg, ← neg_mul, ← Int.cast_neg, Real.cos_add_int_mul_two_pi]

lemma sin_wrap2pi (t : ℝ) : Real.sin (wrap2pi t) = Real.sin t := by
  unfold wrap2pi
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hsub : Int.fract (t / (2 * Real.pi)) * (2 * Real.pi) =
      t - (⌊t / (2 * Real.pi)⌋ : ℤ) * (2 * Real.pi) := by
    rw [Int.fract, sub_mul, div_mul_cancel₀ _ h2pi.ne']
  rw [hsub, sub_eq_add_neg, ← neg_mul, ← Int.cast_neg, Real.sin_add_int_mul_two_pi]

lemma wrap2pi_add_int_mul (t : ℝ) (k : ℤ) : wrap2pi (t + (k : ℝ) * (2 * Real.pi)) = wrap2pi t := by
  unfold wrap2pi
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  rw [add_div, mul_div_cancel_right₀ _ h2pi, Int.fract_add_intCast]

lemma measurable_wrap2pi : Measurable wrap2pi := by
  unfold wrap2pi
  exact (measurable_fract.comp (measurable_id.div_const _)).mul measurable_const

lemma wrap2pi_shift_measurePreserving (a : ℝ) :
    MeasurePreserving (fun t : ℝ => wrap2pi (t + a))
      (volume.restrict (Set.Ico (0 : ℝ) (2 * Real.pi)))
      (volume.restrict (Set.Ico (0 : ℝ) (2 * Real.pi))) := by
  have h2pi : 0 < 2 * Real.pi := by positivity
  let a' : ℝ := wrap2pi a
  have ha' : a' ∈ Set.Ico (0 : ℝ) (2 * Real.pi) := wrap2pi_mem_Ico a
  have hshift_eq : ∀ t : ℝ, wrap2pi (t + a) = wrap2pi (t + a') := by
    intro t
    have ha_eq : a = a' + (⌊a / (2 * Real.pi)⌋ : ℤ) * (2 * Real.pi) := by
      dsimp [a', wrap2pi]
      rw [Int.fract, sub_mul, div_mul_cancel₀ _ h2pi.ne']; ring
    rw [ha_eq, ← add_assoc, wrap2pi_add_int_mul]
  have hmeas_shift : Measurable (fun t : ℝ => wrap2pi (t + a)) :=
    measurable_wrap2pi.comp (measurable_id.add measurable_const)
  refine ⟨hmeas_shift, ?_⟩
  refine Measure.ext fun s hs => ?_
  rw [Measure.map_apply hmeas_shift hs,
    Measure.restrict_apply (hmeas_shift hs),
    Measure.restrict_apply hs]
  -- Split `[0, 2π)` into `I₁ = [0, 2π - a')` and `I₂ = [2π - a', 2π)`
  let I₁ : Set ℝ := Set.Ico 0 (2 * Real.pi - a')
  let I₂ : Set ℝ := Set.Ico (2 * Real.pi - a') (2 * Real.pi)
  have hI_union : Set.Ico (0 : ℝ) (2 * Real.pi) = I₁ ∪ I₂ :=
    (Set.Ico_union_Ico_eq_Ico (by linarith [ha'.2]) (by linarith [ha'.1])).symm
  have hI_disj : Disjoint I₁ I₂ :=
    Set.disjoint_left.mpr fun t h1 h2 => lt_irrefl _ (lt_of_lt_of_le h1.2 h2.1)
  let J₁ : Set ℝ := Set.Ico a' (2 * Real.pi)
  let J₂ : Set ℝ := Set.Ico 0 a'
  have hJ_union : Set.Ico (0 : ℝ) (2 * Real.pi) = J₂ ∪ J₁ :=
    (Set.Ico_union_Ico_eq_Ico ha'.1 ha'.2.le).symm
  have hJ_disj : Disjoint J₂ J₁ :=
    Set.disjoint_left.mpr fun t h1 h2 => lt_irrefl _ (lt_of_lt_of_le h1.2 h2.1)
  have hpre1 : ((fun t => wrap2pi (t + a)) ⁻¹' s) ∩ I₁ =
      (fun t => t + a') ⁻¹' (s ∩ J₁) := by
    ext t; simp only [Set.mem_inter_iff, Set.mem_preimage, hshift_eq, I₁, J₁, Set.mem_Ico]
    constructor
    · rintro ⟨ht_s, ht0, ht1⟩
      have hm : t + a' ∈ Set.Ico (0 : ℝ) (2 * Real.pi) := ⟨by linarith [ha'.1], by linarith⟩
      rw [wrap2pi_eq_self hm] at ht_s
      exact ⟨ht_s, by linarith, by linarith⟩
    · rintro ⟨ht_s, ht0, ht1⟩
      have hm : t + a' ∈ Set.Ico (0 : ℝ) (2 * Real.pi) := ⟨by linarith [ha'.1], ht1⟩
      rw [wrap2pi_eq_self hm]
      exact ⟨ht_s, by linarith, by linarith⟩
  have hpre2 : ((fun t => wrap2pi (t + a)) ⁻¹' s) ∩ I₂ =
      (fun t => t + (a' - 2 * Real.pi)) ⁻¹' (s ∩ J₂) := by
    ext t; simp only [Set.mem_inter_iff, Set.mem_preimage, hshift_eq, I₂, J₂, Set.mem_Ico]
    constructor
    · rintro ⟨ht_s, ht0, ht1⟩
      have hm : t + (a' - 2 * Real.pi) ∈ Set.Ico (0 : ℝ) (2 * Real.pi) :=
        ⟨by linarith, by linarith [ha'.2]⟩
      have hw : wrap2pi (t + a') = t + (a' - 2 * Real.pi) := by
        have h1 : t + a' = (t + (a' - 2 * Real.pi)) + (1 : ℤ) * (2 * Real.pi) := by push_cast; ring
        rw [h1, wrap2pi_add_int_mul, wrap2pi_eq_self hm]
      rw [hw] at ht_s
      exact ⟨ht_s, by linarith, by linarith⟩
    · rintro ⟨ht_s, ht0, ht1⟩
      have hm : t + (a' - 2 * Real.pi) ∈ Set.Ico (0 : ℝ) (2 * Real.pi) :=
        ⟨ht0, lt_trans ht1 ha'.2⟩
      have hw : wrap2pi (t + a') = t + (a' - 2 * Real.pi) := by
        have h1 : t + a' = (t + (a' - 2 * Real.pi)) + (1 : ℤ) * (2 * Real.pi) := by push_cast; ring
        rw [h1, wrap2pi_add_int_mul, wrap2pi_eq_self hm]
      rw [hw]
      exact ⟨ht_s, by linarith, by linarith⟩
  conv_lhs => rw [hI_union]
  rw [Set.inter_union_distrib_left,
    measure_union (hI_disj.mono Set.inter_subset_right Set.inter_subset_right)
      ((hmeas_shift hs).inter measurableSet_Ico),
    hpre1, hpre2, MeasureTheory.measure_preimage_add_right, MeasureTheory.measure_preimage_add_right,
    hJ_union, Set.inter_union_distrib_left,
    measure_union (hJ_disj.mono Set.inter_subset_right Set.inter_subset_right) (hs.inter measurableSet_Ico),
    add_comm]

/-! ### Clifford torus `T^2 = S^1 × S^1 ⊂ ℝ^4` definitions and geometry -/

/-- The flat Clifford torus `T^2 = S^1 × S^1 ⊂ ℝ^4`. -/
def cliffordCarrier : Set (Euc 4) :=
  { x : Euc 4 | x 0 ^ 2 + x 1 ^ 2 = 1 ∧ x 2 ^ 2 + x 3 ^ 2 = 1 }

/-- Angle parametrization `ℝ^2 → T^2 ⊂ ℝ^4`. -/
noncomputable def cliffordMap (w : Euc 2) : Euc 4 :=
  (EuclideanSpace.equiv (Fin 4) ℝ).symm ![Real.cos (w 0), Real.sin (w 0), Real.cos (w 1), Real.sin (w 1)]

lemma cliffordMap_apply (w : Euc 2) :
    cliffordMap w 0 = Real.cos (w 0) ∧ cliffordMap w 1 = Real.sin (w 0) ∧
    cliffordMap w 2 = Real.cos (w 1) ∧ cliffordMap w 3 = Real.sin (w 1) := by
  simp [cliffordMap]

lemma cliffordMap_mem (w : Euc 2) : cliffordMap w ∈ cliffordCarrier := by
  obtain ⟨h0, h1, h2, h3⟩ := cliffordMap_apply w
  simp only [cliffordCarrier, Set.mem_ofPred_eq, h0, h1, h2, h3]
  exact ⟨Real.cos_sq_add_sin_sq (w 0), Real.cos_sq_add_sin_sq (w 1)⟩

lemma continuous_cliffordMap : Continuous cliffordMap := by
  unfold cliffordMap
  have hcont : Continuous (fun w : Euc 2 =>
      ![Real.cos (w 0), Real.sin (w 0), Real.cos (w 1), Real.sin (w 1)]) := by
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact Real.continuous_cos.comp (EuclideanSpace.proj (0 : Fin 2)).continuous
    · exact Real.continuous_sin.comp (EuclideanSpace.proj (0 : Fin 2)).continuous
    · exact Real.continuous_cos.comp (EuclideanSpace.proj (1 : Fin 2)).continuous
    · exact Real.continuous_sin.comp (EuclideanSpace.proj (1 : Fin 2)).continuous
  exact (EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp hcont

/-- Fundamental domain `[0, 2π)^2 ⊂ Euc 2`. -/
def cliffordSquare : Set (Euc 2) :=
  { w : Euc 2 | w 0 ∈ Set.Ico (0 : ℝ) (2 * Real.pi) ∧ w 1 ∈ Set.Ico (0 : ℝ) (2 * Real.pi) }

lemma measurableSet_cliffordSquare : MeasurableSet cliffordSquare :=
  (measurableSet_Ico.preimage (EuclideanSpace.proj (0 : Fin 2)).continuous.measurable).inter
    (measurableSet_Ico.preimage (EuclideanSpace.proj (1 : Fin 2)).continuous.measurable)

/-- Homeomorphism `Euc 2 ≃ₜ ℝ × ℝ` sending `w ↦ (w 0, w 1)`. -/
noncomputable def euc2ToProdHomeo : Euc 2 ≃ₜ ℝ × ℝ :=
  complexToEuc2.symm.toHomeomorph.trans Complex.equivRealProdCLM.toHomeomorph

/-- Measure-preserving equivalence `Euc 2 ≃ᵐ ℝ × ℝ` sending `w ↦ (w 0, w 1)`. -/
noncomputable def euc2ToProd : Euc 2 ≃ᵐ ℝ × ℝ :=
  (complexToEuc2.symm.toHomeomorph.toMeasurableEquiv).trans Complex.measurableEquivRealProd

lemma continuous_euc2ToProd : Continuous euc2ToProd := euc2ToProdHomeo.continuous
lemma continuous_euc2ToProd_symm : Continuous euc2ToProd.symm := euc2ToProdHomeo.symm.continuous

lemma euc2ToProd_apply (w : Euc 2) : euc2ToProd w = (w 0, w 1) := by
  simp only [euc2ToProd, MeasurableEquiv.trans_apply, Homeomorph.toMeasurableEquiv_coe,
    LinearIsometryEquiv.coe_toHomeomorph, Complex.measurableEquivRealProd_apply]
  have h : complexToEuc2.symm w = (w 0 : ℂ) + (w 1 : ℂ) * Complex.I :=
    Complex.orthonormalBasisOneI_repr_symm_apply w
  change ((complexToEuc2.symm w).re, (complexToEuc2.symm w).im) = (w 0, w 1)
  rw [h]
  simp

lemma euc2ToProd_symm_apply (p : ℝ × ℝ) :
    (euc2ToProd.symm p) 0 = p.1 ∧ (euc2ToProd.symm p) 1 = p.2 := by
  have h := euc2ToProd_apply (euc2ToProd.symm p)
  rw [MeasurableEquiv.apply_symm_apply] at h
  exact ⟨congrArg Prod.fst h.symm, congrArg Prod.snd h.symm⟩

lemma euc2ToProd_measurePreserving : MeasurePreserving euc2ToProd volume volume :=
  Complex.volume_preserving_equiv_real_prod.comp (LinearIsometryEquiv.measurePreserving complexToEuc2.symm)

lemma volume_cliffordSquare : volume cliffordSquare = ENNReal.ofReal (4 * Real.pi ^ 2) := by
  have hpre : cliffordSquare = euc2ToProd ⁻¹' (Set.Ico (0 : ℝ) (2 * Real.pi) ×ˢ Set.Ico (0 : ℝ) (2 * Real.pi)) := by
    ext w; simp [cliffordSquare, euc2ToProd_apply]
  rw [hpre, euc2ToProd_measurePreserving.measure_preimage
    (measurableSet_Ico.prod measurableSet_Ico).nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico, sub_zero,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1; ring

/-- Surface area measure on the flat Clifford torus `T^2 ⊂ ℝ^4`. -/
noncomputable def cliffordVolMeasure : Measure (Euc 4) :=
  Measure.map cliffordMap (volume.restrict cliffordSquare)

lemma cliffordVolMeasure_carrier :
    cliffordVolMeasure cliffordCarrier = ENNReal.ofReal (4 * Real.pi ^ 2) := by
  have hclosed : IsClosed cliffordCarrier := by
    have h1 : IsClosed { x : Euc 4 | x 0 ^ 2 + x 1 ^ 2 = 1 } :=
      isClosed_eq ((EuclideanSpace.proj (0 : Fin 4)).continuous.pow 2 |>.add
        ((EuclideanSpace.proj (1 : Fin 4)).continuous.pow 2)) continuous_const
    have h2 : IsClosed { x : Euc 4 | x 2 ^ 2 + x 3 ^ 2 = 1 } :=
      isClosed_eq ((EuclideanSpace.proj (2 : Fin 4)).continuous.pow 2 |>.add
        ((EuclideanSpace.proj (3 : Fin 4)).continuous.pow 2)) continuous_const
    exact h1.inter h2
  rw [cliffordVolMeasure, Measure.map_apply continuous_cliffordMap.measurable hclosed.measurableSet]
  have hpre : cliffordMap ⁻¹' cliffordCarrier = Set.univ :=
    Set.eq_univ_of_forall cliffordMap_mem
  rw [hpre, Measure.restrict_apply_univ, volume_cliffordSquare]

lemma cliffordVolMeasure_compl : cliffordVolMeasure cliffordCarrierᶜ = 0 := by
  have hclosed : IsClosed cliffordCarrier := by
    have h1 : IsClosed { x : Euc 4 | x 0 ^ 2 + x 1 ^ 2 = 1 } :=
      isClosed_eq ((EuclideanSpace.proj (0 : Fin 4)).continuous.pow 2 |>.add
        ((EuclideanSpace.proj (1 : Fin 4)).continuous.pow 2)) continuous_const
    have h2 : IsClosed { x : Euc 4 | x 2 ^ 2 + x 3 ^ 2 = 1 } :=
      isClosed_eq ((EuclideanSpace.proj (2 : Fin 4)).continuous.pow 2 |>.add
        ((EuclideanSpace.proj (3 : Fin 4)).continuous.pow 2)) continuous_const
    exact h1.inter h2
  rw [cliffordVolMeasure, Measure.map_apply continuous_cliffordMap.measurable hclosed.measurableSet.compl]
  have hpre : cliffordMap ⁻¹' cliffordCarrierᶜ = ∅ := by
    ext w; simp [cliffordMap_mem w]
  rw [hpre, measure_empty]

lemma cliffordVolMeasure_isFinite : IsFiniteMeasure cliffordVolMeasure := by
  constructor
  have hclosed : IsClosed cliffordCarrier := by
    have h1 : IsClosed { x : Euc 4 | x 0 ^ 2 + x 1 ^ 2 = 1 } :=
      isClosed_eq ((EuclideanSpace.proj (0 : Fin 4)).continuous.pow 2 |>.add
        ((EuclideanSpace.proj (1 : Fin 4)).continuous.pow 2)) continuous_const
    have h2 : IsClosed { x : Euc 4 | x 2 ^ 2 + x 3 ^ 2 = 1 } :=
      isClosed_eq ((EuclideanSpace.proj (2 : Fin 4)).continuous.pow 2 |>.add
        ((EuclideanSpace.proj (3 : Fin 4)).continuous.pow 2)) continuous_const
    exact h1.inter h2
  have huniv : (Set.univ : Set (Euc 4)) = cliffordCarrier ∪ cliffordCarrierᶜ :=
    (Set.union_compl_self _).symm
  rw [huniv, measure_union disjoint_compl_right hclosed.measurableSet.compl,
    cliffordVolMeasure_carrier, cliffordVolMeasure_compl, add_zero]
  exact ENNReal.ofReal_lt_top

lemma isCompact_cliffordCarrier : IsCompact cliffordCarrier := by
  have hclosed : IsClosed cliffordCarrier := by
    have h1 : IsClosed { x : Euc 4 | x 0 ^ 2 + x 1 ^ 2 = 1 } :=
      isClosed_eq ((EuclideanSpace.proj (0 : Fin 4)).continuous.pow 2 |>.add
        ((EuclideanSpace.proj (1 : Fin 4)).continuous.pow 2)) continuous_const
    have h2 : IsClosed { x : Euc 4 | x 2 ^ 2 + x 3 ^ 2 = 1 } :=
      isClosed_eq ((EuclideanSpace.proj (2 : Fin 4)).continuous.pow 2 |>.add
        ((EuclideanSpace.proj (3 : Fin 4)).continuous.pow 2)) continuous_const
    exact h1.inter h2
  have hsub : cliffordCarrier ⊆ Metric.closedBall (0 : Euc 4) 2 := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖x‖ ^ 2 = 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
      simp only [Real.norm_eq_abs, sq_abs]
      linarith [hx.1, hx.2]
    nlinarith [norm_nonneg x]
  exact (isCompact_closedBall (0 : Euc 4) 2).of_isClosed_subset hclosed hsub

/-- Block-diagonal rotation `SO(2) × SO(2)` acting isometrically on `Euc 4` and transitively on `T^2`. -/
noncomputable def cliffordRotLin (α β : ℝ) : Euc 4 →ₗ[ℝ] Euc 4 where
  toFun x := (EuclideanSpace.equiv (Fin 4) ℝ).symm
    ![Real.cos α * x 0 - Real.sin α * x 1, Real.sin α * x 0 + Real.cos α * x 1,
      Real.cos β * x 2 - Real.sin β * x 3, Real.sin β * x 2 + Real.cos β * x 3]
  map_add' x y := by
    ext i; fin_cases i <;> simp <;> ring
  map_smul' c x := by
    ext i; fin_cases i <;> simp <;> ring

noncomputable def cliffordRot (α β : ℝ) : Euc 4 ≃ₗᵢ[ℝ] Euc 4 where
  toLinearEquiv := LinearEquiv.ofLinearMap (cliffordRotLin α β) (cliffordRotLin (-α) (-β))
    (by
      ext x i
      have hα := Real.sin_sq_add_cos_sq α
      have hβ := Real.sin_sq_add_cos_sq β
      fin_cases i
      · change Real.cos α * (Real.cos (-α) * x 0 - Real.sin (-α) * x 1) -
            Real.sin α * (Real.sin (-α) * x 0 + Real.cos (-α) * x 1) = x 0
        rw [Real.cos_neg, Real.sin_neg]
        calc _ = (Real.sin α ^ 2 + Real.cos α ^ 2) * x 0 := by ring
          _ = x 0 := by rw [hα, one_mul]
      · change Real.sin α * (Real.cos (-α) * x 0 - Real.sin (-α) * x 1) +
            Real.cos α * (Real.sin (-α) * x 0 + Real.cos (-α) * x 1) = x 1
        rw [Real.cos_neg, Real.sin_neg]
        calc _ = (Real.sin α ^ 2 + Real.cos α ^ 2) * x 1 := by ring
          _ = x 1 := by rw [hα, one_mul]
      · change Real.cos β * (Real.cos (-β) * x 2 - Real.sin (-β) * x 3) -
            Real.sin β * (Real.sin (-β) * x 2 + Real.cos (-β) * x 3) = x 2
        rw [Real.cos_neg, Real.sin_neg]
        calc _ = (Real.sin β ^ 2 + Real.cos β ^ 2) * x 2 := by ring
          _ = x 2 := by rw [hβ, one_mul]
      · change Real.sin β * (Real.cos (-β) * x 2 - Real.sin (-β) * x 3) +
            Real.cos β * (Real.sin (-β) * x 2 + Real.cos (-β) * x 3) = x 3
        rw [Real.cos_neg, Real.sin_neg]
        calc _ = (Real.sin β ^ 2 + Real.cos β ^ 2) * x 3 := by ring
          _ = x 3 := by rw [hβ, one_mul])
    (by
      ext x i
      have hα := Real.sin_sq_add_cos_sq α
      have hβ := Real.sin_sq_add_cos_sq β
      fin_cases i
      · change Real.cos (-α) * (Real.cos α * x 0 - Real.sin α * x 1) -
            Real.sin (-α) * (Real.sin α * x 0 + Real.cos α * x 1) = x 0
        rw [Real.cos_neg, Real.sin_neg]
        calc _ = (Real.sin α ^ 2 + Real.cos α ^ 2) * x 0 := by ring
          _ = x 0 := by rw [hα, one_mul]
      · change Real.sin (-α) * (Real.cos α * x 0 - Real.sin α * x 1) +
            Real.cos (-α) * (Real.sin α * x 0 + Real.cos α * x 1) = x 1
        rw [Real.cos_neg, Real.sin_neg]
        calc _ = (Real.sin α ^ 2 + Real.cos α ^ 2) * x 1 := by ring
          _ = x 1 := by rw [hα, one_mul]
      · change Real.cos (-β) * (Real.cos β * x 2 - Real.sin β * x 3) -
            Real.sin (-β) * (Real.sin β * x 2 + Real.cos β * x 3) = x 2
        rw [Real.cos_neg, Real.sin_neg]
        calc _ = (Real.sin β ^ 2 + Real.cos β ^ 2) * x 2 := by ring
          _ = x 2 := by rw [hβ, one_mul]
      · change Real.sin (-β) * (Real.cos β * x 2 - Real.sin β * x 3) +
            Real.cos (-β) * (Real.sin β * x 2 + Real.cos β * x 3) = x 3
        rw [Real.cos_neg, Real.sin_neg]
        calc _ = (Real.sin β ^ 2 + Real.cos β ^ 2) * x 3 := by ring
          _ = x 3 := by rw [hβ, one_mul])
  norm_map' x := by
    have hsq : ‖cliffordRotLin α β x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_four]
      simp only [Real.norm_eq_abs, sq_abs]
      change (Real.cos α * x 0 - Real.sin α * x 1) ^ 2 + (Real.sin α * x 0 + Real.cos α * x 1) ^ 2 +
          (Real.cos β * x 2 - Real.sin β * x 3) ^ 2 + (Real.sin β * x 2 + Real.cos β * x 3) ^ 2 =
        x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2
      have hα := Real.sin_sq_add_cos_sq α
      have hβ := Real.sin_sq_add_cos_sq β
      calc _ = (Real.sin α ^ 2 + Real.cos α ^ 2) * (x 0 ^ 2 + x 1 ^ 2) +
            (Real.sin β ^ 2 + Real.cos β ^ 2) * (x 2 ^ 2 + x 3 ^ 2) := by ring
        _ = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 := by rw [hα, hβ]; ring
    change ‖cliffordRotLin α β x‖ = ‖x‖
    nlinarith [norm_nonneg (cliffordRotLin α β x), norm_nonneg x]

lemma cliffordRot_apply (α β : ℝ) (x : Euc 4) :
    (cliffordRot α β x) 0 = Real.cos α * x 0 - Real.sin α * x 1 ∧
    (cliffordRot α β x) 1 = Real.sin α * x 0 + Real.cos α * x 1 ∧
    (cliffordRot α β x) 2 = Real.cos β * x 2 - Real.sin β * x 3 ∧
    (cliffordRot α β x) 3 = Real.sin β * x 2 + Real.cos β * x 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rfl

lemma cliffordRot_cliffordMap (α β : ℝ) (w : Euc 2) :
    cliffordRot α β (cliffordMap w) =
      cliffordMap (euc2ToProd.symm (w 0 + α, w 1 + β)) := by
  obtain ⟨r0, r1, r2, r3⟩ := cliffordRot_apply α β (cliffordMap w)
  obtain ⟨m0, m1, m2, m3⟩ := cliffordMap_apply w
  obtain ⟨n0, n1, n2, n3⟩ := cliffordMap_apply (euc2ToProd.symm (w 0 + α, w 1 + β))
  obtain ⟨h0, h1⟩ := euc2ToProd_symm_apply (w 0 + α, w 1 + β)
  ext i
  fin_cases i
  · change (cliffordRot α β (cliffordMap w)) 0 = (cliffordMap (euc2ToProd.symm (w 0 + α, w 1 + β))) 0
    rw [r0, m0, m1, n0, h0, Real.cos_add]; ring
  · change (cliffordRot α β (cliffordMap w)) 1 = (cliffordMap (euc2ToProd.symm (w 0 + α, w 1 + β))) 1
    rw [r1, m0, m1, n1, h0, Real.sin_add]; ring
  · change (cliffordRot α β (cliffordMap w)) 2 = (cliffordMap (euc2ToProd.symm (w 0 + α, w 1 + β))) 2
    rw [r2, m2, m3, n2, h1, Real.cos_add]; ring
  · change (cliffordRot α β (cliffordMap w)) 3 = (cliffordMap (euc2ToProd.symm (w 0 + α, w 1 + β))) 3
    rw [r3, m2, m3, n3, h1, Real.sin_add]; ring

lemma cliffordRot_mem_iff (α β : ℝ) (x : Euc 4) :
    cliffordRot α β x ∈ cliffordCarrier ↔ x ∈ cliffordCarrier := by
  obtain ⟨r0, r1, r2, r3⟩ := cliffordRot_apply α β x
  have h1 : (cliffordRot α β x) 0 ^ 2 + (cliffordRot α β x) 1 ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
    rw [r0, r1]; have hα := Real.sin_sq_add_cos_sq α; nlinarith
  have h2 : (cliffordRot α β x) 2 ^ 2 + (cliffordRot α β x) 3 ^ 2 = x 2 ^ 2 + x 3 ^ 2 := by
    rw [r2, r3]; have hβ := Real.sin_sq_add_cos_sq β; nlinarith
  simp only [cliffordCarrier, Set.mem_ofPred_eq, h1, h2]

lemma cliffordRot_image_carrier (α β : ℝ) :
    cliffordRot α β '' cliffordCarrier = cliffordCarrier := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩; exact (cliffordRot_mem_iff α β x).mpr hx
  · intro hy
    refine ⟨(cliffordRot α β).symm y, ?_, (cliffordRot α β).apply_symm_apply y⟩
    rw [← cliffordRot_mem_iff α β, (cliffordRot α β).apply_symm_apply]
    exact hy

lemma cliffordRot_map_volMeasure (α β : ℝ) :
    Measure.map (cliffordRot α β) cliffordVolMeasure = cliffordVolMeasure := by
  rw [cliffordVolMeasure, Measure.map_map (cliffordRot α β).continuous.measurable
    continuous_cliffordMap.measurable]
  -- Factor `cliffordRot α β ∘ cliffordMap` through the 2D wrap-mod-2π shift on `cliffordSquare`
  let shift2 : Euc 2 → Euc 2 := fun w => euc2ToProd.symm (wrap2pi (w 0 + α), wrap2pi (w 1 + β))
  have hcomp : (fun w => cliffordRot α β (cliffordMap w)) = cliffordMap ∘ shift2 := by
    ext w i
    rw [cliffordRot_cliffordMap]
    obtain ⟨h0, h1⟩ := euc2ToProd_symm_apply (w 0 + α, w 1 + β)
    obtain ⟨h0', h1'⟩ := euc2ToProd_symm_apply (wrap2pi (w 0 + α), wrap2pi (w 1 + β))
    fin_cases i <;>
      simp [shift2, cliffordMap, h0, h1, h0', h1', cos_wrap2pi, sin_wrap2pi]
  have hshift_mp : MeasurePreserving shift2 (volume.restrict cliffordSquare)
      (volume.restrict cliffordSquare) := by
    let I : Set ℝ := Set.Ico 0 (2 * Real.pi)
    have hsq_pre : cliffordSquare = euc2ToProd ⁻¹' (I ×ˢ I) := by
      ext w; simp [cliffordSquare, I, euc2ToProd_apply]
    have hmp_e : MeasurePreserving euc2ToProd (volume.restrict cliffordSquare)
        ((volume.restrict I).prod (volume.restrict I)) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod, hsq_pre]
      exact euc2ToProd_measurePreserving.restrict_preimage (measurableSet_Ico.prod measurableSet_Ico)
    have hmp_prod : MeasurePreserving
        (Prod.map (fun t => wrap2pi (t + α)) (fun t => wrap2pi (t + β)))
        ((volume.restrict I).prod (volume.restrict I))
        ((volume.restrict I).prod (volume.restrict I)) :=
      (wrap2pi_shift_measurePreserving α).prod (wrap2pi_shift_measurePreserving β)
    have hmp_inv : MeasurePreserving euc2ToProd.symm
        ((volume.restrict I).prod (volume.restrict I)) (volume.restrict cliffordSquare) := by
      have h := euc2ToProd_measurePreserving.symm.restrict_preimage measurableSet_cliffordSquare
      have hpre' : euc2ToProd.symm ⁻¹' cliffordSquare = I ×ˢ I := by
        ext ⟨u, v⟩
        obtain ⟨h0, h1⟩ := euc2ToProd_symm_apply (u, v)
        simp [cliffordSquare, I, h0, h1]
      rw [hpre', Measure.volume_eq_prod, ← Measure.prod_restrict] at h
      exact h
    have hdef : shift2 = euc2ToProd.symm ∘
        Prod.map (fun t => wrap2pi (t + α)) (fun t => wrap2pi (t + β)) ∘ euc2ToProd := by
      ext w; simp [shift2, euc2ToProd_apply]
    rw [hdef]
    exact hmp_inv.comp (hmp_prod.comp hmp_e)
  change Measure.map (fun w => cliffordRot α β (cliffordMap w)) (volume.restrict cliffordSquare) = _
  rw [hcomp, ← Measure.map_map continuous_cliffordMap.measurable hshift_mp.measurable, hshift_mp.map_eq]

/-- Every point on `cliffordCarrier` has angle coordinates in `cliffordSquare`. -/
lemma exists_cliffordMap_eq {x : Euc 4} (hx : x ∈ cliffordCarrier) :
    ∃ w ∈ cliffordSquare, cliffordMap w = x := by
  let θ : ℝ := wrap2pi (Complex.arg ⟨x 0, x 1⟩)
  let φ : ℝ := wrap2pi (Complex.arg ⟨x 2, x 3⟩)
  refine ⟨euc2ToProd.symm (θ, φ), ?_, ?_⟩
  · obtain ⟨h0, h1⟩ := euc2ToProd_symm_apply (θ, φ)
    exact ⟨by rw [h0]; exact wrap2pi_mem_Ico _, by rw [h1]; exact wrap2pi_mem_Ico _⟩
  · obtain ⟨h0, h1⟩ := euc2ToProd_symm_apply (θ, φ)
    have hz1 : ‖(⟨x 0, x 1⟩ : ℂ)‖ = 1 := by
      rw [Complex.norm_def, Complex.normSq_apply]
      simpa [sq] using congrArg Real.sqrt hx.1
    have hz2 : ‖(⟨x 2, x 3⟩ : ℂ)‖ = 1 := by
      rw [Complex.norm_def, Complex.normSq_apply]
      simpa [sq] using congrArg Real.sqrt hx.2
    have hz1_ne : (⟨x 0, x 1⟩ : ℂ) ≠ 0 := by intro h0; rw [h0, norm_zero] at hz1; norm_num at hz1
    have hz2_ne : (⟨x 2, x 3⟩ : ℂ) ≠ 0 := by intro h0; rw [h0, norm_zero] at hz2; norm_num at hz2
    have hc1 : Real.cos (Complex.arg ⟨x 0, x 1⟩) = x 0 := by
      have := Complex.cos_arg hz1_ne
      rw [hz1, div_one] at this; exact this
    have hs1 : Real.sin (Complex.arg ⟨x 0, x 1⟩) = x 1 := by
      have := Complex.sin_arg (⟨x 0, x 1⟩ : ℂ)
      rw [hz1, div_one] at this; exact this
    have hc2 : Real.cos (Complex.arg ⟨x 2, x 3⟩) = x 2 := by
      have := Complex.cos_arg hz2_ne
      rw [hz2, div_one] at this; exact this
    have hs2 : Real.sin (Complex.arg ⟨x 2, x 3⟩) = x 3 := by
      have := Complex.sin_arg (⟨x 2, x 3⟩ : ℂ)
      rw [hz2, div_one] at this; exact this
    ext i
    fin_cases i <;>
      simp [cliffordMap, h0, h1, θ, φ, cos_wrap2pi, sin_wrap2pi, hc1, hs1, hc2, hs2]

/-- Injectivity of `cliffordMap` on `cliffordSquare`. -/
lemma cliffordMap_injOn_square : Set.InjOn cliffordMap cliffordSquare := by
  intro w₁ hw₁ w₂ hw₂ heq
  have hc0 : Real.cos (w₁ 0) = Real.cos (w₂ 0) := by
    have := congrArg (fun x : Euc 4 => x 0) heq; simpa [cliffordMap] using this
  have hs0 : Real.sin (w₁ 0) = Real.sin (w₂ 0) := by
    have := congrArg (fun x : Euc 4 => x 1) heq; simpa [cliffordMap] using this
  have hc1 : Real.cos (w₁ 1) = Real.cos (w₂ 1) := by
    have := congrArg (fun x : Euc 4 => x 2) heq; simpa [cliffordMap] using this
  have hs1 : Real.sin (w₁ 1) = Real.sin (w₂ 1) := by
    have := congrArg (fun x : Euc 4 => x 3) heq; simpa [cliffordMap] using this
  have h1d : ∀ a b : ℝ, a ∈ Set.Ico (0 : ℝ) (2 * Real.pi) → b ∈ Set.Ico (0 : ℝ) (2 * Real.pi) →
      Real.cos a = Real.cos b → Real.sin a = Real.sin b → a = b := by
    intro a b ha hb hc hs
    have hcos_sub : Real.cos (a - b) = 1 := by
      rw [Real.cos_sub, hc, hs]; simpa [sq] using Real.cos_sq_add_sin_sq b
    have hsin_half : Real.sin ((a - b) / 2) = 0 := by
      have hsq := chord_sq_circle a b
      rw [hc, hs] at hsq
      have : Real.sin ((a - b) / 2) ^ 2 = 0 := by linarith
      exact sq_eq_zero_iff.mp this
    rw [Real.sin_eq_zero_iff] at hsin_half
    obtain ⟨k, hk⟩ := hsin_half
    have hdiff : a - b = (k : ℝ) * (2 * Real.pi) := by linarith
    have hk0 : k = 0 := by
      by_contra hkne
      have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hkne
      have hge : 2 * Real.pi ≤ |a - b| := by
        rw [hdiff, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
        nlinarith [Real.pi_pos]
      have hlt : |a - b| < 2 * Real.pi := by
        rw [abs_lt]; exact ⟨by linarith [ha.1, hb.2], by linarith [ha.2, hb.1]⟩
      linarith
    subst hk0; simp at hdiff; linarith
  ext i
  fin_cases i
  · exact h1d (w₁ 0) (w₂ 0) hw₁.1 hw₂.1 hc0 hs0
  · exact h1d (w₁ 1) (w₂ 1) hw₁.2 hw₂.2 hc1 hs1

/-- Core volume-preserving property on any shifted square of side `< 2π`:
if `E ⊆ { w | ∀ r, a r ≤ w r ∧ w r < a r + 2π }` is measurable, then
`cliffordVolMeasure (cliffordMap '' E) = volume E`. -/
lemma cliffordVolMeasure_image_eq_volume {a : Euc 2} {E : Set (Euc 2)}
    (hE_meas : MeasurableSet E)
    (hE_sub : E ⊆ { w : Euc 2 | ∀ r : Fin 2, a r ≤ w r ∧ w r < a r + 2 * Real.pi }) :
    cliffordVolMeasure (cliffordMap '' E) = volume E := by
  let E0 : Set (Euc 2) := (fun w => w - a) '' E
  have hE0_sub : E0 ⊆ cliffordSquare := by
    rintro _ ⟨w, hw, rfl⟩
    have hwa : ∀ r : Fin 2, a r ≤ w r ∧ w r < a r + 2 * Real.pi := hE_sub hw
    exact ⟨⟨by simp only [PiLp.sub_apply]; linarith [(hwa 0).1],
        by simp only [PiLp.sub_apply]; linarith [(hwa 0).2]⟩,
      ⟨by simp only [PiLp.sub_apply]; linarith [(hwa 1).1],
        by simp only [PiLp.sub_apply]; linarith [(hwa 1).2]⟩⟩
  have hE0_pre : E0 = (fun w => w + a) ⁻¹' E := by
    ext w
    constructor
    · rintro ⟨u, hu, rfl⟩; simpa using hu
    · intro hw; exact ⟨w + a, hw, by abel_nf⟩
  have hE0_meas : MeasurableSet E0 := by
    rw [hE0_pre]; exact hE_meas.preimage (measurable_id.add measurable_const)
  have hvol_E0 : volume E0 = volume E := by
    rw [hE0_pre, MeasureTheory.measure_preimage_add_right]
  have himg_eq : cliffordMap '' E = cliffordRot (a 0) (a 1) '' (cliffordMap '' E0) := by
    ext y
    constructor
    · rintro ⟨w, hw, rfl⟩
      refine ⟨cliffordMap (w - a), ⟨w - a, ⟨w, hw, rfl⟩, rfl⟩, ?_⟩
      rw [cliffordRot_cliffordMap]
      congr 1; ext i
      obtain ⟨h0, h1⟩ := euc2ToProd_symm_apply ((w - a) 0 + a 0, (w - a) 1 + a 1)
      fin_cases i
      · change (euc2ToProd.symm ((w - a) 0 + a 0, (w - a) 1 + a 1)) 0 = w 0
        rw [h0]; simp
      · change (euc2ToProd.symm ((w - a) 0 + a 0, (w - a) 1 + a 1)) 1 = w 1
        rw [h1]; simp
    · rintro ⟨_, ⟨_, ⟨w, hw, rfl⟩, rfl⟩, rfl⟩
      refine ⟨w, hw, ?_⟩
      rw [cliffordRot_cliffordMap]
      congr 1; ext i
      obtain ⟨h0, h1⟩ := euc2ToProd_symm_apply ((w - a) 0 + a 0, (w - a) 1 + a 1)
      fin_cases i
      · change w 0 = (euc2ToProd.symm ((w - a) 0 + a 0, (w - a) 1 + a 1)) 0
        rw [h0]; simp
      · change w 1 = (euc2ToProd.symm ((w - a) 0 + a 0, (w - a) 1 + a 1)) 1
        rw [h1]; simp
  have hE0_img_meas : MeasurableSet (cliffordMap '' E0) := by
    -- `cliffordMap` restricted to `cliffordSquare` is injective and continuous on a Borel set
    -- Wait: use `MeasurableEmbedding` of `cliffordMap` on `cliffordSquare`!
    -- Even simpler: `cliffordMap '' E0` is the preimage of `E0` under the measurable inverse `cliffordInv` on `cliffordCarrier`!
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
        obtain ⟨h0, h1⟩ := euc2ToProd_symm_apply
          (wrap2pi (Complex.arg ⟨(cliffordMap w) 0, (cliffordMap w) 1⟩),
           wrap2pi (Complex.arg ⟨(cliffordMap w) 2, (cliffordMap w) 3⟩))
        exact ⟨by rw [h0]; exact wrap2pi_mem_Ico _, by rw [h1]; exact wrap2pi_mem_Ico _⟩
      refine cliffordMap_injOn_square hmem hw ?_
      have hx := cliffordMap_mem w
      obtain ⟨h0, h1⟩ := euc2ToProd_symm_apply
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
        rw [c0]; dsimp only [invM]; rw [h0, cos_wrap2pi, hc1]
      · change (cliffordMap (invM (cliffordMap w))) 1 = (cliffordMap w) 1
        rw [c1]; dsimp only [invM]; rw [h0, sin_wrap2pi, hs1]
      · change (cliffordMap (invM (cliffordMap w))) 2 = (cliffordMap w) 2
        rw [c2]; dsimp only [invM]; rw [h1, cos_wrap2pi, hc2]
      · change (cliffordMap (invM (cliffordMap w))) 3 = (cliffordMap w) 3
        rw [c3]; dsimp only [invM]; rw [h1, sin_wrap2pi, hs2]
    have hset_eq : cliffordMap '' E0 = cliffordCarrier ∩ invM ⁻¹' E0 := by
      ext x
      constructor
      · rintro ⟨w, hw, rfl⟩
        exact ⟨cliffordMap_mem w, by simp [hinv_left w (hE0_sub hw), hw]⟩
      · rintro ⟨hx, hinvx⟩
        obtain ⟨w, hw, rfl⟩ := exists_cliffordMap_eq hx
        rw [Set.mem_preimage, hinv_left w hw] at hinvx
        exact ⟨w, hinvx, rfl⟩
    rw [hset_eq]
    exact isCompact_cliffordCarrier.isClosed.measurableSet.inter (hinv_meas hE0_meas)
  rw [himg_eq]
  have hrot_meas : cliffordVolMeasure (cliffordRot (a 0) (a 1) '' (cliffordMap '' E0)) =
      cliffordVolMeasure (cliffordMap '' E0) := by
    have hmp : MeasurePreserving (cliffordRot (a 0) (a 1)) cliffordVolMeasure cliffordVolMeasure :=
      ⟨(cliffordRot (a 0) (a 1)).continuous.measurable, cliffordRot_map_volMeasure (a 0) (a 1)⟩
    have hpre : (cliffordRot (a 0) (a 1)) ⁻¹' (cliffordRot (a 0) (a 1) '' (cliffordMap '' E0)) =
        cliffordMap '' E0 := (cliffordRot (a 0) (a 1)).injective.preimage_image _
    have himg_m : MeasurableSet (cliffordRot (a 0) (a 1) '' (cliffordMap '' E0)) := by
      have : cliffordRot (a 0) (a 1) '' (cliffordMap '' E0) =
          (cliffordRot (a 0) (a 1)).symm ⁻¹' (cliffordMap '' E0) :=
        (cliffordRot (a 0) (a 1)).toEquiv.image_eq_preimage_symm _
      rw [this]; exact hE0_img_meas.preimage (cliffordRot (a 0) (a 1)).symm.continuous.measurable
    rw [← hmp.measure_preimage himg_m.nullMeasurableSet, hpre]
  rw [hrot_meas, cliffordVolMeasure, Measure.map_apply continuous_cliffordMap.measurable hE0_img_meas,
    Measure.restrict_apply (continuous_cliffordMap.measurable hE0_img_meas)]
  have hpre_eq : cliffordMap ⁻¹' (cliffordMap '' E0) ∩ cliffordSquare = E0 := by
    ext w
    constructor
    · rintro ⟨⟨u, hu, heq⟩, hw⟩
      have hwu := cliffordMap_injOn_square (hE0_sub hu) hw heq
      rwa [← hwu]
    · intro hw
      exact ⟨⟨w, hw, rfl⟩, hE0_sub hw⟩
  rw [hpre_eq, hvol_E0]

/-! ### Geodesic distance, `invExp`, and `tanProj` on `cliffordCarrier` -/

/-- Signed shortest angle difference `Δθ ∈ (-π, π]` from `(x₀, x₁) ∈ S^1` to `(y₀, y₁) ∈ S^1`. -/
noncomputable def s1Diff (x₀ x₁ y₀ y₁ : ℝ) : ℝ :=
  Complex.arg ⟨x₀ * y₀ + x₁ * y₁, x₀ * y₁ - x₁ * y₀⟩

/-- Normal-coordinate inverse exponential map `invExp : T^2 × T^2 → Euc 2`. -/
noncomputable def cliffordInvExp (x y : Euc 4) : Euc 2 :=
  euc2ToProd.symm (s1Diff (x 0) (x 1) (y 0) (y 1), s1Diff (x 2) (x 3) (y 2) (y 3))

/-- Intrinsic geodesic distance `ϱ(x, y) = ‖invExp x y‖` on `T^2`. -/
noncomputable def cliffordGeodDist (x y : Euc 4) : ℝ≥0∞ :=
  ENNReal.ofReal ‖cliffordInvExp x y‖

/-- Orthogonal tangent projection `tanProj x v ∈ Euc 2` on `T^2`. -/
noncomputable def cliffordTanProj (x v : Euc 4) : Euc 2 :=
  euc2ToProd.symm (-x 1 * v 0 + x 0 * v 1, -x 3 * v 2 + x 2 * v 3)

lemma s1Diff_self {a b : ℝ} (hab : a ^ 2 + b ^ 2 = 1) : s1Diff a b a b = 0 := by
  unfold s1Diff
  have h1 : a * a + b * b = 1 := by nlinarith
  have h2 : a * b - b * a = 0 := by ring
  have hz : (⟨a * a + b * b, a * b - b * a⟩ : ℂ) = 1 := by
    apply Complex.ext <;> simp [h1, h2]
  rw [hz, Complex.arg_one]

lemma s1Diff_cos_sin (a b : ℝ) (h : |b - a| < Real.pi) :
    s1Diff (Real.cos a) (Real.sin a) (Real.cos b) (Real.sin b) = b - a := by
  unfold s1Diff
  have hz : (⟨Real.cos a * Real.cos b + Real.sin a * Real.sin b,
      Real.cos a * Real.sin b - Real.sin a * Real.cos b⟩ : ℂ) =
      Complex.exp (((b - a : ℝ) : ℂ) * Complex.I) := by
    apply Complex.ext
    · simp only [Complex.exp_ofReal_mul_I_re, Real.cos_sub]; ring
    · simp only [Complex.exp_ofReal_mul_I_im, Real.sin_sub]; ring
  rw [hz, Complex.arg_exp_mul_I]
  exact Real.Angle.toReal_coe_eq_self_iff.mpr ⟨by linarith [abs_lt.mp h], by linarith [abs_lt.mp h]⟩

lemma s1Diff_abs_symm {x₀ x₁ y₀ y₁ : ℝ}
    (hx : x₀ ^ 2 + x₁ ^ 2 = 1) (hy : y₀ ^ 2 + y₁ ^ 2 = 1) :
    |s1Diff x₀ x₁ y₀ y₁| = |s1Diff y₀ y₁ x₀ x₁| := by
  unfold s1Diff
  let z : ℂ := ⟨x₀ * y₀ + x₁ * y₁, x₀ * y₁ - x₁ * y₀⟩
  have hconj : (⟨y₀ * x₀ + y₁ * x₁, y₀ * x₁ - y₁ * x₀⟩ : ℂ) = starRingEnd ℂ z := by
    apply Complex.ext <;> simp [z] <;> ring
  change |z.arg| = |({ re := y₀ * x₀ + y₁ * x₁, im := y₀ * x₁ - y₁ * x₀ } : ℂ).arg|
  rw [hconj]
  by_cases him : z.im = 0 ∧ z.re ≤ 0
  · have hre : z.re = -1 := by
      have hsq : z.re ^ 2 + z.im ^ 2 = 1 := by
        dsimp [z]; nlinarith [hx, hy]
      rw [him.1] at hsq
      nlinarith [him.2]
    have hz : z = -1 := Complex.ext hre (by simp [him.1])
    rw [hz, map_neg, map_one]
  · have harg := Complex.arg_conj z
    rcases eq_or_ne z.im 0 with h0 | hne
    · have hz_eq : starRingEnd ℂ z = z := Complex.ext rfl (by simp [h0])
      rw [hz_eq]
    · have hnot : ¬ (z.arg = Real.pi) := by
        intro hpi
        have hsin := Complex.sin_arg z
        rw [hpi, Real.sin_pi] at hsin
        have hnorm : ‖z‖ = 1 := by
          rw [Complex.norm_def, Complex.normSq_apply]
          have hsq : z.re * z.re + z.im * z.im = 1 := by dsimp [z]; nlinarith [hx, hy]
          rw [hsq, Real.sqrt_one]
        rw [hnorm, div_one] at hsin
        exact hne hsin.symm
      rw [harg]
      simp only [hnot, ↓reduceIte, abs_neg]

lemma s1Diff_triangle {x₀ x₁ y₀ y₁ z₀ z₁ : ℝ}
    (hx : x₀ ^ 2 + x₁ ^ 2 = 1) (hy : y₀ ^ 2 + y₁ ^ 2 = 1) (hz : z₀ ^ 2 + z₁ ^ 2 = 1) :
    |s1Diff x₀ x₁ z₀ z₁| ≤ |s1Diff x₀ x₁ y₀ y₁| + |s1Diff y₀ y₁ z₀ z₁| := by
  let u : ℂ := ⟨x₀ * y₀ + x₁ * y₁, x₀ * y₁ - x₁ * y₀⟩
  let v : ℂ := ⟨y₀ * z₀ + y₁ * z₁, y₀ * z₁ - y₁ * z₀⟩
  have hu_ne : u ≠ 0 := by
    intro h0
    have hsq : u.re ^ 2 + u.im ^ 2 = 1 := by dsimp [u]; nlinarith [hx, hy]
    rw [h0] at hsq; norm_num at hsq
  have hv_ne : v ≠ 0 := by
    intro h0
    have hsq : v.re ^ 2 + v.im ^ 2 = 1 := by dsimp [v]; nlinarith [hy, hz]
    rw [h0] at hsq; norm_num at hsq
  have huv : u * v = ⟨x₀ * z₀ + x₁ * z₁, x₀ * z₁ - x₁ * z₀⟩ := by
    apply Complex.ext
    · simp only [Complex.mul_re, u, v]
      calc (x₀ * y₀ + x₁ * y₁) * (y₀ * z₀ + y₁ * z₁) - (x₀ * y₁ - x₁ * y₀) * (y₀ * z₁ - y₁ * z₀)
          = (y₀ ^ 2 + y₁ ^ 2) * (x₀ * z₀ + x₁ * z₁) := by ring
        _ = x₀ * z₀ + x₁ * z₁ := by rw [hy, one_mul]
    · simp only [Complex.mul_im, u, v]
      calc (x₀ * y₀ + x₁ * y₁) * (y₀ * z₁ - y₁ * z₀) + (x₀ * y₁ - x₁ * y₀) * (y₀ * z₀ + y₁ * z₁)
          = (y₀ ^ 2 + y₁ ^ 2) * (x₀ * z₁ - x₁ * z₀) := by ring
        _ = x₀ * z₁ - x₁ * z₀ := by rw [hy, one_mul]
  unfold s1Diff
  rw [← huv]
  exact abs_arg_mul_le hu_ne hv_ne

lemma s1Diff_chord_sq {x₀ x₁ y₀ y₁ : ℝ}
    (hx : x₀ ^ 2 + x₁ ^ 2 = 1) (hy : y₀ ^ 2 + y₁ ^ 2 = 1) :
    (x₀ - y₀) ^ 2 + (x₁ - y₁) ^ 2 = 4 * Real.sin (s1Diff x₀ x₁ y₀ y₁ / 2) ^ 2 := by
  let z : ℂ := ⟨x₀ * y₀ + x₁ * y₁, x₀ * y₁ - x₁ * y₀⟩
  have hz_norm : ‖z‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_apply]
    have hsq : z.re * z.re + z.im * z.im = 1 := by dsimp [z]; nlinarith [hx, hy]
    rw [hsq, Real.sqrt_one]
  have hz_ne : z ≠ 0 := by intro h0; rw [h0, norm_zero] at hz_norm; norm_num at hz_norm
  have hcos : Real.cos (s1Diff x₀ x₁ y₀ y₁) = x₀ * y₀ + x₁ * y₁ := by
    unfold s1Diff
    have := Complex.cos_arg hz_ne
    rw [hz_norm, div_one] at this
    exact this
  have h1 : (x₀ - y₀) ^ 2 + (x₁ - y₁) ^ 2 = 2 - 2 * Real.cos (s1Diff x₀ x₁ y₀ y₁) := by
    rw [hcos]; nlinarith [hx, hy]
  have h2 : Real.cos (s1Diff x₀ x₁ y₀ y₁) = 1 - 2 * Real.sin (s1Diff x₀ x₁ y₀ y₁ / 2) ^ 2 := by
    have := Real.cos_two_mul (s1Diff x₀ x₁ y₀ y₁ / 2)
    have hsq := Real.sin_sq_add_cos_sq (s1Diff x₀ x₁ y₀ y₁ / 2)
    have hmul : 2 * (s1Diff x₀ x₁ y₀ y₁ / 2) = s1Diff x₀ x₁ y₀ y₁ := by ring
    rw [hmul] at this; linarith
  linarith

lemma s1Diff_sin {x₀ x₁ y₀ y₁ : ℝ}
    (hx : x₀ ^ 2 + x₁ ^ 2 = 1) (hy : y₀ ^ 2 + y₁ ^ 2 = 1) :
    Real.sin (s1Diff x₀ x₁ y₀ y₁) = x₀ * y₁ - x₁ * y₀ := by
  let z : ℂ := ⟨x₀ * y₀ + x₁ * y₁, x₀ * y₁ - x₁ * y₀⟩
  have hz_norm : ‖z‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_apply]
    have hsq : z.re * z.re + z.im * z.im = 1 := by dsimp [z]; nlinarith [hx, hy]
    rw [hsq, Real.sqrt_one]
  unfold s1Diff
  have := Complex.sin_arg z
  rw [hz_norm, div_one] at this
  exact this

lemma cliffordInvExp_norm_ge_chord {x y : Euc 4} (hx : x ∈ cliffordCarrier) (hy : y ∈ cliffordCarrier) :
    ‖x - y‖ ≤ ‖cliffordInvExp x y‖ := by
  have hsq : ‖x - y‖ ^ 2 ≤ ‖cliffordInvExp x y‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    obtain ⟨h0, h1⟩ := euc2ToProd_symm_apply (s1Diff (x 0) (x 1) (y 0) (y 1), s1Diff (x 2) (x 3) (y 2) (y 3))
    rw [cliffordInvExp, h0, h1]
    have hc1 := s1Diff_chord_sq hx.1 hy.1
    have hc2 := s1Diff_chord_sq hx.2 hy.2
    have hle1 : 4 * Real.sin (s1Diff (x 0) (x 1) (y 0) (y 1) / 2) ^ 2 ≤ s1Diff (x 0) (x 1) (y 0) (y 1) ^ 2 := by
      have hs : |Real.sin (s1Diff (x 0) (x 1) (y 0) (y 1) / 2)| ≤ |s1Diff (x 0) (x 1) (y 0) (y 1) / 2| :=
        Real.abs_sin_le_abs
      have hsq1 : Real.sin (s1Diff (x 0) (x 1) (y 0) (y 1) / 2) ^ 2 ≤ (s1Diff (x 0) (x 1) (y 0) (y 1) / 2) ^ 2 := by
        nlinarith [sq_abs (Real.sin (s1Diff (x 0) (x 1) (y 0) (y 1) / 2)),
          sq_abs (s1Diff (x 0) (x 1) (y 0) (y 1) / 2),
          abs_nonneg (Real.sin (s1Diff (x 0) (x 1) (y 0) (y 1) / 2)),
          abs_nonneg (s1Diff (x 0) (x 1) (y 0) (y 1) / 2)]
      linarith
    have hle2 : 4 * Real.sin (s1Diff (x 2) (x 3) (y 2) (y 3) / 2) ^ 2 ≤ s1Diff (x 2) (x 3) (y 2) (y 3) ^ 2 := by
      have hs : |Real.sin (s1Diff (x 2) (x 3) (y 2) (y 3) / 2)| ≤ |s1Diff (x 2) (x 3) (y 2) (y 3) / 2| :=
        Real.abs_sin_le_abs
      have hsq2 : Real.sin (s1Diff (x 2) (x 3) (y 2) (y 3) / 2) ^ 2 ≤ (s1Diff (x 2) (x 3) (y 2) (y 3) / 2) ^ 2 := by
        nlinarith [sq_abs (Real.sin (s1Diff (x 2) (x 3) (y 2) (y 3) / 2)),
          sq_abs (s1Diff (x 2) (x 3) (y 2) (y 3) / 2),
          abs_nonneg (Real.sin (s1Diff (x 2) (x 3) (y 2) (y 3) / 2)),
          abs_nonneg (s1Diff (x 2) (x 3) (y 2) (y 3) / 2)]
      linarith
    linarith
  nlinarith [norm_nonneg (x - y), norm_nonneg (cliffordInvExp x y)]

lemma cliffordInvExp_norm_le_pi_div_two_mul_chord {x y : Euc 4}
    (hx : x ∈ cliffordCarrier) (hy : y ∈ cliffordCarrier) :
    ‖cliffordInvExp x y‖ ≤ (Real.pi / 2) * ‖x - y‖ := by
  have hsq : ‖cliffordInvExp x y‖ ^ 2 ≤ ((Real.pi / 2) * ‖x - y‖) ^ 2 := by
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_four]
    simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    obtain ⟨h0, h1⟩ := euc2ToProd_symm_apply (s1Diff (x 0) (x 1) (y 0) (y 1), s1Diff (x 2) (x 3) (y 2) (y 3))
    rw [cliffordInvExp, h0, h1]
    have hc1 := s1Diff_chord_sq hx.1 hy.1
    have hc2 := s1Diff_chord_sq hx.2 hy.2
    have hg1 := chord_circle_ge_linear (u := s1Diff (x 0) (x 1) (y 0) (y 1)) (Complex.abs_arg_le_pi _)
    have hg2 := chord_circle_ge_linear (u := s1Diff (x 2) (x 3) (y 2) (y 3)) (Complex.abs_arg_le_pi _)
    have h1sq : s1Diff (x 0) (x 1) (y 0) (y 1) ^ 2 ≤
        (Real.pi / 2) ^ 2 * ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) := by
      have hpos : 0 ≤ (2 / Real.pi) * |s1Diff (x 0) (x 1) (y 0) (y 1)| := by positivity
      have hs : ((2 / Real.pi) * |s1Diff (x 0) (x 1) (y 0) (y 1)|) ^ 2 ≤
          (2 * |Real.sin (s1Diff (x 0) (x 1) (y 0) (y 1) / 2)|) ^ 2 := by
        nlinarith [abs_nonneg (Real.sin (s1Diff (x 0) (x 1) (y 0) (y 1) / 2))]
      rw [mul_pow, mul_pow, sq_abs, sq_abs] at hs
      have hsq_eq : 2 ^ 2 * Real.sin (s1Diff (x 0) (x 1) (y 0) (y 1) / 2) ^ 2 =
          (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by linarith [hc1]
      rw [hsq_eq] at hs
      have hpi2 : (Real.pi / 2) ^ 2 * (2 / Real.pi) ^ 2 = 1 := by field_simp [Real.pi_pos.ne']
      calc s1Diff (x 0) (x 1) (y 0) (y 1) ^ 2
          = (Real.pi / 2) ^ 2 * ((2 / Real.pi) ^ 2 * s1Diff (x 0) (x 1) (y 0) (y 1) ^ 2) := by
            rw [← mul_assoc, hpi2, one_mul]
        _ ≤ (Real.pi / 2) ^ 2 * ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) :=
            mul_le_mul_of_nonneg_left hs (sq_nonneg _)
    have h2sq : s1Diff (x 2) (x 3) (y 2) (y 3) ^ 2 ≤
        (Real.pi / 2) ^ 2 * ((x 2 - y 2) ^ 2 + (x 3 - y 3) ^ 2) := by
      have hpos : 0 ≤ (2 / Real.pi) * |s1Diff (x 2) (x 3) (y 2) (y 3)| := by positivity
      have hs : ((2 / Real.pi) * |s1Diff (x 2) (x 3) (y 2) (y 3)|) ^ 2 ≤
          (2 * |Real.sin (s1Diff (x 2) (x 3) (y 2) (y 3) / 2)|) ^ 2 := by
        nlinarith [abs_nonneg (Real.sin (s1Diff (x 2) (x 3) (y 2) (y 3) / 2))]
      rw [mul_pow, mul_pow, sq_abs, sq_abs] at hs
      have hsq_eq : 2 ^ 2 * Real.sin (s1Diff (x 2) (x 3) (y 2) (y 3) / 2) ^ 2 =
          (x 2 - y 2) ^ 2 + (x 3 - y 3) ^ 2 := by linarith [hc2]
      rw [hsq_eq] at hs
      have hpi2 : (Real.pi / 2) ^ 2 * (2 / Real.pi) ^ 2 = 1 := by field_simp [Real.pi_pos.ne']
      calc s1Diff (x 2) (x 3) (y 2) (y 3) ^ 2
          = (Real.pi / 2) ^ 2 * ((2 / Real.pi) ^ 2 * s1Diff (x 2) (x 3) (y 2) (y 3) ^ 2) := by
            rw [← mul_assoc, hpi2, one_mul]
        _ ≤ (Real.pi / 2) ^ 2 * ((x 2 - y 2) ^ 2 + (x 3 - y 3) ^ 2) :=
            mul_le_mul_of_nonneg_left hs (sq_nonneg _)
    linarith
  have hrhs_nn : 0 ≤ (Real.pi / 2) * ‖x - y‖ := mul_nonneg (by positivity) (norm_nonneg _)
  nlinarith [norm_nonneg (cliffordInvExp x y), hrhs_nn]

lemma cliffordInvExp_chord_refine {x y : Euc 4}
    (hx : x ∈ cliffordCarrier) (hy : y ∈ cliffordCarrier) (hshort : ‖x - y‖ ≤ 1 / 2) :
    ‖cliffordInvExp x y‖ ≤ ‖x - y‖ * (1 + 2 * ‖x - y‖ ^ 2) := by
  have hpi2 : ‖cliffordInvExp x y‖ ≤ (Real.pi / 2) * ‖x - y‖ :=
    cliffordInvExp_norm_le_pi_div_two_mul_chord hx hy
  have hlt1 : ‖cliffordInvExp x y‖ ≤ 1 := by
    have hpi : Real.pi < 4 := Real.pi_lt_four
    nlinarith [norm_nonneg (x - y)]
  obtain ⟨h0, h1⟩ := euc2ToProd_symm_apply (s1Diff (x 0) (x 1) (y 0) (y 1), s1Diff (x 2) (x 3) (y 2) (y 3))
  set u := s1Diff (x 0) (x 1) (y 0) (y 1)
  set v := s1Diff (x 2) (x 3) (y 2) (y 3)
  have hu2v2 : ‖cliffordInvExp x y‖ ^ 2 = u ^ 2 + v ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, cliffordInvExp, h0, h1]
    simp [Real.norm_eq_abs, sq_abs]
  have hchord2 : ‖x - y‖ ^ 2 = 4 * Real.sin (u / 2) ^ 2 + 4 * Real.sin (v / 2) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    linarith [s1Diff_chord_sq hx.1 hy.1, s1Diff_chord_sq hx.2 hy.2]
  have hsin_lb : ∀ t : ℝ, |t| ≤ 1 → t ^ 2 - t ^ 4 / 12 ≤ 4 * Real.sin (t / 2) ^ 2 := by
    intro t ht
    have h1 := sin_ge_sub_cube_div_six (x := |t| / 2) (by positivity)
    have habs_sin : |Real.sin (t / 2)| = Real.sin (|t| / 2) := by
      rcases le_total 0 t with ht0 | ht0
      · have ht_le1 : t ≤ 1 := (abs_le.mp ht).2
        rw [abs_of_nonneg ht0, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_gt_three]))]
      · have hle : -t / 2 ≤ Real.pi := by linarith [Real.pi_gt_three, abs_of_nonpos ht0]
        rw [abs_of_nonpos ht0, show (-t) / 2 = -(t / 2) by ring, Real.sin_neg]
        have hsn : 0 ≤ -Real.sin (t / 2) := by
          have := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) hle
          rwa [show (-t) / 2 = -(t / 2) by ring, Real.sin_neg] at this
        rw [abs_of_nonpos (by linarith)]
    have hnonneg : 0 ≤ |t| / 2 - (|t| / 2) ^ 3 / 6 := by
      have ht2 : |t| ^ 2 ≤ 1 := by nlinarith [abs_nonneg t]
      have hfac : |t| / 2 - (|t| / 2) ^ 3 / 6 = (|t| / 2) * (1 - |t| ^ 2 / 24) := by ring
      rw [hfac]; exact mul_nonneg (by positivity) (by linarith)
    have hsq : (|t| / 2 - (|t| / 2) ^ 3 / 6) ^ 2 ≤ Real.sin (t / 2) ^ 2 := by
      rw [← sq_abs (Real.sin (t / 2)), habs_sin]
      nlinarith
    have hsqt : |t| ^ 2 = t ^ 2 := sq_abs t
    have h4t : |t| ^ 4 = t ^ 4 := by
      calc |t| ^ 4 = (|t| ^ 2) ^ 2 := by ring
        _ = (t ^ 2) ^ 2 := by rw [hsqt]
        _ = t ^ 4 := by ring
    have hexpand : 4 * (|t| / 2 - (|t| / 2) ^ 3 / 6) ^ 2 =
        |t| ^ 2 - |t| ^ 4 / 12 + |t| ^ 6 / 576 := by ring
    have h6 : 0 ≤ |t| ^ 6 := by positivity
    linarith [hsq, hexpand, hsqt, h4t, h6]
  have hu_le : |u| ≤ 1 := by
    have : u ^ 2 ≤ 1 := by nlinarith [sq_nonneg v, hu2v2, hlt1, norm_nonneg (cliffordInvExp x y)]
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  have hv_le : |v| ≤ 1 := by
    have : v ^ 2 ≤ 1 := by nlinarith [sq_nonneg u, hu2v2, hlt1, norm_nonneg (cliffordInvExp x y)]
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  have h1 := hsin_lb u hu_le
  have h2 := hsin_lb v hv_le
  have hpow4 : u ^ 4 + v ^ 4 ≤ (u ^ 2 + v ^ 2) ^ 2 := by nlinarith [sq_nonneg u, sq_nonneg v]
  have hdiff : ‖cliffordInvExp x y‖ ^ 2 - ‖cliffordInvExp x y‖ ^ 4 / 12 ≤ ‖x - y‖ ^ 2 := by
    have h4eq : ‖cliffordInvExp x y‖ ^ 4 = (u ^ 2 + v ^ 2) ^ 2 := by
      calc ‖cliffordInvExp x y‖ ^ 4 = (‖cliffordInvExp x y‖ ^ 2) ^ 2 := by ring
        _ = (u ^ 2 + v ^ 2) ^ 2 := by rw [hu2v2]
    rw [hu2v2, h4eq, hchord2]; linarith
  have hstep : ‖cliffordInvExp x y‖ ^ 2 ≤ ‖x - y‖ ^ 2 * (1 + 2 * ‖x - y‖ ^ 2) ^ 2 := by
    have h4 : ‖cliffordInvExp x y‖ ^ 4 ≤ (Real.pi / 2) ^ 4 * ‖x - y‖ ^ 4 := by
      have h0' := norm_nonneg (cliffordInvExp x y)
      have h1' : ‖cliffordInvExp x y‖ ^ 2 ≤ (Real.pi / 2) ^ 2 * ‖x - y‖ ^ 2 := by
        have : ‖cliffordInvExp x y‖ ^ 2 ≤ ((Real.pi / 2) * ‖x - y‖) ^ 2 := by nlinarith
        rwa [mul_pow] at this
      have h2' : (‖cliffordInvExp x y‖ ^ 2) ^ 2 ≤ ((Real.pi / 2) ^ 2 * ‖x - y‖ ^ 2) ^ 2 :=
        pow_le_pow_left₀ (sq_nonneg _) h1' 2
      have heq1 : (‖cliffordInvExp x y‖ ^ 2) ^ 2 = ‖cliffordInvExp x y‖ ^ 4 := by ring
      have heq2 : ((Real.pi / 2) ^ 2 * ‖x - y‖ ^ 2) ^ 2 = (Real.pi / 2) ^ 4 * ‖x - y‖ ^ 4 := by ring
      rwa [heq1, heq2] at h2'
    have hpi2_le : (Real.pi / 2) ^ 2 ≤ 4 := by nlinarith [Real.pi_lt_four, Real.pi_pos]
    have hpi4_le : (Real.pi / 2) ^ 4 ≤ 16 := by
      have hsq : ((Real.pi / 2) ^ 2) ^ 2 ≤ 4 ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hpi2_le 2
      have heq : ((Real.pi / 2) ^ 2) ^ 2 = (Real.pi / 2) ^ 4 := by ring
      linarith
    have hdiv12 : ‖cliffordInvExp x y‖ ^ 4 / 12 ≤ 4 * ‖x - y‖ ^ 4 := by
      have hmul : (Real.pi / 2) ^ 4 * ‖x - y‖ ^ 4 ≤ 16 * ‖x - y‖ ^ 4 :=
        mul_le_mul_of_nonneg_right hpi4_le (pow_nonneg (norm_nonneg _) 4)
      have h4_le : ‖cliffordInvExp x y‖ ^ 4 ≤ 16 * ‖x - y‖ ^ 4 := le_trans h4 hmul
      have hnn4 : 0 ≤ ‖x - y‖ ^ 4 := pow_nonneg (norm_nonneg _) 4
      linarith
    have hrhs_exp : ‖x - y‖ ^ 2 * (1 + 2 * ‖x - y‖ ^ 2) ^ 2 =
        ‖x - y‖ ^ 2 + 4 * ‖x - y‖ ^ 4 + 4 * ‖x - y‖ ^ 6 := by ring
    have h6 : 0 ≤ ‖x - y‖ ^ 6 := by positivity
    linarith
  have hsq_rhs : (‖x - y‖ * (1 + 2 * ‖x - y‖ ^ 2)) ^ 2 = ‖x - y‖ ^ 2 * (1 + 2 * ‖x - y‖ ^ 2) ^ 2 := by ring
  have hrhs_nn : 0 ≤ ‖x - y‖ * (1 + 2 * ‖x - y‖ ^ 2) := mul_nonneg (norm_nonneg _) (by positivity)
  nlinarith [norm_nonneg (cliffordInvExp x y), hrhs_nn, hstep, hsq_rhs]

lemma cliffordInvExp_tanProj_bound {x y : Euc 4}
    (hx : x ∈ cliffordCarrier) (hy : y ∈ cliffordCarrier) :
    ‖cliffordInvExp x y - cliffordTanProj x (y - x)‖ ≤ 2 * ‖x - y‖ ^ 3 := by
  obtain ⟨h0, h1⟩ := euc2ToProd_symm_apply (s1Diff (x 0) (x 1) (y 0) (y 1), s1Diff (x 2) (x 3) (y 2) (y 3))
  obtain ⟨t0, t1⟩ := euc2ToProd_symm_apply
    (-x 1 * (y - x) 0 + x 0 * (y - x) 1, -x 3 * (y - x) 2 + x 2 * (y - x) 3)
  have hsin0 : -x 1 * (y - x) 0 + x 0 * (y - x) 1 = Real.sin (s1Diff (x 0) (x 1) (y 0) (y 1)) := by
    rw [s1Diff_sin hx.1 hy.1]; simp only [PiLp.sub_apply]; ring
  have hsin1 : -x 3 * (y - x) 2 + x 2 * (y - x) 3 = Real.sin (s1Diff (x 2) (x 3) (y 2) (y 3)) := by
    rw [s1Diff_sin hx.2 hy.2]; simp only [PiLp.sub_apply]; ring
  set u := s1Diff (x 0) (x 1) (y 0) (y 1)
  set v := s1Diff (x 2) (x 3) (y 2) (y 3)
  have hsq : ‖cliffordInvExp x y - cliffordTanProj x (y - x)‖ ^ 2 ≤ (‖cliffordInvExp x y‖ ^ 3 / 6) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    have h0' : (cliffordInvExp x y) 0 = u := h0
    have h1' : (cliffordInvExp x y) 1 = v := h1
    have ht0' : (cliffordTanProj x (y - x)) 0 = Real.sin u := by rw [cliffordTanProj, t0, hsin0]
    have ht1' : (cliffordTanProj x (y - x)) 1 = Real.sin v := by rw [cliffordTanProj, t1, hsin1]
    rw [h0', h1', ht0', ht1']
    have ha1 := abs_sub_sin_le_cube_div_six u
    have ha2 := abs_sub_sin_le_cube_div_six v
    have h1sq : (u - Real.sin u) ^ 2 ≤ (|u| ^ 3 / 6) ^ 2 := by
      nlinarith [sq_abs (u - Real.sin u), abs_nonneg (u - Real.sin u), pow_nonneg (abs_nonneg u) 3]
    have h2sq : (v - Real.sin v) ^ 2 ≤ (|v| ^ 3 / 6) ^ 2 := by
      nlinarith [sq_abs (v - Real.sin v), abs_nonneg (v - Real.sin v), pow_nonneg (abs_nonneg v) 3]
    have hu2v2 : ‖cliffordInvExp x y‖ ^ 2 = u ^ 2 + v ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, h0', h1']
      simp [Real.norm_eq_abs, sq_abs]
    have h6 : u ^ 6 + v ^ 6 ≤ (u ^ 2 + v ^ 2) ^ 3 := by
      have hexp : (u ^ 2 + v ^ 2) ^ 3 - (u ^ 6 + v ^ 6) = 3 * u ^ 2 * v ^ 2 * (u ^ 2 + v ^ 2) := by ring
      have hnn : 0 ≤ 3 * u ^ 2 * v ^ 2 * (u ^ 2 + v ^ 2) := by positivity
      linarith
    have habs6 : (|u| ^ 3) ^ 2 = u ^ 6 ∧ (|v| ^ 3) ^ 2 = v ^ 6 := by
      constructor
      · calc (|u| ^ 3) ^ 2 = (|u| ^ 2) ^ 3 := by ring
          _ = (u ^ 2) ^ 3 := by rw [sq_abs]
          _ = u ^ 6 := by ring
      · calc (|v| ^ 3) ^ 2 = (|v| ^ 2) ^ 3 := by ring
          _ = (v ^ 2) ^ 3 := by rw [sq_abs]
          _ = v ^ 6 := by ring
    have hr6 : (‖cliffordInvExp x y‖ ^ 3) ^ 2 = (u ^ 2 + v ^ 2) ^ 3 := by
      calc (‖cliffordInvExp x y‖ ^ 3) ^ 2 = (‖cliffordInvExp x y‖ ^ 2) ^ 3 := by ring
        _ = (u ^ 2 + v ^ 2) ^ 3 := by rw [hu2v2]
    rw [div_pow] at h1sq h2sq ⊢
    rw [habs6.1] at h1sq
    rw [habs6.2] at h2sq
    rw [hr6]
    linarith
  have h1 : ‖cliffordInvExp x y - cliffordTanProj x (y - x)‖ ≤ ‖cliffordInvExp x y‖ ^ 3 / 6 := by
    nlinarith [norm_nonneg (cliffordInvExp x y - cliffordTanProj x (y - x)),
      pow_nonneg (norm_nonneg (cliffordInvExp x y)) 3]
  have h2 : ‖cliffordInvExp x y‖ ≤ (Real.pi / 2) * ‖x - y‖ :=
    cliffordInvExp_norm_le_pi_div_two_mul_chord hx hy
  have h3 : ‖cliffordInvExp x y‖ ^ 3 ≤ ((Real.pi / 2) * ‖x - y‖) ^ 3 :=
    pow_le_pow_left₀ (norm_nonneg _) h2 3
  have hpi3 : (Real.pi / 2) ^ 3 / 6 ≤ 2 := by
    have hpi : Real.pi / 2 ≤ 2 := by linarith [Real.pi_lt_four]
    have hpow : (Real.pi / 2) ^ 3 ≤ 2 ^ 3 := pow_le_pow_left₀ (by positivity) hpi 3
    linarith
  rw [mul_pow] at h3
  calc ‖cliffordInvExp x y - cliffordTanProj x (y - x)‖
      ≤ ‖cliffordInvExp x y‖ ^ 3 / 6 := h1
    _ ≤ ((Real.pi / 2) ^ 3 / 6) * ‖x - y‖ ^ 3 := by linarith
    _ ≤ 2 * ‖x - y‖ ^ 3 := mul_le_mul_of_nonneg_right hpi3 (pow_nonneg (norm_nonneg _) 3)

/-! ### Local ball bijection for `cliffordInvExp` (radius `1 < π`) -/

lemma cliffordInvExp_cliffordMap_eq_sub {w₁ w₂ : Euc 2}
    (h0 : |w₂ 0 - w₁ 0| < Real.pi) (h1 : |w₂ 1 - w₁ 1| < Real.pi) :
    cliffordInvExp (cliffordMap w₁) (cliffordMap w₂) = w₂ - w₁ := by
  ext i
  obtain ⟨a0, a1, a2, a3⟩ := cliffordMap_apply w₁
  obtain ⟨b0, b1, b2, b3⟩ := cliffordMap_apply w₂
  obtain ⟨e0, e1⟩ := euc2ToProd_symm_apply
    (s1Diff (Real.cos (w₁ 0)) (Real.sin (w₁ 0)) (Real.cos (w₂ 0)) (Real.sin (w₂ 0)),
     s1Diff (Real.cos (w₁ 1)) (Real.sin (w₁ 1)) (Real.cos (w₂ 1)) (Real.sin (w₂ 1)))
  unfold cliffordInvExp
  rw [a0, a1, a2, a3, b0, b1, b2, b3]
  fin_cases i
  · change (euc2ToProd.symm _) 0 = (w₂ - w₁) 0
    rw [e0, s1Diff_cos_sin _ _ h0]; rfl
  · change (euc2ToProd.symm _) 1 = (w₂ - w₁) 1
    rw [e1, s1Diff_cos_sin _ _ h1]; rfl

/-- On the open geodesic ball `{ y ∈ T^2 | ‖cliffordInvExp x y‖ < 1 }`, `y = cliffordMap (w_x + cliffordInvExp x y)`
where `cliffordMap w_x = x`. -/
lemma cliffordMap_add_invExp {w_x : Euc 2} {y : Euc 4} (hy : y ∈ cliffordCarrier) :
    cliffordMap (w_x + cliffordInvExp (cliffordMap w_x) y) = y := by
  obtain ⟨w_y, _, rfl⟩ := exists_cliffordMap_eq hy
  obtain ⟨a0, a1, a2, a3⟩ := cliffordMap_apply w_x
  obtain ⟨b0, b1, b2, b3⟩ := cliffordMap_apply w_y
  obtain ⟨e0, e1⟩ := euc2ToProd_symm_apply
    (s1Diff (Real.cos (w_x 0)) (Real.sin (w_x 0)) (Real.cos (w_y 0)) (Real.sin (w_y 0)),
     s1Diff (Real.cos (w_x 1)) (Real.sin (w_x 1)) (Real.cos (w_y 1)) (Real.sin (w_y 1)))
  have hcos_sin : ∀ u v : ℝ,
      Real.cos (u + s1Diff (Real.cos u) (Real.sin u) (Real.cos v) (Real.sin v)) = Real.cos v ∧
      Real.sin (u + s1Diff (Real.cos u) (Real.sin u) (Real.cos v) (Real.sin v)) = Real.sin v := by
    intro u v
    have hc : Real.cos (s1Diff (Real.cos u) (Real.sin u) (Real.cos v) (Real.sin v)) =
        Real.cos u * Real.cos v + Real.sin u * Real.sin v := by
      let z : ℂ := ⟨Real.cos u * Real.cos v + Real.sin u * Real.sin v,
        Real.cos u * Real.sin v - Real.sin u * Real.cos v⟩
      have hnorm : ‖z‖ = 1 := by
        rw [Complex.norm_def, Complex.normSq_apply]
        have hsq : z.re * z.re + z.im * z.im = 1 := by
          dsimp [z]; nlinarith [Real.sin_sq_add_cos_sq u, Real.sin_sq_add_cos_sq v]
        rw [hsq, Real.sqrt_one]
      have hz_ne : z ≠ 0 := by intro h0; rw [h0, norm_zero] at hnorm; norm_num at hnorm
      unfold s1Diff
      have := Complex.cos_arg hz_ne
      rw [hnorm, div_one] at this; exact this
    have hs : Real.sin (s1Diff (Real.cos u) (Real.sin u) (Real.cos v) (Real.sin v)) =
        Real.cos u * Real.sin v - Real.sin u * Real.cos v :=
      s1Diff_sin (Real.cos_sq_add_sin_sq u) (Real.cos_sq_add_sin_sq v)
    rw [Real.cos_add, Real.sin_add, hc, hs]
    have hsq := Real.sin_sq_add_cos_sq u
    constructor
    · calc Real.cos u * (Real.cos u * Real.cos v + Real.sin u * Real.sin v) -
            Real.sin u * (Real.cos u * Real.sin v - Real.sin u * Real.cos v)
          = (Real.sin u ^ 2 + Real.cos u ^ 2) * Real.cos v := by ring
        _ = Real.cos v := by rw [hsq, one_mul]
    · calc Real.sin u * (Real.cos u * Real.cos v + Real.sin u * Real.sin v) +
            Real.cos u * (Real.cos u * Real.sin v - Real.sin u * Real.cos v)
          = (Real.sin u ^ 2 + Real.cos u ^ 2) * Real.sin v := by ring
        _ = Real.sin v := by rw [hsq, one_mul]
  have hcoord0 : (w_x + cliffordInvExp (cliffordMap w_x) (cliffordMap w_y)) 0 =
      w_x 0 + s1Diff (Real.cos (w_x 0)) (Real.sin (w_x 0)) (Real.cos (w_y 0)) (Real.sin (w_y 0)) := by
    simp only [PiLp.add_apply, cliffordInvExp, a0, a1, a2, a3, b0, b1, b2, b3, e0]
  have hcoord1 : (w_x + cliffordInvExp (cliffordMap w_x) (cliffordMap w_y)) 1 =
      w_x 1 + s1Diff (Real.cos (w_x 1)) (Real.sin (w_x 1)) (Real.cos (w_y 1)) (Real.sin (w_y 1)) := by
    simp only [PiLp.add_apply, cliffordInvExp, a0, a1, a2, a3, b0, b1, b2, b3, e1]
  obtain ⟨c0, c1, c2, c3⟩ := cliffordMap_apply (w_x + cliffordInvExp (cliffordMap w_x) (cliffordMap w_y))
  ext i
  fin_cases i
  · change (cliffordMap _) 0 = (cliffordMap w_y) 0
    rw [c0, b0, hcoord0]; exact (hcos_sin (w_x 0) (w_y 0)).1
  · change (cliffordMap _) 1 = (cliffordMap w_y) 1
    rw [c1, b1, hcoord0]; exact (hcos_sin (w_x 0) (w_y 0)).2
  · change (cliffordMap _) 2 = (cliffordMap w_y) 2
    rw [c2, b2, hcoord1]; exact (hcos_sin (w_x 1) (w_y 1)).1
  · change (cliffordMap _) 3 = (cliffordMap w_y) 3
    rw [c3, b3, hcoord1]; exact (hcos_sin (w_x 1) (w_y 1)).2

lemma cliffordInvExp_injOn (x : Euc 4) (hx : x ∈ cliffordCarrier) :
    Set.InjOn (cliffordInvExp x) { y ∈ cliffordCarrier | cliffordGeodDist x y ≠ ⊤ ∧ (cliffordGeodDist x y).toReal < 1 } := by
  obtain ⟨w_x, _, rfl⟩ := exists_cliffordMap_eq hx
  intro y₁ hy₁ y₂ hy₂ heq
  rw [← cliffordMap_add_invExp (w_x := w_x) hy₁.1, ← cliffordMap_add_invExp (w_x := w_x) hy₂.1, heq]

lemma measurable_cliffordInvExp (x : Euc 4) : Measurable (fun z => cliffordInvExp z x) := by
  unfold cliffordInvExp s1Diff
  have harg : ∀ i j : Fin 4, Measurable (fun z : Euc 4 =>
      Complex.arg ⟨z i * x i + z j * x j, z i * x j - z j * x i⟩) := by
    intro i j
    have hpair : Measurable (fun z : Euc 4 => (⟨z i * x i + z j * x j, z i * x j - z j * x i⟩ : ℂ)) :=
      Complex.measurableEquivRealProd.symm.measurable.comp
        ((((EuclideanSpace.proj i).continuous.measurable.mul measurable_const).add
          ((EuclideanSpace.proj j).continuous.measurable.mul measurable_const)).prodMk
         (((EuclideanSpace.proj i).continuous.measurable.mul measurable_const).sub
          ((EuclideanSpace.proj j).continuous.measurable.mul measurable_const)))
    exact Complex.measurable_arg.comp hpair
  exact euc2ToProd.symm.measurable.comp ((harg 0 1).prodMk (harg 2 3))

/-! ### Tangent-space graph parameterization at `basePoint = (1, 0, 1, 0)` -/

noncomputable def cliffordBase : Euc 4 := cliffordMap 0

lemma cliffordBase_mem : cliffordBase ∈ cliffordCarrier := cliffordMap_mem 0

/-- Tangent-space graph map `(v₀, v₁) ↦ (√(1 - v₀²), v₀, √(1 - v₁²), v₁)` on `ball 0 (1 / 2)`. -/
noncomputable def cliffordGraphMap (v : Euc 2) : Euc 4 :=
  (EuclideanSpace.equiv (Fin 4) ℝ).symm
    ![Real.sqrt (1 - v 0 ^ 2), v 0, Real.sqrt (1 - v 1 ^ 2), v 1]

noncomputable def cliffordGraphHeightSq (v : Euc 2) : ℝ :=
  (1 - Real.sqrt (1 - v 0 ^ 2)) ^ 2 + (1 - Real.sqrt (1 - v 1 ^ 2)) ^ 2

noncomputable def cliffordGraphJac (v : Euc 2) : ℝ :=
  1 / (Real.sqrt (1 - v 0 ^ 2) * Real.sqrt (1 - v 1 ^ 2))

/-- Integral change of variables on any measurable subset `U` of a `< 2π` shifted square. -/
lemma setIntegral_cliffordMap_eq {a : Euc 2} {U : Set (Euc 2)}
    (hU_meas : MeasurableSet U)
    (hU_sub : U ⊆ { w : Euc 2 | ∀ r : Fin 2, a r ≤ w r ∧ w r < a r + 2 * Real.pi })
    (f : Euc 4 → ℝ) (hf : Continuous f) :
    (∫ y in cliffordMap '' U, f y ∂cliffordVolMeasure) =
      ∫ w in U, f (cliffordMap w) ∂volume := by
  have hmap_eq : Measure.map cliffordMap (volume.restrict U) =
      cliffordVolMeasure.restrict (cliffordMap '' U) := by
    refine Measure.ext fun s hs => ?_
    rw [Measure.map_apply continuous_cliffordMap.measurable hs,
      Measure.restrict_apply (continuous_cliffordMap.measurable hs),
      Measure.restrict_apply hs]
    let E : Set (Euc 2) := cliffordMap ⁻¹' s ∩ U
    have hE_meas : MeasurableSet E := (continuous_cliffordMap.measurable hs).inter hU_meas
    have hE_sub : E ⊆ { w : Euc 2 | ∀ r : Fin 2, a r ≤ w r ∧ w r < a r + 2 * Real.pi } :=
      Set.inter_subset_right.trans hU_sub
    have himg : s ∩ cliffordMap '' U = cliffordMap '' E := by
      ext y
      constructor
      · rintro ⟨hys, w, hwU, rfl⟩
        exact ⟨w, ⟨hys, hwU⟩, rfl⟩
      · rintro ⟨w, ⟨hys, hwU⟩, rfl⟩
        exact ⟨hys, w, hwU, rfl⟩
    rw [himg, cliffordVolMeasure_image_eq_volume hE_meas hE_sub]
  rw [← hmap_eq]
  exact integral_map continuous_cliffordMap.measurable.aemeasurable hf.aestronglyMeasurable

lemma arcsin_one_half : Real.arcsin (1 / 2 : ℝ) = Real.pi / 6 := by
  rw [← Real.sin_pi_div_six, Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]

lemma integral_arcsin_Ioo (g : ℝ → ℝ) :
    (∫ θ in Set.Ioo (-(Real.pi / 6)) (Real.pi / 6), g θ ∂volume) =
      ∫ t in Set.Ioo (-1 / 2 : ℝ) (1 / 2), (1 / Real.sqrt (1 - t ^ 2)) * g (Real.arcsin t) ∂volume := by
  have hJ_eq : Real.arcsin '' Set.Ioo (-1 / 2 : ℝ) (1 / 2) = Set.Ioo (-(Real.pi / 6)) (Real.pi / 6) := by
    ext θ
    constructor
    · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩
      have h1 : Real.arcsin (-1 / 2) < Real.arcsin t := Real.arcsin_lt_arcsin (by norm_num) ht1 (by linarith)
      have h2 : Real.arcsin t < Real.arcsin (1 / 2) := Real.arcsin_lt_arcsin (by linarith) ht2 (by norm_num)
      rw [arcsin_one_half] at h2
      rw [neg_div, Real.arcsin_neg, arcsin_one_half] at h1
      exact ⟨h1, h2⟩
    · rintro ⟨hθ1, hθ2⟩
      have h1 : Real.sin (-(Real.pi / 6)) < Real.sin θ :=
        Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) hθ1
      have h2 : Real.sin θ < Real.sin (Real.pi / 6) :=
        Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) hθ2
      rw [Real.sin_pi_div_six] at h2
      rw [Real.sin_neg, Real.sin_pi_div_six] at h1
      refine ⟨Real.sin θ, ⟨by linarith, by linarith⟩,
        Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])⟩
  rw [← hJ_eq]
  have h := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    (f := Real.arcsin) (f' := fun t => 1 / Real.sqrt (1 - t ^ 2)) (s := Set.Ioo (-1 / 2 : ℝ) (1 / 2))
    measurableSet_Ioo
    (fun t ht => by
      simpa [one_div] using (Real.hasDerivAt_arcsin (by linarith [ht.1]) (by linarith [ht.2])).hasDerivWithinAt)
    (fun t₁ ht₁ t₂ ht₂ heq => by
      have hs := congrArg Real.sin heq
      rwa [Real.sin_arcsin (by linarith [ht₁.1]) (by linarith [ht₁.2]),
        Real.sin_arcsin (by linarith [ht₂.1]) (by linarith [ht₂.2])] at hs)
    g
  rw [h]
  refine setIntegral_congr_fun measurableSet_Ioo fun t _ => ?_
  rw [smul_eq_mul, abs_of_nonneg (by positivity)]

lemma cliffordGraph_change_of_vars (f : Euc 4 → ℝ) (hf : Continuous f) :
    (∫ y in cliffordGraphMap '' Metric.ball (0 : Euc 2) (1 / 2), f y ∂cliffordVolMeasure) =
      ∫ v in Metric.ball (0 : Euc 2) (1 / 2), f (cliffordGraphMap v) * cliffordGraphJac v ∂volume := by
  let φ : Euc 2 → Euc 2 := fun v => euc2ToProd.symm (Real.arcsin (v 0), Real.arcsin (v 1))
  let ψ : Euc 2 → Euc 2 := fun w => euc2ToProd.symm (Real.sin (w 0), Real.sin (w 1))
  let B : Set (Euc 2) := Metric.ball (0 : Euc 2) (1 / 2)
  let U : Set (Euc 2) := φ '' B
  have hB_coord : ∀ v ∈ B, |v 0| < 1 / 2 ∧ |v 1| < 1 / 2 := by
    intro v hv
    have hn : ‖v‖ < 1 / 2 := by simpa [B, Metric.mem_ball, dist_zero_right] using hv
    have hsq : v 0 ^ 2 + v 1 ^ 2 < (1 / 2) ^ 2 := by
      have := EuclideanSpace.norm_sq_eq v
      rw [Fin.sum_univ_two] at this
      simp only [Real.norm_eq_abs, sq_abs] at this
      nlinarith [norm_nonneg v]
    exact ⟨abs_lt.mpr ⟨by nlinarith [sq_nonneg (v 1)], by nlinarith [sq_nonneg (v 1)]⟩,
      abs_lt.mpr ⟨by nlinarith [sq_nonneg (v 0)], by nlinarith [sq_nonneg (v 0)]⟩⟩
  have hgraph_eq : ∀ v ∈ B, cliffordGraphMap v = cliffordMap (φ v) := by
    intro v hv
    obtain ⟨h0, h1⟩ := euc2ToProd_symm_apply (Real.arcsin (v 0), Real.arcsin (v 1))
    obtain ⟨hv0, hv1⟩ := hB_coord v hv
    have hc0 : Real.cos (Real.arcsin (v 0)) = Real.sqrt (1 - v 0 ^ 2) := Real.cos_arcsin (v 0)
    have hc1 : Real.cos (Real.arcsin (v 1)) = Real.sqrt (1 - v 1 ^ 2) := Real.cos_arcsin (v 1)
    have hs0 : Real.sin (Real.arcsin (v 0)) = v 0 :=
      Real.sin_arcsin (by linarith [abs_lt.mp hv0]) (by linarith [abs_lt.mp hv0])
    have hs1 : Real.sin (Real.arcsin (v 1)) = v 1 :=
      Real.sin_arcsin (by linarith [abs_lt.mp hv1]) (by linarith [abs_lt.mp hv1])
    ext i; fin_cases i <;> simp [cliffordGraphMap, cliffordMap, φ, h0, h1, hc0, hc1, hs0, hs1]
  have himg_eq : cliffordGraphMap '' B = cliffordMap '' U := by
    ext y
    constructor
    · rintro ⟨v, hv, rfl⟩; exact ⟨φ v, ⟨v, hv, rfl⟩, (hgraph_eq v hv).symm⟩
    · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩; exact ⟨v, hv, hgraph_eq v hv⟩
  have hU_sub : U ⊆ { w : Euc 2 | ∀ r : Fin 2, (-1 : ℝ) ≤ w r ∧ w r < (-1 : ℝ) + 2 * Real.pi } := by
    rintro _ ⟨v, hv, rfl⟩ r
    obtain ⟨hv0, hv1⟩ := hB_coord v hv
    obtain ⟨h0, h1⟩ := euc2ToProd_symm_apply (Real.arcsin (v 0), Real.arcsin (v 1))
    have harc : ∀ t : ℝ, |t| < 1 / 2 → -1 ≤ Real.arcsin t ∧ Real.arcsin t < -1 + 2 * Real.pi := by
      intro t ht
      have h1 := Real.arcsin_le_arcsin (show -1 / 2 ≤ t by linarith [abs_lt.mp ht])
      have h2 := Real.arcsin_le_arcsin (show t ≤ 1 / 2 by linarith [abs_lt.mp ht])
      have hval : Real.arcsin (1 / 2) = Real.pi / 6 := arcsin_one_half
      have hval' : Real.arcsin (-1 / 2) = -(Real.pi / 6) := by
        rw [neg_div, Real.arcsin_neg, arcsin_one_half]
      have hpi3 := Real.pi_gt_three
      have hpi4 := Real.pi_lt_four
      exact ⟨by linarith, by linarith⟩
    fin_cases r
    · change -1 ≤ (φ v) 0 ∧ (φ v) 0 < -1 + 2 * Real.pi
      dsimp only [φ]; rw [h0]; exact harc (v 0) hv0
    · change -1 ≤ (φ v) 1 ∧ (φ v) 1 < -1 + 2 * Real.pi
      dsimp only [φ]; rw [h1]; exact harc (v 1) hv1
  have hU_eq : U = { w : Euc 2 | |w 0| < Real.pi / 2 } ∩ ({ w : Euc 2 | |w 1| < Real.pi / 2 } ∩ ψ ⁻¹' B) := by
    ext w
    constructor
    · rintro ⟨v, hv, rfl⟩
      obtain ⟨hv0, hv1⟩ := hB_coord v hv
      obtain ⟨a0, a1⟩ := euc2ToProd_symm_apply (Real.arcsin (v 0), Real.arcsin (v 1))
      have hlt : ∀ t : ℝ, |t| < 1 / 2 → |Real.arcsin t| < Real.pi / 2 := by
        intro t ht
        have h1 := Real.arcsin_le_arcsin (show t ≤ 1 / 2 by linarith [abs_lt.mp ht])
        have h2 := Real.arcsin_le_arcsin (show -1 / 2 ≤ t by linarith [abs_lt.mp ht])
        rw [arcsin_one_half] at h1
        rw [neg_div, Real.arcsin_neg, arcsin_one_half] at h2
        rw [abs_lt]; exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      have hψφ : ψ (φ v) = v := by
        obtain ⟨b0, b1⟩ := euc2ToProd_symm_apply (Real.sin (Real.arcsin (v 0)), Real.sin (Real.arcsin (v 1)))
        have hφ0 : (φ v) 0 = Real.arcsin (v 0) := a0
        have hφ1 : (φ v) 1 = Real.arcsin (v 1) := a1
        have hψ : ψ (φ v) = euc2ToProd.symm (Real.sin (Real.arcsin (v 0)), Real.sin (Real.arcsin (v 1))) := by
          dsimp only [ψ]; rw [hφ0, hφ1]
        rw [hψ]
        ext i; fin_cases i
        · change (euc2ToProd.symm _ ) 0 = v 0; rw [b0]
          exact Real.sin_arcsin (by linarith [abs_lt.mp hv0]) (by linarith [abs_lt.mp hv0])
        · change (euc2ToProd.symm _ ) 1 = v 1; rw [b1]
          exact Real.sin_arcsin (by linarith [abs_lt.mp hv1]) (by linarith [abs_lt.mp hv1])
      refine ⟨by change |(φ v) 0| < Real.pi / 2; dsimp only [φ]; rw [a0]; exact hlt (v 0) hv0,
        by change |(φ v) 1| < Real.pi / 2; dsimp only [φ]; rw [a1]; exact hlt (v 1) hv1,
        by change ψ (φ v) ∈ B; rwa [hψφ]⟩
    · rintro ⟨hw0, hw1, hψw⟩
      have hw0' : |w 0| < Real.pi / 2 := hw0
      have hw1' : |w 1| < Real.pi / 2 := hw1
      refine ⟨ψ w, hψw, ?_⟩
      obtain ⟨b0, b1⟩ := euc2ToProd_symm_apply (Real.sin (w 0), Real.sin (w 1))
      obtain ⟨a0, a1⟩ := euc2ToProd_symm_apply (Real.arcsin (Real.sin (w 0)), Real.arcsin (Real.sin (w 1)))
      have hψ0 : (ψ w) 0 = Real.sin (w 0) := b0
      have hψ1 : (ψ w) 1 = Real.sin (w 1) := b1
      have hφψ : φ (ψ w) = euc2ToProd.symm (Real.arcsin (Real.sin (w 0)), Real.arcsin (Real.sin (w 1))) := by
        dsimp only [φ]; rw [hψ0, hψ1]
      rw [hφψ]
      ext i; fin_cases i
      · change (euc2ToProd.symm _ ) 0 = w 0; rw [a0]
        exact Real.arcsin_sin (by linarith [abs_lt.mp hw0']) (by linarith [abs_lt.mp hw0'])
      · change (euc2ToProd.symm _ ) 1 = w 1; rw [a1]
        exact Real.arcsin_sin (by linarith [abs_lt.mp hw1']) (by linarith [abs_lt.mp hw1'])
  have hψ_cont : Continuous ψ :=
    continuous_euc2ToProd_symm.comp
      ((Real.continuous_sin.comp (EuclideanSpace.proj (0 : Fin 2)).continuous).prodMk
       (Real.continuous_sin.comp (EuclideanSpace.proj (1 : Fin 2)).continuous))
  have hU_open : IsOpen U := by
    rw [hU_eq]
    have h0 : Continuous (fun w : Euc 2 => |w 0|) :=
      continuous_abs.comp (EuclideanSpace.proj (0 : Fin 2)).continuous
    have h1 : Continuous (fun w : Euc 2 => |w 1|) :=
      continuous_abs.comp (EuclideanSpace.proj (1 : Fin 2)).continuous
    exact (isOpen_lt h0 continuous_const).inter
      ((isOpen_lt h1 continuous_const).inter (Metric.isOpen_ball.preimage hψ_cont))
  rw [himg_eq, setIntegral_cliffordMap_eq (a := euc2ToProd.symm (-1, -1)) hU_open.measurableSet
    (by
      intro w hw r
      obtain ⟨e0, e1⟩ := euc2ToProd_symm_apply (-1, -1)
      fin_cases r
      · change (euc2ToProd.symm (-1, -1)) 0 ≤ w 0 ∧ w 0 < (euc2ToProd.symm (-1, -1)) 0 + 2 * Real.pi
        rw [e0]; exact hU_sub hw 0
      · change (euc2ToProd.symm (-1, -1)) 1 ≤ w 1 ∧ w 1 < (euc2ToProd.symm (-1, -1)) 1 + 2 * Real.pi
        rw [e1]; exact hU_sub hw 1) f hf]
  let I : Set ℝ := Set.Ioo (-1 / 2 : ℝ) (1 / 2)
  let J : Set ℝ := Set.Ioo (-(Real.pi / 6)) (Real.pi / 6)
  let F : ℝ × ℝ → ℝ := fun p =>
    if Real.sin p.1 ^ 2 + Real.sin p.2 ^ 2 < (1 / 2 : ℝ) ^ 2 then
      f (cliffordMap (euc2ToProd.symm p))
    else 0
  have hU_sub_JJ : euc2ToProd '' U ⊆ J ×ˢ J := by
    rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    obtain ⟨hv0, hv1⟩ := hB_coord v hv
    rw [euc2ToProd.apply_symm_apply]
    have hm : ∀ t : ℝ, |t| < 1 / 2 → Real.arcsin t ∈ J := fun t ht => by
      have h1 : Real.arcsin (-1 / 2) < Real.arcsin t :=
        Real.arcsin_lt_arcsin (by norm_num) (by linarith [(abs_lt.mp ht).1]) (by linarith [(abs_lt.mp ht).2])
      have h2 : Real.arcsin t < Real.arcsin (1 / 2) :=
        Real.arcsin_lt_arcsin (by linarith [(abs_lt.mp ht).1]) (abs_lt.mp ht).2 (by norm_num)
      rw [arcsin_one_half] at h2; rw [neg_div, Real.arcsin_neg, arcsin_one_half] at h1
      exact ⟨h1, h2⟩
    exact ⟨hm (v 0) hv0, hm (v 1) hv1⟩
  have hB_sub_II : euc2ToProd '' B ⊆ I ×ˢ I := by
    rintro _ ⟨v, hv, rfl⟩
    rw [euc2ToProd_apply]
    obtain ⟨hv0, hv1⟩ := hB_coord v hv
    exact ⟨⟨by linarith [(abs_lt.mp hv0).1], (abs_lt.mp hv0).2⟩,
      ⟨by linarith [(abs_lt.mp hv1).1], (abs_lt.mp hv1).2⟩⟩
  have hLHS : (∫ w in U, f (cliffordMap w) ∂volume) = ∫ p in J ×ˢ J, F p ∂volume := by
    rw [← integral_indicator hU_open.measurableSet,
      ← euc2ToProd_measurePreserving.symm.integral_comp euc2ToProd.symm.measurableEmbedding]
    rw [← integral_indicator (measurableSet_Ioo.prod measurableSet_Ioo)]
    congr 1; ext ⟨θ, φ'⟩
    by_cases hmem : euc2ToProd.symm (θ, φ') ∈ U
    · have hJJ : (θ, φ') ∈ J ×ˢ J := by
        have : euc2ToProd (euc2ToProd.symm (θ, φ')) ∈ euc2ToProd '' U := ⟨_, hmem, rfl⟩
        rw [euc2ToProd.apply_symm_apply] at this
        exact hU_sub_JJ this
      rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hJJ]
      have hψB : ψ (euc2ToProd.symm (θ, φ')) ∈ B := by
        rw [hU_eq] at hmem; exact hmem.2.2
      have hsq : Real.sin θ ^ 2 + Real.sin φ' ^ 2 < (1 / 2 : ℝ) ^ 2 := by
        obtain ⟨a0, a1⟩ := euc2ToProd_symm_apply (θ, φ')
        obtain ⟨b0, b1⟩ := euc2ToProd_symm_apply (Real.sin θ, Real.sin φ')
        have hψ_eq : ψ (euc2ToProd.symm (θ, φ')) = euc2ToProd.symm (Real.sin θ, Real.sin φ') := by
          dsimp only [ψ]; rw [a0, a1]
        have hn : ‖euc2ToProd.symm (Real.sin θ, Real.sin φ')‖ < 1 / 2 := by
          rw [← hψ_eq]; simpa [B, Metric.mem_ball, dist_zero_right] using hψB
        have hns := EuclideanSpace.norm_sq_eq (euc2ToProd.symm (Real.sin θ, Real.sin φ'))
        rw [Fin.sum_univ_two, b0, b1] at hns
        simp only [Real.norm_eq_abs, sq_abs] at hns
        nlinarith [norm_nonneg (euc2ToProd.symm (Real.sin θ, Real.sin φ'))]
      simp only [F, hsq, ↓reduceIte]
    · rw [Set.indicator_of_notMem hmem]
      by_cases hJJ : (θ, φ') ∈ J ×ˢ J
      · rw [Set.indicator_of_mem hJJ]
        have hnot : ¬ (Real.sin θ ^ 2 + Real.sin φ' ^ 2 < (1 / 2 : ℝ) ^ 2) := by
          intro hsq
          apply hmem
          rw [hU_eq]
          obtain ⟨a0, a1⟩ := euc2ToProd_symm_apply (θ, φ')
          have hpi := Real.pi_pos
          refine ⟨by change |(euc2ToProd.symm (θ, φ')) 0| < Real.pi / 2; rw [a0, abs_lt]; exact ⟨by linarith [hJJ.1.1], by linarith [hJJ.1.2]⟩,
            by change |(euc2ToProd.symm (θ, φ')) 1| < Real.pi / 2; rw [a1, abs_lt]; exact ⟨by linarith [hJJ.2.1], by linarith [hJJ.2.2]⟩, ?_⟩
          have hψ_eq : ψ (euc2ToProd.symm (θ, φ')) = euc2ToProd.symm (Real.sin θ, Real.sin φ') := by
            dsimp only [ψ]; rw [a0, a1]
          change ψ (euc2ToProd.symm (θ, φ')) ∈ B
          rw [hψ_eq]
          simp only [B, Metric.mem_ball, dist_zero_right]
          have hns := EuclideanSpace.norm_sq_eq (euc2ToProd.symm (Real.sin θ, Real.sin φ'))
          obtain ⟨b0, b1⟩ := euc2ToProd_symm_apply (Real.sin θ, Real.sin φ')
          rw [Fin.sum_univ_two, b0, b1] at hns
          simp only [Real.norm_eq_abs, sq_abs] at hns
          nlinarith [norm_nonneg (euc2ToProd.symm (Real.sin θ, Real.sin φ'))]
        simp only [F, hnot, ↓reduceIte]
      · rw [Set.indicator_of_notMem hJJ]
  have hRHS : (∫ v in B, f (cliffordGraphMap v) * cliffordGraphJac v ∂volume) =
      ∫ q in I ×ˢ I,
        (1 / Real.sqrt (1 - q.1 ^ 2)) * ((1 / Real.sqrt (1 - q.2 ^ 2)) *
          F (Real.arcsin q.1, Real.arcsin q.2)) ∂volume := by
    rw [← integral_indicator Metric.isOpen_ball.measurableSet,
      ← euc2ToProd_measurePreserving.symm.integral_comp euc2ToProd.symm.measurableEmbedding]
    rw [← integral_indicator (measurableSet_Ioo.prod measurableSet_Ioo)]
    congr 1; ext ⟨u, v⟩
    by_cases hmem : euc2ToProd.symm (u, v) ∈ B
    · have hII : (u, v) ∈ I ×ˢ I := by
        have : euc2ToProd (euc2ToProd.symm (u, v)) ∈ euc2ToProd '' B := ⟨_, hmem, rfl⟩
        rw [euc2ToProd.apply_symm_apply] at this
        exact hB_sub_II this
      rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hII]
      obtain ⟨a0, a1⟩ := euc2ToProd_symm_apply (u, v)
      have hsu : Real.sin (Real.arcsin u) = u := Real.sin_arcsin (by linarith [hII.1.1]) (by linarith [hII.1.2])
      have hsv : Real.sin (Real.arcsin v) = v := Real.sin_arcsin (by linarith [hII.2.1]) (by linarith [hII.2.2])
      have hsq : u ^ 2 + v ^ 2 < (1 / 2 : ℝ) ^ 2 := by
        have hn : ‖euc2ToProd.symm (u, v)‖ < 1 / 2 := by simpa [B, Metric.mem_ball, dist_zero_right] using hmem
        have hns := EuclideanSpace.norm_sq_eq (euc2ToProd.symm (u, v))
        rw [Fin.sum_univ_two, a0, a1] at hns
        simp only [Real.norm_eq_abs, sq_abs] at hns
        nlinarith [norm_nonneg (euc2ToProd.symm (u, v))]
      have hgm : cliffordGraphMap (euc2ToProd.symm (u, v)) = cliffordMap (euc2ToProd.symm (Real.arcsin u, Real.arcsin v)) := by
        simpa [φ, a0, a1] using hgraph_eq (euc2ToProd.symm (u, v)) hmem
      simp only [F, hsu, hsv, hsq, ↓reduceIte, hgm, cliffordGraphJac, a0, a1]
      ring
    · rw [Set.indicator_of_notMem hmem]
      by_cases hII : (u, v) ∈ I ×ˢ I
      · rw [Set.indicator_of_mem hII]
        have hsu : Real.sin (Real.arcsin u) = u := Real.sin_arcsin (by linarith [hII.1.1]) (by linarith [hII.1.2])
        have hsv : Real.sin (Real.arcsin v) = v := Real.sin_arcsin (by linarith [hII.2.1]) (by linarith [hII.2.2])
        have hnot : ¬ (u ^ 2 + v ^ 2 < (1 / 2 : ℝ) ^ 2) := by
          intro hsq
          apply hmem
          simp only [B, Metric.mem_ball, dist_zero_right]
          obtain ⟨a0, a1⟩ := euc2ToProd_symm_apply (u, v)
          have hns := EuclideanSpace.norm_sq_eq (euc2ToProd.symm (u, v))
          rw [Fin.sum_univ_two, a0, a1] at hns
          simp only [Real.norm_eq_abs, sq_abs] at hns
          nlinarith [norm_nonneg (euc2ToProd.symm (u, v))]
        simp only [F, hsu, hsv, hnot, ↓reduceIte, mul_zero]
      · rw [Set.indicator_of_notMem hII]
  rw [hLHS, hRHS]
  have hF_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ p : ℝ × ℝ, |F p| ≤ M := by
    obtain ⟨p₀, _, hp₀⟩ := isCompact_cliffordCarrier.exists_isMaxOn ⟨cliffordBase, cliffordBase_mem⟩
      hf.abs.continuousOn
    refine ⟨|f p₀|, abs_nonneg _, fun p => ?_⟩
    dsimp [F]; split_ifs
    · exact hp₀ (cliffordMap_mem _)
    · rw [abs_zero]; exact abs_nonneg _
  obtain ⟨M, _, hM⟩ := hF_bdd
  have hF_meas : Measurable F := by
    unfold F
    refine Measurable.ite ?_ (hf.measurable.comp (continuous_cliffordMap.measurable.comp continuous_euc2ToProd_symm.measurable)) measurable_const
    exact measurableSet_lt
      (((Real.continuous_sin.comp continuous_fst).pow 2).add ((Real.continuous_sin.comp continuous_snd).pow 2)).measurable
      measurable_const
  have hF_int_JJ : IntegrableOn F (J ×ˢ J) volume := by
    have hfin : volume (J ×ˢ J) < ⊤ := by
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
    have : IsFiniteMeasure (volume.restrict (J ×ˢ J)) := ⟨by simpa using hfin⟩
    exact Integrable.of_bound hF_meas.aestronglyMeasurable M (Eventually.of_forall fun p => by
      simpa [Real.norm_eq_abs] using hM p)
  have hG_int_II : IntegrableOn (fun q : ℝ × ℝ =>
      (1 / Real.sqrt (1 - q.1 ^ 2)) * ((1 / Real.sqrt (1 - q.2 ^ 2)) *
        F (Real.arcsin q.1, Real.arcsin q.2))) (I ×ˢ I) volume := by
    have hfin : volume (I ×ˢ I) < ⊤ := by
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
    have : IsFiniteMeasure (volume.restrict (I ×ˢ I)) := ⟨by simpa using hfin⟩
    have hG_meas : Measurable (fun q : ℝ × ℝ =>
        (1 / Real.sqrt (1 - q.1 ^ 2)) * ((1 / Real.sqrt (1 - q.2 ^ 2)) *
          F (Real.arcsin q.1, Real.arcsin q.2))) :=
      (by fun_prop : Measurable fun q : ℝ × ℝ => 1 / Real.sqrt (1 - q.1 ^ 2)).mul
        ((by fun_prop : Measurable fun q : ℝ × ℝ => 1 / Real.sqrt (1 - q.2 ^ 2)).mul
          (hF_meas.comp ((Real.continuous_arcsin.measurable.comp measurable_fst).prodMk
            (Real.continuous_arcsin.measurable.comp measurable_snd))))
    refine Integrable.of_bound hG_meas.aestronglyMeasurable (4 * M) ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with ⟨u, v⟩ ⟨hu, hv⟩
    have hsu : 1 / 2 ≤ Real.sqrt (1 - u ^ 2) := by
      rw [show (1 / 2 : ℝ) = Real.sqrt (1 / 4) by norm_num]
      exact Real.sqrt_le_sqrt (by nlinarith [hu.1, hu.2])
    have hsv : 1 / 2 ≤ Real.sqrt (1 - v ^ 2) := by
      rw [show (1 / 2 : ℝ) = Real.sqrt (1 / 4) by norm_num]
      exact Real.sqrt_le_sqrt (by nlinarith [hv.1, hv.2])
    have hi1 : 1 / Real.sqrt (1 - u ^ 2) ≤ 2 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    have hi2 : 1 / Real.sqrt (1 - v ^ 2) ≤ 2 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    have hm1 : (1 / Real.sqrt (1 - u ^ 2)) * (1 / Real.sqrt (1 - v ^ 2)) ≤ 4 := by
      nlinarith [show (0 : ℝ) ≤ 1 / Real.sqrt (1 - u ^ 2) by positivity,
        show (0 : ℝ) ≤ 1 / Real.sqrt (1 - v ^ 2) by positivity]
    have hF_le := hM (Real.arcsin u, Real.arcsin v)
    nlinarith [abs_nonneg (F (Real.arcsin u, Real.arcsin v))]
  rw [Measure.volume_eq_prod, setIntegral_prod _ hF_int_JJ, setIntegral_prod _ hG_int_II]
  rw [integral_arcsin_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun u _ => ?_
  rw [integral_arcsin_Ioo, ← integral_const_mul]

end SphericalCrystallization
