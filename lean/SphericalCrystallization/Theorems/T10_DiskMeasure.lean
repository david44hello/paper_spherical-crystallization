-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SphericalCrystallization.Core.Basic
public import SphericalCrystallization.Theorems.T01_RowIntegralBochner
public import SphericalCrystallization.Theorems.T02_ScalarMellin
import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

namespace SphericalCrystallization

open scoped BigOperators Topology ENNReal Matrix Classical RealInnerProductSpace ComplexConjugate
open MeasureTheory Filter

/-! ### Helper 1: Polar coordinates on `Euc 2` via `Complex.orthonormalBasisOneI.repr` -/

/-- Canonical measure-preserving linear isometry `ℂ ≃ₗᵢ[ℝ] Euc 2`. -/
noncomputable def complexToEuc2 : ℂ ≃ₗᵢ[ℝ] Euc 2 :=
  Complex.orthonormalBasisOneI.repr

lemma complexToEuc2_measurePreserving :
    MeasurePreserving complexToEuc2 volume volume :=
  LinearIsometryEquiv.measurePreserving complexToEuc2

/-- Polar coordinate change of variables for `lintegral` on `Euc 2`:
`∫⁻ y : Euc 2, f y = ∫⁻ p in polarCoord.target, ENNReal.ofReal p.1 * f (complexToEuc2 (Complex.polarCoord.symm p))`. -/
lemma lintegral_euc2_polar (f : Euc 2 → ℝ≥0∞) :
    (∫⁻ y : Euc 2, f y ∂volume) =
      ∫⁻ p in polarCoord.target,
        ENNReal.ofReal p.1 * f (complexToEuc2 (Complex.polarCoord.symm p)) ∂volume := by
  have h1 : (∫⁻ y : Euc 2, f y ∂volume) = ∫⁻ z : ℂ, f (complexToEuc2 z) ∂volume := by
    rw [← complexToEuc2_measurePreserving.lintegral_comp_emb complexToEuc2.toHomeomorph.measurableEmbedding]
  have h2 : (∫⁻ z : ℂ, f (complexToEuc2 z) ∂volume) =
      ∫⁻ q : ℝ × ℝ, f (complexToEuc2 (Complex.measurableEquivRealProd.symm q)) ∂volume := by
    have hmp := Complex.volume_preserving_equiv_real_prod.symm
    rw [← hmp.lintegral_comp_emb Complex.measurableEquivRealProd.symm.measurableEmbedding]
  rw [h1, h2, ← lintegral_comp_polarCoord_symm]
  rfl

lemma measurable_rieszDiskDensity : Measurable rieszDiskDensity := by
  unfold rieszDiskDensity
  refine Measurable.ite ?_ ?_ measurable_const
  · exact measurableSet_lt continuous_norm.measurable measurable_const
  · fun_prop

/-! ### Helper 2: Exact radial integrals for `rieszDiskMeasure` -/

lemma lintegral_Ioo_r_div_sqrt_one_sub_sq {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    (∫⁻ r in Set.Ioo a b, ENNReal.ofReal (r / Real.sqrt (1 - r ^ 2)) ∂volume) =
      ENNReal.ofReal (Real.sqrt (1 - a ^ 2) - Real.sqrt (1 - b ^ 2)) := by
  by_cases hlt : b < 1
  · have hcont : ContinuousOn (fun r : ℝ => r / Real.sqrt (1 - r ^ 2)) (Set.Icc a b) := by
      intro r hr
      have hr2 : 0 < 1 - r ^ 2 := by
        have h1 : r ^ 2 ≤ b ^ 2 := sq_le_sq' (by linarith [hr.1]) hr.2
        have h2 : b ^ 2 < 1 := by nlinarith
        linarith
      exact (continuous_id.continuousWithinAt).div
        ((continuous_const.sub (continuous_pow 2)).continuousWithinAt.sqrt)
        (Real.sqrt_pos.mpr hr2).ne'
    have hderiv : ∀ r ∈ Set.Icc a b,
        HasDerivAt (fun t : ℝ => -Real.sqrt (1 - t ^ 2)) (r / Real.sqrt (1 - r ^ 2)) r := by
      intro r hr
      have hr2 : 0 < 1 - r ^ 2 := by
        have h1 : r ^ 2 ≤ b ^ 2 := sq_le_sq' (by linarith [hr.1]) hr.2
        have h2 : b ^ 2 < 1 := by nlinarith
        linarith
      have hsub : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (-2 * r) r := by
        have h := (hasDerivAt_pow 2 r).const_sub (1 : ℝ)
        convert h using 1; ring
      have hsq : HasDerivAt (fun t : ℝ => Real.sqrt (1 - t ^ 2))
          ((-2 * r) / (2 * Real.sqrt (1 - r ^ 2))) r := hsub.sqrt hr2.ne'
      have hneg := hsq.neg
      convert hneg using 1
      have hpos : Real.sqrt (1 - r ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hr2).ne'
      field_simp [hpos]
    have hint_eq : ∫ r in a..b, r / Real.sqrt (1 - r ^ 2) =
        Real.sqrt (1 - a ^ 2) - Real.sqrt (1 - b ^ 2) := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun r hr => hderiv r (by rwa [Set.uIcc_of_le hab] at hr))
        (hcont.intervalIntegrable_of_Icc hab)]
      ring
    have hint_Ioc : ∫ r in Set.Ioc a b, r / Real.sqrt (1 - r ^ 2) =
        Real.sqrt (1 - a ^ 2) - Real.sqrt (1 - b ^ 2) := by
      rwa [← intervalIntegral.integral_of_le hab]
    have hnonneg : ∀ r ∈ Set.Ioc a b, 0 ≤ r / Real.sqrt (1 - r ^ 2) := by
      intro r hr
      exact div_nonneg (by linarith [hr.1]) (Real.sqrt_nonneg _)
    have hintOn : IntegrableOn (fun r : ℝ => r / Real.sqrt (1 - r ^ 2)) (Set.Ioc a b) volume :=
      (hcont.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc,
      ← ofReal_integral_eq_lintegral_ofReal hintOn
        ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall hnonneg)),
      hint_Ioc]
  · have hb1 : b = 1 := le_antisymm hb (not_lt.mp hlt)
    subst hb1
    rcases eq_or_lt_of_le hab with rfl | ha1
    · simp
    · let c : ℕ → ℝ := fun n => max a (1 - 1 / ((n : ℝ) + 2))
      have hc_ge : ∀ n, a ≤ c n := fun n => le_max_left _ _
      have hc_lt : ∀ n, c n < 1 := fun n => max_lt ha1 (by
        have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
        linarith)
      have hc_mono : Monotone c := by
        intro m n hmn
        refine max_le_max le_rfl ?_
        have hpos1 : (0 : ℝ) < (m : ℝ) + 2 := by positivity
        have hle : (m : ℝ) + 2 ≤ (n : ℝ) + 2 := by exact_mod_cast Nat.add_le_add_right hmn 2
        have : 1 / ((n : ℝ) + 2) ≤ 1 / ((m : ℝ) + 2) := one_div_le_one_div_of_le hpos1 hle
        linarith
      have hc_tendsto : Tendsto c atTop (nhds 1) := by
        have hinv0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (nhds 0) := by
          have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
          refine h.congr fun n => ?_
          simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
          ring_nf
        have hinv : Tendsto (fun n : ℕ => 1 - 1 / ((n : ℝ) + 2)) atTop (nhds (1 - 0)) :=
          tendsto_const_nhds.sub hinv0
        rw [sub_zero] at hinv
        have hmax : Tendsto (fun n : ℕ => max a (1 - 1 / ((n : ℝ) + 2))) atTop (nhds (max a 1)) :=
          tendsto_const_nhds.max hinv
        rwa [max_eq_right ha1.le] at hmax
      let g : ℕ → ℝ → ℝ≥0∞ := fun n =>
        (Set.Ioo a (c n)).indicator (fun r => ENNReal.ofReal (r / Real.sqrt (1 - r ^ 2)))
      have hg_meas : ∀ n, Measurable (g n) := fun n =>
        (by fun_prop : Measurable (fun r : ℝ => ENNReal.ofReal (r / Real.sqrt (1 - r ^ 2)))).indicator
          measurableSet_Ioo
      have hg_mono : Monotone g := by
        intro m n hmn r
        by_cases hr : r ∈ Set.Ioo a (c m)
        · have hr' : r ∈ Set.Ioo a (c n) := ⟨hr.1, lt_of_lt_of_le hr.2 (hc_mono hmn)⟩
          simp [g, hr, hr']
        · simp [g, hr]
      have hsup : (⨆ n, g n) =
          (Set.Ioo a 1).indicator (fun r => ENNReal.ofReal (r / Real.sqrt (1 - r ^ 2))) := by
        ext r
        rw [iSup_apply]
        by_cases hr : r ∈ Set.Ioo a 1
        · rw [Set.indicator_of_mem hr]
          have hev : ∀ᶠ n in atTop, r < c n := hc_tendsto.eventually (Ioi_mem_nhds hr.2)
          obtain ⟨n₀, hn₀⟩ := hev.exists
          refine le_antisymm ?_ ?_
          · refine iSup_le fun n => ?_
            by_cases hrm : r ∈ Set.Ioo a (c n)
            · simp [g, hrm]
            · simp [g, hrm]
          · refine le_trans ?_ (le_iSup (fun n => g n r) n₀)
            simp [g, hr.1, hn₀]
        · rw [Set.indicator_of_notMem hr]
          refine le_antisymm (iSup_le fun n => ?_) bot_le
          have hrm : r ∉ Set.Ioo a (c n) := fun h => hr ⟨h.1, lt_trans h.2 (hc_lt n)⟩
          simp [g, hrm]
      have hstep : ∀ n, ∫⁻ r, g n r ∂volume =
          ENNReal.ofReal (Real.sqrt (1 - a ^ 2) - Real.sqrt (1 - (c n) ^ 2)) := by
        intro n
        rw [lintegral_indicator measurableSet_Ioo]
        have hcont : ContinuousOn (fun r : ℝ => r / Real.sqrt (1 - r ^ 2)) (Set.Icc a (c n)) := by
          intro r hr
          have hr2 : 0 < 1 - r ^ 2 := by
            have hc0 : 0 ≤ c n := le_trans ha (hc_ge n)
            have h1 : r ^ 2 ≤ (c n) ^ 2 := sq_le_sq' (by linarith [hr.1, hc0]) hr.2
            have h2 : (c n) ^ 2 < 1 := by nlinarith [hc_lt n, hc0]
            linarith
          exact (continuous_id.continuousWithinAt).div
            ((continuous_const.sub (continuous_pow 2)).continuousWithinAt.sqrt)
            (Real.sqrt_pos.mpr hr2).ne'
        have hderiv : ∀ r ∈ Set.Icc a (c n),
            HasDerivAt (fun t : ℝ => -Real.sqrt (1 - t ^ 2)) (r / Real.sqrt (1 - r ^ 2)) r := by
          intro r hr
          have hr2 : 0 < 1 - r ^ 2 := by
            have hc0 : 0 ≤ c n := le_trans ha (hc_ge n)
            have h1 : r ^ 2 ≤ (c n) ^ 2 := sq_le_sq' (by linarith [hr.1, hc0]) hr.2
            have h2 : (c n) ^ 2 < 1 := by nlinarith [hc_lt n, hc0]
            linarith
          have hsub : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (-2 * r) r := by
            have h := (hasDerivAt_pow 2 r).const_sub (1 : ℝ)
            convert h using 1; ring
          have hsq := (hsub.sqrt hr2.ne').neg
          convert hsq using 1
          have hpos : Real.sqrt (1 - r ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hr2).ne'
          field_simp [hpos]
        have hint_Ioc : ∫ r in Set.Ioc a (c n), r / Real.sqrt (1 - r ^ 2) =
            Real.sqrt (1 - a ^ 2) - Real.sqrt (1 - (c n) ^ 2) := by
          rw [← intervalIntegral.integral_of_le (hc_ge n),
            intervalIntegral.integral_eq_sub_of_hasDerivAt
              (fun r hr => hderiv r (by rwa [Set.uIcc_of_le (hc_ge n)] at hr))
              (hcont.intervalIntegrable_of_Icc (hc_ge n))]
          ring
        have hnonneg : ∀ r ∈ Set.Ioc a (c n), 0 ≤ r / Real.sqrt (1 - r ^ 2) := fun r hr =>
          div_nonneg (by linarith [hr.1]) (Real.sqrt_nonneg _)
        rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc,
          ← ofReal_integral_eq_lintegral_ofReal
            ((hcont.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self)
            ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall hnonneg)),
          hint_Ioc]
      rw [← lintegral_indicator measurableSet_Ioo, ← hsup]
      simp_rw [iSup_apply]
      rw [lintegral_iSup hg_meas hg_mono]
      simp_rw [hstep]
      have hlim : Tendsto (fun n => ENNReal.ofReal (Real.sqrt (1 - a ^ 2) - Real.sqrt (1 - (c n) ^ 2)))
          atTop (nhds (ENNReal.ofReal (Real.sqrt (1 - a ^ 2) - Real.sqrt (1 - 1 ^ 2)))) := by
        refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
        refine tendsto_const_nhds.sub ?_
        have hsq : Tendsto (fun n => 1 - (c n) ^ 2) atTop (nhds (1 - 1 ^ 2)) :=
          tendsto_const_nhds.sub (hc_tendsto.pow 2)
        exact Real.continuous_sqrt.continuousAt.tendsto.comp hsq
      have hmono_val : Monotone (fun n => ENNReal.ofReal (Real.sqrt (1 - a ^ 2) - Real.sqrt (1 - (c n) ^ 2))) := by
        intro m n hmn
        refine ENNReal.ofReal_le_ofReal ?_
        have hcm : (c m) ^ 2 ≤ (c n) ^ 2 := sq_le_sq' (by linarith [hc_ge m, hc_ge n]) (hc_mono hmn)
        have hsqrt : Real.sqrt (1 - (c n) ^ 2) ≤ Real.sqrt (1 - (c m) ^ 2) :=
          Real.sqrt_le_sqrt (by linarith)
        linarith
      exact tendsto_nhds_unique (tendsto_atTop_iSup hmono_val) hlim

/-- Exact `rieszDiskMeasure` mass of any closed annulus `{ y : a ≤ ‖y‖ ≤ b }` with `0 ≤ a ≤ b ≤ 1`. -/
lemma rieszDiskMeasure_annulus {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    rieszDiskMeasure { y : Euc 2 | a ≤ ‖y‖ ∧ ‖y‖ ≤ b } =
      ENNReal.ofReal (Real.sqrt (1 - a ^ 2) - Real.sqrt (1 - b ^ 2)) := by
  have hmeas_set : MeasurableSet { y : Euc 2 | a ≤ ‖y‖ ∧ ‖y‖ ≤ b } :=
    (measurableSet_le measurable_const continuous_norm.measurable).inter
      (measurableSet_le continuous_norm.measurable measurable_const)
  rw [rieszDiskMeasure, withDensity_apply _ hmeas_set, ← lintegral_indicator hmeas_set]
  rw [lintegral_euc2_polar]
  have htarget : polarCoord.target = Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi := rfl
  rw [htarget, Measure.volume_eq_prod, setLIntegral_prod]
  · have hinner : ∀ r ∈ Set.Ioi (0 : ℝ),
        (∫⁻ θ in Set.Ioo (-Real.pi) Real.pi,
          ENNReal.ofReal r *
            ({ y : Euc 2 | a ≤ ‖y‖ ∧ ‖y‖ ≤ b }.indicator rieszDiskDensity
              (complexToEuc2 (Complex.polarCoord.symm (r, θ)))) ∂volume) =
        ENNReal.ofReal (2 * Real.pi) *
          (if a ≤ r ∧ r ≤ b ∧ r < 1 then
            ENNReal.ofReal (r / (2 * Real.pi * Real.sqrt (1 - r ^ 2))) else 0) := by
      intro r hr
      have hrpos : 0 < r := hr
      have hnorm : ∀ θ : ℝ, ‖complexToEuc2 (Complex.polarCoord.symm (r, θ))‖ = r := by
        intro θ
        rw [complexToEuc2.norm_map, Complex.norm_polarCoord_symm, abs_of_pos hrpos]
      have hcongr : ∀ θ ∈ Set.Ioo (-Real.pi) Real.pi,
          ENNReal.ofReal r *
            ({ y : Euc 2 | a ≤ ‖y‖ ∧ ‖y‖ ≤ b }.indicator rieszDiskDensity
              (complexToEuc2 (Complex.polarCoord.symm (r, θ)))) =
          (if a ≤ r ∧ r ≤ b ∧ r < 1 then
            ENNReal.ofReal (r / (2 * Real.pi * Real.sqrt (1 - r ^ 2))) else 0) := by
        intro θ _
        by_cases hcond : a ≤ r ∧ r ≤ b ∧ r < 1
        · have hmem : complexToEuc2 (Complex.polarCoord.symm (r, θ)) ∈
              { y : Euc 2 | a ≤ ‖y‖ ∧ ‖y‖ ≤ b } := by
            simp only [Set.mem_ofPred_eq, hnorm θ]
            exact ⟨hcond.1, hcond.2.1⟩
          rw [Set.indicator_of_mem hmem]
          unfold rieszDiskDensity
          rw [hnorm θ]
          simp only [hcond.1, hcond.2.1, hcond.2.2, and_self, ↓reduceIte,
            ← ENNReal.ofReal_mul hrpos.le, mul_one_div]
        · simp only [hcond, ↓reduceIte]
          by_cases hmem : complexToEuc2 (Complex.polarCoord.symm (r, θ)) ∈
              { y : Euc 2 | a ≤ ‖y‖ ∧ ‖y‖ ≤ b }
          · rw [Set.indicator_of_mem hmem]
            have hrab : a ≤ r ∧ r ≤ b := by
              rw [Set.mem_ofPred_eq, hnorm θ] at hmem
              exact hmem
            have hnotlt : ¬ r < 1 := fun h => hcond ⟨hrab.1, hrab.2, h⟩
            unfold rieszDiskDensity
            rw [hnorm θ]
            simp [hnotlt]
          · rw [Set.indicator_of_notMem hmem, mul_zero]
      rw [setLIntegral_congr_fun measurableSet_Ioo hcongr, setLIntegral_const]
      simp only [Real.volume_Ioo, sub_neg_eq_add, ← two_mul, mul_comm]
    rw [setLIntegral_congr_fun measurableSet_Ioi hinner]
    have hsimp : ∀ r ∈ Set.Ioi (0 : ℝ),
        ENNReal.ofReal (2 * Real.pi) *
          (if a ≤ r ∧ r ≤ b ∧ r < 1 then
            ENNReal.ofReal (r / (2 * Real.pi * Real.sqrt (1 - r ^ 2))) else 0) =
        if a ≤ r ∧ r ≤ b ∧ r < 1 then ENNReal.ofReal (r / Real.sqrt (1 - r ^ 2)) else 0 := by
      intro r _
      split_ifs
      · rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        have hpi : 2 * Real.pi ≠ 0 := by positivity
        field_simp [hpi]
      · simp
    rw [setLIntegral_congr_fun measurableSet_Ioi hsimp]
    have hae : (fun r : ℝ =>
        if a ≤ r ∧ r ≤ b ∧ r < 1 then ENNReal.ofReal (r / Real.sqrt (1 - r ^ 2)) else 0) =ᵐ[volume.restrict (Set.Ioi 0)]
        (Set.Ioo a b).indicator (fun r : ℝ => ENNReal.ofReal (r / Real.sqrt (1 - r ^ 2))) := by
      have hnull : volume ({a, b} : Set ℝ) = 0 := by
        rw [Set.insert_eq, measure_union_null_iff]
        exact ⟨measure_singleton a, measure_singleton b⟩
      filter_upwards [ae_restrict_mem measurableSet_Ioi,
        ae_restrict_of_ae (compl_mem_ae_iff.mpr hnull)] with r hr0 hrab
      have hne_a : r ≠ a := fun h => hrab (Or.inl h)
      have hne_b : r ≠ b := fun h => hrab (Or.inr h)
      by_cases hmem : r ∈ Set.Ioo a b
      · have hcond : a ≤ r ∧ r ≤ b ∧ r < 1 := ⟨hmem.1.le, hmem.2.le, lt_of_lt_of_le hmem.2 hb⟩
        simp [Set.indicator_of_mem hmem, hcond]
      · have hcond : ¬ (a ≤ r ∧ r ≤ b ∧ r < 1) := by
          rintro ⟨h1, h2, _⟩
          exact hmem ⟨lt_of_le_of_ne h1 hne_a.symm, lt_of_le_of_ne h2 hne_b⟩
        simp [Set.indicator_of_notMem hmem, hcond]
    rw [lintegral_congr_ae hae, lintegral_indicator measurableSet_Ioo,
      Measure.restrict_restrict measurableSet_Ioo]
    have hinter : Set.Ioo a b ∩ Set.Ioi (0 : ℝ) = Set.Ioo a b :=
      Set.inter_eq_left.mpr fun r hr => lt_of_le_of_lt ha hr.1
    rw [hinter]
    exact lintegral_Ioo_r_div_sqrt_one_sub_sq ha hab hb
  · exact ((measurable_fst.ennreal_ofReal).mul
      ((measurable_rieszDiskDensity.indicator hmeas_set).comp
        (complexToEuc2.continuous.measurable.comp
          (Complex.measurableEquivRealProd.symm.measurable.comp
            continuous_polarCoord_symm.measurable)))).aemeasurable

lemma rieszDiskMeasure_closedUnitDisk : rieszDiskMeasure closedUnitDisk = 1 := by
  have hset : closedUnitDisk = { y : Euc 2 | 0 ≤ ‖y‖ ∧ ‖y‖ ≤ 1 } := by
    ext y
    simp [closedUnitDisk, Metric.mem_closedBall, dist_zero_right, norm_nonneg]
  rw [hset, rieszDiskMeasure_annulus le_rfl zero_le_one le_rfl]
  norm_num

lemma measurableSet_closedUnitDisk : MeasurableSet closedUnitDisk :=
  Metric.isClosed_closedBall.measurableSet

lemma rieszDiskMeasure_compl : rieszDiskMeasure closedUnitDiskᶜ = 0 := by
  rw [rieszDiskMeasure, withDensity_apply _ measurableSet_closedUnitDisk.compl]
  refine (setLIntegral_eq_zero_iff' measurableSet_closedUnitDisk.compl
    measurable_rieszDiskDensity.aemeasurable).mpr ?_
  refine Eventually.of_forall fun y hy => ?_
  have hnotlt : ¬ ‖y‖ < 1 := by
    intro hlt
    exact hy (by simpa [closedUnitDisk, Metric.mem_closedBall, dist_zero_right] using hlt.le)
  simp [rieszDiskDensity, hnotlt]

instance rieszDiskMeasure_isProbability : IsProbabilityMeasure rieszDiskMeasure := by
  constructor
  have huniv : (Set.univ : Set (Euc 2)) = closedUnitDisk ∪ closedUnitDiskᶜ :=
    (Set.union_compl_self _).symm
  rw [huniv, measure_union disjoint_compl_right measurableSet_closedUnitDisk.compl,
    rieszDiskMeasure_closedUnitDisk, rieszDiskMeasure_compl, add_zero]

instance rieszDiskMeasure_nullSingleton : NullSingletonClass rieszDiskMeasure := by
  constructor
  intro x
  exact withDensity_absolutelyContinuous volume rieszDiskDensity (measure_singleton x)

lemma rieszDiskMeasure_outerAnnulus :
    (rieszDiskMeasure { y : Euc 2 | Real.sqrt 3 / 2 ≤ ‖y‖ ∧ ‖y‖ ≤ 1 }).toReal = 1 / 2 := by
  have ha0 : (0 : ℝ) ≤ Real.sqrt 3 / 2 := by positivity
  have ha1 : Real.sqrt 3 / 2 ≤ 1 := by
    have h3 : Real.sqrt 3 ≤ 2 := by
      calc Real.sqrt 3 ≤ Real.sqrt 4 := Real.sqrt_le_sqrt (by norm_num)
        _ = 2 := by norm_num
    linarith
  rw [rieszDiskMeasure_annulus ha0 ha1 le_rfl]
  have hsq : 1 - (Real.sqrt 3 / 2) ^ 2 = 1 / 4 := by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  rw [hsq]
  have hsqrt : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hsqrt]
  norm_num

lemma sqrt3_div_two_pi_lt_half : Real.sqrt 3 / (2 * Real.pi) < 1 / 2 := by
  have hpi : 2 < Real.pi := by linarith [Real.pi_gt_three]
  have hsqrt3 : Real.sqrt 3 < 2 := by
    calc Real.sqrt 3 < Real.sqrt 4 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      _ = 2 := by norm_num
  have hpos : 0 < 2 * Real.pi := by positivity
  rw [div_lt_div_iff₀ hpos (by norm_num : (0 : ℝ) < 2)]
  nlinarith

/-! ### Helper 3: Constant Coulomb potential `∫ y, ‖x - y‖⁻¹ ∂rieszDiskMeasure = π / 2` -/

lemma lintegral_Ioo_inv_sqrt_one_sub_sq :
    (∫⁻ v in Set.Ioo (-1 : ℝ) 1, ENNReal.ofReal (1 / Real.sqrt (1 - v ^ 2)) ∂volume) =
      ENNReal.ofReal Real.pi := by
  let a : ℕ → ℝ := fun n => 1 - 1 / ((n : ℝ) + 2)
  have ha_pos : ∀ n, 0 < a n := fun n => by
    have : 1 / ((n : ℝ) + 2) ≤ 1 / (2 : ℝ) :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    dsimp [a]; linarith
  have ha_lt : ∀ n, a n < 1 := fun n => by
    have : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
    dsimp [a]; linarith
  have ha_mono : Monotone a := fun m n hmn => by
    dsimp [a]
    have hle : (m : ℝ) + 2 ≤ (n : ℝ) + 2 := by exact_mod_cast Nat.add_le_add_right hmn 2
    have := one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (m : ℝ) + 2) hle
    linarith
  have ha_tendsto : Tendsto a atTop (nhds 1) := by
    have hinv0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (nhds 0) := by
      have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
      refine h.congr fun n => ?_
      simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
      ring_nf
    simpa [a] using tendsto_const_nhds.sub hinv0
  let g : ℕ → ℝ → ℝ≥0∞ := fun n =>
    (Set.Ioo (-a n) (a n)).indicator (fun v => ENNReal.ofReal (1 / Real.sqrt (1 - v ^ 2)))
  have hg_meas : ∀ n, Measurable (g n) := fun n =>
    (by fun_prop : Measurable (fun v : ℝ => ENNReal.ofReal (1 / Real.sqrt (1 - v ^ 2)))).indicator
      measurableSet_Ioo
  have hg_mono : Monotone g := fun m n hmn v => by
    by_cases hv : v ∈ Set.Ioo (-a m) (a m)
    · have hv' : v ∈ Set.Ioo (-a n) (a n) :=
        ⟨lt_of_le_of_lt (neg_le_neg (ha_mono hmn)) hv.1, lt_of_lt_of_le hv.2 (ha_mono hmn)⟩
      simp [g, hv, hv']
    · simp [g, hv]
  have hsup : (⨆ n, g n) =
      (Set.Ioo (-1 : ℝ) 1).indicator (fun v => ENNReal.ofReal (1 / Real.sqrt (1 - v ^ 2))) := by
    ext v
    rw [iSup_apply]
    by_cases hv : v ∈ Set.Ioo (-1 : ℝ) 1
    · rw [Set.indicator_of_mem hv]
      have h1 : ∀ᶠ n in atTop, v < a n := ha_tendsto.eventually (Ioi_mem_nhds hv.2)
      have h2 : ∀ᶠ n in atTop, -a n < v :=
        (ha_tendsto.neg).eventually (Iio_mem_nhds hv.1)
      obtain ⟨n₀, hn₀⟩ := (h1.and h2).exists
      refine le_antisymm ?_ ?_
      · refine iSup_le fun n => ?_
        by_cases hvm : v ∈ Set.Ioo (-a n) (a n)
        · simp [g, hvm]
        · simp [g, hvm]
      · refine le_trans ?_ (le_iSup (fun n => g n v) n₀)
        simp [g, hn₀.1, hn₀.2]
    · rw [Set.indicator_of_notMem hv]
      refine le_antisymm (iSup_le fun n => ?_) bot_le
      have hvm : v ∉ Set.Ioo (-a n) (a n) := fun h =>
        hv ⟨lt_trans (neg_lt_neg (ha_lt n)) h.1, lt_trans h.2 (ha_lt n)⟩
      simp [g, hvm]
  have hstep : ∀ n, ∫⁻ v, g n v ∂volume = ENNReal.ofReal (2 * Real.arcsin (a n)) := by
    intro n
    rw [lintegral_indicator measurableSet_Ioo]
    have hle : -a n ≤ a n := by linarith [ha_pos n]
    have hcont : ContinuousOn (fun v : ℝ => 1 / Real.sqrt (1 - v ^ 2)) (Set.Icc (-a n) (a n)) := by
      intro v hv
      have hv2 : 0 < 1 - v ^ 2 := by
        have h1 : v ^ 2 ≤ (a n) ^ 2 := sq_le_sq' hv.1 hv.2
        have h2 : (a n) ^ 2 < 1 := by nlinarith [ha_pos n, ha_lt n]
        linarith
      exact continuousWithinAt_const.div
        ((continuous_const.sub (continuous_pow 2)).continuousWithinAt.sqrt)
        (Real.sqrt_pos.mpr hv2).ne'
    have hderiv : ∀ v ∈ Set.Icc (-a n) (a n),
        HasDerivAt Real.arcsin (1 / Real.sqrt (1 - v ^ 2)) v := by
      intro v hv
      have hne1 : v ≠ -1 := by linarith [hv.1, ha_lt n]
      have hne2 : v ≠ 1 := by linarith [hv.2, ha_lt n]
      simpa [one_div] using Real.hasDerivAt_arcsin hne1 hne2
    have hint : ∫ v in Set.Ioc (-a n) (a n), 1 / Real.sqrt (1 - v ^ 2) = 2 * Real.arcsin (a n) := by
      rw [← intervalIntegral.integral_of_le hle,
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun v hv => hderiv v (by rwa [Set.uIcc_of_le hle] at hv))
          (hcont.intervalIntegrable_of_Icc hle),
        Real.arcsin_neg]
      ring
    have hnonneg : ∀ v ∈ Set.Ioc (-a n) (a n), 0 ≤ 1 / Real.sqrt (1 - v ^ 2) := fun _ _ =>
      by positivity
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc,
      ← ofReal_integral_eq_lintegral_ofReal
        ((hcont.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self)
        ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall hnonneg)),
      hint]
  rw [← lintegral_indicator measurableSet_Ioo, ← hsup]
  simp_rw [iSup_apply]
  rw [lintegral_iSup hg_meas hg_mono]
  simp_rw [hstep]
  have hlim : Tendsto (fun n => ENNReal.ofReal (2 * Real.arcsin (a n))) atTop
      (nhds (ENNReal.ofReal Real.pi)) := by
    have h2 : 2 * Real.arcsin 1 = Real.pi := by rw [Real.arcsin_one]; ring
    rw [← h2]
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_const_nhds.mul (Real.continuous_arcsin.continuousAt.tendsto.comp ha_tendsto))
  have hmono_val : Monotone (fun n => ENNReal.ofReal (2 * Real.arcsin (a n))) := fun m n hmn =>
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.arcsin_le_arcsin (ha_mono hmn)) (by norm_num))
  exact tendsto_nhds_unique (tendsto_atTop_iSup hmono_val) hlim

/-- For any `b > 0`, the chord integral `∫⁻ s, 1_{s^2 < b^2} / (2π √(b^2 - s^2)) ds = 1/2`. -/
lemma lintegral_chord_density {b : ℝ} (hb : 0 < b) :
    (∫⁻ s : ℝ,
      (if s ^ 2 < b ^ 2 then ENNReal.ofReal (1 / (2 * Real.pi * Real.sqrt (b ^ 2 - s ^ 2))) else 0)
      ∂volume) = ENNReal.ofReal (1 / 2) := by
  let f : ℝ → ℝ≥0∞ := fun s =>
    if s ^ 2 < b ^ 2 then ENNReal.ofReal (1 / (2 * Real.pi * Real.sqrt (b ^ 2 - s ^ 2))) else 0
  have hf_meas : Measurable f := by
    unfold f
    refine Measurable.ite (measurableSet_lt (measurable_id.pow_const 2) measurable_const)
      (by fun_prop) measurable_const
  -- Change of variables `s = b * v`: `Measure.map (b * ·) volume = ENNReal.ofReal b⁻¹ • volume`
  have hmap : Measure.map (fun v : ℝ => b * v) volume = ENNReal.ofReal b⁻¹ • volume := by
    refine Measure.ext fun s hs => ?_
    rw [Measure.map_apply (measurable_const_mul b) hs, Measure.smul_apply, smul_eq_mul,
      Real.volume_preimage_mul_left hb.ne', abs_of_pos (inv_pos.mpr hb)]
  have hchange : ∫⁻ v : ℝ, f (b * v) ∂volume = ENNReal.ofReal b⁻¹ * ∫⁻ s : ℝ, f s ∂volume := by
    rw [← lintegral_map hf_meas (measurable_const_mul b), hmap, lintegral_smul_measure,
      smul_eq_mul]
  have hmul : (∫⁻ s : ℝ, f s ∂volume) = ENNReal.ofReal b * ∫⁻ v : ℝ, f (b * v) ∂volume := by
    rw [hchange, ← mul_assoc, ← ENNReal.ofReal_mul hb.le, mul_inv_cancel₀ hb.ne',
      ENNReal.ofReal_one, one_mul]
  change ∫⁻ s : ℝ, f s ∂volume = ENNReal.ofReal (1 / 2)
  rw [hmul, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have heq : (fun v : ℝ => ENNReal.ofReal b * f (b * v)) =
      fun v : ℝ => ENNReal.ofReal (1 / (2 * Real.pi)) *
        ((Set.Ioo (-1 : ℝ) 1).indicator (fun v => ENNReal.ofReal (1 / Real.sqrt (1 - v ^ 2))) v) := by
    ext v
    dsimp [f]
    have hiff : (b * v) ^ 2 < b ^ 2 ↔ v ∈ Set.Ioo (-1 : ℝ) 1 := by
      rw [mul_pow, Set.mem_Ioo]
      constructor
      · intro h
        have hv2 : v ^ 2 < 1 := by nlinarith [sq_pos_of_pos hb]
        exact ⟨by nlinarith, by nlinarith⟩
      · intro h
        have hv2 : v ^ 2 < 1 := by nlinarith [h.1, h.2]
        nlinarith [sq_pos_of_pos hb]
    by_cases hv : v ∈ Set.Ioo (-1 : ℝ) 1
    · have hbv : (b * v) ^ 2 < b ^ 2 := hiff.mpr hv
      simp only [hbv, ↓reduceIte, Set.indicator_of_mem hv,
        ← ENNReal.ofReal_mul hb.le, ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 1 / (2 * Real.pi))]
      congr 1
      have hfactor : b ^ 2 - (b * v) ^ 2 = b ^ 2 * (1 - v ^ 2) := by ring
      rw [hfactor, Real.sqrt_mul (sq_nonneg b), Real.sqrt_sq hb.le]
      field_simp [hb.ne']
    · have hbv : ¬ (b * v) ^ 2 < b ^ 2 := mt hiff.mp hv
      simp only [hbv, ↓reduceIte, Set.indicator_of_notMem hv, mul_zero]
  rw [heq, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_indicator measurableSet_Ioo,
    lintegral_Ioo_inv_sqrt_one_sub_sq, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp [Real.pi_pos.ne']

/-- Unit vector in `Euc 2` at angle `θ`. -/
noncomputable def unitVec2 (θ : ℝ) : Euc 2 :=
  complexToEuc2 (Complex.polarCoord.symm (1, θ))

lemma norm_unitVec2 (θ : ℝ) : ‖unitVec2 θ‖ = 1 := by
  rw [unitVec2, complexToEuc2.norm_map, Complex.norm_polarCoord_symm]
  norm_num

lemma complexToEuc2_polarCoord_symm (r θ : ℝ) :
    complexToEuc2 (Complex.polarCoord.symm (r, θ)) = r • unitVec2 θ := by
  have h : Complex.polarCoord.symm (r, θ) = r • Complex.polarCoord.symm (1, θ) := by
    simp only [Complex.polarCoord_symm_apply, Complex.real_smul, Complex.ofReal_one, one_mul]
  rw [h, map_smul, unitVec2]

lemma unitVec2_sub_pi (θ : ℝ) : unitVec2 (θ - Real.pi) = -unitVec2 θ := by
  unfold unitVec2
  rw [← map_neg]
  congr 1
  simp [Complex.polarCoord_symm_apply, Real.cos_sub_pi, Real.sin_sub_pi]
  ring

lemma measurable_unitVec2 : Measurable unitVec2 := by
  unfold unitVec2
  exact complexToEuc2.continuous.measurable.comp
    (Complex.measurableEquivRealProd.symm.measurable.comp
      (continuous_polarCoord_symm.measurable.comp (measurable_const.prodMk measurable_id)))

/-- For `x ∈ closedUnitDisk`, for a.e. `θ ∈ (0, π)`, the full chord line integral
`∫⁻ t : ℝ, rieszDiskDensity (x + t • unitVec2 θ) ∂volume = ENNReal.ofReal (1 / 2)`. -/
lemma lintegral_chord_ae_eq_half {x : Euc 2} (hx : x ∈ closedUnitDisk) :
    (fun θ : ℝ => ∫⁻ t : ℝ, rieszDiskDensity (x + t • unitVec2 θ) ∂volume) =ᵐ[volume.restrict (Set.Ioo 0 Real.pi)]
      fun _ => ENNReal.ofReal (1 / 2) := by
  have hxnorm : ‖x‖ ≤ 1 := by simpa [closedUnitDisk, Metric.mem_closedBall, dist_zero_right] using hx
  have hbad_null : volume { θ ∈ Set.Ioo (0 : ℝ) Real.pi | 1 - ‖x‖ ^ 2 + ⟪x, unitVec2 θ⟫ ^ 2 ≤ 0 } = 0 := by
    by_cases hx1 : ‖x‖ < 1
    · have hempty : { θ ∈ Set.Ioo (0 : ℝ) Real.pi | 1 - ‖x‖ ^ 2 + ⟪x, unitVec2 θ⟫ ^ 2 ≤ 0 } = ∅ := by
        ext θ; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_le]
        intro _
        have h1 : ‖x‖ ^ 2 < 1 := by nlinarith [norm_nonneg x]
        nlinarith [sq_nonneg ⟪x, unitVec2 θ⟫]
      rw [hempty, measure_empty]
    · have hx_eq : ‖x‖ = 1 := le_antisymm hxnorm (not_lt.mp hx1)
      have hsub : { θ ∈ Set.Ioo (0 : ℝ) Real.pi | 1 - ‖x‖ ^ 2 + ⟪x, unitVec2 θ⟫ ^ 2 ≤ 0 }.Subsingleton := by
        intro θ₁ hθ₁ θ₂ hθ₂
        have hi1 : ⟪x, unitVec2 θ₁⟫ = 0 := by
          have hle := hθ₁.2
          rw [hx_eq] at hle
          nlinarith [sq_nonneg ⟪x, unitVec2 θ₁⟫]
        have hi2 : ⟪x, unitVec2 θ₂⟫ = 0 := by
          have hle := hθ₂.2
          rw [hx_eq] at hle
          nlinarith [sq_nonneg ⟪x, unitVec2 θ₂⟫]
        have hinner_eq : ∀ θ : ℝ, ⟪x, unitVec2 θ⟫ = x 0 * Real.cos θ + x 1 * Real.sin θ := by
          intro θ
          rw [unitVec2, EuclideanSpace.inner_eq_star_dotProduct]
          simp only [star_trivial, dotProduct, Fin.sum_univ_two, complexToEuc2,
            Complex.orthonormalBasisOneI_repr_apply, Complex.polarCoord_symm_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
          simp only [Complex.ofReal_one, one_mul, Complex.add_re, Complex.ofReal_re,
            Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im,
            mul_one, sub_self, add_zero, Complex.add_im, Complex.mul_im, zero_add]
          ring
        rw [hinner_eq] at hi1 hi2
        have hxsq : x 0 ^ 2 + x 1 ^ 2 = 1 := by
          have := EuclideanSpace.norm_sq_eq x
          rw [hx_eq, Fin.sum_univ_two] at this
          simpa [Real.norm_eq_abs, sq_abs] using this.symm
        have hsin : Real.sin (θ₁ - θ₂) = 0 := by
          rw [Real.sin_sub]
          have hdet : (x 0 ^ 2 + x 1 ^ 2) * (Real.sin θ₁ * Real.cos θ₂ - Real.cos θ₁ * Real.sin θ₂) = 0 := by
            have h1 := congrArg (fun t => x 1 * Real.cos θ₂ * t) hi1
            have h2 := congrArg (fun t => x 1 * Real.cos θ₁ * t) hi2
            have h3 := congrArg (fun t => x 0 * Real.sin θ₂ * t) hi1
            have h4 := congrArg (fun t => x 0 * Real.sin θ₁ * t) hi2
            linarith
          rw [hxsq, one_mul] at hdet
          exact hdet
        have hdiff_lt : |θ₁ - θ₂| < Real.pi := by
          rw [abs_lt]
          exact ⟨by linarith [hθ₁.1.1, hθ₂.1.2], by linarith [hθ₁.1.2, hθ₂.1.1]⟩
        rw [Real.sin_eq_zero_iff] at hsin
        obtain ⟨k, hk⟩ := hsin
        have hk0 : k = 0 := by
          by_contra hkne
          have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hkne
          have hge : Real.pi ≤ |θ₁ - θ₂| := by
            rw [← hk, abs_mul, abs_of_pos Real.pi_pos]
            nlinarith [Real.pi_pos]
          linarith
        subst hk0
        simp at hk
        linarith
      exact hsub.countable.measure_zero volume
  filter_upwards [ae_restrict_mem measurableSet_Ioo,
    ae_restrict_of_ae (compl_mem_ae_iff.mpr hbad_null)] with θ hθ hgood
  have hb2_pos : 0 < 1 - ‖x‖ ^ 2 + ⟪x, unitVec2 θ⟫ ^ 2 := by
    by_contra hle
    exact hgood ⟨hθ, not_lt.mp hle⟩
  let c : ℝ := ⟪x, unitVec2 θ⟫
  let b : ℝ := Real.sqrt (1 - ‖x‖ ^ 2 + c ^ 2)
  have hb_pos : 0 < b := Real.sqrt_pos.mpr hb2_pos
  have hb_sq : b ^ 2 = 1 - ‖x‖ ^ 2 + c ^ 2 := Real.sq_sqrt hb2_pos.le
  rw [← MeasureTheory.lintegral_sub_right_eq_self
    (fun t : ℝ => rieszDiskDensity (x + t • unitVec2 θ)) c]
  have hrew : ∀ s : ℝ,
      rieszDiskDensity (x + (s - c) • unitVec2 θ) =
        if s ^ 2 < b ^ 2 then
          ENNReal.ofReal (1 / (2 * Real.pi * Real.sqrt (b ^ 2 - s ^ 2))) else 0 := by
    intro s
    have hnorm_sq : ‖x + (s - c) • unitVec2 θ‖ ^ 2 = ‖x‖ ^ 2 + 2 * (s - c) * c + (s - c) ^ 2 := by
      rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, norm_unitVec2, mul_one, sq_abs,
        inner_smul_right]
      dsimp [c]; ring
    have h1sub : 1 - ‖x + (s - c) • unitVec2 θ‖ ^ 2 = b ^ 2 - s ^ 2 := by
      rw [hnorm_sq, hb_sq]; ring
    have hlt_iff : ‖x + (s - c) • unitVec2 θ‖ < 1 ↔ s ^ 2 < b ^ 2 := by
      constructor
      · intro h
        have : ‖x + (s - c) • unitVec2 θ‖ ^ 2 < 1 := by nlinarith [norm_nonneg (x + (s - c) • unitVec2 θ)]
        linarith
      · intro h
        have hsq : ‖x + (s - c) • unitVec2 θ‖ ^ 2 < 1 := by linarith
        nlinarith [norm_nonneg (x + (s - c) • unitVec2 θ)]
    unfold rieszDiskDensity
    by_cases hs : s ^ 2 < b ^ 2
    · have hlt : ‖x + (s - c) • unitVec2 θ‖ < 1 := hlt_iff.mpr hs
      simp only [hlt, hs, ↓reduceIte, h1sub]
    · have hlt : ¬ ‖x + (s - c) • unitVec2 θ‖ < 1 := mt hlt_iff.mp hs
      simp only [hlt, hs, ↓reduceIte]
  simp_rw [hrew]
  exact lintegral_chord_density hb_pos

/-- Exact `lintegral` version of M. Riesz's constant Coulomb potential identity on `D`:
for every `x ∈ closedUnitDisk`, `∫⁻ y, ENNReal.ofReal ‖x - y‖⁻¹ ∂rieszDiskMeasure = ENNReal.ofReal (π / 2)`. -/
lemma lintegral_rieszDiskMeasure_potential {x : Euc 2} (hx : x ∈ closedUnitDisk) :
    (∫⁻ y : Euc 2, ENNReal.ofReal ‖x - y‖⁻¹ ∂rieszDiskMeasure) = ENNReal.ofReal (Real.pi / 2) := by
  rw [rieszDiskMeasure, lintegral_withDensity_eq_lintegral_mul _ measurable_rieszDiskDensity
    (by fun_prop)]
  simp only [Pi.mul_apply]
  have hshift :
      (∫⁻ y : Euc 2, rieszDiskDensity y * ENNReal.ofReal ‖x - y‖⁻¹ ∂volume) =
        ∫⁻ u : Euc 2, rieszDiskDensity (x + u) * ENNReal.ofReal ‖u‖⁻¹ ∂volume := by
    rw [← MeasureTheory.lintegral_add_left_eq_self
      (fun y : Euc 2 => rieszDiskDensity y * ENNReal.ofReal ‖x - y‖⁻¹) x]
    congr 1; ext u
    have hnorm : ‖x - (x + u)‖ = ‖u‖ := by simp [norm_neg]
    rw [hnorm]
  rw [hshift, lintegral_euc2_polar]
  have htarget : polarCoord.target = Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi := rfl
  rw [htarget]
  have hcancel : ∀ p ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
      ENNReal.ofReal p.1 *
        (rieszDiskDensity (x + complexToEuc2 (Complex.polarCoord.symm p)) *
          ENNReal.ofReal ‖complexToEuc2 (Complex.polarCoord.symm p)‖⁻¹) =
      rieszDiskDensity (x + p.1 • unitVec2 p.2) := by
    rintro ⟨r, θ⟩ ⟨hr, _⟩
    have hrpos : 0 < r := hr
    rw [complexToEuc2_polarCoord_symm, norm_smul, Real.norm_of_nonneg hrpos.le, norm_unitVec2,
      mul_one, ← mul_assoc, mul_comm (ENNReal.ofReal r), mul_assoc,
      ← ENNReal.ofReal_mul hrpos.le, mul_inv_cancel₀ hrpos.ne',
      ENNReal.ofReal_one, mul_one]
  rw [setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) hcancel]
  have hmeas_prod : Measurable (fun p : ℝ × ℝ => rieszDiskDensity (x + p.1 • unitVec2 p.2)) :=
    measurable_rieszDiskDensity.comp
      (measurable_const.add (measurable_fst.smul (measurable_unitVec2.comp measurable_snd)))
  rw [Measure.volume_eq_prod, setLIntegral_prod_symm _ hmeas_prod.aemeasurable]
  have hsplit : (Set.Ioo (-Real.pi) 0 ∪ Set.Ioo 0 Real.pi : Set ℝ) =ᵐ[volume]
      Set.Ioo (-Real.pi) Real.pi := by
    have hsub1 : (Set.Ioo (-Real.pi) 0 ∪ Set.Ioo 0 Real.pi) \ Set.Ioo (-Real.pi) Real.pi = ∅ := by
      refine Set.sdiff_eq_empty.mpr fun θ hθ => ?_
      rcases hθ with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨h1, lt_trans h2 Real.pi_pos⟩
      · exact ⟨lt_trans (neg_lt_zero.mpr Real.pi_pos) h1, h2⟩
    have hsub2 : Set.Ioo (-Real.pi) Real.pi \ (Set.Ioo (-Real.pi) 0 ∪ Set.Ioo 0 Real.pi) ⊆ {0} := by
      intro θ hθ
      rcases lt_trichotomy θ 0 with h | rfl | h
      · exact False.elim (hθ.2 (Or.inl ⟨hθ.1.1, h⟩))
      · rfl
      · exact False.elim (hθ.2 (Or.inr ⟨h, hθ.1.2⟩))
    rw [MeasureTheory.ae_eq_set]
    exact ⟨by rw [hsub1, measure_empty], measure_mono_null hsub2 (measure_singleton 0)⟩
  have hdisj_Ioo : Disjoint (Set.Ioo (-Real.pi) 0) (Set.Ioo 0 Real.pi) :=
    Set.disjoint_left.mpr fun θ h1 h2 => lt_irrefl 0 (lt_trans h2.1 h1.2)
  rw [← setLIntegral_congr hsplit, lintegral_union measurableSet_Ioo hdisj_Ioo]
  have hneg_half :
      (∫⁻ θ in Set.Ioo (-Real.pi) 0,
        ∫⁻ r in Set.Ioi (0 : ℝ), rieszDiskDensity (x + r • unitVec2 θ) ∂volume ∂volume) =
      ∫⁻ θ in Set.Ioo (0 : ℝ) Real.pi,
        ∫⁻ r in Set.Iio (0 : ℝ), rieszDiskDensity (x + r • unitVec2 θ) ∂volume ∂volume := by
    have hshift_th :
        (∫⁻ θ in Set.Ioo (-Real.pi) 0,
          ∫⁻ r in Set.Ioi (0 : ℝ), rieszDiskDensity (x + r • unitVec2 θ) ∂volume ∂volume) =
        ∫⁻ θ in Set.Ioo (0 : ℝ) Real.pi,
          ∫⁻ r in Set.Ioi (0 : ℝ),
            rieszDiskDensity (x + r • unitVec2 (θ - Real.pi)) ∂volume ∂volume := by
      rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo,
        ← MeasureTheory.lintegral_sub_right_eq_self _ Real.pi]
      congr 1; ext θ
      by_cases hθ : θ ∈ Set.Ioo (0 : ℝ) Real.pi
      · have hθ' : θ - Real.pi ∈ Set.Ioo (-Real.pi) 0 := ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
        simp [hθ, hθ']
      · have hθ' : θ - Real.pi ∉ Set.Ioo (-Real.pi) 0 := fun h =>
          hθ ⟨by linarith [h.1], by linarith [h.2]⟩
        simp [hθ, hθ']
    rw [hshift_th]
    refine setLIntegral_congr_fun measurableSet_Ioo fun θ _ => ?_
    rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Iio,
      ← MeasureTheory.lintegral_neg_eq_self]
    congr 1; ext r
    by_cases hr : r ∈ Set.Iio (0 : ℝ)
    · have hr' : -r ∈ Set.Ioi (0 : ℝ) := neg_pos.mpr hr
      simp only [Set.indicator_of_mem hr, Set.indicator_of_mem hr', unitVec2_sub_pi, smul_neg,
        neg_smul, neg_neg]
    · have hr' : -r ∉ Set.Ioi (0 : ℝ) := fun h => hr (neg_pos.mp h)
      simp [hr, hr']
  have hmeas_inner : Measurable (fun θ : ℝ =>
      ∫⁻ r in Set.Iio (0 : ℝ), rieszDiskDensity (x + r • unitVec2 θ) ∂volume) :=
    (measurable_rieszDiskDensity.comp
      (measurable_const.add (measurable_snd.smul (measurable_unitVec2.comp measurable_fst)))).lintegral_prod_right'
  rw [hneg_half, ← lintegral_add_left hmeas_inner]
  have hcombine : ∀ θ ∈ Set.Ioo (0 : ℝ) Real.pi,
      (∫⁻ r in Set.Iio (0 : ℝ), rieszDiskDensity (x + r • unitVec2 θ) ∂volume) +
      (∫⁻ r in Set.Ioi (0 : ℝ), rieszDiskDensity (x + r • unitVec2 θ) ∂volume) =
      ∫⁻ t : ℝ, rieszDiskDensity (x + t • unitVec2 θ) ∂volume := by
    intro θ _
    rw [← lintegral_union measurableSet_Ioi Set.Iio_disjoint_Ioi_same]
    have hunion : (Set.Iio (0 : ℝ) ∪ Set.Ioi (0 : ℝ)) =ᵐ[volume] Set.univ := by
      rw [MeasureTheory.ae_eq_set]
      refine ⟨by simp, ?_⟩
      have hsub : Set.univ \ (Set.Iio (0 : ℝ) ∪ Set.Ioi (0 : ℝ)) ⊆ {0} := by
        intro t ht
        rcases lt_trichotomy t 0 with h | rfl | h
        · exact False.elim (ht.2 (Or.inl h))
        · rfl
        · exact False.elim (ht.2 (Or.inr h))
      exact measure_mono_null hsub (measure_singleton 0)
    rw [setLIntegral_congr hunion, setLIntegral_univ]
  rw [setLIntegral_congr_fun measurableSet_Ioo hcombine,
    lintegral_congr_ae (lintegral_chord_ae_eq_half hx),
    setLIntegral_const, Real.volume_Ioo, sub_zero, ← ENNReal.ofReal_mul (by norm_num)]
  congr 1; ring

/-- Every point `x ∈ closedUnitDisk` has integrable Coulomb potential `‖x - ·‖⁻¹` against
`rieszDiskMeasure`, with exact constant value `π / 2`. -/
lemma integrable_rieszDiskMeasure_potential {x : Euc 2} (hx : x ∈ closedUnitDisk) :
    Integrable (fun y : Euc 2 => ‖x - y‖⁻¹) rieszDiskMeasure := by
  refine ⟨(by fun_prop : Measurable fun y : Euc 2 => ‖x - y‖⁻¹).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have heq : (fun y : Euc 2 => ‖‖x - y‖⁻¹‖ₑ) = fun y : Euc 2 => ENNReal.ofReal ‖x - y‖⁻¹ := by
    ext y
    rw [← ofReal_norm, Real.norm_of_nonneg (by positivity)]
  rw [heq, lintegral_rieszDiskMeasure_potential hx]
  exact ENNReal.ofReal_lt_top

lemma rieszDiskMeasure_potential {x : Euc 2} (hx : x ∈ closedUnitDisk) :
    (∫ y : Euc 2, ‖x - y‖⁻¹ ∂rieszDiskMeasure) = Real.pi / 2 := by
  have h := ofReal_integral_eq_lintegral_ofReal (integrable_rieszDiskMeasure_potential hx)
    (Eventually.of_forall fun y => by positivity)
  rw [lintegral_rieszDiskMeasure_potential hx] at h
  have htoReal := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_ofReal (integral_nonneg fun y => by positivity),
    ENNReal.toReal_ofReal (by positivity)] at htoReal
  exact htoReal

/-! ### Helper 4: Strict uniqueness of `rieszDiskMeasure` minimizing `coulombEnergy2D` -/

lemma mellinK_one_half : mellinK (1 / 2 : ℝ) = 1 := by
  unfold mellinK
  rw [Real.Gamma_one_half_eq, ← Real.sqrt_eq_rpow]
  exact div_self (Real.sqrt_pos.mpr Real.pi_pos).ne'

/-- Positive Mellin representation for `r⁻¹` (`r > 0`):
`r⁻¹ = ∫ t in Set.Ioi 0, t^(-1/2) * exp(-π t r^2)`. -/
lemma inv_eq_mellin_gaussian {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun t : ℝ => t ^ (-(1 / 2 : ℝ)) * Real.exp (-Real.pi * t * r ^ 2)) (Set.Ioi 0) volume ∧
    r⁻¹ = ∫ t in Set.Ioi (0 : ℝ), t ^ (-(1 / 2 : ℝ)) * Real.exp (-Real.pi * t * r ^ 2) := by
  have h := mellin_rpow_pos (q := (1 / 2 : ℝ)) (r := r) (by norm_num) hr
  have hpow : r ^ (-2 * (1 / 2 : ℝ)) = r⁻¹ := by
    rw [show (-2 : ℝ) * (1 / 2 : ℝ) = (-1 : ℝ) by norm_num, Real.rpow_neg_one]
  have hexp : (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) := by norm_num
  rw [hpow, hexp, mellinK_one_half, one_mul] at h
  exact h

/-- For probability measures `ρ₁, ρ₂` on `Euc 2` with `NullSingletonClass ρ₂` and integrable
Coulomb kernel on `ρ₁.prod ρ₂`, the double Coulomb integral equals the Mellin integral of the
double Gaussian integral. -/
lemma double_coulomb_eq_mellin_gaussian
    (ρ₁ ρ₂ : Measure (Euc 2)) [IsProbabilityMeasure ρ₁] [IsProbabilityMeasure ρ₂]
    [NullSingletonClass ρ₂]
    (hint : Integrable (Function.uncurry fun x y : Euc 2 => ‖x - y‖⁻¹) (ρ₁.prod ρ₂)) :
    IntegrableOn
      (fun t : ℝ => t ^ (-(1 / 2 : ℝ)) *
        ∫ x, ∫ y, Real.exp (-Real.pi * t * ‖x - y‖ ^ 2) ∂ρ₂ ∂ρ₁)
      (Set.Ioi (0 : ℝ)) volume ∧
    (∫ x, ∫ y, ‖x - y‖⁻¹ ∂ρ₂ ∂ρ₁) =
      ∫ t in Set.Ioi (0 : ℝ), t ^ (-(1 / 2 : ℝ)) *
        ∫ x, ∫ y, Real.exp (-Real.pi * t * ‖x - y‖ ^ 2) ∂ρ₂ ∂ρ₁ := by
  -- Diagonal has `(ρ₁.prod ρ₂)`-measure 0 since `NullSingletonClass ρ₂`
  have hdiag : (ρ₁.prod ρ₂) (Set.diagonal (Euc 2)) = 0 := by
    rw [Measure.prod_apply isClosed_diagonal.measurableSet]
    have hzero : ∀ x : Euc 2, ρ₂ (Prod.mk x ⁻¹' Set.diagonal (Euc 2)) = 0 := by
      intro x
      have hset : Prod.mk x ⁻¹' Set.diagonal (Euc 2) = {x} := by
        ext y; simp [Set.mem_diagonal_iff, eq_comm]
      rw [hset, measure_singleton]
    simp [hzero]
  -- Tonelli on `lintegral`
  let F : (Euc 2 × Euc 2) × ℝ → ℝ≥0∞ := fun p =>
    ENNReal.ofReal (p.2 ^ (-(1 / 2 : ℝ)) * Real.exp (-Real.pi * p.2 * ‖p.1.1 - p.1.2‖ ^ 2))
  have hF_meas : Measurable F := by
    unfold F
    fun_prop
  have htonelli :
      (∫⁻ p : Euc 2 × Euc 2,
        (∫⁻ t in Set.Ioi (0 : ℝ), F (p, t) ∂volume) ∂(ρ₁.prod ρ₂)) =
      ∫⁻ t in Set.Ioi (0 : ℝ),
        (∫⁻ p : Euc 2 × Euc 2, F (p, t) ∂(ρ₁.prod ρ₂)) ∂volume :=
    lintegral_lintegral_swap hF_meas.aemeasurable
  -- Left side of Tonelli equals `∫⁻ p, ENNReal.ofReal ‖p.1 - p.2‖⁻¹ ∂(ρ₁.prod ρ₂)`
  have hlhs :
      (∫⁻ p : Euc 2 × Euc 2,
        (∫⁻ t in Set.Ioi (0 : ℝ), F (p, t) ∂volume) ∂(ρ₁.prod ρ₂)) =
      ∫⁻ p : Euc 2 × Euc 2, ENNReal.ofReal ‖p.1 - p.2‖⁻¹ ∂(ρ₁.prod ρ₂) := by
    refine lintegral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.mpr hdiag] with p hp
    have hpos : 0 < ‖p.1 - p.2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hp)
    obtain ⟨hmi, hmeq⟩ := inv_eq_mellin_gaussian hpos
    rw [hmeq]
    exact (ofReal_integral_eq_lintegral_ofReal hmi
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => by
        exact mul_nonneg (Real.rpow_nonneg ht.le _) (Real.exp_nonneg _)))).symm
  -- Right side inner integral equals `ENNReal.ofReal (t^(-1/2) * ∬ exp(...) dρ₂ dρ₁)`
  have hrhs_inner : ∀ t ∈ Set.Ioi (0 : ℝ),
      (∫⁻ p : Euc 2 × Euc 2, F (p, t) ∂(ρ₁.prod ρ₂)) =
      ENNReal.ofReal (t ^ (-(1 / 2 : ℝ)) *
        ∫ x, ∫ y, Real.exp (-Real.pi * t * ‖x - y‖ ^ 2) ∂ρ₂ ∂ρ₁) := by
    intro t ht
    have htpos : 0 < t := ht
    have hbdd_int : Integrable (fun p : Euc 2 × Euc 2 =>
        t ^ (-(1 / 2 : ℝ)) * Real.exp (-Real.pi * t * ‖p.1 - p.2‖ ^ 2)) (ρ₁.prod ρ₂) := by
      refine Integrable.of_bound (by fun_prop) (t ^ (-(1 / 2 : ℝ))) (Eventually.of_forall fun p => ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg htpos.le _) (Real.exp_nonneg _))]
      have hexp_le : Real.exp (-Real.pi * t * ‖p.1 - p.2‖ ^ 2) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        have hpos : 0 ≤ Real.pi * t * ‖p.1 - p.2‖ ^ 2 := by positivity
        linarith
      nlinarith [Real.rpow_nonneg htpos.le (-(1 / 2 : ℝ))]
    rw [← ofReal_integral_eq_lintegral_ofReal hbdd_int
      (Eventually.of_forall fun p => mul_nonneg (Real.rpow_nonneg htpos.le _) (Real.exp_nonneg _))]
    congr 1
    rw [integral_prod _ hbdd_int]
    simp_rw [integral_const_mul]
  -- Combine Tonelli with finite integral of `‖p.1 - p.2‖⁻¹`
  have hfin : (∫⁻ t in Set.Ioi (0 : ℝ),
      ENNReal.ofReal (t ^ (-(1 / 2 : ℝ)) *
        ∫ x, ∫ y, Real.exp (-Real.pi * t * ‖x - y‖ ^ 2) ∂ρ₂ ∂ρ₁) ∂volume) =
      ENNReal.ofReal (∫ x, ∫ y, ‖x - y‖⁻¹ ∂ρ₂ ∂ρ₁) := by
    have hint' : Integrable (fun p : Euc 2 × Euc 2 => ‖p.1 - p.2‖⁻¹) (ρ₁.prod ρ₂) := hint
    rw [← setLIntegral_congr_fun measurableSet_Ioi hrhs_inner, ← htonelli, hlhs,
      ← ofReal_integral_eq_lintegral_ofReal hint' (Eventually.of_forall fun p => by positivity),
      integral_prod _ hint']
  have hnonneg_t : ∀ t ∈ Set.Ioi (0 : ℝ),
      0 ≤ t ^ (-(1 / 2 : ℝ)) * ∫ x, ∫ y, Real.exp (-Real.pi * t * ‖x - y‖ ^ 2) ∂ρ₂ ∂ρ₁ := by
    intro t ht
    refine mul_nonneg (Real.rpow_nonneg ht.le _) ?_
    exact integral_nonneg fun x => integral_nonneg fun y => Real.exp_nonneg _
  have hmeas_t : StronglyMeasurable (fun t : ℝ =>
      t ^ (-(1 / 2 : ℝ)) * ∫ x, ∫ y, Real.exp (-Real.pi * t * ‖x - y‖ ^ 2) ∂ρ₂ ∂ρ₁) := by
    refine (measurable_id.pow_const _).stronglyMeasurable.mul ?_
    have hsm1 : StronglyMeasurable (fun p : (ℝ × Euc 2) × Euc 2 =>
        Real.exp (-Real.pi * p.1.1 * ‖p.1.2 - p.2‖ ^ 2)) := by
      fun_prop
    have hsm2 : StronglyMeasurable (fun q : ℝ × Euc 2 =>
        ∫ y, Real.exp (-Real.pi * q.1 * ‖q.2 - y‖ ^ 2) ∂ρ₂) :=
      hsm1.integral_prod_right
    exact hsm2.integral_prod_right
  have hint_t : IntegrableOn
      (fun t : ℝ => t ^ (-(1 / 2 : ℝ)) *
        ∫ x, ∫ y, Real.exp (-Real.pi * t * ‖x - y‖ ^ 2) ∂ρ₂ ∂ρ₁)
      (Set.Ioi (0 : ℝ)) volume := by
    refine ⟨hmeas_t.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have heq : (fun t : ℝ => ‖t ^ (-(1 / 2 : ℝ)) *
        ∫ x, ∫ y, Real.exp (-Real.pi * t * ‖x - y‖ ^ 2) ∂ρ₂ ∂ρ₁‖ₑ) =ᵐ[volume.restrict (Set.Ioi 0)]
        fun t : ℝ => ENNReal.ofReal (t ^ (-(1 / 2 : ℝ)) *
          ∫ x, ∫ y, Real.exp (-Real.pi * t * ‖x - y‖ ^ 2) ∂ρ₂ ∂ρ₁) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [← ofReal_norm, Real.norm_of_nonneg (hnonneg_t t ht)]
    rw [lintegral_congr_ae heq, hfin]
    exact ENNReal.ofReal_lt_top
  refine ⟨hint_t, ?_⟩
  have hof := ofReal_integral_eq_lintegral_ofReal hint_t
    ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall hnonneg_t))
  rw [hfin] at hof
  have htoReal := congrArg ENNReal.toReal hof
  rw [ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioi hnonneg_t),
    ENNReal.toReal_ofReal (integral_nonneg fun x => integral_nonneg fun y => by positivity)] at htoReal
  exact htoReal.symm

/-- Bochner Fourier representation of the signed Gaussian quadratic form for two probability
measures `μ, ν` on `Euc 2` at `t > 0`:
`t * (∬ G_t dμ dμ - ∬ G_t dν dμ - ∬ G_t dμ dν + ∬ G_t dν dν) =
 ∫ ξ : Euc 2, exp(-(π/t) ‖ξ‖^2) * ‖charFun μ ((-2π) • ξ) - charFun ν ((-2π) • ξ)‖^2 dξ`. -/
lemma gaussian_signed_quad_eq_fourier
    (μ ν : Measure (Euc 2)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {t : ℝ} (ht : 0 < t) :
    t * ((∫ x, ∫ y, Real.exp (-Real.pi * t * ‖x - y‖ ^ 2) ∂μ ∂μ) -
         (∫ x, ∫ y, Real.exp (-Real.pi * t * ‖x - y‖ ^ 2) ∂ν ∂μ) -
         (∫ x, ∫ y, Real.exp (-Real.pi * t * ‖x - y‖ ^ 2) ∂μ ∂ν) +
         (∫ x, ∫ y, Real.exp (-Real.pi * t * ‖x - y‖ ^ 2) ∂ν ∂ν)) =
      ∫ ξ : Euc 2,
        Real.exp (-(Real.pi / t) * ‖ξ‖ ^ 2) *
          ‖charFun μ ((-2 * Real.pi) • ξ) - charFun ν ((-2 * Real.pi) • ξ)‖ ^ 2 ∂volume := by
  -- Helper: `t * ∬ exp(-π t ‖x - y‖^2) dρ₂ dρ₁ = ∫ ξ, exp(-(π/t)‖ξ‖^2) * Re(c_ρ₁(ξ) * conj(c_ρ₂(ξ)))`
  have hpair : ∀ (ρ₁ ρ₂ : Measure (Euc 2)) [IsProbabilityMeasure ρ₁] [IsProbabilityMeasure ρ₂],
      ((t * ∫ x, ∫ y, Real.exp (-Real.pi * t * ‖x - y‖ ^ 2) ∂ρ₂ ∂ρ₁ : ℝ) : ℂ) =
        ∫ ξ : Euc 2,
          ((Real.exp (-(Real.pi / t) * ‖ξ‖ ^ 2) : ℝ) : ℂ) *
            (charFun ρ₁ ((-2 * Real.pi) • ξ) * starRingEnd ℂ (charFun ρ₂ ((-2 * Real.pi) • ξ)))
          ∂volume := by
    intro ρ₁ ρ₂ _ _
    have hgauss_int : Integrable (fun ξ : Euc 2 => Real.exp (-(Real.pi / t) * ‖ξ‖ ^ 2)) volume := by
      have h := integrable_gaussian_euc (d := 2) (u := t⁻¹) (inv_pos.mpr ht)
      convert h using 1
      ext ξ; congr 1; ring
    have hprod_int : Integrable (fun p : (Euc 2 × Euc 2) × Euc 2 =>
        Complex.exp (-(Real.pi / t : ℂ) * (‖p.2‖ : ℂ) ^ 2) *
          Complex.exp (-2 * Real.pi * Complex.I * (@inner ℝ _ _ p.2 (p.1.1 - p.1.2) : ℂ)))
        ((ρ₁.prod ρ₂).prod volume) := by
      have hbound_int : Integrable (fun p : (Euc 2 × Euc 2) × Euc 2 =>
          Real.exp (-(Real.pi / t) * ‖p.2‖ ^ 2)) ((ρ₁.prod ρ₂).prod volume) := by
        simpa using (integrable_const (1 : ℝ) (μ := ρ₁.prod ρ₂)).mul_prod hgauss_int
      refine hbound_int.mono' (by fun_prop) (Eventually.of_forall fun p => ?_)
      rw [norm_mul]
      have h1 : ‖Complex.exp (-(Real.pi / t : ℂ) * (‖p.2‖ : ℂ) ^ 2)‖ =
          Real.exp (-(Real.pi / t) * ‖p.2‖ ^ 2) := by
        have : -(Real.pi / t : ℂ) * (‖p.2‖ : ℂ) ^ 2 = ((-(Real.pi / t) * ‖p.2‖ ^ 2 : ℝ) : ℂ) := by
          push_cast; ring
        rw [this, Complex.norm_exp_ofReal]
      have h2 : ‖Complex.exp (-2 * Real.pi * Complex.I * (@inner ℝ _ _ p.2 (p.1.1 - p.1.2) : ℂ))‖ = 1 := by
        have : -2 * Real.pi * Complex.I * (@inner ℝ _ _ p.2 (p.1.1 - p.1.2) : ℂ) =
            (((-2 * Real.pi * @inner ℝ _ _ p.2 (p.1.1 - p.1.2) : ℝ) : ℂ) * Complex.I) := by
          push_cast; ring
        rw [this, Complex.norm_exp_ofReal_mul_I]
      rw [h1, h2, mul_one]
    have hlhs :
        ((t * ∫ x, ∫ y, Real.exp (-Real.pi * t * ‖x - y‖ ^ 2) ∂ρ₂ ∂ρ₁ : ℝ) : ℂ) =
          ∫ p : Euc 2 × Euc 2,
            ((t ^ ((2 : ℝ) / 2) * Real.exp (-Real.pi * t * ‖p.1 - p.2‖ ^ 2) : ℝ) : ℂ)
            ∂(ρ₁.prod ρ₂) := by
      have hbdd : Integrable (fun p : Euc 2 × Euc 2 =>
          Real.exp (-Real.pi * t * ‖p.1 - p.2‖ ^ 2)) (ρ₁.prod ρ₂) := by
        refine Integrable.of_bound (by fun_prop) 1 (Eventually.of_forall fun p => ?_)
        rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff]
        have hpos : 0 ≤ Real.pi * t * ‖p.1 - p.2‖ ^ 2 := by positivity
        linarith
      rw [← integral_prod _ hbdd, ← integral_const_mul]
      have ht1 : t ^ ((2 : ℝ) / 2) = t := by norm_num
      simp_rw [ht1]
      exact (integral_ofReal (f := fun p : Euc 2 × Euc 2 =>
        t * Real.exp (-Real.pi * t * ‖p.1 - p.2‖ ^ 2))).symm
    rw [hlhs]
    have hrepr : (fun p : Euc 2 × Euc 2 =>
        ((t ^ ((2 : ℝ) / 2) * Real.exp (-Real.pi * t * ‖p.1 - p.2‖ ^ 2) : ℝ) : ℂ)) =
        fun p : Euc 2 × Euc 2 =>
          ∫ ξ : Euc 2,
            Complex.exp (-(Real.pi / t : ℂ) * (‖ξ‖ : ℂ) ^ 2) *
              Complex.exp (-2 * Real.pi * Complex.I * (@inner ℝ _ _ ξ (p.1 - p.2) : ℂ)) ∂volume := by
      ext p; exact gaussian_fourier_repr ht p.1 p.2
    rw [hrepr, integral_integral_swap hprod_int]
    congr 1; ext ξ
    have hexp_real : Complex.exp (-(Real.pi / t : ℂ) * (‖ξ‖ : ℂ) ^ 2) =
        ((Real.exp (-(Real.pi / t) * ‖ξ‖ ^ 2) : ℝ) : ℂ) := by
      rw [Complex.ofReal_exp]; congr 1; push_cast; ring
    rw [hexp_real, integral_const_mul]
    congr 1
    have hsplit : (fun p : Euc 2 × Euc 2 =>
        Complex.exp (-2 * Real.pi * Complex.I * (@inner ℝ _ _ ξ (p.1 - p.2) : ℂ))) =
        fun p : Euc 2 × Euc 2 =>
          Complex.exp ((@inner ℝ _ _ p.1 ((-2 * Real.pi) • ξ) : ℂ) * Complex.I) *
          starRingEnd ℂ (Complex.exp ((@inner ℝ _ _ p.2 ((-2 * Real.pi) • ξ) : ℂ) * Complex.I)) := by
      ext ⟨x, y⟩
      rw [← Complex.exp_conj, ← Complex.exp_add]
      congr 1
      simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, inner_sub_right, inner_smul_right,
        real_inner_comm ξ x, real_inner_comm ξ y]
      push_cast; ring
    rw [hsplit]
    have hmul_prod := integral_prod_mul (μ := ρ₁) (ν := ρ₂)
      (f := fun x : Euc 2 => Complex.exp ((@inner ℝ _ _ x ((-2 * Real.pi) • ξ) : ℂ) * Complex.I))
      (g := fun y : Euc 2 => starRingEnd ℂ (Complex.exp ((@inner ℝ _ _ y ((-2 * Real.pi) • ξ) : ℂ) * Complex.I)))
    rw [hmul_prod, charFun_apply, charFun_apply, integral_conj]
  -- Combine the four pairs and extract real part
  have hcomb :
      ((t * ((∫ x, ∫ y, Real.exp (-Real.pi * t * ‖x - y‖ ^ 2) ∂μ ∂μ) -
             (∫ x, ∫ y, Real.exp (-Real.pi * t * ‖x - y‖ ^ 2) ∂ν ∂μ) -
             (∫ x, ∫ y, Real.exp (-Real.pi * t * ‖x - y‖ ^ 2) ∂μ ∂ν) +
             (∫ x, ∫ y, Real.exp (-Real.pi * t * ‖x - y‖ ^ 2) ∂ν ∂ν)) : ℝ) : ℂ) =
        ∫ ξ : Euc 2,
          ((Real.exp (-(Real.pi / t) * ‖ξ‖ ^ 2) *
            ‖charFun μ ((-2 * Real.pi) • ξ) - charFun ν ((-2 * Real.pi) • ξ)‖ ^ 2 : ℝ) : ℂ)
          ∂volume := by
    have hlin :
        ((t * ((∫ x, ∫ y, Real.exp (-Real.pi * t * ‖x - y‖ ^ 2) ∂μ ∂μ) -
               (∫ x, ∫ y, Real.exp (-Real.pi * t * ‖x - y‖ ^ 2) ∂ν ∂μ) -
               (∫ x, ∫ y, Real.exp (-Real.pi * t * ‖x - y‖ ^ 2) ∂μ ∂ν) +
               (∫ x, ∫ y, Real.exp (-Real.pi * t * ‖x - y‖ ^ 2) ∂ν ∂ν)) : ℝ) : ℂ) =
        ((t * ∫ x, ∫ y, Real.exp (-Real.pi * t * ‖x - y‖ ^ 2) ∂μ ∂μ : ℝ) : ℂ) -
        ((t * ∫ x, ∫ y, Real.exp (-Real.pi * t * ‖x - y‖ ^ 2) ∂ν ∂μ : ℝ) : ℂ) -
        ((t * ∫ x, ∫ y, Real.exp (-Real.pi * t * ‖x - y‖ ^ 2) ∂μ ∂ν : ℝ) : ℂ) +
        ((t * ∫ x, ∫ y, Real.exp (-Real.pi * t * ‖x - y‖ ^ 2) ∂ν ∂ν : ℝ) : ℂ) := by
      push_cast; ring
    rw [hlin, hpair μ μ, hpair μ ν, hpair ν μ, hpair ν ν]
    have hgauss_int : Integrable (fun ξ : Euc 2 => Real.exp (-(Real.pi / t) * ‖ξ‖ ^ 2)) volume := by
      have h := integrable_gaussian_euc (d := 2) (u := t⁻¹) (inv_pos.mpr ht)
      convert h using 1; ext ξ; congr 1; ring
    have hint_cf : ∀ (ρ₁ ρ₂ : Measure (Euc 2)) [IsProbabilityMeasure ρ₁] [IsProbabilityMeasure ρ₂],
        Integrable (fun ξ : Euc 2 =>
          ((Real.exp (-(Real.pi / t) * ‖ξ‖ ^ 2) : ℝ) : ℂ) *
            (charFun ρ₁ ((-2 * Real.pi) • ξ) * starRingEnd ℂ (charFun ρ₂ ((-2 * Real.pi) • ξ))))
          volume := by
      intro ρ₁ ρ₂ _ _
      refine hgauss_int.mono' ?_ (Eventually.of_forall fun ξ => ?_)
      · have hcont_g : Continuous (fun ξ : Euc 2 => Real.exp (-(Real.pi / t) * ‖ξ‖ ^ 2)) := by
          fun_prop
        have hcont_s : Continuous (fun ξ : Euc 2 => (-2 * Real.pi) • ξ) :=
          continuous_const_smul (-2 * Real.pi)
        have hcont1 : Continuous (fun ξ : Euc 2 => charFun ρ₁ ((-2 * Real.pi) • ξ)) :=
          (continuous_charFun (μ := ρ₁)).comp hcont_s
        have hcont2 : Continuous (fun ξ : Euc 2 => starRingEnd ℂ (charFun ρ₂ ((-2 * Real.pi) • ξ))) :=
          Complex.continuous_conj.comp ((continuous_charFun (μ := ρ₂)).comp hcont_s)
        exact ((Complex.continuous_ofReal.comp hcont_g).mul (hcont1.mul hcont2)).aestronglyMeasurable
      · rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _),
          RCLike.norm_conj]
        have h1 : ‖charFun ρ₁ ((-2 * Real.pi) • ξ)‖ ≤ 1 := norm_charFun_le_one _
        have h2 : ‖charFun ρ₂ ((-2 * Real.pi) • ξ)‖ ≤ 1 := norm_charFun_le_one _
        have hprod1 : ‖charFun ρ₁ ((-2 * Real.pi) • ξ)‖ * ‖charFun ρ₂ ((-2 * Real.pi) • ξ)‖ ≤ 1 := by
          calc ‖charFun ρ₁ ((-2 * Real.pi) • ξ)‖ * ‖charFun ρ₂ ((-2 * Real.pi) • ξ)‖
              ≤ 1 * 1 := mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
            _ = 1 := one_mul 1
        have hle := mul_le_mul_of_nonneg_left hprod1 (Real.exp_nonneg (-(Real.pi / t) * ‖ξ‖ ^ 2))
        simpa only [mul_one, mul_assoc] using hle
    have h12 : Integrable (fun ξ =>
        ((Real.exp (-(Real.pi / t) * ‖ξ‖ ^ 2) : ℝ) : ℂ) *
          (charFun μ ((-2 * Real.pi) • ξ) * starRingEnd ℂ (charFun μ ((-2 * Real.pi) • ξ))) -
        ((Real.exp (-(Real.pi / t) * ‖ξ‖ ^ 2) : ℝ) : ℂ) *
          (charFun μ ((-2 * Real.pi) • ξ) * starRingEnd ℂ (charFun ν ((-2 * Real.pi) • ξ)))) volume :=
      (hint_cf μ μ).sub (hint_cf μ ν)
    have h123 : Integrable (fun ξ =>
        (((Real.exp (-(Real.pi / t) * ‖ξ‖ ^ 2) : ℝ) : ℂ) *
          (charFun μ ((-2 * Real.pi) • ξ) * starRingEnd ℂ (charFun μ ((-2 * Real.pi) • ξ))) -
        ((Real.exp (-(Real.pi / t) * ‖ξ‖ ^ 2) : ℝ) : ℂ) *
          (charFun μ ((-2 * Real.pi) • ξ) * starRingEnd ℂ (charFun ν ((-2 * Real.pi) • ξ)))) -
        ((Real.exp (-(Real.pi / t) * ‖ξ‖ ^ 2) : ℝ) : ℂ) *
          (charFun ν ((-2 * Real.pi) • ξ) * starRingEnd ℂ (charFun μ ((-2 * Real.pi) • ξ)))) volume :=
      h12.sub (hint_cf ν μ)
    rw [← integral_sub (hint_cf μ μ) (hint_cf μ ν),
      ← integral_sub h12 (hint_cf ν μ), ← integral_add h123 (hint_cf ν ν)]
    congr 1; ext ξ
    set a := charFun μ ((-2 * Real.pi) • ξ)
    set b := charFun ν ((-2 * Real.pi) • ξ)
    have hsq : ((‖a - b‖ ^ 2 : ℝ) : ℂ) = (a - b) * starRingEnd ℂ (a - b) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    rw [Complex.ofReal_mul, hsq, map_sub]
    ring
  have hof := integral_ofReal (𝕜 := ℂ) (μ := volume) (f := fun ξ : Euc 2 =>
    Real.exp (-(Real.pi / t) * ‖ξ‖ ^ 2) *
      ‖charFun μ ((-2 * Real.pi) • ξ) - charFun ν ((-2 * Real.pi) • ξ)‖ ^ 2)
  exact Complex.ofReal_injective (hcomb.trans hof)

/-- Cross Coulomb integrability and exact value `π / 2` between any probability measure `μ`
supported on `closedUnitDisk` and `rieszDiskMeasure`. -/
lemma cross_coulomb_integrable_and_eq
    (μ : Measure (Euc 2)) [IsProbabilityMeasure μ] (hsupp : μ closedUnitDiskᶜ = 0) :
    Integrable (Function.uncurry fun x y : Euc 2 => ‖x - y‖⁻¹) (μ.prod rieszDiskMeasure) ∧
    (∫ x, ∫ y, ‖x - y‖⁻¹ ∂rieszDiskMeasure ∂μ) = Real.pi / 2 := by
  have hlint : (∫⁻ p : Euc 2 × Euc 2, ENNReal.ofReal ‖p.1 - p.2‖⁻¹ ∂(μ.prod rieszDiskMeasure)) =
      ENNReal.ofReal (Real.pi / 2) := by
    rw [lintegral_prod _ (by fun_prop)]
    have hae : (fun x : Euc 2 => ∫⁻ y : Euc 2, ENNReal.ofReal ‖x - y‖⁻¹ ∂rieszDiskMeasure) =ᵐ[μ]
        fun _ => ENNReal.ofReal (Real.pi / 2) := by
      filter_upwards [compl_mem_ae_iff.mpr hsupp] with x hx
      exact lintegral_rieszDiskMeasure_potential (by simpa using hx)
    rw [lintegral_congr_ae hae, lintegral_const, measure_univ, mul_one]
  have hint' : Integrable (fun p : Euc 2 × Euc 2 => ‖p.1 - p.2‖⁻¹) (μ.prod rieszDiskMeasure) := by
    refine ⟨(by fun_prop : Measurable fun p : Euc 2 × Euc 2 => ‖p.1 - p.2‖⁻¹).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have heq : (fun p : Euc 2 × Euc 2 => ‖‖p.1 - p.2‖⁻¹‖ₑ) =
        fun p : Euc 2 × Euc 2 => ENNReal.ofReal ‖p.1 - p.2‖⁻¹ := by
      ext p; rw [← ofReal_norm, Real.norm_of_nonneg (by positivity)]
    rw [heq, hlint]
    exact ENNReal.ofReal_lt_top
  refine ⟨hint', ?_⟩
  have hof := ofReal_integral_eq_lintegral_ofReal hint' (Eventually.of_forall fun p => by positivity)
  rw [hlint, integral_prod _ hint'] at hof
  have htoReal := congrArg ENNReal.toReal hof
  rw [ENNReal.toReal_ofReal (integral_nonneg fun x => integral_nonneg fun y => by positivity),
    ENNReal.toReal_ofReal (by positivity)] at htoReal
  exact htoReal

/-- Strict uniqueness of M. Riesz's equilibrium measure `rieszDiskMeasure` minimizing
`coulombEnergy2D` among finite-energy atomless probability measures supported on `closedUnitDisk`. -/
lemma rieszDiskMeasure_coulomb_unique
    (μ : Measure (Euc 2)) (hprob : IsProbabilityMeasure μ) (hnull : NullSingletonClass μ)
    (hsupp : μ closedUnitDiskᶜ = 0)
    (hint : Integrable (Function.uncurry fun x y : Euc 2 => ‖x - y‖⁻¹) (μ.prod μ)) :
    Real.pi / 2 ≤ coulombEnergy2D μ ∧
      (coulombEnergy2D μ = Real.pi / 2 ↔ μ = rieszDiskMeasure) := by
  have : IsProbabilityMeasure μ := hprob
  have : NullSingletonClass μ := hnull
  obtain ⟨hint_μν, heq_μν⟩ := cross_coulomb_integrable_and_eq μ hsupp
  obtain ⟨hint_νν, heq_νν⟩ := cross_coulomb_integrable_and_eq rieszDiskMeasure rieszDiskMeasure_compl
  have hint_νμ : Integrable (Function.uncurry fun x y : Euc 2 => ‖x - y‖⁻¹) (rieszDiskMeasure.prod μ) := by
    have hmp : Measure.map Prod.swap (rieszDiskMeasure.prod μ) = μ.prod rieszDiskMeasure :=
      Measure.prod_swap
    have hint_map : Integrable (Function.uncurry fun x y : Euc 2 => ‖x - y‖⁻¹)
        (Measure.map Prod.swap (rieszDiskMeasure.prod μ)) := by
      rwa [hmp]
    have h1 := (integrable_map_measure hint_map.aestronglyMeasurable
      measurable_swap.aemeasurable).mp hint_map
    convert h1 using 1
    ext ⟨x, y⟩; simp [Function.uncurry, norm_sub_rev]
  have heq_νμ : (∫ x, ∫ y, ‖x - y‖⁻¹ ∂μ ∂rieszDiskMeasure) = Real.pi / 2 := by
    have hint_νμ' : Integrable (fun p : Euc 2 × Euc 2 => ‖p.1 - p.2‖⁻¹) (rieszDiskMeasure.prod μ) :=
      hint_νμ
    have hint_μν' : Integrable (fun p : Euc 2 × Euc 2 => ‖p.1 - p.2‖⁻¹) (μ.prod rieszDiskMeasure) :=
      hint_μν
    rw [← integral_prod _ hint_νμ']
    have h1 : (∫ p : Euc 2 × Euc 2, ‖p.1 - p.2‖⁻¹ ∂(rieszDiskMeasure.prod μ)) =
        ∫ p : Euc 2 × Euc 2, ‖p.1 - p.2‖⁻¹ ∂(μ.prod rieszDiskMeasure) := by
      rw [← Measure.prod_swap, integral_map measurable_swap.aemeasurable
        (by fun_prop : Measurable (fun p : Euc 2 × Euc 2 => ‖p.1 - p.2‖⁻¹)).aestronglyMeasurable]
      congr 1; ext ⟨x, y⟩; simp [norm_sub_rev]
    rw [h1, integral_prod _ hint_μν', heq_μν]
  obtain ⟨hm_μμ, hmeq_μμ⟩ := double_coulomb_eq_mellin_gaussian μ μ hint
  obtain ⟨hm_μν, hmeq_μν⟩ := double_coulomb_eq_mellin_gaussian μ rieszDiskMeasure hint_μν
  obtain ⟨hm_νμ, hmeq_νμ⟩ := double_coulomb_eq_mellin_gaussian rieszDiskMeasure μ hint_νμ
  obtain ⟨hm_νν, hmeq_νν⟩ := double_coulomb_eq_mellin_gaussian rieszDiskMeasure rieszDiskMeasure hint_νν
  let Q : ℝ → ℝ := fun t =>
    (∫ x, ∫ y, Real.exp (-Real.pi * t * ‖x - y‖ ^ 2) ∂μ ∂μ) -
    (∫ x, ∫ y, Real.exp (-Real.pi * t * ‖x - y‖ ^ 2) ∂rieszDiskMeasure ∂μ) -
    (∫ x, ∫ y, Real.exp (-Real.pi * t * ‖x - y‖ ^ 2) ∂μ ∂rieszDiskMeasure) +
    (∫ x, ∫ y, Real.exp (-Real.pi * t * ‖x - y‖ ^ 2) ∂rieszDiskMeasure ∂rieszDiskMeasure)
  have hQ_nonneg : ∀ t : ℝ, 0 < t → 0 ≤ Q t := by
    intro t ht
    have hfq := gaussian_signed_quad_eq_fourier μ rieszDiskMeasure ht
    have hrhs_nonneg : 0 ≤ t * Q t := by
      dsimp only [Q]
      rw [hfq]
      exact integral_nonneg fun ξ => mul_nonneg (Real.exp_nonneg _) (sq_nonneg _)
    exact nonneg_of_mul_nonneg_right hrhs_nonneg ht
  have hQ_int : IntegrableOn (fun t : ℝ => t ^ (-(1 / 2 : ℝ)) * Q t) (Set.Ioi (0 : ℝ)) volume := by
    have hcomb := ((hm_μμ.sub hm_μν).sub hm_νμ).add hm_νν
    refine hcomb.congr_fun (fun t _ => ?_) measurableSet_Ioi
    dsimp [Q]; ring
  have hdiff_eq : coulombEnergy2D μ - Real.pi / 2 =
      ∫ t in Set.Ioi (0 : ℝ), t ^ (-(1 / 2 : ℝ)) * Q t := by
    have h1 : coulombEnergy2D μ - Real.pi / 2 =
        (∫ x, ∫ y, ‖x - y‖⁻¹ ∂μ ∂μ) - (∫ x, ∫ y, ‖x - y‖⁻¹ ∂rieszDiskMeasure ∂μ) -
        (∫ x, ∫ y, ‖x - y‖⁻¹ ∂μ ∂rieszDiskMeasure) +
        (∫ x, ∫ y, ‖x - y‖⁻¹ ∂rieszDiskMeasure ∂rieszDiskMeasure) := by
      unfold coulombEnergy2D
      rw [heq_μν, heq_νμ, heq_νν]; ring
    rw [h1, hmeq_μμ, hmeq_μν, hmeq_νμ, hmeq_νν]
    have h12 : IntegrableOn (fun t : ℝ =>
        t ^ (-(1 / 2 : ℝ)) * (∫ x, ∫ y, Real.exp (-Real.pi * t * ‖x - y‖ ^ 2) ∂μ ∂μ) -
        t ^ (-(1 / 2 : ℝ)) * (∫ x, ∫ y, Real.exp (-Real.pi * t * ‖x - y‖ ^ 2) ∂rieszDiskMeasure ∂μ))
        (Set.Ioi (0 : ℝ)) volume := hm_μμ.sub hm_μν
    have h123 : IntegrableOn (fun t : ℝ =>
        (t ^ (-(1 / 2 : ℝ)) * (∫ x, ∫ y, Real.exp (-Real.pi * t * ‖x - y‖ ^ 2) ∂μ ∂μ) -
        t ^ (-(1 / 2 : ℝ)) * (∫ x, ∫ y, Real.exp (-Real.pi * t * ‖x - y‖ ^ 2) ∂rieszDiskMeasure ∂μ)) -
        t ^ (-(1 / 2 : ℝ)) * (∫ x, ∫ y, Real.exp (-Real.pi * t * ‖x - y‖ ^ 2) ∂μ ∂rieszDiskMeasure))
        (Set.Ioi (0 : ℝ)) volume := h12.sub hm_νμ
    rw [← integral_sub hm_μμ hm_μν, ← integral_sub h12 hm_νμ, ← integral_add h123 hm_νν]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    dsimp only [Q]; ring
  have hge : Real.pi / 2 ≤ coulombEnergy2D μ := by
    have hnonneg : 0 ≤ coulombEnergy2D μ - Real.pi / 2 := by
      rw [hdiff_eq]
      exact setIntegral_nonneg measurableSet_Ioi fun t ht =>
        mul_nonneg (Real.rpow_nonneg ht.le _) (hQ_nonneg t ht)
    linarith
  refine ⟨hge, ?_⟩
  constructor
  · intro heq
    have hzero : ∫ t in Set.Ioi (0 : ℝ), t ^ (-(1 / 2 : ℝ)) * Q t = 0 := by
      rw [← hdiff_eq, heq, sub_self]
    have hae_zero : (fun t : ℝ => t ^ (-(1 / 2 : ℝ)) * Q t) =ᵐ[volume.restrict (Set.Ioi 0)] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae
        ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht =>
          mul_nonneg (Real.rpow_nonneg ht.le _) (hQ_nonneg t ht)))
        hQ_int).mp hzero
    -- Pick one `t₀ > 0` where `Q t₀ = 0`
    have hpos_meas : (volume.restrict (Set.Ioi (0 : ℝ))) Set.univ ≠ 0 := by
      simp [Real.volume_Ioi]
    have hexists : ∃ t₀ ∈ Set.Ioi (0 : ℝ), t₀ ^ (-(1 / 2 : ℝ)) * Q t₀ = 0 := by
      have hae_both : ∀ᵐ t ∂(volume.restrict (Set.Ioi (0 : ℝ))),
          t ∈ Set.Ioi (0 : ℝ) ∧ t ^ (-(1 / 2 : ℝ)) * Q t = 0 :=
        (ae_restrict_mem measurableSet_Ioi).and hae_zero
      have hne : Filter.NeBot (ae (volume.restrict (Set.Ioi (0 : ℝ)))) :=
        MeasureTheory.ae_neBot.mpr (by
          intro h0
          exact hpos_meas (by simp [h0]))
      exact hae_both.exists
    obtain ⟨t₀, ht₀, hQt₀_mul⟩ := hexists
    have ht₀_pos : 0 < t₀ := ht₀
    have hQt₀ : Q t₀ = 0 := by
      rcases mul_eq_zero.mp hQt₀_mul with hpow | hq
      · exact False.elim ((Real.rpow_pos_of_pos ht₀_pos _).ne' hpow)
      · exact hq
    have hf_zero : ∫ ξ : Euc 2,
        Real.exp (-(Real.pi / t₀) * ‖ξ‖ ^ 2) *
          ‖charFun μ ((-2 * Real.pi) • ξ) - charFun rieszDiskMeasure ((-2 * Real.pi) • ξ)‖ ^ 2
        ∂volume = 0 := by
      rw [← gaussian_signed_quad_eq_fourier μ rieszDiskMeasure ht₀_pos]
      change t₀ * Q t₀ = 0
      rw [hQt₀, mul_zero]
    have hcont_s : Continuous (fun ξ : Euc 2 => (-2 * Real.pi) • ξ) :=
      continuous_const_smul (-2 * Real.pi)
    have hf_cont : Continuous (fun ξ : Euc 2 =>
        Real.exp (-(Real.pi / t₀) * ‖ξ‖ ^ 2) *
          ‖charFun μ ((-2 * Real.pi) • ξ) - charFun rieszDiskMeasure ((-2 * Real.pi) • ξ)‖ ^ 2) := by
      have hcont_g : Continuous (fun ξ : Euc 2 => Real.exp (-(Real.pi / t₀) * ‖ξ‖ ^ 2)) := by
        fun_prop
      have hcont1 : Continuous (fun ξ : Euc 2 => charFun μ ((-2 * Real.pi) • ξ)) :=
        (continuous_charFun (μ := μ)).comp hcont_s
      have hcont2 : Continuous (fun ξ : Euc 2 => charFun rieszDiskMeasure ((-2 * Real.pi) • ξ)) :=
        (continuous_charFun (μ := rieszDiskMeasure)).comp hcont_s
      exact hcont_g.mul (((hcont1.sub hcont2).norm).pow 2)
    have hf_int : Integrable (fun ξ : Euc 2 =>
        Real.exp (-(Real.pi / t₀) * ‖ξ‖ ^ 2) *
          ‖charFun μ ((-2 * Real.pi) • ξ) - charFun rieszDiskMeasure ((-2 * Real.pi) • ξ)‖ ^ 2)
        volume := by
      have hgauss : Integrable (fun ξ : Euc 2 => Real.exp (-(Real.pi / t₀) * ‖ξ‖ ^ 2)) volume := by
        have h := integrable_gaussian_euc (d := 2) (u := t₀⁻¹) (inv_pos.mpr ht₀_pos)
        convert h using 1; ext ξ; congr 1; ring
      refine (hgauss.const_mul 4).mono' hf_cont.aestronglyMeasurable (Eventually.of_forall fun ξ => ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (sq_nonneg _))]
      have hnorm : ‖charFun μ ((-2 * Real.pi) • ξ) - charFun rieszDiskMeasure ((-2 * Real.pi) • ξ)‖ ≤ 2 := by
        calc ‖charFun μ ((-2 * Real.pi) • ξ) - charFun rieszDiskMeasure ((-2 * Real.pi) • ξ)‖
            ≤ ‖charFun μ ((-2 * Real.pi) • ξ)‖ + ‖charFun rieszDiskMeasure ((-2 * Real.pi) • ξ)‖ :=
              norm_sub_le _ _
          _ ≤ 1 + 1 := add_le_add (norm_charFun_le_one _) (norm_charFun_le_one _)
          _ = 2 := by norm_num
      have hsq : ‖charFun μ ((-2 * Real.pi) • ξ) - charFun rieszDiskMeasure ((-2 * Real.pi) • ξ)‖ ^ 2 ≤ 4 := by
        nlinarith [norm_nonneg (charFun μ ((-2 * Real.pi) • ξ) - charFun rieszDiskMeasure ((-2 * Real.pi) • ξ))]
      nlinarith [Real.exp_nonneg (-(Real.pi / t₀) * ‖ξ‖ ^ 2)]
    have hf_ae : (fun ξ : Euc 2 =>
        Real.exp (-(Real.pi / t₀) * ‖ξ‖ ^ 2) *
          ‖charFun μ ((-2 * Real.pi) • ξ) - charFun rieszDiskMeasure ((-2 * Real.pi) • ξ)‖ ^ 2) =ᵐ[volume] 0 :=
      (integral_eq_zero_iff_of_nonneg
        (fun ξ => mul_nonneg (Real.exp_nonneg _) (sq_nonneg _)) hf_int).mp hf_zero
    have hf_all : ∀ ξ : Euc 2,
        Real.exp (-(Real.pi / t₀) * ‖ξ‖ ^ 2) *
          ‖charFun μ ((-2 * Real.pi) • ξ) - charFun rieszDiskMeasure ((-2 * Real.pi) • ξ)‖ ^ 2 = 0 :=
      fun ξ => congrFun (Measure.eq_of_ae_eq hf_ae hf_cont continuous_const) ξ
    refine Measure.ext_of_charFun (funext fun v => ?_)
    have hξ := hf_all ((-(2 * Real.pi)⁻¹) • v)
    have hscaled : (-2 * Real.pi) • ((-(2 * Real.pi)⁻¹) • v) = v := by
      rw [smul_smul]
      have hcoef : (-2 * Real.pi) * -(2 * Real.pi)⁻¹ = 1 := by
        have hpi : 2 * Real.pi ≠ 0 := by positivity
        field_simp [hpi]
      rw [hcoef, one_smul]
    rw [hscaled] at hξ
    rcases mul_eq_zero.mp hξ with hexp | hnorm_sq
    · exact False.elim ((Real.exp_pos _).ne' hexp)
    · have hnorm0 : ‖charFun μ v - charFun rieszDiskMeasure v‖ = 0 := sq_eq_zero_iff.mp hnorm_sq
      exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
  · rintro rfl
    exact heq_νν

end SphericalCrystallization
