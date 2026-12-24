-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SphericalCrystallization.Sphere.Defs
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Volume preserving charts: transport, integrals, volumes of small balls -/

public section

namespace SphericalCrystallization

open scoped Topology ENNReal
open MeasureTheory Filter

variable {d m : ℕ} {S : Set (Euc m)} {μ : Measure (Euc m)}

/-- An isometry that preserves `S` and `μ` takes charts to charts. -/
theorem IsVolChart.comp_isometry {x : Euc m} {a η : ℝ} {ψ : Euc d → Euc m}
    (hψ : IsVolChart S μ x a η ψ) (T : Euc m ≃ᵢ Euc m) (hS : T '' S = S) (hμ : Measure.map T μ = μ) :
    IsVolChart S μ (T x) a η (fun w => T (ψ w)) := by
  have hT : ∀ y ∈ S, T y ∈ S := fun y hy => hS ▸ ⟨y, hy, rfl⟩
  have hnorm : ∀ y y' : Euc m, ‖T y - T y'‖ = ‖y - y'‖ := fun y y' => by
    rw [← dist_eq_norm, ← dist_eq_norm, T.isometry.dist_eq]
  have himg : ∀ E : Set (Euc d), (fun w => T (ψ w)) '' E = T '' (ψ '' E) := fun E =>
    (Set.image_image T ψ E).symm
  refine ⟨by rw [hψ.map_zero], fun w hw => hT _ (hψ.mem w hw), fun E hE hEm => ?_, fun w hw w' hw' => ?_,
    fun w hw w' hw' => ?_, fun y hy hyx => ?_, fun U hU hUo => ?_⟩
  · rw [himg, ← hψ.vol E hE hEm]
    have h1 := MeasurableEquiv.map_apply (μ := μ) T.toHomeomorph.toMeasurableEquiv (T '' (ψ '' E))
    have h2 : (T.toHomeomorph.toMeasurableEquiv : Euc m → Euc m) = T := rfl
    rw [h2, hμ, Set.preimage_image_eq _ T.injective] at h1
    exact h1
  · rw [hnorm]; exact hψ.lower w hw w' hw'
  · rw [hnorm]; exact hψ.upper w hw w' hw'
  · rw [← hS] at hy
    obtain ⟨y', hy', rfl⟩ := hy
    rw [hnorm] at hyx
    obtain ⟨w, hw, rfl⟩ := hψ.surj y' hy' hyx
    exact ⟨w, hw, rfl⟩
  · obtain ⟨V, hV, h⟩ := hψ.open_image U hU hUo
    refine ⟨T '' V, T.toHomeomorph.isOpenMap V hV, ?_⟩
    rw [himg, h, Set.image_inter T.injective, hS]

theorem IsVolChart.injOn {x : Euc m} {a η : ℝ} {ψ : Euc d → Euc m} (hψ : IsVolChart S μ x a η ψ)
    (hη : η < 1) : Set.InjOn ψ (Metric.ball 0 a) := by
  intro w hw w' hw' h
  have h1 := hψ.lower w hw w' hw'
  rw [h, sub_self, norm_zero] at h1
  have h2 : ‖w - w'‖ ≤ 0 := by
    by_contra hlt
    nlinarith [mul_pos (sub_pos.mpr hη) (not_le.mp hlt)]
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h2)

theorem IsVolChart.continuousOn {x : Euc m} {a η : ℝ} {ψ : Euc d → Euc m}
    (hψ : IsVolChart S μ x a η ψ) : ContinuousOn ψ (Metric.ball 0 a) := by
  have h : LipschitzOnWith (Real.toNNReal (1 + η)) ψ (Metric.ball 0 a) := by
    refine LipschitzOnWith.of_dist_le_mul fun w hw w' hw' => ?_
    rw [dist_eq_norm, dist_eq_norm]
    refine (hψ.upper w hw w' hw').trans ?_
    gcongr
    exact Real.le_coe_toNNReal _
  exact h.continuousOn

theorem IsVolChart.measurableSet_image {x : Euc m} {a η : ℝ} {ψ : Euc d → Euc m}
    (hψ : IsVolChart S μ x a η ψ) (hη : η < 1) {E : Set (Euc d)} (hE : MeasurableSet E)
    (hEa : E ⊆ Metric.ball 0 a) : MeasurableSet (ψ '' E) := by
  exact hE.image_of_continuousOn_injOn (hψ.continuousOn.mono hEa) ((hψ.injOn hη).mono hEa)

/-- A map that preserves volume and is injective and continuous on `B` changes variables in integrals. -/
theorem setIntegral_image_of_volume_eq {ψ : Euc d → Euc m} {B : Set (Euc d)} (hB : MeasurableSet B)
    (hinj : Set.InjOn ψ B) (hcont : ContinuousOn ψ B)
    (hvol : ∀ E ⊆ B, MeasurableSet E → μ (ψ '' E) = volume E) (f : Euc m → ℝ) :
    ∫ y in ψ '' B, f y ∂μ = ∫ w in B, f (ψ w) := by
  have hstd : StandardBorelSpace B := hB.standardBorel
  let φ : B → Euc m := B.restrict ψ
  have hφ : MeasurableEmbedding φ :=
    (continuousOn_iff_continuous_restrict.mp hcont).measurable.measurableEmbedding
      (Set.injOn_iff_injective.mp hinj)
  have hmap : Measure.map φ (Measure.comap Subtype.val volume) = μ.restrict (ψ '' B) := by
    refine Measure.ext fun A hA => ?_
    rw [hφ.map_apply, (MeasurableEmbedding.subtype_coe hB).comap_apply, Measure.restrict_apply hA]
    have h1 : (Subtype.val '' (φ ⁻¹' A) : Set (Euc d)) = B ∩ ψ ⁻¹' A := by
      ext w
      constructor
      · rintro ⟨b, hb, rfl⟩; exact ⟨b.2, hb⟩
      · rintro ⟨hw, hA⟩; exact ⟨⟨w, hw⟩, hA, rfl⟩
    have h2 : MeasurableSet (B ∩ ψ ⁻¹' A) := by
      rw [← h1]
      exact (MeasurableEmbedding.subtype_coe hB).measurableSet_image.mpr (hφ.measurable hA)
    rw [h1, ← hvol _ Set.inter_subset_left h2]
    congr 1
    ext y
    constructor
    · rintro ⟨w, ⟨hw, hA⟩, rfl⟩; exact ⟨hA, w, hw, rfl⟩
    · rintro ⟨hA, w, hw, rfl⟩; exact ⟨w, ⟨hw, hA⟩, rfl⟩
  rw [← hmap, hφ.integral_map]
  exact integral_subtype_comap hB fun w => f (ψ w)

/-- Integrals over the image of a chart are integrals over the chart domain. -/
theorem IsVolChart.setIntegral_image {x : Euc m} {a η : ℝ} {ψ : Euc d → Euc m}
    (hψ : IsVolChart S μ x a η ψ) (hη : η < 1) {E : Set (Euc d)} (hE : MeasurableSet E)
    (hEa : E ⊆ Metric.ball 0 a) (f : Euc m → ℝ) :
    ∫ y in ψ '' E, f y ∂μ = ∫ w in E, f (ψ w) := by
  exact setIntegral_image_of_volume_eq hE ((hψ.injOn hη).mono hEa) (hψ.continuousOn.mono hEa)
    (fun F hF hFm => hψ.vol F (hF.trans hEa) hFm) f

/-- Upper bound for the volume of balls. -/
theorem HasVolCharts.exists_measure_ball_le [IsFiniteMeasure μ] (hc : HasVolCharts d S μ) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : Euc m, ∀ r : ℝ, 0 < r →
      (μ (S ∩ Metric.ball z r)).toReal ≤ C * r ^ d := by
  obtain ⟨a, ha, hch⟩ := hc (1 / 2) (by norm_num)
  set ω := (volume (Metric.ball (0 : Euc d) 1)).toReal with hω
  have hω0 : 0 ≤ ω := ENNReal.toReal_nonneg
  set M := (μ Set.univ).toReal with hM
  have hM0 : 0 ≤ M := ENNReal.toReal_nonneg
  refine ⟨ω * 4 ^ d + M / (a / 4) ^ d + 1, by positivity, fun z r hr => ?_⟩
  have hrd : 0 < r ^ d := pow_pos hr d
  rcases lt_or_ge r (a / 4) with h | h
  · rcases (S ∩ Metric.ball z r).eq_empty_or_nonempty with h0 | ⟨x₀, hx₀, hx₀z⟩
    · rw [h0, measure_empty, ENNReal.toReal_zero]; positivity
    obtain ⟨ψ, hψ⟩ := hch x₀ hx₀
    have hsub : S ∩ Metric.ball z r ⊆ ψ '' Metric.ball 0 (4 * r) := by
      rintro y ⟨hy, hyz⟩
      have h1 : ‖y - x₀‖ < 2 * r := by
        rw [← dist_eq_norm]
        rw [Metric.mem_ball] at hyz hx₀z
        linarith [dist_triangle_right y x₀ z]
      obtain ⟨w, hw, rfl⟩ := hψ.surj y hy (by linarith)
      have h2 := hψ.lower w hw 0 (Metric.mem_ball_self ha)
      rw [hψ.map_zero, sub_zero] at h2
      exact ⟨w, mem_ball_zero_iff.mpr (by linarith), rfl⟩
    have h3 : (μ (S ∩ Metric.ball z r)).toReal ≤ (4 * r) ^ d * ω := by
      refine (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)).trans ?_
      rw [hψ.vol _ (Metric.ball_subset_ball (by linarith)) measurableSet_ball,
        Measure.addHaar_ball_of_pos _ _ (by linarith), ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (by positivity), finrank_euclideanSpace_fin]
    refine h3.trans ?_
    rw [mul_pow]
    nlinarith [mul_nonneg (div_nonneg hM0 (by positivity : 0 ≤ (a / 4) ^ d)) hrd.le]
  · have h1 : (μ (S ∩ Metric.ball z r)).toReal ≤ M :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Set.subset_univ _))
    have h2 : M ≤ M / (a / 4) ^ d * r ^ d := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      gcongr
    refine h1.trans (h2.trans ?_)
    gcongr
    have h3 : 0 ≤ ω * 4 ^ d := by positivity
    linarith

/-- Lower bound for the volume of small balls around points of `S`. -/
theorem HasVolCharts.exists_le_measure_ball [IsFiniteMeasure μ] (hc : HasVolCharts d S μ) :
    ∃ c r₀ : ℝ, 0 < c ∧ 0 < r₀ ∧ ∀ x ∈ S, ∀ r : ℝ, 0 < r → r ≤ r₀ →
      c * r ^ d ≤ (μ (S ∩ Metric.ball x r)).toReal := by
  obtain ⟨a, ha, hch⟩ := hc (1 / 2) (by norm_num)
  have hω : 0 < (volume (Metric.ball (0 : Euc d) 1)).toReal :=
    ENNReal.toReal_pos (Metric.measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne
  refine ⟨(volume (Metric.ball (0 : Euc d) 1)).toReal / 2 ^ d, a, by positivity, ha,
    fun x hx r hr hra => ?_⟩
  obtain ⟨ψ, hψ⟩ := hch x hx
  have hball : Metric.ball (0 : Euc d) (r / 2) ⊆ Metric.ball 0 a := Metric.ball_subset_ball (by linarith)
  have hsub : ψ '' Metric.ball 0 (r / 2) ⊆ S ∩ Metric.ball x r := by
    rintro _ ⟨w, hw, rfl⟩
    have h2 := hψ.upper w (hball hw) 0 (Metric.mem_ball_self ha)
    rw [hψ.map_zero, sub_zero] at h2
    have h3 := mem_ball_zero_iff.mp hw
    exact ⟨hψ.mem w (hball hw), by rw [Metric.mem_ball, dist_eq_norm]; linarith⟩
  refine le_trans ?_ (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub))
  have hb := Measure.addHaar_ball_of_pos (volume : Measure (Euc d)) 0 (half_pos hr)
  rw [hψ.vol _ hball measurableSet_ball, hb, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), finrank_euclideanSpace_fin, div_pow]
  exact le_of_eq (by ring)

end SphericalCrystallization
