-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SphericalCrystallization.Manifold.Defs
public import SphericalCrystallization.Manifold.Density
public import SphericalCrystallization.Sphere.Defs
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.LinearAlgebra.Transvection.Basic
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Geometry.Euclidean.Volume.Measure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-! # Volume preserving charts of a submanifold -/

public section

namespace SphericalCrystallization

open scoped Topology ENNReal ContDiff
open MeasureTheory Filter

/-- The point of the line through `u` in the direction `e` with coordinate `s`. -/
private noncomputable def linePoint {d : ℕ} (e u : Euc d) (s : ℝ) : Euc d :=
  u + (s - @inner ℝ _ _ e u) • e

/-- The integral of `J - 1` along the line through `u` in the direction `e`, from the hyperplane orthogonal
to `e` to the point `u`. -/
private noncomputable def lineHeight {d : ℕ} (e : Euc d) (J : Euc d → ℝ) (u : Euc d) : ℝ :=
  ∫ s in (0 : ℝ)..(@inner ℝ _ _ e u), (J (linePoint e u s) - 1)

private theorem abs_inner_le {d : ℕ} {e : Euc d} (he : ‖e‖ = 1) (u : Euc d) :
    |@inner ℝ _ _ e u| ≤ ‖u‖ := by
  have := abs_real_inner_le_norm e u
  rwa [he, one_mul] at this

private theorem norm_linePoint_le {d : ℕ} {e : Euc d} (he : ‖e‖ = 1) (u : Euc d) (s : ℝ) :
    ‖linePoint e u s‖ ≤ 2 * ‖u‖ + |s| := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, he, mul_one, Real.norm_eq_abs]
  have h1 := abs_sub s (@inner ℝ _ _ e u)
  have h2 := abs_inner_le he u
  linarith

private theorem norm_linePoint_sub_le {d : ℕ} {e : Euc d} (he : ‖e‖ = 1) (u w : Euc d) (s : ℝ) :
    ‖linePoint e u s - linePoint e w s‖ ≤ 2 * ‖u - w‖ := by
  have h1 : linePoint e u s - linePoint e w s = (u - w) - (@inner ℝ _ _ e (u - w)) • e := by
    rw [linePoint, linePoint, inner_sub_right]; module
  rw [h1]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, he, mul_one, Real.norm_eq_abs]
  linarith [abs_inner_le he (u - w)]

private theorem continuous_linePoint {d : ℕ} (e u : Euc d) : Continuous (linePoint e u) := by
  unfold linePoint; fun_prop

section

variable {d : ℕ} {e : Euc d} {C ρ η a : ℝ} {J : Euc d → ℝ}

private theorem linePoint_mem (he : ‖e‖ = 1) (haρ : 8 * a ≤ ρ) (ha : 0 < a) {u : Euc d}
    (hu : u ∈ Metric.ball (0 : Euc d) (2 * a)) {s : ℝ} (hs : |s| ≤ 2 * a) :
    linePoint e u s ∈ Metric.ball (0 : Euc d) ρ ∧ ‖linePoint e u s‖ ≤ 6 * a := by
  have h1 := norm_linePoint_le he u s
  have h2 := mem_ball_zero_iff.mp hu
  exact ⟨mem_ball_zero_iff.mpr (by linarith), by linarith⟩

private theorem intervalIntegrable_line (he : ‖e‖ = 1) (haρ : 8 * a ≤ ρ) (ha : 0 < a)
    (hJc : ContinuousOn J (Metric.ball 0 ρ)) {u : Euc d} (hu : u ∈ Metric.ball (0 : Euc d) (2 * a))
    {s t : ℝ} (hs : |s| ≤ 2 * a) (ht : |t| ≤ 2 * a) :
    IntervalIntegrable (fun s => J (linePoint e u s) - 1) volume s t := by
  refine ContinuousOn.intervalIntegrable ?_
  refine (hJc.comp (continuous_linePoint e u).continuousOn fun z hz => ?_).sub continuousOn_const
  refine (linePoint_mem he haρ ha hu ?_).1
  rw [Set.mem_uIcc] at hz
  rw [abs_le] at hs ht ⊢
  rcases hz with hz | hz <;> constructor <;> linarith [hz.1, hz.2]

private theorem abs_le_of_mem_uIoc {s t z b : ℝ} (hs : |s| ≤ b) (ht : |t| ≤ b) (hz : z ∈ Set.uIoc s t) :
    |z| ≤ b := by
  rw [Set.mem_uIoc] at hz
  rw [abs_le] at hs ht ⊢
  rcases hz with hz | hz <;> constructor <;> linarith [hz.1, hz.2]

private theorem abs_lineHeight_sub_le (he : ‖e‖ = 1) (hC : 0 < C) (ha : 0 < a) (ha1 : a ≤ 1)
    (haρ : 8 * a ≤ ρ) (haC : 120 * C * a ≤ η) (hJc : ContinuousOn J (Metric.ball 0 ρ))
    (hJq : ∀ v ∈ Metric.ball (0 : Euc d) ρ, |J v - 1| ≤ C * ‖v‖ ^ 2)
    (hJl : ∀ v ∈ Metric.ball (0 : Euc d) ρ, ∀ w ∈ Metric.ball (0 : Euc d) ρ, |J v - J w| ≤ C * ‖v - w‖)
    {u w : Euc d} (hu : u ∈ Metric.ball (0 : Euc d) (2 * a)) (hw : w ∈ Metric.ball (0 : Euc d) (2 * a)) :
    |lineHeight e J u - lineHeight e J w| ≤ η / 3 * ‖u - w‖ := by
  set p := @inner ℝ _ _ e u with hp
  set q := @inner ℝ _ _ e w with hq
  have hp2 : |p| ≤ 2 * a := (abs_inner_le he u).trans (mem_ball_zero_iff.mp hu).le
  have hq2 : |q| ≤ 2 * a := (abs_inner_le he w).trans (mem_ball_zero_iff.mp hw).le
  have h02 : |(0 : ℝ)| ≤ 2 * a := by rw [abs_zero]; positivity
  have hsplit : lineHeight e J u - lineHeight e J w =
      (∫ s in q..p, (J (linePoint e u s) - 1)) +
        ∫ s in (0 : ℝ)..q, (J (linePoint e u s) - J (linePoint e w s)) := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_line he haρ ha hJc hu h02 hq2) (intervalIntegrable_line he haρ ha hJc hu hq2 hp2)
    have h2 := intervalIntegral.integral_sub
      (intervalIntegrable_line he haρ ha hJc hu h02 hq2) (intervalIntegrable_line he haρ ha hJc hw h02 hq2)
    have h3 : ∀ s, J (linePoint e u s) - 1 - (J (linePoint e w s) - 1) =
        J (linePoint e u s) - J (linePoint e w s) := fun s => by ring
    simp only [h3] at h2
    rw [h2, lineHeight, lineHeight, ← hp, ← hq, ← h1]
    ring
  have hfirst : |∫ s in q..p, (J (linePoint e u s) - 1)| ≤ C * (6 * a) ^ 2 * ‖u - w‖ := by
    have h1 : ∀ s ∈ Set.uIoc q p, ‖J (linePoint e u s) - 1‖ ≤ C * (6 * a) ^ 2 := fun s hs => by
      have h2 := linePoint_mem he haρ ha hu (abs_le_of_mem_uIoc hq2 hp2 hs)
      refine (hJq _ h2.1).trans ?_
      gcongr
      exact h2.2
    refine (intervalIntegral.norm_integral_le_of_norm_le_const h1).trans ?_
    have h3 : |p - q| ≤ ‖u - w‖ := by
      rw [hp, hq, ← inner_sub_right]; exact abs_inner_le he _
    gcongr
  have hsecond : |∫ s in (0 : ℝ)..q, (J (linePoint e u s) - J (linePoint e w s))| ≤
      C * (2 * ‖u - w‖) * (2 * a) := by
    have h1 : ∀ s ∈ Set.uIoc 0 q, ‖J (linePoint e u s) - J (linePoint e w s)‖ ≤
        C * (2 * ‖u - w‖) := fun s hs => by
      have hs2 := abs_le_of_mem_uIoc h02 hq2 hs
      refine (hJl _ (linePoint_mem he haρ ha hu hs2).1 _ (linePoint_mem he haρ ha hw hs2).1).trans ?_
      gcongr
      exact norm_linePoint_sub_le he u w s
    refine (intervalIntegral.norm_integral_le_of_norm_le_const h1).trans ?_
    rw [sub_zero]
    gcongr
  rw [hsplit]
  refine (abs_add_le _ _).trans ((add_le_add hfirst hsecond).trans ?_)
  have h4 : C * (6 * a) ^ 2 + 4 * C * a ≤ η / 3 := by
    have h5 : C * a * a ≤ C * a * 1 := by gcongr
    nlinarith
  calc _ = (C * (6 * a) ^ 2 + 4 * C * a) * ‖u - w‖ := by ring
    _ ≤ _ := by gcongr

private theorem lineHeight_add_smul (he : ‖e‖ = 1) (u : Euc d) (t : ℝ) : lineHeight e J (u + t • e) =
    ∫ s in (0 : ℝ)..(@inner ℝ _ _ e u + t), (J (linePoint e u s) - 1) := by
  have h1 : @inner ℝ _ _ e (u + t • e) = @inner ℝ _ _ e u + t := by
    rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, he]; ring
  have h2 : ∀ s, linePoint e (u + t • e) s = linePoint e u s := fun s => by
    rw [linePoint, linePoint, h1]; module
  rw [lineHeight, h1]
  simp only [h2]

/-- The derivative of the height in the direction `e` is `J - 1`. -/
private theorem fderiv_lineHeight (he : ‖e‖ = 1) (ha : 0 < a) (haρ : 8 * a ≤ ρ)
    (hJc : ContinuousOn J (Metric.ball 0 ρ)) {u : Euc d} (hu : u ∈ Metric.ball (0 : Euc d) (2 * a))
    (hd : DifferentiableAt ℝ (lineHeight e J) u) : fderiv ℝ (lineHeight e J) u e = J u - 1 := by
  set p := @inner ℝ _ _ e u with hp
  have hp2 : |p| < 2 * a := (abs_inner_le he u).trans_lt (mem_ball_zero_iff.mp hu)
  have h02 : |(0 : ℝ)| ≤ 2 * a := by rw [abs_zero]; positivity
  have h1 : HasDerivAt (fun t : ℝ => u + t • e) e 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add u
  have h2 : HasDerivAt (fun t : ℝ => lineHeight e J (u + t • e)) (fderiv ℝ (lineHeight e J) u e) 0 := by
    have h2' : HasFDerivAt (lineHeight e J) (fderiv ℝ (lineHeight e J) u) (u + (0 : ℝ) • e) := by
      rw [zero_smul, add_zero]; exact hd.hasFDerivAt
    exact h2'.comp_hasDerivAt (0 : ℝ) h1
  have hopen : IsOpen {s : ℝ | |s| < 2 * a} := isOpen_lt continuous_abs continuous_const
  have hcont : ContinuousOn (fun s => J (linePoint e u s) - 1) {s : ℝ | |s| < 2 * a} :=
    (hJc.comp (continuous_linePoint e u).continuousOn fun s hs =>
      (linePoint_mem he haρ ha hu (le_of_lt hs)).1).sub continuousOn_const
  have h3 : HasDerivAt (fun z => ∫ s in (0 : ℝ)..z, (J (linePoint e u s) - 1))
      (J (linePoint e u p) - 1) p :=
    intervalIntegral.integral_hasDerivAt_right (intervalIntegrable_line he haρ ha hJc hu h02 hp2.le)
      (hcont.stronglyMeasurableAtFilter hopen p hp2) (hcont.continuousAt (hopen.mem_nhds hp2))
  have h4 : HasDerivAt (fun t : ℝ => lineHeight e J (u + t • e)) (J (linePoint e u p) - 1) 0 := by
    simp only [lineHeight_add_smul he]
    have h5 : HasDerivAt (fun t : ℝ => p + t) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add p
    have h3' : HasDerivAt (fun z => ∫ s in (0 : ℝ)..z, (J (linePoint e u s) - 1))
      (J (linePoint e u p) - 1) (p + 0) := by rwa [add_zero]
    have h7 := h3'.comp (0 : ℝ) h5
    rw [mul_one] at h7
    exact h7
  have h6 : linePoint e u p = u := by rw [linePoint, ← hp, sub_self, zero_smul, add_zero]
  rw [h2.unique h4, h6]

private theorem lintegral_eq_volume_image (he : ‖e‖ = 1) (hC : 0 < C) (ha : 0 < a) (ha1 : a ≤ 1)
    (haρ : 8 * a ≤ ρ) (haC : 120 * C * a ≤ η) (hη1 : η ≤ 1 / 2)
    (hJc : ContinuousOn J (Metric.ball 0 ρ))
    (hJh : ∀ v ∈ Metric.ball (0 : Euc d) ρ, 1 / 2 ≤ J v)
    (hJq : ∀ v ∈ Metric.ball (0 : Euc d) ρ, |J v - 1| ≤ C * ‖v‖ ^ 2)
    (hJl : ∀ v ∈ Metric.ball (0 : Euc d) ρ, ∀ w ∈ Metric.ball (0 : Euc d) ρ, |J v - J w| ≤ C * ‖v - w‖)
    {F : Set (Euc d)} (hF : F ⊆ Metric.ball (0 : Euc d) (2 * a)) (hFm : MeasurableSet F)
    (hinj : Set.InjOn (fun u => u + lineHeight e J u • e) (Metric.ball (0 : Euc d) (2 * a))) :
    ∫⁻ v in F, ENNReal.ofReal (J v) = volume ((fun u => u + lineHeight e J u • e) '' F) := by
  set B : Set (Euc d) := Metric.ball 0 (2 * a) with hB
  set h := lineHeight e J with hh
  set Φ : Euc d → Euc d := fun u => u + h u • e with hΦ
  have hη0 : 0 ≤ η := le_trans (by positivity) haC
  have hhl : LipschitzOnWith (Real.toNNReal (η / 3)) h B := by
    refine LipschitzOnWith.of_dist_le_mul fun u hu w hw => ?_
    rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ (by positivity)]
    exact abs_lineHeight_sub_le he hC ha ha1 haρ haC hJc hJq hJl hu hw
  have hΦl : LipschitzOnWith 2 Φ B := by
    refine LipschitzOnWith.of_dist_le_mul fun u hu w hw => ?_
    rw [dist_eq_norm, dist_eq_norm]
    have h1 : Φ u - Φ w = (u - w) + (h u - h w) • e := by simp only [hΦ]; module
    have h2 : |h u - h w| ≤ η / 3 * ‖u - w‖ :=
      abs_lineHeight_sub_le he hC ha ha1 haρ haC hJc hJq hJl hu hw
    rw [h1]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, he, mul_one, Real.norm_eq_abs]
    have h3 : η / 3 * ‖u - w‖ ≤ 1 * ‖u - w‖ := by gcongr; linarith
    change _ ≤ (2 : ℝ) * _
    linarith
  -- the points where the height is not differentiable
  set N : Set (Euc d) := {u | ¬ (u ∈ B → DifferentiableWithinAt ℝ h B u)} with hN
  have hN0 : volume N = 0 := hhl.ae_differentiableWithinAt_of_mem
  set t := toMeasurable volume N with ht
  have htm : MeasurableSet t := measurableSet_toMeasurable _ _
  have ht0 : volume t = 0 := by rw [ht, measure_toMeasurable, hN0]
  have hdiff : ∀ u ∈ F \ t, DifferentiableAt ℝ h u := fun u hu => by
    have h1 : u ∉ N := fun h2 => hu.2 (subset_toMeasurable _ _ h2)
    rw [hN, Set.mem_ofPred_eq, not_not] at h1
    exact (h1 (hF hu.1)).differentiableAt (Metric.isOpen_ball.mem_nhds (hF hu.1))
  have hmain : ∫⁻ v in F \ t, ENNReal.ofReal (J v) = volume (Φ '' (F \ t)) := by
    have hder : ∀ u ∈ F \ t, HasFDerivWithinAt Φ
        (ContinuousLinearMap.id ℝ (Euc d) + (fderiv ℝ h u).smulRight e) (F \ t) u := fun u hu =>
      ((hasFDerivAt_id u).add ((hdiff u hu).hasFDerivAt.smul_const e)).hasFDerivWithinAt
    rw [← lintegral_abs_det_fderiv_eq_addHaar_image volume (hFm.diff htm) hder
      (hinj.mono (Set.diff_subset.trans hF))]
    refine setLIntegral_congr_fun (hFm.diff htm) fun u hu => ?_
    have h1 : (ContinuousLinearMap.id ℝ (Euc d) + (fderiv ℝ h u).smulRight e).det = J u := by
      have h2 : ((ContinuousLinearMap.id ℝ (Euc d) + (fderiv ℝ h u).smulRight e : Euc d →L[ℝ] Euc d) :
          Euc d →ₗ[ℝ] Euc d) = LinearMap.transvection (fderiv ℝ h u).toLinearMap e := by
        ext1 z; rfl
      rw [ContinuousLinearMap.det, h2, LinearMap.transvection.det]
      change 1 + fderiv ℝ h u e = J u
      rw [fderiv_lineHeight he ha haρ hJc (hF hu.1) (hdiff u hu)]
      ring
    have h3 : 1 / 2 ≤ J u := hJh u (Metric.ball_subset_ball (by linarith) (hF hu.1))
    simp only
    rw [h1, abs_of_pos (by linarith)]
  have himg0 : volume (Φ '' (F ∩ t)) = 0 := by
    have h1 := (hΦl.mono (Set.inter_subset_left.trans hF : F ∩ t ⊆ B)).hausdorffMeasure_image_le
      (d := (d : ℝ)) (Nat.cast_nonneg d)
    have h2 : (volume : Measure (Euc d)) = μHE[d] :=
      (EuclideanSpace.euclideanHausdorffMeasure_eq_volume d).symm
    have h3 : volume (F ∩ t) = 0 := measure_mono_null Set.inter_subset_right ht0
    rw [h2, Measure.euclideanHausdorffMeasure_def, Measure.smul_apply, ENNReal.smul_def, smul_eq_mul, mul_eq_zero] at h3 ⊢
    rcases h3 with h3 | h3
    · exact Or.inl h3
    · right
      rw [h3, mul_zero] at h1
      exact le_antisymm h1 bot_le
  have hF1 : ∫⁻ v in F, ENNReal.ofReal (J v) = ∫⁻ v in F \ t, ENNReal.ofReal (J v) :=
    setLIntegral_congr (diff_null_ae_eq_self ht0).symm
  have hF2 : volume (Φ '' F) = volume (Φ '' (F \ t)) := by
    refine le_antisymm ?_ (measure_mono (Set.image_mono Set.diff_subset))
    have h1 : Φ '' F = Φ '' (F \ t) ∪ Φ '' (F ∩ t) := by rw [← Set.image_union, Set.diff_union_inter]
    rw [h1]
    refine (measure_union_le _ _).trans ?_
    rw [himg0, add_zero]
  rw [hF1, hF2, hmain]

end

/-- A density that is Lipschitz and close to `1` can be removed by a change of the last coordinate: the map
`Φ` is close to the identity and takes the measure with density `J` to Lebesgue measure. -/
theorem exists_flatten_density {d : ℕ} (hd : 1 ≤ d) {C ρ η : ℝ} (hC : 0 < C) (hρ : 0 < ρ) (hη : 0 < η)
    (hη1 : η ≤ 1 / 2) :
    ∃ a : ℝ, 0 < a ∧ 2 * a ≤ ρ ∧ ∀ J : Euc d → ℝ, ContinuousOn J (Metric.ball 0 ρ) →
      (∀ v ∈ Metric.ball (0 : Euc d) ρ, 1 / 2 ≤ J v) →
      (∀ v ∈ Metric.ball (0 : Euc d) ρ, |J v - 1| ≤ C * ‖v‖ ^ 2) →
      (∀ v ∈ Metric.ball (0 : Euc d) ρ, ∀ w ∈ Metric.ball (0 : Euc d) ρ, |J v - J w| ≤ C * ‖v - w‖) →
      ∃ Ψ : Euc d → Euc d, Ψ 0 = 0 ∧
        (∀ w ∈ Metric.ball (0 : Euc d) a, Ψ w ∈ Metric.ball (0 : Euc d) (2 * a)) ∧
        (∀ w ∈ Metric.ball (0 : Euc d) a, ∀ w' ∈ Metric.ball (0 : Euc d) a,
          ‖(Ψ w - Ψ w') - (w - w')‖ ≤ η * ‖w - w'‖) ∧
        (∀ v ∈ Metric.ball (0 : Euc d) (a / 2), ∃ w ∈ Metric.ball (0 : Euc d) a, Ψ w = v) ∧
        (∀ U ⊆ Metric.ball (0 : Euc d) a, IsOpen U → IsOpen (Ψ '' U)) ∧
        ∀ E ⊆ Metric.ball (0 : Euc d) a, MeasurableSet E →
          ∫⁻ v in Ψ '' E, ENNReal.ofReal (J v) = volume E := by
  set e : Euc d := EuclideanSpace.single ⟨0, hd⟩ 1 with he
  have hen : ‖e‖ = 1 := by simp [he]
  set a := min (min 1 (ρ / 8)) (η / (120 * C)) with ha
  have ha0 : 0 < a := by positivity
  have ha1 : a ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have haρ : 8 * a ≤ ρ := by
    have := (min_le_left (min 1 (ρ / 8)) (η / (120 * C))).trans (min_le_right _ _)
    linarith
  have haC : 120 * C * a ≤ η := by
    have h1 : a ≤ η / (120 * C) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  refine ⟨a, ha0, by linarith, fun J hJc hJh hJq hJl => ?_⟩
  -- the height that is added in the direction `e`
  set h : Euc d → ℝ := lineHeight e J with hh
  set B : Set (Euc d) := Metric.ball 0 (2 * a) with hB
  have hBρ : B ⊆ Metric.ball 0 ρ := Metric.ball_subset_ball (by linarith)
  have hh0 : h 0 = 0 := by simp [hh, lineHeight]
  have hhl : ∀ u ∈ B, ∀ w ∈ B, |h u - h w| ≤ η / 3 * ‖u - w‖ := fun u hu w hw =>
    abs_lineHeight_sub_le hen hC ha0 ha1 haρ haC hJc hJq hJl hu hw
  set Φ : Euc d → Euc d := fun u => u + h u • e with hΦ
  have hΦ0 : Φ 0 = 0 := by simp [hΦ, hh0]
  have hΦs : ∀ u ∈ B, ∀ w ∈ B, ‖Φ u - Φ w - (u - w)‖ ≤ η / 3 * ‖u - w‖ := fun u hu w hw => by
    have h1 : Φ u - Φ w - (u - w) = (h u - h w) • e := by simp only [hΦ]; module
    rw [h1, norm_smul, hen, mul_one]
    exact hhl u hu w hw
  have hη3 : 0 ≤ η / 3 := by positivity
  set c : NNReal := Real.toNNReal (η / 3) with hcdef
  have hcc : (c : ℝ) = η / 3 := Real.coe_toNNReal _ hη3
  have happ : ApproximatesLinearOn Φ ((ContinuousLinearEquiv.refl ℝ (Euc d) : Euc d ≃L[ℝ] Euc d) :
      Euc d →L[ℝ] Euc d) B c := fun u hu w hw => by rw [hcc]; exact hΦs u hu w hw
  have hnt : Nontrivial (Euc d) := ⟨⟨e, 0, by rw [← norm_ne_zero_iff, hen]; exact one_ne_zero⟩⟩
  have hN : ‖((ContinuousLinearEquiv.refl ℝ (Euc d)).symm : Euc d →L[ℝ] Euc d)‖₊ = 1 := by
    have h1 : ((ContinuousLinearEquiv.refl ℝ (Euc d)).symm : Euc d →L[ℝ] Euc d) =
      ContinuousLinearMap.id ℝ (Euc d) := rfl
    rw [h1]; exact nnnorm_one
  have hc : Subsingleton (Euc d) ∨ c <
      ‖((ContinuousLinearEquiv.refl ℝ (Euc d)).symm : Euc d →L[ℝ] Euc d)‖₊⁻¹ := by
    right
    rw [hN, inv_one, ← NNReal.coe_lt_coe, hcc, NNReal.coe_one]
    linarith
  set P := happ.toOpenPartialHomeomorph Φ B hc Metric.isOpen_ball with hP
  have hPs : P.source = B := rfl
  have hPc : ∀ u, P u = Φ u := fun u => rfl
  have htar : Metric.ball (0 : Euc d) a ⊆ P.target := by
    have h1 := happ.closedBall_subset_target hc Metric.isOpen_ball (b := 0) (ε := 3 / 2 * a)
      (by positivity) (Metric.closedBall_subset_ball (by linarith))
    rw [hΦ0, hN, inv_one, NNReal.coe_one, hcc] at h1
    refine subset_trans (fun w hw => ?_) h1
    rw [mem_closedBall_zero_iff]
    refine (mem_ball_zero_iff.mp hw).le.trans ?_
    nlinarith
  set Ψ : Euc d → Euc d := ⇑P.symm with hΨ
  have hΨB : ∀ w ∈ Metric.ball (0 : Euc d) a, Ψ w ∈ B := fun w hw => P.map_target (htar hw)
  have hΦΨ : ∀ w ∈ Metric.ball (0 : Euc d) a, Φ (Ψ w) = w := fun w hw => P.right_inv (htar hw)
  have hΨΦ : ∀ u ∈ B, Ψ (Φ u) = u := fun u hu => P.left_inv hu
  have h0B : (0 : Euc d) ∈ B := Metric.mem_ball_self (by positivity)
  refine ⟨Ψ, ?_, hΨB, fun w hw w' hw' => ?_, fun v hv => ?_, fun U hU hUo => ?_, fun E hE hEm => ?_⟩
  · have h1 := hΨΦ 0 h0B
    rwa [hΦ0] at h1
  · have h1 := hΦs (Ψ w) (hΨB w hw) (Ψ w') (hΨB w' hw')
    rw [hΦΨ w hw, hΦΨ w' hw'] at h1
    have h2 : ‖Ψ w - Ψ w'‖ ≤ ‖w - w'‖ + ‖w - w' - (Ψ w - Ψ w')‖ := by
      have := norm_sub_le (w - w') (w - w' - (Ψ w - Ψ w'))
      rwa [sub_sub_cancel] at this
    rw [norm_sub_rev]
    have h3 := norm_nonneg (Ψ w - Ψ w')
    have h4 := norm_nonneg (w - w')
    have h5 : ‖Ψ w - Ψ w'‖ ≤ 2 * ‖w - w'‖ := by nlinarith
    refine h1.trans ?_
    calc η / 3 * ‖Ψ w - Ψ w'‖ ≤ η / 3 * (2 * ‖w - w'‖) := by gcongr
      _ ≤ _ := by nlinarith
  · have hv' := mem_ball_zero_iff.mp hv
    have hvB : v ∈ B := mem_ball_zero_iff.mpr (by linarith)
    refine ⟨Φ v, mem_ball_zero_iff.mpr ?_, hΨΦ v hvB⟩
    have h1 := hΦs v hvB 0 h0B
    rw [hΦ0, sub_zero, sub_zero] at h1
    have h2 := norm_add_le (Φ v - v) v
    rw [sub_add_cancel] at h2
    nlinarith [norm_nonneg v]
  · exact P.symm.isOpen_image_of_subset_source hUo (hU.trans htar)
  · set F := Ψ '' E with hF
    have hFB : F ⊆ B := by rintro _ ⟨w, hw, rfl⟩; exact hΨB w (hE hw)
    have hΦF : Φ '' F = E := by
      rw [hF, Set.image_image]
      ext w
      constructor
      · rintro ⟨w', hw', rfl⟩; simp only; rwa [hΦΨ w' (hE hw')]
      · exact fun hw => ⟨w, hw, hΦΨ w (hE hw)⟩
    have hFm : MeasurableSet F := by
      refine hEm.image_of_continuousOn_injOn (P.continuousOn_symm.mono (hE.trans htar)) ?_
      exact fun w hw w' hw' heq => by
        rw [← hΦΨ w (hE hw), ← hΦΨ w' (hE hw')]
        exact congrArg Φ heq
    rw [← hΦF]
    exact lintegral_eq_volume_image hen hC ha0 ha1 haρ haC hη1 hJc hJh hJq hJl hFB hFm (happ.injOn hc)

/-- A submanifold with a graph system has volume preserving charts. -/
theorem GraphSystem.hasVolCharts {d m : ℕ} (hd : 1 ≤ d) {M : Set (Euc m)} (hM : IsClosed M)
    (𝔾 : GraphSystem d M) : HasVolCharts d M (surfaceMeasure d M) := by
  have hK := 𝔾.K_pos
  have hr := 𝔾.r_pos
  obtain ⟨C, ρ, hC, hρ, hρr, hdens⟩ := 𝔾.exists_density hM
  intro η₁ hη₁
  set η := min η₁ (1 / 2) with hη
  have hη0 : 0 < η := by positivity
  have hη2 : η ≤ 1 / 2 := min_le_right _ _
  set ρ₁ := min ρ (min 1 (η / (4 * 𝔾.K))) with hρ₁
  have hρ₁0 : 0 < ρ₁ := by positivity
  have hρ₁ρ : ρ₁ ≤ ρ := min_le_left _ _
  have hρ₁K : 𝔾.K * ρ₁ ≤ η / 4 := by
    have h1 : ρ₁ ≤ η / (4 * 𝔾.K) := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  obtain ⟨a, ha, haρ, hflat⟩ := exists_flatten_density hd hC hρ₁0 (by positivity : 0 < η / 4)
    (by linarith)
  refine ⟨a, ha, fun x hx => ?_⟩
  obtain ⟨J, hJc, hJh, hJq, hJl, hJv⟩ := hdens x hx
  have hsub : Metric.ball (0 : Euc d) ρ₁ ⊆ Metric.ball 0 ρ := Metric.ball_subset_ball hρ₁ρ
  obtain ⟨Ψ, hΨ0, hΨB, hΨs, hΨsurj, hΨo, hΨv⟩ := hflat J (hJc.mono hsub) (fun v hv => hJh v (hsub hv))
    (fun v hv => hJq v (hsub hv)) (fun v hv w hw => hJl v (hsub hv) w (hsub hw))
  have hball : Metric.ball (0 : Euc d) (2 * a) ⊆ Metric.ball 0 ρ₁ := Metric.ball_subset_ball haρ
  have hballr : Metric.ball (0 : Euc d) (2 * a) ⊆ Metric.ball 0 𝔾.r :=
    Metric.ball_subset_ball (haρ.trans (hρ₁ρ.trans hρr))
  have hspec := 𝔾.spec x hx
  -- the graph changes distances by little
  have hG : ∀ v ∈ Metric.ball (0 : Euc d) (2 * a), ∀ w ∈ Metric.ball (0 : Euc d) (2 * a),
      ‖𝔾.G x v - 𝔾.G x w - 𝔾.ι x (v - w)‖ ≤ η / 4 * ‖v - w‖ := fun v hv w hw => by
    refine (convex_ball (0 : Euc d) (2 * a)).norm_image_sub_le_of_norm_hasFDerivWithin_le' (f := 𝔾.G x)
      (f' := fun z => fderiv ℝ (𝔾.G x) z) (φ := (𝔾.ι x).toContinuousLinearMap)
      (fun z hz => (𝔾.hasFDerivAt hx (hballr hz)).hasFDerivWithinAt) (fun z hz => ?_) hw hv
    have h1 := hspec.fderiv_lip z (hballr hz) 0 (Metric.mem_ball_self hr)
    rw [hspec.fderiv_zero, sub_zero] at h1
    refine h1.trans (le_trans ?_ hρ₁K)
    have := (mem_ball_zero_iff.mp (hball hz)).le
    gcongr
  have hdist : ∀ w ∈ Metric.ball (0 : Euc d) a, ∀ w' ∈ Metric.ball (0 : Euc d) a,
      |‖𝔾.G x (Ψ w) - 𝔾.G x (Ψ w')‖ - ‖w - w'‖| ≤ η * ‖w - w'‖ := fun w hw w' hw' => by
    have h1 := hG (Ψ w) (hΨB w hw) (Ψ w') (hΨB w' hw')
    have h2 := hΨs w hw w' hw'
    have h3 := (abs_norm_sub_norm_le _ _).trans h1
    have h4 := (abs_norm_sub_norm_le _ _).trans h2
    rw [LinearIsometry.norm_map] at h3
    have h5 := norm_nonneg (w - w')
    have h6 : ‖Ψ w - Ψ w'‖ ≤ 2 * ‖w - w'‖ := by nlinarith [(abs_le.mp h4).2]
    rw [abs_le] at h3 h4 ⊢
    have h7 : η / 4 * ‖Ψ w - Ψ w'‖ ≤ η / 4 * (2 * ‖w - w'‖) := by gcongr
    constructor <;> nlinarith [h3.1, h3.2, h4.1, h4.2]
  have hη₁' : ∀ s : ℝ, 0 ≤ s → η * s ≤ η₁ * s := fun s hs =>
    mul_le_mul_of_nonneg_right (min_le_left _ _) hs
  refine ⟨fun w => 𝔾.G x (Ψ w), ?_, fun w hw => hspec.mem _ (hballr (hΨB w hw)), fun E hE hEm => ?_,
    fun w hw w' hw' => ?_, fun w hw w' hw' => ?_, fun y hy hyx => ?_, fun U hU hUo => ?_⟩
  · simp only [hΨ0, hspec.map_zero]
  · have hΨE : Ψ '' E ⊆ Metric.ball 0 ρ := by
      rintro _ ⟨w, hw, rfl⟩; exact hsub (hball (hΨB w (hE hw)))
    have hΨinj : Set.InjOn Ψ (Metric.ball 0 a) := fun w hw w' hw' h => by
      have h1 := hΨs w hw w' hw'
      rw [h, sub_self, zero_sub, norm_neg] at h1
      have h2 := norm_nonneg (w - w')
      have h3 : ‖w - w'‖ = 0 := by nlinarith
      exact sub_eq_zero.mp (norm_eq_zero.mp h3)
    have hΨc : ContinuousOn Ψ (Metric.ball 0 a) := by
      refine (LipschitzOnWith.of_dist_le_mul (K := 2) fun w hw w' hw' => ?_).continuousOn
      rw [dist_eq_norm, dist_eq_norm]
      have h4 := (abs_norm_sub_norm_le _ _).trans (hΨs w hw w' hw')
      have h5 := norm_nonneg (w - w')
      change _ ≤ (2 : ℝ) * _
      nlinarith [(abs_le.mp h4).2]
    have hΨm : MeasurableSet (Ψ '' E) :=
      hEm.image_of_continuousOn_injOn (hΨc.mono hE) (hΨinj.mono hE)
    rw [← Set.image_image (𝔾.G x) Ψ E, hJv _ hΨE hΨm]
    exact hΨv E hE hEm
  · have h1 := (abs_le.mp (hdist w hw w' hw')).1
    have h2 := hη₁' _ (norm_nonneg (w - w'))
    linarith
  · have h1 := (abs_le.mp (hdist w hw w' hw')).2
    have h2 := hη₁' _ (norm_nonneg (w - w'))
    linarith
  · have hyr : ‖y - x‖ < 𝔾.r := by
      have h1 : 2 * a ≤ 𝔾.r := haρ.trans (hρ₁ρ.trans hρr)
      linarith
    have h1 := 𝔾.norm_coord_le x (y - x)
    obtain ⟨w, hw, hwv⟩ := hΨsurj (𝔾.coord x (y - x)) (mem_ball_zero_iff.mpr (h1.trans_lt hyx))
    exact ⟨w, hw, by simp only [hwv]; exact 𝔾.G_coord hx hy hyr⟩
  · obtain ⟨V, hV, h⟩ := hspec.open_image (Ψ '' U)
      (by rintro _ ⟨w, hw, rfl⟩; exact hballr (hΨB w (hU hw))) (hΨo U hU hUo)
    exact ⟨V, hV, by rw [← h, Set.image_image]⟩

end SphericalCrystallization
