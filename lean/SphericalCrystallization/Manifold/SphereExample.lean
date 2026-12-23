-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SphericalCrystallization.Manifold.Defs
public import SphericalCrystallization.Sphere.Defs
import SphericalCrystallization.Sphere.Frame
import SphericalCrystallization.Sphere.Atlas
import SphericalCrystallization.Sphere.Local
import SphericalCrystallization.Sphere.LambertArea
import SphericalCrystallization.Sphere.Measure
import SphericalCrystallization.Sphere.Angle
import SphericalCrystallization.Sphere.Lambert
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # The unit spheres are homogeneous submanifolds -/

public section

namespace SphericalCrystallization

open scoped Topology ENNReal ContDiff
open MeasureTheory Filter

/-- The tangent vector at `x` with the given coordinates in the frame of `tanCoord`. -/
private noncomputable def tanLift {d : ℕ} (x : Euc (d + 1)) : Euc d →L[ℝ] Euc (d + 1) :=
  LinearMap.toContinuousLinearMap ((frameIso x).toLinearEquiv.toLinearMap ∘ₗ addZero d)

private noncomputable def tanCoordL {d : ℕ} (x : Euc (d + 1)) : Euc (d + 1) →L[ℝ] Euc d :=
  LinearMap.toContinuousLinearMap (dropLast d ∘ₗ (frameIso x).toLinearEquiv.toLinearMap)

private theorem tanLift_apply {d : ℕ} (x : Euc (d + 1)) (u : Euc d) :
    tanLift x u = frameIso x (addZero d u) := rfl

private theorem tanCoord_tanLift {d : ℕ} (x : Euc (d + 1)) (u : Euc d) : tanCoord x (tanLift x u) = u := by
  rw [tanLift_apply, tanCoord, frameIso_frameIso, dropLast_addZero]

private theorem norm_tanLift {d : ℕ} (x : Euc (d + 1)) (u : Euc d) : ‖tanLift x u‖ = ‖u‖ := by
  rw [tanLift_apply, LinearIsometryEquiv.norm_map, norm_addZero]

private theorem inner_tanLift {d : ℕ} {x : Euc (d + 1)} (hx : x ∈ unitSphere d) (u : Euc d) :
    @inner ℝ _ _ x (tanLift x u) = 0 := by
  rw [← LinearIsometryEquiv.inner_map_map (frameIso x), tanLift_apply, frameIso_frameIso, frameIso_self hx,
    real_inner_smul_left, inner_pole]
  simp

private theorem sideSign_mul_self {d : ℕ} (x : Euc (d + 1)) : sideSign x * sideSign x = 1 := by
  unfold sideSign; split_ifs <;> norm_num

private theorem tanLift_tanCoord_add {d : ℕ} {x : Euc (d + 1)} (hx : x ∈ unitSphere d) (y : Euc (d + 1)) :
    tanLift x (tanCoord x y) + (@inner ℝ _ _ x y) • x = y := by
  have h1 : @inner ℝ _ _ x y = -sideSign x * frameIso x y (Fin.last d) := by
    rw [← LinearIsometryEquiv.inner_map_map (frameIso x) x y, frameIso_self hx, real_inner_smul_left,
      inner_pole]
  have h2 : frameIso x (pole d) = (-sideSign x) • x := by
    have h3 : pole d = (-sideSign x) • frameIso x x := by
      rw [frameIso_self hx, smul_smul, neg_mul_neg, sideSign_mul_self, one_smul]
    rw [h3, map_smul, frameIso_frameIso]
  have h4 : frameIso x (frameIso x y) = y := frameIso_frameIso x y
  rw [tanLift_apply, tanCoord, addZero_dropLast, map_sub, map_smul, h2, h4, h1, smul_smul]
  rw [mul_comm (frameIso x y (Fin.last d)), sub_add_cancel]

/-- The hemisphere around `x` as a graph over the unit ball of the tangent space. -/
private noncomputable def graphMap {d : ℕ} (x : Euc (d + 1)) (u : Euc d) : Euc (d + 1) :=
  tanLift x u + Real.sqrt (1 - ‖u‖ ^ 2) • x

/-- The unit sphere `S^d` is a smooth submanifold of `ℝ^(d+1)`. -/
theorem isSmoothSubmanifold_unitSphere (d : ℕ) : IsSmoothSubmanifold d (unitSphere d) := by
  intro x hx
  have hxn : ‖x‖ = 1 := by simpa [unitSphere] using hx
  have hxx : @inner ℝ _ _ x x = 1 := by rw [real_inner_self_eq_norm_sq, hxn, one_pow]
  have hφ : ∀ u, graphMap x u = tanLift x u + Real.sqrt (1 - ‖u‖ ^ 2) • x := fun u => rfl
  have htan : ∀ u, tanCoord x (graphMap x u) = u := fun u => by
    rw [hφ, tanCoord_add, tanCoord_smul, tanCoord_self hx, smul_zero, add_zero, tanCoord_tanLift]
  have hinner : ∀ u, @inner ℝ _ _ x (graphMap x u) = Real.sqrt (1 - ‖u‖ ^ 2) := fun u => by
    rw [hφ, inner_add_right, inner_tanLift hx, real_inner_smul_right, hxx, zero_add, mul_one]
  have hpos : ∀ u ∈ Metric.ball (0 : Euc d) 1, 0 < 1 - ‖u‖ ^ 2 := fun u hu => by
    have hu1 := mem_ball_zero_iff.mp hu
    nlinarith [norm_nonneg u]
  have hsmooth : ContDiffOn ℝ ∞ (graphMap x) (Metric.ball (0 : Euc d) 1) := by
    have h0 : ContDiffOn ℝ ∞ (fun u : Euc d => 1 - ‖u‖ ^ 2) (Metric.ball (0 : Euc d) 1) :=
      (contDiff_const.sub (contDiff_norm_sq ℝ)).contDiffOn
    have h1 : ContDiffOn ℝ ∞ (fun u : Euc d => Real.sqrt (1 - ‖u‖ ^ 2)) (Metric.ball (0 : Euc d) 1) :=
      h0.sqrt fun u hu => (hpos u hu).ne'
    have h2 : ContDiffOn ℝ ∞ (fun u : Euc d => Real.sqrt (1 - ‖u‖ ^ 2) • x) (Metric.ball (0 : Euc d) 1) :=
      h1.smul (contDiffOn_const (c := x))
    exact (tanLift x).contDiff.contDiffOn.add h2
  refine ⟨Metric.ball 0 1, graphMap x, Metric.isOpen_ball, ⟨0, Metric.mem_ball_self one_pos, ?_⟩, hsmooth,
    fun u _ v _ huv => ?_, fun u hu => ?_, fun W hW hWo => ?_⟩
  · rw [hφ, map_zero, norm_zero, zero_pow two_ne_zero, sub_zero, Real.sqrt_one, one_smul, zero_add]
  · rw [← htan u, ← htan v, huv]
  · have hd : DifferentiableAt ℝ (graphMap x) u :=
      (hsmooth.contDiffAt (Metric.isOpen_ball.mem_nhds hu)).differentiableAt (by simp)
    have h1 : HasFDerivAt (fun v => tanCoordL x (graphMap x v))
        ((tanCoordL x).comp (fderiv ℝ (graphMap x) u)) u :=
      (tanCoordL x).hasFDerivAt.comp u hd.hasFDerivAt
    have h2 : (fun v => tanCoordL x (graphMap x v)) = fun v => v := funext htan
    rw [h2] at h1
    have h3 := h1.unique (hasFDerivAt_id u)
    refine Function.LeftInverse.injective (g := tanCoordL x) fun v => ?_
    exact congrArg (fun L : Euc d →L[ℝ] Euc d => L v) h3
  · refine ⟨{y | 0 < @inner ℝ _ _ x y} ∩ tanCoordL x ⁻¹' W,
      (isOpen_lt continuous_const (continuous_const.inner continuous_id)).inter
        (hWo.preimage (tanCoordL x).continuous), ?_⟩
    ext y
    constructor
    · rintro ⟨u, hu, rfl⟩
      have hu1 := hpos u (hW hu)
      refine ⟨?_, ?_, ?_⟩
      · have h1 : ‖graphMap x u‖ ^ 2 = 1 := by
          rw [hφ, norm_add_sq_real, real_inner_smul_right, real_inner_comm, inner_tanLift hx, norm_smul,
            norm_tanLift, hxn, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_one, Real.sq_sqrt hu1.le]
          ring
        have h2 : ‖graphMap x u‖ = 1 := by
          nlinarith [norm_nonneg (graphMap x u)]
        simpa [unitSphere] using h2
      · show 0 < @inner ℝ _ _ x (graphMap x u)
        rw [hinner]; exact Real.sqrt_pos.mpr hu1
      · show tanCoord x (graphMap x u) ∈ W
        rw [htan]; exact hu
    · rintro ⟨hy, hy0, hyW⟩
      have hy0' : 0 < @inner ℝ _ _ x y := hy0
      refine ⟨tanCoord x y, hyW, ?_⟩
      have h1 := norm_tanCoord_sq hx hy
      rw [hφ, h1, sub_sub_cancel, Real.sqrt_sq hy0'.le]
      exact tanLift_tanCoord_add hx y

/-- Orthogonal maps act transitively on the unit sphere. -/
theorem unitSphere_nonempty (d : ℕ) : (unitSphere d).Nonempty := ⟨pole d, by simp [unitSphere, pole]⟩

theorem isExtrinsicallyHomogeneous_unitSphere (d : ℕ) : IsExtrinsicallyHomogeneous (unitSphere d) := by
  intro x hx y hy
  obtain ⟨U, hU⟩ := exists_isometry_apply_eq d hx hy
  exact ⟨U.toIsometryEquiv, image_unitSphere d U, hU⟩

/-- A map that does not shrink distances by more than a factor `c` does not shrink the `n`-dimensional
measure by more than `c ^ n`. -/
private theorem hausdorff_le_of_expanding {n p q : ℕ} {f : Euc p → Euc q} {s : Set (Euc p)} {c : ℝ}
    (hc : 0 < c) (hf : ∀ x ∈ s, ∀ y ∈ s, c * ‖x - y‖ ≤ ‖f x - f y‖) :
    Measure.euclideanHausdorffMeasure n s ≤
      ENNReal.ofReal (c⁻¹ ^ n) * Measure.euclideanHausdorffMeasure n (f '' s) := by
  let K : NNReal := ⟨c⁻¹, by positivity⟩
  have hK : AntilipschitzWith K (fun x : s => f x) := by
    refine AntilipschitzWith.of_le_mul_dist fun x y => ?_
    have h := hf x x.2 y y.2
    rw [Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
    change ‖(x : Euc p) - y‖ ≤ c⁻¹ * ‖f x - f y‖
    rw [inv_mul_eq_div, le_div_iff₀ hc]
    linarith
  have h1 := hK.le_hausdorffMeasure_image (d := (n : ℝ)) (Nat.cast_nonneg n) Set.univ
  have h2 : (fun x : s => f x) '' Set.univ = f '' s := by
    ext y; simp
  have h3 : Measure.hausdorffMeasure (n : ℝ) (Set.univ : Set s) = Measure.hausdorffMeasure (n : ℝ) s := by
    have h4 := (isometry_subtype_coe (s := s)).hausdorffMeasure_image (d := (n : ℝ))
      (Or.inl (Nat.cast_nonneg n)) Set.univ
    rw [← h4, Set.image_univ, Subtype.range_coe]
  rw [h2, h3] at h1
  have h6 : ENNReal.ofReal (c⁻¹ ^ n) = (K : ℝ≥0∞) ^ (n : ℝ) := by
    rw [ENNReal.rpow_natCast, ENNReal.ofReal_pow (by positivity)]
    congr 1
    exact ENNReal.ofReal_eq_coe_nnreal _
  rw [Measure.euclideanHausdorffMeasure_def, Measure.smul_apply, Measure.euclideanHausdorffMeasure_def,
    Measure.smul_apply, h6, mul_smul_comm]
  gcongr

private theorem hausdorff_image_le {n p q : ℕ} {f : Euc p → Euc q} {s : Set (Euc p)} {c : ℝ}
    (hc : 0 < c) (hf : ∀ x ∈ s, ∀ y ∈ s, ‖f x - f y‖ ≤ c * ‖x - y‖) :
    Measure.euclideanHausdorffMeasure n (f '' s) ≤
      ENNReal.ofReal (c ^ n) * Measure.euclideanHausdorffMeasure n s := by
  let K : NNReal := ⟨c, hc.le⟩
  have hK : LipschitzOnWith K f s := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    rw [dist_eq_norm, dist_eq_norm]
    exact hf x hx y hy
  have h1 := hK.hausdorffMeasure_image_le (d := (n : ℝ)) (Nat.cast_nonneg n)
  have h6 : ENNReal.ofReal (c ^ n) = (K : ℝ≥0∞) ^ (n : ℝ) := by
    rw [ENNReal.rpow_natCast, ENNReal.ofReal_pow hc.le]
    congr 1
    exact ENNReal.ofReal_eq_coe_nnreal _
  rw [Measure.euclideanHausdorffMeasure_def, Measure.smul_apply, Measure.euclideanHausdorffMeasure_def,
    Measure.smul_apply, h6, mul_smul_comm]
  gcongr

/-- On each piece of an atlas the given measure and Hausdorff measure differ by a factor close to `1`. -/
private theorem piece_compare {d m : ℕ} {S : Set (Euc m)} {μ : Measure (Euc m)} {ε : ℝ}
    (𝒜 : BiLipschitzAtlas d m S μ ε) (hε : 0 < ε) (k : Fin 𝒜.numCharts) {A : Set (Euc m)}
    (hA : MeasurableSet A) :
    μ (A ∩ 𝒜.piece k) ≤
        ENNReal.ofReal ((1 + ε) ^ d) * Measure.euclideanHausdorffMeasure d (A ∩ 𝒜.piece k) ∧
      Measure.euclideanHausdorffMeasure d (A ∩ 𝒜.piece k) ≤
        ENNReal.ofReal ((1 + ε) ^ d) * μ (A ∩ 𝒜.piece k) := by
  obtain ⟨B, hB⟩ : ∃ B : Set (Euc d), B = {w : Euc d | ∀ r : Fin d, |w r| ≤ 2 * 𝒜.halfSide k} := ⟨_, rfl⟩
  have hBm : MeasurableSet B := by
    have h1 : B = ⋂ r : Fin d, {w : Euc d | |w r| ≤ 2 * 𝒜.halfSide k} := by rw [hB]; ext w; simp
    rw [h1]
    refine MeasurableSet.iInter fun r => ?_
    exact (isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) r).continuous.abs continuous_const).measurableSet
  have hcont : ContinuousOn (𝒜.chart k) B := by rw [hB]; exact 𝒜.chart_continuousOn k
  obtain ⟨E, hE⟩ : ∃ E : Set (Euc d), E = B ∩ 𝒜.chart k ⁻¹' (A ∩ 𝒜.piece k) := ⟨_, rfl⟩
  have hEB : E ⊆ B := by rw [hE]; exact Set.inter_subset_left
  have hEm : MeasurableSet E := by
    have h1 : Measurable (B.restrict (𝒜.chart k)) :=
      (continuousOn_iff_continuous_restrict.mp hcont).measurable
    have h2 := hBm.subtype_image (h1 (hA.inter (𝒜.piece_measurable k)))
    convert h2 using 1
    rw [hE]
    ext w
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_image, Set.restrict_apply, Subtype.exists,
      exists_and_right, exists_eq_right]
    exact ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.choose, h.choose_spec⟩⟩
  have himg : 𝒜.chart k '' E = A ∩ 𝒜.piece k := by
    rw [hE]
    ext y
    constructor
    · rintro ⟨w, hw, rfl⟩; exact hw.2
    · intro hy
      obtain ⟨w, hw, hwy⟩ := 𝒜.piece_subset_chart k hy.2
      refine ⟨w, ⟨?_, ?_⟩, hwy⟩
      · rw [hB]
        intro r
        have h1 := hw r
        have h2 := 𝒜.halfSide_pos k
        linarith
      · show 𝒜.chart k w ∈ A ∩ 𝒜.piece k
        rw [hwy]; exact hy
  have hvol : μ (A ∩ 𝒜.piece k) = volume E := by
    rw [← himg]; exact 𝒜.chart_vol_preserving k E hEm (hB ▸ hEB)
  have hbil := 𝒜.chart_biLipschitz k
  have hmemB : ∀ w ∈ E, ∀ r : Fin d, |w r| ≤ 2 * 𝒜.halfSide k := fun w hw => by
    have h1 := hEB hw
    rw [hB] at h1
    exact h1
  have h1ε : 0 < 1 + ε := by linarith
  have hlow := hausdorff_le_of_expanding (n := d) (f := 𝒜.chart k) (s := E) (inv_pos.mpr h1ε)
    fun x hx y hy => (hbil x y (hmemB x hx) (hmemB y hy)).1
  have hupp := hausdorff_image_le (n := d) (f := 𝒜.chart k) (s := E) h1ε
    fun x hx y hy => (hbil x y (hmemB x hx) (hmemB y hy)).2
  rw [EuclideanSpace.euclideanHausdorffMeasure_eq_volume, himg] at hlow hupp
  rw [inv_inv] at hlow
  rw [hvol]
  exact ⟨hlow, hupp⟩

private theorem measure_inter_eq_sum {d m : ℕ} {S : Set (Euc m)} {μ : Measure (Euc m)} {ε : ℝ}
    (𝒜 : BiLipschitzAtlas d m S μ ε) (ν : Measure (Euc m)) {A : Set (Euc m)} (hA : MeasurableSet A) :
    ν (A ∩ S) = ∑ k, ν (A ∩ 𝒜.piece k) := by
  have h1 : A ∩ S = ⋃ k, A ∩ 𝒜.piece k := by rw [← Set.inter_iUnion, 𝒜.piece_cover]
  rw [h1, measure_iUnion ?_ fun k => hA.inter (𝒜.piece_measurable k), tsum_fintype]
  intro j k hjk
  exact (𝒜.piece_disjoint hjk).mono Set.inter_subset_right Set.inter_subset_right

/-- A measure on a compact set with volume preserving charts that are almost isometries is the surface
measure. -/
theorem HasVolCharts.eq_surfaceMeasure {d m : ℕ} (hd : 1 ≤ d) {S : Set (Euc m)} (hS : IsCompact S)
    (hne : S.Nonempty) {μ : Measure (Euc m)} [IsFiniteMeasure μ] (hc : HasVolCharts d S μ) (hμ : μ Sᶜ = 0)
    (hpath : ∃ ρ : ℝ, 0 < ρ ∧ ∀ x ∈ S, ∀ y ∈ S, ‖x - y‖ ≤ ρ →
      ∃ γ : ℝ → Euc m, ContinuousOn γ (Set.Icc 0 1) ∧ γ 0 = x ∧ γ 1 = y ∧
        ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ S ∧ ‖x - γ t‖ ≤ 2 * ‖x - y‖) : μ = surfaceMeasure d S := by
  have key : ∀ A : Set (Euc m), MeasurableSet A → ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
      μ A ≤ ENNReal.ofReal ((1 + ε) ^ d) * Measure.euclideanHausdorffMeasure d (A ∩ S) ∧
      Measure.euclideanHausdorffMeasure d (A ∩ S) ≤ ENNReal.ofReal ((1 + ε) ^ d) * μ A := by
    intro A hA ε hε hε2
    obtain ⟨𝒜⟩ := hc.nonempty_atlas hd hS hne hpath hε hε2
    have hμA : μ A = ∑ k, μ (A ∩ 𝒜.piece k) := by
      have h1 : μ (A \ S) = 0 := measure_mono_null (fun x hx => hx.2) hμ
      rw [← measure_inter_add_sdiff A hS.measurableSet, h1, add_zero]
      exact measure_inter_eq_sum 𝒜 μ hA
    rw [hμA, measure_inter_eq_sum 𝒜 _ hA, Finset.mul_sum, Finset.mul_sum]
    exact ⟨Finset.sum_le_sum fun k _ => (piece_compare 𝒜 hε k hA).1,
      Finset.sum_le_sum fun k _ => (piece_compare 𝒜 hε k hA).2⟩
  have hlim : ∀ X : ℝ≥0∞, Tendsto (fun ε : ℝ => ENNReal.ofReal ((1 + ε) ^ d) * X) (𝓝[>] 0) (𝓝 X) := by
    intro X
    have h1 : Tendsto (fun ε : ℝ => (1 + ε) ^ d) (𝓝[>] 0) (𝓝 1) := by
      have h2 : Continuous fun ε : ℝ => (1 + ε) ^ d := by fun_prop
      have h3 := h2.tendsto 0
      simp only [add_zero, one_pow] at h3
      exact h3.mono_left nhdsWithin_le_nhds
    have h4 := ENNReal.Tendsto.mul_const (b := X) (ENNReal.tendsto_ofReal h1)
      (Or.inl (by rw [ENNReal.ofReal_one]; exact one_ne_zero))
    rwa [ENNReal.ofReal_one, one_mul] at h4
  have hev : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε ∧ ε < 1 / 2 := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ε hε using hε
  ext A hA
  rw [surfaceMeasure, Measure.restrict_apply hA]
  refine le_antisymm (ge_of_tendsto (hlim _) ?_) (ge_of_tendsto (hlim _) ?_)
  · filter_upwards [hev] with ε hε using (key A hA ε hε.1 hε.2).1
  · filter_upwards [hev] with ε hε using (key A hA ε hε.1 hε.2).2

/-- The two descriptions of the area on `S^2` agree. -/
theorem surfaceMeasure_unitSphere_two : surfaceMeasure 2 (unitSphere 2) = sphereVol 2 := by
  haveI := isFiniteMeasure_sphereVol 2
  exact (hasVolCharts_unitSphere_two.eq_surfaceMeasure one_le_two (isCompact_sphere _ _)
    ⟨pole 2, by simp [unitSphere, pole]⟩ (sphereVol_compl 2)
    ⟨1, one_pos, fun _ hx _ hy hxy => exists_sphere_path hx hy hxy⟩).symm

theorem surfaceArea_unitSphere_two : surfaceArea 2 (unitSphere 2) = 4 * Real.pi := by
  rw [surfaceArea, surfaceMeasure_unitSphere_two, sphereVol_two_unitSphere,
    ENNReal.toReal_ofReal (by positivity)]

end SphericalCrystallization
