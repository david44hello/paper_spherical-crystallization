-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SphericalCrystallization.Manifold.Graph
public import SphericalCrystallization.Manifold.Shift
public import SphericalCrystallization.Manifold.Recenter
public import SphericalCrystallization.Sphere.Local
public import SphericalCrystallization.Sphere.RadialAvg
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic

/-!
# Compact homogeneous submanifolds have all data of `HomogeneousManifold`

The only hypotheses are those of the paper: a nonempty compact smooth submanifold of `ℝ^m` on which the
isometries of `ℝ^m` that preserve it act transitively.
-/

public section

namespace SphericalCrystallization

open scoped Topology ENNReal ContDiff
open MeasureTheory Filter

variable {d m : ℕ} {M : Set (Euc m)}

theorem surfaceMeasure_compl (hM : IsClosed M) : surfaceMeasure d M Mᶜ = 0 := by
  rw [surfaceMeasure, Measure.restrict_apply hM.measurableSet.compl, Set.compl_inter_self, measure_empty]

/-- An isometry of `ℝ^m` that preserves `M` preserves its surface measure. -/
theorem map_surfaceMeasure (hM : IsClosed M) (T : Euc m ≃ᵢ Euc m) (hT : T '' M = M) :
    Measure.map T (surfaceMeasure d M) = surfaceMeasure d M := by
  have h1 : T ⁻¹' M = M := by
    conv_lhs => rw [← hT]
    exact Set.preimage_image_eq _ T.injective
  have h2 := (T.measurePreserving_euclideanHausdorffMeasure d).map_eq
  conv_rhs => rw [surfaceMeasure, ← h2, Measure.restrict_map T.continuous.measurable hM.measurableSet, h1]
  rfl

theorem GraphSystem.surfaceMeasure_pos (hd : 1 ≤ d) (hM : IsClosed M) (hne : M.Nonempty)
    (𝔾 : GraphSystem d M) : 0 < surfaceMeasure d M M := by
  obtain ⟨a, ha, hch⟩ := 𝔾.hasVolCharts hd hM (1 / 2) (by norm_num)
  obtain ⟨x, hx⟩ := hne
  obtain ⟨ψ, hψ⟩ := hch x hx
  refine lt_of_lt_of_le (Metric.measure_ball_pos volume (0 : Euc d) ha) ?_
  rw [← hψ.vol _ subset_rfl measurableSet_ball]
  refine measure_mono ?_
  rintro _ ⟨w, hw, rfl⟩
  exact hψ.mem w hw

/-- A density changes variables in integrals of continuous functions. -/
theorem setIntegral_image_of_density {μ : Measure (Euc m)} {B : Set (Euc d)} (hB : MeasurableSet B)
    {G : Euc d → Euc m} (hG : ContinuousOn G B) (hinj : Set.InjOn G B) {J : Euc d → ℝ}
    (hJ : ContinuousOn J B) (hJ0 : ∀ v ∈ B, 0 ≤ J v)
    (hvol : ∀ E ⊆ B, MeasurableSet E → μ (G '' E) = ∫⁻ v in E, ENNReal.ofReal (J v))
    (f : Euc m → ℝ) (hf : Continuous f) :
    ∫ y in G '' B, f y ∂μ = ∫ v in B, f (G v) * J v := by
  classical
  set G' : Euc d → Euc m := B.piecewise G fun _ => 0 with hG'
  have hG'm : Measurable G' := hG.measurable_piecewise continuousOn_const hB
  set J' : Euc d → ℝ := B.piecewise J fun _ => 0 with hJ'
  have hJ'm : Measurable J' := hJ.measurable_piecewise continuousOn_const hB
  set k : Euc d → NNReal := fun v => Real.toNNReal (J' v) with hk
  have hkm : Measurable k := hJ'm.real_toNNReal
  have hmap : μ.restrict (G '' B) =
      Measure.map G' ((volume.restrict B).withDensity fun v => (k v : ℝ≥0∞)) := by
    refine Measure.ext fun A hA => ?_
    have hA' : MeasurableSet (G' ⁻¹' A) := hG'm hA
    rw [Measure.map_apply hG'm hA, withDensity_apply _ hA', Measure.restrict_apply hA,
      Measure.restrict_restrict hA']
    have h1 : A ∩ G '' B = G '' (G' ⁻¹' A ∩ B) := by
      ext y
      constructor
      · rintro ⟨hy, v, hv, rfl⟩
        refine ⟨v, ⟨?_, hv⟩, rfl⟩
        change G' v ∈ A
        rw [hG', Set.piecewise_eq_of_mem _ _ _ hv]; exact hy
      · rintro ⟨v, ⟨hvA, hv⟩, rfl⟩
        refine ⟨?_, v, hv, rfl⟩
        have h2 : G' v ∈ A := hvA
        rwa [hG', Set.piecewise_eq_of_mem _ _ _ hv] at h2
    rw [h1, hvol _ Set.inter_subset_right (hA'.inter hB)]
    refine setLIntegral_congr_fun (hA'.inter hB) fun v hv => ?_
    have h3 : J' v = J v := by rw [hJ', Set.piecewise_eq_of_mem _ _ _ hv.2]
    simp only [hk, h3]
    rfl
  rw [hmap, integral_map hG'm.aemeasurable hf.aestronglyMeasurable,
    integral_withDensity_eq_integral_smul hkm]
  refine setIntegral_congr_fun hB fun v hv => ?_
  have h3 : J' v = J v := by rw [hJ', Set.piecewise_eq_of_mem _ _ _ hv]
  have h4 : G' v = G v := by rw [hG', Set.piecewise_eq_of_mem _ _ _ hv]
  simp only [hk, h3, h4]
  rw [NNReal.smul_def, Real.coe_toNNReal _ (hJ0 v hv), smul_eq_mul, mul_comm]

/-- The graph over the tangent space at one point, in the form used by `HomogeneousManifold`. -/
private structure GraphData (d : ℕ) {m : ℕ} (M : Set (Euc m)) (x₀ : Euc m) where
  radius : ℝ
  sep : ℝ
  const : ℝ
  radius_pos : 0 < radius
  sep_pos : 0 < sep
  const_pos : 0 < const
  map : Euc d → Euc m
  heightSq : Euc d → ℝ
  jac : Euc d → ℝ
  map_mem : ∀ v ∈ Metric.ball (0 : Euc d) radius, map v ∈ M
  dist_sq : ∀ v ∈ Metric.ball (0 : Euc d) radius, ‖x₀ - map v‖ ^ 2 = ‖v‖ ^ 2 + heightSq v
  heightSq_nonneg : ∀ v ∈ Metric.ball (0 : Euc d) radius, 0 ≤ heightSq v
  heightSq_bound : ∀ v ∈ Metric.ball (0 : Euc d) radius, heightSq v ≤ const * ‖v‖ ^ 4
  jac_nonneg : ∀ v ∈ Metric.ball (0 : Euc d) radius, 0 ≤ jac v
  jac_bound : ∀ v ∈ Metric.ball (0 : Euc d) radius, |jac v - 1| ≤ const * ‖v‖ ^ 2
  ext_sep : ∀ y ∈ M \ (map '' Metric.ball (0 : Euc d) radius), sep ≤ ‖x₀ - y‖
  change_of_vars : ∀ f : Euc m → ℝ, Continuous f →
    (∫ y in map '' Metric.ball (0 : Euc d) radius, f y ∂surfaceMeasure d M) =
      ∫ v in Metric.ball (0 : Euc d) radius, f (map v) * jac v

private theorem GraphSystem.nonempty_graphData (hM : IsClosed M) (𝔾 : GraphSystem d M) {x₀ : Euc m}
    (hx : x₀ ∈ M) : Nonempty (GraphData d M x₀) := by
  have hK := 𝔾.K_pos
  obtain ⟨C, ρ, hC, hρ, hρr, hdens⟩ := 𝔾.exists_density hM
  obtain ⟨J, hJc, hJh, hJq, -, hJv⟩ := hdens x₀ hx
  have hsub : Metric.ball (0 : Euc d) ρ ⊆ Metric.ball 0 𝔾.r := Metric.ball_subset_ball hρr
  have hspec := 𝔾.spec x₀ hx
  have h0 : (0 : Euc d) ∈ Metric.ball (0 : Euc d) 𝔾.r := Metric.mem_ball_self 𝔾.r_pos
  obtain ⟨V, hV, hVeq⟩ := hspec.open_image _ hsub Metric.isOpen_ball
  have hxV : x₀ ∈ V := by
    have h1 : 𝔾.G x₀ 0 ∈ 𝔾.G x₀ '' Metric.ball 0 ρ := ⟨0, Metric.mem_ball_self hρ, rfl⟩
    rw [hVeq, hspec.map_zero] at h1
    exact h1.2
  obtain ⟨s, hs, hsV⟩ := Metric.isOpen_iff.mp hV x₀ hxV
  refine ⟨{
    radius := ρ
    sep := s
    const := 𝔾.K ^ 2 + C
    radius_pos := hρ
    sep_pos := hs
    const_pos := by positivity
    map := 𝔾.G x₀
    heightSq := fun v => ‖𝔾.G x₀ v - x₀ - 𝔾.ι x₀ v‖ ^ 2
    jac := J
    map_mem := fun v hv => hspec.mem v (hsub hv)
    dist_sq := fun v hv => ?_
    heightSq_nonneg := fun v _ => sq_nonneg _
    heightSq_bound := fun v hv => ?_
    jac_nonneg := fun v hv => by linarith [hJh v hv]
    jac_bound := fun v hv => ?_
    ext_sep := fun y hy => ?_
    change_of_vars := fun f hf => ?_ }⟩
  · have h1 := norm_sub_sq_real (𝔾.G x₀ v - x₀) (𝔾.ι x₀ v)
    rw [real_inner_comm, hspec.inner_eq v (hsub hv), real_inner_self_eq_norm_sq,
      LinearIsometry.norm_map] at h1
    rw [norm_sub_rev, h1]
    ring
  · have h1 := 𝔾.norm_G_sub_le hx h0 (hsub hv)
    rw [hspec.fderiv_zero, hspec.map_zero, sub_zero] at h1
    have h2 : ‖𝔾.G x₀ v - x₀ - 𝔾.ι x₀ v‖ ^ 2 ≤ (𝔾.K * ‖v‖ ^ 2) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 2
    have h3 : 0 ≤ C * ‖v‖ ^ 4 := by positivity
    calc _ ≤ (𝔾.K * ‖v‖ ^ 2) ^ 2 := h2
      _ ≤ (𝔾.K * ‖v‖ ^ 2) ^ 2 + C * ‖v‖ ^ 4 := le_add_of_nonneg_right h3
      _ = _ := by ring
  · refine (hJq v hv).trans ?_
    gcongr
    exact le_add_of_nonneg_left (sq_nonneg _)
  · by_contra hlt
    rw [not_le] at hlt
    refine hy.2 ?_
    rw [hVeq]
    refine ⟨hy.1, hsV ?_⟩
    rwa [Metric.mem_ball, dist_eq_norm, norm_sub_rev]
  · refine setIntegral_image_of_density measurableSet_ball (hspec.contDiffOn.continuousOn.mono hsub)
      ((𝔾.G_injOn hx).mono hsub) hJc (fun v hv => by linarith [hJh v hv]) (fun E hE hEm => ?_) f hf
    exact hJv E hE hEm

theorem FrameField.logCoord_self {𝔾 : GraphSystem d M} (Φ : FrameField 𝔾) (x : Euc m) :
    Φ.logCoord x x = 0 := by
  have h : Φ.coord x (x - x) = 0 := by rw [Φ.coord_sub, sub_self]
  rw [FrameField.logCoord, h, smul_zero]

/-- Radial averages in the coordinates of a frame field. -/
theorem FrameField.radial_avg (hd : 1 ≤ d) (hM : IsClosed M) (hfin : IsFiniteMeasure (surfaceMeasure d M))
    {𝔾 : GraphSystem d M} (Φ : FrameField 𝔾) {inj C : ℝ} (hΦ : IsInjRadius Φ inj C) {A : ℝ} (hA : 0 < A)
    (f : Euc d → ℝ) (hf : Continuous f) (hfc : HasCompactSupport f)
    (hrad : ∀ u v : Euc d, ‖u‖ = ‖v‖ → f u = f v) :
    Tendsto (fun N : ℕ => sSup {e : ℝ | ∃ x ∈ M, e = |((N : ℝ) / A) *
      (∫ z in {z ∈ M | geodesicDist M z x ≠ ⊤ ∧ (geodesicDist M z x).toReal < inj},
        f (microScale A d N • Φ.logCoord z x) ∂surfaceMeasure d M) - ∫ u : Euc d, f u ∂volume|})
      atTop (𝓝 0) := by
  have hinj := hΦ.inj_pos
  have hC := hΦ.C_pos
  have hgeod : ∀ x ∈ M, Measurable fun z => geodesicDist M z x := fun x hx =>
    𝔾.measurable_geodesicDist hM hx
  refine (𝔾.hasVolCharts hd hM).tendsto_radial_avg hd hA (fun z x => Φ.logCoord z x)
    (fun x => {z ∈ M | geodesicDist M z x ≠ ⊤ ∧ (geodesicDist M z x).toReal < inj})
    (fun x _ z hz => hz.1) (fun x hx => ?_) (fun x hx => Φ.measurable_logCoord hM hx)
    (fun x hx z hz => ?_) (ρ := min (inj / 2) (min 1 (1 / C))) (C := C) (by positivity)
    (fun x hx z hz hzx => ?_) f hf hfc hrad
  · have h1 : MeasurableSet {z : Euc m | geodesicDist M z x ≠ ⊤} :=
      (hgeod x hx) (measurableSet_singleton (⊤ : ℝ≥0∞)).compl
    exact hM.measurableSet.inter (h1.inter (measurableSet_lt (hgeod x hx).ennreal_toReal measurable_const))
  · rw [hΦ.norm_logCoord z hz.1 x hx hz.2.1 hz.2.2.le]
    exact (ENNReal.ofReal_le_iff_le_toReal hz.2.1).mp (ofReal_norm_sub_le_geodesicDist z x)
  · have h1 : ‖z - x‖ < inj / 2 := hzx.trans_le (min_le_left _ _)
    have h2 : ‖z - x‖ < 1 := hzx.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have h3 : C * ‖z - x‖ ≤ 1 := by
      have := hzx.trans_le ((min_le_right _ _).trans (min_le_right _ _))
      rw [lt_div_iff₀ hC] at this
      linarith
    obtain ⟨h4, h5⟩ := hΦ.chord_to_geod z hz x hx (by linarith)
    have hn := norm_nonneg (z - x)
    have h6 : C * ‖z - x‖ ^ 2 ≤ 1 := by
      calc C * ‖z - x‖ ^ 2 = (C * ‖z - x‖) * ‖z - x‖ := by ring
        _ ≤ 1 * 1 := by gcongr
        _ = 1 := one_mul 1
    have h7 : (geodesicDist M z x).toReal < inj := by nlinarith
    exact ⟨⟨hz, h4, h7⟩, by rw [hΦ.norm_logCoord z hz x hx h4 h7.le]; exact h5⟩

/-- A nonempty compact smooth submanifold of `ℝ^m` of dimension `d ≥ 1` on which the isometries of `ℝ^m`
that preserve it act transitively carries all data of `HomogeneousManifold`, for its surface measure, its
geodesic distance and the logarithmic coordinates of a field of orthonormal tangent frames. -/
theorem exists_homogeneousManifold (hd : 1 ≤ d) (hs : IsSmoothSubmanifold d M)
    (hh : IsExtrinsicallyHomogeneous M) (hc : IsCompact M) (hne : M.Nonempty) :
    ∃ (𝔾 : GraphSystem d M) (Φ : FrameField 𝔾) (H : HomogeneousManifold d m), H.carrier = M ∧
      H.volMeasure = surfaceMeasure d M ∧ H.vol = (surfaceMeasure d M M).toReal ∧
      H.geodDist = geodesicDist M ∧ H.invExp = Φ.logCoord ∧ H.tanProj = Φ.coord ∧
      IsInjRadius Φ H.injRadius H.chordGeodConst := by
  obtain ⟨𝔾⟩ := hs.nonempty_graphSystem hh hne
  have hM := hc.isClosed
  have hfin := 𝔾.isFiniteMeasure hd hc
  have hvc := 𝔾.hasVolCharts hd hM
  obtain ⟨Φ⟩ := 𝔾.nonempty_frameField hd hc hne
  obtain ⟨inj, C, hΦ⟩ := Φ.exists_isInjRadius
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨Γ⟩ := 𝔾.nonempty_graphData hM hx₀
  obtain ⟨Cu, hCu, hup⟩ := hvc.exists_measure_ball_le
  obtain ⟨cl, r₀, hcl, hr₀, hlow⟩ := hvc.exists_le_measure_ball
  have hpos := 𝔾.surfaceMeasure_pos hd hM ⟨x₀, hx₀⟩
  have hlt : surfaceMeasure d M M ≠ ⊤ := measure_ne_top _ _
  have hA : 0 < (surfaceMeasure d M M).toReal := ENNReal.toReal_pos hpos.ne' hlt
  have hinj := hΦ.inj_pos
  refine ⟨𝔾, Φ, {
    carrier := M
    isCompact := hc
    nonempty := ⟨x₀, hx₀⟩
    volMeasure := surfaceMeasure d M
    isFiniteMeasure := hfin
    vol_compl_zero := surfaceMeasure_compl hM
    vol := (surfaceMeasure d M M).toReal
    vol_pos := hA
    vol_eq := (ENNReal.ofReal_toReal hlt).symm
    extrinsic_homog := fun x hx y hy => by
      obtain ⟨T, hT, hxy⟩ := hh x hx y hy
      exact ⟨T, hT, hxy, map_surfaceMeasure hM T hT⟩
    geodDist := geodesicDist M
    geodDist_self := fun x hx => geodesicDist_self hx
    geodDist_symm := fun x _ y _ => geodesicDist_comm x y
    geodDist_triangle := fun x _ y _ z _ => geodesicDist_triangle x y z
    norm_le_geodDist := fun x _ y _ h =>
      (ENNReal.ofReal_le_iff_le_toReal h).mp (ofReal_norm_sub_le_geodesicDist x y)
    ahlforsUpperConst := Cu
    ahlforsLowerConst := cl
    ahlforsRadius := r₀
    ahlforsUpperConst_pos := hCu
    ahlforsLowerConst_pos := hcl
    ahlforsRadius_pos := hr₀
    ahlfors_upper := hup
    ahlfors_lower := hlow
    basePoint := x₀
    basePoint_mem := hx₀
    graphRadius := Γ.radius
    graphExtSep := Γ.sep
    graphConst := Γ.const
    graphRadius_pos := Γ.radius_pos
    graphExtSep_pos := Γ.sep_pos
    graphConst_pos := Γ.const_pos
    graphMap := Γ.map
    graphHeightSq := Γ.heightSq
    graphJac := Γ.jac
    graphMap_mem := Γ.map_mem
    graphMap_dist_sq := Γ.dist_sq
    graphHeightSq_nonneg := Γ.heightSq_nonneg
    graphHeightSq_bound := Γ.heightSq_bound
    graphJac_nonneg := Γ.jac_nonneg
    graphJac_bound := Γ.jac_bound
    graphExt_sep := Γ.ext_sep
    graph_change_of_vars := Γ.change_of_vars
    atlas := fun ε hε hε2 =>
      Classical.choice (hvc.nonempty_atlas hd hc ⟨x₀, hx₀⟩ 𝔾.exists_short_path hε hε2)
    shortChordRadius := inj
    chordGeodConst := C
    injRadius := inj
    shortChordRadius_pos := hinj
    chordGeodConst_pos := hΦ.C_pos
    injRadius_pos := hinj
    invExp := Φ.logCoord
    tanProj := Φ.coord
    chord_to_geod := hΦ.chord_to_geod
    invExp_norm := hΦ.norm_logCoord
    invExp_tanProj := hΦ.logCoord_sub
    invExp_self := fun x _ => Φ.logCoord_self x
    invExp_measurable := fun x hx => Φ.measurable_logCoord hM hx
    geodDist_measurable := fun x hx => 𝔾.measurable_geodesicDist hM hx
    normal_coord_radial_avg := fun f hf hfc hrad => Φ.radial_avg hd hM hfin hΦ hA f hf hfc hrad
    normal_coord_shift_invariance := fun v L hL => Φ.shift_invariance hd hc hfin hΦ hA v L hL
    normal_coord_recenter := fun b T hb hT => Φ.recenter hd hΦ hA b T hb hT },
    rfl, rfl, rfl, rfl, rfl, rfl, hΦ⟩

end SphericalCrystallization
