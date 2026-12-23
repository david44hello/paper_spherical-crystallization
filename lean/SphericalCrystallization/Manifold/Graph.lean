-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SphericalCrystallization.Manifold.Defs
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Normed.Affine.MazurUlam
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-! # Smooth homogeneous submanifolds are graphs over their tangent spaces -/

public section

namespace SphericalCrystallization

open scoped Topology ENNReal ContDiff
open MeasureTheory Filter

/-- Tangent coordinates have norm at most the ambient displacement. -/
private lemma norm_le_of_graph_inner {d m : ℕ}
    (ι : Euc d →ₗᵢ[ℝ] Euc m) {v : Euc d} {z : Euc m}
    (h : ∀ u : Euc d, @inner ℝ _ _ (ι u) z = @inner ℝ _ _ u v) :
    ‖v‖ ≤ ‖z‖ := by
  by_cases hv : v = 0
  · simpa only [hv, norm_zero] using norm_nonneg z
  · have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hmul : ‖v‖ * ‖v‖ ≤ ‖v‖ * ‖z‖ := by
      calc
        ‖v‖ * ‖v‖ = @inner ℝ _ _ v v := by
          rw [real_inner_self_eq_norm_sq, pow_two]
        _ = @inner ℝ _ _ (ι v) z := (h v).symm
        _ ≤ ‖ι v‖ * ‖z‖ := real_inner_le_norm _ _
        _ = ‖v‖ * ‖z‖ := by rw [ι.norm_map]
    nlinarith

/-- A normalized tangent parametrization on an open neighborhood can be restricted to
a ball that also captures every sufficiently short ambient displacement. -/
private lemma isGraphAt_of_normalized_local_graph {d m : ℕ}
    {M : Set (Euc m)} {U : Set (Euc d)} {K : ℝ} {x : Euc m}
    {ι : Euc d →ₗᵢ[ℝ] Euc m} {G : Euc d → Euc m}
    (hU : IsOpen U) (hzero : (0 : Euc d) ∈ U)
    (hGzero : G 0 = x)
    (hGcont : ContDiffOn ℝ ∞ G U)
    (hGderiv : fderiv ℝ G 0 = ι.toContinuousLinearMap)
    (hinner : ∀ v ∈ U, ∀ u : Euc d,
      @inner ℝ _ _ (ι u) (G v - x) = @inner ℝ _ _ u v)
    (hlip : ∀ v ∈ U, ∀ w ∈ U,
      ‖fderiv ℝ G v - fderiv ℝ G w‖ ≤ K * ‖v - w‖)
    (hopen : ∀ W ⊆ U, IsOpen W →
      ∃ V, IsOpen V ∧ G '' W = M ∩ V) :
    ∃ r : ℝ, 0 < r ∧ IsGraphAt M r K x ι G := by
  obtain ⟨s, hs, hsU⟩ := Metric.isOpen_iff.mp hU 0 hzero
  obtain ⟨V, hV, hImage⟩ :=
    hopen (Metric.ball (0 : Euc d) s) hsU Metric.isOpen_ball
  have hxV : x ∈ V := by
    have hxImage : G 0 ∈ M ∩ V := by
      rw [← hImage]
      exact ⟨0, Metric.mem_ball_self hs, rfl⟩
    simpa only [hGzero] using hxImage.2
  obtain ⟨t, ht, htV⟩ := Metric.isOpen_iff.mp hV x hxV
  let r : ℝ := min s t
  have hr : 0 < r := lt_min hs ht
  have hrs : r ≤ s := min_le_left s t
  have hrt : r ≤ t := min_le_right s t
  have hball_s :
      Metric.ball (0 : Euc d) r ⊆ Metric.ball (0 : Euc d) s :=
    Metric.ball_subset_ball hrs
  have hball_U : Metric.ball (0 : Euc d) r ⊆ U := hball_s.trans hsU
  refine ⟨r, hr, {
    map_zero := hGzero
    mem := ?_
    inner_eq := ?_
    contDiffOn := hGcont.mono hball_U
    fderiv_zero := hGderiv
    fderiv_lip := ?_
    surj := ?_
    open_image := ?_
  }⟩
  · intro v hv
    have hgv : G v ∈ G '' Metric.ball (0 : Euc d) s :=
      ⟨v, hball_s hv, rfl⟩
    rw [hImage] at hgv
    exact hgv.1
  · intro v hv u
    exact hinner v (hball_U hv) u
  · intro v hv w hw
    exact hlip v (hball_U hv) w (hball_U hw)
  · intro y hy hyr
    have hyV : y ∈ V := by
      apply htV
      change dist y x < t
      rw [dist_eq_norm]
      exact lt_of_lt_of_le hyr hrt
    have hyImage : y ∈ G '' Metric.ball (0 : Euc d) s := by
      rw [hImage]
      exact ⟨hy, hyV⟩
    obtain ⟨v, hv, hvy⟩ := hyImage
    have hvnorm : ‖v‖ ≤ ‖y - x‖ := by
      have hcoord := norm_le_of_graph_inner ι (hinner v (hsU hv))
      simpa only [hvy] using hcoord
    refine ⟨v, ?_, hvy⟩
    change dist v 0 < r
    simpa only [dist_zero_right] using lt_of_le_of_lt hvnorm hyr
  · intro W hW hWo
    exact hopen W (hW.trans hball_U) hWo

/-- The range of an injective linear map has an orthonormal parametrization. -/
private lemma exists_linearIsometry_range {d m : ℕ}
    (L : Euc d →L[ℝ] Euc m) (hL : Function.Injective L) :
    ∃ ι : Euc d →ₗᵢ[ℝ] Euc m,
      LinearMap.range ι.toLinearMap = LinearMap.range L.toLinearMap := by
  classical
  let T : Submodule ℝ (Euc m) := LinearMap.range L.toLinearMap
  have hdim : Module.finrank ℝ T = d := by
    simpa [T] using
      (LinearMap.finrank_range_of_inj (f := L.toLinearMap) hL)
  let b : OrthonormalBasis (Fin d) ℝ T :=
    (stdOrthonormalBasis ℝ T).reindex (finCongr hdim)
  let e : Euc d ≃ₗᵢ[ℝ] T := b.repr.symm
  let ι : Euc d →ₗᵢ[ℝ] Euc m :=
    { toLinearMap := T.subtype.comp e.toLinearEquiv.toLinearMap
      norm_map' := fun v => e.norm_map v }
  refine ⟨ι, ?_⟩
  ext y
  constructor
  · rintro ⟨v, rfl⟩
    exact (e v).property
  · intro hy
    refine ⟨e.symm ⟨y, hy⟩, ?_⟩
    change ((e (e.symm ⟨y, hy⟩) : T) : Euc m) = y
    rw [e.apply_symm_apply]

/-- The adjoint of a linear isometry is its inverse on its image. -/
private lemma adjoint_apply_linearIsometry {d m : ℕ}
    (ι : Euc d →ₗᵢ[ℝ] Euc m) (v : Euc d) :
    ContinuousLinearMap.adjoint ι.toContinuousLinearMap (ι v) = v := by
  apply ext_inner_left ℝ
  intro u
  rw [ContinuousLinearMap.adjoint_inner_right]
  exact ι.inner_map_map u v

/-- Tangent projection is injective on the tangent space. -/
private lemma eq_of_adjoint_eq_of_mem_range {d m : ℕ}
    (ι : Euc d →ₗᵢ[ℝ] Euc m) {z w : Euc m}
    (hz : z ∈ LinearMap.range ι.toLinearMap)
    (hw : w ∈ LinearMap.range ι.toLinearMap)
    (h : ContinuousLinearMap.adjoint ι.toContinuousLinearMap z =
      ContinuousLinearMap.adjoint ι.toContinuousLinearMap w) :
    z = w := by
  obtain ⟨v, rfl⟩ := hz
  obtain ⟨u, rfl⟩ := hw
  change ContinuousLinearMap.adjoint ι.toContinuousLinearMap (ι v) =
    ContinuousLinearMap.adjoint ι.toContinuousLinearMap (ι u) at h
  rw [adjoint_apply_linearIsometry, adjoint_apply_linearIsometry] at h
  exact congrArg ι h

/-- An invertible derivative gives a local homeomorphism with the prescribed forward map. -/
private lemma exists_local_inverse_homeomorph {d : ℕ}
    {F : Euc d → Euc d} {a : Euc d}
    (e : Euc d ≃L[ℝ] Euc d)
    (hF : ContDiffAt ℝ ∞ F a)
    (hDF : HasFDerivAt F (e : Euc d →L[ℝ] Euc d) a) :
    ∃ f : OpenPartialHomeomorph (Euc d) (Euc d),
      (f : Euc d → Euc d) = F ∧ a ∈ f.source := by
  refine ⟨hF.toOpenPartialHomeomorph F hDF (by simp), rfl, ?_⟩
  exact hF.mem_toOpenPartialHomeomorph_source hDF (by simp)

/-- A smooth map with injective derivative between equal-dimensional Euclidean spaces
has a smooth local inverse, with open images contained in the prescribed source. -/
private lemma exists_smooth_local_inverse {d : ℕ}
    {U : Set (Euc d)} {F : Euc d → Euc d} {a : Euc d}
    (hU : IsOpen U) (ha : a ∈ U)
    (hF : ContDiffOn ℝ ∞ F U) (hFa : F a = 0)
    (hDF : Function.Injective (fderiv ℝ F a)) :
    ∃ (V : Set (Euc d)) (g : Euc d → Euc d),
      IsOpen V ∧ (0 : Euc d) ∈ V ∧
      g 0 = a ∧
      ContDiffOn ℝ ∞ g V ∧
      (∀ v ∈ V, F (g v) = v) ∧
      (fderiv ℝ F a).comp (fderiv ℝ g 0) =
        ContinuousLinearMap.id ℝ (Euc d) ∧
      (∀ W ⊆ V, IsOpen W → IsOpen (g '' W) ∧ g '' W ⊆ U) := by
  classical
  have hsurj : Function.Surjective (fderiv ℝ F a) := by
    first
    | exact LinearMap.surjective_of_injective
        (f := (fderiv ℝ F a).toLinearMap) hDF
    | exact FiniteDimensional.surjective_of_injective
        (f := (fderiv ℝ F a).toLinearMap) hDF
  let e : Euc d ≃L[ℝ] Euc d :=
    (LinearEquiv.ofBijective (fderiv ℝ F a).toLinearMap
      ⟨hDF, hsurj⟩).toContinuousLinearEquiv
  have he : (e : Euc d →L[ℝ] Euc d) = fderiv ℝ F a := rfl
  have hFat : ContDiffAt ℝ ∞ F a :=
    hF.contDiffAt (hU.mem_nhds ha)
  have hFda : HasFDerivAt F (fderiv ℝ F a) a :=
    (hFat.differentiableAt (by simp)).hasFDerivAt
  have hDFe : HasFDerivAt F (e : Euc d →L[ℝ] Euc d) a := by
    simpa only [he] using hFda
  obtain ⟨f, hf, haSource⟩ :=
    exists_local_inverse_homeomorph e hFat hDFe
  have hDCont : ContDiffAt ℝ 1 (fderiv ℝ F) a := by
    first
    | exact hFat.fderiv_right ℝ (by simp)
    | exact hFat.fderiv_right (by simp)
  have heNhds :
      {A : Euc d →L[ℝ] Euc d |
        ∃ b : Euc d ≃L[ℝ] Euc d, (b : Euc d →L[ℝ] Euc d) = A} ∈
        𝓝 (fderiv ℝ F a) := by
    rw [← he]
    exact e.nhds
  have hInvN :
      {u : Euc d |
        ∃ b : Euc d ≃L[ℝ] Euc d,
          (b : Euc d →L[ℝ] Euc d) = fderiv ℝ F u} ∈ 𝓝 a :=
    hDCont.continuousAt.preimage_mem_nhds heNhds
  obtain ⟨W, hWsub, hWopen, haW⟩ :=
    mem_nhds_iff.mp (inter_mem (hU.mem_nhds ha) hInvN)
  let V : Set (Euc d) := f.target ∩ f.symm ⁻¹' W
  have hV : IsOpen V :=
    f.isOpen_inter_preimage_symm hWopen
  have hfa0 : f a = 0 := by
    change (f : Euc d → Euc d) a = 0
    rw [hf, hFa]
  have hleft : f.symm 0 = a := by
    rw [← hfa0]
    exact f.left_inv haSource
  have hzero : (0 : Euc d) ∈ V := by
    change (0 : Euc d) ∈ f.target ∧ f.symm 0 ∈ W
    constructor
    · simpa only [hfa0] using f.map_source haSource
    · rw [hleft]
      exact haW
  have hgcont : ContDiffOn ℝ ∞ (f.symm : Euc d → Euc d) V := by
    intro v hv
    obtain ⟨ev, hev⟩ := (hWsub hv.2).2
    have hFvat : ContDiffAt ℝ ∞ F (f.symm v) :=
      hF.contDiffAt (hU.mem_nhds (hWsub hv.2).1)
    have hdv :
        HasFDerivAt (f : Euc d → Euc d)
          (ev : Euc d →L[ℝ] Euc d) (f.symm v) := by
      rw [hf, hev]
      exact (hFvat.differentiableAt (by simp)).hasFDerivAt
    have hfvat : ContDiffAt ℝ ∞ (f : Euc d → Euc d) (f.symm v) := by
      rw [hf]
      exact hFvat
    exact (f.contDiffAt_symm hv.1 hdv hfvat).contDiffWithinAt
  have hright : ∀ v ∈ V, F (f.symm v) = v := by
    intro v hv
    rw [← hf]
    exact f.right_inv hv.1
  have hdg :
      HasFDerivAt (f.symm : Euc d → Euc d) (fderiv ℝ f.symm 0) 0 :=
    ((hgcont.contDiffAt (hV.mem_nhds hzero)).differentiableAt
      (by simp)).hasFDerivAt
  have hcompder :
      HasFDerivAt (fun v => F (f.symm v))
        ((fderiv ℝ F a).comp (fderiv ℝ f.symm 0)) 0 := by
    have hFdg : HasFDerivAt F (fderiv ℝ F a) (f.symm 0) := by
      rw [hleft]
      exact hFda
    exact hFdg.comp 0 hdg
  have hid :
      (fun v => F (f.symm v)) =ᶠ[𝓝 (0 : Euc d)] (fun v => v) := by
    filter_upwards [hV.mem_nhds hzero] with v hv
    exact hright v hv
  have hderiv_eq :
      (fderiv ℝ F a).comp (fderiv ℝ f.symm 0) =
        ContinuousLinearMap.id ℝ (Euc d) := by
    have hidDer :
        HasFDerivAt (fun v : Euc d => v)
          ((fderiv ℝ F a).comp (fderiv ℝ f.symm 0)) 0 := by
      first
      | exact hcompder.congr_of_eventuallyEq hid
      | exact hcompder.congr_of_eventuallyEq hid.symm
    exact hidDer.unique (hasFDerivAt_id (0 : Euc d))
  refine ⟨V, f.symm, hV, hzero, hleft, hgcont, hright, hderiv_eq, ?_⟩
  intro A hA hAopen
  refine ⟨f.symm.isOpen_image_of_subset_source hAopen
    (fun v hv => (hA hv).1), ?_⟩
  rintro u ⟨v, hv, rfl⟩
  exact (hWsub (hA hv).2).1

/-- An immersion with relatively open images admits smooth normalized tangent coordinates. -/
private lemma exists_normalized_smooth_local_graph {d m : ℕ}
    {M : Set (Euc m)} {U : Set (Euc d)} {φ : Euc d → Euc m} {u₀ : Euc d}
    (hU : IsOpen U) (hu₀ : u₀ ∈ U)
    (hφ : ContDiffOn ℝ ∞ φ U)
    (hderiv : Function.Injective (fderiv ℝ φ u₀))
    (hopen : ∀ W ⊆ U, IsOpen W →
      ∃ V, IsOpen V ∧ φ '' W = M ∩ V) :
    ∃ (V : Set (Euc d))
      (ι : Euc d →ₗᵢ[ℝ] Euc m) (G : Euc d → Euc m),
      IsOpen V ∧ (0 : Euc d) ∈ V ∧
      G 0 = φ u₀ ∧
      ContDiffOn ℝ ∞ G V ∧
      fderiv ℝ G 0 = ι.toContinuousLinearMap ∧
      (∀ v ∈ V, ∀ u : Euc d,
        @inner ℝ _ _ (ι u) (G v - φ u₀) = @inner ℝ _ _ u v) ∧
      (∀ W ⊆ V, IsOpen W →
        ∃ A, IsOpen A ∧ G '' W = M ∩ A) := by
  let L : Euc d →L[ℝ] Euc m := fderiv ℝ φ u₀
  obtain ⟨ι, hι⟩ := exists_linearIsometry_range L hderiv
  let P : Euc m →L[ℝ] Euc d :=
    ContinuousLinearMap.adjoint ι.toContinuousLinearMap
  let F : Euc d → Euc d := fun u => P (φ u - φ u₀)
  have hφder : HasFDerivAt φ L u₀ :=
    ((hφ.contDiffAt (hU.mem_nhds hu₀)).differentiableAt (by simp)).hasFDerivAt
  have hFder : HasFDerivAt F (P.comp L) u₀ :=
    P.hasFDerivAt.comp u₀ (hφder.sub_const (φ u₀))
  have hFcont : ContDiffOn ℝ ∞ F U :=
    P.contDiff.comp_contDiffOn (hφ.sub contDiffOn_const)
  have hFzero : F u₀ = 0 := by
    simp [F]
  have hFinj : Function.Injective (fderiv ℝ F u₀) := by
    rw [hFder.fderiv]
    intro v w hvw
    apply hderiv
    apply eq_of_adjoint_eq_of_mem_range ι
    · rw [hι]
      exact ⟨v, rfl⟩
    · rw [hι]
      exact ⟨w, rfl⟩
    · exact hvw
  obtain ⟨V, g, hV, hzero, hgzero, hgcont, hgF, hgderiv, hgopen⟩ :=
    exists_smooth_local_inverse hU hu₀ hFcont hFzero hFinj
  have hgVU : g '' V ⊆ U :=
    (hgopen V (fun _ hv => hv) hV).2
  have hgU : Set.MapsTo g V U := by
    intro v hv
    exact hgVU ⟨v, hv, rfl⟩
  let G : Euc d → Euc m := fun v => φ (g v)
  have hGcont : ContDiffOn ℝ ∞ G V :=
    hφ.comp hgcont hgU
  have hgdiff : HasFDerivAt g (fderiv ℝ g 0) 0 :=
    ((hgcont.contDiffAt (hV.mem_nhds hzero)).differentiableAt (by simp)).hasFDerivAt
  have hGder : HasFDerivAt G (L.comp (fderiv ℝ g 0)) 0 := by
    have hφg : HasFDerivAt φ L (g 0) := by
      rw [hgzero]
      exact hφder
    exact hφg.comp 0 hgdiff
  have hGderiv : fderiv ℝ G 0 = ι.toContinuousLinearMap := by
    rw [hGder.fderiv]
    apply ContinuousLinearMap.ext
    intro v
    apply eq_of_adjoint_eq_of_mem_range ι
    · rw [hι]
      exact ⟨(fderiv ℝ g 0) v, rfl⟩
    · exact ⟨v, rfl⟩
    · have hv :=
        congrArg (fun A : Euc d →L[ℝ] Euc d => A v) hgderiv
      rw [hFder.fderiv] at hv
      change P (L (fderiv ℝ g 0 v)) = v at hv
      change P (L (fderiv ℝ g 0 v)) = P (ι v)
      exact hv.trans (adjoint_apply_linearIsometry ι v).symm
  refine ⟨V, ι, G, hV, hzero, ?_, hGcont, hGderiv, ?_, ?_⟩
  · change φ (g 0) = φ u₀
    rw [hgzero]
  · intro v hv u
    calc
      @inner ℝ _ _ (ι u) (G v - φ u₀) =
          @inner ℝ _ _ u (P (G v - φ u₀)) :=
        (ContinuousLinearMap.adjoint_inner_right
          ι.toContinuousLinearMap u (G v - φ u₀)).symm
      _ = @inner ℝ _ _ u v := by
        change @inner ℝ _ _ u (F (g v)) = @inner ℝ _ _ u v
        rw [hgF v hv]
  · intro W hW hWo
    obtain ⟨hWgopen, hWgU⟩ := hgopen W hW hWo
    obtain ⟨A, hA, hAe⟩ := hopen (g '' W) hWgU hWgopen
    refine ⟨A, hA, ?_⟩
    simpa only [Set.image_image, Function.comp_def, G] using hAe

/-- A smooth local immersion whose open images are relatively open admits normalized
tangent coordinates with locally Lipschitz derivative. -/
private lemma exists_normalized_local_graph {d m : ℕ}
    {M : Set (Euc m)} {U : Set (Euc d)} {φ : Euc d → Euc m} {u₀ : Euc d}
    (hU : IsOpen U) (hu₀ : u₀ ∈ U)
    (hφ : ContDiffOn ℝ ∞ φ U)
    (hderiv : Function.Injective (fderiv ℝ φ u₀))
    (hopen : ∀ W ⊆ U, IsOpen W →
      ∃ V, IsOpen V ∧ φ '' W = M ∩ V) :
    ∃ (V : Set (Euc d)) (K : ℝ)
      (ι : Euc d →ₗᵢ[ℝ] Euc m) (G : Euc d → Euc m),
      IsOpen V ∧ (0 : Euc d) ∈ V ∧ 0 < K ∧
      G 0 = φ u₀ ∧
      ContDiffOn ℝ ∞ G V ∧
      fderiv ℝ G 0 = ι.toContinuousLinearMap ∧
      (∀ v ∈ V, ∀ u : Euc d,
        @inner ℝ _ _ (ι u) (G v - φ u₀) = @inner ℝ _ _ u v) ∧
      (∀ v ∈ V, ∀ w ∈ V,
        ‖fderiv ℝ G v - fderiv ℝ G w‖ ≤ K * ‖v - w‖) ∧
      (∀ W ⊆ V, IsOpen W →
        ∃ A, IsOpen A ∧ G '' W = M ∩ A) := by
  obtain ⟨V, ι, G, hV, hzero, hGzero, hGcont, hGderiv, hGinner, hGopen⟩ :=
    exists_normalized_smooth_local_graph hU hu₀ hφ hderiv hopen
  have hDG : ContDiffAt ℝ 1 (fderiv ℝ G) (0 : Euc d) := by
    first
    | exact (hGcont.contDiffAt (hV.mem_nhds hzero)).fderiv_right ℝ (by simp)
    | exact (hGcont.contDiffAt (hV.mem_nhds hzero)).fderiv_right (by simp)
  obtain ⟨C, s, hs, hC⟩ := hDG.exists_lipschitzOnWith
  obtain ⟨W, hW, hWo, hzeroW⟩ :=
    mem_nhds_iff.mp (inter_mem hs (hV.mem_nhds hzero))
  refine ⟨W, (C : ℝ) + 1, ι, G, hWo, hzeroW, ?_, hGzero,
    hGcont.mono (fun v hv => (hW hv).2), hGderiv, ?_, ?_, ?_⟩
  · exact add_pos_of_nonneg_of_pos C.coe_nonneg zero_lt_one
  · intro v hv u
    exact hGinner v (hW hv).2 u
  · intro v hv w hw
    have hbound :
        ‖fderiv ℝ G v - fderiv ℝ G w‖ ≤ (C : ℝ) * ‖v - w‖ := by
      first
      | simpa only [dist_eq_norm] using
          hC.dist_le_mul (hW hv).1 (hW hw).1
      | simpa only [dist_eq_norm] using
          hC.dist_le_mul v (hW hv).1 w (hW hw).1
      | exact hC.norm_sub_le (hW hv).1 (hW hw).1
      | exact hC.norm_sub_le v (hW hv).1 w (hW hw).1
    nlinarith [norm_nonneg (v - w)]
  · intro A hA hAo
    exact hGopen A (fun v hv => (hW (hA hv)).2) hAo

/-- A smooth submanifold is a graph over its tangent space near each of its points. -/
theorem IsSmoothSubmanifold.exists_isGraphAt {d m : ℕ} {M : Set (Euc m)} (hM : IsSmoothSubmanifold d M)
    {x : Euc m} (hx : x ∈ M) :
    ∃ (r K : ℝ) (ι : Euc d →ₗᵢ[ℝ] Euc m) (G : Euc d → Euc m), 0 < r ∧ 0 < K ∧ IsGraphAt M r K x ι G := by
  obtain ⟨U, φ, hU, hxφ, hφ, _hinj, hImm, hopen⟩ := hM x hx
  obtain ⟨u₀, hu₀, hu₀x⟩ := hxφ
  obtain ⟨V, K, ι, G, hV, hzero, hK, hGzero, hGcont, hGderiv, hGinner,
    hGlip, hGopen⟩ :=
    exists_normalized_local_graph hU hu₀ hφ (hImm u₀ hu₀) hopen
  obtain ⟨r, hr, hgraph⟩ :=
    isGraphAt_of_normalized_local_graph hV hzero hGzero hGcont hGderiv
      hGinner hGlip hGopen
  refine ⟨r, K, ι, G, hr, hK, ?_⟩
  simpa only [hu₀x] using hgraph

/-- Differences under an ambient isometry are given by a linear isometry equivalence. -/
private lemma isometryEquiv_linearPart {m : ℕ} (T : Euc m ≃ᵢ Euc m) :
    ∃ L : Euc m ≃ₗᵢ[ℝ] Euc m, ∀ y z : Euc m, L (y - z) = T y - T z := by
  let S : Euc m ≃ᵢ Euc m :=
    { toEquiv :=
        { toFun := fun y => T y - T 0
          invFun := fun y => T.symm (y + T 0)
          left_inv := by
            intro y
            simp
          right_inv := by
            intro y
            simp }
      isometry_toFun := by
        intro y z
        change edist (T y - T 0) (T z - T 0) = edist y z
        simpa only [edist_sub_right] using T.isometry y z }
  have hS : S 0 = 0 := by
    change T 0 - T 0 = 0
    exact sub_self _
  let L := S.toRealLinearIsometryEquivOfMapZero hS
  have hL : ∀ y : Euc m, L y = T y - T 0 := by
    intro y
    change S.toRealLinearIsometryEquivOfMapZero hS y = T y - T 0
    rw [IsometryEquiv.coe_toRealLinearIsometryEquivOfMapZero]
    rfl
  refine ⟨L, ?_⟩
  intro y z
  rw [map_sub, hL y, hL z]
  abel

/-- Postcomposition by an affine isometry transports the total derivative, even at points
where the original function is not differentiable. -/
private lemma isometryEquiv_fderiv_comp {d m : ℕ} (T : Euc m ≃ᵢ Euc m)
    (L : Euc m ≃ₗᵢ[ℝ] Euc m)
    (hL : ∀ y z : Euc m, L (y - z) = T y - T z)
    (G : Euc d → Euc m) (v : Euc d) :
    fderiv ℝ (fun u => T (G u)) v =
      L.toContinuousLinearEquiv.toContinuousLinearMap.comp (fderiv ℝ G v) := by
  have hfun : (fun u => T (G u)) = (fun u => L (G u) + T 0) := by
    funext u
    have heq := hL (G u) 0
    rw [sub_zero] at heq
    exact (eq_sub_iff_add_eq.mp heq).symm
  rw [hfun, fderiv_add_const]
  by_cases hG : DifferentiableAt ℝ G v
  · exact
      (L.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp v
        hG.hasFDerivAt).fderiv
  · have hnot : ¬ DifferentiableAt ℝ (fun u => L (G u)) v := by
      intro hc
      apply hG
      have hc' : DifferentiableAt ℝ (fun u => L.symm (L (G u))) v :=
        L.symm.toContinuousLinearEquiv.toContinuousLinearMap.differentiableAt.comp v hc
      simpa only [L.symm_apply_apply] using hc'
    rw [fderiv_zero_of_not_differentiableAt hnot,
      fderiv_zero_of_not_differentiableAt hG]
    simp

/-- Postcomposition by a linear isometry equivalence preserves the operator norm. -/
private lemma linearIsometryEquiv_norm_comp {d m : ℕ}
    (L : Euc m ≃ₗᵢ[ℝ] Euc m) (A : Euc d →L[ℝ] Euc m) :
    ‖L.toContinuousLinearEquiv.toContinuousLinearMap.comp A‖ = ‖A‖ := by
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) ?_
    intro v
    change ‖L (A v)‖ ≤ ‖A‖ * ‖v‖
    rw [L.norm_map]
    exact A.le_opNorm v
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) ?_
    intro v
    calc
      ‖A v‖ = ‖(L.toContinuousLinearEquiv.toContinuousLinearMap.comp A) v‖ :=
        (L.norm_map (A v)).symm
      _ ≤ ‖L.toContinuousLinearEquiv.toContinuousLinearMap.comp A‖ * ‖v‖ :=
        (L.toContinuousLinearEquiv.toContinuousLinearMap.comp A).le_opNorm v

/-- An isometry that preserves `M` takes graphs to graphs. -/
theorem IsGraphAt.image_isometry {d m : ℕ} {M : Set (Euc m)} {r K : ℝ} {x : Euc m}
    {ι : Euc d →ₗᵢ[ℝ] Euc m} {G : Euc d → Euc m} (h : IsGraphAt M r K x ι G) (T : Euc m ≃ᵢ Euc m)
    (hT : T '' M = M) : ∃ ι' : Euc d →ₗᵢ[ℝ] Euc m, IsGraphAt M r K (T x) ι' (fun v => T (G v)) := by
  obtain ⟨L, hL⟩ := isometryEquiv_linearPart T
  have hmap : ∀ y ∈ M, T y ∈ M := by
    intro y hy
    rw [← hT]
    exact ⟨y, hy, rfl⟩
  have hinv : ∀ y ∈ M, T.symm y ∈ M := by
    intro y hy
    rw [← hT] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    simpa only [T.symm_apply_apply] using hz
  have hfun : (fun v => T (G v)) = (fun v => L (G v) + T 0) := by
    funext v
    have heq := hL (G v) 0
    rw [sub_zero] at heq
    exact (eq_sub_iff_add_eq.mp heq).symm
  have hderiv (v : Euc d) :
      fderiv ℝ (fun u => T (G u)) v =
        L.toContinuousLinearEquiv.toContinuousLinearMap.comp (fderiv ℝ G v) :=
    isometryEquiv_fderiv_comp T L hL G v
  refine ⟨L.toLinearIsometry.comp ι, {
    map_zero := congrArg T h.map_zero
    mem := ?_
    inner_eq := ?_
    contDiffOn := ?_
    fderiv_zero := ?_
    fderiv_lip := ?_
    surj := ?_
    open_image := ?_
  }⟩
  · intro v hv
    exact hmap (G v) (h.mem v hv)
  · intro v hv u
    change @inner ℝ _ _ (L (ι u)) (T (G v) - T x) = @inner ℝ _ _ u v
    rw [← hL (G v) x, L.inner_map_map]
    exact h.inner_eq v hv u
  · rw [hfun]
    exact
      (L.toContinuousLinearEquiv.contDiff.comp_contDiffOn h.contDiffOn).add
        contDiffOn_const
  · rw [hderiv 0, h.fderiv_zero]
    rfl
  · intro v hv w hw
    calc
      ‖fderiv ℝ (fun u => T (G u)) v - fderiv ℝ (fun u => T (G u)) w‖ =
          ‖L.toContinuousLinearEquiv.toContinuousLinearMap.comp
            (fderiv ℝ G v - fderiv ℝ G w)‖ := by
              rw [hderiv v, hderiv w]
              congr 1
              ext u
              simp
      _ = ‖fderiv ℝ G v - fderiv ℝ G w‖ :=
        linearIsometryEquiv_norm_comp L _
      _ ≤ K * ‖v - w‖ := h.fderiv_lip v hv w hw
  · intro y hy hyr
    have hnorm : ‖T.symm y - x‖ = ‖y - T x‖ := by
      simpa only [dist_eq_norm, T.apply_symm_apply] using
        (T.dist_eq (T.symm y) x).symm
    have hyr' : ‖T.symm y - x‖ < r := by
      rw [hnorm]
      exact hyr
    obtain ⟨v, hv, hv'⟩ := h.surj (T.symm y) (hinv y hy) hyr'
    refine ⟨v, hv, ?_⟩
    rw [hv', T.apply_symm_apply]
  · intro W hW hWo
    obtain ⟨V, hV, hVW⟩ := h.open_image W hW hWo
    refine ⟨T.symm ⁻¹' V, hV.preimage T.symm.continuous, ?_⟩
    ext y
    constructor
    · rintro ⟨v, hv, rfl⟩
      have hgv : G v ∈ M ∩ V := by
        rw [← hVW]
        exact ⟨v, hv, rfl⟩
      refine ⟨hmap (G v) hgv.1, ?_⟩
      change T.symm (T (G v)) ∈ V
      simpa only [T.symm_apply_apply] using hgv.2
    · intro hy
      have hpre : T.symm y ∈ G '' W := by
        rw [hVW]
        exact ⟨hinv y hy.1, hy.2⟩
      obtain ⟨v, hv, hv'⟩ := hpre
      refine ⟨v, hv, ?_⟩
      change T (G v) = y
      rw [hv', T.apply_symm_apply]

/-- In a homogeneous submanifold the radius and the constant can be the same at all points. -/
theorem IsSmoothSubmanifold.nonempty_graphSystem {d m : ℕ} {M : Set (Euc m)} (hM : IsSmoothSubmanifold d M)
    (hh : IsExtrinsicallyHomogeneous M) (hne : M.Nonempty) : Nonempty (GraphSystem d M) := by
  classical
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨r, K, ι₀, G₀, hr, hK, hgraph⟩ := hM.exists_isGraphAt hx₀
  have hcharts : ∀ x : Euc m,
      ∃ (ι : Euc d →ₗᵢ[ℝ] Euc m) (G : Euc d → Euc m),
        x ∈ M → IsGraphAt M r K x ι G := by
    intro x
    by_cases hx : x ∈ M
    · obtain ⟨T, hT, hTx⟩ := hh x₀ hx₀ x hx
      obtain ⟨ι', hι'⟩ := hgraph.image_isometry T hT
      refine ⟨ι', (fun v => T (G₀ v)), ?_⟩
      intro _
      simpa only [hTx] using hι'
    · exact ⟨ι₀, G₀, fun hx' => (hx hx').elim⟩
  refine ⟨{
    r := r
    K := K
    r_pos := hr
    K_pos := hK
    ι := fun x => Classical.choose (hcharts x)
    G := fun x => Classical.choose (Classical.choose_spec (hcharts x))
    spec := ?_
  }⟩
  intro x hx
  exact (Classical.choose_spec (Classical.choose_spec (hcharts x))) hx

end SphericalCrystallization
