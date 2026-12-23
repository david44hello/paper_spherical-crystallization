-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SphericalCrystallization.Manifold.Defs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-! # Tangent spaces of a graph system -/

public section

namespace SphericalCrystallization

open scoped Topology ENNReal ContDiff
open MeasureTheory Filter

variable {d m : ℕ} {M : Set (Euc m)}

theorem GraphSystem.inner_coord (𝔾 : GraphSystem d M) (x w : Euc m) (u : Euc d) :
    @inner ℝ _ _ u (𝔾.coord x w) = @inner ℝ _ _ (𝔾.ι x u) w :=
  ContinuousLinearMap.adjoint_inner_right _ _ _

theorem GraphSystem.inner_proj (𝔾 : GraphSystem d M) (x a b : Euc m) :
    @inner ℝ _ _ (𝔾.ι x (𝔾.coord x a)) b = @inner ℝ _ _ a (𝔾.ι x (𝔾.coord x b)) := by
  rw [← 𝔾.inner_coord, real_inner_comm, 𝔾.inner_coord, real_inner_comm]

theorem GraphSystem.norm_coord_le (𝔾 : GraphSystem d M) (x w : Euc m) : ‖𝔾.coord x w‖ ≤ ‖w‖ := by
  have h := (𝔾.coord x).le_opNorm w
  have h2 : ‖𝔾.coord x‖ ≤ 1 := by
    rw [GraphSystem.coord, LinearIsometryEquiv.norm_map]
    exact (𝔾.ι x).norm_toContinuousLinearMap_le
  nlinarith [norm_nonneg w]

theorem GraphSystem.coord_ι (𝔾 : GraphSystem d M) (x : Euc m) (u : Euc d) : 𝔾.coord x (𝔾.ι x u) = u := by
  refine ext_inner_left ℝ fun v => ?_
  rw [𝔾.inner_coord, LinearIsometry.inner_map_map]

theorem GraphSystem.coord_G_sub (𝔾 : GraphSystem d M) {x : Euc m} (hx : x ∈ M) {v : Euc d}
    (hv : v ∈ Metric.ball (0 : Euc d) 𝔾.r) : 𝔾.coord x (𝔾.G x v - x) = v := by
  refine ext_inner_left ℝ fun u => ?_
  rw [𝔾.inner_coord, (𝔾.spec x hx).inner_eq v hv u]

theorem GraphSystem.hasFDerivAt (𝔾 : GraphSystem d M) {x : Euc m} (hx : x ∈ M) {v : Euc d}
    (hv : v ∈ Metric.ball (0 : Euc d) 𝔾.r) : HasFDerivAt (𝔾.G x) (fderiv ℝ (𝔾.G x) v) v :=
  (((𝔾.spec x hx).contDiffOn.contDiffAt (Metric.isOpen_ball.mem_nhds hv)).differentiableAt
    (by simp)).hasFDerivAt

/-- Taylor's formula for the graphs. -/
theorem GraphSystem.norm_G_sub_le (𝔾 : GraphSystem d M) {x : Euc m} (hx : x ∈ M) {v w : Euc d}
    (hv : v ∈ Metric.ball (0 : Euc d) 𝔾.r) (hw : w ∈ Metric.ball (0 : Euc d) 𝔾.r) :
    ‖𝔾.G x w - 𝔾.G x v - fderiv ℝ (𝔾.G x) v (w - v)‖ ≤ 𝔾.K * ‖w - v‖ ^ 2 := by
  have hs : segment ℝ v w ⊆ Metric.ball (0 : Euc d) 𝔾.r := (convex_ball _ _).segment_subset hv hw
  have h := (convex_segment v w).norm_image_sub_le_of_norm_hasFDerivWithin_le' (f := 𝔾.G x)
    (f' := fun z => fderiv ℝ (𝔾.G x) z) (φ := fderiv ℝ (𝔾.G x) v) (C := 𝔾.K * ‖w - v‖)
    (fun z hz => (𝔾.hasFDerivAt hx (hs hz)).hasFDerivWithinAt)
    (fun z hz => ((𝔾.spec x hx).fderiv_lip z (hs hz) v hv).trans ?_)
    (left_mem_segment ℝ v w) (right_mem_segment ℝ v w)
  · rw [pow_two, ← mul_assoc]; exact h
  · have h1 := segment_subset_closedBall_left v w hz
    rw [Metric.mem_closedBall, dist_eq_norm, dist_eq_norm, norm_sub_rev v w] at h1
    exact mul_le_mul_of_nonneg_left h1 𝔾.K_pos.le

/-- Close points of `M` differ by a vector that is almost tangent. -/
theorem GraphSystem.norm_sub_ι_coord_le (𝔾 : GraphSystem d M) {x y : Euc m} (hx : x ∈ M) (hy : y ∈ M)
    (hxy : ‖y - x‖ < 𝔾.r) : ‖(y - x) - 𝔾.ι x (𝔾.coord x (y - x))‖ ≤ 𝔾.K * ‖y - x‖ ^ 2 := by
  obtain ⟨v, hv, rfl⟩ := (𝔾.spec x hx).surj y hy hxy
  have h0 : (0 : Euc d) ∈ Metric.ball (0 : Euc d) 𝔾.r := Metric.mem_ball_self 𝔾.r_pos
  have h := 𝔾.norm_G_sub_le hx h0 hv
  rw [(𝔾.spec x hx).fderiv_zero, (𝔾.spec x hx).map_zero, sub_zero] at h
  have hc := 𝔾.coord_G_sub hx hv
  have hn := 𝔾.norm_coord_le x (𝔾.G x v - x)
  rw [hc] at hn ⊢
  refine h.trans ?_
  have := 𝔾.K_pos
  gcongr

theorem GraphSystem.norm_normal_le_two (𝔾 : GraphSystem d M) (x w : Euc m) :
    ‖w - 𝔾.ι x (𝔾.coord x w)‖ ≤ 2 * ‖w‖ := by
  refine (norm_sub_le _ _).trans ?_
  rw [LinearIsometry.norm_map]
  linarith [𝔾.norm_coord_le x w]

/-- Unit tangent vectors at `y` are almost tangent at `x`. -/
theorem GraphSystem.norm_normal_le (𝔾 : GraphSystem d M) {x y : Euc m} (hx : x ∈ M) (hy : y ∈ M)
    (h1 : 4 * ‖x - y‖ < 𝔾.r) (h2 : 𝔾.K * ‖x - y‖ ≤ 1) (u : Euc d) :
    ‖𝔾.ι y u - 𝔾.ι x (𝔾.coord x (𝔾.ι y u))‖ ≤ 12 * 𝔾.K * ‖x - y‖ * ‖u‖ := by
  have hK := 𝔾.K_pos
  rcases eq_or_ne x y with rfl | hne
  · rw [𝔾.coord_ι]; simp
  rcases eq_or_ne u 0 with rfl | hu
  · simp
  set s := ‖x - y‖ with hs
  have hs0 : 0 < s := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hu0 : 0 < ‖u‖ := norm_pos_iff.mpr hu
  set v : Euc d := (s / ‖u‖) • u with hv
  have hvn : ‖v‖ = s := by
    rw [hv, norm_smul, Real.norm_of_nonneg (by positivity)]; field_simp
  have hvb : v ∈ Metric.ball (0 : Euc d) 𝔾.r := by rw [mem_ball_zero_iff, hvn]; linarith
  have h0 : (0 : Euc d) ∈ Metric.ball (0 : Euc d) 𝔾.r := Metric.mem_ball_self 𝔾.r_pos
  have hT := 𝔾.norm_G_sub_le hy h0 hvb
  rw [(𝔾.spec y hy).fderiv_zero, (𝔾.spec y hy).map_zero, sub_zero, hvn] at hT
  set p := 𝔾.G y v with hp
  have hpM : p ∈ M := (𝔾.spec y hy).mem v hvb
  set e := p - y - 𝔾.ι y v with he
  have hT' : ‖e‖ ≤ 𝔾.K * s ^ 2 := hT
  have hKs : 𝔾.K * s ^ 2 ≤ s := by nlinarith
  have hpx : ‖p - x‖ ≤ 3 * s := by
    have h3 : p - x = -(x - y) + 𝔾.ι y v + e := by rw [he]; abel
    rw [h3]
    refine (norm_add₃_le).trans ?_
    rw [norm_neg, LinearIsometry.norm_map, hvn]
    linarith
  have hN1 := 𝔾.norm_sub_ι_coord_le hx hpM (by linarith)
  have hN2 := 𝔾.norm_sub_ι_coord_le hx hy (by rw [norm_sub_rev]; linarith)
  have hN3 := 𝔾.norm_normal_le_two x e
  have hsum : 𝔾.ι y v - 𝔾.ι x (𝔾.coord x (𝔾.ι y v)) =
      ((p - x) - 𝔾.ι x (𝔾.coord x (p - x))) - ((y - x) - 𝔾.ι x (𝔾.coord x (y - x))) -
        (e - 𝔾.ι x (𝔾.coord x e)) := by
    have h4 : 𝔾.ι y v = (p - x) - (y - x) - e := by rw [he]; abel
    rw [h4]
    simp only [map_sub]
    abel
  have hv12 : ‖𝔾.ι y v - 𝔾.ι x (𝔾.coord x (𝔾.ι y v))‖ ≤ 12 * 𝔾.K * s ^ 2 := by
    rw [hsum]
    refine (norm_sub_le _ _).trans ?_
    have h5 := norm_sub_le ((p - x) - 𝔾.ι x (𝔾.coord x (p - x))) ((y - x) - 𝔾.ι x (𝔾.coord x (y - x)))
    have h6 : 𝔾.K * ‖p - x‖ ^ 2 ≤ 𝔾.K * (3 * s) ^ 2 := by gcongr
    rw [norm_sub_rev y x] at hN2
    nlinarith
  have hscale : 𝔾.ι y u - 𝔾.ι x (𝔾.coord x (𝔾.ι y u)) =
      (‖u‖ / s) • (𝔾.ι y v - 𝔾.ι x (𝔾.coord x (𝔾.ι y v))) := by
    have h7 : u = (‖u‖ / s) • v := by
      rw [hv, smul_smul]
      have : ‖u‖ / s * (s / ‖u‖) = 1 := by field_simp
      rw [this, one_smul]
    conv_lhs => rw [h7]
    simp only [map_smul, smul_sub]
  rw [hscale, norm_smul, Real.norm_of_nonneg (by positivity)]
  calc ‖u‖ / s * _ ≤ ‖u‖ / s * (12 * 𝔾.K * s ^ 2) := by gcongr
    _ = _ := by field_simp

/-- The tangent spaces at close points are close. -/
theorem GraphSystem.exists_norm_ι_sub_le (𝔾 : GraphSystem d M) :
    ∃ C ρ : ℝ, 0 < C ∧ 0 < ρ ∧ ∀ x ∈ M, ∀ y ∈ M, ‖x - y‖ < ρ → ∀ w : Euc m,
      ‖𝔾.ι x (𝔾.coord x w) - 𝔾.ι y (𝔾.coord y w)‖ ≤ C * ‖x - y‖ * ‖w‖ := by
  have hK := 𝔾.K_pos
  have hr := 𝔾.r_pos
  refine ⟨24 * 𝔾.K, min (𝔾.r / 4) (1 / 𝔾.K), by positivity, by positivity, fun x hx y hy hxy w => ?_⟩
  have h1 : 4 * ‖x - y‖ < 𝔾.r := by have := hxy.trans_le (min_le_left _ _); linarith
  have h2 : 𝔾.K * ‖x - y‖ ≤ 1 := by
    have := hxy.trans_le (min_le_right _ _)
    rw [lt_div_iff₀ hK] at this
    linarith
  have hA := fun u => 𝔾.norm_normal_le hx hy h1 h2 u
  have hB := fun u => 𝔾.norm_normal_le hy hx (by rwa [norm_sub_rev]) (by rwa [norm_sub_rev]) u
  have hsplit : 𝔾.ι x (𝔾.coord x w) - 𝔾.ι y (𝔾.coord y w) =
      𝔾.ι x (𝔾.coord x (w - 𝔾.ι y (𝔾.coord y w))) -
        (𝔾.ι y (𝔾.coord y w) - 𝔾.ι x (𝔾.coord x (𝔾.ι y (𝔾.coord y w)))) := by
    rw [map_sub, map_sub]; abel
  have hsecond : ‖𝔾.ι y (𝔾.coord y w) - 𝔾.ι x (𝔾.coord x (𝔾.ι y (𝔾.coord y w)))‖ ≤
      12 * 𝔾.K * ‖x - y‖ * ‖w‖ :=
    (hA _).trans (mul_le_mul_of_nonneg_left (𝔾.norm_coord_le y w) (by positivity))
  have hfirst : ‖𝔾.ι x (𝔾.coord x (w - 𝔾.ι y (𝔾.coord y w)))‖ ≤ 12 * 𝔾.K * ‖x - y‖ * ‖w‖ := by
    set a := 𝔾.ι x (𝔾.coord x (w - 𝔾.ι y (𝔾.coord y w))) with ha
    have haa : 𝔾.ι x (𝔾.coord x a) = a := by rw [ha, 𝔾.coord_ι]
    have h3 : ‖a‖ ^ 2 = @inner ℝ _ _ w (a - 𝔾.ι y (𝔾.coord y a)) := by
      rw [← real_inner_self_eq_norm_sq]
      nth_rewrite 1 [ha]
      rw [𝔾.inner_proj, haa, inner_sub_left, 𝔾.inner_proj, ← inner_sub_right]
    have h4 : ‖a - 𝔾.ι y (𝔾.coord y a)‖ ≤ 12 * 𝔾.K * ‖x - y‖ * ‖a‖ := by
      have h5 := hB (𝔾.coord x a)
      rw [haa, norm_sub_rev y x] at h5
      exact h5.trans (mul_le_mul_of_nonneg_left (𝔾.norm_coord_le x a) (by positivity))
    have h6 : ‖a‖ ^ 2 ≤ (12 * 𝔾.K * ‖x - y‖ * ‖w‖) * ‖a‖ := by
      rw [h3]
      calc _ ≤ ‖w‖ * ‖a - 𝔾.ι y (𝔾.coord y a)‖ := real_inner_le_norm _ _
        _ ≤ ‖w‖ * (12 * 𝔾.K * ‖x - y‖ * ‖a‖) := by gcongr
        _ = _ := by ring
    rcases (norm_nonneg a).eq_or_lt with h7 | h7
    · rw [← h7]; positivity
    · rw [pow_two] at h6
      exact le_of_mul_le_mul_right h6 h7
  rw [hsplit]
  refine (norm_sub_le _ _).trans ?_
  linarith

/-- The derivative of the graph over the tangent space at `x` maps into the tangent space at the image. -/
theorem GraphSystem.ι_coord_fderiv (𝔾 : GraphSystem d M) {x : Euc m} (hx : x ∈ M) {v : Euc d}
    (hv : v ∈ Metric.ball (0 : Euc d) 𝔾.r) (u : Euc d) :
    𝔾.ι (𝔾.G x v) (𝔾.coord (𝔾.G x v) (fderiv ℝ (𝔾.G x) v u)) = fderiv ℝ (𝔾.G x) v u := by
  set z := 𝔾.G x v with hz
  have hzM : z ∈ M := (𝔾.spec x hx).mem v hv
  set P : Euc m →L[ℝ] Euc m := ContinuousLinearMap.id ℝ (Euc m) -
    (𝔾.ι z).toContinuousLinearMap.comp (𝔾.coord z) with hP
  have hPw : ∀ w, P w = w - 𝔾.ι z (𝔾.coord z w) := fun w => by simp [hP]
  have hG := 𝔾.hasFDerivAt hx hv
  have h1 : HasFDerivAt (fun w => P (𝔾.G x w - z)) (P.comp (fderiv ℝ (𝔾.G x) v)) v :=
    P.hasFDerivAt.comp v (hG.sub_const z)
  have h2 : HasFDerivAt (fun w => P (𝔾.G x w - z)) (0 : Euc d →L[ℝ] Euc m) v := by
    rw [hasFDerivAt_iff_isLittleO]
    have hbig : (fun w => P (𝔾.G x w - z)) =O[𝓝 v] fun w => ‖w - v‖ ^ 2 := by
      have h3 : (fun w => P (𝔾.G x w - z)) =O[𝓝 v] fun w => ‖𝔾.G x w - z‖ ^ 2 := by
        refine Asymptotics.IsBigO.of_bound 𝔾.K ?_
        have hcont : Tendsto (fun w => ‖𝔾.G x w - z‖) (𝓝 v) (𝓝 0) := by
          have := (hG.continuousAt.sub_const z).norm
          simpa [ContinuousAt, hz] using this
        filter_upwards [hcont.eventually (gt_mem_nhds 𝔾.r_pos), Metric.isOpen_ball.mem_nhds hv]
          with w hw hwb
        rw [hPw, Real.norm_of_nonneg (by positivity)]
        exact 𝔾.norm_sub_ι_coord_le hzM ((𝔾.spec x hx).mem w hwb) hw
      exact h3.trans (hG.isBigO_sub.norm_norm.pow 2)
    have h4 := hbig.trans_isLittleO (Asymptotics.isLittleO_pow_sub_sub v one_lt_two)
    simpa [← hz] using h4
  have h5 := h1.unique h2
  have h6 := congrArg (fun A : Euc d →L[ℝ] Euc m => A u) h5
  simp only [ContinuousLinearMap.comp_apply, hPw] at h6
  exact (sub_eq_zero.mp h6).symm

theorem GraphSystem.coord_fderiv (𝔾 : GraphSystem d M) {x : Euc m} (hx : x ∈ M) {v : Euc d}
    (hv : v ∈ Metric.ball (0 : Euc d) 𝔾.r) (u : Euc d) :
    𝔾.coord x (fderiv ℝ (𝔾.G x) v u) = u := by
  have h1 : HasFDerivAt (fun w => 𝔾.coord x (𝔾.G x w - x))
      ((𝔾.coord x).comp (fderiv ℝ (𝔾.G x) v)) v :=
    (𝔾.coord x).hasFDerivAt.comp v ((𝔾.hasFDerivAt hx hv).sub_const x)
  have h2 : HasFDerivAt (fun w => 𝔾.coord x (𝔾.G x w - x)) (ContinuousLinearMap.id ℝ (Euc d)) v := by
    refine (hasFDerivAt_id v).congr_of_eventuallyEq ?_
    filter_upwards [Metric.isOpen_ball.mem_nhds hv] with w hw
    exact 𝔾.coord_G_sub hx hw
  exact congrArg (fun A : Euc d →L[ℝ] Euc d => A u) (h1.unique h2)

/-- A tangent vector at `G x v` is the derivative of the graph in the direction of its coordinates. -/
theorem GraphSystem.fderiv_coord_ι (𝔾 : GraphSystem d M) {x : Euc m} (hx : x ∈ M) {v : Euc d}
    (hv : v ∈ Metric.ball (0 : Euc d) 𝔾.r) (u : Euc d) :
    fderiv ℝ (𝔾.G x) v (𝔾.coord x (𝔾.ι (𝔾.G x v) u)) = 𝔾.ι (𝔾.G x v) u := by
  set z := 𝔾.G x v with hz
  set D := fderiv ℝ (𝔾.G x) v with hD
  have hleft := 𝔾.coord_fderiv hx hv
  let A : Euc d →ₗ[ℝ] Euc d := ((𝔾.coord z).comp D).toLinearMap
  have hA : ∀ c, A c = 𝔾.coord z (D c) := fun c => rfl
  have hinj : Function.Injective A := by
    intro c c' h
    rw [hA, hA] at h
    have h1 := congrArg (𝔾.ι z) h
    rw [𝔾.ι_coord_fderiv hx hv, 𝔾.ι_coord_fderiv hx hv] at h1
    rw [← hleft c, ← hleft c', ← hD, h1]
  obtain ⟨c, hc⟩ := LinearMap.injective_iff_surjective.mp hinj u
  rw [← hc, hA, 𝔾.ι_coord_fderiv hx hv, hleft c]

/-- The derivative of the graph minus its value at `0` takes values orthogonal to the tangent space, so the
metric in graph coordinates is the identity plus a quadratic term. -/
theorem GraphSystem.inner_fderiv (𝔾 : GraphSystem d M) {x : Euc m} (hx : x ∈ M) {v : Euc d}
    (hv : v ∈ Metric.ball (0 : Euc d) 𝔾.r) (u u' : Euc d) :
    @inner ℝ _ _ (fderiv ℝ (𝔾.G x) v u) (fderiv ℝ (𝔾.G x) v u') = @inner ℝ _ _ u u' +
      @inner ℝ _ _ (fderiv ℝ (𝔾.G x) v u - 𝔾.ι x u) (fderiv ℝ (𝔾.G x) v u' - 𝔾.ι x u') := by
  have h1 : ∀ a b : Euc d, @inner ℝ _ _ (𝔾.ι x a) (fderiv ℝ (𝔾.G x) v b) = @inner ℝ _ _ a b :=
    fun a b => by rw [← 𝔾.inner_coord, 𝔾.coord_fderiv hx hv]
  rw [inner_sub_left, inner_sub_right, inner_sub_right, h1, LinearIsometry.inner_map_map,
    real_inner_comm (𝔾.ι x u') _, h1, real_inner_comm u' u]
  ring

theorem GraphSystem.norm_fderiv_sub_le (𝔾 : GraphSystem d M) {x : Euc m} (hx : x ∈ M) {v : Euc d}
    (hv : v ∈ Metric.ball (0 : Euc d) 𝔾.r) (u : Euc d) :
    ‖fderiv ℝ (𝔾.G x) v u - 𝔾.ι x u‖ ≤ 𝔾.K * ‖v‖ * ‖u‖ := by
  have h1 := (𝔾.spec x hx).fderiv_lip v hv 0 (Metric.mem_ball_self 𝔾.r_pos)
  rw [(𝔾.spec x hx).fderiv_zero, sub_zero] at h1
  exact ((fderiv ℝ (𝔾.G x) v - (𝔾.ι x).toContinuousLinearMap).le_opNorm u).trans
    (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))

theorem GraphSystem.norm_fderiv_le (𝔾 : GraphSystem d M) {x : Euc m} (hx : x ∈ M) {v : Euc d}
    (hv : v ∈ Metric.ball (0 : Euc d) 𝔾.r) (u : Euc d) :
    ‖fderiv ℝ (𝔾.G x) v u‖ ≤ (1 + 𝔾.K ^ 2 * ‖v‖ ^ 2) * ‖u‖ := by
  have h1 := 𝔾.inner_fderiv hx hv u u
  have h2 := 𝔾.norm_fderiv_sub_le hx hv u
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h1
  have h3 : ‖fderiv ℝ (𝔾.G x) v u - 𝔾.ι x u‖ ^ 2 ≤ (𝔾.K * ‖v‖ * ‖u‖) ^ 2 := by gcongr
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [h1]
  have h4 : 0 ≤ 𝔾.K ^ 2 * ‖v‖ ^ 2 := by positivity
  nlinarith [mul_nonneg h4 (sq_nonneg ‖u‖), mul_nonneg (mul_nonneg h4 h4) (sq_nonneg ‖u‖)]

theorem GraphSystem.norm_G_sub_G_le (𝔾 : GraphSystem d M) {x : Euc m} (hx : x ∈ M) {ρ : ℝ}
    (hρ : ρ < 𝔾.r) {v w : Euc d} (hv : ‖v‖ ≤ ρ) (hw : ‖w‖ ≤ ρ) :
    ‖𝔾.G x w - 𝔾.G x v‖ ≤ (1 + 𝔾.K ^ 2 * ρ ^ 2) * ‖w - v‖ := by
  have hs : Metric.closedBall (0 : Euc d) ρ ⊆ Metric.ball 0 𝔾.r := Metric.closedBall_subset_ball hρ
  have hρ0 : 0 ≤ ρ := (norm_nonneg v).trans hv
  refine (convex_closedBall (0 : Euc d) ρ).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f' := fun z => fderiv ℝ (𝔾.G x) z)
    (fun z hz => (𝔾.hasFDerivAt hx (hs hz)).hasFDerivWithinAt) (fun z hz => ?_)
    (mem_closedBall_zero_iff.mpr hv) (mem_closedBall_zero_iff.mpr hw)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
  refine (𝔾.norm_fderiv_le hx (hs hz) u).trans ?_
  have := mem_closedBall_zero_iff.mp hz
  gcongr

theorem GraphSystem.G_injOn (𝔾 : GraphSystem d M) {x : Euc m} (hx : x ∈ M) :
    Set.InjOn (𝔾.G x) (Metric.ball 0 𝔾.r) := fun v hv w hw h => by
  rw [← 𝔾.coord_G_sub hx hv, ← 𝔾.coord_G_sub hx hw, h]

theorem GraphSystem.fderiv_injective (𝔾 : GraphSystem d M) {x : Euc m} (hx : x ∈ M) {v : Euc d}
    (hv : v ∈ Metric.ball (0 : Euc d) 𝔾.r) : Function.Injective (fderiv ℝ (𝔾.G x) v) :=
  fun u u' h => by rw [← 𝔾.coord_fderiv hx hv u, ← 𝔾.coord_fderiv hx hv u', h]

/-- A point of `M` close to `x` is the point of the graph above its projection. -/
theorem GraphSystem.G_coord (𝔾 : GraphSystem d M) {x y : Euc m} (hx : x ∈ M) (hy : y ∈ M)
    (hxy : ‖y - x‖ < 𝔾.r) : 𝔾.G x (𝔾.coord x (y - x)) = y := by
  obtain ⟨v, hv, rfl⟩ := (𝔾.spec x hx).surj y hy hxy
  rw [𝔾.coord_G_sub hx hv]

end SphericalCrystallization
