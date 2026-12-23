-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SphericalCrystallization.Manifold.Defs
public import SphericalCrystallization.Manifold.Tangent
public import SphericalCrystallization.External.AreaFormula
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Linarith

/-! # The density of the surface measure in graph coordinates -/

public section

namespace SphericalCrystallization

open scoped Topology ENNReal ContDiff
open MeasureTheory Filter

/-- The determinant is a Lipschitz function of the entries as long as these are bounded. -/
theorem exists_det_sub_le (d : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ (A B : Matrix (Fin d) (Fin d) ℝ) (ε : ℝ), 0 ≤ ε →
    (∀ i j, |A i j| ≤ 4) → (∀ i j, |B i j| ≤ 4) → (∀ i j, |A i j - B i j| ≤ ε) →
      |A.det - B.det| ≤ C * ε := by
  let g : (Fin d × Fin d → ℝ) → ℝ := fun a => (Matrix.of fun i j => a (i, j)).det
  have hg : ContDiff ℝ 1 g := by
    simp only [g, Matrix.det_apply', Matrix.of_apply]
    fun_prop
  obtain ⟨L, hL⟩ := hg.contDiffOn.exists_lipschitzOnWith one_ne_zero
    (convex_closedBall (0 : Fin d × Fin d → ℝ) 4) (isCompact_closedBall _ _)
  refine ⟨L + 1, by positivity, fun A B ε hε hA hB hAB => ?_⟩
  have h1 := hL.dist_le_mul (fun p => A p.1 p.2)
    (by rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by norm_num)]; exact fun p => hA _ _)
    (fun p => B p.1 p.2)
    (by rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by norm_num)]; exact fun p => hB _ _)
  have h2 : dist (fun p : Fin d × Fin d => A p.1 p.2) (fun p => B p.1 p.2) ≤ ε :=
    (dist_pi_le_iff hε).mpr fun p => hAB _ _
  rw [Real.dist_eq] at h1
  refine h1.trans ?_
  calc (L : ℝ) * _ ≤ L * ε := by gcongr
    _ ≤ _ := by nlinarith

/-- In the coordinates of the graphs the surface measure has a Lipschitz density which differs from `1` by
a quadratic term. -/
theorem GraphSystem.exists_density {d m : ℕ} {M : Set (Euc m)} (hM : IsClosed M) (𝔾 : GraphSystem d M) :
    ∃ C ρ : ℝ, 0 < C ∧ 0 < ρ ∧ ρ ≤ 𝔾.r ∧ ∀ x ∈ M, ∃ J : Euc d → ℝ,
      ContinuousOn J (Metric.ball 0 ρ) ∧ (∀ v ∈ Metric.ball (0 : Euc d) ρ, 1 / 2 ≤ J v) ∧
      (∀ v ∈ Metric.ball (0 : Euc d) ρ, |J v - 1| ≤ C * ‖v‖ ^ 2) ∧
      (∀ v ∈ Metric.ball (0 : Euc d) ρ, ∀ w ∈ Metric.ball (0 : Euc d) ρ, |J v - J w| ≤ C * ‖v - w‖) ∧
      ∀ E ⊆ Metric.ball (0 : Euc d) ρ, MeasurableSet E →
        surfaceMeasure d M (𝔾.G x '' E) = ∫⁻ v in E, ENNReal.ofReal (J v) := by
  have hK := 𝔾.K_pos
  have hr := 𝔾.r_pos
  obtain ⟨C₁, hC₁, hdet⟩ := exists_det_sub_le d
  set K := 𝔾.K with hKdef
  set ρ := min (𝔾.r / 2) (min (1 / K) (min 1 (1 / (2 * (C₁ * K ^ 2 + 1))))) with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρr : ρ ≤ 𝔾.r := (min_le_left _ _).trans (by linarith)
  have hρK : K * ρ ≤ 1 := by
    have h1 : ρ ≤ 1 / K := (min_le_right _ _).trans (min_le_left _ _)
    rw [le_div_iff₀ hK] at h1; linarith
  have hρ1 : ρ ≤ 1 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hρC : C₁ * K ^ 2 * ρ ≤ 1 / 2 := by
    have h1 : ρ ≤ 1 / (2 * (C₁ * K ^ 2 + 1)) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith
  refine ⟨C₁ * K ^ 2 + C₁ * (4 * K), ρ, by positivity, hρ0, hρr, fun x hx => ?_⟩
  set D : Euc d → Euc d →L[ℝ] Euc m := fderiv ℝ (𝔾.G x) with hD
  set e : Fin d → Euc d := fun i => EuclideanSpace.basisFun (Fin d) ℝ i with he
  have hen : ∀ i, ‖e i‖ = 1 := fun i => (EuclideanSpace.basisFun (Fin d) ℝ).norm_eq_one i
  have hee : ∀ i j, @inner ℝ _ _ (e i) (e j) = (1 : Matrix (Fin d) (Fin d) ℝ) i j := fun i j => by
    rw [Matrix.one_apply]
    exact orthonormal_iff_ite.mp (EuclideanSpace.basisFun (Fin d) ℝ).orthonormal i j
  set Γ : Euc d → Matrix (Fin d) (Fin d) ℝ := fun v => Matrix.of fun i j =>
    @inner ℝ _ _ (D v (e i)) (D v (e j)) with hΓ
  set J : Euc d → ℝ := fun v => (D v).toLinearMap.normDet with hJ
  have hsub : Metric.ball (0 : Euc d) ρ ⊆ Metric.ball 0 𝔾.r := Metric.ball_subset_ball hρr
  have hJ0 : ∀ v, 0 ≤ J v := fun v => LinearMap.normDet_nonneg _
  have hJsq : ∀ v, J v ^ 2 = (Γ v).det := fun v => by
    have h1 := LinearMap.normDet_sq_eq_det_gram (𝕜 := ℝ) (D v).toLinearMap
      (EuclideanSpace.basisFun (Fin d) ℝ)
    simp only [RCLike.ofReal_real_eq_id, id_eq] at h1
    rw [hJ]; simp only
    rw [h1]
    rfl
  have hDn : ∀ v ∈ Metric.ball (0 : Euc d) ρ, ∀ i, ‖D v (e i)‖ ≤ 2 := fun v hv i => by
    have h1 := 𝔾.norm_fderiv_le hx (hsub hv) (e i)
    rw [hen, mul_one] at h1
    refine h1.trans ?_
    have h2 : K * ‖v‖ ≤ 1 := by
      have := mem_ball_zero_iff.mp hv
      exact (mul_le_mul_of_nonneg_left this.le hK.le).trans hρK
    have h3 : K ^ 2 * ‖v‖ ^ 2 ≤ 1 := by rw [← mul_pow]; exact pow_le_one₀ (by positivity) h2
    linarith
  have hΓ4 : ∀ v ∈ Metric.ball (0 : Euc d) ρ, ∀ i j, |Γ v i j| ≤ 4 := fun v hv i j => by
    change |@inner ℝ _ _ (D v (e i)) (D v (e j))| ≤ 4
    refine (abs_real_inner_le_norm _ _).trans ?_
    calc _ ≤ (2 : ℝ) * 2 := mul_le_mul (hDn v hv i) (hDn v hv j) (norm_nonneg _) zero_le_two
      _ = 4 := by norm_num
  have h14 : ∀ i j, |(1 : Matrix (Fin d) (Fin d) ℝ) i j| ≤ 4 := fun i j => by
    rw [Matrix.one_apply]; split_ifs <;> norm_num
  have hquad : ∀ v ∈ Metric.ball (0 : Euc d) ρ, |J v ^ 2 - 1| ≤ C₁ * (K ^ 2 * ‖v‖ ^ 2) := fun v hv => by
    rw [hJsq, ← Matrix.det_one (n := Fin d) (R := ℝ)]
    refine hdet _ _ _ (by positivity) (hΓ4 v hv) h14 fun i j => ?_
    have h1 := 𝔾.inner_fderiv hx (hsub hv) (e i) (e j)
    have h2 : Γ v i j - (1 : Matrix (Fin d) (Fin d) ℝ) i j =
        @inner ℝ _ _ (D v (e i) - 𝔾.ι x (e i)) (D v (e j) - 𝔾.ι x (e j)) := by
      rw [← hee, hΓ]; simp only [Matrix.of_apply]
      rw [h1]; ring
    rw [h2]
    refine (abs_real_inner_le_norm _ _).trans ?_
    have h3 := 𝔾.norm_fderiv_sub_le hx (hsub hv) (e i)
    have h4 := 𝔾.norm_fderiv_sub_le hx (hsub hv) (e j)
    rw [hen, mul_one] at h3 h4
    calc _ ≤ (K * ‖v‖) * (K * ‖v‖) := mul_le_mul h3 h4 (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hlipsq : ∀ v ∈ Metric.ball (0 : Euc d) ρ, ∀ w ∈ Metric.ball (0 : Euc d) ρ,
      |J v ^ 2 - J w ^ 2| ≤ C₁ * (4 * K * ‖v - w‖) := fun v hv w hw => by
    rw [hJsq, hJsq]
    refine hdet _ _ _ (by positivity) (hΓ4 v hv) (hΓ4 w hw) fun i j => ?_
    have h1 : ∀ i, ‖D v (e i) - D w (e i)‖ ≤ K * ‖v - w‖ := fun i => by
      have h2 := (𝔾.spec x hx).fderiv_lip v (hsub hv) w (hsub hw)
      have h3 := (D v - D w).le_opNorm (e i)
      rw [hen, mul_one] at h3
      exact h3.trans h2
    have h2 : Γ v i j - Γ w i j = @inner ℝ _ _ (D v (e i) - D w (e i)) (D v (e j)) +
        @inner ℝ _ _ (D w (e i)) (D v (e j) - D w (e j)) := by
      rw [inner_sub_left, inner_sub_right, hΓ]; simp only [Matrix.of_apply]; ring
    rw [h2]
    refine (abs_add_le _ _).trans ?_
    have hb : 0 ≤ K * ‖v - w‖ := by positivity
    have h3 : |@inner ℝ _ _ (D v (e i) - D w (e i)) (D v (e j))| ≤ (K * ‖v - w‖) * 2 :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul (h1 i) (hDn v hv j) (norm_nonneg _) hb)
    have h4 : |@inner ℝ _ _ (D w (e i)) (D v (e j) - D w (e j))| ≤ 2 * (K * ‖v - w‖) :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul (hDn w hw i) (h1 j) (norm_nonneg _) zero_le_two)
    linarith
  have hhalf : ∀ v ∈ Metric.ball (0 : Euc d) ρ, 1 / 2 ≤ J v := fun v hv => by
    have h1 := hquad v hv
    have h2 := (mem_ball_zero_iff.mp hv).le
    have h3 : C₁ * (K ^ 2 * ‖v‖ ^ 2) ≤ 1 / 2 := by
      have h4 : ‖v‖ ^ 2 ≤ ρ := by nlinarith [norm_nonneg v]
      calc _ ≤ C₁ * (K ^ 2 * ρ) := by gcongr
        _ = C₁ * K ^ 2 * ρ := by ring
        _ ≤ _ := hρC
    have h5 := (abs_le.mp (h1.trans h3)).1
    nlinarith [hJ0 v]
  have hlip : ∀ v ∈ Metric.ball (0 : Euc d) ρ, ∀ w ∈ Metric.ball (0 : Euc d) ρ,
      |J v - J w| ≤ (C₁ * K ^ 2 + C₁ * (4 * K)) * ‖v - w‖ := fun v hv w hw => by
    have h1 := hlipsq v hv w hw
    have h2 : J v ^ 2 - J w ^ 2 = (J v - J w) * (J v + J w) := by ring
    have h3 : 1 ≤ J v + J w := by linarith [hhalf v hv, hhalf w hw]
    rw [h2, abs_mul, abs_of_pos (by linarith : 0 < J v + J w)] at h1
    have h4 : 0 ≤ C₁ * K ^ 2 * ‖v - w‖ := by positivity
    nlinarith [abs_nonneg (J v - J w)]
  refine ⟨J, ?_, hhalf, fun v hv => ?_, hlip, fun E hE hEm => ?_⟩
  · refine (LipschitzOnWith.of_dist_le_mul (K := Real.toNNReal (C₁ * K ^ 2 + C₁ * (4 * K)))
      fun v hv w hw => ?_).continuousOn
    rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ (by positivity)]
    exact hlip v hv w hw
  · have h1 := hquad v hv
    have h2 : J v ^ 2 - 1 = (J v - 1) * (J v + 1) := by ring
    rw [h2, abs_mul, abs_of_pos (by linarith [hJ0 v] : 0 < J v + 1)] at h1
    have h4 : 0 ≤ C₁ * (4 * K) * ‖v‖ ^ 2 := by positivity
    nlinarith [abs_nonneg (J v - 1), mul_nonneg (abs_nonneg (J v - 1)) (hJ0 v)]
  · have h1 := lintegral_normDet_fderiv_eq_euclideanHausdorffMeasure_image (f := 𝔾.G x) hEm
      (fun v hv => (𝔾.hasFDerivAt hx (hsub (hE hv))).differentiableAt)
      (fun v hv => 𝔾.fderiv_injective hx (hsub (hE hv))) ((𝔾.G_injOn hx).mono (hE.trans hsub))
    rw [finrank_euclideanSpace_fin] at h1
    rw [surfaceMeasure, Measure.restrict_apply' hM.measurableSet, Set.inter_eq_left.mpr, ← h1]
    rintro _ ⟨v, hv, rfl⟩
    exact (𝔾.spec x hx).mem v (hsub (hE hv))

end SphericalCrystallization
