-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SphericalCrystallization.Manifold.Defs
public import SphericalCrystallization.Manifold.Tangent
public import SphericalCrystallization.Manifold.Geodesic
public import SphericalCrystallization.Manifold.GramSchmidt
public import SphericalCrystallization.Manifold.VolChart
public import SphericalCrystallization.Sphere.Atlas
public import SphericalCrystallization.Sphere.Defs
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap
import Mathlib.Tactic.Linarith

/-! # Tangent frames and coordinates around the points of a submanifold -/

@[expose] public section

namespace SphericalCrystallization

open scoped BigOperators Topology ENNReal ContDiff
open MeasureTheory Filter

/-- An atlas with small pieces, and orthonormal frames `F z` of the tangent spaces of `M` which depend on
the point in a Lipschitz way on each piece. `inj` is a radius below which geodesic distances and frame
coordinates agree up to terms of third order. -/
structure FrameField {d m : ℕ} {M : Set (Euc m)} (𝔾 : GraphSystem d M) where
  atlas : BiLipschitzAtlas d m M (surfaceMeasure d M) (1 / 4)
  center : Fin atlas.numCharts → Euc m
  center_mem : ∀ k, center k ∈ M
  piece_near : ∀ k, ∀ z ∈ atlas.piece k, ‖z - center k‖ ≤ 𝔾.r / 4
  F : Euc m → (Euc d →ₗᵢ[ℝ] Euc m)
  C : ℝ
  C_pos : 0 < C
  tangent : ∀ z ∈ M, ∀ u : Euc d, 𝔾.ι z (𝔾.coord z (F z u)) = F z u
  lip : ∀ k, ∀ z ∈ atlas.piece k, ∀ z' ∈ atlas.piece k, ∀ u : Euc d,
    ‖F z u - F z' u‖ ≤ C * ‖z - z'‖ * ‖u‖
  measurable_coord : ∀ w : Euc m,
    Measurable fun z => ContinuousLinearMap.adjoint (F z).toContinuousLinearMap w
  measurable_F : ∀ u : Euc d, Measurable fun z => F z u

namespace FrameField

variable {d m : ℕ} {M : Set (Euc m)} {𝔾 : GraphSystem d M}

/-- The coordinates in the frame at `z` of the orthogonal projection of `w` to the tangent space. -/
noncomputable def coord (Φ : FrameField 𝔾) (z w : Euc m) : Euc d :=
  ContinuousLinearMap.adjoint (Φ.F z).toContinuousLinearMap w

/-- Coordinates of `x` seen from `z`: the direction of the projected chord, and the geodesic distance as
length. -/
noncomputable def logCoord (Φ : FrameField 𝔾) (z x : Euc m) : Euc d :=
  ((geodesicDist M z x).toReal / ‖Φ.coord z (x - z)‖) • Φ.coord z (x - z)

theorem inner_coord (Φ : FrameField 𝔾) (z w : Euc m) (u : Euc d) :
    @inner ℝ _ _ u (Φ.coord z w) = @inner ℝ _ _ (Φ.F z u) w :=
  ContinuousLinearMap.adjoint_inner_right _ _ _

theorem norm_coord_le (Φ : FrameField 𝔾) (z w : Euc m) : ‖Φ.coord z w‖ ≤ ‖w‖ := by
  have h := (ContinuousLinearMap.adjoint (Φ.F z).toContinuousLinearMap).le_opNorm w
  rw [LinearIsometryEquiv.norm_map] at h
  have h2 := (Φ.F z).norm_toContinuousLinearMap_le
  change ‖ContinuousLinearMap.adjoint (Φ.F z).toContinuousLinearMap w‖ ≤ _
  nlinarith [norm_nonneg w]

theorem coord_F (Φ : FrameField 𝔾) (z : Euc m) (u : Euc d) : Φ.coord z (Φ.F z u) = u := by
  refine ext_inner_left ℝ fun v => ?_
  rw [Φ.inner_coord, LinearIsometry.inner_map_map]

theorem coord_sub (Φ : FrameField 𝔾) (z w w' : Euc m) :
    Φ.coord z (w - w') = Φ.coord z w - Φ.coord z w' := map_sub _ _ _

/-- The frame at a point of `M` spans the tangent space, so `F z ∘ coord z` is the orthogonal projection to
the tangent space. -/
theorem F_coord (Φ : FrameField 𝔾) {z : Euc m} (hz : z ∈ M) (w : Euc m) :
    Φ.F z (Φ.coord z w) = 𝔾.ι z (𝔾.coord z w) := by
  let U : Euc d →ₗ[ℝ] Euc d := (𝔾.coord z).toLinearMap ∘ₗ (Φ.F z).toLinearMap
  have hU : ∀ u, 𝔾.ι z (U u) = Φ.F z u := fun u => Φ.tangent z hz u
  have hinj : Function.Injective U := fun u u' h => by
    have h1 := congrArg (𝔾.ι z) h
    rw [hU, hU] at h1
    exact (Φ.F z).injective h1
  obtain ⟨u, hu⟩ := LinearMap.injective_iff_surjective.mp hinj (𝔾.coord z w)
  have h1 : Φ.coord z w = Φ.coord z (𝔾.ι z (𝔾.coord z w)) := by
    refine ext_inner_left ℝ fun v => ?_
    rw [Φ.inner_coord, Φ.inner_coord, ← 𝔾.inner_proj, Φ.tangent z hz]
  rw [h1, ← hu, hU, Φ.coord_F]

/-- The squared length of a vector is the sum of those of its tangential and normal parts. -/
theorem norm_sq_eq (Φ : FrameField 𝔾) (z w : Euc m) :
    ‖w‖ ^ 2 = ‖Φ.coord z w‖ ^ 2 + ‖w - Φ.F z (Φ.coord z w)‖ ^ 2 := by
  have h1 := norm_sub_sq_real w (Φ.F z (Φ.coord z w))
  rw [real_inner_comm, ← Φ.inner_coord, real_inner_self_eq_norm_sq, LinearIsometry.norm_map] at h1
  linarith

/-- Expanding the moving vector in a fixed finite basis gives measurability of its coordinates. -/
private theorem measurable_coord_chord (Φ : FrameField 𝔾) (x : Euc m) :
    Measurable fun z => Φ.coord z (x - z) := by
  classical
  let b := (EuclideanSpace.basisFun (Fin m) ℝ).toBasis
  have hcoeff (i : Fin m) :
      Measurable fun z : Euc m => b.repr z i := by
    exact (b.coord i).continuous_of_finiteDimensional.measurable
  have hdiag : Measurable fun z : Euc m => Φ.coord z z := by
    have hsum : Measurable fun z : Euc m =>
        ∑ i : Fin m, b.repr z i • Φ.coord z (b i) := by
      apply Finset.measurable_sum
      intro i hi
      exact (hcoeff i).smul (Φ.measurable_coord (b i))
    have heq :
        (fun z : Euc m => ∑ i : Fin m, b.repr z i • Φ.coord z (b i)) =
          (fun z : Euc m => Φ.coord z z) := by
      funext z
      simpa only [coord, map_sum, map_smul] using
        congrArg (fun w : Euc m => Φ.coord z w) (b.sum_repr z)
    rw [← heq]
    exact hsum
  have hsub := (Φ.measurable_coord x).sub hdiag
  have heq :
      (fun z : Euc m => Φ.coord z (x - z)) =
        ((fun z : Euc m =>
            ContinuousLinearMap.adjoint (Φ.F z).toContinuousLinearMap x) -
          (fun z : Euc m => Φ.coord z z)) := by
    funext z
    simp only [Pi.sub_apply, coord, map_sub]
  rw [heq]
  exact hsub

end FrameField

/-- Constants for the comparison of chords, geodesic distances and frame coordinates of close points. -/
structure IsInjRadius {d m : ℕ} {M : Set (Euc m)} {𝔾 : GraphSystem d M} (Φ : FrameField 𝔾)
    (inj C : ℝ) : Prop where
  inj_pos : 0 < inj
  C_pos : 0 < C
  chord_to_geod : ∀ x ∈ M, ∀ y ∈ M, ‖x - y‖ ≤ inj → geodesicDist M x y ≠ ⊤ ∧
    (geodesicDist M x y).toReal ≤ ‖x - y‖ * (1 + C * ‖x - y‖ ^ 2)
  norm_logCoord : ∀ x ∈ M, ∀ y ∈ M, geodesicDist M x y ≠ ⊤ → (geodesicDist M x y).toReal ≤ inj →
    ‖Φ.logCoord x y‖ = (geodesicDist M x y).toReal
  logCoord_sub : ∀ x ∈ M, ∀ y ∈ M, geodesicDist M x y ≠ ⊤ → (geodesicDist M x y).toReal ≤ inj →
    ‖Φ.logCoord x y - Φ.coord x (y - x)‖ ≤ C * ‖x - y‖ ^ 3
  frame_close : ∀ x ∈ M, ∀ y ∈ M, ‖x - y‖ ≤ inj → ∀ w : Euc m,
    ‖Φ.F x (Φ.coord x w) - Φ.F y (Φ.coord y w)‖ ≤ C * ‖x - y‖ * ‖w‖
  almost_tangent : ∀ x ∈ M, ∀ y ∈ M, ‖x - y‖ ≤ inj →
    ‖(y - x) - Φ.F x (Φ.coord x (y - x))‖ ≤ C * ‖x - y‖ ^ 2

/-- The surface measure of a compact submanifold is finite. -/
theorem GraphSystem.isFiniteMeasure {d m : ℕ} (hd : 1 ≤ d) {M : Set (Euc m)} (hM : IsCompact M)
    (𝔾 : GraphSystem d M) : IsFiniteMeasure (surfaceMeasure d M) := by
  obtain ⟨a, ha, hch⟩ := 𝔾.hasVolCharts hd hM.isClosed (1 / 2) (by norm_num)
  have h1 : surfaceMeasure d M M < ⊤ := by
    refine hM.measure_lt_top_of_nhdsWithin fun x hx => ?_
    obtain ⟨ψ, hψ⟩ := hch x hx
    refine ⟨ψ '' Metric.ball 0 a, ?_, ?_⟩
    · refine mem_nhdsWithin.mpr ⟨Metric.ball x (a / 2), Metric.isOpen_ball,
        Metric.mem_ball_self (by positivity), ?_⟩
      rintro y ⟨hy, hyM⟩
      rw [Metric.mem_ball, dist_eq_norm] at hy
      exact hψ.surj y hyM hy
    · rw [hψ.vol _ subset_rfl measurableSet_ball]
      exact measure_ball_lt_top
  refine ⟨?_⟩
  rw [surfaceMeasure, Measure.restrict_apply_univ]
  rwa [surfaceMeasure, Measure.restrict_apply_self] at h1

/-- An orthonormal family of `d` vectors is the image of the standard basis under a linear isometry. -/
private theorem exists_isometry_of_orthonormal {d m : ℕ} {b : Fin d → Euc m} (hb : Orthonormal ℝ b) :
    ∃ F : Euc d →ₗᵢ[ℝ] Euc m, ∀ u : Euc d, F u = ∑ i, u i • b i := by
  let L : Euc d →ₗ[ℝ] Euc m :=
    { toFun := fun u => ∑ i, u i • b i
      map_add' := fun u v => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c u => by simp [Finset.smul_sum, smul_smul] }
  refine ⟨⟨L, fun u => ?_⟩, fun u => rfl⟩
  have h1 : ‖L u‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.real_norm_sq_eq]
    change @inner ℝ _ _ (∑ i, u i • b i) (∑ i, u i • b i) = _
    rw [hb.inner_sum]
    simp [pow_two]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h1

theorem GraphSystem.nonempty_frameField {d m : ℕ} (hd : 1 ≤ d) {M : Set (Euc m)} (hM : IsCompact M)
    (hne : M.Nonempty) (𝔾 : GraphSystem d M) : Nonempty (FrameField 𝔾) := by
  classical
  have hvc := 𝔾.hasVolCharts hd hM.isClosed
  have hfin := 𝔾.isFiniteMeasure hd hM
  have hr := 𝔾.r_pos
  obtain ⟨C₁, ρ₁, hC₁, hρ₁, htan⟩ := 𝔾.exists_norm_ι_sub_le
  obtain ⟨C₂, δ, hC₂, hδ, hgs⟩ := exists_orthonormal_near d m
  set κ := min (𝔾.r / 4) (min (ρ₁ / 3) (δ / (2 * C₁))) with hκ
  have hκ0 : 0 < κ := by positivity
  have hκr : κ ≤ 𝔾.r / 4 := min_le_left _ _
  have hκρ : κ ≤ ρ₁ / 3 := (min_le_right _ _).trans (min_le_left _ _)
  have hκδ : 2 * C₁ * κ ≤ δ := by
    have h1 : κ ≤ δ / (2 * C₁) := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1; linarith
  obtain ⟨A, hA⟩ := hvc.exists_small_atlas hd hM hne 𝔾.exists_short_path (ε := 1 / 4) (κ := κ)
    (by norm_num) (by norm_num) hκ0
  choose ctr hctr hnear using hA
  have hpM : ∀ k, A.piece k ⊆ M := fun k z hz => by
    rw [← A.piece_cover]; exact Set.mem_iUnion.mpr ⟨k, hz⟩
  set e : Fin d → Euc d := fun i => EuclideanSpace.basisFun (Fin d) ℝ i with he
  have hen : ∀ i, ‖e i‖ = 1 := fun i => (EuclideanSpace.basisFun (Fin d) ℝ).norm_eq_one i
  have hsum : ∀ u : Euc d, ∑ i, u i • e i = u := fun u => by
    have h1 := (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr u
    simpa [he] using h1
  -- projections of the frame at the center
  let a : Fin A.numCharts → Fin d → Euc m → Euc m := fun k i z =>
    𝔾.ι z (𝔾.coord z (𝔾.ι (ctr k) (e i)))
  have hpn : ∀ z w, ‖𝔾.ι z (𝔾.coord z w)‖ ≤ ‖w‖ := fun z w => by
    rw [LinearIsometry.norm_map]; exact 𝔾.norm_coord_le z w
  have hιn : ∀ k i, ‖𝔾.ι (ctr k) (e i)‖ = 1 := fun k i => by rw [LinearIsometry.norm_map, hen]
  have hexb : ∀ k, ∃ b : Fin d → Euc m → Euc m, (∀ x ∈ A.piece k, Orthonormal ℝ fun i => b i x) ∧
      (∀ i, ∀ x ∈ A.piece k, 𝔾.ι x (𝔾.coord x (b i x)) = b i x) ∧
      (∀ i, ∀ x ∈ A.piece k, ∀ y ∈ A.piece k, ‖b i x - b i y‖ ≤ C₂ * C₁ * ‖x - y‖) := fun k => by
    have hgram : ∀ x ∈ A.piece k, ∀ i j, |@inner ℝ _ _ (a k i x) (a k j x) - if i = j then 1 else 0| ≤ δ := by
      intro x hx i j
      have h1 : ‖x - ctr k‖ < ρ₁ := by have := hnear k x hx; linarith
      have h2 : ∀ i, ‖a k i x - 𝔾.ι (ctr k) (e i)‖ ≤ C₁ * κ := fun i => by
        have h3 := htan x (hpM k hx) (ctr k) (hctr k) h1 (𝔾.ι (ctr k) (e i))
        rw [𝔾.coord_ι, hιn, mul_one] at h3
        exact h3.trans (mul_le_mul_of_nonneg_left (hnear k x hx) hC₁.le)
      have h4 : (if i = j then (1 : ℝ) else 0) =
          @inner ℝ _ _ (𝔾.ι (ctr k) (e i)) (𝔾.ι (ctr k) (e j)) := by
        rw [LinearIsometry.inner_map_map]
        exact (orthonormal_iff_ite.mp (EuclideanSpace.basisFun (Fin d) ℝ).orthonormal i j).symm
      have h5 : @inner ℝ _ _ (a k i x) (a k j x) - (if i = j then 1 else 0) =
          @inner ℝ _ _ (a k i x - 𝔾.ι (ctr k) (e i)) (a k j x) +
            @inner ℝ _ _ (𝔾.ι (ctr k) (e i)) (a k j x - 𝔾.ι (ctr k) (e j)) := by
        rw [h4, inner_sub_left, inner_sub_right]; ring
      have h6 : ‖a k j x‖ ≤ 1 := (hpn _ _).trans (hιn k j).le
      have h7 : |@inner ℝ _ _ (a k i x - 𝔾.ι (ctr k) (e i)) (a k j x)| ≤ C₁ * κ * 1 :=
        (abs_real_inner_le_norm _ _).trans (mul_le_mul (h2 i) h6 (norm_nonneg _) (by positivity))
      have h8 : |@inner ℝ _ _ (𝔾.ι (ctr k) (e i)) (a k j x - 𝔾.ι (ctr k) (e j))| ≤ 1 * (C₁ * κ) :=
        (abs_real_inner_le_norm _ _).trans
          (mul_le_mul (hιn k i).le (h2 j) (norm_nonneg _) zero_le_one)
      rw [h5]
      refine (abs_add_le _ _).trans ?_
      linarith
    have hlipa : ∀ i, ∀ x ∈ A.piece k, ∀ y ∈ A.piece k, ‖a k i x - a k i y‖ ≤ C₁ * ‖x - y‖ := by
      intro i x hx y hy
      have h1 : ‖x - y‖ < ρ₁ := by
        have h2 := hnear k x hx
        have h3 := hnear k y hy
        have h4 := norm_sub_le_norm_sub_add_norm_sub x (ctr k) y
        rw [norm_sub_rev (ctr k) y] at h4
        linarith
      have h5 := htan x (hpM k hx) y (hpM k hy) h1 (𝔾.ι (ctr k) (e i))
      rwa [hιn, mul_one] at h5
    obtain ⟨b, hb1, hb2, hb3, -⟩ := hgs (A.piece k) (a k) C₁ hC₁.le hgram hlipa
    refine ⟨b, hb1, fun i x hx => ?_, hb3⟩
    have h1 : Submodule.span ℝ (Set.range fun j => a k j x) ≤ LinearMap.range (𝔾.ι x).toLinearMap := by
      rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      exact ⟨_, rfl⟩
    obtain ⟨c, hc⟩ := h1 (hb2 i x hx)
    rw [← hc]
    exact congrArg (𝔾.ι x) (𝔾.coord_ι x c)
  choose b hbo hbt hbl using hexb
  obtain ⟨x₀, hx₀⟩ := hne
  have hexF : ∀ z, ∃ F : Euc d →ₗᵢ[ℝ] Euc m,
      (∀ k, z ∈ A.piece k → ∀ u, F u = ∑ i, u i • b k i z) ∧ (z ∉ M → F = 𝔾.ι x₀) := fun z => by
    by_cases hz : ∃ k, z ∈ A.piece k
    · obtain ⟨k, hk⟩ := hz
      obtain ⟨F, hF⟩ := exists_isometry_of_orthonormal (hbo k z hk)
      refine ⟨F, fun j hj u => ?_, fun h => absurd (hpM k hk) h⟩
      have hjk : j = k := by
        by_contra h
        exact Set.disjoint_left.mp (A.piece_disjoint h) hj hk
      rw [hjk]; exact hF u
    · exact ⟨𝔾.ι x₀, fun k hk => absurd ⟨k, hk⟩ hz, fun _ => rfl⟩
  choose F hF hF0 using hexF
  have hFmeas : ∀ u : Euc d, Measurable fun z => F z u := fun u => by
    have h1 : (fun z => F z u) = fun z => (∑ k, (A.piece k).indicator (fun z => ∑ i, u i • b k i z) z) +
        Mᶜ.indicator (fun _ => 𝔾.ι x₀ u) z := by
      funext z
      by_cases hz : z ∈ M
      · rw [← A.piece_cover] at hz
        obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hz
        have h2 : z ∉ Mᶜ := fun h => h (hpM k hk)
        rw [Set.indicator_of_notMem h2, add_zero, Finset.sum_eq_single k, Set.indicator_of_mem hk, hF z k hk]
        · intro j _ hjk
          exact Set.indicator_of_notMem (fun hj => Set.disjoint_left.mp (A.piece_disjoint hjk) hj hk) _
        · intro h; exact absurd (Finset.mem_univ k) h
      · have h2 : z ∈ Mᶜ := hz
        rw [Set.indicator_of_mem h2, Finset.sum_eq_zero, zero_add, hF0 z hz]
        intro k _
        exact Set.indicator_of_notMem (fun hk => hz (hpM k hk)) _
    rw [h1]
    refine (Finset.measurable_sum _ fun k _ => ?_).add
      (measurable_const.indicator hM.isClosed.measurableSet.compl)
    have h3 : ContinuousOn (fun z => ∑ i, u i • b k i z) (A.piece k) := by
      refine continuousOn_finsetSum _ fun i _ => ContinuousOn.fun_smul continuousOn_const ?_
      refine (LipschitzOnWith.of_dist_le_mul (K := Real.toNNReal (C₂ * C₁)) fun x hx y hy => ?_).continuousOn
      rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (by positivity)]
      exact hbl k i x hx y hy
    have h4 := h3.measurable_piecewise (continuousOn_const (c := (0 : Euc m))) (A.piece_measurable k)
    exact h4
  refine ⟨{
    atlas := A
    center := ctr
    center_mem := hctr
    piece_near := fun k z hz => (hnear k z hz).trans hκr
    F := F
    C := d * (C₂ * C₁) + 1
    C_pos := by positivity
    tangent := fun z hz u => ?_
    lip := fun k z hz z' hz' u => ?_
    measurable_coord := fun w => ?_
    measurable_F := hFmeas }⟩
  · rw [← A.piece_cover] at hz
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hz
    rw [hF z k hk]
    simp only [map_sum, map_smul, hbt k _ z hk]
  · rw [hF z k hz, hF z' k hz', ← Finset.sum_sub_distrib]
    have h1 : 0 ≤ ‖z - z'‖ * ‖u‖ := by positivity
    calc ‖∑ i, (u i • b k i z - u i • b k i z')‖ ≤ ∑ _i : Fin d, ‖u‖ * (C₂ * C₁ * ‖z - z'‖) := by
          refine norm_sum_le_of_le _ fun i _ => ?_
          rw [← smul_sub, norm_smul]
          exact mul_le_mul (PiLp.norm_apply_le u i) (hbl k i z hz z' hz') (norm_nonneg _) (norm_nonneg _)
      _ = d * (C₂ * C₁) * (‖z - z'‖ * ‖u‖) := by simp; ring
      _ ≤ (d * (C₂ * C₁) + 1) * ‖z - z'‖ * ‖u‖ := by
          have h2 : (d * (C₂ * C₁) + 1) * ‖z - z'‖ * ‖u‖ =
            d * (C₂ * C₁) * (‖z - z'‖ * ‖u‖) + ‖z - z'‖ * ‖u‖ := by ring
          rw [h2]; linarith
  · have h1 : (fun z => ContinuousLinearMap.adjoint (F z).toContinuousLinearMap w) =
        fun z => ∑ i, (@inner ℝ _ _ (F z (e i)) w) • e i := by
      funext z
      have h2 := (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr'
        (ContinuousLinearMap.adjoint (F z).toContinuousLinearMap w)
      rw [← h2]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [ContinuousLinearMap.adjoint_inner_right]
      rfl
    rw [h1]
    exact Finset.measurable_sum _ fun i _ => ((hFmeas (e i)).inner measurable_const).smul_const _

private theorem chord_estimate {c p n K : ℝ} (hc : 0 ≤ c) (hp : 0 ≤ p) (hn : 0 ≤ n) (hK : 0 ≤ K)
    (hKc : K * c ≤ 1 / 2) (h : c ^ 2 = p ^ 2 + n ^ 2) (hnc : n ≤ K * c ^ 2) :
    c * (1 - K ^ 2 * c ^ 2) ≤ p ∧ c / 2 ≤ p := by
  have h1 : n ^ 2 ≤ (K * c ^ 2) ^ 2 := by gcongr
  have h2 : (K * c) ^ 2 ≤ 1 / 4 := by nlinarith [mul_nonneg hK hc]
  have h3 : 0 ≤ (K * c) ^ 2 := sq_nonneg _
  set q := (K * c) ^ 2 with hq
  have h4 : (K * c ^ 2) ^ 2 = q * c ^ 2 := by rw [hq]; ring
  have h5 : K ^ 2 * c ^ 2 = q := by rw [hq]; ring
  have h6 : c ^ 2 * (1 - q) ≤ p ^ 2 := by nlinarith
  rw [h5]
  constructor
  · refine abs_le_of_sq_le_sq' ?_ hp |>.2
    calc (c * (1 - q)) ^ 2 = c ^ 2 * (1 - q) * (1 - q) := by ring
      _ ≤ c ^ 2 * (1 - q) * 1 := by
        have : 0 ≤ c ^ 2 * (1 - q) := mul_nonneg (sq_nonneg c) (by linarith)
        gcongr; linarith
      _ ≤ p ^ 2 := by linarith
  · refine abs_le_of_sq_le_sq' ?_ hp |>.2
    nlinarith [sq_nonneg c]

theorem FrameField.exists_isInjRadius {d m : ℕ} {M : Set (Euc m)} {𝔾 : GraphSystem d M}
    (Φ : FrameField 𝔾) : ∃ inj C : ℝ, IsInjRadius Φ inj C := by
  have hK := 𝔾.K_pos
  have hr := 𝔾.r_pos
  obtain ⟨C₁, ρ₁, hC₁, hρ₁, htan⟩ := 𝔾.exists_norm_ι_sub_le
  obtain ⟨Cg, ρg, hCg, hρg, hgeo⟩ := 𝔾.exists_geodesicDist_le
  set K := 𝔾.K with hKdef
  set inj := min (min (ρ₁ / 2) (𝔾.r / 2)) (min (1 / (2 * K)) ρg) with hinj
  have hinj0 : 0 < inj := by positivity
  have h1 : inj ≤ ρ₁ / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have h2 : inj ≤ 𝔾.r / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have h3 : K * inj ≤ 1 / 2 := by
    have : inj ≤ 1 / (2 * K) := (min_le_right _ _).trans (min_le_left _ _)
    rw [le_div_iff₀ (by positivity)] at this; linarith
  have h4 : inj ≤ ρg := (min_le_right _ _).trans (min_le_right _ _)
  have hCle : ∀ s ∈ ({C₁, K, Cg, Cg + K ^ 2} : Set ℝ), s ≤ C₁ + K + Cg + K ^ 2 := by
    have := sq_nonneg K
    rintro s (rfl | rfl | rfl | rfl) <;> linarith
  have hgc : ∀ x ∈ M, ∀ y ∈ M, ‖x - y‖ ≤ inj → geodesicDist M x y ≠ ⊤ ∧
      (geodesicDist M x y).toReal ≤ ‖x - y‖ * (1 + Cg * ‖x - y‖ ^ 2) := fun x hx y hy hxy => by
    have h5 := hgeo x hx y hy (hxy.trans h4)
    refine ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top h5, ?_⟩
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) h5
  have hcg : ∀ x y, geodesicDist M x y ≠ ⊤ → ‖x - y‖ ≤ (geodesicDist M x y).toReal := fun x y h =>
    (ENNReal.ofReal_le_iff_le_toReal h).mp (ofReal_norm_sub_le_geodesicDist x y)
  have halm : ∀ x ∈ M, ∀ y ∈ M, ‖x - y‖ ≤ inj →
      ‖(y - x) - Φ.F x (Φ.coord x (y - x))‖ ≤ K * ‖x - y‖ ^ 2 := fun x hx y hy hxy => by
    rw [Φ.F_coord hx, norm_sub_rev x y]
    exact 𝔾.norm_sub_ι_coord_le hx hy (by rw [norm_sub_rev]; linarith)
  have hp : ∀ x ∈ M, ∀ y ∈ M, ‖x - y‖ ≤ inj → ‖Φ.coord x (y - x)‖ ≤ ‖x - y‖ ∧
      ‖x - y‖ * (1 - K ^ 2 * ‖x - y‖ ^ 2) ≤ ‖Φ.coord x (y - x)‖ ∧
      ‖x - y‖ / 2 ≤ ‖Φ.coord x (y - x)‖ := fun x hx y hy hxy => by
    have h5 := Φ.norm_sq_eq x (y - x)
    have h6 := halm x hx y hy hxy
    have h7 : ‖y - x‖ = ‖x - y‖ := norm_sub_rev _ _
    have h7' := Φ.norm_coord_le x (y - x)
    rw [h7] at h5 h7'
    exact ⟨h7', chord_estimate (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) hK.le
      ((mul_le_mul_of_nonneg_left hxy hK.le).trans h3) h5 h6⟩
  have hself : ∀ x ∈ M, ∀ y ∈ M, ‖x - y‖ ≤ inj → ‖Φ.coord x (y - x)‖ = 0 → x = y :=
    fun x hx y hy hxy h => by
      have h5 := (hp x hx y hy hxy).2.2
      rw [h] at h5
      exact sub_eq_zero.mp (norm_le_zero_iff.mp (by linarith))
  refine ⟨inj, C₁ + K + Cg + K ^ 2, hinj0, by positivity, fun x hx y hy hxy => ?_,
    fun x hx y hy ht hle => ?_, fun x hx y hy ht hle => ?_, fun x hx y hy hxy w => ?_,
    fun x hx y hy hxy => ?_⟩
  · obtain ⟨h5, h6⟩ := hgc x hx y hy hxy
    refine ⟨h5, h6.trans ?_⟩
    have := hCle Cg (by simp)
    gcongr
  · have hxy := (hcg x y ht).trans hle
    rw [FrameField.logCoord, norm_smul, norm_div, norm_norm, Real.norm_of_nonneg ENNReal.toReal_nonneg]
    rcases eq_or_ne ‖Φ.coord x (y - x)‖ 0 with h0 | h0
    · have h5 := hself x hx y hy hxy h0
      subst h5
      rw [geodesicDist_self hx]; simp
    · exact div_mul_cancel₀ _ h0
  · have hxy := (hcg x y ht).trans hle
    rcases eq_or_ne ‖Φ.coord x (y - x)‖ 0 with h0 | h0
    · have h5 := hself x hx y hy hxy h0
      subst h5
      have h6 : Φ.coord x (x - x) = 0 := norm_eq_zero.mp h0
      rw [FrameField.logCoord, h6]; simp
    · have h5 : Φ.logCoord x y - Φ.coord x (y - x) =
          ((geodesicDist M x y).toReal / ‖Φ.coord x (y - x)‖ - 1) • Φ.coord x (y - x) := by
        rw [FrameField.logCoord, sub_smul, one_smul]
      have h6 : ((geodesicDist M x y).toReal / ‖Φ.coord x (y - x)‖ - 1) * ‖Φ.coord x (y - x)‖ =
          (geodesicDist M x y).toReal - ‖Φ.coord x (y - x)‖ := by field_simp
      rw [h5, norm_smul, Real.norm_eq_abs, ← abs_norm (Φ.coord x (y - x)), ← abs_mul, abs_norm, h6]
      obtain ⟨h7, h8, -⟩ := hp x hx y hy hxy
      have h9 := (hgc x hx y hy hxy).2
      have h10 := hcg x y ht
      rw [abs_of_nonneg (by linarith)]
      calc _ ≤ (Cg + K ^ 2) * ‖x - y‖ ^ 3 := by nlinarith
        _ ≤ _ := by have := hCle (Cg + K ^ 2) (by simp); gcongr
  · rw [Φ.F_coord hx, Φ.F_coord hy]
    refine (htan x hx y hy (by linarith) w).trans ?_
    have := hCle C₁ (by simp)
    gcongr
  · refine (halm x hx y hy hxy).trans ?_
    have := hCle K (by simp)
    gcongr

private theorem measurable_geodesicDist_for_logCoord {d m : ℕ} {M : Set (Euc m)}
    (hM : IsClosed M) (𝔾 : GraphSystem d M) {x : Euc m} (hx : x ∈ M) :
    Measurable fun z => geodesicDist M z x := by
  exact 𝔾.measurable_geodesicDist hM hx

theorem FrameField.measurable_logCoord {d m : ℕ} {M : Set (Euc m)} (hM : IsClosed M)
    {𝔾 : GraphSystem d M} (Φ : FrameField 𝔾) {x : Euc m} (hx : x ∈ M) :
    Measurable fun z => Φ.logCoord z x := by
  have hchord : Measurable fun z => Φ.coord z (x - z) :=
    Φ.measurable_coord_chord x
  have hdist : Measurable fun z => (geodesicDist M z x).toReal :=
    ENNReal.measurable_toReal.comp
      (measurable_geodesicDist_for_logCoord hM 𝔾 hx)
  change Measurable fun z : Euc m =>
    ((geodesicDist M z x).toReal / ‖Φ.coord z (x - z)‖) • Φ.coord z (x - z)
  exact (hdist.div hchord.norm).smul hchord

end SphericalCrystallization
