-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.LinearAlgebra.FreeModule.PID
public import SphericalCrystallization.Theorems.T08_PointProcessCompact
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

@[expose] public section

namespace SphericalCrystallization

open scoped BigOperators Topology ENNReal Matrix Classical BoundedContinuousFunction
open MeasureTheory Filter

private lemma euc_symm_apply {n : ℕ} (f : Fin n → ℝ) (i : Fin n) :
    ((EuclideanSpace.equiv (Fin n) ℝ).symm f).ofLp i = f i := rfl

/-! ### Part 1: Weak-limit transfer (norm-orderedness, local finiteness, intensity 1, pair sums) -/

/-- Local finiteness predicate for a configuration `ω : Cfg d`: for every `L : ℕ`, eventually
`ω k` lies outside `B(0, L)`. -/
def LocallyFinite {d : ℕ} (ω : Cfg d) : Prop :=
  ∀ L : ℕ, ∃ K : ℕ, radThresh (L : ℝ) < sphereLast (ω K)

/-- Support set of finite points of `ω : Cfg d` in `Euc d`. -/
def cloudSupp {d : ℕ} (ω : Cfg d) : Set (Euc d) :=
  { u : Euc d | ∃ k : ℕ, ω k ≠ northPole d ∧ stereoInv (ω k) = u }

/-- Continuous integral convergence for any continuous `F : Cfg d → ℝ` along a weakly convergent
sequence of probability measures on the compact space `Cfg d`. -/
lemma tendsto_integral_of_continuous {d : ℕ} {Pseq : ℕ → ProbabilityMeasure (Cfg d)}
    {P : ProbabilityMeasure (Cfg d)} (htend : Tendsto Pseq atTop (nhds P))
    {F : Cfg d → ℝ} (hF : Continuous F) :
    Tendsto (fun n : ℕ => ∫ ω, F ω ∂(Pseq n : Measure (Cfg d)))
      atTop (nhds (∫ ω, F ω ∂(P : Measure (Cfg d)))) := by
  let f : Cfg d →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact ⟨F, hF⟩
  simpa [f] using ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp htend f

/-- Any subsequential weak limit `P` of `cloudMeasure M (X ∘ φ)` is `P`-a.s. norm-ordered. -/
lemma weak_limit_isNormOrdered {d m : ℕ} (M : HomogeneousManifold d m)
    (X : ∀ N : ℕ, Config M.carrier N) {φ : ℕ → ℕ} {P : ProbabilityMeasure (Cfg d)}
    (htend : Tendsto (fun j => cloudMeasure M (X (φ j))) atTop (nhds P)) :
    ∀ᵐ ω ∂(P : Measure (Cfg d)), IsNormOrdered ω := by
  have hclosed := isClosed_isNormOrdered d
  have hlim := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto htend hclosed
  have hconst : (fun j : ℕ => (cloudMeasure M (X (φ j)) : Measure (Cfg d)) { ω | IsNormOrdered ω }) =
      fun _ => (1 : ℝ≥0∞) := by
    ext j; exact cloudMeasure_isNormOrdered M (X (φ j))
  rw [hconst, limsup_const] at hlim
  have h1 : (P : Measure (Cfg d)) { ω | IsNormOrdered ω } = 1 :=
    le_antisymm (by rw [← measure_univ (μ := (P : Measure (Cfg d)))]; exact measure_mono (Set.subset_univ _)) hlim
  rw [ae_iff]
  have hcomp := measure_compl (μ := (P : Measure (Cfg d))) hclosed.measurableSet (measure_ne_top _ _)
  rw [measure_univ, h1, tsub_self] at hcomp
  exact hcomp

/-- Uniform second-moment bound on truncated radial bump sums under any weak limit `P`. -/
lemma weak_limit_second_moment {d m : ℕ} (Λ : UnitLattice d) (M : HomogeneousManifold d m)
    (hd : 2 ≤ d) (X : ∀ N : ℕ, Config M.carrier N)
    (hH1 : Tendsto (fun N : ℕ => gaussH M.vol d (X N).1 1) atTop (nhds (Λ.thetaSeries 1)))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {P : ProbabilityMeasure (Cfg d)}
    (htend : Tendsto (fun j => cloudMeasure M (X (φ j))) atTop (nhds P))
    (L : ℝ) (hL : 0 < L) :
    ∃ C_L : ℝ, 0 < C_L ∧
      ∀ K : ℕ, (∫ ω, (∑ k ∈ Finset.range K, extCont (radialBump L (L + 1)) (ω k)) ^ 2
        ∂(P : Measure (Cfg d))) ≤ C_L := by
  rcases second_moment_bound Λ M hd X hH1 L hL with ⟨C_L, N₀, hCL_pos, hbd⟩
  refine ⟨C_L, hCL_pos, fun K => ?_⟩
  let f : Euc d → ℝ := radialBump L (L + 1)
  have hf_ext : Continuous (extCont f) :=
    continuous_extCont (radialBump_continuous L (L + 1))
      ⟨L + 1, by linarith, fun v hv => radialBump_eq_zero (by linarith) hv⟩
  have hcont_K : Continuous (fun ω : Cfg d => (∑ k ∈ Finset.range K, extCont f (ω k)) ^ 2) :=
    (continuous_finsetSum _ fun k _ => hf_ext.comp (continuous_apply k)).pow 2
  have hlim_K := tendsto_integral_of_continuous htend hcont_K
  refine le_of_tendsto hlim_K ?_
  filter_upwards [(hφ.tendsto_atTop).eventually (eventually_ge_atTop N₀)] with j hj
  -- Pointwise `(∑_{k < K} ...)^2 ≤ (∑'_k ...)^2` on `cloudMeasure M (X (φ j))`!
  have hN := φ j
  have hmono : (∫ ω, (∑ k ∈ Finset.range K, extCont f (ω k)) ^ 2 ∂(cloudMeasure M (X (φ j)) : Measure (Cfg d))) ≤
      ∫ ω, (∑' k : ℕ, extCont f (ω k)) ^ 2 ∂(cloudMeasure M (X (φ j)) : Measure (Cfg d)) := by
    have hfin_ae : ∀ᵐ ω ∂(cloudMeasure M (X (φ j)) : Measure (Cfg d)),
        ∀ k : ℕ, φ j ≤ k → ω k = northPole d := by
      have : IsProbabilityMeasure M.probMeasure := probMeasure_isProbabilityMeasure M
      have hset : MeasurableSet { ω : Cfg d | ∀ k : ℕ, φ j ≤ k → ω k = northPole d } := by
        have : { ω : Cfg d | ∀ k : ℕ, φ j ≤ k → ω k = northPole d } =
            ⋂ (k : { k : ℕ // φ j ≤ k }), { ω : Cfg d | ω k.1 = northPole d } := by ext ω; simp
        rw [this]
        exact MeasurableSet.iInter fun k => (isClosed_eq (continuous_apply k.1) continuous_const).measurableSet
      have hprob1 : ((cloudMeasure M (X (φ j)) : Measure (Cfg d))
          { ω : Cfg d | ∀ k : ℕ, φ j ≤ k → ω k = northPole d }) = 1 := by
        change Measure.map (localCloud M (X (φ j)).1) M.probMeasure _ = 1
        rw [Measure.map_apply (measurable_localCloud M (X (φ j))) hset]
        have huniv : localCloud M (X (φ j)).1 ⁻¹' { ω : Cfg d | ∀ k : ℕ, φ j ≤ k → ω k = northPole d } = Set.univ := by
          ext z; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
          intro k hk; simp [localCloud, sortVec, not_lt.mpr hk]
        rw [huniv, measure_univ]
      have hae : ∀ᵐ ω ∂(cloudMeasure M (X (φ j)) : Measure (Cfg d)), ∀ k : ℕ, φ j ≤ k → ω k = northPole d := by
        rw [ae_iff]
        have hcomp := measure_compl (μ := (cloudMeasure M (X (φ j)) : Measure (Cfg d))) hset (measure_ne_top _ _)
        rw [measure_univ, hprob1, tsub_self] at hcomp; exact hcomp
      exact hae
    -- Wait: refactor `hfin_ae` cleanly using `hae` directly!
    have hfin_ae' : ∀ᵐ ω ∂(cloudMeasure M (X (φ j)) : Measure (Cfg d)),
        (∑' k : ℕ, extCont f (ω k)) = ∑ k ∈ Finset.range (φ j), extCont f (ω k) :=
      hfin_ae.mono fun ω hω => tsum_eq_sum fun k hk => by
        simp only [Finset.mem_range, not_lt] at hk; rw [hω k hk, extCont_northPole]
    have hcont_N : Continuous (fun ω : Cfg d => (∑ k ∈ Finset.range (φ j), extCont f (ω k)) ^ 2) :=
      (continuous_finsetSum _ fun k _ => hf_ext.comp (continuous_apply k)).pow 2
    have hint_K : Integrable (fun ω : Cfg d => (∑ k ∈ Finset.range K, extCont f (ω k)) ^ 2)
        (cloudMeasure M (X (φ j)) : Measure (Cfg d)) :=
      hcont_K.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hint_N : Integrable (fun ω : Cfg d => (∑ k ∈ Finset.range (φ j), extCont f (ω k)) ^ 2)
        (cloudMeasure M (X (φ j)) : Measure (Cfg d)) :=
      hcont_N.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    conv_rhs => rw [integral_congr_ae (hfin_ae'.mono fun ω h => by rw [h])]
    refine integral_mono_ae hint_K hint_N ?_
    filter_upwards [hfin_ae] with ω hω
    have hle : (∑ k ∈ Finset.range K, extCont f (ω k)) ≤ ∑ k ∈ Finset.range (φ j), extCont f (ω k) := by
      have hnn : ∀ k, 0 ≤ extCont f (ω k) := fun k => by
        unfold extCont; split_ifs
        · exact le_rfl
        · exact radialBump_nonneg L (L + 1) _
      calc ∑ k ∈ Finset.range K, extCont f (ω k)
          ≤ ∑ k ∈ Finset.range (max K (φ j)), extCont f (ω k) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (le_max_left K (φ j))) fun k _ _ => hnn k
        _ = ∑ k ∈ Finset.range (φ j), extCont f (ω k) := by
            symm; exact Finset.sum_subset (Finset.range_mono (le_max_right K (φ j))) fun k _ hk => by
              simp only [Finset.mem_range, not_lt] at hk; rw [hω k hk, extCont_northPole]
    exact pow_le_pow_left₀ (Finset.sum_nonneg fun k _ => by
      unfold extCont; split_ifs
      · exact le_rfl
      · exact radialBump_nonneg L (L + 1) _) hle 2
  exact hmono.trans (hbd (φ j) hj)

/-- Any weak limit `P` of `cloudMeasure M (X ∘ φ)` is `P`-a.s. locally finite. -/
lemma weak_limit_locally_finite {d m : ℕ} (Λ : UnitLattice d) (M : HomogeneousManifold d m)
    (hd : 2 ≤ d) (X : ∀ N : ℕ, Config M.carrier N)
    (hH1 : Tendsto (fun N : ℕ => gaussH M.vol d (X N).1 1) atTop (nhds (Λ.thetaSeries 1)))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {P : ProbabilityMeasure (Cfg d)}
    (htend : Tendsto (fun j => cloudMeasure M (X (φ j))) atTop (nhds P)) :
    ∀ᵐ ω ∂(P : Measure (Cfg d)), LocallyFinite ω := by
  have hord := weak_limit_isNormOrdered M X htend
  have hL_ae : ∀ L : ℕ, ∀ᵐ ω ∂(P : Measure (Cfg d)), ∃ K : ℕ, radThresh (L : ℝ) < sphereLast (ω K) := by
    intro L
    rcases weak_limit_second_moment Λ M hd X hH1 hφ htend ((L : ℝ) + 1) (by positivity) with ⟨C_L, _, hbd⟩
    let f : Euc d → ℝ := radialBump ((L : ℝ) + 1) ((L : ℝ) + 1 + 1)
    have hf_ext : Continuous (extCont f) :=
      continuous_extCont (radialBump_continuous _ _)
        ⟨(L : ℝ) + 1 + 1, by positivity, fun v hv => radialBump_eq_zero (by linarith) hv⟩
    let S : ℕ → Cfg d → ℝ≥0∞ := fun K ω => ENNReal.ofReal ((∑ k ∈ Finset.range K, extCont f (ω k)) ^ 2)
    have hS_meas : ∀ K, Measurable (S K) := fun K =>
      ENNReal.continuous_ofReal.measurable.comp
        ((continuous_finsetSum _ fun k _ => hf_ext.comp (continuous_apply k)).pow 2).measurable
    have hS_mono : Monotone S := by
      intro K₁ K₂ hK ω
      apply ENNReal.ofReal_le_ofReal
      refine pow_le_pow_left₀ (Finset.sum_nonneg fun k _ => by
        unfold extCont; split_ifs
        · exact le_rfl
        · exact radialBump_nonneg _ _ _) ?_ 2
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hK) fun k _ _ => by
        unfold extCont; split_ifs
        · exact le_rfl
        · exact radialBump_nonneg _ _ _
    have hsup_lt : (∫⁻ ω, ⨆ K : ℕ, S K ω ∂(P : Measure (Cfg d))) < ⊤ := by
      rw [lintegral_iSup hS_meas hS_mono]
      have hle_C : (⨆ K : ℕ, ∫⁻ ω, S K ω ∂(P : Measure (Cfg d))) ≤ ENNReal.ofReal C_L := by
        refine iSup_le fun K => ?_
        have hcont_K : Continuous (fun ω : Cfg d => (∑ k ∈ Finset.range K, extCont f (ω k)) ^ 2) :=
          (continuous_finsetSum _ fun k _ => hf_ext.comp (continuous_apply k)).pow 2
        have hint_K : Integrable (fun ω : Cfg d => (∑ k ∈ Finset.range K, extCont f (ω k)) ^ 2) (P : Measure (Cfg d)) :=
          hcont_K.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        rw [← ofReal_integral_eq_lintegral_ofReal hint_K (Eventually.of_forall fun ω => sq_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (hbd K)
      exact hle_C.trans_lt ENNReal.ofReal_lt_top
    have hae_fin : ∀ᵐ ω ∂(P : Measure (Cfg d)), (⨆ K : ℕ, S K ω) < ⊤ :=
      ae_lt_top (Measurable.iSup hS_meas) hsup_lt.ne
    filter_upwards [hord, hae_fin] with ω hω_ord hω_fin
    by_contra hnot; push Not at hnot
    -- If `∀ K, sphereLast (ω K) ≤ radThresh L`, then `∀ k, extCont f (ω k) = 1`, so `S K ω = ofReal (K^2) → ∞`!
    have hall1 : ∀ k : ℕ, extCont f (ω k) = 1 := fun k => by
      have hle := hnot k
      have hmem := (sphereLast_le_radThresh_iff (Nat.cast_nonneg L)).mp hle
      unfold extCont
      simp only [hmem.1, ↓reduceIte]
      exact radialBump_eq_one (by linarith) (hmem.2.trans (by linarith))
    have hK_le : ∀ K : ℕ, ENNReal.ofReal ((K : ℝ) ^ 2) ≤ ⨆ K' : ℕ, S K' ω := fun K => by
      refine le_trans ?_ (le_iSup (fun K' => S K' ω) K)
      dsimp [S]; simp [hall1]
    have hK0 : ∃ K : ℕ, (⨆ K' : ℕ, S K' ω).toReal < (K : ℝ) ^ 2 := by
      obtain ⟨K, hK⟩ := exists_nat_gt (max (⨆ K' : ℕ, S K' ω).toReal 1)
      refine ⟨K, ?_⟩
      have h1 : 1 < (K : ℝ) := lt_of_le_of_lt (le_max_right _ _) hK
      have h2 : (⨆ K' : ℕ, S K' ω).toReal < (K : ℝ) := lt_of_le_of_lt (le_max_left _ _) hK
      nlinarith
    rcases hK0 with ⟨K, hK⟩
    have h1 := ENNReal.toReal_mono hω_fin.ne (hK_le K)
    rw [ENNReal.toReal_ofReal (sq_nonneg _)] at h1
    linarith
  exact ae_all_iff.mpr hL_ae

/-- Exact radial intensity `1` of any weak limit `P`: for every nonnegative continuous radial
`f : Euc d → ℝ` supported inside `B(0, L)` (`L > 0`), `∫ ω, ∑' k, extCont f (ω k) ∂P = ∫ f`. -/
lemma weak_limit_radial_intensity {d m : ℕ} (Λ : UnitLattice d) (M : HomogeneousManifold d m)
    (hd : 2 ≤ d) (X : ∀ N : ℕ, Config M.carrier N)
    (hH1 : Tendsto (fun N : ℕ => gaussH M.vol d (X N).1 1) atTop (nhds (Λ.thetaSeries 1)))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {P : ProbabilityMeasure (Cfg d)}
    (htend : Tendsto (fun j => cloudMeasure M (X (φ j))) atTop (nhds P))
    (f : Euc d → ℝ) (hf_cont : Continuous f) (hf_nn : ∀ u, 0 ≤ f u)
    (hf_rad : ∀ u v, ‖u‖ = ‖v‖ → f u = f v)
    (L : ℝ) (hL : 0 < L) (hf_supp : ∀ u, L ≤ ‖u‖ → f u = 0) :
    Integrable (fun ω : Cfg d => ∑' k : ℕ, extCont f (ω k)) (P : Measure (Cfg d)) ∧
    (∫ ω, (∑' k : ℕ, extCont f (ω k)) ∂(P : Measure (Cfg d))) = ∫ u : Euc d, f u ∂volume := by
  have hf_cs : HasCompactSupport f := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Euc d) L) ?_
    intro u hu; rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hgt; push Not at hgt; exact hu (hf_supp u hgt.le)
  have hf_ext : Continuous (extCont f) := continuous_extCont hf_cont ⟨L, hL.le, hf_supp⟩
  have hf_ext_nn : ∀ y, 0 ≤ extCont f y := fun y => by
    unfold extCont; split_ifs
    · exact le_rfl
    · exact hf_nn _
  obtain ⟨Cf, hCf⟩ := (isCompact_univ : IsCompact (Set.univ : Set (SpherePt d))).exists_bound_of_continuousOn
    hf_ext.continuousOn
  let Mf : ℝ := max Cf 0 + 1
  have hMf_pos : 0 < Mf := by dsimp [Mf]; positivity
  have hf_le_Mf : ∀ y : SpherePt d, extCont f y ≤ Mf := fun y => by
    have h := hCf y (Set.mem_univ _); rw [Real.norm_of_nonneg (hf_ext_nn y)] at h
    dsimp [Mf]; linarith [le_max_left Cf 0]
  rcases second_moment_bound Λ M hd X hH1 L hL with ⟨C_L, N₀, hCL_pos, hbd2⟩
  have hrad_lim := (tendsto_radial_linear_stat M X f hf_cont hf_cs hf_rad).comp hφ.tendsto_atTop
  -- For EVERY `K ≥ 1`:
  -- `∫ f - (Mf / K) * C_L ≤ ∫ ω, (∑_{k < K} extCont f (ω k)) ∂P ≤ ∫ f`!
  have hK_bounds : ∀ K : ℕ, 1 ≤ K →
      (∫ u : Euc d, f u ∂volume) - (Mf / (K : ℝ)) * C_L ≤
        (∫ ω, (∑ k ∈ Finset.range K, extCont f (ω k)) ∂(P : Measure (Cfg d))) ∧
      (∫ ω, (∑ k ∈ Finset.range K, extCont f (ω k)) ∂(P : Measure (Cfg d))) ≤
        ∫ u : Euc d, f u ∂volume := by
    intro K hK1
    have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK1
    have hcont_K : Continuous (fun ω : Cfg d => ∑ k ∈ Finset.range K, extCont f (ω k)) :=
      continuous_finsetSum _ fun k _ => hf_ext.comp (continuous_apply k)
    have hlim_K := tendsto_integral_of_continuous htend hcont_K
    have h_upper : (∫ ω, (∑ k ∈ Finset.range K, extCont f (ω k)) ∂(P : Measure (Cfg d))) ≤
        ∫ u : Euc d, f u ∂volume := by
      refine le_of_tendsto_of_tendsto hlim_K hrad_lim ?_
      filter_upwards with j
      -- Pointwise `∑_{k < K} ≤ ∑'_k` on `cloudMeasure M (X (φ j))`!
      have : IsProbabilityMeasure M.probMeasure := probMeasure_isProbabilityMeasure M
      have hset : MeasurableSet { ω : Cfg d | ∀ k : ℕ, φ j ≤ k → ω k = northPole d } := by
        have : { ω : Cfg d | ∀ k : ℕ, φ j ≤ k → ω k = northPole d } =
            ⋂ (k : { k : ℕ // φ j ≤ k }), { ω : Cfg d | ω k.1 = northPole d } := by ext ω; simp
        rw [this]
        exact MeasurableSet.iInter fun k => (isClosed_eq (continuous_apply k.1) continuous_const).measurableSet
      have hae : ∀ᵐ ω ∂(cloudMeasure M (X (φ j)) : Measure (Cfg d)), ∀ k : ℕ, φ j ≤ k → ω k = northPole d := by
        have hprob1 : ((cloudMeasure M (X (φ j)) : Measure (Cfg d))
            { ω : Cfg d | ∀ k : ℕ, φ j ≤ k → ω k = northPole d }) = 1 := by
          change Measure.map (localCloud M (X (φ j)).1) M.probMeasure _ = 1
          rw [Measure.map_apply (measurable_localCloud M (X (φ j))) hset]
          have huniv : localCloud M (X (φ j)).1 ⁻¹' { ω : Cfg d | ∀ k : ℕ, φ j ≤ k → ω k = northPole d } = Set.univ := by
            ext z; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
            intro k hk; simp [localCloud, sortVec, not_lt.mpr hk]
          rw [huniv, measure_univ]
        rw [ae_iff]
        have hcomp := measure_compl (μ := (cloudMeasure M (X (φ j)) : Measure (Cfg d))) hset (measure_ne_top _ _)
        rw [measure_univ, hprob1, tsub_self] at hcomp; exact hcomp
      have hcont_N : Continuous (fun ω : Cfg d => ∑ k ∈ Finset.range (φ j), extCont f (ω k)) :=
        continuous_finsetSum _ fun k _ => hf_ext.comp (continuous_apply k)
      have hsum_ae : ∀ᵐ ω ∂(cloudMeasure M (X (φ j)) : Measure (Cfg d)),
          (∑' k : ℕ, extCont f (ω k)) = ∑ k ∈ Finset.range (φ j), extCont f (ω k) :=
        hae.mono fun ω hω => tsum_eq_sum fun k hk => by
          simp only [Finset.mem_range, not_lt] at hk; rw [hω k hk, extCont_northPole]
      dsimp only [Function.comp_apply]
      conv_rhs => rw [integral_congr_ae hsum_ae]
      refine integral_mono_ae (hcont_K.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (hcont_N.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) ?_
      filter_upwards [hae] with ω hω
      calc ∑ k ∈ Finset.range K, extCont f (ω k)
          ≤ ∑ k ∈ Finset.range (max K (φ j)), extCont f (ω k) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (le_max_left K (φ j))) fun k _ _ => hf_ext_nn _
        _ = ∑ k ∈ Finset.range (φ j), extCont f (ω k) := by
            symm; exact Finset.sum_subset (Finset.range_mono (le_max_right K (φ j))) fun k _ hk => by
              simp only [Finset.mem_range, not_lt] at hk; rw [hω k hk, extCont_northPole]
    have h_lower : (∫ u : Euc d, f u ∂volume) - (Mf / (K : ℝ)) * C_L ≤
        ∫ ω, (∑ k ∈ Finset.range K, extCont f (ω k)) ∂(P : Measure (Cfg d)) := by
      refine le_of_tendsto_of_tendsto (hrad_lim.sub tendsto_const_nhds) hlim_K ?_
      filter_upwards [(hφ.tendsto_atTop).eventually (eventually_ge_atTop N₀)] with j hj
      let bL : Euc d → ℝ := radialBump L (L + 1)
      have hbL_ext : Continuous (extCont bL) :=
        continuous_extCont (radialBump_continuous L (L + 1))
          ⟨L + 1, by linarith, fun v hv => radialBump_eq_zero (by linarith) hv⟩
      have hbL_nn : ∀ y, 0 ≤ extCont bL y := fun y => by
        unfold extCont; split_ifs
        · exact le_rfl
        · exact radialBump_nonneg L (L + 1) _
      have : IsProbabilityMeasure M.probMeasure := probMeasure_isProbabilityMeasure M
      have hset : MeasurableSet { ω : Cfg d | ∀ k : ℕ, φ j ≤ k → ω k = northPole d } := by
        have : { ω : Cfg d | ∀ k : ℕ, φ j ≤ k → ω k = northPole d } =
            ⋂ (k : { k : ℕ // φ j ≤ k }), { ω : Cfg d | ω k.1 = northPole d } := by ext ω; simp
        rw [this]
        exact MeasurableSet.iInter fun k => (isClosed_eq (continuous_apply k.1) continuous_const).measurableSet
      have hae_fin : ∀ᵐ ω ∂(cloudMeasure M (X (φ j)) : Measure (Cfg d)), ∀ k : ℕ, φ j ≤ k → ω k = northPole d := by
        have hprob1 : ((cloudMeasure M (X (φ j)) : Measure (Cfg d))
            { ω : Cfg d | ∀ k : ℕ, φ j ≤ k → ω k = northPole d }) = 1 := by
          change Measure.map (localCloud M (X (φ j)).1) M.probMeasure _ = 1
          rw [Measure.map_apply (measurable_localCloud M (X (φ j))) hset]
          have huniv : localCloud M (X (φ j)).1 ⁻¹' { ω : Cfg d | ∀ k : ℕ, φ j ≤ k → ω k = northPole d } = Set.univ := by
            ext z; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
            intro k hk; simp [localCloud, sortVec, not_lt.mpr hk]
          rw [huniv, measure_univ]
        rw [ae_iff]
        have hcomp := measure_compl (μ := (cloudMeasure M (X (φ j)) : Measure (Cfg d))) hset (measure_ne_top _ _)
        rw [measure_univ, hprob1, tsub_self] at hcomp; exact hcomp
      have hae_ord : ∀ᵐ ω ∂(cloudMeasure M (X (φ j)) : Measure (Cfg d)), IsNormOrdered ω := by
        rw [ae_iff]
        have hcomp := measure_compl (μ := (cloudMeasure M (X (φ j)) : Measure (Cfg d)))
          (isClosed_isNormOrdered d).measurableSet (measure_ne_top _ _)
        rw [measure_univ, cloudMeasure_isNormOrdered M (X (φ j)), tsub_self] at hcomp; exact hcomp
      have hcont_N : Continuous (fun ω : Cfg d => ∑ k ∈ Finset.range (φ j), extCont f (ω k)) :=
        continuous_finsetSum _ fun k _ => hf_ext.comp (continuous_apply k)
      have hcont_b2 : Continuous (fun ω : Cfg d => (∑ k ∈ Finset.range (φ j), extCont bL (ω k)) ^ 2) :=
        (continuous_finsetSum _ fun k _ => hbL_ext.comp (continuous_apply k)).pow 2
      have hsum_ae : ∀ᵐ ω ∂(cloudMeasure M (X (φ j)) : Measure (Cfg d)),
          (∑' k : ℕ, extCont f (ω k)) = ∑ k ∈ Finset.range (φ j), extCont f (ω k) :=
        hae_fin.mono fun ω hω => tsum_eq_sum fun k hk => by
          simp only [Finset.mem_range, not_lt] at hk; rw [hω k hk, extCont_northPole]
      have hb2_ae : ∀ᵐ ω ∂(cloudMeasure M (X (φ j)) : Measure (Cfg d)),
          (∑' k : ℕ, extCont bL (ω k)) ^ 2 = (∑ k ∈ Finset.range (φ j), extCont bL (ω k)) ^ 2 :=
        hae_fin.mono fun ω hω => by
          congr 1; exact tsum_eq_sum fun k hk => by
            simp only [Finset.mem_range, not_lt] at hk; rw [hω k hk, extCont_northPole]
      -- Norm-ordered tail bound: `∑_{k < φ j} f - ∑_{k < K} f ≤ (Mf / K) * (∑_{k < φ j} bL)^2`!
      have htail_pt : ∀ᵐ ω ∂(cloudMeasure M (X (φ j)) : Measure (Cfg d)),
          (∑ k ∈ Finset.range (φ j), extCont f (ω k)) - (∑ k ∈ Finset.range K, extCont f (ω k)) ≤
          (Mf / (K : ℝ)) * (∑ k ∈ Finset.range (φ j), extCont bL (ω k)) ^ 2 := by
        filter_upwards [hae_fin, hae_ord] with ω hfin hord
        by_cases hle_rad : radThresh L ≤ sphereLast (ω K)
        · -- Every `k ≥ K` has `sphereLast (ω k) ≥ radThresh L`, so `extCont f (ω k) = 0`!
          have hzero : ∀ k : ℕ, K ≤ k → extCont f (ω k) = 0 := fun k hk => by
            have h1 : radThresh L ≤ sphereLast (ω k) := hle_rad.trans (hord K k hk)
            by_cases hnp : ω k = northPole d
            · rw [hnp, extCont_northPole]
            · unfold extCont; simp only [hnp, ↓reduceIte]
              apply hf_supp
              by_contra hlt; push Not at hlt
              exact not_lt_of_ge h1 ((sphereLast_lt_radThresh_iff hL.le).mpr ⟨hnp, hlt⟩)
          have hdiff0 : (∑ k ∈ Finset.range (φ j), extCont f (ω k)) - (∑ k ∈ Finset.range K, extCont f (ω k)) ≤ 0 := by
            have h1 : (∑ k ∈ Finset.range (φ j), extCont f (ω k)) ≤ ∑ k ∈ Finset.range K, extCont f (ω k) := by
              calc _ ≤ ∑ k ∈ Finset.range (max (φ j) K), extCont f (ω k) :=
                    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (le_max_left _ _)) fun _ _ _ => hf_ext_nn _
                _ = ∑ k ∈ Finset.range K, extCont f (ω k) := by
                    symm; exact Finset.sum_subset (Finset.range_mono (le_max_right _ _)) fun k _ hk => by
                      simp only [Finset.mem_range, not_lt] at hk; exact hzero k hk
            linarith
          exact hdiff0.trans (by positivity)
        · -- `sphereLast (ω K) < radThresh L`, so ALL `m < K` have `bL (ω m) = 1` (and `m < φ j`)!
          push Not at hle_rad
          have hK_lt : K < φ j := by
            by_contra hge; push Not at hge
            have hnp := hfin K hge
            rw [hnp, sphereLast_northPole] at hle_rad
            exact not_lt_of_ge (radThresh_lt_one L).le hle_rad
          have hS_ge_K : (K : ℝ) ≤ ∑ m ∈ Finset.range (φ j), extCont bL (ω m) := by
            calc (K : ℝ) = ∑ _m ∈ Finset.range K, (1 : ℝ) := by simp
              _ = ∑ m ∈ Finset.range K, extCont bL (ω m) := by
                  refine Finset.sum_congr rfl fun m hm => ?_
                  have hmlt := Finset.mem_range.mp hm
                  have hlt : sphereLast (ω m) < radThresh L := lt_of_le_of_lt (hord m K hmlt.le) hle_rad
                  have hmem := (sphereLast_lt_radThresh_iff hL.le).mp hlt
                  unfold extCont; simp only [hmem.1, ↓reduceIte]
                  exact (radialBump_eq_one (by linarith) hmem.2.le).symm
              _ ≤ ∑ m ∈ Finset.range (φ j), extCont bL (ω m) :=
                  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hK_lt.le) fun _ _ _ => hbL_nn _
          have hf_le_bL : ∀ m : ℕ, extCont f (ω m) ≤ Mf * extCont bL (ω m) := fun m => by
            by_cases hnp : ω m = northPole d
            · simp [hnp, extCont_northPole]
            · unfold extCont; simp only [hnp, ↓reduceIte]
              by_cases hnorm : ‖stereoInv (ω m)‖ ≤ L
              · dsimp only [bL]; rw [radialBump_eq_one (by linarith) hnorm, mul_one]
                have h := hf_le_Mf (ω m); unfold extCont at h; simpa [hnp] using h
              · push Not at hnorm; rw [hf_supp _ hnorm.le]
                exact mul_nonneg hMf_pos.le (radialBump_nonneg L (L + 1) _)
          have hsum_le : (∑ m ∈ Finset.range (φ j), extCont f (ω m)) ≤
              Mf * ∑ m ∈ Finset.range (φ j), extCont bL (ω m) := by
            rw [Finset.mul_sum]; exact Finset.sum_le_sum fun m _ => hf_le_bL m
          have hK_nonneg : 0 ≤ ∑ k ∈ Finset.range K, extCont f (ω k) := Finset.sum_nonneg fun _ _ => hf_ext_nn _
          have hS_sq : ∑ m ∈ Finset.range (φ j), extCont bL (ω m) ≤
              ((∑ m ∈ Finset.range (φ j), extCont bL (ω m)) ^ 2) / (K : ℝ) := by
            rw [le_div_iff₀ hK_pos, sq]
            exact mul_le_mul_of_nonneg_left hS_ge_K (Finset.sum_nonneg fun _ _ => hbL_nn _)
          calc (∑ k ∈ Finset.range (φ j), extCont f (ω k)) - (∑ k ∈ Finset.range K, extCont f (ω k))
              ≤ ∑ k ∈ Finset.range (φ j), extCont f (ω k) := by linarith
            _ ≤ Mf * ∑ m ∈ Finset.range (φ j), extCont bL (ω m) := hsum_le
            _ ≤ Mf * (((∑ m ∈ Finset.range (φ j), extCont bL (ω m)) ^ 2) / (K : ℝ)) :=
                mul_le_mul_of_nonneg_left hS_sq hMf_pos.le
            _ = (Mf / (K : ℝ)) * (∑ m ∈ Finset.range (φ j), extCont bL (ω m)) ^ 2 := by ring
      have hint_N : Integrable (fun ω : Cfg d => ∑ k ∈ Finset.range (φ j), extCont f (ω k))
          (cloudMeasure M (X (φ j)) : Measure (Cfg d)) :=
        hcont_N.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hint_K : Integrable (fun ω : Cfg d => ∑ k ∈ Finset.range K, extCont f (ω k))
          (cloudMeasure M (X (φ j)) : Measure (Cfg d)) :=
        hcont_K.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hint_b2 : Integrable (fun ω : Cfg d => (∑ k ∈ Finset.range (φ j), extCont bL (ω k)) ^ 2)
          (cloudMeasure M (X (φ j)) : Measure (Cfg d)) :=
        hcont_b2.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hint_sub : Integrable (fun ω : Cfg d => (∑ k ∈ Finset.range (φ j), extCont f (ω k)) -
          (∑ k ∈ Finset.range K, extCont f (ω k))) (cloudMeasure M (X (φ j)) : Measure (Cfg d)) :=
        hint_N.sub hint_K
      have hint_mono := integral_mono_ae hint_sub (hint_b2.const_mul (Mf / (K : ℝ))) htail_pt
      rw [integral_sub hint_N hint_K, integral_const_mul] at hint_mono
      have hb2_le := hbd2 (φ j) hj
      rw [integral_congr_ae hb2_ae] at hb2_le
      dsimp only [Function.comp_apply]
      conv_lhs => rw [integral_congr_ae hsum_ae]
      have hmul := mul_le_mul_of_nonneg_left hb2_le (div_nonneg hMf_pos.le hK_pos.le)
      linarith
    exact ⟨h_lower, h_upper⟩
  -- Pass `K → ∞` by Monotone Convergence on `P`!
  have hord := weak_limit_isNormOrdered M X htend
  have hlf := weak_limit_locally_finite Λ M hd X hH1 hφ htend
  have hsum_eq_iSup : ∀ᵐ ω ∂(P : Measure (Cfg d)),
      ENNReal.ofReal (∑' k : ℕ, extCont f (ω k)) =
      ⨆ K : ℕ, ENNReal.ofReal (∑ k ∈ Finset.range K, extCont f (ω k)) := by
    filter_upwards [hord, hlf] with ω hω_ord hω_lf
    rcases hω_lf (Nat.ceil L) with ⟨K₀, hK₀⟩
    have hzero : ∀ k : ℕ, K₀ ≤ k → extCont f (ω k) = 0 := fun k hk => by
      have hL_le : L ≤ (Nat.ceil L : ℝ) := Nat.le_ceil L
      have hrad_le : radThresh L ≤ radThresh (Nat.ceil L : ℝ) :=
        radThresh_strictMonoOn.monotoneOn hL.le (Nat.cast_nonneg _) hL_le
      have hgt : radThresh L < sphereLast (ω k) := lt_of_le_of_lt hrad_le (lt_of_lt_of_le hK₀ (hω_ord K₀ k hk))
      by_cases hnp : ω k = northPole d
      · rw [hnp, extCont_northPole]
      · unfold extCont; simp only [hnp, ↓reduceIte]
        apply hf_supp
        by_contra hlt; push Not at hlt
        exact not_lt_of_ge ((sphereLast_le_radThresh_iff hL.le).mpr ⟨hnp, hlt.le⟩) hgt
    have htsum : (∑' k : ℕ, extCont f (ω k)) = ∑ k ∈ Finset.range K₀, extCont f (ω k) :=
      tsum_eq_sum fun k hk => hzero k (by simp only [Finset.mem_range, not_lt] at hk; exact hk)
    rw [htsum]
    refine le_antisymm (le_iSup (fun K => ENNReal.ofReal (∑ k ∈ Finset.range K, extCont f (ω k))) K₀)
      (iSup_le fun K => ENNReal.ofReal_le_ofReal ?_)
    calc ∑ k ∈ Finset.range K, extCont f (ω k)
        ≤ ∑ k ∈ Finset.range (max K K₀), extCont f (ω k) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (le_max_left K K₀)) fun _ _ _ => hf_ext_nn _
      _ = ∑ k ∈ Finset.range K₀, extCont f (ω k) := by
          symm; exact Finset.sum_subset (Finset.range_mono (le_max_right K K₀)) fun k _ hk =>
            hzero k (by simp only [Finset.mem_range, not_lt] at hk; exact hk)
  have hS_meas : ∀ K : ℕ, Measurable (fun ω : Cfg d => ENNReal.ofReal (∑ k ∈ Finset.range K, extCont f (ω k))) :=
    fun K => ENNReal.continuous_ofReal.measurable.comp
      (continuous_finsetSum _ fun k _ => hf_ext.comp (continuous_apply k)).measurable
  have hS_mono : Monotone (fun K : ℕ => fun ω : Cfg d => ENNReal.ofReal (∑ k ∈ Finset.range K, extCont f (ω k))) :=
    fun K₁ K₂ hK ω => ENNReal.ofReal_le_ofReal
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hK) fun _ _ _ => hf_ext_nn _)
  have hlint_eq : (∫⁻ ω, ENNReal.ofReal (∑' k : ℕ, extCont f (ω k)) ∂(P : Measure (Cfg d))) =
      ENNReal.ofReal (∫ u : Euc d, f u ∂volume) := by
    rw [lintegral_congr_ae hsum_eq_iSup, lintegral_iSup hS_meas hS_mono]
    have hK_eval : ∀ K : ℕ,
        (∫⁻ ω, ENNReal.ofReal (∑ k ∈ Finset.range K, extCont f (ω k)) ∂(P : Measure (Cfg d))) =
        ENNReal.ofReal (∫ ω, (∑ k ∈ Finset.range K, extCont f (ω k)) ∂(P : Measure (Cfg d))) := fun K => by
      have hcont_K : Continuous (fun ω : Cfg d => ∑ k ∈ Finset.range K, extCont f (ω k)) :=
        continuous_finsetSum _ fun k _ => hf_ext.comp (continuous_apply k)
      rw [← ofReal_integral_eq_lintegral_ofReal
        (hcont_K.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _) (μ := (P : Measure (Cfg d))))
        (Eventually.of_forall fun ω => Finset.sum_nonneg fun _ _ => hf_ext_nn _)]
    simp_rw [hK_eval]
    refine le_antisymm (iSup_le fun K => ?_) ?_
    · by_cases hK0 : K = 0
      · subst hK0; simp
      · exact ENNReal.ofReal_le_ofReal (hK_bounds K (by omega)).2
    · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
      have hε_pos : 0 < (ε : ℝ) := NNReal.coe_pos.mpr hε
      obtain ⟨K, hK⟩ := exists_nat_gt (max (Mf * C_L / (ε : ℝ)) 1)
      have hK1 : 1 ≤ K := by
        have : (1 : ℝ) < (K : ℝ) := lt_of_le_of_lt (le_max_right _ _) hK
        exact_mod_cast this.le
      have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK1
      have hsmall : (Mf / (K : ℝ)) * C_L < (ε : ℝ) := by
        have h1 : Mf * C_L / (ε : ℝ) < (K : ℝ) := lt_of_le_of_lt (le_max_left _ _) hK
        have h2 := (div_lt_iff₀ hε_pos).mp h1
        rw [div_mul_eq_mul_div, div_lt_iff₀ hK_pos]; linarith
      calc ENNReal.ofReal (∫ u : Euc d, f u ∂volume)
          ≤ ENNReal.ofReal (((∫ u : Euc d, f u ∂volume) - (Mf / (K : ℝ)) * C_L) + (ε : ℝ)) :=
            ENNReal.ofReal_le_ofReal (by linarith)
        _ ≤ ENNReal.ofReal ((∫ u : Euc d, f u ∂volume) - (Mf / (K : ℝ)) * C_L) + ENNReal.ofReal (ε : ℝ) :=
            ENNReal.ofReal_add_le
        _ ≤ ENNReal.ofReal (∫ ω, (∑ k ∈ Finset.range K, extCont f (ω k)) ∂(P : Measure (Cfg d))) + (ε : ℝ≥0∞) := by
            rw [ENNReal.ofReal_coe_nnreal]
            exact add_le_add (ENNReal.ofReal_le_ofReal (hK_bounds K hK1).1) le_rfl
        _ ≤ (⨆ K' : ℕ, ENNReal.ofReal (∫ ω, (∑ k ∈ Finset.range K', extCont f (ω k)) ∂(P : Measure (Cfg d)))) + (ε : ℝ≥0∞) :=
            add_le_add (le_iSup (fun K' => ENNReal.ofReal (∫ ω, (∑ k ∈ Finset.range K', extCont f (ω k)) ∂(P : Measure (Cfg d)))) K) le_rfl
  have hsum_nn : ∀ ω : Cfg d, 0 ≤ ∑' k : ℕ, extCont f (ω k) := fun ω => tsum_nonneg fun k => hf_ext_nn _
  have hsum_int : Integrable (fun ω : Cfg d => ∑' k : ℕ, extCont f (ω k)) (P : Measure (Cfg d)) := by
    have hasm : AEStronglyMeasurable (fun ω : Cfg d => ∑' k : ℕ, extCont f (ω k)) (P : Measure (Cfg d)) := by
      have hae : ∀ᵐ ω ∂(P : Measure (Cfg d)), (∑' k : ℕ, extCont f (ω k)) =
          (⨆ K : ℕ, ENNReal.ofReal (∑ k ∈ Finset.range K, extCont f (ω k))).toReal :=
        hsum_eq_iSup.mono fun ω h => by rw [← h, ENNReal.toReal_ofReal (hsum_nn ω)]
      exact ((Measurable.iSup hS_meas).ennreal_toReal.aestronglyMeasurable).congr (hae.mono fun _ h => h.symm)
    refine ⟨hasm, ?_⟩
    unfold HasFiniteIntegral
    have hnorm : (∫⁻ ω, ‖∑' k : ℕ, extCont f (ω k)‖ₑ ∂(P : Measure (Cfg d))) =
        ∫⁻ ω, ENNReal.ofReal (∑' k : ℕ, extCont f (ω k)) ∂(P : Measure (Cfg d)) :=
      lintegral_congr fun ω => Real.enorm_eq_ofReal (hsum_nn ω)
    rw [hnorm, hlint_eq]; exact ENNReal.ofReal_lt_top
  refine ⟨hsum_int, ?_⟩
  have h1 := congrArg ENNReal.toReal hlint_eq
  rw [← ofReal_integral_eq_lintegral_ofReal hsum_int (Eventually.of_forall hsum_nn),
    ENNReal.toReal_ofReal (integral_nonneg hsum_nn),
    ENNReal.toReal_ofReal (integral_nonneg (f := f) (μ := volume) hf_nn)] at h1
  exact h1

/-- Pair-sum upper bound on the weak limit `P` for every continuous radial `w ≥ 0` supported in `B(0, b)`
and continuous `g ≥ 0` supported in `(-∞, T₀]`. -/
lemma weak_limit_pair_sum_le {d m : ℕ} (Λ : UnitLattice d) (M : HomogeneousManifold d m)
    (hd : 2 ≤ d) (X : ∀ N : ℕ, Config M.carrier N)
    (hsat : ∀ t : ℝ, 0 < t → Tendsto (fun N : ℕ => gaussH M.vol d (X N).1 t) atTop (nhds (Λ.thetaSeries t)))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {P : ProbabilityMeasure (Cfg d)}
    (htend : Tendsto (fun j => cloudMeasure M (X (φ j))) atTop (nhds P))
    (w : Euc d → ℝ) (hw_cont : Continuous w) (hw_nn : ∀ u, 0 ≤ w u)
    (hw_rad : ∀ u v, ‖u‖ = ‖v‖ → w u = w v)
    (b : ℝ) (hb : 0 < b) (hw_supp : ∀ u, b ≤ ‖u‖ → w u = 0)
    (g : ℝ → ℝ) (hg_cont : Continuous g) (hg_nn : ∀ r, 0 ≤ g r)
    (T₀ : ℝ) (hT₀ : 0 < T₀) (hg_supp : ∀ r, T₀ ≤ r → g r = 0) :
    ∀ K : ℕ,
      (∫ ω, (∑ k₁ ∈ Finset.range K, ∑ k₂ ∈ Finset.range K,
          if k₁ = k₂ then 0 else
            extCont w (ω k₁) * extCont (radialBump (b + T₀ + 1) (b + T₀ + 2)) (ω k₂) *
              g ‖stereoInv (ω k₁) - stereoInv (ω k₂)‖)
          ∂(P : Measure (Cfg d))) ≤
        (∫ u : Euc d, w u ∂volume) * (∑' n : Fin d → ℤ, if n = 0 then 0 else g ‖Λ.point n‖) := by
  intro K
  let χ : Euc d → ℝ := radialBump (b + T₀ + 1) (b + T₀ + 2)
  have hw_ext : Continuous (extCont w) := continuous_extCont hw_cont ⟨b, hb.le, hw_supp⟩
  have hχ_ext : Continuous (extCont χ) :=
    continuous_extCont (radialBump_continuous _ _) ⟨b + T₀ + 2, by linarith, fun v hv => radialBump_eq_zero (by linarith) hv⟩
  let G : SpherePt d → SpherePt d → ℝ := fun y₁ y₂ =>
    extCont w y₁ * extCont χ y₂ * g ‖stereoInv y₁ - stereoInv y₂‖
  have hG_cont : Continuous (Function.uncurry G) := by
    rw [continuous_iff_continuousAt]
    rintro ⟨y₁, y₂⟩
    by_cases h1 : y₁ = northPole d
    · have hopen : IsOpen { p : SpherePt d × SpherePt d | radThresh b < sphereLast p.1 } :=
        isOpen_lt continuous_const ((continuous_sphereLast d).comp continuous_fst)
      have hmem : (y₁, y₂) ∈ { p : SpherePt d × SpherePt d | radThresh b < sphereLast p.1 } := by
        simp [h1, sphereLast_northPole, radThresh_lt_one]
      refine (continuous_const : Continuous fun _ : SpherePt d × SpherePt d => (0 : ℝ)).continuousAt.congr ?_
      filter_upwards [hopen.mem_nhds hmem] with p hp
      have hw0 : extCont w p.1 = 0 := by
        by_cases hp1 : p.1 = northPole d
        · simp [extCont, hp1]
        · simp only [extCont, hp1, ↓reduceIte]
          apply hw_supp; by_contra hlt; push Not at hlt
          exact not_lt_of_ge ((sphereLast_le_radThresh_iff hb.le).mpr ⟨hp1, hlt.le⟩) hp
      simp [Function.uncurry, G, hw0]
    · by_cases h2 : y₂ = northPole d
      · have hopen : IsOpen { p : SpherePt d × SpherePt d | radThresh (b + T₀ + 2) < sphereLast p.2 } :=
          isOpen_lt continuous_const ((continuous_sphereLast d).comp continuous_snd)
        have hmem : (y₁, y₂) ∈ { p : SpherePt d × SpherePt d | radThresh (b + T₀ + 2) < sphereLast p.2 } := by
          simp [h2, sphereLast_northPole, radThresh_lt_one]
        refine (continuous_const : Continuous fun _ : SpherePt d × SpherePt d => (0 : ℝ)).continuousAt.congr ?_
        filter_upwards [hopen.mem_nhds hmem] with p hp
        have hχ0 : extCont χ p.2 = 0 := by
          by_cases hp2 : p.2 = northPole d
          · simp [extCont, hp2]
          · simp only [extCont, hp2, ↓reduceIte]
            apply radialBump_eq_zero (by linarith); by_contra hlt; push Not at hlt
            exact not_lt_of_ge ((sphereLast_le_radThresh_iff (by linarith)).mpr ⟨hp2, hlt.le⟩) hp
        simp [Function.uncurry, G, hχ0]
      · have hopen : IsOpen { p : SpherePt d × SpherePt d | p.1 ≠ northPole d ∧ p.2 ≠ northPole d } :=
          ((isClosed_singleton (x := northPole d)).isOpen_compl.preimage continuous_fst).inter
            ((isClosed_singleton (x := northPole d)).isOpen_compl.preimage continuous_snd)
        have hcont_on : ContinuousOn (Function.uncurry G)
            { p : SpherePt d × SpherePt d | p.1 ≠ northPole d ∧ p.2 ≠ northPole d } :=
          (((hw_ext.comp continuous_fst).continuousOn.mul (hχ_ext.comp continuous_snd).continuousOn).mul
            (hg_cont.comp_continuousOn (((continuousOn_stereoInv d).comp continuous_fst.continuousOn fun p hp => hp.1).sub
              ((continuousOn_stereoInv d).comp continuous_snd.continuousOn fun p hp => hp.2)).norm))
        exact hcont_on.continuousAt (hopen.mem_nhds ⟨h1, h2⟩)
  have hcont_K : Continuous (fun ω : Cfg d => ∑ k₁ ∈ Finset.range K, ∑ k₂ ∈ Finset.range K,
      if k₁ = k₂ then (0 : ℝ) else G (ω k₁) (ω k₂)) :=
    continuous_finsetSum _ fun k₁ _ => continuous_finsetSum _ fun k₂ _ => by
      by_cases h : k₁ = k₂
      · simp only [h, ↓reduceIte]; exact continuous_const
      · simp only [h, ↓reduceIte]
        exact hG_cont.comp ((continuous_apply k₁ : Continuous fun ω : Cfg d => ω k₁).prodMk (continuous_apply k₂))
  have hlim_K := tendsto_integral_of_continuous htend hcont_K
  refine le_of_forall_pos_le_add fun η hη => ?_
  refine le_of_tendsto hlim_K ?_
  exact (hφ.tendsto_atTop).eventually
    (pair_sum_limsup_le Λ M hd X hsat w hw_cont hw_nn hw_rad b hb hw_supp g hg_cont hg_nn T₀ hT₀ hg_supp K hη)

/-! ### Part 2: Shell support, minimum separation, and deterministic packing bound -/

/-- Every `UnitLattice d` has a strictly positive minimum nonzero vector length `r_min > 0`. -/
lemma unitLattice_rmin {d : ℕ} (Λ : UnitLattice d) :
    ∃ r_min : ℝ, 0 < r_min ∧ ∀ n : Fin d → ℤ, n ≠ 0 → r_min ≤ ‖Λ.point n‖ := by
  have hdet : Λ.basis.det ≠ 0 := by
    have h1 : |Λ.basis.det| = 1 := Λ.det_abs_one
    intro h0; rw [h0, abs_zero] at h1; norm_num at h1
  let Binv : Matrix (Fin d) (Fin d) ℝ := Λ.basis⁻¹
  let C : ℝ := (∑ i : Fin d, ∑ j : Fin d, |Binv i j|) + 1
  have hC_pos : 0 < C := by dsimp [C]; positivity
  refine ⟨1 / C, one_div_pos.mpr hC_pos, fun n hn => ?_⟩
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin d, n i₀ ≠ 0 := Function.ne_iff.mp hn
  have hni₀_ge1 : (1 : ℝ) ≤ |(n i₀ : ℝ)| := by exact_mod_cast Int.one_le_abs hi₀
  have hinv_eq : Binv.mulVec (fun j => (Λ.point n).ofLp j) = fun i => (n i : ℝ) := by
    have h1 : (fun j => (Λ.point n).ofLp j) = Λ.basis.mulVec (fun i => (n i : ℝ)) := by
      ext j; simp [UnitLattice.point]
    rw [h1, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mulVec]
  have hle : |(n i₀ : ℝ)| ≤ C * ‖Λ.point n‖ := by
    have hrow : (n i₀ : ℝ) = ∑ j : Fin d, Binv i₀ j * (Λ.point n).ofLp j := by
      have := congr_fun hinv_eq i₀; simpa [Matrix.mulVec, dotProduct] using this.symm
    rw [hrow]
    calc |∑ j : Fin d, Binv i₀ j * (Λ.point n).ofLp j|
        ≤ ∑ j : Fin d, |Binv i₀ j * (Λ.point n).ofLp j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : Fin d, |Binv i₀ j| * |(Λ.point n).ofLp j| := by simp_rw [abs_mul]
      _ ≤ ∑ j : Fin d, |Binv i₀ j| * ‖Λ.point n‖ :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (by rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le _ j) (abs_nonneg _)
      _ = (∑ j : Fin d, |Binv i₀ j|) * ‖Λ.point n‖ := (Finset.sum_mul _ _ _).symm
      _ ≤ C * ‖Λ.point n‖ := by
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          have hsub : (∑ j : Fin d, |Binv i₀ j|) ≤ ∑ i : Fin d, ∑ j : Fin d, |Binv i j| :=
            Finset.single_le_sum (f := fun i => ∑ j : Fin d, |Binv i j|)
              (fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _) (Finset.mem_univ i₀)
          dsimp [C]; linarith
  rw [div_le_iff₀ hC_pos]; linarith

/-- Every magic lattice `Λ` (`d ∈ {2, 8, 24}`) has `‖evenScale d • Λ.point n‖^2 ∈ 2 ℤ`. -/
lemma magic_even_integral {d : ℕ} {Λ : UnitLattice d} (hmag : IsMagicLattice d Λ) :
    ∀ n : Fin d → ℤ, ∃ k : ℤ, ‖evenScale d • Λ.point n‖ ^ 2 = 2 * (k : ℝ) := by
  match d, Λ, hmag with
  | 2, _, rfl =>
    intro n
    have hsq : ‖evenScale 2 • triangularLattice.point n‖ ^ 2 =
        2 * ((n 0 ^ 2 + n 0 * n 1 + n 1 ^ 2 : ℤ) : ℝ) := by
      have hev : evenScale 2 = (3 : ℝ) ^ ((1 : ℝ) / 4) := by simp [evenScale]
      have hsq_ev : ((3 : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 = Real.sqrt 3 := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num), Real.sqrt_eq_rpow]
        congr 1; norm_num
      rw [norm_smul, Real.norm_of_nonneg (by rw [hev]; positivity), mul_pow, hev, hsq_ev,
        EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [UnitLattice.point, triangularLattice, triangularBasis, hexMinDist, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, euc_symm_apply,
        Real.norm_eq_abs, sq_abs]
      have hα_sq : Real.sqrt (2 / Real.sqrt 3) ^ 2 = 2 / Real.sqrt 3 := Real.sq_sqrt (by positivity)
      have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      have h3ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      push_cast
      have hcalc : (Real.sqrt (2 / Real.sqrt 3) * (n 0 : ℝ) +
            Real.sqrt (2 / Real.sqrt 3) / 2 * (n 1 : ℝ)) ^ 2 +
          (0 * (n 0 : ℝ) + Real.sqrt (2 / Real.sqrt 3) * Real.sqrt 3 / 2 * (n 1 : ℝ)) ^ 2 =
          Real.sqrt (2 / Real.sqrt 3) ^ 2 *
            (((n 0 : ℝ) + (1 / 2) * (n 1 : ℝ)) ^ 2 + (Real.sqrt 3 / 2) ^ 2 * (n 1 : ℝ) ^ 2) := by ring
      have hrew : Real.sqrt (2 / Real.sqrt 3) * (n 0 : ℝ) + Real.sqrt (2 / Real.sqrt 3) / 2 * (n 1 : ℝ) =
          Real.sqrt (2 / Real.sqrt 3) * (n 0 : ℝ) + Real.sqrt (2 / Real.sqrt 3) / 2 * (n 1 : ℝ) := rfl
      have hlhs : (Real.sqrt (2 / Real.sqrt 3) * (n 0 : ℝ) + Real.sqrt (2 / Real.sqrt 3) / 2 * (n 1 : ℝ)) ^ 2 +
            (0 * (n 0 : ℝ) + Real.sqrt (2 / Real.sqrt 3) * Real.sqrt 3 / 2 * (n 1 : ℝ)) ^ 2 =
          Real.sqrt (2 / Real.sqrt 3) ^ 2 *
            (((n 0 : ℝ) + (1 / 2) * (n 1 : ℝ)) ^ 2 + (Real.sqrt 3 / 2) ^ 2 * (n 1 : ℝ) ^ 2) := hcalc
      have hinner : ((n 0 : ℝ) + (1 / 2) * (n 1 : ℝ)) ^ 2 + (Real.sqrt 3 / 2) ^ 2 * (n 1 : ℝ) ^ 2 =
          (n 0 : ℝ) ^ 2 + (n 0 : ℝ) * (n 1 : ℝ) + (n 1 : ℝ) ^ 2 := by
        rw [div_pow, h3]; ring
      simp only [zero_mul, zero_add] at hlhs ⊢
      rw [hlhs, hα_sq, hinner]; field_simp [h3ne]
    exact ⟨n 0 ^ 2 + n 0 * n 1 + n 1 ^ 2, hsq⟩
  | 8, _, rfl =>
    intro n
    have hev : evenScale 8 = 1 := by simp [evenScale]
    rw [hev, one_smul]
    let k : ℤ := 2 * n 0 ^ 2 - 2 * n 0 * n 1 + n 1 ^ 2 - n 1 * n 2 + n 2 ^ 2 - n 2 * n 3 +
      n 3 ^ 2 - n 3 * n 4 + n 4 ^ 2 - n 4 * n 5 + n 5 ^ 2 - n 5 * n 6 + n 6 ^ 2 + n 0 * n 7 + n 7 ^ 2
    refine ⟨k, ?_⟩
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_eight]
    simp only [UnitLattice.point, e8Lattice, e8Basis, Matrix.mulVec, dotProduct, Fin.sum_univ_eight,
      Matrix.of_apply, euc_symm_apply, Real.norm_eq_abs, sq_abs]
    dsimp [k]; push_cast
    norm_num [Fin.ext_iff]
    ring
  | 24, Λ, hmag =>
    intro n
    have hev : evenScale 24 = 1 := by simp [evenScale]
    rw [hev, one_smul]
    exact hmag.2.1 n

/-- Shell support of `Λ`: `Λ.shellRadii` is closed in `ℝ` (every bounded subset is finite). -/
lemma isClosed_shellRadii {d : ℕ} (Λ : UnitLattice d) : IsClosed Λ.shellRadii := by
  have hdet : Λ.basis.det ≠ 0 := by
    have h1 : |Λ.basis.det| = 1 := Λ.det_abs_one
    intro h0; rw [h0, abs_zero] at h1; norm_num at h1
  let Binv : Matrix (Fin d) (Fin d) ℝ := Λ.basis⁻¹
  let C : ℝ := (∑ i : Fin d, ∑ j : Fin d, |Binv i j|) + 1
  have hC_pos : 0 < C := by dsimp [C]; positivity
  -- Every `Λ.shellRadii ∩ [-M, M]` is finite, hence closed!
  rw [← isSeqClosed_iff_isClosed]
  intro u r hu hlim
  obtain ⟨M, hM⟩ : ∃ M : ℝ, 0 < M ∧ ∀ k, |u k| ≤ M := by
    obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp hlim) 1 zero_lt_one
    refine ⟨(|r| + 1) + (∑ k ∈ Finset.range K, |u k|) + 1, by positivity, fun k => ?_⟩
    by_cases hk : k < K
    · have h1 : |u k| ≤ ∑ m ∈ Finset.range K, |u m| :=
        Finset.single_le_sum (fun m _ => abs_nonneg (u m)) (Finset.mem_range.mpr hk)
      linarith [abs_nonneg r]
    · have h1 := hK k (by omega)
      rw [Real.dist_eq] at h1
      have h2 : |u k| ≤ |r| + 1 := by linarith [abs_sub_abs_le_abs_sub (u k) r]
      have h3 : 0 ≤ ∑ m ∈ Finset.range K, |u m| := Finset.sum_nonneg fun _ _ => abs_nonneg _
      linarith
  -- Actually let's prove `Finite { n : Fin d → ℤ | ‖Λ.point n‖ ≤ M }` cleanly!
  have hfin : Set.Finite { n : Fin d → ℤ | ‖Λ.point n‖ ≤ M } := by
    let B : ℤ := Nat.ceil (C * M) + 1
    have hsub : { n : Fin d → ℤ | ‖Λ.point n‖ ≤ M } ⊆ Set.pi Set.univ fun _ : Fin d => Set.Icc (-B) B := by
      intro n hn i _
      have hinv_eq : Binv.mulVec (fun j => (Λ.point n).ofLp j) = fun k => (n k : ℝ) := by
        have h1 : (fun j => (Λ.point n).ofLp j) = Λ.basis.mulVec (fun k => (n k : ℝ)) := by
          ext j; simp [UnitLattice.point]
        rw [h1, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mulVec]
      have hrow : (n i : ℝ) = ∑ j : Fin d, Binv i j * (Λ.point n).ofLp j := by
        have := congr_fun hinv_eq i; simpa [Matrix.mulVec, dotProduct] using this.symm
      have habs : |(n i : ℝ)| ≤ C * M := by
        rw [hrow]
        calc |∑ j : Fin d, Binv i j * (Λ.point n).ofLp j|
            ≤ ∑ j : Fin d, |Binv i j * (Λ.point n).ofLp j| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ j : Fin d, |Binv i j| * |(Λ.point n).ofLp j| := by simp_rw [abs_mul]
          _ ≤ ∑ j : Fin d, |Binv i j| * ‖Λ.point n‖ :=
              Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (by rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le _ j) (abs_nonneg _)
          _ = (∑ j : Fin d, |Binv i j|) * ‖Λ.point n‖ := (Finset.sum_mul _ _ _).symm
          _ ≤ C * M := by
              have h1 : ∑ j : Fin d, |Binv i j| ≤ C := by
                have h2 : ∑ j : Fin d, |Binv i j| ≤ ∑ a : Fin d, ∑ j : Fin d, |Binv a j| :=
                  Finset.single_le_sum (f := fun a => ∑ j : Fin d, |Binv a j|)
                    (fun a _ => Finset.sum_nonneg fun j _ => abs_nonneg _) (Finset.mem_univ i)
                dsimp [C]; linarith
              exact mul_le_mul h1 hn (norm_nonneg _) hC_pos.le
      have hB : |(n i : ℝ)| ≤ (B : ℝ) := habs.trans (by dsimp [B]; push_cast; linarith [Nat.le_ceil (C * M)])
      have hB' : -(B : ℝ) ≤ (n i : ℝ) ∧ (n i : ℝ) ≤ (B : ℝ) := abs_le.mp hB
      exact ⟨by exact_mod_cast hB'.1, by exact_mod_cast hB'.2⟩
    exact (Set.Finite.pi fun _ => Set.finite_Icc (-B) B).subset hsub
  have hS_fin : (Λ.shellRadii ∩ Set.Icc (-M) M).Finite := by
    have hsub : Λ.shellRadii ∩ Set.Icc (-M) M ⊆ (fun n : Fin d → ℤ => ‖Λ.point n‖) '' { n : Fin d → ℤ | ‖Λ.point n‖ ≤ M } := by
      rintro x ⟨⟨n, _, rfl⟩, _, hxM⟩
      exact ⟨n, hxM, rfl⟩
    exact (hfin.image _).subset hsub
  have hmem_fin : ∀ k, u k ∈ Λ.shellRadii ∩ Set.Icc (-M) M := fun k => ⟨hu k, abs_le.mp (hM.2 k)⟩
  exact (hS_fin.isClosed.mem_of_tendsto hlim (Eventually.of_forall hmem_fin)).1

/-- `P`-a.s. shell support (Lemma 6.3(1)): every pair of distinct finite points in `ω` has
distance lying in `Λ.shellRadii`. -/
lemma weak_limit_shell_support {d m : ℕ} (Λ : UnitLattice d) (M : HomogeneousManifold d m)
    (hd : 2 ≤ d) (X : ∀ N : ℕ, Config M.carrier N)
    (hsat : ∀ t : ℝ, 0 < t → Tendsto (fun N : ℕ => gaussH M.vol d (X N).1 t) atTop (nhds (Λ.thetaSeries t)))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {P : ProbabilityMeasure (Cfg d)}
    (htend : Tendsto (fun j => cloudMeasure M (X (φ j))) atTop (nhds P)) :
    ∀ᵐ ω ∂(P : Measure (Cfg d)),
      ∀ k₁ k₂ : ℕ, k₁ ≠ k₂ → ω k₁ ≠ northPole d → ω k₂ ≠ northPole d →
        ‖stereoInv (ω k₁) - stereoInv (ω k₂)‖ ∈ Λ.shellRadii := by
  -- For any rational pair `(q₁, q₂) : ℚ × ℚ` with `q₁ < q₂` and `Set.Ioo q₁ q₂ ∩ Λ.shellRadii = ∅`,
  -- and any `R_b : ℕ` (`R_b ≥ 1`) and `K : ℕ`, the truncated pair sum with tent function on `(q₁, q₂)` is `0` a.e.!
  have hopen_compl : IsOpen (Λ.shellRadii)ᶜ := (isClosed_shellRadii Λ).isOpen_compl
  have hpair_zero : ∀ (q : ℚ × ℚ), (q.1 : ℝ) < (q.2 : ℝ) →
      (∀ r ∈ Λ.shellRadii, r ∉ Set.Ioo (q.1 : ℝ) (q.2 : ℝ)) →
      ∀ (R_b : ℕ) (K : ℕ),
        ∀ᵐ ω ∂(P : Measure (Cfg d)),
          ∀ k₁ < K, ∀ k₂ < K, k₁ ≠ k₂ →
            ω k₁ ≠ northPole d → ω k₂ ≠ northPole d →
            ‖stereoInv (ω k₁)‖ < (R_b : ℝ) + 1 →
            ‖stereoInv (ω k₂)‖ < (R_b : ℝ) + (max (q.2 : ℝ) 1 + 1) + 1 →
            ‖stereoInv (ω k₁) - stereoInv (ω k₂)‖ ∉ Set.Ioo (q.1 : ℝ) (q.2 : ℝ) := by
    intro q hq hdisj R_b K
    let b : ℝ := (R_b : ℝ) + 2
    let T₀ : ℝ := max (q.2 : ℝ) 1 + 1
    let w : Euc d → ℝ := radialBump ((R_b : ℝ) + 1) b
    let g : ℝ → ℝ := fun r => max 0 (min (r - (q.1 : ℝ)) ((q.2 : ℝ) - r))
    have hg_cont : Continuous g :=
      continuous_const.max ((continuous_id.sub continuous_const).min (continuous_const.sub continuous_id))
    have hg_nn : ∀ r, 0 ≤ g r := fun _ => le_max_left _ _
    have hg_supp : ∀ r, T₀ ≤ r → g r = 0 := fun r hr => by
      dsimp [g, T₀] at hr ⊢
      have h1 : (q.2 : ℝ) - r ≤ 0 := by linarith [le_max_left (q.2 : ℝ) 1]
      exact max_eq_left (min_le_right _ _ |>.trans h1)
    have hg_shell0 : ∀ n : Fin d → ℤ, n ≠ 0 → g ‖Λ.point n‖ = 0 := fun n hn => by
      have hnot := hdisj ‖Λ.point n‖ ⟨n, hn, rfl⟩
      dsimp [g]
      rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at hnot
      rcases hnot with h1 | h2
      · exact max_eq_left ((min_le_left _ _).trans (by linarith))
      · exact max_eq_left ((min_le_right _ _).trans (by linarith))
    have hS0 : (∑' n : Fin d → ℤ, if n = 0 then (0 : ℝ) else g ‖Λ.point n‖) = 0 := by
      have hzero : (fun n : Fin d → ℤ => if n = 0 then (0 : ℝ) else g ‖Λ.point n‖) = fun _ => 0 := by
        ext n
        split_ifs with hn
        · rfl
        · exact hg_shell0 n hn
      rw [hzero, tsum_zero]
    have hle0 := weak_limit_pair_sum_le Λ M hd X hsat hφ htend
      w (radialBump_continuous _ _) (radialBump_nonneg _ _) (radialBump_radial _ _)
      b (by dsimp [b]; positivity) (fun u hu => radialBump_eq_zero (by dsimp [b]; linarith) hu)
      g hg_cont hg_nn T₀ (by dsimp [T₀]; positivity) hg_supp K
    rw [hS0, mul_zero] at hle0
    let F : Cfg d → ℝ := fun ω => ∑ k₁ ∈ Finset.range K, ∑ k₂ ∈ Finset.range K,
      if k₁ = k₂ then 0 else
        extCont w (ω k₁) * extCont (radialBump (b + T₀ + 1) (b + T₀ + 2)) (ω k₂) *
          g ‖stereoInv (ω k₁) - stereoInv (ω k₂)‖
    have hF_nn : ∀ ω : Cfg d, 0 ≤ F ω := fun ω =>
      Finset.sum_nonneg fun k₁ _ => Finset.sum_nonneg fun k₂ _ => by
        split_ifs
        · exact le_rfl
        · have h1 : 0 ≤ extCont w (ω k₁) := by
            unfold extCont; split_ifs
            · exact le_rfl
            · exact radialBump_nonneg _ _ _
          have h2 : 0 ≤ extCont (radialBump (b + T₀ + 1) (b + T₀ + 2)) (ω k₂) := by
            unfold extCont; split_ifs
            · exact le_rfl
            · exact radialBump_nonneg _ _ _
          exact mul_nonneg (mul_nonneg h1 h2) (hg_nn _)
    have hF_cont : Continuous F := by
      let χ : Euc d → ℝ := radialBump (b + T₀ + 1) (b + T₀ + 2)
      have hw_ext : Continuous (extCont w) := continuous_extCont (radialBump_continuous _ _)
        ⟨b, by dsimp [b]; positivity, fun u hu => radialBump_eq_zero (by dsimp [b]; linarith) hu⟩
      have hχ_ext : Continuous (extCont χ) := continuous_extCont (radialBump_continuous _ _)
        ⟨b + T₀ + 2, by dsimp [b, T₀]; positivity, fun u hu => radialBump_eq_zero (by linarith) hu⟩
      let G : SpherePt d → SpherePt d → ℝ := fun y₁ y₂ => extCont w y₁ * extCont χ y₂ * g ‖stereoInv y₁ - stereoInv y₂‖
      have hG_cont : Continuous (Function.uncurry G) := by
        rw [continuous_iff_continuousAt]
        rintro ⟨y₁, y₂⟩
        by_cases h1 : y₁ = northPole d
        · have hopen : IsOpen { p : SpherePt d × SpherePt d | radThresh b < sphereLast p.1 } :=
            isOpen_lt continuous_const ((continuous_sphereLast d).comp continuous_fst)
          have hmem : (y₁, y₂) ∈ { p : SpherePt d × SpherePt d | radThresh b < sphereLast p.1 } := by
            simp [h1, sphereLast_northPole, radThresh_lt_one]
          refine (continuous_const : Continuous fun _ : SpherePt d × SpherePt d => (0 : ℝ)).continuousAt.congr ?_
          filter_upwards [hopen.mem_nhds hmem] with p hp
          have hw0 : extCont w p.1 = 0 := by
            by_cases hp1 : p.1 = northPole d
            · simp [extCont, hp1]
            · simp only [extCont, hp1, ↓reduceIte]
              apply radialBump_eq_zero (by dsimp [b]; linarith)
              by_contra hlt; push Not at hlt
              exact not_lt_of_ge ((sphereLast_le_radThresh_iff (by dsimp [b]; positivity)).mpr ⟨hp1, hlt.le⟩) hp
          simp [Function.uncurry, G, hw0]
        · by_cases h2 : y₂ = northPole d
          · have hopen : IsOpen { p : SpherePt d × SpherePt d | radThresh (b + T₀ + 2) < sphereLast p.2 } :=
              isOpen_lt continuous_const ((continuous_sphereLast d).comp continuous_snd)
            have hmem : (y₁, y₂) ∈ { p : SpherePt d × SpherePt d | radThresh (b + T₀ + 2) < sphereLast p.2 } := by
              simp [h2, sphereLast_northPole, radThresh_lt_one]
            refine (continuous_const : Continuous fun _ : SpherePt d × SpherePt d => (0 : ℝ)).continuousAt.congr ?_
            filter_upwards [hopen.mem_nhds hmem] with p hp
            have hχ0 : extCont χ p.2 = 0 := by
              by_cases hp2 : p.2 = northPole d
              · simp [extCont, hp2]
              · simp only [extCont, hp2, ↓reduceIte]
                apply radialBump_eq_zero (by linarith)
                by_contra hlt; push Not at hlt
                exact not_lt_of_ge ((sphereLast_le_radThresh_iff (by dsimp [b, T₀]; positivity)).mpr ⟨hp2, hlt.le⟩) hp
            simp [Function.uncurry, G, hχ0]
          · have hopen : IsOpen { p : SpherePt d × SpherePt d | p.1 ≠ northPole d ∧ p.2 ≠ northPole d } :=
              ((isClosed_singleton (x := northPole d)).isOpen_compl.preimage continuous_fst).inter
                ((isClosed_singleton (x := northPole d)).isOpen_compl.preimage continuous_snd)
            have hcont_on : ContinuousOn (Function.uncurry G)
                { p : SpherePt d × SpherePt d | p.1 ≠ northPole d ∧ p.2 ≠ northPole d } :=
              (((hw_ext.comp continuous_fst).continuousOn.mul (hχ_ext.comp continuous_snd).continuousOn).mul
                (hg_cont.comp_continuousOn (((continuousOn_stereoInv d).comp continuous_fst.continuousOn fun p hp => hp.1).sub
                  ((continuousOn_stereoInv d).comp continuous_snd.continuousOn fun p hp => hp.2)).norm))
            exact hcont_on.continuousAt (hopen.mem_nhds ⟨h1, h2⟩)
      exact continuous_finsetSum _ fun k₁ _ => continuous_finsetSum _ fun k₂ _ => by
        by_cases h : k₁ = k₂
        · simp only [h, ↓reduceIte]; exact continuous_const
        · simp only [h, ↓reduceIte]
          exact hG_cont.comp ((continuous_apply k₁ : Continuous fun ω : Cfg d => ω k₁).prodMk (continuous_apply k₂))
    have hF_eq0 : (∫ ω, F ω ∂(P : Measure (Cfg d))) = 0 := le_antisymm hle0 (integral_nonneg hF_nn)
    have hF_ae0 : ∀ᵐ ω ∂(P : Measure (Cfg d)), F ω = 0 :=
      (integral_eq_zero_iff_of_nonneg hF_nn (hF_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).mp hF_eq0
    filter_upwards [hF_ae0] with ω hω k₁ hk₁ k₂ hk₂ hne hnp1 hnp2 h1 h2 hmem
    have hterm0 : (if k₁ = k₂ then (0 : ℝ) else
        extCont w (ω k₁) * extCont (radialBump (b + T₀ + 1) (b + T₀ + 2)) (ω k₂) *
          g ‖stereoInv (ω k₁) - stereoInv (ω k₂)‖) = 0 := by
      have houter := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => Finset.sum_nonneg fun c _ => by
        split_ifs
        · exact le_rfl
        · have h1' : 0 ≤ extCont w (ω a) := by
            unfold extCont; split_ifs
            · exact le_rfl
            · exact radialBump_nonneg _ _ _
          have h2' : 0 ≤ extCont (radialBump (b + T₀ + 1) (b + T₀ + 2)) (ω c) := by
            unfold extCont; split_ifs
            · exact le_rfl
            · exact radialBump_nonneg _ _ _
          exact mul_nonneg (mul_nonneg h1' h2') (hg_nn _))).mp hω k₁ (Finset.mem_range.mpr hk₁)
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun c _ => by
        split_ifs
        · exact le_rfl
        · have h1' : 0 ≤ extCont w (ω k₁) := by
            unfold extCont; split_ifs
            · exact le_rfl
            · exact radialBump_nonneg _ _ _
          have h2' : 0 ≤ extCont (radialBump (b + T₀ + 1) (b + T₀ + 2)) (ω c) := by
            unfold extCont; split_ifs
            · exact le_rfl
            · exact radialBump_nonneg _ _ _
          exact mul_nonneg (mul_nonneg h1' h2') (hg_nn _))).mp houter k₂ (Finset.mem_range.mpr hk₂)
    simp only [hne, ↓reduceIte] at hterm0
    have hw1 : extCont w (ω k₁) = 1 := by
      unfold extCont; simp only [hnp1, ↓reduceIte]
      exact radialBump_eq_one (by dsimp [b]; linarith) h1.le
    have hχ1 : extCont (radialBump (b + T₀ + 1) (b + T₀ + 2)) (ω k₂) = 1 := by
      unfold extCont; simp only [hnp2, ↓reduceIte]
      exact radialBump_eq_one (by linarith) (by dsimp [b, T₀] at h2 ⊢; linarith)
    have hg_pos : 0 < g ‖stereoInv (ω k₁) - stereoInv (ω k₂)‖ := by
      dsimp [g]; exact lt_max_of_lt_right (lt_min (sub_pos.mpr hmem.1) (sub_pos.mpr hmem.2))
    rw [hw1, hχ1, one_mul, one_mul] at hterm0
    linarith
  -- Countable intersection over all `(q : ℚ × ℚ)` with `q.1 < q.2` disjoint from `Λ.shellRadii`, `R_b : ℕ`, `K : ℕ`!
  let Qvalid : Type := { q : ℚ × ℚ // (q.1 : ℝ) < (q.2 : ℝ) ∧ ∀ r ∈ Λ.shellRadii, r ∉ Set.Ioo (q.1 : ℝ) (q.2 : ℝ) }
  have hall : ∀ᵐ ω ∂(P : Measure (Cfg d)),
      ∀ (q : Qvalid) (R_b K : ℕ),
        ∀ k₁ < K, ∀ k₂ < K, k₁ ≠ k₂ →
          ω k₁ ≠ northPole d → ω k₂ ≠ northPole d →
          ‖stereoInv (ω k₁)‖ < (R_b : ℝ) + 1 →
          ‖stereoInv (ω k₂)‖ < (R_b : ℝ) + (max (q.1.2 : ℝ) 1 + 1) + 1 →
          ‖stereoInv (ω k₁) - stereoInv (ω k₂)‖ ∉ Set.Ioo (q.1.1 : ℝ) (q.1.2 : ℝ) :=
    ae_all_iff.mpr fun q => ae_all_iff.mpr fun R_b => ae_all_iff.mpr fun K =>
      hpair_zero q.1 q.2.1 q.2.2 R_b K
  filter_upwards [hall] with ω hω k₁ k₂ hne hnp1 hnp2
  by_contra hnot
  -- Since `(Λ.shellRadii)ᶜ` is open and contains `r := ‖stereoInv (ω k₁) - stereoInv (ω k₂)‖`,
  -- pick rational `q₁ < r < q₂` with `(q₁, q₂) ⊆ (Λ.shellRadii)ᶜ`!
  rcases Metric.isOpen_iff.mp hopen_compl ‖stereoInv (ω k₁) - stereoInv (ω k₂)‖ hnot with ⟨ε, hε, hball⟩
  obtain ⟨q₁, hq₁_lo, hq₁_hi⟩ := exists_rat_btwn (show ‖stereoInv (ω k₁) - stereoInv (ω k₂)‖ - ε <
    ‖stereoInv (ω k₁) - stereoInv (ω k₂)‖ by linarith)
  obtain ⟨q₂, hq₂_lo, hq₂_hi⟩ := exists_rat_btwn (show ‖stereoInv (ω k₁) - stereoInv (ω k₂)‖ <
    ‖stereoInv (ω k₁) - stereoInv (ω k₂)‖ + ε by linarith)
  have hdisj : ∀ r ∈ Λ.shellRadii, r ∉ Set.Ioo (q₁ : ℝ) (q₂ : ℝ) := by
    intro r hr hmem
    have hdist : dist r ‖stereoInv (ω k₁) - stereoInv (ω k₂)‖ < ε := by
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hmem.1, hmem.2]
    exact hball hdist hr
  let q : Qvalid := ⟨(q₁, q₂), lt_trans hq₁_hi hq₂_lo, hdisj⟩
  let R_b : ℕ := Nat.ceil (max ‖stereoInv (ω k₁)‖ ‖stereoInv (ω k₂)‖) + 1
  let K : ℕ := max k₁ k₂ + 1
  exact hω q R_b K k₁ (by dsimp [K]; omega) k₂ (by dsimp [K]; omega) hne hnp1 hnp2
    (by dsimp [R_b]; push_cast; linarith [le_max_left ‖stereoInv (ω k₁)‖ ‖stereoInv (ω k₂)‖,
      Nat.le_ceil (max ‖stereoInv (ω k₁)‖ ‖stereoInv (ω k₂)‖)])
    (by dsimp [R_b]; push_cast; linarith [le_max_right ‖stereoInv (ω k₁)‖ ‖stereoInv (ω k₂)‖,
      Nat.le_ceil (max ‖stereoInv (ω k₁)‖ ‖stereoInv (ω k₂)‖), le_max_right (q₂ : ℝ) 1])
    ⟨hq₁_hi, hq₂_lo⟩

/-! ### Part 3: Deterministic packing, degenerate-span density zero, and PID lattice basis -/

/-- Volume of an open ball `Metric.ball x r` in `Euc d` scales as `r ^ d` times the unit ball volume. -/
lemma volume_ball_euc {d : ℕ} (x : Euc d) {r : ℝ} (hr : 0 < r) :
    (volume (Metric.ball x r)).toReal = (volume (Metric.ball (0 : Euc d) 1)).toReal * r ^ d := by
  rw [Measure.addHaar_ball_of_pos (μ := (volume : Measure (Euc d))) (x := x) hr,
    finrank_euclideanSpace_fin, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr.le d), mul_comm]

lemma volume_unitBall_euc_pos (d : ℕ) : 0 < (volume (Metric.ball (0 : Euc d) 1)).toReal := by
  refine ENNReal.toReal_pos ?_ ?_
  · exact (Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr zero_lt_one)).ne'
  · exact measure_ball_lt_top.ne

/-- Deterministic ball packing bound: any `r_min`-separated finite subset `S ⊆ Metric.closedBall 0 R`
has cardinality at most `((R + r_min / 2) / (r_min / 2)) ^ d`. -/
lemma separated_ball_card_le {d : ℕ} {S : Finset (Euc d)} {R r_min : ℝ}
    (hR : 0 ≤ R) (hr : 0 < r_min)
    (hmem : ∀ u ∈ S, ‖u‖ ≤ R)
    (hsep : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → r_min ≤ ‖u - v‖) :
    (S.card : ℝ) ≤ ((R + r_min / 2) / (r_min / 2)) ^ d := by
  have hdisj : (S : Set (Euc d)).PairwiseDisjoint fun u => Metric.ball u (r_min / 2) := by
    intro u hu v hv huv
    rw [Function.onFun, Set.disjoint_left]
    intro x hxu hxv
    rw [Metric.mem_ball, dist_eq_norm] at hxu hxv
    have h1 := hsep u hu v hv huv
    have h2 : ‖u - v‖ ≤ ‖x - u‖ + ‖x - v‖ := by
      have hrew : u - v = -(x - u) + (x - v) := by abel
      rw [hrew]; exact (norm_add_le _ _).trans (by rw [norm_neg])
    linarith
  have hsub : (⋃ u ∈ S, Metric.ball u (r_min / 2)) ⊆ Metric.ball (0 : Euc d) (R + r_min / 2) := by
    intro x hx
    rcases Set.mem_iUnion₂.mp hx with ⟨u, hu, hxu⟩
    rw [Metric.mem_ball, dist_zero_right]
    rw [Metric.mem_ball, dist_eq_norm] at hxu
    have htri : ‖x‖ ≤ ‖x - u‖ + ‖u‖ := by simpa using norm_add_le (x - u) u
    linarith [hmem u hu]
  have hvol_le : volume (⋃ u ∈ S, Metric.ball u (r_min / 2)) ≤ volume (Metric.ball (0 : Euc d) (R + r_min / 2)) :=
    measure_mono hsub
  rw [measure_biUnion_finset hdisj (fun _ _ => Metric.isOpen_ball.measurableSet)] at hvol_le
  have htoReal := ENNReal.toReal_mono measure_ball_lt_top.ne hvol_le
  rw [ENNReal.toReal_sum (fun _ _ => measure_ball_lt_top.ne)] at htoReal
  simp_rw [volume_ball_euc _ (by linarith : 0 < r_min / 2)] at htoReal
  rw [Finset.sum_const, nsmul_eq_mul, volume_ball_euc (0 : Euc d) (by linarith : 0 < R + r_min / 2)] at htoReal
  have hVpos := volume_unitBall_euc_pos d
  have hpow_pos : 0 < (r_min / 2) ^ d := pow_pos (by linarith) d
  rw [div_pow, le_div_iff₀ hpow_pos]
  nlinarith

/-- If an `r_min`-separated subset `S ⊆ Euc d` lies in a proper affine subspace (`span_ℝ {u - u₀} ≠ ⊤`),
then `#(S ∩ B(0, R)) / vol(B(0, R)) → 0` as `R → ∞`. -/
lemma degenerate_span_density_zero {d : ℕ} (hd : 1 ≤ d) {S : Set (Euc d)} {r_min : ℝ} (hr : 0 < r_min)
    (hsep : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → r_min ≤ ‖u - v‖)
    (hdeg : S = ∅ ∨ ∃ u₀ ∈ S, Submodule.span ℝ { v : Euc d | ∃ u ∈ S, v = u - u₀ } ≠ ⊤) :
    Tendsto (fun R : ℝ =>
        ((S ∩ Metric.closedBall (0 : Euc d) R).ncard : ℝ) / (volume (Metric.ball (0 : Euc d) R)).toReal)
      atTop (nhds 0) := by
  rcases hdeg with rfl | ⟨u₀, _, hne_top⟩
  · simp only [Set.empty_inter, Set.ncard_empty, Nat.cast_zero, zero_div]
    exact tendsto_const_nhds
  -- Pick a unit vector `e ⊥ V := Submodule.span ℝ {u - u₀}`!
  let V : Submodule ℝ (Euc d) := Submodule.span ℝ { v : Euc d | ∃ u ∈ S, v = u - u₀ }
  have horth_ne : Vᗮ ≠ ⊥ := by
    intro hbot
    exact hne_top (by change V = ⊤; rw [← V.orthogonal_orthogonal, hbot, Submodule.bot_orthogonal_eq_top])
  rcases Submodule.exists_mem_ne_zero_of_ne_bot horth_ne with ⟨w, hwV, hw0⟩
  let e : Euc d := ‖w‖⁻¹ • w
  have he_norm : ‖e‖ = 1 := by
    dsimp [e]; rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw0)]
  have he_orth : ∀ u ∈ S, @inner ℝ _ _ (u - u₀) e = 0 := fun u hu => by
    have hmem : u - u₀ ∈ V := Submodule.subset_span ⟨u, hu, rfl⟩
    have h0 : @inner ℝ _ _ (u - u₀) w = 0 := (Submodule.mem_orthogonal V w).mp hwV (u - u₀) hmem
    dsimp [e]; rw [inner_smul_right, h0, mul_zero]
  -- Pick a Householder / orthogonal `O : Euc d ≃ₗᵢ[ℝ] Euc d` mapping `e` to `e₀ := EuclideanSpace.single ⟨0, hd⟩ 1`!
  let e₀ : Euc d := (EuclideanSpace.equiv (Fin d) ℝ).symm (fun i => if i.val = 0 then 1 else 0)
  have he₀_norm : ‖e₀‖ = 1 := by
    have hsq : ‖e₀‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [e₀, euc_symm_apply, Real.norm_eq_abs, sq_abs]
      rw [Finset.sum_eq_single (⟨0, hd⟩ : Fin d)]
      · simp
      · intro i _ hi; have h0 : i.val ≠ 0 := fun h => hi (Fin.ext h); simp [h0]
      · intro h; exact absurd (Finset.mem_univ _) h
    nlinarith [norm_nonneg e₀]
  -- Construct orthogonal reflection `O : Euc d ≃ₗᵢ[ℝ] Euc d` sending `e` to `e₀`!
  obtain ⟨O, hOe⟩ : ∃ O : Euc d ≃ₗᵢ[ℝ] Euc d, O e = e₀ := by
    by_cases heq : e = e₀
    · exact ⟨LinearIsometryEquiv.refl ℝ (Euc d), heq⟩
    · let z : Euc d := e - e₀
      have hz_ne : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr heq)
      have hz_sq_ne : ‖z‖ ^ 2 ≠ 0 := pow_ne_zero 2 hz_ne
      let c : ℝ := 2 / ‖z‖ ^ 2
      let f : Euc d →ₗ[ℝ] Euc d := LinearMap.id - ((c • innerSL ℝ z).toLinearMap).smulRight z
      have hf_apply : ∀ v : Euc d, f v = v - (c * @inner ℝ _ _ z v) • z := fun v => by
        simp [f, LinearMap.smulRight_apply]
      have hf_invol : ∀ v : Euc d, f (f v) = v := fun v => by
        rw [hf_apply, hf_apply, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
        have hc : c * ‖z‖ ^ 2 = 2 := by dsimp [c]; field_simp [hz_sq_ne]
        have h1 : c * (@inner ℝ _ _ z v - c * @inner ℝ _ _ z v * ‖z‖ ^ 2) = -(c * @inner ℝ _ _ z v) := by
          calc _ = c * @inner ℝ _ _ z v * (1 - c * ‖z‖ ^ 2) := by ring
            _ = c * @inner ℝ _ _ z v * (1 - 2) := by rw [hc]
            _ = _ := by ring
        rw [h1, neg_smul, sub_neg_eq_add, sub_add_cancel]
      have hf_norm : ∀ v : Euc d, ‖f v‖ = ‖v‖ := fun v => by
        have hsq : ‖f v‖ ^ 2 = ‖v‖ ^ 2 := by
          rw [hf_apply, norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
          have hvz : @inner ℝ _ _ v z = @inner ℝ _ _ z v := real_inner_comm z v
          rw [hvz]
          have hc : c * ‖z‖ ^ 2 = 2 := by dsimp [c]; field_simp [hz_sq_ne]
          calc ‖v‖ ^ 2 - 2 * (c * @inner ℝ _ _ z v * @inner ℝ _ _ z v) + (c * @inner ℝ _ _ z v) ^ 2 * ‖z‖ ^ 2
              = ‖v‖ ^ 2 + c * (@inner ℝ _ _ z v) ^ 2 * (c * ‖z‖ ^ 2 - 2) := by ring
            _ = ‖v‖ ^ 2 := by rw [hc]; ring
        nlinarith [norm_nonneg (f v), norm_nonneg v]
      let O : Euc d ≃ₗᵢ[ℝ] Euc d :=
        { toLinearEquiv := LinearEquiv.ofInvolutive f hf_invol
          norm_map' := hf_norm }
      refine ⟨O, ?_⟩
      change f e = e₀
      rw [hf_apply]
      have hze : @inner ℝ _ _ z e = ‖z‖ ^ 2 / 2 := by
        dsimp [z]; rw [inner_sub_left, real_inner_self_eq_norm_sq, norm_sub_sq_real, he_norm, he₀_norm,
          real_inner_comm e₀ e]; ring
      have hc1 : c * @inner ℝ _ _ z e = 1 := by rw [hze]; dsimp [c]; field_simp [hz_sq_ne]
      rw [hc1, one_smul]; dsimp [z]; abel
  -- Slab volume bound for `R ≥ max ‖u₀‖ 1 + r_min`!
  let V₁ : ℝ := (volume (Metric.ball (0 : Euc d) 1)).toReal
  have hV₁_pos : 0 < V₁ := volume_unitBall_euc_pos d
  let C_slab : ℝ := (r_min * 4 ^ (d - 1)) / (V₁ ^ 2 * (r_min / 2) ^ d)
  refine squeeze_zero' (Eventually.of_forall fun R => div_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg) ?_
    (by simpa using ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_id).const_mul C_slab)
  filter_upwards [eventually_ge_atTop (max ‖u₀‖ 1 + r_min + 1)] with R hR
  have hR_pos : 0 < R := by linarith [le_max_right ‖u₀‖ 1]
  have hR_u0 : ‖u₀‖ + r_min / 2 ≤ R := by linarith [le_max_left ‖u₀‖ 1]
  -- `S ∩ closedBall 0 R` is finite (since separated in bounded ball)!
  -- Even better: for ANY finite subset `F ⊆ S ∩ closedBall 0 R`, bound `F.card` by slab volume!
  have hfin_bound : ∀ F : Finset (Euc d), (∀ u ∈ F, u ∈ S ∧ ‖u‖ ≤ R) →
      (F.card : ℝ) * (V₁ * (r_min / 2) ^ d) ≤ r_min * (4 * R) ^ (d - 1) := by
    intro F hF
    have hdisj : (F : Set (Euc d)).PairwiseDisjoint fun u => Metric.ball u (r_min / 2) := by
      intro u hu v hv huv
      rw [Function.onFun, Set.disjoint_left]; intro x hxu hxv
      rw [Metric.mem_ball, dist_eq_norm] at hxu hxv
      have h1 := hsep u (hF u hu).1 v (hF v hv).1 huv
      have h2 : ‖u - v‖ ≤ ‖x - u‖ + ‖x - v‖ := by
        have hrew : u - v = -(x - u) + (x - v) := by abel
        rw [hrew]; exact (norm_add_le _ _).trans (by rw [norm_neg])
      linarith
    -- Map via `x ↦ O (x - u₀)` (volume-preserving!) into the axis-aligned box `[-r_min/2, r_min/2] × [-2R, 2R]^{d-1}`!
    let box : Set (Fin d → ℝ) := Set.univ.pi fun i : Fin d =>
      if i.val = 0 then Set.Icc (-(r_min / 2)) (r_min / 2) else Set.Icc (-(2 * R)) (2 * R)
    let slab : Set (Euc d) := (fun x : Euc d => (O (x - u₀)).ofLp) ⁻¹' box
    have hsub : (⋃ u ∈ F, Metric.ball u (r_min / 2)) ⊆ slab := by
      intro x hx
      rcases Set.mem_iUnion₂.mp hx with ⟨u, hu, hxu⟩
      rw [Metric.mem_ball, dist_eq_norm] at hxu
      intro i _
      dsimp only [box]
      split_ifs with hi0
      · have hi_eq : i = ⟨0, hd⟩ := Fin.ext hi0
        have hcoord : (O (x - u₀)).ofLp i = @inner ℝ _ _ (x - u₀) e := by
          have h1 : @inner ℝ _ _ (O (x - u₀)) e₀ = (O (x - u₀)).ofLp i := by
            rw [PiLp.inner_apply, Finset.sum_eq_single i]
            · simp [e₀, hi0]
            · intro j _ hj; have hj0 : j.val ≠ 0 := fun h => hj (Fin.ext (by omega)); simp [e₀, hj0]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [← h1, ← hOe, O.inner_map_map]
        have hsplit : @inner ℝ _ _ (x - u₀) e = @inner ℝ _ _ (x - u) e := by
          have hrew : x - u₀ = (x - u) + (u - u₀) := by abel
          rw [hrew, inner_add_left, he_orth u (hF u hu).1, add_zero]
        rw [hcoord, hsplit]
        have habs : |@inner ℝ _ _ (x - u) e| ≤ r_min / 2 := by
          calc _ ≤ ‖x - u‖ * ‖e‖ := abs_real_inner_le_norm _ _
            _ = ‖x - u‖ := by rw [he_norm, mul_one]
            _ ≤ r_min / 2 := hxu.le
        exact abs_le.mp habs
      · have hnorm_le : ‖O (x - u₀)‖ ≤ 2 * R := by
          rw [O.norm_map]
          have htri : ‖x - u₀‖ ≤ ‖x - u‖ + ‖u‖ + ‖u₀‖ := by
            have h1 : x - u₀ = (x - u) + (u - u₀) := by abel
            rw [h1]
            linarith [norm_add_le (x - u) (u - u₀), norm_sub_le u u₀]
          linarith [(hF u hu).2, hR_u0, hxu]
        have habs : |(O (x - u₀)).ofLp i| ≤ 2 * R := by
          rw [← Real.norm_eq_abs]; exact (PiLp.norm_apply_le _ i).trans hnorm_le
        exact abs_le.mp habs
    have hvol_slab : volume slab = ENNReal.ofReal (r_min * (4 * R) ^ (d - 1)) := by
      have hO_mp : MeasurePreserving (fun x : Euc d => O (x - u₀)) volume volume :=
        (LinearIsometryEquiv.measurePreserving O).comp (measurePreserving_sub_right volume u₀)
      have hcomp_mp : MeasurePreserving (fun x : Euc d => (O (x - u₀)).ofLp) volume volume :=
        (PiLp.volume_preserving_ofLp (Fin d)).comp hO_mp
      have hbox_meas : MeasurableSet box := MeasurableSet.univ_pi fun i => by split_ifs <;> exact measurableSet_Icc
      rw [hcomp_mp.measure_preimage hbox_meas.nullMeasurableSet]
      rw [volume_pi, Measure.pi_pi]
      have hvol_i : ∀ i : Fin d,
          volume (if i.val = 0 then Set.Icc (-(r_min / 2)) (r_min / 2) else Set.Icc (-(2 * R)) (2 * R)) =
          ENNReal.ofReal (if i.val = 0 then r_min / 2 - -(r_min / 2) else 2 * R - -(2 * R)) := fun i => by
        split_ifs <;> exact Real.volume_Icc
      simp_rw [hvol_i]
      have hprod : (∏ i : Fin d, ENNReal.ofReal (if i.val = 0 then r_min / 2 - -(r_min / 2) else 2 * R - -(2 * R))) =
          ENNReal.ofReal (r_min * (4 * R) ^ (d - 1)) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (⟨0, hd⟩ : Fin d))]
        have h0 : (if (⟨0, hd⟩ : Fin d).val = 0 then r_min / 2 - -(r_min / 2) else 2 * R - -(2 * R)) = r_min := by
          simp
        have hrest : ∏ i ∈ Finset.univ.erase (⟨0, hd⟩ : Fin d),
            ENNReal.ofReal (if i.val = 0 then r_min / 2 - -(r_min / 2) else 2 * R - -(2 * R)) =
            ENNReal.ofReal ((4 * R) ^ (d - 1)) := by
          have heq : ∀ i ∈ Finset.univ.erase (⟨0, hd⟩ : Fin d),
              ENNReal.ofReal (if i.val = 0 then r_min / 2 - -(r_min / 2) else 2 * R - -(2 * R)) =
              ENNReal.ofReal (4 * R) := fun i hi => by
            have hne : i ≠ ⟨0, hd⟩ := (Finset.mem_erase.mp hi).1
            have hval : i.val ≠ 0 := fun h => hne (Fin.ext h)
            simp only [hval, ↓reduceIte]; congr 1; ring
          rw [Finset.prod_congr rfl heq, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _),
            Finset.card_univ, Fintype.card_fin, ENNReal.ofReal_pow (by positivity)]
        rw [h0, hrest, ← ENNReal.ofReal_mul hr.le]
      exact hprod
    have hvol_le : volume (⋃ u ∈ F, Metric.ball u (r_min / 2)) ≤ ENNReal.ofReal (r_min * (4 * R) ^ (d - 1)) := by
      rw [← hvol_slab]; exact measure_mono hsub
    rw [measure_biUnion_finset hdisj (fun _ _ => Metric.isOpen_ball.measurableSet)] at hvol_le
    have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol_le
    rw [ENNReal.toReal_sum (fun _ _ => measure_ball_lt_top.ne),
      ENNReal.toReal_ofReal (by positivity)] at hto
    simp_rw [volume_ball_euc _ (by linarith : 0 < r_min / 2)] at hto
    rw [Finset.sum_const, nsmul_eq_mul] at hto
    exact hto
  -- Deduce `(S ∩ closedBall 0 R).Finite` from `hfin_bound` and finish!
  have hfin : (S ∩ Metric.closedBall (0 : Euc d) R).Finite := by
    by_contra hinf
    obtain ⟨F, hFsub, hFcard⟩ := Set.Infinite.exists_subset_card_eq hinf
      (Nat.ceil (r_min * (4 * R) ^ (d - 1) / (V₁ * (r_min / 2) ^ d)) + 1)
    have h1 := hfin_bound F fun u hu => by
      have hm := hFsub hu; exact ⟨hm.1, by simpa [Metric.mem_closedBall, dist_zero_right] using hm.2⟩
    have hden_pos : 0 < V₁ * (r_min / 2) ^ d := mul_pos hV₁_pos (pow_pos (by linarith) d)
    have hle := (le_div_iff₀ hden_pos).mpr h1
    rw [hFcard] at hle; push_cast at hle
    linarith [Nat.le_ceil (r_min * (4 * R) ^ (d - 1) / (V₁ * (r_min / 2) ^ d))]
  have hcard_le := hfin_bound hfin.toFinset fun u hu => by
    have hm := hfin.mem_toFinset.mp hu
    exact ⟨hm.1, by simpa [Metric.mem_closedBall, dist_zero_right] using hm.2⟩
  rw [← Set.ncard_eq_toFinset_card _ hfin] at hcard_le
  rw [volume_ball_euc (0 : Euc d) hR_pos]
  have hden1 : 0 < V₁ * (r_min / 2) ^ d := mul_pos hV₁_pos (pow_pos (by linarith) d)
  have hden2 : 0 < V₁ * R ^ d := mul_pos hV₁_pos (pow_pos hR_pos d)
  have hR_pow : R ^ d = R ^ (d - 1) * R := by rw [← pow_succ, Nat.sub_add_cancel hd]
  rw [div_le_iff₀ hden2]
  have h1 : ((S ∩ Metric.closedBall (0 : Euc d) R).ncard : ℝ) ≤
      r_min * (4 * R) ^ (d - 1) / (V₁ * (r_min / 2) ^ d) := (le_div_iff₀ hden1).mpr hcard_le
  calc ((S ∩ Metric.closedBall (0 : Euc d) R).ncard : ℝ)
      ≤ r_min * (4 * R) ^ (d - 1) / (V₁ * (r_min / 2) ^ d) := h1
    _ = C_slab * R⁻¹ * (V₁ * R ^ d) := by
        dsimp [C_slab]; rw [mul_pow, hR_pow]
        have hRd1 : R ^ (d - 1) ≠ 0 := pow_ne_zero _ hR_pos.ne'
        have hr2 : (r_min / 2) ^ d ≠ 0 := pow_ne_zero _ (by linarith)
        field_simp [hV₁_pos.ne', hR_pos.ne', hRd1, hr2]

/-- PID lattice extraction for a full-rank even-integral subset `S ⊆ Euc d`:
if `u₀ ∈ S`, `span_ℝ {u - u₀ | u ∈ S} = ⊤`, and `∀ u v ∈ S, ‖evenScale d • (u - v)‖^2 ∈ 2 ℤ`,
then `G := AddSubgroup.closure {u - u₀ | u ∈ S}` is generated over `ℤ` by an invertible matrix `B`
with even-integral Gram matrix (so `1 ≤ |B.det|` by `t07_part4_even_integral_covolume`). -/
lemma even_integral_subgroup_basis {d : ℕ} (hd_mag : MagicDim d)
    {S : Set (Euc d)} {u₀ : Euc d} (hu₀ : u₀ ∈ S)
    (hspan : Submodule.span ℝ { v : Euc d | ∃ u ∈ S, v = u - u₀ } = ⊤)
    (heven : ∀ u ∈ S, ∀ v ∈ S, ∃ k : ℤ, ‖evenScale d • (u - v)‖ ^ 2 = 2 * (k : ℝ)) :
    ∃ B : Matrix (Fin d) (Fin d) ℝ,
      B.det ≠ 0 ∧
      (1 : ℝ) ≤ |B.det| ∧
      (∀ u ∈ S, ∃ n : Fin d → ℤ, u = u₀ + (EuclideanSpace.equiv (Fin d) ℝ).symm (B.mulVec fun i => (n i : ℝ))) ∧
      (∀ n : Fin d → ℤ, (EuclideanSpace.equiv (Fin d) ℝ).symm (B.mulVec fun i => (n i : ℝ)) ∈
        AddSubgroup.closure { v : Euc d | ∃ u ∈ S, v = u - u₀ }) ∧
      (∀ n : Fin d → ℤ, ∃ k : ℤ,
        ‖evenScale d • (EuclideanSpace.equiv (Fin d) ℝ).symm (B.mulVec fun i => (n i : ℝ))‖ ^ 2 = 2 * (k : ℝ)) := by
  let α : ℝ := evenScale d
  have hα_pos : 0 < α := by
    dsimp [α, evenScale]; split_ifs <;> positivity
  let Gen : Set (Euc d) := { v : Euc d | ∃ u ∈ S, v = u - u₀ }
  let G : AddSubgroup (Euc d) := AddSubgroup.closure Gen
  -- Step 1: Polarization shows `∀ a b ∈ Gen`, `⟨α a, α b⟩ ∈ ℤ` and `‖α a‖^2 ∈ 2 ℤ`!
  have hgen_even : ∀ a ∈ Gen, ∃ k : ℤ, ‖α • a‖ ^ 2 = 2 * (k : ℝ) := by
    rintro a ⟨u, hu, rfl⟩; exact heven u hu u₀ hu₀
  have hgen_inner : ∀ a ∈ Gen, ∀ b ∈ Gen, ∃ k : ℤ, @inner ℝ _ _ (α • a) (α • b) = (k : ℝ) := by
    rintro a ⟨u, hu, rfl⟩ b ⟨v, hv, rfl⟩
    rcases heven u hu u₀ hu₀ with ⟨k₁, hk₁⟩
    rcases heven v hv u₀ hu₀ with ⟨k₂, hk₂⟩
    rcases heven u hu v hv with ⟨k₃, hk₃⟩
    refine ⟨k₁ + k₂ - k₃, ?_⟩
    have hdiff : α • (u - u₀) - α • (v - u₀) = α • (u - v) := by rw [← smul_sub]; congr 1; abel
    have hpol : ‖α • (u - u₀) - α • (v - u₀)‖ ^ 2 =
        ‖α • (u - u₀)‖ ^ 2 - 2 * @inner ℝ _ _ (α • (u - u₀)) (α • (v - u₀)) + ‖α • (v - u₀)‖ ^ 2 :=
      norm_sub_sq_real _ _
    rw [hdiff, hk₁, hk₂, hk₃] at hpol
    push_cast; linarith
  -- Extend to ALL `a, b ∈ G` by induction on `AddSubgroup.closure`!
  have hG_inner : ∀ a ∈ G, ∀ b ∈ G, ∃ k : ℤ, @inner ℝ _ _ (α • a) (α • b) = (k : ℝ) := by
    have hleft : ∀ a ∈ G, ∀ b ∈ Gen, ∃ k : ℤ, @inner ℝ _ _ (α • a) (α • b) = (k : ℝ) := by
      intro a ha
      refine AddSubgroup.closure_induction (p := fun a _ => ∀ b ∈ Gen, ∃ k : ℤ, @inner ℝ _ _ (α • a) (α • b) = (k : ℝ))
        (fun x hx b hb => hgen_inner x hx b hb)
        (fun b _ => ⟨0, by simp⟩)
        (fun x y _ _ ihx ihy b hb => by
          rcases ihx b hb with ⟨kx, hkx⟩; rcases ihy b hb with ⟨ky, hky⟩
          refine ⟨kx + ky, ?_⟩; rw [smul_add, inner_add_left, hkx, hky]; push_cast; ring)
        (fun x _ ihx b hb => by
          rcases ihx b hb with ⟨kx, hkx⟩
          refine ⟨-kx, ?_⟩; rw [smul_neg, inner_neg_left, hkx]; push_cast; ring) ha
    intro a ha b hb
    refine AddSubgroup.closure_induction (p := fun b _ => ∃ k : ℤ, @inner ℝ _ _ (α • a) (α • b) = (k : ℝ))
      (fun y hy => hleft a ha y hy)
      ⟨0, by simp⟩
      (fun x y _ _ ihx ihy => by
        rcases ihx with ⟨kx, hkx⟩; rcases ihy with ⟨ky, hky⟩
        refine ⟨kx + ky, ?_⟩; rw [smul_add, inner_add_right, hkx, hky]; push_cast; ring)
      (fun x _ ihx => by
        rcases ihx with ⟨kx, hkx⟩
        refine ⟨-kx, ?_⟩; rw [smul_neg, inner_neg_right, hkx]; push_cast; ring) hb
  have hG_even : ∀ a ∈ G, ∃ k : ℤ, ‖α • a‖ ^ 2 = 2 * (k : ℝ) := by
    intro a ha
    refine AddSubgroup.closure_induction (p := fun a _ => ∃ k : ℤ, ‖α • a‖ ^ 2 = 2 * (k : ℝ))
      (fun x hx => hgen_even x hx)
      ⟨0, by simp⟩
      (fun x y hx hy ihx ihy => by
        rcases ihx with ⟨kx, hkx⟩; rcases ihy with ⟨ky, hky⟩
        rcases hG_inner x hx y hy with ⟨kxy, hkxy⟩
        refine ⟨kx + ky + kxy, ?_⟩
        rw [smul_add, norm_add_sq_real, hkx, hky, hkxy]; push_cast; ring)
      (fun x _ ihx => by
        rcases ihx with ⟨kx, hkx⟩
        refine ⟨kx, ?_⟩; rw [smul_neg, norm_neg, hkx]) ha
  -- Step 2: Pick a basis `e : Fin d → Euc d` of `Euc d` with `∀ j, e j ∈ Gen ⊆ G`!
  obtain ⟨s_sub, hs_sub, hs_span, hs_indep⟩ := exists_linearIndependent ℝ Gen
  have htop_range : ⊤ ≤ Submodule.span ℝ (Set.range (Subtype.val : s_sub → Euc d)) := by
    rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq]; exact (hs_span.trans hspan).ge
  have hcard : Nat.card s_sub = d := by
    let b := Module.Basis.mk hs_indep htop_range
    have h1 := Module.finrank_eq_nat_card_basis b
    rw [finrank_euclideanSpace_fin] at h1
    exact h1.symm
  have hfin_s : Finite s_sub := Nat.finite_of_card_ne_zero (by rw [hcard]; rcases hd_mag with rfl | rfl | rfl <;> omega)
  let eqv : Fin d ≃ s_sub := (Finite.equivFinOfCardEq hcard).symm
  let e : Fin d → Euc d := fun j => (eqv j).1
  have he_mem : ∀ j : Fin d, e j ∈ G := fun j => AddSubgroup.subset_closure (hs_sub (eqv j).2)
  let he_basis : Module.Basis (Fin d) ℝ (Euc d) :=
    (Module.Basis.mk hs_indep htop_range).reindex eqv.symm
  have he_span : Submodule.span ℝ (Set.range e) = ⊤ := by
    have h := he_basis.span_eq
    have hfun : (he_basis : Fin d → Euc d) = e := by ext j; simp [he_basis, e]
    rwa [hfun] at h
  -- Step 3: Inject `G` into `Fin d → ℤ` via `T(a)_j := ⟨α a, α (e j)⟩`!
  let T : Euc d →ₗ[ℝ] (Fin d → ℝ) :=
    { toFun := fun a j => @inner ℝ _ _ (α • a) (α • e j)
      map_add' := fun a b => by ext j; simp [smul_add, inner_add_left]
      map_smul' := fun r a => by
        ext j
        simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, inner_smul_left, RCLike.conj_to_real]
        ring }
  have hT_inj : Function.Injective T := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    have horth : ∀ v : Euc d, @inner ℝ _ _ (α • a) (α • v) = 0 := by
      intro v
      have hv : v ∈ Submodule.span ℝ (Set.range e) := by rw [he_span]; trivial
      refine Submodule.span_induction (p := fun v _ => @inner ℝ _ _ (α • a) (α • v) = 0)
        (fun x hx => by rcases hx with ⟨j, rfl⟩; exact congr_fun ha j)
        (by simp)
        (fun x y _ _ hx hy => by rw [smul_add, inner_add_right, hx, hy, add_zero])
        (fun r x _ hx => by rw [smul_comm α r, inner_smul_right, hx, mul_zero]) hv
    have h0 := horth a
    rw [real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero, smul_eq_zero] at h0
    exact h0.resolve_left hα_pos.ne'
  -- Pull `T(G)` back to a `ℤ`-submodule `M_Z ≤ (Fin d → ℤ)`!
  let embZ : (Fin d → ℤ) →ₗ[ℤ] (Fin d → ℝ) :=
    { toFun := fun z j => (z j : ℝ)
      map_add' := fun x y => by ext j; simp
      map_smul' := fun r x => by ext j; simp }
  have hembZ_inj : Function.Injective embZ := fun x y h => by
    ext j; exact Int.cast_injective (congr_fun h j)
  let M_Z : Submodule ℤ (Fin d → ℤ) :=
    { carrier := { z : Fin d → ℤ | ∃ a ∈ G, T a = embZ z }
      add_mem' := by
        rintro x y ⟨a, ha, hax⟩ ⟨b, hb, hby⟩
        exact ⟨a + b, G.add_mem ha hb, by rw [map_add, hax, hby, map_add]⟩
      zero_mem' := ⟨0, G.zero_mem, by simp⟩
      smul_mem' := by
        rintro r x ⟨a, ha, hax⟩
        refine ⟨r • a, G.zsmul_mem ha r, ?_⟩
        rw [map_zsmul, hax, map_zsmul] }
  -- Apply `Submodule.basisOfPid` to get a `ℤ`-basis `bZ : Fin n → M_Z`!
  obtain ⟨n, bZ⟩ := Submodule.basisOfPid (Pi.basisFun ℤ (Fin d)) M_Z
  -- Lift each basis element `bZ j : M_Z` back to a unique `w j ∈ G`!
  let w : Fin n → Euc d := fun j => (bZ j).2.choose
  have hw_spec : ∀ j : Fin n, w j ∈ G ∧ T (w j) = embZ (bZ j).1 := fun j => (bZ j).2.choose_spec
  -- Show `w` spans `G` over `ℤ`, hence spans `Euc d` over `ℝ`, AND is `ℝ`-linearly independent, so `n = d`!
  have hw_span_G : ∀ a ∈ G, ∃ c : Fin n → ℤ, a = ∑ j : Fin n, c j • w j := by
    intro a ha
    have hTa_Z : ∃ z : Fin d → ℤ, T a = embZ z := by
      have hcoord : ∀ j : Fin d, ∃ k : ℤ, T a j = (k : ℝ) := fun j => hG_inner a ha (e j) (he_mem j)
      exact ⟨fun j => (hcoord j).choose, by ext j; exact (hcoord j).choose_spec⟩
    rcases hTa_Z with ⟨z, hz⟩
    let zM : M_Z := ⟨z, ⟨a, ha, hz⟩⟩
    have hrep := bZ.sum_repr zM
    refine ⟨fun j => bZ.repr zM j, ?_⟩
    apply hT_inj
    rw [hz, map_sum]
    have h1 : embZ z = ∑ j : Fin n, (bZ.repr zM j : ℤ) • embZ (bZ j).1 := by
      have h2 : embZ ((∑ j : Fin n, bZ.repr zM j • bZ j : M_Z).1) = embZ z := congrArg (fun m : M_Z => embZ m.1) hrep
      rw [Submodule.coe_sum, map_sum] at h2
      have h3 : ∀ j : Fin n, embZ ((bZ.repr zM j • bZ j : M_Z).1) = (bZ.repr zM j : ℤ) • embZ (bZ j).1 := fun j => by
        change embZ (bZ.repr zM j • (bZ j).1) = _; exact map_zsmul embZ _ _
      simp_rw [h3] at h2
      exact h2.symm
    rw [h1]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_zsmul, (hw_spec j).2]
  have hw_span_R : Submodule.span ℝ (Set.range w) = ⊤ := by
    rw [eq_top_iff]
    intro v _
    have hv : v ∈ Submodule.span ℝ (Set.range e) := by rw [he_span]; trivial
    refine Submodule.span_induction (p := fun v _ => v ∈ Submodule.span ℝ (Set.range w))
      (fun x hx => by
        rcases hx with ⟨j, rfl⟩
        rcases hw_span_G (e j) (he_mem j) with ⟨c, hc⟩
        rw [hc]
        refine Submodule.sum_mem _ fun k _ => ?_
        rw [← Int.cast_smul_eq_zsmul ℝ]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩))
      (Submodule.zero_mem _) (fun _ _ _ _ hx hy => Submodule.add_mem _ hx hy)
      (fun r _ _ hx => Submodule.smul_mem _ r hx) hv
  have hw_indep_Z : LinearIndependent ℤ (fun j : Fin n => (bZ j).1) :=
    bZ.linearIndependent.map' M_Z.subtype (Submodule.ker_subtype M_Z)
  -- Moreover, since `n ≤ d` (as `M_Z ≤ ℤ^d`) and `range w` spans `ℝ^d` (`d ≤ n`), we have `n = d`!
  have hn_ge_d : d ≤ n := by
    have h1 := finrank_span_le_card (R := ℝ) (Set.range w)
    rw [hw_span_R, finrank_top, finrank_euclideanSpace_fin] at h1
    have h2 : (Set.range w).toFinset.card ≤ n := by
      have hsub : (Set.range w).toFinset ⊆ Finset.univ.image w := by
        intro x hx; simp only [Set.mem_toFinset, Set.mem_range] at hx
        rcases hx with ⟨j, rfl⟩; exact Finset.mem_image_of_mem w (Finset.mem_univ j)
      exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
    simpa [Set.toFinset_card] using h1.trans h2
  have hn_le_d : n ≤ d := by
    have hind_Q : LinearIndependent ℚ (fun j : Fin n => fun i : Fin d => ((bZ j).1 i : ℚ)) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      let D : ℕ := ∏ j : Fin n, (c j).den
      have hD_pos : 0 < D := Finset.prod_pos fun j _ => (c j).pos
      let cZ : Fin n → ℤ := fun j => (c j).num * ((D / (c j).den : ℕ) : ℤ)
      have hcZ_cast : ∀ j : Fin n, (cZ j : ℚ) = (D : ℚ) * c j := fun j => by
        dsimp [cZ]
        have hdvd : (c j).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
        have hmul_q : ((D / (c j).den : ℕ) : ℚ) * ((c j).den : ℚ) = (D : ℚ) := by
          exact_mod_cast Nat.div_mul_cancel hdvd
        have hden_ne : ((c j).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (c j).pos.ne'
        have hrat : (c j) * ((c j).den : ℚ) = ((c j).num : ℚ) := Rat.mul_den_eq_num (c j)
        apply mul_right_cancel₀ hden_ne
        push_cast
        calc ((c j).num : ℚ) * ((D / (c j).den : ℕ) : ℚ) * ((c j).den : ℚ)
            = ((c j).num : ℚ) * (((D / (c j).den : ℕ) : ℚ) * ((c j).den : ℚ)) := by ring
          _ = ((c j).num : ℚ) * (D : ℚ) := by rw [hmul_q]
          _ = (D : ℚ) * ((c j) * ((c j).den : ℚ)) := by rw [hrat]; ring
          _ = (D : ℚ) * c j * ((c j).den : ℚ) := by ring
      have hsumZ : ∑ j : Fin n, cZ j • (bZ j).1 = 0 := by
        ext i
        apply (Int.cast_injective (α := ℚ))
        have hci := congr_fun hc i
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hci ⊢
        push_cast
        have hrew : (∑ j : Fin n, (cZ j : ℚ) * ((bZ j).1 i : ℚ)) =
            (D : ℚ) * ∑ j : Fin n, c j * ((bZ j).1 i : ℚ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by rw [hcZ_cast j]; ring
        rw [hrew, hci, mul_zero]
      have hcZ0 := Fintype.linearIndependent_iff.mp hw_indep_Z cZ hsumZ
      intro j
      have h0 : (D : ℚ) * c j = 0 := by
        have := hcZ_cast j
        rw [hcZ0 j, Int.cast_zero] at this
        exact this.symm
      exact (mul_eq_zero.mp h0).resolve_left (Nat.cast_ne_zero.mpr hD_pos.ne')
    have h1 := hind_Q.fintype_card_le_finrank
    simpa [Module.finrank_fin_fun] using h1
  have hnd : n = d := le_antisymm hn_le_d hn_ge_d
  subst n
  -- Form the `d × d` matrix `B` whose `j`-th column is `w j`!
  let B : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i j => (w j).ofLp i
  have hB_mulVec : ∀ c : Fin d → ℝ,
      (EuclideanSpace.equiv (Fin d) ℝ).symm (B.mulVec c) = ∑ j : Fin d, c j • w j := fun c => by
    ext i
    simp [B, Matrix.mulVec, dotProduct, mul_comm]
  have hB_det : B.det ≠ 0 := by
    intro h0
    obtain ⟨c, hc_ne, hc_eq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    have hsum0 : ∑ j : Fin d, c j • w j = 0 := by
      rw [← hB_mulVec c, hc_eq]; simp
    -- Since `range w` spans `ℝ^d` and has cardinality `d`, `w` is `ℝ`-linearly independent!
    have hind : LinearIndependent ℝ w :=
      linearIndependent_of_top_le_span_of_card_eq_finrank (by rw [hw_span_R]) (by rw [finrank_euclideanSpace_fin, Fintype.card_fin])
    exact hc_ne (funext fun j => Fintype.linearIndependent_iff.mp hind c hsum0 j)
  have hB_col : ∀ j : Fin d, (EuclideanSpace.equiv (Fin d) ℝ).symm (fun i => B i j) = w j := fun j => by
    ext i; simp [B]
  have hdet_ge1 : (1 : ℝ) ≤ |B.det| :=
    t07_part4_even_integral_covolume d B hd_mag hB_det
      (fun j => by rw [hB_col j]; exact hG_even (w j) (hw_spec j).1)
      (fun j₁ j₂ => by rw [hB_col j₁, hB_col j₂]; exact hG_inner (w j₁) (hw_spec j₁).1 (w j₂) (hw_spec j₂).1)
  refine ⟨B, hB_det, hdet_ge1, ?_, ?_, ?_⟩
  · intro u hu
    rcases hw_span_G (u - u₀) (AddSubgroup.subset_closure ⟨u, hu, rfl⟩) with ⟨c, hc⟩
    refine ⟨c, ?_⟩
    rw [hB_mulVec]
    have hrew : (∑ j : Fin d, (c j : ℝ) • w j) = ∑ j : Fin d, c j • w j :=
      Finset.sum_congr rfl fun j _ => Int.cast_smul_eq_zsmul ℝ (c j) (w j)
    rw [hrew, ← hc]; abel
  · intro m
    rw [hB_mulVec]
    have hrew : (∑ j : Fin d, (m j : ℝ) • w j) = ∑ j : Fin d, m j • w j :=
      Finset.sum_congr rfl fun j _ => Int.cast_smul_eq_zsmul ℝ (m j) (w j)
    rw [hrew]
    exact AddSubgroup.sum_mem G fun j _ => G.zsmul_mem (hw_spec j).1 (m j)
  · intro m
    have hmem : (EuclideanSpace.equiv (Fin d) ℝ).symm (B.mulVec fun i => (m i : ℝ)) ∈ G := by
      rw [hB_mulVec]
      have hrew : (∑ j : Fin d, (m j : ℝ) • w j) = ∑ j : Fin d, m j • w j :=
        Finset.sum_congr rfl fun j _ => Int.cast_smul_eq_zsmul ℝ (m j) (w j)
      rw [hrew]
      exact AddSubgroup.sum_mem G fun j _ => G.zsmul_mem (hw_spec j).1 (m j)
    exact hG_even _ hmem

/-- Lattice ball-counting asymptotic: for any invertible `B : Matrix (Fin d) (Fin d) ℝ` and any shift `u₀`,
the number of points of `u₀ + B · ℤ^d` in `Metric.closedBall 0 R` divided by `vol(B(0, R))` tends to
`|B.det|⁻¹` as `R → ∞`. -/
lemma lattice_ball_count_tendsto {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ) (hdet : B.det ≠ 0) (u₀ : Euc d) :
    let Lat : Set (Euc d) := { x : Euc d | ∃ n : Fin d → ℤ,
      x = u₀ + (EuclideanSpace.equiv (Fin d) ℝ).symm (B.mulVec fun i => (n i : ℝ)) }
    Tendsto (fun R : ℝ =>
        ((Lat ∩ Metric.closedBall (0 : Euc d) R).ncard : ℝ) / (volume (Metric.ball (0 : Euc d) R)).toReal)
      atTop (nhds |B.det|⁻¹) := by
  intro Lat
  let fB : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) := Matrix.toLin' B
  let Lmap : Euc d →ₗ[ℝ] Euc d :=
    (EuclideanSpace.equiv (Fin d) ℝ).symm.toLinearMap.comp (fB.comp (EuclideanSpace.equiv (Fin d) ℝ).toLinearMap)
  have hL_apply : ∀ y : Euc d, Lmap y = (EuclideanSpace.equiv (Fin d) ℝ).symm (B.mulVec y.ofLp) := fun y => by
    ext i; rfl
  have hdet_pos : 0 < |B.det| := abs_pos.mpr hdet
  -- Fundamental parallelotope `P0 := Lmap '' { y | ∀ i, 0 ≤ y i ∧ y i < 1 }` has volume `|B.det|` and bounded diameter `D_B`!
  let cell0 : Set (Fin d → ℝ) := Set.univ.pi fun _ : Fin d => Set.Ico (0 : ℝ) 1
  let P0 : Set (Euc d) := (fun y : Fin d → ℝ => (EuclideanSpace.equiv (Fin d) ℝ).symm (B.mulVec y)) '' cell0
  let D_B : ℝ := (∑ j : Fin d, ‖(EuclideanSpace.equiv (Fin d) ℝ).symm (fun i => B i j)‖) + 1
  have hDB_pos : 0 < D_B := by dsimp [D_B]; positivity
  have hP0_norm : ∀ p ∈ P0, ‖p‖ ≤ D_B := by
    rintro _ ⟨y, hy, rfl⟩
    have hsum : (EuclideanSpace.equiv (Fin d) ℝ).symm (B.mulVec y) =
        ∑ j : Fin d, y j • (EuclideanSpace.equiv (Fin d) ℝ).symm (fun i => B i j) := by
      ext i; simp [Matrix.mulVec, dotProduct, mul_comm]
    dsimp only; rw [hsum]
    calc ‖∑ j : Fin d, y j • (EuclideanSpace.equiv (Fin d) ℝ).symm (fun i => B i j)‖
        ≤ ∑ j : Fin d, ‖y j • (EuclideanSpace.equiv (Fin d) ℝ).symm (fun i => B i j)‖ := norm_sum_le _ _
      _ = ∑ j : Fin d, |y j| * ‖(EuclideanSpace.equiv (Fin d) ℝ).symm (fun i => B i j)‖ := by
          simp_rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ∑ j : Fin d, 1 * ‖(EuclideanSpace.equiv (Fin d) ℝ).symm (fun i => B i j)‖ := by
          refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          have hj := hy j (Set.mem_univ j)
          rw [abs_of_nonneg hj.1]; exact hj.2.le
      _ ≤ D_B := by simp only [one_mul]; dsimp [D_B]; linarith
  have hP0_meas : MeasurableSet P0 := by
    have hcell_meas : MeasurableSet cell0 := MeasurableSet.univ_pi fun _ => measurableSet_Ico
    let eB : (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ) := Matrix.toLin' B |>.equivOfDetNeZero (by simpa using hdet)
    let eE : (Fin d → ℝ) ≃L[ℝ] Euc d := (eB.toContinuousLinearEquiv).trans (EuclideanSpace.equiv (Fin d) ℝ).symm
    have hP0_eq : P0 = eE '' cell0 := by
      ext x; simp [P0, eE, eB, LinearEquiv.toContinuousLinearEquiv, Matrix.toLin'_apply]
    rw [hP0_eq]
    exact eE.toHomeomorph.toMeasurableEquiv.measurableSet_image.mpr hcell_meas
  have hP0_vol : volume P0 = ENNReal.ofReal |B.det| := by
    have hmp := PiLp.volume_preserving_ofLp (Fin d)
    have hcell_meas : MeasurableSet cell0 := MeasurableSet.univ_pi fun _ => measurableSet_Ico
    have hcell_vol : volume cell0 = 1 := by
      rw [volume_pi, Measure.pi_pi]; simp [Real.volume_Ico]
    have hP0_pre : (@WithLp.ofLp 2 (Fin d → ℝ)) ⁻¹' (fB '' cell0) = P0 := by
      ext x
      simp only [Set.mem_preimage, Set.mem_image, P0, fB, Matrix.toLin'_apply]
      constructor
      · rintro ⟨y, hy, hxy⟩
        exact ⟨y, hy, by ext i; exact (congr_fun hxy i)⟩
      · rintro ⟨y, hy, rfl⟩
        exact ⟨y, hy, by ext i; simp⟩
    have hfB_meas : MeasurableSet (fB '' cell0) := by
      let eB : (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ) := fB.equivOfDetNeZero (by simpa [fB] using hdet)
      exact eB.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv.measurableSet_image.mpr hcell_meas
    rw [← hP0_pre, hmp.measure_preimage hfB_meas.nullMeasurableSet,
      Measure.addHaar_image_linearMap volume fB cell0, hcell_vol, mul_one, LinearMap.det_toLin']
  -- Pairwise disjointness and tiling of `Euc d` by `{ x + P0 | x ∈ Lat }`!
  have hlat_tile : ∀ z : Euc d, ∃! n : Fin d → ℤ,
      z - (u₀ + (EuclideanSpace.equiv (Fin d) ℝ).symm (B.mulVec fun i => (n i : ℝ))) ∈ P0 := by
    intro z
    let y : Fin d → ℝ := B⁻¹.mulVec (z - u₀).ofLp
    let n₀ : Fin d → ℤ := fun i => ⌊y i⌋
    refine ⟨n₀, ?_, ?_⟩
    · refine ⟨fun i => y i - (n₀ i : ℝ), fun i _ => ⟨sub_nonneg.mpr (Int.floor_le (y i)), by linarith [Int.lt_floor_add_one (y i)]⟩, ?_⟩
      ext i
      have hmul : B.mulVec (fun j => y j - (n₀ j : ℝ)) = (z - u₀).ofLp - B.mulVec (fun j => (n₀ j : ℝ)) := by
        rw [show (fun j => y j - (n₀ j : ℝ)) = y - (fun j => (n₀ j : ℝ)) from rfl, Matrix.mulVec_sub]
        congr 1
        dsimp [y]
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mulVec]
      simp only [euc_symm_apply, PiLp.sub_apply, PiLp.add_apply]
      have hi := congr_fun hmul i
      simp only [Pi.sub_apply, PiLp.sub_apply] at hi
      rw [hi]; ring
    · rintro n ⟨r, hr, hr_eq⟩
      ext i
      have hmul : B.mulVec r = (z - u₀).ofLp - B.mulVec (fun j => (n j : ℝ)) := by
        ext j
        have hj := congrArg (fun v : Euc d => v.ofLp j) hr_eq
        simp only [euc_symm_apply, PiLp.sub_apply, PiLp.add_apply, Pi.sub_apply] at hj ⊢
        linarith
      have hy_eq : y = r + fun j => (n j : ℝ) := by
        dsimp [y]
        have h1 : B⁻¹.mulVec (B.mulVec r) = B⁻¹.mulVec ((z - u₀).ofLp - B.mulVec fun j => (n j : ℝ)) :=
          congrArg B⁻¹.mulVec hmul
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mulVec,
          Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet),
          Matrix.one_mulVec] at h1
        ext j
        have hj := congr_fun h1 j
        simp only [Pi.sub_apply, Pi.add_apply] at hj ⊢
        change (B⁻¹.mulVec (z - u₀).ofLp) j = r j + (n j : ℝ)
        linarith
      have hyi : y i = r i + (n i : ℝ) := congr_fun hy_eq i
      have hri := hr i (Set.mem_univ i)
      exact (Int.floor_eq_iff.mpr ⟨by linarith [hri.1], by linarith [hri.2]⟩).symm
  -- Sandwich `(Lat ∩ closedBall 0 R).ncard / vol(B(0, R))` between `|B.det|⁻¹ * (1 - D_B / R)^d` and `|B.det|⁻¹ * (1 + D_B / R)^d`!
  have hlow_lim : Tendsto (fun R : ℝ => |B.det|⁻¹ * (1 - D_B / R) ^ d) atTop (nhds |B.det|⁻¹) := by
    have h1 : Tendsto (fun R : ℝ => 1 - D_B / R) atTop (nhds (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_id)
    rw [sub_zero] at h1
    simpa using (h1.pow d).const_mul |B.det|⁻¹
  have hhi_lim : Tendsto (fun R : ℝ => |B.det|⁻¹ * (1 + D_B / R) ^ d) atTop (nhds |B.det|⁻¹) := by
    have h1 : Tendsto (fun R : ℝ => 1 + D_B / R) atTop (nhds (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
    rw [add_zero] at h1
    simpa using (h1.pow d).const_mul |B.det|⁻¹
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim hhi_lim ?_ ?_
  · -- Lower bound for `R ≥ D_B + 1`: `Metric.ball 0 (R - D_B) ⊆ ⋃_{x ∈ Lat ∩ closedBall 0 R} (x + P0)`!
    filter_upwards [eventually_ge_atTop (D_B + 1)] with R hR
    have hR_pos : 0 < R := by linarith
    have hV₁_pos : 0 < (volume (Metric.ball (0 : Euc d) 1)).toReal := volume_unitBall_euc_pos d
    -- First show `Lat ∩ closedBall 0 R` is finite (disjoint translates of `P0` inside `ball 0 (R + D_B + 1)`)!
    have hdisj_all : ∀ x ∈ Lat, ∀ y ∈ Lat, x ≠ y → Disjoint ((x + ·) '' P0) ((y + ·) '' P0) := by
      rintro _ ⟨nx, rfl⟩ _ ⟨ny, rfl⟩ hne
      rw [Set.disjoint_left]
      rintro z ⟨px, hpx, hzx⟩ ⟨py, hpy, hzy⟩
      have huniq := (hlat_tile z).unique
        (show z - (u₀ + (EuclideanSpace.equiv (Fin d) ℝ).symm (B.mulVec fun i => (nx i : ℝ))) ∈ P0 by
          dsimp only at hzx
          have : z - (u₀ + (EuclideanSpace.equiv (Fin d) ℝ).symm (B.mulVec fun i => (nx i : ℝ))) = px := by
            rw [← hzx]; abel
          rwa [this])
        (show z - (u₀ + (EuclideanSpace.equiv (Fin d) ℝ).symm (B.mulVec fun i => (ny i : ℝ))) ∈ P0 by
          dsimp only at hzy
          have : z - (u₀ + (EuclideanSpace.equiv (Fin d) ℝ).symm (B.mulVec fun i => (ny i : ℝ))) = py := by
            rw [← hzy]; abel
          rwa [this])
      exact hne (by rw [huniq])
    have hfin : (Lat ∩ Metric.closedBall (0 : Euc d) R).Finite := by
      by_contra hinf
      let Vmax : ℝ := (volume (Metric.ball (0 : Euc d) (R + D_B + 1))).toReal
      obtain ⟨F, hFsub, hFcard⟩ := Set.Infinite.exists_subset_card_eq hinf (Nat.ceil (Vmax / |B.det|) + 1)
      have hsub_ball : (⋃ x ∈ F, (x + ·) '' P0) ⊆ Metric.ball (0 : Euc d) (R + D_B + 1) := by
        intro z hz; rcases Set.mem_iUnion₂.mp hz with ⟨x, hx, p, hp, rfl⟩
        rw [Metric.mem_ball, dist_zero_right]
        have hxR : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using (hFsub hx).2
        linarith [norm_add_le x p, hP0_norm p hp]
      have hvol_le : volume (⋃ x ∈ F, (x + ·) '' P0) ≤ volume (Metric.ball (0 : Euc d) (R + D_B + 1)) :=
        measure_mono hsub_ball
      have hdisjF : (F : Set (Euc d)).PairwiseDisjoint fun x => (x + ·) '' P0 :=
        fun x hx y hy hxy => hdisj_all x (hFsub hx).1 y (hFsub hy).1 hxy
      have hmeas_tr : ∀ x : Euc d, MeasurableSet ((x + ·) '' P0) := fun x => by
        have hpre : ((x + ·) '' P0) = (fun z => z - x) ⁻¹' P0 := by
          ext z; simp only [Set.mem_image, Set.mem_preimage]
          exact ⟨fun ⟨p, hp, hzp⟩ => by rwa [← hzp, add_sub_cancel_left], fun hz => ⟨z - x, hz, add_sub_cancel x z⟩⟩
        rw [hpre]; exact hP0_meas.preimage (measurable_sub_const x)
      rw [measure_biUnion_finset hdisjF (fun x _ => hmeas_tr x)] at hvol_le
      have hvol_tr : ∀ x : Euc d, volume ((x + ·) '' P0) = ENNReal.ofReal |B.det| := fun x => by
        have hpre : ((x + ·) '' P0) = (fun z => z - x) ⁻¹' P0 := by
          ext z; simp only [Set.mem_image, Set.mem_preimage]
          exact ⟨fun ⟨p, hp, hzp⟩ => by rwa [← hzp, add_sub_cancel_left], fun hz => ⟨z - x, hz, add_sub_cancel x z⟩⟩
        rw [hpre, (measurePreserving_sub_right volume x).measure_preimage hP0_meas.nullMeasurableSet, hP0_vol]
      simp_rw [hvol_tr, Finset.sum_const, nsmul_eq_mul] at hvol_le
      have hto := ENNReal.toReal_mono measure_ball_lt_top.ne hvol_le
      rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal hdet_pos.le, hFcard] at hto
      push_cast at hto
      have hle := (le_div_iff₀ hdet_pos).mpr hto
      linarith [Nat.le_ceil (Vmax / |B.det|)]
    -- Cover `ball 0 (R - D_B)` by `⋃ x ∈ hfin.toFinset, (x + ·) '' P0`!
    have hcov : Metric.ball (0 : Euc d) (R - D_B) ⊆ ⋃ x ∈ hfin.toFinset, (x + ·) '' P0 := by
      intro z hz
      rw [Metric.mem_ball, dist_zero_right] at hz
      rcases (hlat_tile z).exists with ⟨n, hn⟩
      let x : Euc d := u₀ + (EuclideanSpace.equiv (Fin d) ℝ).symm (B.mulVec fun i => (n i : ℝ))
      have hx_norm : ‖x‖ ≤ R := by
        have h1 : x = z - (z - x) := by abel
        rw [h1]; linarith [norm_sub_le z (z - x), hP0_norm (z - x) hn]
      refine Set.mem_iUnion₂.mpr ⟨x, hfin.mem_toFinset.mpr ⟨⟨n, rfl⟩, by simpa [Metric.mem_closedBall, dist_zero_right] using hx_norm⟩,
        ⟨z - x, hn, add_sub_cancel x z⟩⟩
    have hvol_ge : volume (Metric.ball (0 : Euc d) (R - D_B)) ≤ volume (⋃ x ∈ hfin.toFinset, (x + ·) '' P0) :=
      measure_mono hcov
    have hvol_union : volume (⋃ x ∈ hfin.toFinset, (x + ·) '' P0) ≤
        ∑ x ∈ hfin.toFinset, volume ((x + ·) '' P0) := measure_biUnion_finset_le _ _
    have hvol_tr : ∀ x : Euc d, volume ((x + ·) '' P0) = ENNReal.ofReal |B.det| := fun x => by
      have hpre : ((x + ·) '' P0) = (fun z => z - x) ⁻¹' P0 := by
        ext z; simp only [Set.mem_image, Set.mem_preimage]
        exact ⟨fun ⟨p, hp, hzp⟩ => by rwa [← hzp, add_sub_cancel_left], fun hz => ⟨z - x, hz, add_sub_cancel x z⟩⟩
      rw [hpre, (measurePreserving_sub_right volume x).measure_preimage hP0_meas.nullMeasurableSet, hP0_vol]
    have hcomb := hvol_ge.trans hvol_union
    simp_rw [hvol_tr, Finset.sum_const, nsmul_eq_mul] at hcomb
    have hto := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top) hcomb
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal hdet_pos.le,
      ← Set.ncard_eq_toFinset_card _ hfin, volume_ball_euc (0 : Euc d) (by linarith : 0 < R - D_B)] at hto
    rw [volume_ball_euc (0 : Euc d) hR_pos]
    have hden_pos : 0 < (volume (Metric.ball (0 : Euc d) 1)).toReal * R ^ d := mul_pos hV₁_pos (pow_pos hR_pos d)
    rw [le_div_iff₀ hden_pos]
    have hpow_rew : (1 - D_B / R) ^ d * R ^ d = (R - D_B) ^ d := by
      rw [← mul_pow]; congr 1; field_simp [hR_pos.ne']
    have h1 : |B.det|⁻¹ * (1 - D_B / R) ^ d * ((volume (Metric.ball (0 : Euc d) 1)).toReal * R ^ d) =
        |B.det|⁻¹ * ((volume (Metric.ball (0 : Euc d) 1)).toReal * (R - D_B) ^ d) := by
      rw [← hpow_rew]; ring
    rw [h1]
    have h2 := mul_le_mul_of_nonneg_left hto (inv_nonneg.mpr hdet_pos.le)
    have hcancel : |B.det|⁻¹ * (((Lat ∩ Metric.closedBall (0 : Euc d) R).ncard : ℝ) * |B.det|) =
        ((Lat ∩ Metric.closedBall (0 : Euc d) R).ncard : ℝ) := by field_simp [hdet_pos.ne']
    linarith
  · -- Upper bound for `R ≥ D_B + 1`: disjoint `⋃_{x ∈ Lat ∩ closedBall 0 R} (x + P0) ⊆ Metric.ball 0 (R + D_B + 1)`?
    -- Actually `Metric.closedBall 0 (R + D_B)` has the same volume as `Metric.ball 0 (R + D_B)` (`volume (Metric.ball 0 (R + D_B))`),
    -- and every `p ∈ P0` has `‖p‖ < D_B` (because `D_B = ∑ ‖col_j‖ + 1`!) so `x + P0 ⊆ Metric.ball 0 (R + D_B)` STRICTLY!
    filter_upwards [eventually_ge_atTop (D_B + 1)] with R hR
    have hR_pos : 0 < R := by linarith
    have hV₁_pos : 0 < (volume (Metric.ball (0 : Euc d) 1)).toReal := volume_unitBall_euc_pos d
    have hP0_lt : ∀ p ∈ P0, ‖p‖ < D_B := by
      rintro _ ⟨y, hy, rfl⟩
      have hsum : (EuclideanSpace.equiv (Fin d) ℝ).symm (B.mulVec y) =
          ∑ j : Fin d, y j • (EuclideanSpace.equiv (Fin d) ℝ).symm (fun i => B i j) := by
        ext i; simp [Matrix.mulVec, dotProduct, mul_comm]
      dsimp only; rw [hsum]
      calc ‖∑ j : Fin d, y j • (EuclideanSpace.equiv (Fin d) ℝ).symm (fun i => B i j)‖
          ≤ ∑ j : Fin d, ‖y j • (EuclideanSpace.equiv (Fin d) ℝ).symm (fun i => B i j)‖ := norm_sum_le _ _
        _ = ∑ j : Fin d, |y j| * ‖(EuclideanSpace.equiv (Fin d) ℝ).symm (fun i => B i j)‖ := by
            simp_rw [norm_smul, Real.norm_eq_abs]
        _ ≤ ∑ j : Fin d, 1 * ‖(EuclideanSpace.equiv (Fin d) ℝ).symm (fun i => B i j)‖ := by
            refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
            have hj := hy j (Set.mem_univ j); rw [abs_of_nonneg hj.1]; exact hj.2.le
        _ < D_B := by simp only [one_mul]; dsimp [D_B]; linarith
    have hdisj_all : ∀ x ∈ Lat, ∀ y ∈ Lat, x ≠ y → Disjoint ((x + ·) '' P0) ((y + ·) '' P0) := by
      rintro _ ⟨nx, rfl⟩ _ ⟨ny, rfl⟩ hne
      rw [Set.disjoint_left]
      rintro z ⟨px, hpx, hzx⟩ ⟨py, hpy, hzy⟩
      have huniq := (hlat_tile z).unique
        (show z - (u₀ + (EuclideanSpace.equiv (Fin d) ℝ).symm (B.mulVec fun i => (nx i : ℝ))) ∈ P0 by
          dsimp only at hzx
          have : z - (u₀ + (EuclideanSpace.equiv (Fin d) ℝ).symm (B.mulVec fun i => (nx i : ℝ))) = px := by
            rw [← hzx]; abel
          rwa [this])
        (show z - (u₀ + (EuclideanSpace.equiv (Fin d) ℝ).symm (B.mulVec fun i => (ny i : ℝ))) ∈ P0 by
          dsimp only at hzy
          have : z - (u₀ + (EuclideanSpace.equiv (Fin d) ℝ).symm (B.mulVec fun i => (ny i : ℝ))) = py := by
            rw [← hzy]; abel
          rwa [this])
      exact hne (by rw [huniq])
    have hmeas_tr : ∀ x : Euc d, MeasurableSet ((x + ·) '' P0) := fun x => by
      have hpre : ((x + ·) '' P0) = (fun z => z - x) ⁻¹' P0 := by
        ext z; simp only [Set.mem_image, Set.mem_preimage]
        exact ⟨fun ⟨p, hp, hzp⟩ => by rwa [← hzp, add_sub_cancel_left], fun hz => ⟨z - x, hz, add_sub_cancel x z⟩⟩
      rw [hpre]; exact hP0_meas.preimage (measurable_sub_const x)
    have hvol_tr : ∀ x : Euc d, volume ((x + ·) '' P0) = ENNReal.ofReal |B.det| := fun x => by
      have hpre : ((x + ·) '' P0) = (fun z => z - x) ⁻¹' P0 := by
        ext z; simp only [Set.mem_image, Set.mem_preimage]
        exact ⟨fun ⟨p, hp, hzp⟩ => by rwa [← hzp, add_sub_cancel_left], fun hz => ⟨z - x, hz, add_sub_cancel x z⟩⟩
      rw [hpre, (measurePreserving_sub_right volume x).measure_preimage hP0_meas.nullMeasurableSet, hP0_vol]
    have hfin : (Lat ∩ Metric.closedBall (0 : Euc d) R).Finite := by
      by_contra hinf
      let Vmax : ℝ := (volume (Metric.ball (0 : Euc d) (R + D_B))).toReal
      obtain ⟨F, hFsub, hFcard⟩ := Set.Infinite.exists_subset_card_eq hinf (Nat.ceil (Vmax / |B.det|) + 1)
      have hsub_ball : (⋃ x ∈ F, (x + ·) '' P0) ⊆ Metric.ball (0 : Euc d) (R + D_B) := by
        intro z hz; rcases Set.mem_iUnion₂.mp hz with ⟨x, hx, p, hp, rfl⟩
        rw [Metric.mem_ball, dist_zero_right]
        have hxR : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using (hFsub hx).2
        linarith [norm_add_le x p, hP0_lt p hp]
      have hvol_le : volume (⋃ x ∈ F, (x + ·) '' P0) ≤ volume (Metric.ball (0 : Euc d) (R + D_B)) :=
        measure_mono hsub_ball
      have hdisjF : (F : Set (Euc d)).PairwiseDisjoint fun x => (x + ·) '' P0 :=
        fun x hx y hy hxy => hdisj_all x (hFsub hx).1 y (hFsub hy).1 hxy
      rw [measure_biUnion_finset hdisjF (fun x _ => hmeas_tr x)] at hvol_le
      simp_rw [hvol_tr, Finset.sum_const, nsmul_eq_mul] at hvol_le
      have hto := ENNReal.toReal_mono measure_ball_lt_top.ne hvol_le
      rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal hdet_pos.le, hFcard] at hto
      push_cast at hto
      have hle := (le_div_iff₀ hdet_pos).mpr hto
      linarith [Nat.le_ceil (Vmax / |B.det|)]
    have hsub_ball : (⋃ x ∈ hfin.toFinset, (x + ·) '' P0) ⊆ Metric.ball (0 : Euc d) (R + D_B) := by
      intro z hz; rcases Set.mem_iUnion₂.mp hz with ⟨x, hx, p, hp, rfl⟩
      rw [Metric.mem_ball, dist_zero_right]
      have hxR : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using (hfin.mem_toFinset.mp hx).2
      linarith [norm_add_le x p, hP0_lt p hp]
    have hvol_le : volume (⋃ x ∈ hfin.toFinset, (x + ·) '' P0) ≤ volume (Metric.ball (0 : Euc d) (R + D_B)) :=
      measure_mono hsub_ball
    have hdisjF : (hfin.toFinset : Set (Euc d)).PairwiseDisjoint fun x => (x + ·) '' P0 :=
      fun x hx y hy hxy => hdisj_all x (hfin.mem_toFinset.mp hx).1 y (hfin.mem_toFinset.mp hy).1 hxy
    rw [measure_biUnion_finset hdisjF (fun x _ => hmeas_tr x)] at hvol_le
    simp_rw [hvol_tr, Finset.sum_const, nsmul_eq_mul] at hvol_le
    have hto := ENNReal.toReal_mono measure_ball_lt_top.ne hvol_le
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal hdet_pos.le,
      ← Set.ncard_eq_toFinset_card _ hfin, volume_ball_euc (0 : Euc d) (by linarith : 0 < R + D_B)] at hto
    rw [volume_ball_euc (0 : Euc d) hR_pos]
    have hden_pos : 0 < (volume (Metric.ball (0 : Euc d) 1)).toReal * R ^ d := mul_pos hV₁_pos (pow_pos hR_pos d)
    rw [div_le_iff₀ hden_pos]
    have hpow_rew : (1 + D_B / R) ^ d * R ^ d = (R + D_B) ^ d := by
      rw [← mul_pow]; congr 1; field_simp [hR_pos.ne']
    have h1 : |B.det|⁻¹ * (1 + D_B / R) ^ d * ((volume (Metric.ball (0 : Euc d) 1)).toReal * R ^ d) =
        |B.det|⁻¹ * ((volume (Metric.ball (0 : Euc d) 1)).toReal * (R + D_B) ^ d) := by
      rw [← hpow_rew]; ring
    rw [h1]
    have h2 := mul_le_mul_of_nonneg_left hto (inv_nonneg.mpr hdet_pos.le)
    have hcancel : |B.det|⁻¹ * (((Lat ∩ Metric.closedBall (0 : Euc d) R).ncard : ℝ) * |B.det|) =
        ((Lat ∩ Metric.closedBall (0 : Euc d) R).ncard : ℝ) := by field_simp [hdet_pos.ne']
    linarith

end SphericalCrystallization

