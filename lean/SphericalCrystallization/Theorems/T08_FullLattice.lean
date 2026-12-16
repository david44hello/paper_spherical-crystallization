-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SphericalCrystallization.Theorems.T08_LatticeRigidity

@[expose] public section

namespace SphericalCrystallization

open scoped BigOperators Topology ENNReal Matrix Classical
open MeasureTheory Filter

/-! ### Part 2: Zero missing holes (`cloudSupp ω = u₀ + L.pointSet` `P`-a.s., Lemma 6.3(3)) -/

private lemma extCont_radialBump_nonneg {d : ℕ} (r₁ r₂ : ℝ) (y : SpherePt d) :
    0 ≤ extCont (radialBump r₁ r₂) y := by
  unfold extCont
  split_ifs
  · exact le_rfl
  · exact radialBump_nonneg _ _ _

private lemma extCont_radialBump_le_one {d : ℕ} (r₁ r₂ : ℝ) (y : SpherePt d) :
    extCont (radialBump r₁ r₂) y ≤ 1 := by
  unfold extCont
  split_ifs
  · exact zero_le_one
  · exact radialBump_le_one _ _ _

private lemma extCont_shiftedBump_nonneg {d : ℕ} (r₁ r₂ : ℝ) (w : Euc d) (y : SpherePt d) :
    0 ≤ extCont (shiftedBump r₁ r₂ w) y := by
  unfold extCont
  split_ifs
  · exact le_rfl
  · exact radialBump_nonneg _ _ _

private lemma ul_point_zero {d : ℕ} (L : UnitLattice d) : L.point 0 = 0 := by
  ext i
  change (L.basis.mulVec fun j => ((0 : ℤ) : ℝ)) i = 0
  simp [Matrix.mulVec, dotProduct]

private lemma ul_point_add {d : ℕ} (L : UnitLattice d) (n₁ n₂ : Fin d → ℤ) :
    L.point (n₁ + n₂) = L.point n₁ + L.point n₂ := by
  ext i
  change (L.basis.mulVec fun j => ((n₁ j + n₂ j : ℤ) : ℝ)) i =
    (L.basis.mulVec fun j => (n₁ j : ℝ)) i + (L.basis.mulVec fun j => (n₂ j : ℝ)) i
  simp only [Matrix.mulVec, dotProduct, Int.cast_add, mul_add, Finset.sum_add_distrib]

private lemma ul_point_sub {d : ℕ} (L : UnitLattice d) (n₁ n₂ : Fin d → ℤ) :
    L.point (n₁ - n₂) = L.point n₁ - L.point n₂ := by
  ext i
  change (L.basis.mulVec fun j => ((n₁ j - n₂ j : ℤ) : ℝ)) i =
    (L.basis.mulVec fun j => (n₁ j : ℝ)) i - (L.basis.mulVec fun j => (n₂ j : ℝ)) i
  simp only [Matrix.mulVec, dotProduct, Int.cast_sub, mul_sub, Finset.sum_sub_distrib]

/-- Full unimodular even-integral lattice predicate (`cloudSupp ω = u₀ + L.pointSet`). -/
def HasFullLattice {d : ℕ} (Λ : UnitLattice d) (ω : Cfg d) : Prop :=
  IsShellCloud Λ ω ∧
  ∃ (u₀ : Euc d) (L : UnitLattice d),
    u₀ ∈ cloudSupp ω ∧
    cloudSupp ω = { x : Euc d | ∃ n : Fin d → ℤ, x = u₀ + L.point n } ∧
    (∀ n : Fin d → ℤ, ∃ k : ℤ, ‖evenScale d • L.point n‖ ^ 2 = 2 * (k : ℝ))

/-- Isometric shifted magic lattice predicate (`cloudSupp ω = u₀ + O Λ`). -/
def IsIsometricLatticeCloud {d : ℕ} (Λ : UnitLattice d) (ω : Cfg d) : Prop :=
  IsShellCloud Λ ω ∧
  ∃ (u₀ : Euc d) (O : Euc d ≃ₗᵢ[ℝ] Euc d),
    cloudSupp ω = { x : Euc d | ∃ n : Fin d → ℤ, x = u₀ + O (Λ.point n) }

/-- If `S ⊆ u₀ + L` generates `L` as an additive subgroup and `S ≠ u₀ + L`, then there is a
parallelogram hole `x, y, z ∈ S` with `x + y - z ∉ S`. -/
lemma exists_parallelogram_hole_of_ne_hull {d : ℕ} {S : Set (Euc d)} {u₀ : Euc d}
    {L : UnitLattice d} (hu₀ : u₀ ∈ S)
    (hsub : ∀ u ∈ S, ∃ n : Fin d → ℤ, u = u₀ + L.point n)
    (hgen : ∀ n : Fin d → ℤ, L.point n ∈ AddSubgroup.closure { v : Euc d | ∃ u ∈ S, v = u - u₀ })
    (hne : S ≠ { x : Euc d | ∃ n : Fin d → ℤ, x = u₀ + L.point n }) :
    ∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, x + y - z ∉ S := by
  by_contra hclosed
  push Not at hclosed
  let H : AddSubgroup (Euc d) :=
    { carrier := { v : Euc d | u₀ + v ∈ S }
      zero_mem' := by simpa using hu₀
      add_mem' := by
        intro a b ha hb
        have h := hclosed (u₀ + a) ha (u₀ + b) hb u₀ hu₀
        simpa [add_assoc, add_sub_cancel_left, add_comm] using
          (show u₀ + (a + b) = (u₀ + a) + (u₀ + b) - u₀ by abel) ▸ h
      neg_mem' := by
        intro a ha
        have h := hclosed u₀ hu₀ u₀ hu₀ (u₀ + a) ha
        simpa using (show u₀ + (-a) = u₀ + u₀ - (u₀ + a) by abel) ▸ h }
  have hS_sub : { v : Euc d | ∃ u ∈ S, v = u - u₀ } ⊆ (H : Set (Euc d)) := by
    rintro v ⟨u, hu, rfl⟩
    show u₀ + (u - u₀) ∈ S
    simpa [add_sub_cancel] using hu
  have hcl_le : AddSubgroup.closure { v : Euc d | ∃ u ∈ S, v = u - u₀ } ≤ H :=
    (AddSubgroup.closure_le H).mpr hS_sub
  apply hne
  ext x
  constructor
  · exact hsub x
  · rintro ⟨n, rfl⟩
    exact hcl_le (hgen n)

/-- Every nonzero point of an even-integral scaled lattice `evenScale d • L` has norm at least
`√2 / evenScale d`. -/
lemma even_integral_min_dist {d : ℕ} (L : UnitLattice d)
    (heven : ∀ n : Fin d → ℤ, ∃ k : ℤ, ‖evenScale d • L.point n‖ ^ 2 = 2 * (k : ℝ))
    {n : Fin d → ℤ} (hn : n ≠ 0) :
    Real.sqrt 2 / evenScale d ≤ ‖L.point n‖ := by
  have hα_pos : 0 < evenScale d := by unfold evenScale; split_ifs <;> positivity
  have hpt_ne : L.point n ≠ 0 := by
    intro h0
    apply hn
    funext i
    have hdet : L.basis.det ≠ 0 := fun hd0 => by
      have := L.det_abs_one; rw [hd0, abs_zero] at this; norm_num at this
    have hmul : L.basis.mulVec (fun j => (n j : ℝ)) = 0 := by
      have := congr_arg (EuclideanSpace.equiv (Fin d) ℝ) h0
      simpa [UnitLattice.point] using this
    have hinv := congr_arg L.basis⁻¹.mulVec hmul
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet),
      Matrix.one_mulVec, Matrix.mulVec_zero] at hinv
    have hi : (n i : ℝ) = 0 := congr_fun hinv i
    exact_mod_cast hi
  rcases heven n with ⟨k, hk⟩
  have hpos : 0 < ‖evenScale d • L.point n‖ ^ 2 := by
    have hne0 : evenScale d • L.point n ≠ 0 := smul_ne_zero hα_pos.ne' hpt_ne
    exact sq_pos_of_pos (norm_pos_iff.mpr hne0)
  have hk_ge : (1 : ℤ) ≤ k := by
    have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
    have hk_int : (0 : ℤ) < k := by exact_mod_cast hk_pos
    omega
  have h2le : (2 : ℝ) ≤ ‖evenScale d • L.point n‖ ^ 2 := by
    have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge
    linarith
  rw [norm_smul, Real.norm_of_nonneg hα_pos.le, mul_pow] at h2le
  have hsq : (Real.sqrt 2 / evenScale d) ^ 2 ≤ ‖L.point n‖ ^ 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num), div_le_iff₀ (sq_pos_of_pos hα_pos)]
    linarith
  have hnn : 0 ≤ Real.sqrt 2 / evenScale d := by positivity
  nlinarith [norm_nonneg (L.point n)]

/-- Explicit shifted parallelogram-hole detector `hDet η a b c v ω ∈ [0, 1]`. -/
noncomputable def hDet {d : ℕ} (η : ℝ) (a b c v : Euc d) (ω : Cfg d) : ℝ :=
  min 1 (∑' k : ℕ, extCont (shiftedBump η (2 * η) (v + a)) (ω k)) *
  min 1 (∑' k : ℕ, extCont (shiftedBump η (2 * η) (v + b)) (ω k)) *
  min 1 (∑' k : ℕ, extCont (shiftedBump η (2 * η) (v + c)) (ω k)) *
  max 0 (1 - ∑' k : ℕ, extCont (shiftedBump (6 * η) (7 * η) (v + a + b - c)) (ω k))

/-- Continuous finite-truncation `hDetK K η a b c v ω ∈ [0, 1]` on `Cfg d`. -/
noncomputable def hDetK {d : ℕ} (K : ℕ) (η : ℝ) (a b c v : Euc d) (ω : Cfg d) : ℝ :=
  min 1 (∑ k ∈ Finset.range K, extCont (shiftedBump η (2 * η) (v + a)) (ω k)) *
  min 1 (∑ k ∈ Finset.range K, extCont (shiftedBump η (2 * η) (v + b)) (ω k)) *
  min 1 (∑ k ∈ Finset.range K, extCont (shiftedBump η (2 * η) (v + c)) (ω k)) *
  max 0 (1 - ∑ k ∈ Finset.range K, extCont (shiftedBump (6 * η) (7 * η) (v + a + b - c)) (ω k))

lemma hDetK_continuous {d : ℕ} (K : ℕ) {η : ℝ} (hη : 0 < η) (a b c v : Euc d) :
    Continuous (hDetK K η a b c v) := by
  have hc1 : Continuous (fun ω : Cfg d =>
      ∑ k ∈ Finset.range K, extCont (shiftedBump η (2 * η) (v + a)) (ω k)) :=
    continuous_finsetSum _ fun k _ =>
      (continuous_extCont_shiftedBump (by linarith) (v + a)).comp (continuous_apply k)
  have hc2 : Continuous (fun ω : Cfg d =>
      ∑ k ∈ Finset.range K, extCont (shiftedBump η (2 * η) (v + b)) (ω k)) :=
    continuous_finsetSum _ fun k _ =>
      (continuous_extCont_shiftedBump (by linarith) (v + b)).comp (continuous_apply k)
  have hc3 : Continuous (fun ω : Cfg d =>
      ∑ k ∈ Finset.range K, extCont (shiftedBump η (2 * η) (v + c)) (ω k)) :=
    continuous_finsetSum _ fun k _ =>
      (continuous_extCont_shiftedBump (by linarith) (v + c)).comp (continuous_apply k)
  have hc4 : Continuous (fun ω : Cfg d =>
      ∑ k ∈ Finset.range K, extCont (shiftedBump (6 * η) (7 * η) (v + a + b - c)) (ω k)) :=
    continuous_finsetSum _ fun k _ =>
      (continuous_extCont_shiftedBump (by linarith) (v + a + b - c)).comp (continuous_apply k)
  unfold hDetK
  exact (((continuous_const.min hc1).mul (continuous_const.min hc2)).mul
    (continuous_const.min hc3)).mul (continuous_const.max (continuous_const.sub hc4))

lemma hDetK_bounds {d : ℕ} (K : ℕ) (η : ℝ) (a b c v : Euc d) (ω : Cfg d) :
    0 ≤ hDetK K η a b c v ω ∧ hDetK K η a b c v ω ≤ 1 := by
  have hnn : ∀ r₁ r₂ w, 0 ≤ ∑ k ∈ Finset.range K, extCont (shiftedBump r₁ r₂ w) (ω k) := fun r₁ r₂ w =>
    Finset.sum_nonneg fun k _ => extCont_shiftedBump_nonneg r₁ r₂ w (ω k)
  have h1_nn : 0 ≤ min 1 (∑ k ∈ Finset.range K, extCont (shiftedBump η (2 * η) (v + a)) (ω k)) :=
    le_min zero_le_one (hnn _ _ _)
  have h2_nn : 0 ≤ min 1 (∑ k ∈ Finset.range K, extCont (shiftedBump η (2 * η) (v + b)) (ω k)) :=
    le_min zero_le_one (hnn _ _ _)
  have h3_nn : 0 ≤ min 1 (∑ k ∈ Finset.range K, extCont (shiftedBump η (2 * η) (v + c)) (ω k)) :=
    le_min zero_le_one (hnn _ _ _)
  have h4_nn : 0 ≤ max 0 (1 - ∑ k ∈ Finset.range K, extCont (shiftedBump (6 * η) (7 * η) (v + a + b - c)) (ω k)) :=
    le_max_left _ _
  have h4_le : max 0 (1 - ∑ k ∈ Finset.range K, extCont (shiftedBump (6 * η) (7 * η) (v + a + b - c)) (ω k)) ≤ 1 :=
    max_le zero_le_one (by linarith [hnn (6 * η) (7 * η) (v + a + b - c)])
  unfold hDetK
  refine ⟨by positivity, ?_⟩
  have hm12 : min 1 (∑ k ∈ Finset.range K, extCont (shiftedBump η (2 * η) (v + a)) (ω k)) *
      min 1 (∑ k ∈ Finset.range K, extCont (shiftedBump η (2 * η) (v + b)) (ω k)) ≤ 1 := by
    calc _ ≤ 1 * 1 := mul_le_mul (min_le_left _ _) (min_le_left _ _) h2_nn zero_le_one
      _ = 1 := one_mul 1
  have hm123 : min 1 (∑ k ∈ Finset.range K, extCont (shiftedBump η (2 * η) (v + a)) (ω k)) *
      min 1 (∑ k ∈ Finset.range K, extCont (shiftedBump η (2 * η) (v + b)) (ω k)) *
      min 1 (∑ k ∈ Finset.range K, extCont (shiftedBump η (2 * η) (v + c)) (ω k)) ≤ 1 := by
    calc _ ≤ 1 * 1 := mul_le_mul hm12 (min_le_left _ _) h3_nn zero_le_one
      _ = 1 := one_mul 1
  calc _ ≤ 1 * 1 := mul_le_mul hm123 h4_le h4_nn zero_le_one
    _ = 1 := one_mul 1

lemma hDet_bounds {d : ℕ} (η : ℝ) (a b c v : Euc d) (ω : Cfg d) :
    0 ≤ hDet η a b c v ω ∧ hDet η a b c v ω ≤ 1 := by
  have hnn : ∀ r₁ r₂ w, 0 ≤ ∑' k : ℕ, extCont (shiftedBump r₁ r₂ w) (ω k) := fun r₁ r₂ w =>
    tsum_nonneg fun k => extCont_shiftedBump_nonneg r₁ r₂ w (ω k)
  have h1_nn : 0 ≤ min 1 (∑' k : ℕ, extCont (shiftedBump η (2 * η) (v + a)) (ω k)) :=
    le_min zero_le_one (hnn _ _ _)
  have h2_nn : 0 ≤ min 1 (∑' k : ℕ, extCont (shiftedBump η (2 * η) (v + b)) (ω k)) :=
    le_min zero_le_one (hnn _ _ _)
  have h3_nn : 0 ≤ min 1 (∑' k : ℕ, extCont (shiftedBump η (2 * η) (v + c)) (ω k)) :=
    le_min zero_le_one (hnn _ _ _)
  have h4_nn : 0 ≤ max 0 (1 - ∑' k : ℕ, extCont (shiftedBump (6 * η) (7 * η) (v + a + b - c)) (ω k)) :=
    le_max_left _ _
  have h4_le : max 0 (1 - ∑' k : ℕ, extCont (shiftedBump (6 * η) (7 * η) (v + a + b - c)) (ω k)) ≤ 1 :=
    max_le zero_le_one (by linarith [hnn (6 * η) (7 * η) (v + a + b - c)])
  unfold hDet
  refine ⟨by positivity, ?_⟩
  have hm12 : min 1 (∑' k : ℕ, extCont (shiftedBump η (2 * η) (v + a)) (ω k)) *
      min 1 (∑' k : ℕ, extCont (shiftedBump η (2 * η) (v + b)) (ω k)) ≤ 1 := by
    calc _ ≤ 1 * 1 := mul_le_mul (min_le_left _ _) (min_le_left _ _) h2_nn zero_le_one
      _ = 1 := one_mul 1
  have hm123 : min 1 (∑' k : ℕ, extCont (shiftedBump η (2 * η) (v + a)) (ω k)) *
      min 1 (∑' k : ℕ, extCont (shiftedBump η (2 * η) (v + b)) (ω k)) *
      min 1 (∑' k : ℕ, extCont (shiftedBump η (2 * η) (v + c)) (ω k)) ≤ 1 := by
    calc _ ≤ 1 * 1 := mul_le_mul hm12 (min_le_left _ _) h3_nn zero_le_one
      _ = 1 := one_mul 1
  calc _ ≤ 1 * 1 := mul_le_mul hm123 h4_le h4_nn zero_le_one
    _ = 1 := one_mul 1

/-- Support radius `detRadius` covering all four shifted bumps in `hDet η a b c v`. -/
noncomputable def detRadius {d : ℕ} (η : ℝ) (a b c v : Euc d) : ℝ :=
  max (‖v + a‖) (max (‖v + b‖) (max (‖v + c‖) (‖v + a + b - c‖))) + 7 * η + 1

lemma locallyFinite_sortVec {d N : ℕ} (v : Fin N → SpherePt d) : LocallyFinite (sortVec v) := by
  intro R
  refine ⟨N, ?_⟩
  have hnp : sortVec v N = northPole d := by unfold sortVec; simp
  rw [hnp, sphereLast_northPole]
  exact radThresh_lt_one (R : ℝ)

lemma hDetK_eq_hDet_of_tail_northPole {d N : ℕ} {η : ℝ} {a b c v : Euc d} {ω : Cfg d}
    (htail : ∀ k : ℕ, N ≤ k → ω k = northPole d) :
    hDetK N η a b c v ω = hDet η a b c v ω := by
  have hts : ∀ r₁ r₂ w,
      (∑ k ∈ Finset.range N, extCont (shiftedBump r₁ r₂ w) (ω k)) =
      ∑' k : ℕ, extCont (shiftedBump r₁ r₂ w) (ω k) := fun r₁ r₂ w => by
    symm; refine tsum_eq_sum fun k hk => ?_
    rw [Finset.mem_range, not_lt] at hk
    rw [htail k hk, extCont_northPole]
  unfold hDetK hDet
  rw [hts _ _ _, hts _ _ _, hts _ _ _, hts _ _ _]

lemma cloudMeasure_ae_tail_northPole {d m N : ℕ} (M : HomogeneousManifold d m) (X : Config M.carrier N) :
    ∀ᵐ ω ∂(cloudMeasure M X : Measure (Cfg d)), ∀ k : ℕ, N ≤ k → ω k = northPole d := by
  have : IsProbabilityMeasure M.probMeasure := probMeasure_isProbabilityMeasure M
  have hset : MeasurableSet { ω : Cfg d | ∀ k : ℕ, N ≤ k → ω k = northPole d } := by
    have : { ω : Cfg d | ∀ k : ℕ, N ≤ k → ω k = northPole d } =
        ⋂ (k : { k : ℕ // N ≤ k }), { ω : Cfg d | ω k.1 = northPole d } := by ext ω; simp
    rw [this]
    exact MeasurableSet.iInter fun k => (isClosed_eq (continuous_apply k.1) continuous_const).measurableSet
  have hprob1 : ((cloudMeasure M X : Measure (Cfg d))
      { ω : Cfg d | ∀ k : ℕ, N ≤ k → ω k = northPole d }) = 1 := by
    change Measure.map (localCloud M X.1) M.probMeasure _ = 1
    rw [Measure.map_apply (measurable_localCloud M X) hset]
    have huniv : localCloud M X.1 ⁻¹' { ω : Cfg d | ∀ k : ℕ, N ≤ k → ω k = northPole d } = Set.univ := by
      ext z; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      intro k hk; unfold localCloud sortVec; simp [not_lt.mpr hk]
    rw [huniv, measure_univ]
  rw [ae_iff]
  have hcompl : { a : Cfg d | ¬∀ k : ℕ, N ≤ k → a k = northPole d } =
      { ω : Cfg d | ∀ k : ℕ, N ≤ k → ω k = northPole d }ᶜ := rfl
  rw [hcompl]
  exact (prob_compl_eq_zero_iff hset).mpr hprob1

lemma hDetK_eq_hDet_eventually {d : ℕ} {η : ℝ} (hη : 0 < η) {a b c v : Euc d}
    {ω : Cfg d} (hord : IsNormOrdered ω) (hfin : LocallyFinite ω) :
    ∃ K₀ : ℕ, ∀ K : ℕ, K₀ ≤ K → hDetK K η a b c v ω = hDet η a b c v ω := by
  let L := detRadius η a b c v
  have hzero_of_gt : ∀ w : Euc d, ∀ r₁ r₂ : ℝ, r₁ < r₂ → ‖w‖ + r₂ ≤ L →
      ∀ u : Euc d, L ≤ ‖u‖ → shiftedBump r₁ r₂ w u = 0 := by
    intro w r₁ r₂ hr hw u hu
    apply radialBump_eq_zero hr
    have h1 : ‖u‖ - ‖w‖ ≤ ‖u - w‖ := by
      have := norm_add_le (u - w) w; rw [sub_add_cancel] at this; linarith
    linarith
  rcases hfin (Nat.ceil L) with ⟨K₀, hK₀⟩
  refine ⟨K₀, fun K hK => ?_⟩
  have htsum : ∀ w : Euc d, ∀ r₁ r₂ : ℝ, r₁ < r₂ → ‖w‖ + r₂ ≤ L →
      (∑ k ∈ Finset.range K, extCont (shiftedBump r₁ r₂ w) (ω k)) =
      ∑' k : ℕ, extCont (shiftedBump r₁ r₂ w) (ω k) := fun w r₁ r₂ hr hw => by
    symm
    refine tsum_eq_sum fun k hk => ?_
    rw [Finset.mem_range, not_lt] at hk
    by_cases hnp : ω k = northPole d
    · rw [hnp, extCont_northPole]
    · unfold extCont; simp only [hnp, ↓reduceIte]
      apply hzero_of_gt w r₁ r₂ hr hw
      by_contra hlt; push Not at hlt
      have h1 : radThresh (Nat.ceil L : ℝ) < sphereLast (ω k) :=
        lt_of_lt_of_le hK₀ (hord K₀ k (le_trans hK hk))
      have h2 : sphereLast (ω k) ≤ radThresh (Nat.ceil L : ℝ) :=
        (sphereLast_le_radThresh_iff (Nat.cast_nonneg _)).mpr ⟨hnp, hlt.le.trans (Nat.le_ceil L)⟩
      exact not_lt_of_ge h2 h1
  have ha_le : ‖v + a‖ + 2 * η ≤ L := by
    unfold L detRadius; linarith [le_max_left ‖v + a‖ (max ‖v + b‖ (max ‖v + c‖ ‖v + a + b - c‖))]
  have hb_le : ‖v + b‖ + 2 * η ≤ L := by
    unfold L detRadius
    have := le_trans (le_max_left ‖v + b‖ (max ‖v + c‖ ‖v + a + b - c‖))
      (le_max_right ‖v + a‖ _)
    linarith
  have hc_le : ‖v + c‖ + 2 * η ≤ L := by
    unfold L detRadius
    have := le_trans (le_max_left ‖v + c‖ ‖v + a + b - c‖)
      (le_trans (le_max_right ‖v + b‖ _) (le_max_right ‖v + a‖ _))
    linarith
  have hd_le : ‖v + a + b - c‖ + 7 * η ≤ L := by
    unfold L detRadius
    have := le_trans (le_max_right ‖v + c‖ ‖v + a + b - c‖)
      (le_trans (le_max_right ‖v + b‖ _) (le_max_right ‖v + a‖ _))
    linarith
  unfold hDetK hDet
  rw [htsum (v + a) η (2 * η) (by linarith) ha_le,
    htsum (v + b) η (2 * η) (by linarith) hb_le,
    htsum (v + c) η (2 * η) (by linarith) hc_le,
    htsum (v + a + b - c) (6 * η) (7 * η) (by linarith) hd_le]

lemma hDetK_eq_hDet_of_count_lt {d : ℕ} {K : ℕ} {η : ℝ} (hη : 0 < η) {a b c v : Euc d}
    {ω : Cfg d} (hord : IsNormOrdered ω) (hfin : LocallyFinite ω)
    (hcnt : ∑' k : ℕ, extCont (radialBump (detRadius η a b c v) (detRadius η a b c v + 1)) (ω k) < (K : ℝ)) :
    hDetK K η a b c v ω = hDet η a b c v ω := by
  let L := detRadius η a b c v
  have hL_pos : 0 < L := by
    unfold L detRadius
    have : 0 ≤ max ‖v + a‖ (max ‖v + b‖ (max ‖v + c‖ ‖v + a + b - c‖)) :=
      le_trans (norm_nonneg _) (le_max_left _ _)
    linarith
  rcases hfin (Nat.ceil (L + 1)) with ⟨K₁, hK₁⟩
  have hsum : Summable (fun j : ℕ => extCont (radialBump L (L + 1)) (ω j)) := by
    refine summable_of_ne_finset_zero (s := Finset.range K₁) fun j hj => ?_
    rw [Finset.mem_range, not_lt] at hj
    by_cases hnp : ω j = northPole d
    · rw [hnp, extCont_northPole]
    · unfold extCont; simp only [hnp, ↓reduceIte]
      apply radialBump_eq_zero (by linarith)
      by_contra hlt; push Not at hlt
      have h1 : radThresh (Nat.ceil (L + 1) : ℝ) < sphereLast (ω j) :=
        lt_of_lt_of_le hK₁ (hord K₁ j hj)
      have h2 : sphereLast (ω j) ≤ radThresh (Nat.ceil (L + 1) : ℝ) :=
        (sphereLast_le_radThresh_iff (Nat.cast_nonneg _)).mpr ⟨hnp, hlt.le.trans (Nat.le_ceil _)⟩
      exact not_lt_of_ge h2 h1
  have htail : ∀ k : ℕ, K ≤ k → ω k ≠ northPole d → L < ‖stereoInv (ω k)‖ := by
    intro k hk hnp
    by_contra hle; push Not at hle
    have hle_j : ∀ j < K + 1, ω j ≠ northPole d ∧ ‖stereoInv (ω j)‖ ≤ L := fun j hj => by
      have hj_le : j ≤ k := by omega
      have hsl : sphereLast (ω j) ≤ sphereLast (ω k) := hord j k hj_le
      have hk_th : sphereLast (ω k) ≤ radThresh L :=
        (sphereLast_le_radThresh_iff hL_pos.le).mpr ⟨hnp, hle⟩
      exact (sphereLast_le_radThresh_iff hL_pos.le).mp (hsl.trans hk_th)
    have hsum_ge : ((K + 1 : ℕ) : ℝ) ≤
        ∑' j : ℕ, extCont (radialBump L (L + 1)) (ω j) := by
      calc ((K + 1 : ℕ) : ℝ) = ∑ _j ∈ Finset.range (K + 1), (1 : ℝ) := by simp
        _ = ∑ j ∈ Finset.range (K + 1), extCont (radialBump L (L + 1)) (ω j) := by
            refine Finset.sum_congr rfl fun j hj => ?_
            rcases hle_j j (Finset.mem_range.mp hj) with ⟨hnp_j, hnorm_j⟩
            unfold extCont; simp only [hnp_j, ↓reduceIte]
            exact (radialBump_eq_one (by linarith) hnorm_j).symm
        _ ≤ ∑' j : ℕ, extCont (radialBump L (L + 1)) (ω j) :=
            hsum.sum_le_tsum (Finset.range (K + 1)) fun j _ =>
              extCont_radialBump_nonneg L (L + 1) (ω j)
    push_cast at hsum_ge; linarith
  have htsum : ∀ w : Euc d, ∀ r₁ r₂ : ℝ, r₁ < r₂ → ‖w‖ + r₂ ≤ L →
      (∑ k ∈ Finset.range K, extCont (shiftedBump r₁ r₂ w) (ω k)) =
      ∑' k : ℕ, extCont (shiftedBump r₁ r₂ w) (ω k) := fun w r₁ r₂ hr hw => by
    symm
    refine tsum_eq_sum fun k hk => ?_
    rw [Finset.mem_range, not_lt] at hk
    by_cases hnp : ω k = northPole d
    · rw [hnp, extCont_northPole]
    · unfold extCont; simp only [hnp, ↓reduceIte]
      apply radialBump_eq_zero hr
      have hgt := htail k hk hnp
      have h1 : ‖stereoInv (ω k)‖ - ‖w‖ ≤ ‖stereoInv (ω k) - w‖ := by
        have := norm_add_le (stereoInv (ω k) - w) w; rw [sub_add_cancel] at this; linarith
      linarith
  have ha_le : ‖v + a‖ + 2 * η ≤ L := by
    unfold L detRadius; linarith [le_max_left ‖v + a‖ (max ‖v + b‖ (max ‖v + c‖ ‖v + a + b - c‖))]
  have hb_le : ‖v + b‖ + 2 * η ≤ L := by
    unfold L detRadius
    have := le_trans (le_max_left ‖v + b‖ (max ‖v + c‖ ‖v + a + b - c‖))
      (le_max_right ‖v + a‖ _)
    linarith
  have hc_le : ‖v + c‖ + 2 * η ≤ L := by
    unfold L detRadius
    have := le_trans (le_max_left ‖v + c‖ ‖v + a + b - c‖)
      (le_trans (le_max_right ‖v + b‖ _) (le_max_right ‖v + a‖ _))
    linarith
  have hd_le : ‖v + a + b - c‖ + 7 * η ≤ L := by
    unfold L detRadius
    have := le_trans (le_max_right ‖v + c‖ ‖v + a + b - c‖)
      (le_trans (le_max_right ‖v + b‖ _) (le_max_right ‖v + a‖ _))
    linarith
  unfold hDetK hDet
  rw [htsum (v + a) η (2 * η) (by linarith) ha_le,
    htsum (v + b) η (2 * η) (by linarith) hb_le,
    htsum (v + c) η (2 * η) (by linarith) hc_le,
    htsum (v + a + b - c) (6 * η) (7 * η) (by linarith) hd_le]

/-- Measurability and integrability of `hDet η a b c v` under any probability measure `P`
supported on norm-ordered locally finite clouds. -/
lemma hDet_integrable_and_tendstoK {d : ℕ} {η : ℝ} (hη : 0 < η) (a b c v : Euc d)
    (P : ProbabilityMeasure (Cfg d))
    (hord : ∀ᵐ ω ∂(P : Measure (Cfg d)), IsNormOrdered ω)
    (hfin : ∀ᵐ ω ∂(P : Measure (Cfg d)), LocallyFinite ω) :
    Integrable (hDet η a b c v) (P : Measure (Cfg d)) ∧
    Tendsto (fun K : ℕ => ∫ ω, hDetK K η a b c v ω ∂(P : Measure (Cfg d))) atTop
      (nhds (∫ ω, hDet η a b c v ω ∂(P : Measure (Cfg d)))) := by
  have hpt : ∀ᵐ ω ∂(P : Measure (Cfg d)),
      Tendsto (fun K : ℕ => hDetK K η a b c v ω) atTop (nhds (hDet η a b c v ω)) := by
    filter_upwards [hord, hfin] with ω ho hf
    obtain ⟨K₀, hK₀⟩ := hDetK_eq_hDet_eventually hη ho hf
    exact tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨K₀, fun K hK => (hK₀ K hK).symm⟩)
  have hmK : ∀ K : ℕ, AEStronglyMeasurable (hDetK K η a b c v) (P : Measure (Cfg d)) := fun K =>
    (hDetK_continuous K hη a b c v).aestronglyMeasurable
  have hm : AEStronglyMeasurable (hDet η a b c v) (P : Measure (Cfg d)) :=
    aestronglyMeasurable_of_tendsto_ae atTop hmK hpt
  have hint : Integrable (hDet η a b c v) (P : Measure (Cfg d)) :=
    (integrable_const (1 : ℝ)).mono' hm (Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hDet_bounds η a b c v ω).1]
      exact (hDet_bounds η a b c v ω).2)
  refine ⟨hint, ?_⟩
  exact tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) hmK (integrable_const 1)
    (fun K => Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hDetK_bounds K η a b c v ω).1]
      exact (hDetK_bounds K η a b c v ω).2) hpt

/-- Weak-limit convergence of `∫ hDet η a b c v ∂(cloudMeasure M (X (φ j))) → ∫ hDet η a b c v ∂P`. -/
lemma hDet_tendsto_integral {d m : ℕ} (Λ : UnitLattice d) (M : HomogeneousManifold d m)
    (hd : 2 ≤ d) (X : ∀ N : ℕ, Config M.carrier N)
    (hsat1 : Tendsto (fun N : ℕ => gaussH M.vol d (X N).1 1) atTop (nhds (Λ.thetaSeries 1)))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {P : ProbabilityMeasure (Cfg d)}
    (htend : Tendsto (fun j => cloudMeasure M (X (φ j))) atTop (nhds P))
    {η : ℝ} (hη : 0 < η) (a b c v : Euc d) :
    Tendsto (fun j : ℕ => ∫ ω, hDet η a b c v ω ∂(cloudMeasure M (X (φ j)) : Measure (Cfg d)))
      atTop (nhds (∫ ω, hDet η a b c v ω ∂(P : Measure (Cfg d)))) := by
  have hord_P := weak_limit_isNormOrdered M X htend
  have hfin_P := weak_limit_locally_finite Λ M hd X hsat1 hφ htend
  obtain ⟨_hint_P, hK_P⟩ := hDet_integrable_and_tendstoK hη a b c v P hord_P hfin_P
  let L := detRadius η a b c v
  have hL_pos : 0 < L := by
    unfold L detRadius
    have : 0 ≤ max ‖v + a‖ (max ‖v + b‖ (max ‖v + c‖ ‖v + a + b - c‖)) :=
      le_trans (norm_nonneg _) (le_max_left _ _)
    linarith
  have hSL_tend : Tendsto (fun j : ℕ =>
      ∫ ω, (∑' k : ℕ, extCont (radialBump L (L + 1)) (ω k))
        ∂(cloudMeasure M (X (φ j)) : Measure (Cfg d)))
      atTop (nhds (∫ u : Euc d, radialBump L (L + 1) u ∂volume)) :=
    (tendsto_radial_linear_stat M X (radialBump L (L + 1)) (radialBump_continuous _ _)
      (radialBump_hasCompactSupport (by linarith)) (radialBump_radial _ _)).comp hφ.tendsto_atTop
  let I_L : ℝ := (∫ u : Euc d, radialBump L (L + 1) u ∂volume) + 1
  have hIL_pos : 0 < I_L := by
    have hnn : 0 ≤ ∫ u : Euc d, radialBump L (L + 1) u ∂volume :=
      integral_nonneg fun u => radialBump_nonneg _ _ _
    dsimp [I_L]; linarith
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.mp hK_P (ε / 3) (by linarith)
  let K : ℕ := max K₁ (Nat.ceil (3 * I_L / ε) + 1)
  have hK_ge1 : K₁ ≤ K := le_max_left _ _
  have hK_pos : (0 : ℝ) < (K : ℝ) := by
    have : 1 ≤ K := le_trans (Nat.le_add_left 1 _) (le_max_right _ _)
    exact_mod_cast this
  have hIL_over_K : I_L / (K : ℝ) < ε / 3 := by
    rw [div_lt_iff₀ hK_pos]
    have h1 : 3 * I_L / ε < (K : ℝ) := by
      have hc : Nat.ceil (3 * I_L / ε) < K :=
        lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)
      exact lt_of_le_of_lt (Nat.le_ceil _) (Nat.cast_lt.mpr hc)
    have h2 := (div_lt_iff₀ hε).mp h1
    linarith
  have hKP_err : |∫ ω, hDetK K η a b c v ω ∂(P : Measure (Cfg d)) -
      ∫ ω, hDet η a b c v ω ∂(P : Measure (Cfg d))| < ε / 3 := by
    simpa [Real.dist_eq] using hK₁ K hK_ge1
  have hlim_K := tendsto_integral_of_continuous htend (hDetK_continuous K hη a b c v)
  obtain ⟨J₁, hJ₁⟩ := Metric.tendsto_atTop.mp hlim_K (ε / 3) (by linarith)
  obtain ⟨J₂, hJ₂⟩ := eventually_atTop.mp
    (hSL_tend.eventually (gt_mem_nhds (by dsimp [I_L]; linarith :
      (∫ u : Euc d, radialBump L (L + 1) u ∂volume) < I_L)))
  refine ⟨max J₁ J₂, fun j hj => ?_⟩
  have hj1 : J₁ ≤ j := le_trans (le_max_left _ _) hj
  have hj2 : J₂ ≤ j := le_trans (le_max_right _ _) hj
  have hKj_err : |∫ ω, hDetK K η a b c v ω ∂(cloudMeasure M (X (φ j)) : Measure (Cfg d)) -
      ∫ ω, hDetK K η a b c v ω ∂(P : Measure (Cfg d))| < ε / 3 := by
    simpa [Real.dist_eq] using hJ₁ j hj1
  -- Markov bound `|∫ hDet - ∫ hDetK K| ≤ I_L / K` on `cloudMeasure M (X (φ j))`
  let μj : Measure (Cfg d) := (cloudMeasure M (X (φ j)) : Measure (Cfg d))
  have htail_j := cloudMeasure_ae_tail_northPole M (X (φ j))
  have hord_j : ∀ᵐ ω ∂μj, IsNormOrdered ω := by
    have hprob := cloudMeasure_isNormOrdered M (X (φ j))
    rw [ae_iff]
    exact (prob_compl_eq_zero_iff (isClosed_isNormOrdered d).measurableSet).mpr hprob
  have hint_hDet : Integrable (hDet η a b c v) μj := by
    have hint_N : Integrable (hDetK (φ j) η a b c v) μj :=
      (hDetK_continuous (φ j) hη a b c v).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    refine hint_N.congr ?_
    filter_upwards [htail_j] with ω hω
    exact hDetK_eq_hDet_of_tail_northPole hω
  have hint_hDetK : Integrable (hDetK K η a b c v) μj :=
    (hDetK_continuous K hη a b c v).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_SL : Integrable (fun ω : Cfg d => ∑' k : ℕ, extCont (radialBump L (L + 1)) (ω k)) μj := by
    have hcontN : Continuous (fun ω : Cfg d => ∑ k ∈ Finset.range (φ j), extCont (radialBump L (L + 1)) (ω k)) :=
      continuous_finsetSum _ fun k _ =>
        (continuous_extCont (radialBump_continuous _ _) ⟨L + 1, by linarith, fun u hu => radialBump_eq_zero (by linarith) hu⟩).comp
          (continuous_apply k)
    refine (hcontN.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).congr ?_
    filter_upwards [htail_j] with ω hω
    symm; refine tsum_eq_sum fun k hk => ?_
    rw [Finset.mem_range, not_lt] at hk; rw [hω k hk, extCont_northPole]
  have hdiff_le : |∫ ω, hDet η a b c v ω ∂μj - ∫ ω, hDetK K η a b c v ω ∂μj| ≤ I_L / (K : ℝ) := by
    rw [← integral_sub hint_hDet hint_hDetK]
    calc |∫ ω, (hDet η a b c v ω - hDetK K η a b c v ω) ∂μj|
        ≤ ∫ ω, |hDet η a b c v ω - hDetK K η a b c v ω| ∂μj := abs_integral_le_integral_abs
      _ ≤ ∫ ω, ((∑' k : ℕ, extCont (radialBump L (L + 1)) (ω k)) / (K : ℝ)) ∂μj := by
          refine integral_mono_ae (hint_hDet.sub hint_hDetK).abs (hint_SL.div_const _) ?_
          filter_upwards [hord_j, htail_j] with ω ho ht
          have hfin_ω : LocallyFinite ω := fun R => ⟨φ j, by rw [ht (φ j) le_rfl, sphereLast_northPole]; exact radThresh_lt_one _⟩
          by_cases hlt : ∑' k : ℕ, extCont (radialBump L (L + 1)) (ω k) < (K : ℝ)
          · rw [hDetK_eq_hDet_of_count_lt hη ho hfin_ω hlt, sub_self, abs_zero]
            exact div_nonneg (tsum_nonneg fun k => extCont_radialBump_nonneg L (L + 1) (ω k)) hK_pos.le
          · push Not at hlt
            have h1 : |hDet η a b c v ω - hDetK K η a b c v ω| ≤ 1 := by
              have hb1 := hDet_bounds η a b c v ω
              have hb2 := hDetK_bounds K η a b c v ω
              rw [abs_le]; constructor <;> linarith
            exact h1.trans ((one_le_div hK_pos).mpr hlt)
      _ = (∫ ω, (∑' k : ℕ, extCont (radialBump L (L + 1)) (ω k)) ∂μj) / (K : ℝ) := integral_div _ _
      _ ≤ I_L / (K : ℝ) := div_le_div_of_nonneg_right (hJ₂ j hj2).le hK_pos.le
  rw [Real.dist_eq]
  change |∫ ω, hDet η a b c v ω ∂μj - ∫ ω, hDet η a b c v ω ∂(P : Measure (Cfg d))| < ε
  have hKj_err' : |∫ ω, hDetK K η a b c v ω ∂μj -
      ∫ ω, hDetK K η a b c v ω ∂(P : Measure (Cfg d))| < ε / 3 := hKj_err
  have htri : |∫ ω, hDet η a b c v ω ∂μj - ∫ ω, hDet η a b c v ω ∂(P : Measure (Cfg d))| ≤
      |∫ ω, hDet η a b c v ω ∂μj - ∫ ω, hDetK K η a b c v ω ∂μj| +
      |∫ ω, hDetK K η a b c v ω ∂μj - ∫ ω, hDetK K η a b c v ω ∂(P : Measure (Cfg d))| +
      |∫ ω, hDetK K η a b c v ω ∂(P : Measure (Cfg d)) - ∫ ω, hDet η a b c v ω ∂(P : Measure (Cfg d))| := by
    have h1 := abs_add_le (∫ ω, hDet η a b c v ω ∂μj - ∫ ω, hDetK K η a b c v ω ∂μj)
      (∫ ω, hDetK K η a b c v ω ∂μj - ∫ ω, hDet η a b c v ω ∂(P : Measure (Cfg d)))
    rw [sub_add_sub_cancel] at h1
    have h2 := abs_add_le (∫ ω, hDetK K η a b c v ω ∂μj - ∫ ω, hDetK K η a b c v ω ∂(P : Measure (Cfg d)))
      (∫ ω, hDetK K η a b c v ω ∂(P : Measure (Cfg d)) - ∫ ω, hDet η a b c v ω ∂(P : Measure (Cfg d)))
    rw [sub_add_sub_cancel] at h2
    linarith
  linarith [htri, hdiff_le, hIL_over_K, hKj_err', hKP_err]

/-- Product of 4 numbers in `[0, 1]` is `1`-Lipschitz in each coordinate. -/
private lemma prod4_lip {a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ : ℝ}
    (ha1 : 0 ≤ a₁ ∧ a₁ ≤ 1) (ha2 : 0 ≤ a₂ ∧ a₂ ≤ 1)
    (hb1 : 0 ≤ b₁ ∧ b₁ ≤ 1) (hb2 : 0 ≤ b₂ ∧ b₂ ≤ 1)
    (hc1 : 0 ≤ c₁ ∧ c₁ ≤ 1) (hc2 : 0 ≤ c₂ ∧ c₂ ≤ 1)
    (hd1 : 0 ≤ d₁ ∧ d₁ ≤ 1) (hd2 : 0 ≤ d₂ ∧ d₂ ≤ 1) :
    |a₁ * b₁ * c₁ * d₁ - a₂ * b₂ * c₂ * d₂| ≤
      |a₁ - a₂| + |b₁ - b₂| + |c₁ - c₂| + |d₁ - d₂| := by
  have hstep : ∀ x₁ x₂ y₁ y₂ : ℝ, 0 ≤ x₁ → x₁ ≤ 1 → 0 ≤ x₂ → x₂ ≤ 1 →
      0 ≤ y₁ → y₁ ≤ 1 → 0 ≤ y₂ → y₂ ≤ 1 → |x₁ * y₁ - x₂ * y₂| ≤ |x₁ - x₂| + |y₁ - y₂| := by
    intro x₁ x₂ y₁ y₂ hx10 hx11 hx20 hx21 hy10 hy11 hy20 hy21
    have heq : x₁ * y₁ - x₂ * y₂ = (x₁ - x₂) * y₁ + x₂ * (y₁ - y₂) := by ring
    rw [heq]
    calc |(x₁ - x₂) * y₁ + x₂ * (y₁ - y₂)|
        ≤ |(x₁ - x₂) * y₁| + |x₂ * (y₁ - y₂)| := abs_add_le _ _
      _ = |x₁ - x₂| * |y₁| + |x₂| * |y₁ - y₂| := by rw [abs_mul, abs_mul]
      _ ≤ |x₁ - x₂| * 1 + 1 * |y₁ - y₂| := by
          gcongr
          · rw [abs_of_nonneg hy10]; exact hy11
          · rw [abs_of_nonneg hx20]; exact hx21
      _ = |x₁ - x₂| + |y₁ - y₂| := by ring
  have hab1 : 0 ≤ a₁ * b₁ ∧ a₁ * b₁ ≤ 1 := ⟨mul_nonneg ha1.1 hb1.1, by nlinarith⟩
  have hab2 : 0 ≤ a₂ * b₂ ∧ a₂ * b₂ ≤ 1 := ⟨mul_nonneg ha2.1 hb2.1, by nlinarith⟩
  have habc1 : 0 ≤ a₁ * b₁ * c₁ ∧ a₁ * b₁ * c₁ ≤ 1 := ⟨mul_nonneg hab1.1 hc1.1, by nlinarith⟩
  have habc2 : 0 ≤ a₂ * b₂ * c₂ ∧ a₂ * b₂ * c₂ ≤ 1 := ⟨mul_nonneg hab2.1 hc2.1, by nlinarith⟩
  have h1 := hstep (a₁ * b₁ * c₁) (a₂ * b₂ * c₂) d₁ d₂ habc1.1 habc1.2 habc2.1 habc2.2 hd1.1 hd1.2 hd2.1 hd2.2
  have h2 := hstep (a₁ * b₁) (a₂ * b₂) c₁ c₂ hab1.1 hab1.2 hab2.1 hab2.2 hc1.1 hc1.2 hc2.1 hc2.2
  have h3 := hstep a₁ a₂ b₁ b₂ ha1.1 ha1.2 ha2.1 ha2.2 hb1.1 hb1.2 hb2.1 hb2.2
  linarith

private lemma min_one_lip (x y : ℝ) : |min 1 x - min 1 y| ≤ |x - y| := by
  rcases le_total 1 x with hx | hx <;> rcases le_total 1 y with hy | hy
  · rw [min_eq_left hx, min_eq_left hy, sub_self, abs_zero]; exact abs_nonneg _
  · rw [min_eq_left hx, min_eq_right hy, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
  · rw [min_eq_right hx, min_eq_left hy, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
  · rw [min_eq_right hx, min_eq_right hy]

private lemma max_zero_sub_lip (x y : ℝ) : |max 0 (1 - x) - max 0 (1 - y)| ≤ |x - y| := by
  have h : |max (0 : ℝ) (1 - x) - max 0 (1 - y)| ≤ |(1 - x) - (1 - y)| := by
    rcases le_total 0 (1 - x) with hx | hx <;> rcases le_total 0 (1 - y) with hy | hy
    · rw [max_eq_right hx, max_eq_right hy]
    · rw [max_eq_right hx, max_eq_left hy, sub_zero, abs_of_nonneg hx, abs_of_nonneg (by linarith)]; linarith
    · rw [max_eq_left hx, max_eq_right hy, zero_sub, abs_neg, abs_of_nonneg hy, abs_of_nonpos (by linarith)]; linarith
    · rw [max_eq_left hx, max_eq_left hy, sub_self, abs_zero]; exact abs_nonneg _
  refine h.trans ?_
  rw [show (1 - x) - (1 - y) = -(x - y) by ring, abs_neg]

/-- Exact shift invariance of `∫ hDet η a b c v ∂P` via `M.normal_coord_shift_invariance`. -/
lemma shift_invariance_hDet {d m : ℕ} (Λ : UnitLattice d) (M : HomogeneousManifold d m)
    (hd : 2 ≤ d) (X : ∀ N : ℕ, Config M.carrier N)
    (hsat1 : Tendsto (fun N : ℕ => gaussH M.vol d (X N).1 1) atTop (nhds (Λ.thetaSeries 1)))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {P : ProbabilityMeasure (Cfg d)}
    (htend : Tendsto (fun j => cloudMeasure M (X (φ j))) atTop (nhds P))
    {η : ℝ} (hη : 0 < η) (a b c v : Euc d) :
    (∫ ω, hDet η a b c v ω ∂(P : Measure (Cfg d))) =
      ∫ ω, hDet η a b c 0 ω ∂(P : Measure (Cfg d)) := by
  have : IsProbabilityMeasure M.probMeasure := probMeasure_isProbabilityMeasure M
  have : IsFiniteMeasure M.volMeasure := M.isFiniteMeasure
  have hlim_v := hDet_tendsto_integral Λ M hd X hsat1 hφ htend hη a b c v
  have hlim_0 := hDet_tendsto_integral Λ M hd X hsat1 hφ htend hη a b c 0
  suffices hdiff : Tendsto (fun j : ℕ =>
      (∫ ω, hDet η a b c v ω ∂(cloudMeasure M (X (φ j)) : Measure (Cfg d))) -
      (∫ ω, hDet η a b c 0 ω ∂(cloudMeasure M (X (φ j)) : Measure (Cfg d)))) atTop (nhds 0) by
    have hsub := hlim_v.sub hlim_0
    have h0 := tendsto_nhds_unique hsub hdiff
    linarith
  -- Choose shift-invariance radius `L₁` covering both `v`-window and `0`-window
  let L0 : ℝ := detRadius η a b c 0
  let Lv : ℝ := detRadius η a b c v
  let L₁ : ℝ := L0 + Lv + ‖v‖ + 4
  have hL0_pos : 0 < L0 := by
    unfold L0 detRadius
    have : 0 ≤ max ‖(0 : Euc d) + a‖ (max ‖0 + b‖ (max ‖0 + c‖ ‖0 + a + b - c‖)) :=
      le_trans (norm_nonneg _) (le_max_left _ _)
    linarith
  have hLv_pos : 0 < Lv := by
    unfold Lv detRadius
    have : 0 ≤ max ‖v + a‖ (max ‖v + b‖ (max ‖v + c‖ ‖v + a + b - c‖)) :=
      le_trans (norm_nonneg _) (le_max_left _ _)
    linarith
  have hL₁_pos : 0 < L₁ := by dsimp [L₁]; linarith [norm_nonneg v]
  obtain ⟨C, N₀, hC_pos, hshift⟩ := M.normal_coord_shift_invariance v L₁ hL₁_pos
  -- Expected particle count in `B(0, L₁)` along `φ j`
  have hSL₁_tend : Tendsto (fun j : ℕ =>
      ∫ ω, (∑' k : ℕ, extCont (radialBump L₁ (L₁ + 1)) (ω k))
        ∂(cloudMeasure M (X (φ j)) : Measure (Cfg d)))
      atTop (nhds (∫ u : Euc d, radialBump L₁ (L₁ + 1) u ∂volume)) :=
    (tendsto_radial_linear_stat M X (radialBump L₁ (L₁ + 1)) (radialBump_continuous _ _)
      (radialBump_hasCompactSupport (by linarith)) (radialBump_radial _ _)).comp hφ.tendsto_atTop
  let I₁ : ℝ := (∫ u : Euc d, radialBump L₁ (L₁ + 1) u ∂volume) + 1
  have hI₁_pos : 0 < I₁ := by
    have hnn : 0 ≤ ∫ u : Euc d, radialBump L₁ (L₁ + 1) u ∂volume :=
      integral_nonneg fun u => radialBump_nonneg _ _ _
    dsimp [I₁]; linarith
  -- Microscale `R (φ j) → ∞`
  have hR_top : Tendsto (fun j : ℕ => microScale M.vol d (φ j)) atTop atTop := by
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    have h1 : Tendsto (fun N : ℕ => ((N : ℝ) / M.vol) ^ ((1 : ℝ) / (d : ℝ))) atTop atTop :=
      (tendsto_rpow_atTop (by positivity : (0 : ℝ) < 1 / (d : ℝ))).comp
        (tendsto_natCast_atTop_atTop.atTop_div_const M.vol_pos)
    exact h1.comp hφ.tendsto_atTop
  rw [Metric.tendsto_atTop]
  intro ε hε
  let K_cap : ℝ := max 1 (4 * I₁ / ε + 1)
  have hK_pos : 0 < K_cap := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hI₁_K : I₁ / K_cap < ε / 4 := by
    rw [div_lt_iff₀ hK_pos]
    have h1 : 4 * I₁ / ε < K_cap := by
      have : 4 * I₁ / ε + 1 ≤ K_cap := le_max_right _ _
      linarith
    have h2 := (div_lt_iff₀ hε).mp h1
    linarith
  -- Choose `R_min` large enough that `C / R` terms are tiny
  let R_min : ℝ := max 1 (max (2 * C) (max ((L₁ + ‖v‖ + 4) / M.injRadius + 1)
    (max (8 * C / (M.vol * ε) + 1) (16 * K_cap * C / (η * ε) + 1))))
  obtain ⟨J₁, hJ₁⟩ := eventually_atTop.mp (hφ.tendsto_atTop.eventually_ge_atTop (max 2 N₀))
  obtain ⟨J₂, hJ₂⟩ := eventually_atTop.mp (hR_top.eventually_ge_atTop R_min)
  obtain ⟨J₃, hJ₃⟩ := eventually_atTop.mp
    (hSL₁_tend.eventually (gt_mem_nhds (by dsimp [I₁]; linarith :
      (∫ u : Euc d, radialBump L₁ (L₁ + 1) u ∂volume) < I₁)))
  refine ⟨max J₁ (max J₂ J₃), fun j hj => ?_⟩
  have hj1 : J₁ ≤ j := le_trans (le_max_left _ _) hj
  have hj2 : J₂ ≤ j := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hj)
  have hj3 : J₃ ≤ j := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hj)
  set N : ℕ := φ j
  have hN_ge : N₀ ≤ N := le_trans (le_max_right _ _) (hJ₁ j hj1)
  set R : ℝ := microScale M.vol d N
  have hR_ge : R_min ≤ R := hJ₂ j hj2
  have hR_pos : 0 < R := lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) hR_ge
  have hC_over_R_lt1 : C / R < 1 := by
    have h1 : 2 * C ≤ R := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hR_ge)
    rw [div_lt_one hR_pos]; linarith
  have hL_inj : (L₁ + ‖v‖ + 4) / R < M.injRadius := by
    have h1 : (L₁ + ‖v‖ + 4) / M.injRadius < R := by
      have := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hR_ge))
      linarith
    rw [div_lt_iff₀ hR_pos]
    have := (div_lt_iff₀ M.injRadius_pos).mp h1
    linarith
  have hbad_small : (C / R) / M.vol < ε / 4 := by
    have h1 : 8 * C / (M.vol * ε) < R := by
      have := le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hR_ge)))
      linarith
    rw [div_lt_iff₀ M.vol_pos, div_lt_iff₀ hR_pos]
    have := (div_lt_iff₀ (mul_pos M.vol_pos hε)).mp h1
    nlinarith
  have hlip_small : 4 * K_cap * C / (η * R) < ε / 4 := by
    have h1 : 16 * K_cap * C / (η * ε) < R := by
      have := le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hR_ge)))
      linarith
    rw [div_lt_iff₀ (mul_pos hη hR_pos)]
    have := (div_lt_iff₀ (mul_pos hη hε)).mp h1
    nlinarith
  obtain ⟨T, bad, hT_meas, hbad_meas, hbad_vol, hT_mem, hT_int, hT_shift⟩ := hshift N hN_ge
  -- Rewrite the two `cloudMeasure` integrals as `probMeasure` integrals of `g_v z` and `g_0 z`
  let gv : Euc m → ℝ := fun z => hDet η a b c v (localCloud M (X N).1 z)
  let g0 : Euc m → ℝ := fun z => hDet η a b c 0 (localCloud M (X N).1 z)
  have hgv_eqK : ∀ z, gv z = hDetK N η a b c v (localCloud M (X N).1 z) := fun z =>
    (hDetK_eq_hDet_of_tail_northPole fun k hk => by unfold localCloud sortVec; simp [not_lt.mpr hk]).symm
  have hg0_eqK : ∀ z, g0 z = hDetK N η a b c 0 (localCloud M (X N).1 z) := fun z =>
    (hDetK_eq_hDet_of_tail_northPole fun k hk => by unfold localCloud sortVec; simp [not_lt.mpr hk]).symm
  have hgv_meas : Measurable gv := by
    have : gv = fun z => hDetK N η a b c v (localCloud M (X N).1 z) := funext hgv_eqK
    rw [this]; exact (hDetK_continuous N hη a b c v).measurable.comp (measurable_localCloud M (X N))
  have hg0_meas : Measurable g0 := by
    have : g0 = fun z => hDetK N η a b c 0 (localCloud M (X N).1 z) := funext hg0_eqK
    rw [this]; exact (hDetK_continuous N hη a b c 0).measurable.comp (measurable_localCloud M (X N))
  have h_int_v : (∫ ω, hDet η a b c v ω ∂(cloudMeasure M (X N) : Measure (Cfg d))) =
      ∫ z, gv z ∂M.probMeasure := by
    have h1 : (∫ ω, hDet η a b c v ω ∂(cloudMeasure M (X N) : Measure (Cfg d))) =
        ∫ ω, hDetK N η a b c v ω ∂(cloudMeasure M (X N) : Measure (Cfg d)) :=
      integral_congr_ae ((cloudMeasure_ae_tail_northPole M (X N)).mono fun ω hω =>
        (hDetK_eq_hDet_of_tail_northPole hω).symm)
    rw [h1]
    change (∫ ω, hDetK N η a b c v ω ∂Measure.map (localCloud M (X N).1) M.probMeasure) = _
    rw [integral_map (measurable_localCloud M (X N)).aemeasurable
      (hDetK_continuous N hη a b c v).aestronglyMeasurable]
    exact integral_congr_ae (Eventually.of_forall fun z => (hgv_eqK z).symm)
  have h_int_0 : (∫ ω, hDet η a b c 0 ω ∂(cloudMeasure M (X N) : Measure (Cfg d))) =
      ∫ z, g0 z ∂M.probMeasure := by
    have h1 : (∫ ω, hDet η a b c 0 ω ∂(cloudMeasure M (X N) : Measure (Cfg d))) =
        ∫ ω, hDetK N η a b c 0 ω ∂(cloudMeasure M (X N) : Measure (Cfg d)) :=
      integral_congr_ae ((cloudMeasure_ae_tail_northPole M (X N)).mono fun ω hω =>
        (hDetK_eq_hDet_of_tail_northPole hω).symm)
    rw [h1]
    change (∫ ω, hDetK N η a b c 0 ω ∂Measure.map (localCloud M (X N).1) M.probMeasure) = _
    rw [integral_map (measurable_localCloud M (X N)).aemeasurable
      (hDetK_continuous N hη a b c 0).aestronglyMeasurable]
    exact integral_congr_ae (Eventually.of_forall fun z => (hg0_eqK z).symm)
  -- Helper: `∫ z, f z ∂M.probMeasure = (1 / M.vol) * ∫ z, f z ∂M.volMeasure`
  have hprob_int : ∀ f : Euc m → ℝ, (∫ z, f z ∂M.probMeasure) = M.vol⁻¹ * ∫ z, f z ∂M.volMeasure := fun f => by
    unfold HomogeneousManifold.probMeasure
    rw [integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofReal M.vol_pos.le, smul_eq_mul]
  -- Measure-preservation error: `|∫ g0 (T z) ∂σ_M - ∫ g0 z ∂σ_M| ≤ (C / R) / M.vol`
  have hT_err : |(∫ z, g0 (T z) ∂M.probMeasure) - ∫ z, g0 z ∂M.probMeasure| ≤ (C / R) / M.vol := by
    rw [hprob_int (fun z => g0 (T z)), hprob_int g0, ← mul_sub, abs_mul,
      abs_of_pos (inv_pos.mpr M.vol_pos)]
    have hb := hT_int g0 hg0_meas 1 zero_le_one fun z _ => by
      rw [abs_of_nonneg (hDet_bounds η a b c 0 _).1]; exact (hDet_bounds η a b c 0 _).2
    rw [mul_one] at hb
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left hb (inv_pos.mpr M.vol_pos).le
  -- Pointwise comparison `|gv z - g0 (T z)|` for `z ∈ M.carrier \ bad`
  let cntL₁ : Euc m → ℝ := fun z =>
    ∑ i : Fin N, extCont (radialBump L₁ (L₁ + 1)) (rawPt M (X N).1 N z i)
  have hcnt_eq : ∀ z, cntL₁ z =
      ∑' k : ℕ, extCont (radialBump L₁ (L₁ + 1)) (localCloud M (X N).1 z k) := fun z =>
    (sortVec_tsum_eq _ (extCont_northPole _)).symm
  have hcnt_int : (∫ z, cntL₁ z ∂M.probMeasure) < I₁ := by
    have h1 : (∫ ω, (∑' k : ℕ, extCont (radialBump L₁ (L₁ + 1)) (ω k))
        ∂(cloudMeasure M (X N) : Measure (Cfg d))) = ∫ z, cntL₁ z ∂M.probMeasure := by
      have hcontN : Continuous (fun ω : Cfg d => ∑ k ∈ Finset.range N, extCont (radialBump L₁ (L₁ + 1)) (ω k)) :=
        continuous_finsetSum _ fun k _ =>
          (continuous_extCont (radialBump_continuous _ _) ⟨L₁ + 1, by linarith, fun u hu => radialBump_eq_zero (by linarith) hu⟩).comp
            (continuous_apply k)
      have hae : (∫ ω, (∑' k : ℕ, extCont (radialBump L₁ (L₁ + 1)) (ω k))
          ∂(cloudMeasure M (X N) : Measure (Cfg d))) =
          ∫ ω, (∑ k ∈ Finset.range N, extCont (radialBump L₁ (L₁ + 1)) (ω k))
            ∂(cloudMeasure M (X N) : Measure (Cfg d)) :=
        integral_congr_ae ((cloudMeasure_ae_tail_northPole M (X N)).mono fun ω hω =>
          tsum_eq_sum fun k hk => by rw [Finset.mem_range, not_lt] at hk; rw [hω k hk, extCont_northPole])
      rw [hae]
      change (∫ ω, _ ∂Measure.map (localCloud M (X N).1) M.probMeasure) = _
      rw [integral_map (measurable_localCloud M (X N)).aemeasurable hcontN.aestronglyMeasurable]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      rw [hcnt_eq z]
      symm; exact tsum_eq_sum fun k hk => by
        rw [Finset.mem_range, not_lt] at hk; unfold localCloud sortVec; simp [not_lt.mpr hk, extCont_northPole]
    rw [← h1]; exact hJ₃ j hj3
  have hpt_good : ∀ z ∈ M.carrier \ bad, cntL₁ z < K_cap →
      |gv z - g0 (T z)| ≤ 4 * K_cap * C / (η * R) := by
    intro z hz hcnt_lt
    have hz_car : z ∈ M.carrier := hz.1
    have hTz_car : T z ∈ M.carrier := hT_mem z hz
    -- Distance `geodDist (T z) z ≤ (‖v‖ + C / R) / R` from applying `hT_shift` to `x := z`
    have hTz_z : M.geodDist (T z) z ≠ ⊤ ∧ (M.geodDist (T z) z).toReal < M.injRadius ∧
        R * (M.geodDist (T z) z).toReal ≤ ‖v‖ + C / R := by
      have hself_ne : M.geodDist z z ≠ ⊤ := by rw [M.geodDist_self z hz_car]; exact ENNReal.zero_ne_top
      have hself_lt : (M.geodDist z z).toReal < M.injRadius := by
        rw [M.geodDist_self z hz_car, ENNReal.toReal_zero]; exact M.injRadius_pos
      have hself_n : ‖R • M.invExp z z‖ ≤ L₁ := by
        rw [M.invExp_self z hz_car, smul_zero, norm_zero]; exact hL₁_pos.le
      obtain ⟨hne, hlt, herr⟩ := hT_shift z hz z hz_car hself_ne hself_lt hself_n
      refine ⟨hne, hlt, ?_⟩
      rw [M.invExp_self z hz_car, smul_zero, zero_sub] at herr
      have hnorm_eq : R * (M.geodDist (T z) z).toReal = ‖R • M.invExp (T z) z‖ := by
        rw [norm_smul, Real.norm_of_nonneg hR_pos.le,
          M.invExp_norm (T z) hTz_car z hz_car hne hlt.le]
      rw [hnorm_eq]
      have h1 := norm_add_le (R • M.invExp (T z) z - -v) (-v)
      rw [sub_add_cancel, norm_neg] at h1
      linarith
    -- For any bump `(w, r₁, r₂)` with `r₂ - r₁ = η`, `‖w‖ + r₂ ≤ L0`, `‖v + w‖ + r₂ ≤ Lv`:
    -- compare the finite sums over `i : Fin N`
    have hsum_diff : ∀ (w : Euc d) (r₁ r₂ : ℝ), r₂ - r₁ = η → ‖w‖ + r₂ ≤ L0 → ‖v + w‖ + r₂ ≤ Lv →
        |(∑' k : ℕ, extCont (shiftedBump r₁ r₂ (v + w)) (localCloud M (X N).1 z k)) -
         (∑' k : ℕ, extCont (shiftedBump r₁ r₂ w) (localCloud M (X N).1 (T z) k))| ≤
          K_cap * C / (η * R) := by
      intro w r₁ r₂ hdiff hw0 hwv
      have hr : r₁ < r₂ := by linarith
      dsimp only [localCloud]
      rw [sortVec_tsum_eq _ (extCont_northPole _), sortVec_tsum_eq _ (extCont_northPole _)]
      rw [← Finset.sum_sub_distrib]
      calc |∑ i : Fin N, (extCont (shiftedBump r₁ r₂ (v + w)) (rawPt M (X N).1 N z i) -
              extCont (shiftedBump r₁ r₂ w) (rawPt M (X N).1 N (T z) i))|
          ≤ ∑ i : Fin N, |extCont (shiftedBump r₁ r₂ (v + w)) (rawPt M (X N).1 N z i) -
              extCont (shiftedBump r₁ r₂ w) (rawPt M (X N).1 N (T z) i)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin N, (C / (η * R)) * extCont (radialBump L₁ (L₁ + 1)) (rawPt M (X N).1 N z i) := by
            refine Finset.sum_le_sum fun i _ => ?_
            by_cases hin : M.geodDist z ((X N).1 i) ≠ ⊤ ∧
                (M.geodDist z ((X N).1 i)).toReal < M.injRadius ∧
                ‖R • M.invExp z ((X N).1 i)‖ ≤ L₁
            · obtain ⟨hne_z, hlt_z, hnorm_z⟩ := hin
              obtain ⟨hne_T, hlt_T, hshift_i⟩ := hT_shift z hz ((X N).1 i) ((X N).2.1 i) hne_z hlt_z hnorm_z
              have hraw_z : rawPt M (X N).1 N z i = stereo (R • M.invExp z ((X N).1 i)) := by
                unfold rawPt; exact ite_eq_left_iff.mpr fun h => absurd ⟨hne_z, hlt_z⟩ h
              have hraw_T : rawPt M (X N).1 N (T z) i = stereo (R • M.invExp (T z) ((X N).1 i)) := by
                unfold rawPt; exact ite_eq_left_iff.mpr fun h => absurd ⟨hne_T, hlt_T⟩ h
              rw [hraw_z, hraw_T, extCont_stereo, extCont_stereo, extCont_stereo,
                radialBump_eq_one (by linarith) hnorm_z, mul_one]
              have hlip := radialBump_lip hr
                (R • M.invExp z ((X N).1 i) - (v + w)) (R • M.invExp (T z) ((X N).1 i) - w)
              rw [hdiff] at hlip
              have hvec : (R • M.invExp z ((X N).1 i) - (v + w)) - (R • M.invExp (T z) ((X N).1 i) - w) =
                  -(R • M.invExp (T z) ((X N).1 i) - (R • M.invExp z ((X N).1 i) - v)) := by abel
              rw [hvec, norm_neg] at hlip
              calc |shiftedBump r₁ r₂ (v + w) (R • M.invExp z ((X N).1 i)) -
                    shiftedBump r₁ r₂ w (R • M.invExp (T z) ((X N).1 i))|
                  ≤ ‖R • M.invExp (T z) ((X N).1 i) - (R • M.invExp z ((X N).1 i) - v)‖ / η := hlip
                _ ≤ (C / R) / η := div_le_div_of_nonneg_right hshift_i hη.le
                _ = C / (η * R) := by rw [div_div, mul_comm]
            · -- Outside `L₁`: BOTH shifted bumps vanish!
              have hz0 : extCont (shiftedBump r₁ r₂ (v + w)) (rawPt M (X N).1 N z i) = 0 := by
                unfold rawPt
                split_ifs with h
                · rw [extCont_stereo]
                  have hgt : L₁ < ‖R • M.invExp z ((X N).1 i)‖ := by
                    by_contra hle; push Not at hle; exact hin ⟨h.1, h.2, hle⟩
                  apply radialBump_eq_zero hr
                  have h1 := norm_add_le (R • M.invExp z ((X N).1 i) - (v + w)) (v + w)
                  rw [sub_add_cancel] at h1
                  dsimp [L₁] at hgt; linarith [norm_nonneg v]
                · exact extCont_northPole _
              have hT0 : extCont (shiftedBump r₁ r₂ w) (rawPt M (X N).1 N (T z) i) = 0 := by
                unfold rawPt
                split_ifs with h
                · rw [extCont_stereo]
                  apply radialBump_eq_zero hr
                  by_contra hlt; push Not at hlt
                  -- Triangle inequality shows `i` would have been inside `L₁` around `z`, contradicting `hin`!
                  have hnorm_T : R * (M.geodDist (T z) ((X N).1 i)).toReal < ‖w‖ + r₂ := by
                    rw [show R * (M.geodDist (T z) ((X N).1 i)).toReal =
                        ‖R • M.invExp (T z) ((X N).1 i)‖ by
                      rw [norm_smul, Real.norm_of_nonneg hR_pos.le,
                        M.invExp_norm (T z) hTz_car ((X N).1 i) ((X N).2.1 i) h.1 h.2.le]]
                    have h1 := norm_add_le (R • M.invExp (T z) ((X N).1 i) - w) w
                    rw [sub_add_cancel] at h1; linarith
                  have htri := M.geodDist_triangle z hz_car (T z) hTz_car ((X N).1 i) ((X N).2.1 i)
                  rw [M.geodDist_symm z hz_car (T z) hTz_car] at htri
                  have hne_z : M.geodDist z ((X N).1 i) ≠ ⊤ :=
                    ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hTz_z.1, h.1⟩) htri
                  have hto_z : (M.geodDist z ((X N).1 i)).toReal ≤
                      (M.geodDist (T z) z).toReal + (M.geodDist (T z) ((X N).1 i)).toReal := by
                    have := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hTz_z.1, h.1⟩) htri
                    rwa [ENNReal.toReal_add hTz_z.1 h.1] at this
                  have hRgd_z : R * (M.geodDist z ((X N).1 i)).toReal ≤ L₁ := by
                    have hmul := mul_le_mul_of_nonneg_left hto_z hR_pos.le
                    rw [mul_add] at hmul
                    dsimp [L₁]; linarith [hTz_z.2.2]
                  have hlt_z : (M.geodDist z ((X N).1 i)).toReal < M.injRadius := by
                    have hdiv : (M.geodDist z ((X N).1 i)).toReal ≤ L₁ / R :=
                      (le_div_iff₀ hR_pos).mpr (by linarith)
                    have hL_le : L₁ / R ≤ (L₁ + ‖v‖ + 4) / R :=
                      div_le_div_of_nonneg_right (by linarith [norm_nonneg v]) hR_pos.le
                    linarith
                  have hinv_z : ‖R • M.invExp z ((X N).1 i)‖ ≤ L₁ := by
                    rw [norm_smul, Real.norm_of_nonneg hR_pos.le,
                      M.invExp_norm z hz_car ((X N).1 i) ((X N).2.1 i) hne_z hlt_z.le]
                    exact hRgd_z
                  exact hin ⟨hne_z, hlt_z, hinv_z⟩
                · exact extCont_northPole _
              rw [hz0, hT0, sub_self, abs_zero]
              exact mul_nonneg (by positivity) (extCont_radialBump_nonneg L₁ (L₁ + 1) _)
        _ = (C / (η * R)) * cntL₁ z := by rw [← Finset.mul_sum]
        _ ≤ (C / (η * R)) * K_cap := mul_le_mul_of_nonneg_left hcnt_lt.le (by positivity)
        _ = K_cap * C / (η * R) := by ring
    -- Apply `prod4_lip` to the 4 factors of `gv z` and `g0 (T z)`!
    have h1 := (min_one_lip _ _).trans (hsum_diff a η (2 * η) (by ring)
      (by unfold L0 detRadius; simp only [zero_add]; linarith [le_max_left ‖a‖ (max ‖b‖ (max ‖c‖ ‖a + b - c‖))])
      (by unfold Lv detRadius; linarith [le_max_left ‖v + a‖ (max ‖v + b‖ (max ‖v + c‖ ‖v + a + b - c‖))]))
    have h2 := (min_one_lip _ _).trans (hsum_diff b η (2 * η) (by ring)
      (by unfold L0 detRadius; simp only [zero_add]
          have := le_trans (le_max_left ‖b‖ (max ‖c‖ ‖a + b - c‖)) (le_max_right ‖a‖ _); linarith)
      (by unfold Lv detRadius
          have := le_trans (le_max_left ‖v + b‖ (max ‖v + c‖ ‖v + a + b - c‖)) (le_max_right ‖v + a‖ _); linarith))
    have h3 := (min_one_lip _ _).trans (hsum_diff c η (2 * η) (by ring)
      (by unfold L0 detRadius; simp only [zero_add]
          have := le_trans (le_max_left ‖c‖ ‖a + b - c‖) (le_trans (le_max_right ‖b‖ _) (le_max_right ‖a‖ _)); linarith)
      (by unfold Lv detRadius
          have := le_trans (le_max_left ‖v + c‖ ‖v + a + b - c‖) (le_trans (le_max_right ‖v + b‖ _) (le_max_right ‖v + a‖ _)); linarith))
    have h4 := (max_zero_sub_lip _ _).trans (hsum_diff (a + b - c) (6 * η) (7 * η) (by ring)
      (by unfold L0 detRadius; simp only [zero_add]
          have := le_trans (le_max_right ‖c‖ ‖a + b - c‖) (le_trans (le_max_right ‖b‖ _) (le_max_right ‖a‖ _)); linarith)
      (by unfold Lv detRadius
          have := le_trans (le_max_right ‖v + c‖ ‖v + a + b - c‖) (le_trans (le_max_right ‖v + b‖ _) (le_max_right ‖v + a‖ _))
          rw [show v + (a + b - c) = v + a + b - c by abel]; linarith))
    have hnn_ts : ∀ r₁ r₂ w (ω : Cfg d), 0 ≤ ∑' k : ℕ, extCont (shiftedBump r₁ r₂ w) (ω k) := fun r₁ r₂ w ω =>
      tsum_nonneg fun k => extCont_shiftedBump_nonneg r₁ r₂ w (ω k)
    have hrew0 : (0 : Euc d) + a = a ∧ (0 : Euc d) + b = b ∧ (0 : Euc d) + c = c ∧
        (0 : Euc d) + a + b - c = a + b - c := by simp
    have hrew4 : v + (a + b - c) = v + a + b - c := by abel
    rw [hrew4] at h4
    dsimp only [gv, g0, hDet]
    rw [hrew0.1, hrew0.2.1, hrew0.2.2.1]
    refine (prod4_lip
      ⟨le_min zero_le_one (hnn_ts _ _ _ _), min_le_left _ _⟩
      ⟨le_min zero_le_one (hnn_ts _ _ _ _), min_le_left _ _⟩
      ⟨le_min zero_le_one (hnn_ts _ _ _ _), min_le_left _ _⟩
      ⟨le_min zero_le_one (hnn_ts _ _ _ _), min_le_left _ _⟩
      ⟨le_min zero_le_one (hnn_ts _ _ _ _), min_le_left _ _⟩
      ⟨le_min zero_le_one (hnn_ts _ _ _ _), min_le_left _ _⟩
      ⟨le_max_left _ _, max_le zero_le_one (by linarith [hnn_ts (6 * η) (7 * η) (v + a + b - c) (localCloud M (X N).1 z)])⟩
      ⟨le_max_left _ _, max_le zero_le_one (by linarith [hnn_ts (6 * η) (7 * η) (a + b - c) (localCloud M (X N).1 (T z))])⟩).trans ?_
    calc _ ≤ K_cap * C / (η * R) + K_cap * C / (η * R) + K_cap * C / (η * R) + K_cap * C / (η * R) :=
          add_le_add (add_le_add (add_le_add h1 h2) h3) h4
      _ = 4 * K_cap * C / (η * R) := by ring
  -- Integrate `|gv z - g0 (T z)|` over `M.probMeasure`
  have hint_gv : Integrable gv M.probMeasure :=
    (integrable_const (1 : ℝ)).mono' hgv_meas.aestronglyMeasurable (Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hDet_bounds η a b c v _).1]; exact (hDet_bounds η a b c v _).2)
  have hint_g0T : Integrable (fun z => g0 (T z)) M.probMeasure :=
    (integrable_const (1 : ℝ)).mono' (hg0_meas.comp hT_meas).aestronglyMeasurable (Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hDet_bounds η a b c 0 _).1]; exact (hDet_bounds η a b c 0 _).2)
  have hint_cnt : Integrable cntL₁ M.probMeasure := by
    refine integrable_finsetSum _ fun i _ => ?_
    have hmeas_i : Measurable (fun z => extCont (radialBump L₁ (L₁ + 1)) (rawPt M (X N).1 N z i)) :=
      (continuous_extCont (radialBump_continuous _ _) ⟨L₁ + 1, by linarith, fun u hu => radialBump_eq_zero (by linarith) hu⟩).measurable.comp
        (measurable_rawPt M (X N) i)
    exact (integrable_const (1 : ℝ)).mono' hmeas_i.aestronglyMeasurable (Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs]
      unfold extCont; split_ifs
      · simp
      · rw [abs_of_nonneg (radialBump_nonneg _ _ _)]; exact radialBump_le_one _ _ _)
  have hint_bad : Integrable (bad.indicator fun _ : Euc m => (1 : ℝ)) M.probMeasure :=
    (integrable_const (1 : ℝ)).indicator hbad_meas
  have hdom_int : Integrable (fun z => 4 * K_cap * C / (η * R) + bad.indicator (fun _ => (1 : ℝ)) z + cntL₁ z / K_cap)
      M.probMeasure := ((integrable_const _).add hint_bad).add (hint_cnt.div_const _)
  have hae_car : ∀ᵐ z ∂M.probMeasure, z ∈ M.carrier := by
    rw [ae_iff]
    unfold HomogeneousManifold.probMeasure
    rw [Measure.smul_apply, smul_eq_mul, show { z | ¬z ∈ M.carrier } = M.carrierᶜ by rfl, M.vol_compl_zero, mul_zero]
  have hmid : |(∫ z, gv z ∂M.probMeasure) - ∫ z, g0 (T z) ∂M.probMeasure| ≤
      4 * K_cap * C / (η * R) + (C / R) / M.vol + I₁ / K_cap := by
    rw [← integral_sub hint_gv hint_g0T]
    calc |∫ z, (gv z - g0 (T z)) ∂M.probMeasure|
        ≤ ∫ z, |gv z - g0 (T z)| ∂M.probMeasure := abs_integral_le_integral_abs
      _ ≤ ∫ z, (4 * K_cap * C / (η * R) + bad.indicator (fun _ => (1 : ℝ)) z + cntL₁ z / K_cap) ∂M.probMeasure := by
          refine integral_mono_ae (hint_gv.sub hint_g0T).abs hdom_int ?_
          filter_upwards [hae_car] with z hz_car
          have hcnt_nn : 0 ≤ cntL₁ z := Finset.sum_nonneg fun i _ =>
            extCont_radialBump_nonneg L₁ (L₁ + 1) _
          have hind_nn : 0 ≤ bad.indicator (fun _ => (1 : ℝ)) z :=
            Set.indicator_nonneg (fun _ _ => zero_le_one) z
          by_cases hbad : z ∈ bad
          · rw [Set.indicator_of_mem hbad]
            have h1 : |gv z - g0 (T z)| ≤ 1 := by
              have hb1 := hDet_bounds η a b c v (localCloud M (X N).1 z)
              have hb2 := hDet_bounds η a b c 0 (localCloud M (X N).1 (T z))
              rw [abs_le]; constructor <;> linarith
            have : 0 ≤ 4 * K_cap * C / (η * R) := by positivity
            have : 0 ≤ cntL₁ z / K_cap := div_nonneg hcnt_nn hK_pos.le
            linarith
          · by_cases hlt : cntL₁ z < K_cap
            · have h1 := hpt_good z ⟨hz_car, hbad⟩ hlt
              have : 0 ≤ cntL₁ z / K_cap := div_nonneg hcnt_nn hK_pos.le
              linarith
            · push Not at hlt
              have h1 : |gv z - g0 (T z)| ≤ 1 := by
                have hb1 := hDet_bounds η a b c v (localCloud M (X N).1 z)
                have hb2 := hDet_bounds η a b c 0 (localCloud M (X N).1 (T z))
                rw [abs_le]; constructor <;> linarith
              have h2 : 1 ≤ cntL₁ z / K_cap := (one_le_div hK_pos).mpr hlt
              have : 0 ≤ 4 * K_cap * C / (η * R) := by positivity
              linarith
      _ = 4 * K_cap * C / (η * R) + (M.probMeasure bad).toReal + (∫ z, cntL₁ z ∂M.probMeasure) / K_cap := by
          have hint12 : Integrable (fun z : Euc m => 4 * K_cap * C / (η * R) + bad.indicator (fun _ => (1 : ℝ)) z) M.probMeasure :=
            (integrable_const (4 * K_cap * C / (η * R))).add hint_bad
          rw [integral_add hint12 (hint_cnt.div_const K_cap),
            integral_add (integrable_const (4 * K_cap * C / (η * R))) hint_bad,
            integral_const, probReal_univ, one_smul,
            integral_indicator hbad_meas, setIntegral_const, smul_eq_mul, mul_one,
            integral_div]
          rfl
      _ ≤ 4 * K_cap * C / (η * R) + (C / R) / M.vol + I₁ / K_cap := by
          have hprob_bad : (M.probMeasure bad).toReal ≤ (C / R) / M.vol := by
            unfold HomogeneousManifold.probMeasure
            rw [Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_inv,
              ENNReal.toReal_ofReal M.vol_pos.le, ← div_eq_inv_mul]
            exact div_le_div_of_nonneg_right hbad_vol M.vol_pos.le
          have hdiv_cnt : (∫ z, cntL₁ z ∂M.probMeasure) / K_cap ≤ I₁ / K_cap :=
            div_le_div_of_nonneg_right hcnt_int.le hK_pos.le
          linarith
  rw [Real.dist_eq, sub_zero, h_int_v, h_int_0]
  have htri := abs_add_le ((∫ z, gv z ∂M.probMeasure) - ∫ z, g0 (T z) ∂M.probMeasure)
    ((∫ z, g0 (T z) ∂M.probMeasure) - ∫ z, g0 z ∂M.probMeasure)
  rw [sub_add_sub_cancel] at htri
  linarith

/-- Rational approximation in `Euc d`: every vector `x : Euc d` is within `η` of some `q : Fin d → ℚ`. -/
private lemma exists_rat_approx {d : ℕ} (x : Euc d) {η : ℝ} (hη : 0 < η) :
    ∃ q : Fin d → ℚ, ‖x - (EuclideanSpace.equiv (Fin d) ℝ).symm (fun i => (q i : ℝ))‖ < η := by
  let M : ℕ := Nat.ceil ((Real.sqrt (d : ℝ) + 1) / η) + 1
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (Nat.succ_pos _)
  let q : Fin d → ℚ := fun i => (⌊x.ofLp i * (M : ℝ)⌋ : ℚ) / (M : ℚ)
  refine ⟨q, ?_⟩
  have hcoord : ∀ i : Fin d, |x.ofLp i - (q i : ℝ)| ≤ 1 / (M : ℝ) := fun i => by
    have hq_cast : (q i : ℝ) = (⌊x.ofLp i * (M : ℝ)⌋ : ℝ) / (M : ℝ) := by
      simp [q]
    rw [hq_cast]
    have hfl1 := Int.floor_le (x.ofLp i * (M : ℝ))
    have hfl2 := Int.lt_floor_add_one (x.ofLp i * (M : ℝ))
    rw [abs_le]
    constructor
    · have h1 : ((⌊x.ofLp i * (M : ℝ)⌋ : ℝ) - 1) / (M : ℝ) ≤ x.ofLp i := by
        rw [div_le_iff₀ hM_pos]; linarith
      have h2 : (⌊x.ofLp i * (M : ℝ)⌋ : ℝ) / (M : ℝ) - 1 / (M : ℝ) =
          ((⌊x.ofLp i * (M : ℝ)⌋ : ℝ) - 1) / (M : ℝ) := by ring
      linarith
    · have : x.ofLp i - (⌊x.ofLp i * (M : ℝ)⌋ : ℝ) / (M : ℝ) ≤ 1 / (M : ℝ) := by
        rw [sub_le_iff_le_add, show 1 / (M : ℝ) + (⌊x.ofLp i * (M : ℝ)⌋ : ℝ) / (M : ℝ) =
          (1 + (⌊x.ofLp i * (M : ℝ)⌋ : ℝ)) / (M : ℝ) by ring, le_div_iff₀ hM_pos]
        linarith
      exact this
  have hsq : ‖x - (EuclideanSpace.equiv (Fin d) ℝ).symm (fun i => (q i : ℝ))‖ ^ 2 ≤
      (d : ℝ) * (1 / (M : ℝ)) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ i : Fin d, ‖(x - (EuclideanSpace.equiv (Fin d) ℝ).symm (fun i => (q i : ℝ))).ofLp i‖ ^ 2
        ≤ ∑ _i : Fin d, (1 / (M : ℝ)) ^ 2 := Finset.sum_le_sum fun i _ => by
          rw [Real.norm_eq_abs]
          have heq : (x - (EuclideanSpace.equiv (Fin d) ℝ).symm (fun j => (q j : ℝ))).ofLp i =
              x.ofLp i - (q i : ℝ) := rfl
          rw [heq]
          exact pow_le_pow_left₀ (abs_nonneg _) (hcoord i) 2
      _ = (d : ℝ) * (1 / (M : ℝ)) ^ 2 := by simp
  have hM_gt : (Real.sqrt (d : ℝ) + 1) / η < (M : ℝ) := by
    have hc : Nat.ceil ((Real.sqrt (d : ℝ) + 1) / η) < M := Nat.lt_succ_self _
    exact lt_of_le_of_lt (Nat.le_ceil _) (Nat.cast_lt.mpr hc)
  have hlt : Real.sqrt (d : ℝ) / (M : ℝ) < η := by
    rw [div_lt_iff₀ hM_pos]
    have := (div_lt_iff₀ hη).mp hM_gt
    linarith
  have hnorm_le : ‖x - (EuclideanSpace.equiv (Fin d) ℝ).symm (fun i => (q i : ℝ))‖ ≤
      Real.sqrt (d : ℝ) / (M : ℝ) := by
    have hsq2 : ‖x - (EuclideanSpace.equiv (Fin d) ℝ).symm (fun i => (q i : ℝ))‖ ^ 2 ≤
        (Real.sqrt (d : ℝ) / (M : ℝ)) ^ 2 := by
      rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
      simpa [one_div, inv_pow, div_eq_mul_inv] using hsq
    have hnn : 0 ≤ Real.sqrt (d : ℝ) / (M : ℝ) := by positivity
    nlinarith [norm_nonneg (x - (EuclideanSpace.equiv (Fin d) ℝ).symm (fun i => (q i : ℝ)))]
  exact lt_of_le_of_lt hnorm_le hlt

/-- Zero missing holes (Lemma 6.3(3)): `P`-a.s. `cloudSupp ω = u₀ + L.pointSet` with no holes! -/
lemma weak_limit_hasFullLattice {d m : ℕ} (Λ : UnitLattice d) (M : HomogeneousManifold d m)
    (hmag : IsMagicLattice d Λ) (X : ∀ N : ℕ, Config M.carrier N)
    (hsat : ∀ t : ℝ, 0 < t → Tendsto (fun N : ℕ => gaussH M.vol d (X N).1 t) atTop (nhds (Λ.thetaSeries t)))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {P : ProbabilityMeasure (Cfg d)}
    (htend : Tendsto (fun j => cloudMeasure M (X (φ j))) atTop (nhds P)) :
    ∀ᵐ ω ∂(P : Measure (Cfg d)), HasFullLattice Λ ω := by
  have hd_mag : MagicDim d := by
    cases d with
    | zero => simp [IsMagicLattice] at hmag
    | succ n =>
      unfold IsMagicLattice at hmag
      split at hmag <;> first | exact False.elim hmag | (simp [MagicDim]; omega)
  have hd : 2 ≤ d := by rcases hd_mag with rfl | rfl | rfl <;> omega
  have hα_pos : 0 < evenScale d := by unfold evenScale; split_ifs <;> positivity
  rcases unitLattice_rmin Λ with ⟨r_min, hr_pos, hr_min⟩
  let r_even : ℝ := Real.sqrt 2 / evenScale d
  have hr_even_pos : 0 < r_even := by dsimp [r_even]; positivity
  let η : ℝ := min r_min r_even / 16
  have hη_pos : 0 < η := by dsimp [η]; positivity
  have h16η_rmin : 16 * η ≤ r_min := by dsimp [η]; linarith [min_le_left r_min r_even]
  have h16η_even : 16 * η ≤ r_even := by dsimp [η]; linarith [min_le_right r_min r_even]
  have hhull := weak_limit_hasUnimodularHull Λ M hmag X hsat hφ htend
  have hord_P := weak_limit_isNormOrdered M X htend
  have hfin_P := weak_limit_locally_finite Λ M hd X (hsat 1 zero_lt_one) hφ htend
  -- Show `P { ω | HasUnimodularHull Λ ω ∧ ¬HasFullLattice Λ ω } = 0` by contradiction!
  suffices hnull : (P : Measure (Cfg d)) { ω : Cfg d | HasUnimodularHull Λ ω ∧ ¬HasFullLattice Λ ω } = 0 by
    have hnot : ∀ᵐ ω ∂(P : Measure (Cfg d)), ¬(HasUnimodularHull Λ ω ∧ ¬HasFullLattice Λ ω) := by
      rw [ae_iff]; simpa using hnull
    filter_upwards [hhull, hnot] with ω h1 h2
    by_contra hnf; exact h2 ⟨h1, hnf⟩
  by_contra hpos_meas
  let ratVec : (Fin d → ℚ) → Euc d := fun q => (EuclideanSpace.equiv (Fin d) ℝ).symm (fun i => (q i : ℝ))
  let E_rat : (Fin d → ℚ) × (Fin d → ℚ) × (Fin d → ℚ) → Set (Cfg d) := fun t =>
    { ω : Cfg d | HasUnimodularHull Λ ω ∧ hDet η (ratVec t.1) (ratVec t.2.1) (ratVec t.2.2) 0 ω = 1 }
  have hcover : { ω : Cfg d | HasUnimodularHull Λ ω ∧ ¬HasFullLattice Λ ω } ⊆
      ⋃ t : (Fin d → ℚ) × (Fin d → ℚ) × (Fin d → ℚ), E_rat t := by
    rintro ω ⟨hω_hull, hω_nf⟩
    rcases hω_hull with ⟨hsh, u₀, L, hu₀, hsub, hgen, heven⟩
    have hne : cloudSupp ω ≠ { x : Euc d | ∃ n : Fin d → ℤ, x = u₀ + L.point n } := fun heq =>
      hω_nf ⟨hsh, u₀, L, hu₀, heq, heven⟩
    obtain ⟨x, hx, y, hy, z, hz, hhole⟩ := exists_parallelogram_hole_of_ne_hull hu₀ hsub hgen hne
    obtain ⟨q₁, hq₁⟩ := exists_rat_approx x hη_pos
    obtain ⟨q₂, hq₂⟩ := exists_rat_approx y hη_pos
    obtain ⟨q₃, hq₃⟩ := exists_rat_approx z hη_pos
    refine Set.mem_iUnion.mpr ⟨(q₁, q₂, q₃), ⟨hsh, u₀, L, hu₀, hsub, hgen, heven⟩, ?_⟩
    set a := ratVec q₁; set b := ratVec q₂; set c := ratVec q₃
    -- Check `hDet η a b c 0 ω = 1`!
    have hsum_ge1 : ∀ w u : Euc d, u ∈ cloudSupp ω → ‖u - w‖ < η →
        1 ≤ ∑' k : ℕ, extCont (shiftedBump η (2 * η) w) (ω k) := fun w u hu hlt => by
      rcases hu with ⟨k₀, hk₀_np, rfl⟩
      rcases hsh.2.1 (Nat.ceil (‖w‖ + 2 * η)) with ⟨K₀, hK₀⟩
      have hsumm : Summable (fun k : ℕ => extCont (shiftedBump η (2 * η) w) (ω k)) := by
        refine summable_of_ne_finset_zero (s := Finset.range K₀) fun k hk => ?_
        rw [Finset.mem_range, not_lt] at hk
        by_cases hnp : ω k = northPole d
        · rw [hnp, extCont_northPole]
        · unfold extCont; simp only [hnp, ↓reduceIte]
          apply radialBump_eq_zero (by linarith)
          have h1 : radThresh (Nat.ceil (‖w‖ + 2 * η) : ℝ) < sphereLast (ω k) :=
            lt_of_lt_of_le hK₀ (hsh.1 K₀ k hk)
          have hgt : (Nat.ceil (‖w‖ + 2 * η) : ℝ) < ‖stereoInv (ω k)‖ := by
            by_contra hle; push Not at hle
            exact not_lt_of_ge ((sphereLast_le_radThresh_iff (Nat.cast_nonneg _)).mpr ⟨hnp, hle⟩) h1
          have htri := norm_add_le (stereoInv (ω k) - w) w
          rw [sub_add_cancel] at htri
          linarith [Nat.le_ceil (‖w‖ + 2 * η)]
      have hle_t := hsumm.le_tsum k₀ fun k _ => extCont_shiftedBump_nonneg η (2 * η) w (ω k)
      have heq1 : extCont (shiftedBump η (2 * η) w) (ω k₀) = 1 := by
        unfold extCont; simp only [hk₀_np, ↓reduceIte]
        exact radialBump_eq_one (by linarith) hlt.le
      linarith
    have hsum4_eq0 : (∑' k : ℕ, extCont (shiftedBump (6 * η) (7 * η) (a + b - c)) (ω k)) = 0 := by
      have hall0 : ∀ k : ℕ, extCont (shiftedBump (6 * η) (7 * η) (a + b - c)) (ω k) = 0 := by
        intro k
        by_cases hnp : ω k = northPole d
        · rw [hnp, extCont_northPole]
        · unfold extCont; simp only [hnp, ↓reduceIte]
          apply radialBump_eq_zero (by linarith)
          rcases hsub x hx with ⟨nx, rfl⟩
          rcases hsub y hy with ⟨ny, rfl⟩
          rcases hsub z hz with ⟨nz, rfl⟩
          rcases hsub (stereoInv (ω k)) ⟨k, hnp, rfl⟩ with ⟨nw, hnw⟩
          have hne_n : nw ≠ nx + ny - nz := by
            intro heq
            apply hhole
            have hp_eq : (u₀ + L.point nx) + (u₀ + L.point ny) - (u₀ + L.point nz) =
                u₀ + L.point (nx + ny - nz) := by
              rw [ul_point_sub, ul_point_add]; abel
            rw [hp_eq, ← heq, ← hnw]
            exact ⟨k, hnp, rfl⟩
          have hdiff_n : nw - (nx + ny - nz) ≠ 0 := sub_ne_zero.mpr hne_n
          have hdist_p : r_even ≤ ‖stereoInv (ω k) - ((u₀ + L.point nx) + (u₀ + L.point ny) - (u₀ + L.point nz))‖ := by
            have hsub_pt : stereoInv (ω k) - ((u₀ + L.point nx) + (u₀ + L.point ny) - (u₀ + L.point nz)) =
                L.point (nw - (nx + ny - nz)) := by
              rw [hnw, ul_point_sub, ul_point_sub, ul_point_add]; abel
            rw [hsub_pt]
            exact even_integral_min_dist L heven hdiff_n
          have hp_approx : ‖((u₀ + L.point nx) + (u₀ + L.point ny) - (u₀ + L.point nz)) - (a + b - c)‖ < 3 * η := by
            have heq : ((u₀ + L.point nx) + (u₀ + L.point ny) - (u₀ + L.point nz)) - (a + b - c) =
                ((u₀ + L.point nx) - a) + ((u₀ + L.point ny) - b) - ((u₀ + L.point nz) - c) := by abel
            rw [heq]
            calc _ ≤ ‖((u₀ + L.point nx) - a) + ((u₀ + L.point ny) - b)‖ + ‖(u₀ + L.point nz) - c‖ := norm_sub_le _ _
              _ ≤ ‖(u₀ + L.point nx) - a‖ + ‖(u₀ + L.point ny) - b‖ + ‖(u₀ + L.point nz) - c‖ := by
                  gcongr; exact norm_add_le _ _
              _ < η + η + η := by linarith
              _ = 3 * η := by ring
          have htri := norm_add_le (stereoInv (ω k) - (a + b - c))
            ((a + b - c) - ((u₀ + L.point nx) + (u₀ + L.point ny) - (u₀ + L.point nz)))
          rw [sub_add_sub_cancel, norm_sub_rev (a + b - c)] at htri
          linarith
      simp_rw [hall0]; exact tsum_zero
    unfold hDet
    rw [zero_add, zero_add, zero_add, min_eq_left (hsum_ge1 a x hx hq₁),
      min_eq_left (hsum_ge1 b y hy hq₂), min_eq_left (hsum_ge1 c z hz hq₃),
      hsum4_eq0, sub_zero, max_eq_right zero_le_one]
    ring
  -- By countable subadditivity, some rational triple `(q₁, q₂, q₃)` has `P (E_rat t) > 0`!
  have hex_t : ∃ t : (Fin d → ℚ) × (Fin d → ℚ) × (Fin d → ℚ), (P : Measure (Cfg d)) (E_rat t) ≠ 0 := by
    by_contra hall; push Not at hall
    have h0 : (P : Measure (Cfg d)) (⋃ t, E_rat t) = 0 := measure_iUnion_null hall
    exact hpos_meas (measure_mono_null hcover h0)
  obtain ⟨⟨q₁, q₂, q₃⟩, ht_pos⟩ := hex_t
  set a : Euc d := ratVec q₁
  set b : Euc d := ratVec q₂
  set c : Euc d := ratVec q₃
  -- Therefore `p₀ := ∫ hDet η a b c 0 ∂P > 0`!
  obtain ⟨hint0, _⟩ := hDet_integrable_and_tendstoK hη_pos a b c 0 P hord_P hfin_P
  have hp0_pos : 0 < ∫ ω, hDet η a b c 0 ω ∂(P : Measure (Cfg d)) := by
    have hnn : 0 ≤ᵐ[(P : Measure (Cfg d))] hDet η a b c 0 :=
      Eventually.of_forall fun ω => (hDet_bounds η a b c 0 ω).1
    have hge0 : 0 ≤ ∫ ω, hDet η a b c 0 ω ∂(P : Measure (Cfg d)) := integral_nonneg_of_ae hnn
    by_contra hle; push Not at hle
    have heq0 : (∫ ω, hDet η a b c 0 ω ∂(P : Measure (Cfg d))) = 0 := le_antisymm hle hge0
    have hae0 := (integral_eq_zero_iff_of_nonneg_ae hnn hint0).mp heq0
    have hsub0 : E_rat (q₁, q₂, q₃) ⊆ { ω : Cfg d | hDet η a b c 0 ω ≠ 0 } := by
      rintro ω ⟨_, h1⟩; dsimp only [Set.mem_ofPred_eq]; rw [h1]; exact one_ne_zero
    have hmeas0 : (P : Measure (Cfg d)) { ω : Cfg d | hDet η a b c 0 ω ≠ 0 } = 0 := by
      simpa [Filter.EventuallyEq, ae_iff] using hae0
    exact ht_pos (measure_mono_null hsub0 hmeas0)
  set p₀ : ℝ := ∫ ω, hDet η a b c 0 ω ∂(P : Measure (Cfg d))
  -- Now construct the disjoint grid of shifts `v(z) = s • z - (a + b - c)` (`s = 14 η`)
  let s_step : ℝ := 14 * η
  have hs_pos : 0 < s_step := by dsimp [s_step]; positivity
  let shiftVec : (Fin d → ℕ) → Euc d := fun z =>
    s_step • (EuclideanSpace.equiv (Fin d) ℝ).symm (fun i => (z i : ℝ)) - (a + b - c)
  -- For `m ≥ 1`, let `Grid m := Finset.univ (α := Fin d → Fin m)` (card `m^d`), `R_m = s_step * √d * m + 7 η + 2`
  let Rm : ℕ → ℝ := fun m => s_step * Real.sqrt (d : ℝ) * ((m : ℝ) + 1) + 7 * η + 2
  have hRm_gt1 : ∀ m : ℕ, 1 < Rm m := fun m => by
    dsimp [Rm]
    have hnn : 0 ≤ s_step * Real.sqrt (d : ℝ) * ((m : ℝ) + 1) := by positivity
    linarith
  -- On every `ω` with `HasUnimodularHull Λ ω` (`u₀, L`), `hDet η a b c (shiftVec z) ω > 0`
  -- produces a missing lattice point `p ∈ ((u₀ + L) \ cloudSupp ω) ∩ ball (s_step • z) (6 η)`!
  have hgrid_bound : ∀ (ω : Cfg d), HasUnimodularHull Λ ω → ∀ (m : ℕ),
      ∀ (u₀ : Euc d) (L : UnitLattice d),
        u₀ ∈ cloudSupp ω →
        (∀ u ∈ cloudSupp ω, ∃ n : Fin d → ℤ, u = u₀ + L.point n) →
        (∀ n : Fin d → ℤ, ∃ k : ℤ, ‖evenScale d • L.point n‖ ^ 2 = 2 * (k : ℝ)) →
      (∑ z : Fin d → Fin (m + 1), hDet η a b c (shiftVec (fun i => (z i).1)) ω) +
        (∑' k : ℕ, extCont (radialBump (Rm m - 1) (Rm m)) (ω k)) ≤
        (({ x : Euc d | ∃ n : Fin d → ℤ, x = u₀ + L.point n } ∩ Metric.closedBall (0 : Euc d) (Rm m)).ncard : ℝ) := by
    intro ω hω m u₀ L _hu₀ hsub heven
    let Lat : Set (Euc d) := { x : Euc d | ∃ n : Fin d → ℤ, x = u₀ + L.point n }
    -- Finiteness of `Lat ∩ closedBall 0 (Rm m)` (from `r_even`-separation!)
    have hLat_sep : ∀ x ∈ Lat, ∀ y ∈ Lat, x ≠ y → r_even ≤ ‖x - y‖ := by
      rintro _ ⟨n₁, rfl⟩ _ ⟨n₂, rfl⟩ hne
      have hn : n₁ - n₂ ≠ 0 := fun h0 => hne (by rw [sub_eq_zero.mp h0])
      have hdiff : (u₀ + L.point n₁) - (u₀ + L.point n₂) = L.point (n₁ - n₂) := by
        rw [ul_point_sub]; abel
      rw [hdiff]; exact even_integral_min_dist L heven hn
    have hLat_fin : (Lat ∩ Metric.closedBall (0 : Euc d) (Rm m)).Finite := by
      by_contra hinf
      let C_cap : ℕ := Nat.ceil (((Rm m + r_even / 2) / (r_even / 2)) ^ d) + 1
      have hsub_fin := Set.Infinite.exists_subset_card_eq hinf C_cap
      rcases hsub_fin with ⟨S, hS_sub, hS_card⟩
      have hbd := separated_ball_card_le (S := S) (R := Rm m) (by linarith [hRm_gt1 m]) hr_even_pos
        (fun x hx => by simpa [Metric.mem_closedBall, dist_zero_right] using (hS_sub hx).2)
        (fun x hx y hy hxy => hLat_sep x (hS_sub hx).1 y (hS_sub hy).1 hxy)
      rw [hS_card] at hbd
      have hc : (((Rm m + r_even / 2) / (r_even / 2)) ^ d) < (C_cap : ℝ) := by
        dsimp [C_cap]; push_cast; linarith [Nat.le_ceil (((Rm m + r_even / 2) / (r_even / 2)) ^ d)]
      linarith
    -- Partition `Lat ∩ closedBall` into `(cloudSupp ω ∩ closedBall)` and `((Lat \ cloudSupp ω) ∩ closedBall)`!
    let S_all : Finset (Euc d) := hLat_fin.toFinset
    let S_occ : Finset (Euc d) := S_all.filter (fun x => x ∈ cloudSupp ω)
    let S_hol : Finset (Euc d) := S_all.filter (fun x => x ∉ cloudSupp ω)
    have hcard_split : S_hol.card + S_occ.card = S_all.card := by
      rw [add_comm]; exact Finset.card_filter_add_card_filter_not (s := S_all) _
    have hS_all_eq : S_all.card = (Lat ∩ Metric.closedBall (0 : Euc d) (Rm m)).ncard :=
      (Set.ncard_eq_toFinset_card _ hLat_fin).symm
    have hocc_ge : (∑' k : ℕ, extCont (radialBump (Rm m - 1) (Rm m)) (ω k)) ≤ (S_occ.card : ℝ) := by
      have hsand := (isShellCloud_radialBump_sandwich hω.1 hr_pos hr_min (hRm_gt1 m)).1
      have hF := (isShellCloud_props hω.1 hr_pos hr_min).2.2.1 (Rm m) (by linarith [hRm_gt1 m])
      have hsub_occ : hF.toFinset ⊆ S_occ := by
        intro x hx
        rw [Set.Finite.mem_toFinset] at hx
        exact Finset.mem_filter.mpr ⟨hLat_fin.mem_toFinset.mpr ⟨hsub x hx.1, hx.2⟩, hx.1⟩
      have hle_c : (cloudSupp ω ∩ Metric.closedBall (0 : Euc d) (Rm m)).ncard ≤ S_occ.card := by
        rw [Set.ncard_eq_toFinset_card _ hF]; exact Finset.card_le_card hsub_occ
      exact hsand.trans (Nat.cast_le.mpr hle_c)
    -- Bound the grid sum by `S_hol.card` via an injection from active grid indices into `S_hol`!
    let Active : Finset (Fin d → Fin (m + 1)) :=
      Finset.univ.filter fun z => 0 < hDet η a b c (shiftVec (fun i => (z i).1)) ω
    have hsum_le_act : (∑ z : Fin d → Fin (m + 1), hDet η a b c (shiftVec (fun i => (z i).1)) ω) ≤
        (Active.card : ℝ) := by
      calc _ = ∑ z ∈ Active, hDet η a b c (shiftVec (fun i => (z i).1)) ω := by
            symm; refine Finset.sum_subset (Finset.subset_univ _) fun z _ hz => ?_
            simp only [Active, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hz
            exact le_antisymm hz (hDet_bounds η a b c _ ω).1
        _ ≤ ∑ _z ∈ Active, (1 : ℝ) := Finset.sum_le_sum fun z _ => (hDet_bounds η a b c _ ω).2
        _ = (Active.card : ℝ) := by simp
    -- Every `z ∈ Active` yields a missing lattice point `p_z ∈ S_hol` inside `ball (s_step • z) (6 η)`!
    have hex_hole : ∀ z ∈ Active, ∃ p ∈ S_hol,
        ‖p - s_step • (EuclideanSpace.equiv (Fin d) ℝ).symm (fun i => ((z i).1 : ℝ))‖ < 6 * η := by
      intro z hz
      simp only [Active, Finset.mem_filter, Finset.mem_univ, true_and] at hz
      set v := shiftVec (fun i => (z i).1)
      have hpos_f : ∀ w : Euc d, 0 < min 1 (∑' k : ℕ, extCont (shiftedBump η (2 * η) w) (ω k)) →
          ∃ u ∈ cloudSupp ω, ‖u - w‖ < 2 * η := fun w hw => by
        have hts_pos : 0 < ∑' k : ℕ, extCont (shiftedBump η (2 * η) w) (ω k) := lt_of_lt_of_le hw (min_le_right _ _)
        by_contra hnone; push Not at hnone
        have hall0 : ∀ k : ℕ, extCont (shiftedBump η (2 * η) w) (ω k) = 0 := by
          intro k
          by_cases hnp : ω k = northPole d
          · rw [hnp, extCont_northPole]
          · unfold extCont; simp only [hnp, ↓reduceIte]
            exact radialBump_eq_zero (by linarith) (hnone (stereoInv (ω k)) ⟨k, hnp, rfl⟩)
        simp_rw [hall0] at hts_pos
        rw [tsum_zero] at hts_pos
        exact lt_irrefl 0 hts_pos
      have hnn_f : ∀ r₁ r₂ w, 0 ≤ ∑' k : ℕ, extCont (shiftedBump r₁ r₂ w) (ω k) := fun r₁ r₂ w =>
        tsum_nonneg fun k => extCont_shiftedBump_nonneg r₁ r₂ w (ω k)
      have h1pos : 0 < min 1 (∑' k : ℕ, extCont (shiftedBump η (2 * η) (v + a)) (ω k)) := by
        by_contra hle; push Not at hle
        have h0 := le_antisymm hle (le_min zero_le_one (hnn_f _ _ _))
        unfold hDet at hz; rw [h0, zero_mul, zero_mul, zero_mul] at hz; exact lt_irrefl 0 hz
      have h2pos : 0 < min 1 (∑' k : ℕ, extCont (shiftedBump η (2 * η) (v + b)) (ω k)) := by
        by_contra hle; push Not at hle
        have h0 := le_antisymm hle (le_min zero_le_one (hnn_f _ _ _))
        unfold hDet at hz; rw [h0, mul_zero, zero_mul, zero_mul] at hz; exact lt_irrefl 0 hz
      have h3pos : 0 < min 1 (∑' k : ℕ, extCont (shiftedBump η (2 * η) (v + c)) (ω k)) := by
        by_contra hle; push Not at hle
        have h0 := le_antisymm hle (le_min zero_le_one (hnn_f _ _ _))
        unfold hDet at hz; rw [h0, mul_zero, zero_mul] at hz; exact lt_irrefl 0 hz
      have h4pos : 0 < max 0 (1 - ∑' k : ℕ, extCont (shiftedBump (6 * η) (7 * η) (v + a + b - c)) (ω k)) := by
        by_contra hle; push Not at hle
        have h0 := le_antisymm hle (le_max_left _ _)
        unfold hDet at hz; rw [h0, mul_zero] at hz; exact lt_irrefl 0 hz
      obtain ⟨x, hx, hxa⟩ := hpos_f (v + a) h1pos
      obtain ⟨y, hy, hyb⟩ := hpos_f (v + b) h2pos
      obtain ⟨u, hu, huc⟩ := hpos_f (v + c) h3pos
      let p : Euc d := x + y - u
      have hp_lat : p ∈ Lat := by
        rcases hsub x hx with ⟨nx, rfl⟩
        rcases hsub y hy with ⟨ny, rfl⟩
        rcases hsub u hu with ⟨nu, rfl⟩
        refine ⟨nx + ny - nu, ?_⟩
        dsimp only [p]
        rw [ul_point_sub, ul_point_add]; abel
      have hv_eq : v + a + b - c = s_step • (EuclideanSpace.equiv (Fin d) ℝ).symm (fun i => ((z i).1 : ℝ)) := by
        dsimp [v, shiftVec]; abel
      have hp_near : ‖p - s_step • (EuclideanSpace.equiv (Fin d) ℝ).symm (fun i => ((z i).1 : ℝ))‖ < 6 * η := by
        rw [← hv_eq]
        have heq : p - (v + a + b - c) = (x - (v + a)) + (y - (v + b)) - (u - (v + c)) := by
          dsimp [p]; abel
        rw [heq]
        calc _ ≤ ‖(x - (v + a)) + (y - (v + b))‖ + ‖u - (v + c)‖ := norm_sub_le _ _
          _ ≤ ‖x - (v + a)‖ + ‖y - (v + b)‖ + ‖u - (v + c)‖ := by gcongr; exact norm_add_le _ _
          _ < 2 * η + 2 * η + 2 * η := by linarith
          _ = 6 * η := by ring
      have hp_not : p ∉ cloudSupp ω := by
        intro hp_in
        rcases hp_in with ⟨k₀, hk₀_np, hk₀_eq⟩
        have hlt1 : ∑' k : ℕ, extCont (shiftedBump (6 * η) (7 * η) (v + a + b - c)) (ω k) < 1 := by
          by_contra hge; push Not at hge
          have h0 : max 0 (1 - ∑' k : ℕ, extCont (shiftedBump (6 * η) (7 * η) (v + a + b - c)) (ω k)) = 0 :=
            max_eq_left (by linarith)
          linarith
        rcases hω.1.2.1 (Nat.ceil (‖v + a + b - c‖ + 7 * η)) with ⟨K₀, hK₀⟩
        have hsumm : Summable (fun k : ℕ => extCont (shiftedBump (6 * η) (7 * η) (v + a + b - c)) (ω k)) := by
          refine summable_of_ne_finset_zero (s := Finset.range K₀) fun k hk => ?_
          rw [Finset.mem_range, not_lt] at hk
          by_cases hnp : ω k = northPole d
          · rw [hnp, extCont_northPole]
          · unfold extCont; simp only [hnp, ↓reduceIte]
            apply radialBump_eq_zero (by linarith)
            have h1 : radThresh (Nat.ceil (‖v + a + b - c‖ + 7 * η) : ℝ) < sphereLast (ω k) :=
              lt_of_lt_of_le hK₀ (hω.1.1 K₀ k hk)
            have hgt : (Nat.ceil (‖v + a + b - c‖ + 7 * η) : ℝ) < ‖stereoInv (ω k)‖ := by
              by_contra hle; push Not at hle
              exact not_lt_of_ge ((sphereLast_le_radThresh_iff (Nat.cast_nonneg _)).mpr ⟨hnp, hle⟩) h1
            have htri := norm_add_le (stereoInv (ω k) - (v + a + b - c)) (v + a + b - c)
            rw [sub_add_cancel] at htri; linarith [Nat.le_ceil (‖v + a + b - c‖ + 7 * η)]
        have hge1 := hsumm.le_tsum k₀ fun k _ => extCont_shiftedBump_nonneg (6 * η) (7 * η) (v + a + b - c) (ω k)
        have heq1 : extCont (shiftedBump (6 * η) (7 * η) (v + a + b - c)) (ω k₀) = 1 := by
          unfold extCont; simp only [hk₀_np, ↓reduceIte, hk₀_eq, hv_eq]
          exact radialBump_eq_one (by linarith) hp_near.le
        linarith
      have hp_ball : p ∈ Metric.closedBall (0 : Euc d) (Rm m) := by
        rw [Metric.mem_closedBall, dist_zero_right]
        have hz_norm : ‖s_step • (EuclideanSpace.equiv (Fin d) ℝ).symm (fun i => ((z i).1 : ℝ))‖ ≤
            s_step * Real.sqrt (d : ℝ) * ((m : ℝ) + 1) := by
          rw [norm_smul, Real.norm_of_nonneg hs_pos.le]
          have hsq : ‖(EuclideanSpace.equiv (Fin d) ℝ).symm (fun i : Fin d => ((z i).1 : ℝ))‖ ^ 2 ≤
              (d : ℝ) * ((m : ℝ) + 1) ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq]
            calc ∑ i : Fin d, ‖((EuclideanSpace.equiv (Fin d) ℝ).symm (fun j : Fin d => ((z j).1 : ℝ))).ofLp i‖ ^ 2
                ≤ ∑ _i : Fin d, ((m : ℝ) + 1) ^ 2 := Finset.sum_le_sum fun i _ => by
                  have hle : ((z i).1 : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast (z i).2.le
                  have h1 : ((EuclideanSpace.equiv (Fin d) ℝ).symm (fun j : Fin d => ((z j).1 : ℝ))).ofLp i =
                      ((z i).1 : ℝ) := rfl
                  rw [h1, Real.norm_of_nonneg (Nat.cast_nonneg _)]
                  exact pow_le_pow_left₀ (Nat.cast_nonneg _) hle 2
              _ = (d : ℝ) * ((m : ℝ) + 1) ^ 2 := by simp
          have hsq2 : ‖(EuclideanSpace.equiv (Fin d) ℝ).symm (fun i : Fin d => ((z i).1 : ℝ))‖ ≤
              Real.sqrt (d : ℝ) * ((m : ℝ) + 1) := by
            have h1 : (Real.sqrt (d : ℝ) * ((m : ℝ) + 1)) ^ 2 = (d : ℝ) * ((m : ℝ) + 1) ^ 2 := by
              rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
            have hnn : 0 ≤ Real.sqrt (d : ℝ) * ((m : ℝ) + 1) := by positivity
            nlinarith [norm_nonneg ((EuclideanSpace.equiv (Fin d) ℝ).symm (fun i : Fin d => ((z i).1 : ℝ)))]
          calc _ ≤ s_step * (Real.sqrt (d : ℝ) * ((m : ℝ) + 1)) := mul_le_mul_of_nonneg_left hsq2 hs_pos.le
            _ = s_step * Real.sqrt (d : ℝ) * ((m : ℝ) + 1) := by ring
        have htri := norm_add_le (p - s_step • (EuclideanSpace.equiv (Fin d) ℝ).symm (fun i => ((z i).1 : ℝ)))
          (s_step • (EuclideanSpace.equiv (Fin d) ℝ).symm (fun i => ((z i).1 : ℝ)))
        rw [sub_add_cancel] at htri
        dsimp [Rm]; linarith
      exact ⟨p, Finset.mem_filter.mpr ⟨hLat_fin.mem_toFinset.mpr ⟨hp_lat, hp_ball⟩, hp_not⟩, hp_near⟩
    have hact_le_hol : Active.card ≤ S_hol.card := by
      choose f hf_mem hf_near using fun z : Active => hex_hole z.1 z.2
      have hinj : Function.Injective f := by
        intro z₁ z₂ heq
        apply Subtype.ext
        by_contra hne
        have hdiff_ge : s_step ≤
            ‖s_step • (EuclideanSpace.equiv (Fin d) ℝ).symm (fun i => ((z₁.1 i).1 : ℝ)) -
              s_step • (EuclideanSpace.equiv (Fin d) ℝ).symm (fun i => ((z₂.1 i).1 : ℝ))‖ := by
          have hex_i : ∃ i : Fin d, z₁.1 i ≠ z₂.1 i := by
            by_contra hall; push Not at hall; exact hne (funext hall)
          rcases hex_i with ⟨i, hi⟩
          have hcoord_ge : (1 : ℝ) ≤ |((z₁.1 i).1 : ℝ) - ((z₂.1 i).1 : ℝ)| := by
            have hne_n : (z₁.1 i).1 ≠ (z₂.1 i).1 := fun h => hi (Fin.ext h)
            rcases lt_or_gt_of_ne hne_n with hlt | hgt
            · have h1 : ((z₁.1 i).1 : ℝ) + 1 ≤ ((z₂.1 i).1 : ℝ) := by exact_mod_cast hlt
              rw [abs_of_neg (by linarith)]; linarith
            · have h1 : ((z₂.1 i).1 : ℝ) + 1 ≤ ((z₁.1 i).1 : ℝ) := by exact_mod_cast hgt
              rw [abs_of_pos (by linarith)]; linarith
          have hnorm_ge := PiLp.norm_apply_le
            (s_step • (EuclideanSpace.equiv (Fin d) ℝ).symm (fun j => ((z₁.1 j).1 : ℝ)) -
              s_step • (EuclideanSpace.equiv (Fin d) ℝ).symm (fun j => ((z₂.1 j).1 : ℝ))) i
          have happ : (s_step • (EuclideanSpace.equiv (Fin d) ℝ).symm (fun j => ((z₁.1 j).1 : ℝ)) -
              s_step • (EuclideanSpace.equiv (Fin d) ℝ).symm (fun j => ((z₂.1 j).1 : ℝ))).ofLp i =
              s_step * (((z₁.1 i).1 : ℝ) - ((z₂.1 i).1 : ℝ)) := by
            simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
            have h1 : ∀ g : Fin d → ℝ, ((EuclideanSpace.equiv (Fin d) ℝ).symm g).ofLp i = g i := fun _ => rfl
            rw [h1, h1]; ring
          rw [happ, Real.norm_eq_abs, abs_mul, abs_of_pos hs_pos] at hnorm_ge
          calc s_step = s_step * 1 := (mul_one _).symm
            _ ≤ s_step * |((z₁.1 i).1 : ℝ) - ((z₂.1 i).1 : ℝ)| := mul_le_mul_of_nonneg_left hcoord_ge hs_pos.le
            _ ≤ _ := hnorm_ge
        set v₁ : Euc d := s_step • (EuclideanSpace.equiv (Fin d) ℝ).symm (fun i => ((z₁.1 i).1 : ℝ))
        set v₂ : Euc d := s_step • (EuclideanSpace.equiv (Fin d) ℝ).symm (fun i => ((z₂.1 i).1 : ℝ))
        have htri : ‖v₁ - v₂‖ ≤ ‖f z₁ - v₁‖ + ‖f z₂ - v₂‖ := by
          have heqv : v₁ - v₂ = (f z₂ - v₂) - (f z₁ - v₁) := by rw [heq]; abel
          rw [heqv]; linarith [norm_sub_le (f z₂ - v₂) (f z₁ - v₁)]
        have h1 : ‖f z₁ - v₁‖ < 6 * η := hf_near z₁
        have h2 : ‖f z₂ - v₂‖ < 6 * η := hf_near z₂
        have h14 : 14 * η ≤ ‖v₁ - v₂‖ := hdiff_ge
        linarith
      have hcard_att := Fintype.card_le_of_injective (fun z : Active => (⟨f z, hf_mem z⟩ : S_hol))
        (fun z₁ z₂ h => hinj (congr_arg Subtype.val h))
      simpa using hcard_att
    have hsum_final : (Active.card : ℝ) + (S_occ.card : ℝ) ≤ (S_all.card : ℝ) := by
      have : Active.card + S_occ.card ≤ S_all.card := by omega
      exact_mod_cast this
    rw [← hS_all_eq]; linarith
  -- Now apply Reverse Fatou to `f_m(ω) := (grid_sum + radialBump(Rm - 1, Rm)) / Vol(B(0, Rm))`!
  let fm : ℕ → Cfg d → ℝ := fun m ω =>
    ((∑ z : Fin d → Fin (m + 1), hDet η a b c (shiftVec (fun i => (z i).1)) ω) +
      (∑' k : ℕ, extCont (radialBump (Rm m - 1) (Rm m)) (ω k))) /
      (volume (Metric.ball (0 : Euc d) (Rm m))).toReal
  have hV₁_pos := volume_unitBall_euc_pos d
  have hfm_int : ∀ m : ℕ, Integrable (fm m) (P : Measure (Cfg d)) ∧
      (∫ ω, fm m ω ∂(P : Measure (Cfg d))) =
        ((((m + 1 : ℕ) : ℝ) ^ d) * p₀ +
          ∫ u : Euc d, radialBump (Rm m - 1) (Rm m) u ∂volume) /
          (volume (Metric.ball (0 : Euc d) (Rm m))).toReal := fun m => by
    have hI_rad := weak_limit_radial_intensity Λ M hd X (hsat 1 zero_lt_one) hφ htend
      (radialBump (Rm m - 1) (Rm m)) (radialBump_continuous _ _) (radialBump_nonneg _ _)
      (radialBump_radial _ _) (Rm m) (by linarith [hRm_gt1 m]) (fun u hu => radialBump_eq_zero (by linarith) hu)
    have hI_grid : Integrable (fun ω => ∑ z : Fin d → Fin (m + 1), hDet η a b c (shiftVec (fun i => (z i).1)) ω)
        (P : Measure (Cfg d)) :=
      integrable_finsetSum _ fun z _ => (hDet_integrable_and_tendstoK hη_pos a b c _ P hord_P hfin_P).1
    refine ⟨(hI_grid.add hI_rad.1).div_const _, ?_⟩
    dsimp [fm]
    rw [integral_div, integral_add hI_grid hI_rad.1, integral_finsetSum _ fun z _ =>
        (hDet_integrable_and_tendstoK hη_pos a b c _ P hord_P hfin_P).1, hI_rad.2]
    congr 1
    have hsh_eq : ∀ z : Fin d → Fin (m + 1),
        (∫ ω, hDet η a b c (shiftVec (fun i => (z i).1)) ω ∂(P : Measure (Cfg d))) = p₀ := fun z =>
      shift_invariance_hDet Λ M hd X (hsat 1 zero_lt_one) hφ htend hη_pos a b c _
    simp_rw [hsh_eq]
    simp [Finset.sum_const, Fintype.card_fin]
  -- Compute lower limit `1 + c₀` (`c₀ > 0`) of `∫ fm m ∂P`!
  let c₀ : ℝ := p₀ / ((volume (Metric.ball (0 : Euc d) 1)).toReal * (s_step * Real.sqrt (d : ℝ)) ^ d)
  have hc0_pos : 0 < c₀ := by
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    dsimp [c₀]; positivity
  have hRm_tend : Tendsto Rm atTop atTop := by
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    have h1 : Tendsto (fun m : ℕ => (m : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
    have h2 : Tendsto (fun m : ℕ => s_step * Real.sqrt (d : ℝ) * ((m : ℝ) + 1)) atTop atTop :=
      h1.const_mul_atTop (by positivity)
    exact tendsto_atTop_add_const_right _ (7 * η + 2) h2 |>.congr fun m => by dsimp [Rm]; ring
  have hgrid_term_tend : Tendsto (fun m : ℕ =>
      (((m + 1 : ℕ) : ℝ) ^ d * p₀) / (volume (Metric.ball (0 : Euc d) (Rm m))).toReal)
      atTop (nhds c₀) := by
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    have hden_ratio : Tendsto (fun m : ℕ => Rm m / ((m : ℝ) + 1)) atTop (nhds (s_step * Real.sqrt (d : ℝ))) := by
      have h1 : Tendsto (fun m : ℕ => s_step * Real.sqrt (d : ℝ) + (7 * η + 2) / ((m : ℝ) + 1))
          atTop (nhds (s_step * Real.sqrt (d : ℝ) + 0)) :=
        tendsto_const_nhds.add ((tendsto_const_nhds (x := 7 * η + 2)).div_atTop
          (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop))
      rw [add_zero] at h1
      refine h1.congr fun m => ?_
      have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      dsimp [Rm]; field_simp [hm1.ne']; ring
    have hpow := hden_ratio.pow d
    have hmul := hpow.const_mul (volume (Metric.ball (0 : Euc d) 1)).toReal
    have hlim := tendsto_const_nhds (x := p₀) |>.div hmul (by positivity)
    refine hlim.congr fun m => ?_
    dsimp only [Pi.div_apply]
    have hRm_pos : 0 < Rm m := by linarith [hRm_gt1 m]
    have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    rw [volume_ball_euc (0 : Euc d) hRm_pos, div_pow]
    push_cast
    field_simp [hV₁_pos.ne', (pow_ne_zero d hRm_pos.ne'), (pow_ne_zero d hm1.ne')]
  have hrad_term_ge : ∀ m : ℕ, ((Rm m - 1) / Rm m) ^ d ≤
      (∫ u : Euc d, radialBump (Rm m - 1) (Rm m) u ∂volume) / (volume (Metric.ball (0 : Euc d) (Rm m))).toReal := fun m => by
    have hRm_pos : 0 < Rm m := by linarith [hRm_gt1 m]
    have hvol_pos : 0 < (volume (Metric.ball (0 : Euc d) (Rm m))).toReal := by
      rw [volume_ball_euc (0 : Euc d) hRm_pos]; positivity
    have hmono : (volume (Metric.ball (0 : Euc d) (Rm m - 1))).toReal ≤
        ∫ u : Euc d, radialBump (Rm m - 1) (Rm m) u ∂volume := by
      have h1 : (volume (Metric.ball (0 : Euc d) (Rm m - 1))).toReal =
          ∫ u : Euc d, (Metric.ball (0 : Euc d) (Rm m - 1)).indicator (fun _ => (1 : ℝ)) u ∂volume := by
        rw [integral_indicator Metric.isOpen_ball.measurableSet, setIntegral_const, smul_eq_mul, mul_one]; rfl
      rw [h1]
      have hint_ind : Integrable ((Metric.ball (0 : Euc d) (Rm m - 1)).indicator fun _ => (1 : ℝ)) volume :=
        (integrableOn_const (by exact measure_ball_lt_top.ne)).integrable_indicator Metric.isOpen_ball.measurableSet
      refine integral_mono hint_ind (radialBump_integrable (by linarith)) fun u => ?_
      by_cases hu : u ∈ Metric.ball (0 : Euc d) (Rm m - 1)
      · rw [Set.indicator_of_mem hu]; rw [Metric.mem_ball, dist_zero_right] at hu
        exact (radialBump_eq_one (by linarith) hu.le).ge
      · rw [Set.indicator_of_notMem hu]; exact radialBump_nonneg _ _ _
    calc ((Rm m - 1) / Rm m) ^ d
        = (volume (Metric.ball (0 : Euc d) (Rm m - 1))).toReal / (volume (Metric.ball (0 : Euc d) (Rm m))).toReal := by
          rw [volume_ball_euc (0 : Euc d) (by linarith [hRm_gt1 m]), volume_ball_euc (0 : Euc d) hRm_pos, div_pow]
          field_simp [hV₁_pos.ne', (pow_ne_zero d hRm_pos.ne')]
      _ ≤ _ := div_le_div_of_nonneg_right hmono hvol_pos.le
  have hrad_low_tend : Tendsto (fun m : ℕ => ((Rm m - 1) / Rm m) ^ d) atTop (nhds 1) := by
    have h1 : Tendsto (fun m : ℕ => 1 - 1 / Rm m) atTop (nhds (1 - 0)) :=
      tendsto_const_nhds.sub ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hRm_tend)
    rw [sub_zero] at h1
    have h2 := h1.pow d; rw [one_pow] at h2
    refine h2.congr fun m => ?_
    have hRm_pos : 0 < Rm m := by linarith [hRm_gt1 m]
    congr 1; field_simp [hRm_pos.ne']
  have hint_ev_ge : ∀ᶠ m : ℕ in atTop, 1 + c₀ / 2 ≤ ∫ ω, fm m ω ∂(P : Measure (Cfg d)) := by
    have hsum_tend := hgrid_term_tend.add hrad_low_tend
    filter_upwards [hsum_tend.eventually (lt_mem_nhds (by linarith : 1 + c₀ / 2 < c₀ + 1))] with m hm
    rw [(hfm_int m).2, add_div]
    linarith [hrad_term_ge m]
  -- Uniform upper bound `M_bd` and pointwise `limsup ≤ 1` for `fm m ω` on `HasUnimodularHull Λ ω`!
  let M_bd : ℝ := ((1 + r_even / 2) / (r_even / 2)) ^ d / (volume (Metric.ball (0 : Euc d) 1)).toReal + 2
  have hM_gt2 : 2 < M_bd := by
    dsimp [M_bd]
    have hpos_t : 0 < ((1 + r_even / 2) / (r_even / 2)) ^ d / (volume (Metric.ball (0 : Euc d) 1)).toReal := by positivity
    linarith
  have hfm_le_M : ∀ ω : Cfg d, HasUnimodularHull Λ ω → ∀ m : ℕ, fm m ω ≤ M_bd := by
    intro ω hω m
    rcases hω with ⟨hsh, u₀, L, hu₀, hsub, hgen, heven⟩
    have hgb := hgrid_bound ω ⟨hsh, u₀, L, hu₀, hsub, hgen, heven⟩ m u₀ L hu₀ hsub heven
    have hRm_pos : 0 < Rm m := by linarith [hRm_gt1 m]
    have hvol_pos : 0 < (volume (Metric.ball (0 : Euc d) (Rm m))).toReal := by
      rw [volume_ball_euc (0 : Euc d) hRm_pos]; positivity
    let Lat : Set (Euc d) := { x : Euc d | ∃ n : Fin d → ℤ, x = u₀ + L.point n }
    have hLat_sep : ∀ x ∈ Lat, ∀ y ∈ Lat, x ≠ y → r_even ≤ ‖x - y‖ := by
      rintro _ ⟨n₁, rfl⟩ _ ⟨n₂, rfl⟩ hne
      have hn : n₁ - n₂ ≠ 0 := fun h0 => hne (by rw [sub_eq_zero.mp h0])
      have hdiff : (u₀ + L.point n₁) - (u₀ + L.point n₂) = L.point (n₁ - n₂) := by
        rw [ul_point_sub]; abel
      rw [hdiff]; exact even_integral_min_dist L heven hn
    have hLat_fin : (Lat ∩ Metric.closedBall (0 : Euc d) (Rm m)).Finite := by
      by_contra hinf
      let C_cap : ℕ := Nat.ceil (((Rm m + r_even / 2) / (r_even / 2)) ^ d) + 1
      rcases Set.Infinite.exists_subset_card_eq hinf C_cap with ⟨S, hS_sub, hS_card⟩
      have hbd := separated_ball_card_le (S := S) hRm_pos.le hr_even_pos
        (fun x hx => by simpa [Metric.mem_closedBall, dist_zero_right] using (hS_sub hx).2)
        (fun x hx y hy hxy => hLat_sep x (hS_sub hx).1 y (hS_sub hy).1 hxy)
      rw [hS_card] at hbd
      have hc : (((Rm m + r_even / 2) / (r_even / 2)) ^ d) < (C_cap : ℝ) := by
        dsimp [C_cap]; push_cast; linarith [Nat.le_ceil (((Rm m + r_even / 2) / (r_even / 2)) ^ d)]
      linarith
    have hcard := separated_ball_card_le (S := hLat_fin.toFinset) hRm_pos.le hr_even_pos
      (fun u hu => by simpa [Metric.mem_closedBall, dist_zero_right] using (hLat_fin.mem_toFinset.mp hu).2)
      (fun u hu v hv huv => hLat_sep u (hLat_fin.mem_toFinset.mp hu).1 v (hLat_fin.mem_toFinset.mp hv).1 huv)
    rw [← Set.ncard_eq_toFinset_card _ hLat_fin] at hcard
    have hcard_div : ((Lat ∩ Metric.closedBall (0 : Euc d) (Rm m)).ncard : ℝ) /
        (volume (Metric.ball (0 : Euc d) (Rm m))).toReal ≤ M_bd := by
      rw [volume_ball_euc (0 : Euc d) hRm_pos]
      have hpow_eq : ((Rm m + r_even / 2) / (r_even / 2)) ^ d =
          ((1 + r_even / (2 * Rm m)) / (r_even / 2)) ^ d * (Rm m) ^ d := by
        rw [← mul_pow]; congr 1; field_simp [hRm_pos.ne', hr_even_pos.ne']
      rw [hpow_eq] at hcard
      have hratio : r_even / (2 * Rm m) ≤ r_even / 2 :=
        div_le_div_of_nonneg_left hr_even_pos.le two_pos (by linarith [hRm_gt1 m])
      have hle_M : ((1 + r_even / (2 * Rm m)) / (r_even / 2)) ^ d / (volume (Metric.ball (0 : Euc d) 1)).toReal ≤ M_bd := by
        have h1 : ((1 + r_even / (2 * Rm m)) / (r_even / 2)) ^ d ≤ ((1 + r_even / 2) / (r_even / 2)) ^ d :=
          pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right (by linarith) (by positivity)) d
        have h2 := div_le_div_of_nonneg_right h1 hV₁_pos.le
        dsimp [M_bd]; linarith
      calc _ ≤ (((1 + r_even / (2 * Rm m)) / (r_even / 2)) ^ d * (Rm m) ^ d) /
              ((volume (Metric.ball (0 : Euc d) 1)).toReal * (Rm m) ^ d) :=
            div_le_div_of_nonneg_right hcard (by positivity)
        _ = ((1 + r_even / (2 * Rm m)) / (r_even / 2)) ^ d / (volume (Metric.ball (0 : Euc d) 1)).toReal := by
            field_simp [hV₁_pos.ne', (pow_ne_zero d hRm_pos.ne')]
        _ ≤ M_bd := hle_M
    exact (div_le_div_of_nonneg_right hgb hvol_pos.le).trans hcard_div
  -- Reverse Fatou on `F m ω := ENNReal.ofReal (M_bd - fm m ω)`!
  let F : ℕ → Cfg d → ℝ≥0∞ := fun m ω => ENNReal.ofReal (M_bd - fm m ω)
  have hF_meas : ∀ m : ℕ, AEMeasurable (F m) (P : Measure (Cfg d)) := fun m =>
    ((integrable_const M_bd).sub (hfm_int m).1).aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hfatou := lintegral_liminf_le' (μ := (P : Measure (Cfg d))) (u := (atTop : Filter ℕ)) hF_meas
  have hF_eval : ∀ m : ℕ, (∫⁻ ω, F m ω ∂(P : Measure (Cfg d))) =
      ENNReal.ofReal (M_bd - ∫ ω, fm m ω ∂(P : Measure (Cfg d))) := fun m => by
    have hsub_int : Integrable (fun ω => M_bd - fm m ω) (P : Measure (Cfg d)) :=
      (integrable_const M_bd).sub (hfm_int m).1
    have hnn : ∀ᵐ ω ∂(P : Measure (Cfg d)), 0 ≤ M_bd - fm m ω :=
      hhull.mono fun ω hω => sub_nonneg.mpr (hfm_le_M ω hω m)
    rw [← ofReal_integral_eq_lintegral_ofReal hsub_int hnn,
      integral_sub (integrable_const M_bd) (hfm_int m).1, integral_const, probReal_univ, one_smul]
  simp_rw [hF_eval] at hfatou
  have hliminf_rhs_le : liminf (fun m : ℕ => ENNReal.ofReal (M_bd - ∫ ω, fm m ω ∂(P : Measure (Cfg d)))) atTop ≤
      ENNReal.ofReal (M_bd - (1 + c₀ / 2)) := by
    refine liminf_le_of_le (by isBoundedDefault) fun b hb => ?_
    obtain ⟨m, hm1, hm2⟩ := (hb.and hint_ev_ge).exists
    exact hm1.trans (ENNReal.ofReal_le_ofReal (by linarith))
  have hpt_ge : ∀ᵐ ω ∂(P : Measure (Cfg d)), ENNReal.ofReal (M_bd - 1) ≤ liminf (fun m => F m ω) atTop := by
    filter_upwards [hhull] with ω hω
    rcases hω with ⟨hsh, u₀, L, hu₀, hsub, hgen, heven⟩
    have hdet_ne : L.basis.det ≠ 0 := fun h0 => by
      have := L.det_abs_one; rw [h0, abs_zero] at this; norm_num at this
    have hlat_tend := (lattice_ball_count_tendsto L.basis hdet_ne u₀).comp hRm_tend
    rw [L.det_abs_one, inv_one] at hlat_tend
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    have hε_pos : 0 < (ε : ℝ) := NNReal.coe_pos.mpr hε
    have hle : ENNReal.ofReal (M_bd - (1 + (ε : ℝ))) ≤ liminf (fun m => F m ω) atTop := by
      refine le_liminf_of_le (by isBoundedDefault) ?_
      filter_upwards [hlat_tend.eventually (gt_mem_nhds (by linarith : (1 : ℝ) < 1 + (ε : ℝ)))] with m hm
      have hgb := hgrid_bound ω ⟨hsh, u₀, L, hu₀, hsub, hgen, heven⟩ m u₀ L hu₀ hsub heven
      have hRm_pos : 0 < Rm m := by linarith [hRm_gt1 m]
      have hvol_pos : 0 < (volume (Metric.ball (0 : Euc d) (Rm m))).toReal := by
        rw [volume_ball_euc (0 : Euc d) hRm_pos]; positivity
      have hfm_le : fm m ω ≤ 1 + (ε : ℝ) := (div_le_div_of_nonneg_right hgb hvol_pos.le).trans hm.le
      exact ENNReal.ofReal_le_ofReal (by linarith)
    calc ENNReal.ofReal (M_bd - 1)
        ≤ ENNReal.ofReal ((M_bd - (1 + (ε : ℝ))) + (ε : ℝ)) := ENNReal.ofReal_le_ofReal (by linarith)
      _ ≤ ENNReal.ofReal (M_bd - (1 + (ε : ℝ))) + ENNReal.ofReal (ε : ℝ) := ENNReal.ofReal_add_le
      _ ≤ liminf (fun m => F m ω) atTop + (ε : ℝ≥0∞) := by rw [ENNReal.ofReal_coe_nnreal]; exact add_le_add hle le_rfl
  have hcontra : ENNReal.ofReal (M_bd - 1) ≤ ENNReal.ofReal (M_bd - (1 + c₀ / 2)) := by
    calc ENNReal.ofReal (M_bd - 1)
        = ∫⁻ _ω, ENNReal.ofReal (M_bd - 1) ∂(P : Measure (Cfg d)) := by rw [lintegral_const, measure_univ, mul_one]
      _ ≤ ∫⁻ ω, liminf (fun m => F m ω) atTop ∂(P : Measure (Cfg d)) := lintegral_mono_ae hpt_ge
      _ ≤ liminf (fun m => ENNReal.ofReal (M_bd - ∫ ω, fm m ω ∂(P : Measure (Cfg d)))) atTop := hfatou
      _ ≤ ENNReal.ofReal (M_bd - (1 + c₀ / 2)) := hliminf_rhs_le
  have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hcontra
  by_cases hneg : M_bd - (1 + c₀ / 2) ≤ 0
  · rw [ENNReal.toReal_ofReal (by linarith), ENNReal.ofReal_of_nonpos hneg, ENNReal.toReal_zero] at hto
    linarith
  · push Not at hneg
    rw [ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal hneg.le] at hto
    linarith

/-! ### Part 3: Uniqueness `L.IsIsometric Λ` `P`-a.s. (Lemma 6.4) -/

/-- General uniqueness step for `d ∈ {8, 24}` given `GaussianPeriodicUniqueness Λ`. -/
private lemma weak_limit_theta_eq_of_uniq {d m : ℕ} (Λ : UnitLattice d) (M : HomogeneousManifold d m)
    (hd : 2 ≤ d) (hU : GaussianPeriodicUniqueness Λ) (X : ∀ N : ℕ, Config M.carrier N)
    (hsat : ∀ t : ℝ, 0 < t → Tendsto (fun N : ℕ => gaussH M.vol d (X N).1 t) atTop (nhds (Λ.thetaSeries t)))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {P : ProbabilityMeasure (Cfg d)}
    (htend : Tendsto (fun j => cloudMeasure M (X (φ j))) atTop (nhds P))
    (hfull : ∀ᵐ ω ∂(P : Measure (Cfg d)), HasFullLattice Λ ω) :
    ∀ᵐ ω ∂(P : Measure (Cfg d)),
      ∃ (_hsh : IsShellCloud Λ ω) (u₀ : Euc d) (L : UnitLattice d),
        cloudSupp ω = { x : Euc d | ∃ n : Fin d → ℤ, x = u₀ + L.point n } ∧
        L.thetaSeries 1 = Λ.thetaSeries 1 := by
  let gR : ℕ → ℝ → ℝ := fun R r => Real.exp (-Real.pi * r ^ 2) * cut1D ((R : ℝ) + 2) |r|
  have hgR_cont : ∀ R : ℕ, Continuous (gR R) := fun R =>
    (Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2))).mul
      (continuous_const.max (continuous_const.min (continuous_const.sub continuous_abs)))
  have hgR_nn : ∀ R r, 0 ≤ gR R r := fun R r =>
    mul_nonneg (Real.exp_pos _).le (le_max_left _ _)
  have hgR_supp : ∀ (R : ℕ) (r : ℝ), ((R : ℝ) + 2) ≤ r → gR R r = 0 := fun R r hr => by
    dsimp [gR, cut1D]
    have habs : ((R : ℝ) + 2) ≤ |r| := hr.trans (le_abs_self r)
    have : min (1 : ℝ) ((R : ℝ) + 2 - |r|) ≤ 0 := (min_le_right _ _).trans (by linarith)
    rw [max_eq_left this, mul_zero]
  have hgR_le_exp : ∀ R r, gR R r ≤ Real.exp (-Real.pi * r ^ 2) := fun R r => by
    dsimp [gR, cut1D]
    have h1 : max (0 : ℝ) (min 1 ((R : ℝ) + 2 - |r|)) ≤ 1 := max_le zero_le_one (min_le_left _ _)
    nlinarith [Real.exp_pos (-Real.pi * r ^ 2)]
  have hV₁_pos := volume_unitBall_euc_pos d
  let wM : ℕ → Euc d → ℝ := fun M_r => radialBump ((M_r : ℝ) + 1) ((M_r : ℝ) + 2)
  have hI_wM_pos : ∀ M_r : ℕ, 0 < ∫ u : Euc d, wM M_r u ∂volume := fun M_r => by
    have h1 : (volume (Metric.ball (0 : Euc d) ((M_r : ℝ) + 1))).toReal ≤ ∫ u : Euc d, wM M_r u ∂volume := by
      have hEq : (volume (Metric.ball (0 : Euc d) ((M_r : ℝ) + 1))).toReal =
          ∫ u : Euc d, (Metric.ball (0 : Euc d) ((M_r : ℝ) + 1)).indicator (fun _ => (1 : ℝ)) u ∂volume := by
        rw [integral_indicator Metric.isOpen_ball.measurableSet, setIntegral_const, smul_eq_mul, mul_one]; rfl
      rw [hEq]
      have hint : Integrable ((Metric.ball (0 : Euc d) ((M_r : ℝ) + 1)).indicator fun _ => (1 : ℝ)) volume :=
        (integrableOn_const (C := (1 : ℝ)) (hs := measure_ball_lt_top.ne)).integrable_indicator Metric.isOpen_ball.measurableSet
      refine integral_mono hint (radialBump_integrable (by linarith)) fun u => ?_
      by_cases hu : u ∈ Metric.ball (0 : Euc d) ((M_r : ℝ) + 1)
      · rw [Set.indicator_of_mem hu]; rw [Metric.mem_ball, dist_zero_right] at hu
        exact (radialBump_eq_one (by linarith) hu.le).ge
      · rw [Set.indicator_of_notMem hu]; exact radialBump_nonneg _ _ _
    have hvol_pos : 0 < (volume (Metric.ball (0 : Euc d) ((M_r : ℝ) + 1))).toReal := by
      rw [volume_ball_euc (0 : Euc d) (by positivity)]; positivity
    linarith
  -- Measurable family `ψ R ω := liminf_{M_r} ⨆_K Φ R M_r K ω`
  let Φ : ℕ → ℕ → ℕ → Cfg d → ℝ≥0∞ := fun R M_r K ω =>
    ENNReal.ofReal ((∑ k₁ ∈ Finset.range K, ∑ k₂ ∈ Finset.range K,
      if k₁ = k₂ then (0 : ℝ) else
        extCont (wM M_r) (ω k₁) *
          extCont (radialBump ((M_r : ℝ) + 2 + ((R : ℝ) + 2) + 1) ((M_r : ℝ) + 2 + ((R : ℝ) + 2) + 2)) (ω k₂) *
          gR R ‖stereoInv (ω k₁) - stereoInv (ω k₂)‖) /
      (∫ u : Euc d, wM M_r u ∂volume))
  have hΦ_meas : ∀ R M_r K, Measurable (Φ R M_r K) := fun R M_r K => by
    refine ENNReal.measurable_ofReal.comp (Measurable.div_const ?_ _)
    refine Finset.measurable_sum _ fun k₁ _ => Finset.measurable_sum _ fun k₂ _ => ?_
    split_ifs
    · exact measurable_const
    · have hc1 : Measurable (fun ω : Cfg d => extCont (wM M_r) (ω k₁)) :=
        (continuous_extCont (radialBump_continuous ((M_r : ℝ) + 1) ((M_r : ℝ) + 2)) ⟨(M_r : ℝ) + 2, by positivity, fun u hu => radialBump_eq_zero (by linarith) hu⟩).measurable.comp (measurable_pi_apply k₁)
      have hc2 : Measurable (fun ω : Cfg d => extCont (radialBump ((M_r : ℝ) + 2 + ((R : ℝ) + 2) + 1) ((M_r : ℝ) + 2 + ((R : ℝ) + 2) + 2)) (ω k₂)) :=
        (continuous_extCont (radialBump_continuous ((M_r : ℝ) + 2 + ((R : ℝ) + 2) + 1) ((M_r : ℝ) + 2 + ((R : ℝ) + 2) + 2)) ⟨(M_r : ℝ) + 2 + ((R : ℝ) + 2) + 2, by positivity, fun u hu => radialBump_eq_zero (by linarith) hu⟩).measurable.comp (measurable_pi_apply k₂)
      have hc3 : Measurable (fun ω : Cfg d => gR R ‖stereoInv (ω k₁) - stereoInv (ω k₂)‖) :=
        (hgR_cont R).measurable.comp (continuous_norm.measurable.comp
          (((measurable_stereoInv d).comp (measurable_pi_apply k₁)).sub
            ((measurable_stereoInv d).comp (measurable_pi_apply k₂))))
      exact (hc1.mul hc2).mul hc3
  let Ψ : ℕ → ℕ → Cfg d → ℝ≥0∞ := fun R M_r ω => ⨆ K : ℕ, Φ R M_r K ω
  let ψ : ℕ → Cfg d → ℝ≥0∞ := fun R ω => liminf (fun M_r => Ψ R M_r ω) atTop
  have hψ_meas : ∀ R, AEMeasurable (ψ R) (P : Measure (Cfg d)) := fun R =>
    AEMeasurable.liminf fun M_r => (Measurable.iSup fun K => hΦ_meas R M_r K).aemeasurable
  have hψ_int_le : ∀ R : ℕ, (∫⁻ ω, ψ R ω ∂(P : Measure (Cfg d))) ≤
      ENNReal.ofReal (∑' n : Fin d → ℤ, if n = 0 then 0 else gR R ‖Λ.point n‖) := fun R => by
    let T₀ : ℝ := (R : ℝ) + 2
    have hΦ_int_le : ∀ M_r K, (∫⁻ ω, Φ R M_r K ω ∂(P : Measure (Cfg d))) ≤
        ENNReal.ofReal (∑' n : Fin d → ℤ, if n = 0 then 0 else gR R ‖Λ.point n‖) := fun M_r K => by
      have hps := weak_limit_pair_sum_le Λ M hd X hsat hφ htend (wM M_r)
        (radialBump_continuous _ _) (radialBump_nonneg _ _) (radialBump_radial _ _)
        ((M_r : ℝ) + 2) (by positivity) (fun u hu => radialBump_eq_zero (by linarith) hu)
        (gR R) (hgR_cont R) (hgR_nn R) T₀ (by dsimp [T₀]; positivity) (hgR_supp R) K
      have hnn : ∀ (ω : Cfg d), 0 ≤ (∑ k₁ ∈ Finset.range K, ∑ k₂ ∈ Finset.range K,
          if k₁ = k₂ then (0 : ℝ) else
            extCont (wM M_r) (ω k₁) * extCont (radialBump ((M_r : ℝ) + 2 + T₀ + 1) ((M_r : ℝ) + 2 + T₀ + 2)) (ω k₂) *
              gR R ‖stereoInv (ω k₁) - stereoInv (ω k₂)‖) /
          (∫ u : Euc d, wM M_r u ∂volume) := fun ω =>
        div_nonneg (Finset.sum_nonneg fun k₁ _ => Finset.sum_nonneg fun k₂ _ => by
          split_ifs
          · exact le_rfl
          · exact mul_nonneg (mul_nonneg (extCont_radialBump_nonneg _ _ _)
              (extCont_radialBump_nonneg _ _ _)) (hgR_nn R _))
          (hI_wM_pos M_r).le
      have hint_K : Integrable (fun ω : Cfg d =>
          (∑ k₁ ∈ Finset.range K, ∑ k₂ ∈ Finset.range K,
            if k₁ = k₂ then (0 : ℝ) else
              extCont (wM M_r) (ω k₁) * extCont (radialBump ((M_r : ℝ) + 2 + T₀ + 1) ((M_r : ℝ) + 2 + T₀ + 2)) (ω k₂) *
                gR R ‖stereoInv (ω k₁) - stereoInv (ω k₂)‖) /
          (∫ u : Euc d, wM M_r u ∂volume)) (P : Measure (Cfg d)) := by
        have hmeas_f : Measurable (fun ω : Cfg d =>
            (∑ k₁ ∈ Finset.range K, ∑ k₂ ∈ Finset.range K,
              if k₁ = k₂ then (0 : ℝ) else
                extCont (wM M_r) (ω k₁) * extCont (radialBump ((M_r : ℝ) + 2 + T₀ + 1) ((M_r : ℝ) + 2 + T₀ + 2)) (ω k₂) *
                  gR R ‖stereoInv (ω k₁) - stereoInv (ω k₂)‖) /
            (∫ u : Euc d, wM M_r u ∂volume)) := by
          refine Measurable.div_const ?_ _
          refine Finset.measurable_sum _ fun k₁ _ => Finset.measurable_sum _ fun k₂ _ => ?_
          split_ifs
          · exact measurable_const
          · have hc1 : Measurable (fun ω : Cfg d => extCont (wM M_r) (ω k₁)) :=
              (continuous_extCont (radialBump_continuous ((M_r : ℝ) + 1) ((M_r : ℝ) + 2)) ⟨(M_r : ℝ) + 2, by positivity, fun u hu => radialBump_eq_zero (by linarith) hu⟩).measurable.comp (measurable_pi_apply k₁)
            have hc2 : Measurable (fun ω : Cfg d => extCont (radialBump ((M_r : ℝ) + 2 + T₀ + 1) ((M_r : ℝ) + 2 + T₀ + 2)) (ω k₂)) :=
              (continuous_extCont (radialBump_continuous ((M_r : ℝ) + 2 + T₀ + 1) ((M_r : ℝ) + 2 + T₀ + 2)) ⟨(M_r : ℝ) + 2 + T₀ + 2, by positivity, fun u hu => radialBump_eq_zero (by linarith) hu⟩).measurable.comp (measurable_pi_apply k₂)
            have hc3 : Measurable (fun ω : Cfg d => gR R ‖stereoInv (ω k₁) - stereoInv (ω k₂)‖) :=
              (hgR_cont R).measurable.comp (continuous_norm.measurable.comp
                (((measurable_stereoInv d).comp (measurable_pi_apply k₁)).sub
                  ((measurable_stereoInv d).comp (measurable_pi_apply k₂))))
            exact (hc1.mul hc2).mul hc3
        refine (integrable_const (((K : ℝ) ^ 2) / (∫ u : Euc d, wM M_r u ∂volume))).mono'
          hmeas_f.aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (hnn ω)]
        refine div_le_div_of_nonneg_right ?_ (hI_wM_pos M_r).le
        calc _ ≤ ∑ _k₁ ∈ Finset.range K, ∑ _k₂ ∈ Finset.range K, (1 : ℝ) :=
              Finset.sum_le_sum fun k₁ _ => Finset.sum_le_sum fun k₂ _ => by
                split_ifs
                · exact zero_le_one
                · have h1 : extCont (wM M_r) (ω k₁) ≤ 1 := extCont_radialBump_le_one _ _ _
                  have h2 : extCont (radialBump ((M_r : ℝ) + 2 + T₀ + 1) ((M_r : ℝ) + 2 + T₀ + 2)) (ω k₂) ≤ 1 :=
                    extCont_radialBump_le_one _ _ _
                  have h3 : gR R ‖stereoInv (ω k₁) - stereoInv (ω k₂)‖ ≤ 1 :=
                    (hgR_le_exp R _).trans (Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos, sq_nonneg ‖stereoInv (ω k₁) - stereoInv (ω k₂)‖]))
                  have h1nn : 0 ≤ extCont (wM M_r) (ω k₁) := extCont_radialBump_nonneg _ _ _
                  have h2nn : 0 ≤ extCont (radialBump ((M_r : ℝ) + 2 + T₀ + 1) ((M_r : ℝ) + 2 + T₀ + 2)) (ω k₂) :=
                    extCont_radialBump_nonneg _ _ _
                  have h12 : extCont (wM M_r) (ω k₁) * extCont (radialBump ((M_r : ℝ) + 2 + T₀ + 1) ((M_r : ℝ) + 2 + T₀ + 2)) (ω k₂) ≤ 1 := by
                    calc _ ≤ 1 * 1 := mul_le_mul h1 h2 h2nn zero_le_one
                      _ = 1 := one_mul 1
                  calc _ ≤ 1 * 1 := mul_le_mul h12 h3 (hgR_nn R _) zero_le_one
                    _ = 1 := one_mul 1
          _ = (K : ℝ) ^ 2 := by simp [sq]
      rw [← ofReal_integral_eq_lintegral_ofReal hint_K (Eventually.of_forall hnn), integral_div]
      exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ (hI_wM_pos M_r)).mpr (by linarith))
    have hΨ_int_le : ∀ M_r, (∫⁻ ω, Ψ R M_r ω ∂(P : Measure (Cfg d))) ≤
        ENNReal.ofReal (∑' n : Fin d → ℤ, if n = 0 then 0 else gR R ‖Λ.point n‖) := fun M_r => by
      have hmono : Monotone (Φ R M_r) := fun K₁ K₂ hle ω => by
        apply ENNReal.ofReal_le_ofReal
        refine div_le_div_of_nonneg_right ?_ (hI_wM_pos M_r).le
        have hterm_nn : ∀ k₁ k₂, 0 ≤ (if k₁ = k₂ then (0 : ℝ) else
            extCont (wM M_r) (ω k₁) * extCont (radialBump ((M_r : ℝ) + 2 + T₀ + 1) ((M_r : ℝ) + 2 + T₀ + 2)) (ω k₂) *
              gR R ‖stereoInv (ω k₁) - stereoInv (ω k₂)‖) := fun k₁ k₂ => by
          split_ifs
          · exact le_rfl
          · exact mul_nonneg (mul_nonneg (extCont_radialBump_nonneg _ _ _)
              (extCont_radialBump_nonneg _ _ _)) (hgR_nn R _)
        calc _ ≤ ∑ k₁ ∈ Finset.range K₁, ∑ k₂ ∈ Finset.range K₂, _ :=
              Finset.sum_le_sum fun k₁ _ => Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hle) fun k₂ _ _ => hterm_nn k₁ k₂
          _ ≤ ∑ k₁ ∈ Finset.range K₂, ∑ k₂ ∈ Finset.range K₂, _ :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hle) fun k₁ _ _ =>
                Finset.sum_nonneg fun k₂ _ => hterm_nn k₁ k₂
      rw [lintegral_iSup (fun K => hΦ_meas R M_r K) hmono]
      exact iSup_le fun K => hΦ_int_le M_r K
    have hfatou_M := lintegral_liminf_le' (μ := (P : Measure (Cfg d))) (u := (atTop : Filter ℕ))
      (fun M_r => (Measurable.iSup fun K => hΦ_meas R M_r K).aemeasurable)
    refine hfatou_M.trans (liminf_le_of_le (by isBoundedDefault) fun b hb => ?_)
    obtain ⟨M_r, hM_r⟩ := hb.exists
    exact hM_r.trans (hΨ_int_le M_r)
  -- Pointwise lower bound on `HasFullLattice Λ ω`: `ENNReal.ofReal (∑'_{n ≠ 0} gR R ‖L.point n‖) ≤ ψ R ω`!
  have hψ_ge : ∀ (ω : Cfg d) (hsh : IsShellCloud Λ ω) (u₀ : Euc d) (L : UnitLattice d),
      cloudSupp ω = { x : Euc d | ∃ n : Fin d → ℤ, x = u₀ + L.point n } →
      ∀ R : ℕ, ENNReal.ofReal (∑' n : Fin d → ℤ, if n = 0 then 0 else gR R ‖L.point n‖) ≤ ψ R ω := by
    intro ω hsh u₀ L hsupp R
    let T₀ : ℝ := (R : ℝ) + 2
    let S_L : ℝ := ∑' n : Fin d → ℤ, if n = 0 then 0 else gR R ‖L.point n‖
    have hSL_nn : 0 ≤ S_L := tsum_nonneg fun n => by
      split_ifs
      · exact le_rfl
      · exact hgR_nn R _
    have hdet_ne : L.basis.det ≠ 0 := fun h0 => by
      have := L.det_abs_one; rw [h0, abs_zero] at this; norm_num at this
    have hPsi_ge : ∀ M_r : ℕ,
        ENNReal.ofReal ((((cloudSupp ω ∩ Metric.closedBall (0 : Euc d) ((M_r : ℝ) + 1)).ncard : ℝ) /
          (volume (Metric.ball (0 : Euc d) ((M_r : ℝ) + 2))).toReal) * S_L) ≤ Ψ R M_r ω := fun M_r => by
      rcases hsh.2.1 (Nat.ceil ((M_r : ℝ) + 2 + T₀ + 2)) with ⟨K, hK⟩
      refine le_trans ?_ (le_iSup (fun K' => Φ R M_r K' ω) K)
      apply ENNReal.ofReal_le_ofReal
      have hI_le : (∫ u : Euc d, wM M_r u ∂volume) ≤ (volume (Metric.ball (0 : Euc d) ((M_r : ℝ) + 2))).toReal := by
        have hEq : (volume (Metric.ball (0 : Euc d) ((M_r : ℝ) + 2))).toReal =
            ∫ u : Euc d, (Metric.ball (0 : Euc d) ((M_r : ℝ) + 2)).indicator (fun _ => (1 : ℝ)) u ∂volume := by
          rw [integral_indicator Metric.isOpen_ball.measurableSet, setIntegral_const, smul_eq_mul, mul_one]; rfl
        rw [hEq]
        have hint : Integrable ((Metric.ball (0 : Euc d) ((M_r : ℝ) + 2)).indicator fun _ => (1 : ℝ)) volume :=
          (integrableOn_const (C := (1 : ℝ)) (hs := measure_ball_lt_top.ne)).integrable_indicator Metric.isOpen_ball.measurableSet
        refine integral_mono (radialBump_integrable (by linarith)) hint fun u => ?_
        by_cases hu : u ∈ Metric.ball (0 : Euc d) ((M_r : ℝ) + 2)
        · rw [Set.indicator_of_mem hu]; exact radialBump_le_one _ _ _
        · rw [Set.indicator_of_notMem hu]; rw [Metric.mem_ball, dist_zero_right, not_lt] at hu
          dsimp only [wM]; rw [radialBump_eq_zero (by linarith) hu]
      have hwin : ∀ k₁ : ℕ, ω k₁ ≠ northPole d → ‖stereoInv (ω k₁)‖ ≤ (M_r : ℝ) + 1 →
          k₁ < K ∧
          (∑ k₂ ∈ Finset.range K, if k₁ = k₂ then (0 : ℝ) else
            extCont (radialBump ((M_r : ℝ) + 2 + T₀ + 1) ((M_r : ℝ) + 2 + T₀ + 2)) (ω k₂) *
              gR R ‖stereoInv (ω k₁) - stereoInv (ω k₂)‖) = S_L := by
        intro k₁ hnp₁ hnorm₁
        have hk₁_lt : k₁ < K := by
          by_contra hge; push Not at hge
          have h1 := lt_of_lt_of_le hK (hsh.1 K k₁ hge)
          have hT0_nn : (0 : ℝ) ≤ T₀ := by dsimp [T₀]; positivity
          have hceil : (M_r : ℝ) + 2 + T₀ + 2 ≤ (Nat.ceil ((M_r : ℝ) + 2 + T₀ + 2) : ℝ) := Nat.le_ceil _
          have h2 := (sphereLast_le_radThresh_iff (Nat.cast_nonneg _)).mpr ⟨hnp₁, by linarith⟩
          exact not_lt_of_ge h2 h1
        refine ⟨hk₁_lt, ?_⟩
        have hmem₁ : stereoInv (ω k₁) ∈ cloudSupp ω := ⟨k₁, hnp₁, rfl⟩
        rw [hsupp] at hmem₁; rcases hmem₁ with ⟨n₁, hn₁⟩
        have hL_inj : Function.Injective L.point := fun a b hab => by
          funext i
          have hmul : L.basis.mulVec (fun j => (a j : ℝ)) = L.basis.mulVec (fun j => (b j : ℝ)) := by
            have := congr_arg (EuclideanSpace.equiv (Fin d) ℝ) hab; simpa [UnitLattice.point] using this
          have hinv := congr_arg L.basis⁻¹.mulVec hmul
          rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
            Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet_ne), Matrix.one_mulVec, Matrix.one_mulVec] at hinv
          exact_mod_cast congr_fun hinv i
        have hu_inj : ∀ a b : ℕ, ω a ≠ northPole d → ω b ≠ northPole d →
            stereoInv (ω a) = stereoInv (ω b) → a = b := fun a b ha hb hab => by
          rcases unitLattice_rmin Λ with ⟨rm, hrm_pos, hrm⟩
          by_contra hne
          rcases hsh.2.2 a b hne ha hb with ⟨n, hn, hnorm⟩
          rw [hab, sub_self, norm_zero] at hnorm; linarith [hrm n hn]
        let S_idx : Finset ℕ := (Finset.range K).filter fun k₂ => k₂ ≠ k₁ ∧ ω k₂ ≠ northPole d ∧
          ‖stereoInv (ω k₁) - stereoInv (ω k₂)‖ < T₀
        have hchoose_n : ∀ k₂ ∈ S_idx, ∃ n : Fin d → ℤ, n ≠ 0 ∧ stereoInv (ω k₂) = u₀ + L.point (n₁ + n) := by
          intro k₂ hk₂
          have h2 := (Finset.mem_filter.mp hk₂).2
          have hm2 : stereoInv (ω k₂) ∈ cloudSupp ω := ⟨k₂, h2.2.1, rfl⟩
          rw [hsupp] at hm2; rcases hm2 with ⟨n₂, hn₂⟩
          refine ⟨n₂ - n₁, ?_, ?_⟩
          · intro h0
            have hn_eq : n₂ = n₁ := sub_eq_zero.mp h0
            exact h2.1 (hu_inj k₂ k₁ h2.2.1 hnp₁ (by rw [hn₂, hn₁, hn_eq]))
          · rw [hn₂, add_sub_cancel]
        choose toN htoN_ne htoN_eq using fun k₂ : S_idx => hchoose_n k₂.1 k₂.2
        let Nset : Finset (Fin d → ℤ) := S_idx.attach.image toN
        have hS_L_eq : S_L = ∑ n ∈ Nset, gR R ‖L.point n‖ := by
          dsimp [S_L]
          rw [tsum_eq_sum (s := Nset)]
          · refine Finset.sum_congr rfl fun n hn => ?_
            rcases Finset.mem_image.mp hn with ⟨k₂, _, rfl⟩
            simp [htoN_ne k₂]
          · intro n hn
            split_ifs with h0; · rfl
            apply hgR_supp R
            by_contra hlt; push Not at hlt
            have hmem_pt : u₀ + L.point (n₁ + n) ∈ cloudSupp ω := by rw [hsupp]; exact ⟨n₁ + n, rfl⟩
            rcases hmem_pt with ⟨k₂, hk₂_np, hk₂_eq⟩
            have hdiff_pt : stereoInv (ω k₁) - stereoInv (ω k₂) = -(L.point n) := by
              rw [hn₁, hk₂_eq, ul_point_add]; abel
            have hnorm_diff : ‖stereoInv (ω k₁) - stereoInv (ω k₂)‖ = ‖L.point n‖ := by rw [hdiff_pt, norm_neg]
            have hk₂_norm : ‖stereoInv (ω k₂)‖ ≤ (M_r : ℝ) + 1 + T₀ := by
              have htri := norm_add_le (stereoInv (ω k₂) - stereoInv (ω k₁)) (stereoInv (ω k₁))
              rw [sub_add_cancel, norm_sub_rev] at htri; linarith
            have hk₂_lt : k₂ < K := by
              by_contra hge; push Not at hge
              have h1 := lt_of_lt_of_le hK (hsh.1 K k₂ hge)
              have hceil : (M_r : ℝ) + 2 + T₀ + 2 ≤ (Nat.ceil ((M_r : ℝ) + 2 + T₀ + 2) : ℝ) := Nat.le_ceil _
              have h2 := (sphereLast_le_radThresh_iff (Nat.cast_nonneg _)).mpr ⟨hk₂_np, by linarith⟩
              exact not_lt_of_ge h2 h1
            have hk₂_ne : k₂ ≠ k₁ := by
              intro heq; subst heq; rw [sub_self, norm_zero] at hnorm_diff
              exact h0 (hL_inj (by rw [norm_eq_zero.mp hnorm_diff.symm, ul_point_zero]))
            have hk₂_in : k₂ ∈ S_idx :=
              Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk₂_lt, hk₂_ne, hk₂_np, by rwa [hnorm_diff]⟩
            have htoN_eq_n : toN ⟨k₂, hk₂_in⟩ = n := by
              have heq := (htoN_eq ⟨k₂, hk₂_in⟩).symm.trans hk₂_eq
              exact add_left_cancel (hL_inj (add_left_cancel heq))
            exact hn (Finset.mem_image.mpr ⟨⟨k₂, hk₂_in⟩, Finset.mem_attach _ _, htoN_eq_n⟩)
        rw [hS_L_eq]
        have hsum_lhs : (∑ k₂ ∈ Finset.range K, if k₁ = k₂ then (0 : ℝ) else
            extCont (radialBump ((M_r : ℝ) + 2 + T₀ + 1) ((M_r : ℝ) + 2 + T₀ + 2)) (ω k₂) *
              gR R ‖stereoInv (ω k₁) - stereoInv (ω k₂)‖) =
            ∑ k₂ ∈ S_idx, gR R ‖stereoInv (ω k₁) - stereoInv (ω k₂)‖ := by
          have hsub_idx : S_idx ⊆ Finset.range K := Finset.filter_subset _ _
          rw [← Finset.sum_subset hsub_idx]
          · refine Finset.sum_congr rfl fun k₂ hk₂ => ?_
            have h2 := (Finset.mem_filter.mp hk₂).2
            simp only [h2.1.symm, ↓reduceIte]
            have hk₂_norm : ‖stereoInv (ω k₂)‖ ≤ (M_r : ℝ) + 2 + T₀ + 1 := by
              have htri := norm_add_le (stereoInv (ω k₂) - stereoInv (ω k₁)) (stereoInv (ω k₁))
              rw [sub_add_cancel, norm_sub_rev] at htri; linarith
            have hχ1 : extCont (radialBump ((M_r : ℝ) + 2 + T₀ + 1) ((M_r : ℝ) + 2 + T₀ + 2)) (ω k₂) = 1 := by
              unfold extCont; simp only [h2.2.1, ↓reduceIte]
              exact radialBump_eq_one (by linarith) hk₂_norm
            rw [hχ1, one_mul]
          · intro k₂ hk₂ hnot
            split_ifs with heq; · rfl
            by_cases hnp₂ : ω k₂ = northPole d
            · rw [hnp₂, extCont_northPole, zero_mul]
            · have hge : T₀ ≤ ‖stereoInv (ω k₁) - stereoInv (ω k₂)‖ := by
                by_contra hlt; push Not at hlt
                exact hnot (Finset.mem_filter.mpr ⟨hk₂, Ne.symm heq, hnp₂, hlt⟩)
              rw [hgR_supp R _ hge, mul_zero]
        rw [hsum_lhs]
        rw [Finset.sum_image (by
          intro a _ b _ hab
          apply Subtype.ext
          exact hu_inj a.1 b.1 (Finset.mem_filter.mp a.2).2.2.1 (Finset.mem_filter.mp b.2).2.2.1
            ((htoN_eq a).trans (by rw [hab]; exact (htoN_eq b).symm)))]
        rw [← Finset.sum_attach S_idx]
        refine Finset.sum_congr rfl fun k₂ _ => ?_
        congr 1
        have hdiff_pt : stereoInv (ω k₁) - stereoInv (ω k₂.1) = -(L.point (toN k₂)) := by
          rw [hn₁, htoN_eq k₂, ul_point_add]; abel
        rw [hdiff_pt, norm_neg]
      let I_M : Finset ℕ := (Finset.range K).filter fun k₁ => ω k₁ ≠ northPole d ∧ ‖stereoInv (ω k₁)‖ ≤ (M_r : ℝ) + 1
      rcases unitLattice_rmin Λ with ⟨rm, hrm_pos, hrm⟩
      have hF := (isShellCloud_props hsh hrm_pos hrm).2.2.1 ((M_r : ℝ) + 1) (by positivity)
      have hI_card : I_M.card = (cloudSupp ω ∩ Metric.closedBall (0 : Euc d) ((M_r : ℝ) + 1)).ncard := by
        rw [Set.ncard_eq_toFinset_card _ hF]
        have himg : I_M.image (fun k => stereoInv (ω k)) = hF.toFinset := by
          ext u; rw [Finset.mem_image, Set.Finite.mem_toFinset]
          simp only [I_M, Finset.mem_filter, Finset.mem_range, Set.mem_inter_iff, cloudSupp,
            Set.mem_ofPred_eq, Metric.mem_closedBall, dist_zero_right]
          constructor
          · rintro ⟨k, ⟨_, hnp, hnorm⟩, rfl⟩; exact ⟨⟨k, hnp, rfl⟩, hnorm⟩
          · rintro ⟨⟨k, hnp, rfl⟩, hnorm⟩; exact ⟨k, ⟨(hwin k hnp hnorm).1, hnp, hnorm⟩, rfl⟩
        rw [← himg, Finset.card_image_of_injOn]
        intro k₁ hk₁ k₂ hk₂ heq
        dsimp only at heq
        by_contra hne
        rcases hsh.2.2 k₁ k₂ hne (Finset.mem_filter.mp hk₁).2.1 (Finset.mem_filter.mp hk₂).2.1 with ⟨n, hn, hnorm⟩
        rw [heq, sub_self, norm_zero] at hnorm; linarith [hrm n hn]
      have hnum_ge : (I_M.card : ℝ) * S_L ≤
          ∑ k₁ ∈ Finset.range K, ∑ k₂ ∈ Finset.range K,
            if k₁ = k₂ then (0 : ℝ) else
              extCont (wM M_r) (ω k₁) * extCont (radialBump ((M_r : ℝ) + 2 + T₀ + 1) ((M_r : ℝ) + 2 + T₀ + 2)) (ω k₂) *
                gR R ‖stereoInv (ω k₁) - stereoInv (ω k₂)‖ := by
        calc (I_M.card : ℝ) * S_L = ∑ _k₁ ∈ I_M, S_L := by simp
          _ = ∑ k₁ ∈ I_M, ∑ k₂ ∈ Finset.range K,
                if k₁ = k₂ then (0 : ℝ) else
                  extCont (wM M_r) (ω k₁) * extCont (radialBump ((M_r : ℝ) + 2 + T₀ + 1) ((M_r : ℝ) + 2 + T₀ + 2)) (ω k₂) *
                    gR R ‖stereoInv (ω k₁) - stereoInv (ω k₂)‖ := by
              refine Finset.sum_congr rfl fun k₁ hk₁ => ?_
              have h1 := (Finset.mem_filter.mp hk₁).2
              rw [← (hwin k₁ h1.1 h1.2).2]
              refine Finset.sum_congr rfl fun k₂ _ => ?_
              split_ifs
              · rfl
              · have hw1 : extCont (wM M_r) (ω k₁) = 1 := by
                  unfold extCont; simp only [h1.1, ↓reduceIte]
                  exact radialBump_eq_one (by linarith) h1.2
                rw [hw1, one_mul]
          _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun k₁ _ _ =>
              Finset.sum_nonneg fun k₂ _ => by
                split_ifs
                · exact le_rfl
                · exact mul_nonneg (mul_nonneg (extCont_radialBump_nonneg _ _ _)
                    (extCont_radialBump_nonneg _ _ _)) (hgR_nn R _)
      rw [← hI_card]
      calc ((I_M.card : ℝ) / (volume (Metric.ball (0 : Euc d) ((M_r : ℝ) + 2))).toReal) * S_L
          = ((I_M.card : ℝ) * S_L) / (volume (Metric.ball (0 : Euc d) ((M_r : ℝ) + 2))).toReal := by ring
        _ ≤ ((I_M.card : ℝ) * S_L) / (∫ u : Euc d, wM M_r u ∂volume) :=
            div_le_div_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) hSL_nn) (hI_wM_pos M_r) hI_le
        _ ≤ _ := div_le_div_of_nonneg_right hnum_ge (hI_wM_pos M_r).le
    have hdens_tend : Tendsto (fun M_r : ℕ =>
        (((cloudSupp ω ∩ Metric.closedBall (0 : Euc d) ((M_r : ℝ) + 1)).ncard : ℝ) /
          (volume (Metric.ball (0 : Euc d) ((M_r : ℝ) + 2))).toReal) * S_L)
        atTop (nhds S_L) := by
      have hlat := (lattice_ball_count_tendsto L.basis hdet_ne u₀).comp
        (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
      rw [L.det_abs_one, inv_one] at hlat
      have hrat : Tendsto (fun M_r : ℕ =>
          (volume (Metric.ball (0 : Euc d) ((M_r : ℝ) + 1))).toReal /
          (volume (Metric.ball (0 : Euc d) ((M_r : ℝ) + 2))).toReal) atTop (nhds 1) := by
        have h1 : Tendsto (fun M_r : ℕ => (1 - 1 / ((M_r : ℝ) + 2)) ^ d) atTop (nhds 1) := by
          have ha : Tendsto (fun M_r : ℕ => 1 - 1 / ((M_r : ℝ) + 2)) atTop (nhds (1 - 0)) :=
            tendsto_const_nhds.sub ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
              (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop))
          rw [sub_zero] at ha; simpa using ha.pow d
        refine h1.congr fun M_r => ?_
        have h2p : (0 : ℝ) < (M_r : ℝ) + 2 := by positivity
        rw [volume_ball_euc (0 : Euc d) (by positivity), volume_ball_euc (0 : Euc d) h2p]
        have h1' : ((M_r : ℝ) + 1) / ((M_r : ℝ) + 2) = 1 - 1 / ((M_r : ℝ) + 2) := by field_simp [h2p.ne']; ring
        rw [← h1', div_pow]; field_simp [hV₁_pos.ne', (pow_ne_zero d h2p.ne')]
      have hprod := (hlat.mul hrat).mul_const S_L
      rw [mul_one, one_mul] at hprod
      refine hprod.congr fun M_r => ?_
      rw [hsupp]
      have hset_eq : { x : Euc d | ∃ n : Fin d → ℤ, x = u₀ + L.point n } =
          { x : Euc d | ∃ n : Fin d → ℤ, x = u₀ + (EuclideanSpace.equiv (Fin d) ℝ).symm (L.basis.mulVec fun i => (n i : ℝ)) } := rfl
      rw [hset_eq]
      dsimp only [Function.comp_apply]
      have hvp1 : (0 : ℝ) < (volume (Metric.ball (0 : Euc d) ((M_r : ℝ) + 1))).toReal := by
        rw [volume_ball_euc (0 : Euc d) (by positivity)]; positivity
      have hvp2 : (0 : ℝ) < (volume (Metric.ball (0 : Euc d) ((M_r : ℝ) + 2))).toReal := by
        rw [volume_ball_euc (0 : Euc d) (by positivity)]; positivity
      field_simp [hvp1.ne', hvp2.ne']
    have hlim_en : Tendsto (fun M_r : ℕ => ENNReal.ofReal
        ((((cloudSupp ω ∩ Metric.closedBall (0 : Euc d) ((M_r : ℝ) + 1)).ncard : ℝ) /
          (volume (Metric.ball (0 : Euc d) ((M_r : ℝ) + 2))).toReal) * S_L))
        atTop (nhds (ENNReal.ofReal S_L)) :=
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp hdens_tend
    show ENNReal.ofReal S_L ≤ ψ R ω
    rw [← hlim_en.liminf_eq]
    exact liminf_le_liminf (Eventually.of_forall hPsi_ge) (by isBoundedDefault) (by isBoundedDefault)
  -- Convergence of `∑'_{n ≠ 0} gR R ‖L.point n‖ → L.thetaSeries 1 - 1` for every `UnitLattice d`
  have htheta_mono : ∀ (L : UnitLattice d),
      Tendsto (fun R : ℕ => ∑' n : Fin d → ℤ, if n = 0 then 0 else gR R ‖L.point n‖)
        atTop (nhds (L.thetaSeries 1 - 1)) := by
    intro L
    have hsumm_L : Summable (fun n : Fin d → ℤ => Real.exp (-Real.pi * 1 * ‖L.point n‖ ^ 2)) :=
      unitLattice_theta_summable L zero_lt_one
    have hsumm_nz : Summable (fun n : Fin d → ℤ => if n = 0 then (0 : ℝ) else Real.exp (-Real.pi * ‖L.point n‖ ^ 2)) :=
      Summable.of_nonneg_of_le (fun n => by
          split_ifs
          · exact le_rfl
          · exact (Real.exp_pos _).le)
        (fun n => by
          split_ifs
          · exact (Real.exp_pos _).le
          · simp) hsumm_L
    have hsum_eq : (∑' n : Fin d → ℤ, if n = 0 then (0 : ℝ) else Real.exp (-Real.pi * ‖L.point n‖ ^ 2)) =
        L.thetaSeries 1 - 1 := by
      unfold UnitLattice.thetaSeries
      have h0 : Real.exp (-Real.pi * 1 * ‖L.point 0‖ ^ 2) = 1 := by
        rw [ul_point_zero, norm_zero, zero_pow two_ne_zero, mul_zero, Real.exp_zero]
      have hsplit := hsumm_L.tsum_eq_add_tsum_ite (0 : Fin d → ℤ)
      rw [h0] at hsplit
      have hrew : (∑' n : Fin d → ℤ, if n = 0 then (0 : ℝ) else Real.exp (-Real.pi * 1 * ‖L.point n‖ ^ 2)) =
          ∑' n : Fin d → ℤ, if n = 0 then (0 : ℝ) else Real.exp (-Real.pi * ‖L.point n‖ ^ 2) := by
        refine tsum_congr fun n => ?_
        split_ifs
        · rfl
        · congr 1; ring
      linarith
    rw [← hsum_eq]
    refine tendsto_tsum_of_dominated_convergence hsumm_nz (fun n => ?_) (Eventually.of_forall fun R n => ?_)
    · split_ifs
      · exact tendsto_const_nhds
      · have hEv : ∀ᶠ R : ℕ in atTop, gR R ‖L.point n‖ = Real.exp (-Real.pi * ‖L.point n‖ ^ 2) := by
          filter_upwards [eventually_ge_atTop (Nat.ceil ‖L.point n‖)] with R hR
          dsimp [gR, cut1D]
          rw [abs_of_nonneg (norm_nonneg _)]
          have h1 : (1 : ℝ) ≤ (R : ℝ) + 2 - ‖L.point n‖ := by
            have : ‖L.point n‖ ≤ (R : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hR)
            linarith
          rw [min_eq_left h1, max_eq_right zero_le_one, mul_one]
        exact tendsto_const_nhds.congr' (hEv.mono fun R hR => hR.symm)
    · have hnn_g : 0 ≤ (if n = 0 then (0 : ℝ) else gR R ‖L.point n‖) := by
        split_ifs
        · exact le_rfl
        · exact hgR_nn R _
      rw [Real.norm_of_nonneg hnn_g]
      split_ifs
      · exact le_rfl
      · exact hgR_le_exp R _
  -- Fatou in `R → ∞` on measurable `Θ ω := liminf_R ψ R ω`!
  let Θ : Cfg d → ℝ≥0∞ := fun ω => liminf (fun R => ψ R ω) atTop
  have hΘ_int_le : (∫⁻ ω, Θ ω ∂(P : Measure (Cfg d))) ≤ ENNReal.ofReal (Λ.thetaSeries 1 - 1) := by
    have hfatou_R := lintegral_liminf_le' (μ := (P : Measure (Cfg d))) (u := (atTop : Filter ℕ)) hψ_meas
    have hlim_rhs : Tendsto (fun R : ℕ => ENNReal.ofReal (∑' n : Fin d → ℤ, if n = 0 then 0 else gR R ‖Λ.point n‖))
        atTop (nhds (ENNReal.ofReal (Λ.thetaSeries 1 - 1))) :=
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp (htheta_mono Λ)
    refine hfatou_R.trans ?_
    rw [← hlim_rhs.liminf_eq]
    exact liminf_le_liminf (Eventually.of_forall hψ_int_le) (by isBoundedDefault) (by isBoundedDefault)
  have hΘ_ge_ae : ∀ᵐ ω ∂(P : Measure (Cfg d)), ENNReal.ofReal (Λ.thetaSeries 1 - 1) ≤ Θ ω := by
    filter_upwards [hfull] with ω ⟨hsh, u₀, L, _hu₀, hsupp, _heven⟩
    have hθ_ge : Λ.thetaSeries 1 ≤ L.thetaSeries 1 := (hU L 1 zero_lt_one).1
    have hlim_L : Tendsto (fun R : ℕ => ENNReal.ofReal (∑' n : Fin d → ℤ, if n = 0 then 0 else gR R ‖L.point n‖))
        atTop (nhds (ENNReal.ofReal (L.thetaSeries 1 - 1))) :=
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp (htheta_mono L)
    calc ENNReal.ofReal (Λ.thetaSeries 1 - 1)
        ≤ ENNReal.ofReal (L.thetaSeries 1 - 1) := ENNReal.ofReal_le_ofReal (by linarith)
      _ = liminf (fun R : ℕ => ENNReal.ofReal (∑' n : Fin d → ℤ, if n = 0 then 0 else gR R ‖L.point n‖)) atTop :=
          hlim_L.liminf_eq.symm
      _ ≤ Θ ω := liminf_le_liminf (Eventually.of_forall (hψ_ge ω hsh u₀ L hsupp)) (by isBoundedDefault) (by isBoundedDefault)
  have hΘ_eq_ae : ∀ᵐ ω ∂(P : Measure (Cfg d)), Θ ω = ENNReal.ofReal (Λ.thetaSeries 1 - 1) := by
    have hint_eq : (∫⁻ ω, Θ ω ∂(P : Measure (Cfg d))) = ∫⁻ _ω, ENNReal.ofReal (Λ.thetaSeries 1 - 1) ∂(P : Measure (Cfg d)) := by
      refine le_antisymm ?_ (lintegral_mono_ae hΘ_ge_ae)
      rw [lintegral_const, measure_univ, mul_one]; exact hΘ_int_le
    have hdiff0 : (∫⁻ ω, (Θ ω - ENNReal.ofReal (Λ.thetaSeries 1 - 1)) ∂(P : Measure (Cfg d))) = 0 := by
      rw [lintegral_sub measurable_const (by simp) hΘ_ge_ae,
        lintegral_const, measure_univ, mul_one]
      rw [lintegral_const, measure_univ, mul_one] at hint_eq
      rw [hint_eq, tsub_self]
    have hae0 := (lintegral_eq_zero_iff' ((AEMeasurable.liminf hψ_meas).sub aemeasurable_const)).mp hdiff0
    filter_upwards [hΘ_ge_ae, hae0] with ω hge hsub0
    exact le_antisymm (tsub_eq_zero_iff_le.mp hsub0) hge
  have hΛ_ge1 : 1 ≤ Λ.thetaSeries 1 := by
    unfold UnitLattice.thetaSeries
    have hsumm := unitLattice_theta_summable Λ zero_lt_one
    have h0 := hsumm.le_tsum (0 : Fin d → ℤ) fun n _ => (Real.exp_pos _).le
    rw [ul_point_zero, norm_zero, zero_pow two_ne_zero, mul_zero, Real.exp_zero] at h0
    exact h0
  filter_upwards [hfull, hΘ_eq_ae] with ω ⟨hsh, u₀, L, _hu₀, hsupp, _heven⟩ hΘeq
  refine ⟨hsh, u₀, L, hsupp, ?_⟩
  have hθ_ge : Λ.thetaSeries 1 ≤ L.thetaSeries 1 := (hU L 1 zero_lt_one).1
  have hlim_L : Tendsto (fun R : ℕ => ENNReal.ofReal (∑' n : Fin d → ℤ, if n = 0 then 0 else gR R ‖L.point n‖))
      atTop (nhds (ENNReal.ofReal (L.thetaSeries 1 - 1))) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp (htheta_mono L)
  have hle_en : ENNReal.ofReal (L.thetaSeries 1 - 1) ≤ ENNReal.ofReal (Λ.thetaSeries 1 - 1) := by
    rw [← hΘeq, ← hlim_L.liminf_eq]
    exact liminf_le_liminf (Eventually.of_forall (hψ_ge ω hsh u₀ L hsupp)) (by isBoundedDefault) (by isBoundedDefault)
  have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_en
  rw [ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (by linarith)] at hto
  linarith

/-- `P`-a.s. every weak limit cloud `ω` is a shifted isometric copy `u₀ + O Λ` of `Λ`. -/
lemma weak_limit_isIsometricLattice {d m : ℕ} (Λ : UnitLattice d) (M : HomogeneousManifold d m)
    (hmag : IsMagicLattice d Λ) (huniq : d ≠ 2 → GaussianPeriodicUniqueness Λ)
    (X : ∀ N : ℕ, Config M.carrier N)
    (hsat : ∀ t : ℝ, 0 < t → Tendsto (fun N : ℕ => gaussH M.vol d (X N).1 t) atTop (nhds (Λ.thetaSeries t)))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {P : ProbabilityMeasure (Cfg d)}
    (htend : Tendsto (fun j => cloudMeasure M (X (φ j))) atTop (nhds P)) :
    ∀ᵐ ω ∂(P : Measure (Cfg d)), IsIsometricLatticeCloud Λ ω := by
  have hd_mag : MagicDim d := by
    cases d with
    | zero => simp [IsMagicLattice] at hmag
    | succ n =>
      unfold IsMagicLattice at hmag
      split at hmag <;> first | exact False.elim hmag | (simp [MagicDim]; omega)
  have hfull := weak_limit_hasFullLattice Λ M hmag X hsat hφ htend
  have hmk : ∀ (ω : Cfg d) (hsh : IsShellCloud Λ ω) (u₀ : Euc d) (L : UnitLattice d),
      cloudSupp ω = { x : Euc d | ∃ n : Fin d → ℤ, x = u₀ + L.point n } →
      L.IsIsometric Λ → IsIsometricLatticeCloud Λ ω := by
    intro ω hsh u₀ L hsupp ⟨O, hO⟩
    refine ⟨hsh, u₀, O.symm, ?_⟩
    rw [hsupp]
    ext x
    constructor
    · rintro ⟨n, rfl⟩
      have hmem2 : O (L.point n) ∈ Λ.pointSet := by rw [← hO]; exact ⟨L.point n, ⟨n, rfl⟩, rfl⟩
      rcases hmem2 with ⟨k, hk⟩
      exact ⟨k, by rw [hk, O.symm_apply_apply]⟩
    · rintro ⟨k, rfl⟩
      have hmem : Λ.point k ∈ O '' L.pointSet := by rw [hO]; exact ⟨k, rfl⟩
      rcases hmem with ⟨v, ⟨n, rfl⟩, hv⟩
      exact ⟨n, by rw [← hv, O.symm_apply_apply]⟩
  rcases hd_mag with rfl | rfl | rfl
  · have hΛ_eq : Λ = triangularLattice := hmag
    subst hΛ_eq
    filter_upwards [hfull] with ω ⟨hsh, u₀, L, _hu₀, hsupp, heven⟩
    exact hmk ω hsh u₀ L hsupp (t07_macroscopic_equidistribution_and_even_lattice_rigidity.2.2.1 L heven)
  · have hU := huniq (by omega)
    filter_upwards [weak_limit_theta_eq_of_uniq Λ M (by omega) hU X hsat hφ htend hfull] with
      ω ⟨hsh, u₀, L, hsupp, hθeq⟩
    exact hmk ω hsh u₀ L hsupp ((hU L 1 zero_lt_one).2 hθeq)
  · have hU := huniq (by omega)
    filter_upwards [weak_limit_theta_eq_of_uniq Λ M (by omega) hU X hsat hφ htend hfull] with
      ω ⟨hsh, u₀, L, hsupp, hθeq⟩
    exact hmk ω hsh u₀ L hsupp ((hU L 1 zero_lt_one).2 hθeq)

end SphericalCrystallization
