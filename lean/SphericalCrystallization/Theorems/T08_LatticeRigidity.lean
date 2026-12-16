-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SphericalCrystallization.Theorems.T07_EquidistRigidity
public import SphericalCrystallization.Theorems.T08_WeakLimitProps

@[expose] public section

namespace SphericalCrystallization

open scoped BigOperators Topology ENNReal Matrix Classical
open MeasureTheory Filter

/-! ### Part 1: Reverse Fatou — `P`-a.s. full-rank even-integral unimodular lattice -/

/-- Good base event `IsShellCloud Λ ω`: norm-ordered, locally finite, and all distinct finite
pairwise distances lie in `Λ.shellRadii`. -/
def IsShellCloud {d : ℕ} (Λ : UnitLattice d) (ω : Cfg d) : Prop :=
  IsNormOrdered ω ∧ LocallyFinite ω ∧
  ∀ k₁ k₂ : ℕ, k₁ ≠ k₂ → ω k₁ ≠ northPole d → ω k₂ ≠ northPole d →
    ‖stereoInv (ω k₁) - stereoInv (ω k₂)‖ ∈ Λ.shellRadii

lemma weak_limit_isShellCloud {d m : ℕ} (Λ : UnitLattice d) (M : HomogeneousManifold d m)
    (hd : 2 ≤ d) (X : ∀ N : ℕ, Config M.carrier N)
    (hsat : ∀ t : ℝ, 0 < t → Tendsto (fun N : ℕ => gaussH M.vol d (X N).1 t) atTop (nhds (Λ.thetaSeries t)))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {P : ProbabilityMeasure (Cfg d)}
    (htend : Tendsto (fun j => cloudMeasure M (X (φ j))) atTop (nhds P)) :
    ∀ᵐ ω ∂(P : Measure (Cfg d)), IsShellCloud Λ ω := by
  have h1 := weak_limit_isNormOrdered M X htend
  have h2 := weak_limit_locally_finite Λ M hd X (hsat 1 zero_lt_one) hφ htend
  have h3 := weak_limit_shell_support Λ M hd X hsat hφ htend
  filter_upwards [h1, h2, h3] with ω hω1 hω2 hω3
  exact ⟨hω1, hω2, hω3⟩

/-- For any `ω` satisfying `IsShellCloud Λ ω`, distinct finite indices map injectively into `Euc d`,
and `cloudSupp ω` is `r_min`-separated and locally finite (finite intersection with every closed ball). -/
lemma isShellCloud_props {d : ℕ} {Λ : UnitLattice d} {ω : Cfg d} (hω : IsShellCloud Λ ω)
    {r_min : ℝ} (hr_pos : 0 < r_min) (hr_min : ∀ n : Fin d → ℤ, n ≠ 0 → r_min ≤ ‖Λ.point n‖) :
    (∀ k₁ k₂ : ℕ, k₁ ≠ k₂ → ω k₁ ≠ northPole d → ω k₂ ≠ northPole d →
      r_min ≤ ‖stereoInv (ω k₁) - stereoInv (ω k₂)‖) ∧
    (∀ u ∈ cloudSupp ω, ∀ v ∈ cloudSupp ω, u ≠ v → r_min ≤ ‖u - v‖) ∧
    (∀ R : ℝ, 0 ≤ R → (cloudSupp ω ∩ Metric.closedBall (0 : Euc d) R).Finite) ∧
    (∀ R : ℝ, 0 < R →
      ((cloudSupp ω ∩ Metric.closedBall (0 : Euc d) R).ncard : ℝ) /
        (volume (Metric.ball (0 : Euc d) R)).toReal ≤
        ((1 + r_min / (2 * R)) / (r_min / 2)) ^ d / (volume (Metric.ball (0 : Euc d) 1)).toReal) := by
  have hsep_idx : ∀ k₁ k₂ : ℕ, k₁ ≠ k₂ → ω k₁ ≠ northPole d → ω k₂ ≠ northPole d →
      r_min ≤ ‖stereoInv (ω k₁) - stereoInv (ω k₂)‖ := fun k₁ k₂ hne h1 h2 => by
    rcases hω.2.2 k₁ k₂ hne h1 h2 with ⟨n, hn, heq⟩
    rw [heq]; exact hr_min n hn
  have hsep_set : ∀ u ∈ cloudSupp ω, ∀ v ∈ cloudSupp ω, u ≠ v → r_min ≤ ‖u - v‖ := by
    rintro u ⟨k₁, h1, rfl⟩ v ⟨k₂, h2, rfl⟩ huv
    have hne : k₁ ≠ k₂ := fun h => huv (by rw [h])
    exact hsep_idx k₁ k₂ hne h1 h2
  have hfin : ∀ R : ℝ, 0 ≤ R → (cloudSupp ω ∩ Metric.closedBall (0 : Euc d) R).Finite := fun R hR => by
    rcases hω.2.1 (Nat.ceil R) with ⟨K, hK⟩
    have hsub : cloudSupp ω ∩ Metric.closedBall (0 : Euc d) R ⊆ (fun k : ℕ => stereoInv (ω k)) '' (Finset.range K : Set ℕ) := by
      rintro u ⟨⟨k, hk_np, rfl⟩, huR⟩
      rw [Metric.mem_closedBall, dist_zero_right] at huR
      have hk_lt : k < K := by
        by_contra hge; push Not at hge
        have h1 : radThresh (Nat.ceil R : ℝ) < sphereLast (ω k) := lt_of_lt_of_le hK (hω.1 K k hge)
        have h2 : sphereLast (ω k) ≤ radThresh (Nat.ceil R : ℝ) :=
          (sphereLast_le_radThresh_iff (Nat.cast_nonneg _)).mpr ⟨hk_np, huR.trans (Nat.le_ceil R)⟩
        exact not_lt_of_ge h2 h1
      exact ⟨k, Finset.mem_coe.mpr (Finset.mem_range.mpr hk_lt), rfl⟩
    exact ((Finset.range K).finite_toSet.image _).subset hsub
  refine ⟨hsep_idx, hsep_set, hfin, fun R hR => ?_⟩
  have hF := hfin R hR.le
  have hcard := separated_ball_card_le (S := hF.toFinset) hR.le hr_pos
    (fun u hu => by simpa [Metric.mem_closedBall, dist_zero_right] using (hF.mem_toFinset.mp hu).2)
    (fun u hu v hv huv => hsep_set u (hF.mem_toFinset.mp hu).1 v (hF.mem_toFinset.mp hv).1 huv)
  rw [← Set.ncard_eq_toFinset_card _ hF] at hcard
  rw [volume_ball_euc (0 : Euc d) hR]
  have hV₁_pos := volume_unitBall_euc_pos d
  have hden_pos : 0 < (volume (Metric.ball (0 : Euc d) 1)).toReal * R ^ d := mul_pos hV₁_pos (pow_pos hR d)
  rw [div_le_div_iff₀ hden_pos hV₁_pos]
  have hpow_eq : ((R + r_min / 2) / (r_min / 2)) ^ d = ((1 + r_min / (2 * R)) / (r_min / 2)) ^ d * R ^ d := by
    rw [← mul_pow]; congr 1; field_simp [hR.ne', hr_pos.ne']
  rw [hpow_eq] at hcard
  nlinarith

/-- For any `ω` with `IsShellCloud Λ ω` and any `R > 0`, the continuous radial bump sum `∑' k, extCont (radialBump R (R + 1)) (ω k)`
sandwiches `(cloudSupp ω ∩ Metric.closedBall 0 R).ncard`! -/
lemma isShellCloud_radialBump_sandwich {d : ℕ} {Λ : UnitLattice d} {ω : Cfg d} (hω : IsShellCloud Λ ω)
    {r_min : ℝ} (hr_pos : 0 < r_min) (hr_min : ∀ n : Fin d → ℤ, n ≠ 0 → r_min ≤ ‖Λ.point n‖)
    {R : ℝ} (hR : 1 < R) :
    (∑' k : ℕ, extCont (radialBump (R - 1) R) (ω k)) ≤
      ((cloudSupp ω ∩ Metric.closedBall (0 : Euc d) R).ncard : ℝ) ∧
    ((cloudSupp ω ∩ Metric.closedBall (0 : Euc d) R).ncard : ℝ) ≤
      ∑' k : ℕ, extCont (radialBump R (R + 1)) (ω k) := by
  have hprops := isShellCloud_props hω hr_pos hr_min
  have hF := hprops.2.2.1 R (by linarith)
  -- InjOn `stereoInv ∘ ω` on `{ k | ω k ≠ northPole d }`
  have hinj : ∀ k₁ k₂ : ℕ, ω k₁ ≠ northPole d → ω k₂ ≠ northPole d →
      stereoInv (ω k₁) = stereoInv (ω k₂) → k₁ = k₂ := fun k₁ k₂ h1 h2 heq => by
    by_contra hne
    have hge := hprops.1 k₁ k₂ hne h1 h2
    rw [heq, sub_self, norm_zero] at hge; linarith
  rcases hω.2.1 (Nat.ceil (R + 1)) with ⟨K, hK⟩
  have hbig : ∀ k : ℕ, K ≤ k →
      (ω k = northPole d ∨ R + 1 < ‖stereoInv (ω k)‖) := fun k hk => by
    by_cases hnp : ω k = northPole d
    · exact Or.inl hnp
    · refine Or.inr ?_
      have hgt : radThresh (Nat.ceil (R + 1) : ℝ) < sphereLast (ω k) := lt_of_lt_of_le hK (hω.1 K k hk)
      by_contra hle; push Not at hle
      have h1 := (sphereLast_le_radThresh_iff (Nat.cast_nonneg _)).mpr ⟨hnp, hle.trans (Nat.le_ceil (R + 1))⟩
      exact not_lt_of_ge h1 hgt
  -- Exact finite index set `I_R := { k ∈ Finset.range K | ω k ≠ northPole d ∧ ‖stereoInv (ω k)‖ ≤ R }`
  let I_R : Finset ℕ := (Finset.range K).filter fun k => ω k ≠ northPole d ∧ ‖stereoInv (ω k)‖ ≤ R
  have hI_bij : I_R.card = (cloudSupp ω ∩ Metric.closedBall (0 : Euc d) R).ncard := by
    rw [Set.ncard_eq_toFinset_card _ hF]
    have himg : I_R.image (fun k => stereoInv (ω k)) = hF.toFinset := by
      ext u
      rw [Finset.mem_image, Set.Finite.mem_toFinset]
      simp only [I_R, Finset.mem_filter, Finset.mem_range,
        Set.mem_inter_iff, cloudSupp, Set.mem_ofPred_eq, Metric.mem_closedBall, dist_zero_right]
      constructor
      · rintro ⟨k, ⟨_, hnp, hnorm⟩, rfl⟩; exact ⟨⟨k, hnp, rfl⟩, hnorm⟩
      · rintro ⟨⟨k, hnp, rfl⟩, hnorm⟩
        have hk_lt : k < K := by
          by_contra hge; push Not at hge
          rcases hbig k hge with h | h
          · exact hnp h
          · linarith
        exact ⟨k, ⟨hk_lt, hnp, hnorm⟩, rfl⟩
    rw [← himg, Finset.card_image_of_injOn]
    intro k₁ hk₁ k₂ hk₂ heq
    have h1 := (Finset.mem_filter.mp hk₁).2.1
    have h2 := (Finset.mem_filter.mp hk₂).2.1
    exact hinj k₁ k₂ h1 h2 heq
  rw [← hI_bij]
  constructor
  · rw [tsum_eq_sum (s := I_R) fun k hk => by
      by_cases hnp : ω k = northPole d
      · rw [hnp, extCont_northPole]
      · unfold extCont; simp only [hnp, ↓reduceIte]
        apply radialBump_eq_zero (by linarith)
        by_contra hlt; push Not at hlt
        have hk_lt : k < K := by
          by_contra hge; push Not at hge
          rcases hbig k hge with h | h
          · exact hnp h
          · linarith
        exact hk (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk_lt, hnp, hlt.le⟩)]
    calc ∑ k ∈ I_R, extCont (radialBump (R - 1) R) (ω k)
        ≤ ∑ _k ∈ I_R, (1 : ℝ) := Finset.sum_le_sum fun k _ => by
          unfold extCont; split_ifs
          · exact zero_le_one
          · exact radialBump_le_one _ _ _
      _ = (I_R.card : ℝ) := by simp
  · rw [tsum_eq_sum (s := Finset.range K) fun k hk => by
      simp only [Finset.mem_range, not_lt] at hk
      rcases hbig k hk with hnp | hgt
      · rw [hnp, extCont_northPole]
      · unfold extCont; split_ifs with h
        · rfl
        · exact radialBump_eq_zero (by linarith) hgt.le]
    calc (I_R.card : ℝ) = ∑ _k ∈ I_R, (1 : ℝ) := by simp
      _ = ∑ k ∈ I_R, extCont (radialBump R (R + 1)) (ω k) := by
          refine Finset.sum_congr rfl fun k hk => ?_
          have hmem := (Finset.mem_filter.mp hk).2
          unfold extCont; simp only [hmem.1, ↓reduceIte]
          exact (radialBump_eq_one (by linarith) hmem.2).symm
      _ ≤ ∑ k ∈ Finset.range K, extCont (radialBump R (R + 1)) (ω k) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun k _ _ => by
            unfold extCont; split_ifs
            · exact le_rfl
            · exact radialBump_nonneg _ _ _

/-- Full-rank unimodular lattice predicate for a configuration `ω : Cfg d`. -/
def HasUnimodularHull {d : ℕ} (Λ : UnitLattice d) (ω : Cfg d) : Prop :=
  IsShellCloud Λ ω ∧
  ∃ (u₀ : Euc d) (L : UnitLattice d),
    u₀ ∈ cloudSupp ω ∧
    (∀ u ∈ cloudSupp ω, ∃ n : Fin d → ℤ, u = u₀ + L.point n) ∧
    (∀ n : Fin d → ℤ, L.point n ∈ AddSubgroup.closure { v : Euc d | ∃ u ∈ cloudSupp ω, v = u - u₀ }) ∧
    (∀ n : Fin d → ℤ, ∃ k : ℤ, ‖evenScale d • L.point n‖ ^ 2 = 2 * (k : ℝ))

/-- Reverse Fatou (Lemma 6.3(2)): `P`-a.s. `ω` generates a full-rank even-integral unit-covolume lattice. -/
lemma weak_limit_hasUnimodularHull {d m : ℕ} (Λ : UnitLattice d) (M : HomogeneousManifold d m)
    (hmag : IsMagicLattice d Λ) (X : ∀ N : ℕ, Config M.carrier N)
    (hsat : ∀ t : ℝ, 0 < t → Tendsto (fun N : ℕ => gaussH M.vol d (X N).1 t) atTop (nhds (Λ.thetaSeries t)))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {P : ProbabilityMeasure (Cfg d)}
    (htend : Tendsto (fun j => cloudMeasure M (X (φ j))) atTop (nhds P)) :
    ∀ᵐ ω ∂(P : Measure (Cfg d)), HasUnimodularHull Λ ω := by
  have hd_mag : MagicDim d := by
    cases d with
    | zero => simp [IsMagicLattice] at hmag
    | succ n =>
      unfold IsMagicLattice at hmag
      split at hmag <;> first | exact False.elim hmag | (simp [MagicDim]; omega)
  have hd : 2 ≤ d := by rcases hd_mag with rfl | rfl | rfl <;> omega
  rcases unitLattice_rmin Λ with ⟨r_min, hr_pos, hr_min⟩
  have hshell := weak_limit_isShellCloud Λ M hd X hsat hφ htend
  have hV₁_pos := volume_unitBall_euc_pos d
  -- Deterministic upper bound `C_pack` for `R ≥ 2`:
  let C_pack : ℝ := ((1 + r_min / 2) / (r_min / 2)) ^ d / (volume (Metric.ball (0 : Euc d) 1)).toReal + 1
  have hC_pos : 0 < C_pack := by dsimp [C_pack]; positivity
  -- Use continuous radial bump density `g_n(ω) := (∑' k, extCont (radialBump (n+2) (n+3)) (ω k)) / vol(B(0, n+2))`!
  -- Wait: for `n : ℕ`, let `R_n := (n : ℝ) + 2`!
  -- Notice `g_n(ω) ≥ N_{R_n}(ω) / vol(B(0, R_n))` AND `g_n(ω) ≤ N_{R_n + 1}(ω) / vol(B(0, R_n))`!
  let R : ℕ → ℝ := fun n => (n : ℝ) + 2
  have hR_gt1 : ∀ n, 1 < R n := fun n => by dsimp [R]; linarith [Nat.cast_nonneg (α := ℝ) n]
  let g : ℕ → Cfg d → ℝ := fun n ω =>
    (∑' k : ℕ, extCont (radialBump (R n) (R n + 1)) (ω k)) / (volume (Metric.ball (0 : Euc d) (R n))).toReal
  -- Step 1: `∫ ω, g n ω ∂P → 1` as `n → ∞` (from `weak_limit_radial_intensity`!)
  have hg_int_eq : ∀ n : ℕ, Integrable (g n) (P : Measure (Cfg d)) ∧
      (∫ ω, g n ω ∂(P : Measure (Cfg d))) =
        (∫ u : Euc d, radialBump (R n) (R n + 1) u ∂volume) / (volume (Metric.ball (0 : Euc d) (R n))).toReal := fun n => by
    have hI := weak_limit_radial_intensity Λ M hd X (hsat 1 zero_lt_one) hφ htend
      (radialBump (R n) (R n + 1)) (radialBump_continuous _ _) (radialBump_nonneg _ _) (radialBump_radial _ _)
      (R n + 1) (by dsimp [R]; positivity) (fun u hu => radialBump_eq_zero (by linarith) hu)
    refine ⟨hI.1.div_const _, ?_⟩
    dsimp [g]; rw [integral_div, hI.2]
  have hg_int_tend : Tendsto (fun n : ℕ => ∫ ω, g n ω ∂(P : Measure (Cfg d))) atTop (nhds 1) := by
    have hlow : ∀ n : ℕ, (1 : ℝ) ≤ (∫ ω, g n ω ∂(P : Measure (Cfg d))) := fun n => by
      rw [(hg_int_eq n).2]
      have hvol_pos : 0 < (volume (Metric.ball (0 : Euc d) (R n))).toReal := by
        rw [volume_ball_euc (0 : Euc d) (by dsimp [R]; positivity)]; positivity
      rw [one_le_div hvol_pos]
      have hmono : (volume (Metric.ball (0 : Euc d) (R n))).toReal ≤ ∫ u : Euc d, radialBump (R n) (R n + 1) u ∂volume := by
        have h1 : (volume (Metric.ball (0 : Euc d) (R n))).toReal =
            ∫ u : Euc d, (Metric.ball (0 : Euc d) (R n)).indicator (fun _ => (1 : ℝ)) u ∂volume := by
          rw [integral_indicator Metric.isOpen_ball.measurableSet, setIntegral_const, smul_eq_mul, mul_one]; rfl
        rw [h1]
        have hint_ind : Integrable ((Metric.ball (0 : Euc d) (R n)).indicator fun _ => (1 : ℝ)) volume :=
          (integrableOn_const (by exact measure_ball_lt_top.ne)).integrable_indicator Metric.isOpen_ball.measurableSet
        refine integral_mono hint_ind (radialBump_integrable (by linarith)) fun u => ?_
        by_cases hu : u ∈ Metric.ball (0 : Euc d) (R n)
        · rw [Set.indicator_of_mem hu]
          rw [Metric.mem_ball, dist_zero_right] at hu
          exact (radialBump_eq_one (by linarith) hu.le).ge
        · rw [Set.indicator_of_notMem hu]; exact radialBump_nonneg _ _ _
      exact hmono
    have hhi : ∀ n : ℕ, (∫ ω, g n ω ∂(P : Measure (Cfg d))) ≤ ((R n + 1) / R n) ^ d := fun n => by
      rw [(hg_int_eq n).2]
      have hR_pos : 0 < R n := by dsimp [R]; positivity
      have hvol_pos : 0 < (volume (Metric.ball (0 : Euc d) (R n))).toReal := by
        rw [volume_ball_euc (0 : Euc d) hR_pos]; positivity
      have hmono : (∫ u : Euc d, radialBump (R n) (R n + 1) u ∂volume) ≤
          (volume (Metric.ball (0 : Euc d) (R n + 1))).toReal := by
        have h1 : (volume (Metric.ball (0 : Euc d) (R n + 1))).toReal =
            ∫ u : Euc d, (Metric.ball (0 : Euc d) (R n + 1)).indicator (fun _ => (1 : ℝ)) u ∂volume := by
          rw [integral_indicator Metric.isOpen_ball.measurableSet, setIntegral_const, smul_eq_mul, mul_one]; rfl
        rw [h1]
        have hint_ind : Integrable ((Metric.ball (0 : Euc d) (R n + 1)).indicator fun _ => (1 : ℝ)) volume :=
          (integrableOn_const (by exact measure_ball_lt_top.ne)).integrable_indicator Metric.isOpen_ball.measurableSet
        refine integral_mono (radialBump_integrable (by linarith)) hint_ind fun u => ?_
        by_cases hu : u ∈ Metric.ball (0 : Euc d) (R n + 1)
        · rw [Set.indicator_of_mem hu]; exact radialBump_le_one _ _ _
        · rw [Set.indicator_of_notMem hu]
          rw [Metric.mem_ball, dist_zero_right, not_lt] at hu
          rw [radialBump_eq_zero (by linarith) hu]
      calc _ ≤ (volume (Metric.ball (0 : Euc d) (R n + 1))).toReal / (volume (Metric.ball (0 : Euc d) (R n))).toReal :=
            div_le_div_of_nonneg_right hmono hvol_pos.le
        _ = ((R n + 1) / R n) ^ d := by
            rw [volume_ball_euc (0 : Euc d) (by linarith), volume_ball_euc (0 : Euc d) hR_pos, div_pow]
            field_simp [hV₁_pos.ne', (pow_ne_zero d hR_pos.ne')]
    have hhi_lim : Tendsto (fun n : ℕ => ((R n + 1) / R n) ^ d) atTop (nhds 1) := by
      have h1 : Tendsto (fun n : ℕ => 1 + 1 / R n) atTop (nhds (1 + 0)) :=
        tendsto_const_nhds.add ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
          (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop))
      rw [add_zero] at h1
      have h2 := h1.pow d; rw [one_pow] at h2
      exact h2.congr fun n => by
        have hRp : 0 < R n := by dsimp [R]; positivity
        congr 1; field_simp [hRp.ne']
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hhi_lim hlow hhi
  -- Step 2: For every `ω` with `IsShellCloud Λ ω`:
  -- (a) `g n ω ≤ 2^d * C_pack` for all `n : ℕ` (uniform deterministic bound!).
  -- (b) `∃ ρ ≤ 1, Tendsto (fun n => g n ω) atTop (nhds ρ)` AND `ρ = 1 → HasUnimodularHull Λ ω`!
  let M_bd : ℝ := (2 : ℝ) ^ d * C_pack
  have hM_pos : 0 < M_bd := by dsimp [M_bd]; positivity
  have hg_le_M : ∀ ω : Cfg d, IsShellCloud Λ ω → ∀ n : ℕ, g n ω ≤ M_bd := fun ω hω n => by
    have hR_pos : 0 < R n := by dsimp [R]; positivity
    have hsand := (isShellCloud_radialBump_sandwich hω hr_pos hr_min (by dsimp [R]; linarith [Nat.cast_nonneg (α := ℝ) n] : 1 < R n + 1)).1
    rw [show R n + 1 - 1 = R n by ring] at hsand
    have hpack := (isShellCloud_props hω hr_pos hr_min).2.2.2 (R n + 1) (by linarith)
    have hvol_ratio : (volume (Metric.ball (0 : Euc d) (R n + 1))).toReal /
        (volume (Metric.ball (0 : Euc d) (R n))).toReal ≤ (2 : ℝ) ^ d := by
      rw [volume_ball_euc (0 : Euc d) (by linarith), volume_ball_euc (0 : Euc d) hR_pos]
      have h1 : (R n + 1) / R n ≤ 2 := by
        rw [div_le_iff₀ hR_pos]; dsimp [R]; linarith [Nat.cast_nonneg (α := ℝ) n]
      calc ((volume (Metric.ball (0 : Euc d) 1)).toReal * (R n + 1) ^ d) /
            ((volume (Metric.ball (0 : Euc d) 1)).toReal * (R n) ^ d)
          = ((R n + 1) / R n) ^ d := by rw [div_pow]; field_simp [hV₁_pos.ne', (pow_ne_zero d hR_pos.ne')]
        _ ≤ (2 : ℝ) ^ d := pow_le_pow_left₀ (by positivity) h1 d
    have hvol_pos1 : 0 < (volume (Metric.ball (0 : Euc d) (R n))).toReal := by
      rw [volume_ball_euc (0 : Euc d) hR_pos]; positivity
    have hvol_pos2 : 0 < (volume (Metric.ball (0 : Euc d) (R n + 1))).toReal := by
      rw [volume_ball_euc (0 : Euc d) (by linarith)]; positivity
    have hpack_le : ((1 + r_min / (2 * (R n + 1))) / (r_min / 2)) ^ d / (volume (Metric.ball (0 : Euc d) 1)).toReal ≤ C_pack := by
      have h1 : r_min / (2 * (R n + 1)) ≤ r_min / 2 := by
        refine div_le_div_of_nonneg_left hr_pos.le two_pos ?_
        dsimp [R]; linarith [Nat.cast_nonneg (α := ℝ) n]
      have h2 : ((1 + r_min / (2 * (R n + 1))) / (r_min / 2)) ^ d ≤ ((1 + r_min / 2) / (r_min / 2)) ^ d :=
        pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right (by linarith) (by positivity)) d
      have h3 := div_le_div_of_nonneg_right h2 hV₁_pos.le
      dsimp [C_pack]; linarith
    dsimp [g, M_bd]
    calc (∑' k : ℕ, extCont (radialBump (R n) (R n + 1)) (ω k)) / (volume (Metric.ball (0 : Euc d) (R n))).toReal
        ≤ ((cloudSupp ω ∩ Metric.closedBall (0 : Euc d) (R n + 1)).ncard : ℝ) /
            (volume (Metric.ball (0 : Euc d) (R n))).toReal := div_le_div_of_nonneg_right hsand hvol_pos1.le
      _ = (((cloudSupp ω ∩ Metric.closedBall (0 : Euc d) (R n + 1)).ncard : ℝ) /
            (volume (Metric.ball (0 : Euc d) (R n + 1))).toReal) *
          ((volume (Metric.ball (0 : Euc d) (R n + 1))).toReal / (volume (Metric.ball (0 : Euc d) (R n))).toReal) := by
          field_simp [hvol_pos1.ne', hvol_pos2.ne']
      _ ≤ C_pack * (2 : ℝ) ^ d := mul_le_mul (hpack.trans hpack_le) hvol_ratio (by positivity) hC_pos.le
      _ = (2 : ℝ) ^ d * C_pack := mul_comm _ _
  -- Step 3: For every `ω` with `IsShellCloud Λ ω`, define `ρ(ω) ≤ 1` such that `g n ω ≤ ρ(ω) + o(1)`
  -- and `ρ(ω) = 1 → HasUnimodularHull Λ ω`!
  have hlimsup_bd : ∀ ω : Cfg d, IsShellCloud Λ ω →
      ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ ≤ 1 ∧
        (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, g n ω ≤ ρ + ε) ∧
        (ρ = 1 → HasUnimodularHull Λ ω) := by
    intro ω hω
    have hprops := isShellCloud_props hω hr_pos hr_min
    have hR_tend : Tendsto R atTop atTop := tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop
    have hratio_tend : Tendsto (fun n : ℕ => (volume (Metric.ball (0 : Euc d) (R n + 1))).toReal /
        (volume (Metric.ball (0 : Euc d) (R n))).toReal) atTop (nhds 1) := by
      have h1 : Tendsto (fun n : ℕ => (1 + 1 / R n) ^ d) atTop (nhds 1) := by
        have ha : Tendsto (fun n : ℕ => 1 + 1 / R n) atTop (nhds (1 + 0)) :=
          tendsto_const_nhds.add ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hR_tend)
        rw [add_zero] at ha; simpa using ha.pow d
      refine h1.congr fun n => ?_
      have hRp : 0 < R n := by dsimp [R]; positivity
      rw [volume_ball_euc (0 : Euc d) (by linarith), volume_ball_euc (0 : Euc d) hRp]
      have h1' : (R n + 1) / R n = 1 + 1 / R n := by field_simp [hRp.ne']
      rw [← h1', div_pow]; field_simp [hV₁_pos.ne', (pow_ne_zero d hRp.ne')]
    by_cases hfull : ∃ u₀ ∈ cloudSupp ω, Submodule.span ℝ { v : Euc d | ∃ u ∈ cloudSupp ω, v = u - u₀ } = ⊤
    · rcases hfull with ⟨u₀, hu₀, hspan⟩
      have heven : ∀ u ∈ cloudSupp ω, ∀ v ∈ cloudSupp ω, ∃ k : ℤ, ‖evenScale d • (u - v)‖ ^ 2 = 2 * (k : ℝ) := by
        intro u hu v hv
        by_cases huv : u = v
        · subst huv; exact ⟨0, by simp⟩
        · rcases hu with ⟨k₁, h1, rfl⟩; rcases hv with ⟨k₂, h2, rfl⟩
          have hne : k₁ ≠ k₂ := fun h => huv (by rw [h])
          rcases hω.2.2 k₁ k₂ hne h1 h2 with ⟨n, _, hnorm⟩
          rcases magic_even_integral hmag n with ⟨k, hk⟩
          refine ⟨k, ?_⟩
          have hα : 0 ≤ evenScale d := by unfold evenScale; split_ifs <;> positivity
          rw [norm_smul, Real.norm_of_nonneg hα, mul_pow, hnorm]
          rw [norm_smul, Real.norm_of_nonneg hα, mul_pow] at hk
          exact hk
      rcases even_integral_subgroup_basis hd_mag hu₀ hspan heven with ⟨B, hdet, hdet_ge1, hsub_Lat, hLat_sub, hLat_even⟩
      have hdet_pos : 0 < |B.det| := abs_pos.mpr hdet
      refine ⟨|B.det|⁻¹, inv_nonneg.mpr hdet_pos.le, inv_le_one_of_one_le₀ hdet_ge1, ?_, ?_⟩
      · intro ε hε
        let Lat : Set (Euc d) := { x : Euc d | ∃ n : Fin d → ℤ,
          x = u₀ + (EuclideanSpace.equiv (Fin d) ℝ).symm (B.mulVec fun i => (n i : ℝ)) }
        have hlat_tend := (lattice_ball_count_tendsto B hdet u₀).comp (tendsto_atTop_add_const_right _ 1 hR_tend)
        have hprod_tend : Tendsto (fun n : ℕ =>
            (((Lat ∩ Metric.closedBall (0 : Euc d) (R n + 1)).ncard : ℝ) /
              (volume (Metric.ball (0 : Euc d) (R n + 1))).toReal) *
            ((volume (Metric.ball (0 : Euc d) (R n + 1))).toReal /
              (volume (Metric.ball (0 : Euc d) (R n))).toReal)) atTop (nhds (|B.det|⁻¹ * 1)) :=
          hlat_tend.mul hratio_tend
        rw [mul_one] at hprod_tend
        filter_upwards [hprod_tend.eventually (gt_mem_nhds (by linarith : |B.det|⁻¹ < |B.det|⁻¹ + ε))] with n hn
        have hR_pos : 0 < R n := by dsimp [R]; positivity
        have hvol_pos1 : 0 < (volume (Metric.ball (0 : Euc d) (R n))).toReal := by
          rw [volume_ball_euc (0 : Euc d) hR_pos]; positivity
        have hvol_pos2 : 0 < (volume (Metric.ball (0 : Euc d) (R n + 1))).toReal := by
          rw [volume_ball_euc (0 : Euc d) (by linarith)]; positivity
        have hsand := (isShellCloud_radialBump_sandwich hω hr_pos hr_min (by dsimp [R]; linarith [Nat.cast_nonneg (α := ℝ) n] : 1 < R n + 1)).1
        rw [show R n + 1 - 1 = R n by ring] at hsand
        -- `cloudSupp ω ∩ closedBall ⊆ Lat ∩ closedBall`, and `Lat ∩ closedBall` is finite (since `|B.det| > 0`)!
        have hlat_fin : (Lat ∩ Metric.closedBall (0 : Euc d) (R n + 1)).Finite := by
          -- Reuse `Binv` box bound!
          let Binv := B⁻¹
          let CB : ℝ := (∑ i : Fin d, ∑ j : Fin d, |Binv i j|) + 1
          let M_b : ℤ := Nat.ceil (CB * (R n + 1 + ‖u₀‖)) + 1
          have hsub_box : { m : Fin d → ℤ | u₀ + (EuclideanSpace.equiv (Fin d) ℝ).symm (B.mulVec fun i => (m i : ℝ)) ∈
              Metric.closedBall (0 : Euc d) (R n + 1) } ⊆ Set.pi Set.univ fun _ : Fin d => Set.Icc (-M_b) M_b := by
            intro m hm i _
            have hm' : u₀ + (EuclideanSpace.equiv (Fin d) ℝ).symm (B.mulVec fun i => (m i : ℝ)) ∈
                Metric.closedBall (0 : Euc d) (R n + 1) := hm
            rw [Metric.mem_closedBall, dist_zero_right] at hm'
            have hdiff_le : ‖(EuclideanSpace.equiv (Fin d) ℝ).symm (B.mulVec fun j => (m j : ℝ))‖ ≤ R n + 1 + ‖u₀‖ := by
              have h1 := norm_sub_le (u₀ + (EuclideanSpace.equiv (Fin d) ℝ).symm (B.mulVec fun j => (m j : ℝ))) u₀
              rw [add_sub_cancel_left] at h1; linarith [hm']
            have hinv_eq : Binv.mulVec (B.mulVec fun j => (m j : ℝ)) = fun j => (m j : ℝ) := by
              rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mulVec]
            have hrow : (m i : ℝ) = ∑ j : Fin d, Binv i j * ((EuclideanSpace.equiv (Fin d) ℝ).symm (B.mulVec fun k => (m k : ℝ))).ofLp j := by
              have := congr_fun hinv_eq i; simpa [Matrix.mulVec, dotProduct] using this.symm
            have habs : |(m i : ℝ)| ≤ CB * (R n + 1 + ‖u₀‖) := by
              rw [hrow]
              calc |∑ j : Fin d, Binv i j * _|
                  ≤ ∑ j : Fin d, |Binv i j| * |((EuclideanSpace.equiv (Fin d) ℝ).symm (B.mulVec fun k => (m k : ℝ))).ofLp j| := by
                    exact (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun j _ => abs_mul _ _))
                _ ≤ ∑ j : Fin d, |Binv i j| * ‖(EuclideanSpace.equiv (Fin d) ℝ).symm (B.mulVec fun k => (m k : ℝ))‖ :=
                    Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (by rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le _ j) (abs_nonneg _)
                _ = (∑ j : Fin d, |Binv i j|) * ‖(EuclideanSpace.equiv (Fin d) ℝ).symm (B.mulVec fun k => (m k : ℝ))‖ := (Finset.sum_mul _ _ _).symm
                _ ≤ CB * (R n + 1 + ‖u₀‖) := by
                    have hCB_ge : ∑ j : Fin d, |Binv i j| ≤ CB := by
                      have h2 := Finset.single_le_sum (f := fun a => ∑ j : Fin d, |Binv a j|)
                        (fun a _ => Finset.sum_nonneg fun j _ => abs_nonneg _) (Finset.mem_univ i)
                      dsimp [CB]; linarith
                    exact mul_le_mul hCB_ge hdiff_le (norm_nonneg _) (by dsimp [CB]; positivity)
            have hM : |(m i : ℝ)| ≤ (M_b : ℝ) := habs.trans (by dsimp [M_b]; push_cast; linarith [Nat.le_ceil (CB * (R n + 1 + ‖u₀‖))])
            have hM' := abs_le.mp hM
            exact ⟨by exact_mod_cast hM'.1, by exact_mod_cast hM'.2⟩
          have hfin_m : Set.Finite { m : Fin d → ℤ | u₀ + (EuclideanSpace.equiv (Fin d) ℝ).symm (B.mulVec fun i => (m i : ℝ)) ∈
              Metric.closedBall (0 : Euc d) (R n + 1) } :=
            (Set.Finite.pi fun _ => Set.finite_Icc (-M_b) M_b).subset hsub_box
          refine (hfin_m.image (fun m : Fin d → ℤ => u₀ + (EuclideanSpace.equiv (Fin d) ℝ).symm (B.mulVec fun i => (m i : ℝ)))).subset ?_
          rintro x ⟨⟨m, rfl⟩, hx⟩; exact ⟨m, hx, rfl⟩
        have hncard_le : (cloudSupp ω ∩ Metric.closedBall (0 : Euc d) (R n + 1)).ncard ≤
            (Lat ∩ Metric.closedBall (0 : Euc d) (R n + 1)).ncard :=
          Set.ncard_le_ncard (fun x ⟨hx1, hx2⟩ => ⟨hsub_Lat x hx1, hx2⟩) hlat_fin
        have hcast : ((cloudSupp ω ∩ Metric.closedBall (0 : Euc d) (R n + 1)).ncard : ℝ) ≤
            ((Lat ∩ Metric.closedBall (0 : Euc d) (R n + 1)).ncard : ℝ) := by exact_mod_cast hncard_le
        calc g n ω
            ≤ ((cloudSupp ω ∩ Metric.closedBall (0 : Euc d) (R n + 1)).ncard : ℝ) /
                (volume (Metric.ball (0 : Euc d) (R n))).toReal := div_le_div_of_nonneg_right hsand hvol_pos1.le
          _ ≤ ((Lat ∩ Metric.closedBall (0 : Euc d) (R n + 1)).ncard : ℝ) /
                (volume (Metric.ball (0 : Euc d) (R n))).toReal := div_le_div_of_nonneg_right hcast hvol_pos1.le
          _ = (((Lat ∩ Metric.closedBall (0 : Euc d) (R n + 1)).ncard : ℝ) /
                (volume (Metric.ball (0 : Euc d) (R n + 1))).toReal) *
              ((volume (Metric.ball (0 : Euc d) (R n + 1))).toReal /
                (volume (Metric.ball (0 : Euc d) (R n))).toReal) := by field_simp [hvol_pos1.ne', hvol_pos2.ne']
          _ ≤ |B.det|⁻¹ + ε := hn.le
      · intro hdet1
        have hdet_eq1 : |B.det| = 1 := by
          have := inv_eq_one.mp hdet1; exact this
        let L : UnitLattice d := ⟨B, hdet_eq1⟩
        exact ⟨hω, u₀, L, hu₀, hsub_Lat, hLat_sub, hLat_even⟩
    · -- Degenerate span: `ρ = 0`!
      have hdeg : cloudSupp ω = ∅ ∨ ∃ u₀ ∈ cloudSupp ω, Submodule.span ℝ { v : Euc d | ∃ u ∈ cloudSupp ω, v = u - u₀ } ≠ ⊤ := by
        by_cases hemp : cloudSupp ω = ∅
        · exact Or.inl hemp
        · rcases Set.nonempty_iff_ne_empty.mpr hemp with ⟨u₀, hu₀⟩
          exact Or.inr ⟨u₀, hu₀, fun htop => hfull ⟨u₀, hu₀, htop⟩⟩
      refine ⟨0, le_rfl, zero_le_one, ?_, fun h01 => by norm_num at h01⟩
      intro ε hε
      have hdeg_lim := (degenerate_span_density_zero (by omega) hr_pos hprops.2.1 hdeg).comp
        (tendsto_atTop_add_const_right _ 1 hR_tend)
      have hprod_lim : Tendsto (fun n : ℕ =>
          (((cloudSupp ω ∩ Metric.closedBall (0 : Euc d) (R n + 1)).ncard : ℝ) /
            (volume (Metric.ball (0 : Euc d) (R n + 1))).toReal) *
          ((volume (Metric.ball (0 : Euc d) (R n + 1))).toReal /
            (volume (Metric.ball (0 : Euc d) (R n))).toReal)) atTop (nhds (0 * 1)) :=
        hdeg_lim.mul hratio_tend
      rw [zero_mul] at hprod_lim
      filter_upwards [hprod_lim.eventually (ge_mem_nhds hε)] with n hn
      have hR_pos : 0 < R n := by dsimp [R]; positivity
      have hvol_pos1 : 0 < (volume (Metric.ball (0 : Euc d) (R n))).toReal := by
        rw [volume_ball_euc (0 : Euc d) hR_pos]; positivity
      have hvol_pos2 : 0 < (volume (Metric.ball (0 : Euc d) (R n + 1))).toReal := by
        rw [volume_ball_euc (0 : Euc d) (by linarith)]; positivity
      have hsand := (isShellCloud_radialBump_sandwich hω hr_pos hr_min (by dsimp [R]; linarith [Nat.cast_nonneg (α := ℝ) n] : 1 < R n + 1)).1
      rw [show R n + 1 - 1 = R n by ring] at hsand
      calc g n ω
          ≤ ((cloudSupp ω ∩ Metric.closedBall (0 : Euc d) (R n + 1)).ncard : ℝ) /
              (volume (Metric.ball (0 : Euc d) (R n))).toReal := div_le_div_of_nonneg_right hsand hvol_pos1.le
        _ = (((cloudSupp ω ∩ Metric.closedBall (0 : Euc d) (R n + 1)).ncard : ℝ) /
              (volume (Metric.ball (0 : Euc d) (R n + 1))).toReal) *
            ((volume (Metric.ball (0 : Euc d) (R n + 1))).toReal /
              (volume (Metric.ball (0 : Euc d) (R n))).toReal) := by field_simp [hvol_pos1.ne', hvol_pos2.ne']
        _ ≤ 0 + ε := by linarith
  -- Step 4: Reverse Fatou on `F n ω := ENNReal.ofReal (M_bd - g n ω)`!
  let F : ℕ → Cfg d → ℝ≥0∞ := fun n ω => ENNReal.ofReal (M_bd - g n ω)
  have hF_meas : ∀ n : ℕ, AEMeasurable (F n) (P : Measure (Cfg d)) := fun n =>
    ((integrable_const M_bd).sub (hg_int_eq n).1).aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hfatou := lintegral_liminf_le' (μ := (P : Measure (Cfg d))) (u := (atTop : Filter ℕ)) hF_meas
  have hF_eval : ∀ n : ℕ, (∫⁻ ω, F n ω ∂(P : Measure (Cfg d))) =
      ENNReal.ofReal (M_bd - ∫ ω, g n ω ∂(P : Measure (Cfg d))) := fun n => by
    have hsub_int : Integrable (fun ω => M_bd - g n ω) (P : Measure (Cfg d)) :=
      (integrable_const M_bd).sub (hg_int_eq n).1
    have hnn : ∀ᵐ ω ∂(P : Measure (Cfg d)), 0 ≤ M_bd - g n ω :=
      hshell.mono fun ω hω => sub_nonneg.mpr (hg_le_M ω hω n)
    rw [← ofReal_integral_eq_lintegral_ofReal hsub_int hnn,
      integral_sub (integrable_const M_bd) (hg_int_eq n).1, integral_const, probReal_univ, one_smul]
  simp_rw [hF_eval] at hfatou
  have hlim_rhs : Tendsto (fun n : ℕ => ENNReal.ofReal (M_bd - ∫ ω, g n ω ∂(P : Measure (Cfg d))))
      atTop (nhds (ENNReal.ofReal (M_bd - 1))) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp (tendsto_const_nhds.sub hg_int_tend)
  rw [hlim_rhs.liminf_eq] at hfatou
  -- Lower bound `liminf_n F n ω ≥ ENNReal.ofReal (M_bd - 1)` a.e., with STRICT inequality whenever `¬HasUnimodularHull Λ ω`!
  have hpt_ge : ∀ᵐ ω ∂(P : Measure (Cfg d)), ENNReal.ofReal (M_bd - 1) ≤ liminf (fun n => F n ω) atTop := by
    filter_upwards [hshell] with ω hω
    rcases hlimsup_bd ω hω with ⟨ρ, _, hρ_le1, hρ_ev, _⟩
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    have hε_pos : 0 < (ε : ℝ) := NNReal.coe_pos.mpr hε
    have hle : ENNReal.ofReal (M_bd - (ρ + (ε : ℝ))) ≤ liminf (fun n => F n ω) atTop := by
      refine le_liminf_of_le (by isBoundedDefault) ?_
      filter_upwards [hρ_ev (ε : ℝ) hε_pos] with n hn
      exact ENNReal.ofReal_le_ofReal (by linarith)
    calc ENNReal.ofReal (M_bd - 1)
        ≤ ENNReal.ofReal ((M_bd - (ρ + (ε : ℝ))) + (ε : ℝ)) := ENNReal.ofReal_le_ofReal (by linarith)
      _ ≤ ENNReal.ofReal (M_bd - (ρ + (ε : ℝ))) + ENNReal.ofReal (ε : ℝ) := ENNReal.ofReal_add_le
      _ ≤ liminf (fun n => F n ω) atTop + (ε : ℝ≥0∞) := by rw [ENNReal.ofReal_coe_nnreal]; exact add_le_add hle le_rfl
  -- Hence `liminf_n F n ω = ENNReal.ofReal (M_bd - 1)` `P`-a.e.!
  have hliminf_eq : ∀ᵐ ω ∂(P : Measure (Cfg d)), liminf (fun n => F n ω) atTop = ENNReal.ofReal (M_bd - 1) := by
    have hint_eq : (∫⁻ ω, liminf (fun n => F n ω) atTop ∂(P : Measure (Cfg d))) =
        ∫⁻ _ω, ENNReal.ofReal (M_bd - 1) ∂(P : Measure (Cfg d)) := by
      refine le_antisymm ?_ (lintegral_mono_ae hpt_ge)
      rw [lintegral_const, measure_univ, mul_one]; exact hfatou
    have hdiff0 : (∫⁻ ω, (liminf (fun n => F n ω) atTop - ENNReal.ofReal (M_bd - 1)) ∂(P : Measure (Cfg d))) = 0 := by
      rw [lintegral_sub measurable_const (by simp) hpt_ge,
        lintegral_const, measure_univ, mul_one]
      rw [lintegral_const, measure_univ, mul_one] at hint_eq
      rw [hint_eq, tsub_self]
    have hae0 := (lintegral_eq_zero_iff' ((AEMeasurable.liminf fun n => hF_meas n).sub aemeasurable_const)).mp hdiff0
    filter_upwards [hpt_ge, hae0] with ω hge hsub0
    exact le_antisymm (tsub_eq_zero_iff_le.mp hsub0) hge
  filter_upwards [hshell, hliminf_eq] with ω hω heq
  rcases hlimsup_bd ω hω with ⟨ρ, hρ_nn, hρ_le1, hρ_ev, hρ_imp⟩
  apply hρ_imp
  by_contra hlt
  have hρ_lt1 : ρ < 1 := lt_of_le_of_ne hρ_le1 hlt
  have hε_pos : 0 < (1 - ρ) / 2 := by linarith
  have hge_strict : ENNReal.ofReal (M_bd - (ρ + (1 - ρ) / 2)) ≤ liminf (fun n => F n ω) atTop := by
    refine le_liminf_of_le (by isBoundedDefault) ?_
    filter_upwards [hρ_ev ((1 - ρ) / 2) hε_pos] with n hn
    exact ENNReal.ofReal_le_ofReal (by linarith)
  rw [heq] at hge_strict
  have hM_gt1 : 1 < M_bd := by
    have h1 : 1 ≤ ((1 + r_min / 2) / (r_min / 2)) ^ d :=
      one_le_pow₀ ((one_le_div (by positivity)).mpr (by linarith))
    have h2 : 1 ≤ (2 : ℝ) ^ d := one_le_pow₀ (by norm_num)
    have hC1 : 1 < C_pack := by
      dsimp [C_pack]
      have hpos_t : 0 < ((1 + r_min / 2) / (r_min / 2)) ^ d / (volume (Metric.ball (0 : Euc d) 1)).toReal := by positivity
      linarith
    dsimp [M_bd]; nlinarith
  have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hge_strict
  rw [ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (by linarith)] at hto
  linarith

/-! ### Part 2: Zero missing holes via `M.normal_coord_shift_invariance` (Lemma 6.3(3)) -/

/-- Shifted radial bump `u ↦ radialBump r₁ r₂ (u - v)`. -/
noncomputable def shiftedBump {d : ℕ} (r₁ r₂ : ℝ) (v u : Euc d) : ℝ :=
  radialBump r₁ r₂ (u - v)

lemma continuous_shiftedBump {d : ℕ} (r₁ r₂ : ℝ) (v : Euc d) : Continuous (shiftedBump r₁ r₂ v) :=
  (radialBump_continuous r₁ r₂).comp (continuous_id.sub continuous_const)

lemma continuous_extCont_shiftedBump {d : ℕ} {r₁ r₂ : ℝ} (hr : r₁ < r₂) (v : Euc d) :
    Continuous (extCont (shiftedBump r₁ r₂ v)) :=
  continuous_extCont (continuous_shiftedBump r₁ r₂ v)
    ⟨max r₂ 0 + ‖v‖, by positivity, fun u hu => by
      apply radialBump_eq_zero hr
      have htri := norm_sub_le u v
      have h1 : ‖u‖ - ‖v‖ ≤ ‖u - v‖ := by
        have := norm_add_le (u - v) v; rw [sub_add_cancel] at this; linarith
      linarith [le_max_left r₂ 0]⟩

/-- Lipschitz modulus of `radialBump r₁ r₂`: `|radialBump r₁ r₂ u - radialBump r₁ r₂ u'| ≤ ‖u - u'‖ / (r₂ - r₁)`. -/
lemma radialBump_lip {d : ℕ} {r₁ r₂ : ℝ} (hr : r₁ < r₂) (u u' : Euc d) :
    |radialBump r₁ r₂ u - radialBump r₁ r₂ u'| ≤ ‖u - u'‖ / (r₂ - r₁) := by
  have hd_pos : 0 < r₂ - r₁ := sub_pos.mpr hr
  have h1 : |min (1 : ℝ) ((r₂ - ‖u‖) / (r₂ - r₁)) - min 1 ((r₂ - ‖u'‖) / (r₂ - r₁))| ≤
      |(r₂ - ‖u‖) / (r₂ - r₁) - (r₂ - ‖u'‖) / (r₂ - r₁)| := by
    rcases le_total 1 ((r₂ - ‖u‖) / (r₂ - r₁)) with hu | hu <;>
    rcases le_total 1 ((r₂ - ‖u'‖) / (r₂ - r₁)) with hu' | hu'
    · rw [min_eq_left hu, min_eq_left hu', sub_self, abs_zero]; exact abs_nonneg _
    · rw [min_eq_left hu, min_eq_right hu', abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
    · rw [min_eq_right hu, min_eq_left hu', abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
    · rw [min_eq_right hu, min_eq_right hu']
  have h2 : |radialBump r₁ r₂ u - radialBump r₁ r₂ u'| ≤
      |min (1 : ℝ) ((r₂ - ‖u‖) / (r₂ - r₁)) - min 1 ((r₂ - ‖u'‖) / (r₂ - r₁))| := by
    unfold radialBump
    rcases le_total 0 (min (1 : ℝ) ((r₂ - ‖u‖) / (r₂ - r₁))) with hu | hu <;>
    rcases le_total 0 (min (1 : ℝ) ((r₂ - ‖u'‖) / (r₂ - r₁))) with hu' | hu'
    · rw [max_eq_right hu, max_eq_right hu']
    · rw [max_eq_right hu, max_eq_left hu', sub_zero, abs_of_nonneg hu, abs_of_nonneg (by linarith)]; linarith
    · rw [max_eq_left hu, max_eq_right hu', zero_sub, abs_neg, abs_of_nonneg hu', abs_of_nonpos (by linarith)]; linarith
    · rw [max_eq_left hu, max_eq_left hu', sub_self, abs_zero]; exact abs_nonneg _
  refine h2.trans (h1.trans ?_)
  have hrew : (r₂ - ‖u‖) / (r₂ - r₁) - (r₂ - ‖u'‖) / (r₂ - r₁) = (‖u'‖ - ‖u‖) / (r₂ - r₁) := by ring
  rw [hrew, abs_div, abs_of_pos hd_pos]
  exact div_le_div_of_nonneg_right ((abs_norm_sub_norm_le u' u).trans (by rw [norm_sub_rev])) hd_pos.le

/-- Smooth 1D cutoff `max 0 (min 1 (b - x))`, equal to `1` for `x ≤ b - 1` and `0` for `x ≥ b`. -/
def cut1D (b x : ℝ) : ℝ := max 0 (min 1 (b - x))

lemma cut1D_lip (b x y : ℝ) : |cut1D b x - cut1D b y| ≤ |x - y| := by
  unfold cut1D
  have h1 : |min (1 : ℝ) (b - x) - min 1 (b - y)| ≤ |(b - x) - (b - y)| := by
    rcases le_total 1 (b - x) with hx | hx <;> rcases le_total 1 (b - y) with hy | hy
    · rw [min_eq_left hx, min_eq_left hy, sub_self, abs_zero]; exact abs_nonneg _
    · rw [min_eq_left hx, min_eq_right hy, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
    · rw [min_eq_right hx, min_eq_left hy, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
    · rw [min_eq_right hx, min_eq_right hy]
  have h2 : |max (0 : ℝ) (min 1 (b - x)) - max 0 (min 1 (b - y))| ≤ |min (1 : ℝ) (b - x) - min 1 (b - y)| := by
    rcases le_total 0 (min (1 : ℝ) (b - x)) with hx | hx <;> rcases le_total 0 (min (1 : ℝ) (b - y)) with hy | hy
    · rw [max_eq_right hx, max_eq_right hy]
    · rw [max_eq_right hx, max_eq_left hy, sub_zero, abs_of_nonneg hx, abs_of_nonneg (by linarith)]; linarith
    · rw [max_eq_left hx, max_eq_right hy, zero_sub, abs_neg, abs_of_nonneg hy, abs_of_nonpos (by linarith)]; linarith
    · rw [max_eq_left hx, max_eq_left hy, sub_self, abs_zero]; exact abs_nonneg _
  refine h2.trans (h1.trans ?_)
  rw [show (b - x) - (b - y) = -(x - y) by ring, abs_neg]

