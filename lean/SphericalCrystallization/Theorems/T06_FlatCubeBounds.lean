-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SphericalCrystallization.Core.Basic
public import SphericalCrystallization.Theorems.T05_DualFloorBoxDisc
public import SphericalCrystallization.Theorems.T06_FlatCubeModel
public import SphericalCrystallization.Theorems.T06_RandomCube

@[expose] public section

namespace SphericalCrystallization

open scoped BigOperators Topology ENNReal Matrix Classical
open MeasureTheory Filter

namespace FlatCubeParams

variable {d : ℕ} (P : FlatCubeParams d)

/-! ### Part 1: Shared measurability & integrability helpers for `flatPts` sums -/

lemma measurable_rCount : Measurable (fun u : Fin d → ℝ => P.rCount u) := by
  let boxL : Set (Fin d → ℝ) := axisBox (fun _ => (0 : ℝ)) (fun _ => (P.L : ℝ))
  have hboxL_meas : MeasurableSet boxL := measurableSet_axisBox _ _
  unfold rCount
  have hmeas_c : Measurable (fun u : Fin d → ℝ => (P.latPts u).card) := by
    have heq : (fun u : Fin d → ℝ => (P.latPts u).card) =
        fun u => ∑ n ∈ P.latIdxBox, if P.shiftPt u n ∈ boxL then 1 else 0 := by
      ext u; unfold latPts
      rw [Finset.card_image_of_injective _ (P.shiftPt_injective u), Finset.card_filter]
    rw [heq]
    refine Finset.measurable_sum _ fun n _ =>
      measurable_const.ite (hboxL_meas.preimage (P.continuous_shiftPt n).measurable) measurable_const
  exact measurable_const.sub hmeas_c

/-- Any bounded measurable single-point sum over `flatPts ω` is integrable w.r.t. `muFlat`. -/
lemma flatPts_sum_integrable (φ : (Fin d → ℝ) → ℝ) (C : ℝ)
    (hφ_meas : Measurable φ) (hφ_bd : ∀ x, ‖φ x‖ ≤ C) :
    Integrable (fun ω => ∑ p ∈ P.flatPts ω, φ p) P.muFlat := by
  let boxL : Set (Fin d → ℝ) := axisBox (fun _ => (0 : ℝ)) (fun _ => (P.L : ℝ))
  have hboxL_meas : MeasurableSet boxL := measurableSet_axisBox _ _
  let F : P.Omega → ℝ := fun ω =>
    (∑ n ∈ P.latIdxBox, if P.shiftPt ω.1 n ∈ boxL then φ (P.shiftPt ω.1 n) else 0) +
    (∑ k : Fin P.rMax, if k.1 < P.rCount ω.1 then φ (ω.2 k) else 0)
  have hF_meas : Measurable F :=
    (Finset.measurable_sum _ fun n _ =>
        (hφ_meas.comp ((P.continuous_shiftPt n).measurable.comp measurable_fst)).ite
          (hboxL_meas.preimage ((P.continuous_shiftPt n).measurable.comp measurable_fst)) measurable_const).add
      (Finset.measurable_sum _ fun k _ =>
        (hφ_meas.comp ((measurable_pi_apply k).comp measurable_snd)).ite
          (measurableSet_lt measurable_const (P.measurable_rCount.comp measurable_fst)) measurable_const)
  have hF_ae : ∀ᵐ ω ∂P.muFlat, F ω = ∑ p ∈ P.flatPts ω, φ p := by
    filter_upwards [P.flatPts_ae_good] with ω ⟨_, _, hinj, hdisj, _⟩
    unfold flatPts
    rw [Finset.sum_union]
    · dsimp [F]; congr 1
      · unfold latPts
        rw [Finset.sum_image (fun a _ b _ h => P.shiftPt_injective ω.1 h), Finset.sum_filter]
      · rw [Finset.sum_image (fun a _ b _ h => hinj h), Finset.sum_filter]
    · rw [Finset.disjoint_left]; intro x hx1 hx2
      rcases Finset.mem_image.mp hx2 with ⟨k, _, rfl⟩; exact hdisj k hx1
  refine (integrable_const ((P.L : ℝ) ^ d * max C 0)).mono' (hF_meas.aestronglyMeasurable.congr hF_ae) ?_
  filter_upwards [P.flatPts_ae_good] with ω ⟨_, _, _, _, hcard⟩
  calc ‖∑ p ∈ P.flatPts ω, φ p‖
      ≤ ∑ p ∈ P.flatPts ω, ‖φ p‖ := norm_sum_le _ _
    _ ≤ ∑ _p ∈ P.flatPts ω, max C 0 := Finset.sum_le_sum fun p _ => (hφ_bd p).trans (le_max_left _ _)
    _ = (P.L : ℝ) ^ d * max C 0 := by rw [Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_pow]

/-- Exact a.e. decomposition of an off-diagonal symmetric pair sum over `flatPts ω` into
lattice-lattice, lattice-added (×2), and added-added sums over fixed index sets. -/
lemma flatPts_pair_sum_ae_eq (K : (Fin d → ℝ) → (Fin d → ℝ) → ℝ)
    (hK_symm : ∀ x y, K x y = K y x) :
    let boxL : Set (Fin d → ℝ) := axisBox (fun _ => (0 : ℝ)) (fun _ => (P.L : ℝ))
    ∀ᵐ ω ∂P.muFlat,
      (∑ p ∈ P.flatPts ω, ∑ q ∈ P.flatPts ω, if p = q then (0 : ℝ) else K p q) =
      (∑ n₁ ∈ P.latIdxBox, ∑ n₂ ∈ P.latIdxBox,
        if n₁ ≠ n₂ ∧ P.shiftPt ω.1 n₁ ∈ boxL ∧ P.shiftPt ω.1 n₂ ∈ boxL then
          K (P.shiftPt ω.1 n₁) (P.shiftPt ω.1 n₂) else 0) +
      2 * (∑ n ∈ P.latIdxBox, ∑ k : Fin P.rMax,
        if P.shiftPt ω.1 n ∈ boxL ∧ k.1 < P.rCount ω.1 then
          K (P.shiftPt ω.1 n) (ω.2 k) else 0) +
      (∑ k₁ : Fin P.rMax, ∑ k₂ : Fin P.rMax,
        if k₁ ≠ k₂ ∧ k₁.1 < P.rCount ω.1 ∧ k₂.1 < P.rCount ω.1 then
          K (ω.2 k₁) (ω.2 k₂) else 0) := by
  intro boxL
  filter_upwards [P.flatPts_ae_good] with ω ⟨_, _, hinj, hdisj, _⟩
  let Aset := P.latPts ω.1
  let Bset := (Finset.univ.filter fun k : Fin P.rMax => k.1 < P.rCount ω.1).image ω.2
  have hdisjAB : Disjoint Aset Bset := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    rcases Finset.mem_image.mp hx2 with ⟨k, _, rfl⟩; exact hdisj k hx1
  have hun : P.flatPts ω = Aset ∪ Bset := rfl
  rw [hun, Finset.sum_union hdisjAB]; simp_rw [Finset.sum_union hdisjAB]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hAA : (∑ p ∈ Aset, ∑ q ∈ Aset, if p = q then (0 : ℝ) else K p q) =
      ∑ n₁ ∈ P.latIdxBox, ∑ n₂ ∈ P.latIdxBox,
        if n₁ ≠ n₂ ∧ P.shiftPt ω.1 n₁ ∈ boxL ∧ P.shiftPt ω.1 n₂ ∈ boxL then
          K (P.shiftPt ω.1 n₁) (P.shiftPt ω.1 n₂) else 0 := by
    dsimp [Aset, latPts]
    rw [Finset.sum_image (fun a _ b _ h => P.shiftPt_injective ω.1 h)]
    simp_rw [Finset.sum_image (fun a _ b _ h => P.shiftPt_injective ω.1 h)]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun n₁ _ => ?_
    by_cases h1 : P.shiftPt ω.1 n₁ ∈ boxL
    · simp only [boxL, h1, ↓reduceIte, Finset.sum_filter]
      refine Finset.sum_congr rfl fun n₂ _ => ?_
      by_cases h2 : P.shiftPt ω.1 n₂ ∈ boxL
      · by_cases heq : n₁ = n₂
        · subst heq; simp
        · have hne : P.shiftPt ω.1 n₁ ≠ P.shiftPt ω.1 n₂ := fun h => heq (P.shiftPt_injective ω.1 h)
          simp [heq, hne]
      · simp [boxL, h2]
    · simp [boxL, h1]
  have hAB : (∑ p ∈ Aset, ∑ q ∈ Bset, if p = q then (0 : ℝ) else K p q) =
      ∑ n ∈ P.latIdxBox, ∑ k : Fin P.rMax,
        if P.shiftPt ω.1 n ∈ boxL ∧ k.1 < P.rCount ω.1 then
          K (P.shiftPt ω.1 n) (ω.2 k) else 0 := by
    dsimp [Aset, Bset, latPts]
    rw [Finset.sum_image (fun a _ b _ h => P.shiftPt_injective ω.1 h), Finset.sum_filter]
    refine Finset.sum_congr rfl fun n hn => ?_
    by_cases h1 : P.shiftPt ω.1 n ∈ boxL
    · simp only [boxL, h1, ↓reduceIte]
      rw [Finset.sum_image (fun a _ b _ h => hinj h), Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hk : k.1 < P.rCount ω.1
      · have hne : P.shiftPt ω.1 n ≠ ω.2 k := fun heq =>
          hdisj k (heq ▸ Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hn, h1⟩))
        simp [hk, hne]
      · simp [hk]
    · simp [boxL, h1]
  have hBA : (∑ p ∈ Bset, ∑ q ∈ Aset, if p = q then (0 : ℝ) else K p q) =
      ∑ p ∈ Aset, ∑ q ∈ Bset, if p = q then (0 : ℝ) else K p q := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    by_cases h : p = q
    · subst h; simp
    · simp [h, Ne.symm h, hK_symm]
  have hBB : (∑ p ∈ Bset, ∑ q ∈ Bset, if p = q then (0 : ℝ) else K p q) =
      ∑ k₁ : Fin P.rMax, ∑ k₂ : Fin P.rMax,
        if k₁ ≠ k₂ ∧ k₁.1 < P.rCount ω.1 ∧ k₂.1 < P.rCount ω.1 then
          K (ω.2 k₁) (ω.2 k₂) else 0 := by
    dsimp [Bset]
    rw [Finset.sum_image (fun a _ b _ h => hinj h)]
    simp_rw [Finset.sum_image (fun a _ b _ h => hinj h)]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k₁ _ => ?_
    by_cases h1 : k₁.1 < P.rCount ω.1
    · simp only [h1, ↓reduceIte, Finset.sum_filter]
      refine Finset.sum_congr rfl fun k₂ _ => ?_
      by_cases h2 : k₂.1 < P.rCount ω.1
      · by_cases heq : k₁ = k₂
        · subst heq; simp [h1]
        · have hne : ω.2 k₁ ≠ ω.2 k₂ := fun h => heq (hinj h)
          simp [h2, heq, hne]
      · simp [h2]
    · simp [h1]
  rw [hAA, hBA, hAB, hBB]; ring

/-- Any bounded measurable symmetric off-diagonal pair sum over `flatPts ω` is integrable w.r.t. `muFlat`. -/
lemma flatPts_pair_sum_integrable (K : (Fin d → ℝ) → (Fin d → ℝ) → ℝ) (C : ℝ)
    (hK_meas : Measurable (Function.uncurry K))
    (hK_symm : ∀ x y, K x y = K y x)
    (hK_bd : ∀ x y, ‖K x y‖ ≤ C) :
    Integrable (fun ω => ∑ p ∈ P.flatPts ω, ∑ q ∈ P.flatPts ω,
      if p = q then (0 : ℝ) else K p q) P.muFlat := by
  let boxL : Set (Fin d → ℝ) := axisBox (fun _ => (0 : ℝ)) (fun _ => (P.L : ℝ))
  have hboxL_meas : MeasurableSet boxL := measurableSet_axisBox _ _
  have hm_sh : ∀ n : Fin d → ℤ, Measurable (fun ω : P.Omega => P.shiftPt ω.1 n) := fun n =>
    (P.continuous_shiftPt n).measurable.comp measurable_fst
  have hm_w : ∀ k : Fin P.rMax, Measurable (fun ω : P.Omega => ω.2 k) := fun k =>
    (measurable_pi_apply k).comp measurable_snd
  have hm_rc : Measurable (fun ω : P.Omega => P.rCount ω.1) :=
    P.measurable_rCount.comp measurable_fst
  have hm1 : Measurable (fun ω : P.Omega => ∑ n₁ ∈ P.latIdxBox, ∑ n₂ ∈ P.latIdxBox,
      if n₁ ≠ n₂ ∧ P.shiftPt ω.1 n₁ ∈ boxL ∧ P.shiftPt ω.1 n₂ ∈ boxL then
        K (P.shiftPt ω.1 n₁) (P.shiftPt ω.1 n₂) else 0) :=
    Finset.measurable_sum _ fun n₁ _ => Finset.measurable_sum _ fun n₂ _ =>
      (hK_meas.comp ((hm_sh n₁).prodMk (hm_sh n₂))).ite
        ((MeasurableSet.const (n₁ ≠ n₂)).inter
          ((hboxL_meas.preimage (hm_sh n₁)).inter (hboxL_meas.preimage (hm_sh n₂))))
        measurable_const
  have hm2 : Measurable (fun ω : P.Omega => ∑ n ∈ P.latIdxBox, ∑ k : Fin P.rMax,
      if P.shiftPt ω.1 n ∈ boxL ∧ k.1 < P.rCount ω.1 then
        K (P.shiftPt ω.1 n) (ω.2 k) else 0) :=
    Finset.measurable_sum _ fun n _ => Finset.measurable_sum _ fun k _ =>
      (hK_meas.comp ((hm_sh n).prodMk (hm_w k))).ite
        ((hboxL_meas.preimage (hm_sh n)).inter (measurableSet_lt measurable_const hm_rc))
        measurable_const
  have hm3 : Measurable (fun ω : P.Omega => ∑ k₁ : Fin P.rMax, ∑ k₂ : Fin P.rMax,
      if k₁ ≠ k₂ ∧ k₁.1 < P.rCount ω.1 ∧ k₂.1 < P.rCount ω.1 then
        K (ω.2 k₁) (ω.2 k₂) else 0) :=
    Finset.measurable_sum _ fun k₁ _ => Finset.measurable_sum _ fun k₂ _ =>
      (hK_meas.comp ((hm_w k₁).prodMk (hm_w k₂))).ite
        ((MeasurableSet.const (k₁ ≠ k₂)).inter
          ((measurableSet_lt measurable_const hm_rc).inter (measurableSet_lt measurable_const hm_rc)))
        measurable_const
  have hmeas_tot : Measurable (fun ω : P.Omega =>
      (∑ n₁ ∈ P.latIdxBox, ∑ n₂ ∈ P.latIdxBox,
        if n₁ ≠ n₂ ∧ P.shiftPt ω.1 n₁ ∈ boxL ∧ P.shiftPt ω.1 n₂ ∈ boxL then
          K (P.shiftPt ω.1 n₁) (P.shiftPt ω.1 n₂) else 0) +
      2 * (∑ n ∈ P.latIdxBox, ∑ k : Fin P.rMax,
        if P.shiftPt ω.1 n ∈ boxL ∧ k.1 < P.rCount ω.1 then
          K (P.shiftPt ω.1 n) (ω.2 k) else 0) +
      (∑ k₁ : Fin P.rMax, ∑ k₂ : Fin P.rMax,
        if k₁ ≠ k₂ ∧ k₁.1 < P.rCount ω.1 ∧ k₂.1 < P.rCount ω.1 then
          K (ω.2 k₁) (ω.2 k₂) else 0)) :=
    (hm1.add (measurable_const.mul hm2)).add hm3
  have hae := P.flatPts_pair_sum_ae_eq K hK_symm
  refine (integrable_const (((P.L : ℝ) ^ d) ^ 2 * max C 0)).mono'
    (hmeas_tot.aestronglyMeasurable.congr (hae.mono fun _ h => h.symm)) ?_
  filter_upwards [P.flatPts_ae_good] with ω ⟨_, _, _, _, hcard⟩
  calc ‖∑ p ∈ P.flatPts ω, ∑ q ∈ P.flatPts ω, if p = q then (0 : ℝ) else K p q‖
      ≤ ∑ p ∈ P.flatPts ω, ∑ q ∈ P.flatPts ω, ‖if p = q then (0 : ℝ) else K p q‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => norm_sum_le _ _)
    _ ≤ ∑ _p ∈ P.flatPts ω, ∑ _q ∈ P.flatPts ω, max C 0 := by
        refine Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ => ?_
        by_cases h : p = q
        · simp [h]
        · simp only [h, ↓reduceIte]; exact (hK_bd p q).trans (le_max_left _ _)
    _ = ((P.L : ℝ) ^ d) ^ 2 * max C 0 := by
        simp [Finset.sum_const, hcard, sq]; ring

/-! ### Part 2: Flat-cube observables, Bochner positivity, curved-to-flat bounds (Lemma 5.5(1)) -/

/-- Flat-cube background Gaussian integral `I_L(u) = L^{-d} ∬_{[0,L]^d × [0,L]^d} exp(-π u ‖x - y‖^2) dx dy`. -/
noncomputable def I_flat (u : ℝ) : ℝ :=
  (1 / (P.L : ℝ) ^ d) *
    ∫ x : Fin d → ℝ in axisBox (fun _ => (0 : ℝ)) (fun _ => (P.L : ℝ)),
      ∫ y : Fin d → ℝ in axisBox (fun _ => (0 : ℝ)) (fun _ => (P.L : ℝ)), gaussProd u x y

/-- Flat-cube expected off-diagonal Gaussian pair sum `S_{L,Γ}(u)` (eq. 5.23). -/
noncomputable def S_flat (u : ℝ) : ℝ :=
  (1 / (P.L : ℝ) ^ d) *
    ∫ ω, (∑ x ∈ P.flatPts ω, ∑ y ∈ P.flatPts ω,
      if x = y then (0 : ℝ) else gaussProd u x y) ∂P.muFlat

/-- Flat-cube expected Gaussian discrepancy `D_{L,Γ}^{flat}(t)` (eq. 5.16). -/
noncomputable def D_flat (t : ℝ) : ℝ :=
  (1 / (P.L : ℝ) ^ d) *
    ∫ ω, boxGaussEnergy (fun _ => (0 : ℝ)) (fun _ => (P.L : ℝ))
      (fun _ => (0 : ℝ)) (fun _ => (P.L : ℝ)) (P.flatPts ω) (P.flatPts ω) t ∂P.muFlat

/-- Curved-cube Gaussian discrepancy energy for a map `ψ : (Fin d → ℝ) → Euc m` on `[0, L]^d`. -/
noncomputable def curvedCubeEnergy {m : ℕ} (ψ : (Fin d → ℝ) → Euc m)
    (Qpts : Finset (Fin d → ℝ)) (t : ℝ) : ℝ :=
  let boxL : Set (Fin d → ℝ) := axisBox (fun _ => (0 : ℝ)) (fun _ => (P.L : ℝ))
  (∑ p ∈ Qpts, ((∑ q ∈ Qpts, Real.exp (-Real.pi * t * ‖ψ p - ψ q‖ ^ 2)) -
      ∫ y : Fin d → ℝ in boxL, Real.exp (-Real.pi * t * ‖ψ p - ψ y‖ ^ 2))) -
    ∫ x : Fin d → ℝ in boxL, ((∑ q ∈ Qpts, Real.exp (-Real.pi * t * ‖ψ x - ψ q‖ ^ 2)) -
      ∫ y : Fin d → ℝ in boxL, Real.exp (-Real.pi * t * ‖ψ x - ψ y‖ ^ 2))

/-- Bochner nonnegativity of `curvedCubeEnergy` via `fourier_gaussian_innerProductSpace`. -/
lemma curvedCubeEnergy_nonneg {m : ℕ} (ψ : (Fin d → ℝ) → Euc m)
    (hψ_meas : Measurable ψ) (Qpts : Finset (Fin d → ℝ)) (t : ℝ) (ht : 0 < t) :
    0 ≤ P.curvedCubeEnergy ψ Qpts t := by
  let boxL : Set (Fin d → ℝ) := axisBox (fun _ => (0 : ℝ)) (fun _ => (P.L : ℝ))
  have hboxL_meas : MeasurableSet boxL := measurableSet_axisBox _ _
  have : IsFiniteMeasure (volume.restrict boxL) :=
    ⟨by rw [Measure.restrict_apply_univ, volume_cubeL P.L_pos.le]; exact ENNReal.ofReal_lt_top⟩
  let W : Euc m → ℝ := fun ξ => Real.exp (-(Real.pi / t) * ‖ξ‖ ^ 2)
  have hW_nn : ∀ ξ, 0 ≤ W ξ := fun ξ => Real.exp_nonneg _
  have hW_cont : Continuous W := by unfold W; fun_prop
  have hW_int : Integrable W (volume : Measure (Euc m)) := by
    let e : (Fin m → ℝ) ≃ᵐ Euc m := MeasurableEquiv.toLp 2 (Fin m → ℝ)
    have hmp : MeasurePreserving e volume volume :=
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin m)).symm
    rw [← hmp.integrable_comp_emb e.measurableEmbedding]
    have hpt : (W ∘ e) = fun u : Fin m → ℝ => ∏ j : Fin m, Real.exp (-(Real.pi / t) * (u j) ^ 2) := by
      ext u
      change Real.exp (-(Real.pi / t) * ‖(EuclideanSpace.equiv (Fin m) ℝ).symm u‖ ^ 2) = _
      have hnorm : ‖(EuclideanSpace.equiv (Fin m) ℝ).symm u‖ ^ 2 = ∑ j : Fin m, (u j) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun j _ => by change |u j| ^ 2 = (u j) ^ 2; exact sq_abs _
      rw [hnorm, Finset.mul_sum, Real.exp_sum]
    rw [hpt]
    exact Integrable.fintype_prod fun _ => integrable_exp_neg_mul_sq (div_pos Real.pi_pos ht)
  let E : Euc m → Euc m → ℂ := fun ξ v =>
    Complex.exp (-2 * Real.pi * Complex.I * (@inner ℝ _ _ ξ v : ℂ))
  have hE_norm : ∀ ξ v, ‖E ξ v‖ = 1 := by
    intro ξ v; dsimp [E]
    have hrew : -2 * Real.pi * Complex.I * (@inner ℝ _ _ ξ v : ℂ) =
        ((-2 * Real.pi * @inner ℝ _ _ ξ v : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [hrew, Complex.norm_exp_ofReal_mul_I]
  have hE_sub : ∀ ξ v w, E ξ (v - w) = E ξ v * starRingEnd ℂ (E ξ w) := by
    intro ξ v w; dsimp [E]
    rw [← Complex.exp_conj, ← Complex.exp_add, inner_sub_right]
    congr 1; simp [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]; ring
  have hmd_char : ∀ v w : Euc m,
      ((t ^ ((m : ℝ) / 2) * Real.exp (-Real.pi * t * ‖v - w‖ ^ 2) : ℝ) : ℂ) =
        ∫ ξ : Euc m, (W ξ : ℂ) * (E ξ v * starRingEnd ℂ (E ξ w)) := by
    intro v w
    have hb : 0 < ((Real.pi / t : ℝ) : ℂ).re := by simpa using div_pos Real.pi_pos ht
    have h := fourier_gaussian_innerProductSpace (V := Euc m) hb (v - w)
    have hfin : Module.finrank ℝ (Euc m) = m := by simp [Euc]
    rw [hfin, Real.fourier_eq] at h
    have hlhs : (∫ ξ : Euc m, Real.fourierChar (-@inner ℝ _ _ ξ (v - w)) •
          Complex.exp (-((Real.pi / t : ℝ) : ℂ) * (‖ξ‖ : ℂ) ^ 2)) =
        ∫ ξ : Euc m, (W ξ : ℂ) * (E ξ v * starRingEnd ℂ (E ξ w)) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
      dsimp only
      rw [← hE_sub ξ v w]
      dsimp [W, E]
      simp only [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul, Complex.ofReal_exp, mul_comm]
      congr 1
      · congr 1; push_cast; ring
      · congr 1; push_cast; ring
    have hrhs : ((Real.pi : ℂ) / ((Real.pi / t : ℝ) : ℂ)) ^ ((m : ℂ) / 2) *
          Complex.exp (-(Real.pi : ℂ) ^ 2 * (‖v - w‖ : ℂ) ^ 2 / ((Real.pi / t : ℝ) : ℂ)) =
        ((t ^ ((m : ℝ) / 2) * Real.exp (-Real.pi * t * ‖v - w‖ ^ 2) : ℝ) : ℂ) := by
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
      have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
      have h1 : (Real.pi : ℂ) / ((Real.pi / t : ℝ) : ℂ) = (t : ℂ) := by push_cast; field_simp [hpi, htC]
      have h2 : -(Real.pi : ℂ) ^ 2 * (‖v - w‖ : ℂ) ^ 2 / ((Real.pi / t : ℝ) : ℂ) =
          ((-Real.pi * t * ‖v - w‖ ^ 2 : ℝ) : ℂ) := by push_cast; field_simp [hpi, htC]
      have hcpow : (t : ℂ) ^ ((m : ℂ) / 2) = ((t ^ ((m : ℝ) / 2) : ℝ) : ℂ) := by
        rw [Complex.ofReal_cpow ht.le]; push_cast; rfl
      rw [h1, h2, ← Complex.ofReal_exp, hcpow, ← Complex.ofReal_mul]
    rw [← hlhs, h, hrhs]
  have hE_meas : Measurable (fun p : (Fin d → ℝ) × Euc m => E p.2 (ψ p.1)) := by
    dsimp [E]
    refine Complex.continuous_exp.measurable.comp (measurable_const.mul
      (Complex.continuous_ofReal.measurable.comp
        (continuous_inner.measurable.comp (measurable_snd.prodMk (hψ_meas.comp measurable_fst)))))
  have hE_cont : ∀ v : Euc m, Continuous (fun ξ : Euc m => E ξ v) := fun v => by
    dsimp [E]; fun_prop
  let A : Euc m → ℂ := fun ξ => ∑ p ∈ Qpts, E ξ (ψ p)
  let B : Euc m → ℂ := fun ξ => ∫ x : Fin d → ℝ in boxL, E ξ (ψ x)
  have hA_cont : Continuous A := continuous_finsetSum Qpts fun p _ => hE_cont (ψ p)
  have hA_bd : ∀ ξ, ‖A ξ‖ ≤ (Qpts.card : ℝ) := fun ξ =>
    (norm_sum_le Qpts _).trans (by simp [hE_norm])
  have hB_meas : Measurable B := by
    have hm : Measurable (Function.uncurry fun (ξ : Euc m) (x : Fin d → ℝ) => E ξ (ψ x)) :=
      hE_meas.comp measurable_swap
    exact hm.stronglyMeasurable.integral_prod_right.measurable
  have hB_bd : ∀ ξ, ‖B ξ‖ ≤ (P.L : ℝ) ^ d := by
    intro ξ
    have h := norm_integral_le_of_norm_le_const (μ := volume.restrict boxL) (C := (1 : ℝ))
      (Filter.Eventually.of_forall fun x => (hE_norm ξ (ψ x)).le)
    rw [Measure.real, Measure.restrict_apply_univ, volume_cubeL P.L_pos.le,
      ENNReal.toReal_ofReal (pow_nonneg P.L_pos.le d), one_mul] at h
    exact h
  have hA_conj : ∀ ξ, (∑ p ∈ Qpts, starRingEnd ℂ (E ξ (ψ p))) = starRingEnd ℂ (A ξ) := fun ξ => by
    simp [A, map_sum]
  have hB_conj : ∀ ξ, (∫ x : Fin d → ℝ in boxL, starRingEnd ℂ (E ξ (ψ x))) = starRingEnd ℂ (B ξ) :=
    fun _ => integral_conj
  have hint_W : ∀ (F G : Euc m → ℂ) (CF CG : ℝ),
      Measurable F → Measurable G → (∀ ξ, ‖F ξ‖ ≤ CF) → (∀ ξ, ‖G ξ‖ ≤ CG) →
      Integrable (fun ξ : Euc m => (W ξ : ℂ) * (F ξ * starRingEnd ℂ (G ξ))) volume := by
    intro F G CF CG hFm hGm hFb hGb
    refine (hW_int.const_mul (max CF 0 * max CG 0)).mono'
      ((Complex.continuous_ofReal.measurable.comp hW_cont.measurable).mul
        (hFm.mul (Complex.continuous_conj.measurable.comp hGm))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ξ => ?_)
    rw [norm_mul, norm_mul, Complex.norm_real, RCLike.norm_conj, Real.norm_of_nonneg (hW_nn ξ),
      mul_comm (max CF 0 * max CG 0)]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul ((hFb ξ).trans (le_max_left _ _)) ((hGb ξ).trans (le_max_left _ _))
        (norm_nonneg _) (le_max_right _ _)) (hW_nn ξ)
  have hint_AA := hint_W A A (Qpts.card : ℝ) (Qpts.card : ℝ) hA_cont.measurable hA_cont.measurable hA_bd hA_bd
  have hint_AB := hint_W A B (Qpts.card : ℝ) ((P.L : ℝ) ^ d) hA_cont.measurable hB_meas hA_bd hB_bd
  have hint_BA := hint_W B A ((P.L : ℝ) ^ d) (Qpts.card : ℝ) hB_meas hA_cont.measurable hB_bd hA_bd
  have hint_BB := hint_W B B ((P.L : ℝ) ^ d) ((P.L : ℝ) ^ d) hB_meas hB_meas hB_bd hB_bd
  have hrow_y : ∀ v : Euc m,
      ((t ^ ((m : ℝ) / 2) * ∫ y : Fin d → ℝ in boxL, Real.exp (-Real.pi * t * ‖v - ψ y‖ ^ 2) : ℝ) : ℂ) =
      ∫ ξ : Euc m, (W ξ : ℂ) * (E ξ v * starRingEnd ℂ (B ξ)) := by
    intro v
    have hint_r : IntegrableOn (fun y : Fin d → ℝ => Real.exp (-Real.pi * t * ‖v - ψ y‖ ^ 2)) boxL :=
      (integrable_const (1 : ℝ)).mono'
        (Real.continuous_exp.measurable.comp
          (measurable_const.mul ((measurable_const.sub hψ_meas).norm.pow_const 2))).aestronglyMeasurable
        (Filter.Eventually.of_forall fun y => by
          rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
          exact Real.exp_le_one_iff.mpr (by rw [neg_mul, neg_mul]; linarith [show 0 ≤ Real.pi * t * ‖v - ψ y‖ ^ 2 by positivity]))
    rw [← integral_const_mul]
    have hcomm := Complex.ofRealCLM.integral_comp_comm (hint_r.const_mul (t ^ ((m : ℝ) / 2)))
    simp only [Complex.ofRealCLM_apply] at hcomm
    rw [← hcomm]
    simp_rw [hmd_char]
    let fFub : (Fin d → ℝ) → Euc m → ℂ := fun y ξ => (W ξ : ℂ) * (E ξ v * starRingEnd ℂ (E ξ (ψ y)))
    have hfub_int : Integrable (Function.uncurry fFub) ((volume.restrict boxL).prod volume) := by
      have hm : Measurable (Function.uncurry fFub) :=
        (Complex.continuous_ofReal.measurable.comp (hW_cont.measurable.comp measurable_snd)).mul
          (((hE_cont v).measurable.comp measurable_snd).mul
            (Complex.continuous_conj.measurable.comp hE_meas))
      refine ((integrable_const (1 : ℝ)).mul_prod hW_int).mono' hm.aestronglyMeasurable
        (Filter.Eventually.of_forall fun p => ?_)
      change ‖(W p.2 : ℂ) * (E p.2 v * starRingEnd ℂ (E p.2 (ψ p.1)))‖ ≤ 1 * W p.2
      rw [norm_mul, norm_mul, Complex.norm_real, RCLike.norm_conj, hE_norm, hE_norm,
        Real.norm_of_nonneg (hW_nn p.2), mul_one, mul_one, one_mul]
    rw [integral_integral_swap hfub_int]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    dsimp [fFub]
    rw [integral_const_mul, integral_const_mul, hB_conj ξ]
  have hrow_x : ∀ w : Euc m,
      ((t ^ ((m : ℝ) / 2) * ∫ x : Fin d → ℝ in boxL, Real.exp (-Real.pi * t * ‖ψ x - w‖ ^ 2) : ℝ) : ℂ) =
      ∫ ξ : Euc m, (W ξ : ℂ) * (B ξ * starRingEnd ℂ (E ξ w)) := by
    intro w
    have hsym : ∀ x : Fin d → ℝ, ‖ψ x - w‖ = ‖w - ψ x‖ := fun x => norm_sub_rev _ _
    simp_rw [hsym]
    have hconj := congr_arg (starRingEnd ℂ) (hrow_y w)
    rw [Complex.conj_ofReal, ← integral_conj] at hconj
    rw [hconj]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    simp only [map_mul, Complex.conj_ofReal, starRingEnd_self_apply]; ring
  have hT1 : ((t ^ ((m : ℝ) / 2) * ∑ p ∈ Qpts, ∑ q ∈ Qpts, Real.exp (-Real.pi * t * ‖ψ p - ψ q‖ ^ 2) : ℝ) : ℂ) =
      ∫ ξ : Euc m, (W ξ : ℂ) * (A ξ * starRingEnd ℂ (A ξ)) := by
    rw [Finset.mul_sum]; simp_rw [Finset.mul_sum, Complex.ofReal_sum, hmd_char]
    have hinner : ∀ p ∈ Qpts,
        (∑ q ∈ Qpts, ∫ ξ : Euc m, (W ξ : ℂ) * (E ξ (ψ p) * starRingEnd ℂ (E ξ (ψ q)))) =
        ∫ ξ : Euc m, (W ξ : ℂ) * (E ξ (ψ p) * starRingEnd ℂ (A ξ)) := by
      intro p _
      rw [← integral_finsetSum Qpts fun q _ =>
        hint_W (fun ξ => E ξ (ψ p)) (fun ξ => E ξ (ψ q)) 1 1
          (hE_cont (ψ p)).measurable (hE_cont (ψ q)).measurable
          (fun ξ => (hE_norm ξ (ψ p)).le) (fun ξ => (hE_norm ξ (ψ q)).le)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
      dsimp only
      rw [← hA_conj ξ, Finset.mul_sum, Finset.mul_sum]
    rw [Finset.sum_congr rfl hinner, ← integral_finsetSum Qpts fun p _ =>
      hint_W (fun ξ => E ξ (ψ p)) A 1 (Qpts.card : ℝ)
        (hE_cont (ψ p)).measurable hA_cont.measurable (fun ξ => (hE_norm ξ (ψ p)).le) hA_bd]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    dsimp [A]; rw [Finset.sum_mul, Finset.mul_sum]
  have hT2 : ((t ^ ((m : ℝ) / 2) * ∑ p ∈ Qpts, ∫ y : Fin d → ℝ in boxL, Real.exp (-Real.pi * t * ‖ψ p - ψ y‖ ^ 2) : ℝ) : ℂ) =
      ∫ ξ : Euc m, (W ξ : ℂ) * (A ξ * starRingEnd ℂ (B ξ)) := by
    rw [Finset.mul_sum, Complex.ofReal_sum]; simp_rw [hrow_y]
    rw [← integral_finsetSum Qpts fun p _ =>
      hint_W (fun ξ => E ξ (ψ p)) B 1 ((P.L : ℝ) ^ d)
        (hE_cont (ψ p)).measurable hB_meas (fun ξ => (hE_norm ξ (ψ p)).le) hB_bd]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    dsimp [A]; rw [Finset.sum_mul, Finset.mul_sum]
  have hint_q : ∀ q ∈ Qpts, IntegrableOn (fun x : Fin d → ℝ => Real.exp (-Real.pi * t * ‖ψ x - ψ q‖ ^ 2)) boxL := by
    intro q _
    refine (integrable_const (1 : ℝ)).mono'
      (Real.continuous_exp.measurable.comp
        (measurable_const.mul ((hψ_meas.sub measurable_const).norm.pow_const 2))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_le_one_iff.mpr (by rw [neg_mul, neg_mul]; linarith [show 0 ≤ Real.pi * t * ‖ψ x - ψ q‖ ^ 2 by positivity])
  have hT3 : ((t ^ ((m : ℝ) / 2) * ∫ x : Fin d → ℝ in boxL, ∑ q ∈ Qpts, Real.exp (-Real.pi * t * ‖ψ x - ψ q‖ ^ 2) : ℝ) : ℂ) =
      ∫ ξ : Euc m, (W ξ : ℂ) * (B ξ * starRingEnd ℂ (A ξ)) := by
    rw [integral_finsetSum Qpts hint_q, Finset.mul_sum, Complex.ofReal_sum]; simp_rw [hrow_x]
    rw [← integral_finsetSum Qpts fun q _ =>
      hint_W B (fun ξ => E ξ (ψ q)) ((P.L : ℝ) ^ d) 1
        hB_meas (hE_cont (ψ q)).measurable hB_bd (fun ξ => (hE_norm ξ (ψ q)).le)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    dsimp only
    rw [← hA_conj ξ, Finset.mul_sum, Finset.mul_sum]
  have hprod_real : Integrable (fun p : (Fin d → ℝ) × (Fin d → ℝ) =>
      Real.exp (-Real.pi * t * ‖ψ p.1 - ψ p.2‖ ^ 2))
      ((volume.restrict boxL).prod (volume.restrict boxL)) := by
    refine (integrable_const (1 : ℝ)).mono'
      (Real.continuous_exp.measurable.comp
        (measurable_const.mul (((hψ_meas.comp measurable_fst).sub (hψ_meas.comp measurable_snd)).norm.pow_const 2))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => ?_)
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_le_one_iff.mpr (by rw [neg_mul, neg_mul]; linarith [show 0 ≤ Real.pi * t * ‖ψ p.1 - ψ p.2‖ ^ 2 by positivity])
  have hT4 : ((t ^ ((m : ℝ) / 2) * ∫ x : Fin d → ℝ in boxL, ∫ y : Fin d → ℝ in boxL, Real.exp (-Real.pi * t * ‖ψ x - ψ y‖ ^ 2) : ℝ) : ℂ) =
      ∫ ξ : Euc m, (W ξ : ℂ) * (B ξ * starRingEnd ℂ (B ξ)) := by
    rw [← integral_const_mul]
    have hcomm := Complex.ofRealCLM.integral_comp_comm (hprod_real.integral_prod_left.const_mul (t ^ ((m : ℝ) / 2)))
    simp only [Complex.ofRealCLM_apply] at hcomm
    rw [← hcomm]
    simp_rw [hrow_y]
    let fFub : (Fin d → ℝ) → Euc m → ℂ := fun x ξ => (W ξ : ℂ) * (E ξ (ψ x) * starRingEnd ℂ (B ξ))
    have hfub_int : Integrable (Function.uncurry fFub) ((volume.restrict boxL).prod volume) := by
      have hm : Measurable (Function.uncurry fFub) :=
        (Complex.continuous_ofReal.measurable.comp (hW_cont.measurable.comp measurable_snd)).mul
          (hE_meas.mul (Complex.continuous_conj.measurable.comp (hB_meas.comp measurable_snd)))
      refine ((integrable_const ((P.L : ℝ) ^ d)).mul_prod hW_int).mono' hm.aestronglyMeasurable
        (Filter.Eventually.of_forall fun p => ?_)
      change ‖(W p.2 : ℂ) * (E p.2 (ψ p.1) * starRingEnd ℂ (B p.2))‖ ≤ (P.L : ℝ) ^ d * W p.2
      rw [norm_mul, norm_mul, Complex.norm_real, RCLike.norm_conj, hE_norm, one_mul,
        Real.norm_of_nonneg (hW_nn p.2), mul_comm ((P.L : ℝ) ^ d)]
      exact mul_le_mul_of_nonneg_left (hB_bd p.2) (hW_nn p.2)
    rw [integral_integral_swap hfub_int]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    dsimp [fFub]
    rw [integral_const_mul, integral_mul_const]
  have hce_eq : ((t ^ ((m : ℝ) / 2) * P.curvedCubeEnergy ψ Qpts t : ℝ) : ℂ) =
      ∫ ξ : Euc m, ((W ξ * ‖A ξ - B ξ‖ ^ 2 : ℝ) : ℂ) := by
    have hrew : t ^ ((m : ℝ) / 2) * P.curvedCubeEnergy ψ Qpts t =
        (t ^ ((m : ℝ) / 2) * ∑ p ∈ Qpts, ∑ q ∈ Qpts, Real.exp (-Real.pi * t * ‖ψ p - ψ q‖ ^ 2) -
         t ^ ((m : ℝ) / 2) * ∑ p ∈ Qpts, ∫ y : Fin d → ℝ in boxL, Real.exp (-Real.pi * t * ‖ψ p - ψ y‖ ^ 2)) -
        (t ^ ((m : ℝ) / 2) * (∫ x : Fin d → ℝ in boxL, ∑ q ∈ Qpts, Real.exp (-Real.pi * t * ‖ψ x - ψ q‖ ^ 2)) -
         t ^ ((m : ℝ) / 2) * (∫ x : Fin d → ℝ in boxL, ∫ y : Fin d → ℝ in boxL, Real.exp (-Real.pi * t * ‖ψ x - ψ y‖ ^ 2))) := by
      unfold curvedCubeEnergy; dsimp only
      rw [Finset.sum_sub_distrib, integral_sub (integrable_finsetSum Qpts hint_q) hprod_real.integral_prod_left]
      ring
    have hsub1 : Integrable (fun ξ : Euc m =>
        (W ξ : ℂ) * (A ξ * starRingEnd ℂ (A ξ)) - (W ξ : ℂ) * (A ξ * starRingEnd ℂ (B ξ))) volume :=
      hint_AA.sub hint_AB
    have hsub2 : Integrable (fun ξ : Euc m =>
        (W ξ : ℂ) * (B ξ * starRingEnd ℂ (A ξ)) - (W ξ : ℂ) * (B ξ * starRingEnd ℂ (B ξ))) volume :=
      hint_BA.sub hint_BB
    rw [hrew, Complex.ofReal_sub, Complex.ofReal_sub, Complex.ofReal_sub, hT1, hT2, hT3, hT4,
      ← integral_sub hint_AA hint_AB, ← integral_sub hint_BA hint_BB, ← integral_sub hsub1 hsub2]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    dsimp only
    have hnorm_sq : ((‖A ξ - B ξ‖ ^ 2 : ℝ) : ℂ) = (A ξ - B ξ) * starRingEnd ℂ (A ξ - B ξ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [Complex.ofReal_mul, hnorm_sq, map_sub]; ring
  have hint_nsq : Integrable (fun ξ : Euc m => W ξ * ‖A ξ - B ξ‖ ^ 2) volume := by
    refine (hW_int.const_mul (((Qpts.card : ℝ) + (P.L : ℝ) ^ d) ^ 2)).mono'
      (hW_cont.measurable.mul ((hA_cont.measurable.sub hB_meas).norm.pow_const 2)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ξ => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hW_nn ξ) (sq_nonneg _)), mul_comm (((Qpts.card : ℝ) + (P.L : ℝ) ^ d) ^ 2)]
    refine mul_le_mul_of_nonneg_left ?_ (hW_nn ξ)
    have h1 : ‖A ξ - B ξ‖ ≤ (Qpts.card : ℝ) + (P.L : ℝ) ^ d :=
      (norm_sub_le _ _).trans (add_le_add (hA_bd ξ) (hB_bd ξ))
    nlinarith [norm_nonneg (A ξ - B ξ)]
  have hcomm_r := Complex.ofRealCLM.integral_comp_comm hint_nsq
  simp only [Complex.ofRealCLM_apply] at hcomm_r
  rw [hcomm_r] at hce_eq
  have hval := Complex.ofReal_injective hce_eq
  have hnn : 0 ≤ ∫ ξ : Euc m, W ξ * ‖A ξ - B ξ‖ ^ 2 :=
    integral_nonneg fun ξ => mul_nonneg (hW_nn ξ) (sq_nonneg _)
  have htp : 0 < t ^ ((m : ℝ) / 2) := Real.rpow_pos_of_pos ht _
  nlinarith

/-- Curved-to-flat comparison and exact unbiased identity (Lemma 5.5(1), eqs. 5.24, 5.27). -/
theorem curvedCubeEnergy_unbiased_bounds {m : ℕ} (ψ : (Fin d → ℝ) → Euc m)
    (hψ_meas : Measurable ψ) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (hbiLip : ∀ x ∈ axisBox (fun _ => (0 : ℝ)) (fun _ => (P.L : ℝ)),
      ∀ y ∈ axisBox (fun _ => (0 : ℝ)) (fun _ => (P.L : ℝ)),
      (1 + ε)⁻¹ * ‖(EuclideanSpace.equiv (Fin d) ℝ).symm x - (EuclideanSpace.equiv (Fin d) ℝ).symm y‖ ≤
        ‖ψ x - ψ y‖ ∧
      ‖ψ x - ψ y‖ ≤
        (1 + ε) * ‖(EuclideanSpace.equiv (Fin d) ℝ).symm x - (EuclideanSpace.equiv (Fin d) ℝ).symm y‖)
    (t : ℝ) (ht : 0 < t) :
    0 ≤ (1 / (P.L : ℝ) ^ d) * ∫ ω, P.curvedCubeEnergy ψ (P.flatPts ω) t ∂P.muFlat ∧
    (1 / (P.L : ℝ) ^ d) * ∫ ω, P.curvedCubeEnergy ψ (P.flatPts ω) t ∂P.muFlat ≤
      16 * Real.pi * (d : ℝ) * (P.L : ℝ) ^ (d + 2) * t ∧
    (1 / (P.L : ℝ) ^ d) * ∫ ω, P.curvedCubeEnergy ψ (P.flatPts ω) t ∂P.muFlat ≤
      1 + P.S_flat (t * (1 + ε)⁻¹ ^ 2) - P.I_flat (t * (1 + ε) ^ 2) := by
  let boxL : Set (Fin d → ℝ) := axisBox (fun _ => (0 : ℝ)) (fun _ => (P.L : ℝ))
  have hboxL_meas : MeasurableSet boxL := measurableSet_axisBox _ _
  have : IsFiniteMeasure (volume.restrict boxL) :=
    ⟨by rw [Measure.restrict_apply_univ, volume_cubeL P.L_pos.le]; exact ENNReal.ofReal_lt_top⟩
  have hLpow_pos : 0 < (P.L : ℝ) ^ d := pow_pos P.L_pos d
  let Kψ : (Fin d → ℝ) → (Fin d → ℝ) → ℝ := fun x y => Real.exp (-Real.pi * t * ‖ψ x - ψ y‖ ^ 2)
  have hKψ_meas : Measurable (Function.uncurry Kψ) :=
    Real.continuous_exp.measurable.comp
      (measurable_const.mul (((hψ_meas.comp measurable_fst).sub (hψ_meas.comp measurable_snd)).norm.pow_const 2))
  have hKψ_symm : ∀ x y, Kψ x y = Kψ y x := fun x y => by dsimp [Kψ]; rw [norm_sub_rev]
  have hKψ_bd : ∀ x y, ‖Kψ x y‖ ≤ 1 := fun x y => by
    change |Real.exp (-Real.pi * t * ‖ψ x - ψ y‖ ^ 2)| ≤ 1
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (by rw [neg_mul, neg_mul]; linarith [show 0 ≤ Real.pi * t * ‖ψ x - ψ y‖ ^ 2 by positivity])
  let φrow : (Fin d → ℝ) → ℝ := fun x => ∫ y : Fin d → ℝ in boxL, Kψ x y
  have hφ_meas : Measurable φrow := hKψ_meas.stronglyMeasurable.integral_prod_right.measurable
  have hvol_eq : (volume.restrict boxL).real Set.univ = (P.L : ℝ) ^ d := by
    rw [Measure.real, Measure.restrict_apply_univ, volume_cubeL P.L_pos.le,
      ENNReal.toReal_ofReal (pow_nonneg P.L_pos.le d)]
  have hφ_bd : ∀ x, ‖φrow x‖ ≤ (P.L : ℝ) ^ d := fun x => by
    have h := norm_integral_le_of_norm_le_const (μ := volume.restrict boxL) (C := (1 : ℝ))
      (Filter.Eventually.of_forall fun y => hKψ_bd x y)
    rw [hvol_eq, one_mul] at h; exact h
  have hφ_int : IntegrableOn φrow boxL :=
    (integrable_const ((P.L : ℝ) ^ d)).mono' hφ_meas.aestronglyMeasurable (Filter.Eventually.of_forall hφ_bd)
  have hint_off := P.flatPts_pair_sum_integrable Kψ 1 hKψ_meas hKψ_symm hKψ_bd
  have hint_row := P.flatPts_sum_integrable φrow ((P.L : ℝ) ^ d) hφ_meas hφ_bd
  have hcurv_split_ae : ∀ᵐ ω ∂P.muFlat,
      P.curvedCubeEnergy ψ (P.flatPts ω) t =
      (P.L : ℝ) ^ d +
        (∑ p ∈ P.flatPts ω, ∑ q ∈ P.flatPts ω, if p = q then (0 : ℝ) else Kψ p q) -
        2 * (∑ p ∈ P.flatPts ω, φrow p) + ∫ x : Fin d → ℝ in boxL, φrow x := by
    filter_upwards [P.flatPts_ae_good] with ω ⟨_, _, _, _, hcard⟩
    unfold curvedCubeEnergy; dsimp only
    have hdiag : (∑ p ∈ P.flatPts ω, ∑ q ∈ P.flatPts ω, Kψ p q) =
        (P.L : ℝ) ^ d + ∑ p ∈ P.flatPts ω, ∑ q ∈ P.flatPts ω, if p = q then (0 : ℝ) else Kψ p q := by
      have heach : ∀ p ∈ P.flatPts ω, (∑ q ∈ P.flatPts ω, Kψ p q) =
          1 + ∑ q ∈ P.flatPts ω, if p = q then (0 : ℝ) else Kψ p q := by
        intro p hp
        rw [← Finset.add_sum_erase _ _ hp, ← Finset.add_sum_erase _ _ hp]
        simp only [Kψ, sub_self, norm_zero, zero_pow (by norm_num : 2 ≠ 0), mul_zero,
          Real.exp_zero, ↓reduceIte, zero_add]
        congr 1; refine Finset.sum_congr rfl fun q hq => by simp [(Finset.ne_of_mem_erase hq).symm]
      rw [Finset.sum_congr rfl heach, Finset.sum_add_distrib, Finset.sum_const, hcard,
        nsmul_eq_mul, mul_one, Nat.cast_pow]
    have hint_q : ∀ q ∈ P.flatPts ω, IntegrableOn (fun x : Fin d → ℝ => Kψ x q) boxL := fun q _ =>
      (integrable_const (1 : ℝ)).mono'
        (hKψ_meas.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun x => hKψ_bd x q)
    have hsym_int : (∫ x : Fin d → ℝ in boxL, ∑ q ∈ P.flatPts ω, Kψ x q) = ∑ p ∈ P.flatPts ω, φrow p := by
      rw [integral_finsetSum _ hint_q]
      refine Finset.sum_congr rfl fun p _ => setIntegral_congr_fun hboxL_meas fun x _ => hKψ_symm x p
    change (∑ p ∈ P.flatPts ω, ((∑ q ∈ P.flatPts ω, Kψ p q) - φrow p)) -
      (∫ x : Fin d → ℝ in boxL, ((∑ q ∈ P.flatPts ω, Kψ x q) - φrow x)) = _
    rw [Finset.sum_sub_distrib, integral_sub (integrable_finsetSum _ hint_q) hφ_int,
      hdiag, hsym_int]; ring
  have hint_curv : Integrable (fun ω => P.curvedCubeEnergy ψ (P.flatPts ω) t) P.muFlat :=
    ((((integrable_const _).add hint_off).sub (hint_row.const_mul 2)).add (integrable_const _)).congr
      (hcurv_split_ae.mono fun _ h => h.symm)
  -- Bound 1: nonnegativity
  have h0 : 0 ≤ (1 / (P.L : ℝ) ^ d) * ∫ ω, P.curvedCubeEnergy ψ (P.flatPts ω) t ∂P.muFlat :=
    mul_nonneg (by positivity) (integral_nonneg fun ω => P.curvedCubeEnergy_nonneg ψ hψ_meas (P.flatPts ω) t ht)
  -- Bound 2: `16 π d L^(d+2) t`
  have hpt_small_t : ∀ᵐ ω ∂P.muFlat,
      P.curvedCubeEnergy ψ (P.flatPts ω) t ≤ 16 * Real.pi * (d : ℝ) * (P.L : ℝ) ^ (2 * d + 2) * t := by
    filter_upwards [P.flatPts_ae_good] with ω ⟨_, hw, _, _, hcard⟩
    have hsub : ∀ p ∈ P.flatPts ω, p ∈ boxL := by
      intro p hp; unfold flatPts at hp
      rcases Finset.mem_union.mp hp with hp1 | hp2
      · rcases Finset.mem_image.mp hp1 with ⟨n, hn, rfl⟩; exact (Finset.mem_filter.mp hn).2
      · rcases Finset.mem_image.mp hp2 with ⟨k, _, rfl⟩; exact hw k
    have hdiam : ∀ x ∈ boxL, ∀ y ∈ boxL, ‖ψ x - ψ y‖ ^ 2 ≤ 4 * (d : ℝ) * (P.L : ℝ) ^ 2 := by
      intro x hx y hy
      have h1 := (hbiLip x hx y hy).2
      have h2 : ‖(EuclideanSpace.equiv (Fin d) ℝ).symm x - (EuclideanSpace.equiv (Fin d) ℝ).symm y‖ ^ 2 ≤
          (d : ℝ) * (P.L : ℝ) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        calc ∑ r : Fin d, ‖((EuclideanSpace.equiv (Fin d) ℝ).symm x - (EuclideanSpace.equiv (Fin d) ℝ).symm y) r‖ ^ 2
            ≤ ∑ _r : Fin d, (P.L : ℝ) ^ 2 := by
              refine Finset.sum_le_sum fun r _ => ?_
              change |x r - y r| ^ 2 ≤ (P.L : ℝ) ^ 2
              have hxr := hx r (Set.mem_univ r); have hyr := hy r (Set.mem_univ r)
              simp only [Set.mem_Icc] at hxr hyr
              have habs : |x r - y r| ≤ (P.L : ℝ) := by rw [abs_le]; constructor <;> linarith
              nlinarith [abs_nonneg (x r - y r)]
          _ = (d : ℝ) * (P.L : ℝ) ^ 2 := by simp [Finset.sum_const, Fintype.card_fin]
      have h1sq : ‖ψ x - ψ y‖ ^ 2 ≤ (1 + ε) ^ 2 * ((d : ℝ) * (P.L : ℝ) ^ 2) := by
        have hnn : 0 ≤ (1 + ε) * ‖(EuclideanSpace.equiv (Fin d) ℝ).symm x -
            (EuclideanSpace.equiv (Fin d) ℝ).symm y‖ := by positivity
        have hsq1 : ‖ψ x - ψ y‖ ^ 2 ≤ ((1 + ε) * ‖(EuclideanSpace.equiv (Fin d) ℝ).symm x -
            (EuclideanSpace.equiv (Fin d) ℝ).symm y‖) ^ 2 := by nlinarith [norm_nonneg (ψ x - ψ y)]
        have hsq2 : ((1 + ε) * ‖(EuclideanSpace.equiv (Fin d) ℝ).symm x -
            (EuclideanSpace.equiv (Fin d) ℝ).symm y‖) ^ 2 =
            (1 + ε) ^ 2 * ‖(EuclideanSpace.equiv (Fin d) ℝ).symm x -
              (EuclideanSpace.equiv (Fin d) ℝ).symm y‖ ^ 2 := by ring
        rw [hsq2] at hsq1
        exact hsq1.trans (mul_le_mul_of_nonneg_left h2 (sq_nonneg _))
      have h1e : (1 + ε) ^ 2 ≤ 4 := by nlinarith
      nlinarith [show 0 ≤ (d : ℝ) * (P.L : ℝ) ^ 2 by positivity]
    have hexp_diff : ∀ x ∈ boxL, ∀ y ∈ boxL,
        |Kψ x y - 1| ≤ 4 * Real.pi * (d : ℝ) * (P.L : ℝ) ^ 2 * t := by
      intro x hx y hy
      dsimp [Kψ]
      have hle1 : Real.exp (-Real.pi * t * ‖ψ x - ψ y‖ ^ 2) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by rw [neg_mul, neg_mul]; linarith [show 0 ≤ Real.pi * t * ‖ψ x - ψ y‖ ^ 2 by positivity])
      have hge : 1 - Real.pi * t * ‖ψ x - ψ y‖ ^ 2 ≤ Real.exp (-Real.pi * t * ‖ψ x - ψ y‖ ^ 2) := by
        linarith [Real.add_one_le_exp (-Real.pi * t * ‖ψ x - ψ y‖ ^ 2)]
      rw [abs_of_nonpos (by linarith)]
      have hd_bd := hdiam x hx y hy
      have hpit : 0 ≤ Real.pi * t := by positivity
      nlinarith [hpit, hd_bd]
    let K1 : (Fin d → ℝ) → (Fin d → ℝ) → ℝ := fun x y => Kψ x y - 1
    have hrow_eq : ∀ x : Fin d → ℝ,
        ((∑ q ∈ P.flatPts ω, Kψ x q) - ∫ y : Fin d → ℝ in boxL, Kψ x y) =
        ((∑ q ∈ P.flatPts ω, K1 x q) - ∫ y : Fin d → ℝ in boxL, K1 x y) := by
      intro x
      have hint1 : IntegrableOn (fun y : Fin d → ℝ => Kψ x y) boxL :=
        (integrable_const (1 : ℝ)).mono'
          (hKψ_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
          (Filter.Eventually.of_forall fun y => hKψ_bd x y)
      dsimp [K1]
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
        integral_sub hint1 (integrable_const (1 : ℝ)), integral_const, hvol_eq, smul_eq_mul, mul_one,
        hcard, Nat.cast_pow]; ring
    set B : ℝ := 4 * Real.pi * (d : ℝ) * (P.L : ℝ) ^ 2 * t
    have hrow_bd : ∀ x ∈ boxL, |(∑ q ∈ P.flatPts ω, K1 x q) - ∫ y : Fin d → ℝ in boxL, K1 x y| ≤ 2 * (P.L : ℝ) ^ d * B := by
      intro x hx
      have h1 : |∑ q ∈ P.flatPts ω, K1 x q| ≤ (P.L : ℝ) ^ d * B := by
        calc |∑ q ∈ P.flatPts ω, K1 x q|
            ≤ ∑ q ∈ P.flatPts ω, |K1 x q| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _q ∈ P.flatPts ω, B := Finset.sum_le_sum fun q hq => hexp_diff x hx q (hsub q hq)
          _ = (P.L : ℝ) ^ d * B := by rw [Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_pow]
      have h2 : |∫ y : Fin d → ℝ in boxL, K1 x y| ≤ (P.L : ℝ) ^ d * B := by
        rw [← Real.norm_eq_abs]
        have hbd : ‖∫ y : Fin d → ℝ in boxL, K1 x y‖ ≤ B * (volume.restrict boxL).real Set.univ :=
          norm_integral_le_of_norm_le_const (by
            filter_upwards [ae_restrict_mem hboxL_meas] with y hy
            rw [Real.norm_eq_abs]; exact hexp_diff x hx y hy)
        rw [hvol_eq] at hbd; linarith
      calc |(∑ q ∈ P.flatPts ω, K1 x q) - ∫ y : Fin d → ℝ in boxL, K1 x y|
          ≤ |∑ q ∈ P.flatPts ω, K1 x q| + |∫ y : Fin d → ℝ in boxL, K1 x y| := abs_sub _ _
        _ ≤ (P.L : ℝ) ^ d * B + (P.L : ℝ) ^ d * B := add_le_add h1 h2
        _ = 2 * (P.L : ℝ) ^ d * B := by ring
    have hsum_bd : |∑ p ∈ P.flatPts ω, ((∑ q ∈ P.flatPts ω, K1 p q) - ∫ y : Fin d → ℝ in boxL, K1 p y)| ≤
        2 * (P.L : ℝ) ^ (2 * d) * B := by
      calc _ ≤ ∑ p ∈ P.flatPts ω, |(∑ q ∈ P.flatPts ω, K1 p q) - ∫ y : Fin d → ℝ in boxL, K1 p y| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _p ∈ P.flatPts ω, (2 * (P.L : ℝ) ^ d * B) :=
            Finset.sum_le_sum fun p hp => hrow_bd p (hsub p hp)
        _ = 2 * (P.L : ℝ) ^ (2 * d) * B := by
            rw [Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_pow, two_mul d, pow_add]; ring
    have hint_bd : |∫ x : Fin d → ℝ in boxL, ((∑ q ∈ P.flatPts ω, K1 x q) - ∫ y : Fin d → ℝ in boxL, K1 x y)| ≤
        2 * (P.L : ℝ) ^ (2 * d) * B := by
      rw [← Real.norm_eq_abs]
      have hbd : ‖∫ x : Fin d → ℝ in boxL, ((∑ q ∈ P.flatPts ω, K1 x q) - ∫ y : Fin d → ℝ in boxL, K1 x y)‖ ≤
          (2 * (P.L : ℝ) ^ d * B) * (volume.restrict boxL).real Set.univ :=
        norm_integral_le_of_norm_le_const (by
          filter_upwards [ae_restrict_mem hboxL_meas] with x hx
          rw [Real.norm_eq_abs]; exact hrow_bd x hx)
      rw [hvol_eq] at hbd
      have hrew2 : 2 * (P.L : ℝ) ^ d * B * (P.L : ℝ) ^ d = 2 * (P.L : ℝ) ^ (2 * d) * B := by
        rw [two_mul d, pow_add]; ring
      linarith
    have hrew_e : P.curvedCubeEnergy ψ (P.flatPts ω) t =
        (∑ p ∈ P.flatPts ω, ((∑ q ∈ P.flatPts ω, K1 p q) - ∫ y : Fin d → ℝ in boxL, K1 p y)) -
          ∫ x : Fin d → ℝ in boxL, ((∑ q ∈ P.flatPts ω, K1 x q) - ∫ y : Fin d → ℝ in boxL, K1 x y) := by
      unfold curvedCubeEnergy; dsimp only
      change (∑ p ∈ P.flatPts ω, ((∑ q ∈ P.flatPts ω, Kψ p q) - ∫ y : Fin d → ℝ in boxL, Kψ p y)) -
        ∫ x : Fin d → ℝ in boxL, ((∑ q ∈ P.flatPts ω, Kψ x q) - ∫ y : Fin d → ℝ in boxL, Kψ x y) = _
      simp_rw [hrow_eq]
    rw [hrew_e]
    have htot : |(∑ p ∈ P.flatPts ω, ((∑ q ∈ P.flatPts ω, K1 p q) - ∫ y : Fin d → ℝ in boxL, K1 p y)) -
        ∫ x : Fin d → ℝ in boxL, ((∑ q ∈ P.flatPts ω, K1 x q) - ∫ y : Fin d → ℝ in boxL, K1 x y)| ≤
        16 * Real.pi * (d : ℝ) * (P.L : ℝ) ^ (2 * d + 2) * t := by
      calc _ ≤ 2 * (P.L : ℝ) ^ (2 * d) * B + 2 * (P.L : ℝ) ^ (2 * d) * B :=
            (abs_sub _ _).trans (add_le_add hsum_bd hint_bd)
        _ = 16 * Real.pi * (d : ℝ) * (P.L : ℝ) ^ (2 * d + 2) * t := by
            dsimp [B]; rw [pow_add]; ring
    exact (le_abs_self _).trans htot
  have h1 : (1 / (P.L : ℝ) ^ d) * ∫ ω, P.curvedCubeEnergy ψ (P.flatPts ω) t ∂P.muFlat ≤
      16 * Real.pi * (d : ℝ) * (P.L : ℝ) ^ (d + 2) * t := by
    have hle : (∫ ω, P.curvedCubeEnergy ψ (P.flatPts ω) t ∂P.muFlat) ≤
        16 * Real.pi * (d : ℝ) * (P.L : ℝ) ^ (2 * d + 2) * t := by
      calc _ ≤ ∫ _ω, (16 * Real.pi * (d : ℝ) * (P.L : ℝ) ^ (2 * d + 2) * t) ∂P.muFlat :=
            integral_mono_ae hint_curv (integrable_const _) hpt_small_t
        _ = 16 * Real.pi * (d : ℝ) * (P.L : ℝ) ^ (2 * d + 2) * t := by
            rw [integral_const, probReal_univ, one_smul]
    calc (1 / (P.L : ℝ) ^ d) * ∫ ω, P.curvedCubeEnergy ψ (P.flatPts ω) t ∂P.muFlat
        ≤ (1 / (P.L : ℝ) ^ d) * (16 * Real.pi * (d : ℝ) * (P.L : ℝ) ^ (2 * d + 2) * t) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = 16 * Real.pi * (d : ℝ) * (P.L : ℝ) ^ (d + 2) * t := by
          have hpow : (P.L : ℝ) ^ (2 * d + 2) = (P.L : ℝ) ^ d * (P.L : ℝ) ^ (d + 2) := by
            rw [← pow_add]; congr 1; omega
          rw [hpow]; field_simp [hLpow_pos.ne']
  -- Bound 3: exact unbiased identity + `(1 + ε)`-bi-Lipschitz comparison
  have h2 : (1 / (P.L : ℝ) ^ d) * ∫ ω, P.curvedCubeEnergy ψ (P.flatPts ω) t ∂P.muFlat ≤
      1 + P.S_flat (t * (1 + ε)⁻¹ ^ 2) - P.I_flat (t * (1 + ε) ^ 2) := by
    have hunb := P.flatPts_unbiased_sum φrow hφ_int
    have hexact : (1 / (P.L : ℝ) ^ d) * ∫ ω, P.curvedCubeEnergy ψ (P.flatPts ω) t ∂P.muFlat =
        1 + (1 / (P.L : ℝ) ^ d) * (∫ ω, (∑ p ∈ P.flatPts ω, ∑ q ∈ P.flatPts ω,
              if p = q then (0 : ℝ) else Kψ p q) ∂P.muFlat) -
          (1 / (P.L : ℝ) ^ d) * (∫ x : Fin d → ℝ in boxL, φrow x) := by
      have hi1 : Integrable (fun ω => (P.L : ℝ) ^ d +
          ∑ p ∈ P.flatPts ω, ∑ q ∈ P.flatPts ω, if p = q then (0 : ℝ) else Kψ p q) P.muFlat :=
        (integrable_const ((P.L : ℝ) ^ d)).add hint_off
      have hi2 : Integrable (fun ω => ((P.L : ℝ) ^ d +
          ∑ p ∈ P.flatPts ω, ∑ q ∈ P.flatPts ω, if p = q then (0 : ℝ) else Kψ p q) -
          2 * ∑ p ∈ P.flatPts ω, φrow p) P.muFlat :=
        hi1.sub (hint_row.const_mul 2)
      rw [integral_congr_ae hcurv_split_ae,
        integral_add hi2 (integrable_const (∫ x : Fin d → ℝ in boxL, φrow x)),
        integral_sub hi1 (hint_row.const_mul 2),
        integral_add (integrable_const ((P.L : ℝ) ^ d)) hint_off,
        integral_const_mul, integral_const, integral_const, probReal_univ, one_smul, one_smul, hunb]
      field_simp [hLpow_pos.ne']; ring
    rw [hexact]
    have hgp_meas1 : Measurable (Function.uncurry (gaussProd (d := d) (t * (1 + ε)⁻¹ ^ 2))) :=
      (by unfold gaussProd gauss1D; refine continuous_finsetProd _ fun _ _ => by fun_prop :
        Continuous (Function.uncurry (gaussProd (d := d) (t * (1 + ε)⁻¹ ^ 2)))).measurable
    have hgp_symm1 : ∀ x y : Fin d → ℝ, gaussProd (t * (1 + ε)⁻¹ ^ 2) x y =
        gaussProd (t * (1 + ε)⁻¹ ^ 2) y x := fun x y => by
      rw [gaussProd_eq_exp_norm_sq, gaussProd_eq_exp_norm_sq, norm_sub_rev]
    have hgp_bd1 : ∀ x y : Fin d → ℝ, ‖gaussProd (t * (1 + ε)⁻¹ ^ 2) x y‖ ≤ 1 := fun x y => by
      rw [gaussProd_eq_exp_norm_sq, Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact Real.exp_le_one_iff.mpr (by rw [neg_mul, neg_mul]; linarith [show 0 ≤ Real.pi * (t * (1 + ε)⁻¹ ^ 2) *
        ‖(EuclideanSpace.equiv (Fin d) ℝ).symm x - (EuclideanSpace.equiv (Fin d) ℝ).symm y‖ ^ 2 by positivity])
    have hint_off_flat := P.flatPts_pair_sum_integrable (gaussProd (t * (1 + ε)⁻¹ ^ 2)) 1
      hgp_meas1 hgp_symm1 hgp_bd1
    have hoff_le : (∫ ω, (∑ p ∈ P.flatPts ω, ∑ q ∈ P.flatPts ω,
          if p = q then (0 : ℝ) else Kψ p q) ∂P.muFlat) ≤
        ∫ ω, (∑ p ∈ P.flatPts ω, ∑ q ∈ P.flatPts ω,
          if p = q then (0 : ℝ) else gaussProd (t * (1 + ε)⁻¹ ^ 2) p q) ∂P.muFlat := by
      refine integral_mono_ae hint_off hint_off_flat ?_
      filter_upwards [P.flatPts_ae_good] with ω ⟨_, hw, _, _, _⟩
      have hsub : ∀ p ∈ P.flatPts ω, p ∈ boxL := by
        intro p hp; unfold flatPts at hp
        rcases Finset.mem_union.mp hp with hp1 | hp2
        · rcases Finset.mem_image.mp hp1 with ⟨n, hn, rfl⟩; exact (Finset.mem_filter.mp hn).2
        · rcases Finset.mem_image.mp hp2 with ⟨k, _, rfl⟩; exact hw k
      refine Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun q hq => ?_
      by_cases heq : p = q
      · simp [heq]
      · simp only [heq, ↓reduceIte, Kψ, gaussProd_eq_exp_norm_sq]
        apply Real.exp_le_exp.mpr
        have h1 := (hbiLip p (hsub p hp) q (hsub q hq)).1
        have hsq : (1 + ε)⁻¹ ^ 2 * ‖(EuclideanSpace.equiv (Fin d) ℝ).symm p -
            (EuclideanSpace.equiv (Fin d) ℝ).symm q‖ ^ 2 ≤ ‖ψ p - ψ q‖ ^ 2 := by
          have hnn : 0 ≤ (1 + ε)⁻¹ * ‖(EuclideanSpace.equiv (Fin d) ℝ).symm p -
              (EuclideanSpace.equiv (Fin d) ℝ).symm q‖ := by positivity
          nlinarith [norm_nonneg (ψ p - ψ q)]
        have hpit : 0 ≤ Real.pi * t := by positivity
        nlinarith [hpit, hsq]
    have hbg_ge : (∫ x : Fin d → ℝ in boxL, ∫ y : Fin d → ℝ in boxL, gaussProd (t * (1 + ε) ^ 2) x y) ≤
        ∫ x : Fin d → ℝ in boxL, φrow x := by
      have hcont_g : Continuous (fun p : (Fin d → ℝ) × (Fin d → ℝ) => gaussProd (t * (1 + ε) ^ 2) p.1 p.2) := by
        unfold gaussProd gauss1D; refine continuous_finsetProd _ fun _ _ => by fun_prop
      have hint_g : IntegrableOn (fun x : Fin d → ℝ => ∫ y : Fin d → ℝ in boxL, gaussProd (t * (1 + ε) ^ 2) x y) boxL := by
        have hprod : Integrable (fun p : (Fin d → ℝ) × (Fin d → ℝ) => gaussProd (t * (1 + ε) ^ 2) p.1 p.2)
            ((volume.restrict boxL).prod (volume.restrict boxL)) :=
          (integrable_const (1 : ℝ)).mono' hcont_g.measurable.aestronglyMeasurable
            (Filter.Eventually.of_forall fun p => by
              rw [gaussProd_eq_exp_norm_sq, Real.norm_of_nonneg (Real.exp_nonneg _)]
              exact Real.exp_le_one_iff.mpr (by rw [neg_mul, neg_mul]; linarith [show 0 ≤ Real.pi * (t * (1 + ε) ^ 2) *
                ‖(EuclideanSpace.equiv (Fin d) ℝ).symm p.1 - (EuclideanSpace.equiv (Fin d) ℝ).symm p.2‖ ^ 2 by positivity]))
        exact hprod.integral_prod_left
      refine setIntegral_mono_on hint_g hφ_int hboxL_meas fun x hx => ?_
      have hint_y_g : IntegrableOn (fun y : Fin d → ℝ => gaussProd (t * (1 + ε) ^ 2) x y) boxL :=
        (hcont_g.comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact
          (isCompact_axisBox _ _)
      have hint_y_ψ : IntegrableOn (fun y : Fin d → ℝ => Kψ x y) boxL :=
        (integrable_const (1 : ℝ)).mono'
          (hKψ_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
          (Filter.Eventually.of_forall fun y => hKψ_bd x y)
      refine setIntegral_mono_on hint_y_g hint_y_ψ hboxL_meas fun y hy => ?_
      rw [gaussProd_eq_exp_norm_sq]; dsimp [Kψ]
      apply Real.exp_le_exp.mpr
      have h1 := (hbiLip x hx y hy).2
      have hsq : ‖ψ x - ψ y‖ ^ 2 ≤ (1 + ε) ^ 2 * ‖(EuclideanSpace.equiv (Fin d) ℝ).symm x -
          (EuclideanSpace.equiv (Fin d) ℝ).symm y‖ ^ 2 := by
        have hnn : 0 ≤ (1 + ε) * ‖(EuclideanSpace.equiv (Fin d) ℝ).symm x -
            (EuclideanSpace.equiv (Fin d) ℝ).symm y‖ := by positivity
        nlinarith [norm_nonneg (ψ x - ψ y)]
      have hpit : 0 ≤ Real.pi * t := by positivity
      nlinarith [hpit, hsq]
    unfold S_flat I_flat
    have hmul1 := mul_le_mul_of_nonneg_left hoff_le (show 0 ≤ 1 / (P.L : ℝ) ^ d by positivity)
    have hmul2 := mul_le_mul_of_nonneg_left hbg_ge (show 0 ≤ 1 / (P.L : ℝ) ^ d by positivity)
    linarith
  exact ⟨h0, h1, h2⟩

/-- Flat-cube nonnegativity `0 ≤ D_flat t` (`t > 0`). -/
lemma D_flat_nonneg (t : ℝ) (ht : 0 < t) : 0 ≤ P.D_flat t := by
  unfold D_flat
  refine mul_nonneg (by positivity) (integral_nonneg fun ω => ?_)
  have heq : boxGaussEnergy (fun _ => (0 : ℝ)) (fun _ => (P.L : ℝ))
      (fun _ => (0 : ℝ)) (fun _ => (P.L : ℝ)) (P.flatPts ω) (P.flatPts ω) t =
      P.curvedCubeEnergy (fun x => (EuclideanSpace.equiv (Fin d) ℝ).symm x) (P.flatPts ω) t := by
    unfold boxGaussEnergy curvedCubeEnergy; dsimp only; simp_rw [gaussProd_eq_exp_norm_sq]
  rw [heq]
  exact P.curvedCubeEnergy_nonneg _ (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.measurable _ t ht

/-- Exact flat-cube unbiased identity `D_flat t = 1 + S_flat t - I_flat t` (eq. 5.27). -/
lemma D_flat_eq (t : ℝ) (ht : 0 < t) : P.D_flat t = 1 + P.S_flat t - P.I_flat t := by
  let boxL : Set (Fin d → ℝ) := axisBox (fun _ => (0 : ℝ)) (fun _ => (P.L : ℝ))
  have hboxL_meas : MeasurableSet boxL := measurableSet_axisBox _ _
  have : IsFiniteMeasure (volume.restrict boxL) :=
    ⟨by rw [Measure.restrict_apply_univ, volume_cubeL P.L_pos.le]; exact ENNReal.ofReal_lt_top⟩
  have hLpow_pos : 0 < (P.L : ℝ) ^ d := pow_pos P.L_pos d
  have hgp_cont : Continuous (Function.uncurry (gaussProd (d := d) t)) := by
    unfold gaussProd gauss1D; refine continuous_finsetProd _ fun _ _ => by fun_prop
  have hgp_symm : ∀ x y : Fin d → ℝ, gaussProd t x y = gaussProd t y x := fun x y => by
    rw [gaussProd_eq_exp_norm_sq, gaussProd_eq_exp_norm_sq, norm_sub_rev]
  have hgp_bd : ∀ x y : Fin d → ℝ, ‖gaussProd t x y‖ ≤ 1 := fun x y => by
    rw [gaussProd_eq_exp_norm_sq, Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_le_one_iff.mpr (by rw [neg_mul, neg_mul]; linarith [show 0 ≤ Real.pi * t *
      ‖(EuclideanSpace.equiv (Fin d) ℝ).symm x - (EuclideanSpace.equiv (Fin d) ℝ).symm y‖ ^ 2 by positivity])
  let φrow : (Fin d → ℝ) → ℝ := fun x => ∫ y : Fin d → ℝ in boxL, gaussProd t x y
  have hφ_meas : Measurable φrow := hgp_cont.measurable.stronglyMeasurable.integral_prod_right.measurable
  have hvol_eq : (volume.restrict boxL).real Set.univ = (P.L : ℝ) ^ d := by
    rw [Measure.real, Measure.restrict_apply_univ, volume_cubeL P.L_pos.le,
      ENNReal.toReal_ofReal (pow_nonneg P.L_pos.le d)]
  have hφ_bd : ∀ x, ‖φrow x‖ ≤ (P.L : ℝ) ^ d := fun x => by
    have h := norm_integral_le_of_norm_le_const (μ := volume.restrict boxL) (C := (1 : ℝ))
      (Filter.Eventually.of_forall fun y => hgp_bd x y)
    rw [hvol_eq, one_mul] at h; exact h
  have hφ_int : IntegrableOn φrow boxL :=
    (integrable_const ((P.L : ℝ) ^ d)).mono' hφ_meas.aestronglyMeasurable (Filter.Eventually.of_forall hφ_bd)
  have hint_off := P.flatPts_pair_sum_integrable (gaussProd t) 1 hgp_cont.measurable hgp_symm hgp_bd
  have hint_row := P.flatPts_sum_integrable φrow ((P.L : ℝ) ^ d) hφ_meas hφ_bd
  have hunb := P.flatPts_unbiased_sum φrow hφ_int
  have hsplit_ae : ∀ᵐ ω ∂P.muFlat,
      boxGaussEnergy (fun _ => (0 : ℝ)) (fun _ => (P.L : ℝ))
        (fun _ => (0 : ℝ)) (fun _ => (P.L : ℝ)) (P.flatPts ω) (P.flatPts ω) t =
      (P.L : ℝ) ^ d +
        (∑ p ∈ P.flatPts ω, ∑ q ∈ P.flatPts ω, if p = q then (0 : ℝ) else gaussProd t p q) -
        2 * (∑ p ∈ P.flatPts ω, φrow p) + ∫ x : Fin d → ℝ in boxL, φrow x := by
    filter_upwards [P.flatPts_ae_good] with ω ⟨_, _, _, _, hcard⟩
    unfold boxGaussEnergy
    have hdiag : (∑ p ∈ P.flatPts ω, ∑ q ∈ P.flatPts ω, gaussProd t p q) =
        (P.L : ℝ) ^ d + ∑ p ∈ P.flatPts ω, ∑ q ∈ P.flatPts ω,
          if p = q then (0 : ℝ) else gaussProd t p q := by
      have heach : ∀ p ∈ P.flatPts ω,
          (∑ q ∈ P.flatPts ω, gaussProd t p q) =
          1 + ∑ q ∈ P.flatPts ω, if p = q then (0 : ℝ) else gaussProd t p q := by
        intro p hp
        rw [← Finset.add_sum_erase _ _ hp, ← Finset.add_sum_erase _ _ hp]
        simp only [gaussProd_eq_exp_norm_sq, sub_self, norm_zero, zero_pow (by norm_num : 2 ≠ 0),
          mul_zero, Real.exp_zero, ↓reduceIte, zero_add]
        congr 1; refine Finset.sum_congr rfl fun q hq => by simp [(Finset.ne_of_mem_erase hq).symm]
      rw [Finset.sum_congr rfl heach, Finset.sum_add_distrib, Finset.sum_const, hcard,
        nsmul_eq_mul, mul_one, Nat.cast_pow]
    have hint_q : ∀ q ∈ P.flatPts ω, IntegrableOn (fun x : Fin d → ℝ => gaussProd t x q) boxL := fun q _ =>
      (hgp_cont.comp (continuous_id.prodMk continuous_const)).continuousOn.integrableOn_compact
        (isCompact_axisBox _ _)
    have hsym_int : (∫ x : Fin d → ℝ in boxL, ∑ q ∈ P.flatPts ω, gaussProd t x q) = ∑ p ∈ P.flatPts ω, φrow p := by
      rw [integral_finsetSum _ hint_q]
      refine Finset.sum_congr rfl fun p _ => setIntegral_congr_fun hboxL_meas fun x _ => hgp_symm x p
    rw [Finset.sum_sub_distrib, integral_sub (integrable_finsetSum _ hint_q) hφ_int,
      hdiag, hsym_int]; ring
  unfold D_flat S_flat I_flat
  have hi1 : Integrable (fun ω => (P.L : ℝ) ^ d +
      ∑ p ∈ P.flatPts ω, ∑ q ∈ P.flatPts ω, if p = q then (0 : ℝ) else gaussProd t p q) P.muFlat :=
    (integrable_const ((P.L : ℝ) ^ d)).add hint_off
  have hi2 : Integrable (fun ω => ((P.L : ℝ) ^ d +
      ∑ p ∈ P.flatPts ω, ∑ q ∈ P.flatPts ω, if p = q then (0 : ℝ) else gaussProd t p q) -
      2 * ∑ p ∈ P.flatPts ω, φrow p) P.muFlat :=
    hi1.sub (hint_row.const_mul 2)
  rw [integral_congr_ae hsplit_ae,
    integral_add hi2 (integrable_const (∫ x : Fin d → ℝ in boxL, φrow x)),
    integral_sub hi1 (hint_row.const_mul 2),
    integral_add (integrable_const ((P.L : ℝ) ^ d)) hint_off,
    integral_const_mul, integral_const, integral_const, probReal_univ, one_smul, one_smul, hunb]
  dsimp [φrow]
  field_simp [hLpow_pos.ne']; ring

/-- Integrability of `ω ↦ boxGaussEnergy 0 L 0 L (flatPts ω) (flatPts ω) t` w.r.t. `muFlat`. -/
lemma boxGaussEnergy_flatPts_integrable (t : ℝ) (ht : 0 < t) :
    Integrable (fun ω => boxGaussEnergy (fun _ => (0 : ℝ)) (fun _ => (P.L : ℝ))
      (fun _ => (0 : ℝ)) (fun _ => (P.L : ℝ)) (P.flatPts ω) (P.flatPts ω) t) P.muFlat := by
  let boxL : Set (Fin d → ℝ) := axisBox (fun _ => (0 : ℝ)) (fun _ => (P.L : ℝ))
  have hboxL_meas : MeasurableSet boxL := measurableSet_axisBox _ _
  have : IsFiniteMeasure (volume.restrict boxL) :=
    ⟨by rw [Measure.restrict_apply_univ, volume_cubeL P.L_pos.le]; exact ENNReal.ofReal_lt_top⟩
  have hgp_cont : Continuous (Function.uncurry (gaussProd (d := d) t)) := by
    unfold gaussProd gauss1D; refine continuous_finsetProd _ fun _ _ => by fun_prop
  have hgp_symm : ∀ x y : Fin d → ℝ, gaussProd t x y = gaussProd t y x := fun x y => by
    rw [gaussProd_eq_exp_norm_sq, gaussProd_eq_exp_norm_sq, norm_sub_rev]
  have hgp_bd : ∀ x y : Fin d → ℝ, ‖gaussProd t x y‖ ≤ 1 := fun x y => by
    rw [gaussProd_eq_exp_norm_sq, Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_le_one_iff.mpr (by rw [neg_mul, neg_mul]; linarith [show 0 ≤ Real.pi * t *
      ‖(EuclideanSpace.equiv (Fin d) ℝ).symm x - (EuclideanSpace.equiv (Fin d) ℝ).symm y‖ ^ 2 by positivity])
  let φrow : (Fin d → ℝ) → ℝ := fun x => ∫ y : Fin d → ℝ in boxL, gaussProd t x y
  have hφ_meas : Measurable φrow := hgp_cont.measurable.stronglyMeasurable.integral_prod_right.measurable
  have hvol_eq : (volume.restrict boxL).real Set.univ = (P.L : ℝ) ^ d := by
    rw [Measure.real, Measure.restrict_apply_univ, volume_cubeL P.L_pos.le,
      ENNReal.toReal_ofReal (pow_nonneg P.L_pos.le d)]
  have hφ_bd : ∀ x, ‖φrow x‖ ≤ (P.L : ℝ) ^ d := fun x => by
    have h := norm_integral_le_of_norm_le_const (μ := volume.restrict boxL) (C := (1 : ℝ))
      (Filter.Eventually.of_forall fun y => hgp_bd x y)
    rw [hvol_eq, one_mul] at h; exact h
  have hφ_int : IntegrableOn φrow boxL :=
    (integrable_const ((P.L : ℝ) ^ d)).mono' hφ_meas.aestronglyMeasurable (Filter.Eventually.of_forall hφ_bd)
  have hint_off := P.flatPts_pair_sum_integrable (gaussProd t) 1 hgp_cont.measurable hgp_symm hgp_bd
  have hint_row := P.flatPts_sum_integrable φrow ((P.L : ℝ) ^ d) hφ_meas hφ_bd
  have hi1 : Integrable (fun ω => (P.L : ℝ) ^ d +
      ∑ p ∈ P.flatPts ω, ∑ q ∈ P.flatPts ω, if p = q then (0 : ℝ) else gaussProd t p q) P.muFlat :=
    (integrable_const ((P.L : ℝ) ^ d)).add hint_off
  have hi2 : Integrable (fun ω => ((P.L : ℝ) ^ d +
      ∑ p ∈ P.flatPts ω, ∑ q ∈ P.flatPts ω, if p = q then (0 : ℝ) else gaussProd t p q) -
      2 * ∑ p ∈ P.flatPts ω, φrow p) P.muFlat :=
    hi1.sub (hint_row.const_mul 2)
  have hi3 : Integrable (fun ω => (((P.L : ℝ) ^ d +
      ∑ p ∈ P.flatPts ω, ∑ q ∈ P.flatPts ω, if p = q then (0 : ℝ) else gaussProd t p q) -
      2 * ∑ p ∈ P.flatPts ω, φrow p) + ∫ x : Fin d → ℝ in boxL, φrow x) P.muFlat :=
    hi2.add (integrable_const (∫ x : Fin d → ℝ in boxL, φrow x))
  refine hi3.congr ?_
  filter_upwards [P.flatPts_ae_good] with ω ⟨_, _, _, _, hcard⟩
  symm; unfold boxGaussEnergy
  have hdiag : (∑ p ∈ P.flatPts ω, ∑ q ∈ P.flatPts ω, gaussProd t p q) =
      (P.L : ℝ) ^ d + ∑ p ∈ P.flatPts ω, ∑ q ∈ P.flatPts ω,
        if p = q then (0 : ℝ) else gaussProd t p q := by
    have heach : ∀ p ∈ P.flatPts ω,
        (∑ q ∈ P.flatPts ω, gaussProd t p q) =
        1 + ∑ q ∈ P.flatPts ω, if p = q then (0 : ℝ) else gaussProd t p q := by
      intro p hp
      rw [← Finset.add_sum_erase _ _ hp, ← Finset.add_sum_erase _ _ hp]
      simp only [gaussProd_eq_exp_norm_sq, sub_self, norm_zero, zero_pow (by norm_num : 2 ≠ 0),
        mul_zero, Real.exp_zero, ↓reduceIte, zero_add]
      congr 1; refine Finset.sum_congr rfl fun q hq => by simp [(Finset.ne_of_mem_erase hq).symm]
    rw [Finset.sum_congr rfl heach, Finset.sum_add_distrib, Finset.sum_const, hcard,
      nsmul_eq_mul, mul_one, Nat.cast_pow]
  have hint_q : ∀ q ∈ P.flatPts ω, IntegrableOn (fun x : Fin d → ℝ => gaussProd t x q) boxL := fun q _ =>
    (hgp_cont.comp (continuous_id.prodMk continuous_const)).continuousOn.integrableOn_compact
      (isCompact_axisBox _ _)
  have hsym_int : (∫ x : Fin d → ℝ in boxL, ∑ q ∈ P.flatPts ω, gaussProd t x q) = ∑ p ∈ P.flatPts ω, φrow p := by
    rw [integral_finsetSum _ hint_q]
    refine Finset.sum_congr rfl fun p _ => setIntegral_congr_fun hboxL_meas fun x _ => hgp_symm x p
  rw [Finset.sum_sub_distrib, integral_sub (integrable_finsetSum _ hint_q) hφ_int,
    hdiag, hsym_int]; ring

/-! ### Part 3: Lemma 5.4(1) — Very-low-frequency bound (`0 < t ≤ L^{-2}`, eq. 5.17) -/

/-- Lemma 5.4(1) (eq. 5.17): for `0 < t ≤ L^{-2}`,
`D_{L,Γ}^{flat}(t) ≤ C_2(d, C_1) * t * L^(2 - d) * log^(2d)(2L)`. -/
theorem D_flat_very_low_freq (t : ℝ) (ht : 0 < t) (htL : t * (P.L : ℝ) ^ 2 ≤ 1) :
    P.D_flat t ≤
      ((4 : ℝ) ^ d * (2 * Real.pi + 4 * Real.pi ^ 2) ^ d * (6 * P.C₁) ^ 2) *
        t * (P.L : ℝ) ^ (2 - (d : ℝ)) * (Real.log (2 * (P.L : ℝ))) ^ (2 * d) := by
  let M : ℝ := 6 * P.C₁ * (Real.log (2 * (P.L : ℝ))) ^ d
  have hM_nn : 0 ≤ M := mul_nonneg (mul_nonneg (by norm_num) P.hC₁.le) (pow_nonneg P.log2L_pos.le d)
  let K : ℝ := (4 : ℝ) ^ d * (2 * Real.pi + 4 * Real.pi ^ 2) ^ d * M ^ 2 * (t * (P.L : ℝ) ^ 2)
  have hpt_ae : ∀ᵐ ω ∂P.muFlat,
      boxGaussEnergy (fun _ => (0 : ℝ)) (fun _ => (P.L : ℝ))
        (fun _ => (0 : ℝ)) (fun _ => (P.L : ℝ)) (P.flatPts ω) (P.flatPts ω) t ≤ K := by
    filter_upwards [P.flatPts_ae_good] with ω ⟨hu, hw, hinj, hdisj, hcard⟩
    have hP_sub : ∀ p ∈ P.flatPts ω, p ∈ axisBox (fun _ => (0 : ℝ)) (fun _ => (P.L : ℝ)) := by
      intro p hp; unfold flatPts at hp
      rcases Finset.mem_union.mp hp with hp1 | hp2
      · rcases Finset.mem_image.mp hp1 with ⟨n, hn, rfl⟩; exact (Finset.mem_filter.mp hn).2
      · rcases Finset.mem_image.mp hp2 with ⟨k, _, rfl⟩; exact hw k
    have hdisc_M : ∀ (I : Finset (Fin d)), I.Nonempty →
        ∀ u ∈ boxI (fun _ => (0 : ℝ)) (fun _ => (P.L : ℝ)) I,
          |boxDisc (fun _ => (0 : ℝ)) (fun _ => (P.L : ℝ)) (P.flatPts ω) I u| ≤ M := by
      intro I _ u huI
      let a' : Fin d → ℝ := fun _ => 0
      let b' : Fin d → ℝ := fun r => if r ∈ I then u r else (P.L : ℝ)
      have hb'_sub : ∀ r : Fin d, 0 ≤ a' r ∧ a' r ≤ b' r ∧ b' r ≤ (P.L : ℝ) ∧ b' r - a' r ≤ (P.L : ℝ) := by
        intro r; dsimp [a', b']
        by_cases hr : r ∈ I
        · have hur := huI r (Set.mem_univ r)
          simp only [hr, ↓reduceIte, Set.mem_Icc] at hur ⊢
          exact ⟨le_rfl, hur.1, hur.2, by linarith⟩
        · simp only [hr, ↓reduceIte]
          exact ⟨le_rfl, P.L_pos.le, le_rfl, by linarith⟩
      have hlat_disc := P.latPts_box_discrepancy ω.1 hu (P.L : ℝ) a' b'
        (by exact_mod_cast P.hL2) hb'_sub
      have hfilt_eq : ((P.latPts ω.1).filter fun x => x ∈ axisBox a' b') =
          (P.latPts ω.1).filter fun x => ∀ r ∈ I, x r ≤ u r := by
        ext x
        simp only [Finset.mem_filter, axisBox, Set.mem_univ_pi, Set.mem_Icc, a', b']
        constructor
        · rintro ⟨hx, h⟩
          refine ⟨hx, fun r hr => ?_⟩
          have := h r; simp only [hr, ↓reduceIte] at this; exact this.2
        · rintro ⟨hx, h⟩
          refine ⟨hx, fun r => ?_⟩
          have hxL : x ∈ axisBox (fun _ => (0 : ℝ)) (fun _ => (P.L : ℝ)) := by
            unfold latPts at hx
            rcases Finset.mem_image.mp hx with ⟨n, hn, rfl⟩; exact (Finset.mem_filter.mp hn).2
          have hxr := hxL r (Set.mem_univ r)
          simp only [Set.mem_Icc] at hxr
          by_cases hr : r ∈ I
          · simp only [hr, ↓reduceIte]; exact ⟨hxr.1, h r hr⟩
          · simp only [hr, ↓reduceIte]; exact hxr
      let addSet := (Finset.univ.filter fun k : Fin P.rMax => k.1 < P.rCount ω.1).image ω.2
      have hdisj_f : Disjoint ((P.latPts ω.1).filter fun x => ∀ r ∈ I, x r ≤ u r)
          (addSet.filter fun x => ∀ r ∈ I, x r ≤ u r) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        rcases Finset.mem_image.mp (Finset.mem_filter.mp hx2).1 with ⟨k, _, rfl⟩
        exact hdisj k (Finset.mem_filter.mp hx1).1
      have hcard_split : ((P.flatPts ω).filter fun x => ∀ r ∈ I, x r ≤ u r).card =
          ((P.latPts ω.1).filter fun x => x ∈ axisBox a' b').card +
          (addSet.filter fun x => ∀ r ∈ I, x r ≤ u r).card := by
        rw [hfilt_eq]; unfold flatPts
        rw [Finset.filter_union, Finset.card_union_of_disjoint hdisj_f]
      have hadd_le : ((addSet.filter fun x => ∀ r ∈ I, x r ≤ u r).card : ℝ) ≤
          3 * P.C₁ * (Real.log (2 * (P.L : ℝ))) ^ d := by
        have h1 : (addSet.filter fun x => ∀ r ∈ I, x r ≤ u r).card ≤ addSet.card := Finset.card_filter_le _ _
        have h2 : addSet.card ≤ P.rCount ω.1 := by
          dsimp [addSet]; rw [Finset.card_image_of_injective _ hinj]
          have hrc := (P.rCount_bounds ω.1 hu).2.2.2
          have hbij : (Finset.univ.filter fun k : Fin P.rMax => k.1 < P.rCount ω.1).card =
              (Finset.range (P.rCount ω.1)).card := by
            refine Finset.card_bij (fun k _ => k.1) ?_ ?_ ?_
            · intro k hk; exact Finset.mem_range.mpr (Finset.mem_filter.mp hk).2
            · intro k₁ _ k₂ _ h; exact Fin.ext h
            · intro m hm
              have hlt : m < P.rCount ω.1 := Finset.mem_range.mp hm
              exact ⟨⟨m, lt_of_lt_of_le hlt hrc⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
          rw [hbij, Finset.card_range]
        have h3 : ((addSet.filter fun x => ∀ r ∈ I, x r ≤ u r).card : ℝ) ≤ (P.rCount ω.1 : ℝ) := by
          exact_mod_cast h1.trans h2
        exact h3.trans (P.rCount_bounds ω.1 hu).2.2.1
      have hvol_eq : (∏ r : Fin d, if r ∈ I then u r - 0 else (P.L : ℝ) - 0) =
          ∏ r : Fin d, (b' r - a' r) := by
        refine Finset.prod_congr rfl fun r _ => by by_cases hr : r ∈ I <;> simp [a', b', hr]
      have hvol_le : (∏ r : Fin d, (b' r - a' r)) ≤ (P.L : ℝ) ^ d := by
        have hpow : (P.L : ℝ) ^ d = ∏ _r : Fin d, (P.L : ℝ) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        rw [hpow]
        exact Finset.prod_le_prod₀ (fun r _ => sub_nonneg.mpr (hb'_sub r).2.1) (fun r _ => (hb'_sub r).2.2.2)
      have hvol_nn : 0 ≤ ∏ r : Fin d, (b' r - a' r) :=
        Finset.prod_nonneg fun r _ => sub_nonneg.mpr (hb'_sub r).2.1
      have h1mrho : (1 - P.rho) * (∏ r : Fin d, (b' r - a' r)) ≤
          2 * P.C₁ * (Real.log (2 * (P.L : ℝ))) ^ d := by
        have h1 : 1 - P.rho = 2 * P.C₁ * (Real.log (2 * (P.L : ℝ))) ^ d / (P.L : ℝ) ^ d := by
          unfold rho; ring
        rw [h1]
        have h2 : (2 * P.C₁ * (Real.log (2 * (P.L : ℝ))) ^ d / (P.L : ℝ) ^ d) *
            (∏ r : Fin d, (b' r - a' r)) ≤
            (2 * P.C₁ * (Real.log (2 * (P.L : ℝ))) ^ d / (P.L : ℝ) ^ d) * (P.L : ℝ) ^ d :=
          mul_le_mul_of_nonneg_left hvol_le (by
            have := P.hC₁; have := P.log2L_pos; have := P.L_pos; positivity)
        rw [div_mul_cancel₀ _ (pow_ne_zero d P.L_pos.ne')] at h2
        exact h2
      unfold boxDisc
      rw [hcard_split, Nat.cast_add, hvol_eq]
      have hsplit_num :
          (((P.latPts ω.1).filter fun x => x ∈ axisBox a' b').card : ℝ) +
            ((addSet.filter fun x => ∀ r ∈ I, x r ≤ u r).card : ℝ) -
            ∏ r : Fin d, (b' r - a' r) =
          ((((P.latPts ω.1).filter fun x => x ∈ axisBox a' b').card : ℝ) -
            P.rho * ∏ r : Fin d, (b' r - a' r)) +
          ((addSet.filter fun x => ∀ r ∈ I, x r ≤ u r).card : ℝ) -
          (1 - P.rho) * ∏ r : Fin d, (b' r - a' r) := by ring
      rw [hsplit_num]
      have htri1 := abs_sub
        ((((P.latPts ω.1).filter fun x => x ∈ axisBox a' b').card : ℝ) -
          P.rho * ∏ r : Fin d, (b' r - a' r) +
          ((addSet.filter fun x => ∀ r ∈ I, x r ≤ u r).card : ℝ))
        ((1 - P.rho) * ∏ r : Fin d, (b' r - a' r))
      have htri2 := abs_add_le
        ((((P.latPts ω.1).filter fun x => x ∈ axisBox a' b').card : ℝ) -
          P.rho * ∏ r : Fin d, (b' r - a' r))
        ((addSet.filter fun x => ∀ r ∈ I, x r ≤ u r).card : ℝ)
      have habs_add : |((addSet.filter fun x => ∀ r ∈ I, x r ≤ u r).card : ℝ)| =
          ((addSet.filter fun x => ∀ r ∈ I, x r ≤ u r).card : ℝ) := abs_of_nonneg (Nat.cast_nonneg _)
      have habs_rho : |(1 - P.rho) * ∏ r : Fin d, (b' r - a' r)| =
          (1 - P.rho) * ∏ r : Fin d, (b' r - a' r) :=
        abs_of_nonneg (mul_nonneg (by linarith [P.rho_lt_one]) hvol_nn)
      dsimp [M]; linarith
    have hbd := boxGaussEnergy_very_low_freq_bound (P.L : ℝ) t M (P.flatPts ω)
      P.L_pos ht htL hP_sub (by rw [hcard, Nat.cast_pow]) hM_nn hdisc_M
    exact (le_abs_self _).trans hbd
  unfold D_flat
  have hint_le : (∫ ω, boxGaussEnergy (fun _ => (0 : ℝ)) (fun _ => (P.L : ℝ))
      (fun _ => (0 : ℝ)) (fun _ => (P.L : ℝ)) (P.flatPts ω) (P.flatPts ω) t ∂P.muFlat) ≤ K := by
    calc _ ≤ ∫ _ω, K ∂P.muFlat :=
          integral_mono_ae (P.boxGaussEnergy_flatPts_integrable t ht) (integrable_const K) hpt_ae
      _ = K := by rw [integral_const, probReal_univ, one_smul]
  calc (1 / (P.L : ℝ) ^ d) * ∫ ω, boxGaussEnergy (fun _ => (0 : ℝ)) (fun _ => (P.L : ℝ))
        (fun _ => (0 : ℝ)) (fun _ => (P.L : ℝ)) (P.flatPts ω) (P.flatPts ω) t ∂P.muFlat
      ≤ (1 / (P.L : ℝ) ^ d) * K := mul_le_mul_of_nonneg_left hint_le (by positivity)
    _ = ((4 : ℝ) ^ d * (2 * Real.pi + 4 * Real.pi ^ 2) ^ d * (6 * P.C₁) ^ 2) *
          t * (P.L : ℝ) ^ (2 - (d : ℝ)) * (Real.log (2 * (P.L : ℝ))) ^ (2 * d) := by
        dsimp [K, M]
        have hLpow : (P.L : ℝ) ^ (2 - (d : ℝ)) = (P.L : ℝ) ^ 2 / (P.L : ℝ) ^ d := by
          rw [Real.rpow_sub P.L_pos, Real.rpow_two, Real.rpow_natCast]
        have hlogpow : ((Real.log (2 * (P.L : ℝ))) ^ d) ^ 2 = (Real.log (2 * (P.L : ℝ))) ^ (2 * d) := by
          rw [← pow_mul, mul_comm d 2]
        rw [hLpow, mul_pow, hlogpow]
        field_simp [pow_ne_zero d P.L_pos.ne']

end FlatCubeParams

end SphericalCrystallization
