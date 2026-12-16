-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SphericalCrystallization.Core.Basic
public import SphericalCrystallization.Theorems.T02_MellinEpstein
public import SphericalCrystallization.Theorems.T06_RandomCube
public import SphericalCrystallization.Theorems.T06_FlatCubeBounds
public import SphericalCrystallization.Theorems.T06_ManifoldTiling

@[expose] public section

namespace SphericalCrystallization

open scoped BigOperators Topology ENNReal Matrix Classical Pointwise
open MeasureTheory Filter

/-! ### Part 1: Measurable enumeration of `P.flatPts ω` as a `Fin (P.L ^ d)` vector -/

namespace FlatCubeParams

variable {d : ℕ} (P : FlatCubeParams d)

/-- Fixed deterministic list of candidate points (`latIdxBox` followed by `Fin P.rMax`). -/
noncomputable def candList (ω : P.Omega) : List (Fin d → ℝ) :=
  (P.latIdxBox.toList.map fun n => P.shiftPt ω.1 n) ++
  ((List.finRange P.rMax).map fun k => ω.2 k)

/-- Fixed deterministic boolean mask of active candidates (`shiftPt ∈ boxL` or `k < rCount`). -/
noncomputable def activeMask (ω : P.Omega) : Fin (P.latIdxBox.card + P.rMax) → Bool := fun a =>
  let boxL : Set (Fin d → ℝ) := axisBox (fun _ => (0 : ℝ)) (fun _ => (P.L : ℝ))
  if h : a.1 < P.latIdxBox.card then
    decide (P.shiftPt ω.1 (P.latIdxBox.toList[a.1]'(by rw [Finset.length_toList]; exact h)) ∈ boxL)
  else
    decide (a.1 - P.latIdxBox.card < P.rCount ω.1)

/-- Candidate value at index `a : Fin (P.latIdxBox.card + P.rMax)`. -/
noncomputable def candVal (ω : P.Omega) (a : Fin (P.latIdxBox.card + P.rMax)) : Fin d → ℝ :=
  if h : a.1 < P.latIdxBox.card then
    P.shiftPt ω.1 (P.latIdxBox.toList[a.1]'(by rw [Finset.length_toList]; exact h))
  else
    ω.2 ⟨a.1 - P.latIdxBox.card, by omega⟩

/-- Combinatorial selector for the `r`-th active index given a boolean mask `b`. -/
noncomputable def pickActiveIdx (b : Fin (P.latIdxBox.card + P.rMax) → Bool) (r : Fin (P.L ^ d)) :
    Option (Fin (P.latIdxBox.card + P.rMax)) :=
  ((List.finRange (P.latIdxBox.card + P.rMax)).filter fun a => b a)[r.1]?

/-- Measurable enumeration `Fin (P.L ^ d) → (Fin d → ℝ)` of the random flat-cube point set `P.flatPts ω`. -/
noncomputable def flatPtsVec (ω : P.Omega) (r : Fin (P.L ^ d)) : Fin d → ℝ :=
  match P.pickActiveIdx (P.activeMask ω) r with
  | some a => P.candVal ω a
  | none => 0

lemma measurable_candVal (a : Fin (P.latIdxBox.card + P.rMax)) :
    Measurable (fun ω : P.Omega => P.candVal ω a) := by
  dsimp only [candVal]
  split_ifs with h
  · exact (P.continuous_shiftPt _).measurable.comp measurable_fst
  · exact (measurable_pi_apply _).comp measurable_snd

lemma measurableSet_activeMask_eq (b : Fin (P.latIdxBox.card + P.rMax) → Bool) :
    MeasurableSet { ω : P.Omega | P.activeMask ω = b } := by
  have heq : { ω : P.Omega | P.activeMask ω = b } =
      ⋂ a : Fin (P.latIdxBox.card + P.rMax), { ω : P.Omega | P.activeMask ω a = b a } := by
    ext ω; simp [funext_iff]
  rw [heq]
  refine MeasurableSet.iInter fun a => ?_
  dsimp only [activeMask]
  split_ifs with h
  · let s : Set P.Omega := (fun ω : P.Omega => P.shiftPt ω.1
      (P.latIdxBox.toList[a.1]'(by rw [Finset.length_toList]; exact h))) ⁻¹'
      axisBox (fun _ => (0 : ℝ)) (fun _ => (P.L : ℝ))
    have hs : MeasurableSet s := (measurableSet_axisBox _ _).preimage
      ((P.continuous_shiftPt _).measurable.comp measurable_fst)
    cases hba : b a
    · have h1 : { ω : P.Omega | decide (P.shiftPt ω.1 (P.latIdxBox.toList[a.1]'(by rw [Finset.length_toList]; exact h)) ∈
          axisBox (fun _ => (0 : ℝ)) (fun _ => (P.L : ℝ))) = false } = sᶜ := by
        ext ω; simp [s]
      rw [h1]; exact hs.compl
    · have h1 : { ω : P.Omega | decide (P.shiftPt ω.1 (P.latIdxBox.toList[a.1]'(by rw [Finset.length_toList]; exact h)) ∈
          axisBox (fun _ => (0 : ℝ)) (fun _ => (P.L : ℝ))) = true } = s := by
        ext ω; simp [s]
      rw [h1]; exact hs
  · let s : Set P.Omega := { ω : P.Omega | a.1 - P.latIdxBox.card < P.rCount ω.1 }
    have hs : MeasurableSet s := measurableSet_lt measurable_const (P.measurable_rCount.comp measurable_fst)
    cases hba : b a
    · have h1 : { ω : P.Omega | decide (a.1 - P.latIdxBox.card < P.rCount ω.1) = false } = sᶜ := by
        ext ω; simp [s]
      rw [h1]; exact hs.compl
    · have h1 : { ω : P.Omega | decide (a.1 - P.latIdxBox.card < P.rCount ω.1) = true } = s := by
        ext ω; simp [s]
      rw [h1]; exact hs

lemma measurable_flatPtsVec (r : Fin (P.L ^ d)) :
    Measurable (fun ω : P.Omega => P.flatPtsVec ω r) := by
  intro s hs
  have hpre : (fun ω : P.Omega => P.flatPtsVec ω r) ⁻¹' s =
      ⋃ b : Fin (P.latIdxBox.card + P.rMax) → Bool,
        { ω : P.Omega | P.activeMask ω = b } ∩
          ((fun ω : P.Omega => match P.pickActiveIdx b r with
            | some a => P.candVal ω a
            | none => 0) ⁻¹' s) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq, flatPtsVec]
    exact ⟨fun h => ⟨P.activeMask ω, rfl, h⟩, fun ⟨b, hb, h⟩ => by rwa [hb]⟩
  rw [hpre]
  refine MeasurableSet.iUnion fun b => (P.measurableSet_activeMask_eq b).inter ?_
  cases h : P.pickActiveIdx b r with
  | none => exact hs.preimage measurable_const
  | some a => exact hs.preimage (P.measurable_candVal a)

/-- Almost surely under `P.muFlat`, `P.flatPtsVec ω` is an injective enumeration of `P.flatPts ω`
whose values lie strictly in the open cube `(0, L)^d`. -/
lemma flatPtsVec_ae_bijective :
    ∀ᵐ ω ∂P.muFlat,
      Function.Injective (P.flatPtsVec ω) ∧
      Finset.univ.image (P.flatPtsVec ω) = P.flatPts ω ∧
      (∀ r : Fin (P.L ^ d), ∀ i : Fin d, 0 < P.flatPtsVec ω r i ∧ P.flatPtsVec ω r i < (P.L : ℝ)) := by
  have havoid : ∀ᵐ ω ∂P.muFlat, ∀ i : Fin d, ∀ p ∈ P.flatPts ω,
      p i ∉ ({(0 : ℝ), (P.L : ℝ)} : Finset ℝ) := by
    rw [ae_all_iff]
    intro i
    exact P.flatPts_ae_avoid_hyperplanes i {0, (P.L : ℝ)}
  filter_upwards [P.flatPts_ae_good, havoid] with ω ⟨hu, hw, hw_inj, hw_disj, hcard⟩ hbdry
  let boxL : Set (Fin d → ℝ) := axisBox (fun _ => (0 : ℝ)) (fun _ => (P.L : ℝ))
  let actList : List (Fin (P.latIdxBox.card + P.rMax)) :=
    (List.finRange (P.latIdxBox.card + P.rMax)).filter fun a => P.activeMask ω a
  have hact_nodup : actList.Nodup := (List.nodup_finRange _).filter _
  -- `candVal ω` is injective on `actList` and maps `actList` onto `P.flatPts ω`
  have hcand_mem : ∀ a ∈ actList, P.candVal ω a ∈ P.flatPts ω := by
    intro a ha
    have hmask : P.activeMask ω a = true := (List.mem_filter.mp ha).2
    dsimp only [activeMask] at hmask
    dsimp only [candVal]
    split_ifs at hmask ⊢ with h
    · simp only [decide_eq_true_eq] at hmask
      unfold flatPts latPts
      refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_, Finset.mem_filter.mpr ⟨?_, hmask⟩, rfl⟩)
      exact Finset.mem_toList.mp (List.getElem_mem (by rw [Finset.length_toList]; exact h))
    · simp only [decide_eq_true_eq] at hmask
      unfold flatPts
      refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨⟨a.1 - P.latIdxBox.card, by omega⟩, ?_, rfl⟩)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmask⟩
  have hcand_inj : ∀ a₁ ∈ actList, ∀ a₂ ∈ actList, P.candVal ω a₁ = P.candVal ω a₂ → a₁ = a₂ := by
    intro a₁ ha₁ a₂ ha₂ heq
    have hm1 : P.activeMask ω a₁ = true := (List.mem_filter.mp ha₁).2
    have hm2 : P.activeMask ω a₂ = true := (List.mem_filter.mp ha₂).2
    dsimp only [candVal] at heq
    dsimp only [activeMask] at hm1 hm2
    split_ifs at heq hm1 hm2 with h1 h2 h2
    · have hn_eq := P.shiftPt_injective ω.1 heq
      have hidx : a₁.1 = a₂.1 := by
        have hnd := Finset.nodup_toList P.latIdxBox
        exact (List.Nodup.getElem_inj_iff hnd).mp hn_eq
      exact Fin.ext hidx
    · simp only [decide_eq_true_eq] at hm1
      have hmem_lat : ω.2 ⟨a₂.1 - P.latIdxBox.card, by omega⟩ ∈ P.latPts ω.1 := by
        rw [← heq]; unfold latPts
        exact Finset.mem_image.mpr ⟨_, Finset.mem_filter.mpr
          ⟨Finset.mem_toList.mp (List.getElem_mem (by rw [Finset.length_toList]; exact h1)), hm1⟩, rfl⟩
      exact False.elim (hw_disj _ hmem_lat)
    · simp only [decide_eq_true_eq] at hm2
      have hmem_lat : ω.2 ⟨a₁.1 - P.latIdxBox.card, by omega⟩ ∈ P.latPts ω.1 := by
        rw [heq]; unfold latPts
        exact Finset.mem_image.mpr ⟨_, Finset.mem_filter.mpr
          ⟨Finset.mem_toList.mp (List.getElem_mem (by rw [Finset.length_toList]; exact h2)), hm2⟩, rfl⟩
      exact False.elim (hw_disj _ hmem_lat)
    · have hk := hw_inj heq
      have hval : a₁.1 - P.latIdxBox.card = a₂.1 - P.latIdxBox.card := congr_arg Fin.val hk
      exact Fin.ext (by omega)
  have hcand_surj : ∀ p ∈ P.flatPts ω, ∃ a ∈ actList, P.candVal ω a = p := by
    intro p hp
    unfold flatPts at hp
    rcases Finset.mem_union.mp hp with hp1 | hp2
    · unfold latPts at hp1
      rcases Finset.mem_image.mp hp1 with ⟨n, hn, rfl⟩
      rcases Finset.mem_filter.mp hn with ⟨hn_box, hn_in⟩
      rcases List.mem_iff_getElem.mp (Finset.mem_toList.mpr hn_box) with ⟨i, hi, hget⟩
      have hi_lt : i < P.latIdxBox.card := by rwa [Finset.length_toList] at hi
      let a : Fin (P.latIdxBox.card + P.rMax) := ⟨i, by omega⟩
      refine ⟨a, List.mem_filter.mpr ⟨List.mem_finRange a, ?_⟩, ?_⟩
      · dsimp only [activeMask, a]; simp only [hi_lt, ↓reduceDIte, hget, decide_eq_true_eq]; exact hn_in
      · dsimp only [candVal, a]; simp only [hi_lt, ↓reduceDIte, hget]
    · rcases Finset.mem_image.mp hp2 with ⟨k, hk, rfl⟩
      have hlt : k.1 < P.rCount ω.1 := (Finset.mem_filter.mp hk).2
      let a : Fin (P.latIdxBox.card + P.rMax) := ⟨P.latIdxBox.card + k.1, by omega⟩
      refine ⟨a, List.mem_filter.mpr ⟨List.mem_finRange a, ?_⟩, ?_⟩
      · dsimp only [activeMask, a]
        have hnot : ¬(P.latIdxBox.card + k.1 < P.latIdxBox.card) := by omega
        simp only [hnot, ↓reduceDIte, Nat.add_sub_cancel_left, decide_eq_true_eq]
        exact hlt
      · dsimp only [candVal, a]
        have hnot : ¬(P.latIdxBox.card + k.1 < P.latIdxBox.card) := by omega
        simp only [hnot, ↓reduceDIte, Nat.add_sub_cancel_left]
  -- Hence `actList.length = (P.flatPts ω).card = P.L ^ d`!
  have hact_len : actList.length = P.L ^ d := by
    have hmap_nodup : (actList.map (P.candVal ω)).Nodup :=
      hact_nodup.map_on hcand_inj
    have htoFinset : (actList.map (P.candVal ω)).toFinset = P.flatPts ω := by
      ext p; simp only [List.mem_toFinset, List.mem_map]
      exact ⟨by rintro ⟨a, ha, rfl⟩; exact hcand_mem a ha, fun hp => hcand_surj p hp⟩
    rw [← hcard, ← htoFinset, List.toFinset_card_of_nodup hmap_nodup, List.length_map]
  -- So `pickActiveIdx (activeMask ω) r = some actList[r.1]`!
  have hvec_eq : ∀ r : Fin (P.L ^ d),
      P.flatPtsVec ω r = P.candVal ω (actList[r.1]'(by omega)) := fun r => by
    unfold flatPtsVec pickActiveIdx
    change (match actList[r.1]? with | some a => P.candVal ω a | none => 0) = _
    rw [List.getElem?_eq_getElem (by omega)]
  have hinj : Function.Injective (P.flatPtsVec ω) := by
    intro r₁ r₂ heq
    rw [hvec_eq r₁, hvec_eq r₂] at heq
    have ha_eq := hcand_inj _ (List.getElem_mem _) _ (List.getElem_mem _) heq
    have hval : r₁.1 = r₂.1 := (List.Nodup.getElem_inj_iff hact_nodup).mp ha_eq
    exact Fin.ext hval
  have himg : Finset.univ.image (P.flatPtsVec ω) = P.flatPts ω := by
    ext p; simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨r, rfl⟩; rw [hvec_eq r]; exact hcand_mem _ (List.getElem_mem _)
    · intro hp
      rcases hcand_surj p hp with ⟨a, ha, rfl⟩
      rcases List.mem_iff_getElem.mp ha with ⟨i, hi, rfl⟩
      exact ⟨⟨i, by omega⟩, by rw [hvec_eq ⟨i, by omega⟩]⟩
  refine ⟨hinj, himg, fun r i => ?_⟩
  have hmem_flat : P.flatPtsVec ω r ∈ P.flatPts ω := by
    rw [← himg]; exact Finset.mem_image_of_mem _ (Finset.mem_univ r)
  have hmem_box : P.flatPtsVec ω r ∈ boxL := by
    unfold flatPts at hmem_flat
    rcases Finset.mem_union.mp hmem_flat with h1 | h2
    · unfold latPts at h1; rcases Finset.mem_image.mp h1 with ⟨n, hn, hneq⟩
      rw [← hneq]; exact (Finset.mem_filter.mp hn).2
    · rcases Finset.mem_image.mp h2 with ⟨k, _, hkeq⟩
      rw [← hkeq]; exact hw k
  have hIcc := hmem_box i (Set.mem_univ i)
  have hne := hbdry i _ hmem_flat
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hne
  exact ⟨lt_of_le_of_ne hIcc.1 (Ne.symm hne.1), lt_of_le_of_ne hIcc.2 hne.2⟩

end FlatCubeParams

/-! ### Part 2: Chart-cube pushforward measure identity -/

/-- Pushforward of `volume.restrict [0, L]^d` under the affine chart map
`x ↦ A.chart k (R⁻¹ (L z + x))` equals `R^d • M.volMeasure.restrict Q`. -/
lemma map_chartAff_volume_boxL {d m : ℕ} (M : HomogeneousManifold d m) (hd : 2 ≤ d)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) {L : ℕ} (hL2 : 2 ≤ L) {N : ℕ} (hN1 : 1 ≤ N)
    (k : Fin (M.atlas ε hε0 hε1).numCharts) (z : Fin d → ℤ)
    (hsubH : chartGridClosedBox L (microScale M.vol d N) z ⊆
      { w : Euc d | ∀ r : Fin d, |w r| ≤ (M.atlas ε hε0 hε1).halfSide k }) :
    let A := M.atlas ε hε0 hε1
    let R : ℝ := microScale M.vol d N
    let boxL : Set (Fin d → ℝ) := axisBox (fun _ => (0 : ℝ)) (fun _ => (L : ℝ))
    let Q : Set (Euc m) := A.chart k '' chartGridHalfOpenBox L R z
    let Φ : (Fin d → ℝ) → Euc m :=
      boxL.indicator fun x => A.chart k ((EuclideanSpace.equiv (Fin d) ℝ).symm
        (fun r => ((L : ℝ) * (z r : ℝ) + x r) / R))
    Measurable Φ ∧
    Measure.map Φ (volume.restrict boxL) = ENNReal.ofReal ((N : ℝ) / M.vol) • (M.volMeasure.restrict Q) ∧
    (∀ x : Fin d → ℝ, (∀ r : Fin d, 0 < x r ∧ x r < (L : ℝ)) → Φ x ∈ Q) ∧
    Set.InjOn Φ boxL ∧
    (∀ x ∈ boxL, ∀ y ∈ boxL,
      (1 + ε)⁻¹ * ‖(EuclideanSpace.equiv (Fin d) ℝ).symm x - (EuclideanSpace.equiv (Fin d) ℝ).symm y‖ ≤
        ‖R • Φ x - R • Φ y‖ ∧
      ‖R • Φ x - R • Φ y‖ ≤
        (1 + ε) * ‖(EuclideanSpace.equiv (Fin d) ℝ).symm x - (EuclideanSpace.equiv (Fin d) ℝ).symm y‖) := by
  intro A R boxL Q Φ
  have hd_pos : 0 < d := by omega
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hR_pos : 0 < R := microScale_pos M.vol_pos (by omega)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  let aff : (Fin d → ℝ) → Euc d := fun x =>
    (EuclideanSpace.equiv (Fin d) ℝ).symm (fun r => ((L : ℝ) * (z r : ℝ) + x r) / R)
  have haff_cont : Continuous aff := by
    unfold aff
    exact (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).comp
      (continuous_pi fun r : Fin d => by fun_prop)
  have haff_maps_Cl : ∀ x ∈ boxL, aff x ∈ chartGridClosedBox L R z := fun x hx r => by
    have hr := hx r (Set.mem_univ r)
    change ((L : ℝ) * (z r : ℝ)) / R ≤ ((L : ℝ) * (z r : ℝ) + x r) / R ∧
      ((L : ℝ) * (z r : ℝ) + x r) / R ≤ ((L : ℝ) * ((z r : ℝ) + 1)) / R
    exact ⟨div_le_div_of_nonneg_right (by linarith [hr.1]) hR_pos.le,
      div_le_div_of_nonneg_right (by linarith [hr.2]) hR_pos.le⟩
  have haff_maps_2H : ∀ x ∈ boxL, ∀ r : Fin d, |aff x r| ≤ 2 * A.halfSide k := fun x hx r => by
    linarith [hsubH (haff_maps_Cl x hx) r, A.halfSide_pos k]
  have hboxL_closed : IsClosed boxL :=
    (isCompact_univ_pi fun _ => isCompact_Icc).isClosed
  have hΦ_meas : Measurable Φ :=
    measurable_indicator_of_continuousOn_isClosed hboxL_closed
      ((A.chart_continuousOn k).comp haff_cont.continuousOn fun x hx => haff_maps_2H x hx)
  have hΦ_open : ∀ x : Fin d → ℝ, (∀ r : Fin d, 0 < x r ∧ x r < (L : ℝ)) → Φ x ∈ Q := by
    intro x hx
    have hx_box : x ∈ boxL := fun r _ => ⟨(hx r).1.le, (hx r).2.le⟩
    dsimp only [Φ]; rw [Set.indicator_of_mem hx_box]
    refine ⟨aff x, fun r => ?_, rfl⟩
    change ((L : ℝ) * (z r : ℝ)) / R ≤ ((L : ℝ) * (z r : ℝ) + x r) / R ∧
      ((L : ℝ) * (z r : ℝ) + x r) / R < ((L : ℝ) * ((z r : ℝ) + 1)) / R
    exact ⟨div_le_div_of_nonneg_right (by linarith [(hx r).1]) hR_pos.le,
      div_lt_div_of_pos_right (by linarith [(hx r).2]) hR_pos⟩
  have hΦ_inj : Set.InjOn Φ boxL := by
    intro x hx y hy hxy
    dsimp only [Φ] at hxy
    rw [Set.indicator_of_mem hx, Set.indicator_of_mem hy] at hxy
    have haff_eq : aff x = aff y := A.chart_injOn k (haff_maps_2H x hx) (haff_maps_2H y hy) hxy
    ext r
    have hr := congr_arg (fun w : Euc d => w r) haff_eq
    change ((L : ℝ) * (z r : ℝ) + x r) / R = ((L : ℝ) * (z r : ℝ) + y r) / R at hr
    have h1 := (div_left_inj' hR_pos.ne').mp hr
    linarith
  have hbiLip : ∀ x ∈ boxL, ∀ y ∈ boxL,
      (1 + ε)⁻¹ * ‖(EuclideanSpace.equiv (Fin d) ℝ).symm x - (EuclideanSpace.equiv (Fin d) ℝ).symm y‖ ≤
        ‖R • Φ x - R • Φ y‖ ∧
      ‖R • Φ x - R • Φ y‖ ≤
        (1 + ε) * ‖(EuclideanSpace.equiv (Fin d) ℝ).symm x - (EuclideanSpace.equiv (Fin d) ℝ).symm y‖ := by
    intro x hx y hy
    dsimp only [Φ]
    rw [Set.indicator_of_mem hx, Set.indicator_of_mem hy, ← smul_sub, norm_smul, Real.norm_of_nonneg hR_pos.le]
    have hbi := A.chart_biLipschitz k (aff x) (aff y) (haff_maps_2H x hx) (haff_maps_2H y hy)
    have haff_diff : aff x - aff y = R⁻¹ •
        ((EuclideanSpace.equiv (Fin d) ℝ).symm x - (EuclideanSpace.equiv (Fin d) ℝ).symm y) := by
      ext r
      change ((L : ℝ) * (z r : ℝ) + x r) / R - ((L : ℝ) * (z r : ℝ) + y r) / R = R⁻¹ * (x r - y r)
      field_simp [hR_pos.ne']; ring
    rw [haff_diff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR_pos.le)] at hbi
    constructor
    · calc (1 + ε)⁻¹ * ‖(EuclideanSpace.equiv (Fin d) ℝ).symm x - (EuclideanSpace.equiv (Fin d) ℝ).symm y‖
          = R * ((1 + ε)⁻¹ * (R⁻¹ * ‖(EuclideanSpace.equiv (Fin d) ℝ).symm x - (EuclideanSpace.equiv (Fin d) ℝ).symm y‖)) := by
            field_simp [hR_pos.ne']
        _ ≤ R * ‖A.chart k (aff x) - A.chart k (aff y)‖ := mul_le_mul_of_nonneg_left hbi.1 hR_pos.le
    · calc R * ‖A.chart k (aff x) - A.chart k (aff y)‖
          ≤ R * ((1 + ε) * (R⁻¹ * ‖(EuclideanSpace.equiv (Fin d) ℝ).symm x - (EuclideanSpace.equiv (Fin d) ℝ).symm y‖)) :=
            mul_le_mul_of_nonneg_left hbi.2 hR_pos.le
        _ = (1 + ε) * ‖(EuclideanSpace.equiv (Fin d) ℝ).symm x - (EuclideanSpace.equiv (Fin d) ℝ).symm y‖ := by
            field_simp [hR_pos.ne']
  -- Measure pushforward identity!
  have hmap : Measure.map Φ (volume.restrict boxL) = ENNReal.ofReal ((N : ℝ) / M.vol) • (M.volMeasure.restrict Q) := by
    let boxHO : Set (Fin d → ℝ) := Set.univ.pi fun _ : Fin d => Set.Ico (0 : ℝ) (L : ℝ)
    have hboxHO_meas : MeasurableSet boxHO := MeasurableSet.univ_pi fun _ => measurableSet_Ico
    have hboxHO_sub : boxHO ⊆ boxL := fun x hx r _ => ⟨(hx r (Set.mem_univ r)).1, (hx r (Set.mem_univ r)).2.le⟩
    have hdiff_zero : volume (boxL \ boxHO) = 0 := by
      have hsub : boxL \ boxHO ⊆ ⋃ r : Fin d, { x : Fin d → ℝ | x r = (L : ℝ) } := by
        intro x ⟨hxL, hxHO⟩
        rw [Set.mem_iUnion]
        by_contra hall; push Not at hall
        apply hxHO; intro r _
        exact ⟨(hxL r (Set.mem_univ r)).1, lt_of_le_of_ne (hxL r (Set.mem_univ r)).2 (hall r)⟩
      exact measure_mono_null hsub (measure_iUnion_null fun r => volume_hyperplane_zero r (L : ℝ))
    have hRd_eq : R ^ d = (N : ℝ) / M.vol := by
      have h1 := microScale_rpow_d M.vol_pos hd_pos (by omega : 0 < N)
      simpa [R, Real.rpow_natCast] using h1
    ext U hU
    rw [Measure.map_apply hΦ_meas hU, Measure.restrict_apply (hΦ_meas hU), Measure.smul_apply,
      Measure.restrict_apply hU, smul_eq_mul]
    -- Replace `boxL` by `boxHO` up to null set `boxL \ boxHO`
    have hvol_eq_HO : volume (Φ ⁻¹' U ∩ boxL) = volume (Φ ⁻¹' U ∩ boxHO) := by
      refine le_antisymm ?_ (measure_mono (Set.inter_subset_inter_right _ hboxHO_sub))
      calc volume (Φ ⁻¹' U ∩ boxL)
          ≤ volume ((Φ ⁻¹' U ∩ boxHO) ∪ (boxL \ boxHO)) :=
            measure_mono fun x ⟨hx1, hx2⟩ => by
              by_cases h : x ∈ boxHO
              · exact Or.inl ⟨hx1, h⟩
              · exact Or.inr ⟨hx2, h⟩
        _ ≤ volume (Φ ⁻¹' U ∩ boxHO) + volume (boxL \ boxHO) := measure_union_le _ _
        _ = volume (Φ ⁻¹' U ∩ boxHO) := by rw [hdiff_zero, add_zero]
    rw [hvol_eq_HO]
    -- Push `Φ ⁻¹' U ∩ boxHO` forward through `aff` to `Euc d`
    let E : Set (Euc d) := aff '' (Φ ⁻¹' U ∩ boxHO)
    have haff_inv : ∀ w : Euc d,
        aff (fun r => R * w r - (L : ℝ) * (z r : ℝ)) = w := fun w => by
      ext r; change ((L : ℝ) * (z r : ℝ) + (R * w r - (L : ℝ) * (z r : ℝ))) / R = w r
      field_simp [hR_pos.ne']; ring
    have hE_eq_pre : E = (fun w : Euc d => fun r => R * w r - (L : ℝ) * (z r : ℝ)) ⁻¹' (Φ ⁻¹' U ∩ boxHO) := by
      ext w; simp only [E, Set.mem_image, Set.mem_preimage]
      constructor
      · rintro ⟨x, hx, rfl⟩
        have hback : (fun r => R * (aff x) r - (L : ℝ) * (z r : ℝ)) = x := by
          ext r; change R * (((L : ℝ) * (z r : ℝ) + x r) / R) - (L : ℝ) * (z r : ℝ) = x r
          field_simp [hR_pos.ne']; ring
        rwa [hback]
      · intro hw; exact ⟨fun r => R * w r - (L : ℝ) * (z r : ℝ), hw, haff_inv w⟩
    have hE_meas : MeasurableSet E := by
      rw [hE_eq_pre]
      have hcont_inv : Continuous (fun w : Euc d => fun r : Fin d => R * w r - (L : ℝ) * (z r : ℝ)) :=
        continuous_pi fun r => (continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) r)).sub continuous_const
      exact ((hΦ_meas hU).inter hboxHO_meas).preimage hcont_inv.measurable
    have hE_sub_HO : E ⊆ chartGridHalfOpenBox L R z := by
      rintro w ⟨x, ⟨_, hxHO⟩, rfl⟩ r
      have hr := hxHO r (Set.mem_univ r)
      change ((L : ℝ) * (z r : ℝ)) / R ≤ ((L : ℝ) * (z r : ℝ) + x r) / R ∧
        ((L : ℝ) * (z r : ℝ) + x r) / R < ((L : ℝ) * ((z r : ℝ) + 1)) / R
      exact ⟨div_le_div_of_nonneg_right (by linarith [hr.1]) hR_pos.le,
        div_lt_div_of_pos_right (by linarith [hr.2]) hR_pos⟩
    have hE_sub_2H : E ⊆ { w : Euc d | ∀ r : Fin d, |w r| ≤ 2 * A.halfSide k } := by
      intro w hw r
      have hcl : w ∈ chartGridClosedBox L R z := fun i => ⟨(hE_sub_HO hw i).1, (hE_sub_HO hw i).2.le⟩
      linarith [hsubH hcl r, A.halfSide_pos k]
    have hchart_E : A.chart k '' E = U ∩ Q := by
      ext y; simp only [Set.mem_image, E, Set.mem_inter_iff, Q]
      constructor
      · rintro ⟨w, ⟨x, ⟨hxU, hxHO⟩, rfl⟩, rfl⟩
        have hxL : x ∈ boxL := hboxHO_sub hxHO
        have hyU : A.chart k (aff x) ∈ U := by
          have : Φ x = A.chart k (aff x) := Set.indicator_of_mem hxL _
          rwa [← this]
        exact ⟨hyU, aff x, hE_sub_HO ⟨x, ⟨hxU, hxHO⟩, rfl⟩, rfl⟩
      · rintro ⟨hyU, w, hwHO, rfl⟩
        let x : Fin d → ℝ := fun r => R * w r - (L : ℝ) * (z r : ℝ)
        have hxHO : x ∈ boxHO := fun r _ => by
          have hr := hwHO r
          rw [div_le_iff₀ hR_pos] at hr
          have h2 : w r * R < (L : ℝ) * ((z r : ℝ) + 1) := (lt_div_iff₀ hR_pos).mp hr.2
          exact ⟨by dsimp [x]; linarith [hr.1], by dsimp [x]; linarith [h2]⟩
        have haffx : aff x = w := haff_inv w
        have hxU : x ∈ Φ ⁻¹' U := by
          change Φ x ∈ U
          dsimp only [Φ]; rw [Set.indicator_of_mem (hboxHO_sub hxHO)]
          change A.chart k (aff x) ∈ U; rw [haffx]; exact hyU
        exact ⟨w, ⟨x, ⟨hxU, hxHO⟩, haffx⟩, rfl⟩
    -- Compute `volume E = R^(-d) * volume (Φ ⁻¹' U ∩ boxHO)` via scaling + translation!
    have hvol_E : volume E = ENNReal.ofReal (R ^ (-(d : ℝ))) * volume (Φ ⁻¹' U ∩ boxHO) := by
      have hmp := PiLp.volume_preserving_toLp (Fin d)
      rw [← hmp.measure_preimage hE_meas.nullMeasurableSet]
      let S0 : Set (Fin d → ℝ) := Φ ⁻¹' U ∩ boxHO
      have hpre_eq : (@WithLp.toLp 2 (Fin d → ℝ)) ⁻¹' E =
          (fun x : Fin d → ℝ => R⁻¹ • x + (fun r => (L : ℝ) * (z r : ℝ) / R)) '' S0 := by
        ext v; simp only [Set.mem_preimage, E, Set.mem_image, S0]
        constructor
        · rintro ⟨x, hx, hxv⟩
          refine ⟨x, hx, ?_⟩
          ext r
          have hr := congr_arg (fun w : Euc d => w r) hxv
          change ((L : ℝ) * (z r : ℝ) + x r) / R = v r at hr
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          rw [← hr]; field_simp [hR_pos.ne']; ring
        · rintro ⟨x, hx, rfl⟩
          refine ⟨x, hx, ?_⟩
          ext r
          change ((L : ℝ) * (z r : ℝ) + x r) / R = R⁻¹ * x r + (L : ℝ) * (z r : ℝ) / R
          field_simp [hR_pos.ne']; ring
      rw [hpre_eq]
      have hadd_img : (fun x : Fin d → ℝ => R⁻¹ • x + (fun r => (L : ℝ) * (z r : ℝ) / R)) '' S0 =
          (fun y : Fin d → ℝ => y + (-(fun r => (L : ℝ) * (z r : ℝ) / R))) ⁻¹' ((R⁻¹ • ·) '' S0) := by
        ext v; simp only [Set.mem_image, Set.mem_preimage]
        constructor
        · rintro ⟨x, hx, rfl⟩
          exact ⟨x, hx, by ext r; simp⟩
        · rintro ⟨x, hx, hv⟩
          exact ⟨x, hx, by
            ext r; have hr := congr_fun hv r
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.neg_apply] at hr ⊢
            linarith⟩
      rw [hadd_img, MeasureTheory.measure_preimage_add_right]
      change volume (R⁻¹ • S0) = ENNReal.ofReal (R ^ (-(d : ℝ))) * volume S0
      rw [Measure.addHaar_smul, Module.finrank_fin_fun, abs_of_pos (pow_pos (inv_pos.mpr hR_pos) d)]
      congr 1
      rw [Real.rpow_neg hR_pos.le, Real.rpow_natCast, inv_pow]
    have hvol_M : M.volMeasure (U ∩ Q) = volume E := by
      rw [← hchart_E]; exact A.chart_vol_preserving k E hE_meas hE_sub_2H
    rw [hvol_M, hvol_E, ← mul_assoc, ← ENNReal.ofReal_mul (div_nonneg hN_pos.le M.vol_pos.le)]
    have hcancel : (N : ℝ) / M.vol * R ^ (-(d : ℝ)) = 1 := by
      rw [← hRd_eq, Real.rpow_neg hR_pos.le, Real.rpow_natCast, mul_inv_cancel₀ (pow_ne_zero d hR_pos.ne')]
    rw [hcancel, ENNReal.ofReal_one, one_mul]
  exact ⟨hΦ_meas, hmap, hΦ_open, hΦ_inj, hbiLip⟩

/-! ### Part 3: Combined random `N`-point configuration and expected Gaussian discrepancy (eqs. 5.14--5.15) -/

/-- Exact residual-cell Gaussian discrepancy bound (eq. 5.15):
for any probability measure `ν` supported on a cell `S` of diameter `≤ D`,
`0 ≤ 1 - ∬ exp(-π t R^2 ‖x - y‖^2) dν dν ≤ min 1 (π t (R * D)^2)`. -/
lemma residual_cell_discrepancy_bounds {m : ℕ} (ν : Measure (Euc m)) [IsProbabilityMeasure ν]
    {S : Set (Euc m)} (hS_ae : ∀ᵐ x ∂ν, x ∈ S) {D : ℝ} (_hD : 0 ≤ D)
    (hdiam : ∀ x ∈ S, ∀ y ∈ S, ‖x - y‖ ≤ D) {R t : ℝ} (hR : 0 < R) (ht : 0 < t) :
    0 ≤ 1 - ∫ x, (∫ y, Real.exp (-Real.pi * t * (R * ‖x - y‖) ^ 2) ∂ν) ∂ν ∧
    1 - ∫ x, (∫ y, Real.exp (-Real.pi * t * (R * ‖x - y‖) ^ 2) ∂ν) ∂ν ≤
      min 1 (Real.pi * t * (R * D) ^ 2) := by
  have hcont : Continuous (fun p : Euc m × Euc m => Real.exp (-Real.pi * t * (R * ‖p.1 - p.2‖) ^ 2)) := by
    fun_prop
  have hprod_int : Integrable (fun p : Euc m × Euc m => Real.exp (-Real.pi * t * (R * ‖p.1 - p.2‖) ^ 2))
      (ν.prod ν) :=
    (integrable_const (1 : ℝ)).mono' hcont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => by
        rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
        exact Real.exp_le_one_iff.mpr (by rw [neg_mul, neg_mul]; linarith [show 0 ≤ Real.pi * t * (R * ‖p.1 - p.2‖) ^ 2 by positivity]))
  have hle1 : (∫ x, (∫ y, Real.exp (-Real.pi * t * (R * ‖x - y‖) ^ 2) ∂ν) ∂ν) ≤ 1 := by
    calc _ ≤ ∫ _x, (1 : ℝ) ∂ν := by
          refine integral_mono hprod_int.integral_prod_left (integrable_const 1) fun x => ?_
          calc (∫ y, Real.exp (-Real.pi * t * (R * ‖x - y‖) ^ 2) ∂ν)
              ≤ ∫ _y, (1 : ℝ) ∂ν := by
                refine integral_mono ?_ (integrable_const 1) fun y =>
                  Real.exp_le_one_iff.mpr (by rw [neg_mul, neg_mul]; linarith [show 0 ≤ Real.pi * t * (R * ‖x - y‖) ^ 2 by positivity])
                exact (integrable_const (1 : ℝ)).mono'
                  (hcont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
                  (Filter.Eventually.of_forall fun y => by
                    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
                    exact Real.exp_le_one_iff.mpr (by rw [neg_mul, neg_mul]; linarith [show 0 ≤ Real.pi * t * (R * ‖x - y‖) ^ 2 by positivity]))
            _ = 1 := by rw [integral_const, probReal_univ, one_smul]
      _ = 1 := by rw [integral_const, probReal_univ, one_smul]
  have hnn : 0 ≤ ∫ x, (∫ y, Real.exp (-Real.pi * t * (R * ‖x - y‖) ^ 2) ∂ν) ∂ν :=
    integral_nonneg fun _ => integral_nonneg fun _ => Real.exp_nonneg _
  have hlow : 1 - Real.pi * t * (R * D) ^ 2 ≤
      ∫ x, (∫ y, Real.exp (-Real.pi * t * (R * ‖x - y‖) ^ 2) ∂ν) ∂ν := by
    calc 1 - Real.pi * t * (R * D) ^ 2
        = ∫ _x, (1 - Real.pi * t * (R * D) ^ 2) ∂ν := by rw [integral_const, probReal_univ, one_smul]
      _ ≤ ∫ x, (∫ y, Real.exp (-Real.pi * t * (R * ‖x - y‖) ^ 2) ∂ν) ∂ν := by
          refine integral_mono_ae (integrable_const _) hprod_int.integral_prod_left ?_
          filter_upwards [hS_ae] with x hx
          calc 1 - Real.pi * t * (R * D) ^ 2
              = ∫ _y, (1 - Real.pi * t * (R * D) ^ 2) ∂ν := by rw [integral_const, probReal_univ, one_smul]
            _ ≤ ∫ y, Real.exp (-Real.pi * t * (R * ‖x - y‖) ^ 2) ∂ν := by
                refine integral_mono_ae (integrable_const _) ?_ ?_
                · exact (integrable_const (1 : ℝ)).mono'
                    (hcont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
                    (Filter.Eventually.of_forall fun y => by
                      rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
                      exact Real.exp_le_one_iff.mpr (by rw [neg_mul, neg_mul]; linarith [show 0 ≤ Real.pi * t * (R * ‖x - y‖) ^ 2 by positivity]))
                · filter_upwards [hS_ae] with y hy
                  have hdist : ‖x - y‖ ≤ D := hdiam x hx y hy
                  have hsq : (R * ‖x - y‖) ^ 2 ≤ (R * D) ^ 2 :=
                    pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hdist hR.le) 2
                  have hexp := Real.add_one_le_exp (-Real.pi * t * (R * ‖x - y‖) ^ 2)
                  have hpit : 0 ≤ Real.pi * t := by positivity
                  nlinarith
  exact ⟨by linarith, le_min (by linarith) (by linarith)⟩

/-- Lemma 5.3 + Lemma 5.5(1) assembled on `M`:
for fixed `M`, `ε ∈ (0, 1/2)`, `P : FlatCubeParams d` (`P.L = L`), there exist `N₀ ≥ 1`, `C_res > 0`,
and `C_fn : ℝ → ℝ` (positive on `(0, 2)`) such that for every `N ≥ N₀`, there is a probability space
`(Ω, μ)` and a measurable `N`-point random configuration `X : Ω → (Fin N → Euc m)` which is a.s.
a valid `Config M.carrier N`, with `K * L^d + m_res = N`, `m_res ≤ C_res * R^(d-1)`, residual
diameters obeying the `R^(a/d - 1)` moment bound, and expected Gaussian discrepancy `E[D_N(t)]`
satisfying both the curved-to-flat upper bound and the linear small-`t` upper bound. -/
private lemma measurable_gaussKer {α : Type*} [MeasurableSpace α] {m : ℕ}
    {R t : ℝ} {f g : α → Euc m} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun a => Real.exp (-Real.pi * t * (R * ‖f a - g a‖) ^ 2)) :=
  Real.continuous_exp.measurable.comp
    (measurable_const.mul ((measurable_const.mul (hf.sub hg).norm).pow_const 2))

set_option maxHeartbeats 800000 in
theorem exists_tiling_random_config {d m : ℕ} (M : HomogeneousManifold d m) (hd : 2 ≤ d)
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (P : FlatCubeParams d) :
    ∃ (N₀ : ℕ) (C_res : ℝ) (C_fn : ℝ → ℝ),
      2 ≤ N₀ ∧ 0 < C_res ∧ (∀ a : ℝ, 0 < a → a < 2 → 0 < C_fn a) ∧
      ∀ N : ℕ, N₀ ≤ N →
        let R : ℝ := microScale M.vol d N
        1 ≤ R ∧
        ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
          (X : Ω → Fin N → Euc m) (K m_res : ℕ) (diam : Fin m_res → ℝ),
          K * P.L ^ d + m_res = N ∧
          (m_res : ℝ) ≤ C_res * R ^ (d - 1) ∧
          (∀ j, 0 ≤ diam j) ∧
          (∀ a : ℝ, 0 < a → a < 2 →
            (1 / (N : ℝ)) * ∑ j : Fin m_res, (R * diam j) ^ a ≤
              C_fn a * (1 + C_res) * R ^ (a / (d : ℝ) - 1)) ∧
          (∀ i : Fin N, Measurable (fun ω => X ω i)) ∧
          (∀ᵐ ω ∂μ, (∀ i : Fin N, X ω i ∈ M.carrier) ∧ Function.Injective (X ω)) ∧
          (∀ t : ℝ, 0 < t →
            Integrable (fun ω => gaussD M.volMeasure M.basePoint M.vol d (X ω) t) μ ∧
            0 ≤ ∫ ω, gaussD M.volMeasure M.basePoint M.vol d (X ω) t ∂μ ∧
            (∫ ω, gaussD M.volMeasure M.basePoint M.vol d (X ω) t ∂μ) ≤
              (((K * P.L ^ d : ℕ) : ℝ) / (N : ℝ)) *
                (1 + P.S_flat (t * (1 + ε)⁻¹ ^ 2) - P.I_flat (t * (1 + ε) ^ 2)) +
              (1 / (N : ℝ)) * ∑ j : Fin m_res, min 1 (Real.pi * t * (R * diam j) ^ 2) ∧
            (∫ ω, gaussD M.volMeasure M.basePoint M.vol d (X ω) t ∂μ) ≤
              (((K * P.L ^ d : ℕ) : ℝ) / (N : ℝ)) *
                (16 * Real.pi * (d : ℝ) * (P.L : ℝ) ^ (d + 2) * t) +
              (1 / (N : ℝ)) * ∑ j : Fin m_res, min 1 (Real.pi * t * (R * diam j) ^ 2)) := by
  have : IsFiniteMeasure M.volMeasure := M.isFiniteMeasure
  rcases exists_chart_cube_tiling M hd ε hε0 hε1 P.L P.hL2 with
    ⟨N₀', C_res, hN₀'1, hC_res, htiling⟩
  rcases exists_dyadic_residual_partition M hd with ⟨C_fn, hC_fn, hdyad⟩
  refine ⟨max N₀' 2, C_res, C_fn, le_max_right _ _, hC_res, hC_fn, fun N hN => ?_⟩
  have hN_ge : N₀' ≤ N := le_trans (le_max_left _ _) hN
  have hN2 : 2 ≤ N := le_trans (le_max_right _ _) hN
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  let A := M.atlas ε hε0 hε1
  let R : ℝ := microScale M.vol d N
  have hR_pos : 0 < R := microScale_pos M.vol_pos (by omega)
  rcases htiling N hN_ge with ⟨hR1, K, m_res, chartIdx, gridOff, Q, M_res,
    hKm, hm_res_bd, hQ_eq, hCl_subH, hCl_piece, hQ_meas, hMres_meas, hMres_sub,
    hQ_disj, hQM_disj, hcover_M, hQ_vol, hMres_vol⟩
  rcases hdyad N m_res M_res hN1 hR1 hMres_meas hMres_sub hMres_vol with
    ⟨S, diam, hS_meas, hS_sub, hS_disj, hS_vol, hdiam_nn, hdiam_bd, hdiam_mom⟩
  refine ⟨hR1, ?_⟩
  -- Build the product probability space `Ω = (Fin K → P.Omega) × (Fin m_res → Euc m)`
  let boxL : Set (Fin d → ℝ) := axisBox (fun _ => (0 : ℝ)) (fun _ => (P.L : ℝ))
  let Φ : Fin K → (Fin d → ℝ) → Euc m := fun q =>
    boxL.indicator fun x => A.chart (chartIdx q) ((EuclideanSpace.equiv (Fin d) ℝ).symm
      (fun r => ((P.L : ℝ) * (gridOff q r : ℝ) + x r) / R))
  have hΦ_props : ∀ q : Fin K,
      Measurable (Φ q) ∧
      Measure.map (Φ q) (volume.restrict boxL) = ENNReal.ofReal ((N : ℝ) / M.vol) • (M.volMeasure.restrict (Q q)) ∧
      (∀ x : Fin d → ℝ, (∀ r : Fin d, 0 < x r ∧ x r < (P.L : ℝ)) → Φ q x ∈ Q q) ∧
      Set.InjOn (Φ q) boxL ∧
      (∀ x ∈ boxL, ∀ y ∈ boxL,
        (1 + ε)⁻¹ * ‖(EuclideanSpace.equiv (Fin d) ℝ).symm x - (EuclideanSpace.equiv (Fin d) ℝ).symm y‖ ≤
          ‖R • Φ q x - R • Φ q y‖ ∧
        ‖R • Φ q x - R • Φ q y‖ ≤
          (1 + ε) * ‖(EuclideanSpace.equiv (Fin d) ℝ).symm x - (EuclideanSpace.equiv (Fin d) ℝ).symm y‖) := fun q => by
    have h := map_chartAff_volume_boxL M hd hε0 hε1 P.hL2 hN1 (chartIdx q) (gridOff q) (hCl_subH q)
    simpa [Φ, hQ_eq q, A, R, boxL] using h
  let ν : Fin m_res → Measure (Euc m) := fun j =>
    ENNReal.ofReal ((N : ℝ) / M.vol) • M.volMeasure.restrict (S j)
  have hν_prob : ∀ j : Fin m_res, IsProbabilityMeasure (ν j) := fun j => ⟨by
    change (ENNReal.ofReal ((N : ℝ) / M.vol) • M.volMeasure.restrict (S j)) Set.univ = 1
    rw [Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
    have hSj_eq : M.volMeasure (S j) = ENNReal.ofReal (M.vol / (N : ℝ)) := by
      rw [← hS_vol j, ENNReal.ofReal_toReal (measure_ne_top M.volMeasure _)]
    rw [hSj_eq, ← ENNReal.ofReal_mul (div_nonneg hN_pos.le M.vol_pos.le)]
    have h1 : (N : ℝ) / M.vol * (M.vol / (N : ℝ)) = 1 := by field_simp [M.vol_pos.ne', hN_pos.ne']
    rw [h1, ENNReal.ofReal_one]⟩
  let μQ : Measure (Fin K → P.Omega) := Measure.pi fun _ : Fin K => P.muFlat
  let μS : Measure (Fin m_res → Euc m) := Measure.pi ν
  let Ω : Type := (Fin K → P.Omega) × (Fin m_res → Euc m)
  let μ : Measure Ω := μQ.prod μS
  have : IsProbabilityMeasure μ := Measure.prod.instIsProbabilityMeasure μQ μS
  -- Equivalence `Fin N ≃ (Fin K × Fin (P.L ^ d)) ⊕ Fin m_res`
  let eN : Fin N ≃ (Fin K × Fin (P.L ^ d)) ⊕ Fin m_res :=
    (finCongr hKm.symm).trans (finSumFinEquiv.symm.trans (Equiv.sumCongr finProdFinEquiv.symm (Equiv.refl _)))
  let X : Ω → Fin N → Euc m := fun ω i =>
    match eN i with
    | Sum.inl (q, r) => Φ q (P.flatPtsVec (ω.1 q) r)
    | Sum.inr j => ω.2 j
  have hX_meas : ∀ i : Fin N, Measurable (fun ω : Ω => X ω i) := by
    intro i; dsimp only [X]
    cases eN i with
    | inl qr =>
        exact (hΦ_props qr.1).1.comp
          ((P.measurable_flatPtsVec qr.2).comp ((measurable_pi_apply qr.1).comp measurable_fst))
    | inr j => exact (measurable_pi_apply j).comp measurable_snd
  -- Almost sure validity: all points lie in their disjoint blocks (`Q q` or `S j`) and are pairwise distinct!
  have hQ_ae : ∀ᵐ ω : Ω ∂μ, ∀ q : Fin K,
      Function.Injective (P.flatPtsVec (ω.1 q)) ∧
      Finset.univ.image (P.flatPtsVec (ω.1 q)) = P.flatPts (ω.1 q) ∧
      (∀ r : Fin (P.L ^ d), ∀ c : Fin d, 0 < P.flatPtsVec (ω.1 q) r c ∧ P.flatPtsVec (ω.1 q) r c < (P.L : ℝ)) := by
    rw [ae_all_iff]
    intro q
    have hmp : MeasurePreserving (fun ω : Ω => ω.1 q) μ P.muFlat :=
      (MeasureTheory.measurePreserving_eval (fun _ : Fin K => P.muFlat) q).comp
        (MeasureTheory.measurePreserving_fst (μ := μQ) (ν := μS))
    exact hmp.quasiMeasurePreserving.ae P.flatPtsVec_ae_bijective
  have hS_ae_each : ∀ j : Fin m_res, ∀ᵐ y ∂(ν j), y ∈ S j := fun j => by
    rw [ae_iff]
    change (ENNReal.ofReal ((N : ℝ) / M.vol) • M.volMeasure.restrict (S j)) (S j)ᶜ = 0
    rw [Measure.smul_apply, Measure.restrict_apply (hS_meas j).compl, Set.compl_inter_self,
      measure_empty, smul_zero]
  have hS_ae : ∀ᵐ ω : Ω ∂μ, ∀ j : Fin m_res, ω.2 j ∈ S j := by
    rw [ae_all_iff]
    intro j
    have hmp : MeasurePreserving (fun ω : Ω => ω.2 j) μ (ν j) :=
      (MeasureTheory.measurePreserving_eval ν j).comp
        (MeasureTheory.measurePreserving_snd (μ := μQ) (ν := μS))
    exact hmp.quasiMeasurePreserving.ae (hS_ae_each j)
  have hQ_sub_M : ∀ q : Fin K, Q q ⊆ M.carrier := fun q => by
    rw [← hcover_M]; exact (Set.subset_iUnion Q q).trans Set.subset_union_left
  have hX_ae_valid : ∀ᵐ ω : Ω ∂μ, (∀ i : Fin N, X ω i ∈ M.carrier) ∧ Function.Injective (X ω) := by
    filter_upwards [hQ_ae, hS_ae] with ω hq hs
    have hmem_block : ∀ i : Fin N, match eN i with
        | Sum.inl (q, _) => X ω i ∈ Q q
        | Sum.inr j => X ω i ∈ S j := by
      intro i; dsimp only [X]
      cases he : eN i with
      | inl qr => exact (hΦ_props qr.1).2.2.1 _ ((hq qr.1).2.2 qr.2)
      | inr j => exact hs j
    refine ⟨fun i => ?_, fun i₁ i₂ heq => ?_⟩
    · have hm := hmem_block i
      cases he : eN i with
      | inl qr => rw [he] at hm; exact hQ_sub_M qr.1 hm
      | inr j => rw [he] at hm; exact hMres_sub (hS_sub j hm)
    · apply eN.injective
      have hm1 := hmem_block i₁; have hm2 := hmem_block i₂
      dsimp only [X] at heq hm1 hm2
      cases he1 : eN i₁ with
      | inl qr1 =>
          rw [he1] at hm1 heq
          dsimp only at hm1 heq
          cases he2 : eN i₂ with
          | inl qr2 =>
              rw [he2] at hm2 heq
              dsimp only at hm2 heq
              have hq_eq : qr1.1 = qr2.1 := by
                by_contra hne
                exact Set.disjoint_left.mp (hQ_disj hne) hm1 (by rw [heq]; exact hm2)
              cases qr1 with | mk q1 r1 =>
              cases qr2 with | mk q2 r2 =>
              dsimp at hq_eq; subst hq_eq
              have hbox1 : P.flatPtsVec (ω.1 q1) r1 ∈ boxL := fun c _ =>
                ⟨((hq q1).2.2 r1 c).1.le, ((hq q1).2.2 r1 c).2.le⟩
              have hbox2 : P.flatPtsVec (ω.1 q1) r2 ∈ boxL := fun c _ =>
                ⟨((hq q1).2.2 r2 c).1.le, ((hq q1).2.2 r2 c).2.le⟩
              have hv_eq := (hΦ_props q1).2.2.2.1 hbox1 hbox2 heq
              have hr_eq := (hq q1).1 hv_eq
              rw [hr_eq]
          | inr j2 =>
              rw [he2] at hm2 heq
              dsimp only at hm2 heq
              exact False.elim (Set.disjoint_left.mp (hQM_disj qr1.1) hm1 (hS_sub j2 (by rw [heq]; exact hm2)))
      | inr j1 =>
          rw [he1] at hm1 heq
          dsimp only at hm1 heq
          cases he2 : eN i₂ with
          | inl qr2 =>
              rw [he2] at hm2 heq
              dsimp only at hm2 heq
              exact False.elim (Set.disjoint_left.mp (hQM_disj qr2.1) hm2 (hS_sub j1 (by rw [← heq]; exact hm1)))
          | inr j2 =>
              rw [he2] at hm2 heq
              dsimp only at hm2 heq
              have hj_eq : j1 = j2 := by
                by_contra hne
                exact Set.disjoint_left.mp (hS_disj hne) hm1 (by rw [heq]; exact hm2)
              rw [hj_eq]
  -- Decomposition of `((N : ℝ) / M.vol) * ∫ y, f y ∂M.volMeasure` across the blocks `Q q` and `S j`
  have hMres_null : M.volMeasure (M_res \ ⋃ j : Fin m_res, S j) = 0 := by
    have hU_sub : (⋃ j : Fin m_res, S j) ⊆ M_res := Set.iUnion_subset hS_sub
    have hU_meas : MeasurableSet (⋃ j : Fin m_res, S j) := MeasurableSet.iUnion hS_meas
    have hU_vol : (M.volMeasure (⋃ j : Fin m_res, S j)).toReal = (m_res : ℝ) * (M.vol / (N : ℝ)) := by
      have hbu : (⋃ j : Fin m_res, S j) = ⋃ j ∈ (Finset.univ : Finset (Fin m_res)), S j := by simp
      rw [hbu, measure_biUnion_finset (fun i _ j _ hij => hS_disj hij) (fun j _ => hS_meas j),
        ENNReal.toReal_sum (fun _ _ => measure_ne_top M.volMeasure _)]
      simp [hS_vol]
    rw [measure_sdiff hU_sub hU_meas.nullMeasurableSet (measure_ne_top M.volMeasure _)]
    have hEq : M.volMeasure M_res = M.volMeasure (⋃ j : Fin m_res, S j) := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top M.volMeasure M_res),
        ← ENNReal.ofReal_toReal (measure_ne_top M.volMeasure (⋃ j : Fin m_res, S j)), hMres_vol, hU_vol]
    rw [hEq, tsub_self]
  have hvol_decomp : ∀ f : Euc m → ℝ, Integrable f M.volMeasure →
      ((N : ℝ) / M.vol) * (∫ y, f y ∂M.volMeasure) =
        (∑ q : Fin K, ∫ x : Fin d → ℝ in boxL, f (Φ q x)) +
        (∑ j : Fin m_res, ∫ y, f y ∂(ν j)) := by
    intro f hf
    have hQ_int_eq : ∀ q : Fin K,
        (∫ x : Fin d → ℝ in boxL, f (Φ q x)) = ((N : ℝ) / M.vol) * ∫ y in Q q, f y ∂M.volMeasure := by
      intro q
      rw [← integral_map (hΦ_props q).1.aemeasurable (by
        rw [(hΦ_props q).2.1]
        exact (hf.integrableOn.aestronglyMeasurable).smul_measure _)]
      rw [(hΦ_props q).2.1, integral_smul_measure, ENNReal.toReal_ofReal (div_nonneg hN_pos.le M.vol_pos.le), smul_eq_mul]
    have hS_int_eq : ∀ j : Fin m_res,
        (∫ y, f y ∂(ν j)) = ((N : ℝ) / M.vol) * ∫ y in S j, f y ∂M.volMeasure := fun j => by
      dsimp [ν]; rw [integral_smul_measure, ENNReal.toReal_ofReal (div_nonneg hN_pos.le M.vol_pos.le), smul_eq_mul]
    simp_rw [hQ_int_eq, hS_int_eq, ← Finset.mul_sum, ← mul_add]
    congr 1
    -- Split `∫ f ∂M.volMeasure` over `M.carrier = (⋃ q, Q q) ∪ M_res` and `M_res =ae ⋃ j, S j`
    have hM_eq : (∫ y, f y ∂M.volMeasure) = ∫ y in M.carrier, f y ∂M.volMeasure :=
      (setIntegral_eq_integral_of_ae_compl_eq_zero (by
        filter_upwards [ae_iff.mpr M.vol_compl_zero] with y hy; intro h; exact False.elim (h hy))).symm
    have hMres_eq_US : (∫ y in M_res, f y ∂M.volMeasure) = ∫ y in (⋃ j : Fin m_res, S j), f y ∂M.volMeasure := by
      refine setIntegral_congr_set ?_
      rw [ae_eq_set]
      refine ⟨hMres_null, ?_⟩
      have hemp : (⋃ j : Fin m_res, S j) \ M_res = ∅ :=
        Set.sdiff_eq_empty.mpr (Set.iUnion_subset hS_sub)
      rw [hemp, measure_empty]
    have hQ_bu : (⋃ q : Fin K, Q q) = ⋃ q ∈ (Finset.univ : Finset (Fin K)), Q q := by simp
    have hS_bu : (⋃ j : Fin m_res, S j) = ⋃ j ∈ (Finset.univ : Finset (Fin m_res)), S j := by simp
    rw [hM_eq, ← hcover_M, setIntegral_union (Set.disjoint_iUnion_left.mpr hQM_disj) hMres_meas
      hf.integrableOn hf.integrableOn, hMres_eq_US, hQ_bu, hS_bu,
      integral_biUnion_finset Finset.univ (fun q _ => hQ_meas q) (fun q₁ _ q₂ _ hq => hQ_disj hq) (fun _ _ => hf.integrableOn),
      integral_biUnion_finset Finset.univ (fun j _ => hS_meas j) (fun j₁ _ j₂ _ hj => hS_disj hj) (fun _ _ => hf.integrableOn)]
  -- Unbiasedness of each cube block `q` for any bounded continuous `g : Euc m → ℝ`
  have hQ_unbiased : ∀ (q : Fin K) (g : Euc m → ℝ), Continuous g → (∀ y, ‖g y‖ ≤ 1) →
      (∫ ω_q, (∑ r : Fin (P.L ^ d), g (Φ q (P.flatPtsVec ω_q r))) ∂P.muFlat) =
        ∫ x : Fin d → ℝ in boxL, g (Φ q x) := by
    intro q g hg hgb
    have hsum_ae : (fun ω_q : P.Omega => ∑ r : Fin (P.L ^ d), g (Φ q (P.flatPtsVec ω_q r))) =ᵐ[P.muFlat]
        fun ω_q => ∑ p ∈ P.flatPts ω_q, g (Φ q p) := by
      filter_upwards [P.flatPtsVec_ae_bijective] with ω_q ⟨hinj, himg, _⟩
      rw [← himg, Finset.sum_image (fun r₁ _ r₂ _ h => hinj h)]
    rw [integral_congr_ae hsum_ae]
    have hcomp_meas : Measurable (fun x : Fin d → ℝ => g (Φ q x)) := hg.measurable.comp (hΦ_props q).1
    have hcomp_int : IntegrableOn (fun x : Fin d → ℝ => g (Φ q x)) boxL := by
      have : IsFiniteMeasure (volume.restrict boxL) :=
        ⟨by rw [Measure.restrict_apply_univ, volume_cubeL P.L_pos.le]; exact ENNReal.ofReal_lt_top⟩
      exact (integrable_const (1 : ℝ)).mono' hcomp_meas.aestronglyMeasurable
        (Filter.Eventually.of_forall fun x => hgb _)
    exact P.flatPts_unbiased_sum (fun x => g (Φ q x)) hcomp_int
  -- Now prove the expected Gaussian discrepancy bounds for any `t > 0`!
  refine ⟨Ω, inferInstance, μ, inferInstance, X, K, m_res, diam, hKm, hm_res_bd, hdiam_nn,
    fun a ha0 ha2 => ?_, hX_meas, hX_ae_valid, fun t ht => ?_⟩
  · have h1 := hdiam_mom a ha0 ha2
    have hm_le : (m_res : ℝ) / R ^ (d - 1) ≤ C_res :=
      (div_le_iff₀ (pow_pos hR_pos (d - 1))).mpr hm_res_bd
    have hCpos : 0 < C_fn a := hC_fn a ha0 ha2
    have hRnn : 0 ≤ R ^ (a / (d : ℝ) - 1) := Real.rpow_nonneg hR_pos.le _
    exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith : 1 + (m_res : ℝ) / R ^ (d - 1) ≤ 1 + C_res) hCpos.le) hRnn)
  · -- Fix `t > 0`, let `G x y = exp(-π t (R * ‖x - y‖)^2)`
    let G : Euc m → Euc m → ℝ := fun x y => Real.exp (-Real.pi * t * (R * ‖x - y‖) ^ 2)
    have hG_cont : Continuous (Function.uncurry G) := by dsimp [Function.uncurry, G]; fun_prop
    have hG_cont_right : ∀ x : Euc m, Continuous (fun y : Euc m => G x y) := fun x => by dsimp [G]; fun_prop
    have hG_cont_left : ∀ y : Euc m, Continuous (fun x : Euc m => G x y) := fun y => by dsimp [G]; fun_prop
    have hG_symm : ∀ x y, G x y = G y x := fun x y => by dsimp [G]; rw [norm_sub_rev]
    have hG_nn : ∀ x y, 0 ≤ G x y := fun _ _ => Real.exp_nonneg _
    have hG_le1 : ∀ x y, G x y ≤ 1 := fun x y =>
      Real.exp_le_one_iff.mpr (by rw [neg_mul, neg_mul]; linarith [show 0 ≤ Real.pi * t * (R * ‖x - y‖) ^ 2 by positivity])
    have hG_bd : ∀ x y, ‖G x y‖ ≤ 1 := fun x y => by rw [Real.norm_of_nonneg (hG_nn x y)]; exact hG_le1 x y
    have hD_int : Integrable (fun ω => gaussD M.volMeasure M.basePoint M.vol d (X ω) t) μ := by
      unfold gaussD gaussH
      refine ((integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ?_).const_mul _).sub
        (integrable_const _)
      exact (integrable_const (1 : ℝ)).mono'
        (measurable_gaussKer (hX_meas i) (hX_meas j)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω => hG_bd _ _)
    -- Row integral equality by extrinsic homogeneity
    have hrow_const : ∀ x ∈ M.carrier,
        ((N : ℝ) / M.vol) * (∫ y, G x y ∂M.volMeasure) = gaussB M.volMeasure M.basePoint M.vol d N t := by
      intro x hx
      unfold gaussB rowIntegral
      congr 1
      have hG_rew : (fun y : Euc m => G x y) = fun y => Real.exp (-Real.pi * (R ^ 2 * t) * ‖x - y‖ ^ 2) := by
        ext y; dsimp [G]; congr 1; ring
      rw [hG_rew]
      exact rowIntegral_eq_basePoint M hx (R ^ 2 * t)
    have hB_double : ((N : ℝ) / M.vol) * (∫ x, (((N : ℝ) / M.vol) * ∫ y, G x y ∂M.volMeasure) ∂M.volMeasure) =
        (N : ℝ) * gaussB M.volMeasure M.basePoint M.vol d N t := by
      have hae : (fun x : Euc m => ((N : ℝ) / M.vol) * ∫ y, G x y ∂M.volMeasure) =ᵐ[M.volMeasure]
          fun _ => gaussB M.volMeasure M.basePoint M.vol d N t := by
        filter_upwards [ae_iff.mpr M.vol_compl_zero] with x hx
        exact hrow_const x hx
      rw [integral_congr_ae hae, integral_const_volMeasure]
      field_simp [M.vol_pos.ne']
    -- Define the block discrepancy terms `E_QQ`, `E_QS`, `E_SS`
    let intQ : Fin K → Euc m → ℝ := fun q x => ∫ y : Fin d → ℝ in boxL, G x (Φ q y)
    let intS : Fin m_res → Euc m → ℝ := fun j x => ∫ y, G x y ∂(ν j)
    have hrow_decomp : ∀ x : Euc m,
        ((N : ℝ) / M.vol) * (∫ y, G x y ∂M.volMeasure) =
          (∑ q : Fin K, intQ q x) + (∑ j : Fin m_res, intS j x) := fun x =>
      hvol_decomp (G x) ((integrable_const (1 : ℝ)).mono'
        (hG_cont_right _).aestronglyMeasurable
        (Filter.Eventually.of_forall fun y => hG_bd x y))
    have hB_decomp : (N : ℝ) * gaussB M.volMeasure M.basePoint M.vol d N t =
        (∑ q₁ : Fin K, ∑ q₂ : Fin K, ∫ x : Fin d → ℝ in boxL, intQ q₂ (Φ q₁ x)) +
        2 * (∑ q : Fin K, ∑ j : Fin m_res, ∫ x : Fin d → ℝ in boxL, intS j (Φ q x)) +
        (∑ j₁ : Fin m_res, ∑ j₂ : Fin m_res, ∫ x, intS j₂ x ∂(ν j₁)) := by
      rw [← hB_double]
      have h1 := hvol_decomp (fun x => ((N : ℝ) / M.vol) * ∫ y, G x y ∂M.volMeasure)
        ((integrable_const ((N : ℝ) / M.vol * M.vol)).mono'
          ((continuous_const.mul (by
            have hcont_row : Continuous (fun x : Euc m => ∫ y, G x y ∂M.volMeasure) :=
              continuous_of_dominated (fun x => (hG_cont_right _).aestronglyMeasurable)
                (fun x => Filter.Eventually.of_forall fun y => hG_bd x y) (integrable_const 1)
                (Filter.Eventually.of_forall fun y => hG_cont_left _)
            exact hcont_row)).aestronglyMeasurable)
          (Filter.Eventually.of_forall fun x => by
            rw [Real.norm_eq_abs, abs_mul, abs_of_pos (div_pos hN_pos M.vol_pos)]
            have hle : |∫ y, G x y ∂M.volMeasure| ≤ M.vol := by
              rw [abs_of_nonneg (integral_nonneg fun _ => hG_nn _ _)]
              calc ∫ y, G x y ∂M.volMeasure ≤ ∫ _y, (1 : ℝ) ∂M.volMeasure :=
                    integral_mono ((integrable_const (1 : ℝ)).mono'
                      (hG_cont_right _).aestronglyMeasurable
                      (Filter.Eventually.of_forall fun y => hG_bd x y))
                      (integrable_const 1) (fun y => hG_le1 x y)
                _ = M.vol := by rw [integral_const_volMeasure, mul_one]
            exact mul_le_mul_of_nonneg_left hle (div_pos hN_pos M.vol_pos).le))
      rw [h1]
      have hI_Q_cont : ∀ q : Fin K, Continuous (intQ q) := fun q => by
        have : IsFiniteMeasure (volume.restrict boxL) :=
          ⟨by rw [Measure.restrict_apply_univ, volume_cubeL P.L_pos.le]; exact ENNReal.ofReal_lt_top⟩
        exact continuous_of_dominated
          (fun x => (measurable_gaussKer measurable_const (hΦ_props q).1).aestronglyMeasurable)
          (fun x => Filter.Eventually.of_forall fun y => hG_bd x (Φ q y)) (integrable_const 1)
          (Filter.Eventually.of_forall fun y => hG_cont_left _)
      have hI_S_cont : ∀ j : Fin m_res, Continuous (intS j) := fun j =>
        continuous_of_dominated
          (fun x => (hG_cont_right _).aestronglyMeasurable)
          (fun x => Filter.Eventually.of_forall fun y => hG_bd x y) (integrable_const 1)
          (Filter.Eventually.of_forall fun y => hG_cont_left _)
      have : IsFiniteMeasure (volume.restrict boxL) :=
        ⟨by rw [Measure.restrict_apply_univ, volume_cubeL P.L_pos.le]; exact ENNReal.ofReal_lt_top⟩
      have hintQ_box : ∀ q₁ q₂ : Fin K, IntegrableOn (fun x => intQ q₂ (Φ q₁ x)) boxL := fun q₁ q₂ =>
        (integrable_const ((P.L : ℝ) ^ d)).mono'
          ((hI_Q_cont q₂).measurable.comp (hΦ_props q₁).1).aestronglyMeasurable
          (Filter.Eventually.of_forall fun x => by
            dsimp [intQ]
            have h := norm_integral_le_of_norm_le_const (μ := volume.restrict boxL) (C := (1 : ℝ))
              (Filter.Eventually.of_forall fun y => hG_bd (Φ q₁ x) (Φ q₂ y))
            simpa [boxL, Measure.real, Measure.restrict_apply_univ, volume_cubeL P.L_pos.le,
              ENNReal.toReal_ofReal (pow_nonneg P.L_pos.le d)] using h)
      have hintS_box : ∀ (q : Fin K) (j : Fin m_res), IntegrableOn (fun x => intS j (Φ q x)) boxL := fun q j =>
        (integrable_const (1 : ℝ)).mono'
          ((hI_S_cont j).measurable.comp (hΦ_props q).1).aestronglyMeasurable
          (Filter.Eventually.of_forall fun x => by
            dsimp [intS]
            have h := norm_integral_le_of_norm_le_const (μ := ν j) (C := (1 : ℝ))
              (Filter.Eventually.of_forall fun y => hG_bd (Φ q x) y)
            simpa [probReal_univ] using h)
      have hintQ_nu : ∀ (j : Fin m_res) (q : Fin K), Integrable (intQ q) (ν j) := fun j q =>
        (integrable_const ((P.L : ℝ) ^ d)).mono' (hI_Q_cont q).aestronglyMeasurable
          (Filter.Eventually.of_forall fun x => by
            dsimp [intQ]
            have h := norm_integral_le_of_norm_le_const (μ := volume.restrict boxL) (C := (1 : ℝ))
              (Filter.Eventually.of_forall fun y => hG_bd x (Φ q y))
            simpa [boxL, Measure.real, Measure.restrict_apply_univ, volume_cubeL P.L_pos.le,
              ENNReal.toReal_ofReal (pow_nonneg P.L_pos.le d)] using h)
      have hintS_nu : ∀ j₁ j₂ : Fin m_res, Integrable (intS j₂) (ν j₁) := fun j₁ j₂ =>
        (integrable_const (1 : ℝ)).mono' (hI_S_cont j₂).aestronglyMeasurable
          (Filter.Eventually.of_forall fun x => by
            dsimp [intS]
            have h := norm_integral_le_of_norm_le_const (μ := ν j₂) (C := (1 : ℝ))
              (Filter.Eventually.of_forall fun y => hG_bd x y)
            simpa [probReal_univ] using h)
      -- Symmetry `∫ y, intQ q y ∂(ν j) = ∫ x in boxL, intS j (Φ q x)` by Fubini!
      have hsymm_QS : ∀ (q : Fin K) (j : Fin m_res),
          (∫ y, intQ q y ∂(ν j)) = ∫ x : Fin d → ℝ in boxL, intS j (Φ q x) := fun q j => by
        dsimp [intQ, intS]
        have hprod : Integrable (Function.uncurry fun y x => G y (Φ q x)) ((ν j).prod (volume.restrict boxL)) :=
          (integrable_const (1 : ℝ)).mono'
            (measurable_gaussKer measurable_fst ((hΦ_props q).1.comp measurable_snd)).aestronglyMeasurable
            (Filter.Eventually.of_forall fun p => hG_bd _ _)
        rw [integral_integral_swap hprod]
        refine setIntegral_congr_fun (measurableSet_axisBox _ _) fun x _ => ?_
        exact integral_congr_ae (Filter.Eventually.of_forall fun y => hG_symm y (Φ q x))
      simp_rw [hrow_decomp]
      have hsum1 : ∀ q₁ : Fin K,
          (∫ x in boxL, (∑ q₂ : Fin K, intQ q₂ (Φ q₁ x)) + ∑ j : Fin m_res, intS j (Φ q₁ x)) =
          (∑ q₂ : Fin K, ∫ x in boxL, intQ q₂ (Φ q₁ x)) + ∑ j : Fin m_res, ∫ x in boxL, intS j (Φ q₁ x) := fun q₁ => by
        rw [integral_add (integrable_finsetSum _ fun q₂ _ => hintQ_box q₁ q₂)
          (integrable_finsetSum _ fun j _ => hintS_box q₁ j),
          integral_finsetSum _ fun q₂ _ => hintQ_box q₁ q₂,
          integral_finsetSum _ fun j _ => hintS_box q₁ j]
      have hsum2 : ∀ j₁ : Fin m_res,
          (∫ x, (∑ q : Fin K, intQ q x) + ∑ j₂ : Fin m_res, intS j₂ x ∂(ν j₁)) =
          (∑ q : Fin K, ∫ x, intQ q x ∂(ν j₁)) + ∑ j₂ : Fin m_res, ∫ x, intS j₂ x ∂(ν j₁) := fun j₁ => by
        rw [integral_add (integrable_finsetSum _ fun q _ => hintQ_nu j₁ q)
          (integrable_finsetSum _ fun j₂ _ => hintS_nu j₁ j₂),
          integral_finsetSum _ fun q _ => hintQ_nu j₁ q,
          integral_finsetSum _ fun j₂ _ => hintS_nu j₁ j₂]
      simp_rw [hsum1, hsum2, Finset.sum_add_distrib, hsymm_QS]
      rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin m_res))) (t := (Finset.univ : Finset (Fin K)))]
      ring
    -- Compute `∫ ω, (N * gaussD(X ω, t)) ∂μ` by splitting `∑_{i, j} G(X ω i, X ω j)` into QQ, QS, SQ, SS!
    have hExp_D : (N : ℝ) * (∫ ω, gaussD M.volMeasure M.basePoint M.vol d (X ω) t ∂μ) =
        (∑ q : Fin K, ∫ ω_q, P.curvedCubeEnergy (fun x => R • Φ q x) (P.flatPts ω_q) t ∂P.muFlat) +
        (∑ j : Fin m_res, (1 - ∫ x, intS j x ∂(ν j))) := by
      rw [← integral_const_mul]
      have hLHS_eq : (∫ ω, (N : ℝ) * gaussD M.volMeasure M.basePoint M.vol d (X ω) t ∂μ) =
          (∫ ω, (∑ i : Fin N, ∑ j : Fin N, G (X ω i) (X ω j)) ∂μ) -
            (N : ℝ) * gaussB M.volMeasure M.basePoint M.vol d N t := by
        have hrew : (fun ω : Ω => (N : ℝ) * gaussD M.volMeasure M.basePoint M.vol d (X ω) t) =
            fun ω => (∑ i : Fin N, ∑ j : Fin N, G (X ω i) (X ω j)) -
              (N : ℝ) * gaussB M.volMeasure M.basePoint M.vol d N t := by
          ext ω; unfold gaussD gaussH; dsimp [G]; field_simp [hN_pos.ne']; ring
        have hsum_int : Integrable (fun ω : Ω => ∑ i : Fin N, ∑ j : Fin N, G (X ω i) (X ω j)) μ :=
          integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
            (integrable_const (1 : ℝ)).mono'
              (measurable_gaussKer (hX_meas i) (hX_meas j)).aestronglyMeasurable
              (Filter.Eventually.of_forall fun ω => hG_bd _ _)
        rw [hrew, integral_sub hsum_int (integrable_const _), integral_const, probReal_univ, one_smul]
      rw [hLHS_eq]
      -- Split `∑_{i, j : Fin N} G (X ω i) (X ω j)` using `eN`
      have hpair_split : ∀ ω : Ω,
          (∑ i : Fin N, ∑ j : Fin N, G (X ω i) (X ω j)) =
          (∑ q₁ : Fin K, ∑ q₂ : Fin K, ∑ r₁ : Fin (P.L ^ d), ∑ r₂ : Fin (P.L ^ d),
            G (Φ q₁ (P.flatPtsVec (ω.1 q₁) r₁)) (Φ q₂ (P.flatPtsVec (ω.1 q₂) r₂))) +
          2 * (∑ q : Fin K, ∑ j : Fin m_res, ∑ r : Fin (P.L ^ d),
            G (Φ q (P.flatPtsVec (ω.1 q) r)) (ω.2 j)) +
          (∑ j₁ : Fin m_res, ∑ j₂ : Fin m_res, G (ω.2 j₁) (ω.2 j₂)) := by
        intro ω
        have hsum_eN : ∀ f : Fin N → ℝ,
            (∑ i : Fin N, f i) =
            (∑ q : Fin K, ∑ r : Fin (P.L ^ d), f (eN.symm (Sum.inl (q, r)))) +
            (∑ j : Fin m_res, f (eN.symm (Sum.inr j))) := fun f => by
          rw [← Equiv.sum_comp eN.symm, Fintype.sum_sum_type, Fintype.sum_prod_type]
        have hX_inl : ∀ q r, X ω (eN.symm (Sum.inl (q, r))) = Φ q (P.flatPtsVec (ω.1 q) r) := fun q r => by
          dsimp only [X]; rw [eN.apply_symm_apply]
        have hX_inr : ∀ j, X ω (eN.symm (Sum.inr j)) = ω.2 j := fun j => by
          dsimp only [X]; rw [eN.apply_symm_apply]
        rw [hsum_eN]
        simp_rw [hsum_eN, hX_inl, hX_inr, Finset.sum_add_distrib]
        have hsymm_term : (∑ j : Fin m_res, ∑ q : Fin K, ∑ r : Fin (P.L ^ d),
              G (ω.2 j) (Φ q (P.flatPtsVec (ω.1 q) r))) =
            ∑ q : Fin K, ∑ j : Fin m_res, ∑ r : Fin (P.L ^ d),
              G (Φ q (P.flatPtsVec (ω.1 q) r)) (ω.2 j) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun j _ =>
            Finset.sum_congr rfl fun r _ => hG_symm _ _
        have hswap_r : ∀ q₁ q₂ : Fin K,
            (∑ r₁ : Fin (P.L ^ d), ∑ r₂ : Fin (P.L ^ d),
              G (Φ q₁ (P.flatPtsVec (ω.1 q₁) r₁)) (Φ q₂ (P.flatPtsVec (ω.1 q₂) r₂))) =
            ∑ r₁ : Fin (P.L ^ d), ∑ r₂ : Fin (P.L ^ d),
              G (Φ q₁ (P.flatPtsVec (ω.1 q₁) r₁)) (Φ q₂ (P.flatPtsVec (ω.1 q₂) r₂)) := fun _ _ => rfl
        have hQ_swap : (∑ q₁ : Fin K, ∑ r₁ : Fin (P.L ^ d), ∑ q₂ : Fin K, ∑ r₂ : Fin (P.L ^ d),
              G (Φ q₁ (P.flatPtsVec (ω.1 q₁) r₁)) (Φ q₂ (P.flatPtsVec (ω.1 q₂) r₂))) =
            ∑ q₁ : Fin K, ∑ q₂ : Fin K, ∑ r₁ : Fin (P.L ^ d), ∑ r₂ : Fin (P.L ^ d),
              G (Φ q₁ (P.flatPtsVec (ω.1 q₁) r₁)) (Φ q₂ (P.flatPtsVec (ω.1 q₂) r₂)) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        have hQS_swap : (∑ q : Fin K, ∑ r : Fin (P.L ^ d), ∑ j : Fin m_res,
              G (Φ q (P.flatPtsVec (ω.1 q) r)) (ω.2 j)) =
            ∑ q : Fin K, ∑ j : Fin m_res, ∑ r : Fin (P.L ^ d),
              G (Φ q (P.flatPtsVec (ω.1 q) r)) (ω.2 j) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        rw [hQ_swap, hQS_swap, hsymm_term]; ring
      -- Helper integrability of single terms on `Ω`
      have hint_QQ : ∀ q₁ q₂ : Fin K, Integrable (fun ω : Ω =>
          ∑ r₁ : Fin (P.L ^ d), ∑ r₂ : Fin (P.L ^ d),
            G (Φ q₁ (P.flatPtsVec (ω.1 q₁) r₁)) (Φ q₂ (P.flatPtsVec (ω.1 q₂) r₂))) μ := fun q₁ q₂ =>
        integrable_finsetSum _ fun r₁ _ => integrable_finsetSum _ fun r₂ _ =>
          (integrable_const (1 : ℝ)).mono'
            (measurable_gaussKer
              ((hΦ_props q₁).1.comp ((P.measurable_flatPtsVec r₁).comp ((measurable_pi_apply q₁).comp measurable_fst)))
              ((hΦ_props q₂).1.comp ((P.measurable_flatPtsVec r₂).comp ((measurable_pi_apply q₂).comp measurable_fst)))).aestronglyMeasurable
            (Filter.Eventually.of_forall fun _ => hG_bd _ _)
      have hint_QS : ∀ (q : Fin K) (j : Fin m_res), Integrable (fun ω : Ω =>
          ∑ r : Fin (P.L ^ d), G (Φ q (P.flatPtsVec (ω.1 q) r)) (ω.2 j)) μ := fun q j =>
        integrable_finsetSum _ fun r _ =>
          (integrable_const (1 : ℝ)).mono'
            (measurable_gaussKer
              ((hΦ_props q).1.comp ((P.measurable_flatPtsVec r).comp ((measurable_pi_apply q).comp measurable_fst)))
              ((measurable_pi_apply j).comp measurable_snd)).aestronglyMeasurable
            (Filter.Eventually.of_forall fun _ => hG_bd _ _)
      have hint_SS : ∀ j₁ j₂ : Fin m_res, Integrable (fun ω : Ω => G (ω.2 j₁) (ω.2 j₂)) μ := fun j₁ j₂ =>
        (integrable_const (1 : ℝ)).mono'
          (measurable_gaussKer
            ((measurable_pi_apply j₁).comp measurable_snd)
            ((measurable_pi_apply j₂).comp measurable_snd)).aestronglyMeasurable
          (Filter.Eventually.of_forall fun _ => hG_bd _ _)
      -- Evaluate each expectation by independence + unbiasedness!
      -- (1) Off-diagonal QQ (`q₁ ≠ q₂`):
      have hExp_QQ_ne : ∀ q₁ q₂ : Fin K, q₁ ≠ q₂ →
          (∫ ω : Ω, (∑ r₁ : Fin (P.L ^ d), ∑ r₂ : Fin (P.L ^ d),
            G (Φ q₁ (P.flatPtsVec (ω.1 q₁) r₁)) (Φ q₂ (P.flatPtsVec (ω.1 q₂) r₂))) ∂μ) =
          ∫ x : Fin d → ℝ in boxL, intQ q₂ (Φ q₁ x) := by
        intro q₁ q₂ hne
        let proj : Ω → P.Omega × P.Omega := fun ω => (ω.1 q₁, ω.1 q₂)
        have hproj_meas : Measurable proj :=
          ((measurable_pi_apply q₁).comp measurable_fst).prodMk ((measurable_pi_apply q₂).comp measurable_fst)
        have hmap_proj : Measure.map proj μ = P.muFlat.prod P.muFlat := by
          symm
          refine Measure.prod_eq fun s₁ s₂ hs₁ hs₂ => ?_
          rw [Measure.map_apply hproj_meas (hs₁.prod hs₂)]
          have hpre : proj ⁻¹' (s₁ ×ˢ s₂) =
              (Set.univ.pi fun q : Fin K => if q = q₁ then s₁ else if q = q₂ then s₂ else Set.univ) ×ˢ Set.univ := by
            ext ⟨ω1, ω2⟩
            constructor
            · rintro ⟨h1, h2⟩
              dsimp only [proj] at h1 h2
              refine ⟨fun q _ => ?_, Set.mem_univ _⟩
              by_cases hq1 : q = q₁
              · subst hq1; simpa using h1
              · by_cases hq2 : q = q₂
                · subst hq2; simp [hq1, h2]
                · simp [hq1, hq2]
            · rintro ⟨h, _⟩
              refine ⟨by simpa using h q₁ (Set.mem_univ _), ?_⟩
              have h2 := h q₂ (Set.mem_univ _); simpa [hne.symm] using h2
          rw [hpre, Measure.prod_prod, measure_univ, mul_one, Measure.pi_pi,
            ← Finset.mul_prod_erase _ _ (Finset.mem_univ q₁)]
          have hq2_mem : q₂ ∈ Finset.univ.erase q₁ := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ q₂⟩
          rw [← Finset.mul_prod_erase _ _ hq2_mem]
          simp only [↓reduceIte, hne.symm]
          have hrest : ∏ q ∈ (Finset.univ.erase q₁).erase q₂,
              P.muFlat (if q = q₁ then s₁ else if q = q₂ then s₂ else Set.univ) = 1 := by
            refine Finset.prod_eq_one fun q hq => ?_
            have h2 : q ≠ q₂ := (Finset.mem_erase.mp hq).1
            have h1 : q ≠ q₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hq).2).1
            simp [h1, h2]
          rw [hrest, mul_one]
        let F : P.Omega × P.Omega → ℝ := fun p =>
          ∑ r₁ : Fin (P.L ^ d), ∑ r₂ : Fin (P.L ^ d),
            G (Φ q₁ (P.flatPtsVec p.1 r₁)) (Φ q₂ (P.flatPtsVec p.2 r₂))
        have hF_int : Integrable F (P.muFlat.prod P.muFlat) :=
          integrable_finsetSum _ fun r₁ _ => integrable_finsetSum _ fun r₂ _ =>
            (integrable_const (1 : ℝ)).mono'
              (measurable_gaussKer
                ((hΦ_props q₁).1.comp ((P.measurable_flatPtsVec r₁).comp measurable_fst))
                ((hΦ_props q₂).1.comp ((P.measurable_flatPtsVec r₂).comp measurable_snd))).aestronglyMeasurable
              (Filter.Eventually.of_forall fun _ => hG_bd _ _)
        have hcomp : (∫ ω : Ω, F (proj ω) ∂μ) = ∫ p, F p ∂(P.muFlat.prod P.muFlat) := by
          rw [← hmap_proj, integral_map hproj_meas.aemeasurable (by rw [hmap_proj]; exact hF_int.aestronglyMeasurable)]
        change (∫ ω : Ω, F (proj ω) ∂μ) = _
        rw [hcomp, integral_prod _ hF_int]
        have hinner : ∀ ω₁ : P.Omega,
            (∫ ω₂, F (ω₁, ω₂) ∂P.muFlat) = ∑ r₁ : Fin (P.L ^ d), intQ q₂ (Φ q₁ (P.flatPtsVec ω₁ r₁)) := by
          intro ω₁
          dsimp only [F]
          have hint_r : ∀ r₁ : Fin (P.L ^ d), Integrable (fun ω₂ : P.Omega =>
              ∑ r₂ : Fin (P.L ^ d), G (Φ q₁ (P.flatPtsVec ω₁ r₁)) (Φ q₂ (P.flatPtsVec ω₂ r₂))) P.muFlat := fun r₁ =>
            integrable_finsetSum _ fun r₂ _ =>
              (integrable_const (1 : ℝ)).mono'
                (measurable_gaussKer measurable_const ((hΦ_props q₂).1.comp (P.measurable_flatPtsVec r₂))).aestronglyMeasurable
                (Filter.Eventually.of_forall fun _ => hG_bd _ _)
          rw [integral_finsetSum _ fun r₁ _ => hint_r r₁]
          refine Finset.sum_congr rfl fun r₁ _ => ?_
          exact hQ_unbiased q₂ (G (Φ q₁ (P.flatPtsVec ω₁ r₁)))
            (hG_cont_right _) (fun y => hG_bd _ y)
        simp_rw [hinner]
        have hI_Q_cont : Continuous (intQ q₂) := by
          have : IsFiniteMeasure (volume.restrict boxL) :=
            ⟨by rw [Measure.restrict_apply_univ, volume_cubeL P.L_pos.le]; exact ENNReal.ofReal_lt_top⟩
          exact continuous_of_dominated
            (fun x => (measurable_gaussKer measurable_const (hΦ_props q₂).1).aestronglyMeasurable)
            (fun x => Filter.Eventually.of_forall fun y => hG_bd x (Φ q₂ y)) (integrable_const 1)
            (Filter.Eventually.of_forall fun y => hG_cont_left _)
        -- Apply unbiasedness to `intQ q₂` (bounded by `L^d`, scale by `(L^d)⁻¹`)
        have hLpow_pos : 0 < (P.L : ℝ) ^ d := pow_pos P.L_pos d
        have hscaled := hQ_unbiased q₁ (fun x => ((P.L : ℝ) ^ d)⁻¹ * intQ q₂ x)
          (continuous_const.mul hI_Q_cont) (fun x => by
            rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hLpow_pos)]
            have : IsFiniteMeasure (volume.restrict boxL) :=
              ⟨by rw [Measure.restrict_apply_univ, volume_cubeL P.L_pos.le]; exact ENNReal.ofReal_lt_top⟩
            have h := norm_integral_le_of_norm_le_const (μ := volume.restrict boxL) (C := (1 : ℝ))
              (Filter.Eventually.of_forall fun y => hG_bd x (Φ q₂ y))
            rw [Measure.real, Measure.restrict_apply_univ, volume_cubeL P.L_pos.le,
              ENNReal.toReal_ofReal (pow_nonneg P.L_pos.le d), one_mul] at h
            calc ((P.L : ℝ) ^ d)⁻¹ * |intQ q₂ x| ≤ ((P.L : ℝ) ^ d)⁻¹ * (P.L : ℝ) ^ d :=
                  mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hLpow_pos.le)
              _ = 1 := inv_mul_cancel₀ hLpow_pos.ne')
        simp_rw [← Finset.mul_sum, integral_const_mul] at hscaled
        exact mul_left_cancel₀ (inv_ne_zero hLpow_pos.ne') hscaled
      -- (2) Cross QS (`q`, `j`):
      have hExp_QS : ∀ (q : Fin K) (j : Fin m_res),
          (∫ ω : Ω, (∑ r : Fin (P.L ^ d), G (Φ q (P.flatPtsVec (ω.1 q) r)) (ω.2 j)) ∂μ) =
          ∫ x : Fin d → ℝ in boxL, intS j (Φ q x) := by
        intro q j
        let proj : Ω → P.Omega × Euc m := fun ω => (ω.1 q, ω.2 j)
        have hproj_meas : Measurable proj :=
          ((measurable_pi_apply q).comp measurable_fst).prodMk ((measurable_pi_apply j).comp measurable_snd)
        have hmap_proj : Measure.map proj μ = P.muFlat.prod (ν j) := by
          symm
          refine Measure.prod_eq fun s₁ s₂ hs₁ hs₂ => ?_
          rw [Measure.map_apply hproj_meas (hs₁.prod hs₂)]
          have hpre : proj ⁻¹' (s₁ ×ˢ s₂) =
              (Set.univ.pi fun q' : Fin K => if q' = q then s₁ else Set.univ) ×ˢ
              (Set.univ.pi fun j' : Fin m_res => if j' = j then s₂ else Set.univ) := by
            ext ⟨ω1, ω2⟩
            constructor
            · rintro ⟨h1, h2⟩
              dsimp only [proj] at h1 h2
              exact ⟨fun q' _ => by by_cases h : q' = q <;> simp [h, h1],
                     fun j' _ => by by_cases h : j' = j <;> simp [h, h2]⟩
            · rintro ⟨h1, h2⟩
              exact ⟨by simpa using h1 q (Set.mem_univ _), by simpa using h2 j (Set.mem_univ _)⟩
          rw [hpre, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi,
            ← Finset.mul_prod_erase _ _ (Finset.mem_univ q),
            ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
          simp only [↓reduceIte]
          have h1 : ∏ q' ∈ Finset.univ.erase q, P.muFlat (if q' = q then s₁ else Set.univ) = 1 :=
            Finset.prod_eq_one fun q' hq' => by simp [(Finset.mem_erase.mp hq').1]
          have h2 : ∏ j' ∈ Finset.univ.erase j, ν j' (if j' = j then s₂ else Set.univ) = 1 :=
            Finset.prod_eq_one fun j' hj' => by simp [(Finset.mem_erase.mp hj').1]
          rw [h1, h2, mul_one, mul_one]
        let F : P.Omega × Euc m → ℝ := fun p => ∑ r : Fin (P.L ^ d), G (Φ q (P.flatPtsVec p.1 r)) p.2
        have hF_int : Integrable F (P.muFlat.prod (ν j)) :=
          integrable_finsetSum _ fun r _ =>
            (integrable_const (1 : ℝ)).mono'
              (measurable_gaussKer ((hΦ_props q).1.comp ((P.measurable_flatPtsVec r).comp measurable_fst)) measurable_snd).aestronglyMeasurable
              (Filter.Eventually.of_forall fun _ => hG_bd _ _)
        have hcomp : (∫ ω : Ω, F (proj ω) ∂μ) = ∫ p, F p ∂(P.muFlat.prod (ν j)) := by
          rw [← hmap_proj, integral_map hproj_meas.aemeasurable (by rw [hmap_proj]; exact hF_int.aestronglyMeasurable)]
        change (∫ ω : Ω, F (proj ω) ∂μ) = _
        rw [hcomp, integral_prod _ hF_int]
        have hinner : ∀ ω_q : P.Omega, (∫ y, F (ω_q, y) ∂(ν j)) =
            ∑ r : Fin (P.L ^ d), intS j (Φ q (P.flatPtsVec ω_q r)) := fun ω_q => by
          dsimp only [F, intS]
          exact integral_finsetSum _ fun r _ =>
            (integrable_const (1 : ℝ)).mono'
              (hG_cont_right _).aestronglyMeasurable
              (Filter.Eventually.of_forall fun _ => hG_bd _ _)
        simp_rw [hinner]
        have hI_S_cont : Continuous (intS j) :=
          continuous_of_dominated
            (fun x => (hG_cont_right _).aestronglyMeasurable)
            (fun x => Filter.Eventually.of_forall fun y => hG_bd x y) (integrable_const 1)
            (Filter.Eventually.of_forall fun y => hG_cont_left _)
        exact hQ_unbiased q (intS j) hI_S_cont (fun x => by
          dsimp [intS]
          have h := norm_integral_le_of_norm_le_const (μ := ν j) (C := (1 : ℝ))
            (Filter.Eventually.of_forall fun y => hG_bd x y)
          rw [probReal_univ, one_mul] at h; exact h)
      -- (3) Off-diagonal SS (`j₁ ≠ j₂`):
      have hExp_SS_ne : ∀ j₁ j₂ : Fin m_res, j₁ ≠ j₂ →
          (∫ ω : Ω, G (ω.2 j₁) (ω.2 j₂) ∂μ) = ∫ x, intS j₂ x ∂(ν j₁) := by
        intro j₁ j₂ hne
        let proj : Ω → Euc m × Euc m := fun ω => (ω.2 j₁, ω.2 j₂)
        have hproj_meas : Measurable proj :=
          ((measurable_pi_apply j₁).comp measurable_snd).prodMk ((measurable_pi_apply j₂).comp measurable_snd)
        have hmap_proj : Measure.map proj μ = (ν j₁).prod (ν j₂) := by
          symm
          refine Measure.prod_eq fun s₁ s₂ hs₁ hs₂ => ?_
          rw [Measure.map_apply hproj_meas (hs₁.prod hs₂)]
          have hpre : proj ⁻¹' (s₁ ×ˢ s₂) =
              Set.univ ×ˢ (Set.univ.pi fun j : Fin m_res => if j = j₁ then s₁ else if j = j₂ then s₂ else Set.univ) := by
            ext ⟨ω1, ω2⟩
            constructor
            · rintro ⟨h1, h2⟩
              dsimp only [proj] at h1 h2
              refine ⟨Set.mem_univ _, fun j _ => ?_⟩
              by_cases hj1 : j = j₁
              · subst hj1; simpa using h1
              · by_cases hj2 : j = j₂
                · subst hj2; simp [hj1, h2]
                · simp [hj1, hj2]
            · rintro ⟨_, h⟩
              refine ⟨by simpa using h j₁ (Set.mem_univ _), ?_⟩
              have h2 := h j₂ (Set.mem_univ _); simpa [hne.symm] using h2
          rw [hpre, Measure.prod_prod, measure_univ, one_mul, Measure.pi_pi,
            ← Finset.mul_prod_erase _ _ (Finset.mem_univ j₁)]
          have hj2_mem : j₂ ∈ Finset.univ.erase j₁ := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ j₂⟩
          rw [← Finset.mul_prod_erase _ _ hj2_mem]
          simp only [↓reduceIte, hne.symm]
          have hrest : ∏ j ∈ (Finset.univ.erase j₁).erase j₂,
              ν j (if j = j₁ then s₁ else if j = j₂ then s₂ else Set.univ) = 1 :=
            Finset.prod_eq_one fun j hj => by
              have h2 : j ≠ j₂ := (Finset.mem_erase.mp hj).1
              have h1 : j ≠ j₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
              simp [h1, h2]
          rw [hrest, mul_one]
        have hF_int : Integrable (Function.uncurry G) ((ν j₁).prod (ν j₂)) :=
          (integrable_const (1 : ℝ)).mono' hG_cont.aestronglyMeasurable
            (Filter.Eventually.of_forall fun p => hG_bd _ _)
        have hcomp : (∫ ω : Ω, G (ω.2 j₁) (ω.2 j₂) ∂μ) = ∫ p, Function.uncurry G p ∂((ν j₁).prod (ν j₂)) := by
          calc (∫ ω : Ω, G (ω.2 j₁) (ω.2 j₂) ∂μ)
              = ∫ p, Function.uncurry G p ∂(Measure.map proj μ) :=
                (integral_map hproj_meas.aemeasurable (by rw [hmap_proj]; exact hF_int.aestronglyMeasurable)).symm
            _ = ∫ p, Function.uncurry G p ∂((ν j₁).prod (ν j₂)) := by rw [hmap_proj]
        rw [hcomp, integral_prod _ hF_int]; rfl
      -- (4) Diagonal SS (`j₁ = j₂`): `G (ω.2 j) (ω.2 j) = 1`
      have hExp_SS_eq : ∀ j : Fin m_res, (∫ ω : Ω, G (ω.2 j) (ω.2 j) ∂μ) = 1 := fun j => by
        have h1 : (fun ω : Ω => G (ω.2 j) (ω.2 j)) = fun _ => (1 : ℝ) := by
          ext ω; simp [G]
        rw [h1, integral_const, probReal_univ, one_smul]
      -- (5) Diagonal QQ (`q₁ = q₂`): equals `∫ curvedCubeEnergy + ∫ x in boxL, intQ q (Φ q x)`!
      have hExp_QQ_eq : ∀ q : Fin K,
          (∫ ω : Ω, (∑ r₁ : Fin (P.L ^ d), ∑ r₂ : Fin (P.L ^ d),
            G (Φ q (P.flatPtsVec (ω.1 q) r₁)) (Φ q (P.flatPtsVec (ω.1 q) r₂))) ∂μ) -
          (∫ x : Fin d → ℝ in boxL, intQ q (Φ q x)) =
          ∫ ω_q, P.curvedCubeEnergy (fun x => R • Φ q x) (P.flatPts ω_q) t ∂P.muFlat := by
        intro q
        have hmp : MeasurePreserving (fun ω : Ω => ω.1 q) μ P.muFlat :=
          (MeasureTheory.measurePreserving_eval (fun _ : Fin K => P.muFlat) q).comp
            (MeasureTheory.measurePreserving_fst (μ := μQ) (ν := μS))
        have hpair_eq : (∫ ω : Ω, (∑ r₁ : Fin (P.L ^ d), ∑ r₂ : Fin (P.L ^ d),
              G (Φ q (P.flatPtsVec (ω.1 q) r₁)) (Φ q (P.flatPtsVec (ω.1 q) r₂))) ∂μ) =
            ∫ ω_q, (∑ p₁ ∈ P.flatPts ω_q, ∑ p₂ ∈ P.flatPts ω_q, G (Φ q p₁) (Φ q p₂)) ∂P.muFlat := by
          have h1 : (∫ ω : Ω, (∑ r₁ : Fin (P.L ^ d), ∑ r₂ : Fin (P.L ^ d),
                G (Φ q (P.flatPtsVec (ω.1 q) r₁)) (Φ q (P.flatPtsVec (ω.1 q) r₂))) ∂μ) =
              ∫ ω_q, (∑ r₁ : Fin (P.L ^ d), ∑ r₂ : Fin (P.L ^ d),
                G (Φ q (P.flatPtsVec ω_q r₁)) (Φ q (P.flatPtsVec ω_q r₂))) ∂P.muFlat := by
            rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable ?_]
            exact (integrable_finsetSum _ fun r₁ _ => integrable_finsetSum _ fun r₂ _ =>
              (integrable_const (1 : ℝ)).mono'
                (measurable_gaussKer
                  ((hΦ_props q).1.comp (P.measurable_flatPtsVec r₁))
                  ((hΦ_props q).1.comp (P.measurable_flatPtsVec r₂))).aestronglyMeasurable
                (Filter.Eventually.of_forall fun _ => hG_bd _ _)).aestronglyMeasurable
          rw [h1]
          refine integral_congr_ae ?_
          filter_upwards [P.flatPtsVec_ae_bijective] with ω_q ⟨hinj, himg, _⟩
          rw [← himg, Finset.sum_image (fun r₁ _ r₂ _ h => hinj h)]
          refine Finset.sum_congr rfl fun r₁ _ => ?_
          rw [Finset.sum_image (fun r₁ _ r₂ _ h => hinj h)]
        rw [hpair_eq]
        -- Expand `curvedCubeEnergy` and use unbiasedness of `intQ q`
        have : IsFiniteMeasure (volume.restrict boxL) :=
          ⟨by rw [Measure.restrict_apply_univ, volume_cubeL P.L_pos.le]; exact ENNReal.ofReal_lt_top⟩
        have hI_Q_cont : Continuous (intQ q) :=
          continuous_of_dominated
            (fun x => (measurable_gaussKer measurable_const (hΦ_props q).1).aestronglyMeasurable)
            (fun x => Filter.Eventually.of_forall fun y => hG_bd x (Φ q y)) (integrable_const 1)
            (Filter.Eventually.of_forall fun y => hG_cont_left _)
        have hI_Q_bd : ∀ x : Fin d → ℝ, ‖intQ q (Φ q x)‖ ≤ (P.L : ℝ) ^ d := fun x => by
          dsimp [intQ]
          have h := norm_integral_le_of_norm_le_const (μ := volume.restrict boxL) (C := (1 : ℝ))
            (Filter.Eventually.of_forall fun y => hG_bd (Φ q x) (Φ q y))
          simpa [boxL, Measure.real, Measure.restrict_apply_univ, volume_cubeL P.L_pos.le,
            ENNReal.toReal_ofReal (pow_nonneg P.L_pos.le d)] using h
        have hI_Q_int_box : IntegrableOn (fun x => intQ q (Φ q x)) boxL :=
          (integrable_const ((P.L : ℝ) ^ d)).mono'
            (hI_Q_cont.measurable.comp (hΦ_props q).1).aestronglyMeasurable
            (Filter.Eventually.of_forall hI_Q_bd)
        have hce_eq : ∀ ω_q : P.Omega,
            P.curvedCubeEnergy (fun x => R • Φ q x) (P.flatPts ω_q) t =
            (∑ p₁ ∈ P.flatPts ω_q, ∑ p₂ ∈ P.flatPts ω_q, G (Φ q p₁) (Φ q p₂)) -
              2 * (∑ p ∈ P.flatPts ω_q, intQ q (Φ q p)) +
              (∫ x : Fin d → ℝ in boxL, intQ q (Φ q x)) := by
          intro ω_q
          unfold FlatCubeParams.curvedCubeEnergy
          have hnorm_eq : ∀ x y : Fin d → ℝ,
              Real.exp (-Real.pi * t * ‖R • Φ q x - R • Φ q y‖ ^ 2) = G (Φ q x) (Φ q y) := fun x y => by
            dsimp [G]; rw [← smul_sub, norm_smul, Real.norm_of_nonneg hR_pos.le]
          simp_rw [hnorm_eq]
          change (∑ p ∈ P.flatPts ω_q, ((∑ p' ∈ P.flatPts ω_q, G (Φ q p) (Φ q p')) - intQ q (Φ q p))) -
            (∫ x in boxL, ((∑ p' ∈ P.flatPts ω_q, G (Φ q x) (Φ q p')) - intQ q (Φ q x))) = _
          rw [Finset.sum_sub_distrib, integral_sub
            (integrable_finsetSum _ fun p' _ => (integrable_const (1 : ℝ)).mono'
              (measurable_gaussKer (hΦ_props q).1 measurable_const).aestronglyMeasurable
              (Filter.Eventually.of_forall fun _ => hG_bd _ _)) hI_Q_int_box,
            integral_finsetSum _ fun p' _ => (integrable_const (1 : ℝ)).mono'
              (measurable_gaussKer (hΦ_props q).1 measurable_const).aestronglyMeasurable
              (Filter.Eventually.of_forall fun _ => hG_bd _ _)]
          have hsymm_row : ∀ p' ∈ P.flatPts ω_q,
              (∫ x in boxL, G (Φ q x) (Φ q p')) = intQ q (Φ q p') := fun p' _ =>
            setIntegral_congr_fun (measurableSet_axisBox _ _) fun x _ => hG_symm (Φ q x) (Φ q p')
          rw [Finset.sum_congr rfl hsymm_row]; ring
        have hpair_int : Integrable (fun ω_q => ∑ p₁ ∈ P.flatPts ω_q, ∑ p₂ ∈ P.flatPts ω_q,
            G (Φ q p₁) (Φ q p₂)) P.muFlat := by
          have h1 := P.flatPts_pair_sum_integrable (fun x y => G (Φ q x) (Φ q y)) 1
            (measurable_gaussKer ((hΦ_props q).1.comp measurable_fst) ((hΦ_props q).1.comp measurable_snd))
            (fun x y => hG_symm _ _) (fun x y => hG_bd _ _)
          have hdiag_int : Integrable (fun ω_q => ((P.flatPts ω_q).card : ℝ)) P.muFlat :=
            (integrable_const ((P.L : ℝ) ^ d)).congr (P.flatPts_ae_good.mono fun ω_q h => by simp [h.2.2.2.2])
          have hrew : (fun ω_q : P.Omega => ∑ p₁ ∈ P.flatPts ω_q, ∑ p₂ ∈ P.flatPts ω_q, G (Φ q p₁) (Φ q p₂)) =
              fun ω_q => ((P.flatPts ω_q).card : ℝ) +
                ∑ p₁ ∈ P.flatPts ω_q, ∑ p₂ ∈ P.flatPts ω_q, if p₁ = p₂ then 0 else G (Φ q p₁) (Φ q p₂) := by
            ext ω_q
            have h2 : ∀ p₁ ∈ P.flatPts ω_q,
                (∑ p₂ ∈ P.flatPts ω_q, G (Φ q p₁) (Φ q p₂)) =
                1 + ∑ p₂ ∈ P.flatPts ω_q, if p₁ = p₂ then 0 else G (Φ q p₁) (Φ q p₂) := fun p₁ hp₁ => by
              rw [← Finset.add_sum_erase _ _ hp₁]
              have hdiag : G (Φ q p₁) (Φ q p₁) = 1 := by simp [G]
              rw [hdiag]; congr 1
              rw [← Finset.add_sum_erase _ _ hp₁]; simp only [↓reduceIte, zero_add]
              exact Finset.sum_congr rfl fun p₂ hp₂ => by
                have hne : p₁ ≠ p₂ := (Finset.mem_erase.mp hp₂).1.symm; simp [hne]
            rw [Finset.sum_congr rfl h2, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
          rw [hrew]; exact hdiag_int.add h1
        have hrow_int : Integrable (fun ω_q => ∑ p ∈ P.flatPts ω_q, intQ q (Φ q p)) P.muFlat :=
          P.flatPts_sum_integrable (fun x => intQ q (Φ q x)) ((P.L : ℝ) ^ d)
            (hI_Q_cont.measurable.comp (hΦ_props q).1) hI_Q_bd
        have hrow_unb : (∫ ω_q, (∑ p ∈ P.flatPts ω_q, intQ q (Φ q p)) ∂P.muFlat) =
            ∫ x : Fin d → ℝ in boxL, intQ q (Φ q x) :=
          P.flatPts_unbiased_sum (fun x => intQ q (Φ q x)) hI_Q_int_box
        have hsub_int : Integrable (fun ω_q =>
            (∑ p₁ ∈ P.flatPts ω_q, ∑ p₂ ∈ P.flatPts ω_q, G (Φ q p₁) (Φ q p₂)) -
              2 * ∑ p ∈ P.flatPts ω_q, intQ q (Φ q p)) P.muFlat :=
          hpair_int.sub (hrow_int.const_mul 2)
        simp_rw [hce_eq]
        rw [integral_add hsub_int (integrable_const _),
          integral_sub hpair_int (hrow_int.const_mul 2), integral_const_mul,
          integral_const, probReal_univ, one_smul, hrow_unb]
        ring
      -- Put everything together!
      have hQQ_all : Integrable (fun ω : Ω =>
          ∑ q₁ : Fin K, ∑ q₂ : Fin K, ∑ r₁ : Fin (P.L ^ d), ∑ r₂ : Fin (P.L ^ d),
            G (Φ q₁ (P.flatPtsVec (ω.1 q₁) r₁)) (Φ q₂ (P.flatPtsVec (ω.1 q₂) r₂))) μ :=
        integrable_finsetSum _ fun q₁ _ => integrable_finsetSum _ fun q₂ _ => hint_QQ q₁ q₂
      have hQS_all : Integrable (fun ω : Ω =>
          2 * ∑ q : Fin K, ∑ j : Fin m_res, ∑ r : Fin (P.L ^ d),
            G (Φ q (P.flatPtsVec (ω.1 q) r)) (ω.2 j)) μ :=
        (integrable_finsetSum _ fun q _ => integrable_finsetSum _ fun j _ => hint_QS q j).const_mul 2
      have hQQQS_all : Integrable (fun ω : Ω =>
          (∑ q₁ : Fin K, ∑ q₂ : Fin K, ∑ r₁ : Fin (P.L ^ d), ∑ r₂ : Fin (P.L ^ d),
            G (Φ q₁ (P.flatPtsVec (ω.1 q₁) r₁)) (Φ q₂ (P.flatPtsVec (ω.1 q₂) r₂))) +
          2 * ∑ q : Fin K, ∑ j : Fin m_res, ∑ r : Fin (P.L ^ d),
            G (Φ q (P.flatPtsVec (ω.1 q) r)) (ω.2 j)) μ := hQQ_all.add hQS_all
      have hSS_all : Integrable (fun ω : Ω =>
          ∑ j₁ : Fin m_res, ∑ j₂ : Fin m_res, G (ω.2 j₁) (ω.2 j₂)) μ :=
        integrable_finsetSum _ fun j₁ _ => integrable_finsetSum _ fun j₂ _ => hint_SS j₁ j₂
      simp_rw [hpair_split]
      rw [integral_add hQQQS_all hSS_all, integral_add hQQ_all hQS_all, integral_const_mul,
        integral_finsetSum _ fun q₁ _ => integrable_finsetSum _ fun q₂ _ => hint_QQ q₁ q₂,
        integral_finsetSum _ fun q _ => integrable_finsetSum _ fun j _ => hint_QS q j,
        integral_finsetSum _ fun j₁ _ => integrable_finsetSum _ fun j₂ _ => hint_SS j₁ j₂]
      simp_rw [integral_finsetSum _ fun q₂ _ => hint_QQ _ q₂,
        integral_finsetSum _ fun j _ => hint_QS _ j,
        integral_finsetSum _ fun j₂ _ => hint_SS _ j₂, hExp_QS, hB_decomp]
      -- Cancel the `2 * QS` terms, and split `QQ` and `SS` into diagonal + off-diagonal!
      have hQQ_diff : (∑ q₁ : Fin K, ∑ q₂ : Fin K,
            ∫ ω : Ω, (∑ r₁ : Fin (P.L ^ d), ∑ r₂ : Fin (P.L ^ d),
              G (Φ q₁ (P.flatPtsVec (ω.1 q₁) r₁)) (Φ q₂ (P.flatPtsVec (ω.1 q₂) r₂))) ∂μ) -
          (∑ q₁ : Fin K, ∑ q₂ : Fin K, ∫ x : Fin d → ℝ in boxL, intQ q₂ (Φ q₁ x)) =
          ∑ q : Fin K, ∫ ω_q, P.curvedCubeEnergy (fun x => R • Φ q x) (P.flatPts ω_q) t ∂P.muFlat := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun q₁ _ => ?_
        rw [← Finset.sum_sub_distrib, ← Finset.add_sum_erase _ _ (Finset.mem_univ q₁)]
        have hoff : ∑ q₂ ∈ Finset.univ.erase q₁,
            ((∫ ω : Ω, (∑ r₁ : Fin (P.L ^ d), ∑ r₂ : Fin (P.L ^ d),
              G (Φ q₁ (P.flatPtsVec (ω.1 q₁) r₁)) (Φ q₂ (P.flatPtsVec (ω.1 q₂) r₂))) ∂μ) -
             ∫ x : Fin d → ℝ in boxL, intQ q₂ (Φ q₁ x)) = 0 :=
          Finset.sum_eq_zero fun q₂ hq₂ => by
            rw [hExp_QQ_ne q₁ q₂ (Finset.mem_erase.mp hq₂).1.symm, sub_self]
        rw [hoff, add_zero, hExp_QQ_eq q₁]
      have hSS_diff : (∑ j₁ : Fin m_res, ∑ j₂ : Fin m_res, ∫ ω : Ω, G (ω.2 j₁) (ω.2 j₂) ∂μ) -
          (∑ j₁ : Fin m_res, ∑ j₂ : Fin m_res, ∫ x, intS j₂ x ∂(ν j₁)) =
          ∑ j : Fin m_res, (1 - ∫ x, intS j x ∂(ν j)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j₁ _ => ?_
        rw [← Finset.sum_sub_distrib, ← Finset.add_sum_erase _ _ (Finset.mem_univ j₁)]
        have hoff : ∑ j₂ ∈ Finset.univ.erase j₁,
            ((∫ ω : Ω, G (ω.2 j₁) (ω.2 j₂) ∂μ) - ∫ x, intS j₂ x ∂(ν j₁)) = 0 :=
          Finset.sum_eq_zero fun j₂ hj₂ => by
            rw [hExp_SS_ne j₁ j₂ (Finset.mem_erase.mp hj₂).1.symm, sub_self]
        rw [hoff, add_zero, hExp_SS_eq j₁]
      linarith
    -- Now apply `curvedCubeEnergy_unbiased_bounds` to each `q : Fin K` and `residual_cell_discrepancy_bounds` to each `j : Fin m_res`!
    have hLpow_pos : 0 < (P.L : ℝ) ^ d := pow_pos P.L_pos d
    have hQ_bds : ∀ q : Fin K,
        0 ≤ ∫ ω_q, P.curvedCubeEnergy (fun x => R • Φ q x) (P.flatPts ω_q) t ∂P.muFlat ∧
        (∫ ω_q, P.curvedCubeEnergy (fun x => R • Φ q x) (P.flatPts ω_q) t ∂P.muFlat) ≤
          (P.L : ℝ) ^ d * (16 * Real.pi * (d : ℝ) * (P.L : ℝ) ^ (d + 2) * t) ∧
        (∫ ω_q, P.curvedCubeEnergy (fun x => R • Φ q x) (P.flatPts ω_q) t ∂P.muFlat) ≤
          (P.L : ℝ) ^ d * (1 + P.S_flat (t * (1 + ε)⁻¹ ^ 2) - P.I_flat (t * (1 + ε) ^ 2)) := by
      intro q
      have h := P.curvedCubeEnergy_unbiased_bounds (fun x => R • Φ q x)
        ((measurable_const_smul R).comp (hΦ_props q).1) ε hε0 hε1 (hΦ_props q).2.2.2.2 t ht
      have hmul_eq : (P.L : ℝ) ^ d * ((1 / (P.L : ℝ) ^ d) *
          ∫ ω_q, P.curvedCubeEnergy (fun x => R • Φ q x) (P.flatPts ω_q) t ∂P.muFlat) =
          ∫ ω_q, P.curvedCubeEnergy (fun x => R • Φ q x) (P.flatPts ω_q) t ∂P.muFlat := by
        field_simp [hLpow_pos.ne']
      refine ⟨?_, ?_, ?_⟩
      · have h0 := mul_nonneg hLpow_pos.le h.1; linarith
      · have h1 := mul_le_mul_of_nonneg_left h.2.1 hLpow_pos.le; linarith
      · have h1 := mul_le_mul_of_nonneg_left h.2.2 hLpow_pos.le; linarith
    have hS_bds : ∀ j : Fin m_res,
        0 ≤ 1 - ∫ x, intS j x ∂(ν j) ∧
        1 - ∫ x, intS j x ∂(ν j) ≤ min 1 (Real.pi * t * (R * diam j) ^ 2) := fun j =>
      residual_cell_discrepancy_bounds (ν j) (hS_ae_each j) (hdiam_nn j) (hdiam_bd j) hR_pos ht
    have hExp_div : (∫ ω, gaussD M.volMeasure M.basePoint M.vol d (X ω) t ∂μ) =
        (1 / (N : ℝ)) * ((∑ q : Fin K, ∫ ω_q, P.curvedCubeEnergy (fun x => R • Φ q x) (P.flatPts ω_q) t ∂P.muFlat) +
          (∑ j : Fin m_res, (1 - ∫ x, intS j x ∂(ν j)))) := by
      rw [← hExp_D]; field_simp [hN_pos.ne']
    refine ⟨hD_int, ?_, ?_, ?_⟩
    · rw [hExp_div]
      exact mul_nonneg (by positivity) (add_nonneg
        (Finset.sum_nonneg fun q _ => (hQ_bds q).1)
        (Finset.sum_nonneg fun j _ => (hS_bds j).1))
    · rw [hExp_div, mul_add]
      have h1 : (1 / (N : ℝ)) * (∑ q : Fin K, ∫ ω_q, P.curvedCubeEnergy (fun x => R • Φ q x) (P.flatPts ω_q) t ∂P.muFlat) ≤
          (((K * P.L ^ d : ℕ) : ℝ) / (N : ℝ)) * (1 + P.S_flat (t * (1 + ε)⁻¹ ^ 2) - P.I_flat (t * (1 + ε) ^ 2)) := by
        calc _ ≤ (1 / (N : ℝ)) * ∑ _q : Fin K,
              (P.L : ℝ) ^ d * (1 + P.S_flat (t * (1 + ε)⁻¹ ^ 2) - P.I_flat (t * (1 + ε) ^ 2)) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun q _ => (hQ_bds q).2.2) (by positivity)
          _ = _ := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              push_cast; ring
      have h2 : (1 / (N : ℝ)) * (∑ j : Fin m_res, (1 - ∫ x, intS j x ∂(ν j))) ≤
          (1 / (N : ℝ)) * ∑ j : Fin m_res, min 1 (Real.pi * t * (R * diam j) ^ 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => (hS_bds j).2) (by positivity)
      linarith
    · rw [hExp_div, mul_add]
      have h1 : (1 / (N : ℝ)) * (∑ q : Fin K, ∫ ω_q, P.curvedCubeEnergy (fun x => R • Φ q x) (P.flatPts ω_q) t ∂P.muFlat) ≤
          (((K * P.L ^ d : ℕ) : ℝ) / (N : ℝ)) * (16 * Real.pi * (d : ℝ) * (P.L : ℝ) ^ (d + 2) * t) := by
        calc _ ≤ (1 / (N : ℝ)) * ∑ _q : Fin K,
              (P.L : ℝ) ^ d * (16 * Real.pi * (d : ℝ) * (P.L : ℝ) ^ (d + 2) * t) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun q _ => (hQ_bds q).2.1) (by positivity)
          _ = _ := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              push_cast; ring
      have h2 : (1 / (N : ℝ)) * (∑ j : Fin m_res, (1 - ∫ x, intS j x ∂(ν j))) ≤
          (1 / (N : ℝ)) * ∑ j : Fin m_res, min 1 (Real.pi * t * (R * diam j) ^ 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => (hS_bds j).2) (by positivity)
      linarith

end SphericalCrystallization
