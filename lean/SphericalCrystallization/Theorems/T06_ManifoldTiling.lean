-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SphericalCrystallization.Core.Basic
public import SphericalCrystallization.Theorems.T02_MellinEpstein
public import SphericalCrystallization.Theorems.T06_RandomCube

/-! # Cutting `M` into images of cubes and into small cells -/

@[expose] public section

namespace SphericalCrystallization

open scoped BigOperators Topology ENNReal Matrix Classical
open MeasureTheory Filter

/-! ### Exact-mass slicing of measurable subsets of `M.carrier` -/

/-- A function that is `ContinuousOn` a closed set `s` has measurable `s.indicator f`. -/
lemma measurable_indicator_of_continuousOn_isClosed {α β : Type*}
    [TopologicalSpace α] [MeasurableSpace α] [BorelSpace α]
    [TopologicalSpace β] [MeasurableSpace β] [BorelSpace β] [Zero β]
    {s : Set α} (hs : IsClosed s) {f : α → β} (hf : ContinuousOn f s) :
    Measurable (s.indicator f) := by
  refine measurable_of_isOpen fun U hU => ?_
  have h1 : ∃ V : Set α, IsOpen V ∧ s ∩ f ⁻¹' U = s ∩ V := by
    have hcont := continuousOn_iff_continuous_domRestrict.mp hf
    have hopen : IsOpen ((s.domRestrict f) ⁻¹' U) := hU.preimage hcont
    rw [isOpen_induced_iff] at hopen
    rcases hopen with ⟨V, hV, hVeq⟩
    refine ⟨V, hV, ?_⟩
    ext x
    constructor
    · rintro ⟨hxs, hxf⟩
      have hx' : (⟨x, hxs⟩ : s) ∈ (s.domRestrict f) ⁻¹' U := hxf
      rw [← hVeq] at hx'
      exact ⟨hxs, hx'⟩
    · rintro ⟨hxs, hxV⟩
      have hx' : (⟨x, hxs⟩ : s) ∈ Subtype.val ⁻¹' V := hxV
      rw [hVeq] at hx'
      exact ⟨hxs, hx'⟩
  rcases h1 with ⟨V, hV, hVeq⟩
  have hpre : (s.indicator f) ⁻¹' U = (s ∩ V) ∪ (sᶜ ∩ (if (0 : β) ∈ U then Set.univ else ∅)) := by
    ext x
    by_cases hx : x ∈ s
    · simp only [Set.mem_preimage, Set.indicator_of_mem hx, Set.mem_union, Set.mem_inter_iff,
        Set.mem_compl_iff, hx, not_true_eq_false, false_and, or_false]
      have hiff : x ∈ s ∩ f ⁻¹' U ↔ x ∈ s ∩ V := by rw [hVeq]
      simpa [hx] using hiff
    · by_cases h0 : (0 : β) ∈ U
      · simp [hx, h0]
      · simp [hx, h0]
  rw [hpre]
  exact (hs.measurableSet.inter hV.measurableSet).union
    (hs.measurableSet.compl.inter (by split_ifs <;> [exact MeasurableSet.univ; exact MeasurableSet.empty]))

/-- Exact-mass slicing of any measurable subset `E ⊆ M.carrier` via the finite bi-Lipschitz atlas
and 1D Lipschitz continuity in chart coordinate `0`. -/
theorem exists_subset_volMeasure_eq {d m : ℕ} (M : HomogeneousManifold d m) (hd : 2 ≤ d)
    {E : Set (Euc m)} (hE_meas : MeasurableSet E) (hE_sub : E ⊆ M.carrier)
    {v : ℝ} (hv0 : 0 ≤ v) (hv_le : v ≤ (M.volMeasure E).toReal) :
    ∃ S : Set (Euc m), MeasurableSet S ∧ S ⊆ E ∧ (M.volMeasure S).toReal = v := by
  have : IsFiniteMeasure M.volMeasure := M.isFiniteMeasure
  let A := M.atlas (1 / 4) (by norm_num) (by norm_num)
  have hd_pos : 0 < d := by omega
  let r0 : Fin d := ⟨0, hd_pos⟩
  -- For a single chart `k`, we can slice `E ∩ A.piece k` to any mass `w ∈ [0, vol(E ∩ A.piece k)]`.
  have hslice_piece : ∀ (k : Fin A.numCharts) (w : ℝ),
      0 ≤ w → w ≤ (M.volMeasure (E ∩ A.piece k)).toReal →
      ∃ S : Set (Euc m), MeasurableSet S ∧ S ⊆ E ∩ A.piece k ∧ (M.volMeasure S).toReal = w := by
    intro k w hw0 hw_le
    let H : ℝ := A.halfSide k
    have hH_pos : 0 < H := A.halfSide_pos k
    let boxH : Set (Euc d) := { u : Euc d | ∀ r : Fin d, |u r| ≤ H }
    let box2H : Set (Euc d) := { u : Euc d | ∀ r : Fin d, |u r| ≤ 2 * H }
    have hboxH_sub2 : boxH ⊆ box2H := fun u hu r => by linarith [hu r]
    have hboxH_eq_pi : boxH = (EuclideanSpace.equiv (Fin d) ℝ).symm ''
        Set.univ.pi (fun _ : Fin d => Set.Icc (-H) H) := by
      ext u
      simp only [boxH, Set.mem_ofPred_eq, Set.mem_image, Set.mem_univ_pi, Set.mem_Icc]
      constructor
      · intro hu
        refine ⟨fun r => u r, fun r => abs_le.mp (hu r), ?_⟩
        ext r; rfl
      · rintro ⟨x, hx, rfl⟩ r
        exact abs_le.mpr (hx r)
    have hboxH_compact : IsCompact boxH := by
      rw [hboxH_eq_pi]
      exact (isCompact_univ_pi fun _ => isCompact_Icc).image
        (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous
    have hboxH_closed : IsClosed boxH := hboxH_compact.isClosed
    let Ck : ℝ → Set (Euc d) := fun t => { u ∈ boxH | u r0 ≤ t }
    have hCk_compact : ∀ t : ℝ, IsCompact (Ck t) := fun t =>
      hboxH_compact.inter_right (isClosed_le ((PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) r0)) continuous_const)
    have hCk_sub2 : ∀ t : ℝ, Ck t ⊆ box2H := fun t u hu => hboxH_sub2 hu.1
    let ψ_ind : Euc d → Euc m := boxH.indicator (A.chart k)
    have hψ_meas : Measurable ψ_ind :=
      measurable_indicator_of_continuousOn_isClosed hboxH_closed
        ((A.chart_continuousOn k).mono hboxH_sub2)
    let Ek : Set (Euc m) := E ∩ A.piece k
    have hEk_meas : MeasurableSet Ek := hE_meas.inter (A.piece_measurable k)
    let Fk : Set (Euc d) := boxH ∩ (A.chart k) ⁻¹' Ek
    have hFk_meas : MeasurableSet Fk := by
      have heq : Fk = boxH ∩ ψ_ind ⁻¹' Ek := by
        ext u; by_cases hu : u ∈ boxH <;> simp [Fk, ψ_ind, hu]
      rw [heq]
      exact hboxH_closed.measurableSet.inter (hEk_meas.preimage hψ_meas)
    let St : ℝ → Set (Euc m) := fun t => Ek ∩ (A.chart k '' Ck t)
    have hSt_meas : ∀ t : ℝ, MeasurableSet (St t) := fun t =>
      hEk_meas.inter (((hCk_compact t).image_of_continuousOn
        ((A.chart_continuousOn k).mono (hCk_sub2 t))).isClosed.measurableSet)
    have hSt_eq_img : ∀ t : ℝ, St t = A.chart k '' (Fk ∩ Ck t) := by
      intro t; ext x
      simp only [St, Set.mem_inter_iff, Set.mem_image, Fk]
      constructor
      · rintro ⟨hxEk, u, huC, rfl⟩
        exact ⟨u, ⟨⟨huC.1, hxEk⟩, huC⟩, rfl⟩
      · rintro ⟨u, ⟨⟨_, hxEk⟩, huC⟩, rfl⟩
        exact ⟨hxEk, u, huC, rfl⟩
    have hSt_vol : ∀ t : ℝ, M.volMeasure (St t) = volume (Fk ∩ Ck t) := fun t => by
      rw [hSt_eq_img t]
      exact A.chart_vol_preserving k (Fk ∩ Ck t)
        (hFk_meas.inter (hCk_compact t).isClosed.measurableSet)
        (fun u hu => hboxH_sub2 hu.1.1)
    let g : ℝ → ℝ := fun t => (M.volMeasure (St t)).toReal
    have hg_negH : g (-H) = 0 := by
      dsimp [g]; rw [hSt_vol (-H)]
      have hsub : Fk ∩ Ck (-H) ⊆ { u : Euc d | u r0 = -H } := fun u hu =>
        le_antisymm hu.2.2 (abs_le.mp (hu.1.1 r0)).1
      have hzero : volume ({ u : Euc d | u r0 = -H }) = 0 := by
        have hmp := PiLp.volume_preserving_toLp (Fin d)
        change volume ((fun f : Euc d => f.ofLp r0) ⁻¹' {-H}) = 0
        rw [← hmp.measure_preimage ((measurableSet_singleton (-H)).preimage
          (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) r0).measurable).nullMeasurableSet]
        have hpre : (@WithLp.toLp 2 (Fin d → ℝ)) ⁻¹' ((fun f : Euc d => f.ofLp r0) ⁻¹' {-H}) =
            { x : Fin d → ℝ | x r0 = -H } := by ext x; rfl
        rw [hpre]
        exact volume_hyperplane_zero r0 (-H)
      rw [measure_mono_null hsub hzero]; simp
    have hg_posH : g H = (M.volMeasure Ek).toReal := by
      dsimp [g]
      have heq : St H = Ek := by
        ext x; simp only [St, Set.mem_inter_iff, and_iff_left_iff_imp]
        intro hx
        have hmem : x ∈ A.chart k '' boxH := A.piece_subset_chart k hx.2
        rcases hmem with ⟨u, hu, rfl⟩
        exact ⟨u, ⟨hu, (abs_le.mp (hu r0)).2⟩, rfl⟩
      rw [heq]
    have hg_cont : ContinuousOn g (Set.Icc (-H) H) := by
      -- `g` is Lipschitz with constant `(2 * H)^(d - 1)` on `[-H, H]`
      have hmono : ∀ t₁ t₂ : ℝ, t₁ ≤ t₂ →
          0 ≤ g t₂ - g t₁ ∧ g t₂ - g t₁ ≤ (2 * H) ^ (d - 1) * (t₂ - t₁) := by
        intro t₁ t₂ h12
        dsimp [g]
        have hsub : St t₁ ⊆ St t₂ := fun x ⟨hx1, u, huC, hux⟩ =>
          ⟨hx1, u, ⟨huC.1, huC.2.trans h12⟩, hux⟩
        have hdiff_set : (Fk ∩ Ck t₂) \ (Fk ∩ Ck t₁) ⊆
            (EuclideanSpace.equiv (Fin d) ℝ).symm ''
              Set.univ.pi (fun r : Fin d => if r = r0 then Set.Icc t₁ t₂ else Set.Icc (-H) H) := by
          intro u ⟨⟨huFk, huC2⟩, huNot⟩
          refine ⟨fun r => u r, ?_, by ext r; rfl⟩
          intro r _
          by_cases hr : r = r0
          · subst hr; simp only [↓reduceIte, Set.mem_Icc]
            refine ⟨?_, huC2.2⟩
            by_contra hlt; push Not at hlt
            exact huNot ⟨huFk, ⟨huC2.1, hlt.le⟩⟩
          · simp only [hr, ↓reduceIte, Set.mem_Icc]
            exact abs_le.mp (huC2.1 r)
        have hstrip_vol : volume ((EuclideanSpace.equiv (Fin d) ℝ).symm ''
            Set.univ.pi (fun r : Fin d => if r = r0 then Set.Icc t₁ t₂ else Set.Icc (-H) H)) =
            ENNReal.ofReal ((2 * H) ^ (d - 1) * (t₂ - t₁)) := by
          have hmp := PiLp.volume_preserving_toLp (Fin d)
          have hset_meas : MeasurableSet ((EuclideanSpace.equiv (Fin d) ℝ).symm ''
              Set.univ.pi (fun r : Fin d => if r = r0 then Set.Icc t₁ t₂ else Set.Icc (-H) H)) :=
            ((isCompact_univ_pi fun r => by split_ifs <;> exact isCompact_Icc).image
              (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous).isClosed.measurableSet
          rw [← hmp.measure_preimage hset_meas.nullMeasurableSet]
          have hpre : (@WithLp.toLp 2 (Fin d → ℝ)) ⁻¹'
              ((EuclideanSpace.equiv (Fin d) ℝ).symm ''
                Set.univ.pi (fun r : Fin d => if r = r0 then Set.Icc t₁ t₂ else Set.Icc (-H) H)) =
              Set.univ.pi (fun r : Fin d => if r = r0 then Set.Icc t₁ t₂ else Set.Icc (-H) H) := by
            ext x; simp only [Set.mem_preimage, Set.mem_image]
            constructor
            · rintro ⟨y, hy, hyx⟩
              have : y = x := (EuclideanSpace.equiv (Fin d) ℝ).symm.injective hyx
              rwa [← this]
            · intro hx; exact ⟨x, hx, rfl⟩
          rw [hpre]
          change (Measure.pi fun _ : Fin d => (volume : Measure ℝ)) _ = _
          rw [Measure.pi_pi, ← Finset.mul_prod_erase _ _ (Finset.mem_univ r0)]
          simp only [↓reduceIte, Real.volume_Icc]
          have hrest : ∏ r ∈ Finset.univ.erase r0,
              volume (if r = r0 then Set.Icc t₁ t₂ else Set.Icc (-H) H) =
              ENNReal.ofReal ((2 * H) ^ (d - 1)) := by
            have h1 : ∀ r ∈ Finset.univ.erase r0,
                volume (if r = r0 then Set.Icc t₁ t₂ else Set.Icc (-H) H) = ENNReal.ofReal (2 * H) := by
              intro r hr
              have hne : r ≠ r0 := (Finset.mem_erase.mp hr).1
              simp only [hne, ↓reduceIte, Real.volume_Icc]
              congr 1; ring
            rw [Finset.prod_congr rfl h1, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ r0),
              Finset.card_univ, Fintype.card_fin, ENNReal.ofReal_pow (by linarith)]
          rw [hrest, mul_comm, ← ENNReal.ofReal_mul (by positivity)]
        have hfin2 : M.volMeasure (St t₂) ≠ ⊤ := measure_ne_top M.volMeasure _
        have hfin1 : M.volMeasure (St t₁) ≠ ⊤ := measure_ne_top M.volMeasure _
        have hle_m : M.volMeasure (St t₁) ≤ M.volMeasure (St t₂) := measure_mono hsub
        have hsub_toReal : (M.volMeasure (St t₂)).toReal - (M.volMeasure (St t₁)).toReal =
            (M.volMeasure (St t₂) - M.volMeasure (St t₁)).toReal :=
          (ENNReal.toReal_sub_of_le hle_m hfin2).symm
        refine ⟨sub_nonneg.mpr (ENNReal.toReal_mono hfin2 hle_m), ?_⟩
        rw [hsub_toReal, hSt_vol t₂, hSt_vol t₁]
        have hsub_vol : volume (Fk ∩ Ck t₂) - volume (Fk ∩ Ck t₁) ≤
            ENNReal.ofReal ((2 * H) ^ (d - 1) * (t₂ - t₁)) := by
          have hsub_f : Fk ∩ Ck t₁ ⊆ Fk ∩ Ck t₂ := fun u ⟨hu1, hu2⟩ => ⟨hu1, hu2.1, hu2.2.trans h12⟩
          rw [← measure_sdiff hsub_f (hFk_meas.inter (hCk_compact t₁).isClosed.measurableSet).nullMeasurableSet
            (by rw [← hSt_vol t₁]; exact hfin1)]
          exact (measure_mono hdiff_set).trans hstrip_vol.le
        calc (volume (Fk ∩ Ck t₂) - volume (Fk ∩ Ck t₁)).toReal
            ≤ (ENNReal.ofReal ((2 * H) ^ (d - 1) * (t₂ - t₁))).toReal :=
              ENNReal.toReal_mono ENNReal.ofReal_ne_top hsub_vol
          _ = (2 * H) ^ (d - 1) * (t₂ - t₁) :=
              ENNReal.toReal_ofReal (mul_nonneg (pow_nonneg (by linarith) _) (sub_nonneg.mpr h12))
      rw [Metric.continuousOn_iff]
      intro t _ ε hε
      let L : ℝ := (2 * H) ^ (d - 1) + 1
      have hL_pos : 0 < L := by positivity
      refine ⟨ε / L, div_pos hε hL_pos, fun t' _ hdist => ?_⟩
      rw [Real.dist_eq] at hdist ⊢
      rcases le_total t t' with hle | hle
      · have hm := hmono t t' hle
        rw [abs_of_nonneg hm.1]
        have h1 : t' - t < ε / L := by rwa [abs_of_nonneg (sub_nonneg.mpr hle)] at hdist
        calc g t' - g t ≤ (2 * H) ^ (d - 1) * (t' - t) := hm.2
          _ ≤ L * (t' - t) := mul_le_mul_of_nonneg_right (by dsimp [L]; linarith) (sub_nonneg.mpr hle)
          _ < L * (ε / L) := mul_lt_mul_of_pos_left h1 hL_pos
          _ = ε := mul_div_cancel₀ ε hL_pos.ne'
      · have hm := hmono t' t hle
        rw [abs_sub_comm, abs_of_nonneg hm.1]
        have h1 : t - t' < ε / L := by
          rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)] at hdist; exact hdist
        calc g t - g t' ≤ (2 * H) ^ (d - 1) * (t - t') := hm.2
          _ ≤ L * (t - t') := mul_le_mul_of_nonneg_right (by dsimp [L]; linarith) (sub_nonneg.mpr hle)
          _ < L * (ε / L) := mul_lt_mul_of_pos_left h1 hL_pos
          _ = ε := mul_div_cancel₀ ε hL_pos.ne'
    have hivt := intermediate_value_Icc (by linarith : -H ≤ H) hg_cont
    have hw_mem : w ∈ Set.Icc (g (-H)) (g H) := by rw [hg_negH, hg_posH]; exact ⟨hw0, hw_le⟩
    rcases hivt hw_mem with ⟨t₀, _, ht₀⟩
    exact ⟨St t₀, hSt_meas t₀, Set.inter_subset_left, ht₀⟩
  -- Induction across the `A.numCharts` disjoint pieces `E ∩ A.piece k`
  have hcover : (⋃ k : Fin A.numCharts, E ∩ A.piece k) = E := by
    rw [← Set.inter_iUnion, A.piece_cover, Set.inter_eq_left.mpr hE_sub]
  have hdisj : Pairwise (fun j k : Fin A.numCharts => Disjoint (E ∩ A.piece j) (E ∩ A.piece k)) :=
    fun j k hjk => (A.piece_disjoint hjk).mono Set.inter_subset_right Set.inter_subset_right
  have hsum_all : ∑ k : Fin A.numCharts, (M.volMeasure (E ∩ A.piece k)).toReal =
      (M.volMeasure E).toReal := by
    have hbu : (⋃ k ∈ (Finset.univ : Finset (Fin A.numCharts)), E ∩ A.piece k) = E := by
      simpa using hcover
    rw [← ENNReal.toReal_sum (fun k _ => measure_ne_top M.volMeasure _),
      ← measure_biUnion_finset (fun j _ k _ hjk => hdisj hjk)
        (fun k _ => hE_meas.inter (A.piece_measurable k)), hbu]
  -- Prove by induction on `n ≤ A.numCharts` that any `v ≤ ∑_{k < n} vol(E ∩ piece k)` is achievable.
  have hind : ∀ (n : ℕ), n ≤ A.numCharts → ∀ w : ℝ, 0 ≤ w →
      w ≤ ∑ k ∈ Finset.univ.filter (fun k : Fin A.numCharts => k.1 < n),
            (M.volMeasure (E ∩ A.piece k)).toReal →
      ∃ S : Set (Euc m), MeasurableSet S ∧
        S ⊆ ⋃ k ∈ Finset.univ.filter (fun k : Fin A.numCharts => k.1 < n), E ∩ A.piece k ∧
        (M.volMeasure S).toReal = w := by
    intro n
    induction n with
    | zero =>
        intro _ w hw0 hw_le
        have h0 : w = 0 := by simp at hw_le; linarith
        subst h0
        exact ⟨∅, MeasurableSet.empty, Set.empty_subset _, by simp⟩
    | succ n ih =>
        intro hn w hw0 hw_le
        let kn : Fin A.numCharts := ⟨n, hn⟩
        have hfilt : Finset.univ.filter (fun k : Fin A.numCharts => k.1 < n + 1) =
            insert kn (Finset.univ.filter (fun k : Fin A.numCharts => k.1 < n)) := by
          ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff, kn]; omega
        have hnotmem : kn ∉ Finset.univ.filter (fun k : Fin A.numCharts => k.1 < n) := by
          simp [kn]
        let prevSum : ℝ := ∑ k ∈ Finset.univ.filter (fun k : Fin A.numCharts => k.1 < n),
          (M.volMeasure (E ∩ A.piece k)).toReal
        rw [hfilt, Finset.sum_insert hnotmem] at hw_le
        by_cases hcmp : w ≤ prevSum
        · rcases ih (by omega) w hw0 hcmp with ⟨S, hS_meas, hS_sub, hS_vol⟩
          refine ⟨S, hS_meas, hS_sub.trans ?_, hS_vol⟩
          intro x hx; rcases Set.mem_iUnion₂.mp hx with ⟨k, hk, hxk⟩
          exact Set.mem_iUnion₂.mpr ⟨k, by rw [hfilt]; exact Finset.mem_insert_of_mem hk, hxk⟩
        · push Not at hcmp
          rcases hslice_piece kn (w - prevSum) (by linarith) (by linarith) with
            ⟨S₂, hS₂_meas, hS₂_sub, hS₂_vol⟩
          let S₁ : Set (Euc m) := ⋃ k ∈ Finset.univ.filter (fun k : Fin A.numCharts => k.1 < n),
            E ∩ A.piece k
          have hS₁_meas : MeasurableSet S₁ :=
            Finset.measurableSet_biUnion _ fun k _ => hE_meas.inter (A.piece_measurable k)
          have hS₁_vol : (M.volMeasure S₁).toReal = prevSum := by
            dsimp [S₁, prevSum]
            rw [measure_biUnion_finset (fun j _ k _ hjk => hdisj hjk)
              (fun k _ => hE_meas.inter (A.piece_measurable k)),
              ENNReal.toReal_sum (fun k _ => measure_ne_top M.volMeasure _)]
          have hS₁₂_disj : Disjoint S₁ S₂ := by
            rw [Set.disjoint_left]
            intro x hx1 hx2
            rcases Set.mem_iUnion₂.mp hx1 with ⟨k, hk, hxk⟩
            have hne : k ≠ kn := fun h => hnotmem (h ▸ hk)
            exact Set.disjoint_left.mp (hdisj hne) hxk (hS₂_sub hx2)
          refine ⟨S₁ ∪ S₂, hS₁_meas.union hS₂_meas, ?_, ?_⟩
          · intro x hx
            rcases hx with hx1 | hx2
            · rcases Set.mem_iUnion₂.mp hx1 with ⟨k, hk, hxk⟩
              exact Set.mem_iUnion₂.mpr ⟨k, by rw [hfilt]; exact Finset.mem_insert_of_mem hk, hxk⟩
            · exact Set.mem_iUnion₂.mpr ⟨kn, by rw [hfilt]; exact Finset.mem_insert_self _ _, hS₂_sub hx2⟩
          · rw [measure_union hS₁₂_disj hS₂_meas,
              ENNReal.toReal_add (measure_ne_top M.volMeasure _) (measure_ne_top M.volMeasure _),
              hS₁_vol, hS₂_vol]
            ring
  have hfilt_all : Finset.univ.filter (fun k : Fin A.numCharts => k.1 < A.numCharts) = Finset.univ := by
    ext k; simp
  have hv_le' : v ≤ ∑ k ∈ Finset.univ.filter (fun k : Fin A.numCharts => k.1 < A.numCharts),
      (M.volMeasure (E ∩ A.piece k)).toReal := by
    rw [hfilt_all, hsum_all]; exact hv_le
  rcases hind A.numCharts le_rfl v hv0 hv_le' with ⟨S, hS_meas, hS_sub, hS_vol⟩
  refine ⟨S, hS_meas, ?_, hS_vol⟩
  intro x hx
  rcases Set.mem_iUnion₂.mp (hS_sub hx) with ⟨k, _, hxk⟩
  exact hxk.1

/-- Peel `k = ⌊vol(E) / u⌋₊` pairwise disjoint measurable cells of exact mass `u` from `E`,
leaving a measurable remainder `Rem` of mass `< u`. -/
lemma exists_peel_unit_cells {d m : ℕ} (M : HomogeneousManifold d m) (hd : 2 ≤ d)
    {E : Set (Euc m)} (hE_meas : MeasurableSet E) (hE_sub : E ⊆ M.carrier)
    {u : ℝ} (hu : 0 < u) :
    ∃ (k : ℕ) (S : Fin k → Set (Euc m)) (Rem : Set (Euc m)),
      (∀ i, MeasurableSet (S i)) ∧
      MeasurableSet Rem ∧
      Pairwise (fun i j => Disjoint (S i) (S j)) ∧
      (∀ i, Disjoint (S i) Rem) ∧
      ((⋃ i, S i) ∪ Rem = E) ∧
      (∀ i, (M.volMeasure (S i)).toReal = u) ∧
      (M.volMeasure Rem).toReal < u := by
  have : IsFiniteMeasure M.volMeasure := M.isFiniteMeasure
  -- Induction on `n = ⌊vol(E) / u⌋₊`
  suffices h : ∀ (n : ℕ) (E : Set (Euc m)), MeasurableSet E → E ⊆ M.carrier →
      (M.volMeasure E).toReal < ((n : ℝ) + 1) * u →
      ∃ (k : ℕ) (S : Fin k → Set (Euc m)) (Rem : Set (Euc m)),
        (∀ i, MeasurableSet (S i)) ∧
        MeasurableSet Rem ∧
        Pairwise (fun i j => Disjoint (S i) (S j)) ∧
        (∀ i, Disjoint (S i) Rem) ∧
        ((⋃ i, S i) ∪ Rem = E) ∧
        (∀ i, (M.volMeasure (S i)).toReal = u) ∧
        (M.volMeasure Rem).toReal < u by
    let n : ℕ := Nat.floor ((M.volMeasure E).toReal / u)
    have hlt : (M.volMeasure E).toReal < ((n : ℝ) + 1) * u := by
      have h1 : (M.volMeasure E).toReal / u < (n : ℝ) + 1 := Nat.lt_floor_add_one _
      rwa [div_lt_iff₀ hu] at h1
    exact h n E hE_meas hE_sub hlt
  intro n
  induction n with
  | zero =>
      intro E hE_meas _ hlt
      refine ⟨0, fun i => i.elim0, E, fun i => i.elim0, hE_meas,
        fun i => i.elim0, fun i => i.elim0, by simp, fun i => i.elim0, by simpa using hlt⟩
  | succ n ih =>
      intro E hE_meas hE_sub hlt
      by_cases hsmall : (M.volMeasure E).toReal < u
      · refine ⟨0, fun i => i.elim0, E, fun i => i.elim0, hE_meas,
          fun i => i.elim0, fun i => i.elim0, by simp, fun i => i.elim0, hsmall⟩
      · push Not at hsmall
        rcases exists_subset_volMeasure_eq M hd hE_meas hE_sub hu.le hsmall with
          ⟨S₀, hS₀_meas, hS₀_sub, hS₀_vol⟩
        have hdiff_meas : MeasurableSet (E \ S₀) := hE_meas.diff hS₀_meas
        have hdiff_sub : E \ S₀ ⊆ M.carrier := Set.sdiff_subset.trans hE_sub
        have hdiff_vol : (M.volMeasure (E \ S₀)).toReal = (M.volMeasure E).toReal - u := by
          rw [measure_sdiff hS₀_sub hS₀_meas.nullMeasurableSet (measure_ne_top M.volMeasure _),
            ENNReal.toReal_sub_of_le (measure_mono hS₀_sub) (measure_ne_top M.volMeasure _), hS₀_vol]
        have hdiff_lt : (M.volMeasure (E \ S₀)).toReal < ((n : ℝ) + 1) * u := by
          rw [hdiff_vol]; push_cast at hlt; linarith
        rcases ih (E \ S₀) hdiff_meas hdiff_sub hdiff_lt with
          ⟨k, S, Rem, hS_meas, hRem_meas, hS_disj, hSR_disj, hcover, hS_vol, hRem_lt⟩
        let S' : Fin (k + 1) → Set (Euc m) := Fin.cases S₀ S
        have hS'_sub_diff : ∀ i : Fin k, S i ⊆ E \ S₀ := fun i => by
          rw [← hcover]; exact (Set.subset_iUnion S i).trans Set.subset_union_left
        have hRem_sub_diff : Rem ⊆ E \ S₀ := by
          rw [← hcover]; exact Set.subset_union_right
        refine ⟨k + 1, S', Rem, ?_, hRem_meas, ?_, ?_, ?_, ?_, hRem_lt⟩
        · intro i; refine Fin.cases hS₀_meas hS_meas i
        · intro i j
          refine Fin.cases ?_ (fun i' => ?_) i
          · refine Fin.cases (fun h => False.elim (h rfl)) (fun j' _ => ?_) j
            exact Set.disjoint_left.mpr fun x hx0 hxj => (hS'_sub_diff j' hxj).2 hx0
          · refine Fin.cases (fun _ => ?_) (fun j' hij' => ?_) j
            · exact Set.disjoint_left.mpr fun x hxi hx0 => (hS'_sub_diff i' hxi).2 hx0
            · exact hS_disj (fun h => hij' (congrArg Fin.succ h))
        · intro i
          refine Fin.cases ?_ (fun i' => hSR_disj i') i
          exact Set.disjoint_left.mpr fun x hx0 hxR => (hRem_sub_diff hxR).2 hx0
        · ext x
          simp only [Set.mem_union, Set.mem_iUnion, S']
          constructor
          · rintro (⟨i, hxi⟩ | hxR)
            · refine Fin.cases (fun h => hS₀_sub h) (fun i' h => (hS'_sub_diff i' h).1) i hxi
            · exact (hRem_sub_diff hxR).1
          · intro hxE
            by_cases hx0 : x ∈ S₀
            · exact Or.inl ⟨0, hx0⟩
            · have hx_diff : x ∈ E \ S₀ := ⟨hxE, hx0⟩
              rw [← hcover] at hx_diff
              rcases hx_diff with hxU | hxR
              · rcases Set.mem_iUnion.mp hxU with ⟨i, hxi⟩
                exact Or.inl ⟨i.succ, hxi⟩
              · exact Or.inr hxR
        · intro i; exact Fin.cases hS₀_vol hS_vol i

/-! ### Bottom-up dyadic residual partition -/

/-- Level-`j` dyadic half-open cube in `Euc m` with origin `x₀` and base side `D₀`. -/
def dyadCube {m : ℕ} (x₀ : Euc m) (D₀ : ℝ) (j : ℕ) (g : Fin m → Fin (2 ^ j)) : Set (Euc m) :=
  { x : Euc m | ∀ i : Fin m,
      x₀ i + ((g i).1 : ℝ) * (D₀ / (2 : ℝ) ^ j) ≤ x i ∧
      x i < x₀ i + (((g i).1 : ℝ) + 1) * (D₀ / (2 : ℝ) ^ j) }

lemma measurableSet_dyadCube {m : ℕ} (x₀ : Euc m) (D₀ : ℝ) (j : ℕ) (g : Fin m → Fin (2 ^ j)) :
    MeasurableSet (dyadCube x₀ D₀ j g) := by
  have heq : dyadCube x₀ D₀ j g =
      ⋂ i : Fin m, { x : Euc m | x₀ i + ((g i).1 : ℝ) * (D₀ / (2 : ℝ) ^ j) ≤ x i } ∩
        { x : Euc m | x i < x₀ i + (((g i).1 : ℝ) + 1) * (D₀ / (2 : ℝ) ^ j) } := by
    ext x; simp [dyadCube]
  rw [heq]
  exact MeasurableSet.iInter fun i =>
    (measurableSet_le measurable_const (PiLp.continuous_apply 2 (fun _ : Fin m => ℝ) i).measurable).inter
      (measurableSet_lt (PiLp.continuous_apply 2 (fun _ : Fin m => ℝ) i).measurable measurable_const)

lemma dyadCube_disjoint {m : ℕ} (x₀ : Euc m) {D₀ : ℝ} (hD₀ : 0 < D₀) (j : ℕ) :
    Pairwise (fun g₁ g₂ : Fin m → Fin (2 ^ j) =>
      Disjoint (dyadCube x₀ D₀ j g₁) (dyadCube x₀ D₀ j g₂)) := by
  intro g₁ g₂ hne
  rw [Set.disjoint_left]
  intro x hx1 hx2
  apply hne; ext i
  have hstep : 0 < D₀ / (2 : ℝ) ^ j := div_pos hD₀ (by positivity)
  have h1 := hx1 i
  have h2 := hx2 i
  have hlt1 : ((g₁ i).1 : ℝ) < ((g₂ i).1 : ℝ) + 1 := by nlinarith
  have hlt2 : ((g₂ i).1 : ℝ) < ((g₁ i).1 : ℝ) + 1 := by nlinarith
  have h1' : (g₁ i).1 < (g₂ i).1 + 1 := by exact_mod_cast hlt1
  have h2' : (g₂ i).1 < (g₁ i).1 + 1 := by exact_mod_cast hlt2
  omega

lemma dyadCube_diam {m : ℕ} (x₀ : Euc m) {D₀ : ℝ} (hD₀ : 0 < D₀) (j : ℕ)
    (g : Fin m → Fin (2 ^ j)) {x y : Euc m} (hx : x ∈ dyadCube x₀ D₀ j g) (hy : y ∈ dyadCube x₀ D₀ j g) :
    ‖x - y‖ ≤ Real.sqrt (m : ℝ) * D₀ / (2 : ℝ) ^ j := by
  have hstep : 0 < D₀ / (2 : ℝ) ^ j := div_pos hD₀ (by positivity)
  have hsq : ‖x - y‖ ^ 2 ≤ (m : ℝ) * (D₀ / (2 : ℝ) ^ j) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ i : Fin m, ‖(x - y) i‖ ^ 2
        ≤ ∑ _i : Fin m, (D₀ / (2 : ℝ) ^ j) ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [Real.norm_eq_abs, sq_abs]
          have hxi := hx i; have hyi := hy i
          have habs : |x i - y i| ≤ D₀ / (2 : ℝ) ^ j := abs_le.mpr ⟨by linarith, by linarith⟩
          have h2 := sq_le_sq' (by linarith [abs_nonneg (x i - y i)]) habs
          simpa [sq_abs] using h2
      _ = (m : ℝ) * (D₀ / (2 : ℝ) ^ j) ^ 2 := by simp [Finset.sum_const, Fintype.card_fin]
  have hrhs_nn : 0 ≤ Real.sqrt (m : ℝ) * D₀ / (2 : ℝ) ^ j := by positivity
  have hrhs_sq : (Real.sqrt (m : ℝ) * D₀ / (2 : ℝ) ^ j) ^ 2 = (m : ℝ) * (D₀ / (2 : ℝ) ^ j) ^ 2 := by
    rw [div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg m), div_pow]; ring
  nlinarith [sq_nonneg (‖x - y‖ - Real.sqrt (m : ℝ) * D₀ / (2 : ℝ) ^ j), norm_nonneg (x - y)]

/-- Ahlfors lower-bound covering count: at every dyadic level `j`, the number of cubes intersecting
`M.carrier` is at most `C_cov * 2 ^ (j * d)` uniformly in `j`. -/
lemma dyadCube_active_card_le {d m : ℕ} (M : HomogeneousManifold d m) (x₀ : Euc m)
    {D₀ : ℝ} (hD₀ : 0 < D₀) (hcover : M.carrier ⊆ dyadCube x₀ D₀ 0 (fun _ => ⟨0, by norm_num⟩)) :
    ∃ C_cov : ℝ, 0 < C_cov ∧ ∀ j : ℕ,
      ((Finset.univ.filter fun g : Fin m → Fin (2 ^ j) =>
        (M.carrier ∩ dyadCube x₀ D₀ j g).Nonempty).card : ℝ) ≤
        C_cov * (2 : ℝ) ^ (j * d) := by
  have : IsFiniteMeasure M.volMeasure := M.isFiniteMeasure
  let C_small : ℝ := (max (D₀ / M.ahlforsRadius) 1) ^ m
  let C_big : ℝ := (3 : ℝ) ^ m * M.vol / (M.ahlforsLowerConst * D₀ ^ d)
  let C_cov : ℝ := C_small + C_big + 1
  have hC_pos : 0 < C_cov := by
    have : 0 < M.ahlforsLowerConst := M.ahlforsLowerConst_pos
    have : 0 < M.vol := M.vol_pos
    have : 0 < M.ahlforsRadius := M.ahlforsRadius_pos
    positivity
  refine ⟨C_cov, hC_pos, fun j => ?_⟩
  let act : Finset (Fin m → Fin (2 ^ j)) :=
    Finset.univ.filter fun g => (M.carrier ∩ dyadCube x₀ D₀ j g).Nonempty
  let r : ℝ := D₀ / (2 : ℝ) ^ j
  have hr_pos : 0 < r := div_pos hD₀ (by positivity)
  by_cases hle : r ≤ M.ahlforsRadius
  · -- Pick one witness `x_g ∈ M.carrier ∩ dyadCube x₀ D₀ j g` for each `g ∈ act`
    choose xw hxw using fun g (hg : g ∈ act) => (Finset.mem_filter.mp hg).2
    -- Every `y ∈ M.carrier` lies in at most `3^m` balls `Metric.ball (xw g hg) r`
    have hmult : ∀ y ∈ M.carrier,
        (∑ g ∈ act.attach, if y ∈ Metric.ball (xw g.1 g.2) r then (1 : ℝ) else 0) ≤ (3 : ℝ) ^ m := by
      intro y hy
      -- `y` lies in `dyadCube x₀ D₀ 0 0`, hence in some unique level-`j` cube `h`
      have hy0 := hcover hy
      let h : Fin m → Fin (2 ^ j) := fun i =>
        ⟨min (2 ^ j - 1) (Nat.floor ((y i - x₀ i) / r)),
          by have h2p : 0 < 2 ^ j := pow_pos (by norm_num) j; omega⟩
      have hy_in_h : ∀ i : Fin m,
          x₀ i + ((h i).1 : ℝ) * r ≤ y i ∧ y i < x₀ i + (((h i).1 : ℝ) + 1) * r := by
        intro i
        have hi0 := hy0 i
        simp only [pow_zero, div_one, Nat.cast_zero, zero_mul, add_zero, zero_add, one_mul] at hi0
        have hq_nn : 0 ≤ (y i - x₀ i) / r := div_nonneg (by linarith [hi0.1]) hr_pos.le
        have hq_lt : (y i - x₀ i) / r < (2 : ℝ) ^ j := by
          rw [div_lt_iff₀ hr_pos]; dsimp [r]; field_simp [(show (2 : ℝ) ^ j ≠ 0 by positivity)]; linarith [hi0.2]
        have hfl_lt : Nat.floor ((y i - x₀ i) / r) < 2 ^ j := by
          have h1 : (Nat.floor ((y i - x₀ i) / r) : ℝ) < (2 : ℝ) ^ j :=
            (Nat.floor_le hq_nn).trans_lt hq_lt
          exact_mod_cast h1
        have hmin_eq : min (2 ^ j - 1) (Nat.floor ((y i - x₀ i) / r)) = Nat.floor ((y i - x₀ i) / r) :=
          min_eq_right (by omega)
        have hval : (h i).1 = Nat.floor ((y i - x₀ i) / r) := hmin_eq
        rw [hval]
        have h1 : ((Nat.floor ((y i - x₀ i) / r) : ℝ)) * r ≤ y i - x₀ i :=
          (le_div_iff₀ hr_pos).mp (Nat.floor_le hq_nn)
        have h2 : y i - x₀ i < ((Nat.floor ((y i - x₀ i) / r) : ℝ) + 1) * r :=
          (div_lt_iff₀ hr_pos).mp (Nat.lt_floor_add_one _)
        exact ⟨by linarith, by linarith⟩
      -- Any `g ∈ act` with `y ∈ Metric.ball (xw g) r` has `|(g i : ℤ) - (h i : ℤ)| ≤ 1` for all `i`
      let nbr : Finset (Fin m → Fin (2 ^ j)) :=
        Finset.univ.filter fun g => ∀ i : Fin m, |((g i).1 : ℤ) - ((h i).1 : ℤ)| ≤ 1
      have hnbr_card : nbr.card ≤ 3 ^ m := by
        let box3 : Finset (Fin m → ℤ) :=
          Fintype.piFinset fun i : Fin m => ({((h i).1 : ℤ) - 1, ((h i).1 : ℤ), ((h i).1 : ℤ) + 1} : Finset ℤ)
        have hinj : Set.InjOn (fun (g : Fin m → Fin (2 ^ j)) (i : Fin m) => ((g i).1 : ℤ)) nbr := by
          intro g₁ _ g₂ _ heq; ext i
          have hi : ((g₁ i).1 : ℤ) = ((g₂ i).1 : ℤ) := congr_fun heq i
          omega
        have hsub : Finset.image (fun (g : Fin m → Fin (2 ^ j)) (i : Fin m) => ((g i).1 : ℤ)) nbr ⊆ box3 := by
          intro z hz
          rcases Finset.mem_image.mp hz with ⟨g, hg, rfl⟩
          rw [Fintype.mem_piFinset]
          intro i
          have hi := abs_le.mp ((Finset.mem_filter.mp hg).2 i)
          simp only [Finset.mem_insert, Finset.mem_singleton]
          omega
        calc nbr.card = (Finset.image (fun (g : Fin m → Fin (2 ^ j)) (i : Fin m) => ((g i).1 : ℤ)) nbr).card :=
              (Finset.card_image_of_injOn hinj).symm
          _ ≤ box3.card := Finset.card_le_card hsub
          _ = ∏ i : Fin m, ({((h i).1 : ℤ) - 1, ((h i).1 : ℤ), ((h i).1 : ℤ) + 1} : Finset ℤ).card := Fintype.card_piFinset _
          _ ≤ ∏ _i : Fin m, 3 := Finset.prod_le_prod (fun i _ => by
              calc ({((h i).1 : ℤ) - 1, ((h i).1 : ℤ), ((h i).1 : ℤ) + 1} : Finset ℤ).card
                  ≤ ({((h i).1 : ℤ), ((h i).1 : ℤ) + 1} : Finset ℤ).card + 1 := Finset.card_insert_le _ _
                _ ≤ ({((h i).1 : ℤ) + 1} : Finset ℤ).card + 1 + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
                _ = 3 := by simp)
          _ = 3 ^ m := by simp
      have hsub_nbr : ∀ g ∈ act.attach, y ∈ Metric.ball (xw g.1 g.2) r → g.1 ∈ nbr := by
        intro g _ hball
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, fun i => ?_⟩
        have hdist : |y i - (xw g.1 g.2) i| < r := by
          have h1 : |y i - (xw g.1 g.2) i| ≤ ‖y - xw g.1 g.2‖ := by
            simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (y - xw g.1 g.2) i
          exact h1.trans_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hball)
        have hgi := (hxw g.1 g.2).2 i
        have hhi := hy_in_h i
        have hdiff1 : (((g.1 i).1 : ℝ) - ((h i).1 : ℝ)) * r < 2 * r := by
          have := (abs_lt.mp hdist).1; linarith [hgi.1, hhi.2]
        have hdiff2 : (((h i).1 : ℝ) - ((g.1 i).1 : ℝ)) * r < 2 * r := by
          have := (abs_lt.mp hdist).2; linarith [hgi.2, hhi.1]
        have hlt1 : ((g.1 i).1 : ℝ) - ((h i).1 : ℝ) < 2 := by nlinarith
        have hlt2 : ((h i).1 : ℝ) - ((g.1 i).1 : ℝ) < 2 := by nlinarith
        have h1' : ((g.1 i).1 : ℤ) - ((h i).1 : ℤ) < 2 := by exact_mod_cast hlt1
        have h2' : ((h i).1 : ℤ) - ((g.1 i).1 : ℤ) < 2 := by exact_mod_cast hlt2
        exact abs_le.mpr ⟨by omega, by omega⟩
      calc (∑ g ∈ act.attach, if y ∈ Metric.ball (xw g.1 g.2) r then (1 : ℝ) else 0)
          ≤ ∑ g ∈ act.attach, if g.1 ∈ nbr then (1 : ℝ) else 0 := by
            refine Finset.sum_le_sum fun g hg => ?_
            split_ifs with h1 h2
            · exact le_rfl
            · exact False.elim (h2 (hsub_nbr g hg h1))
            · norm_num
            · exact le_rfl
        _ = ((act.filter (· ∈ nbr)).card : ℝ) := by
            rw [Finset.sum_attach (f := fun g => if g ∈ nbr then (1 : ℝ) else 0),
              ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        _ ≤ (nbr.card : ℝ) := by
            exact_mod_cast Finset.card_le_card (fun g hg => (Finset.mem_filter.mp hg).2)
        _ ≤ (3 : ℝ) ^ m := by exact_mod_cast hnbr_card
    -- Integrate the indicator sum over `M.volMeasure`
    have hint_each : ∀ g ∈ act.attach,
        Integrable (fun y : Euc m => if y ∈ Metric.ball (xw g.1 g.2) r then (1 : ℝ) else 0) M.volMeasure := by
      intro g _
      have heq : (fun y : Euc m => if y ∈ Metric.ball (xw g.1 g.2) r then (1 : ℝ) else 0) =
          (Metric.ball (xw g.1 g.2) r).indicator (fun _ => (1 : ℝ)) := by
        ext y; by_cases h : y ∈ Metric.ball (xw g.1 g.2) r <;> simp [h]
      rw [heq]
      exact (integrable_const (1 : ℝ)).indicator Metric.isOpen_ball.measurableSet
    have hsum_int : (∑ g ∈ act.attach,
          (M.volMeasure (M.carrier ∩ Metric.ball (xw g.1 g.2) r)).toReal) ≤ (3 : ℝ) ^ m * M.vol := by
      have hlhs : (∑ g ∈ act.attach,
            (M.volMeasure (M.carrier ∩ Metric.ball (xw g.1 g.2) r)).toReal) =
          ∫ y, (∑ g ∈ act.attach, if y ∈ Metric.ball (xw g.1 g.2) r then (1 : ℝ) else 0) ∂M.volMeasure := by
        rw [integral_finsetSum _ hint_each]
        refine Finset.sum_congr rfl fun g _ => ?_
        have heq : (fun y : Euc m => if y ∈ Metric.ball (xw g.1 g.2) r then (1 : ℝ) else 0) =
            (Metric.ball (xw g.1 g.2) r).indicator (fun _ => (1 : ℝ)) := by
          ext y; by_cases h : y ∈ Metric.ball (xw g.1 g.2) r <;> simp [h]
        rw [heq, integral_indicator Metric.isOpen_ball.measurableSet, setIntegral_const, smul_eq_mul,
          mul_one, Measure.real]
        congr 1
        have hdiff : M.volMeasure (Metric.ball (xw g.1 g.2) r) =
            M.volMeasure (M.carrier ∩ Metric.ball (xw g.1 g.2) r) := by
          refine le_antisymm ?_ (measure_mono Set.inter_subset_right)
          calc M.volMeasure (Metric.ball (xw g.1 g.2) r)
              ≤ M.volMeasure ((M.carrier ∩ Metric.ball (xw g.1 g.2) r) ∪ M.carrierᶜ) :=
                measure_mono fun y hy => by by_cases h : y ∈ M.carrier <;> simp [h, hy]
            _ ≤ M.volMeasure (M.carrier ∩ Metric.ball (xw g.1 g.2) r) + M.volMeasure M.carrierᶜ :=
                measure_union_le _ _
            _ = M.volMeasure (M.carrier ∩ Metric.ball (xw g.1 g.2) r) := by rw [M.vol_compl_zero, add_zero]
        rw [hdiff]
      rw [hlhs]
      have hmem : ∀ᵐ y ∂M.volMeasure, y ∈ M.carrier := by rw [ae_iff]; exact M.vol_compl_zero
      calc _ ≤ ∫ _y, ((3 : ℝ) ^ m) ∂M.volMeasure :=
            integral_mono_ae (integrable_finsetSum _ hint_each) (integrable_const _)
              (hmem.mono hmult)
        _ = (3 : ℝ) ^ m * M.vol := by rw [integral_const_volMeasure]; ring
    have hlow : (act.card : ℝ) * (M.ahlforsLowerConst * r ^ d) ≤
        ∑ g ∈ act.attach, (M.volMeasure (M.carrier ∩ Metric.ball (xw g.1 g.2) r)).toReal := by
      calc (act.card : ℝ) * (M.ahlforsLowerConst * r ^ d)
          = ∑ _g ∈ act.attach, (M.ahlforsLowerConst * r ^ d) := by
            rw [Finset.sum_const, Finset.card_attach, nsmul_eq_mul]
        _ ≤ ∑ g ∈ act.attach, (M.volMeasure (M.carrier ∩ Metric.ball (xw g.1 g.2) r)).toReal :=
            Finset.sum_le_sum fun g _ => M.ahlfors_lower (xw g.1 g.2) (hxw g.1 g.2).1 r hr_pos hle
    have hbound : (act.card : ℝ) ≤ C_big * (2 : ℝ) ^ (j * d) := by
      have h1 : (act.card : ℝ) * (M.ahlforsLowerConst * (D₀ ^ d / (2 : ℝ) ^ (j * d))) ≤
          (3 : ℝ) ^ m * M.vol := by
        have hrpow : r ^ d = D₀ ^ d / (2 : ℝ) ^ (j * d) := by
          dsimp [r]; rw [div_pow, ← pow_mul]
        rw [← hrpow]; exact hlow.trans hsum_int
      have hden_pos : 0 < M.ahlforsLowerConst * D₀ ^ d :=
        mul_pos M.ahlforsLowerConst_pos (pow_pos hD₀ d)
      have h2p : (0 : ℝ) < (2 : ℝ) ^ (j * d) := by positivity
      dsimp [C_big]
      rw [div_mul_eq_mul_div, le_div_iff₀ hden_pos]
      have h2 := mul_le_mul_of_nonneg_right h1 h2p.le
      have hlhs_eq : (act.card : ℝ) * (M.ahlforsLowerConst * (D₀ ^ d / (2 : ℝ) ^ (j * d))) * (2 : ℝ) ^ (j * d) =
          (act.card : ℝ) * (M.ahlforsLowerConst * D₀ ^ d) := by
        field_simp [h2p.ne']
      linarith
    have hC_ge : C_big ≤ C_cov := by
      dsimp [C_cov, C_small]; linarith [show 0 ≤ (max (D₀ / M.ahlforsRadius) 1) ^ m by positivity]
    exact hbound.trans (mul_le_mul_of_nonneg_right hC_ge (by positivity))
  · -- Coarse level: `D₀ / 2^j > M.ahlforsRadius`, so `2^j < D₀ / M.ahlforsRadius`
    push Not at hle
    have h2j_lt : (2 : ℝ) ^ j < D₀ / M.ahlforsRadius := by
      dsimp [r] at hle
      have h1 : M.ahlforsRadius * (2 : ℝ) ^ j < D₀ := (lt_div_iff₀ (by positivity)).mp hle
      rw [lt_div_iff₀ M.ahlforsRadius_pos]; linarith
    have hcard_all : (act.card : ℝ) ≤ ((2 : ℝ) ^ j) ^ m := by
      have h1 : act.card ≤ Fintype.card (Fin m → Fin (2 ^ j)) := Finset.card_le_univ act
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at h1
      exact_mod_cast h1
    have hcard_small : (act.card : ℝ) ≤ C_small := by
      refine hcard_all.trans ?_
      dsimp [C_small]
      exact pow_le_pow_left₀ (by positivity) (h2j_lt.le.trans (le_max_left _ _)) m
    have h1le : (1 : ℝ) ≤ (2 : ℝ) ^ (j * d) := one_le_pow₀ (by norm_num)
    have hC_ge : C_small ≤ C_cov := by
      dsimp [C_cov, C_big]
      have : 0 ≤ (3 : ℝ) ^ m * M.vol / (M.ahlforsLowerConst * D₀ ^ d) := by
        have := M.vol_pos; have := M.ahlforsLowerConst_pos; positivity
      linarith
    calc (act.card : ℝ) ≤ C_small := hcard_small
      _ ≤ C_cov := hC_ge
      _ = C_cov * 1 := (mul_one _).symm
      _ ≤ C_cov * (2 : ℝ) ^ (j * d) := mul_le_mul_of_nonneg_left h1le hC_pos.le

set_option maxHeartbeats 600000 in
/-- Bottom-up dyadic partition of a residual set `E ⊆ M.carrier` of exact integer `λ_R`-mass `m_res`
into `m_res` pairwise disjoint measurable cells of exact `λ_R`-mass `1` (`M.volMeasure S_j = M.vol / N`),
with diameter sum bound `N⁻¹ ∑ (R * diam_j)^a ≤ C_a * (1 + m_res / R^(d-1)) * R^(a/d - 1)` for all `a ∈ (0, 2)`. -/
theorem exists_dyadic_residual_partition {d m : ℕ} (M : HomogeneousManifold d m) (hd : 2 ≤ d) :
    ∃ C_fn : ℝ → ℝ, (∀ a : ℝ, 0 < a → a < 2 → 0 < C_fn a) ∧
      ∀ (N m_res : ℕ) (E : Set (Euc m)),
        1 ≤ N → 1 ≤ microScale M.vol d N →
        MeasurableSet E → E ⊆ M.carrier →
        (M.volMeasure E).toReal = (m_res : ℝ) * (M.vol / (N : ℝ)) →
        ∃ (S : Fin m_res → Set (Euc m)) (diam : Fin m_res → ℝ),
          (∀ j, MeasurableSet (S j)) ∧
          (∀ j, S j ⊆ E) ∧
          Pairwise (fun i j => Disjoint (S i) (S j)) ∧
          (∀ j, (M.volMeasure (S j)).toReal = M.vol / (N : ℝ)) ∧
          (∀ j, 0 ≤ diam j) ∧
          (∀ j, ∀ x ∈ S j, ∀ y ∈ S j, ‖x - y‖ ≤ diam j) ∧
          ∀ a : ℝ, 0 < a → a < 2 →
            (1 / (N : ℝ)) * ∑ j : Fin m_res, (microScale M.vol d N * diam j) ^ a ≤
              C_fn a * (1 + (m_res : ℝ) / microScale M.vol d N ^ (d - 1)) *
                microScale M.vol d N ^ (a / (d : ℝ) - 1) := by
  have : IsFiniteMeasure M.volMeasure := M.isFiniteMeasure
  -- Fix an ambient open-top cube `W₀ = dyadCube x₀ D₀ 0 0` containing `M.carrier`
  rcases M.isCompact.isBounded.subset_closedBall (0 : Euc m) with ⟨B, hB⟩
  let Bpos : ℝ := max B 1
  let x₀ : Euc m := (EuclideanSpace.equiv (Fin m) ℝ).symm (fun _ => -Bpos)
  let D₀ : ℝ := 2 * Bpos + 1
  have hD₀_pos : 0 < D₀ := by dsimp [D₀, Bpos]; positivity
  have hcover : M.carrier ⊆ dyadCube x₀ D₀ 0 (fun _ => ⟨0, by norm_num⟩) := by
    intro x hx i
    have hnorm : ‖x‖ ≤ B := by simpa [Metric.mem_closedBall, dist_zero_right] using hB hx
    have hcoord : |x i| ≤ Bpos := by
      have h1 : |x i| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i
      exact h1.trans (hnorm.trans (le_max_left _ _))
    simp only [pow_zero, div_one, Nat.cast_zero, zero_mul, add_zero, zero_add, one_mul]
    have hx0i : x₀ i = -Bpos := rfl
    rw [hx0i]
    exact ⟨by linarith [(abs_le.mp hcoord).1], by dsimp [D₀]; linarith [(abs_le.mp hcoord).2]⟩
  rcases dyadCube_active_card_le M x₀ hD₀_pos hcover with ⟨C_cov, hC_cov, hact_le⟩
  let C_fn : ℝ → ℝ := fun a =>
    ((Real.sqrt (m : ℝ) * D₀) ^ a + 1) *
      (((2 : ℝ) ^ m * C_cov / M.vol) * (4 : ℝ) ^ d * (1 / (1 - (2 : ℝ) ^ (-((d : ℝ) - a)))) +
       16 / M.vol)
  have hC_fn_pos : ∀ a : ℝ, 0 < a → a < 2 → 0 < C_fn a := by
    intro a ha0 ha2
    have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hda : 0 < (d : ℝ) - a := by linarith
    have hq_lt1 : (2 : ℝ) ^ (-((d : ℝ) - a)) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    have h1q : 0 < 1 - (2 : ℝ) ^ (-((d : ℝ) - a)) := by linarith
    have hvol : 0 < M.vol := M.vol_pos
    dsimp [C_fn]
    positivity
  refine ⟨C_fn, hC_fn_pos, fun N m_res E hN1 hR1 hE_meas hE_sub hE_vol => ?_⟩
  let R : ℝ := microScale M.vol d N
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have hR_pos : 0 < R := by linarith
  have hd_pos : 0 < d := by omega
  let u : ℝ := M.vol / (N : ℝ)
  have hu_pos : 0 < u := div_pos M.vol_pos hN_pos
  -- Choose `J` so `R ≤ 2 ^ J < 2 * R`
  let J : ℕ := Nat.clog 2 (Nat.ceil R)
  have hR_le_2J : R ≤ (2 : ℝ) ^ J := by
    have h1 : Nat.ceil R ≤ 2 ^ J := Nat.le_pow_clog (by norm_num) (Nat.ceil R)
    exact (Nat.le_ceil R).trans (by exact_mod_cast h1)
  have h2J_lt_4R : (2 : ℝ) ^ J ≤ 4 * R := by
    by_cases hJ0 : J = 0
    · rw [hJ0, pow_zero]; linarith
    · have hlt : 2 ^ (J - 1) < Nat.ceil R := Nat.pow_pred_clog_lt_self (by norm_num) (by
        have h1 : 1 ≤ Nat.ceil R := Nat.one_le_iff_ne_zero.mpr (by
          intro h0; have := Nat.le_ceil R; rw [h0, Nat.cast_zero] at this; linarith)
        by_contra hle; push Not at hle
        have hEq1 : Nat.ceil R = 1 := by omega
        have : J = 0 := by dsimp [J]; rw [hEq1]; simp
        exact hJ0 this)
      have hceil_le : (Nat.ceil R : ℝ) ≤ R + 1 := (Nat.ceil_lt_add_one hR_pos.le).le
      have hpow : (2 : ℝ) ^ J = 2 * (2 : ℝ) ^ (J - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      have hlt' : (2 : ℝ) ^ (J - 1) < (Nat.ceil R : ℝ) := by exact_mod_cast hlt
      linarith
  -- Bottom-up tree induction for `k = 0, ..., J` (`j = J - k`)
  -- Each node `(k, g)` produces a list of `(cell, level)` pairs and a remainder `Rem` of mass `< u`.
  let childIdx : ∀ (j : ℕ), (Fin m → Fin (2 ^ j)) → (Fin m → Fin 2) → (Fin m → Fin (2 ^ (j + 1))) :=
    fun j g c i => ⟨2 * (g i).1 + (c i).1, by
      have hg := (g i).2; have hc := (c i).2; rw [pow_succ']; omega⟩
  have hchild_cover : ∀ (j : ℕ) (g : Fin m → Fin (2 ^ j)),
      (⋃ c : Fin m → Fin 2, dyadCube x₀ D₀ (j + 1) (childIdx j g c)) = dyadCube x₀ D₀ j g := by
    intro j g; ext x
    simp only [Set.mem_iUnion, dyadCube, Set.mem_ofPred_eq, childIdx]
    constructor
    · rintro ⟨c, hc⟩ i
      have hi := hc i
      have hstep : D₀ / (2 : ℝ) ^ (j + 1) = (D₀ / (2 : ℝ) ^ j) / 2 := by rw [pow_succ]; ring
      rw [hstep] at hi
      have hc2 : (c i).1 = 0 ∨ (c i).1 = 1 := by have := (c i).2; omega
      rcases hc2 with h0 | h1
      · rw [h0] at hi; push_cast at hi; exact ⟨by linarith [hi.1], by linarith [hi.2, hD₀_pos]⟩
      · rw [h1] at hi; push_cast at hi; exact ⟨by linarith [hi.1, hD₀_pos], by linarith [hi.2]⟩
    · intro hx
      let c : Fin m → Fin 2 := fun i =>
        if x i < x₀ i + (2 * ((g i).1 : ℝ) + 1) * (D₀ / (2 : ℝ) ^ (j + 1)) then ⟨0, by norm_num⟩ else ⟨1, by norm_num⟩
      refine ⟨c, fun i => ?_⟩
      have hi := hx i
      have hstep : D₀ / (2 : ℝ) ^ (j + 1) = (D₀ / (2 : ℝ) ^ j) / 2 := by rw [pow_succ]; ring
      dsimp only [c]
      split_ifs with hlt
      · simp only [add_zero, Nat.cast_mul, Nat.cast_ofNat]
        rw [hstep] at hlt ⊢
        exact ⟨by linarith [hi.1], by linarith [hlt]⟩
      · push Not at hlt
        simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
        rw [hstep] at hlt ⊢
        exact ⟨by linarith [hlt], by linarith [hi.2]⟩
  have hchild_inj : ∀ (j : ℕ) (g : Fin m → Fin (2 ^ j)), Function.Injective (childIdx j g) := by
    intro j g c₁ c₂ heq; ext i
    have hi := congr_arg (fun f => (f i).1) heq
    dsimp [childIdx] at hi; omega
  -- Helper: number of active level-`ℓ` cubes inside `dyadCube x₀ D₀ j g`
  let actCount : (j ℓ : ℕ) → (Fin m → Fin (2 ^ j)) → ℕ := fun j ℓ g =>
    (Finset.univ.filter fun h : Fin m → Fin (2 ^ ℓ) =>
      dyadCube x₀ D₀ ℓ h ⊆ dyadCube x₀ D₀ j g ∧ (M.carrier ∩ dyadCube x₀ D₀ ℓ h).Nonempty).card
  have hact_split : ∀ (j ℓ : ℕ) (hjl : j < ℓ) (g : Fin m → Fin (2 ^ j)),
      (∑ c : Fin m → Fin 2, actCount (j + 1) ℓ (childIdx j g c)) = actCount j ℓ g := by
    intro j ℓ hjl g
    dsimp [actCount]
    rw [← Finset.card_biUnion]
    · congr 1; ext h
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
      constructor
      · rintro ⟨c, hsub, hne⟩
        refine ⟨hsub.trans ?_, hne⟩
        rw [← hchild_cover j g]
        exact Set.subset_iUnion (fun c => dyadCube x₀ D₀ (j + 1) (childIdx j g c)) c
      · rintro ⟨hsub, hne⟩
        rcases hne with ⟨x, hxM, hxh⟩
        have hxg : x ∈ dyadCube x₀ D₀ j g := hsub hxh
        rw [← hchild_cover j g] at hxg
        rcases Set.mem_iUnion.mp hxg with ⟨c, hxc⟩
        refine ⟨c, ?_, ⟨x, hxM, hxh⟩⟩
        -- Since `j + 1 ≤ ℓ`, any level-`ℓ` dyadic cube intersecting a level-`(j+1)` cube is contained in it.
        intro y hy i
        have hstep_ratio : (2 : ℝ) ^ ℓ = (2 : ℝ) ^ (j + 1) * (2 : ℝ) ^ (ℓ - (j + 1)) := by
          rw [← pow_add, Nat.add_sub_of_le (by omega)]
        have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (ℓ - (j + 1)) := by positivity
        have hstep_pos : (0 : ℝ) < D₀ / (2 : ℝ) ^ ℓ := div_pos hD₀_pos (by positivity)
        have hstep_j1 : D₀ / (2 : ℝ) ^ (j + 1) = (2 : ℝ) ^ (ℓ - (j + 1)) * (D₀ / (2 : ℝ) ^ ℓ) := by
          rw [hstep_ratio]; field_simp [(by positivity : (2 : ℝ) ^ (j + 1) ≠ 0), hpow_pos.ne']
        have hxh_i := hxh i; have hxc_i := hxc i; have hy_i := hy i
        rw [hstep_j1] at hxc_i ⊢
        -- `((childIdx j g c i).1 : ℕ) * 2^(ℓ-(j+1)) ≤ (h i).1 < ((childIdx j g c i).1 + 1) * 2^(ℓ-(j+1))`
        have h1 : ((childIdx j g c i).1 : ℝ) * (2 : ℝ) ^ (ℓ - (j + 1)) < ((h i).1 : ℝ) + 1 := by
          nlinarith [hxh_i.2, hxc_i.1]
        have h2 : ((h i).1 : ℝ) < (((childIdx j g c i).1 : ℝ) + 1) * (2 : ℝ) ^ (ℓ - (j + 1)) := by
          nlinarith [hxh_i.1, hxc_i.2]
        have h1n : (childIdx j g c i).1 * 2 ^ (ℓ - (j + 1)) < (h i).1 + 1 := by exact_mod_cast h1
        have h2n : (h i).1 < ((childIdx j g c i).1 + 1) * 2 ^ (ℓ - (j + 1)) := by exact_mod_cast h2
        have hge : ((childIdx j g c i).1 : ℝ) * (2 : ℝ) ^ (ℓ - (j + 1)) ≤ ((h i).1 : ℝ) := by
          exact_mod_cast (by omega : (childIdx j g c i).1 * 2 ^ (ℓ - (j + 1)) ≤ (h i).1)
        have hle : ((h i).1 : ℝ) + 1 ≤ (((childIdx j g c i).1 : ℝ) + 1) * (2 : ℝ) ^ (ℓ - (j + 1)) := by
          exact_mod_cast (by omega : (h i).1 + 1 ≤ ((childIdx j g c i).1 + 1) * 2 ^ (ℓ - (j + 1)))
        exact ⟨by nlinarith [hy_i.1], by nlinarith [hy_i.2]⟩
    · intro c₁ _ c₂ _ hne
      exact Finset.disjoint_left.mpr fun h hh1 hh2 => by
        rcases (Finset.mem_filter.mp hh1).2.2 with ⟨x, _, hxh⟩
        have hx1 := (Finset.mem_filter.mp hh1).2.1 hxh
        have hx2 := (Finset.mem_filter.mp hh2).2.1 hxh
        exact Set.disjoint_left.mp (dyadCube_disjoint x₀ hD₀_pos (j + 1) (fun e => hne (hchild_inj j g e))) hx1 hx2
  -- Inductive claim on `k` with `k + j = J`: for every `g : Fin m → Fin (2 ^ j)`,
  -- we get `(cells : List (Set (Euc m) × ℕ))` and `Rem : Set (Euc m)`.
  have htree : ∀ (k j : ℕ), k + j = J → ∀ g : Fin m → Fin (2 ^ j),
      ∃ (cells : List (Set (Euc m) × ℕ)) (Rem : Set (Euc m)),
        (∀ p ∈ cells, MeasurableSet p.1) ∧
        MeasurableSet Rem ∧
        cells.Pairwise (fun p q => Disjoint p.1 q.1) ∧
        (∀ p ∈ cells, Disjoint p.1 Rem) ∧
        ((⋃ p ∈ cells, p.1) ∪ Rem = E ∩ dyadCube x₀ D₀ j g) ∧
        (∀ p ∈ cells, (M.volMeasure p.1).toReal = u) ∧
        (M.volMeasure Rem).toReal < u ∧
        (∀ p ∈ cells, j ≤ p.2 ∧ p.2 ≤ J ∧
          ∀ x ∈ p.1, ∀ y ∈ p.1, ‖x - y‖ ≤ Real.sqrt (m : ℝ) * D₀ / (2 : ℝ) ^ p.2) ∧
        (∀ ℓ : ℕ, ℓ < J → (cells.filter fun p => p.2 = ℓ).length ≤ 2 ^ m * actCount j ℓ g) := by
    intro k
    induction k with
    | zero =>
        intro j hkj g
        have hjJ : j = J := by omega
        subst hjJ
        have hEg_meas : MeasurableSet (E ∩ dyadCube x₀ D₀ J g) :=
          hE_meas.inter (measurableSet_dyadCube x₀ D₀ J g)
        rcases exists_peel_unit_cells M hd hEg_meas (Set.inter_subset_left.trans hE_sub) hu_pos with
          ⟨n, S, Rem, hS_meas, hRem_meas, hS_disj, hSR_disj, hcov, hS_vol, hRem_lt⟩
        let cells : List (Set (Euc m) × ℕ) := (List.finRange n).map fun i => (S i, J)
        refine ⟨cells, Rem, ?_, hRem_meas, ?_, ?_, ?_, ?_, hRem_lt, ?_, ?_⟩
        · intro p hp; rcases List.mem_map.mp hp with ⟨i, _, rfl⟩; exact hS_meas i
        · rw [List.pairwise_map]
          exact (List.nodup_finRange n).imp fun hij => hS_disj hij
        · intro p hp; rcases List.mem_map.mp hp with ⟨i, _, rfl⟩; exact hSR_disj i
        · rw [← hcov]; congr 1; ext x
          simp only [Set.mem_iUnion, cells, List.mem_map, List.mem_finRange, true_and]
          exact ⟨fun ⟨_, ⟨i, rfl⟩, hx⟩ => ⟨i, hx⟩, fun ⟨i, hx⟩ => ⟨(S i, J), ⟨i, rfl⟩, hx⟩⟩
        · intro p hp; rcases List.mem_map.mp hp with ⟨i, _, rfl⟩; exact hS_vol i
        · intro p hp; rcases List.mem_map.mp hp with ⟨i, _, rfl⟩
          refine ⟨le_rfl, le_rfl, fun x hx y hy => ?_⟩
          have hsub : S i ⊆ E ∩ dyadCube x₀ D₀ J g := by
            rw [← hcov]; exact (Set.subset_iUnion S i).trans Set.subset_union_left
          exact dyadCube_diam x₀ hD₀_pos J g (hsub hx).2 (hsub hy).2
        · intro ℓ hℓ
          have hnil : cells.filter (fun p => p.2 = ℓ) = [] := by
            rw [List.filter_eq_nil_iff]
            intro p hp; rcases List.mem_map.mp hp with ⟨i, _, rfl⟩
            have hne : J ≠ ℓ := by omega
            simp [hne]
          rw [hnil, List.length_nil]; exact Nat.zero_le _
    | succ k ih =>
        intro j hkj g
        -- Apply IH to all `2^m` children `c : Fin m → Fin 2`
        have hchild_ex : ∀ c : Fin m → Fin 2,
            ∃ (cells : List (Set (Euc m) × ℕ)) (Rem : Set (Euc m)),
              (∀ p ∈ cells, MeasurableSet p.1) ∧
              MeasurableSet Rem ∧
              cells.Pairwise (fun p q => Disjoint p.1 q.1) ∧
              (∀ p ∈ cells, Disjoint p.1 Rem) ∧
              ((⋃ p ∈ cells, p.1) ∪ Rem = E ∩ dyadCube x₀ D₀ (j + 1) (childIdx j g c)) ∧
              (∀ p ∈ cells, (M.volMeasure p.1).toReal = u) ∧
              (M.volMeasure Rem).toReal < u ∧
              (∀ p ∈ cells, j + 1 ≤ p.2 ∧ p.2 ≤ J ∧
                ∀ x ∈ p.1, ∀ y ∈ p.1, ‖x - y‖ ≤ Real.sqrt (m : ℝ) * D₀ / (2 : ℝ) ^ p.2) ∧
              (∀ ℓ : ℕ, ℓ < J → (cells.filter fun p => p.2 = ℓ).length ≤ 2 ^ m * actCount (j + 1) ℓ (childIdx j g c)) :=
          fun c => ih (j + 1) (by omega) (childIdx j g c)
        choose cCells cRem hcMeas hcRemMeas hcPair hcDisjR hcCov hcVol hcRemLt hcDiam hcCnt using hchild_ex
        -- Union of child remainders `Urem ⊆ E ∩ dyadCube x₀ D₀ j g`
        let Urem : Set (Euc m) := ⋃ c : Fin m → Fin 2, cRem c
        have hUrem_meas : MeasurableSet Urem := MeasurableSet.iUnion hcRemMeas
        have hcRem_sub : ∀ c, cRem c ⊆ E ∩ dyadCube x₀ D₀ (j + 1) (childIdx j g c) := fun c => by
          rw [← hcCov c]; exact Set.subset_union_right
        have hcCell_sub : ∀ c, ∀ p ∈ cCells c, p.1 ⊆ E ∩ dyadCube x₀ D₀ (j + 1) (childIdx j g c) := fun c p hp => by
          rw [← hcCov c]
          exact (Set.subset_biUnion_of_mem (u := fun q : Set (Euc m) × ℕ => q.1) hp).trans Set.subset_union_left
        have hUrem_sub_g : Urem ⊆ E ∩ dyadCube x₀ D₀ j g := by
          intro x hx; rcases Set.mem_iUnion.mp hx with ⟨c, hxc⟩
          have h1 := hcRem_sub c hxc
          refine ⟨h1.1, ?_⟩
          rw [← hchild_cover j g]; exact Set.mem_iUnion.mpr ⟨c, h1.2⟩
        -- Peel unit cells from `Urem` at level `j`
        rcases exists_peel_unit_cells M hd hUrem_meas ((hUrem_sub_g.trans Set.inter_subset_left).trans hE_sub) hu_pos with
          ⟨nNew, Snew, Rem, hSnew_meas, hRem_meas, hSnew_disj, hSnew_R, hUrem_cov, hSnew_vol, hRem_lt⟩
        -- How many cells were peeled at level `j`? At most `2^m * actCount j j g`.
        have hnNew_le : nNew ≤ 2 ^ m * actCount j j g := by
          by_cases hact : (M.carrier ∩ dyadCube x₀ D₀ j g).Nonempty
          · have hact_ge1 : 1 ≤ actCount j j g := by
              dsimp [actCount]
              exact Finset.card_pos.mpr ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Set.Subset.rfl, hact⟩⟩
            -- `M.volMeasure Urem = ∑ c, M.volMeasure (cRem c) < 2^m * u`, while `nNew * u ≤ vol(Urem)`
            have hUrem_le : (M.volMeasure Urem).toReal < (2 : ℝ) ^ m * u := by
              have hle : M.volMeasure Urem ≤ ∑ c : Fin m → Fin 2, M.volMeasure (cRem c) :=
                measure_iUnion_fintype_le _ _
              have h1 : (M.volMeasure Urem).toReal ≤ ∑ c : Fin m → Fin 2, (M.volMeasure (cRem c)).toReal := by
                rw [← ENNReal.toReal_sum (fun c _ => measure_ne_top M.volMeasure _)]
                exact ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun c _ => measure_ne_top M.volMeasure _) hle
              have h2 : ∑ c : Fin m → Fin 2, (M.volMeasure (cRem c)).toReal <
                  ∑ _c : Fin m → Fin 2, u :=
                Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun c _ => hcRemLt c
              have h3 : (∑ _c : Fin m → Fin 2, u) = (2 : ℝ) ^ m * u := by
                simp [Finset.sum_const, Fintype.card_fin]
              linarith
            have hnNew_u : (nNew : ℝ) * u ≤ (M.volMeasure Urem).toReal := by
              have hsub : (⋃ i : Fin nNew, Snew i) ⊆ Urem := by
                rw [← hUrem_cov]; exact Set.subset_union_left
              have hvol_u : (M.volMeasure (⋃ i : Fin nNew, Snew i)).toReal = (nNew : ℝ) * u := by
                have hbu : (⋃ i : Fin nNew, Snew i) = ⋃ i ∈ (Finset.univ : Finset (Fin nNew)), Snew i := by simp
                rw [hbu, measure_biUnion_finset (fun i _ j _ hij => hSnew_disj hij) (fun i _ => hSnew_meas i),
                  ENNReal.toReal_sum (fun _ _ => measure_ne_top M.volMeasure _)]
                simp [hSnew_vol]
              rw [← hvol_u]
              exact ENNReal.toReal_mono (measure_ne_top M.volMeasure _) (measure_mono hsub)
            have hn_lt : (nNew : ℝ) < (2 : ℝ) ^ m := by nlinarith
            have hn_le : nNew ≤ 2 ^ m := Nat.le_of_lt (by exact_mod_cast hn_lt)
            calc nNew ≤ 2 ^ m := hn_le
              _ = 2 ^ m * 1 := (mul_one _).symm
              _ ≤ 2 ^ m * actCount j j g := Nat.mul_le_mul_left _ hact_ge1
          · -- `M.carrier ∩ dyadCube = ∅`, so `Urem = ∅`, so `nNew = 0`.
            have hUrem_empty : Urem = ∅ := by
              ext x; simp only [Set.mem_empty_iff_false, iff_false]
              intro hx; exact hact ⟨x, hE_sub (hUrem_sub_g hx).1, (hUrem_sub_g hx).2⟩
            have hn0 : nNew = 0 := by
              by_contra hne
              have hi0 : 0 < nNew := Nat.pos_of_ne_zero hne
              have hsub : Snew ⟨0, hi0⟩ ⊆ Urem := by
                rw [← hUrem_cov]; exact (Set.subset_iUnion Snew ⟨0, hi0⟩).trans Set.subset_union_left
              rw [hUrem_empty, Set.subset_empty_iff] at hsub
              have := hSnew_vol ⟨0, hi0⟩
              rw [hsub, measure_empty, ENNReal.toReal_zero] at this
              linarith
            rw [hn0]; exact Nat.zero_le _
        -- Concatenate `newCells ++ (child cells across all c)`
        let newCells : List (Set (Euc m) × ℕ) := (List.finRange nNew).map fun i => (Snew i, j)
        let cList : List (Fin m → Fin 2) := Finset.univ.toList
        let childCells : List (Set (Euc m) × ℕ) := cList.flatMap cCells
        let cells : List (Set (Euc m) × ℕ) := newCells ++ childCells
        have hSnew_sub_Urem : ∀ i, Snew i ⊆ Urem := fun i => by
          rw [← hUrem_cov]; exact (Set.subset_iUnion Snew i).trans Set.subset_union_left
        have hRem_sub_Urem : Rem ⊆ Urem := by rw [← hUrem_cov]; exact Set.subset_union_right
        have hchild_disj : ∀ c₁ c₂, c₁ ≠ c₂ →
            Disjoint (dyadCube x₀ D₀ (j + 1) (childIdx j g c₁))
              (dyadCube x₀ D₀ (j + 1) (childIdx j g c₂)) := fun c₁ c₂ hne =>
          dyadCube_disjoint x₀ hD₀_pos (j + 1) (fun e => hne (hchild_inj j g e))
        have hdisj_Urem_child : ∀ c, ∀ p ∈ cCells c, Disjoint Urem p.1 := fun c p hp => by
          rw [Set.disjoint_left]
          intro x hxU hxp
          rcases Set.mem_iUnion.mp hxU with ⟨c', hxc'⟩
          by_cases hcc : c' = c
          · subst hcc; exact Set.disjoint_left.mp (hcDisjR c' p hp) hxp hxc'
          · exact Set.disjoint_left.mp (hchild_disj c' c hcc) (hcRem_sub c' hxc').2 (hcCell_sub c p hp hxp).2
        refine ⟨cells, Rem, ?_, hRem_meas, ?_, ?_, ?_, ?_, hRem_lt, ?_, ?_⟩
        · intro p hp
          rcases List.mem_append.mp hp with hp1 | hp2
          · rcases List.mem_map.mp hp1 with ⟨i, _, rfl⟩; exact hSnew_meas i
          · rcases List.mem_flatMap.mp hp2 with ⟨c, _, hpc⟩; exact hcMeas c p hpc
        · rw [List.pairwise_append]
          refine ⟨?_, ?_, ?_⟩
          · rw [List.pairwise_map]; exact (List.nodup_finRange nNew).imp fun hij => hSnew_disj hij
          · rw [List.pairwise_flatMap]
            refine ⟨fun c _ => hcPair c, ?_⟩
            exact (Finset.nodup_toList Finset.univ).imp fun {c₁ c₂} hne p hp q hq =>
              (hchild_disj c₁ c₂ hne).mono ((hcCell_sub c₁ p hp).trans Set.inter_subset_right)
                ((hcCell_sub c₂ q hq).trans Set.inter_subset_right)
          · intro p hp q hq
            rcases List.mem_map.mp hp with ⟨i, _, rfl⟩
            rcases List.mem_flatMap.mp hq with ⟨c, _, hqc⟩
            exact (hdisj_Urem_child c q hqc).mono_left (hSnew_sub_Urem i)
        · intro p hp
          rcases List.mem_append.mp hp with hp1 | hp2
          · rcases List.mem_map.mp hp1 with ⟨i, _, rfl⟩; exact hSnew_R i
          · rcases List.mem_flatMap.mp hp2 with ⟨c, _, hpc⟩
            exact (hdisj_Urem_child c p hpc).symm.mono_right hRem_sub_Urem
        · ext x
          simp only [Set.mem_union, Set.mem_iUnion, cells, List.mem_append, newCells, childCells,
            List.mem_map, List.mem_finRange, true_and, List.mem_flatMap, cList, Finset.mem_toList,
            Finset.mem_univ]
          constructor
          · rintro (⟨p, ⟨i, rfl⟩ | ⟨c, hpc⟩, hxp⟩ | hxR)
            · exact hUrem_sub_g (hSnew_sub_Urem i hxp)
            · have h1 := hcCell_sub c p hpc hxp
              refine ⟨h1.1, ?_⟩
              rw [← hchild_cover j g]; exact Set.mem_iUnion.mpr ⟨c, h1.2⟩
            · exact hUrem_sub_g (hRem_sub_Urem hxR)
          · intro ⟨hxE, hxg⟩
            rw [← hchild_cover j g] at hxg
            rcases Set.mem_iUnion.mp hxg with ⟨c, hxc⟩
            have hx_child : x ∈ E ∩ dyadCube x₀ D₀ (j + 1) (childIdx j g c) := ⟨hxE, hxc⟩
            rw [← hcCov c] at hx_child
            rcases hx_child with hxC | hxR
            · rcases Set.mem_iUnion₂.mp hxC with ⟨p, hpc, hxp⟩
              exact Or.inl ⟨p, Or.inr ⟨c, hpc⟩, hxp⟩
            · have hxU : x ∈ Urem := Set.mem_iUnion.mpr ⟨c, hxR⟩
              rw [← hUrem_cov] at hxU
              rcases hxU with hxS | hxRem
              · rcases Set.mem_iUnion.mp hxS with ⟨i, hxi⟩
                exact Or.inl ⟨(Snew i, j), Or.inl ⟨i, rfl⟩, hxi⟩
              · exact Or.inr hxRem
        · intro p hp
          rcases List.mem_append.mp hp with hp1 | hp2
          · rcases List.mem_map.mp hp1 with ⟨i, _, rfl⟩; exact hSnew_vol i
          · rcases List.mem_flatMap.mp hp2 with ⟨c, _, hpc⟩; exact hcVol c p hpc
        · intro p hp
          rcases List.mem_append.mp hp with hp1 | hp2
          · rcases List.mem_map.mp hp1 with ⟨i, _, rfl⟩
            refine ⟨le_rfl, by omega, fun x hx y hy =>
              dyadCube_diam x₀ hD₀_pos j g (hUrem_sub_g (hSnew_sub_Urem i hx)).2
                (hUrem_sub_g (hSnew_sub_Urem i hy)).2⟩
          · rcases List.mem_flatMap.mp hp2 with ⟨c, _, hpc⟩
            have hd' := hcDiam c p hpc
            exact ⟨by omega, hd'.2.1, hd'.2.2⟩
        · intro ℓ hℓ
          dsimp only [cells]
          rw [List.filter_append, List.length_append]
          by_cases hlj : ℓ = j
          · subst hlj
            have hnew_len : (newCells.filter fun p => p.2 = ℓ).length = nNew := by
              dsimp [newCells]
              rw [List.filter_eq_self.mpr (fun p hp => by rcases List.mem_map.mp hp with ⟨i, _, rfl⟩; simp),
                List.length_map, List.length_finRange]
            have hch_nil : childCells.filter (fun p => p.2 = ℓ) = [] := by
              rw [List.filter_eq_nil_iff]
              intro p hp
              rcases List.mem_flatMap.mp hp with ⟨c, _, hpc⟩
              have hge := (hcDiam c p hpc).1
              have hne : p.2 ≠ ℓ := by omega
              simp [hne]
            rw [hnew_len, hch_nil, List.length_nil, add_zero]
            exact hnNew_le
          · have hnew_nil : newCells.filter (fun p => p.2 = ℓ) = [] := by
              rw [List.filter_eq_nil_iff]
              intro p hp; rcases List.mem_map.mp hp with ⟨i, _, rfl⟩
              simp [Ne.symm hlj]
            rw [hnew_nil, List.length_nil, zero_add]
            by_cases hgt : j < ℓ
            · have hsum_len : (childCells.filter fun p => p.2 = ℓ).length =
                  ∑ c : Fin m → Fin 2, ((cCells c).filter fun p => p.2 = ℓ).length := by
                dsimp [childCells, cList]
                rw [List.filter_flatMap, List.length_flatMap,
                  ← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
                rfl
              rw [hsum_len]
              calc ∑ c : Fin m → Fin 2, ((cCells c).filter fun p => p.2 = ℓ).length
                  ≤ ∑ c : Fin m → Fin 2, 2 ^ m * actCount (j + 1) ℓ (childIdx j g c) :=
                    Finset.sum_le_sum fun c _ => hcCnt c ℓ hℓ
                _ = 2 ^ m * ∑ c : Fin m → Fin 2, actCount (j + 1) ℓ (childIdx j g c) :=
                    (Finset.mul_sum _ _ _).symm
                _ = 2 ^ m * actCount j ℓ g := by rw [hact_split j ℓ hgt g]
            · -- `ℓ < j`: no child cell has level `ℓ < j < j + 1`
              have hch_nil : childCells.filter (fun p => p.2 = ℓ) = [] := by
                rw [List.filter_eq_nil_iff]
                intro p hp
                rcases List.mem_flatMap.mp hp with ⟨c, _, hpc⟩
                have hge := (hcDiam c p hpc).1
                have hne : p.2 ≠ ℓ := by omega
                simp [hne]
              rw [hch_nil, List.length_nil]; exact Nat.zero_le _
  -- Apply `htree` at the root `k = J, j = 0, g = fun _ => 0`
  let g0 : Fin m → Fin (2 ^ 0) := fun _ => ⟨0, by norm_num⟩
  rcases htree J 0 (Nat.add_zero J) g0 with
    ⟨cells, Rem, hC_meas, hRem_meas, hC_pair, hC_disjR, hC_cov, hC_vol, hRem_lt, hC_diam, hC_cnt⟩
  have hroot_eq : E ∩ dyadCube x₀ D₀ 0 g0 = E := by
    refine Set.inter_eq_left.mpr (hE_sub.trans hcover)
  rw [hroot_eq] at hC_cov
  -- Total mass of `E` is `m_res * u` and each cell has mass `u`, while `Rem` has mass `< u`,
  -- so `cells.length = m_res`.
  have hlen_eq : cells.length = m_res := by
    have hdisj_fin : Pairwise (fun i j : Fin cells.length => Disjoint (cells[i.1]).1 (cells[j.1]).1) := by
      intro i j hij
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
      · exact List.pairwise_iff_getElem.mp hC_pair i.1 j.1 i.2 j.2 hlt
      · exact (List.pairwise_iff_getElem.mp hC_pair j.1 i.1 j.2 i.2 hgt).symm
    have hunion_eq : (⋃ p ∈ cells, p.1) = ⋃ i : Fin cells.length, (cells[i.1]).1 := by
      ext x; simp only [Set.mem_iUnion]
      constructor
      · rintro ⟨p, hp, hxp⟩
        rcases List.mem_iff_getElem.mp hp with ⟨k, hk, rfl⟩
        exact ⟨⟨k, hk⟩, hxp⟩
      · rintro ⟨i, hxi⟩
        exact ⟨cells[i.1], List.getElem_mem i.2, hxi⟩
    have hdisj_UR : Disjoint (⋃ i : Fin cells.length, (cells[i.1]).1) Rem := by
      rw [Set.disjoint_iUnion_left]
      intro i; exact hC_disjR _ (List.getElem_mem i.2)
    have hsum_vol : (M.volMeasure E).toReal = (cells.length : ℝ) * u + (M.volMeasure Rem).toReal := by
      have hbu : (⋃ i : Fin cells.length, (cells[i.1]).1) =
          ⋃ i ∈ (Finset.univ : Finset (Fin cells.length)), (cells[i.1]).1 := by simp
      rw [← hC_cov, hunion_eq, measure_union hdisj_UR hRem_meas,
        ENNReal.toReal_add (measure_ne_top M.volMeasure _) (measure_ne_top M.volMeasure _),
        hbu, measure_biUnion_finset (fun i _ j _ hij => hdisj_fin hij)
          (fun i _ => hC_meas _ (List.getElem_mem i.2)),
        ENNReal.toReal_sum (fun _ _ => measure_ne_top M.volMeasure _)]
      have heach : ∀ i : Fin cells.length, (M.volMeasure (cells[i.1]).1).toReal = u :=
        fun i => hC_vol _ (List.getElem_mem i.2)
      simp [heach]
    rw [hE_vol] at hsum_vol
    have hRem_nn : 0 ≤ (M.volMeasure Rem).toReal := ENNReal.toReal_nonneg
    have h1 : (cells.length : ℝ) ≤ (m_res : ℝ) := by nlinarith
    have h2 : (m_res : ℝ) < (cells.length : ℝ) + 1 := by nlinarith
    have h1n : cells.length ≤ m_res := by exact_mod_cast h1
    have h2n : m_res < cells.length + 1 := by exact_mod_cast h2
    omega
  -- Package `S : Fin m_res → Set (Euc m)` and `diam : Fin m_res → ℝ`
  let idx : Fin m_res → Fin cells.length := fun j => ⟨j.1, hlen_eq ▸ j.2⟩
  let S : Fin m_res → Set (Euc m) := fun j => (cells[(idx j).1]).1
  let lvl : Fin m_res → ℕ := fun j => (cells[(idx j).1]).2
  let diam : Fin m_res → ℝ := fun j => Real.sqrt (m : ℝ) * D₀ / (2 : ℝ) ^ (lvl j)
  refine ⟨S, diam, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j; exact hC_meas _ (List.getElem_mem (idx j).2)
  · intro j; rw [← hC_cov]
    exact (Set.subset_biUnion_of_mem (u := fun q : Set (Euc m) × ℕ => q.1) (List.getElem_mem (idx j).2)).trans Set.subset_union_left
  · intro i j hij
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · exact List.pairwise_iff_getElem.mp hC_pair (idx i).1 (idx j).1 (idx i).2 (idx j).2 hlt
    · exact (List.pairwise_iff_getElem.mp hC_pair (idx j).1 (idx i).1 (idx j).2 (idx i).2 hgt).symm
  · intro j; exact hC_vol _ (List.getElem_mem (idx j).2)
  · intro j; dsimp [diam]; positivity
  · intro j x hx y hy; exact (hC_diam _ (List.getElem_mem (idx j).2)).2.2 x hx y hy
  · -- Diameter moment bound for any `a ∈ (0, 2)`
    intro a ha0 ha2
    have hda : 0 < (d : ℝ) - a := by
      have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      linarith
    -- Count of cells at level `ℓ`: `cCnt ℓ ≤ 2^m * C_cov * 2^(ℓ * d)` for `ℓ < J`
    let cCnt : ℕ → ℕ := fun ℓ => (Finset.univ.filter fun j : Fin m_res => lvl j = ℓ).card
    have hcCnt_le_list : ∀ ℓ : ℕ, cCnt ℓ ≤ (cells.filter fun p => p.2 = ℓ).length := by
      intro ℓ
      have heq : (cells.filter fun p => p.2 = ℓ).length =
          ((List.finRange cells.length).filter fun i => (cells[i.1]).2 = ℓ).length := by
        have h1 : cells = (List.finRange cells.length).map fun i => cells[i.1] := by
          refine List.ext_getElem (by simp) fun n hn1 hn2 => by simp
        conv_lhs => rw [h1, List.filter_map, List.length_map]
        rfl
      rw [heq]
      dsimp [cCnt]
      have hcard_eq : (Finset.univ.filter fun j : Fin m_res => lvl j = ℓ).card =
          (Finset.univ.filter fun i : Fin cells.length => (cells[i.1]).2 = ℓ).card := by
        refine Finset.card_bij (fun j _ => idx j) ?_ ?_ ?_
        · intro j hj; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
        · intro j₁ _ j₂ _ h; exact Fin.ext (congr_arg (fun x : Fin cells.length => x.1) h)
        · intro i hi
          exact ⟨⟨i.1, hlen_eq ▸ i.2⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩, Fin.ext rfl⟩
      rw [hcard_eq, ← Finset.length_toList]
      have hsub : (Finset.univ.filter fun i : Fin cells.length => (cells[i.1]).2 = ℓ).toList ⊆
          (List.finRange cells.length).filter fun i => (cells[i.1]).2 = ℓ := by
        intro i hi
        rw [Finset.mem_toList, Finset.mem_filter] at hi
        exact List.mem_filter.mpr ⟨List.mem_finRange i, by simp [hi.2]⟩
      exact List.Perm.length_eq (List.perm_of_nodup_nodup_toFinset_eq
        (Finset.nodup_toList _) ((List.nodup_finRange _).filter _) (by
          ext i; simp only [List.mem_toFinset, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ,
            true_and, List.mem_filter, List.mem_finRange, decide_eq_true_eq])) |>.le
    have hcCnt_ahlfors : ∀ ℓ : ℕ, ℓ < J → (cCnt ℓ : ℝ) ≤ (2 : ℝ) ^ m * C_cov * (2 : ℝ) ^ (ℓ * d) := by
      intro ℓ hℓ
      have h1 : cCnt ℓ ≤ 2 ^ m * actCount 0 ℓ g0 := (hcCnt_le_list ℓ).trans (hC_cnt ℓ hℓ)
      have h2 : actCount 0 ℓ g0 ≤
          (Finset.univ.filter fun h : Fin m → Fin (2 ^ ℓ) => (M.carrier ∩ dyadCube x₀ D₀ ℓ h).Nonempty).card :=
        Finset.card_le_card fun h hh =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hh).2.2⟩
      have h12 : (cCnt ℓ : ℝ) ≤ (2 : ℝ) ^ m *
          ((Finset.univ.filter fun h : Fin m → Fin (2 ^ ℓ) =>
            (M.carrier ∩ dyadCube x₀ D₀ ℓ h).Nonempty).card : ℝ) := by
        exact_mod_cast h1.trans (Nat.mul_le_mul_left _ h2)
      calc (cCnt ℓ : ℝ)
          ≤ (2 : ℝ) ^ m * _ := h12
        _ ≤ (2 : ℝ) ^ m * (C_cov * (2 : ℝ) ^ (ℓ * d)) := mul_le_mul_of_nonneg_left (hact_le ℓ) (by positivity)
        _ = (2 : ℝ) ^ m * C_cov * (2 : ℝ) ^ (ℓ * d) := by ring
    -- Group `∑ j, (R * diam j)^a` by level `ℓ ∈ Finset.range (J + 1)`
    have hdiam_le : ∀ j : Fin m_res,
        (R * diam j) ^ a ≤ (Real.sqrt (m : ℝ) * D₀) ^ a * ((2 : ℝ) ^ (J - lvl j)) ^ a := by
      intro j
      have hlj : lvl j ≤ J := (hC_diam _ (List.getElem_mem (idx j).2)).2.1
      have h1 : R * diam j ≤ Real.sqrt (m : ℝ) * D₀ * (2 : ℝ) ^ (J - lvl j) := by
        dsimp [diam]
        have hpow : (2 : ℝ) ^ J / (2 : ℝ) ^ (lvl j) = (2 : ℝ) ^ (J - lvl j) := by
          rw [div_eq_mul_inv, ← pow_sub₀ (2 : ℝ) (by norm_num) hlj]
        calc R * (Real.sqrt (m : ℝ) * D₀ / (2 : ℝ) ^ (lvl j))
            ≤ (2 : ℝ) ^ J * (Real.sqrt (m : ℝ) * D₀ / (2 : ℝ) ^ (lvl j)) :=
              mul_le_mul_of_nonneg_right hR_le_2J (by positivity)
          _ = Real.sqrt (m : ℝ) * D₀ * ((2 : ℝ) ^ J / (2 : ℝ) ^ (lvl j)) := by ring
          _ = Real.sqrt (m : ℝ) * D₀ * (2 : ℝ) ^ (J - lvl j) := by rw [hpow]
      calc (R * diam j) ^ a
          ≤ (Real.sqrt (m : ℝ) * D₀ * (2 : ℝ) ^ (J - lvl j)) ^ a :=
            Real.rpow_le_rpow (by dsimp [diam]; positivity) h1 ha0.le
        _ = (Real.sqrt (m : ℝ) * D₀) ^ a * ((2 : ℝ) ^ (J - lvl j)) ^ a :=
            Real.mul_rpow (by positivity) (by positivity)
    have hgroup : ∑ j : Fin m_res, ((2 : ℝ) ^ (J - lvl j)) ^ a =
        ∑ ℓ ∈ Finset.range (J + 1), (cCnt ℓ : ℝ) * ((2 : ℝ) ^ (J - ℓ)) ^ a := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := lvl) (t := Finset.range (J + 1))
        (fun j _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (hC_diam _ (List.getElem_mem (idx j).2)).2.1))]
      refine Finset.sum_congr rfl fun ℓ _ => ?_
      rw [Finset.sum_congr rfl (fun j hj => by rw [(Finset.mem_filter.mp hj).2]),
        Finset.sum_const, nsmul_eq_mul]
    -- Split `ℓ ∈ range (J + 1)` at `k₀ = Nat.ceil ((J : ℝ) / d)` (i.e. `J - ℓ > k₀` vs `J - ℓ ≤ k₀`)
    let k₀ : ℕ := Nat.ceil ((J : ℝ) / (d : ℝ))
    have hk₀_ge : (J : ℝ) / (d : ℝ) ≤ (k₀ : ℝ) := Nat.le_ceil _
    have hk₀_le : (k₀ : ℝ) ≤ (J : ℝ) / (d : ℝ) + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    -- Large cubes `J - ℓ > k₀` (so `ℓ < J`, and the Ahlfors bound applies)
    let Sbig := (Finset.range (J + 1)).filter fun ℓ => k₀ < J - ℓ
    let Ssmall := (Finset.range (J + 1)).filter fun ℓ => ¬(k₀ < J - ℓ)
    have hsplit_sum : ∑ ℓ ∈ Finset.range (J + 1), (cCnt ℓ : ℝ) * ((2 : ℝ) ^ (J - ℓ)) ^ a =
        (∑ ℓ ∈ Sbig, (cCnt ℓ : ℝ) * ((2 : ℝ) ^ (J - ℓ)) ^ a) +
        (∑ ℓ ∈ Ssmall, (cCnt ℓ : ℝ) * ((2 : ℝ) ^ (J - ℓ)) ^ a) :=
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    have hN_eq_ARd : (N : ℝ) = M.vol * R ^ d := by
      have h1 := microScale_rpow_d M.vol_pos hd_pos (by omega : 0 < N)
      rw [Real.rpow_natCast] at h1
      dsimp [R]; rw [h1]; field_simp [M.vol_pos.ne']
    -- Bound for `Sbig`: geometric series with ratio `2^(-(d - a)) < 1`
    have hbig_le : (1 / (N : ℝ)) * ∑ ℓ ∈ Sbig, (cCnt ℓ : ℝ) * ((2 : ℝ) ^ (J - ℓ)) ^ a ≤
        ((2 : ℝ) ^ m * C_cov / M.vol) * (4 : ℝ) ^ d * (1 / (1 - (2 : ℝ) ^ (-((d : ℝ) - a)))) *
          R ^ (a / (d : ℝ) - 1) := by
      have hterm : ∀ ℓ ∈ Sbig,
          (cCnt ℓ : ℝ) * ((2 : ℝ) ^ (J - ℓ)) ^ a ≤
            ((2 : ℝ) ^ m * C_cov) * (2 : ℝ) ^ (J * d) * ((2 : ℝ) ^ (-((d : ℝ) - a))) ^ (J - ℓ) := by
        intro ℓ hℓ
        have hltJ : ℓ < J := by have := (Finset.mem_filter.mp hℓ).2; omega
        have h1 := hcCnt_ahlfors ℓ hltJ
        have hpow_eq : (2 : ℝ) ^ (ℓ * d) * ((2 : ℝ) ^ (J - ℓ)) ^ a =
            (2 : ℝ) ^ (J * d) * ((2 : ℝ) ^ (-((d : ℝ) - a))) ^ (J - ℓ) := by
          rw [← Real.rpow_natCast (2 : ℝ) (ℓ * d), ← Real.rpow_natCast (2 : ℝ) (J - ℓ),
            ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num),
            ← Real.rpow_natCast (2 : ℝ) (J * d), ← Real.rpow_natCast ((2 : ℝ) ^ (-((d : ℝ) - a))) (J - ℓ),
            ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
          congr 1
          have hsub_cast : ((J - ℓ : ℕ) : ℝ) = (J : ℝ) - (ℓ : ℝ) := Nat.cast_sub hltJ.le
          push_cast; rw [hsub_cast]; ring
        calc (cCnt ℓ : ℝ) * ((2 : ℝ) ^ (J - ℓ)) ^ a
            ≤ ((2 : ℝ) ^ m * C_cov * (2 : ℝ) ^ (ℓ * d)) * ((2 : ℝ) ^ (J - ℓ)) ^ a :=
              mul_le_mul_of_nonneg_right h1 (by positivity)
          _ = ((2 : ℝ) ^ m * C_cov) * ((2 : ℝ) ^ (ℓ * d) * ((2 : ℝ) ^ (J - ℓ)) ^ a) := by ring
          _ = ((2 : ℝ) ^ m * C_cov) * ((2 : ℝ) ^ (J * d) * ((2 : ℝ) ^ (-((d : ℝ) - a))) ^ (J - ℓ)) := by rw [hpow_eq]
          _ = _ := by ring
      let q : ℝ := (2 : ℝ) ^ (-((d : ℝ) - a))
      have hq_pos : 0 < q := Real.rpow_pos_of_pos (by norm_num) _
      have hq_lt1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
      have hgeom : ∑ ℓ ∈ Sbig, q ^ (J - ℓ) ≤ q ^ k₀ * (1 / (1 - q)) := by
        -- Reindex by `r = J - ℓ - k₀ ≥ 1`
        have hinj : ∀ ℓ₁ ∈ Sbig, ∀ ℓ₂ ∈ Sbig, J - ℓ₁ = J - ℓ₂ → ℓ₁ = ℓ₂ := fun ℓ₁ h1 ℓ₂ h2 heq => by
          have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
        have hsum_le : ∑ ℓ ∈ Sbig, q ^ (J - ℓ) ≤ ∑ r ∈ Finset.range (J + 1), q ^ (k₀ + r) := by
          calc ∑ ℓ ∈ Sbig, q ^ (J - ℓ)
              = ∑ r ∈ Sbig.image (fun ℓ => J - ℓ - k₀), q ^ (k₀ + r) := by
                rw [Finset.sum_image (fun ℓ₁ h1 ℓ₂ h2 heq => by
                  have h1' := (Finset.mem_filter.mp h1).2; have h2' := (Finset.mem_filter.mp h2).2; omega)]
                refine Finset.sum_congr rfl fun ℓ hℓ => ?_
                have h1' := (Finset.mem_filter.mp hℓ).2
                congr 1; omega
            _ ≤ ∑ r ∈ Finset.range (J + 1), q ^ (k₀ + r) :=
                Finset.sum_le_sum_of_subset_of_nonneg (fun r hr => by
                  rcases Finset.mem_image.mp hr with ⟨ℓ, hℓ, rfl⟩
                  exact Finset.mem_range.mpr (by omega)) (fun _ _ _ => pow_nonneg hq_pos.le _)
        have hfact : ∑ r ∈ Finset.range (J + 1), q ^ (k₀ + r) = q ^ k₀ * ∑ r ∈ Finset.range (J + 1), q ^ r := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => pow_add q k₀ r
        have hgeom_fin : ∑ r ∈ Finset.range (J + 1), q ^ r ≤ 1 / (1 - q) := by
          rw [geom_sum_eq hq_lt1.ne, one_div]
          have h1 : 0 < 1 - q := by linarith
          have h2 : 1 - q ^ (J + 1) ≤ 1 := by linarith [pow_nonneg hq_pos.le (J + 1)]
          rw [← neg_div_neg_eq, neg_sub, neg_sub, div_le_iff₀ h1, inv_mul_cancel₀ h1.ne']
          exact h2
        calc ∑ ℓ ∈ Sbig, q ^ (J - ℓ)
            ≤ q ^ k₀ * ∑ r ∈ Finset.range (J + 1), q ^ r := by rw [← hfact]; exact hsum_le
          _ ≤ q ^ k₀ * (1 / (1 - q)) := mul_le_mul_of_nonneg_left hgeom_fin (pow_nonneg hq_pos.le _)
      have hqk₀_le : q ^ k₀ ≤ R ^ (a / (d : ℝ) - 1) := by
        dsimp [q]
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        have hexp_le : -((d : ℝ) - a) * (k₀ : ℝ) ≤ (a / (d : ℝ) - 1) * (J : ℝ) := by
          have h1 : (a / (d : ℝ) - 1) * (J : ℝ) = -((d : ℝ) - a) * ((J : ℝ) / (d : ℝ)) := by
            have hdne : (d : ℝ) ≠ 0 := by exact_mod_cast hd_pos.ne'
            field_simp [hdne]; ring
          rw [h1]; nlinarith [hk₀_ge, hda]
        calc (2 : ℝ) ^ (-((d : ℝ) - a) * (k₀ : ℝ))
            ≤ (2 : ℝ) ^ ((a / (d : ℝ) - 1) * (J : ℝ)) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
          _ = ((2 : ℝ) ^ J) ^ (a / (d : ℝ) - 1) := by
              rw [← Real.rpow_natCast (2 : ℝ) J, ← Real.rpow_mul (by norm_num), mul_comm]
          _ ≤ R ^ (a / (d : ℝ) - 1) := by
              have hd_pos' : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
              have hneg : a / (d : ℝ) - 1 ≤ 0 := by
                have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
                rw [sub_nonpos, div_le_one hd_pos']; linarith
              exact Real.rpow_le_rpow_of_nonpos hR_pos hR_le_2J hneg
      have h2Jd_le : (2 : ℝ) ^ (J * d) ≤ (4 : ℝ) ^ d * R ^ d := by
        rw [pow_mul, ← mul_pow]
        exact pow_le_pow_left₀ (by positivity) h2J_lt_4R d
      calc (1 / (N : ℝ)) * ∑ ℓ ∈ Sbig, (cCnt ℓ : ℝ) * ((2 : ℝ) ^ (J - ℓ)) ^ a
          ≤ (1 / (N : ℝ)) * ∑ ℓ ∈ Sbig, ((2 : ℝ) ^ m * C_cov) * (2 : ℝ) ^ (J * d) * q ^ (J - ℓ) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (by positivity)
        _ = (1 / (N : ℝ)) * (((2 : ℝ) ^ m * C_cov) * (2 : ℝ) ^ (J * d) * ∑ ℓ ∈ Sbig, q ^ (J - ℓ)) := by
            rw [← Finset.mul_sum]
        _ ≤ (1 / (M.vol * R ^ d)) * (((2 : ℝ) ^ m * C_cov) * ((4 : ℝ) ^ d * R ^ d) * (R ^ (a / (d : ℝ) - 1) * (1 / (1 - q)))) := by
            rw [hN_eq_ARd]
            have h1q : 0 < 1 - q := by linarith [hq_lt1]
            have hMvol : 0 < M.vol := M.vol_pos
            have h1 : ∑ ℓ ∈ Sbig, q ^ (J - ℓ) ≤ R ^ (a / (d : ℝ) - 1) * (1 / (1 - q)) :=
              hgeom.trans (mul_le_mul_of_nonneg_right hqk₀_le (by positivity))
            have hsum_nn : 0 ≤ ∑ ℓ ∈ Sbig, q ^ (J - ℓ) := Finset.sum_nonneg fun _ _ => pow_nonneg hq_pos.le _
            gcongr
        _ = ((2 : ℝ) ^ m * C_cov / M.vol) * (4 : ℝ) ^ d * (1 / (1 - q)) * R ^ (a / (d : ℝ) - 1) := by
            have hRd_ne : R ^ d ≠ 0 := pow_ne_zero d hR_pos.ne'
            field_simp [M.vol_pos.ne', hRd_ne]
    -- Bound for `Ssmall`: `J - ℓ ≤ k₀ ≤ J/d + 1`, so `(2^(J-ℓ))^a ≤ 2^a * (4R)^(a/d) ≤ 16 * R^(a/d)`
    have hsmall_le : (1 / (N : ℝ)) * ∑ ℓ ∈ Ssmall, (cCnt ℓ : ℝ) * ((2 : ℝ) ^ (J - ℓ)) ^ a ≤
        (16 / M.vol) * ((m_res : ℝ) / R ^ (d - 1)) * R ^ (a / (d : ℝ) - 1) := by
      have hterm_b : ∀ ℓ ∈ Ssmall, ((2 : ℝ) ^ (J - ℓ)) ^ a ≤ 16 * R ^ (a / (d : ℝ)) := by
        intro ℓ hℓ
        have hle_k0 : J - ℓ ≤ k₀ := Nat.le_of_not_lt (Finset.mem_filter.mp hℓ).2
        have h1 : ((2 : ℝ) ^ (J - ℓ)) ^ a ≤ ((2 : ℝ) ^ k₀) ^ a :=
          Real.rpow_le_rpow (by positivity) (pow_le_pow_right₀ (by norm_num) hle_k0) ha0.le
        have h2 : ((2 : ℝ) ^ k₀) ^ a ≤ (2 : ℝ) ^ a * (4 * R) ^ (a / (d : ℝ)) := by
          rw [← Real.rpow_natCast (2 : ℝ) k₀, ← Real.rpow_mul (by norm_num)]
          have hexp : (k₀ : ℝ) * a ≤ a + ((J : ℝ) / (d : ℝ)) * a := by nlinarith [hk₀_le, ha0]
          calc (2 : ℝ) ^ ((k₀ : ℝ) * a)
              ≤ (2 : ℝ) ^ (a + ((J : ℝ) / (d : ℝ)) * a) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
            _ = (2 : ℝ) ^ a * ((2 : ℝ) ^ J) ^ (a / (d : ℝ)) := by
                rw [Real.rpow_add (by norm_num), ← Real.rpow_natCast (2 : ℝ) J,
                  ← Real.rpow_mul (by norm_num)]
                congr 2; ring
            _ ≤ (2 : ℝ) ^ a * (4 * R) ^ (a / (d : ℝ)) :=
                mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) h2J_lt_4R (by positivity))
                  (by positivity)
        have h2a_le : (2 : ℝ) ^ a ≤ 4 := by
          calc (2 : ℝ) ^ a ≤ (2 : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) ha2.le
            _ = 4 := by norm_num
        have h4ad_le : (4 : ℝ) ^ (a / (d : ℝ)) ≤ 4 := by
          have hd_pos' : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
          have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
          have hle1 : a / (d : ℝ) ≤ 1 := (div_le_one hd_pos').mpr (by linarith)
          calc (4 : ℝ) ^ (a / (d : ℝ)) ≤ (4 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hle1
            _ = 4 := Real.rpow_one 4
        calc ((2 : ℝ) ^ (J - ℓ)) ^ a
            ≤ (2 : ℝ) ^ a * (4 * R) ^ (a / (d : ℝ)) := h1.trans h2
          _ = (2 : ℝ) ^ a * (4 : ℝ) ^ (a / (d : ℝ)) * R ^ (a / (d : ℝ)) := by
              rw [Real.mul_rpow (by norm_num) hR_pos.le]; ring
          _ ≤ (4 * 4) * R ^ (a / (d : ℝ)) := by
              gcongr
          _ = 16 * R ^ (a / (d : ℝ)) := by norm_num
      have hsum_cCnt : (∑ ℓ ∈ Ssmall, (cCnt ℓ : ℝ)) ≤ (m_res : ℝ) := by
        have h1 : ∑ ℓ ∈ Finset.range (J + 1), cCnt ℓ = m_res := by
          dsimp [cCnt]
          have h := Finset.card_eq_sum_card_fiberwise (f := lvl) (s := Finset.univ)
            (t := Finset.range (J + 1))
            (fun j _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (hC_diam _ (List.getElem_mem (idx j).2)).2.1))
          rw [Finset.card_univ, Fintype.card_fin] at h
          exact h.symm
        have h2 : ∑ ℓ ∈ Ssmall, cCnt ℓ ≤ ∑ ℓ ∈ Finset.range (J + 1), cCnt ℓ :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
        exact_mod_cast h2.trans_eq h1
      calc (1 / (N : ℝ)) * ∑ ℓ ∈ Ssmall, (cCnt ℓ : ℝ) * ((2 : ℝ) ^ (J - ℓ)) ^ a
          ≤ (1 / (N : ℝ)) * ∑ ℓ ∈ Ssmall, (cCnt ℓ : ℝ) * (16 * R ^ (a / (d : ℝ))) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ℓ hℓ =>
              mul_le_mul_of_nonneg_left (hterm_b ℓ hℓ) (Nat.cast_nonneg _)) (by positivity)
        _ = (1 / (M.vol * R ^ d)) * ((∑ ℓ ∈ Ssmall, (cCnt ℓ : ℝ)) * (16 * R ^ (a / (d : ℝ)))) := by
            rw [hN_eq_ARd, ← Finset.sum_mul]
        _ ≤ (1 / (M.vol * R ^ d)) * ((m_res : ℝ) * (16 * R ^ (a / (d : ℝ)))) := by
            have hMvol : 0 < M.vol := M.vol_pos
            gcongr
        _ = (16 / M.vol) * ((m_res : ℝ) / R ^ (d - 1)) * R ^ (a / (d : ℝ) - 1) := by
            have hRd : R ^ d = R ^ (d - 1) * R := by rw [← pow_succ, Nat.sub_add_cancel hd_pos]
            have hRsub : R ^ (a / (d : ℝ) - 1) = R ^ (a / (d : ℝ)) / R := by
              rw [Real.rpow_sub hR_pos, Real.rpow_one]
            rw [hRd, hRsub]
            have hRd1_ne : R ^ (d - 1) ≠ 0 := pow_ne_zero _ hR_pos.ne'
            field_simp [M.vol_pos.ne', hR_pos.ne', hRd1_ne]
    -- Combine Parts A and B.
    have hq_lt1 : (2 : ℝ) ^ (-((d : ℝ) - a)) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    have h1q_pos : 0 < 1 - (2 : ℝ) ^ (-((d : ℝ) - a)) := by linarith
    have hA_nn : 0 ≤ ((2 : ℝ) ^ m * C_cov / M.vol) * (4 : ℝ) ^ d * (1 / (1 - (2 : ℝ) ^ (-((d : ℝ) - a)))) := by
      have := M.vol_pos; positivity
    have hB_nn : 0 ≤ 16 / M.vol := by have := M.vol_pos; positivity
    have hm_nn : 0 ≤ (m_res : ℝ) / R ^ (d - 1) := by positivity
    have hsum_AB : (1 / (N : ℝ)) * ∑ ℓ ∈ Finset.range (J + 1), (cCnt ℓ : ℝ) * ((2 : ℝ) ^ (J - ℓ)) ^ a ≤
        (((2 : ℝ) ^ m * C_cov / M.vol) * (4 : ℝ) ^ d * (1 / (1 - (2 : ℝ) ^ (-((d : ℝ) - a)))) + 16 / M.vol) *
          (1 + (m_res : ℝ) / R ^ (d - 1)) * R ^ (a / (d : ℝ) - 1) := by
      rw [hsplit_sum, mul_add]
      have h1 := add_le_add hbig_le hsmall_le
      have h2 : (((2 : ℝ) ^ m * C_cov / M.vol) * (4 : ℝ) ^ d * (1 / (1 - (2 : ℝ) ^ (-((d : ℝ) - a))))) *
            R ^ (a / (d : ℝ) - 1) +
            (16 / M.vol) * ((m_res : ℝ) / R ^ (d - 1)) * R ^ (a / (d : ℝ) - 1) ≤
          (((2 : ℝ) ^ m * C_cov / M.vol) * (4 : ℝ) ^ d * (1 / (1 - (2 : ℝ) ^ (-((d : ℝ) - a)))) + 16 / M.vol) *
            (1 + (m_res : ℝ) / R ^ (d - 1)) * R ^ (a / (d : ℝ) - 1) := by
        have hRpow_nn : 0 ≤ R ^ (a / (d : ℝ) - 1) := Real.rpow_nonneg hR_pos.le _
        nlinarith [mul_nonneg hA_nn hm_nn, hRpow_nn]
      exact h1.trans h2
    calc (1 / (N : ℝ)) * ∑ j : Fin m_res, (R * diam j) ^ a
        ≤ (1 / (N : ℝ)) * ∑ j : Fin m_res, (Real.sqrt (m : ℝ) * D₀) ^ a * ((2 : ℝ) ^ (J - lvl j)) ^ a :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hdiam_le j) (by positivity)
      _ = (Real.sqrt (m : ℝ) * D₀) ^ a *
            ((1 / (N : ℝ)) * ∑ ℓ ∈ Finset.range (J + 1), (cCnt ℓ : ℝ) * ((2 : ℝ) ^ (J - ℓ)) ^ a) := by
          rw [← Finset.mul_sum, hgroup]; ring
      _ ≤ ((Real.sqrt (m : ℝ) * D₀) ^ a + 1) *
            ((((2 : ℝ) ^ m * C_cov / M.vol) * (4 : ℝ) ^ d * (1 / (1 - (2 : ℝ) ^ (-((d : ℝ) - a)))) + 16 / M.vol) *
              (1 + (m_res : ℝ) / R ^ (d - 1)) * R ^ (a / (d : ℝ) - 1)) := by
          have h1 : 0 ≤ (1 / (N : ℝ)) * ∑ ℓ ∈ Finset.range (J + 1), (cCnt ℓ : ℝ) * ((2 : ℝ) ^ (J - ℓ)) ^ a :=
            mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)
          have h2 : (Real.sqrt (m : ℝ) * D₀) ^ a ≤ (Real.sqrt (m : ℝ) * D₀) ^ a + 1 := by linarith
          calc (Real.sqrt (m : ℝ) * D₀) ^ a *
                ((1 / (N : ℝ)) * ∑ ℓ ∈ Finset.range (J + 1), (cCnt ℓ : ℝ) * ((2 : ℝ) ^ (J - ℓ)) ^ a)
              ≤ ((Real.sqrt (m : ℝ) * D₀) ^ a + 1) *
                ((1 / (N : ℝ)) * ∑ ℓ ∈ Finset.range (J + 1), (cCnt ℓ : ℝ) * ((2 : ℝ) ^ (J - ℓ)) ^ a) :=
                mul_le_mul_of_nonneg_right h2 h1
            _ ≤ _ := mul_le_mul_of_nonneg_left hsum_AB (by positivity)
      _ = C_fn a * (1 + (m_res : ℝ) / R ^ (d - 1)) * R ^ (a / (d : ℝ) - 1) := by dsimp [C_fn]; ring

/-! ### Chart-cube tiling `𝒬` with linear seam residual bound (`m_res = O_{M,ε,L}(R^{d-1})`) -/

/-- Rescaled closed grid box `R⁻¹ (L z + [0, L]^d)` in `Euc d`. -/
def chartGridClosedBox {d : ℕ} (L : ℕ) (R : ℝ) (z : Fin d → ℤ) : Set (Euc d) :=
  { w : Euc d | ∀ r : Fin d,
      ((L : ℝ) * (z r : ℝ)) / R ≤ w r ∧ w r ≤ ((L : ℝ) * ((z r : ℝ) + 1)) / R }

/-- Rescaled half-open grid box `R⁻¹ (L z + [0, L)^d)` in `Euc d`. -/
def chartGridHalfOpenBox {d : ℕ} (L : ℕ) (R : ℝ) (z : Fin d → ℤ) : Set (Euc d) :=
  { w : Euc d | ∀ r : Fin d,
      ((L : ℝ) * (z r : ℝ)) / R ≤ w r ∧ w r < ((L : ℝ) * ((z r : ℝ) + 1)) / R }

set_option maxHeartbeats 600000 in
/-- Chart-cube tiling of `M.carrier` by `K` pairwise disjoint `(1 + ε)`-bi-Lipschitz cubes of exact
`λ_R`-mass `L^d`, leaving a measurable residual set `M_res` of exact integer `λ_R`-mass
`m_res = N - K * L^d ≤ C_res * R^(d - 1)`. -/
theorem exists_chart_cube_tiling {d m : ℕ} (M : HomogeneousManifold d m) (hd : 2 ≤ d)
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (L : ℕ) (hL2 : 2 ≤ L) :
    let A := M.atlas ε hε0 hε1
    ∃ (N₀ : ℕ) (C_res : ℝ), 1 ≤ N₀ ∧ 0 < C_res ∧
      ∀ N : ℕ, N₀ ≤ N →
        let R : ℝ := microScale M.vol d N
        1 ≤ R ∧
        ∃ (K m_res : ℕ) (chartIdx : Fin K → Fin A.numCharts) (gridOff : Fin K → (Fin d → ℤ))
          (Q : Fin K → Set (Euc m)) (M_res : Set (Euc m)),
          K * L ^ d + m_res = N ∧
          (m_res : ℝ) ≤ C_res * R ^ (d - 1) ∧
          (∀ q, Q q = A.chart (chartIdx q) '' chartGridHalfOpenBox L R (gridOff q)) ∧
          (∀ q, chartGridClosedBox L R (gridOff q) ⊆ { w : Euc d | ∀ r : Fin d, |w r| ≤ A.halfSide (chartIdx q) }) ∧
          (∀ q, A.chart (chartIdx q) '' chartGridClosedBox L R (gridOff q) ⊆ A.piece (chartIdx q)) ∧
          (∀ q, MeasurableSet (Q q)) ∧
          MeasurableSet M_res ∧
          M_res ⊆ M.carrier ∧
          Pairwise (fun q₁ q₂ => Disjoint (Q q₁) (Q q₂)) ∧
          (∀ q, Disjoint (Q q) M_res) ∧
          ((⋃ q, Q q) ∪ M_res = M.carrier) ∧
          (∀ q, (M.volMeasure (Q q)).toReal = ((L : ℝ) / R) ^ d) ∧
          (M.volMeasure M_res).toReal = (m_res : ℝ) * (M.vol / (N : ℝ)) := by
  intro A
  have : IsFiniteMeasure M.volMeasure := M.isFiniteMeasure
  have hd_pos : 0 < d := by omega
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  -- Minimum halfSide across the finitely many charts
  have hcharts_ne : (Finset.univ : Finset (Fin A.numCharts)).Nonempty :=
    ⟨⟨0, A.numCharts_pos⟩, Finset.mem_univ _⟩
  let Hmin : ℝ := (Finset.univ.image A.halfSide).min' (hcharts_ne.image A.halfSide)
  have hHmin_pos : 0 < Hmin := by
    have hmem : Hmin ∈ Finset.univ.image A.halfSide := Finset.min'_mem _ _
    rcases Finset.mem_image.mp hmem with ⟨k, _, hk⟩
    rw [← hk]; exact A.halfSide_pos k
  have hHmin_le : ∀ k : Fin A.numCharts, Hmin ≤ A.halfSide k := fun k =>
    Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))
  -- Threshold `R₀` so that `1 ≤ R`, `L / R ≤ Hmin`, and `2 * √d * L / R ≤ A.crossRadius`
  let R₀ : ℝ := max 1 (max ((L : ℝ) / Hmin) (2 * Real.sqrt (d : ℝ) * (L : ℝ) / A.crossRadius)) + 1
  have hR₀_pos : 0 < R₀ := by
    have : (1 : ℝ) ≤ max 1 (max ((L : ℝ) / Hmin) (2 * Real.sqrt (d : ℝ) * (L : ℝ) / A.crossRadius)) := le_max_left _ _
    linarith
  let N₀ : ℕ := max 1 (Nat.ceil (M.vol * R₀ ^ d))
  let C_res : ℝ := 4 * Real.sqrt (d : ℝ) * (L : ℝ) * A.seamConst + 1
  have hC_res_pos : 0 < C_res := by
    have := A.seamConst_pos; positivity
  refine ⟨N₀, C_res, le_max_left _ _, hC_res_pos, fun N hN => ?_⟩
  let R : ℝ := microScale M.vol d N
  have hN1 : 1 ≤ N := le_trans (le_max_left _ _) hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have hR_pos : 0 < R := microScale_pos M.vol_pos (by omega)
  have hR_ge_R₀ : R₀ ≤ R := by
    have hN_ge : M.vol * R₀ ^ d ≤ (N : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_trans (le_max_right _ _) hN))
    have hRd_eq : R ^ d = (N : ℝ) / M.vol := by
      have h1 := microScale_rpow_d M.vol_pos hd_pos (by omega : 0 < N)
      simpa [R, Real.rpow_natCast] using h1
    have hpow_le : R₀ ^ d ≤ R ^ d := by
      rw [hRd_eq, le_div_iff₀ M.vol_pos]; linarith
    by_contra hlt; push Not at hlt
    have : R ^ d < R₀ ^ d := pow_lt_pow_left₀ hlt hR_pos.le hd_pos.ne'
    linarith
  have hR1 : 1 ≤ R := by
    have : (1 : ℝ) ≤ R₀ := by dsimp [R₀]; linarith [le_max_left (1 : ℝ) (max ((L : ℝ) / Hmin) (2 * Real.sqrt (d : ℝ) * (L : ℝ) / A.crossRadius))]
    linarith
  refine ⟨hR1, ?_⟩
  have hLR_le_H : ∀ k : Fin A.numCharts, (L : ℝ) / R ≤ A.halfSide k := fun k => by
    have h1 : (L : ℝ) / Hmin ≤ R₀ := by
      dsimp [R₀]
      have hm1 := le_max_left ((L : ℝ) / Hmin) (2 * Real.sqrt (d : ℝ) * (L : ℝ) / A.crossRadius)
      have hm2 := le_max_right (1 : ℝ) (max ((L : ℝ) / Hmin) (2 * Real.sqrt (d : ℝ) * (L : ℝ) / A.crossRadius))
      linarith
    have h2 : (L : ℝ) / R ≤ Hmin := by
      rw [div_le_iff₀ hR_pos]
      have h3 : (L : ℝ) ≤ R₀ * Hmin := (div_le_iff₀ hHmin_pos).mp h1
      nlinarith [hR_ge_R₀, hHmin_pos]
    exact h2.trans (hHmin_le k)
  have hdiam_le_cross : 2 * Real.sqrt (d : ℝ) * (L : ℝ) / R ≤ A.crossRadius := by
    have h1 : 2 * Real.sqrt (d : ℝ) * (L : ℝ) / A.crossRadius ≤ R₀ := by
      dsimp [R₀]
      have hm1 := le_max_right ((L : ℝ) / Hmin) (2 * Real.sqrt (d : ℝ) * (L : ℝ) / A.crossRadius)
      have hm2 := le_max_right (1 : ℝ) (max ((L : ℝ) / Hmin) (2 * Real.sqrt (d : ℝ) * (L : ℝ) / A.crossRadius))
      linarith
    rw [div_le_iff₀ hR_pos]
    have h2 : 2 * Real.sqrt (d : ℝ) * (L : ℝ) ≤ R₀ * A.crossRadius := (div_le_iff₀ A.crossRadius_pos).mp h1
    nlinarith [hR_ge_R₀, A.crossRadius_pos]
  -- Construct the finite set `tileSet` of valid `(k, z)` pairs
  let zBound : Fin A.numCharts → ℤ := fun k => Int.ceil (R * A.halfSide k / (L : ℝ)) + 2
  let candSet : Finset (Fin A.numCharts × (Fin d → ℤ)) :=
    Finset.univ.biUnion fun k =>
      (Fintype.piFinset fun _ : Fin d => Finset.Icc (-zBound k) (zBound k)).image (fun z => (k, z))
  let tileSet : Finset (Fin A.numCharts × (Fin d → ℤ)) :=
    candSet.filter fun kz =>
      chartGridClosedBox L R kz.2 ⊆ { w : Euc d | ∀ r : Fin d, |w r| ≤ A.halfSide kz.1 } ∧
      A.chart kz.1 '' chartGridClosedBox L R kz.2 ⊆ A.piece kz.1
  -- Enumerate `tileSet` via `Fin K`
  let K : ℕ := tileSet.card
  let eTile : Fin K ≃ { kz // kz ∈ tileSet } := (Fintype.equivFinOfCardEq (Fintype.card_coe tileSet)).symm
  let chartIdx : Fin K → Fin A.numCharts := fun q => (eTile q).1.1
  let gridOff : Fin K → (Fin d → ℤ) := fun q => (eTile q).1.2
  let Q : Fin K → Set (Euc m) := fun q => A.chart (chartIdx q) '' chartGridHalfOpenBox L R (gridOff q)
  let M_res : Set (Euc m) := M.carrier \ ⋃ q : Fin K, Q q
  have htile_spec : ∀ q : Fin K,
      chartGridClosedBox L R (gridOff q) ⊆ { w : Euc d | ∀ r : Fin d, |w r| ≤ A.halfSide (chartIdx q) } ∧
      A.chart (chartIdx q) '' chartGridClosedBox L R (gridOff q) ⊆ A.piece (chartIdx q) := fun q =>
    (Finset.mem_filter.mp (eTile q).2).2
  have hHO_sub_Cl : ∀ (z : Fin d → ℤ), chartGridHalfOpenBox L R z ⊆ chartGridClosedBox L R z :=
    fun z w hw r => ⟨(hw r).1, (hw r).2.le⟩
  -- Measurability of each `Q q` as a countable union of compact images
  have hQ_meas : ∀ q : Fin K, MeasurableSet (Q q) := by
    intro q
    let a : Fin d → ℝ := fun r => ((L : ℝ) * (gridOff q r : ℝ)) / R
    let b : Fin d → ℝ := fun r => ((L : ℝ) * ((gridOff q r : ℝ) + 1)) / R
    let step : ℝ := (L : ℝ) / R
    have hstep_pos : 0 < step := div_pos hL_pos hR_pos
    have hba : ∀ r, b r - a r = step := fun r => by dsimp [a, b, step]; ring
    let Kbox : ℕ → Set (Euc d) := fun n =>
      { w : Euc d | ∀ r : Fin d, a r ≤ w r ∧ w r ≤ b r - step / ((n : ℝ) + 2) }
    have hHO_eq : chartGridHalfOpenBox L R (gridOff q) = ⋃ n : ℕ, Kbox n := by
      ext w
      simp only [chartGridHalfOpenBox, Set.mem_ofPred_eq, Set.mem_iUnion, Kbox]
      constructor
      · intro hw
        have huniv_ne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, hd_pos⟩, Finset.mem_univ _⟩
        let gap : ℝ := (Finset.univ.image fun r : Fin d => b r - w r).min' (huniv_ne.image _)
        have hgap_pos : 0 < gap := by
          have hmem : gap ∈ Finset.univ.image (fun r : Fin d => b r - w r) := Finset.min'_mem _ _
          rcases Finset.mem_image.mp hmem with ⟨r, _, hr⟩
          rw [← hr]; dsimp [b]; linarith [(hw r).2]
        let n : ℕ := Nat.ceil (step / gap)
        refine ⟨n, fun r => ⟨(hw r).1, ?_⟩⟩
        have hgap_le : gap ≤ b r - w r := Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ r))
        have hn_ge : step / gap < (n : ℝ) + 2 := by
          have h1 : step / gap ≤ (n : ℝ) := Nat.le_ceil _
          linarith
        have hdiv : step / ((n : ℝ) + 2) ≤ gap := by
          rw [div_le_iff₀ (by positivity)]
          have h2 : step < ((n : ℝ) + 2) * gap := (div_lt_iff₀ hgap_pos).mp hn_ge
          linarith
        linarith
      · rintro ⟨n, hn⟩ r
        have hpos : 0 < step / ((n : ℝ) + 2) := div_pos hstep_pos (by positivity)
        exact ⟨(hn r).1, by linarith [(hn r).2]⟩
    have hK_compact : ∀ n : ℕ, IsCompact (Kbox n) := fun n => by
      have heq : Kbox n = (EuclideanSpace.equiv (Fin d) ℝ).symm ''
          Set.univ.pi (fun r : Fin d => Set.Icc (a r) (b r - step / ((n : ℝ) + 2))) := by
        ext w; simp only [Kbox, Set.mem_ofPred_eq, Set.mem_image, Set.mem_univ_pi, Set.mem_Icc]
        exact ⟨fun hw => ⟨fun r => w r, hw, by ext r; rfl⟩, fun ⟨x, hx, hxw⟩ r => by rw [← hxw]; exact hx r⟩
      rw [heq]
      exact (isCompact_univ_pi fun _ => isCompact_Icc).image (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous
    have hK_sub2 : ∀ n : ℕ, Kbox n ⊆ { w : Euc d | ∀ r : Fin d, |w r| ≤ 2 * A.halfSide (chartIdx q) } := fun n w hw => by
      have hcl : w ∈ chartGridClosedBox L R (gridOff q) := fun r =>
        ⟨(hw r).1, by linarith [(hw r).2, show 0 < step / ((n : ℝ) + 2) by positivity]⟩
      intro r
      have h1 := (htile_spec q).1 hcl r
      linarith [A.halfSide_pos (chartIdx q)]
    have hQ_eq : Q q = ⋃ n : ℕ, A.chart (chartIdx q) '' Kbox n := by
      dsimp [Q]; rw [hHO_eq, Set.image_iUnion]
    rw [hQ_eq]
    exact MeasurableSet.iUnion fun n =>
      ((hK_compact n).image_of_continuousOn ((A.chart_continuousOn (chartIdx q)).mono (hK_sub2 n))).isClosed.measurableSet
  -- Pairwise disjointness of `Q q`
  have hQ_disj : Pairwise (fun q₁ q₂ : Fin K => Disjoint (Q q₁) (Q q₂)) := by
    intro q₁ q₂ hne
    rw [Set.disjoint_left]
    intro x hx1 hx2
    by_cases hk : chartIdx q₁ = chartIdx q₂
    · rcases hx1 with ⟨w₁, hw₁, rfl⟩
      rcases hx2 with ⟨w₂, hw₂, hxeq⟩
      have hw₁_2 : ∀ r, |w₁ r| ≤ 2 * A.halfSide (chartIdx q₁) := fun r => by
        linarith [(htile_spec q₁).1 (hHO_sub_Cl _ hw₁) r, A.halfSide_pos (chartIdx q₁)]
      have hw₂_2 : ∀ r, |w₂ r| ≤ 2 * A.halfSide (chartIdx q₁) := fun r => by
        rw [hk]; linarith [(htile_spec q₂).1 (hHO_sub_Cl _ hw₂) r, A.halfSide_pos (chartIdx q₂)]
      rw [← hk] at hxeq
      have hw_eq : w₂ = w₁ := A.chart_injOn (chartIdx q₁) hw₂_2 hw₁_2 hxeq
      subst hw_eq
      -- Since `w₂ ∈ chartGridHalfOpenBox L R (gridOff q₁) ∩ chartGridHalfOpenBox L R (gridOff q₂)`,
      -- `gridOff q₁ = gridOff q₂`, contradicting `q₁ ≠ q₂`.
      have hz_eq : gridOff q₁ = gridOff q₂ := by
        ext r
        have hstep : 0 < (L : ℝ) / R := div_pos hL_pos hR_pos
        have h1 := hw₁ r; have h2 := hw₂ r
        have hlt1 : (gridOff q₁ r : ℝ) < (gridOff q₂ r : ℝ) + 1 := by
          have : ((L : ℝ) * (gridOff q₁ r : ℝ)) / R < ((L : ℝ) * ((gridOff q₂ r : ℝ) + 1)) / R := lt_of_le_of_lt h1.1 h2.2
          rw [div_lt_div_iff_of_pos_right hR_pos] at this; nlinarith
        have hlt2 : (gridOff q₂ r : ℝ) < (gridOff q₁ r : ℝ) + 1 := by
          have : ((L : ℝ) * (gridOff q₂ r : ℝ)) / R < ((L : ℝ) * ((gridOff q₁ r : ℝ) + 1)) / R := lt_of_le_of_lt h2.1 h1.2
          rw [div_lt_div_iff_of_pos_right hR_pos] at this; nlinarith
        have h1' : gridOff q₁ r < gridOff q₂ r + 1 := by exact_mod_cast hlt1
        have h2' : gridOff q₂ r < gridOff q₁ r + 1 := by exact_mod_cast hlt2
        omega
      apply hne
      apply eTile.injective
      exact Subtype.ext (Prod.ext hk hz_eq)
    · have hp1 : x ∈ A.piece (chartIdx q₁) :=
        (htile_spec q₁).2 (Set.image_mono (hHO_sub_Cl _) hx1)
      have hp2 : x ∈ A.piece (chartIdx q₂) :=
        (htile_spec q₂).2 (Set.image_mono (hHO_sub_Cl _) hx2)
      exact Set.disjoint_left.mp (A.piece_disjoint hk) hp1 hp2
  -- Exact volume of each `Q q`: `(M.volMeasure (Q q)).toReal = (L / R)^d`
  have hQ_vol : ∀ q : Fin K, (M.volMeasure (Q q)).toReal = ((L : ℝ) / R) ^ d := by
    intro q
    have hHO_meas : MeasurableSet (chartGridHalfOpenBox L R (gridOff q)) := by
      have heq : chartGridHalfOpenBox L R (gridOff q) =
          ⋂ r : Fin d, { w : Euc d | ((L : ℝ) * (gridOff q r : ℝ)) / R ≤ w r } ∩
            { w : Euc d | w r < ((L : ℝ) * ((gridOff q r : ℝ) + 1)) / R } := by
        ext w; simp [chartGridHalfOpenBox]
      rw [heq]
      exact MeasurableSet.iInter fun r =>
        (measurableSet_le measurable_const (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) r).measurable).inter
          (measurableSet_lt (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) r).measurable measurable_const)
    have hHO_sub2 : chartGridHalfOpenBox L R (gridOff q) ⊆
        { w : Euc d | ∀ r : Fin d, |w r| ≤ 2 * A.halfSide (chartIdx q) } := fun w hw r => by
      linarith [(htile_spec q).1 (hHO_sub_Cl _ hw) r, A.halfSide_pos (chartIdx q)]
    rw [show M.volMeasure (Q q) = volume (chartGridHalfOpenBox L R (gridOff q)) from
      A.chart_vol_preserving (chartIdx q) _ hHO_meas hHO_sub2]
    have hmp := PiLp.volume_preserving_toLp (Fin d)
    rw [← hmp.measure_preimage hHO_meas.nullMeasurableSet]
    have hpre : (@WithLp.toLp 2 (Fin d → ℝ)) ⁻¹' chartGridHalfOpenBox L R (gridOff q) =
        Set.univ.pi fun r : Fin d =>
          Set.Ico (((L : ℝ) * (gridOff q r : ℝ)) / R) (((L : ℝ) * ((gridOff q r : ℝ) + 1)) / R) := by
      ext x; simp [chartGridHalfOpenBox, Set.mem_Ico]
    rw [hpre]
    change ((Measure.pi fun _ : Fin d => (volume : Measure ℝ)) _).toReal = _
    rw [Measure.pi_pi]
    have hfac : ∀ r : Fin d,
        volume (Set.Ico (((L : ℝ) * (gridOff q r : ℝ)) / R) (((L : ℝ) * ((gridOff q r : ℝ) + 1)) / R)) =
        ENNReal.ofReal ((L : ℝ) / R) := fun r => by
      rw [Real.volume_Ico]; congr 1; ring
    simp_rw [hfac]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← ENNReal.ofReal_pow (by positivity),
      ENNReal.toReal_ofReal (by positivity)]
  -- Each `Q q ⊆ M.carrier`, so `(⋃ q, Q q) ∪ M_res = M.carrier`
  have hQ_sub_M : ∀ q : Fin K, Q q ⊆ M.carrier := fun q => by
    have h1 : Q q ⊆ A.piece (chartIdx q) := (Set.image_mono (hHO_sub_Cl _)).trans (htile_spec q).2
    have h2 : A.piece (chartIdx q) ⊆ M.carrier := fun x hx =>
      A.piece_cover ▸ Set.mem_iUnion.mpr ⟨chartIdx q, hx⟩
    exact h1.trans h2
  have hcover_M : (⋃ q : Fin K, Q q) ∪ M_res = M.carrier := by
    dsimp [M_res]
    exact Set.union_sdiff_cancel (Set.iUnion_subset hQ_sub_M)
  have hMres_meas : MeasurableSet M_res :=
    M.isCompact.isClosed.measurableSet.diff (MeasurableSet.iUnion hQ_meas)
  -- Exact volume of `M_res` and `K * L^d ≤ N`
  have hLRd_eq : ((L : ℝ) / R) ^ d = (L : ℝ) ^ d * (M.vol / (N : ℝ)) := by
    have hRd : R ^ d = (N : ℝ) / M.vol := by
      have h1 := microScale_rpow_d M.vol_pos hd_pos (by omega : 0 < N)
      simpa [R, Real.rpow_natCast] using h1
    rw [div_pow, hRd]; field_simp [M.vol_pos.ne', hN_pos.ne']
  have hU_vol : (M.volMeasure (⋃ q : Fin K, Q q)).toReal = ((K * L ^ d : ℕ) : ℝ) * (M.vol / (N : ℝ)) := by
    have hbu : (⋃ q : Fin K, Q q) = ⋃ q ∈ (Finset.univ : Finset (Fin K)), Q q := by simp
    rw [hbu, measure_biUnion_finset (fun q₁ _ q₂ _ hq => hQ_disj hq) (fun q _ => hQ_meas q),
      ENNReal.toReal_sum (fun _ _ => measure_ne_top M.volMeasure _)]
    simp_rw [hQ_vol, hLRd_eq]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring
  have hdisj_UM : Disjoint (⋃ q : Fin K, Q q) M_res := disjoint_sdiff_self_right
  have hMres_vol_eq : (M.volMeasure M_res).toReal =
      ((N : ℝ) - ((K * L ^ d : ℕ) : ℝ)) * (M.vol / (N : ℝ)) := by
    have htot : (M.volMeasure M.carrier).toReal =
        (M.volMeasure (⋃ q : Fin K, Q q)).toReal + (M.volMeasure M_res).toReal := by
      rw [← hcover_M, measure_union hdisj_UM hMres_meas,
        ENNReal.toReal_add (measure_ne_top M.volMeasure _) (measure_ne_top M.volMeasure _)]
    rw [M.vol_eq, ENNReal.toReal_ofReal M.vol_pos.le, hU_vol] at htot
    have h1 : (M.volMeasure M_res).toReal = M.vol - ((K * L ^ d : ℕ) : ℝ) * (M.vol / (N : ℝ)) := by linarith
    rw [h1]; field_simp [hN_pos.ne']
  have hKL_le_N : K * L ^ d ≤ N := by
    have hnn : 0 ≤ (M.volMeasure M_res).toReal := ENNReal.toReal_nonneg
    rw [hMres_vol_eq] at hnn
    have hsub : 0 ≤ (N : ℝ) - ((K * L ^ d : ℕ) : ℝ) := by
      have : 0 < M.vol / (N : ℝ) := div_pos M.vol_pos hN_pos
      nlinarith
    exact_mod_cast (by linarith : ((K * L ^ d : ℕ) : ℝ) ≤ (N : ℝ))
  let m_res : ℕ := N - K * L ^ d
  have hKm : K * L ^ d + m_res = N := Nat.add_sub_of_le hKL_le_N
  have hMres_vol_m : (M.volMeasure M_res).toReal = (m_res : ℝ) * (M.vol / (N : ℝ)) := by
    rw [hMres_vol_eq, Nat.cast_sub hKL_le_N]
  -- Bound `M_res ⊆ { x ∈ M.carrier | Metric.infDist x A.seam ≤ 4 * √d * L / R }`
  have hMres_seam : M_res ⊆ { x ∈ M.carrier | Metric.infDist x A.seam ≤ 4 * Real.sqrt (d : ℝ) * (L : ℝ) / R } := by
    intro x hx
    refine ⟨hx.1, ?_⟩
    have hx_cov : x ∈ ⋃ k : Fin A.numCharts, A.piece k := by rw [A.piece_cover]; exact hx.1
    rcases Set.mem_iUnion.mp hx_cov with ⟨k, hxk⟩
    rcases A.piece_subset_chart k hxk with ⟨w, hw_H, rfl⟩
    let z : Fin d → ℤ := fun r => Int.floor (R * w r / (L : ℝ))
    have hw_in_HO : w ∈ chartGridHalfOpenBox L R z := fun r => by
      have h1 : (z r : ℝ) ≤ R * w r / (L : ℝ) := Int.floor_le _
      have h2 : R * w r / (L : ℝ) < (z r : ℝ) + 1 := Int.lt_floor_add_one _
      rw [div_le_iff₀ hR_pos, lt_div_iff₀ hR_pos]
      rw [le_div_iff₀ hL_pos] at h1
      rw [div_lt_iff₀ hL_pos] at h2
      exact ⟨by linarith, by linarith⟩
    -- `z` lies in `[-zBound k, zBound k]^d`, so `(k, z) ∈ candSet`
    have hkz_cand : (k, z) ∈ candSet := by
      rw [Finset.mem_biUnion]
      refine ⟨k, Finset.mem_univ k, Finset.mem_image.mpr ⟨z, ?_, rfl⟩⟩
      rw [Fintype.mem_piFinset]
      intro r
      rw [Finset.mem_Icc]
      have hwr : |w r| ≤ A.halfSide k := hw_H r
      have hquot : |R * w r / (L : ℝ)| ≤ R * A.halfSide k / (L : ℝ) := by
        rw [abs_div, abs_mul, abs_of_pos hR_pos, abs_of_pos hL_pos]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hwr hR_pos.le) hL_pos.le
      have hceil : R * A.halfSide k / (L : ℝ) ≤ (Int.ceil (R * A.halfSide k / (L : ℝ)) : ℝ) := Int.le_ceil _
      have hfl1 : (z r : ℝ) ≤ R * w r / (L : ℝ) := Int.floor_le _
      have hfl2 : R * w r / (L : ℝ) < (z r : ℝ) + 1 := Int.lt_floor_add_one _
      have h1 : (z r : ℝ) ≤ (zBound k : ℝ) := by
        dsimp [zBound]; push_cast; linarith [(abs_le.mp hquot).2]
      have h2 : -(zBound k : ℝ) ≤ (z r : ℝ) := by
        dsimp [zBound]; push_cast; linarith [(abs_le.mp hquot).1]
      exact ⟨by exact_mod_cast h2, by exact_mod_cast h1⟩
    -- Since `A.chart k w ∈ M_res`, `(k, z) ∉ tileSet`.
    have hkz_not : (k, z) ∉ tileSet := by
      intro hmem
      let q : Fin K := eTile.symm ⟨(k, z), hmem⟩
      have hq_eq : eTile q = ⟨(k, z), hmem⟩ := eTile.apply_symm_apply _
      have hxk_in_Q : A.chart k w ∈ Q q := by
        dsimp [Q, chartIdx, gridOff]; rw [hq_eq]
        exact ⟨w, hw_in_HO, rfl⟩
      exact hx.2 (Set.mem_iUnion.mpr ⟨q, hxk_in_Q⟩)
    -- Every point `u ∈ chartGridClosedBox L R z` lies in `{ u | ∀ r, |u r| ≤ 2 * A.halfSide k }`
    -- and satisfies `‖w - u‖ ≤ √d * (L / R)`
    have hbox_sub2 : chartGridClosedBox L R z ⊆ { u : Euc d | ∀ r : Fin d, |u r| ≤ 2 * A.halfSide k } := by
      intro u hu r
      have hdiff : |u r - w r| ≤ (L : ℝ) / R := by
        have h1 := hu r; have h2 := hw_in_HO r
        have hstep : ((L : ℝ) * ((z r : ℝ) + 1)) / R - ((L : ℝ) * (z r : ℝ)) / R = (L : ℝ) / R := by ring
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      calc |u r| = |(u r - w r) + w r| := by ring_nf
        _ ≤ |u r - w r| + |w r| := abs_add_le _ _
        _ ≤ (L : ℝ) / R + A.halfSide k := add_le_add hdiff (hw_H r)
        _ ≤ 2 * A.halfSide k := by linarith [hLR_le_H k]
    have hbox_dist : ∀ u ∈ chartGridClosedBox L R z, ‖w - u‖ ≤ Real.sqrt (d : ℝ) * ((L : ℝ) / R) := by
      intro u hu
      have hsq : ‖w - u‖ ^ 2 ≤ (d : ℝ) * ((L : ℝ) / R) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        calc ∑ r : Fin d, ‖(w - u) r‖ ^ 2
            ≤ ∑ _r : Fin d, ((L : ℝ) / R) ^ 2 := by
              refine Finset.sum_le_sum fun r _ => ?_
              rw [Real.norm_eq_abs, sq_abs]
              have h1 := hu r; have h2 := hw_in_HO r
              have hstep : ((L : ℝ) * ((z r : ℝ) + 1)) / R - ((L : ℝ) * (z r : ℝ)) / R = (L : ℝ) / R := by ring
              have habs : |w r - u r| ≤ (L : ℝ) / R := abs_le.mpr ⟨by linarith, by linarith⟩
              have hsq' := sq_le_sq' (by linarith [abs_nonneg (w r - u r)]) habs
              simpa [sq_abs] using hsq'
          _ = (d : ℝ) * ((L : ℝ) / R) ^ 2 := by simp [Finset.sum_const, Fintype.card_fin]
      have hrhs_nn : 0 ≤ Real.sqrt (d : ℝ) * ((L : ℝ) / R) := by positivity
      have hrhs_sq : (Real.sqrt (d : ℝ) * ((L : ℝ) / R)) ^ 2 = (d : ℝ) * ((L : ℝ) / R) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
      nlinarith [sq_nonneg (‖w - u‖ - Real.sqrt (d : ℝ) * ((L : ℝ) / R)), norm_nonneg (w - u)]
    -- Case split on why `(k, z) ∉ tileSet`
    by_cases hsubH : chartGridClosedBox L R z ⊆ { u : Euc d | ∀ r : Fin d, |u r| ≤ A.halfSide k }
    · -- Case 2: `A.chart k '' chartGridClosedBox L R z ⊈ A.piece k`
      have hnot_piece : ¬(A.chart k '' chartGridClosedBox L R z ⊆ A.piece k) := fun hp =>
        hkz_not (Finset.mem_filter.mpr ⟨hkz_cand, hsubH, hp⟩)
      rw [Set.not_subset] at hnot_piece
      rcases hnot_piece with ⟨y, ⟨u, hu_box, rfl⟩, hy_not⟩
      have hy_M : A.chart k u ∈ M.carrier := A.chart_maps_to k u (hbox_sub2 hu_box)
      have hy_cov : A.chart k u ∈ ⋃ j : Fin A.numCharts, A.piece j := by rw [A.piece_cover]; exact hy_M
      rcases Set.mem_iUnion.mp hy_cov with ⟨j, hyj⟩
      have hkj : k ≠ j := fun heq => hy_not (heq ▸ hyj)
      have hdist_xy : ‖A.chart k w - A.chart k u‖ ≤ 2 * Real.sqrt (d : ℝ) * (L : ℝ) / R := by
        have hbi := (A.chart_biLipschitz k w u (hbox_sub2 (hHO_sub_Cl z hw_in_HO)) (hbox_sub2 hu_box)).2
        calc ‖A.chart k w - A.chart k u‖
            ≤ (1 + ε) * ‖w - u‖ := hbi
          _ ≤ 2 * (Real.sqrt (d : ℝ) * ((L : ℝ) / R)) := by
              gcongr; linarith; exact hbox_dist u hu_box
          _ = 2 * Real.sqrt (d : ℝ) * (L : ℝ) / R := by ring
      have hseam := A.cross_piece_hits_seam k j hkj (A.chart k w) hxk (A.chart k u) hyj
        (hdist_xy.trans hdiam_le_cross)
      calc Metric.infDist (A.chart k w) A.seam
          ≤ 2 * ‖A.chart k w - A.chart k u‖ := hseam
        _ ≤ 2 * (2 * Real.sqrt (d : ℝ) * (L : ℝ) / R) := by linarith
        _ = 4 * Real.sqrt (d : ℝ) * (L : ℝ) / R := by ring
    · -- Case 1: `∃ u ∈ chartGridClosedBox L R z` outside `{ |u r| ≤ A.halfSide k }`
      rw [Set.not_subset] at hsubH
      rcases hsubH with ⟨u, hu_box, hu_out⟩
      -- Project `u` onto the boundary of `boxH` along the segment `[w, u]`:
      -- Let `S = { t ∈ [0, 1] | ∀ r, |((1 - t) • w + t • u) r| ≤ A.halfSide k }`, take `t* = sSup S`.
      let seg : ℝ → Euc d := fun t => (1 - t) • w + t • u
      let boxH : Set (Euc d) := { v : Euc d | ∀ r : Fin d, |v r| ≤ A.halfSide k }
      let St : Set ℝ := { t ∈ Set.Icc (0 : ℝ) 1 | seg t ∈ boxH }
      have h0_mem : (0 : ℝ) ∈ St := ⟨⟨le_rfl, zero_le_one⟩, by simpa [seg, boxH] using hw_H⟩
      have hSt_bdd : BddAbove St := ⟨1, fun _ ht => ht.1.2⟩
      let tStar : ℝ := sSup St
      have htStar_Icc : tStar ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨le_csSup hSt_bdd h0_mem, csSup_le ⟨0, h0_mem⟩ fun _ ht => ht.1.2⟩
      have hSt_closed : IsClosed St := by
        have hboxH_closed : IsClosed boxH := by
          have : boxH = ⋂ r : Fin d, { v : Euc d | |v r| ≤ A.halfSide k } := by ext v; simp [boxH]
          rw [this]
          exact isClosed_iInter fun r => isClosed_le
            ((PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) r).abs) continuous_const
        have hseg_cont : Continuous seg :=
          ((continuous_const.sub continuous_id).smul continuous_const).add (continuous_id.smul continuous_const)
        exact isClosed_Icc.inter (hboxH_closed.preimage hseg_cont)
      have htStar_mem : tStar ∈ St := hSt_closed.csSup_mem ⟨0, h0_mem⟩ hSt_bdd
      have htStar_lt1 : tStar < 1 := by
        rcases lt_or_eq_of_le htStar_Icc.2 with hlt | heq
        · exact hlt
        · exfalso; apply hu_out
          have h1 : seg 1 ∈ boxH := by rw [← heq]; exact htStar_mem.2
          simpa [seg, boxH] using h1
      -- `seg tStar ∈ frontier boxH`.
      have hfront : seg tStar ∈ frontier boxH := by
        rw [frontier, Set.mem_sdiff]
        refine ⟨subset_closure htStar_mem.2, ?_⟩
        intro hint
        rcases Metric.isOpen_iff.mp isOpen_interior _ hint with ⟨ρ, hρ, hball⟩
        -- Step slightly past `tStar` along `seg` into `boxH`, contradicting `tStar = sSup St`.
        let δ : ℝ := min ((1 - tStar) / 2) (ρ / (2 * (‖u - w‖ + 1)))
        have hδ_pos : 0 < δ := lt_min (by linarith) (div_pos hρ (by positivity))
        have ht1_le : tStar + δ ≤ 1 := by
          have : δ ≤ (1 - tStar) / 2 := min_le_left _ _
          linarith
        have hseg_diff : seg (tStar + δ) - seg tStar = δ • (u - w) := by
          ext r; change ((1 - (tStar + δ)) * w r + (tStar + δ) * u r) -
            ((1 - tStar) * w r + tStar * u r) = δ * (u r - w r); ring
        have hdist_lt : dist (seg (tStar + δ)) (seg tStar) < ρ := by
          rw [dist_eq_norm, hseg_diff, norm_smul, Real.norm_of_nonneg hδ_pos.le]
          have hδ_le : δ ≤ ρ / (2 * (‖u - w‖ + 1)) := min_le_right _ _
          have h1 : δ * ‖u - w‖ ≤ (ρ / (2 * (‖u - w‖ + 1))) * ‖u - w‖ :=
            mul_le_mul_of_nonneg_right hδ_le (norm_nonneg _)
          have h2 : (ρ / (2 * (‖u - w‖ + 1))) * ‖u - w‖ < ρ := by
            rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
            nlinarith [norm_nonneg (u - w)]
          exact h1.trans_lt h2
        have hmem_new : tStar + δ ∈ St :=
          ⟨⟨by linarith [htStar_Icc.1], ht1_le⟩, interior_subset (hball hdist_lt)⟩
        have hle := le_csSup hSt_bdd hmem_new
        linarith
      -- `seg tStar ∈ chartGridClosedBox L R z` (by convexity of `chartGridClosedBox`)
      have hconv : ∀ (t a b x y : ℝ), 0 ≤ t → t ≤ 1 → a ≤ x → x ≤ b → a ≤ y → y ≤ b →
          a ≤ (1 - t) * x + t * y ∧ (1 - t) * x + t * y ≤ b :=
        fun t a b x y ht0 ht1 h1 h2 h3 h4 => ⟨by nlinarith, by nlinarith⟩
      have hseg_box : seg tStar ∈ chartGridClosedBox L R z := fun r =>
        hconv tStar _ _ (w r) (u r) htStar_Icc.1 htStar_Icc.2
          (hHO_sub_Cl z hw_in_HO r).1 (hHO_sub_Cl z hw_in_HO r).2 (hu_box r).1 (hu_box r).2
      have hseam_mem : A.chart k (seg tStar) ∈ A.seam := A.face_subset_seam k ⟨seg tStar, hfront, rfl⟩
      have hdist_seam : ‖A.chart k w - A.chart k (seg tStar)‖ ≤ 4 * Real.sqrt (d : ℝ) * (L : ℝ) / R := by
        have hbi := (A.chart_biLipschitz k w (seg tStar)
          (hbox_sub2 (hHO_sub_Cl z hw_in_HO)) (hbox_sub2 hseg_box)).2
        calc ‖A.chart k w - A.chart k (seg tStar)‖
            ≤ (1 + ε) * ‖w - seg tStar‖ := hbi
          _ ≤ 2 * (Real.sqrt (d : ℝ) * ((L : ℝ) / R)) := by
              gcongr; linarith; exact hbox_dist (seg tStar) hseg_box
          _ = 2 * Real.sqrt (d : ℝ) * (L : ℝ) / R := by ring
          _ ≤ 4 * Real.sqrt (d : ℝ) * (L : ℝ) / R := by
              have hnn : 0 ≤ Real.sqrt (d : ℝ) * (L : ℝ) := by positivity
              exact div_le_div_of_nonneg_right (by linarith) hR_pos.le
      calc Metric.infDist (A.chart k w) A.seam
          ≤ dist (A.chart k w) (A.chart k (seg tStar)) := Metric.infDist_le_dist_of_mem hseam_mem
        _ = ‖A.chart k w - A.chart k (seg tStar)‖ := dist_eq_norm _ _
        _ ≤ 4 * Real.sqrt (d : ℝ) * (L : ℝ) / R := hdist_seam
  -- Convert `seam_tubular_bound` to `m_res ≤ C_res * R^(d - 1)`.
  have hm_res_bound : (m_res : ℝ) ≤ C_res * R ^ (d - 1) := by
    have hδ_pos : 0 < 4 * Real.sqrt (d : ℝ) * (L : ℝ) / R := by positivity
    have htub := A.seam_tubular_bound (4 * Real.sqrt (d : ℝ) * (L : ℝ) / R) hδ_pos
    have hvol_le : (M.volMeasure M_res).toReal ≤ A.seamConst * (4 * Real.sqrt (d : ℝ) * (L : ℝ) / R) :=
      (ENNReal.toReal_mono (measure_ne_top M.volMeasure _) (measure_mono hMres_seam)).trans htub
    rw [hMres_vol_m] at hvol_le
    have hNRd : (N : ℝ) / M.vol = R ^ d := by
      have h1 := microScale_rpow_d M.vol_pos hd_pos (by omega : 0 < N)
      simpa [R, Real.rpow_natCast] using h1.symm
    have hRd : R ^ d = R ^ (d - 1) * R := by rw [← pow_succ, Nat.sub_add_cancel hd_pos]
    have hmul := mul_le_mul_of_nonneg_right hvol_le (div_nonneg hN_pos.le M.vol_pos.le)
    have hlhs : (m_res : ℝ) * (M.vol / (N : ℝ)) * ((N : ℝ) / M.vol) = (m_res : ℝ) := by
      field_simp [M.vol_pos.ne', hN_pos.ne']
    have hrhs : A.seamConst * (4 * Real.sqrt (d : ℝ) * (L : ℝ) / R) * ((N : ℝ) / M.vol) =
        (4 * Real.sqrt (d : ℝ) * (L : ℝ) * A.seamConst) * R ^ (d - 1) := by
      rw [hNRd, hRd]; field_simp [hR_pos.ne']
    rw [hlhs, hrhs] at hmul
    have hC_ge : 4 * Real.sqrt (d : ℝ) * (L : ℝ) * A.seamConst ≤ C_res := by dsimp [C_res]; linarith
    exact hmul.trans (mul_le_mul_of_nonneg_right hC_ge (by positivity))
  refine ⟨K, m_res, chartIdx, gridOff, Q, M_res, hKm, hm_res_bound,
    fun _ => rfl, fun q => (htile_spec q).1, fun q => (htile_spec q).2,
    hQ_meas, hMres_meas, Set.sdiff_subset, hQ_disj,
    fun q => disjoint_sdiff_self_right.mono_left (Set.subset_iUnion Q q),
    hcover_M, hQ_vol, hMres_vol_m⟩

end SphericalCrystallization
