-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SphericalCrystallization.Sphere.Defs
import Mathlib.Tactic.Linarith
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Analysis.Normed.Lp.PiLp

/-! # Finite atlases with small distortion and thin seams -/

public section

namespace SphericalCrystallization

open scoped Topology ENNReal
open MeasureTheory Filter

private def atlasBox (d : ℕ) (t : ℝ) : Set (Euc d) :=
  {w | ∀ r : Fin d, |w r| ≤ t}

/-- Assign each point of a finite cover to its first patch. -/
private def orderedPiece {α : Type*} {K : ℕ} (P : Fin K → Set α)
    (k : Fin K) : Set α :=
  P k \ ⋃ j : Fin K, ⋃ (_ : j < k), P j

private theorem orderedPiece_measurable {α : Type*} [MeasurableSpace α] {K : ℕ}
    (P : Fin K → Set α) (hP : ∀ k, MeasurableSet (P k)) (k : Fin K) :
    MeasurableSet (orderedPiece P k) := by
  classical
  exact (hP k).diff
    (MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ => hP j)

private theorem orderedPiece_pairwiseDisjoint {α : Type*} {K : ℕ}
    (P : Fin K → Set α) :
    Pairwise (fun j k => Disjoint (orderedPiece P j) (orderedPiece P k)) := by
  intro j k hjk
  apply Set.disjoint_left.mpr
  intro x hxj hxk
  rcases lt_or_gt_of_ne hjk with hjk | hkj
  · exact hxk.2
      (Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨hjk, hxj.1⟩⟩)
  · exact hxj.2
      (Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨hkj, hxk.1⟩⟩)

private theorem orderedPiece_iUnion {α : Type*} {K : ℕ}
    (P : Fin K → Set α) :
    (⋃ k, orderedPiece P k) = ⋃ k, P k := by
  classical
  ext x
  constructor
  · intro hx
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hx
    exact Set.mem_iUnion.mpr ⟨k, hk.1⟩
  · intro hx
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hx
    let I : Finset (Fin K) := Finset.univ.filter fun j => x ∈ P j
    have hI : I.Nonempty := by
      refine ⟨k, ?_⟩
      simp [I, hk]
    let j : Fin K := I.min' hI
    have hjI : j ∈ I := Finset.min'_mem I hI
    have hxj : x ∈ P j := (Finset.mem_filter.mp hjI).2
    refine Set.mem_iUnion.mpr ⟨j, hxj, ?_⟩
    intro hxEarlier
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hxEarlier
    obtain ⟨hij, hxi⟩ := Set.mem_iUnion.mp hi
    have hiI : i ∈ I := by
      simp [I, hxi]
    have hji : j ≤ i := Finset.min'_le I i hiI
    exact (not_lt_of_ge hji) hij

/-- The relative boundaries of the disjointized patches lie in the relative
boundaries of the original closed patches. -/
private theorem orderedPiece_frontier_subset {α : Type*} [TopologicalSpace α]
    {K : ℕ} (P : Fin K → Set α) {S seam : Set α}
    (hP : ∀ k, IsClosed (P k)) (hPS : ∀ k, P k ⊆ S)
    (hfront : ∀ k, S ∩ closure (P k) ∩ closure (S \ P k) ⊆ seam)
    (k : Fin K) :
    S ∩ closure (orderedPiece P k) ∩
      closure (S \ orderedPiece P k) ⊆ seam := by
  classical
  intro x hx
  have hxS : x ∈ S := hx.1.1
  have hxcl : x ∈ closure (orderedPiece P k) := hx.1.2
  have hxcomp : x ∈ closure (S \ orderedPiece P k) := hx.2
  have hclPk : closure (orderedPiece P k) ⊆ P k :=
    closure_minimal (fun _ hy => hy.1) (hP k)
  have hxPk : x ∈ P k := hclPk hxcl
  let T : Set α := ⋃ j : Fin K, ⋃ (_ : j < k), P j
  have hT : IsClosed T := by
    dsimp [T]
    exact isClosed_iUnion_of_finite fun j =>
      isClosed_iUnion_of_finite fun _ => hP j
  have hcomp : S \ orderedPiece P k ⊆ (S \ P k) ∪ T := by
    intro y hy
    by_cases hyP : y ∈ P k
    · right
      by_contra hyT
      exact hy.2 ⟨hyP, hyT⟩
    · exact Or.inl ⟨hy.1, hyP⟩
  have hxUnion : x ∈ closure (S \ P k) ∪ T := by
    have hx' := (closure_mono hcomp) hxcomp
    simpa only [closure_union, hT.closure_eq] using hx'
  rcases hxUnion with hxOutside | hxEarlier
  · exact hfront k ⟨⟨hxS, subset_closure hxPk⟩, hxOutside⟩
  · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hxEarlier
    obtain ⟨hjk, hxj⟩ := Set.mem_iUnion.mp hj
    have hpieceOutside : orderedPiece P k ⊆ S \ P j := by
      intro y hy
      refine ⟨hPS k hy.1, ?_⟩
      intro hyj
      exact hy.2
        (Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨hjk, hyj⟩⟩)
    exact hfront j
      ⟨⟨hxS, subset_closure hxj⟩, (closure_mono hpieceOutside) hxcl⟩

private theorem volChart_injOn {d m : ℕ} {S : Set (Euc m)}
    {μ : Measure (Euc m)} {x : Euc m} {a η : ℝ}
    {ψ : Euc d → Euc m} (hψ : IsVolChart S μ x a η ψ) (hη : η < 1) :
    Set.InjOn ψ (Metric.ball (0 : Euc d) a) := by
  intro w hw w' hw' heq
  have hl := hψ.lower w hw w' hw'
  rw [heq, sub_self, norm_zero] at hl
  have hpos : 0 < 1 - η := by linarith
  have hn : ‖w - w'‖ ≤ 0 := by
    apply le_of_not_gt
    intro hnpos
    exact (not_lt_of_ge hl) (mul_pos hpos hnpos)
  exact sub_eq_zero.mp
    (norm_eq_zero.mp (le_antisymm hn (norm_nonneg (w - w'))))

private theorem volChart_continuousOn {d m : ℕ} {S : Set (Euc m)}
    {μ : Measure (Euc m)} {x : Euc m} {a η : ℝ}
    {ψ : Euc d → Euc m} (hψ : IsVolChart S μ x a η ψ) (hη : 0 < η) :
    ContinuousOn ψ (Metric.ball (0 : Euc d) a) := by
  intro w hw
  apply Metric.continuousWithinAt_iff.mpr
  intro r hr
  have hC : 0 < 1 + η := by linarith
  refine ⟨r / (1 + η), div_pos hr hC, ?_⟩
  intro w' hw' hdist
  have hdist' : ‖w' - w‖ < r / (1 + η) := by
    simpa only [dist_eq_norm] using hdist
  have hsmall : (1 + η) * ‖w' - w‖ < r := by
    have ht := (lt_div_iff₀ hC).mp hdist'
    nlinarith only [ht]
  simpa only [dist_eq_norm] using
    (lt_of_le_of_lt (hψ.upper w' hw' w hw) hsmall)

/-- Geometric cover and seam data, before disjointization and conversion of
the distortion parameter. -/
private structure FiniteChartSeamData (d m : ℕ) (S : Set (Euc m))
    (μ : Measure (Euc m)) (η : ℝ) where
  numCharts : ℕ
  numCharts_pos : 0 < numCharts
  radius : ℝ
  halfSide : Fin numCharts → ℝ
  halfSide_pos : ∀ k, 0 < halfSide k
  center : Fin numCharts → Euc m
  chart : Fin numCharts → Euc d → Euc m
  chart_spec : ∀ k, IsVolChart S μ (center k) radius η (chart k)
  box_subset_ball :
    ∀ k, atlasBox d (2 * halfSide k) ⊆ Metric.ball (0 : Euc d) radius
  patch : Fin numCharts → Set (Euc m)
  patch_eq : ∀ k, patch k = chart k '' atlasBox d (halfSide k)
  patch_compact : ∀ k, IsCompact (patch k)
  patch_cover : (⋃ k, patch k) = S
  seam : Set (Euc m)
  seam_compact : IsCompact seam
  seamConst : ℝ
  seamConst_pos : 0 < seamConst
  patch_frontier_subset_seam :
    ∀ k, S ∩ closure (patch k) ∩ closure (S \ patch k) ⊆ seam
  face_subset_seam :
    ∀ k, chart k '' frontier (atlasBox d (halfSide k)) ⊆ seam
  seam_tubular_bound :
    ∀ δ : ℝ, 0 < δ →
      (μ {x ∈ S | Metric.infDist x seam ≤ δ}).toReal ≤ seamConst * δ
  crossRadius : ℝ
  crossRadius_pos : 0 < crossRadius
  cross_piece_hits_seam :
    ∀ j k : Fin numCharts, j ≠ k →
      ∀ x ∈ orderedPiece patch j, ∀ y ∈ orderedPiece patch k,
        ‖x - y‖ ≤ crossRadius →
          Metric.infDist x seam ≤ 2 * ‖x - y‖

private def openBox (d : ℕ) (t : ℝ) : Set (Euc d) := {w | ∀ r : Fin d, |w r| < t}

private theorem openBox_subset (d : ℕ) (t : ℝ) : openBox d t ⊆ atlasBox d t := fun _ hw r => (hw r).le

private theorem continuous_abs_coord {d : ℕ} (r : Fin d) : Continuous fun w : Euc d => |w r| :=
  (EuclideanSpace.proj (𝕜 := ℝ) r).continuous.abs

private theorem isOpen_openBox (d : ℕ) (t : ℝ) : IsOpen (openBox d t) := by
  have h : openBox d t = ⋂ r : Fin d, {w : Euc d | |w r| < t} := by ext w; simp [openBox]
  rw [h]
  exact isOpen_iInter_of_finite fun r => isOpen_lt (continuous_abs_coord r) continuous_const

private theorem norm_le_of_mem_box {d : ℕ} {t : ℝ} {w : Euc d} (hw : w ∈ atlasBox d t) : ‖w‖ ≤ d * t := by
  have h1 : ‖w‖ ≤ ∑ r, |w r| := by
    rw [EuclideanSpace.norm_eq]
    refine Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun r _ => abs_nonneg _, ?_⟩
    simp only [Real.norm_eq_abs]
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun r _ => abs_nonneg _
  refine h1.trans ((Finset.sum_le_sum fun r _ => hw r).trans ?_)
  simp

private theorem isCompact_atlasBox (d : ℕ) (t : ℝ) : IsCompact (atlasBox d t) := by
  have h : atlasBox d t = ⋂ r : Fin d, {w : Euc d | |w r| ≤ t} := by ext w; simp [atlasBox]
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · rw [h]
    exact isClosed_iInter fun r => isClosed_le (continuous_abs_coord r) continuous_const
  · refine (Metric.isBounded_closedBall (x := (0 : Euc d)) (r := d * t)).subset fun w hw => ?_
    exact mem_closedBall_zero_iff.mpr (norm_le_of_mem_box hw)

private theorem mem_frontier_box {d : ℕ} {t : ℝ} (ht : 0 < t) {w : Euc d} (hw : w ∈ atlasBox d t)
    (hwo : w ∉ openBox d t) : w ∈ frontier (atlasBox d t) := by
  rw [(isCompact_atlasBox d t).isClosed.frontier_eq]
  refine ⟨hw, fun hint => ?_⟩
  have h1 : ∃ r, t ≤ |w r| := by
    by_contra h
    push Not at h
    exact hwo h
  obtain ⟨r, hr⟩ := h1
  have hc : Tendsto (fun s : ℝ => (1 + s) • w) (𝓝[>] 0) (𝓝 w) := by
    have h2 : Continuous fun s : ℝ => (1 + s) • w := by fun_prop
    have h3 := h2.tendsto 0
    simp only [add_zero, one_smul] at h3
    exact h3.mono_left nhdsWithin_le_nhds
  have h4 : ∀ᶠ s : ℝ in 𝓝[>] 0, (1 + s) • w ∈ atlasBox d t :=
    (hc.eventually (isOpen_interior.mem_nhds hint)).mono fun s hs => interior_subset hs
  obtain ⟨s, hs, hs0⟩ := (h4.and self_mem_nhdsWithin).exists
  have h5 := hs r
  have hs1 : (0 : ℝ) < s := hs0
  rw [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (by linarith)] at h5
  nlinarith

private theorem exists_eq_of_mem_frontier {d : ℕ} {t : ℝ} {w : Euc d}
    (hw : w ∈ frontier (atlasBox d t)) : ∃ r, |w r| = t := by
  rw [(isCompact_atlasBox d t).isClosed.frontier_eq] at hw
  by_contra h
  push Not at h
  exact hw.2 (interior_maximal (openBox_subset d t) (isOpen_openBox d t)
    fun r => lt_of_le_of_ne (hw.1 r) (h r))

/-- Points of a ball with one coordinate close to `h` or `-h`. -/
private def boxShell (d : ℕ) (a h δ : ℝ) : Set (Euc d) :=
  {w ∈ Metric.ball (0 : Euc d) a | ∃ i, |(|w i| - h)| ≤ δ}

private theorem measurableSet_boxShell (d : ℕ) (a h δ : ℝ) : MeasurableSet (boxShell d a h δ) := by
  have h1 : {w : Euc d | ∃ i, |(|w i| - h)| ≤ δ} = ⋃ i, {w : Euc d | |(|w i| - h)| ≤ δ} := by ext w; simp
  have h2 : MeasurableSet {w : Euc d | ∃ i, |(|w i| - h)| ≤ δ} := by
    rw [h1]
    exact MeasurableSet.iUnion fun i => (isClosed_le ((continuous_abs_coord i).sub continuous_const).abs
      continuous_const).measurableSet
  exact measurableSet_ball.inter h2

private theorem volume_boxShell_le {d : ℕ} {a h δ : ℝ} (ha : 0 ≤ a) (hδ : 0 ≤ δ) :
    volume (boxShell d a h δ) ≤ ENNReal.ofReal (d * (4 * δ * (2 * a) ^ (d - 1))) := by
  classical
  let I : Set ℝ := Set.Icc (h - δ) (h + δ) ∪ Set.Icc (-h - δ) (-h + δ)
  let Q : Fin d → Set (Fin d → ℝ) := fun i =>
    Set.univ.pi fun r => if r = i then I else Set.Icc (-a) a
  have hQm : ∀ i, MeasurableSet (Q i) := fun i => MeasurableSet.univ_pi fun r => by
    split_ifs
    · exact measurableSet_Icc.union measurableSet_Icc
    · exact measurableSet_Icc
  have hsub : boxShell d a h δ ⊆ ⋃ i, WithLp.ofLp ⁻¹' Q i := by
    rintro w ⟨hw, i, hi⟩
    refine Set.mem_iUnion.mpr ⟨i, fun r _ => ?_⟩
    by_cases hr : r = i
    · subst hr
      simp only [↓reduceIte]
      obtain ⟨h1, h2⟩ := abs_le.mp hi
      rcases abs_cases (w r) with ⟨h3, -⟩ | ⟨h3, -⟩
      · exact Or.inl ⟨by linarith, by linarith⟩
      · exact Or.inr ⟨by linarith, by linarith⟩
    · simp only [hr, ↓reduceIte]
      refine abs_le.mp ?_
      have h1 : ‖w r‖ ≤ ‖w‖ := PiLp.norm_apply_le w r
      rw [Real.norm_eq_abs] at h1
      exact h1.trans (mem_ball_zero_iff.mp hw).le
  have hI : volume I ≤ ENNReal.ofReal (4 * δ) := by
    refine (measure_union_le _ _).trans ?_
    rw [Real.volume_Icc, Real.volume_Icc, ← ENNReal.ofReal_add (by linarith) (by linarith)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hQv : ∀ i, volume (WithLp.ofLp ⁻¹' Q i : Set (Euc d)) ≤
      ENNReal.ofReal (4 * δ * (2 * a) ^ (d - 1)) := by
    intro i
    rw [(PiLp.volume_preserving_ofLp (Fin d)).measure_preimage (hQm i).nullMeasurableSet, volume_pi_pi,
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    have h1 : ∏ r ∈ Finset.univ.erase i, volume (if r = i then I else Set.Icc (-a) a) =
        ENNReal.ofReal ((2 * a) ^ (d - 1)) := by
      rw [Finset.prod_congr rfl fun r hr => by rw [ite_eq_right (Finset.ne_of_mem_erase hr)],
        Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
        Fintype.card_fin, Real.volume_Icc, ← ENNReal.ofReal_pow (by linarith)]
      congr 2
      ring
    rw [h1, ite_eq_left rfl, ENNReal.ofReal_mul (by positivity)]
    gcongr
  refine (measure_mono hsub).trans ((measure_iUnion_le _).trans ?_)
  rw [tsum_fintype]
  refine (Finset.sum_le_sum fun i _ => hQv i).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity)]

private theorem finite_chart_seam_data {d m : ℕ} (hd : 1 ≤ d)
    {S : Set (Euc m)} (hS : IsCompact S) (hne : S.Nonempty)
    {μ : Measure (Euc m)} [IsFiniteMeasure μ] {η a : ℝ} (ha : 0 < a)
    (hch : ∀ x ∈ S, ∃ ψ : Euc d → Euc m, IsVolChart S μ x a η ψ)
    (hpath : ∃ ρ : ℝ, 0 < ρ ∧ ∀ x ∈ S, ∀ y ∈ S, ‖x - y‖ ≤ ρ →
      ∃ γ : ℝ → Euc m, ContinuousOn γ (Set.Icc 0 1) ∧ γ 0 = x ∧ γ 1 = y ∧
        ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ S ∧ ‖x - γ t‖ ≤ 2 * ‖x - y‖)
    (hη : 0 < η) (hη2 : η < 1 / 2) :
    ∃ A : FiniteChartSeamData d m S μ η, ∀ k, A.center k ∈ S ∧
      ∀ y ∈ A.patch k, ‖y - A.center k‖ ≤ a := by
  classical
  choose! ψ hψ using hch
  obtain ⟨ρ, hρ, hpath⟩ := hpath
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  set h := a / (8 * d) with hh
  have hh0 : 0 < h := by positivity
  have hdh : d * h = a / 8 := by rw [hh]; field_simp
  have hbox1 : ∀ w ∈ atlasBox d h, ‖w‖ ≤ a / 8 := fun w hw => (norm_le_of_mem_box hw).trans hdh.le
  have hbox2 : atlasBox d (2 * h) ⊆ Metric.ball (0 : Euc d) a := fun w hw => by
    rw [mem_ball_zero_iff]
    have := norm_le_of_mem_box hw
    have e : d * (2 * h) = a / 4 := by linarith
    linarith
  have hboxb : atlasBox d h ⊆ Metric.ball (0 : Euc d) a := fun w hw => by
    rw [mem_ball_zero_iff]; linarith [hbox1 w hw]
  have hopenb : openBox d h ⊆ Metric.ball (0 : Euc d) a := (openBox_subset d h).trans hboxb
  -- a finite cover by the images of open boxes
  have hV : ∀ x : S, ∃ V, IsOpen V ∧ ψ x '' openBox d h = S ∩ V := fun x =>
    (hψ x x.2).open_image _ hopenb (isOpen_openBox d h)
  choose V hVo hVe using hV
  have hcover : S ⊆ ⋃ x : S, V x := by
    intro x hx
    have h1 : x ∈ S ∩ V ⟨x, hx⟩ := by
      rw [← hVe ⟨x, hx⟩]
      exact ⟨0, fun r => by simpa using hh0, (hψ x hx).map_zero⟩
    exact Set.mem_iUnion.mpr ⟨⟨x, hx⟩, h1.2⟩
  obtain ⟨T, hT⟩ := hS.elim_finite_subcover V hVo hcover
  set e := T.equivFin with he
  let ctr : Fin T.card → S := fun k => (e.symm k : S)
  let ch : Fin T.card → Euc d → Euc m := fun k => ψ (ctr k)
  have hchart : ∀ k, IsVolChart S μ (ctr k) a η (ch k) := fun k => hψ _ (ctr k).2
  let P : Fin T.card → Set (Euc m) := fun k => ch k '' atlasBox d h
  have hcont : ∀ k, ContinuousOn (ch k) (Metric.ball 0 a) := fun k => volChart_continuousOn (hchart k) hη
  have hPc : ∀ k, IsCompact (P k) := fun k => (isCompact_atlasBox d h).image_of_continuousOn
    ((hcont k).mono hboxb)
  have hPS : ∀ k, P k ⊆ S := by
    rintro k _ ⟨w, hw, rfl⟩
    exact (hchart k).mem w (hboxb hw)
  have hPcover : (⋃ k, P k) = S := by
    refine Set.Subset.antisymm (Set.iUnion_subset hPS) fun x hx => ?_
    obtain ⟨y, hyT, hy⟩ := Set.mem_iUnion₂.mp (hT hx)
    have h1 : x ∈ ψ y '' openBox d h := by rw [hVe y]; exact ⟨hx, hy⟩
    obtain ⟨w, hw, hwx⟩ := h1
    refine Set.mem_iUnion.mpr ⟨e ⟨y, hyT⟩, w, openBox_subset d h hw, ?_⟩
    change ψ (e.symm (e ⟨y, hyT⟩) : S) w = x
    rw [Equiv.symm_apply_apply]
    exact hwx
  have hcard : 0 < T.card := by
    obtain ⟨x, hx⟩ := hne
    rw [← hPcover] at hx
    obtain ⟨k, -⟩ := Set.mem_iUnion.mp hx
    exact Fin.pos k
  set seam : Set (Euc m) := ⋃ k, ch k '' frontier (atlasBox d h) with hseam
  have hfb : frontier (atlasBox d h) ⊆ atlasBox d h := (isCompact_atlasBox d h).isClosed.frontier_subset
  have hseamc : IsCompact seam := isCompact_iUnion fun k =>
    ((isCompact_atlasBox d h).of_isClosed_subset isClosed_frontier hfb).image_of_continuousOn
      ((hcont k).mono (hfb.trans hboxb))
  have hfront : ∀ k, S ∩ closure (P k) ∩ closure (S \ P k) ⊆ seam := by
    rintro k x ⟨⟨hx, hxP⟩, hxc⟩
    rw [(hPc k).isClosed.closure_eq] at hxP
    obtain ⟨w, hw, rfl⟩ := hxP
    by_cases hwo : w ∈ openBox d h
    · exfalso
      have h1 : ch k w ∈ S ∩ V (ctr k) := by rw [← hVe (ctr k)]; exact ⟨w, hwo, rfl⟩
      obtain ⟨y, hyV, hyS, hyP⟩ := mem_closure_iff.mp hxc _ (hVo (ctr k)) h1.2
      have h2 : y ∈ ψ (ctr k) '' openBox d h := by rw [hVe (ctr k)]; exact ⟨hyS, hyV⟩
      exact hyP (Set.image_mono (openBox_subset d h) h2)
    · exact Set.mem_iUnion.mpr ⟨k, w, mem_frontier_box hh0 hw hwo, rfl⟩
  have hseamne : seam.Nonempty := by
    let w : Euc d := (EuclideanSpace.equiv (Fin d) ℝ).symm fun _ => h
    have hw : w ∈ atlasBox d h := fun r => by simp [w, abs_of_pos hh0]
    have hwo : w ∉ openBox d h := fun hlt => by
      have := hlt ⟨0, hd⟩
      simp [w, abs_of_pos hh0] at this
    exact ⟨_, Set.mem_iUnion.mpr ⟨⟨0, hcard⟩, w, mem_frontier_box hh0 hw hwo, rfl⟩⟩
  -- the neighborhood of the seam
  set M := (μ Set.univ).toReal with hM
  have hM0 : 0 ≤ M := ENNReal.toReal_nonneg
  set C₀ : ℝ := T.card * (d * (8 * (2 * a) ^ (d - 1))) with hC₀
  have hC₀0 : 0 ≤ C₀ := by positivity
  have htube : ∀ δ : ℝ, 0 < δ →
      (μ {x ∈ S | Metric.infDist x seam ≤ δ}).toReal ≤ (M / (a / 32) + C₀ + 1) * δ := by
    intro δ hδ
    rcases le_or_gt (a / 32) δ with hδa | hδa
    · have h1 : (μ {x ∈ S | Metric.infDist x seam ≤ δ}).toReal ≤ M :=
        ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Set.subset_univ _))
      have h2 : M ≤ M / (a / 32) * δ := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        gcongr
      nlinarith [mul_nonneg hC₀0 hδ.le]
    have hsub : {x ∈ S | Metric.infDist x seam ≤ δ} ⊆ ⋃ k, ch k '' boxShell d a h (2 * δ) := by
      rintro x ⟨hx, hxδ⟩
      obtain ⟨y, hy, hxy⟩ := hseamc.exists_infDist_eq_dist hseamne x
      rw [hxy, dist_eq_norm] at hxδ
      obtain ⟨k, w₀, hw₀, rfl⟩ := Set.mem_iUnion.mp hy
      have hw₀b := hfb hw₀
      have h1 := (hchart k).upper w₀ (hboxb hw₀b) 0 (Metric.mem_ball_self ha)
      rw [(hchart k).map_zero, sub_zero] at h1
      have h2 := hbox1 w₀ hw₀b
      have h3 : ‖x - ctr k‖ < a / 2 := by
        have h4 := norm_sub_le_norm_sub_add_norm_sub x (ch k w₀) (ctr k : Euc m)
        nlinarith [norm_nonneg w₀]
      obtain ⟨w, hw, rfl⟩ := (hchart k).surj x hx h3
      have h5 := (hchart k).lower w hw w₀ (hboxb hw₀b)
      have h6 : ‖w - w₀‖ ≤ 2 * δ := by nlinarith [norm_nonneg (w - w₀)]
      obtain ⟨i, hi⟩ := exists_eq_of_mem_frontier hw₀
      refine Set.mem_iUnion.mpr ⟨k, w, ⟨hw, i, ?_⟩, rfl⟩
      rw [← hi]
      refine (abs_abs_sub_abs_le (w i) (w₀ i)).trans (le_trans ?_ h6)
      simpa using PiLp.norm_apply_le (w - w₀) i
    have h1 : μ {x ∈ S | Metric.infDist x seam ≤ δ} ≤ ENNReal.ofReal (C₀ * δ) := by
      refine (measure_mono hsub).trans ((measure_iUnion_le _).trans ?_)
      rw [tsum_fintype]
      have h2 : ∀ k ∈ (Finset.univ : Finset (Fin T.card)), μ (ch k '' boxShell d a h (2 * δ)) ≤
          ENNReal.ofReal (d * (8 * (2 * a) ^ (d - 1)) * δ) := by
        intro k _
        rw [(hchart k).vol _ (fun w hw => hw.1) (measurableSet_boxShell d a h (2 * δ))]
        refine (volume_boxShell_le ha.le (by positivity)).trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
        ring
      refine (Finset.sum_le_sum h2).trans ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (by positivity), hC₀]
      exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))
    refine (ENNReal.toReal_le_of_le_ofReal (by positivity) h1).trans ?_
    have h3 : 0 ≤ M / (a / 32) := by positivity
    nlinarith
  refine ⟨{
    numCharts := T.card
    numCharts_pos := hcard
    radius := a
    halfSide := fun _ => h
    halfSide_pos := fun _ => hh0
    center := fun k => ctr k
    chart := ch
    chart_spec := hchart
    box_subset_ball := fun _ => hbox2
    patch := P
    patch_eq := fun _ => rfl
    patch_compact := hPc
    patch_cover := hPcover
    seam := seam
    seam_compact := hseamc
    seamConst := M / (a / 32) + C₀ + 1
    seamConst_pos := by positivity
    patch_frontier_subset_seam := hfront
    face_subset_seam := fun k => Set.subset_iUnion (fun k => ch k '' frontier (atlasBox d h)) k
    seam_tubular_bound := htube
    crossRadius := ρ
    crossRadius_pos := hρ
    cross_piece_hits_seam := ?_ }, fun k => ⟨(ctr k).2, ?_⟩⟩
  swap
  · rintro _ ⟨w, hw, rfl⟩
    have h1 := (hchart k).upper w (hboxb hw) 0 (Metric.mem_ball_self ha)
    rw [(hchart k).map_zero, sub_zero] at h1
    have h2 := hbox1 w hw
    change ‖ch k w - ctr k‖ ≤ a
    nlinarith [norm_nonneg w]
  intro j k hjk x hx y hy hxy
  have hxS : x ∈ S := hPS j hx.1
  have hyS : y ∈ S := hPS k hy.1
  obtain ⟨γ, hγc, hγ0, hγ1, hγ⟩ := hpath x hxS y hyS hxy
  have hy' : y ∉ orderedPiece P j := fun h1 =>
    Set.disjoint_left.mp (orderedPiece_pairwiseDisjoint P hjk) h1 hy
  -- the path meets the relative boundary of the piece of `x`
  have hconn : IsPreconnected (γ '' Set.Icc 0 1) := isPreconnected_Icc.image γ hγc
  have hsub : γ '' Set.Icc 0 1 ⊆ closure (orderedPiece P j) ∪ closure (S \ orderedPiece P j) := by
    rintro _ ⟨t, ht, rfl⟩
    by_cases h1 : γ t ∈ orderedPiece P j
    · exact Or.inl (subset_closure h1)
    · exact Or.inr (subset_closure ⟨(hγ t ht).1, h1⟩)
  obtain ⟨p, ⟨t, ht, rfl⟩, hp1, hp2⟩ := isPreconnected_closed_iff.mp hconn _ _ isClosed_closure
    isClosed_closure hsub
    ⟨x, ⟨0, Set.left_mem_Icc.mpr zero_le_one, hγ0⟩, subset_closure hx⟩
    ⟨y, ⟨1, Set.right_mem_Icc.mpr zero_le_one, hγ1⟩, subset_closure ⟨hyS, hy'⟩⟩
  have hp : γ t ∈ seam := orderedPiece_frontier_subset P (fun j => (hPc j).isClosed) hPS hfront j
    ⟨⟨(hγ t ht).1, hp1⟩, hp2⟩
  exact (Metric.infDist_le_dist_of_mem hp).trans (by rw [dist_eq_norm]; exact (hγ t ht).2)

/-- A chart on a ball restricts to a chart on every smaller ball with the same center. -/
theorem IsVolChart.restrict_radius {d m : ℕ} {S : Set (Euc m)} {μ : Measure (Euc m)} {x : Euc m}
    {a a' η : ℝ} {ψ : Euc d → Euc m} (hψ : IsVolChart S μ x a η ψ) (hη : η ≤ 1 / 2) (ha : 0 < a')
    (haa : a' ≤ a) : IsVolChart S μ x a' η ψ := by
  have hsub : Metric.ball (0 : Euc d) a' ⊆ Metric.ball 0 a := Metric.ball_subset_ball haa
  refine ⟨hψ.map_zero, fun w hw => hψ.mem w (hsub hw), fun E hE hEm => hψ.vol E (hE.trans hsub) hEm,
    fun w hw w' hw' => hψ.lower w (hsub hw) w' (hsub hw'),
    fun w hw w' hw' => hψ.upper w (hsub hw) w' (hsub hw'), fun y hy hyx => ?_,
    fun U hU hUo => hψ.open_image U (hU.trans hsub) hUo⟩
  obtain ⟨w, hw, rfl⟩ := hψ.surj y hy (by linarith)
  have h1 := hψ.lower w hw 0 (Metric.mem_ball_self (ha.trans_le haa))
  rw [hψ.map_zero, sub_zero] at h1
  refine ⟨w, mem_ball_zero_iff.mpr ?_, rfl⟩
  nlinarith [norm_nonneg w]

/-- A compact set with volume preserving charts, in which close points are joined by short paths, has the
finite atlases of `BiLipschitzAtlas`, with pieces as small as we like. -/
theorem HasVolCharts.exists_small_atlas {d m : ℕ} (hd : 1 ≤ d) {S : Set (Euc m)} (hS : IsCompact S)
    (hne : S.Nonempty) {μ : Measure (Euc m)} [IsFiniteMeasure μ] (hc : HasVolCharts d S μ)
    (hpath : ∃ ρ : ℝ, 0 < ρ ∧ ∀ x ∈ S, ∀ y ∈ S, ‖x - y‖ ≤ ρ →
      ∃ γ : ℝ → Euc m, ContinuousOn γ (Set.Icc 0 1) ∧ γ 0 = x ∧ γ 1 = y ∧
        ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ S ∧ ‖x - γ t‖ ≤ 2 * ‖x - y‖)
    {ε κ : ℝ} (hε : 0 < ε) (hε2 : ε < 1 / 2) (hκ : 0 < κ) :
    ∃ A : BiLipschitzAtlas d m S μ ε, ∀ k, ∃ x ∈ S, ∀ z ∈ A.piece k, ‖z - x‖ ≤ κ := by
  have hden : 0 < 1 + ε := by linarith
  let η : ℝ := ε / (1 + ε)
  have hη : 0 < η := div_pos hε hden
  have hη_le : η ≤ ε := by
    change ε / (1 + ε) ≤ ε
    apply (div_le_iff₀ hden).mpr
    nlinarith [sq_nonneg ε]
  have hη2 : η < 1 / 2 := lt_of_le_of_lt hη_le hε2
  have hη1 : η < 1 := by linarith
  have hη_lower : 1 - η = (1 + ε)⁻¹ := by
    dsimp only [η]
    field_simp [ne_of_gt hden] <;> ring
  obtain ⟨a₀, ha₀, hch₀⟩ := hc η hη
  obtain ⟨A, hA⟩ := finite_chart_seam_data hd hS hne (a := min a₀ κ) (lt_min ha₀ hκ) (fun x hx => by
    obtain ⟨ψ, hψ⟩ := hch₀ x hx
    exact ⟨ψ, hψ.restrict_radius hη2.le (lt_min ha₀ hκ) (min_le_left _ _)⟩) hpath hη hη2
  have hpatch_subset : ∀ k, A.patch k ⊆ S := by
    intro k x hx
    rw [← A.patch_cover]
    exact Set.mem_iUnion.mpr ⟨k, hx⟩
  refine ⟨{
    numCharts := A.numCharts
    numCharts_pos := A.numCharts_pos
    halfSide := A.halfSide
    halfSide_pos := A.halfSide_pos
    chart := A.chart
    piece := orderedPiece A.patch
    seam := A.seam
    seam_compact := A.seam_compact
    seamConst := A.seamConst
    seamConst_pos := A.seamConst_pos
    piece_measurable := fun k =>
      orderedPiece_measurable A.patch (fun j => (A.patch_compact j).measurableSet) k
    piece_disjoint := orderedPiece_pairwiseDisjoint A.patch
    piece_cover := (orderedPiece_iUnion A.patch).trans A.patch_cover
    piece_subset_chart := by
      intro k x hx
      have hxP : x ∈ A.patch k := hx.1
      rw [A.patch_eq k] at hxP
      exact hxP
    chart_maps_to := by
      intro k w hw
      exact (A.chart_spec k).mem w (A.box_subset_ball k hw)
    chart_injOn := by
      intro k w hw w' hw' heq
      exact (volChart_injOn (A.chart_spec k) hη1)
        (A.box_subset_ball k hw) (A.box_subset_ball k hw') heq
    chart_continuousOn := by
      intro k
      exact (volChart_continuousOn (A.chart_spec k) hη).mono
        (A.box_subset_ball k)
    chart_vol_preserving := by
      intro k E hE hsub
      exact (A.chart_spec k).vol E (hsub.trans (A.box_subset_ball k)) hE
    chart_biLipschitz := by
      intro k w w' hw hw'
      have hwb := A.box_subset_ball k hw
      have hw'b := A.box_subset_ball k hw'
      constructor
      · have hl := (A.chart_spec k).lower w hwb w' hw'b
        simpa only [hη_lower] using hl
      · calc
          ‖A.chart k w - A.chart k w'‖ ≤ (1 + η) * ‖w - w'‖ :=
            (A.chart_spec k).upper w hwb w' hw'b
          _ ≤ (1 + ε) * ‖w - w'‖ :=
            mul_le_mul_of_nonneg_right
              (by linarith only [hη_le]) (norm_nonneg (w - w'))
    rel_frontier_subset_seam := by
      intro k
      exact orderedPiece_frontier_subset A.patch
        (fun j => (A.patch_compact j).isClosed) hpatch_subset
        A.patch_frontier_subset_seam k
    face_subset_seam := A.face_subset_seam
    seam_tubular_bound := A.seam_tubular_bound
    crossRadius := A.crossRadius
    crossRadius_pos := A.crossRadius_pos
    cross_piece_hits_seam := A.cross_piece_hits_seam
  }, fun k => ⟨A.center k, (hA k).1, fun z hz => ((hA k).2 z hz.1).trans (min_le_right _ _)⟩⟩

/-- A compact set with volume preserving charts, in which close points are joined by short paths, has the
finite atlases of `BiLipschitzAtlas`. -/
theorem HasVolCharts.nonempty_atlas {d m : ℕ} (hd : 1 ≤ d) {S : Set (Euc m)} (hS : IsCompact S)
    (hne : S.Nonempty) {μ : Measure (Euc m)} [IsFiniteMeasure μ] (hc : HasVolCharts d S μ)
    (hpath : ∃ ρ : ℝ, 0 < ρ ∧ ∀ x ∈ S, ∀ y ∈ S, ‖x - y‖ ≤ ρ →
      ∃ γ : ℝ → Euc m, ContinuousOn γ (Set.Icc 0 1) ∧ γ 0 = x ∧ γ 1 = y ∧
        ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ S ∧ ‖x - γ t‖ ≤ 2 * ‖x - y‖)
    {ε : ℝ} (hε : 0 < ε) (hε2 : ε < 1 / 2) : Nonempty (BiLipschitzAtlas d m S μ ε) :=
  let ⟨A, _⟩ := hc.exists_small_atlas hd hS hne hpath hε hε2 one_pos
  ⟨A⟩

end SphericalCrystallization
