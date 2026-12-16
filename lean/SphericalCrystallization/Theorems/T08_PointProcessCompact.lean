-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import SphericalCrystallization.Theorems.T07_EquidistRigidity

@[expose] public section

namespace SphericalCrystallization

open scoped BigOperators Topology ENNReal Matrix Classical
open MeasureTheory Filter

/-! ### Part 1: Stereographic compactification of `Euc d` into the unit sphere `S^d ⊂ ℝ^(d+1)` -/

private lemma euc_symm_apply {n : ℕ} (f : Fin n → ℝ) (i : Fin n) :
    ((EuclideanSpace.equiv (Fin n) ℝ).symm f).ofLp i = f i := rfl

/-- Compact metric model of the one-point compactification of `ℝ^d`: the unit sphere `S^d ⊂ ℝ^(d+1)`. -/
abbrev SpherePt (d : ℕ) : Type := Metric.sphere (0 : Euc (d + 1)) 1

/-- The north pole `(0, …, 0, 1) ∈ S^d`, representing `∞`. -/
noncomputable def northPole (d : ℕ) : SpherePt d :=
  ⟨(EuclideanSpace.equiv (Fin (d + 1)) ℝ).symm (fun i => if i = Fin.last d then (1 : ℝ) else 0), by
    rw [Metric.mem_sphere, dist_zero_right]
    have hsq : ‖(EuclideanSpace.equiv (Fin (d + 1)) ℝ).symm (fun i => if i = Fin.last d then (1 : ℝ) else 0)‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
      simp [Fin.castSucc_ne_last]
    nlinarith [norm_nonneg ((EuclideanSpace.equiv (Fin (d + 1)) ℝ).symm (fun i => if i = Fin.last d then (1 : ℝ) else 0))]⟩

/-- Last coordinate of a sphere point `y ∈ S^d`, lying in `[-1, 1]` and equal to `1` iff `y = northPole d`. -/
def sphereLast {d : ℕ} (y : SpherePt d) : ℝ := y.1.ofLp (Fin.last d)

lemma continuous_sphereLast (d : ℕ) : Continuous (sphereLast (d := d)) := by
  unfold sphereLast
  exact (PiLp.continuous_apply 2 (fun _ : Fin (d + 1) => ℝ) (Fin.last d)).comp continuous_subtype_val

lemma sphereLast_le_one {d : ℕ} (y : SpherePt d) : sphereLast y ≤ 1 := by
  have hny : ‖y.1‖ = 1 := by rw [← dist_zero_right, ← Metric.mem_sphere]; exact y.2
  have h1 : |y.1.ofLp (Fin.last d)| ≤ ‖y.1‖ := PiLp.norm_apply_le y.1 (Fin.last d)
  rw [hny] at h1
  exact (le_abs_self _).trans h1

lemma sphereLast_ge_neg_one {d : ℕ} (y : SpherePt d) : -1 ≤ sphereLast y := by
  have hny : ‖y.1‖ = 1 := by rw [← dist_zero_right, ← Metric.mem_sphere]; exact y.2
  have h1 : |y.1.ofLp (Fin.last d)| ≤ ‖y.1‖ := PiLp.norm_apply_le y.1 (Fin.last d)
  rw [hny] at h1
  unfold sphereLast
  linarith [neg_abs_le (y.1.ofLp (Fin.last d))]

lemma sphereLast_northPole (d : ℕ) : sphereLast (northPole d) = 1 := by
  simp [sphereLast, northPole]

lemma sphereLast_eq_one_iff {d : ℕ} (y : SpherePt d) : sphereLast y = 1 ↔ y = northPole d := by
  constructor
  · intro h
    ext i
    have hny : ‖y.1‖ ^ 2 = 1 := by
      have h1 : ‖y.1‖ = 1 := by rw [← dist_zero_right, ← Metric.mem_sphere]; exact y.2
      rw [h1, one_pow]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc] at hny
    simp only [Real.norm_eq_abs, sq_abs] at hny
    have hlast : (y.1.ofLp (Fin.last d)) ^ 2 = 1 := by rw [show y.1.ofLp (Fin.last d) = 1 from h, one_pow]
    have hsum0 : ∑ j : Fin d, (y.1.ofLp j.castSucc) ^ 2 = 0 := by linarith
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [northPole, euc_symm_apply, ↓reduceIte]; exact h
    · have hj0 : (y.1.ofLp j.castSucc) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun k _ => sq_nonneg _).mp hsum0 j (Finset.mem_univ j)
      have hy0 : y.1.ofLp j.castSucc = 0 := sq_eq_zero_iff.mp hj0
      simp only [northPole, euc_symm_apply, Fin.castSucc_ne_last, ↓reduceIte, hy0]
  · rintro rfl; exact sphereLast_northPole d

lemma sphereLast_lt_one_iff {d : ℕ} (y : SpherePt d) : sphereLast y < 1 ↔ y ≠ northPole d := by
  constructor
  · intro hlt heq; rw [heq, sphereLast_northPole] at hlt; exact lt_irrefl 1 hlt
  · intro hne
    exact lt_of_le_of_ne (sphereLast_le_one y) (fun h => hne ((sphereLast_eq_one_iff y).mp h))

/-- Inverse stereographic embedding `Euc d → SpherePt d`. -/
noncomputable def stereo {d : ℕ} (v : Euc d) : SpherePt d :=
  ⟨(EuclideanSpace.equiv (Fin (d + 1)) ℝ).symm (Fin.snoc (fun i : Fin d => 2 * v.ofLp i / (1 + ‖v‖ ^ 2))
      ((‖v‖ ^ 2 - 1) / (1 + ‖v‖ ^ 2))), by
    rw [Metric.mem_sphere, dist_zero_right]
    have hden : 0 < 1 + ‖v‖ ^ 2 := by positivity
    have hsq : ‖(EuclideanSpace.equiv (Fin (d + 1)) ℝ).symm
        (Fin.snoc (fun i : Fin d => 2 * v.ofLp i / (1 + ‖v‖ ^ 2))
          ((‖v‖ ^ 2 - 1) / (1 + ‖v‖ ^ 2)))‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
      simp only [euc_symm_apply, Fin.snoc_castSucc, Fin.snoc_last, Real.norm_eq_abs, sq_abs]
      have hv_sq : ∑ i : Fin d, (v.ofLp i) ^ 2 = ‖v‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]; refine Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs]
      have hsum : ∑ i : Fin d, (2 * v.ofLp i / (1 + ‖v‖ ^ 2)) ^ 2 =
          4 * ‖v‖ ^ 2 / (1 + ‖v‖ ^ 2) ^ 2 := by
        have h1 : ∀ i : Fin d, (2 * v.ofLp i / (1 + ‖v‖ ^ 2)) ^ 2 =
            (4 / (1 + ‖v‖ ^ 2) ^ 2) * (v.ofLp i) ^ 2 := fun i => by field_simp [hden.ne']; ring
        simp_rw [h1, ← Finset.mul_sum, hv_sq]; ring
      rw [hsum]
      field_simp [hden.ne']; ring
    nlinarith [norm_nonneg ((EuclideanSpace.equiv (Fin (d + 1)) ℝ).symm
        (Fin.snoc (fun i : Fin d => 2 * v.ofLp i / (1 + ‖v‖ ^ 2))
          ((‖v‖ ^ 2 - 1) / (1 + ‖v‖ ^ 2))))]⟩

/-- Stereographic projection `SpherePt d → Euc d` (sending `northPole d` to `0`). -/
noncomputable def stereoInv {d : ℕ} (y : SpherePt d) : Euc d :=
  (EuclideanSpace.equiv (Fin d) ℝ).symm (fun i : Fin d => y.1.ofLp i.castSucc / (1 - sphereLast y))

lemma sphereLast_stereo {d : ℕ} (v : Euc d) :
    sphereLast (stereo v) = (‖v‖ ^ 2 - 1) / (1 + ‖v‖ ^ 2) := by
  simp [sphereLast, stereo]

lemma stereo_ne_northPole {d : ℕ} (v : Euc d) : stereo v ≠ northPole d := by
  rw [← sphereLast_lt_one_iff, sphereLast_stereo]
  have hden : 0 < 1 + ‖v‖ ^ 2 := by positivity
  rw [div_lt_one hden]; linarith

lemma stereoInv_stereo {d : ℕ} (v : Euc d) : stereoInv (stereo v) = v := by
  ext i
  simp only [stereoInv, stereo, sphereLast, euc_symm_apply, Fin.snoc_castSucc, Fin.snoc_last]
  have hden : 0 < 1 + ‖v‖ ^ 2 := by positivity
  have h1 : 1 - (‖v‖ ^ 2 - 1) / (1 + ‖v‖ ^ 2) = 2 / (1 + ‖v‖ ^ 2) := by field_simp [hden.ne']; ring
  rw [h1]; field_simp [hden.ne']

lemma norm_sq_stereoInv {d : ℕ} {y : SpherePt d} (hy : y ≠ northPole d) :
    ‖stereoInv y‖ ^ 2 = (1 + sphereLast y) / (1 - sphereLast y) := by
  have hlt : sphereLast y < 1 := (sphereLast_lt_one_iff y).mpr hy
  have h1m : 0 < 1 - sphereLast y := sub_pos.mpr hlt
  have hny : ‖y.1‖ ^ 2 = 1 := by
    have h1 : ‖y.1‖ = 1 := by rw [← dist_zero_right, ← Metric.mem_sphere]; exact y.2
    rw [h1, one_pow]
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc] at hny
  simp only [Real.norm_eq_abs, sq_abs] at hny
  have hsum : ∑ i : Fin d, (y.1.ofLp i.castSucc) ^ 2 = 1 - (sphereLast y) ^ 2 := by
    unfold sphereLast; linarith
  rw [EuclideanSpace.norm_sq_eq]
  simp only [stereoInv, euc_symm_apply, Real.norm_eq_abs, sq_abs, div_pow, ← Finset.sum_div, hsum]
  field_simp [h1m.ne']; ring

lemma stereo_stereoInv {d : ℕ} {y : SpherePt d} (hy : y ≠ northPole d) :
    stereo (stereoInv y) = y := by
  have hlt : sphereLast y < 1 := (sphereLast_lt_one_iff y).mpr hy
  have h1m : 0 < 1 - sphereLast y := sub_pos.mpr hlt
  have hnsq := norm_sq_stereoInv hy
  have hden : 1 + ‖stereoInv y‖ ^ 2 = 2 / (1 - sphereLast y) := by
    rw [hnsq]; field_simp [h1m.ne']; ring
  ext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [stereo, euc_symm_apply, Fin.snoc_last]
    rw [hden, hnsq]; field_simp [h1m.ne']; unfold sphereLast; ring
  · simp only [stereo, euc_symm_apply, Fin.snoc_castSucc]
    rw [hden]; simp only [stereoInv, euc_symm_apply]; field_simp [h1m.ne']

/-- Radius threshold `r ↦ (r^2 - 1) / (r^2 + 1)` on `[0, ∞)` corresponding to `sphereLast (stereo v)`. -/
noncomputable def radThresh (r : ℝ) : ℝ := (r ^ 2 - 1) / (1 + r ^ 2)

lemma radThresh_lt_one (r : ℝ) : radThresh r < 1 := by
  unfold radThresh
  have hden : 0 < 1 + r ^ 2 := by positivity
  rw [div_lt_one hden]; linarith

lemma radThresh_strictMonoOn : StrictMonoOn radThresh (Set.Ici 0) := by
  intro a ha b hb hab
  unfold radThresh
  have hda : 0 < 1 + a ^ 2 := by positivity
  have hdb : 0 < 1 + b ^ 2 := by positivity
  rw [div_lt_div_iff₀ hda hdb]
  have hsq : a ^ 2 < b ^ 2 := sq_lt_sq' (by linarith [Set.mem_Ici.mp ha]) hab
  nlinarith

lemma sphereLast_lt_radThresh_iff {d : ℕ} {y : SpherePt d} {r : ℝ} (hr : 0 ≤ r) :
    sphereLast y < radThresh r ↔ y ≠ northPole d ∧ ‖stereoInv y‖ < r := by
  constructor
  · intro hlt
    have hy : y ≠ northPole d := (sphereLast_lt_one_iff y).mp (lt_trans hlt (radThresh_lt_one r))
    refine ⟨hy, ?_⟩
    rw [← stereo_stereoInv hy, sphereLast_stereo] at hlt
    by_contra hge; push Not at hge
    have := radThresh_strictMonoOn.monotoneOn hr (norm_nonneg _) hge
    unfold radThresh at this hlt; linarith
  · rintro ⟨hy, hnr⟩
    rw [← stereo_stereoInv hy, sphereLast_stereo]
    exact radThresh_strictMonoOn (norm_nonneg _) hr hnr

lemma sphereLast_le_radThresh_iff {d : ℕ} {y : SpherePt d} {r : ℝ} (hr : 0 ≤ r) :
    sphereLast y ≤ radThresh r ↔ y ≠ northPole d ∧ ‖stereoInv y‖ ≤ r := by
  constructor
  · intro hle
    have hy : y ≠ northPole d := (sphereLast_lt_one_iff y).mp (lt_of_le_of_lt hle (radThresh_lt_one r))
    refine ⟨hy, ?_⟩
    rw [← stereo_stereoInv hy, sphereLast_stereo] at hle
    by_contra hgt; push Not at hgt
    have := radThresh_strictMonoOn hr (norm_nonneg _) hgt
    unfold radThresh at this hle; linarith
  · rintro ⟨hy, hnr⟩
    rw [← stereo_stereoInv hy, sphereLast_stereo]
    exact radThresh_strictMonoOn.monotoneOn (norm_nonneg _) hr hnr

lemma continuous_stereo (d : ℕ) : Continuous (stereo (d := d)) := by
  refine Continuous.subtype_mk ?_ _
  refine (EuclideanSpace.equiv (Fin (d + 1)) ℝ).symm.continuous.comp ?_
  refine continuous_pi fun i => Fin.lastCases ?_ (fun j => ?_) i
  · simp only [Fin.snoc_last]
    exact ((continuous_norm.pow 2).sub continuous_const).div
      (continuous_const.add (continuous_norm.pow 2)) fun v => by positivity
  · simp only [Fin.snoc_castSucc]
    exact (continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) j)).div
      (continuous_const.add (continuous_norm.pow 2)) fun v => by positivity

lemma continuousOn_stereoInv (d : ℕ) : ContinuousOn (stereoInv (d := d)) { y : SpherePt d | y ≠ northPole d } := by
  refine (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.comp_continuousOn ?_
  refine continuousOn_pi.mpr fun j => ?_
  refine ((PiLp.continuous_apply 2 (fun _ : Fin (d + 1) => ℝ) j.castSucc).comp
      continuous_subtype_val).continuousOn.div
    (continuousOn_const.sub (continuous_sphereLast d).continuousOn) fun y hy => ?_
  exact sub_ne_zero.mpr (ne_of_gt ((sphereLast_lt_one_iff y).mpr hy))

lemma measurable_stereoInv (d : ℕ) : Measurable (stereoInv (d := d)) := by
  refine (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.measurable.comp ?_
  refine Measurable.of_eval fun j => ?_
  exact (((PiLp.continuous_apply 2 (fun _ : Fin (d + 1) => ℝ) j.castSucc).comp
      continuous_subtype_val).measurable).div (measurable_const.sub (continuous_sphereLast d).measurable)

/-- Continuous extension of a compactly supported function `f : Euc d → ℝ` to `SpherePt d`,
vanishing at `northPole d`. -/
noncomputable def extCont {d : ℕ} (f : Euc d → ℝ) (y : SpherePt d) : ℝ :=
  if y = northPole d then 0 else f (stereoInv y)

lemma extCont_northPole {d : ℕ} (f : Euc d → ℝ) : extCont f (northPole d) = 0 := by
  simp [extCont]

lemma extCont_stereo {d : ℕ} (f : Euc d → ℝ) (v : Euc d) : extCont f (stereo v) = f v := by
  simp [extCont, stereo_ne_northPole, stereoInv_stereo]

lemma continuous_extCont {d : ℕ} {f : Euc d → ℝ} (hf : Continuous f)
    (hsupp : ∃ L : ℝ, 0 ≤ L ∧ ∀ v : Euc d, L ≤ ‖v‖ → f v = 0) :
    Continuous (extCont f) := by
  rcases hsupp with ⟨L, hL, hvan⟩
  rw [continuous_iff_continuousAt]
  intro y
  by_cases hy : y = northPole d
  · subst hy
    have hopen : IsOpen { z : SpherePt d | radThresh L < sphereLast z } :=
      isOpen_lt continuous_const (continuous_sphereLast d)
    have hmem : northPole d ∈ { z : SpherePt d | radThresh L < sphereLast z } := by
      simp [sphereLast_northPole, radThresh_lt_one]
    have hzero : ∀ z ∈ { z : SpherePt d | radThresh L < sphereLast z }, extCont f z = 0 := by
      intro z hz
      by_cases hz_np : z = northPole d
      · simp [extCont, hz_np]
      · simp only [extCont, hz_np, ↓reduceIte]
        apply hvan
        by_contra hlt; push Not at hlt
        have hle := (sphereLast_le_radThresh_iff hL).mpr ⟨hz_np, hlt.le⟩
        exact not_lt_of_ge hle hz
    refine (continuous_const : Continuous fun _ : SpherePt d => (0 : ℝ)).continuousAt.congr ?_
    filter_upwards [hopen.mem_nhds hmem] with z hz
    exact (hzero z hz).symm
  · have hopen : IsOpen { z : SpherePt d | z ≠ northPole d } := (isClosed_singleton (x := northPole d)).isOpen_compl
    have hcont : ContinuousOn (fun z : SpherePt d => f (stereoInv z)) { z : SpherePt d | z ≠ northPole d } :=
      hf.comp_continuousOn (continuousOn_stereoInv d)
    refine (hcont.continuousAt (hopen.mem_nhds hy)).congr ?_
    filter_upwards [hopen.mem_nhds hy] with z hz
    simp [extCont, hz]

/-! ### Part 2: Configuration space `Cfg d = ℕ → SpherePt d`, compactness, and measurable sorting -/

/-- Space of norm-ordered point configurations in `ℝ^d ∪ {∞}`. -/
abbrev Cfg (d : ℕ) : Type := ℕ → SpherePt d

/-- Sequential compactness of `ProbabilityMeasure (Cfg d)` (from Prokhorov + Lévy--Prokhorov metrizability). -/
lemma exists_weak_subseq {d : ℕ} (Pseq : ℕ → ProbabilityMeasure (Cfg d)) :
    ∃ (φ : ℕ → ℕ) (P : ProbabilityMeasure (Cfg d)),
      StrictMono φ ∧ Tendsto (Pseq ∘ φ) atTop (nhds P) := by
  have hcomp : IsCompact (Set.univ : Set (ProbabilityMeasure (Cfg d))) := isCompact_univ
  rcases hcomp.tendsto_subseq (fun n => Set.mem_univ (Pseq n)) with ⟨P, _, φ, hφ, htend⟩
  exact ⟨φ, P, hφ, htend⟩

/-- Norm-orderedness predicate on `Cfg d`. -/
def IsNormOrdered {d : ℕ} (ω : Cfg d) : Prop :=
  ∀ k₁ k₂ : ℕ, k₁ ≤ k₂ → sphereLast (ω k₁) ≤ sphereLast (ω k₂)

lemma isClosed_isNormOrdered (d : ℕ) : IsClosed { ω : Cfg d | IsNormOrdered ω } := by
  have heq : { ω : Cfg d | IsNormOrdered ω } =
      ⋂ (p : { q : ℕ × ℕ // q.1 ≤ q.2 }), { ω : Cfg d | sphereLast (ω p.1.1) ≤ sphereLast (ω p.1.2) } := by
    ext ω; simp [IsNormOrdered]
  rw [heq]
  exact isClosed_iInter fun p => isClosed_le
    ((continuous_sphereLast d).comp (continuous_apply p.1.1))
    ((continuous_sphereLast d).comp (continuous_apply p.1.2))

/-- Insert one point `x` into a sorted `Fin m → SpherePt d` vector by `sphereLast` key. -/
noncomputable def insertSortedFin {d m : ℕ} (x : SpherePt d) (v : Fin m → SpherePt d) :
    Fin (m + 1) → SpherePt d :=
  let idx : ℕ := (Finset.univ.filter fun j : Fin m => sphereLast (v j) ≤ sphereLast x).card
  fun k : Fin (m + 1) =>
    if h1 : k.val < idx then
      v ⟨k.val, lt_of_lt_of_le h1 (Finset.card_le_univ _ |>.trans_eq (Fintype.card_fin m))⟩
    else if h2 : k.val = idx then
      x
    else
      v ⟨k.val - 1, by omega⟩

/-- Sort a `Fin n → SpherePt d` vector by `sphereLast` via insertion sort. -/
noncomputable def sortFin {d : ℕ} : ∀ {n : ℕ}, (Fin n → SpherePt d) → (Fin n → SpherePt d)
  | 0, v => v
  | _ + 1, v => insertSortedFin (v 0) (sortFin (fun j => v j.succ))

lemma insertSortedFin_sorted {d m : ℕ} (x : SpherePt d) (v : Fin m → SpherePt d)
    (hv : ∀ i j : Fin m, i ≤ j → sphereLast (v i) ≤ sphereLast (v j)) :
    ∀ i j : Fin (m + 1), i ≤ j → sphereLast (insertSortedFin x v i) ≤ sphereLast (insertSortedFin x v j) := by
  let S : Finset (Fin m) := Finset.univ.filter fun j : Fin m => sphereLast (v j) ≤ sphereLast x
  let idx : ℕ := S.card
  -- Since `v` is sorted, `S = { j | j.val < idx }`!
  have hS_iff : ∀ j : Fin m, sphereLast (v j) ≤ sphereLast x ↔ j.val < idx := by
    have hdown : ∀ a b : Fin m, a ≤ b → b ∈ S → a ∈ S := fun a b hab hb => by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
      exact (hv a b hab).trans hb
    intro j
    constructor
    · intro hj
      have hsub : Finset.univ.filter (fun a : Fin m => a.val ≤ j.val) ⊆ S := fun a ha =>
        hdown a j (Fin.le_iff_val_le_val.mpr (Finset.mem_filter.mp ha).2)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)
      have hcard : (Finset.univ.filter (fun a : Fin m => a.val ≤ j.val)).card = j.val + 1 := by
        have hbij : Finset.univ.filter (fun a : Fin m => a.val ≤ j.val) =
            (Finset.range (j.val + 1)).attach.image (fun a => ⟨a.1, lt_of_lt_of_le (Finset.mem_range.mp a.2) j.isLt⟩) := by
          ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_attach,
            Finset.mem_range, true_and, Subtype.exists]
          constructor
          · intro h; exact ⟨a.val, by omega, by ext; rfl⟩
          · rintro ⟨n, hn, rfl⟩; show n ≤ j.val; omega
        rw [hbij, Finset.card_image_of_injective _ (fun a b h => by ext; exact congrArg Fin.val h),
          Finset.card_attach, Finset.card_range]
      have := Finset.card_le_card hsub; omega
    · intro hlt
      by_contra hgt; push Not at hgt
      have hsub : S ⊆ Finset.univ.filter (fun a : Fin m => a.val < j.val) := fun a ha => by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        by_contra hge; push Not at hge
        have hle := hv j a (Fin.le_iff_val_le_val.mpr hge)
        have ha' := (Finset.mem_filter.mp ha).2
        linarith
      have hcard : (Finset.univ.filter (fun a : Fin m => a.val < j.val)).card = j.val := by
        have hbij : Finset.univ.filter (fun a : Fin m => a.val < j.val) =
            (Finset.range j.val).attach.image (fun a => ⟨a.1, lt_trans (Finset.mem_range.mp a.2) j.isLt⟩) := by
          ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_attach,
            Finset.mem_range, true_and, Subtype.exists]
          constructor
          · intro h; exact ⟨a.val, h, by ext; rfl⟩
          · rintro ⟨n, hn, rfl⟩; exact hn
        rw [hbij, Finset.card_image_of_injective _ (fun a b h => by ext; exact congrArg Fin.val h),
          Finset.card_attach, Finset.card_range]
      have := Finset.card_le_card hsub; dsimp [idx] at hlt; omega
  intro i j hij
  have hijv : i.val ≤ j.val := hij
  dsimp only [insertSortedFin]
  change sphereLast (if h1 : i.val < idx then v ⟨i.val, _⟩ else if h2 : i.val = idx then x else v ⟨i.val - 1, _⟩) ≤
    sphereLast (if h1 : j.val < idx then v ⟨j.val, _⟩ else if h2 : j.val = idx then x else v ⟨j.val - 1, _⟩)
  split_ifs with hi1 hj1 hj2 hi2 hj1' hj2' hi2' hj1''
  · exact hv _ _ hijv
  · exact (hS_iff ⟨i.val, _⟩).mpr hi1
  · exact hv _ _ (by show i.val ≤ j.val - 1; omega)
  · omega
  · exact le_rfl
  · exact le_of_lt (not_le.mp fun h => (not_lt.mpr (by omega : idx ≤ j.val - 1)) ((hS_iff ⟨j.val - 1, _⟩).mp h))
  · omega
  · omega
  · exact hv _ _ (by show i.val - 1 ≤ j.val - 1; omega)

lemma sortFin_sorted {d : ℕ} : ∀ {n : ℕ} (v : Fin n → SpherePt d),
    ∀ i j : Fin n, i ≤ j → sphereLast (sortFin v i) ≤ sphereLast (sortFin v j)
  | 0, _, i, _, _ => Fin.elim0 i
  | _ + 1, v, i, j, hij => insertSortedFin_sorted (v 0) (sortFin (fun j => v j.succ)) (sortFin_sorted _) i j hij

lemma insertSortedFin_equiv {d m : ℕ} (x : SpherePt d) (v : Fin m → SpherePt d) :
    ∃ e : Fin (m + 1) ≃ Fin (m + 1),
      ∀ k : Fin (m + 1), insertSortedFin x v k = Fin.cons (α := fun _ => SpherePt d) x v (e k) := by
  let idx : ℕ := (Finset.univ.filter fun j : Fin m => sphereLast (v j) ≤ sphereLast x).card
  have hidx_le : idx ≤ m := (Finset.card_le_univ _).trans_eq (Fintype.card_fin m)
  let e : Fin (m + 1) → Fin (m + 1) := fun k =>
    if h1 : k.val < idx then ⟨k.val + 1, by omega⟩
    else if h2 : k.val = idx then 0
    else ⟨k.val, k.isLt⟩
  have he_inj : Function.Injective e := by
    intro a b hab
    dsimp only [e] at hab
    split_ifs at hab with ha1 hb1 hb2 ha2 hb1' hb2' ha2' hb1''
    · ext; have := congrArg Fin.val hab; dsimp at this; omega
    · have := congrArg Fin.val hab; dsimp at this; omega
    · have := congrArg Fin.val hab; dsimp at this; omega
    · have := congrArg Fin.val hab; dsimp at this; omega
    · ext; omega
    · have := congrArg Fin.val hab; dsimp at this; omega
    · have := congrArg Fin.val hab; dsimp at this; omega
    · have := congrArg Fin.val hab; dsimp at this; omega
    · ext; exact congrArg Fin.val hab
  refine ⟨Equiv.ofBijective e ((Finite.injective_iff_bijective).mp he_inj), fun k => ?_⟩
  change insertSortedFin x v k = Fin.cons (α := fun _ => SpherePt d) x v (e k)
  dsimp only [insertSortedFin, e]
  split_ifs with h1 h2
  · have hsucc : (⟨k.val + 1, by omega⟩ : Fin (m + 1)) = (⟨k.val, by omega⟩ : Fin m).succ := rfl
    rw [hsucc, Fin.cons_succ]
  · simp [Fin.cons_zero]
  · have hsucc : (⟨k.val, k.isLt⟩ : Fin (m + 1)) = (⟨k.val - 1, by omega⟩ : Fin m).succ := by
      ext; dsimp; omega
    rw [hsucc, Fin.cons_succ]

lemma sortFin_equiv {d : ℕ} : ∀ {n : ℕ} (v : Fin n → SpherePt d),
    ∃ e : Fin n ≃ Fin n, ∀ k : Fin n, sortFin v k = v (e k)
  | 0, _ => ⟨Equiv.refl _, fun k => Fin.elim0 k⟩
  | n + 1, v => by
    rcases sortFin_equiv (fun j : Fin n => v j.succ) with ⟨e₁, he₁⟩
    rcases insertSortedFin_equiv (v 0) (sortFin (fun j => v j.succ)) with ⟨e₂, he₂⟩
    let e_cons : Fin (n + 1) ≃ Fin (n + 1) :=
      { toFun := Fin.cons 0 (fun j => (e₁ j).succ)
        invFun := Fin.cons 0 (fun j => (e₁.symm j).succ)
        left_inv := fun k => Fin.cases (by simp) (fun j => by simp) k
        right_inv := fun k => Fin.cases (by simp) (fun j => by simp) k }
    refine ⟨e₂.trans e_cons, fun k => ?_⟩
    show insertSortedFin (v 0) (sortFin (fun j => v j.succ)) k = v (e_cons (e₂ k))
    rw [he₂ k]
    refine Fin.cases ?_ (fun j => ?_) (e₂ k)
    · simp [e_cons]
    · simp [e_cons, he₁ j]

lemma measurable_insertSortedFin {α : Type*} [MeasurableSpace α] {d m : ℕ}
    {x : α → SpherePt d} (hx : Measurable x)
    {v : α → Fin m → SpherePt d} (hv : ∀ j : Fin m, Measurable fun z => v z j) :
    ∀ k : Fin (m + 1), Measurable fun z => insertSortedFin (x z) (v z) k := by
  let idx : α → ℕ := fun z => (Finset.univ.filter fun j : Fin m => sphereLast (v z j) ≤ sphereLast (x z)).card
  have hidx_meas : Measurable idx := by
    have heq : idx = fun z => ∑ j : Fin m, if sphereLast (v z j) ≤ sphereLast (x z) then (1 : ℕ) else 0 := by
      ext z; dsimp [idx]; rw [Finset.card_filter]
    rw [heq]
    refine Finset.measurable_sum _ fun j _ =>
      Measurable.ite (measurableSet_le ((continuous_sphereLast d).measurable.comp (hv j))
        ((continuous_sphereLast d).measurable.comp hx)) measurable_const measurable_const
  intro k
  have hval : (fun z => insertSortedFin (x z) (v z) k) =
      fun z =>
        if h1 : k.val < idx z then
          if hm : k.val < m then v z ⟨k.val, hm⟩ else northPole d
        else if h2 : k.val = idx z then
          x z
        else
          if hm : k.val - 1 < m then v z ⟨k.val - 1, hm⟩ else northPole d := by
    ext z
    have hidx_le : idx z ≤ m := (Finset.card_le_univ _).trans_eq (Fintype.card_fin m)
    dsimp only [insertSortedFin, idx] at hidx_le ⊢
    by_cases h1 : k.val < (Finset.univ.filter fun j : Fin m => sphereLast (v z j) ≤ sphereLast (x z)).card
    · have hm : k.val < m := lt_of_lt_of_le h1 hidx_le
      simp only [h1, hm, ↓reduceDIte]
    · by_cases h2 : k.val = (Finset.univ.filter fun j : Fin m => sphereLast (v z j) ≤ sphereLast (x z)).card
      · simp only [h1, ↓reduceDIte]
        simp only [h2, ↓reduceDIte]
      · have hm : k.val - 1 < m := by omega
        simp only [h1, h2, hm, ↓reduceDIte]
  rw [hval]
  refine Measurable.ite (measurableSet_lt measurable_const hidx_meas) ?_ ?_
  · split_ifs with hm
    · exact hv ⟨k.val, hm⟩
    · exact measurable_const
  · refine Measurable.ite (measurableSet_eq_fun measurable_const hidx_meas) hx ?_
    split_ifs with hm
    · exact hv ⟨k.val - 1, hm⟩
    · exact measurable_const

lemma measurable_sortFin {α : Type*} [MeasurableSpace α] {d : ℕ} :
    ∀ {n : ℕ} {v : α → Fin n → SpherePt d},
      (∀ i : Fin n, Measurable fun z => v z i) →
      ∀ k : Fin n, Measurable fun z => sortFin (v z) k
  | 0, _, _, k => Fin.elim0 k
  | _ + 1, _, hv, k => measurable_insertSortedFin (hv 0) (measurable_sortFin fun j => hv j.succ) k

/-- Embed a sorted `Fin N → SpherePt d` vector into `Cfg d = ℕ → SpherePt d`, padding with `northPole d`. -/
noncomputable def sortVec {d N : ℕ} (v : Fin N → SpherePt d) : Cfg d :=
  fun k => if hk : k < N then sortFin v ⟨k, hk⟩ else northPole d

lemma sortVec_isNormOrdered {d N : ℕ} (v : Fin N → SpherePt d) : IsNormOrdered (sortVec v) := by
  intro k₁ k₂ hle
  unfold sortVec
  split_ifs with h1 h2 h2'
  · exact sortFin_sorted v ⟨k₁, h1⟩ ⟨k₂, h2⟩ hle
  · rw [sphereLast_northPole]; exact sphereLast_le_one _
  · omega
  · exact le_rfl

lemma measurable_sortVec {α : Type*} [MeasurableSpace α] {d N : ℕ}
    {v : α → Fin N → SpherePt d} (hv : ∀ i : Fin N, Measurable fun z => v z i) :
    Measurable fun z => sortVec (v z) := by
  refine Measurable.of_eval fun k => ?_
  unfold sortVec
  split_ifs with hk
  · exact measurable_sortFin hv ⟨k, hk⟩
  · exact measurable_const

lemma sortVec_tsum_eq {d N : ℕ} (v : Fin N → SpherePt d) {g : SpherePt d → ℝ}
    (hg : g (northPole d) = 0) :
    (∑' k : ℕ, g (sortVec v k)) = ∑ i : Fin N, g (v i) := by
  rw [tsum_eq_sum (s := Finset.range N) (fun k hk => by
    simp only [Finset.mem_range, not_lt] at hk
    simp [sortVec, not_lt.mpr hk, hg])]
  rw [Finset.sum_range]
  simp only [sortVec, Fin.is_lt, ↓reduceDIte]
  rcases sortFin_equiv v with ⟨e, he⟩
  simp_rw [he]
  exact Equiv.sum_comp e (fun i => g (v i))

lemma sortVec_range_sum_le {d N : ℕ} (v : Fin N → SpherePt d) {g : SpherePt d → ℝ}
    (hg_nn : ∀ y, 0 ≤ g y) (hg0 : g (northPole d) = 0) (K : ℕ) :
    (∑ k ∈ Finset.range K, g (sortVec v k)) ≤ ∑ i : Fin N, g (v i) := by
  rw [← sortVec_tsum_eq v hg0]
  have hfin : Summable (fun k : ℕ => g (sortVec v k)) :=
    summable_of_ne_finset_zero (s := Finset.range N) fun k hk => by
      simp only [Finset.mem_range, not_lt] at hk
      simp [sortVec, not_lt.mpr hk, hg0]
  exact hfin.sum_le_tsum (Finset.range K) (fun k _ => hg_nn _)

lemma sortVec_pair_range_sum_le {d N : ℕ} (v : Fin N → SpherePt d) {G : SpherePt d → SpherePt d → ℝ}
    (hG_nn : ∀ y₁ y₂, 0 ≤ G y₁ y₂)
    (hG_l : ∀ y₂, G (northPole d) y₂ = 0) (hG_r : ∀ y₁, G y₁ (northPole d) = 0) (K : ℕ) :
    (∑ k₁ ∈ Finset.range K, ∑ k₂ ∈ Finset.range K, if k₁ = k₂ then 0 else G (sortVec v k₁) (sortVec v k₂)) ≤
      ∑ i : Fin N, ∑ j : Fin N, if i = j then 0 else G (v i) (v j) := by
  have hle_M : (∑ k₁ ∈ Finset.range K, ∑ k₂ ∈ Finset.range K,
      if k₁ = k₂ then 0 else G (sortVec v k₁) (sortVec v k₂)) ≤
      ∑ k₁ ∈ Finset.range (max K N), ∑ k₂ ∈ Finset.range (max K N),
        if k₁ = k₂ then 0 else G (sortVec v k₁) (sortVec v k₂) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (le_max_left K N))
      (fun _ _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> [exact le_rfl; exact hG_nn _ _]) |>.trans ?_
    refine Finset.sum_le_sum fun k₁ _ => Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (le_max_left K N)) (fun _ _ _ => by split_ifs <;> [exact le_rfl; exact hG_nn _ _])
  have heq_N : (∑ k₁ ∈ Finset.range (max K N), ∑ k₂ ∈ Finset.range (max K N),
      if k₁ = k₂ then 0 else G (sortVec v k₁) (sortVec v k₂)) =
      ∑ k₁ ∈ Finset.range N, ∑ k₂ ∈ Finset.range N,
        if k₁ = k₂ then 0 else G (sortVec v k₁) (sortVec v k₂) := by
    symm
    rw [Finset.sum_subset (Finset.range_mono (le_max_right K N))]
    · refine Finset.sum_congr rfl fun k₁ _ => ?_
      exact Finset.sum_subset (Finset.range_mono (le_max_right K N)) fun k₂ _ hk₂ => by
        simp only [Finset.mem_range, not_lt] at hk₂
        by_cases h : k₁ = k₂
        · simp [h]
        · simp [h, sortVec, not_lt.mpr hk₂, hG_r]
    · intro k₁ _ hk₁
      simp only [Finset.mem_range, not_lt] at hk₁
      exact Finset.sum_eq_zero fun k₂ _ => by
        by_cases h : k₁ = k₂
        · simp [h]
        · simp [h, sortVec, not_lt.mpr hk₁, hG_l]
  refine hle_M.trans (heq_N.trans_le ?_)
  rw [Finset.sum_range]
  simp_rw [Finset.sum_range]
  rcases sortFin_equiv v with ⟨e, he⟩
  have hrew : (∑ k₁ : Fin N, ∑ k₂ : Fin N,
      if (k₁ : ℕ) = (k₂ : ℕ) then (0 : ℝ) else G (sortVec v k₁) (sortVec v k₂)) =
      ∑ k₁ : Fin N, ∑ k₂ : Fin N, if e k₁ = e k₂ then 0 else G (v (e k₁)) (v (e k₂)) := by
    refine Finset.sum_congr rfl fun k₁ _ => Finset.sum_congr rfl fun k₂ _ => ?_
    simp only [sortVec, Fin.is_lt, ↓reduceDIte, he]
    have hiff : (k₁ : ℕ) = (k₂ : ℕ) ↔ e k₁ = e k₂ := by
      constructor
      · intro h; rw [Fin.ext h]
      · intro h; rw [e.injective h]
    simp [hiff]
  rw [hrew]
  refine le_of_eq ?_
  calc ∑ k₁ : Fin N, ∑ k₂ : Fin N, (if e k₁ = e k₂ then (0 : ℝ) else G (v (e k₁)) (v (e k₂)))
      = ∑ k₁ : Fin N, ∑ j : Fin N, (if e k₁ = j then (0 : ℝ) else G (v (e k₁)) (v j)) :=
        Finset.sum_congr rfl fun k₁ _ => Equiv.sum_comp e (fun j => if e k₁ = j then 0 else G (v (e k₁)) (v j))
    _ = ∑ i : Fin N, ∑ j : Fin N, (if i = j then (0 : ℝ) else G (v i) (v j)) :=
        Equiv.sum_comp e (fun i => ∑ j : Fin N, if i = j then 0 else G (v i) (v j))

/-! ### Part 3: Local normal-coordinate point clouds on `M` and radial bump helpers -/

/-- Piecewise-linear radial bump function on `Euc d`: equals `1` for `‖v‖ ≤ r₁`, `0` for `‖v‖ ≥ r₂`,
and lies in `[0, 1]` everywhere. -/
noncomputable def radialBump {d : ℕ} (r₁ r₂ : ℝ) (v : Euc d) : ℝ :=
  max 0 (min 1 ((r₂ - ‖v‖) / (r₂ - r₁)))

lemma radialBump_continuous {d : ℕ} (r₁ r₂ : ℝ) : Continuous (radialBump (d := d) r₁ r₂) := by
  unfold radialBump
  exact continuous_const.max (continuous_const.min ((continuous_const.sub continuous_norm).div_const _))

lemma radialBump_radial {d : ℕ} (r₁ r₂ : ℝ) (u v : Euc d) (h : ‖u‖ = ‖v‖) :
    radialBump r₁ r₂ u = radialBump r₁ r₂ v := by
  simp [radialBump, h]

lemma radialBump_nonneg {d : ℕ} (r₁ r₂ : ℝ) (v : Euc d) : 0 ≤ radialBump r₁ r₂ v :=
  le_max_left _ _

lemma radialBump_le_one {d : ℕ} (r₁ r₂ : ℝ) (v : Euc d) : radialBump r₁ r₂ v ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

lemma radialBump_eq_one {d : ℕ} {r₁ r₂ : ℝ} (hr : r₁ < r₂) {v : Euc d} (hv : ‖v‖ ≤ r₁) :
    radialBump r₁ r₂ v = 1 := by
  unfold radialBump
  have h1 : 1 ≤ (r₂ - ‖v‖) / (r₂ - r₁) := (one_le_div (sub_pos.mpr hr)).mpr (by linarith)
  rw [min_eq_left h1, max_eq_right zero_le_one]

lemma radialBump_eq_zero {d : ℕ} {r₁ r₂ : ℝ} (hr : r₁ < r₂) {v : Euc d} (hv : r₂ ≤ ‖v‖) :
    radialBump r₁ r₂ v = 0 := by
  unfold radialBump
  have h0 : (r₂ - ‖v‖) / (r₂ - r₁) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (sub_pos.mpr hr).le
  rw [min_eq_right (h0.trans zero_le_one), max_eq_left h0]

lemma radialBump_hasCompactSupport {d : ℕ} {r₁ r₂ : ℝ} (hr : r₁ < r₂) :
    HasCompactSupport (radialBump (d := d) r₁ r₂) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Euc d) (max r₂ 0)) ?_
  intro v hv
  rw [Function.mem_support] at hv
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra hgt; push Not at hgt
  exact hv (radialBump_eq_zero hr (le_trans (le_max_left r₂ 0) hgt.le))

lemma radialBump_integrable {d : ℕ} {r₁ r₂ : ℝ} (hr : r₁ < r₂) :
    Integrable (radialBump (d := d) r₁ r₂) volume :=
  (radialBump_continuous r₁ r₂).integrable_of_hasCompactSupport (radialBump_hasCompactSupport hr)

/-- Raw point-cloud entry for particle `i` viewed from basepoint `z ∈ M.carrier`. -/
noncomputable def rawPt {d m N : ℕ} (M : HomogeneousManifold d m) (x : Fin N → Euc m) (N_val : ℕ)
    (z : Euc m) (i : Fin N) : SpherePt d :=
  if M.geodDist z (x i) ≠ ⊤ ∧ (M.geodDist z (x i)).toReal < M.injRadius then
    stereo (microScale M.vol d N_val • M.invExp z (x i))
  else
    northPole d

/-- Sorted local normal-coordinate point cloud at basepoint `z ∈ M.carrier`. -/
noncomputable def localCloud {d m N : ℕ} (M : HomogeneousManifold d m) (x : Fin N → Euc m)
    (z : Euc m) : Cfg d :=
  sortVec (rawPt M x N z)

lemma measurable_rawPt {d m N : ℕ} (M : HomogeneousManifold d m) (X : Config M.carrier N) (i : Fin N) :
    Measurable fun z : Euc m => rawPt M X.1 N z i := by
  unfold rawPt
  have hcond : MeasurableSet { z : Euc m | M.geodDist z (X.1 i) ≠ ⊤ ∧ (M.geodDist z (X.1 i)).toReal < M.injRadius } :=
    (measurableSet_eq_fun (M.geodDist_measurable (X.1 i) (X.2.1 i)) measurable_const).compl.inter
      (measurableSet_lt (M.geodDist_measurable (X.1 i) (X.2.1 i)).ennreal_toReal measurable_const)
  refine Measurable.ite hcond ?_ measurable_const
  exact (continuous_stereo d).measurable.comp
    ((continuous_const_smul (microScale M.vol d N)).measurable.comp (M.invExp_measurable (X.1 i) (X.2.1 i)))

lemma measurable_localCloud {d m N : ℕ} (M : HomogeneousManifold d m) (X : Config M.carrier N) :
    Measurable (localCloud M X.1) :=
  measurable_sortVec (measurable_rawPt M X)

/-- Empirical point-process law `P_N = (localCloud M X_N)_*(σ_M)` in `ProbabilityMeasure (Cfg d)`. -/
noncomputable def cloudMeasure {d m N : ℕ} (M : HomogeneousManifold d m) (X : Config M.carrier N) :
    ProbabilityMeasure (Cfg d) :=
  have : IsProbabilityMeasure M.probMeasure := probMeasure_isProbabilityMeasure M
  ⟨Measure.map (localCloud M X.1) M.probMeasure,
    ⟨by rw [Measure.map_apply (measurable_localCloud M X) MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩⟩

lemma cloudMeasure_isNormOrdered {d m N : ℕ} (M : HomogeneousManifold d m) (X : Config M.carrier N) :
    ((cloudMeasure M X : Measure (Cfg d)) { ω : Cfg d | IsNormOrdered ω }) = 1 := by
  have : IsProbabilityMeasure M.probMeasure := probMeasure_isProbabilityMeasure M
  change Measure.map (localCloud M X.1) M.probMeasure { ω : Cfg d | IsNormOrdered ω } = 1
  rw [Measure.map_apply (measurable_localCloud M X) (isClosed_isNormOrdered d).measurableSet]
  have huniv : localCloud M X.1 ⁻¹' { ω : Cfg d | IsNormOrdered ω } = Set.univ := by
    ext z; simp [localCloud, sortVec_isNormOrdered]
  rw [huniv, measure_univ]

/-! ### Part 4: Finite-`N` intensity, second-moment, and pair-correlation limits -/

/-- Exact expectation of a compactly supported radial linear statistic under `cloudMeasure M (X N)`. -/
lemma tendsto_radial_linear_stat {d m : ℕ} (M : HomogeneousManifold d m)
    (X : ∀ N : ℕ, Config M.carrier N)
    (f : Euc d → ℝ) (hf_cont : Continuous f) (hf_supp : HasCompactSupport f)
    (hf_rad : ∀ u v : Euc d, ‖u‖ = ‖v‖ → f u = f v) :
    Tendsto (fun N : ℕ =>
      ∫ ω, (∑' k : ℕ, extCont f (ω k)) ∂(cloudMeasure M (X N) : Measure (Cfg d)))
      atTop (nhds (∫ u : Euc d, f u ∂volume)) := by
  have : IsFiniteMeasure M.volMeasure := M.isFiniteMeasure
  have : IsProbabilityMeasure M.probMeasure := probMeasure_isProbabilityMeasure M
  obtain ⟨L, hL_nn, hvan⟩ : ∃ L : ℝ, 0 ≤ L ∧ ∀ v : Euc d, L ≤ ‖v‖ → f v = 0 := by
    obtain ⟨R₀, hR₀⟩ := hf_supp.isCompact.isBounded.subset_closedBall (0 : Euc d)
    refine ⟨max R₀ 0 + 1, by positivity, fun v hv => ?_⟩
    by_contra hne
    have hmem : v ∈ Metric.closedBall (0 : Euc d) R₀ := hR₀ (subset_tsupport f (Function.mem_support.mpr hne))
    rw [Metric.mem_closedBall, dist_zero_right] at hmem
    linarith [le_max_left R₀ 0]
  have hf_ext_cont : Continuous (extCont f) := continuous_extCont hf_cont ⟨L, hL_nn, hvan⟩
  have hrad := M.normal_coord_radial_avg f hf_cont hf_supp hf_rad
  rw [Metric.tendsto_atTop] at hrad ⊢
  intro ε hε
  rcases hrad ε hε with ⟨N₁, hN₁⟩
  refine ⟨max N₁ 1, fun N hN => ?_⟩
  have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  -- Direct evaluation of the integral under `cloudMeasure M (X N)`!
  have hfin_ae : ∀ᵐ ω ∂(cloudMeasure M (X N) : Measure (Cfg d)),
      (∑' k : ℕ, extCont f (ω k)) = ∑ k ∈ Finset.range N, extCont f (ω k) := by
    have hset : MeasurableSet { ω : Cfg d | ∀ k : ℕ, N ≤ k → ω k = northPole d } := by
      have : { ω : Cfg d | ∀ k : ℕ, N ≤ k → ω k = northPole d } =
          ⋂ (k : { k : ℕ // N ≤ k }), { ω : Cfg d | ω k.1 = northPole d } := by ext ω; simp
      rw [this]
      exact MeasurableSet.iInter fun k => (isClosed_eq (continuous_apply k.1) continuous_const).measurableSet
    have hprob1 : ((cloudMeasure M (X N) : Measure (Cfg d))
        { ω : Cfg d | ∀ k : ℕ, N ≤ k → ω k = northPole d }) = 1 := by
      change Measure.map (localCloud M (X N).1) M.probMeasure _ = 1
      rw [Measure.map_apply (measurable_localCloud M (X N)) hset]
      have huniv : localCloud M (X N).1 ⁻¹' { ω : Cfg d | ∀ k : ℕ, N ≤ k → ω k = northPole d } = Set.univ := by
        ext z; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        intro k hk; simp [localCloud, sortVec, not_lt.mpr hk]
      rw [huniv, measure_univ]
    have hae : ∀ᵐ ω ∂(cloudMeasure M (X N) : Measure (Cfg d)), ∀ k : ℕ, N ≤ k → ω k = northPole d := by
      rw [ae_iff]
      have hcomp := measure_compl (μ := (cloudMeasure M (X N) : Measure (Cfg d))) hset (measure_ne_top _ _)
      rw [measure_univ, hprob1, tsub_self] at hcomp; exact hcomp
    filter_upwards [hae] with ω hω
    exact tsum_eq_sum fun k hk => by
      simp only [Finset.mem_range, not_lt] at hk
      rw [hω k hk, extCont_northPole]
  have hcont_fin : Continuous (fun ω : Cfg d => ∑ k ∈ Finset.range N, extCont f (ω k)) :=
    continuous_finsetSum _ fun k _ => hf_ext_cont.comp (continuous_apply k)
  have heval : (∫ ω, (∑' k : ℕ, extCont f (ω k)) ∂(cloudMeasure M (X N) : Measure (Cfg d))) =
      (1 / (N : ℝ)) * ∑ i : Fin N,
        ((N : ℝ) / M.vol) *
          (∫ z in { z ∈ M.carrier | M.geodDist z ((X N).1 i) ≠ ⊤ ∧ (M.geodDist z ((X N).1 i)).toReal < M.injRadius },
            f (microScale M.vol d N • M.invExp z ((X N).1 i)) ∂M.volMeasure) := by
    rw [integral_congr_ae hfin_ae]
    change (∫ ω, (∑ k ∈ Finset.range N, extCont f (ω k)) ∂(Measure.map (localCloud M (X N).1) M.probMeasure)) = _
    rw [integral_map (measurable_localCloud M (X N)).aemeasurable hcont_fin.aestronglyMeasurable]
    have hpt : ∀ z : Euc m, (∑ k ∈ Finset.range N, extCont f (localCloud M (X N).1 z k)) =
        ∑ i : Fin N, extCont f (rawPt M (X N).1 N z i) := fun z => by
      rw [← sortVec_tsum_eq (rawPt M (X N).1 N z) (extCont_northPole f)]
      symm; exact tsum_eq_sum fun k hk => by
        simp only [Finset.mem_range, not_lt] at hk
        simp [sortVec, not_lt.mpr hk, extCont_northPole]
    simp_rw [hpt]
    obtain ⟨Cf, hCf⟩ := (isCompact_univ : IsCompact (Set.univ : Set (SpherePt d))).exists_bound_of_continuousOn
      hf_ext_cont.continuousOn
    have hint_i : ∀ i : Fin N, Integrable (fun z => extCont f (rawPt M (X N).1 N z i)) M.probMeasure := fun i =>
      (integrable_const Cf).mono' (hf_ext_cont.measurable.comp (measurable_rawPt M (X N) i)).aestronglyMeasurable
        (Eventually.of_forall fun z => hCf _ (Set.mem_univ _))
    rw [integral_finsetSum _ fun i _ => hint_i i]
    have heach : ∀ i : Fin N,
        (∫ z, extCont f (rawPt M (X N).1 N z i) ∂M.probMeasure) =
        (1 / (N : ℝ)) * (((N : ℝ) / M.vol) *
          (∫ z in { z ∈ M.carrier | M.geodDist z ((X N).1 i) ≠ ⊤ ∧ (M.geodDist z ((X N).1 i)).toReal < M.injRadius },
            f (microScale M.vol d N • M.invExp z ((X N).1 i)) ∂M.volMeasure)) := by
      intro i
      rw [integral_probMeasure]
      have hset_meas : MeasurableSet { z ∈ M.carrier | M.geodDist z ((X N).1 i) ≠ ⊤ ∧
          (M.geodDist z ((X N).1 i)).toReal < M.injRadius } :=
        M.isCompact.isClosed.measurableSet.inter
          ((measurableSet_eq_fun (M.geodDist_measurable ((X N).1 i) ((X N).2.1 i)) measurable_const).compl.inter
            (measurableSet_lt (M.geodDist_measurable ((X N).1 i) ((X N).2.1 i)).ennreal_toReal measurable_const))
      have hvol_eq : (∫ z, extCont f (rawPt M (X N).1 N z i) ∂M.volMeasure) =
          ∫ z in { z ∈ M.carrier | M.geodDist z ((X N).1 i) ≠ ⊤ ∧ (M.geodDist z ((X N).1 i)).toReal < M.injRadius },
            f (microScale M.vol d N • M.invExp z ((X N).1 i)) ∂M.volMeasure := by
        rw [← integral_indicator hset_meas]
        refine integral_congr_ae ?_
        filter_upwards [ae_iff.mpr M.vol_compl_zero] with z hz
        by_cases hc : M.geodDist z ((X N).1 i) ≠ ⊤ ∧ (M.geodDist z ((X N).1 i)).toReal < M.injRadius
        · have hmem : z ∈ { z ∈ M.carrier | M.geodDist z ((X N).1 i) ≠ ⊤ ∧ (M.geodDist z ((X N).1 i)).toReal < M.injRadius } :=
            ⟨hz, hc.1, hc.2⟩
          rw [Set.indicator_of_mem hmem]
          simp [rawPt, hc, extCont_stereo]
        · rw [Set.indicator_of_notMem (fun h => hc ⟨h.2.1, h.2.2⟩)]
          simp [rawPt, hc, extCont_northPole]
      rw [hvol_eq]; field_simp [hN_pos.ne', M.vol_pos.ne']
    simp_rw [heach, ← Finset.mul_sum]
  rw [heval, Real.dist_eq]
  -- Each term in the average is within `< ε` of `∫ f` by `hN₁`!
  have hbound : ∀ i : Fin N,
      |((N : ℝ) / M.vol) *
          (∫ z in { z ∈ M.carrier | M.geodDist z ((X N).1 i) ≠ ⊤ ∧ (M.geodDist z ((X N).1 i)).toReal < M.injRadius },
            f (microScale M.vol d N • M.invExp z ((X N).1 i)) ∂M.volMeasure) -
        ∫ u : Euc d, f u ∂volume| < ε := by
    intro i
    have hsup := hN₁ N (le_trans (le_max_left _ _) hN)
    rw [Real.dist_eq, sub_zero] at hsup
    have hbdd : BddAbove { e : ℝ | ∃ x ∈ M.carrier,
        e = |((N : ℝ) / M.vol) *
              (∫ z in { z ∈ M.carrier | M.geodDist z x ≠ ⊤ ∧ (M.geodDist z x).toReal < M.injRadius },
                f (microScale M.vol d N • M.invExp z x) ∂M.volMeasure) -
            ∫ u : Euc d, f u ∂volume| } := by
      obtain ⟨Cf, hCf⟩ := (isCompact_univ : IsCompact (Set.univ : Set (SpherePt d))).exists_bound_of_continuousOn
        hf_ext_cont.continuousOn
      refine ⟨(N : ℝ) * max Cf 0 + |∫ u : Euc d, f u ∂volume|, ?_⟩
      rintro e ⟨x, hx, rfl⟩
      have h1 : |∫ z in { z ∈ M.carrier | M.geodDist z x ≠ ⊤ ∧ (M.geodDist z x).toReal < M.injRadius },
          f (microScale M.vol d N • M.invExp z x) ∂M.volMeasure| ≤ M.vol * max Cf 0 := by
        calc _ ≤ ∫ z in { z ∈ M.carrier | M.geodDist z x ≠ ⊤ ∧ (M.geodDist z x).toReal < M.injRadius },
              ‖f (microScale M.vol d N • M.invExp z x)‖ ∂M.volMeasure := norm_integral_le_integral_norm _
          _ ≤ ∫ _z in { z ∈ M.carrier | M.geodDist z x ≠ ⊤ ∧ (M.geodDist z x).toReal < M.injRadius },
              max Cf 0 ∂M.volMeasure := by
            refine setIntegral_mono_on ?_ (integrable_const _).integrableOn ?_ fun z _ => ?_
            · refine (integrable_const (max Cf 0)).mono' ?_ (Eventually.of_forall fun z => ?_)
              · exact (hf_cont.norm.measurable.comp ((continuous_const_smul _).measurable.comp
                  (M.invExp_measurable x hx))).aestronglyMeasurable
              · rw [Real.norm_of_nonneg (norm_nonneg _)]
                have hpt := hCf (stereo (microScale M.vol d N • M.invExp z x)) (Set.mem_univ _)
                rw [extCont_stereo] at hpt; exact hpt.trans (le_max_left _ _)
            · exact M.isCompact.isClosed.measurableSet.inter
                ((measurableSet_eq_fun (M.geodDist_measurable x hx) measurable_const).compl.inter
                  (measurableSet_lt (M.geodDist_measurable x hx).ennreal_toReal measurable_const))
            · have hpt := hCf (stereo (microScale M.vol d N • M.invExp z x)) (Set.mem_univ _)
              rw [extCont_stereo] at hpt; exact hpt.trans (le_max_left _ _)
          _ ≤ ∫ _z, max Cf 0 ∂M.volMeasure := by
            rw [setIntegral_const, integral_const, smul_eq_mul, smul_eq_mul]
            exact mul_le_mul_of_nonneg_right (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Set.subset_univ _)))
              (le_max_right _ _)
          _ = M.vol * max Cf 0 := by rw [integral_const_volMeasure]
      calc _ ≤ |((N : ℝ) / M.vol) * (∫ z in _, f (microScale M.vol d N • M.invExp z x) ∂M.volMeasure)| +
            |∫ u : Euc d, f u ∂volume| := abs_sub _ _
        _ = ((N : ℝ) / M.vol) * |∫ z in { z ∈ M.carrier | M.geodDist z x ≠ ⊤ ∧ (M.geodDist z x).toReal < M.injRadius },
              f (microScale M.vol d N • M.invExp z x) ∂M.volMeasure| +
            |∫ u : Euc d, f u ∂volume| := by rw [abs_mul, abs_of_pos (div_pos hN_pos M.vol_pos)]
        _ ≤ ((N : ℝ) / M.vol) * (M.vol * max Cf 0) + |∫ u : Euc d, f u ∂volume| :=
            add_le_add (mul_le_mul_of_nonneg_left h1 (div_nonneg hN_pos.le M.vol_pos.le)) le_rfl
        _ = (N : ℝ) * max Cf 0 + |∫ u : Euc d, f u ∂volume| := by field_simp [M.vol_pos.ne']
    have hle_sup : |((N : ℝ) / M.vol) *
          (∫ z in { z ∈ M.carrier | M.geodDist z ((X N).1 i) ≠ ⊤ ∧ (M.geodDist z ((X N).1 i)).toReal < M.injRadius },
            f (microScale M.vol d N • M.invExp z ((X N).1 i)) ∂M.volMeasure) -
        ∫ u : Euc d, f u ∂volume| ≤
        sSup { e : ℝ | ∃ x ∈ M.carrier,
          e = |((N : ℝ) / M.vol) *
                (∫ z in { z ∈ M.carrier | M.geodDist z x ≠ ⊤ ∧ (M.geodDist z x).toReal < M.injRadius },
                  f (microScale M.vol d N • M.invExp z x) ∂M.volMeasure) -
              ∫ u : Euc d, f u ∂volume| } :=
      le_csSup hbdd ⟨(X N).1 i, (X N).2.1 i, rfl⟩
    exact lt_of_le_of_lt (hle_sup.trans (le_abs_self _)) hsup
  have havg_eq : (1 / (N : ℝ)) * (∑ i : Fin N,
        ((N : ℝ) / M.vol) *
          (∫ z in { z ∈ M.carrier | M.geodDist z ((X N).1 i) ≠ ⊤ ∧ (M.geodDist z ((X N).1 i)).toReal < M.injRadius },
            f (microScale M.vol d N • M.invExp z ((X N).1 i)) ∂M.volMeasure)) -
      ∫ u : Euc d, f u ∂volume =
      (1 / (N : ℝ)) * ∑ i : Fin N,
        (((N : ℝ) / M.vol) *
          (∫ z in { z ∈ M.carrier | M.geodDist z ((X N).1 i) ≠ ⊤ ∧ (M.geodDist z ((X N).1 i)).toReal < M.injRadius },
            f (microScale M.vol d N • M.invExp z ((X N).1 i)) ∂M.volMeasure) -
          ∫ u : Euc d, f u ∂volume) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_sub]
    field_simp [hN_pos.ne']
  rw [havg_eq, abs_mul, abs_of_pos (one_div_pos.mpr hN_pos)]
  calc (1 / (N : ℝ)) * |∑ i : Fin N, _|
      ≤ (1 / (N : ℝ)) * ∑ i : Fin N, |_| := mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ < (1 / (N : ℝ)) * ∑ _i : Fin N, ε := by
        refine mul_lt_mul_of_pos_left (Finset.sum_lt_sum_of_nonempty ?_ fun i _ => hbound i) (by positivity)
        exact ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    _ = ε := by simp [Finset.sum_const, Fintype.card_fin]; field_simp [hN_pos.ne']

/-- Uniform second-moment bound on the ball counts of `cloudMeasure M (X N)` (eq. 6.7):
if `gaussH(X N, 1)` is bounded (in particular, converges to `Λ.thetaSeries 1`), then for every
`L > 0` there exist `C_L > 0` and `N₀` such that for all `N ≥ N₀`:
`∫ ω, (∑' k, extCont (radialBump L (L + 1)) (ω k))^2 ∂P_N ≤ C_L`. -/
lemma second_moment_bound {d m : ℕ} (Λ : UnitLattice d) (M : HomogeneousManifold d m)
    (hd : 2 ≤ d) (X : ∀ N : ℕ, Config M.carrier N)
    (hH1 : Tendsto (fun N : ℕ => gaussH M.vol d (X N).1 1) atTop (nhds (Λ.thetaSeries 1)))
    (L : ℝ) (hL : 0 < L) :
    ∃ (C_L : ℝ) (N₀ : ℕ), 0 < C_L ∧
      ∀ N : ℕ, N₀ ≤ N →
        (∫ ω, (∑' k : ℕ, extCont (radialBump L (L + 1)) (ω k)) ^ 2
            ∂(cloudMeasure M (X N) : Measure (Cfg d))) ≤ C_L := by
  have : IsFiniteMeasure M.volMeasure := M.isFiniteMeasure
  have : IsProbabilityMeasure M.probMeasure := probMeasure_isProbabilityMeasure M
  have hd_pos : 0 < d := by omega
  let f : Euc d → ℝ := radialBump L (L + 1)
  have hf_cont : Continuous f := radialBump_continuous L (L + 1)
  have hf_supp : HasCompactSupport f := radialBump_hasCompactSupport (by linarith)
  have hf_rad : ∀ u v : Euc d, ‖u‖ = ‖v‖ → f u = f v := radialBump_radial L (L + 1)
  have hf_ext_cont : Continuous (extCont f) :=
    continuous_extCont hf_cont ⟨L + 1, by linarith, fun v hv => radialBump_eq_zero (by linarith) hv⟩
  -- Use `M.normal_coord_recenter` with `b = L + 1` and `T = L + 1`!
  rcases M.normal_coord_recenter (L + 1) (L + 1) (by linarith) (by linarith) with ⟨C_rec, N_rec, hC_rec, hrec⟩
  -- Wait for `R_N ≥ C_rec + 1`, `gaussH(X N, 1) ≤ Λ.thetaSeries 1 + 1`, and radial avg error `< 1`!
  have hR_tend : Tendsto (fun N : ℕ => microScale M.vol d N) atTop atTop :=
    (tendsto_rpow_atTop (by positivity : (0 : ℝ) < 1 / (d : ℝ))).comp
      (tendsto_natCast_atTop_atTop.atTop_div_const M.vol_pos)
  have hev_R : ∀ᶠ N : ℕ in atTop, C_rec + 1 ≤ microScale M.vol d N :=
    hR_tend.eventually (eventually_ge_atTop (C_rec + 1))
  have hev_H : ∀ᶠ N : ℕ in atTop, gaussH M.vol d (X N).1 1 ≤ Λ.thetaSeries 1 + 1 :=
    hH1.eventually (ge_mem_nhds (by linarith))
  have hev_rad := (Metric.tendsto_atTop.mp (M.normal_coord_radial_avg f hf_cont hf_supp hf_rad)) 1 zero_lt_one
  rcases hev_rad with ⟨N_rad, hN_rad⟩
  rcases Filter.eventually_atTop.mp ((hev_R.and hev_H).and (eventually_ge_atTop (max N_rec (max N_rad 1)))) with ⟨N₀, hN₀⟩
  let I_f : ℝ := ∫ u : Euc d, f u ∂volume
  have hIf_nn : 0 ≤ I_f := integral_nonneg fun u => radialBump_nonneg L (L + 1) u
  have hΘ_pos : 0 < Λ.thetaSeries 1 := by
    have := unitLattice_theta_sub_one_nonneg Λ zero_lt_one; linarith
  let C_L : ℝ := Real.exp (Real.pi * (2 * L + 3) ^ 2) * (I_f + 1) * (Λ.thetaSeries 1 + 1) + 1
  refine ⟨C_L, N₀, by dsimp [C_L]; positivity, fun N hN => ?_⟩
  rcases hN₀ N hN with ⟨⟨hR_big, hH_bd⟩, hN_big⟩
  have hN1 : 1 ≤ N := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hN_big)
  have hN_rec : N_rec ≤ N := le_trans (le_max_left _ _) hN_big
  have hN_rad' : N_rad ≤ N := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hN_big)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  let R : ℝ := microScale M.vol d N
  have hR_pos : 0 < R := microScale_pos M.vol_pos (by omega)
  -- Rewrite the `cloudMeasure` integral as an integral over `M.probMeasure`!
  have hfin_ae : ∀ᵐ ω ∂(cloudMeasure M (X N) : Measure (Cfg d)),
      (∑' k : ℕ, extCont f (ω k)) ^ 2 = (∑ k ∈ Finset.range N, extCont f (ω k)) ^ 2 := by
    have hset : MeasurableSet { ω : Cfg d | ∀ k : ℕ, N ≤ k → ω k = northPole d } := by
      have : { ω : Cfg d | ∀ k : ℕ, N ≤ k → ω k = northPole d } =
          ⋂ (k : { k : ℕ // N ≤ k }), { ω : Cfg d | ω k.1 = northPole d } := by ext ω; simp
      rw [this]
      exact MeasurableSet.iInter fun k => (isClosed_eq (continuous_apply k.1) continuous_const).measurableSet
    have hprob1 : ((cloudMeasure M (X N) : Measure (Cfg d))
        { ω : Cfg d | ∀ k : ℕ, N ≤ k → ω k = northPole d }) = 1 := by
      change Measure.map (localCloud M (X N).1) M.probMeasure _ = 1
      rw [Measure.map_apply (measurable_localCloud M (X N)) hset]
      have huniv : localCloud M (X N).1 ⁻¹' { ω : Cfg d | ∀ k : ℕ, N ≤ k → ω k = northPole d } = Set.univ := by
        ext z; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        intro k hk; simp [localCloud, sortVec, not_lt.mpr hk]
      rw [huniv, measure_univ]
    have hae : ∀ᵐ ω ∂(cloudMeasure M (X N) : Measure (Cfg d)), ∀ k : ℕ, N ≤ k → ω k = northPole d := by
      rw [ae_iff]
      have hcomp := measure_compl (μ := (cloudMeasure M (X N) : Measure (Cfg d))) hset (measure_ne_top _ _)
      rw [measure_univ, hprob1, tsub_self] at hcomp; exact hcomp
    filter_upwards [hae] with ω hω
    congr 1
    exact tsum_eq_sum fun k hk => by
      simp only [Finset.mem_range, not_lt] at hk; rw [hω k hk, extCont_northPole]
  have hcont_sq : Continuous (fun ω : Cfg d => (∑ k ∈ Finset.range N, extCont f (ω k)) ^ 2) :=
    (continuous_finsetSum _ fun k _ => hf_ext_cont.comp (continuous_apply k)).pow 2
  rw [integral_congr_ae hfin_ae]
  change (∫ ω, (∑ k ∈ Finset.range N, extCont f (ω k)) ^ 2 ∂(Measure.map (localCloud M (X N).1) M.probMeasure)) ≤ C_L
  rw [integral_map (measurable_localCloud M (X N)).aemeasurable hcont_sq.aestronglyMeasurable]
  -- Pointwise bound for `z ∈ M.carrier`:
  -- `(∑_i extCont f (rawPt z i))^2 ≤ e^{π (2L + 3)^2} * ∑_{i, j} extCont f (rawPt z i) * exp(-π (R ‖x_i - x_j‖)^2)`!
  have hpt_bd : ∀ z ∈ M.carrier,
      (∑ k ∈ Finset.range N, extCont f (localCloud M (X N).1 z k)) ^ 2 ≤
      Real.exp (Real.pi * (2 * L + 3) ^ 2) *
        ∑ i : Fin N, ∑ j : Fin N,
          extCont f (rawPt M (X N).1 N z i) * Real.exp (-Real.pi * (R * ‖(X N).1 i - (X N).1 j‖) ^ 2) := by
    intro z hz
    have hsum_eq : (∑ k ∈ Finset.range N, extCont f (localCloud M (X N).1 z k)) =
        ∑ i : Fin N, extCont f (rawPt M (X N).1 N z i) := by
      rw [← sortVec_tsum_eq (rawPt M (X N).1 N z) (extCont_northPole f)]
      symm; exact tsum_eq_sum fun k hk => by
        simp only [Finset.mem_range, not_lt] at hk
        simp [sortVec, not_lt.mpr hk, extCont_northPole]
    rw [hsum_eq, sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    -- If either `extCont f (rawPt z i) = 0` or `extCont f (rawPt z j) = 0`, LHS is `0 ≤ RHS`!
    have hnn_i : 0 ≤ extCont f (rawPt M (X N).1 N z i) := by
      unfold extCont
      split_ifs
      · exact le_rfl
      · exact radialBump_nonneg L (L + 1) _
    by_cases hzi : M.geodDist z ((X N).1 i) ≠ ⊤ ∧ (M.geodDist z ((X N).1 i)).toReal < M.injRadius ∧
        ‖R • M.invExp z ((X N).1 i)‖ < L + 1
    · by_cases hzj : M.geodDist z ((X N).1 j) ≠ ⊤ ∧ (M.geodDist z ((X N).1 j)).toReal < M.injRadius ∧
          ‖R • M.invExp z ((X N).1 j)‖ < L + 1
      · -- Both `i` and `j` lie in `B(0, L + 1)` in normal coordinates at `z`!
        rcases hrec N hN_rec z hz ((X N).1 i) ((X N).2.1 i) hzi.1 hzi.2.1 hzi.2.2.le with ⟨P_iso, hP⟩
        have hP_j := hP ((X N).1 j) ((X N).2.1 j) hzj.1 hzj.2.1 (by linarith [hzj.2.2])
        have hinv_le : ‖R • M.invExp ((X N).1 i) ((X N).1 j)‖ ≤ 2 * L + 3 := by
          have htri := norm_sub_le (R • M.invExp ((X N).1 i) ((X N).1 j) -
              P_iso (R • M.invExp z ((X N).1 j) - R • M.invExp z ((X N).1 i)))
            (-(P_iso (R • M.invExp z ((X N).1 j) - R • M.invExp z ((X N).1 i))))
          rw [sub_neg_eq_add, sub_add_cancel, norm_neg, P_iso.norm_map] at htri
          have hCR : C_rec / R ≤ 1 := (div_le_one hR_pos).mpr (by linarith)
          have hdiff : ‖R • M.invExp z ((X N).1 j) - R • M.invExp z ((X N).1 i)‖ ≤ 2 * (L + 1) := by
            have := norm_sub_le (R • M.invExp z ((X N).1 j)) (R • M.invExp z ((X N).1 i))
            linarith [hzi.2.2, hzj.2.2]
          linarith [hP_j.2.2]
        have hchord_le : R * ‖(X N).1 i - (X N).1 j‖ ≤ 2 * L + 3 := by
          have h1 : ‖(X N).1 i - (X N).1 j‖ ≤ (M.geodDist ((X N).1 i) ((X N).1 j)).toReal :=
            M.norm_le_geodDist _ ((X N).2.1 i) _ ((X N).2.1 j) hP_j.1
          have h2 : ‖R • M.invExp ((X N).1 i) ((X N).1 j)‖ = R * (M.geodDist ((X N).1 i) ((X N).1 j)).toReal := by
            rw [norm_smul, Real.norm_of_nonneg hR_pos.le,
              M.invExp_norm _ ((X N).2.1 i) _ ((X N).2.1 j) hP_j.1 hP_j.2.1.le]
          nlinarith
        have h1_le_exp : (1 : ℝ) ≤ Real.exp (Real.pi * (2 * L + 3) ^ 2) *
            Real.exp (-Real.pi * (R * ‖(X N).1 i - (X N).1 j‖) ^ 2) := by
          rw [← Real.exp_add]
          apply Real.one_le_exp
          have hsq : (R * ‖(X N).1 i - (X N).1 j‖) ^ 2 ≤ (2 * L + 3) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hchord_le 2
          nlinarith [Real.pi_pos]
        have hfj_le : extCont f (rawPt M (X N).1 N z j) ≤ 1 := by
          unfold extCont
          split_ifs
          · exact zero_le_one
          · exact radialBump_le_one L (L + 1) _
        calc extCont f (rawPt M (X N).1 N z i) * extCont f (rawPt M (X N).1 N z j)
            ≤ extCont f (rawPt M (X N).1 N z i) * 1 := mul_le_mul_of_nonneg_left hfj_le hnn_i
          _ ≤ extCont f (rawPt M (X N).1 N z i) * (Real.exp (Real.pi * (2 * L + 3) ^ 2) *
                Real.exp (-Real.pi * (R * ‖(X N).1 i - (X N).1 j‖) ^ 2)) :=
              mul_le_mul_of_nonneg_left h1_le_exp hnn_i
          _ = Real.exp (Real.pi * (2 * L + 3) ^ 2) *
                (extCont f (rawPt M (X N).1 N z i) * Real.exp (-Real.pi * (R * ‖(X N).1 i - (X N).1 j‖) ^ 2)) := by ring
      · -- `extCont f (rawPt z j) = 0`!
        have hfj0 : extCont f (rawPt M (X N).1 N z j) = 0 := by
          dsimp only [rawPt]
          split_ifs with hc
          · rw [extCont_stereo]
            have hge : L + 1 ≤ ‖microScale M.vol d N • M.invExp z ((X N).1 j)‖ :=
              not_lt.mp fun h => hzj ⟨hc.1, hc.2, h⟩
            exact radialBump_eq_zero (by linarith) hge
          · exact extCont_northPole f
        rw [hfj0, mul_zero]; positivity
    · -- `extCont f (rawPt z i) = 0`!
      have hfi0 : extCont f (rawPt M (X N).1 N z i) = 0 := by
        dsimp only [rawPt]
        split_ifs with hc
        · rw [extCont_stereo]
          have hge : L + 1 ≤ ‖microScale M.vol d N • M.invExp z ((X N).1 i)‖ :=
            not_lt.mp fun h => hzi ⟨hc.1, hc.2, h⟩
          exact radialBump_eq_zero (by linarith) hge
        · exact extCont_northPole f
      rw [hfi0, zero_mul, zero_mul, mul_zero]
  -- Integrate `hpt_bd` over `M.probMeasure`!
  have hint_lhs : Integrable (fun z => (∑ k ∈ Finset.range N, extCont f (localCloud M (X N).1 z k)) ^ 2) M.probMeasure := by
    refine (integrable_const ((N : ℝ) ^ 2)).mono'
      (hcont_sq.measurable.comp (measurable_localCloud M (X N))).aestronglyMeasurable
      (Eventually.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hsum_le : |∑ k ∈ Finset.range N, extCont f (localCloud M (X N).1 z k)| ≤ (N : ℝ) := by
      have hnn : 0 ≤ ∑ k ∈ Finset.range N, extCont f (localCloud M (X N).1 z k) :=
        Finset.sum_nonneg fun k _ => by
          unfold extCont
          split_ifs
          · exact le_rfl
          · exact radialBump_nonneg _ _ _
      rw [abs_of_nonneg hnn]
      calc _ ≤ ∑ _k ∈ Finset.range N, (1 : ℝ) := Finset.sum_le_sum fun k _ => by
            unfold extCont
            split_ifs
            · exact zero_le_one
            · exact radialBump_le_one _ _ _
        _ = (N : ℝ) := by simp
    simpa [sq_abs] using sq_le_sq' (by linarith [abs_nonneg (∑ k ∈ Finset.range N, extCont f (localCloud M (X N).1 z k))]) hsum_le
  have hint_ij : ∀ i j : Fin N, Integrable (fun z => extCont f (rawPt M (X N).1 N z i) *
      Real.exp (-Real.pi * (R * ‖(X N).1 i - (X N).1 j‖) ^ 2)) M.probMeasure := fun i j =>
    (integrable_const (1 : ℝ)).mono'
      ((hf_ext_cont.measurable.comp (measurable_rawPt M (X N) i)).mul measurable_const).aestronglyMeasurable
      (Eventually.of_forall fun z => by
        have hnn : 0 ≤ extCont f (rawPt M (X N).1 N z i) := by
          unfold extCont
          split_ifs
          · exact le_rfl
          · exact radialBump_nonneg _ _ _
        have hle1 : extCont f (rawPt M (X N).1 N z i) ≤ 1 := by
          unfold extCont
          split_ifs
          · exact zero_le_one
          · exact radialBump_le_one _ _ _
        have hexp1 : Real.exp (-Real.pi * (R * ‖(X N).1 i - (X N).1 j‖) ^ 2) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by rw [neg_mul]; linarith [show 0 ≤ Real.pi * (R * ‖(X N).1 i - (X N).1 j‖) ^ 2 by positivity])
        rw [Real.norm_of_nonneg (mul_nonneg hnn (Real.exp_nonneg _))]
        exact (mul_le_mul hle1 hexp1 (Real.exp_nonneg _) zero_le_one).trans_eq (one_mul _))
  have hint_rhs : Integrable (fun z => Real.exp (Real.pi * (2 * L + 3) ^ 2) *
      ∑ i : Fin N, ∑ j : Fin N,
        extCont f (rawPt M (X N).1 N z i) * Real.exp (-Real.pi * (R * ‖(X N).1 i - (X N).1 j‖) ^ 2)) M.probMeasure :=
    (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint_ij i j).const_mul _
  have hmono : (∫ z, (∑ k ∈ Finset.range N, extCont f (localCloud M (X N).1 z k)) ^ 2 ∂M.probMeasure) ≤
      Real.exp (Real.pi * (2 * L + 3) ^ 2) *
        ∑ i : Fin N, (∫ z, extCont f (rawPt M (X N).1 N z i) ∂M.probMeasure) *
          ∑ j : Fin N, Real.exp (-Real.pi * (R * ‖(X N).1 i - (X N).1 j‖) ^ 2) := by
    calc _ ≤ ∫ z, Real.exp (Real.pi * (2 * L + 3) ^ 2) *
            ∑ i : Fin N, ∑ j : Fin N,
              extCont f (rawPt M (X N).1 N z i) * Real.exp (-Real.pi * (R * ‖(X N).1 i - (X N).1 j‖) ^ 2) ∂M.probMeasure :=
          integral_mono_ae hint_lhs hint_rhs ((ae_iff.mpr (probMeasure_compl_zero M)).mono hpt_bd)
      _ = Real.exp (Real.pi * (2 * L + 3) ^ 2) *
            ∑ i : Fin N, ∑ j : Fin N,
              (∫ z, extCont f (rawPt M (X N).1 N z i) ∂M.probMeasure) *
                Real.exp (-Real.pi * (R * ‖(X N).1 i - (X N).1 j‖) ^ 2) := by
          rw [integral_const_mul, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint_ij i j]
          congr 1; refine Finset.sum_congr rfl fun i _ => ?_
          rw [integral_finsetSum _ fun j _ => hint_ij i j]
          refine Finset.sum_congr rfl fun j _ => integral_mul_const _ _
      _ = _ := by
          congr 1; refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
  -- Bound each `∫ z, extCont f (rawPt z i) ∂M.probMeasure ≤ (I_f + 1) / N` via `hN_rad`!
  have hi_bd : ∀ i : Fin N, (∫ z, extCont f (rawPt M (X N).1 N z i) ∂M.probMeasure) ≤ (I_f + 1) / (N : ℝ) := by
    intro i
    rw [integral_probMeasure]
    have hset_meas : MeasurableSet { z ∈ M.carrier | M.geodDist z ((X N).1 i) ≠ ⊤ ∧
        (M.geodDist z ((X N).1 i)).toReal < M.injRadius } :=
      M.isCompact.isClosed.measurableSet.inter
        ((measurableSet_eq_fun (M.geodDist_measurable ((X N).1 i) ((X N).2.1 i)) measurable_const).compl.inter
          (measurableSet_lt (M.geodDist_measurable ((X N).1 i) ((X N).2.1 i)).ennreal_toReal measurable_const))
    have hvol_eq : (∫ z, extCont f (rawPt M (X N).1 N z i) ∂M.volMeasure) =
        ∫ z in { z ∈ M.carrier | M.geodDist z ((X N).1 i) ≠ ⊤ ∧ (M.geodDist z ((X N).1 i)).toReal < M.injRadius },
          f (R • M.invExp z ((X N).1 i)) ∂M.volMeasure := by
      rw [← integral_indicator hset_meas]
      refine integral_congr_ae ?_
      filter_upwards [ae_iff.mpr M.vol_compl_zero] with z hz
      by_cases hc : M.geodDist z ((X N).1 i) ≠ ⊤ ∧ (M.geodDist z ((X N).1 i)).toReal < M.injRadius
      · have hmem : z ∈ { z ∈ M.carrier | M.geodDist z ((X N).1 i) ≠ ⊤ ∧ (M.geodDist z ((X N).1 i)).toReal < M.injRadius } :=
          ⟨hz, hc.1, hc.2⟩
        rw [Set.indicator_of_mem hmem]
        simp [rawPt, hc, extCont_stereo, R]
      · rw [Set.indicator_of_notMem (fun h => hc ⟨h.2.1, h.2.2⟩)]
        simp [rawPt, hc, extCont_northPole]
    rw [hvol_eq]
    have hsup := hN_rad N hN_rad'
    rw [Real.dist_eq, sub_zero] at hsup
    have hbdd : BddAbove { e : ℝ | ∃ x ∈ M.carrier,
        e = |((N : ℝ) / M.vol) *
              (∫ z in { z ∈ M.carrier | M.geodDist z x ≠ ⊤ ∧ (M.geodDist z x).toReal < M.injRadius },
                f (microScale M.vol d N • M.invExp z x) ∂M.volMeasure) -
            I_f| } := by
      refine ⟨(N : ℝ) + |I_f|, ?_⟩
      rintro e ⟨x, hx, rfl⟩
      have h1 : |∫ z in { z ∈ M.carrier | M.geodDist z x ≠ ⊤ ∧ (M.geodDist z x).toReal < M.injRadius },
          f (microScale M.vol d N • M.invExp z x) ∂M.volMeasure| ≤ M.vol := by
        calc _ ≤ ∫ z in { z ∈ M.carrier | M.geodDist z x ≠ ⊤ ∧ (M.geodDist z x).toReal < M.injRadius },
              ‖f (microScale M.vol d N • M.invExp z x)‖ ∂M.volMeasure := norm_integral_le_integral_norm _
          _ ≤ ∫ _z in { z ∈ M.carrier | M.geodDist z x ≠ ⊤ ∧ (M.geodDist z x).toReal < M.injRadius },
              (1 : ℝ) ∂M.volMeasure := by
            refine setIntegral_mono_on ?_ (integrable_const _).integrableOn ?_ fun z _ => ?_
            · refine (integrable_const (1 : ℝ)).mono' ?_ (Eventually.of_forall fun z => ?_)
              · exact (hf_cont.norm.measurable.comp ((continuous_const_smul _).measurable.comp
                  (M.invExp_measurable x hx))).aestronglyMeasurable
              · rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (radialBump_nonneg _ _ _)]
                exact radialBump_le_one _ _ _
            · exact M.isCompact.isClosed.measurableSet.inter
                ((measurableSet_eq_fun (M.geodDist_measurable x hx) measurable_const).compl.inter
                  (measurableSet_lt (M.geodDist_measurable x hx).ennreal_toReal measurable_const))
            · rw [Real.norm_of_nonneg (radialBump_nonneg _ _ _)]; exact radialBump_le_one _ _ _
          _ ≤ ∫ _z, (1 : ℝ) ∂M.volMeasure := by
            rw [setIntegral_const, integral_const, smul_eq_mul, smul_eq_mul]
            exact mul_le_mul_of_nonneg_right (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Set.subset_univ _)))
              zero_le_one
          _ = M.vol := by rw [integral_const_volMeasure]; ring
      calc _ ≤ |((N : ℝ) / M.vol) * (∫ z in { z ∈ M.carrier | M.geodDist z x ≠ ⊤ ∧ (M.geodDist z x).toReal < M.injRadius },
              f (microScale M.vol d N • M.invExp z x) ∂M.volMeasure)| + |I_f| := abs_sub _ _
        _ = ((N : ℝ) / M.vol) * |∫ z in { z ∈ M.carrier | M.geodDist z x ≠ ⊤ ∧ (M.geodDist z x).toReal < M.injRadius },
              f (microScale M.vol d N • M.invExp z x) ∂M.volMeasure| + |I_f| := by
            rw [abs_mul, abs_of_pos (div_pos hN_pos M.vol_pos)]
        _ ≤ ((N : ℝ) / M.vol) * M.vol + |I_f| :=
            add_le_add (mul_le_mul_of_nonneg_left h1 (div_nonneg hN_pos.le M.vol_pos.le)) le_rfl
        _ = (N : ℝ) + |I_f| := by field_simp [M.vol_pos.ne']
    have hle := (le_csSup hbdd ⟨(X N).1 i, (X N).2.1 i, rfl⟩).trans ((le_abs_self _).trans hsup.le)
    have hdiff : ((N : ℝ) / M.vol) *
        (∫ z in { z ∈ M.carrier | M.geodDist z ((X N).1 i) ≠ ⊤ ∧ (M.geodDist z ((X N).1 i)).toReal < M.injRadius },
          f (R • M.invExp z ((X N).1 i)) ∂M.volMeasure) ≤ I_f + 1 := by
      linarith [(abs_le.mp hle).2]
    have hmul := mul_le_mul_of_nonneg_left hdiff (one_div_nonneg.mpr hN_pos.le)
    have hlhs : (1 / (N : ℝ)) * (((N : ℝ) / M.vol) *
        (∫ z in { z ∈ M.carrier | M.geodDist z ((X N).1 i) ≠ ⊤ ∧ (M.geodDist z ((X N).1 i)).toReal < M.injRadius },
          f (R • M.invExp z ((X N).1 i)) ∂M.volMeasure)) =
        M.vol⁻¹ * ∫ z in { z ∈ M.carrier | M.geodDist z ((X N).1 i) ≠ ⊤ ∧ (M.geodDist z ((X N).1 i)).toReal < M.injRadius },
          f (R • M.invExp z ((X N).1 i)) ∂M.volMeasure := by
      field_simp [hN_pos.ne', M.vol_pos.ne']
    linarith [show (1 / (N : ℝ)) * (I_f + 1) = (I_f + 1) / (N : ℝ) by ring]
  -- Finish the bound using `gaussH(X N, 1) ≤ Λ.thetaSeries 1 + 1`!
  refine hmono.trans ?_
  calc Real.exp (Real.pi * (2 * L + 3) ^ 2) *
        ∑ i : Fin N, (∫ z, extCont f (rawPt M (X N).1 N z i) ∂M.probMeasure) *
          ∑ j : Fin N, Real.exp (-Real.pi * (R * ‖(X N).1 i - (X N).1 j‖) ^ 2)
      ≤ Real.exp (Real.pi * (2 * L + 3) ^ 2) *
          ∑ i : Fin N, ((I_f + 1) / (N : ℝ)) *
            ∑ j : Fin N, Real.exp (-Real.pi * (R * ‖(X N).1 i - (X N).1 j‖) ^ 2) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_right (hi_bd i) (Finset.sum_nonneg fun _ _ => Real.exp_nonneg _)) (Real.exp_nonneg _)
    _ = Real.exp (Real.pi * (2 * L + 3) ^ 2) * (I_f + 1) * gaussH M.vol d (X N).1 1 := by
        rw [← Finset.mul_sum]
        unfold gaussH
        simp only [mul_one, R]; ring
    _ ≤ Real.exp (Real.pi * (2 * L + 3) ^ 2) * (I_f + 1) * (Λ.thetaSeries 1 + 1) := by
        exact mul_le_mul_of_nonneg_left hH_bd (by positivity)
    _ ≤ C_L := by dsimp [C_L]; linarith

set_option maxHeartbeats 600000 in
/-- Pair-correlation upper bound for truncated sums under `cloudMeasure M (X N)`:
for continuous radial `w ≥ 0` supported in `B(0, b)` (`b > 0`) and continuous `g ≥ 0` on `ℝ`
supported in `(-∞, T₀]` (`T₀ > 0`), the limsup of the finite-`K` pair sum under `cloudMeasure M (X N)`
is bounded by `(∫ w) * ∑'_{n ≠ 0} g(‖Λ.point n‖)`. -/
lemma pair_sum_limsup_le {d m : ℕ} (Λ : UnitLattice d) (M : HomogeneousManifold d m)
    (hd : 2 ≤ d) (X : ∀ N : ℕ, Config M.carrier N)
    (hsat : ∀ t : ℝ, 0 < t → Tendsto (fun N : ℕ => gaussH M.vol d (X N).1 t) atTop (nhds (Λ.thetaSeries t)))
    (w : Euc d → ℝ) (hw_cont : Continuous w) (hw_nn : ∀ u, 0 ≤ w u)
    (hw_rad : ∀ u v, ‖u‖ = ‖v‖ → w u = w v)
    (b : ℝ) (hb : 0 < b) (hw_supp : ∀ u, b ≤ ‖u‖ → w u = 0)
    (g : ℝ → ℝ) (hg_cont : Continuous g) (hg_nn : ∀ r, 0 ≤ g r)
    (T₀ : ℝ) (hT₀ : 0 < T₀) (hg_supp : ∀ r, T₀ ≤ r → g r = 0)
    (K : ℕ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ N : ℕ in atTop,
      (∫ ω, (∑ k₁ ∈ Finset.range K, ∑ k₂ ∈ Finset.range K,
          if k₁ = k₂ then 0 else
            extCont w (ω k₁) * extCont (radialBump (b + T₀ + 1) (b + T₀ + 2)) (ω k₂) *
              g ‖stereoInv (ω k₁) - stereoInv (ω k₂)‖)
          ∂(cloudMeasure M (X N) : Measure (Cfg d))) ≤
        (∫ u : Euc d, w u ∂volume) * (∑' n : Fin d → ℤ, if n = 0 then 0 else g ‖Λ.point n‖) + η := by
  have : IsFiniteMeasure M.volMeasure := M.isFiniteMeasure
  have : IsProbabilityMeasure M.probMeasure := probMeasure_isProbabilityMeasure M
  have hd_pos : 0 < d := by omega
  let χ : Euc d → ℝ := radialBump (b + T₀ + 1) (b + T₀ + 2)
  have hχ_cont : Continuous χ := radialBump_continuous _ _
  have hw_cs : HasCompactSupport w := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Euc d) b) ?_
    intro u hu; rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hgt; push Not at hgt; exact hu (hw_supp u hgt.le)
  have hw_ext_cont : Continuous (extCont w) := continuous_extCont hw_cont ⟨b, hb.le, hw_supp⟩
  have hχ_ext_cont : Continuous (extCont χ) :=
    continuous_extCont hχ_cont ⟨b + T₀ + 2, by linarith, fun v hv => radialBump_eq_zero (by linarith) hv⟩
  -- Continuous bounded pair kernel `G : SpherePt d → SpherePt d → ℝ` vanishing at `northPole d`!
  let G : SpherePt d → SpherePt d → ℝ := fun y₁ y₂ =>
    extCont w y₁ * extCont χ y₂ * g ‖stereoInv y₁ - stereoInv y₂‖
  have hG_cont : Continuous (Function.uncurry G) := by
    rw [continuous_iff_continuousAt]
    rintro ⟨y₁, y₂⟩
    by_cases h1 : y₁ = northPole d
    · -- In a neighborhood of `y₁ = northPole d`, `extCont w = 0`, so `G = 0`!
      have hopen : IsOpen { p : SpherePt d × SpherePt d | radThresh b < sphereLast p.1 } :=
        isOpen_lt continuous_const ((continuous_sphereLast d).comp continuous_fst)
      have hmem : (y₁, y₂) ∈ { p : SpherePt d × SpherePt d | radThresh b < sphereLast p.1 } := by
        simp [h1, sphereLast_northPole, radThresh_lt_one]
      refine (continuous_const : Continuous fun _ : SpherePt d × SpherePt d => (0 : ℝ)).continuousAt.congr ?_
      filter_upwards [hopen.mem_nhds hmem] with p hp
      have hw0 : extCont w p.1 = 0 := by
        by_cases hp1 : p.1 = northPole d
        · simp [extCont, hp1]
        · simp only [extCont, hp1, ↓reduceIte]
          apply hw_supp
          by_contra hlt; push Not at hlt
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
            apply radialBump_eq_zero (by linarith)
            by_contra hlt; push Not at hlt
            exact not_lt_of_ge ((sphereLast_le_radThresh_iff (by linarith)).mpr ⟨hp2, hlt.le⟩) hp
        simp [Function.uncurry, G, hχ0]
      · have hopen : IsOpen { p : SpherePt d × SpherePt d | p.1 ≠ northPole d ∧ p.2 ≠ northPole d } :=
          ((isClosed_singleton (x := northPole d)).isOpen_compl.preimage continuous_fst).inter
            ((isClosed_singleton (x := northPole d)).isOpen_compl.preimage continuous_snd)
        have hcont_on : ContinuousOn (Function.uncurry G)
            { p : SpherePt d × SpherePt d | p.1 ≠ northPole d ∧ p.2 ≠ northPole d } := by
          refine ((hw_ext_cont.comp continuous_fst).continuousOn.mul
            ((hχ_ext_cont.comp continuous_snd).continuousOn)).mul ?_
          refine hg_cont.comp_continuousOn ?_
          refine (((continuousOn_stereoInv d).comp continuous_fst.continuousOn fun p hp => hp.1).sub
            ((continuousOn_stereoInv d).comp continuous_snd.continuousOn fun p hp => hp.2)).norm
        exact hcont_on.continuousAt (hopen.mem_nhds ⟨h1, h2⟩)
  have hG_nn : ∀ y₁ y₂, 0 ≤ G y₁ y₂ := fun y₁ y₂ => by
    dsimp [G]
    have h1 : 0 ≤ extCont w y₁ := by
      unfold extCont; split_ifs
      · exact le_rfl
      · exact hw_nn _
    have h2 : 0 ≤ extCont χ y₂ := by
      unfold extCont; split_ifs
      · exact le_rfl
      · exact radialBump_nonneg _ _ _
    exact mul_nonneg (mul_nonneg h1 h2) (hg_nn _)
  have hG_l : ∀ y₂, G (northPole d) y₂ = 0 := fun y₂ => by simp [G, extCont_northPole]
  have hG_r : ∀ y₁, G y₁ (northPole d) = 0 := fun y₁ => by simp [G, extCont_northPole]
  -- Pick `δ_g > 0` by uniform continuity of `g` on compact `[-1, T₀ + 2]`!
  let I_w : ℝ := ∫ u : Euc d, w u ∂volume
  have hIw_nn : 0 ≤ I_w := integral_nonneg hw_nn
  have hΘ_pos : 0 < Λ.thetaSeries 1 := by linarith [unitLattice_theta_sub_one_nonneg Λ zero_lt_one]
  let S_Λ : ℝ := ∑' n : Fin d → ℤ, if n = 0 then 0 else g ‖Λ.point n‖
  have hS_Λ_nn : 0 ≤ S_Λ := tsum_nonneg fun n => by
    split_ifs
    · exact le_rfl
    · exact hg_nn _
  -- Error budget `ε₁ > 0` for the uniform `g` approximation on `B(0, T₀ + 2)`:
  let M_pair : ℝ := Real.exp (Real.pi * (T₀ + 2) ^ 2) * (Λ.thetaSeries 1 + 1)
  have hM_pair_pos : 0 < M_pair := by dsimp [M_pair]; positivity
  let ε_g : ℝ := η / (4 * (I_w + 1) * M_pair)
  have hε_g_pos : 0 < ε_g := by dsimp [ε_g]; positivity
  have hg_unif := (isCompact_Icc (a := (-1 : ℝ)) (b := T₀ + 2)).uniformContinuousOn_of_continuous hg_cont.continuousOn
  rw [Metric.uniformContinuousOn_iff] at hg_unif
  rcases hg_unif ε_g hε_g_pos with ⟨δ_g, hδ_g_pos, hδ_g⟩
  -- Use `M.normal_coord_recenter` with `b` and `T = T₀ + 1`!
  rcases M.normal_coord_recenter b (T₀ + 1) hb (by linarith) with ⟨C_rec, N_rec, hC_rec, hrec⟩
  -- Pick `g_pad` continuous `≥ 0` on `ℝ` with `g(r) ≤ g(r') + ε_g` whenever `|r - r'| < δ_g`!
  -- Actually we can bound directly pointwise: for `N` large, `|‖u_i - u_j‖ - R ‖x_i - x_j‖| < min δ_g 1`,
  -- so `g ‖u_i - u_j‖ ≤ g (R ‖x_i - x_j‖) + ε_g * exp(π (T₀ + 2)^2) * exp(-π (R ‖x_i - x_j‖)^2)`!
  have hR_tend : Tendsto (fun N : ℕ => microScale M.vol d N) atTop atTop :=
    (tendsto_rpow_atTop (by positivity : (0 : ℝ) < 1 / (d : ℝ))).comp
      (tendsto_natCast_atTop_atTop.atTop_div_const M.vol_pos)
  -- Wait for `R_N` large enough that:
  -- (a) `(b + T₀ + 2) / R_N ≤ M.shortChordRadius`,
  -- (b) `C_rec / R_N + M.chordGeodConst * (T₀ + 2)^3 / R_N^2 < min δ_g (1/2)`,
  -- (c) `gaussH(X N, 1) ≤ Λ.thetaSeries 1 + 1`,
  -- (d) radial average error of `w` is `< ε_w`,
  -- (e) `vague_radial_convergence_of_gaussH_tendsto` for `g` is within `η / 4 / (I_w + 1)`!
  let R_need : ℝ := max (max ((b + T₀ + 2) / M.shortChordRadius) (2 * C_rec / min δ_g (1 / 2)))
    (max (Real.sqrt (2 * M.chordGeodConst * (T₀ + 2) ^ 3 / min δ_g (1 / 2))) 1) + 1
  have hev_R : ∀ᶠ N : ℕ in atTop, R_need ≤ microScale M.vol d N :=
    hR_tend.eventually (eventually_ge_atTop R_need)
  have hev_H : ∀ᶠ N : ℕ in atTop, gaussH M.vol d (X N).1 1 ≤ Λ.thetaSeries 1 + 1 :=
    hsat 1 zero_lt_one |>.eventually (ge_mem_nhds (by linarith))
  have hvag := vague_radial_convergence_of_gaussH_tendsto Λ M X hsat g hg_cont ⟨T₀, hT₀, hg_supp⟩
  have hvag_pos : 0 < η / (4 * (I_w + 1)) := by positivity
  have hev_vag : ∀ᶠ N : ℕ in atTop,
      (1 / (N : ℝ)) * ∑ i : Fin N, ∑ j : Fin N,
          (if i = j then (0 : ℝ) else g (microScale M.vol d N * ‖(X N).1 i - (X N).1 j‖)) ≤
        S_Λ + η / (4 * (I_w + 1)) :=
    hvag.eventually (ge_mem_nhds (by dsimp [S_Λ]; linarith))
  let ε_w : ℝ := min 1 (η / (4 * (S_Λ + 1)))
  have hε_w_pos : 0 < ε_w := lt_min zero_lt_one (by positivity)
  have hev_rad : ∀ᶠ N : ℕ in atTop,
      sSup { e : ℝ | ∃ x ∈ M.carrier,
        e = |((N : ℝ) / M.vol) *
              (∫ z in { z ∈ M.carrier | M.geodDist z x ≠ ⊤ ∧ (M.geodDist z x).toReal < M.injRadius },
                w (microScale M.vol d N • M.invExp z x) ∂M.volMeasure) - I_w| } < ε_w := by
    have h := (Metric.tendsto_atTop.mp (M.normal_coord_radial_avg w hw_cont hw_cs hw_rad)) ε_w hε_w_pos
    rcases h with ⟨N_r, hN_r⟩
    filter_upwards [eventually_ge_atTop N_r] with N hN
    have h1 := hN_r N hN; rw [Real.dist_eq, sub_zero] at h1
    exact lt_of_le_of_lt (le_abs_self _) h1
  filter_upwards [hev_R, hev_H, hev_vag, hev_rad, eventually_ge_atTop (max N_rec 1)] with N hR_big hH_bd hvag_N hrad_N hN_big
  have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN_big
  have hN_rec : N_rec ≤ N := le_trans (le_max_left _ _) hN_big
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  let R : ℝ := microScale M.vol d N
  have hR_pos : 0 < R := microScale_pos M.vol_pos (by omega)
  have hcont_K : Continuous (fun ω : Cfg d => ∑ k₁ ∈ Finset.range K, ∑ k₂ ∈ Finset.range K,
      if k₁ = k₂ then (0 : ℝ) else G (ω k₁) (ω k₂)) :=
    continuous_finsetSum _ fun k₁ _ => continuous_finsetSum _ fun k₂ _ => by
      by_cases h : k₁ = k₂
      · simp only [h, ↓reduceIte]; exact continuous_const
      · simp only [h, ↓reduceIte]
        exact hG_cont.comp ((continuous_apply k₁ : Continuous fun ω : Cfg d => ω k₁).prodMk (continuous_apply k₂))
  change (∫ ω, (∑ k₁ ∈ Finset.range K, ∑ k₂ ∈ Finset.range K,
      if k₁ = k₂ then (0 : ℝ) else G (ω k₁) (ω k₂)) ∂(Measure.map (localCloud M (X N).1) M.probMeasure)) ≤ _
  rw [integral_map (measurable_localCloud M (X N)).aemeasurable hcont_K.aestronglyMeasurable]
  -- Step 1: Bound the `K`-truncated sum by the full `Fin N × Fin N` sum!
  have hpt1 : ∀ z : Euc m,
      (∑ k₁ ∈ Finset.range K, ∑ k₂ ∈ Finset.range K,
          if k₁ = k₂ then (0 : ℝ) else G (localCloud M (X N).1 z k₁) (localCloud M (X N).1 z k₂)) ≤
      ∑ i : Fin N, ∑ j : Fin N, if i = j then 0 else G (rawPt M (X N).1 N z i) (rawPt M (X N).1 N z j) :=
    fun z => sortVec_pair_range_sum_le (rawPt M (X N).1 N z) hG_nn hG_l hG_r K
  -- Step 2: Pointwise bound for `z ∈ M.carrier` and `i ≠ j`!
  have hpt2 : ∀ z ∈ M.carrier, ∀ i j : Fin N, i ≠ j →
      G (rawPt M (X N).1 N z i) (rawPt M (X N).1 N z j) ≤
      extCont w (rawPt M (X N).1 N z i) *
        (g (R * ‖(X N).1 i - (X N).1 j‖) +
          ε_g * Real.exp (Real.pi * (T₀ + 2) ^ 2) * Real.exp (-Real.pi * (R * ‖(X N).1 i - (X N).1 j‖) ^ 2)) := by
    intro z hz i j hij
    have hw_nn_i : 0 ≤ extCont w (rawPt M (X N).1 N z i) := by
      unfold extCont
      split_ifs
      · exact le_rfl
      · exact hw_nn _
    by_cases hzi : M.geodDist z ((X N).1 i) ≠ ⊤ ∧ (M.geodDist z ((X N).1 i)).toReal < M.injRadius ∧
        ‖R • M.invExp z ((X N).1 i)‖ < b
    · by_cases hzj : M.geodDist z ((X N).1 j) ≠ ⊤ ∧ (M.geodDist z ((X N).1 j)).toReal < M.injRadius ∧
          ‖R • M.invExp z ((X N).1 j)‖ < b + T₀ + 2
      · by_cases hdist : ‖R • M.invExp z ((X N).1 i) - R • M.invExp z ((X N).1 j)‖ < T₀
        · -- Both `i` and `j` are in the recentering window!
          rcases hrec N hN_rec z hz ((X N).1 i) ((X N).2.1 i) hzi.1 hzi.2.1 hzi.2.2.le with ⟨P_iso, hP⟩
          have hP_j := hP ((X N).1 j) ((X N).2.1 j) hzj.1 hzj.2.1 (by linarith [hzj.2.2])
          have h1_diff : |‖R • M.invExp ((X N).1 i) ((X N).1 j)‖ -
              ‖R • M.invExp z ((X N).1 i) - R • M.invExp z ((X N).1 j)‖| ≤ C_rec / R := by
            have hnorm_P : ‖P_iso (R • M.invExp z ((X N).1 j) - R • M.invExp z ((X N).1 i))‖ =
                ‖R • M.invExp z ((X N).1 i) - R • M.invExp z ((X N).1 j)‖ := by
              rw [P_iso.norm_map, norm_sub_rev]
            rw [← hnorm_P]
            exact (abs_norm_sub_norm_le _ _).trans hP_j.2.2
          have hCR_small : C_rec / R < min δ_g (1 / 2) / 2 := by
            have hR1 : 2 * C_rec / min δ_g (1 / 2) < R := by
              dsimp [R, R_need] at hR_big ⊢
              linarith [le_max_left (max ((b + T₀ + 2) / M.shortChordRadius) (2 * C_rec / min δ_g (1 / 2)))
                (max (Real.sqrt (2 * M.chordGeodConst * (T₀ + 2) ^ 3 / min δ_g (1 / 2))) 1),
                le_max_right ((b + T₀ + 2) / M.shortChordRadius) (2 * C_rec / min δ_g (1 / 2))]
            have hm_pos : 0 < min δ_g (1 / 2) := lt_min hδ_g_pos (by norm_num)
            rw [div_lt_div_iff₀ hR_pos two_pos]
            have := (div_lt_iff₀ hm_pos).mp hR1
            nlinarith
          have hgeod_eq : ‖R • M.invExp ((X N).1 i) ((X N).1 j)‖ =
              R * (M.geodDist ((X N).1 i) ((X N).1 j)).toReal := by
            rw [norm_smul, Real.norm_of_nonneg hR_pos.le,
              M.invExp_norm _ ((X N).2.1 i) _ ((X N).2.1 j) hP_j.1 hP_j.2.1.le]
          have hgeod_le : R * (M.geodDist ((X N).1 i) ((X N).1 j)).toReal ≤ T₀ + 1 := by
            have := (abs_le.mp h1_diff).2
            linarith [min_le_right δ_g (1 / 2)]
          have hchord_le_geod : ‖(X N).1 i - (X N).1 j‖ ≤ (M.geodDist ((X N).1 i) ((X N).1 j)).toReal :=
            M.norm_le_geodDist _ ((X N).2.1 i) _ ((X N).2.1 j) hP_j.1
          have hchord_small : ‖(X N).1 i - (X N).1 j‖ ≤ M.shortChordRadius := by
            have hR_sc : (b + T₀ + 2) / M.shortChordRadius < R := by
              dsimp [R, R_need] at hR_big ⊢
              linarith [le_max_left (max ((b + T₀ + 2) / M.shortChordRadius) (2 * C_rec / min δ_g (1 / 2)))
                (max (Real.sqrt (2 * M.chordGeodConst * (T₀ + 2) ^ 3 / min δ_g (1 / 2))) 1),
                le_max_left ((b + T₀ + 2) / M.shortChordRadius) (2 * C_rec / min δ_g (1 / 2))]
            have h1 : R * ‖(X N).1 i - (X N).1 j‖ ≤ T₀ + 1 := by nlinarith
            have h2 := (div_lt_iff₀ M.shortChordRadius_pos).mp hR_sc
            nlinarith [hb]
          have hcg := (M.chord_to_geod _ ((X N).2.1 i) _ ((X N).2.1 j) hchord_small).2
          have hR_chord_le : R * ‖(X N).1 i - (X N).1 j‖ ≤ T₀ + 1 := by nlinarith
          have h2_diff : |R * (M.geodDist ((X N).1 i) ((X N).1 j)).toReal - R * ‖(X N).1 i - (X N).1 j‖| ≤
              M.chordGeodConst * (T₀ + 2) ^ 3 / R ^ 2 := by
            rw [abs_of_nonneg (by nlinarith)]
            have hmul := mul_le_mul_of_nonneg_left hcg hR_pos.le
            have hcub : R * (‖(X N).1 i - (X N).1 j‖ * (M.chordGeodConst * ‖(X N).1 i - (X N).1 j‖ ^ 2)) =
                M.chordGeodConst * (R * ‖(X N).1 i - (X N).1 j‖) ^ 3 / R ^ 2 := by
              field_simp [hR_pos.ne']
            have h3 : (R * ‖(X N).1 i - (X N).1 j‖) ^ 3 ≤ (T₀ + 2) ^ 3 :=
              pow_le_pow_left₀ (by positivity) (by linarith) 3
            have h4 : M.chordGeodConst * (R * ‖(X N).1 i - (X N).1 j‖) ^ 3 / R ^ 2 ≤
                M.chordGeodConst * (T₀ + 2) ^ 3 / R ^ 2 := by
              exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h3 M.chordGeodConst_pos.le) (sq_nonneg R)
            linarith
          have hCG_small : M.chordGeodConst * (T₀ + 2) ^ 3 / R ^ 2 < min δ_g (1 / 2) / 2 := by
            have hm_pos : 0 < min δ_g (1 / 2) := lt_min hδ_g_pos (by norm_num)
            have hR_sq : Real.sqrt (2 * M.chordGeodConst * (T₀ + 2) ^ 3 / min δ_g (1 / 2)) < R := by
              dsimp [R, R_need] at hR_big ⊢
              linarith [le_max_right (max ((b + T₀ + 2) / M.shortChordRadius) (2 * C_rec / min δ_g (1 / 2)))
                (max (Real.sqrt (2 * M.chordGeodConst * (T₀ + 2) ^ 3 / min δ_g (1 / 2))) 1),
                le_max_left (Real.sqrt (2 * M.chordGeodConst * (T₀ + 2) ^ 3 / min δ_g (1 / 2))) 1]
            have hsq_lt : 2 * M.chordGeodConst * (T₀ + 2) ^ 3 / min δ_g (1 / 2) < R ^ 2 := by
              have := Real.sq_sqrt (show 0 ≤ 2 * M.chordGeodConst * (T₀ + 2) ^ 3 / min δ_g (1 / 2) by
                have := M.chordGeodConst_pos; positivity)
              nlinarith [Real.sqrt_nonneg (2 * M.chordGeodConst * (T₀ + 2) ^ 3 / min δ_g (1 / 2))]
            rw [div_lt_div_iff₀ (sq_pos_of_pos hR_pos) two_pos]
            have := (div_lt_iff₀ hm_pos).mp hsq_lt
            nlinarith
          have htot_diff : |‖R • M.invExp z ((X N).1 i) - R • M.invExp z ((X N).1 j)‖ -
              R * ‖(X N).1 i - (X N).1 j‖| < δ_g := by
            have htri := abs_add_le
              (‖R • M.invExp z ((X N).1 i) - R • M.invExp z ((X N).1 j)‖ - R * (M.geodDist ((X N).1 i) ((X N).1 j)).toReal)
              (R * (M.geodDist ((X N).1 i) ((X N).1 j)).toReal - R * ‖(X N).1 i - (X N).1 j‖)
            rw [sub_add_sub_cancel] at htri
            rw [hgeod_eq] at h1_diff
            rw [abs_sub_comm] at h1_diff
            linarith [min_le_left δ_g (1 / 2)]
          have hg_close : |g ‖R • M.invExp z ((X N).1 i) - R • M.invExp z ((X N).1 j)‖ -
              g (R * ‖(X N).1 i - (X N).1 j‖)| < ε_g := by
            have h := hδ_g ‖R • M.invExp z ((X N).1 i) - R • M.invExp z ((X N).1 j)‖
              ⟨by linarith [norm_nonneg (R • M.invExp z ((X N).1 i) - R • M.invExp z ((X N).1 j))], by linarith⟩
              (R * ‖(X N).1 i - (X N).1 j‖)
              ⟨by linarith [mul_nonneg hR_pos.le (norm_nonneg ((X N).1 i - (X N).1 j))], by linarith⟩
              (by rwa [Real.dist_eq])
            rwa [Real.dist_eq] at h
          have hexp_ge1 : (1 : ℝ) ≤ Real.exp (Real.pi * (T₀ + 2) ^ 2) *
              Real.exp (-Real.pi * (R * ‖(X N).1 i - (X N).1 j‖) ^ 2) := by
            rw [← Real.exp_add]; apply Real.one_le_exp
            have hsq : (R * ‖(X N).1 i - (X N).1 j‖) ^ 2 ≤ (T₀ + 2) ^ 2 :=
              pow_le_pow_left₀ (by positivity) (by linarith) 2
            nlinarith [Real.pi_pos]
          have hraw_i : stereoInv (rawPt M (X N).1 N z i) = R • M.invExp z ((X N).1 i) := by
            simp [rawPt, hzi.1, hzi.2.1, stereoInv_stereo, R]
          have hraw_j : stereoInv (rawPt M (X N).1 N z j) = R • M.invExp z ((X N).1 j) := by
            simp [rawPt, hzj.1, hzj.2.1, stereoInv_stereo, R]
          have hχ_le1 : extCont χ (rawPt M (X N).1 N z j) ≤ 1 := by
            unfold extCont
            split_ifs
            · exact zero_le_one
            · exact radialBump_le_one _ _ _
          have hχ_nn : 0 ≤ extCont χ (rawPt M (X N).1 N z j) := by
            unfold extCont
            split_ifs
            · exact le_rfl
            · exact radialBump_nonneg _ _ _
          dsimp [G]
          rw [hraw_i, hraw_j, mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ hw_nn_i
          calc extCont χ (rawPt M (X N).1 N z j) * g ‖R • M.invExp z ((X N).1 i) - R • M.invExp z ((X N).1 j)‖
              ≤ 1 * g ‖R • M.invExp z ((X N).1 i) - R • M.invExp z ((X N).1 j)‖ :=
                mul_le_mul_of_nonneg_right hχ_le1 (hg_nn _)
            _ = g ‖R • M.invExp z ((X N).1 i) - R • M.invExp z ((X N).1 j)‖ := one_mul _
            _ ≤ g (R * ‖(X N).1 i - (X N).1 j‖) + ε_g := by linarith [(abs_lt.mp hg_close).2]
            _ ≤ g (R * ‖(X N).1 i - (X N).1 j‖) +
                  ε_g * Real.exp (Real.pi * (T₀ + 2) ^ 2) * Real.exp (-Real.pi * (R * ‖(X N).1 i - (X N).1 j‖) ^ 2) := by
                have := mul_le_mul_of_nonneg_left hexp_ge1 hε_g_pos.le; linarith
        · -- `g ‖u_i - u_j‖ = 0`!
          have hraw_i : stereoInv (rawPt M (X N).1 N z i) = R • M.invExp z ((X N).1 i) := by
            simp [rawPt, hzi.1, hzi.2.1, stereoInv_stereo, R]
          have hraw_j : stereoInv (rawPt M (X N).1 N z j) = R • M.invExp z ((X N).1 j) := by
            simp [rawPt, hzj.1, hzj.2.1, stereoInv_stereo, R]
          dsimp [G]; rw [hraw_i, hraw_j, hg_supp _ (not_lt.mp hdist), mul_zero]
          exact mul_nonneg hw_nn_i (add_nonneg (hg_nn _) (by positivity))
      · -- `extCont χ (rawPt z j) = 0`!
        have hχ0 : extCont χ (rawPt M (X N).1 N z j) = 0 := by
          dsimp only [rawPt]
          split_ifs with hc
          · rw [extCont_stereo]
            exact radialBump_eq_zero (by linarith) (not_lt.mp fun h => hzj ⟨hc.1, hc.2, h⟩)
          · exact extCont_northPole χ
        dsimp [G]; rw [hχ0, mul_zero, zero_mul]
        exact mul_nonneg hw_nn_i (add_nonneg (hg_nn _) (by positivity))
    · -- `extCont w (rawPt z i) = 0`!
      have hw0 : extCont w (rawPt M (X N).1 N z i) = 0 := by
        dsimp only [rawPt]
        split_ifs with hc
        · rw [extCont_stereo]
          exact hw_supp _ (not_lt.mp fun h => hzi ⟨hc.1, hc.2, h⟩)
        · exact extCont_northPole w
      dsimp [G]; rw [hw0, zero_mul, zero_mul, zero_mul]
  -- Step 3: Integrate `hpt1` + `hpt2` over `M.probMeasure`!
  obtain ⟨CG, hCG⟩ := (isCompact_univ : IsCompact (Set.univ : Set (SpherePt d × SpherePt d))).exists_bound_of_continuousOn
    hG_cont.continuousOn
  have hint_lhs : Integrable (fun z => ∑ k₁ ∈ Finset.range K, ∑ k₂ ∈ Finset.range K,
      if k₁ = k₂ then (0 : ℝ) else G (localCloud M (X N).1 z k₁) (localCloud M (X N).1 z k₂)) M.probMeasure := by
    refine (integrable_const ((K : ℝ) ^ 2 * max CG 0)).mono'
      (hcont_K.measurable.comp (measurable_localCloud M (X N))).aestronglyMeasurable
      (Eventually.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> [exact le_rfl; exact hG_nn _ _])]
    calc _ ≤ ∑ _k₁ ∈ Finset.range K, ∑ _k₂ ∈ Finset.range K, max CG 0 :=
          Finset.sum_le_sum fun k₁ _ => Finset.sum_le_sum fun k₂ _ => by
            split_ifs
            · exact le_max_right _ _
            · have h := hCG (localCloud M (X N).1 z k₁, localCloud M (X N).1 z k₂) (Set.mem_univ _)
              dsimp only [Function.uncurry] at h; rw [Real.norm_of_nonneg (hG_nn _ _)] at h
              exact h.trans (le_max_left _ _)
      _ = (K : ℝ) ^ 2 * max CG 0 := by simp [Finset.sum_const, sq, mul_assoc]
  obtain ⟨Cw, hCw⟩ := (isCompact_univ : IsCompact (Set.univ : Set (SpherePt d))).exists_bound_of_continuousOn
    hw_ext_cont.continuousOn
  have hint_wi : ∀ i : Fin N, Integrable (fun z => extCont w (rawPt M (X N).1 N z i)) M.probMeasure := fun i =>
    (integrable_const (max Cw 0)).mono' (hw_ext_cont.measurable.comp (measurable_rawPt M (X N) i)).aestronglyMeasurable
      (Eventually.of_forall fun z => (hCw _ (Set.mem_univ _)).trans (le_max_left _ _))
  let term : Fin N → Fin N → ℝ := fun i j =>
    if i = j then 0 else
      g (R * ‖(X N).1 i - (X N).1 j‖) +
        ε_g * Real.exp (Real.pi * (T₀ + 2) ^ 2) * Real.exp (-Real.pi * (R * ‖(X N).1 i - (X N).1 j‖) ^ 2)
  have hint_rhs : Integrable (fun z => ∑ i : Fin N, ∑ j : Fin N,
      extCont w (rawPt M (X N).1 N z i) * term i j) M.probMeasure :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hint_wi i).mul_const _
  have hint_mono : (∫ z, (∑ k₁ ∈ Finset.range K, ∑ k₂ ∈ Finset.range K,
        if k₁ = k₂ then (0 : ℝ) else G (localCloud M (X N).1 z k₁) (localCloud M (X N).1 z k₂)) ∂M.probMeasure) ≤
      ∑ i : Fin N, (∫ z, extCont w (rawPt M (X N).1 N z i) ∂M.probMeasure) * ∑ j : Fin N, term i j := by
    calc _ ≤ ∫ z, (∑ i : Fin N, ∑ j : Fin N, extCont w (rawPt M (X N).1 N z i) * term i j) ∂M.probMeasure := by
          refine integral_mono_ae hint_lhs hint_rhs ?_
          filter_upwards [ae_iff.mpr (probMeasure_compl_zero M)] with z hz
          refine (hpt1 z).trans (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_)
          by_cases hij : i = j
          · simp [term, hij]
          · simp only [term, hij, ↓reduceIte]; exact hpt2 z hz i j hij
      _ = ∑ i : Fin N, ∑ j : Fin N, (∫ z, extCont w (rawPt M (X N).1 N z i) ∂M.probMeasure) * term i j := by
          rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hint_wi i).mul_const _]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [integral_finsetSum _ fun j _ => (hint_wi i).mul_const _]
          refine Finset.sum_congr rfl fun j _ => integral_mul_const _ _
      _ = _ := Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
  -- Step 4: Bound each `∫ z, extCont w (rawPt z i) ∂M.probMeasure ≤ (I_w + ε_w) / N` via `hrad_N`!
  have hwi_bd : ∀ i : Fin N, (∫ z, extCont w (rawPt M (X N).1 N z i) ∂M.probMeasure) ≤ (I_w + ε_w) / (N : ℝ) := by
    intro i
    rw [integral_probMeasure]
    have hset_meas : MeasurableSet { z ∈ M.carrier | M.geodDist z ((X N).1 i) ≠ ⊤ ∧
        (M.geodDist z ((X N).1 i)).toReal < M.injRadius } :=
      M.isCompact.isClosed.measurableSet.inter
        ((measurableSet_eq_fun (M.geodDist_measurable ((X N).1 i) ((X N).2.1 i)) measurable_const).compl.inter
          (measurableSet_lt (M.geodDist_measurable ((X N).1 i) ((X N).2.1 i)).ennreal_toReal measurable_const))
    have hvol_eq : (∫ z, extCont w (rawPt M (X N).1 N z i) ∂M.volMeasure) =
        ∫ z in { z ∈ M.carrier | M.geodDist z ((X N).1 i) ≠ ⊤ ∧ (M.geodDist z ((X N).1 i)).toReal < M.injRadius },
          w (R • M.invExp z ((X N).1 i)) ∂M.volMeasure := by
      rw [← integral_indicator hset_meas]
      refine integral_congr_ae ?_
      filter_upwards [ae_iff.mpr M.vol_compl_zero] with z hz
      by_cases hc : M.geodDist z ((X N).1 i) ≠ ⊤ ∧ (M.geodDist z ((X N).1 i)).toReal < M.injRadius
      · have hmem : z ∈ { z ∈ M.carrier | M.geodDist z ((X N).1 i) ≠ ⊤ ∧ (M.geodDist z ((X N).1 i)).toReal < M.injRadius } :=
          ⟨hz, hc.1, hc.2⟩
        rw [Set.indicator_of_mem hmem]
        simp [rawPt, hc, extCont_stereo, R]
      · rw [Set.indicator_of_notMem (fun h => hc ⟨h.2.1, h.2.2⟩)]
        simp [rawPt, hc, extCont_northPole]
    rw [hvol_eq]
    have hbdd : BddAbove { e : ℝ | ∃ x ∈ M.carrier,
        e = |((N : ℝ) / M.vol) *
              (∫ z in { z ∈ M.carrier | M.geodDist z x ≠ ⊤ ∧ (M.geodDist z x).toReal < M.injRadius },
                w (microScale M.vol d N • M.invExp z x) ∂M.volMeasure) - I_w| } := by
      refine ⟨(N : ℝ) * max Cw 0 + |I_w|, ?_⟩
      rintro e ⟨x, hx, rfl⟩
      have h1 : |∫ z in { z ∈ M.carrier | M.geodDist z x ≠ ⊤ ∧ (M.geodDist z x).toReal < M.injRadius },
          w (microScale M.vol d N • M.invExp z x) ∂M.volMeasure| ≤ M.vol * max Cw 0 := by
        calc _ ≤ ∫ z in { z ∈ M.carrier | M.geodDist z x ≠ ⊤ ∧ (M.geodDist z x).toReal < M.injRadius },
              ‖w (microScale M.vol d N • M.invExp z x)‖ ∂M.volMeasure := norm_integral_le_integral_norm _
          _ ≤ ∫ _z in { z ∈ M.carrier | M.geodDist z x ≠ ⊤ ∧ (M.geodDist z x).toReal < M.injRadius },
              max Cw 0 ∂M.volMeasure := by
            refine setIntegral_mono_on ?_ (integrable_const _).integrableOn ?_ fun z _ => ?_
            · refine (integrable_const (max Cw 0)).mono' ?_ (Eventually.of_forall fun z => ?_)
              · exact (hw_cont.norm.measurable.comp ((continuous_const_smul _).measurable.comp
                  (M.invExp_measurable x hx))).aestronglyMeasurable
              · rw [Real.norm_of_nonneg (norm_nonneg _)]
                have h := hCw (stereo (microScale M.vol d N • M.invExp z x)) (Set.mem_univ _)
                rw [extCont_stereo] at h; exact h.trans (le_max_left _ _)
            · exact M.isCompact.isClosed.measurableSet.inter
                ((measurableSet_eq_fun (M.geodDist_measurable x hx) measurable_const).compl.inter
                  (measurableSet_lt (M.geodDist_measurable x hx).ennreal_toReal measurable_const))
            · have h := hCw (stereo (microScale M.vol d N • M.invExp z x)) (Set.mem_univ _)
              rw [extCont_stereo] at h; exact h.trans (le_max_left _ _)
          _ ≤ ∫ _z, max Cw 0 ∂M.volMeasure := by
            rw [setIntegral_const, integral_const, smul_eq_mul, smul_eq_mul]
            exact mul_le_mul_of_nonneg_right (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Set.subset_univ _)))
              (le_max_right _ _)
          _ = M.vol * max Cw 0 := by rw [integral_const_volMeasure]
      calc _ ≤ |((N : ℝ) / M.vol) * (∫ z in { z ∈ M.carrier | M.geodDist z x ≠ ⊤ ∧ (M.geodDist z x).toReal < M.injRadius },
              w (microScale M.vol d N • M.invExp z x) ∂M.volMeasure)| + |I_w| := abs_sub _ _
        _ = ((N : ℝ) / M.vol) * |∫ z in { z ∈ M.carrier | M.geodDist z x ≠ ⊤ ∧ (M.geodDist z x).toReal < M.injRadius },
              w (microScale M.vol d N • M.invExp z x) ∂M.volMeasure| + |I_w| := by
            rw [abs_mul, abs_of_pos (div_pos hN_pos M.vol_pos)]
        _ ≤ ((N : ℝ) / M.vol) * (M.vol * max Cw 0) + |I_w| :=
            add_le_add (mul_le_mul_of_nonneg_left h1 (div_nonneg hN_pos.le M.vol_pos.le)) le_rfl
        _ = (N : ℝ) * max Cw 0 + |I_w| := by field_simp [M.vol_pos.ne']
    have hle := (le_csSup hbdd ⟨(X N).1 i, (X N).2.1 i, rfl⟩).trans hrad_N.le
    have hdiff : ((N : ℝ) / M.vol) *
        (∫ z in { z ∈ M.carrier | M.geodDist z ((X N).1 i) ≠ ⊤ ∧ (M.geodDist z ((X N).1 i)).toReal < M.injRadius },
          w (R • M.invExp z ((X N).1 i)) ∂M.volMeasure) ≤ I_w + ε_w := by
      linarith [(abs_le.mp hle).2]
    have hmul := mul_le_mul_of_nonneg_left hdiff (one_div_nonneg.mpr hN_pos.le)
    have hlhs : (1 / (N : ℝ)) * (((N : ℝ) / M.vol) *
        (∫ z in { z ∈ M.carrier | M.geodDist z ((X N).1 i) ≠ ⊤ ∧ (M.geodDist z ((X N).1 i)).toReal < M.injRadius },
          w (R • M.invExp z ((X N).1 i)) ∂M.volMeasure)) =
        M.vol⁻¹ * ∫ z in { z ∈ M.carrier | M.geodDist z ((X N).1 i) ≠ ⊤ ∧ (M.geodDist z ((X N).1 i)).toReal < M.injRadius },
          w (R • M.invExp z ((X N).1 i)) ∂M.volMeasure := by
      field_simp [hN_pos.ne', M.vol_pos.ne']
    linarith [show (1 / (N : ℝ)) * (I_w + ε_w) = (I_w + ε_w) / (N : ℝ) by ring]
  -- Step 5: Assemble the final bound `≤ I_w * S_Λ + η`!
  have hterm_nn : ∀ i j : Fin N, 0 ≤ term i j := fun i j => by
    dsimp [term]
    split_ifs
    · exact le_rfl
    · exact add_nonneg (hg_nn _) (by positivity)
  have hsum_term : (1 / (N : ℝ)) * ∑ i : Fin N, ∑ j : Fin N, term i j ≤
      (S_Λ + η / (4 * (I_w + 1))) + ε_g * M_pair := by
    have hsplit : (1 / (N : ℝ)) * ∑ i : Fin N, ∑ j : Fin N, term i j ≤
        (1 / (N : ℝ)) * (∑ i : Fin N, ∑ j : Fin N, if i = j then (0 : ℝ) else g (R * ‖(X N).1 i - (X N).1 j‖)) +
        ε_g * Real.exp (Real.pi * (T₀ + 2) ^ 2) * gaussH M.vol d (X N).1 1 := by
      have h1 : (∑ i : Fin N, ∑ j : Fin N, term i j) ≤
          (∑ i : Fin N, ∑ j : Fin N, if i = j then (0 : ℝ) else g (R * ‖(X N).1 i - (X N).1 j‖)) +
          ∑ i : Fin N, ∑ j : Fin N, ε_g * Real.exp (Real.pi * (T₀ + 2) ^ 2) *
            Real.exp (-Real.pi * (R * ‖(X N).1 i - (X N).1 j‖) ^ 2) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun i _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun j _ => ?_
        dsimp [term]; split_ifs
        · rw [zero_add]; positivity
        · exact le_rfl
      have hmul := mul_le_mul_of_nonneg_left h1 (one_div_nonneg.mpr hN_pos.le)
      have hgauss : (1 / (N : ℝ)) * ∑ i : Fin N, ∑ j : Fin N,
          ε_g * Real.exp (Real.pi * (T₀ + 2) ^ 2) * Real.exp (-Real.pi * (R * ‖(X N).1 i - (X N).1 j‖) ^ 2) =
          ε_g * Real.exp (Real.pi * (T₀ + 2) ^ 2) * gaussH M.vol d (X N).1 1 := by
        simp_rw [← Finset.mul_sum]; unfold gaussH; simp only [mul_one, R]; ring
      linarith
    have h2 : ε_g * Real.exp (Real.pi * (T₀ + 2) ^ 2) * gaussH M.vol d (X N).1 1 ≤ ε_g * M_pair := by
      dsimp [M_pair]
      have h := mul_le_mul_of_nonneg_left hH_bd (show 0 ≤ ε_g * Real.exp (Real.pi * (T₀ + 2) ^ 2) by positivity)
      linarith
    linarith
  refine hint_mono.trans ?_
  calc ∑ i : Fin N, (∫ z, extCont w (rawPt M (X N).1 N z i) ∂M.probMeasure) * ∑ j : Fin N, term i j
      ≤ ∑ i : Fin N, ((I_w + ε_w) / (N : ℝ)) * ∑ j : Fin N, term i j :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hwi_bd i) (Finset.sum_nonneg fun j _ => hterm_nn i j)
    _ = (I_w + ε_w) * ((1 / (N : ℝ)) * ∑ i : Fin N, ∑ j : Fin N, term i j) := by
        rw [← Finset.mul_sum]; ring
    _ ≤ (I_w + ε_w) * ((S_Λ + η / (4 * (I_w + 1))) + ε_g * M_pair) :=
        mul_le_mul_of_nonneg_left hsum_term (by positivity)
    _ ≤ I_w * S_Λ + η := by
        have hε_w_le1 : ε_w ≤ 1 := min_le_left _ _
        have hε_w_le2 : ε_w ≤ η / (4 * (S_Λ + 1)) := min_le_right _ _
        have h1 : (I_w + ε_w) * (η / (4 * (I_w + 1))) ≤ η / 4 := by
          have hle : I_w + ε_w ≤ I_w + 1 := by linarith
          calc _ ≤ (I_w + 1) * (η / (4 * (I_w + 1))) := mul_le_mul_of_nonneg_right hle (by positivity)
            _ = η / 4 := by field_simp [(by linarith : I_w + 1 ≠ 0)]
        have h2 : (I_w + ε_w) * (ε_g * M_pair) ≤ η / 4 := by
          have hle : I_w + ε_w ≤ I_w + 1 := by linarith
          have heq : (I_w + 1) * (ε_g * M_pair) = η / 4 := by
            dsimp [ε_g]; field_simp [(by linarith : I_w + 1 ≠ 0), hM_pair_pos.ne']
          calc _ ≤ (I_w + 1) * (ε_g * M_pair) := mul_le_mul_of_nonneg_right hle (by positivity)
            _ = η / 4 := heq
        have h3 : ε_w * S_Λ ≤ η / 4 := by
          calc ε_w * S_Λ ≤ (η / (4 * (S_Λ + 1))) * (S_Λ + 1) :=
                mul_le_mul hε_w_le2 (by linarith) hS_Λ_nn (by positivity)
            _ = η / 4 := by field_simp [(by linarith : S_Λ + 1 ≠ 0)]
        nlinarith

end SphericalCrystallization
