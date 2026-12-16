-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SphericalCrystallization.Theorems.T02_MellinEpstein

@[expose] public section

namespace SphericalCrystallization

open scoped BigOperators Topology ENNReal Matrix Classical
open MeasureTheory Filter

/-! ### Part 1: Basic Helpers & Proposition 3.1 (Universal Gaussian Periodization Lower Bound) -/

/-- Any magic lattice has dimension `d ∈ {2, 8, 24}`, hence `2 ≤ d`. -/
lemma two_le_of_isMagicLattice {d : ℕ} {Λ : UnitLattice d} (hmag : IsMagicLattice d Λ) :
    2 ≤ d := by
  match d with
  | 2 => omega
  | 8 => omega
  | 24 => omega
  | 0 | 1 | 3 | 4 | 5 | 6 | 7 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20
  | 21 | 22 | 23 | _ + 25 =>
    simp [IsMagicLattice] at hmag

/-- `Config M.carrier N` is nonempty for every `N : ℕ` on a `HomogeneousManifold d m` (`1 ≤ d`). -/
lemma config_nonempty {d m : ℕ} (M : HomogeneousManifold d m) (hd : 1 ≤ d) (N : ℕ) :
    Nonempty (Config M.carrier N) := by
  let atl := M.atlas (1 / 4) (by norm_num) (by norm_num)
  let k0 : Fin atl.numCharts := ⟨0, atl.numCharts_pos⟩
  let r0 : Fin d := ⟨0, by omega⟩
  let a0 : ℝ := atl.halfSide k0
  have ha0 : 0 < a0 := atl.halfSide_pos k0
  let w : Fin N → Euc d := fun i =>
    (EuclideanSpace.equiv (Fin d) ℝ).symm fun r =>
      if r = r0 then ((i.1 : ℝ) / ((N : ℝ) + 1)) * a0 else 0
  have hw_apply : ∀ i r, w i r = if r = r0 then ((i.1 : ℝ) / ((N : ℝ) + 1)) * a0 else 0 :=
    fun _ _ => rfl
  have hw_box : ∀ i : Fin N, ∀ r : Fin d, |w i r| ≤ 2 * a0 := by
    intro i r
    rw [hw_apply]
    by_cases hr : r = r0
    · simp only [hr, ↓reduceIte]
      have hfrac_nn : 0 ≤ (i.1 : ℝ) / ((N : ℝ) + 1) := by positivity
      have hfrac_le : (i.1 : ℝ) / ((N : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]
        have hi : (i.1 : ℝ) < (N : ℝ) := Nat.cast_lt.mpr i.2
        linarith
      rw [abs_of_nonneg (mul_nonneg hfrac_nn ha0.le)]
      nlinarith
    · simp [hr, ha0.le]
  have hw_inj : Function.Injective w := by
    intro i j hij
    have h0 : w i r0 = w j r0 := congrFun (congrArg WithLp.ofLp hij) r0
    rw [hw_apply, hw_apply] at h0
    simp only [↓reduceIte] at h0
    have hmul := mul_right_cancel₀ ha0.ne' h0
    have hdiv := mul_right_cancel₀ (inv_ne_zero (by positivity : ((N : ℝ) + 1) ≠ 0))
      (by simpa only [div_eq_mul_inv] using hmul)
    exact Fin.ext (Nat.cast_injective hdiv)
  refine ⟨⟨fun i => atl.chart k0 (w i), fun i => atl.chart_maps_to k0 (w i) (hw_box i), ?_⟩⟩
  intro i j hij
  exact hw_inj (atl.chart_injOn k0 (hw_box i) (hw_box j) hij)

/-- Connectedness boundary lemma on `[0, 1]`: if `0 ∈ S` and `1 ∉ S`, then there is
`s ∈ [0, 1]` lying in `closure (S ∩ [0, 1]) ∩ closure (([0, 1]) \ S)`. -/
lemma exists_mem_closure_inter_closure_diff_Icc {S : Set ℝ} (h0 : (0 : ℝ) ∈ S) (h1 : (1 : ℝ) ∉ S) :
    ∃ s ∈ Set.Icc (0 : ℝ) 1,
      s ∈ closure (S ∩ Set.Icc (0 : ℝ) 1) ∧ s ∈ closure (Set.Icc (0 : ℝ) 1 \ S) := by
  let A : Set ℝ := S ∩ Set.Icc (0 : ℝ) 1
  have hA_ne : A.Nonempty := ⟨0, h0, le_rfl, zero_le_one⟩
  have hA_bdd : BddAbove A := ⟨1, fun _ hx => hx.2.2⟩
  let s : ℝ := sSup A
  have hs0 : 0 ≤ s := le_csSup hA_bdd ⟨h0, le_rfl, zero_le_one⟩
  have hs1 : s ≤ 1 := csSup_le hA_ne fun _ hx => hx.2.2
  refine ⟨s, ⟨hs0, hs1⟩, csSup_mem_closure hA_ne hA_bdd, ?_⟩
  rw [Metric.mem_closure_iff]
  intro ε hε
  by_cases hs_lt1 : s < 1
  · let t : ℝ := min 1 (s + ε / 2)
    have ht_gt : s < t := lt_min hs_lt1 (by linarith)
    have ht_mem : t ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, min_le_left _ _⟩
    have ht_notS : t ∉ S := fun htS => not_le_of_gt ht_gt (le_csSup hA_bdd ⟨htS, ht_mem⟩)
    refine ⟨t, ⟨ht_mem, ht_notS⟩, ?_⟩
    rw [Real.dist_eq, abs_of_nonpos (by linarith)]
    have : t ≤ s + ε / 2 := min_le_right _ _
    linarith
  · have hs_eq1 : s = 1 := le_antisymm hs1 (not_lt.mp hs_lt1)
    exact ⟨1, ⟨⟨zero_le_one, le_rfl⟩, h1⟩, by rw [hs_eq1, dist_self]; exact hε⟩

/-- Volume of a half-open Euclidean cube `z • h + [0, h)^d` in `Euc d` equals `ENNReal.ofReal (h^d)`. -/
lemma volume_euc_grid_cube {d : ℕ} {h : ℝ} (hh : 0 < h) (z : Fin d → ℤ) :
    volume { w : Euc d | ∀ r : Fin d, (z r : ℝ) * h ≤ w r ∧ w r < ((z r : ℝ) + 1) * h } =
      ENNReal.ofReal (h ^ d) := by
  let S : Set (Euc d) :=
    { w : Euc d | ∀ r : Fin d, (z r : ℝ) * h ≤ w r ∧ w r < ((z r : ℝ) + 1) * h }
  have hS_meas : MeasurableSet S := by
    have hpre : S = (EuclideanSpace.equiv (Fin d) ℝ) ⁻¹'
        Set.univ.pi (fun r : Fin d => Set.Ico ((z r : ℝ) * h) (((z r : ℝ) + 1) * h)) := by
      ext w; simp [S, Set.mem_pi]
    rw [hpre]
    exact (MeasurableSet.univ_pi fun _ => measurableSet_Ico).preimage
      (EuclideanSpace.equiv (Fin d) ℝ).continuous.measurable
  rw [← (PiLp.volume_preserving_toLp (Fin d)).measure_preimage hS_meas.nullMeasurableSet]
  have hpre : WithLp.toLp 2 ⁻¹' S =
      Set.univ.pi (fun r : Fin d => Set.Ico ((z r : ℝ) * h) (((z r : ℝ) + 1) * h)) := by
    ext x; simp [S, Set.mem_pi]
  rw [hpre, Real.volume_pi_Ico]
  simp only [show ∀ r : Fin d, ((z r : ℝ) + 1) * h - (z r : ℝ) * h = h by intro _; ring,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [ENNReal.ofReal_pow hh.le]

/-- Tail bound for the `d`-dimensional integer Gaussian sum:
for `a ≥ 1`, `∑'_{q : Fin d → ℤ, q ≠ 0} exp(-a * ∑ r, (q r)^2) ≤ (1 + 4 * exp(-a))^d - 1`. -/
lemma tsum_int_gaussian_tail_le {d : ℕ} {a : ℝ} (ha : 1 ≤ a) :
    (∑' q : Fin d → ℤ, if q = 0 then (0 : ℝ) else Real.exp (-a * ∑ r : Fin d, (q r : ℝ) ^ 2)) ≤
      (1 + 4 * Real.exp (-a)) ^ d - 1 := by
  have ha0 : 0 < a := lt_of_lt_of_le zero_lt_one ha
  have h1d_sum : Summable (fun k : ℤ => Real.exp (-a * (k : ℝ) ^ 2)) :=
    summable_int_exp_neg_mul_sq ha0
  have h1d_le : (∑' k : ℤ, Real.exp (-a * (k : ℝ) ^ 2)) ≤ 1 + 4 * Real.exp (-a) := by
    have hsplit : (∑' k : ℤ, Real.exp (-a * (k : ℝ) ^ 2)) =
        1 + 2 * ∑' n : ℕ, Real.exp (-a * ((n : ℝ) + 1) ^ 2) := by
      have h1 := tsum_of_add_one_of_neg_add_one
        (f := fun k : ℤ => Real.exp (-a * (k : ℝ) ^ 2))
        (h1d_sum.comp_injective fun _ _ h => by omega)
        (h1d_sum.comp_injective fun _ _ h => by omega)
      have h0_val : Real.exp (-a * ((0 : ℤ) : ℝ) ^ 2) = 1 := by simp
      have hneg_eq : ∀ n : ℕ, Real.exp (-a * ((-((n : ℤ) + 1) : ℤ) : ℝ) ^ 2) =
          Real.exp (-a * ((n : ℝ) + 1) ^ 2) := fun n => by congr 1; push_cast; ring
      have hpos_eq : ∀ n : ℕ, Real.exp (-a * (((n : ℤ) + 1 : ℤ) : ℝ) ^ 2) =
          Real.exp (-a * ((n : ℝ) + 1) ^ 2) := fun n => by congr 1; push_cast; ring
      rw [h1, h0_val]
      simp_rw [hpos_eq, hneg_eq]
      ring
    rw [hsplit]
    have hgeom_sum : Summable (fun n : ℕ => Real.exp (-a) * (Real.exp (-a)) ^ n) :=
      (summable_geometric_of_lt_one (Real.exp_nonneg _)
        (Real.exp_lt_one_iff.mpr (by linarith))).mul_left _
    have hnat_succ : Summable (fun n : ℕ => Real.exp (-a * ((n : ℝ) + 1) ^ 2)) := by
      refine Summable.of_nonneg_of_le (fun _ => Real.exp_nonneg _) (fun n => ?_) hgeom_sum
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have hsq : (n : ℝ) + 1 ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith
      nlinarith
    have hle_geom : (∑' n : ℕ, Real.exp (-a * ((n : ℝ) + 1) ^ 2)) ≤
        ∑' n : ℕ, Real.exp (-a) * (Real.exp (-a)) ^ n :=
      hnat_succ.tsum_le_tsum (fun n => by
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        have hsq : (n : ℝ) + 1 ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith
        nlinarith) hgeom_sum
    rw [tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_nonneg _)
      (Real.exp_lt_one_iff.mpr (by linarith))] at hle_geom
    have hexp_le_half : Real.exp (-a) ≤ 1 / 2 := by
      have h1 : Real.exp (-a) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
      have h2 : (2 : ℝ) ≤ Real.exp 1 := by
        have := Real.add_one_le_exp (1 : ℝ); linarith
      have h3 : Real.exp (-1) ≤ 1 / 2 := by
        rw [Real.exp_neg, inv_eq_one_div]
        exact one_div_le_one_div_of_le (by norm_num) h2
      exact le_trans h1 h3
    have hdiv_le : Real.exp (-a) * (1 - Real.exp (-a))⁻¹ ≤ 2 * Real.exp (-a) := by
      have hpos : 0 < 1 - Real.exp (-a) := by linarith
      have hinv : (1 - Real.exp (-a))⁻¹ ≤ 2 := by
        rw [inv_le_comm₀ hpos (by norm_num)]; linarith
      have := mul_le_mul_of_nonneg_left hinv (Real.exp_nonneg (-a))
      linarith
    linarith
  have hprod_eq : ∀ n : ℕ,
      (∑' q : Fin n → ℤ, Real.exp (-a * ∑ r : Fin n, (q r : ℝ) ^ 2)) =
        (∑' k : ℤ, Real.exp (-a * (k : ℝ) ^ 2)) ^ n := by
    intro n
    induction n with
    | zero =>
      simp only [pow_zero]
      rw [tsum_eq_single (0 : Fin 0 → ℤ) (fun b hb => absurd (Subsingleton.elim b 0) hb)]
      simp
    | succ n ih =>
      rw [pow_succ', ← ih]
      rw [← (finSuccEquiv (α := ℤ) n).symm.tsum_eq]
      have hrew : ∀ p : ℤ × (Fin n → ℤ),
          Real.exp (-a * ∑ r : Fin (n + 1), (((finSuccEquiv (α := ℤ) n).symm p r : ℤ) : ℝ) ^ 2) =
            Real.exp (-a * (p.1 : ℝ) ^ 2) * Real.exp (-a * ∑ r : Fin n, (p.2 r : ℝ) ^ 2) := by
        intro ⟨k, q⟩
        rw [← Real.exp_add, Fin.sum_univ_succ]
        congr 1; simp [finSuccEquiv]; ring
      simp_rw [hrew]
      rw [h1d_sum.tsum_mul_tsum (summable_pi_int_exp_neg_mul_sum_sq n ha0)
        (h1d_sum.mul_of_nonneg (summable_pi_int_exp_neg_mul_sum_sq n ha0)
          (fun _ => Real.exp_nonneg _) (fun _ => Real.exp_nonneg _))]
  have hfull_sum : Summable (fun q : Fin d → ℤ => Real.exp (-a * ∑ r : Fin d, (q r : ℝ) ^ 2)) :=
    summable_pi_int_exp_neg_mul_sum_sq d ha0
  have hoff_sum : Summable (fun q : Fin d → ℤ =>
      if q = 0 then (0 : ℝ) else Real.exp (-a * ∑ r : Fin d, (q r : ℝ) ^ 2)) :=
    Summable.of_nonneg_of_le (fun q => by split_ifs <;> [exact le_rfl; exact Real.exp_nonneg _])
      (fun q => by split_ifs <;> [exact Real.exp_nonneg _; exact le_rfl]) hfull_sum
  have hsplit_d :
      (∑' q : Fin d → ℤ, Real.exp (-a * ∑ r : Fin d, (q r : ℝ) ^ 2)) =
        1 + ∑' q : Fin d → ℤ, if q = 0 then (0 : ℝ) else Real.exp (-a * ∑ r : Fin d, (q r : ℝ) ^ 2) := by
    have h1 := Summable.tsum_add
      (summable_of_ne_finset_zero
        (f := fun q : Fin d → ℤ => if q = 0 then Real.exp (-a * ∑ r : Fin d, (q r : ℝ) ^ 2) else 0)
        (s := {0}) (fun q hq => by rw [Finset.mem_singleton] at hq; simp only [hq, ↓reduceIte]))
      hoff_sum
    have h0 : (∑' q : Fin d → ℤ, if q = 0 then Real.exp (-a * ∑ r : Fin d, (q r : ℝ) ^ 2) else 0) = 1 := by
      rw [tsum_ite_eq]; simp
    rw [← h0, ← h1]
    congr 1; ext q; by_cases hq : q = 0 <;> simp [hq]
  have hpow_le : (∑' k : ℤ, Real.exp (-a * (k : ℝ) ^ 2)) ^ d ≤ (1 + 4 * Real.exp (-a)) ^ d :=
    pow_le_pow_left₀ (tsum_nonneg fun _ => Real.exp_nonneg _) h1d_le d
  linarith [hprod_eq d, hsplit_d]

/-- Half-open grid cube of side `s` anchored at `z : Fin d → ℤ`. -/
def gridCube {d : ℕ} (s : ℝ) (z : Fin d → ℤ) : Set (Euc d) :=
  { w : Euc d | ∀ r : Fin d, (z r : ℝ) * s ≤ w r ∧ w r < ((z r : ℝ) + 1) * s }

/-- Volume bounds (eq. 3.4) for the retained grid cubes covering a `BiLipschitzAtlas`. -/
lemma retained_cubes_volume_bounds {d m N : ℕ} (M : HomogeneousManifold d m)
    (hd : 0 < d) (hN : 0 < N) {ε : ℝ} (hε0 : 0 < ε)
    (atl : BiLipschitzAtlas d m M.carrier M.volMeasure ε)
    {h : ℝ} (hh_pos : 0 < h)
    (hhr_lt : ∀ k : Fin atl.numCharts, h / microScale M.vol d N < atl.halfSide k) :
    let R : ℝ := microScale M.vol d N
    let s : ℝ := h / R
    let C_seam : ℝ := (atl.numCharts : ℝ) * atl.seamConst * (1 + ε) * Real.sqrt (d : ℝ) / M.vol
    ∃ cQ : Finset (Fin atl.numCharts × (Fin d → ℤ)),
      (∀ k z, (∃ w ∈ gridCube s z, (∀ r : Fin d, |w r| ≤ atl.halfSide k) ∧
          atl.chart k w ∈ atl.piece k) ↔ (k, z) ∈ cQ) ∧
      0 < cQ.card ∧
      (N : ℝ) ≤ (cQ.card : ℝ) * h ^ d ∧
      (cQ.card : ℝ) * h ^ d ≤ (N : ℝ) + C_seam * ((N : ℝ) * (h / R)) := by
  intro R s C_seam
  have hN_real_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hR_pos : 0 < R := microScale_pos M.vol_pos hN
  have hs_pos : 0 < s := div_pos hh_pos hR_pos
  let K : ℕ := atl.numCharts
  have hK_pos : 0 < K := atl.numCharts_pos
  have hfin_ne : (Finset.univ : Finset (Fin K)).Nonempty := ⟨⟨0, hK_pos⟩, Finset.mem_univ _⟩
  let a_max : ℝ := (Finset.univ.image atl.halfSide).max' (hfin_ne.image _)
  have ha_le_max : ∀ k : Fin K, atl.halfSide k ≤ a_max := fun k =>
    Finset.le_max' _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))
  let isRetained : Fin K → (Fin d → ℤ) → Prop := fun k z =>
    ∃ w ∈ gridCube s z, (∀ r : Fin d, |w r| ≤ atl.halfSide k) ∧ atl.chart k w ∈ atl.piece k
  let Bz : ℤ := ⌈a_max / s⌉ + 2
  let zBox : Finset (Fin d → ℤ) := Fintype.piFinset fun _ : Fin d => Finset.Icc (-Bz) Bz
  let cQ : Finset (Fin K × (Fin d → ℤ)) :=
    (Finset.univ ×ˢ zBox).filter fun p => isRetained p.1 p.2
  have hiff : ∀ k z, isRetained k z ↔ (k, z) ∈ cQ := by
    intro k z
    constructor
    · intro hret
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ k, ?_⟩, hret⟩
      rw [Fintype.mem_piFinset]
      intro r
      obtain ⟨w, hw_c, hw_box, _⟩ := hret
      have hwr_le : |w r| ≤ a_max := le_trans (hw_box r) (ha_le_max k)
      have h1 : (z r : ℝ) ≤ a_max / s := by
        rw [le_div_iff₀ hs_pos]; linarith [(hw_c r).1, (abs_le.mp hwr_le).2]
      have h2 : -(a_max / s) - 1 ≤ (z r : ℝ) := by
        have h2a : -a_max ≤ ((z r : ℝ) + 1) * s := by linarith [(hw_c r).2, (abs_le.mp hwr_le).1]
        have h2b : -(a_max / s) ≤ (z r : ℝ) + 1 := by rw [← neg_div, div_le_iff₀ hs_pos]; linarith
        linarith
      have hceil : a_max / s ≤ (⌈a_max / s⌉ : ℝ) := Int.le_ceil _
      rw [Finset.mem_Icc]
      constructor
      · have : ((-Bz : ℤ) : ℝ) ≤ (z r : ℝ) := by dsimp only [Bz]; push_cast; linarith
        exact_mod_cast this
      · have : (z r : ℝ) ≤ (Bz : ℝ) := by dsimp only [Bz]; push_cast; linarith
        exact_mod_cast this
    · intro hmem; exact (Finset.mem_filter.mp hmem).2
  have hcube_sub_2a : ∀ k z, (k, z) ∈ cQ →
      gridCube s z ⊆ { w : Euc d | ∀ r : Fin d, |w r| ≤ 2 * atl.halfSide k } := by
    intro k z hkz w hw r
    obtain ⟨w0, hw0_c, hw0_box, _⟩ := (hiff k z).mpr hkz
    have hdiff : |w r - w0 r| ≤ s := by
      rw [abs_le]; constructor <;> linarith [(hw r).1, (hw r).2, (hw0_c r).1, (hw0_c r).2]
    have htri : |w r| ≤ |w r - w0 r| + |w0 r| := by
      have := abs_add_le (w r - w0 r) (w0 r); simpa using this
    linarith [hw0_box r, hhr_lt k]
  have hcube_vol : ∀ z : Fin d → ℤ, volume (gridCube s z) = ENNReal.ofReal (s ^ d) := fun z =>
    volume_euc_grid_cube hs_pos z
  have hcube_meas : ∀ z : Fin d → ℤ, MeasurableSet (gridCube s z) := by
    intro z
    have hpre : gridCube s z = (EuclideanSpace.equiv (Fin d) ℝ) ⁻¹'
        Set.univ.pi (fun r : Fin d => Set.Ico ((z r : ℝ) * s) (((z r : ℝ) + 1) * s)) := by
      ext w; simp [gridCube, Set.mem_pi]
    rw [hpre]
    exact (MeasurableSet.univ_pi fun _ => measurableSet_Ico).preimage
      (EuclideanSpace.equiv (Fin d) ℝ).continuous.measurable
  have hcube_disj : Pairwise (fun z₁ z₂ : Fin d → ℤ => Disjoint (gridCube s z₁) (gridCube s z₂)) := by
    intro z₁ z₂ hne
    rw [Set.disjoint_left]
    intro w hw1 hw2
    have hdiff : ∃ r : Fin d, z₁ r ≠ z₂ r := by
      by_contra hall; push Not at hall; exact hne (funext hall)
    obtain ⟨r, hr⟩ := hdiff
    rcases lt_or_gt_of_ne hr with hlt | hgt
    · have hle : (z₁ r : ℝ) + 1 ≤ (z₂ r : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hlt
      have := mul_le_mul_of_nonneg_right hle hs_pos.le
      linarith [(hw1 r).2, (hw2 r).1]
    · have hle : (z₂ r : ℝ) + 1 ≤ (z₁ r : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hgt
      have := mul_le_mul_of_nonneg_right hle hs_pos.le
      linarith [(hw2 r).2, (hw1 r).1]
  have hRd : R ^ d = (N : ℝ) / M.vol := by
    simpa only [Real.rpow_natCast] using microScale_rpow_d M.vol_pos hd hN
  -- Lower bound: N ≤ cQ.card * h^d
  have hMc_lo : (N : ℝ) ≤ (cQ.card : ℝ) * h ^ d := by
    have hcover : M.carrier ⊆ ⋃ p ∈ cQ, atl.chart p.1 '' gridCube s p.2 := by
      intro x hx
      rw [← atl.piece_cover, Set.mem_iUnion] at hx
      obtain ⟨k, hxk⟩ := hx
      obtain ⟨w, hw_box, hwx⟩ := atl.piece_subset_chart k hxk
      let z : Fin d → ℤ := fun r => ⌊w r / s⌋
      have hw_c : w ∈ gridCube s z := fun r =>
        ⟨(le_div_iff₀ hs_pos).mp (Int.floor_le _), (div_lt_iff₀ hs_pos).mp (Int.lt_floor_add_one _)⟩
      exact Set.mem_biUnion ((hiff k z).mp ⟨w, hw_c, hw_box, hwx.symm ▸ hxk⟩) ⟨w, hw_c, hwx⟩
    have hm : M.volMeasure M.carrier ≤ ∑ p ∈ cQ, M.volMeasure (atl.chart p.1 '' gridCube s p.2) :=
      le_trans (measure_mono hcover) (measure_biUnion_finset_le cQ _)
    have hvol_eq : ∀ p ∈ cQ, M.volMeasure (atl.chart p.1 '' gridCube s p.2) = ENNReal.ofReal (s ^ d) := by
      intro p hp
      rw [atl.chart_vol_preserving p.1 (gridCube s p.2) (hcube_meas p.2) (hcube_sub_2a p.1 p.2 hp),
        hcube_vol p.2]
    rw [Finset.sum_congr rfl hvol_eq, Finset.sum_const, nsmul_eq_mul, M.vol_eq,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at hm
    have hA_le : M.vol ≤ (cQ.card : ℝ) * s ^ d :=
      (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hs_pos.le _))).mp hm
    dsimp only [s] at hA_le
    rw [div_pow, hRd] at hA_le
    have hmul := mul_le_mul_of_nonneg_right hA_le (div_nonneg hN_real_pos.le M.vol_pos.le)
    have h1 : M.vol * ((N : ℝ) / M.vol) = (N : ℝ) := mul_div_cancel₀ _ M.vol_pos.ne'
    have h2 : (cQ.card : ℝ) * (h ^ d / ((N : ℝ) / M.vol)) * ((N : ℝ) / M.vol) = (cQ.card : ℝ) * h ^ d := by
      rw [mul_assoc, div_mul_cancel₀ _ (div_pos hN_real_pos M.vol_pos).ne']
    linarith
  have hMc_pos : 0 < cQ.card := by
    by_contra h0
    have hMc0 : cQ.card = 0 := by omega
    rw [hMc0, Nat.cast_zero, zero_mul] at hMc_lo
    linarith
  -- Upper bound: split cQ into interior and boundary cubes
  let cQ_int : Finset (Fin K × (Fin d → ℤ)) :=
    cQ.filter fun p => atl.chart p.1 '' gridCube s p.2 ⊆ atl.piece p.1
  let cQ_bdry : Finset (Fin K × (Fin d → ℤ)) :=
    cQ.filter fun p => ¬ (atl.chart p.1 '' gridCube s p.2 ⊆ atl.piece p.1)
  have hcard_sum : cQ.card = cQ_int.card + cQ_bdry.card :=
    (Finset.card_filter_add_card_filter_not _).symm
  have hint_le : (cQ_int.card : ℝ) * s ^ d ≤ M.vol := by
    have hsub : (⋃ p ∈ cQ_int, atl.chart p.1 '' gridCube s p.2) ⊆ M.carrier := by
      intro x hx
      obtain ⟨p, hp, hxp⟩ := Set.mem_iUnion₂.mp hx
      rw [← atl.piece_cover]
      exact Set.mem_iUnion.mpr ⟨p.1, (Finset.mem_filter.mp hp).2 hxp⟩
    have hdisj : Set.PairwiseDisjoint (cQ_int : Set (Fin K × (Fin d → ℤ)))
        (fun p => atl.chart p.1 '' gridCube s p.2) := by
      intro p hp q hq hpq
      have hp_cQ : p ∈ cQ := (Finset.mem_filter.mp hp).1
      have hq_cQ : q ∈ cQ := (Finset.mem_filter.mp hq).1
      by_cases hk : p.1 = q.1
      · have hz : p.2 ≠ q.2 := fun hz => hpq (Prod.ext hk hz)
        dsimp only [Function.onFun]
        rw [Set.disjoint_left]
        intro x hxp hxq
        obtain ⟨w1, hw1, rfl⟩ := hxp
        obtain ⟨w2, hw2, heq⟩ := hxq
        have hq_cQ' : (p.1, q.2) ∈ cQ := hk ▸ hq_cQ
        rw [← hk] at heq
        have hw_eq : w1 = w2 := atl.chart_injOn p.1
          (hcube_sub_2a p.1 p.2 hp_cQ hw1) (hcube_sub_2a p.1 q.2 hq_cQ' hw2) heq.symm
        exact Set.disjoint_left.mp (hcube_disj hz) hw1 (hw_eq ▸ hw2)
      · exact (atl.piece_disjoint hk).mono (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hq).2
    have hmeas_im : ∀ p ∈ cQ_int, MeasurableSet (atl.chart p.1 '' gridCube s p.2) := by
      intro p hp
      have hp_cQ : p ∈ cQ := (Finset.mem_filter.mp hp).1
      have hfsigma : gridCube s p.2 = ⋃ n : ℕ, { w : Euc d | ∀ r : Fin d,
          (p.2 r : ℝ) * s ≤ w r ∧ w r ≤ ((p.2 r : ℝ) + 1 - 1 / ((n : ℝ) + 2)) * s } := by
        ext w
        simp only [gridCube, Set.mem_iUnion, Set.mem_ofPred_eq]
        constructor
        · intro hw
          have hgap : ∀ r : Fin d, ∃ n : ℕ, w r ≤ ((p.2 r : ℝ) + 1 - 1 / ((n : ℝ) + 2)) * s := by
            intro r
            have hlt : 0 < ((p.2 r : ℝ) + 1) * s - w r := sub_pos.mpr (hw r).2
            have hlim0 : Tendsto (fun n : ℕ => (1 / ((n : ℝ) + 2)) * s) atTop (nhds 0) := by
              have := (tendsto_const_nhds (x := (1 : ℝ)).div_atTop
                (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)).mul_const s
              simpa only [zero_mul] using this
            obtain ⟨n, hn⟩ := (hlim0.eventually (gt_mem_nhds hlt)).exists
            exact ⟨n, by linarith⟩
          choose fn hfn using hgap
          let M_n : ℕ := Finset.univ.sup fn
          refine ⟨M_n, fun r => ⟨(hw r).1, ?_⟩⟩
          have hle_n : (fn r : ℝ) ≤ (M_n : ℝ) := Nat.cast_le.mpr (Finset.le_sup (Finset.mem_univ r))
          have hinv_le : 1 / ((M_n : ℝ) + 2) ≤ 1 / ((fn r : ℝ) + 2) :=
            one_div_le_one_div_of_le (by positivity) (by linarith)
          have hmul_le := mul_le_mul_of_nonneg_right hinv_le hs_pos.le
          linarith [hfn r]
        · rintro ⟨n, hn⟩ r
          have hpos : 0 < (1 / ((n : ℝ) + 2)) * s := by positivity
          exact ⟨(hn r).1, by linarith [(hn r).2]⟩
      rw [hfsigma, Set.image_iUnion]
      refine MeasurableSet.iUnion fun n => ?_
      let e := (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph
      have hcomp : IsCompact { w : Euc d | ∀ r : Fin d,
          (p.2 r : ℝ) * s ≤ w r ∧ w r ≤ ((p.2 r : ℝ) + 1 - 1 / ((n : ℝ) + 2)) * s } := by
        have hpre : { w : Euc d | ∀ r : Fin d,
            (p.2 r : ℝ) * s ≤ w r ∧ w r ≤ ((p.2 r : ℝ) + 1 - 1 / ((n : ℝ) + 2)) * s } =
          e ⁻¹' Set.univ.pi (fun r : Fin d =>
            Set.Icc ((p.2 r : ℝ) * s) (((p.2 r : ℝ) + 1 - 1 / ((n : ℝ) + 2)) * s)) := by
          ext w
          simp only [e, Set.mem_preimage, Set.mem_pi, Set.mem_univ, Set.mem_Icc, true_implies]
          rfl
        rw [hpre]
        exact e.isCompact_preimage.mpr (isCompact_univ_pi fun _ => isCompact_Icc)
      have hsub_n : { w : Euc d | ∀ r : Fin d,
          (p.2 r : ℝ) * s ≤ w r ∧ w r ≤ ((p.2 r : ℝ) + 1 - 1 / ((n : ℝ) + 2)) * s } ⊆
          { w : Euc d | ∀ r : Fin d, |w r| ≤ 2 * atl.halfSide p.1 } := by
        intro w hw
        refine hcube_sub_2a p.1 p.2 hp_cQ fun r => ⟨(hw r).1, ?_⟩
        have hpos : 0 < (1 / ((n : ℝ) + 2)) * s := by positivity
        linarith [(hw r).2]
      exact (hcomp.image_of_continuousOn ((atl.chart_continuousOn p.1).mono hsub_n)).measurableSet
    have hm : ∑ p ∈ cQ_int, M.volMeasure (atl.chart p.1 '' gridCube s p.2) ≤ M.volMeasure M.carrier := by
      rw [← measure_biUnion_finset hdisj hmeas_im]
      exact measure_mono hsub
    have hvol_eq : ∀ p ∈ cQ_int, M.volMeasure (atl.chart p.1 '' gridCube s p.2) = ENNReal.ofReal (s ^ d) := by
      intro p hp
      have hp_cQ := (Finset.mem_filter.mp hp).1
      rw [atl.chart_vol_preserving p.1 (gridCube s p.2) (hcube_meas p.2) (hcube_sub_2a p.1 p.2 hp_cQ),
        hcube_vol p.2]
    rw [Finset.sum_congr rfl hvol_eq, Finset.sum_const, nsmul_eq_mul, M.vol_eq,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at hm
    exact (ENNReal.ofReal_le_ofReal_iff M.vol_pos.le).mp hm
  let δ : ℝ := (1 + ε) * Real.sqrt (d : ℝ) * s
  have hδ_pos : 0 < δ := by positivity
  have hbdry_sub : ∀ p ∈ cQ_bdry,
      atl.chart p.1 '' gridCube s p.2 ⊆ { x ∈ M.carrier | Metric.infDist x atl.seam ≤ δ } := by
    intro p hp
    have hp_cQ : p ∈ cQ := (Finset.mem_filter.mp hp).1
    have hp_not_int : ¬ (atl.chart p.1 '' gridCube s p.2 ⊆ atl.piece p.1) := (Finset.mem_filter.mp hp).2
    obtain ⟨w1, hw1_c, _, hw1_mem⟩ := (hiff p.1 p.2).mpr hp_cQ
    rw [Set.not_subset] at hp_not_int
    obtain ⟨_, ⟨w2, hw2_c, rfl⟩, hw2_not⟩ := hp_not_int
    let γ : ℝ → Euc d := fun t => (1 - t) • w1 + t • w2
    have hγ_cube : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ gridCube s p.2 := by
      intro t ht r
      dsimp only [γ]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have ht0 : 0 ≤ t := ht.1
      have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
      have hlo1 := (hw1_c r).1; have hhi1 := (hw1_c r).2
      have hlo2 := (hw2_c r).1; have hhi2 := (hw2_c r).2
      constructor
      · have m1 := mul_le_mul_of_nonneg_left hlo1 ht1
        have m2 := mul_le_mul_of_nonneg_left hlo2 ht0
        linarith
      · by_cases ht_eq0 : t = 0
        · subst ht_eq0; simp [hhi1]
        · have ht_pos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht_eq0)
          have m1 := mul_le_mul_of_nonneg_left hhi1.le ht1
          have m2 := mul_lt_mul_of_pos_left hhi2 ht_pos
          linarith
    have hγ_cont : ContinuousOn (fun t => atl.chart p.1 (γ t)) (Set.Icc (0 : ℝ) 1) :=
      (atl.chart_continuousOn p.1).comp (by dsimp only [γ]; fun_prop)
        (fun t ht => hcube_sub_2a p.1 p.2 hp_cQ (hγ_cube t ht))
    let S_set : Set ℝ := { t : ℝ | atl.chart p.1 (γ t) ∈ atl.piece p.1 }
    have h0_mem : (0 : ℝ) ∈ S_set := by simpa [S_set, γ] using hw1_mem
    have h1_not : (1 : ℝ) ∉ S_set := by simpa [S_set, γ] using hw2_not
    obtain ⟨t_star, ht_star_mem, ht_cl1, ht_cl2⟩ :=
      exists_mem_closure_inter_closure_diff_Icc h0_mem h1_not
    let p_star : Euc m := atl.chart p.1 (γ t_star)
    have hp_star_seam : p_star ∈ atl.seam := by
      apply atl.rel_frontier_subset_seam p.1
      have hcwa := hγ_cont t_star ht_star_mem
      refine ⟨⟨atl.chart_maps_to p.1 (γ t_star) (hcube_sub_2a p.1 p.2 hp_cQ (hγ_cube t_star ht_star_mem)), ?_⟩, ?_⟩
      · have hmem1 : p_star ∈ closure ((fun t => atl.chart p.1 (γ t)) '' (S_set ∩ Set.Icc 0 1)) := by
          rw [Metric.mem_closure_iff]
          intro r hr
          obtain ⟨δ0, hδ0, hball⟩ := Metric.continuousWithinAt_iff.mp hcwa r hr
          obtain ⟨t', ht', hdist⟩ := Metric.mem_closure_iff.mp ht_cl1 δ0 hδ0
          exact ⟨atl.chart p.1 (γ t'), ⟨t', ht', rfl⟩,
            by rw [dist_comm]; exact hball ht'.2 (by rw [dist_comm]; exact hdist)⟩
        exact closure_mono (by rintro _ ⟨t', ⟨ht'S, _⟩, rfl⟩; exact ht'S) hmem1
      · have hmem2 : p_star ∈ closure ((fun t => atl.chart p.1 (γ t)) '' (Set.Icc 0 1 \ S_set)) := by
          rw [Metric.mem_closure_iff]
          intro r hr
          obtain ⟨δ0, hδ0, hball⟩ := Metric.continuousWithinAt_iff.mp hcwa r hr
          obtain ⟨t', ht', hdist⟩ := Metric.mem_closure_iff.mp ht_cl2 δ0 hδ0
          exact ⟨atl.chart p.1 (γ t'), ⟨t', ht', rfl⟩,
            by rw [dist_comm]; exact hball ht'.1 (by rw [dist_comm]; exact hdist)⟩
        exact closure_mono (by
          rintro _ ⟨t', ⟨ht'I, ht'nS⟩, rfl⟩
          exact ⟨atl.chart_maps_to p.1 (γ t') (hcube_sub_2a p.1 p.2 hp_cQ (hγ_cube t' ht'I)), ht'nS⟩) hmem2
    rintro _ ⟨w, hw_c, rfl⟩
    refine ⟨atl.chart_maps_to p.1 w (hcube_sub_2a p.1 p.2 hp_cQ hw_c), ?_⟩
    have hdist_w : ‖w - γ t_star‖ ≤ Real.sqrt (d : ℝ) * s := by
      have hsq : ‖w - γ t_star‖ ^ 2 ≤ (d : ℝ) * s ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        calc ∑ r : Fin d, ‖(w - γ t_star) r‖ ^ 2
            ≤ ∑ _r : Fin d, s ^ 2 := by
              refine Finset.sum_le_sum fun r _ => ?_
              rw [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
              have hdiff : |w r - (γ t_star) r| ≤ s := by
                rw [abs_le]; constructor <;>
                  linarith [(hw_c r).1, (hw_c r).2, (hγ_cube t_star ht_star_mem r).1,
                    (hγ_cube t_star ht_star_mem r).2]
              exact sq_le_sq' (by linarith [(abs_le.mp hdiff).1]) (abs_le.mp hdiff).2
          _ = (d : ℝ) * s ^ 2 := by simp
      have h1 := Real.sqrt_le_sqrt hsq
      rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq hs_pos.le] at h1
      exact h1
    have hch_le : ‖atl.chart p.1 w - p_star‖ ≤ δ := by
      have hbi := (atl.chart_biLipschitz p.1 w (γ t_star)
        (hcube_sub_2a p.1 p.2 hp_cQ hw_c)
        (hcube_sub_2a p.1 p.2 hp_cQ (hγ_cube t_star ht_star_mem))).2
      calc ‖atl.chart p.1 w - p_star‖
          ≤ (1 + ε) * ‖w - γ t_star‖ := hbi
        _ ≤ (1 + ε) * (Real.sqrt (d : ℝ) * s) := mul_le_mul_of_nonneg_left hdist_w (by linarith)
        _ = δ := by dsimp only [δ]; ring
    exact le_trans (Metric.infDist_le_dist_of_mem hp_star_seam)
      (by simpa only [dist_eq_norm] using hch_le)
  have hbdry_k : ∀ k : Fin K,
      ((cQ_bdry.filter fun p => p.1 = k).card : ℝ) * s ^ d ≤ atl.seamConst * δ := by
    intro k
    let S_k : Finset (Fin d → ℤ) := (cQ_bdry.filter fun p => p.1 = k).image Prod.snd
    have hcard_k : S_k.card = (cQ_bdry.filter fun p => p.1 = k).card :=
      Finset.card_image_of_injOn fun p1 hp1 p2 hp2 h2 =>
        Prod.ext ((Finset.mem_filter.mp hp1).2.trans (Finset.mem_filter.mp hp2).2.symm) h2
    have hU_sub : (⋃ z ∈ S_k, gridCube s z) ⊆ { w : Euc d | ∀ r : Fin d, |w r| ≤ 2 * atl.halfSide k } := by
      intro w hw
      obtain ⟨z, hz, hwz⟩ := Set.mem_iUnion₂.mp hw
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hz
      have hp_cQ := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
      rw [← (Finset.mem_filter.mp hp).2]
      exact hcube_sub_2a p.1 p.2 hp_cQ hwz
    have hU_meas : MeasurableSet (⋃ z ∈ S_k, gridCube s z) :=
      Finset.measurableSet_biUnion S_k fun z _ => hcube_meas z
    have him_sub : atl.chart k '' (⋃ z ∈ S_k, gridCube s z) ⊆
        { x ∈ M.carrier | Metric.infDist x atl.seam ≤ δ } := by
      rw [Set.image_iUnion₂]
      refine Set.iUnion₂_subset fun z hz => ?_
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hz
      rw [← (Finset.mem_filter.mp hp).2]
      exact hbdry_sub p (Finset.mem_filter.mp hp).1
    have hvol_U : volume (⋃ z ∈ S_k, gridCube s z) = ENNReal.ofReal ((S_k.card : ℝ) * s ^ d) := by
      rw [measure_biUnion_finset (fun z1 _ z2 _ hne => hcube_disj hne) (fun z _ => hcube_meas z)]
      simp_rw [hcube_vol]
      rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    have hm : volume (⋃ z ∈ S_k, gridCube s z) ≤
        M.volMeasure { x ∈ M.carrier | Metric.infDist x atl.seam ≤ δ } := by
      rw [← atl.chart_vol_preserving k _ hU_meas hU_sub]
      exact measure_mono him_sub
    have : IsFiniteMeasure M.volMeasure := M.isFiniteMeasure
    have htoReal := ENNReal.toReal_mono (measure_ne_top _ _) hm
    rw [hvol_U, ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hs_pos.le _)),
      hcard_k] at htoReal
    exact le_trans htoReal (atl.seam_tubular_bound δ hδ_pos)
  have hbdry_tot : (cQ_bdry.card : ℝ) * s ^ d ≤ (K : ℝ) * atl.seamConst * δ := by
    have hpart : cQ_bdry.card = ∑ k : Fin K, (cQ_bdry.filter fun p => p.1 = k).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext p; simp
      · intro k1 _ k2 _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        exact hne ((Finset.mem_filter.mp hp1).2.symm.trans (Finset.mem_filter.mp hp2).2)
    rw [hpart, Nat.cast_sum, Finset.sum_mul]
    calc ∑ k : Fin K, ((cQ_bdry.filter fun p => p.1 = k).card : ℝ) * s ^ d
        ≤ ∑ _k : Fin K, atl.seamConst * δ := Finset.sum_le_sum fun k _ => hbdry_k k
      _ = (K : ℝ) * atl.seamConst * δ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hMc_hi : (cQ.card : ℝ) * h ^ d ≤ (N : ℝ) + C_seam * ((N : ℝ) * (h / R)) := by
    have htot : (cQ.card : ℝ) * s ^ d ≤ M.vol + (K : ℝ) * atl.seamConst * δ := by
      rw [hcard_sum, Nat.cast_add, add_mul]
      exact add_le_add hint_le hbdry_tot
    have htot' : (cQ.card : ℝ) * (h ^ d / ((N : ℝ) / M.vol)) ≤ M.vol + (K : ℝ) * atl.seamConst * δ := by
      simpa only [s, div_pow, hRd] using htot
    have hmul := mul_le_mul_of_nonneg_right htot' (div_nonneg hN_real_pos.le M.vol_pos.le)
    have hLHS : (cQ.card : ℝ) * (h ^ d / ((N : ℝ) / M.vol)) * ((N : ℝ) / M.vol) = (cQ.card : ℝ) * h ^ d := by
      rw [mul_assoc, div_mul_cancel₀ _ (div_pos hN_real_pos M.vol_pos).ne']
    have hRHS : (M.vol + (K : ℝ) * atl.seamConst * δ) * ((N : ℝ) / M.vol) =
        (N : ℝ) + C_seam * ((N : ℝ) * (h / R)) := by
      dsimp only [C_seam, δ, s, K]
      field_simp [M.vol_pos.ne']
    linarith
  exact ⟨cQ, hiff, hMc_pos, hMc_lo, hMc_hi⟩

/-- Pure Euclidean pair-sum upper bound for two points inside `[0, h)^d` embedded in padded
boxes `a, b : Fin Mc` of side `S = h + 2 * g` lined up along coordinate `0`. -/
lemma padded_box_pair_le {d Mc : ℕ} (hd : 0 < d) (hMc : 0 < Mc)
    {t1 h g : ℝ} (ht1 : 0 < t1) (hh : 0 < h) (hg : 0 < g)
    (ha_ge1 : 1 ≤ 4 * Real.pi * t1 * g ^ 2)
    (a b : Fin Mc) (u1 u2 : Fin d → ℝ)
    (hu1 : ∀ r : Fin d, 0 ≤ u1 r ∧ u1 r < h)
    (hu2 : ∀ r : Fin d, 0 ≤ u2 r ∧ u2 r < h)
    {rhs_same : ℝ} (hrhs_nn : 0 ≤ rhs_same)
    (hsame_le : a = b →
      Real.exp (-Real.pi * t1 * ‖(EuclideanSpace.equiv (Fin d) ℝ).symm (fun r => u1 r - u2 r)‖ ^ 2) ≤
        rhs_same) :
    let S : ℝ := h + 2 * g
    let P1 : Euc d := (EuclideanSpace.equiv (Fin d) ℝ).symm fun r =>
      if r.1 = 0 then (a.1 : ℝ) * S + g + u1 r else g + u1 r
    let P2 : Euc d := (EuclideanSpace.equiv (Fin d) ℝ).symm fun r =>
      if r.1 = 0 then (b.1 : ℝ) * S + g + u2 r else g + u2 r
    let L0 : Matrix (Fin d) (Fin d) ℝ :=
      Matrix.diagonal fun r : Fin d => if r.1 = 0 then (Mc : ℝ) * S else S
    (∑' v : Fin d → ℤ, Real.exp (-Real.pi * t1 *
      ‖P1 - P2 - (EuclideanSpace.equiv (Fin d) ℝ).symm (L0.mulVec (fun r => (v r : ℝ)))‖ ^ 2)) ≤
      rhs_same + ((1 + 4 * Real.exp (-4 * Real.pi * t1 * g ^ 2)) ^ d - 1) := by
  intro S P1 P2 L0
  have hS_pos : 0 < S := by positivity
  let a_tail : ℝ := 4 * Real.pi * t1 * g ^ 2
  have hsumm_q : Summable (fun q : Fin d → ℤ => Real.exp (-a_tail * ∑ r : Fin d, (q r : ℝ) ^ 2)) :=
    summable_pi_int_exp_neg_mul_sum_sq d (lt_of_lt_of_le zero_lt_one ha_ge1)
  have hsumm_q_off : Summable (fun q : Fin d → ℤ =>
      if q = 0 then (0 : ℝ) else Real.exp (-a_tail * ∑ r : Fin d, (q r : ℝ) ^ 2)) :=
    Summable.of_nonneg_of_le (fun q => by split_ifs <;> [exact le_rfl; exact Real.exp_nonneg _])
      (fun q => by split_ifs <;> [exact Real.exp_nonneg _; exact le_rfl]) hsumm_q
  have htail_q_le : (∑' q : Fin d → ℤ,
      if q = 0 then (0 : ℝ) else Real.exp (-a_tail * ∑ r : Fin d, (q r : ℝ) ^ 2)) ≤
      (1 + 4 * Real.exp (-a_tail)) ^ d - 1 := tsum_int_gaussian_tail_le ha_ge1
  let qmap : (Fin d → ℤ) → (Fin d → ℤ) := fun v r =>
    if r.1 = 0 then (a.1 : ℤ) - (b.1 : ℤ) - (Mc : ℤ) * v r else -v r
  have hqmap_inj : Function.Injective qmap := by
    intro v1 v2 heq
    ext r
    have hr := congrFun heq r
    dsimp only [qmap] at hr
    by_cases hr0 : r.1 = 0
    · simp only [hr0, ↓reduceIte] at hr
      have hMc_ne : (Mc : ℤ) ≠ 0 := by omega
      exact mul_left_cancel₀ hMc_ne (by linarith)
    · simp only [hr0, ↓reduceIte] at hr; exact neg_injective hr
  have hP1 : ∀ r : Fin d, P1 r = if r.1 = 0 then (a.1 : ℝ) * S + g + u1 r else g + u1 r := fun _ => rfl
  have hP2 : ∀ r : Fin d, P2 r = if r.1 = 0 then (b.1 : ℝ) * S + g + u2 r else g + u2 r := fun _ => rfl
  have hnorm_ge : ∀ v : Fin d → ℤ,
      4 * g ^ 2 * ∑ r : Fin d, (qmap v r : ℝ) ^ 2 ≤
        ‖P1 - P2 - (EuclideanSpace.equiv (Fin d) ℝ).symm (L0.mulVec (fun r => (v r : ℝ)))‖ ^ 2 := by
    intro v
    rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun r _ => ?_
    have hcoord : (P1 - P2 - (EuclideanSpace.equiv (Fin d) ℝ).symm (L0.mulVec (fun r => (v r : ℝ)))) r =
        (qmap v r : ℝ) * S + (u1 r - u2 r) := by
      simp only [PiLp.sub_apply]
      change P1 r - P2 r - (L0.mulVec (fun r => (v r : ℝ))) r = _
      rw [hP1, hP2]
      dsimp only [L0, qmap]
      rw [Matrix.mulVec_diagonal]
      by_cases hr0 : r.1 = 0
      · simp only [hr0, ↓reduceIte]; push_cast; ring
      · simp only [hr0, ↓reduceIte]; push_cast; ring
    rw [hcoord, Real.norm_eq_abs, sq_abs]
    by_cases hqr : qmap v r = 0
    · simp only [hqr, Int.cast_zero, zero_pow two_ne_zero, mul_zero]; exact sq_nonneg _
    · have habs_ge1 : (1 : ℝ) ≤ |(qmap v r : ℝ)| := by exact_mod_cast Int.one_le_abs hqr
      have hu_lt : |u1 r - u2 r| ≤ h := by
        rw [abs_le]; constructor <;> linarith [(hu1 r).1, (hu1 r).2, (hu2 r).1, (hu2 r).2]
      have htri : |(qmap v r : ℝ) * S| - |u1 r - u2 r| ≤ |(qmap v r : ℝ) * S + (u1 r - u2 r)| := by
        have := abs_sub_abs_le_abs_sub ((qmap v r : ℝ) * S) (-(u1 r - u2 r))
        simpa only [sub_neg_eq_add, abs_neg] using this
      have hge_2g : 2 * g * |(qmap v r : ℝ)| ≤ |(qmap v r : ℝ) * S + (u1 r - u2 r)| := by
        rw [abs_mul, abs_of_pos hS_pos] at htri
        have h1 : h ≤ |(qmap v r : ℝ)| * h := by
          have := mul_le_mul_of_nonneg_right habs_ge1 hh.le; linarith
        have h2 : |(qmap v r : ℝ)| * S = |(qmap v r : ℝ)| * h + 2 * g * |(qmap v r : ℝ)| := by
          dsimp only [S]; ring
        linarith
      have hsq : (2 * g * |(qmap v r : ℝ)|) ^ 2 ≤ ((qmap v r : ℝ) * S + (u1 r - u2 r)) ^ 2 := by
        rw [← sq_abs ((qmap v r : ℝ) * S + (u1 r - u2 r))]
        exact pow_le_pow_left₀ (mul_nonneg (mul_nonneg zero_le_two hg.le) (abs_nonneg _)) hge_2g 2
      have hmul_sq : (2 * g * |(qmap v r : ℝ)|) ^ 2 = 4 * g ^ 2 * (qmap v r : ℝ) ^ 2 := by
        rw [mul_pow, mul_pow, sq_abs]; ring
      rwa [hmul_sq] at hsq
  have hterm_le_q : ∀ v : Fin d → ℤ,
      Real.exp (-Real.pi * t1 *
        ‖P1 - P2 - (EuclideanSpace.equiv (Fin d) ℝ).symm (L0.mulVec (fun r => (v r : ℝ)))‖ ^ 2) ≤
      Real.exp (-a_tail * ∑ r : Fin d, (qmap v r : ℝ) ^ 2) := by
    intro v
    apply Real.exp_le_exp.mpr
    have h1 := mul_le_mul_of_nonneg_left (hnorm_ge v) (mul_nonneg Real.pi_pos.le ht1.le)
    have h2 : Real.pi * t1 * (4 * g ^ 2 * ∑ r : Fin d, (qmap v r : ℝ) ^ 2) =
        a_tail * ∑ r : Fin d, (qmap v r : ℝ) ^ 2 := by dsimp only [a_tail]; ring
    linarith
  have hsumm_v : Summable (fun v : Fin d → ℤ =>
      Real.exp (-Real.pi * t1 *
        ‖P1 - P2 - (EuclideanSpace.equiv (Fin d) ℝ).symm (L0.mulVec (fun r => (v r : ℝ)))‖ ^ 2)) :=
    Summable.of_nonneg_of_le (fun _ => Real.exp_nonneg _) hterm_le_q (hsumm_q.comp_injective hqmap_inj)
  by_cases hsame : a = b
  · have hv_off : Summable (fun v : Fin d → ℤ => if v = 0 then (0 : ℝ) else Real.exp (-Real.pi * t1 *
        ‖P1 - P2 - (EuclideanSpace.equiv (Fin d) ℝ).symm (L0.mulVec (fun r => (v r : ℝ)))‖ ^ 2)) :=
      Summable.of_nonneg_of_le (fun v => by split_ifs <;> [exact le_rfl; exact Real.exp_nonneg _])
        (fun v => by split_ifs <;> [exact Real.exp_nonneg _; exact le_rfl]) hsumm_v
    have hsplit_v :
        (∑' v : Fin d → ℤ, Real.exp (-Real.pi * t1 *
          ‖P1 - P2 - (EuclideanSpace.equiv (Fin d) ℝ).symm (L0.mulVec (fun r => (v r : ℝ)))‖ ^ 2)) =
        Real.exp (-Real.pi * t1 * ‖P1 - P2‖ ^ 2) +
        (∑' v : Fin d → ℤ, if v = 0 then (0 : ℝ) else Real.exp (-Real.pi * t1 *
          ‖P1 - P2 - (EuclideanSpace.equiv (Fin d) ℝ).symm (L0.mulVec (fun r => (v r : ℝ)))‖ ^ 2)) := by
      have h1 := Summable.tsum_add
        (summable_of_ne_finset_zero
          (f := fun v : Fin d → ℤ => if v = 0 then Real.exp (-Real.pi * t1 *
            ‖P1 - P2 - (EuclideanSpace.equiv (Fin d) ℝ).symm (L0.mulVec (fun r => (v r : ℝ)))‖ ^ 2) else 0)
          (s := {0}) (fun v hv => by rw [Finset.mem_singleton] at hv; simp only [hv, ↓reduceIte]))
        hv_off
      have h0 : (∑' v : Fin d → ℤ, if v = 0 then Real.exp (-Real.pi * t1 *
          ‖P1 - P2 - (EuclideanSpace.equiv (Fin d) ℝ).symm (L0.mulVec (fun r => (v r : ℝ)))‖ ^ 2) else 0) =
          Real.exp (-Real.pi * t1 * ‖P1 - P2‖ ^ 2) := by
        have h0_vec : (EuclideanSpace.equiv (Fin d) ℝ).symm
            (L0.mulVec (fun r => (((0 : Fin d → ℤ) r) : ℝ))) = 0 := by
          ext r
          change (L0.mulVec (fun r => (((0 : Fin d → ℤ) r) : ℝ))) r = 0
          simp [Matrix.mulVec]
        rw [tsum_ite_eq, h0_vec, sub_zero]
      rw [← h0, ← h1]
      congr 1; ext v; by_cases hv : v = 0 <;> simp [hv]
    rw [hsplit_v]
    refine add_le_add ?_ ?_
    · have hP_eq : P1 - P2 = (EuclideanSpace.equiv (Fin d) ℝ).symm (fun r => u1 r - u2 r) := by
        ext r; simp only [PiLp.sub_apply]; rw [hP1, hP2]
        show (if r.1 = 0 then (a.1 : ℝ) * S + g + u1 r else g + u1 r) -
            (if r.1 = 0 then (b.1 : ℝ) * S + g + u2 r else g + u2 r) = u1 r - u2 r
        by_cases hr0 : r.1 = 0 <;> simp [hr0, hsame]
      rw [hP_eq]
      exact hsame_le hsame
    · have hle_comp : (∑' v : Fin d → ℤ, if v = 0 then (0 : ℝ) else Real.exp (-Real.pi * t1 *
          ‖P1 - P2 - (EuclideanSpace.equiv (Fin d) ℝ).symm (L0.mulVec (fun r => (v r : ℝ)))‖ ^ 2)) ≤
          ∑' v : Fin d → ℤ,
            (fun q => if q = 0 then (0 : ℝ) else Real.exp (-a_tail * ∑ r : Fin d, (q r : ℝ) ^ 2)) (qmap v) := by
        refine hv_off.tsum_le_tsum (fun v => ?_) (hsumm_q_off.comp_injective hqmap_inj)
        by_cases hv : v = 0
        · simp only [hv, ↓reduceIte]; split_ifs <;> [exact le_rfl; exact Real.exp_nonneg _]
        · simp only [hv, ↓reduceIte]
          have hq_ne : qmap v ≠ 0 := by
            intro hq0
            have hq_zero : qmap 0 = 0 := by
              ext r; dsimp only [qmap]; by_cases hr0 : r.1 = 0 <;> simp [hr0, hsame]
            exact hv (hqmap_inj (hq0.trans hq_zero.symm))
          simp only [hq_ne, ↓reduceIte]
          exact hterm_le_q v
      have hinj_le := tsum_comp_le_tsum_of_inj hsumm_q_off
        (fun q => by split_ifs <;> [exact le_rfl; exact Real.exp_nonneg _]) hqmap_inj
      have ha_neg : -a_tail = -4 * Real.pi * t1 * g ^ 2 := by dsimp only [a_tail]; ring
      exact le_trans (le_trans (le_trans hle_comp hinj_le) htail_q_le) (by rw [ha_neg])
  · have hq_ne_all : ∀ v : Fin d → ℤ, qmap v ≠ 0 := by
      intro v hq0
      have hr0 := congrFun hq0 ⟨0, hd⟩
      dsimp only [qmap] at hr0
      simp only [↓reduceIte, Pi.zero_apply] at hr0
      have ha_lt : a.1 < Mc := a.2
      have hb_lt : b.1 < Mc := b.2
      have hdiv : (a.1 : ℤ) - (b.1 : ℤ) = (Mc : ℤ) * v ⟨0, hd⟩ := by linarith
      have hbd1 : -(Mc : ℤ) < (a.1 : ℤ) - (b.1 : ℤ) := by omega
      have hbd2 : (a.1 : ℤ) - (b.1 : ℤ) < (Mc : ℤ) := by omega
      have hv0 : v ⟨0, hd⟩ = 0 := by nlinarith
      rw [hv0, mul_zero] at hdiv
      exact hsame (Fin.ext (by omega))
    have hle_comp : (∑' v : Fin d → ℤ, Real.exp (-Real.pi * t1 *
        ‖P1 - P2 - (EuclideanSpace.equiv (Fin d) ℝ).symm (L0.mulVec (fun r => (v r : ℝ)))‖ ^ 2)) ≤
        ∑' v : Fin d → ℤ,
          (fun q => if q = 0 then (0 : ℝ) else Real.exp (-a_tail * ∑ r : Fin d, (q r : ℝ) ^ 2)) (qmap v) := by
      refine hsumm_v.tsum_le_tsum (fun v => ?_) (hsumm_q_off.comp_injective hqmap_inj)
      simp only [hq_ne_all v, ↓reduceIte]
      exact hterm_le_q v
    have hinj_le := tsum_comp_le_tsum_of_inj hsumm_q_off
      (fun q => by split_ifs <;> [exact le_rfl; exact Real.exp_nonneg _]) hqmap_inj
    have ha_neg : -a_tail = -4 * Real.pi * t1 * g ^ 2 := by dsimp only [a_tail]; ring
    have hle_tail : (∑' v : Fin d → ℤ, Real.exp (-Real.pi * t1 *
        ‖P1 - P2 - (EuclideanSpace.equiv (Fin d) ℝ).symm (L0.mulVec (fun r => (v r : ℝ)))‖ ^ 2)) ≤
        (1 + 4 * Real.exp (-4 * Real.pi * t1 * g ^ 2)) ^ d - 1 :=
      le_trans (le_trans (le_trans hle_comp hinj_le) htail_q_le) (by rw [ha_neg])
    linarith

/-- Fixed-`N` padded-box periodization inequality (eqs. 3.6–3.10):
given `cQ` covering `M` and `GaussianUniversalOptimality Λ`,
`Λ.thetaSeries (t * (1 + ε)^2 * η^(-2/d)) ≤ gaussH + N * ((1 + 4 exp(-4 π t (1+ε)^2 g^2))^d - 1)`. -/
lemma padded_box_periodic_bound {d m N : ℕ} (Λ : UnitLattice d) (M : HomogeneousManifold d m)
    (hd : 0 < d) (hN : 0 < N) (huo : GaussianUniversalOptimality Λ)
    {t ε h g : ℝ} (ht : 0 < t) (hε0 : 0 < ε) (hh_pos : 0 < h) (hg_pos : 0 < g)
    (ha_ge1 : 1 ≤ 4 * Real.pi * (t * (1 + ε) ^ 2) * g ^ 2)
    (atl : BiLipschitzAtlas d m M.carrier M.volMeasure ε)
    (cQ : Finset (Fin atl.numCharts × (Fin d → ℤ)))
    (hcQ_pos : 0 < cQ.card)
    (hiff : ∀ k z, (∃ w ∈ gridCube (h / microScale M.vol d N) z,
        (∀ r : Fin d, |w r| ≤ atl.halfSide k) ∧ atl.chart k w ∈ atl.piece k) ↔ (k, z) ∈ cQ)
    (X : Config M.carrier N) :
    let t1 : ℝ := t * (1 + ε) ^ 2
    let η : ℝ := (N : ℝ) / ((cQ.card : ℝ) * (h + 2 * g) ^ d)
    Λ.thetaSeries (t1 * η ^ (-(2 : ℝ) / (d : ℝ))) ≤
      gaussH M.vol d X.1 t + (N : ℝ) * ((1 + 4 * Real.exp (-4 * Real.pi * t1 * g ^ 2)) ^ d - 1) := by
  intro t1 η
  have hN_real_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let R : ℝ := microScale M.vol d N
  have hR_pos : 0 < R := microScale_pos M.vol_pos hN
  let s : ℝ := h / R
  have hs_pos : 0 < s := div_pos hh_pos hR_pos
  let S : ℝ := h + 2 * g
  have hS_pos : 0 < S := by positivity
  let Mc : ℕ := cQ.card
  have hMc_pos : 0 < Mc := hcQ_pos
  have hη_pos : 0 < η := by positivity
  have ht1_pos : 0 < t1 := by positivity
  let enum : { p // p ∈ cQ } ≃ Fin Mc := cQ.equivFin
  have hpart_data : ∀ i : Fin N,
      ∃ (k : Fin atl.numCharts) (w : Euc d) (z : Fin d → ℤ),
        (k, z) ∈ cQ ∧ (∀ r : Fin d, |w r| ≤ atl.halfSide k) ∧
        w ∈ gridCube s z ∧ atl.chart k w = X.1 i := by
    intro i
    have hxi : X.1 i ∈ ⋃ k, atl.piece k := atl.piece_cover.symm ▸ X.2.1 i
    obtain ⟨k, hxk⟩ := Set.mem_iUnion.mp hxi
    obtain ⟨w, hw_box, hwx⟩ := atl.piece_subset_chart k hxk
    let z : Fin d → ℤ := fun r => ⌊w r / s⌋
    have hw_c : w ∈ gridCube s z := fun r =>
      ⟨(le_div_iff₀ hs_pos).mp (Int.floor_le _), (div_lt_iff₀ hs_pos).mp (Int.lt_floor_add_one _)⟩
    exact ⟨k, w, z, (hiff k z).mp ⟨w, hw_c, hw_box, hwx.symm ▸ hxk⟩, hw_box, hw_c, hwx⟩
  choose ki wi zi hkz_mem hwi_box hwi_cube hwi_chart using hpart_data
  let idx : Fin N → Fin Mc := fun i => enum ⟨(ki i, zi i), hkz_mem i⟩
  let ucoord : Fin N → Fin d → ℝ := fun i r => R * wi i r - (zi i r : ℝ) * h
  have hucoord_mem : ∀ i r, 0 ≤ ucoord i r ∧ ucoord i r < h := by
    intro i r
    dsimp only [ucoord]
    have hm1 := mul_le_mul_of_nonneg_left (hwi_cube i r).1 hR_pos.le
    have hm2 := mul_lt_mul_of_pos_left (hwi_cube i r).2 hR_pos
    have hc1 : R * ((zi i r : ℝ) * s) = (zi i r : ℝ) * h := by dsimp only [s]; field_simp [hR_pos.ne']
    have hc2 : R * (((zi i r : ℝ) + 1) * s) = ((zi i r : ℝ) + 1) * h := by dsimp only [s]; field_simp [hR_pos.ne']
    rw [hc1] at hm1; rw [hc2] at hm2
    exact ⟨by linarith, by linarith⟩
  let P : Fin N → Euc d := fun i =>
    (EuclideanSpace.equiv (Fin d) ℝ).symm fun r =>
      if r.1 = 0 then ((idx i).1 : ℝ) * S + g + ucoord i r else g + ucoord i r
  have hP_apply : ∀ i r, P i r =
      if r.1 = 0 then ((idx i).1 : ℝ) * S + g + ucoord i r else g + ucoord i r := fun _ _ => rfl
  let L0 : Matrix (Fin d) (Fin d) ℝ :=
    Matrix.diagonal fun r : Fin d => if r.1 = 0 then (Mc : ℝ) * S else S
  let sc : ℝ := η ^ ((1 : ℝ) / (d : ℝ))
  have hsc_pos : 0 < sc := Real.rpow_pos_of_pos hη_pos _
  let LBasis : Matrix (Fin d) (Fin d) ℝ := sc • L0
  let F : Fin N → Euc d := fun i => sc • P i
  have hLBasis_det : |LBasis.det| = (N : ℝ) := by
    have hL0_det : L0.det = (Mc : ℝ) * S ^ d := by
      rw [Matrix.det_diagonal]
      have h0 : (⟨0, hd⟩ : Fin d) ∈ Finset.univ := Finset.mem_univ _
      rw [← Finset.mul_prod_erase _ _ h0]
      simp only [↓reduceIte]
      have hrest : ∀ r ∈ Finset.univ.erase (⟨0, hd⟩ : Fin d),
          (if r.1 = 0 then (Mc : ℝ) * S else S) = S := by
        intro r hr
        have hne : r.1 ≠ 0 := fun h0' => Finset.ne_of_mem_erase hr (Fin.ext h0')
        simp only [hne, ↓reduceIte]
      rw [Finset.prod_congr rfl hrest, Finset.prod_const, Finset.card_erase_of_mem h0,
        Finset.card_univ, Fintype.card_fin]
      have hSd : S * S ^ (d - 1) = S ^ d := by
        conv_rhs => rw [show d = (d - 1) + 1 by omega, pow_succ']
      calc (Mc : ℝ) * S * S ^ (d - 1) = (Mc : ℝ) * (S * S ^ (d - 1)) := by ring
        _ = (Mc : ℝ) * S ^ d := by rw [hSd]
    rw [Matrix.det_smul, Fintype.card_fin, hL0_det]
    have hsc_d : sc ^ d = η := by
      dsimp only [sc]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hη_pos.le,
        one_div_mul_cancel (Nat.cast_ne_zero.mpr hd.ne'), Real.rpow_one]
    rw [hsc_d, abs_of_pos (by positivity)]
    dsimp only [η, Mc, S]
    exact div_mul_cancel₀ _ (by positivity)
  have hF_inj : ∀ i j : Fin N, ∀ v : Fin d → ℤ,
      F i - F j = (EuclideanSpace.equiv (Fin d) ℝ).symm (LBasis.mulVec (fun r => (v r : ℝ))) → i = j := by
    intro i j v heq
    have hP_eq : ∀ r : Fin d, P i r - P j r = (if r.1 = 0 then (Mc : ℝ) * S else S) * (v r : ℝ) := by
      intro r
      have hr : (F i - F j) r =
          ((EuclideanSpace.equiv (Fin d) ℝ).symm (LBasis.mulVec (fun r => (v r : ℝ)))) r :=
        congrFun (congrArg WithLp.ofLp heq) r
      have hLHS : (F i - F j) r = sc * (P i r - P j r) := by
        dsimp only [F]; simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
      have hRHS : ((EuclideanSpace.equiv (Fin d) ℝ).symm (LBasis.mulVec (fun r => (v r : ℝ)))) r =
          sc * ((if r.1 = 0 then (Mc : ℝ) * S else S) * (v r : ℝ)) := by
        show (LBasis.mulVec (fun r => (v r : ℝ))) r = _
        dsimp only [LBasis, L0]
        rw [Matrix.smul_mulVec, Pi.smul_apply, Matrix.mulVec_diagonal, smul_eq_mul]
      rw [hLHS, hRHS] at hr
      exact mul_left_cancel₀ hsc_pos.ne' hr
    let r0 : Fin d := ⟨0, hd⟩
    have hr0 := hP_eq r0
    rw [hP_apply, hP_apply] at hr0
    simp only [r0, ↓reduceIte] at hr0
    let q0 : ℤ := ((idx i).1 : ℤ) - ((idx j).1 : ℤ) - (Mc : ℤ) * v r0
    have hq0_eq : (q0 : ℝ) * S + (ucoord i r0 - ucoord j r0) = 0 := by
      dsimp only [q0]; push_cast; linarith
    have hq0_zero : q0 = 0 := by
      by_contra hne
      have habs : (1 : ℝ) ≤ |(q0 : ℝ)| := by exact_mod_cast Int.one_le_abs hne
      have h1 : |ucoord i r0 - ucoord j r0| < S := by
        rw [abs_lt]; constructor <;> linarith [(hucoord_mem i r0).1, (hucoord_mem i r0).2,
          (hucoord_mem j r0).1, (hucoord_mem j r0).2, hg_pos]
      have h2 : S ≤ |(q0 : ℝ) * S| := by rw [abs_mul, abs_of_pos hS_pos]; nlinarith
      have h3 : (q0 : ℝ) * S = -(ucoord i r0 - ucoord j r0) := by linarith
      rw [h3, abs_neg] at h2; linarith
    have hidx_eq : idx i = idx j := by
      have hi_lt : (idx i).1 < Mc := (idx i).2
      have hj_lt : (idx j).1 < Mc := (idx j).2
      have hdiv : ((idx i).1 : ℤ) - ((idx j).1 : ℤ) = (Mc : ℤ) * v r0 := by linarith
      have hbd1 : -(Mc : ℤ) < ((idx i).1 : ℤ) - ((idx j).1 : ℤ) := by omega
      have hbd2 : ((idx i).1 : ℤ) - ((idx j).1 : ℤ) < (Mc : ℤ) := by omega
      have hv0 : v r0 = 0 := by nlinarith
      rw [hv0, mul_zero] at hdiv
      exact Fin.ext (by omega)
    have hpair_eq : (ki i, zi i) = (ki j, zi j) := congrArg Subtype.val (enum.injective hidx_eq)
    have hki_eq : ki i = ki j := congrArg Prod.fst hpair_eq
    have hzi_eq : zi i = zi j := congrArg Prod.snd hpair_eq
    have hwi_eq : wi i = wi j := by
      ext r
      by_cases hr : r.1 = 0
      · have hr_eq : r = r0 := Fin.ext hr
        subst hr_eq
        have hu_eq : ucoord i r0 = ucoord j r0 := by rw [hq0_zero] at hq0_eq; simp at hq0_eq; linarith
        dsimp only [ucoord] at hu_eq
        rw [hzi_eq] at hu_eq
        exact mul_left_cancel₀ hR_pos.ne' (by linarith)
      · have hpr := hP_eq r
        rw [hP_apply, hP_apply] at hpr
        simp only [hr, ↓reduceIte] at hpr
        have hvr : v r = 0 := by
          by_contra hne
          have habs : (1 : ℝ) ≤ |(v r : ℝ)| := by exact_mod_cast Int.one_le_abs hne
          have h1 : |ucoord i r - ucoord j r| < S := by
            rw [abs_lt]; constructor <;> linarith [(hucoord_mem i r).1, (hucoord_mem i r).2,
              (hucoord_mem j r).1, (hucoord_mem j r).2, hg_pos]
          have h2 : S ≤ |S * (v r : ℝ)| := by rw [abs_mul, abs_of_pos hS_pos]; nlinarith
          have h3 : S * (v r : ℝ) = ucoord i r - ucoord j r := by linarith
          rw [h3] at h2; linarith
        rw [hvr, Int.cast_zero, mul_zero] at hpr
        dsimp only [ucoord] at hpr
        rw [hzi_eq] at hpr
        exact mul_left_cancel₀ hR_pos.ne' (by linarith)
    exact X.2.2 (by rw [← hwi_chart i, ← hwi_chart j, hki_eq, hwi_eq])
  let tN : ℝ := t1 * η ^ (-(2 : ℝ) / (d : ℝ))
  have htN_pos : 0 < tN := by positivity
  have huo_ineq : Λ.thetaSeries tN ≤ periodicGaussianEnergy LBasis F tN :=
    huo N hN LBasis hLBasis_det F hF_inj tN htN_pos
  have hexp_eq : ∀ i j : Fin N, ∀ v : Fin d → ℤ,
      -Real.pi * tN * ‖F i - F j - (EuclideanSpace.equiv (Fin d) ℝ).symm
          (LBasis.mulVec (fun r => (v r : ℝ)))‖ ^ 2 =
        -Real.pi * t1 * ‖P i - P j - (EuclideanSpace.equiv (Fin d) ℝ).symm
          (L0.mulVec (fun r => (v r : ℝ)))‖ ^ 2 := by
    intro i j v
    have hvec : F i - F j - (EuclideanSpace.equiv (Fin d) ℝ).symm (LBasis.mulVec (fun r => (v r : ℝ))) =
        sc • (P i - P j - (EuclideanSpace.equiv (Fin d) ℝ).symm (L0.mulVec (fun r => (v r : ℝ)))) := by
      ext r
      dsimp only [F, LBasis]
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      change sc * P i r - sc * P j r - ((sc • L0).mulVec (fun r => (v r : ℝ))) r =
        sc * (P i r - P j r - (L0.mulVec (fun r => (v r : ℝ))) r)
      rw [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]; ring
    rw [hvec, norm_smul, Real.norm_of_nonneg hsc_pos.le, mul_pow]
    have hsc_canc : tN * sc ^ 2 = t1 := by
      dsimp only [tN, sc]
      rw [show (η ^ ((1 : ℝ) / (d : ℝ))) ^ 2 = (η ^ ((1 : ℝ) / (d : ℝ))) ^ (2 : ℝ) by norm_cast,
        ← Real.rpow_mul hη_pos.le, mul_assoc, ← Real.rpow_add hη_pos,
        show -(2 : ℝ) / (d : ℝ) + 1 / (d : ℝ) * 2 = 0 by ring, Real.rpow_zero, mul_one]
    calc -Real.pi * tN * (sc ^ 2 * ‖P i - P j -
            (EuclideanSpace.equiv (Fin d) ℝ).symm (L0.mulVec (fun r => (v r : ℝ)))‖ ^ 2)
        = -Real.pi * (tN * sc ^ 2) * ‖P i - P j -
            (EuclideanSpace.equiv (Fin d) ℝ).symm (L0.mulVec (fun r => (v r : ℝ)))‖ ^ 2 := by ring
      _ = -Real.pi * t1 * ‖P i - P j -
            (EuclideanSpace.equiv (Fin d) ℝ).symm (L0.mulVec (fun r => (v r : ℝ)))‖ ^ 2 := by rw [hsc_canc]
  have hper_le : periodicGaussianEnergy LBasis F tN ≤
      gaussH M.vol d X.1 t +
      (N : ℝ) * ((1 + 4 * Real.exp (-4 * Real.pi * t1 * g ^ 2)) ^ d - 1) := by
    unfold periodicGaussianEnergy gaussH
    simp_rw [hexp_eq]
    let a_tail : ℝ := 4 * Real.pi * t1 * g ^ 2
    have hpair_le : ∀ i j : Fin N,
        (∑' v : Fin d → ℤ, Real.exp (-Real.pi * t1 *
          ‖P i - P j - (EuclideanSpace.equiv (Fin d) ℝ).symm (L0.mulVec (fun r => (v r : ℝ)))‖ ^ 2)) ≤
        Real.exp (-Real.pi * t * (R * ‖X.1 i - X.1 j‖) ^ 2) +
        ((1 + 4 * Real.exp (-4 * Real.pi * t1 * g ^ 2)) ^ d - 1) := by
      intro i j
      refine padded_box_pair_le hd hMc_pos ht1_pos hh_pos hg_pos ha_ge1
        (idx i) (idx j) (ucoord i) (ucoord j) (hucoord_mem i) (hucoord_mem j)
        (Real.exp_nonneg _) ?_
      intro hsame
      have hpair_eq : (ki i, zi i) = (ki j, zi j) := congrArg Subtype.val (enum.injective hsame)
      have hki_eq : ki i = ki j := congrArg Prod.fst hpair_eq
      have hzi_eq : zi i = zi j := congrArg Prod.snd hpair_eq
      have hu_diff : (EuclideanSpace.equiv (Fin d) ℝ).symm (fun r => ucoord i r - ucoord j r) =
          R • (wi i - wi j) := by
        ext r
        show ucoord i r - ucoord j r = (R • (wi i - wi j)) r
        simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
        dsimp only [ucoord]; rw [hzi_eq]; ring
      have hbi := (atl.chart_biLipschitz (ki i) (wi i) (wi j)
        (fun r => le_trans (hwi_box i r) (by linarith [atl.halfSide_pos (ki i)]))
        (fun r => le_trans (hki_eq ▸ hwi_box j r) (by linarith [atl.halfSide_pos (ki i)]))).2
      rw [hwi_chart i, hki_eq, hwi_chart j] at hbi
      rw [hu_diff, norm_smul, Real.norm_of_nonneg hR_pos.le]
      apply Real.exp_le_exp.mpr
      have h1 : R * ‖X.1 i - X.1 j‖ ≤ (1 + ε) * (R * ‖wi i - wi j‖) := by
        have := mul_le_mul_of_nonneg_left hbi hR_pos.le; linarith
      have hsq : (R * ‖X.1 i - X.1 j‖) ^ 2 ≤ ((1 + ε) * (R * ‖wi i - wi j‖)) ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg hR_pos.le (norm_nonneg _)) h1 2
      have hm := mul_le_mul_of_nonneg_left hsq (mul_nonneg Real.pi_pos.le ht.le)
      dsimp only [t1]
      linarith
    have hsum_le :
        (∑ i : Fin N, ∑ j : Fin N,
          ∑' v : Fin d → ℤ, Real.exp (-Real.pi * t1 *
            ‖P i - P j - (EuclideanSpace.equiv (Fin d) ℝ).symm (L0.mulVec (fun r => (v r : ℝ)))‖ ^ 2)) ≤
        (∑ i : Fin N, ∑ j : Fin N, Real.exp (-Real.pi * t * (R * ‖X.1 i - X.1 j‖) ^ 2)) +
        (N : ℝ) ^ 2 * ((1 + 4 * Real.exp (-4 * Real.pi * t1 * g ^ 2)) ^ d - 1) := by
      calc (∑ i : Fin N, ∑ j : Fin N,
              ∑' v : Fin d → ℤ, Real.exp (-Real.pi * t1 *
                ‖P i - P j - (EuclideanSpace.equiv (Fin d) ℝ).symm (L0.mulVec (fun r => (v r : ℝ)))‖ ^ 2))
          ≤ ∑ i : Fin N, ∑ j : Fin N,
              (Real.exp (-Real.pi * t * (R * ‖X.1 i - X.1 j‖) ^ 2) +
                ((1 + 4 * Real.exp (-4 * Real.pi * t1 * g ^ 2)) ^ d - 1)) :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpair_le i j
        _ = (∑ i : Fin N, ∑ j : Fin N, Real.exp (-Real.pi * t * (R * ‖X.1 i - X.1 j‖) ^ 2)) +
            (N : ℝ) ^ 2 * ((1 + 4 * Real.exp (-4 * Real.pi * t1 * g ^ 2)) ^ d - 1) := by
            simp_rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul]
            ring
    have hmul := mul_le_mul_of_nonneg_left hsum_le (by positivity : (0 : ℝ) ≤ 1 / (N : ℝ))
    have hN_canc : (1 / (N : ℝ)) * ((N : ℝ) ^ 2 * ((1 + 4 * Real.exp (-4 * Real.pi * t1 * g ^ 2)) ^ d - 1)) =
        (N : ℝ) * ((1 + 4 * Real.exp (-4 * Real.pi * t1 * g ^ 2)) ^ d - 1) := by
      field_simp [hN_real_pos.ne']
    have hdist := mul_add (1 / (N : ℝ))
      (∑ i : Fin N, ∑ j : Fin N, Real.exp (-Real.pi * t * (R * ‖X.1 i - X.1 j‖) ^ 2))
      ((N : ℝ) ^ 2 * ((1 + 4 * Real.exp (-4 * Real.pi * t1 * g ^ 2)) ^ d - 1))
    rw [hdist, hN_canc] at hmul
    exact hmul
  exact le_trans huo_ineq hper_le

/-- Proposition 3.1 (Universal Gaussian periodization lower bound):
for any magic lattice `Λ` obeying `GaussianUniversalOptimality Λ`, any sequence `(X_N)` on `M`,
and any `t > 0`, `liminf_{N → ∞} H_N(t) ≥ Θ_Λ(t)`. -/
lemma gaussH_universal_liminf_ge {d m : ℕ} (Λ : UnitLattice d) (M : HomogeneousManifold d m)
    (hmag : IsMagicLattice d Λ) (huo : GaussianUniversalOptimality Λ)
    (X : ∀ N : ℕ, Config M.carrier N) {t : ℝ} (ht : 0 < t) :
    ∀ ε_tol : ℝ, 0 < ε_tol →
      ∀ᶠ N : ℕ in atTop, Λ.thetaSeries t - ε_tol ≤ gaussH M.vol d (X N).1 t := by
  have hd : 2 ≤ d := two_le_of_isMagicLattice hmag
  have hd_pos : 0 < d := by omega
  intro ε_tol hε_tol
  have hcont_t : ContinuousAt Λ.thetaSeries t :=
    (unitLattice_theta_continuousOn Λ).continuousAt (Ioi_mem_nhds ht)
  have hlim_eps : Tendsto (fun ε : ℝ => Λ.thetaSeries (t * (1 + ε) ^ 2)) (𝓝 0) (nhds (Λ.thetaSeries t)) := by
    have h1 : Tendsto (fun ε : ℝ => t * (1 + ε) ^ 2) (𝓝 0) (nhds t) := by
      have hc : Continuous (fun ε : ℝ => t * (1 + ε) ^ 2) := by fun_prop
      simpa only [add_zero, one_pow, mul_one] using hc.tendsto 0
    exact hcont_t.tendsto.comp h1
  obtain ⟨δ_e, hδ_e_pos, hδ_e⟩ := Metric.eventually_nhds_iff.mp
    (hlim_eps.eventually (lt_mem_nhds (by linarith : Λ.thetaSeries t - ε_tol / 3 < Λ.thetaSeries t)))
  let ε : ℝ := min (1 / 4) (δ_e / 2)
  have hε0 : 0 < ε := by positivity
  have hε1 : ε < 1 / 2 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have htheta_eps : Λ.thetaSeries t - ε_tol / 3 < Λ.thetaSeries (t * (1 + ε) ^ 2) := by
    apply hδ_e
    rw [Real.dist_eq, sub_zero, abs_of_pos hε0]
    exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ_e_pos)
  let atl := M.atlas ε hε0 hε1
  have hfin_ne : (Finset.univ : Finset (Fin atl.numCharts)).Nonempty :=
    ⟨⟨0, atl.numCharts_pos⟩, Finset.mem_univ _⟩
  let a_min : ℝ := (Finset.univ.image atl.halfSide).min' (hfin_ne.image _)
  have ha_min_pos : 0 < a_min := by
    obtain ⟨k, _, hk⟩ := Finset.mem_image.mp (Finset.min'_mem (Finset.univ.image atl.halfSide) (hfin_ne.image _))
    dsimp only [a_min]; rw [← hk]; exact atl.halfSide_pos k
  have ha_min_le : ∀ k : Fin atl.numCharts, a_min ≤ atl.halfSide k := fun k =>
    Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))
  let t1 : ℝ := t * (1 + ε) ^ 2
  have ht1_pos : 0 < t1 := by positivity
  have hcont_t1 : ContinuousAt Λ.thetaSeries t1 :=
    (unitLattice_theta_continuousOn Λ).continuousAt (Ioi_mem_nhds ht1_pos)
  have hlim_eta : Tendsto (fun η : ℝ => Λ.thetaSeries (t1 * η ^ (-(2 : ℝ) / (d : ℝ))))
      (𝓝 1) (nhds (Λ.thetaSeries t1)) := by
    have h1 : Tendsto (fun η : ℝ => t1 * η ^ (-(2 : ℝ) / (d : ℝ))) (𝓝 1) (nhds t1) := by
      have hc : ContinuousAt (fun η : ℝ => t1 * η ^ (-(2 : ℝ) / (d : ℝ))) 1 :=
        continuousAt_const.mul (continuousAt_id.rpow continuousAt_const (Or.inl one_ne_zero))
      simpa only [Real.one_rpow, mul_one] using hc.tendsto
    exact hcont_t1.tendsto.comp h1
  obtain ⟨δ_eta, hδ_eta_pos, hδ_eta⟩ := Metric.eventually_nhds_iff.mp
    (hlim_eta.eventually (lt_mem_nhds (by linarith : Λ.thetaSeries t1 - ε_tol / 3 < Λ.thetaSeries t1)))
  have hR_top : Tendsto (fun N : ℕ => microScale M.vol d N) atTop atTop :=
    (tendsto_rpow_atTop (one_div_pos.mpr (Nat.cast_pos.mpr hd_pos))).comp
      (tendsto_natCast_atTop_atTop.atTop_div_const M.vol_pos)
  let C_seam : ℝ := (atl.numCharts : ℝ) * atl.seamConst * (1 + ε) * Real.sqrt (d : ℝ) / M.vol
  have hlog_div_sqrt : Tendsto (fun R : ℝ => Real.log R / Real.sqrt R) atTop (nhds 0) := by
    refine squeeze_zero' (g := fun R : ℝ => 4 / R ^ (1 / 4 : ℝ)) ?_ ?_
      (tendsto_const_nhds.div_atTop (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)))
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
      exact div_nonneg (Real.log_nonneg hR) (Real.sqrt_nonneg R)
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
      have hR0 : 0 < R := lt_of_lt_of_le zero_lt_one hR
      have hlog : Real.log R ≤ 4 * R ^ (1 / 4 : ℝ) := by
        have h1 : Real.log R = 4 * Real.log (R ^ (1 / 4 : ℝ)) := by rw [Real.log_rpow hR0]; ring
        rw [h1]
        have h2 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hR0 (1 / 4 : ℝ))
        linarith
      rw [Real.sqrt_eq_rpow]
      calc Real.log R / R ^ (1 / 2 : ℝ)
          ≤ (4 * R ^ (1 / 4 : ℝ)) / R ^ (1 / 2 : ℝ) := div_le_div_of_nonneg_right hlog (Real.rpow_nonneg hR0.le _)
        _ = 4 / R ^ (1 / 4 : ℝ) := by
            have hhalf : R ^ (1 / 2 : ℝ) = R ^ (1 / 4 : ℝ) * R ^ (1 / 4 : ℝ) := by
              rw [← Real.rpow_add hR0]; congr 1; norm_num
            rw [hhalf, mul_div_mul_right _ _ (Real.rpow_pos_of_pos hR0 _).ne']
  have hsqrt_top : Tendsto (fun N : ℕ => Real.sqrt (microScale M.vol d N)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp hR_top
  have heta_lo_lim : Tendsto (fun N : ℕ =>
      (1 + C_seam / Real.sqrt (microScale M.vol d N))⁻¹ *
        (1 + 2 * Real.log (microScale M.vol d N) / Real.sqrt (microScale M.vol d N)) ^ (-(d : ℤ)))
      atTop (nhds 1) := by
    have h1 : Tendsto (fun N : ℕ => (1 + C_seam / Real.sqrt (microScale M.vol d N))⁻¹) atTop (nhds 1) := by
      have ha : Tendsto (fun N : ℕ => 1 + C_seam / Real.sqrt (microScale M.vol d N)) atTop (nhds (1 + 0)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hsqrt_top)
      rw [add_zero] at ha
      simpa only [inv_one] using ha.inv₀ one_ne_zero
    have h2 : Tendsto (fun N : ℕ =>
        (1 + 2 * Real.log (microScale M.vol d N) / Real.sqrt (microScale M.vol d N)) ^ (-(d : ℤ)))
        atTop (nhds 1) := by
      have ha : Tendsto (fun N : ℕ =>
          1 + 2 * Real.log (microScale M.vol d N) / Real.sqrt (microScale M.vol d N)) atTop (nhds 1) := by
        have hb : Tendsto (fun N : ℕ => 2 * (Real.log (microScale M.vol d N) / Real.sqrt (microScale M.vol d N)))
            atTop (nhds (2 * 0)) := (hlog_div_sqrt.comp hR_top).const_mul 2
        have hc := tendsto_const_nhds (x := (1 : ℝ)).add hb
        rw [mul_zero, add_zero] at hc
        exact hc.congr fun N => by ring
      simpa only [one_zpow] using ha.zpow₀ (-(d : ℤ)) (Or.inl one_ne_zero)
    simpa only [mul_one] using h1.mul h2
  have htail_lim : Tendsto (fun N : ℕ =>
      (N : ℝ) * ((1 + 4 * Real.exp (-4 * Real.pi * t1 * (Real.log (microScale M.vol d N)) ^ 2)) ^ d - 1))
      atTop (nhds 0) := by
    have hlog_top : Tendsto (fun N : ℕ => Real.log (microScale M.vol d N)) atTop atTop :=
      Real.tendsto_log_atTop.comp hR_top
    have hbound : ∀ᶠ N : ℕ in atTop,
        0 ≤ (N : ℝ) * ((1 + 4 * Real.exp (-4 * Real.pi * t1 * (Real.log (microScale M.vol d N)) ^ 2)) ^ d - 1) ∧
        (N : ℝ) * ((1 + 4 * Real.exp (-4 * Real.pi * t1 * (Real.log (microScale M.vol d N)) ^ 2)) ^ d - 1) ≤
          (4 * M.vol * (2 : ℝ) ^ d) / microScale M.vol d N := by
      filter_upwards [eventually_ge_atTop 2, hR_top.eventually (eventually_gt_atTop (1 : ℝ)),
        hlog_top.eventually (eventually_ge_atTop (max (((d : ℝ) + 1) / (4 * Real.pi * t1))
          (Real.sqrt (Real.log 4 / (4 * Real.pi * t1)) + 1)))] with N hN hR1 hlog
      have hN_pos : 0 < N := by omega
      have hR0 : 0 < microScale M.vol d N := lt_trans zero_lt_one hR1
      let R : ℝ := microScale M.vol d N
      let u : ℝ := 4 * Real.exp (-4 * Real.pi * t1 * (Real.log R) ^ 2)
      have hu_nn : 0 ≤ u := by positivity
      refine ⟨mul_nonneg (Nat.cast_nonneg N) (sub_nonneg.mpr (one_le_pow₀ (by linarith))), ?_⟩
      have hlog_ge1 : ((d : ℝ) + 1) / (4 * Real.pi * t1) ≤ Real.log R := le_trans (le_max_left _ _) hlog
      have hlog_pos : 0 < Real.log R := Real.log_pos hR1
      have hquad : ((d : ℝ) + 1) * Real.log R ≤ 4 * Real.pi * t1 * (Real.log R) ^ 2 := by
        have h1 : (d : ℝ) + 1 ≤ 4 * Real.pi * t1 * Real.log R := by
          have := (div_le_iff₀ (by positivity : 0 < 4 * Real.pi * t1)).mp hlog_ge1; linarith
        nlinarith
      have hexp_le : Real.exp (-4 * Real.pi * t1 * (Real.log R) ^ 2) ≤ R ^ (-((d : ℝ) + 1)) := by
        rw [Real.rpow_def_of_pos hR0]
        apply Real.exp_le_exp.mpr
        linarith
      have hu_le1 : u ≤ 1 := by
        have hlog_ge2 : Real.sqrt (Real.log 4 / (4 * Real.pi * t1)) + 1 ≤ Real.log R :=
          le_trans (le_max_right _ _) hlog
        have hsq_ge : Real.log 4 / (4 * Real.pi * t1) ≤ (Real.log R) ^ 2 := by
          have hs_nn : 0 ≤ Real.sqrt (Real.log 4 / (4 * Real.pi * t1)) := Real.sqrt_nonneg _
          have h1 : Real.sqrt (Real.log 4 / (4 * Real.pi * t1)) ≤ Real.log R := by linarith
          have h2 : (Real.sqrt (Real.log 4 / (4 * Real.pi * t1))) ^ 2 ≤ (Real.log R) ^ 2 := by nlinarith
          rwa [Real.sq_sqrt (div_nonneg (Real.log_nonneg (by norm_num)) (by positivity))] at h2
        have hlog4 : Real.log 4 ≤ 4 * Real.pi * t1 * (Real.log R) ^ 2 := by
          have h1 := (div_le_iff₀ (by positivity : 0 < 4 * Real.pi * t1)).mp hsq_ge; linarith
        dsimp only [u]
        have h4 : (4 : ℝ) = Real.exp (Real.log 4) := (Real.exp_log (by norm_num)).symm
        calc 4 * Real.exp (-4 * Real.pi * t1 * (Real.log R) ^ 2)
            = Real.exp (Real.log 4) * Real.exp (-4 * Real.pi * t1 * (Real.log R) ^ 2) := by rw [← h4]
          _ = Real.exp (Real.log 4 + -4 * Real.pi * t1 * (Real.log R) ^ 2) := (Real.exp_add _ _).symm
          _ ≤ 1 := by
              have hneg : -4 * Real.pi * t1 * (Real.log R) ^ 2 = -(4 * Real.pi * t1 * (Real.log R) ^ 2) := by ring
              exact Real.exp_le_one_iff.mpr (by linarith)
      have hbin : ∀ k : ℕ, (1 + u) ^ k - 1 ≤ ((2 : ℝ) ^ k - 1) * u := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          have h1u_le2 : 1 + u ≤ 2 := by linarith
          have hmul := mul_le_mul h1u_le2 ih (sub_nonneg.mpr (one_le_pow₀ (by linarith))) zero_le_two
          have hpow : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := by ring
          calc (1 + u) ^ (k + 1) - 1
              = (1 + u) * ((1 + u) ^ k - 1) + u := by ring
            _ ≤ 2 * (((2 : ℝ) ^ k - 1) * u) + u := by linarith
            _ = ((2 : ℝ) ^ (k + 1) - 1) * u := by rw [hpow]; ring
      have hbin_d : (1 + u) ^ d - 1 ≤ (2 : ℝ) ^ d * u := by
        have := hbin d; nlinarith [hu_nn]
      have hN_eq : (N : ℝ) = M.vol * R ^ (d : ℝ) := by
        have := microScale_rpow_d M.vol_pos hd_pos hN_pos
        dsimp only [R]; field_simp [M.vol_pos.ne'] at this ⊢; linarith
      calc (N : ℝ) * ((1 + u) ^ d - 1)
          ≤ (M.vol * R ^ (d : ℝ)) * ((2 : ℝ) ^ d * (4 * R ^ (-((d : ℝ) + 1)))) := by
            rw [hN_eq]
            refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg M.vol_pos.le (Real.rpow_nonneg hR0.le _))
            exact le_trans hbin_d (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hexp_le (by norm_num)) (by positivity))
        _ = (4 * M.vol * (2 : ℝ) ^ d) * (R ^ (d : ℝ) * R ^ (-((d : ℝ) + 1))) := by ring
        _ = (4 * M.vol * (2 : ℝ) ^ d) / R := by
            rw [← Real.rpow_add hR0, show (d : ℝ) + -((d : ℝ) + 1) = -1 by ring,
              Real.rpow_neg_one, div_eq_mul_inv]
    exact squeeze_zero' (hbound.mono fun _ h => h.1) (hbound.mono fun _ h => h.2)
      (tendsto_const_nhds.div_atTop hR_top)
  filter_upwards [eventually_ge_atTop 2,
    hR_top.eventually (eventually_gt_atTop (max 100 (Real.exp 2))),
    hsqrt_top.eventually (eventually_gt_atTop (2 / a_min)),
    heta_lo_lim.eventually (Metric.ball_mem_nhds (1 : ℝ) hδ_eta_pos),
    htail_lim.eventually (Iio_mem_nhds (by linarith : (0 : ℝ) < ε_tol / 3)),
    (Real.tendsto_log_atTop.comp hR_top).eventually
      (eventually_ge_atTop (Real.sqrt (1 / (4 * Real.pi * t1)) + 1))] with
    N hN hR_big hsqrt_big heta_close htail_small hlog_big
  have hN_pos : 0 < N := by omega
  let R : ℝ := microScale M.vol d N
  have hR_pos : 0 < R := lt_trans (by norm_num : (0 : ℝ) < 100) (lt_of_le_of_lt (le_max_left _ _) hR_big)
  let h : ℝ := Real.sqrt R
  let g : ℝ := Real.log R
  have hh_pos : 0 < h := Real.sqrt_pos.mpr hR_pos
  have hg_pos : 0 < g := by
    have : 2 < g := by
      dsimp only [g]; rw [← Real.log_exp 2]
      exact Real.log_lt_log (Real.exp_pos 2) (lt_of_le_of_lt (le_max_right _ _) hR_big)
    linarith
  have hhr_lt : ∀ k : Fin atl.numCharts, h / R < atl.halfSide k := by
    intro k
    have h1 : h / R = 1 / h := by
      dsimp only [h]; rw [div_eq_div_iff hR_pos.ne' hh_pos.ne', one_mul, Real.mul_self_sqrt hR_pos.le]
    rw [h1, one_div]
    have h2 : 1 / a_min < h := lt_trans (div_lt_div_of_pos_right (by norm_num) ha_min_pos) hsqrt_big
    rw [one_div] at h2
    exact lt_of_lt_of_le ((inv_lt_comm₀ hh_pos ha_min_pos).mpr h2) (ha_min_le k)
  obtain ⟨cQ, hiff, hcQ_pos, hMc_lo, hMc_hi_raw⟩ :=
    retained_cubes_volume_bounds M hd_pos hN_pos hε0 atl hh_pos hhr_lt
  have hMc_hi : (cQ.card : ℝ) * h ^ d ≤ (N : ℝ) + C_seam * ((N : ℝ) / h) := by
    have hhR : h / R = 1 / h := by
      dsimp only [h]; rw [div_eq_div_iff hR_pos.ne' hh_pos.ne', one_mul, Real.mul_self_sqrt hR_pos.le]
    have hrew : (N : ℝ) * (h / R) = (N : ℝ) / h := by rw [hhR, mul_one_div]
    rwa [hrew] at hMc_hi_raw
  have ha_ge1 : 1 ≤ 4 * Real.pi * t1 * g ^ 2 := by
    have hlog_big' : Real.sqrt (1 / (4 * Real.pi * t1)) + 1 ≤ g := hlog_big
    have h1 : Real.sqrt (1 / (4 * Real.pi * t1)) ≤ g := by linarith
    have h2 : 1 / (4 * Real.pi * t1) ≤ g ^ 2 := by
      have := mul_le_mul h1 h1 (Real.sqrt_nonneg _) (le_trans (Real.sqrt_nonneg _) h1)
      rw [Real.mul_self_sqrt (by positivity)] at this; linarith
    have h3 := (div_le_iff₀ (by positivity : 0 < 4 * Real.pi * t1)).mp h2
    linarith
  have hper := padded_box_periodic_bound Λ M hd_pos hN_pos huo ht hε0 hh_pos hg_pos ha_ge1
    atl cQ hcQ_pos hiff (X N)
  let S : ℝ := h + 2 * g
  let η : ℝ := (N : ℝ) / ((cQ.card : ℝ) * S ^ d)
  have hη_le1 : η ≤ 1 := by
    dsimp only [η]
    rw [div_le_one (by positivity)]
    have hh_le_S : h ^ d ≤ S ^ d := pow_le_pow_left₀ hh_pos.le (by dsimp only [S]; linarith) d
    exact le_trans hMc_lo (mul_le_mul_of_nonneg_left hh_le_S (Nat.cast_nonneg _))
  have hη_lo : (1 + C_seam / h)⁻¹ * (1 + 2 * g / h) ^ (-(d : ℤ)) ≤ η := by
    dsimp only [η]
    have hS_fac : S = h * (1 + 2 * g / h) := by dsimp only [S]; field_simp [hh_pos.ne']
    have hMcS : (cQ.card : ℝ) * S ^ d ≤ (N : ℝ) * (1 + C_seam / h) * (1 + 2 * g / h) ^ d := by
      rw [hS_fac, mul_pow]
      have h1 : (cQ.card : ℝ) * h ^ d ≤ (N : ℝ) * (1 + C_seam / h) := by
        have : (N : ℝ) + C_seam * ((N : ℝ) / h) = (N : ℝ) * (1 + C_seam / h) := by ring
        linarith
      calc (cQ.card : ℝ) * (h ^ d * (1 + 2 * g / h) ^ d)
          = ((cQ.card : ℝ) * h ^ d) * (1 + 2 * g / h) ^ d := by ring
        _ ≤ ((N : ℝ) * (1 + C_seam / h)) * (1 + 2 * g / h) ^ d :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
    rw [zpow_neg, zpow_natCast, ← mul_inv]
    have hC_nn : 0 ≤ C_seam :=
      div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) atl.seamConst_pos.le)
        (by linarith)) (Real.sqrt_nonneg _)) M.vol_pos.le
    have hpos1 : 0 < (1 + C_seam / h) * (1 + 2 * g / h) ^ d :=
      mul_pos (by linarith [div_nonneg hC_nn hh_pos.le])
        (pow_pos (by linarith [div_nonneg (mul_nonneg zero_le_two hg_pos.le) hh_pos.le]) d)
    have hpos2 : 0 < (cQ.card : ℝ) * S ^ d :=
      mul_pos (Nat.cast_pos.mpr hcQ_pos) (pow_pos (by dsimp only [S]; linarith) d)
    rw [inv_eq_one_div, div_le_div_iff₀ hpos1 hpos2]
    linarith
  have hη_in_ball : η ∈ Metric.ball (1 : ℝ) δ_eta := by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (by linarith)]
    have hlo_ball : |(1 + C_seam / h)⁻¹ * (1 + 2 * g / h) ^ (-(d : ℤ)) - 1| < δ_eta := by
      simpa [Metric.mem_ball, Real.dist_eq, h, g, R] using heta_close
    linarith [(abs_lt.mp hlo_ball).1]
  have htheta_eta := hδ_eta hη_in_ball
  have htail_lt : (N : ℝ) * ((1 + 4 * Real.exp (-4 * Real.pi * t1 * g ^ 2)) ^ d - 1) < ε_tol / 3 :=
    htail_small
  linarith [htheta_eps, htheta_eta, hper, htail_lt]

end SphericalCrystallization
