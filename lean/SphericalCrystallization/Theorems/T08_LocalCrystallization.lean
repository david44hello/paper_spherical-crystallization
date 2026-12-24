-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SphericalCrystallization.Theorems.T08_FullLattice

/-! # Local crystallization (Lemma 5.6 and Theorem 5.7) -/

@[expose] public section

namespace SphericalCrystallization

open scoped BigOperators Topology ENNReal Matrix Classical
open MeasureTheory Filter

/-! ### Lattice geometry and non-shell radii helpers -/

private lemma euc_symm_apply {n : ℕ} (f : Fin n → ℝ) (i : Fin n) :
    ((EuclideanSpace.equiv (Fin n) ℝ).symm f).ofLp i = f i := rfl

lemma isMagicLattice_two_le {d : ℕ} {Λ : UnitLattice d} (hmag : IsMagicLattice d Λ) :
    2 ≤ d := by
  match d, Λ, hmag with
  | 2, _, _ => decide
  | 8, _, _ => decide
  | 24, _, _ => decide

lemma evenScale_pos (d : ℕ) : 0 < evenScale d := by
  unfold evenScale
  split_ifs
  · positivity
  · norm_num

lemma unitLattice_basis_det_ne_zero {d : ℕ} (Λ : UnitLattice d) : Λ.basis.det ≠ 0 := by
  intro h0
  have h1 := Λ.det_abs_one
  rw [h0, abs_zero] at h1
  norm_num at h1

lemma unitLattice_point_add {d : ℕ} (Λ : UnitLattice d) (n₁ n₂ : Fin d → ℤ) :
    Λ.point (n₁ + n₂) = Λ.point n₁ + Λ.point n₂ := by
  ext i
  simp only [UnitLattice.point, euc_symm_apply, PiLp.add_apply, Pi.add_apply, Int.cast_add,
    Matrix.mulVec, dotProduct, mul_add, Finset.sum_add_distrib]

lemma unitLattice_point_sub {d : ℕ} (Λ : UnitLattice d) (n₁ n₂ : Fin d → ℤ) :
    Λ.point (n₁ - n₂) = Λ.point n₁ - Λ.point n₂ := by
  ext i
  simp only [UnitLattice.point, euc_symm_apply, PiLp.sub_apply, Pi.sub_apply, Int.cast_sub,
    Matrix.mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib]

lemma unitLattice_point_injective {d : ℕ} (Λ : UnitLattice d) : Function.Injective Λ.point := by
  intro n₁ n₂ h
  rcases unitLattice_rmin Λ with ⟨r_min, hr_pos, hr_min⟩
  by_contra hne
  have hsub : n₁ - n₂ ≠ 0 := sub_ne_zero.mpr hne
  have hge := hr_min (n₁ - n₂) hsub
  rw [unitLattice_point_sub, h, sub_self, norm_zero] at hge
  linarith

/-- Covering radius of a unit-covolume lattice: every shifted rotated copy `u₀ + O Λ` meets
`B(0, b_Λ)`. -/
lemma unitLattice_covering_radius {d : ℕ} (Λ : UnitLattice d) :
    ∃ b_Λ : ℝ, 0 < b_Λ ∧
      ∀ (u₀ : Euc d) (O : Euc d ≃ₗᵢ[ℝ] Euc d),
        ∃ n₀ : Fin d → ℤ, ‖u₀ + O (Λ.point n₀)‖ < b_Λ := by
  let b_Λ : ℝ := (∑ j : Fin d, ‖Λ.point (Pi.single j 1)‖) + 1
  refine ⟨b_Λ, by positivity, fun u₀ O => ?_⟩
  have hdet : Λ.basis.det ≠ 0 := unitLattice_basis_det_ne_zero Λ
  let w : Euc d := - O.symm u₀
  let c : Fin d → ℝ := Λ.basis⁻¹.mulVec (fun i => w.ofLp i)
  let n₀ : Fin d → ℤ := fun j => ⌊c j⌋
  refine ⟨n₀, ?_⟩
  have hinv : Λ.basis.mulVec c = fun i => w.ofLp i := by
    have hmul : Λ.basis * Λ.basis⁻¹ = 1 := Matrix.mul_nonsing_inv Λ.basis (isUnit_iff_ne_zero.mpr hdet)
    dsimp only [c]
    rw [Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]
  have hdiff_eq : w - Λ.point n₀ = ∑ j : Fin d, (c j - (n₀ j : ℝ)) • Λ.point (Pi.single j 1) := by
    ext i
    have hw_i : w.ofLp i = ∑ j : Fin d, Λ.basis i j * c j := by
      have := congr_fun hinv i
      simpa [Matrix.mulVec, dotProduct] using this.symm
    have hpt_i : (Λ.point n₀).ofLp i = ∑ j : Fin d, Λ.basis i j * (n₀ j : ℝ) := by
      simp [UnitLattice.point, Matrix.mulVec, dotProduct]
    have hcol_i : ∀ j : Fin d, (Λ.point (Pi.single j 1)).ofLp i = Λ.basis i j := fun j => by
      simp [UnitLattice.point, Matrix.mulVec, dotProduct, Pi.single_apply]
    have hrhs : (∑ j : Fin d, (c j - (n₀ j : ℝ)) • Λ.point (Pi.single j 1)).ofLp i =
        ∑ j : Fin d, (c j - (n₀ j : ℝ)) * (Λ.point (Pi.single j 1)).ofLp i := by
      change (EuclideanSpace.equiv (Fin d) ℝ (∑ j : Fin d, (c j - (n₀ j : ℝ)) • Λ.point (Pi.single j 1))) i = _
      rw [map_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, Pi.smul_apply, smul_eq_mul]
      rfl
    rw [PiLp.sub_apply, hw_i, hpt_i, hrhs, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hcol_i j]
    ring
  have hnorm_eq : ‖u₀ + O (Λ.point n₀)‖ = ‖w - Λ.point n₀‖ := by
    calc ‖u₀ + O (Λ.point n₀)‖
        = ‖O (O.symm u₀ + Λ.point n₀)‖ := by simp [map_add]
      _ = ‖O.symm u₀ + Λ.point n₀‖ := O.norm_map _
      _ = ‖-(w - Λ.point n₀)‖ := by dsimp [w]; abel_nf
      _ = ‖w - Λ.point n₀‖ := norm_neg _
  rw [hnorm_eq, hdiff_eq]
  have htri : ‖∑ j : Fin d, (c j - (n₀ j : ℝ)) • Λ.point (Pi.single j 1)‖ ≤
      ∑ j : Fin d, ‖(c j - (n₀ j : ℝ)) • Λ.point (Pi.single j 1)‖ := norm_sum_le _ _
  have hterm : ∀ j : Fin d, ‖(c j - (n₀ j : ℝ)) • Λ.point (Pi.single j 1)‖ ≤
      ‖Λ.point (Pi.single j 1)‖ := fun j => by
    rw [norm_smul, Real.norm_eq_abs]
    have h0 : 0 ≤ c j - (n₀ j : ℝ) := sub_nonneg.mpr (Int.floor_le (c j))
    have h1 : c j - (n₀ j : ℝ) < 1 := sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one (c j))
    rw [abs_of_nonneg h0]
    exact mul_le_of_le_one_left (norm_nonneg _) h1.le
  calc ‖∑ j : Fin d, (c j - (n₀ j : ℝ)) • Λ.point (Pi.single j 1)‖
      ≤ ∑ j : Fin d, ‖Λ.point (Pi.single j 1)‖ := htri.trans (Finset.sum_le_sum fun j _ => hterm j)
    _ < b_Λ := by dsimp [b_Λ]; linarith

/-- Every closed ball contains only finitely many integer coordinates of a `UnitLattice d`. -/
lemma unitLattice_ball_finite {d : ℕ} (Λ : UnitLattice d) (T : ℝ) :
    { n : Fin d → ℤ | ‖Λ.point n‖ ≤ T }.Finite := by
  have hdet : Λ.basis.det ≠ 0 := unitLattice_basis_det_ne_zero Λ
  let Binv : Matrix (Fin d) (Fin d) ℝ := Λ.basis⁻¹
  let C : ℝ := (∑ i : Fin d, ∑ j : Fin d, |Binv i j|) + 1
  let M : ℤ := ⌈C * max T 0⌉
  have hsub : { n : Fin d → ℤ | ‖Λ.point n‖ ≤ T } ⊆
      ((Fintype.piFinset fun _ : Fin d => Finset.Icc (-M) M) : Set (Fin d → ℤ)) := by
    intro n hn
    rw [Finset.mem_coe, Fintype.mem_piFinset]
    intro j
    rw [Finset.mem_Icc]
    have hmul : Binv * Λ.basis = 1 := Matrix.nonsing_inv_mul Λ.basis (isUnit_iff_ne_zero.mpr hdet)
    have hrec : (n j : ℝ) = ∑ k : Fin d, Binv j k * (Λ.point n).ofLp k := by
      have h1 : Binv.mulVec (Λ.basis.mulVec (fun i => (n i : ℝ))) = fun i => (n i : ℝ) := by
        rw [Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]
      have h2 := congr_fun h1 j
      simpa [UnitLattice.point, euc_symm_apply, Matrix.mulVec, dotProduct] using h2.symm
    have habs : |(n j : ℝ)| ≤ C * max T 0 := by
      rw [hrec]
      calc |∑ k : Fin d, Binv j k * (Λ.point n).ofLp k|
          ≤ ∑ k : Fin d, |Binv j k * (Λ.point n).ofLp k| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ k : Fin d, |Binv j k| * |(Λ.point n).ofLp k| := by simp_rw [abs_mul]
        _ ≤ ∑ k : Fin d, |Binv j k| * ‖Λ.point n‖ := Finset.sum_le_sum fun k _ =>
            mul_le_mul_of_nonneg_left (PiLp.norm_apply_le (Λ.point n) k) (abs_nonneg _)
        _ = (∑ k : Fin d, |Binv j k|) * ‖Λ.point n‖ := (Finset.sum_mul _ _ _).symm
        _ ≤ C * max T 0 := by
            have hsum_le : ∑ k : Fin d, |Binv j k| ≤ C := by
              have hle : ∑ k : Fin d, |Binv j k| ≤ ∑ i : Fin d, ∑ k : Fin d, |Binv i k| :=
                Finset.single_le_sum (f := fun i : Fin d => ∑ k : Fin d, |Binv i k|)
                  (fun i _ => Finset.sum_nonneg fun k _ => abs_nonneg _) (Finset.mem_univ j)
              dsimp [C]; linarith
            exact mul_le_mul hsum_le (hn.trans (le_max_left T 0)) (norm_nonneg _) (by positivity)
    have hleM : |(n j : ℝ)| ≤ (M : ℝ) := habs.trans (Int.le_ceil _)
    rw [abs_le] at hleM
    exact ⟨by exact_mod_cast hleM.1, by exact_mod_cast hleM.2⟩
  exact (Finset.finite_toSet _).subset hsub

/-- For any magic lattice `Λ`, the scaled odd-integer square roots `√(2k + 1) / evenScale d`
never lie in `Λ.shellRadii`. -/
lemma magic_odd_not_mem_shellRadii {d : ℕ} {Λ : UnitLattice d} (hmag : IsMagicLattice d Λ) (k : ℕ) :
    Real.sqrt (2 * (k : ℝ) + 1) / evenScale d ∉ Λ.shellRadii := by
  rintro ⟨n, _, hr⟩
  rcases magic_even_integral hmag n with ⟨m, hm⟩
  have hsc : 0 < evenScale d := evenScale_pos d
  have hsq : ‖evenScale d • Λ.point n‖ ^ 2 = 2 * (k : ℝ) + 1 := by
    rw [norm_smul, Real.norm_of_nonneg hsc.le, mul_pow, ← hr]
    have hmul : evenScale d * (Real.sqrt (2 * (k : ℝ) + 1) / evenScale d) =
        Real.sqrt (2 * (k : ℝ) + 1) := mul_div_cancel₀ _ hsc.ne'
    calc (evenScale d) ^ 2 * (Real.sqrt (2 * (k : ℝ) + 1) / evenScale d) ^ 2
        = (evenScale d * (Real.sqrt (2 * (k : ℝ) + 1) / evenScale d)) ^ 2 := by ring
      _ = (Real.sqrt (2 * (k : ℝ) + 1)) ^ 2 := by rw [hmul]
      _ = 2 * (k : ℝ) + 1 := Real.sq_sqrt (by positivity)
  have heq : (2 * m : ℝ) = ((2 * (k : ℤ) + 1 : ℤ) : ℝ) := by
    push_cast
    linarith [hm, hsq]
  have hint : 2 * m = 2 * (k : ℤ) + 1 := by exact_mod_cast heq
  omega

lemma microScale_tendsto_atTop {A : ℝ} {d : ℕ} (hA : 0 < A) (hd : 1 ≤ d) :
    Tendsto (fun N : ℕ => microScale A d N) atTop atTop := by
  unfold microScale
  have hexp : 0 < (1 : ℝ) / (d : ℝ) := div_pos zero_lt_one (Nat.cast_pos.mpr hd)
  exact (tendsto_rpow_atTop hexp).comp (tendsto_natCast_atTop_atTop.atTop_div_const hA)

/-! ### Open crystallization set `W_good` / `W_all` in `Cfg d` -/

/-- The pair condition "`y₁ ≠ ∞` and (`y₂ = ∞` or `R < ‖stereoInv y₂ - stereoInv y₁‖`)" is open
in `SpherePt d × SpherePt d`. -/
lemma isOpen_farPair {d : ℕ} (R : ℝ) :
    IsOpen { p : SpherePt d × SpherePt d |
      p.1 ≠ northPole d ∧ (p.2 = northPole d ∨ R < ‖stereoInv p.2 - stereoInv p.1‖) } := by
  rw [isOpen_iff_mem_nhds]
  rintro ⟨y₁, y₂⟩ ⟨hy₁, h₂⟩
  have hU₁ : IsOpen { y : SpherePt d | y ≠ northPole d } := isOpen_ne
  by_cases hy₂ : y₂ = northPole d
  · subst hy₂
    let r₁ : ℝ := ‖stereoInv y₁‖ + 1
    let r₂ : ℝ := r₁ + max R 0 + 1
    have hr₁_pos : 0 < r₁ := by positivity
    have hr₂_pos : 0 < r₂ := by positivity
    have hV₁ : { y : SpherePt d | sphereLast y < radThresh r₁ } ∈ 𝓝 y₁ := by
      refine (isOpen_lt (continuous_sphereLast d) continuous_const).mem_nhds ?_
      exact (sphereLast_lt_radThresh_iff hr₁_pos.le).mpr ⟨hy₁, by dsimp [r₁]; linarith⟩
    have hV₂ : { y : SpherePt d | radThresh r₂ < sphereLast y } ∈ 𝓝 (northPole d) := by
      refine (isOpen_lt continuous_const (continuous_sphereLast d)).mem_nhds ?_
      show radThresh r₂ < sphereLast (northPole d)
      rw [sphereLast_northPole]
      exact radThresh_lt_one r₂
    refine Filter.mem_of_superset (prod_mem_nhds hV₁ hV₂) ?_
    rintro ⟨z₁, z₂⟩ ⟨hz₁, hz₂⟩
    have hz₁' : z₁ ≠ northPole d ∧ ‖stereoInv z₁‖ < r₁ :=
      (sphereLast_lt_radThresh_iff hr₁_pos.le).mp hz₁
    have hz₂' : radThresh r₂ < sphereLast z₂ := hz₂
    refine ⟨hz₁'.1, ?_⟩
    by_cases hz₂_np : z₂ = northPole d
    · exact Or.inl hz₂_np
    · right
      have hnotle : ¬ ‖stereoInv z₂‖ ≤ r₂ := by
        intro hle
        have hle' := (sphereLast_le_radThresh_iff hr₂_pos.le).mpr ⟨hz₂_np, hle⟩
        linarith
      push Not at hnotle
      have htri : ‖stereoInv z₂‖ - ‖stereoInv z₁‖ ≤ ‖stereoInv z₂ - stereoInv z₁‖ :=
        norm_sub_norm_le _ _
      have hR : R ≤ max R 0 := le_max_left R 0
      dsimp [r₂] at hnotle
      linarith
  · have hgt : R < ‖stereoInv y₂ - stereoInv y₁‖ := h₂.resolve_left hy₂
    have hcont₁ : ContinuousAt (fun p : SpherePt d × SpherePt d => stereoInv p.1) (y₁, y₂) := by
      simpa only [Function.comp_def] using
        ((continuousOn_stereoInv d).continuousAt (hU₁.mem_nhds hy₁)).comp continuousAt_fst
    have hcont₂ : ContinuousAt (fun p : SpherePt d × SpherePt d => stereoInv p.2) (y₁, y₂) := by
      simpa only [Function.comp_def] using
        ((continuousOn_stereoInv d).continuousAt (hU₁.mem_nhds hy₂)).comp continuousAt_snd
    have hcont_norm : ContinuousAt (fun p : SpherePt d × SpherePt d => ‖stereoInv p.2 - stereoInv p.1‖) (y₁, y₂) :=
      (hcont₂.sub hcont₁).norm
    have hmem1 : { p : SpherePt d × SpherePt d | p.1 ≠ northPole d } ∈ 𝓝 (y₁, y₂) :=
      (hU₁.preimage continuous_fst).mem_nhds hy₁
    have hmem2 : { p : SpherePt d × SpherePt d | R < ‖stereoInv p.2 - stereoInv p.1‖ } ∈ 𝓝 (y₁, y₂) :=
      hcont_norm.preimage_mem_nhds (isOpen_Ioi.mem_nhds hgt)
    exact Filter.mem_of_superset (Filter.inter_mem hmem1 hmem2) fun p ⟨hp1, hp2⟩ =>
      ⟨hp1, Or.inr hp2⟩

/-- Open neighborhood in `Cfg d` at cutoff index `K` asserting that inside radius `b + T_big + 2`,
the cloud matches a rotated translate of `Λ ∩ B(0, T_big)` within `η` around a point in `B(0, b)`
and has no extra points within `T_big + 2 * η`. -/
def W_good {d : ℕ} (Λ : UnitLattice d) (b T_big η : ℝ)
    (S_big : Finset (Fin d → ℤ)) (K : ℕ) : Set (Cfg d) :=
  { ω : Cfg d |
    radThresh (b + T_big + 2) < sphereLast (ω K) ∧
    ∃ (k₀ : Fin K) (O : Euc d ≃ₗᵢ[ℝ] Euc d) (ψ : S_big → Fin K),
      Function.Injective ψ ∧
      (∀ h0 : (0 : Fin d → ℤ) ∈ S_big, ψ ⟨0, h0⟩ = k₀) ∧
      ω k₀ ≠ northPole d ∧
      ‖stereoInv (ω k₀)‖ < b ∧
      (∀ n : S_big,
        ω (ψ n) ≠ northPole d ∧
        ‖stereoInv (ω (ψ n)) - (stereoInv (ω k₀) + O (Λ.point n.1))‖ < η) ∧
      (∀ k : Fin K, k ∉ Set.range ψ →
        ω k = northPole d ∨ T_big + 2 * η < ‖stereoInv (ω k) - stereoInv (ω k₀)‖) }

/-- Union of `W_good` over all cutoff indices `K : ℕ`. -/
def W_all {d : ℕ} (Λ : UnitLattice d) (b T_big η : ℝ)
    (S_big : Finset (Fin d → ℤ)) : Set (Cfg d) :=
  ⋃ K : ℕ, W_good Λ b T_big η S_big K

lemma isOpen_W_good {d : ℕ} (Λ : UnitLattice d) {b T_big η : ℝ} (hb : 0 ≤ b)
    (S_big : Finset (Fin d → ℤ)) (K : ℕ) :
    IsOpen (W_good Λ b T_big η S_big K) := by
  have hcut : IsOpen { ω : Cfg d | radThresh (b + T_big + 2) < sphereLast (ω K) } :=
    isOpen_lt continuous_const ((continuous_sphereLast d).comp (continuous_apply K))
  have hrew : W_good Λ b T_big η S_big K =
      { ω : Cfg d | radThresh (b + T_big + 2) < sphereLast (ω K) } ∩
      ⋃ (k₀ : Fin K), ⋃ (O : Euc d ≃ₗᵢ[ℝ] Euc d), ⋃ (ψ : S_big → Fin K),
        { ω : Cfg d |
          Function.Injective ψ ∧
          (∀ h0 : (0 : Fin d → ℤ) ∈ S_big, ψ ⟨0, h0⟩ = k₀) ∧
          ω k₀ ≠ northPole d ∧
          ‖stereoInv (ω k₀)‖ < b ∧
          (∀ n : S_big,
            ω (ψ n) ≠ northPole d ∧
            ‖stereoInv (ω (ψ n)) - (stereoInv (ω k₀) + O (Λ.point n.1))‖ < η) ∧
          (∀ k : Fin K, k ∉ Set.range ψ →
            ω k = northPole d ∨ T_big + 2 * η < ‖stereoInv (ω k) - stereoInv (ω k₀)‖) } := by
    ext ω
    simp [W_good]
  rw [hrew]
  refine hcut.inter (isOpen_iUnion fun k₀ => isOpen_iUnion fun O => isOpen_iUnion fun ψ => ?_)
  by_cases hvalid : Function.Injective ψ ∧ (∀ h0 : (0 : Fin d → ℤ) ∈ S_big, ψ ⟨0, h0⟩ = k₀)
  · have hU_ne : IsOpen { y : SpherePt d | y ≠ northPole d } := isOpen_ne
    have h0_open : IsOpen { ω : Cfg d | ω k₀ ≠ northPole d ∧ ‖stereoInv (ω k₀)‖ < b } := by
      have heq : { ω : Cfg d | ω k₀ ≠ northPole d ∧ ‖stereoInv (ω k₀)‖ < b } =
          { ω : Cfg d | sphereLast (ω k₀) < radThresh b } := by
        ext ω; exact (sphereLast_lt_radThresh_iff hb).symm
      rw [heq]
      exact isOpen_lt ((continuous_sphereLast d).comp (continuous_apply k₀.1)) continuous_const
    have hmatch_open : ∀ n : S_big,
        IsOpen { ω : Cfg d |
          ω k₀ ≠ northPole d ∧ ω (ψ n) ≠ northPole d ∧
          ‖stereoInv (ω (ψ n)) - (stereoInv (ω k₀) + O (Λ.point n.1))‖ < η } := fun n => by
      rw [isOpen_iff_mem_nhds]
      rintro ω ⟨h1, h2, h3⟩
      have hc0 : ContinuousAt (fun ω' : Cfg d => stereoInv (ω' k₀.1)) ω :=
        ((continuousOn_stereoInv d).continuousAt (hU_ne.mem_nhds h1)).comp
          (f := fun ω' : Cfg d => ω' k₀.1) (continuous_apply k₀.1).continuousAt
      have hcn : ContinuousAt (fun ω' : Cfg d => stereoInv (ω' (ψ n).1)) ω :=
        ((continuousOn_stereoInv d).continuousAt (hU_ne.mem_nhds h2)).comp
          (f := fun ω' : Cfg d => ω' (ψ n).1) (continuous_apply (ψ n).1).continuousAt
      have hcnorm : ContinuousAt (fun ω' : Cfg d =>
          ‖stereoInv (ω' (ψ n).1) - (stereoInv (ω' k₀.1) + O (Λ.point n.1))‖) ω :=
        (hcn.sub (hc0.add continuousAt_const)).norm
      have hm1 : { ω' : Cfg d | ω' k₀.1 ≠ northPole d } ∈ 𝓝 ω :=
        (hU_ne.preimage (continuous_apply k₀.1 : Continuous (fun ω' : Cfg d => ω' k₀.1))).mem_nhds h1
      have hm2 : { ω' : Cfg d | ω' (ψ n).1 ≠ northPole d } ∈ 𝓝 ω :=
        (hU_ne.preimage (continuous_apply (ψ n).1 : Continuous (fun ω' : Cfg d => ω' (ψ n).1))).mem_nhds h2
      have hm3 : { ω' : Cfg d | ‖stereoInv (ω' (ψ n).1) - (stereoInv (ω' k₀.1) + O (Λ.point n.1))‖ < η } ∈ 𝓝 ω :=
        hcnorm.preimage_mem_nhds (isOpen_Iio.mem_nhds h3)
      exact Filter.mem_of_superset (Filter.inter_mem hm1 (Filter.inter_mem hm2 hm3))
        fun ω' ⟨a, b', c⟩ => ⟨a, b', c⟩
    have hfar_open : ∀ k : Fin K,
        IsOpen { ω : Cfg d |
          ω k₀ ≠ northPole d ∧
          (ω k = northPole d ∨ T_big + 2 * η < ‖stereoInv (ω k) - stereoInv (ω k₀)‖) } := fun k => by
      have hcont_pair : Continuous (fun ω : Cfg d => (ω k₀.1, ω k.1)) :=
        (continuous_apply k₀.1).prodMk (continuous_apply k.1)
      exact (isOpen_farPair (T_big + 2 * η)).preimage hcont_pair
    have hset_eq :
        { ω : Cfg d |
          Function.Injective ψ ∧
          (∀ h0 : (0 : Fin d → ℤ) ∈ S_big, ψ ⟨0, h0⟩ = k₀) ∧
          ω k₀ ≠ northPole d ∧
          ‖stereoInv (ω k₀)‖ < b ∧
          (∀ n : S_big,
            ω (ψ n) ≠ northPole d ∧
            ‖stereoInv (ω (ψ n)) - (stereoInv (ω k₀) + O (Λ.point n.1))‖ < η) ∧
          (∀ k : Fin K, k ∉ Set.range ψ →
            ω k = northPole d ∨ T_big + 2 * η < ‖stereoInv (ω k) - stereoInv (ω k₀)‖) } =
        { ω : Cfg d | ω k₀ ≠ northPole d ∧ ‖stereoInv (ω k₀)‖ < b } ∩
        (⋂ n : S_big, { ω : Cfg d |
          ω k₀ ≠ northPole d ∧ ω (ψ n) ≠ northPole d ∧
          ‖stereoInv (ω (ψ n)) - (stereoInv (ω k₀) + O (Λ.point n.1))‖ < η }) ∩
        (⋂ k ∈ Finset.univ.filter (fun k : Fin K => k ∉ Set.range ψ),
          { ω : Cfg d |
            ω k₀ ≠ northPole d ∧
            (ω k = northPole d ∨ T_big + 2 * η < ‖stereoInv (ω k) - stereoInv (ω k₀)‖) }) := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_iInter, Finset.mem_filter, Finset.mem_univ, true_and,
        Set.mem_ofPred_eq]
      constructor
      · rintro ⟨_, _, hk0, hnorm, hmatch, hfar⟩
        exact ⟨⟨⟨hk0, hnorm⟩, fun n => ⟨hk0, (hmatch n).1, (hmatch n).2⟩⟩,
          fun k hk => ⟨hk0, hfar k hk⟩⟩
      · rintro ⟨⟨⟨hk0, hnorm⟩, hmatch⟩, hfar⟩
        exact ⟨hvalid.1, hvalid.2, hk0, hnorm, fun n => ⟨(hmatch n).2.1, (hmatch n).2.2⟩,
          fun k hk => (hfar k hk).2⟩
    rw [hset_eq]
    exact (h0_open.inter (isOpen_iInter_of_finite hmatch_open)).inter
      (isOpen_biInter_finset fun k _ => hfar_open k)
  · have hempty :
        { ω : Cfg d |
          Function.Injective ψ ∧
          (∀ h0 : (0 : Fin d → ℤ) ∈ S_big, ψ ⟨0, h0⟩ = k₀) ∧
          ω k₀ ≠ northPole d ∧
          ‖stereoInv (ω k₀)‖ < b ∧
          (∀ n : S_big,
            ω (ψ n) ≠ northPole d ∧
            ‖stereoInv (ω (ψ n)) - (stereoInv (ω k₀) + O (Λ.point n.1))‖ < η) ∧
          (∀ k : Fin K, k ∉ Set.range ψ →
            ω k = northPole d ∨ T_big + 2 * η < ‖stereoInv (ω k) - stereoInv (ω k₀)‖) } = ∅ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨h1, h2, _⟩; exact hvalid ⟨h1, h2⟩
    rw [hempty]
    exact isOpen_empty

lemma isOpen_W_all {d : ℕ} (Λ : UnitLattice d) {b T_big η : ℝ} (hb : 0 ≤ b)
    (S_big : Finset (Fin d → ℤ)) :
    IsOpen (W_all Λ b T_big η S_big) :=
  isOpen_iUnion fun K => isOpen_W_good Λ hb S_big K

/-- Every norm-ordered, locally finite, shell-separated configuration whose support is an
isometric translate of `Λ` lies in `W_all`. -/
lemma isIsometricLattice_mem_W_all {d : ℕ} (Λ : UnitLattice d) {b T_big η : ℝ}
    (hb_cov : ∀ (u₀ : Euc d) (O : Euc d ≃ₗᵢ[ℝ] Euc d), ∃ n₀ : Fin d → ℤ, ‖u₀ + O (Λ.point n₀)‖ < b)
    (hT_big : 0 < T_big) (hη : 0 < η)
    (hgap_big : ∀ n : Fin d → ℤ, T_big < ‖Λ.point n‖ → T_big + 4 * η ≤ ‖Λ.point n‖)
    {S_big : Finset (Fin d → ℤ)}
    (hS_big : ∀ n : Fin d → ℤ, n ∈ S_big ↔ ‖Λ.point n‖ ≤ T_big)
    {ω : Cfg d}
    (hord : IsNormOrdered ω) (hlf : LocallyFinite ω)
    (hshell : ∀ k₁ k₂ : ℕ, k₁ ≠ k₂ → ω k₁ ≠ northPole d → ω k₂ ≠ northPole d →
      ‖stereoInv (ω k₁) - stereoInv (ω k₂)‖ ∈ Λ.shellRadii)
    (hlatt : ∃ (u₀ : Euc d) (O : Euc d ≃ₗᵢ[ℝ] Euc d),
      cloudSupp ω = { x : Euc d | ∃ n : Fin d → ℤ, x = u₀ + O (Λ.point n) }) :
    ω ∈ W_all Λ b T_big η S_big := by
  rcases hlatt with ⟨u₀, O, hsupp⟩
  rcases unitLattice_rmin Λ with ⟨r_min, hr_pos, hr_min⟩
  have huniq_idx : ∀ k₁ k₂ : ℕ, ω k₁ ≠ northPole d → ω k₂ ≠ northPole d →
      stereoInv (ω k₁) = stereoInv (ω k₂) → k₁ = k₂ := by
    intro k₁ k₂ h1 h2 heq
    by_contra hne
    rcases hshell k₁ k₂ hne h1 h2 with ⟨n, hn, hr⟩
    rw [heq, sub_self, norm_zero] at hr
    linarith [hr_min n hn]
  rcases hb_cov u₀ O with ⟨n₀, hn₀⟩
  have hb_pos : 0 < b := lt_of_le_of_lt (norm_nonneg _) hn₀
  let L : ℕ := Nat.ceil (b + T_big + 2)
  rcases hlf L with ⟨K, hK⟩
  have hK_rad : radThresh (b + T_big + 2) < sphereLast (ω K) := by
    have hle : b + T_big + 2 ≤ (L : ℝ) := Nat.le_ceil _
    have hmono : radThresh (b + T_big + 2) ≤ radThresh (L : ℝ) :=
      radThresh_strictMonoOn.monotoneOn (Set.mem_Ici.mpr (by linarith)) (Set.mem_Ici.mpr (Nat.cast_nonneg L)) hle
    exact lt_of_le_of_lt hmono hK
  refine Set.mem_iUnion.mpr ⟨K, hK_rad, ?_⟩
  -- For every `n ∈ S_big`, `u₀ + O (Λ.point (n₀ + n))` appears at a unique index `< K`.
  have hex_idx : ∀ n : S_big, ∃ k : Fin K,
      ω k ≠ northPole d ∧ stereoInv (ω k) = u₀ + O (Λ.point (n₀ + n.1)) := by
    intro n
    have hmem : u₀ + O (Λ.point (n₀ + n.1)) ∈ cloudSupp ω := by
      rw [hsupp]; exact ⟨n₀ + n.1, rfl⟩
    rcases hmem with ⟨k, hk_np, hk_eq⟩
    have hnorm_lt : ‖stereoInv (ω k)‖ < b + T_big + 2 := by
      rw [hk_eq, unitLattice_point_add, map_add, ← add_assoc]
      have hn_le : ‖Λ.point n.1‖ ≤ T_big := (hS_big n.1).mp n.2
      calc ‖(u₀ + O (Λ.point n₀)) + O (Λ.point n.1)‖
          ≤ ‖u₀ + O (Λ.point n₀)‖ + ‖O (Λ.point n.1)‖ := norm_add_le _ _
        _ = ‖u₀ + O (Λ.point n₀)‖ + ‖Λ.point n.1‖ := by rw [O.norm_map]
        _ < b + T_big + 2 := by linarith
    have hk_lt : k < K := by
      by_contra hge; push Not at hge
      have h1 : sphereLast (ω K) ≤ sphereLast (ω k) := hord K k hge
      have h2 : sphereLast (ω k) < radThresh (b + T_big + 2) :=
        (sphereLast_lt_radThresh_iff (by positivity)).mpr ⟨hk_np, hnorm_lt⟩
      linarith
    exact ⟨⟨k, hk_lt⟩, hk_np, hk_eq⟩
  choose ψ hψ_np hψ_eq using hex_idx
  have h0_mem : (0 : Fin d → ℤ) ∈ S_big := (hS_big 0).mpr (by rw [unitLattice_point_zero, norm_zero]; exact hT_big.le)
  let k₀ : Fin K := ψ ⟨0, h0_mem⟩
  have hk₀_eq : stereoInv (ω k₀) = u₀ + O (Λ.point n₀) := by
    simpa [k₀] using hψ_eq ⟨0, h0_mem⟩
  refine ⟨k₀, O, ψ, ?_, ?_, hψ_np ⟨0, h0_mem⟩, ?_, ?_, ?_⟩
  · -- Injectivity of `ψ`
    intro n₁ n₂ heq
    have h1 := hψ_eq n₁
    have h2 := hψ_eq n₂
    rw [heq] at h1
    have h3 : O (Λ.point (n₀ + n₁.1)) = O (Λ.point (n₀ + n₂.1)) :=
      add_left_cancel (h1.symm.trans h2)
    have h4 : n₀ + n₁.1 = n₀ + n₂.1 := unitLattice_point_injective Λ (O.injective h3)
    exact Subtype.ext (add_left_cancel h4)
  · intro _; rfl
  · rw [hk₀_eq]; exact hn₀
  · intro n
    refine ⟨hψ_np n, ?_⟩
    rw [hψ_eq n, hk₀_eq, unitLattice_point_add, map_add, ← add_assoc, sub_self, norm_zero]
    exact hη
  · intro k hk_not_range
    by_cases hk_np : ω k = northPole d
    · exact Or.inl hk_np
    · right
      have hmem : stereoInv (ω k) ∈ cloudSupp ω := ⟨k.1, hk_np, rfl⟩
      rw [hsupp] at hmem
      rcases hmem with ⟨m, hm⟩
      let n : Fin d → ℤ := m - n₀
      have hnot_le : ¬ ‖Λ.point n‖ ≤ T_big := by
        intro hle
        have hn_mem : n ∈ S_big := (hS_big n).mpr hle
        have hst : stereoInv (ω k) = stereoInv (ω (ψ ⟨n, hn_mem⟩)) := by
          rw [hm, hψ_eq ⟨n, hn_mem⟩, show n₀ + n = m by dsimp [n]; abel]
        have hk_eq : k.1 = (ψ ⟨n, hn_mem⟩).1 := huniq_idx k.1 _ hk_np (hψ_np ⟨n, hn_mem⟩) hst
        exact hk_not_range ⟨⟨n, hn_mem⟩, Fin.ext hk_eq.symm⟩
      push Not at hnot_le
      have hge := hgap_big n hnot_le
      have hdiff : stereoInv (ω k) - stereoInv (ω k₀) = O (Λ.point n) := by
        rw [hm, hk₀_eq, show m = n₀ + n by dsimp [n]; abel, unitLattice_point_add, map_add]
        abel
      rw [hdiff, O.norm_map]
      linarith

/-! ### Good particle predicate and recentering transfer from `W_all` -/

/-- The local lattice crystallization condition at particle `i` for radius `T` and tolerance `δ`. -/
def IsGoodParticle {d m N : ℕ} (M : HomogeneousManifold d m) (Λ : UnitLattice d)
    (x : Fin N → Euc m) (T δ : ℝ) (i : Fin N) : Prop :=
  M.intrinsicWindowIdx x T i = M.chordalWindowIdx x T i ∧
  (∀ j ∈ M.intrinsicWindowIdx x T i,
    (M.geodDist (x i) (x j)).toReal < T / microScale M.vol d N ∧
    microScale M.vol d N * ‖x i - x j‖ < T) ∧
  ∃ (O : Euc d ≃ₗᵢ[ℝ] Euc d) (φ : Fin N → (Fin d → ℤ)),
    φ i = 0 ∧
    Set.InjOn φ (M.intrinsicWindowIdx x T i : Set (Fin N)) ∧
    φ '' (M.intrinsicWindowIdx x T i : Set (Fin N)) =
      { n : Fin d → ℤ | ‖Λ.point n‖ ≤ T } ∧
    ∀ j ∈ M.intrinsicWindowIdx x T i,
      ‖microScale M.vol d N • M.invExp (x i) (x j) - O (Λ.point (φ j))‖ ≤ δ ∧
      ‖microScale M.vol d N • M.tanProj (x i) (x j - x i) - O (Λ.point (φ j))‖ ≤ δ

/-- Set of exceptional (non-crystallized) particle indices at scale `(T, δ)`. -/
noncomputable def badIdx {d m N : ℕ} (M : HomogeneousManifold d m) (Λ : UnitLattice d)
    (x : Fin N → Euc m) (T δ : ℝ) : Finset (Fin N) :=
  Finset.univ.filter fun i => ¬ IsGoodParticle M Λ x T δ i

/-- If `localCloud M (X N).1 z ∈ W_all` and `z` lies in the `1 / (2 R)`-ball around `x_i`, then
for all sufficiently large `N` (independent of `z`, `i`, and `K`), particle `i` satisfies
`IsGoodParticle M Λ (X N).1 T δ i`. -/
lemma good_of_localCloud_mem_W_all {d m : ℕ} (Λ : UnitLattice d) (M : HomogeneousManifold d m)
    (hd : 2 ≤ d) (X : ∀ N : ℕ, Config M.carrier N)
    {T δ b T_big η : ℝ} (hT : 0 < T) (_hδ : 0 < δ) (hb : 1 ≤ b)
    (hT_big_ge : T + b + 4 ≤ T_big)
    (hη_pos : 0 < η) (hη_le1 : η ≤ 1 / 4) (hη_le_δ : 4 * η ≤ δ)
    (hgap_T_le : ∀ n : Fin d → ℤ, ‖Λ.point n‖ ≤ T → ‖Λ.point n‖ ≤ T - 4 * η)
    (hgap_T_gt : ∀ n : Fin d → ℤ, T < ‖Λ.point n‖ → T + 4 * η ≤ ‖Λ.point n‖)
    {S_big : Finset (Fin d → ℤ)}
    (hS_big : ∀ n : Fin d → ℤ, n ∈ S_big ↔ ‖Λ.point n‖ ≤ T_big) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧
      ∀ N : ℕ, N₀ ≤ N →
        ∀ z ∈ M.carrier, ∀ i : Fin N,
          localCloud M (X N).1 z ∈ W_all Λ b T_big η S_big →
          ‖z - (X N).1 i‖ < 1 / (2 * microScale M.vol d N) →
          IsGoodParticle M Λ (X N).1 T δ i := by
  rcases M.normal_coord_recenter 1 T zero_lt_one hT with ⟨C_rec, N_rec, hC_rec, hrec⟩
  have hR_top : Tendsto (fun N : ℕ => microScale M.vol d N) atTop atTop :=
    microScale_tendsto_atTop M.vol_pos (by omega)
  -- Gather all large-`R` thresholds uniformly in `N`.
  let R_min : ℝ := max (max 1 (1 / (2 * M.shortChordRadius)))
    (max (Real.sqrt M.chordGeodConst / 2)
      (max (T / M.shortChordRadius)
        (max (Real.sqrt (2 * M.chordGeodConst * T ^ 3 / η) + 1)
          (max ((1 + T + η) / M.injRadius + 1)
            (max (2 * C_rec / η + 1) (Real.sqrt (M.chordGeodConst * T ^ 3 / η) + 1))))))
  rcases (Filter.tendsto_atTop.mp hR_top (R_min + 1)).exists_forall_of_atTop with ⟨N₁, hN₁⟩
  let N₀ : ℕ := max (max N_rec N₁) 1
  refine ⟨N₀, le_max_right _ _, fun N hN z hz i hW hzi_ball => ?_⟩
  have hN_rec : N_rec ≤ N := (le_trans (le_max_left _ _) (le_max_left _ _)).trans hN
  have hN_1 : N₁ ≤ N := (le_trans (le_max_right _ _) (le_max_left _ _)).trans hN
  have hN_pos : 0 < N := lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans hN)
  let R : ℝ := microScale M.vol d N
  have hR_gt : R_min < R := lt_of_lt_of_le (by linarith) (hN₁ N hN_1)
  have hR_pos : 0 < R := lt_of_lt_of_le (by positivity)
    (le_trans (le_trans (le_max_left 1 _) (le_max_left _ _)) hR_gt.le)
  have hcg_pos : 0 < M.chordGeodConst := M.chordGeodConst_pos
  have hsc_rad_pos : 0 < M.shortChordRadius := M.shortChordRadius_pos
  -- Concrete small-error bounds from `R_min < R`:
  have h1_short : 1 / (2 * R) ≤ M.shortChordRadius := by
    have h1 : 1 / (2 * M.shortChordRadius) < R :=
      lt_of_le_of_lt (le_trans (le_max_right 1 _) (le_max_left _ _)) hR_gt
    rw [div_le_iff₀ (by positivity)]
    have := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * M.shortChordRadius)).mp h1
    linarith
  have h1_quad : M.chordGeodConst * (1 / (2 * R)) ^ 2 ≤ 1 := by
    have h1 : Real.sqrt M.chordGeodConst / 2 < R :=
      lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hR_gt
    have h2 : Real.sqrt M.chordGeodConst < 2 * R := by linarith
    have h3 : M.chordGeodConst < (2 * R) ^ 2 := by
      have := pow_lt_pow_left₀ h2 (Real.sqrt_nonneg _) (by norm_num : 2 ≠ 0)
      rwa [Real.sq_sqrt M.chordGeodConst_pos.le] at this
    rw [div_pow, one_pow, mul_div_assoc', div_le_one (by positivity)]
    linarith
  have hT_short : T / R ≤ M.shortChordRadius := by
    have h1 : T / M.shortChordRadius < R :=
      lt_of_le_of_lt (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hR_gt
    rw [div_le_iff₀ hR_pos]
    have := (div_lt_iff₀ M.shortChordRadius_pos).mp h1
    linarith
  have hT_geod_err : T * (M.chordGeodConst * (T / R) ^ 2) < η / 2 := by
    have h1 : Real.sqrt (2 * M.chordGeodConst * T ^ 3 / η) < R := by
      have := lt_of_le_of_lt
        (le_trans (le_max_left _ _)
          (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hR_gt
      linarith
    have h2 : 2 * M.chordGeodConst * T ^ 3 / η < R ^ 2 := by
      have := pow_lt_pow_left₀ h1 (Real.sqrt_nonneg _) (by norm_num : 2 ≠ 0)
      rwa [Real.sq_sqrt (by positivity)] at this
    have h3 : 2 * M.chordGeodConst * T ^ 3 < R ^ 2 * η := (div_lt_iff₀ hη_pos).mp h2
    have hrew : T * (M.chordGeodConst * (T / R) ^ 2) = M.chordGeodConst * T ^ 3 / R ^ 2 := by
      field_simp [hR_pos.ne']
    rw [hrew, div_lt_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hinj_bd : (1 + T + η) / R < M.injRadius := by
    have h1 : (1 + T + η) / M.injRadius < R := by
      have := lt_of_le_of_lt
        (le_trans (le_max_left _ _)
          (le_trans (le_max_right _ _)
            (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))) hR_gt
      linarith
    rw [div_lt_iff₀ hR_pos]
    have := (div_lt_iff₀ M.injRadius_pos).mp h1
    linarith
  have hCrec_bd : C_rec / R < η / 2 := by
    have h1 : 2 * C_rec / η < R := by
      have := lt_of_le_of_lt
        (le_trans (le_max_left _ _)
          (le_trans (le_max_right _ _)
            (le_trans (le_max_right _ _)
              (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))))) hR_gt
      linarith
    rw [div_lt_div_iff₀ hR_pos (by norm_num : (0 : ℝ) < 2)]
    have := (div_lt_iff₀ hη_pos).mp h1
    linarith
  have htan_err : M.chordGeodConst * T ^ 3 / R ^ 2 < η := by
    have h1 : Real.sqrt (M.chordGeodConst * T ^ 3 / η) < R := by
      have := lt_of_le_of_lt
        (le_trans (le_max_right _ _)
          (le_trans (le_max_right _ _)
            (le_trans (le_max_right _ _)
              (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))))) hR_gt
      linarith
    have h2 : M.chordGeodConst * T ^ 3 / η < R ^ 2 := by
      have := pow_lt_pow_left₀ h1 (Real.sqrt_nonneg _) (by norm_num : 2 ≠ 0)
      rwa [Real.sq_sqrt (by positivity)] at this
    rw [div_lt_iff₀ (by positivity)]
    have := (div_lt_iff₀ hη_pos).mp h2
    linarith
  -- Step 1: Particle `i` has `geodDist z (x i) < 1 / R < injRadius` and `‖R • invExp z (x i)‖ < 1`.
  let x : Fin N → Euc m := (X N).1
  have hx : ∀ j : Fin N, x j ∈ M.carrier := (X N).2.1
  have hzi_geod_pair := M.chord_to_geod z hz (x i) (hx i) (hzi_ball.le.trans h1_short)
  have hzi_ne_top : M.geodDist z (x i) ≠ ⊤ := hzi_geod_pair.1
  have hzi_geod_lt : (M.geodDist z (x i)).toReal < 1 / R := by
    have hsq : ‖z - x i‖ ^ 2 ≤ (1 / (2 * R)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hzi_ball.le 2
    have hfac : 1 + M.chordGeodConst * ‖z - x i‖ ^ 2 ≤ 2 := by
      have := mul_le_mul_of_nonneg_left hsq M.chordGeodConst_pos.le
      linarith
    calc (M.geodDist z (x i)).toReal
        ≤ ‖z - x i‖ * (1 + M.chordGeodConst * ‖z - x i‖ ^ 2) := hzi_geod_pair.2
      _ ≤ ‖z - x i‖ * 2 := mul_le_mul_of_nonneg_left hfac (norm_nonneg _)
      _ < (1 / (2 * R)) * 2 := mul_lt_mul_of_pos_right hzi_ball (by norm_num)
      _ = 1 / R := by field_simp [hR_pos.ne']
  have hzi_inj : (M.geodDist z (x i)).toReal < M.injRadius := by
    have hle : 1 / R < (1 + T + η) / R := div_lt_div_of_pos_right (by linarith) hR_pos
    exact lt_trans hzi_geod_lt (lt_trans hle hinj_bd)
  have hzi_norm : ‖R • M.invExp z (x i)‖ < 1 := by
    rw [norm_smul, Real.norm_of_nonneg hR_pos.le, M.invExp_norm z hz (x i) (hx i) hzi_ne_top hzi_inj.le]
    exact (lt_div_iff₀' hR_pos).mp hzi_geod_lt
  -- Step 2: Unpack `localCloud M x z ∈ W_good .. K` and sorting bijection `e : Fin N ≃ Fin N`.
  rcases Set.mem_iUnion.mp hW with ⟨K, hK_rad, k₀, O, ψ, hψ_inj, _, hk₀_np, hk₀_norm, hψ_match, hfar⟩
  let v : Fin N → SpherePt d := rawPt M x N z
  let ω : Cfg d := localCloud M x z
  have hω_ord : IsNormOrdered ω := sortVec_isNormOrdered v
  rcases sortFin_equiv v with ⟨e, he⟩
  have hω_eq : ∀ k : ℕ, ω k = if hk : k < N then v (e ⟨k, hk⟩) else northPole d := fun k => by
    dsimp only [ω, localCloud, sortVec]
    split_ifs with hk
    · exact he ⟨k, hk⟩
    · rfl
  have hltN_of_ne_np : ∀ k : ℕ, ω k ≠ northPole d → k < N := fun k hk => by
    by_contra hge
    rw [hω_eq k] at hk
    simp only [hge, ↓reduceDIte] at hk
    exact hk rfl
  -- Locate index `k_i < K` corresponding to particle `i`.
  let ki_fin : Fin N := e.symm i
  have hvi_eq : v i = stereo (R • M.invExp z (x i)) := by
    simp [v, rawPt, R, hzi_ne_top, hzi_inj]
  have hω_ki : ω ki_fin.1 = stereo (R • M.invExp z (x i)) := by
    rw [hω_eq ki_fin.1, dite_eq_left_of_eq_true (eq_true ki_fin.2)]
    change v (e ki_fin) = _
    simp only [ki_fin, Equiv.apply_symm_apply, hvi_eq]
  have hki_np : ω ki_fin.1 ≠ northPole d := by rw [hω_ki]; exact stereo_ne_northPole _
  have hki_st : stereoInv (ω ki_fin.1) = R • M.invExp z (x i) := by
    rw [hω_ki, stereoInv_stereo]
  have hki_lt_K : ki_fin.1 < K := by
    by_contra hge; push Not at hge
    have h1 : sphereLast (ω K) ≤ sphereLast (ω ki_fin.1) := hω_ord K ki_fin.1 hge
    have h2 : sphereLast (ω ki_fin.1) < radThresh (b + T_big + 2) :=
      (sphereLast_lt_radThresh_iff (by linarith)).mpr ⟨hki_np, by rw [hki_st]; linarith⟩
    linarith
  let ki : Fin K := ⟨ki_fin.1, hki_lt_K⟩
  -- Show `ki ∈ Set.range ψ`, say `ki = ψ ⟨n_i, hn_i⟩`.
  have hki_mem_range : ki ∈ Set.range ψ := by
    by_contra hnot
    rcases hfar ki hnot with hnp | hgt
    · exact hki_np hnp
    · have htri : ‖stereoInv (ω ki) - stereoInv (ω k₀)‖ ≤
          ‖stereoInv (ω ki)‖ + ‖stereoInv (ω k₀)‖ := norm_sub_le _ _
      have h1 : ‖stereoInv (ω ki)‖ < 1 := by rw [show (ki : ℕ) = ki_fin.1 from rfl, hki_st]; exact hzi_norm
      have hk₀_norm' : ‖stereoInv (ω k₀)‖ < b := hk₀_norm
      have hgt' : T_big + 2 * η < ‖stereoInv (ω ki) - stereoInv (ω k₀)‖ := hgt
      linarith
  rcases hki_mem_range with ⟨n_i, hni_eq⟩
  have hni_bound : ‖Λ.point n_i.1‖ < b + 2 := by
    have hm : ‖stereoInv (ω ki) - (stereoInv (ω k₀) + O (Λ.point n_i.1))‖ < η := by
      simpa [hni_eq] using (hψ_match n_i).2
    have h1 : ‖stereoInv (ω ki)‖ < 1 := by rw [show (ki : ℕ) = ki_fin.1 from rfl, hki_st]; exact hzi_norm
    have hk₀_norm' : ‖stereoInv (ω k₀)‖ < b := hk₀_norm
    have h2 : ‖O (Λ.point n_i.1)‖ ≤
        ‖stereoInv (ω ki) - (stereoInv (ω k₀) + O (Λ.point n_i.1))‖ +
          ‖stereoInv (ω ki) - stereoInv (ω k₀)‖ := by
      have heq : O (Λ.point n_i.1) =
          -(stereoInv (ω ki) - (stereoInv (ω k₀) + O (Λ.point n_i.1))) +
            (stereoInv (ω ki) - stereoInv (ω k₀)) := by abel
      calc ‖O (Λ.point n_i.1)‖
          = ‖-(stereoInv (ω ki) - (stereoInv (ω k₀) + O (Λ.point n_i.1))) +
              (stereoInv (ω ki) - stereoInv (ω k₀))‖ := congr_arg norm heq
        _ ≤ ‖-(stereoInv (ω ki) - (stereoInv (ω k₀) + O (Λ.point n_i.1)))‖ +
              ‖stereoInv (ω ki) - stereoInv (ω k₀)‖ := norm_add_le _ _
        _ = ‖stereoInv (ω ki) - (stereoInv (ω k₀) + O (Λ.point n_i.1))‖ +
              ‖stereoInv (ω ki) - stereoInv (ω k₀)‖ := by rw [norm_neg]
    rw [O.norm_map] at h2
    have h3 : ‖stereoInv (ω ki) - stereoInv (ω k₀)‖ ≤ ‖stereoInv (ω ki)‖ + ‖stereoInv (ω k₀)‖ :=
      norm_sub_le _ _
    linarith
  -- Helper: recover particle `j : Fin N` and normal coords from any `k < K` with `ω k ≠ northPole d`.
  have hpart_of_fin : ∀ k : ℕ, ω k ≠ northPole d →
      ∃ (hkN : k < N),
        let j := e ⟨k, hkN⟩
        M.geodDist z (x j) ≠ ⊤ ∧ (M.geodDist z (x j)).toReal < M.injRadius ∧
        stereoInv (ω k) = R • M.invExp z (x j) := by
    intro k hk_np
    have hkN : k < N := hltN_of_ne_np k hk_np
    refine ⟨hkN, ?_⟩
    set j := e ⟨k, hkN⟩
    have hvk : ω k = v j := by rw [hω_eq k, dite_eq_left_of_eq_true (eq_true hkN)]
    have hcond : M.geodDist z (x j) ≠ ⊤ ∧ (M.geodDist z (x j)).toReal < M.injRadius := by
      by_contra hnot
      have : v j = northPole d := by simp [v, rawPt, hnot]
      exact hk_np (hvk.trans this)
    refine ⟨hcond.1, hcond.2, ?_⟩
    rw [hvk]
    simp [v, rawPt, R, hcond.1, hcond.2, stereoInv_stereo]
  -- Step 3: Apply `M.normal_coord_recenter 1 T` at `(z, x i)`.
  rcases hrec N hN_rec z hz (x i) (hx i) hzi_ne_top hzi_inj hzi_norm.le with ⟨P, hP⟩
  let O_i : Euc d ≃ₗᵢ[ℝ] Euc d := O.trans P
  -- Define `j_of n : Fin N` for every `n : Fin d → ℤ` with `‖Λ.point n‖ ≤ T`.
  have hn_add_mem : ∀ n : Fin d → ℤ, ‖Λ.point n‖ ≤ T → n_i.1 + n ∈ S_big := fun n hn => by
    rw [hS_big]
    calc ‖Λ.point (n_i.1 + n)‖
        = ‖Λ.point n_i.1 + Λ.point n‖ := by rw [unitLattice_point_add]
      _ ≤ ‖Λ.point n_i.1‖ + ‖Λ.point n‖ := norm_add_le _ _
      _ ≤ T_big := by linarith
  -- For any `n` with `‖Λ.point n‖ ≤ T`, let `k_n := ψ ⟨n_i + n, _⟩` and `j_n := e ⟨k_n, _⟩`.
  have hj_prop : ∀ n : Fin d → ℤ, (hn : ‖Λ.point n‖ ≤ T) →
      let kn : Fin K := ψ ⟨n_i.1 + n, hn_add_mem n hn⟩
      ∃ (hknN : kn.1 < N),
        let jn : Fin N := e ⟨kn.1, hknN⟩
        (n = 0 → jn = i) ∧
        M.geodDist (x i) (x jn) ≠ ⊤ ∧
        (M.geodDist (x i) (x jn)).toReal < T / R ∧
        R * ‖x i - x jn‖ < T ∧
        ‖R • M.invExp (x i) (x jn) - O_i (Λ.point n)‖ ≤ δ ∧
        ‖R • M.tanProj (x i) (x jn - x i) - O_i (Λ.point n)‖ ≤ δ := by
    intro n hn
    set kn : Fin K := ψ ⟨n_i.1 + n, hn_add_mem n hn⟩
    have hkn_np : ω kn.1 ≠ northPole d := (hψ_match ⟨n_i.1 + n, hn_add_mem n hn⟩).1
    rcases hpart_of_fin kn.1 hkn_np with ⟨hknN, hj_ne, hj_inj, hj_st⟩
    set jn : Fin N := e ⟨kn.1, hknN⟩
    have h0_eq : n = 0 → jn = i := fun hn0 => by
      subst hn0
      have hkn_ki : kn = ki := by
        have hsub : (⟨n_i.1 + 0, hn_add_mem 0 hn⟩ : S_big) = n_i := Subtype.ext (add_zero _)
        dsimp [kn]; rw [hsub, hni_eq]
      have hfin : (⟨kn.1, hknN⟩ : Fin N) = ki_fin :=
        Fin.ext (by simpa [ki] using congr_arg (fun a : Fin K => a.val) hkn_ki)
      dsimp [jn]; rw [hfin]; exact Equiv.apply_symm_apply e i
    -- Difference in `z`-normal coordinates matches `O (Λ.point n)` within `2 * η`:
    have hdiff_z : ‖(R • M.invExp z (x jn) - R • M.invExp z (x i)) - O (Λ.point n)‖ < 2 * η := by
      have hm1 : ‖stereoInv (ω kn.1) - (stereoInv (ω k₀) + O (Λ.point (n_i.1 + n)))‖ < η :=
        (hψ_match ⟨n_i.1 + n, hn_add_mem n hn⟩).2
      have hm2 : ‖stereoInv (ω ki.1) - (stereoInv (ω k₀) + O (Λ.point n_i.1))‖ < η := by
        simpa [hni_eq] using (hψ_match n_i).2
      have hst_jn : stereoInv (ω kn.1) = R • M.invExp z (x jn) := hj_st
      have hst_ki : stereoInv (ω ki.1) = R • M.invExp z (x i) := hki_st
      have heq : (R • M.invExp z (x jn) - R • M.invExp z (x i)) - O (Λ.point n) =
          (stereoInv (ω kn.1) - (stereoInv (ω k₀) + O (Λ.point (n_i.1 + n)))) -
          (stereoInv (ω ki.1) - (stereoInv (ω k₀) + O (Λ.point n_i.1))) := by
        rw [hst_jn, hst_ki, unitLattice_point_add, map_add]; abel
      rw [heq]
      exact (norm_sub_le _ _).trans_lt (by linarith)
    -- Bound `‖R • M.invExp z (x jn)‖ ≤ 1 + 2 * T + 3` to invoke `hP`:
    have hjn_z_norm : ‖R • M.invExp z (x jn)‖ ≤ 1 + 2 * T + 3 := by
      have htri : ‖R • M.invExp z (x jn)‖ ≤
          ‖R • M.invExp z (x i)‖ + ‖O (Λ.point n)‖ +
            ‖(R • M.invExp z (x jn) - R • M.invExp z (x i)) - O (Λ.point n)‖ := by
        have heq : R • M.invExp z (x jn) =
            (R • M.invExp z (x i) + O (Λ.point n)) +
              ((R • M.invExp z (x jn) - R • M.invExp z (x i)) - O (Λ.point n)) := by abel
        have h1 : ‖R • M.invExp z (x jn)‖ ≤
            ‖R • M.invExp z (x i) + O (Λ.point n)‖ +
              ‖(R • M.invExp z (x jn) - R • M.invExp z (x i)) - O (Λ.point n)‖ := by
          rw [congr_arg norm heq]; exact norm_add_le _ _
        have h2 : ‖R • M.invExp z (x i) + O (Λ.point n)‖ ≤
            ‖R • M.invExp z (x i)‖ + ‖O (Λ.point n)‖ := norm_add_le _ _
        linarith
      rw [O.norm_map] at htri
      linarith
    rcases hP (x jn) (hx jn) hj_ne hj_inj hjn_z_norm with ⟨hij_ne, hij_inj, hij_rec⟩
    -- InvExp approximation within `3 * η ≤ δ`:
    have hinv_approx : ‖R • M.invExp (x i) (x jn) - O_i (Λ.point n)‖ < 3 * η := by
      have heq : R • M.invExp (x i) (x jn) - O_i (Λ.point n) =
          (R • M.invExp (x i) (x jn) - P (R • M.invExp z (x jn) - R • M.invExp z (x i))) +
          P ((R • M.invExp z (x jn) - R • M.invExp z (x i)) - O (Λ.point n)) := by
        simp only [O_i, LinearIsometryEquiv.trans_apply, map_sub]; abel
      calc ‖R • M.invExp (x i) (x jn) - O_i (Λ.point n)‖
          = ‖(R • M.invExp (x i) (x jn) - P (R • M.invExp z (x jn) - R • M.invExp z (x i))) +
              P ((R • M.invExp z (x jn) - R • M.invExp z (x i)) - O (Λ.point n))‖ := congr_arg norm heq
        _ ≤ ‖R • M.invExp (x i) (x jn) - P (R • M.invExp z (x jn) - R • M.invExp z (x i))‖ +
              ‖P ((R • M.invExp z (x jn) - R • M.invExp z (x i)) - O (Λ.point n))‖ := norm_add_le _ _
        _ = ‖R • M.invExp (x i) (x jn) - P (R • M.invExp z (x jn) - R • M.invExp z (x i))‖ +
              ‖(R • M.invExp z (x jn) - R • M.invExp z (x i)) - O (Λ.point n)‖ := by rw [P.norm_map]
        _ < C_rec / R + 2 * η := add_lt_add_of_le_of_lt hij_rec hdiff_z
        _ < 3 * η := by linarith
    -- Strict geodesic and chordal radius `< T`:
    have hgeod_lt : (M.geodDist (x i) (x jn)).toReal < T / R := by
      have hnorm_lt : ‖R • M.invExp (x i) (x jn)‖ < T := by
        have hgap := hgap_T_le n hn
        have htri : ‖R • M.invExp (x i) (x jn)‖ ≤
            ‖O_i (Λ.point n)‖ + ‖R • M.invExp (x i) (x jn) - O_i (Λ.point n)‖ := by
          have := norm_add_le (O_i (Λ.point n)) (R • M.invExp (x i) (x jn) - O_i (Λ.point n))
          simpa using this
        rw [O_i.norm_map] at htri
        linarith
      rw [norm_smul, Real.norm_of_nonneg hR_pos.le,
        M.invExp_norm (x i) (hx i) (x jn) (hx jn) hij_ne hij_inj.le] at hnorm_lt
      exact (lt_div_iff₀' hR_pos).mpr hnorm_lt
    have hchord_lt : R * ‖x i - x jn‖ < T := by
      have hle := M.norm_le_geodDist (x i) (hx i) (x jn) (hx jn) hij_ne
      calc R * ‖x i - x jn‖ ≤ R * (M.geodDist (x i) (x jn)).toReal :=
            mul_le_mul_of_nonneg_left hle hR_pos.le
        _ < T := (lt_div_iff₀' hR_pos).mp hgeod_lt
    -- Tangent projection approximation within `4 * η ≤ δ`:
    have htan_approx : ‖R • M.tanProj (x i) (x jn - x i) - O_i (Λ.point n)‖ ≤ δ := by
      have htp := M.invExp_tanProj (x i) (hx i) (x jn) (hx jn) hij_ne hij_inj.le
      have hdist_le : ‖x i - x jn‖ ≤ T / R := (le_div_iff₀' hR_pos).mpr hchord_lt.le
      have hdiff_tp : ‖R • M.tanProj (x i) (x jn - x i) - R • M.invExp (x i) (x jn)‖ < η := by
        rw [← smul_sub, norm_smul, Real.norm_of_nonneg hR_pos.le, norm_sub_rev]
        calc R * ‖M.invExp (x i) (x jn) - M.tanProj (x i) (x jn - x i)‖
            ≤ R * (M.chordGeodConst * ‖x i - x jn‖ ^ 3) :=
              mul_le_mul_of_nonneg_left htp hR_pos.le
          _ ≤ R * (M.chordGeodConst * (T / R) ^ 3) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hdist_le 3) M.chordGeodConst_pos.le)
                hR_pos.le
          _ = M.chordGeodConst * T ^ 3 / R ^ 2 := by field_simp [hR_pos.ne']
          _ < η := htan_err
      have heq : R • M.tanProj (x i) (x jn - x i) - O_i (Λ.point n) =
          (R • M.tanProj (x i) (x jn - x i) - R • M.invExp (x i) (x jn)) +
          (R • M.invExp (x i) (x jn) - O_i (Λ.point n)) := by abel
      rw [heq]
      exact (norm_add_le _ _).trans (by linarith)
    exact ⟨hknN, h0_eq, hij_ne, hgeod_lt, hchord_lt, by linarith, htan_approx⟩
  -- Step 4: Conversely, every particle `j` in either `intrinsicWindowIdx` or `chordalWindowIdx`
  -- must arise from some `n` with `‖Λ.point n‖ ≤ T`.
  have hmem_of_window : ∀ j : Fin N,
      (j ∈ M.intrinsicWindowIdx x T i ∨ j ∈ M.chordalWindowIdx x T i) →
      ∃ (n : Fin d → ℤ) (hn : ‖Λ.point n‖ ≤ T),
        (e.symm j).1 = (ψ ⟨n_i.1 + n, hn_add_mem n hn⟩).1 := by
    intro j hj_win
    -- First deduce `geodDist (x i) (x j) ≠ ⊤` and `(geodDist (x i) (x j)).toReal < (T + η / 2) / R`:
    have hij_geod : M.geodDist (x i) (x j) ≠ ⊤ ∧ (M.geodDist (x i) (x j)).toReal < (T + η / 2) / R := by
      rcases hj_win with hj_int | hj_ch
      · simp only [HomogeneousManifold.intrinsicWindowIdx, Finset.mem_filter, Finset.mem_univ,
          true_and] at hj_int
        exact ⟨hj_int.1, lt_of_le_of_lt hj_int.2 (div_lt_div_of_pos_right (by linarith) hR_pos)⟩
      · simp only [HomogeneousManifold.chordalWindowIdx, Finset.mem_filter, Finset.mem_univ,
          true_and] at hj_ch
        have hch : ‖x i - x j‖ ≤ T / R := (le_div_iff₀' hR_pos).mpr hj_ch
        have hcg := M.chord_to_geod (x i) (hx i) (x j) (hx j) (hch.trans hT_short)
        refine ⟨hcg.1, ?_⟩
        calc (M.geodDist (x i) (x j)).toReal
            ≤ ‖x i - x j‖ * (1 + M.chordGeodConst * ‖x i - x j‖ ^ 2) := hcg.2
          _ ≤ (T / R) * (1 + M.chordGeodConst * (T / R) ^ 2) := by
              have hsq : ‖x i - x j‖ ^ 2 ≤ (T / R) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hch 2
              have hfac : 1 + M.chordGeodConst * ‖x i - x j‖ ^ 2 ≤ 1 + M.chordGeodConst * (T / R) ^ 2 := by
                nlinarith [M.chordGeodConst_pos]
              exact mul_le_mul hch hfac (by positivity) (by positivity)
          _ = (T + T * (M.chordGeodConst * (T / R) ^ 2)) / R := by ring
          _ < (T + η / 2) / R := div_lt_div_of_pos_right (by linarith) hR_pos
    -- Triangle inequality from `z` to `x j`:
    have hzj_le : M.geodDist z (x j) ≤ M.geodDist z (x i) + M.geodDist (x i) (x j) :=
      M.geodDist_triangle z hz (x i) (hx i) (x j) (hx j)
    have hzj_ne_top : M.geodDist z (x j) ≠ ⊤ :=
      ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hzi_ne_top, hij_geod.1⟩) hzj_le
    have hzj_toReal : (M.geodDist z (x j)).toReal < (1 + T + η) / R := by
      have h1 : (M.geodDist z (x j)).toReal ≤ (M.geodDist z (x i)).toReal + (M.geodDist (x i) (x j)).toReal := by
        rw [← ENNReal.toReal_add hzi_ne_top hij_geod.1]
        exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hzi_ne_top, hij_geod.1⟩) hzj_le
      linarith [hzi_geod_lt, hij_geod.2, show 1 / R + (T + η / 2) / R < (1 + T + η) / R by
        rw [← add_div]; exact div_lt_div_of_pos_right (by linarith) hR_pos]
    have hzj_inj : (M.geodDist z (x j)).toReal < M.injRadius := lt_trans hzj_toReal hinj_bd
    have hzj_norm : ‖R • M.invExp z (x j)‖ < 1 + T + η := by
      rw [norm_smul, Real.norm_of_nonneg hR_pos.le,
        M.invExp_norm z hz (x j) (hx j) hzj_ne_top hzj_inj.le]
      exact (lt_div_iff₀' hR_pos).mp hzj_toReal
    -- Apply `hP` to `x j` to upper-bound `‖R • M.invExp z (x j) - R • M.invExp z (x i)‖ < T + η`:
    rcases hP (x j) (hx j) hzj_ne_top hzj_inj (by linarith) with ⟨_, hij_inj', hij_rec'⟩
    have hdiff_lt : ‖R • M.invExp z (x j) - R • M.invExp z (x i)‖ < T + η := by
      have hnorm_ij : ‖R • M.invExp (x i) (x j)‖ < T + η / 2 := by
        rw [norm_smul, Real.norm_of_nonneg hR_pos.le,
          M.invExp_norm (x i) (hx i) (x j) (hx j) hij_geod.1 hij_inj'.le]
        exact (lt_div_iff₀' hR_pos).mp hij_geod.2
      have htri : ‖P (R • M.invExp z (x j) - R • M.invExp z (x i))‖ ≤
          ‖R • M.invExp (x i) (x j)‖ +
            ‖R • M.invExp (x i) (x j) - P (R • M.invExp z (x j) - R • M.invExp z (x i))‖ := by
        have := norm_sub_le (R • M.invExp (x i) (x j))
          (R • M.invExp (x i) (x j) - P (R • M.invExp z (x j) - R • M.invExp z (x i)))
        simpa using this
      rw [P.norm_map] at htri
      linarith
    -- Locate `kj := e.symm j` in `ω`:
    let kj_fin : Fin N := e.symm j
    have hvj_eq : v j = stereo (R • M.invExp z (x j)) := by
      simp [v, rawPt, R, hzj_ne_top, hzj_inj]
    have hω_kj : ω kj_fin.1 = stereo (R • M.invExp z (x j)) := by
      rw [hω_eq kj_fin.1, dite_eq_left_of_eq_true (eq_true kj_fin.2)]
      change v (e kj_fin) = _
      simp only [kj_fin, Equiv.apply_symm_apply, hvj_eq]
    have hkj_np : ω kj_fin.1 ≠ northPole d := by rw [hω_kj]; exact stereo_ne_northPole _
    have hkj_st : stereoInv (ω kj_fin.1) = R • M.invExp z (x j) := by
      rw [hω_kj, stereoInv_stereo]
    have hkj_lt_K : kj_fin.1 < K := by
      by_contra hge; push Not at hge
      have h1 : sphereLast (ω K) ≤ sphereLast (ω kj_fin.1) := hω_ord K kj_fin.1 hge
      have h2 : sphereLast (ω kj_fin.1) < radThresh (b + T_big + 2) :=
        (sphereLast_lt_radThresh_iff (by linarith)).mpr ⟨hkj_np, by rw [hkj_st]; linarith⟩
      linarith
    let kj : Fin K := ⟨kj_fin.1, hkj_lt_K⟩
    have hkj_mem_range : kj ∈ Set.range ψ := by
      by_contra hnot
      rcases hfar kj hnot with hnp | hgt
      · exact hkj_np hnp
      · have hgt' : T_big + 2 * η < ‖stereoInv (ω kj) - stereoInv (ω k₀)‖ := hgt
        have hk₀_norm' : ‖stereoInv (ω k₀)‖ < b := hk₀_norm
        have h1 : ‖stereoInv (ω kj) - stereoInv (ω k₀)‖ ≤
            ‖stereoInv (ω kj) - stereoInv (ω ki)‖ + ‖stereoInv (ω ki) - stereoInv (ω k₀)‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
        have h2 : ‖stereoInv (ω ki) - stereoInv (ω k₀)‖ ≤ ‖stereoInv (ω ki)‖ + ‖stereoInv (ω k₀)‖ :=
          norm_sub_le _ _
        have hst_j : stereoInv (ω kj) = R • M.invExp z (x j) := hkj_st
        have hst_i : stereoInv (ω ki) = R • M.invExp z (x i) := hki_st
        rw [hst_j, hst_i] at h1
        rw [hst_i] at h2
        rw [hst_j] at hgt'
        linarith
    rcases hkj_mem_range with ⟨m, hm_eq⟩
    let n : Fin d → ℤ := m.1 - n_i.1
    have hn_le : ‖Λ.point n‖ ≤ T := by
      by_contra hgt; push Not at hgt
      have hgap := hgap_T_gt n hgt
      have hm1 : ‖stereoInv (ω kj) - (stereoInv (ω k₀) + O (Λ.point m.1))‖ < η := by
        simpa [hm_eq] using (hψ_match m).2
      have hm2 : ‖stereoInv (ω ki) - (stereoInv (ω k₀) + O (Λ.point n_i.1))‖ < η := by
        simpa [hni_eq] using (hψ_match n_i).2
      have heq : O (Λ.point n) =
          ((stereoInv (ω kj) - stereoInv (ω ki)) -
            (stereoInv (ω kj) - (stereoInv (ω k₀) + O (Λ.point m.1)))) +
          (stereoInv (ω ki) - (stereoInv (ω k₀) + O (Λ.point n_i.1))) := by
        dsimp [n]; rw [unitLattice_point_sub, map_sub]; abel
      have h1 : ‖O (Λ.point n)‖ ≤
          ‖(stereoInv (ω kj) - stereoInv (ω ki)) -
            (stereoInv (ω kj) - (stereoInv (ω k₀) + O (Λ.point m.1)))‖ +
          ‖stereoInv (ω ki) - (stereoInv (ω k₀) + O (Λ.point n_i.1))‖ := by
        rw [congr_arg norm heq]; exact norm_add_le _ _
      have h2 : ‖(stereoInv (ω kj) - stereoInv (ω ki)) -
            (stereoInv (ω kj) - (stereoInv (ω k₀) + O (Λ.point m.1)))‖ ≤
          ‖stereoInv (ω kj) - stereoInv (ω ki)‖ +
          ‖stereoInv (ω kj) - (stereoInv (ω k₀) + O (Λ.point m.1))‖ := norm_sub_le _ _
      rw [O.norm_map] at h1
      have hdiff_st : ‖stereoInv (ω kj) - stereoInv (ω ki)‖ < T + η := by
        rw [show stereoInv (ω kj) = R • M.invExp z (x j) from hkj_st,
          show stereoInv (ω ki) = R • M.invExp z (x i) from hki_st]
        exact hdiff_lt
      linarith
    refine ⟨n, hn_le, ?_⟩
    have hsub : (⟨n_i.1 + n, hn_add_mem n hn_le⟩ : S_big) = m :=
      Subtype.ext (by dsimp [n]; abel)
    rw [hsub, hm_eq]
  -- Step 5: Assemble `IsGoodParticle M Λ x T δ i`.
  -- Define `φ : Fin N → (Fin d → ℤ)` by classical choice from `hmem_of_window`.
  let φ : Fin N → (Fin d → ℤ) := fun j =>
    if h : ∃ (n : Fin d → ℤ) (hn : ‖Λ.point n‖ ≤ T),
        (e.symm j).1 = (ψ ⟨n_i.1 + n, hn_add_mem n hn⟩).1
    then Classical.choose h
    else 0
  have hφ_unique : ∀ {j : Fin N} {n₁ n₂ : Fin d → ℤ}
      (h1 : ‖Λ.point n₁‖ ≤ T) (h2 : ‖Λ.point n₂‖ ≤ T),
      (e.symm j).1 = (ψ ⟨n_i.1 + n₁, hn_add_mem n₁ h1⟩).1 →
      (e.symm j).1 = (ψ ⟨n_i.1 + n₂, hn_add_mem n₂ h2⟩).1 →
      n₁ = n₂ := by
    intro j n₁ n₂ h1 h2 he1 he2
    have hfin : ψ ⟨n_i.1 + n₁, hn_add_mem n₁ h1⟩ = ψ ⟨n_i.1 + n₂, hn_add_mem n₂ h2⟩ :=
      Fin.ext (he1.symm.trans he2)
    have hsub := congr_arg Subtype.val (hψ_inj hfin)
    exact add_left_cancel hsub
  have hφ_spec : ∀ {j : Fin N} {n : Fin d → ℤ} (hn : ‖Λ.point n‖ ≤ T),
      (e.symm j).1 = (ψ ⟨n_i.1 + n, hn_add_mem n hn⟩).1 → φ j = n := by
    intro j n hn heq
    have hex : ∃ (n' : Fin d → ℤ) (hn' : ‖Λ.point n'‖ ≤ T),
        (e.symm j).1 = (ψ ⟨n_i.1 + n', hn_add_mem n' hn'⟩).1 := ⟨n, hn, heq⟩
    dsimp only [φ]
    simp only [hex, ↓reduceDIte]
    rcases Classical.choose_spec hex with ⟨hn', heq'⟩
    exact hφ_unique hn' hn heq' heq
  -- Both windows coincide.
  have hwin_eq : M.intrinsicWindowIdx x T i = M.chordalWindowIdx x T i := by
    ext j
    constructor
    · intro hj
      rcases hmem_of_window j (Or.inl hj) with ⟨n, hn, heq⟩
      rcases hj_prop n hn with ⟨hknN, _, _, _, hch_lt, _, _⟩
      have hjeq : j = e ⟨(ψ ⟨n_i.1 + n, hn_add_mem n hn⟩).1, hknN⟩ := by
        have hfin : e.symm j = ⟨(ψ ⟨n_i.1 + n, hn_add_mem n hn⟩).1, hknN⟩ := Fin.ext heq
        rw [← hfin, Equiv.apply_symm_apply]
      rw [hjeq]
      simp only [HomogeneousManifold.chordalWindowIdx, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hch_lt.le
    · intro hj
      rcases hmem_of_window j (Or.inr hj) with ⟨n, hn, heq⟩
      rcases hj_prop n hn with ⟨hknN, _, hij_ne, hgeod_lt, _, _, _⟩
      have hjeq : j = e ⟨(ψ ⟨n_i.1 + n, hn_add_mem n hn⟩).1, hknN⟩ := by
        have hfin : e.symm j = ⟨(ψ ⟨n_i.1 + n, hn_add_mem n hn⟩).1, hknN⟩ := Fin.ext heq
        rw [← hfin, Equiv.apply_symm_apply]
      rw [hjeq]
      simp only [HomogeneousManifold.intrinsicWindowIdx, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hij_ne, hgeod_lt.le⟩
  refine ⟨hwin_eq, ?_, O_i, φ, ?_, ?_, ?_, ?_⟩
  · -- Strict `<` bounds on every `j ∈ intrinsicWindowIdx`
    intro j hj
    rcases hmem_of_window j (Or.inl hj) with ⟨n, hn, heq⟩
    rcases hj_prop n hn with ⟨hknN, _, _, hgeod_lt, hch_lt, _, _⟩
    have hjeq : j = e ⟨(ψ ⟨n_i.1 + n, hn_add_mem n hn⟩).1, hknN⟩ := by
      have hfin : e.symm j = ⟨(ψ ⟨n_i.1 + n, hn_add_mem n hn⟩).1, hknN⟩ := Fin.ext heq
      rw [← hfin, Equiv.apply_symm_apply]
    rw [hjeq]; exact ⟨hgeod_lt, hch_lt⟩
  · -- `φ i = 0`
    have h0_le : ‖Λ.point 0‖ ≤ T := by rw [unitLattice_point_zero, norm_zero]; exact hT.le
    have hsub : (⟨n_i.1 + 0, hn_add_mem 0 h0_le⟩ : S_big) = n_i := Subtype.ext (add_zero _)
    exact hφ_spec h0_le (by rw [hsub, hni_eq])
  · -- `Set.InjOn φ intrinsicWindowIdx`
    intro j₁ hj₁ j₂ hj₂ hφeq
    rcases hmem_of_window j₁ (Or.inl hj₁) with ⟨n₁, hn₁, he₁⟩
    rcases hmem_of_window j₂ (Or.inl hj₂) with ⟨n₂, hn₂, he₂⟩
    have h1 : φ j₁ = n₁ := hφ_spec hn₁ he₁
    have h2 : φ j₂ = n₂ := hφ_spec hn₂ he₂
    have hn_eq : n₁ = n₂ := h1.symm.trans (hφeq.trans h2)
    subst hn_eq
    exact e.symm.injective (Fin.ext (he₁.trans he₂.symm))
  · -- Image of `φ` equals `{ n | ‖Λ.point n‖ ≤ T }`
    ext n
    simp only [Set.mem_image, Finset.mem_coe, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨j, hj, rfl⟩
      rcases hmem_of_window j (Or.inl hj) with ⟨n', hn', he'⟩
      rw [hφ_spec hn' he']; exact hn'
    · intro hn
      rcases hj_prop n hn with ⟨hknN, _, hij_ne, hgeod_lt, _, _, _⟩
      let j := e ⟨(ψ ⟨n_i.1 + n, hn_add_mem n hn⟩).1, hknN⟩
      have hj_mem : j ∈ M.intrinsicWindowIdx x T i := by
        simp only [HomogeneousManifold.intrinsicWindowIdx, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hij_ne, hgeod_lt.le⟩
      refine ⟨j, hj_mem, hφ_spec hn ?_⟩
      simp [j]
  · -- Approximation in both `invExp` and `tanProj`
    intro j hj
    rcases hmem_of_window j (Or.inl hj) with ⟨n, hn, heq⟩
    rcases hj_prop n hn with ⟨hknN, _, _, _, _, hinv, htan⟩
    have hjeq : j = e ⟨(ψ ⟨n_i.1 + n, hn_add_mem n hn⟩).1, hknN⟩ := by
      have hfin : e.symm j = ⟨(ψ ⟨n_i.1 + n, hn_add_mem n hn⟩).1, hknN⟩ := Fin.ext heq
      rw [← hfin, Equiv.apply_symm_apply]
    rw [hφ_spec hn heq, hjeq]
    exact ⟨hinv, htan⟩

/-! ### Cauchy--Schwarz + Portmanteau ⇒ `(badIdx.card : ℝ) / N → 0` -/

/-- Elementary Cauchy--Schwarz inequality `(∫ g)^2 ≤ μ(S) * ∫ g^2` for a function supported on `S`. -/
lemma cauchy_schwarz_support {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {S : Set α} (hS : MeasurableSet S) {g : α → ℝ}
    (hg_int : Integrable g μ) (hg2_int : Integrable (fun z => (g z) ^ 2) μ)
    (hsupp : ∀ z, z ∉ S → g z = 0) :
    (∫ z, g z ∂μ) ^ 2 ≤ (μ S).toReal * ∫ z, (g z) ^ 2 ∂μ := by
  let a : ℝ := (μ S).toReal
  let b : ℝ := ∫ z, g z ∂μ
  let c : ℝ := ∫ z, (g z) ^ 2 ∂μ
  have ha_nn : 0 ≤ a := ENNReal.toReal_nonneg
  have hc_nn : 0 ≤ c := integral_nonneg fun _ => sq_nonneg _
  by_cases ha0 : a = 0
  · have hμS : μ S = 0 := by
      have hne : μ S ≠ ⊤ := measure_ne_top μ S
      exact (ENNReal.toReal_eq_zero_iff (μ S)).mp ha0 |>.resolve_right hne
    have hg0 : g =ᵐ[μ] fun _ => (0 : ℝ) := by
      rw [Filter.EventuallyEq, ae_iff]
      refine measure_mono_null ?_ hμS
      intro z hz
      by_contra hnot
      exact hz (hsupp z hnot)
    have hb0 : b = 0 := by
      dsimp [b]; rw [integral_congr_ae hg0, integral_zero]
    change b ^ 2 ≤ a * c
    rw [hb0, ha0]; norm_num
  · have ha_pos : 0 < a := lt_of_le_of_ne ha_nn (Ne.symm ha0)
    let ind : α → ℝ := S.indicator (fun _ => (1 : ℝ))
    have hind_int : Integrable ind μ :=
      (integrable_const (1 : ℝ)).indicator hS
    have hind2_int : Integrable (fun z => (ind z) ^ 2) μ := by
      have heq : (fun z => (ind z) ^ 2) = ind := by
        ext z; dsimp [ind]; by_cases h : z ∈ S <;> simp [h]
      rw [heq]; exact hind_int
    have hindg_eq : (fun z => ind z * g z) = g := by
      ext z; dsimp [ind]; by_cases h : z ∈ S
      · simp [h]
      · simp [h, hsupp z h]
    have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * a - 2 * t * b + c := fun t => by
      have hnn : 0 ≤ ∫ z, (t * ind z - g z) ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
      have hexp : (fun z => (t * ind z - g z) ^ 2) =
          fun z => (t ^ 2 * (ind z) ^ 2 - 2 * t * g z) + (g z) ^ 2 := by
        ext z
        have hmul : ind z * g z = g z := congr_fun hindg_eq z
        calc (t * ind z - g z) ^ 2
            = t ^ 2 * (ind z) ^ 2 - 2 * t * (ind z * g z) + (g z) ^ 2 := by ring
          _ = (t ^ 2 * (ind z) ^ 2 - 2 * t * g z) + (g z) ^ 2 := by rw [hmul]
      have h1 : (∫ z, (t * ind z - g z) ^ 2 ∂μ) =
          (∫ z, (t ^ 2 * (ind z) ^ 2 - 2 * t * g z) ∂μ) + ∫ z, (g z) ^ 2 ∂μ := by
        rw [hexp]
        exact integral_add ((hind2_int.const_mul (t ^ 2)).sub (hg_int.const_mul (2 * t))) hg2_int
      have h2 : (∫ z, (t ^ 2 * (ind z) ^ 2 - 2 * t * g z) ∂μ) =
          t ^ 2 * (∫ z, (ind z) ^ 2 ∂μ) - 2 * t * (∫ z, g z ∂μ) := by
        rw [integral_sub (hind2_int.const_mul (t ^ 2)) (hg_int.const_mul (2 * t)),
          integral_const_mul, integral_const_mul]
      have hind2_val : ∫ z, (ind z) ^ 2 ∂μ = a := by
        have heq : (fun z => (ind z) ^ 2) = ind := by
          ext z; dsimp [ind]; by_cases h : z ∈ S <;> simp [h]
        rw [heq]
        simp [ind, a, integral_indicator_const _ hS, Measure.real]
      rw [h1, h2, hind2_val] at hnn
      exact hnn
    have hspec := hquad (b / a)
    have hsimp : (b / a) ^ 2 * a - 2 * (b / a) * b + c = c - b ^ 2 / a := by
      field_simp [ha_pos.ne']; ring
    rw [hsimp, sub_nonneg, div_le_iff₀ ha_pos] at hspec
    linarith

/-- For every fixed `T > 0` outside `Λ.shellRadii` and every `δ > 0`, the fraction of particles
failing `IsGoodParticle M Λ (X N).1 T δ` tends to `0` as `N → ∞`. -/
lemma fixed_T_delta_bad_fraction_tendsto_zero {d m : ℕ} (Λ : UnitLattice d)
    (M : HomogeneousManifold d m) (X : ∀ N : ℕ, Config M.carrier N)
    (hmag : IsMagicLattice d Λ)
    (hsat : ∀ t : ℝ, 0 < t →
      Tendsto (fun N : ℕ => gaussH M.vol d (X N).1 t) atTop (nhds (Λ.thetaSeries t)))
    (hweak : ∀ {φ : ℕ → ℕ}, StrictMono φ → ∀ {P : ProbabilityMeasure (Cfg d)},
      Tendsto (fun j => cloudMeasure M (X (φ j))) atTop (nhds P) →
      ∀ᵐ ω ∂(P : Measure (Cfg d)),
        IsNormOrdered ω ∧ LocallyFinite ω ∧
        (∀ k₁ k₂ : ℕ, k₁ ≠ k₂ → ω k₁ ≠ northPole d → ω k₂ ≠ northPole d →
          ‖stereoInv (ω k₁) - stereoInv (ω k₂)‖ ∈ Λ.shellRadii) ∧
        ∃ (u₀ : Euc d) (O : Euc d ≃ₗᵢ[ℝ] Euc d),
          cloudSupp ω = { x : Euc d | ∃ n : Fin d → ℤ, x = u₀ + O (Λ.point n) })
    {T δ : ℝ} (hT : 0 < T) (hT_not : T ∉ Λ.shellRadii) (hδ : 0 < δ) :
    Tendsto (fun N : ℕ => ((badIdx M Λ (X N).1 T δ).card : ℝ) / (N : ℝ)) atTop (nhds 0) := by
  have hd : 2 ≤ d := isMagicLattice_two_le hmag
  have : IsProbabilityMeasure M.probMeasure := probMeasure_isProbabilityMeasure M
  -- Set up geometric parameters `(b, T_big, η, S_big)` and open set `W_all`.
  rcases unitLattice_rmin Λ with ⟨r_min, hr_pos, _⟩
  rcases unitLattice_covering_radius Λ with ⟨b_Λ, hb_Λ_pos, hb_Λ_cov⟩
  let b : ℝ := max b_Λ 1 + 1
  have hb_ge1 : 1 ≤ b := by dsimp [b]; linarith [le_max_right b_Λ 1]
  have hb_cov : ∀ (u₀ : Euc d) (O : Euc d ≃ₗᵢ[ℝ] Euc d), ∃ n₀ : Fin d → ℤ, ‖u₀ + O (Λ.point n₀)‖ < b := by
    intro u₀ O
    rcases hb_Λ_cov u₀ O with ⟨n₀, hn₀⟩
    exact ⟨n₀, lt_of_lt_of_le hn₀ (by dsimp [b]; linarith [le_max_left b_Λ 1])⟩
  -- Pick `M_big : ℕ` so that `T_big = √(2 M_big + 1) / evenScale d ≥ T + b + 4`.
  have hsc_pos : 0 < evenScale d := evenScale_pos d
  let M_big : ℕ := Nat.ceil (((T + b + 4) * evenScale d) ^ 2)
  let T_big : ℝ := Real.sqrt (2 * (M_big : ℝ) + 1) / evenScale d
  have hT_big_ge : T + b + 4 ≤ T_big := by
    dsimp only [T_big]
    rw [le_div_iff₀ hsc_pos]
    have hsq : ((T + b + 4) * evenScale d) ^ 2 ≤ 2 * (M_big : ℝ) + 1 := by
      have h1 : ((T + b + 4) * evenScale d) ^ 2 ≤ (M_big : ℝ) := Nat.le_ceil _
      have h2 : (0 : ℝ) ≤ (M_big : ℝ) := Nat.cast_nonneg _
      linarith
    have hnn : 0 ≤ (T + b + 4) * evenScale d := by positivity
    calc (T + b + 4) * evenScale d
        = Real.sqrt (((T + b + 4) * evenScale d) ^ 2) := (Real.sqrt_sq hnn).symm
      _ ≤ Real.sqrt (2 * (M_big : ℝ) + 1) := Real.sqrt_le_sqrt hsq
  have hT_big_pos : 0 < T_big := by linarith
  have hT_big_not : T_big ∉ Λ.shellRadii := magic_odd_not_mem_shellRadii hmag M_big
  -- Positive spectral gaps around `T` and `T_big`:
  rcases Metric.isOpen_iff.mp (isClosed_shellRadii Λ).isOpen_compl T hT_not with ⟨γ₁, hγ₁_pos, hγ₁⟩
  rcases Metric.isOpen_iff.mp (isClosed_shellRadii Λ).isOpen_compl T_big hT_big_not with ⟨γ₂, hγ₂_pos, hγ₂⟩
  let η : ℝ := min (min (min (γ₁ / 4) (γ₂ / 4)) (min (T / 4) (T_big / 4)))
    (min (min (r_min / 8) (δ / 4)) (1 / 4))
  have hη_pos : 0 < η := by
    dsimp [η]; positivity
  have hη_le1 : η ≤ 1 / 4 := (min_le_right _ _).trans (min_le_right _ _)
  have hη_le_δ : 4 * η ≤ δ := by
    have : η ≤ δ / 4 := ((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_right _ _)
    linarith
  have hgap_T_le : ∀ n : Fin d → ℤ, ‖Λ.point n‖ ≤ T → ‖Λ.point n‖ ≤ T - 4 * η := fun n hn => by
    have h4T : 4 * η ≤ T := by
      have : η ≤ T / 4 := ((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
      linarith
    have h4γ₁ : 4 * η ≤ γ₁ := by
      have : η ≤ γ₁ / 4 := ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
      linarith
    by_cases h0 : n = 0
    · rw [h0, unitLattice_point_zero, norm_zero]; linarith
    · have hmem : ‖Λ.point n‖ ∈ Λ.shellRadii := ⟨n, h0, rfl⟩
      have hnot : ‖Λ.point n‖ ∉ Metric.ball T γ₁ := fun hb => hγ₁ hb hmem
      rw [Metric.mem_ball, Real.dist_eq, not_lt] at hnot
      rw [abs_of_nonpos (sub_nonpos.mpr hn)] at hnot
      linarith
  have hgap_T_gt : ∀ n : Fin d → ℤ, T < ‖Λ.point n‖ → T + 4 * η ≤ ‖Λ.point n‖ := fun n hn => by
    have h4γ₁ : 4 * η ≤ γ₁ := by
      have : η ≤ γ₁ / 4 := ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
      linarith
    have h0 : n ≠ 0 := by intro h; rw [h, unitLattice_point_zero, norm_zero] at hn; linarith
    have hmem : ‖Λ.point n‖ ∈ Λ.shellRadii := ⟨n, h0, rfl⟩
    have hnot : ‖Λ.point n‖ ∉ Metric.ball T γ₁ := fun hb => hγ₁ hb hmem
    rw [Metric.mem_ball, Real.dist_eq, not_lt] at hnot
    rw [abs_of_pos (sub_pos.mpr hn)] at hnot
    linarith
  have hgap_big_gt : ∀ n : Fin d → ℤ, T_big < ‖Λ.point n‖ → T_big + 4 * η ≤ ‖Λ.point n‖ := fun n hn => by
    have h4γ₂ : 4 * η ≤ γ₂ := by
      have : η ≤ γ₂ / 4 := ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _)
      linarith
    have h0 : n ≠ 0 := by intro h; rw [h, unitLattice_point_zero, norm_zero] at hn; linarith
    have hmem : ‖Λ.point n‖ ∈ Λ.shellRadii := ⟨n, h0, rfl⟩
    have hnot : ‖Λ.point n‖ ∉ Metric.ball T_big γ₂ := fun hb => hγ₂ hb hmem
    rw [Metric.mem_ball, Real.dist_eq, not_lt] at hnot
    rw [abs_of_pos (sub_pos.mpr hn)] at hnot
    linarith
  let S_big : Finset (Fin d → ℤ) := (unitLattice_ball_finite Λ T_big).toFinset
  have hS_big : ∀ n : Fin d → ℤ, n ∈ S_big ↔ ‖Λ.point n‖ ≤ T_big := fun n => by
    simp [S_big]
  let W : Set (Cfg d) := W_all Λ b T_big η S_big
  have hW_open : IsOpen W := isOpen_W_all Λ (by linarith) S_big
  -- Obtain large-`N` constants from `good_of_localCloud_mem_W_all`, `second_moment_bound`, and Ahlfors.
  rcases good_of_localCloud_mem_W_all Λ M hd X hT hδ hb_ge1 hT_big_ge hη_pos hη_le1 hη_le_δ
      hgap_T_le hgap_T_gt hS_big with ⟨N_good, hN_good_pos, hgood⟩
  rcases second_moment_bound Λ M hd X (hsat 1 zero_lt_one) 1 zero_lt_one with ⟨C₂, N_sm, hC₂_pos, hsm⟩
  have hR_top : Tendsto (fun N : ℕ => microScale M.vol d N) atTop atTop :=
    microScale_tendsto_atTop M.vol_pos (by omega)
  let R_ahl : ℝ := max (max (1 / (2 * M.ahlforsRadius)) (1 / (2 * M.shortChordRadius)))
    (max (Real.sqrt M.chordGeodConst / 2) (1 / M.injRadius + 1))
  rcases (Filter.tendsto_atTop.mp hR_top (R_ahl + 1)).exists_forall_of_atTop with ⟨N_ahl, hN_ahl⟩
  let N_start : ℕ := max (max N_good N_sm) (max N_ahl 1)
  -- Proof by contradiction: suppose bad fraction does not converge to `0`.
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  rcases hnot with ⟨ε₀, hε₀_pos, hbad_freq⟩
  -- Extract a strictly increasing subsequence `φ` with `ε₀ ≤ bad_frac (φ j)`.
  have hex_next : ∀ m : ℕ, ∃ N : ℕ, m ≤ N ∧ ε₀ ≤ ((badIdx M Λ (X N).1 T δ).card : ℝ) / (N : ℝ) := by
    intro m
    rcases hbad_freq m with ⟨N, hNm, hdist⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hdist
    exact ⟨N, hNm, hdist⟩
  let φ : ℕ → ℕ := Nat.rec
    (Classical.choose (hex_next N_start))
    (fun _ prev => Classical.choose (hex_next (prev + 1)))
  have hφ_strict : StrictMono φ := strictMono_nat_of_lt_succ fun j =>
    Nat.lt_of_succ_le (Classical.choose_spec (hex_next (φ j + 1))).1
  have hφ_bad : ∀ j : ℕ, ε₀ ≤ ((badIdx M Λ (X (φ j)).1 T δ).card : ℝ) / (Nat.cast (φ j) : ℝ) := by
    intro j
    cases j with
    | zero => exact (Classical.choose_spec (hex_next N_start)).2
    | succ j => exact (Classical.choose_spec (hex_next (φ j + 1))).2
  -- Extract a weakly convergent sub-subsequence `φ' = φ ∘ ψ`.
  rcases exists_weak_subseq (fun j => cloudMeasure M (X (φ j))) with ⟨ψ, P, hψ_strict, htend⟩
  let φ' : ℕ → ℕ := φ ∘ ψ
  have hφ'_strict : StrictMono φ' := hφ_strict.comp hψ_strict
  have hφ'_bad : ∀ j : ℕ, ε₀ ≤ ((badIdx M Λ (X (φ' j)).1 T δ).card : ℝ) / (Nat.cast (φ' j) : ℝ) :=
    fun j => hφ_bad (ψ j)
  -- By `hweak`, `P W = 1`, hence `P Wᶜ = 0`.
  have hP_W_compl : (P : Measure (Cfg d)) Wᶜ = 0 := by
    have hae := hweak hφ'_strict htend
    have hae_W : ∀ᵐ ω ∂(P : Measure (Cfg d)), ω ∈ W := hae.mono fun ω ⟨h1, h2, h3, h4⟩ =>
      isIsometricLattice_mem_W_all Λ hb_cov hT_big_pos hη_pos hgap_big_gt hS_big h1 h2 h3 h4
    rwa [ae_iff] at hae_W
  -- By Portmanteau on closed `Wᶜ`, `limsup P_{φ' j}(Wᶜ) ≤ P(Wᶜ) = 0`.
  have hlim_compl : limsup (fun j => (cloudMeasure M (X (φ' j)) : Measure (Cfg d)) Wᶜ) atTop = 0 :=
    le_antisymm
      ((ProbabilityMeasure.limsup_measure_closed_le_of_tendsto htend hW_open.isClosed_compl).trans_eq hP_W_compl)
      zero_le
  -- Pick a target positive threshold `τ > 0` below the Cauchy--Schwarz lower bound.
  let c_lb : ℝ := (M.ahlforsLowerConst / (2 : ℝ) ^ d) * ε₀
  have hc_lb_pos : 0 < c_lb := by
    have := M.ahlforsLowerConst_pos
    positivity
  let τ : ℝ := c_lb ^ 2 / (2 * C₂)
  have hτ_pos : 0 < τ := by positivity
  have hev_small : ∀ᶠ j in atTop,
      (cloudMeasure M (X (φ' j)) : Measure (Cfg d)) Wᶜ < ENNReal.ofReal τ := by
    have hlt : limsup (fun j => (cloudMeasure M (X (φ' j)) : Measure (Cfg d)) Wᶜ) atTop < ENNReal.ofReal τ := by
      rw [hlim_compl]; exact ENNReal.ofReal_pos.mpr hτ_pos
    exact eventually_lt_of_limsup_lt hlt
  have hev_ge : ∀ᶠ j in atTop, N_start ≤ φ' j :=
    hφ'_strict.tendsto_atTop.eventually (eventually_ge_atTop N_start)
  rcases (hev_small.and hev_ge).exists with ⟨j, hj_small, hj_ge⟩
  -- Now derive `c_lb ^ 2 ≤ τ * C₂ = c_lb ^ 2 / 2` at `N := φ' j`, contradiction.
  set N : ℕ := φ' j
  have hN_good : N_good ≤ N := (le_trans (le_max_left _ _) (le_max_left _ _)).trans hj_ge
  have hN_sm : N_sm ≤ N := (le_trans (le_max_right _ _) (le_max_left _ _)).trans hj_ge
  have hN_ahl_le : N_ahl ≤ N := (le_trans (le_max_left _ _) (le_max_right _ _)).trans hj_ge
  have hN_pos : 0 < N := lt_of_lt_of_le zero_lt_one ((le_trans (le_max_right _ _) (le_max_right _ _)).trans hj_ge)
  let R : ℝ := microScale M.vol d N
  have hR_pos : 0 < R := microScale_pos M.vol_pos hN_pos
  have hR_gt : R_ahl < R := lt_of_lt_of_le (by linarith) (hN_ahl N hN_ahl_le)
  have hahl_rad_pos : 0 < M.ahlforsRadius := M.ahlforsRadius_pos
  have hsc_rad_pos : 0 < M.shortChordRadius := M.shortChordRadius_pos
  have hrad_ahl : 1 / (2 * R) ≤ M.ahlforsRadius := by
    have h1 : 1 / (2 * M.ahlforsRadius) < R :=
      lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hR_gt
    rw [div_le_iff₀ (by positivity)]
    have := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * M.ahlforsRadius)).mp h1
    linarith
  have hrad_short : 1 / (2 * R) ≤ M.shortChordRadius := by
    have h1 : 1 / (2 * M.shortChordRadius) < R :=
      lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hR_gt
    rw [div_le_iff₀ (by positivity)]
    have := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * M.shortChordRadius)).mp h1
    linarith
  have hrad_quad : M.chordGeodConst * (1 / (2 * R)) ^ 2 ≤ 1 := by
    have h1 : Real.sqrt M.chordGeodConst / 2 < R :=
      lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hR_gt
    have h2 : Real.sqrt M.chordGeodConst < 2 * R := by linarith
    have h3 : M.chordGeodConst < (2 * R) ^ 2 := by
      have := pow_lt_pow_left₀ h2 (Real.sqrt_nonneg _) (by norm_num : 2 ≠ 0)
      rwa [Real.sq_sqrt M.chordGeodConst_pos.le] at this
    rw [div_pow, one_pow, mul_div_assoc', div_le_one (by positivity)]
    linarith
  have hrad_inj : 1 / R < M.injRadius := by
    have h1 : 1 / M.injRadius < R := by
      have := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hR_gt
      linarith
    rw [div_lt_iff₀ hR_pos]
    have := (div_lt_iff₀ M.injRadius_pos).mp h1
    linarith
  let B : Finset (Fin N) := badIdx M Λ (X N).1 T δ
  let r : ℝ := 1 / (2 * R)
  have hr_pos : 0 < r := by positivity
  let S : Set (Euc m) := ⋃ i ∈ B, (M.carrier ∩ Metric.ball ((X N).1 i) r)
  have hS_meas : MeasurableSet S :=
    Finset.measurableSet_biUnion B fun i _ => M.isCompact.measurableSet.inter Metric.isOpen_ball.measurableSet
  -- Inclusion `S ⊆ localCloud⁻¹ Wᶜ`:
  have hS_sub : S ⊆ localCloud M (X N).1 ⁻¹' Wᶜ := by
    intro z hz
    simp only [S, Set.mem_iUnion, Set.mem_inter_iff, Metric.mem_ball, dist_eq_norm] at hz
    rcases hz with ⟨i, hiB, hz_mem, hz_ball⟩
    simp only [Set.mem_preimage, Set.mem_compl_iff]
    intro hW_z
    have hgood_i := hgood N hN_good z hz_mem i hW_z hz_ball
    simp only [B, badIdx, Finset.mem_filter, Finset.mem_univ, true_and] at hiB
    exact hiB hgood_i
  have hS_prob_lt : (M.probMeasure S).toReal ≤ τ := by
    have hle : M.probMeasure S ≤ (cloudMeasure M (X N) : Measure (Cfg d)) Wᶜ := by
      change M.probMeasure S ≤ Measure.map (localCloud M (X N).1) M.probMeasure Wᶜ
      rw [Measure.map_apply (measurable_localCloud M (X N)) hW_open.isClosed_compl.measurableSet]
      exact measure_mono hS_sub
    have hlt : M.probMeasure S < ENNReal.ofReal τ := lt_of_le_of_lt hle hj_small
    exact (ENNReal.toReal_le_of_le_ofReal hτ_pos.le hlt.le)
  -- Define multiplicity function `g z := ∑ i ∈ B, (M.carrier ∩ ball (x_i, r)).indicator 1 z`.
  let g : Euc m → ℝ := fun z =>
    ∑ i ∈ B, (M.carrier ∩ Metric.ball ((X N).1 i) r).indicator (fun _ => (1 : ℝ)) z
  have hg_int : Integrable g M.probMeasure :=
    integrable_finsetSum B fun i _ =>
      (integrable_const (1 : ℝ)).indicator (M.isCompact.measurableSet.inter Metric.isOpen_ball.measurableSet)
  have hg2_int : Integrable (fun z => (g z) ^ 2) M.probMeasure := by
    have hmeas : AEStronglyMeasurable (fun z => (g z) ^ 2) M.probMeasure :=
      (hg_int.aestronglyMeasurable.pow 2)
    refine Integrable.of_bound hmeas ((B.card : ℝ) ^ 2) ?_
    refine Filter.Eventually.of_forall fun z => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hle : g z ≤ (B.card : ℝ) := by
      calc g z ≤ ∑ _i ∈ B, (1 : ℝ) := Finset.sum_le_sum fun i _ => by
              by_cases h : z ∈ M.carrier ∩ Metric.ball ((X N).1 i) r <;> simp [h]
        _ = (B.card : ℝ) := by simp
    exact pow_le_pow_left₀ (Finset.sum_nonneg fun i _ => by
      by_cases h : z ∈ M.carrier ∩ Metric.ball ((X N).1 i) r <;> simp [h]) hle 2
  have hg_supp : ∀ z, z ∉ S → g z = 0 := fun z hz => by
    refine Finset.sum_eq_zero fun i hi => ?_
    have hnot : z ∉ M.carrier ∩ Metric.ball ((X N).1 i) r := fun hm =>
      hz (Set.mem_biUnion hi hm)
    simp [hnot]
  -- First moment lower bound from `M.ahlfors_lower`:
  have h1st : c_lb ≤ ∫ z, g z ∂M.probMeasure := by
    rw [integral_finsetSum B fun i _ =>
      (integrable_const (1 : ℝ)).indicator (M.isCompact.measurableSet.inter Metric.isOpen_ball.measurableSet)]
    have hterm : ∀ i ∈ B,
        (M.ahlforsLowerConst / (2 : ℝ) ^ d) / (N : ℝ) ≤
          ∫ z, (M.carrier ∩ Metric.ball ((X N).1 i) r).indicator (fun _ => (1 : ℝ)) z ∂M.probMeasure := fun i _ => by
      rw [integral_indicator_const _ (M.isCompact.measurableSet.inter Metric.isOpen_ball.measurableSet),
        smul_eq_mul, mul_one, Measure.real]
      have hprob_eq : (M.probMeasure (M.carrier ∩ Metric.ball ((X N).1 i) r)).toReal =
          (M.volMeasure (M.carrier ∩ Metric.ball ((X N).1 i) r)).toReal / M.vol := by
        simp only [HomogeneousManifold.probMeasure, Measure.smul_apply, smul_eq_mul,
          ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal M.vol_pos.le]
        ring
      rw [hprob_eq]
      have hahl := M.ahlfors_lower ((X N).1 i) ((X N).2.1 i) r hr_pos hrad_ahl
      have hRd : R ^ d = (N : ℝ) / M.vol := by
        dsimp only [R, microScale]
        rw [← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg (Nat.cast_nonneg _) M.vol_pos.le)]
        have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        rw [one_div_mul_cancel hd0, Real.rpow_one]
      have hrd : r ^ d = M.vol / ((2 : ℝ) ^ d * (N : ℝ)) := by
        dsimp only [r]
        rw [div_pow, one_pow, mul_pow, hRd]
        have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
        field_simp [M.vol_pos.ne', hN0]
      have hdiv : (M.ahlforsLowerConst * r ^ d) / M.vol ≤
          (M.volMeasure (M.carrier ∩ Metric.ball ((X N).1 i) r)).toReal / M.vol :=
        div_le_div_of_nonneg_right hahl M.vol_pos.le
      have hsimpl : (M.ahlforsLowerConst * r ^ d) / M.vol =
          (M.ahlforsLowerConst / (2 : ℝ) ^ d) / (N : ℝ) := by
        rw [hrd]
        have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
        field_simp [M.vol_pos.ne', hN0]
      linarith
    calc c_lb = (M.ahlforsLowerConst / (2 : ℝ) ^ d) * ε₀ := rfl
      _ ≤ (M.ahlforsLowerConst / (2 : ℝ) ^ d) * ((B.card : ℝ) / (N : ℝ)) :=
          mul_le_mul_of_nonneg_left (hφ'_bad j) (by have := M.ahlforsLowerConst_pos; positivity)
      _ = ∑ _i ∈ B, (M.ahlforsLowerConst / (2 : ℝ) ^ d) / (N : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ i ∈ B, ∫ z, (M.carrier ∩ Metric.ball ((X N).1 i) r).indicator (fun _ => (1 : ℝ)) z ∂M.probMeasure :=
          Finset.sum_le_sum hterm
  -- Second moment upper bound from `second_moment_bound`:
  have h2nd : ∫ z, (g z) ^ 2 ∂M.probMeasure ≤ C₂ := by
    let f : Euc d → ℝ := radialBump 1 (1 + 1)
    have hf_ext : Continuous (extCont f) :=
      continuous_extCont (radialBump_continuous 1 (1 + 1))
        ⟨1 + 1, by norm_num, fun v hv => radialBump_eq_zero (by norm_num) hv⟩
    have hsm_N := hsm N hN_sm
    -- Rewrite `∫ ω, (∑' k, extCont f (ω k))^2 ∂cloudMeasure` as `∫ z, (∑ i, extCont f (rawPt z i))^2 ∂probMeasure`:
    have hrew_int : (∫ ω, (∑' k : ℕ, extCont f (ω k)) ^ 2 ∂(cloudMeasure M (X N) : Measure (Cfg d))) =
        ∫ z, (∑ i : Fin N, extCont f (rawPt M (X N).1 N z i)) ^ 2 ∂M.probMeasure := by
      have htsum_eq : ∀ z : Euc m,
          (∑' k : ℕ, extCont f (localCloud M (X N).1 z k)) =
            ∑ i : Fin N, extCont f (rawPt M (X N).1 N z i) := fun z =>
        sortVec_tsum_eq (rawPt M (X N).1 N z) (extCont_northPole f)
      have hcont_N : Continuous (fun ω : Cfg d => (∑ k ∈ Finset.range N, extCont f (ω k)) ^ 2) :=
        (continuous_finsetSum _ fun k _ => hf_ext.comp (continuous_apply k)).pow 2
      have hmeas_sum : AEStronglyMeasurable (fun ω : Cfg d => (∑' k : ℕ, extCont f (ω k)) ^ 2)
          (Measure.map (localCloud M (X N).1) M.probMeasure) := by
        have hae_eq : (fun ω : Cfg d => (∑' k : ℕ, extCont f (ω k)) ^ 2) =ᵐ[Measure.map (localCloud M (X N).1) M.probMeasure]
            (fun ω : Cfg d => (∑ k ∈ Finset.range N, extCont f (ω k)) ^ 2) := by
          have hset : MeasurableSet { ω : Cfg d | ∀ k : ℕ, N ≤ k → ω k = northPole d } := by
            have : { ω : Cfg d | ∀ k : ℕ, N ≤ k → ω k = northPole d } =
                ⋂ (k : { k : ℕ // N ≤ k }), { ω : Cfg d | ω k.1 = northPole d } := by ext ω; simp
            rw [this]
            exact MeasurableSet.iInter fun k => (isClosed_eq (continuous_apply k.1) continuous_const).measurableSet
          have h1 : Measure.map (localCloud M (X N).1) M.probMeasure
              { ω : Cfg d | ∀ k : ℕ, N ≤ k → ω k = northPole d } = 1 := by
            rw [Measure.map_apply (measurable_localCloud M (X N)) hset]
            have huniv : localCloud M (X N).1 ⁻¹' { ω : Cfg d | ∀ k : ℕ, N ≤ k → ω k = northPole d } = Set.univ := by
              ext z; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
              intro k hk; simp [localCloud, sortVec, not_lt.mpr hk]
            rw [huniv, measure_univ]
          have hae : ∀ᵐ ω ∂Measure.map (localCloud M (X N).1) M.probMeasure,
              ∀ k : ℕ, N ≤ k → ω k = northPole d := by
            rw [ae_iff]
            have hcomp := measure_compl (μ := Measure.map (localCloud M (X N).1) M.probMeasure) hset
              (measure_ne_top _ _)
            rw [measure_univ, h1, tsub_self] at hcomp; exact hcomp
          exact hae.mono fun ω hω => by
            have hts : (∑' k : ℕ, extCont f (ω k)) = ∑ k ∈ Finset.range N, extCont f (ω k) :=
              tsum_eq_sum fun k hk => by
                simp only [Finset.mem_range, not_lt] at hk
                rw [hω k hk, extCont_northPole]
            dsimp only
            rw [hts]
        exact hcont_N.aestronglyMeasurable.congr hae_eq.symm
      change (∫ ω, (∑' k : ℕ, extCont f (ω k)) ^ 2 ∂Measure.map (localCloud M (X N).1) M.probMeasure) = _
      rw [integral_map (measurable_localCloud M (X N)).aemeasurable hmeas_sum]
      exact integral_congr_ae (Filter.Eventually.of_forall fun z => by dsimp only; rw [htsum_eq z])
    rw [hrew_int] at hsm_N
    have hint_rhs : Integrable (fun z => (∑ i : Fin N, extCont f (rawPt M (X N).1 N z i)) ^ 2) M.probMeasure := by
      have hm : Measurable (fun z => (∑ i : Fin N, extCont f (rawPt M (X N).1 N z i)) ^ 2) :=
        (Finset.measurable_sum Finset.univ fun i _ => hf_ext.measurable.comp (measurable_rawPt M (X N) i)).pow_const 2
      refine Integrable.of_bound hm.aestronglyMeasurable ((N : ℝ) ^ 2) ?_
      refine Filter.Eventually.of_forall fun z => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have hle : ∑ i : Fin N, extCont f (rawPt M (X N).1 N z i) ≤ (N : ℝ) := by
        calc ∑ i : Fin N, extCont f (rawPt M (X N).1 N z i)
            ≤ ∑ _i : Fin N, (1 : ℝ) := Finset.sum_le_sum fun i _ => by
                unfold extCont; split_ifs
                · norm_num
                · exact radialBump_le_one 1 (1 + 1) _
          _ = (N : ℝ) := by simp
      exact pow_le_pow_left₀ (Finset.sum_nonneg fun i _ => by
        unfold extCont; split_ifs
        · exact le_rfl
        · exact radialBump_nonneg 1 (1 + 1) _) hle 2
    have hpt : ∀ z : Euc m, (g z) ^ 2 ≤ (∑ i : Fin N, extCont f (rawPt M (X N).1 N z i)) ^ 2 := fun z => by
      have hg_nn : 0 ≤ g z := Finset.sum_nonneg fun i _ => by
        by_cases h : z ∈ M.carrier ∩ Metric.ball ((X N).1 i) r <;> simp [h]
      refine pow_le_pow_left₀ hg_nn ?_ 2
      calc g z ≤ ∑ i ∈ B, extCont f (rawPt M (X N).1 N z i) := Finset.sum_le_sum fun i _ => by
              by_cases hz : z ∈ M.carrier ∩ Metric.ball ((X N).1 i) r
              · simp only [hz, Set.indicator_of_mem]
                rcases hz with ⟨hz_mem, hz_ball⟩
                rw [Metric.mem_ball, dist_eq_norm] at hz_ball
                have hcg := M.chord_to_geod z hz_mem ((X N).1 i) ((X N).2.1 i) (hz_ball.le.trans hrad_short)
                have hgeod_lt : (M.geodDist z ((X N).1 i)).toReal < 1 / R := by
                  have hsq : ‖z - (X N).1 i‖ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hz_ball.le 2
                  have hfac : 1 + M.chordGeodConst * ‖z - (X N).1 i‖ ^ 2 ≤ 2 := by
                    have := mul_le_mul_of_nonneg_left hsq M.chordGeodConst_pos.le
                    linarith
                  calc (M.geodDist z ((X N).1 i)).toReal
                      ≤ ‖z - (X N).1 i‖ * 2 := hcg.2.trans (mul_le_mul_of_nonneg_left hfac (norm_nonneg _))
                    _ < r * 2 := mul_lt_mul_of_pos_right hz_ball (by norm_num)
                    _ = 1 / R := by dsimp [r]; field_simp [hR_pos.ne']
                have hinj_lt : (M.geodDist z ((X N).1 i)).toReal < M.injRadius := lt_trans hgeod_lt hrad_inj
                have hraw : rawPt M (X N).1 N z i = stereo (R • M.invExp z ((X N).1 i)) := by
                  simp [rawPt, R, hcg.1, hinj_lt]
                have hnorm_le : ‖R • M.invExp z ((X N).1 i)‖ ≤ 1 := by
                  rw [norm_smul, Real.norm_of_nonneg hR_pos.le,
                    M.invExp_norm z hz_mem ((X N).1 i) ((X N).2.1 i) hcg.1 hinj_lt.le]
                  exact ((lt_div_iff₀' hR_pos).mp hgeod_lt).le
                rw [hraw, extCont_stereo]
                exact (radialBump_eq_one (r₁ := 1) (r₂ := 1 + 1) (by norm_num) hnorm_le).ge
              · simp only [hz, not_false_eq_true, Set.indicator_of_notMem]
                unfold extCont; split_ifs
                · exact le_rfl
                · exact radialBump_nonneg 1 (1 + 1) _
        _ ≤ ∑ i : Fin N, extCont f (rawPt M (X N).1 N z i) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ B) fun i _ _ => by
              unfold extCont; split_ifs
              · exact le_rfl
              · exact radialBump_nonneg 1 (1 + 1) _
    exact (integral_mono hg2_int hint_rhs hpt).trans hsm_N
  -- Combine by Cauchy--Schwarz.
  have hcs := cauchy_schwarz_support hS_meas hg_int hg2_int hg_supp
  have hsq_lb : c_lb ^ 2 ≤ (∫ z, g z ∂M.probMeasure) ^ 2 :=
    pow_le_pow_left₀ hc_lb_pos.le h1st 2
  have hmul_ub : (M.probMeasure S).toReal * (∫ z, (g z) ^ 2 ∂M.probMeasure) ≤ τ * C₂ :=
    mul_le_mul hS_prob_lt h2nd (integral_nonneg fun _ => sq_nonneg _) hτ_pos.le
  have hτC : τ * C₂ = c_lb ^ 2 / 2 := by dsimp [τ]; field_simp [hC₂_pos.ne']
  linarith [hsq_lb.trans (hcs.trans hmul_ub), sq_pos_of_pos hc_lb_pos]

/-! ### The diagonal argument -/

/-- Full local lattice crystallization theorem parameterized by the weak-limit crystalline
rigidity input `hweak` (supplied by `T08_FullLattice.weak_limit_isIsometricLattice`). -/
theorem t08_local_crystallization_of_weak_limit
    (d m : ℕ) (Λ : UnitLattice d) (M : HomogeneousManifold d m)
    (X : ∀ N : ℕ, Config M.carrier N)
    (hmag : IsMagicLattice d Λ)
    (huo : GaussianUniversalOptimality Λ)
    (hnear : NearOptimalAny M.carrier d X)
    (hweak : ∀ {φ : ℕ → ℕ}, StrictMono φ → ∀ {P : ProbabilityMeasure (Cfg d)},
      Tendsto (fun j => cloudMeasure M (X (φ j))) atTop (nhds P) →
      ∀ᵐ ω ∂(P : Measure (Cfg d)),
        IsNormOrdered ω ∧ LocallyFinite ω ∧
        (∀ k₁ k₂ : ℕ, k₁ ≠ k₂ → ω k₁ ≠ northPole d → ω k₂ ≠ northPole d →
          ‖stereoInv (ω k₁) - stereoInv (ω k₂)‖ ∈ Λ.shellRadii) ∧
        ∃ (u₀ : Euc d) (O : Euc d ≃ₗᵢ[ℝ] Euc d),
          cloudSupp ω = { x : Euc d | ∃ n : Fin d → ℤ, x = u₀ + O (Λ.point n) }) :
    ∃ (T δ : ℕ → ℝ) (E : ∀ N : ℕ, Finset (Fin N)),
      Tendsto T atTop atTop ∧
      (∀ N : ℕ, T N ∉ Λ.shellRadii) ∧
      Tendsto (fun N : ℕ => T N / Real.sqrt (microScale M.vol d N)) atTop (nhds 0) ∧
      Tendsto δ atTop (nhds 0) ∧
      (∀ N : ℕ, 0 < δ N) ∧
      Tendsto (fun N : ℕ => ((E N).card : ℝ) / (N : ℝ)) atTop (nhds 0) ∧
      ∀ᶠ N : ℕ in atTop, ∀ i : Fin N, i ∉ E N →
        M.intrinsicWindowIdx (X N).1 (T N) i = M.chordalWindowIdx (X N).1 (T N) i ∧
        (∀ j ∈ M.intrinsicWindowIdx (X N).1 (T N) i,
          (M.geodDist ((X N).1 i) ((X N).1 j)).toReal < T N / microScale M.vol d N ∧
          microScale M.vol d N * ‖(X N).1 i - (X N).1 j‖ < T N) ∧
        ∃ (O : Euc d ≃ₗᵢ[ℝ] Euc d) (φ : Fin N → (Fin d → ℤ)),
          φ i = 0 ∧
          Set.InjOn φ (M.intrinsicWindowIdx (X N).1 (T N) i : Set (Fin N)) ∧
          φ '' (M.intrinsicWindowIdx (X N).1 (T N) i : Set (Fin N)) =
            { n : Fin d → ℤ | ‖Λ.point n‖ ≤ T N } ∧
          ∀ j ∈ M.intrinsicWindowIdx (X N).1 (T N) i,
            ‖microScale M.vol d N • M.invExp ((X N).1 i) ((X N).1 j) - O (Λ.point (φ j))‖ ≤ δ N ∧
            ‖microScale M.vol d N • M.tanProj ((X N).1 i) ((X N).1 j - (X N).1 i) -
              O (Λ.point (φ j))‖ ≤ δ N := by
  have hd : 2 ≤ d := isMagicLattice_two_le hmag
  have hsat := (nearOptimalAny_gaussian_saturation Λ M X hmag huo hnear).1
  have hsc_pos : 0 < evenScale d := evenScale_pos d
  -- Explicit ladder `T_seq k → ∞` outside `Λ.shellRadii`, `δ_seq k = 1 / (k + 1) → 0`.
  let T_seq : ℕ → ℝ := fun k => Real.sqrt (2 * (k : ℝ) + 1) / evenScale d
  let δ_seq : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  have hT_seq_pos : ∀ k : ℕ, 0 < T_seq k := fun k => by dsimp [T_seq]; positivity
  have hT_seq_not : ∀ k : ℕ, T_seq k ∉ Λ.shellRadii := magic_odd_not_mem_shellRadii hmag
  have hδ_seq_pos : ∀ k : ℕ, 0 < δ_seq k := fun k => by dsimp [δ_seq]; positivity
  have hT_seq_top : Tendsto T_seq atTop atTop := by
    dsimp [T_seq]
    have h1 : Tendsto (fun k : ℕ => 2 * (k : ℝ) + 1) atTop atTop :=
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2)).atTop_add tendsto_const_nhds
    have h2 : Tendsto (fun k : ℕ => Real.sqrt (2 * (k : ℝ) + 1)) atTop atTop :=
      (tendsto_atTop_atTop.mpr fun b => ⟨max b 0 ^ 2, fun x hx =>
        le_trans (le_max_left b 0) (by rw [← Real.sqrt_sq (le_max_right b 0)]; exact Real.sqrt_le_sqrt hx)⟩).comp h1
    exact h2.atTop_div_const hsc_pos
  have hδ_seq_zero : Tendsto δ_seq atTop (nhds 0) := by
    dsimp [δ_seq]
    exact tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  -- For each `k`, choose `N_cut k` past which both bad fraction and `T_seq k / √R_N` are `< 1 / (k + 1)`.
  have hR_sqrt_top : Tendsto (fun N : ℕ => Real.sqrt (microScale M.vol d N)) atTop atTop :=
    (tendsto_atTop_atTop.mpr fun b => ⟨max b 0 ^ 2, fun x hx =>
      le_trans (le_max_left b 0) (by rw [← Real.sqrt_sq (le_max_right b 0)]; exact Real.sqrt_le_sqrt hx)⟩).comp
      (microScale_tendsto_atTop M.vol_pos (by omega))
  have hex_cut : ∀ k : ℕ, ∃ N_c : ℕ, ∀ N : ℕ, N_c ≤ N →
      ((badIdx M Λ (X N).1 (T_seq k) (δ_seq k)).card : ℝ) / (N : ℝ) < 1 / ((k : ℝ) + 1) ∧
      T_seq k / Real.sqrt (microScale M.vol d N) < 1 / ((k : ℝ) + 1) := by
    intro k
    have h1 := fixed_T_delta_bad_fraction_tendsto_zero Λ M X hmag hsat hweak
      (hT_seq_pos k) (hT_seq_not k) (hδ_seq_pos k)
    have h2 : Tendsto (fun N : ℕ => T_seq k / Real.sqrt (microScale M.vol d N)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop hR_sqrt_top
    have hev1 : ∀ᶠ N in atTop,
        ((badIdx M Λ (X N).1 (T_seq k) (δ_seq k)).card : ℝ) / (N : ℝ) < 1 / ((k : ℝ) + 1) :=
      (tendsto_order.mp h1).2 _ (hδ_seq_pos k)
    have hev2 : ∀ᶠ N in atTop,
        T_seq k / Real.sqrt (microScale M.vol d N) < 1 / ((k : ℝ) + 1) :=
      (tendsto_order.mp h2).2 _ (hδ_seq_pos k)
    exact (hev1.and hev2).exists_forall_of_atTop
  choose N_cut hN_cut using hex_cut
  -- Strictly increasing cutoff sequence `M_cut k ≥ N_cut k`.
  let M_cut : ℕ → ℕ := Nat.rec (max (N_cut 0) 1) (fun k prev => max (prev + 1) (N_cut (k + 1)))
  have hM_strict : StrictMono M_cut := strictMono_nat_of_lt_succ fun k =>
    Nat.lt_of_succ_le (le_max_left _ _)
  have hM_ge_Ncut : ∀ k : ℕ, N_cut k ≤ M_cut k := fun k => by
    cases k with
    | zero => exact le_max_left _ _
    | succ k => exact le_max_right _ _
  have hM_ex : ∀ N : ℕ, ∃ k : ℕ, N < M_cut (k + 1) := fun N =>
    ⟨N, lt_of_lt_of_le (Nat.lt_succ_self N) (hM_strict.id_le (N + 1))⟩
  let idx : ℕ → ℕ := fun N => Nat.find (hM_ex N)
  have hidx_top : Tendsto idx atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro k
    refine ⟨M_cut k, fun N hN => ?_⟩
    by_contra hlt; push Not at hlt
    have hle : M_cut (idx N + 1) ≤ M_cut k := hM_strict.monotone hlt
    exact not_lt_of_ge (hle.trans hN) (Nat.find_spec (hM_ex N))
  have hidx_cut : ∀ N : ℕ, M_cut 0 ≤ N → N_cut (idx N) ≤ N := fun N hN0 => by
    refine (hM_ge_Ncut (idx N)).trans ?_
    cases h : idx N with
    | zero => exact hN0
    | succ j =>
      have hmin := Nat.find_min (hM_ex N) (show j < idx N by rw [h]; exact Nat.lt_succ_self j)
      exact not_lt.mp hmin
  -- Assemble `T`, `δ`, `E`.
  let T : ℕ → ℝ := fun N => T_seq (idx N)
  let δ : ℕ → ℝ := fun N => δ_seq (idx N)
  let E : ∀ N : ℕ, Finset (Fin N) := fun N => badIdx M Λ (X N).1 (T N) (δ N)
  refine ⟨T, δ, E, hT_seq_top.comp hidx_top, fun N => hT_seq_not (idx N), ?_,
    hδ_seq_zero.comp hidx_top, fun N => hδ_seq_pos (idx N), ?_, ?_⟩
  · -- `T N / √R_N → 0`
    refine squeeze_zero' (Filter.Eventually.of_forall fun N => by dsimp [T]; positivity) ?_
      (hδ_seq_zero.comp hidx_top)
    filter_upwards [eventually_ge_atTop (M_cut 0)] with N hN
    exact (hN_cut (idx N) N (hidx_cut N hN)).2.le
  · -- `#E_N / N → 0`
    refine squeeze_zero' (Filter.Eventually.of_forall fun N => by positivity) ?_
      (hδ_seq_zero.comp hidx_top)
    filter_upwards [eventually_ge_atTop (M_cut 0)] with N hN
    exact (hN_cut (idx N) N (hidx_cut N hN)).1.le
  · -- Goodness of every `i ∉ E N`
    refine Filter.Eventually.of_forall fun N i hi => ?_
    simp only [E, badIdx, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
    exact hi

/-- Theorem 5.7 for near-optimal sequences, given the universal optimality of `Λ` (`huo`) and, for `d = 8` and `d = 24`,
the uniqueness among lattices (`huniq`). -/
theorem t08_universal_local_lattice_crystallization
    (d m : ℕ) (Λ : UnitLattice d) (M : HomogeneousManifold d m)
    (X : ∀ N : ℕ, Config M.carrier N)
    (hmag : IsMagicLattice d Λ)
    (huo : GaussianUniversalOptimality Λ)
    (huniq : d ≠ 2 → GaussianPeriodicUniqueness Λ)
    (hnear : NearOptimalAny M.carrier d X) :
    ∃ (T δ : ℕ → ℝ) (E : ∀ N : ℕ, Finset (Fin N)),
      Tendsto T atTop atTop ∧
      (∀ N : ℕ, T N ∉ Λ.shellRadii) ∧
      Tendsto (fun N : ℕ => T N / Real.sqrt (microScale M.vol d N)) atTop (nhds 0) ∧
      Tendsto δ atTop (nhds 0) ∧
      (∀ N : ℕ, 0 < δ N) ∧
      Tendsto (fun N : ℕ => ((E N).card : ℝ) / (N : ℝ)) atTop (nhds 0) ∧
      ∀ᶠ N : ℕ in atTop, ∀ i : Fin N, i ∉ E N →
        M.intrinsicWindowIdx (X N).1 (T N) i = M.chordalWindowIdx (X N).1 (T N) i ∧
        (∀ j ∈ M.intrinsicWindowIdx (X N).1 (T N) i,
          (M.geodDist ((X N).1 i) ((X N).1 j)).toReal < T N / microScale M.vol d N ∧
          microScale M.vol d N * ‖(X N).1 i - (X N).1 j‖ < T N) ∧
        ∃ (O : Euc d ≃ₗᵢ[ℝ] Euc d) (φ : Fin N → (Fin d → ℤ)),
          φ i = 0 ∧
          Set.InjOn φ (M.intrinsicWindowIdx (X N).1 (T N) i : Set (Fin N)) ∧
          φ '' (M.intrinsicWindowIdx (X N).1 (T N) i : Set (Fin N)) =
            { n : Fin d → ℤ | ‖Λ.point n‖ ≤ T N } ∧
          ∀ j ∈ M.intrinsicWindowIdx (X N).1 (T N) i,
            ‖microScale M.vol d N • M.invExp ((X N).1 i) ((X N).1 j) - O (Λ.point (φ j))‖ ≤ δ N ∧
            ‖microScale M.vol d N • M.tanProj ((X N).1 i) ((X N).1 j - (X N).1 i) -
              O (Λ.point (φ j))‖ ≤ δ N :=
  t08_local_crystallization_of_weak_limit d m Λ M X hmag huo hnear fun {_φ} hφ {_P} htend =>
    (weak_limit_isIsometricLattice Λ M hmag huniq X
      (nearOptimalAny_gaussian_saturation Λ M X hmag huo hnear).1 hφ htend).mono
      fun _ ⟨⟨h1, h2, h3⟩, h4⟩ => ⟨h1, h2, h3, h4⟩

end SphericalCrystallization
