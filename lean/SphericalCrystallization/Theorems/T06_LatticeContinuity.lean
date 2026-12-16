-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SphericalCrystallization.Core.Basic
public import SphericalCrystallization.Theorems.T02_MellinEpstein
public import SphericalCrystallization.Theorems.T03_GaussianSaturation
public import SphericalCrystallization.Theorems.T05_DualFloorBoxDisc
public import SphericalCrystallization.Theorems.T06_FlatCubeBounds
public import SphericalCrystallization.Theorems.T06_FlatCubeAsymptotics
public import SphericalCrystallization.Theorems.T06_LargeTLimit

@[expose] public section

namespace SphericalCrystallization

open scoped BigOperators Topology ENNReal Matrix Classical
open MeasureTheory Filter

/-! ### Part 1: Continuity of `Θ_Γ(t)`, `Z_Γ(s)`, and `Z'_Γ(0)` in the lattice basis -/

/-- The standard cubic unit lattice `ℤ^d`. -/
noncomputable def stdUnitLattice (d : ℕ) : UnitLattice d where
  basis := 1
  det_abs_one := by simp

lemma stdUnitLattice_norm_sq {d : ℕ} (n : Fin d → ℤ) :
    ‖(stdUnitLattice d).point n‖ ^ 2 = ∑ i : Fin d, (n i : ℝ) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  change ‖((1 : Matrix (Fin d) (Fin d) ℝ).mulVec fun j => (n j : ℝ)) i‖ ^ 2 = (n i : ℝ) ^ 2
  rw [Matrix.one_mulVec, Real.norm_eq_abs, sq_abs]

/-- Entrywise convergence of invertible matrices implies entrywise convergence of inverses. -/
lemma tendsto_matrix_inv_of_entrywise {d : ℕ} {Bseq : ℕ → Matrix (Fin d) (Fin d) ℝ}
    {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.det ≠ 0)
    (hlim : ∀ i j : Fin d, Tendsto (fun k => Bseq k i j) atTop (nhds (B i j))) :
    ∀ i j : Fin d, Tendsto (fun k => (Bseq k)⁻¹ i j) atTop (nhds (B⁻¹ i j)) := by
  have hmat : Tendsto Bseq atTop (nhds B) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => hlim i j
  have hdet : Tendsto (fun k => (Bseq k).det) atTop (nhds B.det) :=
    (continuous_id.matrix_det.continuousAt.tendsto).comp hmat
  have hinv_det : Tendsto (fun k => ((Bseq k).det)⁻¹) atTop (nhds (B.det)⁻¹) :=
    hdet.inv₀ hB
  have hadj : ∀ i j : Fin d, Tendsto (fun k => (Bseq k).adjugate i j) atTop (nhds (B.adjugate i j)) := by
    intro i j
    have hcont_adj : Continuous (fun M : Matrix (Fin d) (Fin d) ℝ => M.adjugate i j) := by
      have heq : (fun M : Matrix (Fin d) (Fin d) ℝ => M.adjugate i j) =
          fun M => (Matrix.updateRow M j (Pi.single i 1)).det := by
        ext M; exact Matrix.adjugate_apply M i j
      rw [heq]
      refine continuous_id.matrix_det.comp ?_
      refine continuous_pi fun r => continuous_pi fun c => ?_
      by_cases hr : r = j
      · subst hr
        exact continuous_const.congr fun M =>
          (congr_fun (Matrix.updateRow_self (M := M) (i := r) (b := Pi.single i (1 : ℝ))) c).symm
      · exact ((continuous_apply c).comp (continuous_apply r)).congr fun M =>
          (congr_fun (Matrix.updateRow_ne hr (M := M) (b := Pi.single i (1 : ℝ))) c).symm
    exact (hcont_adj.continuousAt.tendsto).comp hmat
  intro i j
  have hmul := hinv_det.mul (hadj i j)
  rw [Matrix.inv_def B, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
  refine hmul.congr fun k => ?_
  symm
  rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']

/-- Uniform theta-series convergence and uniform exponential tail when `(Γ k).basis → Λ.basis`. -/
lemma tendsto_thetaSeries_of_basis_tendsto {d : ℕ} (hd : 2 ≤ d)
    (Γ : ℕ → UnitLattice d) (Λ : UnitLattice d)
    (hlim : ∀ i j : Fin d, Tendsto (fun k => (Γ k).basis i j) atTop (nhds (Λ.basis i j))) :
    (∀ t : ℝ, 0 < t → Tendsto (fun k => (Γ k).thetaSeries t) atTop (nhds (Λ.thetaSeries t))) ∧
    (∃ (k₀ : ℕ) (c : ℝ), 0 < c ∧ ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, 0 < t →
      (Γ k).thetaSeries t - 1 ≤ (stdUnitLattice d).thetaSeries (c * t) - 1) := by
  have hd_pos : 0 < d := by omega
  have hdet_ne : Λ.basis.det ≠ 0 := by
    intro h0; have := Λ.det_abs_one; rw [h0, abs_zero] at this; norm_num at this
  have hinv_lim := tendsto_matrix_inv_of_entrywise hdet_ne hlim
  have hev_all : ∀ᶠ k in atTop, ∀ i j : Fin d, |(Γ k).basis⁻¹ i j| ≤ |Λ.basis⁻¹ i j| + 1 := by
    rw [eventually_all]
    intro i; rw [eventually_all]; intro j
    have h1 := ((hinv_lim i j).abs).eventually
      (Iio_mem_nhds (by linarith : |Λ.basis⁻¹ i j| < |Λ.basis⁻¹ i j| + 1))
    exact h1.mono fun k hk => hk.le
  rw [Filter.eventually_atTop] at hev_all
  rcases hev_all with ⟨k₀, hk₀⟩
  let M : ℝ := (∑ i : Fin d, ∑ j : Fin d, (|Λ.basis⁻¹ i j| + 1)) + 1
  have hM_pos : 0 < M := by
    have : 0 ≤ ∑ i : Fin d, ∑ j : Fin d, (|Λ.basis⁻¹ i j| + 1) :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
    linarith
  let c : ℝ := ((d : ℝ) * M ^ 2)⁻¹
  have hc_pos : 0 < c := by positivity
  have hnorm_lb : ∀ k : ℕ, k₀ ≤ k → ∀ n : Fin d → ℤ,
      c * ‖(stdUnitLattice d).point n‖ ^ 2 ≤ ‖(Γ k).point n‖ ^ 2 := by
    intro k hk n
    have hdetk : (Γ k).basis.det ≠ 0 := by
      intro h0; have := (Γ k).det_abs_one; rw [h0, abs_zero] at this; norm_num at this
    have hunitk : IsUnit (Γ k).basis.det := isUnit_iff_ne_zero.mpr hdetk
    have hcoord : ∀ i : Fin d, |(n i : ℝ)| ≤ M * ‖(Γ k).point n‖ := by
      intro i
      have hinv : (fun r : Fin d => (n r : ℝ)) = (Γ k).basis⁻¹.mulVec (fun j => ((Γ k).point n) j) := by
        have hpt : (fun j : Fin d => ((Γ k).point n) j) = (Γ k).basis.mulVec (fun r => (n r : ℝ)) := rfl
        rw [hpt, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunitk, Matrix.one_mulVec]
      have hi_eq := congr_fun hinv i
      rw [hi_eq, Matrix.mulVec, dotProduct]
      calc |∑ j : Fin d, (Γ k).basis⁻¹ i j * ((Γ k).point n) j|
          ≤ ∑ j : Fin d, |(Γ k).basis⁻¹ i j * ((Γ k).point n) j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j : Fin d, (|Λ.basis⁻¹ i j| + 1) * ‖(Γ k).point n‖ := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [abs_mul]
            have h1 := hk₀ k hk i j
            have h2 : |((Γ k).point n) j| ≤ ‖(Γ k).point n‖ := by
              simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ((Γ k).point n) j
            exact mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
        _ = (∑ j : Fin d, (|Λ.basis⁻¹ i j| + 1)) * ‖(Γ k).point n‖ := (Finset.sum_mul _ _ _).symm
        _ ≤ M * ‖(Γ k).point n‖ := by
            refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
            have hle := Finset.single_le_sum (f := fun r => ∑ j : Fin d, (|Λ.basis⁻¹ r j| + 1))
              (fun r _ => Finset.sum_nonneg fun j _ => by positivity) (Finset.mem_univ i)
            dsimp [M]; linarith
    rw [stdUnitLattice_norm_sq]
    have hsum_le : ∑ i : Fin d, (n i : ℝ) ^ 2 ≤ (d : ℝ) * M ^ 2 * ‖(Γ k).point n‖ ^ 2 := by
      calc ∑ i : Fin d, (n i : ℝ) ^ 2
          ≤ ∑ _i : Fin d, (M * ‖(Γ k).point n‖) ^ 2 := by
            refine Finset.sum_le_sum fun i _ => ?_
            have h1 := hcoord i
            have h2 := sq_le_sq' (by linarith [abs_nonneg (n i : ℝ), mul_nonneg hM_pos.le (norm_nonneg ((Γ k).point n))]) h1
            simpa [sq_abs] using h2
        _ = (d : ℝ) * M ^ 2 * ‖(Γ k).point n‖ ^ 2 := by
            simp [Finset.sum_const, Fintype.card_fin]; ring
    dsimp [c]
    rw [inv_mul_le_iff₀ (by positivity)]
    linarith
  constructor
  · intro t ht
    have hdom := unitLattice_theta_summable (stdUnitLattice d) (mul_pos hc_pos ht)
    unfold UnitLattice.thetaSeries
    refine tendsto_tsum_of_dominated_convergence hdom (fun n => ?_) ?_
    · have hpt_lim : Tendsto (fun k => (Γ k).point n) atTop (nhds (Λ.point n)) := by
        have h1 : Tendsto (fun k (i : Fin d) => ∑ j : Fin d, (Γ k).basis i j * (n j : ℝ))
            atTop (nhds (fun i : Fin d => ∑ j : Fin d, Λ.basis i j * (n j : ℝ))) :=
          tendsto_pi_nhds.mpr fun i => tendsto_finsetSum _ fun j _ => (hlim i j).mul_const (n j : ℝ)
        exact ((EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.continuousAt.tendsto).comp h1
      have hsq_lim : Tendsto (fun k => -Real.pi * t * ‖(Γ k).point n‖ ^ 2)
          atTop (nhds (-Real.pi * t * ‖Λ.point n‖ ^ 2)) :=
        ((hpt_lim.norm.pow 2).const_mul (-Real.pi * t))
      exact Real.continuous_exp.continuousAt.tendsto.comp hsq_lim
    · filter_upwards [eventually_ge_atTop k₀] with k hk n
      rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
      apply Real.exp_le_exp.mpr
      have h1 := hnorm_lb k hk n
      have hpit : 0 ≤ Real.pi * t := by positivity
      nlinarith
  · refine ⟨k₀, c, hc_pos, fun k hk t ht => ?_⟩
    rw [unitLattice_theta_sub_one_eq (Γ k) ht, unitLattice_theta_sub_one_eq (stdUnitLattice d) (mul_pos hc_pos ht)]
    have hsum1 : Summable (fun n : Fin d → ℤ =>
        if n = 0 then (0 : ℝ) else Real.exp (-Real.pi * t * ‖(Γ k).point n‖ ^ 2)) :=
      Summable.of_nonneg_of_le (fun _ => by split_ifs <;> positivity)
        (fun n => by by_cases h : n = 0 <;> simp [h, Real.exp_nonneg]) (unitLattice_theta_summable (Γ k) ht)
    have hsum2 : Summable (fun n : Fin d → ℤ =>
        if n = 0 then (0 : ℝ) else Real.exp (-Real.pi * (c * t) * ‖(stdUnitLattice d).point n‖ ^ 2)) :=
      Summable.of_nonneg_of_le (fun _ => by split_ifs <;> positivity)
        (fun n => by by_cases h : n = 0 <;> simp [h, Real.exp_nonneg])
        (unitLattice_theta_summable (stdUnitLattice d) (mul_pos hc_pos ht))
    refine hsum1.tsum_le_tsum (fun n => ?_) hsum2
    by_cases hn : n = 0
    · simp [hn]
    · simp only [hn, ↓reduceIte]
      apply Real.exp_le_exp.mpr
      have h1 := hnorm_lb k hk n
      have hpit : 0 ≤ Real.pi * t := by positivity
      nlinarith

/-- Convergence of `∫ t in Ioi 1, ((Γ k).thetaSeries t - 1) * t ^ β` for ANY `β : ℝ`. -/
lemma tendsto_theta_rpow_integral_of_basis_tendsto {d : ℕ} (hd : 2 ≤ d)
    (Γ : ℕ → UnitLattice d) (Λ : UnitLattice d)
    (hlim : ∀ i j : Fin d, Tendsto (fun k => (Γ k).basis i j) atTop (nhds (Λ.basis i j))) (β : ℝ) :
    Tendsto (fun k => ∫ t in Set.Ioi (1 : ℝ), ((Γ k).thetaSeries t - 1) * t ^ β)
      atTop (nhds (∫ t in Set.Ioi (1 : ℝ), (Λ.thetaSeries t - 1) * t ^ β)) := by
  rcases tendsto_thetaSeries_of_basis_tendsto hd Γ Λ hlim with ⟨hth_lim, k₁, c₁, hc₁, hth_dom⟩
  let bound : ℝ → ℝ := fun t => ((stdUnitLattice d).thetaSeries (c₁ * t) - 1) * t ^ β
  have hbound_int : IntegrableOn bound (Set.Ioi 1) volume := by
    rcases unitLattice_theta_sub_one_exp_decay (stdUnitLattice d) with ⟨A₀, γ, hA₀, hγ, hdec⟩
    let cut : ℝ := max 1 c₁⁻¹
    have hcut_ge1 : 1 ≤ cut := le_max_left _ _
    have hcut_pos : 0 < cut := lt_of_lt_of_le zero_lt_one hcut_ge1
    have h1 : IntegrableOn bound (Set.Ioc 1 cut) volume := by
      have hcont : ContinuousOn bound (Set.Icc 1 cut) := by
        refine ContinuousOn.mul ?_ (continuousOn_id.rpow_const fun t ht => Or.inl (lt_of_lt_of_le zero_lt_one ht.1).ne')
        refine ContinuousOn.sub ?_ continuousOn_const
        exact (unitLattice_theta_continuousOn (stdUnitLattice d)).comp
          (continuousOn_const.mul continuousOn_id) fun t ht => mul_pos hc₁ (lt_of_lt_of_le zero_lt_one ht.1)
      exact hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    have h2 : IntegrableOn bound (Set.Ioi cut) volume := by
      -- On `Ioi cut`, `c₁ * t ≥ 1`, so `bound t ≤ A₀ * exp(-(γ * c₁) * t) * t^β ≤ C * t^(-2)`!
      let m : ℕ := Nat.ceil (max β 0) + 2
      have hm_gt : β + 1 < (m : ℝ) := by
        have h1' : max β 0 ≤ (Nat.ceil (max β 0) : ℝ) := Nat.le_ceil _
        dsimp [m]; push_cast; linarith [le_max_left β 0]
      let Cexp : ℝ := A₀ * ((Nat.factorial m : ℝ) / (γ * c₁) ^ m)
      have hdom_int : IntegrableOn (fun t : ℝ => Cexp * t ^ (β - (m : ℝ))) (Set.Ioi cut) volume :=
        ((integral_Ioi_one_rpow (by linarith : β - (m : ℝ) < -1)).1.mono_set (Set.Ioi_subset_Ioi hcut_ge1)).const_mul Cexp
      refine Integrable.mono' hdom_int ?_ ?_
      · have hcont : ContinuousOn bound (Set.Ioi cut) := by
          refine ContinuousOn.mul ?_ (continuousOn_id.rpow_const fun t ht => Or.inl (lt_trans hcut_pos ht).ne')
          refine ContinuousOn.sub ?_ continuousOn_const
          exact (unitLattice_theta_continuousOn (stdUnitLattice d)).comp
            (continuousOn_const.mul continuousOn_id) fun t ht => mul_pos hc₁ (lt_trans hcut_pos ht)
        exact hcont.aestronglyMeasurable measurableSet_Ioi
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have ht_pos : 0 < t := lt_trans hcut_pos ht
        have hc1t_ge1 : 1 ≤ c₁ * t := by
          have : c₁⁻¹ ≤ t := (le_max_right (1 : ℝ) c₁⁻¹).trans ht.le
          have h := mul_le_mul_of_nonneg_left this hc₁.le
          rwa [mul_inv_cancel₀ hc₁.ne'] at h
        have hnn : 0 ≤ bound t := mul_nonneg (unitLattice_theta_sub_one_nonneg _ (mul_pos hc₁ ht_pos))
          (Real.rpow_nonneg ht_pos.le β)
        rw [Real.norm_of_nonneg hnn]
        have hdec_t : (stdUnitLattice d).thetaSeries (c₁ * t) - 1 ≤ A₀ * Real.exp (-(γ * c₁) * t) := by
          have h := hdec (c₁ * t) hc1t_ge1
          simpa [neg_mul, mul_assoc] using h
        have hexp_le : Real.exp (-(γ * c₁) * t) ≤ ((Nat.factorial m : ℝ) / (γ * c₁) ^ m) * t ^ (-(m : ℝ)) := by
          have hpos : 0 < γ * c₁ * t := by positivity
          have hpow := Real.pow_div_factorial_le_exp (γ * c₁ * t) hpos.le m
          have hinv : Real.exp (-(γ * c₁) * t) = (Real.exp (γ * c₁ * t))⁻¹ := by
            rw [← Real.exp_neg]; congr 1; ring
          rw [hinv]
          have hle := inv_anti₀ (div_pos (pow_pos hpos m) (by positivity)) hpow
          have hrhs : ((γ * c₁ * t) ^ m / (Nat.factorial m : ℝ))⁻¹ =
              ((Nat.factorial m : ℝ) / (γ * c₁) ^ m) * t ^ (-(m : ℝ)) := by
            rw [inv_div, mul_pow, Real.rpow_neg ht_pos.le, Real.rpow_natCast]
            field_simp [pow_ne_zero m (mul_pos hγ hc₁).ne', pow_ne_zero m ht_pos.ne']
          linarith
        calc bound t
            ≤ (A₀ * (((Nat.factorial m : ℝ) / (γ * c₁) ^ m) * t ^ (-(m : ℝ)))) * t ^ β :=
              mul_le_mul_of_nonneg_right (hdec_t.trans (mul_le_mul_of_nonneg_left hexp_le hA₀.le))
                (Real.rpow_nonneg ht_pos.le β)
          _ = Cexp * (t ^ β * t ^ (-(m : ℝ))) := by dsimp [Cexp]; ring
          _ = Cexp * t ^ (β - (m : ℝ)) := by rw [← Real.rpow_add ht_pos, sub_eq_add_neg]
    have hsplit : Set.Ioi (1 : ℝ) = Set.Ioc 1 cut ∪ Set.Ioi cut :=
      (Set.Ioc_union_Ioi_eq_Ioi hcut_ge1).symm
    rw [hsplit]; exact h1.union h2
  refine tendsto_integral_filter_of_dominated_convergence bound ?_ ?_ hbound_int ?_
  · exact Eventually.of_forall fun k => (unitLattice_theta_rpow_integrableOn (Γ k) β).aestronglyMeasurable
  · filter_upwards [eventually_ge_atTop k₁] with k hk
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := lt_trans zero_lt_one ht
    have hnn : 0 ≤ ((Γ k).thetaSeries t - 1) * t ^ β :=
      mul_nonneg (unitLattice_theta_sub_one_nonneg (Γ k) ht0) (Real.rpow_nonneg ht0.le β)
    rw [Real.norm_of_nonneg hnn]
    exact mul_le_mul_of_nonneg_right (hth_dom k hk t ht0) (Real.rpow_nonneg ht0.le β)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := lt_trans zero_lt_one ht
    exact ((hth_lim t ht0).sub tendsto_const_nhds).mul_const (t ^ β)

/-- Exact `Ioi 1` Poisson representation of `Λ.epsteinZetaDerivZero` (matching `T02_MellinEpstein`). -/
lemma epsteinZetaDerivZero_eq_Ioi_one {d : ℕ} (Λ : UnitLattice d) (hd : 2 ≤ d) :
    Λ.epsteinZetaDerivZero =
      (1 / 2 : ℝ) * (((∫ t in Set.Ioc (0 : ℝ) 1, (Real.exp (-Real.pi * t) - 1) / t) +
        (∫ t in Set.Ioi (1 : ℝ), Real.exp (-Real.pi * t) / t)) - 1 / ((d : ℝ) / 2) +
        (∫ t in Set.Ioi (1 : ℝ), (Λ.thetaSeries t - 1) * t ^ (-1 : ℝ)) +
        (∫ u in Set.Ioi (1 : ℝ), (Λ.dual.thetaSeries u - 1) * u ^ ((d : ℝ) / 2 - 1))) := by
  let p : ℝ := (d : ℝ) / 2
  have hp_pos : 0 < p := by
    have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    dsimp [p]; linarith
  have hinv := unitLattice_theta_inv_integral Λ 0
  have h1i_th := unitLattice_theta_rpow_integrableOn Λ (-1 : ℝ)
  have h1i_p := integral_Ioi_one_rpow (by linarith : -p - 1 < -1)
  have hh01 : IntegrableOn (fun t : ℝ => (Real.exp (-Real.pi * t) - 1) / t) (Set.Ioc 0 1) volume := by
    refine Integrable.mono' (integrableOn_const (by simp) : IntegrableOn (fun _ : ℝ => Real.pi) (Set.Ioc 0 1) volume) ?_ ?_
    · exact (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.sub
        continuousOn_const).div continuousOn_id (fun t ht => ht.1.ne')).aestronglyMeasurable measurableSet_Ioc
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rw [Real.norm_eq_abs, abs_div, abs_of_pos ht.1]
      have h1 : Real.exp (-Real.pi * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos, ht.1])
      have h2 : 1 - Real.pi * t ≤ Real.exp (-Real.pi * t) := by
        have := Real.add_one_le_exp (-Real.pi * t); linarith
      rw [abs_of_nonpos (by linarith), neg_sub, div_le_iff₀ ht.1]; linarith
  have hh1i : IntegrableOn (fun t : ℝ => Real.exp (-Real.pi * t) / t) (Set.Ioi 1) volume := by
    refine Integrable.mono' ((integral_Ioi_one_rpow (by norm_num : (-2 : ℝ) < -1)).1.const_mul (1 / Real.pi)) ?_ ?_
    · exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.div
        continuousOn_id (fun t ht => (lt_trans zero_lt_one ht).ne')).aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : 0 < t := lt_trans zero_lt_one ht
      rw [Real.norm_of_nonneg (div_nonneg (Real.exp_nonneg _) ht0.le)]
      have h1 : Real.pi * t ≤ Real.exp (Real.pi * t) := by
        have := Real.add_one_le_exp (Real.pi * t); linarith
      have hexp_le : Real.exp (-Real.pi * t) ≤ 1 / (Real.pi * t) := by
        rw [show -Real.pi * t = -(Real.pi * t) by ring, Real.exp_neg, one_div]
        exact inv_anti₀ (mul_pos Real.pi_pos ht0) h1
      calc Real.exp (-Real.pi * t) / t ≤ (1 / (Real.pi * t)) / t := div_le_div_of_nonneg_right hexp_le ht0.le
        _ = (1 / Real.pi) * t ^ (-2 : ℝ) := by
            rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg ht0.le, Real.rpow_natCast]
            field_simp [Real.pi_pos.ne', ht0.ne']
  have h01_rew : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      (Λ.thetaSeries t - 1 - t ^ (-(d : ℝ) / 2) + Real.exp (-Real.pi * t)) / t =
        t ^ ((0 : ℝ) - 1) * (t ^ (-(d : ℝ) / 2) * (Λ.dual.thetaSeries t⁻¹ - 1)) +
        (Real.exp (-Real.pi * t) - 1) / t := by
    intro t ht
    rw [unitLattice_theta_poisson Λ ht.1, zero_sub, Real.rpow_neg_one]
    field_simp [ht.1.ne']; ring
  have h1i_rew : ∀ t ∈ Set.Ioi (1 : ℝ),
      (Λ.thetaSeries t - 1 - t ^ (-(d : ℝ) / 2) + Real.exp (-Real.pi * t)) / t =
        (Λ.thetaSeries t - 1) * t ^ (-1 : ℝ) - t ^ (-p - 1) + Real.exp (-Real.pi * t) / t := by
    intro t ht
    have ht0 : 0 < t := lt_trans zero_lt_one ht
    rw [Real.rpow_neg_one]
    have hpow : t ^ (-(d : ℝ) / 2) / t = t ^ (-p - 1) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add ht0]; congr 1; dsimp only [p]; ring
    rw [show (Λ.thetaSeries t - 1 - t ^ (-(d : ℝ) / 2) + Real.exp (-Real.pi * t)) / t =
        (Λ.thetaSeries t - 1) * t⁻¹ - t ^ (-(d : ℝ) / 2) / t + Real.exp (-Real.pi * t) / t by
      field_simp [ht0.ne'], hpow]
  have h01_int : IntegrableOn
      (fun t : ℝ => (Λ.thetaSeries t - 1 - t ^ (-(d : ℝ) / 2) + Real.exp (-Real.pi * t)) / t)
      (Set.Ioc 0 1) volume :=
    (hinv.1.add hh01).congr_fun (fun t ht => (h01_rew t ht).symm) measurableSet_Ioc
  have hsub1i : IntegrableOn (fun t : ℝ => (Λ.thetaSeries t - 1) * t ^ (-1 : ℝ) - t ^ (-p - 1))
      (Set.Ioi 1) volume := h1i_th.sub h1i_p.1
  have h1i_int : IntegrableOn
      (fun t : ℝ => (Λ.thetaSeries t - 1 - t ^ (-(d : ℝ) / 2) + Real.exp (-Real.pi * t)) / t)
      (Set.Ioi 1) volume :=
    (hsub1i.add hh1i).congr_fun (fun t ht => (h1i_rew t ht).symm) measurableSet_Ioi
  unfold UnitLattice.epsteinZetaDerivZero
  congr 1
  rw [← Set.Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1),
    setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi h01_int h1i_int,
    setIntegral_congr_fun measurableSet_Ioc h01_rew,
    setIntegral_congr_fun measurableSet_Ioi h1i_rew,
    integral_add hinv.1 hh01, integral_add hsub1i hh1i,
    integral_sub h1i_th h1i_p.1, hinv.2, h1i_p.2]
  simp only [sub_zero]
  rw [show -p - 1 + 1 = -p by ring]
  dsimp only [p]; field_simp [hp_pos.ne']; ring

/-- Density of `T05` dual-floor / polylog-discrepancy lattices approximating `Λ.epsteinZeta s` and
`Λ.epsteinZetaDerivZero` arbitrarily closely (Step 4 of Theorem 5.6). -/
theorem exists_t05_lattice_epstein_close {d : ℕ} (hd : 2 ≤ d) (Λ : UnitLattice d)
    (s : ℝ) (hs0 : s ≠ 0) (_hsd : s ≠ (d : ℝ)) (η : ℝ) (hη : 0 < η) :
    ∃ (Γ : UnitLattice d) (cΓ C₁ : ℝ),
      0 < cΓ ∧ 0 < C₁ ∧
      (∀ n : Fin d → ℤ, n ≠ 0 → cΓ ≤ ∏ j : Fin d, |(Γ.dual.point n) j|) ∧
      (∀ (T α : ℝ) (x : Euc d) (a b : Fin d → ℝ),
        2 ≤ T → 1 ≤ α → (∀ j : Fin d, 0 ≤ b j - a j ∧ b j - a j ≤ T) →
        |((Set.ncard { n : Fin d → ℤ |
            ∀ j : Fin d, a j ≤ α * (Γ.point n) j + x j ∧
              α * (Γ.point n) j + x j ≤ b j } : ℝ) -
          α ^ (-(d : ℝ)) * ∏ j : Fin d, (b j - a j))| ≤
          C₁ * (Real.log (2 * T)) ^ d) ∧
      |Γ.epsteinZeta s - Λ.epsteinZeta s| < η ∧
      |Γ.epsteinZetaDerivZero - Λ.epsteinZetaDerivZero| < η := by
  -- Pick sequence `Γ_k` from `T05` Part 2 with `|(Γ_k).basis i j - Λ.basis i j| < 1 / (k + 1)`
  have hseq : ∀ k : ℕ, ∃ (Γ : UnitLattice d) (cΓ : ℝ), 0 < cΓ ∧
      (∀ i j : Fin d, |Γ.basis i j - Λ.basis i j| < 1 / ((k : ℝ) + 1)) ∧
      (∀ n : Fin d → ℤ, n ≠ 0 → cΓ ≤ ∏ j : Fin d, |(Γ.dual.point n) j|) := fun k =>
    t05_dual_lattice_floor_and_box_discrepancy.2.1 d Λ.basis (1 / ((k : ℝ) + 1))
      hd Λ.det_abs_one (by positivity)
  choose Γ cΓ hcΓ hclose hfloor using hseq
  have hlim : ∀ i j : Fin d, Tendsto (fun k => (Γ k).basis i j) atTop (nhds (Λ.basis i j)) := by
    intro i j
    rw [Metric.tendsto_atTop]
    intro ε hε
    refine ⟨Nat.ceil (1 / ε) + 1, fun k hk => ?_⟩
    rw [Real.dist_eq]
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have h1 : 1 / ((k : ℝ) + 1) < ε := by
      rw [div_lt_iff₀ hk_pos]
      have h2 : 1 / ε ≤ (Nat.ceil (1 / ε) : ℝ) := Nat.le_ceil _
      have h3 : (Nat.ceil (1 / ε) : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hk
      have h4 : 1 ≤ (Nat.ceil (1 / ε) : ℝ) * ε := (div_le_iff₀ hε).mp h2
      nlinarith
    exact (hclose k i j).trans h1
  have hdet_ne : Λ.basis.det ≠ 0 := by
    intro h0; have := Λ.det_abs_one; rw [h0, abs_zero] at this; norm_num at this
  have hdual_lim : ∀ i j : Fin d, Tendsto (fun k => (Γ k).dual.basis i j) atTop (nhds (Λ.dual.basis i j)) :=
    fun i j => tendsto_matrix_inv_of_entrywise hdet_ne hlim j i
  -- Convergence of `epsteinZeta s` and `epsteinZetaDerivZero`
  have hZ_lim : Tendsto (fun k => (Γ k).epsteinZeta s) atTop (nhds (Λ.epsteinZeta s)) := by
    simp only [UnitLattice.epsteinZeta, hs0, ↓reduceIte]
    have hrew : ∀ (L : UnitLattice d),
        (∫ t in Set.Ioi (1 : ℝ), ((L.thetaSeries t - 1) * t ^ (s / 2 - 1) +
          (L.dual.thetaSeries t - 1) * t ^ ((d : ℝ) / 2 - s / 2 - 1))) =
        (∫ t in Set.Ioi (1 : ℝ), (L.thetaSeries t - 1) * t ^ (s / 2 - 1)) +
        (∫ t in Set.Ioi (1 : ℝ), (L.dual.thetaSeries t - 1) * t ^ ((d : ℝ) / 2 - s / 2 - 1)) := fun L =>
      integral_add (unitLattice_theta_rpow_integrableOn L _) (unitLattice_theta_rpow_integrableOn L.dual _)
    simp_rw [hrew]
    have h1 := tendsto_theta_rpow_integral_of_basis_tendsto hd Γ Λ hlim (s / 2 - 1)
    have h2 := tendsto_theta_rpow_integral_of_basis_tendsto hd (fun k => (Γ k).dual) Λ.dual hdual_lim
      ((d : ℝ) / 2 - s / 2 - 1)
    exact (tendsto_const_nhds.add (h1.add h2)).const_mul (mellinK (s / 2))
  have hZ'_lim : Tendsto (fun k => (Γ k).epsteinZetaDerivZero) atTop (nhds Λ.epsteinZetaDerivZero) := by
    simp_rw [epsteinZetaDerivZero_eq_Ioi_one _ hd]
    have h1 := tendsto_theta_rpow_integral_of_basis_tendsto hd Γ Λ hlim (-1 : ℝ)
    have h2 := tendsto_theta_rpow_integral_of_basis_tendsto hd (fun k => (Γ k).dual) Λ.dual hdual_lim
      ((d : ℝ) / 2 - 1)
    exact ((tendsto_const_nhds.add h1).add h2).const_mul (1 / 2 : ℝ)
  have hev1 := (Metric.tendsto_atTop.mp hZ_lim) η hη
  have hev2 := (Metric.tendsto_atTop.mp hZ'_lim) η hη
  rcases hev1 with ⟨K₁, hK₁⟩
  rcases hev2 with ⟨K₂, hK₂⟩
  let k : ℕ := max K₁ K₂
  rcases t05_dual_lattice_floor_and_box_discrepancy.2.2 d (Γ k) (cΓ k) hd (hcΓ k) (hfloor k) with
    ⟨C₁, hC₁, hdisc⟩
  refine ⟨Γ k, cΓ k, C₁, hcΓ k, hC₁, hfloor k, hdisc, ?_, ?_⟩
  · simpa [Real.dist_eq] using hK₁ k (le_max_left _ _)
  · simpa [Real.dist_eq] using hK₂ k (le_max_right _ _)

/-! ### Part 2: `L → ∞` and `ε ↓ 0` limits of flat-cube and curved-cube Mellin functionals -/

/-- Integrability of `t ↦ t^α * (Real.log (2 * t^(-1/2)))^(2*d)` on `Ioc 0 1` for every `α > -1`. -/
lemma integrableOn_Ioc_rpow_mul_log_pow {α : ℝ} (hα : -1 < α) (k : ℕ) :
    IntegrableOn (fun t : ℝ => t ^ α * (Real.log (2 * t ^ (-(1 : ℝ) / 2))) ^ k) (Set.Ioc 0 1) volume := by
  let δ : ℝ := (α + 1) / 2
  have hδ_pos : 0 < δ := by dsimp [δ]; linarith
  have hα_sub : -1 < α - δ := by dsimp [δ]; linarith
  -- For `t ∈ (0, 1]`, `0 ≤ log(2 * t^(-1/2)) ≤ (k / δ) * (2 * t^(-1/2))^(δ / k)` (or for `k = 0`, `1`)
  by_cases hk0 : k = 0
  · subst hk0; simpa using (integral_Ioc_zero_one_rpow hα).1
  · have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    let γ : ℝ := 2 * δ / (k : ℝ)
    have hγ_pos : 0 < γ := by positivity
    let C : ℝ := ((2 : ℝ) ^ γ / γ) ^ k
    have hdom : IntegrableOn (fun t : ℝ => C * t ^ (α - δ)) (Set.Ioc 0 1) volume :=
      (integral_Ioc_zero_one_rpow hα_sub).1.const_mul C
    refine Integrable.mono' hdom ?_ ?_
    · have hcont : ContinuousOn (fun t : ℝ => t ^ α * (Real.log (2 * t ^ (-(1 : ℝ) / 2))) ^ k) (Set.Ioc 0 1) := by
        refine (continuousOn_id.rpow_const fun t ht => Or.inl ht.1.ne').mul ?_
        refine ContinuousOn.pow ?_ k
        refine ContinuousOn.log ?_ fun t ht => (mul_pos (by norm_num) (Real.rpow_pos_of_pos ht.1 _)).ne'
        exact continuousOn_const.mul (continuousOn_id.rpow_const fun t ht => Or.inl ht.1.ne')
      exact hcont.aestronglyMeasurable measurableSet_Ioc
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have hU_ge1 : 1 ≤ 2 * t ^ (-(1 : ℝ) / 2) := by
        have h1 : 1 ≤ t ^ (-(1 : ℝ) / 2) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht.1 ht.2 (by norm_num)
        linarith
      have hlog_nn : 0 ≤ Real.log (2 * t ^ (-(1 : ℝ) / 2)) := Real.log_nonneg hU_ge1
      rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg ht.1.le α) (pow_nonneg hlog_nn k))]
      -- `γ * log U = log (U^γ) ≤ U^γ`, so `log U ≤ U^γ / γ`!
      have hlog_le : Real.log (2 * t ^ (-(1 : ℝ) / 2)) ≤ (2 * t ^ (-(1 : ℝ) / 2)) ^ γ / γ := by
        have hU_pos : 0 < 2 * t ^ (-(1 : ℝ) / 2) := by linarith
        have h1 : Real.log ((2 * t ^ (-(1 : ℝ) / 2)) ^ γ) ≤ (2 * t ^ (-(1 : ℝ) / 2)) ^ γ :=
          (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hU_pos γ)).trans (by linarith)
        rw [Real.log_rpow hU_pos] at h1
        exact (le_div_iff₀' hγ_pos).mpr h1
      have hpow_le : (Real.log (2 * t ^ (-(1 : ℝ) / 2))) ^ k ≤ C * t ^ (-δ) := by
        have h1 := pow_le_pow_left₀ hlog_nn hlog_le k
        have h2 : ((2 * t ^ (-(1 : ℝ) / 2)) ^ γ / γ) ^ k = C * t ^ (-δ) := by
          rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg ht.1.le _),
            ← Real.rpow_mul ht.1.le, mul_div_right_comm, mul_pow,
            ← Real.rpow_natCast (t ^ _), ← Real.rpow_mul ht.1.le]
          dsimp [C, γ]
          congr 2; field_simp [hk_pos.ne']
        linarith
      calc t ^ α * (Real.log (2 * t ^ (-(1 : ℝ) / 2))) ^ k
          ≤ t ^ α * (C * t ^ (-δ)) := mul_le_mul_of_nonneg_left hpow_le (Real.rpow_nonneg ht.1.le α)
        _ = C * (t ^ α * t ^ (-δ)) := by ring
        _ = C * t ^ (α - δ) := by rw [← Real.rpow_add ht.1, sub_eq_add_neg]

/-- Helper: `(Real.log (2 * (L : ℝ))) ^ k * (L : ℝ) ^ (-β) → 0` as `L → ∞` for any `β > 0`. -/
lemma tendsto_log_pow_mul_rpow_neg_atTop {β : ℝ} (hβ : 0 < β) (k : ℕ) :
    Tendsto (fun L : ℕ => (Real.log (2 * (L : ℝ))) ^ k * (L : ℝ) ^ (-β)) atTop (nhds 0) := by
  by_cases hk0 : k = 0
  · subst hk0
    simp only [pow_zero, one_mul]
    exact (tendsto_rpow_neg_atTop hβ).comp tendsto_natCast_atTop_atTop
  · have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    let γ : ℝ := β / (2 * (k : ℝ))
    have hγ_pos : 0 < γ := by positivity
    have hlim_rhs : Tendsto (fun L : ℕ => ((2 : ℝ) ^ γ / γ) ^ k * (L : ℝ) ^ (-(β / 2))) atTop (nhds 0) := by
      have h1 := ((tendsto_rpow_neg_atTop (show 0 < β / 2 by linarith)).comp tendsto_natCast_atTop_atTop).const_mul
        (((2 : ℝ) ^ γ / γ) ^ k)
      simpa using h1
    refine squeeze_zero_norm' ?_ hlim_rhs
    filter_upwards [eventually_ge_atTop 1] with L hL
    have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
    have h2L_ge1 : (1 : ℝ) ≤ 2 * (L : ℝ) := by linarith [show (1 : ℝ) ≤ (L : ℝ) by exact_mod_cast hL]
    have hlog_nn : 0 ≤ Real.log (2 * (L : ℝ)) := Real.log_nonneg h2L_ge1
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hlog_nn k) (Real.rpow_nonneg hL_pos.le _))]
    have hlog_le : Real.log (2 * (L : ℝ)) ≤ (2 * (L : ℝ)) ^ γ / γ := by
      have h1 : Real.log ((2 * (L : ℝ)) ^ γ) ≤ (2 * (L : ℝ)) ^ γ :=
        (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos (by linarith) γ)).trans (by linarith)
      rw [Real.log_rpow (by linarith)] at h1
      exact (le_div_iff₀' hγ_pos).mpr h1
    have hpow := pow_le_pow_left₀ hlog_nn hlog_le k
    calc (Real.log (2 * (L : ℝ))) ^ k * (L : ℝ) ^ (-β)
        ≤ ((2 * (L : ℝ)) ^ γ / γ) ^ k * (L : ℝ) ^ (-β) :=
          mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hL_pos.le _)
      _ = ((2 : ℝ) ^ γ / γ) ^ k * ((L : ℝ) ^ (γ * (k : ℝ)) * (L : ℝ) ^ (-β)) := by
          rw [Real.mul_rpow (by norm_num) hL_pos.le, mul_div_right_comm, mul_pow,
            ← Real.rpow_natCast ((L : ℝ) ^ γ), ← Real.rpow_mul hL_pos.le]; ring
      _ = ((2 : ℝ) ^ γ / γ) ^ k * (L : ℝ) ^ (-(β / 2)) := by
          rw [← Real.rpow_add hL_pos]; congr 2; dsimp [γ]; field_simp [hk_pos.ne']; ring

/-- Continuity of `P.D_flat` on `Set.Ioi 0`. -/
lemma FlatCubeParams.continuousOn_D_flat {d : ℕ} (P : FlatCubeParams d) :
    ContinuousOn P.D_flat (Set.Ioi (0 : ℝ)) := by
  have h1 : ContinuousOn (fun t : ℝ => 1 + P.S_flat t - P.I_flat t) (Set.Ioi 0) :=
    (continuousOn_const.add P.continuousOn_S_flat).sub P.continuousOn_I_flat
  exact h1.congr fun t ht => P.D_flat_eq t ht

/-- Step 3 of Theorem 5.6 (all three regimes): as `L → ∞` for a fixed `T05` lattice `Γ`,
the three Mellin integrals of `D_{L,Γ}^{flat}` converge to `Γ.epsteinZeta s` and `Γ.epsteinZetaDerivZero`. -/
theorem mellin_D_flat_tendsto {d : ℕ} (hd : 2 ≤ d) (Γ : UnitLattice d) (C₁ : ℝ) (hC₁ : 0 < C₁)
    (L₀ : ℕ) (P : ∀ L : ℕ, L₀ ≤ L → FlatCubeParams d)
    (hPΓ : ∀ L hL, (P L hL).Γ = Γ)
    (hPC₁ : ∀ L hL, (P L hL).C₁ = C₁)
    (hPL : ∀ L hL, (P L hL).L = L) :
    (∀ s : ℝ, 0 < s → s < (d : ℝ) →
      Tendsto (fun L : ℕ => mellinK (s / 2) * ∫ t in Set.Ioi (0 : ℝ),
        t ^ (s / 2 - 1) * ((if hL : L₀ ≤ L then (P L hL).D_flat t else 0) - 1))
        atTop (nhds (Γ.epsteinZeta s))) ∧
    (∀ s : ℝ, -2 < s → s < 0 →
      Tendsto (fun L : ℕ => mellinK (s / 2) * ∫ t in Set.Ioi (0 : ℝ),
        t ^ (s / 2 - 1) * (if hL : L₀ ≤ L then (P L hL).D_flat t else 0))
        atTop (nhds (Γ.epsteinZeta s))) ∧
    Tendsto (fun L : ℕ => (1 / 2 : ℝ) * ∫ t in Set.Ioi (0 : ℝ),
      ((if hL : L₀ ≤ L then (P L hL).D_flat t else 0) - 1 + Real.exp (-Real.pi * t)) / t)
      atTop (nhds Γ.epsteinZetaDerivZero) := by
  let Dfn : ℕ → ℝ → ℝ := fun L t => if hL : L₀ ≤ L then (P L hL).D_flat t else 0
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hD_lim : ∀ t : ℝ, 0 < t → Tendsto (fun L => Dfn L t) atTop (nhds (Γ.thetaSeries t - t ^ (-(d : ℝ) / 2))) :=
    fun t ht => FlatCubeParams.D_flat_tendsto_theta hd Γ C₁ hC₁ L₀ P hPΓ hPC₁ hPL t ht
  have hD_cont : ∀ L : ℕ, ContinuousOn (Dfn L) (Set.Ioi 0) := fun L => by
    dsimp [Dfn]
    split_ifs with hL
    · exact (P L hL).continuousOn_D_flat
    · exact continuousOn_const
  rcases FlatCubeParams.large_t_uniform_bounds Γ hd with ⟨C₄, hC₄, hlarge⟩
  let C₂ : ℝ := (4 : ℝ) ^ d * (2 * Real.pi + 4 * Real.pi ^ 2) ^ d * (6 * C₁) ^ 2
  let C₃ : ℝ := (880 * Real.pi) ^ d * (2 * (3 * (2 : ℝ) ^ d * C₁) ^ 2 +
    2 * (3 * (4 : ℝ) ^ d * C₁ + (3 * (2 : ℝ) ^ d * C₁) ^ 2))
  have hC₂_nn : 0 ≤ C₂ := by positivity
  have hC₃_nn : 0 ≤ C₃ := by positivity
  -- Core convergence on `Ioc 0 1` for ANY `α > -2` (covers `s/2 - 1` for `s > -2` AND `-1` for `log`!):
  -- `∫_{0}^{1} t^α * Dfn L t → ∫_{0}^{1} t^α * (Γ.thetaSeries t - t^(-d/2))`!
  have hcore_01 : ∀ α : ℝ, -2 < α →
      (∀ L : ℕ, IntegrableOn (fun t : ℝ => t ^ α * Dfn L t) (Set.Ioc 0 1) volume) ∧
      Tendsto (fun L : ℕ => ∫ t in Set.Ioc (0 : ℝ) 1, t ^ α * Dfn L t)
        atTop (nhds (∫ t in Set.Ioc (0 : ℝ) 1, t ^ α * (Γ.thetaSeries t - t ^ (-(d : ℝ) / 2)))) := by
    intro α hα
    -- Split `Ioc 0 1 = Ioc 0 (L⁻²) ∪ Ioc (L⁻²) 1` (for `L ≥ max L₀ 1`)!
    have hint_all : ∀ L : ℕ, IntegrableOn (fun t : ℝ => t ^ α * Dfn L t) (Set.Ioc 0 1) volume := fun L => by
      by_cases hL : L₀ ≤ L
      · have hL_pos : (0 : ℝ) < (L : ℝ) := by rw [← hPL L hL]; exact (P L hL).L_pos
        let B_L : ℝ := C₂ * (L : ℝ) ^ (2 - (d : ℝ)) * (Real.log (2 * (L : ℝ))) ^ (2 * d) + 1
        have hint_a : IntegrableOn (fun t : ℝ => t ^ α * Dfn L t) (Set.Ioc 0 ((L : ℝ) ^ 2)⁻¹) volume := by
          have hdom : IntegrableOn (fun t : ℝ => B_L * t ^ (α + 1)) (Set.Ioc 0 ((L : ℝ) ^ 2)⁻¹) volume := by
            have h1 : ((L : ℝ) ^ 2)⁻¹ ≤ 1 := by
              have hL1 : (1 : ℝ) ≤ (L : ℝ) := by rw [← hPL L hL]; exact_mod_cast (by have := (P L hL).hL2; omega : 1 ≤ (P L hL).L)
              exact inv_le_one_of_one_le₀ (by nlinarith)
            exact ((integral_Ioc_zero_one_rpow (by linarith : -1 < α + 1)).1.mono_set
              (Set.Ioc_subset_Ioc_right h1)).const_mul B_L
          refine Integrable.mono' hdom
            (((continuousOn_id.rpow_const fun t ht => Or.inl ht.1.ne').mul
              ((hD_cont L).mono (fun t ht => ht.1))).aestronglyMeasurable measurableSet_Ioc) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
          have htL : t * ((P L hL).L : ℝ) ^ 2 ≤ 1 := by
            rw [hPL L hL]; exact (le_div_iff₀ (pow_pos hL_pos 2)).mp (by rw [one_div]; exact ht.2)
          have hnn : 0 ≤ Dfn L t := by simp only [Dfn, hL, ↓reduceDIte]; exact (P L hL).D_flat_nonneg t ht.1
          rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg ht.1.le α) hnn)]
          have hv := (P L hL).D_flat_very_low_freq t ht.1 htL
          rw [hPC₁ L hL, hPL L hL] at hv
          have hle_B : Dfn L t ≤ B_L * t := by
            simp only [Dfn, hL, ↓reduceDIte]
            dsimp [B_L, C₂] at *; nlinarith [ht.1]
          calc t ^ α * Dfn L t ≤ t ^ α * (B_L * t) := mul_le_mul_of_nonneg_left hle_B (Real.rpow_nonneg ht.1.le α)
            _ = B_L * (t ^ α * t ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
            _ = B_L * t ^ (α + 1) := by rw [← Real.rpow_add ht.1]
        have hint_b : IntegrableOn (fun t : ℝ => t ^ α * Dfn L t) (Set.Ioc ((L : ℝ) ^ 2)⁻¹ 1) volume := by
          have hL1 : (1 : ℝ) ≤ (L : ℝ) := by rw [← hPL L hL]; exact_mod_cast (by have := (P L hL).hL2; omega : 1 ≤ (P L hL).L)
          have hinv_pos : 0 < ((L : ℝ) ^ 2)⁻¹ := inv_pos.mpr (pow_pos hL_pos 2)
          have hcont : ContinuousOn (fun t : ℝ => t ^ α * Dfn L t) (Set.Icc ((L : ℝ) ^ 2)⁻¹ 1) :=
            (continuousOn_id.rpow_const fun t ht => Or.inl (lt_of_lt_of_le hinv_pos ht.1).ne').mul
              ((hD_cont L).mono fun t ht => lt_of_lt_of_le hinv_pos ht.1)
          exact hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
        have hinv_le1 : ((L : ℝ) ^ 2)⁻¹ ≤ 1 := by
          have hL1 : (1 : ℝ) ≤ (L : ℝ) := by rw [← hPL L hL]; exact_mod_cast (by have := (P L hL).hL2; omega : 1 ≤ (P L hL).L)
          exact inv_le_one_of_one_le₀ (by nlinarith)
        have hsplit : Set.Ioc (0 : ℝ) 1 = Set.Ioc 0 ((L : ℝ) ^ 2)⁻¹ ∪ Set.Ioc ((L : ℝ) ^ 2)⁻¹ 1 :=
          (Set.Ioc_union_Ioc_eq_Ioc (inv_nonneg.mpr (sq_nonneg _)) hinv_le1).symm
        rw [hsplit]; exact hint_a.union hint_b
      · have hzero : ∀ t ∈ Set.Ioc (0 : ℝ) 1, t ^ α * Dfn L t = 0 := fun t _ => by simp [Dfn, hL]
        exact (integrableOn_zero : IntegrableOn (fun _ : ℝ => (0 : ℝ)) (Set.Ioc 0 1) volume).congr_fun
          (fun t ht => (hzero t ht).symm) measurableSet_Ioc
    refine ⟨hint_all, ?_⟩
    -- Define `fLow L t` (supported on `(0, L⁻²]`) and `fMid L t` (supported on `(L⁻², 1]`)
    let fLow : ℕ → ℝ → ℝ := fun L t =>
      if hL : L₀ ≤ L then
        if t ≤ ((L : ℝ) ^ 2)⁻¹ then t ^ α * Dfn L t else 0
      else 0
    let fMid : ℕ → ℝ → ℝ := fun L t =>
      if hL : L₀ ≤ L then
        if ((L : ℝ) ^ 2)⁻¹ < t then t ^ α * Dfn L t else 0
      else 0
    -- `∫_{0}^{1} fLow L → 0`
    have hLow_zero : Tendsto (fun L : ℕ => ∫ t in Set.Ioc (0 : ℝ) 1, fLow L t) atTop (nhds 0) := by
      have hα2 : 0 < α + 2 := by linarith
      have hβ_pos : 0 < (d : ℝ) + 2 * α + 2 := by linarith
      have hlim_rhs : Tendsto (fun L : ℕ =>
          (C₂ / (α + 2)) * ((Real.log (2 * (L : ℝ))) ^ (2 * d) * (L : ℝ) ^ (-((d : ℝ) + 2 * α + 2))))
          atTop (nhds 0) := by
        simpa using (tendsto_log_pow_mul_rpow_neg_atTop hβ_pos (2 * d)).const_mul (C₂ / (α + 2))
      refine squeeze_zero' (Eventually.of_forall fun L => ?_) ?_ hlim_rhs
      · refine setIntegral_nonneg measurableSet_Ioc fun t ht => ?_
        dsimp [fLow]; split_ifs with hL hle
        · exact mul_nonneg (Real.rpow_nonneg ht.1.le α) (by simp only [Dfn, hL, ↓reduceDIte]; exact (P L hL).D_flat_nonneg t ht.1)
        · exact le_rfl
        · exact le_rfl
      · filter_upwards [eventually_ge_atTop (max L₀ 2)] with L hL
        have hL₀ : L₀ ≤ L := le_trans (le_max_left _ _) hL
        have hL_pos : (0 : ℝ) < (L : ℝ) := by rw [← hPL L hL₀]; exact (P L hL₀).L_pos
        have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (le_trans (le_max_right _ _) hL |> fun h => by omega : 1 ≤ L)
        have hinv_le1 : ((L : ℝ) ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
        have hinv_pos : 0 < ((L : ℝ) ^ 2)⁻¹ := inv_pos.mpr (pow_pos hL_pos 2)
        let K_L : ℝ := C₂ * (L : ℝ) ^ (2 - (d : ℝ)) * (Real.log (2 * (L : ℝ))) ^ (2 * d)
        have hK_nn : 0 ≤ K_L := by
          have := (P L hL₀).log2L_pos; rw [hPL L hL₀] at this; dsimp [K_L]; positivity
        have hdom_int : IntegrableOn (fun t : ℝ => K_L * t ^ (α + 1)) (Set.Ioc 0 ((L : ℝ) ^ 2)⁻¹) volume :=
          ((integral_Ioc_zero_one_rpow (by linarith : -1 < α + 1)).1.mono_set
            (Set.Ioc_subset_Ioc_right hinv_le1)).const_mul K_L
        have hfLow_eq : (∫ t in Set.Ioc (0 : ℝ) 1, fLow L t) =
            ∫ t in Set.Ioc (0 : ℝ) ((L : ℝ) ^ 2)⁻¹, t ^ α * Dfn L t := by
          have h1 : (∫ t in Set.Ioc (0 : ℝ) 1, fLow L t) =
              ∫ t in Set.Ioc (0 : ℝ) 1, (Set.Ioc (0 : ℝ) ((L : ℝ) ^ 2)⁻¹).indicator (fun t => t ^ α * Dfn L t) t := by
            refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
            by_cases hle : t ≤ ((L : ℝ) ^ 2)⁻¹
            · have hmem : t ∈ Set.Ioc (0 : ℝ) ((L : ℝ) ^ 2)⁻¹ := ⟨ht.1, hle⟩
              simp [fLow, hL₀, hle, hmem]
            · have hnot : t ∉ Set.Ioc (0 : ℝ) ((L : ℝ) ^ 2)⁻¹ := fun h => hle h.2
              simp [fLow, hL₀, hle, hnot]
          rw [h1, setIntegral_indicator measurableSet_Ioc,
            Set.inter_eq_right.mpr (Set.Ioc_subset_Ioc_right hinv_le1)]
        have hdom_eval : (∫ t in Set.Ioc (0 : ℝ) ((L : ℝ) ^ 2)⁻¹, K_L * t ^ (α + 1)) =
            (C₂ / (α + 2)) * ((Real.log (2 * (L : ℝ))) ^ (2 * d) * (L : ℝ) ^ (-((d : ℝ) + 2 * α + 2))) := by
          rw [integral_const_mul, ← intervalIntegral.integral_of_le hinv_pos.le,
            integral_rpow (Or.inl (by linarith : (-1 : ℝ) < α + 1)), Real.zero_rpow (by linarith), sub_zero]
          have hpow1 : (((L : ℝ) ^ 2)⁻¹) ^ (α + 1 + 1) = (L : ℝ) ^ (-(2 * α + 4)) := by
            rw [Real.inv_rpow (sq_nonneg _), ← Real.rpow_natCast (L : ℝ) 2, ← Real.rpow_mul hL_pos.le,
              ← Real.rpow_neg hL_pos.le]
            congr 1; push_cast; ring
          rw [hpow1]
          dsimp [K_L]
          have hpow2 : (L : ℝ) ^ (2 - (d : ℝ)) * (L : ℝ) ^ (-(2 * α + 4)) =
              (L : ℝ) ^ (-((d : ℝ) + 2 * α + 2)) := by
            rw [← Real.rpow_add hL_pos]; congr 1; ring
          rw [show α + 1 + 1 = α + 2 by ring]
          calc C₂ * (L : ℝ) ^ (2 - (d : ℝ)) * (Real.log (2 * (L : ℝ))) ^ (2 * d) *
                ((L : ℝ) ^ (-(2 * α + 4)) / (α + 2))
              = (C₂ / (α + 2)) * ((Real.log (2 * (L : ℝ))) ^ (2 * d) *
                ((L : ℝ) ^ (2 - (d : ℝ)) * (L : ℝ) ^ (-(2 * α + 4)))) := by ring
            _ = (C₂ / (α + 2)) * ((Real.log (2 * (L : ℝ))) ^ (2 * d) * (L : ℝ) ^ (-((d : ℝ) + 2 * α + 2))) := by
                rw [hpow2]
        rw [hfLow_eq, ← hdom_eval]
        refine setIntegral_mono_on ((hint_all L).mono_set (Set.Ioc_subset_Ioc_right hinv_le1)) hdom_int
          measurableSet_Ioc fun t ht => ?_
        have htL : t * ((P L hL₀).L : ℝ) ^ 2 ≤ 1 := by
          rw [hPL L hL₀]; exact (le_div_iff₀ (pow_pos hL_pos 2)).mp (by rw [one_div]; exact ht.2)
        have hv := (P L hL₀).D_flat_very_low_freq t ht.1 htL
        rw [hPC₁ L hL₀, hPL L hL₀] at hv
        simp only [Dfn, hL₀, ↓reduceDIte]
        have hle_K : (P L hL₀).D_flat t ≤ K_L * t := by dsimp [K_L, C₂]; linarith
        calc t ^ α * (P L hL₀).D_flat t ≤ t ^ α * (K_L * t) :=
              mul_le_mul_of_nonneg_left hle_K (Real.rpow_nonneg ht.1.le α)
          _ = K_L * (t ^ α * t ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
          _ = K_L * t ^ (α + 1) := by rw [← Real.rpow_add ht.1]
    -- `∫_{0}^{1} fMid L → ∫_{0}^{1} t^α * (Γ.thetaSeries t - t^(-d/2))` by Dominated Convergence!
    have hMid_lim : Tendsto (fun L : ℕ => ∫ t in Set.Ioc (0 : ℝ) 1, fMid L t)
        atTop (nhds (∫ t in Set.Ioc (0 : ℝ) 1, t ^ α * (Γ.thetaSeries t - t ^ (-(d : ℝ) / 2)))) := by
      let bound : ℝ → ℝ := fun t => C₃ * (t ^ (α + (d : ℝ) / 2) * (Real.log (2 * t ^ (-(1 : ℝ) / 2))) ^ (2 * d))
      have hbound_int : IntegrableOn bound (Set.Ioc 0 1) volume :=
        (integrableOn_Ioc_rpow_mul_log_pow (by linarith : -1 < α + (d : ℝ) / 2) (2 * d)).const_mul C₃
      refine tendsto_integral_filter_of_dominated_convergence bound ?_ ?_ hbound_int ?_
      · refine Eventually.of_forall fun L => ?_
        by_cases hL : L₀ ≤ L
        · have heq : fMid L = (Set.Ioi ((L : ℝ) ^ 2)⁻¹).indicator (fun t => t ^ α * Dfn L t) := by
            ext t; by_cases h : ((L : ℝ) ^ 2)⁻¹ < t <;> simp [fMid, hL, h]
          rw [heq]
          exact ((hint_all L).indicator measurableSet_Ioi).aestronglyMeasurable
        · have heq : fMid L = fun _ => (0 : ℝ) := by ext t; simp [fMid, hL]
          rw [heq]; exact aestronglyMeasurable_zero
      · filter_upwards [eventually_ge_atTop (max L₀ 2)] with L hL
        have hL₀ : L₀ ≤ L := le_trans (le_max_left _ _) hL
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        dsimp only [fMid]
        simp only [hL₀, ↓reduceDIte]
        by_cases hlt : ((L : ℝ) ^ 2)⁻¹ < t
        · simp only [hlt, ↓reduceIte]
          have hL_pos : (0 : ℝ) < (L : ℝ) := by rw [← hPL L hL₀]; exact (P L hL₀).L_pos
          have htL : 1 ≤ t * ((P L hL₀).L : ℝ) ^ 2 := by
            rw [hPL L hL₀]; exact (inv_le_iff_one_le_mul₀ (pow_pos hL_pos 2)).mp hlt.le
          have hnn : 0 ≤ Dfn L t := by simp only [Dfn, hL₀, ↓reduceDIte]; exact (P L hL₀).D_flat_nonneg t ht.1
          rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg ht.1.le α) hnn)]
          have hi := (P L hL₀).D_flat_intermediate_freq t ht.1 htL ht.2
          rw [hPC₁ L hL₀] at hi
          calc t ^ α * Dfn L t
              ≤ t ^ α * (C₃ * t ^ ((d : ℝ) / 2) * (Real.log (2 * t ^ (-(1 : ℝ) / 2))) ^ (2 * d)) := by
                simp only [Dfn, hL₀, ↓reduceDIte]
                exact mul_le_mul_of_nonneg_left hi (Real.rpow_nonneg ht.1.le α)
            _ = C₃ * ((t ^ α * t ^ ((d : ℝ) / 2)) * (Real.log (2 * t ^ (-(1 : ℝ) / 2))) ^ (2 * d)) := by ring
            _ = bound t := by rw [← Real.rpow_add ht.1]
        · simp only [hlt, ↓reduceIte, norm_zero]
          have hU_ge1 : 1 ≤ 2 * t ^ (-(1 : ℝ) / 2) := by
            have h1 := Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht.1 ht.2 (by norm_num : (-(1 : ℝ) / 2) ≤ 0)
            linarith
          have hlog_nn : 0 ≤ Real.log (2 * t ^ (-(1 : ℝ) / 2)) := Real.log_nonneg hU_ge1
          have ht_nn : 0 ≤ t ^ (α + (d : ℝ) / 2) := Real.rpow_nonneg ht.1.le _
          dsimp [bound]; exact mul_nonneg hC₃_nn (mul_nonneg ht_nn (pow_nonneg hlog_nn _))
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        have hlim_t := (hD_lim t ht.1).const_mul (t ^ α)
        refine hlim_t.congr' ?_
        filter_upwards [eventually_ge_atTop (max L₀ (Nat.ceil (t⁻¹) + 1))] with L hL
        have hL₀ : L₀ ≤ L := le_trans (le_max_left _ _) hL
        have hL_gt : t⁻¹ < (L : ℝ) ^ 2 := by
          have h1 : t⁻¹ ≤ (Nat.ceil (t⁻¹) : ℝ) := Nat.le_ceil _
          have h2 : (Nat.ceil (t⁻¹) : ℝ) + 1 ≤ (L : ℝ) := by exact_mod_cast (le_trans (le_max_right _ _) hL)
          have hL1 : 1 ≤ (L : ℝ) := by linarith [show 0 ≤ (Nat.ceil (t⁻¹) : ℝ) by positivity]
          nlinarith
        have hL_sq_pos : (0 : ℝ) < (L : ℝ) ^ 2 := by linarith [inv_pos.mpr ht.1]
        have hlt : ((L : ℝ) ^ 2)⁻¹ < t := by
          rw [inv_lt_comm₀ hL_sq_pos ht.1]; exact hL_gt
        simp [fMid, hL₀, hlt]
    have hsum_lim := hLow_zero.add hMid_lim
    rw [zero_add] at hsum_lim
    refine hsum_lim.congr' ?_
    filter_upwards [eventually_ge_atTop L₀] with L hL
    have hint_low : IntegrableOn (fLow L) (Set.Ioc 0 1) volume := by
      have heq : ∀ t ∈ Set.Ioc (0 : ℝ) 1, fLow L t = (Set.Iic ((L : ℝ) ^ 2)⁻¹).indicator (fun t => t ^ α * Dfn L t) t := by
        intro t _; by_cases h : t ≤ ((L : ℝ) ^ 2)⁻¹ <;> simp [fLow, hL, h]
      exact ((hint_all L).indicator measurableSet_Iic).congr_fun (fun t ht => (heq t ht).symm) measurableSet_Ioc
    have hint_mid : IntegrableOn (fMid L) (Set.Ioc 0 1) volume := by
      have heq : ∀ t ∈ Set.Ioc (0 : ℝ) 1, fMid L t = (Set.Ioi ((L : ℝ) ^ 2)⁻¹).indicator (fun t => t ^ α * Dfn L t) t := by
        intro t _; by_cases h : ((L : ℝ) ^ 2)⁻¹ < t <;> simp [fMid, hL, h]
      exact ((hint_all L).indicator measurableSet_Ioi).congr_fun (fun t ht => (heq t ht).symm) measurableSet_Ioc
    rw [← integral_add hint_low hint_mid]
    refine setIntegral_congr_fun measurableSet_Ioc fun t _ => ?_
    dsimp [fLow, fMid]
    by_cases h : t ≤ ((L : ℝ) ^ 2)⁻¹
    · simp [hL, h, not_lt.mpr h]
    · simp [hL, h, lt_of_not_ge h]
  -- Core convergence on `Ioi 1` for ANY `α < d / 2 - 1` (covers `s/2 - 1` for `s < d` AND `-1` for `log`!):
  -- `∫_{1}^∞ t^α * (Dfn L t - 1) → ∫_{1}^∞ t^α * (Γ.thetaSeries t - 1 - t^(-d/2))`!
  have hcore_1i : ∀ α : ℝ, α < (d : ℝ) / 2 - 1 →
      (∀ L : ℕ, L₀ ≤ L → IntegrableOn (fun t : ℝ => t ^ α * (Dfn L t - 1)) (Set.Ioi 1) volume) ∧
      Tendsto (fun L : ℕ => ∫ t in Set.Ioi (1 : ℝ), t ^ α * (Dfn L t - 1))
        atTop (nhds (∫ t in Set.Ioi (1 : ℝ), t ^ α * (Γ.thetaSeries t - 1 - t ^ (-(d : ℝ) / 2)))) := by
    intro α hα
    let bound : ℝ → ℝ := fun t => C₄ * t ^ (α - (d : ℝ) / 2)
    have hbound_int : IntegrableOn bound (Set.Ioi 1) volume :=
      (integral_Ioi_one_rpow (by linarith : α - (d : ℝ) / 2 < -1)).1.const_mul C₄
    have hint_1i : ∀ L : ℕ, L₀ ≤ L → IntegrableOn (fun t : ℝ => t ^ α * (Dfn L t - 1)) (Set.Ioi 1) volume := by
      intro L hL
      refine Integrable.mono' hbound_int
        (((continuousOn_id.rpow_const fun t ht => Or.inl (lt_trans zero_lt_one ht).ne').mul
          (((hD_cont L).mono (Set.Ioi_subset_Ioi zero_le_one)).sub continuousOn_const)).aestronglyMeasurable
          measurableSet_Ioi) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : 0 < t := lt_trans zero_lt_one ht
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg ht0.le α)]
      have hb := (hlarge (P L hL) (hPΓ L hL) (1 / 4) t (by norm_num) (by norm_num) ht.le).2
      simp only [Dfn, hL, ↓reduceDIte]
      calc t ^ α * |(P L hL).D_flat t - 1|
          ≤ t ^ α * (C₄ * t ^ (-(d : ℝ) / 2)) := mul_le_mul_of_nonneg_left hb (Real.rpow_nonneg ht0.le α)
        _ = C₄ * (t ^ α * t ^ (-(d : ℝ) / 2)) := by ring
        _ = bound t := by rw [← Real.rpow_add ht0]; congr 2; ring
    refine ⟨hint_1i, ?_⟩
    -- Dominated convergence on `Ioi 1` (replace `L < L₀` by `0` via `Eventually`)
    refine tendsto_integral_filter_of_dominated_convergence bound ?_ ?_ hbound_int ?_
    · filter_upwards [eventually_ge_atTop L₀] with L hL
      exact (hint_1i L hL).aestronglyMeasurable
    · filter_upwards [eventually_ge_atTop L₀] with L hL
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : 0 < t := lt_trans zero_lt_one ht
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg ht0.le α)]
      have hb := (hlarge (P L hL) (hPΓ L hL) (1 / 4) t (by norm_num) (by norm_num) ht.le).2
      simp only [Dfn, hL, ↓reduceDIte]
      calc t ^ α * |(P L hL).D_flat t - 1|
          ≤ t ^ α * (C₄ * t ^ (-(d : ℝ) / 2)) := mul_le_mul_of_nonneg_left hb (Real.rpow_nonneg ht0.le α)
        _ = C₄ * (t ^ α * t ^ (-(d : ℝ) / 2)) := by ring
        _ = bound t := by rw [← Real.rpow_add ht0]; congr 2; ring
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : 0 < t := lt_trans zero_lt_one ht
      have h1 := ((hD_lim t ht0).sub (tendsto_const_nhds (x := (1 : ℝ)))).const_mul (t ^ α)
      simpa [sub_sub, add_comm] using h1
  -- Assemble the 3 regimes!
  refine ⟨?_, ?_, ?_⟩
  · -- Regime 1: `0 < s < d`
    intro s hs0 hsd
    rw [epsteinZeta_eq_subcrit Γ hs0 hsd]
    have h01 := hcore_01 (s / 2 - 1) (by linarith)
    have h1i := hcore_1i (s / 2 - 1) (by linarith)
    have hsub01 := (integral_Ioc_zero_one_rpow (by linarith : -1 < s / 2 - 1)).1
    have hlim_all : Tendsto (fun L : ℕ =>
        ((∫ t in Set.Ioc (0 : ℝ) 1, t ^ (s / 2 - 1) * Dfn L t) - ∫ t in Set.Ioc (0 : ℝ) 1, t ^ (s / 2 - 1)) +
        (∫ t in Set.Ioi (1 : ℝ), t ^ (s / 2 - 1) * (Dfn L t - 1)))
        atTop (nhds (∫ t in Set.Ioi (0 : ℝ), t ^ (s / 2 - 1) * (Γ.thetaSeries t - 1 - t ^ (-(d : ℝ) / 2)))) := by
      have hlim_sum := (h01.2.sub (tendsto_const_nhds (x := ∫ t in Set.Ioc (0 : ℝ) 1, t ^ (s / 2 - 1)))).add h1i.2
      have htarget : ((∫ t in Set.Ioc (0 : ℝ) 1, t ^ (s / 2 - 1) * (Γ.thetaSeries t - t ^ (-(d : ℝ) / 2))) -
            ∫ t in Set.Ioc (0 : ℝ) 1, t ^ (s / 2 - 1)) +
            (∫ t in Set.Ioi (1 : ℝ), t ^ (s / 2 - 1) * (Γ.thetaSeries t - 1 - t ^ (-(d : ℝ) / 2))) =
          ∫ t in Set.Ioi (0 : ℝ), t ^ (s / 2 - 1) * (Γ.thetaSeries t - 1 - t ^ (-(d : ℝ) / 2)) := by
        have hint_lat := (lattice_mellin_integrands_integrableOn Γ hd).2.1 s hs0 hsd
        rw [← Set.Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1),
          setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
            (hint_lat.mono_set Set.Ioc_subset_Ioi_self) (hint_lat.mono_set (Set.Ioi_subset_Ioi zero_le_one))]
        congr 1
        have hlat01 : IntegrableOn (fun t => t ^ (s / 2 - 1) * (Γ.thetaSeries t - t ^ (-(d : ℝ) / 2))) (Set.Ioc 0 1) volume := by
          have hrew : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
              t ^ (s / 2 - 1) * (Γ.thetaSeries t - t ^ (-(d : ℝ) / 2)) =
              t ^ (s / 2 - 1) * (Γ.thetaSeries t - 1 - t ^ (-(d : ℝ) / 2)) + t ^ (s / 2 - 1) := fun t _ => by ring
          exact ((hint_lat.mono_set Set.Ioc_subset_Ioi_self).add hsub01).congr_fun
            (fun t ht => (hrew t ht).symm) measurableSet_Ioc
        rw [← integral_sub hlat01 hsub01]
        exact setIntegral_congr_fun measurableSet_Ioc fun t _ => by ring
      rwa [htarget] at hlim_sum
    refine (hlim_all.const_mul (mellinK (s / 2))).congr' ?_
    filter_upwards [eventually_ge_atTop L₀] with L hL
    congr 1
    have hL01 : IntegrableOn (fun t : ℝ => t ^ (s / 2 - 1) * (Dfn L t - 1)) (Set.Ioc 0 1) volume := by
      have hrew : ∀ t ∈ Set.Ioc (0 : ℝ) 1, t ^ (s / 2 - 1) * (Dfn L t - 1) =
          t ^ (s / 2 - 1) * Dfn L t - t ^ (s / 2 - 1) := fun t _ => by ring
      exact ((h01.1 L).sub hsub01).congr_fun (fun t ht => (hrew t ht).symm) measurableSet_Ioc
    rw [← Set.Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1),
      setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi hL01 (h1i.1 L hL)]
    congr 1
    rw [← integral_sub (h01.1 L) hsub01]
    exact setIntegral_congr_fun measurableSet_Ioc fun t _ => by ring
  · -- Regime 2: `-2 < s < 0`
    intro s hs0 hs1
    rw [epsteinZeta_eq_neg Γ hs0 hs1]
    have h01 := hcore_01 (s / 2 - 1) (by linarith)
    have h1i := hcore_1i (s / 2 - 1) (by linarith)
    have hadd1i := (integral_Ioi_one_rpow (by linarith : s / 2 - 1 < -1)).1
    have hlim_all : Tendsto (fun L : ℕ =>
        (∫ t in Set.Ioc (0 : ℝ) 1, t ^ (s / 2 - 1) * Dfn L t) +
        ((∫ t in Set.Ioi (1 : ℝ), t ^ (s / 2 - 1) * (Dfn L t - 1)) + ∫ t in Set.Ioi (1 : ℝ), t ^ (s / 2 - 1)))
        atTop (nhds (∫ t in Set.Ioi (0 : ℝ), t ^ (s / 2 - 1) * (Γ.thetaSeries t - t ^ (-(d : ℝ) / 2)))) := by
      have hlim_sum := h01.2.add (h1i.2.add (tendsto_const_nhds (x := ∫ t in Set.Ioi (1 : ℝ), t ^ (s / 2 - 1))))
      have htarget : (∫ t in Set.Ioc (0 : ℝ) 1, t ^ (s / 2 - 1) * (Γ.thetaSeries t - t ^ (-(d : ℝ) / 2))) +
            ((∫ t in Set.Ioi (1 : ℝ), t ^ (s / 2 - 1) * (Γ.thetaSeries t - 1 - t ^ (-(d : ℝ) / 2))) +
              ∫ t in Set.Ioi (1 : ℝ), t ^ (s / 2 - 1)) =
          ∫ t in Set.Ioi (0 : ℝ), t ^ (s / 2 - 1) * (Γ.thetaSeries t - t ^ (-(d : ℝ) / 2)) := by
        have hint_lat := (lattice_mellin_integrands_integrableOn Γ hd).2.2.1 s hs0 hs1
        rw [← Set.Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1),
          setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
            (hint_lat.mono_set Set.Ioc_subset_Ioi_self) (hint_lat.mono_set (Set.Ioi_subset_Ioi zero_le_one))]
        congr 1
        have hlat1i : IntegrableOn (fun t => t ^ (s / 2 - 1) * (Γ.thetaSeries t - 1 - t ^ (-(d : ℝ) / 2))) (Set.Ioi 1) volume := by
          have hrew : ∀ t ∈ Set.Ioi (1 : ℝ),
              t ^ (s / 2 - 1) * (Γ.thetaSeries t - 1 - t ^ (-(d : ℝ) / 2)) =
              t ^ (s / 2 - 1) * (Γ.thetaSeries t - t ^ (-(d : ℝ) / 2)) - t ^ (s / 2 - 1) := fun t _ => by ring
          exact ((hint_lat.mono_set (Set.Ioi_subset_Ioi zero_le_one)).sub hadd1i).congr_fun
            (fun t ht => (hrew t ht).symm) measurableSet_Ioi
        rw [← integral_add hlat1i hadd1i]
        exact setIntegral_congr_fun measurableSet_Ioi fun t _ => by ring
      rwa [htarget] at hlim_sum
    refine (hlim_all.const_mul (mellinK (s / 2))).congr' ?_
    filter_upwards [eventually_ge_atTop L₀] with L hL
    congr 1
    have hL1i : IntegrableOn (fun t : ℝ => t ^ (s / 2 - 1) * Dfn L t) (Set.Ioi 1) volume := by
      have hrew : ∀ t ∈ Set.Ioi (1 : ℝ), t ^ (s / 2 - 1) * Dfn L t =
          t ^ (s / 2 - 1) * (Dfn L t - 1) + t ^ (s / 2 - 1) := fun t _ => by ring
      exact ((h1i.1 L hL).add hadd1i).congr_fun (fun t ht => (hrew t ht).symm) measurableSet_Ioi
    rw [← Set.Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1),
      setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi (h01.1 L) hL1i]
    congr 1
    rw [← integral_add (h1i.1 L hL) hadd1i]
    exact setIntegral_congr_fun measurableSet_Ioi fun t _ => by ring
  · -- Regime 3: `log`
    unfold UnitLattice.epsteinZetaDerivZero
    have h01 := hcore_01 (-1 : ℝ) (by norm_num)
    have h1i := hcore_1i (-1 : ℝ) (by linarith)
    have hh01 : IntegrableOn (fun t : ℝ => (Real.exp (-Real.pi * t) - 1) / t) (Set.Ioc 0 1) volume := by
      refine Integrable.mono' (integrableOn_const (by simp) : IntegrableOn (fun _ : ℝ => Real.pi) (Set.Ioc 0 1) volume) ?_ ?_
      · exact (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.sub
          continuousOn_const).div continuousOn_id (fun t ht => ht.1.ne')).aestronglyMeasurable measurableSet_Ioc
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        rw [Real.norm_eq_abs, abs_div, abs_of_pos ht.1]
        have h1 : Real.exp (-Real.pi * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos, ht.1])
        have h2 : 1 - Real.pi * t ≤ Real.exp (-Real.pi * t) := by
          have := Real.add_one_le_exp (-Real.pi * t); linarith
        rw [abs_of_nonpos (by linarith), neg_sub, div_le_iff₀ ht.1]; linarith
    have hh1i : IntegrableOn (fun t : ℝ => Real.exp (-Real.pi * t) / t) (Set.Ioi 1) volume := by
      refine Integrable.mono' ((integral_Ioi_one_rpow (by norm_num : (-2 : ℝ) < -1)).1.const_mul (1 / Real.pi)) ?_ ?_
      · exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.div
          continuousOn_id (fun t ht => (lt_trans zero_lt_one ht).ne')).aestronglyMeasurable measurableSet_Ioi
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have ht0 : 0 < t := lt_trans zero_lt_one ht
        rw [Real.norm_of_nonneg (div_nonneg (Real.exp_nonneg _) ht0.le)]
        have h1 : Real.pi * t ≤ Real.exp (Real.pi * t) := by
          have := Real.add_one_le_exp (Real.pi * t); linarith
        have hexp_le : Real.exp (-Real.pi * t) ≤ 1 / (Real.pi * t) := by
          rw [show -Real.pi * t = -(Real.pi * t) by ring, Real.exp_neg, one_div]
          exact inv_anti₀ (mul_pos Real.pi_pos ht0) h1
        calc Real.exp (-Real.pi * t) / t ≤ (1 / (Real.pi * t)) / t := div_le_div_of_nonneg_right hexp_le ht0.le
          _ = (1 / Real.pi) * t ^ (-2 : ℝ) := by
              rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg ht0.le, Real.rpow_natCast]
              field_simp [Real.pi_pos.ne', ht0.ne']
    have hlim_all : Tendsto (fun L : ℕ =>
        ((∫ t in Set.Ioc (0 : ℝ) 1, t ^ (-1 : ℝ) * Dfn L t) +
          ∫ t in Set.Ioc (0 : ℝ) 1, (Real.exp (-Real.pi * t) - 1) / t) +
        ((∫ t in Set.Ioi (1 : ℝ), t ^ (-1 : ℝ) * (Dfn L t - 1)) +
          ∫ t in Set.Ioi (1 : ℝ), Real.exp (-Real.pi * t) / t))
        atTop (nhds (∫ t in Set.Ioi (0 : ℝ),
          (Γ.thetaSeries t - 1 - t ^ (-(d : ℝ) / 2) + Real.exp (-Real.pi * t)) / t)) := by
      have hlim_sum := (h01.2.add (tendsto_const_nhds (x := ∫ t in Set.Ioc (0 : ℝ) 1, (Real.exp (-Real.pi * t) - 1) / t))).add
        (h1i.2.add (tendsto_const_nhds (x := ∫ t in Set.Ioi (1 : ℝ), Real.exp (-Real.pi * t) / t)))
      have htarget : ((∫ t in Set.Ioc (0 : ℝ) 1, t ^ (-1 : ℝ) * (Γ.thetaSeries t - t ^ (-(d : ℝ) / 2))) +
            ∫ t in Set.Ioc (0 : ℝ) 1, (Real.exp (-Real.pi * t) - 1) / t) +
            ((∫ t in Set.Ioi (1 : ℝ), t ^ (-1 : ℝ) * (Γ.thetaSeries t - 1 - t ^ (-(d : ℝ) / 2))) +
              ∫ t in Set.Ioi (1 : ℝ), Real.exp (-Real.pi * t) / t) =
          ∫ t in Set.Ioi (0 : ℝ), (Γ.thetaSeries t - 1 - t ^ (-(d : ℝ) / 2) + Real.exp (-Real.pi * t)) / t := by
        have hint_lat := (lattice_mellin_integrands_integrableOn Γ hd).2.2.2.1
        rw [← Set.Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1),
          setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
            (hint_lat.mono_set Set.Ioc_subset_Ioi_self) (hint_lat.mono_set (Set.Ioi_subset_Ioi zero_le_one))]
        congr 1
        · have hlat01 : IntegrableOn (fun t : ℝ => t ^ (-1 : ℝ) * (Γ.thetaSeries t - t ^ (-(d : ℝ) / 2))) (Set.Ioc 0 1) volume := by
            have hrew : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
                t ^ (-1 : ℝ) * (Γ.thetaSeries t - t ^ (-(d : ℝ) / 2)) =
                (Γ.thetaSeries t - 1 - t ^ (-(d : ℝ) / 2) + Real.exp (-Real.pi * t)) / t -
                  (Real.exp (-Real.pi * t) - 1) / t := fun t ht => by
              rw [Real.rpow_neg_one]; field_simp [ht.1.ne']; ring
            exact ((hint_lat.mono_set Set.Ioc_subset_Ioi_self).sub hh01).congr_fun
              (fun t ht => (hrew t ht).symm) measurableSet_Ioc
          rw [← integral_add hlat01 hh01]
          exact setIntegral_congr_fun measurableSet_Ioc fun t ht => by
            rw [Real.rpow_neg_one]; field_simp [ht.1.ne']; ring
        · have hlat1i : IntegrableOn (fun t : ℝ => t ^ (-1 : ℝ) * (Γ.thetaSeries t - 1 - t ^ (-(d : ℝ) / 2))) (Set.Ioi 1) volume := by
            have hrew : ∀ t ∈ Set.Ioi (1 : ℝ),
                t ^ (-1 : ℝ) * (Γ.thetaSeries t - 1 - t ^ (-(d : ℝ) / 2)) =
                (Γ.thetaSeries t - 1 - t ^ (-(d : ℝ) / 2) + Real.exp (-Real.pi * t)) / t -
                  Real.exp (-Real.pi * t) / t := fun t ht => by
              rw [Real.rpow_neg_one]; field_simp [(lt_trans zero_lt_one ht).ne']; ring
            exact ((hint_lat.mono_set (Set.Ioi_subset_Ioi zero_le_one)).sub hh1i).congr_fun
              (fun t ht => (hrew t ht).symm) measurableSet_Ioi
          rw [← integral_add hlat1i hh1i]
          exact setIntegral_congr_fun measurableSet_Ioi fun t ht => by
            rw [Real.rpow_neg_one]; field_simp [(lt_trans zero_lt_one ht).ne']
      rwa [htarget] at hlim_sum
    refine (hlim_all.const_mul (1 / 2 : ℝ)).congr' ?_
    filter_upwards [eventually_ge_atTop L₀] with L hL
    congr 1
    have hL01 : IntegrableOn (fun t : ℝ => (Dfn L t - 1 + Real.exp (-Real.pi * t)) / t) (Set.Ioc 0 1) volume := by
      have hrew : ∀ t ∈ Set.Ioc (0 : ℝ) 1, (Dfn L t - 1 + Real.exp (-Real.pi * t)) / t =
          t ^ (-1 : ℝ) * Dfn L t + (Real.exp (-Real.pi * t) - 1) / t := fun t ht => by
        rw [Real.rpow_neg_one]; field_simp [ht.1.ne']; ring
      exact ((h01.1 L).add hh01).congr_fun (fun t ht => (hrew t ht).symm) measurableSet_Ioc
    have hL1i : IntegrableOn (fun t : ℝ => (Dfn L t - 1 + Real.exp (-Real.pi * t)) / t) (Set.Ioi 1) volume := by
      have hrew : ∀ t ∈ Set.Ioi (1 : ℝ), (Dfn L t - 1 + Real.exp (-Real.pi * t)) / t =
          t ^ (-1 : ℝ) * (Dfn L t - 1) + Real.exp (-Real.pi * t) / t := fun t ht => by
        rw [Real.rpow_neg_one]; field_simp [(lt_trans zero_lt_one ht).ne']
      exact ((h1i.1 L hL).add hh1i).congr_fun (fun t ht => (hrew t ht).symm) measurableSet_Ioi
    rw [← Set.Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1),
      setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi hL01 hL1i]
    congr 1
    · rw [← integral_add (h01.1 L) hh01]
      exact setIntegral_congr_fun measurableSet_Ioc fun t ht => by
        rw [Real.rpow_neg_one]; field_simp [ht.1.ne']; ring
    · rw [← integral_add (h1i.1 L hL) hh1i]
      exact setIntegral_congr_fun measurableSet_Ioi fun t ht => by
        rw [Real.rpow_neg_one]; field_simp [(lt_trans zero_lt_one ht).ne']

/-- Step 2 of Theorem 5.6 (`ε ↓ 0` at fixed `P : FlatCubeParams d`):
for `U_flat P ε t = if t ≤ 1 then min (16 π d L^(d+2) t) (1 + S(t(1+ε)⁻²) - I(t(1+ε)²)) else 1 + S(t(1+ε)⁻²) - I(t(1+ε)²)`,
its `Ioc 0 1` and `Ioi 1` weighted integrals converge as `ε → 0⁺` to values `≤` the corresponding
`P.D_flat` integrals. -/
theorem mellin_curved_bound_le_D_flat_of_eps_small {d : ℕ} (P : FlatCubeParams d) :
    let U : ℝ → ℝ → ℝ := fun ε t =>
      if t ≤ 1 then
        min (16 * Real.pi * (d : ℝ) * (P.L : ℝ) ^ (d + 2) * t)
          (1 + P.S_flat (t * (1 + ε)⁻¹ ^ 2) - P.I_flat (t * (1 + ε) ^ 2))
      else
        1 + P.S_flat (t * (1 + ε)⁻¹ ^ 2) - P.I_flat (t * (1 + ε) ^ 2)
    (∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
      (∀ α : ℝ, -2 < α → IntegrableOn (fun t : ℝ => t ^ α * U ε t) (Set.Ioc 0 1) volume) ∧
      (∀ α : ℝ, α < (d : ℝ) / 2 - 1 → IntegrableOn (fun t : ℝ => t ^ α * (U ε t - 1)) (Set.Ioi 1) volume)) ∧
    (∀ α : ℝ, -2 < α →
      ∃ lim01 : ℝ, lim01 ≤ (∫ t in Set.Ioc (0 : ℝ) 1, t ^ α * P.D_flat t) ∧
        Tendsto (fun k : ℕ => ∫ t in Set.Ioc (0 : ℝ) 1, t ^ α * U (1 / ((k : ℝ) + 4)) t)
          atTop (nhds lim01)) ∧
    (∀ α : ℝ, α < (d : ℝ) / 2 - 1 →
      Tendsto (fun k : ℕ => ∫ t in Set.Ioi (1 : ℝ), t ^ α * (U (1 / ((k : ℝ) + 4)) t - 1))
        atTop (nhds (∫ t in Set.Ioi (1 : ℝ), t ^ α * (P.D_flat t - 1)))) := by
  intro U
  have hd : 2 ≤ d := P.hd
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  let A_L : ℝ := 16 * Real.pi * (d : ℝ) * (P.L : ℝ) ^ (d + 2)
  have hA_pos : 0 < A_L := by have := P.L_pos; dsimp [A_L]; positivity
  rcases FlatCubeParams.large_t_uniform_bounds P.Γ hd with ⟨C₄, hC₄, hlarge⟩
  -- For any `ε ∈ (0, 1/2)` and `t > 0`, `0 ≤ 1 + S(t(1+ε)⁻²) - I(t(1+ε)²)` via `curvedCubeEnergy_unbiased_bounds`
  have hSI_nn : ∀ ε : ℝ, 0 < ε → ε < 1 / 2 → ∀ t : ℝ, 0 < t →
      0 ≤ 1 + P.S_flat (t * (1 + ε)⁻¹ ^ 2) - P.I_flat (t * (1 + ε) ^ 2) := by
    intro ε hε0 hε1 t ht
    let ψ : (Fin d → ℝ) → Euc d := fun x => (EuclideanSpace.equiv (Fin d) ℝ).symm x
    have hψ_meas : Measurable ψ := (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.measurable
    have hbi : ∀ x ∈ axisBox (fun _ => (0 : ℝ)) (fun _ => (P.L : ℝ)),
        ∀ y ∈ axisBox (fun _ => (0 : ℝ)) (fun _ => (P.L : ℝ)),
        (1 + ε)⁻¹ * ‖(EuclideanSpace.equiv (Fin d) ℝ).symm x - (EuclideanSpace.equiv (Fin d) ℝ).symm y‖ ≤
          ‖ψ x - ψ y‖ ∧
        ‖ψ x - ψ y‖ ≤
          (1 + ε) * ‖(EuclideanSpace.equiv (Fin d) ℝ).symm x - (EuclideanSpace.equiv (Fin d) ℝ).symm y‖ := by
      intro x _ y _
      have hnn := norm_nonneg (ψ x - ψ y)
      have h1 : (1 + ε)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
      exact ⟨by nlinarith, by nlinarith⟩
    have h := P.curvedCubeEnergy_unbiased_bounds ψ hψ_meas ε hε0 hε1 hbi t ht
    linarith [h.1, h.2.2]
  have hU_cont : ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
      ContinuousOn (fun t : ℝ => 1 + P.S_flat (t * (1 + ε)⁻¹ ^ 2) - P.I_flat (t * (1 + ε) ^ 2)) (Set.Ioi 0) := by
    intro ε hε0 _
    refine (continuousOn_const.add ?_).sub ?_
    · exact P.continuousOn_S_flat.comp (continuousOn_id.mul continuousOn_const)
        fun t ht => mul_pos ht (pow_pos (inv_pos.mpr (by linarith)) 2)
    · exact P.continuousOn_I_flat.comp (continuousOn_id.mul continuousOn_const)
        fun t ht => mul_pos ht (pow_pos (by linarith) 2)
  have hint_all : ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
      (∀ α : ℝ, -2 < α → IntegrableOn (fun t : ℝ => t ^ α * U ε t) (Set.Ioc 0 1) volume) ∧
      (∀ α : ℝ, α < (d : ℝ) / 2 - 1 → IntegrableOn (fun t : ℝ => t ^ α * (U ε t - 1)) (Set.Ioi 1) volume) := by
    intro ε hε0 hε1
    constructor
    · intro α hα
      have hdom : IntegrableOn (fun t : ℝ => A_L * t ^ (α + 1)) (Set.Ioc 0 1) volume :=
        (integral_Ioc_zero_one_rpow (by linarith : -1 < α + 1)).1.const_mul A_L
      refine Integrable.mono' hdom ?_ ?_
      · have hcont : ContinuousOn (fun t : ℝ => t ^ α * min (A_L * t)
            (1 + P.S_flat (t * (1 + ε)⁻¹ ^ 2) - P.I_flat (t * (1 + ε) ^ 2))) (Set.Ioc 0 1) :=
          (continuousOn_id.rpow_const fun t ht => Or.inl ht.1.ne').mul
            ((continuousOn_const.mul continuousOn_id).inf ((hU_cont ε hε0 hε1).mono fun t ht => ht.1))
        refine (hcont.aestronglyMeasurable measurableSet_Ioc).congr ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        simp [U, ht.2, A_L]
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        simp only [U, ht.2, ↓reduceIte]
        have hnn : 0 ≤ min (A_L * t) (1 + P.S_flat (t * (1 + ε)⁻¹ ^ 2) - P.I_flat (t * (1 + ε) ^ 2)) :=
          le_min (mul_nonneg hA_pos.le ht.1.le) (hSI_nn ε hε0 hε1 t ht.1)
        rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg ht.1.le α) hnn)]
        calc t ^ α * min (A_L * t) (1 + P.S_flat (t * (1 + ε)⁻¹ ^ 2) - P.I_flat (t * (1 + ε) ^ 2))
            ≤ t ^ α * (A_L * t) := mul_le_mul_of_nonneg_left (min_le_left _ _) (Real.rpow_nonneg ht.1.le α)
          _ = A_L * (t ^ α * t ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
          _ = A_L * t ^ (α + 1) := by rw [← Real.rpow_add ht.1]
    · intro α hα
      have hdom : IntegrableOn (fun t : ℝ => C₄ * t ^ (α - (d : ℝ) / 2)) (Set.Ioi 1) volume :=
        (integral_Ioi_one_rpow (by linarith : α - (d : ℝ) / 2 < -1)).1.const_mul C₄
      refine Integrable.mono' hdom ?_ ?_
      · have hcont : ContinuousOn (fun t : ℝ => t ^ α *
            (P.S_flat (t * (1 + ε)⁻¹ ^ 2) - P.I_flat (t * (1 + ε) ^ 2))) (Set.Ioi 1) :=
          (continuousOn_id.rpow_const fun t ht => Or.inl (lt_trans zero_lt_one ht).ne').mul
            ((P.continuousOn_S_flat.comp (continuousOn_id.mul continuousOn_const)
                fun t ht => mul_pos (lt_trans zero_lt_one ht) (pow_pos (inv_pos.mpr (by linarith)) 2)).sub
             (P.continuousOn_I_flat.comp (continuousOn_id.mul continuousOn_const)
                fun t ht => mul_pos (lt_trans zero_lt_one ht) (pow_pos (by linarith) 2)))
        refine (hcont.aestronglyMeasurable measurableSet_Ioi).congr ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        simp only [U, not_le.mpr ht, ↓reduceIte]; ring
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have ht0 : 0 < t := lt_trans zero_lt_one ht
        simp only [U, not_le.mpr ht, ↓reduceIte]
        rw [show 1 + P.S_flat (t * (1 + ε)⁻¹ ^ 2) - P.I_flat (t * (1 + ε) ^ 2) - 1 =
          P.S_flat (t * (1 + ε)⁻¹ ^ 2) - P.I_flat (t * (1 + ε) ^ 2) by ring,
          Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg ht0.le α)]
        have hb := (hlarge P rfl ε t hε0 hε1 ht.le).1
        calc t ^ α * |P.S_flat (t * (1 + ε)⁻¹ ^ 2) - P.I_flat (t * (1 + ε) ^ 2)|
            ≤ t ^ α * (C₄ * t ^ (-(d : ℝ) / 2)) := mul_le_mul_of_nonneg_left hb (Real.rpow_nonneg ht0.le α)
          _ = C₄ * (t ^ α * t ^ (-(d : ℝ) / 2)) := by ring
          _ = C₄ * t ^ (α - (d : ℝ) / 2) := by rw [← Real.rpow_add ht0]; congr 2; ring
  have heps_pos : ∀ k : ℕ, 0 < 1 / ((k : ℝ) + 4) := fun k => by positivity
  have heps_lt : ∀ k : ℕ, 1 / ((k : ℝ) + 4) < 1 / 2 := fun k => by
    rw [one_div_lt_one_div (by positivity) (by norm_num)]; linarith [Nat.cast_nonneg (α := ℝ) k]
  have heps_zero : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 4)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 4 tendsto_natCast_atTop_atTop)
  have hSI_lim : ∀ t : ℝ, 0 < t →
      Tendsto (fun k : ℕ => 1 + P.S_flat (t * (1 + 1 / ((k : ℝ) + 4))⁻¹ ^ 2) -
        P.I_flat (t * (1 + 1 / ((k : ℝ) + 4)) ^ 2)) atTop (nhds (P.D_flat t)) := by
    intro t ht
    rw [P.D_flat_eq t ht]
    have h1p : Tendsto (fun k : ℕ => 1 + 1 / ((k : ℝ) + 4)) atTop (nhds 1) := by
      simpa using tendsto_const_nhds.add heps_zero
    have hS_arg : Tendsto (fun k : ℕ => t * (1 + 1 / ((k : ℝ) + 4))⁻¹ ^ 2) atTop (nhds t) := by
      simpa using (((h1p.inv₀ one_ne_zero).pow 2).const_mul t)
    have hI_arg : Tendsto (fun k : ℕ => t * (1 + 1 / ((k : ℝ) + 4)) ^ 2) atTop (nhds t) := by
      simpa using ((h1p.pow 2).const_mul t)
    have hS_lim := (P.continuousOn_S_flat.continuousAt (Ioi_mem_nhds ht)).tendsto.comp hS_arg
    have hI_lim := (P.continuousOn_I_flat.continuousAt (Ioi_mem_nhds ht)).tendsto.comp hI_arg
    exact (tendsto_const_nhds.add hS_lim).sub hI_lim
  refine ⟨hint_all, ?_, ?_⟩
  · intro α hα
    refine ⟨∫ t in Set.Ioc (0 : ℝ) 1, t ^ α * min (A_L * t) (P.D_flat t), ?_, ?_⟩
    · -- `min (A_L * t) (P.D_flat t) ≤ P.D_flat t`!
      have hdom : IntegrableOn (fun t : ℝ => A_L * t ^ (α + 1)) (Set.Ioc 0 1) volume :=
        (integral_Ioc_zero_one_rpow (by linarith : -1 < α + 1)).1.const_mul A_L
      have hmin_int : IntegrableOn (fun t : ℝ => t ^ α * min (A_L * t) (P.D_flat t)) (Set.Ioc 0 1) volume := by
        refine Integrable.mono' hdom ?_ ?_
        · exact ((continuousOn_id.rpow_const fun t ht => Or.inl ht.1.ne').mul
            ((continuousOn_const.mul continuousOn_id).inf (P.continuousOn_D_flat.mono fun t ht => ht.1))).aestronglyMeasurable
            measurableSet_Ioc
        · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
          have hnn : 0 ≤ min (A_L * t) (P.D_flat t) := le_min (mul_nonneg hA_pos.le ht.1.le) (P.D_flat_nonneg t ht.1)
          rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg ht.1.le α) hnn)]
          calc t ^ α * min (A_L * t) (P.D_flat t)
              ≤ t ^ α * (A_L * t) := mul_le_mul_of_nonneg_left (min_le_left _ _) (Real.rpow_nonneg ht.1.le α)
            _ = A_L * (t ^ α * t ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
            _ = A_L * t ^ (α + 1) := by rw [← Real.rpow_add ht.1]
      -- `t ^ α * P.D_flat t` is integrable on `Ioc 0 1` by `D_flat_very_low_freq` + continuity!
      have hD_int : IntegrableOn (fun t : ℝ => t ^ α * P.D_flat t) (Set.Ioc 0 1) volume := by
        have hL_pos := P.L_pos
        have hL1 : (1 : ℝ) ≤ (P.L : ℝ) := by exact_mod_cast (by have := P.hL2; omega : 1 ≤ P.L)
        have hinv_le1 : ((P.L : ℝ) ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
        have hinv_pos : 0 < ((P.L : ℝ) ^ 2)⁻¹ := inv_pos.mpr (pow_pos hL_pos 2)
        let K_L : ℝ := ((4 : ℝ) ^ d * (2 * Real.pi + 4 * Real.pi ^ 2) ^ d * (6 * P.C₁) ^ 2) *
          (P.L : ℝ) ^ (2 - (d : ℝ)) * (Real.log (2 * (P.L : ℝ))) ^ (2 * d) + 1
        have ha : IntegrableOn (fun t : ℝ => t ^ α * P.D_flat t) (Set.Ioc 0 ((P.L : ℝ) ^ 2)⁻¹) volume := by
          refine Integrable.mono' (((integral_Ioc_zero_one_rpow (by linarith : -1 < α + 1)).1.mono_set
            (Set.Ioc_subset_Ioc_right hinv_le1)).const_mul K_L)
            (((continuousOn_id.rpow_const fun t ht => Or.inl ht.1.ne').mul
              (P.continuousOn_D_flat.mono fun t ht => ht.1)).aestronglyMeasurable measurableSet_Ioc) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
          rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg ht.1.le α) (P.D_flat_nonneg t ht.1))]
          have hv := P.D_flat_very_low_freq t ht.1 ((le_div_iff₀ (pow_pos hL_pos 2)).mp (by rw [one_div]; exact ht.2))
          have hle_K : P.D_flat t ≤ K_L * t := by dsimp [K_L]; nlinarith [ht.1]
          calc t ^ α * P.D_flat t ≤ t ^ α * (K_L * t) := mul_le_mul_of_nonneg_left hle_K (Real.rpow_nonneg ht.1.le α)
            _ = K_L * (t ^ α * t ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
            _ = K_L * t ^ (α + 1) := by rw [← Real.rpow_add ht.1]
        have hb : IntegrableOn (fun t : ℝ => t ^ α * P.D_flat t) (Set.Ioc ((P.L : ℝ) ^ 2)⁻¹ 1) volume :=
          ((continuousOn_id.rpow_const fun t ht => Or.inl (lt_of_lt_of_le hinv_pos ht.1).ne').mul
            (P.continuousOn_D_flat.mono fun t ht => lt_of_lt_of_le hinv_pos ht.1)).integrableOn_Icc.mono_set
            Set.Ioc_subset_Icc_self
        have hsplit : Set.Ioc (0 : ℝ) 1 = Set.Ioc 0 ((P.L : ℝ) ^ 2)⁻¹ ∪ Set.Ioc ((P.L : ℝ) ^ 2)⁻¹ 1 :=
          (Set.Ioc_union_Ioc_eq_Ioc hinv_pos.le hinv_le1).symm
        rw [hsplit]; exact ha.union hb
      exact setIntegral_mono_on hmin_int hD_int measurableSet_Ioc fun t ht =>
        mul_le_mul_of_nonneg_left (min_le_right _ _) (Real.rpow_nonneg ht.1.le α)
    · refine tendsto_integral_filter_of_dominated_convergence (fun t => A_L * t ^ (α + 1)) ?_ ?_
        ((integral_Ioc_zero_one_rpow (by linarith : -1 < α + 1)).1.const_mul A_L) ?_
      · exact Eventually.of_forall fun k => ((hint_all _ (heps_pos k) (heps_lt k)).1 α hα).aestronglyMeasurable
      · refine Eventually.of_forall fun k => ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        simp only [U, ht.2, ↓reduceIte]
        have hnn : 0 ≤ min (A_L * t)
            (1 + P.S_flat (t * (1 + 1 / ((k : ℝ) + 4))⁻¹ ^ 2) - P.I_flat (t * (1 + 1 / ((k : ℝ) + 4)) ^ 2)) :=
          le_min (mul_nonneg hA_pos.le ht.1.le) (hSI_nn _ (heps_pos k) (heps_lt k) t ht.1)
        rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg ht.1.le α) hnn)]
        calc t ^ α * min (A_L * t) _
            ≤ t ^ α * (A_L * t) := mul_le_mul_of_nonneg_left (min_le_left _ _) (Real.rpow_nonneg ht.1.le α)
          _ = A_L * (t ^ α * t ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
          _ = A_L * t ^ (α + 1) := by rw [← Real.rpow_add ht.1]
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        simp only [U, ht.2, ↓reduceIte]
        exact ((tendsto_const_nhds.min (hSI_lim t ht.1)).const_mul (t ^ α))
  · intro α hα
    refine tendsto_integral_filter_of_dominated_convergence (fun t => C₄ * t ^ (α - (d : ℝ) / 2)) ?_ ?_
      ((integral_Ioi_one_rpow (by linarith : α - (d : ℝ) / 2 < -1)).1.const_mul C₄) ?_
    · exact Eventually.of_forall fun k => ((hint_all _ (heps_pos k) (heps_lt k)).2 α hα).aestronglyMeasurable
    · refine Eventually.of_forall fun k => ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : 0 < t := lt_trans zero_lt_one ht
      simp only [U, not_le.mpr ht, ↓reduceIte]
      rw [show 1 + P.S_flat (t * (1 + 1 / ((k : ℝ) + 4))⁻¹ ^ 2) - P.I_flat (t * (1 + 1 / ((k : ℝ) + 4)) ^ 2) - 1 =
        P.S_flat (t * (1 + 1 / ((k : ℝ) + 4))⁻¹ ^ 2) - P.I_flat (t * (1 + 1 / ((k : ℝ) + 4)) ^ 2) by ring,
        Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg ht0.le α)]
      have hb := (hlarge P rfl _ t (heps_pos k) (heps_lt k) ht.le).1
      calc t ^ α * |P.S_flat (t * (1 + 1 / ((k : ℝ) + 4))⁻¹ ^ 2) - P.I_flat (t * (1 + 1 / ((k : ℝ) + 4)) ^ 2)|
          ≤ t ^ α * (C₄ * t ^ (-(d : ℝ) / 2)) := mul_le_mul_of_nonneg_left hb (Real.rpow_nonneg ht0.le α)
        _ = C₄ * (t ^ α * t ^ (-(d : ℝ) / 2)) := by ring
        _ = C₄ * t ^ (α - (d : ℝ) / 2) := by rw [← Real.rpow_add ht0]; congr 2; ring
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : 0 < t := lt_trans zero_lt_one ht
      simp only [U, not_le.mpr ht, ↓reduceIte]
      exact (((hSI_lim t ht0).sub tendsto_const_nhds).const_mul (t ^ α))

end SphericalCrystallization
