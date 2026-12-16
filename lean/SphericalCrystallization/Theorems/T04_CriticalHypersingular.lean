-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SphericalCrystallization.Core.Basic
public import SphericalCrystallization.Theorems.T01_RowIntegralBochner
public import SphericalCrystallization.Theorems.T02_MellinEpstein
public import SphericalCrystallization.Theorems.T03_Periodization
public import SphericalCrystallization.Theorems.T03_GaussianSaturation
public import SphericalCrystallization.Theorems.T04_PatchRecovery
public import SphericalCrystallization.Theorems.T04_PatchConfig
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup

@[expose] public section

namespace SphericalCrystallization

open scoped BigOperators Topology ENNReal Matrix Classical
open MeasureTheory Filter

/-! ### Section 1: General Reverse Fatou & Helper Lemmas -/

/-- Reverse Fatou upper bound on any measurable set `S ⊆ ℝ`: if `f N t ≤ g t` uniformly for `N ≥ N₀`
(`g` integrable on `S`) and `limsup_{N → ∞} f N t ≤ f_lim t` pointwise on `S`, then
`limsup_{N → ∞} ∫ t in S, f N t ≤ ∫ t in S, f_lim t`. -/
lemma limsup_integral_le_of_upper_bound {S : Set ℝ} (hS : MeasurableSet S)
    {f : ℕ → ℝ → ℝ} {f_lim g : ℝ → ℝ} {N₀ : ℕ}
    (hf_int : ∀ N : ℕ, N₀ ≤ N → IntegrableOn (f N) S volume)
    (hflim_int : IntegrableOn f_lim S volume)
    (hg_int : IntegrableOn g S volume)
    (hupper : ∀ N : ℕ, N₀ ≤ N → ∀ t ∈ S, f N t ≤ g t)
    (hlimsup : ∀ t ∈ S, ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, f N t ≤ f_lim t + ε) :
    ∀ ε : ℝ, 0 < ε →
      ∀ᶠ N : ℕ in atTop, (∫ t in S, f N t) ≤ (∫ t in S, f_lim t) + ε := by
  intro ε hε
  let g' : ℝ → ℝ := fun t => max (g t) (f_lim t)
  have hg'_int : IntegrableOn g' S volume := hg_int.sup hflim_int
  have hflim_nn : ∀ t : ℝ, 0 ≤ g' t - f_lim t := fun t => by
    dsimp only [g']; linarith [le_max_right (g t) (f_lim t)]
  have hf_nn : ∀ N : ℕ, N₀ ≤ N → ∀ t ∈ S, 0 ≤ g' t - f N t := fun N hN t ht => by
    dsimp only [g']; linarith [hupper N hN t ht, le_max_left (g t) (f_lim t)]
  have hlim_nn : 0 ≤ ∫ t in S, (g' t - f_lim t) :=
    setIntegral_nonneg hS fun t _ => hflim_nn t
  have hsub_lim : ∫ t in S, (g' t - f_lim t) = (∫ t in S, g' t) - (∫ t in S, f_lim t) :=
    integral_sub hg'_int hflim_int
  have hsub_N : ∀ N : ℕ, N₀ ≤ N →
      ∫ t in S, (g' t - f N t) = (∫ t in S, g' t) - (∫ t in S, f N t) := fun N hN =>
    integral_sub hg'_int (hf_int N hN)
  -- If `∫ (g' - f_lim) ≤ ε`, then since `∫ (g' - f N) ≥ 0` we are immediately done!
  by_cases hsmall : ∫ t in S, (g' t - f_lim t) ≤ ε
  · filter_upwards [Filter.eventually_ge_atTop N₀] with N hN
    have hnn : 0 ≤ ∫ t in S, (g' t - f N t) := setIntegral_nonneg hS (hf_nn N hN)
    rw [hsub_N N hN] at hnn
    rw [hsub_lim] at hsmall
    linarith
  · push Not at hsmall
    let F : ℕ → ℝ → ℝ≥0∞ := fun n t => ENNReal.ofReal (g' t - f (n + N₀) t)
    have hF_meas : ∀ n : ℕ, AEMeasurable (F n) (volume.restrict S) := fun n =>
      (hg'_int.sub (hf_int (n + N₀) (by omega))).aestronglyMeasurable.aemeasurable.ennreal_ofReal
    have hfatou := lintegral_liminf_le' (μ := volume.restrict S) (u := (atTop : Filter ℕ)) hF_meas
    have hpt_le : ∀ᵐ t ∂(volume.restrict S),
        ENNReal.ofReal (g' t - f_lim t) ≤ liminf (fun n : ℕ => F n t) atTop := by
      filter_upwards [ae_restrict_mem hS] with t ht
      refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ => ?_
      have hδ_pos : (0 : ℝ) < (δ : ℝ) := NNReal.coe_pos.mpr hδ
      have hev : ∀ᶠ n : ℕ in atTop, f (n + N₀) t ≤ f_lim t + (δ : ℝ) :=
        (Filter.tendsto_add_atTop_nat N₀).eventually (hlimsup t ht (δ : ℝ) hδ_pos)
      have hlim_ge : ENNReal.ofReal (g' t - f_lim t - (δ : ℝ)) ≤ liminf (fun n : ℕ => F n t) atTop := by
        refine le_liminf_of_le (f := (atTop : Filter ℕ)) (by isBoundedDefault) ?_
        filter_upwards [hev] with n hn
        exact ENNReal.ofReal_le_ofReal (by linarith)
      calc ENNReal.ofReal (g' t - f_lim t)
          = ENNReal.ofReal ((g' t - f_lim t - (δ : ℝ)) + (δ : ℝ)) := by ring_nf
        _ ≤ ENNReal.ofReal (g' t - f_lim t - (δ : ℝ)) + ENNReal.ofReal (δ : ℝ) :=
            ENNReal.ofReal_add_le
        _ ≤ liminf (fun n : ℕ => F n t) atTop + (δ : ℝ≥0∞) := by
            rw [ENNReal.ofReal_coe_nnreal]
            gcongr
    have hint_le : (∫⁻ t in S, ENNReal.ofReal (g' t - f_lim t)) ≤
        liminf (fun n : ℕ => ∫⁻ t in S, F n t) atTop :=
      le_trans (lintegral_mono_ae hpt_le) hfatou
    have hlim_eq : (∫⁻ t in S, ENNReal.ofReal (g' t - f_lim t)) =
        ENNReal.ofReal (∫ t in S, (g' t - f_lim t)) :=
      (ofReal_integral_eq_lintegral_ofReal (hg'_int.sub hflim_int)
        (Eventually.of_forall hflim_nn)).symm
    have hFn_eq : ∀ n : ℕ, (∫⁻ t in S, F n t) = ENNReal.ofReal (∫ t in S, (g' t - f (n + N₀) t)) := by
      intro n
      exact (ofReal_integral_eq_lintegral_ofReal (hg'_int.sub (hf_int (n + N₀) (by omega)))
        ((ae_restrict_iff' hS).mpr (Eventually.of_forall (hf_nn (n + N₀) (by omega))))).symm
    rw [hlim_eq] at hint_le
    simp_rw [hFn_eq] at hint_le
    have hlt : ENNReal.ofReal ((∫ t in S, (g' t - f_lim t)) - ε) <
        liminf (fun n : ℕ => ENNReal.ofReal (∫ t in S, (g' t - f (n + N₀) t))) atTop :=
      lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff (lt_trans hε hsmall)).mpr (by linarith)) hint_le
    have hev_n : ∀ᶠ n : ℕ in atTop,
        ENNReal.ofReal ((∫ t in S, (g' t - f_lim t)) - ε) <
          ENNReal.ofReal (∫ t in S, (g' t - f (n + N₀) t)) :=
      Filter.eventually_lt_of_lt_liminf hlt (by isBoundedDefault)
    obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp hev_n
    rw [Filter.eventually_atTop]
    refine ⟨M₀ + N₀, fun N hN => ?_⟩
    have hN_ge : N₀ ≤ N := by omega
    have hspec := hM₀ (N - N₀) (by omega)
    rw [Nat.sub_add_cancel hN_ge] at hspec
    have hnn_N : 0 ≤ ∫ t in S, (g' t - f N t) := setIntegral_nonneg hS (hf_nn N hN_ge)
    have hreal := (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt (by linarith)
      ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by linarith)).mp hspec))).mp hspec
    rw [hsub_lim, hsub_N N hN_ge] at hreal
    linarith

/-- For `s > 0`, `optRieszEnergy M.carrier s N ≤ rieszEnergy s X.1` for every `X : Config M.carrier N`. -/
lemma optRieszEnergy_le_of_config {m N : ℕ} (M : Set (Euc m)) {s : ℝ} (hs : 0 < s)
    (X : Config M N) :
    optRieszEnergy M s N ≤ rieszEnergy s X.1 := by
  dsimp only [optRieszEnergy]
  simp only [hs, ↓reduceIte]
  refine csInf_le ⟨0, ?_⟩ ⟨X, rfl⟩
  rintro E ⟨Y, rfl⟩
  dsimp only [rieszEnergy]
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
  split_ifs
  · exact le_rfl
  · exact Real.rpow_nonneg (norm_nonneg _) _

/-- Mellin integral representation of `Λ.epsteinZeta s` for `s > d` (`d ≥ 2`). -/
lemma epsteinZeta_eq_mellin_hypersingular {d : ℕ} (Λ : UnitLattice d) (hd : 2 ≤ d)
    {s : ℝ} (hs : (d : ℝ) < s) :
    IntegrableOn (fun t : ℝ => t ^ (s / 2 - 1) * (Λ.thetaSeries t - 1)) (Set.Ioi 0) volume ∧
    Λ.epsteinZeta s =
      mellinK (s / 2) * ∫ t in Set.Ioi (0 : ℝ), t ^ (s / 2 - 1) * (Λ.thetaSeries t - 1) := by
  let p : ℝ := (d : ℝ) / 2
  let q : ℝ := s / 2
  have hp_pos : 0 < p := by
    have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    dsimp only [p]; linarith
  have hqp : p < q := by dsimp only [p, q]; linarith
  have hq_pos : 0 < q := lt_trans hp_pos hqp
  have hs_ne0 : s ≠ 0 := by linarith
  have hinv := unitLattice_theta_inv_integral Λ q
  have h1i_int := unitLattice_theta_rpow_integrableOn Λ (q - 1)
  have h01_p := integral_Ioc_zero_one_rpow (by linarith : -1 < q - p - 1)
  have h01_1 := integral_Ioc_zero_one_rpow (by linarith : -1 < q - 1)
  have h01_eq : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      t ^ (q - 1) * (Λ.thetaSeries t - 1) =
        t ^ (q - 1) * (t ^ (-(d : ℝ) / 2) * (Λ.dual.thetaSeries t⁻¹ - 1)) +
        t ^ (q - p - 1) - t ^ (q - 1) := by
    intro t ht
    rw [unitLattice_theta_poisson Λ ht.1]
    have hpow : t ^ (q - 1) * t ^ (-(d : ℝ) / 2) = t ^ (q - p - 1) := by
      rw [← Real.rpow_add ht.1]; congr 1; dsimp only [p]; ring
    linarith [hpow]
  have h01_int : IntegrableOn (fun t : ℝ => t ^ (q - 1) * (Λ.thetaSeries t - 1)) (Set.Ioc 0 1) volume :=
    ((hinv.1.add h01_p.1).sub h01_1.1).congr_fun (fun t ht => (h01_eq t ht).symm) measurableSet_Ioc
  have h1i_int' : IntegrableOn (fun t : ℝ => t ^ (q - 1) * (Λ.thetaSeries t - 1)) (Set.Ioi 1) volume :=
    h1i_int.congr_fun (fun t _ => mul_comm _ _) measurableSet_Ioi
  have hall_int : IntegrableOn (fun t : ℝ => t ^ (q - 1) * (Λ.thetaSeries t - 1)) (Set.Ioi 0) volume := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1)]
    exact h01_int.union h1i_int'
  refine ⟨hall_int, ?_⟩
  have hadd01 : IntegrableOn
      (fun t : ℝ => t ^ (q - 1) * (t ^ (-(d : ℝ) / 2) * (Λ.dual.thetaSeries t⁻¹ - 1)) + t ^ (q - p - 1))
      (Set.Ioc 0 1) volume := hinv.1.add h01_p.1
  have hall_eq :
      (∫ t in Set.Ioi (0 : ℝ), t ^ (q - 1) * (Λ.thetaSeries t - 1)) =
        -(1 / q) + 1 / (q - p) +
          ∫ t in Set.Ioi (1 : ℝ),
            ((Λ.thetaSeries t - 1) * t ^ (q - 1) +
             (Λ.dual.thetaSeries t - 1) * t ^ (p - q - 1)) := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1),
      setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi h01_int h1i_int',
      setIntegral_congr_fun measurableSet_Ioc h01_eq,
      integral_sub hadd01 h01_1.1, integral_add hinv.1 h01_p.1,
      hinv.2, h01_p.2, h01_1.2,
      integral_add h1i_int (unitLattice_theta_rpow_integrableOn Λ.dual (p - q - 1))]
    have hcomm : (∫ t in Set.Ioi (1 : ℝ), t ^ (q - 1) * (Λ.thetaSeries t - 1)) =
        ∫ t in Set.Ioi (1 : ℝ), (Λ.thetaSeries t - 1) * t ^ (q - 1) :=
      setIntegral_congr_fun measurableSet_Ioi fun _ _ => mul_comm _ _
    rw [hcomm, show q - p - 1 + 1 = q - p by ring, show q - 1 + 1 = q by ring]
    ring
  dsimp only [UnitLattice.epsteinZeta]
  simp only [hs_ne0, ↓reduceIte]
  rw [hall_eq]

/-- Helper: `Λ.thetaSeries` is antitone on `Set.Ioi 0`. -/
lemma unitLattice_theta_antitoneOn {d : ℕ} (Λ : UnitLattice d) {t₁ t₂ : ℝ}
    (ht₁ : 0 < t₁) (hle : t₁ ≤ t₂) :
    Λ.thetaSeries t₂ ≤ Λ.thetaSeries t₁ := by
  have ht₂ : 0 < t₂ := lt_of_lt_of_le ht₁ hle
  refine Summable.tsum_le_tsum (fun n => ?_)
    (unitLattice_theta_summable Λ ht₂) (unitLattice_theta_summable Λ ht₁)
  apply Real.exp_le_exp.mpr
  have hnn : 0 ≤ Real.pi * ‖Λ.point n‖ ^ 2 := by positivity
  nlinarith

/-- Helper: integrability of `t ↦ t^α * exp(-a * t)` on `Set.Ioi 1` for `a > 0`. -/
lemma integrableOn_Ioi_one_rpow_mul_exp_neg (α : ℝ) {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t : ℝ => t ^ α * Real.exp (-a * t)) (Set.Ioi 1) volume := by
  -- Compare with `C * t^(-2)` using `exp_neg_le_const_mul_rpow_neg`
  obtain ⟨C, hC_pos, hbound⟩ := exp_neg_le_const_mul_rpow_neg a (α + 2) ha
  have hbase : IntegrableOn (fun t : ℝ => C * t ^ (-2 : ℝ)) (Set.Ioi 1) volume :=
    (integral_Ioi_one_rpow (by norm_num : (-2 : ℝ) < -1)).1.const_mul C
  have hcont : ContinuousOn (fun t : ℝ => t ^ α * Real.exp (-a * t)) (Set.Ioi 1) := by
    refine ContinuousOn.mul (ContinuousOn.rpow_const continuousOn_id fun t ht => Or.inl (by linarith [ht.out]))
      (by fun_prop : Continuous fun t : ℝ => Real.exp (-a * t)).continuousOn
  refine hbase.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : 0 < t := lt_trans zero_lt_one ht
  rw [Real.norm_of_nonneg (by positivity)]
  calc t ^ α * Real.exp (-a * t)
      ≤ t ^ α * (C * t ^ (-(α + 2))) := by gcongr; exact hbound t ht.out.le
    _ = C * (t ^ α * t ^ (-(α + 2))) := by ring
    _ = C * t ^ (-2 : ℝ) := by
        rw [← Real.rpow_add ht0]; congr 2; ring

/-- Helper: integrability of `t ↦ t^α * (Θ_Λ(t * c) - 1)` on `Set.Ioi 1` whenever `c ≥ 1/2`. -/
private lemma unitLattice_theta_scaled_rpow_integrableOn {d : ℕ} (Λ : UnitLattice d) (α : ℝ)
    {c : ℝ} (hc : 1 / 2 ≤ c) :
    IntegrableOn (fun t : ℝ => t ^ α * (Λ.thetaSeries (t * c) - 1)) (Set.Ioi 1) volume := by
  have hc_pos : 0 < c := by linarith
  obtain ⟨C, a, _hC_pos, ha_pos, hdecay⟩ := unitLattice_theta_sub_one_exp_decay Λ
  let C' : ℝ := max C (Λ.thetaSeries (1 / 2) * Real.exp a)
  have hbase := (integrableOn_Ioi_one_rpow_mul_exp_neg α (by positivity : 0 < a * c)).const_mul C'
  have hcont : ContinuousOn (fun t : ℝ => t ^ α * (Λ.thetaSeries (t * c) - 1)) (Set.Ioi 1) := by
    have hc1 : ContinuousOn (fun t : ℝ => t ^ α) (Set.Ioi 1) :=
      ContinuousOn.rpow_const continuousOn_id fun t ht => Or.inl (lt_trans zero_lt_one ht).ne'
    have hc2 : ContinuousOn (fun t : ℝ => Λ.thetaSeries (t * c)) (Set.Ioi 1) :=
      (unitLattice_theta_continuousOn Λ).comp (continuous_id.mul continuous_const).continuousOn
        fun t ht => by change 0 < t * c; exact mul_pos (lt_trans zero_lt_one ht) hc_pos
    exact hc1.mul (hc2.sub continuousOn_const)
  refine hbase.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : 0 < t := lt_trans zero_lt_one ht
  have hnn := unitLattice_theta_sub_one_nonneg Λ (mul_pos ht0 hc_pos)
  rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg ht0.le _) hnn)]
  have hsub_le : Λ.thetaSeries (t * c) - 1 ≤ C' * Real.exp (-(a * c) * t) := by
    by_cases htc1 : 1 ≤ t * c
    · have hd' := hdecay (t * c) htc1
      rw [show -a * (t * c) = -(a * c) * t by ring] at hd'
      exact le_trans hd' (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
    · push Not at htc1
      have htc_ge : (1 / 2 : ℝ) ≤ t * c := by nlinarith [ht.out]
      have hth_le : Λ.thetaSeries (t * c) - 1 ≤ Λ.thetaSeries (1 / 2) := by
        have := unitLattice_theta_antitoneOn Λ (t₁ := 1 / 2) (t₂ := t * c) (by norm_num) htc_ge
        linarith
      have hexp_ge : 1 ≤ Real.exp a * Real.exp (-(a * c) * t) := by
        rw [← Real.exp_add]; exact Real.one_le_exp (by nlinarith)
      have hth_nn : 0 ≤ Λ.thetaSeries (1 / 2) := tsum_nonneg fun _ => (Real.exp_pos _).le
      calc Λ.thetaSeries (t * c) - 1 ≤ Λ.thetaSeries (1 / 2) * 1 := by linarith
        _ ≤ Λ.thetaSeries (1 / 2) * (Real.exp a * Real.exp (-(a * c) * t)) :=
            mul_le_mul_of_nonneg_left hexp_ge hth_nn
        _ = (Λ.thetaSeries (1 / 2) * Real.exp a) * Real.exp (-(a * c) * t) := by ring
        _ ≤ C' * Real.exp (-(a * c) * t) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
  calc t ^ α * (Λ.thetaSeries (t * c) - 1)
      ≤ t ^ α * (C' * Real.exp (-(a * c) * t)) :=
        mul_le_mul_of_nonneg_left hsub_le (Real.rpow_nonneg ht0.le _)
    _ = C' * (t ^ α * Real.exp (-(a * c) * t)) := by ring

/-- Helper: Steps 1 and 2 of the critical `s = d` upper bound (choosing `δ ∈ (0, 1/2)` and
`ε ∈ (0, 1/4)` so the truncated and rescaled lattice theta integrals approximate `j_Λ`). -/
private lemma critical_cutoff_and_eps {d : ℕ} (Λ : UnitLattice d) (hd : 2 ≤ d)
    {C₃ η' : ℝ} (hC₃_pos : 0 < C₃) (hη'_pos : 0 < η') :
    let p : ℝ := (d : ℝ) / 2
    ∃ (δ ε : ℝ), 0 < δ ∧ δ < 1 / 2 ∧ 0 < ε ∧ ε < 1 / 4 ∧
      C₃ * δ ≤ η' ∧
      (∫ t in Set.Ioc δ 1, t ^ (p - 1) * (Λ.thetaSeries (t * (1 + ε) ^ (-2 : ℝ)) - 1 - t ^ (-p))) ≤
        (∫ t in Set.Ioc (0 : ℝ) 1, t ^ (p - 1) * (Λ.thetaSeries t - 1 - t ^ (-p))) + 3 * η' / 2 ∧
      (∫ t in Set.Ioi (1 : ℝ), t ^ (p - 1) * (Λ.thetaSeries (t * (1 + ε) ^ (-2 : ℝ)) - 1)) ≤
        (∫ t in Set.Ioi (1 : ℝ), t ^ (p - 1) * (Λ.thetaSeries t - 1)) + η' / 2 := by
  intro p
  have hp_ge1 : 1 ≤ p := by
    have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    dsimp only [p]; linarith
  have hlat_int := lattice_mellin_integrands_integrableOn Λ hd
  have hlat_crit01 : IntegrableOn (fun t : ℝ => t ^ (p - 1) * (Λ.thetaSeries t - 1 - t ^ (-p))) (Set.Ioc 0 1) volume := by
    refine (hlat_int.2.2.2.2.mono_set Set.Ioc_subset_Ioi_self).congr_fun ?_ measurableSet_Ioc
    intro t ht; simp only [ht.2, ↓reduceIte, p, neg_div]
  -- Step 1: Choose `δ ∈ (0, 1/2)`
  have hδ_exists : ∃ δ : ℝ, 0 < δ ∧ δ < 1 / 2 ∧ C₃ * δ ≤ η' ∧
      (∫ t in Set.Ioc δ 1, t ^ (p - 1) * (Λ.thetaSeries t - 1 - t ^ (-p))) ≤
        (∫ t in Set.Ioc (0 : ℝ) 1, t ^ (p - 1) * (Λ.thetaSeries t - 1 - t ^ (-p))) + η' := by
    let g0 : ℝ → ℝ := fun t => t ^ (p - 1) * (Λ.thetaSeries t - 1 - t ^ (-p))
    let F : ℕ → ℝ → ℝ := fun n => Set.indicator (Set.Ioi (1 / ((n : ℝ) + 3))) g0
    have hF_tend : Tendsto (fun n : ℕ => ∫ t in Set.Ioc (0 : ℝ) 1, F n t) atTop
        (nhds (∫ t in Set.Ioc (0 : ℝ) 1, g0 t)) := by
      refine tendsto_integral_of_dominated_convergence (fun t => ‖g0 t‖) ?_ hlat_crit01.norm ?_ ?_
      · intro n; exact hlat_crit01.aestronglyMeasurable.indicator measurableSet_Ioi
      · intro n
        exact Eventually.of_forall fun t => by
          dsimp only [F]
          by_cases h : t ∈ Set.Ioi (1 / ((n : ℝ) + 3))
          · rw [Set.indicator_of_mem h]
          · rw [Set.indicator_of_notMem h, norm_zero]; exact norm_nonneg _
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        refine tendsto_const_nhds.congr' ?_
        have hev : ∀ᶠ n : ℕ in atTop, 1 / ((n : ℝ) + 3) < t := by
          obtain ⟨M, hM⟩ := exists_nat_gt (1 / t)
          filter_upwards [Filter.eventually_ge_atTop M] with n hn
          rw [div_lt_iff₀ (by positivity)]
          have h1 : 1 / t < (n : ℝ) + 3 := lt_of_lt_of_le hM (by exact_mod_cast (by omega : M ≤ n + 3))
          rw [div_lt_iff₀ ht.1] at h1; linarith
        filter_upwards [hev] with n hn
        exact (Set.indicator_of_mem (Set.mem_Ioi.mpr hn) g0).symm
    have hF_eq : ∀ n : ℕ, (∫ t in Set.Ioc (0 : ℝ) 1, F n t) =
        ∫ t in Set.Ioc (1 / ((n : ℝ) + 3)) 1, g0 t := by
      intro n; dsimp only [F]
      rw [setIntegral_indicator measurableSet_Ioi]
      congr 2; ext t; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ioi]
      constructor
      · rintro ⟨⟨_, h2⟩, h3⟩; exact ⟨h3, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨lt_trans (by positivity) h1, h2⟩, h1⟩
    have hF_tend' : Tendsto (fun n : ℕ => ∫ t in Set.Ioc (1 / ((n : ℝ) + 3)) 1, g0 t) atTop
        (nhds (∫ t in Set.Ioc (0 : ℝ) 1, g0 t)) := hF_tend.congr hF_eq
    obtain ⟨N_d, hN_d⟩ := Metric.tendsto_atTop.mp hF_tend' η' hη'_pos
    let n : ℕ := max N_d (Nat.ceil (C₃ / η') + 1)
    let δ : ℝ := 1 / ((n : ℝ) + 3)
    have hδ0 : 0 < δ := by positivity
    have hδ2 : δ < 1 / 2 := by
      dsimp only [δ]; rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
    have hC3δ : C₃ * δ ≤ η' := by
      have hn_ge : C₃ / η' ≤ (n : ℝ) + 3 := by
        have h1 : Nat.ceil (C₃ / η') ≤ n := le_trans (by omega) (le_max_right _ _)
        exact le_trans (Nat.le_ceil _) (by exact_mod_cast (by omega : Nat.ceil (C₃ / η') ≤ n + 3))
      dsimp only [δ]; rw [mul_one_div, div_le_iff₀ (by positivity)]
      rw [div_le_iff₀ hη'_pos] at hn_ge; linarith
    have hspec := hN_d n (le_max_left _ _)
    rw [Real.dist_eq] at hspec
    exact ⟨δ, hδ0, hδ2, hC3δ, by linarith [(abs_lt.mp hspec).2]⟩
  obtain ⟨δ, hδ0, hδ2, hC3δ, hδ_int⟩ := hδ_exists
  -- Step 2: Choose `ε ∈ (0, 1/4)` by DCT on `Set.Ioc δ 1` and `Set.Ioi 1`
  let ε_seq : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 8)
  have hε_pos : ∀ k : ℕ, 0 < ε_seq k := fun k => by positivity
  have hε_lt4 : ∀ k : ℕ, ε_seq k < 1 / 4 := fun k => by
    dsimp only [ε_seq]; rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hε_half : ∀ k : ℕ, (1 / 2 : ℝ) ≤ (1 + ε_seq k) ^ (-2 : ℝ) := fun k => by
    have h1 : (1 + ε_seq k) ^ (-2 : ℝ) = ((1 + ε_seq k) ^ 2)⁻¹ := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by linarith [hε_pos k]), Real.rpow_natCast]
    rw [h1, one_div, inv_le_inv₀ (by norm_num) (by positivity)]
    have := hε_lt4 k; nlinarith [hε_pos k]
  have hε_tend0 : Tendsto ε_seq atTop (nhds 0) := by
    simpa using tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds : Tendsto (fun k : ℕ => (k : ℝ) + 8) atTop atTop)
  have hceps_tend1 : Tendsto (fun k : ℕ => (1 + ε_seq k) ^ (-2 : ℝ)) atTop (nhds 1) := by
    have h1 : Tendsto (fun k : ℕ => 1 + ε_seq k) atTop (nhds 1) := by
      simpa using tendsto_const_nhds.add hε_tend0
    simpa using h1.rpow_const (p := (-2 : ℝ)) (Or.inl (by norm_num : (1 : ℝ) ≠ 0))
  let B_δ : ℝ := Λ.thetaSeries (δ / 2) + 1 + δ ^ (-p)
  have htend_δ1 : Tendsto (fun k : ℕ =>
      ∫ t in Set.Ioc δ 1, t ^ (p - 1) * (Λ.thetaSeries (t * (1 + ε_seq k) ^ (-2 : ℝ)) - 1 - t ^ (-p)))
      atTop (nhds (∫ t in Set.Ioc δ 1, t ^ (p - 1) * (Λ.thetaSeries t - 1 - t ^ (-p)))) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => B_δ) ?_
      (integrableOn_const (hs := by simp)) ?_ ?_
    · intro k
      have hcont : ContinuousOn (fun t : ℝ => t ^ (p - 1) * (Λ.thetaSeries (t * (1 + ε_seq k) ^ (-2 : ℝ)) - 1 - t ^ (-p))) (Set.Ioc δ 1) := by
        have hc1 : ContinuousOn (fun t : ℝ => t ^ (p - 1)) (Set.Ioc δ 1) :=
          ContinuousOn.rpow_const continuousOn_id fun t ht => Or.inl (lt_trans hδ0 ht.1).ne'
        have hc2 : ContinuousOn (fun t : ℝ => Λ.thetaSeries (t * (1 + ε_seq k) ^ (-2 : ℝ))) (Set.Ioc δ 1) :=
          (unitLattice_theta_continuousOn Λ).comp (continuous_id.mul continuous_const).continuousOn
            fun t ht => by
              change 0 < t * (1 + ε_seq k) ^ (-2 : ℝ)
              exact mul_pos (lt_trans hδ0 ht.1) (Real.rpow_pos_of_pos (by linarith [hε_pos k]) _)
        have hc3 : ContinuousOn (fun t : ℝ => t ^ (-p)) (Set.Ioc δ 1) :=
          ContinuousOn.rpow_const continuousOn_id fun t ht => Or.inl (lt_trans hδ0 ht.1).ne'
        exact hc1.mul ((hc2.sub continuousOn_const).sub hc3)
      exact hcont.aestronglyMeasurable measurableSet_Ioc
    · intro k
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have ht0 : 0 < t := lt_trans hδ0 ht.1
      have htp1 : t ^ (p - 1) ≤ 1 := Real.rpow_le_one ht0.le ht.2 (by linarith)
      have hth_nn : 0 ≤ Λ.thetaSeries (t * (1 + ε_seq k) ^ (-2 : ℝ)) :=
        tsum_nonneg fun _ => (Real.exp_pos _).le
      have hth_le : Λ.thetaSeries (t * (1 + ε_seq k) ^ (-2 : ℝ)) ≤ Λ.thetaSeries (δ / 2) :=
        unitLattice_theta_antitoneOn Λ (by positivity) (by nlinarith [ht.1, hε_half k])
      have htp_le : t ^ (-p) ≤ δ ^ (-p) := Real.rpow_le_rpow_of_nonpos hδ0 ht.1.le (by linarith)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht0 _)]
      have habs : |Λ.thetaSeries (t * (1 + ε_seq k) ^ (-2 : ℝ)) - 1 - t ^ (-p)| ≤ B_δ := by
        dsimp only [B_δ]; rw [abs_le]
        constructor <;> linarith [Real.rpow_pos_of_pos ht0 (-p)]
      calc t ^ (p - 1) * |Λ.thetaSeries (t * (1 + ε_seq k) ^ (-2 : ℝ)) - 1 - t ^ (-p)|
          ≤ 1 * B_δ := mul_le_mul htp1 habs (abs_nonneg _) zero_le_one
        _ = B_δ := one_mul _
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have ht0 : 0 < t := lt_trans hδ0 ht.1
      have hcont_at : ContinuousAt Λ.thetaSeries t :=
        (unitLattice_theta_continuousOn Λ).continuousAt (isOpen_Ioi.mem_nhds ht0)
      have ht_mul : Tendsto (fun k : ℕ => t * (1 + ε_seq k) ^ (-2 : ℝ)) atTop (nhds t) := by
        simpa using hceps_tend1.const_mul t
      exact (((hcont_at.tendsto.comp ht_mul).sub tendsto_const_nhds).sub tendsto_const_nhds).const_mul _
  have hdom_1i : IntegrableOn (fun t : ℝ => t ^ (p - 1) * (Λ.thetaSeries (t * (1 / 2)) - 1)) (Set.Ioi 1) volume :=
    unitLattice_theta_scaled_rpow_integrableOn Λ (p - 1) le_rfl
  have htend_1i : Tendsto (fun k : ℕ =>
      ∫ t in Set.Ioi (1 : ℝ), t ^ (p - 1) * (Λ.thetaSeries (t * (1 + ε_seq k) ^ (-2 : ℝ)) - 1))
      atTop (nhds (∫ t in Set.Ioi (1 : ℝ), t ^ (p - 1) * (Λ.thetaSeries t - 1))) := by
    refine tendsto_integral_of_dominated_convergence
      (fun t => t ^ (p - 1) * (Λ.thetaSeries (t * (1 / 2)) - 1)) ?_ hdom_1i ?_ ?_
    · intro k
      have hcont : ContinuousOn (fun t : ℝ => t ^ (p - 1) * (Λ.thetaSeries (t * (1 + ε_seq k) ^ (-2 : ℝ)) - 1)) (Set.Ioi 1) := by
        have hc1 : ContinuousOn (fun t : ℝ => t ^ (p - 1)) (Set.Ioi 1) :=
          ContinuousOn.rpow_const continuousOn_id fun t ht => Or.inl (lt_trans zero_lt_one ht).ne'
        have hc2 : ContinuousOn (fun t : ℝ => Λ.thetaSeries (t * (1 + ε_seq k) ^ (-2 : ℝ))) (Set.Ioi 1) :=
          (unitLattice_theta_continuousOn Λ).comp (continuous_id.mul continuous_const).continuousOn
            fun t ht => by
              change 0 < t * (1 + ε_seq k) ^ (-2 : ℝ)
              exact mul_pos (lt_trans zero_lt_one ht) (Real.rpow_pos_of_pos (by linarith [hε_pos k]) _)
        exact hc1.mul (hc2.sub continuousOn_const)
      exact hcont.aestronglyMeasurable measurableSet_Ioi
    · intro k
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : 0 < t := lt_trans zero_lt_one ht
      have htc_pos : 0 < t * (1 + ε_seq k) ^ (-2 : ℝ) :=
        mul_pos ht0 (Real.rpow_pos_of_pos (by linarith [hε_pos k]) _)
      have hnn := unitLattice_theta_sub_one_nonneg Λ htc_pos
      rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg ht0.le _) hnn)]
      have hmono : Λ.thetaSeries (t * (1 + ε_seq k) ^ (-2 : ℝ)) ≤ Λ.thetaSeries (t * (1 / 2)) :=
        unitLattice_theta_antitoneOn Λ (by positivity) (by nlinarith [hε_half k])
      exact mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg ht0.le _)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : 0 < t := lt_trans zero_lt_one ht
      have hcont_at : ContinuousAt Λ.thetaSeries t :=
        (unitLattice_theta_continuousOn Λ).continuousAt (isOpen_Ioi.mem_nhds ht0)
      have ht_mul : Tendsto (fun k : ℕ => t * (1 + ε_seq k) ^ (-2 : ℝ)) atTop (nhds t) := by
        simpa using hceps_tend1.const_mul t
      exact ((hcont_at.tendsto.comp ht_mul).sub tendsto_const_nhds).const_mul _
  obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.mp htend_δ1 (η' / 2) (by linarith)
  obtain ⟨K₂, hK₂⟩ := Metric.tendsto_atTop.mp htend_1i (η' / 2) (by linarith)
  let k : ℕ := max K₁ K₂
  have h1 := hK₁ k (le_max_left _ _)
  have h2 := hK₂ k (le_max_right _ _)
  rw [Real.dist_eq] at h1 h2
  exact ⟨δ, ε_seq k, hδ0, hδ2, hε_pos k, hε_lt4 k, hC3δ,
    by linarith [(abs_lt.mp h1).2, hδ_int], by linarith [(abs_lt.mp h2).2]⟩

/-! ### Section 2: Sharp Hypersingular (`s > d`) and Critical (`s = d`) Asymptotics (Proposition 4.3) -/

/-- Proposition 4.3 (Hypersingular case `s > d`, eq. 1.12):
`E_s(M; N) / (A^(-s/d) N^(1 + s/d)) → Z_{Λ_d}(s)` as `N → ∞`. -/
lemma hypersingular_asymptotic {d m : ℕ} (Λ : UnitLattice d) (M : HomogeneousManifold d m)
    (hmag : IsMagicLattice d Λ) (huo : GaussianUniversalOptimality Λ)
    {s : ℝ} (hs : (d : ℝ) < s) :
    Tendsto
      (fun N : ℕ =>
        optRieszEnergy M.carrier s N /
          (M.vol ^ (-s / (d : ℝ)) * (N : ℝ) ^ (1 + s / (d : ℝ))))
      atTop
      (nhds (Λ.epsteinZeta s)) := by
  have hd : 2 ≤ d := two_le_of_isMagicLattice hmag
  have hd_pos : 0 < d := by omega
  have hs_pos : 0 < s := by
    have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  let p : ℝ := (d : ℝ) / 2
  let q : ℝ := s / 2
  have hqp : p < q := by dsimp only [p, q]; linarith
  have hq_pos : 0 < q := by dsimp only [q]; linarith
  have hK_pos : 0 < mellinK q := div_pos (Real.rpow_pos_of_pos Real.pi_pos _) (Real.Gamma_pos_of_pos hq_pos)
  obtain ⟨hZ_int, hZ_eq⟩ := epsteinZeta_eq_mellin_hypersingular Λ hd hs
  obtain ⟨C₀, hC₀_pos, _, hB_bound⟩ := (t01_charts_row_integral_and_bochner.2.2.1 d m M hd).2.1
  obtain ⟨c₀, C₃, hc₀_pos, hC₃_pos, hpatch⟩ := patch_recovery_exists M Λ hd
  have hlow := (t03_universal_gaussian_lower_bound_and_shell_saturation d m Λ M hmag huo).2.2.2.2.2.1 s hs
  rw [Metric.tendsto_atTop]
  intro η hη
  -- Choose `ε ∈ (0, 1/4)` so that `(1 + ε)^s * Z_Λ(s) ≤ Z_Λ(s) + η / 3`
  have htend_eps : Tendsto (fun ε : ℝ => (1 + ε) ^ s * Λ.epsteinZeta s) (nhds 0) (nhds (Λ.epsteinZeta s)) := by
    have h1 : Tendsto (fun ε : ℝ => (1 + ε) ^ s) (nhds 0) (nhds ((1 + (0 : ℝ)) ^ s)) :=
      ((continuousAt_const.add continuousAt_id).rpow continuousAt_const (by norm_num))
    simpa using h1.mul_const (Λ.epsteinZeta s)
  have hε_exists : ∃ ε : ℝ, 0 < ε ∧ ε < 1 / 4 ∧ (1 + ε) ^ s * Λ.epsteinZeta s ≤ Λ.epsteinZeta s + η / 3 := by
    obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.tendsto_nhds_nhds.mp htend_eps (η / 3) (by linarith)
    let ε : ℝ := min (1 / 8) (δ₀ / 2)
    have hε0 : 0 < ε := lt_min (by norm_num) (by linarith)
    have hε4 : ε < 1 / 4 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have hdist : dist ε 0 < δ₀ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hε0]
      exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
    have hspec := hδ₀ hdist
    rw [Real.dist_eq] at hspec
    exact ⟨ε, hε0, hε4, by linarith [(abs_lt.mp hspec).2]⟩
  obtain ⟨ε, hε0, hε4, hε_Z⟩ := hε_exists
  obtain ⟨C₄, N₀, hC₄_pos, hN₀_ge2, X, hD_small, hH_large, hH_limsup⟩ := hpatch ε hε0 hε4
  -- Threshold `N₁ ≥ N₀` so that `microScale M.vol d N ≥ 1`
  let N₁ : ℕ := max N₀ (Nat.ceil M.vol + 1)
  have hR_ge1 : ∀ N : ℕ, N₁ ≤ N → 1 ≤ microScale M.vol d N := by
    intro N hN
    have hN_ge : M.vol ≤ (N : ℝ) :=
      le_trans (Nat.le_ceil M.vol) (by exact_mod_cast (by omega : Nat.ceil M.vol ≤ N))
    have h1 : (1 : ℝ) ≤ (N : ℝ) / M.vol := (one_le_div M.vol_pos).mpr hN_ge
    exact Real.one_le_rpow h1 (by positivity)
  -- Apply Reverse Fatou on `Set.Ioi 0` to `f N t = t^(q - 1) * (H_N(t) - 1)`
  let f : ℕ → ℝ → ℝ := fun N t => t ^ (q - 1) * (gaussH M.vol d (X N).1 t - 1)
  let c_eps : ℝ := (1 + ε) ^ (-2 : ℝ)
  have hceps_pos : 0 < c_eps := by positivity
  let f_lim : ℝ → ℝ := fun t => t ^ (q - 1) * (Λ.thetaSeries (t * c_eps) - 1)
  let g : ℝ → ℝ := fun t =>
    if t ≤ 1 then (C₀ + C₃ + C₄) * t ^ (q - p - 1)
    else C₃ * (t ^ (q - 1) * Real.exp (-(Real.pi * c₀ ^ 2 / 2) * t))
  have hflim_int_and_eq : IntegrableOn f_lim (Set.Ioi 0) volume ∧
      (∫ t in Set.Ioi (0 : ℝ), f_lim t) = (1 + ε) ^ s * (∫ u in Set.Ioi (0 : ℝ), u ^ (q - 1) * (Λ.thetaSeries u - 1)) := by
    have hcomp := integrableOn_Ioi_comp_mul_left hceps_pos hZ_int
    have hscale : ∀ t ∈ Set.Ioi (0 : ℝ),
        f_lim t = (1 + ε) ^ (2 * (q - 1)) * ((c_eps * t) ^ (q - 1) * (Λ.thetaSeries (c_eps * t) - 1)) := by
      intro t ht
      have h1 : (1 + ε) ^ (2 * (q - 1)) * (c_eps * t) ^ (q - 1) = t ^ (q - 1) := by
        rw [Real.mul_rpow hceps_pos.le ht.out.le, ← mul_assoc]
        have hc : (1 + ε) ^ (2 * (q - 1)) * c_eps ^ (q - 1) = 1 := by
          dsimp only [c_eps]
          rw [← Real.rpow_mul (by linarith), ← Real.rpow_add (by linarith)]
          have : 2 * (q - 1) + (-2) * (q - 1) = 0 := by ring
          rw [this, Real.rpow_zero]
        rw [hc, one_mul]
      dsimp only [f_lim]
      rw [mul_comm t c_eps, ← mul_assoc, h1]
    have hint : IntegrableOn f_lim (Set.Ioi 0) volume :=
      IntegrableOn.congr_fun (hcomp.1.const_mul ((1 + ε) ^ (2 * (q - 1))))
        (fun t ht => (hscale t ht).symm) measurableSet_Ioi
    refine ⟨hint, ?_⟩
    rw [setIntegral_congr_fun measurableSet_Ioi hscale, integral_const_mul, hcomp.2]
    have hpow : (1 + ε) ^ (2 * (q - 1)) * c_eps⁻¹ = (1 + ε) ^ s := by
      dsimp only [c_eps]
      rw [← Real.rpow_neg (by linarith), ← Real.rpow_add (by linarith)]
      congr 1; dsimp only [q]; ring
    rw [← mul_assoc, hpow]
  have hg_int : IntegrableOn g (Set.Ioi 0) volume := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1)]
    refine IntegrableOn.union ?_ ?_
    · have h1 : IntegrableOn (fun t : ℝ => (C₀ + C₃ + C₄) * t ^ (q - p - 1)) (Set.Ioc 0 1) volume :=
        (integral_Ioc_zero_one_rpow (by linarith : -1 < q - p - 1)).1.const_mul _
      exact h1.congr_fun (fun t ht => by dsimp only [g]; simp only [ht.2, ↓reduceIte]) measurableSet_Ioc
    · have h2 : IntegrableOn (fun t : ℝ => C₃ * (t ^ (q - 1) * Real.exp (-(Real.pi * c₀ ^ 2 / 2) * t))) (Set.Ioi 1) volume :=
        (integrableOn_Ioi_one_rpow_mul_exp_neg (q - 1) (by positivity)).const_mul C₃
      exact h2.congr_fun (fun t ht => by dsimp only [g]; simp only [not_le.mpr ht, ↓reduceIte]) measurableSet_Ioi
  have hupper : ∀ N : ℕ, N₁ ≤ N → ∀ t ∈ Set.Ioi (0 : ℝ), f N t ≤ g t := by
    intro N hN t ht
    have hN₀ : N₀ ≤ N := le_trans (le_max_left _ _) hN
    have hR1 : 1 ≤ microScale M.vol d N := hR_ge1 N hN
    dsimp only [f, g]
    by_cases ht1 : t ≤ 1
    · simp only [ht1, ↓reduceIte]
      have hB := le_trans (hB_bound N (by omega) t ht) (mul_le_mul_of_nonneg_left (min_le_right _ _) hC₀_pos.le)
      have hD := hD_small N hN₀ t ht ht1
      have hD1 : C₃ * t ^ (1 - p) ≤ C₃ * t ^ (-p) := by
        have htp : t ^ (1 - p) = t * t ^ (-p) := by
          calc t ^ (1 - p) = t ^ (1 + -p) := by rw [sub_eq_add_neg]
            _ = t ^ (1 : ℝ) * t ^ (-p) := Real.rpow_add ht 1 (-p)
            _ = t * t ^ (-p) := by rw [Real.rpow_one]
        rw [htp]
        have hnn : 0 ≤ t ^ (-p) := Real.rpow_nonneg ht.out.le _
        have : t * t ^ (-p) ≤ 1 * t ^ (-p) := mul_le_mul_of_nonneg_right ht1 hnn
        nlinarith
      have hD2 : (C₄ / microScale M.vol d N) * min (N : ℝ) (t ^ (-(d : ℝ) / 2)) ≤ C₄ * t ^ (-p) := by
        have h1 : C₄ / microScale M.vol d N ≤ C₄ := div_le_self hC₄_pos.le hR1
        have h2 : min (N : ℝ) (t ^ (-(d : ℝ) / 2)) ≤ t ^ (-p) := by
          have : -(d : ℝ) / 2 = -p := by dsimp only [p]; ring
          rw [this]; exact min_le_right _ _
        have hmin_nn : 0 ≤ min (N : ℝ) (t ^ (-(d : ℝ) / 2)) :=
          le_min (Nat.cast_nonneg N) (Real.rpow_nonneg ht.out.le _)
        exact mul_le_mul h1 h2 hmin_nn hC₄_pos.le
      have hH_eq : gaussH M.vol d (X N).1 t - 1 =
          gaussB M.volMeasure M.basePoint M.vol d N t + gaussD M.volMeasure M.basePoint M.vol d (X N).1 t - 1 := by
        dsimp only [gaussD]; ring
      have hH_le : gaussH M.vol d (X N).1 t - 1 ≤ (C₀ + C₃ + C₄) * t ^ (-p) := by
        have hBp : gaussB M.volMeasure M.basePoint M.vol d N t ≤ C₀ * t ^ (-p) := by
          simpa [p, neg_div] using hB
        linarith [hH_eq, hBp, hD, hD1, hD2]
      have hpow : t ^ (q - 1) * t ^ (-p) = t ^ (q - p - 1) := by
        rw [← Real.rpow_add ht]; congr 1; ring
      calc t ^ (q - 1) * (gaussH M.vol d (X N).1 t - 1)
          ≤ t ^ (q - 1) * ((C₀ + C₃ + C₄) * t ^ (-p)) :=
            mul_le_mul_of_nonneg_left hH_le (Real.rpow_nonneg ht.out.le _)
        _ = (C₀ + C₃ + C₄) * (t ^ (q - 1) * t ^ (-p)) := by ring
        _ = (C₀ + C₃ + C₄) * t ^ (q - p - 1) := by rw [hpow]
    · simp only [ht1, ↓reduceIte]
      have h1 : gaussH M.vol d (X N).1 t - 1 ≤ C₃ * Real.exp (-Real.pi * c₀ ^ 2 * t / 2) :=
        hH_large N hN₀ t (le_of_not_ge ht1)
      have hexp : -Real.pi * c₀ ^ 2 * t / 2 = -(Real.pi * c₀ ^ 2 / 2) * t := by ring
      rw [hexp] at h1
      calc t ^ (q - 1) * (gaussH M.vol d (X N).1 t - 1)
          ≤ t ^ (q - 1) * (C₃ * Real.exp (-(Real.pi * c₀ ^ 2 / 2) * t)) :=
            mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg ht.out.le _)
        _ = C₃ * (t ^ (q - 1) * Real.exp (-(Real.pi * c₀ ^ 2 / 2) * t)) := by ring
  have hf_int : ∀ N : ℕ, N₁ ≤ N → IntegrableOn (f N) (Set.Ioi 0) volume := by
    intro N hN
    have hcont_H : Continuous (fun t : ℝ => gaussH M.vol d (X N).1 t - 1) := by
      dsimp only [gaussH]
      exact (continuous_const.mul (continuous_finsetSum _ fun i _ =>
        continuous_finsetSum _ fun j _ => by fun_prop)).sub continuous_const
    have hcont : ContinuousOn (f N) (Set.Ioi 0) :=
      (ContinuousOn.rpow_const continuousOn_id fun t ht => Or.inl ht.out.ne').mul hcont_H.continuousOn
    refine hg_int.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hge1 : 1 ≤ gaussH M.vol d (X N).1 t :=
      (t01_charts_row_integral_and_bochner.2.2.2 d m N M (X N) t hd (by omega) ht).2
    have hnn : 0 ≤ f N t := mul_nonneg (Real.rpow_nonneg ht.out.le _) (by linarith)
    rw [Real.norm_of_nonneg hnn]
    exact hupper N hN t ht
  have hlimsup : ∀ t ∈ Set.Ioi (0 : ℝ), ∀ δ : ℝ, 0 < δ → ∀ᶠ N : ℕ in atTop, f N t ≤ f_lim t + δ := by
    intro t ht δ hδ
    have htq : 0 < t ^ (q - 1) := Real.rpow_pos_of_pos ht _
    filter_upwards [hH_limsup t ht (δ / t ^ (q - 1)) (div_pos hδ htq)] with N hN
    dsimp only [f, f_lim, c_eps]
    have h1 := mul_le_mul_of_nonneg_left (by linarith : gaussH M.vol d (X N).1 t - 1 ≤
      (Λ.thetaSeries (t * (1 + ε) ^ (-2 : ℝ)) - 1) + δ / t ^ (q - 1)) htq.le
    rw [mul_add, mul_div_cancel₀ _ htq.ne'] at h1
    exact h1
  have hrf := limsup_integral_le_of_upper_bound measurableSet_Ioi hf_int hflim_int_and_eq.1 hg_int
    hupper hlimsup (η / (3 * mellinK q)) (by positivity)
  have hev_all : ∀ᶠ N : ℕ in atTop,
      |optRieszEnergy M.carrier s N / (M.vol ^ (-s / (d : ℝ)) * (N : ℝ) ^ (1 + s / (d : ℝ))) -
        Λ.epsteinZeta s| < η := by
    filter_upwards [Filter.eventually_ge_atTop N₁, hrf, hlow (η / 2) (by linarith)] with N hN hfat hlb
    have hN2 : 2 ≤ N := by omega
    have hden_pos : 0 < M.vol ^ (-s / (d : ℝ)) * (N : ℝ) ^ (1 + s / (d : ℝ)) := by
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
      exact mul_pos (Real.rpow_pos_of_pos M.vol_pos _) (Real.rpow_pos_of_pos hNpos _)
    have hmellin := (t02_exact_mellin_identities_and_pole_cancellation.1 d m N M (X N) hd hN2).1 s hs
    have hopt_le : optRieszEnergy M.carrier s N / (M.vol ^ (-s / (d : ℝ)) * (N : ℝ) ^ (1 + s / (d : ℝ))) ≤
        mellinK q * ∫ t in Set.Ioi (0 : ℝ), f N t := by
      rw [div_le_iff₀ hden_pos]
      calc optRieszEnergy M.carrier s N ≤ rieszEnergy s (X N).1 :=
            optRieszEnergy_le_of_config M.carrier hs_pos (X N)
        _ = M.vol ^ (-s / (d : ℝ)) * (N : ℝ) ^ (1 + s / (d : ℝ)) * mellinK q *
              ∫ t in Set.Ioi (0 : ℝ), f N t := hmellin
        _ = (mellinK q * ∫ t in Set.Ioi (0 : ℝ), f N t) *
              (M.vol ^ (-s / (d : ℝ)) * (N : ℝ) ^ (1 + s / (d : ℝ))) := by ring
    have hub : optRieszEnergy M.carrier s N / (M.vol ^ (-s / (d : ℝ)) * (N : ℝ) ^ (1 + s / (d : ℝ))) ≤
        Λ.epsteinZeta s + 2 * η / 3 := by
      calc optRieszEnergy M.carrier s N / (M.vol ^ (-s / (d : ℝ)) * (N : ℝ) ^ (1 + s / (d : ℝ)))
          ≤ mellinK q * ∫ t in Set.Ioi (0 : ℝ), f N t := hopt_le
        _ ≤ mellinK q * ((∫ t in Set.Ioi (0 : ℝ), f_lim t) + η / (3 * mellinK q)) := by gcongr
        _ = mellinK q * (∫ t in Set.Ioi (0 : ℝ), f_lim t) + η / 3 := by
            rw [mul_add]; field_simp [hK_pos.ne']
        _ = (1 + ε) ^ s * (mellinK q * ∫ u in Set.Ioi (0 : ℝ), u ^ (q - 1) * (Λ.thetaSeries u - 1)) + η / 3 := by
            rw [hflim_int_and_eq.2]; ring
        _ = (1 + ε) ^ s * Λ.epsteinZeta s + η / 3 := by rw [← hZ_eq]
        _ ≤ Λ.epsteinZeta s + 2 * η / 3 := by linarith
    rw [abs_lt]
    exact ⟨by linarith, by linarith⟩
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp hev_all
  exact ⟨N₂, fun N hN => by simpa [Real.dist_eq] using hN₂ N hN⟩

/-- Proposition 4.3 (Critical case `s = d`, eqs. 1.10--1.11, Brauchart--Hardin--Saff Conjecture 5):
`(E_d(M; N) - (ω_d / A) N^2 log N) / N^2 → C_{d,d}(M)` as `N → ∞`. -/
lemma critical_asymptotic {d m : ℕ} (Λ : UnitLattice d) (M : HomogeneousManifold d m)
    (hmag : IsMagicLattice d Λ) (huo : GaussianUniversalOptimality Λ) :
    Tendsto
      (fun N : ℕ =>
        (optRieszEnergy M.carrier (d : ℝ) N -
          (unitBallVol d / M.vol) * (N : ℝ) ^ 2 * Real.log (N : ℝ)) / (N : ℝ) ^ 2)
      atTop
      (nhds (criticalEnergyConst M.volMeasure M.basePoint M.vol Λ)) := by
  have hd : 2 ≤ d := two_le_of_isMagicLattice hmag
  have hd_pos : 0 < d := by omega
  have hd_posR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
  let p : ℝ := (d : ℝ) / 2
  have hp_ge1 : 1 ≤ p := by
    have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    dsimp only [p]; linarith
  have hp_pos : 0 < p := by linarith
  have hK_pos : 0 < mellinK p := div_pos (Real.rpow_pos_of_pos Real.pi_pos _) (Real.Gamma_pos_of_pos hp_pos)
  let K_fac : ℝ := mellinK p / M.vol
  have hKfac_pos : 0 < K_fac := div_pos hK_pos M.vol_pos
  obtain ⟨rem, hrem_tendsto, hmellin_crit⟩ := t02_exact_mellin_identities_and_pole_cancellation.2.1 d m M hd
  obtain ⟨c₀, C₃, hc₀_pos, hC₃_pos, hpatch⟩ := patch_recovery_exists M Λ hd
  have hlow := (t03_universal_gaussian_lower_bound_and_shell_saturation d m Λ M hmag huo).2.2.2.2.1
  rw [Metric.tendsto_atTop]
  intro η hη
  let η' : ℝ := η / (7 * K_fac)
  have hη'_pos : 0 < η' := by positivity
  -- Steps 1 & 2: Choose `δ ∈ (0, 1/2)` and `ε ∈ (0, 1/4)` via `critical_cutoff_and_eps`
  obtain ⟨δ, ε, hδ0, hδ2, hε0, hε4, hC3δ, hε_δ1, hε_1i⟩ :=
    critical_cutoff_and_eps Λ hd hC₃_pos hη'_pos
  obtain ⟨C₄, N₀, hC₄_pos, hN₀_ge2, X, hD_small, hH_large, hH_limsup⟩ := hpatch ε hε0 hε4
  let c_eps : ℝ := (1 + ε) ^ (-2 : ℝ)
  have hceps_pos : 0 < c_eps := by positivity
  -- Threshold `N₁ ≥ N₀` ensuring `R ≥ 1` and `(N : ℝ)^(-1 / p) < δ`
  let N₁ : ℕ := max N₀ (max (Nat.ceil M.vol + 1) (Nat.ceil (δ ^ (-p)) + 1))
  have hR_ge1 : ∀ N : ℕ, N₁ ≤ N → 1 ≤ microScale M.vol d N := by
    intro N hN
    have hN_ge : M.vol ≤ (N : ℝ) :=
      le_trans (Nat.le_ceil M.vol) (by exact_mod_cast (by omega : Nat.ceil M.vol ≤ N))
    exact Real.one_le_rpow ((one_le_div M.vol_pos).mpr hN_ge) (by positivity)
  -- (A) Small-`t` cutoff bound on `Ioc 0 δ`: eventually `∫ t in Ioc 0 δ, t^(p-1) (D_N(t) - 1) ≤ 2 * η'`
  have hev_0δ : ∀ᶠ N : ℕ in atTop,
      (∫ t in Set.Ioc (0 : ℝ) δ, t ^ (p - 1) * (gaussD M.volMeasure M.basePoint M.vol d (X N).1 t - 1)) ≤
        2 * η' := by
    -- Show `(C₄ / R) * (1 / p + Real.log N / p) → 0` as `N → ∞`
    have hrem_log : Tendsto (fun N : ℕ => (C₄ / microScale M.vol d N) * (1 / p + Real.log (N : ℝ) / p))
        atTop (nhds 0) := by
      have hlog_rpow : Tendsto (fun N : ℕ => Real.log (N : ℝ) / (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) atTop (nhds 0) :=
        ((isLittleO_log_rpow_atTop (by positivity : (0 : ℝ) < 1 / (d : ℝ))).tendsto_div_nhds_zero).comp
          tendsto_natCast_atTop_atTop
      have hinv_rpow : Tendsto (fun N : ℕ => (1 : ℝ) / (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) atTop (nhds 0) :=
        (tendsto_const_nhds.div_atTop (tendsto_rpow_atTop (by positivity : (0 : ℝ) < 1 / (d : ℝ)))).comp
          tendsto_natCast_atTop_atTop
      have hcomb : Tendsto (fun N : ℕ =>
          (C₄ * M.vol ^ ((1 : ℝ) / (d : ℝ)) / p) *
            ((1 : ℝ) / (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) +
             Real.log (N : ℝ) / (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)))) atTop (nhds 0) := by
        simpa using (hinv_rpow.add hlog_rpow).const_mul (C₄ * M.vol ^ ((1 : ℝ) / (d : ℝ)) / p)
      refine hcomb.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 2] with N hN
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
      dsimp only [microScale]
      rw [Real.div_rpow hNpos.le M.vol_pos.le]
      field_simp [(Real.rpow_pos_of_pos hNpos _).ne', (Real.rpow_pos_of_pos M.vol_pos _).ne', hp_pos.ne']
    have hev_small := (tendsto_order.mp hrem_log).2 η' hη'_pos
    filter_upwards [Filter.eventually_ge_atTop N₁, hev_small] with N hN hlog_lt
    have hN₀ : N₀ ≤ N := le_trans (le_max_left _ _) hN
    have hN2 : 2 ≤ N := by omega
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    let R : ℝ := microScale M.vol d N
    have hR_pos : 0 < R := microScale_pos M.vol_pos (by omega)
    let a_N : ℝ := (N : ℝ) ^ (-1 / p)
    have haN_pos : 0 < a_N := Real.rpow_pos_of_pos hNpos _
    have haN_lt_δ : a_N < δ := by
      have hN_gt : δ ^ (-p) < (N : ℝ) := by
        have h1 : Nat.ceil (δ ^ (-p)) < N := by
          have : Nat.ceil (δ ^ (-p)) + 1 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
          omega
        exact lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast h1)
      have hpow : a_N ^ p < δ ^ p := by
        dsimp only [a_N]
        rw [← Real.rpow_mul hNpos.le, show -1 / p * p = -1 by field_simp [hp_pos.ne'],
          Real.rpow_neg_one]
        have h1 : (δ ^ (-p))⁻¹ = δ ^ p := by
          rw [Real.rpow_neg hδ0.le, inv_inv]
        rw [← h1]
        exact inv_strictAnti₀ (Real.rpow_pos_of_pos hδ0 _) hN_gt
      exact (Real.rpow_lt_rpow_iff haN_pos.le hδ0.le hp_pos).mp hpow
    have hcrit_all := (mellin_integrands_integrableOn M (X N) hd hN2).2.2.2
    have hcrit_int01 : IntegrableOn (fun t : ℝ => t ^ (p - 1) * (gaussD M.volMeasure M.basePoint M.vol d (X N).1 t - 1))
        (Set.Ioc 0 1) volume :=
      (hcrit_all.mono_set Set.Ioc_subset_Ioi_self).congr_fun
        (fun t ht => by simp only [ht.2, ↓reduceIte, p]) measurableSet_Ioc
    have hcrit_int0δ : IntegrableOn (fun t : ℝ => t ^ (p - 1) * (gaussD M.volMeasure M.basePoint M.vol d (X N).1 t - 1))
        (Set.Ioc 0 δ) volume :=
      hcrit_int01.mono_set (Set.Ioc_subset_Ioc_right (by linarith))
    -- Upper majorant `u(t) = C₃ + (C₄ / R) * (if t ≤ a_N then t^(p-1) * N else t⁻¹)` on `Ioc 0 δ`
    let u : ℝ → ℝ := fun t => C₃ + (C₄ / R) * (if t ≤ a_N then t ^ (p - 1) * (N : ℝ) else t⁻¹)
    have hu_int1 : IntegrableOn (fun t : ℝ => C₃ + (C₄ / R) * (t ^ (p - 1) * (N : ℝ))) (Set.Ioc 0 a_N) volume := by
      have h1 : IntegrableOn (fun t : ℝ => t ^ (p - 1)) (Set.Ioc 0 a_N) volume := by
        have h_int := (intervalIntegral.intervalIntegrable_rpow' (r := p - 1) (by linarith : -1 < p - 1) (a := 0) (b := a_N))
        exact (intervalIntegrable_iff_integrableOn_Ioc_of_le haN_pos.le).mp h_int
      exact (integrableOn_const (hs := by simp)).add ((h1.mul_const (N : ℝ)).const_mul (C₄ / R))
    have hu_int2 : IntegrableOn (fun t : ℝ => C₃ + (C₄ / R) * t⁻¹) (Set.Ioc a_N δ) volume := by
      have h1 : IntegrableOn (fun t : ℝ => t⁻¹) (Set.Ioc a_N δ) volume := by
        have hcont : ContinuousOn (fun t : ℝ => t⁻¹) (Set.Icc a_N δ) :=
          continuousOn_inv₀.mono fun t ht => (lt_of_lt_of_le haN_pos ht.1).ne'
        exact hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
      exact (integrableOn_const (hs := by simp)).add (h1.const_mul (C₄ / R))
    have hu_int : IntegrableOn u (Set.Ioc 0 δ) volume := by
      rw [← Set.Ioc_union_Ioc_eq_Ioc haN_pos.le haN_lt_δ.le]
      refine IntegrableOn.union ?_ ?_
      · exact hu_int1.congr_fun (fun t ht => by dsimp only [u]; simp only [ht.2, ↓reduceIte]) measurableSet_Ioc
      · exact hu_int2.congr_fun (fun t ht => by dsimp only [u]; simp only [not_le.mpr ht.1, ↓reduceIte]) measurableSet_Ioc
    have hpt_le : ∀ t ∈ Set.Ioc (0 : ℝ) δ,
        t ^ (p - 1) * (gaussD M.volMeasure M.basePoint M.vol d (X N).1 t - 1) ≤ u t := by
      intro t ht
      have hD := hD_small N hN₀ t ht.1 (by linarith [ht.2])
      have h1 : gaussD M.volMeasure M.basePoint M.vol d (X N).1 t - 1 ≤
          C₃ * t ^ (1 - p) + (C₄ / R) * min (N : ℝ) (t ^ (-p)) := by
        have hp_eq : -(d : ℝ) / 2 = -p := by dsimp only [p]; ring
        have h1p_eq : 1 - (d : ℝ) / 2 = 1 - p := rfl
        rw [hp_eq, h1p_eq] at hD
        linarith
      have htp_mul : t ^ (p - 1) * t ^ (1 - p) = 1 := by
        rw [← Real.rpow_add ht.1, show (p - 1) + (1 - p) = 0 by ring, Real.rpow_zero]
      have htp_inv : t ^ (p - 1) * t ^ (-p) = t⁻¹ := by
        rw [← Real.rpow_add ht.1, show (p - 1) + (-p) = -1 by ring, Real.rpow_neg_one]
      have hmin_le : t ^ (p - 1) * min (N : ℝ) (t ^ (-p)) ≤
          if t ≤ a_N then t ^ (p - 1) * (N : ℝ) else t⁻¹ := by
        split_ifs
        · exact mul_le_mul_of_nonneg_left (min_le_left _ _) (Real.rpow_nonneg ht.1.le _)
        · rw [← htp_inv]
          exact mul_le_mul_of_nonneg_left (min_le_right _ _) (Real.rpow_nonneg ht.1.le _)
      calc t ^ (p - 1) * (gaussD M.volMeasure M.basePoint M.vol d (X N).1 t - 1)
          ≤ t ^ (p - 1) * (C₃ * t ^ (1 - p) + (C₄ / R) * min (N : ℝ) (t ^ (-p))) :=
            mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg ht.1.le _)
        _ = C₃ * (t ^ (p - 1) * t ^ (1 - p)) + (C₄ / R) * (t ^ (p - 1) * min (N : ℝ) (t ^ (-p))) := by ring
        _ = C₃ + (C₄ / R) * (t ^ (p - 1) * min (N : ℝ) (t ^ (-p))) := by rw [htp_mul, mul_one]
        _ ≤ C₃ + (C₄ / R) * (if t ≤ a_N then t ^ (p - 1) * (N : ℝ) else t⁻¹) := by gcongr
    -- Compute `∫ t in Ioc 0 δ, u t ≤ C₃ * δ + (C₄ / R) * (1 / p + Real.log N / p)`
    have hint_u : (∫ t in Set.Ioc (0 : ℝ) δ, u t) ≤ C₃ * δ + (C₄ / R) * (1 / p + Real.log (N : ℝ) / p) := by
      rw [← Set.Ioc_union_Ioc_eq_Ioc haN_pos.le haN_lt_δ.le,
        setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
          (hu_int1.congr_fun (fun t ht => by dsimp only [u]; simp only [ht.2, ↓reduceIte]) measurableSet_Ioc)
          (hu_int2.congr_fun (fun t ht => by dsimp only [u]; simp only [not_le.mpr ht.1, ↓reduceIte]) measurableSet_Ioc)]
      have heq1 : (∫ t in Set.Ioc (0 : ℝ) a_N, u t) =
          C₃ * a_N + (C₄ / R) * (1 / p) := by
        have hcongr1 : (∫ t in Set.Ioc (0 : ℝ) a_N, u t) =
            ∫ t in Set.Ioc (0 : ℝ) a_N, (C₃ + (C₄ / R) * (t ^ (p - 1) * (N : ℝ))) :=
          setIntegral_congr_fun measurableSet_Ioc fun t ht => by dsimp only [u]; simp only [ht.2, ↓reduceIte]
        rw [hcongr1]
        have h1 : IntegrableOn (fun t : ℝ => t ^ (p - 1)) (Set.Ioc 0 a_N) volume :=
          (intervalIntegrable_iff_integrableOn_Ioc_of_le haN_pos.le).mp
            (intervalIntegral.intervalIntegrable_rpow' (r := p - 1) (by linarith : -1 < p - 1))
        rw [integral_add (f := fun _ => C₃) (g := fun t => (C₄ / R) * (t ^ (p - 1) * (N : ℝ)))
            (integrableOn_const (hs := by simp)) ((h1.mul_const _).const_mul _),
          setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le haN_pos.le, sub_zero,
          integral_const_mul, integral_mul_const,
          ← intervalIntegral.integral_of_le haN_pos.le,
          integral_rpow (Or.inl (by linarith : -1 < p - 1)),
          Real.zero_rpow (by linarith : p - 1 + 1 ≠ 0), sub_zero]
        have haN_p : a_N ^ (p - 1 + 1) * (N : ℝ) = 1 := by
          rw [show p - 1 + 1 = p by ring]
          dsimp only [a_N]
          rw [← Real.rpow_mul hNpos.le, show -1 / p * p = -1 by field_simp [hp_pos.ne'],
            Real.rpow_neg_one, inv_mul_cancel₀ hNpos.ne']
        have hden : p - 1 + 1 = p := by ring
        rw [mul_comm a_N C₃]
        congr 1
        rw [show a_N ^ (p - 1 + 1) / (p - 1 + 1) * (N : ℝ) = (a_N ^ (p - 1 + 1) * (N : ℝ)) / p by rw [hden]; ring,
          haN_p]
      have heq2 : (∫ t in Set.Ioc a_N δ, u t) =
          C₃ * (δ - a_N) + (C₄ / R) * (Real.log δ - Real.log a_N) := by
        have hcongr2 : (∫ t in Set.Ioc a_N δ, u t) =
            ∫ t in Set.Ioc a_N δ, (C₃ + (C₄ / R) * t⁻¹) :=
          setIntegral_congr_fun measurableSet_Ioc fun t ht => by dsimp only [u]; simp only [not_le.mpr ht.1, ↓reduceIte]
        rw [hcongr2]
        have h1 : IntegrableOn (fun t : ℝ => t⁻¹) (Set.Ioc a_N δ) volume :=
          (continuousOn_inv₀.mono fun t ht => (lt_of_lt_of_le haN_pos ht.1).ne').integrableOn_Icc.mono_set
            Set.Ioc_subset_Icc_self
        rw [integral_add (f := fun _ => C₃) (g := fun t => (C₄ / R) * t⁻¹)
            (integrableOn_const (hs := by simp)) (h1.const_mul _),
          setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le haN_lt_δ.le,
          integral_const_mul, ← intervalIntegral.integral_of_le haN_lt_δ.le,
          integral_inv_of_pos haN_pos hδ0, Real.log_div hδ0.ne' haN_pos.ne']
        ring
      rw [heq1, heq2]
      have hlog_δ : Real.log δ ≤ 0 := Real.log_nonpos hδ0.le (by linarith)
      have hlog_aN : -Real.log a_N = Real.log (N : ℝ) / p := by
        dsimp only [a_N]
        rw [Real.log_rpow hNpos]; ring
      have hle_log : Real.log δ - Real.log a_N ≤ Real.log (N : ℝ) / p := by linarith
      have hCR_nn : 0 ≤ C₄ / R := by positivity
      nlinarith
    calc (∫ t in Set.Ioc (0 : ℝ) δ, t ^ (p - 1) * (gaussD M.volMeasure M.basePoint M.vol d (X N).1 t - 1))
        ≤ ∫ t in Set.Ioc (0 : ℝ) δ, u t :=
          setIntegral_mono_on hcrit_int0δ hu_int measurableSet_Ioc hpt_le
      _ ≤ C₃ * δ + (C₄ / R) * (1 / p + Real.log (N : ℝ) / p) := hint_u
      _ ≤ η' + η' := by linarith
      _ = 2 * η' := by ring
  -- (B) Reverse Fatou on `Set.Ioc δ 1`
  let f1 : ℕ → ℝ → ℝ := fun N t => t ^ (p - 1) * (gaussD M.volMeasure M.basePoint M.vol d (X N).1 t - 1)
  let f1_lim : ℝ → ℝ := fun t => t ^ (p - 1) * (Λ.thetaSeries (t * c_eps) - 1 - t ^ (-p))
  let B1 : ℝ := C₃ * δ ^ (1 - p) + C₄ * δ ^ (-p)
  have hf1_int : ∀ N : ℕ, N₁ ≤ N → IntegrableOn (f1 N) (Set.Ioc δ 1) volume := fun N hN =>
    (((mellin_integrands_integrableOn M (X N) hd (by omega)).2.2.2.mono_set Set.Ioc_subset_Ioi_self).congr_fun
      (fun t ht => by dsimp only [f1, p]; simp only [ht.2, ↓reduceIte]) measurableSet_Ioc).mono_set
      (Set.Ioc_subset_Ioc_left hδ0.le)
  have hf1_lim_int : IntegrableOn f1_lim (Set.Ioc δ 1) volume := by
    have hcont : ContinuousOn f1_lim (Set.Icc δ 1) := by
      have hc1 : ContinuousOn (fun t : ℝ => t ^ (p - 1)) (Set.Icc δ 1) :=
        ContinuousOn.rpow_const continuousOn_id fun t ht => Or.inl (lt_of_lt_of_le hδ0 ht.1).ne'
      have hc2 : ContinuousOn (fun t : ℝ => Λ.thetaSeries (t * c_eps)) (Set.Icc δ 1) :=
        (unitLattice_theta_continuousOn Λ).comp (continuous_id.mul continuous_const).continuousOn
          fun t ht => by change 0 < t * c_eps; exact mul_pos (lt_of_lt_of_le hδ0 ht.1) hceps_pos
      have hc3 : ContinuousOn (fun t : ℝ => t ^ (-p)) (Set.Icc δ 1) :=
        ContinuousOn.rpow_const continuousOn_id fun t ht => Or.inl (lt_of_lt_of_le hδ0 ht.1).ne'
      exact hc1.mul ((hc2.sub continuousOn_const).sub hc3)
    exact hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hf1_upper : ∀ N : ℕ, N₁ ≤ N → ∀ t ∈ Set.Ioc δ 1, f1 N t ≤ B1 := by
    intro N hN t ht
    have hN₀ : N₀ ≤ N := le_trans (le_max_left _ _) hN
    have ht0 : 0 < t := lt_trans hδ0 ht.1
    have hD := hD_small N hN₀ t ht0 ht.2
    have hR1 : 1 ≤ microScale M.vol d N := hR_ge1 N hN
    have hD1 : C₃ * t ^ (1 - (d : ℝ) / 2) ≤ C₃ * δ ^ (1 - p) := by
      have : 1 - (d : ℝ) / 2 = 1 - p := rfl
      rw [this]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hδ0 ht.1.le (by linarith)) hC₃_pos.le
    have hD2 : (C₄ / microScale M.vol d N) * min (N : ℝ) (t ^ (-(d : ℝ) / 2)) ≤ C₄ * δ ^ (-p) := by
      have h1 : C₄ / microScale M.vol d N ≤ C₄ := div_le_self hC₄_pos.le hR1
      have h2 : min (N : ℝ) (t ^ (-(d : ℝ) / 2)) ≤ δ ^ (-p) := by
        have : -(d : ℝ) / 2 = -p := by dsimp only [p]; ring
        rw [this]
        exact le_trans (min_le_right _ _) (Real.rpow_le_rpow_of_nonpos hδ0 ht.1.le (by linarith))
      exact mul_le_mul h1 h2 (le_min (Nat.cast_nonneg N) (Real.rpow_nonneg ht0.le _)) hC₄_pos.le
    have htp1 : t ^ (p - 1) ≤ 1 := Real.rpow_le_one ht0.le ht.2 (by linarith)
    have hD_le : gaussD M.volMeasure M.basePoint M.vol d (X N).1 t - 1 ≤ B1 := by
      dsimp only [B1]; linarith
    have hB1_nn : 0 ≤ B1 := by dsimp only [B1]; positivity
    dsimp only [f1]
    calc t ^ (p - 1) * (gaussD M.volMeasure M.basePoint M.vol d (X N).1 t - 1)
        ≤ t ^ (p - 1) * B1 := mul_le_mul_of_nonneg_left hD_le (Real.rpow_nonneg ht0.le _)
      _ ≤ 1 * B1 := mul_le_mul_of_nonneg_right htp1 hB1_nn
      _ = B1 := one_mul _
  have hf1_limsup : ∀ t ∈ Set.Ioc δ 1, ∀ γ : ℝ, 0 < γ → ∀ᶠ N : ℕ in atTop, f1 N t ≤ f1_lim t + γ := by
    intro t ht γ hγ
    have ht0 : 0 < t := lt_trans hδ0 ht.1
    have htp_pos : 0 < t ^ (p - 1) := Real.rpow_pos_of_pos ht0 _
    let γ' : ℝ := γ / (2 * t ^ (p - 1))
    have hB_t := gaussB_tendsto_pointwise M hd ht0
    have hB_ev : ∀ᶠ N : ℕ in atTop, t ^ (-p) - γ' ≤ gaussB M.volMeasure M.basePoint M.vol d N t := by
      have hspec := (Metric.tendsto_atTop.mp hB_t γ' (by positivity))
      obtain ⟨M₀, hM₀⟩ := hspec
      rw [Filter.eventually_atTop]
      refine ⟨M₀, fun N hN => ?_⟩
      have h1 := hM₀ N hN
      rw [Real.dist_eq, abs_lt] at h1
      have : -(d : ℝ) / 2 = -p := by dsimp only [p]; ring
      rw [this] at h1
      linarith
    filter_upwards [hH_limsup t ht0 γ' (by positivity), hB_ev] with N hH hB
    dsimp only [f1, f1_lim, gaussD, c_eps]
    have hdiff : gaussH M.vol d (X N).1 t - gaussB M.volMeasure M.basePoint M.vol d N t - 1 ≤
        (Λ.thetaSeries (t * (1 + ε) ^ (-2 : ℝ)) - 1 - t ^ (-p)) + 2 * γ' := by linarith
    have hmul := mul_le_mul_of_nonneg_left hdiff htp_pos.le
    have hcancel : t ^ (p - 1) * (2 * γ') = γ := by
      dsimp only [γ']; field_simp [htp_pos.ne']
    linarith
  have hrf1 := limsup_integral_le_of_upper_bound measurableSet_Ioc hf1_int hf1_lim_int
    (integrableOn_const (hs := by simp)) hf1_upper hf1_limsup (η' / 2) (by linarith)
  -- (C) Reverse Fatou on `Set.Ioi 1`
  let f2 : ℕ → ℝ → ℝ := fun N t => t ^ (p - 1) * (gaussH M.vol d (X N).1 t - 1)
  let f2_lim : ℝ → ℝ := fun t => t ^ (p - 1) * (Λ.thetaSeries (t * c_eps) - 1)
  let g2 : ℝ → ℝ := fun t => C₃ * (t ^ (p - 1) * Real.exp (-(Real.pi * c₀ ^ 2 / 2) * t))
  have hf2_int : ∀ N : ℕ, N₁ ≤ N → IntegrableOn (f2 N) (Set.Ioi 1) volume := fun N hN =>
    ((mellin_integrands_integrableOn M (X N) hd (by omega)).2.2.2.mono_set
      (Set.Ioi_subset_Ioi zero_le_one)).congr_fun
      (fun t ht => by dsimp only [f2, p]; simp only [not_le.mpr ht.out, ↓reduceIte]) measurableSet_Ioi
  have hf2_lim_int : IntegrableOn f2_lim (Set.Ioi 1) volume := by
    have hc_ge : (1 / 2 : ℝ) ≤ c_eps := by
      dsimp only [c_eps]
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by linarith), Real.rpow_natCast,
        one_div, inv_le_inv₀ (by norm_num) (by positivity)]
      nlinarith
    exact unitLattice_theta_scaled_rpow_integrableOn Λ (p - 1) hc_ge
  have hg2_int : IntegrableOn g2 (Set.Ioi 1) volume :=
    (integrableOn_Ioi_one_rpow_mul_exp_neg (p - 1) (by positivity)).const_mul C₃
  have hf2_upper : ∀ N : ℕ, N₁ ≤ N → ∀ t ∈ Set.Ioi (1 : ℝ), f2 N t ≤ g2 t := by
    intro N hN t ht
    have hN₀ : N₀ ≤ N := le_trans (le_max_left _ _) hN
    have ht0 : 0 < t := lt_trans zero_lt_one ht
    have h1 := hH_large N hN₀ t ht.out.le
    rw [show -Real.pi * c₀ ^ 2 * t / 2 = -(Real.pi * c₀ ^ 2 / 2) * t by ring] at h1
    dsimp only [f2, g2]
    calc t ^ (p - 1) * (gaussH M.vol d (X N).1 t - 1)
        ≤ t ^ (p - 1) * (C₃ * Real.exp (-(Real.pi * c₀ ^ 2 / 2) * t)) :=
          mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg ht0.le _)
      _ = C₃ * (t ^ (p - 1) * Real.exp (-(Real.pi * c₀ ^ 2 / 2) * t)) := by ring
  have hf2_limsup : ∀ t ∈ Set.Ioi (1 : ℝ), ∀ γ : ℝ, 0 < γ → ∀ᶠ N : ℕ in atTop, f2 N t ≤ f2_lim t + γ := by
    intro t ht γ hγ
    have ht0 : 0 < t := lt_trans zero_lt_one ht
    have htp_pos : 0 < t ^ (p - 1) := Real.rpow_pos_of_pos ht0 _
    filter_upwards [hH_limsup t ht0 (γ / t ^ (p - 1)) (div_pos hγ htp_pos)] with N hN
    dsimp only [f2, f2_lim, c_eps]
    have h1 := mul_le_mul_of_nonneg_left (by linarith : gaussH M.vol d (X N).1 t - 1 ≤
      (Λ.thetaSeries (t * (1 + ε) ^ (-2 : ℝ)) - 1) + γ / t ^ (p - 1)) htp_pos.le
    rw [mul_add, mul_div_cancel₀ _ htp_pos.ne'] at h1
    exact h1
  have hrf2 := limsup_integral_le_of_upper_bound measurableSet_Ioi hf2_int hf2_lim_int hg2_int
    hf2_upper hf2_limsup (η' / 2) (by linarith)
  -- Step 4: Combine everything with T02 critical Mellin identity + T03 lower bound!
  have hev_rem : ∀ᶠ N : ℕ in atTop, rem N ≤ η' := by
    filter_upwards [(tendsto_order.mp hrem_tendsto).2 η' hη'_pos] with N hN
    exact hN.le
  have hev_all : ∀ᶠ N : ℕ in atTop,
      |(optRieszEnergy M.carrier (d : ℝ) N -
          (unitBallVol d / M.vol) * (N : ℝ) ^ 2 * Real.log (N : ℝ)) / (N : ℝ) ^ 2 -
        criticalEnergyConst M.volMeasure M.basePoint M.vol Λ| < η := by
    filter_upwards [Filter.eventually_ge_atTop N₁, hev_0δ, hrf1, hrf2, hev_rem, hlow (η / 2) (by linarith)] with
      N hN h0δ h1δ h1i hrem hlb
    have hN2 : 2 ≤ N := by omega
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hN2_pos : (0 : ℝ) < (N : ℝ) ^ 2 := sq_pos_of_pos hNpos
    have hmellin := hmellin_crit N (X N) hN2
    -- Split `∫ t in Ioc 0 1, f1 N t` into `Ioc 0 δ` + `Ioc δ 1`
    have hsplit01 : (∫ t in Set.Ioc (0 : ℝ) 1, f1 N t) =
        (∫ t in Set.Ioc (0 : ℝ) δ, f1 N t) + (∫ t in Set.Ioc δ 1, f1 N t) := by
      have hint01 : IntegrableOn (f1 N) (Set.Ioc 0 1) volume :=
        ((mellin_integrands_integrableOn M (X N) hd hN2).2.2.2.mono_set Set.Ioc_subset_Ioi_self).congr_fun
          (fun t ht => by dsimp only [f1, p]; simp only [ht.2, ↓reduceIte]) measurableSet_Ioc
      rw [← Set.Ioc_union_Ioc_eq_Ioc hδ0.le (by linarith : δ ≤ 1),
        setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
          (hint01.mono_set (Set.Ioc_subset_Ioc_right (by linarith)))
          (hint01.mono_set (Set.Ioc_subset_Ioc_left hδ0.le))]
    have hopt_le : (optRieszEnergy M.carrier (d : ℝ) N -
          (unitBallVol d / M.vol) * (N : ℝ) ^ 2 * Real.log (N : ℝ)) / (N : ℝ) ^ 2 ≤
        K_fac * (manifoldCritConst M.volMeasure M.basePoint d - Real.log M.vol / p +
          rem N + (∫ t in Set.Ioc (0 : ℝ) 1, f1 N t) + (∫ t in Set.Ioi (1 : ℝ), f2 N t)) := by
      have h1 := optRieszEnergy_le_of_config M.carrier hd_posR (X N)
      rw [div_le_iff₀ hN2_pos]
      have hsub : rieszEnergy (d : ℝ) (X N).1 -
          (unitBallVol d / M.vol) * (N : ℝ) ^ 2 * Real.log (N : ℝ) =
          K_fac * (manifoldCritConst M.volMeasure M.basePoint d - Real.log M.vol / p +
            rem N + (∫ t in Set.Ioc (0 : ℝ) 1, f1 N t) + (∫ t in Set.Ioi (1 : ℝ), f2 N t)) *
          (N : ℝ) ^ 2 := by
        dsimp only [K_fac, f1, f2, p]
        linarith [hmellin]
      linarith
    have hsum_ub : rem N + (∫ t in Set.Ioc (0 : ℝ) 1, f1 N t) + (∫ t in Set.Ioi (1 : ℝ), f2 N t) ≤
        Λ.epsteinRegularPart + 6 * η' := by
      dsimp only [UnitLattice.epsteinRegularPart]
      have hp1 : (∫ t in Set.Ioc (0 : ℝ) 1, t ^ ((d : ℝ) / 2 - 1) * (Λ.thetaSeries t - 1 - t ^ (-(d : ℝ) / 2))) =
          ∫ t in Set.Ioc (0 : ℝ) 1, t ^ (p - 1) * (Λ.thetaSeries t - 1 - t ^ (-p)) := by
        dsimp only [p]; congr 1; ext t; congr 2; congr 1; ring
      have hp2 : (∫ t in Set.Ioi (1 : ℝ), t ^ ((d : ℝ) / 2 - 1) * (Λ.thetaSeries t - 1)) =
          ∫ t in Set.Ioi (1 : ℝ), t ^ (p - 1) * (Λ.thetaSeries t - 1) := rfl
      have h0δ' : (∫ t in Set.Ioc (0 : ℝ) δ, f1 N t) ≤ 2 * η' := h0δ
      have hε_δ1' : (∫ t in Set.Ioc δ 1, t ^ (p - 1) * (Λ.thetaSeries (t * (1 + ε) ^ (-2 : ℝ)) - 1 - t ^ (-p))) ≤
          (∫ t in Set.Ioc (0 : ℝ) 1, t ^ (p - 1) * (Λ.thetaSeries t - 1 - t ^ (-p))) + 3 * η' / 2 := hε_δ1
      have hε_1i' : (∫ t in Set.Ioi (1 : ℝ), t ^ (p - 1) * (Λ.thetaSeries (t * (1 + ε) ^ (-2 : ℝ)) - 1)) ≤
          (∫ t in Set.Ioi (1 : ℝ), t ^ (p - 1) * (Λ.thetaSeries t - 1)) + η' / 2 := hε_1i
      rw [hp1, hp2, hsplit01]
      dsimp only [f1_lim, f2_lim, c_eps] at h1δ h1i
      linarith
    have hub : (optRieszEnergy M.carrier (d : ℝ) N -
          (unitBallVol d / M.vol) * (N : ℝ) ^ 2 * Real.log (N : ℝ)) / (N : ℝ) ^ 2 ≤
        criticalEnergyConst M.volMeasure M.basePoint M.vol Λ + 6 * η / 7 := by
      dsimp only [criticalEnergyConst]
      have hK_eq : mellinK ((d : ℝ) / 2) / M.vol = K_fac := rfl
      rw [hK_eq]
      have h6 : K_fac * (6 * η') = 6 * η / 7 := by
        dsimp only [η']; field_simp [hKfac_pos.ne']
      have hstep : K_fac * (manifoldCritConst M.volMeasure M.basePoint d - Real.log M.vol / p +
          rem N + (∫ t in Set.Ioc (0 : ℝ) 1, f1 N t) + (∫ t in Set.Ioi (1 : ℝ), f2 N t)) ≤
        K_fac * (manifoldCritConst M.volMeasure M.basePoint d + Λ.epsteinRegularPart - Real.log M.vol / p) +
          K_fac * (6 * η') := by
        have hlin : manifoldCritConst M.volMeasure M.basePoint d - Real.log M.vol / p +
            rem N + (∫ t in Set.Ioc (0 : ℝ) 1, f1 N t) + (∫ t in Set.Ioi (1 : ℝ), f2 N t) ≤
          (manifoldCritConst M.volMeasure M.basePoint d + Λ.epsteinRegularPart - Real.log M.vol / p) + 6 * η' := by
          linarith
        have := mul_le_mul_of_nonneg_left hlin hKfac_pos.le
        linarith
      dsimp only [p] at hstep hopt_le
      linarith
    rw [abs_lt]
    exact ⟨by linarith, by linarith⟩
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp hev_all
  exact ⟨N₂, fun N hN => by simpa [Real.dist_eq] using hN₂ N hN⟩

/-! ### Section 3: Exact `S^2` Specialization (Conjunct 4 of Target 04) -/

/-- Exact `S^2` specialization: `ω_2 = π`, `ω_2 / (4π) = 1/4`, and
`I_s(S^2) = (1/2) ∫_{-1}^1 (√(2(1 - t)))^(-s) dt = 2^(1 - s) / (2 - s)` for `0 < s < 2`. -/
lemma s2_specialization :
    unitBallVol 2 = Real.pi ∧
    unitBallVol 2 / (4 * Real.pi) = 1 / 4 ∧
    ∀ s : ℝ, 0 < s → s < 2 →
      (1 / 2 : ℝ) * ∫ t in Set.Icc (-1 : ℝ) 1, (Real.sqrt (2 * (1 - t))) ^ (-s) =
        (2 : ℝ) ^ (1 - s) / (2 - s) := by
  have hvol2 : unitBallVol 2 = Real.pi := by
    dsimp only [unitBallVol]
    norm_num [Real.Gamma_two]
  refine ⟨hvol2, ?_, ?_⟩
  · rw [hvol2]; field_simp [Real.pi_pos.ne']
  · intro s hs0 hs2
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    -- Substitute `u = 1 - t` (`t = 1 - u`), mapping `t ∈ [-1, 1]` to `u ∈ [0, 2]`
    have hsub : (∫ t in (-1 : ℝ)..1, (Real.sqrt (2 * (1 - t))) ^ (-s)) =
        ∫ u in (0 : ℝ)..2, (Real.sqrt (2 * u)) ^ (-s) := by
      have h := intervalIntegral.integral_comp_sub_left (fun u : ℝ => (Real.sqrt (2 * u)) ^ (-s)) (1 : ℝ)
        (a := (-1 : ℝ)) (b := 1)
      rw [show (1 : ℝ) - (-1) = 2 by norm_num, sub_self] at h
      exact h
    rw [hsub]
    have hsimp : ∀ u ∈ Set.Ioo (0 : ℝ) 2,
        (Real.sqrt (2 * u)) ^ (-s) = (2 : ℝ) ^ (-s / 2) * u ^ (-s / 2) := by
      intro u hu
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by linarith [hu.1]),
        Real.mul_rpow (by norm_num) hu.1.le]
      congr 1 <;> congr 1 <;> ring
    have hcongr : (∫ u in (0 : ℝ)..2, (Real.sqrt (2 * u)) ^ (-s)) =
        ∫ u in (0 : ℝ)..2, (2 : ℝ) ^ (-s / 2) * u ^ (-s / 2) := by
      rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2),
          intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2),
          MeasureTheory.integral_Ioc_eq_integral_Ioo,
          MeasureTheory.integral_Ioc_eq_integral_Ioo]
      exact setIntegral_congr_fun measurableSet_Ioo hsimp
    rw [hcongr, intervalIntegral.integral_const_mul,
      integral_rpow (Or.inl (by linarith : (-1 : ℝ) < -s / 2))]
    rw [Real.zero_rpow (by linarith : -s / 2 + 1 ≠ 0), sub_zero]
    have h2 : (2 : ℝ) ^ (-s / 2) * (2 : ℝ) ^ (-s / 2 + 1) = (2 : ℝ) ^ (1 - s) := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1; ring
    have hden : (2 - s : ℝ) ≠ 0 := by linarith
    have hc : (-s / 2 + 1 : ℝ) ≠ 0 := by linarith
    calc (1 / 2 : ℝ) * ((2 : ℝ) ^ (-s / 2) * ((2 : ℝ) ^ (-s / 2 + 1) / (-s / 2 + 1)))
        = ((2 : ℝ) ^ (-s / 2) * (2 : ℝ) ^ (-s / 2 + 1)) / (2 * (-s / 2 + 1)) := by
          field_simp [hc]
      _ = (2 : ℝ) ^ (1 - s) / (2 - s) := by rw [h2, show 2 * (-s / 2 + 1) = 2 - s by ring]

/-! ### Section 4: Target 04 Master Theorem -/

/-- Target 04 (Theorem 1.2, Lemmas 4.1--4.2, and Proposition 4.3, eqs. (1.10)--(1.12)):
(1) Exact mixed-Hessian double-difference integral formula for `G_t(x, y) = exp(-π t ‖x - y‖^2)`
    (eqs. 4.11--4.12);
(2) Sharp critical Riesz energy asymptotic (`s = d`, Brauchart--Hardin--Saff Conjecture 5 with
    remainder `o(N^2)`): `E_d(M; N) = (ω_d / A) N^2 log N + C_{d,d}(M) N^2 + o(N^2)`;
(3) Sharp hypersingular Riesz energy asymptotic (`s > d`):
    `E_s(M; N) = A^(-s/d) Z_{Λ_d}(s) N^(1 + s/d) + o(N^(1 + s/d))`;
(4) Exact `S^2` specialization: `ω_2 = π`, `ω_2 / (4π) = 1/4`, and `I_s(S^2) = 2^(1 - s) / (2 - s)`
    for `0 < s < 2`. -/
theorem t04_critical_and_hypersingular_asymptotics :
    (∀ (m : ℕ) (t : ℝ) (y₁ y₂ w z : Euc m), 0 < t →
      Real.exp (-Real.pi * t * ‖y₁ - y₂‖ ^ 2) - Real.exp (-Real.pi * t * ‖y₁ - z‖ ^ 2) -
        Real.exp (-Real.pi * t * ‖w - y₂‖ ^ 2) + Real.exp (-Real.pi * t * ‖w - z‖ ^ 2) =
      ∫ u in Set.Icc (0 : ℝ) 1, ∫ v in Set.Icc (0 : ℝ) 1,
        (2 * Real.pi * t * @inner ℝ _ _ (w - y₁) (z - y₂) -
          4 * Real.pi ^ 2 * t ^ 2 *
            @inner ℝ _ _ (w - y₁) ((y₁ + u • (w - y₁)) - (y₂ + v • (z - y₂))) *
            @inner ℝ _ _ (z - y₂) ((y₁ + u • (w - y₁)) - (y₂ + v • (z - y₂)))) *
          Real.exp (-Real.pi * t * ‖(y₁ + u • (w - y₁)) - (y₂ + v • (z - y₂))‖ ^ 2)) ∧
    (∀ (d m : ℕ) (Λ : UnitLattice d) (M : HomogeneousManifold d m),
      IsMagicLattice d Λ → GaussianUniversalOptimality Λ →
      Tendsto
        (fun N : ℕ =>
          (optRieszEnergy M.carrier (d : ℝ) N -
            (unitBallVol d / M.vol) * (N : ℝ) ^ 2 * Real.log (N : ℝ)) / (N : ℝ) ^ 2)
        atTop
        (nhds (criticalEnergyConst M.volMeasure M.basePoint M.vol Λ)) ∧
      (∀ s : ℝ, (d : ℝ) < s →
        Tendsto
          (fun N : ℕ =>
            optRieszEnergy M.carrier s N /
              (M.vol ^ (-s / (d : ℝ)) * (N : ℝ) ^ (1 + s / (d : ℝ))))
          atTop
          (nhds (Λ.epsteinZeta s)))) ∧
    (unitBallVol 2 = Real.pi ∧
      unitBallVol 2 / (4 * Real.pi) = 1 / 4 ∧
      ∀ s : ℝ, 0 < s → s < 2 →
        (1 / 2 : ℝ) * ∫ t in Set.Icc (-1 : ℝ) 1, (Real.sqrt (2 * (1 - t))) ^ (-s) =
          (2 : ℝ) ^ (1 - s) / (2 - s)) :=
  ⟨fun _ _ y₁ y₂ w z _ => mixed_hessian_double_diff y₁ y₂ w z,
   fun _ _ Λ M hmag huo =>
     ⟨critical_asymptotic Λ M hmag huo, fun _ hs => hypersingular_asymptotic Λ M hmag huo hs⟩,
   s2_specialization⟩

end SphericalCrystallization
