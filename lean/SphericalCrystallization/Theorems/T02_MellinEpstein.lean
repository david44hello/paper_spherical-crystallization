-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SphericalCrystallization.Theorems.T02_LatticePoisson

@[expose] public section

namespace SphericalCrystallization

open scoped BigOperators Topology ENNReal Matrix Classical
open MeasureTheory Filter

/-! ### Part 1: Measure, Scaling, and Change-of-Variables Helpers -/

/-- Total measure of `Set.univ` under `M.volMeasure` equals `ENNReal.ofReal M.vol`. -/
lemma volMeasure_univ_eq {d m : ℕ} (M : HomogeneousManifold d m) :
    M.volMeasure Set.univ = ENNReal.ofReal M.vol := by
  rw [← Set.union_compl_self M.carrier,
    measure_union disjoint_compl_right M.isCompact.measurableSet.compl,
    M.vol_eq, M.vol_compl_zero, add_zero]

/-- Constant integral with respect to `M.volMeasure`. -/
lemma integral_const_volMeasure {d m : ℕ} (M : HomogeneousManifold d m) (c : ℝ) :
    (∫ _ : Euc m, c ∂M.volMeasure) = M.vol * c := by
  rw [integral_const, smul_eq_mul, measureReal_def, volMeasure_univ_eq M,
    ENNReal.toReal_ofReal M.vol_pos.le]

/-- Every singleton has zero `volMeasure` on a `HomogeneousManifold d m` with `1 ≤ d`. -/
lemma volMeasure_singleton_zero {d m : ℕ} (M : HomogeneousManifold d m) (hd : 1 ≤ d)
    (x : Euc m) : M.volMeasure {x} = 0 := by
  have : IsFiniteMeasure M.volMeasure := M.isFiniteMeasure
  have hfin : M.volMeasure {x} ≠ ⊤ := measure_ne_top M.volMeasure {x}
  have htoReal : (M.volMeasure {x}).toReal = 0 := by
    have hle : ∀ r : ℝ, 0 < r → (M.volMeasure {x}).toReal ≤ M.ahlforsUpperConst * r ^ d := by
      intro r hr
      have hsub : {x} ⊆ (M.carrier ∩ Metric.ball x r) ∪ M.carrierᶜ := by
        intro y hy
        simp only [Set.mem_singleton_iff] at hy
        by_cases hx : x ∈ M.carrier
        · exact Or.inl ⟨hy ▸ hx, hy ▸ Metric.mem_ball_self hr⟩
        · exact Or.inr (hy ▸ hx)
      have hm : M.volMeasure {x} ≤ M.volMeasure (M.carrier ∩ Metric.ball x r) := by
        calc M.volMeasure {x}
            ≤ M.volMeasure ((M.carrier ∩ Metric.ball x r) ∪ M.carrierᶜ) := measure_mono hsub
          _ ≤ M.volMeasure (M.carrier ∩ Metric.ball x r) + M.volMeasure M.carrierᶜ :=
              measure_union_le _ _
          _ = M.volMeasure (M.carrier ∩ Metric.ball x r) := by rw [M.vol_compl_zero, add_zero]
      exact le_trans (ENNReal.toReal_mono (measure_ne_top _ _) hm) (M.ahlfors_upper x r hr)
    have hlim : Tendsto (fun n : ℕ => M.ahlforsUpperConst * (1 / ((n : ℝ) + 1)) ^ d) atTop (nhds 0) := by
      have h1 : Tendsto (fun n : ℕ => (1 / ((n : ℝ) + 1)) ^ d) atTop (nhds (0 ^ d)) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.pow d
      rw [zero_pow (by omega : d ≠ 0)] at h1
      simpa using h1.const_mul M.ahlforsUpperConst
    have hle0 : (M.volMeasure {x}).toReal ≤ 0 :=
      le_of_tendsto_of_tendsto' tendsto_const_nhds hlim
        (fun n => hle (1 / ((n : ℝ) + 1)) (by positivity))
    exact le_antisymm hle0 ENNReal.toReal_nonneg
  rw [ENNReal.toReal_eq_zero_iff] at htoReal
  exact htoReal.resolve_right hfin

/-- `M.probMeasure` is a probability measure on `Euc m`. -/
lemma probMeasure_isProbabilityMeasure {d m : ℕ} (M : HomogeneousManifold d m) :
    IsProbabilityMeasure M.probMeasure := by
  constructor
  rw [HomogeneousManifold.probMeasure, Measure.smul_apply, smul_eq_mul, volMeasure_univ_eq M]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr M.vol_pos).ne' ENNReal.ofReal_ne_top

/-- `M.probMeasure M.carrierᶜ = 0`. -/
lemma probMeasure_compl_zero {d m : ℕ} (M : HomogeneousManifold d m) :
    M.probMeasure M.carrierᶜ = 0 := by
  rw [HomogeneousManifold.probMeasure, Measure.smul_apply, M.vol_compl_zero, smul_zero]

/-- Integral with respect to `M.probMeasure` equals `M.vol⁻¹ * ∫ ..., ∂M.volMeasure`. -/
lemma integral_probMeasure {d m : ℕ} (M : HomogeneousManifold d m) (f : Euc m → ℝ) :
    ∫ x, f x ∂M.probMeasure = M.vol⁻¹ * ∫ x, f x ∂M.volMeasure := by
  rw [HomogeneousManifold.probMeasure, integral_smul_measure, smul_eq_mul,
    ENNReal.toReal_inv, ENNReal.toReal_ofReal M.vol_pos.le]

/-- Diameter bound on compact `M.carrier`. -/
lemma manifold_diameter {d m : ℕ} (M : HomogeneousManifold d m) :
    ∃ D : ℝ, 0 < D ∧ ∀ x ∈ M.carrier, ∀ y ∈ M.carrier, ‖x - y‖ ≤ D := by
  obtain ⟨R₀, hR₀⟩ := M.isCompact.isBounded.subset_closedBall (0 : Euc m)
  refine ⟨max (2 * R₀) 1, by positivity, fun x hx y hy => ?_⟩
  have hx' : ‖x‖ ≤ R₀ := by simpa using hR₀ hx
  have hy' : ‖y‖ ≤ R₀ := by simpa using hR₀ hy
  calc ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
    _ ≤ 2 * R₀ := by linarith
    _ ≤ max (2 * R₀) 1 := le_max_left _ _

/-- Elementary bound `exp(-π u ‖v‖^2) ≤ 1` for `u ≥ 0`. -/
lemma exp_neg_pi_mul_sq_le_one {m : ℕ} {u : ℝ} (hu : 0 ≤ u) (v : Euc m) :
    Real.exp (-Real.pi * u * ‖v‖ ^ 2) ≤ 1 := by
  have hnn : 0 ≤ Real.pi * u * ‖v‖ ^ 2 := by positivity
  exact Real.exp_le_one_iff.mpr (by linarith)

/-- Integrability of `y ↦ exp(-π u ‖x - y‖^2)` with respect to `M.volMeasure` for `u ≥ 0`. -/
lemma integrable_exp_volMeasure {d m : ℕ} (M : HomogeneousManifold d m) (x : Euc m)
    {u : ℝ} (hu : 0 ≤ u) :
    Integrable (fun y => Real.exp (-Real.pi * u * ‖x - y‖ ^ 2)) M.volMeasure := by
  have : IsFiniteMeasure M.volMeasure := M.isFiniteMeasure
  refine Integrable.mono' (integrable_const (1 : ℝ)) (by fun_prop) (Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact exp_neg_pi_mul_sq_le_one hu (x - y)

/-- Continuity of `rowIntegral M.volMeasure M.basePoint` on `Set.Ioi 0`. -/
lemma rowIntegral_continuousOn {d m : ℕ} (M : HomogeneousManifold d m) :
    ContinuousOn (rowIntegral M.volMeasure M.basePoint) (Set.Ioi (0 : ℝ)) := by
  have : IsFiniteMeasure M.volMeasure := M.isFiniteMeasure
  intro u hu
  refine continuousWithinAt_of_dominated (bound := fun _ : Euc m => (1 : ℝ)) ?_ ?_
    (integrable_const (1 : ℝ)) ?_
  · exact Eventually.of_forall fun _ => by fun_prop
  · filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hu)] with v hv
    exact Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact exp_neg_pi_mul_sq_le_one (le_of_lt hv) (M.basePoint - y)
  · exact Eventually.of_forall fun y => Continuous.continuousWithinAt (by fun_prop)

/-- Change of variables `u = a * t` on `Set.Ioi 0` for `a > 0`. -/
lemma integrableOn_Ioi_comp_mul_left {f : ℝ → ℝ} {a : ℝ} (ha : 0 < a)
    (hf : IntegrableOn f (Set.Ioi 0) volume) :
    IntegrableOn (fun t : ℝ => f (a * t)) (Set.Ioi 0) volume ∧
    (∫ t in Set.Ioi (0 : ℝ), f (a * t)) = a⁻¹ * ∫ u in Set.Ioi (0 : ℝ), f u := by
  have hind : Integrable (Set.indicator (Set.Ioi 0) f) volume :=
    (integrable_indicator_iff measurableSet_Ioi).mpr hf
  have hcomp := hind.comp_mul_left' ha.ne'
  have hint : IntegrableOn (fun t : ℝ => f (a * t)) (Set.Ioi 0) volume := by
    rw [← integrable_indicator_iff measurableSet_Ioi]
    refine hcomp.congr (Filter.Eventually.of_forall fun t => ?_)
    dsimp only
    by_cases ht : t ∈ Set.Ioi (0 : ℝ)
    · have hat : a * t ∈ Set.Ioi (0 : ℝ) := mul_pos ha ht
      rw [Set.indicator_of_mem ht, Set.indicator_of_mem hat]
    · have hat : a * t ∉ Set.Ioi (0 : ℝ) := fun h => ht (pos_of_mul_pos_right h ha.le)
      rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem hat]
  refine ⟨hint, ?_⟩
  have h := integral_comp_mul_left_Ioi f 0 ha
  simpa [mul_zero, smul_eq_mul] using h

/-- Change of variables `u = a * t` on `Set.Ioc 0 b` (`a > 0`, `b ≥ 0`). -/
lemma integral_Ioc_comp_mul_left {f : ℝ → ℝ} {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    (∫ t in Set.Ioc (0 : ℝ) b, f (a * t)) = a⁻¹ * ∫ u in Set.Ioc (0 : ℝ) (a * b), f u := by
  rw [← intervalIntegral.integral_of_le hb, ← intervalIntegral.integral_of_le (mul_nonneg ha.le hb)]
  have h := intervalIntegral.integral_comp_mul_left f (a := (0 : ℝ)) (b := b) ha.ne'
  simpa [mul_zero, smul_eq_mul] using h

/-- Exact power integral on `Set.Ioc 0 1`: for `α > -1`, `∫ t in Ioc 0 1, t^α = 1 / (α + 1)`. -/
lemma integral_Ioc_zero_one_rpow {α : ℝ} (hα : -1 < α) :
    IntegrableOn (fun t : ℝ => t ^ α) (Set.Ioc 0 1) volume ∧
    (∫ t in Set.Ioc (0 : ℝ) 1, t ^ α) = 1 / (α + 1) := by
  have hint : IntegrableOn (fun t : ℝ => t ^ α) (Set.Ioc 0 1) volume :=
    (intervalIntegral.intervalIntegrable_rpow' hα).1
  refine ⟨hint, ?_⟩
  rw [← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1),
    integral_rpow (Or.inl hα)]
  have hne : α + 1 ≠ 0 := by linarith
  rw [Real.one_rpow, Real.zero_rpow hne, sub_zero]

/-- Exact power integral on `Set.Ioi 1`: for `α < -1`, `∫ t in Ioi 1, t^α = -1 / (α + 1)`. -/
lemma integral_Ioi_one_rpow {α : ℝ} (hα : α < -1) :
    IntegrableOn (fun t : ℝ => t ^ α) (Set.Ioi 1) volume ∧
    (∫ t in Set.Ioi (1 : ℝ), t ^ α) = -1 / (α + 1) := by
  have hint : IntegrableOn (fun t : ℝ => t ^ α) (Set.Ioi 1) volume :=
    integrableOn_Ioi_rpow_of_lt hα zero_lt_one
  refine ⟨hint, ?_⟩
  rw [integral_Ioi_rpow_of_lt hα zero_lt_one, Real.one_rpow]

/-- Change of variables `t = u⁻¹` from `Set.Ioc 0 1` to `Set.Ioi 1`. -/
lemma integral_Ioc_zero_one_inv {f : ℝ → ℝ}
    (hf : IntegrableOn (fun u : ℝ => u ^ (-2 : ℝ) * f u) (Set.Ioi 1) volume) :
    IntegrableOn (fun t : ℝ => f t⁻¹) (Set.Ioc 0 1) volume ∧
    (∫ t in Set.Ioc (0 : ℝ) 1, f t⁻¹) = ∫ u in Set.Ioi (1 : ℝ), u ^ (-2 : ℝ) * f u := by
  have hg_img : (fun u : ℝ => u⁻¹) '' Set.Ioi (1 : ℝ) = Set.Ioo (0 : ℝ) 1 := by
    ext t
    simp only [Set.mem_image, Set.mem_Ioi, Set.mem_Ioo]
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨inv_pos.mpr (lt_trans zero_lt_one hu), inv_lt_one_of_one_lt₀ hu⟩
    · rintro ⟨ht0, ht1⟩
      exact ⟨t⁻¹, (one_lt_inv₀ ht0).mpr ht1, inv_inv t⟩
  have hg_inj : Set.InjOn (fun u : ℝ => u⁻¹) (Set.Ioi (1 : ℝ)) :=
    fun _ _ _ _ h => inv_injective h
  have hg_deriv : ∀ u ∈ Set.Ioi (1 : ℝ),
      HasDerivWithinAt (fun x : ℝ => x⁻¹) (-(u ^ 2)⁻¹) (Set.Ioi (1 : ℝ)) u := fun u hu =>
    (hasDerivAt_inv (lt_trans zero_lt_one hu).ne').hasDerivWithinAt
  have habs : ∀ u ∈ Set.Ioi (1 : ℝ), |-(u ^ 2)⁻¹| * f u = u ^ (-2 : ℝ) * f u := by
    intro u hu
    have hu0 : 0 < u := lt_trans zero_lt_one hu
    rw [abs_neg, abs_of_pos (inv_pos.mpr (sq_pos_of_pos hu0))]
    congr 1
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hu0.le, Real.rpow_natCast]
  have hf' : IntegrableOn (fun u : ℝ => |-(u ^ 2)⁻¹| • f (u⁻¹)⁻¹) (Set.Ioi 1) volume := by
    refine hf.congr_fun (fun u hu => ?_) measurableSet_Ioi
    rw [inv_inv, smul_eq_mul, habs u hu]
  have hint_oo : IntegrableOn (fun t : ℝ => f t⁻¹) (Set.Ioo 0 1) volume := by
    rw [← hg_img]
    exact (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
      hg_deriv hg_inj (g := fun t : ℝ => f t⁻¹)).mpr hf'
  have hint_oc : IntegrableOn (fun t : ℝ => f t⁻¹) (Set.Ioc 0 1) volume := by
    rw [IntegrableOn, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact hint_oo
  refine ⟨hint_oc, ?_⟩
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← hg_img,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hg_deriv hg_inj]
  refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
  rw [inv_inv, smul_eq_mul, habs u hu]

/-- Key algebraic identities for `microScale A d N = (N / A)^(1/d)`. -/
lemma microScale_pos {A : ℝ} {d N : ℕ} (hA : 0 < A) (hN : 0 < N) :
    0 < microScale A d N := by
  unfold microScale
  have hN' : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  exact Real.rpow_pos_of_pos (div_pos hN' hA) _

lemma microScale_rpow_d {A : ℝ} {d N : ℕ} (hA : 0 < A) (hd : 0 < d) (hN : 0 < N) :
    (microScale A d N) ^ (d : ℝ) = (N : ℝ) / A := by
  unfold microScale
  have hN' : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hd' : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  rw [← Real.rpow_mul (div_pos hN' hA).le, one_div_mul_cancel hd', Real.rpow_one]

lemma microScale_rpow {A : ℝ} {d N : ℕ} (hA : 0 < A) (hN : 0 < N) (s : ℝ) :
    (microScale A d N) ^ s = A ^ (-s / (d : ℝ)) * (N : ℝ) ^ (s / (d : ℝ)) := by
  unfold microScale
  have hN' : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [← Real.rpow_mul (div_pos hN' hA).le, one_div_mul_eq_div,
    Real.div_rpow hN'.le hA.le, div_eq_mul_inv, mul_comm, ← Real.rpow_neg hA.le]
  congr 2; ring

lemma microScale_mul_rpow_neg {A : ℝ} {d N : ℕ} (hA : 0 < A) (hN : 0 < N) (s : ℝ) :
    (N : ℝ) * (microScale A d N) ^ s = A ^ (-s / (d : ℝ)) * (N : ℝ) ^ (1 + s / (d : ℝ)) := by
  have hN' : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [microScale_rpow hA hN s, Real.rpow_add hN', Real.rpow_one]
  ring

/-- `gaussH A d X.1 t - 1` equals the off-diagonal average of `exp(-π t (R * ‖X_i - X_j‖)^2)`. -/
lemma gaussH_sub_one {m N : ℕ} (A : ℝ) (d : ℕ) (x : Fin N → Euc m) (t : ℝ) (hN : 0 < N) :
    gaussH A d x t - 1 =
      (1 / (N : ℝ)) * ∑ i : Fin N, ∑ j : Fin N,
        if i = j then (0 : ℝ) else Real.exp (-Real.pi * t * (microScale A d N * ‖x i - x j‖) ^ 2) := by
  unfold gaussH
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hdiag : ∀ i : Fin N,
      (∑ j : Fin N, Real.exp (-Real.pi * t * (microScale A d N * ‖x i - x j‖) ^ 2)) =
        1 + ∑ j : Fin N, if i = j then (0 : ℝ)
          else Real.exp (-Real.pi * t * (microScale A d N * ‖x i - x j‖) ^ 2) := by
    intro i
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hself : Real.exp (-Real.pi * t * (microScale A d N * ‖x i - x i‖) ^ 2) = 1 := by simp
    rw [hself]
    congr 1
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    simp only [↓reduceIte, zero_add]
    refine Finset.sum_congr rfl fun j hj => ?_
    exact (ite_eq_right_iff.mpr fun h => False.elim (Finset.ne_of_mem_erase hj h.symm)).symm
  simp_rw [hdiag, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]
  field_simp [hN']
  ring

/-- `N - gaussH A d X.1 t` equals `(1/N) ∑_{i, j} (1 - exp(-π t (R * ‖X_i - X_j‖)^2))`. -/
lemma sub_gaussH {m N : ℕ} (A : ℝ) (d : ℕ) (x : Fin N → Euc m) (t : ℝ) (hN : 0 < N) :
    (N : ℝ) - gaussH A d x t =
      (1 / (N : ℝ)) * ∑ i : Fin N, ∑ j : Fin N,
        (1 - Real.exp (-Real.pi * t * (microScale A d N * ‖x i - x j‖) ^ 2)) := by
  unfold gaussH
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  simp_rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]
  field_simp [hN']

/-! ### Part 2: Exact Manifold Mellin Identities (All 5 Regimes) -/

/-- `rieszEnergy s X.1` positive Mellin identity for ALL `s > 0` (`q = s / 2 > 0`). -/
lemma rieszEnergy_mellin_pos {d m N : ℕ} (M : HomogeneousManifold d m) (X : Config M.carrier N)
    (hN : 2 ≤ N) {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun t : ℝ => t ^ (s / 2 - 1) * (gaussH M.vol d X.1 t - 1)) (Set.Ioi 0) volume ∧
    rieszEnergy s X.1 =
      M.vol ^ (-s / (d : ℝ)) * (N : ℝ) ^ (1 + s / (d : ℝ)) * mellinK (s / 2) *
        ∫ t in Set.Ioi (0 : ℝ), t ^ (s / 2 - 1) * (gaussH M.vol d X.1 t - 1) := by
  have hN_pos : 0 < N := by omega
  have hR_pos : 0 < microScale M.vol d N := microScale_pos M.vol_pos hN_pos
  have hq : 0 < s / 2 := by linarith
  let R : ℝ := microScale M.vol d N
  let term : Fin N → Fin N → ℝ → ℝ := fun i j t =>
    if i = j then 0 else t ^ (s / 2 - 1) * Real.exp (-Real.pi * t * (R * ‖X.1 i - X.1 j‖) ^ 2)
  have hterm_int : ∀ i j : Fin N, IntegrableOn (term i j) (Set.Ioi 0) volume := by
    intro i j
    dsimp only [term]
    by_cases hij : i = j
    · simp [hij]
    · simp only [hij, ↓reduceIte]
      have hdist : 0 < ‖X.1 i - X.1 j‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h => hij (X.2.2 h))
      exact (mellin_rpow_pos hq (mul_pos hR_pos hdist)).1
  have hsum_eq : ∀ t : ℝ,
      t ^ (s / 2 - 1) * (gaussH M.vol d X.1 t - 1) =
        (1 / (N : ℝ)) * ∑ i : Fin N, ∑ j : Fin N, term i j t := by
    intro t
    rw [gaussH_sub_one M.vol d X.1 t hN_pos, ← mul_assoc, mul_comm (t ^ (s / 2 - 1)), mul_assoc,
      Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [term, R]
    split_ifs <;> simp
  have hsum_int : IntegrableOn (fun t : ℝ => (1 / (N : ℝ)) * ∑ i : Fin N, ∑ j : Fin N, term i j t)
      (Set.Ioi 0) volume :=
    (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hterm_int i j).const_mul _
  have hint : IntegrableOn (fun t : ℝ => t ^ (s / 2 - 1) * (gaussH M.vol d X.1 t - 1))
      (Set.Ioi 0) volume :=
    hsum_int.congr_fun (fun t _ => (hsum_eq t).symm) measurableSet_Ioi
  refine ⟨hint, ?_⟩
  have hint_eq :
      (∫ t in Set.Ioi (0 : ℝ), t ^ (s / 2 - 1) * (gaussH M.vol d X.1 t - 1)) =
        (1 / (N : ℝ)) * ∑ i : Fin N, ∑ j : Fin N, ∫ t in Set.Ioi (0 : ℝ), term i j t := by
    calc (∫ t in Set.Ioi (0 : ℝ), t ^ (s / 2 - 1) * (gaussH M.vol d X.1 t - 1))
        = ∫ t in Set.Ioi (0 : ℝ), (1 / (N : ℝ)) * ∑ i : Fin N, ∑ j : Fin N, term i j t :=
          setIntegral_congr_fun measurableSet_Ioi fun t _ => hsum_eq t
      _ = (1 / (N : ℝ)) * ∫ t in Set.Ioi (0 : ℝ), ∑ i : Fin N, ∑ j : Fin N, term i j t :=
          integral_const_mul _ _
      _ = (1 / (N : ℝ)) * ∑ i : Fin N, ∫ t in Set.Ioi (0 : ℝ), ∑ j : Fin N, term i j t := by
          congr 1
          exact integral_finsetSum _ fun i _ =>
            integrable_finsetSum _ fun j _ => hterm_int i j
      _ = (1 / (N : ℝ)) * ∑ i : Fin N, ∑ j : Fin N, ∫ t in Set.Ioi (0 : ℝ), term i j t := by
          congr 1; refine Finset.sum_congr rfl fun i _ => ?_
          exact integral_finsetSum _ fun j _ => hterm_int i j
  rw [hint_eq, ← microScale_mul_rpow_neg M.vol_pos hN_pos s]
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
  have hpre : (N : ℝ) * R ^ s * mellinK (s / 2) * ((1 / (N : ℝ)) *
      ∑ i : Fin N, ∑ j : Fin N, ∫ t in Set.Ioi (0 : ℝ), term i j t) =
      ∑ i : Fin N, ∑ j : Fin N, R ^ s * (mellinK (s / 2) * ∫ t in Set.Ioi (0 : ℝ), term i j t) := by
    rw [show (N : ℝ) * R ^ s * mellinK (s / 2) * ((1 / (N : ℝ)) *
          ∑ i : Fin N, ∑ j : Fin N, ∫ t in Set.Ioi (0 : ℝ), term i j t) =
        (R ^ s * mellinK (s / 2)) *
          ∑ i : Fin N, ∑ j : Fin N, ∫ t in Set.Ioi (0 : ℝ), term i j t by
      field_simp [hN_ne]]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hpre]
  unfold rieszEnergy
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  dsimp only [term]
  by_cases hij : i = j
  · simp [hij]
  · simp only [hij, ↓reduceIte]
    have hdist : 0 < ‖X.1 i - X.1 j‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h => hij (X.2.2 h))
    have hm := (mellin_rpow_pos hq (mul_pos hR_pos hdist)).2
    have h2q : -2 * (s / 2) = -s := by ring
    rw [h2q] at hm
    rw [← hm, Real.mul_rpow hR_pos.le hdist.le, ← mul_assoc,
      ← Real.rpow_add hR_pos, add_neg_cancel, Real.rpow_zero, one_mul]

/-- Exact Mellin representation of `contRieszEnergy M.probMeasure s` for `0 < s < d`. -/
lemma contRieszEnergy_mellin_subcrit {d m : ℕ} (M : HomogeneousManifold d m) (hd : 2 ≤ d)
    {s : ℝ} (hs0 : 0 < s) (hsd : s < (d : ℝ)) :
    IntegrableOn (fun u : ℝ => u ^ (s / 2 - 1) * rowIntegral M.volMeasure M.basePoint u)
      (Set.Ioi 0) volume ∧
    contRieszEnergy M.probMeasure s =
      (mellinK (s / 2) / M.vol) *
        ∫ u in Set.Ioi (0 : ℝ), u ^ (s / 2 - 1) * rowIntegral M.volMeasure M.basePoint u := by
  have : IsFiniteMeasure M.volMeasure := M.isFiniteMeasure
  have hq0 : 0 < s / 2 := by linarith
  obtain ⟨C₀, hC₀, hC₀_le, _⟩ := (t01_charts_row_integral_and_bochner.2.2.1 d m M hd).2.1
  have hb_meas : AEStronglyMeasurable (rowIntegral M.volMeasure M.basePoint)
      (volume.restrict (Set.Ioi (0 : ℝ))) :=
    (rowIntegral_continuousOn M).aestronglyMeasurable measurableSet_Ioi
  have hint_01 : IntegrableOn
      (fun u : ℝ => u ^ (s / 2 - 1) * rowIntegral M.volMeasure M.basePoint u)
      (Set.Ioc 0 1) volume := by
    have hdom : IntegrableOn (fun u : ℝ => C₀ * u ^ (s / 2 - 1)) (Set.Ioc 0 1) volume :=
      (integral_Ioc_zero_one_rpow (by linarith : -1 < s / 2 - 1)).1.const_mul C₀
    refine Integrable.mono' hdom
      (((continuousOn_id.rpow_const fun _ ht => Or.inl ht.1.ne').aestronglyMeasurable
        measurableSet_Ioc).mul
        (hb_meas.mono_measure (Measure.restrict_mono Set.Ioc_subset_Ioi_self le_rfl))) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have hb_nn : 0 ≤ rowIntegral M.volMeasure M.basePoint u :=
      integral_nonneg fun _ => Real.exp_nonneg _
    have hb_le : rowIntegral M.volMeasure M.basePoint u ≤ C₀ := by
      have h1 := hC₀_le u hu.1
      have h2 : C₀ * min 1 (u ^ (-(d : ℝ) / 2)) ≤ C₀ * 1 :=
        mul_le_mul_of_nonneg_left (min_le_left _ _) hC₀.le
      linarith
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hu.1.le _) hb_nn), mul_comm]
    exact mul_le_mul_of_nonneg_right hb_le (Real.rpow_nonneg hu.1.le _)
  have hint_1i : IntegrableOn
      (fun u : ℝ => u ^ (s / 2 - 1) * rowIntegral M.volMeasure M.basePoint u)
      (Set.Ioi 1) volume := by
    have hdom : IntegrableOn (fun u : ℝ => C₀ * u ^ (s / 2 - (d : ℝ) / 2 - 1)) (Set.Ioi 1) volume :=
      (integral_Ioi_one_rpow (by linarith : s / 2 - (d : ℝ) / 2 - 1 < -1)).1.const_mul C₀
    refine Integrable.mono' hdom
      (((continuousOn_id.rpow_const fun _ ht => Or.inl (lt_trans zero_lt_one ht).ne').aestronglyMeasurable
        measurableSet_Ioi).mul
        (hb_meas.mono_measure (Measure.restrict_mono (Set.Ioi_subset_Ioi zero_le_one) le_rfl))) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu0 : 0 < u := lt_trans zero_lt_one hu
    have hb_nn : 0 ≤ rowIntegral M.volMeasure M.basePoint u :=
      integral_nonneg fun _ => Real.exp_nonneg _
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hu0.le _) hb_nn)]
    have hle : rowIntegral M.volMeasure M.basePoint u ≤ C₀ * u ^ (-(d : ℝ) / 2) :=
      le_trans (hC₀_le u hu0) (mul_le_mul_of_nonneg_left (min_le_right _ _) hC₀.le)
    calc u ^ (s / 2 - 1) * rowIntegral M.volMeasure M.basePoint u
        ≤ u ^ (s / 2 - 1) * (C₀ * u ^ (-(d : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg hu0.le _)
      _ = C₀ * (u ^ (s / 2 - 1) * u ^ (-(d : ℝ) / 2)) := by ring
      _ = C₀ * u ^ (s / 2 - (d : ℝ) / 2 - 1) := by
          rw [← Real.rpow_add hu0]; congr 2; ring
  have hint_all : IntegrableOn
      (fun u : ℝ => u ^ (s / 2 - 1) * rowIntegral M.volMeasure M.basePoint u)
      (Set.Ioi 0) volume := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1)]
    exact hint_01.union hint_1i
  refine ⟨hint_all, ?_⟩
  have hK_pos : 0 < mellinK (s / 2) :=
    div_pos (Real.rpow_pos_of_pos Real.pi_pos _) (Real.Gamma_pos_of_pos hq0)
  have hinner : ∀ x ∈ M.carrier,
      ∫ y, ‖x - y‖ ^ (-s) ∂M.volMeasure =
        mellinK (s / 2) *
          ∫ u in Set.Ioi (0 : ℝ), u ^ (s / 2 - 1) * rowIntegral M.volMeasure M.basePoint u := by
    intro x hx
    have hI_eq : ∫ u in Set.Ioi (0 : ℝ), u ^ (s / 2 - 1) * rowIntegral M.volMeasure x u =
        ∫ u in Set.Ioi (0 : ℝ), u ^ (s / 2 - 1) * rowIntegral M.volMeasure M.basePoint u :=
      setIntegral_congr_fun measurableSet_Ioi fun u _ => by rw [rowIntegral_eq_basePoint M hx u]
    rw [← hI_eq]
    have hnn_int : ∀ u ∈ Set.Ioi (0 : ℝ),
        0 ≤ u ^ (s / 2 - 1) * rowIntegral M.volMeasure x u := fun u hu =>
      mul_nonneg (Real.rpow_nonneg hu.le _) (integral_nonneg fun _ => Real.exp_nonneg _)
    let f2 : Euc m → ℝ → ℝ≥0∞ := fun y u =>
      ENNReal.ofReal (u ^ (s / 2 - 1) * Real.exp (-Real.pi * u * ‖x - y‖ ^ 2))
    have hF_meas : Measurable (Function.uncurry f2) := by
      dsimp only [Function.uncurry, f2]; fun_prop
    have hswap := lintegral_lintegral_swap hF_meas.aemeasurable (μ := M.volMeasure)
      (ν := volume.restrict (Set.Ioi (0 : ℝ)))
    have hRHS :
        (∫⁻ u in Set.Ioi (0 : ℝ), ∫⁻ y, f2 y u ∂M.volMeasure) =
          ENNReal.ofReal (∫ u in Set.Ioi (0 : ℝ), u ^ (s / 2 - 1) * rowIntegral M.volMeasure x u) := by
      have hinner_u : ∀ u ∈ Set.Ioi (0 : ℝ),
          (∫⁻ y, f2 y u ∂M.volMeasure) =
            ENNReal.ofReal (u ^ (s / 2 - 1) * rowIntegral M.volMeasure x u) := by
        intro u hu
        dsimp only [f2]
        have hint_y : Integrable (fun y => u ^ (s / 2 - 1) * Real.exp (-Real.pi * u * ‖x - y‖ ^ 2))
            M.volMeasure := (integrable_exp_volMeasure M x hu.le).const_mul _
        rw [← ofReal_integral_eq_lintegral_ofReal hint_y
          (Eventually.of_forall fun y => mul_nonneg (Real.rpow_nonneg hu.le _) (Real.exp_nonneg _)),
          integral_const_mul]
        rfl
      rw [setLIntegral_congr_fun measurableSet_Ioi hinner_u]
      have hint_x : IntegrableOn (fun u : ℝ => u ^ (s / 2 - 1) * rowIntegral M.volMeasure x u)
          (Set.Ioi 0) volume :=
        hint_all.congr_fun (fun u _ => by rw [rowIntegral_eq_basePoint M hx u]) measurableSet_Ioi
      rw [← ofReal_integral_eq_lintegral_ofReal hint_x
        (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu; exact hnn_int u hu)]
    have hLHS :
        (∫⁻ y, (∫⁻ u in Set.Ioi (0 : ℝ), f2 y u) ∂M.volMeasure) =
          ENNReal.ofReal ((mellinK (s / 2))⁻¹ * ∫ y, ‖x - y‖ ^ (-s) ∂M.volMeasure) := by
      have hae : ∀ᵐ y ∂M.volMeasure,
          (∫⁻ u in Set.Ioi (0 : ℝ), f2 y u) =
            ENNReal.ofReal ((mellinK (s / 2))⁻¹ * ‖x - y‖ ^ (-s)) := by
        have hne : ∀ᵐ y ∂M.volMeasure, y ≠ x := by
          rw [ae_iff]; simpa using volMeasure_singleton_zero M (by omega) x
        filter_upwards [hne] with y hy
        have hdist : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hy.symm)
        have hm := mellin_rpow_pos hq0 hdist
        dsimp only [f2]
        rw [← ofReal_integral_eq_lintegral_ofReal hm.1
          (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
              exact mul_nonneg (Real.rpow_nonneg hu.le _) (Real.exp_nonneg _))]
        congr 1
        have h2q : -2 * (s / 2) = -s := by ring
        rw [h2q] at hm
        rw [hm.2, inv_mul_cancel_left₀ hK_pos.ne']
      rw [lintegral_congr_ae hae]
      have hfin : (∫⁻ y, ENNReal.ofReal ((mellinK (s / 2))⁻¹ * ‖x - y‖ ^ (-s)) ∂M.volMeasure) ≠ ⊤ := by
        rw [← lintegral_congr_ae hae, hswap, hRHS]
        exact ENNReal.ofReal_ne_top
      have hint_y : Integrable (fun y => (mellinK (s / 2))⁻¹ * ‖x - y‖ ^ (-s)) M.volMeasure := by
        have hmeas_y : Measurable (fun y : Euc m => (mellinK (s / 2))⁻¹ * ‖x - y‖ ^ (-s)) := by fun_prop
        refine ⟨hmeas_y.aestronglyMeasurable, ?_⟩
        rw [HasFiniteIntegral]
        have heq_en : (∫⁻ y, ‖(mellinK (s / 2))⁻¹ * ‖x - y‖ ^ (-s)‖ₑ ∂M.volMeasure) =
            ∫⁻ y, ENNReal.ofReal ((mellinK (s / 2))⁻¹ * ‖x - y‖ ^ (-s)) ∂M.volMeasure := by
          congr 1; ext y
          rw [Real.enorm_eq_ofReal (mul_nonneg (inv_nonneg.mpr hK_pos.le)
            (Real.rpow_nonneg (norm_nonneg _) _))]
        rw [heq_en]
        exact lt_top_iff_ne_top.mpr hfin
      rw [← ofReal_integral_eq_lintegral_ofReal hint_y
        (Eventually.of_forall fun y => mul_nonneg (inv_nonneg.mpr hK_pos.le)
          (Real.rpow_nonneg (norm_nonneg _) _)), integral_const_mul]
    rw [hLHS, hRHS] at hswap
    have hnn1 : 0 ≤ (mellinK (s / 2))⁻¹ * ∫ y, ‖x - y‖ ^ (-s) ∂M.volMeasure :=
      mul_nonneg (inv_nonneg.mpr hK_pos.le)
        (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _)
    have hnn2 : 0 ≤ ∫ u in Set.Ioi (0 : ℝ), u ^ (s / 2 - 1) * rowIntegral M.volMeasure x u :=
      setIntegral_nonneg measurableSet_Ioi hnn_int
    have heq := (ENNReal.ofReal_eq_ofReal_iff hnn1 hnn2).mp hswap
    calc ∫ y, ‖x - y‖ ^ (-s) ∂M.volMeasure
        = mellinK (s / 2) * ((mellinK (s / 2))⁻¹ * ∫ y, ‖x - y‖ ^ (-s) ∂M.volMeasure) := by
          rw [mul_inv_cancel_left₀ hK_pos.ne']
      _ = mellinK (s / 2) * ∫ u in Set.Ioi (0 : ℝ), u ^ (s / 2 - 1) * rowIntegral M.volMeasure x u := by
          rw [heq]
  have : IsProbabilityMeasure M.probMeasure := probMeasure_isProbabilityMeasure M
  unfold contRieszEnergy
  have hae_x : ∀ᵐ x ∂M.probMeasure,
      (∫ y, ‖x - y‖ ^ (-s) ∂M.probMeasure) =
        (mellinK (s / 2) / M.vol) *
          ∫ u in Set.Ioi (0 : ℝ), u ^ (s / 2 - 1) * rowIntegral M.volMeasure M.basePoint u := by
    have hmem : ∀ᵐ x ∂M.probMeasure, x ∈ M.carrier := by rw [ae_iff]; exact probMeasure_compl_zero M
    filter_upwards [hmem] with x hx
    rw [integral_probMeasure, hinner x hx]
    ring
  rw [integral_congr_ae hae_x, integral_const]
  simp [measureReal_def]

/-- Subcritical Mellin identity (`0 < s < d`) for `rieszEnergy s X.1 - contRieszEnergy * N^2`. -/
lemma rieszEnergy_mellin_subcrit {d m N : ℕ} (M : HomogeneousManifold d m) (X : Config M.carrier N)
    (hd : 2 ≤ d) (hN : 2 ≤ N) {s : ℝ} (hs0 : 0 < s) (hsd : s < (d : ℝ)) :
    rieszEnergy s X.1 - contRieszEnergy M.probMeasure s * (N : ℝ) ^ 2 =
      M.vol ^ (-s / (d : ℝ)) * (N : ℝ) ^ (1 + s / (d : ℝ)) * mellinK (s / 2) *
        ∫ t in Set.Ioi (0 : ℝ),
          t ^ (s / 2 - 1) * (gaussD M.volMeasure M.basePoint M.vol d X.1 t - 1) := by
  have hN_pos : 0 < N := by omega
  have hR_pos : 0 < microScale M.vol d N := microScale_pos M.vol_pos hN_pos
  let R : ℝ := microScale M.vol d N
  have hH := rieszEnergy_mellin_pos M X hN hs0
  have hC := contRieszEnergy_mellin_subcrit M hd hs0 hsd
  have hchg := integrableOn_Ioi_comp_mul_left (sq_pos_of_pos hR_pos) hC.1
  have hB_rew : ∀ t : ℝ, 0 < t →
      t ^ (s / 2 - 1) * gaussB M.volMeasure M.basePoint M.vol d N t =
        (N : ℝ) / M.vol * (R ^ 2) ^ (-(s / 2 - 1)) *
          ((R ^ 2 * t) ^ (s / 2 - 1) * rowIntegral M.volMeasure M.basePoint (R ^ 2 * t)) := by
    intro t ht
    unfold gaussB
    rw [Real.mul_rpow (sq_nonneg R) ht.le]
    have hcanc : (R ^ 2) ^ (-(s / 2 - 1)) * (R ^ 2) ^ (s / 2 - 1) = 1 := by
      rw [← Real.rpow_add (sq_pos_of_pos hR_pos), neg_add_cancel, Real.rpow_zero]
    calc t ^ (s / 2 - 1) * ((N : ℝ) / M.vol * rowIntegral M.volMeasure M.basePoint (R ^ 2 * t))
        = (N : ℝ) / M.vol * 1 * (t ^ (s / 2 - 1) * rowIntegral M.volMeasure M.basePoint (R ^ 2 * t)) := by ring
      _ = (N : ℝ) / M.vol * ((R ^ 2) ^ (-(s / 2 - 1)) * (R ^ 2) ^ (s / 2 - 1)) *
            (t ^ (s / 2 - 1) * rowIntegral M.volMeasure M.basePoint (R ^ 2 * t)) := by rw [hcanc]
      _ = (N : ℝ) / M.vol * (R ^ 2) ^ (-(s / 2 - 1)) *
            ((R ^ 2) ^ (s / 2 - 1) * t ^ (s / 2 - 1) * rowIntegral M.volMeasure M.basePoint (R ^ 2 * t)) := by ring
  have hB_int0 : IntegrableOn
      (fun t : ℝ => (N : ℝ) / M.vol * (R ^ 2) ^ (-(s / 2 - 1)) *
        ((R ^ 2 * t) ^ (s / 2 - 1) * rowIntegral M.volMeasure M.basePoint (R ^ 2 * t)))
      (Set.Ioi 0) volume := hchg.1.const_mul _
  have hB_int : IntegrableOn
      (fun t : ℝ => t ^ (s / 2 - 1) * gaussB M.volMeasure M.basePoint M.vol d N t)
      (Set.Ioi 0) volume :=
    hB_int0.congr_fun (fun t ht => (hB_rew t ht).symm) measurableSet_Ioi
  have hB_eq :
      contRieszEnergy M.probMeasure s * (N : ℝ) ^ 2 =
        M.vol ^ (-s / (d : ℝ)) * (N : ℝ) ^ (1 + s / (d : ℝ)) * mellinK (s / 2) *
          ∫ t in Set.Ioi (0 : ℝ), t ^ (s / 2 - 1) * gaussB M.volMeasure M.basePoint M.vol d N t := by
    have hI :
        (∫ t in Set.Ioi (0 : ℝ), t ^ (s / 2 - 1) * gaussB M.volMeasure M.basePoint M.vol d N t) =
          (N : ℝ) / M.vol * R ^ (-s) *
            ∫ u in Set.Ioi (0 : ℝ), u ^ (s / 2 - 1) * rowIntegral M.volMeasure M.basePoint u := by
      rw [setIntegral_congr_fun measurableSet_Ioi hB_rew, integral_const_mul, hchg.2]
      rw [← mul_assoc, mul_assoc ((N : ℝ) / M.vol)]
      congr 2
      calc (R ^ 2) ^ (-(s / 2 - 1)) * (R ^ 2)⁻¹
          = (R ^ 2) ^ (-(s / 2 - 1)) * (R ^ 2) ^ (-1 : ℝ) := by rw [Real.rpow_neg_one]
        _ = (R ^ 2) ^ (-(s / 2)) := by rw [← Real.rpow_add (sq_pos_of_pos hR_pos)]; congr 1; ring
        _ = R ^ (-s) := by
            rw [show (R ^ 2 : ℝ) = R ^ (2 : ℝ) by norm_cast, ← Real.rpow_mul hR_pos.le]; congr 1; ring
    rw [hI, ← microScale_mul_rpow_neg M.vol_pos hN_pos s, hC.2]
    have hRs : R ^ s * R ^ (-s) = 1 := by
      rw [← Real.rpow_add hR_pos, add_neg_cancel, Real.rpow_zero]
    calc (mellinK (s / 2) / M.vol *
            ∫ u in Set.Ioi (0 : ℝ), u ^ (s / 2 - 1) * rowIntegral M.volMeasure M.basePoint u) * (N : ℝ) ^ 2
        = (N : ℝ) * 1 * mellinK (s / 2) * ((N : ℝ) / M.vol *
            ∫ u in Set.Ioi (0 : ℝ), u ^ (s / 2 - 1) * rowIntegral M.volMeasure M.basePoint u) := by ring
      _ = (N : ℝ) * (R ^ s * R ^ (-s)) * mellinK (s / 2) * ((N : ℝ) / M.vol *
            ∫ u in Set.Ioi (0 : ℝ), u ^ (s / 2 - 1) * rowIntegral M.volMeasure M.basePoint u) := by rw [hRs]
      _ = (N : ℝ) * R ^ s * mellinK (s / 2) * ((N : ℝ) / M.vol * R ^ (-s) *
            ∫ u in Set.Ioi (0 : ℝ), u ^ (s / 2 - 1) * rowIntegral M.volMeasure M.basePoint u) := by ring
  rw [hH.2, hB_eq, ← mul_sub, ← integral_sub hH.1 hB_int]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  unfold gaussD; ring

/-- Exact Mellin representation of `contRieszEnergy M.probMeasure s` for `-2 < s < 0`. -/
lemma contRieszEnergy_mellin_neg {d m : ℕ} (M : HomogeneousManifold d m)
    {s : ℝ} (hs0 : -2 < s) (hs1 : s < 0) :
    IntegrableOn (fun u : ℝ => u ^ (s / 2 - 1) * (M.vol - rowIntegral M.volMeasure M.basePoint u))
      (Set.Ioi 0) volume ∧
    contRieszEnergy M.probMeasure s =
      -(mellinK (s / 2) / M.vol) *
        ∫ u in Set.Ioi (0 : ℝ), u ^ (s / 2 - 1) * (M.vol - rowIntegral M.volMeasure M.basePoint u) := by
  have : IsFiniteMeasure M.volMeasure := M.isFiniteMeasure
  have hq0 : -1 < s / 2 := by linarith
  have hq1 : s / 2 < 0 := by linarith
  have hK_neg : mellinK (s / 2) < 0 := by
    unfold mellinK
    have hG_neg : Real.Gamma (s / 2) < 0 := by
      have hrec : Real.Gamma (s / 2 + 1) = (s / 2) * Real.Gamma (s / 2) :=
        Real.Gamma_add_one hq1.ne
      have hpos : 0 < Real.Gamma (s / 2 + 1) := Real.Gamma_pos_of_pos (by linarith)
      nlinarith
    exact div_neg_of_pos_of_neg (Real.rpow_pos_of_pos Real.pi_pos _) hG_neg
  obtain ⟨D, hD_pos, hD⟩ := manifold_diameter M
  have hdiff_eq : ∀ x : Euc m, ∀ u : ℝ, 0 < u →
      M.vol - rowIntegral M.volMeasure x u =
        ∫ y, (1 - Real.exp (-Real.pi * u * ‖x - y‖ ^ 2)) ∂M.volMeasure := by
    intro x u hu
    rw [integral_sub (integrable_const (1 : ℝ)) (integrable_exp_volMeasure M x hu.le),
      integral_const_volMeasure M 1, mul_one]
    rfl
  have hdiff_bounds : ∀ u : ℝ, 0 < u →
      0 ≤ M.vol - rowIntegral M.volMeasure M.basePoint u ∧
      M.vol - rowIntegral M.volMeasure M.basePoint u ≤ M.vol ∧
      M.vol - rowIntegral M.volMeasure M.basePoint u ≤ M.vol * Real.pi * D ^ 2 * u := by
    intro u hu
    have hb_nn : 0 ≤ rowIntegral M.volMeasure M.basePoint u := integral_nonneg fun _ => Real.exp_nonneg _
    have hb_le : rowIntegral M.volMeasure M.basePoint u ≤ M.vol := rowIntegral_le_vol M M.basePoint hu
    refine ⟨by linarith, by linarith, ?_⟩
    rw [hdiff_eq M.basePoint u hu]
    have hmem : ∀ᵐ y ∂M.volMeasure, y ∈ M.carrier := by rw [ae_iff]; exact M.vol_compl_zero
    have hle_ae : ∀ᵐ y ∂M.volMeasure,
        1 - Real.exp (-Real.pi * u * ‖M.basePoint - y‖ ^ 2) ≤ Real.pi * D ^ 2 * u := by
      filter_upwards [hmem] with y hy
      have h1 : 1 - Real.exp (-Real.pi * u * ‖M.basePoint - y‖ ^ 2) ≤
          Real.pi * u * ‖M.basePoint - y‖ ^ 2 := by
        have := Real.add_one_le_exp (-Real.pi * u * ‖M.basePoint - y‖ ^ 2)
        linarith
      have h2 : ‖M.basePoint - y‖ ^ 2 ≤ D ^ 2 :=
        sq_le_sq' (by linarith [norm_nonneg (M.basePoint - y), hD_pos]) (hD M.basePoint M.basePoint_mem y hy)
      calc 1 - Real.exp (-Real.pi * u * ‖M.basePoint - y‖ ^ 2)
          ≤ Real.pi * u * ‖M.basePoint - y‖ ^ 2 := h1
        _ ≤ Real.pi * u * D ^ 2 := by gcongr
        _ = Real.pi * D ^ 2 * u := by ring
    have hint_l : Integrable (fun y => 1 - Real.exp (-Real.pi * u * ‖M.basePoint - y‖ ^ 2)) M.volMeasure :=
      (integrable_const (1 : ℝ)).sub (integrable_exp_volMeasure M M.basePoint hu.le)
    have hle_int := integral_mono_ae hint_l (integrable_const _) hle_ae
    rw [integral_const_volMeasure M] at hle_int
    linarith
  have hb_meas : AEStronglyMeasurable (fun u => M.vol - rowIntegral M.volMeasure M.basePoint u)
      (volume.restrict (Set.Ioi (0 : ℝ))) :=
    (continuousOn_const.sub (rowIntegral_continuousOn M)).aestronglyMeasurable measurableSet_Ioi
  have hint_01 : IntegrableOn
      (fun u : ℝ => u ^ (s / 2 - 1) * (M.vol - rowIntegral M.volMeasure M.basePoint u))
      (Set.Ioc 0 1) volume := by
    have hdom : IntegrableOn (fun u : ℝ => (M.vol * Real.pi * D ^ 2) * u ^ (s / 2)) (Set.Ioc 0 1) volume :=
      (integral_Ioc_zero_one_rpow hq0).1.const_mul _
    refine Integrable.mono' hdom
      (((continuousOn_id.rpow_const fun _ ht => Or.inl ht.1.ne').aestronglyMeasurable
        measurableSet_Ioc).mul
        (hb_meas.mono_measure (Measure.restrict_mono Set.Ioc_subset_Ioi_self le_rfl))) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have hb := hdiff_bounds u hu.1
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hu.1.le _) hb.1)]
    calc u ^ (s / 2 - 1) * (M.vol - rowIntegral M.volMeasure M.basePoint u)
        ≤ u ^ (s / 2 - 1) * (M.vol * Real.pi * D ^ 2 * u) :=
          mul_le_mul_of_nonneg_left hb.2.2 (Real.rpow_nonneg hu.1.le _)
      _ = M.vol * Real.pi * D ^ 2 * (u ^ (s / 2 - 1) * u ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
      _ = M.vol * Real.pi * D ^ 2 * u ^ (s / 2) := by
          rw [← Real.rpow_add hu.1]; congr 2; ring
  have hint_1i : IntegrableOn
      (fun u : ℝ => u ^ (s / 2 - 1) * (M.vol - rowIntegral M.volMeasure M.basePoint u))
      (Set.Ioi 1) volume := by
    have hdom : IntegrableOn (fun u : ℝ => M.vol * u ^ (s / 2 - 1)) (Set.Ioi 1) volume :=
      (integral_Ioi_one_rpow (by linarith : s / 2 - 1 < -1)).1.const_mul M.vol
    refine Integrable.mono' hdom
      (((continuousOn_id.rpow_const fun _ ht => Or.inl (lt_trans zero_lt_one ht).ne').aestronglyMeasurable
        measurableSet_Ioi).mul
        (hb_meas.mono_measure (Measure.restrict_mono (Set.Ioi_subset_Ioi zero_le_one) le_rfl))) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu0 : 0 < u := lt_trans zero_lt_one hu
    have hb := hdiff_bounds u hu0
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hu0.le _) hb.1), mul_comm]
    exact mul_le_mul_of_nonneg_right hb.2.1 (Real.rpow_nonneg hu0.le _)
  have hint_all : IntegrableOn
      (fun u : ℝ => u ^ (s / 2 - 1) * (M.vol - rowIntegral M.volMeasure M.basePoint u))
      (Set.Ioi 0) volume := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1)]
    exact hint_01.union hint_1i
  refine ⟨hint_all, ?_⟩
  have hinner : ∀ x ∈ M.carrier,
      ∫ y, ‖x - y‖ ^ (-s) ∂M.volMeasure =
        -mellinK (s / 2) *
          ∫ u in Set.Ioi (0 : ℝ), u ^ (s / 2 - 1) * (M.vol - rowIntegral M.volMeasure M.basePoint u) := by
    intro x hx
    have hI_eq : ∫ u in Set.Ioi (0 : ℝ), u ^ (s / 2 - 1) * (M.vol - rowIntegral M.volMeasure x u) =
        ∫ u in Set.Ioi (0 : ℝ), u ^ (s / 2 - 1) * (M.vol - rowIntegral M.volMeasure M.basePoint u) :=
      setIntegral_congr_fun measurableSet_Ioi fun u _ => by rw [rowIntegral_eq_basePoint M hx u]
    rw [← hI_eq]
    let f2 : Euc m → ℝ → ℝ≥0∞ := fun y u =>
      ENNReal.ofReal (u ^ (s / 2 - 1) * (1 - Real.exp (-Real.pi * u * ‖x - y‖ ^ 2)))
    have hF_meas : Measurable (Function.uncurry f2) := by
      dsimp only [Function.uncurry, f2]; fun_prop
    have hswap := lintegral_lintegral_swap hF_meas.aemeasurable (μ := M.volMeasure)
      (ν := volume.restrict (Set.Ioi (0 : ℝ)))
    have hLHS :
        (∫⁻ y, (∫⁻ u in Set.Ioi (0 : ℝ), f2 y u) ∂M.volMeasure) =
          ENNReal.ofReal ((-mellinK (s / 2))⁻¹ * ∫ y, ‖x - y‖ ^ (-s) ∂M.volMeasure) := by
      have hy_eq : ∀ y : Euc m,
          (∫⁻ u in Set.Ioi (0 : ℝ), f2 y u) =
            ENNReal.ofReal ((-mellinK (s / 2))⁻¹ * ‖x - y‖ ^ (-s)) := by
        intro y
        have hm := mellin_rpow_neg hq0 hq1 (norm_nonneg (x - y))
        dsimp only [f2]
        rw [← ofReal_integral_eq_lintegral_ofReal hm.1
          (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
              exact mul_nonneg (Real.rpow_nonneg hu.le _)
                (sub_nonneg.mpr (exp_neg_pi_mul_sq_le_one hu.le (x - y))))]
        congr 1
        have h2q : -2 * (s / 2) = -s := by ring
        rw [h2q] at hm
        rw [hm.2, inv_mul_cancel_left₀ (neg_pos.mpr hK_neg).ne']
      simp_rw [hy_eq]
      have hint_y : Integrable (fun y => (-mellinK (s / 2))⁻¹ * ‖x - y‖ ^ (-s)) M.volMeasure := by
        have hmem : ∀ᵐ y ∂M.volMeasure, y ∈ M.carrier := by rw [ae_iff]; exact M.vol_compl_zero
        have hmeas_y : Measurable (fun y : Euc m => (-mellinK (s / 2))⁻¹ * ‖x - y‖ ^ (-s)) := by fun_prop
        refine Integrable.mono' (integrable_const ((-mellinK (s / 2))⁻¹ * D ^ (-s)))
          hmeas_y.aestronglyMeasurable ?_
        filter_upwards [hmem] with y hy
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr (neg_pos.mpr hK_neg).le)
          (Real.rpow_nonneg (norm_nonneg _) _))]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (norm_nonneg _) (hD x hx y hy) (by linarith))
          (inv_nonneg.mpr (neg_pos.mpr hK_neg).le)
      rw [← ofReal_integral_eq_lintegral_ofReal hint_y
        (Eventually.of_forall fun y => mul_nonneg (inv_nonneg.mpr (neg_pos.mpr hK_neg).le)
          (Real.rpow_nonneg (norm_nonneg _) _)), integral_const_mul]
    have hRHS :
        (∫⁻ u in Set.Ioi (0 : ℝ), ∫⁻ y, f2 y u ∂M.volMeasure) =
          ENNReal.ofReal (∫ u in Set.Ioi (0 : ℝ), u ^ (s / 2 - 1) * (M.vol - rowIntegral M.volMeasure x u)) := by
      have hinner_u : ∀ u ∈ Set.Ioi (0 : ℝ),
          (∫⁻ y, f2 y u ∂M.volMeasure) =
            ENNReal.ofReal (u ^ (s / 2 - 1) * (M.vol - rowIntegral M.volMeasure x u)) := by
        intro u hu
        dsimp only [f2]
        have hint_y : Integrable (fun y => u ^ (s / 2 - 1) * (1 - Real.exp (-Real.pi * u * ‖x - y‖ ^ 2)))
            M.volMeasure :=
          ((integrable_const (1 : ℝ)).sub (integrable_exp_volMeasure M x hu.le)).const_mul _
        rw [← ofReal_integral_eq_lintegral_ofReal hint_y
          (Eventually.of_forall fun y => mul_nonneg (Real.rpow_nonneg hu.le _)
            (sub_nonneg.mpr (exp_neg_pi_mul_sq_le_one hu.le (x - y)))),
          integral_const_mul, ← hdiff_eq x u hu]
      rw [setLIntegral_congr_fun measurableSet_Ioi hinner_u]
      have hint_x : IntegrableOn (fun u : ℝ => u ^ (s / 2 - 1) * (M.vol - rowIntegral M.volMeasure x u))
          (Set.Ioi 0) volume :=
        hint_all.congr_fun (fun u _ => by rw [rowIntegral_eq_basePoint M hx u]) measurableSet_Ioi
      rw [← ofReal_integral_eq_lintegral_ofReal hint_x
        (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
            rw [rowIntegral_eq_basePoint M hx u]
            exact mul_nonneg (Real.rpow_nonneg hu.le _) (hdiff_bounds u hu).1)]
    rw [hLHS, hRHS] at hswap
    have hnn1 : 0 ≤ (-mellinK (s / 2))⁻¹ * ∫ y, ‖x - y‖ ^ (-s) ∂M.volMeasure :=
      mul_nonneg (inv_nonneg.mpr (neg_pos.mpr hK_neg).le)
        (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _)
    have hnn2 : 0 ≤ ∫ u in Set.Ioi (0 : ℝ), u ^ (s / 2 - 1) * (M.vol - rowIntegral M.volMeasure x u) :=
      setIntegral_nonneg measurableSet_Ioi fun u hu => by
        rw [rowIntegral_eq_basePoint M hx u]
        exact mul_nonneg (Real.rpow_nonneg hu.le _) (hdiff_bounds u hu).1
    have heq := (ENNReal.ofReal_eq_ofReal_iff hnn1 hnn2).mp hswap
    calc ∫ y, ‖x - y‖ ^ (-s) ∂M.volMeasure
        = -mellinK (s / 2) * ((-mellinK (s / 2))⁻¹ * ∫ y, ‖x - y‖ ^ (-s) ∂M.volMeasure) := by
          rw [mul_inv_cancel_left₀ (neg_pos.mpr hK_neg).ne']
      _ = -mellinK (s / 2) *
            ∫ u in Set.Ioi (0 : ℝ), u ^ (s / 2 - 1) * (M.vol - rowIntegral M.volMeasure x u) := by
          rw [heq]
  have : IsProbabilityMeasure M.probMeasure := probMeasure_isProbabilityMeasure M
  unfold contRieszEnergy
  have hae_x : ∀ᵐ x ∂M.probMeasure,
      (∫ y, ‖x - y‖ ^ (-s) ∂M.probMeasure) =
        -(mellinK (s / 2) / M.vol) *
          ∫ u in Set.Ioi (0 : ℝ), u ^ (s / 2 - 1) * (M.vol - rowIntegral M.volMeasure M.basePoint u) := by
    have hmem : ∀ᵐ x ∂M.probMeasure, x ∈ M.carrier := by rw [ae_iff]; exact probMeasure_compl_zero M
    filter_upwards [hmem] with x hx
    rw [integral_probMeasure, hinner x hx]
    ring
  rw [integral_congr_ae hae_x, integral_const]
  simp [measureReal_def]

/-- Negative-exponent Mellin identity (`-2 < s < 0`) for `rieszEnergy s X.1 - contRieszEnergy * N^2`. -/
lemma rieszEnergy_mellin_neg {d m N : ℕ} (M : HomogeneousManifold d m) (X : Config M.carrier N)
    (hN : 2 ≤ N) {s : ℝ} (hs0 : -2 < s) (hs1 : s < 0) :
    rieszEnergy s X.1 - contRieszEnergy M.probMeasure s * (N : ℝ) ^ 2 =
      M.vol ^ (-s / (d : ℝ)) * (N : ℝ) ^ (1 + s / (d : ℝ)) * mellinK (s / 2) *
        ∫ t in Set.Ioi (0 : ℝ),
          t ^ (s / 2 - 1) * gaussD M.volMeasure M.basePoint M.vol d X.1 t := by
  have hN_pos : 0 < N := by omega
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
  have hR_pos : 0 < microScale M.vol d N := microScale_pos M.vol_pos hN_pos
  have hq0 : -1 < s / 2 := by linarith
  have hq1 : s / 2 < 0 := by linarith
  let R : ℝ := microScale M.vol d N
  let term : Fin N → Fin N → ℝ → ℝ := fun i j t =>
    t ^ (s / 2 - 1) * (1 - Real.exp (-Real.pi * t * (R * ‖X.1 i - X.1 j‖) ^ 2))
  have hterm_int : ∀ i j : Fin N, IntegrableOn (term i j) (Set.Ioi 0) volume := fun i j =>
    (mellin_rpow_neg hq0 hq1 (mul_nonneg hR_pos.le (norm_nonneg _))).1
  have hH_rew : ∀ t : ℝ,
      t ^ (s / 2 - 1) * ((N : ℝ) - gaussH M.vol d X.1 t) =
        (1 / (N : ℝ)) * ∑ i : Fin N, ∑ j : Fin N, term i j t := by
    intro t
    rw [sub_gaussH M.vol d X.1 t hN_pos, ← mul_assoc, mul_comm (t ^ (s / 2 - 1)), mul_assoc,
      Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
  have hH_int0 : IntegrableOn (fun t : ℝ => (1 / (N : ℝ)) * ∑ i : Fin N, ∑ j : Fin N, term i j t)
      (Set.Ioi 0) volume :=
    (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hterm_int i j).const_mul _
  have hH_int : IntegrableOn (fun t : ℝ => t ^ (s / 2 - 1) * ((N : ℝ) - gaussH M.vol d X.1 t))
      (Set.Ioi 0) volume :=
    hH_int0.congr_fun (fun t _ => (hH_rew t).symm) measurableSet_Ioi
  have hH_eq :
      rieszEnergy s X.1 =
        -(M.vol ^ (-s / (d : ℝ)) * (N : ℝ) ^ (1 + s / (d : ℝ)) * mellinK (s / 2)) *
          ∫ t in Set.Ioi (0 : ℝ), t ^ (s / 2 - 1) * ((N : ℝ) - gaussH M.vol d X.1 t) := by
    have hI :
        (∫ t in Set.Ioi (0 : ℝ), t ^ (s / 2 - 1) * ((N : ℝ) - gaussH M.vol d X.1 t)) =
          (1 / (N : ℝ)) * ∑ i : Fin N, ∑ j : Fin N, ∫ t in Set.Ioi (0 : ℝ), term i j t := by
      rw [setIntegral_congr_fun measurableSet_Ioi fun t _ => hH_rew t, integral_const_mul,
        integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hterm_int i j]
      congr 1; refine Finset.sum_congr rfl fun i _ =>
        integral_finsetSum _ fun j _ => hterm_int i j
    rw [hI, ← microScale_mul_rpow_neg M.vol_pos hN_pos s]
    have hpre :
        -((N : ℝ) * R ^ s * mellinK (s / 2)) *
          ((1 / (N : ℝ)) * ∑ i : Fin N, ∑ j : Fin N, ∫ t in Set.Ioi (0 : ℝ), term i j t) =
          ∑ i : Fin N, ∑ j : Fin N,
            R ^ s * (-mellinK (s / 2) * ∫ t in Set.Ioi (0 : ℝ), term i j t) := by
      have : -((N : ℝ) * R ^ s * mellinK (s / 2)) * ((1 / (N : ℝ)) *
            ∑ i : Fin N, ∑ j : Fin N, ∫ t in Set.Ioi (0 : ℝ), term i j t) =
          (R ^ s * (-mellinK (s / 2))) *
            ∑ i : Fin N, ∑ j : Fin N, ∫ t in Set.Ioi (0 : ℝ), term i j t := by
        field_simp [hN_ne]
      rw [this, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
    rw [hpre]
    unfold rieszEnergy
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hm := (mellin_rpow_neg hq0 hq1 (mul_nonneg hR_pos.le (norm_nonneg (X.1 i - X.1 j)))).2
    have h2q : -2 * (s / 2) = -s := by ring
    rw [h2q] at hm
    dsimp only [term]
    rw [← hm, Real.mul_rpow hR_pos.le (norm_nonneg _), ← mul_assoc,
      ← Real.rpow_add hR_pos, add_neg_cancel, Real.rpow_zero, one_mul]
    by_cases hij : i = j
    · subst hij; simp [Real.zero_rpow (by linarith : -s ≠ 0)]
    · simp [hij]
  have hC := contRieszEnergy_mellin_neg M hs0 hs1
  have hchg := integrableOn_Ioi_comp_mul_left (sq_pos_of_pos hR_pos) hC.1
  have hB_rew : ∀ t : ℝ, 0 < t →
      t ^ (s / 2 - 1) * ((N : ℝ) - gaussB M.volMeasure M.basePoint M.vol d N t) =
        (N : ℝ) / M.vol * (R ^ 2) ^ (-(s / 2 - 1)) *
          ((R ^ 2 * t) ^ (s / 2 - 1) * (M.vol - rowIntegral M.volMeasure M.basePoint (R ^ 2 * t))) := by
    intro t ht
    unfold gaussB
    rw [Real.mul_rpow (sq_nonneg R) ht.le]
    have hcanc : (R ^ 2) ^ (-(s / 2 - 1)) * (R ^ 2) ^ (s / 2 - 1) = 1 := by
      rw [← Real.rpow_add (sq_pos_of_pos hR_pos), neg_add_cancel, Real.rpow_zero]
    have hfac : (N : ℝ) - (N : ℝ) / M.vol * rowIntegral M.volMeasure M.basePoint (R ^ 2 * t) =
        (N : ℝ) / M.vol * (M.vol - rowIntegral M.volMeasure M.basePoint (R ^ 2 * t)) := by
      field_simp [M.vol_pos.ne']
    rw [hfac]
    calc t ^ (s / 2 - 1) * ((N : ℝ) / M.vol * (M.vol - rowIntegral M.volMeasure M.basePoint (R ^ 2 * t)))
        = (N : ℝ) / M.vol * 1 * (t ^ (s / 2 - 1) * (M.vol - rowIntegral M.volMeasure M.basePoint (R ^ 2 * t))) := by ring
      _ = (N : ℝ) / M.vol * ((R ^ 2) ^ (-(s / 2 - 1)) * (R ^ 2) ^ (s / 2 - 1)) *
            (t ^ (s / 2 - 1) * (M.vol - rowIntegral M.volMeasure M.basePoint (R ^ 2 * t))) := by rw [hcanc]
      _ = (N : ℝ) / M.vol * (R ^ 2) ^ (-(s / 2 - 1)) *
            ((R ^ 2) ^ (s / 2 - 1) * t ^ (s / 2 - 1) * (M.vol - rowIntegral M.volMeasure M.basePoint (R ^ 2 * t))) := by ring
  have hB_int0 : IntegrableOn
      (fun t : ℝ => (N : ℝ) / M.vol * (R ^ 2) ^ (-(s / 2 - 1)) *
        ((R ^ 2 * t) ^ (s / 2 - 1) * (M.vol - rowIntegral M.volMeasure M.basePoint (R ^ 2 * t))))
      (Set.Ioi 0) volume := hchg.1.const_mul _
  have hB_int : IntegrableOn
      (fun t : ℝ => t ^ (s / 2 - 1) * ((N : ℝ) - gaussB M.volMeasure M.basePoint M.vol d N t))
      (Set.Ioi 0) volume :=
    hB_int0.congr_fun (fun t ht => (hB_rew t ht).symm) measurableSet_Ioi
  have hB_eq :
      contRieszEnergy M.probMeasure s * (N : ℝ) ^ 2 =
        -(M.vol ^ (-s / (d : ℝ)) * (N : ℝ) ^ (1 + s / (d : ℝ)) * mellinK (s / 2)) *
          ∫ t in Set.Ioi (0 : ℝ), t ^ (s / 2 - 1) * ((N : ℝ) - gaussB M.volMeasure M.basePoint M.vol d N t) := by
    have hI :
        (∫ t in Set.Ioi (0 : ℝ), t ^ (s / 2 - 1) * ((N : ℝ) - gaussB M.volMeasure M.basePoint M.vol d N t)) =
          (N : ℝ) / M.vol * R ^ (-s) *
            ∫ u in Set.Ioi (0 : ℝ), u ^ (s / 2 - 1) * (M.vol - rowIntegral M.volMeasure M.basePoint u) := by
      rw [setIntegral_congr_fun measurableSet_Ioi hB_rew, integral_const_mul, hchg.2]
      rw [← mul_assoc, mul_assoc ((N : ℝ) / M.vol)]
      congr 2
      calc (R ^ 2) ^ (-(s / 2 - 1)) * (R ^ 2)⁻¹
          = (R ^ 2) ^ (-(s / 2 - 1)) * (R ^ 2) ^ (-1 : ℝ) := by rw [Real.rpow_neg_one]
        _ = (R ^ 2) ^ (-(s / 2)) := by rw [← Real.rpow_add (sq_pos_of_pos hR_pos)]; congr 1; ring
        _ = R ^ (-s) := by
            rw [show (R ^ 2 : ℝ) = R ^ (2 : ℝ) by norm_cast, ← Real.rpow_mul hR_pos.le]; congr 1; ring
    rw [hI, ← microScale_mul_rpow_neg M.vol_pos hN_pos s, hC.2]
    have hRs : R ^ s * R ^ (-s) = 1 := by
      rw [← Real.rpow_add hR_pos, add_neg_cancel, Real.rpow_zero]
    calc (-(mellinK (s / 2) / M.vol) *
            ∫ u in Set.Ioi (0 : ℝ), u ^ (s / 2 - 1) * (M.vol - rowIntegral M.volMeasure M.basePoint u)) * (N : ℝ) ^ 2
        = -((N : ℝ) * 1 * mellinK (s / 2)) * ((N : ℝ) / M.vol *
            ∫ u in Set.Ioi (0 : ℝ), u ^ (s / 2 - 1) * (M.vol - rowIntegral M.volMeasure M.basePoint u)) := by ring
      _ = -((N : ℝ) * (R ^ s * R ^ (-s)) * mellinK (s / 2)) * ((N : ℝ) / M.vol *
            ∫ u in Set.Ioi (0 : ℝ), u ^ (s / 2 - 1) * (M.vol - rowIntegral M.volMeasure M.basePoint u)) := by rw [hRs]
      _ = -((N : ℝ) * R ^ s * mellinK (s / 2)) * ((N : ℝ) / M.vol * R ^ (-s) *
            ∫ u in Set.Ioi (0 : ℝ), u ^ (s / 2 - 1) * (M.vol - rowIntegral M.volMeasure M.basePoint u)) := by ring
  rw [hH_eq, hB_eq, ← mul_sub, ← integral_sub hH_int hB_int, neg_mul, ← mul_neg, ← integral_neg]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  unfold gaussD; ring

/-- Exact Frullani logarithmic identity on `M` for `logEnergy X.1 - contLogEnergy * N^2`. -/
lemma logEnergy_mellin {d m N : ℕ} (M : HomogeneousManifold d m) (X : Config M.carrier N)
    (hd : 2 ≤ d) (hN : 2 ≤ N) :
    logEnergy X.1 - contLogEnergy M.probMeasure * (N : ℝ) ^ 2 +
        (1 / (d : ℝ)) * (N : ℝ) * Real.log (N : ℝ) -
        (Real.log M.vol / (d : ℝ)) * (N : ℝ) =
      ((N : ℝ) / 2) * ∫ t in Set.Ioi (0 : ℝ),
        (gaussD M.volMeasure M.basePoint M.vol d X.1 t - 1 + Real.exp (-Real.pi * t)) / t := by
  have : IsFiniteMeasure M.volMeasure := M.isFiniteMeasure
  have hd_pos : 0 < d := by omega
  have hN_pos : 0 < N := by omega
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
  have hR_pos : 0 < microScale M.vol d N := microScale_pos M.vol_pos hN_pos
  let R : ℝ := microScale M.vol d N
  let term : Fin N → Fin N → ℝ → ℝ := fun i j t =>
    if i = j then 0
    else (Real.exp (-Real.pi * t * (R * ‖X.1 i - X.1 j‖) ^ 2) - Real.exp (-Real.pi * t)) / t
  have hterm_int : ∀ i j : Fin N, IntegrableOn (term i j) (Set.Ioi 0) volume := by
    intro i j
    dsimp only [term]
    by_cases hij : i = j
    · simp [hij]
    · simp only [hij, ↓reduceIte]
      have hdist : 0 < ‖X.1 i - X.1 j‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h => hij (X.2.2 h))
      exact (frullani_log (mul_pos hR_pos hdist)).1
  have hH_rew : ∀ t : ℝ,
      (gaussH M.vol d X.1 t - 1 - ((N : ℝ) - 1) * Real.exp (-Real.pi * t)) / t =
        (1 / (N : ℝ)) * ∑ i : Fin N, ∑ j : Fin N, term i j t := by
    intro t
    rw [gaussH_sub_one M.vol d X.1 t hN_pos]
    have hcard : ∀ i : Fin N,
        (∑ j : Fin N, if i = j then (0 : ℝ) else Real.exp (-Real.pi * t)) =
          ((N : ℝ) - 1) * Real.exp (-Real.pi * t) := by
      intro i
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      simp only [↓reduceIte, zero_add]
      have h1 : ∀ j ∈ Finset.univ.erase i, (if i = j then (0 : ℝ) else Real.exp (-Real.pi * t)) =
          Real.exp (-Real.pi * t) := fun j hj =>
        ite_eq_right_iff.mpr fun h => False.elim (Finset.ne_of_mem_erase hj h.symm)
      rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hN_pos, Nat.cast_one]
    have hsum_exp : (1 / (N : ℝ)) * ∑ i : Fin N, ∑ j : Fin N,
        (if i = j then (0 : ℝ) else Real.exp (-Real.pi * t)) =
        ((N : ℝ) - 1) * Real.exp (-Real.pi * t) := by
      simp_rw [hcard, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hN_ne]
    rw [← hsum_exp, ← mul_sub, ← Finset.sum_sub_distrib, mul_div_assoc]
    congr 1
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [term, R]; split_ifs <;> simp
  have hH_int0 : IntegrableOn (fun t : ℝ => (1 / (N : ℝ)) * ∑ i : Fin N, ∑ j : Fin N, term i j t)
      (Set.Ioi 0) volume :=
    (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hterm_int i j).const_mul _
  have hH_int : IntegrableOn
      (fun t : ℝ => (gaussH M.vol d X.1 t - 1 - ((N : ℝ) - 1) * Real.exp (-Real.pi * t)) / t)
      (Set.Ioi 0) volume :=
    hH_int0.congr_fun (fun t _ => (hH_rew t).symm) measurableSet_Ioi
  have hH_eq :
      logEnergy X.1 - (N : ℝ) * ((N : ℝ) - 1) * Real.log R =
        ((N : ℝ) / 2) * ∫ t in Set.Ioi (0 : ℝ),
          (gaussH M.vol d X.1 t - 1 - ((N : ℝ) - 1) * Real.exp (-Real.pi * t)) / t := by
    have hI :
        (∫ t in Set.Ioi (0 : ℝ),
          (gaussH M.vol d X.1 t - 1 - ((N : ℝ) - 1) * Real.exp (-Real.pi * t)) / t) =
        (1 / (N : ℝ)) * ∑ i : Fin N, ∑ j : Fin N, ∫ t in Set.Ioi (0 : ℝ), term i j t := by
      rw [setIntegral_congr_fun measurableSet_Ioi fun t _ => hH_rew t, integral_const_mul,
        integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hterm_int i j]
      congr 1; refine Finset.sum_congr rfl fun i _ =>
        integral_finsetSum _ fun j _ => hterm_int i j
    rw [hI]
    have hpre :
        ((N : ℝ) / 2) * ((1 / (N : ℝ)) *
            ∑ i : Fin N, ∑ j : Fin N, ∫ t in Set.Ioi (0 : ℝ), term i j t) =
          ∑ i : Fin N, ∑ j : Fin N, (1 / 2 : ℝ) * ∫ t in Set.Ioi (0 : ℝ), term i j t := by
      have : ((N : ℝ) / 2) * ((1 / (N : ℝ)) *
            ∑ i : Fin N, ∑ j : Fin N, ∫ t in Set.Ioi (0 : ℝ), term i j t) =
          (1 / 2 : ℝ) * ∑ i : Fin N, ∑ j : Fin N, ∫ t in Set.Ioi (0 : ℝ), term i j t := by
        field_simp [hN_ne]
      rw [this, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
    rw [hpre]
    have hlog_sum :
        (∑ i : Fin N, ∑ j : Fin N, (1 / 2 : ℝ) * ∫ t in Set.Ioi (0 : ℝ), term i j t) =
          ∑ i : Fin N, ∑ j : Fin N, if i = j then (0 : ℝ) else (-Real.log ‖X.1 i - X.1 j‖ - Real.log R) := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      dsimp only [term]
      by_cases hij : i = j
      · simp [hij]
      · simp only [hij, ↓reduceIte]
        have hdist : 0 < ‖X.1 i - X.1 j‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h => hij (X.2.2 h))
        rw [← (frullani_log (mul_pos hR_pos hdist)).2, Real.log_mul hR_pos.ne' hdist.ne']
        ring
    rw [hlog_sum]
    have hsplit :
        (∑ i : Fin N, ∑ j : Fin N, if i = j then (0 : ℝ) else (-Real.log ‖X.1 i - X.1 j‖ - Real.log R)) =
          (- ∑ i : Fin N, ∑ j : Fin N, if i = j then (0 : ℝ) else Real.log ‖X.1 i - X.1 j‖) -
          (∑ i : Fin N, ∑ j : Fin N, if i = j then (0 : ℝ) else Real.log R) := by
      rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
    rw [hsplit]
    unfold logEnergy
    congr 1
    have hconst_sum : ∀ i : Fin N,
        (∑ j : Fin N, if i = j then (0 : ℝ) else Real.log R) = ((N : ℝ) - 1) * Real.log R := by
      intro i
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      simp only [↓reduceIte, zero_add]
      have h1 : ∀ j ∈ Finset.univ.erase i, (if i = j then (0 : ℝ) else Real.log R) = Real.log R :=
        fun j hj => ite_eq_right_iff.mpr fun h => False.elim (Finset.ne_of_mem_erase hj h.symm)
      rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hN_pos, Nat.cast_one]
    simp_rw [hconst_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  obtain ⟨C₀, hC₀, hC₀_le, _⟩ := (t01_charts_row_integral_and_bochner.2.2.1 d m M hd).2.1
  obtain ⟨D, hD_pos, hD⟩ := manifold_diameter M
  -- Common bound for |exp(-π t R^2 ‖x - y‖^2) - exp(-π t)| on M × (0, 1]
  have hexp_diff_le : ∀ x ∈ M.carrier, ∀ y ∈ M.carrier, ∀ t : ℝ, 0 < t →
      |Real.exp (-Real.pi * t * (R * ‖x - y‖) ^ 2) - Real.exp (-Real.pi * t)| ≤
        (Real.pi * R ^ 2 * D ^ 2 + Real.pi) * t := by
    intro x hx y hy t ht
    have h1 : 1 - Real.exp (-Real.pi * t * (R * ‖x - y‖) ^ 2) ≤ Real.pi * R ^ 2 * D ^ 2 * t := by
      have ha := Real.add_one_le_exp (-Real.pi * t * (R * ‖x - y‖) ^ 2)
      have hsq : ‖x - y‖ ^ 2 ≤ D ^ 2 :=
        sq_le_sq' (by linarith [norm_nonneg (x - y), hD_pos]) (hD x hx y hy)
      have hmul : (R * ‖x - y‖) ^ 2 ≤ R ^ 2 * D ^ 2 := by rw [mul_pow]; gcongr
      calc 1 - Real.exp (-Real.pi * t * (R * ‖x - y‖) ^ 2)
          ≤ Real.pi * t * (R * ‖x - y‖) ^ 2 := by linarith
        _ ≤ Real.pi * t * (R ^ 2 * D ^ 2) := by gcongr
        _ = Real.pi * R ^ 2 * D ^ 2 * t := by ring
    have h2 : 1 - Real.exp (-Real.pi * t) ≤ Real.pi * t := by
      have := Real.add_one_le_exp (-Real.pi * t); linarith
    have h3 : Real.exp (-Real.pi * t * (R * ‖x - y‖) ^ 2) ≤ 1 := by
      rw [show -Real.pi * t * (R * ‖x - y‖) ^ 2 = -Real.pi * (R ^ 2 * t) * ‖x - y‖ ^ 2 by ring]
      exact exp_neg_pi_mul_sq_le_one (mul_nonneg (sq_nonneg R) ht.le) (x - y)
    have h4 : Real.exp (-Real.pi * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos, ht])
    rw [abs_le]; constructor <;> linarith
  have hB_le_rpow : ∀ t : ℝ, 0 < t →
      rowIntegral M.volMeasure M.basePoint (R ^ 2 * t) ≤ (M.vol / (N : ℝ)) * C₀ * t ^ (-(d : ℝ) / 2) := by
    intro t ht
    have h1 := le_trans (hC₀_le (R ^ 2 * t) (mul_pos (sq_pos_of_pos hR_pos) ht))
      (mul_le_mul_of_nonneg_left (min_le_right _ _) hC₀.le)
    rw [Real.mul_rpow (sq_nonneg R) ht.le] at h1
    have hRpow : (R ^ 2) ^ (-(d : ℝ) / 2) = M.vol / (N : ℝ) := by
      rw [show (R ^ 2 : ℝ) = R ^ (2 : ℝ) by norm_cast, ← Real.rpow_mul hR_pos.le,
        show (2 : ℝ) * (-(d : ℝ) / 2) = -(d : ℝ) by ring, Real.rpow_neg hR_pos.le,
        microScale_rpow_d M.vol_pos hd_pos hN_pos, inv_div]
    rw [hRpow] at h1
    linarith
  have hB_int : IntegrableOn
      (fun t : ℝ => (gaussB M.volMeasure M.basePoint M.vol d N t - (N : ℝ) * Real.exp (-Real.pi * t)) / t)
      (Set.Ioi 0) volume := by
    have hcont : ContinuousOn
        (fun t : ℝ => (gaussB M.volMeasure M.basePoint M.vol d N t - (N : ℝ) * Real.exp (-Real.pi * t)) / t)
        (Set.Ioi (0 : ℝ)) := by
      refine ContinuousOn.div ?_ continuousOn_id fun t ht => ht.ne'
      refine ContinuousOn.sub ?_ (by fun_prop)
      unfold gaussB
      exact continuousOn_const.mul ((rowIntegral_continuousOn M).comp
        (continuousOn_const.mul continuousOn_id) fun t ht => mul_pos (sq_pos_of_pos hR_pos) ht)
    have h01 : IntegrableOn
        (fun t : ℝ => (gaussB M.volMeasure M.basePoint M.vol d N t - (N : ℝ) * Real.exp (-Real.pi * t)) / t)
        (Set.Ioc 0 1) volume := by
      refine Integrable.mono' (integrableOn_const (C := (N : ℝ) * (Real.pi * R ^ 2 * D ^ 2 + Real.pi))
        (hs := measure_Ioc_lt_top.ne))
        ((hcont.mono Set.Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rw [Real.norm_eq_abs, abs_div, abs_of_pos ht.1, div_le_iff₀ ht.1]
      have hrew_B : gaussB M.volMeasure M.basePoint M.vol d N t - (N : ℝ) * Real.exp (-Real.pi * t) =
          (N : ℝ) / M.vol * ∫ y, (Real.exp (-Real.pi * t * (R * ‖M.basePoint - y‖) ^ 2) -
            Real.exp (-Real.pi * t)) ∂M.volMeasure := by
        unfold gaussB rowIntegral
        have harg : ∀ y : Euc m, -Real.pi * t * (R * ‖M.basePoint - y‖) ^ 2 =
            -Real.pi * (R ^ 2 * t) * ‖M.basePoint - y‖ ^ 2 := fun _ => by ring
        simp_rw [harg]
        rw [integral_sub (integrable_exp_volMeasure M M.basePoint (mul_nonneg (sq_nonneg R) ht.1.le))
          (integrable_const _), integral_const_volMeasure M, mul_sub]
        dsimp only [R]
        congr 1
        rw [← mul_assoc, div_mul_cancel₀ _ M.vol_pos.ne']
      rw [hrew_B, abs_mul, abs_of_pos (div_pos (Nat.cast_pos.mpr hN_pos) M.vol_pos)]
      have hmem : ∀ᵐ y ∂M.volMeasure, y ∈ M.carrier := by rw [ae_iff]; exact M.vol_compl_zero
      have hint_sub : Integrable (fun y => Real.exp (-Real.pi * t * (R * ‖M.basePoint - y‖) ^ 2) -
          Real.exp (-Real.pi * t)) M.volMeasure := by
        have harg : ∀ y : Euc m, -Real.pi * t * (R * ‖M.basePoint - y‖) ^ 2 =
            -Real.pi * (R ^ 2 * t) * ‖M.basePoint - y‖ ^ 2 := fun _ => by ring
        simp_rw [harg]
        exact (integrable_exp_volMeasure M M.basePoint (mul_nonneg (sq_nonneg R) ht.1.le)).sub
          (integrable_const _)
      have hbd : |∫ y, (Real.exp (-Real.pi * t * (R * ‖M.basePoint - y‖) ^ 2) -
          Real.exp (-Real.pi * t)) ∂M.volMeasure| ≤
          M.vol * ((Real.pi * R ^ 2 * D ^ 2 + Real.pi) * t) := by
        calc |∫ y, (Real.exp (-Real.pi * t * (R * ‖M.basePoint - y‖) ^ 2) -
                Real.exp (-Real.pi * t)) ∂M.volMeasure|
            ≤ ∫ y, ‖Real.exp (-Real.pi * t * (R * ‖M.basePoint - y‖) ^ 2) -
                Real.exp (-Real.pi * t)‖ ∂M.volMeasure := by
              simpa only [Real.norm_eq_abs] using
                norm_integral_le_integral_norm
                  (fun y => Real.exp (-Real.pi * t * (R * ‖M.basePoint - y‖) ^ 2) - Real.exp (-Real.pi * t))
          _ ≤ ∫ _ : Euc m, (Real.pi * R ^ 2 * D ^ 2 + Real.pi) * t ∂M.volMeasure := by
              refine integral_mono_ae hint_sub.norm (integrable_const _) ?_
              filter_upwards [hmem] with y hy
              exact hexp_diff_le M.basePoint M.basePoint_mem y hy t ht.1
          _ = M.vol * ((Real.pi * R ^ 2 * D ^ 2 + Real.pi) * t) := integral_const_volMeasure M _
      calc (N : ℝ) / M.vol * |∫ y, (Real.exp (-Real.pi * t * (R * ‖M.basePoint - y‖) ^ 2) -
              Real.exp (-Real.pi * t)) ∂M.volMeasure|
          ≤ (N : ℝ) / M.vol * (M.vol * ((Real.pi * R ^ 2 * D ^ 2 + Real.pi) * t)) :=
            mul_le_mul_of_nonneg_left hbd (div_nonneg (Nat.cast_nonneg N) M.vol_pos.le)
        _ = (N : ℝ) * (Real.pi * R ^ 2 * D ^ 2 + Real.pi) * t := by field_simp [M.vol_pos.ne']
    have h1i : IntegrableOn
        (fun t : ℝ => (gaussB M.volMeasure M.basePoint M.vol d N t - (N : ℝ) * Real.exp (-Real.pi * t)) / t)
        (Set.Ioi 1) volume := by
      have hdom1 : IntegrableOn (fun t : ℝ => C₀ * t ^ (-(d : ℝ) / 2 - 1)) (Set.Ioi 1) volume :=
        (integral_Ioi_one_rpow (by
          have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
          linarith)).1.const_mul C₀
      have hdom2 : IntegrableOn (fun t : ℝ => (N : ℝ) * Real.exp (-Real.pi * t)) (Set.Ioi 1) volume :=
        (integrableOn_exp_mul_Ioi (by linarith [Real.pi_pos] : -Real.pi < 0) 1).const_mul (N : ℝ)
      refine Integrable.mono' (hdom1.add hdom2)
        ((hcont.mono (Set.Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable measurableSet_Ioi) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : 0 < t := lt_trans zero_lt_one ht
      have ht1 : (1 : ℝ) ≤ t := le_of_lt ht
      have hB_nn : 0 ≤ gaussB M.volMeasure M.basePoint M.vol d N t :=
        mul_nonneg (div_nonneg (Nat.cast_nonneg N) M.vol_pos.le) (integral_nonneg fun _ => Real.exp_nonneg _)
      have hB_le : gaussB M.volMeasure M.basePoint M.vol d N t ≤ C₀ * t ^ (-(d : ℝ) / 2) := by
        unfold gaussB
        calc (N : ℝ) / M.vol * rowIntegral M.volMeasure M.basePoint (R ^ 2 * t)
            ≤ (N : ℝ) / M.vol * ((M.vol / (N : ℝ)) * C₀ * t ^ (-(d : ℝ) / 2)) :=
              mul_le_mul_of_nonneg_left (hB_le_rpow t ht0) (div_nonneg (Nat.cast_nonneg N) M.vol_pos.le)
          _ = C₀ * t ^ (-(d : ℝ) / 2) := by field_simp [M.vol_pos.ne', hN_ne]
      rw [Real.norm_eq_abs, abs_div, abs_of_pos ht0]
      calc |gaussB M.volMeasure M.basePoint M.vol d N t - (N : ℝ) * Real.exp (-Real.pi * t)| / t
          ≤ (gaussB M.volMeasure M.basePoint M.vol d N t + (N : ℝ) * Real.exp (-Real.pi * t)) / t := by
            gcongr
            exact le_trans (abs_sub _ _) (by
              rw [abs_of_nonneg hB_nn, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg N) (Real.exp_nonneg _))])
        _ = gaussB M.volMeasure M.basePoint M.vol d N t / t + (N : ℝ) * Real.exp (-Real.pi * t) / t :=
            add_div _ _ _
        _ ≤ C₀ * t ^ (-(d : ℝ) / 2 - 1) + (N : ℝ) * Real.exp (-Real.pi * t) := by
            refine add_le_add ?_ (div_le_self (mul_nonneg (Nat.cast_nonneg N) (Real.exp_nonneg _)) ht1)
            calc gaussB M.volMeasure M.basePoint M.vol d N t / t
                ≤ C₀ * t ^ (-(d : ℝ) / 2) / t := div_le_div_of_nonneg_right hB_le ht0.le
              _ = C₀ * (t ^ (-(d : ℝ) / 2) * t ^ (-1 : ℝ)) := by rw [Real.rpow_neg_one, div_eq_mul_inv, mul_assoc]
              _ = C₀ * t ^ (-(d : ℝ) / 2 - 1) := by rw [← Real.rpow_add ht0]; rfl
    rw [← Set.Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1)]
    exact h01.union h1i
  -- Continuous Frullani identity for each x ∈ M.carrier via Fubini
  have hcont_inner : ∀ x ∈ M.carrier,
      (- ∫ y, Real.log ‖x - y‖ ∂M.volMeasure) - M.vol * Real.log R =
        (1 / 2 : ℝ) * ∫ t in Set.Ioi (0 : ℝ),
          (rowIntegral M.volMeasure M.basePoint (R ^ 2 * t) - M.vol * Real.exp (-Real.pi * t)) / t := by
    intro x hx
    let F2 : Euc m → ℝ → ℝ := fun y t =>
      (Real.exp (-Real.pi * t * (R * ‖x - y‖) ^ 2) - Real.exp (-Real.pi * t)) / t
    have hF_meas : AEStronglyMeasurable (Function.uncurry F2)
        (M.volMeasure.prod (volume.restrict (Set.Ioi (0 : ℝ)))) := by
      have : Measurable (Function.uncurry F2) := by dsimp only [Function.uncurry, F2]; fun_prop
      exact this.aestronglyMeasurable
    have hF_int : Integrable (Function.uncurry F2)
        (M.volMeasure.prod (volume.restrict (Set.Ioi (0 : ℝ)))) := by
      refine (integrable_prod_iff' hF_meas).mpr ?_
      have h01_y : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
          Integrable (fun y => F2 y t) M.volMeasure ∧
          (∫ y, ‖F2 y t‖ ∂M.volMeasure) ≤ M.vol * (Real.pi * R ^ 2 * D ^ 2 + Real.pi) := by
        intro t ht
        have hmem : ∀ᵐ y ∂M.volMeasure, y ∈ M.carrier := by rw [ae_iff]; exact M.vol_compl_zero
        have hbd_ae : ∀ᵐ y ∂M.volMeasure, ‖F2 y t‖ ≤ Real.pi * R ^ 2 * D ^ 2 + Real.pi := by
          filter_upwards [hmem] with y hy
          dsimp only [F2]
          rw [Real.norm_eq_abs, abs_div, abs_of_pos ht.1, div_le_iff₀ ht.1]
          exact hexp_diff_le x hx y hy t ht.1
        have hint_t : Integrable (fun y => F2 y t) M.volMeasure :=
          Integrable.mono' (integrable_const _) (by dsimp only [F2]; fun_prop) hbd_ae
        refine ⟨hint_t, ?_⟩
        calc ∫ y, ‖F2 y t‖ ∂M.volMeasure
            ≤ ∫ _ : Euc m, (Real.pi * R ^ 2 * D ^ 2 + Real.pi) ∂M.volMeasure :=
              integral_mono_ae hint_t.norm (integrable_const _) hbd_ae
          _ = M.vol * (Real.pi * R ^ 2 * D ^ 2 + Real.pi) := integral_const_volMeasure M _
      have h1i_y : ∀ t ∈ Set.Ioi (1 : ℝ),
          Integrable (fun y => F2 y t) M.volMeasure ∧
          (∫ y, ‖F2 y t‖ ∂M.volMeasure) ≤
            (M.vol / (N : ℝ)) * C₀ * t ^ (-(d : ℝ) / 2 - 1) + M.vol * Real.exp (-Real.pi * t) := by
        intro t ht
        have ht0 : 0 < t := lt_trans zero_lt_one ht
        have ht1 : (1 : ℝ) ≤ t := le_of_lt ht
        have harg : (fun y => Real.exp (-Real.pi * t * (R * ‖x - y‖) ^ 2)) =
            (fun y => Real.exp (-Real.pi * (R ^ 2 * t) * ‖x - y‖ ^ 2)) := by
          ext y; congr 1; ring
        have hint_exp : Integrable (fun y => Real.exp (-Real.pi * t * (R * ‖x - y‖) ^ 2)) M.volMeasure := by
          rw [harg]; exact integrable_exp_volMeasure M x (mul_nonneg (sq_nonneg R) ht0.le)
        have hint_t : Integrable (fun y => F2 y t) M.volMeasure :=
          (hint_exp.sub (integrable_const _)).div_const t
        refine ⟨hint_t, ?_⟩
        have hdom_int : Integrable (fun y => (Real.exp (-Real.pi * (R ^ 2 * t) * ‖x - y‖ ^ 2) +
            Real.exp (-Real.pi * t)) / t) M.volMeasure :=
          ((integrable_exp_volMeasure M x (mul_nonneg (sq_nonneg R) ht0.le)).add
            (integrable_const _)).div_const t
        have hle_pt : ∀ y, ‖F2 y t‖ ≤ (Real.exp (-Real.pi * (R ^ 2 * t) * ‖x - y‖ ^ 2) +
            Real.exp (-Real.pi * t)) / t := by
          intro y; dsimp only [F2]
          rw [Real.norm_eq_abs, abs_div, abs_of_pos ht0,
            show -Real.pi * t * (R * ‖x - y‖) ^ 2 = -Real.pi * (R ^ 2 * t) * ‖x - y‖ ^ 2 by ring]
          gcongr
          exact le_trans (abs_sub _ _)
            (by rw [abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)])
        calc ∫ y, ‖F2 y t‖ ∂M.volMeasure
            ≤ ∫ y, (Real.exp (-Real.pi * (R ^ 2 * t) * ‖x - y‖ ^ 2) + Real.exp (-Real.pi * t)) / t ∂M.volMeasure :=
              integral_mono hint_t.norm hdom_int hle_pt
          _ = (rowIntegral M.volMeasure x (R ^ 2 * t) + M.vol * Real.exp (-Real.pi * t)) / t := by
              rw [integral_div, integral_add
                (integrable_exp_volMeasure M x (mul_nonneg (sq_nonneg R) ht0.le)) (integrable_const _),
                integral_const_volMeasure M]; rfl
          _ ≤ (M.vol / (N : ℝ)) * C₀ * t ^ (-(d : ℝ) / 2 - 1) + M.vol * Real.exp (-Real.pi * t) := by
              rw [rowIntegral_eq_basePoint M hx (R ^ 2 * t), add_div]
              refine add_le_add ?_ (div_le_self (mul_nonneg M.vol_pos.le (Real.exp_nonneg _)) ht1)
              calc rowIntegral M.volMeasure M.basePoint (R ^ 2 * t) / t
                  ≤ ((M.vol / (N : ℝ)) * C₀ * t ^ (-(d : ℝ) / 2)) / t :=
                    div_le_div_of_nonneg_right (hB_le_rpow t ht0) ht0.le
                _ = (M.vol / (N : ℝ)) * C₀ * (t ^ (-(d : ℝ) / 2) * t ^ (-1 : ℝ)) := by
                    rw [Real.rpow_neg_one, div_eq_mul_inv]; ring
                _ = (M.vol / (N : ℝ)) * C₀ * t ^ (-(d : ℝ) / 2 - 1) := by
                    rw [← Real.rpow_add ht0]; rfl
      constructor
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        by_cases ht1 : t ≤ 1
        · exact (h01_y t ⟨ht, ht1⟩).1
        · exact (h1i_y t (lt_of_not_ge ht1)).1
      · have hmeas_n : AEStronglyMeasurable (fun t => ∫ y, ‖F2 y t‖ ∂M.volMeasure)
            (volume.restrict (Set.Ioi (0 : ℝ))) := by
          have hF_sm : StronglyMeasurable (Function.uncurry F2) :=
            (by dsimp only [Function.uncurry, F2]; fun_prop : Measurable (Function.uncurry F2)).stronglyMeasurable
          exact hF_sm.norm.integral_prod_left.aestronglyMeasurable
        have h01_int : IntegrableOn (fun t => ∫ y, ‖F2 y t‖ ∂M.volMeasure) (Set.Ioc 0 1) volume := by
          refine Integrable.mono' (integrableOn_const (C := M.vol * (Real.pi * R ^ 2 * D ^ 2 + Real.pi))
            (hs := measure_Ioc_lt_top.ne))
            (hmeas_n.mono_measure (Measure.restrict_mono Set.Ioc_subset_Ioi_self le_rfl)) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
          rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
          exact (h01_y t ht).2
        have h1i_int : IntegrableOn (fun t => ∫ y, ‖F2 y t‖ ∂M.volMeasure) (Set.Ioi 1) volume := by
          have hdom : IntegrableOn (fun t : ℝ =>
              (M.vol / (N : ℝ)) * C₀ * t ^ (-(d : ℝ) / 2 - 1) + M.vol * Real.exp (-Real.pi * t))
              (Set.Ioi 1) volume :=
            ((integral_Ioi_one_rpow (by
              have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
              linarith)).1.const_mul _).add
              ((integrableOn_exp_mul_Ioi (by linarith [Real.pi_pos] : -Real.pi < 0) 1).const_mul _)
          refine Integrable.mono' hdom
            (hmeas_n.mono_measure (Measure.restrict_mono (Set.Ioi_subset_Ioi zero_le_one) le_rfl)) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
          exact (h1i_y t ht).2
        have hun : IntegrableOn (fun t => ∫ y, ‖F2 y t‖ ∂M.volMeasure) (Set.Ioi 0) volume := by
          rw [← Set.Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1)]
          exact h01_int.union h1i_int
        exact hun
    have hfub := integral_integral_swap hF_int
    have hLHS : (∫ y, (∫ t in Set.Ioi (0 : ℝ), F2 y t) ∂M.volMeasure) =
        2 * ((- ∫ y, Real.log ‖x - y‖ ∂M.volMeasure) - M.vol * Real.log R) := by
      have hae : ∀ᵐ y ∂M.volMeasure,
          (∫ t in Set.Ioi (0 : ℝ), F2 y t) = 2 * (-Real.log ‖x - y‖ - Real.log R) := by
        have hne : ∀ᵐ y ∂M.volMeasure, y ≠ x := by
          rw [ae_iff]; simpa using volMeasure_singleton_zero M (by omega) x
        filter_upwards [hne] with y hy
        have hdist : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hy.symm)
        have hfr := (frullani_log (mul_pos hR_pos hdist)).2
        rw [Real.log_mul hR_pos.ne' hdist.ne'] at hfr
        dsimp only [F2]; linarith
      rw [integral_congr_ae hae, integral_const_mul]
      congr 1
      have hint_lhs : Integrable (fun y => 2 * (-Real.log ‖x - y‖ - Real.log R)) M.volMeasure :=
        (hF_int.integral_prod_left).congr hae
      have hint_sub : Integrable (fun y => -Real.log ‖x - y‖ - Real.log R) M.volMeasure := by
        simpa using hint_lhs.const_mul (1 / 2 : ℝ)
      have hint_log : Integrable (fun y => -Real.log ‖x - y‖) M.volMeasure :=
        (hint_sub.add (integrable_const (Real.log R))).congr (Eventually.of_forall fun y => by simp)
      rw [integral_sub hint_log (integrable_const _), integral_neg, integral_const_volMeasure M]
    have hRHS : (∫ t in Set.Ioi (0 : ℝ), ∫ y, F2 y t ∂M.volMeasure) =
        ∫ t in Set.Ioi (0 : ℝ),
          (rowIntegral M.volMeasure M.basePoint (R ^ 2 * t) - M.vol * Real.exp (-Real.pi * t)) / t := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      dsimp only [F2]
      have harg : ∀ y : Euc m, -Real.pi * t * (R * ‖x - y‖) ^ 2 =
          -Real.pi * (R ^ 2 * t) * ‖x - y‖ ^ 2 := fun _ => by ring
      simp_rw [harg]
      rw [integral_div,
        integral_sub (integrable_exp_volMeasure M x (mul_nonneg (sq_nonneg R) ht.le))
          (integrable_const _),
        integral_const_volMeasure M]
      have : (∫ y, Real.exp (-Real.pi * (R ^ 2 * t) * ‖x - y‖ ^ 2) ∂M.volMeasure) =
          rowIntegral M.volMeasure x (R ^ 2 * t) := rfl
      rw [this, rowIntegral_eq_basePoint M hx (R ^ 2 * t)]
    rw [hLHS, hRHS] at hfub
    linarith
  have hB_eq :
      contLogEnergy M.probMeasure * (N : ℝ) ^ 2 - (N : ℝ) ^ 2 * Real.log R =
        ((N : ℝ) / 2) * ∫ t in Set.Ioi (0 : ℝ),
          (gaussB M.volMeasure M.basePoint M.vol d N t - (N : ℝ) * Real.exp (-Real.pi * t)) / t := by
    have : IsProbabilityMeasure M.probMeasure := probMeasure_isProbabilityMeasure M
    have hW :
        contLogEnergy M.probMeasure - Real.log R =
          (1 / (2 * M.vol)) * ∫ t in Set.Ioi (0 : ℝ),
            (rowIntegral M.volMeasure M.basePoint (R ^ 2 * t) - M.vol * Real.exp (-Real.pi * t)) / t := by
      unfold contLogEnergy
      have hmem : ∀ᵐ x ∂M.probMeasure, x ∈ M.carrier := by rw [ae_iff]; exact probMeasure_compl_zero M
      have hae_x : ∀ᵐ x ∂M.probMeasure,
          (∫ y, Real.log ‖x - y‖ ∂M.probMeasure) =
            -(Real.log R + (1 / (2 * M.vol)) * ∫ t in Set.Ioi (0 : ℝ),
              (rowIntegral M.volMeasure M.basePoint (R ^ 2 * t) - M.vol * Real.exp (-Real.pi * t)) / t) := by
        filter_upwards [hmem] with x hx
        rw [integral_probMeasure]
        have hc := hcont_inner x hx
        have hA_ne : M.vol ≠ 0 := M.vol_pos.ne'
        have hc' := congrArg (fun z => M.vol⁻¹ * z) hc
        have hlhs : M.vol⁻¹ * ((- ∫ y, Real.log ‖x - y‖ ∂M.volMeasure) - M.vol * Real.log R) =
            -(M.vol⁻¹ * ∫ y, Real.log ‖x - y‖ ∂M.volMeasure) - Real.log R := by
          rw [mul_sub, mul_neg, ← mul_assoc, inv_mul_cancel₀ hA_ne, one_mul]
        have hrhs : M.vol⁻¹ * ((1 / 2 : ℝ) * ∫ t in Set.Ioi (0 : ℝ),
              (rowIntegral M.volMeasure M.basePoint (R ^ 2 * t) - M.vol * Real.exp (-Real.pi * t)) / t) =
            (1 / (2 * M.vol)) * ∫ t in Set.Ioi (0 : ℝ),
              (rowIntegral M.volMeasure M.basePoint (R ^ 2 * t) - M.vol * Real.exp (-Real.pi * t)) / t := by
          rw [← mul_assoc]; congr 1; field_simp [hA_ne]
        linarith
      rw [integral_congr_ae hae_x, integral_const]
      simp only [measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
      ring
    have hI_scale :
        (∫ t in Set.Ioi (0 : ℝ),
          (gaussB M.volMeasure M.basePoint M.vol d N t - (N : ℝ) * Real.exp (-Real.pi * t)) / t) =
        ((N : ℝ) / M.vol) * ∫ t in Set.Ioi (0 : ℝ),
          (rowIntegral M.volMeasure M.basePoint (R ^ 2 * t) - M.vol * Real.exp (-Real.pi * t)) / t := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
      unfold gaussB
      dsimp only [R]
      rw [← mul_div_assoc, mul_sub]
      congr 1; congr 1
      rw [← mul_assoc, div_mul_cancel₀ _ M.vol_pos.ne']
    rw [hI_scale]
    have hW2 := congrArg (fun z => z * (N : ℝ) ^ 2) hW
    have hmul : ((N : ℝ) / 2) * ((N : ℝ) / M.vol *
        ∫ t in Set.Ioi (0 : ℝ),
          (rowIntegral M.volMeasure M.basePoint (R ^ 2 * t) - M.vol * Real.exp (-Real.pi * t)) / t) =
        (1 / (2 * M.vol) * ∫ t in Set.Ioi (0 : ℝ),
          (rowIntegral M.volMeasure M.basePoint (R ^ 2 * t) - M.vol * Real.exp (-Real.pi * t)) / t) *
        (N : ℝ) ^ 2 := by ring
    linarith [hW2, hmul]
  have hlogR : Real.log R = (1 / (d : ℝ)) * Real.log (N : ℝ) - Real.log M.vol / (d : ℝ) := by
    show Real.log (((N : ℝ) / M.vol) ^ ((1 : ℝ) / (d : ℝ))) = _
    rw [Real.log_rpow (div_pos (Nat.cast_pos.mpr hN_pos) M.vol_pos),
      Real.log_div hN_ne M.vol_pos.ne']
    ring
  have hsub := congrArg₂ (· - ·) hH_eq hB_eq
  rw [← mul_sub, ← integral_sub hH_int hB_int] at hsub
  have hlhs_eq :
      logEnergy X.1 - contLogEnergy M.probMeasure * (N : ℝ) ^ 2 +
        (1 / (d : ℝ)) * (N : ℝ) * Real.log (N : ℝ) - (Real.log M.vol / (d : ℝ)) * (N : ℝ) =
      (logEnergy X.1 - (N : ℝ) * ((N : ℝ) - 1) * Real.log R) -
        (contLogEnergy M.probMeasure * (N : ℝ) ^ 2 - (N : ℝ) ^ 2 * Real.log R) := by
    rw [hlogR]; ring
  rw [hlhs_eq, hsub]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  unfold gaussD; ring

/-- Critical `s = d` Mellin identity with `rem N → 0` independent of `X`. -/
lemma rieszEnergy_mellin_crit {d m : ℕ} (M : HomogeneousManifold d m) (hd : 2 ≤ d) :
    ∃ rem : ℕ → ℝ, Tendsto rem atTop (nhds 0) ∧
      ∀ (N : ℕ) (X : Config M.carrier N), 2 ≤ N →
        rieszEnergy (d : ℝ) X.1 =
          (unitBallVol d / M.vol) * (N : ℝ) ^ 2 * Real.log (N : ℝ) +
          (mellinK ((d : ℝ) / 2) / M.vol) * (N : ℝ) ^ 2 *
            (manifoldCritConst M.volMeasure M.basePoint d -
              Real.log M.vol / ((d : ℝ) / 2) + rem N +
              (∫ t in Set.Ioc (0 : ℝ) 1,
                t ^ ((d : ℝ) / 2 - 1) *
                  (gaussD M.volMeasure M.basePoint M.vol d X.1 t - 1)) +
              (∫ t in Set.Ioi (1 : ℝ),
                t ^ ((d : ℝ) / 2 - 1) * (gaussH M.vol d X.1 t - 1))) := by
  have hd_pos : 0 < d := by omega
  let p : ℝ := (d : ℝ) / 2
  have hp_ge1 : (1 : ℝ) ≤ p := by
    dsimp only [p]; have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hp_pos : 0 < p := by linarith
  let rem : ℕ → ℝ := fun N =>
    (∫ u in Set.Ioc (0 : ℝ) ((microScale M.vol d N) ^ 2),
        u ^ (p - 1) * rowIntegral M.volMeasure M.basePoint u) -
      manifoldCritConst M.volMeasure M.basePoint d -
      Real.log ((microScale M.vol d N) ^ 2)
  refine ⟨rem, ?_, ?_⟩
  · obtain ⟨C₁, u₀, hC₁, _, hasymp⟩ := (t01_charts_row_integral_and_bochner.2.2.1 d m M hd).2.2.1
    have hb_cont := rowIntegral_continuousOn M
    have htail_int : IntegrableOn
        (fun u : ℝ => u ^ (p - 1) * (rowIntegral M.volMeasure M.basePoint u - u ^ (-p)))
        (Set.Ioi 1) volume := by
      let U : ℝ := max u₀ 1
      have hU_ge1 : 1 ≤ U := le_max_right _ _
      have hU_ge0 : u₀ ≤ U := le_max_left _ _
      have h1U : IntegrableOn
          (fun u : ℝ => u ^ (p - 1) * (rowIntegral M.volMeasure M.basePoint u - u ^ (-p)))
          (Set.Ioc 1 U) volume := by
        refine (ContinuousOn.integrableOn_compact isCompact_Icc ?_).mono_set Set.Ioc_subset_Icc_self
        refine ContinuousOn.mul
          (continuousOn_id.rpow_const fun u hu => Or.inl (lt_of_lt_of_le zero_lt_one hu.1).ne') ?_
        exact (hb_cont.mono fun u hu => lt_of_lt_of_le zero_lt_one hu.1).sub
          (continuousOn_id.rpow_const fun u hu => Or.inl (lt_of_lt_of_le zero_lt_one hu.1).ne')
      have hUi : IntegrableOn
          (fun u : ℝ => u ^ (p - 1) * (rowIntegral M.volMeasure M.basePoint u - u ^ (-p)))
          (Set.Ioi U) volume := by
        have hdom : IntegrableOn (fun u : ℝ => C₁ * u ^ (-2 : ℝ)) (Set.Ioi U) volume :=
          (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1)
            (lt_of_lt_of_le zero_lt_one hU_ge1)).const_mul C₁
        refine Integrable.mono' hdom ?_ ?_
        · refine ((continuousOn_id.rpow_const fun u hu =>
              Or.inl (lt_trans (lt_of_lt_of_le zero_lt_one hU_ge1) hu).ne').mul
            ((hb_cont.mono fun u hu => lt_trans (lt_of_lt_of_le zero_lt_one hU_ge1) hu).sub
              (continuousOn_id.rpow_const fun u hu =>
                Or.inl (lt_trans (lt_of_lt_of_le zero_lt_one hU_ge1) hu).ne'))).aestronglyMeasurable
            measurableSet_Ioi
        · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
          have hu_pos : 0 < u := lt_trans (lt_of_lt_of_le zero_lt_one hU_ge1) hu
          have hu_ge : u₀ ≤ u := le_trans hU_ge0 (le_of_lt hu)
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hu_pos _)]
          have ha : |rowIntegral M.volMeasure M.basePoint u - u ^ (-p)| ≤ C₁ * u ^ (-p - 1) := by
            have h0 := hasymp u hu_ge
            have h1 : (-(d : ℝ) / 2 : ℝ) = -p := by dsimp only [p]; ring
            rwa [h1] at h0
          calc u ^ (p - 1) * |rowIntegral M.volMeasure M.basePoint u - u ^ (-p)|
              ≤ u ^ (p - 1) * (C₁ * u ^ (-p - 1)) := mul_le_mul_of_nonneg_left ha (Real.rpow_nonneg hu_pos.le _)
            _ = C₁ * (u ^ (p - 1) * u ^ (-p - 1)) := by ring
            _ = C₁ * u ^ (-2 : ℝ) := by rw [← Real.rpow_add hu_pos]; congr 2; ring
      rw [← Set.Ioc_union_Ioi_eq_Ioi hU_ge1]
      exact h1U.union hUi
    have hR2_top : Tendsto (fun N : ℕ => (microScale M.vol d N) ^ 2) atTop atTop := by
      have h1 : Tendsto (fun N : ℕ => (N : ℝ) / M.vol) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_div_const M.vol_pos
      have h2 : Tendsto (fun x : ℝ => x ^ ((2 : ℝ) / (d : ℝ))) atTop atTop :=
        tendsto_rpow_atTop (div_pos zero_lt_two (Nat.cast_pos.mpr hd_pos))
      refine (h2.comp h1).congr' ?_
      filter_upwards [eventually_ge_atTop 1] with N hN
      dsimp only [Function.comp_apply, microScale]
      rw [show (((N : ℝ) / M.vol) ^ ((1 : ℝ) / (d : ℝ))) ^ 2 =
          (((N : ℝ) / M.vol) ^ ((1 : ℝ) / (d : ℝ))) ^ (2 : ℝ) by norm_cast,
        ← Real.rpow_mul (div_pos (Nat.cast_pos.mpr hN) M.vol_pos).le]
      congr 1; ring
    have hbound : ∀ᶠ N : ℕ in atTop, |rem N| ≤ C₁ / (microScale M.vol d N) ^ 2 := by
      filter_upwards [hR2_top.eventually (eventually_gt_atTop (max u₀ 1))] with N hR2
      have hR2_gt1 : 1 < (microScale M.vol d N) ^ 2 := lt_of_le_of_lt (le_max_right _ _) hR2
      have hR2_gtu0 : u₀ < (microScale M.vol d N) ^ 2 := lt_of_le_of_lt (le_max_left _ _) hR2
      let B : ℝ := (microScale M.vol d N) ^ 2
      have h01_int : IntegrableOn (fun u : ℝ => u ^ (p - 1) * rowIntegral M.volMeasure M.basePoint u)
          (Set.Ioc 0 1) volume := by
        refine Integrable.mono' (integrableOn_const (C := M.vol) (hs := measure_Ioc_lt_top.ne)) ?_ ?_
        · exact ((continuousOn_id.rpow_const fun u hu => Or.inl hu.1.ne').mul
            (hb_cont.mono Set.Ioc_subset_Ioi_self)).aestronglyMeasurable measurableSet_Ioc
        · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
          have hnn : 0 ≤ u ^ (p - 1) * rowIntegral M.volMeasure M.basePoint u :=
            mul_nonneg (Real.rpow_nonneg hu.1.le _) (integral_nonneg fun _ => Real.exp_nonneg _)
          rw [Real.norm_eq_abs, abs_of_nonneg hnn]
          calc u ^ (p - 1) * rowIntegral M.volMeasure M.basePoint u
              ≤ 1 * M.vol := mul_le_mul (Real.rpow_le_one hu.1.le hu.2 (by linarith))
                (rowIntegral_le_vol M M.basePoint hu.1) (integral_nonneg fun _ => Real.exp_nonneg _) zero_le_one
            _ = M.vol := one_mul _
      have h1B_int : IntegrableOn (fun u : ℝ => u ^ (p - 1) * rowIntegral M.volMeasure M.basePoint u)
          (Set.Ioc 1 B) volume := by
        refine (ContinuousOn.integrableOn_compact isCompact_Icc ?_).mono_set Set.Ioc_subset_Icc_self
        exact (continuousOn_id.rpow_const fun u hu => Or.inl (lt_of_lt_of_le zero_lt_one hu.1).ne').mul
          (hb_cont.mono fun u hu => lt_of_lt_of_le zero_lt_one hu.1)
      have h1B_inv : (∫ u in Set.Ioc (1 : ℝ) B, u⁻¹) = Real.log B := by
        rw [← intervalIntegral.integral_of_le hR2_gt1.le,
          integral_inv_of_pos zero_lt_one (lt_trans zero_lt_one hR2_gt1), div_one]
      have hsplit_0B :
          (∫ u in Set.Ioc (0 : ℝ) B, u ^ (p - 1) * rowIntegral M.volMeasure M.basePoint u) =
            (∫ u in Set.Ioc (0 : ℝ) 1, u ^ (p - 1) * rowIntegral M.volMeasure M.basePoint u) +
            (∫ u in Set.Ioc (1 : ℝ) B, u ^ (p - 1) * rowIntegral M.volMeasure M.basePoint u) := by
        have hdisj : Disjoint (Set.Ioc (0 : ℝ) 1) (Set.Ioc (1 : ℝ) B) :=
          Set.disjoint_left.mpr fun _ h1 h2 => not_lt_of_ge h1.2 h2.1
        rw [← setIntegral_union hdisj measurableSet_Ioc h01_int h1B_int,
          Set.Ioc_union_Ioc_eq_Ioc zero_le_one hR2_gt1.le]
      have hsplit_1i :
          (∫ u in Set.Ioi (1 : ℝ), u ^ (p - 1) * (rowIntegral M.volMeasure M.basePoint u - u ^ (-p))) =
            (∫ u in Set.Ioc (1 : ℝ) B, u ^ (p - 1) * (rowIntegral M.volMeasure M.basePoint u - u ^ (-p))) +
            (∫ u in Set.Ioi B, u ^ (p - 1) * (rowIntegral M.volMeasure M.basePoint u - u ^ (-p))) := by
        rw [← setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
          (htail_int.mono_set Set.Ioc_subset_Ioi_self)
          (htail_int.mono_set (Set.Ioi_subset_Ioi hR2_gt1.le)),
          Set.Ioc_union_Ioi_eq_Ioi hR2_gt1.le]
      have hdiff_1B :
          (∫ u in Set.Ioc (1 : ℝ) B, u ^ (p - 1) * rowIntegral M.volMeasure M.basePoint u) -
            (∫ u in Set.Ioc (1 : ℝ) B, u ^ (p - 1) * (rowIntegral M.volMeasure M.basePoint u - u ^ (-p))) =
          Real.log B := by
        rw [← integral_sub h1B_int (htail_int.mono_set Set.Ioc_subset_Ioi_self), ← h1B_inv]
        refine setIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
        have hu0 : 0 < u := lt_trans zero_lt_one hu.1
        calc u ^ (p - 1) * rowIntegral M.volMeasure M.basePoint u -
              u ^ (p - 1) * (rowIntegral M.volMeasure M.basePoint u - u ^ (-p))
            = u ^ (p - 1) * u ^ (-p) := by ring
          _ = u ^ (-1 : ℝ) := by rw [← Real.rpow_add hu0]; congr 1; ring
          _ = u⁻¹ := Real.rpow_neg_one u
      have hrem_eq : rem N = - ∫ u in Set.Ioi B,
          u ^ (p - 1) * (rowIntegral M.volMeasure M.basePoint u - u ^ (-p)) := by
        dsimp only [rem, B]
        unfold manifoldCritConst
        rw [show (-(d : ℝ) / 2 : ℝ) = -p by dsimp only [p]; ring]
        rw [hsplit_0B, hsplit_1i]
        linarith [hdiff_1B]
      rw [hrem_eq, abs_neg]
      have hBi_int : IntegrableOn (fun u : ℝ => C₁ * u ^ (-2 : ℝ)) (Set.Ioi B) volume :=
        (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) (lt_trans zero_lt_one hR2_gt1)).const_mul C₁
      calc |∫ u in Set.Ioi B, u ^ (p - 1) * (rowIntegral M.volMeasure M.basePoint u - u ^ (-p))|
          ≤ ∫ u in Set.Ioi B, ‖u ^ (p - 1) * (rowIntegral M.volMeasure M.basePoint u - u ^ (-p))‖ := by
            simpa only [Real.norm_eq_abs] using
              norm_integral_le_integral_norm
                (fun u : ℝ => u ^ (p - 1) * (rowIntegral M.volMeasure M.basePoint u - u ^ (-p)))
        _ ≤ ∫ u in Set.Ioi B, C₁ * u ^ (-2 : ℝ) := by
            refine setIntegral_mono_ae_restrict
              ((htail_int.mono_set (Set.Ioi_subset_Ioi hR2_gt1.le)).norm) hBi_int ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
            have hu_pos : 0 < u := lt_trans (lt_trans zero_lt_one hR2_gt1) hu
            have hu_ge : u₀ ≤ u := le_of_lt (lt_trans hR2_gtu0 hu)
            rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hu_pos _)]
            have ha : |rowIntegral M.volMeasure M.basePoint u - u ^ (-p)| ≤ C₁ * u ^ (-p - 1) := by
              have h0 := hasymp u hu_ge
              have h1 : (-(d : ℝ) / 2 : ℝ) = -p := by dsimp only [p]; ring
              rwa [h1] at h0
            calc u ^ (p - 1) * |rowIntegral M.volMeasure M.basePoint u - u ^ (-p)|
                ≤ u ^ (p - 1) * (C₁ * u ^ (-p - 1)) := mul_le_mul_of_nonneg_left ha (Real.rpow_nonneg hu_pos.le _)
              _ = C₁ * (u ^ (p - 1) * u ^ (-p - 1)) := by ring
              _ = C₁ * u ^ (-2 : ℝ) := by rw [← Real.rpow_add hu_pos]; congr 2; ring
        _ = C₁ / B := by
            rw [integral_const_mul,
              integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) (lt_trans zero_lt_one hR2_gt1)]
            rw [show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one]
            ring
    exact squeeze_zero_norm' hbound (tendsto_const_nhds.div_atTop hR2_top)
  · intro N X hN
    have hN_pos : 0 < N := by omega
    have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
    have hR_pos : 0 < microScale M.vol d N := microScale_pos M.vol_pos hN_pos
    let R : ℝ := microScale M.vol d N
    have hH := rieszEnergy_mellin_pos M X hN (Nat.cast_pos.mpr hd_pos)
    have hH_split :
        (∫ t in Set.Ioi (0 : ℝ), t ^ (p - 1) * (gaussH M.vol d X.1 t - 1)) =
          (∫ t in Set.Ioc (0 : ℝ) 1, t ^ (p - 1) * (gaussH M.vol d X.1 t - 1)) +
          (∫ t in Set.Ioi (1 : ℝ), t ^ (p - 1) * (gaussH M.vol d X.1 t - 1)) := by
      rw [← setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hH.1.mono_set Set.Ioc_subset_Ioi_self) (hH.1.mono_set (Set.Ioi_subset_Ioi zero_le_one)),
        Set.Ioc_union_Ioi_eq_Ioi zero_le_one]
    have hB_01_int : IntegrableOn
        (fun t : ℝ => t ^ (p - 1) * gaussB M.volMeasure M.basePoint M.vol d N t)
        (Set.Ioc 0 1) volume := by
      refine Integrable.mono' (integrableOn_const (C := (N : ℝ)) (hs := measure_Ioc_lt_top.ne)) ?_ ?_
      · refine ((continuousOn_id.rpow_const fun t ht => Or.inl ht.1.ne').mul ?_).aestronglyMeasurable
          measurableSet_Ioc
        unfold gaussB
        exact continuousOn_const.mul ((rowIntegral_continuousOn M).comp
          (continuousOn_const.mul continuousOn_id) fun t ht => mul_pos (sq_pos_of_pos hR_pos) ht.1)
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        unfold gaussB
        dsimp only [R]
        have hnn : 0 ≤ t ^ (p - 1) * ((N : ℝ) / M.vol * rowIntegral M.volMeasure M.basePoint (R ^ 2 * t)) :=
          mul_nonneg (Real.rpow_nonneg ht.1.le _)
            (mul_nonneg (div_nonneg (Nat.cast_nonneg N) M.vol_pos.le) (integral_nonneg fun _ => Real.exp_nonneg _))
        rw [Real.norm_eq_abs, abs_of_nonneg hnn]
        have hb_le := rowIntegral_le_vol M M.basePoint (mul_pos (sq_pos_of_pos hR_pos) ht.1)
        calc t ^ (p - 1) * ((N : ℝ) / M.vol * rowIntegral M.volMeasure M.basePoint (R ^ 2 * t))
            ≤ 1 * ((N : ℝ) / M.vol * M.vol) := mul_le_mul
              (Real.rpow_le_one ht.1.le ht.2 (by linarith))
              (mul_le_mul_of_nonneg_left hb_le (div_nonneg (Nat.cast_nonneg N) M.vol_pos.le))
              (mul_nonneg (div_nonneg (Nat.cast_nonneg N) M.vol_pos.le) (integral_nonneg fun _ => Real.exp_nonneg _))
              zero_le_one
          _ = (N : ℝ) := by field_simp [M.vol_pos.ne']
    have hB_01_eq :
        (∫ t in Set.Ioc (0 : ℝ) 1, t ^ (p - 1) * gaussB M.volMeasure M.basePoint M.vol d N t) =
          ∫ u in Set.Ioc (0 : ℝ) (R ^ 2), u ^ (p - 1) * rowIntegral M.volMeasure M.basePoint u := by
      have hrew : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
          t ^ (p - 1) * gaussB M.volMeasure M.basePoint M.vol d N t =
            R ^ 2 * ((R ^ 2 * t) ^ (p - 1) * rowIntegral M.volMeasure M.basePoint (R ^ 2 * t)) := by
        intro t ht
        unfold gaussB
        dsimp only
        rw [Real.mul_rpow (sq_nonneg R) ht.1.le]
        have hR2p : R ^ 2 * (R ^ 2) ^ (p - 1) = (N : ℝ) / M.vol := by
          calc R ^ 2 * (R ^ 2) ^ (p - 1)
              = (R ^ 2) ^ (1 : ℝ) * (R ^ 2) ^ (p - 1) := by rw [Real.rpow_one]
            _ = (R ^ 2) ^ p := by rw [← Real.rpow_add (sq_pos_of_pos hR_pos)]; congr 1; ring
            _ = R ^ (d : ℝ) := by
                rw [show (R ^ 2 : ℝ) = R ^ (2 : ℝ) by norm_cast, ← Real.rpow_mul hR_pos.le]
                congr 1; dsimp only [p]; ring
            _ = (N : ℝ) / M.vol := microScale_rpow_d M.vol_pos hd_pos hN_pos
        calc t ^ (p - 1) * ((N : ℝ) / M.vol * rowIntegral M.volMeasure M.basePoint (R ^ 2 * t))
            = ((N : ℝ) / M.vol) * (t ^ (p - 1) * rowIntegral M.volMeasure M.basePoint (R ^ 2 * t)) := by ring
          _ = (R ^ 2 * (R ^ 2) ^ (p - 1)) * (t ^ (p - 1) * rowIntegral M.volMeasure M.basePoint (R ^ 2 * t)) := by
              rw [hR2p]
          _ = R ^ 2 * ((R ^ 2) ^ (p - 1) * t ^ (p - 1) * rowIntegral M.volMeasure M.basePoint (R ^ 2 * t)) := by ring
      rw [setIntegral_congr_fun measurableSet_Ioc hrew, integral_const_mul]
      have hcomp := integral_Ioc_comp_mul_left (f := fun u : ℝ => u ^ (p - 1) * rowIntegral M.volMeasure M.basePoint u)
        (sq_pos_of_pos hR_pos) zero_le_one
      rw [hcomp, mul_one, mul_inv_cancel_left₀ (sq_pos_of_pos hR_pos).ne']
    have hD_01 :
        (∫ t in Set.Ioc (0 : ℝ) 1, t ^ (p - 1) * (gaussH M.vol d X.1 t - 1)) =
          (∫ t in Set.Ioc (0 : ℝ) 1, t ^ (p - 1) * (gaussD M.volMeasure M.basePoint M.vol d X.1 t - 1)) +
          (∫ t in Set.Ioc (0 : ℝ) 1, t ^ (p - 1) * gaussB M.volMeasure M.basePoint M.vol d N t) := by
      have hsub := integral_sub (hH.1.mono_set Set.Ioc_subset_Ioi_self) hB_01_int
      have heq : (∫ t in Set.Ioc (0 : ℝ) 1, t ^ (p - 1) * (gaussD M.volMeasure M.basePoint M.vol d X.1 t - 1)) =
          (∫ t in Set.Ioc (0 : ℝ) 1, t ^ (p - 1) * (gaussH M.vol d X.1 t - 1)) -
          (∫ t in Set.Ioc (0 : ℝ) 1, t ^ (p - 1) * gaussB M.volMeasure M.basePoint M.vol d N t) := by
        rw [← hsub]
        refine setIntegral_congr_fun measurableSet_Ioc fun t _ => ?_
        unfold gaussD; ring
      linarith
    have hpre_eq : M.vol ^ (-(d : ℝ) / (d : ℝ)) * (N : ℝ) ^ (1 + (d : ℝ) / (d : ℝ)) * mellinK p =
        (mellinK p / M.vol) * (N : ℝ) ^ 2 := by
      have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
      rw [neg_div, div_self hd_ne, Real.rpow_neg_one, show (1 : ℝ) + 1 = (2 : ℕ) by norm_num,
        Real.rpow_natCast]
      ring
    have hvol_eq : unitBallVol d = mellinK p / p := by
      unfold unitBallVol mellinK
      rw [Real.Gamma_add_one hp_pos.ne']
      dsimp only [p]; ring
    have hlog_R2 : Real.log (R ^ 2) = Real.log (N : ℝ) / p - Real.log M.vol / p := by
      dsimp only [R, microScale, p]
      rw [Real.log_pow, Real.log_rpow (div_pos (Nat.cast_pos.mpr hN_pos) M.vol_pos),
        Real.log_div hN_ne M.vol_pos.ne']
      have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
      field_simp [hd_ne]
      norm_num
      ring
    rw [hH.2, hpre_eq, hH_split, hD_01, hB_01_eq, hvol_eq]
    have hrem_def :
        (∫ u in Set.Ioc (0 : ℝ) (R ^ 2), u ^ (p - 1) * rowIntegral M.volMeasure M.basePoint u) =
          manifoldCritConst M.volMeasure M.basePoint d + Real.log (R ^ 2) + rem N := by
      dsimp only [rem, R]; ring
    rw [hrem_def, hlog_R2]
    ring

/-! ### Part 3: Lattice Theta Decay & Exact Epstein Zeta Identities -/

/-- Positive-definite lower bound for `‖Λ.point n‖^2` on any `UnitLattice d`. -/
lemma unitLattice_norm_sq_ge {d : ℕ} (Λ : UnitLattice d) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : Fin d → ℤ, c * ∑ i : Fin d, (n i : ℝ) ^ 2 ≤ ‖Λ.point n‖ ^ 2 := by
  by_cases hd0 : d = 0
  · subst hd0; exact ⟨1, zero_lt_one, fun _ => by simp⟩
  have hB_det_ne : Λ.basis.det ≠ 0 := by
    intro h0; have := Λ.det_abs_one; simp [h0] at this
  let sph : Set (Euc d) := Metric.sphere 0 1
  have hsph_comp : IsCompact sph := isCompact_sphere 0 1
  have hsph_ne : sph.Nonempty :=
    ⟨EuclideanSpace.single ⟨0, Nat.pos_of_ne_zero hd0⟩ 1, by simp [sph]⟩
  let qf : Euc d → ℝ := fun x => ∑ i : Fin d, (Λ.basis.mulVec x.ofLp i) ^ 2
  have hqf_cont : Continuous qf := by dsimp only [qf, Matrix.mulVec]; fun_prop
  obtain ⟨x₀, hx₀, hmin⟩ := hsph_comp.exists_isMinOn hsph_ne hqf_cont.continuousOn
  have hqf_pos : 0 < qf x₀ := by
    have hnn : 0 ≤ qf x₀ := Finset.sum_nonneg fun _ _ => sq_nonneg _
    rcases eq_or_lt_of_le hnn with heq | hlt
    · exfalso
      have hmv : Λ.basis.mulVec x₀.ofLp = 0 := by
        ext i
        have hi : (Λ.basis.mulVec x₀.ofLp i) ^ 2 = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg _).mp heq.symm i (Finset.mem_univ i)
        exact sq_eq_zero_iff.mp hi
      have hx0 : x₀.ofLp = 0 := by
        have hunit : IsUnit Λ.basis.det := isUnit_iff_ne_zero.mpr hB_det_ne
        have := congrArg (fun v => Λ.basis⁻¹.mulVec v) hmv
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec, Matrix.mulVec_zero] at this
        exact this
      have hnorm : ‖x₀‖ = 1 := by simpa [sph] using hx₀
      have hx0' : x₀ = 0 := by ext i; exact congrFun hx0 i
      rw [hx0', norm_zero] at hnorm
      exact zero_ne_one hnorm
    · exact hlt
  refine ⟨qf x₀, hqf_pos, fun n => ?_⟩
  let v : Euc d := (EuclideanSpace.equiv (Fin d) ℝ).symm (fun i => (n i : ℝ))
  have hv_sq : ∑ i : Fin d, (n i : ℝ) ^ 2 = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; refine Finset.sum_congr rfl fun i _ => ?_
    simp [v, Real.norm_eq_abs]
  have hpt_sq : ‖Λ.point n‖ ^ 2 = qf v := by
    unfold UnitLattice.point
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [v]
  rw [hv_sq, hpt_sq]
  by_cases hv0 : ‖v‖ = 0
  · simp [hv0, qf, Finset.sum_nonneg, sq_nonneg]
  · have hv_pos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv0)
    let u : Euc d := ‖v‖⁻¹ • v
    have hu_mem : u ∈ sph := by
      simp only [sph, Metric.mem_sphere, dist_zero_right, u, norm_smul, norm_inv, norm_norm]
      exact inv_mul_cancel₀ hv0
    have hle : qf x₀ ≤ qf u := hmin hu_mem
    have hscale : qf u = (‖v‖ ^ 2)⁻¹ * qf v := by
      dsimp only [qf, u]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hof : (‖v‖⁻¹ • v).ofLp = ‖v‖⁻¹ • v.ofLp := rfl
      rw [hof, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, mul_pow, inv_pow]
    rw [hscale] at hle
    have hmul := mul_le_mul_of_nonneg_left hle (sq_nonneg ‖v‖)
    rwa [← mul_assoc, mul_inv_cancel₀ (sq_pos_of_pos hv_pos).ne', one_mul, mul_comm] at hmul

/-- Summability of `n ↦ exp(-π t ‖Λ.point n‖^2)` for every `t > 0`. -/
lemma unitLattice_theta_summable {d : ℕ} (Λ : UnitLattice d) {t : ℝ} (ht : 0 < t) :
    Summable (fun n : Fin d → ℤ => Real.exp (-Real.pi * t * ‖Λ.point n‖ ^ 2)) := by
  obtain ⟨c, hc, hge⟩ := unitLattice_norm_sq_ge Λ
  have ha : 0 < Real.pi * t * c := by positivity
  refine Summable.of_nonneg_of_le (fun _ => Real.exp_nonneg _) (fun n => ?_)
    (summable_pi_int_exp_neg_mul_sum_sq d ha)
  apply Real.exp_le_exp.mpr
  have h1 := hge n
  have hpt : 0 < Real.pi * t := by positivity
  nlinarith

/-- Off-zero formula `Λ.thetaSeries t - 1 = ∑' n, if n = 0 then 0 else exp(-π t ‖Λ.point n‖^2)`. -/
lemma unitLattice_theta_sub_one_eq {d : ℕ} (Λ : UnitLattice d) {t : ℝ} (ht : 0 < t) :
    Λ.thetaSeries t - 1 =
      ∑' n : Fin d → ℤ, if n = 0 then (0 : ℝ) else Real.exp (-Real.pi * t * ‖Λ.point n‖ ^ 2) := by
  unfold UnitLattice.thetaSeries
  have hs := unitLattice_theta_summable Λ ht
  have h0 : Real.exp (-Real.pi * t * ‖Λ.point (0 : Fin d → ℤ)‖ ^ 2) = 1 := by
    have : Λ.point (0 : Fin d → ℤ) = 0 := by
      unfold UnitLattice.point; ext i; simp [Matrix.mulVec]
    simp [this]
  have hs_off : Summable (fun n : Fin d → ℤ =>
      if n = 0 then (0 : ℝ) else Real.exp (-Real.pi * t * ‖Λ.point n‖ ^ 2)) :=
    Summable.of_nonneg_of_le (fun n => by split_ifs <;> [exact le_rfl; exact Real.exp_nonneg _])
      (fun n => by split_ifs <;> [exact Real.exp_nonneg _; exact le_rfl]) hs
  have hsplit : (∑' n : Fin d → ℤ, Real.exp (-Real.pi * t * ‖Λ.point n‖ ^ 2)) =
      (∑' n : Fin d → ℤ, if n = 0 then Real.exp (-Real.pi * t * ‖Λ.point n‖ ^ 2) else 0) +
      (∑' n : Fin d → ℤ, if n = 0 then 0 else Real.exp (-Real.pi * t * ‖Λ.point n‖ ^ 2)) := by
    have h1 := Summable.tsum_add
      (summable_of_ne_finset_zero
        (f := fun n : Fin d → ℤ => if n = 0 then Real.exp (-Real.pi * t * ‖Λ.point n‖ ^ 2) else 0)
        (s := {0}) (fun n hn => by
          rw [Finset.mem_singleton] at hn; simp only [hn, ↓reduceIte]))
      hs_off
    rw [← h1]
    congr 1; ext n; by_cases hn : n = 0 <;> simp [hn]
  rw [hsplit, tsum_ite_eq, h0]
  ring

/-- `0 ≤ Λ.thetaSeries t - 1` for all `t > 0`. -/
lemma unitLattice_theta_sub_one_nonneg {d : ℕ} (Λ : UnitLattice d) {t : ℝ} (ht : 0 < t) :
    0 ≤ Λ.thetaSeries t - 1 := by
  rw [unitLattice_theta_sub_one_eq Λ ht]
  exact tsum_nonneg fun n => by split_ifs <;> [exact le_rfl; exact Real.exp_nonneg _]

/-- Exponential decay of `Λ.thetaSeries t - 1` for `t ≥ 1`. -/
lemma unitLattice_theta_sub_one_exp_decay {d : ℕ} (Λ : UnitLattice d) :
    ∃ C α : ℝ, 0 < C ∧ 0 < α ∧ ∀ t : ℝ, 1 ≤ t → Λ.thetaSeries t - 1 ≤ C * Real.exp (-α * t) := by
  obtain ⟨c, hc, hge⟩ := unitLattice_norm_sq_ge Λ
  have hhalf_pos : (0 : ℝ) < 1 / 2 := by norm_num
  let C : ℝ := Λ.thetaSeries (1 / 2)
  have hC_pos : 0 < C := by
    have := unitLattice_theta_sub_one_nonneg Λ hhalf_pos
    linarith
  refine ⟨C, Real.pi * c / 2, hC_pos, by positivity, fun t ht => ?_⟩
  rw [unitLattice_theta_sub_one_eq Λ (lt_of_lt_of_le zero_lt_one ht)]
  have hs_half := unitLattice_theta_summable Λ hhalf_pos
  have hs_off : Summable (fun n : Fin d → ℤ =>
      if n = 0 then (0 : ℝ) else Real.exp (-Real.pi * t * ‖Λ.point n‖ ^ 2)) :=
    Summable.of_nonneg_of_le (fun n => by split_ifs <;> [exact le_rfl; exact Real.exp_nonneg _])
      (fun n => by split_ifs <;> [exact Real.exp_nonneg _; exact le_rfl])
      (unitLattice_theta_summable Λ (lt_of_lt_of_le zero_lt_one ht))
  have hle_pt : ∀ n : Fin d → ℤ,
      (if n = 0 then (0 : ℝ) else Real.exp (-Real.pi * t * ‖Λ.point n‖ ^ 2)) ≤
        Real.exp (-(Real.pi * c / 2) * t) * Real.exp (-Real.pi * (1 / 2 : ℝ) * ‖Λ.point n‖ ^ 2) := by
    intro n
    by_cases hn : n = 0
    · simp only [hn, ↓reduceIte]; positivity
    · simp only [hn, ↓reduceIte]
      have hne : ∃ i : Fin d, n i ≠ 0 := by
        by_contra hall; push Not at hall; exact hn (funext hall)
      obtain ⟨i₀, hi₀⟩ := hne
      have hsum_ge1 : (1 : ℝ) ≤ ∑ i : Fin d, (n i : ℝ) ^ 2 := by
        have h1 : (1 : ℝ) ≤ (n i₀ : ℝ) ^ 2 := by
          have : (1 : ℤ) ≤ |n i₀| := Int.one_le_abs hi₀
          have : (1 : ℝ) ≤ |(n i₀ : ℝ)| := by exact_mod_cast this
          nlinarith [sq_abs (n i₀ : ℝ)]
        exact le_trans h1
          (Finset.single_le_sum (f := fun j : Fin d => (n j : ℝ) ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i₀))
      have hnorm_ge : c ≤ ‖Λ.point n‖ ^ 2 := by nlinarith [hge n]
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have ht_half : t / 2 ≤ t - 1 / 2 := by linarith
      have h1 : (Real.pi * c / 2) * t ≤ Real.pi * (t - 1 / 2) * ‖Λ.point n‖ ^ 2 := by
        calc (Real.pi * c / 2) * t
            = Real.pi * (t / 2) * c := by ring
          _ ≤ Real.pi * (t - 1 / 2) * c := by gcongr
          _ ≤ Real.pi * (t - 1 / 2) * ‖Λ.point n‖ ^ 2 := by
              have : 0 ≤ Real.pi * (t - 1 / 2) := by nlinarith [Real.pi_pos]
              gcongr
      linarith
  calc (∑' n : Fin d → ℤ, if n = 0 then (0 : ℝ) else Real.exp (-Real.pi * t * ‖Λ.point n‖ ^ 2))
      ≤ ∑' n : Fin d → ℤ, Real.exp (-(Real.pi * c / 2) * t) *
          Real.exp (-Real.pi * (1 / 2 : ℝ) * ‖Λ.point n‖ ^ 2) :=
        hs_off.tsum_le_tsum hle_pt (hs_half.mul_left _)
    _ = Real.exp (-(Real.pi * c / 2) * t) * Λ.thetaSeries (1 / 2) := by
        rw [tsum_mul_left]; rfl
    _ = C * Real.exp (-(Real.pi * c / 2) * t) := by ring

/-- Continuity of `Λ.thetaSeries` on `Set.Ioi 0`. -/
lemma unitLattice_theta_continuousOn {d : ℕ} (Λ : UnitLattice d) :
    ContinuousOn Λ.thetaSeries (Set.Ioi (0 : ℝ)) := by
  intro t₀ ht₀
  have ht_half : 0 < t₀ / 2 := half_pos ht₀
  have hmem : Set.Ici (t₀ / 2) ∈ 𝓝 t₀ := Ici_mem_nhds (half_lt_self ht₀)
  have hcont_ici : ContinuousOn Λ.thetaSeries (Set.Ici (t₀ / 2)) := by
    have hcont_sub : Continuous (fun t : Set.Ici (t₀ / 2) =>
        ∑' n : Fin d → ℤ, Real.exp (-Real.pi * t.1 * ‖Λ.point n‖ ^ 2)) := by
      refine continuous_tsum (fun n => by fun_prop) (unitLattice_theta_summable Λ ht_half) ?_
      intro n t
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      apply Real.exp_le_exp.mpr
      have ht_ge : t₀ / 2 ≤ t.1 := t.2
      have hnn : 0 ≤ Real.pi * ‖Λ.point n‖ ^ 2 := by positivity
      nlinarith
    exact continuousOn_iff_continuous_domRestrict.mpr hcont_sub
  exact (hcont_ici.continuousAt hmem).continuousWithinAt

/-- For EVERY `β : ℝ`, `(Λ.thetaSeries t - 1) * t^β` is integrable on `Set.Ioi 1`. -/
lemma unitLattice_theta_rpow_integrableOn {d : ℕ} (Λ : UnitLattice d) (β : ℝ) :
    IntegrableOn (fun t : ℝ => (Λ.thetaSeries t - 1) * t ^ β) (Set.Ioi 1) volume := by
  obtain ⟨C, α, hC, hα, hdec⟩ := unitLattice_theta_sub_one_exp_decay Λ
  obtain ⟨K, hK, hK_le⟩ := exp_neg_le_const_mul_rpow_neg (α / 2) (|β|) (half_pos hα)
  have hdom : IntegrableOn (fun t : ℝ => (C * K) * Real.exp (-(α / 2) * t)) (Set.Ioi 1) volume :=
    (integrableOn_exp_mul_Ioi (by linarith : -(α / 2) < 0) 1).const_mul (C * K)
  refine Integrable.mono' hdom ?_ ?_
  · exact (((unitLattice_theta_continuousOn Λ).mono (Set.Ioi_subset_Ioi zero_le_one)).sub
      continuousOn_const |>.mul
      (continuousOn_id.rpow_const fun t ht => Or.inl (lt_trans zero_lt_one ht).ne')).aestronglyMeasurable
      measurableSet_Ioi
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := lt_trans zero_lt_one ht
    have ht1 : (1 : ℝ) ≤ t := le_of_lt ht
    have hnn : 0 ≤ (Λ.thetaSeries t - 1) * t ^ β :=
      mul_nonneg (unitLattice_theta_sub_one_nonneg Λ ht0) (Real.rpow_nonneg ht0.le _)
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    have hexp_split : Real.exp (-α * t) = Real.exp (-(α / 2) * t) * Real.exp (-(α / 2) * t) := by
      rw [← Real.exp_add]; congr 1; ring
    have ht_beta : t ^ β ≤ t ^ |β| := Real.rpow_le_rpow_of_exponent_le ht1 (le_abs_self β)
    have hprod_le : Real.exp (-(α / 2) * t) * t ^ β ≤ K := by
      calc Real.exp (-(α / 2) * t) * t ^ β
          ≤ (K * t ^ (-|β|)) * t ^ |β| := mul_le_mul (hK_le t ht1) ht_beta (Real.rpow_nonneg ht0.le _)
            (mul_nonneg hK.le (Real.rpow_nonneg ht0.le _))
        _ = K * (t ^ (-|β|) * t ^ |β|) := by ring
        _ = K := by rw [← Real.rpow_add ht0, neg_add_cancel, Real.rpow_zero, mul_one]
    calc (Λ.thetaSeries t - 1) * t ^ β
        ≤ (C * Real.exp (-α * t)) * t ^ β := mul_le_mul_of_nonneg_right (hdec t ht1) (Real.rpow_nonneg ht0.le _)
      _ = C * Real.exp (-(α / 2) * t) * (Real.exp (-(α / 2) * t) * t ^ β) := by rw [hexp_split]; ring
      _ ≤ C * Real.exp (-(α / 2) * t) * K :=
          mul_le_mul_of_nonneg_left hprod_le (mul_nonneg hC.le (Real.exp_nonneg _))
      _ = (C * K) * Real.exp (-(α / 2) * t) := by ring

/-- Key `t ↦ t⁻¹` Poisson substitution on `Set.Ioc 0 1`:
`∫ t in Ioc 0 1, t^(q - 1) * (t^(-p) * (Λ.dual.thetaSeries t⁻¹ - 1)) = ∫ u in Ioi 1, (Λ.dual.thetaSeries u - 1) * u^(p - q - 1)`. -/
lemma unitLattice_theta_inv_integral {d : ℕ} (Λ : UnitLattice d) (q : ℝ) :
    IntegrableOn (fun t : ℝ => t ^ (q - 1) * (t ^ (-(d : ℝ) / 2) * (Λ.dual.thetaSeries t⁻¹ - 1)))
      (Set.Ioc 0 1) volume ∧
    (∫ t in Set.Ioc (0 : ℝ) 1, t ^ (q - 1) * (t ^ (-(d : ℝ) / 2) * (Λ.dual.thetaSeries t⁻¹ - 1))) =
      ∫ u in Set.Ioi (1 : ℝ), (Λ.dual.thetaSeries u - 1) * u ^ ((d : ℝ) / 2 - q - 1) := by
  let p : ℝ := (d : ℝ) / 2
  let f : ℝ → ℝ := fun u => u ^ (p - q + 1) * (Λ.dual.thetaSeries u - 1)
  have hf_int : IntegrableOn (fun u : ℝ => u ^ (-2 : ℝ) * f u) (Set.Ioi 1) volume := by
    have h1 := unitLattice_theta_rpow_integrableOn Λ.dual (p - q - 1)
    refine h1.congr_fun (fun u hu => ?_) measurableSet_Ioi
    have hu0 : 0 < u := lt_trans zero_lt_one hu
    dsimp only [f]
    calc (Λ.dual.thetaSeries u - 1) * u ^ (p - q - 1)
        = u ^ (p - q - 1) * (Λ.dual.thetaSeries u - 1) := mul_comm _ _
      _ = (u ^ (-2 : ℝ) * u ^ (p - q + 1)) * (Λ.dual.thetaSeries u - 1) := by
          congr 1; rw [← Real.rpow_add hu0]; congr 1; ring
      _ = u ^ (-2 : ℝ) * (u ^ (p - q + 1) * (Λ.dual.thetaSeries u - 1)) := by ring
  have hinv := integral_Ioc_zero_one_inv hf_int
  have hrew : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      t ^ (q - 1) * (t ^ (-(d : ℝ) / 2) * (Λ.dual.thetaSeries t⁻¹ - 1)) = f t⁻¹ := by
    intro t ht
    dsimp only [f, p]
    rw [Real.inv_rpow ht.1.le, ← Real.rpow_neg ht.1.le, ← mul_assoc, ← Real.rpow_add ht.1]
    congr 2; ring
  refine ⟨hinv.1.congr_fun (fun t ht => (hrew t ht).symm) measurableSet_Ioc, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioc hrew, hinv.2]
  refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
  have hu0 : 0 < u := lt_trans zero_lt_one hu
  dsimp only [f, p]
  calc u ^ (-2 : ℝ) * (u ^ ((d : ℝ) / 2 - q + 1) * (Λ.dual.thetaSeries u - 1))
      = (u ^ (-2 : ℝ) * u ^ ((d : ℝ) / 2 - q + 1)) * (Λ.dual.thetaSeries u - 1) := by ring
    _ = u ^ ((d : ℝ) / 2 - q - 1) * (Λ.dual.thetaSeries u - 1) := by
        congr 1; rw [← Real.rpow_add hu0]; congr 1; ring
    _ = (Λ.dual.thetaSeries u - 1) * u ^ ((d : ℝ) / 2 - q - 1) := mul_comm _ _

/-- Epstein zeta for `s > d` agrees with `Λ.epsteinZetaDirect s`. -/
lemma epsteinZeta_eq_direct {d : ℕ} (Λ : UnitLattice d) (hd : 2 ≤ d) {s : ℝ} (hs : (d : ℝ) < s) :
    Λ.epsteinZeta s = Λ.epsteinZetaDirect s := by
  let p : ℝ := (d : ℝ) / 2
  let q : ℝ := s / 2
  have hp_pos : 0 < p := by
    dsimp only [p]
    have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hqp : p < q := by dsimp only [p, q]; linarith
  have hq_pos : 0 < q := lt_trans hp_pos hqp
  have hs_ne0 : s ≠ 0 := by linarith
  have hK_pos : 0 < mellinK q := div_pos (Real.rpow_pos_of_pos Real.pi_pos _) (Real.Gamma_pos_of_pos hq_pos)
  -- Express ∫_0^∞ t^(q-1) (Θ_Λ(t) - 1) dt via Poisson on (0, 1] + (1, ∞)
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
  have hall_eq :
      (∫ t in Set.Ioi (0 : ℝ), t ^ (q - 1) * (Λ.thetaSeries t - 1)) =
        -(1 / q) + 1 / (q - p) +
          ∫ t in Set.Ioi (1 : ℝ),
            ((Λ.thetaSeries t - 1) * t ^ (q - 1) +
             (Λ.dual.thetaSeries t - 1) * t ^ (p - q - 1)) := by
    have hadd01 : IntegrableOn
        (fun t : ℝ => t ^ (q - 1) * (t ^ (-(d : ℝ) / 2) * (Λ.dual.thetaSeries t⁻¹ - 1)) + t ^ (q - p - 1))
        (Set.Ioc 0 1) volume := hinv.1.add h01_p.1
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
  -- Connect ∫_0^∞ t^(q-1) (Θ_Λ(t) - 1) dt to Λ.epsteinZetaDirect s via lintegral_tsum
  let f : (Fin d → ℤ) → ℝ → ℝ≥0∞ := fun n t =>
    ENNReal.ofReal (if n = 0 then (0 : ℝ) else t ^ (q - 1) * Real.exp (-Real.pi * t * ‖Λ.point n‖ ^ 2))
  have hf_meas : ∀ n : Fin d → ℤ, Measurable (f n) := by
    intro n; dsimp only [f]
    by_cases hn : n = 0
    · simp [hn]
    · simp only [hn, ↓reduceIte]; fun_prop
  have htonelli := lintegral_tsum (μ := volume.restrict (Set.Ioi (0 : ℝ))) (fun n => (hf_meas n).aemeasurable)
  have hLHS :
      (∫⁻ t in Set.Ioi (0 : ℝ), ∑' n : Fin d → ℤ, f n t) =
        ENNReal.ofReal (∫ t in Set.Ioi (0 : ℝ), t ^ (q - 1) * (Λ.thetaSeries t - 1)) := by
    have hpt : ∀ t ∈ Set.Ioi (0 : ℝ),
        (∑' n : Fin d → ℤ, f n t) = ENNReal.ofReal (t ^ (q - 1) * (Λ.thetaSeries t - 1)) := by
      intro t ht
      have hs_off : Summable (fun n : Fin d → ℤ =>
          if n = 0 then (0 : ℝ) else t ^ (q - 1) * Real.exp (-Real.pi * t * ‖Λ.point n‖ ^ 2)) := by
        refine Summable.of_nonneg_of_le
          (fun n => by split_ifs <;> [exact le_rfl; exact mul_nonneg (Real.rpow_nonneg ht.le _) (Real.exp_nonneg _)])
          (fun n => by
            split_ifs
            · exact mul_nonneg (Real.rpow_nonneg ht.le _) (Real.exp_nonneg _)
            · exact le_rfl)
          ((unitLattice_theta_summable Λ ht).mul_left (t ^ (q - 1)))
      rw [← ENNReal.ofReal_tsum_of_nonneg
        (fun n => by split_ifs <;> [exact le_rfl; exact mul_nonneg (Real.rpow_nonneg ht.le _) (Real.exp_nonneg _)])
        hs_off]
      congr 1
      rw [unitLattice_theta_sub_one_eq Λ ht, ← tsum_mul_left]
      congr 1; ext n; split_ifs <;> simp
    rw [setLIntegral_congr_fun measurableSet_Ioi hpt,
      ← ofReal_integral_eq_lintegral_ofReal hall_int
        (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
            exact mul_nonneg (Real.rpow_nonneg ht.le _) (unitLattice_theta_sub_one_nonneg Λ ht))]
  have hRHS_term : ∀ n : Fin d → ℤ,
      (∫⁻ t in Set.Ioi (0 : ℝ), f n t) =
        ENNReal.ofReal (if n = 0 then (0 : ℝ) else (mellinK q)⁻¹ * ‖Λ.point n‖ ^ (-s)) := by
    intro n
    dsimp only [f]
    by_cases hn : n = 0
    · simp [hn]
    · simp only [hn, ↓reduceIte]
      have hnorm_pos : 0 < ‖Λ.point n‖ := by
        obtain ⟨c, hc, hge⟩ := unitLattice_norm_sq_ge Λ
        have hne : ∃ i : Fin d, n i ≠ 0 := by
          by_contra hall; push Not at hall; exact hn (funext hall)
        obtain ⟨i₀, hi₀⟩ := hne
        have hsum_ge1 : (1 : ℝ) ≤ ∑ i : Fin d, (n i : ℝ) ^ 2 := by
          have h1 : (1 : ℝ) ≤ (n i₀ : ℝ) ^ 2 := by
            have : (1 : ℤ) ≤ |n i₀| := Int.one_le_abs hi₀
            have : (1 : ℝ) ≤ |(n i₀ : ℝ)| := by exact_mod_cast this
            nlinarith [sq_abs (n i₀ : ℝ)]
          exact le_trans h1
            (Finset.single_le_sum (f := fun j : Fin d => (n j : ℝ) ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i₀))
        have hsq : 0 < ‖Λ.point n‖ ^ 2 := by nlinarith [hge n]
        exact norm_pos_iff.mpr (by intro h0; simp [h0] at hsq)
      have hm := mellin_rpow_pos hq_pos hnorm_pos
      rw [← ofReal_integral_eq_lintegral_ofReal hm.1
        (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
            exact mul_nonneg (Real.rpow_nonneg ht.le _) (Real.exp_nonneg _))]
      congr 1
      have h2q : -2 * q = -s := by dsimp only [q]; ring
      rw [h2q] at hm
      rw [hm.2, inv_mul_cancel_left₀ hK_pos.ne']
  simp_rw [hRHS_term] at htonelli
  rw [hLHS] at htonelli
  have hsum_fin : (∑' n : Fin d → ℤ,
      ENNReal.ofReal (if n = 0 then (0 : ℝ) else (mellinK q)⁻¹ * ‖Λ.point n‖ ^ (-s))) ≠ ⊤ := by
    rw [← htonelli]; exact ENNReal.ofReal_ne_top
  have hsumm : Summable (fun n : Fin d → ℤ =>
      if n = 0 then (0 : ℝ) else (mellinK q)⁻¹ * ‖Λ.point n‖ ^ (-s)) := by
    refine ENNReal.summable_toReal hsum_fin |>.congr fun n => ?_
    rw [ENNReal.toReal_ofReal]
    split_ifs <;> [exact le_rfl; exact mul_nonneg (inv_nonneg.mpr hK_pos.le) (Real.rpow_nonneg (norm_nonneg _) _)]
  rw [← ENNReal.ofReal_tsum_of_nonneg
    (fun n => by split_ifs <;> [exact le_rfl; exact mul_nonneg (inv_nonneg.mpr hK_pos.le) (Real.rpow_nonneg (norm_nonneg _) _)])
    hsumm] at htonelli
  have hnn1 : 0 ≤ ∫ t in Set.Ioi (0 : ℝ), t ^ (q - 1) * (Λ.thetaSeries t - 1) :=
    setIntegral_nonneg measurableSet_Ioi fun t ht =>
      mul_nonneg (Real.rpow_nonneg ht.le _) (unitLattice_theta_sub_one_nonneg Λ ht)
  have hnn2 : 0 ≤ ∑' n : Fin d → ℤ, if n = 0 then (0 : ℝ) else (mellinK q)⁻¹ * ‖Λ.point n‖ ^ (-s) :=
    tsum_nonneg fun n => by split_ifs <;> [exact le_rfl; exact mul_nonneg (inv_nonneg.mpr hK_pos.le) (Real.rpow_nonneg (norm_nonneg _) _)]
  have heq := (ENNReal.ofReal_eq_ofReal_iff hnn1 hnn2).mp htonelli
  have hdir : (∑' n : Fin d → ℤ, if n = 0 then (0 : ℝ) else (mellinK q)⁻¹ * ‖Λ.point n‖ ^ (-s)) =
      (mellinK q)⁻¹ * Λ.epsteinZetaDirect s := by
    unfold UnitLattice.epsteinZetaDirect
    rw [← tsum_mul_left]; congr 1; ext n; split_ifs <;> simp
  rw [hdir] at heq
  unfold UnitLattice.epsteinZeta
  simp only [hs_ne0, ↓reduceIte]
  rw [← hall_eq, heq, mul_inv_cancel_left₀ hK_pos.ne']

/-- Epstein zeta subcritical Mellin identity (`0 < s < d`). -/
lemma epsteinZeta_eq_subcrit {d : ℕ} (Λ : UnitLattice d) {s : ℝ} (hs0 : 0 < s) (hsd : s < (d : ℝ)) :
    Λ.epsteinZeta s = mellinK (s / 2) *
      ∫ t in Set.Ioi (0 : ℝ),
        t ^ (s / 2 - 1) * (Λ.thetaSeries t - 1 - t ^ (-(d : ℝ) / 2)) := by
  let p : ℝ := (d : ℝ) / 2
  let q : ℝ := s / 2
  have hq0 : 0 < q := by dsimp only [q]; linarith
  have hqp : q < p := by dsimp only [p, q]; linarith
  have hinv := unitLattice_theta_inv_integral Λ q
  have h01_1 := integral_Ioc_zero_one_rpow (by linarith : -1 < q - 1)
  have h1i_th := unitLattice_theta_rpow_integrableOn Λ (q - 1)
  have h1i_p := integral_Ioi_one_rpow (by linarith : q - p - 1 < -1)
  have h01_rew : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      t ^ (q - 1) * (Λ.thetaSeries t - 1 - t ^ (-(d : ℝ) / 2)) =
        t ^ (q - 1) * (t ^ (-(d : ℝ) / 2) * (Λ.dual.thetaSeries t⁻¹ - 1)) - t ^ (q - 1) := by
    intro t ht
    rw [unitLattice_theta_poisson Λ ht.1]; ring
  have h1i_rew : ∀ t ∈ Set.Ioi (1 : ℝ),
      t ^ (q - 1) * (Λ.thetaSeries t - 1 - t ^ (-(d : ℝ) / 2)) =
        (Λ.thetaSeries t - 1) * t ^ (q - 1) - t ^ (q - p - 1) := by
    intro t ht
    have ht0 : 0 < t := lt_trans zero_lt_one ht
    have hpow : t ^ (q - 1) * t ^ (-(d : ℝ) / 2) = t ^ (q - p - 1) := by
      rw [← Real.rpow_add ht0]; congr 1; dsimp only [p]; ring
    linarith [hpow]
  have h01_int : IntegrableOn (fun t : ℝ => t ^ (q - 1) * (Λ.thetaSeries t - 1 - t ^ (-(d : ℝ) / 2)))
      (Set.Ioc 0 1) volume :=
    (hinv.1.sub h01_1.1).congr_fun (fun t ht => (h01_rew t ht).symm) measurableSet_Ioc
  have h1i_int : IntegrableOn (fun t : ℝ => t ^ (q - 1) * (Λ.thetaSeries t - 1 - t ^ (-(d : ℝ) / 2)))
      (Set.Ioi 1) volume :=
    (h1i_th.sub h1i_p.1).congr_fun (fun t ht => (h1i_rew t ht).symm) measurableSet_Ioi
  unfold UnitLattice.epsteinZeta
  simp only [hs0.ne', ↓reduceIte]
  congr 1
  rw [← Set.Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1),
    setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi h01_int h1i_int,
    setIntegral_congr_fun measurableSet_Ioc h01_rew,
    setIntegral_congr_fun measurableSet_Ioi h1i_rew,
    integral_sub hinv.1 h01_1.1, integral_sub h1i_th h1i_p.1,
    hinv.2, h01_1.2, h1i_p.2,
    integral_add h1i_th (unitLattice_theta_rpow_integrableOn Λ.dual (p - q - 1))]
  rw [show q - 1 + 1 = q by ring, show q - p - 1 + 1 = q - p by ring]
  ring

/-- Epstein zeta negative-exponent Mellin identity (`-2 < s < 0`). -/
lemma epsteinZeta_eq_neg {d : ℕ} (Λ : UnitLattice d) {s : ℝ} (_hs0 : -2 < s) (hs1 : s < 0) :
    Λ.epsteinZeta s = mellinK (s / 2) *
      ∫ t in Set.Ioi (0 : ℝ),
        t ^ (s / 2 - 1) * (Λ.thetaSeries t - t ^ (-(d : ℝ) / 2)) := by
  let p : ℝ := (d : ℝ) / 2
  let q : ℝ := s / 2
  have hq1 : q < 0 := by dsimp only [q]; linarith
  have hp_nn : 0 ≤ p := by dsimp only [p]; positivity
  have hinv := unitLattice_theta_inv_integral Λ q
  have h1i_th := unitLattice_theta_rpow_integrableOn Λ (q - 1)
  have h1i_1 := integral_Ioi_one_rpow (by linarith : q - 1 < -1)
  have h1i_p := integral_Ioi_one_rpow (by linarith : q - p - 1 < -1)
  have h01_rew : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      t ^ (q - 1) * (Λ.thetaSeries t - t ^ (-(d : ℝ) / 2)) =
        t ^ (q - 1) * (t ^ (-(d : ℝ) / 2) * (Λ.dual.thetaSeries t⁻¹ - 1)) := by
    intro t ht
    rw [unitLattice_theta_poisson Λ ht.1]; ring
  have h1i_rew : ∀ t ∈ Set.Ioi (1 : ℝ),
      t ^ (q - 1) * (Λ.thetaSeries t - t ^ (-(d : ℝ) / 2)) =
        (Λ.thetaSeries t - 1) * t ^ (q - 1) + t ^ (q - 1) - t ^ (q - p - 1) := by
    intro t ht
    have ht0 : 0 < t := lt_trans zero_lt_one ht
    have hpow : t ^ (q - 1) * t ^ (-(d : ℝ) / 2) = t ^ (q - p - 1) := by
      rw [← Real.rpow_add ht0]; congr 1; dsimp only [p]; ring
    linarith [hpow]
  have h01_int : IntegrableOn (fun t : ℝ => t ^ (q - 1) * (Λ.thetaSeries t - t ^ (-(d : ℝ) / 2)))
      (Set.Ioc 0 1) volume :=
    hinv.1.congr_fun (fun t ht => (h01_rew t ht).symm) measurableSet_Ioc
  have h1i_int : IntegrableOn (fun t : ℝ => t ^ (q - 1) * (Λ.thetaSeries t - t ^ (-(d : ℝ) / 2)))
      (Set.Ioi 1) volume :=
    ((h1i_th.add h1i_1.1).sub h1i_p.1).congr_fun (fun t ht => (h1i_rew t ht).symm) measurableSet_Ioi
  unfold UnitLattice.epsteinZeta
  simp only [hs1.ne, ↓reduceIte]
  congr 1
  have hadd1i : IntegrableOn (fun t : ℝ => (Λ.thetaSeries t - 1) * t ^ (q - 1) + t ^ (q - 1))
      (Set.Ioi 1) volume := h1i_th.add h1i_1.1
  rw [← Set.Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1),
    setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi h01_int h1i_int,
    setIntegral_congr_fun measurableSet_Ioc h01_rew,
    setIntegral_congr_fun measurableSet_Ioi h1i_rew,
    integral_sub hadd1i h1i_p.1, integral_add h1i_th h1i_1.1,
    hinv.2, h1i_1.2, h1i_p.2,
    integral_add h1i_th (unitLattice_theta_rpow_integrableOn Λ.dual (p - q - 1))]
  rw [show q - 1 + 1 = q by ring, show q - p - 1 + 1 = q - p by ring]
  ring

/-- Derivative of `q ↦ π^(-q) * Γ(q + 1)` at `q = 0` expressed as the Frullani--exponential integral. -/
lemma hasDerivAt_pi_neg_rpow_mul_Gamma_add_one :
    IntegrableOn (fun t : ℝ => (Real.exp (-Real.pi * t) - 1) / t) (Set.Ioc 0 1) volume ∧
    IntegrableOn (fun t : ℝ => Real.exp (-Real.pi * t) / t) (Set.Ioi 1) volume ∧
    HasDerivAt (fun q : ℝ => Real.pi ^ (-q) * Real.Gamma (q + 1))
      ((∫ t in Set.Ioc (0 : ℝ) 1, (Real.exp (-Real.pi * t) - 1) / t) +
       (∫ t in Set.Ioi (1 : ℝ), Real.exp (-Real.pi * t) / t)) 0 := by
  have hint_01_fr : IntegrableOn (fun t : ℝ => (Real.exp (-Real.pi * t) - 1) / t) (Set.Ioc 0 1) volume := by
    refine Integrable.mono' (integrableOn_const (C := Real.pi) (hs := measure_Ioc_lt_top.ne))
      (((ContinuousOn.sub (by fun_prop) continuousOn_const).div continuousOn_id
        fun t ht => ht.1.ne').aestronglyMeasurable measurableSet_Ioc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_eq_abs, abs_div, abs_of_pos ht.1, div_le_iff₀ ht.1]
    have h1 : Real.exp (-Real.pi * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos, ht.1])
    have h2 : 1 - Real.pi * t ≤ Real.exp (-Real.pi * t) := by
      have := Real.add_one_le_exp (-Real.pi * t); linarith
    rw [abs_le]; constructor <;> linarith
  have hint_1i_fr : IntegrableOn (fun t : ℝ => Real.exp (-Real.pi * t) / t) (Set.Ioi 1) volume := by
    refine Integrable.mono' (integrableOn_exp_mul_Ioi (by linarith [Real.pi_pos] : -Real.pi < 0) 1)
      ((ContinuousOn.div (by fun_prop) continuousOn_id
        fun t ht => (lt_trans zero_lt_one ht).ne').aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := lt_trans zero_lt_one ht
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (Real.exp_nonneg _) ht0.le)]
    exact div_le_self (Real.exp_nonneg _) (le_of_lt ht)
  refine ⟨hint_01_fr, hint_1i_fr, ?_⟩
  -- Represent h(q) = π^(-q) Γ(q + 1) = ∫_0^∞ t^q (π e^(-π t)) dt for q ∈ (-1/2, 1/2)
  let F : ℝ → ℝ → ℝ := fun q t => t ^ q * (Real.pi * Real.exp (-Real.pi * t))
  let F' : ℝ → ℝ → ℝ := fun q t => Real.log t * t ^ q * (Real.pi * Real.exp (-Real.pi * t))
  have hrepr : ∀ q : ℝ, -1 < q →
      Real.pi ^ (-q) * Real.Gamma (q + 1) = ∫ t in Set.Ioi (0 : ℝ), F q t := by
    intro q hq
    have hgam_eq : Real.Gamma (q + 1) = ∫ u in Set.Ioi (0 : ℝ), Real.exp (-u) * u ^ q := by
      have h := Real.Gamma_eq_integral (by linarith : 0 < q + 1)
      simpa only [add_sub_cancel_right] using h
    have hgam_int : IntegrableOn (fun u : ℝ => Real.exp (-u) * u ^ q) (Set.Ioi 0) volume := by
      have h := Real.GammaIntegral_convergent (by linarith : 0 < q + 1)
      simpa only [add_sub_cancel_right] using h
    have hchg := integrableOn_Ioi_comp_mul_left Real.pi_pos hgam_int
    have hrew : ∀ t ∈ Set.Ioi (0 : ℝ),
        F q t = Real.pi ^ (1 - q) * (Real.exp (-(Real.pi * t)) * (Real.pi * t) ^ q) := by
      intro t ht
      dsimp only [F]
      rw [Real.mul_rpow Real.pi_pos.le ht.le]
      have hpi_canc : Real.pi ^ (1 - q) * Real.pi ^ q = Real.pi := by
        rw [← Real.rpow_add Real.pi_pos, sub_add_cancel, Real.rpow_one]
      calc t ^ q * (Real.pi * Real.exp (-Real.pi * t))
          = (Real.pi ^ (1 - q) * Real.pi ^ q) * (t ^ q * Real.exp (-(Real.pi * t))) := by
            rw [hpi_canc, neg_mul]; ring
        _ = Real.pi ^ (1 - q) * (Real.exp (-(Real.pi * t)) * (Real.pi ^ q * t ^ q)) := by ring
    rw [setIntegral_congr_fun measurableSet_Ioi hrew, integral_const_mul, hchg.2, ← hgam_eq, ← mul_assoc]
    congr 1
    calc Real.pi ^ (-q)
        = Real.pi ^ ((1 - q) + (-1)) := by congr 1; ring
      _ = Real.pi ^ (1 - q) * Real.pi⁻¹ := by rw [Real.rpow_add Real.pi_pos, Real.rpow_neg_one]
  -- Dominated bound for F' q t on q ∈ Metric.ball 0 (1/2)
  let bound : ℝ → ℝ := fun t =>
    if t ≤ 1 then 4 * Real.pi * t ^ (-3 / 4 : ℝ) else Real.pi * t ^ (3 / 2 : ℝ) * Real.exp (-Real.pi * t)
  have hbound_int : IntegrableOn bound (Set.Ioi 0) volume := by
    have h01 : IntegrableOn bound (Set.Ioc 0 1) volume := by
      have hpow : IntegrableOn (fun t : ℝ => 4 * Real.pi * t ^ (-3 / 4 : ℝ)) (Set.Ioc 0 1) volume :=
        (integral_Ioc_zero_one_rpow (by norm_num : (-1 : ℝ) < -3 / 4)).1.const_mul _
      refine hpow.congr_fun (fun t ht => ?_) measurableSet_Ioc
      dsimp only [bound]; simp only [ht.2, ↓reduceIte]
    have h1i : IntegrableOn bound (Set.Ioi 1) volume := by
      obtain ⟨K, hK, hK_le⟩ := exp_neg_le_const_mul_rpow_neg (Real.pi / 2) (3 / 2 : ℝ) (half_pos Real.pi_pos)
      have hdom : IntegrableOn (fun t : ℝ => (Real.pi * K) * Real.exp (-(Real.pi / 2) * t)) (Set.Ioi 1) volume :=
        (integrableOn_exp_mul_Ioi (by linarith [Real.pi_pos] : -(Real.pi / 2) < 0) 1).const_mul _
      have h1i_raw : IntegrableOn (fun t : ℝ => Real.pi * t ^ (3 / 2 : ℝ) * Real.exp (-Real.pi * t))
          (Set.Ioi 1) volume := by
        refine Integrable.mono' hdom
          ((continuousOn_const.mul (continuousOn_id.rpow_const fun t ht => Or.inl (lt_trans zero_lt_one ht).ne')
            |>.mul (by fun_prop)).aestronglyMeasurable measurableSet_Ioi) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have ht0 : 0 < t := lt_trans zero_lt_one ht
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        have hexp : Real.exp (-Real.pi * t) = Real.exp (-(Real.pi / 2) * t) * Real.exp (-(Real.pi / 2) * t) := by
          rw [← Real.exp_add]; congr 1; ring
        have hprod : Real.exp (-(Real.pi / 2) * t) * t ^ (3 / 2 : ℝ) ≤ K := by
          calc Real.exp (-(Real.pi / 2) * t) * t ^ (3 / 2 : ℝ)
              ≤ (K * t ^ (-(3 / 2 : ℝ))) * t ^ (3 / 2 : ℝ) :=
                mul_le_mul_of_nonneg_right (hK_le t (le_of_lt ht)) (Real.rpow_nonneg ht0.le _)
            _ = K := by rw [mul_assoc, ← Real.rpow_add ht0, neg_add_cancel, Real.rpow_zero, mul_one]
        calc Real.pi * t ^ (3 / 2 : ℝ) * Real.exp (-Real.pi * t)
            = Real.pi * Real.exp (-(Real.pi / 2) * t) * (Real.exp (-(Real.pi / 2) * t) * t ^ (3 / 2 : ℝ)) := by
              rw [hexp]; ring
          _ ≤ Real.pi * Real.exp (-(Real.pi / 2) * t) * K :=
              mul_le_mul_of_nonneg_left hprod (by positivity)
          _ = (Real.pi * K) * Real.exp (-(Real.pi / 2) * t) := by ring
      refine h1i_raw.congr_fun (fun t ht => ?_) measurableSet_Ioi
      dsimp only [bound]; simp only [not_le.mpr ht, ↓reduceIte]
    rw [← Set.Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1)]
    exact h01.union h1i
  have hF0_int : IntegrableOn (F 0) (Set.Ioi 0) volume := by
    have h1 : IntegrableOn (fun t : ℝ => Real.pi * Real.exp (-Real.pi * t)) (Set.Ioi 0) volume :=
      (integrableOn_exp_mul_Ioi (by linarith [Real.pi_pos] : -Real.pi < 0) 0).const_mul _
    refine h1.congr_fun (fun t _ => ?_) measurableSet_Ioi
    dsimp only [F]; simp
  have hderiv_int := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Set.Ioi (0 : ℝ))) (F := F) (F' := F') (x₀ := 0) (s := Metric.ball (0 : ℝ) (1 / 2))
    (bound := bound)
    (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 2))
    (Eventually.of_forall fun q => by
      have : Measurable (F q) := by dsimp only [F]; fun_prop
      exact this.aestronglyMeasurable)
    hF0_int
    (by
      have : Measurable (F' 0) := by dsimp only [F']; fun_prop
      exact this.aestronglyMeasurable)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      intro q hq
      have hq_abs : |q| < 1 / 2 := by simpa [Real.dist_eq] using hq
      have hq_lo : -1 / 2 < q := by linarith [(abs_lt.mp hq_abs).1]
      have hq_hi : q < 1 / 2 := (abs_lt.mp hq_abs).2
      dsimp only [F', bound]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht _),
        abs_of_pos (mul_pos Real.pi_pos (Real.exp_pos _))]
      by_cases ht1 : t ≤ 1
      · simp only [ht1, ↓reduceIte]
        have hlog_le : |Real.log t| ≤ 4 * t ^ (-1 / 4 : ℝ) := by
          rw [abs_of_nonpos (Real.log_nonpos ht.le ht1)]
          have h1 : -Real.log t = 4 * Real.log (t ^ (-1 / 4 : ℝ)) := by
            rw [Real.log_rpow ht]; ring
          rw [h1]
          have h2 : Real.log (t ^ (-1 / 4 : ℝ)) ≤ t ^ (-1 / 4 : ℝ) :=
            le_trans (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos ht _)) (by linarith)
          linarith
        have hpow_le : t ^ q ≤ t ^ (-1 / 2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge ht ht1 hq_lo.le
        have hexp_le : Real.exp (-Real.pi * t) ≤ 1 := by
          have : 0 ≤ Real.pi * t := mul_nonneg Real.pi_pos.le (le_of_lt ht)
          exact Real.exp_le_one_iff.mpr (by linarith)
        have hmul1 : |Real.log t| * t ^ q ≤ (4 * t ^ (-1 / 4 : ℝ)) * t ^ (-1 / 2 : ℝ) :=
          mul_le_mul hlog_le hpow_le (Real.rpow_nonneg ht.le _)
            (mul_nonneg (by norm_num) (Real.rpow_nonneg ht.le _))
        have hmul2 : Real.pi * Real.exp (-Real.pi * t) ≤ Real.pi * 1 :=
          mul_le_mul_of_nonneg_left hexp_le Real.pi_pos.le
        calc |Real.log t| * t ^ q * (Real.pi * Real.exp (-Real.pi * t))
            ≤ ((4 * t ^ (-1 / 4 : ℝ)) * t ^ (-1 / 2 : ℝ)) * (Real.pi * 1) :=
              mul_le_mul hmul1 hmul2 (by positivity)
                (mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg ht.le _)) (Real.rpow_nonneg ht.le _))
          _ = 4 * Real.pi * (t ^ (-1 / 4 : ℝ) * t ^ (-1 / 2 : ℝ)) := by ring
          _ = 4 * Real.pi * t ^ (-3 / 4 : ℝ) := by
              rw [← Real.rpow_add ht]; congr 2; norm_num
      · simp only [ht1, ↓reduceIte]
        push Not at ht1
        have hlog_le : |Real.log t| ≤ t := by
          rw [abs_of_nonneg (Real.log_nonneg ht1.le)]
          exact le_trans (Real.log_le_sub_one_of_pos ht) (by linarith)
        have hpow_le : t ^ q ≤ t ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le ht1.le hq_hi.le
        calc |Real.log t| * t ^ q * (Real.pi * Real.exp (-Real.pi * t))
            ≤ t * t ^ (1 / 2 : ℝ) * (Real.pi * Real.exp (-Real.pi * t)) := by gcongr
          _ = Real.pi * (t ^ (1 : ℝ) * t ^ (1 / 2 : ℝ)) * Real.exp (-Real.pi * t) := by
              rw [Real.rpow_one]; ring
          _ = Real.pi * t ^ (3 / 2 : ℝ) * Real.exp (-Real.pi * t) := by
              rw [← Real.rpow_add ht]; congr 3; norm_num)
    hbound_int
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      intro q _
      dsimp only [F, F']
      have hd := (hasDerivAt_id q).const_rpow ht
      simpa only [id_eq, mul_one, mul_comm (t ^ q)] using hd.mul_const (Real.pi * Real.exp (-Real.pi * t)))
  -- Transfer HasDerivAt from ∫ F q t to π^(-q) Γ(q + 1)
  have hderiv_h : HasDerivAt (fun q : ℝ => Real.pi ^ (-q) * Real.Gamma (q + 1))
      (∫ t in Set.Ioi (0 : ℝ), Real.log t * (Real.pi * Real.exp (-Real.pi * t))) 0 := by
    have heq_ev : (fun q : ℝ => Real.pi ^ (-q) * Real.Gamma (q + 1)) =ᶠ[𝓝 0]
        (fun q : ℝ => ∫ t in Set.Ioi (0 : ℝ), F q t) := by
      filter_upwards [Ioi_mem_nhds (by norm_num : (-1 : ℝ) < 0)] with q hq
      exact hrepr q hq
    have hd0 := hderiv_int.2.congr_of_eventuallyEq heq_ev
    have hval : (∫ t in Set.Ioi (0 : ℝ), F' 0 t) =
        ∫ t in Set.Ioi (0 : ℝ), Real.log t * (Real.pi * Real.exp (-Real.pi * t)) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
      dsimp only [F']; simp
    rwa [hval] at hd0
  -- Evaluate ∫_0^∞ log t * (π e^(-π t)) dt by integration by parts on [ε, 1] and [1, R]
  have hF'0_int0 : IntegrableOn (F' 0) (Set.Ioi 0) volume := hderiv_int.1
  have hF'0_int : IntegrableOn (fun t : ℝ => Real.log t * (Real.pi * Real.exp (-Real.pi * t)))
      (Set.Ioi 0) volume :=
    hF'0_int0.congr_fun (fun t _ => by dsimp only [F']; simp) measurableSet_Ioi
  have hIBP_01 :
      (∫ t in Set.Ioc (0 : ℝ) 1, Real.log t * (Real.pi * Real.exp (-Real.pi * t))) =
        ∫ t in Set.Ioc (0 : ℝ) 1, (Real.exp (-Real.pi * t) - 1) / t := by
    have hlim_L : Tendsto (fun n : ℕ =>
        ∫ t in (1 / ((n : ℝ) + 2))..(1 : ℝ), Real.log t * (Real.pi * Real.exp (-Real.pi * t)))
        atTop (nhds (∫ t in Set.Ioc (0 : ℝ) 1, Real.log t * (Real.pi * Real.exp (-Real.pi * t)))) := by
      have h1 : ∀ n : ℕ, (∫ t in (1 / ((n : ℝ) + 2))..(1 : ℝ),
            Real.log t * (Real.pi * Real.exp (-Real.pi * t))) =
          ∫ t in Set.Ioc (0 : ℝ) 1,
            Set.indicator (Set.Ioc (1 / ((n : ℝ) + 2)) 1)
              (fun t => Real.log t * (Real.pi * Real.exp (-Real.pi * t))) t := by
        intro n
        have hle : 1 / ((n : ℝ) + 2) ≤ 1 := div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
        have hsub : Set.Ioc (1 / ((n : ℝ) + 2)) 1 ⊆ Set.Ioc (0 : ℝ) 1 := fun t ht =>
          ⟨lt_trans (by positivity) ht.1, ht.2⟩
        rw [intervalIntegral.integral_of_le hle, integral_indicator measurableSet_Ioc,
          Measure.restrict_restrict measurableSet_Ioc, Set.inter_eq_left.mpr hsub]
      simp_rw [h1]
      have hint : IntegrableOn (fun t : ℝ => Real.log t * (Real.pi * Real.exp (-Real.pi * t)))
          (Set.Ioc (0 : ℝ) 1) volume := hF'0_int.mono_set Set.Ioc_subset_Ioi_self
      refine tendsto_integral_of_dominated_convergence (fun t => ‖Real.log t * (Real.pi * Real.exp (-Real.pi * t))‖)
        (fun n => hint.aestronglyMeasurable.indicator measurableSet_Ioc) hint.norm
        (fun n => Eventually.of_forall fun t => by
          by_cases ht : t ∈ Set.Ioc (1 / ((n : ℝ) + 2)) 1
          · rw [Set.indicator_of_mem ht]
          · rw [Set.indicator_of_notMem ht, norm_zero]; exact norm_nonneg _) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have hev : ∀ᶠ n : ℕ in atTop, t ∈ Set.Ioc (1 / ((n : ℝ) + 2)) 1 := by
        have hlim0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
        filter_upwards [hlim0.eventually (gt_mem_nhds ht.1)] with n hn
        exact ⟨hn, ht.2⟩
      exact tendsto_const_nhds.congr' (hev.mono fun n hn => (Set.indicator_of_mem hn _).symm)
    have hlim_R : Tendsto (fun n : ℕ =>
        ∫ t in (1 / ((n : ℝ) + 2))..(1 : ℝ), (Real.exp (-Real.pi * t) - 1) / t)
        atTop (nhds (∫ t in Set.Ioc (0 : ℝ) 1, (Real.exp (-Real.pi * t) - 1) / t)) := by
      have h1 : ∀ n : ℕ, (∫ t in (1 / ((n : ℝ) + 2))..(1 : ℝ), (Real.exp (-Real.pi * t) - 1) / t) =
          ∫ t in Set.Ioc (0 : ℝ) 1,
            Set.indicator (Set.Ioc (1 / ((n : ℝ) + 2)) 1) (fun t => (Real.exp (-Real.pi * t) - 1) / t) t := by
        intro n
        have hle : 1 / ((n : ℝ) + 2) ≤ 1 := div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
        have hsub : Set.Ioc (1 / ((n : ℝ) + 2)) 1 ⊆ Set.Ioc (0 : ℝ) 1 := fun t ht =>
          ⟨lt_trans (by positivity) ht.1, ht.2⟩
        rw [intervalIntegral.integral_of_le hle, integral_indicator measurableSet_Ioc,
          Measure.restrict_restrict measurableSet_Ioc, Set.inter_eq_left.mpr hsub]
      simp_rw [h1]
      refine tendsto_integral_of_dominated_convergence (fun t => ‖(Real.exp (-Real.pi * t) - 1) / t‖)
        (fun n => hint_01_fr.aestronglyMeasurable.indicator measurableSet_Ioc) hint_01_fr.norm
        (fun n => Eventually.of_forall fun t => by
          by_cases ht : t ∈ Set.Ioc (1 / ((n : ℝ) + 2)) 1
          · rw [Set.indicator_of_mem ht]
          · rw [Set.indicator_of_notMem ht, norm_zero]; exact norm_nonneg _) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have hev : ∀ᶠ n : ℕ in atTop, t ∈ Set.Ioc (1 / ((n : ℝ) + 2)) 1 := by
        have hlim0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
        filter_upwards [hlim0.eventually (gt_mem_nhds ht.1)] with n hn
        exact ⟨hn, ht.2⟩
      exact tendsto_const_nhds.congr' (hev.mono fun n hn => (Set.indicator_of_mem hn _).symm)
    have hftc : ∀ n : ℕ,
        (∫ t in (1 / ((n : ℝ) + 2))..(1 : ℝ), Real.log t * (Real.pi * Real.exp (-Real.pi * t))) =
          -(1 - Real.exp (-Real.pi * (1 / ((n : ℝ) + 2)))) * Real.log (1 / ((n : ℝ) + 2)) +
          ∫ t in (1 / ((n : ℝ) + 2))..(1 : ℝ), (Real.exp (-Real.pi * t) - 1) / t := by
      intro n
      let a : ℝ := 1 / ((n : ℝ) + 2)
      have ha_pos : 0 < a := by positivity
      have ha_le : a ≤ 1 := div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
      have hderiv : ∀ t ∈ Set.uIcc a 1,
          HasDerivAt (fun x : ℝ => (1 - Real.exp (-Real.pi * x)) * Real.log x)
            (Real.log t * (Real.pi * Real.exp (-Real.pi * t)) - (Real.exp (-Real.pi * t) - 1) / t) t := by
        intro t ht
        rw [Set.uIcc_of_le ha_le] at ht
        have ht0 : 0 < t := lt_of_lt_of_le ha_pos ht.1
        have h1 : HasDerivAt (fun x : ℝ => 1 - Real.exp (-Real.pi * x))
            (Real.pi * Real.exp (-Real.pi * t)) t := by
          have ha1 := ((hasDerivAt_id t).const_mul (-Real.pi)).exp
          have ha2 := (hasDerivAt_const t (1 : ℝ)).sub ha1
          exact ha2.congr_deriv (by simp only [id_eq]; ring)
        have h2 : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log ht0.ne'
        exact (h1.mul h2).congr_deriv (by field_simp [ht0.ne']; ring)
      have hcont_i : ContinuousOn (fun t : ℝ =>
          Real.log t * (Real.pi * Real.exp (-Real.pi * t)) - (Real.exp (-Real.pi * t) - 1) / t)
          (Set.uIcc a 1) := by
        rw [Set.uIcc_of_le ha_le]
        refine ContinuousOn.sub ?_ ?_
        · exact (Real.continuousOn_log.mono fun t ht => (lt_of_lt_of_le ha_pos ht.1).ne').mul (by fun_prop)
        · exact (ContinuousOn.sub (by fun_prop) continuousOn_const).div continuousOn_id
            fun t ht => (lt_of_lt_of_le ha_pos ht.1).ne'
      have hint_sub := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont_i.intervalIntegrable)
      have hint1 : IntervalIntegrable (fun t : ℝ => Real.log t * (Real.pi * Real.exp (-Real.pi * t))) volume a 1 := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [Set.uIcc_of_le ha_le]
        exact (Real.continuousOn_log.mono fun t ht => (lt_of_lt_of_le ha_pos ht.1).ne').mul (by fun_prop)
      have hint2 : IntervalIntegrable (fun t : ℝ => (Real.exp (-Real.pi * t) - 1) / t) volume a 1 := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [Set.uIcc_of_le ha_le]
        exact (ContinuousOn.sub (by fun_prop) continuousOn_const).div continuousOn_id
          fun t ht => (lt_of_lt_of_le ha_pos ht.1).ne'
      rw [intervalIntegral.integral_sub hint1 hint2, Real.log_one, mul_zero, zero_sub] at hint_sub
      linarith
    have hbdry : Tendsto (fun n : ℕ =>
        -(1 - Real.exp (-Real.pi * (1 / ((n : ℝ) + 2)))) * Real.log (1 / ((n : ℝ) + 2))) atTop (nhds 0) := by
      have hnorm_le : ∀ n : ℕ,
          ‖-(1 - Real.exp (-Real.pi * (1 / ((n : ℝ) + 2)))) * Real.log (1 / ((n : ℝ) + 2))‖ ≤
            2 * Real.pi / Real.sqrt ((n : ℝ) + 2) := by
        intro n
        let a : ℝ := 1 / ((n : ℝ) + 2)
        have ha_pos : 0 < a := by positivity
        have ha_le : a ≤ 1 := div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
        have h1 : 0 ≤ 1 - Real.exp (-Real.pi * a) := by
          have := Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos, ha_pos] : -Real.pi * a ≤ 0); linarith
        have h2 : 1 - Real.exp (-Real.pi * a) ≤ Real.pi * a := by
          have := Real.add_one_le_exp (-Real.pi * a); linarith
        have hlog : |Real.log a| ≤ 2 * a ^ (-1 / 2 : ℝ) := by
          rw [abs_of_nonpos (Real.log_nonpos ha_pos.le ha_le)]
          have : -Real.log a = 2 * Real.log (a ^ (-1 / 2 : ℝ)) := by rw [Real.log_rpow ha_pos]; ring
          rw [this]
          have := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos ha_pos (-1 / 2 : ℝ))
          linarith
        rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg h1]
        calc (1 - Real.exp (-Real.pi * a)) * |Real.log a|
            ≤ (Real.pi * a) * (2 * a ^ (-1 / 2 : ℝ)) := mul_le_mul h2 hlog (abs_nonneg _) (by positivity)
          _ = 2 * Real.pi * (a ^ (1 : ℝ) * a ^ (-1 / 2 : ℝ)) := by rw [Real.rpow_one]; ring
          _ = 2 * Real.pi * a ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add ha_pos]; congr 2; norm_num
          _ = 2 * Real.pi / Real.sqrt ((n : ℝ) + 2) := by
              dsimp only [a]
              rw [one_div, Real.inv_rpow (by positivity), ← Real.sqrt_eq_rpow, div_eq_mul_inv]
      have hlim_s : Tendsto (fun n : ℕ => 2 * Real.pi / Real.sqrt ((n : ℝ) + 2)) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop
          (Real.tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop))
      exact squeeze_zero_norm hnorm_le hlim_s
    have hlim_sum := hbdry.add hlim_R
    rw [zero_add] at hlim_sum
    exact tendsto_nhds_unique hlim_L (hlim_sum.congr fun n => (hftc n).symm)
  have hIBP_1i :
      (∫ t in Set.Ioi (1 : ℝ), Real.log t * (Real.pi * Real.exp (-Real.pi * t))) =
        ∫ t in Set.Ioi (1 : ℝ), Real.exp (-Real.pi * t) / t := by
    have hlim_L : Tendsto (fun n : ℕ =>
        ∫ t in (1 : ℝ)..((n : ℝ) + 2), Real.log t * (Real.pi * Real.exp (-Real.pi * t)))
        atTop (nhds (∫ t in Set.Ioi (1 : ℝ), Real.log t * (Real.pi * Real.exp (-Real.pi * t)))) := by
      have h1 : ∀ n : ℕ, (∫ t in (1 : ℝ)..((n : ℝ) + 2),
            Real.log t * (Real.pi * Real.exp (-Real.pi * t))) =
          ∫ t in Set.Ioi (1 : ℝ),
            Set.indicator (Set.Ioc (1 : ℝ) ((n : ℝ) + 2))
              (fun t => Real.log t * (Real.pi * Real.exp (-Real.pi * t))) t := by
        intro n
        have hle : (1 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        rw [intervalIntegral.integral_of_le hle, integral_indicator measurableSet_Ioc,
          Measure.restrict_restrict measurableSet_Ioc, Set.inter_eq_left.mpr Set.Ioc_subset_Ioi_self]
      simp_rw [h1]
      have hint := hF'0_int.mono_set (Set.Ioi_subset_Ioi zero_le_one)
      refine tendsto_integral_of_dominated_convergence (fun t => ‖Real.log t * (Real.pi * Real.exp (-Real.pi * t))‖)
        (fun n => hint.aestronglyMeasurable.indicator measurableSet_Ioc) hint.norm
        (fun n => Eventually.of_forall fun t => by
          by_cases ht : t ∈ Set.Ioc (1 : ℝ) ((n : ℝ) + 2)
          · rw [Set.indicator_of_mem ht]
          · rw [Set.indicator_of_notMem ht, norm_zero]; exact norm_nonneg _) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have hev : ∀ᶠ n : ℕ in atTop, t ∈ Set.Ioc (1 : ℝ) ((n : ℝ) + 2) := by
        filter_upwards [(tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop).eventually
          (eventually_ge_atTop t)] with n hn
        exact ⟨ht, hn⟩
      exact tendsto_const_nhds.congr' (hev.mono fun n hn => (Set.indicator_of_mem hn _).symm)
    have hlim_R : Tendsto (fun n : ℕ =>
        ∫ t in (1 : ℝ)..((n : ℝ) + 2), Real.exp (-Real.pi * t) / t)
        atTop (nhds (∫ t in Set.Ioi (1 : ℝ), Real.exp (-Real.pi * t) / t)) := by
      have h1 : ∀ n : ℕ, (∫ t in (1 : ℝ)..((n : ℝ) + 2), Real.exp (-Real.pi * t) / t) =
          ∫ t in Set.Ioi (1 : ℝ),
            Set.indicator (Set.Ioc (1 : ℝ) ((n : ℝ) + 2)) (fun t => Real.exp (-Real.pi * t) / t) t := by
        intro n
        have hle : (1 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        rw [intervalIntegral.integral_of_le hle, integral_indicator measurableSet_Ioc,
          Measure.restrict_restrict measurableSet_Ioc, Set.inter_eq_left.mpr Set.Ioc_subset_Ioi_self]
      simp_rw [h1]
      refine tendsto_integral_of_dominated_convergence (fun t => ‖Real.exp (-Real.pi * t) / t‖)
        (fun n => hint_1i_fr.aestronglyMeasurable.indicator measurableSet_Ioc) hint_1i_fr.norm
        (fun n => Eventually.of_forall fun t => by
          by_cases ht : t ∈ Set.Ioc (1 : ℝ) ((n : ℝ) + 2)
          · rw [Set.indicator_of_mem ht]
          · rw [Set.indicator_of_notMem ht, norm_zero]; exact norm_nonneg _) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have hev : ∀ᶠ n : ℕ in atTop, t ∈ Set.Ioc (1 : ℝ) ((n : ℝ) + 2) := by
        filter_upwards [(tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop).eventually
          (eventually_ge_atTop t)] with n hn
        exact ⟨ht, hn⟩
      exact tendsto_const_nhds.congr' (hev.mono fun n hn => (Set.indicator_of_mem hn _).symm)
    have hftc : ∀ n : ℕ,
        (∫ t in (1 : ℝ)..((n : ℝ) + 2), Real.log t * (Real.pi * Real.exp (-Real.pi * t))) =
          -Real.exp (-Real.pi * ((n : ℝ) + 2)) * Real.log ((n : ℝ) + 2) +
          ∫ t in (1 : ℝ)..((n : ℝ) + 2), Real.exp (-Real.pi * t) / t := by
      intro n
      let B : ℝ := (n : ℝ) + 2
      have hB : (1 : ℝ) ≤ B := by dsimp only [B]; linarith [Nat.cast_nonneg (α := ℝ) n]
      have hderiv : ∀ t ∈ Set.uIcc 1 B,
          HasDerivAt (fun x : ℝ => -Real.exp (-Real.pi * x) * Real.log x)
            (Real.log t * (Real.pi * Real.exp (-Real.pi * t)) - Real.exp (-Real.pi * t) / t) t := by
        intro t ht
        rw [Set.uIcc_of_le hB] at ht
        have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht.1
        have h1 : HasDerivAt (fun x : ℝ => -Real.exp (-Real.pi * x))
            (Real.pi * Real.exp (-Real.pi * t)) t := by
          have ha1 := (((hasDerivAt_id t).const_mul (-Real.pi)).exp).neg
          exact ha1.congr_deriv (by simp only [id_eq]; ring)
        have h2 : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log ht0.ne'
        exact (h1.mul h2).congr_deriv (by field_simp [ht0.ne']; ring)
      have hcont_i : ContinuousOn (fun t : ℝ =>
          Real.log t * (Real.pi * Real.exp (-Real.pi * t)) - Real.exp (-Real.pi * t) / t)
          (Set.uIcc 1 B) := by
        rw [Set.uIcc_of_le hB]
        refine ContinuousOn.sub ?_ ?_
        · exact (Real.continuousOn_log.mono fun t ht => (lt_of_lt_of_le zero_lt_one ht.1).ne').mul (by fun_prop)
        · exact (by fun_prop : ContinuousOn (fun t : ℝ => Real.exp (-Real.pi * t)) _).div continuousOn_id
            fun t ht => (lt_of_lt_of_le zero_lt_one ht.1).ne'
      have hint_sub := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont_i.intervalIntegrable)
      have hint1 : IntervalIntegrable (fun t : ℝ => Real.log t * (Real.pi * Real.exp (-Real.pi * t))) volume 1 B := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [Set.uIcc_of_le hB]
        exact (Real.continuousOn_log.mono fun t ht => (lt_of_lt_of_le zero_lt_one ht.1).ne').mul (by fun_prop)
      have hint2 : IntervalIntegrable (fun t : ℝ => Real.exp (-Real.pi * t) / t) volume 1 B := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [Set.uIcc_of_le hB]
        exact (by fun_prop : ContinuousOn (fun t : ℝ => Real.exp (-Real.pi * t)) _).div continuousOn_id
          fun t ht => (lt_of_lt_of_le zero_lt_one ht.1).ne'
      rw [intervalIntegral.integral_sub hint1 hint2, Real.log_one, mul_zero, sub_zero] at hint_sub
      linarith
    have hbdry : Tendsto (fun n : ℕ =>
        -Real.exp (-Real.pi * ((n : ℝ) + 2)) * Real.log ((n : ℝ) + 2)) atTop (nhds 0) := by
      obtain ⟨K, hK, hK_le⟩ := exp_neg_le_const_mul_rpow_neg Real.pi 2 Real.pi_pos
      have hnorm_le : ∀ n : ℕ,
          ‖-Real.exp (-Real.pi * ((n : ℝ) + 2)) * Real.log ((n : ℝ) + 2)‖ ≤ K / ((n : ℝ) + 2) := by
        intro n
        let B : ℝ := (n : ℝ) + 2
        have hB : 1 ≤ B := by dsimp only [B]; linarith [Nat.cast_nonneg (α := ℝ) n]
        have hB0 : 0 < B := lt_of_lt_of_le zero_lt_one hB
        rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (Real.exp_pos _),
          abs_of_nonneg (Real.log_nonneg hB)]
        have hlog : Real.log B ≤ B := le_trans (Real.log_le_sub_one_of_pos hB0) (by linarith)
        calc Real.exp (-Real.pi * B) * Real.log B
            ≤ (K * B ^ (-2 : ℝ)) * B := mul_le_mul (hK_le B hB) hlog (Real.log_nonneg hB) (by positivity)
          _ = K * (B ^ (-2 : ℝ) * B ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
          _ = K * B ^ (-1 : ℝ) := by congr 1; rw [← Real.rpow_add hB0]; congr 1; norm_num
          _ = K / B := by rw [Real.rpow_neg_one, div_eq_mul_inv]
      exact squeeze_zero_norm hnorm_le
        (tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop))
    have hlim_sum := hbdry.add hlim_R
    rw [zero_add] at hlim_sum
    exact tendsto_nhds_unique hlim_L (hlim_sum.congr fun n => (hftc n).symm)
  have hval_eq :
      (∫ t in Set.Ioi (0 : ℝ), Real.log t * (Real.pi * Real.exp (-Real.pi * t))) =
        (∫ t in Set.Ioc (0 : ℝ) 1, (Real.exp (-Real.pi * t) - 1) / t) +
        (∫ t in Set.Ioi (1 : ℝ), Real.exp (-Real.pi * t) / t) := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1),
      setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hF'0_int.mono_set Set.Ioc_subset_Ioi_self) (hF'0_int.mono_set (Set.Ioi_subset_Ioi zero_le_one)),
      hIBP_01, hIBP_1i]
  rwa [hval_eq] at hderiv_h

/-- Exact derivative `Z'_Λ(0) = Λ.epsteinZetaDerivZero` for every `UnitLattice d` (`d ≥ 2`). -/
lemma epsteinZeta_hasDerivAt_zero {d : ℕ} (Λ : UnitLattice d) (hd : 2 ≤ d) :
    HasDerivAt Λ.epsteinZeta Λ.epsteinZetaDerivZero 0 := by
  let p : ℝ := (d : ℝ) / 2
  have hp_pos : 0 < p := by
    dsimp only [p]
    have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  let F : ℝ → ℝ := fun q =>
    ∫ t in Set.Ioi (1 : ℝ),
      ((Λ.thetaSeries t - 1) * t ^ (q - 1) + (Λ.dual.thetaSeries t - 1) * t ^ (p - q - 1))
  let h : ℝ → ℝ := fun q => Real.pi ^ (-q) * Real.Gamma (q + 1)
  let g : ℝ → ℝ := fun q => (h q)⁻¹
  -- Continuity of F at 0 via dominated convergence
  have hF_cont : ContinuousAt F 0 := by
    let bound : ℝ → ℝ := fun t =>
      (Λ.thetaSeries t - 1) * t ^ (-1 / 2 : ℝ) + (Λ.dual.thetaSeries t - 1) * t ^ (p - 1 / 2)
    have hbound_int : IntegrableOn bound (Set.Ioi 1) volume :=
      (unitLattice_theta_rpow_integrableOn Λ (-1 / 2 : ℝ)).add
        (unitLattice_theta_rpow_integrableOn Λ.dual (p - 1 / 2))
    refine continuousAt_of_dominated (bound := bound) ?_ ?_ hbound_int ?_
    · exact Eventually.of_forall fun q =>
        ((unitLattice_theta_rpow_integrableOn Λ (q - 1)).add
          (unitLattice_theta_rpow_integrableOn Λ.dual (p - q - 1))).aestronglyMeasurable
    · filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)] with q hq
      have hq_abs : |q| < 1 / 2 := by simpa [Real.dist_eq] using hq
      have hq_lo : -1 / 2 < q := by linarith [(abs_lt.mp hq_abs).1]
      have hq_hi : q < 1 / 2 := (abs_lt.mp hq_abs).2
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : 0 < t := lt_trans zero_lt_one ht
      have ht1 : (1 : ℝ) ≤ t := le_of_lt ht
      have hnn : 0 ≤ (Λ.thetaSeries t - 1) * t ^ (q - 1) +
          (Λ.dual.thetaSeries t - 1) * t ^ (p - q - 1) :=
        add_nonneg
          (mul_nonneg (unitLattice_theta_sub_one_nonneg Λ ht0) (Real.rpow_nonneg ht0.le _))
          (mul_nonneg (unitLattice_theta_sub_one_nonneg Λ.dual ht0) (Real.rpow_nonneg ht0.le _))
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      dsimp only [bound]
      refine add_le_add ?_ ?_
      · exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le ht1 (by linarith))
          (unitLattice_theta_sub_one_nonneg Λ ht0)
      · exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le ht1 (by linarith))
          (unitLattice_theta_sub_one_nonneg Λ.dual ht0)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : 0 < t := lt_trans zero_lt_one ht
      refine ContinuousAt.add ?_ ?_
      · exact continuousAt_const.mul
          (ContinuousAt.rpow continuousAt_const (continuousAt_id.sub continuousAt_const) (Or.inl ht0.ne'))
      · exact continuousAt_const.mul
          (ContinuousAt.rpow continuousAt_const
            ((continuousAt_const.sub continuousAt_id).sub continuousAt_const) (Or.inl ht0.ne'))
  -- Differentiability of g at 0
  have hh := hasDerivAt_pi_neg_rpow_mul_Gamma_add_one
  have hh0 : h 0 = 1 := by dsimp only [h]; simp
  have hg_deriv : HasDerivAt g (-((∫ t in Set.Ioc (0 : ℝ) 1, (Real.exp (-Real.pi * t) - 1) / t) +
      (∫ t in Set.Ioi (1 : ℝ), Real.exp (-Real.pi * t) / t))) 0 := by
    have hinv := hh.2.2.inv (by simp : Real.pi ^ (-(0 : ℝ)) * Real.Gamma ((0 : ℝ) + 1) ≠ 0)
    convert hinv using 1
    simp
  have hg0 : g 0 = 1 := by dsimp only [g]; rw [hh0, inv_one]
  -- Differentiability of q ↦ q * F q at 0 (only requires ContinuousAt F 0!)
  have hqF_deriv : HasDerivAt (fun q : ℝ => q * F q) (F 0) 0 := by
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have hlim : Tendsto (fun t : ℝ => F t) (𝓝[≠] 0) (nhds (F 0)) :=
      hF_cont.tendsto.mono_left nhdsWithin_le_nhds
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [Set.mem_compl_iff, Set.mem_singleton_iff] at ht
    simp [smul_eq_mul, ht]
  -- Differentiability of q ↦ -1 + q / (q - p) + q * F q at 0
  have hrat_deriv : HasDerivAt (fun q : ℝ => q / (q - p)) (-1 / p) 0 := by
    have h1 := (hasDerivAt_id (0 : ℝ)).div ((hasDerivAt_id (0 : ℝ)).sub_const p) (by simp; linarith)
    exact h1.congr_deriv (by simp only [id_eq]; field_simp [hp_pos.ne']; ring)
  have hbrack_deriv : HasDerivAt (fun q : ℝ => -1 + q / (q - p) + q * F q) (-1 / p + F 0) 0 := by
    have h1 := ((hasDerivAt_const (0 : ℝ) (-1 : ℝ)).add hrat_deriv).add hqF_deriv
    exact h1.congr_deriv (by ring)
  -- Product rule for G q = g q * (-1 + q / (q - p) + q * F q) at 0
  have hG_deriv : HasDerivAt (fun q : ℝ => g q * (-1 + q / (q - p) + q * F q))
      (((∫ t in Set.Ioc (0 : ℝ) 1, (Real.exp (-Real.pi * t) - 1) / t) +
        (∫ t in Set.Ioi (1 : ℝ), Real.exp (-Real.pi * t) / t)) + (-1 / p + F 0)) 0 := by
    have hprod := hg_deriv.mul hbrack_deriv
    exact hprod.congr_deriv (by rw [hg0]; ring)
  -- Chain rule for s ↦ G (s / 2) at s = 0
  have hcomp_deriv : HasDerivAt (fun s : ℝ => g (s / 2) * (-1 + (s / 2) / (s / 2 - p) + (s / 2) * F (s / 2)))
      ((1 / 2 : ℝ) * (((∫ t in Set.Ioc (0 : ℝ) 1, (Real.exp (-Real.pi * t) - 1) / t) +
        (∫ t in Set.Ioi (1 : ℝ), Real.exp (-Real.pi * t) / t)) + (-1 / p + F 0))) 0 := by
    have hhalf : HasDerivAt (fun s : ℝ => s / 2) (1 / 2 : ℝ) 0 := (hasDerivAt_id (0 : ℝ)).div_const 2
    have hG0 : HasDerivAt (fun q : ℝ => g q * (-1 + q / (q - p) + q * F q))
        (((∫ t in Set.Ioc (0 : ℝ) 1, (Real.exp (-Real.pi * t) - 1) / t) +
          (∫ t in Set.Ioi (1 : ℝ), Real.exp (-Real.pi * t) / t)) + (-1 / p + F 0)) ((0 : ℝ) / 2) := by
      simpa only [zero_div] using hG_deriv
    have hc := HasDerivAt.comp (0 : ℝ) hG0 hhalf
    exact hc.congr_deriv (by ring)
  -- Show Λ.epsteinZeta s = G (s / 2) for all s near 0
  have heq_ev : Λ.epsteinZeta =ᶠ[𝓝 0]
      (fun s : ℝ => g (s / 2) * (-1 + (s / 2) / (s / 2 - p) + (s / 2) * F (s / 2))) := by
    filter_upwards [Ioo_mem_nhds (by norm_num : (-2 : ℝ) < 0) (by linarith : (0 : ℝ) < 2 * p)] with s hs
    unfold UnitLattice.epsteinZeta
    by_cases hs0 : s = 0
    · subst hs0; simp [hg0]
    · simp only [hs0, ↓reduceIte]
      dsimp only [g, h, mellinK, F, p]
      have hq_ne : s / 2 ≠ 0 := by intro h0; apply hs0; linarith
      have hG : Real.Gamma (s / 2 + 1) = (s / 2) * Real.Gamma (s / 2) := Real.Gamma_add_one hq_ne
      have hG1_pos : 0 < Real.Gamma (s / 2 + 1) := Real.Gamma_pos_of_pos (by linarith [hs.1])
      have hG_ne : Real.Gamma (s / 2) ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hG; linarith
      have hpi_inv : (Real.pi ^ (-(s / 2)))⁻¹ = Real.pi ^ (s / 2) := by
        rw [Real.rpow_neg Real.pi_pos.le, inv_inv]
      rw [mul_inv, hpi_inv, hG, mul_inv]
      field_simp [hq_ne, hG_ne]
  -- Re-check: let's match the derivative value to Λ.epsteinZetaDerivZero!
  have hval_eq :
      (1 / 2 : ℝ) * (((∫ t in Set.Ioc (0 : ℝ) 1, (Real.exp (-Real.pi * t) - 1) / t) +
        (∫ t in Set.Ioi (1 : ℝ), Real.exp (-Real.pi * t) / t)) + (-1 / p + F 0)) =
        Λ.epsteinZetaDerivZero := by
    unfold UnitLattice.epsteinZetaDerivZero
    congr 1
    have hinv := unitLattice_theta_inv_integral Λ 0
    have h1i_th := unitLattice_theta_rpow_integrableOn Λ (-1 : ℝ)
    have h1i_p := integral_Ioi_one_rpow (by linarith : -p - 1 < -1)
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
      (hinv.1.add hh.1).congr_fun (fun t ht => (h01_rew t ht).symm) measurableSet_Ioc
    have h1i_int : IntegrableOn
        (fun t : ℝ => (Λ.thetaSeries t - 1 - t ^ (-(d : ℝ) / 2) + Real.exp (-Real.pi * t)) / t)
        (Set.Ioi 1) volume :=
      ((h1i_th.sub h1i_p.1).add hh.2.1).congr_fun (fun t ht => (h1i_rew t ht).symm) measurableSet_Ioi
    have hsub1i : IntegrableOn (fun t : ℝ => (Λ.thetaSeries t - 1) * t ^ (-1 : ℝ) - t ^ (-p - 1))
        (Set.Ioi 1) volume := h1i_th.sub h1i_p.1
    rw [← Set.Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1),
      setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi h01_int h1i_int,
      setIntegral_congr_fun measurableSet_Ioc h01_rew,
      setIntegral_congr_fun measurableSet_Ioi h1i_rew,
      integral_add hinv.1 hh.1, integral_add hsub1i hh.2.1,
      integral_sub h1i_th h1i_p.1, hinv.2, h1i_p.2]
    have hF0_eq : F 0 =
        (∫ t in Set.Ioi (1 : ℝ), (Λ.thetaSeries t - 1) * t ^ (-1 : ℝ)) +
        (∫ u in Set.Ioi (1 : ℝ), (Λ.dual.thetaSeries u - 1) * u ^ ((d : ℝ) / 2 - 0 - 1)) := by
      dsimp only [F, p]
      rw [integral_add (unitLattice_theta_rpow_integrableOn Λ (0 - 1))
        (unitLattice_theta_rpow_integrableOn Λ.dual ((d : ℝ) / 2 - 0 - 1))]
      simp only [zero_sub]
    rw [hF0_eq, show -p - 1 + 1 = -p by ring]
    field_simp [hp_pos.ne']
    ring
  rw [← hval_eq]
  exact hcomp_deriv.congr_of_eventuallyEq heq_ev

/-! ### Part 4: Analytic-Continuation Pole Cancellation (`s → d⁻`) & Target 02 -/

/-- Equivalent representation of `Λ.epsteinRegularPart` via Poisson summation:
`Λ.epsteinRegularPart = -(1 / p) + ∫_{1}^∞ ((Θ_Λ(t) - 1) t^(p-1) + (Θ_{Λ^*}(t) - 1) t^(-1)) dt`. -/
lemma epsteinRegularPart_eq_poisson {d : ℕ} (Λ : UnitLattice d) (hd : 2 ≤ d) :
    let p : ℝ := (d : ℝ) / 2
    Λ.epsteinRegularPart = -(1 / p) +
      ∫ t in Set.Ioi (1 : ℝ),
        ((Λ.thetaSeries t - 1) * t ^ (p - 1) + (Λ.dual.thetaSeries t - 1) * t ^ (-1 : ℝ)) := by
  intro p
  have hp_pos : 0 < p := by
    dsimp only [p]
    have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hinv := unitLattice_theta_inv_integral Λ p
  have h01_1 := integral_Ioc_zero_one_rpow (by linarith : -1 < p - 1)
  have h1i_th := unitLattice_theta_rpow_integrableOn Λ (p - 1)
  have h1i_dual := unitLattice_theta_rpow_integrableOn Λ.dual (-1 : ℝ)
  have h01_rew : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      t ^ (p - 1) * (Λ.thetaSeries t - 1 - t ^ (-(d : ℝ) / 2)) =
        t ^ (p - 1) * (t ^ (-(d : ℝ) / 2) * (Λ.dual.thetaSeries t⁻¹ - 1)) - t ^ (p - 1) := by
    intro t ht; rw [unitLattice_theta_poisson Λ ht.1]; ring
  unfold UnitLattice.epsteinRegularPart
  rw [setIntegral_congr_fun measurableSet_Ioc h01_rew, integral_sub hinv.1 h01_1.1,
    hinv.2, h01_1.2, integral_add h1i_th h1i_dual]
  have h1 : (∫ t in Set.Ioi (1 : ℝ), t ^ (p - 1) * (Λ.thetaSeries t - 1)) =
      ∫ t in Set.Ioi (1 : ℝ), (Λ.thetaSeries t - 1) * t ^ (p - 1) :=
    setIntegral_congr_fun measurableSet_Ioi fun _ _ => mul_comm _ _
  have h2 : ((d : ℝ) / 2 - p - 1 : ℝ) = -1 := by dsimp only [p]; ring
  rw [h1, h2, show p - 1 + 1 = p by ring]
  field_simp [hp_pos.ne']
  ring

/-- Exact pole-cancellation limit `lim_{s → d⁻} [I_s(M) + A^(-s/d) Z_Λ(s)] = C_{d,d}(M)`. -/
lemma pole_cancellation_tendsto {d m : ℕ} (M : HomogeneousManifold d m) (Λ : UnitLattice d)
    (hd : 2 ≤ d) :
    Tendsto
      (fun s : ℝ => contRieszEnergy M.probMeasure s + M.vol ^ (-s / (d : ℝ)) * Λ.epsteinZeta s)
      (𝓝[<] (d : ℝ))
      (nhds (criticalEnergyConst M.volMeasure M.basePoint M.vol Λ)) := by
  let p : ℝ := (d : ℝ) / 2
  have hp_ge1 : (1 : ℝ) ≤ p := by
    dsimp only [p]
    have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hp_pos : 0 < p := by linarith
  -- Auxiliary functions of q = s / 2
  let cM : ℝ → ℝ := fun q =>
    (∫ u in Set.Ioc (0 : ℝ) 1, u ^ (q - 1) * rowIntegral M.volMeasure M.basePoint u) +
    (∫ u in Set.Ioi (1 : ℝ), u ^ (q - 1) * (rowIntegral M.volMeasure M.basePoint u - u ^ (-p)))
  let jL : ℝ → ℝ := fun q =>
    -(1 / q) + ∫ t in Set.Ioi (1 : ℝ),
      ((Λ.thetaSeries t - 1) * t ^ (q - 1) + (Λ.dual.thetaSeries t - 1) * t ^ (p - q - 1))
  -- 1. Decomposition for s ∈ (0, d)
  have hdecomp : ∀ s ∈ Set.Ioo (0 : ℝ) (d : ℝ),
      contRieszEnergy M.probMeasure s + M.vol ^ (-s / (d : ℝ)) * Λ.epsteinZeta s =
        (mellinK (s / 2) / M.vol) * cM (s / 2) +
        M.vol ^ (-(s / 2) / p) * mellinK (s / 2) * jL (s / 2) +
        mellinK (s / 2) * ((M.vol⁻¹ - M.vol ^ (-(s / 2) / p)) / (p - s / 2)) := by
    intro s hs
    have hs0 : 0 < s := hs.1
    have hsd : s < (d : ℝ) := hs.2
    let q : ℝ := s / 2
    have hq0 : 0 < q := by dsimp only [q]; linarith
    have hqp : q < p := by dsimp only [p, q]; linarith
    have hC := contRieszEnergy_mellin_subcrit M hd hs0 hsd
    have h1i_pow := integral_Ioi_one_rpow (by linarith : q - p - 1 < -1)
    have h1i_b : IntegrableOn (fun u : ℝ => u ^ (q - 1) * rowIntegral M.volMeasure M.basePoint u)
        (Set.Ioi 1) volume := hC.1.mono_set (Set.Ioi_subset_Ioi zero_le_one)
    have h1i_sub :
        (∫ u in Set.Ioi (1 : ℝ), u ^ (q - 1) * rowIntegral M.volMeasure M.basePoint u) =
          (∫ u in Set.Ioi (1 : ℝ), u ^ (q - 1) * (rowIntegral M.volMeasure M.basePoint u - u ^ (-p))) +
          1 / (p - q) := by
      have hdiff := integral_sub h1i_b h1i_pow.1
      have hcongr :
          (∫ u in Set.Ioi (1 : ℝ), (u ^ (q - 1) * rowIntegral M.volMeasure M.basePoint u - u ^ (q - p - 1))) =
            ∫ u in Set.Ioi (1 : ℝ), u ^ (q - 1) * (rowIntegral M.volMeasure M.basePoint u - u ^ (-p)) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
        have hu0 : 0 < u := lt_trans zero_lt_one hu
        have hpow : u ^ (q - 1) * u ^ (-p) = u ^ (q - p - 1) := by
          rw [← Real.rpow_add hu0]; congr 1; ring
        linarith [hpow]
      rw [hcongr, h1i_pow.2, show q - p - 1 + 1 = -(p - q) by ring] at hdiff
      have hne_pq : p - q ≠ 0 := by linarith
      have hneg : -1 / -(p - q) = 1 / (p - q) := by field_simp [hne_pq]
      linarith [hdiff, hneg]
    have hI_s : contRieszEnergy M.probMeasure s = (mellinK q / M.vol) * (1 / (p - q) + cM q) := by
      rw [hC.2, ← Set.Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1),
        setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
          (hC.1.mono_set Set.Ioc_subset_Ioi_self) h1i_b, h1i_sub]
      dsimp only [cM, q]; ring
    have hZ_s : Λ.epsteinZeta s = mellinK q * (-1 / (p - q) + jL q) := by
      unfold UnitLattice.epsteinZeta
      simp only [hs0.ne', ↓reduceIte]
      dsimp only [jL, p, q]
      have hne1 : s / 2 - (d : ℝ) / 2 ≠ 0 := by linarith
      have hne2 : (d : ℝ) / 2 - s / 2 ≠ 0 := by linarith
      have hne3 : s - (d : ℝ) ≠ 0 := by linarith
      have : (1 : ℝ) / (s / 2 - (d : ℝ) / 2) = -1 / ((d : ℝ) / 2 - s / 2) := by
        field_simp [hne1, hne2, hne3]
        ring
      rw [this]; ring
    have hpow_eq : -s / (d : ℝ) = -q / p := by dsimp only [p, q]; ring
    rw [hI_s, hZ_s, hpow_eq]
    have hne : p - q ≠ 0 := by linarith
    have hA_ne : M.vol ≠ 0 := M.vol_pos.ne'
    dsimp only [q]
    field_simp [hne, hA_ne]
    ring
  -- 2. Limit of q = s / 2 as s → d⁻ is q → p⁻
  have hq_lim : Tendsto (fun s : ℝ => s / 2) (𝓝[<] (d : ℝ)) (𝓝[<] p) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h1 : Continuous (fun s : ℝ => s / 2) := continuous_id.div_const 2
      exact (h1.tendsto (d : ℝ)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs
      dsimp only [p]; exact div_lt_div_of_pos_right hs zero_lt_two
  -- 3. Limit of mellinK q as q → p⁻
  have hK_lim : Tendsto mellinK (𝓝[<] p) (nhds (mellinK p)) := by
    have hcont : ContinuousAt mellinK p := by
      unfold mellinK
      refine ContinuousAt.div (ContinuousAt.rpow continuousAt_const continuousAt_id (Or.inl Real.pi_pos.ne')) ?_
        (Real.Gamma_pos_of_pos hp_pos).ne'
      exact (Real.differentiableAt_Gamma (fun m => by
        have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m; linarith)).continuousAt
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  -- 4. Limit of cM q as q → p⁻ is manifoldCritConst M.volMeasure M.basePoint d
  have hcM_lim : Tendsto cM (𝓝[<] p) (nhds (manifoldCritConst M.volMeasure M.basePoint d)) := by
    obtain ⟨C₁, u₀, hC₁, _, hasymp⟩ := (t01_charts_row_integral_and_bochner.2.2.1 d m M hd).2.2.1
    have hb_cont := rowIntegral_continuousOn M
    have hlim_01 : Tendsto
        (fun q : ℝ => ∫ u in Set.Ioc (0 : ℝ) 1, u ^ (q - 1) * rowIntegral M.volMeasure M.basePoint u)
        (𝓝[<] p)
        (nhds (∫ u in Set.Ioc (0 : ℝ) 1, u ^ (p - 1) * rowIntegral M.volMeasure M.basePoint u)) := by
      have hdom : IntegrableOn (fun u : ℝ => M.vol * u ^ (p / 2 - 1)) (Set.Ioc 0 1) volume :=
        (integral_Ioc_zero_one_rpow (by linarith : -1 < p / 2 - 1)).1.const_mul M.vol
      refine tendsto_integral_filter_of_dominated_convergence (fun u => M.vol * u ^ (p / 2 - 1))
        ?_ ?_ hdom ?_
      · exact Eventually.of_forall fun q =>
          ((continuousOn_id.rpow_const fun u hu => Or.inl hu.1.ne').mul
            (hb_cont.mono Set.Ioc_subset_Ioi_self)).aestronglyMeasurable measurableSet_Ioc
      · filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (half_lt_self hp_pos))] with q hq
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
        have hnn : 0 ≤ u ^ (q - 1) * rowIntegral M.volMeasure M.basePoint u :=
          mul_nonneg (Real.rpow_nonneg hu.1.le _) (integral_nonneg fun _ => Real.exp_nonneg _)
        rw [Real.norm_eq_abs, abs_of_nonneg hnn, mul_comm M.vol]
        exact mul_le_mul (Real.rpow_le_rpow_of_exponent_ge hu.1 hu.2 (by linarith [Set.mem_Ioi.mp hq]))
          (rowIntegral_le_vol M M.basePoint hu.1) (integral_nonneg fun _ => Real.exp_nonneg _)
          (Real.rpow_nonneg hu.1.le _)
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
        have h1 : ContinuousAt (fun q : ℝ => u ^ (q - 1) * rowIntegral M.volMeasure M.basePoint u) p :=
          (ContinuousAt.rpow continuousAt_const (continuousAt_id.sub continuousAt_const) (Or.inl hu.1.ne')).mul
            continuousAt_const
        exact h1.tendsto.mono_left nhdsWithin_le_nhds
    have hlim_1i : Tendsto
        (fun q : ℝ => ∫ u in Set.Ioi (1 : ℝ), u ^ (q - 1) * (rowIntegral M.volMeasure M.basePoint u - u ^ (-p)))
        (𝓝[<] p)
        (nhds (∫ u in Set.Ioi (1 : ℝ), u ^ (p - 1) * (rowIntegral M.volMeasure M.basePoint u - u ^ (-p)))) := by
      have hdom : IntegrableOn
          (fun u : ℝ => u ^ (p - 1) * |rowIntegral M.volMeasure M.basePoint u - u ^ (-p)|)
          (Set.Ioi 1) volume := by
        let U : ℝ := max u₀ 1
        have hU_ge1 : 1 ≤ U := le_max_right _ _
        have hU_ge0 : u₀ ≤ U := le_max_left _ _
        have h1U : IntegrableOn
            (fun u : ℝ => u ^ (p - 1) * |rowIntegral M.volMeasure M.basePoint u - u ^ (-p)|)
            (Set.Ioc 1 U) volume := by
          refine (ContinuousOn.integrableOn_compact isCompact_Icc ?_).mono_set Set.Ioc_subset_Icc_self
          exact (continuousOn_id.rpow_const fun u hu => Or.inl (lt_of_lt_of_le zero_lt_one hu.1).ne').mul
            (((hb_cont.mono fun u hu => lt_of_lt_of_le zero_lt_one hu.1).sub
              (continuousOn_id.rpow_const fun u hu => Or.inl (lt_of_lt_of_le zero_lt_one hu.1).ne')).abs)
        have hUi : IntegrableOn
            (fun u : ℝ => u ^ (p - 1) * |rowIntegral M.volMeasure M.basePoint u - u ^ (-p)|)
            (Set.Ioi U) volume := by
          have hd2 : IntegrableOn (fun u : ℝ => C₁ * u ^ (-2 : ℝ)) (Set.Ioi U) volume :=
            (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1)
              (lt_of_lt_of_le zero_lt_one hU_ge1)).const_mul C₁
          refine Integrable.mono' hd2 ?_ ?_
          · exact ((continuousOn_id.rpow_const fun u hu =>
                Or.inl (lt_trans (lt_of_lt_of_le zero_lt_one hU_ge1) hu).ne').mul
              (((hb_cont.mono fun u hu => lt_trans (lt_of_lt_of_le zero_lt_one hU_ge1) hu).sub
                (continuousOn_id.rpow_const fun u hu =>
                  Or.inl (lt_trans (lt_of_lt_of_le zero_lt_one hU_ge1) hu).ne')).abs)).aestronglyMeasurable
              measurableSet_Ioi
          · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
            have hu_pos : 0 < u := lt_trans (lt_of_lt_of_le zero_lt_one hU_ge1) hu
            rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hu_pos.le _) (abs_nonneg _))]
            have ha : |rowIntegral M.volMeasure M.basePoint u - u ^ (-p)| ≤ C₁ * u ^ (-p - 1) := by
              have h0 := hasymp u (le_trans hU_ge0 (le_of_lt hu))
              have h1 : (-(d : ℝ) / 2 : ℝ) = -p := by dsimp only [p]; ring
              rwa [h1] at h0
            calc u ^ (p - 1) * |rowIntegral M.volMeasure M.basePoint u - u ^ (-p)|
                ≤ u ^ (p - 1) * (C₁ * u ^ (-p - 1)) := mul_le_mul_of_nonneg_left ha (Real.rpow_nonneg hu_pos.le _)
              _ = C₁ * (u ^ (p - 1) * u ^ (-p - 1)) := by ring
              _ = C₁ * u ^ (-2 : ℝ) := by rw [← Real.rpow_add hu_pos]; congr 2; ring
        rw [← Set.Ioc_union_Ioi_eq_Ioi hU_ge1]
        exact h1U.union hUi
      refine tendsto_integral_filter_of_dominated_convergence
        (fun u => u ^ (p - 1) * |rowIntegral M.volMeasure M.basePoint u - u ^ (-p)|)
        ?_ ?_ hdom ?_
      · exact Eventually.of_forall fun q =>
          ((continuousOn_id.rpow_const fun u hu => Or.inl (lt_trans zero_lt_one hu).ne').mul
            ((hb_cont.mono (Set.Ioi_subset_Ioi zero_le_one)).sub
              (continuousOn_id.rpow_const fun u hu => Or.inl (lt_trans zero_lt_one hu).ne'))).aestronglyMeasurable
            measurableSet_Ioi
      · filter_upwards [self_mem_nhdsWithin] with q hq
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
        have hu0 : 0 < u := lt_trans zero_lt_one hu
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hu0 _)]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_exponent_le (le_of_lt hu) (by linarith [hq.out])) (abs_nonneg _)
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
        have hu0 : 0 < u := lt_trans zero_lt_one hu
        have h1 : ContinuousAt (fun q : ℝ => u ^ (q - 1) * (rowIntegral M.volMeasure M.basePoint u - u ^ (-p))) p :=
          (ContinuousAt.rpow continuousAt_const (continuousAt_id.sub continuousAt_const) (Or.inl hu0.ne')).mul
            continuousAt_const
        exact h1.tendsto.mono_left nhdsWithin_le_nhds
    have hadd := hlim_01.add hlim_1i
    convert hadd using 1
    unfold manifoldCritConst; dsimp only [p]
    congr 1; congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun _ _ => ?_
    rw [show (-(d : ℝ) / 2 : ℝ) = -((d : ℝ) / 2) by ring]
  -- 5. Limit of jL q as q → p⁻ is Λ.epsteinRegularPart
  have hjL_lim : Tendsto jL (𝓝[<] p) (nhds Λ.epsteinRegularPart) := by
    have h1 : Tendsto (fun q : ℝ => -(1 / q)) (𝓝[<] p) (nhds (-(1 / p))) :=
      (((continuousAt_const.div continuousAt_id hp_pos.ne').neg).tendsto).mono_left nhdsWithin_le_nhds
    have h2 : Tendsto
        (fun q : ℝ => ∫ t in Set.Ioi (1 : ℝ),
          ((Λ.thetaSeries t - 1) * t ^ (q - 1) + (Λ.dual.thetaSeries t - 1) * t ^ (p - q - 1)))
        (𝓝[<] p)
        (nhds (∫ t in Set.Ioi (1 : ℝ),
          ((Λ.thetaSeries t - 1) * t ^ (p - 1) + (Λ.dual.thetaSeries t - 1) * t ^ (-1 : ℝ)))) := by
      let bound : ℝ → ℝ := fun t =>
        (Λ.thetaSeries t - 1) * t ^ (p - 1) + (Λ.dual.thetaSeries t - 1) * t ^ (p - 1)
      have hbound_int : IntegrableOn bound (Set.Ioi 1) volume :=
        (unitLattice_theta_rpow_integrableOn Λ (p - 1)).add
          (unitLattice_theta_rpow_integrableOn Λ.dual (p - 1))
      refine tendsto_integral_filter_of_dominated_convergence bound ?_ ?_ hbound_int ?_
      · exact Eventually.of_forall fun q =>
          ((unitLattice_theta_rpow_integrableOn Λ (q - 1)).add
            (unitLattice_theta_rpow_integrableOn Λ.dual (p - q - 1))).aestronglyMeasurable
      · filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hp_pos), self_mem_nhdsWithin] with q hq0 hqp
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have ht0 : 0 < t := lt_trans zero_lt_one ht
        have ht1 : (1 : ℝ) ≤ t := le_of_lt ht
        have hnn : 0 ≤ (Λ.thetaSeries t - 1) * t ^ (q - 1) +
            (Λ.dual.thetaSeries t - 1) * t ^ (p - q - 1) :=
          add_nonneg
            (mul_nonneg (unitLattice_theta_sub_one_nonneg Λ ht0) (Real.rpow_nonneg ht0.le _))
            (mul_nonneg (unitLattice_theta_sub_one_nonneg Λ.dual ht0) (Real.rpow_nonneg ht0.le _))
        rw [Real.norm_eq_abs, abs_of_nonneg hnn]
        dsimp only [bound]
        exact add_le_add
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ht1 (by linarith [Set.mem_Iio.mp hqp]))
            (unitLattice_theta_sub_one_nonneg Λ ht0))
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ht1 (by linarith [Set.mem_Ioi.mp hq0]))
            (unitLattice_theta_sub_one_nonneg Λ.dual ht0))
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have ht0 : 0 < t := lt_trans zero_lt_one ht
        have hca : ContinuousAt (fun q : ℝ =>
            (Λ.thetaSeries t - 1) * t ^ (q - 1) + (Λ.dual.thetaSeries t - 1) * t ^ (p - q - 1)) p :=
          (continuousAt_const.mul
            (ContinuousAt.rpow continuousAt_const (continuousAt_id.sub continuousAt_const) (Or.inl ht0.ne'))).add
          (continuousAt_const.mul
            (ContinuousAt.rpow continuousAt_const
              ((continuousAt_const.sub continuousAt_id).sub continuousAt_const) (Or.inl ht0.ne')))
        have hlim : Tendsto (fun q : ℝ =>
            (Λ.thetaSeries t - 1) * t ^ (q - 1) + (Λ.dual.thetaSeries t - 1) * t ^ (p - q - 1))
            (𝓝[<] p) (nhds ((Λ.thetaSeries t - 1) * t ^ (p - 1) + (Λ.dual.thetaSeries t - 1) * t ^ (p - p - 1))) :=
          hca.tendsto.mono_left nhdsWithin_le_nhds
        simpa only [sub_self, zero_sub] using hlim
    rw [epsteinRegularPart_eq_poisson Λ hd]
    exact h1.add h2
  -- 6. Limit of (M.vol⁻¹ - M.vol ^ (-q / p)) / (p - q) as q → p⁻ is -(log M.vol / p) / M.vol
  have hslope_lim : Tendsto
      (fun q : ℝ => (M.vol⁻¹ - M.vol ^ (-q / p)) / (p - q))
      (𝓝[<] p)
      (nhds (-(Real.log M.vol / p) / M.vol)) := by
    let φ : ℝ → ℝ := fun q => M.vol ^ (-q / p)
    have hφ_deriv : HasDerivAt φ (-(Real.log M.vol / p) / M.vol) p := by
      have h1 : HasDerivAt (fun q : ℝ => -q / p) (-1 / p) p := ((hasDerivAt_id p).neg).div_const p
      have h2 := h1.const_rpow M.vol_pos
      convert h2 using 1
      have hpp : -p / p = -1 := by field_simp [hp_pos.ne']
      rw [hpp, Real.rpow_neg_one]
      ring
    have hlim := (hasDerivAt_iff_tendsto_slope.mp hφ_deriv).mono_left
      (nhdsWithin_mono p fun q hq => ne_of_lt hq)
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with q hq
    have hq_lt : q < p := hq
    have hne : p - q ≠ 0 := by linarith
    have hne' : q - p ≠ 0 := by linarith
    dsimp only [slope, φ, vsub_eq_sub, smul_eq_mul]
    have hpp : -p / p = -1 := by field_simp [hp_pos.ne']
    rw [hpp, Real.rpow_neg_one]
    field_simp [hne, hne']
    ring
  -- 7. Combine all 3 terms!
  have hpowA_lim : Tendsto (fun q : ℝ => M.vol ^ (-q / p)) (𝓝[<] p) (nhds M.vol⁻¹) := by
    have hca : ContinuousAt (fun q : ℝ => M.vol ^ (-q / p)) p :=
      ContinuousAt.rpow continuousAt_const (continuousAt_id.neg.div_const p) (Or.inl M.vol_pos.ne')
    have hlim : Tendsto (fun q : ℝ => M.vol ^ (-q / p)) (𝓝[<] p) (nhds (M.vol ^ (-p / p))) :=
      hca.tendsto.mono_left nhdsWithin_le_nhds
    have hpp : -p / p = -1 := by field_simp [hp_pos.ne']
    simpa only [hpp, Real.rpow_neg_one] using hlim
  have hcomb_q : Tendsto
      (fun q : ℝ =>
        (mellinK q / M.vol) * cM q +
        M.vol ^ (-q / p) * mellinK q * jL q +
        mellinK q * ((M.vol⁻¹ - M.vol ^ (-q / p)) / (p - q)))
      (𝓝[<] p)
      (nhds (criticalEnergyConst M.volMeasure M.basePoint M.vol Λ)) := by
    have hlim := (((hK_lim.div_const M.vol).mul hcM_lim).add
      ((hpowA_lim.mul hK_lim).mul hjL_lim)).add (hK_lim.mul hslope_lim)
    convert hlim using 2
    unfold criticalEnergyConst
    dsimp only [p]
    have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [M.vol_pos.ne', hd_ne]
    ring
  have hcomb_s := hcomb_q.comp hq_lim
  refine hcomb_s.congr' ?_
  filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (Nat.cast_pos.mpr (by omega : 0 < d))),
    self_mem_nhdsWithin] with s hs0 hsd
  exact (hdecomp s ⟨hs0, hsd⟩).symm

/-- Target 02 (Lemma 3.2, eqs. (3.12)--(3.19) and eq. (1.11)):
(1) All five exact Mellin identities for `E_s(X_N)` (`s > d`, `0 < s < d`, `-2 < s < 0`,
    critical `s = d`) and `E_log(X_N)` on any `HomogeneousManifold d m` (`d ≥ 2`);
(2) Gaussian Poisson summation `Θ_Λ(t) = t^(-d/2) Θ_{Λ^*}(t⁻¹)` and exact Epstein zeta
    identities (`s > d`, `0 < s < d`, `-2 < s < 0`, and derivative `Z'_Λ(0)`) for every
    `UnitLattice d` (`d ≥ 2`);
(3) Exact analytic-continuation pole-cancellation limit
    `lim_{s → d⁻} [I_s(M) + A^(-s/d) Z_Λ(s)] = C_{d,d}(M) = (K(p)/A)(c_M + j_Λ - log A / p)`. -/
theorem t02_exact_mellin_identities_and_pole_cancellation :
    (∀ (d m N : ℕ) (M : HomogeneousManifold d m) (X : Config M.carrier N),
      2 ≤ d → 2 ≤ N →
      (∀ s : ℝ, (d : ℝ) < s →
        rieszEnergy s X.1 =
          M.vol ^ (-s / (d : ℝ)) * (N : ℝ) ^ (1 + s / (d : ℝ)) * mellinK (s / 2) *
            ∫ t in Set.Ioi (0 : ℝ), t ^ (s / 2 - 1) * (gaussH M.vol d X.1 t - 1)) ∧
      (∀ s : ℝ, 0 < s → s < (d : ℝ) →
        rieszEnergy s X.1 - contRieszEnergy M.probMeasure s * (N : ℝ) ^ 2 =
          M.vol ^ (-s / (d : ℝ)) * (N : ℝ) ^ (1 + s / (d : ℝ)) * mellinK (s / 2) *
            ∫ t in Set.Ioi (0 : ℝ),
              t ^ (s / 2 - 1) * (gaussD M.volMeasure M.basePoint M.vol d X.1 t - 1)) ∧
      (∀ s : ℝ, -2 < s → s < 0 →
        rieszEnergy s X.1 - contRieszEnergy M.probMeasure s * (N : ℝ) ^ 2 =
          M.vol ^ (-s / (d : ℝ)) * (N : ℝ) ^ (1 + s / (d : ℝ)) * mellinK (s / 2) *
            ∫ t in Set.Ioi (0 : ℝ),
              t ^ (s / 2 - 1) * gaussD M.volMeasure M.basePoint M.vol d X.1 t) ∧
      (logEnergy X.1 - contLogEnergy M.probMeasure * (N : ℝ) ^ 2 +
          (1 / (d : ℝ)) * (N : ℝ) * Real.log (N : ℝ) -
          (Real.log M.vol / (d : ℝ)) * (N : ℝ) =
        ((N : ℝ) / 2) * ∫ t in Set.Ioi (0 : ℝ),
          (gaussD M.volMeasure M.basePoint M.vol d X.1 t - 1 + Real.exp (-Real.pi * t)) / t)) ∧
    (∀ (d m : ℕ) (M : HomogeneousManifold d m), 2 ≤ d →
      ∃ rem : ℕ → ℝ, Tendsto rem atTop (nhds 0) ∧
        ∀ (N : ℕ) (X : Config M.carrier N), 2 ≤ N →
          rieszEnergy (d : ℝ) X.1 =
            (unitBallVol d / M.vol) * (N : ℝ) ^ 2 * Real.log (N : ℝ) +
            (mellinK ((d : ℝ) / 2) / M.vol) * (N : ℝ) ^ 2 *
              (manifoldCritConst M.volMeasure M.basePoint d -
                Real.log M.vol / ((d : ℝ) / 2) + rem N +
                (∫ t in Set.Ioc (0 : ℝ) 1,
                  t ^ ((d : ℝ) / 2 - 1) *
                    (gaussD M.volMeasure M.basePoint M.vol d X.1 t - 1)) +
                (∫ t in Set.Ioi (1 : ℝ),
                  t ^ ((d : ℝ) / 2 - 1) * (gaussH M.vol d X.1 t - 1)))) ∧
    (∀ (d : ℕ) (Λ : UnitLattice d), 2 ≤ d →
      (∀ t : ℝ, 0 < t → Λ.thetaSeries t = t ^ (-(d : ℝ) / 2) * Λ.dual.thetaSeries t⁻¹) ∧
      (∀ s : ℝ, (d : ℝ) < s → Λ.epsteinZeta s = Λ.epsteinZetaDirect s) ∧
      (∀ s : ℝ, 0 < s → s < (d : ℝ) →
        Λ.epsteinZeta s = mellinK (s / 2) *
          ∫ t in Set.Ioi (0 : ℝ),
            t ^ (s / 2 - 1) * (Λ.thetaSeries t - 1 - t ^ (-(d : ℝ) / 2))) ∧
      (∀ s : ℝ, -2 < s → s < 0 →
        Λ.epsteinZeta s = mellinK (s / 2) *
          ∫ t in Set.Ioi (0 : ℝ),
            t ^ (s / 2 - 1) * (Λ.thetaSeries t - t ^ (-(d : ℝ) / 2))) ∧
      HasDerivAt Λ.epsteinZeta Λ.epsteinZetaDerivZero 0) ∧
    (∀ (d m : ℕ) (M : HomogeneousManifold d m) (Λ : UnitLattice d), 2 ≤ d →
      Tendsto
        (fun s : ℝ => contRieszEnergy M.probMeasure s + M.vol ^ (-s / (d : ℝ)) * Λ.epsteinZeta s)
        (𝓝[<] (d : ℝ))
        (nhds (criticalEnergyConst M.volMeasure M.basePoint M.vol Λ))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d m N M X hd hN
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro s hs
      exact (rieszEnergy_mellin_pos M X hN (lt_trans (Nat.cast_pos.mpr (by omega)) hs)).2
    · intro s hs0 hsd
      exact rieszEnergy_mellin_subcrit M X hd hN hs0 hsd
    · intro s hs0 hs1
      exact rieszEnergy_mellin_neg M X hN hs0 hs1
    · exact logEnergy_mellin M X hd hN
  · intro d m M hd
    exact rieszEnergy_mellin_crit M hd
  · intro d Λ hd
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro t ht; exact unitLattice_theta_poisson Λ ht
    · intro s hs; exact epsteinZeta_eq_direct Λ hd hs
    · intro s hs0 hsd; exact epsteinZeta_eq_subcrit Λ hs0 hsd
    · intro s hs0 hs1; exact epsteinZeta_eq_neg Λ hs0 hs1
    · exact epsteinZeta_hasDerivAt_zero Λ hd
  · intro d m M Λ hd
    exact pole_cancellation_tendsto M Λ hd

end SphericalCrystallization
