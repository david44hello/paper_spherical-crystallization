-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SphericalCrystallization.Core.Basic
public import SphericalCrystallization.Theorems.T02_MellinEpstein
public import SphericalCrystallization.Theorems.T05_DualFloorBoxDisc
public import SphericalCrystallization.Theorems.T06_FlatCubeModel
public import SphericalCrystallization.Theorems.T06_RandomCube
public import SphericalCrystallization.Theorems.T06_FlatCubeBounds

@[expose] public section

namespace SphericalCrystallization

open scoped BigOperators Topology ENNReal Matrix Classical
open MeasureTheory Filter

/-! ### Part 1: Lattice theta tail decay and 1D background Gaussian integral `I1D` -/

/-- Minimum nonzero vector norm and uniform exponential decay of `Λ.thetaSeries u - 1` for `u ≥ 4/9`. -/
lemma unitLattice_min_norm_pos {d : ℕ} (Λ : UnitLattice d) (_hd : 1 ≤ d) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ n : Fin d → ℤ, n ≠ 0 → r₀ ≤ ‖Λ.point n‖ := by
  have hdet : Λ.basis.det ≠ 0 := by
    intro h0; have := Λ.det_abs_one; rw [h0, abs_zero] at this; norm_num at this
  have hunit : IsUnit Λ.basis.det := isUnit_iff_ne_zero.mpr hdet
  let M : ℝ := ∑ i : Fin d, ∑ j : Fin d, |Λ.basis⁻¹ i j|
  have hM_pos : 0 < M + 1 := by
    have : 0 ≤ M := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  refine ⟨(M + 1)⁻¹, inv_pos.mpr hM_pos, fun n hn => ?_⟩
  have hex : ∃ i : Fin d, n i ≠ 0 := by
    by_contra hall; push Not at hall; exact hn (funext hall)
  rcases hex with ⟨i, hi⟩
  have hni_ge1 : (1 : ℝ) ≤ |(n i : ℝ)| := by
    have : (1 : ℤ) ≤ |n i| := Int.one_le_abs hi
    exact_mod_cast this
  have hinv : (fun k : Fin d => (n k : ℝ)) = Λ.basis⁻¹.mulVec (fun j => (Λ.point n) j) := by
    have hpt : (fun j : Fin d => (Λ.point n) j) = Λ.basis.mulVec (fun k => (n k : ℝ)) := rfl
    rw [hpt, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec]
  have hni_le : |(n i : ℝ)| ≤ M * ‖Λ.point n‖ := by
    have hi_eq := congr_fun hinv i
    rw [hi_eq, Matrix.mulVec, dotProduct]
    calc |∑ j : Fin d, Λ.basis⁻¹ i j * (Λ.point n) j|
        ≤ ∑ j : Fin d, |Λ.basis⁻¹ i j * (Λ.point n) j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin d, |Λ.basis⁻¹ i j| * ‖Λ.point n‖ := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [abs_mul]
          have hj : |(Λ.point n) j| ≤ ‖Λ.point n‖ := by
            simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (Λ.point n) j
          exact mul_le_mul_of_nonneg_left hj (abs_nonneg _)
      _ = (∑ j : Fin d, |Λ.basis⁻¹ i j|) * ‖Λ.point n‖ := (Finset.sum_mul _ _ _).symm
      _ ≤ M * ‖Λ.point n‖ := by
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          exact Finset.single_le_sum (f := fun k => ∑ j : Fin d, |Λ.basis⁻¹ k j|)
            (fun k _ => Finset.sum_nonneg fun j _ => abs_nonneg _) (Finset.mem_univ i)
  have hle : (1 : ℝ) ≤ ‖Λ.point n‖ * (M + 1) := by nlinarith [norm_nonneg (Λ.point n)]
  exact (inv_le_iff_one_le_mul₀ hM_pos).mpr hle

lemma unitLattice_point_zero {d : ℕ} (Λ : UnitLattice d) :
    Λ.point (0 : Fin d → ℤ) = 0 := by
  ext i; simp [UnitLattice.point, Matrix.mulVec, dotProduct]

/-- Summability of `n ↦ exp(-π u ‖Λ.point n‖^2)` for any `UnitLattice d` and `u > 0`. -/
lemma unitLattice_summable_exp {d : ℕ} (Λ : UnitLattice d) {u : ℝ} (hu : 0 < u) :
    Summable (fun n : Fin d → ℤ => Real.exp (-Real.pi * u * ‖Λ.point n‖ ^ 2)) :=
  unitLattice_theta_summable Λ hu

/-- Uniform power bound on `Λ.thetaSeries u - 1` for all `u ≥ 4/9`:
`Λ.thetaSeries u - 1 ≤ C * u ^ (-d/2)`. -/
lemma unitLattice_theta_sub_one_le_rpow {d : ℕ} (Λ : UnitLattice d) (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : ℝ, (4 / 9 : ℝ) ≤ u →
      Λ.thetaSeries u - 1 ≤ C * u ^ (-(d : ℝ) / 2) := by
  rcases unitLattice_min_norm_pos Λ (by omega) with ⟨r₀, hr₀, hmin⟩
  have hsum49 := unitLattice_summable_exp Λ (by norm_num : (0 : ℝ) < 4 / 9)
  have htheta49_sub : Λ.thetaSeries (4 / 9) - 1 =
      ∑' n : Fin d → ℤ, if n = 0 then (0 : ℝ) else Real.exp (-Real.pi * (4 / 9) * ‖Λ.point n‖ ^ 2) := by
    unfold UnitLattice.thetaSeries
    have h0 : Real.exp (-Real.pi * (4 / 9) * ‖Λ.point (0 : Fin d → ℤ)‖ ^ 2) = 1 := by
      rw [unitLattice_point_zero]; simp
    have hsplit := hsum49.tsum_eq_add_tsum_ite (0 : Fin d → ℤ)
    rw [h0] at hsplit
    linarith
  let A : ℝ := Λ.thetaSeries (4 / 9) - 1
  have hA_nn : 0 ≤ A := by
    dsimp [A]; rw [htheta49_sub]
    exact tsum_nonneg fun n => by split_ifs <;> positivity
  let c : ℝ := Real.pi * r₀ ^ 2
  have hc_pos : 0 < c := by positivity
  -- `exp(-c * u) ≤ (d! / c^d) * u^(-d) ≤ C₀ * u^(-d/2)` for `u ≥ 4/9`
  let C : ℝ := (A + 1) * Real.exp (c * (4 / 9)) * ((Nat.factorial d : ℝ) / c ^ d) * (9 / 4 : ℝ) ^ ((d : ℝ) / 2)
  have hC_pos : 0 < C := by
    have hfac : (0 : ℝ) < (Nat.factorial d : ℝ) := by exact_mod_cast Nat.factorial_pos d
    positivity
  refine ⟨C, hC_pos, fun u hu => ?_⟩
  have hu_pos : 0 < u := by linarith
  have hsum_u := unitLattice_summable_exp Λ hu_pos
  have htheta_u : Λ.thetaSeries u - 1 =
      ∑' n : Fin d → ℤ, if n = 0 then (0 : ℝ) else Real.exp (-Real.pi * u * ‖Λ.point n‖ ^ 2) := by
    unfold UnitLattice.thetaSeries
    have h0 : Real.exp (-Real.pi * u * ‖Λ.point (0 : Fin d → ℤ)‖ ^ 2) = 1 := by
      rw [unitLattice_point_zero]; simp
    have hsplit := hsum_u.tsum_eq_add_tsum_ite (0 : Fin d → ℤ)
    rw [h0] at hsplit; linarith
  have hterm_le : ∀ n : Fin d → ℤ,
      (if n = 0 then (0 : ℝ) else Real.exp (-Real.pi * u * ‖Λ.point n‖ ^ 2)) ≤
      Real.exp (-c * (u - 4 / 9)) *
        (if n = 0 then (0 : ℝ) else Real.exp (-Real.pi * (4 / 9) * ‖Λ.point n‖ ^ 2)) := by
    intro n
    by_cases hn : n = 0
    · simp [hn]
    · simp only [hn, ↓reduceIte, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hr : r₀ ^ 2 ≤ ‖Λ.point n‖ ^ 2 := by nlinarith [hmin n hn, norm_nonneg (Λ.point n)]
      have hpiu : 0 ≤ Real.pi * (u - 4 / 9) := mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hu)
      dsimp [c]; nlinarith [hpiu, hr]
  have hsum_ite49 : Summable (fun n : Fin d → ℤ =>
      if n = 0 then (0 : ℝ) else Real.exp (-Real.pi * (4 / 9) * ‖Λ.point n‖ ^ 2)) :=
    Summable.of_nonneg_of_le (fun _ => by split_ifs <;> positivity)
      (fun n => by by_cases h : n = 0 <;> simp [h, Real.exp_nonneg]) hsum49
  have hsum_ite_u : Summable (fun n : Fin d → ℤ =>
      if n = 0 then (0 : ℝ) else Real.exp (-Real.pi * u * ‖Λ.point n‖ ^ 2)) :=
    Summable.of_nonneg_of_le (fun _ => by split_ifs <;> positivity)
      (fun n => by by_cases h : n = 0 <;> simp [h, Real.exp_nonneg]) hsum_u
  have h1 : Λ.thetaSeries u - 1 ≤ Real.exp (-c * (u - 4 / 9)) * A := by
    dsimp only [A]
    rw [htheta_u, htheta49_sub, ← tsum_mul_left]
    exact hsum_ite_u.tsum_le_tsum hterm_le (hsum_ite49.mul_left _)
  have hexp_pow : Real.exp (-c * u) ≤ ((Nat.factorial d : ℝ) / c ^ d) * u ^ (-(d : ℝ)) := by
    have hfac := Real.pow_div_factorial_le_exp (c * u) (by positivity) d
    have hfac_pos : (0 : ℝ) < (Nat.factorial d : ℝ) := by exact_mod_cast Nat.factorial_pos d
    have hcu_pos : 0 < (c * u) ^ d := by positivity
    have h2 : Real.exp (-c * u) = (Real.exp (c * u))⁻¹ := by rw [← Real.exp_neg]; congr 1; ring
    rw [h2]
    have h3 : (Real.exp (c * u))⁻¹ ≤ ((c * u) ^ d / (Nat.factorial d : ℝ))⁻¹ :=
      inv_anti₀ (div_pos hcu_pos hfac_pos) hfac
    have h4 : ((c * u) ^ d / (Nat.factorial d : ℝ))⁻¹ = ((Nat.factorial d : ℝ) / c ^ d) * u ^ (-(d : ℝ)) := by
      rw [inv_div, mul_pow, Real.rpow_neg hu_pos.le, Real.rpow_natCast]
      field_simp [pow_ne_zero d hc_pos.ne', pow_ne_zero d hu_pos.ne']
    linarith
  have hu_rpow : u ^ (-(d : ℝ)) ≤ (9 / 4 : ℝ) ^ ((d : ℝ) / 2) * u ^ (-(d : ℝ) / 2) := by
    have hsplit : u ^ (-(d : ℝ)) = u ^ (-(d : ℝ) / 2) * u ^ (-(d : ℝ) / 2) := by
      rw [← Real.rpow_add hu_pos]; congr 1; ring
    have hle : u ^ (-(d : ℝ) / 2) ≤ (9 / 4 : ℝ) ^ ((d : ℝ) / 2) := by
      have h1' : u ^ (-(d : ℝ) / 2) ≤ (4 / 9 : ℝ) ^ (-(d : ℝ) / 2) :=
        Real.rpow_le_rpow_of_nonpos (by norm_num) hu (by linarith [show (0 : ℝ) ≤ (d : ℝ) / 2 by positivity])
      have h2' : (4 / 9 : ℝ) ^ (-(d : ℝ) / 2) = (9 / 4 : ℝ) ^ ((d : ℝ) / 2) := by
        rw [show -(d : ℝ) / 2 = -((d : ℝ) / 2) by ring, Real.rpow_neg (by norm_num),
          ← Real.inv_rpow (by norm_num)]; norm_num
      linarith
    rw [hsplit, mul_comm ((9 / 4 : ℝ) ^ ((d : ℝ) / 2))]
    exact mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg hu_pos.le _)
  have hexp_split : Real.exp (-c * (u - 4 / 9)) = Real.exp (c * (4 / 9)) * Real.exp (-c * u) := by
    rw [← Real.exp_add]; congr 1; ring
  calc Λ.thetaSeries u - 1
      ≤ Real.exp (-c * (u - 4 / 9)) * A := h1
    _ ≤ Real.exp (-c * (u - 4 / 9)) * (A + 1) := by gcongr; linarith
    _ = (A + 1) * Real.exp (c * (4 / 9)) * Real.exp (-c * u) := by rw [hexp_split]; ring
    _ ≤ (A + 1) * Real.exp (c * (4 / 9)) * (((Nat.factorial d : ℝ) / c ^ d) * u ^ (-(d : ℝ))) := by
        gcongr
    _ ≤ (A + 1) * Real.exp (c * (4 / 9)) * (((Nat.factorial d : ℝ) / c ^ d) *
          ((9 / 4 : ℝ) ^ ((d : ℝ) / 2) * u ^ (-(d : ℝ) / 2))) := by
        gcongr
    _ = C * u ^ (-(d : ℝ) / 2) := by dsimp [C]; ring

/-- 1D flat-interval background Gaussian integral `I1D L u = L⁻¹ ∬_{[0,L]^2} exp(-π u (x-y)^2) dx dy`. -/
noncomputable def I1D (L u : ℝ) : ℝ :=
  (1 / L) * ∫ x in Set.Icc (0 : ℝ) L, ∫ y in Set.Icc (0 : ℝ) L, Real.exp (-Real.pi * u * (x - y) ^ 2)

lemma I1D_nonneg {L u : ℝ} (hL : 0 < L) : 0 ≤ I1D L u :=
  mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Icc fun _ _ =>
    setIntegral_nonneg measurableSet_Icc fun _ _ => Real.exp_nonneg _)

lemma I1D_le_rpow {L u : ℝ} (hL : 0 < L) (hu : 0 < u) :
    I1D L u ≤ u ^ (-(1 : ℝ) / 2) := by
  unfold I1D
  have h1d_gauss : ∀ x : ℝ, (∫ y : ℝ, Real.exp (-Real.pi * u * (x - y) ^ 2)) = u ^ (-(1 : ℝ) / 2) := by
    intro x
    have hshift : (∫ y : ℝ, Real.exp (-Real.pi * u * (x - y) ^ 2)) =
        ∫ w : ℝ, Real.exp (-(Real.pi * u) * w ^ 2) := by
      have h1 := integral_sub_left_eq_self (fun w : ℝ => Real.exp (-Real.pi * u * w ^ 2)) volume x
      have hrew : (fun w : ℝ => Real.exp (-Real.pi * u * w ^ 2)) =
          fun w => Real.exp (-(Real.pi * u) * w ^ 2) := by ext w; congr 1; ring
      rw [hrew] at h1
      simpa [hrew] using h1
    rw [hshift, integral_gaussian (Real.pi * u), Real.sqrt_eq_rpow]
    have hdiv : Real.pi / (Real.pi * u) = u⁻¹ := by field_simp [Real.pi_pos.ne', hu.ne']
    rw [hdiv, Real.inv_rpow hu.le, ← Real.rpow_neg hu.le]; congr 1; ring
  have hinner_le : ∀ x : ℝ, (∫ y in Set.Icc (0 : ℝ) L, Real.exp (-Real.pi * u * (x - y) ^ 2)) ≤
      u ^ (-(1 : ℝ) / 2) := by
    intro x
    rw [← h1d_gauss x]
    have hint : Integrable (fun y : ℝ => Real.exp (-Real.pi * u * (x - y) ^ 2)) volume := by
      have h1 := (integrable_exp_neg_mul_sq (mul_pos Real.pi_pos hu)).comp_sub_left x
      refine h1.congr (Filter.Eventually.of_forall fun y => by
        dsimp only [Function.comp_apply]; congr 1; ring)
    exact setIntegral_le_integral hint (Filter.Eventually.of_forall fun _ => Real.exp_nonneg _)
  have hint_x : IntegrableOn (fun x : ℝ => ∫ y in Set.Icc (0 : ℝ) L, Real.exp (-Real.pi * u * (x - y) ^ 2))
      (Set.Icc (0 : ℝ) L) := by
    have : IsFiniteMeasure (volume.restrict (Set.Icc (0 : ℝ) L)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact isCompact_Icc.measure_lt_top⟩
    have hcont : Continuous (fun p : ℝ × ℝ => Real.exp (-Real.pi * u * (p.1 - p.2) ^ 2)) := by fun_prop
    have hprod : Integrable (fun p : ℝ × ℝ => Real.exp (-Real.pi * u * (p.1 - p.2) ^ 2))
        ((volume.restrict (Set.Icc (0 : ℝ) L)).prod (volume.restrict (Set.Icc (0 : ℝ) L))) :=
      (integrable_const (1 : ℝ)).mono' hcont.measurable.aestronglyMeasurable
        (Filter.Eventually.of_forall fun p => by
          rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
          exact Real.exp_le_one_iff.mpr (by rw [neg_mul, neg_mul]; linarith [show 0 ≤ Real.pi * u * (p.1 - p.2) ^ 2 by positivity]))
    exact hprod.integral_prod_left
  have hle : (∫ x in Set.Icc (0 : ℝ) L, ∫ y in Set.Icc (0 : ℝ) L, Real.exp (-Real.pi * u * (x - y) ^ 2)) ≤
      L * u ^ (-(1 : ℝ) / 2) := by
    calc _ ≤ ∫ _x in Set.Icc (0 : ℝ) L, u ^ (-(1 : ℝ) / 2) :=
          setIntegral_mono_on hint_x (integrableOn_const (by simp)) measurableSet_Icc fun x _ => hinner_le x
      _ = L * u ^ (-(1 : ℝ) / 2) := by
          rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc, sub_zero, max_eq_left hL.le]
  calc (1 / L) * ∫ x in Set.Icc (0 : ℝ) L, ∫ y in Set.Icc (0 : ℝ) L, Real.exp (-Real.pi * u * (x - y) ^ 2)
      ≤ (1 / L) * (L * u ^ (-(1 : ℝ) / 2)) := mul_le_mul_of_nonneg_left hle (by positivity)
    _ = u ^ (-(1 : ℝ) / 2) := by field_simp [hL.ne']

/-- Pointwise limit `I1D L u → u ^ (-1/2)` as `L → ∞` for any fixed `u > 0`. -/
lemma tendsto_I1D_atTop {u : ℝ} (hu : 0 < u) :
    Tendsto (fun L : ℕ => I1D (L : ℝ) u) atTop (nhds (u ^ (-(1 : ℝ) / 2))) := by
  have hint_g : Integrable (fun w : ℝ => Real.exp (-(Real.pi * u) * w ^ 2)) volume :=
    integrable_exp_neg_mul_sq (mul_pos Real.pi_pos hu)
  have hgauss_val : (∫ w : ℝ, Real.exp (-(Real.pi * u) * w ^ 2)) = u ^ (-(1 : ℝ) / 2) := by
    rw [integral_gaussian (Real.pi * u), Real.sqrt_eq_rpow]
    have hdiv : Real.pi / (Real.pi * u) = u⁻¹ := by field_simp [Real.pi_pos.ne', hu.ne']
    rw [hdiv, Real.inv_rpow hu.le, ← Real.rpow_neg hu.le]; congr 1; ring
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- Pick `M > 0` such that `∫ w in [-M, M], exp(-π u w^2) ≥ u^(-1/2) - ε / 2`
  have hlim_M : Tendsto (fun M : ℕ => ∫ w in Set.Icc (-(M : ℝ)) (M : ℝ), Real.exp (-(Real.pi * u) * w ^ 2))
      atTop (nhds (u ^ (-(1 : ℝ) / 2))) := by
    rw [← hgauss_val]
    have heq : ∀ M : ℕ, (∫ w in Set.Icc (-(M : ℝ)) (M : ℝ), Real.exp (-(Real.pi * u) * w ^ 2)) =
        ∫ w : ℝ, (Set.Icc (-(M : ℝ)) (M : ℝ)).indicator (fun w => Real.exp (-(Real.pi * u) * w ^ 2)) w :=
      fun M => (integral_indicator measurableSet_Icc).symm
    simp_rw [heq]
    refine tendsto_integral_of_dominated_convergence (fun w => Real.exp (-(Real.pi * u) * w ^ 2))
      (fun M => (hint_g.indicator measurableSet_Icc).aestronglyMeasurable) hint_g
      (fun M => Filter.Eventually.of_forall fun w => by
        rw [Real.norm_of_nonneg (Set.indicator_nonneg (fun _ _ => Real.exp_nonneg _) _)]
        exact Set.indicator_le_self' (fun _ _ => Real.exp_nonneg _) w)
      (Filter.Eventually.of_forall fun w => ?_)
    refine tendsto_atTop_of_eventually_const (i₀ := Nat.ceil |w| + 1) fun M hM => ?_
    refine Set.indicator_of_mem ?_ _
    have h1 : |w| ≤ (M : ℝ) := (Nat.le_ceil |w|).trans (by exact_mod_cast (by omega : Nat.ceil |w| ≤ M))
    exact abs_le.mp h1
  rw [Metric.tendsto_atTop] at hlim_M
  rcases hlim_M (ε / 2) (half_pos hε) with ⟨M, hM⟩
  have hM_val := hM M le_rfl
  rw [Real.dist_eq, abs_lt] at hM_val
  -- Pick `L₀ ≥ 2 M + 1` large enough that `(2 M / L) * u^(-1/2) < ε / 2`
  let L₀ : ℕ := max (2 * M + 1) (Nat.ceil (4 * (M : ℝ) * u ^ (-(1 : ℝ) / 2) / ε) + 1)
  refine ⟨L₀, fun L hL => ?_⟩
  have hL_pos : (0 : ℝ) < (L : ℝ) := by
    have : 1 ≤ L := le_trans (le_trans (by omega : 1 ≤ 2 * M + 1) (le_max_left _ _)) hL
    exact_mod_cast (by omega : 0 < L)
  have h2M_lt_L : 2 * (M : ℝ) < (L : ℝ) := by
    have : 2 * M + 1 ≤ L := le_trans (le_max_left _ _) hL
    exact_mod_cast (by omega : 2 * M < L)
  have hupper := I1D_le_rpow hL_pos hu
  -- Lower bound: restrict outer `x` to `[M, L - M]` and inner `y` to `[x - M, x + M]`
  have hlower : (1 - 2 * (M : ℝ) / (L : ℝ)) *
      (∫ w in Set.Icc (-(M : ℝ)) (M : ℝ), Real.exp (-(Real.pi * u) * w ^ 2)) ≤ I1D (L : ℝ) u := by
    unfold I1D
    have hinner_ge : ∀ x ∈ Set.Icc (M : ℝ) ((L : ℝ) - (M : ℝ)),
        (∫ w in Set.Icc (-(M : ℝ)) (M : ℝ), Real.exp (-(Real.pi * u) * w ^ 2)) ≤
        ∫ y in Set.Icc (0 : ℝ) (L : ℝ), Real.exp (-Real.pi * u * (x - y) ^ 2) := by
      intro x hx
      have hsub : Set.Icc (x - (M : ℝ)) (x + (M : ℝ)) ⊆ Set.Icc (0 : ℝ) (L : ℝ) := fun y hy =>
        ⟨by linarith [hx.1, hy.1], by linarith [hx.2, hy.2]⟩
      have hshift_eq : (∫ y in Set.Icc (x - (M : ℝ)) (x + (M : ℝ)), Real.exp (-Real.pi * u * (x - y) ^ 2)) =
          ∫ w in Set.Icc (-(M : ℝ)) (M : ℝ), Real.exp (-(Real.pi * u) * w ^ 2) := by
        have h1 := integral_sub_left_eq_self
          (fun w : ℝ => (Set.Icc (-(M : ℝ)) (M : ℝ)).indicator (fun w => Real.exp (-(Real.pi * u) * w ^ 2)) w)
          volume x
        rw [integral_indicator measurableSet_Icc] at h1
        rw [← h1, ← integral_indicator measurableSet_Icc]
        refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
        dsimp only
        by_cases hy : y ∈ Set.Icc (x - (M : ℝ)) (x + (M : ℝ))
        · have hw : x - y ∈ Set.Icc (-(M : ℝ)) (M : ℝ) := ⟨by linarith [hy.2], by linarith [hy.1]⟩
          rw [Set.indicator_of_mem hy, Set.indicator_of_mem hw]; congr 1; ring
        · have hw : x - y ∉ Set.Icc (-(M : ℝ)) (M : ℝ) := fun h => hy ⟨by linarith [h.2], by linarith [h.1]⟩
          rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hw]
      rw [← hshift_eq]
      exact setIntegral_mono_set
        ((by fun_prop : Continuous fun y => Real.exp (-Real.pi * u * (x - y) ^ 2)).continuousOn.integrableOn_compact isCompact_Icc)
        (Filter.Eventually.of_forall fun _ => Real.exp_nonneg _) (Filter.Eventually.of_forall hsub)
    have houter_sub : Set.Icc (M : ℝ) ((L : ℝ) - (M : ℝ)) ⊆ Set.Icc (0 : ℝ) (L : ℝ) := fun x hx =>
      ⟨by linarith [hx.1, Nat.cast_nonneg (α := ℝ) M], by linarith [hx.2, Nat.cast_nonneg (α := ℝ) M]⟩
    have hint_outer : IntegrableOn (fun x : ℝ => ∫ y in Set.Icc (0 : ℝ) (L : ℝ), Real.exp (-Real.pi * u * (x - y) ^ 2))
        (Set.Icc (0 : ℝ) (L : ℝ)) := by
      have : IsFiniteMeasure (volume.restrict (Set.Icc (0 : ℝ) (L : ℝ))) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact isCompact_Icc.measure_lt_top⟩
      have hcont : Continuous (fun p : ℝ × ℝ => Real.exp (-Real.pi * u * (p.1 - p.2) ^ 2)) := by fun_prop
      have hprod : Integrable (fun p : ℝ × ℝ => Real.exp (-Real.pi * u * (p.1 - p.2) ^ 2))
          ((volume.restrict (Set.Icc (0 : ℝ) (L : ℝ))).prod (volume.restrict (Set.Icc (0 : ℝ) (L : ℝ)))) :=
        (integrable_const (1 : ℝ)).mono' hcont.measurable.aestronglyMeasurable
          (Filter.Eventually.of_forall fun p => by
            rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
            exact Real.exp_le_one_iff.mpr (by rw [neg_mul, neg_mul]; linarith [show 0 ≤ Real.pi * u * (p.1 - p.2) ^ 2 by positivity]))
      exact hprod.integral_prod_left
    have h2 : ((L : ℝ) - 2 * (M : ℝ)) * (∫ w in Set.Icc (-(M : ℝ)) (M : ℝ), Real.exp (-(Real.pi * u) * w ^ 2)) ≤
        ∫ x in Set.Icc (0 : ℝ) (L : ℝ), ∫ y in Set.Icc (0 : ℝ) (L : ℝ), Real.exp (-Real.pi * u * (x - y) ^ 2) := by
      calc ((L : ℝ) - 2 * (M : ℝ)) * (∫ w in Set.Icc (-(M : ℝ)) (M : ℝ), Real.exp (-(Real.pi * u) * w ^ 2))
          = ∫ _x in Set.Icc (M : ℝ) ((L : ℝ) - (M : ℝ)),
              (∫ w in Set.Icc (-(M : ℝ)) (M : ℝ), Real.exp (-(Real.pi * u) * w ^ 2)) := by
            rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc,
              max_eq_left (by linarith : (0 : ℝ) ≤ ((L : ℝ) - (M : ℝ)) - (M : ℝ))]; ring
        _ ≤ ∫ x in Set.Icc (M : ℝ) ((L : ℝ) - (M : ℝ)),
              ∫ y in Set.Icc (0 : ℝ) (L : ℝ), Real.exp (-Real.pi * u * (x - y) ^ 2) :=
            setIntegral_mono_on (integrableOn_const (by simp)) (hint_outer.mono_set houter_sub)
              measurableSet_Icc hinner_ge
        _ ≤ ∫ x in Set.Icc (0 : ℝ) (L : ℝ),
              ∫ y in Set.Icc (0 : ℝ) (L : ℝ), Real.exp (-Real.pi * u * (x - y) ^ 2) :=
            setIntegral_mono_set hint_outer (Filter.Eventually.of_forall fun _ =>
              setIntegral_nonneg measurableSet_Icc fun _ _ => Real.exp_nonneg _)
              (Filter.Eventually.of_forall houter_sub)
    have hmul := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 1 / (L : ℝ) by positivity)
    have hlhs : (1 / (L : ℝ)) * (((L : ℝ) - 2 * (M : ℝ)) *
        (∫ w in Set.Icc (-(M : ℝ)) (M : ℝ), Real.exp (-(Real.pi * u) * w ^ 2))) =
        (1 - 2 * (M : ℝ) / (L : ℝ)) *
        (∫ w in Set.Icc (-(M : ℝ)) (M : ℝ), Real.exp (-(Real.pi * u) * w ^ 2)) := by
      field_simp [hL_pos.ne']
    linarith
  have hM_le_gauss : (∫ w in Set.Icc (-(M : ℝ)) (M : ℝ), Real.exp (-(Real.pi * u) * w ^ 2)) ≤ u ^ (-(1 : ℝ) / 2) := by
    rw [← hgauss_val]
    exact setIntegral_le_integral hint_g (Filter.Eventually.of_forall fun _ => Real.exp_nonneg _)
  have h2ML_small : (2 * (M : ℝ) / (L : ℝ)) * u ^ (-(1 : ℝ) / 2) < ε / 2 := by
    have hL_big : 4 * (M : ℝ) * u ^ (-(1 : ℝ) / 2) / ε < (L : ℝ) := by
      have h1 : Nat.ceil (4 * (M : ℝ) * u ^ (-(1 : ℝ) / 2) / ε) + 1 ≤ L := le_trans (le_max_right _ _) hL
      have h2 : 4 * (M : ℝ) * u ^ (-(1 : ℝ) / 2) / ε ≤ (Nat.ceil (4 * (M : ℝ) * u ^ (-(1 : ℝ) / 2) / ε) : ℝ) :=
        Nat.le_ceil _
      have h3 : (Nat.ceil (4 * (M : ℝ) * u ^ (-(1 : ℝ) / 2) / ε) : ℝ) + 1 ≤ (L : ℝ) := by exact_mod_cast h1
      linarith
    rw [div_lt_iff₀ hε] at hL_big
    rw [div_mul_eq_mul_div, div_lt_iff₀ hL_pos]
    linarith
  rw [Real.dist_eq, abs_lt]
  constructor
  · have hnn : 0 ≤ 2 * (M : ℝ) / (L : ℝ) := by positivity
    have hprod : (2 * (M : ℝ) / (L : ℝ)) *
        (∫ w in Set.Icc (-(M : ℝ)) (M : ℝ), Real.exp (-(Real.pi * u) * w ^ 2)) ≤
        (2 * (M : ℝ) / (L : ℝ)) * u ^ (-(1 : ℝ) / 2) := mul_le_mul_of_nonneg_left hM_le_gauss hnn
    linarith
  · linarith

/-! ### Part 2: `I_flat` factorization, `S_flat` pair-class bounds, continuity, and `L → ∞` limit (Lemma 5.5(2)--(3)) -/

namespace FlatCubeParams

variable {d : ℕ} (P : FlatCubeParams d)

/-- `I_flat u = (I1D L u) ^ d`. -/
lemma I_flat_eq_I1D_pow (u : ℝ) : P.I_flat u = (I1D (P.L : ℝ) u) ^ d := by
  unfold I_flat I1D
  have hinner : ∀ x : Fin d → ℝ,
      (∫ y : Fin d → ℝ in axisBox (fun _ => (0 : ℝ)) (fun _ => (P.L : ℝ)), gaussProd u x y) =
      ∏ r : Fin d, ∫ y in Set.Icc (0 : ℝ) (P.L : ℝ), gauss1D u (x r) y :=
    fun x => setIntegral_univ_pi_prod (fun _ => Set.Icc (0 : ℝ) (P.L : ℝ))
      (fun r y => gauss1D u (x r) y) (fun _ => measurableSet_Icc)
  simp_rw [hinner]
  rw [axisBox, setIntegral_univ_pi_prod (fun _ => Set.Icc (0 : ℝ) (P.L : ℝ))
    (fun _ x => ∫ y in Set.Icc (0 : ℝ) (P.L : ℝ), gauss1D u x y) (fun _ => measurableSet_Icc),
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow, one_div, one_div, inv_pow]
  rfl

lemma I_flat_nonneg (u : ℝ) : 0 ≤ P.I_flat u := by
  rw [P.I_flat_eq_I1D_pow]; exact pow_nonneg (I1D_nonneg P.L_pos) d

lemma I_flat_le_rpow {u : ℝ} (hu : 0 < u) : P.I_flat u ≤ u ^ (-(d : ℝ) / 2) := by
  rw [P.I_flat_eq_I1D_pow]
  have h1 : (I1D (P.L : ℝ) u) ^ d ≤ (u ^ (-(1 : ℝ) / 2)) ^ d :=
    pow_le_pow_left₀ (I1D_nonneg P.L_pos) (I1D_le_rpow P.L_pos hu) d
  have hpow : (u ^ (-(1 : ℝ) / 2)) ^ d = u ^ (-(d : ℝ) / 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hu.le]; congr 1; ring
  linarith

/-- Continuity of `I_flat` on `Set.Ioi 0`. -/
lemma continuousOn_I_flat : ContinuousOn P.I_flat (Set.Ioi (0 : ℝ)) := by
  have hI1D : ContinuousOn (fun u : ℝ => I1D (P.L : ℝ) u) (Set.Ioi 0) := by
    unfold I1D
    refine continuousOn_const.mul ?_
    have : IsFiniteMeasure (volume.restrict (Set.Icc (0 : ℝ) (P.L : ℝ))) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact isCompact_Icc.measure_lt_top⟩
    intro u₀ hu₀
    have hprod_eq : ∀ u : ℝ,
        (∫ x in Set.Icc (0 : ℝ) (P.L : ℝ), ∫ y in Set.Icc (0 : ℝ) (P.L : ℝ), Real.exp (-Real.pi * u * (x - y) ^ 2)) =
        ∫ p : ℝ × ℝ, Real.exp (-Real.pi * u * (p.1 - p.2) ^ 2)
          ∂((volume.restrict (Set.Icc (0 : ℝ) (P.L : ℝ))).prod (volume.restrict (Set.Icc (0 : ℝ) (P.L : ℝ)))) := by
      intro u
      have hcont : Continuous (fun p : ℝ × ℝ => Real.exp (-Real.pi * u * (p.1 - p.2) ^ 2)) := by fun_prop
      have hint : Integrable (fun p : ℝ × ℝ => Real.exp (-Real.pi * u * (p.1 - p.2) ^ 2))
          ((volume.restrict (Set.Icc (0 : ℝ) (P.L : ℝ))).prod (volume.restrict (Set.Icc (0 : ℝ) (P.L : ℝ)))) := by
        rcases (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hcont.continuousOn with ⟨C, hC⟩
        refine (integrable_const (max C 0)).mono' hcont.measurable.aestronglyMeasurable ?_
        rw [Measure.prod_restrict]
        filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)] with p hp
        exact (hC p hp).trans (le_max_left _ _)
      exact (integral_prod _ hint).symm
    simp_rw [hprod_eq]
    refine continuousWithinAt_of_dominated (bound := fun _ : ℝ × ℝ => (1 : ℝ)) ?_ ?_ (integrable_const 1) ?_
    · exact Filter.Eventually.of_forall fun u => (by fun_prop : Continuous fun p : ℝ × ℝ => _).aestronglyMeasurable
    · filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hu₀)] with u hu
      have hu_pos : 0 < u := hu
      exact Filter.Eventually.of_forall fun p => by
        rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
        exact Real.exp_le_one_iff.mpr (by rw [neg_mul, neg_mul]; linarith [show 0 ≤ Real.pi * u * (p.1 - p.2) ^ 2 by positivity])
    · exact Filter.Eventually.of_forall fun p => (by fun_prop : Continuous fun u : ℝ => _).continuousWithinAt
  have heq : P.I_flat = fun u => (I1D (P.L : ℝ) u) ^ d := funext fun u => P.I_flat_eq_I1D_pow u
  rw [heq]
  exact hI1D.pow d

/-- Continuity of `S_flat` on `Set.Ioi 0`. -/
lemma continuousOn_S_flat : ContinuousOn P.S_flat (Set.Ioi (0 : ℝ)) := by
  unfold S_flat
  refine continuousOn_const.mul ?_
  intro u₀ hu₀
  refine continuousWithinAt_of_dominated (bound := fun _ : P.Omega => ((P.L : ℝ) ^ d) ^ 2) ?_ ?_
    (integrable_const _) ?_
  · filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hu₀)] with u hu
    have hu_pos : 0 < u := hu
    have hgp_cont : Continuous (Function.uncurry (gaussProd (d := d) u)) := by
      unfold gaussProd gauss1D; refine continuous_finsetProd _ fun _ _ => by fun_prop
    have hgp_symm : ∀ x y : Fin d → ℝ, gaussProd u x y = gaussProd u y x := fun x y => by
      rw [gaussProd_eq_exp_norm_sq, gaussProd_eq_exp_norm_sq, norm_sub_rev]
    have hgp_bd : ∀ x y : Fin d → ℝ, ‖gaussProd u x y‖ ≤ 1 := fun x y => by
      rw [gaussProd_eq_exp_norm_sq, Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact Real.exp_le_one_iff.mpr (by rw [neg_mul, neg_mul]; linarith [show 0 ≤ Real.pi * u *
        ‖(EuclideanSpace.equiv (Fin d) ℝ).symm x - (EuclideanSpace.equiv (Fin d) ℝ).symm y‖ ^ 2 by positivity])
    exact (P.flatPts_pair_sum_integrable (gaussProd u) 1 hgp_cont.measurable hgp_symm hgp_bd).aestronglyMeasurable
  · filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hu₀)] with u hu
    have hu_pos : 0 < u := hu
    filter_upwards [P.flatPts_ae_good] with ω ⟨_, _, _, _, hcard⟩
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => by
      by_cases h : x = y
      · simp [h]
      · simp only [h, ↓reduceIte, gaussProd_eq_exp_norm_sq]; exact Real.exp_nonneg _)]
    calc ∑ x ∈ P.flatPts ω, ∑ y ∈ P.flatPts ω, (if x = y then (0 : ℝ) else gaussProd u x y)
        ≤ ∑ _x ∈ P.flatPts ω, ∑ _y ∈ P.flatPts ω, (1 : ℝ) := by
          refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
          by_cases h : x = y
          · simp [h]
          · simp only [h, ↓reduceIte, gaussProd_eq_exp_norm_sq]
            exact Real.exp_le_one_iff.mpr (by rw [neg_mul, neg_mul]; linarith [show 0 ≤ Real.pi * u *
              ‖(EuclideanSpace.equiv (Fin d) ℝ).symm x - (EuclideanSpace.equiv (Fin d) ℝ).symm y‖ ^ 2 by positivity])
      _ = ((P.L : ℝ) ^ d) ^ 2 := by simp [Finset.sum_const, hcard, sq]
  · refine Filter.Eventually.of_forall fun ω => ?_
    have hcont : Continuous (fun u : ℝ => ∑ x ∈ P.flatPts ω, ∑ y ∈ P.flatPts ω,
        if x = y then (0 : ℝ) else gaussProd u x y) := by
      refine continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun y _ => ?_
      by_cases h : x = y
      · simp only [h, ↓reduceIte]; exact continuous_const
      · simp only [h, ↓reduceIte]; unfold gaussProd gauss1D
        exact continuous_finsetProd _ fun _ _ => by fun_prop
    exact hcont.continuousWithinAt

private lemma S_flat_row_gauss_le {u : ℝ} (hu : 0 < u) (x : Fin d → ℝ) :
    (∫ y, gaussProd u x y ∂P.muBox) ≤ ((P.L : ℝ) ^ d)⁻¹ * u ^ (-(d : ℝ) / 2) := by
  have hLpow_pos : 0 < (P.L : ℝ) ^ d := pow_pos P.L_pos d
  unfold gaussProd
  rw [P.integral_muBox, axisBox, setIntegral_univ_pi_prod (fun _ => Set.Icc (0 : ℝ) (P.L : ℝ))
    (fun r y => gauss1D u (x r) y) (fun _ => measurableSet_Icc)]
  have h1d : ∀ r : Fin d, (∫ y in Set.Icc (0 : ℝ) (P.L : ℝ), gauss1D u (x r) y) ≤ u ^ (-(1 : ℝ) / 2) := by
    intro r
    have hgauss : (∫ y : ℝ, gauss1D u (x r) y) = u ^ (-(1 : ℝ) / 2) := by
      unfold gauss1D
      have h1 := integral_sub_left_eq_self (fun w : ℝ => Real.exp (-(Real.pi * u) * w ^ 2)) volume (x r)
      have hrew : (fun y : ℝ => Real.exp (-Real.pi * u * (x r - y) ^ 2)) =
          fun y => Real.exp (-(Real.pi * u) * (x r - y) ^ 2) := by ext y; congr 1; ring
      rw [hrew, h1, integral_gaussian (Real.pi * u), Real.sqrt_eq_rpow]
      have hdiv : Real.pi / (Real.pi * u) = u⁻¹ := by field_simp [Real.pi_pos.ne', hu.ne']
      rw [hdiv, Real.inv_rpow hu.le, ← Real.rpow_neg hu.le]; congr 1; ring
    rw [← hgauss]
    have hint : Integrable (fun y : ℝ => gauss1D u (x r) y) volume := by
      have h1 := (integrable_exp_neg_mul_sq (mul_pos Real.pi_pos hu)).comp_sub_left (x r)
      exact h1.congr (Filter.Eventually.of_forall fun y => by
        dsimp only [Function.comp_apply]; unfold gauss1D; congr 1; ring)
    exact setIntegral_le_integral hint (Filter.Eventually.of_forall fun _ => Real.exp_nonneg _)
  have hprod_le : (∏ r : Fin d, ∫ y in Set.Icc (0 : ℝ) (P.L : ℝ), gauss1D u (x r) y) ≤
      u ^ (-(d : ℝ) / 2) := by
    have hpow : u ^ (-(d : ℝ) / 2) = ∏ _r : Fin d, u ^ (-(1 : ℝ) / 2) := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.rpow_natCast,
        ← Real.rpow_mul hu.le]; congr 1; ring
    rw [hpow]
    exact Finset.prod_le_prod₀ (fun _ _ => setIntegral_nonneg measurableSet_Icc fun _ _ => Real.exp_nonneg _)
      (fun r _ => h1d r)
  exact mul_le_mul_of_nonneg_left hprod_le (inv_nonneg.mpr hLpow_pos.le)

private lemma S_flat_T1_eq {u : ℝ} (hu : 0 < u) :
    let boxL : Set (Fin d → ℝ) := axisBox (fun _ => (0 : ℝ)) (fun _ => (P.L : ℝ))
    (1 / (P.L : ℝ) ^ d) * (∫ ω,
      (∑ n₁ ∈ P.latIdxBox, ∑ n₂ ∈ P.latIdxBox,
        if n₁ ≠ n₂ ∧ P.shiftPt ω.1 n₁ ∈ boxL ∧ P.shiftPt ω.1 n₂ ∈ boxL then
          gaussProd u (P.shiftPt ω.1 n₁) (P.shiftPt ω.1 n₂) else 0) ∂P.muFlat) =
    P.rho * ∑' w : Fin d → ℤ,
      if w = 0 then (0 : ℝ) else
        (∏ r : Fin d, max (1 - |P.alpha * (P.Γ.point w) r| / (P.L : ℝ)) 0) *
          Real.exp (-Real.pi * u * ‖P.alpha • P.Γ.point w‖ ^ 2) := by
  intro boxL
  have hboxL_meas : MeasurableSet boxL := measurableSet_axisBox _ _
  have hLpow_pos : 0 < (P.L : ℝ) ^ d := pow_pos P.L_pos d
  have hgp_cont : Continuous (Function.uncurry (gaussProd (d := d) u)) := by
    unfold gaussProd gauss1D; refine continuous_finsetProd _ fun _ _ => by fun_prop
  have hgp_nn : ∀ x y : Fin d → ℝ, 0 ≤ gaussProd u x y := fun x y => by
    rw [gaussProd_eq_exp_norm_sq]; exact Real.exp_nonneg _
  have hgp_le1 : ∀ x y : Fin d → ℝ, gaussProd u x y ≤ 1 := fun x y => by
    rw [gaussProd_eq_exp_norm_sq]
    exact Real.exp_le_one_iff.mpr (by rw [neg_mul, neg_mul]; linarith [show 0 ≤ Real.pi * u *
      ‖(EuclideanSpace.equiv (Fin d) ℝ).symm x - (EuclideanSpace.equiv (Fin d) ℝ).symm y‖ ^ 2 by positivity])
  have hm_sh : ∀ n : Fin d → ℤ, Measurable (fun ω : P.Omega => P.shiftPt ω.1 n) := fun n =>
    (P.continuous_shiftPt n).measurable.comp measurable_fst
  have hT1_int : Integrable (fun ω : P.Omega =>
      ∑ n₁ ∈ P.latIdxBox, ∑ n₂ ∈ P.latIdxBox,
        if n₁ ≠ n₂ ∧ P.shiftPt ω.1 n₁ ∈ boxL ∧ P.shiftPt ω.1 n₂ ∈ boxL then
          gaussProd u (P.shiftPt ω.1 n₁) (P.shiftPt ω.1 n₂) else 0) P.muFlat := by
    refine (integrable_const ((P.latIdxBox.card : ℝ) ^ 2)).mono' ?_ (Filter.Eventually.of_forall fun ω => ?_)
    · exact (Finset.measurable_sum _ fun n₁ _ => Finset.measurable_sum _ fun n₂ _ =>
        (hgp_cont.measurable.comp ((hm_sh n₁).prodMk (hm_sh n₂))).ite
          ((MeasurableSet.const _).inter ((hboxL_meas.preimage (hm_sh n₁)).inter (hboxL_meas.preimage (hm_sh n₂))))
          measurable_const).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> [exact hgp_nn _ _; exact le_rfl])]
      calc _ ≤ ∑ _n₁ ∈ P.latIdxBox, ∑ _n₂ ∈ P.latIdxBox, (1 : ℝ) :=
            Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => by split_ifs <;> [exact hgp_le1 _ _; norm_num]
        _ = (P.latIdxBox.card : ℝ) ^ 2 := by simp [Finset.sum_const, sq]
  have hT1_u : (∫ ω, (∑ n₁ ∈ P.latIdxBox, ∑ n₂ ∈ P.latIdxBox,
        if n₁ ≠ n₂ ∧ P.shiftPt ω.1 n₁ ∈ boxL ∧ P.shiftPt ω.1 n₂ ∈ boxL then
          gaussProd u (P.shiftPt ω.1 n₁) (P.shiftPt ω.1 n₂) else 0) ∂P.muFlat) =
      ∫ u₀, (∑ n₁ ∈ P.latIdxBox, ∑ n₂ ∈ P.latIdxBox,
        if n₁ ≠ n₂ ∧ P.shiftPt u₀ n₁ ∈ boxL ∧ P.shiftPt u₀ n₂ ∈ boxL then
          gaussProd u (P.shiftPt u₀ n₁) (P.shiftPt u₀ n₂) else 0) ∂P.muU := by
    rw [muFlat, integral_prod _ hT1_int]
    simp [integral_const, probReal_univ]
  rw [hT1_u]
  let diffBox : Finset (Fin d → ℤ) := P.latIdxBox.image₂ (· - ·) P.latIdxBox
  have hdiff_eq : ∀ u₀ ∈ axisBox (fun _ => (0 : ℝ)) (fun _ => 1),
      (∑ n₁ ∈ P.latIdxBox, ∑ n₂ ∈ P.latIdxBox,
        if n₁ ≠ n₂ ∧ P.shiftPt u₀ n₁ ∈ boxL ∧ P.shiftPt u₀ n₂ ∈ boxL then
          gaussProd u (P.shiftPt u₀ n₁) (P.shiftPt u₀ n₂) else 0) =
      ∑ w ∈ diffBox, if w = 0 then (0 : ℝ) else
        Real.exp (-Real.pi * u * ‖P.alpha • P.Γ.point w‖ ^ 2) *
          ∑ n₂ ∈ P.latIdxBox,
            (if P.shiftPt u₀ n₂ ∈ boxL ∧ (fun r => P.shiftPt u₀ n₂ r + P.alpha * (P.Γ.point w) r) ∈ boxL
              then (1 : ℝ) else 0) := by
    intro u₀ hu₀
    have hshift_diff : ∀ (n₁ n₂ : Fin d → ℤ),
        P.shiftPt u₀ n₁ = fun r => P.shiftPt u₀ n₂ r + P.alpha * (P.Γ.point (n₁ - n₂)) r := by
      intro n₁ n₂; ext r
      rw [P.shiftPt_eq_alpha_point_add u₀ n₁, P.shiftPt_eq_alpha_point_add u₀ n₂]
      have hsub : (P.Γ.point (n₁ - n₂)) r = (P.Γ.point n₁) r - (P.Γ.point n₂) r := by
        change (P.Γ.basis.mulVec (fun j => (((n₁ - n₂) j : ℤ) : ℝ))) r =
          (P.Γ.basis.mulVec (fun j => (n₁ j : ℝ))) r - (P.Γ.basis.mulVec (fun j => (n₂ j : ℝ))) r
        simp only [Matrix.mulVec, dotProduct, Pi.sub_apply, Int.cast_sub, mul_sub, Finset.sum_sub_distrib]
      rw [hsub]; ring
    have hgp_diff : ∀ (n₁ n₂ : Fin d → ℤ),
        gaussProd u (P.shiftPt u₀ n₁) (P.shiftPt u₀ n₂) =
        Real.exp (-Real.pi * u * ‖P.alpha • P.Γ.point (n₁ - n₂)‖ ^ 2) := by
      intro n₁ n₂
      rw [gaussProd_eq_exp_norm_sq]
      have hvec : (EuclideanSpace.equiv (Fin d) ℝ).symm (P.shiftPt u₀ n₁) -
          (EuclideanSpace.equiv (Fin d) ℝ).symm (P.shiftPt u₀ n₂) =
          P.alpha • P.Γ.point (n₁ - n₂) := by
        ext r
        change P.shiftPt u₀ n₁ r - P.shiftPt u₀ n₂ r = P.alpha * (P.Γ.point (n₁ - n₂)) r
        rw [hshift_diff n₁ n₂]; ring
      rw [hvec]
    rw [Finset.sum_comm]
    have hrhs_swap : (∑ w ∈ diffBox, if w = 0 then (0 : ℝ) else
          Real.exp (-Real.pi * u * ‖P.alpha • P.Γ.point w‖ ^ 2) *
            ∑ n₂ ∈ P.latIdxBox,
              (if P.shiftPt u₀ n₂ ∈ boxL ∧ (fun r => P.shiftPt u₀ n₂ r + P.alpha * (P.Γ.point w) r) ∈ boxL
                then (1 : ℝ) else 0)) =
        ∑ n₂ ∈ P.latIdxBox, ∑ w ∈ diffBox,
          if w ≠ 0 ∧ P.shiftPt u₀ n₂ ∈ boxL ∧ (fun r => P.shiftPt u₀ n₂ r + P.alpha * (P.Γ.point w) r) ∈ boxL then
            Real.exp (-Real.pi * u * ‖P.alpha • P.Γ.point w‖ ^ 2) else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ => ?_
      by_cases hw : w = 0
      · simp [hw]
      · simp only [hw, ↓reduceIte, ne_eq, not_false_eq_true, true_and, Finset.mul_sum]
        refine Finset.sum_congr rfl fun n₂ _ => by split_ifs <;> simp
    rw [hrhs_swap]
    refine Finset.sum_congr rfl fun n₂ hn₂ => ?_
    refine Finset.sum_bij_ne_zero (fun n₁ _ _ => n₁ - n₂) ?_ ?_ ?_ ?_
    · intro n₁ hn₁ _; exact Finset.mem_image₂_of_mem hn₁ hn₂
    · intro a₁ _ _ a₂ _ _ h; exact sub_left_inj.mp h
    · intro w _ hne0
      by_cases hcond : w ≠ 0 ∧ P.shiftPt u₀ n₂ ∈ boxL ∧
          (fun r => P.shiftPt u₀ n₂ r + P.alpha * (P.Γ.point w) r) ∈ boxL
      · let n₁ : Fin d → ℤ := w + n₂
        have hsh1 : P.shiftPt u₀ n₁ = fun r => P.shiftPt u₀ n₂ r + P.alpha * (P.Γ.point w) r := by
          have := hshift_diff n₁ n₂
          have hsub : n₁ - n₂ = w := add_sub_cancel_right w n₂
          rwa [hsub] at this
        have hn₁_mem : n₁ ∈ P.latIdxBox := P.mem_latIdxBox_of_mem_cube u₀ hu₀ n₁ (hsh1 ▸ hcond.2.2)
        refine ⟨n₁, hn₁_mem, ?_, add_sub_cancel_right w n₂⟩
        have hne12 : n₁ ≠ n₂ := by
          intro h; apply hcond.1
          have h0 : w + n₂ = 0 + n₂ := by simpa [n₁] using h
          exact add_right_cancel h0
        have hpos : n₁ ≠ n₂ ∧ P.shiftPt u₀ n₁ ∈ boxL ∧ P.shiftPt u₀ n₂ ∈ boxL :=
          ⟨hne12, hsh1 ▸ hcond.2.2, hcond.2.1⟩
        rw [ite_eq_left_iff.mpr fun h => False.elim (h hpos), gaussProd_eq_exp_norm_sq]
        exact (Real.exp_pos _).ne'
      · exact False.elim (hne0 (by simp [hcond]))
    · intro n₁ _ _
      rw [hgp_diff n₁ n₂, hshift_diff n₁ n₂]
      have hiff : n₁ ≠ n₂ ↔ n₁ - n₂ ≠ 0 := sub_ne_zero.symm
      by_cases h1 : n₁ ≠ n₂
      · have h1' : n₁ - n₂ ≠ 0 := hiff.mp h1
        by_cases h2 : P.shiftPt u₀ n₂ ∈ boxL <;>
          by_cases h3 : (fun r => P.shiftPt u₀ n₂ r + P.alpha * (P.Γ.point (n₁ - n₂)) r) ∈ boxL
        · rw [ite_eq_left_iff.mpr (fun h => False.elim (h ⟨h1, h3, h2⟩)),
            ite_eq_left_iff.mpr (fun h => False.elim (h ⟨h1', h2, h3⟩))]
        · rw [ite_eq_right_iff.mpr (fun h => False.elim (h3 h.2.1)),
            ite_eq_right_iff.mpr (fun h => False.elim (h3 h.2.2))]
        · rw [ite_eq_right_iff.mpr (fun h => False.elim (h2 h.2.2)),
            ite_eq_right_iff.mpr (fun h => False.elim (h2 h.2.1))]
        · rw [ite_eq_right_iff.mpr (fun h => False.elim (h2 h.2.2)),
            ite_eq_right_iff.mpr (fun h => False.elim (h2 h.2.1))]
      · have h1' : ¬(n₁ - n₂ ≠ 0) := fun h => h1 (hiff.mpr h)
        rw [ite_eq_right_iff.mpr (fun h => False.elim (h1 h.1)),
          ite_eq_right_iff.mpr (fun h => False.elim (h1' h.1))]
  rw [muU, setIntegral_congr_fun (measurableSet_axisBox _ _) hdiff_eq]
  have hint_w : ∀ w ∈ diffBox,
      IntegrableOn (fun u₀ : Fin d → ℝ => if w = 0 then (0 : ℝ) else
        Real.exp (-Real.pi * u * ‖P.alpha • P.Γ.point w‖ ^ 2) *
          ∑ n₂ ∈ P.latIdxBox,
            if P.shiftPt u₀ n₂ ∈ boxL ∧ (fun r => P.shiftPt u₀ n₂ r + P.alpha * (P.Γ.point w) r) ∈ boxL
            then (1 : ℝ) else 0) (axisBox (fun _ => (0 : ℝ)) (fun _ => 1)) := by
    intro w _
    by_cases hw : w = 0
    · simp [hw]
    · simp only [hw, ↓reduceIte]
      have : IsFiniteMeasure (volume.restrict (axisBox (fun _ : Fin d => (0 : ℝ)) (fun _ => 1))) :=
        ⟨by rw [Measure.restrict_apply_univ, volume_unitCube]; exact ENNReal.one_lt_top⟩
      refine ((integrable_const (P.latIdxBox.card : ℝ)).const_mul
          (Real.exp (-Real.pi * u * ‖P.alpha • P.Γ.point w‖ ^ 2))).mono' ?_ (Filter.Eventually.of_forall fun u₀ => ?_)
      · refine (measurable_const.mul (Finset.measurable_sum _ fun n₂ _ => ?_)).aestronglyMeasurable
        have hc1 : Continuous (fun u₀ => P.shiftPt u₀ n₂) := P.continuous_shiftPt n₂
        have hc2 : Continuous (fun u₀ (r : Fin d) => P.shiftPt u₀ n₂ r + P.alpha * (P.Γ.point w) r) :=
          continuous_pi fun r => ((continuous_apply r).comp hc1).add continuous_const
        exact measurable_const.ite ((hboxL_meas.preimage hc1.measurable).inter (hboxL_meas.preimage hc2.measurable))
          measurable_const
      · rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num))]
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)
        calc _ ≤ ∑ _n₂ ∈ P.latIdxBox, (1 : ℝ) := Finset.sum_le_sum fun _ _ => by split_ifs <;> norm_num
          _ = (P.latIdxBox.card : ℝ) := by simp
  rw [integral_finsetSum diffBox hint_w]
  have heach_w : ∀ w : Fin d → ℤ,
      (1 / (P.L : ℝ) ^ d) * (∫ u₀ in axisBox (fun _ => (0 : ℝ)) (fun _ => 1),
        if w = 0 then (0 : ℝ) else
          Real.exp (-Real.pi * u * ‖P.alpha • P.Γ.point w‖ ^ 2) *
            ∑ n₂ ∈ P.latIdxBox,
              if P.shiftPt u₀ n₂ ∈ boxL ∧ (fun r => P.shiftPt u₀ n₂ r + P.alpha * (P.Γ.point w) r) ∈ boxL
              then (1 : ℝ) else 0) =
      P.rho * (if w = 0 then (0 : ℝ) else
        (∏ r : Fin d, max (1 - |P.alpha * (P.Γ.point w) r| / (P.L : ℝ)) 0) *
          Real.exp (-Real.pi * u * ‖P.alpha • P.Γ.point w‖ ^ 2)) := by
    intro w
    by_cases hw : w = 0
    · simp [hw]
    · simp only [hw, ↓reduceIte]
      rw [MeasureTheory.integral_const_mul]
      let v : Fin d → ℝ := fun r => P.alpha * (P.Γ.point w) r
      let interBox : Set (Fin d → ℝ) := { x : Fin d → ℝ | x ∈ boxL ∧ (fun r => x r + v r) ∈ boxL }
      have hinter_eq : interBox = Set.univ.pi fun r : Fin d =>
          Set.Icc (max 0 (-v r)) (min (P.L : ℝ) ((P.L : ℝ) - v r)) := by
        ext x
        simp only [interBox, Set.mem_ofPred_eq, boxL, axisBox, Set.mem_univ_pi, Set.mem_Icc,
          max_le_iff, le_min_iff]
        refine ⟨fun ⟨h1, h2⟩ r => ⟨⟨(h1 r).1, by linarith [(h2 r).1]⟩, ⟨(h1 r).2, by linarith [(h2 r).2]⟩⟩,
          fun h => ⟨fun r => ⟨(h r).1.1, (h r).2.1⟩, fun r => ⟨by linarith [(h r).1.2], by linarith [(h r).2.2]⟩⟩⟩
      have hinter_meas : MeasurableSet interBox := by
        rw [hinter_eq]; exact MeasurableSet.univ_pi fun _ => measurableSet_Icc
      have hinter_vol : (volume interBox).toReal =
          (P.L : ℝ) ^ d * ∏ r : Fin d, max (1 - |v r| / (P.L : ℝ)) 0 := by
        rw [hinter_eq]
        change ((Measure.pi fun _ : Fin d => (volume : Measure ℝ)) _).toReal = _
        rw [Measure.pi_pi]
        simp_rw [Real.volume_Icc]
        have hofReal_max : ∀ r : Fin d,
            ENNReal.ofReal (min (P.L : ℝ) ((P.L : ℝ) - v r) - max 0 (-v r)) =
            ENNReal.ofReal (max (min (P.L : ℝ) ((P.L : ℝ) - v r) - max 0 (-v r)) 0) := by
          intro r
          rcases le_total 0 (min (P.L : ℝ) ((P.L : ℝ) - v r) - max 0 (-v r)) with h | h
          · rw [max_eq_left h]
          · rw [max_eq_right h, ENNReal.ofReal_of_nonpos h, ENNReal.ofReal_zero]
        simp_rw [hofReal_max]
        rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => le_max_right _ _),
          ENNReal.toReal_ofReal (Finset.prod_nonneg fun _ _ => le_max_right _ _)]
        have hpow : (P.L : ℝ) ^ d = ∏ _r : Fin d, (P.L : ℝ) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        rw [hpow, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun r _ => ?_
        have hdiff : min (P.L : ℝ) ((P.L : ℝ) - v r) - max 0 (-v r) = (P.L : ℝ) - |v r| := by
          rcases le_total 0 (v r) with hv | hv
          · rw [abs_of_nonneg hv, min_eq_right (by linarith), max_eq_left (by linarith)]; ring
          · rw [abs_of_nonpos hv, min_eq_left (by linarith), max_eq_right (by linarith)]
        rw [hdiff, mul_max_of_nonneg _ _ P.L_pos.le, mul_zero]
        congr 1; field_simp [P.L_pos.ne']
      have hres := integral_lattice_shift P.latMat P.latMat_det_ne
        (interBox.indicator (fun _ => (1 : ℝ))) P.latIdxBox
        ((integrable_indicator_iff hinter_meas).mpr (integrableOn_const (by
          have hsub : interBox ⊆ boxL := fun x hx => hx.1
          exact ne_top_of_le_ne_top (by rw [volume_cubeL P.L_pos.le]; exact ENNReal.ofReal_ne_top)
            (measure_mono hsub))))
        (fun u₀ hu₀ n hn => Set.indicator_of_notMem (fun hmem =>
          hn (P.mem_latIdxBox_of_mem_cube u₀ hu₀ n hmem.1)) _)
      have hpt_ind : ∀ u₀ : Fin d → ℝ,
          (∑ n₂ ∈ P.latIdxBox, if P.shiftPt u₀ n₂ ∈ boxL ∧ (fun r => P.shiftPt u₀ n₂ r + P.alpha * (P.Γ.point w) r) ∈ boxL then (1 : ℝ) else 0) =
          ∑ n₂ ∈ P.latIdxBox, interBox.indicator (fun _ => (1 : ℝ)) (P.latMat.mulVec (fun j => (n₂ j : ℝ) + u₀ j)) := by
        intro u₀; refine Finset.sum_congr rfl fun n₂ _ => ?_
        change (if P.shiftPt u₀ n₂ ∈ interBox then (1 : ℝ) else 0) =
          interBox.indicator (fun _ => (1 : ℝ)) (P.shiftPt u₀ n₂)
        by_cases h : P.shiftPt u₀ n₂ ∈ interBox
        · simp [h]
        · simp [h]
      simp_rw [hpt_ind]
      rw [hres, P.latMat_det_abs, inv_inv, integral_indicator hinter_meas, setIntegral_const,
        smul_eq_mul, mul_one, Measure.real, hinter_vol]
      field_simp [hLpow_pos.ne']
      rfl
  rw [Finset.mul_sum, Finset.sum_congr rfl fun w _ => heach_w w, ← Finset.mul_sum]
  congr 1
  symm
  rw [tsum_eq_sum (s := diffBox)]
  intro w hw_not
  by_cases hw0 : w = 0
  · simp [hw0]
  · simp only [hw0, ↓reduceIte]
    by_contra hne
    have hprod_ne : (∏ r : Fin d, max (1 - |P.alpha * (P.Γ.point w) r| / (P.L : ℝ)) 0) ≠ 0 :=
      left_ne_zero_of_mul hne
    have hall_lt : ∀ r : Fin d, |P.alpha * (P.Γ.point w) r| < (P.L : ℝ) := by
      intro r
      have hfac : max (1 - |P.alpha * (P.Γ.point w) r| / (P.L : ℝ)) 0 ≠ 0 :=
        fun h0 => hprod_ne (Finset.prod_eq_zero (Finset.mem_univ r) h0)
      have hpos : 0 < 1 - |P.alpha * (P.Γ.point w) r| / (P.L : ℝ) := by
        by_contra hle; push Not at hle; exact hfac (max_eq_right hle)
      have : |P.alpha * (P.Γ.point w) r| / (P.L : ℝ) < 1 := by linarith
      rwa [div_lt_one P.L_pos] at this
    let x₀ : Fin d → ℝ := fun r => max 0 (-(P.alpha * (P.Γ.point w) r))
    have hx₀_in : x₀ ∈ boxL := fun r _ => by
      dsimp [x₀]; simp only [Set.mem_Icc]
      exact ⟨le_max_left _ _, max_le P.L_pos.le (by linarith [(abs_lt.mp (hall_lt r)).1])⟩
    have hx₀v_in : (fun r => x₀ r + P.alpha * (P.Γ.point w) r) ∈ boxL := fun r _ => by
      dsimp [x₀]; simp only [Set.mem_Icc]
      exact ⟨by linarith [le_max_right (0 : ℝ) (-(P.alpha * (P.Γ.point w) r))],
        by rcases le_total 0 (-(P.alpha * (P.Γ.point w) r)) with h | h
           · rw [max_eq_right h]; linarith [P.L_pos]
           · rw [max_eq_left h]; linarith [(abs_lt.mp (hall_lt r)).2]⟩
    let y₀ : Fin d → ℝ := P.latMat⁻¹.mulVec x₀
    let n₂ : Fin d → ℤ := fun j => Int.floor (y₀ j)
    let u₀ : Fin d → ℝ := fun j => y₀ j - (n₂ j : ℝ)
    have hu₀_in : u₀ ∈ axisBox (fun _ => (0 : ℝ)) (fun _ => 1) := fun j _ => by
      simp only [u₀, n₂, Set.mem_Icc]
      exact ⟨sub_nonneg.mpr (Int.floor_le _), by linarith [Int.lt_floor_add_one (y₀ j)]⟩
    have hsh_n₂ : P.shiftPt u₀ n₂ = x₀ := by
      unfold shiftPt
      have hsum : (fun j : Fin d => (n₂ j : ℝ) + u₀ j) = y₀ := by ext j; simp [u₀]
      rw [hsum]
      dsimp [y₀]
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr P.latMat_det_ne),
        Matrix.one_mulVec]
    have hsh_n₁ : P.shiftPt u₀ (w + n₂) = fun r => x₀ r + P.alpha * (P.Γ.point w) r := by
      ext r
      have h1 := congr_fun (P.shiftPt_eq_alpha_point_add u₀ (w + n₂)) r
      have h2 := congr_fun (P.shiftPt_eq_alpha_point_add u₀ n₂) r
      have hx0 : x₀ r = P.shiftPt u₀ n₂ r := (congr_fun hsh_n₂ r).symm
      have hadd : (P.Γ.point (w + n₂)) r = (P.Γ.point w) r + (P.Γ.point n₂) r := by
        change (P.Γ.basis.mulVec (fun j => (((w + n₂) j : ℤ) : ℝ))) r =
          (P.Γ.basis.mulVec (fun j => (w j : ℝ))) r + (P.Γ.basis.mulVec (fun j => (n₂ j : ℝ))) r
        simp only [Matrix.mulVec, dotProduct, Pi.add_apply, Int.cast_add, mul_add, Finset.sum_add_distrib]
      rw [h1, hx0, h2, hadd]; ring
    have hn₂_mem : n₂ ∈ P.latIdxBox := P.mem_latIdxBox_of_mem_cube u₀ hu₀_in n₂ (hsh_n₂ ▸ hx₀_in)
    have hn₁_mem : w + n₂ ∈ P.latIdxBox := P.mem_latIdxBox_of_mem_cube u₀ hu₀_in (w + n₂) (hsh_n₁ ▸ hx₀v_in)
    have hw_mem : w ∈ diffBox := by
      have h := Finset.mem_image₂_of_mem (f := (· - ·)) hn₁_mem hn₂_mem
      rwa [add_sub_cancel_right] at h
    exact hw_not hw_mem

private lemma S_flat_T2_le {u : ℝ} (hu : 0 < u) :
    let boxL : Set (Fin d → ℝ) := axisBox (fun _ => (0 : ℝ)) (fun _ => (P.L : ℝ))
    let T2 : P.Omega → ℝ := fun ω =>
      ∑ n ∈ P.latIdxBox, ∑ k : Fin P.rMax,
        if P.shiftPt ω.1 n ∈ boxL ∧ k.1 < P.rCount ω.1 then
          gaussProd u (P.shiftPt ω.1 n) (ω.2 k) else 0
    0 ≤ (2 / (P.L : ℝ) ^ d) * (∫ ω, T2 ω ∂P.muFlat) ∧
    (2 / (P.L : ℝ) ^ d) * (∫ ω, T2 ω ∂P.muFlat) ≤
      (6 * P.C₁ * (Real.log (2 * (P.L : ℝ))) ^ d / (P.L : ℝ) ^ d) * u ^ (-(d : ℝ) / 2) := by
  intro boxL T2
  have hboxL_meas : MeasurableSet boxL := measurableSet_axisBox _ _
  have hLpow_pos : 0 < (P.L : ℝ) ^ d := pow_pos P.L_pos d
  have hgp_cont : Continuous (Function.uncurry (gaussProd (d := d) u)) := by
    unfold gaussProd gauss1D; refine continuous_finsetProd _ fun _ _ => by fun_prop
  have hgp_nn : ∀ x y : Fin d → ℝ, 0 ≤ gaussProd u x y := fun x y => by
    rw [gaussProd_eq_exp_norm_sq]; exact Real.exp_nonneg _
  have hgp_le1 : ∀ x y : Fin d → ℝ, gaussProd u x y ≤ 1 := fun x y => by
    rw [gaussProd_eq_exp_norm_sq]
    exact Real.exp_le_one_iff.mpr (by rw [neg_mul, neg_mul]; linarith [show 0 ≤ Real.pi * u *
      ‖(EuclideanSpace.equiv (Fin d) ℝ).symm x - (EuclideanSpace.equiv (Fin d) ℝ).symm y‖ ^ 2 by positivity])
  have hgp_bd : ∀ x y : Fin d → ℝ, ‖gaussProd u x y‖ ≤ 1 := fun x y => by
    rw [Real.norm_of_nonneg (hgp_nn x y)]; exact hgp_le1 x y
  have hm_sh : ∀ n : Fin d → ℤ, Measurable (fun ω : P.Omega => P.shiftPt ω.1 n) := fun n =>
    (P.continuous_shiftPt n).measurable.comp measurable_fst
  have hm_w : ∀ k : Fin P.rMax, Measurable (fun ω : P.Omega => ω.2 k) := fun k =>
    (measurable_pi_apply k).comp measurable_snd
  have hm_rc : Measurable (fun ω : P.Omega => P.rCount ω.1) := P.measurable_rCount.comp measurable_fst
  have hT2_int : Integrable T2 P.muFlat := by
    refine (integrable_const ((P.latIdxBox.card : ℝ) * (P.rMax : ℝ))).mono' ?_ (Filter.Eventually.of_forall fun ω => ?_)
    · exact (Finset.measurable_sum _ fun n _ => Finset.measurable_sum _ fun k _ =>
        (hgp_cont.measurable.comp ((hm_sh n).prodMk (hm_w k))).ite
          ((hboxL_meas.preimage (hm_sh n)).inter (measurableSet_lt measurable_const hm_rc))
          measurable_const).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> [exact hgp_nn _ _; exact le_rfl])]
      calc T2 ω ≤ ∑ _n ∈ P.latIdxBox, ∑ _k : Fin P.rMax, (1 : ℝ) :=
            Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => by split_ifs <;> [exact hgp_le1 _ _; norm_num]
        _ = (P.latIdxBox.card : ℝ) * (P.rMax : ℝ) := by simp [Finset.sum_const, Fintype.card_fin]
  have hT2_nn : 0 ≤ ∫ ω, T2 ω ∂P.muFlat :=
    integral_nonneg fun ω => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
      split_ifs <;> [exact hgp_nn _ _; exact le_rfl]
  refine ⟨mul_nonneg (by positivity) hT2_nn, ?_⟩
  rw [muFlat, integral_prod _ hT2_int]
  have hsec : ∀ᵐ u₀ ∂P.muU, (∫ w, T2 (u₀, w) ∂P.muAdd) ≤
      3 * P.C₁ * (Real.log (2 * (P.L : ℝ))) ^ d * u ^ (-(d : ℝ) / 2) := by
    filter_upwards [ae_restrict_mem (measurableSet_axisBox _ _)] with u₀ hu₀
    have hterm_int : ∀ (n : Fin d → ℤ) (k : Fin P.rMax),
        Integrable (fun w : Fin P.rMax → Fin d → ℝ =>
          if P.shiftPt u₀ n ∈ boxL ∧ k.1 < P.rCount u₀ then gaussProd u (P.shiftPt u₀ n) (w k) else 0) P.muAdd := by
      intro n k
      refine (integrable_const (1 : ℝ)).mono' ?_ (Filter.Eventually.of_forall fun w => by
        split_ifs <;> [exact hgp_bd _ _; norm_num])
      exact ((hgp_cont.measurable.comp (measurable_const.prodMk (measurable_pi_apply k))).ite
        (MeasurableSet.const _) measurable_const).aestronglyMeasurable
    dsimp only [T2]
    rw [integral_finsetSum _ fun n _ => integrable_finsetSum _ fun k _ => hterm_int n k]
    have heach : ∀ (n : Fin d → ℤ) (k : Fin P.rMax),
        (∫ w, (if P.shiftPt u₀ n ∈ boxL ∧ k.1 < P.rCount u₀ then gaussProd u (P.shiftPt u₀ n) (w k) else 0) ∂P.muAdd) ≤
        if P.shiftPt u₀ n ∈ boxL ∧ k.1 < P.rCount u₀ then ((P.L : ℝ) ^ d)⁻¹ * u ^ (-(d : ℝ) / 2) else 0 := by
      intro n k
      by_cases hc : P.shiftPt u₀ n ∈ boxL ∧ k.1 < P.rCount u₀
      · simp only [hc.1, hc.2, and_self, ↓reduceIte]
        have hmp : MeasurePreserving (Function.eval k) P.muAdd P.muBox :=
          MeasureTheory.measurePreserving_eval (fun _ : Fin P.rMax => P.muBox) k
        have hcomp : (∫ w, gaussProd u (P.shiftPt u₀ n) (w k) ∂P.muAdd) =
            ∫ y, gaussProd u (P.shiftPt u₀ n) y ∂P.muBox := by
          rw [← hmp.map_eq, integral_map (measurable_pi_apply k).aemeasurable
            ((hgp_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)]
        rw [hcomp]
        exact P.S_flat_row_gauss_le hu (P.shiftPt u₀ n)
      · simp [hc]
    have hcard_n : (P.latIdxBox.filter fun n => P.shiftPt u₀ n ∈ boxL).card ≤ P.L ^ d := by
      have h1 := (P.rCount_bounds u₀ hu₀).1
      unfold latPts at h1
      rwa [Finset.card_image_of_injective _ (P.shiftPt_injective u₀)] at h1
    have hcard_k : (Finset.univ.filter fun k : Fin P.rMax => k.1 < P.rCount u₀).card = P.rCount u₀ := by
      have hrc := (P.rCount_bounds u₀ hu₀).2.2.2
      have hbij : (Finset.univ.filter fun k : Fin P.rMax => k.1 < P.rCount u₀).card =
          (Finset.range (P.rCount u₀)).card := by
        refine Finset.card_bij (fun k _ => k.1) ?_ ?_ ?_
        · intro k hk; exact Finset.mem_range.mpr (Finset.mem_filter.mp hk).2
        · intro k₁ _ k₂ _ h; exact Fin.ext h
        · intro m hm
          have hlt : m < P.rCount u₀ := Finset.mem_range.mp hm
          exact ⟨⟨m, lt_of_lt_of_le hlt hrc⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
      rw [hbij, Finset.card_range]
    calc ∑ n ∈ P.latIdxBox, ∫ w, ∑ k : Fin P.rMax,
            (if P.shiftPt u₀ n ∈ boxL ∧ k.1 < P.rCount u₀ then gaussProd u (P.shiftPt u₀ n) (w k) else 0) ∂P.muAdd
        = ∑ n ∈ P.latIdxBox, ∑ k : Fin P.rMax,
            ∫ w, (if P.shiftPt u₀ n ∈ boxL ∧ k.1 < P.rCount u₀ then gaussProd u (P.shiftPt u₀ n) (w k) else 0) ∂P.muAdd :=
          Finset.sum_congr rfl fun n _ => integral_finsetSum _ fun k _ => hterm_int n k
      _ ≤ ∑ n ∈ P.latIdxBox, ∑ k : Fin P.rMax,
            if P.shiftPt u₀ n ∈ boxL ∧ k.1 < P.rCount u₀ then ((P.L : ℝ) ^ d)⁻¹ * u ^ (-(d : ℝ) / 2) else 0 :=
          Finset.sum_le_sum fun n _ => Finset.sum_le_sum fun k _ => heach n k
      _ = ((P.latIdxBox.filter fun n => P.shiftPt u₀ n ∈ boxL).card : ℝ) * (P.rCount u₀ : ℝ) *
            (((P.L : ℝ) ^ d)⁻¹ * u ^ (-(d : ℝ) / 2)) := by
          have hrew : (∑ n ∈ P.latIdxBox, ∑ k : Fin P.rMax,
                if P.shiftPt u₀ n ∈ boxL ∧ k.1 < P.rCount u₀ then ((P.L : ℝ) ^ d)⁻¹ * u ^ (-(d : ℝ) / 2) else 0) =
              ∑ n ∈ P.latIdxBox.filter (fun n => P.shiftPt u₀ n ∈ boxL),
                ∑ _k ∈ Finset.univ.filter (fun k : Fin P.rMax => k.1 < P.rCount u₀),
                  (((P.L : ℝ) ^ d)⁻¹ * u ^ (-(d : ℝ) / 2)) := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun n _ => ?_
            by_cases hn : P.shiftPt u₀ n ∈ boxL
            · simp only [hn, true_and, ↓reduceIte]
              exact (Finset.sum_filter _ _).symm
            · simp [hn]
          rw [hrew]; simp [Finset.sum_const, hcard_k, mul_assoc]
      _ ≤ (P.L : ℝ) ^ d * (3 * P.C₁ * (Real.log (2 * (P.L : ℝ))) ^ d) *
            (((P.L : ℝ) ^ d)⁻¹ * u ^ (-(d : ℝ) / 2)) := by
          have h1 : ((P.latIdxBox.filter fun n => P.shiftPt u₀ n ∈ boxL).card : ℝ) ≤ (P.L : ℝ) ^ d := by
            exact_mod_cast hcard_n
          have h2 := (P.rCount_bounds u₀ hu₀).2.2.1
          have h3 : 0 ≤ ((P.L : ℝ) ^ d)⁻¹ * u ^ (-(d : ℝ) / 2) := by positivity
          gcongr
      _ = 3 * P.C₁ * (Real.log (2 * (P.L : ℝ))) ^ d * u ^ (-(d : ℝ) / 2) := by
          field_simp [hLpow_pos.ne']
  have hint_le : (∫ u₀, ∫ w, T2 (u₀, w) ∂P.muAdd ∂P.muU) ≤
      3 * P.C₁ * (Real.log (2 * (P.L : ℝ))) ^ d * u ^ (-(d : ℝ) / 2) := by
    calc _ ≤ ∫ _u₀, (3 * P.C₁ * (Real.log (2 * (P.L : ℝ))) ^ d * u ^ (-(d : ℝ) / 2)) ∂P.muU :=
          integral_mono_ae hT2_int.integral_prod_left (integrable_const _) hsec
      _ = 3 * P.C₁ * (Real.log (2 * (P.L : ℝ))) ^ d * u ^ (-(d : ℝ) / 2) := by
          rw [integral_const, probReal_univ, one_smul]
  calc (2 / (P.L : ℝ) ^ d) * (∫ u₀, ∫ w, T2 (u₀, w) ∂P.muAdd ∂P.muU)
      ≤ (2 / (P.L : ℝ) ^ d) * (3 * P.C₁ * (Real.log (2 * (P.L : ℝ))) ^ d * u ^ (-(d : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_left hint_le (by positivity)
    _ = (6 * P.C₁ * (Real.log (2 * (P.L : ℝ))) ^ d / (P.L : ℝ) ^ d) * u ^ (-(d : ℝ) / 2) := by ring

private lemma integrable_gaussProd_pi {d m : ℕ} (μ : Measure (Fin m → Fin d → ℝ))
    [IsFiniteMeasure μ] {u : ℝ} (hu : 0 < u) (k₁ k₂ : Fin m) :
    Integrable (fun w : Fin m → Fin d → ℝ => gaussProd u (w k₁) (w k₂)) μ := by
  have hcont : Continuous (fun w : Fin m → Fin d → ℝ => gaussProd u (w k₁) (w k₂)) := by
    unfold gaussProd gauss1D; refine continuous_finsetProd _ fun _ _ => by fun_prop
  refine (integrable_const (1 : ℝ)).mono' hcont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun w => ?_)
  rw [gaussProd_eq_exp_norm_sq, Real.norm_of_nonneg (Real.exp_nonneg _)]
  exact Real.exp_le_one_iff.mpr (by rw [neg_mul, neg_mul]; linarith [show 0 ≤ Real.pi * u *
    ‖(EuclideanSpace.equiv (Fin d) ℝ).symm (w k₁) - (EuclideanSpace.equiv (Fin d) ℝ).symm (w k₂)‖ ^ 2 by positivity])

private lemma S_flat_T3_le {u : ℝ} (hu : 0 < u) :
    let T3 : P.Omega → ℝ := fun ω =>
      ∑ k₁ : Fin P.rMax, ∑ k₂ : Fin P.rMax,
        if k₁ ≠ k₂ ∧ k₁.1 < P.rCount ω.1 ∧ k₂.1 < P.rCount ω.1 then
          gaussProd u (ω.2 k₁) (ω.2 k₂) else 0
    0 ≤ (1 / (P.L : ℝ) ^ d) * (∫ ω, T3 ω ∂P.muFlat) ∧
    (1 / (P.L : ℝ) ^ d) * (∫ ω, T3 ω ∂P.muFlat) ≤
      (9 * P.C₁ ^ 2 * (Real.log (2 * (P.L : ℝ))) ^ (2 * d) / (P.L : ℝ) ^ (2 * d)) * u ^ (-(d : ℝ) / 2) := by
  intro T3
  have hgp_cont : Continuous (Function.uncurry (gaussProd (d := d) u)) := by
    unfold gaussProd gauss1D; refine continuous_finsetProd _ fun _ _ => by fun_prop
  have hgp_nn : ∀ x y : Fin d → ℝ, 0 ≤ gaussProd u x y := fun x y => by
    rw [gaussProd_eq_exp_norm_sq]; exact Real.exp_nonneg _
  have hgp_le1 : ∀ x y : Fin d → ℝ, gaussProd u x y ≤ 1 := fun x y => by
    rw [gaussProd_eq_exp_norm_sq]
    exact Real.exp_le_one_iff.mpr (by rw [neg_mul, neg_mul]; linarith [show 0 ≤ Real.pi * u *
      ‖(EuclideanSpace.equiv (Fin d) ℝ).symm x - (EuclideanSpace.equiv (Fin d) ℝ).symm y‖ ^ 2 by positivity])
  have hgp_bd : ∀ x y : Fin d → ℝ, ‖gaussProd u x y‖ ≤ 1 := fun x y => by
    rw [Real.norm_of_nonneg (hgp_nn x y)]; exact hgp_le1 x y
  have hm_w : ∀ k : Fin P.rMax, Measurable (fun ω : P.Omega => ω.2 k) := fun k =>
    (measurable_pi_apply k).comp measurable_snd
  have hm_rc : Measurable (fun ω : P.Omega => P.rCount ω.1) := P.measurable_rCount.comp measurable_fst
  have hT3_int : Integrable T3 P.muFlat := by
    refine (integrable_const ((P.rMax : ℝ) ^ 2)).mono' ?_ (Filter.Eventually.of_forall fun ω => ?_)
    · exact (Finset.measurable_sum _ fun k₁ _ => Finset.measurable_sum _ fun k₂ _ =>
        (hgp_cont.measurable.comp ((hm_w k₁).prodMk (hm_w k₂))).ite
          ((MeasurableSet.const _).inter ((measurableSet_lt measurable_const hm_rc).inter (measurableSet_lt measurable_const hm_rc)))
          measurable_const).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> [exact hgp_nn _ _; exact le_rfl])]
      calc T3 ω ≤ ∑ _k₁ : Fin P.rMax, ∑ _k₂ : Fin P.rMax, (1 : ℝ) :=
            Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => by split_ifs <;> [exact hgp_le1 _ _; norm_num]
        _ = (P.rMax : ℝ) ^ 2 := by simp [Finset.sum_const, Fintype.card_fin, sq]
  have hT3_nn : 0 ≤ ∫ ω, T3 ω ∂P.muFlat :=
    integral_nonneg fun ω => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
      split_ifs <;> [exact hgp_nn _ _; exact le_rfl]
  refine ⟨mul_nonneg (by positivity) hT3_nn, ?_⟩
  rw [muFlat, integral_prod _ hT3_int]
  have hpair_indep : ∀ k₁ k₂ : Fin P.rMax, k₁ ≠ k₂ →
      (∫ w, gaussProd u (w k₁) (w k₂) ∂P.muAdd) ≤ ((P.L : ℝ) ^ d)⁻¹ * u ^ (-(d : ℝ) / 2) := by
    intro k₁ k₂ hne
    let proj : (Fin P.rMax → Fin d → ℝ) → (Fin d → ℝ) × (Fin d → ℝ) := fun w => (w k₁, w k₂)
    have hmap : Measure.map proj P.muAdd = P.muBox.prod P.muBox := by
      symm
      refine Measure.prod_eq fun s t hs ht => ?_
      rw [Measure.map_apply ((measurable_pi_apply k₁).prodMk (measurable_pi_apply k₂)) (hs.prod ht)]
      have hpre : proj ⁻¹' (s ×ˢ t) =
          Set.univ.pi fun k : Fin P.rMax => if k = k₁ then s else if k = k₂ then t else Set.univ := by
        ext w; simp only [Set.mem_preimage, Set.mem_prod, proj, Set.mem_univ_pi]
        constructor
        · rintro ⟨h1, h2⟩ k
          by_cases hk1 : k = k₁
          · subst hk1; simpa using h1
          · by_cases hk2 : k = k₂
            · subst hk2; simp [hk1, h2]
            · simp [hk1, hk2]
        · intro h; refine ⟨by simpa using h k₁, ?_⟩; have h2 := h k₂; simpa [hne.symm] using h2
      rw [hpre, muAdd, Measure.pi_pi, ← Finset.mul_prod_erase _ _ (Finset.mem_univ k₁)]
      have hk2_mem : k₂ ∈ Finset.univ.erase k₁ := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ k₂⟩
      rw [← Finset.mul_prod_erase _ _ hk2_mem]
      simp only [↓reduceIte, hne.symm]
      have hrest : ∏ k ∈ (Finset.univ.erase k₁).erase k₂,
          P.muBox (if k = k₁ then s else if k = k₂ then t else Set.univ) = 1 := by
        refine Finset.prod_eq_one fun k hk => ?_
        have hk2 : k ≠ k₂ := (Finset.mem_erase.mp hk).1
        have hk1 : k ≠ k₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        simp [hk1, hk2]
      rw [hrest, mul_one]
    have hcomp : (∫ w, gaussProd u (w k₁) (w k₂) ∂P.muAdd) =
        ∫ p : (Fin d → ℝ) × (Fin d → ℝ), gaussProd u p.1 p.2 ∂(P.muBox.prod P.muBox) := by
      rw [← hmap, integral_map ((measurable_pi_apply k₁).prodMk (measurable_pi_apply k₂)).aemeasurable
        hgp_cont.aestronglyMeasurable]
    have hint_prod : Integrable (fun p : (Fin d → ℝ) × (Fin d → ℝ) => gaussProd u p.1 p.2)
        (P.muBox.prod P.muBox) :=
      (integrable_const (1 : ℝ)).mono' hgp_cont.aestronglyMeasurable
        (Filter.Eventually.of_forall fun p => hgp_bd p.1 p.2)
    rw [hcomp, integral_prod _ hint_prod]
    calc (∫ x, ∫ y, gaussProd u x y ∂P.muBox ∂P.muBox)
        ≤ ∫ _x, (((P.L : ℝ) ^ d)⁻¹ * u ^ (-(d : ℝ) / 2)) ∂P.muBox :=
          integral_mono hint_prod.integral_prod_left (integrable_const _) fun x => P.S_flat_row_gauss_le hu x
      _ = ((P.L : ℝ) ^ d)⁻¹ * u ^ (-(d : ℝ) / 2) := by rw [integral_const, probReal_univ, one_smul]
  have hsec : ∀ᵐ u₀ ∂P.muU, (∫ w, T3 (u₀, w) ∂P.muAdd) ≤
      (9 * P.C₁ ^ 2 * (Real.log (2 * (P.L : ℝ))) ^ (2 * d) / (P.L : ℝ) ^ d) * u ^ (-(d : ℝ) / 2) := by
    filter_upwards [ae_restrict_mem (measurableSet_axisBox _ _)] with u₀ hu₀
    have hterm_int : ∀ k₁ k₂ : Fin P.rMax,
        Integrable (fun w : Fin P.rMax → Fin d → ℝ =>
          if k₁ ≠ k₂ ∧ k₁.1 < P.rCount u₀ ∧ k₂.1 < P.rCount u₀ then gaussProd u (w k₁) (w k₂) else 0) P.muAdd := by
      intro k₁ k₂
      by_cases hc : k₁ ≠ k₂ ∧ k₁.1 < P.rCount u₀ ∧ k₂.1 < P.rCount u₀
      · have hfn : (fun w : Fin P.rMax → Fin d → ℝ =>
            if k₁ ≠ k₂ ∧ k₁.1 < P.rCount u₀ ∧ k₂.1 < P.rCount u₀ then gaussProd u (w k₁) (w k₂) else 0) =
            fun w => gaussProd u (w k₁) (w k₂) :=
          funext fun _ => ite_eq_left_iff.mpr fun h => False.elim (h hc)
        rw [hfn]
        exact integrable_gaussProd_pi P.muAdd hu k₁ k₂
      · have hfn : (fun w : Fin P.rMax → Fin d → ℝ =>
            if k₁ ≠ k₂ ∧ k₁.1 < P.rCount u₀ ∧ k₂.1 < P.rCount u₀ then gaussProd u (w k₁) (w k₂) else 0) =
            fun _ => (0 : ℝ) :=
          funext fun _ => ite_eq_right_iff.mpr fun h => False.elim (hc h)
        rw [hfn]; exact integrable_zero _ _ _
    dsimp only [T3]
    rw [integral_finsetSum _ fun k₁ _ => integrable_finsetSum _ fun k₂ _ => hterm_int k₁ k₂]
    have hcard_k : (Finset.univ.filter fun k : Fin P.rMax => k.1 < P.rCount u₀).card = P.rCount u₀ := by
      have hrc := (P.rCount_bounds u₀ hu₀).2.2.2
      have hbij : (Finset.univ.filter fun k : Fin P.rMax => k.1 < P.rCount u₀).card =
          (Finset.range (P.rCount u₀)).card := by
        refine Finset.card_bij (fun k _ => k.1) ?_ ?_ ?_
        · intro k hk; exact Finset.mem_range.mpr (Finset.mem_filter.mp hk).2
        · intro k₁ _ k₂ _ h; exact Fin.ext h
        · intro m hm
          have hlt : m < P.rCount u₀ := Finset.mem_range.mp hm
          exact ⟨⟨m, lt_of_lt_of_le hlt hrc⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
      rw [hbij, Finset.card_range]
    calc ∑ k₁ : Fin P.rMax, ∫ w, ∑ k₂ : Fin P.rMax,
            (if k₁ ≠ k₂ ∧ k₁.1 < P.rCount u₀ ∧ k₂.1 < P.rCount u₀ then gaussProd u (w k₁) (w k₂) else 0) ∂P.muAdd
        = ∑ k₁ : Fin P.rMax, ∑ k₂ : Fin P.rMax,
            ∫ w, (if k₁ ≠ k₂ ∧ k₁.1 < P.rCount u₀ ∧ k₂.1 < P.rCount u₀ then gaussProd u (w k₁) (w k₂) else 0) ∂P.muAdd :=
          Finset.sum_congr rfl fun k₁ _ => integral_finsetSum _ fun k₂ _ => hterm_int k₁ k₂
      _ ≤ ∑ k₁ : Fin P.rMax, ∑ k₂ : Fin P.rMax,
            if k₁.1 < P.rCount u₀ ∧ k₂.1 < P.rCount u₀ then ((P.L : ℝ) ^ d)⁻¹ * u ^ (-(d : ℝ) / 2) else 0 := by
          refine Finset.sum_le_sum fun k₁ _ => Finset.sum_le_sum fun k₂ _ => ?_
          by_cases hc : k₁ ≠ k₂ ∧ k₁.1 < P.rCount u₀ ∧ k₂.1 < P.rCount u₀
          · have hfn : (fun w : Fin P.rMax → Fin d → ℝ =>
                if k₁ ≠ k₂ ∧ k₁.1 < P.rCount u₀ ∧ k₂.1 < P.rCount u₀ then gaussProd u (w k₁) (w k₂) else 0) =
                fun w => gaussProd u (w k₁) (w k₂) :=
              funext fun _ => ite_eq_left_iff.mpr fun h => False.elim (h hc)
            rw [hfn, ite_eq_left_iff.mpr fun h => False.elim (h ⟨hc.2.1, hc.2.2⟩)]
            exact hpair_indep k₁ k₂ hc.1
          · simp only [hc, ↓reduceIte, integral_zero]
            split_ifs <;> positivity
      _ = (P.rCount u₀ : ℝ) ^ 2 * (((P.L : ℝ) ^ d)⁻¹ * u ^ (-(d : ℝ) / 2)) := by
          have hrew : (∑ k₁ : Fin P.rMax, ∑ k₂ : Fin P.rMax,
                if k₁.1 < P.rCount u₀ ∧ k₂.1 < P.rCount u₀ then ((P.L : ℝ) ^ d)⁻¹ * u ^ (-(d : ℝ) / 2) else 0) =
              ∑ _k₁ ∈ Finset.univ.filter (fun k : Fin P.rMax => k.1 < P.rCount u₀),
                ∑ _k₂ ∈ Finset.univ.filter (fun k : Fin P.rMax => k.1 < P.rCount u₀),
                  (((P.L : ℝ) ^ d)⁻¹ * u ^ (-(d : ℝ) / 2)) := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun k₁ _ => ?_
            by_cases h1 : k₁.1 < P.rCount u₀
            · simp only [h1, true_and, ↓reduceIte, Finset.sum_filter]
            · simp [h1]
          rw [hrew]; simp [Finset.sum_const, hcard_k, sq, mul_assoc]
      _ ≤ (3 * P.C₁ * (Real.log (2 * (P.L : ℝ))) ^ d) ^ 2 * (((P.L : ℝ) ^ d)⁻¹ * u ^ (-(d : ℝ) / 2)) := by
          have hrc := (P.rCount_bounds u₀ hu₀).2.2.1
          have hsq := pow_le_pow_left₀ (Nat.cast_nonneg _) hrc 2
          exact mul_le_mul_of_nonneg_right hsq (by positivity)
      _ = (9 * P.C₁ ^ 2 * (Real.log (2 * (P.L : ℝ))) ^ (2 * d) / (P.L : ℝ) ^ d) * u ^ (-(d : ℝ) / 2) := by
          have hlog2 : ((Real.log (2 * (P.L : ℝ))) ^ d) ^ 2 = (Real.log (2 * (P.L : ℝ))) ^ (2 * d) := by
            rw [← pow_mul, mul_comm d 2]
          rw [mul_pow, mul_pow, hlog2, div_eq_mul_inv]; ring
  have hint_le : (∫ u₀, ∫ w, T3 (u₀, w) ∂P.muAdd ∂P.muU) ≤
      (9 * P.C₁ ^ 2 * (Real.log (2 * (P.L : ℝ))) ^ (2 * d) / (P.L : ℝ) ^ d) * u ^ (-(d : ℝ) / 2) := by
    calc _ ≤ ∫ _u₀, ((9 * P.C₁ ^ 2 * (Real.log (2 * (P.L : ℝ))) ^ (2 * d) / (P.L : ℝ) ^ d) * u ^ (-(d : ℝ) / 2)) ∂P.muU :=
          integral_mono_ae hT3_int.integral_prod_left (integrable_const _) hsec
      _ = _ := by rw [integral_const, probReal_univ, one_smul]
  calc (1 / (P.L : ℝ) ^ d) * (∫ u₀, ∫ w, T3 (u₀, w) ∂P.muAdd ∂P.muU)
      ≤ (1 / (P.L : ℝ) ^ d) * ((9 * P.C₁ ^ 2 * (Real.log (2 * (P.L : ℝ))) ^ (2 * d) / (P.L : ℝ) ^ d) *
          u ^ (-(d : ℝ) / 2)) := mul_le_mul_of_nonneg_left hint_le (by positivity)
    _ = (9 * P.C₁ ^ 2 * (Real.log (2 * (P.L : ℝ))) ^ (2 * d) / (P.L : ℝ) ^ (2 * d)) * u ^ (-(d : ℝ) / 2) := by
        rw [two_mul d, pow_add]; ring

/-- Exact pair-class bounds for `S_flat u` (`u > 0`, eqs. 5.28--5.30):
1. `S_flat u = S_lat + 2 * S_cross + S_add` where:
   - `S_lat = P.rho * ∑' w : Fin d → ℤ, if w = 0 then 0 else (∏ r, max (1 - |P.alpha * (P.Γ.point w) r| / L) 0) * exp(-π u ‖P.alpha • P.Γ.point w‖^2)`
   - `0 ≤ 2 * S_cross ≤ (6 * C_1 * (log(2L))^d / L^d) * u^(-d/2)`
   - `0 ≤ S_add ≤ (9 * C_1^2 * (log(2L))^(2d) / L^(2d)) * u^(-d/2)`. -/
theorem S_flat_pair_class_bounds {u : ℝ} (hu : 0 < u) :
    let Slat : ℝ := P.rho * ∑' w : Fin d → ℤ,
      if w = 0 then (0 : ℝ) else
        (∏ r : Fin d, max (1 - |P.alpha * (P.Γ.point w) r| / (P.L : ℝ)) 0) *
          Real.exp (-Real.pi * u * ‖P.alpha • P.Γ.point w‖ ^ 2)
    Slat ≤ P.S_flat u ∧
    P.S_flat u ≤ Slat +
      (6 * P.C₁ * (Real.log (2 * (P.L : ℝ))) ^ d / (P.L : ℝ) ^ d +
       9 * P.C₁ ^ 2 * (Real.log (2 * (P.L : ℝ))) ^ (2 * d) / (P.L : ℝ) ^ (2 * d)) *
        u ^ (-(d : ℝ) / 2) := by
  intro Slat
  let boxL : Set (Fin d → ℝ) := axisBox (fun _ => (0 : ℝ)) (fun _ => (P.L : ℝ))
  have hboxL_meas : MeasurableSet boxL := measurableSet_axisBox _ _
  have hgp_cont : Continuous (Function.uncurry (gaussProd (d := d) u)) := by
    unfold gaussProd gauss1D; refine continuous_finsetProd _ fun _ _ => by fun_prop
  have hgp_symm : ∀ x y : Fin d → ℝ, gaussProd u x y = gaussProd u y x := fun x y => by
    rw [gaussProd_eq_exp_norm_sq, gaussProd_eq_exp_norm_sq, norm_sub_rev]
  have hgp_nn : ∀ x y : Fin d → ℝ, 0 ≤ gaussProd u x y := fun x y => by
    rw [gaussProd_eq_exp_norm_sq]; exact Real.exp_nonneg _
  have hgp_le1 : ∀ x y : Fin d → ℝ, gaussProd u x y ≤ 1 := fun x y => by
    rw [gaussProd_eq_exp_norm_sq]
    exact Real.exp_le_one_iff.mpr (by rw [neg_mul, neg_mul]; linarith [show 0 ≤ Real.pi * u *
      ‖(EuclideanSpace.equiv (Fin d) ℝ).symm x - (EuclideanSpace.equiv (Fin d) ℝ).symm y‖ ^ 2 by positivity])
  let T1 : P.Omega → ℝ := fun ω =>
    ∑ n₁ ∈ P.latIdxBox, ∑ n₂ ∈ P.latIdxBox,
      if n₁ ≠ n₂ ∧ P.shiftPt ω.1 n₁ ∈ boxL ∧ P.shiftPt ω.1 n₂ ∈ boxL then
        gaussProd u (P.shiftPt ω.1 n₁) (P.shiftPt ω.1 n₂) else 0
  let T2 : P.Omega → ℝ := fun ω =>
    ∑ n ∈ P.latIdxBox, ∑ k : Fin P.rMax,
      if P.shiftPt ω.1 n ∈ boxL ∧ k.1 < P.rCount ω.1 then
        gaussProd u (P.shiftPt ω.1 n) (ω.2 k) else 0
  let T3 : P.Omega → ℝ := fun ω =>
    ∑ k₁ : Fin P.rMax, ∑ k₂ : Fin P.rMax,
      if k₁ ≠ k₂ ∧ k₁.1 < P.rCount ω.1 ∧ k₂.1 < P.rCount ω.1 then
        gaussProd u (ω.2 k₁) (ω.2 k₂) else 0
  have hm_sh : ∀ n : Fin d → ℤ, Measurable (fun ω : P.Omega => P.shiftPt ω.1 n) := fun n =>
    (P.continuous_shiftPt n).measurable.comp measurable_fst
  have hm_w : ∀ k : Fin P.rMax, Measurable (fun ω : P.Omega => ω.2 k) := fun k =>
    (measurable_pi_apply k).comp measurable_snd
  have hm_rc : Measurable (fun ω : P.Omega => P.rCount ω.1) := P.measurable_rCount.comp measurable_fst
  have hT1_int : Integrable T1 P.muFlat := by
    refine (integrable_const ((P.latIdxBox.card : ℝ) ^ 2)).mono' ?_ (Filter.Eventually.of_forall fun ω => ?_)
    · exact (Finset.measurable_sum _ fun n₁ _ => Finset.measurable_sum _ fun n₂ _ =>
        (hgp_cont.measurable.comp ((hm_sh n₁).prodMk (hm_sh n₂))).ite
          ((MeasurableSet.const _).inter ((hboxL_meas.preimage (hm_sh n₁)).inter (hboxL_meas.preimage (hm_sh n₂))))
          measurable_const).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> [exact hgp_nn _ _; exact le_rfl])]
      calc T1 ω ≤ ∑ _n₁ ∈ P.latIdxBox, ∑ _n₂ ∈ P.latIdxBox, (1 : ℝ) :=
            Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => by split_ifs <;> [exact hgp_le1 _ _; norm_num]
        _ = (P.latIdxBox.card : ℝ) ^ 2 := by simp [Finset.sum_const, sq]
  have hT2_int : Integrable T2 P.muFlat := by
    refine (integrable_const ((P.latIdxBox.card : ℝ) * (P.rMax : ℝ))).mono' ?_ (Filter.Eventually.of_forall fun ω => ?_)
    · exact (Finset.measurable_sum _ fun n _ => Finset.measurable_sum _ fun k _ =>
        (hgp_cont.measurable.comp ((hm_sh n).prodMk (hm_w k))).ite
          ((hboxL_meas.preimage (hm_sh n)).inter (measurableSet_lt measurable_const hm_rc))
          measurable_const).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> [exact hgp_nn _ _; exact le_rfl])]
      calc T2 ω ≤ ∑ _n ∈ P.latIdxBox, ∑ _k : Fin P.rMax, (1 : ℝ) :=
            Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => by split_ifs <;> [exact hgp_le1 _ _; norm_num]
        _ = (P.latIdxBox.card : ℝ) * (P.rMax : ℝ) := by simp [Finset.sum_const, Fintype.card_fin]
  have hT3_int : Integrable T3 P.muFlat := by
    refine (integrable_const ((P.rMax : ℝ) ^ 2)).mono' ?_ (Filter.Eventually.of_forall fun ω => ?_)
    · exact (Finset.measurable_sum _ fun k₁ _ => Finset.measurable_sum _ fun k₂ _ =>
        (hgp_cont.measurable.comp ((hm_w k₁).prodMk (hm_w k₂))).ite
          ((MeasurableSet.const _).inter ((measurableSet_lt measurable_const hm_rc).inter (measurableSet_lt measurable_const hm_rc)))
          measurable_const).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> [exact hgp_nn _ _; exact le_rfl])]
      calc T3 ω ≤ ∑ _k₁ : Fin P.rMax, ∑ _k₂ : Fin P.rMax, (1 : ℝ) :=
            Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => by split_ifs <;> [exact hgp_le1 _ _; norm_num]
        _ = (P.rMax : ℝ) ^ 2 := by simp [Finset.sum_const, Fintype.card_fin, sq]
  have hS_split : P.S_flat u =
      (1 / (P.L : ℝ) ^ d) * (∫ ω, T1 ω ∂P.muFlat) +
      (2 / (P.L : ℝ) ^ d) * (∫ ω, T2 ω ∂P.muFlat) +
      (1 / (P.L : ℝ) ^ d) * (∫ ω, T3 ω ∂P.muFlat) := by
    unfold S_flat
    have hae := P.flatPts_pair_sum_ae_eq (gaussProd u) hgp_symm
    have h12 : Integrable (fun ω => T1 ω + 2 * T2 ω) P.muFlat := hT1_int.add (hT2_int.const_mul 2)
    rw [integral_congr_ae hae, integral_add h12 hT3_int, integral_add hT1_int (hT2_int.const_mul 2),
      integral_const_mul]
    ring
  have hT1_eq : (1 / (P.L : ℝ) ^ d) * (∫ ω, T1 ω ∂P.muFlat) = Slat := P.S_flat_T1_eq hu
  rcases P.S_flat_T2_le hu with ⟨hT2_nn, hT2_hi⟩
  rcases P.S_flat_T3_le hu with ⟨hT3_nn, hT3_hi⟩
  rw [hS_split, hT1_eq]
  exact ⟨by linarith, by linarith⟩

/-- Lemma 5.5(2) (eq. 5.25): uniform large-`t` domination independent of `ε ∈ (0, 1/2)` and `L ≥ L₀`. -/
theorem large_t_uniform_bounds {d : ℕ} (Γ : UnitLattice d) (hd : 2 ≤ d) :
    ∃ C₄ : ℝ, 0 < C₄ ∧
      ∀ (P : FlatCubeParams d), P.Γ = Γ →
        ∀ (ε t : ℝ), 0 < ε → ε < 1 / 2 → 1 ≤ t →
          |P.S_flat (t * (1 + ε)⁻¹ ^ 2) - P.I_flat (t * (1 + ε) ^ 2)| ≤ C₄ * t ^ (-(d : ℝ) / 2) ∧
          |P.D_flat t - 1| ≤ C₄ * t ^ (-(d : ℝ) / 2) := by
  rcases unitLattice_theta_sub_one_le_rpow Γ hd with ⟨Cθ, hCθ, htheta⟩
  let C₄ : ℝ := (Cθ + 4) * (9 / 4 : ℝ) ^ ((d : ℝ) / 2) + 1
  refine ⟨C₄, by positivity, fun P hPΓ ε t hε0 hε1 ht1 => ?_⟩
  subst hPΓ
  have ht_pos : 0 < t := by linarith
  have hS_bound : ∀ u : ℝ, (4 / 9 : ℝ) * t ≤ u →
      0 ≤ P.S_flat u ∧ P.S_flat u ≤ (Cθ + 4) * (9 / 4 : ℝ) ^ ((d : ℝ) / 2) * t ^ (-(d : ℝ) / 2) := by
    intro u hu
    have hu49 : (4 / 9 : ℝ) ≤ u := by linarith
    have hu_pos : 0 < u := by linarith
    rcases P.S_flat_pair_class_bounds hu_pos with ⟨hlo, hhi⟩
    have hSlat_nn : 0 ≤ P.rho * ∑' w : Fin d → ℤ,
        if w = 0 then (0 : ℝ) else
          (∏ r : Fin d, max (1 - |P.alpha * (P.Γ.point w) r| / (P.L : ℝ)) 0) *
            Real.exp (-Real.pi * u * ‖P.alpha • P.Γ.point w‖ ^ 2) :=
      mul_nonneg P.rho_pos.le (tsum_nonneg fun w => by
        split_ifs
        · exact le_rfl
        · exact mul_nonneg (Finset.prod_nonneg fun _ _ => le_max_right _ _) (Real.exp_nonneg _))
    have hSlat_le : P.rho * (∑' w : Fin d → ℤ,
        if w = 0 then (0 : ℝ) else
          (∏ r : Fin d, max (1 - |P.alpha * (P.Γ.point w) r| / (P.L : ℝ)) 0) *
            Real.exp (-Real.pi * u * ‖P.alpha • P.Γ.point w‖ ^ 2)) ≤ P.Γ.thetaSeries u - 1 := by
      have hsum_u := unitLattice_summable_exp P.Γ hu_pos
      have hsum_ite : Summable (fun w : Fin d → ℤ =>
          if w = 0 then (0 : ℝ) else Real.exp (-Real.pi * u * ‖P.Γ.point w‖ ^ 2)) :=
        Summable.of_nonneg_of_le (fun _ => by split_ifs <;> positivity)
          (fun w => by by_cases h : w = 0 <;> simp [h, Real.exp_nonneg]) hsum_u
      have hterm : ∀ w : Fin d → ℤ,
          (if w = 0 then (0 : ℝ) else
            (∏ r : Fin d, max (1 - |P.alpha * (P.Γ.point w) r| / (P.L : ℝ)) 0) *
              Real.exp (-Real.pi * u * ‖P.alpha • P.Γ.point w‖ ^ 2)) ≤
          if w = 0 then (0 : ℝ) else Real.exp (-Real.pi * u * ‖P.Γ.point w‖ ^ 2) := by
        intro w; by_cases hw : w = 0
        · simp [hw]
        · simp only [hw, ↓reduceIte]
          have hprod1 : (∏ r : Fin d, max (1 - |P.alpha * (P.Γ.point w) r| / (P.L : ℝ)) 0) ≤ 1 := by
            have h1 : (1 : ℝ) = ∏ _r : Fin d, (1 : ℝ) := by simp
            rw [h1]
            exact Finset.prod_le_prod₀ (fun _ _ => le_max_right _ _) (fun r _ =>
              max_le (by linarith [show 0 ≤ |P.alpha * (P.Γ.point w) r| / (P.L : ℝ) by positivity]) zero_le_one)
          have hexp : Real.exp (-Real.pi * u * ‖P.alpha • P.Γ.point w‖ ^ 2) ≤
              Real.exp (-Real.pi * u * ‖P.Γ.point w‖ ^ 2) := by
            apply Real.exp_le_exp.mpr
            rw [norm_smul, Real.norm_of_nonneg P.alpha_pos.le, mul_pow]
            have ha1 : 1 ≤ P.alpha ^ 2 := by nlinarith [P.alpha_ge_one]
            have hpiu : 0 ≤ Real.pi * u := by positivity
            have hnorm_le : ‖P.Γ.point w‖ ^ 2 ≤ P.alpha ^ 2 * ‖P.Γ.point w‖ ^ 2 := by
              nlinarith [ha1, sq_nonneg ‖P.Γ.point w‖]
            nlinarith [hpiu, hnorm_le]
          calc _ ≤ 1 * Real.exp (-Real.pi * u * ‖P.Γ.point w‖ ^ 2) :=
                mul_le_mul hprod1 hexp (Real.exp_nonneg _) zero_le_one
            _ = Real.exp (-Real.pi * u * ‖P.Γ.point w‖ ^ 2) := one_mul _
      have hsum_lhs : Summable (fun w : Fin d → ℤ =>
          if w = 0 then (0 : ℝ) else
            (∏ r : Fin d, max (1 - |P.alpha * (P.Γ.point w) r| / (P.L : ℝ)) 0) *
              Real.exp (-Real.pi * u * ‖P.alpha • P.Γ.point w‖ ^ 2)) :=
        Summable.of_nonneg_of_le (fun w => by
          split_ifs
          · exact le_rfl
          · exact mul_nonneg (Finset.prod_nonneg fun _ _ => le_max_right _ _) (Real.exp_nonneg _))
          hterm hsum_ite
      have htheta_u : P.Γ.thetaSeries u - 1 =
          ∑' w : Fin d → ℤ, if w = 0 then (0 : ℝ) else Real.exp (-Real.pi * u * ‖P.Γ.point w‖ ^ 2) := by
        unfold UnitLattice.thetaSeries
        have h0 : Real.exp (-Real.pi * u * ‖P.Γ.point (0 : Fin d → ℤ)‖ ^ 2) = 1 := by
          rw [unitLattice_point_zero]; simp
        have hsplit := hsum_u.tsum_eq_add_tsum_ite (0 : Fin d → ℤ)
        rw [h0] at hsplit; linarith
      rw [htheta_u]
      have htsum_le := hsum_lhs.tsum_le_tsum hterm hsum_ite
      have htsum_nn : 0 ≤ ∑' w : Fin d → ℤ, if w = 0 then (0 : ℝ) else Real.exp (-Real.pi * u * ‖P.Γ.point w‖ ^ 2) :=
        tsum_nonneg fun _ => by split_ifs <;> positivity
      nlinarith [P.rho_lt_one, P.rho_pos]
    have hcoeff : 6 * P.C₁ * (Real.log (2 * (P.L : ℝ))) ^ d / (P.L : ℝ) ^ d +
        9 * P.C₁ ^ 2 * (Real.log (2 * (P.L : ℝ))) ^ (2 * d) / (P.L : ℝ) ^ (2 * d) ≤ 4 := by
      have h1 : 2 * P.C₁ * (Real.log (2 * (P.L : ℝ))) ^ d / (P.L : ℝ) ^ d ≤ 1 / 2 := P.hL_thresh
      have h2 : 0 ≤ 2 * P.C₁ * (Real.log (2 * (P.L : ℝ))) ^ d / (P.L : ℝ) ^ d := by
        have := P.hC₁; have := P.log2L_pos; have := P.L_pos; positivity
      have h3 : 6 * P.C₁ * (Real.log (2 * (P.L : ℝ))) ^ d / (P.L : ℝ) ^ d =
          3 * (2 * P.C₁ * (Real.log (2 * (P.L : ℝ))) ^ d / (P.L : ℝ) ^ d) := by ring
      have hsq : 9 * P.C₁ ^ 2 * (Real.log (2 * (P.L : ℝ))) ^ (2 * d) / (P.L : ℝ) ^ (2 * d) =
          (9 / 4 : ℝ) * (2 * P.C₁ * (Real.log (2 * (P.L : ℝ))) ^ d / (P.L : ℝ) ^ d) ^ 2 := by
        have hlog2 : ((Real.log (2 * (P.L : ℝ))) ^ d) ^ 2 = (Real.log (2 * (P.L : ℝ))) ^ (2 * d) := by
          rw [← pow_mul, mul_comm d 2]
        have hL2 : ((P.L : ℝ) ^ d) ^ 2 = (P.L : ℝ) ^ (2 * d) := by
          rw [← pow_mul, mul_comm d 2]
        rw [div_pow, mul_pow, mul_pow, hlog2, hL2]; ring
      rw [h3, hsq]; nlinarith
    have hu_rpow : u ^ (-(d : ℝ) / 2) ≤ (9 / 4 : ℝ) ^ ((d : ℝ) / 2) * t ^ (-(d : ℝ) / 2) := by
      have h1 : u ^ (-(d : ℝ) / 2) ≤ ((4 / 9 : ℝ) * t) ^ (-(d : ℝ) / 2) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hu (by linarith [show (0 : ℝ) ≤ (d : ℝ) / 2 by positivity])
      have h2 : ((4 / 9 : ℝ) * t) ^ (-(d : ℝ) / 2) = (9 / 4 : ℝ) ^ ((d : ℝ) / 2) * t ^ (-(d : ℝ) / 2) := by
        rw [Real.mul_rpow (by norm_num) ht_pos.le, show -(d : ℝ) / 2 = -((d : ℝ) / 2) by ring,
          Real.rpow_neg (by norm_num), ← Real.inv_rpow (by norm_num)]; norm_num
      linarith
    have hS_le_u : P.S_flat u ≤ (Cθ + 4) * u ^ (-(d : ℝ) / 2) := by
      have h1 := htheta u hu49
      have h2 := mul_le_mul_of_nonneg_right hcoeff (Real.rpow_nonneg hu_pos.le (-(d : ℝ) / 2))
      linarith
    refine ⟨hSlat_nn.trans hlo, ?_⟩
    calc P.S_flat u ≤ (Cθ + 4) * u ^ (-(d : ℝ) / 2) := hS_le_u
      _ ≤ (Cθ + 4) * ((9 / 4 : ℝ) ^ ((d : ℝ) / 2) * t ^ (-(d : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left hu_rpow (by linarith)
      _ = (Cθ + 4) * (9 / 4 : ℝ) ^ ((d : ℝ) / 2) * t ^ (-(d : ℝ) / 2) := by ring
  constructor
  · have hu_ge : (4 / 9 : ℝ) * t ≤ t * (1 + ε)⁻¹ ^ 2 := by
      have h1 : (2 / 3 : ℝ) ≤ (1 + ε)⁻¹ := by
        rw [le_inv_comm₀ (by norm_num) (by linarith)]; linarith
      have hsq : (4 / 9 : ℝ) ≤ (1 + ε)⁻¹ ^ 2 := by nlinarith
      nlinarith
    have hS := hS_bound (t * (1 + ε)⁻¹ ^ 2) hu_ge
    have hI_nn := P.I_flat_nonneg (t * (1 + ε) ^ 2)
    have hI_le : P.I_flat (t * (1 + ε) ^ 2) ≤ t ^ (-(d : ℝ) / 2) := by
      have h1 := P.I_flat_le_rpow (by positivity : 0 < t * (1 + ε) ^ 2)
      have h2 : (t * (1 + ε) ^ 2) ^ (-(d : ℝ) / 2) ≤ t ^ (-(d : ℝ) / 2) := by
        have h1e : 1 ≤ (1 + ε) ^ 2 := by nlinarith
        exact Real.rpow_le_rpow_of_nonpos ht_pos (by nlinarith)
          (by linarith [show (0 : ℝ) ≤ (d : ℝ) / 2 by positivity])
      exact h1.trans h2
    rw [abs_le]; dsimp [C₄]
    have htp : 0 ≤ t ^ (-(d : ℝ) / 2) := Real.rpow_nonneg ht_pos.le _
    have h94 : (0 : ℝ) ≤ (Cθ + 4) * (9 / 4 : ℝ) ^ ((d : ℝ) / 2) := by positivity
    constructor <;> nlinarith
  · rw [P.D_flat_eq t ht_pos, show 1 + P.S_flat t - P.I_flat t - 1 = P.S_flat t - P.I_flat t by ring]
    have hS := hS_bound t (by linarith)
    have hI_nn := P.I_flat_nonneg t
    have hI_le := P.I_flat_le_rpow ht_pos
    rw [abs_le]; dsimp [C₄]
    have htp : 0 ≤ t ^ (-(d : ℝ) / 2) := Real.rpow_nonneg ht_pos.le _
    have h94 : (0 : ℝ) ≤ (Cθ + 4) * (9 / 4 : ℝ) ^ ((d : ℝ) / 2) := by positivity
    constructor <;> nlinarith

/-- Helper: `(Real.log (2 * (L : ℝ))) ^ d / (L : ℝ) ^ d → 0` as `L → ∞` (`1 ≤ d`). -/
lemma tendsto_log_pow_div_pow_atTop {d : ℕ} (hd : 1 ≤ d) :
    Tendsto (fun L : ℕ => (Real.log (2 * (L : ℝ))) ^ d / (L : ℝ) ^ d) atTop (nhds 0) := by
  have h1 : Tendsto (fun L : ℕ => Real.log (2 * (L : ℝ)) / (L : ℝ)) atTop (nhds 0) := by
    have hbase := Real.tendsto_pow_log_div_mul_add_atTop (1 : ℝ) (0 : ℝ) 1 (by norm_num)
    simp only [pow_one, one_mul, add_zero] at hbase
    have hcomp := hbase.comp (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
    have hmul := hcomp.const_mul (2 : ℝ)
    simp only [mul_zero] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with L hL
    have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
    simp only [Function.comp_apply]
    field_simp [hLpos.ne']
  have hpow := h1.pow d
  rw [zero_pow (by omega : d ≠ 0)] at hpow
  exact hpow.congr fun L => div_pow _ _ d

/-- Existence of the threshold `L₀(Γ)` for any lattice `Γ` with polylog box discrepancy `C₁`. -/
lemma exists_flatCubeParams_family {d : ℕ} (hd : 2 ≤ d) (Γ : UnitLattice d) (cΓ : ℝ) (_hcΓ : 0 < cΓ)
    (_hfloor : ∀ n : Fin d → ℤ, n ≠ 0 → cΓ ≤ ∏ j : Fin d, |(Γ.dual.point n) j|)
    (C₁ : ℝ) (_hC₁ : 0 < C₁)
    (_hdisc : ∀ (T α : ℝ) (x : Euc d) (a b : Fin d → ℝ),
      2 ≤ T → 1 ≤ α → (∀ j : Fin d, 0 ≤ b j - a j ∧ b j - a j ≤ T) →
      |((Set.ncard { n : Fin d → ℤ |
          ∀ j : Fin d, a j ≤ α * (Γ.point n) j + x j ∧
            α * (Γ.point n) j + x j ≤ b j } : ℝ) -
        α ^ (-(d : ℝ)) * ∏ j : Fin d, (b j - a j))| ≤
        C₁ * (Real.log (2 * T)) ^ d) :
    ∃ L₀ : ℕ, 2 ≤ L₀ ∧
      ∀ L : ℕ, L₀ ≤ L →
        2 * C₁ * (Real.log (2 * (L : ℝ))) ^ d / (L : ℝ) ^ d ≤ 1 / 2 := by
  have hlim : Tendsto (fun L : ℕ => 2 * C₁ * ((Real.log (2 * (L : ℝ))) ^ d / (L : ℝ) ^ d))
      atTop (nhds 0) := by
    simpa using (tendsto_log_pow_div_pow_atTop (by omega : 1 ≤ d)).const_mul (2 * C₁)
  have hev := (tendsto_order.mp hlim).2 (1 / 2 : ℝ) (by norm_num)
  rw [Filter.eventually_atTop] at hev
  rcases hev with ⟨N₀, hN₀⟩
  refine ⟨max N₀ 2, le_max_right _ _, fun L hL => ?_⟩
  have h1 := (hN₀ L (le_trans (le_max_left _ _) hL)).le
  linarith [show 2 * C₁ * ((Real.log (2 * (L : ℝ))) ^ d / (L : ℝ) ^ d) =
      2 * C₁ * (Real.log (2 * (L : ℝ))) ^ d / (L : ℝ) ^ d by ring]

/-- Lemma 5.5(3) (eq. 5.26): for every fixed `t > 0`,
`D_{L,Γ}^{flat}(t) → Θ_Γ(t) - t^(-d/2)` as `L → ∞`. -/
theorem D_flat_tendsto_theta {d : ℕ} (hd : 2 ≤ d) (Γ : UnitLattice d) (C₁ : ℝ) (_hC₁ : 0 < C₁)
    (L₀ : ℕ) (P : ∀ L : ℕ, L₀ ≤ L → FlatCubeParams d)
    (hPΓ : ∀ L hL, (P L hL).Γ = Γ)
    (hPC₁ : ∀ L hL, (P L hL).C₁ = C₁)
    (hPL : ∀ L hL, (P L hL).L = L)
    (t : ℝ) (ht : 0 < t) :
    Tendsto (fun L : ℕ => if hL : L₀ ≤ L then (P L hL).D_flat t else 0)
      atTop (nhds (Γ.thetaSeries t - t ^ (-(d : ℝ) / 2))) := by
  have hlog_zero := tendsto_log_pow_div_pow_atTop (by omega : 1 ≤ d)
  have hrho_lim : Tendsto (fun L : ℕ => if hL : L₀ ≤ L then (P L hL).rho else 1) atTop (nhds 1) := by
    have h1 : Tendsto (fun L : ℕ => 1 - 2 * C₁ * ((Real.log (2 * (L : ℝ))) ^ d / (L : ℝ) ^ d))
        atTop (nhds 1) := by
      simpa using tendsto_const_nhds.sub (hlog_zero.const_mul (2 * C₁))
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop L₀] with L hL
    simp only [hL, ↓reduceDIte, FlatCubeParams.rho, hPC₁ L hL, hPL L hL]
    ring
  have halpha_lim : Tendsto (fun L : ℕ => if hL : L₀ ≤ L then (P L hL).alpha else 1) atTop (nhds 1) := by
    have hpow : Tendsto (fun L : ℕ => (if hL : L₀ ≤ L then (P L hL).rho else 1) ^ (-(1 : ℝ) / (d : ℝ)))
        atTop (nhds ((1 : ℝ) ^ (-(1 : ℝ) / (d : ℝ)))) :=
      hrho_lim.rpow_const (Or.inl one_ne_zero)
    rw [Real.one_rpow] at hpow
    refine hpow.congr' ?_
    filter_upwards [eventually_ge_atTop L₀] with L hL
    simp only [hL, ↓reduceDIte, FlatCubeParams.alpha]
  -- 1. `I_flat L t → t^(-d/2)`
  have hI_lim : Tendsto (fun L : ℕ => if hL : L₀ ≤ L then (P L hL).I_flat t else 0)
      atTop (nhds (t ^ (-(d : ℝ) / 2))) := by
    have hpow : Tendsto (fun L : ℕ => (I1D (L : ℝ) t) ^ d) atTop (nhds ((t ^ (-(1 : ℝ) / 2)) ^ d)) :=
      (tendsto_I1D_atTop ht).pow d
    have hpow_eq : (t ^ (-(1 : ℝ) / 2)) ^ d = t ^ (-(d : ℝ) / 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le]; congr 1; ring
    rw [hpow_eq] at hpow
    refine hpow.congr' ?_
    filter_upwards [eventually_ge_atTop L₀] with L hL
    simp only [hL, ↓reduceDIte, (P L hL).I_flat_eq_I1D_pow t, hPL L hL]
  -- 2. `Slat L → Γ.thetaSeries t - 1` by dominated convergence on `tsum`
  let SlatFn : ℕ → ℝ := fun L =>
    if hL : L₀ ≤ L then
      (P L hL).rho * ∑' w : Fin d → ℤ,
        if w = 0 then (0 : ℝ) else
          (∏ r : Fin d, max (1 - |(P L hL).alpha * (Γ.point w) r| / (L : ℝ)) 0) *
            Real.exp (-Real.pi * t * ‖(P L hL).alpha • Γ.point w‖ ^ 2)
    else 0
  have hSlat_lim : Tendsto SlatFn atTop (nhds (Γ.thetaSeries t - 1)) := by
    have hsum_t := unitLattice_summable_exp Γ ht
    have hsum_ite : Summable (fun w : Fin d → ℤ =>
        if w = 0 then (0 : ℝ) else Real.exp (-Real.pi * t * ‖Γ.point w‖ ^ 2)) :=
      Summable.of_nonneg_of_le (fun _ => by split_ifs <;> positivity)
        (fun w => by by_cases h : w = 0 <;> simp [h, Real.exp_nonneg]) hsum_t
    have htheta_sub : Γ.thetaSeries t - 1 =
        ∑' w : Fin d → ℤ, if w = 0 then (0 : ℝ) else Real.exp (-Real.pi * t * ‖Γ.point w‖ ^ 2) := by
      unfold UnitLattice.thetaSeries
      have h0 : Real.exp (-Real.pi * t * ‖Γ.point (0 : Fin d → ℤ)‖ ^ 2) = 1 := by
        rw [unitLattice_point_zero]; simp
      have hsplit := hsum_t.tsum_eq_add_tsum_ite (0 : Fin d → ℤ)
      rw [h0] at hsplit; linarith
    let term : ℕ → (Fin d → ℤ) → ℝ := fun L w =>
      if hL : L₀ ≤ L then
        if w = 0 then (0 : ℝ) else
          (∏ r : Fin d, max (1 - |(P L hL).alpha * (Γ.point w) r| / (L : ℝ)) 0) *
            Real.exp (-Real.pi * t * ‖(P L hL).alpha • Γ.point w‖ ^ 2)
      else 0
    have htsum_lim : Tendsto (fun L => ∑' w : Fin d → ℤ, term L w) atTop
        (nhds (∑' w : Fin d → ℤ, if w = 0 then (0 : ℝ) else Real.exp (-Real.pi * t * ‖Γ.point w‖ ^ 2))) := by
      refine tendsto_tsum_of_dominated_convergence hsum_ite (fun w => ?_)
        (Filter.Eventually.of_forall fun L w => ?_)
      · by_cases hw : w = 0
        · simp only [hw, ↓reduceIte]
          refine tendsto_const_nhds.congr' (Filter.Eventually.of_forall fun L => by
            by_cases hL : L₀ ≤ L <;> simp [term, hL])
        · simp only [hw, ↓reduceIte]
          have hprod_lim : Tendsto (fun L : ℕ =>
              ∏ r : Fin d, max (1 - |(if hL : L₀ ≤ L then (P L hL).alpha else 1) * (Γ.point w) r| / (L : ℝ)) 0)
              atTop (nhds 1) := by
            have h1 : (1 : ℝ) = ∏ _r : Fin d, (1 : ℝ) := by simp
            rw [h1]
            refine tendsto_finsetProd _ fun r _ => ?_
            have hzero : Tendsto (fun L : ℕ =>
                |(if hL : L₀ ≤ L then (P L hL).alpha else 1) * (Γ.point w) r| / (L : ℝ)) atTop (nhds 0) := by
              have hnum : Tendsto (fun L : ℕ =>
                  |(if hL : L₀ ≤ L then (P L hL).alpha else 1) * (Γ.point w) r|) atTop (nhds |(Γ.point w) r|) := by
                simpa using (halpha_lim.mul_const ((Γ.point w) r)).abs
              exact hnum.div_atTop tendsto_natCast_atTop_atTop
            have hsub : Tendsto (fun L : ℕ =>
                1 - |(if hL : L₀ ≤ L then (P L hL).alpha else 1) * (Γ.point w) r| / (L : ℝ)) atTop (nhds 1) := by
              simpa using tendsto_const_nhds.sub hzero
            have hmax := hsub.max (tendsto_const_nhds (x := (0 : ℝ)))
            simpa using hmax
          have hexp_lim : Tendsto (fun L : ℕ =>
              Real.exp (-Real.pi * t * ((if hL : L₀ ≤ L then (P L hL).alpha else 1) * ‖Γ.point w‖) ^ 2))
              atTop (nhds (Real.exp (-Real.pi * t * ‖Γ.point w‖ ^ 2))) := by
            have hsq : Tendsto (fun L : ℕ =>
                -Real.pi * t * ((if hL : L₀ ≤ L then (P L hL).alpha else 1) * ‖Γ.point w‖) ^ 2)
                atTop (nhds (-Real.pi * t * ‖Γ.point w‖ ^ 2)) := by
              simpa using (((halpha_lim.mul_const ‖Γ.point w‖).pow 2).const_mul (-Real.pi * t))
            exact Real.continuous_exp.continuousAt.tendsto.comp hsq
          have hmul := hprod_lim.mul hexp_lim
          rw [one_mul] at hmul
          refine hmul.congr' ?_
          filter_upwards [eventually_ge_atTop L₀] with L hL
          simp only [term, hL, ↓reduceDIte, hw, ↓reduceIte, norm_smul,
            Real.norm_of_nonneg (P L hL).alpha_pos.le]
      · by_cases hL : L₀ ≤ L
        · by_cases hw : w = 0
          · simp [term, hL, hw]
          · simp only [term, hL, ↓reduceDIte, hw, ↓reduceIte]
            rw [Real.norm_of_nonneg (mul_nonneg (Finset.prod_nonneg fun _ _ => le_max_right _ _) (Real.exp_nonneg _))]
            have hprod1 : (∏ r : Fin d, max (1 - |(P L hL).alpha * (Γ.point w) r| / (L : ℝ)) 0) ≤ 1 := by
              have h1 : (1 : ℝ) = ∏ _r : Fin d, (1 : ℝ) := by simp
              rw [h1]
              exact Finset.prod_le_prod₀ (fun _ _ => le_max_right _ _) (fun r _ =>
                max_le (by linarith [show 0 ≤ |(P L hL).alpha * (Γ.point w) r| / (L : ℝ) by positivity]) zero_le_one)
            have hexp : Real.exp (-Real.pi * t * ‖(P L hL).alpha • Γ.point w‖ ^ 2) ≤
                Real.exp (-Real.pi * t * ‖Γ.point w‖ ^ 2) := by
              apply Real.exp_le_exp.mpr
              rw [norm_smul, Real.norm_of_nonneg (P L hL).alpha_pos.le, mul_pow]
              have ha1 : 1 ≤ (P L hL).alpha ^ 2 := by nlinarith [(P L hL).alpha_ge_one]
              have hpit : 0 ≤ Real.pi * t := by positivity
              have hnorm_le : ‖Γ.point w‖ ^ 2 ≤ (P L hL).alpha ^ 2 * ‖Γ.point w‖ ^ 2 := by
                nlinarith [ha1, sq_nonneg ‖Γ.point w‖]
              nlinarith [hpit, hnorm_le]
            calc _ ≤ 1 * Real.exp (-Real.pi * t * ‖Γ.point w‖ ^ 2) :=
                  mul_le_mul hprod1 hexp (Real.exp_nonneg _) zero_le_one
              _ = Real.exp (-Real.pi * t * ‖Γ.point w‖ ^ 2) := one_mul _
        · simp only [term, hL, ↓reduceDIte, norm_zero]
          split_ifs <;> positivity
    rw [htheta_sub]
    have hmul := hrho_lim.mul htsum_lim
    rw [one_mul] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop L₀] with L hL
    simp only [SlatFn, term, hL, ↓reduceDIte]
  -- 3. `S_flat L t → Γ.thetaSeries t - 1` by squeezing against `SlatFn`
  have hS_lim : Tendsto (fun L : ℕ => if hL : L₀ ≤ L then (P L hL).S_flat t else 0)
      atTop (nhds (Γ.thetaSeries t - 1)) := by
    have herr_lim : Tendsto (fun L : ℕ =>
        (6 * C₁ * ((Real.log (2 * (L : ℝ))) ^ d / (L : ℝ) ^ d) +
         9 * C₁ ^ 2 * ((Real.log (2 * (L : ℝ))) ^ d / (L : ℝ) ^ d) ^ 2) * t ^ (-(d : ℝ) / 2))
        atTop (nhds 0) := by
      have h1 := (hlog_zero.const_mul (6 * C₁)).add ((hlog_zero.pow 2).const_mul (9 * C₁ ^ 2))
      simpa using h1.mul_const (t ^ (-(d : ℝ) / 2))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hSlat_lim (by simpa using hSlat_lim.add herr_lim) ?_ ?_
    · filter_upwards [eventually_ge_atTop L₀] with L hL
      simp only [SlatFn, hL, ↓reduceDIte]
      have hb := ((P L hL).S_flat_pair_class_bounds ht).1
      rw [hPΓ L hL, hPL L hL] at hb
      exact hb
    · filter_upwards [eventually_ge_atTop L₀] with L hL
      simp only [SlatFn, hL, ↓reduceDIte]
      have hb := ((P L hL).S_flat_pair_class_bounds ht).2
      rw [hPΓ L hL, hPC₁ L hL, hPL L hL] at hb
      have hrew : (6 * C₁ * (Real.log (2 * (L : ℝ))) ^ d / (L : ℝ) ^ d +
            9 * C₁ ^ 2 * (Real.log (2 * (L : ℝ))) ^ (2 * d) / (L : ℝ) ^ (2 * d)) * t ^ (-(d : ℝ) / 2) =
          (6 * C₁ * ((Real.log (2 * (L : ℝ))) ^ d / (L : ℝ) ^ d) +
            9 * C₁ ^ 2 * ((Real.log (2 * (L : ℝ))) ^ d / (L : ℝ) ^ d) ^ 2) * t ^ (-(d : ℝ) / 2) := by
        have hlog2 : ((Real.log (2 * (L : ℝ))) ^ d) ^ 2 = (Real.log (2 * (L : ℝ))) ^ (2 * d) := by
          rw [← pow_mul, mul_comm d 2]
        have hL2 : ((L : ℝ) ^ d) ^ 2 = (L : ℝ) ^ (2 * d) := by
          rw [← pow_mul, mul_comm d 2]
        rw [div_pow, hlog2, hL2]; ring
      linarith
  -- 4. Combine `D_flat t = 1 + S_flat t - I_flat t`
  have hcomb : Tendsto (fun L : ℕ =>
      1 + (if hL : L₀ ≤ L then (P L hL).S_flat t else 0) -
        (if hL : L₀ ≤ L then (P L hL).I_flat t else 0))
      atTop (nhds (Γ.thetaSeries t - t ^ (-(d : ℝ) / 2))) := by
    have h1 := ((tendsto_const_nhds (x := (1 : ℝ))).add hS_lim).sub hI_lim
    simpa [add_sub_cancel] using h1
  refine hcomb.congr' ?_
  filter_upwards [eventually_ge_atTop L₀] with L hL
  simp only [hL, ↓reduceDIte]
  exact ((P L hL).D_flat_eq t ht).symm

end FlatCubeParams

end SphericalCrystallization
