-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SphericalCrystallization.Core.Basic
public import SphericalCrystallization.Theorems.Prelude

@[expose] public section

namespace SphericalCrystallization

open scoped BigOperators Topology ENNReal Matrix Classical
open MeasureTheory Filter

/-! ### Part 1: Lower-triangular Jacobian determinant and `(1 + ε)`-bi-Lipschitz bound -/

/-- Lower-triangular Jacobian matrix with diagonal `(1, …, 1, J)` has determinant `J` (eq. 2.3). -/
lemma det_lowerTriangular_last_eq (d : ℕ) (hd : 0 < d) (A : Matrix (Fin d) (Fin d) ℝ) (J : ℝ)
    (hlower : ∀ i j : Fin d, i < j → A i j = 0)
    (hinit : ∀ i : Fin d, i.1 + 1 < d → A i i = 1)
    (hlast : ∀ i : Fin d, i.1 + 1 = d → A i i = J) :
    A.det = J := by
  have htri : Aᵀ.BlockTriangular id := fun i j hij => hlower j i hij
  rw [← Matrix.det_transpose A, Matrix.det_of_isUpperTriangular htri]
  simp only [Matrix.transpose_apply]
  let last : Fin d := ⟨d - 1, Nat.sub_lt hd Nat.zero_lt_one⟩
  rw [← Finset.mul_prod_erase Finset.univ (fun i => A i i) (Finset.mem_univ last)]
  have h1 : A last last = J := hlast last (by simp [last]; omega)
  have h2 : ∏ i ∈ Finset.univ.erase last, A i i = 1 := by
    apply Finset.prod_eq_one
    intro i hi
    have hne : i ≠ last := Finset.ne_of_mem_erase hi
    have hlt : i.1 + 1 < d := by
      have hval : i.1 ≠ d - 1 := fun h => hne (Fin.ext h)
      omega
    exact hinit i hlt
  rw [h1, h2, mul_one]

/-- Segment-integral `(1 + ε)`-bi-Lipschitz chordal bound (eqs. 2.4--2.5). -/
lemma biLipschitz_of_fderiv_near_isometry
    (d m : ℕ) (ε : ℝ) (ψ : Euc d → Euc m) (ι₀ : Euc d →L[ℝ] Euc m) (a : ℝ)
    (hε0 : 0 < ε) (_hε1 : ε < 1 / 2) (_ha : 0 < a)
    (hiso : ∀ w : Euc d, ‖ι₀ w‖ = ‖w‖)
    (hψ : ContDiff ℝ 1 ψ)
    (hdf : ∀ w : Euc d, (∀ r : Fin d, |w r| ≤ 2 * a) →
      ‖fderiv ℝ ψ w - ι₀‖ ≤ ε / (1 + ε)) :
    ∀ w w' : Euc d,
      (∀ r : Fin d, |w r| ≤ 2 * a) → (∀ r : Fin d, |w' r| ≤ 2 * a) →
      (1 + ε)⁻¹ * ‖w - w'‖ ≤ ‖ψ w - ψ w'‖ ∧ ‖ψ w - ψ w'‖ ≤ (1 + ε) * ‖w - w'‖ := by
  let S : Set (Euc d) := { w : Euc d | ∀ r : Fin d, |w r| ≤ 2 * a }
  have hS_conv : Convex ℝ S := by
    intro x hx y hy c₁ c₂ hc₁ hc₂ hsum r
    have hcalc : (c₁ • x + c₂ • y) r = c₁ * x r + c₂ * y r := by simp
    rw [hcalc]
    calc
      |c₁ * x r + c₂ * y r| ≤ |c₁ * x r| + |c₂ * y r| := abs_add_le _ _
      _ = c₁ * |x r| + c₂ * |y r| := by
        rw [abs_mul, abs_mul, abs_of_nonneg hc₁, abs_of_nonneg hc₂]
      _ ≤ c₁ * (2 * a) + c₂ * (2 * a) := by
        gcongr
        · exact hx r
        · exact hy r
      _ = (c₁ + c₂) * (2 * a) := by ring
      _ = 2 * a := by rw [hsum, one_mul]
  let g : Euc d → Euc m := fun w => ψ w - ι₀ w
  let η : ℝ := ε / (1 + ε)
  have hg_diff : Differentiable ℝ g :=
    (hψ.differentiable one_ne_zero).sub ι₀.differentiable
  have hg_fderiv : ∀ z : Euc d, fderiv ℝ g z = fderiv ℝ ψ z - ι₀ := by
    intro z
    have h1 : HasFDerivAt ψ (fderiv ℝ ψ z) z := (hψ.differentiable one_ne_zero z).hasFDerivAt
    have h2 : HasFDerivAt ι₀ ι₀ z := ι₀.hasFDerivAt
    exact (h1.sub h2).fderiv
  intro w w' hw hw'
  have hmv : ‖g w - g w'‖ ≤ η * ‖w - w'‖ := by
    have hbound : ∀ z ∈ S, ‖fderiv ℝ g z‖ ≤ η := by
      intro z hz
      rw [hg_fderiv z]
      exact hdf z hz
    exact hS_conv.norm_image_sub_le_of_norm_fderiv_le (fun z _ => hg_diff z) hbound hw' hw
  have hsub : g w - g w' = (ψ w - ψ w') - ι₀ (w - w') := by
    simp only [g, map_sub]
    abel
  rw [hsub] at hmv
  have hι : ‖ι₀ (w - w')‖ = ‖w - w'‖ := hiso (w - w')
  have h1p : (0 : ℝ) < 1 + ε := by linarith
  have hη_le : η ≤ ε := by
    dsimp only [η]
    rw [div_le_iff₀ h1p]
    nlinarith
  have h1_sub_η : 1 - η = (1 + ε)⁻¹ := by
    dsimp only [η]
    field_simp [h1p.ne']
    ring
  constructor
  · have htri : ‖ι₀ (w - w')‖ - ‖ψ w - ψ w'‖ ≤ ‖(ψ w - ψ w') - ι₀ (w - w')‖ := by
      calc ‖ι₀ (w - w')‖ - ‖ψ w - ψ w'‖
          ≤ ‖ι₀ (w - w') - (ψ w - ψ w')‖ := norm_sub_norm_le _ _
        _ = ‖(ψ w - ψ w') - ι₀ (w - w')‖ := norm_sub_rev _ _
    rw [hι] at htri
    nlinarith [h1_sub_η, norm_nonneg (w - w')]
  · have htri : ‖ψ w - ψ w'‖ ≤ ‖ι₀ (w - w')‖ + ‖(ψ w - ψ w') - ι₀ (w - w')‖ := by
      simpa [sub_add_cancel] using norm_add_le (ι₀ (w - w')) ((ψ w - ψ w') - ι₀ (w - w'))
    rw [hι] at htri
    nlinarith [hη_le, norm_nonneg (w - w')]

/-! ### Part 2: Gaussian row integral and short-time asymptotic (Lemma 2.3) -/

/-- Basepoint independence of the Gaussian row integral via extrinsic homogeneity. -/
lemma rowIntegral_eq_basePoint {d m : ℕ} (M : HomogeneousManifold d m)
    {x : Euc m} (hx : x ∈ M.carrier) (u : ℝ) :
    rowIntegral M.volMeasure x u = rowIntegral M.volMeasure M.basePoint u := by
  obtain ⟨T, _, hTx, hTμ⟩ := M.extrinsic_homog x hx M.basePoint M.basePoint_mem
  unfold rowIntegral
  have hmeas : AEMeasurable T M.volMeasure := T.continuous.measurable.aemeasurable
  have hcont : AEStronglyMeasurable
      (fun y : Euc m => Real.exp (-Real.pi * u * ‖M.basePoint - y‖ ^ 2))
      (Measure.map T M.volMeasure) :=
    Continuous.aestronglyMeasurable (by fun_prop)
  calc
    ∫ y, Real.exp (-Real.pi * u * ‖x - y‖ ^ 2) ∂M.volMeasure
        = ∫ y, Real.exp (-Real.pi * u * ‖T x - T y‖ ^ 2) ∂M.volMeasure := by
          congr 1; ext y
          have hd : ‖T x - T y‖ = ‖x - y‖ := by
            simpa [dist_eq_norm] using T.dist_eq x y
          rw [hd]
    _ = ∫ y, Real.exp (-Real.pi * u * ‖M.basePoint - T y‖ ^ 2) ∂M.volMeasure := by
          rw [hTx]
    _ = ∫ y, Real.exp (-Real.pi * u * ‖M.basePoint - y‖ ^ 2) ∂(Measure.map T M.volMeasure) := by
          symm
          exact integral_map hmeas hcont
    _ = ∫ y, Real.exp (-Real.pi * u * ‖M.basePoint - y‖ ^ 2) ∂M.volMeasure := by
          rw [hTμ]

/-- Helper: `rowIntegral M.volMeasure x u ≤ M.vol` for `u > 0`. -/
lemma rowIntegral_le_vol {d m : ℕ} (M : HomogeneousManifold d m) (x : Euc m) {u : ℝ} (hu : 0 < u) :
    rowIntegral M.volMeasure x u ≤ M.vol := by
  have := M.isFiniteMeasure
  unfold rowIntegral
  have hle : ∀ y : Euc m, Real.exp (-Real.pi * u * ‖x - y‖ ^ 2) ≤ (1 : ℝ) := fun y => by
    refine Real.exp_le_one_iff.mpr ?_
    have h1 : 0 ≤ Real.pi * u * ‖x - y‖ ^ 2 := by positivity
    linarith
  calc
    ∫ y, Real.exp (-Real.pi * u * ‖x - y‖ ^ 2) ∂M.volMeasure
        ≤ ∫ _ : Euc m, (1 : ℝ) ∂M.volMeasure := by
          refine integral_mono ?_ (integrable_const (1 : ℝ)) hle
          exact Integrable.mono' (integrable_const (1 : ℝ))
            (by fun_prop) (Filter.Eventually.of_forall fun y => by
              rw [Real.norm_of_nonneg (Real.exp_nonneg _)]; exact hle y)
    _ = M.volMeasure.real Set.univ := by simp
    _ = M.vol := by
          have huniv : M.volMeasure Set.univ = M.volMeasure M.carrier := by
            rw [← measure_add_measure_compl M.isCompact.measurableSet, M.vol_compl_zero, add_zero]
          simp [Measure.real, huniv, M.vol_eq, ENNReal.toReal_ofReal M.vol_pos.le]

/-- Helper: polynomial times Gaussian tail series `∑ (k + 1)^d * exp(-π k^2)` is summable. -/
lemma summable_pow_mul_exp_neg_pi_sq (d : ℕ) :
    Summable (fun k : ℕ => ((k : ℝ) + 1) ^ d * Real.exp (-Real.pi * (k : ℝ) ^ 2)) := by
  have hle : ∀ k : ℕ, ‖((k : ℝ) + 1) ^ d * Real.exp (-Real.pi * (k : ℝ) ^ 2)‖ ≤
      ((k : ℝ) + 1) ^ d * Real.exp (-(k : ℝ)) := by
    intro k
    rw [Real.norm_of_nonneg (by positivity)]
    gcongr
    have hpi : (1 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
    have hksq : (k : ℝ) ≤ (k : ℝ) ^ 2 := by
      rcases k with _ | k
      · simp
      · push_cast
        have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        nlinarith
    nlinarith
  have hsum : Summable (fun k : ℕ => ((k : ℝ) + 1) ^ d * Real.exp (-(k : ℝ))) := by
    have hshift : Summable (fun k : ℕ => (k : ℝ) ^ d * (Real.exp (-1)) ^ k) := by
      have hr : ‖Real.exp (-1)‖ < 1 := by
        rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
        exact Real.exp_lt_one_iff.mpr (by norm_num)
      simpa using summable_pow_mul_geometric_of_norm_lt_one d hr
    have hshift1 : Summable (fun k : ℕ => ((k + 1 : ℕ) : ℝ) ^ d * (Real.exp (-1)) ^ (k + 1)) :=
      (summable_nat_add_iff 1).mpr hshift
    refine (hshift1.mul_left (Real.exp 1)).congr fun k => ?_
    have hexp : Real.exp 1 * (Real.exp (-1)) ^ (k + 1) = Real.exp (-(k : ℝ)) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      congr 1; push_cast; ring
    push_cast
    calc
      Real.exp 1 * (((k : ℝ) + 1) ^ d * Real.exp (-1) ^ (k + 1))
          = ((k : ℝ) + 1) ^ d * (Real.exp 1 * Real.exp (-1) ^ (k + 1)) := by ring
      _ = ((k : ℝ) + 1) ^ d * Real.exp (-(k : ℝ)) := by rw [hexp]
  exact Summable.of_norm_bounded hsum hle

/-- Global Ahlfors shell upper bound `b(u) ≤ C_1 * u^(-d/2)` for all `u > 0`. -/
lemma rowIntegral_le_const_mul_rpow {d m : ℕ} (M : HomogeneousManifold d m) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ u : ℝ, 0 < u →
      rowIntegral M.volMeasure M.basePoint u ≤ C₁ * u ^ (-(d : ℝ) / 2) := by
  have := M.isFiniteMeasure
  let S : ℝ := ∑' k : ℕ, ((k : ℝ) + 1) ^ d * Real.exp (-Real.pi * (k : ℝ) ^ 2)
  have hS_pos : 0 < S := by
    have h0 : (0 : ℝ) < ((0 : ℕ) + 1 : ℝ) ^ d * Real.exp (-Real.pi * (0 : ℕ) ^ 2) := by simp
    exact lt_of_lt_of_le h0
      ((summable_pow_mul_exp_neg_pi_sq d).le_tsum 0 (fun k _ => by positivity))
  refine ⟨M.ahlforsUpperConst * S, mul_pos M.ahlforsUpperConst_pos hS_pos, fun u hu => ?_⟩
  let r : ℕ → ℝ := fun k => (k : ℝ) / Real.sqrt u
  let A : ℕ → Set (Euc m) := fun k =>
    M.carrier ∩ { y : Euc m | r k ≤ ‖M.basePoint - y‖ } ∩
      { y : Euc m | ‖M.basePoint - y‖ < r (k + 1) }
  have hnorm_meas : Measurable (fun y : Euc m => ‖M.basePoint - y‖) := by fun_prop
  have hA_meas : ∀ k, MeasurableSet (A k) := fun k =>
    (M.isCompact.measurableSet.inter (measurableSet_le measurable_const hnorm_meas)).inter
      (measurableSet_lt hnorm_meas measurable_const)
  have hA_disj : Pairwise (fun j k => Disjoint (A j) (A k)) := by
    intro j k hjk
    rw [Set.disjoint_left]
    intro y hj hk
    have hj2 : ‖M.basePoint - y‖ < r (j + 1) := hj.2
    have hj1 : r j ≤ ‖M.basePoint - y‖ := hj.1.2
    have hk2 : ‖M.basePoint - y‖ < r (k + 1) := hk.2
    have hk1 : r k ≤ ‖M.basePoint - y‖ := hk.1.2
    have hsqrt : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu
    rcases lt_or_gt_of_ne hjk with hlt | hgt
    · have hle : r (j + 1) ≤ r k := by
        dsimp only [r]; gcongr; exact_mod_cast hlt
      linarith
    · have hle : r (k + 1) ≤ r j := by
        dsimp only [r]; gcongr; exact_mod_cast hgt
      linarith
  have hA_cover : (⋃ k : ℕ, A k) = M.carrier := by
    ext y; simp only [Set.mem_iUnion, A, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨k, ⟨hk, _⟩, _⟩; exact hk
    · intro hy
      let k : ℕ := Nat.floor (‖M.basePoint - y‖ * Real.sqrt u)
      refine ⟨k, ⟨hy, ?_⟩, ?_⟩
      · have hsqrt : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu
        rw [div_le_iff₀ hsqrt]
        exact Nat.floor_le (by positivity)
      · have hsqrt : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu
        rw [lt_div_iff₀ hsqrt]
        exact_mod_cast Nat.lt_floor_add_one (‖M.basePoint - y‖ * Real.sqrt u)
  let f : Euc m → ℝ := fun y => Real.exp (-Real.pi * u * ‖M.basePoint - y‖ ^ 2)
  have hf_int : Integrable f M.volMeasure := by
    refine Integrable.mono' (integrable_const (1 : ℝ)) (by fun_prop)
      (Filter.Eventually.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    refine Real.exp_le_one_iff.mpr ?_
    have hpos : 0 ≤ Real.pi * u * ‖M.basePoint - y‖ ^ 2 := by positivity
    linarith
  have hpiece : ∀ k : ℕ,
      ∫ y in A k, f y ∂M.volMeasure ≤
        M.ahlforsUpperConst * (((k : ℝ) + 1) ^ d * Real.exp (-Real.pi * (k : ℝ) ^ 2)) *
          u ^ (-(d : ℝ) / 2) := by
    intro k
    have hsqrt : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu
    have hf_le : ∀ y ∈ A k, f y ≤ Real.exp (-Real.pi * (k : ℝ) ^ 2) := by
      intro y hy
      dsimp only [f]
      apply Real.exp_le_exp.mpr
      have hy1 : r k ≤ ‖M.basePoint - y‖ := hy.1.2
      have hsq : (r k) ^ 2 ≤ ‖M.basePoint - y‖ ^ 2 := by
        nlinarith [show (0 : ℝ) ≤ r k by positivity]
      have hrk : u * (r k) ^ 2 = (k : ℝ) ^ 2 := by
        dsimp only [r]
        rw [div_pow, Real.sq_sqrt hu.le]
        field_simp [hu.ne']
      have hmul : (k : ℝ) ^ 2 ≤ u * ‖M.basePoint - y‖ ^ 2 := by nlinarith
      nlinarith [Real.pi_pos]
    have hsub : A k ⊆ M.carrier ∩ Metric.ball M.basePoint (r (k + 1)) := by
      intro y hy
      refine ⟨hy.1.1, ?_⟩
      rw [Metric.mem_ball, dist_comm, dist_eq_norm]
      exact hy.2
    have hvol : M.volMeasure.real (A k) ≤
        M.ahlforsUpperConst * ((k : ℝ) + 1) ^ d * u ^ (-(d : ℝ) / 2) := by
      have h1 : M.volMeasure.real (A k) ≤
          M.volMeasure.real (M.carrier ∩ Metric.ball M.basePoint (r (k + 1))) :=
        measureReal_mono hsub
      have h2 := M.ahlfors_upper M.basePoint (r (k + 1)) (by dsimp only [r]; positivity)
      have hrpow : (r (k + 1)) ^ d = ((k : ℝ) + 1) ^ d * u ^ (-(d : ℝ) / 2) := by
        dsimp only [r]
        rw [div_pow, Nat.cast_add, Nat.cast_one]
        have hsq : (Real.sqrt u) ^ d = u ^ ((d : ℝ) / 2) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hu.le]
          congr 1; ring
        rw [hsq, div_eq_mul_inv, ← Real.rpow_neg hu.le]
        congr 2; ring
      have hreal : M.volMeasure.real (M.carrier ∩ Metric.ball M.basePoint (r (k + 1))) =
          (M.volMeasure (M.carrier ∩ Metric.ball M.basePoint (r (k + 1)))).toReal := rfl
      rw [hreal] at h1
      calc M.volMeasure.real (A k)
          ≤ M.ahlforsUpperConst * (r (k + 1)) ^ d := le_trans h1 h2
        _ = M.ahlforsUpperConst * ((k : ℝ) + 1) ^ d * u ^ (-(d : ℝ) / 2) := by
            rw [hrpow]; ring
    calc
      ∫ y in A k, f y ∂M.volMeasure
          ≤ ∫ _ in A k, Real.exp (-Real.pi * (k : ℝ) ^ 2) ∂M.volMeasure :=
            setIntegral_mono_on hf_int.integrableOn integrableOn_const (hA_meas k) hf_le
      _ = M.volMeasure.real (A k) * Real.exp (-Real.pi * (k : ℝ) ^ 2) := by simp
      _ ≤ (M.ahlforsUpperConst * ((k : ℝ) + 1) ^ d * u ^ (-(d : ℝ) / 2)) *
            Real.exp (-Real.pi * (k : ℝ) ^ 2) := by gcongr
      _ = M.ahlforsUpperConst * (((k : ℝ) + 1) ^ d * Real.exp (-Real.pi * (k : ℝ) ^ 2)) *
            u ^ (-(d : ℝ) / 2) := by ring
  have hsplit : rowIntegral M.volMeasure M.basePoint u =
      ∑' k : ℕ, ∫ y in A k, f y ∂M.volMeasure := by
    unfold rowIntegral
    have hcarrier : ∫ y, f y ∂M.volMeasure = ∫ y in M.carrier, f y ∂M.volMeasure := by
      rw [← integral_add_compl M.isCompact.measurableSet hf_int]
      have hzero : ∫ y in M.carrierᶜ, f y ∂M.volMeasure = 0 := by
        rw [Measure.restrict_eq_zero.mpr M.vol_compl_zero, integral_zero_measure]
      rw [hzero, add_zero]
    rw [hcarrier, ← hA_cover]
    exact integral_iUnion hA_meas hA_disj hf_int.integrableOn
  rw [hsplit]
  have hsum_rhs : Summable (fun k : ℕ =>
      M.ahlforsUpperConst * (((k : ℝ) + 1) ^ d * Real.exp (-Real.pi * (k : ℝ) ^ 2)) *
        u ^ (-(d : ℝ) / 2)) :=
    ((summable_pow_mul_exp_neg_pi_sq d).mul_left M.ahlforsUpperConst).mul_right _
  have hsum_lhs : Summable (fun k : ℕ => ∫ y in A k, f y ∂M.volMeasure) :=
    Summable.of_nonneg_of_le (fun k => setIntegral_nonneg (hA_meas k) (fun y _ => Real.exp_nonneg _))
      hpiece hsum_rhs
  calc
    ∑' k : ℕ, ∫ y in A k, f y ∂M.volMeasure
        ≤ ∑' k : ℕ, M.ahlforsUpperConst *
            (((k : ℝ) + 1) ^ d * Real.exp (-Real.pi * (k : ℝ) ^ 2)) *
            u ^ (-(d : ℝ) / 2) :=
          hsum_lhs.tsum_le_tsum hpiece hsum_rhs
    _ = M.ahlforsUpperConst * S * u ^ (-(d : ℝ) / 2) := by
          rw [tsum_mul_right, tsum_mul_left]

/-- Exact Gaussian integral over `Euc d`: `∫ v : Euc d, exp(-π u ‖v‖^2) = u^(-d/2)`. -/
lemma integral_gaussian_euc {d : ℕ} {u : ℝ} (hu : 0 < u) :
    ∫ v : Euc d, Real.exp (-Real.pi * u * ‖v‖ ^ 2) ∂volume = u ^ (-(d : ℝ) / 2) := by
  have hb : 0 < Real.pi * u := mul_pos Real.pi_pos hu
  have h := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := Euc d) hb
  have hfin : Module.finrank ℝ (Euc d) = d := by simp [Euc]
  rw [hfin] at h
  have hrew : (fun v : Euc d => Real.exp (-Real.pi * u * ‖v‖ ^ 2)) =
      (fun v : Euc d => Real.exp (-(Real.pi * u) * ‖v‖ ^ 2)) := by
    ext v; ring_nf
  rw [hrew, h]
  have hdiv : Real.pi / (Real.pi * u) = u⁻¹ := by
    field_simp [Real.pi_pos.ne', hu.ne']
  rw [hdiv, Real.inv_rpow hu.le, ← Real.rpow_neg hu.le]
  congr 1; ring

/-- Integrability of `exp(-π u ‖v‖^2)` on `Euc d` for `u > 0`. -/
lemma integrable_gaussian_euc {d : ℕ} {u : ℝ} (hu : 0 < u) :
    Integrable (fun v : Euc d => Real.exp (-Real.pi * u * ‖v‖ ^ 2)) volume := by
  have hb : 0 < ((Real.pi * u : ℝ) : ℂ).re := by simpa using mul_pos Real.pi_pos hu
  have h := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := Euc d) hb 0 0).norm
  refine h.congr (Filter.Eventually.of_forall fun v => ?_)
  dsimp only
  have harg : -((Real.pi * u : ℝ) : ℂ) * (‖v‖ : ℂ) ^ 2 + 0 * (@inner ℝ _ _ (0 : Euc d) v : ℂ) =
      ((-Real.pi * u * ‖v‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
  rw [harg, Complex.norm_exp, Complex.ofReal_re]

/-- Scaling of radial Gaussian moments: `∫ v : Euc d, ‖v‖^(2k) * exp(-π u ‖v‖^2) = c * u^(-d/2 - k)`. -/
lemma integral_norm_pow_mul_gaussian {d : ℕ} (k : ℕ) {u : ℝ} (hu : 0 < u) :
    Integrable (fun v : Euc d => ‖v‖ ^ (2 * k) * Real.exp (-Real.pi * u * ‖v‖ ^ 2)) volume ∧
    ∫ v : Euc d, ‖v‖ ^ (2 * k) * Real.exp (-Real.pi * u * ‖v‖ ^ 2) ∂volume =
      (∫ w : Euc d, ‖w‖ ^ (2 * k) * Real.exp (-Real.pi * ‖w‖ ^ 2) ∂volume) *
        u ^ (-(d : ℝ) / 2 - (k : ℝ)) := by
  have hC_base : ∀ (a : ℝ), 0 < a → ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 0 ≤ r →
      r ^ (2 * k) * Real.exp (-a * r ^ 2) ≤ C := by
    intro a ha
    refine ⟨a⁻¹ ^ k * (Nat.factorial k : ℝ), by positivity, fun r _ => ?_⟩
    have hts : (a * r ^ 2) ^ k / (Nat.factorial k : ℝ) ≤ Real.exp (a * r ^ 2) :=
      Real.pow_div_factorial_le_exp _ (by positivity) k
    have hmul : (a * r ^ 2) ^ k * Real.exp (-a * r ^ 2) ≤ (Nat.factorial k : ℝ) := by
      have hpos : 0 < Real.exp (a * r ^ 2) := Real.exp_pos _
      rw [show -a * r ^ 2 = -(a * r ^ 2) by ring, Real.exp_neg, mul_inv_le_iff₀ hpos]
      have hfact : (0 : ℝ) < (Nat.factorial k : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
      linarith [(div_le_iff₀ hfact).mp hts]
    have hpow : r ^ (2 * k) = a⁻¹ ^ k * (a * r ^ 2) ^ k := by
      rw [← mul_pow, show a⁻¹ * (a * r ^ 2) = r ^ 2 by field_simp [ha.ne'], pow_mul]
    calc
      r ^ (2 * k) * Real.exp (-a * r ^ 2)
          = a⁻¹ ^ k * ((a * r ^ 2) ^ k * Real.exp (-a * r ^ 2)) := by rw [hpow]; ring
      _ ≤ a⁻¹ ^ k * (Nat.factorial k : ℝ) := by gcongr
  have hint_u : ∀ (u' : ℝ), 0 < u' →
      Integrable (fun v : Euc d => ‖v‖ ^ (2 * k) * Real.exp (-Real.pi * u' * ‖v‖ ^ 2)) volume := by
    intro u' hu'
    obtain ⟨C, _, hC⟩ := hC_base (Real.pi * u' / 2) (by positivity)
    have hgauss : Integrable (fun v : Euc d => Real.exp (-Real.pi * (u' / 2) * ‖v‖ ^ 2)) volume :=
      integrable_gaussian_euc (by positivity)
    refine Integrable.mono' (hgauss.const_mul C) (by fun_prop)
      (Filter.Eventually.of_forall fun v => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    have hsplit : Real.exp (-Real.pi * u' * ‖v‖ ^ 2) =
        Real.exp (-(Real.pi * u' / 2) * ‖v‖ ^ 2) * Real.exp (-Real.pi * (u' / 2) * ‖v‖ ^ 2) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hsplit, ← mul_assoc]
    gcongr
    exact hC ‖v‖ (norm_nonneg v)
  refine ⟨hint_u u hu, ?_⟩
  let s : ℝ := (Real.sqrt u)⁻¹
  have hs_pos : 0 < s := inv_pos.mpr (Real.sqrt_pos.mpr hu)
  have hfin : Module.finrank ℝ (Euc d) = d := by simp [Euc]
  have hsmul := Measure.integral_comp_smul (volume : Measure (Euc d))
    (fun v : Euc d => ‖v‖ ^ (2 * k) * Real.exp (-Real.pi * u * ‖v‖ ^ 2)) s
  rw [hfin] at hsmul
  have hcomp : ∀ w : Euc d,
      ‖s • w‖ ^ (2 * k) * Real.exp (-Real.pi * u * ‖s • w‖ ^ 2) =
        u ^ (-(k : ℝ)) * (‖w‖ ^ (2 * k) * Real.exp (-Real.pi * ‖w‖ ^ 2)) := by
    intro w
    rw [norm_smul, Real.norm_of_nonneg hs_pos.le, mul_pow, mul_pow]
    have hspow2 : s ^ 2 = u⁻¹ := by dsimp only [s]; rw [inv_pow, Real.sq_sqrt hu.le]
    have hspow2k : s ^ (2 * k) = u ^ (-(k : ℝ)) := by
      rw [pow_mul, hspow2, inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg hu.le]
    have hexp : -Real.pi * u * (s ^ 2 * ‖w‖ ^ 2) = -Real.pi * ‖w‖ ^ 2 := by
      rw [hspow2]; field_simp [hu.ne']
    rw [hspow2k, hexp]; ring
  simp_rw [hcomp] at hsmul
  rw [integral_const_mul] at hsmul
  have habs : |(s ^ d)⁻¹| = u ^ ((d : ℝ) / 2) := by
    dsimp only [s]
    rw [inv_pow, inv_inv, abs_of_nonneg (pow_nonneg (Real.sqrt_nonneg u) d),
      Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hu.le]
    congr 1; ring
  rw [habs, smul_eq_mul] at hsmul
  have hupos : (0 : ℝ) < u ^ ((d : ℝ) / 2) := Real.rpow_pos_of_pos hu _
  have heq : ∫ v : Euc d, ‖v‖ ^ (2 * k) * Real.exp (-Real.pi * u * ‖v‖ ^ 2) ∂volume =
      (u ^ ((d : ℝ) / 2))⁻¹ *
        (u ^ (-(k : ℝ)) * ∫ w : Euc d, ‖w‖ ^ (2 * k) * Real.exp (-Real.pi * ‖w‖ ^ 2) ∂volume) := by
    rw [hsmul, inv_mul_cancel_left₀ hupos.ne']
  rw [heq]
  have hpow : (u ^ ((d : ℝ) / 2))⁻¹ * u ^ (-(k : ℝ)) = u ^ (-(d : ℝ) / 2 - (k : ℝ)) := by
    rw [← Real.rpow_neg hu.le, ← Real.rpow_add hu]
    congr 1; ring
  calc
    (u ^ ((d : ℝ) / 2))⁻¹ *
        (u ^ (-(k : ℝ)) * ∫ w : Euc d, ‖w‖ ^ (2 * k) * Real.exp (-Real.pi * ‖w‖ ^ 2) ∂volume)
        = ((u ^ ((d : ℝ) / 2))⁻¹ * u ^ (-(k : ℝ))) *
            ∫ w : Euc d, ‖w‖ ^ (2 * k) * Real.exp (-Real.pi * ‖w‖ ^ 2) ∂volume := by ring
    _ = (∫ w : Euc d, ‖w‖ ^ (2 * k) * Real.exp (-Real.pi * ‖w‖ ^ 2) ∂volume) *
          u ^ (-(d : ℝ) / 2 - (k : ℝ)) := by rw [hpow, mul_comm]

/-- Exponential decay beats any power: for `a > 0` and any `p : ℝ`, `exp(-a u) ≤ C u^(-p)` for `u ≥ 1`. -/
lemma exp_neg_le_const_mul_rpow_neg (a p : ℝ) (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : ℝ, 1 ≤ u → Real.exp (-a * u) ≤ C * u ^ (-p) := by
  let k : ℕ := Nat.ceil (max p 0)
  have hk_ge : p ≤ (k : ℝ) := le_trans (le_max_left p 0) (Nat.le_ceil _)
  refine ⟨a⁻¹ ^ k * (Nat.factorial k : ℝ), by positivity, fun u hu1 => ?_⟩
  have hu : 0 < u := by linarith
  have hts : (a * u) ^ k / (Nat.factorial k : ℝ) ≤ Real.exp (a * u) :=
    Real.pow_div_factorial_le_exp (a * u) (by positivity) k
  have hfact : (0 : ℝ) < (Nat.factorial k : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hexp_pos : 0 < Real.exp (a * u) := Real.exp_pos _
  have h1 : Real.exp (-a * u) ≤ (Nat.factorial k : ℝ) / (a * u) ^ k := by
    rw [show -a * u = -(a * u) by ring, Real.exp_neg, le_div_iff₀ (by positivity)]
    rw [inv_mul_le_iff₀ hexp_pos]
    linarith [(div_le_iff₀ hfact).mp hts]
  have h2 : (Nat.factorial k : ℝ) / (a * u) ^ k = (a⁻¹ ^ k * (Nat.factorial k : ℝ)) * u ^ (-(k : ℝ)) := by
    rw [mul_pow, ← Real.rpow_natCast u k, div_eq_mul_inv, mul_inv, ← inv_pow, ← Real.rpow_neg hu.le]
    ring
  have h3 : u ^ (-(k : ℝ)) ≤ u ^ (-p) :=
    Real.rpow_le_rpow_of_exponent_le hu1 (by linarith)
  calc
    Real.exp (-a * u) ≤ (Nat.factorial k : ℝ) / (a * u) ^ k := h1
    _ = (a⁻¹ ^ k * (Nat.factorial k : ℝ)) * u ^ (-(k : ℝ)) := h2
    _ ≤ (a⁻¹ ^ k * (Nat.factorial k : ℝ)) * u ^ (-p) := by gcongr

set_option maxHeartbeats 400000 in
/-- Short-time row-integral asymptotic `|b(u) - u^(-d/2)| ≤ C₁ u^(-d/2 - 1)` for `u ≥ 1` (Lemma 2.3(2)). -/
lemma rowIntegral_short_time_asymp {d m : ℕ} (M : HomogeneousManifold d m) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ u : ℝ, 1 ≤ u →
      |rowIntegral M.volMeasure M.basePoint u - u ^ (-(d : ℝ) / 2)| ≤
        C₁ * u ^ (-(d : ℝ) / 2 - 1) := by
  have := M.isFiniteMeasure
  let c₁ : ℝ := M.graphExtSep
  let δ₀ : ℝ := M.graphRadius
  let Cg : ℝ := M.graphConst
  let x₀ : Euc m := M.basePoint
  let U : Set (Euc m) := M.graphMap '' Metric.ball (0 : Euc d) δ₀
  let S : Set (Euc m) := M.carrier ∩ Metric.ball x₀ c₁
  have hS_meas : MeasurableSet S := M.isCompact.measurableSet.inter Metric.isOpen_ball.measurableSet
  have hS_sub_U : S ⊆ U := by
    intro y hy
    by_contra hnotU
    have hsep := M.graphExt_sep y ⟨hy.1, hnotU⟩
    have hlt : ‖x₀ - y‖ < c₁ := by
      rw [norm_sub_rev]
      simpa [Metric.mem_ball, dist_eq_norm] using hy.2
    linarith
  have hU_sub_M : U ⊆ M.carrier := by rintro _ ⟨v, hv, rfl⟩; exact M.graphMap_mem v hv
  let χ : Euc m → ℝ := fun y => max 0 (min 1 (2 - 2 * ‖x₀ - y‖ / c₁))
  have hχ_cont : Continuous χ := by dsimp only [χ]; fun_prop
  have hχ_nonneg : ∀ y, 0 ≤ χ y := fun y => le_max_left _ _
  have hχ_le_one : ∀ y, χ y ≤ 1 := fun y => max_le (by norm_num) (min_le_left _ _)
  have hχ_one : ∀ y, ‖x₀ - y‖ ≤ c₁ / 2 → χ y = 1 := by
    intro y hy
    have hc1 : 0 < c₁ := M.graphExtSep_pos
    have hdiv : 2 * ‖x₀ - y‖ / c₁ ≤ 1 := by
      rw [div_le_one hc1]; linarith
    have h2 : 1 ≤ 2 - 2 * ‖x₀ - y‖ / c₁ := by linarith
    dsimp only [χ]
    rw [min_eq_left h2, max_eq_right (by norm_num)]
  have hχ_zero : ∀ y, c₁ ≤ ‖x₀ - y‖ → χ y = 0 := by
    intro y hy
    have hc1 : 0 < c₁ := M.graphExtSep_pos
    have hdiv : 2 ≤ 2 * ‖x₀ - y‖ / c₁ := by
      rw [le_div_iff₀ hc1]; linarith
    have h2 : 2 - 2 * ‖x₀ - y‖ / c₁ ≤ 0 := by linarith
    dsimp only [χ]
    rw [min_eq_right (by linarith), max_eq_left h2]
  -- Choose inner radius r₁ > 0 so ‖v‖ < r₁ implies ‖x₀ - graphMap v‖ ≤ c₁ / 2
  let r₁ : ℝ := min δ₀ (min 1 (c₁ / (2 * Real.sqrt (1 + Cg))))
  have hr1_pos : 0 < r₁ := by
    dsimp only [r₁]
    exact lt_min M.graphRadius_pos (lt_min zero_lt_one
      (div_pos M.graphExtSep_pos (by have := M.graphConst_pos; positivity)))
  have hr1_le_δ0 : r₁ ≤ δ₀ := min_le_left _ _
  have hr1_le_1 : r₁ ≤ 1 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hr1_sq : r₁ ^ 2 * (1 + Cg) ≤ (c₁ / 2) ^ 2 := by
    have hle : r₁ ≤ c₁ / (2 * Real.sqrt (1 + Cg)) := le_trans (min_le_right _ _) (min_le_right _ _)
    have hpos : 0 < 1 + Cg := by linarith [M.graphConst_pos]
    have hsq : r₁ ^ 2 ≤ (c₁ / (2 * Real.sqrt (1 + Cg))) ^ 2 := by nlinarith
    rw [div_pow, mul_pow, Real.sq_sqrt hpos.le] at hsq
    calc r₁ ^ 2 * (1 + Cg)
        ≤ c₁ ^ 2 / (2 ^ 2 * (1 + Cg)) * (1 + Cg) := by gcongr
      _ = (c₁ / 2) ^ 2 := by field_simp [hpos.ne']
  -- Exponential decay constants
  obtain ⟨Cout, hCout_pos, hCout⟩ :=
    exp_neg_le_const_mul_rpow_neg (Real.pi * (c₁ / 2) ^ 2) ((d : ℝ) / 2 + 1)
      (by have := M.graphExtSep_pos; positivity)
  obtain ⟨Cmid, hCmid_pos, hCmid⟩ :=
    exp_neg_le_const_mul_rpow_neg (Real.pi * r₁ ^ 2 / 2) (1 : ℝ) (by positivity)
  obtain ⟨Ctail, hCtail_pos, hCtail⟩ :=
    exp_neg_le_const_mul_rpow_neg (Real.pi * δ₀ ^ 2 / 2) (1 : ℝ)
      (by have := M.graphRadius_pos; positivity)
  let M1 : ℝ := ∫ w : Euc d, ‖w‖ ^ (2 * 1) * Real.exp (-Real.pi * ‖w‖ ^ 2) ∂volume
  let M2 : ℝ := ∫ w : Euc d, ‖w‖ ^ (2 * 2) * Real.exp (-Real.pi * ‖w‖ ^ 2) ∂volume
  have hM1_nonneg : 0 ≤ M1 := integral_nonneg fun w => by positivity
  have hM2_nonneg : 0 ≤ M2 := integral_nonneg fun w => by positivity
  let Jmax : ℝ := 1 + Cg * δ₀ ^ 2
  have hJmax_pos : 0 < Jmax := by have := M.graphConst_pos; positivity
  let Ctot : ℝ := M.vol * Cout + Real.pi * Cg * Jmax * M2 + Cg * M1 +
    (1 + Jmax) * Cmid * (2 : ℝ) ^ ((d : ℝ) / 2) + Ctail * (2 : ℝ) ^ ((d : ℝ) / 2) + 1
  refine ⟨Ctot, by have := M.vol_pos; have := M.graphConst_pos; positivity, fun u hu1 => ?_⟩
  have hu : 0 < u := by linarith
  let f : Euc m → ℝ := fun y => Real.exp (-Real.pi * u * ‖x₀ - y‖ ^ 2)
  have hf_le1 : ∀ y, f y ≤ 1 := fun y => by
    refine Real.exp_le_one_iff.mpr ?_
    have : 0 ≤ Real.pi * u * ‖x₀ - y‖ ^ 2 := by positivity
    linarith
  have hf_int : Integrable f M.volMeasure :=
    Integrable.mono' (integrable_const 1) (by dsimp only [f]; fun_prop)
      (Filter.Eventually.of_forall fun y => by
        rw [Real.norm_of_nonneg (Real.exp_nonneg _)]; exact hf_le1 y)
  have hχf_int : Integrable (fun y => χ y * f y) M.volMeasure :=
    Integrable.mono' (integrable_const 1) (by dsimp only [χ, f]; fun_prop)
      (Filter.Eventually.of_forall fun y => by
        rw [Real.norm_of_nonneg (mul_nonneg (hχ_nonneg y) (Real.exp_nonneg _))]
        nlinarith [hχ_le_one y, hf_le1 y, Real.exp_nonneg (-Real.pi * u * ‖x₀ - y‖ ^ 2)])
  have h1χf_int : Integrable (fun y => (1 - χ y) * f y) M.volMeasure :=
    Integrable.mono' (integrable_const 1) (by dsimp only [χ, f]; fun_prop)
      (Filter.Eventually.of_forall fun y => by
        rw [Real.norm_of_nonneg (mul_nonneg (by linarith [hχ_le_one y]) (Real.exp_nonneg _))]
        nlinarith [hχ_nonneg y, hf_le1 y, Real.exp_nonneg (-Real.pi * u * ‖x₀ - y‖ ^ 2)])
  -- Split b(u) = ∫ χ f + ∫ (1 - χ) f
  have hsplit_b : rowIntegral M.volMeasure x₀ u =
      (∫ y, χ y * f y ∂M.volMeasure) + ∫ y, (1 - χ y) * f y ∂M.volMeasure := by
    unfold rowIntegral
    rw [← integral_add hχf_int h1χf_int]
    congr 1; ext y; dsimp only [f]; ring
  -- Outer bound: 0 ≤ ∫ (1 - χ) f ≤ M.vol * Cout * u^(-d/2 - 1)
  have houter_nonneg : 0 ≤ ∫ y, (1 - χ y) * f y ∂M.volMeasure :=
    integral_nonneg fun y => mul_nonneg (by linarith [hχ_le_one y]) (Real.exp_nonneg _)
  have houter_le : ∫ y, (1 - χ y) * f y ∂M.volMeasure ≤
      M.vol * Cout * u ^ (-(d : ℝ) / 2 - 1) := by
    have hpt : ∀ y, (1 - χ y) * f y ≤ Real.exp (-Real.pi * (c₁ / 2) ^ 2 * u) := by
      intro y
      by_cases hy : ‖x₀ - y‖ ≤ c₁ / 2
      · rw [hχ_one y hy]; simp [Real.exp_nonneg]
      · push Not at hy
        have h1m : 1 - χ y ≤ 1 := by linarith [hχ_nonneg y]
        have hf_exp : f y ≤ Real.exp (-Real.pi * (c₁ / 2) ^ 2 * u) := by
          dsimp only [f]
          apply Real.exp_le_exp.mpr
          have hsq : (c₁ / 2) ^ 2 ≤ ‖x₀ - y‖ ^ 2 := by nlinarith [M.graphExtSep_pos]
          have hpiu : 0 ≤ Real.pi * u := by positivity
          nlinarith
        nlinarith [Real.exp_nonneg (-Real.pi * u * ‖x₀ - y‖ ^ 2)]
    calc
      ∫ y, (1 - χ y) * f y ∂M.volMeasure
          ≤ ∫ _ : Euc m, Real.exp (-Real.pi * (c₁ / 2) ^ 2 * u) ∂M.volMeasure :=
            integral_mono h1χf_int (integrable_const _) hpt
      _ = M.vol * Real.exp (-Real.pi * (c₁ / 2) ^ 2 * u) := by
            have huniv : M.volMeasure Set.univ = M.volMeasure M.carrier := by
              rw [← measure_add_measure_compl M.isCompact.measurableSet, M.vol_compl_zero, add_zero]
            simp [Measure.real, huniv, M.vol_eq, ENNReal.toReal_ofReal M.vol_pos.le]
      _ ≤ M.vol * (Cout * u ^ (-((d : ℝ) / 2 + 1))) := by
            have hdec := hCout u hu1
            have hexp_eq : -Real.pi * (c₁ / 2) ^ 2 * u = -(Real.pi * (c₁ / 2) ^ 2) * u := by ring
            rw [hexp_eq]
            exact mul_le_mul_of_nonneg_left hdec M.vol_pos.le
      _ = M.vol * Cout * u ^ (-(d : ℝ) / 2 - 1) := by
            rw [show -((d : ℝ) / 2 + 1) = -(d : ℝ) / 2 - 1 by ring]; ring
  -- Inner equality: ∫ χ f dμ = ∫_U χ f dμ = ∫_{ball 0 δ₀} χ(G v) f(G v) J(v) dv
  have hinner_eq_S : (∫ y, χ y * f y ∂M.volMeasure) = ∫ y in S, χ y * f y ∂M.volMeasure := by
    rw [← integral_add_compl hS_meas hχf_int]
    have hcompl : ∫ y in Sᶜ, χ y * f y ∂M.volMeasure = 0 := by
      have hae : ∀ᵐ y ∂(M.volMeasure.restrict Sᶜ), χ y * f y = 0 := by
        have hM_ae : ∀ᵐ y ∂M.volMeasure, y ∈ M.carrier := by
          rw [ae_iff]; exact M.vol_compl_zero
        filter_upwards [ae_restrict_of_ae hM_ae, ae_restrict_mem hS_meas.compl] with y hyM hySc
        have hge : c₁ ≤ ‖x₀ - y‖ := by
          by_contra hlt
          push Not at hlt
          apply hySc
          refine ⟨hyM, ?_⟩
          rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev]
          exact hlt
        rw [hχ_zero y hge, zero_mul]
      exact integral_eq_zero_of_ae hae
    rw [hcompl, add_zero]
  have hinner_eq_U : (∫ y in U, χ y * f y ∂M.volMeasure) = ∫ y in S, χ y * f y ∂M.volMeasure := by
    have hrest : (M.volMeasure.restrict U).restrict S = M.volMeasure.restrict S := by
      rw [Measure.restrict_restrict hS_meas, Set.inter_eq_left.mpr hS_sub_U]
    have hχf_intU : Integrable (fun y => χ y * f y) (M.volMeasure.restrict U) := hχf_int.integrableOn
    rw [← integral_add_compl hS_meas hχf_intU, hrest]
    have hcompl : ∫ y in Sᶜ, χ y * f y ∂(M.volMeasure.restrict U) = 0 := by
      have hae : ∀ᵐ y ∂((M.volMeasure.restrict U).restrict Sᶜ), χ y * f y = 0 := by
        have hU_eq : (M.volMeasure.restrict U).restrict Sᶜ = M.volMeasure.restrict (Sᶜ ∩ U) :=
          Measure.restrict_restrict hS_meas.compl
        rw [hU_eq]
        have hM_ae : ∀ᵐ y ∂M.volMeasure, y ∈ M.carrier := by rw [ae_iff]; exact M.vol_compl_zero
        have hSc_ae : ∀ᵐ y ∂(M.volMeasure.restrict (Sᶜ ∩ U)), y ∈ Sᶜ := by
          refine ae_restrict_of_ae_restrict_of_subset Set.inter_subset_left ?_
          exact ae_restrict_mem hS_meas.compl
        filter_upwards [ae_restrict_of_ae hM_ae, hSc_ae] with y hyM hySc
        have hge : c₁ ≤ ‖x₀ - y‖ := by
          by_contra hlt
          push Not at hlt
          apply hySc
          refine ⟨hyM, ?_⟩
          rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev]
          exact hlt
        rw [hχ_zero y hge, zero_mul]
      exact integral_eq_zero_of_ae hae
    rw [hcompl, add_zero]
  let g_u : Euc d → ℝ := fun v => χ (M.graphMap v) * f (M.graphMap v) * M.graphJac v
  have hcov : ∫ y, χ y * f y ∂M.volMeasure = ∫ v in Metric.ball (0 : Euc d) δ₀, g_u v ∂volume := by
    rw [hinner_eq_S, ← hinner_eq_U]
    exact M.graph_change_of_vars (fun y => χ y * f y) (hχ_cont.mul (by dsimp only [f]; fun_prop))
  -- Prove 0 < ∫ y in S, χ y * f y ∂M.volMeasure so g_u is automatically IntegrableOn (ball 0 δ₀)!
  have hinner_pos : 0 < ∫ v in Metric.ball (0 : Euc d) δ₀, g_u v ∂volume := by
    rw [← hcov, hinner_eq_S]
    let ra : ℝ := min (c₁ / 2) M.ahlforsRadius
    have hra_pos : 0 < ra := lt_min (half_pos M.graphExtSep_pos) M.ahlforsRadius_pos
    let Sa : Set (Euc m) := M.carrier ∩ Metric.ball x₀ ra
    have hSa_meas : MeasurableSet Sa := M.isCompact.measurableSet.inter Metric.isOpen_ball.measurableSet
    have hSa_sub : Sa ⊆ S := by
      intro y hy
      refine ⟨hy.1, ?_⟩
      have hlt : dist y x₀ < ra := Metric.mem_ball.mp hy.2
      exact Metric.mem_ball.mpr (lt_of_lt_of_le hlt
        (le_trans (min_le_left _ _) (by linarith [M.graphExtSep_pos])))
    have hlow : ∀ y ∈ Sa, Real.exp (-Real.pi * u * ra ^ 2) ≤ χ y * f y := by
      intro y hy
      have hdist : ‖x₀ - y‖ < ra := by
        rw [norm_sub_rev]
        simpa [Metric.mem_ball, dist_eq_norm] using hy.2
      have hle_half : ‖x₀ - y‖ ≤ c₁ / 2 := le_trans hdist.le (min_le_left _ _)
      rw [hχ_one y hle_half, one_mul]
      dsimp only [f]
      apply Real.exp_le_exp.mpr
      have hsq : ‖x₀ - y‖ ^ 2 ≤ ra ^ 2 := by nlinarith [norm_nonneg (x₀ - y)]
      have hpiu : 0 ≤ Real.pi * u := by positivity
      nlinarith
    have hSa_vol : M.ahlforsLowerConst * ra ^ d ≤ M.volMeasure.real Sa :=
      M.ahlfors_lower x₀ M.basePoint_mem ra hra_pos (min_le_right _ _)
    have hint_Sa : M.volMeasure.real Sa * Real.exp (-Real.pi * u * ra ^ 2) ≤
        ∫ y in Sa, χ y * f y ∂M.volMeasure := by
      calc M.volMeasure.real Sa * Real.exp (-Real.pi * u * ra ^ 2)
          = ∫ _ in Sa, Real.exp (-Real.pi * u * ra ^ 2) ∂M.volMeasure := by simp
        _ ≤ ∫ y in Sa, χ y * f y ∂M.volMeasure :=
            setIntegral_mono_on integrableOn_const hχf_int.integrableOn hSa_meas hlow
    have hSa_le_S : ∫ y in Sa, χ y * f y ∂M.volMeasure ≤ ∫ y in S, χ y * f y ∂M.volMeasure :=
      setIntegral_mono_set hχf_int.integrableOn
        (Filter.Eventually.of_forall fun y => mul_nonneg (hχ_nonneg y) (Real.exp_nonneg _))
        (Filter.Eventually.of_forall hSa_sub)
    have hpos_prod : 0 < M.volMeasure.real Sa * Real.exp (-Real.pi * u * ra ^ 2) :=
      mul_pos (lt_of_lt_of_le (mul_pos M.ahlforsLowerConst_pos (pow_pos hra_pos d)) hSa_vol)
        (Real.exp_pos _)
    linarith
  have hgu_int : IntegrableOn g_u (Metric.ball (0 : Euc d) δ₀) volume := by
    by_contra hnot
    have h0 : ∫ v in Metric.ball (0 : Euc d) δ₀, g_u v ∂volume = 0 := integral_undef hnot
    linarith
  -- Compare ∫_{ball 0 δ₀} g_u with ∫_{ℝ^d} exp(-π u ‖v‖^2) = u^(-d/2)
  let h0 : Euc d → ℝ := fun v => Real.exp (-Real.pi * u * ‖v‖ ^ 2)
  have hh0_int : Integrable h0 volume := integrable_gaussian_euc hu
  have hh0_eval : ∫ v : Euc d, h0 v ∂volume = u ^ (-(d : ℝ) / 2) := integral_gaussian_euc hu
  -- Pointwise bound on |g_u v - h0 v| on ball 0 δ₀
  let dom : Euc d → ℝ := fun v =>
    Real.pi * Cg * Jmax * u * (‖v‖ ^ (2 * 2) * Real.exp (-Real.pi * u * ‖v‖ ^ 2)) +
    Cg * (‖v‖ ^ (2 * 1) * Real.exp (-Real.pi * u * ‖v‖ ^ 2)) +
    (1 + Jmax) * Real.exp (-Real.pi * r₁ ^ 2 / 2 * u) *
      Real.exp (-Real.pi * (u / 2) * ‖v‖ ^ 2)
  have hdom_int : Integrable dom volume := by
    have h2 := (integral_norm_pow_mul_gaussian (d := d) 2 hu).1
    have h1 := (integral_norm_pow_mul_gaussian (d := d) 1 hu).1
    have h3 := integrable_gaussian_euc (d := d) (u := u / 2) (by positivity)
    exact ((h2.const_mul _).add (h1.const_mul _)).add (h3.const_mul _)
  have hdiff_le : ∀ v ∈ Metric.ball (0 : Euc d) δ₀, |g_u v - h0 v| ≤ dom v := by
    intro v hv
    have hv_norm : ‖v‖ < δ₀ := by simpa [Metric.mem_ball] using hv
    have hJ_nn : 0 ≤ M.graphJac v := M.graphJac_nonneg v hv
    have hJ_bd : |M.graphJac v - 1| ≤ Cg * ‖v‖ ^ 2 := M.graphJac_bound v hv
    have hJ_le : M.graphJac v ≤ Jmax := by
      have h1 : M.graphJac v - 1 ≤ Cg * ‖v‖ ^ 2 := le_trans (le_abs_self _) hJ_bd
      have h2 : ‖v‖ ^ 2 ≤ δ₀ ^ 2 := by nlinarith [norm_nonneg v]
      dsimp only [Jmax]; nlinarith [M.graphConst_pos]
    have hsq_eq : ‖x₀ - M.graphMap v‖ ^ 2 = ‖v‖ ^ 2 + M.graphHeightSq v := M.graphMap_dist_sq v hv
    have hh_nn : 0 ≤ M.graphHeightSq v := M.graphHeightSq_nonneg v hv
    have hh_bd : M.graphHeightSq v ≤ Cg * ‖v‖ ^ 4 := M.graphHeightSq_bound v hv
    have hfG_eq : f (M.graphMap v) = h0 v * Real.exp (-Real.pi * u * M.graphHeightSq v) := by
      dsimp only [f, h0]
      rw [hsq_eq, ← Real.exp_add]; congr 1; ring
    have hexp_h_le1 : Real.exp (-Real.pi * u * M.graphHeightSq v) ≤ 1 := by
      refine Real.exp_le_one_iff.mpr ?_
      have : 0 ≤ Real.pi * u * M.graphHeightSq v := by positivity
      linarith
    by_cases hvr : ‖v‖ < r₁
    · -- Inside ball 0 r₁: χ(G v) = 1
      have hdist_le : ‖x₀ - M.graphMap v‖ ≤ c₁ / 2 := by
        have hnorm_sq : ‖x₀ - M.graphMap v‖ ^ 2 ≤ (c₁ / 2) ^ 2 := by
          have hv2 : ‖v‖ ^ 2 ≤ r₁ ^ 2 := sq_le_sq' (by linarith [norm_nonneg v]) hvr.le
          have hv1 : ‖v‖ ≤ 1 := le_trans hvr.le hr1_le_1
          have hv2_le1 : ‖v‖ ^ 2 ≤ 1 := by
            have := mul_le_mul hv1 hv1 (norm_nonneg v) zero_le_one
            simpa [sq] using this
          have hv4 : ‖v‖ ^ 4 ≤ r₁ ^ 2 := by
            have h4eq : ‖v‖ ^ 4 = ‖v‖ ^ 2 * ‖v‖ ^ 2 := by ring
            rw [h4eq]
            exact le_trans (mul_le_of_le_one_right (sq_nonneg _) hv2_le1) hv2
          have hC4 : Cg * ‖v‖ ^ 4 ≤ Cg * r₁ ^ 2 := mul_le_mul_of_nonneg_left hv4 M.graphConst_pos.le
          calc ‖x₀ - M.graphMap v‖ ^ 2 = ‖v‖ ^ 2 + M.graphHeightSq v := hsq_eq
            _ ≤ r₁ ^ 2 + Cg * ‖v‖ ^ 4 := add_le_add hv2 hh_bd
            _ ≤ r₁ ^ 2 + Cg * r₁ ^ 2 := add_le_add le_rfl hC4
            _ = r₁ ^ 2 * (1 + Cg) := by ring
            _ ≤ (c₁ / 2) ^ 2 := hr1_sq
        have hsqrt := Real.sqrt_le_sqrt hnorm_sq
        rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by linarith [M.graphExtSep_pos])] at hsqrt
      have hχ1 : χ (M.graphMap v) = 1 := hχ_one _ hdist_le
      have hsub_eq : g_u v - h0 v =
          h0 v * ((Real.exp (-Real.pi * u * M.graphHeightSq v) - 1) * M.graphJac v +
            (M.graphJac v - 1)) := by
        dsimp only [g_u]
        rw [hχ1, one_mul, hfG_eq]; ring
      rw [hsub_eq, abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
      have h1me : |Real.exp (-Real.pi * u * M.graphHeightSq v) - 1| ≤
          Real.pi * u * Cg * ‖v‖ ^ 4 := by
        rw [abs_of_nonpos (sub_nonpos.mpr hexp_h_le1)]
        have hlin : 1 - Real.pi * u * M.graphHeightSq v ≤
            Real.exp (-Real.pi * u * M.graphHeightSq v) := by
          have hadd := Real.add_one_le_exp (-Real.pi * u * M.graphHeightSq v)
          linarith
        have hmul : Real.pi * u * M.graphHeightSq v ≤ Real.pi * u * (Cg * ‖v‖ ^ 4) :=
          mul_le_mul_of_nonneg_left hh_bd (by positivity)
        linarith
      have hmid : |(Real.exp (-Real.pi * u * M.graphHeightSq v) - 1) * M.graphJac v +
            (M.graphJac v - 1)| ≤
          Real.pi * Cg * Jmax * u * ‖v‖ ^ (2 * 2) + Cg * ‖v‖ ^ (2 * 1) := by
        have hmul_j : |Real.exp (-Real.pi * u * M.graphHeightSq v) - 1| * M.graphJac v ≤
            (Real.pi * u * Cg * ‖v‖ ^ 4) * Jmax :=
          mul_le_mul h1me hJ_le hJ_nn (by have := M.graphConst_pos; positivity)
        calc _ ≤ |(Real.exp (-Real.pi * u * M.graphHeightSq v) - 1) * M.graphJac v| +
                |M.graphJac v - 1| := abs_add_le _ _
          _ = |Real.exp (-Real.pi * u * M.graphHeightSq v) - 1| * M.graphJac v +
                |M.graphJac v - 1| := by rw [abs_mul, abs_of_nonneg hJ_nn]
          _ ≤ (Real.pi * u * Cg * ‖v‖ ^ 4) * Jmax + Cg * ‖v‖ ^ 2 := add_le_add hmul_j hJ_bd
          _ = Real.pi * Cg * Jmax * u * ‖v‖ ^ (2 * 2) + Cg * ‖v‖ ^ (2 * 1) := by ring
      have hmul_h0 : h0 v * |(Real.exp (-Real.pi * u * M.graphHeightSq v) - 1) * M.graphJac v +
            (M.graphJac v - 1)| ≤
          Real.pi * Cg * Jmax * u * (‖v‖ ^ (2 * 2) * h0 v) + Cg * (‖v‖ ^ (2 * 1) * h0 v) := by
        have hle := mul_le_mul_of_nonneg_left hmid (Real.exp_nonneg (-Real.pi * u * ‖v‖ ^ 2))
        linarith
      have h3_nn : 0 ≤ (1 + Jmax) * Real.exp (-Real.pi * r₁ ^ 2 / 2 * u) *
          Real.exp (-Real.pi * (u / 2) * ‖v‖ ^ 2) := by positivity
      dsimp only [dom, h0] at hmul_h0 ⊢
      exact le_trans hmul_h0 (le_add_of_nonneg_right h3_nn)
    · -- Outside ball 0 r₁: ‖v‖ ≥ r₁
      push Not at hvr
      have hgu_nn : 0 ≤ g_u v := mul_nonneg (mul_nonneg (hχ_nonneg _) (Real.exp_nonneg _)) hJ_nn
      have hgu_le : g_u v ≤ Jmax * h0 v := by
        dsimp only [g_u]
        rw [hfG_eq]
        have h0_nn : 0 ≤ h0 v := Real.exp_nonneg _
        have h2 : h0 v * Real.exp (-Real.pi * u * M.graphHeightSq v) ≤ h0 v :=
          mul_le_of_le_one_right h0_nn hexp_h_le1
        have h1 : χ (M.graphMap v) * (h0 v * Real.exp (-Real.pi * u * M.graphHeightSq v)) ≤ h0 v :=
          le_trans (mul_le_of_le_one_left (mul_nonneg h0_nn (Real.exp_nonneg _)) (hχ_le_one _)) h2
        calc _ ≤ h0 v * M.graphJac v := mul_le_mul_of_nonneg_right h1 hJ_nn
          _ ≤ h0 v * Jmax := mul_le_mul_of_nonneg_left hJ_le h0_nn
          _ = Jmax * h0 v := mul_comm _ _
      have habs_le : |g_u v - h0 v| ≤ (1 + Jmax) * h0 v := by
        have h0_nn : 0 ≤ h0 v := Real.exp_nonneg _
        rw [abs_le]
        constructor
        · linarith [mul_nonneg hJmax_pos.le h0_nn]
        · linarith
      have h0_split : h0 v ≤ Real.exp (-Real.pi * r₁ ^ 2 / 2 * u) *
          Real.exp (-Real.pi * (u / 2) * ‖v‖ ^ 2) := by
        dsimp only [h0]
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have hsq : r₁ ^ 2 ≤ ‖v‖ ^ 2 := sq_le_sq' (by linarith [norm_nonneg v]) hvr
        have hpiu : 0 ≤ Real.pi * u := by positivity
        have hmul := mul_le_mul_of_nonneg_left hsq hpiu
        linarith
      have h12_nn : 0 ≤ Real.pi * Cg * Jmax * u * (‖v‖ ^ (2 * 2) * Real.exp (-Real.pi * u * ‖v‖ ^ 2)) +
          Cg * (‖v‖ ^ (2 * 1) * Real.exp (-Real.pi * u * ‖v‖ ^ 2)) := by
        have := M.graphConst_pos; positivity
      have h3_le : (1 + Jmax) * h0 v ≤ (1 + Jmax) * Real.exp (-Real.pi * r₁ ^ 2 / 2 * u) *
          Real.exp (-Real.pi * (u / 2) * ‖v‖ ^ 2) := by
        have := mul_le_mul_of_nonneg_left h0_split (by linarith : (0 : ℝ) ≤ 1 + Jmax)
        linarith
      dsimp only [dom]
      exact le_trans habs_le (le_trans h3_le (le_add_of_nonneg_left h12_nn))
  -- Integrate the dominating bound over all of Euc d
  have hdom_eval : ∫ v : Euc d, dom v ∂volume ≤
      (Real.pi * Cg * Jmax * M2 + Cg * M1 + (1 + Jmax) * Cmid * (2 : ℝ) ^ ((d : ℝ) / 2)) *
        u ^ (-(d : ℝ) / 2 - 1) := by
    have h2 := integral_norm_pow_mul_gaussian (d := d) 2 hu
    have h1 := integral_norm_pow_mul_gaussian (d := d) 1 hu
    have h3_int := integrable_gaussian_euc (d := d) (u := u / 2) (by positivity)
    have h3_eq := integral_gaussian_euc (d := d) (u := u / 2) (by positivity)
    let d1 : Euc d → ℝ := fun v =>
      Real.pi * Cg * Jmax * u * (‖v‖ ^ (2 * 2) * Real.exp (-Real.pi * u * ‖v‖ ^ 2))
    let d2 : Euc d → ℝ := fun v =>
      Cg * (‖v‖ ^ (2 * 1) * Real.exp (-Real.pi * u * ‖v‖ ^ 2))
    let d3 : Euc d → ℝ := fun v =>
      (1 + Jmax) * Real.exp (-Real.pi * r₁ ^ 2 / 2 * u) * Real.exp (-Real.pi * (u / 2) * ‖v‖ ^ 2)
    have hd1 : Integrable d1 volume := h2.1.const_mul _
    have hd2 : Integrable d2 volume := h1.1.const_mul _
    have hd3 : Integrable d3 volume := h3_int.const_mul _
    have hdom_split : ∫ v : Euc d, dom v ∂volume =
        (∫ v : Euc d, d1 v ∂volume) + (∫ v : Euc d, d2 v ∂volume) + (∫ v : Euc d, d3 v ∂volume) := by
      calc ∫ v : Euc d, dom v ∂volume
          = ∫ v : Euc d, ((d1 v + d2 v) + d3 v) ∂volume := rfl
        _ = (∫ v : Euc d, (d1 v + d2 v) ∂volume) + (∫ v : Euc d, d3 v ∂volume) :=
            integral_add (f := fun v => d1 v + d2 v) (g := d3) (hd1.add hd2) hd3
        _ = (∫ v : Euc d, d1 v ∂volume) + (∫ v : Euc d, d2 v ∂volume) + (∫ v : Euc d, d3 v ∂volume) := by
            rw [integral_add (f := d1) (g := d2) hd1 hd2]
    rw [hdom_split]
    dsimp only [d1, d2, d3]
    rw [integral_const_mul, integral_const_mul, integral_const_mul, h2.2, h1.2, h3_eq]
    have hu_pow2 : u * u ^ (-(d : ℝ) / 2 - (2 : ℕ)) = u ^ (-(d : ℝ) / 2 - 1) := by
      calc u * u ^ (-(d : ℝ) / 2 - (2 : ℕ))
          = u ^ (1 : ℝ) * u ^ (-(d : ℝ) / 2 - (2 : ℕ)) := by rw [Real.rpow_one]
        _ = u ^ ((1 : ℝ) + (-(d : ℝ) / 2 - (2 : ℕ))) := (Real.rpow_add hu _ _).symm
        _ = u ^ (-(d : ℝ) / 2 - 1) := by congr 1; push_cast; ring
    have hu_half : (u / 2) ^ (-(d : ℝ) / 2) = (2 : ℝ) ^ ((d : ℝ) / 2) * u ^ (-(d : ℝ) / 2) := by
      rw [div_eq_mul_inv, Real.mul_rpow hu.le (by positivity), Real.inv_rpow (by positivity),
        ← Real.rpow_neg (by positivity), show -(-(d : ℝ) / 2) = (d : ℝ) / 2 by ring, mul_comm]
    have hmid_bd : Real.exp (-Real.pi * r₁ ^ 2 / 2 * u) * (u / 2) ^ (-(d : ℝ) / 2) ≤
        Cmid * (2 : ℝ) ^ ((d : ℝ) / 2) * u ^ (-(d : ℝ) / 2 - 1) := by
      rw [hu_half]
      have hdec := hCmid u hu1
      have hexp_eq : -Real.pi * r₁ ^ 2 / 2 * u = -(Real.pi * r₁ ^ 2 / 2) * u := by ring
      rw [hexp_eq]
      have hrp : u ^ (-1 : ℝ) * u ^ (-(d : ℝ) / 2) = u ^ (-(d : ℝ) / 2 - 1) := by
        rw [← Real.rpow_add hu]; congr 1; ring
      calc Real.exp (-(Real.pi * r₁ ^ 2 / 2) * u) * ((2 : ℝ) ^ ((d : ℝ) / 2) * u ^ (-(d : ℝ) / 2))
          ≤ (Cmid * u ^ (-1 : ℝ)) * ((2 : ℝ) ^ ((d : ℝ) / 2) * u ^ (-(d : ℝ) / 2)) := by gcongr
        _ = Cmid * (2 : ℝ) ^ ((d : ℝ) / 2) * (u ^ (-1 : ℝ) * u ^ (-(d : ℝ) / 2)) := by ring
        _ = Cmid * (2 : ℝ) ^ ((d : ℝ) / 2) * u ^ (-(d : ℝ) / 2 - 1) := by rw [hrp]
    have hterm1 : Real.pi * Cg * Jmax * u * (M2 * u ^ (-(d : ℝ) / 2 - (2 : ℕ))) =
        Real.pi * Cg * Jmax * M2 * u ^ (-(d : ℝ) / 2 - 1) := by
      calc Real.pi * Cg * Jmax * u * (M2 * u ^ (-(d : ℝ) / 2 - (2 : ℕ)))
          = Real.pi * Cg * Jmax * M2 * (u * u ^ (-(d : ℝ) / 2 - (2 : ℕ))) := by ring
        _ = Real.pi * Cg * Jmax * M2 * u ^ (-(d : ℝ) / 2 - 1) := by rw [hu_pow2]
    have hterm2 : Cg * (M1 * u ^ (-(d : ℝ) / 2 - (1 : ℕ))) =
        Cg * M1 * u ^ (-(d : ℝ) / 2 - 1) := by push_cast; ring
    rw [hterm1, hterm2]
    have hterm3 : (1 + Jmax) * Real.exp (-Real.pi * r₁ ^ 2 / 2 * u) * (u / 2) ^ (-(d : ℝ) / 2) ≤
        (1 + Jmax) * Cmid * (2 : ℝ) ^ ((d : ℝ) / 2) * u ^ (-(d : ℝ) / 2 - 1) := by
      calc (1 + Jmax) * Real.exp (-Real.pi * r₁ ^ 2 / 2 * u) * (u / 2) ^ (-(d : ℝ) / 2)
          = (1 + Jmax) * (Real.exp (-Real.pi * r₁ ^ 2 / 2 * u) * (u / 2) ^ (-(d : ℝ) / 2)) := by ring
        _ ≤ (1 + Jmax) * (Cmid * (2 : ℝ) ^ ((d : ℝ) / 2) * u ^ (-(d : ℝ) / 2 - 1)) := by gcongr
        _ = (1 + Jmax) * Cmid * (2 : ℝ) ^ ((d : ℝ) / 2) * u ^ (-(d : ℝ) / 2 - 1) := by ring
    linarith
  -- Tail bound on (ball 0 δ₀)ᶜ
  have htail_bd : ∫ v in (Metric.ball (0 : Euc d) δ₀)ᶜ, h0 v ∂volume ≤
      Ctail * (2 : ℝ) ^ ((d : ℝ) / 2) * u ^ (-(d : ℝ) / 2 - 1) := by
    have h3_int := integrable_gaussian_euc (d := d) (u := u / 2) (by positivity)
    have h3_eq := integral_gaussian_euc (d := d) (u := u / 2) (by positivity)
    have hpt : ∀ v ∈ (Metric.ball (0 : Euc d) δ₀)ᶜ,
        h0 v ≤ Real.exp (-Real.pi * δ₀ ^ 2 / 2 * u) * Real.exp (-Real.pi * (u / 2) * ‖v‖ ^ 2) := by
      intro v hv
      have hge : δ₀ ≤ ‖v‖ := by simpa [Metric.mem_ball] using hv
      dsimp only [h0]
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hsq : δ₀ ^ 2 ≤ ‖v‖ ^ 2 := sq_le_sq' (by linarith [norm_nonneg v]) hge
      have hpiu : 0 ≤ Real.pi * u := by positivity
      have hmul := mul_le_mul_of_nonneg_left hsq hpiu
      linarith
    have h1 : ∫ v in (Metric.ball (0 : Euc d) δ₀)ᶜ, h0 v ∂volume ≤
        ∫ v in (Metric.ball (0 : Euc d) δ₀)ᶜ,
          Real.exp (-Real.pi * δ₀ ^ 2 / 2 * u) * Real.exp (-Real.pi * (u / 2) * ‖v‖ ^ 2) ∂volume :=
      setIntegral_mono_on hh0_int.integrableOn (h3_int.const_mul _).integrableOn
        Metric.isOpen_ball.measurableSet.compl hpt
    have h2 : ∫ v in (Metric.ball (0 : Euc d) δ₀)ᶜ,
          Real.exp (-Real.pi * δ₀ ^ 2 / 2 * u) * Real.exp (-Real.pi * (u / 2) * ‖v‖ ^ 2) ∂volume ≤
        Real.exp (-Real.pi * δ₀ ^ 2 / 2 * u) * (u / 2) ^ (-(d : ℝ) / 2) := by
      calc _ ≤ ∫ v : Euc d,
            Real.exp (-Real.pi * δ₀ ^ 2 / 2 * u) * Real.exp (-Real.pi * (u / 2) * ‖v‖ ^ 2) ∂volume :=
          setIntegral_le_integral (h3_int.const_mul _) (Filter.Eventually.of_forall fun _ => by positivity)
        _ = Real.exp (-Real.pi * δ₀ ^ 2 / 2 * u) * (u / 2) ^ (-(d : ℝ) / 2) := by
          rw [integral_const_mul, h3_eq]
    have hu_half : (u / 2) ^ (-(d : ℝ) / 2) = (2 : ℝ) ^ ((d : ℝ) / 2) * u ^ (-(d : ℝ) / 2) := by
      rw [div_eq_mul_inv, Real.mul_rpow hu.le (by positivity), Real.inv_rpow (by positivity),
        ← Real.rpow_neg (by positivity), show -(-(d : ℝ) / 2) = (d : ℝ) / 2 by ring, mul_comm]
    have hdec := hCtail u hu1
    have hexp_eq : -Real.pi * δ₀ ^ 2 / 2 * u = -(Real.pi * δ₀ ^ 2 / 2) * u := by ring
    have hrp : u ^ (-1 : ℝ) * u ^ (-(d : ℝ) / 2) = u ^ (-(d : ℝ) / 2 - 1) := by
      rw [← Real.rpow_add hu]; congr 1; ring
    calc ∫ v in (Metric.ball (0 : Euc d) δ₀)ᶜ, h0 v ∂volume
        ≤ Real.exp (-(Real.pi * δ₀ ^ 2 / 2) * u) * ((2 : ℝ) ^ ((d : ℝ) / 2) * u ^ (-(d : ℝ) / 2)) := by
          rw [← hexp_eq, ← hu_half]; exact le_trans h1 h2
      _ ≤ (Ctail * u ^ (-1 : ℝ)) * ((2 : ℝ) ^ ((d : ℝ) / 2) * u ^ (-(d : ℝ) / 2)) := by gcongr
      _ = Ctail * (2 : ℝ) ^ ((d : ℝ) / 2) * (u ^ (-1 : ℝ) * u ^ (-(d : ℝ) / 2)) := by ring
      _ = Ctail * (2 : ℝ) ^ ((d : ℝ) / 2) * u ^ (-(d : ℝ) / 2 - 1) := by rw [hrp]
  -- Combine inner difference, tail, and outer error!
  have hinner_diff :
      |(∫ v in Metric.ball (0 : Euc d) δ₀, g_u v ∂volume) -
        (∫ v in Metric.ball (0 : Euc d) δ₀, h0 v ∂volume)| ≤
      ∫ v : Euc d, dom v ∂volume := by
    rw [← integral_sub hgu_int hh0_int.integrableOn]
    calc |∫ v in Metric.ball (0 : Euc d) δ₀, (g_u v - h0 v) ∂volume|
        ≤ ∫ v in Metric.ball (0 : Euc d) δ₀, |g_u v - h0 v| ∂volume :=
          abs_integral_le_integral_abs
      _ ≤ ∫ v in Metric.ball (0 : Euc d) δ₀, dom v ∂volume :=
          setIntegral_mono_on (hgu_int.sub hh0_int.integrableOn).norm hdom_int.integrableOn
            Metric.isOpen_ball.measurableSet hdiff_le
      _ ≤ ∫ v : Euc d, dom v ∂volume :=
          setIntegral_le_integral hdom_int (Filter.Eventually.of_forall fun v => by
            dsimp only [dom]
            have h1 : 0 ≤ Real.pi * Cg * Jmax * u * (‖v‖ ^ (2 * 2) * Real.exp (-Real.pi * u * ‖v‖ ^ 2)) :=
              mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg Real.pi_pos.le M.graphConst_pos.le)
                hJmax_pos.le) hu.le) (mul_nonneg (pow_nonneg (norm_nonneg v) _) (Real.exp_nonneg _))
            have h2 : 0 ≤ Cg * (‖v‖ ^ (2 * 1) * Real.exp (-Real.pi * u * ‖v‖ ^ 2)) :=
              mul_nonneg M.graphConst_pos.le (mul_nonneg (pow_nonneg (norm_nonneg v) _) (Real.exp_nonneg _))
            have h3 : 0 ≤ (1 + Jmax) * Real.exp (-Real.pi * r₁ ^ 2 / 2 * u) *
                Real.exp (-Real.pi * (u / 2) * ‖v‖ ^ 2) :=
              mul_nonneg (mul_nonneg (by linarith) (Real.exp_nonneg _)) (Real.exp_nonneg _)
            exact add_nonneg (add_nonneg h1 h2) h3)
  have hh0_split : u ^ (-(d : ℝ) / 2) =
      (∫ v in Metric.ball (0 : Euc d) δ₀, h0 v ∂volume) +
      (∫ v in (Metric.ball (0 : Euc d) δ₀)ᶜ, h0 v ∂volume) := by
    rw [← hh0_eval, integral_add_compl Metric.isOpen_ball.measurableSet hh0_int]
  have htail_nn : 0 ≤ ∫ v in (Metric.ball (0 : Euc d) δ₀)ᶜ, h0 v ∂volume :=
    setIntegral_nonneg Metric.isOpen_ball.measurableSet.compl fun _ _ => Real.exp_nonneg _
  rw [hsplit_b, hcov, hh0_split]
  have hrew :
      ((∫ v in Metric.ball (0 : Euc d) δ₀, g_u v ∂volume) +
        (∫ y, (1 - χ y) * f y ∂M.volMeasure)) -
      ((∫ v in Metric.ball (0 : Euc d) δ₀, h0 v ∂volume) +
        (∫ v in (Metric.ball (0 : Euc d) δ₀)ᶜ, h0 v ∂volume)) =
      ((∫ v in Metric.ball (0 : Euc d) δ₀, g_u v ∂volume) -
        (∫ v in Metric.ball (0 : Euc d) δ₀, h0 v ∂volume)) +
      (∫ y, (1 - χ y) * f y ∂M.volMeasure) -
      (∫ v in (Metric.ball (0 : Euc d) δ₀)ᶜ, h0 v ∂volume) := by ring
  rw [hrew]
  calc |((∫ v in Metric.ball (0 : Euc d) δ₀, g_u v ∂volume) -
          (∫ v in Metric.ball (0 : Euc d) δ₀, h0 v ∂volume)) +
        (∫ y, (1 - χ y) * f y ∂M.volMeasure) -
        (∫ v in (Metric.ball (0 : Euc d) δ₀)ᶜ, h0 v ∂volume)|
      ≤ |(∫ v in Metric.ball (0 : Euc d) δ₀, g_u v ∂volume) -
          (∫ v in Metric.ball (0 : Euc d) δ₀, h0 v ∂volume)| +
        |∫ y, (1 - χ y) * f y ∂M.volMeasure| +
        |∫ v in (Metric.ball (0 : Euc d) δ₀)ᶜ, h0 v ∂volume| := by
          have h1 := abs_sub
            (((∫ v in Metric.ball (0 : Euc d) δ₀, g_u v ∂volume) -
              (∫ v in Metric.ball (0 : Euc d) δ₀, h0 v ∂volume)) +
              (∫ y, (1 - χ y) * f y ∂M.volMeasure))
            (∫ v in (Metric.ball (0 : Euc d) δ₀)ᶜ, h0 v ∂volume)
          have h2 := abs_add_le
            ((∫ v in Metric.ball (0 : Euc d) δ₀, g_u v ∂volume) -
              (∫ v in Metric.ball (0 : Euc d) δ₀, h0 v ∂volume))
            (∫ y, (1 - χ y) * f y ∂M.volMeasure)
          linarith
    _ = |(∫ v in Metric.ball (0 : Euc d) δ₀, g_u v ∂volume) -
          (∫ v in Metric.ball (0 : Euc d) δ₀, h0 v ∂volume)| +
        (∫ y, (1 - χ y) * f y ∂M.volMeasure) +
        (∫ v in (Metric.ball (0 : Euc d) δ₀)ᶜ, h0 v ∂volume) := by
          rw [abs_of_nonneg houter_nonneg, abs_of_nonneg htail_nn]
    _ ≤ (Real.pi * Cg * Jmax * M2 + Cg * M1 + (1 + Jmax) * Cmid * (2 : ℝ) ^ ((d : ℝ) / 2)) *
          u ^ (-(d : ℝ) / 2 - 1) +
        M.vol * Cout * u ^ (-(d : ℝ) / 2 - 1) +
        Ctail * (2 : ℝ) ^ ((d : ℝ) / 2) * u ^ (-(d : ℝ) / 2 - 1) := by
          linarith [le_trans hinner_diff hdom_eval, houter_le, htail_bd]
    _ ≤ Ctot * u ^ (-(d : ℝ) / 2 - 1) := by
          have hup : 0 < u ^ (-(d : ℝ) / 2 - 1) := Real.rpow_pos_of_pos hu _
          dsimp only [Ctot]
          nlinarith

/-! ### Part 3: Bochner nonnegativity (`D_N(t) ≥ 0`) and `H_N(t) ≥ 1` (eq. 3.2) -/

/-- Helper: Gaussian integral representation `t^(m/2) * exp(-π t ‖y - z‖^2) =
∫ ξ : Euc m, exp(-π/t * ‖ξ‖^2) * exp(-2πi ⟨ξ, y - z⟩)`. -/
lemma gaussian_fourier_repr {m : ℕ} {t : ℝ} (ht : 0 < t) (y z : Euc m) :
    ((t ^ ((m : ℝ) / 2) * Real.exp (-Real.pi * t * ‖y - z‖ ^ 2) : ℝ) : ℂ) =
      ∫ ξ : Euc m,
        Complex.exp (-(Real.pi / t : ℂ) * (‖ξ‖ : ℂ) ^ 2) *
          Complex.exp (-2 * Real.pi * Complex.I * (@inner ℝ _ _ ξ (y - z) : ℂ)) ∂volume := by
  have hb : 0 < ((Real.pi / t : ℝ) : ℂ).re := by simpa using div_pos Real.pi_pos ht
  have h := fourier_gaussian_innerProductSpace (V := Euc m) hb (y - z)
  have hfin : Module.finrank ℝ (Euc m) = m := by simp [Euc]
  rw [hfin] at h
  rw [Real.fourier_eq] at h
  have hlhs :
      (∫ ξ : Euc m,
          Real.fourierChar (-@inner ℝ _ _ ξ (y - z)) •
            Complex.exp (-((Real.pi / t : ℝ) : ℂ) * (‖ξ‖ : ℂ) ^ 2) ∂volume) =
        ∫ ξ : Euc m,
          Complex.exp (-(Real.pi / t : ℂ) * (‖ξ‖ : ℂ) ^ 2) *
            Complex.exp (-2 * Real.pi * Complex.I * (@inner ℝ _ _ ξ (y - z) : ℂ)) ∂volume := by
    congr 1; ext ξ
    simp only [Real.fourierChar_apply, Circle.smul_def, smul_eq_mul, Complex.ofReal_div, mul_comm]
    congr 1
    push_cast; congr 1; ring
  have hrhs :
      ((Real.pi : ℂ) / ((Real.pi / t : ℝ) : ℂ)) ^ ((m : ℂ) / 2) *
          Complex.exp (-(Real.pi : ℂ) ^ 2 * (‖y - z‖ : ℂ) ^ 2 / ((Real.pi / t : ℝ) : ℂ)) =
        ((t ^ ((m : ℝ) / 2) * Real.exp (-Real.pi * t * ‖y - z‖ ^ 2) : ℝ) : ℂ) := by
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
    have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
    have h1 : (Real.pi : ℂ) / ((Real.pi / t : ℝ) : ℂ) = (t : ℂ) := by
      push_cast; field_simp [hpi, htC]
    have h2 : -(Real.pi : ℂ) ^ 2 * (‖y - z‖ : ℂ) ^ 2 / ((Real.pi / t : ℝ) : ℂ) =
        ((-Real.pi * t * ‖y - z‖ ^ 2 : ℝ) : ℂ) := by
      push_cast; field_simp [hpi, htC]
    have hcpow : (t : ℂ) ^ ((m : ℂ) / 2) = ((t ^ ((m : ℝ) / 2) : ℝ) : ℂ) := by
      rw [Complex.ofReal_cpow ht.le]; push_cast; rfl
    rw [h1, h2, ← Complex.ofReal_exp, hcpow, ← Complex.ofReal_mul]
  rw [← hlhs, h, hrhs]

/-- Bochner Gaussian positivity (`D_N(t) ≥ 0`) and diagonal lower bound (`H_N(t) ≥ 1`, eq. 3.2). -/
lemma gaussD_nonneg_and_gaussH_ge_one {d m N : ℕ} (M : HomogeneousManifold d m)
    (X : Config M.carrier N) {t : ℝ} (_hd : 2 ≤ d) (hN : 2 ≤ N) (ht : 0 < t) :
    0 ≤ gaussD M.volMeasure M.basePoint M.vol d X.1 t ∧
    1 ≤ gaussH M.vol d X.1 t := by
  have := M.isFiniteMeasure
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  let R : ℝ := microScale M.vol d N
  have hR_pos : 0 < R := Real.rpow_pos_of_pos (div_pos hNpos M.vol_pos) _
  -- Part B: H_N(t) ≥ 1
  have hH : 1 ≤ gaussH M.vol d X.1 t := by
    unfold gaussH
    dsimp only
    have hsum : (N : ℝ) ≤ ∑ i : Fin N, ∑ j : Fin N,
        Real.exp (-Real.pi * t * (microScale M.vol d N * ‖X.1 i - X.1 j‖) ^ 2) := by
      calc
        (N : ℝ) = ∑ _i : Fin N, (1 : ℝ) := by simp
        _ ≤ ∑ i : Fin N, ∑ j : Fin N,
              Real.exp (-Real.pi * t * (microScale M.vol d N * ‖X.1 i - X.1 j‖) ^ 2) := by
            apply Finset.sum_le_sum
            intro i _
            have hmem : i ∈ (Finset.univ : Finset (Fin N)) := Finset.mem_univ i
            have hdiag : Real.exp (-Real.pi * t * (microScale M.vol d N * ‖X.1 i - X.1 i‖) ^ 2) = 1 := by
              simp
            rw [← hdiag]
            exact Finset.single_le_sum
              (f := fun j : Fin N => Real.exp (-Real.pi * t * (microScale M.vol d N * ‖X.1 i - X.1 j‖) ^ 2))
              (fun j _ => Real.exp_nonneg _) hmem
    rw [one_div, le_inv_mul_iff₀ hNpos]
    linarith
  refine ⟨?_, hH⟩
  -- Part A: 0 ≤ D_N(t) via Gaussian Fourier transform (eq. 3.2)
  let c : ℝ := (N : ℝ) / M.vol
  have hc_nonneg : 0 ≤ c := div_nonneg hNpos.le M.vol_pos.le
  let e : Euc m → Euc m → ℂ := fun ξ y =>
    Complex.exp (-2 * Real.pi * Complex.I * (@inner ℝ _ _ ξ (R • y) : ℂ))
  let S₁ : Euc m → ℂ := fun ξ => ∑ i : Fin N, e ξ (X.1 i)
  let S₂ : Euc m → ℂ := fun ξ => (c : ℂ) * ∫ y : Euc m, e ξ y ∂M.volMeasure
  let Φ : Euc m → ℂ := fun ξ => S₁ ξ - S₂ ξ
  let w : Euc m → ℝ := fun ξ => Real.exp (-(Real.pi / t) * ‖ξ‖ ^ 2)
  have hw_int : Integrable w volume := by
    have h1 := integrable_gaussian_euc (d := m) (u := t⁻¹) (inv_pos.mpr ht)
    refine h1.congr (Filter.Eventually.of_forall fun ξ => ?_)
    dsimp only [w]; congr 1; ring
  have hnonneg : 0 ≤ ∫ ξ : Euc m, w ξ * ‖Φ ξ‖ ^ 2 ∂volume :=
    integral_nonneg fun ξ => mul_nonneg (Real.exp_nonneg _) (sq_nonneg _)
  have hconj : ∀ ξ y, starRingEnd ℂ (e ξ y) =
      Complex.exp (2 * Real.pi * Complex.I * (@inner ℝ _ _ ξ (R • y) : ℂ)) := by
    intro ξ y
    dsimp only [e]
    rw [← Complex.exp_conj]
    simp [map_mul, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  have hpair : ∀ y z : Euc m,
      ∫ ξ : Euc m, (w ξ : ℂ) * (e ξ y * starRingEnd ℂ (e ξ z)) ∂volume =
        ((t ^ ((m : ℝ) / 2) * Real.exp (-Real.pi * t * (R * ‖y - z‖) ^ 2) : ℝ) : ℂ) := by
    intro y z
    have harg : ∀ ξ : Euc m,
        (w ξ : ℂ) * (e ξ y * starRingEnd ℂ (e ξ z)) =
          Complex.exp (-(Real.pi / t : ℂ) * (‖ξ‖ : ℂ) ^ 2) *
            Complex.exp (-2 * Real.pi * Complex.I * (@inner ℝ _ _ ξ (R • y - R • z) : ℂ)) := by
      intro ξ
      rw [hconj, ← Complex.exp_add, Complex.ofReal_exp]
      congr 1
      · push_cast; ring
      · congr 1; rw [inner_sub_right, Complex.ofReal_sub]; ring
    simp_rw [harg]
    rw [← gaussian_fourier_repr ht (R • y) (R • z)]
    congr 1
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg hR_pos.le]
  let f11 : Euc m → ℂ := fun ξ => (w ξ : ℂ) * (S₁ ξ * starRingEnd ℂ (S₁ ξ))
  let f12 : Euc m → ℂ := fun ξ => (w ξ : ℂ) * (S₁ ξ * starRingEnd ℂ (S₂ ξ))
  let f21 : Euc m → ℂ := fun ξ => (w ξ : ℂ) * (S₂ ξ * starRingEnd ℂ (S₁ ξ))
  let f22 : Euc m → ℂ := fun ξ => (w ξ : ℂ) * (S₂ ξ * starRingEnd ℂ (S₂ ξ))
  have hexp_sq : ∀ ξ : Euc m,
      ((w ξ * ‖Φ ξ‖ ^ 2 : ℝ) : ℂ) = ((f11 ξ - f12 ξ) - f21 ξ) + f22 ξ := by
    intro ξ
    have hsq : ((‖Φ ξ‖ ^ 2 : ℝ) : ℂ) = Φ ξ * starRingEnd ℂ (Φ ξ) := by
      rw [Complex.ofReal_pow, Complex.mul_conj']
    rw [Complex.ofReal_mul, hsq]
    dsimp only [Φ, f11, f12, f21, f22]
    rw [map_sub]
    ring
  have hwC_int : Integrable (fun ξ : Euc m => (w ξ : ℂ)) volume := hw_int.ofReal
  have hS1_meas : AEStronglyMeasurable S₁ volume :=
    Continuous.aestronglyMeasurable (by dsimp only [S₁, e]; fun_prop)
  have hS2_meas : AEStronglyMeasurable S₂ volume := by
    refine AEStronglyMeasurable.const_mul ?_ _
    refine Continuous.aestronglyMeasurable ?_
    refine continuous_of_dominated (bound := fun _ => (1 : ℝ)) ?_ ?_ (integrable_const 1) ?_
    · intro ξ; exact Continuous.aestronglyMeasurable (by dsimp only [e]; fun_prop)
    · intro ξ; exact Filter.Eventually.of_forall fun y => by
        dsimp only [e]; rw [Complex.norm_exp]; simp
    · exact Filter.Eventually.of_forall fun y => by dsimp only [e]; fun_prop
  have hS1_bd : ∀ ξ, ‖S₁ ξ‖ ≤ (N : ℝ) := by
    intro ξ
    calc ‖S₁ ξ‖ ≤ ∑ i : Fin N, ‖e ξ (X.1 i)‖ := norm_sum_le _ _
      _ = (N : ℝ) := by simp [e, Complex.norm_exp]
  have hS2_bd : ∀ ξ, ‖S₂ ξ‖ ≤ (N : ℝ) := by
    intro ξ
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc_nonneg]
    have hint_n : ‖∫ y, e ξ y ∂M.volMeasure‖ ≤ M.vol := by
      calc _ ≤ ∫ y, ‖e ξ y‖ ∂M.volMeasure := norm_integral_le_integral_norm _
        _ = ∫ _ : Euc m, (1 : ℝ) ∂M.volMeasure := by congr 1; ext y; simp [e, Complex.norm_exp]
        _ = M.vol := by
            have huniv : M.volMeasure Set.univ = M.volMeasure M.carrier := by
              rw [← measure_add_measure_compl M.isCompact.measurableSet, M.vol_compl_zero, add_zero]
            simp [Measure.real, huniv, M.vol_eq, ENNReal.toReal_ofReal M.vol_pos.le]
    calc c * ‖∫ y, e ξ y ∂M.volMeasure‖ ≤ c * M.vol := by gcongr
      _ = (N : ℝ) := by dsimp only [c]; field_simp [M.vol_pos.ne']
  have hint_term : ∀ (A B : Euc m → ℂ),
      AEStronglyMeasurable A volume → AEStronglyMeasurable B volume →
      (∀ ξ, ‖A ξ‖ ≤ (N : ℝ)) → (∀ ξ, ‖B ξ‖ ≤ (N : ℝ)) →
      Integrable (fun ξ : Euc m => (w ξ : ℂ) * (A ξ * starRingEnd ℂ (B ξ))) volume := by
    intro A B hAm hBm hAb hBb
    refine Integrable.mono' (hw_int.const_mul ((N : ℝ) * (N : ℝ)))
      (hwC_int.aestronglyMeasurable.mul
        (hAm.mul (Complex.continuous_conj.comp_aestronglyMeasurable hBm)))
      (Filter.Eventually.of_forall fun ξ => ?_)
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _),
      RCLike.norm_conj]
    calc w ξ * (‖A ξ‖ * ‖B ξ‖) ≤ w ξ * ((N : ℝ) * (N : ℝ)) := by
          gcongr; exact hAb ξ; exact hBb ξ
      _ = (N : ℝ) * (N : ℝ) * w ξ := by ring
  have hI11 : Integrable f11 volume := hint_term S₁ S₁ hS1_meas hS1_meas hS1_bd hS1_bd
  have hI12 : Integrable f12 volume := hint_term S₁ S₂ hS1_meas hS2_meas hS1_bd hS2_bd
  have hI21 : Integrable f21 volume := hint_term S₂ S₁ hS2_meas hS1_meas hS2_bd hS1_bd
  have hI22 : Integrable f22 volume := hint_term S₂ S₂ hS2_meas hS2_meas hS2_bd hS2_bd
  -- Term 11: discrete-discrete = t^(m/2) * N * H_N(t)
  have hT11 : ∫ ξ : Euc m, f11 ξ ∂volume =
      ((t ^ ((m : ℝ) / 2) * ((N : ℝ) * gaussH M.vol d X.1 t) : ℝ) : ℂ) := by
    have hexp11 : ∀ ξ : Euc m,
        f11 ξ = ∑ i : Fin N, ∑ j : Fin N, (w ξ : ℂ) * (e ξ (X.1 i) * starRingEnd ℂ (e ξ (X.1 j))) := by
      intro ξ
      simp only [f11, S₁, map_sum, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_comm
    simp_rw [hexp11]
    have hterm_int : ∀ i j : Fin N,
        Integrable (fun ξ : Euc m => (w ξ : ℂ) * (e ξ (X.1 i) * starRingEnd ℂ (e ξ (X.1 j)))) volume := by
      intro i j
      refine Integrable.mono' hw_int (Continuous.aestronglyMeasurable (by dsimp only [w, e]; fun_prop))
        (Filter.Eventually.of_forall fun ξ => ?_)
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _),
        RCLike.norm_conj]
      have hne : ‖e ξ (X.1 i)‖ = 1 ∧ ‖e ξ (X.1 j)‖ = 1 := by simp [e, Complex.norm_exp]
      rw [hne.1, hne.2, mul_one, mul_one]
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hterm_int i j))]
    simp_rw [integral_finsetSum _ (fun j _ => hterm_int _ j)]
    simp_rw [hpair]
    unfold gaussH
    push_cast
    have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp only [Finset.mul_sum]
    congr 1; ext i; congr 1; ext j
    dsimp only [R]
    field_simp [hNne]
  -- Helper for row integral via `hpair`
  have hrow_int_y : ∀ x ∈ M.carrier,
      (∫ y : Euc m,
        ((t ^ ((m : ℝ) / 2) * Real.exp (-Real.pi * t * (R * ‖x - y‖) ^ 2) : ℝ) : ℂ) ∂M.volMeasure) =
        ((t ^ ((m : ℝ) / 2) * rowIntegral M.volMeasure M.basePoint (R ^ 2 * t) : ℝ) : ℂ) := by
    intro x hx
    rw [← rowIntegral_eq_basePoint M hx (R ^ 2 * t)]
    unfold rowIntegral
    have hrew : (fun y : Euc m =>
          ((t ^ ((m : ℝ) / 2) * Real.exp (-Real.pi * t * (R * ‖x - y‖) ^ 2) : ℝ) : ℂ)) =
        (fun y : Euc m =>
          ((t ^ ((m : ℝ) / 2) : ℝ) : ℂ) *
            ((Real.exp (-Real.pi * (R ^ 2 * t) * ‖x - y‖ ^ 2) : ℝ) : ℂ)) := by
      ext y; rw [Complex.ofReal_mul]; congr 3; ring
    rw [hrew, integral_const_mul, Complex.ofReal_mul]
    congr 1
    have hint_g : Integrable (fun y : Euc m => Real.exp (-Real.pi * (R ^ 2 * t) * ‖x - y‖ ^ 2)) M.volMeasure := by
      refine Integrable.mono' (integrable_const (1 : ℝ)) (Continuous.aestronglyMeasurable (by fun_prop))
        (Filter.Eventually.of_forall fun y => ?_)
      rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
      refine Real.exp_le_one_iff.mpr ?_
      have hpos : 0 ≤ Real.pi * (R ^ 2 * t) * ‖x - y‖ ^ 2 := by positivity
      linarith
    simpa using (Complex.ofRealCLM.integral_comp_comm hint_g)
  -- Term 12: discrete-continuous = t^(m/2) * N * B_N(t)
  have hT12 : ∫ ξ : Euc m, f12 ξ ∂volume =
      ((t ^ ((m : ℝ) / 2) * ((N : ℝ) * gaussB M.volMeasure M.basePoint M.vol d N t) : ℝ) : ℂ) := by
    have hexp12 : ∀ ξ : Euc m,
        f12 ξ = (c : ℂ) * ∑ i : Fin N,
          ∫ y : Euc m, (w ξ : ℂ) * (e ξ (X.1 i) * starRingEnd ℂ (e ξ y)) ∂M.volMeasure := by
      intro ξ
      have hconj_int : starRingEnd ℂ (∫ y : Euc m, e ξ y ∂M.volMeasure) =
          ∫ y : Euc m, starRingEnd ℂ (e ξ y) ∂M.volMeasure := by
        simpa using (integral_conj (f := fun y => e ξ y) (μ := M.volMeasure)).symm
      simp only [f12, S₁, S₂, map_mul, Complex.conj_ofReal, hconj_int, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
      congr 1; ext y; ring
    simp_rw [hexp12]
    rw [integral_const_mul]
    have hterm_int_i : ∀ i : Fin N,
        Integrable (fun p : Euc m × Euc m =>
          (w p.1 : ℂ) * (e p.1 (X.1 i) * starRingEnd ℂ (e p.1 p.2))) (volume.prod M.volMeasure) := by
      intro i
      refine Integrable.mono' (hw_int.comp_fst (μ := volume) (ν := M.volMeasure))
        (Continuous.aestronglyMeasurable (by dsimp only [w, e]; fun_prop))
        (Filter.Eventually.of_forall fun p => ?_)
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _),
        RCLike.norm_conj]
      have hne : ‖e p.1 (X.1 i)‖ = 1 ∧ ‖e p.1 p.2‖ = 1 := by simp [e, Complex.norm_exp]
      rw [hne.1, hne.2, mul_one, mul_one]
    rw [integral_finsetSum _ (fun i _ => (hterm_int_i i).integral_prod_left)]
    have hswap : ∀ i : Fin N,
        (∫ ξ : Euc m, ∫ y : Euc m,
          (w ξ : ℂ) * (e ξ (X.1 i) * starRingEnd ℂ (e ξ y)) ∂M.volMeasure ∂volume) =
          ((t ^ ((m : ℝ) / 2) * rowIntegral M.volMeasure M.basePoint (R ^ 2 * t) : ℝ) : ℂ) := by
      intro i
      rw [integral_integral_swap (hterm_int_i i)]
      simp_rw [hpair]
      exact hrow_int_y (X.1 i) (X.2.1 i)
    simp_rw [hswap]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    unfold gaussB
    dsimp only [c, R]
    push_cast; ring
  -- Term 21: continuous-discrete = conj(Term 12) = t^(m/2) * N * B_N(t)
  have hT21 : ∫ ξ : Euc m, f21 ξ ∂volume =
      ((t ^ ((m : ℝ) / 2) * ((N : ℝ) * gaussB M.volMeasure M.basePoint M.vol d N t) : ℝ) : ℂ) := by
    have hconj21 : f21 = fun ξ : Euc m => starRingEnd ℂ (f12 ξ) := by
      ext ξ
      simp only [f21, f12, map_mul, Complex.conj_ofReal, RingHomCompTriple.comp_apply, RingHom.id_apply]
      ring
    rw [hconj21, integral_conj, hT12, Complex.conj_ofReal]
  -- Term 22: continuous-continuous = t^(m/2) * N * B_N(t)
  have hT22 : ∫ ξ : Euc m, f22 ξ ∂volume =
      ((t ^ ((m : ℝ) / 2) * ((N : ℝ) * gaussB M.volMeasure M.basePoint M.vol d N t) : ℝ) : ℂ) := by
    have hexp22 : ∀ ξ : Euc m,
        f22 ξ = ((c ^ 2 : ℝ) : ℂ) *
          ∫ y : Euc m, ∫ z : Euc m,
            (w ξ : ℂ) * (e ξ y * starRingEnd ℂ (e ξ z)) ∂M.volMeasure ∂M.volMeasure := by
      intro ξ
      have hconj_int : starRingEnd ℂ (∫ z : Euc m, e ξ z ∂M.volMeasure) =
          ∫ z : Euc m, starRingEnd ℂ (e ξ z) ∂M.volMeasure := by
        simpa using (integral_conj (f := fun z => e ξ z) (μ := M.volMeasure)).symm
      simp only [f22, S₂, map_mul, Complex.conj_ofReal, hconj_int]
      have hpull :
          (∫ y : Euc m, ∫ z : Euc m,
            (w ξ : ℂ) * (e ξ y * starRingEnd ℂ (e ξ z)) ∂M.volMeasure ∂M.volMeasure) =
          (w ξ : ℂ) * ((∫ y : Euc m, e ξ y ∂M.volMeasure) *
            (∫ z : Euc m, starRingEnd ℂ (e ξ z) ∂M.volMeasure)) := by
        have h1 : ∀ y : Euc m,
            (∫ z : Euc m, (w ξ : ℂ) * (e ξ y * starRingEnd ℂ (e ξ z)) ∂M.volMeasure) =
              ((w ξ : ℂ) * e ξ y) * ∫ z : Euc m, starRingEnd ℂ (e ξ z) ∂M.volMeasure := by
          intro y
          rw [← integral_const_mul]
          congr 1; ext z; ring
        simp_rw [h1]
        rw [integral_mul_const, integral_const_mul, mul_assoc]
      rw [hpull]
      push_cast; ring
    simp_rw [hexp22]
    rw [integral_const_mul]
    have hint3 : Integrable
        (fun p : Euc m × (Euc m × Euc m) =>
          (w p.1 : ℂ) * (e p.1 p.2.1 * starRingEnd ℂ (e p.1 p.2.2)))
        (volume.prod (M.volMeasure.prod M.volMeasure)) := by
      refine Integrable.mono' (hw_int.comp_fst (μ := volume) (ν := M.volMeasure.prod M.volMeasure))
        (Continuous.aestronglyMeasurable (by dsimp only [w, e]; fun_prop))
        (Filter.Eventually.of_forall fun p => ?_)
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _),
        RCLike.norm_conj]
      have hne : ‖e p.1 p.2.1‖ = 1 ∧ ‖e p.1 p.2.2‖ = 1 := by simp [e, Complex.norm_exp]
      rw [hne.1, hne.2, mul_one, mul_one]
    have hint_yz : ∀ ξ : Euc m, Integrable
        (fun p : Euc m × Euc m => (w ξ : ℂ) * (e ξ p.1 * starRingEnd ℂ (e ξ p.2)))
        (M.volMeasure.prod M.volMeasure) := by
      intro ξ
      refine Integrable.mono' (integrable_const (w ξ))
        (Continuous.aestronglyMeasurable (by dsimp only [w, e]; fun_prop))
        (Filter.Eventually.of_forall fun p => ?_)
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _),
        RCLike.norm_conj]
      have hne : ‖e ξ p.1‖ = 1 ∧ ‖e ξ p.2‖ = 1 := by simp [e, Complex.norm_exp]
      rw [hne.1, hne.2, mul_one, mul_one]
    have hprod_rew :
        (∫ ξ : Euc m, ∫ y : Euc m, ∫ z : Euc m,
          (w ξ : ℂ) * (e ξ y * starRingEnd ℂ (e ξ z)) ∂M.volMeasure ∂M.volMeasure ∂volume) =
        ∫ ξ : Euc m, ∫ p : Euc m × Euc m,
          (w ξ : ℂ) * (e ξ p.1 * starRingEnd ℂ (e ξ p.2)) ∂(M.volMeasure.prod M.volMeasure) ∂volume := by
      congr 1; ext ξ
      exact (integral_prod _ (hint_yz ξ)).symm
    rw [hprod_rew, integral_integral_swap hint3]
    simp_rw [hpair]
    have hint_pair_prod : Integrable
        (fun p : Euc m × Euc m =>
          ((t ^ ((m : ℝ) / 2) * Real.exp (-Real.pi * t * (R * ‖p.1 - p.2‖) ^ 2) : ℝ) : ℂ))
        (M.volMeasure.prod M.volMeasure) := by
      refine Integrable.mono' (integrable_const (t ^ ((m : ℝ) / 2)))
        (Continuous.aestronglyMeasurable (by fun_prop))
        (Filter.Eventually.of_forall fun p => ?_)
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have hexp_le : Real.exp (-Real.pi * t * (R * ‖p.1 - p.2‖) ^ 2) ≤ 1 := by
        refine Real.exp_le_one_iff.mpr ?_
        have hpos : 0 ≤ Real.pi * t * (R * ‖p.1 - p.2‖) ^ 2 := by positivity
        linarith
      nlinarith [Real.rpow_pos_of_pos ht ((m : ℝ) / 2)]
    rw [integral_prod _ hint_pair_prod]
    have hcarrier_eq :
        (∫ y : Euc m, ∫ z : Euc m,
          ((t ^ ((m : ℝ) / 2) * Real.exp (-Real.pi * t * (R * ‖y - z‖) ^ 2) : ℝ) : ℂ)
            ∂M.volMeasure ∂M.volMeasure) =
        ∫ y : Euc m,
          ((t ^ ((m : ℝ) / 2) * rowIntegral M.volMeasure M.basePoint (R ^ 2 * t) : ℝ) : ℂ)
            ∂M.volMeasure := by
      apply integral_congr_ae
      have hmem_ae : ∀ᵐ y ∂M.volMeasure, y ∈ M.carrier := by
        rw [ae_iff]; exact M.vol_compl_zero
      exact hmem_ae.mono fun y hy => hrow_int_y y hy
    rw [hcarrier_eq, integral_const]
    have huniv : M.volMeasure.real Set.univ = M.vol := by
      have h0 : M.volMeasure Set.univ = M.volMeasure M.carrier := by
        rw [← measure_add_measure_compl M.isCompact.measurableSet, M.vol_compl_zero, add_zero]
      simp [Measure.real, h0, M.vol_eq, ENNReal.toReal_ofReal M.vol_pos.le]
    rw [huniv, Complex.real_smul]
    unfold gaussB
    dsimp only [c, R]
    push_cast
    have hVne : (M.vol : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr M.vol_pos.ne'
    field_simp [hVne]
  have heval_C :
      ((∫ ξ : Euc m, w ξ * ‖Φ ξ‖ ^ 2 ∂volume : ℝ) : ℂ) =
        ((t ^ ((m : ℝ) / 2) * ((N : ℝ) * gaussD M.volMeasure M.basePoint M.vol d X.1 t) : ℝ) : ℂ) := by
    have hint_real : Integrable (fun ξ : Euc m => w ξ * ‖Φ ξ‖ ^ 2) volume := by
      refine Integrable.mono' (hw_int.const_mul ((2 * (N : ℝ)) ^ 2))
        (hw_int.aestronglyMeasurable.mul
          ((hS1_meas.sub hS2_meas).norm.pow 2))
        (Filter.Eventually.of_forall fun ξ => ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (sq_nonneg _))]
      have hΦb : ‖Φ ξ‖ ≤ 2 * (N : ℝ) := by
        calc ‖Φ ξ‖ ≤ ‖S₁ ξ‖ + ‖S₂ ξ‖ := norm_sub_le _ _
          _ ≤ (N : ℝ) + (N : ℝ) := add_le_add (hS1_bd ξ) (hS2_bd ξ)
          _ = 2 * (N : ℝ) := by ring
      have hsq_le : ‖Φ ξ‖ ^ 2 ≤ (2 * (N : ℝ)) ^ 2 := by nlinarith [norm_nonneg (Φ ξ)]
      calc w ξ * ‖Φ ξ‖ ^ 2 ≤ w ξ * (2 * (N : ℝ)) ^ 2 := by gcongr
        _ = (2 * (N : ℝ)) ^ 2 * w ξ := by ring
    have hcast : ((∫ ξ : Euc m, w ξ * ‖Φ ξ‖ ^ 2 ∂volume : ℝ) : ℂ) =
        ∫ ξ : Euc m, ((w ξ * ‖Φ ξ‖ ^ 2 : ℝ) : ℂ) ∂volume :=
      (Complex.ofRealCLM.integral_comp_comm hint_real).symm
    rw [hcast]
    simp_rw [hexp_sq]
    have hlin :
        (∫ ξ : Euc m, ((f11 ξ - f12 ξ) - f21 ξ) + f22 ξ ∂volume) =
          (((∫ ξ : Euc m, f11 ξ ∂volume) - (∫ ξ : Euc m, f12 ξ ∂volume)) -
            (∫ ξ : Euc m, f21 ξ ∂volume)) + (∫ ξ : Euc m, f22 ξ ∂volume) := by
      calc (∫ ξ : Euc m, ((f11 ξ - f12 ξ) - f21 ξ) + f22 ξ ∂volume)
          = (∫ ξ : Euc m, ((f11 ξ - f12 ξ) - f21 ξ) ∂volume) + (∫ ξ : Euc m, f22 ξ ∂volume) :=
            integral_add (f := fun ξ => (f11 ξ - f12 ξ) - f21 ξ) (g := f22)
              ((hI11.sub hI12).sub hI21) hI22
        _ = ((∫ ξ : Euc m, (f11 ξ - f12 ξ) ∂volume) - (∫ ξ : Euc m, f21 ξ ∂volume)) +
              (∫ ξ : Euc m, f22 ξ ∂volume) := by
            rw [integral_sub (f := fun ξ => f11 ξ - f12 ξ) (g := f21) (hI11.sub hI12) hI21]
        _ = (((∫ ξ : Euc m, f11 ξ ∂volume) - (∫ ξ : Euc m, f12 ξ ∂volume)) -
              (∫ ξ : Euc m, f21 ξ ∂volume)) + (∫ ξ : Euc m, f22 ξ ∂volume) := by
            rw [integral_sub (f := f11) (g := f12) hI11 hI12]
    rw [hlin, hT11, hT12, hT21, hT22]
    unfold gaussD
    push_cast; ring
  have heval : ∫ ξ : Euc m, w ξ * ‖Φ ξ‖ ^ 2 ∂volume =
      t ^ ((m : ℝ) / 2) * ((N : ℝ) * gaussD M.volMeasure M.basePoint M.vol d X.1 t) :=
    Complex.ofReal_injective heval_C
  rw [heval] at hnonneg
  have hfac : 0 < t ^ ((m : ℝ) / 2) * (N : ℝ) :=
    mul_pos (Real.rpow_pos_of_pos ht _) hNpos
  exact nonneg_of_mul_nonneg_right (by simpa only [mul_assoc] using hnonneg) hfac

/-! ### Main Target 01 Theorem -/

/-- Target 01 (Lemmas 2.1 core, 2.3, and Bochner positivity eq. (3.2)). -/
theorem t01_charts_row_integral_and_bochner :
    (∀ (d : ℕ) (_hd : 0 < d) (A : Matrix (Fin d) (Fin d) ℝ) (J : ℝ),
      (∀ i j : Fin d, i < j → A i j = 0) →
      (∀ i : Fin d, i.1 + 1 < d → A i i = 1) →
      (∀ i : Fin d, i.1 + 1 = d → A i i = J) →
      A.det = J) ∧
    (∀ (d m : ℕ) (ε : ℝ) (ψ : Euc d → Euc m) (ι₀ : Euc d →L[ℝ] Euc m) (a : ℝ),
      0 < ε → ε < 1 / 2 → 0 < a →
      (∀ w : Euc d, ‖ι₀ w‖ = ‖w‖) →
      ContDiff ℝ 1 ψ →
      (∀ w : Euc d, (∀ r : Fin d, |w r| ≤ 2 * a) →
        ‖fderiv ℝ ψ w - ι₀‖ ≤ ε / (1 + ε)) →
      ∀ w w' : Euc d,
        (∀ r : Fin d, |w r| ≤ 2 * a) → (∀ r : Fin d, |w' r| ≤ 2 * a) →
        (1 + ε)⁻¹ * ‖w - w'‖ ≤ ‖ψ w - ψ w'‖ ∧ ‖ψ w - ψ w'‖ ≤ (1 + ε) * ‖w - w'‖) ∧
    (∀ (d m : ℕ) (M : HomogeneousManifold d m), 2 ≤ d →
      (∀ x ∈ M.carrier, ∀ u : ℝ, 0 < u →
        rowIntegral M.volMeasure x u = rowIntegral M.volMeasure M.basePoint u) ∧
      (∃ C₀ : ℝ, 0 < C₀ ∧
        (∀ u : ℝ, 0 < u →
          rowIntegral M.volMeasure M.basePoint u ≤
            C₀ * min 1 (u ^ (-(d : ℝ) / 2))) ∧
        (∀ N : ℕ, 2 ≤ N → ∀ t : ℝ, 0 < t →
          gaussB M.volMeasure M.basePoint M.vol d N t ≤
            C₀ * min (N : ℝ) (t ^ (-(d : ℝ) / 2)))) ∧
      (∃ C₁ u₀ : ℝ, 0 < C₁ ∧ 0 < u₀ ∧
        ∀ u : ℝ, u₀ ≤ u →
          |rowIntegral M.volMeasure M.basePoint u - u ^ (-(d : ℝ) / 2)| ≤
            C₁ * u ^ (-(d : ℝ) / 2 - 1)) ∧
      (∀ a b : ℝ, 0 < a → a ≤ b →
        ∀ η : ℝ, 0 < η →
          ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ t ∈ Set.Icc a b,
            |gaussB M.volMeasure M.basePoint M.vol d N t - t ^ (-(d : ℝ) / 2)| ≤ η)) ∧
    (∀ (d m N : ℕ) (M : HomogeneousManifold d m) (X : Config M.carrier N) (t : ℝ),
      2 ≤ d → 2 ≤ N → 0 < t →
      0 ≤ gaussD M.volMeasure M.basePoint M.vol d X.1 t ∧
      1 ≤ gaussH M.vol d X.1 t) := by
  refine ⟨det_lowerTriangular_last_eq, biLipschitz_of_fderiv_near_isometry, ?_,
    fun d m N M X t hd hN ht => gaussD_nonneg_and_gaussH_ge_one M X hd hN ht⟩
  intro d m M hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  obtain ⟨C₁_glob, hC₁_glob_pos, hC₁_glob⟩ := rowIntegral_le_const_mul_rpow M
  obtain ⟨C₁_asymp, hC₁_asymp_pos, hC₁_asymp⟩ := rowIntegral_short_time_asymp M
  refine ⟨fun x hx u _ => rowIntegral_eq_basePoint M hx u, ?_, ⟨C₁_asymp, 1, hC₁_asymp_pos, zero_lt_one, hC₁_asymp⟩, ?_⟩
  · -- Global bounds on b(u) and B_N(t)
    let C₀ : ℝ := max M.vol (max 1 C₁_glob)
    have hC₀_pos : 0 < C₀ := lt_of_lt_of_le M.vol_pos (le_max_left _ _)
    refine ⟨C₀, hC₀_pos, fun u hu => ?_, fun N hN t ht => ?_⟩
    · rw [mul_min_of_nonneg _ _ hC₀_pos.le, mul_one]
      refine le_min ?_ ?_
      · exact le_trans (rowIntegral_le_vol M M.basePoint hu) (le_max_left _ _)
      · calc rowIntegral M.volMeasure M.basePoint u
            ≤ C₁_glob * u ^ (-(d : ℝ) / 2) := hC₁_glob u hu
          _ ≤ C₀ * u ^ (-(d : ℝ) / 2) := by
              gcongr
              exact le_trans (le_max_right 1 C₁_glob) (le_max_right _ _)
    · have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
      let R : ℝ := microScale M.vol d N
      have hR_pos : 0 < R := Real.rpow_pos_of_pos (div_pos hNpos M.vol_pos) _
      have hRd : R ^ (d : ℝ) = (N : ℝ) / M.vol := by
        dsimp only [R, microScale]
        rw [← Real.rpow_mul (div_pos hNpos M.vol_pos).le, one_div_mul_cancel hd_pos.ne', Real.rpow_one]
      have hR2_pow : (R ^ 2 * t) ^ (-(d : ℝ) / 2) = ((N : ℝ) / M.vol)⁻¹ * t ^ (-(d : ℝ) / 2) := by
        rw [Real.mul_rpow (sq_nonneg R) ht.le]
        have hRsq : (R ^ 2) ^ (-(d : ℝ) / 2) = ((N : ℝ) / M.vol)⁻¹ := by
          rw [show (R ^ 2 : ℝ) = R ^ (2 : ℝ) by norm_cast,
            ← Real.rpow_mul hR_pos.le, show (2 : ℝ) * (-(d : ℝ) / 2) = -(d : ℝ) by ring,
            Real.rpow_neg hR_pos.le, hRd]
        rw [hRsq]
      rw [mul_min_of_nonneg _ _ hC₀_pos.le]
      unfold gaussB
      dsimp only
      refine le_min ?_ ?_
      · have h1 := rowIntegral_le_vol M M.basePoint (mul_pos (sq_pos_of_pos hR_pos) ht)
        have hNV_nn : 0 ≤ (N : ℝ) / M.vol := div_nonneg hNpos.le M.vol_pos.le
        have h2 : ((N : ℝ) / M.vol) * rowIntegral M.volMeasure M.basePoint (R ^ 2 * t) ≤ (N : ℝ) := by
          calc _ ≤ ((N : ℝ) / M.vol) * M.vol := mul_le_mul_of_nonneg_left h1 hNV_nn
            _ = (N : ℝ) := by field_simp [M.vol_pos.ne']
        have h1_le_C0 : (1 : ℝ) ≤ C₀ := le_trans (le_max_left 1 C₁_glob) (le_max_right _ _)
        nlinarith
      · have hNV_nn : 0 ≤ (N : ℝ) / M.vol := div_nonneg hNpos.le M.vol_pos.le
        calc ((N : ℝ) / M.vol) * rowIntegral M.volMeasure M.basePoint (R ^ 2 * t)
            ≤ ((N : ℝ) / M.vol) * (C₁_glob * (R ^ 2 * t) ^ (-(d : ℝ) / 2)) :=
              mul_le_mul_of_nonneg_left
                (hC₁_glob (R ^ 2 * t) (mul_pos (sq_pos_of_pos hR_pos) ht)) hNV_nn
          _ = C₁_glob * t ^ (-(d : ℝ) / 2) := by
              rw [hR2_pow]
              have hNV : (N : ℝ) / M.vol ≠ 0 := (div_pos hNpos M.vol_pos).ne'
              have hVne : M.vol ≠ 0 := M.vol_pos.ne'
              field_simp [hNV, hVne]
          _ ≤ C₀ * t ^ (-(d : ℝ) / 2) := by
              gcongr
              exact le_trans (le_max_right 1 C₁_glob) (le_max_right _ _)
  · -- Uniform convergence B_N(t) → t^(-d/2) on compact [a, b] ⊂ (0, ∞)
    intro a b ha hab η hη
    let R0 : ℝ := max (Real.sqrt (1 / a)) (Real.sqrt (C₁_asymp * a ^ (-(d : ℝ) / 2 - 1) / η)) + 1
    have hR0_pos : 0 < R0 := by positivity
    let N₀ : ℕ := max 2 (Nat.ceil (M.vol * R0 ^ d) + 1)
    refine ⟨N₀, fun N hN t ht => ?_⟩
    have hN2 : 2 ≤ N := le_trans (le_max_left _ _) hN
    have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
    have ht_pos : 0 < t := lt_of_lt_of_le ha ht.1
    let R : ℝ := microScale M.vol d N
    have hR_pos : 0 < R := Real.rpow_pos_of_pos (div_pos hNpos M.vol_pos) _
    have hR_ge : R0 ≤ R := by
      have hceil : M.vol * R0 ^ d ≤ (N : ℝ) := by
        have h1 : Nat.ceil (M.vol * R0 ^ d) ≤ N :=
          le_trans (Nat.le_succ _) (le_trans (le_max_right _ _) hN)
        exact le_trans (Nat.le_ceil _) (Nat.cast_le.mpr h1)
      have hdiv : R0 ^ d ≤ (N : ℝ) / M.vol := (le_div_iff₀ M.vol_pos).mpr (by linarith)
      have hrpow : (R0 ^ d) ^ ((1 : ℝ) / (d : ℝ)) ≤ R :=
        Real.rpow_le_rpow (pow_nonneg hR0_pos.le d) hdiv (by positivity)
      have hsimp : (R0 ^ d) ^ ((1 : ℝ) / (d : ℝ)) = R0 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hR0_pos.le,
          mul_one_div_cancel hd_pos.ne', Real.rpow_one]
      rwa [hsimp] at hrpow
    have hR2a_ge1 : 1 ≤ R ^ 2 * t := by
      have hR_sq_ge : 1 / a ≤ R ^ 2 := by
        have h1 : Real.sqrt (1 / a) ≤ R :=
          le_trans (le_trans (le_max_left _ _) (le_add_of_nonneg_right zero_le_one)) hR_ge
        calc 1 / a = (Real.sqrt (1 / a)) ^ 2 := (Real.sq_sqrt (by positivity)).symm
          _ ≤ R ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
      have h2 : 1 ≤ R ^ 2 * a := by
        rw [div_le_iff₀ ha] at hR_sq_ge; linarith
      nlinarith [ht.1]
    have hRd : R ^ (d : ℝ) = (N : ℝ) / M.vol := by
      dsimp only [R, microScale]
      rw [← Real.rpow_mul (div_pos hNpos M.vol_pos).le, one_div_mul_cancel hd_pos.ne', Real.rpow_one]
    have hR2_pow : (R ^ 2 * t) ^ (-(d : ℝ) / 2) = ((N : ℝ) / M.vol)⁻¹ * t ^ (-(d : ℝ) / 2) := by
      rw [Real.mul_rpow (sq_nonneg R) ht_pos.le]
      have hRsq : (R ^ 2) ^ (-(d : ℝ) / 2) = ((N : ℝ) / M.vol)⁻¹ := by
        rw [show (R ^ 2 : ℝ) = R ^ (2 : ℝ) by norm_cast,
          ← Real.rpow_mul hR_pos.le, show (2 : ℝ) * (-(d : ℝ) / 2) = -(d : ℝ) by ring,
          Real.rpow_neg hR_pos.le, hRd]
      rw [hRsq]
    have hR2_pow1 : (R ^ 2 * t) ^ (-(d : ℝ) / 2 - 1) =
        ((N : ℝ) / M.vol)⁻¹ * R ^ (-2 : ℝ) * t ^ (-(d : ℝ) / 2 - 1) := by
      have h1 : (R ^ 2 * t) ^ (-(d : ℝ) / 2 - 1) =
          (R ^ 2 * t) ^ (-(d : ℝ) / 2) * (R ^ 2 * t) ^ (-1 : ℝ) := by
        rw [← Real.rpow_add (mul_pos (sq_pos_of_pos hR_pos) ht_pos), sub_eq_add_neg]
      rw [h1, hR2_pow, Real.mul_rpow (sq_nonneg R) ht_pos.le]
      have hR_m2 : (R ^ 2) ^ (-1 : ℝ) = R ^ (-2 : ℝ) := by
        rw [show (R ^ 2 : ℝ) = R ^ (2 : ℝ) by norm_cast, ← Real.rpow_mul hR_pos.le]
        norm_num
      have ht_m : t ^ (-(d : ℝ) / 2) * t ^ (-1 : ℝ) = t ^ (-(d : ℝ) / 2 - 1) := by
        rw [← Real.rpow_add ht_pos, sub_eq_add_neg]
      rw [hR_m2]
      calc ((N : ℝ) / M.vol)⁻¹ * t ^ (-(d : ℝ) / 2) * (R ^ (-2 : ℝ) * t ^ (-1 : ℝ))
          = ((N : ℝ) / M.vol)⁻¹ * R ^ (-2 : ℝ) * (t ^ (-(d : ℝ) / 2) * t ^ (-1 : ℝ)) := by ring
        _ = ((N : ℝ) / M.vol)⁻¹ * R ^ (-2 : ℝ) * t ^ (-(d : ℝ) / 2 - 1) := by rw [ht_m]
    have hasymp := hC₁_asymp (R ^ 2 * t) hR2a_ge1
    unfold gaussB
    dsimp only
    have hNV_pos : 0 < (N : ℝ) / M.vol := div_pos hNpos M.vol_pos
    have hVne : M.vol ≠ 0 := M.vol_pos.ne'
    have hdiff_eq :
        ((N : ℝ) / M.vol) * rowIntegral M.volMeasure M.basePoint (R ^ 2 * t) - t ^ (-(d : ℝ) / 2) =
        ((N : ℝ) / M.vol) *
          (rowIntegral M.volMeasure M.basePoint (R ^ 2 * t) - (R ^ 2 * t) ^ (-(d : ℝ) / 2)) := by
      rw [mul_sub, hR2_pow]
      field_simp [hNV_pos.ne', hVne]
    rw [hdiff_eq, abs_mul, abs_of_pos hNV_pos]
    have hbound1 :
        ((N : ℝ) / M.vol) *
            |rowIntegral M.volMeasure M.basePoint (R ^ 2 * t) - (R ^ 2 * t) ^ (-(d : ℝ) / 2)| ≤
          C₁_asymp * t ^ (-(d : ℝ) / 2 - 1) / R ^ 2 := by
      calc _ ≤ ((N : ℝ) / M.vol) * (C₁_asymp * (R ^ 2 * t) ^ (-(d : ℝ) / 2 - 1)) := by gcongr
        _ = ((N : ℝ) / M.vol) * (C₁_asymp * (((N : ℝ) / M.vol)⁻¹ * R ^ (-2 : ℝ) *
              t ^ (-(d : ℝ) / 2 - 1))) := by rw [hR2_pow1]
        _ = C₁_asymp * t ^ (-(d : ℝ) / 2 - 1) / R ^ 2 := by
            have hRm2 : R ^ (-2 : ℝ) = (R ^ 2)⁻¹ := by
              rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hR_pos.le,
                Real.rpow_natCast]
            rw [hRm2]
            field_simp [hNV_pos.ne', hVne, hR_pos.ne']
    have ht_mono : t ^ (-(d : ℝ) / 2 - 1) ≤ a ^ (-(d : ℝ) / 2 - 1) := by
      have hexp : -(d : ℝ) / 2 - 1 ≤ 0 := by linarith
      exact Real.rpow_le_rpow_of_nonpos ha ht.1 hexp
    have hR_sq_big : C₁_asymp * a ^ (-(d : ℝ) / 2 - 1) / η ≤ R ^ 2 := by
      have h1 : Real.sqrt (C₁_asymp * a ^ (-(d : ℝ) / 2 - 1) / η) ≤ R :=
        le_trans (le_trans (le_max_right _ _) (le_add_of_nonneg_right zero_le_one)) hR_ge
      calc C₁_asymp * a ^ (-(d : ℝ) / 2 - 1) / η
          = (Real.sqrt (C₁_asymp * a ^ (-(d : ℝ) / 2 - 1) / η)) ^ 2 :=
            (Real.sq_sqrt (by positivity)).symm
        _ ≤ R ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
    calc _ ≤ C₁_asymp * t ^ (-(d : ℝ) / 2 - 1) / R ^ 2 := hbound1
      _ ≤ C₁_asymp * a ^ (-(d : ℝ) / 2 - 1) / R ^ 2 := by gcongr
      _ ≤ η := by
          rw [div_le_iff₀ (sq_pos_of_pos hR_pos)]
          have := (div_le_iff₀ hη).mp hR_sq_big
          linarith

end SphericalCrystallization
