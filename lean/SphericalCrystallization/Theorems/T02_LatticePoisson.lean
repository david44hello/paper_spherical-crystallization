-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SphericalCrystallization.Theorems.T02_ScalarMellin

/-! # Poisson summation for the theta series of a lattice, (1.4) -/

@[expose] public section

namespace SphericalCrystallization

open scoped BigOperators Topology ENNReal Matrix Classical FourierTransform
open MeasureTheory Filter

/-! ### Multivariate Gaussian Poisson Summation for Arbitrary Unit-Covolume Lattices -/

/-- Equivalence splitting `Fin (n + 1) → α` into head `α` and tail `Fin n → α`. -/
def finSuccEquiv {α : Type*} (n : ℕ) : (Fin (n + 1) → α) ≃ α × (Fin n → α) where
  toFun k := (k 0, fun i => k i.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv k := by ext i; cases i using Fin.cases <;> rfl
  right_inv p := by ext <;> rfl

/-- For any `a > 0`, `∑_{k : ℤ} exp(-a * k^2)` is summable. -/
lemma summable_int_exp_neg_mul_sq {a : ℝ} (ha : 0 < a) :
    Summable (fun k : ℤ => Real.exp (-a * (k : ℝ) ^ 2)) := by
  have hnat : Summable (fun n : ℕ => Real.exp (-a * (n : ℝ) ^ 2)) := by
    have hgeom : Summable (fun n : ℕ => (Real.exp (-a)) ^ n) := by
      refine summable_geometric_of_lt_one (Real.exp_nonneg _) ?_
      exact Real.exp_lt_one_iff.mpr (by linarith)
    refine Summable.of_nonneg_of_le (fun _ => Real.exp_nonneg _) (fun n => ?_) hgeom
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have hnsq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
      rcases n with _ | n
      · simp
      · push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) n]
    nlinarith
  rw [summable_int_iff_summable_nat_and_neg]
  refine ⟨by simpa using hnat, ?_⟩
  refine hnat.congr fun n => ?_
  simp

/-- Multivariate Gaussian decay over `Fin n → ℤ`: `∑_k exp(-a * ∑_i (k i)^2)` is summable. -/
lemma summable_pi_int_exp_neg_mul_sum_sq :
    ∀ (n : ℕ) {a : ℝ}, 0 < a →
      Summable (fun k : Fin n → ℤ => Real.exp (-a * ∑ i : Fin n, ((k i : ℝ) ^ 2)))
  | 0, _, _ => Summable.of_finite
  | n + 1, a, ha => by
      let e := finSuccEquiv (α := ℤ) n
      rw [← e.symm.summable_iff]
      have hprod : Summable (fun p : ℤ × (Fin n → ℤ) =>
          Real.exp (-a * (p.1 : ℝ) ^ 2) *
            Real.exp (-a * ∑ i : Fin n, ((p.2 i : ℝ) ^ 2))) :=
        (summable_int_exp_neg_mul_sq ha).mul_of_nonneg
          (summable_pi_int_exp_neg_mul_sum_sq n ha)
          (fun _ => Real.exp_nonneg _) (fun _ => Real.exp_nonneg _)
      refine hprod.congr fun p => ?_
      rw [← Real.exp_add]
      congr 1
      have hsum : (∑ i : Fin (n + 1), ((e.symm p i : ℝ) ^ 2)) =
          (p.1 : ℝ) ^ 2 + ∑ i : Fin n, ((p.2 i : ℝ) ^ 2) := by
        rw [Fin.sum_univ_succ]; rfl
      rw [hsum]; ring

/-- 1D Gaussian-bounded function satisfies `isBigO (|x| ^ (-2))` at `cocompact ℝ`. -/
lemma isBigO_rpow_neg_two_of_exp_decay {f : ℝ → ℂ} {C a : ℝ} (ha : 0 < a)
    (hbd : ∀ x : ℝ, ‖f x‖ ≤ C * Real.exp (-a * x ^ 2)) :
    (fun x : ℝ => f x) =O[cocompact ℝ] fun x : ℝ => |x| ^ (-(2 : ℝ)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨max C 0 / a, ?_⟩
  have hmem : (Metric.closedBall (0 : ℝ) 1)ᶜ ∈ cocompact ℝ :=
    Filter.mem_cocompact.mpr ⟨Metric.closedBall 0 1, isCompact_closedBall 0 1, Set.Subset.rfl⟩
  filter_upwards [hmem] with x hx
  have hx1 : 1 < |x| := by
    have : ¬ dist x 0 ≤ 1 := fun h => hx h
    simpa [Real.dist_eq] using lt_of_not_ge this
  have hx0 : x ≠ 0 := by intro h; subst h; simp at hx1; linarith
  have hexp_le : Real.exp (-a * x ^ 2) ≤ 1 / (a * x ^ 2) := by
    have h1 : 1 + a * x ^ 2 ≤ Real.exp (a * x ^ 2) := by linarith [Real.add_one_le_exp (a * x ^ 2)]
    have hpos : 0 < a * x ^ 2 := by positivity
    rw [show -a * x ^ 2 = -(a * x ^ 2) by ring, Real.exp_neg, one_div]
    exact inv_anti₀ hpos (by linarith)
  have hrpow : |x| ^ (-(2 : ℝ)) = (x ^ 2)⁻¹ := by
    rw [show (-(2 : ℝ)) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (abs_nonneg x),
      Real.rpow_natCast, sq_abs]
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg x) _), hrpow]
  calc ‖f x‖ ≤ C * Real.exp (-a * x ^ 2) := hbd x
    _ ≤ max C 0 * Real.exp (-a * x ^ 2) :=
        mul_le_mul_of_nonneg_right (le_max_left C 0) (Real.exp_nonneg _)
    _ ≤ max C 0 * (1 / (a * x ^ 2)) :=
        mul_le_mul_of_nonneg_left hexp_le (le_max_right C 0)
    _ = max C 0 / a * (x ^ 2)⁻¹ := by field_simp [ha.ne', hx0]

/-- 1D Fourier transform of a shifted modulated Gaussian `x ↦ exp(-π a (x + s)^2 + 2πi w x)`:
`𝓕 g ξ = a^(-1/2) * exp(-π/a * (ξ - w)^2 + 2πi s (ξ - w))`. -/
lemma fourier_shifted_modulated_gaussian {a : ℝ} (ha : 0 < a) (s w ξ : ℝ) :
    (∫ x : ℝ, Complex.exp (-2 * Real.pi * Complex.I * (x * ξ : ℝ)) *
      Complex.exp (-(Real.pi * a : ℂ) * ((x + s : ℝ) : ℂ) ^ 2 +
        2 * Real.pi * Complex.I * (w * x : ℝ)) ∂volume) =
    ((a ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) *
      Complex.exp (-(Real.pi / a : ℂ) * ((ξ - w : ℝ) : ℂ) ^ 2 +
        2 * Real.pi * Complex.I * (s * (ξ - w) : ℝ)) := by
  have hshift := MeasureTheory.integral_add_right_eq_self (μ := (volume : Measure ℝ))
    (fun x : ℝ => Complex.exp (-2 * Real.pi * Complex.I * (x * ξ : ℝ)) *
      Complex.exp (-(Real.pi * a : ℂ) * ((x + s : ℝ) : ℂ) ^ 2 +
        2 * Real.pi * Complex.I * (w * x : ℝ))) (-s)
  rw [← hshift]
  have hrew : ∀ u : ℝ,
      Complex.exp (-2 * Real.pi * Complex.I * ((u + -s) * ξ : ℝ)) *
        Complex.exp (-(Real.pi * a : ℂ) * ((u + -s + s : ℝ) : ℂ) ^ 2 +
          2 * Real.pi * Complex.I * (w * (u + -s) : ℝ)) =
      Complex.exp (2 * Real.pi * Complex.I * (s * (ξ - w) : ℝ)) *
        (Real.fourierChar (-(u * (ξ - w))) • Complex.exp (-((Real.pi * a : ℝ) : ℂ) * (u : ℂ) ^ 2)) := by
    intro u
    simp only [Real.fourierChar_apply, Circle.smul_def, smul_eq_mul]
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1; push_cast; ring
  simp_rw [hrew]
  rw [integral_const_mul]
  have hfg :
      (∫ u : ℝ, Real.fourierChar (-(u * (ξ - w))) •
        Complex.exp (-((Real.pi * a : ℝ) : ℂ) * (u : ℂ) ^ 2) ∂volume) =
      ((a ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) *
        Complex.exp (-(Real.pi / a : ℂ) * ((ξ - w : ℝ) : ℂ) ^ 2) := by
    have h1 := congr_fun (fourier_gaussian_pi (b := (a : ℂ)) (by simpa using ha)) (ξ - w)
    rw [Real.fourier_eq] at h1
    have hpow : (1 : ℂ) / (a : ℂ) ^ ((1 : ℂ) / 2) = ((a ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) := by
      have hhalf : ((1 : ℂ) / 2) = (((1 : ℝ) / 2 : ℝ) : ℂ) := by push_cast; rfl
      rw [hhalf, ← Complex.ofReal_cpow ha.le, one_div, ← Complex.ofReal_inv,
        ← Real.rpow_neg ha.le]
      congr 2; ring
    have hexp_eq : -((Real.pi : ℂ) / (a : ℂ)) * ((ξ - w : ℝ) : ℂ) ^ 2 =
        -(Real.pi : ℂ) / (a : ℂ) * ((ξ - w : ℝ) : ℂ) ^ 2 := by ring
    rw [← hpow, hexp_eq, ← h1]
    congr 1; ext u
    congr 1
    · congr 1; simp only [RCLike.inner_apply, conj_trivial]; ring
    · congr 1; push_cast; ring
  rw [hfg]
  calc Complex.exp (2 * Real.pi * Complex.I * (s * (ξ - w) : ℝ)) *
        (((a ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) * Complex.exp (-(Real.pi / a : ℂ) * ((ξ - w : ℝ) : ℂ) ^ 2))
      = ((a ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) *
          (Complex.exp (-(Real.pi / a : ℂ) * ((ξ - w : ℝ) : ℂ) ^ 2) *
            Complex.exp (2 * Real.pi * Complex.I * (s * (ξ - w) : ℝ))) := by ring
    _ = ((a ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) *
          Complex.exp (-(Real.pi / a : ℂ) * ((ξ - w : ℝ) : ℂ) ^ 2 +
            2 * Real.pi * Complex.I * (s * (ξ - w) : ℝ)) := by rw [← Complex.exp_add]

/-- 1D Poisson summation for shifted modulated Gaussian:
`∑_{k : ℤ} exp(-π a (k + s)^2 + 2πi w k) = a^(-1/2) ∑_{m : ℤ} exp(-π/a (m - w)^2 + 2πi s (m - w))`. -/
lemma poisson_1d_gaussian {a : ℝ} (ha : 0 < a) (s w : ℝ) :
    (∑' k : ℤ, Complex.exp (-(Real.pi * a : ℂ) * (((k : ℝ) + s : ℝ) : ℂ) ^ 2 +
        2 * Real.pi * Complex.I * (w * (k : ℝ) : ℝ))) =
    ((a ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) *
      ∑' m : ℤ, Complex.exp (-(Real.pi / a : ℂ) * (((m : ℝ) - w : ℝ) : ℂ) ^ 2 +
        2 * Real.pi * Complex.I * (s * ((m : ℝ) - w) : ℝ)) := by
  let f : ℝ → ℂ := fun x =>
    Complex.exp (-(Real.pi * a : ℂ) * ((x + s : ℝ) : ℂ) ^ 2 +
      2 * Real.pi * Complex.I * (w * x : ℝ))
  have hf_cont : Continuous f := by dsimp only [f]; fun_prop
  have hF_eq : ∀ ξ : ℝ, 𝓕 f ξ =
      ((a ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) *
        Complex.exp (-(Real.pi / a : ℂ) * ((ξ - w : ℝ) : ℂ) ^ 2 +
          2 * Real.pi * Complex.I * (s * (ξ - w) : ℝ)) := by
    intro ξ
    rw [Real.fourier_eq]
    have hrew : ∀ x : ℝ, Real.fourierChar (-@inner ℝ _ _ x ξ) • f x =
        Complex.exp (-2 * Real.pi * Complex.I * (x * ξ : ℝ)) * f x := by
      intro x
      simp only [Real.fourierChar_apply, Circle.smul_def, smul_eq_mul, RCLike.inner_apply,
        conj_trivial]
      congr 2; push_cast; ring
    simp_rw [hrew]
    exact fourier_shifted_modulated_gaussian ha s w ξ
  have hf_bd : ∀ x : ℝ, ‖f x‖ ≤ Real.exp (Real.pi * a * s ^ 2) * Real.exp (-(Real.pi * a / 2) * x ^ 2) := by
    intro x
    dsimp only [f]
    rw [Complex.norm_exp]
    have hsqC : ((x + s : ℝ) : ℂ) ^ 2 = (((x + s) ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    have hre : (-(Real.pi * a : ℂ) * ((x + s : ℝ) : ℂ) ^ 2 +
        2 * Real.pi * Complex.I * (w * x : ℝ)).re = -(Real.pi * a) * (x + s) ^ 2 := by
      rw [hsqC]
      have harg : -(Real.pi * a : ℂ) * (((x + s) ^ 2 : ℝ) : ℂ) +
          2 * Real.pi * Complex.I * (w * x : ℝ) =
          ((-(Real.pi * a) * (x + s) ^ 2 : ℝ) : ℂ) + ((2 * Real.pi * (w * x) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_im]
      ring
    rw [hre, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hsq : x ^ 2 / 2 - s ^ 2 ≤ (x + s) ^ 2 := by nlinarith [sq_nonneg (x + 2 * s)]
    have hpia : 0 < Real.pi * a := mul_pos Real.pi_pos ha
    nlinarith
  have hF_bd : ∀ ξ : ℝ, ‖𝓕 f ξ‖ ≤
      (a ^ (-(1 : ℝ) / 2) * Real.exp (Real.pi / a * w ^ 2)) *
        Real.exp (-(Real.pi / (2 * a)) * ξ ^ 2) := by
    intro ξ
    rw [hF_eq ξ, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg ha.le _),
      Complex.norm_exp]
    have hre : (-(Real.pi / a : ℂ) * ((ξ - w : ℝ) : ℂ) ^ 2 +
        2 * Real.pi * Complex.I * (s * (ξ - w) : ℝ)).re = -(Real.pi / a) * (ξ - w) ^ 2 := by
      have harg : -(Real.pi / a : ℂ) * ((ξ - w : ℝ) : ℂ) ^ 2 +
          2 * Real.pi * Complex.I * (s * (ξ - w) : ℝ) =
          ((-(Real.pi / a) * (ξ - w) ^ 2 : ℝ) : ℂ) + ((2 * Real.pi * (s * (ξ - w)) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_im]
      ring
    rw [hre, mul_assoc, ← Real.exp_add]
    gcongr
    have hsq : ξ ^ 2 / 2 - w ^ 2 ≤ (ξ - w) ^ 2 := by nlinarith [sq_nonneg (ξ - 2 * w)]
    have hpia : 0 < Real.pi / a := div_pos Real.pi_pos ha
    nlinarith [show Real.pi / (2 * a) = (Real.pi / a) / 2 by ring]
  have hpois := Real.tsum_eq_tsum_fourier_of_rpow_decay hf_cont (b := 2) (by norm_num)
    (isBigO_rpow_neg_two_of_exp_decay (by positivity) hf_bd)
    (isBigO_rpow_neg_two_of_exp_decay (by positivity) hF_bd)
  have h0 : (∑' k : ℤ, f (k : ℝ)) = ∑' m : ℤ, 𝓕 f (m : ℝ) := by
    simpa [add_zero] using hpois 0
  simp_rw [hF_eq] at h0
  rw [h0, tsum_mul_left]

set_option maxHeartbeats 400000 in
/-- Exact Gaussian multivariate Poisson summation with Schur-complement induction:
for any `n`-dimensional symmetric positive-definite matrix `A` (`x ⬝ᵥ A *ᵥ x ≥ c ∑ x_i^2`)
and any shift `w : Fin n → ℝ`, `0 < A.det` and
`∑_{k : Fin n → ℤ} exp(-π ⟨k, A k⟩ + 2πi ⟨w, k⟩) = (det A)^(-1/2) ∑_{m : Fin n → ℤ} exp(-π ⟨m - w, A⁻¹ (m - w)⟩)`. -/
lemma multivariate_gaussian_poisson :
    ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (w : Fin n → ℝ) (c : ℝ),
      A.IsSymm → 0 < c → (∀ x : Fin n → ℝ, c * ∑ i, (x i) ^ 2 ≤ dotProduct x (A.mulVec x)) →
      0 < A.det ∧
      (∑' k : Fin n → ℤ,
        Complex.exp (-(Real.pi : ℂ) * (dotProduct (fun i => (k i : ℝ)) (A.mulVec (fun i => (k i : ℝ))) : ℝ) +
          2 * Real.pi * Complex.I * (dotProduct w (fun i => (k i : ℝ)) : ℝ))) =
      (((A.det) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) *
        ∑' m : Fin n → ℤ,
          Complex.exp (-(Real.pi : ℂ) *
            (dotProduct ((fun i => (m i : ℝ)) - w) (A⁻¹.mulVec ((fun i => (m i : ℝ)) - w)) : ℝ))
  | 0, A, w, _, _, _, _ => by
      refine ⟨by simp [Matrix.det_fin_zero], ?_⟩
      rw [tsum_fintype, tsum_fintype]
      simp [Matrix.det_fin_zero, dotProduct]
  | n + 1, A, w, c, hsymm, hc, hpd => by
      let a : ℝ := A 0 0
      let b : Fin n → ℝ := fun i => A i.succ 0
      let D : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => A i.succ j.succ
      let S : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => D i j - a⁻¹ * (b i * b j)
      have ha : 0 < a := by
        let e0 : Fin (n + 1) → ℝ := Pi.single (0 : Fin (n + 1)) (1 : ℝ)
        have h0 := hpd e0
        have hdot : dotProduct e0 (A.mulVec e0) = a := by
          simp [e0, a, dotProduct, Matrix.mulVec, Pi.single_apply]
        have hsum : (∑ i : Fin (n + 1), (e0 i) ^ 2) = 1 := by
          simp [e0, Pi.single_apply]
        rw [hsum, mul_one, hdot] at h0
        linarith
      have hS_symm : S.IsSymm := by
        ext i j
        have hAij : A j.succ i.succ = A i.succ j.succ := by
          simpa [Matrix.IsSymm] using congr_fun (congr_fun hsymm i.succ) j.succ
        simp only [Matrix.transpose_apply, S, D, Matrix.of_apply, hAij]
        ring
      have hquad_split : ∀ (x₀ : ℝ) (y : Fin n → ℝ),
          dotProduct (Fin.cons x₀ y) (A.mulVec (Fin.cons x₀ y)) =
            a * (x₀ + a⁻¹ * dotProduct b y) ^ 2 + dotProduct y (S.mulVec y) := by
        intro x₀ y
        have hA0 : ∀ i : Fin n, A 0 i.succ = b i := fun i => by
          simpa [Matrix.IsSymm, b] using congr_fun (congr_fun hsymm i.succ) 0
        have hlhs : dotProduct (Fin.cons x₀ y) (A.mulVec (Fin.cons x₀ y)) =
            a * x₀ ^ 2 + 2 * x₀ * dotProduct b y + dotProduct y (D.mulVec y) := by
          simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
          simp_rw [hA0]
          have h1 : ∑ i : Fin n, y i * (A i.succ 0 * x₀ + ∑ j : Fin n, A i.succ j.succ * y j) =
              x₀ * (∑ i : Fin n, b i * y i) + ∑ i : Fin n, y i * ∑ j : Fin n, D i j * y j := by
            simp only [mul_add, Finset.sum_add_distrib, b, D, Matrix.of_apply]
            congr 1
            rw [Finset.mul_sum]; congr 1; ext i; ring
          have h2 : x₀ * (a * x₀ + ∑ i : Fin n, b i * y i) =
              a * x₀ ^ 2 + x₀ * ∑ i : Fin n, b i * y i := by ring
          dsimp only [a] at h2 ⊢
          linarith
        have hS_quad : dotProduct y (S.mulVec y) =
            dotProduct y (D.mulVec y) - a⁻¹ * (dotProduct b y) ^ 2 := by
          simp only [dotProduct, Matrix.mulVec, S, Matrix.of_apply]
          have hrew : ∀ i : Fin n,
              y i * ∑ j : Fin n, (D i j - a⁻¹ * (b i * b j)) * y j =
                y i * (∑ j : Fin n, D i j * y j) - a⁻¹ * (b i * y i) * (∑ j : Fin n, b j * y j) := by
            intro i
            simp only [sub_mul, Finset.sum_sub_distrib, mul_sub]
            congr 1
            rw [Finset.mul_sum, Finset.mul_sum]
            congr 1; ext j; ring
          simp_rw [hrew, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
          ring
        rw [hlhs, hS_quad]
        field_simp [ha.ne']
        ring
      have hS_pd : ∀ y : Fin n → ℝ, c * ∑ i, (y i) ^ 2 ≤ dotProduct y (S.mulVec y) := by
        intro y
        let x₀ : ℝ := -(a⁻¹ * dotProduct b y)
        have h1 := hpd (Fin.cons x₀ y)
        have h2 := hquad_split x₀ y
        have hzero : x₀ + a⁻¹ * dotProduct b y = 0 := by dsimp only [x₀]; ring
        rw [hzero, sq, mul_zero, mul_zero, zero_add] at h2
        have hsum : (∑ i : Fin (n + 1), (Fin.cons x₀ y i) ^ 2) = x₀ ^ 2 + ∑ i : Fin n, (y i) ^ 2 := by
          rw [Fin.sum_univ_succ]; simp
        rw [hsum, h2] at h1
        nlinarith [sq_nonneg x₀]
      have hdet_schur : A.det = a * S.det := by
        let U' : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
          Matrix.of fun i j =>
            Fin.cases
              (Fin.cases (1 : ℝ) (fun j' => -(a⁻¹ * b j')) j)
              (fun i' => Fin.cases (0 : ℝ) (fun j' => if i' = j' then 1 else 0) j)
              i
        have hU'_tri : U'.BlockTriangular id := by
          intro i j hij
          cases i using Fin.cases with
          | zero => exact absurd hij (not_lt_of_ge (Fin.zero_le j))
          | succ i' =>
            cases j using Fin.cases with
            | zero => simp [U']
            | succ j' =>
              have hne : i' ≠ j' := by intro h; subst h; exact lt_irrefl _ hij
              simp [U', hne]
        have hU'_det : U'.det = 1 := by
          rw [Matrix.det_of_isUpperTriangular hU'_tri, Fin.prod_univ_succ]
          simp [U']
        have hAU'_row0_0 : (A * U') 0 0 = a := by
          simp [Matrix.mul_apply, Fin.sum_univ_succ, U', a]
        have hAU'_row0_succ : ∀ j' : Fin n, (A * U') 0 j'.succ = 0 := by
          intro j'
          simp only [Matrix.mul_apply, Fin.sum_univ_succ, U', Matrix.of_apply,
            Fin.cases_zero, Fin.cases_succ]
          have hA0j : A 0 j'.succ = b j' := by
            simpa [Matrix.IsSymm, b] using congr_fun (congr_fun hsymm j'.succ) 0
          have hsum : (∑ k : Fin n, A 0 k.succ * if k = j' then (1 : ℝ) else 0) = b j' := by
            simp [hA0j]
          rw [hsum]
          have ha_ne : A 0 0 ≠ 0 := ha.ne'
          dsimp only [a]
          field_simp [ha_ne]
          ring
        have hAU'_sub : (A * U').submatrix Fin.succ Fin.succ = S := by
          ext i' j'
          simp only [Matrix.submatrix_apply, Matrix.mul_apply, Fin.sum_univ_succ, U',
            Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, S, D, b]
          have hsum : (∑ k : Fin n, A i'.succ k.succ * if k = j' then (1 : ℝ) else 0) =
              A i'.succ j'.succ := by simp
          rw [hsum]; ring
        have hdet_AU : (A * U').det = a * S.det := by
          rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
          have hrest : ∑ j' : Fin n,
              (-1 : ℝ) ^ (j'.succ : ℕ) * (A * U') 0 j'.succ *
                ((A * U').submatrix Fin.succ j'.succ.succAbove).det = 0 := by
            apply Finset.sum_eq_zero
            intro j' _
            rw [hAU'_row0_succ j', mul_zero, zero_mul]
          rw [hrest, add_zero, hAU'_row0_0]
          simp only [Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero, hAU'_sub]
        rw [← mul_one A.det, ← hU'_det, ← Matrix.det_mul, hdet_AU]
      -- `0 < S.det` is the induction hypothesis.
      have hS_det_pos : 0 < S.det := (multivariate_gaussian_poisson n S 0 c hS_symm hc hS_pd).1
      have hS_det_ne : S.det ≠ 0 := hS_det_pos.ne'
      have hA_det_pos : 0 < A.det := by rw [hdet_schur]; exact mul_pos ha hS_det_pos
      have hA_det_ne : A.det ≠ 0 := hA_det_pos.ne'
      refine ⟨hA_det_pos, ?_⟩
      -- Inverse Schur-complement quadratic form identity
      have hinv_quad : ∀ (u₀ : ℝ) (v : Fin n → ℝ),
          dotProduct (Fin.cons u₀ v) (A⁻¹.mulVec (Fin.cons u₀ v)) =
            a⁻¹ * u₀ ^ 2 +
            dotProduct (v - (a⁻¹ * u₀) • b) (S⁻¹.mulVec (v - (a⁻¹ * u₀) • b)) := by
        intro u₀ v
        let z' : Fin n → ℝ := S⁻¹.mulVec (v - (a⁻¹ * u₀) • b)
        let z₀ : ℝ := a⁻¹ * (u₀ - dotProduct b z')
        have hSz' : S.mulVec z' = v - (a⁻¹ * u₀) • b := by
          dsimp only [z']
          rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hS_det_ne),
            Matrix.one_mulVec]
        have hAz : A.mulVec (Fin.cons z₀ z') = Fin.cons u₀ v := by
          ext i
          cases i using Fin.cases with
          | zero =>
            simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
            have hA0 : ∀ j : Fin n, A 0 j.succ = b j := fun j => by
              simpa [Matrix.IsSymm, b] using congr_fun (congr_fun hsymm j.succ) 0
            simp_rw [hA0]
            have ha_ne : A 0 0 ≠ 0 := ha.ne'
            dsimp only [z₀, a, dotProduct]
            field_simp [ha_ne]
            ring
          | succ i' =>
            have hSrow := congr_fun hSz' i'
            simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
              S, D, Matrix.of_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hSrow ⊢
            have h1 : ∑ j : Fin n, (A i'.succ j.succ - a⁻¹ * (b i' * b j)) * z' j =
                (∑ j : Fin n, A i'.succ j.succ * z' j) - a⁻¹ * b i' * (∑ j : Fin n, b j * z' j) := by
              simp only [sub_mul, Finset.sum_sub_distrib]
              congr 1; rw [Finset.mul_sum]; congr 1; ext j; ring
            rw [h1] at hSrow
            dsimp only [z₀, b, dotProduct] at hSrow ⊢
            have h2 : A i'.succ 0 * (a⁻¹ * (u₀ - ∑ x : Fin n, A x.succ 0 * z' x)) =
                a⁻¹ * u₀ * A i'.succ 0 - a⁻¹ * A i'.succ 0 * (∑ x : Fin n, A x.succ 0 * z' x) := by ring
            linarith
        have hAinv_eq : A⁻¹.mulVec (Fin.cons u₀ v) = Fin.cons z₀ z' := by
          rw [← hAz, Matrix.mulVec_mulVec,
            Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hA_det_ne), Matrix.one_mulVec]
        rw [hAinv_eq]
        simp only [dotProduct, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
          Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        dsimp only [z₀, z', dotProduct]
        have hsub : ∑ x : Fin n, (v x - a⁻¹ * u₀ * b x) * S⁻¹.mulVec (v - (a⁻¹ * u₀) • b) x =
            (∑ x : Fin n, v x * S⁻¹.mulVec (v - (a⁻¹ * u₀) • b) x) -
            a⁻¹ * u₀ * ∑ x : Fin n, b x * S⁻¹.mulVec (v - (a⁻¹ * u₀) • b) x := by
          simp only [sub_mul, Finset.sum_sub_distrib]
          congr 1; rw [Finset.mul_sum]; congr 1; ext x; ring
        rw [hsub]; ring
      let eZ := finSuccEquiv (α := ℤ) n
      let w₀ : ℝ := w 0
      let w' : Fin n → ℝ := fun i => w i.succ
      have hw_cons : Fin.cons w₀ w' = w := by
        ext i; cases i using Fin.cases <;> rfl
      have hsum_lhs : Summable (fun k : Fin (n + 1) → ℤ =>
          Complex.exp (-(Real.pi : ℂ) *
            (dotProduct (fun i => (k i : ℝ)) (A.mulVec (fun i => (k i : ℝ))) : ℝ) +
            2 * Real.pi * Complex.I * (dotProduct w (fun i => (k i : ℝ)) : ℝ))) := by
        refine Summable.of_norm_bounded (summable_pi_int_exp_neg_mul_sum_sq (n + 1) (mul_pos Real.pi_pos hc)) fun k => ?_
        rw [Complex.norm_exp]
        have hre : (-(Real.pi : ℂ) *
            (dotProduct (fun i => (k i : ℝ)) (A.mulVec (fun i => (k i : ℝ))) : ℝ) +
            2 * Real.pi * Complex.I * (dotProduct w (fun i => (k i : ℝ)) : ℝ)).re =
            -Real.pi * dotProduct (fun i => (k i : ℝ)) (A.mulVec (fun i => (k i : ℝ))) := by
          simp [Complex.mul_re, Complex.I_re, Complex.I_im]
        rw [hre]
        apply Real.exp_le_exp.mpr
        have h1 := hpd (fun i => (k i : ℝ))
        nlinarith [Real.pi_pos]
      have hlhs_iter :
          (∑' k : Fin (n + 1) → ℤ,
            Complex.exp (-(Real.pi : ℂ) *
              (dotProduct (fun i => (k i : ℝ)) (A.mulVec (fun i => (k i : ℝ))) : ℝ) +
              2 * Real.pi * Complex.I * (dotProduct w (fun i => (k i : ℝ)) : ℝ))) =
          ∑' k' : Fin n → ℤ,
            Complex.exp (-(Real.pi : ℂ) *
              (dotProduct (fun i => (k' i : ℝ)) (S.mulVec (fun i => (k' i : ℝ))) : ℝ) +
              2 * Real.pi * Complex.I * (dotProduct w' (fun i => (k' i : ℝ)) : ℝ)) *
            ∑' k₀ : ℤ,
              Complex.exp (-(Real.pi * a : ℂ) *
                (((k₀ : ℝ) + a⁻¹ * dotProduct b (fun i => (k' i : ℝ)) : ℝ) : ℂ) ^ 2 +
                2 * Real.pi * Complex.I * (w₀ * (k₀ : ℝ) : ℝ)) := by
        have hsum_prod : Summable (fun p : ℤ × (Fin n → ℤ) =>
            Complex.exp (-(Real.pi : ℂ) *
              (dotProduct (fun i => (eZ.symm p i : ℝ)) (A.mulVec (fun i => (eZ.symm p i : ℝ))) : ℝ) +
              2 * Real.pi * Complex.I * (dotProduct w (fun i => (eZ.symm p i : ℝ)) : ℝ))) :=
          (eZ.symm.summable_iff).mpr hsum_lhs
        have hsum_prod' : Summable (fun p : (Fin n → ℤ) × ℤ =>
            Complex.exp (-(Real.pi : ℂ) *
              (dotProduct (fun i => (eZ.symm (p.2, p.1) i : ℝ)) (A.mulVec (fun i => (eZ.symm (p.2, p.1) i : ℝ))) : ℝ) +
              2 * Real.pi * Complex.I * (dotProduct w (fun i => (eZ.symm (p.2, p.1) i : ℝ)) : ℝ))) :=
          ((Equiv.prodComm (Fin n → ℤ) ℤ).summable_iff).mpr hsum_prod
        rw [← eZ.symm.tsum_eq, ← (Equiv.prodComm (Fin n → ℤ) ℤ).tsum_eq]
        have hswap_eq :
            (∑' c : (Fin n → ℤ) × ℤ,
              Complex.exp (-(Real.pi : ℂ) *
                (dotProduct (fun i => (eZ.symm ((Equiv.prodComm (Fin n → ℤ) ℤ) c) i : ℝ))
                  (A.mulVec (fun i => (eZ.symm ((Equiv.prodComm (Fin n → ℤ) ℤ) c) i : ℝ))) : ℝ) +
                2 * Real.pi * Complex.I *
                  (dotProduct w (fun i => (eZ.symm ((Equiv.prodComm (Fin n → ℤ) ℤ) c) i : ℝ)) : ℝ))) =
            ∑' p : (Fin n → ℤ) × ℤ,
              Complex.exp (-(Real.pi : ℂ) *
                (dotProduct (fun i => (eZ.symm (p.2, p.1) i : ℝ))
                  (A.mulVec (fun i => (eZ.symm (p.2, p.1) i : ℝ))) : ℝ) +
                2 * Real.pi * Complex.I *
                  (dotProduct w (fun i => (eZ.symm (p.2, p.1) i : ℝ)) : ℝ)) := rfl
        rw [hswap_eq, hsum_prod'.tsum_prod' (fun k' => hsum_prod'.comp_injective fun _ _ h => (Prod.mk.inj h).2)]
        congr 1; ext k'
        rw [← tsum_mul_left]
        congr 1; ext k₀
        have hcons : (fun i : Fin (n + 1) => (eZ.symm (k₀, k') i : ℝ)) =
            Fin.cons (k₀ : ℝ) (fun i => (k' i : ℝ)) := by
          ext i; cases i using Fin.cases <;> rfl
        rw [hcons, hquad_split, ← hw_cons]
        have hdw : dotProduct (Fin.cons w₀ w') (Fin.cons (k₀ : ℝ) (fun i => (k' i : ℝ))) =
            w₀ * (k₀ : ℝ) + dotProduct w' (fun i => (k' i : ℝ)) := by
          simp [dotProduct, Fin.sum_univ_succ]
        rw [hdw, ← Complex.exp_add]
        congr 1; push_cast; ring
      have hstep1 : ∀ k' : Fin n → ℤ,
          Complex.exp (-(Real.pi : ℂ) *
            (dotProduct (fun i => (k' i : ℝ)) (S.mulVec (fun i => (k' i : ℝ))) : ℝ) +
            2 * Real.pi * Complex.I * (dotProduct w' (fun i => (k' i : ℝ)) : ℝ)) *
          (∑' k₀ : ℤ,
            Complex.exp (-(Real.pi * a : ℂ) *
              (((k₀ : ℝ) + a⁻¹ * dotProduct b (fun i => (k' i : ℝ)) : ℝ) : ℂ) ^ 2 +
              2 * Real.pi * Complex.I * (w₀ * (k₀ : ℝ) : ℝ))) =
          ((a ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) *
            ∑' m₀ : ℤ,
              Complex.exp (-(Real.pi / a : ℂ) * (((m₀ : ℝ) - w₀ : ℝ) : ℂ) ^ 2) *
              Complex.exp (-(Real.pi : ℂ) *
                (dotProduct (fun i => (k' i : ℝ)) (S.mulVec (fun i => (k' i : ℝ))) : ℝ) +
                2 * Real.pi * Complex.I *
                  (dotProduct (w' + (a⁻¹ * ((m₀ : ℝ) - w₀)) • b) (fun i => (k' i : ℝ)) : ℝ)) := by
        intro k'
        rw [poisson_1d_gaussian ha (a⁻¹ * dotProduct b (fun i => (k' i : ℝ))) w₀]
        rw [← mul_assoc, mul_comm _ (((a ^ (-(1 : ℝ) / 2) : ℝ) : ℂ)), mul_assoc, ← tsum_mul_left]
        congr 1; congr 1; ext m₀
        rw [← Complex.exp_add, ← Complex.exp_add]
        congr 1
        have hdot : dotProduct (w' + (a⁻¹ * ((m₀ : ℝ) - w₀)) • b) (fun i => (k' i : ℝ)) =
            dotProduct w' (fun i => (k' i : ℝ)) +
            a⁻¹ * ((m₀ : ℝ) - w₀) * dotProduct b (fun i => (k' i : ℝ)) := by
          simp only [dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
            Finset.sum_add_distrib]
          congr 1; rw [Finset.mul_sum]; congr 1; ext i; ring
        rw [hdot]; push_cast; ring
      have hsum_km : Summable (fun p : (Fin n → ℤ) × ℤ =>
          Complex.exp (-(Real.pi / a : ℂ) * (((p.2 : ℝ) - w₀ : ℝ) : ℂ) ^ 2) *
          Complex.exp (-(Real.pi : ℂ) *
            (dotProduct (fun i => (p.1 i : ℝ)) (S.mulVec (fun i => (p.1 i : ℝ))) : ℝ) +
            2 * Real.pi * Complex.I *
              (dotProduct (w' + (a⁻¹ * ((p.2 : ℝ) - w₀)) • b) (fun i => (p.1 i : ℝ)) : ℝ))) := by
        have hbd_prod : Summable (fun p : (Fin n → ℤ) × ℤ =>
            Real.exp (Real.pi / a * w₀ ^ 2) *
              (Real.exp (-(Real.pi * c) * ∑ i : Fin n, ((p.1 i : ℝ) ^ 2)) *
               Real.exp (-(Real.pi / (2 * a)) * (p.2 : ℝ) ^ 2))) :=
          ((summable_pi_int_exp_neg_mul_sum_sq n (mul_pos Real.pi_pos hc)).mul_of_nonneg
            (summable_int_exp_neg_mul_sq (by positivity))
            (fun _ => Real.exp_nonneg _) (fun _ => Real.exp_nonneg _)).mul_left _
        refine Summable.of_norm_bounded hbd_prod fun p => ?_
        rw [norm_mul, Complex.norm_exp, Complex.norm_exp]
        have hre1 : (-(Real.pi / a : ℂ) * (((p.2 : ℝ) - w₀ : ℝ) : ℂ) ^ 2).re =
            -(Real.pi / a) * ((p.2 : ℝ) - w₀) ^ 2 := by
          simp [Complex.mul_re, sq]
        have hre2 : (-(Real.pi : ℂ) *
            (dotProduct (fun i => (p.1 i : ℝ)) (S.mulVec (fun i => (p.1 i : ℝ))) : ℝ) +
            2 * Real.pi * Complex.I *
              (dotProduct (w' + (a⁻¹ * ((p.2 : ℝ) - w₀)) • b) (fun i => (p.1 i : ℝ)) : ℝ)).re =
            -Real.pi * dotProduct (fun i => (p.1 i : ℝ)) (S.mulVec (fun i => (p.1 i : ℝ))) := by
          simp [Complex.mul_re, Complex.I_re, Complex.I_im]
        rw [hre1, hre2]
        have h1 : Real.exp (-(Real.pi / a) * ((p.2 : ℝ) - w₀) ^ 2) ≤
            Real.exp (Real.pi / a * w₀ ^ 2) * Real.exp (-(Real.pi / (2 * a)) * (p.2 : ℝ) ^ 2) := by
          rw [← Real.exp_add]
          apply Real.exp_le_exp.mpr
          have hsq : (p.2 : ℝ) ^ 2 / 2 - w₀ ^ 2 ≤ ((p.2 : ℝ) - w₀) ^ 2 := by
            nlinarith [sq_nonneg ((p.2 : ℝ) - 2 * w₀)]
          have hpia : 0 < Real.pi / a := div_pos Real.pi_pos ha
          nlinarith [show Real.pi / (2 * a) = (Real.pi / a) / 2 by ring]
        have h2 : Real.exp (-Real.pi * dotProduct (fun i => (p.1 i : ℝ)) (S.mulVec (fun i => (p.1 i : ℝ)))) ≤
            Real.exp (-(Real.pi * c) * ∑ i : Fin n, ((p.1 i : ℝ) ^ 2)) := by
          apply Real.exp_le_exp.mpr
          have hpdS := hS_pd (fun i => (p.1 i : ℝ))
          nlinarith [Real.pi_pos]
        calc Real.exp (-(Real.pi / a) * ((p.2 : ℝ) - w₀) ^ 2) *
              Real.exp (-Real.pi * dotProduct (fun i => (p.1 i : ℝ)) (S.mulVec (fun i => (p.1 i : ℝ))))
            ≤ (Real.exp (Real.pi / a * w₀ ^ 2) * Real.exp (-(Real.pi / (2 * a)) * (p.2 : ℝ) ^ 2)) *
              Real.exp (-(Real.pi * c) * ∑ i : Fin n, ((p.1 i : ℝ) ^ 2)) :=
              mul_le_mul h1 h2 (Real.exp_nonneg _) (by positivity)
          _ = Real.exp (Real.pi / a * w₀ ^ 2) *
                (Real.exp (-(Real.pi * c) * ∑ i : Fin n, ((p.1 i : ℝ) ^ 2)) *
                 Real.exp (-(Real.pi / (2 * a)) * (p.2 : ℝ) ^ 2)) := by ring
      have hsum_km' : Summable (fun p : ℤ × (Fin n → ℤ) =>
          Complex.exp (-(Real.pi / a : ℂ) * (((p.1 : ℝ) - w₀ : ℝ) : ℂ) ^ 2) *
          Complex.exp (-(Real.pi : ℂ) *
            (dotProduct (fun i => (p.2 i : ℝ)) (S.mulVec (fun i => (p.2 i : ℝ))) : ℝ) +
            2 * Real.pi * Complex.I *
              (dotProduct (w' + (a⁻¹ * ((p.1 : ℝ) - w₀)) • b) (fun i => (p.2 i : ℝ)) : ℝ))) :=
        ((Equiv.prodComm ℤ (Fin n → ℤ)).summable_iff).mpr hsum_km
      rw [hlhs_iter]
      simp_rw [hstep1]
      rw [tsum_mul_left, ← hsum_km.tsum_prod' (fun k' => hsum_km.comp_injective fun _ _ h => (Prod.mk.inj h).2),
        ← (Equiv.prodComm ℤ (Fin n → ℤ)).tsum_eq]
      simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
      rw [hsum_km'.tsum_prod' (fun m₀ => hsum_km'.comp_injective fun _ _ h => (Prod.mk.inj h).2)]
      have hIH_slice : ∀ m₀ : ℤ,
          (∑' k' : Fin n → ℤ,
            Complex.exp (-(Real.pi / a : ℂ) * (((m₀ : ℝ) - w₀ : ℝ) : ℂ) ^ 2) *
            Complex.exp (-(Real.pi : ℂ) *
              (dotProduct (fun i => (k' i : ℝ)) (S.mulVec (fun i => (k' i : ℝ))) : ℝ) +
              2 * Real.pi * Complex.I *
                (dotProduct (w' + (a⁻¹ * ((m₀ : ℝ) - w₀)) • b) (fun i => (k' i : ℝ)) : ℝ))) =
          (((S.det) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) *
            ∑' m' : Fin n → ℤ,
              Complex.exp (-(Real.pi : ℂ) *
                (dotProduct (Fin.cons ((m₀ : ℝ) - w₀) ((fun i => (m' i : ℝ)) - w'))
                  (A⁻¹.mulVec (Fin.cons ((m₀ : ℝ) - w₀) ((fun i => (m' i : ℝ)) - w'))) : ℝ)) := by
        intro m₀
        rw [tsum_mul_left]
        rw [(multivariate_gaussian_poisson n S (w' + (a⁻¹ * ((m₀ : ℝ) - w₀)) • b) c hS_symm hc hS_pd).2]
        rw [← mul_assoc, mul_comm _ (((S.det) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ), mul_assoc, ← tsum_mul_left]
        congr 1; congr 1; ext m'
        rw [hinv_quad ((m₀ : ℝ) - w₀) ((fun i => (m' i : ℝ)) - w')]
        have hsub_eq : (fun i : Fin n => (m' i : ℝ)) - (w' + (a⁻¹ * ((m₀ : ℝ) - w₀)) • b) =
            ((fun i : Fin n => (m' i : ℝ)) - w') - (a⁻¹ * ((m₀ : ℝ) - w₀)) • b := by
          ext i; simp [sub_add_eq_sub_sub]
        rw [hsub_eq, ← Complex.exp_add]
        congr 1; push_cast; ring
      simp_rw [hIH_slice]
      rw [tsum_mul_left, ← mul_assoc]
      have hpref :
          ((a ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) * (((S.det) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) =
            (((A.det) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, hdet_schur, Real.mul_rpow ha.le hS_det_pos.le]
      rw [hpref]
      congr 1
      -- `A⁻¹` is positive definite because `A` is.
      have hAinv_pd : ∃ c' : ℝ, 0 < c' ∧ ∀ x : Fin (n + 1) → ℝ,
          c' * ∑ i, (x i) ^ 2 ≤ dotProduct x (A⁻¹.mulVec x) := by
        let sph : Set (Euc (n + 1)) := Metric.sphere 0 1
        have hsph_comp : IsCompact sph := isCompact_sphere 0 1
        have hsph_ne : sph.Nonempty := ⟨EuclideanSpace.single 0 1, by simp [sph]⟩
        let qf : Euc (n + 1) → ℝ := fun x => dotProduct x.ofLp (A⁻¹.mulVec x.ofLp)
        have hqf_cont : Continuous qf := by dsimp only [qf, dotProduct, Matrix.mulVec]; fun_prop
        obtain ⟨x₀, hx₀, hmin⟩ := hsph_comp.exists_isMinOn hsph_ne hqf_cont.continuousOn
        have hAinv_quad : ∀ x : Fin (n + 1) → ℝ,
            dotProduct x (A⁻¹.mulVec x) = dotProduct (A⁻¹.mulVec x) (A.mulVec (A⁻¹.mulVec x)) := by
          intro x
          have hAx : A.mulVec (A⁻¹.mulVec x) = x := by
            rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hA_det_ne),
              Matrix.one_mulVec]
          rw [hAx, dotProduct_comm]
        have hx₀_ne : A⁻¹.mulVec x₀.ofLp ≠ 0 := by
          intro h0
          have hx0 : x₀.ofLp = 0 := by
            calc x₀.ofLp = (A * A⁻¹).mulVec x₀.ofLp := by
                  rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hA_det_ne), Matrix.one_mulVec]
              _ = A.mulVec (A⁻¹.mulVec x₀.ofLp) := (Matrix.mulVec_mulVec _ _ _).symm
              _ = 0 := by rw [h0, Matrix.mulVec_zero]
          have hnorm1 : ‖x₀‖ = 1 := by simpa [sph] using hx₀
          have : x₀ = 0 := PiLp.ext fun i => congr_fun hx0 i
          rw [this, norm_zero] at hnorm1; norm_num at hnorm1
        have hc'_pos : 0 < qf x₀ := by
          dsimp only [qf]
          rw [hAinv_quad]
          obtain ⟨i, hi⟩ := Function.ne_iff.mp hx₀_ne
          have hsum_pos : 0 < ∑ j : Fin (n + 1), (A⁻¹.mulVec x₀.ofLp j) ^ 2 :=
            lt_of_lt_of_le (sq_pos_of_ne_zero hi)
              (Finset.single_le_sum (fun j _ => sq_nonneg _) (Finset.mem_univ i))
          exact lt_of_lt_of_le (mul_pos hc hsum_pos) (hpd _)
        refine ⟨qf x₀, hc'_pos, fun x => ?_⟩
        by_cases hx0 : x = 0
        · subst hx0; simp [dotProduct]
        · let v : Euc (n + 1) := (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm x
          have hv_ne : v ≠ 0 := fun h => hx0 (congr_arg WithLp.ofLp h)
          have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
          let u : Euc (n + 1) := ‖v‖⁻¹ • v
          have hu_mem : u ∈ sph := by simp [sph, u, norm_smul, inv_mul_cancel₀ hvn.ne']
          have hle : qf x₀ ≤ qf u := hmin hu_mem
          have hqu : qf u = (‖v‖ ^ 2)⁻¹ * dotProduct x (A⁻¹.mulVec x) := by
            have hu_app : ∀ i, u.ofLp i = ‖v‖⁻¹ * x i := fun i => rfl
            dsimp only [qf, dotProduct, Matrix.mulVec]
            simp_rw [hu_app]
            simp only [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            ring
          have hv_sq : ‖v‖ ^ 2 = ∑ i : Fin (n + 1), (x i) ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq]; simp [v]
          rw [hqu, le_inv_mul_iff₀ (sq_pos_of_pos hvn), hv_sq] at hle
          linarith
      obtain ⟨c', hc', hAinv_pd'⟩ := hAinv_pd
      have hsum_rhs : Summable (fun m : Fin (n + 1) → ℤ =>
          Complex.exp (-(Real.pi : ℂ) *
            (dotProduct ((fun i => (m i : ℝ)) - w) (A⁻¹.mulVec ((fun i => (m i : ℝ)) - w)) : ℝ))) := by
        have hbd_rhs : Summable (fun m : Fin (n + 1) → ℤ =>
            Real.exp (Real.pi * c' * ∑ i : Fin (n + 1), (w i) ^ 2) *
              Real.exp (-(Real.pi * c' / 2) * ∑ i : Fin (n + 1), ((m i : ℝ) ^ 2))) :=
          (summable_pi_int_exp_neg_mul_sum_sq (n + 1) (by positivity)).mul_left _
        refine Summable.of_norm_bounded hbd_rhs fun m => ?_
        rw [Complex.norm_exp]
        have hre : (-(Real.pi : ℂ) *
            (dotProduct ((fun i => (m i : ℝ)) - w) (A⁻¹.mulVec ((fun i => (m i : ℝ)) - w)) : ℝ)).re =
            -Real.pi * dotProduct ((fun i => (m i : ℝ)) - w) (A⁻¹.mulVec ((fun i => (m i : ℝ)) - w)) := by
          simp [Complex.mul_re]
        rw [hre, ← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have h1 := hAinv_pd' ((fun i => (m i : ℝ)) - w)
        dsimp only [Pi.sub_apply] at h1
        have hsq : ∑ i : Fin (n + 1), ((m i : ℝ) ^ 2 / 2 - (w i) ^ 2) ≤
            ∑ i : Fin (n + 1), ((m i : ℝ) - w i) ^ 2 :=
          Finset.sum_le_sum fun i _ => by nlinarith [sq_nonneg ((m i : ℝ) - 2 * w i)]
        rw [Finset.sum_sub_distrib, ← Finset.sum_div] at hsq
        have hpic : 0 < Real.pi * c' := mul_pos Real.pi_pos hc'
        have hmul1 : Real.pi * c' * ((∑ i : Fin (n + 1), (m i : ℝ) ^ 2) / 2 - ∑ i : Fin (n + 1), (w i) ^ 2) ≤
            Real.pi * c' * ∑ i : Fin (n + 1), ((m i : ℝ) - w i) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq hpic.le
        have hmul2 : Real.pi * (c' * ∑ i : Fin (n + 1), ((m i : ℝ) - w i) ^ 2) ≤
            Real.pi * dotProduct ((fun i => (m i : ℝ)) - w) (A⁻¹.mulVec ((fun i => (m i : ℝ)) - w)) :=
          mul_le_mul_of_nonneg_left h1 Real.pi_pos.le
        linarith
      have hsum_rhs_prod : Summable (fun p : ℤ × (Fin n → ℤ) =>
          Complex.exp (-(Real.pi : ℂ) *
            (dotProduct ((fun i => (eZ.symm p i : ℝ)) - w)
              (A⁻¹.mulVec ((fun i => (eZ.symm p i : ℝ)) - w)) : ℝ))) :=
        (eZ.symm.summable_iff).mpr hsum_rhs
      rw [← eZ.symm.tsum_eq,
        hsum_rhs_prod.tsum_prod' (fun m₀ => hsum_rhs_prod.comp_injective fun _ _ h => (Prod.mk.inj h).2)]
      congr 1; ext m₀; congr 1; ext m'
      have hcons_m : (fun i : Fin (n + 1) => (eZ.symm (m₀, m') i : ℝ)) - w =
          Fin.cons ((m₀ : ℝ) - w₀) ((fun i => (m' i : ℝ)) - w') := by
        ext i; cases i using Fin.cases <;> rfl
      rw [hcons_m]

/-- Exact Gaussian Poisson summation for EVERY `UnitLattice d` (`t > 0`):
`Λ.thetaSeries t = t^(-d/2) * Λ.dual.thetaSeries t⁻¹`. -/
theorem unitLattice_theta_poisson {d : ℕ} (Λ : UnitLattice d) {t : ℝ} (ht : 0 < t) :
    Λ.thetaSeries t = t ^ (-(d : ℝ) / 2) * Λ.dual.thetaSeries t⁻¹ := by
  let B : Matrix (Fin d) (Fin d) ℝ := Λ.basis
  let A : Matrix (Fin d) (Fin d) ℝ := t • (Bᵀ * B)
  have hB_det_ne : B.det ≠ 0 := by
    intro h0; have := Λ.det_abs_one; simp [B, h0] at this
  have hA_symm : A.IsSymm := by
    ext i j
    simp [A, Matrix.mul_apply, mul_comm]
  have hB_pd : ∃ c : ℝ, 0 < c ∧ ∀ x : Fin d → ℝ, c * ∑ i, (x i) ^ 2 ≤ dotProduct x (A.mulVec x) := by
    let sph : Set (Euc d) := Metric.sphere 0 1
    by_cases hd0 : d = 0
    · subst hd0; exact ⟨1, zero_lt_one, fun _ => by simp [dotProduct]⟩
    have hsph_comp : IsCompact sph := isCompact_sphere 0 1
    have hsph_ne : sph.Nonempty := ⟨EuclideanSpace.single ⟨0, Nat.pos_of_ne_zero hd0⟩ 1, by simp [sph]⟩
    let qf : Euc d → ℝ := fun x => dotProduct x.ofLp (A.mulVec x.ofLp)
    have hqf_cont : Continuous qf := by dsimp only [qf, dotProduct, Matrix.mulVec]; fun_prop
    obtain ⟨x₀, hx₀, hmin⟩ := hsph_comp.exists_isMinOn hsph_ne hqf_cont.continuousOn
    have hdot_norm : ∀ x : Fin d → ℝ,
        dotProduct x (A.mulVec x) = t * ∑ i : Fin d, (B.mulVec x i) ^ 2 := by
      intro x
      simp only [A, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      congr 1
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      simp only [dotProduct, sq]
    have hx₀_ne : B.mulVec x₀.ofLp ≠ 0 := by
      intro h0
      have hx0 : x₀.ofLp = 0 := by
        calc x₀.ofLp = (B⁻¹ * B).mulVec x₀.ofLp := by
              rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hB_det_ne), Matrix.one_mulVec]
          _ = B⁻¹.mulVec (B.mulVec x₀.ofLp) := (Matrix.mulVec_mulVec _ _ _).symm
          _ = 0 := by rw [h0, Matrix.mulVec_zero]
      have hnorm1 : ‖x₀‖ = 1 := by simpa [sph] using hx₀
      have : x₀ = 0 := by ext i; exact congr_fun hx0 i
      rw [this, norm_zero] at hnorm1; norm_num at hnorm1
    have hc_pos : 0 < qf x₀ := by
      dsimp only [qf]; rw [hdot_norm]
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hx₀_ne
      exact mul_pos ht (lt_of_lt_of_le (sq_pos_of_ne_zero hi)
        (Finset.single_le_sum (fun j _ => sq_nonneg _) (Finset.mem_univ i)))
    refine ⟨qf x₀, hc_pos, fun x => ?_⟩
    by_cases hx0 : x = 0
    · subst hx0; simp [dotProduct]
    · let v : Euc d := (EuclideanSpace.equiv (Fin d) ℝ).symm x
      have hv_ne : v ≠ 0 := fun h => hx0 (congr_arg WithLp.ofLp h)
      have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
      let u : Euc d := ‖v‖⁻¹ • v
      have hu_mem : u ∈ sph := by simp [sph, u, norm_smul, inv_mul_cancel₀ hvn.ne']
      have hle : qf x₀ ≤ qf u := hmin hu_mem
      have hqu : qf u = (‖v‖ ^ 2)⁻¹ * dotProduct x (A.mulVec x) := by
        have hu_app : ∀ i, u.ofLp i = ‖v‖⁻¹ * x i := fun i => rfl
        dsimp only [qf, dotProduct, Matrix.mulVec]
        simp_rw [hu_app]
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        ring
      have hv_sq : ‖v‖ ^ 2 = ∑ i : Fin d, (x i) ^ 2 := by rw [EuclideanSpace.norm_sq_eq]; simp [v]
      rw [hqu, le_inv_mul_iff₀ (sq_pos_of_pos hvn), hv_sq] at hle
      linarith
  obtain ⟨c, hc, hpd⟩ := hB_pd
  have hpois := (multivariate_gaussian_poisson d A 0 c hA_symm hc hpd).2
  have hA_det : A.det = t ^ d := by
    dsimp only [A]
    rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_mul, Matrix.det_transpose]
    have hsq : B.det * B.det = 1 := by
      have h1 : |B.det| = 1 := Λ.det_abs_one
      nlinarith [sq_abs B.det]
    rw [hsq, mul_one]
  have hA_inv : A⁻¹ = t⁻¹ • (B⁻¹ * (B⁻¹)ᵀ) := by
    have hmul : A * (t⁻¹ • (B⁻¹ * (B⁻¹)ᵀ)) = 1 := by
      dsimp only [A]
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
      have hBt : Bᵀ * (B⁻¹)ᵀ = 1 := by
        rw [← Matrix.transpose_mul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hB_det_ne),
          Matrix.transpose_one]
      calc (Bᵀ * B) * (B⁻¹ * (B⁻¹)ᵀ) = Bᵀ * ((B * B⁻¹) * (B⁻¹)ᵀ) := by simp [Matrix.mul_assoc]
        _ = Bᵀ * (1 * (B⁻¹)ᵀ) := by rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hB_det_ne)]
        _ = 1 := by rw [Matrix.one_mul, hBt]
    exact Matrix.inv_eq_right_inv hmul
  have hnorm_B : ∀ n : Fin d → ℤ,
      dotProduct (fun i => (n i : ℝ)) (A.mulVec (fun i => (n i : ℝ))) = t * ‖Λ.point n‖ ^ 2 := by
    intro n
    dsimp only [A, UnitLattice.point, B]
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, EuclideanSpace.norm_sq_eq]
    simp [dotProduct, sq]
  have hnorm_dual : ∀ m : Fin d → ℤ,
      dotProduct ((fun i => (m i : ℝ)) - 0) (A⁻¹.mulVec ((fun i => (m i : ℝ)) - 0)) =
        t⁻¹ * ‖Λ.dual.point m‖ ^ 2 := by
    intro m
    rw [sub_zero, hA_inv]
    dsimp only [UnitLattice.dual, UnitLattice.point, B]
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec]
    have hvec : (fun i => (m i : ℝ)) ᵥ* Λ.basis⁻¹ = (Λ.basis⁻¹)ᵀ.mulVec (fun i => (m i : ℝ)) :=
      (Matrix.mulVec_transpose (Λ.basis⁻¹) (fun i => (m i : ℝ))).symm
    rw [hvec, EuclideanSpace.norm_sq_eq]
    simp [dotProduct, sq]
  have hcast : ((Λ.thetaSeries t : ℝ) : ℂ) =
      ((t ^ (-(d : ℝ) / 2) * Λ.dual.thetaSeries t⁻¹ : ℝ) : ℂ) := by
    have hlhs : ((Λ.thetaSeries t : ℝ) : ℂ) =
        ∑' k : Fin d → ℤ,
          Complex.exp (-(Real.pi : ℂ) *
            (dotProduct (fun i => (k i : ℝ)) (A.mulVec (fun i => (k i : ℝ))) : ℝ) +
            2 * Real.pi * Complex.I * (dotProduct (0 : Fin d → ℝ) (fun i => (k i : ℝ)) : ℝ)) := by
      unfold UnitLattice.thetaSeries
      rw [Complex.ofReal_tsum]
      congr 1; ext k
      rw [hnorm_B k, zero_dotProduct, Complex.ofReal_zero, mul_zero, add_zero, Complex.ofReal_exp]
      congr 1; push_cast; ring
    have hrhs : ((t ^ (-(d : ℝ) / 2) * Λ.dual.thetaSeries t⁻¹ : ℝ) : ℂ) =
        (((A.det) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) *
          ∑' m : Fin d → ℤ,
            Complex.exp (-(Real.pi : ℂ) *
              (dotProduct ((fun i => (m i : ℝ)) - 0) (A⁻¹.mulVec ((fun i => (m i : ℝ)) - 0)) : ℝ)) := by
      unfold UnitLattice.thetaSeries
      rw [Complex.ofReal_mul, Complex.ofReal_tsum]
      congr 1
      · rw [hA_det, ← Real.rpow_natCast, ← Real.rpow_mul ht.le]
        congr 2; ring
      · congr 1; ext m
        rw [hnorm_dual m, Complex.ofReal_exp]
        congr 1; push_cast; ring
    rw [hlhs, hrhs, hpois]
  exact Complex.ofReal_injective hcast

end SphericalCrystallization
