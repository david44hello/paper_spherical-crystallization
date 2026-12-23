-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SphericalCrystallization.Core.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
import SphericalCrystallization.Theorems.T02_LatticePoisson
import SphericalCrystallization.Theorems.T02_MellinEpstein
import Mathlib.NumberTheory.LSeries.AbstractFuncEq
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-! # The function `epsteinZeta` is the analytic continuation of the Epstein zeta function -/

public section

namespace SphericalCrystallization

open MeasureTheory Filter Asymptotics Set
open scoped Topology

private lemma theta_locallyIntegrableOn {d : ℕ} (Λ : UnitLattice d) :
    LocallyIntegrableOn (fun x : ℝ => (Λ.thetaSeries x : ℂ)) (Ioi 0) :=
  (Complex.continuous_ofReal.comp_continuousOn (unitLattice_theta_continuousOn Λ)).locallyIntegrableOn
    measurableSet_Ioi

private lemma theta_sub_one_isBigO {d : ℕ} (Λ : UnitLattice d) (r : ℝ) :
    (fun x : ℝ => (Λ.thetaSeries x : ℂ) - 1) =O[atTop] (fun x : ℝ => x ^ r) := by
  obtain ⟨C, α, hC, hα, hdec⟩ := unitLattice_theta_sub_one_exp_decay Λ
  refine IsBigO.trans (g := fun x : ℝ => Real.exp (-α * x)) (IsBigO.of_bound C ?_)
    (isLittleO_exp_neg_mul_rpow_atTop hα r).isBigO
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
  have h0 := unitLattice_theta_sub_one_nonneg Λ (lt_of_lt_of_le one_pos ht)
  have h1 : (Λ.thetaSeries t : ℂ) - 1 = ((Λ.thetaSeries t - 1 : ℝ) : ℂ) := by push_cast; rfl
  rw [h1, Complex.norm_real, Real.norm_of_nonneg h0, Real.norm_of_nonneg (Real.exp_nonneg _)]
  exact hdec t ht

/-- The theta series of a lattice and of its dual lattice are related by Poisson summation. -/
private noncomputable def thetaPair {d : ℕ} (hd : 2 ≤ d) (Λ : UnitLattice d) : WeakFEPair ℂ where
  f x := (Λ.thetaSeries x : ℂ)
  g x := (Λ.dual.thetaSeries x : ℂ)
  k := (d : ℝ) / 2
  ε := 1
  f₀ := 1
  g₀ := 1
  hf_int := theta_locallyIntegrableOn Λ
  hg_int := theta_locallyIntegrableOn Λ.dual
  hk := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  hε := one_ne_zero
  h_feq x hx := by
    have hx0 : 0 < x := hx
    have h' : Λ.thetaSeries (1 / x) = x ^ ((d : ℝ) / 2) * Λ.dual.thetaSeries x := by
      rw [unitLattice_theta_poisson Λ (one_div_pos.mpr hx0), neg_div, one_div, inv_inv,
        Real.inv_rpow hx0.le, Real.rpow_neg hx0.le, inv_inv]
    show ((Λ.thetaSeries (1 / x) : ℝ) : ℂ) = _
    rw [h', Complex.ofReal_mul, one_mul, smul_eq_mul]
  hf_top := theta_sub_one_isBigO Λ
  hg_top := theta_sub_one_isBigO Λ.dual

private lemma thetaPair_Λ₀ {d : ℕ} (hd : 2 ≤ d) (Λ : UnitLattice d) (q : ℝ) :
    (thetaPair hd Λ).Λ₀ (q : ℂ) = ((∫ t in Ioi (1 : ℝ),
        ((Λ.thetaSeries t - 1) * t ^ (q - 1) +
         (Λ.dual.thetaSeries t - 1) * t ^ ((d : ℝ) / 2 - q - 1)) : ℝ) : ℂ) := by
  obtain ⟨A, hAdef⟩ : ∃ A : ℝ → ℝ, A = fun t => (Λ.thetaSeries t - 1) * t ^ (q - 1) := ⟨_, rfl⟩
  obtain ⟨B, hBdef⟩ : ∃ B : ℝ → ℝ,
    B = fun t => t ^ (q - 1) * (t ^ (-(d : ℝ) / 2) * (Λ.dual.thetaSeries t⁻¹ - 1)) := ⟨_, rfl⟩
  have hA : IntegrableOn A (Ioi 1) := by
    rw [hAdef]; exact unitLattice_theta_rpow_integrableOn Λ (q - 1)
  have hD := unitLattice_theta_rpow_integrableOn Λ.dual ((d : ℝ) / 2 - q - 1)
  obtain ⟨hB, hBeq⟩ := unitLattice_theta_inv_integral Λ q
  rw [← hBdef] at hB hBeq
  have hB' : IntegrableOn B (Ioo 0 1) := hB.mono_set Ioo_subset_Ioc_self
  have hpt : ∀ t ∈ Ioi (0 : ℝ), (t : ℂ) ^ ((q : ℂ) - 1) • (thetaPair hd Λ).f_modif t =
      (((Ioi 1).indicator A t + (Ioo 0 1).indicator B t : ℝ) : ℂ) := by
    intro t ht
    have ht0 : 0 < t := ht
    have hpow : (t : ℂ) ^ ((q : ℂ) - 1) = ((t ^ (q - 1) : ℝ) : ℂ) := by
      rw [Complex.ofReal_cpow ht0.le, Complex.ofReal_sub, Complex.ofReal_one]
    have hf : (thetaPair hd Λ).f_modif t =
        (Ioi 1).indicator (fun x => (Λ.thetaSeries x : ℂ) - 1) t +
        (Ioo 0 1).indicator (fun x => (Λ.thetaSeries x : ℂ) -
          ((1 : ℂ) * ((x ^ (-((d : ℝ) / 2)) : ℝ) : ℂ)) • (1 : ℂ)) t := rfl
    rw [hpow, hf]
    rcases lt_trichotomy t 1 with h | h | h
    · have h1 : t ∉ Ioi (1 : ℝ) := not_lt.mpr h.le
      have h2 : t ∈ Ioo (0 : ℝ) 1 := ⟨ht0, h⟩
      rw [indicator_of_notMem h1, indicator_of_mem h2, indicator_of_notMem h1, indicator_of_mem h2,
        hBdef, unitLattice_theta_poisson Λ ht0, neg_div]
      simp only [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_add,
        Complex.ofReal_zero, smul_eq_mul]
      ring
    · have h1 : t ∉ Ioi (1 : ℝ) := not_lt.mpr h.le
      have h2 : t ∉ Ioo (0 : ℝ) 1 := fun hh => absurd hh.2 (not_lt.mpr h.ge)
      rw [indicator_of_notMem h1, indicator_of_notMem h2, indicator_of_notMem h1,
        indicator_of_notMem h2]
      simp
    · have h1 : t ∈ Ioi (1 : ℝ) := h
      have h2 : t ∉ Ioo (0 : ℝ) 1 := fun hh => absurd hh.2 (not_lt.mpr h.le)
      rw [indicator_of_mem h1, indicator_of_notMem h2, indicator_of_mem h1, indicator_of_notMem h2,
        hAdef]
      simp only [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_add,
        Complex.ofReal_zero, smul_eq_mul]
      ring
  have hs1 : Ioi (0 : ℝ) ∩ Ioi 1 = Ioi 1 := inter_eq_right.mpr (Ioi_subset_Ioi zero_le_one)
  have hs2 : Ioi (0 : ℝ) ∩ Ioo 0 1 = Ioo 0 1 := inter_eq_right.mpr Ioo_subset_Ioi_self
  have hi1 : IntegrableOn ((Ioi (1 : ℝ)).indicator A) (Ioi 0) :=
    ((integrable_indicator_iff measurableSet_Ioi).mpr hA).integrableOn
  have hi2 : IntegrableOn ((Ioo (0 : ℝ) 1).indicator B) (Ioi 0) :=
    ((integrable_indicator_iff measurableSet_Ioo).mpr hB').integrableOn
  have hstep : (thetaPair hd Λ).Λ₀ (q : ℂ) =
      ∫ t in Ioi (0 : ℝ), (((Ioi 1).indicator A t + (Ioo 0 1).indicator B t : ℝ) : ℂ) :=
    setIntegral_congr_fun measurableSet_Ioi hpt
  rw [hstep, integral_complex_ofReal, integral_add hi1 hi2, setIntegral_indicator measurableSet_Ioi,
    setIntegral_indicator measurableSet_Ioo, hs1, hs2, ← integral_Ioc_eq_integral_Ioo, hBeq,
    ← integral_add hA hD, hAdef]

/-- The analytic continuation, written with the entire functions `Λ₀` and `1 / Γ`. -/
private noncomputable def zetaExt {d : ℕ} (hd : 2 ≤ d) (Λ : UnitLattice d) (s : ℂ) : ℂ :=
  (Real.pi : ℂ) ^ (s / 2) * ((thetaPair hd Λ).Λ₀ (s / 2) * (Complex.Gamma (s / 2))⁻¹ -
    (Complex.Gamma (s / 2 + 1))⁻¹ - (Complex.Gamma (s / 2))⁻¹ * ((d : ℂ) / 2 - s / 2)⁻¹)

private lemma zetaExt_differentiableOn {d : ℕ} (hd : 2 ≤ d) (Λ : UnitLattice d) :
    DifferentiableOn ℂ (zetaExt hd Λ) {(d : ℂ)}ᶜ := by
  intro s hs
  have hs' : (d : ℂ) / 2 - s / 2 ≠ 0 := by
    intro h
    apply hs
    show s = d
    linear_combination -2 * h
  have hhalf : Differentiable ℂ fun s : ℂ => s / 2 := by fun_prop
  have hhalf1 : Differentiable ℂ fun s : ℂ => s / 2 + 1 := by fun_prop
  have h1 : DifferentiableAt ℂ (fun s : ℂ => (Real.pi : ℂ) ^ (s / 2)) s :=
    (hhalf s).const_cpow (Or.inl (by exact_mod_cast Real.pi_ne_zero))
  have h2 : DifferentiableAt ℂ (fun s : ℂ => (thetaPair hd Λ).Λ₀ (s / 2)) s :=
    ((thetaPair hd Λ).differentiable_Λ₀.comp hhalf) s
  have h3 : DifferentiableAt ℂ (fun s : ℂ => (Complex.Gamma (s / 2))⁻¹) s :=
    (Differentiable.comp (g := fun s : ℂ => (Complex.Gamma s)⁻¹) Complex.differentiable_one_div_Gamma hhalf) s
  have h4 : DifferentiableAt ℂ (fun s : ℂ => (Complex.Gamma (s / 2 + 1))⁻¹) s :=
    (Differentiable.comp (g := fun s : ℂ => (Complex.Gamma s)⁻¹) Complex.differentiable_one_div_Gamma hhalf1) s
  have h5 : DifferentiableAt ℂ (fun s : ℂ => ((d : ℂ) / 2 - s / 2)⁻¹) s :=
    DifferentiableAt.inv (by fun_prop) hs'
  exact (h1.mul (((h2.mul h3).sub h4).sub (h3.mul h5))).differentiableWithinAt

private lemma zetaExt_ofReal {d : ℕ} (hd : 2 ≤ d) (Λ : UnitLattice d) {s : ℝ} (_hs : s ≠ d) :
    zetaExt hd Λ s = (Λ.epsteinZeta s : ℂ) := by
  by_cases hs0 : s = 0
  · subst hs0
    have h1 : Λ.epsteinZeta 0 = -1 := by
      unfold UnitLattice.epsteinZeta; rw [if_pos rfl]
    rw [h1]
    unfold zetaExt
    simp [Complex.Gamma_zero, Complex.Gamma_one]
  · have hq0 : ((s / 2 : ℝ) : ℂ) ≠ 0 := by
      rw [Complex.ofReal_ne_zero]; exact div_ne_zero hs0 two_ne_zero
    have hcast : (s : ℂ) / 2 = ((s / 2 : ℝ) : ℂ) := by push_cast; rfl
    have hdcast : (d : ℂ) / 2 = (((d : ℝ) / 2 : ℝ) : ℂ) := by push_cast; rfl
    have h1 : Λ.epsteinZeta s = Real.pi ^ (s / 2) / Real.Gamma (s / 2) *
        (-(1 / (s / 2)) + 1 / (s / 2 - (d : ℝ) / 2) + ∫ t in Ioi (1 : ℝ),
          ((Λ.thetaSeries t - 1) * t ^ (s / 2 - 1) +
            (Λ.dual.thetaSeries t - 1) * t ^ ((d : ℝ) / 2 - s / 2 - 1))) := by
      unfold UnitLattice.epsteinZeta; rw [if_neg hs0]; rfl
    have hneg : (s / 2 - (d : ℝ) / 2)⁻¹ = -((d : ℝ) / 2 - s / 2)⁻¹ := by rw [← inv_neg, neg_sub]
    rw [h1, one_div (s / 2 - (d : ℝ) / 2), hneg]
    unfold zetaExt
    rw [hcast, thetaPair_Λ₀, Complex.Gamma_add_one _ hq0, Complex.Gamma_ofReal, hdcast,
      ← Complex.ofReal_cpow Real.pi_pos.le]
    generalize (∫ t in Ioi (1 : ℝ), ((Λ.thetaSeries t - 1) * t ^ (s / 2 - 1) +
            (Λ.dual.thetaSeries t - 1) * t ^ ((d : ℝ) / 2 - s / 2 - 1))) = I
    generalize Real.Gamma (s / 2) = G
    generalize Real.pi ^ (s / 2) = Q
    generalize s / 2 = q
    generalize (d : ℝ) / 2 = p
    norm_cast
    rw [mul_inv]
    ring

/-- The integral in the definition of `epsteinZeta` converges for every real `s`. -/
theorem integrableOn_epsteinZeta {d : ℕ} (Λ : UnitLattice d) (s : ℝ) :
    IntegrableOn (fun t : ℝ => (Λ.thetaSeries t - 1) * t ^ (s / 2 - 1) +
      (Λ.dual.thetaSeries t - 1) * t ^ ((d : ℝ) / 2 - s / 2 - 1)) (Set.Ioi 1) :=
  (unitLattice_theta_rpow_integrableOn Λ _).add (unitLattice_theta_rpow_integrableOn Λ.dual _)

/-- The sum of the powers `‖v‖^(-s)` over the nonzero lattice vectors converges for `s > d`. -/
theorem summable_epsteinZetaDirect {d : ℕ} (hd : 2 ≤ d) (Λ : UnitLattice d) {s : ℝ} (hs : (d : ℝ) < s) :
    Summable fun n : Fin d → ℤ => if n = 0 then 0 else ‖Λ.point n‖ ^ (-s) := by
  by_contra hns
  have hzero : Λ.epsteinZetaDirect s = 0 := tsum_eq_zero_of_not_summable hns
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hs0 : 0 < s := hd0.trans hs
  rw [← epsteinZeta_eq_direct Λ hd hs, UnitLattice.epsteinZeta, ite_eq_right hs0.ne'] at hzero
  have hK : 0 < mellinK (s / 2) := div_pos (Real.rpow_pos_of_pos Real.pi_pos _) (Real.Gamma_pos_of_pos (by linarith))
  have hint : 0 ≤ ∫ t in Set.Ioi (1 : ℝ), ((Λ.thetaSeries t - 1) * t ^ (s / 2 - 1) +
      (Λ.dual.thetaSeries t - 1) * t ^ ((d : ℝ) / 2 - s / 2 - 1)) := by
    refine setIntegral_nonneg measurableSet_Ioi fun t ht => ?_
    have ht0 : (0 : ℝ) < t := lt_trans one_pos ht
    exact add_nonneg (mul_nonneg (unitLattice_theta_sub_one_nonneg Λ ht0) (Real.rpow_nonneg ht0.le _))
      (mul_nonneg (unitLattice_theta_sub_one_nonneg Λ.dual ht0) (Real.rpow_nonneg ht0.le _))
  have hpole : 1 / (s / 2) < 1 / (s / 2 - (d : ℝ) / 2) :=
    one_div_lt_one_div_of_lt (by linarith) (by linarith)
  exact (mul_pos hK (by linarith)).ne' hzero

/-- There is an analytic function on `ℂ` without the point `d` that agrees with the convergent sum of
`‖v‖^(-s)` over the nonzero lattice vectors for real `s > d`, and with `epsteinZeta` for all real `s ≠ d`.
Since `ℂ` without a point is connected, such a function is unique. -/
theorem epsteinZeta_continuation {d : ℕ} (hd : 2 ≤ d) (Λ : UnitLattice d) :
    ∃ Z : ℂ → ℂ, DifferentiableOn ℂ Z {(d : ℂ)}ᶜ ∧
      (∀ s : ℝ, (d : ℝ) < s → Z s = (Λ.epsteinZetaDirect s : ℂ)) ∧
      ∀ s : ℝ, s ≠ d → Z s = (Λ.epsteinZeta s : ℂ) := by
  refine ⟨zetaExt hd Λ, zetaExt_differentiableOn hd Λ, fun s hs => ?_, fun s hs => ?_⟩
  · rw [zetaExt_ofReal hd Λ hs.ne', epsteinZeta_eq_direct Λ hd hs]
  · exact zetaExt_ofReal hd Λ hs

end SphericalCrystallization
