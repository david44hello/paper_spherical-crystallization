-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SphericalCrystallization.Core.Basic
public import SphericalCrystallization.External.EisensteinZeta
import SphericalCrystallization.Lattice.ZetaContinuation
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Tactic

/-! # The Epstein zeta function of the triangular lattice

`Z(s) = 6 (√3 / 2)^(s/2) ζ(s/2) L(s/2, χ₋₃)` for every real `s ≠ 2`. -/

public section

namespace SphericalCrystallization

open MeasureTheory Filter Set
open scoped Topology
open QuadraticAlgebra (EisensteinInt)
open Papers.arxiv_2510_24271 (zeta3Sum zeta3 L3 chi3)

theorem norm_sq_triangularLattice_point (n : Fin 2 → ℤ) :
    ‖triangularLattice.point n‖ ^ 2 =
      hexMinDist ^ 2 * ((n 0 : ℝ) ^ 2 + (n 0 : ℝ) * (n 1 : ℝ) + (n 1 : ℝ) ^ 2) := by
  have hap : ∀ (f : Fin 2 → ℝ) (i : Fin 2), ((EuclideanSpace.equiv (Fin 2) ℝ).symm f).ofLp i = f i :=
    fun _ _ => rfl
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [UnitLattice.point, triangularLattice, triangularBasis,
    hap, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  have h00 : (!![hexMinDist, hexMinDist / 2; 0, hexMinDist * Real.sqrt 3 / 2] :
      Matrix (Fin 2) (Fin 2) ℝ) 0 0 = hexMinDist := rfl
  have h01 : (!![hexMinDist, hexMinDist / 2; 0, hexMinDist * Real.sqrt 3 / 2] :
      Matrix (Fin 2) (Fin 2) ℝ) 0 1 = hexMinDist / 2 := rfl
  have h10 : (!![hexMinDist, hexMinDist / 2; 0, hexMinDist * Real.sqrt 3 / 2] :
      Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0 := rfl
  have h11 : (!![hexMinDist, hexMinDist / 2; 0, hexMinDist * Real.sqrt 3 / 2] :
      Matrix (Fin 2) (Fin 2) ℝ) 1 1 = hexMinDist * Real.sqrt 3 / 2 := rfl
  rw [h00, h01, h10, h11]
  have hsq3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  linear_combination (hexMinDist ^ 2 * (n 1 : ℝ) ^ 2 / 4) * hsq3

private theorem hexMinDist_sq : hexMinDist ^ 2 = 2 / Real.sqrt 3 :=
  Real.sq_sqrt (by positivity)

/-- The lattice points as Eisenstein integers. -/
private def eisEquiv : (Fin 2 → ℤ) ≃ EisensteinInt where
  toFun n := ⟨n 0, n 1⟩
  invFun z := ![z.re, z.im]
  left_inv n := by ext i; fin_cases i <;> rfl
  right_inv z := rfl

private theorem eisEquiv_eq_zero_iff (n : Fin 2 → ℤ) : eisEquiv n = 0 ↔ n = 0 := by
  have h0 : eisEquiv 0 = 0 := rfl
  rw [← h0, eisEquiv.apply_eq_iff_eq]

private theorem natNorm_eisEquiv (n : Fin 2 → ℤ) :
    ((EisensteinInt.natNorm (eisEquiv n) : ℕ) : ℝ) =
      (n 0 : ℝ) ^ 2 + (n 0 : ℝ) * (n 1 : ℝ) + (n 1 : ℝ) ^ 2 := by
  have h1 : ((EisensteinInt.natNorm (eisEquiv n) : ℕ) : ℤ) = (n 0) ^ 2 + n 0 * n 1 + (n 1) ^ 2 := by
    rw [EisensteinInt.coe_natNorm, EisensteinInt.norm_eq]; rfl
  exact_mod_cast congrArg (fun k : ℤ => (k : ℝ)) h1

private theorem norm_rpow_eq (n : Fin 2 → ℤ) (hn : n ≠ 0) (s : ℝ) :
    ‖triangularLattice.point n‖ ^ (-s) =
      (Real.sqrt 3 / 2) ^ (s / 2) * ((EisensteinInt.natNorm (eisEquiv n) : ℕ) : ℝ) ^ (-(s / 2)) := by
  have hN : (0 : ℝ) < ((EisensteinInt.natNorm (eisEquiv n) : ℕ) : ℝ) := by
    have h1 : EisensteinInt.natNorm (eisEquiv n) ≠ 0 := fun h =>
      hn ((eisEquiv_eq_zero_iff n).mp (EisensteinInt.natNorm_eq_zero_iff.mp h))
    exact_mod_cast Nat.pos_of_ne_zero h1
  have h3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h1 : ‖triangularLattice.point n‖ ^ (-s) = (‖triangularLattice.point n‖ ^ 2) ^ (-(s / 2)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
    congr 1; push_cast; ring
  rw [h1, norm_sq_triangularLattice_point, ← natNorm_eisEquiv, hexMinDist_sq,
    Real.mul_rpow (by positivity) hN.le]
  congr 1
  rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div]

private theorem direct_eq {s : ℝ} (hs : 2 < s) :
    (triangularLattice.epsteinZetaDirect s : ℂ) =
      (((Real.sqrt 3 / 2) ^ (s / 2) : ℝ) : ℂ) * zeta3 ((s : ℂ) / 2) := by
  have hre : 1 < ((s : ℂ) / 2).re := by
    have : ((s : ℂ) / 2).re = s / 2 := by
      rw [show (s : ℂ) / 2 = ((s / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re]
    rw [this]; linarith
  rw [← Papers.arxiv_2510_24271.zeta3Sum_eq_zeta3 hre, Papers.arxiv_2510_24271.zeta3Sum_apply]
  have h1 : (∑' z : {z : EisensteinInt // z ≠ 0}, ((z.1.natNorm : ℕ) : ℂ) ^ (-((s : ℂ) / 2))) =
      ∑' z : EisensteinInt, ({z : EisensteinInt | z ≠ 0}).indicator
        (fun z => ((z.natNorm : ℕ) : ℂ) ^ (-((s : ℂ) / 2))) z :=
    tsum_subtype {z : EisensteinInt | z ≠ 0} (fun z => ((z.natNorm : ℕ) : ℂ) ^ (-((s : ℂ) / 2)))
  rw [h1, ← eisEquiv.tsum_eq, ← tsum_mul_left, UnitLattice.epsteinZetaDirect, Complex.ofReal_tsum]
  refine tsum_congr fun n => ?_
  by_cases hn : n = 0
  · have h0 : eisEquiv n ∉ {z : EisensteinInt | z ≠ 0} := fun h => h ((eisEquiv_eq_zero_iff n).mpr hn)
    rw [if_pos hn, indicator_of_notMem h0, mul_zero, Complex.ofReal_zero]
  · have h0 : eisEquiv n ∈ {z : EisensteinInt | z ≠ 0} := fun h => hn ((eisEquiv_eq_zero_iff n).mp h)
    rw [if_neg hn, indicator_of_mem h0, norm_rpow_eq n hn, Complex.ofReal_mul,
      Complex.ofReal_cpow (Nat.cast_nonneg _)]
    push_cast
    rfl

/-- The right side of the formula as a function of a complex variable. -/
@[expose] noncomputable def hexZeta (s : ℂ) : ℂ :=
  ((Real.sqrt 3 / 2 : ℝ) : ℂ) ^ (s / 2) * (6 * riemannZeta (s / 2) * L3 (s / 2))

theorem differentiable_L3 : Differentiable ℂ L3 := by
  have h : chi3 ≠ 1 := by
    intro h
    have h1 := congrArg (fun χ : DirichletCharacter ℂ 3 => χ 2) h
    have h2 : IsUnit (2 : ZMod 3) := by decide
    simp only [Papers.arxiv_2510_24271.chi3_two, MulChar.one_apply h2] at h1
    norm_num at h1
  have h1 := DirichletCharacter.differentiable_LFunction h
  have h2 : L3 = DirichletCharacter.LFunction chi3 := funext Papers.arxiv_2510_24271.L3_apply
  rw [h2]; exact h1

private theorem hexZeta_differentiableOn : DifferentiableOn ℂ hexZeta {(2 : ℂ)}ᶜ := by
  intro s hs
  have hs' : s / 2 ≠ 1 := fun h => hs (by
    show s = 2
    linear_combination 2 * h)
  have hhalf : DifferentiableAt ℂ (fun s : ℂ => s / 2) s := by fun_prop
  have h3 : ((Real.sqrt 3 / 2 : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero]; positivity
  have h1 : DifferentiableAt ℂ (fun s : ℂ => ((Real.sqrt 3 / 2 : ℝ) : ℂ) ^ (s / 2)) s :=
    hhalf.const_cpow (Or.inl h3)
  have h2 : DifferentiableAt ℂ (fun s : ℂ => riemannZeta (s / 2)) s :=
    DifferentiableAt.comp (g := riemannZeta) s (differentiableAt_riemannZeta hs') hhalf
  have h4 : DifferentiableAt ℂ (fun s : ℂ => L3 (s / 2)) s :=
    DifferentiableAt.comp (g := L3) s (differentiable_L3 _) hhalf
  exact (h1.mul ((h2.const_mul 6).mul h4)).differentiableWithinAt

/-- **The Epstein zeta function of the triangular lattice**, for every real `s ≠ 2`. -/
theorem epsteinZeta_triangularLattice {s : ℝ} (hs : s ≠ 2) :
    (triangularLattice.epsteinZeta s : ℂ) = hexZeta s := by
  obtain ⟨Z, hZ, hZd, hZr⟩ := epsteinZeta_continuation le_rfl triangularLattice
  rw [Nat.cast_ofNat] at hZ
  have hopen : IsOpen ({(2 : ℂ)}ᶜ : Set ℂ) := isOpen_compl_singleton
  have hconn : IsPreconnected ({(2 : ℂ)}ᶜ : Set ℂ) :=
    (isConnected_compl_singleton_of_one_lt_rank (by simp) 2).isPreconnected
  have hfreq : ∃ᶠ z in 𝓝[≠] (3 : ℂ), Z z = hexZeta z := by
    have ht : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[≠] 3) (𝓝[≠] (3 : ℂ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have h1 := (Complex.continuous_ofReal.tendsto 3).mono_left (nhdsWithin_le_nhds (s := {3}ᶜ))
        rwa [Complex.ofReal_ofNat] at h1
      · filter_upwards [self_mem_nhdsWithin] with x hx h
        exact hx (by
          have h2 : (x : ℂ) = ((3 : ℝ) : ℂ) := by rw [Complex.ofReal_ofNat]; exact h
          exact Complex.ofReal_injective h2)
    refine ht.frequently (Eventually.frequently ?_)
    have h3 : ∀ᶠ x : ℝ in 𝓝[≠] 3, 2 < x := nhdsWithin_le_nhds (lt_mem_nhds (by norm_num))
    filter_upwards [h3] with x hx
    rw [hZd x (by exact_mod_cast hx), direct_eq hx, hexZeta, Papers.arxiv_2510_24271.zeta3_apply,
      Complex.ofReal_cpow (by positivity)]
    push_cast
    rfl
  have heq := (hZ.analyticOnNhd hopen).eqOn_of_preconnected_of_frequently_eq
    (hexZeta_differentiableOn.analyticOnNhd hopen) hconn (z₀ := 3) (by
      show (3 : ℂ) ≠ 2
      norm_num) hfreq
  rw [← hZr s (by exact_mod_cast hs)]
  refine heq ?_
  show (s : ℂ) ≠ 2
  exact_mod_cast hs

end SphericalCrystallization
