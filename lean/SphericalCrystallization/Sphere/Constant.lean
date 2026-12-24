-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SphericalCrystallization.Manifold.Defs
public import SphericalCrystallization.Lattice.Stieltjes
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import SphericalCrystallization.Manifold.Main
import SphericalCrystallization.Manifold.SphereExample
import SphericalCrystallization.Sphere.Energy
import SphericalCrystallization.Lattice.HexagonalZeta
import SphericalCrystallization.Theorems.T02_MellinEpstein
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.Tactic

/-! # The constant `C_{2,2}(S^2)` in the energy of `N` points on the sphere at the exponent `2`, eq. (1.12) -/

@[expose] public section

namespace SphericalCrystallization

open scoped Topology ENNReal
open MeasureTheory Filter
open Papers.arxiv_2510_24271 (L3)

/-- The poles at `s = d` cancel. -/
private theorem exists_tendsto_energy {d m : ℕ} {M : Set (Euc m)} (hd : 2 ≤ d) (hs : IsSmoothSubmanifold d M)
    (hh : IsExtrinsicallyHomogeneous M) (hc : IsCompact M) (hne : M.Nonempty) (Λ : UnitLattice d) :
    ∃ C : ℝ, Tendsto (fun s : ℝ => contRieszEnergy (surfaceProb d M) s +
        surfaceArea d M ^ (-s / (d : ℝ)) * Λ.epsteinZeta s) (𝓝[<] (d : ℝ)) (𝓝 C) := by
  obtain ⟨𝔾, Φ, H, hcar, hvol, hv, -, -, -, -⟩ := exists_homogeneousManifold (by omega) hs hh hc hne
  subst hcar
  have h1 := pole_cancellation_tendsto H Λ hd
  rw [H.probMeasure_eq hvol, hv] at h1
  exact ⟨_, h1⟩

/-- `β = 1 / (2√3 π)`. -/
private noncomputable def beta : ℝ := (2 * Real.sqrt 3 * Real.pi)⁻¹

private theorem beta_pos : 0 < beta := by unfold beta; positivity

private theorem six_mul_beta : 6 * beta = Real.sqrt 3 / Real.pi := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h0 : Real.sqrt 3 ≠ 0 := by positivity
  have hpi := Real.pi_ne_zero
  unfold beta
  rw [mul_inv_eq_iff_eq_mul₀ (by positivity)]
  field_simp
  linarith

/-- `D(z) = 3^z L(z, χ₋₃) = ζ(z, 1/3) - ζ(z, 2/3)`. -/
private noncomputable def diffZeta (z : ℂ) : ℂ := (3 : ℂ) ^ z * L3 z

private theorem differentiable_diffZeta : Differentiable ℂ diffZeta := fun z =>
  (differentiableAt_id.const_cpow (Or.inl three_ne_zero)).mul (differentiable_L3 z)

private theorem L3_eq (z : ℂ) : L3 z = (3 : ℂ) ^ (-z) * diffZeta z := by
  rw [diffZeta, ← mul_assoc, ← Complex.cpow_add _ _ three_ne_zero, neg_add_cancel, Complex.cpow_zero, one_mul]

private theorem hasDerivAt_diffZeta :
    HasDerivAt diffZeta ((stieltjesOne (2 / 3) - stieltjesOne (1 / 3) : ℝ) : ℂ) 1 := by
  refine hasDerivAt_hurwitzZeta_sub (differentiable_diffZeta 1) fun q _ => ?_
  rw [diffZeta, Papers.arxiv_2510_24271.L3_eq_sub_hurwitzZeta, ← mul_assoc,
    ← Complex.cpow_add _ _ three_ne_zero, add_neg_cancel, Complex.cpow_zero, one_mul]

private noncomputable def regPart (z : ℂ) : ℂ := 6 * (beta : ℂ) ^ z * diffZeta z

private theorem hasDerivAt_regPart :
    HasDerivAt regPart (6 * (beta : ℂ) * (Real.log beta : ℂ) * diffZeta 1 +
      6 * (beta : ℂ) * ((stieltjesOne (2 / 3) - stieltjesOne (1 / 3) : ℝ) : ℂ)) 1 := by
  have hb : (beta : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr beta_pos.ne'
  have h1 : HasDerivAt (fun z : ℂ => (beta : ℂ) ^ z) ((beta : ℂ) ^ (1 : ℂ) * Complex.log beta * 1) 1 :=
    (hasDerivAt_id (1 : ℂ)).const_cpow (Or.inl hb)
  have h2 := (h1.const_mul 6).mul hasDerivAt_diffZeta
  refine h2.congr_deriv ?_
  rw [Complex.cpow_one, Complex.ofReal_log beta_pos.le]
  ring

/-- The sum of the two terms for real `s < 2`. -/
private theorem energy_sum_eq {s : ℝ} (hs : s < 2) :
    ((contRieszEnergy (surfaceProb 2 (unitSphere 2)) s +
      surfaceArea 2 (unitSphere 2) ^ (-s / ((2 : ℕ) : ℝ)) * triangularLattice.epsteinZeta s : ℝ) : ℂ) =
    (((4 : ℝ) ^ (-(s / 2)) : ℝ) : ℂ) *
      (1 / (1 - ((s / 2 : ℝ) : ℂ)) + regPart ((s / 2 : ℝ) : ℂ) * riemannZeta ((s / 2 : ℝ) : ℂ)) := by
  have hpi := Real.pi_pos
  have h3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h1 : (2 : ℝ) ^ (1 - s) / (2 - s) = (4 : ℝ) ^ (-(s / 2)) * (1 / (1 - s / 2)) := by
    have h4 : (4 : ℝ) ^ (-(s / 2)) = 2 ^ (-s) := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      congr 1; ring
    have h5 : (2 : ℝ) ^ (1 - s) = 2 * 2 ^ (-s) := by
      rw [sub_eq_add_neg, Real.rpow_add two_pos, Real.rpow_one]
    have h6 : (2 : ℝ) - s ≠ 0 := by linarith
    have h7 : 1 - s / 2 = (2 - s) / 2 := by ring
    rw [h4, h5, h7]
    field_simp
  have h2 : (4 * Real.pi) ^ (-s / ((2 : ℕ) : ℝ)) * (Real.sqrt 3 / 2) ^ (s / 2) * (3 : ℝ) ^ (-(s / 2)) =
      (4 : ℝ) ^ (-(s / 2)) * beta ^ (s / 2) := by
    have h4 : -s / ((2 : ℕ) : ℝ) = -(s / 2) := by push_cast; ring
    have h5 : beta = Real.pi⁻¹ * (Real.sqrt 3 / 2) * (3 : ℝ)⁻¹ := by
      have h6 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      unfold beta
      field_simp
      linarith
    rw [h4, h5, Real.mul_rpow (by norm_num) hpi.le, Real.mul_rpow (by positivity) (by norm_num),
      Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow hpi.le, Real.inv_rpow (by norm_num),
      Real.rpow_neg hpi.le, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3)]
    ring
  have hz := epsteinZeta_triangularLattice hs.ne
  have hhalf : (s : ℂ) / 2 = ((s / 2 : ℝ) : ℂ) := by push_cast; rfl
  have h2c := congrArg (fun x : ℝ => (x : ℂ)) h2
  simp only [Complex.ofReal_mul] at h2c
  rw [contRieszEnergy_unitSphere_two hs, surfaceArea_unitSphere_two, h1, Complex.ofReal_add, Complex.ofReal_mul,
    Complex.ofReal_mul, hz, hexZeta, hhalf, L3_eq, ← Complex.ofReal_cpow (by positivity), regPart,
    ← Complex.ofReal_cpow beta_pos.le, ← Complex.ofReal_neg,
    show (3 : ℂ) = ((3 : ℝ) : ℂ) by norm_cast, ← Complex.ofReal_cpow (by norm_num)]
  have h1c : ((1 / (1 - s / 2) : ℝ) : ℂ) = 1 / (1 - ((s / 2 : ℝ) : ℂ)) := by push_cast; rfl
  rw [h1c, mul_add]
  congr 1
  linear_combination (6 * riemannZeta ((s / 2 : ℝ) : ℂ) * diffZeta ((s / 2 : ℝ) : ℂ)) * h2c

private theorem tendsto_half : Tendsto (fun s : ℝ => ((s / 2 : ℝ) : ℂ)) (𝓝[<] ((2 : ℕ) : ℝ)) (𝓝[≠] (1 : ℂ)) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · have h : Continuous fun s : ℝ => ((s / 2 : ℝ) : ℂ) := by fun_prop
    have h1 := (h.tendsto ((2 : ℕ) : ℝ)).mono_left (nhdsWithin_le_nhds (s := Set.Iio ((2 : ℕ) : ℝ)))
    convert h1 using 2
    norm_num
  · filter_upwards [self_mem_nhdsWithin] with s hs h
    have h1 : ((s / 2 : ℝ) : ℂ) = ((1 : ℝ) : ℂ) := by rw [Complex.ofReal_one]; exact h
    have h2 := Complex.ofReal_injective h1
    have h3 : s < 2 := by have h4 : s < ((2 : ℕ) : ℝ) := hs; exact_mod_cast h4
    linarith

/-- The value at `1` follows from the cancellation of the poles. -/
private theorem regPart_one : regPart 1 = 1 := by
  obtain ⟨C, hC⟩ := exists_tendsto_energy le_rfl (isSmoothSubmanifold_unitSphere 2)
    (isExtrinsicallyHomogeneous_unitSphere 2) (isCompact_sphere _ _) ⟨pole 2, by simp [unitSphere, pole]⟩
    triangularLattice
  have h1 : Tendsto (fun z : ℂ => regPart z * ((z - 1) * riemannZeta z)) (𝓝[≠] 1) (𝓝 (regPart 1 * 1)) :=
    (hasDerivAt_regPart.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).mul riemannZeta_residue_one
  have h2 := h1.comp tendsto_half
  have hfour : Tendsto (fun s : ℝ => ((4 : ℝ) ^ (s / 2) * (s / 2 - 1) : ℝ)) (𝓝[<] ((2 : ℕ) : ℝ)) (𝓝 0) := by
    have h : Continuous fun s : ℝ => (4 : ℝ) ^ (s / 2) * (s / 2 - 1) :=
      (Real.continuous_const_rpow (by norm_num) |>.comp (continuous_id.div_const 2)).mul (by fun_prop)
    have h3 := (h.tendsto ((2 : ℕ) : ℝ)).mono_left (nhdsWithin_le_nhds (s := Set.Iio ((2 : ℕ) : ℝ)))
    convert h3 using 2
    norm_num
  have h4 := (Complex.continuous_ofReal.tendsto _).comp (hfour.mul hC)
  rw [zero_mul, Complex.ofReal_zero] at h4
  have h5 : Tendsto (fun s : ℝ => regPart ((s / 2 : ℝ) : ℂ) * ((((s / 2 : ℝ) : ℂ) - 1) * riemannZeta ((s / 2 : ℝ) : ℂ)))
      (𝓝[<] ((2 : ℕ) : ℝ)) (𝓝 (0 + 1)) := by
    refine (h4.add_const 1).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs2 : s < 2 := by have h6 : s < ((2 : ℕ) : ℝ) := hs; exact_mod_cast h6
    have h7 := energy_sum_eq hs2
    have h8 : (((4 : ℝ) ^ (s / 2) : ℝ) : ℂ) * (((4 : ℝ) ^ (-(s / 2)) : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, ← Real.rpow_add (by norm_num), add_neg_cancel, Real.rpow_zero, Complex.ofReal_one]
    have h9 : (1 : ℂ) - ((s / 2 : ℝ) : ℂ) ≠ 0 := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.ofReal_ne_zero]; linarith
    simp only [Function.comp_apply]
    rw [Complex.ofReal_mul, h7, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one]
    generalize regPart ((s / 2 : ℝ) : ℂ) = G at *
    generalize riemannZeta ((s / 2 : ℝ) : ℂ) = ζ at *
    generalize ((s / 2 : ℝ) : ℂ) = q at *
    have h10 : (q - 1) * (1 / (1 - q)) = -1 := by field_simp; ring
    linear_combination ((q - 1) * (1 / (1 - q) + G * ζ)) * h8 + h10
  have h6 := tendsto_nhds_unique h2 h5
  simpa using h6

/-- **The value (1.12) in Theorem 1.4.** The constant `C_{2,2}(S^2)`, the limit of
`I_s(S^2) + (4π)^(-s/2) Z(s)` as `s` tends to `2` from below. -/
theorem tendsto_energy_unitSphere_two :
    Tendsto (fun s : ℝ => contRieszEnergy (surfaceProb 2 (unitSphere 2)) s +
      surfaceArea 2 (unitSphere 2) ^ (-s / ((2 : ℕ) : ℝ)) * triangularLattice.epsteinZeta s)
      (𝓝[<] ((2 : ℕ) : ℝ)) (𝓝 sphereEnergyConstant) := by
  have hslope := hasDerivAt_iff_tendsto_slope.mp hasDerivAt_regPart
  have hG : Tendsto regPart (𝓝[≠] 1) (𝓝 1) := by
    have h := hasDerivAt_regPart.continuousAt.tendsto
    rw [regPart_one] at h
    exact h.mono_left nhdsWithin_le_nhds
  have h1 := (hG.mul tendsto_riemannZeta_sub_one_div).add hslope
  have h2 := h1.comp tendsto_half
  have hfour : Tendsto (fun s : ℝ => (((4 : ℝ) ^ (-(s / 2)) : ℝ) : ℂ)) (𝓝[<] ((2 : ℕ) : ℝ)) (𝓝 (((1 / 4 : ℝ)) : ℂ)) := by
    have h : Continuous fun s : ℝ => (((4 : ℝ) ^ (-(s / 2)) : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp
        (Real.continuous_const_rpow (by norm_num) |>.comp (continuous_id.div_const 2).neg)
    have h3 := (h.tendsto ((2 : ℕ) : ℝ)).mono_left (nhdsWithin_le_nhds (s := Set.Iio ((2 : ℕ) : ℝ)))
    convert h3 using 3
    rw [show -(((2 : ℕ) : ℝ) / 2) = -1 by norm_num, Real.rpow_neg_one]
    norm_num
  have h3 := hfour.mul h2
  rw [← tendsto_ofReal_iff]
  have hval : ((1 / 4 : ℝ) : ℂ) * (1 * (Real.eulerMascheroniConstant : ℂ) +
      (6 * (beta : ℂ) * (Real.log beta : ℂ) * diffZeta 1 +
        6 * (beta : ℂ) * ((stieltjesOne (2 / 3) - stieltjesOne (1 / 3) : ℝ) : ℂ))) =
      (sphereEnergyConstant : ℂ) := by
    have h4 : 6 * (beta : ℂ) * diffZeta 1 = 1 := by
      have h5 := regPart_one
      rwa [regPart, Complex.cpow_one] at h5
    have h6 : (6 * (beta : ℂ)) = ((Real.sqrt 3 / Real.pi : ℝ) : ℂ) := by
      rw [← six_mul_beta]; push_cast; rfl
    have h7 : Real.log beta = -Real.log (2 * Real.sqrt 3 * Real.pi) := by
      unfold beta; rw [Real.log_inv]
    have h8 : 6 * (beta : ℂ) * (Real.log beta : ℂ) * diffZeta 1 = (Real.log beta : ℂ) := by
      linear_combination (Real.log beta : ℂ) * h4
    rw [h8, h6, h7, sphereEnergyConstant]
    push_cast
    ring
  rw [← hval]
  refine h3.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs2 : s < 2 := by have h6 : s < ((2 : ℕ) : ℝ) := hs; exact_mod_cast h6
  rw [energy_sum_eq hs2]
  have h9 : ((s / 2 : ℝ) : ℂ) - 1 ≠ 0 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.ofReal_ne_zero]; linarith
  congr 1
  simp only [Function.comp_apply, slope_def_field, regPart_one]
  generalize regPart ((s / 2 : ℝ) : ℂ) = G
  generalize riemannZeta ((s / 2 : ℝ) : ℂ) = ζ
  generalize ((s / 2 : ℝ) : ℂ) = q at *
  have h10 : 1 / (1 - q) = -(1 / (q - 1)) := by rw [← neg_sub q 1, one_div, one_div, inv_neg]
  rw [h10]
  ring

/-- **Theorem 1.4 (1) for the unit sphere in `ℝ^3`, with the value (1.12).** Given the published universal
optimality of the triangular lattice (`huo`), the minimal energy `E_2(S^2; N)` of `N` points is
`N² log N / 4 + C N² + o(N²)` with `C = (γ - log(2√3 π)) / 4 + √3 / (4π) · (γ₁(2/3) - γ₁(1/3))`. -/
theorem critical_energy_unitSphere_two (huo : GaussianUniversalOptimality triangularLattice) :
    Tendsto (fun N : ℕ => (optRieszEnergy (unitSphere 2) 2 N - (N : ℝ) ^ 2 * Real.log N / 4) / (N : ℝ) ^ 2)
      atTop (𝓝 sphereEnergyConstant) := by
  obtain ⟨-, C, h1, h2⟩ := critical_energy (isSmoothSubmanifold_unitSphere 2)
    (isExtrinsicallyHomogeneous_unitSphere 2) (isCompact_sphere _ _) ⟨pole 2, by simp [unitSphere, pole]⟩
    (Λ := triangularLattice) rfl huo
  have h3 := tendsto_nhds_unique h1 tendsto_energy_unitSphere_two
  rw [h3] at h2
  refine h2.congr fun N => ?_
  have h4 : unitBallVol 2 / surfaceArea 2 (unitSphere 2) = 1 / 4 := by
    have hpi := Real.pi_ne_zero
    rw [surfaceArea_unitSphere_two, unitBallVol]
    have h5 : ((2 : ℕ) : ℝ) / 2 = 1 := by norm_num
    rw [h5, Real.rpow_one, one_add_one_eq_two, Real.Gamma_two]
    field_simp
  rw [h4, Nat.cast_ofNat]
  ring

end SphericalCrystallization
