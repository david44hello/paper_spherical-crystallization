-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SphericalCrystallization.Manifold.Defs
public import SphericalCrystallization.Sphere.Defs
import SphericalCrystallization.Manifold.SphereExample
import SphericalCrystallization.Sphere.LambertArea
import SphericalCrystallization.Sphere.LambertMap
import SphericalCrystallization.Sphere.Local
import SphericalCrystallization.Sphere.Measure
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic

/-! # The continuous Riesz energy of the unit sphere in `ℝ^3`

`I_s(S^2) = 2^(1-s) / (2-s)` for `s < 2`, by Lambert's equal area map. -/

public section

namespace SphericalCrystallization

open scoped Topology ENNReal
open MeasureTheory Filter Set

private theorem continuous_lambert' : Continuous lambert := by
  have h : ∀ i : Fin 3, Continuous fun w : Euc 2 => lambert w i := by
    intro i
    fin_cases i
    · show Continuous fun w : Euc 2 => lambert w 0
      simp only [lambert_apply_zero]
      exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).mul (by fun_prop)
    · show Continuous fun w : Euc 2 => lambert w 1
      simp only [lambert_apply_one]
      exact ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous).mul (by fun_prop)
    · show Continuous fun w : Euc 2 => lambert w 2
      simp only [lambert_apply_two]
      fun_prop
  exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp (continuous_pi h)

private theorem sphereVol_univ : sphereVol 2 Set.univ = ENNReal.ofReal (4 * Real.pi) := by
  have hS : MeasurableSet (unitSphere 2) := Metric.isClosed_sphere.measurableSet
  have h := measure_add_measure_compl (μ := sphereVol 2) hS
  rw [sphereVol_compl, add_zero, sphereVol_two_unitSphere] at h
  exact h.symm

/-- Almost every point of the sphere is in the image of the open disk of radius `2`. -/
private theorem sphereVol_compl_lambert :
    sphereVol 2 (lambert '' Metric.ball (0 : Euc 2) 2)ᶜ = 0 := by
  haveI := isFiniteMeasure_sphereVol 2
  have hm : MeasurableSet (lambert '' Metric.ball (0 : Euc 2) 2) :=
    measurableSet_ball.image_of_continuousOn_injOn continuous_lambert'.continuousOn lambert_injOn
  have h1 : sphereVol 2 (lambert '' Metric.ball (0 : Euc 2) 2) = ENNReal.ofReal (4 * Real.pi) := by
    rw [sphereVol_image_lambert measurableSet_ball subset_rfl, EuclideanSpace.volume_ball_fin_two,
      ← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  rw [measure_compl hm (measure_ne_top _ _), h1, sphereVol_univ, tsub_self]

private theorem integral_norm_rpow_ball {s : ℝ} (hs : s < 2) :
    ∫ w in Metric.ball (0 : Euc 2) 2, ‖w‖ ^ (-s) = 2 * Real.pi * (2 ^ (2 - s) / (2 - s)) := by
  have h1 : ∫ w in Metric.ball (0 : Euc 2) 2, ‖w‖ ^ (-s) =
      ∫ w : Euc 2, (Iio (2 : ℝ)).indicator (fun ρ => ρ ^ (-s)) ‖w‖ := by
    rw [← integral_indicator measurableSet_ball]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    by_cases hw : ‖w‖ < 2
    · have h2 : w ∈ Metric.ball (0 : Euc 2) 2 := mem_ball_zero_iff.mpr hw
      have h3 : ‖w‖ ∈ Iio (2 : ℝ) := hw
      simp only [indicator_of_mem h2, indicator_of_mem h3]
    · have h2 : w ∉ Metric.ball (0 : Euc 2) 2 := fun h => hw (mem_ball_zero_iff.mp h)
      have h3 : ‖w‖ ∉ Iio (2 : ℝ) := hw
      simp only [indicator_of_notMem h2, indicator_of_notMem h3]
  have hvol : (volume : Measure (Euc 2)).real (Metric.ball 0 1) = Real.pi := by
    rw [measureReal_def, EuclideanSpace.volume_ball_fin_two, ENNReal.ofReal_one, one_pow, one_mul,
      ENNReal.toReal_ofReal Real.pi_pos.le]
  have h4 : ∫ y in Ioi (0 : ℝ), y ^ (2 - 1) • (Iio (2 : ℝ)).indicator (fun ρ => ρ ^ (-s)) y =
      2 ^ (2 - s) / (2 - s) := by
    have h5 : ∀ y ∈ Ioi (0 : ℝ), y ^ (2 - 1) • (Iio (2 : ℝ)).indicator (fun ρ => ρ ^ (-s)) y =
        (Iio (2 : ℝ)).indicator (fun ρ => ρ ^ (1 - s)) y := by
      intro y hy
      have hy0 : (0 : ℝ) < y := hy
      by_cases h : y ∈ Iio (2 : ℝ)
      · rw [indicator_of_mem h, indicator_of_mem h, smul_eq_mul, sub_eq_add_neg, Real.rpow_add hy0,
          Real.rpow_one]
        norm_num
      · rw [indicator_of_notMem h, indicator_of_notMem h, smul_zero]
    rw [setIntegral_congr_fun measurableSet_Ioi h5, setIntegral_indicator measurableSet_Iio,
      Ioi_inter_Iio, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_two,
      integral_rpow (Or.inl (by linarith))]
    have h6 : 1 - s + 1 = 2 - s := by ring
    rw [h6, Real.zero_rpow (by linarith), sub_zero]
  have h7 := integral_fun_norm_addHaar (volume : Measure (Euc 2)) ((Iio (2 : ℝ)).indicator (fun ρ => ρ ^ (-s)))
  rw [h1, h7, finrank_euclideanSpace, Fintype.card_fin, hvol, h4]
  simp only [nsmul_eq_mul, smul_eq_mul]
  push_cast
  ring

private theorem integral_pole {s : ℝ} (hs : s < 2) :
    ∫ y, ‖pole 2 - y‖ ^ (-s) ∂sphereVol 2 = 2 * Real.pi * (2 ^ (2 - s) / (2 - s)) := by
  have h1 : (sphereVol 2).restrict (lambert '' Metric.ball (0 : Euc 2) 2) = sphereVol 2 :=
    Measure.restrict_eq_self_of_ae_mem (by
      rw [ae_iff]; exact sphereVol_compl_lambert)
  have h2 := setIntegral_image_of_volume_eq (μ := sphereVol 2) measurableSet_ball lambert_injOn
    continuous_lambert'.continuousOn (fun E hE hEm => sphereVol_image_lambert hEm hE)
    (fun y => ‖pole 2 - y‖ ^ (-s))
  rw [h1] at h2
  rw [h2, ← integral_norm_rpow_ball hs]
  refine setIntegral_congr_fun measurableSet_ball fun w hw => ?_
  show ‖pole 2 - lambert w‖ ^ (-s) = ‖w‖ ^ (-s)
  rw [norm_pole_sub_lambert (mem_ball_zero_iff.mp hw).le]

private theorem integral_sphere {s : ℝ} (hs : s < 2) {x : Euc 3} (hx : x ∈ unitSphere 2) :
    ∫ y, ‖x - y‖ ^ (-s) ∂sphereVol 2 = 2 * Real.pi * (2 ^ (2 - s) / (2 - s)) := by
  have hp : pole 2 ∈ unitSphere 2 := by simp [unitSphere, pole]
  obtain ⟨U, rfl⟩ := exists_isometry_apply_eq 2 hp hx
  rw [← integral_pole hs]
  conv_lhs => rw [← sphereVol_map_isometry 2 U]
  have he : MeasurableEmbedding (U : Euc 3 → Euc 3) := U.toHomeomorph.measurableEmbedding
  rw [he.integral_map]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only
  rw [← map_sub, LinearIsometryEquiv.norm_map]

/-- The Riesz energy of the normalized area on the unit sphere of `ℝ^3`. -/
theorem contRieszEnergy_unitSphere_two {s : ℝ} (hs : s < 2) :
    contRieszEnergy (surfaceProb 2 (unitSphere 2)) s = 2 ^ (1 - s) / (2 - s) := by
  haveI := isFiniteMeasure_sphereVol 2
  have h0 : surfaceProb 2 (unitSphere 2) = (ENNReal.ofReal (4 * Real.pi))⁻¹ • sphereVol 2 := by
    rw [surfaceProb, surfaceMeasure_unitSphere_two, sphereVol_two_unitSphere]
  have hc : ((ENNReal.ofReal (4 * Real.pi))⁻¹).toReal = (4 * Real.pi)⁻¹ := by
    rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal (by positivity)]
  have h1 : ∀ᵐ x ∂sphereVol 2, x ∈ unitSphere 2 := by
    rw [ae_iff]; exact sphereVol_compl 2
  have h2 : ∫ x, ∫ y, ‖x - y‖ ^ (-s) ∂sphereVol 2 ∂sphereVol 2 =
      4 * Real.pi * (2 * Real.pi * (2 ^ (2 - s) / (2 - s))) := by
    have h3 : ∀ᵐ x ∂sphereVol 2, ∫ y, ‖x - y‖ ^ (-s) ∂sphereVol 2 =
        2 * Real.pi * (2 ^ (2 - s) / (2 - s)) := h1.mono fun x hx => integral_sphere hs hx
    have h4 : (sphereVol 2).real Set.univ = 4 * Real.pi := by
      rw [measureReal_def, sphereVol_univ, ENNReal.toReal_ofReal (by positivity)]
    rw [integral_congr_ae h3, integral_const, h4, smul_eq_mul]
  unfold contRieszEnergy
  rw [h0]
  simp only [integral_smul_measure, hc, smul_eq_mul]
  rw [integral_const_mul, h2]
  have h5 : (2 : ℝ) ^ (2 - s) = 2 * 2 ^ (1 - s) := by
    rw [show 2 - s = 1 + (1 - s) by ring, Real.rpow_add two_pos, Real.rpow_one]
  rw [h5]
  have hpi := Real.pi_ne_zero
  have h6 : 2 - s ≠ 0 := by linarith
  field_simp
  norm_num

end SphericalCrystallization
