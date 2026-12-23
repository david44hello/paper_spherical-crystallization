-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SphericalCrystallization.Sphere.Defs
import SphericalCrystallization.Sphere.Measure
import SphericalCrystallization.Sphere.LambertMap
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Lambert's map preserves area -/

public section

namespace SphericalCrystallization

open scoped Topology ENNReal
open MeasureTheory Filter

private theorem continuous_lambert : Continuous lambert := by
  unfold lambert
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i <;> simp <;> fun_prop

private theorem continuous_plane : Continuous fun u : Euc 3 => (!₂[u 0, u 1] : Euc 2) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i <;> simp <;> fun_prop

/-- The point `r * lambert (a, b)` for `u = (a, b, r)`. -/
private noncomputable def coneMap (u : Euc 3) : Euc 3 := u 2 • lambert !₂[u 0, u 1]

private theorem norm_coneMap {E : Set (Euc 2)} (hE2 : E ⊆ Metric.ball (0 : Euc 2) 2) {u : Euc 3}
    (hu : !₂[u 0, u 1] ∈ E) (h0 : 0 < u 2) : ‖coneMap u‖ = u 2 := by
  have h1 : ‖lambert !₂[u 0, u 1]‖ = 1 := by
    simpa [unitSphere] using lambert_mem (mem_ball_zero_iff.mp (hE2 hu)).le
  rw [coneMap, norm_smul, h1, mul_one, Real.norm_eq_abs, abs_of_pos h0]

private theorem coneMap_injOn {E : Set (Euc 2)} (hE2 : E ⊆ Metric.ball (0 : Euc 2) 2) :
    Set.InjOn coneMap {u : Euc 3 | !₂[u 0, u 1] ∈ E ∧ 0 < u 2 ∧ u 2 < 1} := by
  intro u hu u' hu' h
  have h2 : u 2 = u' 2 := by
    rw [← norm_coneMap hE2 hu.1 hu.2.1, ← norm_coneMap hE2 hu'.1 hu'.2.1, h]
  have h3 : lambert !₂[u 0, u 1] = lambert !₂[u' 0, u' 1] := by
    rw [coneMap, coneMap, ← h2] at h
    exact smul_right_injective _ hu.2.1.ne' h
  have h4 := lambert_injOn (hE2 hu.1) (hE2 hu'.1) h3
  have h5 : u 0 = u' 0 := by simpa using congrArg (fun w : Euc 2 => w 0) h4
  have h6 : u 1 = u' 1 := by simpa using congrArg (fun w : Euc 2 => w 1) h4
  ext i
  fin_cases i
  · exact h5
  · exact h6
  · exact h2

private theorem cone_image_eq {E : Set (Euc 2)} (hE2 : E ⊆ Metric.ball (0 : Euc 2) 2) :
    coneMap '' {u : Euc 3 | !₂[u 0, u 1] ∈ E ∧ 0 < u 2 ∧ u 2 < 1} =
      {x : Euc 3 | x ≠ 0 ∧ ‖x‖ < 1 ∧ ‖x‖⁻¹ • x ∈ lambert '' E} := by
  ext x
  constructor
  · rintro ⟨u, hu, rfl⟩
    have hn := norm_coneMap hE2 hu.1 hu.2.1
    refine ⟨norm_pos_iff.mp (hn ▸ hu.2.1), hn ▸ hu.2.2, ?_⟩
    rw [hn, coneMap, smul_smul, inv_mul_cancel₀ hu.2.1.ne', one_smul]
    exact ⟨_, hu.1, rfl⟩
  · rintro ⟨h0, h1, w, hw, hwx⟩
    have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr h0
    refine ⟨!₂[w 0, w 1, ‖x‖], ?_, ?_⟩
    · have e : (!₂[w 0, w 1] : Euc 2) = w := by ext i; fin_cases i <;> simp
      refine ⟨?_, by simpa using hx0, by simpa using h1⟩
      simpa [e] using hw
    · have e : (!₂[w 0, w 1] : Euc 2) = w := by ext i; fin_cases i <;> simp
      simp only [coneMap, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [e, hwx, smul_smul, mul_inv_cancel₀ hx0.ne', one_smul]

/-- The Jacobian matrix of `coneMap`. -/
private noncomputable def coneMatrix (u : Euc 3) : Matrix (Fin 3) (Fin 3) ℝ :=
  let g := Real.sqrt (1 - (u 0 ^ 2 + u 1 ^ 2) / 4)
  !![u 2 * (g - u 0 ^ 2 / (4 * g)), -(u 2 * u 0 * u 1 / (4 * g)), u 0 * g;
     -(u 2 * u 0 * u 1 / (4 * g)), u 2 * (g - u 1 ^ 2 / (4 * g)), u 1 * g;
     -(u 2 * u 0), -(u 2 * u 1), 1 - (u 0 ^ 2 + u 1 ^ 2) / 2]

private noncomputable def coneDeriv (u : Euc 3) : Euc 3 →L[ℝ] Euc 3 :=
  Matrix.toEuclideanCLM (𝕜 := ℝ) (coneMatrix u)

private theorem det_coneDeriv {u : Euc 3} (hu : u 0 ^ 2 + u 1 ^ 2 < 4) : (coneDeriv u).det = u 2 ^ 2 := by
  have h1 : (coneDeriv u).det = (coneMatrix u).det := by
    rw [ContinuousLinearMap.det, coneDeriv, Matrix.coe_toEuclideanCLM_eq_toEuclideanLin,
      Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.det_toLin]
  rw [h1, Matrix.det_fin_three]
  have hg0 : 0 < Real.sqrt (1 - (u 0 ^ 2 + u 1 ^ 2) / 4) := Real.sqrt_pos.mpr (by linarith)
  have hg2 : Real.sqrt (1 - (u 0 ^ 2 + u 1 ^ 2) / 4) ^ 2 = 1 - (u 0 ^ 2 + u 1 ^ 2) / 4 :=
    Real.sq_sqrt (by linarith)
  simp only [coneMatrix, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Matrix.cons_val_fin_one]
  set g := Real.sqrt (1 - (u 0 ^ 2 + u 1 ^ 2) / 4) with hg
  have hu1 : u 1 ^ 2 = 4 * (1 - g ^ 2) - u 0 ^ 2 := by linarith
  field_simp
  ring_nf
  have e4 : u 1 ^ 4 = (u 1 ^ 2) ^ 2 := by ring
  have e6 : u 1 ^ 6 = (u 1 ^ 2) ^ 3 := by ring
  simp only [e4, e6, hu1]
  ring

private theorem hasFDerivAt_coneMap {u : Euc 3} (hu : u 0 ^ 2 + u 1 ^ 2 < 4) :
    HasFDerivAt coneMap (coneDeriv u) u := by
  have hp : ∀ i : Fin 3, HasFDerivAt (fun x : Euc 3 => x i) (EuclideanSpace.proj (𝕜 := ℝ) i) u :=
    fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
  have hpos : (1 - (u 0 ^ 2 + u 1 ^ 2) / 4) ≠ 0 := by linarith
  have hsq : HasFDerivAt (fun x : Euc 3 => 1 - (x 0 ^ 2 + x 1 ^ 2) / 4)
      (-((4 : ℝ)⁻¹ • ((2 * u 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) +
        (2 * u 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)))) u := by
    have h := ((((hp 0).pow 2).add ((hp 1).pow 2)).const_mul (4 : ℝ)⁻¹).const_sub 1
    convert h using 1
    · funext x; simp only [Pi.add_apply]; ring
    · ext v; simp
  have hg := hsq.sqrt hpos
  have hg0 : 0 < Real.sqrt (1 - (u 0 ^ 2 + u 1 ^ 2) / 4) := Real.sqrt_pos.mpr (by linarith)
  have hform : ∀ x : Euc 3, coneMap x 0 = x 2 * (x 0 * Real.sqrt (1 - (x 0 ^ 2 + x 1 ^ 2) / 4)) ∧
      coneMap x 1 = x 2 * (x 1 * Real.sqrt (1 - (x 0 ^ 2 + x 1 ^ 2) / 4)) ∧
      coneMap x 2 = x 2 * (1 - (x 0 ^ 2 + x 1 ^ 2) / 2) := by
    intro x
    have hn : ‖(!₂[x 0, x 1] : Euc 2)‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
      rw [norm_sq_two]; simp
    refine ⟨?_, ?_, ?_⟩
    · change x 2 * lambert !₂[x 0, x 1] 0 = _
      rw [lambert_apply_zero, hn]; simp
    · change x 2 * lambert !₂[x 0, x 1] 1 = _
      rw [lambert_apply_one, hn]; simp
    · change x 2 * lambert !₂[x 0, x 1] 2 = _
      rw [lambert_apply_two, hn]
  have happ : ∀ (i : Fin 3) (v : Euc 3), coneDeriv u v i =
      coneMatrix u i 0 * v 0 + coneMatrix u i 1 * v 1 + coneMatrix u i 2 * v 2 := by
    intro i v
    have h : coneDeriv u v i = (coneMatrix u).mulVec (WithLp.ofLp v) i :=
      congrFun (Matrix.ofLp_toEuclideanCLM (coneMatrix u) v) i
    rw [h, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_euclidean]
  intro i
  rw [hasFDerivWithinAt_univ]
  fin_cases i
  · have h := (hp 2).mul ((hp 0).mul hg)
    refine (h.congr_fderiv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => (hform x).1)
    ext v
    change _ = coneDeriv u v 0
    rw [happ]
    simp [coneMatrix]
    field_simp
    ring
  · have h := (hp 2).mul ((hp 1).mul hg)
    refine (h.congr_fderiv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => (hform x).2.1)
    ext v
    change _ = coneDeriv u v 1
    rw [happ]
    simp [coneMatrix]
    field_simp
    ring
  · have hsq2 : HasFDerivAt (fun x : Euc 3 => 1 - (x 0 ^ 2 + x 1 ^ 2) / 2)
        (-((2 : ℝ)⁻¹ • ((2 * u 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) +
          (2 * u 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)))) u := by
      have h := ((((hp 0).pow 2).add ((hp 1).pow 2)).const_mul (2 : ℝ)⁻¹).const_sub 1
      convert h using 1
      · funext x; simp only [Pi.add_apply]; ring
      · ext v; simp
    have h := (hp 2).mul hsq2
    refine (h.congr_fderiv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => (hform x).2.2)
    ext v
    change _ = coneDeriv u v 2
    rw [happ]
    simp [coneMatrix]
    ring

/-- The point `(w, r)` of `ℝ^3` for `r ∈ ℝ` and `w ∈ ℝ^2`. -/
private noncomputable def glue (p : ℝ × Euc 2) : Euc 3 :=
  WithLp.toLp 2 ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 2).symm (p.1, WithLp.ofLp p.2))

private theorem measurePreserving_glue : MeasurePreserving glue (volume.prod volume) volume :=
  (PiLp.volume_preserving_toLp (Fin 3)).comp
    (((volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 2).symm _).comp
      ((MeasurePreserving.id volume).prod (PiLp.volume_preserving_ofLp (Fin 2))))

private theorem glue_apply (r : ℝ) (w : Euc 2) :
    glue (r, w) 0 = w 0 ∧ glue (r, w) 1 = w 1 ∧ glue (r, w) 2 = r := by
  refine ⟨?_, ?_, ?_⟩
  · change Fin.insertNth (α := fun _ => ℝ) 2 r (WithLp.ofLp w) (Fin.succAbove 2 0) = w 0
    rw [Fin.insertNth_apply_succAbove]
  · change Fin.insertNth (α := fun _ => ℝ) 2 r (WithLp.ofLp w) (Fin.succAbove 2 1) = w 1
    rw [Fin.insertNth_apply_succAbove]
  · change Fin.insertNth (α := fun _ => ℝ) 2 r (WithLp.ofLp w) 2 = r
    rw [Fin.insertNth_apply_same]

/-- Lambert's map preserves area. -/
theorem sphereVol_image_lambert {E : Set (Euc 2)} (hE : MeasurableSet E)
    (hE2 : E ⊆ Metric.ball (0 : Euc 2) 2) : sphereVol 2 (lambert '' E) = volume E := by
  have hcont : ContinuousOn lambert E := continuous_lambert.continuousOn
  have him : MeasurableSet (lambert '' E) := hE.image_of_continuousOn_injOn hcont (lambert_injOn.mono hE2)
  rw [sphereVol_apply 2 him, ← cone_image_eq hE2]
  set Ê : Set (Euc 3) := {u | !₂[u 0, u 1] ∈ E ∧ 0 < u 2 ∧ u 2 < 1} with hÊ
  have hplane : Measurable fun u : Euc 3 => (!₂[u 0, u 1] : Euc 2) := continuous_plane.measurable
  have hu2 : Measurable fun u : Euc 3 => u 2 := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.measurable
  have hÊm : MeasurableSet Ê := (hplane hE).inter
    ((measurableSet_lt measurable_const hu2).inter (measurableSet_lt hu2 measurable_const))
  have hball : ∀ u ∈ Ê, u 0 ^ 2 + u 1 ^ 2 < 4 := by
    intro u hu
    have h1 := mem_ball_zero_iff.mp (hE2 hu.1)
    have h2 := norm_sq_two (!₂[u 0, u 1] : Euc 2)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h2
    rw [← h2]
    nlinarith [norm_nonneg (!₂[u 0, u 1] : Euc 2)]
  rw [← lintegral_abs_det_fderiv_eq_addHaar_image volume hÊm
    (fun u hu => (hasFDerivAt_coneMap (hball u hu)).hasFDerivWithinAt) (coneMap_injOn hE2)]
  have h1 : ∫⁻ u in Ê, ENNReal.ofReal |(coneDeriv u).det| = ∫⁻ u in Ê, ENNReal.ofReal (u 2 ^ 2) := by
    refine setLIntegral_congr_fun hÊm fun u hu => ?_
    simp only
    rw [det_coneDeriv (hball u hu), abs_of_nonneg (sq_nonneg _)]
  rw [h1]
  have hΦ := measurePreserving_glue
  have hf : Measurable fun u : Euc 3 => ENNReal.ofReal (u 2 ^ 2) := (hu2.pow_const 2).ennreal_ofReal
  rw [← hΦ.setLIntegral_comp_preimage hÊm hf]
  have hpre : glue ⁻¹' Ê = Set.Ioo 0 1 ×ˢ E := by
    ext ⟨r, w⟩
    obtain ⟨g0, g1, g2⟩ := glue_apply r w
    have hw : (!₂[glue (r, w) 0, glue (r, w) 1] : Euc 2) = w := by
      rw [g0, g1]; ext i; fin_cases i <;> simp
    simp only [Set.mem_preimage, hÊ, Set.mem_setOf_eq, Set.mem_prod, Set.mem_Ioo]
    rw [hw, g2]; tauto
  have hfg : (fun p : ℝ × Euc 2 => ENNReal.ofReal (glue p 2 ^ 2)) =
      fun p => ENNReal.ofReal (p.1 ^ 2) * (fun _ : Euc 2 => (1 : ℝ≥0∞)) p.2 := by
    funext ⟨r, w⟩
    rw [(glue_apply r w).2.2, mul_one]
  have hprod := lintegral_prod_mul (μ := (volume : Measure ℝ).restrict (Set.Ioo 0 1))
    (ν := (volume : Measure (Euc 2)).restrict E) (f := fun r : ℝ => ENNReal.ofReal (r ^ 2))
    (g := fun _ => (1 : ℝ≥0∞)) (by fun_prop) (by fun_prop)
  rw [lintegral_one, Measure.restrict_apply_univ] at hprod
  rw [hpre, hfg, ← Measure.prod_restrict]
  refine (congrArg (fun t => ((2 + 1 : ℕ) : ℝ≥0∞) * t) hprod).trans ?_
  have h2 : ∫⁻ r in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (r ^ 2) = ENNReal.ofReal (1 / 3) := by
    rw [← ofReal_integral_eq_lintegral_ofReal]
    · congr 1
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one, integral_pow]
      norm_num
    · have : IntegrableOn (fun r : ℝ => r ^ 2) (Set.Icc 0 1) := (continuous_pow 2).integrableOn_Icc
      exact this.mono_set Set.Ioo_subset_Icc_self
    · exact ae_of_all _ fun r => sq_nonneg r
  rw [h2, ← mul_assoc]
  have h3 : ((2 + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (1 / 3) = 1 := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    norm_num
  rw [h3, one_mul]

end SphericalCrystallization
