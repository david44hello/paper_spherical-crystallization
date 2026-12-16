-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SphericalCrystallization.Core.Basic
public import SphericalCrystallization.Theorems.T01_RowIntegralBochner
public import SphericalCrystallization.Theorems.T02_MellinEpstein
public import SphericalCrystallization.Theorems.T03_Periodization
import Mathlib.Analysis.InnerProductSpace.Calculus

@[expose] public section

namespace SphericalCrystallization

open scoped BigOperators Topology ENNReal Matrix Classical
open MeasureTheory Filter

/-! ### Section 1: Exact mixed-Hessian double-difference integral formula (eqs. 4.11–4.12) -/

/-- Exact mixed-Hessian double-difference integral formula for `G_t(x, y) = exp(-π t ‖x - y‖^2)`
(eqs. 4.11--4.12 of the paper, Conjunct 1 of Target 04). -/
lemma mixed_hessian_double_diff {m : ℕ} {t : ℝ} (y₁ y₂ w z : Euc m) :
    Real.exp (-Real.pi * t * ‖y₁ - y₂‖ ^ 2) - Real.exp (-Real.pi * t * ‖y₁ - z‖ ^ 2) -
      Real.exp (-Real.pi * t * ‖w - y₂‖ ^ 2) + Real.exp (-Real.pi * t * ‖w - z‖ ^ 2) =
    ∫ u in Set.Icc (0 : ℝ) 1, ∫ v in Set.Icc (0 : ℝ) 1,
      (2 * Real.pi * t * @inner ℝ _ _ (w - y₁) (z - y₂) -
        4 * Real.pi ^ 2 * t ^ 2 *
          @inner ℝ _ _ (w - y₁) ((y₁ + u • (w - y₁)) - (y₂ + v • (z - y₂))) *
          @inner ℝ _ _ (z - y₂) ((y₁ + u • (w - y₁)) - (y₂ + v • (z - y₂)))) *
        Real.exp (-Real.pi * t * ‖(y₁ + u • (w - y₁)) - (y₂ + v • (z - y₂))‖ ^ 2) := by
  let Δ₁ : Euc m := w - y₁
  let Δ₂ : Euc m := z - y₂
  let r : ℝ → ℝ → Euc m := fun u v => (y₁ + u • Δ₁) - (y₂ + v • Δ₂)
  let G : ℝ → ℝ → ℝ := fun u v => Real.exp (-Real.pi * t * ‖r u v‖ ^ 2)
  let Gu : ℝ → ℝ → ℝ := fun u v =>
    (-2 * Real.pi * t * @inner ℝ _ _ Δ₁ (r u v)) * G u v
  let Guv : ℝ → ℝ → ℝ := fun u v =>
    (2 * Real.pi * t * @inner ℝ _ _ Δ₁ Δ₂ -
      4 * Real.pi ^ 2 * t ^ 2 * @inner ℝ _ _ Δ₁ (r u v) * @inner ℝ _ _ Δ₂ (r u v)) * G u v
  -- Helper: derivative of `u ↦ ‖r u v‖^2` is `2 * ⟨Δ₁, r u v⟩`
  have hr_u : ∀ u v : ℝ, HasDerivAt (fun u' => r u' v) Δ₁ u := by
    intro u v
    have h1 : HasDerivAt (fun u' : ℝ => u' • Δ₁) ((1 : ℝ) • Δ₁) u :=
      (hasDerivAt_id u).smul_const Δ₁
    have h2 : HasDerivAt (fun u' : ℝ => y₁ + u' • Δ₁) ((1 : ℝ) • Δ₁) u := h1.const_add y₁
    simpa [r, one_smul] using h2.sub_const (y₂ + v • Δ₂)
  have hr_v : ∀ u v : ℝ, HasDerivAt (fun v' => r u v') (-Δ₂) v := by
    intro u v
    have h1 : HasDerivAt (fun v' : ℝ => v' • Δ₂) ((1 : ℝ) • Δ₂) v :=
      (hasDerivAt_id v).smul_const Δ₂
    have h2 : HasDerivAt (fun v' : ℝ => y₂ + v' • Δ₂) ((1 : ℝ) • Δ₂) v := h1.const_add y₂
    simpa [r, one_smul] using h2.const_sub (y₁ + u • Δ₁)
  have hnorm_u : ∀ u v : ℝ, HasDerivAt (fun u' => ‖r u' v‖ ^ 2) (2 * @inner ℝ _ _ Δ₁ (r u v)) u := by
    intro u v
    have h := (hr_u u v).norm_sq
    simpa [real_inner_comm] using h
  have hnorm_v : ∀ u v : ℝ, HasDerivAt (fun v' => ‖r u v'‖ ^ 2) (-2 * @inner ℝ _ _ Δ₂ (r u v)) v := by
    intro u v
    have h := (hr_v u v).norm_sq
    simp only [inner_neg_right, real_inner_comm] at h
    convert h using 1; ring
  have hG_u : ∀ u v : ℝ, HasDerivAt (fun u' => G u' v) (Gu u v) u := by
    intro u v
    have h := ((hnorm_u u v).const_mul (-Real.pi * t)).exp
    convert h using 1; dsimp only [Gu, G]; ring
  have hG_v : ∀ u v : ℝ, HasDerivAt (fun v' => G u v') ((2 * Real.pi * t * @inner ℝ _ _ Δ₂ (r u v)) * G u v) v := by
    intro u v
    have h := ((hnorm_v u v).const_mul (-Real.pi * t)).exp
    convert h using 1; dsimp only [G]; ring
  have hGu_v : ∀ u v : ℝ, HasDerivAt (fun v' => Gu u v') (Guv u v) v := by
    intro u v
    have hlin : HasDerivAt (fun v' => @inner ℝ _ _ Δ₁ (r u v')) (@inner ℝ _ _ Δ₁ (-Δ₂)) v := by
      have h := (hasDerivAt_const v Δ₁).inner ℝ (hr_v u v)
      simpa [inner_zero_left, zero_add] using h
    have h1 : HasDerivAt (fun v' => -2 * Real.pi * t * @inner ℝ _ _ Δ₁ (r u v'))
        (-2 * Real.pi * t * @inner ℝ _ _ Δ₁ (-Δ₂)) v := hlin.const_mul (-2 * Real.pi * t)
    have hprod := h1.mul (hG_v u v)
    convert hprod using 1
    simp only [inner_neg_right, Guv, G]
    ring
  -- Inner integral over v ∈ [0, 1] via 1D FTC
  have hinner : ∀ u : ℝ, (∫ v in Set.Icc (0 : ℝ) 1, Guv u v) = Gu u 1 - Gu u 0 := by
    intro u
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
    have hcont : Continuous (fun v : ℝ => Guv u v) := by
      dsimp only [Guv, G, r]; fun_prop
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun v _ => hGu_v u v) (hcont.intervalIntegrable 0 1)
  -- Outer integral over u ∈ [0, 1] via 1D FTC
  have houter : (∫ u in Set.Icc (0 : ℝ) 1, (Gu u 1 - Gu u 0)) =
      (G 1 1 - G 1 0) - (G 0 1 - G 0 0) := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
    have hcont : Continuous (fun u : ℝ => Gu u 1 - Gu u 0) := by
      dsimp only [Gu, G, r]; fun_prop
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u _ => (hG_u u 1).sub (hG_u u 0)) (hcont.intervalIntegrable 0 1)
  have hrhs_eq : (∫ u in Set.Icc (0 : ℝ) 1, ∫ v in Set.Icc (0 : ℝ) 1, Guv u v) =
      (G 1 1 - G 1 0) - (G 0 1 - G 0 0) := by
    calc
      (∫ u in Set.Icc (0 : ℝ) 1, ∫ v in Set.Icc (0 : ℝ) 1, Guv u v)
          = ∫ u in Set.Icc (0 : ℝ) 1, (Gu u 1 - Gu u 0) := by
            congr 1; ext u; exact hinner u
      _ = (G 1 1 - G 1 0) - (G 0 1 - G 0 0) := houter
  have hG00 : G 0 0 = Real.exp (-Real.pi * t * ‖y₁ - y₂‖ ^ 2) := by
    simp [G, r]
  have hG01 : G 0 1 = Real.exp (-Real.pi * t * ‖y₁ - z‖ ^ 2) := by
    simp [G, r, Δ₂]
  have hG10 : G 1 0 = Real.exp (-Real.pi * t * ‖w - y₂‖ ^ 2) := by
    simp [G, r, Δ₁]
  have hG11 : G 1 1 = Real.exp (-Real.pi * t * ‖w - z‖ ^ 2) := by
    simp [G, r, Δ₁, Δ₂]
  change Real.exp (-Real.pi * t * ‖y₁ - y₂‖ ^ 2) - Real.exp (-Real.pi * t * ‖y₁ - z‖ ^ 2) -
      Real.exp (-Real.pi * t * ‖w - y₂‖ ^ 2) + Real.exp (-Real.pi * t * ‖w - z‖ ^ 2) =
    ∫ u in Set.Icc (0 : ℝ) 1, ∫ v in Set.Icc (0 : ℝ) 1, Guv u v
  rw [hrhs_eq, hG00, hG01, hG10, hG11]
  ring

/-- Pointwise bound on the mixed-Hessian double difference when `‖w - y₁‖ ≤ D`, `‖z - y₂‖ ≤ D`,
and `t ∈ (0, 1]` (eq. 4.13). -/
lemma mixed_hessian_double_diff_bound {m : ℕ} {t D : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1)
    (hD : 0 ≤ D) {y₁ y₂ w z : Euc m} (hw : ‖w - y₁‖ ≤ D) (hz : ‖z - y₂‖ ≤ D) :
    |Real.exp (-Real.pi * t * ‖y₁ - y₂‖ ^ 2) - Real.exp (-Real.pi * t * ‖y₁ - z‖ ^ 2) -
      Real.exp (-Real.pi * t * ‖w - y₂‖ ^ 2) + Real.exp (-Real.pi * t * ‖w - z‖ ^ 2)| ≤
    (10 * Real.pi * D ^ 2 * Real.exp (2 * Real.pi * D ^ 2)) *
      t * Real.exp (-Real.pi * (t / 4) * ‖y₁ - y₂‖ ^ 2) := by
  rw [mixed_hessian_double_diff y₁ y₂ w z]
  let C : ℝ := 10 * Real.pi * D ^ 2 * Real.exp (2 * Real.pi * D ^ 2) *
    t * Real.exp (-Real.pi * (t / 4) * ‖y₁ - y₂‖ ^ 2)
  have hC_nn : 0 ≤ C := by positivity
  let f : ℝ → ℝ → ℝ := fun u v =>
    (2 * Real.pi * t * @inner ℝ _ _ (w - y₁) (z - y₂) -
      4 * Real.pi ^ 2 * t ^ 2 *
        @inner ℝ _ _ (w - y₁) ((y₁ + u • (w - y₁)) - (y₂ + v • (z - y₂))) *
        @inner ℝ _ _ (z - y₂) ((y₁ + u • (w - y₁)) - (y₂ + v • (z - y₂)))) *
      Real.exp (-Real.pi * t * ‖(y₁ + u • (w - y₁)) - (y₂ + v • (z - y₂))‖ ^ 2)
  have hpt : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Icc (0 : ℝ) 1, ‖f u v‖ ≤ C := by
    intro u hu v hv
    rw [Real.norm_eq_abs]
    let r : Euc m := (y₁ + u • (w - y₁)) - (y₂ + v • (z - y₂))
    let s : ℝ := Real.pi * t * ‖r‖ ^ 2
    have hs_nn : 0 ≤ s := by positivity
    -- `s * exp(-s/2) ≤ 2` since `exp(s/2) ≥ 1 + s/2 ≥ s/2`
    have hs_exp : s * Real.exp (-s) ≤ 2 * Real.exp (-s / 2) := by
      have hexp_ge : s / 2 ≤ Real.exp (s / 2) := by
        linarith [Real.add_one_le_exp (s / 2)]
      have h1 : s * Real.exp (-s / 2) ≤ 2 := by
        have hpos : 0 < Real.exp (s / 2) := Real.exp_pos _
        rw [show -s / 2 = -(s / 2) by ring, Real.exp_neg]
        have hmul : s * (Real.exp (s / 2))⁻¹ ≤ (2 * Real.exp (s / 2)) * (Real.exp (s / 2))⁻¹ := by
          gcongr; linarith
        simpa [hpos.ne'] using hmul
      calc
        s * Real.exp (-s) = s * (Real.exp (-s / 2) * Real.exp (-s / 2)) := by
          rw [← Real.exp_add]; congr 2; ring
        _ = (s * Real.exp (-s / 2)) * Real.exp (-s / 2) := by ring
        _ ≤ 2 * Real.exp (-s / 2) := by gcongr
    have hcs1 : |@inner ℝ _ _ (w - y₁) (z - y₂)| ≤ D ^ 2 := by
      calc |@inner ℝ _ _ (w - y₁) (z - y₂)| ≤ ‖w - y₁‖ * ‖z - y₂‖ := abs_real_inner_le_norm _ _
        _ ≤ D * D := mul_le_mul hw hz (norm_nonneg _) hD
        _ = D ^ 2 := by ring
    have hcs2 : |@inner ℝ _ _ (w - y₁) r * @inner ℝ _ _ (z - y₂) r| ≤ D ^ 2 * ‖r‖ ^ 2 := by
      rw [abs_mul]
      calc |@inner ℝ _ _ (w - y₁) r| * |@inner ℝ _ _ (z - y₂) r|
          ≤ (‖w - y₁‖ * ‖r‖) * (‖z - y₂‖ * ‖r‖) :=
            mul_le_mul (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _) (abs_nonneg _)
              (by positivity)
        _ ≤ (D * ‖r‖) * (D * ‖r‖) := by gcongr
        _ = D ^ 2 * ‖r‖ ^ 2 := by ring
    have hstep1 : |f u v| ≤ 10 * Real.pi * D ^ 2 * t * Real.exp (-s / 2) := by
      have hf_eq : f u v =
          (2 * Real.pi * t * @inner ℝ _ _ (w - y₁) (z - y₂) -
            4 * Real.pi ^ 2 * t ^ 2 * @inner ℝ _ _ (w - y₁) r * @inner ℝ _ _ (z - y₂) r) *
            Real.exp (-s) := by
        dsimp only [f, r, s]; congr 2; ring
      rw [hf_eq, abs_mul, abs_of_pos (Real.exp_pos _)]
      have htri :
          |2 * Real.pi * t * @inner ℝ _ _ (w - y₁) (z - y₂) -
            4 * Real.pi ^ 2 * t ^ 2 * @inner ℝ _ _ (w - y₁) r * @inner ℝ _ _ (z - y₂) r| ≤
          2 * Real.pi * t * D ^ 2 + 4 * Real.pi * t * D ^ 2 * s := by
        have hsub := abs_sub (2 * Real.pi * t * @inner ℝ _ _ (w - y₁) (z - y₂))
          (4 * Real.pi ^ 2 * t ^ 2 * (@inner ℝ _ _ (w - y₁) r * @inner ℝ _ _ (z - y₂) r))
        have hmul1 : |2 * Real.pi * t * @inner ℝ _ _ (w - y₁) (z - y₂)| =
            2 * Real.pi * t * |@inner ℝ _ _ (w - y₁) (z - y₂)| := by
          rw [abs_mul, abs_of_pos (by positivity)]
        have hmul2 : |4 * Real.pi ^ 2 * t ^ 2 * (@inner ℝ _ _ (w - y₁) r * @inner ℝ _ _ (z - y₂) r)| =
            4 * Real.pi ^ 2 * t ^ 2 * |@inner ℝ _ _ (w - y₁) r * @inner ℝ _ _ (z - y₂) r| := by
          rw [abs_mul, abs_of_pos (by positivity)]
        have hre : 4 * Real.pi ^ 2 * t ^ 2 * @inner ℝ _ _ (w - y₁) r * @inner ℝ _ _ (z - y₂) r =
            4 * Real.pi ^ 2 * t ^ 2 * (@inner ℝ _ _ (w - y₁) r * @inner ℝ _ _ (z - y₂) r) := by ring
        rw [hre]
        calc
          |2 * Real.pi * t * @inner ℝ _ _ (w - y₁) (z - y₂) -
            4 * Real.pi ^ 2 * t ^ 2 * (@inner ℝ _ _ (w - y₁) r * @inner ℝ _ _ (z - y₂) r)|
              ≤ |2 * Real.pi * t * @inner ℝ _ _ (w - y₁) (z - y₂)| +
                |4 * Real.pi ^ 2 * t ^ 2 * (@inner ℝ _ _ (w - y₁) r * @inner ℝ _ _ (z - y₂) r)| := hsub
          _ = 2 * Real.pi * t * |@inner ℝ _ _ (w - y₁) (z - y₂)| +
              4 * Real.pi ^ 2 * t ^ 2 * |@inner ℝ _ _ (w - y₁) r * @inner ℝ _ _ (z - y₂) r| := by
                rw [hmul1, hmul2]
          _ ≤ 2 * Real.pi * t * D ^ 2 + 4 * Real.pi ^ 2 * t ^ 2 * (D ^ 2 * ‖r‖ ^ 2) := by
                gcongr
          _ = 2 * Real.pi * t * D ^ 2 + 4 * Real.pi * t * D ^ 2 * s := by
                dsimp only [s]; ring
      have hexp_le : Real.exp (-s) ≤ Real.exp (-s / 2) :=
        Real.exp_le_exp.mpr (by linarith)
      calc
        |2 * Real.pi * t * @inner ℝ _ _ (w - y₁) (z - y₂) -
            4 * Real.pi ^ 2 * t ^ 2 * @inner ℝ _ _ (w - y₁) r * @inner ℝ _ _ (z - y₂) r| *
            Real.exp (-s)
            ≤ (2 * Real.pi * t * D ^ 2 + 4 * Real.pi * t * D ^ 2 * s) * Real.exp (-s) := by
              gcongr
        _ = 2 * Real.pi * t * D ^ 2 * Real.exp (-s) +
            4 * Real.pi * t * D ^ 2 * (s * Real.exp (-s)) := by ring
        _ ≤ 2 * Real.pi * t * D ^ 2 * Real.exp (-s / 2) +
            4 * Real.pi * t * D ^ 2 * (2 * Real.exp (-s / 2)) := by
              gcongr
        _ = 10 * Real.pi * D ^ 2 * t * Real.exp (-s / 2) := by ring
    -- Lower bound `‖r‖^2 ≥ ‖y₁ - y₂‖^2 / 2 - 4 D^2`
    have hpert : ‖u • (w - y₁) - v • (z - y₂)‖ ≤ 2 * D := by
      have hu' : ‖u‖ ≤ 1 := by rw [Real.norm_of_nonneg hu.1]; exact hu.2
      have hv' : ‖v‖ ≤ 1 := by rw [Real.norm_of_nonneg hv.1]; exact hv.2
      calc ‖u • (w - y₁) - v • (z - y₂)‖
          ≤ ‖u • (w - y₁)‖ + ‖v • (z - y₂)‖ := norm_sub_le _ _
        _ = ‖u‖ * ‖w - y₁‖ + ‖v‖ * ‖z - y₂‖ := by rw [norm_smul, norm_smul]
        _ ≤ 1 * D + 1 * D := by gcongr
        _ = 2 * D := by ring
    have hr_sq : ‖y₁ - y₂‖ ^ 2 / 2 - 4 * D ^ 2 ≤ ‖r‖ ^ 2 := by
      have hdecomp : y₁ - y₂ = r - (u • (w - y₁) - v • (z - y₂)) := by
        dsimp only [r]; abel
      have htri : ‖y₁ - y₂‖ ≤ ‖r‖ + ‖u • (w - y₁) - v • (z - y₂)‖ := by
        rw [hdecomp]; exact norm_sub_le _ _
      have hsq : ‖y₁ - y₂‖ ^ 2 ≤ 2 * ‖r‖ ^ 2 + 2 * (2 * D) ^ 2 := by
        have h1 : ‖y₁ - y₂‖ ≤ ‖r‖ + 2 * D := le_trans htri (by linarith)
        have h2 : ‖y₁ - y₂‖ ^ 2 ≤ (‖r‖ + 2 * D) ^ 2 := by nlinarith [norm_nonneg (y₁ - y₂)]
        nlinarith [sq_nonneg (‖r‖ - 2 * D)]
      linarith
    have hexp_r : Real.exp (-s / 2) ≤
        Real.exp (2 * Real.pi * D ^ 2) * Real.exp (-Real.pi * (t / 4) * ‖y₁ - y₂‖ ^ 2) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      dsimp only [s]
      have hpi : 0 < Real.pi := Real.pi_pos
      have h1 : Real.pi * t * (‖y₁ - y₂‖ ^ 2 / 2 - 4 * D ^ 2) ≤ Real.pi * t * ‖r‖ ^ 2 := by
        gcongr
      have h2 : 2 * Real.pi * t * D ^ 2 ≤ 2 * Real.pi * D ^ 2 := by
        have hnn : 0 ≤ 2 * Real.pi * D ^ 2 := by positivity
        nlinarith
      linarith
    calc |f u v| ≤ 10 * Real.pi * D ^ 2 * t * Real.exp (-s / 2) := hstep1
      _ ≤ 10 * Real.pi * D ^ 2 * t *
          (Real.exp (2 * Real.pi * D ^ 2) * Real.exp (-Real.pi * (t / 4) * ‖y₁ - y₂‖ ^ 2)) := by
            gcongr
      _ = C := by dsimp only [C]; ring
  have hinner_le : ∀ u ∈ Set.Icc (0 : ℝ) 1, ‖∫ v in Set.Icc (0 : ℝ) 1, f u v‖ ≤ C := by
    intro u hu
    calc ‖∫ v in Set.Icc (0 : ℝ) 1, f u v‖
        ≤ C * volume.real (Set.Icc (0 : ℝ) 1) :=
          norm_setIntegral_le_of_norm_le_const (by simp) (fun v hv => hpt u hu v hv)
      _ = C := by simp [Real.volume_real_Icc]
  rw [← Real.norm_eq_abs]
  calc ‖∫ u in Set.Icc (0 : ℝ) 1, ∫ v in Set.Icc (0 : ℝ) 1, f u v‖
      ≤ C * volume.real (Set.Icc (0 : ℝ) 1) :=
        norm_setIntegral_le_of_norm_le_const (by simp) (fun u hu => hinner_le u hu)
    _ = C := by simp [Real.volume_real_Icc]

/-! ### Section 2: Fundamental parallelotope of a `UnitLattice d` -/

/-- The linear map `x ↦ Λ.basis.mulVec x` on `Euc d`. -/
noncomputable def unitLatticeLinMap {d : ℕ} (Λ : UnitLattice d) : Euc d →ₗ[ℝ] Euc d :=
  (EuclideanSpace.equiv (Fin d) ℝ).symm.toLinearMap.comp
    ((Matrix.mulVecLin Λ.basis).comp (EuclideanSpace.equiv (Fin d) ℝ).toLinearMap)

/-- The inverse linear map `x ↦ Λ.basis⁻¹.mulVec x` on `Euc d`. -/
noncomputable def unitLatticeInvMap {d : ℕ} (Λ : UnitLattice d) : Euc d →ₗ[ℝ] Euc d :=
  (EuclideanSpace.equiv (Fin d) ℝ).symm.toLinearMap.comp
    ((Matrix.mulVecLin Λ.basis⁻¹).comp (EuclideanSpace.equiv (Fin d) ℝ).toLinearMap)

lemma unitLattice_det_ne_zero {d : ℕ} (Λ : UnitLattice d) : Λ.basis.det ≠ 0 := by
  intro h0; have := Λ.det_abs_one; simp [h0] at this

lemma unitLatticeLinMap_inv {d : ℕ} (Λ : UnitLattice d) (w : Euc d) :
    unitLatticeLinMap Λ (unitLatticeInvMap Λ w) = w := by
  have hunit : IsUnit Λ.basis.det := isUnit_iff_ne_zero.mpr (unitLattice_det_ne_zero Λ)
  ext i
  change (Λ.basis *ᵥ (Λ.basis⁻¹ *ᵥ w.ofLp)) i = w.ofLp i
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]

lemma unitLatticeInvMap_lin {d : ℕ} (Λ : UnitLattice d) (w : Euc d) :
    unitLatticeInvMap Λ (unitLatticeLinMap Λ w) = w := by
  have hunit : IsUnit Λ.basis.det := isUnit_iff_ne_zero.mpr (unitLattice_det_ne_zero Λ)
  ext i
  change (Λ.basis⁻¹ *ᵥ (Λ.basis *ᵥ w.ofLp)) i = w.ofLp i
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec]

lemma unitLatticeLinMap_int {d : ℕ} (Λ : UnitLattice d) (v : Fin d → ℤ) :
    unitLatticeLinMap Λ ((EuclideanSpace.equiv (Fin d) ℝ).symm (fun i => (v i : ℝ))) =
      Λ.point v := rfl

lemma unitLatticeInvMap_point {d : ℕ} (Λ : UnitLattice d) (v : Fin d → ℤ) (i : Fin d) :
    (unitLatticeInvMap Λ (Λ.point v)) i = (v i : ℝ) := by
  rw [← unitLatticeLinMap_int, unitLatticeInvMap_lin]
  rfl

/-- Half-open fundamental parallelotope cell `Λ.point v + F_Λ` of `Λ`. -/
def unitLatticeCell {d : ℕ} (Λ : UnitLattice d) (v : Fin d → ℤ) : Set (Euc d) :=
  { w : Euc d | ∀ i : Fin d, (v i : ℝ) ≤ (unitLatticeInvMap Λ w) i ∧
      (unitLatticeInvMap Λ w) i < (v i : ℝ) + 1 }

lemma unitLatticeCell_point_mem {d : ℕ} (Λ : UnitLattice d) (v : Fin d → ℤ) :
    Λ.point v ∈ unitLatticeCell Λ v := by
  intro i
  rw [unitLatticeInvMap_point]
  exact ⟨le_rfl, by linarith⟩

lemma unitLatticeCell_mem_iff_floor {d : ℕ} (Λ : UnitLattice d) (v : Fin d → ℤ) (w : Euc d) :
    w ∈ unitLatticeCell Λ v ↔ ∀ i : Fin d, v i = ⌊(unitLatticeInvMap Λ w) i⌋ := by
  constructor
  · intro hw i
    exact (Int.floor_eq_iff.mpr (hw i)).symm
  · intro hw i
    rw [hw i]
    exact ⟨Int.floor_le _, Int.lt_floor_add_one _⟩

lemma unitLatticeCell_disjoint {d : ℕ} (Λ : UnitLattice d) :
    Pairwise (fun u v : Fin d → ℤ => Disjoint (unitLatticeCell Λ u) (unitLatticeCell Λ v)) := by
  intro u v huv
  rw [Set.disjoint_left]
  intro w hwu hwv
  apply huv
  ext i
  rw [(unitLatticeCell_mem_iff_floor Λ u w).mp hwu i,
      (unitLatticeCell_mem_iff_floor Λ v w).mp hwv i]

lemma unitLatticeCell_exists {d : ℕ} (Λ : UnitLattice d) (w : Euc d) :
    ∃ v : Fin d → ℤ, w ∈ unitLatticeCell Λ v :=
  ⟨fun i => ⌊(unitLatticeInvMap Λ w) i⌋, (unitLatticeCell_mem_iff_floor Λ _ w).mpr fun _ => rfl⟩

lemma unitLatticeCell_convex {d : ℕ} (Λ : UnitLattice d) (v : Fin d → ℤ) :
    Convex ℝ (unitLatticeCell Λ v) := by
  intro x hx y hy a b ha hb hab i
  have hlin : (unitLatticeInvMap Λ (a • x + b • y)) i =
      a * (unitLatticeInvMap Λ x) i + b * (unitLatticeInvMap Λ y) i := by
    simp [map_add, map_smul]
  rw [hlin]
  have hx' := hx i
  have hy' := hy i
  constructor
  · have h1 : a * (v i : ℝ) ≤ a * (unitLatticeInvMap Λ x) i := mul_le_mul_of_nonneg_left hx'.1 ha
    have h2 : b * (v i : ℝ) ≤ b * (unitLatticeInvMap Λ y) i := mul_le_mul_of_nonneg_left hy'.1 hb
    have hsum : a * (v i : ℝ) + b * (v i : ℝ) = (v i : ℝ) := by linear_combination (v i : ℝ) * hab
    linarith
  · have h1 : a * (unitLatticeInvMap Λ x) i ≤ a * ((v i : ℝ) + 1) := mul_le_mul_of_nonneg_left hx'.2.le ha
    have h2 : b * (unitLatticeInvMap Λ y) i ≤ b * ((v i : ℝ) + 1) := mul_le_mul_of_nonneg_left hy'.2.le hb
    have hsum : a * ((v i : ℝ) + 1) + b * ((v i : ℝ) + 1) = (v i : ℝ) + 1 := by
      linear_combination ((v i : ℝ) + 1) * hab
    rcases eq_or_lt_of_le ha with rfl | ha'
    · have hb1 : b = 1 := by linarith
      subst hb1; linarith
    · have h1' : a * (unitLatticeInvMap Λ x) i < a * ((v i : ℝ) + 1) :=
        mul_lt_mul_of_pos_left hx'.2 ha'
      linarith

lemma unitLatticeCell_measurableSet {d : ℕ} (Λ : UnitLattice d) (v : Fin d → ℤ) :
    MeasurableSet (unitLatticeCell Λ v) := by
  have hcont : Continuous (unitLatticeInvMap Λ) := (unitLatticeInvMap Λ).continuous_of_finiteDimensional
  have heq : unitLatticeCell Λ v =
      ⋂ i : Fin d, (fun w : Euc d => (unitLatticeInvMap Λ w) i) ⁻¹'
        Set.Ico (v i : ℝ) ((v i : ℝ) + 1) := by
    ext w; simp [unitLatticeCell]
  rw [heq]
  refine MeasurableSet.iInter fun i => ?_
  exact measurableSet_Ico.preimage ((EuclideanSpace.proj i).continuous.comp hcont).measurable

/-- Exact Lebesgue volume of a fundamental parallelotope cell `unitLatticeCell Λ v` is `1`. -/
lemma unitLatticeCell_volume {d : ℕ} (Λ : UnitLattice d) (v : Fin d → ℤ) :
    volume (unitLatticeCell Λ v) = 1 := by
  let Q : Set (Euc d) := { u : Euc d | ∀ i : Fin d, (v i : ℝ) ≤ u i ∧ u i < (v i : ℝ) + 1 }
  have himg : unitLatticeLinMap Λ '' Q = unitLatticeCell Λ v := by
    ext w
    constructor
    · rintro ⟨u, hu, rfl⟩ i
      rw [unitLatticeInvMap_lin]; exact hu i
    · intro hw
      refine ⟨unitLatticeInvMap Λ w, hw, unitLatticeLinMap_inv Λ w⟩
  rw [← himg]
  -- Compute determinant of `unitLatticeLinMap Λ`
  have hdet : LinearMap.det (unitLatticeLinMap Λ) = Λ.basis.det := by
    let e : Euc d ≃ₗ[ℝ] (Fin d → ℝ) := (EuclideanSpace.equiv (Fin d) ℝ).toLinearEquiv
    have hconj : unitLatticeLinMap Λ = e.symm.toLinearMap.comp ((Matrix.mulVecLin Λ.basis).comp e.symm.symm.toLinearMap) := rfl
    rw [hconj, LinearMap.det_conj]
    exact LinearMap.det_toLin' Λ.basis
  rw [Measure.addHaar_image_linearMap volume (unitLatticeLinMap Λ) Q, hdet, Λ.det_abs_one,
    ENNReal.ofReal_one, one_mul]
  have hQ : volume Q = ENNReal.ofReal ((1 : ℝ) ^ d) := by
    simpa [Q, one_mul, mul_one] using volume_euc_grid_cube (d := d) (h := 1) zero_lt_one v
  simpa using hQ

/-- Diameter bound for `unitLatticeCell Λ v`, independent of `v`. -/
lemma unitLatticeCell_diam_bound {d : ℕ} (Λ : UnitLattice d) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ (v : Fin d → ℤ) (w w' : Euc d),
      w ∈ unitLatticeCell Λ v → w' ∈ unitLatticeCell Λ v → ‖w - w'‖ ≤ ρ := by
  let L : Euc d →L[ℝ] Euc d := (unitLatticeLinMap Λ).toContinuousLinearMap
  let ρ : ℝ := ‖L‖ * Real.sqrt (d : ℝ) + 1
  refine ⟨ρ, by positivity, fun v w w' hw hw' => ?_⟩
  let u : Euc d := unitLatticeInvMap Λ w
  let u' : Euc d := unitLatticeInvMap Λ w'
  have hdiff : w - w' = L (u - u') := by
    change w - w' = unitLatticeLinMap Λ (u - u')
    rw [map_sub, unitLatticeLinMap_inv, unitLatticeLinMap_inv]
  have hu_le : ‖u - u'‖ ≤ Real.sqrt (d : ℝ) := by
    rw [EuclideanSpace.norm_eq]
    apply Real.sqrt_le_sqrt
    calc
      ∑ i : Fin d, ‖(u - u') i‖ ^ 2 ≤ ∑ _i : Fin d, (1 : ℝ) := by
        refine Finset.sum_le_sum fun i _ => ?_
        have h1 := hw i
        have h2 := hw' i
        have habs : |(u - u') i| ≤ 1 := by
          change |u i - u' i| ≤ 1
          rw [abs_le]; constructor <;> linarith
        rw [Real.norm_eq_abs]
        nlinarith [abs_nonneg ((u - u') i)]
      _ = (d : ℝ) := by simp
  calc ‖w - w'‖ = ‖L (u - u')‖ := by rw [hdiff]
    _ ≤ ‖L‖ * ‖u - u'‖ := L.le_opNorm _
    _ ≤ ‖L‖ * Real.sqrt (d : ℝ) := by gcongr
    _ ≤ ρ := by dsimp only [ρ]; linarith

/-- Positive lower bound on the shortest nonzero vector length of `Λ`. -/
lemma unitLattice_min_dist_pos {d : ℕ} (Λ : UnitLattice d) :
    ∃ ℓ : ℝ, 0 < ℓ ∧ ∀ v v' : Fin d → ℤ, v ≠ v' → ℓ ≤ ‖Λ.point v - Λ.point v'‖ := by
  obtain ⟨c, hc, hlb⟩ := unitLattice_norm_sq_ge Λ
  refine ⟨Real.sqrt c, Real.sqrt_pos.mpr hc, fun v v' hne => ?_⟩
  have hpt : Λ.point v - Λ.point v' = Λ.point (v - v') := by
    rw [← unitLatticeLinMap_int, ← unitLatticeLinMap_int, ← unitLatticeLinMap_int, ← map_sub]
    congr 1; ext i; simp
  rw [hpt]
  have hne' : v - v' ≠ 0 := sub_ne_zero.mpr hne
  have hex : ∃ i : Fin d, (v - v') i ≠ 0 := Function.ne_iff.mp hne'
  obtain ⟨i₀, hi₀⟩ := hex
  have hsum_ge : (1 : ℝ) ≤ ∑ i : Fin d, ((v - v') i : ℝ) ^ 2 := by
    have h1 : (1 : ℝ) ≤ ((v - v') i₀ : ℝ) ^ 2 := by
      have habs : (1 : ℤ) ≤ |(v - v') i₀| := Int.one_le_abs hi₀
      have hr : (1 : ℝ) ≤ |((v - v') i₀ : ℝ)| := by exact_mod_cast habs
      nlinarith [sq_abs ((v - v') i₀ : ℝ)]
    exact le_trans h1
      (Finset.single_le_sum (f := fun i : Fin d => ((v - v') i : ℝ) ^ 2)
        (fun i _ => sq_nonneg _) (Finset.mem_univ i₀))
  have hsq : c ≤ ‖Λ.point (v - v')‖ ^ 2 := by
    calc c = c * 1 := (mul_one c).symm
      _ ≤ c * ∑ i : Fin d, ((v - v') i : ℝ) ^ 2 := by gcongr
      _ ≤ ‖Λ.point (v - v')‖ ^ 2 := hlb (v - v')
  exact Real.sqrt_le_iff.mpr ⟨norm_nonneg _, hsq⟩

/-! ### Section 3: Chart image measurability & separated-configuration row bounds -/

/-- Image of a Borel measurable subset of a compact set under a continuous injective map
between Euclidean spaces is Borel measurable. -/
lemma continuousOn_injOn_image_measurableSet {d m : ℕ} {K E : Set (Euc d)} {f : Euc d → Euc m}
    (hK : IsCompact K) (hf_cont : ContinuousOn f K) (hf_inj : Set.InjOn f K)
    (hE_meas : MeasurableSet E) (hEK : E ⊆ K) :
    MeasurableSet (f '' E) := by
  let g : K → f '' K := fun x => ⟨f x.1, x.1, x.2, rfl⟩
  have hg_cont : Continuous g := by
    refine Continuous.subtype_mk (hf_cont.comp_continuous continuous_subtype_val fun x => x.2) _
  have hg_bij : Function.Bijective g := by
    constructor
    · intro x y hxy
      have hval : f x.1 = f y.1 := congrArg Subtype.val hxy
      exact Subtype.ext (hf_inj x.2 y.2 hval)
    · rintro ⟨_, x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, rfl⟩
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let e : K ≃ₜ (f '' K) := hg_cont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g hg_bij)
  have hE_sub : MeasurableSet ((Subtype.val : K → Euc d) ⁻¹' E) :=
    hE_meas.preimage continuous_subtype_val.measurable
  have h_img_sub : MeasurableSet (e '' ((Subtype.val : K → Euc d) ⁻¹' E)) :=
    e.toMeasurableEquiv.measurableSet_image.mpr hE_sub
  have hfK_closed : IsClosed (f '' K) := (hK.image_of_continuousOn hf_cont).isClosed
  have heq : f '' E = (Subtype.val : f '' K → Euc m) '' (e '' ((Subtype.val : K → Euc d) ⁻¹' E)) := by
    ext y
    constructor
    · rintro ⟨x, hxE, rfl⟩
      refine ⟨e ⟨x, hEK hxE⟩, ⟨⟨x, hEK hxE⟩, hxE, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨⟨x, hxK⟩, hxE, rfl⟩, rfl⟩
      exact ⟨x, hxE, rfl⟩
  rw [heq]
  exact (MeasurableEmbedding.subtype_coe hfK_closed.measurableSet).measurableSet_image.mpr h_img_sub

/-- Uniform annulus point-count bound for a `c₀`-separated configuration on `M`
(proof of eqs. 4.3 and 4.6). -/
lemma separated_annulus_count {d m N : ℕ} (M : HomogeneousManifold d m) (_hd : 1 ≤ d)
    (hN : 1 ≤ N) {c₀ : ℝ} (hc₀ : 0 < c₀)
    {x : Fin N → Euc m} (hx_mem : ∀ i, x i ∈ M.carrier)
    (hsep : ∀ i j : Fin N, i ≠ j → c₀ ≤ microScale M.vol d N * ‖x i - x j‖)
    (hRad : c₀ / (2 * microScale M.vol d N) ≤ M.ahlforsRadius)
    (i : Fin N) (k : ℕ) :
    ((Finset.univ.filter (fun j : Fin N =>
        (k : ℝ) * c₀ ≤ microScale M.vol d N * ‖x i - x j‖ ∧
        microScale M.vol d N * ‖x i - x j‖ < ((k : ℝ) + 1) * c₀)).card : ℝ) ≤
      (M.ahlforsUpperConst / M.ahlforsLowerConst) * (2 * ((k : ℝ) + 2)) ^ d := by
  let R : ℝ := microScale M.vol d N
  have hR_pos : 0 < R := microScale_pos M.vol_pos (by omega)
  let S : Finset (Fin N) := Finset.univ.filter (fun j : Fin N =>
    (k : ℝ) * c₀ ≤ R * ‖x i - x j‖ ∧ R * ‖x i - x j‖ < ((k : ℝ) + 1) * c₀)
  let r : ℝ := c₀ / (2 * R)
  have hr_pos : 0 < r := by positivity
  let B : Fin N → Set (Euc m) := fun j => M.carrier ∩ Metric.ball (x j) r
  have hB_meas : ∀ j, MeasurableSet (B j) := fun j =>
    M.isCompact.isClosed.measurableSet.inter Metric.isOpen_ball.measurableSet
  have hB_disj : Set.PairwiseDisjoint (S : Set (Fin N)) B := by
    intro j₁ _ j₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro y hy₁ hy₂
    have h1 : ‖y - x j₁‖ < r := by simpa [B, Metric.mem_ball, dist_eq_norm] using hy₁.2
    have h2 : ‖y - x j₂‖ < r := by simpa [B, Metric.mem_ball, dist_eq_norm] using hy₂.2
    have htri : ‖x j₁ - x j₂‖ < 2 * r := by
      have : x j₁ - x j₂ = (y - x j₂) - (y - x j₁) := by abel
      rw [this]
      calc ‖(y - x j₂) - (y - x j₁)‖ ≤ ‖y - x j₂‖ + ‖y - x j₁‖ := norm_sub_le _ _
        _ < r + r := add_lt_add h2 h1
        _ = 2 * r := by ring
    have hsep' := hsep j₁ j₂ hne
    have h2r : R * (2 * r) = c₀ := by dsimp only [r]; field_simp [hR_pos.ne']
    have hlt : R * ‖x j₁ - x j₂‖ < c₀ := by nlinarith
    linarith
  have hB_sub : (⋃ j ∈ S, B j) ⊆ M.carrier ∩ Metric.ball (x i) (((k : ℝ) + 2) * c₀ / R) := by
    intro y hy
    simp only [Set.mem_iUnion] at hy
    obtain ⟨j, hjS, hyM, hyB⟩ := hy
    have hj_lt : R * ‖x i - x j‖ < ((k : ℝ) + 1) * c₀ := (Finset.mem_filter.mp hjS).2.2
    have hxj : ‖x j - x i‖ < ((k : ℝ) + 1) * c₀ / R := by
      rw [norm_sub_rev, lt_div_iff₀ hR_pos]; linarith
    have hyj : ‖y - x j‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hyB
    refine ⟨hyM, ?_⟩
    rw [Metric.mem_ball, dist_eq_norm]
    have hsplit : y - x i = (y - x j) + (x j - x i) := by abel
    rw [hsplit]
    have hr_le : r ≤ c₀ / R := by
      dsimp only [r]
      rw [div_le_div_iff₀ (by positivity) hR_pos]
      nlinarith
    calc ‖(y - x j) + (x j - x i)‖ ≤ ‖y - x j‖ + ‖x j - x i‖ := norm_add_le _ _
      _ < r + ((k : ℝ) + 1) * c₀ / R := add_lt_add hyj hxj
      _ ≤ c₀ / R + ((k : ℝ) + 1) * c₀ / R := by linarith
      _ = ((k : ℝ) + 2) * c₀ / R := by ring
  have : IsFiniteMeasure M.volMeasure := M.isFiniteMeasure
  have hsum_le : ∑ j ∈ S, (M.volMeasure (B j)).toReal ≤
      (M.volMeasure (M.carrier ∩ Metric.ball (x i) (((k : ℝ) + 2) * c₀ / R))).toReal := by
    rw [← ENNReal.toReal_sum (fun j _ => measure_ne_top M.volMeasure (B j)),
      ← measure_biUnion_finset hB_disj (fun j _ => hB_meas j)]
    exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hB_sub)
  have hlow : (S.card : ℝ) * (M.ahlforsLowerConst * r ^ d) ≤
      ∑ j ∈ S, (M.volMeasure (B j)).toReal := by
    calc (S.card : ℝ) * (M.ahlforsLowerConst * r ^ d)
        = ∑ _j ∈ S, (M.ahlforsLowerConst * r ^ d) := by simp
      _ ≤ ∑ j ∈ S, (M.volMeasure (B j)).toReal :=
          Finset.sum_le_sum fun j _ => M.ahlfors_lower (x j) (hx_mem j) r hr_pos hRad
  have hupp := M.ahlfors_upper (x i) (((k : ℝ) + 2) * c₀ / R) (by positivity)
  have hcomb : (S.card : ℝ) * (M.ahlforsLowerConst * r ^ d) ≤
      M.ahlforsUpperConst * (((k : ℝ) + 2) * c₀ / R) ^ d := le_trans hlow (le_trans hsum_le hupp)
  have hratio : (((k : ℝ) + 2) * c₀ / R) ^ d / r ^ d = (2 * ((k : ℝ) + 2)) ^ d := by
    rw [← div_pow]
    congr 1
    dsimp only [r]
    field_simp [hR_pos.ne', hc₀.ne']
  have hden_pos : 0 < M.ahlforsLowerConst * r ^ d := by
    have := M.ahlforsLowerConst_pos
    positivity
  have hstep : (S.card : ℝ) ≤ (M.ahlforsUpperConst * (((k : ℝ) + 2) * c₀ / R) ^ d) /
      (M.ahlforsLowerConst * r ^ d) := (le_div_iff₀ hden_pos).mpr hcomb
  calc (S.card : ℝ) ≤ (M.ahlforsUpperConst * (((k : ℝ) + 2) * c₀ / R) ^ d) /
        (M.ahlforsLowerConst * r ^ d) := hstep
    _ = (M.ahlforsUpperConst / M.ahlforsLowerConst) *
        ((((k : ℝ) + 2) * c₀ / R) ^ d / r ^ d) := by ring
    _ = (M.ahlforsUpperConst / M.ahlforsLowerConst) * (2 * ((k : ℝ) + 2)) ^ d := by rw [hratio]

/-- Summability of `((k : ℝ) + 2)^d * exp(-a * k^2)` for any `a > 0`. -/
lemma summable_add_two_pow_mul_exp_neg_sq (d : ℕ) {a : ℝ} (ha : 0 < a) :
    Summable (fun k : ℕ => ((k : ℝ) + 2) ^ d * Real.exp (-a * (k : ℝ) ^ 2)) := by
  have hle : ∀ k : ℕ, ‖((k : ℝ) + 2) ^ d * Real.exp (-a * (k : ℝ) ^ 2)‖ ≤
      (2 ^ d * Real.exp (1 / a)) * (((k : ℝ) + 1) ^ d * Real.exp (-(k : ℝ))) := by
    intro k
    rw [Real.norm_of_nonneg (by positivity)]
    have hk2 : ((k : ℝ) + 2) ^ d ≤ 2 ^ d * ((k : ℝ) + 1) ^ d := by
      rw [← mul_pow]; gcongr; linarith
    have hquad : -(a * (k : ℝ) ^ 2) ≤ 1 / a - (k : ℝ) := by
      have hsq : 0 ≤ (Real.sqrt a * (k : ℝ) - 1 / Real.sqrt a) ^ 2 := sq_nonneg _
      have h1 : (Real.sqrt a * (k : ℝ) - 1 / Real.sqrt a) ^ 2 =
          a * (k : ℝ) ^ 2 - 2 * (k : ℝ) + 1 / a := by
        have hpos : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
        rw [sub_sq, mul_pow, div_pow, one_pow, Real.sq_sqrt ha.le]
        have h2 : 2 * (Real.sqrt a * (k : ℝ)) * (1 / Real.sqrt a) = 2 * (k : ℝ) := by
          field_simp [hpos.ne']
        linarith
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      linarith
    have hexp : Real.exp (-a * (k : ℝ) ^ 2) ≤ Real.exp (1 / a) * Real.exp (-(k : ℝ)) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    calc ((k : ℝ) + 2) ^ d * Real.exp (-a * (k : ℝ) ^ 2)
        ≤ (2 ^ d * ((k : ℝ) + 1) ^ d) * (Real.exp (1 / a) * Real.exp (-(k : ℝ))) := by gcongr
      _ = (2 ^ d * Real.exp (1 / a)) * (((k : ℝ) + 1) ^ d * Real.exp (-(k : ℝ))) := by ring
  have hbase : Summable (fun k : ℕ => ((k : ℝ) + 1) ^ d * Real.exp (-(k : ℝ))) := by
    have hr : ‖Real.exp (-1)‖ < 1 := by
      rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact Real.exp_lt_one_iff.mpr (by norm_num)
    have hshift0 : Summable (fun k : ℕ => (k : ℝ) ^ d * (Real.exp (-1)) ^ k) :=
      summable_pow_mul_geometric_of_norm_lt_one d hr
    have hshift : Summable (fun k : ℕ => ((k + 1 : ℕ) : ℝ) ^ d * (Real.exp (-1)) ^ (k + 1)) :=
      (summable_nat_add_iff 1).mpr hshift0
    refine (hshift.mul_left (Real.exp 1)).congr fun k => ?_
    have hexp : Real.exp 1 * (Real.exp (-1)) ^ (k + 1) = Real.exp (-(k : ℝ)) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
    push_cast
    calc Real.exp 1 * (((k : ℝ) + 1) ^ d * Real.exp (-1) ^ (k + 1))
        = ((k : ℝ) + 1) ^ d * (Real.exp 1 * Real.exp (-1) ^ (k + 1)) := by ring
      _ = ((k : ℝ) + 1) ^ d * Real.exp (-(k : ℝ)) := by rw [hexp]
  exact Summable.of_norm_bounded (hbase.mul_left _) hle

/-- Tail row sum bound for a `c₀`-separated configuration: for any cutoff `K₀ ≥ 1` and `t > 0`,
`∑_{j : K₀ c₀ ≤ R ‖x_i - x_j‖} exp(-π t (R ‖x_i - x_j‖)^2)` decays exponentially in `t c₀^2 K₀^2`. -/
lemma separated_tail_row_bound {d m N : ℕ} (M : HomogeneousManifold d m) (hd : 1 ≤ d)
    (hN : 1 ≤ N) {c₀ : ℝ} (hc₀ : 0 < c₀)
    {x : Fin N → Euc m} (hx_mem : ∀ i, x i ∈ M.carrier)
    (hsep : ∀ i j : Fin N, i ≠ j → c₀ ≤ microScale M.vol d N * ‖x i - x j‖)
    (hRad : c₀ / (2 * microScale M.vol d N) ≤ M.ahlforsRadius)
    (i : Fin N) {t : ℝ} (ht : 0 < t) (K₀ : ℕ) (_hK₀ : 1 ≤ K₀) :
    (∑ j ∈ Finset.univ.filter (fun j : Fin N =>
        (K₀ : ℝ) * c₀ ≤ microScale M.vol d N * ‖x i - x j‖),
      Real.exp (-Real.pi * t * (microScale M.vol d N * ‖x i - x j‖) ^ 2)) ≤
    (M.ahlforsUpperConst / M.ahlforsLowerConst * 2 ^ d) *
      Real.exp (-Real.pi * t * c₀ ^ 2 * (K₀ : ℝ) ^ 2 / 2) *
      ∑' k : ℕ, ((k : ℝ) + 2) ^ d * Real.exp (-Real.pi * t * c₀ ^ 2 / 2 * (k : ℝ) ^ 2) := by
  let R : ℝ := microScale M.vol d N
  let S : Finset (Fin N) := Finset.univ.filter (fun j : Fin N => (K₀ : ℝ) * c₀ ≤ R * ‖x i - x j‖)
  -- Choose `Kmax` strictly above all `⌊R * ‖x i - x j‖ / c₀⌋`
  let kOf : Fin N → ℕ := fun j => ⌊R * ‖x i - x j‖ / c₀⌋₊
  let Kmax : ℕ := (S.image kOf).sup id + 1
  have hmaps : ∀ j ∈ S, kOf j ∈ Finset.Ico K₀ Kmax := by
    intro j hj
    rw [Finset.mem_Ico]
    have hj_ge : (K₀ : ℝ) * c₀ ≤ R * ‖x i - x j‖ := (Finset.mem_filter.mp hj).2
    constructor
    · exact Nat.le_floor (by rw [le_div_iff₀ hc₀]; exact hj_ge)
    · have hle : kOf j ≤ (S.image kOf).sup id :=
        Finset.le_sup (f := id) (Finset.mem_image_of_mem kOf hj)
      omega
  have hpart : ∑ j ∈ S, Real.exp (-Real.pi * t * (R * ‖x i - x j‖) ^ 2) =
      ∑ k ∈ Finset.Ico K₀ Kmax,
        ∑ j ∈ S.filter (fun j => kOf j = k),
          Real.exp (-Real.pi * t * (R * ‖x i - x j‖) ^ 2) := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  rw [hpart]
  have hterm : ∀ k ∈ Finset.Ico K₀ Kmax,
      (∑ j ∈ S.filter (fun j => kOf j = k),
        Real.exp (-Real.pi * t * (R * ‖x i - x j‖) ^ 2)) ≤
      (M.ahlforsUpperConst / M.ahlforsLowerConst * 2 ^ d) *
        Real.exp (-Real.pi * t * c₀ ^ 2 * (K₀ : ℝ) ^ 2 / 2) *
        (((k : ℝ) + 2) ^ d * Real.exp (-Real.pi * t * c₀ ^ 2 / 2 * (k : ℝ) ^ 2)) := by
    intro k hk
    have hk_ge : (K₀ : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hk).1
    let A_k : Finset (Fin N) := Finset.univ.filter (fun j : Fin N =>
      (k : ℝ) * c₀ ≤ R * ‖x i - x j‖ ∧ R * ‖x i - x j‖ < ((k : ℝ) + 1) * c₀)
    have hsub : S.filter (fun j => kOf j = k) ⊆ A_k := by
      intro j hj
      obtain ⟨_, hkof⟩ := Finset.mem_filter.mp hj
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ j, ?_, ?_⟩
      · have hR_pos : 0 < R := microScale_pos M.vol_pos (by omega)
        have hle := Nat.floor_le (by positivity : 0 ≤ R * ‖x i - x j‖ / c₀)
        dsimp only [kOf] at hkof
        rw [hkof, le_div_iff₀ hc₀] at hle; exact hle
      · have hlt := Nat.lt_floor_add_one (R * ‖x i - x j‖ / c₀)
        dsimp only [kOf] at hkof
        rw [hkof, div_lt_iff₀ hc₀] at hlt; exact hlt
    have hexp_le : ∀ j ∈ S.filter (fun j => kOf j = k),
        Real.exp (-Real.pi * t * (R * ‖x i - x j‖) ^ 2) ≤
          Real.exp (-Real.pi * t * c₀ ^ 2 * (K₀ : ℝ) ^ 2 / 2) *
            Real.exp (-Real.pi * t * c₀ ^ 2 / 2 * (k : ℝ) ^ 2) := by
      intro j hj
      have hjA := (Finset.mem_filter.mp (hsub hj)).2.1
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hsq : ((k : ℝ) * c₀) ^ 2 ≤ (R * ‖x i - x j‖) ^ 2 := by
        nlinarith [mul_nonneg (Nat.cast_nonneg k) hc₀.le]
      have hKsq : (K₀ : ℝ) ^ 2 ≤ (k : ℝ) ^ 2 := by
        nlinarith [Nat.cast_nonneg (α := ℝ) K₀]
      have hpt0 : 0 < Real.pi * t := by positivity
      have h1 : Real.pi * t * (c₀ ^ 2 * (K₀ : ℝ) ^ 2 / 2 + c₀ ^ 2 / 2 * (k : ℝ) ^ 2) ≤
          Real.pi * t * (R * ‖x i - x j‖) ^ 2 := by
        have : c₀ ^ 2 * (K₀ : ℝ) ^ 2 / 2 + c₀ ^ 2 / 2 * (k : ℝ) ^ 2 ≤ ((k : ℝ) * c₀) ^ 2 := by
          nlinarith [sq_nonneg c₀]
        nlinarith
      linarith
    have hcard := separated_annulus_count M hd hN hc₀ hx_mem hsep hRad i k
    have hcard' : ((S.filter (fun j => kOf j = k)).card : ℝ) ≤ (A_k.card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    calc (∑ j ∈ S.filter (fun j => kOf j = k), Real.exp (-Real.pi * t * (R * ‖x i - x j‖) ^ 2))
        ≤ ∑ _j ∈ S.filter (fun j => kOf j = k),
            (Real.exp (-Real.pi * t * c₀ ^ 2 * (K₀ : ℝ) ^ 2 / 2) *
              Real.exp (-Real.pi * t * c₀ ^ 2 / 2 * (k : ℝ) ^ 2)) :=
          Finset.sum_le_sum hexp_le
      _ = ((S.filter (fun j => kOf j = k)).card : ℝ) *
            (Real.exp (-Real.pi * t * c₀ ^ 2 * (K₀ : ℝ) ^ 2 / 2) *
              Real.exp (-Real.pi * t * c₀ ^ 2 / 2 * (k : ℝ) ^ 2)) := by simp
      _ ≤ ((M.ahlforsUpperConst / M.ahlforsLowerConst) * (2 * ((k : ℝ) + 2)) ^ d) *
            (Real.exp (-Real.pi * t * c₀ ^ 2 * (K₀ : ℝ) ^ 2 / 2) *
              Real.exp (-Real.pi * t * c₀ ^ 2 / 2 * (k : ℝ) ^ 2)) := by
            gcongr; exact le_trans hcard' hcard
      _ = (M.ahlforsUpperConst / M.ahlforsLowerConst * 2 ^ d) *
            Real.exp (-Real.pi * t * c₀ ^ 2 * (K₀ : ℝ) ^ 2 / 2) *
            (((k : ℝ) + 2) ^ d * Real.exp (-Real.pi * t * c₀ ^ 2 / 2 * (k : ℝ) ^ 2)) := by
            rw [mul_pow]; ring
  have hsum_able : Summable (fun k : ℕ => ((k : ℝ) + 2) ^ d *
      Real.exp (-Real.pi * t * c₀ ^ 2 / 2 * (k : ℝ) ^ 2)) :=
    (summable_add_two_pow_mul_exp_neg_sq d (by positivity : 0 < Real.pi * t * c₀ ^ 2 / 2)).congr
      fun k => by congr 2; ring
  calc (∑ k ∈ Finset.Ico K₀ Kmax,
          ∑ j ∈ S.filter (fun j => kOf j = k), Real.exp (-Real.pi * t * (R * ‖x i - x j‖) ^ 2))
      ≤ ∑ k ∈ Finset.Ico K₀ Kmax,
          ((M.ahlforsUpperConst / M.ahlforsLowerConst * 2 ^ d) *
            Real.exp (-Real.pi * t * c₀ ^ 2 * (K₀ : ℝ) ^ 2 / 2) *
            (((k : ℝ) + 2) ^ d * Real.exp (-Real.pi * t * c₀ ^ 2 / 2 * (k : ℝ) ^ 2))) :=
        Finset.sum_le_sum hterm
    _ = (M.ahlforsUpperConst / M.ahlforsLowerConst * 2 ^ d) *
          Real.exp (-Real.pi * t * c₀ ^ 2 * (K₀ : ℝ) ^ 2 / 2) *
          ∑ k ∈ Finset.Ico K₀ Kmax,
            ((k : ℝ) + 2) ^ d * Real.exp (-Real.pi * t * c₀ ^ 2 / 2 * (k : ℝ) ^ 2) := by
          rw [← Finset.mul_sum]
    _ ≤ (M.ahlforsUpperConst / M.ahlforsLowerConst * 2 ^ d) *
          Real.exp (-Real.pi * t * c₀ ^ 2 * (K₀ : ℝ) ^ 2 / 2) *
          ∑' k : ℕ, ((k : ℝ) + 2) ^ d * Real.exp (-Real.pi * t * c₀ ^ 2 / 2 * (k : ℝ) ^ 2) := by
          have hc_nn : 0 ≤ (M.ahlforsUpperConst / M.ahlforsLowerConst * 2 ^ d) *
              Real.exp (-Real.pi * t * c₀ ^ 2 * (K₀ : ℝ) ^ 2 / 2) := by
            have := M.ahlforsUpperConst_pos; have := M.ahlforsLowerConst_pos; positivity
          exact mul_le_mul_of_nonneg_left
            (hsum_able.sum_le_tsum (Finset.Ico K₀ Kmax) fun _ _ => by positivity) hc_nn

/-- Large-`t` exponential bound `H_N(t) - 1 ≤ C_tail * exp(-π c₀^2 t / 2)` for `t ≥ 1`
on any `c₀`-separated configuration (Lemma 4.2(2), eq. 4.5). -/
lemma separated_large_t_bound {d m N : ℕ} (M : HomogeneousManifold d m) (hd : 1 ≤ d)
    (hN : 1 ≤ N) {c₀ : ℝ} (hc₀ : 0 < c₀)
    {x : Fin N → Euc m} (hx_mem : ∀ i, x i ∈ M.carrier)
    (hsep : ∀ i j : Fin N, i ≠ j → c₀ ≤ microScale M.vol d N * ‖x i - x j‖)
    (hRad : c₀ / (2 * microScale M.vol d N) ≤ M.ahlforsRadius)
    {t : ℝ} (ht : 1 ≤ t) :
    gaussH M.vol d x t - 1 ≤
      ((M.ahlforsUpperConst / M.ahlforsLowerConst * 2 ^ d) *
        ∑' k : ℕ, ((k : ℝ) + 2) ^ d * Real.exp (-Real.pi * c₀ ^ 2 / 2 * (k : ℝ) ^ 2)) *
        Real.exp (-Real.pi * c₀ ^ 2 * t / 2) := by
  have ht_pos : 0 < t := by linarith
  have hN_pos : 0 < N := by omega
  rw [gaussH_sub_one M.vol d x t hN_pos]
  let R : ℝ := microScale M.vol d N
  let C_ann : ℝ := M.ahlforsUpperConst / M.ahlforsLowerConst * 2 ^ d
  let S_tail : ℝ := ∑' k : ℕ, ((k : ℝ) + 2) ^ d * Real.exp (-Real.pi * c₀ ^ 2 / 2 * (k : ℝ) ^ 2)
  have hrow : ∀ i : Fin N,
      (∑ j : Fin N, if i = j then (0 : ℝ) else Real.exp (-Real.pi * t * (R * ‖x i - x j‖) ^ 2)) ≤
        C_ann * S_tail * Real.exp (-Real.pi * c₀ ^ 2 * t / 2) := by
    intro i
    have hfilt_le :
        (∑ j : Fin N, if i = j then (0 : ℝ) else Real.exp (-Real.pi * t * (R * ‖x i - x j‖) ^ 2)) ≤
        ∑ j ∈ Finset.univ.filter (fun j : Fin N => ((1 : ℕ) : ℝ) * c₀ ≤ R * ‖x i - x j‖),
          Real.exp (-Real.pi * t * (R * ‖x i - x j‖) ^ 2) := by
      have heq_f : (∑ j : Fin N, if i = j then (0 : ℝ) else Real.exp (-Real.pi * t * (R * ‖x i - x j‖) ^ 2)) =
          ∑ j ∈ Finset.univ.filter (fun j : Fin N => i ≠ j),
            Real.exp (-Real.pi * t * (R * ‖x i - x j‖) ^ 2) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases h : i = j <;> simp [h]
      rw [heq_f]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => (Real.exp_pos _).le)
      intro j hj
      have hne : i ≠ j := (Finset.mem_filter.mp hj).2
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ j, by simpa using hsep i j hne⟩
    have htb := separated_tail_row_bound M hd hN hc₀ hx_mem hsep hRad i ht_pos 1 le_rfl
    have hsum_mono :
        (∑' k : ℕ, ((k : ℝ) + 2) ^ d * Real.exp (-Real.pi * t * c₀ ^ 2 / 2 * (k : ℝ) ^ 2)) ≤
          S_tail := by
      have hs1 : Summable (fun k : ℕ => ((k : ℝ) + 2) ^ d * Real.exp (-Real.pi * t * c₀ ^ 2 / 2 * (k : ℝ) ^ 2)) :=
        (summable_add_two_pow_mul_exp_neg_sq d (by positivity : 0 < Real.pi * t * c₀ ^ 2 / 2)).congr
          fun k => by congr 2; ring
      have hs2 : Summable (fun k : ℕ => ((k : ℝ) + 2) ^ d * Real.exp (-Real.pi * c₀ ^ 2 / 2 * (k : ℝ) ^ 2)) :=
        (summable_add_two_pow_mul_exp_neg_sq d (by positivity : 0 < Real.pi * c₀ ^ 2 / 2)).congr
          fun k => by congr 2; ring
      refine Summable.tsum_le_tsum (fun k => ?_) hs1 hs2
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      have h1 : Real.pi * c₀ ^ 2 / 2 * (k : ℝ) ^ 2 ≤ Real.pi * t * c₀ ^ 2 / 2 * (k : ℝ) ^ 2 := by
        have : 0 ≤ Real.pi * c₀ ^ 2 / 2 * (k : ℝ) ^ 2 := by positivity
        nlinarith
      linarith
    have hCann_nn : 0 ≤ C_ann := by
      have := M.ahlforsUpperConst_pos; have := M.ahlforsLowerConst_pos; positivity
    calc (∑ j : Fin N, if i = j then (0 : ℝ) else Real.exp (-Real.pi * t * (R * ‖x i - x j‖) ^ 2))
        ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin N => ((1 : ℕ) : ℝ) * c₀ ≤ R * ‖x i - x j‖),
            Real.exp (-Real.pi * t * (R * ‖x i - x j‖) ^ 2) := by simpa using hfilt_le
      _ ≤ C_ann * Real.exp (-Real.pi * t * c₀ ^ 2 * ((1 : ℕ) : ℝ) ^ 2 / 2) *
            ∑' k : ℕ, ((k : ℝ) + 2) ^ d * Real.exp (-Real.pi * t * c₀ ^ 2 / 2 * (k : ℝ) ^ 2) := htb
      _ ≤ C_ann * Real.exp (-Real.pi * c₀ ^ 2 * t / 2) * S_tail := by
            have heq : -Real.pi * t * c₀ ^ 2 * ((1 : ℕ) : ℝ) ^ 2 / 2 =
                -Real.pi * c₀ ^ 2 * t / 2 := by push_cast; ring
            rw [heq]
            exact mul_le_mul_of_nonneg_left hsum_mono (mul_nonneg hCann_nn (Real.exp_pos _).le)
      _ = C_ann * S_tail * Real.exp (-Real.pi * c₀ ^ 2 * t / 2) := by ring
  have hN_posR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
  calc (1 / (N : ℝ)) * ∑ i : Fin N,
        (∑ j : Fin N, if i = j then (0 : ℝ) else Real.exp (-Real.pi * t * (R * ‖x i - x j‖) ^ 2))
      ≤ (1 / (N : ℝ)) * ∑ _i : Fin N, (C_ann * S_tail * Real.exp (-Real.pi * c₀ ^ 2 * t / 2)) := by
        gcongr; exact hrow _
    _ = C_ann * S_tail * Real.exp (-Real.pi * c₀ ^ 2 * t / 2) := by
        simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
        field_simp [hN_posR.ne']

/-- Small-`t` row sum bound `∑_j exp(-π t (R ‖x_i - x_j‖)^2) ≤ C' * min(N, t^(-d/2))` for
`t ∈ (0, 1]` on any `c₀`-separated configuration (eq. 4.9). -/
lemma separated_small_t_row_bound {d m : ℕ} (M : HomogeneousManifold d m) (hd : 2 ≤ d)
    {c₀ : ℝ} (hc₀ : 0 < c₀) :
    ∃ C' : ℝ, 0 < C' ∧
      ∀ (N : ℕ), 2 ≤ N →
      ∀ (x : Fin N → Euc m),
        (∀ i, x i ∈ M.carrier) →
        (∀ i j : Fin N, i ≠ j → c₀ ≤ microScale M.vol d N * ‖x i - x j‖) →
        c₀ / (2 * microScale M.vol d N) ≤ M.ahlforsRadius →
        ∀ (t : ℝ), 0 < t → t ≤ 1 →
        ∀ i : Fin N,
          (∑ j : Fin N, Real.exp (-Real.pi * t * (microScale M.vol d N * ‖x i - x j‖) ^ 2)) ≤
            C' * min (N : ℝ) (t ^ (-(d : ℝ) / 2)) := by
  obtain ⟨C₀, hC₀_pos, _, hB_bound⟩ := (t01_charts_row_integral_and_bochner.2.2.1 d m M hd).2.1
  let K_ball : ℝ := Real.exp (Real.pi * c₀ ^ 2 / 4) / (M.ahlforsLowerConst * (c₀ / 2) ^ d)
  have hK_pos : 0 < K_ball := by
    have := M.ahlforsLowerConst_pos; positivity
  let C' : ℝ := max 1 (K_ball * C₀ * (2 : ℝ) ^ ((d : ℝ) / 2))
  refine ⟨C', lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro N hN x hx_mem hsep hRad t ht0 ht1 i
  let R : ℝ := microScale M.vol d N
  have hR_pos : 0 < R := microScale_pos M.vol_pos (by omega)
  have hN_posR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  rw [mul_min_of_nonneg _ _ (le_trans zero_le_one (le_max_left _ _))]
  refine le_min ?_ ?_
  · -- First bound: `≤ N ≤ C' * N`
    have h1 : (∑ j : Fin N, Real.exp (-Real.pi * t * (R * ‖x i - x j‖) ^ 2)) ≤ (N : ℝ) := by
      calc (∑ j : Fin N, Real.exp (-Real.pi * t * (R * ‖x i - x j‖) ^ 2))
          ≤ ∑ _j : Fin N, (1 : ℝ) :=
            Finset.sum_le_sum fun j _ => Real.exp_le_one_iff.mpr (by
              have : 0 ≤ Real.pi * t * (R * ‖x i - x j‖) ^ 2 := by positivity
              linarith)
        _ = (N : ℝ) := by simp
    exact le_trans h1 (le_mul_of_one_le_left (by positivity) (le_max_left _ _))
  · -- Second bound: disjoint `c₀ / (2 R)`-balls compared to `gaussB (t / 2)`
    let r : ℝ := c₀ / (2 * R)
    have hr_pos : 0 < r := by positivity
    let B : Fin N → Set (Euc m) := fun j => M.carrier ∩ Metric.ball (x j) r
    have hB_meas : ∀ j, MeasurableSet (B j) := fun j =>
      M.isCompact.isClosed.measurableSet.inter Metric.isOpen_ball.measurableSet
    have hB_disj : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin N)) : Set (Fin N)) B := by
      intro j₁ _ j₂ _ hne
      rw [Function.onFun, Set.disjoint_left]
      intro y hy₁ hy₂
      have h1 : ‖y - x j₁‖ < r := by simpa [B, Metric.mem_ball, dist_eq_norm] using hy₁.2
      have h2 : ‖y - x j₂‖ < r := by simpa [B, Metric.mem_ball, dist_eq_norm] using hy₂.2
      have htri : ‖x j₁ - x j₂‖ < 2 * r := by
        have : x j₁ - x j₂ = (y - x j₂) - (y - x j₁) := by abel
        rw [this]
        calc ‖(y - x j₂) - (y - x j₁)‖ ≤ ‖y - x j₂‖ + ‖y - x j₁‖ := norm_sub_le _ _
          _ < r + r := add_lt_add h2 h1
          _ = 2 * r := by ring
      have h2r : R * (2 * r) = c₀ := by dsimp only [r]; field_simp [hR_pos.ne']
      have hlt : R * ‖x j₁ - x j₂‖ < c₀ := by nlinarith
      linarith [hsep j₁ j₂ hne]
    let f : Euc m → ℝ := fun y => Real.exp (-Real.pi * (R ^ 2 * (t / 2)) * ‖x i - y‖ ^ 2)
    have hf_int : Integrable f M.volMeasure := integrable_exp_volMeasure M (x i) (by positivity)
    have hball_le : ∀ j : Fin N,
        M.ahlforsLowerConst * r ^ d * Real.exp (-Real.pi * t * (R * ‖x i - x j‖) ^ 2) ≤
          Real.exp (Real.pi * c₀ ^ 2 / 4) * ∫ y in B j, f y ∂M.volMeasure := by
      intro j
      have hpt : ∀ y ∈ B j,
          Real.exp (-Real.pi * t * (R * ‖x i - x j‖) ^ 2) ≤
            Real.exp (Real.pi * c₀ ^ 2 / 4) * f y := by
        intro y hy
        have hyj : ‖x j - y‖ < r := by
          rw [norm_sub_rev]; simpa [B, Metric.mem_ball, dist_eq_norm] using hy.2
        have htri : ‖x i - y‖ ≤ ‖x i - x j‖ + r := by
          have : x i - y = (x i - x j) + (x j - y) := by abel
          rw [this]; linarith [norm_add_le (x i - x j) (x j - y)]
        have hRtri : R * ‖x i - y‖ ≤ R * ‖x i - x j‖ + c₀ / 2 := by
          have hRr : R * r = c₀ / 2 := by dsimp only [r]; field_simp [hR_pos.ne']
          nlinarith
        have hsq : (R * ‖x i - y‖) ^ 2 ≤ 2 * (R * ‖x i - x j‖) ^ 2 + c₀ ^ 2 / 2 := by
          have h1 : (R * ‖x i - y‖) ^ 2 ≤ (R * ‖x i - x j‖ + c₀ / 2) ^ 2 := by
            nlinarith [mul_nonneg hR_pos.le (norm_nonneg (x i - y))]
          nlinarith [sq_nonneg (R * ‖x i - x j‖ - c₀ / 2)]
        dsimp only [f]
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have hpi : 0 < Real.pi := Real.pi_pos
        have hmul : Real.pi * (t / 2) * (R * ‖x i - y‖) ^ 2 ≤
            Real.pi * t * (R * ‖x i - x j‖) ^ 2 + Real.pi * t * c₀ ^ 2 / 4 := by
          have : Real.pi * (t / 2) * (R * ‖x i - y‖) ^ 2 ≤
              Real.pi * (t / 2) * (2 * (R * ‖x i - x j‖) ^ 2 + c₀ ^ 2 / 2) := by gcongr
          linarith
        have htc : Real.pi * t * c₀ ^ 2 / 4 ≤ Real.pi * c₀ ^ 2 / 4 := by
          have : 0 ≤ Real.pi * c₀ ^ 2 / 4 := by positivity
          nlinarith
        have heq : Real.pi * (R ^ 2 * (t / 2)) * ‖x i - y‖ ^ 2 =
            Real.pi * (t / 2) * (R * ‖x i - y‖) ^ 2 := by ring
        linarith
      have : IsFiniteMeasure M.volMeasure := M.isFiniteMeasure
      have hint_const :
          (M.volMeasure (B j)).toReal * Real.exp (-Real.pi * t * (R * ‖x i - x j‖) ^ 2) ≤
            ∫ y in B j, Real.exp (Real.pi * c₀ ^ 2 / 4) * f y ∂M.volMeasure := by
        have hconst : (M.volMeasure (B j)).toReal * Real.exp (-Real.pi * t * (R * ‖x i - x j‖) ^ 2) =
            ∫ _y in B j, Real.exp (-Real.pi * t * (R * ‖x i - x j‖) ^ 2) ∂M.volMeasure := by
          rw [setIntegral_const, smul_eq_mul, Measure.real_def]
        rw [hconst]
        exact setIntegral_mono_on (integrableOn_const (hs := measure_ne_top _ _))
          (hf_int.const_mul _).integrableOn (hB_meas j) hpt
      rw [integral_const_mul] at hint_const
      have hlow := M.ahlfors_lower (x j) (hx_mem j) r hr_pos hRad
      calc M.ahlforsLowerConst * r ^ d * Real.exp (-Real.pi * t * (R * ‖x i - x j‖) ^ 2)
          ≤ (M.volMeasure (B j)).toReal * Real.exp (-Real.pi * t * (R * ‖x i - x j‖) ^ 2) := by
            gcongr
        _ ≤ Real.exp (Real.pi * c₀ ^ 2 / 4) * ∫ y in B j, f y ∂M.volMeasure := hint_const
    have hsum_int : ∑ j : Fin N, ∫ y in B j, f y ∂M.volMeasure ≤
        rowIntegral M.volMeasure M.basePoint (R ^ 2 * (t / 2)) := by
      rw [← rowIntegral_eq_basePoint M (hx_mem i) (R ^ 2 * (t / 2))]
      rw [← integral_biUnion_finset Finset.univ (fun j _ => hB_meas j) hB_disj
        (fun j _ => hf_int.integrableOn)]
      exact setIntegral_le_integral hf_int (Eventually.of_forall fun _ => (Real.exp_pos _).le)
    have htotal : M.ahlforsLowerConst * r ^ d *
        (∑ j : Fin N, Real.exp (-Real.pi * t * (R * ‖x i - x j‖) ^ 2)) ≤
        Real.exp (Real.pi * c₀ ^ 2 / 4) * rowIntegral M.volMeasure M.basePoint (R ^ 2 * (t / 2)) := by
      rw [Finset.mul_sum]
      calc ∑ j : Fin N, M.ahlforsLowerConst * r ^ d * Real.exp (-Real.pi * t * (R * ‖x i - x j‖) ^ 2)
          ≤ ∑ j : Fin N, Real.exp (Real.pi * c₀ ^ 2 / 4) * ∫ y in B j, f y ∂M.volMeasure :=
            Finset.sum_le_sum fun j _ => hball_le j
        _ = Real.exp (Real.pi * c₀ ^ 2 / 4) * ∑ j : Fin N, ∫ y in B j, f y ∂M.volMeasure := by
            rw [← Finset.mul_sum]
        _ ≤ Real.exp (Real.pi * c₀ ^ 2 / 4) * rowIntegral M.volMeasure M.basePoint (R ^ 2 * (t / 2)) := by
            gcongr
    have hRd : R ^ d = (N : ℝ) / M.vol := by
      have := microScale_rpow_d M.vol_pos (by omega : 0 < d) (by omega : 0 < N)
      simpa [R, Real.rpow_natCast] using this
    have hrd : r ^ d = (c₀ / 2) ^ d * (M.vol / (N : ℝ)) := by
      have hr' : r = (c₀ / 2) / R := by dsimp only [r]; ring
      rw [hr', div_pow, hRd]
      field_simp [M.vol_pos.ne', hN_posR.ne']
    have hden_pos : 0 < M.ahlforsLowerConst * (c₀ / 2) ^ d := by
      have := M.ahlforsLowerConst_pos; positivity
    have hrow_le_B : (∑ j : Fin N, Real.exp (-Real.pi * t * (R * ‖x i - x j‖) ^ 2)) ≤
        K_ball * gaussB M.volMeasure M.basePoint M.vol d N (t / 2) := by
      rw [hrd] at htotal
      dsimp only [K_ball, gaussB]
      have hmul : (M.ahlforsLowerConst * (c₀ / 2) ^ d) * (M.vol / (N : ℝ)) *
          (∑ j : Fin N, Real.exp (-Real.pi * t * (R * ‖x i - x j‖) ^ 2)) ≤
          Real.exp (Real.pi * c₀ ^ 2 / 4) * rowIntegral M.volMeasure M.basePoint (R ^ 2 * (t / 2)) := by
        linarith
      have h1 : (∑ j : Fin N, Real.exp (-Real.pi * t * (R * ‖x i - x j‖) ^ 2)) ≤
          (Real.exp (Real.pi * c₀ ^ 2 / 4) * rowIntegral M.volMeasure M.basePoint (R ^ 2 * (t / 2))) /
            ((M.ahlforsLowerConst * (c₀ / 2) ^ d) * (M.vol / (N : ℝ))) :=
        (le_div_iff₀ (mul_pos hden_pos (div_pos M.vol_pos hN_posR))).mpr (by linarith)
      calc (∑ j : Fin N, Real.exp (-Real.pi * t * (R * ‖x i - x j‖) ^ 2))
          ≤ (Real.exp (Real.pi * c₀ ^ 2 / 4) * rowIntegral M.volMeasure M.basePoint (R ^ 2 * (t / 2))) /
              ((M.ahlforsLowerConst * (c₀ / 2) ^ d) * (M.vol / (N : ℝ))) := h1
        _ = Real.exp (Real.pi * c₀ ^ 2 / 4) / (M.ahlforsLowerConst * (c₀ / 2) ^ d) *
              ((N : ℝ) / M.vol * rowIntegral M.volMeasure M.basePoint (R ^ 2 * (t / 2))) := by
              field_simp [hden_pos.ne', M.vol_pos.ne', hN_posR.ne']
    have hB_le : gaussB M.volMeasure M.basePoint M.vol d N (t / 2) ≤
        C₀ * (2 : ℝ) ^ ((d : ℝ) / 2) * t ^ (-(d : ℝ) / 2) := by
      have h1 := le_trans (hB_bound N hN (t / 2) (by positivity))
        (mul_le_mul_of_nonneg_left (min_le_right _ _) hC₀_pos.le)
      have hpow : (t / 2) ^ (-(d : ℝ) / 2) = (2 : ℝ) ^ ((d : ℝ) / 2) * t ^ (-(d : ℝ) / 2) := by
        rw [Real.div_rpow ht0.le (by norm_num : (0 : ℝ) ≤ 2),
          show -(d : ℝ) / 2 = -((d : ℝ) / 2) by ring,
          Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul, mul_comm]
      rw [hpow] at h1; linarith
    calc (∑ j : Fin N, Real.exp (-Real.pi * t * (R * ‖x i - x j‖) ^ 2))
        ≤ K_ball * gaussB M.volMeasure M.basePoint M.vol d N (t / 2) := hrow_le_B
      _ ≤ K_ball * (C₀ * (2 : ℝ) ^ ((d : ℝ) / 2) * t ^ (-(d : ℝ) / 2)) := by gcongr
      _ = (K_ball * C₀ * (2 : ℝ) ^ ((d : ℝ) / 2)) * t ^ (-(d : ℝ) / 2) := by ring
      _ ≤ C' * t ^ (-(d : ℝ) / 2) := by gcongr; exact le_max_right _ _

/-! ### Section 4 & 5: Separated patch-lattice recovery & Mixed-Hessian small-`t` bound (Lemmas 4.1–4.2) -/

/-- Greedy placement of `k` additional points in `M.carrier` maintaining uniform rescaled
separation `c₀` from all existing points, provided `M.ahlforsUpperConst * c₀^d < 1/2`. -/
lemma greedy_extend_separated {d m N : ℕ} (M : HomogeneousManifold d m) (hd : 1 ≤ d)
    (hN : 1 ≤ N) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hvol : M.ahlforsUpperConst * c₀ ^ d < 1 / 2) :
    ∀ (k : ℕ) (n₀ : ℕ), n₀ + k ≤ N →
      ∀ (init : Fin n₀ → Euc m),
        (∀ i, init i ∈ M.carrier) →
        (∀ i j : Fin n₀, i ≠ j → c₀ ≤ microScale M.vol d N * ‖init i - init j‖) →
        ∃ (ext : Fin (n₀ + k) → Euc m),
          (∀ i : Fin n₀, ext (Fin.castAdd k i) = init i) ∧
          (∀ i, ext i ∈ M.carrier) ∧
          (∀ i j : Fin (n₀ + k), i ≠ j → c₀ ≤ microScale M.vol d N * ‖ext i - ext j‖) := by
  intro k
  induction k with
  | zero =>
    intro n₀ _ init hmem hsep
    exact ⟨init, fun _ => rfl, hmem, hsep⟩
  | succ k ih =>
    intro n₀ hle init hmem hsep
    obtain ⟨prev, hprev_eq, hprev_mem, hprev_sep⟩ := ih n₀ (by omega) init hmem hsep
    -- Find one more point `y ∈ M.carrier` at distance ≥ c₀ / R from all `prev i`
    let R : ℝ := microScale M.vol d N
    have hR_pos : 0 < R := microScale_pos M.vol_pos (by omega)
    let r : ℝ := c₀ / R
    have hr_pos : 0 < r := by positivity
    let covered : Set (Euc m) := ⋃ i : Fin (n₀ + k), (M.carrier ∩ Metric.ball (prev i) r)
    have : IsFiniteMeasure M.volMeasure := M.isFiniteMeasure
    have hcov_lt : (M.volMeasure covered).toReal < M.vol := by
      have h1 : M.volMeasure covered ≤ ∑ i : Fin (n₀ + k), M.volMeasure (M.carrier ∩ Metric.ball (prev i) r) :=
        measure_iUnion_fintype_le M.volMeasure _
      have h2 : (M.volMeasure covered).toReal ≤
          ∑ i : Fin (n₀ + k), (M.volMeasure (M.carrier ∩ Metric.ball (prev i) r)).toReal := by
        rw [← ENNReal.toReal_sum (fun i _ => measure_ne_top M.volMeasure _)]
        exact ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun i _ => measure_ne_top _ _) h1
      have hRd : R ^ d = (N : ℝ) / M.vol := by
        have := microScale_rpow_d M.vol_pos (by omega : 0 < d) (by omega : 0 < N)
        simpa [R, Real.rpow_natCast] using this
      have hball : ∀ i : Fin (n₀ + k),
          (M.volMeasure (M.carrier ∩ Metric.ball (prev i) r)).toReal ≤
            (M.ahlforsUpperConst * c₀ ^ d) * (M.vol / (N : ℝ)) := by
        intro i
        have hu := M.ahlfors_upper (prev i) r hr_pos
        have hrd : r ^ d = c₀ ^ d * (M.vol / (N : ℝ)) := by
          dsimp only [r]; rw [div_pow, hRd]
          have hN_posR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
          field_simp [M.vol_pos.ne', hN_posR.ne']
        rw [hrd] at hu; linarith
      have hN_posR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
      have hnk_lt : ((n₀ + k : ℕ) : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : n₀ + k < N)
      calc (M.volMeasure covered).toReal
          ≤ ∑ _i : Fin (n₀ + k), ((M.ahlforsUpperConst * c₀ ^ d) * (M.vol / (N : ℝ))) :=
            le_trans h2 (Finset.sum_le_sum fun i _ => hball i)
        _ = ((n₀ + k : ℕ) : ℝ) * ((M.ahlforsUpperConst * c₀ ^ d) * (M.vol / (N : ℝ))) := by
            simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
        _ ≤ (N : ℝ) * ((M.ahlforsUpperConst * c₀ ^ d) * (M.vol / (N : ℝ))) := by
            have hnn : 0 ≤ (M.ahlforsUpperConst * c₀ ^ d) * (M.vol / (N : ℝ)) := by
              have := M.ahlforsUpperConst_pos; have := M.vol_pos; positivity
            exact mul_le_mul_of_nonneg_right hnk_lt.le hnn
        _ = (M.ahlforsUpperConst * c₀ ^ d) * M.vol := by field_simp [hN_posR.ne']
        _ < (1 / 2) * M.vol := by nlinarith [M.vol_pos]
        _ < M.vol := by linarith [M.vol_pos]
    have hne : (M.carrier \ covered).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hempty
      have hle' : (M.volMeasure M.carrier).toReal ≤ (M.volMeasure covered).toReal :=
        ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hempty)
      rw [M.vol_eq, ENNReal.toReal_ofReal M.vol_pos.le] at hle'
      linarith
    obtain ⟨y, hyM, hy_not⟩ := hne
    have hy_sep : ∀ i : Fin (n₀ + k), c₀ ≤ R * ‖prev i - y‖ := by
      intro i
      have hnot_ball : y ∉ Metric.ball (prev i) r := fun hmem =>
        hy_not (Set.mem_iUnion.mpr ⟨i, hyM, hmem⟩)
      rw [Metric.mem_ball, dist_eq_norm, not_lt] at hnot_ball
      rw [norm_sub_rev]
      calc c₀ = R * r := by dsimp only [r]; field_simp [hR_pos.ne']
        _ ≤ R * ‖y - prev i‖ := by gcongr
    let ext : Fin (n₀ + (k + 1)) → Euc m :=
      Fin.snoc (α := fun _ => Euc m) prev y
    refine ⟨ext, ?_, ?_, ?_⟩
    · intro i
      have hcast : Fin.castAdd (k + 1) i = Fin.castSucc (Fin.castAdd k i) := by
        ext; simp
      rw [hcast]
      simpa [ext, Fin.snoc_castSucc] using hprev_eq i
    · intro i
      refine Fin.lastCases ?_ ?_ i
      · simpa [ext] using hyM
      · intro j; simpa [ext] using hprev_mem j
    · intro i j
      refine Fin.lastCases ?_ ?_ i
      · refine Fin.lastCases ?_ ?_ j
        · intro hij; exact absurd rfl hij
        · intro j' _
          simp only [ext, Fin.snoc_last, Fin.snoc_castSucc]
          rw [norm_sub_rev]
          exact hy_sep j'
      · intro i'
        refine Fin.lastCases ?_ ?_ j
        · intro _
          simp only [ext, Fin.snoc_last, Fin.snoc_castSucc]
          exact hy_sep i'
        · intro j' hij
          simp only [ext, Fin.snoc_castSucc]
          exact hprev_sep i' j' fun h => hij (by rw [h])

/-- Helper: expanding the normalized cell double-difference integral for a bounded kernel `G`. -/
private lemma cell_double_diff_integral_eq {m : ℕ} (μ : Measure (Euc m)) [IsFiniteMeasure μ]
    (G : Euc m → Euc m → ℝ) (cN : ℝ) (xa xb : Euc m) (Ea Eb : Set (Euc m))
    (hcEa : cN * μ.real Ea = 1) (hcEb : cN * μ.real Eb = 1)
    (hGz : ∀ a : Euc m, IntegrableOn (fun z => G a z) Eb μ)
    (hGw : IntegrableOn (fun w => G w xb) Ea μ)
    (hGwz : IntegrableOn (fun w => ∫ z in Eb, G w z ∂μ) Ea μ) :
    cN ^ 2 * ∫ w in Ea, ∫ z in Eb, (G xa xb - G xa z - G w xb + G w z) ∂μ ∂μ =
      G xa xb - cN * (∫ z in Eb, G xa z ∂μ) - cN * (∫ w in Ea, G w xb ∂μ) +
      cN * cN * (∫ w in Ea, ∫ z in Eb, G w z ∂μ ∂μ) := by
  have hinner : ∀ w : Euc m,
      (∫ z in Eb, (G xa xb - G xa z - G w xb + G w z) ∂μ) =
      μ.real Eb * G xa xb - (∫ z in Eb, G xa z ∂μ) - μ.real Eb * G w xb +
      (∫ z in Eb, G w z ∂μ) := by
    intro w
    have hc1 : IntegrableOn (fun _ : Euc m => G xa xb) Eb μ :=
      integrableOn_const (hs := measure_ne_top _ _)
    have hc2 : IntegrableOn (fun _ : Euc m => G w xb) Eb μ :=
      integrableOn_const (hs := measure_ne_top _ _)
    rw [integral_add (f := fun z => G xa xb - G xa z - G w xb) (g := fun z => G w z)
          ((hc1.sub (hGz xa)).sub hc2) (hGz w),
      integral_sub (f := fun z => G xa xb - G xa z) (g := fun _ => G w xb)
          (hc1.sub (hGz xa)) hc2,
      integral_sub (f := fun _ => G xa xb) (g := fun z => G xa z) hc1 (hGz xa),
      setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul]
  simp_rw [hinner]
  have ha1 : IntegrableOn (fun _ : Euc m => μ.real Eb * G xa xb) Ea μ :=
    integrableOn_const (hs := measure_ne_top _ _)
  have ha2 : IntegrableOn (fun _ : Euc m => ∫ z in Eb, G xa z ∂μ) Ea μ :=
    integrableOn_const (hs := measure_ne_top _ _)
  have ha3 : IntegrableOn (fun w : Euc m => μ.real Eb * G w xb) Ea μ := hGw.const_mul _
  rw [integral_add
        (f := fun w => μ.real Eb * G xa xb - (∫ z in Eb, G xa z ∂μ) - μ.real Eb * G w xb)
        (g := fun w => ∫ z in Eb, G w z ∂μ) ((ha1.sub ha2).sub ha3) hGwz,
    integral_sub
        (f := fun _ => μ.real Eb * G xa xb - ∫ z in Eb, G xa z ∂μ)
        (g := fun w => μ.real Eb * G w xb) (ha1.sub ha2) ha3,
    integral_sub
        (f := fun _ => μ.real Eb * G xa xb) (g := fun _ => ∫ z in Eb, G xa z ∂μ) ha1 ha2,
    setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul, integral_const_mul]
  set va : ℝ := μ.real Ea
  set vb : ℝ := μ.real Eb
  set g0 : ℝ := G xa xb
  set iz : ℝ := ∫ z in Eb, G xa z ∂μ
  set iw : ℝ := ∫ w in Ea, G w xb ∂μ
  set iwz : ℝ := ∫ w in Ea, ∫ z in Eb, G w z ∂μ ∂μ
  calc cN ^ 2 * (va * (vb * g0) - va * iz - vb * iw + iwz)
      = (cN * va) * (cN * vb) * g0 - (cN * va) * (cN * iz) -
          (cN * vb) * (cN * iw) + cN * cN * iwz := by ring
    _ = 1 * 1 * g0 - 1 * (cN * iz) - 1 * (cN * iw) + cN * cN * iwz := by rw [hcEa, hcEb]
    _ = g0 - cN * iz - cN * iw + cN * cN * iwz := by ring

/-- Bochner quadratic decomposition for `gaussD` with respect to a pairwise-disjoint finite
family of measurable cells `E_α ⊆ M.carrier` of equal volume `M.vol / N` and centers `x_α`
(Lemma 4.2(1) Fourier splitting, eqs. 4.7--4.14). -/
lemma gaussD_bochner_cell_decomp {d m N n₀ : ℕ} (M : HomogeneousManifold d m)
    (hN : 1 ≤ N) (hn₀ : n₀ ≤ N) {t : ℝ} (ht : 0 < t)
    (x : Fin N → Euc m) (hx_mem : ∀ i, x i ∈ M.carrier)
    (E : Fin n₀ → Set (Euc m))
    (hE_meas : ∀ α, MeasurableSet (E α))
    (hE_sub : ∀ α, E α ⊆ M.carrier)
    (hE_disj : Pairwise (fun α β => Disjoint (E α) (E β)))
    (hE_vol : ∀ α, M.volMeasure (E α) = ENNReal.ofReal (M.vol / (N : ℝ))) :
    let R : ℝ := microScale M.vol d N
    let M_omit : Set (Euc m) := M.carrier \ (⋃ α : Fin n₀, E α)
    let G : Euc m → Euc m → ℝ := fun a b => Real.exp (-Real.pi * t * (R * ‖a - b‖) ^ 2)
    gaussD M.volMeasure M.basePoint M.vol d x t ≤
      (2 / (N : ℝ)) *
        ∑ α : Fin n₀, ∑ β : Fin n₀,
          ((N : ℝ) / M.vol) ^ 2 *
            ∫ w in E α, ∫ z in E β,
              (G (x ⟨α.1, by omega⟩) (x ⟨β.1, by omega⟩) -
               G (x ⟨α.1, by omega⟩) z -
               G w (x ⟨β.1, by omega⟩) +
               G w z) ∂M.volMeasure ∂M.volMeasure +
      (4 / (N : ℝ)) *
        ∑ i ∈ Finset.univ.filter (fun i : Fin N => n₀ ≤ i.1),
          ∑ j ∈ Finset.univ.filter (fun j : Fin N => n₀ ≤ j.1),
            G (x i) (x j) +
      (4 / (N : ℝ)) *
        ((N : ℝ) / M.vol) ^ 2 *
          ∫ w in M_omit, ∫ z in M_omit, G w z ∂M.volMeasure ∂M.volMeasure := by
  intro R M_omit G
  have hR_pos : 0 < R := microScale_pos M.vol_pos (by omega)
  have hN_posR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  let u : ℝ := R ^ 2 * t
  have hu_pos : 0 < u := by positivity
  have hG_eq : ∀ a b : Euc m, G a b = Real.exp (-Real.pi * u * ‖a - b‖ ^ 2) := by
    intro a b; dsimp only [G, u]; congr 1; ring
  -- Fourier weight `w(ξ) = u^(-m/2) * exp(-π ‖ξ‖^2 / u)`
  let wgt : Euc m → ℝ := fun ξ => u ^ (-(m : ℝ) / 2) * Real.exp (-Real.pi / u * ‖ξ‖ ^ 2)
  have hwgt_pos : ∀ ξ, 0 < wgt ξ := fun ξ => by positivity
  have hwgt_int : Integrable wgt volume := by
    have h := (integrable_gaussian_euc (d := m) (u := 1 / u) (by positivity)).const_mul
      (u ^ (-(m : ℝ) / 2))
    refine h.congr (Eventually.of_forall fun ξ => ?_)
    dsimp only [wgt]; congr 2; ring
  -- Phase `e(ξ, y) = exp(-2πi ⟨ξ, y⟩)`
  let e : Euc m → Euc m → ℂ := fun ξ y =>
    Complex.exp (-2 * Real.pi * Complex.I * (@inner ℝ _ _ ξ y : ℂ))
  have he_norm : ∀ ξ y, ‖e ξ y‖ = 1 := fun ξ y => by
    dsimp only [e]
    rw [show -2 * Real.pi * Complex.I * (@inner ℝ _ _ ξ y : ℂ) =
      ((-2 * Real.pi * @inner ℝ _ _ ξ y : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have he_conj_mul : ∀ ξ a b, e ξ a * starRingEnd ℂ (e ξ b) =
      Complex.exp (-2 * Real.pi * Complex.I * (@inner ℝ _ _ ξ (a - b) : ℂ)) := by
    intro ξ a b
    dsimp only [e]
    rw [← Complex.exp_conj, ← Complex.exp_add]
    congr 1
    simp only [map_mul, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I, inner_sub_right]
    push_cast; ring
  have hkernel : ∀ a b : Euc m,
      (G a b : ℂ) = ∫ ξ : Euc m, (wgt ξ : ℂ) * (e ξ a * starRingEnd ℂ (e ξ b)) ∂volume := by
    intro a b
    rw [hG_eq a b]
    have hrepr := gaussian_fourier_repr hu_pos a b
    have huposC : ((u ^ ((m : ℝ) / 2) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hu_pos _).ne'
    have hmulR : Real.exp (-Real.pi * u * ‖a - b‖ ^ 2) =
        u ^ (-(m : ℝ) / 2) * (u ^ ((m : ℝ) / 2) * Real.exp (-Real.pi * u * ‖a - b‖ ^ 2)) := by
      have hu1 : u ^ (-(m : ℝ) / 2) * u ^ ((m : ℝ) / 2) = 1 := by
        rw [← Real.rpow_add hu_pos]
        have : -(m : ℝ) / 2 + (m : ℝ) / 2 = 0 := by ring
        rw [this, Real.rpow_zero]
      calc Real.exp (-Real.pi * u * ‖a - b‖ ^ 2)
          = 1 * Real.exp (-Real.pi * u * ‖a - b‖ ^ 2) := (one_mul _).symm
        _ = (u ^ (-(m : ℝ) / 2) * u ^ ((m : ℝ) / 2)) * Real.exp (-Real.pi * u * ‖a - b‖ ^ 2) := by rw [hu1]
        _ = u ^ (-(m : ℝ) / 2) * (u ^ ((m : ℝ) / 2) * Real.exp (-Real.pi * u * ‖a - b‖ ^ 2)) := by ring
    have hmul : (Real.exp (-Real.pi * u * ‖a - b‖ ^ 2) : ℂ) =
        ((u ^ (-(m : ℝ) / 2) : ℝ) : ℂ) *
          ((u ^ ((m : ℝ) / 2) * Real.exp (-Real.pi * u * ‖a - b‖ ^ 2) : ℝ) : ℂ) := by
      exact_mod_cast hmulR
    rw [hmul, hrepr, ← integral_const_mul]
    congr 1; ext ξ
    rw [he_conj_mul]
    dsimp only [wgt]
    rw [← mul_assoc]
    congr 1
    conv_rhs => rw [Complex.ofReal_mul, Complex.ofReal_exp]
    congr 2; dsimp only [u]; push_cast; ring
  -- Helper: real quadratic form `∫ ξ, wgt ξ * ‖F ξ‖^2` for finite atomic + measure integrals
  let cN : ℝ := (N : ℝ) / M.vol
  let cNC : ℂ := (cN : ℂ)
  have : IsFiniteMeasure M.volMeasure := M.isFiniteMeasure
  have he_int : ∀ (S : Set (Euc m)) (ξ : Euc m), IntegrableOn (fun y => e ξ y) S M.volMeasure := by
    intro S ξ
    have hcont : Continuous (fun y => e ξ y) := by dsimp only [e]; fun_prop
    exact (Integrable.mono' (integrable_const (1 : ℝ)) hcont.aestronglyMeasurable
      (Eventually.of_forall fun y => by rw [he_norm])).integrableOn
  -- Define Fourier transforms of `μ_N - λ_R`, `ν_ret`, `μ_add`, `λ_omit`
  let F_all : Euc m → ℂ := fun ξ =>
    (∑ i : Fin N, e ξ (x i)) - cNC * ∫ y, e ξ y ∂M.volMeasure
  let F_ret : Euc m → ℂ := fun ξ =>
    ∑ α : Fin n₀, (e ξ (x ⟨α.1, by omega⟩) - cNC * ∫ y in E α, e ξ y ∂M.volMeasure)
  let S_add : Finset (Fin N) := Finset.univ.filter (fun i : Fin N => n₀ ≤ i.1)
  let F_add : Euc m → ℂ := fun ξ => ∑ i ∈ S_add, e ξ (x i)
  let F_omit : Euc m → ℂ := fun ξ => cNC * ∫ y in M_omit, e ξ y ∂M.volMeasure
  -- Exact decomposition `F_all = F_ret + (F_add - F_omit)`
  have hM_omit_meas : MeasurableSet M_omit :=
    M.isCompact.isClosed.measurableSet.diff (MeasurableSet.iUnion hE_meas)
  have hF_split : ∀ ξ : Euc m, F_all ξ = F_ret ξ + (F_add ξ - F_omit ξ) := by
    intro ξ
    -- Split sum over `Fin N` into `< n₀` and `≥ n₀`
    let S_ret : Finset (Fin N) := Finset.univ.filter (fun i : Fin N => i.1 < n₀)
    have hsum_split : (∑ i : Fin N, e ξ (x i)) =
        (∑ α : Fin n₀, e ξ (x ⟨α.1, by omega⟩)) + F_add ξ := by
      have hdisj : Disjoint S_ret S_add := by
        rw [Finset.disjoint_filter]; intro i _ h1 h2; omega
      have hunion : S_ret ∪ S_add = Finset.univ := by
        ext i; simp only [S_ret, S_add, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
          true_and, iff_true]; omega
      rw [← hunion, Finset.sum_union hdisj]
      congr 1
      refine Finset.sum_bij (fun (i : Fin N) (hi : i ∈ S_ret) =>
          (⟨i.1, (Finset.mem_filter.mp hi).2⟩ : Fin n₀)) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro a _ b _ hab; exact Fin.ext (by simpa using congrArg Fin.val hab)
      · intro α _
        exact ⟨⟨α.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, α.2⟩, rfl⟩
      · intro _ _; rfl
    -- Split integral over `M.volMeasure` into `⋃ α, E α` and `M_omit`
    have hint_split : (∫ y, e ξ y ∂M.volMeasure) =
        (∑ α : Fin n₀, ∫ y in E α, e ξ y ∂M.volMeasure) + ∫ y in M_omit, e ξ y ∂M.volMeasure := by
      have hM_ae : M.volMeasure.restrict M.carrier = M.volMeasure :=
        Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr M.vol_compl_zero)
      have hunionE : (⋃ α : Fin n₀, E α) ∪ M_omit = M.carrier := by
        exact Set.union_sdiff_cancel (Set.iUnion_subset hE_sub)
      have hdisjE : Disjoint (⋃ α : Fin n₀, E α) M_omit := disjoint_sdiff_self_right
      have hint_all : Integrable (fun y => e ξ y) M.volMeasure := by
        simpa using he_int Set.univ ξ
      calc (∫ y, e ξ y ∂M.volMeasure)
          = ∫ y in M.carrier, e ξ y ∂M.volMeasure := by rw [hM_ae]
        _ = ∫ y in (⋃ α : Fin n₀, E α) ∪ M_omit, e ξ y ∂M.volMeasure := by rw [hunionE]
        _ = (∫ y in (⋃ α : Fin n₀, E α), e ξ y ∂M.volMeasure) +
              ∫ y in M_omit, e ξ y ∂M.volMeasure :=
            setIntegral_union hdisjE hM_omit_meas hint_all.integrableOn hint_all.integrableOn
        _ = (∑ α : Fin n₀, ∫ y in E α, e ξ y ∂M.volMeasure) +
              ∫ y in M_omit, e ξ y ∂M.volMeasure := by
            congr 1
            have hpw : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin n₀)) : Set (Fin n₀)) E :=
              fun α _ β _ hne => hE_disj hne
            simpa using integral_biUnion_finset Finset.univ (fun α _ => hE_meas α) hpw
              (fun α _ => hint_all.integrableOn)
    dsimp only [F_all, F_ret, F_omit]
    rw [hsum_split, hint_split, Finset.sum_sub_distrib, ← Finset.mul_sum]
    ring
  -- Pointwise norm-squared bound: `‖F_all‖^2 ≤ 2 ‖F_ret‖^2 + 4 ‖F_add‖^2 + 4 ‖F_omit‖^2`
  have hpt_sq : ∀ ξ : Euc m,
      ‖F_all ξ‖ ^ 2 ≤ 2 * ‖F_ret ξ‖ ^ 2 + 4 * ‖F_add ξ‖ ^ 2 + 4 * ‖F_omit ξ‖ ^ 2 := by
    intro ξ
    rw [hF_split ξ]
    have h1 : ‖F_ret ξ + (F_add ξ - F_omit ξ)‖ ^ 2 ≤
        2 * ‖F_ret ξ‖ ^ 2 + 2 * ‖F_add ξ - F_omit ξ‖ ^ 2 := by
      have htri := norm_add_le (F_ret ξ) (F_add ξ - F_omit ξ)
      nlinarith [sq_nonneg (‖F_ret ξ‖ - ‖F_add ξ - F_omit ξ‖), norm_nonneg (F_ret ξ + (F_add ξ - F_omit ξ))]
    have h2 : ‖F_add ξ - F_omit ξ‖ ^ 2 ≤ 2 * ‖F_add ξ‖ ^ 2 + 2 * ‖F_omit ξ‖ ^ 2 := by
      have htri := norm_sub_le (F_add ξ) (F_omit ξ)
      nlinarith [sq_nonneg (‖F_add ξ‖ - ‖F_omit ξ‖), norm_nonneg (F_add ξ - F_omit ξ)]
    linarith
  -- Uniform boundedness of `F_all`, `F_ret`, `F_add`, `F_omit` (for integrability against `wgt`)
  have hnorm_int_le : ∀ (S : Set (Euc m)) (ξ : Euc m),
      ‖∫ y in S, e ξ y ∂M.volMeasure‖ ≤ M.vol := by
    intro S ξ
    calc ‖∫ y in S, e ξ y ∂M.volMeasure‖
        ≤ 1 * M.volMeasure.real S :=
          norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _) fun y _ => (he_norm ξ y).le
      _ ≤ M.volMeasure.real Set.univ := by
          rw [one_mul]; exact measureReal_mono (Set.subset_univ _)
      _ = M.vol := by
          rw [Measure.real_def, volMeasure_univ_eq M, ENNReal.toReal_ofReal M.vol_pos.le]
  have hF_cont : Continuous F_all ∧ Continuous F_ret ∧ Continuous F_add ∧ Continuous F_omit := by
    have hcont_set : ∀ (S : Set (Euc m)), Continuous (fun ξ : Euc m => ∫ y in S, e ξ y ∂M.volMeasure) := by
      intro S
      refine continuous_of_dominated (bound := fun _ => (1 : ℝ)) ?_ ?_ ?_ ?_
      · intro ξ; exact (he_int S ξ).aestronglyMeasurable
      · intro ξ; exact Eventually.of_forall fun y => by rw [he_norm]
      · exact integrableOn_const (hs := measure_ne_top _ _)
      · exact Eventually.of_forall fun y => by dsimp only [e]; fun_prop
    refine ⟨?_, ?_, ?_, ?_⟩
    · have h1 : Continuous (fun ξ => ∑ i : Fin N, e ξ (x i)) :=
        continuous_finsetSum _ fun i _ => by dsimp only [e]; fun_prop
      have h2 : Continuous (fun ξ => cNC * ∫ y, e ξ y ∂M.volMeasure) :=
        continuous_const.mul (by simpa using hcont_set Set.univ)
      exact h1.sub h2
    · exact continuous_finsetSum _ fun α _ =>
        (by dsimp only [e]; fun_prop : Continuous fun ξ => e ξ (x ⟨α.1, by omega⟩)).sub
          (continuous_const.mul (hcont_set (E α)))
    · exact continuous_finsetSum _ fun i _ => by dsimp only [e]; fun_prop
    · exact continuous_const.mul (hcont_set M_omit)
  have hint_sq : ∀ (F : Euc m → ℂ) (B : ℝ), Continuous F → (∀ ξ, ‖F ξ‖ ≤ B) →
      Integrable (fun ξ => wgt ξ * ‖F ξ‖ ^ 2) volume := by
    intro F B hFc hFB
    refine Integrable.mono' (hwgt_int.mul_const (B ^ 2))
      ((hwgt_int.aestronglyMeasurable).mul (hFc.norm.pow 2).aestronglyMeasurable)
      (Eventually.of_forall fun ξ => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hwgt_pos ξ).le (sq_nonneg _))]
    have hB0 : 0 ≤ B := le_trans (norm_nonneg _) (hFB 0)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hFB ξ) 2) (hwgt_pos ξ).le
  have hFall_int : Integrable (fun ξ => wgt ξ * ‖F_all ξ‖ ^ 2) volume :=
    hint_sq F_all ((N : ℝ) + |cN| * M.vol) hF_cont.1 fun ξ => by
      dsimp only [F_all]
      calc ‖(∑ i : Fin N, e ξ (x i)) - cNC * ∫ y, e ξ y ∂M.volMeasure‖
          ≤ ‖∑ i : Fin N, e ξ (x i)‖ + ‖cNC‖ * ‖∫ y, e ξ y ∂M.volMeasure‖ := by
            exact le_trans (norm_sub_le _ _) (by rw [norm_mul])
        _ ≤ (∑ _i : Fin N, (1 : ℝ)) + |cN| * M.vol := by
            gcongr
            · exact le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun i _ => (he_norm ξ (x i)).le)
            · simp [cNC]
            · simpa using hnorm_int_le Set.univ ξ
        _ = (N : ℝ) + |cN| * M.vol := by simp
  have hFret_int : Integrable (fun ξ => wgt ξ * ‖F_ret ξ‖ ^ 2) volume :=
    hint_sq F_ret ((n₀ : ℝ) * (1 + |cN| * M.vol)) hF_cont.2.1 fun ξ => by
      dsimp only [F_ret]
      calc ‖∑ α : Fin n₀, (e ξ (x ⟨α.1, by omega⟩) - cNC * ∫ y in E α, e ξ y ∂M.volMeasure)‖
          ≤ ∑ α : Fin n₀, ‖e ξ (x ⟨α.1, by omega⟩) - cNC * ∫ y in E α, e ξ y ∂M.volMeasure‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _α : Fin n₀, (1 + |cN| * M.vol) := by
            refine Finset.sum_le_sum fun α _ => ?_
            calc ‖e ξ (x ⟨α.1, by omega⟩) - cNC * ∫ y in E α, e ξ y ∂M.volMeasure‖
                ≤ ‖e ξ (x ⟨α.1, by omega⟩)‖ + ‖cNC‖ * ‖∫ y in E α, e ξ y ∂M.volMeasure‖ := by
                  exact le_trans (norm_sub_le _ _) (by rw [norm_mul])
              _ ≤ 1 + |cN| * M.vol := by
                  rw [he_norm]; gcongr
                  · simp [cNC]
                  · exact hnorm_int_le (E α) ξ
        _ = (n₀ : ℝ) * (1 + |cN| * M.vol) := by
            simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring
  have hFadd_int : Integrable (fun ξ => wgt ξ * ‖F_add ξ‖ ^ 2) volume :=
    hint_sq F_add (S_add.card : ℝ) hF_cont.2.2.1 fun ξ => by
      dsimp only [F_add]
      calc ‖∑ i ∈ S_add, e ξ (x i)‖ ≤ ∑ i ∈ S_add, ‖e ξ (x i)‖ := norm_sum_le _ _
        _ = (S_add.card : ℝ) := by simp [he_norm]
  have hFomit_int : Integrable (fun ξ => wgt ξ * ‖F_omit ξ‖ ^ 2) volume :=
    hint_sq F_omit (|cN| * M.vol) hF_cont.2.2.2 fun ξ => by
      dsimp only [F_omit]
      rw [norm_mul, show ‖cNC‖ = |cN| by simp [cNC]]
      gcongr; exact hnorm_int_le M_omit ξ
  -- Integrate the pointwise quadratic bound
  have hquad_int :
      (∫ ξ : Euc m, wgt ξ * ‖F_all ξ‖ ^ 2 ∂volume) ≤
        2 * (∫ ξ : Euc m, wgt ξ * ‖F_ret ξ‖ ^ 2 ∂volume) +
        4 * (∫ ξ : Euc m, wgt ξ * ‖F_add ξ‖ ^ 2 ∂volume) +
        4 * (∫ ξ : Euc m, wgt ξ * ‖F_omit ξ‖ ^ 2 ∂volume) := by
    have hle : ∀ ξ : Euc m, wgt ξ * ‖F_all ξ‖ ^ 2 ≤
        2 * (wgt ξ * ‖F_ret ξ‖ ^ 2) + 4 * (wgt ξ * ‖F_add ξ‖ ^ 2) + 4 * (wgt ξ * ‖F_omit ξ‖ ^ 2) := by
      intro ξ; have := hpt_sq ξ; have := (hwgt_pos ξ).le; nlinarith
    calc (∫ ξ : Euc m, wgt ξ * ‖F_all ξ‖ ^ 2 ∂volume)
        ≤ ∫ ξ : Euc m, (2 * (wgt ξ * ‖F_ret ξ‖ ^ 2) + 4 * (wgt ξ * ‖F_add ξ‖ ^ 2) +
            4 * (wgt ξ * ‖F_omit ξ‖ ^ 2)) ∂volume :=
          integral_mono hFall_int
            (((hFret_int.const_mul 2).add (hFadd_int.const_mul 4)).add (hFomit_int.const_mul 4)) hle
      _ = 2 * (∫ ξ : Euc m, wgt ξ * ‖F_ret ξ‖ ^ 2 ∂volume) +
          4 * (∫ ξ : Euc m, wgt ξ * ‖F_add ξ‖ ^ 2 ∂volume) +
          4 * (∫ ξ : Euc m, wgt ξ * ‖F_omit ξ‖ ^ 2 ∂volume) := by
          rw [integral_add
                (f := fun ξ => 2 * (wgt ξ * ‖F_ret ξ‖ ^ 2) + 4 * (wgt ξ * ‖F_add ξ‖ ^ 2))
                (g := fun ξ => 4 * (wgt ξ * ‖F_omit ξ‖ ^ 2))
                ((hFret_int.const_mul 2).add (hFadd_int.const_mul 4))
                (hFomit_int.const_mul 4),
            integral_add
                (f := fun ξ => 2 * (wgt ξ * ‖F_ret ξ‖ ^ 2))
                (g := fun ξ => 4 * (wgt ξ * ‖F_add ξ‖ ^ 2))
                (hFret_int.const_mul 2) (hFadd_int.const_mul 4),
            integral_const_mul, integral_const_mul, integral_const_mul]
  -- Fubini evaluation helpers:
  -- (a) Pair of points: `∫ ξ, wgt ξ * (e ξ a * conj(e ξ b)) = G a b`
  -- (b) Point and set: `∫ ξ, wgt ξ * (e ξ a * conj(∫ y in S, e ξ y)) = ∫ y in S, G a y`
  -- (c) Two sets: `∫ ξ, wgt ξ * ((∫ w in S₁, e ξ w) * conj(∫ z in S₂, e ξ z)) = ∫ w in S₁, ∫ z in S₂, G w z`
  have hfub_pt_set : ∀ (a : Euc m) (S : Set (Euc m)),
      (∫ ξ : Euc m, (wgt ξ : ℂ) * (e ξ a * starRingEnd ℂ (∫ y in S, e ξ y ∂M.volMeasure)) ∂volume) =
        ((∫ y in S, G a y ∂M.volMeasure : ℝ) : ℂ) := by
    intro a S
    have hconj : ∀ ξ, starRingEnd ℂ (∫ y in S, e ξ y ∂M.volMeasure) =
        ∫ y in S, starRingEnd ℂ (e ξ y) ∂M.volMeasure := fun ξ => (integral_conj).symm
    have h1 : ∀ ξ, (wgt ξ : ℂ) * (e ξ a * starRingEnd ℂ (∫ y in S, e ξ y ∂M.volMeasure)) =
        ∫ y in S, (wgt ξ : ℂ) * (e ξ a * starRingEnd ℂ (e ξ y)) ∂M.volMeasure := by
      intro ξ; rw [hconj ξ, ← integral_const_mul, ← integral_const_mul]
    simp_rw [h1]
    have hprod_int : Integrable (fun p : Euc m × Euc m =>
        (wgt p.1 : ℂ) * (e p.1 a * starRingEnd ℂ (e p.1 p.2)))
        (volume.prod (M.volMeasure.restrict S)) := by
      have hmeas : AEStronglyMeasurable (fun p : Euc m × Euc m =>
          (wgt p.1 : ℂ) * (e p.1 a * starRingEnd ℂ (e p.1 p.2)))
          (volume.prod (M.volMeasure.restrict S)) := by
        have hcont : Continuous (fun p : Euc m × Euc m =>
            (wgt p.1 : ℂ) * (e p.1 a * starRingEnd ℂ (e p.1 p.2))) := by
          dsimp only [wgt, e]; fun_prop
        exact hcont.aestronglyMeasurable
      have hdom : Integrable (fun p : Euc m × Euc m => wgt p.1 * (1 : ℝ))
          (volume.prod (M.volMeasure.restrict S)) :=
        hwgt_int.mul_prod (integrable_const (1 : ℝ))
      refine hdom.mono' hmeas (Eventually.of_forall fun p => ?_)
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hwgt_pos p.1).le,
        he_norm, RCLike.norm_conj, he_norm, mul_one]
    rw [integral_integral_swap hprod_int]
    simp_rw [← hkernel a]
    exact integral_ofReal
  have hfub_set_pt : ∀ (S : Set (Euc m)) (b : Euc m),
      (∫ ξ : Euc m, (wgt ξ : ℂ) * ((∫ w in S, e ξ w ∂M.volMeasure) * starRingEnd ℂ (e ξ b)) ∂volume) =
        ((∫ w in S, G w b ∂M.volMeasure : ℝ) : ℂ) := by
    intro S b
    have h1 : ∀ ξ, (wgt ξ : ℂ) * ((∫ w in S, e ξ w ∂M.volMeasure) * starRingEnd ℂ (e ξ b)) =
        ∫ w in S, (wgt ξ : ℂ) * (e ξ w * starRingEnd ℂ (e ξ b)) ∂M.volMeasure := by
      intro ξ; rw [← integral_mul_const, ← integral_const_mul]
    simp_rw [h1]
    have hprod_int : Integrable (fun p : Euc m × Euc m =>
        (wgt p.1 : ℂ) * (e p.1 p.2 * starRingEnd ℂ (e p.1 b)))
        (volume.prod (M.volMeasure.restrict S)) := by
      have hcont : Continuous (fun p : Euc m × Euc m =>
          (wgt p.1 : ℂ) * (e p.1 p.2 * starRingEnd ℂ (e p.1 b))) := by
        dsimp only [wgt, e]; fun_prop
      have hdom : Integrable (fun p : Euc m × Euc m => wgt p.1 * (1 : ℝ))
          (volume.prod (M.volMeasure.restrict S)) :=
        hwgt_int.mul_prod (integrable_const (1 : ℝ))
      refine hdom.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun p => ?_)
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hwgt_pos p.1).le,
        he_norm, RCLike.norm_conj, he_norm, mul_one]
    rw [integral_integral_swap hprod_int]
    simp_rw [← hkernel _ b]
    exact integral_ofReal
  have hfub_set_set : ∀ (S₁ S₂ : Set (Euc m)),
      (∫ ξ : Euc m, (wgt ξ : ℂ) *
          ((∫ w in S₁, e ξ w ∂M.volMeasure) * starRingEnd ℂ (∫ z in S₂, e ξ z ∂M.volMeasure)) ∂volume) =
        ((∫ w in S₁, ∫ z in S₂, G w z ∂M.volMeasure ∂M.volMeasure : ℝ) : ℂ) := by
    intro S₁ S₂
    have hconj : ∀ ξ, starRingEnd ℂ (∫ z in S₂, e ξ z ∂M.volMeasure) =
        ∫ z in S₂, starRingEnd ℂ (e ξ z) ∂M.volMeasure := fun ξ => (integral_conj).symm
    have h1 : ∀ ξ, (wgt ξ : ℂ) *
        ((∫ w in S₁, e ξ w ∂M.volMeasure) * starRingEnd ℂ (∫ z in S₂, e ξ z ∂M.volMeasure)) =
        ∫ w in S₁, (wgt ξ : ℂ) * (e ξ w * starRingEnd ℂ (∫ z in S₂, e ξ z ∂M.volMeasure)) ∂M.volMeasure := by
      intro ξ; rw [← integral_mul_const, ← integral_const_mul]
    simp_rw [h1]
    have hprod_int : Integrable (fun p : Euc m × Euc m =>
        (wgt p.1 : ℂ) * (e p.1 p.2 * starRingEnd ℂ (∫ z in S₂, e p.1 z ∂M.volMeasure)))
        (volume.prod (M.volMeasure.restrict S₁)) := by
      have hcont_z : Continuous (fun ξ : Euc m => ∫ z in S₂, e ξ z ∂M.volMeasure) := by
        refine continuous_of_dominated (bound := fun _ => (1 : ℝ))
          (fun ξ => (he_int S₂ ξ).aestronglyMeasurable)
          (fun ξ => Eventually.of_forall fun z => by rw [he_norm])
          (integrableOn_const (hs := measure_ne_top _ _))
          (Eventually.of_forall fun z => by dsimp only [e]; fun_prop)
      have hcont : Continuous (fun p : Euc m × Euc m =>
          (wgt p.1 : ℂ) * (e p.1 p.2 * starRingEnd ℂ (∫ z in S₂, e p.1 z ∂M.volMeasure))) := by
        have h1' : Continuous (fun p : Euc m × Euc m => (wgt p.1 : ℂ)) := by
          dsimp only [wgt]; fun_prop
        have h2' : Continuous (fun p : Euc m × Euc m => e p.1 p.2) := by
          dsimp only [e]; fun_prop
        have h3' : Continuous (fun p : Euc m × Euc m =>
            starRingEnd ℂ (∫ z in S₂, e p.1 z ∂M.volMeasure)) :=
          Complex.continuous_conj.comp (hcont_z.comp continuous_fst)
        exact h1'.mul (h2'.mul h3')
      have hdom : Integrable (fun p : Euc m × Euc m => wgt p.1 * M.vol)
          (volume.prod (M.volMeasure.restrict S₁)) :=
        hwgt_int.mul_prod (integrable_const M.vol)
      refine hdom.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun p => ?_)
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hwgt_pos p.1).le,
        he_norm, one_mul, RCLike.norm_conj]
      exact mul_le_mul_of_nonneg_left (hnorm_int_le S₂ p.1) (hwgt_pos p.1).le
    rw [integral_integral_swap hprod_int]
    simp_rw [hfub_pt_set _ S₂]
    exact integral_ofReal
  -- Helper: `((∫ ξ, wgt ξ * ‖F ξ‖^2 : ℝ) : ℂ) = ∫ ξ, wgt ξ * (F ξ * conj (F ξ))`
  have hnormSq_to_complex : ∀ (F : Euc m → ℂ),
      ((∫ ξ : Euc m, wgt ξ * ‖F ξ‖ ^ 2 ∂volume : ℝ) : ℂ) =
        ∫ ξ : Euc m, (wgt ξ : ℂ) * (F ξ * starRingEnd ℂ (F ξ)) ∂volume := by
    intro F
    calc ((∫ ξ : Euc m, wgt ξ * ‖F ξ‖ ^ 2 ∂volume : ℝ) : ℂ)
        = ∫ ξ : Euc m, ((wgt ξ * ‖F ξ‖ ^ 2 : ℝ) : ℂ) ∂volume := integral_ofReal.symm
      _ = ∫ ξ : Euc m, (wgt ξ : ℂ) * (F ξ * starRingEnd ℂ (F ξ)) ∂volume := by
          congr 1; ext ξ
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
          push_cast; rfl
  -- Integrability helpers for the 4 Fubini terms
  have hi_pp : ∀ a b : Euc m, Integrable (fun ξ => (wgt ξ : ℂ) * (e ξ a * starRingEnd ℂ (e ξ b))) volume := by
    intro a b
    refine hwgt_int.mono' (by dsimp only [wgt, e]; fun_prop : Continuous _).aestronglyMeasurable
      (Eventually.of_forall fun ξ => ?_)
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hwgt_pos ξ).le,
      he_norm, RCLike.norm_conj, he_norm, mul_one, mul_one]
  have hcont_set_e : ∀ (S : Set (Euc m)), Continuous (fun ξ : Euc m => ∫ y in S, e ξ y ∂M.volMeasure) := by
    intro S
    refine continuous_of_dominated (bound := fun _ => (1 : ℝ))
      (fun ξ => (he_int S ξ).aestronglyMeasurable)
      (fun ξ => Eventually.of_forall fun y => by rw [he_norm])
      (integrableOn_const (hs := measure_ne_top _ _))
      (Eventually.of_forall fun y => by dsimp only [e]; fun_prop)
  have hi_ps : ∀ (a : Euc m) (S : Set (Euc m)),
      Integrable (fun ξ => (wgt ξ : ℂ) * (e ξ a * starRingEnd ℂ (∫ y in S, e ξ y ∂M.volMeasure))) volume := by
    intro a S
    refine (hwgt_int.mul_const M.vol).mono'
      (((by dsimp only [wgt]; fun_prop : Continuous _).mul
        ((by dsimp only [e]; fun_prop : Continuous _).mul (Complex.continuous_conj.comp (hcont_set_e S)))).aestronglyMeasurable)
      (Eventually.of_forall fun ξ => ?_)
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hwgt_pos ξ).le,
      he_norm, one_mul, RCLike.norm_conj]
    exact mul_le_mul_of_nonneg_left (hnorm_int_le S ξ) (hwgt_pos ξ).le
  have hi_sp : ∀ (S : Set (Euc m)) (b : Euc m),
      Integrable (fun ξ => (wgt ξ : ℂ) * ((∫ w in S, e ξ w ∂M.volMeasure) * starRingEnd ℂ (e ξ b))) volume := by
    intro S b
    refine (hwgt_int.mul_const M.vol).mono'
      (((by dsimp only [wgt]; fun_prop : Continuous _).mul
        ((hcont_set_e S).mul (Complex.continuous_conj.comp (by dsimp only [e]; fun_prop : Continuous _)))).aestronglyMeasurable)
      (Eventually.of_forall fun ξ => ?_)
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hwgt_pos ξ).le,
      RCLike.norm_conj, he_norm, mul_one]
    exact mul_le_mul_of_nonneg_left (hnorm_int_le S ξ) (hwgt_pos ξ).le
  have hi_ss : ∀ (S₁ S₂ : Set (Euc m)),
      Integrable (fun ξ => (wgt ξ : ℂ) * ((∫ w in S₁, e ξ w ∂M.volMeasure) *
        starRingEnd ℂ (∫ z in S₂, e ξ z ∂M.volMeasure))) volume := by
    intro S₁ S₂
    refine (hwgt_int.mul_const (M.vol * M.vol)).mono'
      (((by dsimp only [wgt]; fun_prop : Continuous _).mul
        ((hcont_set_e S₁).mul (Complex.continuous_conj.comp (hcont_set_e S₂)))).aestronglyMeasurable)
      (Eventually.of_forall fun ξ => ?_)
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hwgt_pos ξ).le,
      RCLike.norm_conj]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (hnorm_int_le S₁ ξ) (hnorm_int_le S₂ ξ) (norm_nonneg _) M.vol_pos.le)
      (hwgt_pos ξ).le
  have hconj_c : starRingEnd ℂ cNC = cNC := Complex.conj_ofReal cN
  -- Evaluate the 4 integrals in terms of `G`!
  -- (1) `F_all` -> `N * gaussD`
  have hEval_all : (∫ ξ : Euc m, wgt ξ * ‖F_all ξ‖ ^ 2 ∂volume) =
      (N : ℝ) * gaussD M.volMeasure M.basePoint M.vol d x t := by
    apply Complex.ofReal_injective
    rw [hnormSq_to_complex F_all]
    have hexpand : ∀ ξ, (wgt ξ : ℂ) * (F_all ξ * starRingEnd ℂ (F_all ξ)) =
        (∑ i : Fin N, ∑ j : Fin N, (wgt ξ : ℂ) * (e ξ (x i) * starRingEnd ℂ (e ξ (x j)))) -
        (cNC * ∑ i : Fin N, (wgt ξ : ℂ) * (e ξ (x i) * starRingEnd ℂ (∫ y in Set.univ, e ξ y ∂M.volMeasure))) -
        (cNC * ∑ j : Fin N, (wgt ξ : ℂ) * ((∫ w in Set.univ, e ξ w ∂M.volMeasure) * starRingEnd ℂ (e ξ (x j)))) +
        (cNC * cNC * ((wgt ξ : ℂ) * ((∫ w in Set.univ, e ξ w ∂M.volMeasure) *
          starRingEnd ℂ (∫ z in Set.univ, e ξ z ∂M.volMeasure)))) := by
      intro ξ
      dsimp only [F_all]
      simp only [Measure.restrict_univ, map_sub, map_mul, map_sum, hconj_c]
      have h1 : (∑ i : Fin N, e ξ (x i)) * (∑ j : Fin N, starRingEnd ℂ (e ξ (x j))) =
          ∑ i : Fin N, ∑ j : Fin N, e ξ (x i) * starRingEnd ℂ (e ξ (x j)) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
      have h2 : (wgt ξ : ℂ) * (∑ i : Fin N, ∑ j : Fin N, e ξ (x i) * starRingEnd ℂ (e ξ (x j))) =
          ∑ i : Fin N, ∑ j : Fin N, (wgt ξ : ℂ) * (e ξ (x i) * starRingEnd ℂ (e ξ (x j))) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
      have h3 : (wgt ξ : ℂ) * ((∑ i : Fin N, e ξ (x i)) *
          (cNC * starRingEnd ℂ (∫ y, e ξ y ∂M.volMeasure))) =
          cNC * ∑ i : Fin N, (wgt ξ : ℂ) * (e ξ (x i) * starRingEnd ℂ (∫ y, e ξ y ∂M.volMeasure)) := by
        rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
      have h4 : (wgt ξ : ℂ) * ((cNC * ∫ w, e ξ w ∂M.volMeasure) *
          ∑ j : Fin N, starRingEnd ℂ (e ξ (x j))) =
          cNC * ∑ j : Fin N, (wgt ξ : ℂ) * ((∫ w, e ξ w ∂M.volMeasure) * starRingEnd ℂ (e ξ (x j))) := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      calc (wgt ξ : ℂ) * (((∑ i : Fin N, e ξ (x i)) - cNC * ∫ y, e ξ y ∂M.volMeasure) *
            ((∑ j : Fin N, starRingEnd ℂ (e ξ (x j))) - cNC * starRingEnd ℂ (∫ z, e ξ z ∂M.volMeasure)))
          = (wgt ξ : ℂ) * ((∑ i : Fin N, e ξ (x i)) * (∑ j : Fin N, starRingEnd ℂ (e ξ (x j)))) -
            (wgt ξ : ℂ) * ((∑ i : Fin N, e ξ (x i)) * (cNC * starRingEnd ℂ (∫ z, e ξ z ∂M.volMeasure))) -
            (wgt ξ : ℂ) * ((cNC * ∫ w, e ξ w ∂M.volMeasure) * (∑ j : Fin N, starRingEnd ℂ (e ξ (x j)))) +
            cNC * cNC * ((wgt ξ : ℂ) * ((∫ w, e ξ w ∂M.volMeasure) * starRingEnd ℂ (∫ z, e ξ z ∂M.volMeasure))) := by
              ring
        _ = _ := by rw [h1, h2, h3, h4]
    simp_rw [hexpand]
    have hI1 : Integrable (fun ξ => ∑ i : Fin N, ∑ j : Fin N,
        (wgt ξ : ℂ) * (e ξ (x i) * starRingEnd ℂ (e ξ (x j)))) volume :=
      integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi_pp (x i) (x j)
    have hI2 : Integrable (fun ξ => cNC * ∑ i : Fin N,
        (wgt ξ : ℂ) * (e ξ (x i) * starRingEnd ℂ (∫ y in Set.univ, e ξ y ∂M.volMeasure))) volume :=
      (integrable_finsetSum _ fun i _ => hi_ps (x i) Set.univ).const_mul _
    have hI3 : Integrable (fun ξ => cNC * ∑ j : Fin N,
        (wgt ξ : ℂ) * ((∫ w in Set.univ, e ξ w ∂M.volMeasure) * starRingEnd ℂ (e ξ (x j)))) volume :=
      (integrable_finsetSum _ fun j _ => hi_sp Set.univ (x j)).const_mul _
    have hI4 : Integrable (fun ξ => cNC * cNC * ((wgt ξ : ℂ) *
        ((∫ w in Set.univ, e ξ w ∂M.volMeasure) *
          starRingEnd ℂ (∫ z in Set.univ, e ξ z ∂M.volMeasure)))) volume :=
      (hi_ss Set.univ Set.univ).const_mul _
    rw [integral_add
          (f := fun ξ =>
            (∑ i : Fin N, ∑ j : Fin N, (wgt ξ : ℂ) * (e ξ (x i) * starRingEnd ℂ (e ξ (x j)))) -
            (cNC * ∑ i : Fin N, (wgt ξ : ℂ) * (e ξ (x i) * starRingEnd ℂ (∫ y in Set.univ, e ξ y ∂M.volMeasure))) -
            (cNC * ∑ j : Fin N, (wgt ξ : ℂ) * ((∫ w in Set.univ, e ξ w ∂M.volMeasure) * starRingEnd ℂ (e ξ (x j)))))
          (g := fun ξ => cNC * cNC * ((wgt ξ : ℂ) *
            ((∫ w in Set.univ, e ξ w ∂M.volMeasure) * starRingEnd ℂ (∫ z in Set.univ, e ξ z ∂M.volMeasure))))
          ((hI1.sub hI2).sub hI3) hI4,
      integral_sub
          (f := fun ξ =>
            (∑ i : Fin N, ∑ j : Fin N, (wgt ξ : ℂ) * (e ξ (x i) * starRingEnd ℂ (e ξ (x j)))) -
            (cNC * ∑ i : Fin N, (wgt ξ : ℂ) * (e ξ (x i) * starRingEnd ℂ (∫ y in Set.univ, e ξ y ∂M.volMeasure))))
          (g := fun ξ => cNC * ∑ j : Fin N, (wgt ξ : ℂ) * ((∫ w in Set.univ, e ξ w ∂M.volMeasure) * starRingEnd ℂ (e ξ (x j))))
          (hI1.sub hI2) hI3,
      integral_sub
          (f := fun ξ => ∑ i : Fin N, ∑ j : Fin N, (wgt ξ : ℂ) * (e ξ (x i) * starRingEnd ℂ (e ξ (x j))))
          (g := fun ξ => cNC * ∑ i : Fin N, (wgt ξ : ℂ) * (e ξ (x i) * starRingEnd ℂ (∫ y in Set.univ, e ξ y ∂M.volMeasure)))
          hI1 hI2,
      integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi_pp (x i) (x j),
      integral_const_mul, integral_finsetSum _ fun i _ => hi_ps (x i) Set.univ,
      integral_const_mul, integral_finsetSum _ fun j _ => hi_sp Set.univ (x j),
      integral_const_mul, hfub_set_set Set.univ Set.univ]
    simp_rw [integral_finsetSum _ fun j _ => hi_pp _ (x j), ← hkernel, hfub_pt_set _ Set.univ,
      hfub_set_pt Set.univ _]
    have hrow_pt : ∀ a ∈ M.carrier, (∫ y in Set.univ, G a y ∂M.volMeasure) =
        rowIntegral M.volMeasure M.basePoint u := by
      intro a ha
      simp only [Measure.restrict_univ]
      simpa only [hG_eq, rowIntegral] using rowIntegral_eq_basePoint M ha u
    have hrow_pt_symm : ∀ b ∈ M.carrier, (∫ w in Set.univ, G w b ∂M.volMeasure) =
        rowIntegral M.volMeasure M.basePoint u := by
      intro b hb
      have hsym : ∀ w, G w b = G b w := fun w => by dsimp only [G]; rw [norm_sub_rev]
      simp_rw [hsym]
      exact hrow_pt b hb
    have hdouble : (∫ w in Set.univ, ∫ z in Set.univ, G w z ∂M.volMeasure ∂M.volMeasure) =
        M.vol * rowIntegral M.volMeasure M.basePoint u := by
      simp only [Measure.restrict_univ]
      have hae : ∀ᵐ w ∂M.volMeasure, (∫ z, G w z ∂M.volMeasure) =
          rowIntegral M.volMeasure M.basePoint u := by
        filter_upwards [ae_iff.mpr M.vol_compl_zero] with w hw
        simpa [Measure.restrict_univ] using hrow_pt w hw
      rw [integral_congr_ae hae, integral_const_volMeasure M]
    simp_rw [fun i => hrow_pt (x i) (hx_mem i), fun j => hrow_pt_symm (x j) (hx_mem j)]
    rw [hdouble]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hreal_all :
        (∑ i : Fin N, ∑ j : Fin N, G (x i) (x j)) -
          cN * ((N : ℝ) * rowIntegral M.volMeasure M.basePoint u) -
          cN * ((N : ℝ) * rowIntegral M.volMeasure M.basePoint u) +
          cN * cN * (M.vol * rowIntegral M.volMeasure M.basePoint u) =
        (N : ℝ) * gaussD M.volMeasure M.basePoint M.vol d x t := by
      dsimp only [gaussD, gaussH, gaussB, cN, G, R, u]
      field_simp [hN_posR.ne', M.vol_pos.ne']
      ring
    dsimp only [cNC]
    exact_mod_cast hreal_all
  -- (2) `F_ret` -> double-difference sum over `(α, β)`
  have hEval_ret : (∫ ξ : Euc m, wgt ξ * ‖F_ret ξ‖ ^ 2 ∂volume) =
      ∑ α : Fin n₀, ∑ β : Fin n₀,
        cN ^ 2 * ∫ w in E α, ∫ z in E β,
          (G (x ⟨α.1, by omega⟩) (x ⟨β.1, by omega⟩) -
           G (x ⟨α.1, by omega⟩) z -
           G w (x ⟨β.1, by omega⟩) +
           G w z) ∂M.volMeasure ∂M.volMeasure := by
    apply Complex.ofReal_injective
    rw [hnormSq_to_complex F_ret]
    let term : Fin n₀ → Fin n₀ → Euc m → ℂ := fun α β ξ =>
      (wgt ξ : ℂ) * (e ξ (x ⟨α.1, by omega⟩) * starRingEnd ℂ (e ξ (x ⟨β.1, by omega⟩))) -
      cNC * ((wgt ξ : ℂ) * (e ξ (x ⟨α.1, by omega⟩) * starRingEnd ℂ (∫ z in E β, e ξ z ∂M.volMeasure))) -
      cNC * ((wgt ξ : ℂ) * ((∫ w in E α, e ξ w ∂M.volMeasure) * starRingEnd ℂ (e ξ (x ⟨β.1, by omega⟩)))) +
      (cNC * cNC) * ((wgt ξ : ℂ) * ((∫ w in E α, e ξ w ∂M.volMeasure) *
        starRingEnd ℂ (∫ z in E β, e ξ z ∂M.volMeasure)))
    have hterm_int : ∀ α β : Fin n₀, Integrable (term α β) volume := fun α β =>
      (((hi_pp _ _).sub ((hi_ps _ _).const_mul _)).sub ((hi_sp _ _).const_mul _)).add
        ((hi_ss _ _).const_mul _)
    have hexpand : ∀ ξ, (wgt ξ : ℂ) * (F_ret ξ * starRingEnd ℂ (F_ret ξ)) =
        ∑ α : Fin n₀, ∑ β : Fin n₀, term α β ξ := by
      intro ξ
      dsimp only [F_ret, term]
      rw [map_sum, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun β _ => ?_
      simp only [map_sub, map_mul, hconj_c]
      ring
    simp_rw [hexpand]
    rw [integral_finsetSum _ fun α _ => integrable_finsetSum _ fun β _ => hterm_int α β]
    push_cast
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [integral_finsetSum _ fun β _ => hterm_int α β]
    refine Finset.sum_congr rfl fun β _ => ?_
    let xa : Euc m := x ⟨α.1, by omega⟩
    let xb : Euc m := x ⟨β.1, by omega⟩
    let t1 : Euc m → ℂ := fun ξ => (wgt ξ : ℂ) * (e ξ xa * starRingEnd ℂ (e ξ xb))
    let t2 : Euc m → ℂ := fun ξ => cNC * ((wgt ξ : ℂ) * (e ξ xa * starRingEnd ℂ (∫ z in E β, e ξ z ∂M.volMeasure)))
    let t3 : Euc m → ℂ := fun ξ => cNC * ((wgt ξ : ℂ) * ((∫ w in E α, e ξ w ∂M.volMeasure) * starRingEnd ℂ (e ξ xb)))
    let t4 : Euc m → ℂ := fun ξ => (cNC * cNC) * ((wgt ξ : ℂ) * ((∫ w in E α, e ξ w ∂M.volMeasure) *
        starRingEnd ℂ (∫ z in E β, e ξ z ∂M.volMeasure)))
    have ht1 : Integrable t1 volume := hi_pp xa xb
    have ht2 : Integrable t2 volume := (hi_ps xa (E β)).const_mul cNC
    have ht3 : Integrable t3 volume := (hi_sp (E α) xb).const_mul cNC
    have ht4 : Integrable t4 volume := (hi_ss (E α) (E β)).const_mul (cNC * cNC)
    have hterm_eq : (∫ ξ : Euc m, term α β ξ ∂volume) =
        (∫ ξ, t1 ξ ∂volume) - (∫ ξ, t2 ξ ∂volume) - (∫ ξ, t3 ξ ∂volume) + (∫ ξ, t4 ξ ∂volume) := by
      change ∫ ξ, (t1 ξ - t2 ξ - t3 ξ + t4 ξ) ∂volume = _
      rw [integral_add (f := fun ξ => t1 ξ - t2 ξ - t3 ξ) (g := t4) ((ht1.sub ht2).sub ht3) ht4,
        integral_sub (f := fun ξ => t1 ξ - t2 ξ) (g := t3) (ht1.sub ht2) ht3,
        integral_sub (f := t1) (g := t2) ht1 ht2]
    rw [hterm_eq]
    dsimp only [t1, t2, t3, t4]
    rw [integral_const_mul, integral_const_mul, integral_const_mul,
      ← hkernel xa xb, hfub_pt_set xa (E β), hfub_set_pt (E α) xb, hfub_set_set (E α) (E β)]
    -- Rewrite the 4 real terms as `cN^2 * ∫ w in E α, ∫ z in E β, (G x_α x_β - G x_α z - G w x_β + G w z)`
    have hE_real : ∀ γ : Fin n₀, M.volMeasure.real (E γ) = M.vol / (N : ℝ) := fun γ => by
      rw [Measure.real_def, hE_vol γ, ENNReal.toReal_ofReal (div_nonneg M.vol_pos.le hN_posR.le)]
    have hcN_mul : ∀ γ : Fin n₀, cN * M.volMeasure.real (E γ) = 1 := fun γ => by
      rw [hE_real γ]; dsimp only [cN]; field_simp [M.vol_pos.ne', hN_posR.ne']
    have hG_int_z : ∀ a : Euc m, IntegrableOn (fun z => G a z) (E β) M.volMeasure := fun a => by
      have h := integrable_exp_volMeasure M a hu_pos.le
      exact (h.congr (Eventually.of_forall fun z => (hG_eq a z).symm)).integrableOn
    have hG_int_w : ∀ b : Euc m, IntegrableOn (fun w => G w b) (E α) M.volMeasure := fun b => by
      have h := integrable_exp_volMeasure M b hu_pos.le
      refine (h.congr (Eventually.of_forall fun w => ?_)).integrableOn
      dsimp only; rw [← hG_eq b w]; dsimp only [G]; rw [norm_sub_rev]
    have hG_int_wz : IntegrableOn (fun w => ∫ z in E β, G w z ∂M.volMeasure) (E α) M.volMeasure := by
      have hG_le1 : ∀ w z : Euc m, G w z ≤ 1 := fun w z =>
        Real.exp_le_one_iff.mpr (by
          have h1 : 0 ≤ Real.pi * t * (R * ‖w - z‖) ^ 2 := by positivity
          have h2 : -Real.pi * t * (R * ‖w - z‖) ^ 2 = -(Real.pi * t * (R * ‖w - z‖) ^ 2) := by ring
          linarith)
      have hcont : Continuous (fun w : Euc m => ∫ z in E β, G w z ∂M.volMeasure) := by
        refine continuous_of_dominated (bound := fun _ => (1 : ℝ)) ?_ ?_ ?_ ?_
        · intro w; exact (hG_int_z w).aestronglyMeasurable
        · intro w; exact Eventually.of_forall fun z => by
            rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact hG_le1 w z
        · exact integrableOn_const (hs := measure_ne_top _ _)
        · exact Eventually.of_forall fun z => by dsimp only [G]; fun_prop
      exact (Integrable.mono' (integrable_const M.vol) hcont.aestronglyMeasurable
        (Eventually.of_forall fun w => by
          calc ‖∫ z in E β, G w z ∂M.volMeasure‖
              ≤ 1 * M.volMeasure.real (E β) :=
                norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _) fun z _ => by
                  rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact hG_le1 w z
            _ ≤ M.vol := by
                rw [one_mul, hE_real β]
                have h1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
                exact div_le_self M.vol_pos.le h1)).integrableOn
    have hreal_id := cell_double_diff_integral_eq M.volMeasure G cN xa xb (E α) (E β)
      (hcN_mul α) (hcN_mul β) hG_int_z (hG_int_w xb) hG_int_wz
    dsimp only [cNC]
    exact_mod_cast hreal_id.symm
  -- (3) `F_add` -> double sum over `S_add`
  have hEval_add : (∫ ξ : Euc m, wgt ξ * ‖F_add ξ‖ ^ 2 ∂volume) =
      ∑ i ∈ S_add, ∑ j ∈ S_add, G (x i) (x j) := by
    apply Complex.ofReal_injective
    rw [hnormSq_to_complex F_add]
    have hexpand : ∀ ξ, (wgt ξ : ℂ) * (F_add ξ * starRingEnd ℂ (F_add ξ)) =
        ∑ i ∈ S_add, ∑ j ∈ S_add, (wgt ξ : ℂ) * (e ξ (x i) * starRingEnd ℂ (e ξ (x j))) := by
      intro ξ; dsimp only [F_add]
      rw [map_sum, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
    simp_rw [hexpand]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi_pp (x i) (x j)]
    simp_rw [integral_finsetSum _ fun j _ => hi_pp _ (x j), ← hkernel]
    push_cast; rfl
  -- (4) `F_omit` -> double integral over `M_omit`
  have hEval_omit : (∫ ξ : Euc m, wgt ξ * ‖F_omit ξ‖ ^ 2 ∂volume) =
      cN ^ 2 * ∫ w in M_omit, ∫ z in M_omit, G w z ∂M.volMeasure ∂M.volMeasure := by
    apply Complex.ofReal_injective
    rw [hnormSq_to_complex F_omit]
    have hexpand : ∀ ξ, (wgt ξ : ℂ) * (F_omit ξ * starRingEnd ℂ (F_omit ξ)) =
        (cNC * cNC) * ((wgt ξ : ℂ) * ((∫ w in M_omit, e ξ w ∂M.volMeasure) *
          starRingEnd ℂ (∫ z in M_omit, e ξ z ∂M.volMeasure))) := by
      intro ξ; dsimp only [F_omit]; simp only [map_mul, hconj_c]; ring
    simp_rw [hexpand]
    rw [integral_const_mul, hfub_set_set M_omit M_omit]
    dsimp only [cNC]; push_cast; ring
  -- Combine `hquad_int` with the 4 evaluations and divide by `N`!
  rw [hEval_all, hEval_ret, hEval_add, hEval_omit] at hquad_int
  have hdiv : gaussD M.volMeasure M.basePoint M.vol d x t ≤
      (2 * (∑ α : Fin n₀, ∑ β : Fin n₀,
        cN ^ 2 * ∫ w in E α, ∫ z in E β,
          (G (x ⟨α.1, by omega⟩) (x ⟨β.1, by omega⟩) -
           G (x ⟨α.1, by omega⟩) z -
           G w (x ⟨β.1, by omega⟩) +
           G w z) ∂M.volMeasure ∂M.volMeasure) +
       4 * (∑ i ∈ S_add, ∑ j ∈ S_add, G (x i) (x j)) +
       4 * (cN ^ 2 * ∫ w in M_omit, ∫ z in M_omit, G w z ∂M.volMeasure ∂M.volMeasure)) / (N : ℝ) := by
    rw [le_div_iff₀ hN_posR]; linarith
  calc gaussD M.volMeasure M.basePoint M.vol d x t
      ≤ _ := hdiv
    _ = _ := by dsimp only [cN, S_add]; ring

end SphericalCrystallization
