-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SphericalCrystallization.Core.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # The microscopic scale tends to infinity -/

public section

namespace SphericalCrystallization

open Filter

theorem tendsto_microScale {A : ℝ} {d : ℕ} (hA : 0 < A) (hd : 1 ≤ d) :
    Tendsto (fun N : ℕ => microScale A d N) atTop atTop := by
  have hd0 : (0 : ℝ) < 1 / (d : ℝ) := by
    have : (0 : ℝ) < d := by exact_mod_cast hd
    positivity
  exact (tendsto_rpow_atTop hd0).comp
    (tendsto_natCast_atTop_atTop.atTop_div_const hA)

theorem exists_le_microScale {A : ℝ} {d : ℕ} (hA : 0 < A) (hd : 1 ≤ d) (K : ℝ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → K ≤ microScale A d N :=
  eventually_atTop.mp ((tendsto_microScale hA hd).eventually_ge_atTop K)

theorem microScale_pow {A : ℝ} {d : ℕ} (hA : 0 < A) (hd : 1 ≤ d) (N : ℕ) :
    microScale A d N ^ d = (N : ℝ) / A := by
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  rw [microScale, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), one_div,
    inv_mul_cancel₀ hd0, Real.rpow_one]

end SphericalCrystallization
