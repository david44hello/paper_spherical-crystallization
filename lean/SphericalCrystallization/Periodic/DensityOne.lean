-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SphericalCrystallization.Periodic.Definitions
import SphericalCrystallization.Periodic.Energy
import SphericalCrystallization.Periodic.Gaussian
import Mathlib.Tactic

/-! # Universal optimality for periodic sets from the theorem for sets of density one -/

public section

namespace SphericalCrystallization

open scoped Topology ENNReal
open Filter

private theorem one_le_periodicGaussianEnergy {m : ℕ} (hm : 0 < m) {LBasis : Matrix (Fin 2) (Fin 2) ℝ}
    (hdet : LBasis.det ≠ 0) (F : Fin m → Euc 2) {t : ℝ} (ht : 0 < t) :
    1 ≤ periodicGaussianEnergy LBasis F t := by
  have hsum : ∀ i j : Fin m, Summable fun v : Fin 2 → ℤ =>
      Real.exp (-Real.pi * t * ‖F i - F j - periodVector LBasis v‖ ^ 2) :=
    fun i j => summable_gaussian_shiftedLattice hdet _ ht
  have hnn : ∀ i j : Fin m, 0 ≤ ∑' v : Fin 2 → ℤ, Real.exp (-Real.pi * t * ‖F i - F j - periodVector LBasis v‖ ^ 2) :=
    fun i j => tsum_nonneg fun _ => (Real.exp_pos _).le
  have hself : ∀ i : Fin m, 1 ≤ ∑ j : Fin m, ∑' v : Fin 2 → ℤ,
      Real.exp (-Real.pi * t * ‖F i - F j - periodVector LBasis v‖ ^ 2) := by
    intro i
    refine le_trans ?_ (Finset.single_le_sum (fun j _ => hnn i j) (Finset.mem_univ i))
    refine le_trans (le_of_eq ?_) ((hsum i i).le_tsum 0 fun _ _ => (Real.exp_pos _).le)
    have h0 : periodVector LBasis 0 = 0 := by
      simp only [periodVector, Pi.zero_apply, Int.cast_zero]
      rw [show (fun _ : Fin 2 => (0 : ℝ)) = 0 from rfl, Matrix.mulVec_zero, map_zero]
    rw [h0, sub_self, sub_zero, norm_zero]
    norm_num
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hcard : (m : ℝ) ≤ ∑ i : Fin m, ∑ j : Fin m, ∑' v : Fin 2 → ℤ,
      Real.exp (-Real.pi * t * ‖F i - F j - periodVector LBasis v‖ ^ 2) := by
    calc (m : ℝ) = ∑ _i : Fin m, (1 : ℝ) := by simp
      _ ≤ _ := Finset.sum_le_sum fun i _ => hself i
  change 1 ≤ 1 / (m : ℝ) * _
  rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hm', one_mul]
  exact hcard

/-- **The step from sets of density one to periodic sets.** If the triangular lattice has the smallest Gaussian
energies among all sets of density one in the plane, with lower limits of averages over disks, then it has the
smallest Gaussian energies among all periodic sets of density one. -/
theorem gaussianUniversalOptimality_triangularLattice_of_densityOne
    (h : ∀ (C : Set (Euc 2)) (t : ℝ), 0 < t → DensityOne C →
      triangularEnergy (gaussPotential t) ≤ liminf (diskEnergy (gaussPotential t) C) atTop) :
    GaussianUniversalOptimality triangularLattice := by
  intro m hm LBasis hdet F hF t ht
  have hdet0 : LBasis.det ≠ 0 := by
    intro h0
    rw [h0, abs_zero] at hdet
    exact hm.ne' (by exact_mod_cast hdet.symm)
  have h1 := h (periodicSet LBasis F) t ht (densityOne_periodicSet hm hdet hF)
  have h2 := h1.trans (liminf_diskEnergy_periodicSet_le hm hdet hF ht)
  rw [triangularEnergy_gaussPotential ht] at h2
  have h3 := one_le_periodicGaussianEnergy hm hdet0 F ht
  have h4 := (ENNReal.ofReal_le_ofReal_iff (by linarith)).mp h2
  linarith

end SphericalCrystallization
