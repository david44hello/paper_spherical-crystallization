-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SphericalCrystallization.Periodic.Definitions
import SphericalCrystallization.Periodic.DensityOne
import SphericalCrystallization.External.Triangular.Energy.Gaussian
import Mathlib.Tactic

/-! # Universal optimality of the triangular lattice for Gaussians and periodic sets -/

public section

namespace SphericalCrystallization

open scoped Topology ENNReal
open Filter

private theorem triangularPoint_eq (n : Fin 2 → ℤ) :
    OAI.TriangularUniversal.triangularPoint (n 0, n 1) = triangularLattice.point n := by
  ext i
  fin_cases i <;>
    simp [OAI.TriangularUniversal.triangularPoint, UnitLattice.point, triangularLattice, triangularBasis, hexMinDist,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

private theorem triangularLattice_eq : OAI.TriangularUniversal.triangularLattice = triangularLattice.pointSet := by
  ext x
  constructor
  · rintro ⟨⟨j, k⟩, rfl⟩
    exact ⟨![j, k], (triangularPoint_eq ![j, k]).symm⟩
  · rintro ⟨n, rfl⟩
    exact ⟨(n 0, n 1), triangularPoint_eq n⟩

/-- **Universal optimality of the triangular lattice for Gaussians:** among all periodic sets of density `1` in the
plane the triangular lattice has the smallest energy for every Gaussian. -/
theorem gaussianUniversalOptimality_triangularLattice : GaussianUniversalOptimality triangularLattice := by
  refine gaussianUniversalOptimality_triangularLattice_of_densityOne fun C t ht hC => ?_
  have h := OAI.AtomicTriangular.gaussian_energy_bound (C := C) hC t ht
  rw [OAI.AtomicTriangular.latticeEnergy_eq_support, OAI.TriangularUniversal.latticeEnergy,
    triangularLattice_eq] at h
  exact h

/-- For `d = 2` universal optimality is proved, so only `d = 8` and `d = 24` need the published result. -/
theorem IsMagicLattice.gaussianUniversalOptimality {d : ℕ} {Λ : UnitLattice d} (hΛ : IsMagicLattice d Λ)
    (huo : d ≠ 2 → GaussianUniversalOptimality Λ) : GaussianUniversalOptimality Λ := by
  by_cases hd : d = 2
  · subst hd
    have hΛ2 : Λ = triangularLattice := hΛ
    rw [hΛ2]
    exact gaussianUniversalOptimality_triangularLattice
  · exact huo hd

end SphericalCrystallization
