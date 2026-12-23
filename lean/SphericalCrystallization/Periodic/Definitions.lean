-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SphericalCrystallization.Core.Basic

/-!
# Point sets of density one in the plane and their energy

The definitions of the published theorem on the triangular lattice for general point sets of density one, with the
energy as a lower limit of averages over disks. Files in this folder deduce the form for periodic sets.
-/

@[expose] public section

namespace SphericalCrystallization

open scoped Topology ENNReal
open Filter

open scoped Classical in
/-- The points of `C` in the closed disk of radius `R` around `0`, and `∅` if there are infinitely many. -/
noncomputable def diskPoints (C : Set (Euc 2)) (R : ℝ) : Finset (Euc 2) :=
  if h : (C ∩ Metric.closedBall (0 : Euc 2) R).Finite then h.toFinset else ∅

/-- `C` has one point per unit of area, counted in disks around `0`. -/
def DensityOne (C : Set (Euc 2)) : Prop :=
  Tendsto (fun R : ℝ => ((diskPoints C R).card : ℝ) / (Real.pi * R ^ 2)) atTop (𝓝 1)

open scoped Classical in
/-- The energy per point of the points of `C` in the disk of radius `R`, for the potential `g (‖x - y‖²)`. -/
noncomputable def diskEnergy (g : ℝ → ℝ) (C : Set (Euc 2)) (R : ℝ) : ℝ≥0∞ :=
  ((diskPoints C R).card : ℝ≥0∞)⁻¹ *
    ∑ x ∈ diskPoints C R, ∑ y ∈ (diskPoints C R).erase x, ENNReal.ofReal (g (‖x - y‖ ^ 2))

/-- The Gaussian potential, as a function of the squared distance. -/
noncomputable def gaussPotential (t s : ℝ) : ℝ := Real.exp (-Real.pi * t * s)

/-- The energy per point of the triangular lattice, without the term of the point itself. -/
noncomputable def triangularEnergy (g : ℝ → ℝ) : ℝ≥0∞ :=
  ∑' a : {x : Euc 2 // x ∈ triangularLattice.pointSet ∧ x ≠ 0}, ENNReal.ofReal (g (‖a.1‖ ^ 2))

/-- The vector with the integer coordinates `v` in the basis given by the columns of `LBasis`. -/
noncomputable def periodVector (LBasis : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℤ) : Euc 2 :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm (LBasis.mulVec (fun k => (v k : ℝ)))

/-- The periodic set of all points `F i + v`, where `v` runs through the lattice of periods. -/
def periodicSet {m : ℕ} (LBasis : Matrix (Fin 2) (Fin 2) ℝ) (F : Fin m → Euc 2) : Set (Euc 2) :=
  {x | ∃ (i : Fin m) (v : Fin 2 → ℤ), x = F i + periodVector LBasis v}

end SphericalCrystallization
