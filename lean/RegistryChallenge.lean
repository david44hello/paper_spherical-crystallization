-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.TangentCone.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# The definitions and the compared theorems

D. Goel, *Gruber's Hexagonal Conjecture Holds on Spheres and Fails on Disks*. All numbers of equations, theorems
and sections are those of the paper. References:

* [Gru00] P. M. Gruber, *In many cases optimal configurations are almost regular hexagonal*, Rend. Circ. Mat.
  Palermo (2) Suppl. 65 (2000), 121-145.
* [CKMRV22] H. Cohn, A. Kumar, S. D. Miller, D. Radchenko, M. Viazovska, *Universal optimality of the E_8 and
  Leech lattices and interpolation formulas*, Ann. of Math. 196 (2022), 983-1082.
* [Ope26a] *An atomic certificate for triangular-lattice universal optimality*, 2026, https://github.com/openai/math.
* [Ope26b] *Universal optimality of the triangular lattice*, 2026, https://github.com/openai/math.
-/

@[expose] public section

namespace SphericalCrystallization

open scoped Topology ENNReal ContDiff Matrix
open MeasureTheory Filter

/-! ### Smooth homogeneous submanifolds of Euclidean space -/

/-- The Euclidean space `ℝ^n`. -/
abbrev Euc (n : ℕ) : Type := EuclideanSpace ℝ (Fin n)

/-- `M ⊂ ℝ^m` is a smooth embedded submanifold of dimension `d` without boundary: near each of its points `M` is the
image of an open subset of `ℝ^d` under a smooth injective map whose derivative is injective at every point and which
takes open sets to relatively open subsets of `M`. -/
def IsSmoothSubmanifold (d : ℕ) {m : ℕ} (M : Set (Euc m)) : Prop :=
  ∀ x ∈ M, ∃ (U : Set (Euc d)) (φ : Euc d → Euc m), IsOpen U ∧ x ∈ φ '' U ∧ ContDiffOn ℝ ∞ φ U ∧
    Set.InjOn φ U ∧ (∀ u ∈ U, Function.Injective (fderiv ℝ φ u)) ∧
    ∀ W ⊆ U, IsOpen W → ∃ V, IsOpen V ∧ φ '' W = M ∩ V

/-- Isometries of `ℝ^m` that preserve `M` act transitively on `M`. -/
def IsExtrinsicallyHomogeneous {m : ℕ} (M : Set (Euc m)) : Prop :=
  ∀ x ∈ M, ∀ y ∈ M, ∃ T : Euc m ≃ᵢ Euc m, T '' M = M ∧ T x = y

/-- The `d`-dimensional surface measure of `M`: Hausdorff measure on `M`, normalized so that it is Lebesgue measure on
`ℝ^d`. -/
noncomputable def surfaceMeasure (d : ℕ) {m : ℕ} (M : Set (Euc m)) : Measure (Euc m) :=
  (Measure.euclideanHausdorffMeasure d).restrict M

/-- The `d`-dimensional area `A` of `M`, for sets of finite area. The sets `M` of the theorems are compact, so their
area is finite. -/
noncomputable def surfaceArea (d : ℕ) {m : ℕ} (M : Set (Euc m)) : ℝ := (surfaceMeasure d M M).toReal

/-- The normalized surface measure `σ_M`, for sets with `0 < A < ∞`. -/
noncomputable def surfaceProb (d : ℕ) {m : ℕ} (M : Set (Euc m)) : Measure (Euc m) :=
  (surfaceMeasure d M M)⁻¹ • surfaceMeasure d M

/-- `γ` is a path in `M` from `x` to `y` with parameter in `[0, 1]`. -/
def IsPathIn {m : ℕ} (M : Set (Euc m)) (x y : Euc m) (γ : ℝ → Euc m) : Prop :=
  ContinuousOn γ (Set.Icc 0 1) ∧ Set.MapsTo γ (Set.Icc 0 1) M ∧ γ 0 = x ∧ γ 1 = y

/-- The geodesic distance on `M`: the infimum of the lengths of paths in `M`, and `⊤` if there is no path of finite
length. -/
noncomputable def geodesicDist {m : ℕ} (M : Set (Euc m)) (x y : Euc m) : ℝ≥0∞ :=
  ⨅ (γ : ℝ → Euc m) (_ : IsPathIn M x y γ), eVariationOn γ (Set.Icc 0 1)

/-- The unit sphere `S^d ⊂ ℝ^(d+1)`. -/
def unitSphere (d : ℕ) : Set (Euc (d + 1)) :=
  Metric.sphere (0 : Euc (d + 1)) 1

/-- The volume `ω_d = π^(d/2) / Γ(d/2 + 1)` of the unit ball in `ℝ^d`. -/
noncomputable def unitBallVol (d : ℕ) : ℝ :=
  Real.pi ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2 + 1)

/-! ### Lattices of covolume one -/

/-- A lattice in `ℝ^d` of covolume `1`, given by the matrix whose columns are a basis. -/
structure UnitLattice (d : ℕ) where
  basis : Matrix (Fin d) (Fin d) ℝ
  det_abs_one : |basis.det| = 1

/-- The lattice vector with integer coordinates `n`. -/
noncomputable def UnitLattice.point {d : ℕ} (Λ : UnitLattice d) (n : Fin d → ℤ) : Euc d :=
  (EuclideanSpace.equiv (Fin d) ℝ).symm (Λ.basis.mulVec (fun i => (n i : ℝ)))

/-- The set of all lattice vectors. -/
def UnitLattice.pointSet {d : ℕ} (Λ : UnitLattice d) : Set (Euc d) :=
  Set.range Λ.point

/-- A linear isometry of `ℝ^d` takes the first lattice to the second one. -/
def UnitLattice.IsIsometric {d : ℕ} (Λ₁ Λ₂ : UnitLattice d) : Prop :=
  ∃ O : Euc d ≃ₗᵢ[ℝ] Euc d, O '' Λ₁.pointSet = Λ₂.pointSet

/-- The dual lattice, with the matrix `(B⁻¹)ᵀ`. -/
noncomputable def UnitLattice.dual {d : ℕ} (Λ : UnitLattice d) : UnitLattice d where
  basis := (Λ.basis⁻¹)ᵀ
  det_abs_one := by
    rw [Matrix.det_transpose, Matrix.det_nonsing_inv, Ring.inverse_eq_inv', abs_inv,
      Λ.det_abs_one, inv_one]

/-- The theta series `Θ_Λ(t) = ∑ exp(-π t ‖v‖²)` of (1.3) for `t > 0`, over all lattice vectors `v`. -/
noncomputable def UnitLattice.thetaSeries {d : ℕ} (Λ : UnitLattice d) (t : ℝ) : ℝ :=
  ∑' n : Fin d → ℤ, Real.exp (-Real.pi * t * ‖Λ.point n‖ ^ 2)

/-- The Epstein zeta function `Z_Λ(s) = ∑ ‖v‖^(-s)` of (1.3) for `s > d`, over all lattice vectors `v ≠ 0`. -/
noncomputable def UnitLattice.epsteinZetaDirect {d : ℕ} (Λ : UnitLattice d) (s : ℝ) : ℝ :=
  ∑' n : Fin d → ℤ, if n = 0 then 0 else ‖Λ.point n‖ ^ (-s)

/-- The factor `π^q / Γ(q)` of Mellin's formula. -/
noncomputable def mellinK (q : ℝ) : ℝ :=
  Real.pi ^ q / Real.Gamma q

/-- The Epstein zeta function `Z_Λ(s)` for real `s ≠ d`, as an integral of theta series, with `Z_Λ(0) = -1`. For
`d ≥ 2` this is the analytic continuation of the convergent sum `epsteinZetaDirect`: see `epstein_zeta_continuation`
below. -/
noncomputable def UnitLattice.epsteinZeta {d : ℕ} (Λ : UnitLattice d) (s : ℝ) : ℝ :=
  if s = 0 then (-1 : ℝ)
  else
    let q : ℝ := s / 2
    let p : ℝ := (d : ℝ) / 2
    mellinK q * (-(1 / q) + 1 / (q - p) +
      ∫ t in Set.Ioi (1 : ℝ),
        ((Λ.thetaSeries t - 1) * t ^ (q - 1) +
         (Λ.dual.thetaSeries t - 1) * t ^ (p - q - 1)))

/-- The length `ℓ_2 = (2 / √3)^(1/2)` of the shortest vectors of the triangular lattice of covolume `1`. -/
noncomputable def hexMinDist : ℝ :=
  Real.sqrt (2 / Real.sqrt 3)

/-- A basis of the triangular lattice: two vectors of length `ℓ_2` at an angle of 60 degrees. -/
noncomputable def triangularBasis : Matrix (Fin 2) (Fin 2) ℝ :=
  !![hexMinDist, hexMinDist / 2; 0, hexMinDist * Real.sqrt 3 / 2]

/-- The triangular lattice `Λ_2` of covolume `1`. -/
noncomputable def triangularLattice : UnitLattice 2 where
  basis := triangularBasis
  det_abs_one := by
    have h3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr three_pos).ne'
    have hdet : triangularBasis.det = 1 := by
      rw [triangularBasis, Matrix.det_fin_two_of, mul_zero, sub_zero, ← mul_div_assoc, ← mul_assoc, hexMinDist,
        Real.mul_self_sqrt (div_nonneg two_pos.le (Real.sqrt_nonneg 3)), div_mul_cancel₀ _ h3, div_self two_ne_zero]
    rw [hdet, abs_one]

/-- A basis of the lattice `E_8`, in the columns: `2 e_1`, then `e_(j+1) - e_j` for `j = 1, …, 6`, then the vector
with all coordinates `1/2`. -/
noncomputable def e8Basis : Matrix (Fin 8) (Fin 8) ℝ :=
  Matrix.of fun i j =>
    if j.1 = 7 then (1 / 2 : ℝ)
    else if i = j then (if j.1 = 0 then (2 : ℝ) else (1 : ℝ))
    else if i.1 + 1 = j.1 then (-1 : ℝ)
    else 0

/-- The lattice `Λ_8 = E_8`. -/
noncomputable def e8Lattice : UnitLattice 8 where
  basis := e8Basis
  det_abs_one := by
    have htri : e8Basis.BlockTriangular id := fun i j hij => by
      have hlt : j.1 < i.1 := hij
      have hj7 : j.1 ≠ 7 := (hlt.trans_le (Nat.le_of_lt_succ i.2)).ne
      have hne : i ≠ j := fun h => hlt.ne (congrArg Fin.val h.symm)
      have hsucc : i.1 + 1 ≠ j.1 := (hlt.trans (Nat.lt_succ_self i.1)).ne'
      rw [e8Basis, Matrix.of_apply, ite_eq_right hj7, ite_eq_right hne, ite_eq_right hsucc]
    rw [Matrix.det_of_isUpperTriangular htri, Fin.prod_univ_eight, show e8Basis 0 0 = 2 from rfl,
      show e8Basis 1 1 = 1 from rfl, show e8Basis 2 2 = 1 from rfl, show e8Basis 3 3 = 1 from rfl,
      show e8Basis 4 4 = 1 from rfl, show e8Basis 5 5 = 1 from rfl, show e8Basis 6 6 = 1 from rfl,
      show e8Basis 7 7 = 1 / 2 from rfl, mul_one, mul_one, mul_one, mul_one, mul_one, mul_one,
      mul_one_div_cancel two_ne_zero, abs_one]

/-- `Λ` is the lattice `Λ_d` of the paper: for `d = 2` the triangular lattice and for `d = 8` the lattice `E_8`, both
with the basis given above, and for `d = 24` a lattice that is equal to its dual, in which all squared lengths are
even integers and the shortest nonzero vectors have length `2`. By a theorem of Conway this is the Leech lattice up to
an isometry. In all other dimensions nothing satisfies this condition. -/
def IsMagicLattice : (d : ℕ) → UnitLattice d → Prop
  | 2, Λ => Λ = triangularLattice
  | 8, Λ => Λ = e8Lattice
  | 24, Λ =>
      Λ.dual.pointSet = Λ.pointSet ∧
      (∀ n : Fin 24 → ℤ, ∃ k : ℤ, ‖Λ.point n‖ ^ 2 = 2 * (k : ℝ)) ∧
      (∀ n : Fin 24 → ℤ, n ≠ 0 → (4 : ℝ) ≤ ‖Λ.point n‖ ^ 2) ∧
      (∃ n : Fin 24 → ℤ, ‖Λ.point n‖ ^ 2 = 4)
  | _, _ => False

/-! ### The two published results that some of the theorems use as hypotheses -/

/-- The Gaussian energy per point, with the term of the point itself, of the periodic set of all `F i + v`, where `v`
runs through the lattice with the basis `LBasis` and `i` through `m` indices: (1.1) of [CKMRV22]. It has this meaning
for `t > 0`, `m > 0`, linearly independent columns of `LBasis`, and points `F i` that are different modulo the
lattice. -/
noncomputable def periodicGaussianEnergy {d m : ℕ}
    (LBasis : Matrix (Fin d) (Fin d) ℝ) (F : Fin m → Euc d) (t : ℝ) : ℝ :=
  (1 / (m : ℝ)) * ∑ i : Fin m, ∑ j : Fin m,
    ∑' v : Fin d → ℤ,
      Real.exp (-Real.pi * t *
        ‖F i - F j - (EuclideanSpace.equiv (Fin d) ℝ).symm
          (LBasis.mulVec (fun k => (v k : ℝ)))‖ ^ 2)

/-- Published result, used as a hypothesis: among all periodic sets of density `1` in `ℝ^d` the lattice `Λ` has the
smallest energy for every Gaussian. For `d = 2` this is Theorem 1.1 of [Ope26a] and of [Ope26b] (for periodic sets see
[Ope26b], proof of Corollary 8.1, p. 42), for `d = 8` and `d = 24` it is Theorem 1.4 of [CKMRV22]. The points `F i`
are different modulo the lattice of periods. -/
def GaussianUniversalOptimality {d : ℕ} (Λ : UnitLattice d) : Prop :=
  ∀ (m : ℕ), 0 < m →
    ∀ (LBasis : Matrix (Fin d) (Fin d) ℝ), |LBasis.det| = (m : ℝ) →
    ∀ (F : Fin m → Euc d),
      (∀ i j : Fin m, ∀ v : Fin d → ℤ,
        F i - F j = (EuclideanSpace.equiv (Fin d) ℝ).symm
          (LBasis.mulVec (fun k => (v k : ℝ))) → i = j) →
      ∀ (t : ℝ), 0 < t →
        Λ.thetaSeries t ≤ periodicGaussianEnergy LBasis F t

/-- Published result, used as a hypothesis for `d = 8` and `d = 24` only: among the lattices of covolume `1` the
lattice `Λ` has the smallest value of the theta series at every `t > 0`, and a lattice with the same value at one
`t > 0` is isometric to `Λ`, Corollary 1.5 of [CKMRV22]. -/
def GaussianPeriodicUniqueness {d : ℕ} (Λ : UnitLattice d) : Prop :=
  ∀ (L : UnitLattice d) (t : ℝ), 0 < t →
    Λ.thetaSeries t ≤ L.thetaSeries t ∧
    (L.thetaSeries t = Λ.thetaSeries t → L.IsIsometric Λ)

/-! ### Point sets, energies, near-optimal sequences -/

/-- `N` different points of `M ⊂ ℝ^m`. -/
abbrev Config {m : ℕ} (M : Set (Euc m)) (N : ℕ) : Type :=
  { x : Fin N → Euc m // (∀ i, x i ∈ M) ∧ Function.Injective x }

/-- The Riesz energy `E_s = ∑ ‖x_i - x_j‖^(-s)` of (1.5) of different points `x_i`, over all ordered pairs `i ≠ j`. -/
noncomputable def rieszEnergy {m N : ℕ} (s : ℝ) (x : Fin N → Euc m) : ℝ :=
  ∑ i : Fin N, ∑ j : Fin N, if i = j then 0 else ‖x i - x j‖ ^ (-s)

/-- The logarithmic energy `E_log = -∑ log ‖x_i - x_j‖` of (1.5) of different points `x_i`, over all ordered pairs
`i ≠ j`. -/
noncomputable def logEnergy {m N : ℕ} (x : Fin N → Euc m) : ℝ :=
  - ∑ i : Fin N, ∑ j : Fin N, if i = j then 0 else Real.log ‖x i - x j‖

/-- The optimal Riesz energy `E_s(M; N)`: the infimum over all sets of `N` points of `M` for `s > 0`, the supremum for
`s < 0`. The sets `M` of the theorems are compact and infinite. So there are such sets of points, and the energies are
bounded from below for `s > 0` and from above for `s < 0`. -/
noncomputable def optRieszEnergy {m : ℕ} (M : Set (Euc m)) (s : ℝ) (N : ℕ) : ℝ :=
  if 0 < s then sInf { E : ℝ | ∃ X : Config M N, E = rieszEnergy s X.1 }
  else sSup { E : ℝ | ∃ X : Config M N, E = rieszEnergy s X.1 }

/-- The optimal logarithmic energy `E_log(M; N)`: the infimum over all sets of `N` points of `M`, which is finite for
the compact and infinite sets `M` of the theorems. -/
noncomputable def optLogEnergy {m : ℕ} (M : Set (Euc m)) (N : ℕ) : ℝ :=
  sInf { E : ℝ | ∃ X : Config M N, E = logEnergy X.1 }

/-- The energy `I_s = ∬ ‖x - y‖^(-s) dσ(x) dσ(y)` of (1.6) of a measure `σ`, if the integrals converge. For the
surface measures `σ_M` of the theorems and `s > 0` this means `s < d`. -/
noncomputable def contRieszEnergy {m : ℕ} (σ : Measure (Euc m)) (s : ℝ) : ℝ :=
  ∫ x, ∫ y, ‖x - y‖ ^ (-s) ∂σ ∂σ

/-- The sets `X N` are near-optimal for the exponent `s`, (1.7): the difference to the optimal energy is
`o(N^(1 + s/d))` for `s ≠ d` and `o(N²)` for `s = d`. -/
def NearOptimalRiesz {m : ℕ} (M : Set (Euc m)) (d : ℕ) (s : ℝ)
    (X : ∀ N : ℕ, Config M N) : Prop :=
  if s = (d : ℝ) then
    Tendsto (fun N : ℕ => (rieszEnergy s (X N).1 - optRieszEnergy M s N) / (N : ℝ) ^ 2)
      atTop (nhds 0)
  else
    Tendsto (fun N : ℕ =>
      (rieszEnergy s (X N).1 - optRieszEnergy M s N) / (N : ℝ) ^ (1 + s / (d : ℝ)))
      atTop (nhds 0)

/-- The sets `X N` are near-optimal for the logarithmic energy, (1.7): the difference to the optimal energy is `o(N)`.
-/
def NearOptimalLog {m : ℕ} (M : Set (Euc m)) (X : ∀ N : ℕ, Config M N) : Prop :=
  Tendsto (fun N : ℕ => (logEnergy (X N).1 - optLogEnergy M N) / (N : ℝ))
    atTop (nhds 0)

/-- The sets `X N` are near-optimal for some exponent `s > -2`, `s ≠ 0`, or for the logarithmic energy. -/
def NearOptimalAny {m : ℕ} (M : Set (Euc m)) (d : ℕ) (X : ∀ N : ℕ, Config M N) : Prop :=
  (∃ s : ℝ, -2 < s ∧ s ≠ 0 ∧ NearOptimalRiesz M d s X) ∨ NearOptimalLog M X

/-! ### The inverse exponential map, windows, hexagonal order -/

/-- For points `x`, `y` with finite geodesic distance: `u` is the initial velocity of a shortest path in `M` from `x`
to `y` that is parametrized by `[0, 1]` with constant speed. If `y` is closer to `x` than the injectivity radius,
there is only one such path, a geodesic, and `u = exp_x⁻¹(y)`. This uniqueness is standard and not proved here. -/
def IsLogVector {m : ℕ} (M : Set (Euc m)) (x y u : Euc m) : Prop :=
  ∃ γ : ℝ → Euc m, IsPathIn M x y γ ∧
    (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      geodesicDist M (γ s) (γ t) = ENNReal.ofReal |s - t| * geodesicDist M x y) ∧
    HasDerivWithinAt γ u (Set.Ici 0) 0

/-- `L x y` is an initial velocity as in `IsLogVector`, a vector of `ℝ^m`, for all points of `M` with geodesic
distance less than `ρ₀`. If `ρ₀` is at most the injectivity radius, this is `exp_x⁻¹(y)`. -/
def IsInverseExp {m : ℕ} (M : Set (Euc m)) (ρ₀ : ℝ) (L : Euc m → Euc m → Euc m) : Prop :=
  ∀ x ∈ M, ∀ y ∈ M, geodesicDist M x y < ENNReal.ofReal ρ₀ → IsLogVector M x y (L x y)

/-- The set `Ξ_{N,x,T}` of (1.8), as a subset of the tangent space at `x` in `ℝ^m`: the vectors `R exp_x⁻¹(y)` for the
points `y` of the configuration with geodesic distance at most `T / R` from `x`. Here `exp_x⁻¹(y)` is `L x y` with `L`
as in `IsInverseExp`, and `T / R < ρ₀`. -/
def rescaledWindow {m N : ℕ} (M : Set (Euc m)) (L : Euc m → Euc m → Euc m) (R T : ℝ) (X : Fin N → Euc m)
    (x : Euc m) : Set (Euc m) :=
  {v | ∃ j : Fin N, geodesicDist M x (X j) ≤ ENNReal.ofReal (T / R) ∧ v = R • L x (X j)}

/-- The point sets `X N` in `M` are asymptotically regular hexagonal of edge length `σ N`, as in [Gru00], Section 4.3:
there are tolerances `ε N → 0` and exceptional sets `E N` with `o(N)` elements such that every other point has exactly
six other points `y_1, …, y_6` of the set within distance `1.1 σ_N`, and the distances from the point to `y_k` and
from `y_k` to `y_(k+1)` (cyclically) lie between `(1 - ε N) σ_N` and `(1 + ε N) σ_N`. All this holds for the geodesic
distance of `M` and for the chordal distance `‖x - y‖`, with the same six points. -/
def IsAsymptoticallyHexagonalOn {m : ℕ} (M : Set (Euc m)) (σ : ℕ → ℝ) (X : ∀ N : ℕ, Config M N) : Prop :=
  ∃ (ε : ℕ → ℝ) (E : ∀ N : ℕ, Finset (Fin N)),
    Tendsto ε atTop (𝓝 0) ∧
    Tendsto (fun N : ℕ => ((E N).card : ℝ) / (N : ℝ)) atTop (𝓝 0) ∧
    ∀ N : ℕ, ∀ i : Fin N, i ∉ E N →
      ∃ nbr : Fin 6 → Fin N, Function.Injective nbr ∧ (∀ k, nbr k ≠ i) ∧
        ∀ dist ∈ ({geodesicDist M, fun x y => ENNReal.ofReal ‖x - y‖} : Set (Euc m → Euc m → ℝ≥0∞)),
          (∀ j : Fin N, dist ((X N).1 i) ((X N).1 j) ≤ ENNReal.ofReal (11 / 10 * σ N) ↔
            j = i ∨ ∃ k, j = nbr k) ∧
          (∀ k, dist ((X N).1 i) ((X N).1 (nbr k)) ∈
            Set.Icc (ENNReal.ofReal ((1 - ε N) * σ N)) (ENNReal.ofReal ((1 + ε N) * σ N))) ∧
          ∀ k, dist ((X N).1 (nbr k)) ((X N).1 (nbr (k + 1))) ∈
            Set.Icc (ENNReal.ofReal ((1 - ε N) * σ N)) (ENNReal.ofReal ((1 + ε N) * σ N))

/-! ### The sphere: spherical cap discrepancy, optimal sequences, the constant (1.12) -/

/-- The spherical cap `{x ∈ S^d : ⟨x, z⟩ ≥ t}` with center `z`, a unit vector, and height `t`. -/
def sphericalCap (d : ℕ) (z : Euc (d + 1)) (t : ℝ) : Set (Euc (d + 1)) :=
  { x ∈ unitSphere d | t ≤ @inner ℝ _ _ x z }

open scoped Classical in
/-- The squared `L²` spherical cap discrepancy (D.7) of `N ≥ 1` points `x_i`: the integral of the square of the
difference between the fraction of the points in a cap and the measure of the cap. The centers of the caps are
integrated with respect to `σ`, a probability measure on the sphere, and their heights with respect to Lebesgue
measure on `[-1, 1]`. -/
noncomputable def l2CapDiscrepancySq (d : ℕ) (σ : Measure (Euc (d + 1)))
    {N : ℕ} (x : Fin N → Euc (d + 1)) : ℝ :=
  ∫ z, (∫ t in Set.Icc (-1 : ℝ) 1,
    (((Finset.univ.filter (fun i : Fin N => x i ∈ sphericalCap d z t)).card : ℝ) / (N : ℝ) -
      (σ (sphericalCap d z t)).toReal) ^ 2) ∂σ

/-- For every `N ≥ 2` the set `X N` is optimal among all sets of `N` different points of `S²`, for one of the energies
of Corollary 1.2: it has minimal Riesz energy for a fixed exponent `s > 0` (`s = 1` is the Coulomb energy), or minimal
logarithmic energy, or a maximal sum of the powers `‖x_i - x_j‖^(-s)` for a fixed `s` in `(-2, 0)`, or minimal `L²`
spherical cap discrepancy. -/
def IsOptimalSequence (X : ∀ N : ℕ, Config (unitSphere 2) N) : Prop :=
  (∃ s : ℝ, 0 < s ∧ ∀ N : ℕ, 2 ≤ N → ∀ Y : Config (unitSphere 2) N,
    rieszEnergy s (X N).1 ≤ rieszEnergy s Y.1) ∨
  (∀ N : ℕ, 2 ≤ N → ∀ Y : Config (unitSphere 2) N, logEnergy (X N).1 ≤ logEnergy Y.1) ∨
  (∃ s : ℝ, -2 < s ∧ s < 0 ∧ ∀ N : ℕ, 2 ≤ N → ∀ Y : Config (unitSphere 2) N,
    rieszEnergy s Y.1 ≤ rieszEnergy s (X N).1) ∨
  (∀ N : ℕ, 2 ≤ N → ∀ Y : Config (unitSphere 2) N,
    l2CapDiscrepancySq 2 (surfaceProb 2 (unitSphere 2)) (X N).1 ≤
      l2CapDiscrepancySq 2 (surfaceProb 2 (unitSphere 2)) Y.1)

/-- The sums whose limit is the first generalized Stieltjes constant, for `a > 0`. -/
noncomputable def stieltjesSum (a : ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), Real.log (k + a) / (k + a) - Real.log (n + a) ^ 2 / 2

/-- The first generalized Stieltjes constant `γ₁(a) = lim (∑_{k ≤ n} log(k + a) / (k + a) - log²(n + a) / 2)`. The
limit exists for `a > 0`: see `equation_1_12` below. -/
noncomputable def stieltjesOne (a : ℝ) : ℝ := limUnder atTop (stieltjesSum a)

/-- The value of `C_{2,2}(S²)` in (1.12): with Euler's constant `γ` and the first generalized Stieltjes constant
`γ₁(a)` it is `(γ - log(2√3 π)) / 4 + √3 / (4π) · (γ₁(2/3) - γ₁(1/3))`. -/
noncomputable def sphereEnergyConstant : ℝ :=
  1 / 4 * (Real.eulerMascheroniConstant - Real.log (2 * Real.sqrt 3 * Real.pi)) +
    Real.sqrt 3 / (4 * Real.pi) * (stieltjesOne (2 / 3) - stieltjesOne (1 / 3))

/-! ### The disk -/

/-- The closed unit disk `D ⊂ ℝ²`. -/
def closedUnitDisk : Set (Euc 2) :=
  Metric.closedBall (0 : Euc 2) 1

/-- The condition of [Gru00], Section 4.3, at the point `x i` of a set of different points, for the distance `distFn`,
the spacing `σ` and the tolerance `ε`: exactly six other points `y_1, …, y_6` lie within distance `1.1 σ`, and the
distances from `x i` to `y_k` and from `y_k` to `y_(k+1)` (cyclically) differ from `σ` by at most `ε σ`. -/
def IsGruberGood {α : Type*} {N : ℕ} (distFn : α → α → ℝ)
    (x : Fin N → α) (σ ε : ℝ) (i : Fin N) : Prop :=
  ∃ nbr : Fin 6 → Fin N,
    Function.Injective nbr ∧
    (∀ k : Fin 6, nbr k ≠ i) ∧
    (∀ j : Fin N, distFn (x i) (x j) ≤ (11 / 10 : ℝ) * σ ↔
      j = i ∨ ∃ k : Fin 6, j = nbr k) ∧
    (∀ k : Fin 6, |distFn (x i) (x (nbr k)) - σ| ≤ ε * σ) ∧
    (∀ k : Fin 6, |distFn (x (nbr k)) (x (nbr (k + 1))) - σ| ≤ ε * σ)

/-- For every `N ≥ 2` the set `X N` has minimal logarithmic energy among all sets of `N` different points of the
closed unit disk, or for every `N ≥ 2` it has minimal Coulomb energy `E_1` among them. -/
def IsDiskMinimizingSequence (X : ∀ N : ℕ, Config closedUnitDisk N) : Prop :=
  (∀ N : ℕ, 2 ≤ N → ∀ Y : Config closedUnitDisk N, logEnergy (X N).1 ≤ logEnergy Y.1) ∨
  (∀ N : ℕ, 2 ≤ N → ∀ Y : Config closedUnitDisk N, rieszEnergy 1 (X N).1 ≤ rieszEnergy 1 Y.1)

/-! ## The compared theorems, in the order of the paper

`M ⊂ ℝ^m` is a nonempty compact smooth submanifold of dimension `d ∈ {2, 8, 24}` on which the isometries of
`ℝ^m` that preserve `M` act transitively, and `Λ` is the lattice `Λ_d`. The hypotheses `huo` (universal
optimality, used in all dimensions) and `huniq` (uniqueness, used in one theorem for `d = 8` and `d = 24` only)
are published results of others. Everything else is proved.
-/

/-! ### The setting -/

/-- **The function `epsteinZeta` is the analytic continuation of the Epstein zeta function,** Section 1.1: there is an
analytic function on `ℂ` without the point `d` that agrees with the convergent sum of `‖v‖^(-s)` over the nonzero
lattice vectors for real `s > d`, and with `epsteinZeta` for all real `s ≠ d`. Since `ℂ` without a point is connected,
there is only one such function. (This is standard and not a part of the theorem.) The first three parts say that
everything converges: the theta series for `t > 0`, the sum for `s > d`, and the integral in the definition of
`epsteinZeta` for every real `s`. -/
theorem epstein_zeta_continuation {d : ℕ} (hd : 2 ≤ d) (Λ : UnitLattice d) :
    (∀ t : ℝ, 0 < t → Summable fun n : Fin d → ℤ => Real.exp (-Real.pi * t * ‖Λ.point n‖ ^ 2)) ∧
    (∀ s : ℝ, (d : ℝ) < s → Summable fun n : Fin d → ℤ => if n = 0 then 0 else ‖Λ.point n‖ ^ (-s)) ∧
    (∀ s : ℝ, IntegrableOn (fun t : ℝ => (Λ.thetaSeries t - 1) * t ^ (s / 2 - 1) +
      (Λ.dual.thetaSeries t - 1) * t ^ ((d : ℝ) / 2 - s / 2 - 1)) (Set.Ioi 1)) ∧
    ∃ Z : ℂ → ℂ, DifferentiableOn ℂ Z {(d : ℂ)}ᶜ ∧
      (∀ s : ℝ, (d : ℝ) < s → Z s = (Λ.epsteinZetaDirect s : ℂ)) ∧
      ∀ s : ℝ, s ≠ d → Z s = (Λ.epsteinZeta s : ℂ) := by sorry

/-- **The Leech lattice exists,** Section 1.1: there is a lattice of covolume `1` in `ℝ^24` that is equal to its dual,
in which all squared lengths are even integers and the shortest nonzero vectors have length `2`. So the condition on
`Λ` in the theorems below can be satisfied for `d = 24`. -/
theorem leech_lattice_exists : ∃ Λ : UnitLattice 24, IsMagicLattice 24 Λ := by sorry

/-! ### Theorem 1.1 and Corollary 1.2: local crystallization -/

variable {d m : ℕ} {M : Set (Euc m)}

/-- **Theorem 1.1 (1).** Given the published universal optimality of `Λ` (`huo`), near-optimal point sets are
uniformly distributed on `M`: the averages over the points of every continuous function tend to its integral over the
normalized surface measure. The paper states Theorem 1.1 for `s ≥ d` or `M = S^d` and refers to its companion for the
rest (Remark 1.3 (a)). Here all three parts are proved for every `s > -2`, `s ≠ 0`, and for the logarithmic energy on
every `M`. -/
theorem theorem_1_1_uniform_distribution (hs : IsSmoothSubmanifold d M) (hh : IsExtrinsicallyHomogeneous M)
    (hc : IsCompact M) (hne : M.Nonempty) {Λ : UnitLattice d} (hΛ : IsMagicLattice d Λ)
    (huo : GaussianUniversalOptimality Λ) (X : ∀ N : ℕ, Config M N) (hX : NearOptimalAny M d X)
    (f : Euc m → ℝ) (hf : Continuous f) :
    Tendsto (fun N : ℕ => (1 / (N : ℝ)) * ∑ i : Fin N, f ((X N).1 i)) atTop
      (𝓝 (∫ x, f x ∂surfaceProb d M)) := by sorry

/-- **Theorem 1.1 (2).** Given the published universal optimality of `Λ` (`huo`) and, for `d = 8` and `d = 24`, the
uniqueness in Corollary 1.5 of [CKMRV22] (`huniq`): around all but `o(N)` of its points a near-optimal point set looks
like a rotated or reflected copy of the lattice `Λ`. Let `ρ₀ > 0`, and let `L x y` be the initial velocity of a
shortest path of constant speed from `x` to `y` in time `1`, for all points `x`, `y` of `M` at a distance less than
`ρ₀`. Such an `L` exists. If `ρ₀` is the injectivity radius of `M`, it is the inverse exponential map. There are radii
`T_N → ∞`, tolerances `δ_N → 0` and exceptional sets `E_N` with `o(N)` elements such that for every `N ≥ 2` and every other point `x`
there are a linear isometry `O` of `ℝ^d` onto the tangent space of `M` at `x` and a bijection from the rescaled window
(1.8) around `x` to the points of `O Λ` in the closed ball of radius `T_N`, which moves every point by at most `δ_N`,
as in (1.9). Here `R = (N / A)^(1/d)`. -/
theorem theorem_1_1_local_crystallization (hs : IsSmoothSubmanifold d M) (hh : IsExtrinsicallyHomogeneous M)
    (hc : IsCompact M) (hne : M.Nonempty) {Λ : UnitLattice d} (hΛ : IsMagicLattice d Λ)
    (huo : GaussianUniversalOptimality Λ) (huniq : d ≠ 2 → GaussianPeriodicUniqueness Λ)
    (X : ∀ N : ℕ, Config M N) (hX : NearOptimalAny M d X) {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) :
    (∃ L : Euc m → Euc m → Euc m, IsInverseExp M ρ₀ L) ∧
    ∀ L : Euc m → Euc m → Euc m, IsInverseExp M ρ₀ L →
      ∃ (T δ : ℕ → ℝ) (E : ∀ N : ℕ, Finset (Fin N)),
        Tendsto T atTop atTop ∧ Tendsto δ atTop (𝓝 0) ∧
        Tendsto (fun N : ℕ => ((E N).card : ℝ) / (N : ℝ)) atTop (𝓝 0) ∧
        ∀ N : ℕ, 2 ≤ N →
          0 < T N ∧ T N / ((N : ℝ) / surfaceArea d M) ^ (1 / (d : ℝ)) < ρ₀ ∧
          ∀ i : Fin N, i ∉ E N →
            ∃ (O : Euc d →ₗᵢ[ℝ] Euc m) (φ : Euc m → Euc m),
              Set.range O = tangentConeAt ℝ M ((X N).1 i) ∧
              Set.BijOn φ
                (rescaledWindow M L (((N : ℝ) / surfaceArea d M) ^ (1 / (d : ℝ))) (T N) (X N).1 ((X N).1 i))
                (O '' (Λ.pointSet ∩ Metric.closedBall 0 (T N))) ∧
              ∀ v ∈ rescaledWindow M L (((N : ℝ) / surfaceArea d M) ^ (1 / (d : ℝ))) (T N) (X N).1
                ((X N).1 i), ‖φ v - v‖ ≤ δ N := by sorry

/-- **Theorem 1.1 (3).** Given the published universal optimality of the triangular lattice (`huo`), near-optimal
point sets on a surface `M` of area `A` are asymptotically regular hexagonal of edge length `σ_N = √(2A / (√3 N))`,
(1.10), for the geodesic and for the chordal distance. -/
theorem theorem_1_1_hexagonal (hs : IsSmoothSubmanifold 2 M) (hh : IsExtrinsicallyHomogeneous M)
    (hc : IsCompact M) (hne : M.Nonempty) (huo : GaussianUniversalOptimality triangularLattice)
    (X : ∀ N : ℕ, Config M N) (hX : NearOptimalAny M 2 X) :
    IsAsymptoticallyHexagonalOn M (fun N => Real.sqrt (2 * surfaceArea 2 M / (Real.sqrt 3 * N))) X := by sorry

/-- **Corollary 1.2, Gruber's conjecture on the sphere.** Given the published universal optimality of the triangular
lattice (`huo`): let `X N` be an optimal set of `N` points on the unit sphere of `ℝ^3` for every `N ≥ 2`, for one of
the energies in `IsOptimalSequence`, for example with minimal Coulomb energy. Then `(X N)` is asymptotically regular
hexagonal of edge length `√(8π / (√3 N))`, (1.1), for the geodesic and for the chordal distance. The second part says
that optimal sets exist for all these energies and every `N ≥ 2`. -/
theorem corollary_1_2_gruber_sphere (huo : GaussianUniversalOptimality triangularLattice) :
    (∀ X : ∀ N : ℕ, Config (unitSphere 2) N, IsOptimalSequence X →
      IsAsymptoticallyHexagonalOn (unitSphere 2) (fun N => Real.sqrt (8 * Real.pi / (Real.sqrt 3 * N))) X) ∧
    ∀ N : ℕ, 2 ≤ N →
      (∀ s : ℝ, 0 < s → ∃ X : Config (unitSphere 2) N, ∀ Y : Config (unitSphere 2) N,
        rieszEnergy s X.1 ≤ rieszEnergy s Y.1) ∧
      (∃ X : Config (unitSphere 2) N, ∀ Y : Config (unitSphere 2) N, logEnergy X.1 ≤ logEnergy Y.1) ∧
      (∀ s : ℝ, -2 < s → s < 0 → ∃ X : Config (unitSphere 2) N, ∀ Y : Config (unitSphere 2) N,
        rieszEnergy s Y.1 ≤ rieszEnergy s X.1) ∧
      ∃ X : Config (unitSphere 2) N, ∀ Y : Config (unitSphere 2) N,
        l2CapDiscrepancySq 2 (surfaceProb 2 (unitSphere 2)) X.1 ≤
          l2CapDiscrepancySq 2 (surfaceProb 2 (unitSphere 2)) Y.1 := by sorry

/-! ### Theorem 1.4: critical and hypersingular energies -/

/-- **Theorem 1.4 (1).** Given the published universal optimality of `Λ` (`huo`), the expansion (1.11) of the optimal
energy at the critical exponent `s = d`: `E_d(M; N) = (ω_d / A) N² log N + C N² + o(N²)`. The constant
`C = C_{d,d}(M)` is the limit of `I_s(M) + A^(-s/d) Z_Λ(s)` as `s` tends to `d` from below. The first part says that
the double integral `I_s(M)` converges for `0 < s < d`. -/
theorem theorem_1_4_critical_energy (hs : IsSmoothSubmanifold d M) (hh : IsExtrinsicallyHomogeneous M)
    (hc : IsCompact M) (hne : M.Nonempty) {Λ : UnitLattice d} (hΛ : IsMagicLattice d Λ)
    (huo : GaussianUniversalOptimality Λ) :
    (∀ s : ℝ, 0 < s → s < d → Integrable (fun p : Euc m × Euc m => ‖p.1 - p.2‖ ^ (-s))
      ((surfaceProb d M).prod (surfaceProb d M))) ∧
    ∃ C : ℝ,
      Tendsto (fun s : ℝ => contRieszEnergy (surfaceProb d M) s +
        surfaceArea d M ^ (-s / (d : ℝ)) * Λ.epsteinZeta s) (𝓝[<] (d : ℝ)) (𝓝 C) ∧
      Tendsto (fun N : ℕ => (optRieszEnergy M (d : ℝ) N -
        unitBallVol d / surfaceArea d M * (N : ℝ) ^ 2 * Real.log N) / (N : ℝ) ^ 2) atTop (𝓝 C) := by sorry

/-- **The value (1.12) in Theorem 1.4 (1).** The constant `C_{2,2}(S²)`, the limit of `I_s(S²) + A^(-s/2) Z(s)` as `s`
tends to `2` from below, where `A = 4π` is the area of `S²` and `Z` belongs to the triangular lattice, is
`(γ - log(2√3 π)) / 4 + √3 / (4π) · (γ₁(2/3) - γ₁(1/3))`. The first part says that the limits that define the
Stieltjes constants `γ₁(a)` exist for `a > 0`. The second part says that the double integral `I_s(S²)` converges for
`0 < s < 2`. The last part says that `-0.0857684103` is the value rounded to ten decimals. -/
theorem equation_1_12 :
    (∀ a : ℝ, 0 < a → Tendsto (stieltjesSum a) atTop (𝓝 (stieltjesOne a))) ∧
    (∀ s : ℝ, 0 < s → s < 2 → Integrable (fun p : Euc 3 × Euc 3 => ‖p.1 - p.2‖ ^ (-s))
      ((surfaceProb 2 (unitSphere 2)).prod (surfaceProb 2 (unitSphere 2)))) ∧
    Tendsto (fun s : ℝ => contRieszEnergy (surfaceProb 2 (unitSphere 2)) s +
      surfaceArea 2 (unitSphere 2) ^ (-s / 2) * triangularLattice.epsteinZeta s) (𝓝[<] 2)
      (𝓝 sphereEnergyConstant) ∧
    |sphereEnergyConstant + 0.0857684103| < 1 / (2 * 10 ^ 10) := by sorry

/-- **Theorem 1.4 (1) for the unit sphere in `ℝ^3`, with the value (1.12).** Given the published universal optimality
of the triangular lattice (`huo`), the minimal energy `E_2(S²; N)` of `N` points is `N² log N / 4 + C N² + o(N²)` with
`C = (γ - log(2√3 π)) / 4 + √3 / (4π) · (γ₁(2/3) - γ₁(1/3))`. -/
theorem theorem_1_4_critical_energy_sphere (huo : GaussianUniversalOptimality triangularLattice) :
    Tendsto (fun N : ℕ => (optRieszEnergy (unitSphere 2) 2 N - (N : ℝ) ^ 2 * Real.log N / 4) / (N : ℝ) ^ 2)
      atTop (𝓝 sphereEnergyConstant) := by sorry

/-- **Theorem 1.4 (2).** Given the published universal optimality of `Λ` (`huo`), the optimal energy (1.13) for
`s > d`: `E_s(M; N) = A^(-s/d) Z_Λ(s) N^(1 + s/d) + o(N^(1 + s/d))`. Here `Z_Λ(s)` is the convergent sum of `‖v‖^(-s)`
over the nonzero lattice vectors. -/
theorem theorem_1_4_hypersingular_energy (hs : IsSmoothSubmanifold d M) (hh : IsExtrinsicallyHomogeneous M)
    (hc : IsCompact M) (hne : M.Nonempty) {Λ : UnitLattice d} (hΛ : IsMagicLattice d Λ)
    (huo : GaussianUniversalOptimality Λ) {s : ℝ} (hsd : (d : ℝ) < s) :
    Tendsto (fun N : ℕ => optRieszEnergy M s N / (N : ℝ) ^ (1 + s / (d : ℝ))) atTop
      (𝓝 (surfaceArea d M ^ (-s / (d : ℝ)) * Λ.epsteinZetaDirect s)) := by sorry

/-! ### Proposition 1.5: the disk -/

/-- **Proposition 1.5, Gruber's conjecture fails on the disk.** On the closed unit disk `D` no sequence of minimizers
of the logarithmic energy and no sequence of minimizers of the Coulomb energy is asymptotically regular hexagonal with
the spacing `√(2π / (√3 N))` that belongs to the area `π` of `D`: there are no `ε_N → 0` and no exceptional sets `E N`
of `o(N)` points such that every other point has exactly six other points within `11/10` of the spacing, in cyclic
order, with all distances to it and between neighbors within the factor `1 ± ε_N` of the spacing. The second part says
that minimizers exist for both energies and every `N`. This proposition uses no hypothesis. -/
theorem proposition_1_5_disk :
    (∀ X : ∀ N : ℕ, Config closedUnitDisk N, IsDiskMinimizingSequence X →
      ¬ ∃ (ε : ℕ → ℝ) (E : ∀ N : ℕ, Finset (Fin N)),
        Tendsto ε atTop (𝓝 0) ∧
        Tendsto (fun N : ℕ => ((E N).card : ℝ) / (N : ℝ)) atTop (𝓝 0) ∧
        ∀ N : ℕ, ∀ i : Fin N, i ∉ E N →
          IsGruberGood (fun x y => ‖x - y‖) (X N).1 (Real.sqrt (2 * Real.pi / (Real.sqrt 3 * N))) (ε N) i) ∧
    ∀ N : ℕ,
      (∃ X : Config closedUnitDisk N, ∀ Y : Config closedUnitDisk N, logEnergy X.1 ≤ logEnergy Y.1) ∧
      ∃ X : Config closedUnitDisk N, ∀ Y : Config closedUnitDisk N, rieszEnergy 1 X.1 ≤ rieszEnergy 1 Y.1 := by sorry

end SphericalCrystallization
