-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.Topology.Algebra.Support
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace SphericalCrystallization

open scoped BigOperators Topology ENNReal Matrix Classical
open MeasureTheory Filter

/-- Ambient Euclidean space `ℝ^n` equipped with the standard inner product and norm. -/
abbrev Euc (n : ℕ) : Type := EuclideanSpace ℝ (Fin n)

/-- The three magic dimensions `d ∈ {2, 8, 24}` of Euclidean Gaussian universal optimality. -/
def MagicDim (d : ℕ) : Prop := d = 2 ∨ d = 8 ∨ d = 24

/-- Volume `ω_d = π^(d/2) / Γ(d/2 + 1)` of the unit Euclidean ball in `ℝ^d`. -/
noncomputable def unitBallVol (d : ℕ) : ℝ :=
  Real.pi ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2 + 1)

/-- Mellin transform prefactor `K(q) = π^q / Γ(q)`. -/
noncomputable def mellinK (q : ℝ) : ℝ :=
  Real.pi ^ q / Real.Gamma q

/-- Shortest nonzero vector length `ℓ_2 = (2 / √3)^(1/2)` of the unit-covolume
triangular lattice `A_2` in `ℝ^2`. -/
noncomputable def hexMinDist : ℝ :=
  Real.sqrt (2 / Real.sqrt 3)

/-- Gruber's prescribed nearest-neighbor hexagonal spacing `σ_N = √(2 A / (√3 N))`
for `N` points on a 2-dimensional domain or surface of area `A`. -/
noncomputable def gruberSpacing (A : ℝ) (N : ℕ) : ℝ :=
  Real.sqrt (2 * A / (Real.sqrt 3 * (N : ℝ)))

/-- Stolarsky's invariance constant `κ_d = Γ((d + 1)/2) / (d √π Γ(d/2))`. -/
noncomputable def stolarskyKappa (d : ℕ) : ℝ :=
  Real.Gamma (((d : ℝ) + 1) / 2) / ((d : ℝ) * Real.sqrt Real.pi * Real.Gamma ((d : ℝ) / 2))

/-! ### Unit-covolume lattices, theta series, and Epstein zeta functions -/

/-- A full-rank lattice in `ℝ^d` of covolume `1`, given by a generating matrix `B` with `|det B| = 1`. -/
structure UnitLattice (d : ℕ) where
  basis : Matrix (Fin d) (Fin d) ℝ
  det_abs_one : |basis.det| = 1

namespace UnitLattice

/-- Lattice vector corresponding to integer coordinates `n : Fin d → ℤ`. -/
noncomputable def point {d : ℕ} (Λ : UnitLattice d) (n : Fin d → ℤ) : Euc d :=
  (EuclideanSpace.equiv (Fin d) ℝ).symm (Λ.basis.mulVec (fun i => (n i : ℝ)))

/-- The underlying point set `Λ ⊂ ℝ^d`. -/
def pointSet {d : ℕ} (Λ : UnitLattice d) : Set (Euc d) :=
  Set.range Λ.point

/-- The set of nonzero Euclidean vector lengths `{ ‖v‖ : v ∈ Λ \ {0} }`. -/
def shellRadii {d : ℕ} (Λ : UnitLattice d) : Set ℝ :=
  { r : ℝ | ∃ n : Fin d → ℤ, n ≠ 0 ∧ r = ‖Λ.point n‖ }

/-- Two unit-covolume lattices are isometric if an orthogonal map sends one point set onto the other. -/
def IsIsometric {d : ℕ} (Λ₁ Λ₂ : UnitLattice d) : Prop :=
  ∃ O : Euc d ≃ₗᵢ[ℝ] Euc d, O '' Λ₁.pointSet = Λ₂.pointSet

/-- Dual lattice `Λ^*` with generating matrix `(B⁻¹)ᵀ`. -/
noncomputable def dual {d : ℕ} (Λ : UnitLattice d) : UnitLattice d where
  basis := (Λ.basis⁻¹)ᵀ
  det_abs_one := by
    rw [Matrix.det_transpose, Matrix.det_nonsing_inv, Ring.inverse_eq_inv', abs_inv,
      Λ.det_abs_one, inv_one]

/-- Lattice theta series `Θ_Λ(t) = ∑_{v ∈ Λ} exp(-π t ‖v‖^2)`. -/
noncomputable def thetaSeries {d : ℕ} (Λ : UnitLattice d) (t : ℝ) : ℝ :=
  ∑' n : Fin d → ℤ, Real.exp (-Real.pi * t * ‖Λ.point n‖ ^ 2)

/-- Direct Dirichlet series `∑_{v ∈ Λ \ {0}} ‖v‖^(-s)` (convergent for `s > d`). -/
noncomputable def epsteinZetaDirect {d : ℕ} (Λ : UnitLattice d) (s : ℝ) : ℝ :=
  ∑' n : Fin d → ℤ, if n = 0 then 0 else ‖Λ.point n‖ ^ (-s)

/-- Analytically continued Epstein zeta function `Z_Λ(s)` via the Mellin--theta representation
(valid for all `s ∈ ℝ \ {d}`, with regular value `Z_Λ(0) = -1` and simple pole at `s = d`). -/
noncomputable def epsteinZeta {d : ℕ} (Λ : UnitLattice d) (s : ℝ) : ℝ :=
  if s = 0 then (-1 : ℝ)
  else
    let q : ℝ := s / 2
    let p : ℝ := (d : ℝ) / 2
    mellinK q * (-(1 / q) + 1 / (q - p) +
      ∫ t in Set.Ioi (1 : ℝ),
        ((Λ.thetaSeries t - 1) * t ^ (q - 1) +
         (Λ.dual.thetaSeries t - 1) * t ^ (p - q - 1)))

/-- Derivative `Z'_Λ(0)` of the Epstein zeta function at `s = 0` via the Frullani--theta integral. -/
noncomputable def epsteinZetaDerivZero {d : ℕ} (Λ : UnitLattice d) : ℝ :=
  (1 / 2 : ℝ) * ∫ t in Set.Ioi (0 : ℝ),
    (Λ.thetaSeries t - 1 - t ^ (-(d : ℝ) / 2) + Real.exp (-Real.pi * t)) / t

/-- Regular part `j_Λ` in the Laurent expansion of `Z_Λ(s) / K(s/2)` at the critical pole `s = d`. -/
noncomputable def epsteinRegularPart {d : ℕ} (Λ : UnitLattice d) : ℝ :=
  (∫ t in Set.Ioc (0 : ℝ) 1,
      t ^ ((d : ℝ) / 2 - 1) * (Λ.thetaSeries t - 1 - t ^ (-(d : ℝ) / 2))) +
  (∫ t in Set.Ioi (1 : ℝ),
      t ^ ((d : ℝ) / 2 - 1) * (Λ.thetaSeries t - 1))

end UnitLattice

/-- Generating matrix of the unit-covolume triangular (hexagonal) lattice `Λ_2 = A_2 ⊂ ℝ^2`. -/
noncomputable def triangularBasis : Matrix (Fin 2) (Fin 2) ℝ :=
  !![hexMinDist, hexMinDist / 2; 0, hexMinDist * Real.sqrt 3 / 2]

/-- The unit-covolume triangular lattice `Λ_2 = A_2 ⊂ ℝ^2`. -/
noncomputable def triangularLattice : UnitLattice 2 where
  basis := triangularBasis
  det_abs_one := by
    have hsqrt3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have h2_pos : (0 : ℝ) ≤ 2 / Real.sqrt 3 := by positivity
    simp only [triangularBasis, Matrix.det_fin_two_of, mul_zero, sub_zero, hexMinDist]
    have hmul :
        Real.sqrt (2 / Real.sqrt 3) * (Real.sqrt (2 / Real.sqrt 3) * Real.sqrt 3 / 2) = 1 := by
      calc
        Real.sqrt (2 / Real.sqrt 3) * (Real.sqrt (2 / Real.sqrt 3) * Real.sqrt 3 / 2)
            = (Real.sqrt (2 / Real.sqrt 3) * Real.sqrt (2 / Real.sqrt 3)) * (Real.sqrt 3 / 2) := by
              ring
        _ = (2 / Real.sqrt 3) * (Real.sqrt 3 / 2) := by
              rw [Real.mul_self_sqrt h2_pos]
        _ = 1 := by field_simp [hsqrt3_pos.ne']
    rw [hmul, abs_one]

/-- Upper-triangular generating matrix of the even unimodular `E_8` root lattice in `ℝ^8`
(columns are the standard `E_8` basis vectors; diagonal `(2, 1, 1, 1, 1, 1, 1, 1/2)`). -/
noncomputable def e8Basis : Matrix (Fin 8) (Fin 8) ℝ :=
  Matrix.of fun i j =>
    if j.1 = 7 then (1 / 2 : ℝ)
    else if i = j then (if j.1 = 0 then (2 : ℝ) else (1 : ℝ))
    else if i.1 + 1 = j.1 then (-1 : ℝ)
    else 0

/-- The even unimodular `E_8` lattice `Λ_8 ⊂ ℝ^8`. -/
noncomputable def e8Lattice : UnitLattice 8 where
  basis := e8Basis
  det_abs_one := by
    have htri : e8Basis.BlockTriangular id := by
      intro i j hij
      simp only [id_eq] at hij
      simp only [e8Basis, Matrix.of_apply]
      have hj7 : j.1 ≠ 7 := by omega
      have hne : i ≠ j := by
        intro h; subst h; exact lt_irrefl _ hij
      have hsucc : i.1 + 1 ≠ j.1 := by omega
      simp [hj7, hne, hsucc]
    rw [Matrix.det_of_isUpperTriangular htri]
    rw [Fin.prod_univ_eight]
    simp [e8Basis]

/-- Characterization of the magic reference lattice `Λ_d` in dimensions `d ∈ {2, 8, 24}`:
`triangularLattice` (`A_2`) for `d = 2`, `e8Lattice` (`E_8`) for `d = 8`, and any even
unimodular self-dual rootless lattice (the Leech lattice `Λ_24`, shortest length `2`) for `d = 24`. -/
def IsMagicLattice : (d : ℕ) → UnitLattice d → Prop
  | 2, Λ => Λ = triangularLattice
  | 8, Λ => Λ = e8Lattice
  | 24, Λ =>
      Λ.dual.pointSet = Λ.pointSet ∧
      (∀ n : Fin 24 → ℤ, ∃ k : ℤ, ‖Λ.point n‖ ^ 2 = 2 * (k : ℝ)) ∧
      (∀ n : Fin 24 → ℤ, n ≠ 0 → (4 : ℝ) ≤ ‖Λ.point n‖ ^ 2) ∧
      (∃ n : Fin 24 → ℤ, ‖Λ.point n‖ ^ 2 = 4)
  | _, _ => False

/-- Scaling factor `α_d` making `α_d Λ_d` an even-integral lattice: `3^(1/4)` for `d = 2`
and `1` for `d ∈ {8, 24}`. -/
noncomputable def evenScale (d : ℕ) : ℝ :=
  if d = 2 then (3 : ℝ) ^ ((1 : ℝ) / 4) else 1

/-! ### External Euclidean Gaussian universal optimality inputs -/

/-- Periodic Gaussian energy per particle (including the diagonal `1`) of a density-one
periodic configuration with period lattice basis `LBasis` (`|det LBasis| = m`) and `m`
base points `F : Fin m → Euc d`. -/
noncomputable def periodicGaussianEnergy {d m : ℕ}
    (LBasis : Matrix (Fin d) (Fin d) ℝ) (F : Fin m → Euc d) (t : ℝ) : ℝ :=
  (1 / (m : ℝ)) * ∑ i : Fin m, ∑ j : Fin m,
    ∑' v : Fin d → ℤ,
      Real.exp (-Real.pi * t *
        ‖F i - F j - (EuclideanSpace.equiv (Fin d) ℝ).symm
          (LBasis.mulVec (fun k => (v k : ℝ)))‖ ^ 2)

/-- External prior input: Euclidean Gaussian universal optimality of `Λ` among all
simple periodic density-one configurations in `ℝ^d`
(OpenAI 2026, Thm. 1.1 for `d = 2`; Cohn--Kumar--Miller--Radchenko--Viazovska 2022,
Thm. 1.4 for `d ∈ {8, 24}`). The base points `F` are pairwise distinct modulo `LBasis · ℤ^d`. -/
def GaussianUniversalOptimality {d : ℕ} (Λ : UnitLattice d) : Prop :=
  ∀ (m : ℕ), 0 < m →
    ∀ (LBasis : Matrix (Fin d) (Fin d) ℝ), |LBasis.det| = (m : ℝ) →
    ∀ (F : Fin m → Euc d),
      (∀ i j : Fin m, ∀ v : Fin d → ℤ,
        F i - F j = (EuclideanSpace.equiv (Fin d) ℝ).symm
          (LBasis.mulVec (fun k => (v k : ℝ))) → i = j) →
      ∀ (t : ℝ), 0 < t →
        Λ.thetaSeries t ≤ periodicGaussianEnergy LBasis F t

/-- External prior input: Lattice uniqueness of `Λ` among unit-covolume lattices achieving
minimal Gaussian theta energy (Cohn--Kumar--Miller--Radchenko--Viazovska 2022, Thm. 1.4
and Cor. 1.5, used only in dimensions `d ∈ {8, 24}`). -/
def GaussianPeriodicUniqueness {d : ℕ} (Λ : UnitLattice d) : Prop :=
  ∀ (L : UnitLattice d) (t : ℝ), 0 < t →
    Λ.thetaSeries t ≤ L.thetaSeries t ∧
    (L.thetaSeries t = Λ.thetaSeries t → L.IsIsometric Λ)

/-! ### Point configurations, discrete and continuous Riesz / logarithmic energies -/

/-- An `N`-point configuration of distinct points lying in `M ⊂ ℝ^m`. -/
abbrev Config {m : ℕ} (M : Set (Euc m)) (N : ℕ) : Type :=
  { x : Fin N → Euc m // (∀ i, x i ∈ M) ∧ Function.Injective x }

/-- Ordered discrete Riesz `s`-energy `E_s(X_N) = ∑_{i ≠ j} ‖x_i - x_j‖^(-s)`. -/
noncomputable def rieszEnergy {m N : ℕ} (s : ℝ) (x : Fin N → Euc m) : ℝ :=
  ∑ i : Fin N, ∑ j : Fin N, if i = j then 0 else ‖x i - x j‖ ^ (-s)

/-- Ordered discrete logarithmic energy `E_log(X_N) = -∑_{i ≠ j} log ‖x_i - x_j‖`. -/
noncomputable def logEnergy {m N : ℕ} (x : Fin N → Euc m) : ℝ :=
  - ∑ i : Fin N, ∑ j : Fin N, if i = j then 0 else Real.log ‖x i - x j‖

/-- Optimal `N`-point Riesz `s`-energy `E_s(M; N)` (infimum for `s > 0`, supremum for `s < 0`). -/
noncomputable def optRieszEnergy {m : ℕ} (M : Set (Euc m)) (s : ℝ) (N : ℕ) : ℝ :=
  if 0 < s then sInf { E : ℝ | ∃ X : Config M N, E = rieszEnergy s X.1 }
  else sSup { E : ℝ | ∃ X : Config M N, E = rieszEnergy s X.1 }

/-- Optimal `N`-point logarithmic energy `E_log(M; N)`. -/
noncomputable def optLogEnergy {m : ℕ} (M : Set (Euc m)) (N : ℕ) : ℝ :=
  sInf { E : ℝ | ∃ X : Config M N, E = logEnergy X.1 }

/-- Continuous Riesz `s`-energy `I_s(M) = ∬ ‖x - y‖^(-s) dσ(x) dσ(y)`. -/
noncomputable def contRieszEnergy {m : ℕ} (σ : Measure (Euc m)) (s : ℝ) : ℝ :=
  ∫ x, ∫ y, ‖x - y‖ ^ (-s) ∂σ ∂σ

/-- Continuous logarithmic energy `W_log(M) = -∬ log ‖x - y‖ dσ(x) dσ(y)`. -/
noncomputable def contLogEnergy {m : ℕ} (σ : Measure (Euc m)) : ℝ :=
  - ∫ x, ∫ y, Real.log ‖x - y‖ ∂σ ∂σ

/-- Microscopic length scale `R = (N / A)^(1/d)`. -/
noncomputable def microScale (A : ℝ) (d N : ℕ) : ℝ :=
  ((N : ℝ) / A) ^ ((1 : ℝ) / (d : ℝ))

/-- Gaussian row integral `b(u) = ∫_M exp(-π u ‖x_0 - y‖^2) dμ(y)`. -/
noncomputable def rowIntegral {m : ℕ} (μ : Measure (Euc m)) (x₀ : Euc m) (u : ℝ) : ℝ :=
  ∫ y, Real.exp (-Real.pi * u * ‖x₀ - y‖ ^ 2) ∂μ

/-- Rescaled Gaussian observable `H_N(t) = N⁻¹ ∑_{i, j} exp(-π t R^2 ‖x_i - x_j‖^2)`. -/
noncomputable def gaussH {m N : ℕ} (A : ℝ) (d : ℕ) (x : Fin N → Euc m) (t : ℝ) : ℝ :=
  let R : ℝ := microScale A d N
  (1 / (N : ℝ)) * ∑ i : Fin N, ∑ j : Fin N,
    Real.exp (-Real.pi * t * (R * ‖x i - x j‖) ^ 2)

/-- Rescaled continuous Gaussian background `B_N(t) = (N / A) b(R^2 t)`. -/
noncomputable def gaussB {m : ℕ} (μ : Measure (Euc m)) (x₀ : Euc m)
    (A : ℝ) (d N : ℕ) (t : ℝ) : ℝ :=
  let R : ℝ := microScale A d N
  ((N : ℝ) / A) * rowIntegral μ x₀ (R ^ 2 * t)

/-- Rescaled Gaussian discrepancy `D_N(t) = H_N(t) - B_N(t)`. -/
noncomputable def gaussD {m N : ℕ} (μ : Measure (Euc m)) (x₀ : Euc m)
    (A : ℝ) (d : ℕ) (x : Fin N → Euc m) (t : ℝ) : ℝ :=
  gaussH A d x t - gaussB μ x₀ A d N t

/-- Manifold regular constant `c_M` appearing in the critical `s = d` constant `C_{d,d}(M)`. -/
noncomputable def manifoldCritConst {m : ℕ} (μ : Measure (Euc m)) (x₀ : Euc m) (d : ℕ) : ℝ :=
  (∫ u in Set.Ioc (0 : ℝ) 1, u ^ ((d : ℝ) / 2 - 1) * rowIntegral μ x₀ u) +
  (∫ u in Set.Ioi (1 : ℝ), u ^ ((d : ℝ) / 2 - 1) * (rowIntegral μ x₀ u - u ^ (-(d : ℝ) / 2)))

/-- Exact critical Riesz energy constant `C_{d,d}(M) = (K(p) / A) (c_M + j_Λ - log A / p)`. -/
noncomputable def criticalEnergyConst {d m : ℕ} (μ : Measure (Euc m)) (x₀ : Euc m)
    (A : ℝ) (Λ : UnitLattice d) : ℝ :=
  let p : ℝ := (d : ℝ) / 2
  (mellinK p / A) * (manifoldCritConst μ x₀ d + Λ.epsteinRegularPart - Real.log A / p)

/-- Near-optimality of a sequence of `N`-point configurations for Riesz exponent `s > -2` (`s ≠ 0`),
matching eq. (1.6) of the paper. -/
def NearOptimalRiesz {m : ℕ} (M : Set (Euc m)) (d : ℕ) (s : ℝ)
    (X : ∀ N : ℕ, Config M N) : Prop :=
  if s = (d : ℝ) then
    Tendsto (fun N : ℕ => (rieszEnergy s (X N).1 - optRieszEnergy M s N) / (N : ℝ) ^ 2)
      atTop (nhds 0)
  else
    Tendsto (fun N : ℕ =>
      (rieszEnergy s (X N).1 - optRieszEnergy M s N) / (N : ℝ) ^ (1 + s / (d : ℝ)))
      atTop (nhds 0)

/-- Near-optimality of a sequence of `N`-point configurations for the logarithmic energy,
matching eq. (1.6) of the paper. -/
def NearOptimalLog {m : ℕ} (M : Set (Euc m)) (X : ∀ N : ℕ, Config M N) : Prop :=
  Tendsto (fun N : ℕ => (logEnergy (X N).1 - optLogEnergy M N) / (N : ℝ))
    atTop (nhds 0)

/-- Unified near-optimality predicate: near-optimal for some Riesz exponent `s > -2` (`s ≠ 0`)
or for the logarithmic energy. -/
def NearOptimalAny {m : ℕ} (M : Set (Euc m)) (d : ℕ) (X : ∀ N : ℕ, Config M N) : Prop :=
  (∃ s : ℝ, -2 < s ∧ s ≠ 0 ∧ NearOptimalRiesz M d s X) ∨ NearOptimalLog M X

/-! ### Extrinsically homogeneous compact smooth submanifolds (purely geometric Section 2 data) -/

/-- A finite volume-preserving `(1 + ε)`-bi-Lipschitz chart atlas and disjoint Borel partition
of a compact `d`-submanifold `M ⊂ ℝ^m` with linear tubular seam volume bound (Lemma 2.1). -/
structure BiLipschitzAtlas (d m : ℕ) (carrier : Set (Euc m)) (volMeasure : Measure (Euc m))
    (ε : ℝ) where
  numCharts : ℕ
  numCharts_pos : 0 < numCharts
  halfSide : Fin numCharts → ℝ
  halfSide_pos : ∀ k, 0 < halfSide k
  chart : Fin numCharts → Euc d → Euc m
  piece : Fin numCharts → Set (Euc m)
  seam : Set (Euc m)
  seam_compact : IsCompact seam
  seamConst : ℝ
  seamConst_pos : 0 < seamConst
  piece_measurable : ∀ k, MeasurableSet (piece k)
  piece_disjoint : Pairwise (fun j k => Disjoint (piece j) (piece k))
  piece_cover : (⋃ k, piece k) = carrier
  piece_subset_chart :
    ∀ k, piece k ⊆ chart k '' { w : Euc d | ∀ r : Fin d, |w r| ≤ halfSide k }
  chart_maps_to :
    ∀ k, ∀ w : Euc d, (∀ r : Fin d, |w r| ≤ 2 * halfSide k) → chart k w ∈ carrier
  chart_injOn :
    ∀ k, Set.InjOn (chart k) { w : Euc d | ∀ r : Fin d, |w r| ≤ 2 * halfSide k }
  chart_continuousOn :
    ∀ k, ContinuousOn (chart k) { w : Euc d | ∀ r : Fin d, |w r| ≤ 2 * halfSide k }
  chart_vol_preserving :
    ∀ k, ∀ E : Set (Euc d), MeasurableSet E →
      E ⊆ { w : Euc d | ∀ r : Fin d, |w r| ≤ 2 * halfSide k } →
      volMeasure (chart k '' E) = volume E
  chart_biLipschitz :
    ∀ k, ∀ w w' : Euc d,
      (∀ r : Fin d, |w r| ≤ 2 * halfSide k) →
      (∀ r : Fin d, |w' r| ≤ 2 * halfSide k) →
      (1 + ε)⁻¹ * ‖w - w'‖ ≤ ‖chart k w - chart k w'‖ ∧
      ‖chart k w - chart k w'‖ ≤ (1 + ε) * ‖w - w'‖
  rel_frontier_subset_seam :
    ∀ k, carrier ∩ closure (piece k) ∩ closure (carrier \ piece k) ⊆ seam
  face_subset_seam :
    ∀ k, chart k '' frontier { w : Euc d | ∀ r : Fin d, |w r| ≤ halfSide k } ⊆ seam
  seam_tubular_bound :
    ∀ δ : ℝ, 0 < δ →
      (volMeasure { x ∈ carrier | Metric.infDist x seam ≤ δ }).toReal ≤ seamConst * δ
  crossRadius : ℝ
  crossRadius_pos : 0 < crossRadius
  cross_piece_hits_seam :
    ∀ j k : Fin numCharts, j ≠ k →
      ∀ x ∈ piece j, ∀ y ∈ piece k, ‖x - y‖ ≤ crossRadius →
        Metric.infDist x seam ≤ 2 * ‖x - y‖

/-- A smooth, compact, boundaryless, extrinsically homogeneous `d`-dimensional submanifold
`M ⊂ ℝ^m` of volume `A > 0` with intrinsic geodesic metric and normal-coordinate structure.
All fields are purely geometric (differential geometry of compact embedded submanifolds,
Section 2); no energy, lattice, or crystallization assumptions appear here. -/
structure HomogeneousManifold (d m : ℕ) where
  carrier : Set (Euc m)
  isCompact : IsCompact carrier
  nonempty : carrier.Nonempty
  volMeasure : Measure (Euc m)
  isFiniteMeasure : IsFiniteMeasure volMeasure
  vol_compl_zero : volMeasure carrierᶜ = 0
  vol : ℝ
  vol_pos : 0 < vol
  vol_eq : volMeasure carrier = ENNReal.ofReal vol
  /-- Extrinsic homogeneity: ambient Euclidean isometries act transitively preserving `M` and `μ_M`. -/
  extrinsic_homog :
    ∀ x ∈ carrier, ∀ y ∈ carrier,
      ∃ T : Euc m ≃ᵢ Euc m,
        T '' carrier = carrier ∧ T x = y ∧ Measure.map T volMeasure = volMeasure
  /-- Intrinsic geodesic extended distance `ϱ_M(x, y)` (infinite between distinct components). -/
  geodDist : Euc m → Euc m → ℝ≥0∞
  geodDist_self : ∀ x ∈ carrier, geodDist x x = 0
  geodDist_symm : ∀ x ∈ carrier, ∀ y ∈ carrier, geodDist x y = geodDist y x
  geodDist_triangle : ∀ x ∈ carrier, ∀ y ∈ carrier, ∀ z ∈ carrier,
    geodDist x z ≤ geodDist x y + geodDist y z
  norm_le_geodDist : ∀ x ∈ carrier, ∀ y ∈ carrier,
    geodDist x y ≠ ⊤ → ‖x - y‖ ≤ (geodDist x y).toReal
  /-- Ahlfors `d`-regularity of `(M, μ_M)` (eq. 2.6). -/
  ahlforsUpperConst : ℝ
  ahlforsLowerConst : ℝ
  ahlforsRadius : ℝ
  ahlforsUpperConst_pos : 0 < ahlforsUpperConst
  ahlforsLowerConst_pos : 0 < ahlforsLowerConst
  ahlforsRadius_pos : 0 < ahlforsRadius
  ahlfors_upper : ∀ z : Euc m, ∀ r : ℝ, 0 < r →
    (volMeasure (carrier ∩ Metric.ball z r)).toReal ≤ ahlforsUpperConst * r ^ d
  ahlfors_lower : ∀ x ∈ carrier, ∀ r : ℝ, 0 < r → r ≤ ahlforsRadius →
    ahlforsLowerConst * r ^ d ≤ (volMeasure (carrier ∩ Metric.ball x r)).toReal
  /-- Local tangent-graph expansion at a basepoint (used to prove Lemma 2.3). -/
  basePoint : Euc m
  basePoint_mem : basePoint ∈ carrier
  graphRadius : ℝ
  graphExtSep : ℝ
  graphConst : ℝ
  graphRadius_pos : 0 < graphRadius
  graphExtSep_pos : 0 < graphExtSep
  graphConst_pos : 0 < graphConst
  graphMap : Euc d → Euc m
  graphHeightSq : Euc d → ℝ
  graphJac : Euc d → ℝ
  graphMap_mem : ∀ v ∈ Metric.ball (0 : Euc d) graphRadius, graphMap v ∈ carrier
  graphMap_dist_sq : ∀ v ∈ Metric.ball (0 : Euc d) graphRadius,
    ‖basePoint - graphMap v‖ ^ 2 = ‖v‖ ^ 2 + graphHeightSq v
  graphHeightSq_nonneg : ∀ v ∈ Metric.ball (0 : Euc d) graphRadius, 0 ≤ graphHeightSq v
  graphHeightSq_bound : ∀ v ∈ Metric.ball (0 : Euc d) graphRadius,
    graphHeightSq v ≤ graphConst * ‖v‖ ^ 4
  graphJac_nonneg : ∀ v ∈ Metric.ball (0 : Euc d) graphRadius, 0 ≤ graphJac v
  graphJac_bound : ∀ v ∈ Metric.ball (0 : Euc d) graphRadius,
    |graphJac v - 1| ≤ graphConst * ‖v‖ ^ 2
  graphExt_sep : ∀ y ∈ carrier \ (graphMap '' Metric.ball (0 : Euc d) graphRadius),
    graphExtSep ≤ ‖basePoint - y‖
  graph_change_of_vars :
    ∀ f : Euc m → ℝ, Continuous f →
      (∫ y in graphMap '' Metric.ball (0 : Euc d) graphRadius, f y ∂volMeasure) =
      ∫ v in Metric.ball (0 : Euc d) graphRadius, f (graphMap v) * graphJac v ∂volume
  /-- Volume-preserving `(1 + ε)`-bi-Lipschitz finite chart atlases for every `ε ∈ (0, 1/2)`. -/
  atlas : ∀ ε : ℝ, 0 < ε → ε < 1 / 2 → BiLipschitzAtlas d m carrier volMeasure ε
  /-- Short-chord geodesic equivalence and local normal-coordinate exponential map (Lemma 2.2). -/
  shortChordRadius : ℝ
  chordGeodConst : ℝ
  injRadius : ℝ
  shortChordRadius_pos : 0 < shortChordRadius
  chordGeodConst_pos : 0 < chordGeodConst
  injRadius_pos : 0 < injRadius
  invExp : Euc m → Euc m → Euc d
  tanProj : Euc m → Euc m → Euc d
  chord_to_geod : ∀ x ∈ carrier, ∀ y ∈ carrier, ‖x - y‖ ≤ shortChordRadius →
    geodDist x y ≠ ⊤ ∧
    (geodDist x y).toReal ≤ ‖x - y‖ * (1 + chordGeodConst * ‖x - y‖ ^ 2)
  invExp_norm : ∀ x ∈ carrier, ∀ y ∈ carrier,
    geodDist x y ≠ ⊤ → (geodDist x y).toReal ≤ injRadius →
    ‖invExp x y‖ = (geodDist x y).toReal
  invExp_tanProj : ∀ x ∈ carrier, ∀ y ∈ carrier,
    geodDist x y ≠ ⊤ → (geodDist x y).toReal ≤ injRadius →
    ‖invExp x y - tanProj x (y - x)‖ ≤ chordGeodConst * ‖x - y‖ ^ 3
  invExp_self : ∀ x ∈ carrier, invExp x x = 0
  invExp_injOn : ∀ x ∈ carrier,
    Set.InjOn (invExp x) { y ∈ carrier | geodDist x y ≠ ⊤ ∧ (geodDist x y).toReal < injRadius }
  invExp_measurable : ∀ x ∈ carrier, Measurable (fun z => invExp z x)
  geodDist_measurable : ∀ x ∈ carrier, Measurable (fun z => geodDist z x)
  /-- Smooth normal-coordinate frame transitions and volume-preserving local shifts (Section 6.1). -/
  normal_coord_radial_avg :
    ∀ f : Euc d → ℝ, Continuous f → HasCompactSupport f →
      (∀ u v : Euc d, ‖u‖ = ‖v‖ → f u = f v) →
      Tendsto (fun N : ℕ =>
        sSup { e : ℝ | ∃ x ∈ carrier,
          e = |((N : ℝ) / vol) *
                (∫ z in { z ∈ carrier | geodDist z x ≠ ⊤ ∧ (geodDist z x).toReal < injRadius },
                  f (microScale vol d N • invExp z x) ∂volMeasure) -
              ∫ u : Euc d, f u ∂volume| })
        atTop (nhds 0)
  normal_coord_shift_invariance :
    ∀ (v : Euc d) (L : ℝ), 0 < L →
      ∃ (C : ℝ) (N₀ : ℕ), 0 < C ∧
        ∀ (N : ℕ), N₀ ≤ N →
          ∃ (T : Euc m → Euc m) (bad : Set (Euc m)),
            Measurable T ∧ MeasurableSet bad ∧
            (volMeasure bad).toReal ≤ C / microScale vol d N ∧
            (∀ z ∈ carrier \ bad, T z ∈ carrier) ∧
            (∀ g : Euc m → ℝ, Measurable g → ∀ B : ℝ, 0 ≤ B →
              (∀ z ∈ carrier, |g z| ≤ B) →
              |(∫ z, g (T z) ∂volMeasure) - ∫ z, g z ∂volMeasure| ≤
                (C / microScale vol d N) * B) ∧
            (∀ z ∈ carrier \ bad, ∀ x ∈ carrier,
              geodDist z x ≠ ⊤ → (geodDist z x).toReal < injRadius →
              ‖microScale vol d N • invExp z x‖ ≤ L →
              geodDist (T z) x ≠ ⊤ ∧ (geodDist (T z) x).toReal < injRadius ∧
              ‖microScale vol d N • invExp (T z) x - (microScale vol d N • invExp z x - v)‖ ≤
                C / microScale vol d N)
  normal_coord_recenter :
    ∀ (b T : ℝ), 0 < b → 0 < T →
      ∃ (C : ℝ) (N₀ : ℕ), 0 < C ∧
        ∀ (N : ℕ), N₀ ≤ N →
          ∀ z ∈ carrier, ∀ x ∈ carrier,
            geodDist z x ≠ ⊤ → (geodDist z x).toReal < injRadius →
            ‖microScale vol d N • invExp z x‖ ≤ b →
            ∃ P : Euc d ≃ₗᵢ[ℝ] Euc d,
              ∀ y ∈ carrier,
                geodDist z y ≠ ⊤ → (geodDist z y).toReal < injRadius →
                ‖microScale vol d N • invExp z y‖ ≤ b + 2 * T + 3 →
                geodDist x y ≠ ⊤ ∧ (geodDist x y).toReal < injRadius ∧
                ‖microScale vol d N • invExp x y -
                  P (microScale vol d N • invExp z y - microScale vol d N • invExp z x)‖ ≤
                  C / microScale vol d N

namespace HomogeneousManifold

/-- Normalized uniform probability measure `σ_M = A⁻¹ μ_M` on `M`. -/
noncomputable def probMeasure {d m : ℕ} (M : HomogeneousManifold d m) : Measure (Euc m) :=
  (ENNReal.ofReal M.vol)⁻¹ • M.volMeasure

/-- Intrinsic rescaled local window at particle `x_i` within radius `T` (eq. 1.7). -/
noncomputable def intrinsicWindowIdx {d m N : ℕ} (M : HomogeneousManifold d m)
    (x : Fin N → Euc m) (T : ℝ) (i : Fin N) : Finset (Fin N) :=
  let R : ℝ := microScale M.vol d N
  Finset.univ.filter fun j =>
    M.geodDist (x i) (x j) ≠ ⊤ ∧ (M.geodDist (x i) (x j)).toReal ≤ T / R

/-- Chordal rescaled local window at particle `x_i` within scaled chordal radius `T`. -/
noncomputable def chordalWindowIdx {d m N : ℕ} (M : HomogeneousManifold d m)
    (x : Fin N → Euc m) (T : ℝ) (i : Fin N) : Finset (Fin N) :=
  let R : ℝ := microScale M.vol d N
  Finset.univ.filter fun j => R * ‖x i - x j‖ ≤ T

end HomogeneousManifold

/-! ### Gruber's hexagonal neighborhood predicate, spherical caps, and closed unit disk -/

/-- Gruber's (2000, p. 11) local regular hexagonal neighborhood condition at particle `i`
with spacing `σ`, relative tolerance `ε`, and distance function `distFn`:
the closed `1.1 σ`-ball around `x_i` contains exactly `x_i` and six distinct neighbors
`y_1, …, y_6` in cyclic order with all radial and consecutive edge lengths in `(1 ± ε) σ`. -/
def IsGruberGood {α : Type*} {N : ℕ} (distFn : α → α → ℝ)
    (x : Fin N → α) (σ ε : ℝ) (i : Fin N) : Prop :=
  ∃ nbr : Fin 6 → Fin N,
    Function.Injective nbr ∧
    (∀ k : Fin 6, nbr k ≠ i) ∧
    (∀ j : Fin N, distFn (x i) (x j) ≤ (11 / 10 : ℝ) * σ ↔
      j = i ∨ ∃ k : Fin 6, j = nbr k) ∧
    (∀ k : Fin 6, |distFn (x i) (x (nbr k)) - σ| ≤ ε * σ) ∧
    (∀ k : Fin 6, |distFn (x (nbr k)) (x (nbr (k + 1))) - σ| ≤ ε * σ)

/-- Simultaneous Gruber hexagonal neighborhood condition in both the extended intrinsic
geodesic distance `geodFn` (excluding `⊤` between disconnected components) and the ambient
chordal distance `chordFn`, with a single shared six-neighbor cyclic witness `nbr : Fin 6 → Fin N`
matching eq. (1.9) and Corollary 6.8 (eq. 6.24). -/
def IsGruberGoodPair {α : Type*} {N : ℕ} (geodFn : α → α → ℝ≥0∞) (chordFn : α → α → ℝ)
    (x : Fin N → α) (σ ε : ℝ) (i : Fin N) : Prop :=
  ∃ nbr : Fin 6 → Fin N,
    Function.Injective nbr ∧
    (∀ k : Fin 6, nbr k ≠ i) ∧
    (∀ j : Fin N, geodFn (x i) (x j) ≤ ENNReal.ofReal ((11 / 10 : ℝ) * σ) ↔
      j = i ∨ ∃ k : Fin 6, j = nbr k) ∧
    (∀ j : Fin N, chordFn (x i) (x j) ≤ (11 / 10 : ℝ) * σ ↔
      j = i ∨ ∃ k : Fin 6, j = nbr k) ∧
    (∀ k : Fin 6, geodFn (x i) (x (nbr k)) ≠ ⊤ ∧
      |(geodFn (x i) (x (nbr k))).toReal - σ| ≤ ε * σ ∧
      |chordFn (x i) (x (nbr k)) - σ| ≤ ε * σ) ∧
    (∀ k : Fin 6, geodFn (x (nbr k)) (x (nbr (k + 1))) ≠ ⊤ ∧
      |(geodFn (x (nbr k)) (x (nbr (k + 1)))).toReal - σ| ≤ ε * σ ∧
      |chordFn (x (nbr k)) (x (nbr (k + 1))) - σ| ≤ ε * σ)

/-- The unit sphere `S^d ⊂ ℝ^(d+1)`. -/
def unitSphere (d : ℕ) : Set (Euc (d + 1)) :=
  Metric.sphere (0 : Euc (d + 1)) 1

/-- Closed spherical cap `C(z, t) = { x ∈ S^d : ⟨x, z⟩ ≥ t }`. -/
def sphericalCap (d : ℕ) (z : Euc (d + 1)) (t : ℝ) : Set (Euc (d + 1)) :=
  { x ∈ unitSphere d | t ≤ @inner ℝ _ _ x z }

/-- Squared `L^2` spherical-cap discrepancy `𝒟_2(X_N)^2` on `S^d` (eq. 6.19). -/
noncomputable def l2CapDiscrepancySq (d : ℕ) (σ : Measure (Euc (d + 1)))
    {N : ℕ} (x : Fin N → Euc (d + 1)) : ℝ :=
  ∫ z, (∫ t in Set.Icc (-1 : ℝ) 1,
    (((Finset.univ.filter (fun i : Fin N => x i ∈ sphericalCap d z t)).card : ℝ) / (N : ℝ) -
      (σ (sphericalCap d z t)).toReal) ^ 2) ∂σ

/-- Optimal squared `L^2` spherical-cap discrepancy `𝒟_2^*(N)^2` on `S^d`. -/
noncomputable def optL2CapDiscrepancySq (d : ℕ) (σ : Measure (Euc (d + 1))) (N : ℕ) : ℝ :=
  sInf { D : ℝ | ∃ X : Config (unitSphere d) N, D = l2CapDiscrepancySq d σ X.1 }

/-- The closed Euclidean unit disk `D = { x ∈ ℝ^2 : ‖x‖ ≤ 1 }`. -/
def closedUnitDisk : Set (Euc 2) :=
  Metric.closedBall (0 : Euc 2) 1

/-- Density `(2π √(1 - ‖y‖^2))⁻¹` of M. Riesz's Coulomb equilibrium measure on the unit disk `D`. -/
noncomputable def rieszDiskDensity (y : Euc 2) : ℝ≥0∞ :=
  if ‖y‖ < 1 then ENNReal.ofReal (1 / (2 * Real.pi * Real.sqrt (1 - ‖y‖ ^ 2))) else 0

/-- M. Riesz's Coulomb equilibrium probability measure `dν(y) = dy / (2π √(1 - ‖y‖^2))` on `D`. -/
noncomputable def rieszDiskMeasure : Measure (Euc 2) :=
  volume.withDensity rieszDiskDensity

/-- Continuous Coulomb energy `ℐ(μ) = ∬ ‖x - y‖⁻¹ dμ(x) dμ(y)` on `ℝ^2`. -/
noncomputable def coulombEnergy2D (μ : Measure (Euc 2)) : ℝ :=
  ∫ x, ∫ y, ‖x - y‖⁻¹ ∂μ ∂μ

end SphericalCrystallization
