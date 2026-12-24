-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SphericalCrystallization.Defs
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

/-! # Auxiliary definitions, and the structure `HomogeneousManifold` -/

@[expose] public section

namespace SphericalCrystallization

open scoped BigOperators Topology ENNReal Matrix Classical
open MeasureTheory Filter

/-- The dimensions `2`, `8` and `24`. -/
def MagicDim (d : ℕ) : Prop := d = 2 ∨ d = 8 ∨ d = 24

/-- Gruber's prescribed nearest-neighbor hexagonal spacing `σ_N = √(2 A / (√3 N))`
for `N` points on a 2-dimensional domain or surface of area `A`. -/
noncomputable def gruberSpacing (A : ℝ) (N : ℕ) : ℝ :=
  Real.sqrt (2 * A / (Real.sqrt 3 * (N : ℝ)))

/-- Stolarsky's invariance constant `κ_d = Γ((d + 1)/2) / (d √π Γ(d/2))`. -/
noncomputable def stolarskyKappa (d : ℕ) : ℝ :=
  Real.Gamma (((d : ℝ) + 1) / 2) / ((d : ℝ) * Real.sqrt Real.pi * Real.Gamma ((d : ℝ) / 2))

/-! ### Unit-covolume lattices, theta series, and Epstein zeta functions -/

namespace UnitLattice

/-- The set of nonzero Euclidean vector lengths `{ ‖v‖ : v ∈ Λ \ {0} }`. -/
def shellRadii {d : ℕ} (Λ : UnitLattice d) : Set ℝ :=
  { r : ℝ | ∃ n : Fin d → ℤ, n ≠ 0 ∧ r = ‖Λ.point n‖ }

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

/-- Scaling factor `α_d` making `α_d Λ_d` an even-integral lattice: `3^(1/4)` for `d = 2`
and `1` for `d ∈ {8, 24}`. -/
noncomputable def evenScale (d : ℕ) : ℝ :=
  if d = 2 then (3 : ℝ) ^ ((1 : ℝ) / 4) else 1

/-! ### Point configurations, discrete and continuous Riesz / logarithmic energies -/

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

/-! ### Extrinsically homogeneous compact smooth submanifolds -/

/-- A finite volume-preserving `(1 + ε)`-bi-Lipschitz chart atlas and disjoint Borel partition
of a compact `d`-submanifold `M ⊂ ℝ^m` with linear tubular seam volume bound. -/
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
All fields are about the geometry of `M`. `exists_homogeneousManifold` constructs them for every compact
smooth submanifold on which isometries act transitively. -/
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
  /-- Ahlfors `d`-regularity of `(M, μ_M)`. -/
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
  /-- Local tangent-graph expansion at a basepoint. -/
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
  /-- Short-chord geodesic equivalence and local normal-coordinate exponential map. -/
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
  invExp_measurable : ∀ x ∈ carrier, Measurable (fun z => invExp z x)
  geodDist_measurable : ∀ x ∈ carrier, Measurable (fun z => geodDist z x)
  /-- Smooth normal-coordinate frame transitions and volume-preserving local shifts. -/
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

/-- Intrinsic rescaled local window at particle `x_i` within radius `T`. -/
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

/-- Simultaneous Gruber hexagonal neighborhood condition in both the extended intrinsic
geodesic distance `geodFn` (excluding `⊤` between disconnected components) and the ambient
chordal distance `chordFn`, with a single shared six-neighbor cyclic witness `nbr : Fin 6 → Fin N`
as in (1.2) and Corollary 5.8. -/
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

/-- Optimal squared `L^2` spherical-cap discrepancy `𝒟_2^*(N)^2` on `S^d`. -/
noncomputable def optL2CapDiscrepancySq (d : ℕ) (σ : Measure (Euc (d + 1))) (N : ℕ) : ℝ :=
  sInf { D : ℝ | ∃ X : Config (unitSphere d) N, D = l2CapDiscrepancySq d σ X.1 }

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
