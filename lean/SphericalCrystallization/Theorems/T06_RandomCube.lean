-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SphericalCrystallization.Core.Basic
public import SphericalCrystallization.Theorems.T05_DualFloorBoxDisc
public import SphericalCrystallization.Theorems.T06_FlatCubeModel

@[expose] public section

namespace SphericalCrystallization

open scoped BigOperators Topology ENNReal Matrix Classical
open MeasureTheory Filter

/-! ### Part 1: Lattice tiling, linear change of variables, and null-hyperplane helpers -/

/-- Volume of an axis-aligned box `∏ r, [a r, b r]` in `Fin d → ℝ`. -/
lemma volume_axisBox {d : ℕ} (a b : Fin d → ℝ) (hab : ∀ r, a r ≤ b r) :
    volume (axisBox a b) = ENNReal.ofReal (∏ r : Fin d, (b r - a r)) := by
  unfold axisBox
  change (Measure.pi (fun _ : Fin d => (volume : Measure ℝ))) (Set.univ.pi fun r => Set.Icc (a r) (b r)) = _
  rw [Measure.pi_pi]
  simp_rw [Real.volume_Icc]
  rw [ENNReal.ofReal_prod_of_nonneg fun r _ => sub_nonneg.mpr (hab r)]

/-- Volume of `[0, 1]^d` is `1`. -/
lemma volume_unitCube {d : ℕ} :
    volume (axisBox (fun _ : Fin d => (0 : ℝ)) (fun _ => 1)) = 1 := by
  rw [volume_axisBox _ _ (fun _ => zero_le_one)]
  simp

/-- Volume of `[0, L]^d` is `L^d` (for `0 ≤ L`). -/
lemma volume_cubeL {d : ℕ} {L : ℝ} (hL : 0 ≤ L) :
    volume (axisBox (fun _ : Fin d => (0 : ℝ)) (fun _ => L)) = ENNReal.ofReal (L ^ d) := by
  rw [volume_axisBox _ _ (fun _ => hL)]
  simp [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Any coordinate hyperplane `{x : Fin d → ℝ | x r = c}` has Lebesgue measure `0`. -/
lemma volume_hyperplane_zero {d : ℕ} (r : Fin d) (c : ℝ) :
    volume { x : Fin d → ℝ | x r = c } = 0 := by
  have hsub : { x : Fin d → ℝ | x r = c } =
      Set.univ.pi (fun j : Fin d => if j = r then ({c} : Set ℝ) else Set.univ) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_univ_pi]
    constructor
    · intro hx j
      by_cases h : j = r
      · subst h; simp [hx]
      · simp [h]
    · intro h
      have hr := h r
      simpa using hr
  rw [hsub]
  change (Measure.pi (fun _ : Fin d => (volume : Measure ℝ))) _ = 0
  rw [Measure.pi_pi]
  exact Finset.prod_eq_zero (Finset.mem_univ r) (by simp)

/-- Any singleton `{x₀}` in `Fin d → ℝ` (`1 ≤ d`) has Lebesgue measure `0`. -/
lemma volume_singleton_pi_zero {d : ℕ} (hd : 1 ≤ d) (x₀ : Fin d → ℝ) :
    volume ({x₀} : Set (Fin d → ℝ)) = 0 := by
  have hsub : ({x₀} : Set (Fin d → ℝ)) ⊆ { x : Fin d → ℝ | x ⟨0, hd⟩ = x₀ ⟨0, hd⟩ } := by
    intro x hx; rw [Set.mem_singleton_iff] at hx; subst hx; rfl
  exact measure_mono_null hsub (volume_hyperplane_zero ⟨0, hd⟩ (x₀ ⟨0, hd⟩))

/-- Linear equivalence on `Fin d → ℝ` induced by an invertible matrix `A`. -/
noncomputable def matrixLinearEquiv {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (hA : A.det ≠ 0) :
    (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ) :=
  Matrix.toLin'OfInv
    (Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hA))
    (Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hA))

lemma matrixLinearEquiv_apply {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (hA : A.det ≠ 0)
    (u : Fin d → ℝ) :
    matrixLinearEquiv A hA u = A.mulVec u := rfl

lemma matrixLinearEquiv_det {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (hA : A.det ≠ 0) :
    LinearMap.det (matrixLinearEquiv A hA : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)) = A.det := by
  have heq : (matrixLinearEquiv A hA : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)) = Matrix.toLin' A := by
    ext u i; rfl
  rw [heq, LinearMap.det_toLin']

/-- Pushforward of Lebesgue measure under `u ↦ A.mulVec u` (`A.det ≠ 0`). -/
lemma map_matrixLinearEquiv_volume {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (hA : A.det ≠ 0) :
    Measure.map (matrixLinearEquiv A hA).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv volume =
      ENNReal.ofReal |A.det|⁻¹ • volume := by
  let e := matrixLinearEquiv A hA
  let eM := e.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  ext s hs
  rw [Measure.map_apply eM.measurable hs, Measure.smul_apply, smul_eq_mul]
  change volume (e ⁻¹' s) = ENNReal.ofReal |A.det|⁻¹ * volume s
  rw [Measure.addHaar_preimage_linearEquiv volume e s]
  have hdet : LinearMap.det (e.symm : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)) = A.det⁻¹ := by
    have hmul : LinearMap.det (e.symm : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)) *
        LinearMap.det (e : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)) = 1 := by
      rw [← LinearMap.det_comp,
        show (e.symm : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)).comp (e : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)) =
          LinearMap.id by ext u; simp, LinearMap.det_id]
    rw [matrixLinearEquiv_det A hA] at hmul
    exact eq_inv_of_mul_eq_one_left hmul
  rw [hdet, abs_inv]

/-- Linear change of variables for an invertible matrix `A : Matrix (Fin d) (Fin d) ℝ`:
`∫ u, f (A.mulVec u) = |A.det|⁻¹ * ∫ x, f x`. -/
lemma integral_mulVec_eq {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (hA : A.det ≠ 0)
    (f : (Fin d → ℝ) → ℝ) :
    (∫ u : Fin d → ℝ, f (A.mulVec u)) = |A.det|⁻¹ * ∫ x : Fin d → ℝ, f x := by
  let eM := (matrixLinearEquiv A hA).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  have h1 := MeasureTheory.integral_map_equiv eM f (μ := (volume : Measure (Fin d → ℝ)))
  rw [map_matrixLinearEquiv_volume A hA, integral_smul_measure, smul_eq_mul,
    ENNReal.toReal_ofReal (inv_nonneg.mpr (abs_nonneg _))] at h1
  exact h1.symm

lemma integrable_mulVec_of_integrable {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (hA : A.det ≠ 0)
    {f : (Fin d → ℝ) → ℝ} (hf : Integrable f volume) :
    Integrable (fun u : Fin d → ℝ => f (A.mulVec u)) volume := by
  let eM := (matrixLinearEquiv A hA).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  have hmap : Integrable f (Measure.map eM volume) := by
    rw [map_matrixLinearEquiv_volume A hA]
    exact hf.smul_measure ENNReal.ofReal_ne_top
  exact (integrable_map_equiv eM f).mp hmap

/-- Preimage of a Lebesgue-null set under an invertible matrix `A.mulVec` is Lebesgue-null. -/
lemma volume_preimage_mulVec_zero {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (hA : A.det ≠ 0)
    {S : Set (Fin d → ℝ)} (hS : volume S = 0) :
    volume { u : Fin d → ℝ | A.mulVec u ∈ S } = 0 := by
  let e := matrixLinearEquiv A hA
  have hpre : { u : Fin d → ℝ | A.mulVec u ∈ S } = e ⁻¹' S := rfl
  rw [hpre, Measure.addHaar_preimage_linearEquiv volume e S, hS, mul_zero]

/-- Preimage of a hyperplane under an affine invertible map `u ↦ A.mulVec (n + u)` has measure `0`. -/
lemma volume_preimage_affine_hyperplane_zero {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (hA : A.det ≠ 0)
    (n : Fin d → ℤ) (r : Fin d) (c : ℝ) :
    volume { u : Fin d → ℝ | (A.mulVec (fun j => (n j : ℝ) + u j)) r = c } = 0 := by
  let c₀ : ℝ := c - (A.mulVec (fun j => (n j : ℝ))) r
  have heq : { u : Fin d → ℝ | (A.mulVec (fun j => (n j : ℝ) + u j)) r = c } =
      { u : Fin d → ℝ | A.mulVec u ∈ { x : Fin d → ℝ | x r = c₀ } } := by
    ext u
    simp only [Set.mem_ofPred_eq, c₀]
    have hadd : (A.mulVec (fun j => (n j : ℝ) + u j)) r =
        (A.mulVec (fun j => (n j : ℝ))) r + (A.mulVec u) r := by
      have h1 : (fun j : Fin d => (n j : ℝ) + u j) = (fun j => (n j : ℝ)) + u := rfl
      rw [h1, Matrix.mulVec_add, Pi.add_apply]
    rw [hadd]
    constructor <;> intro h <;> linarith
  rw [heq]
  exact volume_preimage_mulVec_zero A hA (volume_hyperplane_zero r c₀)

/-- Half-open unit cube `n + [0, 1)^d` in `Fin d → ℝ`. -/
def halfOpenUnitCube {d : ℕ} (n : Fin d → ℤ) : Set (Fin d → ℝ) :=
  Set.univ.pi fun j => Set.Ico (n j : ℝ) ((n j : ℝ) + 1)

lemma measurableSet_halfOpenUnitCube {d : ℕ} (n : Fin d → ℤ) :
    MeasurableSet (halfOpenUnitCube n) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ico

lemma halfOpenUnitCube_disjoint {d : ℕ} :
    Pairwise fun n m : Fin d → ℤ => Disjoint (halfOpenUnitCube n) (halfOpenUnitCube m) := by
  intro n m hnm
  rw [Set.disjoint_left]
  intro x hxn hxm
  apply hnm; ext j
  have h1 := hxn j (Set.mem_univ j)
  have h2 := hxm j (Set.mem_univ j)
  simp only [Set.mem_Ico] at h1 h2
  have hlt1 : (n j : ℝ) < (m j : ℝ) + 1 := lt_of_le_of_lt h1.1 h2.2
  have hlt2 : (m j : ℝ) < (n j : ℝ) + 1 := lt_of_le_of_lt h2.1 h1.2
  have hlt1' : n j < m j + 1 := by exact_mod_cast hlt1
  have hlt2' : m j < n j + 1 := by exact_mod_cast hlt2
  omega

/-- `[0, 1)^d` and `[0, 1]^d` agree up to a Lebesgue-null set in `Fin d → ℝ`. -/
lemma halfOpenUnitCube_zero_ae_eq_axisBox {d : ℕ} :
    (halfOpenUnitCube (0 : Fin d → ℤ) : Set (Fin d → ℝ)) =ᵐ[volume]
      axisBox (fun _ => (0 : ℝ)) (fun _ => 1) := by
  have hsub : halfOpenUnitCube (0 : Fin d → ℤ) ⊆ axisBox (fun _ => (0 : ℝ)) (fun _ => 1) := by
    intro x hx j _
    have hj := hx j (Set.mem_univ j)
    simp only [Pi.zero_apply, Int.cast_zero, zero_add, Set.mem_Ico] at hj
    exact ⟨hj.1, hj.2.le⟩
  have hdiff_sub : axisBox (fun _ => (0 : ℝ)) (fun _ => 1) \ halfOpenUnitCube (0 : Fin d → ℤ) ⊆
      ⋃ r : Fin d, { x : Fin d → ℝ | x r = 1 } := by
    intro x ⟨hx1, hx2⟩
    simp only [halfOpenUnitCube, Set.mem_univ_pi, Pi.zero_apply, Int.cast_zero, zero_add,
      Set.mem_Ico, not_forall] at hx2
    rcases hx2 with ⟨r, hr⟩
    have hxr := hx1 r (Set.mem_univ r)
    simp only [Set.mem_Icc] at hxr
    refine Set.mem_iUnion.mpr ⟨r, ?_⟩
    simp only [Set.mem_ofPred_eq]
    by_contra hne
    exact hr ⟨hxr.1, lt_of_le_of_ne hxr.2 hne⟩
  have hnull : volume (axisBox (fun _ => (0 : ℝ)) (fun _ => 1) \ halfOpenUnitCube (0 : Fin d → ℤ)) = 0 :=
    measure_mono_null hdiff_sub (measure_iUnion_null fun r => volume_hyperplane_zero r 1)
  have hnull2 : volume (halfOpenUnitCube (0 : Fin d → ℤ) \ axisBox (fun _ => (0 : ℝ)) (fun _ => 1)) = 0 := by
    rw [Set.sdiff_eq_empty.mpr hsub, measure_empty]
  exact Filter.EventuallyEq.symm (ae_eq_set.mpr ⟨hnull, hnull2⟩)

/-- Unit-cube tiling integral identity: if `g : (Fin d → ℝ) → ℝ` is integrable and vanishes on
`n + [0, 1]^d` for all `n ∉ boxN`, then
`∫ u in [0, 1]^d, ∑ n ∈ boxN, g (n + u) = ∫ y, g y`. -/
lemma integral_tiling_unit_cube {d : ℕ} (g : (Fin d → ℝ) → ℝ) (boxN : Finset (Fin d → ℤ))
    (hg : Integrable g volume)
    (hsupp : ∀ u ∈ axisBox (fun _ => (0 : ℝ)) (fun _ => 1), ∀ n ∉ boxN,
      g (fun j => (n j : ℝ) + u j) = 0) :
    (∫ u in axisBox (fun _ => (0 : ℝ)) (fun _ => 1), ∑ n ∈ boxN, g (fun j => (n j : ℝ) + u j)) =
      ∫ y : Fin d → ℝ, g y := by
  have hint_n : ∀ n : Fin d → ℤ,
      IntegrableOn (fun u : Fin d → ℝ => g (fun j => (n j : ℝ) + u j))
        (axisBox (fun _ => (0 : ℝ)) (fun _ => 1)) := by
    intro n
    have h1 : Integrable (fun u : Fin d → ℝ => g ((fun j => (n j : ℝ)) + u)) volume :=
      hg.comp_add_left (fun j => (n j : ℝ))
    exact h1.integrableOn
  rw [integral_finsetSum boxN (fun n _ => hint_n n)]
  have hshift : ∀ n : Fin d → ℤ,
      (∫ u in axisBox (fun _ => (0 : ℝ)) (fun _ => 1), g (fun j => (n j : ℝ) + u j)) =
      ∫ y in halfOpenUnitCube n, g y := by
    intro n
    rw [← Measure.restrict_congr_set halfOpenUnitCube_zero_ae_eq_axisBox]
    let v : Fin d → ℝ := fun j => (n j : ℝ)
    have hpre : (fun u : Fin d → ℝ => v + u) ⁻¹' halfOpenUnitCube n =
        halfOpenUnitCube (0 : Fin d → ℤ) := by
      ext u
      simp only [Set.mem_preimage, halfOpenUnitCube, Set.mem_univ_pi, Pi.add_apply, Pi.zero_apply,
        Int.cast_zero, zero_add, Set.mem_Ico, v]
      refine forall_congr' fun j => ?_
      constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
    have hmp : MeasurePreserving (fun u : Fin d → ℝ => v + u) volume volume :=
      measurePreserving_add_left volume v
    have h1 := hmp.setIntegral_preimage_emb (measurableEmbedding_addLeft v) g
      (halfOpenUnitCube n)
    rw [hpre] at h1
    exact h1
  simp_rw [hshift]
  rw [← integral_biUnion_finset boxN (fun n _ => measurableSet_halfOpenUnitCube n)
    (fun n _ m _ hnm => halfOpenUnitCube_disjoint hnm) (fun n _ => hg.integrableOn)]
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_
  -- Write `y = n + u` with `n j = ⌊y j⌋` and `u ∈ [0, 1)^d`
  let n : Fin d → ℤ := fun j => Int.floor (y j)
  let u : Fin d → ℝ := fun j => y j - (n j : ℝ)
  have hu_mem : u ∈ axisBox (fun _ => (0 : ℝ)) (fun _ => 1) := by
    intro j _
    simp only [u, n, Set.mem_Icc]
    exact ⟨sub_nonneg.mpr (Int.floor_le (y j)), by linarith [Int.lt_floor_add_one (y j)]⟩
  have hy_in : y ∈ halfOpenUnitCube n := by
    intro j _
    simp only [n, Set.mem_Ico]
    exact ⟨Int.floor_le (y j), Int.lt_floor_add_one (y j)⟩
  have hn_not : n ∉ boxN := fun hn => hy (Set.mem_biUnion hn hy_in)
  have hy_eq : y = fun j => (n j : ℝ) + u j := by ext j; simp [u]
  rw [hy_eq]
  exact hsupp u hu_mem n hn_not

/-- Combined lattice-shift integral identity:
if `A : Matrix (Fin d) (Fin d) ℝ` has `A.det ≠ 0`, `f : (Fin d → ℝ) → ℝ` is integrable,
and `∀ u ∈ [0, 1]^d, ∀ n ∉ boxN, f (A.mulVec (n + u)) = 0`, then
`∫ u in [0, 1]^d, ∑ n ∈ boxN, f (A.mulVec (n + u)) = |A.det|⁻¹ * ∫ x, f x`. -/
lemma integral_lattice_shift {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (hA : A.det ≠ 0)
    (f : (Fin d → ℝ) → ℝ) (boxN : Finset (Fin d → ℤ))
    (hf : Integrable f volume)
    (hsupp : ∀ u ∈ axisBox (fun _ => (0 : ℝ)) (fun _ => 1), ∀ n ∉ boxN,
      f (A.mulVec (fun j => (n j : ℝ) + u j)) = 0) :
    (∫ u in axisBox (fun _ => (0 : ℝ)) (fun _ => 1),
        ∑ n ∈ boxN, f (A.mulVec (fun j => (n j : ℝ) + u j))) =
      |A.det|⁻¹ * ∫ x : Fin d → ℝ, f x := by
  let g : (Fin d → ℝ) → ℝ := fun y => f (A.mulVec y)
  have hg : Integrable g volume := integrable_mulVec_of_integrable A hA hf
  rw [integral_tiling_unit_cube g boxN hg hsupp]
  exact integral_mulVec_eq A hA f

/-! ### Part 2: Flat-cube random configuration model on `[0, L]^d` -/

/-- Parameters for the unbiased fixed-count random flat-cube model on `[0, L]^d`. -/
structure FlatCubeParams (d : ℕ) where
  hd : 2 ≤ d
  Γ : UnitLattice d
  cΓ : ℝ
  hcΓ : 0 < cΓ
  hfloor : ∀ n : Fin d → ℤ, n ≠ 0 → cΓ ≤ ∏ j : Fin d, |(Γ.dual.point n) j|
  C₁ : ℝ
  hC₁ : 0 < C₁
  hdisc : ∀ (T α : ℝ) (x : Euc d) (a b : Fin d → ℝ),
    2 ≤ T → 1 ≤ α → (∀ j : Fin d, 0 ≤ b j - a j ∧ b j - a j ≤ T) →
    |((Set.ncard { n : Fin d → ℤ |
        ∀ j : Fin d, a j ≤ α * (Γ.point n) j + x j ∧
          α * (Γ.point n) j + x j ≤ b j } : ℝ) -
      α ^ (-(d : ℝ)) * ∏ j : Fin d, (b j - a j))| ≤
      C₁ * (Real.log (2 * T)) ^ d
  L : ℕ
  hL2 : 2 ≤ L
  hL_thresh : 2 * C₁ * (Real.log (2 * (L : ℝ))) ^ d / (L : ℝ) ^ d ≤ 1 / 2

namespace FlatCubeParams

variable {d : ℕ} (P : FlatCubeParams d)

lemma L_pos : (0 : ℝ) < (P.L : ℝ) := by
  have := P.hL2; exact_mod_cast (by omega : 0 < P.L)

lemma d_pos (P : FlatCubeParams d) : 0 < d := by have := P.hd; omega

lemma log2L_pos : 0 < Real.log (2 * (P.L : ℝ)) := by
  apply Real.log_pos
  have : (2 : ℝ) ≤ (P.L : ℝ) := by exact_mod_cast P.hL2
  linarith

/-- Reduced lattice density `ρ_L = 1 - 2 C_1 log^d(2L) / L^d ∈ [1/2, 1)`. -/
noncomputable def rho : ℝ :=
  1 - 2 * P.C₁ * (Real.log (2 * (P.L : ℝ))) ^ d / (P.L : ℝ) ^ d

lemma rho_ge_half : (1 / 2 : ℝ) ≤ P.rho := by
  unfold rho; linarith [P.hL_thresh]

lemma rho_pos : 0 < P.rho := by linarith [P.rho_ge_half]

lemma rho_lt_one : P.rho < 1 := by
  unfold rho
  have h1 : 0 < 2 * P.C₁ * (Real.log (2 * (P.L : ℝ))) ^ d / (P.L : ℝ) ^ d :=
    div_pos (mul_pos (mul_pos (by norm_num) P.hC₁) (pow_pos P.log2L_pos d)) (pow_pos P.L_pos d)
  linarith

/-- Dilation factor `α_L = ρ_L^(-1/d) ∈ (1, 2^(1/d)]`. -/
noncomputable def alpha : ℝ :=
  P.rho ^ (-(1 : ℝ) / (d : ℝ))

lemma alpha_pos : 0 < P.alpha := Real.rpow_pos_of_pos P.rho_pos _

lemma alpha_ge_one : 1 ≤ P.alpha := by
  unfold alpha
  have hexp : -(1 : ℝ) / (d : ℝ) ≤ 0 := by
    have hd : (0 : ℝ) < (d : ℝ) := by exact_mod_cast P.d_pos
    exact div_nonpos_of_nonpos_of_nonneg (by norm_num) hd.le
  exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos P.rho_pos P.rho_lt_one.le hexp

lemma alpha_rpow_neg_d : P.alpha ^ (-(d : ℝ)) = P.rho := by
  unfold alpha
  rw [← Real.rpow_mul P.rho_pos.le]
  have hd : (d : ℝ) ≠ 0 := by exact_mod_cast P.d_pos.ne'
  have hexp : -(1 : ℝ) / (d : ℝ) * -(d : ℝ) = 1 := by field_simp [hd]
  rw [hexp, Real.rpow_one]

lemma alpha_pow_d : P.alpha ^ d = P.rho⁻¹ := by
  rw [← Real.rpow_natCast]
  have h1 : P.alpha ^ (d : ℝ) = (P.alpha ^ (-(d : ℝ)))⁻¹ := by
    rw [Real.rpow_neg P.alpha_pos.le, inv_inv]
  rw [h1, P.alpha_rpow_neg_d]

/-- Generating matrix `A_L = α_L • Γ.basis` of the dilated lattice `α_L Γ`. -/
noncomputable def latMat : Matrix (Fin d) (Fin d) ℝ :=
  P.alpha • P.Γ.basis

lemma latMat_det_abs : |P.latMat.det| = P.rho⁻¹ := by
  unfold latMat
  rw [Matrix.det_smul, Fintype.card_fin, abs_mul, abs_pow, abs_of_pos P.alpha_pos,
    P.Γ.det_abs_one, mul_one, P.alpha_pow_d]

lemma latMat_det_ne : P.latMat.det ≠ 0 := by
  intro h0
  have := P.latMat_det_abs
  rw [h0, abs_zero] at this
  exact (inv_pos.mpr P.rho_pos).ne this

/-- Deterministic upper bound on added points `r_max = ⌈3 C_1 log^d(2L)⌉ + 1`. -/
noncomputable def rMax : ℕ :=
  Nat.ceil (3 * P.C₁ * (Real.log (2 * (P.L : ℝ))) ^ d) + 1

/-- Shifted lattice vector `α_L Γ.basis (n + u)` for `u ∈ [0, 1]^d` and `n ∈ ℤ^d`. -/
noncomputable def shiftPt (u : Fin d → ℝ) (n : Fin d → ℤ) : Fin d → ℝ :=
  P.latMat.mulVec (fun j => (n j : ℝ) + u j)

lemma shiftPt_eq_alpha_point_add (u : Fin d → ℝ) (n : Fin d → ℤ) :
    P.shiftPt u n = fun j => P.alpha * (P.Γ.point n) j + (P.latMat.mulVec u) j := by
  ext j
  unfold shiftPt latMat UnitLattice.point
  have h1 : (fun k : Fin d => (n k : ℝ) + u k) = (fun k => (n k : ℝ)) + u := rfl
  rw [h1, Matrix.mulVec_add, Pi.add_apply, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
  rfl

lemma continuous_shiftPt (n : Fin d → ℤ) : Continuous (fun u : Fin d → ℝ => P.shiftPt u n) := by
  unfold shiftPt
  refine continuous_pi fun j => ?_
  simp only [Matrix.mulVec, dotProduct]
  fun_prop

lemma shiftPt_injective (u : Fin d → ℝ) : Function.Injective (P.shiftPt u) := by
  intro n₁ n₂ h
  have hunit : IsUnit P.latMat.det := isUnit_iff_ne_zero.mpr P.latMat_det_ne
  have hinv := congr_arg P.latMat⁻¹.mulVec h
  dsimp only [shiftPt] at hinv
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit,
    Matrix.one_mulVec, Matrix.one_mulVec] at hinv
  ext j
  have hj := congr_fun hinv j
  have hcast : (n₁ j : ℝ) = (n₂ j : ℝ) := by linarith
  exact_mod_cast hcast

/-- Explicit integer bounding radius for `latIdxBox`. -/
noncomputable def latBound : ℕ :=
  Nat.ceil ((P.L : ℝ) * ∑ i : Fin d, ∑ j : Fin d, |P.latMat⁻¹ i j|) + 2

/-- Fixed finite integer box containing all `n` with `shiftPt u n ∈ [0, L]^d` for `u ∈ [0, 1]^d`. -/
noncomputable def latIdxBox : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun _ : Fin d => Finset.Icc (-(P.latBound : ℤ)) (P.latBound : ℤ)

lemma mem_latIdxBox_of_mem_cube (u : Fin d → ℝ) (hu : u ∈ axisBox (fun _ => (0 : ℝ)) (fun _ => 1))
    (n : Fin d → ℤ) (hn : P.shiftPt u n ∈ axisBox (fun _ => (0 : ℝ)) (fun _ => (P.L : ℝ))) :
    n ∈ P.latIdxBox := by
  simp only [latIdxBox, Fintype.mem_piFinset, Finset.mem_Icc]
  intro i
  have hunit : IsUnit P.latMat.det := isUnit_iff_ne_zero.mpr P.latMat_det_ne
  have hinv : (fun k : Fin d => (n k : ℝ) + u k) = P.latMat⁻¹.mulVec (P.shiftPt u n) := by
    unfold shiftPt
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec]
  have hi := congr_fun hinv i
  have hbound : |(n i : ℝ) + u i| ≤ (P.L : ℝ) * ∑ k : Fin d, ∑ j : Fin d, |P.latMat⁻¹ k j| := by
    rw [hi, Matrix.mulVec, dotProduct]
    have h1 : |∑ j : Fin d, P.latMat⁻¹ i j * P.shiftPt u n j| ≤
        ∑ j : Fin d, |P.latMat⁻¹ i j * P.shiftPt u n j| := Finset.abs_sum_le_sum_abs _ _
    have h2 : ∑ j : Fin d, |P.latMat⁻¹ i j * P.shiftPt u n j| ≤
        ∑ j : Fin d, |P.latMat⁻¹ i j| * (P.L : ℝ) := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [abs_mul]
      have hj := hn j (Set.mem_univ j)
      simp only [Set.mem_Icc] at hj
      have habs : |P.shiftPt u n j| ≤ (P.L : ℝ) := by rw [abs_of_nonneg hj.1]; exact hj.2
      exact mul_le_mul_of_nonneg_left habs (abs_nonneg _)
    have h3 : (∑ j : Fin d, |P.latMat⁻¹ i j| * (P.L : ℝ)) ≤
        (P.L : ℝ) * ∑ k : Fin d, ∑ j : Fin d, |P.latMat⁻¹ k j| := by
      rw [← Finset.sum_mul, mul_comm]
      refine mul_le_mul_of_nonneg_left ?_ P.L_pos.le
      exact Finset.single_le_sum (f := fun k => ∑ j : Fin d, |P.latMat⁻¹ k j|)
        (fun k _ => Finset.sum_nonneg fun j _ => abs_nonneg _) (Finset.mem_univ i)
    exact h1.trans (h2.trans h3)
  have hui := hu i (Set.mem_univ i)
  simp only [Set.mem_Icc] at hui
  have hceil : (P.L : ℝ) * ∑ k : Fin d, ∑ j : Fin d, |P.latMat⁻¹ k j| ≤
      (Nat.ceil ((P.L : ℝ) * ∑ k : Fin d, ∑ j : Fin d, |P.latMat⁻¹ k j|) : ℝ) :=
    Nat.le_ceil _
  have hni_abs : |(n i : ℝ)| ≤ (P.latBound : ℝ) := by
    unfold latBound
    have htri : |(n i : ℝ)| ≤ |(n i : ℝ) + u i| + |u i| := by
      have := abs_add_le ((n i : ℝ) + u i) (-u i)
      simpa [abs_neg] using this
    have hu_abs : |u i| ≤ 1 := by rw [abs_of_nonneg hui.1]; exact hui.2
    push_cast; linarith
  have hni_int : |n i| ≤ (P.latBound : ℤ) := by exact_mod_cast hni_abs
  exact abs_le.mp hni_int

/-- Finite set of lattice points inside `[0, L]^d` for shift `u`. -/
noncomputable def latPts (u : Fin d → ℝ) : Finset (Fin d → ℝ) :=
  (P.latIdxBox.filter fun n => P.shiftPt u n ∈ axisBox (fun _ => (0 : ℝ)) (fun _ => (P.L : ℝ))).image
    (P.shiftPt u)

/-- Exact number of added points `r(u) = L^d - #latPts(u)`. -/
noncomputable def rCount (u : Fin d → ℝ) : ℕ :=
  P.L ^ d - (P.latPts u).card

/-- Deterministic box-discrepancy bound for `latPts u` in ANY sub-box `B = ∏ [a j, b j] ⊆ [0, L]^d`
of side lengths `≤ T` (`2 ≤ T`): `|#(latPts u ∩ B) - ρ_L |B|| ≤ C_1 log^d(2T)`. -/
lemma latPts_box_discrepancy (u : Fin d → ℝ) (hu : u ∈ axisBox (fun _ => (0 : ℝ)) (fun _ => 1))
    (T : ℝ) (a b : Fin d → ℝ) (hT : 2 ≤ T)
    (hsub : ∀ j : Fin d, 0 ≤ a j ∧ a j ≤ b j ∧ b j ≤ (P.L : ℝ) ∧ b j - a j ≤ T) :
    |(((P.latPts u).filter fun x => x ∈ axisBox a b).card : ℝ) -
      P.rho * ∏ j : Fin d, (b j - a j)| ≤
      P.C₁ * (Real.log (2 * T)) ^ d := by
  let xE : Euc d := (EuclideanSpace.equiv (Fin d) ℝ).symm (P.latMat.mulVec u)
  let S : Set (Fin d → ℤ) :=
    { n : Fin d → ℤ | ∀ j : Fin d, a j ≤ P.alpha * (P.Γ.point n) j + xE j ∧
        P.alpha * (P.Γ.point n) j + xE j ≤ b j }
  have hS_eq : S = (P.latIdxBox.filter fun n => P.shiftPt u n ∈ axisBox a b : Set (Fin d → ℤ)) := by
    ext n
    simp only [S, Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, axisBox, Set.mem_univ_pi,
      Set.mem_Icc]
    have hpt : ∀ j : Fin d, P.alpha * (P.Γ.point n) j + xE j = P.shiftPt u n j := fun j => by
      rw [P.shiftPt_eq_alpha_point_add u n]; rfl
    simp_rw [hpt]
    constructor
    · intro h
      refine ⟨P.mem_latIdxBox_of_mem_cube u hu n ?_, h⟩
      intro j _
      have hj := h j
      have hs := hsub j
      exact ⟨hs.1.trans hj.1, hj.2.trans hs.2.2.1⟩
    · exact fun h => h.2
  have hcard_eq : ((P.latPts u).filter fun x => x ∈ axisBox a b).card = S.ncard := by
    rw [hS_eq, Set.ncard_coe_finset]
    unfold latPts
    rw [Finset.filter_image]
    have hfilt : (P.latIdxBox.filter fun n => P.shiftPt u n ∈ axisBox (fun _ => (0 : ℝ)) (fun _ => (P.L : ℝ))).filter
        (fun n => P.shiftPt u n ∈ axisBox a b) =
        P.latIdxBox.filter fun n => P.shiftPt u n ∈ axisBox a b := by
      ext n
      simp only [Finset.mem_filter]
      constructor
      · exact fun ⟨⟨h1, _⟩, h3⟩ => ⟨h1, h3⟩
      · intro ⟨h1, h2⟩
        refine ⟨⟨h1, fun j _ => ?_⟩, h2⟩
        have hj := h2 j (Set.mem_univ j)
        have hs := hsub j
        exact ⟨hs.1.trans hj.1, hj.2.trans hs.2.2.1⟩
    rw [Finset.card_image_of_injective _ (P.shiftPt_injective u), hfilt]
  rw [hcard_eq, ← P.alpha_rpow_neg_d]
  exact P.hdisc T P.alpha xE a b hT P.alpha_ge_one
    (fun j => ⟨sub_nonneg.mpr (hsub j).2.1, (hsub j).2.2.2⟩)

/-- Deterministic bounds on `rCount u` for all `u ∈ [0, 1]^d`:
`C_1 log^d(2L) ≤ rCount u ≤ 3 C_1 log^d(2L) ≤ rMax` and `(latPts u).card ≤ L^d`. -/
lemma rCount_bounds (u : Fin d → ℝ) (hu : u ∈ axisBox (fun _ => (0 : ℝ)) (fun _ => 1)) :
    (P.latPts u).card ≤ P.L ^ d ∧
    P.C₁ * (Real.log (2 * (P.L : ℝ))) ^ d ≤ (P.rCount u : ℝ) ∧
    (P.rCount u : ℝ) ≤ 3 * P.C₁ * (Real.log (2 * (P.L : ℝ))) ^ d ∧
    P.rCount u ≤ P.rMax := by
  have hdiscL := P.latPts_box_discrepancy u hu (P.L : ℝ)
    (fun _ => (0 : ℝ)) (fun _ => (P.L : ℝ)) (by exact_mod_cast P.hL2)
    (fun _ => ⟨le_rfl, P.L_pos.le, le_rfl, by linarith⟩)
  have hfilt : (P.latPts u).filter (fun x => x ∈ axisBox (fun _ => (0 : ℝ)) (fun _ => (P.L : ℝ))) =
      P.latPts u := by
    ext x
    simp only [Finset.mem_filter, and_iff_left_iff_imp, latPts, Finset.mem_image]
    rintro ⟨n, hn, rfl⟩
    exact hn.2
  rw [hfilt] at hdiscL
  have hvol : (∏ _j : Fin d, ((P.L : ℝ) - 0)) = (P.L : ℝ) ^ d := by
    simp [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hvol] at hdiscL
  have hrhoL : P.rho * (P.L : ℝ) ^ d = (P.L : ℝ) ^ d - 2 * P.C₁ * (Real.log (2 * (P.L : ℝ))) ^ d := by
    unfold rho
    have hLpow_ne : (P.L : ℝ) ^ d ≠ 0 := pow_ne_zero d P.L_pos.ne'
    field_simp [hLpow_ne]
  rw [hrhoL, abs_le] at hdiscL
  have hlog_pos : 0 < P.C₁ * (Real.log (2 * (P.L : ℝ))) ^ d :=
    mul_pos P.hC₁ (pow_pos P.log2L_pos d)
  have hcard_le_real : ((P.latPts u).card : ℝ) ≤ (P.L : ℝ) ^ d := by linarith [hdiscL.2]
  have hcard_le : (P.latPts u).card ≤ P.L ^ d := by exact_mod_cast hcard_le_real
  have hr_cast : (P.rCount u : ℝ) = (P.L : ℝ) ^ d - ((P.latPts u).card : ℝ) := by
    unfold rCount
    rw [Nat.cast_sub hcard_le, Nat.cast_pow]
  have hr_ge : P.C₁ * (Real.log (2 * (P.L : ℝ))) ^ d ≤ (P.rCount u : ℝ) := by linarith [hdiscL.2]
  have hr_le : (P.rCount u : ℝ) ≤ 3 * P.C₁ * (Real.log (2 * (P.L : ℝ))) ^ d := by linarith [hdiscL.1]
  have hr_le_max : P.rCount u ≤ P.rMax := by
    unfold rMax
    have hceil : 3 * P.C₁ * (Real.log (2 * (P.L : ℝ))) ^ d ≤
        (Nat.ceil (3 * P.C₁ * (Real.log (2 * (P.L : ℝ))) ^ d) : ℝ) := Nat.le_ceil _
    have h1 : (P.rCount u : ℝ) ≤ (Nat.ceil (3 * P.C₁ * (Real.log (2 * (P.L : ℝ))) ^ d) + 1 : ℕ) := by
      push_cast; linarith
    exact_mod_cast h1
  exact ⟨hcard_le, hr_ge, hr_le, hr_le_max⟩

/-- Probability space `Ω = [0, 1]^d × ([0, L]^d)^{rMax}` for one flat cube. -/
abbrev Omega (P : FlatCubeParams d) : Type :=
  (Fin d → ℝ) × (Fin P.rMax → Fin d → ℝ)

/-- Uniform probability measure on `[0, 1]^d`. -/
noncomputable def muU (_P : FlatCubeParams d) : Measure (Fin d → ℝ) :=
  volume.restrict (axisBox (fun _ => (0 : ℝ)) (fun _ => 1))

/-- Uniform probability measure on `[0, L]^d`. -/
noncomputable def muBox (P : FlatCubeParams d) : Measure (Fin d → ℝ) :=
  (ENNReal.ofReal ((P.L : ℝ) ^ d))⁻¹ •
    volume.restrict (axisBox (fun _ => (0 : ℝ)) (fun _ => (P.L : ℝ)))

/-- Product probability measure on `([0, L]^d)^{rMax}` for the pre-allocated added points. -/
noncomputable def muAdd (P : FlatCubeParams d) : Measure (Fin P.rMax → Fin d → ℝ) :=
  Measure.pi fun _ : Fin P.rMax => P.muBox

/-- Joint probability measure `μ_flat = μ_u × μ_add` on `Ω`. -/
noncomputable def muFlat (P : FlatCubeParams d) : Measure P.Omega :=
  P.muU.prod P.muAdd

instance instIsProbabilityMeasure_muU (P : FlatCubeParams d) : IsProbabilityMeasure P.muU :=
  ⟨by rw [muU, Measure.restrict_apply_univ, volume_unitCube]⟩

instance instIsProbabilityMeasure_muBox (P : FlatCubeParams d) : IsProbabilityMeasure P.muBox :=
  ⟨by
    rw [muBox, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
      volume_cubeL P.L_pos.le]
    exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (pow_pos P.L_pos d)).ne'
      ENNReal.ofReal_ne_top⟩

instance instIsProbabilityMeasure_muAdd (P : FlatCubeParams d) : IsProbabilityMeasure P.muAdd :=
  Measure.pi.instIsProbabilityMeasure _

instance instIsProbabilityMeasure_muFlat (P : FlatCubeParams d) : IsProbabilityMeasure P.muFlat :=
  Measure.prod.instIsProbabilityMeasure _ _

lemma integral_muBox (f : (Fin d → ℝ) → ℝ) :
    (∫ x, f x ∂P.muBox) = ((P.L : ℝ) ^ d)⁻¹ * ∫ x in axisBox (fun _ => (0 : ℝ)) (fun _ => (P.L : ℝ)), f x := by
  rw [muBox, integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (pow_nonneg P.L_pos.le d)]

/-- Full random point set `P_flat ω = latPts ω.1 ∪ {ω.2 k | k < rCount ω.1}` in `[0, L]^d`. -/
noncomputable def flatPts (ω : P.Omega) : Finset (Fin d → ℝ) :=
  P.latPts ω.1 ∪ (Finset.univ.filter fun k : Fin P.rMax => k.1 < P.rCount ω.1).image ω.2

/-- Almost surely under `μ_flat`: `ω.1 ∈ [0, 1]^d`, every `ω.2 k ∈ [0, L]^d`,
all `ω.2 k` are pairwise distinct and disjoint from `latPts ω.1`, so `#flatPts ω = L^d`. -/
lemma flatPts_ae_good :
    ∀ᵐ ω ∂P.muFlat,
      ω.1 ∈ axisBox (fun _ => (0 : ℝ)) (fun _ => 1) ∧
      (∀ k : Fin P.rMax, ω.2 k ∈ axisBox (fun _ => (0 : ℝ)) (fun _ => (P.L : ℝ))) ∧
      Function.Injective ω.2 ∧
      (∀ k : Fin P.rMax, ω.2 k ∉ P.latPts ω.1) ∧
      (P.flatPts ω).card = P.L ^ d := by
  have hu_ae : ∀ᵐ u ∂P.muU, u ∈ axisBox (fun _ => (0 : ℝ)) (fun _ => 1) :=
    ae_restrict_mem (measurableSet_axisBox _ _)
  have hw_mem_ae : ∀ᵐ w ∂P.muAdd,
      ∀ k : Fin P.rMax, w k ∈ axisBox (fun _ => (0 : ℝ)) (fun _ => (P.L : ℝ)) := by
    rw [ae_all_iff]
    intro k
    have hmp : MeasurePreserving (Function.eval k) P.muAdd P.muBox :=
      MeasureTheory.measurePreserving_eval (fun _ : Fin P.rMax => P.muBox) k
    have h1 : ∀ᵐ x ∂P.muBox, x ∈ axisBox (fun _ => (0 : ℝ)) (fun _ => (P.L : ℝ)) := by
      rw [ae_iff, muBox, Measure.smul_apply]
      change _ • (volume.restrict (axisBox (fun _ => (0 : ℝ)) (fun _ => (P.L : ℝ))))
        (axisBox (fun _ => (0 : ℝ)) (fun _ => (P.L : ℝ)))ᶜ = 0
      rw [Measure.restrict_apply (measurableSet_axisBox _ _).compl]
      simp
    exact hmp.quasiMeasurePreserving.ae h1
  have hmuBox_sing : ∀ x₀ : Fin d → ℝ, P.muBox {x₀} = 0 := by
    intro x₀
    rw [muBox, Measure.smul_apply, Measure.restrict_apply (measurableSet_singleton x₀)]
    have h0 : volume ({x₀} ∩ axisBox (fun _ => (0 : ℝ)) (fun _ => (P.L : ℝ))) = 0 :=
      measure_mono_null Set.inter_subset_left (volume_singleton_pi_zero (by have := P.hd; omega) x₀)
    rw [h0, smul_zero]
  have hw_inj_ae : ∀ᵐ w ∂P.muAdd, Function.Injective w := by
    have hpair : ∀ k₁ k₂ : Fin P.rMax, k₁ ≠ k₂ → ∀ᵐ w ∂P.muAdd, w k₁ ≠ w k₂ := by
      intro k₁ k₂ hne
      have hmeas_eq : MeasurableSet { w : Fin P.rMax → Fin d → ℝ | w k₁ = w k₂ } :=
        measurableSet_eq_fun (measurable_pi_apply k₁) (measurable_pi_apply k₂)
      rw [ae_iff]
      simp only [ne_eq, not_not]
      -- Use Fubini on the `k₁`-th coordinate via `measurePreserving_piFinSuccAbove`?
      -- Even simpler: integrate the indicator `1_{w k₁ = w k₂}`!
      have hprod : P.muAdd { w | w k₁ = w k₂ } =
          (P.muBox.prod P.muBox) { p : (Fin d → ℝ) × (Fin d → ℝ) | p.1 = p.2 } := by
        let proj : (Fin P.rMax → Fin d → ℝ) → (Fin d → ℝ) × (Fin d → ℝ) := fun w => (w k₁, w k₂)
        have hmap : Measure.map proj P.muAdd = P.muBox.prod P.muBox := by
          symm
          refine Measure.prod_eq fun s t hs ht => ?_
          rw [Measure.map_apply ((measurable_pi_apply k₁).prodMk (measurable_pi_apply k₂)) (hs.prod ht)]
          have hpre : proj ⁻¹' (s ×ˢ t) =
              Set.univ.pi fun k : Fin P.rMax => if k = k₁ then s else if k = k₂ then t else Set.univ := by
            ext w
            simp only [Set.mem_preimage, Set.mem_prod, proj, Set.mem_univ_pi]
            constructor
            · rintro ⟨h1, h2⟩ k
              by_cases hk1 : k = k₁
              · subst hk1; simpa using h1
              · by_cases hk2 : k = k₂
                · subst hk2; simp [hk1, h2]
                · simp [hk1, hk2]
            · intro h
              refine ⟨by simpa using h k₁, ?_⟩
              have h2 := h k₂
              simpa [hne.symm] using h2
          rw [hpre, muAdd, Measure.pi_pi]
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k₁)]
          have hk2_mem : k₂ ∈ Finset.univ.erase k₁ := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ k₂⟩
          rw [← Finset.mul_prod_erase _ _ hk2_mem]
          simp only [↓reduceIte, hne.symm]
          have hrest : ∏ k ∈ (Finset.univ.erase k₁).erase k₂,
              P.muBox (if k = k₁ then s else if k = k₂ then t else Set.univ) = 1 := by
            refine Finset.prod_eq_one fun k hk => ?_
            have hk2 : k ≠ k₂ := (Finset.mem_erase.mp hk).1
            have hk1 : k ≠ k₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
            simp [hk1, hk2]
          rw [hrest, mul_one]
        rw [← hmap, Measure.map_apply ((measurable_pi_apply k₁).prodMk (measurable_pi_apply k₂))
          (measurableSet_eq_fun measurable_fst measurable_snd)]
        rfl
      rw [hprod, Measure.prod_apply (measurableSet_eq_fun measurable_fst measurable_snd)]
      have hsec : ∀ x : Fin d → ℝ,
          P.muBox (Prod.mk x ⁻¹' { p : (Fin d → ℝ) × (Fin d → ℝ) | p.1 = p.2 }) = 0 := by
        intro x
        have heq : Prod.mk x ⁻¹' { p : (Fin d → ℝ) × (Fin d → ℝ) | p.1 = p.2 } = {x} := by
          ext y; simp [eq_comm]
        rw [heq]; exact hmuBox_sing x
      simp_rw [hsec]
      simp
    have hall : ∀ᵐ w ∂P.muAdd, ∀ k₁ k₂ : Fin P.rMax, k₁ ≠ k₂ → w k₁ ≠ w k₂ := by
      rw [ae_all_iff]; intro k₁; rw [ae_all_iff]; intro k₂
      by_cases hne : k₁ = k₂
      · exact Filter.Eventually.of_forall fun _ h => absurd hne h
      · exact (hpair k₁ k₂ hne).mono fun _ h _ => h
    exact hall.mono fun w hw k₁ k₂ h => by by_contra hne; exact hw k₁ k₂ hne h
  have hdisj_ae : ∀ᵐ ω ∂P.muFlat, ∀ k : Fin P.rMax, ω.2 k ∉ P.latPts ω.1 := by
    rw [ae_all_iff]
    intro k
    have hmeas_bad : MeasurableSet { ω : P.Omega | ω.2 k ∈ P.latPts ω.1 } := by
      have heq : { ω : P.Omega | ω.2 k ∈ P.latPts ω.1 } =
          ⋃ n ∈ P.latIdxBox,
            ({ ω : P.Omega | P.shiftPt ω.1 n ∈ axisBox (fun _ => (0 : ℝ)) (fun _ => (P.L : ℝ)) } ∩
             { ω : P.Omega | ω.2 k = P.shiftPt ω.1 n }) := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, latPts, Finset.mem_image,
          Finset.mem_filter]
        constructor
        · rintro ⟨n, ⟨hn1, hn2⟩, hn3⟩; exact ⟨n, hn1, hn2, hn3.symm⟩
        · rintro ⟨n, hn1, hn2, hn3⟩; exact ⟨n, ⟨hn1, hn2⟩, hn3.symm⟩
      rw [heq]
      refine MeasurableSet.biUnion P.latIdxBox.countable_toSet fun n _ => ?_
      have hcont_sh : Continuous (fun u : Fin d → ℝ => P.shiftPt u n) := P.continuous_shiftPt n
      exact ((measurableSet_axisBox _ _).preimage (hcont_sh.measurable.comp measurable_fst)).inter
        (measurableSet_eq_fun ((measurable_pi_apply k).comp measurable_snd)
          (hcont_sh.measurable.comp measurable_fst))
    rw [ae_iff]
    simp only [not_not]
    rw [muFlat, Measure.prod_apply hmeas_bad]
    have hsec : ∀ u : Fin d → ℝ,
        P.muAdd (Prod.mk u ⁻¹' { ω : P.Omega | ω.2 k ∈ P.latPts ω.1 }) = 0 := by
      intro u
      have hmp : MeasurePreserving (Function.eval k) P.muAdd P.muBox :=
        MeasureTheory.measurePreserving_eval (fun _ : Fin P.rMax => P.muBox) k
      have hpre : Prod.mk u ⁻¹' { ω : P.Omega | ω.2 k ∈ P.latPts ω.1 } =
          (Function.eval k) ⁻¹' (P.latPts u : Set (Fin d → ℝ)) := rfl
      rw [hpre, hmp.measure_preimage (Finset.finite_toSet _).measurableSet.nullMeasurableSet]
      have hsub : (P.latPts u : Set (Fin d → ℝ)) = ⋃ x ∈ P.latPts u, ({x} : Set (Fin d → ℝ)) := by
        ext y; simp
      rw [hsub]
      exact (measure_biUnion_null_iff (P.latPts u).countable_toSet).mpr fun x _ => hmuBox_sing x
    simp_rw [hsec]
    simp
  have h1 : ∀ᵐ ω ∂P.muFlat, ω.1 ∈ axisBox (fun _ => (0 : ℝ)) (fun _ => 1) :=
    QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst hu_ae
  have h2 : ∀ᵐ ω ∂P.muFlat, ∀ k : Fin P.rMax, ω.2 k ∈ axisBox (fun _ => (0 : ℝ)) (fun _ => (P.L : ℝ)) :=
    QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd hw_mem_ae
  have h3 : ∀ᵐ ω ∂P.muFlat, Function.Injective ω.2 :=
    QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd hw_inj_ae
  filter_upwards [h1, h2, h3, hdisj_ae] with ω hu hw hinj hdisj
  refine ⟨hu, hw, hinj, hdisj, ?_⟩
  have hrc := P.rCount_bounds ω.1 hu
  unfold flatPts
  rw [Finset.card_union_of_disjoint]
  · rw [Finset.card_image_of_injective _ hinj]
    have hfilt_card : (Finset.univ.filter fun k : Fin P.rMax => k.1 < P.rCount ω.1).card = P.rCount ω.1 := by
      have hbij : (Finset.univ.filter fun k : Fin P.rMax => k.1 < P.rCount ω.1).card =
          (Finset.range (P.rCount ω.1)).card := by
        refine Finset.card_bij (fun k _ => k.1) ?_ ?_ ?_
        · intro k hk; exact Finset.mem_range.mpr (Finset.mem_filter.mp hk).2
        · intro k₁ _ k₂ _ h; exact Fin.ext h
        · intro m hm
          have hlt : m < P.rCount ω.1 := Finset.mem_range.mp hm
          exact ⟨⟨m, lt_of_lt_of_le hlt hrc.2.2.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
      rw [hbij, Finset.card_range]
    rw [hfilt_card, rCount]
    omega
  · rw [Finset.disjoint_left]
    intro x hx hx2
    rcases Finset.mem_image.mp hx2 with ⟨k, _, rfl⟩
    exact hdisj k hx

/-- Almost surely no point of `flatPts ω` lies on a given finite family of coordinate hyperplanes. -/
lemma flatPts_ae_avoid_hyperplanes (r : Fin d) (S : Finset ℝ) :
    ∀ᵐ ω ∂P.muFlat, ∀ x ∈ P.flatPts ω, x r ∉ S := by
  have hlat_ae : ∀ᵐ u ∂P.muU, ∀ n ∈ P.latIdxBox, ∀ c ∈ S, P.shiftPt u n r ≠ c := by
    have h1 : ∀ n ∈ P.latIdxBox, ∀ c ∈ S, ∀ᵐ u ∂P.muU, P.shiftPt u n r ≠ c := by
      intro n _ c _
      rw [muU, ae_restrict_iff' (measurableSet_axisBox _ _)]
      have h0 : volume { u : Fin d → ℝ | P.shiftPt u n r = c } = 0 :=
        volume_preimage_affine_hyperplane_zero P.latMat P.latMat_det_ne n r c
      have hae : ∀ᵐ u ∂volume, P.shiftPt u n r ≠ c := by
        rw [ae_iff]; simpa using h0
      filter_upwards [hae] with u hu _; exact hu
    have h2 : ∀ᵐ u ∂P.muU, ∀ n ∈ P.latIdxBox, ∀ c ∈ S, P.shiftPt u n r ≠ c := by
      rw [Filter.eventually_all_finset]
      intro n hn
      rw [Filter.eventually_all_finset]
      exact fun c hc => h1 n hn c hc
    exact h2
  have hadd_ae : ∀ᵐ w ∂P.muAdd, ∀ k : Fin P.rMax, ∀ c ∈ S, w k r ≠ c := by
    rw [ae_all_iff]; intro k
    rw [Filter.eventually_all_finset]; intro c _
    have hmp : MeasurePreserving (Function.eval k) P.muAdd P.muBox :=
      MeasureTheory.measurePreserving_eval (fun _ : Fin P.rMax => P.muBox) k
    have h0 : P.muBox { x : Fin d → ℝ | x r = c } = 0 := by
      rw [muBox, Measure.smul_apply, Measure.restrict_apply
        (measurableSet_eq_fun (measurable_pi_apply r) measurable_const)]
      have hv : volume ({ x : Fin d → ℝ | x r = c } ∩ axisBox (fun _ => (0 : ℝ)) (fun _ => (P.L : ℝ))) = 0 :=
        measure_mono_null Set.inter_subset_left (volume_hyperplane_zero r c)
      rw [hv, smul_zero]
    have hae : ∀ᵐ x ∂P.muBox, x r ≠ c := by rw [ae_iff]; simpa using h0
    exact hmp.quasiMeasurePreserving.ae hae
  have h1 := QuasiMeasurePreserving.ae
    (Measure.quasiMeasurePreserving_fst (μ := P.muU) (ν := P.muAdd)) hlat_ae
  have h2 := QuasiMeasurePreserving.ae
    (Measure.quasiMeasurePreserving_snd (μ := P.muU) (ν := P.muAdd)) hadd_ae
  filter_upwards [h1, h2] with ω hlat hadd x hx hc
  unfold flatPts at hx
  rcases Finset.mem_union.mp hx with hx1 | hx2
  · rcases Finset.mem_image.mp hx1 with ⟨n, hn, rfl⟩
    exact hlat n (Finset.mem_filter.mp hn).1 (P.shiftPt ω.1 n r) hc rfl
  · rcases Finset.mem_image.mp hx2 with ⟨k, _, rfl⟩
    exact hadd k (ω.2 k r) hc rfl

/-- Exact unbiased expectation identity for a single test function `φ` on `[0, L]^d`:
`E[∑ x ∈ flatPts ω, φ x] = ∫ x in [0, L]^d, φ x`. -/
theorem flatPts_unbiased_sum (φ : (Fin d → ℝ) → ℝ)
    (hφ : IntegrableOn φ (axisBox (fun _ => (0 : ℝ)) (fun _ => (P.L : ℝ))) volume) :
    (∫ ω, (∑ x ∈ P.flatPts ω, φ x) ∂P.muFlat) =
      ∫ x in axisBox (fun _ => (0 : ℝ)) (fun _ => (P.L : ℝ)), φ x := by
  let boxL : Set (Fin d → ℝ) := axisBox (fun _ => (0 : ℝ)) (fun _ => (P.L : ℝ))
  have hboxL_meas : MeasurableSet boxL := measurableSet_axisBox _ _
  -- Step 1: Lattice-point expectation equals `ρ_L * ∫_{boxL} φ`
  have hlat_exp : (∫ u, (∑ x ∈ P.latPts u, φ x) ∂P.muU) =
      P.rho * ∫ x in boxL, φ x := by
    have hpt : ∀ u ∈ axisBox (fun _ => (0 : ℝ)) (fun _ => 1),
        (∑ x ∈ P.latPts u, φ x) = ∑ n ∈ P.latIdxBox, boxL.indicator φ (P.shiftPt u n) := by
      intro u _
      unfold latPts
      rw [Finset.sum_image (fun n₁ _ n₂ _ h => P.shiftPt_injective u h), Finset.sum_filter]
      refine Finset.sum_congr rfl fun n _ => ?_
      by_cases hn : P.shiftPt u n ∈ boxL
      · rw [ite_eq_left_iff.mpr fun h => False.elim (h hn), Set.indicator_of_mem hn]
      · rw [ite_eq_right_iff.mpr fun h => False.elim (hn h), Set.indicator_of_notMem hn]
    rw [muU, setIntegral_congr_fun (measurableSet_axisBox _ _) hpt]
    have hres := integral_lattice_shift P.latMat P.latMat_det_ne (boxL.indicator φ) P.latIdxBox
      ((integrable_indicator_iff hboxL_meas).mpr hφ)
      (fun u hu n hn => Set.indicator_of_notMem (fun hmem => hn (P.mem_latIdxBox_of_mem_cube u hu n hmem)) _)
    dsimp only [shiftPt]
    rw [hres, P.latMat_det_abs, inv_inv, integral_indicator hboxL_meas]
  -- Step 2: Expected count `E[rCount u] = (1 - ρ_L) * L^d`
  have hr_exp : (∫ u, (P.rCount u : ℝ) ∂P.muU) = (1 - P.rho) * (P.L : ℝ) ^ d := by
    have hlat1 : (∫ u, ((P.latPts u).card : ℝ) ∂P.muU) = P.rho * (P.L : ℝ) ^ d := by
      have h1 : IntegrableOn (fun _ : Fin d → ℝ => (1 : ℝ)) boxL := integrableOn_const (by
        rw [volume_cubeL P.L_pos.le]; exact ENNReal.ofReal_ne_top)
      have hpt : ∀ u ∈ axisBox (fun _ => (0 : ℝ)) (fun _ => 1),
          ((P.latPts u).card : ℝ) = ∑ n ∈ P.latIdxBox, boxL.indicator (fun _ => (1 : ℝ)) (P.shiftPt u n) := by
        intro u _
        unfold latPts
        rw [Finset.card_image_of_injective _ (P.shiftPt_injective u), Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun n _ => ?_
        by_cases hn : P.shiftPt u n ∈ boxL
        · rw [ite_eq_left_iff.mpr fun h => False.elim (h hn), Nat.cast_one, Set.indicator_of_mem hn]
        · rw [ite_eq_right_iff.mpr fun h => False.elim (hn h), Nat.cast_zero, Set.indicator_of_notMem hn]
      rw [muU, setIntegral_congr_fun (measurableSet_axisBox _ _) hpt]
      have hres := integral_lattice_shift P.latMat P.latMat_det_ne
        (boxL.indicator (fun _ => (1 : ℝ))) P.latIdxBox
        ((integrable_indicator_iff hboxL_meas).mpr h1)
        (fun u hu n hn => Set.indicator_of_notMem (fun hmem => hn (P.mem_latIdxBox_of_mem_cube u hu n hmem)) _)
      dsimp only [shiftPt]
      rw [hres, P.latMat_det_abs, inv_inv, integral_indicator hboxL_meas,
        setIntegral_const, smul_eq_mul, mul_one, Measure.real, volume_cubeL P.L_pos.le,
        ENNReal.toReal_ofReal (pow_nonneg P.L_pos.le d)]
    have hrc_ae : ∀ᵐ u ∂P.muU, (P.rCount u : ℝ) = (P.L : ℝ) ^ d - ((P.latPts u).card : ℝ) := by
      filter_upwards [ae_restrict_mem (measurableSet_axisBox _ _)] with u hu
      have hle := (P.rCount_bounds u hu).1
      unfold rCount; rw [Nat.cast_sub hle, Nat.cast_pow]
    have hint_card : Integrable (fun u => ((P.latPts u).card : ℝ)) P.muU := by
      refine Integrable.mono' (integrable_const ((P.L : ℝ) ^ d)) ?_ ?_
      · have hmeas : Measurable (fun u => ((P.latPts u).card : ℝ)) := by
          have heq : (fun u => ((P.latPts u).card : ℝ)) =
              fun u => ∑ n ∈ P.latIdxBox, if P.shiftPt u n ∈ boxL then (1 : ℝ) else 0 := by
            ext u; unfold latPts
            rw [Finset.card_image_of_injective _ (P.shiftPt_injective u), Finset.card_filter, Nat.cast_sum]
            refine Finset.sum_congr rfl fun n _ => by by_cases h : P.shiftPt u n ∈ boxL <;> simp [boxL, h]
          rw [heq]
          refine Finset.measurable_sum _ fun n _ => ?_
          exact measurable_const.ite (hboxL_meas.preimage (P.continuous_shiftPt n).measurable) measurable_const
        exact hmeas.aestronglyMeasurable
      · filter_upwards [ae_restrict_mem (measurableSet_axisBox _ _)] with u hu
        rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
        exact_mod_cast (P.rCount_bounds u hu).1
    rw [integral_congr_ae hrc_ae, integral_sub (integrable_const _) hint_card,
      integral_const, probReal_univ, one_smul, hlat1]
    ring
  -- Step 3: Split `∑ x ∈ flatPts ω, φ x` a.s. into lattice sum + added sum and integrate by Fubini
  have hsplit_ae : ∀ᵐ ω ∂P.muFlat,
      (∑ x ∈ P.flatPts ω, φ x) =
      (∑ x ∈ P.latPts ω.1, φ x) +
        ∑ k : Fin P.rMax, if k.1 < P.rCount ω.1 then φ (ω.2 k) else 0 := by
    filter_upwards [P.flatPts_ae_good] with ω ⟨_, _, hinj, hdisj, _⟩
    unfold flatPts
    rw [Finset.sum_union]
    · congr 1
      rw [Finset.sum_image (fun k₁ _ k₂ _ h => hinj h), Finset.sum_filter]
    · rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_image.mp hx2 with ⟨k, _, rfl⟩
      exact hdisj k hx1
  have hint_lat : Integrable (fun u : Fin d → ℝ => ∑ x ∈ P.latPts u, φ x) P.muU := by
    -- Each term `boxL.indicator φ (shiftPt u n)` is integrable on `[0, 1]^d`
    have heq : ∀ᵐ u ∂P.muU,
        (∑ x ∈ P.latPts u, φ x) = ∑ n ∈ P.latIdxBox, boxL.indicator φ (P.shiftPt u n) := by
      filter_upwards [ae_restrict_mem (measurableSet_axisBox _ _)] with u _
      unfold latPts
      rw [Finset.sum_image (fun n₁ _ n₂ _ h => P.shiftPt_injective u h), Finset.sum_filter]
      refine Finset.sum_congr rfl fun n _ => ?_
      by_cases hn : P.shiftPt u n ∈ boxL
      · rw [ite_eq_left_iff.mpr fun h => False.elim (h hn), Set.indicator_of_mem hn]
      · rw [ite_eq_right_iff.mpr fun h => False.elim (hn h), Set.indicator_of_notMem hn]
    refine Integrable.congr ?_ (heq.mono fun _ h => h.symm)
    refine integrable_finsetSum P.latIdxBox fun n _ => ?_
    have h1 : Integrable (fun y : Fin d → ℝ => boxL.indicator φ (P.latMat.mulVec y)) volume :=
      integrable_mulVec_of_integrable P.latMat P.latMat_det_ne
        ((integrable_indicator_iff hboxL_meas).mpr hφ)
    exact (h1.comp_add_left (fun j => (n j : ℝ))).integrableOn
  have hint_k : ∀ k : Fin P.rMax,
      Integrable (fun ω : P.Omega => if k.1 < P.rCount ω.1 then φ (ω.2 k) else 0) P.muFlat := by
    intro k
    have hφ_muBox : Integrable φ P.muBox := by
      rw [muBox]
      exact hφ.smul_measure (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (pow_pos P.L_pos d)).ne')
    have hmp : MeasurePreserving (Function.eval k) P.muAdd P.muBox :=
      MeasureTheory.measurePreserving_eval (fun _ : Fin P.rMax => P.muBox) k
    have hφ_add : Integrable (fun w : Fin P.rMax → Fin d → ℝ => φ (w k)) P.muAdd :=
      hmp.integrable_comp_of_integrable hφ_muBox
    have hmeas_ind : Measurable (fun u : Fin d → ℝ => if k.1 < P.rCount u then (1 : ℝ) else 0) := by
      have hmeas_rc : Measurable (fun u : Fin d → ℝ => P.rCount u) := by
        unfold rCount
        have hmeas_c : Measurable (fun u : Fin d → ℝ => (P.latPts u).card) := by
          have heq : (fun u : Fin d → ℝ => (P.latPts u).card) =
              fun u => ∑ n ∈ P.latIdxBox, if P.shiftPt u n ∈ boxL then 1 else 0 := by
            ext u; unfold latPts
            rw [Finset.card_image_of_injective _ (P.shiftPt_injective u), Finset.card_filter]
          rw [heq]
          refine Finset.measurable_sum _ fun n _ => ?_
          exact measurable_const.ite (hboxL_meas.preimage (P.continuous_shiftPt n).measurable) measurable_const
        exact measurable_const.sub hmeas_c
      exact measurable_const.ite (measurableSet_lt measurable_const hmeas_rc) measurable_const
    have hind_int : Integrable (fun u : Fin d → ℝ => if k.1 < P.rCount u then (1 : ℝ) else 0) P.muU :=
      (integrable_const (1 : ℝ)).mono' hmeas_ind.aestronglyMeasurable
        (Filter.Eventually.of_forall fun u => by split_ifs <;> norm_num)
    have hprod := hind_int.mul_prod hφ_add
    refine hprod.congr (Filter.Eventually.of_forall fun ω => ?_)
    by_cases hk : k.1 < P.rCount ω.1 <;> simp [hk]
  have hadd_exp :
      (∫ ω, (∑ k : Fin P.rMax, if k.1 < P.rCount ω.1 then φ (ω.2 k) else 0) ∂P.muFlat) =
      (1 - P.rho) * ∫ x in boxL, φ x := by
    rw [integral_finsetSum _ fun k _ => hint_k k]
    have heach : ∀ k : Fin P.rMax,
        (∫ ω, (if k.1 < P.rCount ω.1 then φ (ω.2 k) else 0) ∂P.muFlat) =
        (∫ u, (if k.1 < P.rCount u then (1 : ℝ) else 0) ∂P.muU) *
          (((P.L : ℝ) ^ d)⁻¹ * ∫ x in boxL, φ x) := by
      intro k
      have hprod_eq : (fun ω : P.Omega => if k.1 < P.rCount ω.1 then φ (ω.2 k) else 0) =
          fun ω => (if k.1 < P.rCount ω.1 then (1 : ℝ) else 0) * φ (ω.2 k) := by
        ext ω; by_cases hk : k.1 < P.rCount ω.1 <;> simp [hk]
      rw [hprod_eq, muFlat,
        integral_prod_mul (f := fun u : Fin d → ℝ => if k.1 < P.rCount u then (1 : ℝ) else 0)
          (g := fun w : Fin P.rMax → Fin d → ℝ => φ (w k))]
      congr 1
      have hmp : MeasurePreserving (Function.eval k) P.muAdd P.muBox :=
        MeasureTheory.measurePreserving_eval (fun _ : Fin P.rMax => P.muBox) k
      have hφ_muBox : Integrable φ P.muBox := by
        rw [muBox]
        exact hφ.smul_measure (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (pow_pos P.L_pos d)).ne')
      have hcomp_eq : (∫ w, φ (w k) ∂P.muAdd) = ∫ x, φ x ∂P.muBox := by
        rw [← hmp.map_eq, integral_map (measurable_pi_apply k).aemeasurable
          (hmp.map_eq ▸ hφ_muBox.aestronglyMeasurable)]
      rw [hcomp_eq]
      exact P.integral_muBox φ
    simp_rw [heach, ← Finset.sum_mul]
    have hsum_rc : (∑ k : Fin P.rMax, ∫ u, (if k.1 < P.rCount u then (1 : ℝ) else 0) ∂P.muU) =
        ∫ u, (P.rCount u : ℝ) ∂P.muU := by
      rw [← integral_finsetSum]
      · refine integral_congr_ae ?_
        filter_upwards [ae_restrict_mem (measurableSet_axisBox _ _)] with u hu
        have hrc := (P.rCount_bounds u hu).2.2.2
        have hcard : (Finset.univ.filter fun k : Fin P.rMax => k.1 < P.rCount u).card = P.rCount u := by
          have hbij : (Finset.univ.filter fun k : Fin P.rMax => k.1 < P.rCount u).card =
              (Finset.range (P.rCount u)).card := by
            refine Finset.card_bij (fun k _ => k.1) ?_ ?_ ?_
            · intro k hk; exact Finset.mem_range.mpr (Finset.mem_filter.mp hk).2
            · intro k₁ _ k₂ _ h; exact Fin.ext h
            · intro m hm
              have hlt : m < P.rCount u := Finset.mem_range.mp hm
              exact ⟨⟨m, lt_of_lt_of_le hlt hrc⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
          rw [hbij, Finset.card_range]
        rw [Finset.card_filter] at hcard
        have hcast : (∑ k : Fin P.rMax, ((if k.1 < P.rCount u then 1 else 0 : ℕ) : ℝ)) = (P.rCount u : ℝ) := by
          exact_mod_cast hcard
        rw [← hcast]
        refine Finset.sum_congr rfl fun k _ => by by_cases hk : k.1 < P.rCount u <;> simp [hk]
      · intro k _
        have hmeas_rc : Measurable (fun u : Fin d → ℝ => P.rCount u) := by
          unfold rCount
          have hmeas_c : Measurable (fun u : Fin d → ℝ => (P.latPts u).card) := by
            have heq : (fun u : Fin d → ℝ => (P.latPts u).card) =
                fun u => ∑ n ∈ P.latIdxBox, if P.shiftPt u n ∈ boxL then 1 else 0 := by
              ext u; unfold latPts
              rw [Finset.card_image_of_injective _ (P.shiftPt_injective u), Finset.card_filter]
            rw [heq]
            refine Finset.measurable_sum _ fun n _ => ?_
            exact measurable_const.ite (hboxL_meas.preimage (P.continuous_shiftPt n).measurable) measurable_const
          exact measurable_const.sub hmeas_c
        exact (integrable_const (1 : ℝ)).mono'
          (measurable_const.ite (measurableSet_lt measurable_const hmeas_rc) measurable_const).aestronglyMeasurable
          (Filter.Eventually.of_forall fun u => by split_ifs <;> norm_num)
    rw [hsum_rc, hr_exp, mul_assoc, mul_inv_cancel_left₀ (pow_ne_zero d P.L_pos.ne')]
  have hint_lat_flat : Integrable (fun ω : P.Omega => ∑ x ∈ P.latPts ω.1, φ x) P.muFlat :=
    hint_lat.comp_fst (ν := P.muAdd)
  rw [integral_congr_ae hsplit_ae, integral_add hint_lat_flat (integrable_finsetSum _ fun k _ => hint_k k)]
  have hfst : (∫ ω, (∑ x ∈ P.latPts ω.1, φ x) ∂P.muFlat) = ∫ u, (∑ x ∈ P.latPts u, φ x) ∂P.muU := by
    rw [muFlat, integral_prod _ hint_lat_flat]
    simp [integral_const, probReal_univ]
  rw [hfst, hlat_exp, hadd_exp]
  ring

end FlatCubeParams

end SphericalCrystallization
