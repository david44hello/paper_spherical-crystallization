-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SphericalCrystallization.Periodic.Definitions
import Mathlib.Algebra.Module.ZLattice.Covolume
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic

/-! # Counting the points of a shifted lattice in large disks -/

public section

namespace SphericalCrystallization

open scoped Topology ENNReal
open Filter

private lemma abs_coordinate_le_euc_norm (x : Euc 2) (i : Fin 2) :
    |x i| ≤ ‖x‖ := by
  have hsum : |x i| ^ 2 ≤ ∑ j : Fin 2, |x j| ^ 2 :=
    Finset.single_le_sum (fun j _ => sq_nonneg |x j|) (Finset.mem_univ i)
  have hs : |x i| ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simpa [Real.norm_eq_abs, sq_abs] using hsum
  nlinarith [abs_nonneg (x i), norm_nonneg x]

private lemma periodVector_coordinate
    (B : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℤ) (i : Fin 2) :
    (periodVector B v) i =
      B i 0 * (v 0 : ℝ) + B i 1 * (v 1 : ℝ) := by
  change (B.mulVec (fun k => (v k : ℝ))) i = _
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- The integer span of the columns, represented as a submodule of Euclidean space. -/
private noncomputable def periodVectorSubmodule
    (B : Matrix (Fin 2) (Fin 2) ℝ) : Submodule ℤ (Euc 2) where
  carrier := Set.range (periodVector B)
  zero_mem' := by
    refine ⟨0, ?_⟩
    ext i
    change (periodVector B 0) i = 0
    simp [periodVector_coordinate]
  add_mem' := by
    rintro x y ⟨v, rfl⟩ ⟨w, rfl⟩
    refine ⟨v + w, ?_⟩
    ext i
    change (periodVector B (v + w)) i =
      (periodVector B v) i + (periodVector B w) i
    simp only [periodVector_coordinate, Pi.add_apply, Int.cast_add]
    ring
  smul_mem' := by
    rintro n x ⟨v, rfl⟩
    refine ⟨n • v, ?_⟩
    ext i
    change (periodVector B (n • v)) i = n • (periodVector B v) i
    simp only [periodVector_coordinate, Pi.smul_apply]
    simp [zsmul_eq_mul, Int.cast_mul] <;> ring

/-- A nonsingular period matrix spans the ambient real vector space. -/
private lemma periodVectorSubmodule_span
    {LBasis : Matrix (Fin 2) (Fin 2) ℝ} (hdet : LBasis.det ≠ 0) :
    Submodule.span ℝ (periodVectorSubmodule LBasis : Set (Euc 2)) = ⊤ := by
  apply top_unique
  intro x _
  let c₀ : ℝ :=
    (LBasis 1 1 * x 0 - LBasis 0 1 * x 1) / LBasis.det
  let c₁ : ℝ :=
    (LBasis 0 0 * x 1 - LBasis 1 0 * x 0) / LBasis.det
  have hrep :
      c₀ • periodVector LBasis ![1, 0] +
        c₁ • periodVector LBasis ![0, 1] = x := by
    ext i
    fin_cases i
    · change
        c₀ * (periodVector LBasis ![1, 0]) 0 +
          c₁ * (periodVector LBasis ![0, 1]) 0 = x 0
      simp only [periodVector_coordinate]
      norm_num
      dsimp only [c₀, c₁]
      field_simp [hdet]
      simp only [Matrix.det_fin_two]
      ring
    · change
        c₀ * (periodVector LBasis ![1, 0]) 1 +
          c₁ * (periodVector LBasis ![0, 1]) 1 = x 1
      simp only [periodVector_coordinate]
      norm_num
      dsimp only [c₀, c₁]
      field_simp [hdet]
      simp only [Matrix.det_fin_two]
      ring
  have hmem (v : Fin 2 → ℤ) :
      periodVector LBasis v ∈
        Submodule.span ℝ (periodVectorSubmodule LBasis : Set (Euc 2)) :=
    Submodule.subset_span ⟨v, rfl⟩
  rw [← hrep]
  exact Submodule.add_mem _
    (Submodule.smul_mem _ c₀ (hmem ![1, 0]))
    (Submodule.smul_mem _ c₁ (hmem ![0, 1]))

private lemma periodVector_injective
    {LBasis : Matrix (Fin 2) (Fin 2) ℝ} (hdet : LBasis.det ≠ 0) :
    Function.Injective (periodVector LBasis) := by
  intro v w hvw
  have h₀ := congrArg (fun x : Euc 2 => x 0) hvw
  have h₁ := congrArg (fun x : Euc 2 => x 1) hvw
  simp only [periodVector_coordinate] at h₀ h₁
  have hz₀ : LBasis.det * ((v 0 : ℝ) - (w 0 : ℝ)) = 0 := by
    rw [Matrix.det_fin_two]
    linear_combination LBasis 1 1 * h₀ - LBasis 0 1 * h₁
  have hz₁ : LBasis.det * ((v 1 : ℝ) - (w 1 : ℝ)) = 0 := by
    rw [Matrix.det_fin_two]
    linear_combination LBasis 0 0 * h₁ - LBasis 1 0 * h₀
  have he₀ : (v 0 : ℝ) = (w 0 : ℝ) :=
    sub_eq_zero.mp ((mul_eq_zero.mp hz₀).resolve_left hdet)
  have he₁ : (v 1 : ℝ) = (w 1 : ℝ) :=
    sub_eq_zero.mp ((mul_eq_zero.mp hz₁).resolve_left hdet)
  funext i
  fin_cases i
  · exact_mod_cast he₀
  · exact_mod_cast he₁

private lemma abs_pair_bound (b c x y T : ℝ)
    (hx : |x| ≤ T) (hy : |y| ≤ T) :
    |b * x - c * y| ≤ (|b| + |c|) * T := by
  calc
    |b * x - c * y| ≤ |b * x| + |c * y| := abs_sub _ _
    _ = |b| * |x| + |c| * |y| := by rw [abs_mul, abs_mul]
    _ ≤ |b| * T + |c| * T :=
      add_le_add
        (mul_le_mul_of_nonneg_left hx (abs_nonneg b))
        (mul_le_mul_of_nonneg_left hy (abs_nonneg c))
    _ = (|b| + |c|) * T := by ring

/-- Only finitely many points of a shifted lattice lie in a disk. -/
theorem finite_shiftedLattice {LBasis : Matrix (Fin 2) (Fin 2) ℝ} (hdet : LBasis.det ≠ 0) (a : Euc 2) (R : ℝ) :
    {v : Fin 2 → ℤ | ‖a + periodVector LBasis v‖ ≤ R}.Finite := by
  classical
  let T : ℝ := R + ‖a‖
  let C₀ : ℝ :=
    (|LBasis 1 1| + |LBasis 0 1|) * T / |LBasis.det|
  let C₁ : ℝ :=
    (|LBasis 0 0| + |LBasis 1 0|) * T / |LBasis.det|
  have hdabs : 0 < |LBasis.det| := abs_pos.mpr hdet
  obtain ⟨N, hN⟩ := exists_nat_gt (max C₀ C₁)
  have hbox :
      (Set.Icc
        (fun _ : Fin 2 => -(N : ℤ))
        (fun _ : Fin 2 => (N : ℤ))).Finite := by
    have hI : (Set.Icc (-(N : ℤ)) (N : ℤ)).Finite :=
      Set.finite_Icc _ _
    refine ((hI.prod hI).image (fun p : ℤ × ℤ => ![p.1, p.2])).subset ?_
    intro v hv
    refine ⟨(v 0, v 1), ?_, ?_⟩
    · exact ⟨⟨hv.1 0, hv.2 0⟩, ⟨hv.1 1, hv.2 1⟩⟩
    · ext i
      fin_cases i <;> rfl
  refine hbox.subset ?_
  intro v hv
  change ‖a + periodVector LBasis v‖ ≤ R at hv
  have hp : ‖periodVector LBasis v‖ ≤ T := by
    calc
      ‖periodVector LBasis v‖ =
          ‖(a + periodVector LBasis v) - a‖ := by
            congr 1
            abel
      _ ≤ ‖a + periodVector LBasis v‖ + ‖a‖ := norm_sub_le _ _
      _ ≤ T := by
        dsimp only [T]
        exact add_le_add hv (le_refl ‖a‖)
  have hx₀ : |(periodVector LBasis v) 0| ≤ T :=
    (abs_coordinate_le_euc_norm (periodVector LBasis v) 0).trans hp
  have hx₁ : |(periodVector LBasis v) 1| ≤ T :=
    (abs_coordinate_le_euc_norm (periodVector LBasis v) 1).trans hp
  have hid₀ :
      LBasis.det * (v 0 : ℝ) =
        LBasis 1 1 * (periodVector LBasis v) 0 -
          LBasis 0 1 * (periodVector LBasis v) 1 := by
    simp only [periodVector_coordinate, Matrix.det_fin_two]
    ring
  have hid₁ :
      LBasis.det * (v 1 : ℝ) =
        LBasis 0 0 * (periodVector LBasis v) 1 -
          LBasis 1 0 * (periodVector LBasis v) 0 := by
    simp only [periodVector_coordinate, Matrix.det_fin_two]
    ring
  have h₀ : |(v 0 : ℝ)| ≤ C₀ := by
    change |(v 0 : ℝ)| ≤
      (|LBasis 1 1| + |LBasis 0 1|) * T / |LBasis.det|
    apply (le_div_iff₀ hdabs).2
    calc
      |(v 0 : ℝ)| * |LBasis.det| =
          |LBasis.det * (v 0 : ℝ)| := by
            rw [abs_mul]
            ring
      _ = |LBasis 1 1 * (periodVector LBasis v) 0 -
          LBasis 0 1 * (periodVector LBasis v) 1| :=
        congrArg abs hid₀
      _ ≤ (|LBasis 1 1| + |LBasis 0 1|) * T :=
        abs_pair_bound _ _ _ _ _ hx₀ hx₁
  have h₁ : |(v 1 : ℝ)| ≤ C₁ := by
    change |(v 1 : ℝ)| ≤
      (|LBasis 0 0| + |LBasis 1 0|) * T / |LBasis.det|
    apply (le_div_iff₀ hdabs).2
    calc
      |(v 1 : ℝ)| * |LBasis.det| =
          |LBasis.det * (v 1 : ℝ)| := by
            rw [abs_mul]
            ring
      _ = |LBasis 0 0 * (periodVector LBasis v) 1 -
          LBasis 1 0 * (periodVector LBasis v) 0| :=
        congrArg abs hid₁
      _ ≤ (|LBasis 0 0| + |LBasis 1 0|) * T :=
        abs_pair_bound _ _ _ _ _ hx₁ hx₀
  have hcoord : ∀ i : Fin 2, |(v i : ℝ)| ≤ (N : ℝ) := by
    intro i
    fin_cases i
    · exact h₀.trans ((le_max_left C₀ C₁).trans hN.le)
    · exact h₁.trans ((le_max_right C₀ C₁).trans hN.le)
  change
    (∀ i : Fin 2, -(N : ℤ) ≤ v i) ∧
      (∀ i : Fin 2, v i ≤ (N : ℤ))
  constructor
  · intro i
    have hi : -(N : ℝ) ≤ (v i : ℝ) := (abs_le.mp (hcoord i)).1
    exact_mod_cast hi
  · intro i
    have hi : (v i : ℝ) ≤ (N : ℝ) := (abs_le.mp (hcoord i)).2
    exact_mod_cast hi

/-- Finiteness in bounded disks isolates zero in the period-vector submodule. -/
private lemma periodVectorSubmodule_discrete
    {LBasis : Matrix (Fin 2) (Fin 2) ℝ} (hdet : LBasis.det ≠ 0) :
    DiscreteTopology (periodVectorSubmodule LBasis) := by
  classical
  let S : Set (Euc 2) :=
    periodVector LBasis ''
      {v : Fin 2 → ℤ | ‖periodVector LBasis v‖ ≤ 1}
  have hS : S.Finite := by
    apply Set.Finite.image
    simpa only [zero_add] using
      finite_shiftedLattice hdet (0 : Euc 2) 1
  have hclosed : IsClosed (S \ {(0 : Euc 2)}) :=
    (hS.diff : (S \ {(0 : Euc 2)}).Finite).isClosed
  refine discreteTopology_iff_isOpen_singleton_zero.mpr
    ⟨Metric.ball (0 : Euc 2) 1 \ (S \ {(0 : Euc 2)}),
      Metric.isOpen_ball.sdiff hclosed, ?_⟩
  ext x
  change
    (((x : Euc 2) ∈ Metric.ball (0 : Euc 2) 1) ∧
      (x : Euc 2) ∉ S \ {(0 : Euc 2)}) ↔ x = 0
  constructor
  · rintro ⟨hxball, hxnot⟩
    have hxnorm : ‖(x : Euc 2)‖ < 1 := by
      simpa only [Metric.mem_ball, dist_zero_right] using hxball
    have hxS : (x : Euc 2) ∈ S := by
      obtain ⟨v, hv⟩ := x.property
      refine ⟨v, ?_, hv⟩
      change ‖periodVector LBasis v‖ ≤ 1
      rw [hv]
      exact hxnorm.le
    have hxzero : (x : Euc 2) = 0 := by
      by_contra hne
      apply hxnot
      refine ⟨hxS, ?_⟩
      simpa only [Set.mem_singleton_iff] using hne
    exact Subtype.ext hxzero
  · intro hx
    subst x
    change
      ((0 : Euc 2) ∈ Metric.ball (0 : Euc 2) 1) ∧
        (0 : Euc 2) ∉ S \ {(0 : Euc 2)}
    constructor
    · simpa only [Metric.mem_ball, dist_self] using
        (zero_lt_one : (0 : ℝ) < 1)
    · intro h
      exact h.2 (by simp)

/-- Translating the radius by a constant does not change a quadratic asymptotic. -/
private lemma tendsto_div_sq_translate
    (f : ℝ → ℝ) (l s : ℝ)
    (h : Tendsto (fun R : ℝ => f R / (Real.pi * R ^ 2)) atTop (𝓝 l)) :
    Tendsto (fun R : ℝ => f (R + s) / (Real.pi * R ^ 2)) atTop (𝓝 l) := by
  have harg : Tendsto (fun R : ℝ => R + s) atTop atTop := by
    refine tendsto_atTop.2 ?_
    intro b
    filter_upwards [eventually_ge_atTop (b - s)] with R hR
    linarith
  have hsmall : Tendsto (fun R : ℝ => s / R) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hquot : Tendsto (fun R : ℝ => (R + s) / R) atTop (𝓝 1) := by
    have hadd : Tendsto (fun R : ℝ => 1 + s / R) atTop (𝓝 1) := by
      simpa only [add_zero] using
        ((tendsto_const_nhds :
          Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (𝓝 1)).add hsmall)
    apply hadd.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    field_simp [ne_of_gt hR] <;> ring
  have hratio :
      Tendsto (fun R : ℝ => (R + s) ^ 2 / R ^ 2) atTop (𝓝 1) := by
    simpa only [div_pow, one_pow] using hquot.pow 2
  have hprod :
      Tendsto
        (fun R : ℝ =>
          (f (R + s) / (Real.pi * (R + s) ^ 2)) *
            ((R + s) ^ 2 / R ^ 2))
        atTop (𝓝 l) := by
    simpa only [Function.comp_apply, mul_one] using (h.comp harg).mul hratio
  apply hprod.congr'
  filter_upwards [eventually_gt_atTop (max 0 (-s))] with R hR
  have hR0 : R ≠ 0 :=
    ne_of_gt (lt_of_le_of_lt (le_max_left 0 (-s)) hR)
  have hRs_pos : 0 < R + s := by
    have hsR : -s < R :=
      lt_of_le_of_lt (le_max_right 0 (-s)) hR
    linarith
  field_simp [Real.pi_ne_zero, hR0, ne_of_gt hRs_pos] <;> ring

/-- Integer indices and their lattice vectors have the same cardinality. -/
private lemma ncard_periodVector_sq
    {LBasis : Matrix (Fin 2) (Fin 2) ℝ} (hdet : LBasis.det ≠ 0) (c : ℝ) :
    {v : Fin 2 → ℤ | ‖periodVector LBasis v‖ ^ 2 ≤ c}.ncard =
      Nat.card
        (({x : Euc 2 | ‖x‖ ^ 2 ≤ c} ∩
          Set.range (periodVector LBasis)) : Set (Euc 2)) := by
  classical
  change
    Nat.card {v : Fin 2 → ℤ // ‖periodVector LBasis v‖ ^ 2 ≤ c} = _
  apply Nat.card_congr
  refine Equiv.ofBijective
    (fun v : {v : Fin 2 → ℤ // ‖periodVector LBasis v‖ ^ 2 ≤ c} =>
      (⟨periodVector LBasis v.1, v.2, ⟨v.1, rfl⟩⟩ :
        {x : Euc 2 // ‖x‖ ^ 2 ≤ c ∧
          x ∈ Set.range (periodVector LBasis)})) ?_
  constructor
  · intro v w hvw
    apply Subtype.ext
    exact periodVector_injective hdet (congrArg Subtype.val hvw)
  · rintro ⟨x, hx, v, hv⟩
    refine ⟨⟨v, ?_⟩, ?_⟩
    · change ‖periodVector LBasis v‖ ^ 2 ≤ c
      rw [hv]
      exact hx
    · apply Subtype.ext
      exact hv

open Metric MeasureTheory ZLattice in
/-- Squared-norm counting for a planar integer lattice, expressed using its covolume. -/
private lemma tendsto_card_sq_zlattice
    (L : Submodule ℤ (Euc 2)) [DiscreteTopology L] [IsZLattice ℝ L]
    (hfrontier :
      volume (frontier (Metric.closedBall (0 : Euc 2) 1)) = 0) :
    Tendsto
      (fun c : ℝ =>
        (Nat.card
          (({x : Euc 2 | ‖x‖ ^ 2 ≤ c} ∩
            (L : Set (Euc 2))) : Set (Euc 2)) : ℝ) / c)
      atTop
      (𝓝 (volume.real (Metric.closedBall (0 : Euc 2) 1) /
        ZLattice.covolume L)) := by
  have hdim : Module.finrank ℝ (Euc 2) = 2 := by
    simp [Euc]
  have hunit :
      {x ∈ (Set.univ : Set (Euc 2)) | ‖x‖ ^ 2 ≤ 1} =
        Metric.closedBall (0 : Euc 2) 1 := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_univ, true_and,
      Metric.mem_closedBall, dist_zero_right]
    simpa only [one_pow] using
      (sq_le_sq₀ (norm_nonneg x) (show (0 : ℝ) ≤ 1 by norm_num))
  have hhomogeneous :
      ∀ (x : Euc 2) ⦃r : ℝ⦄, 0 ≤ r →
        ‖r • x‖ ^ 2 = r ^ Module.finrank ℝ (Euc 2) * ‖x‖ ^ 2 := by
    intro x r hr
    rw [hdim, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr, mul_pow]
  have hcount :=
    ZLattice.covolume.tendsto_card_le_div' L
      (X := Set.univ) (F := fun x : Euc 2 => ‖x‖ ^ 2)
      (by
        intro x r _ _
        exact Set.mem_univ _)
      hhomogeneous
      (by
        rw [hunit]
        exact (isCompact_closedBall (0 : Euc 2) 1).isBounded)
      (by
        rw [hunit]
        exact measurableSet_closedBall)
      (by
        simpa only [hunit] using hfrontier)
  rw [hunit] at hcount
  simpa only [Set.mem_univ, true_and] using hcount

/-- The period vectors as a linear map from the integer vectors. -/
private noncomputable def periodVectorMap (B : Matrix (Fin 2) (Fin 2) ℝ) :
    (Fin 2 → ℤ) →ₗ[ℤ] periodVectorSubmodule B where
  toFun v := ⟨periodVector B v, ⟨v, rfl⟩⟩
  map_add' v w := by
    apply Subtype.ext
    ext i
    change (periodVector B (v + w)) i = (periodVector B v) i + (periodVector B w) i
    simp only [periodVector_coordinate, Pi.add_apply, Int.cast_add]
    ring
  map_smul' n v := by
    apply Subtype.ext
    ext i
    change (periodVector B (n • v)) i = n • (periodVector B v) i
    simp only [periodVector_coordinate, Pi.smul_apply]
    simp [zsmul_eq_mul, Int.cast_mul]
    ring

open MeasureTheory in
/-- The covolume of the period lattice is the absolute value of the determinant. -/
private lemma covolume_periodVectorSubmodule {LBasis : Matrix (Fin 2) (Fin 2) ℝ} (hdet : LBasis.det ≠ 0)
    [DiscreteTopology (periodVectorSubmodule LBasis)] [IsZLattice ℝ (periodVectorSubmodule LBasis)] :
    ZLattice.covolume (periodVectorSubmodule LBasis) = |LBasis.det| := by
  have hbij : Function.Bijective (periodVectorMap LBasis) := by
    refine ⟨fun v w h => periodVector_injective hdet (congrArg Subtype.val h), ?_⟩
    rintro ⟨x, v, rfl⟩
    exact ⟨v, rfl⟩
  let b : Module.Basis (Fin 2) ℤ (periodVectorSubmodule LBasis) :=
    Module.Basis.ofEquivFun (LinearEquiv.ofBijective (periodVectorMap LBasis) hbij).symm
  have hb : ∀ j, ((b j : periodVectorSubmodule LBasis) : Euc 2) = periodVector LBasis (Pi.single j 1) := by
    intro j
    simp only [b, Module.Basis.coe_ofEquivFun, LinearEquiv.symm_symm, LinearEquiv.ofBijective_apply]
    rfl
  let b₀ := EuclideanSpace.basisFun (Fin 2) ℝ
  have hvol : volume.real (ZSpan.fundamentalDomain b₀.toBasis) = 1 := by
    rw [measureReal_congr (ZSpan.fundamentalDomain_ae_parallelepiped b₀.toBasis volume), measureReal_def,
      OrthonormalBasis.coe_toBasis, OrthonormalBasis.volume_parallelepiped, ENNReal.toReal_one]
  rw [ZLattice.covolume_eq_det_mul_measureReal _ _ b b₀.toBasis, hvol, mul_one, Module.Basis.det_apply]
  congr 1
  have hM : b₀.toBasis.toMatrix ((↑) ∘ b) = LBasis := by
    ext i j
    rw [Module.Basis.toMatrix_apply, Function.comp_apply, hb]
    change (periodVector LBasis (Pi.single j 1)) i = LBasis i j
    rw [periodVector_coordinate]
    fin_cases j <;> simp
  rw [hM]

open MeasureTheory in
/-- Geometric data needed to apply lattice counting to the period-vector range. -/
private lemma periodVectorSubmodule_geometric_data
    {LBasis : Matrix (Fin 2) (Fin 2) ℝ} (hdet : LBasis.det ≠ 0) :
    ∃ hdiscrete : DiscreteTopology (periodVectorSubmodule LBasis),
      letI := hdiscrete
      ∃ hfull : IsZLattice ℝ (periodVectorSubmodule LBasis),
        letI := hfull
        volume (frontier (Metric.closedBall (0 : Euc 2) 1)) = 0 ∧
          volume.real (Metric.closedBall (0 : Euc 2) 1) /
              ZLattice.covolume (periodVectorSubmodule LBasis) =
            Real.pi / |LBasis.det| := by
  letI : DiscreteTopology (periodVectorSubmodule LBasis) :=
    periodVectorSubmodule_discrete hdet
  refine ⟨inferInstance, ?_⟩
  letI : IsZLattice ℝ (periodVectorSubmodule LBasis) :=
    ⟨periodVectorSubmodule_span hdet⟩
  refine ⟨inferInstance, ?_, ?_⟩
  · rw [frontier_closedBall _ one_ne_zero]
    exact Measure.addHaar_sphere volume _ _
  · rw [covolume_periodVectorSubmodule hdet, measureReal_def, EuclideanSpace.volume_closedBall_fin_two]
    simp [ENNReal.toReal_ofReal Real.pi_pos.le]

/-- The lattice counting limit with squared radius as its parameter. -/
private lemma tendsto_card_sq_periodVector_range
    {LBasis : Matrix (Fin 2) (Fin 2) ℝ} (hdet : LBasis.det ≠ 0) :
    Tendsto
      (fun c : ℝ =>
        (Nat.card
          (({x : Euc 2 | ‖x‖ ^ 2 ≤ c} ∩
            Set.range (periodVector LBasis)) : Set (Euc 2)) : ℝ) / c)
      atTop (𝓝 (Real.pi / |LBasis.det|)) := by
  obtain ⟨hdiscrete, hdata⟩ := periodVectorSubmodule_geometric_data hdet
  letI : DiscreteTopology (periodVectorSubmodule LBasis) := hdiscrete
  obtain ⟨hfull, hfrontier, hconstant⟩ := hdata
  letI : IsZLattice ℝ (periodVectorSubmodule LBasis) := hfull
  have hcount :=
    tendsto_card_sq_zlattice (periodVectorSubmodule LBasis) hfrontier
  rw [hconstant] at hcount
  exact hcount

/-- Counting in disks centered at the lattice origin. -/
private lemma tendsto_card_unshiftedLattice
    {LBasis : Matrix (Fin 2) (Fin 2) ℝ} (hdet : LBasis.det ≠ 0) :
    Tendsto
      (fun R : ℝ =>
        ({v : Fin 2 → ℤ | ‖periodVector LBasis v‖ ≤ R}.ncard : ℝ) /
          (Real.pi * R ^ 2))
      atTop (𝓝 (1 / |LBasis.det|)) := by
  have hsq : Tendsto (fun R : ℝ => R ^ 2) atTop atTop := by
    refine tendsto_atTop.2 ?_
    intro b
    filter_upwards [eventually_ge_atTop (max b 1)] with R hR
    have hbR : b ≤ R := (le_max_left b 1).trans hR
    have hR1 : 1 ≤ R := (le_max_right b 1).trans hR
    nlinarith [sq_nonneg (R - 1)]
  have hcount :
      Tendsto
        (fun c : ℝ =>
          ({v : Fin 2 → ℤ | ‖periodVector LBasis v‖ ^ 2 ≤ c}.ncard : ℝ) / c)
        atTop (𝓝 (Real.pi / |LBasis.det|)) := by
    simpa only [ncard_periodVector_sq hdet] using
      tendsto_card_sq_periodVector_range hdet
  have hnormalized :
      Tendsto
        (fun R : ℝ =>
          (({v : Fin 2 → ℤ |
              ‖periodVector LBasis v‖ ^ 2 ≤ R ^ 2}.ncard : ℝ) /
            R ^ 2) / Real.pi)
        atTop (𝓝 ((Real.pi / |LBasis.det|) / Real.pi)) := by
    simpa only [Function.comp_apply] using
      (hcount.comp hsq).div_const Real.pi
  have hlim :
      (Real.pi / |LBasis.det|) / Real.pi = 1 / |LBasis.det| := by
    field_simp [Real.pi_ne_zero, abs_ne_zero.mpr hdet] <;> ring
  rw [hlim] at hnormalized
  apply hnormalized.congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
  have hsets :
      {v : Fin 2 → ℤ | ‖periodVector LBasis v‖ ^ 2 ≤ R ^ 2} =
        {v : Fin 2 → ℤ | ‖periodVector LBasis v‖ ≤ R} := by
    ext v
    change ‖periodVector LBasis v‖ ^ 2 ≤ R ^ 2 ↔
      ‖periodVector LBasis v‖ ≤ R
    exact sq_le_sq₀ (norm_nonneg _) hR
  rw [hsets]
  simp only [div_div, mul_comm (R ^ 2) Real.pi]

/-- The number of points of a shifted lattice in the disk of radius `R` is `π R² / |det| + o(R²)`. -/
theorem tendsto_card_shiftedLattice {LBasis : Matrix (Fin 2) (Fin 2) ℝ} (hdet : LBasis.det ≠ 0) (a : Euc 2) :
    Tendsto (fun R : ℝ => ({v : Fin 2 → ℤ | ‖a + periodVector LBasis v‖ ≤ R}.ncard : ℝ) / (Real.pi * R ^ 2)) atTop
      (𝓝 (1 / |LBasis.det|)) := by
  have hzero := tendsto_card_unshiftedLattice hdet
  have hlower :
      Tendsto
        (fun R : ℝ =>
          ({v : Fin 2 → ℤ | ‖periodVector LBasis v‖ ≤ R - ‖a‖}.ncard : ℝ) /
            (Real.pi * R ^ 2))
        atTop (𝓝 (1 / |LBasis.det|)) := by
    simpa only [sub_eq_add_neg] using
      tendsto_div_sq_translate
        (fun R : ℝ =>
          ({v : Fin 2 → ℤ | ‖periodVector LBasis v‖ ≤ R}.ncard : ℝ))
        (1 / |LBasis.det|) (-‖a‖) hzero
  have hupper :
      Tendsto
        (fun R : ℝ =>
          ({v : Fin 2 → ℤ | ‖periodVector LBasis v‖ ≤ R + ‖a‖}.ncard : ℝ) /
            (Real.pi * R ^ 2))
        atTop (𝓝 (1 / |LBasis.det|)) :=
    tendsto_div_sq_translate
      (fun R : ℝ =>
        ({v : Fin 2 → ℤ | ‖periodVector LBasis v‖ ≤ R}.ncard : ℝ))
      (1 / |LBasis.det|) ‖a‖ hzero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower hupper ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    apply div_le_div_of_nonneg_right _ (by positivity)
    have hsub :
        {v : Fin 2 → ℤ | ‖periodVector LBasis v‖ ≤ R - ‖a‖} ⊆
          {v : Fin 2 → ℤ | ‖a + periodVector LBasis v‖ ≤ R} := by
      intro v hv
      change ‖periodVector LBasis v‖ ≤ R - ‖a‖ at hv
      change ‖a + periodVector LBasis v‖ ≤ R
      calc
        ‖a + periodVector LBasis v‖ ≤ ‖a‖ + ‖periodVector LBasis v‖ :=
          norm_add_le _ _
        _ ≤ R := by linarith
    have hcard :
        {v : Fin 2 → ℤ | ‖periodVector LBasis v‖ ≤ R - ‖a‖}.ncard ≤
          {v : Fin 2 → ℤ | ‖a + periodVector LBasis v‖ ≤ R}.ncard :=
      Set.ncard_le_ncard hsub (finite_shiftedLattice hdet a R)
    exact_mod_cast hcard
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    apply div_le_div_of_nonneg_right _ (by positivity)
    have hsub :
        {v : Fin 2 → ℤ | ‖a + periodVector LBasis v‖ ≤ R} ⊆
          {v : Fin 2 → ℤ | ‖periodVector LBasis v‖ ≤ R + ‖a‖} := by
      intro v hv
      change ‖a + periodVector LBasis v‖ ≤ R at hv
      change ‖periodVector LBasis v‖ ≤ R + ‖a‖
      calc
        ‖periodVector LBasis v‖ =
            ‖(a + periodVector LBasis v) - a‖ := by
              congr 1
              abel
        _ ≤ ‖a + periodVector LBasis v‖ + ‖a‖ := norm_sub_le _ _
        _ ≤ R + ‖a‖ := add_le_add hv (le_refl ‖a‖)
    have hfinite :
        {v : Fin 2 → ℤ | ‖periodVector LBasis v‖ ≤ R + ‖a‖}.Finite := by
      simpa only [zero_add] using
        finite_shiftedLattice hdet (0 : Euc 2) (R + ‖a‖)
    have hcard :
        {v : Fin 2 → ℤ | ‖a + periodVector LBasis v‖ ≤ R}.ncard ≤
          {v : Fin 2 → ℤ | ‖periodVector LBasis v‖ ≤ R + ‖a‖}.ncard :=
      Set.ncard_le_ncard hsub hfinite
    exact_mod_cast hcard

end SphericalCrystallization
