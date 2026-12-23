-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SphericalCrystallization.Periodic.Definitions
import SphericalCrystallization.Periodic.Counting
import SphericalCrystallization.Periodic.Gaussian
import Mathlib.Tactic

/-! # The energy of a periodic set as a limit of averages over disks -/

public section

namespace SphericalCrystallization

open scoped BigOperators Topology ENNReal Classical
open Filter

variable {m : ℕ} {LBasis : Matrix (Fin 2) (Fin 2) ℝ} {F : Fin m → Euc 2}

private lemma periodVector_sub (v w : Fin 2 → ℤ) :
    periodVector LBasis (v - w) =
      periodVector LBasis v - periodVector LBasis w := by
  ext k
  change
    (LBasis.mulVec (fun l => ((v - w) l : ℝ))) k =
      (LBasis.mulVec (fun l => (v l : ℝ))) k -
        (LBasis.mulVec (fun l => (w l : ℝ))) k
  simp only [Matrix.mulVec, dotProduct, Pi.sub_apply, Int.cast_sub,
    mul_sub, Finset.sum_sub_distrib]

private lemma periodVector_injective (hB : LBasis.det ≠ 0) :
    Function.Injective (periodVector LBasis) := by
  intro v w h
  have hmul :
      LBasis.mulVec (fun k => (v k : ℝ)) =
        LBasis.mulVec (fun k => (w k : ℝ)) :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.injective h
  have h0 := congrFun hmul (0 : Fin 2)
  have h1 := congrFun hmul (1 : Fin 2)
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
  have hd :
      LBasis 0 0 * LBasis 1 1 - LBasis 0 1 * LBasis 1 0 ≠ 0 := by
    simpa only [Matrix.det_fin_two] using hB
  have hz0 :
      (LBasis 0 0 * LBasis 1 1 - LBasis 0 1 * LBasis 1 0) *
        ((v 0 : ℝ) - (w 0 : ℝ)) = 0 := by
    linear_combination (LBasis 1 1) * h0 - (LBasis 0 1) * h1
  have hz1 :
      (LBasis 0 0 * LBasis 1 1 - LBasis 0 1 * LBasis 1 0) *
        ((v 1 : ℝ) - (w 1 : ℝ)) = 0 := by
    linear_combination (LBasis 0 0) * h1 - (LBasis 1 0) * h0
  have hv0 : (v 0 : ℝ) = (w 0 : ℝ) :=
    sub_eq_zero.mp ((mul_eq_zero.mp hz0).resolve_left hd)
  have hv1 : (v 1 : ℝ) = (w 1 : ℝ) :=
    sub_eq_zero.mp ((mul_eq_zero.mp hz1).resolve_left hd)
  funext k
  fin_cases k
  · exact_mod_cast hv0
  · exact_mod_cast hv1

private lemma periodicParam_injective (hB : LBasis.det ≠ 0)
    (hF : ∀ i j : Fin m, ∀ v : Fin 2 → ℤ,
      F i - F j = periodVector LBasis v → i = j) :
    Function.Injective
      (fun p : (Σ _ : Fin m, Fin 2 → ℤ) =>
        F p.1 + periodVector LBasis p.2) := by
  rintro ⟨i, v⟩ ⟨j, w⟩ hpq
  change F i + periodVector LBasis v =
    F j + periodVector LBasis w at hpq
  have hdiff : F i - F j = periodVector LBasis (w - v) := by
    rw [periodVector_sub]
    calc
      F i - F j =
          (F i + periodVector LBasis v) -
            (F j + periodVector LBasis v) := by abel
      _ = (F j + periodVector LBasis w) -
            (F j + periodVector LBasis v) := by rw [hpq]
      _ = periodVector LBasis w - periodVector LBasis v := by abel
  have hij : i = j := hF i j (w - v) hdiff
  subst j
  have hvw : v = w :=
    periodVector_injective hB (add_left_cancel hpq)
  subst w
  rfl

/-- The finite set of lattice coordinates whose corresponding points lie in the disk. -/
private noncomputable def periodicDiskIndices
    (hB : LBasis.det ≠ 0) (F : Fin m → Euc 2) (R : ℝ) :
    Finset (Σ _ : Fin m, Fin 2 → ℤ) :=
  Finset.univ.sigma fun i =>
    (finite_shiftedLattice hB (F i) R).toFinset

private lemma mem_periodicDiskIndices (hB : LBasis.det ≠ 0)
    (R : ℝ) (i : Fin m) (v : Fin 2 → ℤ) :
    (⟨i, v⟩ : Σ _ : Fin m, Fin 2 → ℤ) ∈ periodicDiskIndices hB F R ↔
      ‖F i + periodVector LBasis v‖ ≤ R := by
  simp [periodicDiskIndices]

private lemma periodicDiskIndices_image (hB : LBasis.det ≠ 0) (R : ℝ) :
    (↑((periodicDiskIndices hB F R).image
      (fun p => F p.1 + periodVector LBasis p.2)) : Set (Euc 2)) =
      periodicSet LBasis F ∩ Metric.closedBall (0 : Euc 2) R := by
  ext x
  constructor
  · intro hx
    rcases Finset.mem_image.mp hx with ⟨⟨i, v⟩, hp, rfl⟩
    refine ⟨⟨i, v, rfl⟩, ?_⟩
    have hn := (mem_periodicDiskIndices (F := F) hB R i v).mp hp
    simpa only [Metric.mem_closedBall, dist_zero_right] using hn
  · rintro ⟨⟨i, v, rfl⟩, hx⟩
    refine Finset.mem_image.mpr ⟨⟨i, v⟩, ?_, rfl⟩
    apply (mem_periodicDiskIndices (F := F) hB R i v).mpr
    simpa only [Metric.mem_closedBall, dist_zero_right] using hx

private lemma diskPoints_periodicSet_eq_image (hB : LBasis.det ≠ 0) (R : ℝ) :
    diskPoints (periodicSet LBasis F) R =
      (periodicDiskIndices hB F R).image
        (fun p => F p.1 + periodVector LBasis p.2) := by
  have himage := periodicDiskIndices_image (F := F) hB R
  have hfinite :
      (periodicSet LBasis F ∩ Metric.closedBall (0 : Euc 2) R).Finite := by
    rw [← himage]
    exact Finset.finite_toSet _
  rw [diskPoints, dif_pos hfinite]
  apply Finset.coe_injective
  simpa using himage.symm

private lemma card_diskPoints_periodicSet (hB : LBasis.det ≠ 0)
    (hF : ∀ i j : Fin m, ∀ v : Fin 2 → ℤ,
      F i - F j = periodVector LBasis v → i = j) (R : ℝ) :
    (diskPoints (periodicSet LBasis F) R).card =
      ∑ i : Fin m,
        {v : Fin 2 → ℤ | ‖F i + periodVector LBasis v‖ ≤ R}.ncard := by
  rw [diskPoints_periodicSet_eq_image hB R,
    Finset.card_image_of_injective _ (periodicParam_injective hB hF)]
  unfold periodicDiskIndices
  rw [Finset.card_sigma]
  apply Finset.sum_congr rfl
  intro i hi
  simpa using
    (Set.ncard_coe_finset
      (finite_shiftedLattice hB (F i) R).toFinset).symm

/-- A periodic set with `m` points in a cell of area `m` has density one. -/
theorem densityOne_periodicSet (hm : 0 < m) (hdet : |LBasis.det| = (m : ℝ))
    (hF : ∀ i j : Fin m, ∀ v : Fin 2 → ℤ, F i - F j = periodVector LBasis v → i = j) :
    DensityOne (periodicSet LBasis F) := by
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hB : LBasis.det ≠ 0 := by
    intro hz
    have hmzero : (m : ℝ) = 0 := by
      simpa [hz] using hdet.symm
    exact hmR.ne' hmzero
  have hsum :
      Tendsto
        (fun R : ℝ =>
          ∑ i : Fin m,
            ({v : Fin 2 → ℤ |
                ‖F i + periodVector LBasis v‖ ≤ R}.ncard : ℝ) /
              (Real.pi * R ^ 2))
        atTop
        (𝓝 (∑ i : Fin m, (1 / |LBasis.det|))) := by
    exact tendsto_finset_sum Finset.univ
      (fun i _ => tendsto_card_shiftedLattice hB (F i))
  have hlimit : (∑ i : Fin m, (1 / |LBasis.det|)) = (1 : ℝ) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, hdet]
    field_simp [hmR.ne']
  rw [hlimit] at hsum
  unfold DensityOne
  convert hsum using 1
  ext R
  rw [card_diskPoints_periodicSet hB hF R, Nat.cast_sum, Finset.sum_div]

private lemma periodic_det_ne_zero (hm : 0 < m)
    (hdet : |LBasis.det| = (m : ℝ)) :
    LBasis.det ≠ 0 := by
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  intro hz
  have hmzero : (m : ℝ) = 0 := by
    simpa [hz] using hdet.symm
  exact hmR.ne' hmzero

/-- The full Gaussian row belonging to a base point, including its diagonal term. -/
private noncomputable def periodicGaussianRow
    (LBasis : Matrix (Fin 2) (Fin 2) ℝ) (F : Fin m → Euc 2)
    (t : ℝ) (i : Fin m) : ℝ :=
  ∑ j : Fin m, ∑' w : Fin 2 → ℤ,
    Real.exp (-Real.pi * t *
      ‖F i - F j - periodVector LBasis w‖ ^ 2)

private lemma sum_diskPoints_periodicSet (hB : LBasis.det ≠ 0)
    (hF : ∀ i j : Fin m, ∀ v : Fin 2 → ℤ,
      F i - F j = periodVector LBasis v → i = j)
    (R : ℝ) (g : Euc 2 → ℝ) :
    (∑ x ∈ diskPoints (periodicSet LBasis F) R, g x) =
      ∑ i : Fin m,
        ∑ v ∈ (finite_shiftedLattice hB (F i) R).toFinset,
          g (F i + periodVector LBasis v) := by
  rw [diskPoints_periodicSet_eq_image hB R,
    Finset.sum_image
      (fun p _ q _ hpq => periodicParam_injective hB hF hpq)]
  unfold periodicDiskIndices
  rw [Finset.sum_sigma]

private lemma gaussian_disk_row_le (hB : LBasis.det ≠ 0)
    (hF : ∀ i j : Fin m, ∀ v : Fin 2 → ℤ,
      F i - F j = periodVector LBasis v → i = j)
    {t : ℝ} (ht : 0 < t) (R : ℝ) (i : Fin m) (v : Fin 2 → ℤ) :
    (∑ y ∈ diskPoints (periodicSet LBasis F) R,
      gaussPotential t (‖F i + periodVector LBasis v - y‖ ^ 2)) ≤
      periodicGaussianRow LBasis F t i := by
  rw [sum_diskPoints_periodicSet hB hF R]
  unfold periodicGaussianRow
  refine Finset.sum_le_sum fun j _ => ?_
  let s : Finset (Fin 2 → ℤ) :=
    (finite_shiftedLattice hB (F j) R).toFinset
  let g : (Fin 2 → ℤ) → ℝ := fun w =>
    Real.exp (-Real.pi * t *
      ‖F i - F j - periodVector LBasis w‖ ^ 2)
  have hs : Summable g :=
    summable_gaussian_shiftedLattice hB (F i - F j) ht
  have hinj : Function.Injective (fun u : Fin 2 → ℤ => u - v) := by
    intro a b hab
    change a - v = b - v at hab
    calc
      a = (a - v) + v := by abel
      _ = (b - v) + v := by rw [hab]
      _ = b := by abel
  have hfin : (∑ u ∈ s, g (u - v)) ≤ ∑' w, g w := by
    calc
      (∑ u ∈ s, g (u - v)) =
          ∑ w ∈ s.image (fun u => u - v), g w := by
        symm
        exact Finset.sum_image (fun a _ b _ hab => hinj hab)
      _ ≤ ∑' w, g w :=
        hs.sum_le_tsum _ (fun _ _ => Real.exp_nonneg _)
  calc
    _ = ∑ u ∈ s, g (u - v) := by
      apply Finset.sum_congr rfl
      intro u hu
      have hdiff :
          F i + periodVector LBasis v -
              (F j + periodVector LBasis u) =
            F i - F j - periodVector LBasis (u - v) := by
        rw [periodVector_sub]
        abel
      change gaussPotential t
          (‖F i + periodVector LBasis v -
            (F j + periodVector LBasis u)‖ ^ 2) =
        Real.exp (-Real.pi * t *
          ‖F i - F j - periodVector LBasis (u - v)‖ ^ 2)
      rw [hdiff]
      rfl
    _ ≤ ∑' w, g w := hfin

private lemma gaussian_erase_disk_row_le (hB : LBasis.det ≠ 0)
    (hF : ∀ i j : Fin m, ∀ v : Fin 2 → ℤ,
      F i - F j = periodVector LBasis v → i = j)
    {t : ℝ} (ht : 0 < t) (R : ℝ) (i : Fin m) (v : Fin 2 → ℤ)
    (hx : F i + periodVector LBasis v ∈
      diskPoints (periodicSet LBasis F) R) :
    (∑ y ∈ (diskPoints (periodicSet LBasis F) R).erase
        (F i + periodVector LBasis v),
      gaussPotential t (‖F i + periodVector LBasis v - y‖ ^ 2)) ≤
      periodicGaussianRow LBasis F t i - 1 := by
  have hall := gaussian_disk_row_le hB hF ht R i v
  have hdiag :
      gaussPotential t
        (‖F i + periodVector LBasis v -
          (F i + periodVector LBasis v)‖ ^ 2) = 1 := by
    unfold gaussPotential
    rw [sub_self, norm_zero,
      zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, Real.exp_zero]
  have hsplit :
      (∑ y ∈ (diskPoints (periodicSet LBasis F) R).erase
          (F i + periodVector LBasis v),
        gaussPotential t (‖F i + periodVector LBasis v - y‖ ^ 2)) + 1 =
        ∑ y ∈ diskPoints (periodicSet LBasis F) R,
          gaussPotential t (‖F i + periodVector LBasis v - y‖ ^ 2) := by
    have hs :=
      Finset.sum_erase_add
        (diskPoints (periodicSet LBasis F) R)
        (fun y => gaussPotential t
          (‖F i + periodVector LBasis v - y‖ ^ 2)) hx
    rw [hdiag] at hs
    exact hs
  linarith

private lemma diskEnergy_periodicSet_le_weighted (hB : LBasis.det ≠ 0)
    (hF : ∀ i j : Fin m, ∀ v : Fin 2 → ℤ,
      F i - F j = periodVector LBasis v → i = j)
    {t : ℝ} (ht : 0 < t) (R : ℝ)
    (hR : 0 < (diskPoints (periodicSet LBasis F) R).card) :
    diskEnergy (gaussPotential t) (periodicSet LBasis F) R ≤
      ENNReal.ofReal
        (∑ i : Fin m,
          (({v : Fin 2 → ℤ |
              ‖F i + periodVector LBasis v‖ ≤ R}.ncard : ℝ) /
            ((diskPoints (periodicSet LBasis F) R).card : ℝ)) *
              (periodicGaussianRow LBasis F t i - 1)) := by
  let D : Finset (Euc 2) := diskPoints (periodicSet LBasis F) R
  let A : Fin m → ℝ := fun i => periodicGaussianRow LBasis F t i - 1
  have hreal :
      (∑ x ∈ D, ∑ y ∈ D.erase x,
        gaussPotential t (‖x - y‖ ^ 2)) ≤
        ∑ i : Fin m,
          ({v : Fin 2 → ℤ |
            ‖F i + periodVector LBasis v‖ ≤ R}.ncard : ℝ) * A i := by
    calc
      (∑ x ∈ D, ∑ y ∈ D.erase x,
          gaussPotential t (‖x - y‖ ^ 2)) =
          ∑ i : Fin m,
            ∑ v ∈ (finite_shiftedLattice hB (F i) R).toFinset,
              ∑ y ∈ D.erase (F i + periodVector LBasis v),
                gaussPotential t
                  (‖F i + periodVector LBasis v - y‖ ^ 2) := by
        exact sum_diskPoints_periodicSet hB hF R
          (fun x => ∑ y ∈ D.erase x, gaussPotential t (‖x - y‖ ^ 2))
      _ ≤ ∑ i : Fin m,
          ∑ v ∈ (finite_shiftedLattice hB (F i) R).toFinset, A i := by
        refine Finset.sum_le_sum fun i _ => ?_
        refine Finset.sum_le_sum fun v hv => ?_
        apply gaussian_erase_disk_row_le hB hF ht R i v
        rw [diskPoints_periodicSet_eq_image hB R]
        refine Finset.mem_image.mpr ⟨⟨i, v⟩, ?_, rfl⟩
        apply (mem_periodicDiskIndices (F := F) hB R i v).mpr
        simpa using hv
      _ = ∑ i : Fin m,
          ({v : Fin 2 → ℤ |
            ‖F i + periodVector LBasis v‖ ≤ R}.ncard : ℝ) * A i := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [Finset.sum_const, nsmul_eq_mul]
        have hc :
            (finite_shiftedLattice hB (F i) R).toFinset.card =
              {v : Fin 2 → ℤ |
                ‖F i + periodVector LBasis v‖ ≤ R}.ncard := by
          simpa using
            (Set.ncard_coe_finset
              (finite_shiftedLattice hB (F i) R).toFinset).symm
        rw [hc]
  have hconvert :
      (∑ x ∈ D, ∑ y ∈ D.erase x,
        ENNReal.ofReal (gaussPotential t (‖x - y‖ ^ 2))) =
        ENNReal.ofReal
          (∑ x ∈ D, ∑ y ∈ D.erase x,
            gaussPotential t (‖x - y‖ ^ 2)) := by
    calc
      (∑ x ∈ D, ∑ y ∈ D.erase x,
          ENNReal.ofReal (gaussPotential t (‖x - y‖ ^ 2))) =
          ∑ x ∈ D, ENNReal.ofReal
            (∑ y ∈ D.erase x, gaussPotential t (‖x - y‖ ^ 2)) := by
        apply Finset.sum_congr rfl
        intro x hx
        symm
        apply ENNReal.ofReal_sum_of_nonneg
        intro y hy
        exact Real.exp_nonneg _
      _ = ENNReal.ofReal
          (∑ x ∈ D, ∑ y ∈ D.erase x,
            gaussPotential t (‖x - y‖ ^ 2)) := by
        symm
        apply ENNReal.ofReal_sum_of_nonneg
        intro x hx
        exact Finset.sum_nonneg fun y hy => Real.exp_nonneg _
  have hN : (0 : ℝ) < (D.card : ℝ) := Nat.cast_pos.mpr hR
  have henergy :
      diskEnergy (gaussPotential t) (periodicSet LBasis F) R =
        ENNReal.ofReal
          ((D.card : ℝ)⁻¹ *
            ∑ x ∈ D, ∑ y ∈ D.erase x,
              gaussPotential t (‖x - y‖ ^ 2)) := by
    change
      (D.card : ℝ≥0∞)⁻¹ *
          (∑ x ∈ D, ∑ y ∈ D.erase x,
            ENNReal.ofReal (gaussPotential t (‖x - y‖ ^ 2))) =
        ENNReal.ofReal
          ((D.card : ℝ)⁻¹ *
            ∑ x ∈ D, ∑ y ∈ D.erase x,
              gaussPotential t (‖x - y‖ ^ 2))
    rw [hconvert,
      ENNReal.ofReal_mul (inv_nonneg.mpr (Nat.cast_nonneg D.card)),
      ENNReal.ofReal_inv_of_pos hN, ENNReal.ofReal_natCast]
  calc
    diskEnergy (gaussPotential t) (periodicSet LBasis F) R =
        ENNReal.ofReal
          ((D.card : ℝ)⁻¹ *
            ∑ x ∈ D, ∑ y ∈ D.erase x,
              gaussPotential t (‖x - y‖ ^ 2)) := henergy
    _ ≤ ENNReal.ofReal
        ((D.card : ℝ)⁻¹ *
          ∑ i : Fin m,
            ({v : Fin 2 → ℤ |
              ‖F i + periodVector LBasis v‖ ≤ R}.ncard : ℝ) * A i) := by
      apply ENNReal.ofReal_le_ofReal
      exact mul_le_mul_of_nonneg_left hreal
        (inv_nonneg.mpr (Nat.cast_nonneg D.card))
    _ = _ := by
      congr 1
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      dsimp only [D, A]
      ring

private lemma eventually_card_diskPoints_pos_of_densityOne
    {C : Set (Euc 2)} (hC : DensityOne C) :
    ∀ᶠ R : ℝ in atTop, 0 < (diskPoints C R).card := by
  have hd :
      Tendsto
        (fun R : ℝ => ((diskPoints C R).card : ℝ) / (Real.pi * R ^ 2))
        atTop (𝓝 (1 : ℝ)) := hC
  have hp :
      ∀ᶠ R : ℝ in atTop,
        0 < ((diskPoints C R).card : ℝ) / (Real.pi * R ^ 2) :=
    (tendsto_order.1 hd).1 0 zero_lt_one
  filter_upwards [hp] with R hR
  by_contra h
  have hz : (diskPoints C R).card = 0 := by omega
  simp [hz] at hR

private lemma tendsto_periodicDisk_fraction (hm : 0 < m)
    (hdet : |LBasis.det| = (m : ℝ))
    (hF : ∀ i j : Fin m, ∀ v : Fin 2 → ℤ,
      F i - F j = periodVector LBasis v → i = j)
    (i : Fin m) :
    Tendsto
      (fun R : ℝ =>
        ({v : Fin 2 → ℤ |
            ‖F i + periodVector LBasis v‖ ≤ R}.ncard : ℝ) /
          ((diskPoints (periodicSet LBasis F) R).card : ℝ))
      atTop (𝓝 (1 / (m : ℝ))) := by
  have hB : LBasis.det ≠ 0 := periodic_det_ne_zero hm hdet
  have hd :
      Tendsto
        (fun R : ℝ =>
          ((diskPoints (periodicSet LBasis F) R).card : ℝ) /
            (Real.pi * R ^ 2))
        atTop (𝓝 (1 : ℝ)) :=
    densityOne_periodicSet hm hdet hF
  have hq :=
    (tendsto_card_shiftedLattice hB (F i)).div hd
      (by norm_num : (1 : ℝ) ≠ 0)
  simp only [div_one, hdet] at hq
  apply hq.congr'
  filter_upwards
    [eventually_ge_atTop (1 : ℝ),
      eventually_card_diskPoints_pos_of_densityOne
        (densityOne_periodicSet hm hdet hF)] with R hR hpos
  have hRp : (0 : ℝ) < R := by linarith
  have hNpos :
      (0 : ℝ) <
        ((diskPoints (periodicSet LBasis F) R).card : ℝ) :=
    Nat.cast_pos.mpr hpos
  change
    (({v : Fin 2 → ℤ |
        ‖F i + periodVector LBasis v‖ ≤ R}.ncard : ℝ) /
        (Real.pi * R ^ 2)) /
      (((diskPoints (periodicSet LBasis F) R).card : ℝ) /
        (Real.pi * R ^ 2)) =
      ({v : Fin 2 → ℤ |
          ‖F i + periodVector LBasis v‖ ≤ R}.ncard : ℝ) /
        ((diskPoints (periodicSet LBasis F) R).card : ℝ)
  field_simp [Real.pi_ne_zero, hRp.ne', hNpos.ne'] <;> ring

/-- The average energy in large disks is at most the energy of the periodic set, without the term of each point with
itself. -/
theorem liminf_diskEnergy_periodicSet_le (hm : 0 < m) (hdet : |LBasis.det| = (m : ℝ))
    (hF : ∀ i j : Fin m, ∀ v : Fin 2 → ℤ, F i - F j = periodVector LBasis v → i = j) {t : ℝ} (ht : 0 < t) :
    liminf (diskEnergy (gaussPotential t) (periodicSet LBasis F)) atTop ≤
      ENNReal.ofReal (periodicGaussianEnergy LBasis F t - 1) := by
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hB : LBasis.det ≠ 0 := periodic_det_ne_zero hm hdet
  have hpos :
      ∀ᶠ R : ℝ in atTop,
        0 < (diskPoints (periodicSet LBasis F) R).card :=
    eventually_card_diskPoints_pos_of_densityOne
      (densityOne_periodicSet hm hdet hF)
  have hreal :
      Tendsto
        (fun R : ℝ =>
          ∑ i : Fin m,
            (({v : Fin 2 → ℤ |
                ‖F i + periodVector LBasis v‖ ≤ R}.ncard : ℝ) /
              ((diskPoints (periodicSet LBasis F) R).card : ℝ)) *
                (periodicGaussianRow LBasis F t i - 1))
        atTop
        (𝓝 (∑ i : Fin m,
          (1 / (m : ℝ)) * (periodicGaussianRow LBasis F t i - 1))) := by
    exact tendsto_finset_sum Finset.univ
      (fun i _ =>
        (tendsto_periodicDisk_fraction hm hdet hF i).mul_const
          (periodicGaussianRow LBasis F t i - 1))
  have hvalue :
      (∑ i : Fin m,
        (1 / (m : ℝ)) * (periodicGaussianRow LBasis F t i - 1)) =
        periodicGaussianEnergy LBasis F t - 1 := by
    rw [← Finset.mul_sum, Finset.sum_sub_distrib]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
    have hmone : (1 / (m : ℝ)) * (m : ℝ) = 1 := by
      field_simp [hmR.ne']
    rw [mul_sub, hmone]
    rfl
  rw [hvalue] at hreal
  have hlimit := ENNReal.tendsto_ofReal hreal
  have hbound :
      ∀ᶠ R : ℝ in atTop,
        diskEnergy (gaussPotential t) (periodicSet LBasis F) R ≤
          ENNReal.ofReal
            (∑ i : Fin m,
              (({v : Fin 2 → ℤ |
                  ‖F i + periodVector LBasis v‖ ≤ R}.ncard : ℝ) /
                ((diskPoints (periodicSet LBasis F) R).card : ℝ)) *
                  (periodicGaussianRow LBasis F t i - 1)) := by
    filter_upwards [hpos] with R hR
    exact diskEnergy_periodicSet_le_weighted hB hF ht R hR
  calc
    liminf (diskEnergy (gaussPotential t) (periodicSet LBasis F)) atTop ≤
        liminf
          (fun R : ℝ =>
            ENNReal.ofReal
              (∑ i : Fin m,
                (({v : Fin 2 → ℤ |
                    ‖F i + periodVector LBasis v‖ ≤ R}.ncard : ℝ) /
                  ((diskPoints (periodicSet LBasis F) R).card : ℝ)) *
                    (periodicGaussianRow LBasis F t i - 1)))
          atTop :=
      liminf_le_liminf hbound (by isBoundedDefault) (by isBoundedDefault)
    _ = ENNReal.ofReal (periodicGaussianEnergy LBasis F t - 1) :=
      hlimit.liminf_eq

end SphericalCrystallization
