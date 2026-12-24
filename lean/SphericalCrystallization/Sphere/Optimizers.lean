-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SphericalCrystallization.Sphere.Defs
import SphericalCrystallization.Sphere.Frame
import SphericalCrystallization.Sphere.Step
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic

/-!
# Optimal point sets on the unit sphere exist

For every number `N` of points there are sets of `N` different points of `S^d` with minimal Riesz energy
(`s > 0`), with minimal logarithmic energy, and with a maximal sum of the powers `‖x_i - x_j‖^(-s)`
(`-2 < s < 0`).
-/

public section

namespace SphericalCrystallization

open scoped BigOperators Topology ENNReal
open MeasureTheory Filter

theorem nonempty_config_unitSphere {d : ℕ} (hd : 1 ≤ d) (N : ℕ) :
    Nonempty (Config (unitSphere d) N) := by
  classical
  cases d with
  | zero => omega
  | succ k =>
    let t : Fin N → ℝ := fun i => (i.val : ℝ) / ((N : ℝ) + 1)
    have hden : 0 < (N : ℝ) + 1 := by positivity
    have ht0 (i : Fin N) : 0 ≤ t i := by
      dsimp [t]
      positivity
    have ht1 (i : Fin N) : t i ≤ 1 := by
      dsimp [t]
      rw [div_le_iff₀ hden]
      have hi : (i.val : ℝ) ≤ (N : ℝ) + 1 := by
        exact_mod_cast (show i.val ≤ N + 1 by omega)
      simpa only [one_mul] using hi
    have hroot (i : Fin N) : 0 ≤ 1 - t i ^ 2 := by
      nlinarith [ht0 i, ht1 i,
        mul_nonneg (ht0 i) (sub_nonneg.mpr (ht1 i))]
    let x : Fin N → Euc (k + 1 + 1) := fun i =>
      (EuclideanSpace.equiv (Fin (k + 1 + 1)) ℝ).symm
        (Fin.cons (t i)
          (Fin.cons (Real.sqrt (1 - t i ^ 2)) (fun _ : Fin k => 0)))
    have hnorm (i : Fin N) : ‖x i‖ = 1 := by
      have hsq : ‖x i‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp [x, Fin.sum_univ_succ, Real.norm_eq_abs, sq_abs,
          Real.sq_sqrt (hroot i)] <;> ring
      nlinarith [norm_nonneg (x i)]
    refine ⟨⟨x, ?_, ?_⟩⟩
    · intro i
      change dist (x i) 0 = 1
      simpa only [dist_zero_right] using hnorm i
    · intro i j hij
      have ht : t i = t j := by
        have h := congrArg (fun z : Euc (k + 1 + 1) => z 0) hij
        change t i = t j at h
        exact h
      have hv : (i.val : ℝ) = (j.val : ℝ) := by
        have h := congrArg (fun r : ℝ => r * ((N : ℝ) + 1)) ht
        simpa [t, hden.ne'] using h
      apply Fin.ext
      exact_mod_cast hv

private theorem compact_sphere_tuples (d N : ℕ) :
    IsCompact {x : Fin N → Euc (d + 1) | ∀ i, x i ∈ unitSphere d} := by
  convert
    (isCompact_univ_pi fun _ : Fin N =>
      isCompact_sphere (0 : Euc (d + 1)) (1 : ℝ)) using 1 <;>
    ext x <;> simp [unitSphere, Set.mem_pi]

private theorem continuous_pair_norm {m N : ℕ} (i j : Fin N) :
    Continuous (fun x : Fin N → Euc m => ‖x i - x j‖) :=
  ((continuous_apply i).sub (continuous_apply j)).norm

private theorem nonneg_rieszEnergy {m N : ℕ} (s : ℝ) (x : Fin N → Euc m) :
    0 ≤ rieszEnergy s x := by
  classical
  unfold rieszEnergy
  exact Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => by
      split_ifs <;> positivity

private theorem rieszEnergy_term_le {m N : ℕ} (s : ℝ) (x : Fin N → Euc m)
    {i j : Fin N} (hij : i ≠ j) :
    ‖x i - x j‖ ^ (-s) ≤ rieszEnergy s x := by
  classical
  calc
    ‖x i - x j‖ ^ (-s) =
        (if i = j then 0 else ‖x i - x j‖ ^ (-s)) := by
      rw [if_neg hij]
    _ ≤ ∑ k : Fin N, if i = k then 0 else ‖x i - x k‖ ^ (-s) := by
      exact Finset.single_le_sum
        (f := fun k : Fin N =>
          if i = k then (0 : ℝ) else ‖x i - x k‖ ^ (-s))
        (fun k _ => by split_ifs <;> positivity)
        (Finset.mem_univ j)
    _ ≤ rieszEnergy s x := by
      unfold rieszEnergy
      exact Finset.single_le_sum
        (f := fun k : Fin N =>
          ∑ l : Fin N, if k = l then (0 : ℝ) else ‖x k - x l‖ ^ (-s))
        (fun k _ => Finset.sum_nonneg fun l _ => by
          split_ifs <;> positivity)
        (Finset.mem_univ i)

/-- An upper bound on the energy gives a positive lower bound on each positive power
of a pairwise distance. -/
private theorem power_distance_lower_bound {m N : ℕ} (s E : ℝ) (hE : 0 ≤ E)
    (x : Fin N → Euc m) (hx : Function.Injective x)
    (henergy : rieszEnergy s x ≤ E) {i j : Fin N} (hij : i ≠ j) :
    1 / (E + 1) ≤ ‖x i - x j‖ ^ s := by
  have hr : 0 < ‖x i - x j‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr (fun h => hij (hx h)))
  have ha : 0 ≤ ‖x i - x j‖ ^ s :=
    Real.rpow_nonneg (norm_nonneg _) _
  have hproduct :
      ‖x i - x j‖ ^ s * ‖x i - x j‖ ^ (-s) = 1 := by
    rw [← Real.rpow_add hr, add_neg_cancel, Real.rpow_zero]
  have hterm : ‖x i - x j‖ ^ (-s) ≤ E :=
    (rieszEnergy_term_le s x hij).trans henergy
  have hmul := mul_le_mul_of_nonneg_left hterm ha
  apply (div_le_iff₀ (by linarith : 0 < E + 1)).2
  nlinarith

private theorem injective_of_power_distance_lower {m N : ℕ} {s c : ℝ}
    (hs : 0 < s) (hc : 0 < c) {x : Fin N → Euc m}
    (hx : ∀ i j, i ≠ j → c ≤ ‖x i - x j‖ ^ s) :
    Function.Injective x := by
  intro i j heq
  by_contra hij
  have h := hx i j hij
  rw [heq, sub_self, norm_zero, Real.zero_rpow (ne_of_gt hs)] at h
  exact (not_le_of_gt hc) h

private theorem continuousAt_sum_finset {α ι : Type*} [TopologicalSpace α]
    (S : Finset ι) (f : ι → α → ℝ) {x : α}
    (h : ∀ i ∈ S, ContinuousAt (f i) x) :
    ContinuousAt (fun y => ∑ i ∈ S, f i y) x := by
  exact tendsto_finsetSum S h

private theorem continuousAt_rieszEnergy_of_injective {m N : ℕ} (s : ℝ)
    {x : Fin N → Euc m} (hx : Function.Injective x) :
    ContinuousAt (rieszEnergy (m := m) (N := N) s) x := by
  classical
  unfold rieszEnergy
  refine continuousAt_sum_finset Finset.univ
    (fun i (y : Fin N → Euc m) =>
      ∑ j : Fin N, if i = j then 0 else ‖y i - y j‖ ^ (-s)) ?_
  intro i _
  refine continuousAt_sum_finset Finset.univ
    (fun j (y : Fin N → Euc m) =>
      if i = j then 0 else ‖y i - y j‖ ^ (-s)) ?_
  intro j _
  by_cases hij : i = j
  · simp only [if_pos hij]
    exact continuousAt_const
  · simp only [if_neg hij]
    have hne : ‖x i - x j‖ ≠ 0 :=
      norm_ne_zero_iff.mpr (sub_ne_zero.mpr (fun h => hij (hx h)))
    exact (continuous_pair_norm i j).continuousAt.rpow_const (Or.inl hne)

private theorem continuous_rieszEnergy_of_nonpos {m N : ℕ} {s : ℝ} (hs : s ≤ 0) :
    Continuous (rieszEnergy (m := m) (N := N) s) := by
  classical
  unfold rieszEnergy
  refine continuous_finset_sum _ fun i _ => ?_
  refine continuous_finset_sum _ fun j _ => ?_
  by_cases hij : i = j
  · simp only [if_pos hij]
    exact continuous_const
  · simp only [if_neg hij]
    exact (Real.continuous_rpow_const (neg_nonneg.mpr hs)).comp
      (continuous_pair_norm i j)

private theorem compact_tuples {m : ℕ} {S : Set (Euc m)} (hS : IsCompact S) (N : ℕ) :
    IsCompact {x : Fin N → Euc m | ∀ i, x i ∈ S} := by
  convert (isCompact_univ_pi fun _ : Fin N => hS) using 1
  ext x; simp [Set.mem_pi]

/-- A compact set that has `N` different points has `N` different points of minimal Riesz energy. -/
theorem exists_minimizer_riesz_of_isCompact {m : ℕ} {S : Set (Euc m)} (hS : IsCompact S) {s : ℝ}
    (hs : 0 < s) (N : ℕ) (hne : Nonempty (Config S N)) :
    ∃ X : Config S N, ∀ Y : Config S N, rieszEnergy s X.1 ≤ rieszEnergy s Y.1 := by
  classical
  obtain ⟨X₀⟩ := hne
  let E₀ : ℝ := rieszEnergy s X₀.1
  have hE₀ : 0 ≤ E₀ := nonneg_rieszEnergy s X₀.1
  let c : ℝ := 1 / (E₀ + 1)
  have hc : 0 < c := by
    dsimp [c]
    positivity
  let K : Set (Fin N → Euc m) :=
    {x | ∀ i, x i ∈ S} ∩
      {x | ∀ i j, i ≠ j → c ≤ ‖x i - x j‖ ^ s}
  have hclosed :
      IsClosed {x : Fin N → Euc m |
        ∀ i j, i ≠ j → c ≤ ‖x i - x j‖ ^ s} := by
    simp only [Set.setOf_forall]
    refine isClosed_iInter fun i => isClosed_iInter fun j =>
      isClosed_iInter fun _ => ?_
    exact isClosed_le continuous_const
      ((Real.continuous_rpow_const hs.le).comp (continuous_pair_norm i j))
  have hcompact : IsCompact K :=
    (compact_tuples hS N).inter_right hclosed
  have hmem (Y : Config S N)
      (hY : rieszEnergy s Y.1 ≤ E₀) : Y.1 ∈ K := by
    refine ⟨Y.property.1, ?_⟩
    intro i j hij
    exact power_distance_lower_bound s E₀ hE₀ Y.1 Y.property.2 hY hij
  have hinj (x : Fin N → Euc m) (hx : x ∈ K) :
      Function.Injective x :=
    injective_of_power_distance_lower hs hc hx.2
  have hcont : ContinuousOn (rieszEnergy (m := m) (N := N) s) K := by
    intro x hx
    exact (continuousAt_rieszEnergy_of_injective s (hinj x hx)).continuousWithinAt
  obtain ⟨x, hx, hmin⟩ :=
    hcompact.exists_isMinOn ⟨X₀.1, hmem X₀ le_rfl⟩ hcont
  refine ⟨⟨x, hx.1, hinj x hx⟩, ?_⟩
  intro Y
  change rieszEnergy s x ≤ rieszEnergy s Y.1
  by_cases hY : rieszEnergy s Y.1 ≤ E₀
  · apply hmin
    exact hmem Y hY
  · have hx₀ : rieszEnergy s x ≤ E₀ := by
      apply hmin
      exact hmem X₀ le_rfl
    linarith

theorem exists_minimizer_riesz {d : ℕ} (hd : 1 ≤ d) {s : ℝ} (hs : 0 < s) (N : ℕ) :
    ∃ X : Config (unitSphere d) N, ∀ Y : Config (unitSphere d) N,
      rieszEnergy s X.1 ≤ rieszEnergy s Y.1 :=
  exists_minimizer_riesz_of_isCompact (isCompact_sphere _ _) hs N (nonempty_config_unitSphere hd N)

/-- The product of the off-diagonal distances, with diagonal factors replaced by `1`. -/
private noncomputable def distanceProduct {m N : ℕ} (x : Fin N → Euc m) : ℝ :=
  ∏ i : Fin N, ∏ j : Fin N, if i = j then 1 else ‖x i - x j‖

private theorem continuous_distanceProduct {m N : ℕ} :
    Continuous (distanceProduct (m := m) (N := N)) := by
  classical
  unfold distanceProduct
  refine continuous_finset_prod _ fun i _ => ?_
  refine continuous_finset_prod _ fun j _ => ?_
  by_cases hij : i = j
  · simp only [if_pos hij]
    exact continuous_const
  · simp only [if_neg hij]
    exact continuous_pair_norm i j

private theorem distanceProduct_pos {m N : ℕ} {x : Fin N → Euc m}
    (hx : Function.Injective x) : 0 < distanceProduct x := by
  classical
  unfold distanceProduct
  apply Finset.prod_pos
  intro i _
  apply Finset.prod_pos
  intro j _
  split_ifs with hij
  · norm_num
  · exact norm_pos_iff.mpr (sub_ne_zero.mpr (fun h => hij (hx h)))

private theorem injective_of_distanceProduct_pos {m N : ℕ} {x : Fin N → Euc m}
    (hp : 0 < distanceProduct x) : Function.Injective x := by
  classical
  intro i j hij
  by_contra hne
  have hzero : distanceProduct x = 0 := by
    unfold distanceProduct
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    rw [if_neg hne, hij, sub_self, norm_zero]
  exact (ne_of_gt hp) hzero

private theorem log_prod_of_ne_zero {ι : Type*} (S : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ S, f i ≠ 0) :
    Real.log (∏ i ∈ S, f i) = ∑ i ∈ S, Real.log (f i) := by
  classical
  revert hf
  refine Finset.induction_on S ?_ ?_
  · intro _
    simp
  · intro a S ha ih hf
    have hS : ∀ i ∈ S, f i ≠ 0 := by
      intro i hi
      exact hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      Real.log_mul (hf a (Finset.mem_insert_self _ _))
        (Finset.prod_ne_zero_iff.mpr hS),
      ih hS]

private theorem logEnergy_eq_neg_log_distanceProduct {m N : ℕ}
    (x : Fin N → Euc m) (hx : Function.Injective x) :
    logEnergy x = -Real.log (distanceProduct x) := by
  classical
  have hne (i j : Fin N) :
      (if i = j then (1 : ℝ) else ‖x i - x j‖) ≠ 0 := by
    split_ifs with hij
    · exact one_ne_zero
    · exact norm_ne_zero_iff.mpr (sub_ne_zero.mpr (fun h => hij (hx h)))
  have houter :
      ∀ i ∈ (Finset.univ : Finset (Fin N)),
        (∏ j : Fin N, if i = j then (1 : ℝ) else ‖x i - x j‖) ≠ 0 := by
    intro i _
    exact Finset.prod_ne_zero_iff.mpr (fun j _ => hne i j)
  unfold logEnergy distanceProduct
  rw [log_prod_of_ne_zero Finset.univ _ houter]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [log_prod_of_ne_zero Finset.univ _ (fun j _ => hne i j)]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hij : i = j <;> simp [hij]

/-- A compact set that has `N` different points has `N` different points of minimal logarithmic energy. -/
theorem exists_minimizer_log_of_isCompact {m : ℕ} {S : Set (Euc m)} (hS : IsCompact S) (N : ℕ)
    (hne : Nonempty (Config S N)) :
    ∃ X : Config S N, ∀ Y : Config S N,
      logEnergy X.1 ≤ logEnergy Y.1 := by
  classical
  obtain ⟨X₀⟩ := hne
  obtain ⟨x, hx, hmax⟩ :=
    (compact_tuples hS N).exists_isMaxOn
      ⟨X₀.1, X₀.property.1⟩
      (continuous_distanceProduct (m := m) (N := N)).continuousOn
  have hprod : distanceProduct X₀.1 ≤ distanceProduct x := by
    apply hmax
    exact X₀.property.1
  have hpos : 0 < distanceProduct x :=
    lt_of_lt_of_le (distanceProduct_pos X₀.property.2) hprod
  have hinj : Function.Injective x := injective_of_distanceProduct_pos hpos
  refine ⟨⟨x, hx, hinj⟩, ?_⟩
  intro Y
  change logEnergy x ≤ logEnergy Y.1
  rw [logEnergy_eq_neg_log_distanceProduct x hinj,
    logEnergy_eq_neg_log_distanceProduct Y.1 Y.property.2]
  apply neg_le_neg
  apply Real.log_le_log (distanceProduct_pos Y.property.2)
  apply hmax
  exact Y.property.1

theorem exists_minimizer_log {d : ℕ} (hd : 1 ≤ d) (N : ℕ) :
    ∃ X : Config (unitSphere d) N, ∀ Y : Config (unitSphere d) N,
      logEnergy X.1 ≤ logEnergy Y.1 :=
  exists_minimizer_log_of_isCompact (isCompact_sphere _ _) N (nonempty_config_unitSphere hd N)

/-- A lower bound for a concave power by its tangent and a quadratic term. -/
private theorem one_add_sub_sq_le_rpow {b w : ℝ} (hb0 : 0 < b) (hb1 : b < 1) (hw : 1 / 2 ≤ w) :
    1 + b * (w - 1) - 2 * (w - 1) ^ 2 ≤ w ^ b := by
  have hw0 : 0 < w := by linarith
  have h1 : w ^ (1 - b) ≤ 1 + (1 - b) * (w - 1) := by
    have h := rpow_one_add_le_one_add_mul_self (s := w - 1) (by linarith) (p := 1 - b)
      (by linarith) (by linarith)
    rwa [add_sub_cancel] at h
  have h2 : 0 < w ^ (1 - b) := Real.rpow_pos_of_pos hw0 _
  have h3 : w ^ b * w ^ (1 - b) = w := by
    rw [← Real.rpow_add hw0, add_sub_cancel, Real.rpow_one]
  have h4 : 0 < w ^ b := Real.rpow_pos_of_pos hw0 _
  have hD : 1 / 2 ≤ 1 + (1 - b) * (w - 1) := by nlinarith
  have h5 : w ≤ w ^ b * (1 + (1 - b) * (w - 1)) := by
    calc w = w ^ b * w ^ (1 - b) := h3.symm
      _ ≤ _ := by gcongr
  have h6 : (1 + b * (w - 1) - 2 * (w - 1) ^ 2) * (1 + (1 - b) * (w - 1)) ≤ w := by
    have h7 : (1 + b * (w - 1) - 2 * (w - 1) ^ 2) * (1 + (1 - b) * (w - 1)) =
        w + (w - 1) ^ 2 * (b * (1 - b) - 2 * (1 + (1 - b) * (w - 1))) := by ring
    have h8 : b * (1 - b) - 2 * (1 + (1 - b) * (w - 1)) ≤ 0 := by nlinarith
    rw [h7]
    nlinarith [mul_nonneg (sq_nonneg (w - 1)) (neg_nonneg.mpr h8)]
  exact le_of_mul_le_mul_right (h6.trans h5) (by linarith)

/-- The energy as the contribution of the point `i` and the rest. -/
private theorem rieszEnergy_split {m N : ℕ} (s : ℝ) (y : Fin N → Euc m) (i : Fin N) :
    rieszEnergy s y = 2 * (∑ j ∈ Finset.univ.erase i, ‖y i - y j‖ ^ (-s)) +
      ∑ k ∈ Finset.univ.erase i, ∑ l ∈ Finset.univ.erase i,
        if k = l then 0 else ‖y k - y l‖ ^ (-s) := by
  classical
  have h1 : ∀ k, (∑ l, if k = l then 0 else ‖y k - y l‖ ^ (-s)) =
      (if k = i then 0 else ‖y k - y i‖ ^ (-s)) +
        ∑ l ∈ Finset.univ.erase i, if k = l then 0 else ‖y k - y l‖ ^ (-s) := fun k =>
    (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
  have h2 : ∑ l ∈ Finset.univ.erase i, (if i = l then 0 else ‖y i - y l‖ ^ (-s)) =
      ∑ l ∈ Finset.univ.erase i, ‖y i - y l‖ ^ (-s) :=
    Finset.sum_congr rfl fun l hl => ite_eq_right (Finset.ne_of_mem_erase hl).symm
  have h3 : ∑ k ∈ Finset.univ.erase i, (if k = i then 0 else ‖y k - y i‖ ^ (-s)) =
      ∑ l ∈ Finset.univ.erase i, ‖y i - y l‖ ^ (-s) :=
    Finset.sum_congr rfl fun l hl => by
      rw [ite_eq_right (Finset.ne_of_mem_erase hl), norm_sub_rev]
  rw [rieszEnergy, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), h1 i, ite_eq_left rfl, zero_add, h2]
  simp only [h1]
  rw [Finset.sum_add_distrib, h3]
  ring

/-- Two opposite small moves of a point `p` of the sphere, seen from another point `q`: the sum of the two
distances to the power `-s` decreases by at most a quadratic term. -/
private theorem opposite_moves_le {d : ℕ} {b t : ℝ} (hb0 : 0 < b) (hb1 : b < 1) {p v q : Euc (d + 1)}
    (hp : ‖p‖ = 1) (hv : ‖v‖ = 1) (hpv : @inner ℝ _ _ p v = 0) (hq : ‖q‖ = 1) (ht0 : 0 < t) (ht1 : t ≤ 1)
    (htA : 6 * t ≤ ‖p - q‖ ^ 2) :
    2 * (‖p - q‖ ^ 2) ^ b - (‖p - q‖ ^ 2) ^ b * (2 / ‖p - q‖ ^ 2 + 36 / (‖p - q‖ ^ 2) ^ 2) * t ^ 2 ≤
      (‖(Real.sqrt (1 + t ^ 2))⁻¹ • (p + t • v) - q‖ ^ 2) ^ b +
        (‖(Real.sqrt (1 + t ^ 2))⁻¹ • (p - t • v) - q‖ ^ 2) ^ b := by
  obtain ⟨-, hr1, hr2⟩ := inv_sqrt_bounds t ht0.le
  set r := (Real.sqrt (1 + t ^ 2))⁻¹ with hr
  have hrsq : r ^ 2 * (1 + t ^ 2) = 1 := by
    rw [hr, inv_pow, Real.sq_sqrt (by positivity), inv_mul_cancel₀ (by positivity)]
  have hr0 : 0 ≤ r := inv_nonneg.mpr (Real.sqrt_nonneg _)
  set A := ‖p - q‖ ^ 2 with hA
  have hA0 : 0 < A := by linarith
  set c := @inner ℝ _ _ p q with hc
  set e := @inner ℝ _ _ v q with he
  have hAc : A = 2 - 2 * c := by rw [hA, norm_sub_sq_real, hp, hq]; ring
  have hc1 : |c| ≤ 1 := by simpa [hp, hq] using abs_real_inner_le_norm p q
  have he1 : |e| ≤ 1 := by simpa [hv, hq] using abs_real_inner_le_norm v q
  have hplus : ‖r • (p + t • v) - q‖ ^ 2 = 2 - 2 * (r * (c + t * e)) := by
    rw [norm_sub_sq_real, hq, real_inner_smul_left, inner_add_left, real_inner_smul_left, norm_smul,
      mul_pow, norm_add_sq_real, real_inner_smul_right, hpv, norm_smul, hp, hv, Real.norm_eq_abs,
      Real.norm_eq_abs, sq_abs, mul_one, sq_abs]
    linear_combination hrsq
  have hminus : ‖r • (p - t • v) - q‖ ^ 2 = 2 - 2 * (r * (c - t * e)) := by
    rw [norm_sub_sq_real, hq, real_inner_smul_left, inner_sub_left, real_inner_smul_left, norm_smul,
      mul_pow, norm_sub_sq_real, real_inner_smul_right, hpv, norm_smul, hp, hv, Real.norm_eq_abs,
      Real.norm_eq_abs, sq_abs, mul_one, sq_abs]
    linear_combination hrsq
  rw [hplus, hminus]
  set u := 2 - 2 * (r * (c + t * e)) with hu
  set u' := 2 - 2 * (r * (c - t * e)) with hu'
  obtain ⟨hc2, hc3⟩ := abs_le.mp hc1
  obtain ⟨he2, he3⟩ := abs_le.mp he1
  have hte : |r * (t * e)| ≤ t := by
    rw [abs_mul, abs_mul, abs_of_nonneg hr0, abs_of_pos ht0]
    calc r * (t * |e|) ≤ 1 * (t * 1) := by gcongr
      _ = t := by ring
  obtain ⟨hte1, hte2⟩ := abs_le.mp hte
  have hrc : |(1 - r) * c| ≤ t ^ 2 / 2 := by
    rw [abs_mul, abs_of_nonneg (by linarith)]
    calc (1 - r) * |c| ≤ t ^ 2 / 2 * 1 := by gcongr; linarith
      _ = _ := by ring
  obtain ⟨hrc1, hrc2⟩ := abs_le.mp hrc
  have ht2 : t ^ 2 ≤ t := by nlinarith
  have hsum : 2 * A - 2 * t ^ 2 ≤ u + u' := by rw [hu, hu', hAc]; linarith
  have hd1 : |u - A| ≤ 3 * t := by rw [hu, hAc, abs_le]; constructor <;> linarith
  have hd2 : |u' - A| ≤ 3 * t := by rw [hu', hAc, abs_le]; constructor <;> linarith
  -- compare the powers after division by `A`
  have key : ∀ x : ℝ, |x - A| ≤ 3 * t →
      A ^ b * (1 + b * (x / A - 1) - 18 * t ^ 2 / A ^ 2) ≤ x ^ b := by
    intro x hx
    obtain ⟨hx1, hx2⟩ := abs_le.mp hx
    have hx0 : 0 < x := by linarith
    have hw : 1 / 2 ≤ x / A := by rw [le_div_iff₀ hA0]; linarith
    have h1 := one_add_sub_sq_le_rpow hb0 hb1 hw
    have h2 : (x / A - 1) ^ 2 ≤ 9 * t ^ 2 / A ^ 2 := by
      have h3 : (x / A - 1) ^ 2 = (x - A) ^ 2 / A ^ 2 := by field_simp
      rw [h3]
      gcongr
      calc (x - A) ^ 2 = |x - A| ^ 2 := (sq_abs _).symm
        _ ≤ (3 * t) ^ 2 := by gcongr
        _ = 9 * t ^ 2 := by ring
    have h4 : x ^ b = A ^ b * (x / A) ^ b := by
      rw [← Real.mul_rpow hA0.le (by positivity), mul_div_cancel₀ _ hA0.ne']
    rw [h4]
    gcongr
    have h5 : 2 * (9 * t ^ 2 / A ^ 2) = 18 * t ^ 2 / A ^ 2 := by ring
    linarith
  have h1 := key u hd1
  have h2 := key u' hd2
  have hAb : 0 ≤ A ^ b := Real.rpow_nonneg hA0.le _
  have h3 : -(2 * t ^ 2 / A) ≤ b * (u / A - 1) + b * (u' / A - 1) := by
    have h4 : b * (u / A - 1) + b * (u' / A - 1) = b * ((u + u' - 2 * A) / A) := by field_simp; ring
    have h5 : -(2 * t ^ 2 / A) ≤ (u + u' - 2 * A) / A := by
      rw [← neg_div]; gcongr; linarith
    have h6 : 0 ≤ 2 * t ^ 2 / A := by positivity
    rw [h4]
    nlinarith
  calc 2 * A ^ b - A ^ b * (2 / A + 36 / A ^ 2) * t ^ 2
      = A ^ b * (2 - 2 * t ^ 2 / A - 2 * (18 * t ^ 2 / A ^ 2)) := by ring
    _ ≤ A ^ b * ((1 + b * (u / A - 1) - 18 * t ^ 2 / A ^ 2) +
          (1 + b * (u' / A - 1) - 18 * t ^ 2 / A ^ 2)) := by gcongr; linarith
    _ ≤ _ := by rw [mul_add]; linarith

/-- For exponents strictly between `0` and `2`, a maximizing tuple cannot contain a
collision: splitting coincident points gives a gain of order `t ^ (-s)`, while the
symmetric changes involving noncoincident points are bounded below by `-C * t ^ 2`. -/
private theorem riesz_maximal_tuple_injective {d N : ℕ} {s : ℝ}
    (hd : 1 ≤ d) (hs2 : -2 < s) (hs : s < 0)
    {x : Fin N → Euc (d + 1)}
    (hx : ∀ i, x i ∈ unitSphere d)
    (hmax : ∀ y : Fin N → Euc (d + 1),
      (∀ i, y i ∈ unitSphere d) → rieszEnergy s y ≤ rieszEnergy s x) :
    Function.Injective x := by
  classical
  intro i₀ j₀ hij
  by_contra hne
  set p := x i₀ with hp
  have hx1 : ∀ i, ‖x i‖ = 1 := fun i => by simpa [unitSphere] using hx i
  set v := frameIso p (addZero d (EuclideanSpace.single ⟨0, hd⟩ 1)) with hv
  have hv1 : ‖v‖ = 1 := by rw [hv, LinearIsometryEquiv.norm_map, norm_addZero]; simp
  have hpv : @inner ℝ _ _ p v = 0 := inner_frame_addZero _ (hx i₀)
  set b := -s / 2 with hb
  have hb0 : 0 < b := by rw [hb]; linarith
  have hb1 : b < 1 := by rw [hb]; linarith
  have hpow : ∀ z : Euc (d + 1), ‖z‖ ^ (-s) = (‖z‖ ^ 2) ^ b := by
    intro z
    rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _), hb]
    congr 1
    push_cast
    ring
  -- the potential of the other points
  set Φ : Euc (d + 1) → ℝ := fun z => ∑ j ∈ Finset.univ.erase i₀, ‖z - x j‖ ^ (-s) with hΦ
  have hΦmax : ∀ z ∈ unitSphere d, Φ z ≤ Φ p := by
    intro z hz
    have h1 := hmax (Function.update x i₀ z) fun i => by
      by_cases h : i = i₀
      · rw [h, Function.update_self]; exact hz
      · rw [Function.update_of_ne h]; exact hx i
    rw [rieszEnergy_split s (Function.update x i₀ z) i₀, rieszEnergy_split s x i₀] at h1
    have h2 : ∑ j ∈ Finset.univ.erase i₀, ‖Function.update x i₀ z i₀ - Function.update x i₀ z j‖ ^ (-s) =
        Φ z := Finset.sum_congr rfl fun j hj => by
      rw [Function.update_self, Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    have h3 : ∑ k ∈ Finset.univ.erase i₀, ∑ l ∈ Finset.univ.erase i₀,
        (if k = l then 0 else ‖Function.update x i₀ z k - Function.update x i₀ z l‖ ^ (-s)) =
        ∑ k ∈ Finset.univ.erase i₀, ∑ l ∈ Finset.univ.erase i₀,
          if k = l then 0 else ‖x k - x l‖ ^ (-s) :=
      Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun l hl => by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hk),
          Function.update_of_ne (Finset.ne_of_mem_erase hl)]
    rw [h2, h3] at h1
    linarith
  -- constants for the points different from `p`
  let K : Fin N → ℝ := fun j => (‖p - x j‖ ^ 2) ^ b * (2 / ‖p - x j‖ ^ 2 + 36 / (‖p - x j‖ ^ 2) ^ 2)
  have hK0 : ∀ j, 0 ≤ K j := fun j => by positivity
  set C := ∑ j ∈ Finset.univ.erase i₀, K j with hC
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun j _ => hK0 j
  have hsmall : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ t ≤ 1 ∧ (∀ j, p ≠ x j → 6 * t ≤ ‖p - x j‖ ^ 2) ∧
      C * t ^ (2 - 2 * b) < 2 * (1 / 4) ^ b := by
    have h1 : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
    have h2 : ∀ᶠ t : ℝ in 𝓝[>] 0, t ≤ 1 :=
      mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds zero_lt_one)
    have h3 : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ j, p ≠ x j → 6 * t ≤ ‖p - x j‖ ^ 2 := by
      refine Filter.eventually_all.mpr fun j => ?_
      by_cases h : p = x j
      · exact Eventually.of_forall fun t h' => absurd h h'
      · have h4 : 0 < ‖p - x j‖ ^ 2 / 6 := by
          have := norm_pos_iff.mpr (sub_ne_zero.mpr h)
          positivity
        filter_upwards [mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds h4)] with t ht _
        have : t ≤ ‖p - x j‖ ^ 2 / 6 := ht
        linarith
    have h5 : Tendsto (fun t : ℝ => C * t ^ (2 - 2 * b)) (𝓝[>] 0) (𝓝 0) := by
      have h6 : ContinuousAt (fun t : ℝ => t ^ (2 - 2 * b)) 0 :=
        Real.continuousAt_rpow_const 0 _ (Or.inr (by linarith))
      have h7 : Tendsto (fun t : ℝ => C * t ^ (2 - 2 * b)) (𝓝[>] 0) (𝓝 (C * 0 ^ (2 - 2 * b))) :=
        (h6.tendsto.mono_left nhdsWithin_le_nhds).const_mul C
      simpa [Real.zero_rpow (by linarith : 2 - 2 * b ≠ 0)] using h7
    have h8 : (0 : ℝ) < 2 * (1 / 4) ^ b := by positivity
    filter_upwards [h1, h2, h3, h5.eventually_lt_const h8] with t a1 a2 a3 a4
    exact ⟨a1, a2, a3, a4⟩
  obtain ⟨t, ht0, ht1, htA, htC⟩ := hsmall.exists
  obtain ⟨-, hr1, hr2⟩ := inv_sqrt_bounds t ht0.le
  have hr3 : (Real.sqrt (1 + t ^ 2))⁻¹ ≤ 1 - t ^ 2 / 8 := by
    have h1 : 1 + t ^ 2 / 4 ≤ Real.sqrt (1 + t ^ 2) := by
      apply Real.le_sqrt_of_sq_le
      nlinarith [sq_nonneg (t ^ 2), pow_le_one₀ ht0.le ht1 (n := 2)]
    have h2 : (Real.sqrt (1 + t ^ 2))⁻¹ ≤ (1 + t ^ 2 / 4)⁻¹ := by gcongr
    refine h2.trans ?_
    rw [inv_le_comm₀ (by positivity) (by nlinarith), ← one_div, div_le_iff₀ (by nlinarith)]
    nlinarith [sq_nonneg (t ^ 2), pow_le_one₀ ht0.le ht1 (n := 2)]
  set r := (Real.sqrt (1 + t ^ 2))⁻¹ with hr
  have hrsq : r ^ 2 * (1 + t ^ 2) = 1 := by
    rw [hr, inv_pow, Real.sq_sqrt (by positivity), inv_mul_cancel₀ (by positivity)]
  have hmem : ∀ τ : ℝ, τ ^ 2 = t ^ 2 → r • (p + τ • v) ∈ unitSphere d ∧
      ‖r • (p + τ • v) - p‖ ^ 2 = 2 - 2 * r := by
    intro τ hτ
    have hn : ‖p + τ • v‖ ^ 2 = 1 + t ^ 2 := by
      rw [norm_add_sq_real, real_inner_smul_right, hpv, norm_smul, hx1 i₀, hv1, Real.norm_eq_abs, mul_one,
        sq_abs, hτ]
      ring
    have hn2 : ‖r • (p + τ • v)‖ ^ 2 = 1 := by
      rw [norm_smul, mul_pow, hn, Real.norm_eq_abs, sq_abs, hrsq]
    refine ⟨?_, ?_⟩
    · simp only [unitSphere, mem_sphere_zero_iff_norm]
      nlinarith [norm_nonneg (r • (p + τ • v))]
    · rw [norm_sub_sq_real, hn2, hx1 i₀, real_inner_smul_left, inner_add_left, real_inner_smul_left,
        real_inner_comm p v, hpv, real_inner_self_eq_norm_sq, hx1 i₀]
      ring
  have hplus := hmem t rfl
  have hminus := hmem (-t) (by ring)
  have e1 : p + (-t) • v = p - t • v := by rw [neg_smul, sub_eq_add_neg]
  rw [e1] at hminus
  have m1 := hΦmax _ hplus.1
  have m2 := hΦmax _ hminus.1
  -- the point `j₀` gives the main gain
  have hterm : ∀ j ∈ Finset.univ.erase i₀, (if j = j₀ then 2 * (t ^ 2 / 4) ^ b else 0) +
      2 * ‖p - x j‖ ^ (-s) - K j * t ^ 2 ≤
        ‖r • (p + t • v) - x j‖ ^ (-s) + ‖r • (p - t • v) - x j‖ ^ (-s) := by
    intro j _
    by_cases hpj : p = x j
    · have h1 : (t ^ 2 / 4) ^ b ≤ (2 - 2 * r) ^ b := by gcongr; linarith
      have h2 : 0 ≤ (t ^ 2 / 4) ^ b := by positivity
      rw [← hpj, hpow, hpow, hpow, hplus.2, hminus.2, sub_self, norm_zero, zero_pow two_ne_zero,
        Real.zero_rpow hb0.ne']
      have h3 := mul_nonneg (hK0 j) (sq_nonneg t)
      split_ifs <;> linarith
    · have hjj : j ≠ j₀ := fun h => hpj (by rw [h]; exact hij)
      rw [ite_eq_right hjj, hpow, hpow, hpow, zero_add]
      exact opposite_moves_le hb0 hb1 (hx1 i₀) hv1 hpv (hx1 j) ht0 ht1 (htA j hpj)
  have hsum := Finset.sum_le_sum hterm
  have hj₀ : j₀ ∈ Finset.univ.erase i₀ := Finset.mem_erase.mpr ⟨fun h => hne h.symm, Finset.mem_univ _⟩
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq' _ j₀,
    ite_eq_left hj₀, ← Finset.mul_sum, ← Finset.sum_mul] at hsum
  have hsum2 : 2 * (t ^ 2 / 4) ^ b + 2 * Φ p - C * t ^ 2 ≤
      Φ (r • (p + t • v)) + Φ (r • (p - t • v)) := hsum
  have hlt : 2 * (t ^ 2 / 4) ^ b ≤ C * t ^ 2 := by linarith
  have h1 : (t ^ 2 / 4) ^ b = t ^ (2 * b) * (1 / 4) ^ b := by
    rw [div_eq_mul_one_div, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast,
      ← Real.rpow_mul ht0.le]
    norm_num
  have h2 : t ^ 2 = t ^ (2 * b) * t ^ (2 - 2 * b) := by
    rw [← Real.rpow_add ht0, add_sub_cancel, ← Real.rpow_natCast]
    norm_num
  have h3 : 0 < t ^ (2 * b) := Real.rpow_pos_of_pos ht0 _
  rw [h1] at hlt
  conv_rhs at hlt => rw [h2]
  nlinarith [mul_lt_mul_of_pos_left htC h3]

/-- The maximum over all `N`-tuples of points is attained at a tuple of different points: if two points
coincide, moving them apart in opposite directions increases the sum. -/
theorem exists_maximizer_riesz {d : ℕ} (hd : 1 ≤ d) {s : ℝ} (hs2 : -2 < s) (hs : s < 0) (N : ℕ) :
    ∃ X : Config (unitSphere d) N, ∀ Y : Config (unitSphere d) N,
      rieszEnergy s Y.1 ≤ rieszEnergy s X.1 := by
  classical
  obtain ⟨X₀⟩ := nonempty_config_unitSphere hd N
  obtain ⟨x, hx, hmax⟩ :=
    (compact_sphere_tuples d N).exists_isMaxOn
      ⟨X₀.1, X₀.property.1⟩
      (continuous_rieszEnergy_of_nonpos
        (m := d + 1) (N := N) (le_of_lt hs)).continuousOn
  have hmax' (y : Fin N → Euc (d + 1))
      (hy : ∀ i, y i ∈ unitSphere d) :
      rieszEnergy s y ≤ rieszEnergy s x := by
    apply hmax
    exact hy
  have hinj : Function.Injective x :=
    riesz_maximal_tuple_injective hd hs2 hs hx hmax'
  refine ⟨⟨x, hx, hinj⟩, ?_⟩
  intro Y
  exact hmax' Y.1 Y.property.1

end SphericalCrystallization
