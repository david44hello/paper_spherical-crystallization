-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SphericalCrystallization.Core.Basic
public import SphericalCrystallization.Theorems.T05_DualFloorBoxDisc

@[expose] public section

namespace SphericalCrystallization

open scoped BigOperators Topology ENNReal Matrix Classical
open MeasureTheory Filter

/-! ### Part 1: Coordinate-factorized `d`-dimensional box IBP and double Gaussian box IBP (eqs. 5.19--5.20) -/

/-- Set-integral of a product function over an axis-aligned box in `Fin d → ℝ`. -/
lemma setIntegral_univ_pi_prod {d : ℕ} (S : Fin d → Set ℝ) (f : Fin d → ℝ → ℝ)
    (hS : ∀ r, MeasurableSet (S r)) :
    (∫ x in Set.univ.pi S, ∏ r : Fin d, f r (x r)) =
      ∏ r : Fin d, ∫ u in S r, f r u := by
  have hpi : MeasurableSet (Set.univ.pi S) := MeasurableSet.univ_pi hS
  rw [← integral_indicator hpi]
  have hind : (Set.univ.pi S).indicator (fun x : Fin d → ℝ => ∏ r : Fin d, f r (x r)) =
      fun x : Fin d → ℝ => ∏ r : Fin d, (S r).indicator (f r) (x r) := by
    ext x
    by_cases hx : x ∈ Set.univ.pi S
    · rw [Set.indicator_of_mem hx]
      refine Finset.prod_congr rfl fun r _ => ?_
      rw [Set.indicator_of_mem (hx r (Set.mem_univ r))]
    · rw [Set.indicator_of_notMem hx]
      simp only [Set.mem_univ_pi, not_forall] at hx
      rcases hx with ⟨r₀, hr₀⟩
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ r₀) (Set.indicator_of_notMem hr₀ _)
  rw [hind, show (volume : Measure (Fin d → ℝ)) = Measure.pi (fun _ : Fin d => volume) from rfl,
    MeasureTheory.integral_fintype_prod_eq_prod (f := fun r u => (S r).indicator (f r) u)]
  refine Finset.prod_congr rfl fun r _ => integral_indicator (hS r)

/-- Helper: 1D atomic FTC identity for a single point `p ∈ [a, b]`. -/
private lemma ftc_1d_point (a b p : ℝ) (f f' : ℝ → ℝ)
    (hp : p ∈ Set.Icc a b) (hf'_cont : ContinuousOn f' (Set.Icc a b))
    (hderiv : ∀ x ∈ Set.Icc a b, HasDerivAt f (f' x) x) :
    f p = f b + -(∫ x in Set.Icc a b, f' x * (if p ≤ x then (1 : ℝ) else 0)) := by
  have hsub : Set.uIcc p b ⊆ Set.Icc a b := by
    rw [Set.uIcc_of_le hp.2]
    exact Set.Icc_subset_Icc_left hp.1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx => hderiv x (hsub hx))
    ((hf'_cont.mono (Set.Icc_subset_Icc_left hp.1)).intervalIntegrable_of_Icc hp.2)
  rw [intervalIntegral.integral_of_le hp.2, ← integral_Icc_eq_integral_Ioc] at hftc
  have hind : (fun x : ℝ => f' x * (if p ≤ x then (1 : ℝ) else 0)) =
      (Set.Ici p).indicator f' := by
    ext x; by_cases h : p ≤ x <;> simp [h]
  have hint_eq : (∫ x in Set.Icc a b, f' x * (if p ≤ x then (1 : ℝ) else 0)) =
      ∫ x in Set.Icc p b, f' x := by
    rw [hind, setIntegral_indicator measurableSet_Ici,
      show Set.Icc a b ∩ Set.Ici p = Set.Icc p b by
        ext x; simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Ici]
        exact ⟨fun ⟨⟨_, h2⟩, h3⟩ => ⟨h3, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨hp.1.trans h1, h2⟩, h1⟩⟩]
  linarith

/-- Helper: 1D Lebesgue integration-by-parts identity on `[a, b]`. -/
private lemma ibp_1d_lebesgue (a b : ℝ) (f f' : ℝ → ℝ)
    (hab : a ≤ b) (hf'_cont : ContinuousOn f' (Set.Icc a b))
    (hderiv : ∀ x ∈ Set.Icc a b, HasDerivAt f (f' x) x) :
    (∫ x in Set.Icc a b, f x) =
      f b * (b - a) + -(∫ x in Set.Icc a b, f' x * (x - a)) := by
  have hf_cont : ContinuousOn f (Set.Icc a b) := fun x hx =>
    (hderiv x hx).continuousAt.continuousWithinAt
  have hint_f : IntegrableOn f (Set.Icc a b) := hf_cont.integrableOn_Icc
  have hprod_deriv : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (fun t : ℝ => (t - a) * f t) (f x + (x - a) * f' x) x := by
    intro x hx
    rw [Set.uIcc_of_le hab] at hx
    have h1 : HasDerivAt (fun t : ℝ => t - a) 1 x := (hasDerivAt_id x).sub_const a
    convert h1.mul (hderiv x hx) using 1; ring
  have hcont_rhs : ContinuousOn (fun x : ℝ => f x + (x - a) * f' x) (Set.Icc a b) :=
    hf_cont.add ((continuousOn_id.sub continuousOn_const).mul hf'_cont)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hprod_deriv
    (hcont_rhs.intervalIntegrable_of_Icc hab)
  simp only [sub_self, zero_mul, sub_zero] at hftc
  rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc] at hftc
  have hint_lin : IntegrableOn (fun x : ℝ => (x - a) * f' x) (Set.Icc a b) :=
    ((continuousOn_id.sub continuousOn_const).mul hf'_cont).integrableOn_Icc
  rw [integral_add hint_f hint_lin] at hftc
  have hcomm : (∫ x in Set.Icc a b, (x - a) * f' x) = ∫ x in Set.Icc a b, f' x * (x - a) :=
    setIntegral_congr_fun measurableSet_Icc fun x _ => mul_comm _ _
  rw [hcomm] at hftc
  linarith

/-- Axis-aligned box `∏ r, [a r, b r]` in `Fin d → ℝ`. -/
def axisBox {d : ℕ} (a b : Fin d → ℝ) : Set (Fin d → ℝ) :=
  Set.univ.pi fun r => Set.Icc (a r) (b r)

/-- Face-padded integration box: `[a r, b r]` for `r ∈ I`, unit interval `[0, 1]` for `r ∉ I`. -/
def boxI {d : ℕ} (a b : Fin d → ℝ) (I : Finset (Fin d)) : Set (Fin d → ℝ) :=
  Set.univ.pi fun r => if r ∈ I then Set.Icc (a r) (b r) else Set.Icc (0 : ℝ) 1

/-- Anchored sub-box discrepancy `F_I^B(u)` for finite point set `P ⊆ B` minus Lebesgue. -/
noncomputable def boxDisc {d : ℕ} (a b : Fin d → ℝ) (P : Finset (Fin d → ℝ))
    (I : Finset (Fin d)) (u : Fin d → ℝ) : ℝ :=
  ((P.filter fun p => ∀ r ∈ I, p r ≤ u r).card : ℝ) -
    ∏ r : Fin d, if r ∈ I then u r - a r else b r - a r

lemma measurableSet_axisBox {d : ℕ} (a b : Fin d → ℝ) :
    MeasurableSet (axisBox a b) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Icc

lemma measurableSet_boxI {d : ℕ} (a b : Fin d → ℝ) (I : Finset (Fin d)) :
    MeasurableSet (boxI a b I) :=
  MeasurableSet.univ_pi fun r => by split_ifs <;> exact measurableSet_Icc

lemma isCompact_axisBox {d : ℕ} (a b : Fin d → ℝ) :
    IsCompact (axisBox a b) :=
  isCompact_univ_pi fun _ => isCompact_Icc

lemma isCompact_boxI {d : ℕ} (a b : Fin d → ℝ) (I : Finset (Fin d)) :
    IsCompact (boxI a b I) :=
  isCompact_univ_pi fun r => by split_ifs <;> exact isCompact_Icc

/-- Exact `d`-dimensional box integration by parts (eq. 5.19) for any coordinate-factorized
function `x ↦ ∏ r, φ r (x r)` against atomic minus Lebesgue signed measure on `axisBox a b`. -/
theorem boxSignedInt_prod {d : ℕ} (a b : Fin d → ℝ) (P : Finset (Fin d → ℝ))
    (φ φ' : Fin d → ℝ → ℝ)
    (hab : ∀ r, a r ≤ b r)
    (hP : ∀ p ∈ P, p ∈ axisBox a b)
    (hφ'_cont : ∀ r, ContinuousOn (φ' r) (Set.Icc (a r) (b r)))
    (hderiv : ∀ r, ∀ x ∈ Set.Icc (a r) (b r), HasDerivAt (φ r) (φ' r x) x) :
    (∑ p ∈ P, ∏ r : Fin d, φ r (p r)) - (∫ x in axisBox a b, ∏ r : Fin d, φ r (x r)) =
      ∑ I : Finset (Fin d), (-1 : ℝ) ^ I.card *
        ∫ u in boxI a b I,
          (∏ r : Fin d, if r ∈ I then φ' r (u r) else φ r (b r)) * boxDisc a b P I u := by
  have hunit_int : ∀ c : ℝ, (∫ _ in Set.Icc (0 : ℝ) 1, c) = c := fun c => by
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc,
      max_eq_left (by norm_num : (0 : ℝ) ≤ 1 - 0)]; ring
  -- Expand single point `p ∈ P`
  have hpt_expand : ∀ p ∈ P,
      (∏ r : Fin d, φ r (p r)) =
        ∑ I : Finset (Fin d), (-1 : ℝ) ^ I.card *
          ∫ u in boxI a b I,
            (∏ r : Fin d, if r ∈ I then φ' r (u r) else φ r (b r)) *
              (if ∀ r ∈ I, p r ≤ u r then (1 : ℝ) else 0) := by
    intro p hp
    have h1d : ∀ r : Fin d,
        φ r (p r) = φ r (b r) + -(∫ x in Set.Icc (a r) (b r), φ' r x * (if p r ≤ x then 1 else 0)) :=
      fun r => ftc_1d_point (a r) (b r) (p r) (φ r) (φ' r)
        (hP p hp r (Set.mem_univ r)) (hφ'_cont r) (hderiv r)
    calc ∏ r : Fin d, φ r (p r)
        = ∏ r : Fin d, (-(∫ x in Set.Icc (a r) (b r), φ' r x * (if p r ≤ x then (1 : ℝ) else 0)) +
            φ r (b r)) :=
          Finset.prod_congr rfl fun r _ => by rw [h1d r]; ring
      _ = ∑ I ∈ (Finset.univ : Finset (Fin d)).powerset,
            (∏ r ∈ I, -(∫ x in Set.Icc (a r) (b r), φ' r x * (if p r ≤ x then (1 : ℝ) else 0))) *
            (∏ r ∈ Finset.univ \ I, φ r (b r)) :=
          Finset.prod_add _ _ _
      _ = ∑ I : Finset (Fin d), (-1 : ℝ) ^ I.card *
            ∫ u in boxI a b I,
              (∏ r : Fin d, if r ∈ I then φ' r (u r) else φ r (b r)) *
                (if ∀ r ∈ I, p r ≤ u r then (1 : ℝ) else 0) := by
          rw [Finset.powerset_univ]
          refine Finset.sum_congr rfl fun I _ => ?_
          rw [Finset.prod_neg, mul_assoc]
          congr 1
          have hprod_split :
              (∏ r ∈ I, ∫ x in Set.Icc (a r) (b r), φ' r x * (if p r ≤ x then (1 : ℝ) else 0)) *
              (∏ r ∈ Finset.univ \ I, φ r (b r)) =
              ∏ r : Fin d, ∫ x in (if r ∈ I then Set.Icc (a r) (b r) else Set.Icc (0 : ℝ) 1),
                (if r ∈ I then φ' r x * (if p r ≤ x then (1 : ℝ) else 0) else φ r (b r)) := by
            rw [← Finset.prod_mul_prod_compl I]
            congr 1
            · refine Finset.prod_congr rfl fun r hr => by simp [hr]
            · refine Finset.prod_congr rfl fun r hr => ?_
              have hr' : r ∉ I := (Finset.mem_sdiff.mp hr).2
              simp [hr', hunit_int]
          rw [hprod_split, ← setIntegral_univ_pi_prod
            (fun r => if r ∈ I then Set.Icc (a r) (b r) else Set.Icc (0 : ℝ) 1)
            (fun r x => if r ∈ I then φ' r x * (if p r ≤ x then (1 : ℝ) else 0) else φ r (b r))
            (fun r => by split_ifs <;> exact measurableSet_Icc)]
          refine setIntegral_congr_fun (measurableSet_boxI a b I) fun u _ => ?_
          have hfac : ∀ r : Fin d,
              (if r ∈ I then φ' r (u r) * (if p r ≤ u r then (1 : ℝ) else 0) else φ r (b r)) =
              (if r ∈ I then φ' r (u r) else φ r (b r)) *
              (if r ∈ I then (if p r ≤ u r then (1 : ℝ) else 0) else 1) := by
            intro r; by_cases hr : r ∈ I <;> simp [hr]
          simp_rw [hfac, Finset.prod_mul_distrib]
          congr 1
          by_cases hall : ∀ r ∈ I, p r ≤ u r
          · rw [ite_eq_left_iff.mpr fun h => False.elim (h hall)]
            exact Finset.prod_eq_one fun r _ => by
              by_cases hr : r ∈ I
              · simp [hr, hall r hr]
              · simp [hr]
          · rw [ite_eq_right_iff.mpr fun h => False.elim (hall h)]
            push Not at hall
            rcases hall with ⟨r₀, hr₀I, hr₀lt⟩
            exact Finset.prod_eq_zero (Finset.mem_univ r₀) (by simp [hr₀I, not_le.mpr hr₀lt])
  -- Expand Lebesgue integral
  have hleb_expand :
      (∫ x in axisBox a b, ∏ r : Fin d, φ r (x r)) =
        ∑ I : Finset (Fin d), (-1 : ℝ) ^ I.card *
          ∫ u in boxI a b I,
            (∏ r : Fin d, if r ∈ I then φ' r (u r) else φ r (b r)) *
              (∏ r : Fin d, if r ∈ I then u r - a r else b r - a r) := by
    rw [axisBox, setIntegral_univ_pi_prod (fun r => Set.Icc (a r) (b r)) φ
      (fun _ => measurableSet_Icc)]
    have h1d : ∀ r : Fin d,
        (∫ x in Set.Icc (a r) (b r), φ r x) =
          -(∫ x in Set.Icc (a r) (b r), φ' r x * (x - a r)) + φ r (b r) * (b r - a r) :=
      fun r => by rw [ibp_1d_lebesgue (a r) (b r) (φ r) (φ' r) (hab r) (hφ'_cont r) (hderiv r)]; ring
    calc ∏ r : Fin d, ∫ x in Set.Icc (a r) (b r), φ r x
        = ∏ r : Fin d, (-(∫ x in Set.Icc (a r) (b r), φ' r x * (x - a r)) +
            φ r (b r) * (b r - a r)) := Finset.prod_congr rfl fun r _ => h1d r
      _ = ∑ I ∈ (Finset.univ : Finset (Fin d)).powerset,
            (∏ r ∈ I, -(∫ x in Set.Icc (a r) (b r), φ' r x * (x - a r))) *
            (∏ r ∈ Finset.univ \ I, (φ r (b r) * (b r - a r))) :=
          Finset.prod_add _ _ _
      _ = ∑ I : Finset (Fin d), (-1 : ℝ) ^ I.card *
            ∫ u in boxI a b I,
              (∏ r : Fin d, if r ∈ I then φ' r (u r) else φ r (b r)) *
                (∏ r : Fin d, if r ∈ I then u r - a r else b r - a r) := by
          rw [Finset.powerset_univ]
          refine Finset.sum_congr rfl fun I _ => ?_
          rw [Finset.prod_neg, mul_assoc]
          congr 1
          have hprod_split :
              (∏ r ∈ I, ∫ x in Set.Icc (a r) (b r), φ' r x * (x - a r)) *
              (∏ r ∈ Finset.univ \ I, (φ r (b r) * (b r - a r))) =
              ∏ r : Fin d, ∫ x in (if r ∈ I then Set.Icc (a r) (b r) else Set.Icc (0 : ℝ) 1),
                (if r ∈ I then φ' r x * (x - a r) else φ r (b r) * (b r - a r)) := by
            rw [← Finset.prod_mul_prod_compl I]
            congr 1
            · refine Finset.prod_congr rfl fun r hr => by simp [hr]
            · refine Finset.prod_congr rfl fun r hr => ?_
              have hr' : r ∉ I := (Finset.mem_sdiff.mp hr).2
              simp [hr', hunit_int]
          rw [hprod_split, ← setIntegral_univ_pi_prod
            (fun r => if r ∈ I then Set.Icc (a r) (b r) else Set.Icc (0 : ℝ) 1)
            (fun r x => if r ∈ I then φ' r x * (x - a r) else φ r (b r) * (b r - a r))
            (fun r => by split_ifs <;> exact measurableSet_Icc)]
          refine setIntegral_congr_fun (measurableSet_boxI a b I) fun u _ => ?_
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun r _ => by by_cases hr : r ∈ I <;> simp [hr]
  -- Combine atomic sum and Lebesgue integral
  have hint_prod : ∀ I : Finset (Fin d),
      IntegrableOn (fun u : Fin d → ℝ =>
        ∏ r : Fin d, if r ∈ I then φ' r (u r) else φ r (b r)) (boxI a b I) := by
    intro I
    have hcont : ContinuousOn (fun u : Fin d → ℝ =>
        ∏ r : Fin d, if r ∈ I then φ' r (u r) else φ r (b r)) (boxI a b I) := by
      refine continuousOn_finsetProd _ fun r _ => ?_
      by_cases hr : r ∈ I
      · simp only [hr, ↓reduceIte]
        exact (hφ'_cont r).comp (continuous_apply r).continuousOn fun u hu => by
          have := hu r (Set.mem_univ r); simpa [hr] using this
      · simp only [hr, ↓reduceIte]; exact continuousOn_const
    exact hcont.integrableOn_compact (isCompact_boxI a b I)
  have hint_p : ∀ (I : Finset (Fin d)) (p : Fin d → ℝ),
      IntegrableOn (fun u : Fin d → ℝ =>
        (∏ r : Fin d, if r ∈ I then φ' r (u r) else φ r (b r)) *
          (if ∀ r ∈ I, p r ≤ u r then (1 : ℝ) else 0)) (boxI a b I) := by
    intro I p
    let S : Set (Fin d → ℝ) := { u : Fin d → ℝ | ∀ r ∈ I, p r ≤ u r }
    have hS : MeasurableSet S := by
      have : S = ⋂ r ∈ I, { u : Fin d → ℝ | p r ≤ u r } := by ext u; simp [S]
      rw [this]
      exact MeasurableSet.biInter I.countable_toSet fun r _ =>
        measurableSet_le measurable_const (measurable_pi_apply r)
    have heq : (fun u : Fin d → ℝ =>
        (∏ r : Fin d, if r ∈ I then φ' r (u r) else φ r (b r)) *
          (if ∀ r ∈ I, p r ≤ u r then (1 : ℝ) else 0)) =
        S.indicator (fun u => ∏ r : Fin d, if r ∈ I then φ' r (u r) else φ r (b r)) := by
      ext u
      by_cases hu : ∀ r ∈ I, p r ≤ u r
      · rw [ite_eq_left_iff.mpr (fun h => False.elim (h hu)), mul_one,
          Set.indicator_of_mem (show u ∈ S from hu)]
      · rw [ite_eq_right_iff.mpr (fun h => False.elim (hu h)), mul_zero,
          Set.indicator_of_notMem (show u ∉ S from hu)]
    rw [heq]
    exact (hint_prod I).indicator hS
  have hint_leb : ∀ I : Finset (Fin d),
      IntegrableOn (fun u : Fin d → ℝ =>
        (∏ r : Fin d, if r ∈ I then φ' r (u r) else φ r (b r)) *
          (∏ r : Fin d, if r ∈ I then u r - a r else b r - a r)) (boxI a b I) := by
    intro I
    have hcont : ContinuousOn (fun u : Fin d → ℝ =>
        (∏ r : Fin d, if r ∈ I then φ' r (u r) else φ r (b r)) *
          (∏ r : Fin d, if r ∈ I then u r - a r else b r - a r)) (boxI a b I) := by
      refine (continuousOn_finsetProd _ fun r _ => ?_).mul
        (continuousOn_finsetProd _ fun r _ => ?_)
      · by_cases hr : r ∈ I
        · simp only [hr, ↓reduceIte]
          exact (hφ'_cont r).comp (continuous_apply r).continuousOn fun u hu => by
            have := hu r (Set.mem_univ r); simpa [hr] using this
        · simp only [hr, ↓reduceIte]; exact continuousOn_const
      · by_cases hr : r ∈ I
        · simp only [hr, ↓reduceIte]
          exact ((continuous_apply r).sub continuous_const).continuousOn
        · simp only [hr, ↓reduceIte]; exact continuousOn_const
    exact hcont.integrableOn_compact (isCompact_boxI a b I)
  rw [Finset.sum_congr rfl hpt_expand, Finset.sum_comm, hleb_expand, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [← Finset.mul_sum, ← mul_sub]
  congr 1
  rw [← integral_finsetSum P (fun p _ => hint_p I p),
    ← integral_sub (integrable_finsetSum P fun p _ => hint_p I p) (hint_leb I)]
  refine setIntegral_congr_fun (measurableSet_boxI a b I) fun u _ => ?_
  rw [← Finset.mul_sum, ← mul_sub]
  congr 1
  unfold boxDisc
  congr 1
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun p _ => by by_cases h : ∀ r ∈ I, p r ≤ u r <;> simp [h]

/-! ### 1D Gaussian kernel and its derivatives, and double box IBP (eq. 5.20) -/

/-- 1D Gaussian kernel `g_t(u, v) = exp(-π t (u - v)^2)`. -/
noncomputable def gauss1D (t u v : ℝ) : ℝ :=
  Real.exp (-Real.pi * t * (u - v) ^ 2)

/-- `∂_u g_t(u, v) = -2π t (u - v) exp(-π t (u - v)^2)`. -/
noncomputable def gauss1D_dx (t u v : ℝ) : ℝ :=
  -2 * Real.pi * t * (u - v) * Real.exp (-Real.pi * t * (u - v) ^ 2)

/-- `∂_v g_t(u, v) = 2π t (u - v) exp(-π t (u - v)^2)`. -/
noncomputable def gauss1D_dy (t u v : ℝ) : ℝ :=
  2 * Real.pi * t * (u - v) * Real.exp (-Real.pi * t * (u - v) ^ 2)

/-- `∂_u ∂_v g_t(u, v) = (2π t - 4π^2 t^2 (u - v)^2) exp(-π t (u - v)^2)`. -/
noncomputable def gauss1D_dxdy (t u v : ℝ) : ℝ :=
  (2 * Real.pi * t - 4 * Real.pi ^ 2 * t ^ 2 * (u - v) ^ 2) *
    Real.exp (-Real.pi * t * (u - v) ^ 2)

/-- Coordinate-factorized `d`-dimensional Gaussian kernel `∏ r, g_t(x r, y r)`. -/
noncomputable def gaussProd {d : ℕ} (t : ℝ) (x y : Fin d → ℝ) : ℝ :=
  ∏ r : Fin d, gauss1D t (x r) (y r)

lemma gaussProd_eq_exp_norm_sq {d : ℕ} (t : ℝ) (x y : Fin d → ℝ) :
    gaussProd t x y =
      Real.exp (-Real.pi * t *
        ‖(EuclideanSpace.equiv (Fin d) ℝ).symm x - (EuclideanSpace.equiv (Fin d) ℝ).symm y‖ ^ 2) := by
  unfold gaussProd gauss1D
  rw [← Real.exp_sum, ← Finset.mul_sum]
  congr 2
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun r _ => ?_
  change (x r - y r) ^ 2 = |x r - y r| ^ 2
  exact (sq_abs _).symm

lemma hasDerivAt_gauss1D_dx (t u v : ℝ) :
    HasDerivAt (fun x => gauss1D t x v) (gauss1D_dx t u v) u := by
  unfold gauss1D gauss1D_dx
  have h1 : HasDerivAt (fun x : ℝ => x - v) 1 u := (hasDerivAt_id u).sub_const v
  have h2 : HasDerivAt (fun x : ℝ => (x - v) ^ 2) (2 * (u - v)) u := by
    convert h1.pow 2 using 1; ring
  have h3 : HasDerivAt (fun x : ℝ => -Real.pi * t * (x - v) ^ 2)
      (-Real.pi * t * (2 * (u - v))) u := h2.const_mul (-Real.pi * t)
  convert h3.exp using 1; ring

lemma hasDerivAt_gauss1D_dy (t u v : ℝ) :
    HasDerivAt (fun y => gauss1D t u y) (gauss1D_dy t u v) v := by
  unfold gauss1D gauss1D_dy
  have h1 : HasDerivAt (fun y : ℝ => u - y) (-1) v := by
    convert (hasDerivAt_const v u).sub (hasDerivAt_id v) using 1
    · ext y; simp
    · ring
  have h2 : HasDerivAt (fun y : ℝ => (u - y) ^ 2) (2 * (u - v) * (-1)) v := by
    convert h1.pow 2 using 1; ring
  have h3 : HasDerivAt (fun y : ℝ => -Real.pi * t * (u - y) ^ 2)
      (-Real.pi * t * (2 * (u - v) * (-1))) v := h2.const_mul (-Real.pi * t)
  convert h3.exp using 1; ring

lemma hasDerivAt_gauss1D_dxdy (t u v : ℝ) :
    HasDerivAt (fun x => gauss1D_dy t x v) (gauss1D_dxdy t u v) u := by
  unfold gauss1D_dy gauss1D_dxdy
  have hlin : HasDerivAt (fun x : ℝ => 2 * Real.pi * t * (x - v)) (2 * Real.pi * t) u := by
    simpa using ((hasDerivAt_id u).sub_const v).const_mul (2 * Real.pi * t)
  have hexp : HasDerivAt (fun x : ℝ => Real.exp (-Real.pi * t * (x - v) ^ 2))
      (gauss1D_dx t u v) u := hasDerivAt_gauss1D_dx t u v
  convert hlin.mul hexp using 1
  unfold gauss1D_dx; ring

/-- Coordinate kernel factor for double box IBP (eq. 5.20). -/
noncomputable def gaussKern1D {d : ℕ} (t : ℝ) (b b' : Fin d → ℝ)
    (I J : Finset (Fin d)) (r : Fin d) (u v : ℝ) : ℝ :=
  if r ∈ I then
    if r ∈ J then gauss1D_dxdy t u v else gauss1D_dx t u (b' r)
  else
    if r ∈ J then gauss1D_dy t (b r) v else gauss1D t (b r) (b' r)

/-- Bilinear Gaussian interaction energy between two atomic-minus-Lebesgue box signed measures. -/
noncomputable def boxGaussEnergy {d : ℕ} (a b a' b' : Fin d → ℝ)
    (P P' : Finset (Fin d → ℝ)) (t : ℝ) : ℝ :=
  (∑ p ∈ P, ((∑ q ∈ P', gaussProd t p q) - ∫ y in axisBox a' b', gaussProd t p y)) -
    ∫ x in axisBox a b, ((∑ q ∈ P', gaussProd t x q) - ∫ y in axisBox a' b', gaussProd t x y)

set_option maxHeartbeats 600000 in
/-- Exact `2d`-variable double box integration by parts for the Gaussian kernel (eq. 5.20). -/
theorem double_box_ibp_gaussian {d : ℕ} (a b a' b' : Fin d → ℝ)
    (P P' : Finset (Fin d → ℝ)) (t : ℝ)
    (hab : ∀ r, a r ≤ b r) (hab' : ∀ r, a' r ≤ b' r)
    (hP : ∀ p ∈ P, p ∈ axisBox a b) (hP' : ∀ q ∈ P', q ∈ axisBox a' b') :
    boxGaussEnergy a b a' b' P P' t =
      ∑ I : Finset (Fin d), ∑ J : Finset (Fin d), (-1 : ℝ) ^ (I.card + J.card) *
        ∫ u in boxI a b I, ∫ v in boxI a' b' J,
          (∏ r : Fin d, gaussKern1D t b b' I J r (u r) (v r)) *
            boxDisc a b P I u * boxDisc a' b' P' J v := by
  -- Step 1: Apply 1-variable `boxSignedInt_prod` in `y` for each fixed `x`
  have hinner : ∀ x : Fin d → ℝ,
      ((∑ q ∈ P', gaussProd t x q) - ∫ y in axisBox a' b', gaussProd t x y) =
      ∑ J : Finset (Fin d), (-1 : ℝ) ^ J.card *
        ∫ v in boxI a' b' J,
          (∏ r : Fin d, if r ∈ J then gauss1D_dy t (x r) (v r) else gauss1D t (x r) (b' r)) *
            boxDisc a' b' P' J v := by
    intro x
    exact boxSignedInt_prod a' b' P'
      (fun r y => gauss1D t (x r) y) (fun r y => gauss1D_dy t (x r) y)
      hab' hP'
      (fun r => (by unfold gauss1D_dy; fun_prop : Continuous fun y => gauss1D_dy t (x r) y).continuousOn)
      (fun r y _ => hasDerivAt_gauss1D_dy t (x r) y)
  unfold boxGaussEnergy
  simp_rw [hinner]
  -- Continuity and integrability helpers for Fubini over `axisBox a b × boxI a' b' J`
  have hdisc_meas : ∀ (aa bb : Fin d → ℝ) (PP : Finset (Fin d → ℝ)) (K : Finset (Fin d)),
      Measurable (boxDisc aa bb PP K) := by
    intro aa bb PP K
    unfold boxDisc
    have h1 : Measurable (fun u : Fin d → ℝ => ((PP.filter fun p => ∀ r ∈ K, p r ≤ u r).card : ℝ)) := by
      have heq : (fun u : Fin d → ℝ => ((PP.filter fun p => ∀ r ∈ K, p r ≤ u r).card : ℝ)) =
          fun u => ∑ p ∈ PP, if ∀ r ∈ K, p r ≤ u r then (1 : ℝ) else 0 := by
        ext u; rw [Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun p _ => by by_cases h : ∀ r ∈ K, p r ≤ u r <;> simp [h]
      rw [heq]
      refine Finset.measurable_sum PP fun p _ => ?_
      have hS : MeasurableSet { u : Fin d → ℝ | ∀ r ∈ K, p r ≤ u r } := by
        have : { u : Fin d → ℝ | ∀ r ∈ K, p r ≤ u r } = ⋂ r ∈ K, { u : Fin d → ℝ | p r ≤ u r } := by
          ext u; simp
        rw [this]
        exact MeasurableSet.biInter K.countable_toSet fun r _ =>
          measurableSet_le measurable_const (measurable_pi_apply r)
      exact measurable_const.ite hS measurable_const
    have h2 : Measurable (fun u : Fin d → ℝ => ∏ r : Fin d, if r ∈ K then u r - aa r else bb r - aa r) :=
      Finset.measurable_prod _ fun r _ => by
        by_cases hr : r ∈ K
        · simp only [hr, ↓reduceIte]; exact (measurable_pi_apply r).sub measurable_const
        · simp only [hr, ↓reduceIte]; exact measurable_const
    exact h1.sub h2
  have hdisc_bdd : ∀ (aa bb : Fin d → ℝ) (PP : Finset (Fin d → ℝ)) (K : Finset (Fin d)),
      (∀ r, aa r ≤ bb r) →
      ∃ M : ℝ, 0 ≤ M ∧ ∀ u ∈ boxI aa bb K, |boxDisc aa bb PP K u| ≤ M := by
    intro aa bb PP K hab_loc
    refine ⟨(PP.card : ℝ) + ∏ r : Fin d, (bb r - aa r), by
      have : 0 ≤ ∏ r : Fin d, (bb r - aa r) := Finset.prod_nonneg fun r _ => sub_nonneg.mpr (hab_loc r)
      positivity, fun u hu => ?_⟩
    unfold boxDisc
    have h1 : ((PP.filter fun p => ∀ r ∈ K, p r ≤ u r).card : ℝ) ≤ (PP.card : ℝ) := by
      exact_mod_cast Finset.card_filter_le _ _
    have h2_nn : 0 ≤ ∏ r : Fin d, if r ∈ K then u r - aa r else bb r - aa r := by
      refine Finset.prod_nonneg fun r _ => ?_
      by_cases hr : r ∈ K
      · simp only [hr, ↓reduceIte]
        have := hu r (Set.mem_univ r); simp only [hr, ↓reduceIte, Set.mem_Icc] at this; linarith
      · simp only [hr, ↓reduceIte]; linarith [hab_loc r]
    have h2_le : (∏ r : Fin d, if r ∈ K then u r - aa r else bb r - aa r) ≤
        ∏ r : Fin d, (bb r - aa r) := by
      refine Finset.prod_le_prod₀ (fun r _ => ?_) (fun r _ => ?_)
      · by_cases hr : r ∈ K
        · simp only [hr, ↓reduceIte]
          have := hu r (Set.mem_univ r); simp only [hr, ↓reduceIte, Set.mem_Icc] at this; linarith
        · simp only [hr, ↓reduceIte]; linarith [hab_loc r]
      · by_cases hr : r ∈ K
        · simp only [hr, ↓reduceIte]
          have := hu r (Set.mem_univ r); simp only [hr, ↓reduceIte, Set.mem_Icc] at this; linarith
        · simp only [hr, ↓reduceIte]; exact le_rfl
    rw [abs_le]; constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (PP.filter fun p => ∀ r ∈ K, p r ≤ u r).card]
  let fJ : Finset (Fin d) → (Fin d → ℝ) → (Fin d → ℝ) → ℝ := fun J x v =>
    (∏ r : Fin d, if r ∈ J then gauss1D_dy t (x r) (v r) else gauss1D t (x r) (b' r)) *
      boxDisc a' b' P' J v
  have hprod_int_J : ∀ J : Finset (Fin d),
      Integrable (Function.uncurry (fJ J))
        ((volume.restrict (axisBox a b)).prod (volume.restrict (boxI a' b' J))) := by
    intro J
    have : IsFiniteMeasure (volume.restrict (axisBox a b)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact (isCompact_axisBox a b).measure_lt_top⟩
    have : IsFiniteMeasure (volume.restrict (boxI a' b' J)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact (isCompact_boxI a' b' J).measure_lt_top⟩
    have hcont_k : Continuous (fun p : (Fin d → ℝ) × (Fin d → ℝ) =>
        ∏ r : Fin d, if r ∈ J then gauss1D_dy t (p.1 r) (p.2 r) else gauss1D t (p.1 r) (b' r)) := by
      refine continuous_finsetProd _ fun r _ => ?_
      by_cases hr : r ∈ J
      · simp only [hr, ↓reduceIte]; unfold gauss1D_dy; fun_prop
      · simp only [hr, ↓reduceIte]; unfold gauss1D; fun_prop
    rcases ((isCompact_axisBox a b).prod (isCompact_boxI a' b' J)).exists_bound_of_continuousOn
      hcont_k.continuousOn with ⟨Mk, hMk⟩
    rcases hdisc_bdd a' b' P' J hab' with ⟨Md, hMd_nn, hMd⟩
    have hmeas : Measurable (Function.uncurry (fJ J)) :=
      hcont_k.measurable.mul ((hdisc_meas a' b' P' J).comp measurable_snd)
    refine Integrable.mono' (integrable_const (max Mk 0 * Md)) hmeas.aestronglyMeasurable ?_
    have hae : ∀ᵐ p ∂((volume.restrict (axisBox a b)).prod (volume.restrict (boxI a' b' J))),
        p ∈ axisBox a b ×ˢ boxI a' b' J := by
      rw [Measure.prod_restrict]
      exact ae_restrict_mem ((measurableSet_axisBox a b).prod (measurableSet_boxI a' b' J))
    filter_upwards [hae] with p hp
    change ‖(∏ r : Fin d, if r ∈ J then gauss1D_dy t (p.1 r) (p.2 r) else gauss1D t (p.1 r) (b' r)) *
      boxDisc a' b' P' J p.2‖ ≤ max Mk 0 * Md
    rw [norm_mul, Real.norm_eq_abs]
    have h1 : ‖∏ r : Fin d, if r ∈ J then gauss1D_dy t (p.1 r) (p.2 r) else gauss1D t (p.1 r) (b' r)‖ ≤ max Mk 0 :=
      (hMk p hp).trans (le_max_left _ _)
    have h2 : |boxDisc a' b' P' J p.2| ≤ Md := hMd p.2 hp.2
    exact mul_le_mul h1 h2 (abs_nonneg _) (le_max_right _ _)
  have hint_x : ∀ J : Finset (Fin d),
      IntegrableOn (fun x : Fin d → ℝ => (-1 : ℝ) ^ J.card *
        ∫ v in boxI a' b' J, fJ J x v) (axisBox a b) := fun J =>
    (hprod_int_J J).integral_prod_left.const_mul _
  -- Commute outer sum and integral with `∑ J` and `∫ v in boxI a' b' J`
  rw [Finset.sum_comm, integral_finsetSum _ (fun J _ => hint_x J), ← Finset.sum_sub_distrib]
  have houter : ∀ J : Finset (Fin d),
      ((∑ p ∈ P, (-1 : ℝ) ^ J.card * ∫ v in boxI a' b' J, fJ J p v) -
       (∫ x in axisBox a b, (-1 : ℝ) ^ J.card * ∫ v in boxI a' b' J, fJ J x v)) =
      ∑ I : Finset (Fin d), (-1 : ℝ) ^ (I.card + J.card) *
        ∫ u in boxI a b I, ∫ v in boxI a' b' J,
          (∏ r : Fin d, gaussKern1D t b b' I J r (u r) (v r)) *
            boxDisc a b P I u * boxDisc a' b' P' J v := by
    intro J
    rw [← Finset.mul_sum, integral_const_mul, ← mul_sub]
    have hint_p_v : ∀ p ∈ P, IntegrableOn (fun v : Fin d → ℝ => fJ J p v) (boxI a' b' J) := by
      intro p _
      have : IsFiniteMeasure (volume.restrict (boxI a' b' J)) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact (isCompact_boxI a' b' J).measure_lt_top⟩
      have hcont_k : Continuous (fun v : Fin d → ℝ =>
          ∏ r : Fin d, if r ∈ J then gauss1D_dy t (p r) (v r) else gauss1D t (p r) (b' r)) := by
        refine continuous_finsetProd _ fun r _ => ?_
        by_cases hr : r ∈ J
        · simp only [hr, ↓reduceIte]; unfold gauss1D_dy; fun_prop
        · simp only [hr, ↓reduceIte]; exact continuous_const
      rcases (isCompact_boxI a' b' J).exists_bound_of_continuousOn hcont_k.continuousOn with ⟨Mk, hMk⟩
      rcases hdisc_bdd a' b' P' J hab' with ⟨Md, hMd_nn, hMd⟩
      refine Integrable.mono' (integrable_const (max Mk 0 * Md))
        (hcont_k.measurable.mul (hdisc_meas a' b' P' J)).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem (measurableSet_boxI a' b' J)] with v hv
      change ‖(∏ r : Fin d, if r ∈ J then gauss1D_dy t (p r) (v r) else gauss1D t (p r) (b' r)) *
        boxDisc a' b' P' J v‖ ≤ max Mk 0 * Md
      rw [norm_mul, Real.norm_eq_abs]
      exact mul_le_mul ((hMk v hv).trans (le_max_left _ _)) (hMd v hv) (abs_nonneg _) (le_max_right _ _)
    have hint_swap_J : IntegrableOn (fun y : Fin d → ℝ => ∫ x in axisBox a b, fJ J x y) (boxI a' b' J) :=
      (hprod_int_J J).integral_prod_right
    rw [← integral_finsetSum P hint_p_v,
      integral_integral_swap (hprod_int_J J),
      ← integral_sub (integrable_finsetSum P hint_p_v) hint_swap_J]
    -- Apply `boxSignedInt_prod` in `x` inside `∫ v in boxI a' b' J`
    let fIJ : Finset (Fin d) → (Fin d → ℝ) → (Fin d → ℝ) → ℝ := fun I u v =>
      (∏ r : Fin d, gaussKern1D t b b' I J r (u r) (v r)) *
        boxDisc a b P I u * boxDisc a' b' P' J v
    have hpt_v : ∀ v : Fin d → ℝ,
        ((∑ p ∈ P, fJ J p v) - (∫ x in axisBox a b, fJ J x v)) =
        ∑ I : Finset (Fin d), (-1 : ℝ) ^ I.card *
          ∫ u in boxI a b I, fIJ I u v := by
      intro v
      dsimp only [fJ, fIJ]
      rw [← Finset.sum_mul, integral_mul_const, ← sub_mul]
      have hibp_x := boxSignedInt_prod a b P
        (fun r x => if r ∈ J then gauss1D_dy t x (v r) else gauss1D t x (b' r))
        (fun r x => if r ∈ J then gauss1D_dxdy t x (v r) else gauss1D_dx t x (b' r))
        hab hP
        (fun r => by
          by_cases hr : r ∈ J
          · simp only [hr, ↓reduceIte]; exact (by unfold gauss1D_dxdy; fun_prop : Continuous fun x => gauss1D_dxdy t x (v r)).continuousOn
          · simp only [hr, ↓reduceIte]; exact (by unfold gauss1D_dx; fun_prop : Continuous fun x => gauss1D_dx t x (b' r)).continuousOn)
        (fun r x _ => by
          by_cases hr : r ∈ J
          · simp only [hr, ↓reduceIte]; exact hasDerivAt_gauss1D_dxdy t x (v r)
          · simp only [hr, ↓reduceIte]; exact hasDerivAt_gauss1D_dx t x (b' r))
      rw [hibp_x, Finset.sum_mul]
      refine Finset.sum_congr rfl fun I _ => ?_
      rw [mul_assoc, ← integral_mul_const]
      congr 1
    simp_rw [hpt_v]
    -- Swap `∫ v in boxI a' b' J` past `∑ I` and `∫ u in boxI a b I`
    have hprod_IJ : ∀ I : Finset (Fin d),
        Integrable (Function.uncurry (fIJ I))
          ((volume.restrict (boxI a b I)).prod (volume.restrict (boxI a' b' J))) := by
      intro I
      have : IsFiniteMeasure (volume.restrict (boxI a b I)) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact (isCompact_boxI a b I).measure_lt_top⟩
      have : IsFiniteMeasure (volume.restrict (boxI a' b' J)) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact (isCompact_boxI a' b' J).measure_lt_top⟩
      have hcont_k : Continuous (fun p : (Fin d → ℝ) × (Fin d → ℝ) =>
          ∏ r : Fin d, gaussKern1D t b b' I J r (p.1 r) (p.2 r)) := by
        refine continuous_finsetProd _ fun r _ => ?_
        unfold gaussKern1D
        by_cases hi : r ∈ I <;> by_cases hj : r ∈ J <;> simp only [hi, hj, ↓reduceIte]
        · unfold gauss1D_dxdy; fun_prop
        · unfold gauss1D_dx; fun_prop
        · unfold gauss1D_dy; fun_prop
        · exact continuous_const
      rcases ((isCompact_boxI a b I).prod (isCompact_boxI a' b' J)).exists_bound_of_continuousOn
        hcont_k.continuousOn with ⟨Mk, hMk⟩
      rcases hdisc_bdd a b P I hab with ⟨Md1, _, hMd1⟩
      rcases hdisc_bdd a' b' P' J hab' with ⟨Md2, _, hMd2⟩
      have hmeas : Measurable (Function.uncurry (fIJ I)) :=
        (hcont_k.measurable.mul ((hdisc_meas a b P I).comp measurable_fst)).mul
          ((hdisc_meas a' b' P' J).comp measurable_snd)
      refine Integrable.mono' (integrable_const (max Mk 0 * Md1 * Md2)) hmeas.aestronglyMeasurable ?_
      have hae : ∀ᵐ p ∂((volume.restrict (boxI a b I)).prod (volume.restrict (boxI a' b' J))),
          p ∈ boxI a b I ×ˢ boxI a' b' J := by
        rw [Measure.prod_restrict]
        exact ae_restrict_mem ((measurableSet_boxI a b I).prod (measurableSet_boxI a' b' J))
      filter_upwards [hae] with p hp
      change ‖(∏ r : Fin d, gaussKern1D t b b' I J r (p.1 r) (p.2 r)) *
        boxDisc a b P I p.1 * boxDisc a' b' P' J p.2‖ ≤ max Mk 0 * Md1 * Md2
      rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      have h1 : ‖∏ r : Fin d, gaussKern1D t b b' I J r (p.1 r) (p.2 r)‖ ≤ max Mk 0 :=
        (hMk p hp).trans (le_max_left _ _)
      have h12 : ‖∏ r : Fin d, gaussKern1D t b b' I J r (p.1 r) (p.2 r)‖ * |boxDisc a b P I p.1| ≤
          max Mk 0 * Md1 :=
        mul_le_mul h1 (hMd1 p.1 hp.1) (abs_nonneg _) (le_max_right _ _)
      exact mul_le_mul h12 (hMd2 p.2 hp.2) (abs_nonneg _)
        (mul_nonneg (le_max_right _ _) (by linarith [abs_nonneg (boxDisc a b P I p.1), hMd1 p.1 hp.1]))
    have hint_swap_IJ : ∀ I : Finset (Fin d),
        IntegrableOn (fun v : Fin d → ℝ => (-1 : ℝ) ^ I.card * ∫ u in boxI a b I, fIJ I u v) (boxI a' b' J) :=
      fun I => (hprod_IJ I).integral_prod_right.const_mul _
    rw [integral_finsetSum _ (fun I _ => hint_swap_IJ I), Finset.mul_sum]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [integral_const_mul, ← mul_assoc, ← pow_add, add_comm J.card I.card]
    congr 1
    exact (integral_integral_swap (hprod_IJ I)).symm
  rw [Finset.sum_congr rfl fun J _ => houter J]
  exact Finset.sum_comm

/-! ### Deterministic double-box IBP bounds (Lemma 5.4 analytic engine) -/

/-- Very-low-frequency deterministic bound (`0 < t ≤ L^{-2}`):
if `P ⊆ [0, L]^d` has exact cardinality `L^d` (so `boxDisc` vanishes for `I = ∅`) and
`|boxDisc 0 L P I u| ≤ M` on `boxI 0 L I`, then
`|boxGaussEnergy 0 L 0 L P P t| ≤ (4^d * (2π + 4π^2)^d) * M^2 * (t * L^2)`. -/
theorem boxGaussEnergy_very_low_freq_bound {d : ℕ} (L t M : ℝ) (P : Finset (Fin d → ℝ))
    (hL : 0 < L) (ht : 0 < t) (htL : t * L ^ 2 ≤ 1)
    (hP : ∀ p ∈ P, p ∈ axisBox (fun _ => (0 : ℝ)) (fun _ => L))
    (hcard : (P.card : ℝ) = L ^ d)
    (hM_nn : 0 ≤ M)
    (hM : ∀ (I : Finset (Fin d)), I.Nonempty → ∀ u ∈ boxI (fun _ => (0 : ℝ)) (fun _ => L) I,
      |boxDisc (fun _ => (0 : ℝ)) (fun _ => L) P I u| ≤ M) :
    |boxGaussEnergy (fun _ => (0 : ℝ)) (fun _ => L) (fun _ => (0 : ℝ)) (fun _ => L) P P t| ≤
      (4 : ℝ) ^ d * (2 * Real.pi + 4 * Real.pi ^ 2) ^ d * M ^ 2 * (t * L ^ 2) := by
  let a0 : Fin d → ℝ := fun _ => 0
  let bL : Fin d → ℝ := fun _ => L
  rw [double_box_ibp_gaussian a0 bL a0 bL P P t (fun _ => hL.le) (fun _ => hL.le) hP hP]
  have hdisc_empty : ∀ u : Fin d → ℝ, boxDisc a0 bL P ∅ u = 0 := by
    intro u
    simp [boxDisc, a0, bL, hcard]
  let K : ℝ := 2 * Real.pi + 4 * Real.pi ^ 2
  have hK_ge1 : 1 ≤ K := by
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    dsimp [K]; nlinarith
  have hK_pos : 0 < K := by linarith
  have hterm : ∀ I J : Finset (Fin d),
      |(-1 : ℝ) ^ (I.card + J.card) *
        ∫ u in boxI a0 bL I, ∫ v in boxI a0 bL J,
          (∏ r : Fin d, gaussKern1D t bL bL I J r (u r) (v r)) *
            boxDisc a0 bL P I u * boxDisc a0 bL P J v| ≤
      K ^ d * M ^ 2 * (t * L ^ 2) := by
    intro I J
    by_cases hIe : I = ∅
    · subst hIe
      simp only [hdisc_empty, mul_zero, zero_mul, integral_zero, abs_zero]
      positivity
    by_cases hJe : J = ∅
    · subst hJe
      simp only [hdisc_empty, mul_zero, integral_zero, abs_zero]
      positivity
    have hIne : I.Nonempty := Finset.nonempty_iff_ne_empty.mpr hIe
    have hJne : J.Nonempty := Finset.nonempty_iff_ne_empty.mpr hJe
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    -- Factorized 1D upper bound on `|gaussKern1D t bL bL I J r (u r) (v r)|`
    let g1d : Fin d → ℝ → ℝ → ℝ := fun r u v =>
      |gaussKern1D t bL bL I J r u v|
    have hpt_le : ∀ u ∈ boxI a0 bL I, ∀ v ∈ boxI a0 bL J,
        ‖(∏ r : Fin d, gaussKern1D t bL bL I J r (u r) (v r)) *
          boxDisc a0 bL P I u * boxDisc a0 bL P J v‖ ≤
        M ^ 2 * ∏ r : Fin d, g1d r (u r) (v r) := by
      intro u hu v hv
      rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
        Finset.abs_prod]
      have h1 := hM I hIne u hu
      have h2 := hM J hJne v hv
      have hprod_nn : 0 ≤ ∏ r : Fin d, g1d r (u r) (v r) :=
        Finset.prod_nonneg fun r _ => abs_nonneg _
      calc (∏ r : Fin d, g1d r (u r) (v r)) * |boxDisc a0 bL P I u| * |boxDisc a0 bL P J v|
          ≤ (∏ r : Fin d, g1d r (u r) (v r)) * M * M := by
            have h12 : (∏ r : Fin d, g1d r (u r) (v r)) * |boxDisc a0 bL P I u| ≤
                (∏ r : Fin d, g1d r (u r) (v r)) * M :=
              mul_le_mul_of_nonneg_left h1 hprod_nn
            exact mul_le_mul h12 h2 (abs_nonneg _) (mul_nonneg hprod_nn hM_nn)
        _ = M ^ 2 * ∏ r : Fin d, g1d r (u r) (v r) := by ring
    -- Bound the iterated integral by `M^2 * ∏ r, ∬ |gaussKern1D|`
    have hcont_g : Continuous (fun p : (Fin d → ℝ) × (Fin d → ℝ) =>
        ∏ r : Fin d, g1d r (p.1 r) (p.2 r)) := by
      refine continuous_finsetProd _ fun r _ => ?_
      dsimp [g1d]; unfold gaussKern1D
      by_cases hi : r ∈ I <;> by_cases hj : r ∈ J <;> simp only [hi, hj, ↓reduceIte]
      · unfold gauss1D_dxdy; fun_prop
      · unfold gauss1D_dx; fun_prop
      · unfold gauss1D_dy; fun_prop
      · exact continuous_const
    have hint_outer : IntegrableOn (fun u : Fin d → ℝ =>
        M ^ 2 * ∫ v in boxI a0 bL J, ∏ r : Fin d, g1d r (u r) (v r)) (boxI a0 bL I) := by
      have : IsFiniteMeasure (volume.restrict (boxI a0 bL I)) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact (isCompact_boxI a0 bL I).measure_lt_top⟩
      have : IsFiniteMeasure (volume.restrict (boxI a0 bL J)) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact (isCompact_boxI a0 bL J).measure_lt_top⟩
      have hint_prod : Integrable (fun p : (Fin d → ℝ) × (Fin d → ℝ) =>
          ∏ r : Fin d, g1d r (p.1 r) (p.2 r))
          ((volume.restrict (boxI a0 bL I)).prod (volume.restrict (boxI a0 bL J))) := by
        rcases ((isCompact_boxI a0 bL I).prod (isCompact_boxI a0 bL J)).exists_bound_of_continuousOn
          hcont_g.continuousOn with ⟨C, hC⟩
        refine Integrable.mono' (integrable_const (max C 0)) hcont_g.measurable.aestronglyMeasurable ?_
        rw [Measure.prod_restrict]
        filter_upwards [ae_restrict_mem ((measurableSet_boxI a0 bL I).prod (measurableSet_boxI a0 bL J))] with p hp
        exact (hC p hp).trans (le_max_left _ _)
      exact hint_prod.integral_prod_left.const_mul _
    have hnorm_le : |∫ u in boxI a0 bL I, ∫ v in boxI a0 bL J,
        (∏ r : Fin d, gaussKern1D t bL bL I J r (u r) (v r)) *
          boxDisc a0 bL P I u * boxDisc a0 bL P J v| ≤
        M ^ 2 * ∫ u in boxI a0 bL I, ∫ v in boxI a0 bL J, ∏ r : Fin d, g1d r (u r) (v r) := by
      rw [← Real.norm_eq_abs, ← integral_const_mul]
      refine (norm_integral_le_integral_norm _).trans ?_
      refine setIntegral_mono_on ?_ hint_outer (measurableSet_boxI a0 bL I) fun u hu => ?_
      · -- Integrability of `u ↦ ‖∫ v in boxI a0 bL J, ...‖`
        have h1 : IntegrableOn (fun u : Fin d → ℝ =>
            ∫ v in boxI a0 bL J,
              (∏ r : Fin d, gaussKern1D t bL bL I J r (u r) (v r)) *
                boxDisc a0 bL P I u * boxDisc a0 bL P J v) (boxI a0 bL I) := by
          refine Integrable.mono' hint_outer ?_ ?_
          · -- Measurability via `integral_prod_left` / boundedness
            have hmeas_int : Measurable (fun u : Fin d → ℝ =>
                ∫ v in boxI a0 bL J,
                  (∏ r : Fin d, gaussKern1D t bL bL I J r (u r) (v r)) *
                    boxDisc a0 bL P I u * boxDisc a0 bL P J v) := by
              have hmeas_g : Measurable (fun p : (Fin d → ℝ) × (Fin d → ℝ) =>
                  (∏ r : Fin d, gaussKern1D t bL bL I J r (p.1 r) (p.2 r)) *
                    boxDisc a0 bL P I p.1 * boxDisc a0 bL P J p.2) := by
                have hck : Continuous (fun p : (Fin d → ℝ) × (Fin d → ℝ) =>
                    ∏ r : Fin d, gaussKern1D t bL bL I J r (p.1 r) (p.2 r)) := by
                  refine continuous_finsetProd _ fun r _ => ?_
                  unfold gaussKern1D
                  by_cases hi : r ∈ I <;> by_cases hj : r ∈ J <;> simp only [hi, hj, ↓reduceIte]
                  · unfold gauss1D_dxdy; fun_prop
                  · unfold gauss1D_dx; fun_prop
                  · unfold gauss1D_dy; fun_prop
                  · exact continuous_const
                have hm_d : ∀ K : Finset (Fin d), Measurable (boxDisc a0 bL P K) := by
                  intro K; unfold boxDisc
                  have h1 : Measurable (fun u : Fin d → ℝ => ((P.filter fun p => ∀ r ∈ K, p r ≤ u r).card : ℝ)) := by
                    have heq : (fun u : Fin d → ℝ => ((P.filter fun p => ∀ r ∈ K, p r ≤ u r).card : ℝ)) =
                        fun u => ∑ p ∈ P, if ∀ r ∈ K, p r ≤ u r then (1 : ℝ) else 0 := by
                      ext u; rw [Finset.card_filter, Nat.cast_sum]
                      refine Finset.sum_congr rfl fun p _ => by by_cases h : ∀ r ∈ K, p r ≤ u r <;> simp [h]
                    rw [heq]
                    refine Finset.measurable_sum P fun p _ => ?_
                    have hS : MeasurableSet { u : Fin d → ℝ | ∀ r ∈ K, p r ≤ u r } := by
                      have : { u : Fin d → ℝ | ∀ r ∈ K, p r ≤ u r } = ⋂ r ∈ K, { u : Fin d → ℝ | p r ≤ u r } := by
                        ext u; simp
                      rw [this]
                      exact MeasurableSet.biInter K.countable_toSet fun r _ =>
                        measurableSet_le measurable_const (measurable_pi_apply r)
                    exact measurable_const.ite hS measurable_const
                  have h2 : Measurable (fun u : Fin d → ℝ => ∏ r : Fin d, if r ∈ K then u r - a0 r else bL r - a0 r) :=
                    Finset.measurable_prod _ fun r _ => by
                      by_cases hr : r ∈ K
                      · simp only [hr, ↓reduceIte]; exact (measurable_pi_apply r).sub measurable_const
                      · simp only [hr, ↓reduceIte]; exact measurable_const
                  exact h1.sub h2
                exact (hck.measurable.mul ((hm_d I).comp measurable_fst)).mul ((hm_d J).comp measurable_snd)
              exact hmeas_g.stronglyMeasurable.integral_prod_right.measurable
            exact hmeas_int.aestronglyMeasurable
          · filter_upwards [ae_restrict_mem (measurableSet_boxI a0 bL I)] with u hu
            refine (norm_integral_le_integral_norm _).trans ?_
            rw [← integral_const_mul]
            refine setIntegral_mono_on ?_ ?_ (measurableSet_boxI a0 bL J) fun v hv => hpt_le u hu v hv
            · have hcont_v : ContinuousOn (fun v : Fin d → ℝ => M ^ 2 * ∏ r : Fin d, g1d r (u r) (v r))
                  (boxI a0 bL J) :=
                continuousOn_const.mul (hcont_g.comp (continuous_const.prodMk continuous_id)).continuousOn
              have hmeas_v : Measurable (fun v : Fin d → ℝ =>
                  ‖(∏ r : Fin d, gaussKern1D t bL bL I J r (u r) (v r)) *
                    boxDisc a0 bL P I u * boxDisc a0 bL P J v‖) := by
                have hck : Continuous (fun v : Fin d → ℝ =>
                    ∏ r : Fin d, gaussKern1D t bL bL I J r (u r) (v r)) := by
                  refine continuous_finsetProd _ fun r _ => ?_
                  unfold gaussKern1D
                  by_cases hi : r ∈ I <;> by_cases hj : r ∈ J <;> simp only [hi, hj, ↓reduceIte]
                  · unfold gauss1D_dxdy; fun_prop
                  · exact continuous_const
                  · unfold gauss1D_dy; fun_prop
                  · exact continuous_const
                have hmd : Measurable (boxDisc a0 bL P J) := by
                  unfold boxDisc
                  have h1 : Measurable (fun v : Fin d → ℝ => ((P.filter fun p => ∀ r ∈ J, p r ≤ v r).card : ℝ)) := by
                    have heq : (fun v : Fin d → ℝ => ((P.filter fun p => ∀ r ∈ J, p r ≤ v r).card : ℝ)) =
                        fun v => ∑ p ∈ P, if ∀ r ∈ J, p r ≤ v r then (1 : ℝ) else 0 := by
                      ext v; rw [Finset.card_filter, Nat.cast_sum]
                      refine Finset.sum_congr rfl fun p _ => by by_cases h : ∀ r ∈ J, p r ≤ v r <;> simp [h]
                    rw [heq]
                    refine Finset.measurable_sum P fun p _ => ?_
                    have hS : MeasurableSet { v : Fin d → ℝ | ∀ r ∈ J, p r ≤ v r } := by
                      have : { v : Fin d → ℝ | ∀ r ∈ J, p r ≤ v r } = ⋂ r ∈ J, { v : Fin d → ℝ | p r ≤ v r } := by
                        ext v; simp
                      rw [this]
                      exact MeasurableSet.biInter J.countable_toSet fun r _ =>
                        measurableSet_le measurable_const (measurable_pi_apply r)
                    exact measurable_const.ite hS measurable_const
                  have h2 : Measurable (fun v : Fin d → ℝ => ∏ r : Fin d, if r ∈ J then v r - a0 r else bL r - a0 r) :=
                    Finset.measurable_prod _ fun r _ => by
                      by_cases hr : r ∈ J
                      · simp only [hr, ↓reduceIte]; exact (measurable_pi_apply r).sub measurable_const
                      · simp only [hr, ↓reduceIte]; exact measurable_const
                  exact h1.sub h2
                exact ((hck.measurable.mul measurable_const).mul hmd).norm
              exact (hcont_v.integrableOn_compact (isCompact_boxI a0 bL J)).mono'
                hmeas_v.aestronglyMeasurable
                (ae_restrict_of_forall_mem (measurableSet_boxI a0 bL J) fun v hv => by
                  rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hpt_le u hu v hv)
            · exact (continuousOn_const.mul
                (hcont_g.comp (continuous_const.prodMk continuous_id)).continuousOn).integrableOn_compact
                (isCompact_boxI a0 bL J)
        exact h1.norm
      · refine (norm_integral_le_integral_norm _).trans ?_
        rw [← integral_const_mul]
        refine setIntegral_mono_on ?_ ?_ (measurableSet_boxI a0 bL J) fun v hv => hpt_le u hu v hv
        · have hcont_v : ContinuousOn (fun v : Fin d → ℝ => M ^ 2 * ∏ r : Fin d, g1d r (u r) (v r))
              (boxI a0 bL J) :=
            continuousOn_const.mul (hcont_g.comp (continuous_const.prodMk continuous_id)).continuousOn
          have hmeas_v : Measurable (fun v : Fin d → ℝ =>
              ‖(∏ r : Fin d, gaussKern1D t bL bL I J r (u r) (v r)) *
                boxDisc a0 bL P I u * boxDisc a0 bL P J v‖) := by
            have hck : Continuous (fun v : Fin d → ℝ =>
                ∏ r : Fin d, gaussKern1D t bL bL I J r (u r) (v r)) := by
              refine continuous_finsetProd _ fun r _ => ?_
              unfold gaussKern1D
              by_cases hi : r ∈ I <;> by_cases hj : r ∈ J <;> simp only [hi, hj, ↓reduceIte]
              · unfold gauss1D_dxdy; fun_prop
              · exact continuous_const
              · unfold gauss1D_dy; fun_prop
              · exact continuous_const
            have hmd : Measurable (boxDisc a0 bL P J) := by
              unfold boxDisc
              have h1 : Measurable (fun v : Fin d → ℝ => ((P.filter fun p => ∀ r ∈ J, p r ≤ v r).card : ℝ)) := by
                have heq : (fun v : Fin d → ℝ => ((P.filter fun p => ∀ r ∈ J, p r ≤ v r).card : ℝ)) =
                    fun v => ∑ p ∈ P, if ∀ r ∈ J, p r ≤ v r then (1 : ℝ) else 0 := by
                  ext v; rw [Finset.card_filter, Nat.cast_sum]
                  refine Finset.sum_congr rfl fun p _ => by by_cases h : ∀ r ∈ J, p r ≤ v r <;> simp [h]
                rw [heq]
                refine Finset.measurable_sum P fun p _ => ?_
                have hS : MeasurableSet { v : Fin d → ℝ | ∀ r ∈ J, p r ≤ v r } := by
                  have : { v : Fin d → ℝ | ∀ r ∈ J, p r ≤ v r } = ⋂ r ∈ J, { v : Fin d → ℝ | p r ≤ v r } := by
                    ext v; simp
                  rw [this]
                  exact MeasurableSet.biInter J.countable_toSet fun r _ =>
                    measurableSet_le measurable_const (measurable_pi_apply r)
                exact measurable_const.ite hS measurable_const
              have h2 : Measurable (fun v : Fin d → ℝ => ∏ r : Fin d, if r ∈ J then v r - a0 r else bL r - a0 r) :=
                Finset.measurable_prod _ fun r _ => by
                  by_cases hr : r ∈ J
                  · simp only [hr, ↓reduceIte]; exact (measurable_pi_apply r).sub measurable_const
                  · simp only [hr, ↓reduceIte]; exact measurable_const
              exact h1.sub h2
            exact ((hck.measurable.mul measurable_const).mul hmd).norm
          exact (hcont_v.integrableOn_compact (isCompact_boxI a0 bL J)).mono'
            hmeas_v.aestronglyMeasurable
            (ae_restrict_of_forall_mem (measurableSet_boxI a0 bL J) fun v hv => by
              rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hpt_le u hu v hv)
        · exact (continuousOn_const.mul
            (hcont_g.comp (continuous_const.prodMk continuous_id)).continuousOn).integrableOn_compact
            (isCompact_boxI a0 bL J)
    -- Factorize the double integral of `∏ r, g1d r (u r) (v r)` across `r : Fin d`
    have hfac_int :
        (∫ u in boxI a0 bL I, ∫ v in boxI a0 bL J, ∏ r : Fin d, g1d r (u r) (v r)) =
        ∏ r : Fin d, ∫ x in (if r ∈ I then Set.Icc (0 : ℝ) L else Set.Icc (0 : ℝ) 1),
          ∫ y in (if r ∈ J then Set.Icc (0 : ℝ) L else Set.Icc (0 : ℝ) 1), g1d r x y := by
      have h1 : ∀ u : Fin d → ℝ,
          (∫ v in boxI a0 bL J, ∏ r : Fin d, g1d r (u r) (v r)) =
          ∏ r : Fin d, ∫ y in (if r ∈ J then Set.Icc (0 : ℝ) L else Set.Icc (0 : ℝ) 1), g1d r (u r) y :=
        fun u => setIntegral_univ_pi_prod
          (fun r => if r ∈ J then Set.Icc (0 : ℝ) L else Set.Icc (0 : ℝ) 1)
          (fun r y => g1d r (u r) y)
          (fun r => by split_ifs <;> exact measurableSet_Icc)
      simp_rw [h1]
      exact setIntegral_univ_pi_prod
        (fun r => if r ∈ I then Set.Icc (0 : ℝ) L else Set.Icc (0 : ℝ) 1)
        (fun r x => ∫ y in (if r ∈ J then Set.Icc (0 : ℝ) L else Set.Icc (0 : ℝ) 1), g1d r x y)
        (fun r => by split_ifs <;> exact measurableSet_Icc)
    -- Bound each 1D double integral
    have h1d_bound : ∀ r : Fin d,
        (∫ x in (if r ∈ I then Set.Icc (0 : ℝ) L else Set.Icc (0 : ℝ) 1),
          ∫ y in (if r ∈ J then Set.Icc (0 : ℝ) L else Set.Icc (0 : ℝ) 1), g1d r x y) ≤
        if r ∈ I ∪ J then K * (t * L ^ 2) else 1 := by
      intro r
      have hvol1 : (volume.restrict (Set.Icc (0 : ℝ) 1)).real Set.univ = 1 := by
        rw [Measure.real, Measure.restrict_apply_univ, Real.volume_Icc,
          ENNReal.toReal_ofReal (by norm_num)]; norm_num
      have hvolL : (volume.restrict (Set.Icc (0 : ℝ) L)).real Set.univ = L := by
        rw [Measure.real, Measure.restrict_apply_univ, Real.volume_Icc,
          ENNReal.toReal_ofReal (by linarith)]; ring
      by_cases hi : r ∈ I <;> by_cases hj : r ∈ J
      · -- `r ∈ I ∩ J`
        have hun : r ∈ I ∪ J := Finset.mem_union_left J hi
        simp only [hi, hj, hun, ↓reduceIte, g1d, gaussKern1D]
        have hle : ∀ x ∈ Set.Icc (0 : ℝ) L, ∀ y ∈ Set.Icc (0 : ℝ) L,
            |gauss1D_dxdy t x y| ≤ K * t := by
          intro x hx y hy
          unfold gauss1D_dxdy
          rw [abs_mul, abs_of_pos (Real.exp_pos _)]
          have hexp1 : Real.exp (-Real.pi * t * (x - y) ^ 2) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by rw [neg_mul, neg_mul]; linarith [show 0 ≤ Real.pi * t * (x - y) ^ 2 by positivity])
          have hsq : (x - y) ^ 2 ≤ L ^ 2 := by
            have habs : |x - y| ≤ L := by rw [abs_le]; constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
            nlinarith [sq_abs (x - y), abs_nonneg (x - y)]
          have ht_xy : t * (x - y) ^ 2 ≤ 1 := (mul_le_mul_of_nonneg_left hsq ht.le).trans htL
          have hcoeff : |2 * Real.pi * t - 4 * Real.pi ^ 2 * t ^ 2 * (x - y) ^ 2| ≤ K * t := by
            have h1 : |2 * Real.pi * t - 4 * Real.pi ^ 2 * t ^ 2 * (x - y) ^ 2| ≤
                2 * Real.pi * t + 4 * Real.pi ^ 2 * t ^ 2 * (x - y) ^ 2 := by
              rw [abs_le]; constructor <;>
                linarith [show 0 ≤ 2 * Real.pi * t by positivity,
                  show 0 ≤ 4 * Real.pi ^ 2 * t ^ 2 * (x - y) ^ 2 by positivity]
            have h2 : 4 * Real.pi ^ 2 * t ^ 2 * (x - y) ^ 2 ≤ 4 * Real.pi ^ 2 * t := by
              have : 4 * Real.pi ^ 2 * t ^ 2 * (x - y) ^ 2 = (4 * Real.pi ^ 2 * t) * (t * (x - y) ^ 2) := by ring
              rw [this]; nlinarith [show 0 ≤ 4 * Real.pi ^ 2 * t by positivity]
            dsimp [K]; linarith
          calc |2 * Real.pi * t - 4 * Real.pi ^ 2 * t ^ 2 * (x - y) ^ 2| *
                Real.exp (-Real.pi * t * (x - y) ^ 2)
              ≤ (K * t) * 1 := mul_le_mul hcoeff hexp1 (Real.exp_nonneg _) (by positivity)
            _ = K * t := mul_one _
        calc (∫ x in Set.Icc (0 : ℝ) L, ∫ y in Set.Icc (0 : ℝ) L, |gauss1D_dxdy t x y|)
            ≤ ∫ x in Set.Icc (0 : ℝ) L, ∫ _y in Set.Icc (0 : ℝ) L, K * t := by
              refine setIntegral_mono_on ?_ (integrableOn_const (by simp)) measurableSet_Icc fun x hx => ?_
              · have : IsFiniteMeasure (volume.restrict (Set.Icc (0 : ℝ) L)) :=
                  ⟨by rw [Measure.restrict_apply_univ]; exact isCompact_Icc.measure_lt_top⟩
                have hcont2 : Continuous (fun p : ℝ × ℝ => |gauss1D_dxdy t p.1 p.2|) := by
                  unfold gauss1D_dxdy; fun_prop
                rcases (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
                  hcont2.continuousOn with ⟨C, hC⟩
                have hp_int : Integrable (fun p : ℝ × ℝ => |gauss1D_dxdy t p.1 p.2|)
                    ((volume.restrict (Set.Icc (0 : ℝ) L)).prod (volume.restrict (Set.Icc (0 : ℝ) L))) := by
                  refine Integrable.mono' (integrable_const (max C 0)) hcont2.measurable.aestronglyMeasurable ?_
                  rw [Measure.prod_restrict]
                  filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)] with p hp
                  exact (hC p hp).trans (le_max_left _ _)
                exact hp_int.integral_prod_left
              · exact setIntegral_mono_on
                  ((by unfold gauss1D_dxdy; fun_prop : Continuous fun y => |gauss1D_dxdy t x y|).continuousOn.integrableOn_compact isCompact_Icc)
                  (integrableOn_const (by simp)) measurableSet_Icc fun y hy => hle x hx y hy
          _ = K * (t * L ^ 2) := by
              simp [smul_eq_mul, Real.volume_real_Icc, max_eq_left hL.le]; ring
      · -- `r ∈ I \ J`
        have hun : r ∈ I ∪ J := Finset.mem_union_left J hi
        simp only [hi, hj, hun, ↓reduceIte, g1d, gaussKern1D, bL]
        have hconst_y : ∀ x : ℝ, (∫ _y in Set.Icc (0 : ℝ) 1, |gauss1D_dx t x L|) = |gauss1D_dx t x L| := by
          intro x; rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc,
            max_eq_left (by norm_num : (0 : ℝ) ≤ 1 - 0)]; ring
        simp_rw [hconst_y]
        have hle : ∀ x ∈ Set.Icc (0 : ℝ) L, |gauss1D_dx t x L| ≤ K * t * L := by
          intro x hx
          unfold gauss1D_dx
          rw [abs_mul, abs_of_pos (Real.exp_pos _)]
          have hexp1 : Real.exp (-Real.pi * t * (x - L) ^ 2) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by rw [neg_mul, neg_mul]; linarith [show 0 ≤ Real.pi * t * (x - L) ^ 2 by positivity])
          have habs : |-2 * Real.pi * t * (x - L)| ≤ 2 * Real.pi * t * L := by
            have h1 : |-2 * Real.pi * t * (x - L)| = 2 * Real.pi * t * (L - x) := by
              have : -2 * Real.pi * t * (x - L) = 2 * Real.pi * t * (L - x) := by ring
              rw [this, abs_of_nonneg (mul_nonneg (by positivity) (by linarith [hx.2]))]
            rw [h1]; nlinarith [hx.1, show 0 ≤ 2 * Real.pi * t by positivity]
          have h2 : 2 * Real.pi * t * L ≤ K * t * L := by
            dsimp [K]; nlinarith [show 0 ≤ 4 * Real.pi ^ 2 * t * L by positivity]
          calc |-2 * Real.pi * t * (x - L)| * Real.exp (-Real.pi * t * (x - L) ^ 2)
              ≤ (K * t * L) * 1 := mul_le_mul (habs.trans h2) hexp1 (Real.exp_nonneg _) (by positivity)
            _ = K * t * L := mul_one _
        calc (∫ x in Set.Icc (0 : ℝ) L, |gauss1D_dx t x L|)
            ≤ ∫ _x in Set.Icc (0 : ℝ) L, K * t * L :=
              setIntegral_mono_on
                ((by unfold gauss1D_dx; fun_prop : Continuous fun x => |gauss1D_dx t x L|).continuousOn.integrableOn_compact isCompact_Icc)
                (integrableOn_const (by simp)) measurableSet_Icc hle
          _ = K * (t * L ^ 2) := by
              rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc, sub_zero,
                max_eq_left hL.le]; ring
      · -- `r ∈ J \ I`
        have hun : r ∈ I ∪ J := Finset.mem_union_right I hj
        simp only [hi, hj, hun, ↓reduceIte, g1d, gaussKern1D, bL]
        rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc,
          max_eq_left (by norm_num : (0 : ℝ) ≤ 1 - 0), sub_zero, one_mul]
        have hle : ∀ y ∈ Set.Icc (0 : ℝ) L, |gauss1D_dy t L y| ≤ K * t * L := by
          intro y hy
          unfold gauss1D_dy
          rw [abs_mul, abs_of_pos (Real.exp_pos _)]
          have hexp1 : Real.exp (-Real.pi * t * (L - y) ^ 2) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by rw [neg_mul, neg_mul]; linarith [show 0 ≤ Real.pi * t * (L - y) ^ 2 by positivity])
          have habs : |2 * Real.pi * t * (L - y)| ≤ 2 * Real.pi * t * L := by
            rw [abs_of_nonneg (mul_nonneg (by positivity) (by linarith [hy.2]))]
            nlinarith [hy.1, show 0 ≤ 2 * Real.pi * t by positivity]
          have h2 : 2 * Real.pi * t * L ≤ K * t * L := by
            dsimp [K]; nlinarith [show 0 ≤ 4 * Real.pi ^ 2 * t * L by positivity]
          calc |2 * Real.pi * t * (L - y)| * Real.exp (-Real.pi * t * (L - y) ^ 2)
              ≤ (K * t * L) * 1 := mul_le_mul (habs.trans h2) hexp1 (Real.exp_nonneg _) (by positivity)
            _ = K * t * L := mul_one _
        calc (∫ y in Set.Icc (0 : ℝ) L, |gauss1D_dy t L y|)
            ≤ ∫ _y in Set.Icc (0 : ℝ) L, K * t * L :=
              setIntegral_mono_on
                ((by unfold gauss1D_dy; fun_prop : Continuous fun y => |gauss1D_dy t L y|).continuousOn.integrableOn_compact isCompact_Icc)
                (integrableOn_const (by simp)) measurableSet_Icc hle
          _ = K * (t * L ^ 2) := by
              rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc, sub_zero,
                max_eq_left hL.le]; ring
      · -- `r ∉ I ∪ J`
        have hun : r ∉ I ∪ J := by simp [hi, hj]
        simp only [hi, hj, hun, ↓reduceIte, g1d, gaussKern1D, bL, gauss1D, sub_self,
          zero_pow (by norm_num : 2 ≠ 0), mul_zero, Real.exp_zero, abs_one]
        simp [smul_eq_mul, Real.volume_real_Icc]
    -- Combine across `r : Fin d` using `|I ∪ J| ≥ 1` and `t * L ^ 2 ≤ 1`
    have hprod_le : (∏ r : Fin d, ∫ x in (if r ∈ I then Set.Icc (0 : ℝ) L else Set.Icc (0 : ℝ) 1),
          ∫ y in (if r ∈ J then Set.Icc (0 : ℝ) L else Set.Icc (0 : ℝ) 1), g1d r x y) ≤
        K ^ d * (t * L ^ 2) := by
      have h1 : (∏ r : Fin d, ∫ x in (if r ∈ I then Set.Icc (0 : ℝ) L else Set.Icc (0 : ℝ) 1),
            ∫ y in (if r ∈ J then Set.Icc (0 : ℝ) L else Set.Icc (0 : ℝ) 1), g1d r x y) ≤
          ∏ r : Fin d, (if r ∈ I ∪ J then K * (t * L ^ 2) else 1) := by
        refine Finset.prod_le_prod₀ (fun r _ => setIntegral_nonneg (by split_ifs <;> exact measurableSet_Icc)
          fun x _ => setIntegral_nonneg (by split_ifs <;> exact measurableSet_Icc) fun y _ => abs_nonneg _)
          (fun r _ => h1d_bound r)
      have h2 : (∏ r : Fin d, if r ∈ I ∪ J then K * (t * L ^ 2) else 1) =
          (K * (t * L ^ 2)) ^ (I ∪ J).card := by
        rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const,
          Finset.filter_mem_eq_inter, Finset.univ_inter]
      have hcard_ge1 : 1 ≤ (I ∪ J).card :=
        Finset.one_le_card.mpr (hIne.mono Finset.subset_union_left)
      have hcard_led : (I ∪ J).card ≤ d := by
        simpa [Fintype.card_fin] using Finset.card_le_univ (I ∪ J)
      have hpow_le : (K * (t * L ^ 2)) ^ (I ∪ J).card ≤ K ^ d * (t * L ^ 2) := by
        rw [mul_pow]
        have hK_le : K ^ (I ∪ J).card ≤ K ^ d := pow_le_pow_right₀ hK_ge1 hcard_led
        have ht_le : (t * L ^ 2) ^ (I ∪ J).card ≤ (t * L ^ 2) ^ 1 :=
          pow_le_pow_of_le_one (by positivity) htL hcard_ge1
        rw [pow_one] at ht_le
        exact mul_le_mul hK_le ht_le (by positivity) (by positivity)
      exact h1.trans (h2 ▸ hpow_le)
    calc |∫ u in boxI a0 bL I, ∫ v in boxI a0 bL J,
            (∏ r : Fin d, gaussKern1D t bL bL I J r (u r) (v r)) *
              boxDisc a0 bL P I u * boxDisc a0 bL P J v|
        ≤ M ^ 2 * ∫ u in boxI a0 bL I, ∫ v in boxI a0 bL J, ∏ r : Fin d, g1d r (u r) (v r) := hnorm_le
      _ = M ^ 2 * ∏ r : Fin d, ∫ x in (if r ∈ I then Set.Icc (0 : ℝ) L else Set.Icc (0 : ℝ) 1),
            ∫ y in (if r ∈ J then Set.Icc (0 : ℝ) L else Set.Icc (0 : ℝ) 1), g1d r x y := by
          rw [hfac_int]
      _ ≤ M ^ 2 * (K ^ d * (t * L ^ 2)) := mul_le_mul_of_nonneg_left hprod_le (sq_nonneg M)
      _ = K ^ d * M ^ 2 * (t * L ^ 2) := by ring
  -- Sum over all `4^d` pairs `(I, J)`
  calc |∑ I : Finset (Fin d), ∑ J : Finset (Fin d), (-1 : ℝ) ^ (I.card + J.card) *
          ∫ u in boxI a0 bL I, ∫ v in boxI a0 bL J,
            (∏ r : Fin d, gaussKern1D t bL bL I J r (u r) (v r)) *
              boxDisc a0 bL P I u * boxDisc a0 bL P J v|
      ≤ ∑ I : Finset (Fin d), ∑ J : Finset (Fin d),
          |(-1 : ℝ) ^ (I.card + J.card) *
            ∫ u in boxI a0 bL I, ∫ v in boxI a0 bL J,
              (∏ r : Fin d, gaussKern1D t bL bL I J r (u r) (v r)) *
                boxDisc a0 bL P I u * boxDisc a0 bL P J v| :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun I _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ _I : Finset (Fin d), ∑ _J : Finset (Fin d), K ^ d * M ^ 2 * (t * L ^ 2) :=
        Finset.sum_le_sum fun I _ => Finset.sum_le_sum fun J _ => hterm I J
    _ = (4 : ℝ) ^ d * K ^ d * M ^ 2 * (t * L ^ 2) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
        have h4 : ((2 : ℝ) ^ d) * ((2 : ℝ) ^ d) = (4 : ℝ) ^ d := by
          rw [← mul_pow]; norm_num
        calc (2 : ℝ) ^ d * ((2 : ℝ) ^ d * (K ^ d * M ^ 2 * (t * L ^ 2)))
            = ((2 : ℝ) ^ d * (2 : ℝ) ^ d) * (K ^ d * M ^ 2 * (t * L ^ 2)) := by ring
          _ = (4 : ℝ) ^ d * K ^ d * M ^ 2 * (t * L ^ 2) := by rw [h4]; ring

/-- Intermediate-frequency deterministic sub-cube bound (`L^{-2} ≤ t ≤ 1`, `U = t^{-1/2}`):
for any two boxes `B = ∏ [a r, b r]` and `B' = ∏ [a' r, b' r]` of side lengths `≤ U`
separated along coordinate `r` by at least `(1/2) * sep r * U`, if `|boxDisc B P I u| ≤ M₁`
and `|boxDisc B' P' J v| ≤ M₂`, then
`|boxGaussEnergy B B' P P' t| ≤ (40 * π)^d * M₁ * M₂ * ∏ r, exp(-(π / 8) * (sep r)^2)`. -/
theorem boxGaussEnergy_subcube_bound {d : ℕ} (a b a' b' sep : Fin d → ℝ)
    (t U M₁ M₂ : ℝ) (P P' : Finset (Fin d → ℝ))
    (ht : 0 < t) (hU : 0 < U) (htU : t * U ^ 2 = 1)
    (hab : ∀ r, a r ≤ b r ∧ b r - a r ≤ U)
    (hab' : ∀ r, a' r ≤ b' r ∧ b' r - a' r ≤ U)
    (hsep_nn : ∀ r, 0 ≤ sep r)
    (hsep : ∀ r, ∀ x ∈ Set.Icc (a r) (b r), ∀ y ∈ Set.Icc (a' r) (b' r),
      (1 / 2 : ℝ) * sep r * U ≤ |x - y|)
    (hP : ∀ p ∈ P, p ∈ axisBox a b) (hP' : ∀ q ∈ P', q ∈ axisBox a' b')
    (hM₁_nn : 0 ≤ M₁) (hM₂_nn : 0 ≤ M₂)
    (hM₁ : ∀ (I : Finset (Fin d)), ∀ u ∈ boxI a b I, |boxDisc a b P I u| ≤ M₁)
    (hM₂ : ∀ (J : Finset (Fin d)), ∀ v ∈ boxI a' b' J, |boxDisc a' b' P' J v| ≤ M₂) :
    |boxGaussEnergy a b a' b' P P' t| ≤
      (40 * Real.pi) ^ d * M₁ * M₂ * ∏ r : Fin d, Real.exp (-(Real.pi / 8) * (sep r) ^ 2) := by
  rw [double_box_ibp_gaussian a b a' b' P P' t (fun r => (hab r).1) (fun r => (hab' r).1) hP hP']
  have ht_eq : t = U⁻¹ ^ 2 := by
    field_simp [hU.ne']; linarith
  have hhalf_exp : ∀ (r : Fin d) (x : ℝ) (_hx : x ∈ Set.Icc (a r) (b r))
      (y : ℝ) (_hy : y ∈ Set.Icc (a' r) (b' r)),
      Real.exp (-(Real.pi / 2) * t * (x - y) ^ 2) ≤ Real.exp (-(Real.pi / 8) * (sep r) ^ 2) := by
    intro r x hx y hy
    apply Real.exp_le_exp.mpr
    have h1 : (1 / 2 : ℝ) * sep r * U ≤ |x - y| := hsep r x hx y hy
    have hsq : ((1 / 2 : ℝ) * sep r * U) ^ 2 ≤ (x - y) ^ 2 := by
      have hnn : 0 ≤ (1 / 2 : ℝ) * sep r * U := by have := hsep_nn r; positivity
      nlinarith [sq_abs (x - y), abs_nonneg (x - y)]
    have hmul : (1 / 4 : ℝ) * (sep r) ^ 2 ≤ t * (x - y) ^ 2 := by
      have h2 := mul_le_mul_of_nonneg_left hsq ht.le
      have hlhs : t * ((1 / 2 : ℝ) * sep r * U) ^ 2 = (1 / 4 : ℝ) * (sep r) ^ 2 * (t * U ^ 2) := by ring
      rw [hlhs, htU, mul_one] at h2
      exact h2
    nlinarith [Real.pi_pos]
  -- Elementary 1D Gaussian derivative bounds for `w = √t |x - y|`
  have h1d_lin : ∀ w : ℝ, 0 ≤ w → w * Real.exp (-(Real.pi / 2) * w ^ 2) ≤ 1 := by
    intro w hw
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hquad : w ≤ 1 + (Real.pi / 2) * w ^ 2 := by nlinarith [sq_nonneg (w - 1)]
    have hexp : 1 + (Real.pi / 2) * w ^ 2 ≤ Real.exp ((Real.pi / 2) * w ^ 2) := by
      linarith [Real.add_one_le_exp ((Real.pi / 2) * w ^ 2)]
    calc w * Real.exp (-(Real.pi / 2) * w ^ 2)
        ≤ Real.exp ((Real.pi / 2) * w ^ 2) * Real.exp (-(Real.pi / 2) * w ^ 2) := by
          gcongr; linarith
      _ = 1 := by rw [← Real.exp_add]; simp
  have h1d_quad : ∀ w : ℝ, (Real.pi / 2) * w ^ 2 * Real.exp (-(Real.pi / 2) * w ^ 2) ≤ 1 := by
    intro w
    have hexp : (Real.pi / 2) * w ^ 2 ≤ Real.exp ((Real.pi / 2) * w ^ 2) := by
      linarith [Real.add_one_le_exp ((Real.pi / 2) * w ^ 2)]
    calc (Real.pi / 2) * w ^ 2 * Real.exp (-(Real.pi / 2) * w ^ 2)
        ≤ Real.exp ((Real.pi / 2) * w ^ 2) * Real.exp (-(Real.pi / 2) * w ^ 2) := by gcongr
      _ = 1 := by rw [← Real.exp_add]; simp
  have hgauss0_le : ∀ (r : Fin d) (x : ℝ), x ∈ Set.Icc (a r) (b r) →
      ∀ (y : ℝ), y ∈ Set.Icc (a' r) (b' r) →
      |gauss1D t x y| ≤ 10 * Real.pi * Real.exp (-(Real.pi / 8) * (sep r) ^ 2) := by
    intro r x hx y hy
    unfold gauss1D
    rw [abs_of_pos (Real.exp_pos _)]
    have h1 : Real.exp (-Real.pi * t * (x - y) ^ 2) ≤ Real.exp (-(Real.pi / 2) * t * (x - y) ^ 2) :=
      Real.exp_le_exp.mpr (by
        have hnn : 0 ≤ (Real.pi / 2) * t * (x - y) ^ 2 := by positivity
        linarith)
    have h2 := hhalf_exp r x hx y hy
    have hpi : (1 : ℝ) ≤ 10 * Real.pi := by linarith [Real.pi_gt_three]
    have hnn : 0 ≤ Real.exp (-(Real.pi / 8) * (sep r) ^ 2) := Real.exp_nonneg _
    nlinarith
  have hgauss_dx_le : ∀ (r : Fin d) (x : ℝ), x ∈ Set.Icc (a r) (b r) →
      ∀ (y : ℝ), y ∈ Set.Icc (a' r) (b' r) →
      |gauss1D_dx t x y| ≤ 10 * Real.pi * U⁻¹ * Real.exp (-(Real.pi / 8) * (sep r) ^ 2) := by
    intro r x hx y hy
    unfold gauss1D_dx
    have hexp_split : Real.exp (-Real.pi * t * (x - y) ^ 2) =
        Real.exp (-(Real.pi / 2) * t * (x - y) ^ 2) * Real.exp (-(Real.pi / 2) * t * (x - y) ^ 2) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 2),
      abs_of_pos Real.pi_pos, abs_of_pos ht, abs_of_pos (Real.exp_pos _), hexp_split]
    let w : ℝ := Real.sqrt t * |x - y|
    have hw_sq : w ^ 2 = t * (x - y) ^ 2 := by
      dsimp [w]; rw [mul_pow, Real.sq_sqrt ht.le, sq_abs]
    have hsqrt_t : Real.sqrt t = U⁻¹ := by
      rw [ht_eq, Real.sqrt_sq (inv_nonneg.mpr hU.le)]
    have h1 := h1d_lin w (by positivity)
    rw [hw_sq] at h1
    have h1' : w * Real.exp (-(Real.pi / 2) * t * (x - y) ^ 2) ≤ 1 := by
      simpa [mul_assoc] using h1
    have h2 := hhalf_exp r x hx y hy
    have hrew : 2 * Real.pi * t * |x - y| *
        (Real.exp (-(Real.pi / 2) * t * (x - y) ^ 2) * Real.exp (-(Real.pi / 2) * t * (x - y) ^ 2)) =
        (2 * Real.pi * U⁻¹) * (w * Real.exp (-(Real.pi / 2) * t * (x - y) ^ 2)) *
          Real.exp (-(Real.pi / 2) * t * (x - y) ^ 2) := by
      dsimp [w]; rw [hsqrt_t, ht_eq]; ring
    rw [hrew]
    have hprod1 : (2 * Real.pi * U⁻¹) * (w * Real.exp (-(Real.pi / 2) * t * (x - y) ^ 2)) ≤
        10 * Real.pi * U⁻¹ := by
      have h3 : (2 * Real.pi * U⁻¹) * (w * Real.exp (-(Real.pi / 2) * t * (x - y) ^ 2)) ≤
          2 * Real.pi * U⁻¹ * 1 := mul_le_mul_of_nonneg_left h1' (by positivity)
      have h4 : 2 * Real.pi * U⁻¹ ≤ 10 * Real.pi * U⁻¹ := by
        have : 0 ≤ Real.pi * U⁻¹ := by positivity
        linarith
      linarith
    exact mul_le_mul hprod1 h2 (Real.exp_nonneg _) (by positivity)
  have hgauss_dy_le : ∀ (r : Fin d) (x : ℝ), x ∈ Set.Icc (a r) (b r) →
      ∀ (y : ℝ), y ∈ Set.Icc (a' r) (b' r) →
      |gauss1D_dy t x y| ≤ 10 * Real.pi * U⁻¹ * Real.exp (-(Real.pi / 8) * (sep r) ^ 2) := by
    intro r x hx y hy
    have heq : |gauss1D_dy t x y| = |gauss1D_dx t x y| := by
      unfold gauss1D_dy gauss1D_dx
      have : -2 * Real.pi * t * (x - y) * Real.exp (-Real.pi * t * (x - y) ^ 2) =
          -(2 * Real.pi * t * (x - y) * Real.exp (-Real.pi * t * (x - y) ^ 2)) := by ring
      rw [this, abs_neg]
    rw [heq]; exact hgauss_dx_le r x hx y hy
  have hgauss_dxdy_le : ∀ (r : Fin d) (x : ℝ), x ∈ Set.Icc (a r) (b r) →
      ∀ (y : ℝ), y ∈ Set.Icc (a' r) (b' r) →
      |gauss1D_dxdy t x y| ≤ 10 * Real.pi * U⁻¹ ^ 2 * Real.exp (-(Real.pi / 8) * (sep r) ^ 2) := by
    intro r x hx y hy
    unfold gauss1D_dxdy
    have hexp_split : Real.exp (-Real.pi * t * (x - y) ^ 2) =
        Real.exp (-(Real.pi / 2) * t * (x - y) ^ 2) * Real.exp (-(Real.pi / 2) * t * (x - y) ^ 2) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [abs_mul, abs_of_pos (Real.exp_pos _), hexp_split]
    let w : ℝ := Real.sqrt t * |x - y|
    have hw_sq : w ^ 2 = t * (x - y) ^ 2 := by
      dsimp [w]; rw [mul_pow, Real.sq_sqrt ht.le, sq_abs]
    have hq := h1d_quad w
    rw [hw_sq] at hq
    have h1 : |2 * Real.pi * t - 4 * Real.pi ^ 2 * t ^ 2 * (x - y) ^ 2| *
        Real.exp (-(Real.pi / 2) * t * (x - y) ^ 2) ≤ 10 * Real.pi * t := by
      have habs : |2 * Real.pi * t - 4 * Real.pi ^ 2 * t ^ 2 * (x - y) ^ 2| ≤
          2 * Real.pi * t + 4 * Real.pi ^ 2 * t ^ 2 * (x - y) ^ 2 := by
        rw [abs_le]; constructor <;>
          linarith [show 0 ≤ 2 * Real.pi * t by positivity,
            show 0 ≤ 4 * Real.pi ^ 2 * t ^ 2 * (x - y) ^ 2 by positivity]
      have hexp1 : Real.exp (-(Real.pi / 2) * t * (x - y) ^ 2) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by
          rw [neg_mul, neg_mul]
          linarith [show 0 ≤ (Real.pi / 2) * t * (x - y) ^ 2 by positivity])
      have hterm1 : (2 * Real.pi * t) * Real.exp (-(Real.pi / 2) * t * (x - y) ^ 2) ≤ 2 * Real.pi * t := by
        nlinarith [show 0 ≤ 2 * Real.pi * t by positivity]
      have hterm2 : (4 * Real.pi ^ 2 * t ^ 2 * (x - y) ^ 2) *
          Real.exp (-(Real.pi / 2) * t * (x - y) ^ 2) ≤ 8 * Real.pi * t := by
        have hrew : (4 * Real.pi ^ 2 * t ^ 2 * (x - y) ^ 2) *
            Real.exp (-(Real.pi / 2) * t * (x - y) ^ 2) =
            (8 * Real.pi * t) * ((Real.pi / 2) * (t * (x - y) ^ 2) *
              Real.exp (-(Real.pi / 2) * t * (x - y) ^ 2)) := by ring
        have hq' : (Real.pi / 2) * (t * (x - y) ^ 2) *
            Real.exp (-(Real.pi / 2) * t * (x - y) ^ 2) ≤ 1 := by
          simpa [mul_assoc] using hq
        rw [hrew]
        nlinarith [show 0 ≤ 8 * Real.pi * t by positivity]
      calc |2 * Real.pi * t - 4 * Real.pi ^ 2 * t ^ 2 * (x - y) ^ 2| *
            Real.exp (-(Real.pi / 2) * t * (x - y) ^ 2)
          ≤ (2 * Real.pi * t + 4 * Real.pi ^ 2 * t ^ 2 * (x - y) ^ 2) *
              Real.exp (-(Real.pi / 2) * t * (x - y) ^ 2) :=
            mul_le_mul_of_nonneg_right habs (Real.exp_nonneg _)
        _ = (2 * Real.pi * t) * Real.exp (-(Real.pi / 2) * t * (x - y) ^ 2) +
            (4 * Real.pi ^ 2 * t ^ 2 * (x - y) ^ 2) *
              Real.exp (-(Real.pi / 2) * t * (x - y) ^ 2) := by ring
        _ ≤ 2 * Real.pi * t + 8 * Real.pi * t := add_le_add hterm1 hterm2
        _ = 10 * Real.pi * t := by ring
    rw [← mul_assoc, ← ht_eq]
    exact mul_le_mul h1 (hhalf_exp r x hx y hy) (Real.exp_nonneg _) (by positivity)
  -- Now bound each `(I, J)` term
  have hterm : ∀ I J : Finset (Fin d),
      |(-1 : ℝ) ^ (I.card + J.card) *
        ∫ u in boxI a b I, ∫ v in boxI a' b' J,
          (∏ r : Fin d, gaussKern1D t b b' I J r (u r) (v r)) *
            boxDisc a b P I u * boxDisc a' b' P' J v| ≤
      (10 * Real.pi) ^ d * M₁ * M₂ * ∏ r : Fin d, Real.exp (-(Real.pi / 8) * (sep r) ^ 2) := by
    intro I J
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    let C1d : Fin d → ℝ := fun r =>
      (if r ∈ I then U⁻¹ else 1) * (if r ∈ J then U⁻¹ else 1) *
        (10 * Real.pi * Real.exp (-(Real.pi / 8) * (sep r) ^ 2))
    have hC1d_nn : ∀ r : Fin d, 0 ≤ C1d r := fun r => by
      dsimp [C1d]; split_ifs <;> positivity
    have hkern_pt : ∀ u ∈ boxI a b I, ∀ v ∈ boxI a' b' J,
        |∏ r : Fin d, gaussKern1D t b b' I J r (u r) (v r)| ≤ ∏ r : Fin d, C1d r := by
      intro u hu v hv
      rw [Finset.abs_prod]
      refine Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun r _ => ?_
      have hb_mem : b r ∈ Set.Icc (a r) (b r) := ⟨(hab r).1, le_rfl⟩
      have hb'_mem : b' r ∈ Set.Icc (a' r) (b' r) := ⟨(hab' r).1, le_rfl⟩
      dsimp [C1d]; unfold gaussKern1D
      by_cases hi : r ∈ I <;> by_cases hj : r ∈ J
      · have hur : u r ∈ Set.Icc (a r) (b r) := by
          have := hu r (Set.mem_univ r); simpa [hi] using this
        have hvr : v r ∈ Set.Icc (a' r) (b' r) := by
          have := hv r (Set.mem_univ r); simpa [hj] using this
        simp only [hi, hj, ↓reduceIte]
        have h := hgauss_dxdy_le r (u r) hur (v r) hvr
        linarith [show U⁻¹ * U⁻¹ * (10 * Real.pi * Real.exp (-(Real.pi / 8) * (sep r) ^ 2)) =
            10 * Real.pi * U⁻¹ ^ 2 * Real.exp (-(Real.pi / 8) * (sep r) ^ 2) by ring]
      · have hur : u r ∈ Set.Icc (a r) (b r) := by
          have := hu r (Set.mem_univ r); simpa [hi] using this
        simp only [hi, hj, ↓reduceIte, mul_one]
        have h := hgauss_dx_le r (u r) hur (b' r) hb'_mem
        linarith [show U⁻¹ * (10 * Real.pi * Real.exp (-(Real.pi / 8) * (sep r) ^ 2)) =
            10 * Real.pi * U⁻¹ * Real.exp (-(Real.pi / 8) * (sep r) ^ 2) by ring]
      · have hvr : v r ∈ Set.Icc (a' r) (b' r) := by
          have := hv r (Set.mem_univ r); simpa [hj] using this
        simp only [hi, hj, ↓reduceIte, one_mul]
        have h := hgauss_dy_le r (b r) hb_mem (v r) hvr
        linarith [show U⁻¹ * (10 * Real.pi * Real.exp (-(Real.pi / 8) * (sep r) ^ 2)) =
            10 * Real.pi * U⁻¹ * Real.exp (-(Real.pi / 8) * (sep r) ^ 2) by ring]
      · simp only [hi, hj, ↓reduceIte, one_mul]
        exact hgauss0_le r (b r) hb_mem (b' r) hb'_mem
    let Bconst : ℝ := (∏ r : Fin d, C1d r) * M₁ * M₂
    have hBconst_nn : 0 ≤ Bconst :=
      mul_nonneg (mul_nonneg (Finset.prod_nonneg fun r _ => hC1d_nn r) hM₁_nn) hM₂_nn
    have hpt_le : ∀ u ∈ boxI a b I, ∀ v ∈ boxI a' b' J,
        ‖(∏ r : Fin d, gaussKern1D t b b' I J r (u r) (v r)) *
          boxDisc a b P I u * boxDisc a' b' P' J v‖ ≤ Bconst := by
      intro u hu v hv
      rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
      have h1 := hkern_pt u hu v hv
      have h2 := hM₁ I u hu
      have h3 := hM₂ J v hv
      have h12 : |∏ r : Fin d, gaussKern1D t b b' I J r (u r) (v r)| * |boxDisc a b P I u| ≤
          (∏ r : Fin d, C1d r) * M₁ :=
        mul_le_mul h1 h2 (abs_nonneg _) (Finset.prod_nonneg fun r _ => hC1d_nn r)
      exact mul_le_mul h12 h3 (abs_nonneg _)
        (mul_nonneg (Finset.prod_nonneg fun r _ => hC1d_nn r) hM₁_nn)
    have hvol_boxI : ∀ (aa bb : Fin d → ℝ) (K : Finset (Fin d)),
        (∀ r, aa r ≤ bb r ∧ bb r - aa r ≤ U) →
        (volume.restrict (boxI aa bb K)).real Set.univ =
          ∏ r : Fin d, if r ∈ K then bb r - aa r else 1 := by
      intro aa bb K hK
      have h1 : (∫ _ in boxI aa bb K, (1 : ℝ)) = ∏ r : Fin d, if r ∈ K then bb r - aa r else 1 := by
        have hprod1 : (fun _ : Fin d → ℝ => (1 : ℝ)) = fun x => ∏ r : Fin d, (fun _ => (1 : ℝ)) (x r) := by
          ext _; simp
        rw [hprod1, boxI, setIntegral_univ_pi_prod
          (fun r => if r ∈ K then Set.Icc (aa r) (bb r) else Set.Icc (0 : ℝ) 1)
          (fun _ _ => (1 : ℝ)) (fun r => by split_ifs <;> exact measurableSet_Icc)]
        refine Finset.prod_congr rfl fun r _ => ?_
        by_cases hr : r ∈ K
        · simp only [hr, ↓reduceIte, setIntegral_const, smul_eq_mul, mul_one,
            Real.volume_real_Icc, max_eq_left (sub_nonneg.mpr (hK r).1)]
        · simp only [hr, ↓reduceIte, setIntegral_const, smul_eq_mul, mul_one,
            Real.volume_real_Icc, sub_zero, max_eq_left (by norm_num : (0 : ℝ) ≤ 1)]
      simpa [setIntegral_const, smul_eq_mul, mul_one] using h1
    have hmeas_disc : ∀ (aa bb : Fin d → ℝ) (PP : Finset (Fin d → ℝ)) (K : Finset (Fin d)),
        Measurable (boxDisc aa bb PP K) := by
      intro aa bb PP K; unfold boxDisc
      have h1 : Measurable (fun u : Fin d → ℝ => ((PP.filter fun p => ∀ r ∈ K, p r ≤ u r).card : ℝ)) := by
        have heq : (fun u : Fin d → ℝ => ((PP.filter fun p => ∀ r ∈ K, p r ≤ u r).card : ℝ)) =
            fun u => ∑ p ∈ PP, if ∀ r ∈ K, p r ≤ u r then (1 : ℝ) else 0 := by
          ext u; rw [Finset.card_filter, Nat.cast_sum]
          refine Finset.sum_congr rfl fun p _ => by by_cases h : ∀ r ∈ K, p r ≤ u r <;> simp [h]
        rw [heq]
        refine Finset.measurable_sum PP fun p _ => ?_
        have hS : MeasurableSet { u : Fin d → ℝ | ∀ r ∈ K, p r ≤ u r } := by
          have : { u : Fin d → ℝ | ∀ r ∈ K, p r ≤ u r } = ⋂ r ∈ K, { u : Fin d → ℝ | p r ≤ u r } := by
            ext u; simp
          rw [this]
          exact MeasurableSet.biInter K.countable_toSet fun r _ =>
            measurableSet_le measurable_const (measurable_pi_apply r)
        exact measurable_const.ite hS measurable_const
      have h2 : Measurable (fun u : Fin d → ℝ => ∏ r : Fin d, if r ∈ K then u r - aa r else bb r - aa r) :=
        Finset.measurable_prod _ fun r _ => by
          by_cases hr : r ∈ K
          · simp only [hr, ↓reduceIte]; exact (measurable_pi_apply r).sub measurable_const
          · simp only [hr, ↓reduceIte]; exact measurable_const
      exact h1.sub h2
    have : IsFiniteMeasure (volume.restrict (boxI a b I)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact (isCompact_boxI a b I).measure_lt_top⟩
    have : IsFiniteMeasure (volume.restrict (boxI a' b' J)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact (isCompact_boxI a' b' J).measure_lt_top⟩
    have hnorm_le : |∫ u in boxI a b I, ∫ v in boxI a' b' J,
        (∏ r : Fin d, gaussKern1D t b b' I J r (u r) (v r)) *
          boxDisc a b P I u * boxDisc a' b' P' J v| ≤
        Bconst * (volume.restrict (boxI a b I)).real Set.univ *
          (volume.restrict (boxI a' b' J)).real Set.univ := by
      rw [← Real.norm_eq_abs]
      have hck_prod : Continuous (fun p : (Fin d → ℝ) × (Fin d → ℝ) =>
          ∏ r : Fin d, gaussKern1D t b b' I J r (p.1 r) (p.2 r)) := by
        refine continuous_finsetProd _ fun r _ => ?_
        unfold gaussKern1D
        by_cases hi : r ∈ I <;> by_cases hj : r ∈ J <;> simp only [hi, hj, ↓reduceIte]
        · unfold gauss1D_dxdy; fun_prop
        · unfold gauss1D_dx; fun_prop
        · unfold gauss1D_dy; fun_prop
        · exact continuous_const
      have hprod_int : Integrable (fun p : (Fin d → ℝ) × (Fin d → ℝ) =>
          (∏ r : Fin d, gaussKern1D t b b' I J r (p.1 r) (p.2 r)) *
            boxDisc a b P I p.1 * boxDisc a' b' P' J p.2)
          ((volume.restrict (boxI a b I)).prod (volume.restrict (boxI a' b' J))) := by
        refine Integrable.mono' (integrable_const Bconst)
          ((hck_prod.measurable.mul ((hmeas_disc a b P I).comp measurable_fst)).mul
            ((hmeas_disc a' b' P' J).comp measurable_snd)).aestronglyMeasurable ?_
        rw [Measure.prod_restrict]
        filter_upwards [ae_restrict_mem ((measurableSet_boxI a b I).prod (measurableSet_boxI a' b' J))] with p hp
        exact hpt_le p.1 hp.1 p.2 hp.2
      rw [← integral_prod _ hprod_int]
      have hbd : ‖∫ p : (Fin d → ℝ) × (Fin d → ℝ),
            (∏ r : Fin d, gaussKern1D t b b' I J r (p.1 r) (p.2 r)) *
              boxDisc a b P I p.1 * boxDisc a' b' P' J p.2
            ∂((volume.restrict (boxI a b I)).prod (volume.restrict (boxI a' b' J)))‖ ≤
          Bconst * ((volume.restrict (boxI a b I)).prod (volume.restrict (boxI a' b' J))).real Set.univ :=
        norm_integral_le_of_norm_le_const (by
          rw [Measure.prod_restrict]
          filter_upwards [ae_restrict_mem ((measurableSet_boxI a b I).prod (measurableSet_boxI a' b' J))] with p hp
          exact hpt_le p.1 hp.1 p.2 hp.2)
      rw [Measure.real, ← Set.univ_prod_univ, Measure.prod_prod, ENNReal.toReal_mul] at hbd
      change ‖_‖ ≤ Bconst * ((volume.restrict (boxI a b I)) Set.univ).toReal *
        ((volume.restrict (boxI a' b' J)) Set.univ).toReal
      linarith
    have hvol_prod_le :
        (∏ r : Fin d, C1d r) * (volume.restrict (boxI a b I)).real Set.univ *
          (volume.restrict (boxI a' b' J)).real Set.univ ≤
        (10 * Real.pi) ^ d * ∏ r : Fin d, Real.exp (-(Real.pi / 8) * (sep r) ^ 2) := by
      have hpow10 : (10 * Real.pi) ^ d = ∏ _r : Fin d, (10 * Real.pi) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [hvol_boxI a b I hab, hvol_boxI a' b' J hab', ← Finset.prod_mul_distrib,
        ← Finset.prod_mul_distrib, hpow10, ← Finset.prod_mul_distrib]
      refine Finset.prod_le_prod₀ (fun r _ => by
        have := hC1d_nn r
        have h1 : 0 ≤ (if r ∈ I then b r - a r else 1) := by split_ifs <;> linarith [(hab r).1]
        have h2 : 0 ≤ (if r ∈ J then b' r - a' r else 1) := by split_ifs <;> linarith [(hab' r).1]
        positivity) fun r _ => ?_
      dsimp [C1d]
      have h1 : (if r ∈ I then U⁻¹ else 1) * (if r ∈ I then b r - a r else 1) ≤ 1 := by
        by_cases hi : r ∈ I
        · simp only [hi, ↓reduceIte]
          rw [inv_mul_le_iff₀ hU, mul_one]; exact (hab r).2
        · simp [hi]
      have h2 : (if r ∈ J then U⁻¹ else 1) * (if r ∈ J then b' r - a' r else 1) ≤ 1 := by
        by_cases hj : r ∈ J
        · simp only [hj, ↓reduceIte]
          rw [inv_mul_le_iff₀ hU, mul_one]; exact (hab' r).2
        · simp [hj]
      have h12 : ((if r ∈ I then U⁻¹ else 1) * (if r ∈ I then b r - a r else 1)) *
          ((if r ∈ J then U⁻¹ else 1) * (if r ∈ J then b' r - a' r else 1)) ≤ 1 := by
        have hn1 : 0 ≤ (if r ∈ I then U⁻¹ else 1) * (if r ∈ I then b r - a r else 1) := by
          split_ifs <;> nlinarith [(hab r).1, inv_nonneg.mpr hU.le]
        have hn2 : 0 ≤ (if r ∈ J then U⁻¹ else 1) * (if r ∈ J then b' r - a' r else 1) := by
          split_ifs <;> nlinarith [(hab' r).1, inv_nonneg.mpr hU.le]
        nlinarith
      have hrew : (if r ∈ I then U⁻¹ else 1) * (if r ∈ J then U⁻¹ else 1) *
            (10 * Real.pi * Real.exp (-(Real.pi / 8) * (sep r) ^ 2)) *
            (if r ∈ I then b r - a r else 1) * (if r ∈ J then b' r - a' r else 1) =
          (((if r ∈ I then U⁻¹ else 1) * (if r ∈ I then b r - a r else 1)) *
           ((if r ∈ J then U⁻¹ else 1) * (if r ∈ J then b' r - a' r else 1))) *
          (10 * Real.pi * Real.exp (-(Real.pi / 8) * (sep r) ^ 2)) := by ring
      rw [hrew]
      nlinarith [show 0 ≤ 10 * Real.pi * Real.exp (-(Real.pi / 8) * (sep r) ^ 2) by positivity]
    calc |∫ u in boxI a b I, ∫ v in boxI a' b' J,
            (∏ r : Fin d, gaussKern1D t b b' I J r (u r) (v r)) *
              boxDisc a b P I u * boxDisc a' b' P' J v|
        ≤ Bconst * (volume.restrict (boxI a b I)).real Set.univ *
            (volume.restrict (boxI a' b' J)).real Set.univ := hnorm_le
      _ = ((∏ r : Fin d, C1d r) * (volume.restrict (boxI a b I)).real Set.univ *
            (volume.restrict (boxI a' b' J)).real Set.univ) * (M₁ * M₂) := by
          dsimp [Bconst]; ring
      _ ≤ ((10 * Real.pi) ^ d * ∏ r : Fin d, Real.exp (-(Real.pi / 8) * (sep r) ^ 2)) * (M₁ * M₂) :=
          mul_le_mul_of_nonneg_right hvol_prod_le (mul_nonneg hM₁_nn hM₂_nn)
      _ = (10 * Real.pi) ^ d * M₁ * M₂ * ∏ r : Fin d, Real.exp (-(Real.pi / 8) * (sep r) ^ 2) := by ring
  calc |∑ I : Finset (Fin d), ∑ J : Finset (Fin d), (-1 : ℝ) ^ (I.card + J.card) *
          ∫ u in boxI a b I, ∫ v in boxI a' b' J,
            (∏ r : Fin d, gaussKern1D t b b' I J r (u r) (v r)) *
              boxDisc a b P I u * boxDisc a' b' P' J v|
      ≤ ∑ I : Finset (Fin d), ∑ J : Finset (Fin d),
          |(-1 : ℝ) ^ (I.card + J.card) *
            ∫ u in boxI a b I, ∫ v in boxI a' b' J,
              (∏ r : Fin d, gaussKern1D t b b' I J r (u r) (v r)) *
                boxDisc a b P I u * boxDisc a' b' P' J v| :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun I _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ _I : Finset (Fin d), ∑ _J : Finset (Fin d),
          (10 * Real.pi) ^ d * M₁ * M₂ * ∏ r : Fin d, Real.exp (-(Real.pi / 8) * (sep r) ^ 2) :=
        Finset.sum_le_sum fun I _ => Finset.sum_le_sum fun J _ => hterm I J
    _ = (40 * Real.pi) ^ d * M₁ * M₂ * ∏ r : Fin d, Real.exp (-(Real.pi / 8) * (sep r) ^ 2) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
        have h40 : ((2 : ℝ) ^ d) * ((2 : ℝ) ^ d) * (10 * Real.pi) ^ d = (40 * Real.pi) ^ d := by
          rw [← mul_pow, ← mul_pow]; congr 1; ring
        calc ((2 : ℝ) ^ d) * (((2 : ℝ) ^ d) * ((10 * Real.pi) ^ d * M₁ * M₂ *
              ∏ r : Fin d, Real.exp (-(Real.pi / 8) * (sep r) ^ 2)))
            = (((2 : ℝ) ^ d) * ((2 : ℝ) ^ d) * (10 * Real.pi) ^ d) * M₁ * M₂ *
              ∏ r : Fin d, Real.exp (-(Real.pi / 8) * (sep r) ^ 2) := by ring
          _ = (40 * Real.pi) ^ d * M₁ * M₂ *
              ∏ r : Fin d, Real.exp (-(Real.pi / 8) * (sep r) ^ 2) := by rw [h40]

end SphericalCrystallization
