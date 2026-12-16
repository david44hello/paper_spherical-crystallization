-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SphericalCrystallization.Core.Basic
public import SphericalCrystallization.Theorems.T01_RowIntegralBochner
public import SphericalCrystallization.Theorems.T02_MellinEpstein
public import SphericalCrystallization.Theorems.T03_GaussianSaturation
public import SphericalCrystallization.Theorems.T04_CriticalHypersingular
public import SphericalCrystallization.Theorems.T06_SubcriticalLog

@[expose] public section

namespace SphericalCrystallization

open scoped BigOperators Topology ENNReal Matrix Classical
open MeasureTheory Filter

/-! ### Part 2: Binary quadratic-form reduction (eq. 6.14) -/

theorem t07_part2_binary_quad_reduction (a b c : ℤ)
    (ha_even : Even a) (_hc_even : Even c) (ha_pos : 0 < a) (hac : a ≤ c)
    (hb : 2 * |b| ≤ a) (hdet : a * c - b ^ 2 = 3) :
    a = 2 ∧ (b = 1 ∨ b = -1) ∧ c = 2 := by
  have hb_sq : 4 * b ^ 2 ≤ a ^ 2 := by
    have h1 : (2 * |b|) ^ 2 ≤ a ^ 2 := by nlinarith [abs_nonneg b]
    have h2 : |b| ^ 2 = b ^ 2 := sq_abs b
    nlinarith
  have ha_sq : 3 * a ^ 2 ≤ 12 := by nlinarith
  have ha_le2 : a ≤ 2 := by nlinarith
  rcases ha_even with ⟨k, hk⟩
  have ha2 : a = 2 := by omega
  subst ha2
  have hb_abs : |b| ≤ 1 := by omega
  have hb_cases : b = -1 ∨ b = 0 ∨ b = 1 := by
    have := abs_le.mp hb_abs; omega
  rcases hb_cases with rfl | rfl | rfl
  · exact ⟨rfl, Or.inr rfl, by omega⟩
  · omega
  · exact ⟨rfl, Or.inl rfl, by omega⟩

/-! ### Part 4: Even-integral lattice covolume bound (eq. 6.12) -/

private lemma evenScale_pow_two_mul (d : ℕ) (hd : MagicDim d) :
    (evenScale d) ^ (2 * d) = if d = 2 then 3 else 1 := by
  rcases hd with rfl | rfl | rfl
  · simp only [evenScale, ↓reduceIte]
    have h1 : ((3 : ℝ) ^ ((1 : ℝ) / 4)) ^ (2 * 2 : ℕ) =
        ((3 : ℝ) ^ ((1 : ℝ) / 4)) ^ ((4 : ℕ) : ℝ) := by norm_cast
    rw [h1, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  · simp [evenScale]
  · simp [evenScale]

private lemma inner_eq_col_dotProduct {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (j₁ j₂ : Fin d) :
    @inner ℝ _ _
      ((EuclideanSpace.equiv (Fin d) ℝ).symm (fun i => M i j₁))
      ((EuclideanSpace.equiv (Fin d) ℝ).symm (fun i => M i j₂)) =
    (Mᵀ * M) j₁ j₂ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, Matrix.mul_apply, Matrix.transpose_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  change M i j₂ * M i j₁ = M i j₁ * M i j₂
  exact mul_comm _ _

theorem t07_part4_even_integral_covolume (d : ℕ) (B : Matrix (Fin d) (Fin d) ℝ)
    (hd : MagicDim d) (hB : B.det ≠ 0)
    (hdiag : ∀ j : Fin d, ∃ k : ℤ,
      ‖evenScale d • (EuclideanSpace.equiv (Fin d) ℝ).symm (fun i => B i j)‖ ^ 2 =
        2 * (k : ℝ))
    (hgram : ∀ j₁ j₂ : Fin d, ∃ k : ℤ,
      @inner ℝ _ _
        (evenScale d • (EuclideanSpace.equiv (Fin d) ℝ).symm (fun i => B i j₁))
        (evenScale d • (EuclideanSpace.equiv (Fin d) ℝ).symm (fun i => B i j₂)) =
        (k : ℝ)) :
    (1 : ℝ) ≤ |B.det| := by
  let α : ℝ := evenScale d
  let M : Matrix (Fin d) (Fin d) ℝ := α • B
  choose P hP using hgram
  have hcol : ∀ j : Fin d,
      α • (EuclideanSpace.equiv (Fin d) ℝ).symm (fun i => B i j) =
        (EuclideanSpace.equiv (Fin d) ℝ).symm (fun i => M i j) := by
    intro j; ext i; simp [M, α]
  have hG_eq : Mᵀ * M = (Matrix.of P).map (Int.castRingHom ℝ) := by
    ext j₁ j₂
    rw [← inner_eq_col_dotProduct M j₁ j₂, ← hcol j₁, ← hcol j₂, hP j₁ j₂]
    simp
  have hdet_G : (((Matrix.of P).det : ℤ) : ℝ) = α ^ (2 * d) * B.det ^ 2 := by
    have h1 : (Mᵀ * M).det = ((Matrix.of P).map (Int.castRingHom ℝ)).det :=
      congr_arg Matrix.det hG_eq
    have hmap_det : ((Matrix.of P).map (Int.castRingHom ℝ)).det = (((Matrix.of P).det : ℤ) : ℝ) := by
      simpa using (RingHom.map_det (Int.castRingHom ℝ) (Matrix.of P)).symm
    rw [Matrix.det_mul, Matrix.det_transpose, hmap_det] at h1
    simp only [M, Matrix.det_smul, Fintype.card_fin] at h1
    have hpow : (α ^ d * B.det) * (α ^ d * B.det) = α ^ (2 * d) * B.det ^ 2 := by
      rw [show 2 * d = d + d by omega, pow_add]; ring
    linarith
  have hα_pos : 0 < α := by
    dsimp [α, evenScale]
    split_ifs
    · exact Real.rpow_pos_of_pos (by norm_num) _
    · norm_num
  have hdet_P_pos : (0 : ℤ) < (Matrix.of P).det := by
    have hpos : (0 : ℝ) < (((Matrix.of P).det : ℤ) : ℝ) := by
      rw [hdet_G]; exact mul_pos (pow_pos hα_pos _) (sq_pos_of_ne_zero hB)
    exact_mod_cast hpos
  have hdet_sq_ge : (1 : ℝ) ≤ B.det ^ 2 := by
    rcases hd with rfl | rfl | rfl
    · -- `d = 2`: diagonal entries of `P` are even, so `det P ≡ 0 or 3 (mod 4)`, hence `det P ≥ 3`
      have hdiag_even : ∀ j : Fin 2, Even (P j j) := by
        intro j
        rcases hdiag j with ⟨k, hk⟩
        have hinner := hP j j
        rw [real_inner_self_eq_norm_sq] at hinner
        have heq : (P j j : ℝ) = 2 * (k : ℝ) := by linarith
        have heq_int : P j j = 2 * k := by exact_mod_cast heq
        exact ⟨k, by omega⟩
      have hdet_formula : (Matrix.of P).det = P 0 0 * P 1 1 - P 0 1 * P 1 0 := by
        simp [Matrix.det_fin_two]
      have hsym : P 0 1 = P 1 0 := by
        have h1 := hP 0 1
        have h2 := hP 1 0
        rw [real_inner_comm] at h1
        have : (P 0 1 : ℝ) = (P 1 0 : ℝ) := by linarith
        exact_mod_cast this
      rcases hdiag_even 0 with ⟨k0, hk0⟩
      rcases hdiag_even 1 with ⟨k1, hk1⟩
      have hdet_ge3 : (3 : ℤ) ≤ (Matrix.of P).det := by
        have hmod : (Matrix.of P).det = 4 * (k0 * k1) - P 0 1 ^ 2 := by
          rw [hdet_formula, hsym, hk0, hk1]; ring
        have hsq_mod : P 0 1 ^ 2 % 4 = 0 ∨ P 0 1 ^ 2 % 4 = 1 := by
          rcases Int.even_or_odd (P 0 1) with ⟨m, hm⟩ | ⟨m, hm⟩
          · left
            have : P 0 1 ^ 2 = 4 * (m * m) := by rw [hm]; ring
            omega
          · right
            have : P 0 1 ^ 2 = 4 * (m * m + m) + 1 := by rw [hm]; ring
            omega
        omega
      have h3 : (3 : ℝ) ≤ α ^ (2 * 2) * B.det ^ 2 := by
        rw [← hdet_G]; exact_mod_cast hdet_ge3
      have hα4 : α ^ (2 * 2) = 3 := by simpa [α] using evenScale_pow_two_mul 2 (Or.inl rfl)
      rw [hα4] at h3
      linarith
    · have hge1 : (1 : ℤ) ≤ (Matrix.of P).det := by omega
      have h1 : (1 : ℝ) ≤ α ^ (2 * 8) * B.det ^ 2 := by rw [← hdet_G]; exact_mod_cast hge1
      have hα1 : α ^ (2 * 8) = 1 := by simpa [α] using evenScale_pow_two_mul 8 (Or.inr (Or.inl rfl))
      rw [hα1, one_mul] at h1; exact h1
    · have hge1 : (1 : ℤ) ≤ (Matrix.of P).det := by omega
      have h1 : (1 : ℝ) ≤ α ^ (2 * 24) * B.det ^ 2 := by rw [← hdet_G]; exact_mod_cast hge1
      have hα1 : α ^ (2 * 24) = 1 := by simpa [α] using evenScale_pow_two_mul 24 (Or.inr (Or.inr rfl))
      rw [hα1, one_mul] at h1; exact h1
  nlinarith [sq_abs B.det, abs_nonneg B.det]

/-! ### Part 3: Unconditional `d = 2` uniqueness of `A_2` among even-integral lattices -/

private lemma triangular_gram :
    let e0 := triangularLattice.point ![1, 0]
    let e1 := triangularLattice.point ![0, 1]
    ‖e0‖ ^ 2 = 2 / Real.sqrt 3 ∧
    ‖e1‖ ^ 2 = 2 / Real.sqrt 3 ∧
    @inner ℝ _ _ e0 e1 = 1 / Real.sqrt 3 := by
  have hsqrt3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h2_pos : (0 : ℝ) ≤ 2 / Real.sqrt 3 := by positivity
  have hsq : hexMinDist ^ 2 = 2 / Real.sqrt 3 := Real.sq_sqrt h2_pos
  have he0 : triangularLattice.point ![1, 0] =
      (EuclideanSpace.equiv (Fin 2) ℝ).symm ![hexMinDist, 0] := by
    ext i; fin_cases i <;>
      simp [UnitLattice.point, triangularLattice, triangularBasis, dotProduct]
  have he1 : triangularLattice.point ![0, 1] =
      (EuclideanSpace.equiv (Fin 2) ℝ).symm ![hexMinDist / 2, hexMinDist * Real.sqrt 3 / 2] := by
    ext i; fin_cases i <;>
      simp [UnitLattice.point, triangularLattice, triangularBasis, dotProduct]
  refine ⟨?_, ?_, ?_⟩
  · rw [he0, EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    change hexMinDist ^ 2 + 0 ^ 2 = 2 / Real.sqrt 3
    linarith
  · rw [he1, EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    change (hexMinDist / 2) ^ 2 + (hexMinDist * Real.sqrt 3 / 2) ^ 2 = 2 / Real.sqrt 3
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    calc (hexMinDist / 2) ^ 2 + (hexMinDist * Real.sqrt 3 / 2) ^ 2
        = hexMinDist ^ 2 * (1 + Real.sqrt 3 ^ 2) / 4 := by ring
      _ = (2 / Real.sqrt 3) * (1 + 3) / 4 := by rw [hsq, h3]
      _ = 2 / Real.sqrt 3 := by ring
  · rw [he0, he1, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, Fin.sum_univ_two]
    change (hexMinDist / 2) * hexMinDist + (hexMinDist * Real.sqrt 3 / 2) * 0 = 1 / Real.sqrt 3
    calc (hexMinDist / 2) * hexMinDist + (hexMinDist * Real.sqrt 3 / 2) * 0
        = hexMinDist ^ 2 / 2 := by ring
      _ = (2 / Real.sqrt 3) / 2 := by rw [hsq]
      _ = 1 / Real.sqrt 3 := by ring

theorem t07_part3_dim2_uniqueness (L : UnitLattice 2)
    (heven : ∀ n : Fin 2 → ℤ, ∃ k : ℤ, ‖evenScale 2 • L.point n‖ ^ 2 = 2 * (k : ℝ)) :
    L.IsIsometric triangularLattice := by
  let α : ℝ := evenScale 2
  have hα_pos : 0 < α := Real.rpow_pos_of_pos (by norm_num) _
  have hα_sq : α ^ 2 = Real.sqrt 3 := by
    have h1 : α ^ 2 = (3 : ℝ) ^ ((1 : ℝ) / 2) := by
      dsimp [α, evenScale]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
      norm_num
    rw [h1, Real.sqrt_eq_rpow]
  have hα_four : α ^ 4 = 3 := by
    calc α ^ 4 = (α ^ 2) ^ 2 := by ring
      _ = Real.sqrt 3 ^ 2 := by rw [hα_sq]
      _ = 3 := Real.sq_sqrt (by norm_num)
  have hL_det : L.basis.det ≠ 0 := by
    intro h0; have := L.det_abs_one; rw [h0, abs_zero] at this; norm_num at this
  have hL_unit : IsUnit L.basis.det := isUnit_iff_ne_zero.mpr hL_det
  have hpt_inj : Function.Injective L.point := by
    intro n₁ n₂ heq
    have hmv : L.basis.mulVec (fun i => (n₁ i : ℝ)) = L.basis.mulVec (fun i => (n₂ i : ℝ)) :=
      (EuclideanSpace.equiv (Fin 2) ℝ).symm.injective heq
    have hinv := congr_arg L.basis⁻¹.mulVec hmv
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hL_unit,
      Matrix.one_mulVec, Matrix.one_mulVec] at hinv
    ext i
    have := congr_fun hinv i
    exact Int.cast_injective this
  have hpt_ne0 : ∀ n : Fin 2 → ℤ, n ≠ 0 → L.point n ≠ 0 := by
    intro n hn h0
    apply hn
    apply hpt_inj
    rw [h0]
    ext i; fin_cases i <;> simp [UnitLattice.point]
  -- Pick `n₁ ≠ 0` minimizing the positive integer `k` with `‖α • L.point n‖^2 = 2 * k`
  have hex_k : ∃ k : ℕ, 0 < k ∧ ∃ n : Fin 2 → ℤ, n ≠ 0 ∧ ‖α • L.point n‖ ^ 2 = 2 * (k : ℝ) := by
    let e0 : Fin 2 → ℤ := ![1, 0]
    have he0_ne : e0 ≠ 0 := by intro h; have := congr_fun h 0; simp [e0] at this
    rcases heven e0 with ⟨k, hk⟩
    have hpos : (0 : ℝ) < ‖α • L.point e0‖ ^ 2 :=
      sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (smul_ne_zero hα_pos.ne' (hpt_ne0 e0 he0_ne)))
    have hk_pos : (0 : ℤ) < k := by
      have : (0 : ℝ) < (k : ℝ) := by linarith
      exact_mod_cast this
    refine ⟨k.toNat, by omega, e0, he0_ne, ?_⟩
    have hcast : ((k.toNat : ℕ) : ℝ) = (k : ℝ) := by
      have : (k.toNat : ℤ) = k := Int.toNat_of_nonneg hk_pos.le
      exact_mod_cast this
    rw [hk, hcast]
  let kmin : ℕ := Nat.find hex_k
  have hkmin_spec := Nat.find_spec hex_k
  have hkmin_pos : 0 < kmin := hkmin_spec.1
  rcases hkmin_spec.2 with ⟨n₁, hn₁_ne, hn₁_norm⟩
  have hmin_prop : ∀ n : Fin 2 → ℤ, n ≠ 0 → 2 * (kmin : ℝ) ≤ ‖α • L.point n‖ ^ 2 := by
    intro n hn
    rcases heven n with ⟨k, hk⟩
    have hpos : (0 : ℝ) < ‖α • L.point n‖ ^ 2 :=
      sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (smul_ne_zero hα_pos.ne' (hpt_ne0 n hn)))
    have hk_pos : (0 : ℤ) < k := by
      have : (0 : ℝ) < (k : ℝ) := by linarith
      exact_mod_cast this
    have hcast : ((k.toNat : ℕ) : ℝ) = (k : ℝ) := by
      have : (k.toNat : ℤ) = k := Int.toNat_of_nonneg hk_pos.le
      exact_mod_cast this
    have hle : kmin ≤ k.toNat :=
      Nat.find_min' hex_k ⟨by omega, n, hn, by rw [hk, hcast]⟩
    have hle' : (kmin : ℝ) ≤ (k : ℝ) := by
      have : (kmin : ℤ) ≤ k := by omega
      exact_mod_cast this
    linarith
  -- `n₁` is primitive: `Int.gcd (n₁ 0) (n₁ 1) = 1`
  have hgcd1 : Int.gcd (n₁ 0) (n₁ 1) = 1 := by
    set g := Int.gcd (n₁ 0) (n₁ 1)
    have hg_pos : 0 < g := by
      rcases Nat.eq_zero_or_pos g with hg0 | hgpos
      · exfalso; apply hn₁_ne
        have h0 := Int.gcd_eq_zero_iff.mp hg0
        ext i; fin_cases i <;> [exact h0.1; exact h0.2]
      · exact hgpos
    by_contra hne1
    have hg_ge2 : 2 ≤ g := by omega
    have h0dvd : (g : ℤ) ∣ n₁ 0 := Int.gcd_dvd_left (n₁ 0) (n₁ 1)
    have h1dvd : (g : ℤ) ∣ n₁ 1 := Int.gcd_dvd_right (n₁ 0) (n₁ 1)
    rcases h0dvd with ⟨q0, hq0⟩
    rcases h1dvd with ⟨q1, hq1⟩
    let q : Fin 2 → ℤ := ![q0, q1]
    have hq_eq : n₁ = (g : ℤ) • q := by
      ext i; fin_cases i <;> simp [q, hq0, hq1]
    have hq_ne : q ≠ 0 := by
      intro h0; apply hn₁_ne; rw [hq_eq, h0, smul_zero]
    have hpt_scale : L.point n₁ = (g : ℝ) • L.point q := by
      ext i
      show L.basis.mulVec (fun j => (n₁ j : ℝ)) i = (g : ℝ) * L.basis.mulVec (fun j => (q j : ℝ)) i
      have h0 : n₁ 0 = (g : ℤ) * q 0 := by rw [hq_eq]; rfl
      have h1 : n₁ 1 = (g : ℤ) * q 1 := by rw [hq_eq]; rfl
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h0, h1, Int.cast_mul, Int.cast_natCast]
      ring
    have hnorm_scale : ‖α • L.point n₁‖ ^ 2 = (g : ℝ) ^ 2 * ‖α • L.point q‖ ^ 2 := by
      rw [hpt_scale, smul_comm, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg g),
        mul_pow]
    have hmin_q := hmin_prop q hq_ne
    have hg2 : (4 : ℝ) ≤ (g : ℝ) ^ 2 := by
      have : (2 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg_ge2
      nlinarith
    have hkmin_pos_r : (0 : ℝ) < (kmin : ℝ) := by exact_mod_cast hkmin_pos
    nlinarith
  -- Complete `n₁` to a unimodular `ℤ`-basis `(n₁, n₂₀)` via Bezout
  have hbez : (n₁ 0) * Int.gcdA (n₁ 0) (n₁ 1) + (n₁ 1) * Int.gcdB (n₁ 0) (n₁ 1) = 1 := by
    have := Int.gcd_eq_gcd_ab (n₁ 0) (n₁ 1)
    rw [hgcd1] at this
    exact_mod_cast this.symm
  let n₂₀ : Fin 2 → ℤ := ![-Int.gcdB (n₁ 0) (n₁ 1), Int.gcdA (n₁ 0) (n₁ 1)]
  -- Polarization: `⟨α • L.point n₁, α • L.point n₂₀⟩` is an integer
  have hinner_int : ∀ x y : Fin 2 → ℤ, ∃ t : ℤ,
      @inner ℝ _ _ (α • L.point x) (α • L.point y) = (t : ℝ) := by
    intro x y
    rcases heven (x + y) with ⟨k1, hk1⟩
    rcases heven x with ⟨k2, hk2⟩
    rcases heven y with ⟨k3, hk3⟩
    have hadd : L.point (x + y) = L.point x + L.point y := by
      ext i
      show L.basis.mulVec (fun j => ((x + y) j : ℝ)) i =
        L.basis.mulVec (fun j => (x j : ℝ)) i + L.basis.mulVec (fun j => (y j : ℝ)) i
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.add_apply, Int.cast_add]; ring
    have hpol : ‖α • L.point x + α • L.point y‖ ^ 2 =
        ‖α • L.point x‖ ^ 2 + 2 * @inner ℝ _ _ (α • L.point x) (α • L.point y) +
          ‖α • L.point y‖ ^ 2 := norm_add_sq_real _ _
    rw [← smul_add, ← hadd] at hpol
    refine ⟨k1 - k2 - k3, ?_⟩
    push_cast; linarith
  rcases hinner_int n₁ n₂₀ with ⟨b₀, hb₀⟩
  let a : ℤ := 2 * (kmin : ℤ)
  have ha_pos : 0 < a := by omega
  have ha_even : Even a := ⟨kmin, by omega⟩
  -- Choose `m : ℤ` minimizing `|b₀ - m * a|` so `2 * |b₀ - m * a| ≤ a`
  let m : ℤ := (2 * b₀ + a) / (2 * a)
  let b : ℤ := b₀ - m * a
  have hb_red : 2 * |b| ≤ a := by
    have h2a_pos : 0 < 2 * a := by omega
    have hdiv := Int.emod_add_mul_ediv (2 * b₀ + a) (2 * a)
    have hmod_nn : 0 ≤ (2 * b₀ + a) % (2 * a) := Int.emod_nonneg _ h2a_pos.ne'
    have hmod_lt : (2 * b₀ + a) % (2 * a) < 2 * a := Int.emod_lt_of_pos _ h2a_pos
    have h2b : 2 * b = (2 * b₀ + a) % (2 * a) - a := by
      dsimp [b, m]; linarith
    have habs : |2 * b| ≤ a := by rw [abs_le]; constructor <;> linarith
    have : 2 * |b| = |2 * b| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℤ) < 2)]
    linarith
  let n₂ : Fin 2 → ℤ := fun i => n₂₀ i - m * n₁ i
  have hdet_U : n₁ 0 * n₂ 1 - n₁ 1 * n₂ 0 = 1 := by
    simp only [n₂, n₂₀, Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith
  have hn₂_ne : n₂ ≠ 0 := by
    intro h0; rw [h0] at hdet_U; simp at hdet_U
  rcases heven n₂ with ⟨kc, hkc⟩
  let c : ℤ := 2 * kc
  have hc_even : Even c := ⟨kc, by omega⟩
  have hac : a ≤ c := by
    have h1 := hmin_prop n₂ hn₂_ne
    have h2 : (a : ℝ) ≤ (c : ℝ) := by dsimp [a, c]; push_cast; linarith
    exact_mod_cast h2
  have hb_inner : @inner ℝ _ _ (α • L.point n₁) (α • L.point n₂) = (b : ℝ) := by
    have hsub : L.point n₂ = L.point n₂₀ - (m : ℝ) • L.point n₁ := by
      ext i
      show L.basis.mulVec (fun j => (n₂ j : ℝ)) i =
        L.basis.mulVec (fun j => (n₂₀ j : ℝ)) i - (m : ℝ) * L.basis.mulVec (fun j => (n₁ j : ℝ)) i
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, n₂, Int.cast_sub, Int.cast_mul]
      ring
    rw [hsub, smul_sub, inner_sub_right, hb₀, smul_comm α (m : ℝ), inner_smul_right,
      real_inner_self_eq_norm_sq, hn₁_norm]
    dsimp [b, a, kmin]; push_cast; ring
  -- Compute determinant of the Gram matrix of `(α • L.point n₁, α • L.point n₂)`
  let U : Matrix (Fin 2) (Fin 2) ℤ := !![n₁ 0, n₂ 0; n₁ 1, n₂ 1]
  have hU_det : U.det = 1 := by
    simp only [U, Matrix.det_fin_two_of]
    linarith
  let M : Matrix (Fin 2) (Fin 2) ℝ := α • (L.basis * U.map (Int.castRingHom ℝ))
  have hM_col0 : (EuclideanSpace.equiv (Fin 2) ℝ).symm (fun i => M i 0) = α • L.point n₁ := by
    ext i
    show M i 0 = α * L.basis.mulVec (fun j => (n₁ j : ℝ)) i
    simp [M, U, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hM_col1 : (EuclideanSpace.equiv (Fin 2) ℝ).symm (fun i => M i 1) = α • L.point n₂ := by
    ext i
    show M i 1 = α * L.basis.mulVec (fun j => (n₂ j : ℝ)) i
    simp [M, U, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hG_mat : Mᵀ * M = !![(a : ℝ), (b : ℝ); (b : ℝ), (c : ℝ)] := by
    ext i j
    rw [← inner_eq_col_dotProduct M i j]
    fin_cases i <;> fin_cases j <;> dsimp only <;> simp only [Fin.zero_eta, Fin.mk_one]
    · rw [hM_col0, real_inner_self_eq_norm_sq, hn₁_norm]; simp [a, kmin]
    · rw [hM_col0, hM_col1, hb_inner]; simp
    · rw [hM_col1, hM_col0, real_inner_comm, hb_inner]; simp
    · rw [hM_col1, real_inner_self_eq_norm_sq, hkc]; simp [c]
  have hdet_eq3 : a * c - b ^ 2 = 3 := by
    have h1 := congr_arg Matrix.det hG_mat
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_fin_two_of] at h1
    have hU_map_det : (U.map (Int.castRingHom ℝ)).det = 1 := by
      have hmap : (U.map (Int.castRingHom ℝ)).det = (U.det : ℝ) := by
        simpa using (RingHom.map_det (Int.castRingHom ℝ) U).symm
      rw [hmap, hU_det, Int.cast_one]
    have hM_det : M.det ^ 2 = 3 := by
      simp only [M, Matrix.det_smul, Fintype.card_fin, Matrix.det_mul, hU_map_det, mul_one]
      have hB2 : L.basis.det ^ 2 = 1 := by
        rw [← sq_abs, L.det_abs_one, one_pow]
      calc (α ^ 2 * L.basis.det) ^ 2 = α ^ 4 * L.basis.det ^ 2 := by ring
        _ = 3 * 1 := by rw [hα_four, hB2]
        _ = 3 := mul_one 3
    have hreal : ((a * c - b ^ 2 : ℤ) : ℝ) = 3 := by
      push_cast; nlinarith [h1, hM_det]
    exact_mod_cast hreal
  -- Apply Part 2!
  rcases t07_part2_binary_quad_reduction a b c ha_even hc_even ha_pos hac hb_red hdet_eq3 with
    ⟨ha2, hb1, hc2⟩
  -- Flip sign of `n₂` if `b = -1` so that `⟨v₁, v₂'⟩ = 1`
  let sgn : ℤ := if b = 1 then 1 else -1
  let n₂' : Fin 2 → ℤ := fun i => sgn * n₂ i
  let U' : Matrix (Fin 2) (Fin 2) ℤ := !![n₁ 0, n₂' 0; n₁ 1, n₂' 1]
  have hU'_det_abs : |U'.det| = 1 := by
    have hdet' : U'.det = sgn * U.det := by
      simp only [U', U, n₂', Matrix.det_fin_two_of]
      ring
    rw [hdet', hU_det, mul_one]
    dsimp [sgn]; split_ifs <;> norm_num
  -- Now `w0 = L.point n₁`, `w1 = L.point n₂'` have exact triangular Gram matrix!
  let w0 : Euc 2 := L.point n₁
  let w1 : Euc 2 := L.point n₂'
  have hw0_sq : ‖w0‖ ^ 2 = 2 / Real.sqrt 3 := by
    have h1 : α ^ 2 * ‖w0‖ ^ 2 = 2 := by
      have : ‖α • w0‖ ^ 2 = α ^ 2 * ‖w0‖ ^ 2 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hα_pos, mul_pow]
      have ha_r : (a : ℝ) = 2 := by exact_mod_cast ha2
      have hk_r : (2 : ℝ) * (kmin : ℝ) = 2 := by dsimp [a] at ha_r; push_cast at ha_r; linarith
      linarith [hn₁_norm]
    rw [hα_sq] at h1
    have hsqrt3_ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [hsqrt3_ne]; linarith
  have hw1_sq : ‖w1‖ ^ 2 = 2 / Real.sqrt 3 := by
    have hpt_sgn : w1 = (sgn : ℝ) • L.point n₂ := by
      ext i
      show L.basis.mulVec (fun j => ((sgn * n₂ j : ℤ) : ℝ)) i =
        (sgn : ℝ) * L.basis.mulVec (fun j => (n₂ j : ℝ)) i
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Int.cast_mul]; ring
    have hsgn_sq : (sgn : ℝ) ^ 2 = 1 := by dsimp [sgn]; split_ifs <;> norm_num
    have h1 : α ^ 2 * ‖w1‖ ^ 2 = 2 := by
      have : ‖α • L.point n₂‖ ^ 2 = α ^ 2 * ‖L.point n₂‖ ^ 2 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hα_pos, mul_pow]
      have h2 : ‖w1‖ ^ 2 = ‖L.point n₂‖ ^ 2 := by
        rw [hpt_sgn, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hsgn_sq, one_mul]
      have hc_r : (c : ℝ) = 2 := by exact_mod_cast hc2
      have hkc_r : (2 : ℝ) * (kc : ℝ) = 2 := by dsimp [c] at hc_r; push_cast at hc_r; linarith
      have hkc' : ‖α • L.point n₂‖ ^ 2 = 2 * (kc : ℝ) := hkc
      rw [h2]; linarith
    rw [hα_sq] at h1
    have hsqrt3_ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [hsqrt3_ne]; linarith
  have hw01 : @inner ℝ _ _ w0 w1 = 1 / Real.sqrt 3 := by
    have hpt_sgn : w1 = (sgn : ℝ) • L.point n₂ := by
      ext i
      show L.basis.mulVec (fun j => ((sgn * n₂ j : ℤ) : ℝ)) i =
        (sgn : ℝ) * L.basis.mulVec (fun j => (n₂ j : ℝ)) i
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Int.cast_mul]; ring
    have hsb : (sgn : ℝ) * (b : ℝ) = 1 := by
      rcases hb1 with h | h <;> simp [sgn, h]
    have h1 : α ^ 2 * @inner ℝ _ _ w0 w1 = 1 := by
      rw [hpt_sgn, inner_smul_right]
      have h2 : @inner ℝ _ _ (α • w0) (α • L.point n₂) = α ^ 2 * @inner ℝ _ _ w0 (L.point n₂) := by
        rw [inner_smul_left, inner_smul_right]; simp [sq, mul_assoc]
      have h3 : (b : ℝ) = α ^ 2 * @inner ℝ _ _ w0 (L.point n₂) := by
        rw [← h2]; exact hb_inner.symm
      calc α ^ 2 * ((sgn : ℝ) * @inner ℝ _ _ w0 (L.point n₂))
          = (sgn : ℝ) * (α ^ 2 * @inner ℝ _ _ w0 (L.point n₂)) := by ring
        _ = (sgn : ℝ) * (b : ℝ) := by rw [← h3]
        _ = 1 := hsb
    rw [hα_sq] at h1
    have hsqrt3_ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [hsqrt3_ne]; linarith
  -- Construct orthogonal matrix `Q = triangularBasis * (L.basis * U')⁻¹`
  let B' : Matrix (Fin 2) (Fin 2) ℝ := L.basis * U'.map (Int.castRingHom ℝ)
  have hB'_det : |B'.det| = 1 := by
    have hmap : (U'.map (Int.castRingHom ℝ)).det = (U'.det : ℝ) := by
      simpa using (RingHom.map_det (Int.castRingHom ℝ) U').symm
    rw [Matrix.det_mul, hmap, abs_mul, L.det_abs_one, one_mul]
    exact_mod_cast hU'_det_abs
  have hB'_unit : IsUnit B'.det := by
    rw [isUnit_iff_ne_zero]; intro h0; rw [h0, abs_zero] at hB'_det; norm_num at hB'_det
  let Q : Matrix (Fin 2) (Fin 2) ℝ := triangularBasis * B'⁻¹
  have hB'_gram : B'ᵀ * B' = triangularBasisᵀ * triangularBasis := by
    have htr := triangular_gram
    have hB'0 : (EuclideanSpace.equiv (Fin 2) ℝ).symm (fun i => B' i 0) = w0 := by
      ext i
      show B' i 0 = L.basis.mulVec (fun j => (n₁ j : ℝ)) i
      simp [B', U', Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hB'1 : (EuclideanSpace.equiv (Fin 2) ℝ).symm (fun i => B' i 1) = w1 := by
      ext i
      show B' i 1 = L.basis.mulVec (fun j => (n₂' j : ℝ)) i
      simp [B', U', Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hT0 : (EuclideanSpace.equiv (Fin 2) ℝ).symm (fun i => triangularBasis i 0) =
        triangularLattice.point ![1, 0] := by
      ext i; fin_cases i <;>
        simp [UnitLattice.point, triangularLattice, triangularBasis, dotProduct]
    have hT1 : (EuclideanSpace.equiv (Fin 2) ℝ).symm (fun i => triangularBasis i 1) =
        triangularLattice.point ![0, 1] := by
      ext i; fin_cases i <;>
        simp [UnitLattice.point, triangularLattice, triangularBasis, dotProduct]
    ext i j
    rw [← inner_eq_col_dotProduct B' i j, ← inner_eq_col_dotProduct triangularBasis i j]
    fin_cases i <;> fin_cases j <;> dsimp only <;> simp only [Fin.zero_eta, Fin.mk_one]
    · rw [hB'0, hT0, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hw0_sq, htr.1]
    · rw [hB'0, hB'1, hT0, hT1, hw01, htr.2.2]
    · rw [hB'1, hB'0, hT1, hT0, real_inner_comm w0 w1,
        real_inner_comm (triangularLattice.point ![1, 0]) (triangularLattice.point ![0, 1]),
        hw01, htr.2.2]
    · rw [hB'1, hT1, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hw1_sq, htr.2.1]
  have hQ_orth : Qᵀ * Q = 1 := by
    dsimp [Q]
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc triangularBasisᵀ,
      ← hB'_gram, Matrix.mul_assoc, Matrix.mul_nonsing_inv B' hB'_unit, Matrix.mul_one,
      ← Matrix.transpose_mul, Matrix.mul_nonsing_inv B' hB'_unit, Matrix.transpose_one]
  have hQ_unit : IsUnit Q.det := by
    rw [isUnit_iff_ne_zero]; intro h0
    have h1 := congr_arg Matrix.det hQ_orth
    rw [Matrix.det_mul, Matrix.det_transpose, h0, mul_zero, Matrix.det_one] at h1
    norm_num at h1
  let linQ : Euc 2 ≃ₗ[ℝ] Euc 2 :=
    (EuclideanSpace.equiv (Fin 2) ℝ).toLinearEquiv.trans
      ((Matrix.toLin'OfInv (Matrix.nonsing_inv_mul Q hQ_unit) (Matrix.mul_nonsing_inv Q hQ_unit)).trans
        (EuclideanSpace.equiv (Fin 2) ℝ).toLinearEquiv.symm)
  have hlinQ_apply : ∀ x : Euc 2, (linQ x).ofLp = Q.mulVec x.ofLp := fun x => rfl
  have hlinQ_norm : ∀ x : Euc 2, ‖linQ x‖ = ‖x‖ := by
    intro x
    have hsq : ‖linQ x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
        EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
      simp only [star_trivial, hlinQ_apply]
      have h1 : dotProduct (Q.mulVec x.ofLp) (Q.mulVec x.ofLp) =
          dotProduct x.ofLp ((Qᵀ * Q).mulVec x.ofLp) := by
        simp [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
        ring
      rw [h1, hQ_orth, Matrix.one_mulVec]
    nlinarith [norm_nonneg (linQ x), norm_nonneg x]
  let O : Euc 2 ≃ₗᵢ[ℝ] Euc 2 := { linQ with norm_map' := hlinQ_norm }
  refine ⟨O, ?_⟩
  ext y
  simp only [Set.mem_image, UnitLattice.pointSet, Set.mem_range]
  have hQB' : Q * B' = triangularBasis := by
    dsimp [Q]; rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul B' hB'_unit, Matrix.mul_one]
  have hU'_inv : ∃ Uinv : Matrix (Fin 2) (Fin 2) ℤ, U' * Uinv = 1 ∧ Uinv * U' = 1 := by
    let s := U'.det
    have hs : s = 1 ∨ s = -1 := by
      have := abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp hU'_det_abs
      exact this
    let Uinv : Matrix (Fin 2) (Fin 2) ℤ := s • Matrix.adjugate U'
    have hmul1 : U' * Uinv = 1 := by
      dsimp [Uinv]
      rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul]
      have hs2 : s * s = 1 := by rcases hs with h | h <;> rw [h] <;> norm_num
      rw [hs2, one_smul]
    have hmul2 : Uinv * U' = 1 := by
      dsimp [Uinv]
      rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul]
      have hs2 : s * s = 1 := by rcases hs with h | h <;> rw [h] <;> norm_num
      rw [hs2, one_smul]
    exact ⟨Uinv, hmul1, hmul2⟩
  rcases hU'_inv with ⟨Uinv, hUUinv, hUinvU⟩
  constructor
  · rintro ⟨_, ⟨n, rfl⟩, rfl⟩
    refine ⟨Uinv.mulVec n, ?_⟩
    ext i
    have hO : (O (L.point n)).ofLp = Q.mulVec (L.basis.mulVec (fun j => (n j : ℝ))) :=
      hlinQ_apply (L.point n)
    have hT : (triangularLattice.point (Uinv.mulVec n)).ofLp =
        triangularBasis.mulVec (fun j => ((Uinv.mulVec n) j : ℝ)) := rfl
    rw [hO, hT]
    have hcast : (fun j => ((Uinv.mulVec n) j : ℝ)) =
        (Uinv.map (Int.castRingHom ℝ)).mulVec (fun j => (n j : ℝ)) := by
      ext j; simp [Matrix.mulVec, dotProduct]
    rw [hcast, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    have hmat : triangularBasis * Uinv.map (Int.castRingHom ℝ) = Q * L.basis := by
      rw [← hQB', Matrix.mul_assoc]
      congr 1
      dsimp [B']
      have hmul_map : U'.map (fun x : ℤ => (x : ℝ)) * Uinv.map (fun x : ℤ => (x : ℝ)) = 1 := by
        simpa [hUUinv] using
          ((RingHom.mapMatrix (m := Fin 2) (Int.castRingHom ℝ)).map_mul U' Uinv).symm
      rw [Matrix.mul_assoc, hmul_map, Matrix.mul_one]
    rw [hmat]
  · rintro ⟨m, rfl⟩
    refine ⟨L.point (U'.mulVec m), ⟨U'.mulVec m, rfl⟩, ?_⟩
    ext i
    have hO : (O (L.point (U'.mulVec m))).ofLp =
        Q.mulVec (L.basis.mulVec (fun j => ((U'.mulVec m) j : ℝ))) :=
      hlinQ_apply (L.point (U'.mulVec m))
    have hT : (triangularLattice.point m).ofLp =
        triangularBasis.mulVec (fun j => (m j : ℝ)) := rfl
    rw [hO, hT]
    have hcast : (fun j => ((U'.mulVec m) j : ℝ)) =
        (U'.map (Int.castRingHom ℝ)).mulVec (fun j => (m j : ℝ)) := by
      ext j; simp [Matrix.mulVec, dotProduct]
    rw [hcast, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc, hQB']

/-! ### Part 5: Identification of `E_8` / `Λ_24` from expected theta energy (Lemma 6.4) -/

theorem t07_part5_identify_lattice (d : ℕ) (Λ : UnitLattice d) (Ω : Type) [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (L : Ω → UnitLattice d) (t : ℝ)
    (_hd : d = 8 ∨ d = 24) (_hmag : IsMagicLattice d Λ) (huniq : GaussianPeriodicUniqueness Λ)
    (ht : 0 < t)
    (hint : Integrable (fun ω => (L ω).thetaSeries t) μ)
    (hle : (∫ ω, (L ω).thetaSeries t ∂μ) ≤ Λ.thetaSeries t) :
    ∀ᵐ ω ∂μ, (L ω).IsIsometric Λ := by
  have hnonneg : ∀ ω, 0 ≤ (L ω).thetaSeries t - Λ.thetaSeries t := fun ω =>
    sub_nonneg.mpr (huniq (L ω) t ht).1
  have hint_sub : Integrable (fun ω => (L ω).thetaSeries t - Λ.thetaSeries t) μ :=
    hint.sub (integrable_const _)
  have hint_eq0 : ∫ ω, ((L ω).thetaSeries t - Λ.thetaSeries t) ∂μ = 0 := by
    have hge : 0 ≤ ∫ ω, ((L ω).thetaSeries t - Λ.thetaSeries t) ∂μ :=
      integral_nonneg hnonneg
    have hle' : ∫ ω, ((L ω).thetaSeries t - Λ.thetaSeries t) ∂μ ≤ 0 := by
      rw [integral_sub hint (integrable_const _), integral_const, probReal_univ, one_smul]
      linarith
    linarith
  have hae0 : (fun ω => (L ω).thetaSeries t - Λ.thetaSeries t) =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg hnonneg hint_sub).mp hint_eq0
  filter_upwards [hae0] with ω hω
  have heq : (L ω).thetaSeries t = Λ.thetaSeries t := sub_eq_zero.mp hω
  exact (huniq (L ω) t ht).2 heq

/-! ### Part 1: Gaussian saturation for `NearOptimalAny` and macroscopic equidistribution (Lemma 6.1) -/

/-- Any near-optimal sequence `(X N)` (for any Riesz exponent `s > -2`, `s ≠ 0`, or logarithmic energy)
satisfies both pointwise Gaussian saturation `H_N(t) → Θ_Λ(t)` and vague radial shell convergence. -/
theorem nearOptimalAny_gaussian_saturation {d m : ℕ} (Λ : UnitLattice d) (M : HomogeneousManifold d m)
    (X : ∀ N : ℕ, Config M.carrier N)
    (hmag : IsMagicLattice d Λ) (huo : GaussianUniversalOptimality Λ)
    (hnear : NearOptimalAny M.carrier d X) :
    (∀ t : ℝ, 0 < t →
      Tendsto (fun N : ℕ => gaussH M.vol d (X N).1 t) atTop (nhds (Λ.thetaSeries t))) ∧
    (∀ f : ℝ → ℝ, Continuous f → (∃ R₀ : ℝ, 0 < R₀ ∧ ∀ r : ℝ, R₀ ≤ r → f r = 0) →
      Tendsto
        (fun N : ℕ =>
          (1 / (N : ℝ)) * ∑ i : Fin N, ∑ j : Fin N,
            if i = j then (0 : ℝ) else f (microScale M.vol d N * ‖(X N).1 i - (X N).1 j‖))
        atTop
        (nhds (∑' n : Fin d → ℤ, if n = 0 then (0 : ℝ) else f ‖Λ.point n‖))) := by
  have hT03 := (t03_universal_gaussian_lower_bound_and_shell_saturation d m Λ M hmag huo).2.2.2.2.2.2 X
  have hT04 := t04_critical_and_hypersingular_asymptotics.2.1 d m Λ M hmag huo
  have hT06 := t06_double_box_ibp_and_subcritical_log_asymptotics.2 d m Λ M hmag huo
  apply hT03
  rcases hnear with ⟨s, hs_gt, hs_ne, hnr⟩ | hnl
  · rcases lt_trichotomy s (d : ℝ) with hs_lt | rfl | hs_gt_d
    · -- Subcritical (`-2 < s < d`, `s ≠ 0`)
      simp only [NearOptimalRiesz, hs_lt.ne, ↓reduceIte] at hnr
      have hopt := hT06.1 s hs_gt hs_lt hs_ne
      have hgap : Tendsto (fun N : ℕ =>
          (rieszEnergy s (X N).1 - optRieszEnergy M.carrier s N) /
            (M.vol ^ (-s / (d : ℝ)) * (N : ℝ) ^ (1 + s / (d : ℝ)))) atTop (nhds 0) := by
        have h1 := hnr.div_const (M.vol ^ (-s / (d : ℝ)))
        rw [zero_div] at h1
        exact h1.congr fun N => by rw [div_div, mul_comm]
      have hcomb := hopt.add hgap
      rw [add_zero] at hcomb
      have heq_fn : (fun N : ℕ =>
          (optRieszEnergy M.carrier s N - contRieszEnergy M.probMeasure s * (N : ℝ) ^ 2) /
            (M.vol ^ (-s / (d : ℝ)) * (N : ℝ) ^ (1 + s / (d : ℝ))) +
          (rieszEnergy s (X N).1 - optRieszEnergy M.carrier s N) /
            (M.vol ^ (-s / (d : ℝ)) * (N : ℝ) ^ (1 + s / (d : ℝ)))) =
          fun N => (rieszEnergy s (X N).1 - contRieszEnergy M.probMeasure s * (N : ℝ) ^ 2) /
            (M.vol ^ (-s / (d : ℝ)) * (N : ℝ) ^ (1 + s / (d : ℝ))) := by
        ext N; rw [← add_div]; ring
      rw [heq_fn] at hcomb
      rcases lt_or_gt_of_ne hs_ne with hs_neg | hs_pos
      · exact Or.inr (Or.inl ⟨s, hs_gt, hs_neg, hcomb⟩)
      · exact Or.inl ⟨s, hs_pos, hs_lt, hcomb⟩
    · -- Critical (`s = d`)
      simp only [NearOptimalRiesz, ↓reduceIte] at hnr
      have hcomb := hT04.1.add hnr
      rw [add_zero] at hcomb
      have heq_fn : (fun N : ℕ =>
          (optRieszEnergy M.carrier (d : ℝ) N - (unitBallVol d / M.vol) * (N : ℝ) ^ 2 * Real.log (N : ℝ)) / (N : ℝ) ^ 2 +
          (rieszEnergy (d : ℝ) (X N).1 - optRieszEnergy M.carrier (d : ℝ) N) / (N : ℝ) ^ 2) =
          fun N => (rieszEnergy (d : ℝ) (X N).1 - (unitBallVol d / M.vol) * (N : ℝ) ^ 2 * Real.log (N : ℝ)) / (N : ℝ) ^ 2 := by
        ext N; rw [← add_div]; ring
      rw [heq_fn] at hcomb
      exact Or.inr (Or.inr (Or.inr (Or.inl hcomb)))
    · -- Hypersingular (`s > d`)
      simp only [NearOptimalRiesz, hs_gt_d.ne', ↓reduceIte] at hnr
      have hopt := hT04.2 s hs_gt_d
      have hgap : Tendsto (fun N : ℕ =>
          (rieszEnergy s (X N).1 - optRieszEnergy M.carrier s N) /
            (M.vol ^ (-s / (d : ℝ)) * (N : ℝ) ^ (1 + s / (d : ℝ)))) atTop (nhds 0) := by
        have h1 := hnr.div_const (M.vol ^ (-s / (d : ℝ)))
        rw [zero_div] at h1
        exact h1.congr fun N => by rw [div_div, mul_comm]
      have hcomb := hopt.add hgap
      rw [add_zero] at hcomb
      have heq_fn : (fun N : ℕ =>
          optRieszEnergy M.carrier s N / (M.vol ^ (-s / (d : ℝ)) * (N : ℝ) ^ (1 + s / (d : ℝ))) +
          (rieszEnergy s (X N).1 - optRieszEnergy M.carrier s N) /
            (M.vol ^ (-s / (d : ℝ)) * (N : ℝ) ^ (1 + s / (d : ℝ)))) =
          fun N => rieszEnergy s (X N).1 / (M.vol ^ (-s / (d : ℝ)) * (N : ℝ) ^ (1 + s / (d : ℝ))) := by
        ext N; rw [← add_div]; ring
      rw [heq_fn] at hcomb
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨s, hs_gt_d, hcomb⟩)))
  · -- Logarithmic energy
    unfold NearOptimalLog at hnl
    have hopt := hT06.2
    have hcomb := (hopt.add hnl).sub (tendsto_const_nhds (x := Real.log M.vol / (d : ℝ)))
    have hlim_eq : Real.log M.vol / (d : ℝ) + Λ.epsteinZetaDerivZero + 0 - Real.log M.vol / (d : ℝ) =
        Λ.epsteinZetaDerivZero := by ring
    rw [hlim_eq] at hcomb
    refine Or.inr (Or.inr (Or.inl (hcomb.congr' ?_)))
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    field_simp [hN_pos.ne']; ring

private lemma integral_ofReal_complex {α : Type*} [MeasurableSpace α] {μ : Measure α} (g : α → ℝ) :
    (∫ x, (g x : ℂ) ∂μ) = ((∫ x, g x ∂μ : ℝ) : ℂ) := by
  by_cases hg : Integrable g μ
  · exact Complex.ofRealCLM.integral_comp_comm hg
  · rw [integral_undef hg, integral_undef (fun h => hg (Complex.reCLM.integrable_comp h)), Complex.ofReal_zero]

/-- Gaussian Bochner Cauchy--Schwarz inequality on `M` (eq. 6.2):
for any `N ≥ 2`, `t > 0`, `X : Config M.carrier N`, and continuous `f : Euc m → ℝ`, letting
`f_t(x) = (1 / gaussB(t)) * ((N / M.vol) * ∫_M exp(-π t R^2 ‖x - y‖^2) f(y) dμ_M(y))`,
we have `|(1/N) ∑_i f_t(x_i) - ∫ f dσ_M|^2 ≤ (gaussD(X, t) / gaussB(t)) * ∫ f^2 dσ_M`. -/
private lemma bochner_cauchy_schwarz_smooth {d m N : ℕ} (M : HomogeneousManifold d m)
    (X : Config M.carrier N) (hN : 2 ≤ N) {t : ℝ} (ht : 0 < t)
    (f : Euc m → ℝ) (hf : Continuous f) :
    let R : ℝ := microScale M.vol d N
    let B : ℝ := gaussB M.volMeasure M.basePoint M.vol d N t
    let fSmooth : Euc m → ℝ := fun x =>
      (1 / B) * (((N : ℝ) / M.vol) * ∫ y, Real.exp (-Real.pi * t * (R * ‖x - y‖) ^ 2) * f y ∂M.volMeasure)
    ((1 / (N : ℝ)) * (∑ i : Fin N, fSmooth (X.1 i)) - ∫ y, f y ∂M.probMeasure) ^ 2 ≤
      (gaussD M.volMeasure M.basePoint M.vol d X.1 t / B) * (∫ y, (f y) ^ 2 ∂M.probMeasure) := by
  intro R B fSmooth
  have : IsFiniteMeasure M.volMeasure := M.isFiniteMeasure
  have : IsProbabilityMeasure M.probMeasure := probMeasure_isProbabilityMeasure M
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hR_pos : 0 < R := microScale_pos M.vol_pos (by omega)
  let u : ℝ := R ^ 2 * t
  have hu_pos : 0 < u := mul_pos (sq_pos_of_pos hR_pos) ht
  -- Positivity of `B = (N / A) * rowIntegral u`
  have hB_pos : 0 < B := by
    dsimp [B, gaussB]
    refine mul_pos (div_pos hN_pos M.vol_pos) ?_
    unfold rowIntegral
    rw [integral_pos_iff_support_of_nonneg (fun _ => Real.exp_nonneg _) (integrable_exp_volMeasure M M.basePoint hu_pos.le)]
    have hsup : Function.support (fun y : Euc m => Real.exp (-Real.pi * u * ‖M.basePoint - y‖ ^ 2)) = Set.univ := by
      ext y; simp [(Real.exp_pos _).ne']
    rw [hsup, volMeasure_univ_eq M]; exact ENNReal.ofReal_pos.mpr M.vol_pos
  -- Bound `f` on compact `M.carrier`
  obtain ⟨Cf, hCf_bd⟩ := M.isCompact.exists_bound_of_continuousOn hf.continuousOn
  let Mf : ℝ := max Cf 0 + 1
  have hMf_pos : 0 < Mf := by dsimp [Mf]; positivity
  have hf_le_M : ∀ x ∈ M.carrier, |f x| ≤ Mf := fun x hx => by
    have h1 := hCf_bd x hx; rw [Real.norm_eq_abs] at h1
    exact h1.trans (by dsimp [Mf]; linarith [le_max_left Cf 0])
  have hf_int_prob : Integrable f M.probMeasure := by
    refine (integrable_const Mf).mono' hf.aestronglyMeasurable ?_
    filter_upwards [ae_iff.mpr (probMeasure_compl_zero M)] with x hx
    rw [Real.norm_eq_abs]; exact hf_le_M x hx
  have hf2_int_prob : Integrable (fun y => (f y) ^ 2) M.probMeasure := by
    refine (integrable_const (Mf ^ 2)).mono' (hf.pow 2).aestronglyMeasurable ?_
    filter_upwards [ae_iff.mpr (probMeasure_compl_zero M)] with x hx
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h1 := hf_le_M x hx
    have h2 := sq_le_sq' (by linarith [abs_nonneg (f x)]) h1
    simpa [sq_abs] using h2
  -- Fourier weight `W(ξ) = exp(-(π / u) ‖ξ‖^2) ≥ 0` and complex characters `A(ξ), Bf(ξ)`!
  let W : Euc m → ℝ := fun ξ => Real.exp (-(Real.pi / u) * ‖ξ‖ ^ 2)
  have hW_nn : ∀ ξ, 0 ≤ W ξ := fun _ => Real.exp_nonneg _
  have hW_int : Integrable W volume := by
    have hpiu : 0 < Real.pi / u := div_pos Real.pi_pos hu_pos
    have h1 := integrable_exp_neg_mul_sq (b := Real.pi / u) hpiu
    -- Product of 1D Gaussians on `Euc m` via `PiLp.volume_preserving_toLp`
    have hprod : Integrable (fun x : Fin m → ℝ => ∏ i : Fin m, Real.exp (-(Real.pi / u) * (x i) ^ 2)) volume :=
      Integrable.fintype_prod (f := fun (_ : Fin m) (t : ℝ) => Real.exp (-(Real.pi / u) * t ^ 2)) (fun _ => h1)
    have hmp := PiLp.volume_preserving_ofLp (Fin m)
    have hW_eq : W = (fun x : Fin m → ℝ => ∏ i : Fin m, Real.exp (-(Real.pi / u) * (x i) ^ 2)) ∘
        (@WithLp.ofLp 2 (Fin m → ℝ)) := by
      ext ξ; dsimp [W, Function.comp_apply]
      rw [← Real.exp_sum, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs]
    rw [hW_eq]
    exact (hmp.integrable_comp_emb (EuclideanSpace.equiv (Fin m) ℝ).toHomeomorph.toMeasurableEquiv.measurableEmbedding
      (g := fun x : Fin m → ℝ => ∏ i : Fin m, Real.exp (-(Real.pi / u) * (x i) ^ 2))).mpr hprod
  let eChar : Euc m → Euc m → ℂ := fun ξ x => Complex.exp (-2 * Real.pi * Complex.I * (@inner ℝ _ _ ξ x : ℂ))
  have heChar_norm : ∀ ξ x, ‖eChar ξ x‖ = 1 := fun ξ x => by
    dsimp [eChar]
    rw [show -2 * Real.pi * Complex.I * (@inner ℝ _ _ ξ x : ℂ) =
      ((-2 * Real.pi * @inner ℝ _ _ ξ x : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have heChar_sub : ∀ ξ y z, eChar ξ (y - z) = eChar ξ y * starRingEnd ℂ (eChar ξ z) := fun ξ y z => by
    dsimp [eChar]
    rw [← Complex.exp_conj]
    simp only [map_mul, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
    rw [← Complex.exp_add]; congr 1
    rw [inner_sub_right, Complex.ofReal_sub]; ring
  let A_hat : Euc m → ℂ := fun ξ =>
    (1 / (N : ℂ)) * (∑ i : Fin N, eChar ξ (X.1 i)) - ∫ x, eChar ξ x ∂M.probMeasure
  let F_hat : Euc m → ℂ := fun ξ => ∫ y, (f y : ℂ) * eChar ξ y ∂M.probMeasure
  have hA_bd : ∀ ξ, ‖A_hat ξ‖ ≤ 2 := fun ξ => by
    have h1 : ‖(1 / (N : ℂ)) * ∑ i : Fin N, eChar ξ (X.1 i)‖ ≤ 1 := by
      rw [norm_mul, one_div, norm_inv, Complex.norm_natCast]
      calc (N : ℝ)⁻¹ * ‖∑ i : Fin N, eChar ξ (X.1 i)‖
          ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, ‖eChar ξ (X.1 i)‖ := mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
        _ = (N : ℝ)⁻¹ * (N : ℝ) := by simp [heChar_norm]
        _ = 1 := inv_mul_cancel₀ hN_pos.ne'
    have h2 : ‖∫ x, eChar ξ x ∂M.probMeasure‖ ≤ 1 := by
      have h := norm_integral_le_of_norm_le_const (μ := M.probMeasure) (C := (1 : ℝ))
        (Eventually.of_forall fun x => (heChar_norm ξ x).le)
      simpa [probReal_univ] using h
    exact (norm_sub_le _ _).trans (by linarith)
  have hF_bd : ∀ ξ, ‖F_hat ξ‖ ≤ Mf := fun ξ => by
    dsimp [F_hat]
    have h := norm_integral_le_of_norm_le_const (μ := M.probMeasure) (C := Mf)
      (f := fun y => (f y : ℂ) * eChar ξ y)
      (by filter_upwards [ae_iff.mpr (probMeasure_compl_zero M)] with y hy
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, heChar_norm, mul_one]; exact hf_le_M y hy)
    simpa [probReal_univ] using h
  have hA_cont : Continuous A_hat := by
    have h1 : Continuous (fun ξ : Euc m => (1 / (N : ℂ)) * ∑ i : Fin N, eChar ξ (X.1 i)) :=
      continuous_const.mul (continuous_finsetSum _ fun i _ => by dsimp [eChar]; fun_prop)
    have h2 : Continuous (fun ξ : Euc m => ∫ x, eChar ξ x ∂M.probMeasure) :=
      continuous_of_dominated (fun ξ => (by dsimp [eChar]; fun_prop : Continuous fun x => eChar ξ x).aestronglyMeasurable)
        (fun ξ => Eventually.of_forall fun x => (heChar_norm ξ x).le) (integrable_const 1)
        (Eventually.of_forall fun x => by dsimp [eChar]; fun_prop)
    exact h1.sub h2
  have hF_cont : Continuous F_hat :=
    continuous_of_dominated
      (fun ξ => (Complex.continuous_ofReal.comp hf |>.mul (by dsimp [eChar]; fun_prop : Continuous fun y => eChar ξ y)).aestronglyMeasurable)
      (fun ξ => by filter_upwards [ae_iff.mpr (probMeasure_compl_zero M)] with y hy
                   rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, heChar_norm, mul_one]; exact hf_le_M y hy)
      (integrable_const Mf) (Eventually.of_forall fun y => continuous_const.mul (by dsimp [eChar]; fun_prop))
  -- Core Bochner identity for ANY bounded continuous `g₁, g₂` (or atomic + probability):
  -- `∫ ξ, W ξ * (A_hat ξ * conj(F_hat ξ)) = u^(m/2) * (B / N) * ((1/N) ∑_i fSmooth(x_i) - ∫ f dσ_M)`
  have hker_eq : ∀ y z : Euc m,
      ((u ^ ((m : ℝ) / 2) * Real.exp (-Real.pi * t * (R * ‖y - z‖) ^ 2) : ℝ) : ℂ) =
      ∫ ξ : Euc m, (W ξ : ℂ) * (eChar ξ y * starRingEnd ℂ (eChar ξ z)) ∂volume := fun y z => by
    have h1 := gaussian_fourier_repr hu_pos y z
    have hexp : -Real.pi * u * ‖y - z‖ ^ 2 = -Real.pi * t * (R * ‖y - z‖) ^ 2 := by dsimp [u]; ring
    rw [hexp] at h1
    rw [h1]
    congr 1; ext ξ; rw [← heChar_sub]; dsimp [W]
    rw [Complex.ofReal_exp]; push_cast; rfl
  -- Evaluate the three Bochner integrals `I_AF`, `I_AA`, `I_FF` via Fubini!
  have hW_int_C : Integrable (fun ξ : Euc m => (W ξ : ℂ)) volume := Complex.ofRealCLM.integrable_comp hW_int
  have hW_prod : Integrable (fun p : Euc m × Euc m => W p.1) (volume.prod M.probMeasure) := by
    refine (integrable_prod_iff (f := fun p : Euc m × Euc m => W p.1)
      ((by dsimp [W]; fun_prop : Continuous W).comp continuous_fst).aestronglyMeasurable).mpr ?_
    refine ⟨Eventually.of_forall fun x => integrable_const (W x), ?_⟩
    simpa [integral_const, probReal_univ] using hW_int.norm
  have hI_AF : (∫ ξ : Euc m, (W ξ : ℂ) * (A_hat ξ * starRingEnd ℂ (F_hat ξ)) ∂volume) =
      ((u ^ ((m : ℝ) / 2) * (B / (N : ℝ)) *
        ((1 / (N : ℝ)) * (∑ i : Fin N, fSmooth (X.1 i)) - ∫ y, f y ∂M.probMeasure) : ℝ) : ℂ) := by
    -- Expand `A_hat ξ * conj(F_hat ξ)` and swap `∫_ξ` with `∑_i` and `∫_M`!
    have hF_conj : ∀ ξ, starRingEnd ℂ (F_hat ξ) = ∫ y, (f y : ℂ) * starRingEnd ℂ (eChar ξ y) ∂M.probMeasure := fun ξ => by
      dsimp [F_hat]
      rw [← integral_conj]
      congr 1; ext y; simp [Complex.conj_ofReal]
    have hprod_y : ∀ x : Euc m,
        (∫ ξ : Euc m, (W ξ : ℂ) * (eChar ξ x * starRingEnd ℂ (F_hat ξ)) ∂volume) =
        ((u ^ ((m : ℝ) / 2) * ∫ y, Real.exp (-Real.pi * t * (R * ‖x - y‖) ^ 2) * f y ∂M.probMeasure : ℝ) : ℂ) := by
      intro x
      simp_rw [hF_conj]
      have hpull : ∀ ξ : Euc m, (W ξ : ℂ) * (eChar ξ x * ∫ y, (f y : ℂ) * starRingEnd ℂ (eChar ξ y) ∂M.probMeasure) =
          ∫ y, (W ξ : ℂ) * ((f y : ℂ) * (eChar ξ x * starRingEnd ℂ (eChar ξ y))) ∂M.probMeasure := fun ξ => by
        rw [← integral_const_mul, ← integral_const_mul]; congr 1; ext y; ring
      simp_rw [hpull]
      have hprod_int : Integrable (Function.uncurry fun (ξ : Euc m) (y : Euc m) =>
          (W ξ : ℂ) * ((f y : ℂ) * (eChar ξ x * starRingEnd ℂ (eChar ξ y)))) (volume.prod M.probMeasure) := by
        have hdom : Integrable (fun p : Euc m × Euc m => W p.1 * Mf) (volume.prod M.probMeasure) :=
          hW_prod.mul_const Mf
        refine hdom.mono' (by dsimp [Function.uncurry, W, eChar]; fun_prop : Continuous _).aestronglyMeasurable ?_
        have hae : ∀ᵐ p : Euc m × Euc m ∂(volume.prod M.probMeasure), p.2 ∈ M.carrier :=
          Measure.quasiMeasurePreserving_snd.ae (ae_iff.mpr (probMeasure_compl_zero M))
        filter_upwards [hae] with p hp
        dsimp only [Function.uncurry]
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hW_nn _),
          Complex.norm_real, Real.norm_eq_abs, heChar_norm, Complex.norm_conj, heChar_norm, mul_one, mul_one]
        exact mul_le_mul_of_nonneg_left (hf_le_M p.2 hp) (hW_nn _)
      rw [integral_integral_swap hprod_int]
      have hinner : ∀ y : Euc m, (∫ ξ : Euc m, (W ξ : ℂ) * ((f y : ℂ) * (eChar ξ x * starRingEnd ℂ (eChar ξ y))) ∂volume) =
          ((u ^ ((m : ℝ) / 2) * (Real.exp (-Real.pi * t * (R * ‖x - y‖) ^ 2) * f y) : ℝ) : ℂ) := fun y => by
        have hrew : (fun ξ : Euc m => (W ξ : ℂ) * ((f y : ℂ) * (eChar ξ x * starRingEnd ℂ (eChar ξ y)))) =
            fun ξ => (f y : ℂ) * ((W ξ : ℂ) * (eChar ξ x * starRingEnd ℂ (eChar ξ y))) := by ext ξ; ring
        rw [hrew, integral_const_mul, ← hker_eq x y]; push_cast; ring
      simp_rw [hinner]
      rw [integral_ofReal_complex, integral_const_mul]
    have hprod_xy : (∫ ξ : Euc m, (W ξ : ℂ) * ((∫ x, eChar ξ x ∂M.probMeasure) * starRingEnd ℂ (F_hat ξ)) ∂volume) =
        ((u ^ ((m : ℝ) / 2) * ∫ x, (∫ y, Real.exp (-Real.pi * t * (R * ‖x - y‖) ^ 2) * f y ∂M.probMeasure) ∂M.probMeasure : ℝ) : ℂ) := by
      have hpull : ∀ ξ : Euc m, (W ξ : ℂ) * ((∫ x, eChar ξ x ∂M.probMeasure) * starRingEnd ℂ (F_hat ξ)) =
          ∫ x, (W ξ : ℂ) * (eChar ξ x * starRingEnd ℂ (F_hat ξ)) ∂M.probMeasure := fun ξ => by
        rw [← integral_mul_const, ← integral_const_mul]
      simp_rw [hpull]
      have hprod_int : Integrable (Function.uncurry fun (ξ : Euc m) (x : Euc m) =>
          (W ξ : ℂ) * (eChar ξ x * starRingEnd ℂ (F_hat ξ))) (volume.prod M.probMeasure) := by
        have hdom : Integrable (fun p : Euc m × Euc m => W p.1 * Mf) (volume.prod M.probMeasure) :=
          hW_prod.mul_const Mf
        refine hdom.mono' ((Complex.continuous_ofReal.comp (by dsimp [W]; fun_prop : Continuous W) |>.comp continuous_fst).mul
          (((by dsimp [eChar]; fun_prop : Continuous fun p : Euc m × Euc m => eChar p.1 p.2)).mul
            ((Complex.continuous_conj.comp hF_cont).comp continuous_fst))).aestronglyMeasurable ?_
        refine Eventually.of_forall fun p => ?_
        dsimp only [Function.uncurry]
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hW_nn _), heChar_norm, one_mul, Complex.norm_conj]
        exact mul_le_mul_of_nonneg_left (hF_bd p.1) (hW_nn _)
      rw [integral_integral_swap hprod_int]
      simp_rw [hprod_y]
      rw [integral_ofReal_complex, integral_const_mul]
    have hsplit_AF : (fun ξ : Euc m => (W ξ : ℂ) * (A_hat ξ * starRingEnd ℂ (F_hat ξ))) =
        fun ξ => (1 / (N : ℂ)) * (∑ i : Fin N, (W ξ : ℂ) * (eChar ξ (X.1 i) * starRingEnd ℂ (F_hat ξ))) -
          (W ξ : ℂ) * ((∫ x, eChar ξ x ∂M.probMeasure) * starRingEnd ℂ (F_hat ξ)) := by
      ext ξ; dsimp [A_hat]
      rw [sub_mul, mul_sub]
      congr 1
      rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    have hint_i : ∀ i : Fin N, Integrable (fun ξ : Euc m => (W ξ : ℂ) * (eChar ξ (X.1 i) * starRingEnd ℂ (F_hat ξ))) volume := fun i =>
      (hW_int.mul_const Mf).mono'
        ((Complex.continuous_ofReal.comp (by dsimp [W]; fun_prop : Continuous W)).mul
          ((by dsimp [eChar]; fun_prop : Continuous fun ξ => eChar ξ (X.1 i)).mul (Complex.continuous_conj.comp hF_cont))).aestronglyMeasurable
        (Eventually.of_forall fun ξ => by
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hW_nn _), heChar_norm, one_mul, Complex.norm_conj]
          exact mul_le_mul_of_nonneg_left (hF_bd ξ) (hW_nn _))
    have hint_prob : Integrable (fun ξ : Euc m => (W ξ : ℂ) * ((∫ x, eChar ξ x ∂M.probMeasure) * starRingEnd ℂ (F_hat ξ))) volume :=
      (hW_int.mul_const Mf).mono'
        ((Complex.continuous_ofReal.comp (by dsimp [W]; fun_prop : Continuous W)).mul
          ((continuous_of_dominated (fun ξ => (by dsimp [eChar]; fun_prop : Continuous fun x => eChar ξ x).aestronglyMeasurable)
              (fun ξ => Eventually.of_forall fun x => (heChar_norm ξ x).le) (integrable_const 1)
              (Eventually.of_forall fun x => by dsimp [eChar]; fun_prop)).mul
            (Complex.continuous_conj.comp hF_cont))).aestronglyMeasurable
        (Eventually.of_forall fun ξ => by
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hW_nn _), Complex.norm_conj]
          have h1 : ‖∫ x, eChar ξ x ∂M.probMeasure‖ ≤ 1 := by
            have h := norm_integral_le_of_norm_le_const (μ := M.probMeasure) (C := (1 : ℝ))
              (Eventually.of_forall fun x => (heChar_norm ξ x).le)
            simpa [probReal_univ] using h
          calc W ξ * (‖∫ x, eChar ξ x ∂M.probMeasure‖ * ‖F_hat ξ‖) ≤ W ξ * (1 * Mf) :=
                mul_le_mul_of_nonneg_left (mul_le_mul h1 (hF_bd ξ) (norm_nonneg _) zero_le_one) (hW_nn _)
            _ = W ξ * Mf := by ring)
    rw [hsplit_AF, integral_sub ((integrable_finsetSum _ fun i _ => hint_i i).const_mul _) hint_prob,
      integral_const_mul, integral_finsetSum _ fun i _ => hint_i i]
    simp_rw [hprod_y, hprod_xy]
    -- Simplify `∫_M (∫_M K_t(x, y) f(y) dσ_M(y)) dσ_M(x) = (B / N) * ∫_M f dσ_M`!
    have hprob_fSmooth : ∀ x : Euc m,
        (∫ y, Real.exp (-Real.pi * t * (R * ‖x - y‖) ^ 2) * f y ∂M.probMeasure) = (B / (N : ℝ)) * fSmooth x := fun x => by
      rw [integral_probMeasure]; dsimp [fSmooth]; field_simp [M.vol_pos.ne', hN_pos.ne', hB_pos.ne']
    have hdouble_f : (∫ x, (∫ y, Real.exp (-Real.pi * t * (R * ‖x - y‖) ^ 2) * f y ∂M.probMeasure) ∂M.probMeasure) =
        (B / (N : ℝ)) * ∫ y, f y ∂M.probMeasure := by
      have hprod_f : Integrable (Function.uncurry fun x y => Real.exp (-Real.pi * t * (R * ‖x - y‖) ^ 2) * f y)
          (M.probMeasure.prod M.probMeasure) := by
        refine (integrable_const Mf).mono' (by fun_prop : Continuous _).aestronglyMeasurable ?_
        have hae : ∀ᵐ p : Euc m × Euc m ∂(M.probMeasure.prod M.probMeasure), p.2 ∈ M.carrier :=
          Measure.quasiMeasurePreserving_snd.ae (ae_iff.mpr (probMeasure_compl_zero M))
        filter_upwards [hae] with p hp
        dsimp only [Function.uncurry]
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        have hexp1 : Real.exp (-Real.pi * t * (R * ‖p.1 - p.2‖) ^ 2) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by rw [neg_mul, neg_mul]; linarith [show 0 ≤ Real.pi * t * (R * ‖p.1 - p.2‖) ^ 2 by positivity])
        calc Real.exp (-Real.pi * t * (R * ‖p.1 - p.2‖) ^ 2) * |f p.2| ≤ 1 * Mf :=
              mul_le_mul hexp1 (hf_le_M p.2 hp) (abs_nonneg _) zero_le_one
          _ = Mf := one_mul _
      rw [integral_integral_swap hprod_f]
      have hinner_y : ∀ᵐ y ∂M.probMeasure,
          (∫ x, Real.exp (-Real.pi * t * (R * ‖x - y‖) ^ 2) * f y ∂M.probMeasure) = (B / (N : ℝ)) * f y := by
        filter_upwards [ae_iff.mpr (probMeasure_compl_zero M)] with y hy
        rw [integral_mul_const, integral_probMeasure]
        have hrow : (∫ x, Real.exp (-Real.pi * t * (R * ‖x - y‖) ^ 2) ∂M.volMeasure) =
            rowIntegral M.volMeasure M.basePoint (R ^ 2 * t) := by
          rw [← rowIntegral_eq_basePoint M hy (R ^ 2 * t)]
          unfold rowIntegral; congr 1; ext x; rw [norm_sub_rev]; congr 1; ring
        have hB_def : B = ((N : ℝ) / M.vol) * rowIntegral M.volMeasure M.basePoint (R ^ 2 * t) := rfl
        rw [hrow, hB_def]; field_simp [M.vol_pos.ne', hN_pos.ne']
      rw [integral_congr_ae hinner_y, integral_const_mul]
    rw [hdouble_f]
    simp_rw [hprob_fSmooth, Complex.ofReal_mul]
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    push_cast; ring
  -- Evaluate `I_AA = ∫ ξ, W ξ * ‖A_hat ξ‖^2 = u^(m/2) * (gaussD(X, t) / N)`!
  have hI_AA : (∫ ξ : Euc m, W ξ * ‖A_hat ξ‖ ^ 2 ∂volume) =
      u ^ ((m : ℝ) / 2) * (gaussD M.volMeasure M.basePoint M.vol d X.1 t / (N : ℝ)) := by
    apply Complex.ofReal_injective
    rw [← integral_ofReal_complex]
    have hnorm_sq : ∀ ξ : Euc m, ((W ξ * ‖A_hat ξ‖ ^ 2 : ℝ) : ℂ) =
        (W ξ : ℂ) * (A_hat ξ * starRingEnd ℂ (A_hat ξ)) := fun ξ => by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
    simp_rw [hnorm_sq]
    have hA_conj : ∀ ξ, starRingEnd ℂ (A_hat ξ) =
        (1 / (N : ℂ)) * (∑ j : Fin N, starRingEnd ℂ (eChar ξ (X.1 j))) -
          ∫ y, starRingEnd ℂ (eChar ξ y) ∂M.probMeasure := fun ξ => by
      dsimp [A_hat]; simp [map_sub, map_mul, map_sum, integral_conj]
    have hrow_prob : ∀ x ∈ M.carrier,
        (∫ y, Real.exp (-Real.pi * t * (R * ‖x - y‖) ^ 2) ∂M.probMeasure) = B / (N : ℝ) := fun x hx => by
      rw [integral_probMeasure]
      have hrow : (∫ y, Real.exp (-Real.pi * t * (R * ‖x - y‖) ^ 2) ∂M.volMeasure) =
          rowIntegral M.volMeasure M.basePoint (R ^ 2 * t) := by
        rw [← rowIntegral_eq_basePoint M hx (R ^ 2 * t)]; unfold rowIntegral; congr 1; ext y; congr 1; ring
      have hB_def : B = ((N : ℝ) / M.vol) * rowIntegral M.volMeasure M.basePoint (R ^ 2 * t) := rfl
      rw [hrow, hB_def]; field_simp [M.vol_pos.ne', hN_pos.ne']
    have hprob_x : ∀ x ∈ M.carrier,
        (∫ ξ : Euc m, (W ξ : ℂ) * (eChar ξ x * ∫ y, starRingEnd ℂ (eChar ξ y) ∂M.probMeasure) ∂volume) =
        ((u ^ ((m : ℝ) / 2) * (B / (N : ℝ)) : ℝ) : ℂ) := by
      intro x hx
      have hpull : ∀ ξ : Euc m, (W ξ : ℂ) * (eChar ξ x * ∫ y, starRingEnd ℂ (eChar ξ y) ∂M.probMeasure) =
          ∫ y, (W ξ : ℂ) * (eChar ξ x * starRingEnd ℂ (eChar ξ y)) ∂M.probMeasure := fun ξ => by
        rw [← integral_const_mul, ← integral_const_mul]
      simp_rw [hpull]
      have hprod_int : Integrable (Function.uncurry fun (ξ y : Euc m) =>
          (W ξ : ℂ) * (eChar ξ x * starRingEnd ℂ (eChar ξ y))) (volume.prod M.probMeasure) :=
        hW_prod.mono'
          (by dsimp [Function.uncurry, W, eChar]; fun_prop : Continuous _).aestronglyMeasurable
          (Eventually.of_forall fun p => by
            dsimp only [Function.uncurry]
            rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hW_nn _), heChar_norm,
              Complex.norm_conj, heChar_norm, mul_one, mul_one])
      rw [integral_integral_swap hprod_int]
      simp_rw [← hker_eq x]
      rw [integral_ofReal_complex, integral_const_mul, hrow_prob x hx]
    have hprob_xy : (∫ ξ : Euc m, (W ξ : ℂ) *
        ((∫ x, eChar ξ x ∂M.probMeasure) * (∫ y, starRingEnd ℂ (eChar ξ y) ∂M.probMeasure)) ∂volume) =
        ((u ^ ((m : ℝ) / 2) * (B / (N : ℝ)) : ℝ) : ℂ) := by
      have hpull : ∀ ξ : Euc m, (W ξ : ℂ) * ((∫ x, eChar ξ x ∂M.probMeasure) * ∫ y, starRingEnd ℂ (eChar ξ y) ∂M.probMeasure) =
          ∫ x, (W ξ : ℂ) * (eChar ξ x * ∫ y, starRingEnd ℂ (eChar ξ y) ∂M.probMeasure) ∂M.probMeasure := fun ξ => by
        rw [← integral_mul_const, ← integral_const_mul]
      simp_rw [hpull]
      have hprod_int : Integrable (Function.uncurry fun (ξ x : Euc m) =>
          (W ξ : ℂ) * (eChar ξ x * ∫ y, starRingEnd ℂ (eChar ξ y) ∂M.probMeasure)) (volume.prod M.probMeasure) := by
        refine hW_prod.mono' ?_ ?_
        · exact ((Complex.continuous_ofReal.comp (by dsimp [W]; fun_prop : Continuous W) |>.comp continuous_fst).mul
            ((by dsimp [eChar]; fun_prop : Continuous fun p : Euc m × Euc m => eChar p.1 p.2).mul
              ((continuous_of_dominated (fun ξ => (Complex.continuous_conj.comp (by dsimp [eChar]; fun_prop : Continuous fun y => eChar ξ y)).aestronglyMeasurable)
                (fun ξ => Eventually.of_forall fun y => by dsimp only [Function.comp_apply]; rw [Complex.norm_conj, heChar_norm]) (integrable_const 1)
                (Eventually.of_forall fun y => Complex.continuous_conj.comp (by dsimp [eChar]; fun_prop))).comp continuous_fst))).aestronglyMeasurable
        · refine Eventually.of_forall fun p => ?_
          dsimp only [Function.uncurry]
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hW_nn _), heChar_norm, one_mul]
          have h1 : ‖∫ y, starRingEnd ℂ (eChar p.1 y) ∂M.probMeasure‖ ≤ 1 := by
            have h := norm_integral_le_of_norm_le_const (μ := M.probMeasure) (C := (1 : ℝ))
              (f := fun y => starRingEnd ℂ (eChar p.1 y))
              (Eventually.of_forall fun y => by rw [Complex.norm_conj, heChar_norm])
            simpa [probReal_univ] using h
          exact mul_le_of_le_one_right (hW_nn _) h1
      rw [integral_integral_swap hprod_int]
      have hae : ∀ᵐ x ∂M.probMeasure, (∫ ξ : Euc m, (W ξ : ℂ) * (eChar ξ x * ∫ y, starRingEnd ℂ (eChar ξ y) ∂M.probMeasure) ∂volume) =
          ((u ^ ((m : ℝ) / 2) * (B / (N : ℝ)) : ℝ) : ℂ) :=
        (ae_iff.mpr (probMeasure_compl_zero M)).mono hprob_x
      rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul]
    have hprob_y : ∀ y ∈ M.carrier,
        (∫ ξ : Euc m, (W ξ : ℂ) * ((∫ x, eChar ξ x ∂M.probMeasure) * starRingEnd ℂ (eChar ξ y)) ∂volume) =
        ((u ^ ((m : ℝ) / 2) * (B / (N : ℝ)) : ℝ) : ℂ) := by
      intro y hy
      have hconj_eq : (∫ ξ : Euc m, (W ξ : ℂ) * ((∫ x, eChar ξ x ∂M.probMeasure) * starRingEnd ℂ (eChar ξ y)) ∂volume) =
          starRingEnd ℂ (∫ ξ : Euc m, (W ξ : ℂ) * (eChar ξ y * ∫ x, starRingEnd ℂ (eChar ξ x) ∂M.probMeasure) ∂volume) := by
        rw [← integral_conj]; congr 1; ext ξ
        simp only [map_mul, Complex.conj_ofReal, Complex.conj_conj, ← integral_conj]; ring
      rw [hconj_eq, hprob_x y hy, Complex.conj_ofReal]
    have hexpand : (fun ξ : Euc m => (W ξ : ℂ) * (A_hat ξ * starRingEnd ℂ (A_hat ξ))) =
        fun ξ =>
          ((1 / (N : ℂ) ^ 2) * ∑ i : Fin N, ∑ j : Fin N, (W ξ : ℂ) * (eChar ξ (X.1 i) * starRingEnd ℂ (eChar ξ (X.1 j))) -
           (1 / (N : ℂ)) * ∑ i : Fin N, (W ξ : ℂ) * (eChar ξ (X.1 i) * ∫ y, starRingEnd ℂ (eChar ξ y) ∂M.probMeasure)) -
          ((1 / (N : ℂ)) * ∑ j : Fin N, (W ξ : ℂ) * ((∫ x, eChar ξ x ∂M.probMeasure) * starRingEnd ℂ (eChar ξ (X.1 j))) -
           (W ξ : ℂ) * ((∫ x, eChar ξ x ∂M.probMeasure) * ∫ y, starRingEnd ℂ (eChar ξ y) ∂M.probMeasure)) := by
      ext ξ; rw [hA_conj ξ]; dsimp [A_hat]
      have h1 : (1 / (N : ℂ) ^ 2) * ∑ i : Fin N, ∑ j : Fin N, (W ξ : ℂ) * (eChar ξ (X.1 i) * starRingEnd ℂ (eChar ξ (X.1 j))) =
          (W ξ : ℂ) * (((1 / (N : ℂ)) * ∑ i : Fin N, eChar ξ (X.1 i)) * ((1 / (N : ℂ)) * ∑ j : Fin N, starRingEnd ℂ (eChar ξ (X.1 j)))) := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul]; ring
      have h2 : (1 / (N : ℂ)) * ∑ i : Fin N, (W ξ : ℂ) * (eChar ξ (X.1 i) * ∫ y, starRingEnd ℂ (eChar ξ y) ∂M.probMeasure) =
          (W ξ : ℂ) * (((1 / (N : ℂ)) * ∑ i : Fin N, eChar ξ (X.1 i)) * ∫ y, starRingEnd ℂ (eChar ξ y) ∂M.probMeasure) := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul]; ring
      have h3 : (1 / (N : ℂ)) * ∑ j : Fin N, (W ξ : ℂ) * ((∫ x, eChar ξ x ∂M.probMeasure) * starRingEnd ℂ (eChar ξ (X.1 j))) =
          (W ξ : ℂ) * ((∫ x, eChar ξ x ∂M.probMeasure) * ((1 / (N : ℂ)) * ∑ j : Fin N, starRingEnd ℂ (eChar ξ (X.1 j)))) := by
        simp_rw [← Finset.mul_sum]; ring
      rw [h1, h2, h3]; ring
    have hint1 : Integrable (fun ξ : Euc m => (1 / (N : ℂ) ^ 2) *
        ∑ i : Fin N, ∑ j : Fin N, (W ξ : ℂ) * (eChar ξ (X.1 i) * starRingEnd ℂ (eChar ξ (X.1 j)))) volume :=
      (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
        hW_int.mono' (by dsimp [W, eChar]; fun_prop : Continuous _).aestronglyMeasurable
          (Eventually.of_forall fun ξ => by
            rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hW_nn _), heChar_norm,
              Complex.norm_conj, heChar_norm, mul_one, mul_one])).const_mul _
    have hcont_int_c : Continuous (fun ξ : Euc m => ∫ y, starRingEnd ℂ (eChar ξ y) ∂M.probMeasure) :=
      continuous_of_dominated
        (fun ξ => (Complex.continuous_conj.comp (by dsimp [eChar]; fun_prop : Continuous fun y => eChar ξ y)).aestronglyMeasurable)
        (fun ξ => Eventually.of_forall fun y => by rw [Complex.norm_conj, heChar_norm]) (integrable_const 1)
        (Eventually.of_forall fun y => Complex.continuous_conj.comp (by dsimp [eChar]; fun_prop))
    have hcont_int : Continuous (fun ξ : Euc m => ∫ x, eChar ξ x ∂M.probMeasure) :=
      continuous_of_dominated
        (fun ξ => (by dsimp [eChar]; fun_prop : Continuous fun x => eChar ξ x).aestronglyMeasurable)
        (fun ξ => Eventually.of_forall fun x => (heChar_norm ξ x).le) (integrable_const 1)
        (Eventually.of_forall fun x => by dsimp [eChar]; fun_prop)
    have hint2 : Integrable (fun ξ : Euc m => (1 / (N : ℂ)) *
        ∑ i : Fin N, (W ξ : ℂ) * (eChar ξ (X.1 i) * ∫ y, starRingEnd ℂ (eChar ξ y) ∂M.probMeasure)) volume :=
      (integrable_finsetSum _ fun i _ => hW_int.mono'
        (show Continuous fun ξ : Euc m => (W ξ : ℂ) * (eChar ξ (X.1 i) * ∫ y, starRingEnd ℂ (eChar ξ y) ∂M.probMeasure) from
          (Complex.continuous_ofReal.comp (by dsimp [W]; fun_prop : Continuous W)).mul
            ((by dsimp [eChar]; fun_prop : Continuous fun ξ => eChar ξ (X.1 i)).mul hcont_int_c)).aestronglyMeasurable
        (Eventually.of_forall fun ξ => by
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hW_nn _), heChar_norm, one_mul]
          have h := norm_integral_le_of_norm_le_const (μ := M.probMeasure) (C := (1 : ℝ))
            (f := fun y => starRingEnd ℂ (eChar ξ y))
            (Eventually.of_forall fun y => by rw [Complex.norm_conj, heChar_norm])
          exact mul_le_of_le_one_right (hW_nn _) (by simpa [probReal_univ] using h))).const_mul _
    have hint3 : Integrable (fun ξ : Euc m => (1 / (N : ℂ)) *
        ∑ j : Fin N, (W ξ : ℂ) * ((∫ x, eChar ξ x ∂M.probMeasure) * starRingEnd ℂ (eChar ξ (X.1 j)))) volume :=
      (integrable_finsetSum _ fun j _ => hW_int.mono'
        (show Continuous fun ξ : Euc m => (W ξ : ℂ) * ((∫ x, eChar ξ x ∂M.probMeasure) * starRingEnd ℂ (eChar ξ (X.1 j))) from
          (Complex.continuous_ofReal.comp (by dsimp [W]; fun_prop : Continuous W)).mul
            (hcont_int.mul (Complex.continuous_conj.comp (by dsimp [eChar]; fun_prop : Continuous fun ξ => eChar ξ (X.1 j))))).aestronglyMeasurable
        (Eventually.of_forall fun ξ => by
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hW_nn _), Complex.norm_conj, heChar_norm, mul_one]
          have h := norm_integral_le_of_norm_le_const (μ := M.probMeasure) (C := (1 : ℝ))
            (Eventually.of_forall fun x => (heChar_norm ξ x).le)
          exact mul_le_of_le_one_right (hW_nn _) (by simpa [probReal_univ] using h))).const_mul _
    have hint4 : Integrable (fun ξ : Euc m => (W ξ : ℂ) *
        ((∫ x, eChar ξ x ∂M.probMeasure) * ∫ y, starRingEnd ℂ (eChar ξ y) ∂M.probMeasure)) volume :=
      hW_int.mono' (show Continuous fun ξ : Euc m => (W ξ : ℂ) *
          ((∫ x, eChar ξ x ∂M.probMeasure) * ∫ y, starRingEnd ℂ (eChar ξ y) ∂M.probMeasure) from
        (Complex.continuous_ofReal.comp (by dsimp [W]; fun_prop : Continuous W)).mul
          (hcont_int.mul hcont_int_c)).aestronglyMeasurable
        (Eventually.of_forall fun ξ => by
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hW_nn _)]
          have h1 : ‖∫ x, eChar ξ x ∂M.probMeasure‖ ≤ 1 := by
            simpa [probReal_univ] using norm_integral_le_of_norm_le_const (μ := M.probMeasure) (C := (1 : ℝ))
              (Eventually.of_forall fun x => (heChar_norm ξ x).le)
          have h2 : ‖∫ y, starRingEnd ℂ (eChar ξ y) ∂M.probMeasure‖ ≤ 1 := by
            simpa [probReal_univ] using norm_integral_le_of_norm_le_const (μ := M.probMeasure) (C := (1 : ℝ))
              (Eventually.of_forall fun y => by rw [Complex.norm_conj, heChar_norm])
          exact mul_le_of_le_one_right (hW_nn _) (by nlinarith [norm_nonneg (∫ x, eChar ξ x ∂M.probMeasure), norm_nonneg (∫ y, starRingEnd ℂ (eChar ξ y) ∂M.probMeasure)]))
    have hint12 : Integrable (fun ξ : Euc m =>
        (1 / (N : ℂ) ^ 2) * ∑ i : Fin N, ∑ j : Fin N, (W ξ : ℂ) * (eChar ξ (X.1 i) * starRingEnd ℂ (eChar ξ (X.1 j))) -
        (1 / (N : ℂ)) * ∑ i : Fin N, (W ξ : ℂ) * (eChar ξ (X.1 i) * ∫ y, starRingEnd ℂ (eChar ξ y) ∂M.probMeasure)) volume :=
      hint1.sub hint2
    have hint34 : Integrable (fun ξ : Euc m =>
        (1 / (N : ℂ)) * ∑ j : Fin N, (W ξ : ℂ) * ((∫ x, eChar ξ x ∂M.probMeasure) * starRingEnd ℂ (eChar ξ (X.1 j))) -
        (W ξ : ℂ) * ((∫ x, eChar ξ x ∂M.probMeasure) * ∫ y, starRingEnd ℂ (eChar ξ y) ∂M.probMeasure)) volume :=
      hint3.sub hint4
    rw [hexpand, integral_sub hint12 hint34, integral_sub hint1 hint2,
      integral_sub hint3 hint4, integral_const_mul, integral_const_mul, integral_const_mul,
      integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
        hW_int.mono' (by dsimp [W, eChar]; fun_prop : Continuous _).aestronglyMeasurable
          (Eventually.of_forall fun ξ => by
            rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hW_nn _), heChar_norm,
              Complex.norm_conj, heChar_norm, mul_one, mul_one]),
      integral_finsetSum _ fun i _ => hW_int.mono'
        (show Continuous fun ξ : Euc m => (W ξ : ℂ) * (eChar ξ (X.1 i) * ∫ y, starRingEnd ℂ (eChar ξ y) ∂M.probMeasure) from
          (Complex.continuous_ofReal.comp (by dsimp [W]; fun_prop : Continuous W)).mul
            ((by dsimp [eChar]; fun_prop : Continuous fun ξ => eChar ξ (X.1 i)).mul hcont_int_c)).aestronglyMeasurable
        (Eventually.of_forall fun ξ => by
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hW_nn _), heChar_norm, one_mul]
          have h := norm_integral_le_of_norm_le_const (μ := M.probMeasure) (C := (1 : ℝ))
            (f := fun y => starRingEnd ℂ (eChar ξ y))
            (Eventually.of_forall fun y => by rw [Complex.norm_conj, heChar_norm])
          exact mul_le_of_le_one_right (hW_nn _) (by simpa [probReal_univ] using h)),
      integral_finsetSum _ fun j _ => hW_int.mono'
        (show Continuous fun ξ : Euc m => (W ξ : ℂ) * ((∫ x, eChar ξ x ∂M.probMeasure) * starRingEnd ℂ (eChar ξ (X.1 j))) from
          (Complex.continuous_ofReal.comp (by dsimp [W]; fun_prop : Continuous W)).mul
            (hcont_int.mul (Complex.continuous_conj.comp (by dsimp [eChar]; fun_prop : Continuous fun ξ => eChar ξ (X.1 j))))).aestronglyMeasurable
        (Eventually.of_forall fun ξ => by
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hW_nn _), Complex.norm_conj, heChar_norm, mul_one]
          have h := norm_integral_le_of_norm_le_const (μ := M.probMeasure) (C := (1 : ℝ))
            (Eventually.of_forall fun x => (heChar_norm ξ x).le)
          exact mul_le_of_le_one_right (hW_nn _) (by simpa [probReal_univ] using h))]
    have hsum_ij : ∀ i : Fin N,
        (∫ ξ : Euc m, ∑ j : Fin N, (W ξ : ℂ) * (eChar ξ (X.1 i) * starRingEnd ℂ (eChar ξ (X.1 j))) ∂volume) =
        ∑ j : Fin N, ∫ ξ : Euc m, (W ξ : ℂ) * (eChar ξ (X.1 i) * starRingEnd ℂ (eChar ξ (X.1 j))) ∂volume := fun i =>
      integral_finsetSum _ fun j _ =>
        hW_int.mono' (by dsimp [W, eChar]; fun_prop : Continuous _).aestronglyMeasurable
          (Eventually.of_forall fun ξ => by
            rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hW_nn _), heChar_norm,
              Complex.norm_conj, heChar_norm, mul_one, mul_one])
    simp_rw [hsum_ij, ← hker_eq, hprob_xy]
    have hsum2 : ∑ i : Fin N, ∫ ξ : Euc m, (W ξ : ℂ) * (eChar ξ (X.1 i) * ∫ y, starRingEnd ℂ (eChar ξ y) ∂M.probMeasure) ∂volume =
        (N : ℂ) * ((u ^ ((m : ℝ) / 2) * (B / (N : ℝ)) : ℝ) : ℂ) := by
      rw [Finset.sum_congr rfl fun i _ => hprob_x (X.1 i) (X.2.1 i), Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
    have hsum3 : ∑ j : Fin N, ∫ ξ : Euc m, (W ξ : ℂ) * ((∫ x, eChar ξ x ∂M.probMeasure) * starRingEnd ℂ (eChar ξ (X.1 j))) ∂volume =
        (N : ℂ) * ((u ^ ((m : ℝ) / 2) * (B / (N : ℝ)) : ℝ) : ℂ) := by
      rw [Finset.sum_congr rfl fun j _ => hprob_y (X.1 j) (X.2.1 j), Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
    rw [hsum2, hsum3]
    have hNC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    unfold gaussD gaussH
    push_cast
    simp_rw [← Finset.mul_sum]
    field_simp [hNC]; ring
  -- Bound `I_FF = ∫ ξ, W ξ * ‖F_hat ξ‖^2 ≤ u^(m/2) * (B / N) * ∫ f^2 dσ_M`!
  have hI_FF : (∫ ξ : Euc m, W ξ * ‖F_hat ξ‖ ^ 2 ∂volume) ≤
      u ^ ((m : ℝ) / 2) * (B / (N : ℝ)) * ∫ y, (f y) ^ 2 ∂M.probMeasure := by
    have hFF_eq : (∫ ξ : Euc m, W ξ * ‖F_hat ξ‖ ^ 2 ∂volume) =
        u ^ ((m : ℝ) / 2) * ∫ x, (∫ y, Real.exp (-Real.pi * t * (R * ‖x - y‖) ^ 2) * (f x * f y) ∂M.probMeasure) ∂M.probMeasure := by
      apply Complex.ofReal_injective
      rw [← integral_ofReal_complex]
      have hnorm_sq : ∀ ξ : Euc m, ((W ξ * ‖F_hat ξ‖ ^ 2 : ℝ) : ℂ) =
          ∫ x, (W ξ : ℂ) * ((f x : ℂ) * (eChar ξ x * starRingEnd ℂ (F_hat ξ))) ∂M.probMeasure := fun ξ => by
        rw [Complex.ofReal_mul, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
        dsimp [F_hat]; rw [← integral_mul_const, ← integral_const_mul]; congr 1; ext x; ring
      simp_rw [hnorm_sq]
      have hprod_int : Integrable (Function.uncurry fun (ξ x : Euc m) =>
          (W ξ : ℂ) * ((f x : ℂ) * (eChar ξ x * starRingEnd ℂ (F_hat ξ)))) (volume.prod M.probMeasure) := by
        have hdom : Integrable (fun p : Euc m × Euc m => W p.1 * Mf ^ 2) (volume.prod M.probMeasure) :=
          hW_prod.mul_const (Mf ^ 2)
        refine hdom.mono' ((Complex.continuous_ofReal.comp (by dsimp [W]; fun_prop : Continuous W) |>.comp continuous_fst).mul
          (((Complex.continuous_ofReal.comp hf).comp continuous_snd).mul
            ((by dsimp [eChar]; fun_prop : Continuous fun p : Euc m × Euc m => eChar p.1 p.2).mul
              ((Complex.continuous_conj.comp hF_cont).comp continuous_fst)))).aestronglyMeasurable ?_
        have hae : ∀ᵐ p : Euc m × Euc m ∂(volume.prod M.probMeasure), p.2 ∈ M.carrier :=
          Measure.quasiMeasurePreserving_snd.ae (ae_iff.mpr (probMeasure_compl_zero M))
        filter_upwards [hae] with p hp
        dsimp only [Function.uncurry]
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hW_nn _),
          Complex.norm_real, Real.norm_eq_abs, heChar_norm, one_mul, Complex.norm_conj, sq]
        exact mul_le_mul_of_nonneg_left (mul_le_mul (hf_le_M p.2 hp) (hF_bd p.1) (norm_nonneg _) hMf_pos.le) (hW_nn _)
      rw [integral_integral_swap hprod_int]
      have hinner_x : ∀ x : Euc m,
          (∫ ξ : Euc m, (W ξ : ℂ) * ((f x : ℂ) * (eChar ξ x * starRingEnd ℂ (F_hat ξ))) ∂volume) =
          ((u ^ ((m : ℝ) / 2) * ∫ y, Real.exp (-Real.pi * t * (R * ‖x - y‖) ^ 2) * (f x * f y) ∂M.probMeasure : ℝ) : ℂ) := by
        intro x
        have hF_conj : ∀ ξ, starRingEnd ℂ (F_hat ξ) = ∫ y, (f y : ℂ) * starRingEnd ℂ (eChar ξ y) ∂M.probMeasure := fun ξ => by
          dsimp [F_hat]; rw [← integral_conj]; congr 1; ext y; simp [Complex.conj_ofReal]
        simp_rw [hF_conj]
        have hpull : ∀ ξ : Euc m, (W ξ : ℂ) * ((f x : ℂ) * (eChar ξ x * ∫ y, (f y : ℂ) * starRingEnd ℂ (eChar ξ y) ∂M.probMeasure)) =
            ∫ y, (W ξ : ℂ) * (((f x * f y : ℝ) : ℂ) * (eChar ξ x * starRingEnd ℂ (eChar ξ y))) ∂M.probMeasure := fun ξ => by
          rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul]; congr 1; ext y; push_cast; ring
        simp_rw [hpull]
        have hprod_y : Integrable (Function.uncurry fun (ξ y : Euc m) =>
            (W ξ : ℂ) * (((f x * f y : ℝ) : ℂ) * (eChar ξ x * starRingEnd ℂ (eChar ξ y)))) (volume.prod M.probMeasure) := by
          have hdom : Integrable (fun p : Euc m × Euc m => W p.1 * (|f x| * Mf)) (volume.prod M.probMeasure) :=
            hW_prod.mul_const _
          refine hdom.mono' (by dsimp [Function.uncurry, W, eChar]; fun_prop : Continuous _).aestronglyMeasurable ?_
          have hae : ∀ᵐ p : Euc m × Euc m ∂(volume.prod M.probMeasure), p.2 ∈ M.carrier :=
            Measure.quasiMeasurePreserving_snd.ae (ae_iff.mpr (probMeasure_compl_zero M))
          filter_upwards [hae] with p hp
          dsimp only [Function.uncurry]
          rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hW_nn _),
            Complex.norm_real, Real.norm_eq_abs, abs_mul, heChar_norm, Complex.norm_conj, heChar_norm, mul_one, mul_one]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hf_le_M p.2 hp) (abs_nonneg _)) (hW_nn _)
        rw [integral_integral_swap hprod_y]
        have heach_y : ∀ y : Euc m,
            (∫ ξ : Euc m, (W ξ : ℂ) * (((f x * f y : ℝ) : ℂ) * (eChar ξ x * starRingEnd ℂ (eChar ξ y))) ∂volume) =
            ((u ^ ((m : ℝ) / 2) * (Real.exp (-Real.pi * t * (R * ‖x - y‖) ^ 2) * (f x * f y)) : ℝ) : ℂ) := fun y => by
          have hrew : (fun ξ : Euc m => (W ξ : ℂ) * (((f x * f y : ℝ) : ℂ) * (eChar ξ x * starRingEnd ℂ (eChar ξ y)))) =
              fun ξ => ((f x * f y : ℝ) : ℂ) * ((W ξ : ℂ) * (eChar ξ x * starRingEnd ℂ (eChar ξ y))) := by ext ξ; ring
          rw [hrew, integral_const_mul, ← hker_eq x y]; push_cast; ring
        simp_rw [heach_y]
        rw [integral_ofReal_complex, integral_const_mul]
      simp_rw [hinner_x]
      rw [integral_ofReal_complex, integral_const_mul]
    rw [hFF_eq, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hu_pos.le _)
    -- `f x * f y ≤ (f x^2 + f y^2) / 2`!
    have hprod_le : (∫ x, (∫ y, Real.exp (-Real.pi * t * (R * ‖x - y‖) ^ 2) * (f x * f y) ∂M.probMeasure) ∂M.probMeasure) ≤
        ∫ x, (∫ y, Real.exp (-Real.pi * t * (R * ‖x - y‖) ^ 2) * (((f x) ^ 2 + (f y) ^ 2) / 2) ∂M.probMeasure) ∂M.probMeasure := by
      have hint_l : Integrable (Function.uncurry fun x y => Real.exp (-Real.pi * t * (R * ‖x - y‖) ^ 2) * (f x * f y))
          (M.probMeasure.prod M.probMeasure) := by
        refine (integrable_const (Mf ^ 2)).mono' (by fun_prop : Continuous _).aestronglyMeasurable ?_
        have hae1 : ∀ᵐ p : Euc m × Euc m ∂(M.probMeasure.prod M.probMeasure), p.1 ∈ M.carrier :=
          Measure.quasiMeasurePreserving_fst.ae (ae_iff.mpr (probMeasure_compl_zero M))
        have hae2 : ∀ᵐ p : Euc m × Euc m ∂(M.probMeasure.prod M.probMeasure), p.2 ∈ M.carrier :=
          Measure.quasiMeasurePreserving_snd.ae (ae_iff.mpr (probMeasure_compl_zero M))
        filter_upwards [hae1, hae2] with p hx hy
        dsimp only [Function.uncurry]
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_mul, sq Mf]
        have hexp1 : Real.exp (-Real.pi * t * (R * ‖p.1 - p.2‖) ^ 2) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by rw [neg_mul, neg_mul]; linarith [show 0 ≤ Real.pi * t * (R * ‖p.1 - p.2‖) ^ 2 by positivity])
        exact (mul_le_mul hexp1 (mul_le_mul (hf_le_M p.1 hx) (hf_le_M p.2 hy) (abs_nonneg _) hMf_pos.le) (by positivity) zero_le_one).trans_eq (one_mul _)
      have hint_r : Integrable (Function.uncurry fun x y => Real.exp (-Real.pi * t * (R * ‖x - y‖) ^ 2) * (((f x) ^ 2 + (f y) ^ 2) / 2))
          (M.probMeasure.prod M.probMeasure) := by
        refine (integrable_const (Mf ^ 2)).mono' (by fun_prop : Continuous _).aestronglyMeasurable ?_
        have hae1 : ∀ᵐ p : Euc m × Euc m ∂(M.probMeasure.prod M.probMeasure), p.1 ∈ M.carrier :=
          Measure.quasiMeasurePreserving_fst.ae (ae_iff.mpr (probMeasure_compl_zero M))
        have hae2 : ∀ᵐ p : Euc m × Euc m ∂(M.probMeasure.prod M.probMeasure), p.2 ∈ M.carrier :=
          Measure.quasiMeasurePreserving_snd.ae (ae_iff.mpr (probMeasure_compl_zero M))
        filter_upwards [hae1, hae2] with p hx hy
        dsimp only [Function.uncurry]
        rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (by positivity))]
        have hexp1 : Real.exp (-Real.pi * t * (R * ‖p.1 - p.2‖) ^ 2) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by rw [neg_mul, neg_mul]; linarith [show 0 ≤ Real.pi * t * (R * ‖p.1 - p.2‖) ^ 2 by positivity])
        have h1 : (f p.1) ^ 2 ≤ Mf ^ 2 := by simpa [sq_abs] using sq_le_sq' (by linarith [abs_nonneg (f p.1)]) (hf_le_M p.1 hx)
        have h2 : (f p.2) ^ 2 ≤ Mf ^ 2 := by simpa [sq_abs] using sq_le_sq' (by linarith [abs_nonneg (f p.2)]) (hf_le_M p.2 hy)
        exact (mul_le_mul hexp1 (by linarith) (by positivity) zero_le_one).trans_eq (one_mul _)
      have hl_eq : (∫ x, (∫ y, Real.exp (-Real.pi * t * (R * ‖x - y‖) ^ 2) * (f x * f y) ∂M.probMeasure) ∂M.probMeasure) =
          ∫ p, Function.uncurry (fun x y => Real.exp (-Real.pi * t * (R * ‖x - y‖) ^ 2) * (f x * f y)) p ∂(M.probMeasure.prod M.probMeasure) :=
        (integral_prod _ hint_l).symm
      have hr_eq : (∫ x, (∫ y, Real.exp (-Real.pi * t * (R * ‖x - y‖) ^ 2) * (((f x) ^ 2 + (f y) ^ 2) / 2) ∂M.probMeasure) ∂M.probMeasure) =
          ∫ p, Function.uncurry (fun x y => Real.exp (-Real.pi * t * (R * ‖x - y‖) ^ 2) * (((f x) ^ 2 + (f y) ^ 2) / 2)) p ∂(M.probMeasure.prod M.probMeasure) :=
        (integral_prod _ hint_r).symm
      rw [hl_eq, hr_eq]
      exact integral_mono hint_l hint_r fun p => mul_le_mul_of_nonneg_left
        (by nlinarith [sq_nonneg (f p.1 - f p.2)]) (Real.exp_nonneg _)
    have hrhs_eq : (∫ x, (∫ y, Real.exp (-Real.pi * t * (R * ‖x - y‖) ^ 2) * (((f x) ^ 2 + (f y) ^ 2) / 2) ∂M.probMeasure) ∂M.probMeasure) =
        (B / (N : ℝ)) * ∫ y, (f y) ^ 2 ∂M.probMeasure := by
      have hint_sq : Integrable (Function.uncurry fun x y => Real.exp (-Real.pi * t * (R * ‖x - y‖) ^ 2) * (f y) ^ 2)
          (M.probMeasure.prod M.probMeasure) := by
        refine (integrable_const (Mf ^ 2)).mono' (by fun_prop : Continuous _).aestronglyMeasurable ?_
        have hae : ∀ᵐ p : Euc m × Euc m ∂(M.probMeasure.prod M.probMeasure), p.2 ∈ M.carrier :=
          Measure.quasiMeasurePreserving_snd.ae (ae_iff.mpr (probMeasure_compl_zero M))
        filter_upwards [hae] with p hp
        dsimp only [Function.uncurry]
        rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (sq_nonneg _))]
        have hexp1 : Real.exp (-Real.pi * t * (R * ‖p.1 - p.2‖) ^ 2) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by rw [neg_mul, neg_mul]; linarith [show 0 ≤ Real.pi * t * (R * ‖p.1 - p.2‖) ^ 2 by positivity])
        have h2 : (f p.2) ^ 2 ≤ Mf ^ 2 := by simpa [sq_abs] using sq_le_sq' (by linarith [abs_nonneg (f p.2)]) (hf_le_M p.2 hp)
        exact (mul_le_mul hexp1 h2 (sq_nonneg _) zero_le_one).trans_eq (one_mul _)
      have hterm1 : (∫ x, (∫ y, Real.exp (-Real.pi * t * (R * ‖x - y‖) ^ 2) * (f x) ^ 2 ∂M.probMeasure) ∂M.probMeasure) =
          (B / (N : ℝ)) * ∫ x, (f x) ^ 2 ∂M.probMeasure := by
        have hae : ∀ᵐ x ∂M.probMeasure, (∫ y, Real.exp (-Real.pi * t * (R * ‖x - y‖) ^ 2) * (f x) ^ 2 ∂M.probMeasure) =
            (B / (N : ℝ)) * (f x) ^ 2 := by
          filter_upwards [ae_iff.mpr (probMeasure_compl_zero M)] with x hx
          rw [integral_mul_const, integral_probMeasure]
          have hrow : (∫ y, Real.exp (-Real.pi * t * (R * ‖x - y‖) ^ 2) ∂M.volMeasure) =
              rowIntegral M.volMeasure M.basePoint (R ^ 2 * t) := by
            rw [← rowIntegral_eq_basePoint M hx (R ^ 2 * t)]; unfold rowIntegral; congr 1; ext y; congr 1; ring
          have hB_def : B = ((N : ℝ) / M.vol) * rowIntegral M.volMeasure M.basePoint (R ^ 2 * t) := rfl
          rw [hrow, hB_def]; field_simp [M.vol_pos.ne', hN_pos.ne']
        rw [integral_congr_ae hae, integral_const_mul]
      have hterm2 : (∫ x, (∫ y, Real.exp (-Real.pi * t * (R * ‖x - y‖) ^ 2) * (f y) ^ 2 ∂M.probMeasure) ∂M.probMeasure) =
          (B / (N : ℝ)) * ∫ y, (f y) ^ 2 ∂M.probMeasure := by
        rw [integral_integral_swap hint_sq]
        have hae : ∀ᵐ y ∂M.probMeasure, (∫ x, Real.exp (-Real.pi * t * (R * ‖x - y‖) ^ 2) * (f y) ^ 2 ∂M.probMeasure) =
            (B / (N : ℝ)) * (f y) ^ 2 := by
          filter_upwards [ae_iff.mpr (probMeasure_compl_zero M)] with y hy
          rw [integral_mul_const, integral_probMeasure]
          have hrow : (∫ x, Real.exp (-Real.pi * t * (R * ‖x - y‖) ^ 2) ∂M.volMeasure) =
              rowIntegral M.volMeasure M.basePoint (R ^ 2 * t) := by
            rw [← rowIntegral_eq_basePoint M hy (R ^ 2 * t)]; unfold rowIntegral; congr 1; ext x; rw [norm_sub_rev]; congr 1; ring
          have hB_def : B = ((N : ℝ) / M.vol) * rowIntegral M.volMeasure M.basePoint (R ^ 2 * t) := rfl
          rw [hrow, hB_def]; field_simp [M.vol_pos.ne', hN_pos.ne']
        rw [integral_congr_ae hae, integral_const_mul]
      have hsplit : ∀ x : Euc m,
          (∫ y, Real.exp (-Real.pi * t * (R * ‖x - y‖) ^ 2) * (((f x) ^ 2 + (f y) ^ 2) / 2) ∂M.probMeasure) =
          (1 / 2 : ℝ) * ((∫ y, Real.exp (-Real.pi * t * (R * ‖x - y‖) ^ 2) * (f x) ^ 2 ∂M.probMeasure) +
            ∫ y, Real.exp (-Real.pi * t * (R * ‖x - y‖) ^ 2) * (f y) ^ 2 ∂M.probMeasure) := fun x => by
        have h1 : Integrable (fun y => Real.exp (-Real.pi * t * (R * ‖x - y‖) ^ 2) * (f x) ^ 2) M.probMeasure :=
          (integrable_const ((f x) ^ 2)).mono' (by fun_prop : Continuous _).aestronglyMeasurable
            (Eventually.of_forall fun y => by
              rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (sq_nonneg _))]
              have hexp1 : Real.exp (-Real.pi * t * (R * ‖x - y‖) ^ 2) ≤ 1 :=
                Real.exp_le_one_iff.mpr (by rw [neg_mul, neg_mul]; linarith [show 0 ≤ Real.pi * t * (R * ‖x - y‖) ^ 2 by positivity])
              exact mul_le_of_le_one_left (sq_nonneg _) hexp1)
        have h2 : Integrable (fun y => Real.exp (-Real.pi * t * (R * ‖x - y‖) ^ 2) * (f y) ^ 2) M.probMeasure := by
          refine (integrable_const (Mf ^ 2)).mono' (by fun_prop : Continuous _).aestronglyMeasurable ?_
          filter_upwards [ae_iff.mpr (probMeasure_compl_zero M)] with y hy
          rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (sq_nonneg _))]
          have hexp1 : Real.exp (-Real.pi * t * (R * ‖x - y‖) ^ 2) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by rw [neg_mul, neg_mul]; linarith [show 0 ≤ Real.pi * t * (R * ‖x - y‖) ^ 2 by positivity])
          have hy2 : (f y) ^ 2 ≤ Mf ^ 2 := by simpa [sq_abs] using sq_le_sq' (by linarith [abs_nonneg (f y)]) (hf_le_M y hy)
          exact (mul_le_mul hexp1 hy2 (sq_nonneg _) zero_le_one).trans_eq (one_mul _)
        rw [← integral_add h1 h2, ← integral_const_mul]
        congr 1; ext y; ring
      simp_rw [hsplit]
      have hint1_x : Integrable (fun x => ∫ y, Real.exp (-Real.pi * t * (R * ‖x - y‖) ^ 2) * (f x) ^ 2 ∂M.probMeasure) M.probMeasure := by
        refine (integrable_const (Mf ^ 2)).mono' ?_ ?_
        · exact ((continuous_of_dominated (fun x => (by fun_prop : Continuous fun y => Real.exp (-Real.pi * t * (R * ‖x - y‖) ^ 2)).aestronglyMeasurable)
            (fun x => Eventually.of_forall fun y => by
              rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
              exact Real.exp_le_one_iff.mpr (by rw [neg_mul, neg_mul]; linarith [show 0 ≤ Real.pi * t * (R * ‖x - y‖) ^ 2 by positivity]))
            (integrable_const 1) (Eventually.of_forall fun y => by fun_prop)).mul (hf.pow 2)).aestronglyMeasurable.congr
            (Eventually.of_forall fun x => by dsimp; rw [integral_mul_const])
        · filter_upwards [ae_iff.mpr (probMeasure_compl_zero M)] with x hx
          rw [integral_mul_const, Real.norm_of_nonneg (mul_nonneg (integral_nonneg fun _ => Real.exp_nonneg _) (sq_nonneg _))]
          have h1 : (∫ y, Real.exp (-Real.pi * t * (R * ‖x - y‖) ^ 2) ∂M.probMeasure) ≤ 1 := by
            calc _ ≤ ∫ _y, (1 : ℝ) ∂M.probMeasure := integral_mono ((integrable_const (1 : ℝ)).mono'
                  (by fun_prop : Continuous _).aestronglyMeasurable (Eventually.of_forall fun y => by
                    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
                    exact Real.exp_le_one_iff.mpr (by rw [neg_mul, neg_mul]; linarith [show 0 ≤ Real.pi * t * (R * ‖x - y‖) ^ 2 by positivity])))
                  (integrable_const 1) (fun y => Real.exp_le_one_iff.mpr (by rw [neg_mul, neg_mul]; linarith [show 0 ≤ Real.pi * t * (R * ‖x - y‖) ^ 2 by positivity]))
              _ = 1 := by rw [integral_const, probReal_univ, one_smul]
          have hx2 : (f x) ^ 2 ≤ Mf ^ 2 := by simpa [sq_abs] using sq_le_sq' (by linarith [abs_nonneg (f x)]) (hf_le_M x hx)
          exact (mul_le_mul h1 hx2 (sq_nonneg _) zero_le_one).trans_eq (one_mul _)
      have hint2_x : Integrable (fun x => ∫ y, Real.exp (-Real.pi * t * (R * ‖x - y‖) ^ 2) * (f y) ^ 2 ∂M.probMeasure) M.probMeasure :=
        hint_sq.integral_prod_left
      rw [integral_const_mul, integral_add hint1_x hint2_x, hterm1, hterm2]; ring
    exact hprod_le.trans_eq hrhs_eq
  -- Apply elementary Cauchy--Schwarz `∀ λ : ℝ, 0 ≤ ∫ W * (‖A‖ + λ ‖F‖)^2`!
  have hCS : ‖∫ ξ : Euc m, (W ξ : ℂ) * (A_hat ξ * starRingEnd ℂ (F_hat ξ)) ∂volume‖ ^ 2 ≤
      (∫ ξ : Euc m, W ξ * ‖A_hat ξ‖ ^ 2 ∂volume) * (∫ ξ : Euc m, W ξ * ‖F_hat ξ‖ ^ 2 ∂volume) := by
    have hnorm_le : ‖∫ ξ : Euc m, (W ξ : ℂ) * (A_hat ξ * starRingEnd ℂ (F_hat ξ)) ∂volume‖ ≤
        ∫ ξ : Euc m, W ξ * (‖A_hat ξ‖ * ‖F_hat ξ‖) ∂volume := by
      calc _ ≤ ∫ ξ : Euc m, ‖(W ξ : ℂ) * (A_hat ξ * starRingEnd ℂ (F_hat ξ))‖ ∂volume := norm_integral_le_integral_norm _
        _ = ∫ ξ : Euc m, W ξ * (‖A_hat ξ‖ * ‖F_hat ξ‖) ∂volume := by
            congr 1; ext ξ; rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hW_nn _), Complex.norm_conj]
    have h1 : Integrable (fun ξ : Euc m => W ξ * ‖A_hat ξ‖ ^ 2) volume :=
      (hW_int.mul_const 4).mono' ((by dsimp [W]; fun_prop : Continuous W).mul (hA_cont.norm.pow 2)).aestronglyMeasurable
        (Eventually.of_forall fun ξ => by
          rw [Real.norm_of_nonneg (mul_nonneg (hW_nn _) (sq_nonneg _))]
          exact mul_le_mul_of_nonneg_left (by nlinarith [hA_bd ξ, norm_nonneg (A_hat ξ)]) (hW_nn _))
    have h2 : Integrable (fun ξ : Euc m => W ξ * ‖F_hat ξ‖ ^ 2) volume :=
      (hW_int.mul_const (Mf ^ 2)).mono' ((by dsimp [W]; fun_prop : Continuous W).mul (hF_cont.norm.pow 2)).aestronglyMeasurable
        (Eventually.of_forall fun ξ => by
          rw [Real.norm_of_nonneg (mul_nonneg (hW_nn _) (sq_nonneg _))]
          exact mul_le_mul_of_nonneg_left (by nlinarith [hF_bd ξ, norm_nonneg (F_hat ξ)]) (hW_nn _))
    have h12 : Integrable (fun ξ : Euc m => W ξ * (‖A_hat ξ‖ * ‖F_hat ξ‖)) volume :=
      (hW_int.mul_const (2 * Mf)).mono'
        ((by dsimp [W]; fun_prop : Continuous W).mul (hA_cont.norm.mul hF_cont.norm)).aestronglyMeasurable
        (Eventually.of_forall fun ξ => by
          rw [Real.norm_of_nonneg (mul_nonneg (hW_nn _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)))]
          exact mul_le_mul_of_nonneg_left (mul_le_mul (hA_bd ξ) (hF_bd ξ) (norm_nonneg _) (by norm_num)) (hW_nn _))
    -- Nonnegativity of `a * λ^2 + 2 * b * λ + c` for all `λ : ℝ` gives `b^2 ≤ a * c`!
    let a : ℝ := ∫ ξ : Euc m, W ξ * ‖A_hat ξ‖ ^ 2 ∂volume
    let b : ℝ := ∫ ξ : Euc m, W ξ * (‖A_hat ξ‖ * ‖F_hat ξ‖) ∂volume
    let c : ℝ := ∫ ξ : Euc m, W ξ * ‖F_hat ξ‖ ^ 2 ∂volume
    have hquad : ∀ lam : ℝ, 0 ≤ a * lam ^ 2 + 2 * b * lam + c := fun lam => by
      have hrew : a * lam ^ 2 + 2 * b * lam + c =
          ∫ ξ : Euc m, W ξ * (lam * ‖A_hat ξ‖ + ‖F_hat ξ‖) ^ 2 ∂volume := by
        have hpt : (fun ξ : Euc m => W ξ * (lam * ‖A_hat ξ‖ + ‖F_hat ξ‖) ^ 2) =
            fun ξ => lam ^ 2 * (W ξ * ‖A_hat ξ‖ ^ 2) + (2 * lam) * (W ξ * (‖A_hat ξ‖ * ‖F_hat ξ‖)) +
              W ξ * ‖F_hat ξ‖ ^ 2 := by ext ξ; ring
        have h1m : Integrable (fun ξ : Euc m => lam ^ 2 * (W ξ * ‖A_hat ξ‖ ^ 2)) volume := h1.const_mul _
        have h12m : Integrable (fun ξ : Euc m => (2 * lam) * (W ξ * (‖A_hat ξ‖ * ‖F_hat ξ‖))) volume := h12.const_mul _
        have h1_12 : Integrable (fun ξ : Euc m => lam ^ 2 * (W ξ * ‖A_hat ξ‖ ^ 2) + (2 * lam) * (W ξ * (‖A_hat ξ‖ * ‖F_hat ξ‖))) volume :=
          h1m.add h12m
        rw [hpt, integral_add h1_12 h2, integral_add h1m h12m, integral_const_mul, integral_const_mul]
        dsimp [a, b, c]; ring
      rw [hrew]
      exact integral_nonneg fun ξ => mul_nonneg (hW_nn _) (sq_nonneg _)
    have hb2_le : b ^ 2 ≤ a * c := by
      have ha_nn : 0 ≤ a := integral_nonneg fun ξ => mul_nonneg (hW_nn _) (sq_nonneg _)
      rcases eq_or_lt_of_le ha_nn with ha0 | ha_pos
      · rw [← ha0, zero_mul]
        have hb0 : b = 0 := by
          by_contra hbne
          have h1' := hquad (-(c + 1) / (2 * b))
          rw [← ha0, zero_mul, zero_add] at h1'
          have h2' : 2 * b * (-(c + 1) / (2 * b)) + c = -1 := by field_simp [hbne]; ring
          linarith
        rw [hb0]; norm_num
      · have h1' := hquad (-b / a)
        have h2' : a * (-b / a) ^ 2 + 2 * b * (-b / a) + c = (a * c - b ^ 2) / a := by
          field_simp [ha_pos.ne']; ring
        rw [h2', div_nonneg_iff] at h1'
        rcases h1' with ⟨h, _⟩ | ⟨_, h⟩
        · linarith
        · linarith
    calc ‖∫ ξ : Euc m, (W ξ : ℂ) * (A_hat ξ * starRingEnd ℂ (F_hat ξ)) ∂volume‖ ^ 2
        ≤ b ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
      _ ≤ a * c := hb2_le
  -- Cancel `(u^(m/2))^2 * (B / N)^2` from `hCS`!
  rw [hI_AF, Complex.norm_real, Real.norm_eq_abs, sq_abs, hI_AA] at hCS
  have hD_nn : 0 ≤ gaussD M.volMeasure M.basePoint M.vol d X.1 t := by
    have : 0 ≤ u ^ ((m : ℝ) / 2) * (gaussD M.volMeasure M.basePoint M.vol d X.1 t / (N : ℝ)) := by
      rw [← hI_AA]; exact integral_nonneg fun ξ => mul_nonneg (hW_nn _) (sq_nonneg _)
    have hup : 0 < u ^ ((m : ℝ) / 2) := Real.rpow_pos_of_pos hu_pos _
    have h1 : 0 ≤ gaussD M.volMeasure M.basePoint M.vol d X.1 t / (N : ℝ) := nonneg_of_mul_nonneg_right this hup
    exact (div_nonneg_iff.mp h1).resolve_right (by intro ⟨_, h⟩; linarith) |>.1
  have hCS2 := hCS.trans (mul_le_mul_of_nonneg_left hI_FF (by
    have := Real.rpow_pos_of_pos hu_pos ((m : ℝ) / 2); positivity))
  have hfactor_pos : 0 < (u ^ ((m : ℝ) / 2)) ^ 2 * (B / (N : ℝ)) ^ 2 := by
    have := Real.rpow_pos_of_pos hu_pos ((m : ℝ) / 2); positivity
  have hlhs_eq : (u ^ ((m : ℝ) / 2) * (B / (N : ℝ)) *
      ((1 / (N : ℝ)) * (∑ i : Fin N, fSmooth (X.1 i)) - ∫ y, f y ∂M.probMeasure)) ^ 2 =
      ((u ^ ((m : ℝ) / 2)) ^ 2 * (B / (N : ℝ)) ^ 2) *
      ((1 / (N : ℝ)) * (∑ i : Fin N, fSmooth (X.1 i)) - ∫ y, f y ∂M.probMeasure) ^ 2 := by ring
  have hrhs_eq : u ^ ((m : ℝ) / 2) * (gaussD M.volMeasure M.basePoint M.vol d X.1 t / (N : ℝ)) *
      (u ^ ((m : ℝ) / 2) * (B / (N : ℝ)) * ∫ y, (f y) ^ 2 ∂M.probMeasure) =
      ((u ^ ((m : ℝ) / 2)) ^ 2 * (B / (N : ℝ)) ^ 2) *
      ((gaussD M.volMeasure M.basePoint M.vol d X.1 t / B) * ∫ y, (f y) ^ 2 ∂M.probMeasure) := by
    field_simp [hB_pos.ne', hN_pos.ne']
  rw [hlhs_eq, hrhs_eq] at hCS2
  exact le_of_mul_le_mul_left hCS2 hfactor_pos

/-- Target 07 Part 1 (Theorem 1.1(1), Lemma 6.1): macroscopic uniform distribution of every
near-optimal sequence `(X N)` on `M`. -/
theorem t07_part1_equidistribution (d m : ℕ) (Λ : UnitLattice d) (M : HomogeneousManifold d m)
    (X : ∀ N : ℕ, Config M.carrier N)
    (hmag : IsMagicLattice d Λ) (huo : GaussianUniversalOptimality Λ)
    (hnear : NearOptimalAny M.carrier d X)
    (f : Euc m → ℝ) (hf : Continuous f) :
    Tendsto (fun N : ℕ => (1 / (N : ℝ)) * ∑ i : Fin N, f ((X N).1 i))
      atTop (nhds (∫ x, f x ∂M.probMeasure)) := by
  have hd : 2 ≤ d := two_le_of_isMagicLattice hmag
  have hd_pos : 0 < d := by omega
  have : IsFiniteMeasure M.volMeasure := M.isFiniteMeasure
  have : IsProbabilityMeasure M.probMeasure := probMeasure_isProbabilityMeasure M
  have hH_sat := (nearOptimalAny_gaussian_saturation Λ M X hmag huo hnear).1
  -- Bound `f` on compact `M.carrier`
  obtain ⟨Cf, hCf_bd⟩ := M.isCompact.exists_bound_of_continuousOn hf.continuousOn
  let Mf : ℝ := max Cf 0 + 1
  have hMf_pos : 0 < Mf := by dsimp [Mf]; positivity
  have hf_le_M : ∀ x ∈ M.carrier, |f x| ≤ Mf := fun x hx => by
    have h1 := hCf_bd x hx; rw [Real.norm_eq_abs] at h1
    exact h1.trans (by dsimp [Mf]; linarith [le_max_left Cf 0])
  have hf2_nn : 0 ≤ ∫ y, (f y) ^ 2 ∂M.probMeasure := integral_nonneg fun _ => sq_nonneg _
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- Step 1: Choose small `t > 0` so `(t^(d/2) * Θ_Λ(t) - 1) * ∫ f^2 < (ε / 4)^2`!
  -- By Poisson summation, `t^(d/2) * Θ_Λ(t) - 1 = Θ_{Λ^*}(t⁻¹) - 1 → 0` as `t ↓ 0`!
  have hdual_lim : Tendsto (fun k : ℕ => Λ.dual.thetaSeries ((k : ℝ) + 1) - 1) atTop (nhds 0) := by
    rcases unitLattice_theta_sub_one_exp_decay Λ.dual with ⟨A₀, γ, hA₀, hγ, hdec⟩
    refine squeeze_zero (fun k => unitLattice_theta_sub_one_nonneg Λ.dual (by positivity))
      (fun k => hdec ((k : ℝ) + 1) (by linarith [Nat.cast_nonneg (α := ℝ) k])) ?_
    have h1 : Tendsto (fun k : ℕ => A₀ * Real.exp (-γ * ((k : ℝ) + 1))) atTop (nhds 0) := by
      have harg : Tendsto (fun k : ℕ => -γ * ((k : ℝ) + 1)) atTop atBot :=
        Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hγ)
          (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
      simpa using (Real.tendsto_exp_atBot.comp harg).const_mul A₀
    exact h1
  let target : ℝ := (ε / 4) ^ 2 / ((∫ y, (f y) ^ 2 ∂M.probMeasure) + 1)
  have htarget_pos : 0 < target := by dsimp [target]; positivity
  rcases (Metric.tendsto_atTop.mp hdual_lim) (target / 2) (half_pos htarget_pos) with ⟨k₀, hk₀⟩
  let t : ℝ := ((k₀ : ℝ) + 1)⁻¹
  have ht_pos : 0 < t := inv_pos.mpr (by positivity)
  have ht_small : t ^ ((d : ℝ) / 2) * Λ.thetaSeries t - 1 < target / 2 := by
    have hpois := unitLattice_theta_poisson Λ ht_pos
    have hcancel : t ^ ((d : ℝ) / 2) * t ^ (-(d : ℝ) / 2) = 1 := by
      rw [← Real.rpow_add ht_pos, show (d : ℝ) / 2 + -(d : ℝ) / 2 = 0 by ring, Real.rpow_zero]
    have hinv : t⁻¹ = (k₀ : ℝ) + 1 := inv_inv _
    have heq : t ^ ((d : ℝ) / 2) * Λ.thetaSeries t - 1 = Λ.dual.thetaSeries ((k₀ : ℝ) + 1) - 1 := by
      rw [hpois, ← mul_assoc, hcancel, one_mul, hinv]
    rw [heq]
    have h1 := hk₀ k₀ le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (unitLattice_theta_sub_one_nonneg Λ.dual (by positivity))] at h1
    exact h1
  -- Step 2: Uniform continuity of `f` on compact `M.carrier` gives `δ > 0` for `ε / 4`!
  have hunif := M.isCompact.uniformContinuousOn_of_continuous hf.continuousOn
  rw [Metric.uniformContinuousOn_iff] at hunif
  rcases hunif (ε / 4) (by linarith) with ⟨δ, hδ_pos, hδ⟩
  -- Step 3: As `N → ∞`:
  -- (a) `gaussD(X N, t) / gaussB(t) → t^(d/2) * Θ_Λ(t) - 1 < target / 2`, so eventually `< target`!
  have hB_lim : Tendsto (fun N : ℕ => gaussB M.volMeasure M.basePoint M.vol d N t)
      atTop (nhds (t ^ (-(d : ℝ) / 2))) := gaussB_tendsto_pointwise M hd ht_pos
  have hD_lim : Tendsto (fun N : ℕ => gaussD M.volMeasure M.basePoint M.vol d (X N).1 t)
      atTop (nhds (Λ.thetaSeries t - t ^ (-(d : ℝ) / 2))) :=
    (hH_sat t ht_pos).sub hB_lim
  have hratio_lim : Tendsto (fun N : ℕ => gaussD M.volMeasure M.basePoint M.vol d (X N).1 t /
      gaussB M.volMeasure M.basePoint M.vol d N t)
      atTop (nhds (t ^ ((d : ℝ) / 2) * Λ.thetaSeries t - 1)) := by
    have htp : t ^ (-(d : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos ht_pos _).ne'
    have h1 := hD_lim.div hB_lim htp
    have hval : (Λ.thetaSeries t - t ^ (-(d : ℝ) / 2)) / t ^ (-(d : ℝ) / 2) =
        t ^ ((d : ℝ) / 2) * Λ.thetaSeries t - 1 := by
      rw [sub_div, div_self htp, div_eq_mul_inv, ← Real.rpow_neg ht_pos.le,
        show -(-(d : ℝ) / 2) = (d : ℝ) / 2 by ring, mul_comm]
    rwa [hval] at h1
  have hev_ratio : ∀ᶠ N : ℕ in atTop,
      gaussD M.volMeasure M.basePoint M.vol d (X N).1 t /
        gaussB M.volMeasure M.basePoint M.vol d N t < target :=
    hratio_lim.eventually (Iio_mem_nhds (by linarith))
  -- (b) Gaussian tail error `2 * Mf * (N / gaussB(t)) * exp(-π t R^2 δ^2) → 0` as `N → ∞`!
  have htail_lim : Tendsto (fun N : ℕ =>
      (2 * Mf * (N : ℝ) / gaussB M.volMeasure M.basePoint M.vol d N t) *
        Real.exp (-Real.pi * t * (microScale M.vol d N * δ) ^ 2)) atTop (nhds 0) := by
    -- `exp(-c R^2) ≤ (d! / c^d) * R^(-2d) = C / N^2`, so `N * exp(-c R^2) ≤ C / N → 0`!
    let c : ℝ := Real.pi * t * δ ^ 2
    have hc_pos : 0 < c := by dsimp [c]; positivity
    have hN_exp_zero : Tendsto (fun N : ℕ => (N : ℝ) * Real.exp (-Real.pi * t * (microScale M.vol d N * δ) ^ 2))
        atTop (nhds 0) := by
      let Cexp : ℝ := ((Nat.factorial d : ℝ) / c ^ d) * M.vol ^ 2
      refine squeeze_zero' (Eventually.of_forall fun N => mul_nonneg (Nat.cast_nonneg _) (Real.exp_nonneg _)) ?_
        (by simpa using ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop).const_mul Cexp)
      filter_upwards [eventually_ge_atTop 1] with N hN1
      have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
      have hR_pos : 0 < microScale M.vol d N := microScale_pos M.vol_pos (by omega)
      have hRd : (microScale M.vol d N) ^ d = (N : ℝ) / M.vol := by
        have h := microScale_rpow_d M.vol_pos hd_pos (by omega : 0 < N)
        simpa [Real.rpow_natCast] using h
      have hR2d : ((microScale M.vol d N) ^ 2) ^ d = ((N : ℝ) / M.vol) ^ 2 := by
        rw [← pow_mul, mul_comm 2 d, pow_mul, hRd]
      have hpow := Real.pow_div_factorial_le_exp (c * (microScale M.vol d N) ^ 2) (by positivity) d
      have hexp_le : Real.exp (-Real.pi * t * (microScale M.vol d N * δ) ^ 2) ≤
          ((Nat.factorial d : ℝ) / c ^ d) * (M.vol / (N : ℝ)) ^ 2 := by
        have hrew : -Real.pi * t * (microScale M.vol d N * δ) ^ 2 = -(c * (microScale M.vol d N) ^ 2) := by
          dsimp [c]; ring
        rw [hrew, Real.exp_neg]
        have h1 := inv_anti₀ (div_pos (pow_pos (mul_pos hc_pos (sq_pos_of_pos hR_pos)) d) (by positivity)) hpow
        have hrhs : ((c * (microScale M.vol d N) ^ 2) ^ d / (Nat.factorial d : ℝ))⁻¹ =
            ((Nat.factorial d : ℝ) / c ^ d) * (M.vol / (N : ℝ)) ^ 2 := by
          rw [inv_div, mul_pow, hR2d, div_pow]
          field_simp [pow_ne_zero d hc_pos.ne', hN_pos.ne', M.vol_pos.ne']
        linarith
      calc (N : ℝ) * Real.exp (-Real.pi * t * (microScale M.vol d N * δ) ^ 2)
          ≤ (N : ℝ) * (((Nat.factorial d : ℝ) / c ^ d) * (M.vol / (N : ℝ)) ^ 2) :=
            mul_le_mul_of_nonneg_left hexp_le hN_pos.le
        _ = Cexp * (N : ℝ)⁻¹ := by dsimp [Cexp]; rw [div_pow]; field_simp [hN_pos.ne']
    have h1 := ((hN_exp_zero.const_mul (2 * Mf)).div hB_lim (Real.rpow_pos_of_pos ht_pos _).ne')
    simp only [mul_zero, zero_div] at h1
    exact h1.congr fun N => by dsimp only [Pi.div_apply]; ring
  have hev_tail : ∀ᶠ N : ℕ in atTop,
      (2 * Mf * (N : ℝ) / gaussB M.volMeasure M.basePoint M.vol d N t) *
        Real.exp (-Real.pi * t * (microScale M.vol d N * δ) ^ 2) < ε / 4 :=
    htail_lim.eventually (Iio_mem_nhds (by linarith))
  have hev_Bpos : ∀ᶠ N : ℕ in atTop, 0 < gaussB M.volMeasure M.basePoint M.vol d N t :=
    hB_lim.eventually (Ioi_mem_nhds (Real.rpow_pos_of_pos ht_pos _))
  rcases Filter.eventually_atTop.mp (((hev_ratio.and hev_tail).and hev_Bpos).and (eventually_ge_atTop 2)) with ⟨N₀, hN₀⟩
  refine ⟨N₀, fun N hN => ?_⟩
  rcases hN₀ N hN with ⟨⟨⟨hratio, htail⟩, hB_pos⟩, hN2⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  let R : ℝ := microScale M.vol d N
  let B : ℝ := gaussB M.volMeasure M.basePoint M.vol d N t
  let fSmooth : Euc m → ℝ := fun x =>
    (1 / B) * (((N : ℝ) / M.vol) * ∫ y, Real.exp (-Real.pi * t * (R * ‖x - y‖) ^ 2) * f y ∂M.volMeasure)
  -- Uniform smoothing bound `|fSmooth x - f x| ≤ ε / 2` for every `x ∈ M.carrier`!
  have hsmooth_unif : ∀ x ∈ M.carrier, |fSmooth x - f x| ≤ ε / 2 := by
    intro x hx
    have hrow : ((N : ℝ) / M.vol) * (∫ y, Real.exp (-Real.pi * t * (R * ‖x - y‖) ^ 2) ∂M.volMeasure) = B := by
      dsimp [B, gaussB]
      congr 1
      rw [← rowIntegral_eq_basePoint M hx (R ^ 2 * t)]
      unfold rowIntegral; congr 1; ext y; congr 1; ring
    have hint_k : Integrable (fun y => Real.exp (-Real.pi * t * (R * ‖x - y‖) ^ 2)) M.volMeasure := by
      have h1 := integrable_exp_volMeasure M x (show 0 ≤ R ^ 2 * t by positivity)
      exact h1.congr (Eventually.of_forall fun y => by dsimp only; congr 1; ring)
    have hint_kf : Integrable (fun y => Real.exp (-Real.pi * t * (R * ‖x - y‖) ^ 2) * f y) M.volMeasure := by
      refine (integrable_const Mf).mono' (by fun_prop : Continuous _).aestronglyMeasurable ?_
      filter_upwards [ae_iff.mpr M.vol_compl_zero] with y hy
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hexp1 : Real.exp (-Real.pi * t * (R * ‖x - y‖) ^ 2) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by rw [neg_mul, neg_mul]; linarith [show 0 ≤ Real.pi * t * (R * ‖x - y‖) ^ 2 by positivity])
      exact (mul_le_mul hexp1 (hf_le_M y hy) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    have hdiff_eq : fSmooth x - f x =
        (1 / B) * (((N : ℝ) / M.vol) * ∫ y, Real.exp (-Real.pi * t * (R * ‖x - y‖) ^ 2) * (f y - f x) ∂M.volMeasure) := by
      have hsub : (∫ y, Real.exp (-Real.pi * t * (R * ‖x - y‖) ^ 2) * (f y - f x) ∂M.volMeasure) =
          (∫ y, Real.exp (-Real.pi * t * (R * ‖x - y‖) ^ 2) * f y ∂M.volMeasure) -
          (∫ y, Real.exp (-Real.pi * t * (R * ‖x - y‖) ^ 2) ∂M.volMeasure) * f x := by
        rw [← integral_mul_const, ← integral_sub hint_kf (hint_k.mul_const _)]
        congr 1; ext y; ring
      rw [hsub, mul_sub, mul_sub, ← mul_assoc ((N : ℝ) / M.vol), hrow,
        ← mul_assoc (1 / B) B (f x), one_div_mul_cancel hB_pos.ne', one_mul]
    rw [hdiff_eq, abs_mul, abs_mul, abs_of_pos (one_div_pos.mpr hB_pos),
      abs_of_pos (div_pos hN_pos M.vol_pos)]
    have hint_abs : |∫ y, Real.exp (-Real.pi * t * (R * ‖x - y‖) ^ 2) * (f y - f x) ∂M.volMeasure| ≤
        (ε / 4) * (∫ y, Real.exp (-Real.pi * t * (R * ‖x - y‖) ^ 2) ∂M.volMeasure) +
        (2 * Mf * Real.exp (-Real.pi * t * (R * δ) ^ 2)) * M.vol := by
      have h1 : |∫ y, Real.exp (-Real.pi * t * (R * ‖x - y‖) ^ 2) * (f y - f x) ∂M.volMeasure| ≤
          ∫ y, Real.exp (-Real.pi * t * (R * ‖x - y‖) ^ 2) * |f y - f x| ∂M.volMeasure := by
        calc _ ≤ ∫ y, ‖Real.exp (-Real.pi * t * (R * ‖x - y‖) ^ 2) * (f y - f x)‖ ∂M.volMeasure :=
              norm_integral_le_integral_norm _
          _ = _ := by congr 1; ext y; rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      have h2 : (∫ y, Real.exp (-Real.pi * t * (R * ‖x - y‖) ^ 2) * |f y - f x| ∂M.volMeasure) ≤
          ∫ y, ((ε / 4) * Real.exp (-Real.pi * t * (R * ‖x - y‖) ^ 2) +
            2 * Mf * Real.exp (-Real.pi * t * (R * δ) ^ 2)) ∂M.volMeasure := by
        refine integral_mono_ae ?_ ((hint_k.const_mul _).add (integrable_const _)) ?_
        · refine (integrable_const (2 * Mf)).mono' (by fun_prop : Continuous _).aestronglyMeasurable ?_
          filter_upwards [ae_iff.mpr M.vol_compl_zero] with y hy
          rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (abs_nonneg _))]
          have hexp1 : Real.exp (-Real.pi * t * (R * ‖x - y‖) ^ 2) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by rw [neg_mul, neg_mul]; linarith [show 0 ≤ Real.pi * t * (R * ‖x - y‖) ^ 2 by positivity])
          have hfx : |f y - f x| ≤ 2 * Mf := by
            have := abs_sub (f y) (f x); linarith [hf_le_M y hy, hf_le_M x hx]
          exact (mul_le_mul hexp1 hfx (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
        · filter_upwards [ae_iff.mpr M.vol_compl_zero] with y hy
          by_cases hlt : ‖x - y‖ < δ
          · have hfy := hδ x hx y hy (by rwa [dist_eq_norm])
            rw [Real.dist_eq, abs_sub_comm] at hfy
            have hnn : 0 ≤ 2 * Mf * Real.exp (-Real.pi * t * (R * δ) ^ 2) := by positivity
            have hle := mul_le_mul_of_nonneg_left hfy.le (Real.exp_nonneg (-Real.pi * t * (R * ‖x - y‖) ^ 2))
            linarith
          · push Not at hlt
            have hfx : |f y - f x| ≤ 2 * Mf := by
              have := abs_sub (f y) (f x); linarith [hf_le_M y hy, hf_le_M x hx]
            have hexp_le : Real.exp (-Real.pi * t * (R * ‖x - y‖) ^ 2) ≤ Real.exp (-Real.pi * t * (R * δ) ^ 2) := by
              apply Real.exp_le_exp.mpr
              have hR_pos : 0 < R := microScale_pos M.vol_pos (by omega)
              have hsq : (R * δ) ^ 2 ≤ (R * ‖x - y‖) ^ 2 :=
                pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hlt hR_pos.le) 2
              have hpit : 0 ≤ Real.pi * t := by positivity
              nlinarith
            have hnn : 0 ≤ (ε / 4) * Real.exp (-Real.pi * t * (R * ‖x - y‖) ^ 2) := by positivity
            have hle : Real.exp (-Real.pi * t * (R * ‖x - y‖) ^ 2) * |f y - f x| ≤
                2 * Mf * Real.exp (-Real.pi * t * (R * δ) ^ 2) := by
              calc _ ≤ Real.exp (-Real.pi * t * (R * δ) ^ 2) * (2 * Mf) :=
                    mul_le_mul hexp_le hfx (abs_nonneg _) (Real.exp_nonneg _)
                _ = 2 * Mf * Real.exp (-Real.pi * t * (R * δ) ^ 2) := mul_comm _ _
            linarith
      rw [integral_add (hint_k.const_mul _) (integrable_const _), integral_const_mul,
        integral_const_volMeasure] at h2
      linarith
    have hmul := mul_le_mul_of_nonneg_left hint_abs (mul_nonneg (one_div_nonneg.mpr hB_pos.le) (div_nonneg hN_pos.le M.vol_pos.le))
    have hrhs_rew : 1 / B * ((N : ℝ) / M.vol) *
        ((ε / 4) * (∫ y, Real.exp (-Real.pi * t * (R * ‖x - y‖) ^ 2) ∂M.volMeasure) +
          2 * Mf * Real.exp (-Real.pi * t * (R * δ) ^ 2) * M.vol) =
        ε / 4 + (2 * Mf * (N : ℝ) / B) * Real.exp (-Real.pi * t * (R * δ) ^ 2) := by
      have h1 : 1 / B * ((N : ℝ) / M.vol) * ((ε / 4) * ∫ y, Real.exp (-Real.pi * t * (R * ‖x - y‖) ^ 2) ∂M.volMeasure) =
          ε / 4 := by
        rw [show 1 / B * ((N : ℝ) / M.vol) * ((ε / 4) * ∫ y, Real.exp (-Real.pi * t * (R * ‖x - y‖) ^ 2) ∂M.volMeasure) =
          (ε / 4) * ((1 / B) * (((N : ℝ) / M.vol) * ∫ y, Real.exp (-Real.pi * t * (R * ‖x - y‖) ^ 2) ∂M.volMeasure)) by ring,
          hrow, one_div_mul_cancel hB_pos.ne', mul_one]
      have h2 : 1 / B * ((N : ℝ) / M.vol) * (2 * Mf * Real.exp (-Real.pi * t * (R * δ) ^ 2) * M.vol) =
          (2 * Mf * (N : ℝ) / B) * Real.exp (-Real.pi * t * (R * δ) ^ 2) := by
        field_simp [hB_pos.ne', M.vol_pos.ne']
      rw [mul_add, h1, h2]
    rw [mul_assoc] at hmul; linarith [hmul, hrhs_rew, htail]
  -- Apply Bochner Cauchy--Schwarz to `fSmooth`!
  have hCS := bochner_cauchy_schwarz_smooth M (X N) hN2 ht_pos f hf
  have hsmooth_diff : |(1 / (N : ℝ)) * (∑ i : Fin N, fSmooth ((X N).1 i)) - ∫ y, f y ∂M.probMeasure| < ε / 4 := by
    have hsq_lt : ((1 / (N : ℝ)) * (∑ i : Fin N, fSmooth ((X N).1 i)) - ∫ y, f y ∂M.probMeasure) ^ 2 < (ε / 4) ^ 2 := by
      calc _ ≤ (gaussD M.volMeasure M.basePoint M.vol d (X N).1 t / B) * (∫ y, (f y) ^ 2 ∂M.probMeasure) := hCS
        _ ≤ target * (∫ y, (f y) ^ 2 ∂M.probMeasure) := mul_le_mul_of_nonneg_right hratio.le hf2_nn
        _ < target * ((∫ y, (f y) ^ 2 ∂M.probMeasure) + 1) := by nlinarith
        _ = (ε / 4) ^ 2 := by dsimp [target]; field_simp [(by positivity : (∫ y, (f y) ^ 2 ∂M.probMeasure) + 1 ≠ 0)]
    nlinarith [sq_abs ((1 / (N : ℝ)) * (∑ i : Fin N, fSmooth ((X N).1 i)) - ∫ y, f y ∂M.probMeasure),
      abs_nonneg ((1 / (N : ℝ)) * (∑ i : Fin N, fSmooth ((X N).1 i)) - ∫ y, f y ∂M.probMeasure)]
  -- Triangle inequality!
  have havg_diff : |(1 / (N : ℝ)) * (∑ i : Fin N, f ((X N).1 i)) -
      (1 / (N : ℝ)) * (∑ i : Fin N, fSmooth ((X N).1 i))| ≤ ε / 2 := by
    rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (one_div_pos.mpr hN_pos)]
    calc (1 / (N : ℝ)) * |∑ i : Fin N, (f ((X N).1 i) - fSmooth ((X N).1 i))|
        ≤ (1 / (N : ℝ)) * ∑ i : Fin N, |f ((X N).1 i) - fSmooth ((X N).1 i)| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ ≤ (1 / (N : ℝ)) * ∑ _i : Fin N, (ε / 2) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => by
            rw [abs_sub_comm]; exact hsmooth_unif ((X N).1 i) ((X N).2.1 i)) (by positivity)
      _ = ε / 2 := by simp [Finset.sum_const, Fintype.card_fin]; field_simp [hN_pos.ne']
  rw [Real.dist_eq]
  have htri := abs_add_le
    ((1 / (N : ℝ)) * (∑ i : Fin N, f ((X N).1 i)) - (1 / (N : ℝ)) * (∑ i : Fin N, fSmooth ((X N).1 i)))
    ((1 / (N : ℝ)) * (∑ i : Fin N, fSmooth ((X N).1 i)) - ∫ y, f y ∂M.probMeasure)
  rw [sub_add_sub_cancel] at htri
  linarith

/-- Target 07 (Theorem 1.1(1), Lemma 6.1, Lemma 6.3 algebraic rigidity & `d = 2` uniqueness,
and Lemma 6.4). -/
theorem t07_macroscopic_equidistribution_and_even_lattice_rigidity :
    (∀ (d m : ℕ) (Λ : UnitLattice d) (M : HomogeneousManifold d m)
      (X : ∀ N : ℕ, Config M.carrier N),
      IsMagicLattice d Λ → GaussianUniversalOptimality Λ → NearOptimalAny M.carrier d X →
      ∀ f : Euc m → ℝ, Continuous f →
        Tendsto
          (fun N : ℕ => (1 / (N : ℝ)) * ∑ i : Fin N, f ((X N).1 i))
          atTop
          (nhds (∫ x, f x ∂M.probMeasure))) ∧
    (∀ (a b c : ℤ), Even a → Even c → 0 < a → a ≤ c → 2 * |b| ≤ a → a * c - b ^ 2 = 3 →
      a = 2 ∧ (b = 1 ∨ b = -1) ∧ c = 2) ∧
    (∀ (L : UnitLattice 2),
      (∀ n : Fin 2 → ℤ, ∃ k : ℤ, ‖evenScale 2 • L.point n‖ ^ 2 = 2 * (k : ℝ)) →
      L.IsIsometric triangularLattice) ∧
    (∀ (d : ℕ) (B : Matrix (Fin d) (Fin d) ℝ),
      MagicDim d → B.det ≠ 0 →
      (∀ j : Fin d, ∃ k : ℤ,
        ‖evenScale d • (EuclideanSpace.equiv (Fin d) ℝ).symm (fun i => B i j)‖ ^ 2 =
          2 * (k : ℝ)) →
      (∀ j₁ j₂ : Fin d, ∃ k : ℤ,
        @inner ℝ _ _
          (evenScale d • (EuclideanSpace.equiv (Fin d) ℝ).symm (fun i => B i j₁))
          (evenScale d • (EuclideanSpace.equiv (Fin d) ℝ).symm (fun i => B i j₂)) =
          (k : ℝ)) →
      (1 : ℝ) ≤ |B.det|) ∧
    (∀ (d : ℕ) (Λ : UnitLattice d) (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω)
      [IsProbabilityMeasure μ] (L : Ω → UnitLattice d) (t : ℝ),
      (d = 8 ∨ d = 24) → IsMagicLattice d Λ → GaussianPeriodicUniqueness Λ → 0 < t →
      Integrable (fun ω => (L ω).thetaSeries t) μ →
      (∫ ω, (L ω).thetaSeries t ∂μ) ≤ Λ.thetaSeries t →
      ∀ᵐ ω ∂μ, (L ω).IsIsometric Λ) :=
  ⟨t07_part1_equidistribution, t07_part2_binary_quad_reduction, t07_part3_dim2_uniqueness,
    t07_part4_even_integral_covolume, t07_part5_identify_lattice⟩

end SphericalCrystallization
