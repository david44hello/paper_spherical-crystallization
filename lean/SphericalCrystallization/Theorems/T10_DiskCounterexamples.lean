-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SphericalCrystallization.Core.Basic
public import SphericalCrystallization.Theorems.T10_DiskMeasure
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

@[expose] public section

namespace SphericalCrystallization

open scoped BigOperators Topology ENNReal Matrix Classical
open MeasureTheory Filter

/-! ### Part 1: Logarithmic minimizers on `D` lie on `∂D` (complex maximum modulus principle) -/

/-- The logarithmic energy on `closedUnitDisk` is bounded below (since `‖x - y‖ ≤ 2`). -/
lemma logEnergy_bddBelow_closedUnitDisk (N : ℕ) :
    BddBelow { E : ℝ | ∃ X : Config closedUnitDisk N, E = logEnergy X.1 } := by
  refine ⟨-((N : ℝ) ^ 2 * Real.log 2), ?_⟩
  rintro E ⟨X, rfl⟩
  unfold logEnergy
  have hterm : ∀ i j : Fin N,
      (if i = j then (0 : ℝ) else Real.log ‖X.1 i - X.1 j‖) ≤ Real.log 2 := by
    intro i j
    split_ifs with hij
    · exact Real.log_nonneg (by norm_num)
    · have hpos : 0 < ‖X.1 i - X.1 j‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (fun h => hij (X.2.2 h)))
      have hle : ‖X.1 i - X.1 j‖ ≤ 2 := by
        have hi : ‖X.1 i‖ ≤ 1 := by simpa [closedUnitDisk, Metric.mem_closedBall, dist_zero_right] using X.2.1 i
        have hj : ‖X.1 j‖ ≤ 1 := by simpa [closedUnitDisk, Metric.mem_closedBall, dist_zero_right] using X.2.1 j
        calc ‖X.1 i - X.1 j‖ ≤ ‖X.1 i‖ + ‖X.1 j‖ := norm_sub_le _ _
          _ ≤ 1 + 1 := add_le_add hi hj
          _ = 2 := by norm_num
      exact Real.log_le_log hpos hle
  have hsum : ∑ i : Fin N, ∑ j : Fin N, (if i = j then (0 : ℝ) else Real.log ‖X.1 i - X.1 j‖) ≤
      (N : ℝ) ^ 2 * Real.log 2 := by
    calc ∑ i : Fin N, ∑ j : Fin N, (if i = j then (0 : ℝ) else Real.log ‖X.1 i - X.1 j‖)
        ≤ ∑ _i : Fin N, ∑ _j : Fin N, Real.log 2 :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j
      _ = (N : ℝ) ^ 2 * Real.log 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  linarith

/-- Every point of a logarithmic energy minimizer on `closedUnitDisk` (`N ≥ 2`) lies on the unit
circle `‖X.1 i‖ = 1`. -/
lemma log_minimizer_on_unit_circle {N : ℕ} (hN : 2 ≤ N)
    (X : Config closedUnitDisk N) (hopt : logEnergy X.1 = optLogEnergy closedUnitDisk N)
    (i : Fin N) : ‖X.1 i‖ = 1 := by
  have hi_le : ‖X.1 i‖ ≤ 1 := by
    simpa [closedUnitDisk, Metric.mem_closedBall, dist_zero_right] using X.2.1 i
  by_contra hne
  have hi_lt : ‖X.1 i‖ < 1 := lt_of_le_of_ne hi_le hne
  let z : Fin N → ℂ := fun k => complexToEuc2.symm (X.1 k)
  have hz_norm : ∀ k, ‖z k‖ = ‖X.1 k‖ := fun k => complexToEuc2.symm.norm_map (X.1 k)
  have hz_dist : ∀ k l, ‖z k - z l‖ = ‖X.1 k - X.1 l‖ := fun k l => by
    rw [← map_sub, complexToEuc2.symm.norm_map]
  have hzi_ball : z i ∈ Metric.ball (0 : ℂ) 1 := by
    simpa [Metric.mem_ball, dist_zero_right, hz_norm] using hi_lt
  let S : Finset (Fin N) := Finset.univ.erase i
  let P : Polynomial ℂ := ∏ j ∈ S, (Polynomial.X - Polynomial.C (z j))
  have hP_monic : P.Monic :=
    Polynomial.monic_prod_of_monic S _ fun j _ => Polynomial.monic_X_sub_C (z j)
  have hP_deg : P.natDegree = N - 1 := by
    rw [Polynomial.natDegree_prod_of_monic S _ fun j _ => Polynomial.monic_X_sub_C (z j)]
    simp [S]
  have hP_eval : ∀ w : ℂ, P.eval w = ∏ j ∈ S, (w - z j) := by
    intro w
    simp [P, Polynomial.eval_prod]
  -- `P.eval` is nonconstant on `closedBall 0 1` since `deg P = N - 1 ≥ 1`
  have hnot_const : ¬ ∀ w ∈ Metric.closedBall (0 : ℂ) 1, P.eval w = P.eval (z i) := by
    intro hconst
    let Q : Polynomial ℂ := P - Polynomial.C (P.eval (z i))
    have hQ_deg : Q.natDegree = N - 1 := by
      have hlt : (Polynomial.C (P.eval (z i))).natDegree < P.natDegree := by
        rw [Polynomial.natDegree_C, hP_deg]; omega
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, hP_deg]
    have hQ_ne : Q ≠ 0 := by
      intro h0
      rw [h0, Polynomial.natDegree_zero] at hQ_deg
      omega
    -- Infinitely many points in `closedBall 0 1` are roots of `Q`
    let f : ℕ → ℂ := fun n => (((1 : ℝ) / ((n : ℝ) + 1) : ℝ) : ℂ)
    have hf_mem : ∀ n : ℕ, f n ∈ Metric.closedBall (0 : ℂ) 1 := by
      intro n
      simp only [Metric.mem_closedBall, dist_zero_right, f, Complex.norm_real,
        Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1))]
      exact div_le_one_of_le₀ (by linarith) (by positivity)
    have hf_inj : Function.Injective f := by
      intro m n hmn
      have hreal : (1 : ℝ) / ((m : ℝ) + 1) = 1 / ((n : ℝ) + 1) := Complex.ofReal_injective hmn
      have hm : (m : ℝ) + 1 ≠ 0 := by positivity
      have hn : (n : ℝ) + 1 ≠ 0 := by positivity
      have heq : (m : ℝ) + 1 = (n : ℝ) + 1 := by
        have := congrArg Inv.inv hreal
        simpa [one_div] using this
      exact Nat.cast_injective (add_right_cancel heq)
    have hf_root : ∀ n : ℕ, f n ∈ Q.roots.toFinset := by
      intro n
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hQ_ne, Polynomial.IsRoot.def,
        Polynomial.eval_sub, Polynomial.eval_C, hconst (f n) (hf_mem n), sub_self]
    have hinf : Set.Infinite (Q.roots.toFinset : Set ℂ) :=
      Set.infinite_of_injective_forall_mem hf_inj fun n => Finset.mem_coe.mpr (hf_root n)
    exact hinf Q.roots.toFinset.finite_toSet
  -- By Complex Maximum Modulus Principle, `‖P.eval‖` cannot attain its maximum on `closedBall 0 1` at `z i`
  have hnot_max : ¬ IsMaxOn (norm ∘ P.eval) (Metric.closedBall (0 : ℂ) 1) (z i) := by
    intro hmax
    have hcl : closure (Metric.ball (0 : ℂ) 1) = Metric.closedBall (0 : ℂ) 1 :=
      closure_ball (0 : ℂ) one_ne_zero
    have heqOn := Complex.eqOn_closure_of_isPreconnected_of_isMaxOn_norm
      (convex_ball (0 : ℂ) 1).isPreconnected Metric.isOpen_ball
      P.differentiable.diffContOnCl hzi_ball (fun w hw => hmax (Metric.ball_subset_closedBall hw))
    rw [hcl] at heqOn
    exact hnot_const fun w hw => heqOn hw
  have hexists_gt : ∃ w ∈ Metric.closedBall (0 : ℂ) 1, ‖P.eval (z i)‖ < ‖P.eval w‖ := by
    by_contra hall
    push Not at hall
    exact hnot_max (fun w hw => hall w hw)
  obtain ⟨w, hw_mem, hw_gt⟩ := hexists_gt
  have hPzi_pos : 0 < ‖P.eval (z i)‖ := by
    rw [hP_eval, norm_prod]
    refine Finset.prod_pos fun j hj => ?_
    rw [hz_dist]
    have hne_ij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
    exact norm_pos_iff.mpr (sub_ne_zero.mpr fun h => hne_ij (X.2.2 h))
  have hPw_pos : 0 < ‖P.eval w‖ := lt_trans hPzi_pos hw_gt
  have hw_ne : ∀ j ∈ S, w ≠ z j := by
    intro j hj heq
    have h0 : P.eval w = 0 := by
      rw [hP_eval]
      exact Finset.prod_eq_zero hj (sub_eq_zero.mpr heq)
    rw [h0, norm_zero] at hPw_pos
    exact lt_irrefl 0 hPw_pos
  -- Build competing configuration `X'` with `X'.1 i = complexToEuc2 w`
  let x' : Euc 2 := complexToEuc2 w
  have hx'_mem : x' ∈ closedUnitDisk := by
    simpa [closedUnitDisk, Metric.mem_closedBall, dist_zero_right, x', complexToEuc2.norm_map] using hw_mem
  have hx'_dist : ∀ j : Fin N, ‖x' - X.1 j‖ = ‖w - z j‖ := by
    intro j
    have h1 : X.1 j = complexToEuc2 (z j) := by simp [z]
    rw [h1, ← map_sub, complexToEuc2.norm_map]
  let X' : Config closedUnitDisk N :=
    ⟨Function.update X.1 i x',
      ⟨fun k => by
        by_cases hk : k = i
        · subst hk; simpa using hx'_mem
        · simpa [hk] using X.2.1 k,
       fun k l hkl => by
        by_cases hk : k = i <;> by_cases hl : l = i
        · rw [hk, hl]
        · subst hk
          simp only [Function.update_self, Function.update_of_ne hl] at hkl
          have hlS : l ∈ S := Finset.mem_erase.mpr ⟨hl, Finset.mem_univ l⟩
          have hwz : w = z l := by
            have := congrArg complexToEuc2.symm hkl
            simpa [x', z] using this
          exact False.elim (hw_ne l hlS hwz)
        · subst hl
          simp only [Function.update_self, Function.update_of_ne hk] at hkl
          have hkS : k ∈ S := Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩
          have hwz : w = z k := by
            have := congrArg complexToEuc2.symm hkl.symm
            simpa [x', z] using this
          exact False.elim (hw_ne k hkS hwz)
        · simp only [Function.update_of_ne hk, Function.update_of_ne hl] at hkl
          exact X.2.2 hkl⟩⟩
  -- Compare `logEnergy X'.1` vs `logEnergy X.1`
  have hlog_lt : Real.log ‖P.eval (z i)‖ < Real.log ‖P.eval w‖ :=
    Real.log_lt_log hPzi_pos hw_gt
  have hsum_zi : Real.log ‖P.eval (z i)‖ = ∑ j ∈ S, Real.log ‖X.1 i - X.1 j‖ := by
    rw [hP_eval, norm_prod, Real.log_prod]
    · refine Finset.sum_congr rfl fun j _ => by rw [hz_dist]
    · intro j hj
      rw [hz_dist]
      exact (norm_pos_iff.mpr (sub_ne_zero.mpr fun h => (Finset.mem_erase.mp hj).1.symm (X.2.2 h))).ne'
  have hsum_w : Real.log ‖P.eval w‖ = ∑ j ∈ S, Real.log ‖x' - X.1 j‖ := by
    rw [hP_eval, norm_prod, Real.log_prod]
    · refine Finset.sum_congr rfl fun j _ => by rw [hx'_dist]
    · intro j hj
      exact (norm_pos_iff.mpr (sub_ne_zero.mpr (hw_ne j hj))).ne'
  -- Express difference of double sums
  have hdiff_sum :
      (∑ k : Fin N, ∑ l : Fin N, if k = l then (0 : ℝ) else Real.log ‖X'.1 k - X'.1 l‖) -
      (∑ k : Fin N, ∑ l : Fin N, if k = l then (0 : ℝ) else Real.log ‖X.1 k - X.1 l‖) =
      2 * ((∑ j ∈ S, Real.log ‖x' - X.1 j‖) - (∑ j ∈ S, Real.log ‖X.1 i - X.1 j‖)) := by
    have hsplit : ∀ f : Fin N → Fin N → ℝ, (∀ k, f k k = 0) → (∀ k l, f k l = f l k) →
        ∑ k : Fin N, ∑ l : Fin N, f k l =
          2 * (∑ j ∈ S, f i j) + ∑ k ∈ S, ∑ l ∈ S, f k l := by
      intro f hdiag hsymm
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have hinner : ∀ k ∈ S, ∑ l : Fin N, f k l = f k i + ∑ l ∈ S, f k l := fun k _ =>
        (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
      rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib]
      have hrow_i : ∑ l : Fin N, f i l = ∑ j ∈ S, f i j := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hdiag i, zero_add]
      have hcol_i : ∑ k ∈ S, f k i = ∑ j ∈ S, f i j :=
        Finset.sum_congr rfl fun k _ => hsymm k i
      rw [hrow_i, hcol_i]; ring
    have h1 := hsplit (fun k l => if k = l then (0 : ℝ) else Real.log ‖X'.1 k - X'.1 l‖)
      (fun k => by simp) (fun k l => by
        by_cases h : k = l
        · subst h; simp
        · simp [h, Ne.symm h, norm_sub_rev])
    have h2 := hsplit (fun k l => if k = l then (0 : ℝ) else Real.log ‖X.1 k - X.1 l‖)
      (fun k => by simp) (fun k l => by
        by_cases h : k = l
        · subst h; simp
        · simp [h, Ne.symm h, norm_sub_rev])
    have hSS : ∑ k ∈ S, ∑ l ∈ S, (if k = l then (0 : ℝ) else Real.log ‖X'.1 k - X'.1 l‖) =
        ∑ k ∈ S, ∑ l ∈ S, (if k = l then (0 : ℝ) else Real.log ‖X.1 k - X.1 l‖) := by
      refine Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun l hl => ?_
      have hki : k ≠ i := (Finset.mem_erase.mp hk).1
      have hli : l ≠ i := (Finset.mem_erase.mp hl).1
      simp [X', Function.update_of_ne hki, Function.update_of_ne hli]
    have hrow1 : ∑ j ∈ S, (if i = j then (0 : ℝ) else Real.log ‖X'.1 i - X'.1 j‖) =
        ∑ j ∈ S, Real.log ‖x' - X.1 j‖ := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hji : j ≠ i := (Finset.mem_erase.mp hj).1
      simp [X', Ne.symm hji, Function.update_of_ne hji]
    have hrow2 : ∑ j ∈ S, (if i = j then (0 : ℝ) else Real.log ‖X.1 i - X.1 j‖) =
        ∑ j ∈ S, Real.log ‖X.1 i - X.1 j‖ := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hji : j ≠ i := (Finset.mem_erase.mp hj).1
      simp [Ne.symm hji]
    rw [h1, h2, hSS, hrow1, hrow2]; ring
  have hlt_energy : logEnergy X'.1 < logEnergy X.1 := by
    unfold logEnergy
    linarith [hdiff_sum, hsum_zi, hsum_w, hlog_lt]
  have hle_opt : optLogEnergy closedUnitDisk N ≤ logEnergy X'.1 :=
    csInf_le (logEnergy_bddBelow_closedUnitDisk N) ⟨X', rfl⟩
  linarith

/-! ### Part 2: Unified 2D annulus volume-packing lemma & logarithmic Gruber refutation -/

lemma volume_ball_euc2 (x : Euc 2) {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.ball x r) = ENNReal.ofReal (Real.pi * r ^ 2) := by
  rw [EuclideanSpace.volume_ball]
  simp only [Fintype.card_fin, Nat.cast_ofNat]
  have hgam : Real.Gamma ((2 : ℝ) / 2 + 1) = 1 := by
    norm_num [Real.Gamma_two]
  have hpow1 : (ENNReal.ofReal r) ^ 2 = ENNReal.ofReal (r ^ 2) := by
    rw [← ENNReal.ofReal_pow hr]
  rw [hgam, div_one, hpow1, Real.sq_sqrt Real.pi_pos.le, ← ENNReal.ofReal_mul (sq_nonneg r)]
  congr 1; ring

lemma volume_closedBall_euc2 (x : Euc 2) {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.closedBall x r) = ENNReal.ofReal (Real.pi * r ^ 2) := by
  rw [EuclideanSpace.volume_closedBall]
  simp only [Fintype.card_fin, Nat.cast_ofNat]
  have hgam : Real.Gamma ((2 : ℝ) / 2 + 1) = 1 := by
    norm_num [Real.Gamma_two]
  have hpow1 : (ENNReal.ofReal r) ^ 2 = ENNReal.ofReal (r ^ 2) := by
    rw [← ENNReal.ofReal_pow hr]
  rw [hgam, div_one, hpow1, Real.sq_sqrt Real.pi_pos.le, ← ENNReal.ofReal_mul (sq_nonneg r)]
  congr 1; ring

/-- Any Gruber-good point `i` is separated from every other point `j ≠ i` by at least `(1 - ε) σ`
whenever `0 < σ` and `-(1 / 10 : ℝ) ≤ ε`. -/
lemma gruber_good_sep {N : ℕ} {x : Fin N → Euc 2} {σ ε : ℝ} {i : Fin N}
    (hgood : IsGruberGood (fun u v => ‖u - v‖) x σ ε i)
    (hσ : 0 < σ) (hε : -(1 / 10 : ℝ) ≤ ε) {j : Fin N} (hij : j ≠ i) :
    (1 - ε) * σ ≤ ‖x i - x j‖ := by
  rcases hgood with ⟨nbr, _, _, hball, hrad, _⟩
  by_cases hle : ‖x i - x j‖ ≤ (11 / 10 : ℝ) * σ
  · rcases (hball j).mp hle with rfl | ⟨k, rfl⟩
    · exact False.elim (hij rfl)
    · have hk := (abs_le.mp (hrad k)).1
      linarith
  · push Not at hle
    nlinarith

/-- Unified 2D annulus packing bound: if `S` points lie in `{ y : r₁ ≤ ‖y‖ ≤ r₂ }` and are
pairwise separated by `2 r` (`0 < r ≤ r₁ ≤ r₂`), then `(#S : ℝ) * r^2 ≤ (r₂ + r)^2 - (r₁ - r)^2`. -/
lemma card_separated_in_annulus_le {N : ℕ} {x : Fin N → Euc 2} (S : Finset (Fin N))
    {r₁ r₂ r : ℝ} (hr : 0 < r) (hr1 : r ≤ r₁) (h12 : r₁ ≤ r₂)
    (hmem : ∀ i ∈ S, r₁ ≤ ‖x i‖ ∧ ‖x i‖ ≤ r₂)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → 2 * r ≤ ‖x i - x j‖) :
    (S.card : ℝ) * r ^ 2 ≤ (r₂ + r) ^ 2 - (r₁ - r) ^ 2 := by
  have hdisj : Set.PairwiseDisjoint (S : Set (Fin N)) (fun i => Metric.ball (x i) r) := by
    intro i hi j hj hij
    rw [Function.onFun, Set.disjoint_left]
    intro y hyi hyj
    have d1 : ‖y - x i‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hyi
    have d2 : ‖y - x j‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hyj
    have htri : ‖x i - x j‖ ≤ ‖y - x i‖ + ‖y - x j‖ := by
      have : x i - x j = (y - x j) - (y - x i) := by abel
      rw [this, add_comm]
      exact norm_sub_le _ _
    have h2r := hsep i hi j hj hij
    linarith
  have hsub : (⋃ i ∈ S, Metric.ball (x i) r) ⊆
      Metric.closedBall (0 : Euc 2) (r₂ + r) \ Metric.ball (0 : Euc 2) (r₁ - r) := by
    intro y hy
    rcases Set.mem_iUnion₂.mp hy with ⟨i, hi, hyi⟩
    have hdy : ‖y - x i‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hyi
    obtain ⟨hge, hle⟩ := hmem i hi
    refine ⟨?_, ?_⟩
    · simp only [Metric.mem_closedBall, dist_zero_right]
      have : ‖y‖ ≤ ‖x i‖ + ‖y - x i‖ := by
        have h : y = x i + (y - x i) := by abel
        conv_lhs => rw [h]
        exact norm_add_le _ _
      linarith
    · simp only [Metric.mem_ball, dist_zero_right, not_lt]
      have : ‖x i‖ ≤ ‖y‖ + ‖y - x i‖ := by
        have h : x i = y - (y - x i) := by abel
        conv_lhs => rw [h]
        exact norm_sub_le _ _
      linarith
  have hmeas_union : volume (⋃ i ∈ S, Metric.ball (x i) r) =
      ENNReal.ofReal ((S.card : ℝ) * (Real.pi * r ^ 2)) := by
    rw [measure_biUnion_finset hdisj (fun i _ => Metric.isOpen_ball.measurableSet)]
    simp_rw [volume_ball_euc2 _ hr.le]
    rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  have hball_sub : Metric.ball (0 : Euc 2) (r₁ - r) ⊆ Metric.closedBall (0 : Euc 2) (r₂ + r) := by
    intro y hy
    simp only [Metric.mem_ball, Metric.mem_closedBall, dist_zero_right] at hy ⊢
    linarith
  have hmeas_ann :
      volume (Metric.closedBall (0 : Euc 2) (r₂ + r) \ Metric.ball (0 : Euc 2) (r₁ - r)) =
        ENNReal.ofReal (Real.pi * ((r₂ + r) ^ 2 - (r₁ - r) ^ 2)) := by
    rw [measure_sdiff hball_sub Metric.isOpen_ball.measurableSet.nullMeasurableSet
        (by rw [volume_ball_euc2 _ (by linarith)]; exact ENNReal.ofReal_ne_top),
      volume_closedBall_euc2 _ (by linarith), volume_ball_euc2 _ (by linarith),
      ← ENNReal.ofReal_sub _ (by positivity)]
    congr 1; ring
  have hle_enn : ENNReal.ofReal ((S.card : ℝ) * (Real.pi * r ^ 2)) ≤
      ENNReal.ofReal (Real.pi * ((r₂ + r) ^ 2 - (r₁ - r) ^ 2)) := by
    rw [← hmeas_union, ← hmeas_ann]
    exact measure_mono hsub
  have hnonneg_rhs : 0 ≤ Real.pi * ((r₂ + r) ^ 2 - (r₁ - r) ^ 2) := by
    have : (r₁ - r) ^ 2 ≤ (r₂ + r) ^ 2 := by nlinarith
    exact mul_nonneg Real.pi_pos.le (sub_nonneg.mpr this)
  have hle_real : (S.card : ℝ) * (Real.pi * r ^ 2) ≤
      Real.pi * ((r₂ + r) ^ 2 - (r₁ - r) ^ 2) :=
    (ENNReal.ofReal_le_ofReal_iff hnonneg_rhs).mp hle_enn
  nlinarith [Real.pi_pos]

/-- Along any sequence of logarithmic minimizers on `closedUnitDisk` and any `ε N → 0`,
the fraction of Gruber-good points tends to `0`. -/
lemma log_minimizer_gruber_good_tendsto_zero
    (X : ∀ N : ℕ, Config closedUnitDisk N) (ε : ℕ → ℝ)
    (hopt : ∀ N : ℕ, 2 ≤ N → logEnergy (X N).1 = optLogEnergy closedUnitDisk N)
    (hε : Tendsto ε atTop (nhds 0)) :
    Tendsto
      (fun N : ℕ =>
        ((Finset.univ.filter (fun i : Fin N =>
          IsGruberGood (fun x y => ‖x - y‖) (X N).1
            (gruberSpacing Real.pi N) (ε N) i)).card : ℝ) / (N : ℝ))
      atTop (nhds 0) := by
  -- Upper bound `O(1 / √N)` via `card_separated_in_annulus_le` with `r₁ = r₂ = 1`
  have hbound : ∀ᶠ N : ℕ in atTop,
      ((Finset.univ.filter (fun i : Fin N =>
        IsGruberGood (fun x y => ‖x - y‖) (X N).1
          (gruberSpacing Real.pi N) (ε N) i)).card : ℝ) / (N : ℝ) ≤
        16 / ((N : ℝ) * gruberSpacing Real.pi N) := by
    have hε_small : ∀ᶠ N : ℕ in atTop, |ε N| ≤ 1 / 10 := by
      have h := hε.eventually (Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 10))
      filter_upwards [h] with N hN
      simpa [Real.dist_eq] using hN.le
    have hN_large : ∀ᶠ N : ℕ in atTop, 100 ≤ N := Filter.eventually_ge_atTop 100
    filter_upwards [hε_small, hN_large] with N hεN hN
    have hN2 : 2 ≤ N := by omega
    have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
    have hσ_pos : 0 < gruberSpacing Real.pi N := by
      unfold gruberSpacing
      exact Real.sqrt_pos.mpr (by positivity)
    have hσ_le : gruberSpacing Real.pi N ≤ 1 := by
      unfold gruberSpacing
      rw [Real.sqrt_le_one]
      have hpi : Real.pi < 4 := Real.pi_lt_four
      have hsqrt3 : 1 < Real.sqrt 3 := by
        rw [Real.lt_sqrt (by norm_num)]; norm_num
      have hN100 : (100 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      have hden : 0 < Real.sqrt 3 * (N : ℝ) := by positivity
      rw [div_le_one hden]
      nlinarith
    have hε_ge : -(1 / 10 : ℝ) ≤ ε N := (abs_le.mp hεN).1
    have hε_le : ε N ≤ 1 / 10 := (abs_le.mp hεN).2
    let S := Finset.univ.filter (fun i : Fin N =>
      IsGruberGood (fun x y => ‖x - y‖) (X N).1 (gruberSpacing Real.pi N) (ε N) i)
    let r : ℝ := (1 / 4 : ℝ) * gruberSpacing Real.pi N
    have hr_pos : 0 < r := by positivity
    have hr_le : r ≤ 1 := by dsimp [r]; linarith
    have hmem : ∀ i ∈ S, 1 ≤ ‖(X N).1 i‖ ∧ ‖(X N).1 i‖ ≤ 1 := by
      intro i _
      have heq := log_minimizer_on_unit_circle hN2 (X N) (hopt N hN2) i
      exact ⟨heq.ge, heq.le⟩
    have hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → 2 * r ≤ ‖(X N).1 i - (X N).1 j‖ := by
      intro i hi j _ hij
      have hgood : IsGruberGood (fun u v => ‖u - v‖) (X N).1 (gruberSpacing Real.pi N) (ε N) i :=
        (Finset.mem_filter.mp hi).2
      have hs := gruber_good_sep hgood hσ_pos hε_ge hij.symm
      dsimp [r]
      nlinarith
    have hpack := card_separated_in_annulus_le S hr_pos hr_le le_rfl hmem hsep
    have hrhs : (1 + r) ^ 2 - (1 - r) ^ 2 = 4 * r := by ring
    rw [hrhs] at hpack
    have hcard_le : (S.card : ℝ) ≤ 4 / r := by
      rw [le_div_iff₀ hr_pos]
      nlinarith
    have hcard_le' : (S.card : ℝ) ≤ 16 / gruberSpacing Real.pi N := by
      have : 4 / r = 16 / gruberSpacing Real.pi N := by dsimp [r]; ring
      rwa [this] at hcard_le
    rw [div_le_div_iff₀ hNpos (by positivity)]
    have : (S.card : ℝ) * gruberSpacing Real.pi N ≤ 16 := (le_div_iff₀ hσ_pos).mp hcard_le'
    nlinarith
  have hzero_lim : Tendsto (fun N : ℕ => 16 / ((N : ℝ) * gruberSpacing Real.pi N)) atTop (nhds 0) := by
    have hrew : ∀ᶠ N : ℕ in atTop,
        16 / ((N : ℝ) * gruberSpacing Real.pi N) =
          (16 * Real.sqrt (Real.sqrt 3 / (2 * Real.pi))) * (Real.sqrt (N : ℝ))⁻¹ := by
      filter_upwards [Filter.eventually_ge_atTop 1] with N hN
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
      unfold gruberSpacing
      have h1 : (N : ℝ) * Real.sqrt (2 * Real.pi / (Real.sqrt 3 * (N : ℝ))) =
          Real.sqrt (2 * Real.pi / Real.sqrt 3) * Real.sqrt (N : ℝ) := by
        have hN_eq : (N : ℝ) = Real.sqrt ((N : ℝ) ^ 2) := (Real.sqrt_sq hNpos.le).symm
        conv_lhs => rw [hN_eq]
        rw [← Real.sqrt_mul (sq_nonneg _), ← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi / Real.sqrt 3)]
        congr 1
        have hsqrt3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
        field_simp [hNpos.ne', hsqrt3]
        rw [Real.sqrt_sq hNpos.le]
      rw [h1, Real.sqrt_div (by positivity : (0 : ℝ) ≤ Real.sqrt 3),
        Real.sqrt_div (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
      have hsqrt_pi : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      have hsqrt_3 : Real.sqrt (Real.sqrt 3) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      have hsqrt_N : Real.sqrt (N : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hNpos).ne'
      field_simp [hsqrt_pi, hsqrt_3, hsqrt_N]
    have hinv_sqrt : Tendsto (fun N : ℕ => (Real.sqrt (N : ℝ))⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    have hmul := (tendsto_const_nhds (x := 16 * Real.sqrt (Real.sqrt 3 / (2 * Real.pi)))).mul hinv_sqrt
    rw [mul_zero] at hmul
    exact hmul.congr' (hrew.mono fun N h => h.symm)
  exact squeeze_zero' (Eventually.of_forall fun N => by positivity) hbound hzero_lim

/-! ### Part 3: Coulomb energy upper bound via i.i.d. sampling from `rieszDiskMeasure` -/

lemma rieszEnergy_one_bddBelow (N : ℕ) :
    BddBelow { E : ℝ | ∃ X : Config closedUnitDisk N, E = rieszEnergy 1 X.1 } := by
  refine ⟨0, ?_⟩
  rintro E ⟨X, rfl⟩
  unfold rieszEnergy
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
  split_ifs
  · exact le_rfl
  · positivity

/-- Probabilistic upper bound `E_1(D; N) ≤ N (N - 1) (π / 2)` by averaging `rieszEnergy 1` over
`N` i.i.d. draws from `rieszDiskMeasure`. -/
lemma optRieszEnergy_disk_le {N : ℕ} (hN : 2 ≤ N) :
    optRieszEnergy closedUnitDisk 1 N ≤ (N : ℝ) * ((N : ℝ) - 1) * (Real.pi / 2) := by
  let μN : Measure (Fin N → Euc 2) := Measure.pi (fun _ : Fin N => rieszDiskMeasure)
  have : IsProbabilityMeasure μN := inferInstance
  -- Marginals `(x i, x j)` for `i ≠ j` have distribution `rieszDiskMeasure.prod rieszDiskMeasure`
  have hpair_map : ∀ i j : Fin N, i ≠ j →
      Measure.map (fun x : Fin N → Euc 2 => (x i, x j)) μN =
        rieszDiskMeasure.prod rieszDiskMeasure := by
    intro i j hij
    have hind : ProbabilityTheory.iIndepFun (fun k (x : Fin N → Euc 2) => x k) μN :=
      ProbabilityTheory.iIndepFun_pi fun _ => aemeasurable_id
    have hind_ij : ProbabilityTheory.IndepFun (fun x : Fin N → Euc 2 => x i)
        (fun x : Fin N → Euc 2 => x j) μN := hind.indepFun hij
    rw [(ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map
      (measurable_pi_apply i).aemeasurable (measurable_pi_apply j).aemeasurable).mp hind_ij]
    have hmarg : ∀ k : Fin N, Measure.map (fun x : Fin N → Euc 2 => x k) μN = rieszDiskMeasure :=
      fun k => (MeasureTheory.measurePreserving_eval (fun _ : Fin N => rieszDiskMeasure) k).map_eq
    rw [hmarg i, hmarg j]
  -- Almost every `x` under `μN` lies in `closedUnitDisk` and is injective
  have hae_mem : ∀ᵐ x ∂μN, ∀ i : Fin N, x i ∈ closedUnitDisk := by
    rw [ae_all_iff]
    intro i
    have h0 : μN { x : Fin N → Euc 2 | x i ∉ closedUnitDisk } = 0 := by
      have hset : { x : Fin N → Euc 2 | x i ∉ closedUnitDisk } =
          (fun x : Fin N → Euc 2 => x i) ⁻¹' closedUnitDiskᶜ := rfl
      rw [hset, ← Measure.map_apply (measurable_pi_apply i) measurableSet_closedUnitDisk.compl,
        (MeasureTheory.measurePreserving_eval (fun _ : Fin N => rieszDiskMeasure) i).map_eq,
        rieszDiskMeasure_compl]
    rw [ae_iff]
    exact h0
  have hae_inj : ∀ᵐ x ∂μN, Function.Injective x := by
    have hpair_ae : ∀ i j : Fin N, i ≠ j → ∀ᵐ x ∂μN, x i ≠ x j := by
      intro i j hij
      have h0 : μN { x : Fin N → Euc 2 | x i = x j } = 0 := by
        have hset : { x : Fin N → Euc 2 | x i = x j } =
            (fun x : Fin N → Euc 2 => (x i, x j)) ⁻¹' Set.diagonal (Euc 2) := rfl
        rw [hset, ← Measure.map_apply ((measurable_pi_apply i).prodMk (measurable_pi_apply j))
            isClosed_diagonal.measurableSet, hpair_map i j hij,
          Measure.prod_apply isClosed_diagonal.measurableSet]
        have hzero : ∀ y : Euc 2, rieszDiskMeasure (Prod.mk y ⁻¹' Set.diagonal (Euc 2)) = 0 := by
          intro y
          have hs : Prod.mk y ⁻¹' Set.diagonal (Euc 2) = {y} := by ext z; simp [Set.mem_diagonal_iff, eq_comm]
          rw [hs, measure_singleton]
        simp [hzero]
      rw [ae_iff]
      simpa only [not_not] using h0
    have hall : ∀ᵐ x ∂μN, ∀ i : Fin N, ∀ j : Fin N, i ≠ j → x i ≠ x j := by
      rw [ae_all_iff]; intro i; rw [ae_all_iff]; intro j
      by_cases hij : i = j
      · exact Eventually.of_forall fun _ h => False.elim (h hij)
      · exact (hpair_ae i j hij).mono fun x hx _ => hx
    exact hall.mono fun x hx i j heq => by
      by_contra hij
      exact hx i j hij heq
  -- Compute `∫ x, rieszEnergy 1 x ∂μN = N * (N - 1) * (π / 2)`
  obtain ⟨hint_νν, heq_νν⟩ := cross_coulomb_integrable_and_eq rieszDiskMeasure rieszDiskMeasure_compl
  have hterm_int : ∀ i j : Fin N,
      Integrable (fun x : Fin N → Euc 2 => if i = j then (0 : ℝ) else ‖x i - x j‖ ^ (-(1 : ℝ))) μN ∧
      (∫ x : Fin N → Euc 2, (if i = j then (0 : ℝ) else ‖x i - x j‖ ^ (-(1 : ℝ))) ∂μN) =
        if i = j then 0 else Real.pi / 2 := by
    intro i j
    by_cases hij : i = j
    · subst hij
      exact ⟨by simp, by simp⟩
    · simp only [hij, ↓reduceIte, Real.rpow_neg_one]
      have hmeas_pair : AEMeasurable (fun x : Fin N → Euc 2 => (x i, x j)) μN :=
        ((measurable_pi_apply i).prodMk (measurable_pi_apply j)).aemeasurable
      have hint_map : Integrable (fun p : Euc 2 × Euc 2 => ‖p.1 - p.2‖⁻¹)
          (Measure.map (fun x : Fin N → Euc 2 => (x i, x j)) μN) := by
        rw [hpair_map i j hij]
        exact hint_νν
      have hint_ij : Integrable (fun x : Fin N → Euc 2 => ‖x i - x j‖⁻¹) μN :=
        (integrable_map_measure hint_map.aestronglyMeasurable hmeas_pair).mp hint_map
      refine ⟨hint_ij, ?_⟩
      have heq : (∫ x : Fin N → Euc 2, ‖x i - x j‖⁻¹ ∂μN) =
          ∫ p : Euc 2 × Euc 2, ‖p.1 - p.2‖⁻¹ ∂(rieszDiskMeasure.prod rieszDiskMeasure) := by
        rw [← hpair_map i j hij, integral_map hmeas_pair hint_map.aestronglyMeasurable]
      have hint_νν' : Integrable (fun p : Euc 2 × Euc 2 => ‖p.1 - p.2‖⁻¹)
          (rieszDiskMeasure.prod rieszDiskMeasure) := hint_νν
      rw [heq, integral_prod _ hint_νν', heq_νν]
  have hE_int : Integrable (fun x : Fin N → Euc 2 => rieszEnergy 1 x) μN := by
    unfold rieszEnergy
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hterm_int i j).1
  have hE_eq : (∫ x : Fin N → Euc 2, rieszEnergy 1 x ∂μN) =
      (N : ℝ) * ((N : ℝ) - 1) * (Real.pi / 2) := by
    unfold rieszEnergy
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hterm_int i j).1]
    have hinner : ∀ i : Fin N,
        (∫ x : Fin N → Euc 2, ∑ j : Fin N, (if i = j then (0 : ℝ) else ‖x i - x j‖ ^ (-(1 : ℝ))) ∂μN) =
        ((N : ℝ) - 1) * (Real.pi / 2) := by
      intro i
      rw [integral_finsetSum _ fun j _ => (hterm_int i j).1]
      simp_rw [(hterm_int i _).2]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      simp only [↓reduceIte, zero_add]
      have hcongr : ∀ j ∈ Finset.univ.erase i, (if i = j then (0 : ℝ) else Real.pi / 2) = Real.pi / 2 := by
        intro j hj
        simp [(Finset.mem_erase.mp hj).1.symm]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
    simp_rw [hinner]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  -- There exists a valid configuration `x` with `rieszEnergy 1 x ≤ (N : ℝ) * (N - 1) * (π / 2)`
  have hexists : ∃ x : Fin N → Euc 2,
      ((∀ i, x i ∈ closedUnitDisk) ∧ Function.Injective x) ∧
      rieszEnergy 1 x ≤ (N : ℝ) * ((N : ℝ) - 1) * (Real.pi / 2) := by
    by_contra hno
    push Not at hno
    let E0 : ℝ := (N : ℝ) * ((N : ℝ) - 1) * (Real.pi / 2)
    have hae_gt : ∀ᵐ x ∂μN, 0 < rieszEnergy 1 x - E0 :=
      (hae_mem.and hae_inj).mono fun x hx => sub_pos.mpr (hno x hx)
    have hdiff_int : Integrable (fun x : Fin N → Euc 2 => rieszEnergy 1 x - E0) μN :=
      hE_int.sub (integrable_const E0)
    have hdiff_zero : ∫ x : Fin N → Euc 2, (rieszEnergy 1 x - E0) ∂μN = 0 := by
      rw [integral_sub hE_int (integrable_const E0), hE_eq, integral_const, probReal_univ, one_smul,
        sub_self]
    have hae_zero : (fun x : Fin N → Euc 2 => rieszEnergy 1 x - E0) =ᵐ[μN] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (hae_gt.mono fun _ h => h.le) hdiff_int).mp hdiff_zero
    have hae_false : ∀ᵐ x ∂μN, False :=
      (hae_gt.and hae_zero).mono fun _ ⟨hpos, h0⟩ => hpos.ne' h0
    have hne : Filter.NeBot (ae μN) := MeasureTheory.ae_neBot.mpr (IsProbabilityMeasure.ne_zero μN)
    exact hae_false.exists.choose_spec
  obtain ⟨x, hx_valid, hx_le⟩ := hexists
  unfold optRieszEnergy
  simp only [zero_lt_one, ↓reduceIte]
  exact le_trans (csInf_le (rieszEnergy_one_bddBelow N) ⟨⟨x, hx_valid⟩, rfl⟩) hx_le

/-! ### Part 4: Weak convergence of Coulomb minimizers & positive Gruber failure fraction -/

/-- Empirical probability measure `(1 / N) ∑_{i : Fin N} δ_{x_i}` on `Euc 2`. -/
noncomputable def empMeasure {N : ℕ} (x : Fin N → Euc 2) : Measure (Euc 2) :=
  (ENNReal.ofReal (N : ℝ))⁻¹ • ∑ i : Fin N, Measure.dirac (x i)

lemma empMeasure_isProbability {N : ℕ} (hN : 0 < N) (x : Fin N → Euc 2) :
    IsProbabilityMeasure (empMeasure x) := by
  constructor
  unfold empMeasure
  rw [Measure.smul_apply, smul_eq_mul, Measure.finsetSum_apply]
  simp only [Measure.dirac_apply_of_mem (Set.mem_univ _), Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one, ← ENNReal.ofReal_natCast]
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  rw [ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hNpos).ne' ENNReal.ofReal_ne_top]

lemma integral_empMeasure {N : ℕ} (hN : 0 < N) (x : Fin N → Euc 2) (f : Euc 2 → ℝ) :
    (∫ y, f y ∂empMeasure x) = (1 / (N : ℝ)) * ∑ i : Fin N, f (x i) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  unfold empMeasure
  rw [integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofReal hNpos.le, smul_eq_mul,
    one_div]
  congr 1
  rw [integral_finsetSum_measure (fun i _ => integrable_dirac (by simp))]
  simp [integral_dirac]

lemma empMeasure_compl_closedUnitDisk {N : ℕ} {x : Fin N → Euc 2}
    (hx : ∀ i, x i ∈ closedUnitDisk) :
    empMeasure x closedUnitDiskᶜ = 0 := by
  unfold empMeasure
  rw [Measure.smul_apply, smul_eq_mul, Measure.finsetSum_apply]
  have hzero : ∀ i : Fin N, Measure.dirac (x i) closedUnitDiskᶜ = 0 := by
    intro i
    rw [Measure.dirac_apply' _ measurableSet_closedUnitDisk.compl, Set.indicator_of_notMem]
    exact fun h => h (hx i)
  simp [hzero]

/-- Double integral continuity along weak convergence of probability measures supported on
`closedUnitDisk`: if `μ_k → μ` weakly, all supported on `closedUnitDisk`, and `g : Euc 2 × Euc 2 → ℝ`
is continuous, then `∬ g dμ_k dμ_k → ∬ g dμ dμ`. -/
lemma double_integral_tendsto_of_weak_tendsto
    {μs : ℕ → ProbabilityMeasure (Euc 2)} {μ : ProbabilityMeasure (Euc 2)}
    (hlim : Tendsto μs atTop (nhds μ))
    (hsupp_s : ∀ k, (μs k : Measure (Euc 2)) closedUnitDiskᶜ = 0)
    (hsupp : (μ : Measure (Euc 2)) closedUnitDiskᶜ = 0)
    (g : Euc 2 × Euc 2 → ℝ) (hg : Continuous g) :
    Tendsto (fun k => ∫ x, ∫ y, g (x, y) ∂(μs k : Measure (Euc 2)) ∂(μs k : Measure (Euc 2)))
      atTop (nhds (∫ x, ∫ y, g (x, y) ∂(μ : Measure (Euc 2)) ∂(μ : Measure (Euc 2)))) := by
  -- Cut off `g` outside a bounded ball so we can build `BoundedContinuousFunction`s
  have hcompD : IsCompact closedUnitDisk := isCompact_closedBall (0 : Euc 2) 1
  have hcompDD : IsCompact (closedUnitDisk ×ˢ closedUnitDisk) := hcompD.prod hcompD
  -- Bound `|g|` on `closedUnitDisk × closedUnitDisk`
  obtain ⟨M, hM⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ p ∈ closedUnitDisk ×ˢ closedUnitDisk, |g p| ≤ M := by
    have hne : (closedUnitDisk ×ˢ closedUnitDisk).Nonempty :=
      ⟨((0 : Euc 2), (0 : Euc 2)), by simp [closedUnitDisk], by simp [closedUnitDisk]⟩
    obtain ⟨p₀, hp₀, hmax⟩ := hcompDD.exists_isMaxOn hne hg.abs.continuousOn
    exact ⟨|g p₀|, abs_nonneg _, fun p hp => hmax hp⟩
  -- For any `f : Euc 2 → ℝ` continuous, `∫ f d(μs k) → ∫ f dμ` (clamp to `[-B, B]` on `D`)
  have hweak_cont : ∀ f : Euc 2 → ℝ, Continuous f →
      Tendsto (fun k => ∫ y, f y ∂(μs k : Measure (Euc 2))) atTop
        (nhds (∫ y, f y ∂(μ : Measure (Euc 2)))) := by
    intro f hf
    have hneD : closedUnitDisk.Nonempty := ⟨0, by simp [closedUnitDisk]⟩
    obtain ⟨y₀, _, hmax⟩ := hcompD.exists_isMaxOn hneD hf.abs.continuousOn
    let B : ℝ := |f y₀|
    have hB : 0 ≤ B := abs_nonneg _
    let fB : BoundedContinuousFunction (Euc 2) ℝ :=
      BoundedContinuousFunction.mkOfBound
        ⟨fun y => max (-B) (min B (f y)),
          continuous_const.max (continuous_const.min hf)⟩ (2 * B) (fun y₁ y₂ => by
        have hb : ∀ y, |max (-B) (min B (f y))| ≤ B := fun y =>
          abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
        change |max (-B) (min B (f y₁)) - max (-B) (min B (f y₂))| ≤ 2 * B
        linarith [abs_sub (max (-B) (min B (f y₁))) (max (-B) (min B (f y₂))), hb y₁, hb y₂])
    have hconv := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim) fB
    have heq_fB : ∀ ρ : Measure (Euc 2), ρ closedUnitDiskᶜ = 0 →
        (∫ y, fB y ∂ρ) = ∫ y, f y ∂ρ := by
      intro ρ hρ
      refine integral_congr_ae ?_
      filter_upwards [compl_mem_ae_iff.mpr hρ] with y hy
      have hyD : y ∈ closedUnitDisk := by simpa using hy
      have hfy : |f y| ≤ B := hmax hyD
      have h1 : -B ≤ f y := (abs_le.mp hfy).1
      have h2 : f y ≤ B := (abs_le.mp hfy).2
      change max (-B) (min B (f y)) = f y
      rw [min_eq_right h2, max_eq_right h1]
    simpa [heq_fB _ (hsupp_s _), heq_fB _ hsupp] using hconv
  -- Uniform convergence of `h_k(x) = ∫ y, g (x, y) ∂(μs k)` to `h(x) = ∫ y, g (x, y) ∂μ` on `D`
  let hk : ℕ → Euc 2 → ℝ := fun k x => ∫ y, g (x, y) ∂(μs k : Measure (Euc 2))
  let h : Euc 2 → ℝ := fun x => ∫ y, g (x, y) ∂(μ : Measure (Euc 2))
  have hh_cont : Continuous h := by
    refine continuous_iff_continuousAt.mpr fun x₀ => ?_
    rw [Metric.continuousAt_iff]
    intro ε hε
    -- Compactness of `{x₀} ∪ closedBall x₀ 1` × `closedUnitDisk`
    have hcomp_loc : IsCompact (Metric.closedBall x₀ 1 ×ˢ closedUnitDisk) :=
      (isCompact_closedBall x₀ 1).prod hcompD
    have hunif := hcomp_loc.uniformContinuousOn_of_continuous hg.continuousOn
    rw [Metric.uniformContinuousOn_iff] at hunif
    obtain ⟨δ, hδ_pos, hδ⟩ := hunif (ε / 2) (half_pos hε)
    refine ⟨min 1 δ, lt_min zero_lt_one hδ_pos, fun x hx => ?_⟩
    have hx_ball : x ∈ Metric.closedBall x₀ 1 := by
      rw [Metric.mem_closedBall]; exact le_trans hx.le (min_le_left _ _)
    have hx_dist : dist x x₀ < δ := lt_of_lt_of_le hx (min_le_right _ _)
    have hint_g : ∀ z ∈ Metric.closedBall x₀ 1,
        Integrable (fun y => g (z, y)) (μ : Measure (Euc 2)) := by
      intro z hz
      obtain ⟨p₁, _, hp₁⟩ := hcomp_loc.exists_isMaxOn
        ⟨(x₀, 0), Metric.mem_closedBall_self zero_le_one, by simp [closedUnitDisk]⟩
        hg.abs.continuousOn
      refine Integrable.of_bound (hg.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
        |g p₁| ?_
      filter_upwards [compl_mem_ae_iff.mpr hsupp] with y hy
      exact hp₁ ⟨hz, by simpa using hy⟩
    rw [Real.dist_eq]
    dsimp only [h]
    rw [← integral_sub (hint_g x hx_ball) (hint_g x₀ (Metric.mem_closedBall_self zero_le_one))]
    have hnorm_le : ‖∫ y, (g (x, y) - g (x₀, y)) ∂(μ : Measure (Euc 2))‖ ≤ ε / 2 := by
      have hae : ∀ᵐ y ∂(μ : Measure (Euc 2)), ‖g (x, y) - g (x₀, y)‖ ≤ ε / 2 := by
        filter_upwards [compl_mem_ae_iff.mpr hsupp] with y hy
        have hyD : y ∈ closedUnitDisk := by simpa using hy
        have hpd : dist (x, y) (x₀, y) < δ := by
          rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
          exact hx_dist
        have hlt := hδ (x, y) ⟨hx_ball, hyD⟩ (x₀, y) ⟨Metric.mem_closedBall_self zero_le_one, hyD⟩ hpd
        rw [Real.dist_eq] at hlt
        exact hlt.le
      have h1 := norm_integral_le_of_norm_le_const hae
      simpa using h1
    rw [Real.norm_eq_abs] at hnorm_le
    linarith
  -- Uniform convergence `sup_{x ∈ D} |hk k x - h x| → 0` by equicontinuity + finite `δ`-net on `D`
  have hunif_conv : ∀ ε > 0, ∀ᶠ k in atTop, ∀ x ∈ closedUnitDisk, |hk k x - h x| ≤ ε := by
    intro ε hε
    have hunif_g := hcompDD.uniformContinuousOn_of_continuous hg.continuousOn
    rw [Metric.uniformContinuousOn_iff] at hunif_g
    obtain ⟨δ, hδ_pos, hδ⟩ := hunif_g (ε / 3) (by positivity)
    -- Finite `δ`-net `F ⊆ closedUnitDisk` covering `closedUnitDisk`
    have hcover : closedUnitDisk ⊆ ⋃ x ∈ closedUnitDisk, Metric.ball x δ :=
      fun x hx => Set.mem_iUnion₂.mpr ⟨x, hx, Metric.mem_ball_self hδ_pos⟩
    obtain ⟨F, hF_sub, hF_fin, hF_cov⟩ := hcompD.elim_finite_subcover_image
      (fun x _ => Metric.isOpen_ball) hcover
    -- Pointwise convergence at the finitely many points of `F`
    have hF_ev : ∀ᶠ k in atTop, ∀ z ∈ F, |hk k z - h z| ≤ ε / 3 := by
      have hfin : ∀ᶠ k in atTop, ∀ z ∈ hF_fin.toFinset, |hk k z - h z| ≤ ε / 3 := by
        rw [Filter.eventually_all_finset]
        intro z _
        have ht := hweak_cont (fun y => g (z, y)) (hg.comp (continuous_const.prodMk continuous_id))
        have hev := ht.eventually (Metric.ball_mem_nhds (h z) (by positivity : (0 : ℝ) < ε / 3))
        filter_upwards [hev] with k hk_z
        simpa [hk, h, Real.dist_eq] using hk_z.le
      filter_upwards [hfin] with k hk_fin z hz
      exact hk_fin z (hF_fin.mem_toFinset.mpr hz)
    -- Helper: equicontinuity for any probability measure `ρ` supported on `closedUnitDisk`
    have hequi : ∀ (ρ : Measure (Euc 2)) [IsProbabilityMeasure ρ], ρ closedUnitDiskᶜ = 0 →
        ∀ x ∈ closedUnitDisk, ∀ z ∈ closedUnitDisk, dist x z < δ →
          |(∫ y, g (x, y) ∂ρ) - (∫ y, g (z, y) ∂ρ)| ≤ ε / 3 := by
      intro ρ _ hρ x hx z hz hxz
      have hint_ρ : ∀ w ∈ closedUnitDisk, Integrable (fun y => g (w, y)) ρ := fun w hw =>
        Integrable.of_bound (hg.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable M
          (by filter_upwards [compl_mem_ae_iff.mpr hρ] with y hy; exact hM.2 (w, y) ⟨hw, by simpa using hy⟩)
      rw [← integral_sub (hint_ρ x hx) (hint_ρ z hz)]
      have hae : ∀ᵐ y ∂ρ, ‖g (x, y) - g (z, y)‖ ≤ ε / 3 := by
        filter_upwards [compl_mem_ae_iff.mpr hρ] with y hy
        have hyD : y ∈ closedUnitDisk := by simpa using hy
        have hpd : dist (x, y) (z, y) < δ := by
          rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact hxz
        have hlt := hδ (x, y) ⟨hx, hyD⟩ (z, y) ⟨hz, hyD⟩ hpd
        rw [Real.dist_eq] at hlt
        exact hlt.le
      simpa [Real.norm_eq_abs] using norm_integral_le_of_norm_le_const hae
    filter_upwards [hF_ev] with k hk_F x hx
    rcases Set.mem_iUnion₂.mp (hF_cov hx) with ⟨z, hzF, hxz⟩
    have hzD : z ∈ closedUnitDisk := hF_sub hzF
    have h1 := hequi (μs k : Measure (Euc 2)) (hsupp_s k) x hx z hzD hxz
    have h2 := hk_F z hzF
    have h3 := hequi (μ : Measure (Euc 2)) hsupp x hx z hzD hxz
    have htri : |hk k x - h x| ≤ |hk k x - hk k z| + |hk k z - h z| + |h z - h x| := by
      have heq : hk k x - h x = (hk k x - hk k z) + (hk k z - h z) + (h z - h x) := by ring
      rw [heq]
      linarith [abs_add_le ((hk k x - hk k z) + (hk k z - h z)) (h z - h x),
        abs_add_le (hk k x - hk k z) (hk k z - h z)]
    rw [abs_sub_comm (h z) (h x)] at htri
    dsimp only [hk, h] at htri h2 ⊢
    linarith
  -- Combine uniform convergence of `hk k → h` on `D` with `∫ h d(μs k) → ∫ h dμ`
  rw [Metric.tendsto_atTop]
  intro ε hε
  have h1 := hunif_conv (ε / 2) (half_pos hε)
  have h2 := (hweak_cont h hh_cont).eventually
    (Metric.ball_mem_nhds (∫ x, h x ∂(μ : Measure (Euc 2))) (by positivity : (0 : ℝ) < ε / 2))
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (h1.and h2)
  refine ⟨K, fun k hk_ge => ?_⟩
  obtain ⟨hdiff_k, hweak_k⟩ := hK k hk_ge
  rw [Real.dist_eq]
  have hint_hk : Integrable (hk k) (μs k : Measure (Euc 2)) := by
    refine Integrable.of_bound ?_ M ?_
    · -- `hk k` is continuous since `μs k` is supported on `closedUnitDisk`
      have hcont_hk : Continuous (hk k) := by
        refine continuous_iff_continuousAt.mpr fun x₀ => ?_
        rw [Metric.continuousAt_iff]
        intro η hη
        have hcomp_loc := (isCompact_closedBall x₀ 1).prod hcompD
        have hun := hcomp_loc.uniformContinuousOn_of_continuous hg.continuousOn
        rw [Metric.uniformContinuousOn_iff] at hun
        obtain ⟨δ, hδ_pos, hδ⟩ := hun (η / 2) (half_pos hη)
        refine ⟨min 1 δ, lt_min zero_lt_one hδ_pos, fun x hx => ?_⟩
        have hx_ball : x ∈ Metric.closedBall x₀ 1 := by
          rw [Metric.mem_closedBall]; exact le_trans hx.le (min_le_left _ _)
        have hx_dist : dist x x₀ < δ := lt_of_lt_of_le hx (min_le_right _ _)
        have hint_loc : ∀ z ∈ Metric.closedBall x₀ 1,
            Integrable (fun y => g (z, y)) (μs k : Measure (Euc 2)) := by
          intro z hz
          obtain ⟨p₁, _, hp₁⟩ := hcomp_loc.exists_isMaxOn
            ⟨(x₀, 0), Metric.mem_closedBall_self zero_le_one, by simp [closedUnitDisk]⟩
            hg.abs.continuousOn
          refine Integrable.of_bound (hg.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
            |g p₁| ?_
          filter_upwards [compl_mem_ae_iff.mpr (hsupp_s k)] with y hy
          exact hp₁ ⟨hz, by simpa using hy⟩
        rw [Real.dist_eq]
        dsimp only [hk]
        rw [← integral_sub (hint_loc x hx_ball) (hint_loc x₀ (Metric.mem_closedBall_self zero_le_one))]
        have hae : ∀ᵐ y ∂(μs k : Measure (Euc 2)), ‖g (x, y) - g (x₀, y)‖ ≤ η / 2 := by
          filter_upwards [compl_mem_ae_iff.mpr (hsupp_s k)] with y hy
          have hyD : y ∈ closedUnitDisk := by simpa using hy
          have hpd : dist (x, y) (x₀, y) < δ := by
            rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact hx_dist
          have hlt := hδ (x, y) ⟨hx_ball, hyD⟩ (x₀, y) ⟨Metric.mem_closedBall_self zero_le_one, hyD⟩ hpd
          rw [Real.dist_eq] at hlt
          exact hlt.le
        have hnb := norm_integral_le_of_norm_le_const hae
        rw [Real.norm_eq_abs] at hnb
        simp at hnb
        linarith
      exact hcont_hk.aestronglyMeasurable
    · filter_upwards [compl_mem_ae_iff.mpr (hsupp_s k)] with x hx
      have hxD : x ∈ closedUnitDisk := by simpa using hx
      have hae : ∀ᵐ y ∂(μs k : Measure (Euc 2)), ‖g (x, y)‖ ≤ M := by
        filter_upwards [compl_mem_ae_iff.mpr (hsupp_s k)] with y hy
        exact hM.2 (x, y) ⟨hxD, by simpa using hy⟩
      simpa using norm_integral_le_of_norm_le_const hae
  have hint_h : Integrable h (μs k : Measure (Euc 2)) := by
    refine Integrable.of_bound hh_cont.aestronglyMeasurable M ?_
    filter_upwards [compl_mem_ae_iff.mpr (hsupp_s k)] with x hx
    have hxD : x ∈ closedUnitDisk := by simpa using hx
    have hae : ∀ᵐ y ∂(μ : Measure (Euc 2)), ‖g (x, y)‖ ≤ M := by
      filter_upwards [compl_mem_ae_iff.mpr hsupp] with y hy
      exact hM.2 (x, y) ⟨hxD, by simpa using hy⟩
    simpa using norm_integral_le_of_norm_le_const hae
  have hterm1 : |(∫ x, hk k x ∂(μs k : Measure (Euc 2))) - (∫ x, h x ∂(μs k : Measure (Euc 2)))| ≤ ε / 2 := by
    rw [← integral_sub hint_hk hint_h]
    have hae : ∀ᵐ x ∂(μs k : Measure (Euc 2)), ‖hk k x - h x‖ ≤ ε / 2 := by
      filter_upwards [compl_mem_ae_iff.mpr (hsupp_s k)] with x hx
      simpa [Real.norm_eq_abs] using hdiff_k x (by simpa using hx)
    simpa [Real.norm_eq_abs] using norm_integral_le_of_norm_le_const hae
  have hterm2 : |(∫ x, h x ∂(μs k : Measure (Euc 2))) - (∫ x, h x ∂(μ : Measure (Euc 2)))| < ε / 2 := by
    simpa [Real.dist_eq] using hweak_k
  have htri : |(∫ x, hk k x ∂(μs k : Measure (Euc 2))) - (∫ x, h x ∂(μ : Measure (Euc 2)))| ≤
      |(∫ x, hk k x ∂(μs k : Measure (Euc 2))) - (∫ x, h x ∂(μs k : Measure (Euc 2)))| +
      |(∫ x, h x ∂(μs k : Measure (Euc 2))) - (∫ x, h x ∂(μ : Measure (Euc 2)))| := by
    have : (∫ x, hk k x ∂(μs k : Measure (Euc 2))) - (∫ x, h x ∂(μ : Measure (Euc 2))) =
        ((∫ x, hk k x ∂(μs k : Measure (Euc 2))) - (∫ x, h x ∂(μs k : Measure (Euc 2)))) +
        ((∫ x, h x ∂(μs k : Measure (Euc 2))) - (∫ x, h x ∂(μ : Measure (Euc 2)))) := by ring
    rw [this]; exact abs_add_le _ _
  linarith

/-- Weak convergence of empirical measures of Coulomb minimizers on `closedUnitDisk` to
`rieszDiskMeasure`. -/
lemma coulomb_minimizer_weak_tendsto
    (X : ∀ N : ℕ, Config closedUnitDisk N)
    (hopt : ∀ N : ℕ, 2 ≤ N → rieszEnergy 1 (X N).1 = optRieszEnergy closedUnitDisk 1 N) :
    ∀ f : Euc 2 → ℝ, Continuous f →
      Tendsto (fun N : ℕ => (1 / (N : ℝ)) * ∑ i : Fin N, f ((X N).1 i))
        atTop (nhds (∫ y, f y ∂rieszDiskMeasure)) := by
  let rieszProb : ProbabilityMeasure (Euc 2) := ⟨rieszDiskMeasure, rieszDiskMeasure_isProbability⟩
  let empProb : ℕ → ProbabilityMeasure (Euc 2) := fun N =>
    if hN : 2 ≤ N then ⟨empMeasure (X N).1, empMeasure_isProbability (by omega) (X N).1⟩
    else rieszProb
  have hemp_supp : ∀ N : ℕ, (empProb N : Measure (Euc 2)) closedUnitDiskᶜ = 0 := by
    intro N
    by_cases hN : 2 ≤ N
    · simp only [empProb, hN, ↓reduceDIte]
      exact empMeasure_compl_closedUnitDisk (X N).2.1
    · simp only [empProb, hN, ↓reduceDIte]
      exact rieszDiskMeasure_compl
  -- Tightness of `{ empProb N | N : ℕ }` on `closedUnitDisk`
  have htight : IsTightMeasureSet { (μ : Measure (Euc 2)) | μ ∈ Set.range empProb } := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε _
    refine ⟨closedUnitDisk, isCompact_closedBall (0 : Euc 2) 1, ?_⟩
    rintro _ ⟨_, ⟨N, rfl⟩, rfl⟩
    rw [hemp_supp N]
    exact bot_le
  have hcomp : IsCompact (closure (Set.range empProb)) :=
    isCompact_closure_of_isTightMeasureSet htight
  -- Every convergent subsequence of `empProb` must converge to `rieszProb`
  have hsubseq_eq : ∀ (φ : ℕ → ℕ) (μP : ProbabilityMeasure (Euc 2)),
      StrictMono φ → Tendsto (empProb ∘ φ) atTop (nhds μP) → μP = rieszProb := by
    intro φ μP hφ_mono hφ_lim
    let μ : Measure (Euc 2) := (μP : Measure (Euc 2))
    have : IsProbabilityMeasure μ := μP.prop
    -- Step A: `μ closedUnitDiskᶜ = 0` via testing against `y ↦ min 1 (max 0 (‖y‖ - 1))`
    have hμ_supp : μ closedUnitDiskᶜ = 0 := by
      let ψ : BoundedContinuousFunction (Euc 2) ℝ :=
        BoundedContinuousFunction.mkOfBound
          ⟨fun y => min 1 (max 0 (‖y‖ - 1)),
            continuous_const.min (continuous_const.max (continuous_norm.sub continuous_const))⟩
          1 (fun y₁ y₂ => by
            have h01 : ∀ y : Euc 2, 0 ≤ min 1 (max 0 (‖y‖ - 1)) ∧ min 1 (max 0 (‖y‖ - 1)) ≤ 1 :=
              fun y => ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩
            change |min 1 (max 0 (‖y₁‖ - 1)) - min 1 (max 0 (‖y₂‖ - 1))| ≤ 1
            rw [abs_le]
            exact ⟨by linarith [(h01 y₁).1, (h01 y₂).2], by linarith [(h01 y₁).2, (h01 y₂).1]⟩)
      have hconv := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hφ_lim) ψ
      have hzero_k : ∀ k : ℕ, (∫ y, ψ y ∂(empProb (φ k) : Measure (Euc 2))) = 0 := by
        intro k
        refine integral_eq_zero_of_ae ?_
        filter_upwards [compl_mem_ae_iff.mpr (hemp_supp (φ k))] with y hy
        have hyD : ‖y‖ ≤ 1 := by
          simpa [closedUnitDisk, Metric.mem_closedBall, dist_zero_right] using hy
        change min 1 (max 0 (‖y‖ - 1)) = 0
        rw [max_eq_left (by linarith), min_eq_right zero_le_one]
      have hint_zero : ∫ y, ψ y ∂μ = 0 := by
        have hconst : Tendsto (fun k => ∫ y, ψ y ∂(empProb (φ k) : Measure (Euc 2))) atTop (nhds 0) := by
          simp_rw [hzero_k]; exact tendsto_const_nhds
        exact tendsto_nhds_unique hconv hconst
      have hψ_nonneg : ∀ y : Euc 2, 0 ≤ ψ y := fun y =>
        le_min zero_le_one (le_max_left _ _)
      have hae_zero : (fun y : Euc 2 => ψ y) =ᵐ[μ] 0 :=
        (integral_eq_zero_iff_of_nonneg hψ_nonneg (ψ.integrable μ)).mp hint_zero
      change μ { y : Euc 2 | ¬ y ∈ closedUnitDisk } = 0
      rw [← ae_iff]
      filter_upwards [hae_zero] with y hy
      rw [closedUnitDisk, Metric.mem_closedBall, dist_zero_right]
      by_contra hgt
      push Not at hgt
      have hpos : 0 < ψ y := lt_min zero_lt_one (lt_max_of_lt_right (by linarith))
      exact hpos.ne' hy
    -- Step B: For every `K > 0`, truncated continuous kernel `g_K(x, y) = (max K⁻¹ ‖x - y‖)⁻¹`
    -- satisfies `∬ g_K dμ dμ ≤ π / 2`
    have htrunc_le : ∀ K : ℝ, 0 < K →
        (∫ x, ∫ y, (max K⁻¹ ‖x - y‖)⁻¹ ∂μ ∂μ) ≤ Real.pi / 2 := by
      intro K hK
      let gK : Euc 2 × Euc 2 → ℝ := fun p => (max K⁻¹ ‖p.1 - p.2‖)⁻¹
      have hgK_cont : Continuous gK := by
        refine Continuous.inv₀ (continuous_const.max (continuous_fst.sub continuous_snd).norm) ?_
        intro p
        exact (lt_of_lt_of_le (inv_pos.mpr hK) (le_max_left _ _)).ne'
      have hdouble_lim := double_integral_tendsto_of_weak_tendsto hφ_lim
        (fun k => hemp_supp (φ k)) hμ_supp gK hgK_cont
      -- Bound `∬ gK d(empProb (φ k)) d(empProb (φ k)) ≤ π/2 + K / (φ k)` for `φ k ≥ 2`
      have hupper_k : ∀ᶠ k in atTop,
          (∫ x, ∫ y, gK (x, y) ∂(empProb (φ k) : Measure (Euc 2)) ∂(empProb (φ k) : Measure (Euc 2))) ≤
            Real.pi / 2 + K / (φ k : ℝ) := by
        filter_upwards [hφ_mono.tendsto_atTop.eventually (Filter.eventually_ge_atTop 2)] with k hk2
        have hNk_pos : (0 : ℝ) < (φ k : ℝ) := by positivity
        have hemp_eq : (empProb (φ k) : Measure (Euc 2)) = empMeasure (X (φ k)).1 := by
          dsimp only [empProb]; simp [hk2]
        rw [hemp_eq]
        have hinner : ∀ x : Euc 2,
            (∫ y, gK (x, y) ∂empMeasure (X (φ k)).1) =
              (1 / (φ k : ℝ)) * ∑ j : Fin (φ k), gK (x, (X (φ k)).1 j) :=
          fun x => integral_empMeasure (by omega) (X (φ k)).1 (fun y => gK (x, y))
        simp_rw [hinner]
        rw [integral_empMeasure (by omega) (X (φ k)).1]
        have hsum_bound :
            (∑ i : Fin (φ k), (1 / (φ k : ℝ)) * ∑ j : Fin (φ k), gK ((X (φ k)).1 i, (X (φ k)).1 j)) ≤
              (1 / (φ k : ℝ)) * (rieszEnergy 1 (X (φ k)).1 + (φ k : ℝ) * K) := by
          rw [← Finset.mul_sum]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hpair : ∀ i j : Fin (φ k),
              gK ((X (φ k)).1 i, (X (φ k)).1 j) ≤
                (if i = j then (0 : ℝ) else ‖(X (φ k)).1 i - (X (φ k)).1 j‖ ^ (-(1 : ℝ))) +
                (if i = j then K else 0) := by
            intro i j
            by_cases hij : i = j
            · subst hij
              simp only [↓reduceIte, zero_add, gK, sub_self, norm_zero,
                max_eq_left (inv_nonneg.mpr hK.le), inv_inv, le_refl]
            · simp only [hij, ↓reduceIte, add_zero, Real.rpow_neg_one, gK]
              have hpos : 0 < ‖(X (φ k)).1 i - (X (φ k)).1 j‖ :=
                norm_pos_iff.mpr (sub_ne_zero.mpr fun h => hij ((X (φ k)).2.2 h))
              exact inv_anti₀ hpos (le_max_right _ _)
          calc ∑ i : Fin (φ k), ∑ j : Fin (φ k), gK ((X (φ k)).1 i, (X (φ k)).1 j)
              ≤ ∑ i : Fin (φ k), ∑ j : Fin (φ k),
                  ((if i = j then (0 : ℝ) else ‖(X (φ k)).1 i - (X (φ k)).1 j‖ ^ (-(1 : ℝ))) +
                   (if i = j then K else 0)) :=
                Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpair i j
            _ = rieszEnergy 1 (X (φ k)).1 + (φ k : ℝ) * K := by
                simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
                  Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, rieszEnergy]
        have hopt_le : rieszEnergy 1 (X (φ k)).1 ≤
            (φ k : ℝ) * ((φ k : ℝ) - 1) * (Real.pi / 2) := by
          rw [hopt (φ k) hk2]
          exact optRieszEnergy_disk_le hk2
        have hstep1 :
            (1 / (φ k : ℝ)) * (∑ i : Fin (φ k), (1 / (φ k : ℝ)) * ∑ j : Fin (φ k), gK ((X (φ k)).1 i, (X (φ k)).1 j)) ≤
            (1 / (φ k : ℝ)) * ((1 / (φ k : ℝ)) * ((φ k : ℝ) * ((φ k : ℝ) - 1) * (Real.pi / 2) + (φ k : ℝ) * K)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact le_trans hsum_bound (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
        have hstep2 :
            (1 / (φ k : ℝ)) * ((1 / (φ k : ℝ)) * ((φ k : ℝ) * ((φ k : ℝ) - 1) * (Real.pi / 2) + (φ k : ℝ) * K)) ≤
            Real.pi / 2 + K / (φ k : ℝ) := by
          have hrew : (1 / (φ k : ℝ)) * ((1 / (φ k : ℝ)) * ((φ k : ℝ) * ((φ k : ℝ) - 1) * (Real.pi / 2) + (φ k : ℝ) * K)) =
              Real.pi / 2 - (Real.pi / 2) / (φ k : ℝ) + K / (φ k : ℝ) := by
            field_simp [hNk_pos.ne']
          rw [hrew]
          have hsub : 0 ≤ (Real.pi / 2) / (φ k : ℝ) := by positivity
          linarith
        exact le_trans hstep1 hstep2
      have hrhs_lim : Tendsto (fun k => Real.pi / 2 + K / (φ k : ℝ)) atTop (nhds (Real.pi / 2)) := by
        have h0 : Tendsto (fun k => K / (φ k : ℝ)) atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop)
        simpa using tendsto_const_nhds.add h0
      exact le_of_tendsto_of_tendsto hdouble_lim hrhs_lim hupper_k
    -- Step C: Monotone Convergence (`K = n + 1 → ∞`) gives `NullSingletonClass μ`, `Integrable`,
    -- and `coulombEnergy2D μ ≤ π / 2`
    let F : ℕ → Euc 2 × Euc 2 → ℝ≥0∞ := fun n p =>
      ENNReal.ofReal ((max ((n : ℝ) + 1)⁻¹ ‖p.1 - p.2‖)⁻¹)
    have hF_meas : ∀ n, Measurable (F n) := fun n => by
      unfold F; fun_prop
    have hF_mono : Monotone F := by
      intro m n hmn p
      refine ENNReal.ofReal_le_ofReal ?_
      have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hle : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hmn 1
      have hinv : ((n : ℝ) + 1)⁻¹ ≤ ((m : ℝ) + 1)⁻¹ := inv_anti₀ hm_pos hle
      have hmax : max ((n : ℝ) + 1)⁻¹ ‖p.1 - p.2‖ ≤ max ((m : ℝ) + 1)⁻¹ ‖p.1 - p.2‖ :=
        max_le_max hinv le_rfl
      have hpos : 0 < max ((n : ℝ) + 1)⁻¹ ‖p.1 - p.2‖ :=
        lt_of_lt_of_le (inv_pos.mpr (by positivity)) (le_max_left _ _)
      exact inv_anti₀ hpos hmax
    have hF_lint_le : ∀ n, ∫⁻ p, F n p ∂(μ.prod μ) ≤ ENNReal.ofReal (Real.pi / 2) := by
      intro n
      have hKpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hint_n : Integrable (fun p : Euc 2 × Euc 2 => (max ((n : ℝ) + 1)⁻¹ ‖p.1 - p.2‖)⁻¹) (μ.prod μ) := by
        refine Integrable.of_bound ?_ ((n : ℝ) + 1) (Eventually.of_forall fun p => ?_)
        · exact ((continuous_const.max (continuous_fst.sub continuous_snd).norm).inv₀
            (fun q => (lt_of_lt_of_le (inv_pos.mpr hKpos) (le_max_left _ _)).ne')).aestronglyMeasurable
        · rw [Real.norm_of_nonneg (inv_nonneg.mpr (le_trans (inv_nonneg.mpr hKpos.le) (le_max_left _ _)))]
          have := inv_anti₀ (inv_pos.mpr hKpos) (le_max_left ((n : ℝ) + 1)⁻¹ ‖p.1 - p.2‖)
          rwa [inv_inv] at this
      rw [← ofReal_integral_eq_lintegral_ofReal hint_n
        (Eventually.of_forall fun p => inv_nonneg.mpr (le_trans (inv_nonneg.mpr hKpos.le) (le_max_left _ _)))]
      rw [integral_prod _ hint_n]
      exact ENNReal.ofReal_le_ofReal (htrunc_le ((n : ℝ) + 1) hKpos)
    have hsup_le : (∫⁻ p, ⨆ n, F n p ∂(μ.prod μ)) ≤ ENNReal.ofReal (Real.pi / 2) := by
      rw [lintegral_iSup hF_meas hF_mono]
      exact iSup_le hF_lint_le
    -- Exact evaluation of `⨆ n, F n p`
    have hsup_eq : ∀ p : Euc 2 × Euc 2,
        (⨆ n, F n p) = if p.1 = p.2 then ⊤ else ENNReal.ofReal ‖p.1 - p.2‖⁻¹ := by
      intro p
      by_cases hp : p.1 = p.2
      · simp only [hp, ↓reduceIte, F, sub_self, norm_zero]
        have hrew : ∀ n : ℕ, ENNReal.ofReal ((max ((n : ℝ) + 1)⁻¹ 0)⁻¹) = ENNReal.ofReal ((n : ℝ) + 1) := by
          intro n
          rw [max_eq_left (inv_nonneg.mpr (by positivity)), inv_inv]
        simp_rw [hrew]
        rw [eq_top_iff]
        refine le_of_forall_lt fun c hc => ?_
        obtain ⟨n, hn⟩ := exists_nat_gt c.toReal
        have hlt : c < ENNReal.ofReal ((n : ℝ) + 1) := by
          rw [← ENNReal.ofReal_toReal hc.ne]
          exact ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.mpr (by linarith)
        exact lt_of_lt_of_le hlt (le_iSup (fun n : ℕ => ENNReal.ofReal ((n : ℝ) + 1)) n)
      · simp only [hp, ↓reduceIte]
        have hpos : 0 < ‖p.1 - p.2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hp)
        refine le_antisymm ?_ ?_
        · refine iSup_le fun n => ENNReal.ofReal_le_ofReal (inv_anti₀ hpos (le_max_right _ _))
        · obtain ⟨n, hn⟩ := exists_nat_gt ‖p.1 - p.2‖⁻¹
          have hinv_le : ((n : ℝ) + 1)⁻¹ ≤ ‖p.1 - p.2‖ := by
            rw [inv_le_comm₀ (by positivity) hpos]
            linarith
          refine le_trans ?_ (le_iSup (fun m => F m p) n)
          simp [F, max_eq_right hinv_le]
    -- Deduce `NullSingletonClass μ`
    have hμ_null : NullSingletonClass μ := by
      constructor
      intro a
      by_contra hne
      have hpos_aa : 0 < (μ.prod μ) {(a, a)} := by
        have hset : ({(a, a)} : Set (Euc 2 × Euc 2)) = {a} ×ˢ {a} := by
          ext ⟨x, y⟩; simp
        rw [hset, Measure.prod_prod]
        exact ENNReal.mul_pos hne hne
      have htop_le : ⊤ ≤ ∫⁻ p, ⨆ n, F n p ∂(μ.prod μ) := by
        calc ⊤ = ⊤ * (μ.prod μ) {(a, a)} := (ENNReal.top_mul hpos_aa.ne').symm
          _ = ∫⁻ p in {(a, a)}, (⨆ n, F n p) ∂(μ.prod μ) := by
              rw [Measure.restrict_singleton, lintegral_smul_measure, lintegral_dirac, smul_eq_mul,
                hsup_eq (a, a)]
              simp [mul_comm]
          _ ≤ ∫⁻ p, ⨆ n, F n p ∂(μ.prod μ) := setLIntegral_le_lintegral _ _
      exact (lt_of_le_of_lt (le_trans htop_le hsup_le) ENNReal.ofReal_lt_top).false
    -- Deduce `Integrable` and `coulombEnergy2D μ ≤ π / 2`
    have hμ_int : Integrable (Function.uncurry fun x y : Euc 2 => ‖x - y‖⁻¹) (μ.prod μ) := by
      refine ⟨(by fun_prop : Measurable fun p : Euc 2 × Euc 2 => ‖p.1 - p.2‖⁻¹).aestronglyMeasurable, ?_⟩
      rw [HasFiniteIntegral]
      have hle_sup : ∀ p : Euc 2 × Euc 2, ‖‖p.1 - p.2‖⁻¹‖ₑ ≤ ⨆ n, F n p := by
        intro p
        rw [← ofReal_norm, Real.norm_of_nonneg (by positivity), hsup_eq p]
        split_ifs
        · exact le_top
        · exact le_rfl
      exact lt_of_le_of_lt (lintegral_mono hle_sup) (lt_of_le_of_lt hsup_le ENNReal.ofReal_lt_top)
    have hμ_energy_le : coulombEnergy2D μ ≤ Real.pi / 2 := by
      have hle_sup : ∀ p : Euc 2 × Euc 2, ENNReal.ofReal ‖p.1 - p.2‖⁻¹ ≤ ⨆ n, F n p := by
        intro p
        rw [hsup_eq p]
        split_ifs
        · exact le_top
        · exact le_rfl
      have hlint_le : (∫⁻ p : Euc 2 × Euc 2, ENNReal.ofReal ‖p.1 - p.2‖⁻¹ ∂(μ.prod μ)) ≤
          ENNReal.ofReal (Real.pi / 2) := le_trans (lintegral_mono hle_sup) hsup_le
      have hμ_int' : Integrable (fun p : Euc 2 × Euc 2 => ‖p.1 - p.2‖⁻¹) (μ.prod μ) := hμ_int
      rw [← ofReal_integral_eq_lintegral_ofReal hμ_int' (Eventually.of_forall fun _ => by positivity),
        integral_prod _ hμ_int'] at hlint_le
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hlint_le
    -- Apply strict uniqueness from `T10_DiskMeasure`!
    obtain ⟨hge, huniq⟩ := rieszDiskMeasure_coulomb_unique μ μP.prop hμ_null hμ_supp hμ_int
    have heq_μ : μ = rieszDiskMeasure := huniq.mp (le_antisymm hμ_energy_le hge)
    exact Subtype.ext heq_μ
  -- Full sequence `empProb` converges to `rieszProb` by sequential compactness!
  have hemp_tendsto : Tendsto empProb atTop (nhds rieszProb) := by
    by_contra hnot
    rw [tendsto_nhds] at hnot
    push Not at hnot
    obtain ⟨U, hU_open, hU_mem, hfreq⟩ := hnot
    have hfreq' : ∃ᶠ N in atTop, empProb N ∉ U := by
      simpa [Filter.Frequently] using hfreq
    obtain ⟨φ, hφ_mono, hφ_notU⟩ := Filter.extraction_of_frequently_atTop hfreq'
    have hφ_in : ∀ k, empProb (φ k) ∈ closure (Set.range empProb) := fun k =>
      subset_closure ⟨φ k, rfl⟩
    obtain ⟨μP, _, ψ, hψ_mono, hψ_lim⟩ := hcomp.isSeqCompact hφ_in
    have hμ_eq : μP = rieszProb := hsubseq_eq (φ ∘ ψ) μP (hφ_mono.comp hψ_mono) hψ_lim
    rw [hμ_eq] at hψ_lim
    obtain ⟨k, hk⟩ := (hψ_lim.eventually (hU_open.mem_nhds hU_mem)).exists
    exact hφ_notU (ψ k) hk
  -- Evaluate on any continuous `f : Euc 2 → ℝ`
  intro f hf
  have hcompD : IsCompact closedUnitDisk := isCompact_closedBall (0 : Euc 2) 1
  obtain ⟨y₀, _, hmax⟩ := hcompD.exists_isMaxOn ⟨0, by simp [closedUnitDisk]⟩ hf.abs.continuousOn
  let B : ℝ := |f y₀|
  let fB : BoundedContinuousFunction (Euc 2) ℝ :=
    BoundedContinuousFunction.mkOfBound
      ⟨fun y => max (-B) (min B (f y)), continuous_const.max (continuous_const.min hf)⟩ (2 * B) (fun y₁ y₂ => by
        have hb : ∀ y, |max (-B) (min B (f y))| ≤ B := fun y =>
          abs_le.mpr ⟨le_max_left _ _, max_le (by linarith [abs_nonneg (f y₀)]) (min_le_left _ _)⟩
        change |max (-B) (min B (f y₁)) - max (-B) (min B (f y₂))| ≤ 2 * B
        linarith [abs_sub (max (-B) (min B (f y₁))) (max (-B) (min B (f y₂))), hb y₁, hb y₂])
  have hconv := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hemp_tendsto) fB
  have heq_fB : ∀ ρ : Measure (Euc 2), ρ closedUnitDiskᶜ = 0 →
      (∫ y, fB y ∂ρ) = ∫ y, f y ∂ρ := by
    intro ρ hρ
    refine integral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.mpr hρ] with y hy
    have hfy : |f y| ≤ B := hmax (by simpa using hy)
    change max (-B) (min B (f y)) = f y
    rw [min_eq_right (abs_le.mp hfy).2, max_eq_right (abs_le.mp hfy).1]
  have hconv' : Tendsto (fun N => ∫ y, fB y ∂(empProb N : Measure (Euc 2))) atTop
      (nhds (∫ y, f y ∂rieszDiskMeasure)) := by
    change Tendsto (fun N => ∫ y, fB y ∂(empProb N : Measure (Euc 2))) atTop
      (nhds (∫ y, fB y ∂rieszDiskMeasure)) at hconv
    rwa [heq_fB rieszDiskMeasure rieszDiskMeasure_compl] at hconv
  refine hconv'.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with N hN
  rw [heq_fB _ (hemp_supp N)]
  have h1 : (empProb N : Measure (Euc 2)) = empMeasure (X N).1 := by
    dsimp only [empProb]; simp [hN]
  rw [h1, integral_empMeasure (by omega) (X N).1 f]

/-- Along any sequence of Coulomb minimizers on `closedUnitDisk` and any `ε N → 0`, eventually
at least a fraction `(1 / 2 - √3 / (2 π)) / 2` of points fail Gruber's hexagonal condition. -/
lemma coulomb_minimizer_gruber_fail_fraction
    (X : ∀ N : ℕ, Config closedUnitDisk N) (ε : ℕ → ℝ)
    (hopt : ∀ N : ℕ, 2 ≤ N → rieszEnergy 1 (X N).1 = optRieszEnergy closedUnitDisk 1 N)
    (hε : Tendsto ε atTop (nhds 0)) :
    ∀ᶠ N : ℕ in atTop,
      ((Finset.univ.filter (fun i : Fin N =>
        ¬ IsGruberGood (fun x y => ‖x - y‖) (X N).1
          (gruberSpacing Real.pi N) (ε N) i)).card : ℝ) / (N : ℝ) ≥
        (1 / 2 - Real.sqrt 3 / (2 * Real.pi)) / 2 := by
  let c : ℝ := 1 / 2 - Real.sqrt 3 / (2 * Real.pi)
  have hc_pos : 0 < c := sub_pos.mpr sqrt3_div_two_pi_lt_half
  -- Choose `δ > 0` small enough that `(2 √3 / π) * (δ * √3) < c / 4` and `δ < 1 / 4`
  let δ : ℝ := min (1 / 4 : ℝ) (c / 100)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_lt_quarter : δ ≤ 1 / 4 := min_le_left _ _
  have hδ_le_c : δ ≤ c / 100 := min_le_right _ _
  have hr1_pos : 0 < Real.sqrt 3 / 2 - δ := by
    have hsqrt3 : (1 : ℝ) < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    linarith
  have hr1_le_1 : Real.sqrt 3 / 2 - δ ≤ 1 := by
    have hsqrt3 : Real.sqrt 3 ≤ 2 := by
      calc Real.sqrt 3 ≤ Real.sqrt 4 := Real.sqrt_le_sqrt (by norm_num)
        _ = 2 := by norm_num
    linarith
  -- Continuous bump function `φ(y) = max 0 (min 1 ((‖y‖ - (√3/2 - δ)) / δ))`
  let φ : Euc 2 → ℝ := fun y => max 0 (min 1 ((‖y‖ - (Real.sqrt 3 / 2 - δ)) / δ))
  have hφ_cont : Continuous φ :=
    continuous_const.max (continuous_const.min ((continuous_norm.sub continuous_const).div_const δ))
  have hφ_nonneg : ∀ y, 0 ≤ φ y := fun y => le_max_left _ _
  have hφ_le_one : ∀ y, φ y ≤ 1 := fun y => max_le zero_le_one (min_le_left _ _)
  have hφ_one_on : ∀ y, Real.sqrt 3 / 2 ≤ ‖y‖ → φ y = 1 := by
    intro y hy
    have hge : 1 ≤ (‖y‖ - (Real.sqrt 3 / 2 - δ)) / δ := by
      rw [le_div_iff₀ hδ_pos]; linarith
    dsimp [φ]
    rw [min_eq_left hge, max_eq_right zero_le_one]
  have hφ_zero_on : ∀ y, ‖y‖ < Real.sqrt 3 / 2 - δ → φ y = 0 := by
    intro y hy
    have hle : (‖y‖ - (Real.sqrt 3 / 2 - δ)) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ_pos.le
    dsimp [φ]
    rw [min_eq_right (le_trans hle zero_le_one), max_eq_left hle]
  -- Lower bound `∫ y, φ y ∂rieszDiskMeasure ≥ 1 / 2`
  have hφ_int_ge : 1 / 2 ≤ ∫ y, φ y ∂rieszDiskMeasure := by
    let A : Set (Euc 2) := { y : Euc 2 | Real.sqrt 3 / 2 ≤ ‖y‖ ∧ ‖y‖ ≤ 1 }
    have hA_meas : MeasurableSet A :=
      (measurableSet_le measurable_const continuous_norm.measurable).inter
        (measurableSet_le continuous_norm.measurable measurable_const)
    have hφ_int : Integrable φ rieszDiskMeasure :=
      Integrable.of_bound hφ_cont.aestronglyMeasurable 1 (Eventually.of_forall fun y => by
        rw [Real.norm_of_nonneg (hφ_nonneg y)]; exact hφ_le_one y)
    have hind_int : Integrable (A.indicator (fun _ => (1 : ℝ))) rieszDiskMeasure :=
      (integrable_const (1 : ℝ)).indicator hA_meas
    have hind_le : ∀ y, A.indicator (fun _ => (1 : ℝ)) y ≤ φ y := by
      intro y
      by_cases hy : y ∈ A
      · rw [Set.indicator_of_mem hy, hφ_one_on y hy.1]
      · rw [Set.indicator_of_notMem hy]; exact hφ_nonneg y
    have h1 : (∫ y, A.indicator (fun _ => (1 : ℝ)) y ∂rieszDiskMeasure) ≤ ∫ y, φ y ∂rieszDiskMeasure :=
      integral_mono hind_int hφ_int hind_le
    rw [integral_indicator_const _ hA_meas, smul_eq_mul, mul_one, Measure.real,
      rieszDiskMeasure_outerAnnulus] at h1
    exact h1
  -- Weak convergence gives eventually `(#{i | √3/2 - δ ≤ ‖x_i‖} / N) ≥ 1 / 2 - c / 8`
  have hmass_ev : ∀ᶠ N : ℕ in atTop,
      1 / 2 - c / 8 ≤
        ((Finset.univ.filter (fun i : Fin N => Real.sqrt 3 / 2 - δ ≤ ‖(X N).1 i‖)).card : ℝ) / (N : ℝ) := by
    have hconv := coulomb_minimizer_weak_tendsto X hopt φ hφ_cont
    have hev := hconv.eventually (Ioi_mem_nhds (show (1 / 2 - c / 8 : ℝ) < ∫ y, φ y ∂rieszDiskMeasure by linarith))
    filter_upwards [hev, Filter.eventually_ge_atTop 1] with N hN_int hN1
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
    have hsum_le : ∑ i : Fin N, φ ((X N).1 i) ≤
        ((Finset.univ.filter (fun i : Fin N => Real.sqrt 3 / 2 - δ ≤ ‖(X N).1 i‖)).card : ℝ) := by
      calc ∑ i : Fin N, φ ((X N).1 i)
          ≤ ∑ i : Fin N, (if Real.sqrt 3 / 2 - δ ≤ ‖(X N).1 i‖ then (1 : ℝ) else 0) := by
            refine Finset.sum_le_sum fun i _ => ?_
            split_ifs with hi
            · exact hφ_le_one _
            · rw [hφ_zero_on _ (not_le.mp hi)]
        _ = ((Finset.univ.filter (fun i : Fin N => Real.sqrt 3 / 2 - δ ≤ ‖(X N).1 i‖)).card : ℝ) := by
            simp [Finset.sum_boole]
    have hmul : (1 / (N : ℝ)) * ∑ i : Fin N, φ ((X N).1 i) ≤
        ((Finset.univ.filter (fun i : Fin N => Real.sqrt 3 / 2 - δ ≤ ‖(X N).1 i‖)).card : ℝ) / (N : ℝ) := by
      rw [one_div, ← div_eq_inv_mul]
      exact div_le_div_of_nonneg_right hsum_le hNpos.le
    linarith
  -- Packing upper bound on good points in `{ y | √3/2 - δ ≤ ‖y‖ ≤ 1 }`
  have hpack_lim :
      Tendsto
        (fun N : ℕ =>
          let r := (1 - ε N) * gruberSpacing Real.pi N / 2
          ((1 + r) ^ 2 - (Real.sqrt 3 / 2 - δ - r) ^ 2) / ((N : ℝ) * r ^ 2))
        atTop
        (nhds ((1 - (Real.sqrt 3 / 2 - δ) ^ 2) / (Real.pi / (2 * Real.sqrt 3)))) := by
    have hσ_zero : Tendsto (fun N : ℕ => gruberSpacing Real.pi N) atTop (nhds 0) := by
      have h0 : Tendsto (fun N : ℕ => 2 * Real.pi / (Real.sqrt 3 * (N : ℝ))) atTop (nhds 0) := by
        refine tendsto_const_nhds.div_atTop ?_
        exact Tendsto.const_mul_atTop (Real.sqrt_pos.mpr (by norm_num)) tendsto_natCast_atTop_atTop
      have hsq := Real.continuous_sqrt.continuousAt.tendsto.comp h0
      rw [Real.sqrt_zero] at hsq
      exact hsq
    have hr_zero : Tendsto (fun N : ℕ => (1 - ε N) * gruberSpacing Real.pi N / 2) atTop (nhds 0) := by
      have h1 : Tendsto (fun N : ℕ => 1 - ε N) atTop (nhds (1 - 0)) := tendsto_const_nhds.sub hε
      simpa using (h1.mul hσ_zero).div_const 2
    have hnum : Tendsto (fun N : ℕ =>
        let r := (1 - ε N) * gruberSpacing Real.pi N / 2
        (1 + r) ^ 2 - (Real.sqrt 3 / 2 - δ - r) ^ 2)
        atTop (nhds (1 - (Real.sqrt 3 / 2 - δ) ^ 2)) := by
      have h1 := (tendsto_const_nhds (x := (1 : ℝ)).add hr_zero).pow 2
      have h2 := (tendsto_const_nhds (x := Real.sqrt 3 / 2 - δ).sub hr_zero).pow 2
      simpa using h1.sub h2
    have hden : Tendsto (fun N : ℕ =>
        (N : ℝ) * ((1 - ε N) * gruberSpacing Real.pi N / 2) ^ 2)
        atTop (nhds (Real.pi / (2 * Real.sqrt 3))) := by
      have h1 : Tendsto (fun N : ℕ => (1 - ε N) ^ 2 * (Real.pi / (2 * Real.sqrt 3))) atTop
          (nhds (Real.pi / (2 * Real.sqrt 3))) := by
        have := ((tendsto_const_nhds (x := (1 : ℝ)).sub hε).pow 2).mul_const (Real.pi / (2 * Real.sqrt 3))
        simpa using this
      refine h1.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with N hN1
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
      have hsqrt3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      unfold gruberSpacing
      rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]
      field_simp [hNpos.ne', hsqrt3]
    exact hnum.div hden (by positivity)
  have hlim_lt : (1 - (Real.sqrt 3 / 2 - δ) ^ 2) / (Real.pi / (2 * Real.sqrt 3)) <
      Real.sqrt 3 / (2 * Real.pi) + c / 4 := by
    have hsqrt3_sq : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hpi : 3 < Real.pi := Real.pi_gt_three
    have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hsqrt3_le : Real.sqrt 3 ≤ 2 := by
      calc Real.sqrt 3 ≤ Real.sqrt 4 := Real.sqrt_le_sqrt (by norm_num)
        _ = 2 := by norm_num
    have hrew : (1 - (Real.sqrt 3 / 2 - δ) ^ 2) / (Real.pi / (2 * Real.sqrt 3)) -
        Real.sqrt 3 / (2 * Real.pi) =
        (2 * Real.sqrt 3 / Real.pi) * (Real.sqrt 3 * δ - δ ^ 2) := by
      have h1 : 1 - (Real.sqrt 3 / 2 - δ) ^ 2 = 1 / 4 + Real.sqrt 3 * δ - δ ^ 2 := by
        ring_nf; rw [hsqrt3_sq]; ring
      rw [h1]
      field_simp [Real.pi_pos.ne', hsqrt3_pos.ne']
      ring
    have hbound1 : (2 * Real.sqrt 3 / Real.pi) * (Real.sqrt 3 * δ - δ ^ 2) ≤ (2 * 3 / 3) * δ := by
      have hcoef : 2 * Real.sqrt 3 / Real.pi ≤ 2 * Real.sqrt 3 / 3 :=
        div_le_div_of_nonneg_left (by positivity) (by norm_num) hpi.le
      have hfactor : Real.sqrt 3 * δ - δ ^ 2 ≤ Real.sqrt 3 * δ := by nlinarith [sq_nonneg δ]
      calc (2 * Real.sqrt 3 / Real.pi) * (Real.sqrt 3 * δ - δ ^ 2)
          ≤ (2 * Real.sqrt 3 / Real.pi) * (Real.sqrt 3 * δ) :=
            mul_le_mul_of_nonneg_left hfactor (by positivity)
        _ ≤ (2 * Real.sqrt 3 / 3) * (Real.sqrt 3 * δ) :=
            mul_le_mul_of_nonneg_right hcoef (by positivity)
        _ = (2 * (Real.sqrt 3) ^ 2 / 3) * δ := by ring
        _ = (2 * 3 / 3) * δ := by rw [hsqrt3_sq]
    linarith
  have hgood_ev : ∀ᶠ N : ℕ in atTop,
      ((Finset.univ.filter (fun i : Fin N =>
        Real.sqrt 3 / 2 - δ ≤ ‖(X N).1 i‖ ∧
          IsGruberGood (fun x y => ‖x - y‖) (X N).1
            (gruberSpacing Real.pi N) (ε N) i)).card : ℝ) / (N : ℝ) ≤
        Real.sqrt 3 / (2 * Real.pi) + c / 4 := by
    have hε_small : ∀ᶠ N : ℕ in atTop, |ε N| ≤ 1 / 10 := by
      have h := hε.eventually (Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 10))
      filter_upwards [h] with N hN
      simpa [Real.dist_eq] using hN.le
    have hσ_small : ∀ᶠ N : ℕ in atTop, gruberSpacing Real.pi N ≤ Real.sqrt 3 / 2 - δ := by
      have h0 : Tendsto (fun N : ℕ => gruberSpacing Real.pi N) atTop (nhds 0) := by
        have h' : Tendsto (fun N : ℕ => 2 * Real.pi / (Real.sqrt 3 * (N : ℝ))) atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop
            (Tendsto.const_mul_atTop (Real.sqrt_pos.mpr (by norm_num)) tendsto_natCast_atTop_atTop)
        have hsq := Real.continuous_sqrt.continuousAt.tendsto.comp h'
        rw [Real.sqrt_zero] at hsq
        exact hsq
      filter_upwards [h0.eventually (Iio_mem_nhds hr1_pos)] with N hN
      exact hN.le
    have hpack_ev := hpack_lim.eventually (Iio_mem_nhds hlim_lt)
    filter_upwards [hε_small, hσ_small, hpack_ev, Filter.eventually_ge_atTop 2] with
        N hεN hσ_le hpack_N hN2
    have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
    have hσ_pos : 0 < gruberSpacing Real.pi N := by
      unfold gruberSpacing; exact Real.sqrt_pos.mpr (by positivity)
    have hε_ge : -(1 / 10 : ℝ) ≤ ε N := (abs_le.mp hεN).1
    have hε_le : ε N ≤ 1 / 10 := (abs_le.mp hεN).2
    let r : ℝ := (1 - ε N) * gruberSpacing Real.pi N / 2
    have hr_pos : 0 < r := by dsimp [r]; nlinarith
    have hr_le : r ≤ Real.sqrt 3 / 2 - δ := by
      have h1 : (1 - ε N) / 2 ≤ 1 := by linarith
      dsimp [r]; nlinarith
    let S := Finset.univ.filter (fun i : Fin N =>
      Real.sqrt 3 / 2 - δ ≤ ‖(X N).1 i‖ ∧
        IsGruberGood (fun x y => ‖x - y‖) (X N).1 (gruberSpacing Real.pi N) (ε N) i)
    have hmem : ∀ i ∈ S, Real.sqrt 3 / 2 - δ ≤ ‖(X N).1 i‖ ∧ ‖(X N).1 i‖ ≤ 1 := by
      intro i hi
      refine ⟨(Finset.mem_filter.mp hi).2.1, ?_⟩
      simpa [closedUnitDisk, Metric.mem_closedBall, dist_zero_right] using (X N).2.1 i
    have hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → 2 * r ≤ ‖(X N).1 i - (X N).1 j‖ := by
      intro i hi j _ hij
      have hgood := (Finset.mem_filter.mp hi).2.2
      have hs := gruber_good_sep hgood hσ_pos hε_ge hij.symm
      dsimp [r]; linarith
    have hpack := card_separated_in_annulus_le S hr_pos hr_le hr1_le_1 hmem hsep
    have hdiv : (S.card : ℝ) / (N : ℝ) ≤
        ((1 + r) ^ 2 - (Real.sqrt 3 / 2 - δ - r) ^ 2) / ((N : ℝ) * r ^ 2) := by
      rw [div_le_div_iff₀ hNpos (by positivity)]
      nlinarith
    exact le_trans hdiv hpack_N.le
  -- Combine annulus mass lower bound and good-point packing upper bound
  filter_upwards [hmass_ev, hgood_ev, Filter.eventually_ge_atTop 1] with N hmass hgood hN1
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  let Aset := Finset.univ.filter (fun i : Fin N => Real.sqrt 3 / 2 - δ ≤ ‖(X N).1 i‖)
  let Gset := Finset.univ.filter (fun i : Fin N =>
    Real.sqrt 3 / 2 - δ ≤ ‖(X N).1 i‖ ∧
      IsGruberGood (fun x y => ‖x - y‖) (X N).1 (gruberSpacing Real.pi N) (ε N) i)
  let Bset := Finset.univ.filter (fun i : Fin N =>
    ¬ IsGruberGood (fun x y => ‖x - y‖) (X N).1 (gruberSpacing Real.pi N) (ε N) i)
  have hcard_le : Aset.card ≤ Gset.card + Bset.card := by
    have hsub : Aset ⊆ Gset ∪ Bset := by
      intro i hi
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      by_cases hg : IsGruberGood (fun x y => ‖x - y‖) (X N).1 (gruberSpacing Real.pi N) (ε N) i
      · exact Or.inl ⟨Finset.mem_univ i, (Finset.mem_filter.mp hi).2, hg⟩
      · exact Or.inr ⟨Finset.mem_univ i, hg⟩
    exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le Gset Bset)
  have hcard_real : (Aset.card : ℝ) / (N : ℝ) ≤ (Gset.card : ℝ) / (N : ℝ) + (Bset.card : ℝ) / (N : ℝ) := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hcard_le) hNpos.le
  dsimp only [c] at hmass hgood hc_pos ⊢
  linarith

/-! ### Main Theorem (Target 10) -/

/-- Target 10 (Proposition 1.4 and Proposition 7.1, eqs. (7.1)--(7.4), 100% unconditional):
Refutation of Gruber's (2000, §7.2) closed-disk equilibrium-configuration conjecture on
`D = { x ∈ ℝ^2 : ‖x‖ ≤ 1 }` with spacing `σ_N = √(2π / (√3 N))`. -/
theorem t10_disk_counterexamples_gruber_refutation :
    (∀ (N : ℕ) (X : Config closedUnitDisk N), 2 ≤ N →
      logEnergy X.1 = optLogEnergy closedUnitDisk N →
      ∀ i : Fin N, ‖X.1 i‖ = 1) ∧
    (∀ (X : ∀ N : ℕ, Config closedUnitDisk N) (ε : ℕ → ℝ),
      (∀ N : ℕ, 2 ≤ N → logEnergy (X N).1 = optLogEnergy closedUnitDisk N) →
      Tendsto ε atTop (nhds 0) →
      Tendsto
        (fun N : ℕ =>
          ((Finset.univ.filter (fun i : Fin N =>
            IsGruberGood (fun x y => ‖x - y‖) (X N).1
              (gruberSpacing Real.pi N) (ε N) i)).card : ℝ) / (N : ℝ))
        atTop (nhds 0)) ∧
    (rieszDiskMeasure closedUnitDisk = 1 ∧
      rieszDiskMeasure closedUnitDiskᶜ = 0 ∧
      (∀ x ∈ closedUnitDisk, ∫ y, ‖x - y‖⁻¹ ∂rieszDiskMeasure = Real.pi / 2) ∧
      (∀ μ : Measure (Euc 2), IsProbabilityMeasure μ → NullSingletonClass μ → μ closedUnitDiskᶜ = 0 →
        Integrable (Function.uncurry fun x y : Euc 2 => ‖x - y‖⁻¹) (μ.prod μ) →
        Real.pi / 2 ≤ coulombEnergy2D μ ∧
          (coulombEnergy2D μ = Real.pi / 2 ↔ μ = rieszDiskMeasure)) ∧
      (rieszDiskMeasure { y : Euc 2 | Real.sqrt 3 / 2 ≤ ‖y‖ ∧ ‖y‖ ≤ 1 }).toReal = 1 / 2 ∧
      Real.sqrt 3 / (2 * Real.pi) < 1 / 2) ∧
    (∀ (X : ∀ N : ℕ, Config closedUnitDisk N) (ε : ℕ → ℝ),
      (∀ N : ℕ, 2 ≤ N → rieszEnergy 1 (X N).1 = optRieszEnergy closedUnitDisk 1 N) →
      Tendsto ε atTop (nhds 0) →
      (∀ f : Euc 2 → ℝ, Continuous f →
        Tendsto
          (fun N : ℕ => (1 / (N : ℝ)) * ∑ i : Fin N, f ((X N).1 i))
          atTop (nhds (∫ y, f y ∂rieszDiskMeasure))) ∧
      ∀ᶠ N : ℕ in atTop,
        ((Finset.univ.filter (fun i : Fin N =>
          ¬ IsGruberGood (fun x y => ‖x - y‖) (X N).1
            (gruberSpacing Real.pi N) (ε N) i)).card : ℝ) / (N : ℝ) ≥
          (1 / 2 - Real.sqrt 3 / (2 * Real.pi)) / 2) :=
  ⟨fun _ X hN hopt i => log_minimizer_on_unit_circle hN X hopt i,
   fun X ε hopt hε => log_minimizer_gruber_good_tendsto_zero X ε hopt hε,
   ⟨rieszDiskMeasure_closedUnitDisk,
    rieszDiskMeasure_compl,
    fun _ hx => rieszDiskMeasure_potential hx,
    rieszDiskMeasure_coulomb_unique,
    rieszDiskMeasure_outerAnnulus,
    sqrt3_div_two_pi_lt_half⟩,
   fun X ε hopt hε =>
    ⟨coulomb_minimizer_weak_tendsto X hopt,
     coulomb_minimizer_gruber_fail_fraction X ε hopt hε⟩⟩

end SphericalCrystallization
