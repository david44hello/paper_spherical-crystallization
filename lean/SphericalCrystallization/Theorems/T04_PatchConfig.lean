-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SphericalCrystallization.Core.Basic
public import SphericalCrystallization.Theorems.T01_RowIntegralBochner
public import SphericalCrystallization.Theorems.T02_MellinEpstein
public import SphericalCrystallization.Theorems.T03_Periodization
public import SphericalCrystallization.Theorems.T04_PatchRecovery

@[expose] public section

namespace SphericalCrystallization

open scoped BigOperators Topology ENNReal Matrix Classical Pointwise
open MeasureTheory Filter

/-- Helper: a closed coordinate box `{ w : Euc d | ∀ r, |w r| ≤ a }` is compact. -/
private lemma isCompact_coordBox {d : ℕ} (a : ℝ) :
    IsCompact { w : Euc d | ∀ r : Fin d, |w r| ≤ a } := by
  have heq : { w : Euc d | ∀ r : Fin d, |w r| ≤ a } =
      (EuclideanSpace.equiv (Fin d) ℝ) ⁻¹' Set.pi Set.univ (fun _ : Fin d => Set.Icc (-a) a) := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_pi, Set.mem_univ, Set.mem_Icc,
      forall_true_left, abs_le]
    rfl
  rw [heq]
  have hpi : IsCompact (Set.pi Set.univ (fun _ : Fin d => Set.Icc (-a) a)) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  exact (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph.isCompact_preimage.mpr hpi

/-- Helper: boundary crossing for a closed coordinate box `{ w | ∀ r, |w r| ≤ a }`:
if `w` is inside and `w'` is outside, some convex combination lies in `frontier`. -/
private lemma exists_segment_mem_frontier_coordBox {d : ℕ} {a : ℝ}
    {w w' : Euc d} (hw : ∀ r : Fin d, |w r| ≤ a) (hw' : ¬ ∀ r : Fin d, |w' r| ≤ a) :
    ∃ s ∈ Set.Icc (0 : ℝ) 1,
      ((1 - s) • w + s • w') ∈ frontier { u : Euc d | ∀ r : Fin d, |u r| ≤ a } := by
  let B : Set (Euc d) := { u : Euc d | ∀ r : Fin d, |u r| ≤ a }
  let γ : ℝ → Euc d := fun s => (1 - s) • w + s • w'
  have hγ_cont : Continuous γ := by dsimp only [γ]; fun_prop
  let S : Set ℝ := { s : ℝ | γ s ∈ B }
  have h0 : (0 : ℝ) ∈ S := by simpa [S, γ, B] using hw
  have h1 : (1 : ℝ) ∉ S := by simpa [S, γ, B] using hw'
  obtain ⟨s, hsI, hs1, hs2⟩ := exists_mem_closure_inter_closure_diff_Icc h0 h1
  refine ⟨s, hsI, ?_, ?_⟩
  · have hsub : γ '' (S ∩ Set.Icc (0 : ℝ) 1) ⊆ B := by
      rintro _ ⟨t, ⟨htS, _⟩, rfl⟩; exact htS
    exact closure_mono hsub (image_closure_subset_closure_image hγ_cont ⟨s, hs1, rfl⟩)
  · have hsub : γ '' (Set.Icc (0 : ℝ) 1 \ S) ⊆ Bᶜ := by
      rintro _ ⟨t, ⟨_, htS⟩, rfl⟩; exact htS
    have hcl : γ s ∈ closure Bᶜ :=
      closure_mono hsub (image_closure_subset_closure_image hγ_cont ⟨s, hs2, rfl⟩)
    rw [closure_compl] at hcl
    exact hcl

/-- Helper: image of closure under a `ContinuousOn` map on a closed set. -/
private lemma mem_closure_image_of_continuousOn {α β : Type*} [PseudoMetricSpace α]
    [PseudoMetricSpace β] {f : α → β} {K A : Set α} {x : α}
    (hf : ContinuousOn f K) (hAK : A ⊆ K) (hxK : x ∈ K) (hx : x ∈ closure A) :
    f x ∈ closure (f '' A) := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hcont : ContinuousWithinAt f K x := hf x hxK
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp hcont ε hε
  obtain ⟨y, hyA, hy_dist⟩ := Metric.mem_closure_iff.mp hx δ hδ_pos
  exact ⟨f y, ⟨y, hyA, rfl⟩, by rw [dist_comm]; exact hδ (hAK hyA) (by rwa [dist_comm])⟩

/-- Helper: volume of a scaled fundamental lattice cell `(fun w => R • w) ⁻¹' unitLatticeCell Λ v`
equals `ENNReal.ofReal ((R ^ d)⁻¹)`. -/
private lemma volume_scaled_unitLatticeCell {d : ℕ} (Λ : UnitLattice d) {R : ℝ} (hR : 0 < R)
    (v : Fin d → ℤ) :
    volume ((fun w : Euc d => R • w) ⁻¹' unitLatticeCell Λ v) =
      ENNReal.ofReal ((R ^ d)⁻¹) := by
  have heq : (fun w : Euc d => R • w) ⁻¹' unitLatticeCell Λ v =
      (R⁻¹ : ℝ) • unitLatticeCell Λ v := by
    ext w
    rw [Set.mem_preimage, Set.mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero hR.ne'), inv_inv]
  rw [heq, Measure.addHaar_smul volume (R⁻¹ : ℝ) (unitLatticeCell Λ v),
    unitLatticeCell_volume Λ v, mul_one]
  have hfin : Module.finrank ℝ (Euc d) = d := by simp [Euc]
  rw [hfin, abs_of_pos (pow_pos (inv_pos.mpr hR) d), inv_pow]

/-- Lemma 4.2(1): given a `c₀`-separated `N`-point configuration `x` on `M` with `n₀ ≤ N`
retained equal-volume cells `E_α` of rescaled diameter `≤ 2 ρ` around `x_α` and omitted
measure `(M_omit).toReal ≤ C_omit * M.vol / R`, we get the uniform small-`t` bound eq. (4.4). -/
private lemma patch_recovery_small_t_bound {d m N n₀ : ℕ} (M : HomogeneousManifold d m)
    (hN : 2 ≤ N) (hn₀ : n₀ ≤ N)
    {_c₀ ρ C₀ C' C_omit : ℝ}
    (hρ_pos : 0 < ρ) (_hC₀_pos : 0 < C₀) (hC'_pos : 0 < C') (hC_omit_pos : 0 < C_omit)
    (hB_bound : ∀ t : ℝ, 0 < t → gaussB M.volMeasure M.basePoint M.vol d N t ≤
      C₀ * min (N : ℝ) (t ^ (-(d : ℝ) / 2)))
    (x : Fin N → Euc m) (hx_mem : ∀ i, x i ∈ M.carrier)
    (hrow_small : ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ i : Fin N,
      (∑ j : Fin N, Real.exp (-Real.pi * t * (microScale M.vol d N * ‖x i - x j‖) ^ 2)) ≤
        C' * min (N : ℝ) (t ^ (-(d : ℝ) / 2)))
    (E : Fin n₀ → Set (Euc m))
    (hE_meas : ∀ α, MeasurableSet (E α))
    (hE_subM : ∀ α, E α ⊆ M.carrier)
    (hE_disj : Pairwise (fun α β => Disjoint (E α) (E β)))
    (hE_vol : ∀ α, M.volMeasure (E α) = ENNReal.ofReal (M.vol / (N : ℝ)))
    (hE_diam : ∀ α, ∀ y ∈ E α, microScale M.vol d N * ‖y - x ⟨α.1, by omega⟩‖ ≤ 2 * ρ)
    (hM_omit_le : (M.volMeasure (M.carrier \ ⋃ α : Fin n₀, E α)).toReal ≤
      C_omit * M.vol / microScale M.vol d N)
    (hmN_le : ((N - n₀ : ℕ) : ℝ) ≤ C_omit * ((N : ℝ) / microScale M.vol d N))
    {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    let D_cell : ℝ := 2 * ρ
    let C_hess : ℝ := 10 * Real.pi * D_cell ^ 2 * Real.exp (2 * Real.pi * D_cell ^ 2)
    let C_ret : ℝ := 2 * C_hess * C' * (4 : ℝ) ^ ((d : ℝ) / 2)
    gaussD M.volMeasure M.basePoint M.vol d x t ≤
      C_ret * t ^ (1 - (d : ℝ) / 2) +
      (4 * (C' + C₀) * C_omit / microScale M.vol d N) * min (N : ℝ) (t ^ (-(d : ℝ) / 2)) := by
  intro D_cell C_hess C_ret
  let R : ℝ := microScale M.vol d N
  have hR_pos : 0 < R := microScale_pos M.vol_pos (by omega)
  have hN_posR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have : IsFiniteMeasure M.volMeasure := M.isFiniteMeasure
  have hdec := gaussD_bochner_cell_decomp M (by omega : 1 ≤ N) hn₀ ht0 x hx_mem
    E hE_meas hE_subM hE_disj hE_vol
  let M_omit : Set (Euc m) := M.carrier \ ⋃ α : Fin n₀, E α
  let G : Euc m → Euc m → ℝ := fun a b => Real.exp (-Real.pi * t * (R * ‖a - b‖) ^ 2)
  -- Term 1: retained double-difference bound via mixed Hessian + small-`t` row bound at `t / 4`
  have hTerm1 :
      (2 / (N : ℝ)) *
        ∑ α : Fin n₀, ∑ β : Fin n₀,
          ((N : ℝ) / M.vol) ^ 2 *
            ∫ w in E α, ∫ z in E β,
              (G (x ⟨α.1, by omega⟩) (x ⟨β.1, by omega⟩) -
               G (x ⟨α.1, by omega⟩) z -
               G w (x ⟨β.1, by omega⟩) +
               G w z) ∂M.volMeasure ∂M.volMeasure ≤
        C_ret * t ^ (1 - (d : ℝ) / 2) := by
    have hpair_le : ∀ α β : Fin n₀,
        ((N : ℝ) / M.vol) ^ 2 *
          ∫ w in E α, ∫ z in E β,
            (G (x ⟨α.1, by omega⟩) (x ⟨β.1, by omega⟩) -
             G (x ⟨α.1, by omega⟩) z -
             G w (x ⟨β.1, by omega⟩) +
             G w z) ∂M.volMeasure ∂M.volMeasure ≤
          C_hess * t * Real.exp (-Real.pi * (t / 4) * (R * ‖x ⟨α.1, by omega⟩ - x ⟨β.1, by omega⟩‖) ^ 2) := by
      intro α β
      let B_ab : ℝ := C_hess * t *
        Real.exp (-Real.pi * (t / 4) * (R * ‖x ⟨α.1, by omega⟩ - x ⟨β.1, by omega⟩‖) ^ 2)
      have hpt : ∀ w ∈ E α, ∀ z ∈ E β,
          ‖G (x ⟨α.1, by omega⟩) (x ⟨β.1, by omega⟩) - G (x ⟨α.1, by omega⟩) z -
           G w (x ⟨β.1, by omega⟩) + G w z‖ ≤ B_ab := by
        intro w hw z hz
        rw [Real.norm_eq_abs]
        have hG_sc : ∀ a b : Euc m, G a b = Real.exp (-Real.pi * t * ‖R • a - R • b‖ ^ 2) := by
          intro a b; dsimp only [G]; rw [← smul_sub, norm_smul, Real.norm_of_nonneg hR_pos.le]
        simp_rw [hG_sc]
        have hw_d : ‖R • w - R • x ⟨α.1, by omega⟩‖ ≤ D_cell := by
          rw [← smul_sub, norm_smul, Real.norm_of_nonneg hR_pos.le]
          exact hE_diam α w hw
        have hz_d : ‖R • z - R • x ⟨β.1, by omega⟩‖ ≤ D_cell := by
          rw [← smul_sub, norm_smul, Real.norm_of_nonneg hR_pos.le]
          exact hE_diam β z hz
        have hmh := mixed_hessian_double_diff_bound ht0 ht1 (by positivity : 0 ≤ D_cell) hw_d hz_d
        have hnorm_ab : ‖R • x ⟨α.1, by omega⟩ - R • x ⟨β.1, by omega⟩‖ =
            R * ‖x ⟨α.1, by omega⟩ - x ⟨β.1, by omega⟩‖ := by
          rw [← smul_sub, norm_smul, Real.norm_of_nonneg hR_pos.le]
        dsimp only [B_ab]
        rw [← hnorm_ab]
        exact hmh
      have hE_real : ∀ γ : Fin n₀, M.volMeasure.real (E γ) = M.vol / (N : ℝ) := fun γ => by
        rw [Measure.real_def, hE_vol γ, ENNReal.toReal_ofReal (div_nonneg M.vol_pos.le hN_posR.le)]
      have hinner_norm : ∀ w ∈ E α,
          ‖∫ z in E β, (G (x ⟨α.1, by omega⟩) (x ⟨β.1, by omega⟩) - G (x ⟨α.1, by omega⟩) z -
            G w (x ⟨β.1, by omega⟩) + G w z) ∂M.volMeasure‖ ≤
          B_ab * (M.vol / (N : ℝ)) := by
        intro w hw
        calc ‖∫ z in E β, _ ∂M.volMeasure‖
            ≤ B_ab * M.volMeasure.real (E β) :=
              norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _) (fun z hz => hpt w hw z hz)
          _ = B_ab * (M.vol / (N : ℝ)) := by rw [hE_real β]
      have houter_le :
          (∫ w in E α, ∫ z in E β,
            (G (x ⟨α.1, by omega⟩) (x ⟨β.1, by omega⟩) - G (x ⟨α.1, by omega⟩) z -
             G w (x ⟨β.1, by omega⟩) + G w z) ∂M.volMeasure ∂M.volMeasure) ≤
          B_ab * (M.vol / (N : ℝ)) ^ 2 := by
        calc ∫ w in E α, _ ∂M.volMeasure
            ≤ ‖∫ w in E α, _ ∂M.volMeasure‖ := le_abs_self _
          _ ≤ (B_ab * (M.vol / (N : ℝ))) * M.volMeasure.real (E α) :=
              norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _) hinner_norm
          _ = B_ab * (M.vol / (N : ℝ)) ^ 2 := by rw [hE_real α]; ring
      calc ((N : ℝ) / M.vol) ^ 2 * ∫ w in E α, _ ∂M.volMeasure
          ≤ ((N : ℝ) / M.vol) ^ 2 * (B_ab * (M.vol / (N : ℝ)) ^ 2) := by gcongr
        _ = B_ab := by field_simp [M.vol_pos.ne', hN_posR.ne']
    have hsum_β : ∀ α : Fin n₀,
        (∑ β : Fin n₀, Real.exp (-Real.pi * (t / 4) * (R * ‖x ⟨α.1, by omega⟩ - x ⟨β.1, by omega⟩‖) ^ 2)) ≤
          C' * (t / 4) ^ (-(d : ℝ) / 2) := by
      intro α
      let f_emb : Fin n₀ ↪ Fin N :=
        ⟨fun β => ⟨β.1, by omega⟩, fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
      have hle_all :
          (∑ β : Fin n₀, Real.exp (-Real.pi * (t / 4) * (R * ‖x ⟨α.1, by omega⟩ - x ⟨β.1, by omega⟩‖) ^ 2)) ≤
          ∑ j : Fin N, Real.exp (-Real.pi * (t / 4) * (R * ‖x ⟨α.1, by omega⟩ - x j‖) ^ 2) := by
        have h1 : (∑ β : Fin n₀, Real.exp (-Real.pi * (t / 4) * (R * ‖x ⟨α.1, by omega⟩ - x ⟨β.1, by omega⟩‖) ^ 2)) =
            ∑ j ∈ Finset.univ.map f_emb, Real.exp (-Real.pi * (t / 4) * (R * ‖x ⟨α.1, by omega⟩ - x j‖) ^ 2) := by
          rw [Finset.sum_map]; rfl
        rw [h1]
        exact Finset.sum_le_univ_sum_of_nonneg fun _ => (Real.exp_pos _).le
      exact le_trans hle_all (le_trans
        (hrow_small (t / 4) (by linarith) (by linarith) ⟨α.1, by omega⟩)
        (mul_le_mul_of_nonneg_left (min_le_right _ _) hC'_pos.le))
    have hpow4 : t * (t / 4) ^ (-(d : ℝ) / 2) = (4 : ℝ) ^ ((d : ℝ) / 2) * t ^ (1 - (d : ℝ) / 2) := by
      rw [Real.div_rpow ht0.le (by norm_num : (0 : ℝ) ≤ 4),
        show -(d : ℝ) / 2 = -((d : ℝ) / 2) by ring,
        Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4), div_inv_eq_mul]
      have h1 : t * t ^ (-((d : ℝ) / 2)) = t ^ (1 - (d : ℝ) / 2) := by
        calc t * t ^ (-((d : ℝ) / 2)) = t ^ (1 : ℝ) * t ^ (-((d : ℝ) / 2)) := by rw [Real.rpow_one]
          _ = t ^ (1 - (d : ℝ) / 2) := by rw [← Real.rpow_add ht0, sub_eq_add_neg]
      calc t * (t ^ (-((d : ℝ) / 2)) * (4 : ℝ) ^ ((d : ℝ) / 2))
          = (4 : ℝ) ^ ((d : ℝ) / 2) * (t * t ^ (-((d : ℝ) / 2))) := by ring
        _ = (4 : ℝ) ^ ((d : ℝ) / 2) * t ^ (1 - (d : ℝ) / 2) := by rw [h1]
    have hn₀_leR : (n₀ : ℝ) ≤ (N : ℝ) := by exact_mod_cast hn₀
    calc (2 / (N : ℝ)) * ∑ α : Fin n₀, ∑ β : Fin n₀, _
        ≤ (2 / (N : ℝ)) * ∑ α : Fin n₀, ∑ β : Fin n₀,
            (C_hess * t * Real.exp (-Real.pi * (t / 4) * (R * ‖x ⟨α.1, by omega⟩ - x ⟨β.1, by omega⟩‖) ^ 2)) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun α _ => Finset.sum_le_sum fun β _ => hpair_le α β) (by positivity)
      _ = (2 / (N : ℝ)) * ∑ α : Fin n₀, (C_hess * t *
            ∑ β : Fin n₀, Real.exp (-Real.pi * (t / 4) * (R * ‖x ⟨α.1, by omega⟩ - x ⟨β.1, by omega⟩‖) ^ 2)) := by
          congr 1; refine Finset.sum_congr rfl fun α _ => (Finset.mul_sum _ _ _).symm
      _ ≤ (2 / (N : ℝ)) * ∑ _α : Fin n₀, (C_hess * t * (C' * (t / 4) ^ (-(d : ℝ) / 2))) := by
          gcongr; exact hsum_β _
      _ = (2 * ((n₀ : ℝ) / (N : ℝ))) * (C_hess * C' * (t * (t / 4) ^ (-(d : ℝ) / 2))) := by
          simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring
      _ ≤ 2 * (C_hess * C' * (t * (t / 4) ^ (-(d : ℝ) / 2))) := by
          have hratio : (n₀ : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hN_posR).mpr hn₀_leR
          have hnn : 0 ≤ C_hess * C' * (t * (t / 4) ^ (-(d : ℝ) / 2)) := by positivity
          nlinarith
      _ = C_ret * t ^ (1 - (d : ℝ) / 2) := by rw [hpow4]; dsimp only [C_ret]; ring
  -- Term 2: greedy points `S_add`
  let S_add : Finset (Fin N) := Finset.univ.filter (fun i : Fin N => n₀ ≤ i.1)
  have hS_add_card : S_add.card = N - n₀ := by
    let f_emb : Fin n₀ ↪ Fin N :=
      ⟨fun α => ⟨α.1, by omega⟩, fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
    have hcompl : (Finset.univ.filter (fun i : Fin N => i.1 < n₀)).card = n₀ := by
      have heq : Finset.univ.filter (fun i : Fin N => i.1 < n₀) = Finset.univ.map f_emb := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, f_emb]
        exact ⟨fun h => ⟨⟨i.1, h⟩, Fin.ext rfl⟩, fun ⟨α, hα⟩ => by rw [← hα]; exact α.2⟩
      rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    have hdisj : Disjoint (Finset.univ.filter (fun i : Fin N => i.1 < n₀)) S_add := by
      rw [Finset.disjoint_filter]; intro i _ h1 h2; omega
    have hun : Finset.univ.filter (fun i : Fin N => i.1 < n₀) ∪ S_add = Finset.univ := by
      ext i; simp only [S_add, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; omega
    have hsum := Finset.card_union_of_disjoint hdisj
    rw [hun, Finset.card_univ, Fintype.card_fin, hcompl] at hsum
    omega
  have hTerm2 :
      (4 / (N : ℝ)) * ∑ i ∈ S_add, ∑ j ∈ S_add, G (x i) (x j) ≤
        (4 * C' * C_omit / R) * min (N : ℝ) (t ^ (-(d : ℝ) / 2)) := by
    have hrow : ∀ i ∈ S_add, (∑ j ∈ S_add, G (x i) (x j)) ≤
        C' * min (N : ℝ) (t ^ (-(d : ℝ) / 2)) := fun i _ =>
      le_trans (Finset.sum_le_univ_sum_of_nonneg fun _ => (Real.exp_pos _).le)
        (hrow_small t ht0 ht1 i)
    calc (4 / (N : ℝ)) * ∑ i ∈ S_add, ∑ j ∈ S_add, G (x i) (x j)
        ≤ (4 / (N : ℝ)) * ∑ _i ∈ S_add, (C' * min (N : ℝ) (t ^ (-(d : ℝ) / 2))) := by
          gcongr; exact hrow _ ‹_›
      _ = 4 * ((S_add.card : ℝ) / (N : ℝ)) * (C' * min (N : ℝ) (t ^ (-(d : ℝ) / 2))) := by
          simp [Finset.sum_const]; ring
      _ ≤ 4 * (C_omit / R) * (C' * min (N : ℝ) (t ^ (-(d : ℝ) / 2))) := by
          rw [hS_add_card]
          have hr : ((N - n₀ : ℕ) : ℝ) / (N : ℝ) ≤ C_omit / R := by
            rw [div_le_iff₀ hN_posR]
            have : C_omit / R * (N : ℝ) = C_omit * ((N : ℝ) / R) := by ring
            linarith
          have hnn : 0 ≤ C' * min (N : ℝ) (t ^ (-(d : ℝ) / 2)) :=
            mul_nonneg hC'_pos.le (le_min hN_posR.le (Real.rpow_nonneg ht0.le _))
          gcongr
      _ = (4 * C' * C_omit / R) * min (N : ℝ) (t ^ (-(d : ℝ) / 2)) := by ring
  -- Term 3: omitted volume `M_omit`
  have hTerm3 :
      (4 / (N : ℝ)) * ((N : ℝ) / M.vol) ^ 2 *
        ∫ w in M_omit, ∫ z in M_omit, G w z ∂M.volMeasure ∂M.volMeasure ≤
        (4 * C₀ * C_omit / R) * min (N : ℝ) (t ^ (-(d : ℝ) / 2)) := by
    have hG_le1 : ∀ w z : Euc m, G w z ≤ 1 := fun w z =>
      Real.exp_le_one_iff.mpr (by
        have h1 : 0 ≤ Real.pi * t * (R * ‖w - z‖) ^ 2 := by positivity
        have h2 : -Real.pi * t * (R * ‖w - z‖) ^ 2 = -(Real.pi * t * (R * ‖w - z‖) ^ 2) := by ring
        linarith)
    have hinner : ∀ w ∈ M_omit,
        (∫ z in M_omit, G w z ∂M.volMeasure) ≤ rowIntegral M.volMeasure M.basePoint (R ^ 2 * t) := by
      intro w hw
      have hG_int : Integrable (fun z => G w z) M.volMeasure := by
        refine (integrable_exp_volMeasure M w (by positivity : 0 ≤ R ^ 2 * t)).congr
          (Eventually.of_forall fun z => ?_)
        dsimp only [G]; congr 1; ring
      have hle := setIntegral_le_integral (s := M_omit) hG_int
        (Eventually.of_forall fun _ => (Real.exp_pos _).le)
      have heq : (∫ z, G w z ∂M.volMeasure) = rowIntegral M.volMeasure M.basePoint (R ^ 2 * t) := by
        rw [← rowIntegral_eq_basePoint M hw.1 (R ^ 2 * t)]
        dsimp only [rowIntegral, G]
        congr 1; ext z; congr 1; ring
      linarith
    have hM_omit_meas : MeasurableSet M_omit :=
      M.isCompact.isClosed.measurableSet.diff (MeasurableSet.iUnion hE_meas)
    have houter_int : IntegrableOn (fun w => ∫ z in M_omit, G w z ∂M.volMeasure) M_omit M.volMeasure := by
      have hcont : Continuous (fun w => ∫ z in M_omit, G w z ∂M.volMeasure) := by
        refine continuous_of_dominated (bound := fun _ => (1 : ℝ)) ?_ ?_
          (integrableOn_const (hs := measure_ne_top _ _))
          (Eventually.of_forall fun z => by dsimp only [G]; fun_prop)
        · intro w
          exact ((integrable_exp_volMeasure M w (by positivity : 0 ≤ R ^ 2 * t)).congr
            (Eventually.of_forall fun z => by dsimp only [G]; congr 1; ring)).integrableOn.aestronglyMeasurable
        · intro w; exact Eventually.of_forall fun z => by
            rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact hG_le1 w z
      exact (Integrable.mono' (integrable_const M.vol) hcont.aestronglyMeasurable
        (Eventually.of_forall fun w => by
          calc ‖∫ z in M_omit, G w z ∂M.volMeasure‖
              ≤ 1 * M.volMeasure.real M_omit :=
                norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _) fun z _ => by
                  rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact hG_le1 w z
            _ ≤ M.volMeasure.real Set.univ := by rw [one_mul]; exact measureReal_mono (Set.subset_univ _)
            _ = M.vol := by rw [Measure.real_def, volMeasure_univ_eq M, ENNReal.toReal_ofReal M.vol_pos.le])).integrableOn
    have hdouble_le :
        (∫ w in M_omit, ∫ z in M_omit, G w z ∂M.volMeasure ∂M.volMeasure) ≤
          (M.volMeasure M_omit).toReal * rowIntegral M.volMeasure M.basePoint (R ^ 2 * t) := by
      calc ∫ w in M_omit, ∫ z in M_omit, G w z ∂M.volMeasure ∂M.volMeasure
          ≤ ∫ _w in M_omit, rowIntegral M.volMeasure M.basePoint (R ^ 2 * t) ∂M.volMeasure :=
            setIntegral_mono_on houter_int (integrableOn_const (hs := measure_ne_top _ _)) hM_omit_meas hinner
        _ = (M.volMeasure M_omit).toReal * rowIntegral M.volMeasure M.basePoint (R ^ 2 * t) := by
            rw [setIntegral_const, smul_eq_mul, Measure.real_def]
    have hB := hB_bound t ht0
    have hB_eq : ((N : ℝ) / M.vol) * rowIntegral M.volMeasure M.basePoint (R ^ 2 * t) =
        gaussB M.volMeasure M.basePoint M.vol d N t := rfl
    have hrow_nn : 0 ≤ rowIntegral M.volMeasure M.basePoint (R ^ 2 * t) :=
      integral_nonneg fun _ => (Real.exp_pos _).le
    calc (4 / (N : ℝ)) * ((N : ℝ) / M.vol) ^ 2 *
          ∫ w in M_omit, ∫ z in M_omit, G w z ∂M.volMeasure ∂M.volMeasure
        ≤ (4 / (N : ℝ)) * ((N : ℝ) / M.vol) ^ 2 *
            ((M.volMeasure M_omit).toReal * rowIntegral M.volMeasure M.basePoint (R ^ 2 * t)) := by
          gcongr
      _ = 4 * ((M.volMeasure M_omit).toReal / M.vol) * gaussB M.volMeasure M.basePoint M.vol d N t := by
          rw [← hB_eq]; field_simp [hN_posR.ne', M.vol_pos.ne']
      _ ≤ 4 * (C_omit / R) * (C₀ * min (N : ℝ) (t ^ (-(d : ℝ) / 2))) := by
          have h1 : (M.volMeasure M_omit).toReal / M.vol ≤ C_omit / R := by
            rw [div_le_iff₀ M.vol_pos]
            have : C_omit / R * M.vol = C_omit * M.vol / R := by ring
            linarith [hM_omit_le]
          have hB_nn : 0 ≤ gaussB M.volMeasure M.basePoint M.vol d N t := by
            dsimp only [gaussB]; exact mul_nonneg (div_nonneg hN_posR.le M.vol_pos.le) hrow_nn
          have h4_nn : 0 ≤ 4 * (C_omit / R) := mul_nonneg (by norm_num) (div_nonneg hC_omit_pos.le hR_pos.le)
          exact mul_le_mul (by gcongr) hB hB_nn h4_nn
      _ = (4 * C₀ * C_omit / R) * min (N : ℝ) (t ^ (-(d : ℝ) / 2)) := by ring
  have hC4_eq : (4 * C' * C_omit / R) * min (N : ℝ) (t ^ (-(d : ℝ) / 2)) +
      (4 * C₀ * C_omit / R) * min (N : ℝ) (t ^ (-(d : ℝ) / 2)) =
      (4 * (C' + C₀) * C_omit / R) * min (N : ℝ) (t ^ (-(d : ℝ) / 2)) := by ring
  linarith [hdec, hTerm1, hTerm2, hTerm3]

/-- Single-`N` construction of the separated patch-lattice recovery configuration (Lemma 4.1). -/
private lemma patch_recovery_build_N {d m N : ℕ} (M : HomogeneousManifold d m) (Λ : UnitLattice d)
    (hd : 2 ≤ d) (hN : 2 ≤ N)
    {ρ ℓ c₀ ε : ℝ} (hρ_pos : 0 < ρ)
    (hρ_diam : ∀ (v : Fin d → ℤ) (w w' : Euc d),
      w ∈ unitLatticeCell Λ v → w' ∈ unitLatticeCell Λ v → ‖w - w'‖ ≤ ρ)
    (hℓ_sep : ∀ v v' : Fin d → ℤ, v ≠ v' → ℓ ≤ ‖Λ.point v - Λ.point v'‖)
    (hc₀_pos : 0 < c₀) (hc₀_le_half_ell : c₀ ≤ ℓ / 2) (hc₀_le_one : c₀ ≤ 1)
    (hc₀_vol : M.ahlforsUpperConst * c₀ ^ d < 1 / 2)
    (hε0 : 0 < ε) (hε4 : ε < 1 / 4)
    (hR_ge1 : 1 ≤ microScale M.vol d N)
    (hR_cross : 2 / microScale M.vol d N ≤ (M.atlas ε hε0 (by linarith)).crossRadius) :
    let A := M.atlas ε hε0 (by linarith)
    let S₀ : ℝ := 4 * ρ + 4
    let C_omit : ℝ := A.seamConst * (S₀ + 2 * ρ) / M.vol
    ∃ (X : Config M.carrier N) (n₀ : ℕ) (hn₀ : n₀ ≤ N)
      (kOf : Fin n₀ → Fin A.numCharts) (vOf : Fin n₀ → (Fin d → ℤ))
      (E : Fin n₀ → Set (Euc m)),
      (∀ i j : Fin N, i ≠ j → c₀ ≤ microScale M.vol d N * ‖X.1 i - X.1 j‖) ∧
      (∀ α, MeasurableSet (E α)) ∧
      (∀ α, E α ⊆ A.piece (kOf α)) ∧
      Pairwise (fun α β => Disjoint (E α) (E β)) ∧
      (∀ α, M.volMeasure (E α) = ENNReal.ofReal (M.vol / (N : ℝ))) ∧
      (∀ α, X.1 ⟨α.1, by omega⟩ ∈ E α) ∧
      (∀ α, ∀ y ∈ E α, microScale M.vol d N * ‖y - X.1 ⟨α.1, by omega⟩‖ ≤ 2 * ρ) ∧
      (∀ α β : Fin n₀, kOf α = kOf β → vOf α = vOf β → α = β) ∧
      (∀ α β : Fin n₀, kOf α = kOf β →
        (1 + ε)⁻¹ * ‖Λ.point (vOf α) - Λ.point (vOf β)‖ ≤
          microScale M.vol d N * ‖X.1 ⟨α.1, by omega⟩ - X.1 ⟨β.1, by omega⟩‖) ∧
      (M.volMeasure (M.carrier \ ⋃ α : Fin n₀, E α)).toReal ≤ C_omit * M.vol / microScale M.vol d N ∧
      ((N - n₀ : ℕ) : ℝ) ≤ C_omit * ((N : ℝ) / microScale M.vol d N) := by
  intro A S₀ C_omit
  have hd1 : 1 ≤ d := by omega
  have hd_pos : 0 < d := by omega
  let R : ℝ := microScale M.vol d N
  have hR_pos : 0 < R := microScale_pos M.vol_pos (by omega)
  have hN_posR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  let Linv : Euc d →L[ℝ] Euc d := (unitLatticeInvMap Λ).toContinuousLinearMap
  let box : Fin A.numCharts → Set (Euc d) := fun k =>
    { w : Euc d | ∀ r : Fin d, |w r| ≤ A.halfSide k }
  let box2 : Fin A.numCharts → Set (Euc d) := fun k =>
    { w : Euc d | ∀ r : Fin d, |w r| ≤ 2 * A.halfSide k }
  let cellR : (Fin d → ℤ) → Set (Euc d) := fun v =>
    (fun w : Euc d => R • w) ⁻¹' unitLatticeCell Λ v
  let maxHalf : ℝ := (Finset.univ.sup' ⟨⟨0, A.numCharts_pos⟩, Finset.mem_univ _⟩ A.halfSide)
  have hhalf_le : ∀ k : Fin A.numCharts, A.halfSide k ≤ maxHalf := fun k =>
    Finset.le_sup' (f := A.halfSide) (Finset.mem_univ k)
  let M_int : ℤ := ⌈‖Linv‖ * (R * Real.sqrt (d : ℝ) * maxHalf)⌉ + 1
  let candV : Finset (Fin d → ℤ) :=
    Fintype.piFinset fun _ : Fin d => Finset.Icc (-M_int) M_int
  let candAll : Finset (Fin A.numCharts × (Fin d → ℤ)) := Finset.univ ×ˢ candV
  let isRetained : Fin A.numCharts × (Fin d → ℤ) → Prop := fun p =>
    cellR p.2 ⊆ box p.1 ∧
    A.chart p.1 '' cellR p.2 ⊆ A.piece p.1 ∧
    ∀ x ∈ A.chart p.1 '' cellR p.2, S₀ / R ≤ Metric.infDist x A.seam
  let U : Finset (Fin A.numCharts × (Fin d → ℤ)) := candAll.filter isRetained
  have hmem_candV : ∀ (k : Fin A.numCharts) (v : Fin d → ℤ), cellR v ⊆ box k → v ∈ candV := by
    intro k v hsub
    have hv_mem : R⁻¹ • Λ.point v ∈ cellR v := by
      change R • (R⁻¹ • Λ.point v) ∈ unitLatticeCell Λ v
      rw [smul_smul, mul_inv_cancel₀ hR_pos.ne', one_smul]
      exact unitLatticeCell_point_mem Λ v
    have hbox_v : ∀ r : Fin d, |(R⁻¹ • Λ.point v) r| ≤ A.halfSide k := hsub hv_mem
    have hnorm_v : ‖Λ.point v‖ ≤ R * Real.sqrt (d : ℝ) * maxHalf := by
      have h1 : ‖R⁻¹ • Λ.point v‖ ≤ Real.sqrt (d : ℝ) * A.halfSide k := by
        rw [EuclideanSpace.norm_eq]
        have hsum : ∑ r : Fin d, ‖(R⁻¹ • Λ.point v) r‖ ^ 2 ≤ (d : ℝ) * (A.halfSide k) ^ 2 := by
          calc ∑ r : Fin d, ‖(R⁻¹ • Λ.point v) r‖ ^ 2
              ≤ ∑ _r : Fin d, (A.halfSide k) ^ 2 := by
                refine Finset.sum_le_sum fun r _ => ?_
                rw [Real.norm_eq_abs]
                exact sq_le_sq.mpr (by rw [abs_abs, abs_of_nonneg (A.halfSide_pos k).le]; exact hbox_v r)
            _ = (d : ℝ) * (A.halfSide k) ^ 2 := by simp
        calc Real.sqrt (∑ r : Fin d, ‖(R⁻¹ • Λ.point v) r‖ ^ 2)
            ≤ Real.sqrt ((d : ℝ) * (A.halfSide k) ^ 2) := Real.sqrt_le_sqrt hsum
          _ = Real.sqrt (d : ℝ) * A.halfSide k := by
              rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq (A.halfSide_pos k).le]
      rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hR_pos).le] at h1
      have h2 : ‖Λ.point v‖ ≤ R * (Real.sqrt (d : ℝ) * A.halfSide k) := by
        have := mul_le_mul_of_nonneg_left h1 hR_pos.le
        rwa [← mul_assoc, mul_inv_cancel₀ hR_pos.ne', one_mul] at this
      calc ‖Λ.point v‖ ≤ R * (Real.sqrt (d : ℝ) * A.halfSide k) := h2
        _ ≤ R * (Real.sqrt (d : ℝ) * maxHalf) := by gcongr; exact hhalf_le k
        _ = R * Real.sqrt (d : ℝ) * maxHalf := by ring
    rw [Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_Icc]
    have hcoord : |(v i : ℝ)| ≤ ‖Linv‖ * (R * Real.sqrt (d : ℝ) * maxHalf) := by
      have heq : (v i : ℝ) = (Linv (Λ.point v)) i := (unitLatticeInvMap_point Λ v i).symm
      rw [heq]
      calc |(Linv (Λ.point v)) i| ≤ ‖Linv (Λ.point v)‖ := by
            simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (Linv (Λ.point v)) i
        _ ≤ ‖Linv‖ * ‖Λ.point v‖ := Linv.le_opNorm _
        _ ≤ ‖Linv‖ * (R * Real.sqrt (d : ℝ) * maxHalf) := by gcongr
    have hM_ge : ‖Linv‖ * (R * Real.sqrt (d : ℝ) * maxHalf) ≤ (M_int : ℝ) := by
      have hceil := Int.le_ceil (‖Linv‖ * (R * Real.sqrt (d : ℝ) * maxHalf))
      have : (⌈‖Linv‖ * (R * Real.sqrt (d : ℝ) * maxHalf)⌉ : ℝ) ≤ (M_int : ℝ) := by
        dsimp only [M_int]; push_cast; linarith
      linarith
    have hpair := abs_le.mp (le_trans hcoord hM_ge)
    exact ⟨by exact_mod_cast hpair.1, by exact_mod_cast hpair.2⟩
  let n₀ : ℕ := U.card
  let eU : Fin n₀ ≃ U := U.equivFin.symm
  let kOf : Fin n₀ → Fin A.numCharts := fun α => (eU α).1.1
  let vOf : Fin n₀ → (Fin d → ℤ) := fun α => (eU α).1.2
  let E : Fin n₀ → Set (Euc m) := fun α => A.chart (kOf α) '' cellR (vOf α)
  let x₀ : Fin n₀ → Euc m := fun α => A.chart (kOf α) (R⁻¹ • Λ.point (vOf α))
  have hU_prop : ∀ α : Fin n₀, isRetained (kOf α, vOf α) := fun α =>
    (Finset.mem_filter.mp (eU α).2).2
  have hbox_sub2 : ∀ k : Fin A.numCharts, box k ⊆ box2 k := fun k w hw r => by
    have := A.halfSide_pos k; linarith [hw r]
  have hcell_meas : ∀ v : Fin d → ℤ, MeasurableSet (cellR v) := fun v =>
    (unitLatticeCell_measurableSet Λ v).preimage (continuous_const_smul R).measurable
  have hE_meas : ∀ α : Fin n₀, MeasurableSet (E α) := fun α =>
    continuousOn_injOn_image_measurableSet (isCompact_coordBox (2 * A.halfSide (kOf α)))
      (A.chart_continuousOn (kOf α)) (A.chart_injOn (kOf α))
      (hcell_meas (vOf α)) (Set.Subset.trans (hU_prop α).1 (hbox_sub2 (kOf α)))
  have hE_piece : ∀ α : Fin n₀, E α ⊆ A.piece (kOf α) := fun α => (hU_prop α).2.1
  have hE_subM : ∀ α : Fin n₀, E α ⊆ M.carrier := fun α =>
    Set.Subset.trans (hE_piece α) (fun y hy => A.piece_cover ▸ Set.mem_iUnion.mpr ⟨kOf α, hy⟩)
  have hE_disj : Pairwise (fun α β : Fin n₀ => Disjoint (E α) (E β)) := by
    intro α β hne
    by_cases hk : kOf α = kOf β
    · have hv_ne : vOf α ≠ vOf β := fun hv =>
        hne (eU.injective (Subtype.ext (Prod.ext hk hv)))
      rw [Set.disjoint_left]
      intro y hyα hyβ
      obtain ⟨wα, hwα, rfl⟩ := hyα
      obtain ⟨wβ, hwβ, heq⟩ := hyβ
      have hwα2 : wα ∈ box2 (kOf α) := hbox_sub2 (kOf α) ((hU_prop α).1 hwα)
      have hwβ2 : wβ ∈ box2 (kOf α) := by rw [hk]; exact hbox_sub2 (kOf β) ((hU_prop β).1 hwβ)
      have heq' : A.chart (kOf α) wα = A.chart (kOf α) wβ := by simpa [hk] using heq.symm
      have hw_eq : wα = wβ := A.chart_injOn (kOf α) hwα2 hwβ2 heq'
      subst hw_eq
      exact Set.disjoint_left.mp (unitLatticeCell_disjoint Λ hv_ne) hwα hwβ
    · exact (A.piece_disjoint hk).mono (hE_piece α) (hE_piece β)
  have hRd : R ^ d = (N : ℝ) / M.vol := by
    have := microScale_rpow_d M.vol_pos hd_pos (by omega : 0 < N)
    simpa [R, Real.rpow_natCast] using this
  have hE_vol : ∀ α : Fin n₀, M.volMeasure (E α) = ENNReal.ofReal (M.vol / (N : ℝ)) := by
    intro α
    rw [A.chart_vol_preserving (kOf α) (cellR (vOf α)) (hcell_meas (vOf α))
      (Set.Subset.trans (hU_prop α).1 (hbox_sub2 (kOf α))),
      volume_scaled_unitLatticeCell Λ hR_pos (vOf α), hRd, inv_div]
  have : IsFiniteMeasure M.volMeasure := M.isFiniteMeasure
  have hUnion_vol : M.volMeasure (⋃ α : Fin n₀, E α) =
      ENNReal.ofReal ((n₀ : ℝ) * (M.vol / (N : ℝ))) := by
    have hpw : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin n₀)) : Set (Fin n₀)) E :=
      fun α _ β _ hne => hE_disj hne
    have h1 : M.volMeasure (⋃ α ∈ (Finset.univ : Finset (Fin n₀)), E α) =
        ∑ α : Fin n₀, M.volMeasure (E α) :=
      measure_biUnion_finset hpw fun α _ => hE_meas α
    simp only [Finset.mem_univ, Set.iUnion_true] at h1
    rw [h1]
    simp_rw [hE_vol]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg n₀)]
  have hn₀_le : n₀ ≤ N := by
    have hle : M.volMeasure (⋃ α : Fin n₀, E α) ≤ M.volMeasure M.carrier :=
      measure_mono (Set.iUnion_subset hE_subM)
    rw [hUnion_vol, M.vol_eq, ENNReal.ofReal_le_ofReal_iff M.vol_pos.le] at hle
    have hle' : (n₀ : ℝ) ≤ (N : ℝ) := by
      have hmul : (n₀ : ℝ) * M.vol ≤ (N : ℝ) * M.vol := by
        have := mul_le_mul_of_nonneg_right hle hN_posR.le
        have heq : (n₀ : ℝ) * (M.vol / (N : ℝ)) * (N : ℝ) = (n₀ : ℝ) * M.vol := by
          field_simp [hN_posR.ne']
        linarith
      exact le_of_mul_le_mul_right hmul M.vol_pos
    exact_mod_cast hle'
  have hx₀_cell : ∀ α : Fin n₀, R⁻¹ • Λ.point (vOf α) ∈ cellR (vOf α) := fun α => by
    change R • (R⁻¹ • Λ.point (vOf α)) ∈ unitLatticeCell Λ (vOf α)
    rw [smul_smul, mul_inv_cancel₀ hR_pos.ne', one_smul]
    exact unitLatticeCell_point_mem Λ (vOf α)
  have hx₀_in_E : ∀ α : Fin n₀, x₀ α ∈ E α := fun α => ⟨_, hx₀_cell α, rfl⟩
  have hx₀_mem : ∀ α : Fin n₀, x₀ α ∈ M.carrier := fun α => hE_subM α (hx₀_in_E α)
  have hE_diam : ∀ α : Fin n₀, ∀ y ∈ E α, R * ‖y - x₀ α‖ ≤ 2 * ρ := by
    intro α y hy
    obtain ⟨w, hw, rfl⟩ := hy
    have hw2 : w ∈ box2 (kOf α) := hbox_sub2 (kOf α) ((hU_prop α).1 hw)
    have hv2 : R⁻¹ • Λ.point (vOf α) ∈ box2 (kOf α) :=
      hbox_sub2 (kOf α) ((hU_prop α).1 (hx₀_cell α))
    have hbilip := (A.chart_biLipschitz (kOf α) w (R⁻¹ • Λ.point (vOf α)) hw2 hv2).2
    have hdiff : R * ‖w - R⁻¹ • Λ.point (vOf α)‖ ≤ ρ := by
      have hsm : R • (w - R⁻¹ • Λ.point (vOf α)) = R • w - Λ.point (vOf α) := by
        rw [smul_sub, smul_smul, mul_inv_cancel₀ hR_pos.ne', one_smul]
      calc R * ‖w - R⁻¹ • Λ.point (vOf α)‖
          = ‖R • (w - R⁻¹ • Λ.point (vOf α))‖ := by rw [norm_smul, Real.norm_of_nonneg hR_pos.le]
        _ = ‖R • w - Λ.point (vOf α)‖ := by rw [hsm]
        _ ≤ ρ := hρ_diam (vOf α) (R • w) (Λ.point (vOf α)) hw (unitLatticeCell_point_mem Λ (vOf α))
    calc R * ‖A.chart (kOf α) w - x₀ α‖
        ≤ R * ((1 + ε) * ‖w - R⁻¹ • Λ.point (vOf α)‖) := by gcongr
      _ = (1 + ε) * (R * ‖w - R⁻¹ • Λ.point (vOf α)‖) := by ring
      _ ≤ 2 * ρ := mul_le_mul (by linarith) hdiff (by positivity) (by norm_num)
  have hsame_chart_lb : ∀ α β : Fin n₀, kOf α = kOf β →
      (1 + ε)⁻¹ * ‖Λ.point (vOf α) - Λ.point (vOf β)‖ ≤ R * ‖x₀ α - x₀ β‖ := by
    intro α β hk
    have hα2 : R⁻¹ • Λ.point (vOf α) ∈ box2 (kOf α) :=
      hbox_sub2 (kOf α) ((hU_prop α).1 (hx₀_cell α))
    have hβ2 : R⁻¹ • Λ.point (vOf β) ∈ box2 (kOf α) :=
      hbox_sub2 (kOf α) (by rw [hk]; exact (hU_prop β).1 (hx₀_cell β))
    have hbl := (A.chart_biLipschitz (kOf α) (R⁻¹ • Λ.point (vOf α)) (R⁻¹ • Λ.point (vOf β)) hα2 hβ2).1
    have hxβ_eq : x₀ β = A.chart (kOf α) (R⁻¹ • Λ.point (vOf β)) := by dsimp only [x₀]; rw [hk]
    rw [hxβ_eq]
    have hnorm_sc : R * ‖R⁻¹ • Λ.point (vOf α) - R⁻¹ • Λ.point (vOf β)‖ =
        ‖Λ.point (vOf α) - Λ.point (vOf β)‖ := by
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hR_pos).le,
        ← mul_assoc, mul_inv_cancel₀ hR_pos.ne', one_mul]
    calc (1 + ε)⁻¹ * ‖Λ.point (vOf α) - Λ.point (vOf β)‖
        = R * ((1 + ε)⁻¹ * ‖R⁻¹ • Λ.point (vOf α) - R⁻¹ • Λ.point (vOf β)‖) := by
            rw [← hnorm_sc]; ring
      _ ≤ R * ‖A.chart (kOf α) (R⁻¹ • Λ.point (vOf α)) - A.chart (kOf α) (R⁻¹ • Λ.point (vOf β))‖ := by
            gcongr
  have hx₀_sep : ∀ α β : Fin n₀, α ≠ β → c₀ ≤ R * ‖x₀ α - x₀ β‖ := by
    intro α β hne
    by_cases hk : kOf α = kOf β
    · have hv_ne : vOf α ≠ vOf β := fun hv =>
        hne (eU.injective (Subtype.ext (Prod.ext hk hv)))
      have hlb := hsame_chart_lb α β hk
      have h1 : (1 + ε)⁻¹ * ℓ ≤ (1 + ε)⁻¹ * ‖Λ.point (vOf α) - Λ.point (vOf β)‖ := by
        gcongr; exact hℓ_sep (vOf α) (vOf β) hv_ne
      have h2 : c₀ ≤ (1 + ε)⁻¹ * ℓ := by
        have h12 : (1 / 2 : ℝ) ≤ (1 + ε)⁻¹ := by
          rw [le_inv_comm₀ (by norm_num) (by linarith)]; linarith
        have hℓ_nn : 0 ≤ ℓ := by linarith
        calc c₀ ≤ ℓ / 2 := hc₀_le_half_ell
          _ = (1 / 2) * ℓ := by ring
          _ ≤ (1 + ε)⁻¹ * ℓ := mul_le_mul_of_nonneg_right h12 hℓ_nn
      exact le_trans h2 (le_trans h1 hlb)
    · by_contra hlt
      push Not at hlt
      have hlt2 : ‖x₀ α - x₀ β‖ < 2 / R := by
        rw [lt_div_iff₀ hR_pos]; linarith [hc₀_le_one]
      have hcross := A.cross_piece_hits_seam (kOf α) (kOf β) hk
        (x₀ α) (hE_piece α (hx₀_in_E α)) (x₀ β) (hE_piece β (hx₀_in_E β))
        (le_trans hlt2.le hR_cross)
      have hseam := (hU_prop α).2.2 (x₀ α) (hx₀_in_E α)
      have h4 : 4 / R ≤ S₀ / R := by dsimp only [S₀]; gcongr; linarith
      have h2x : 2 * (2 / R) = 4 / R := by ring
      linarith
  -- Omitted set inclusion in `(S₀ + 2 ρ) / R`-neighborhood of `A.seam`
  let M_omit : Set (Euc m) := M.carrier \ (⋃ α : Fin n₀, E α)
  have hM_omit_sub : M_omit ⊆ { y ∈ M.carrier | Metric.infDist y A.seam ≤ (S₀ + 2 * ρ) / R } := by
    intro y hy
    obtain ⟨hyM, hy_not⟩ := hy
    refine ⟨hyM, ?_⟩
    have hy_cov : y ∈ ⋃ k, A.piece k := by rwa [A.piece_cover]
    obtain ⟨k, hy_pk⟩ := Set.mem_iUnion.mp hy_cov
    obtain ⟨w, hw_box, rfl⟩ := A.piece_subset_chart k hy_pk
    obtain ⟨v, hv_cell⟩ := unitLatticeCell_exists Λ (R • w)
    have hw_cellR : w ∈ cellR v := hv_cell
    have hnot_ret : ¬ isRetained (k, v) := by
      intro hret
      have hmemU : (k, v) ∈ U := Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_univ k, hmem_candV k v hret.1⟩, hret⟩
      let α : Fin n₀ := eU.symm ⟨(k, v), hmemU⟩
      have hα_eq : (kOf α, vOf α) = (k, v) := by
        change (eU (eU.symm ⟨(k, v), hmemU⟩)).1 = (k, v); simp
      have hyE : A.chart k w ∈ E α := by
        dsimp only [E]
        rw [show kOf α = k from congrArg Prod.fst hα_eq,
            show vOf α = v from congrArg Prod.snd hα_eq]
        exact ⟨w, hw_cellR, rfl⟩
      exact hy_not (Set.mem_iUnion.mpr ⟨α, hyE⟩)
    have hdist_cell : ∀ u ∈ cellR v, u ∈ box2 k → ‖A.chart k w - A.chart k u‖ ≤ 2 * ρ / R := by
      intro u hu hu2
      have hbl := (A.chart_biLipschitz k w u (hbox_sub2 k hw_box) hu2).2
      have hww : R * ‖w - u‖ ≤ ρ := by
        calc R * ‖w - u‖ = ‖R • (w - u)‖ := by rw [norm_smul, Real.norm_of_nonneg hR_pos.le]
          _ = ‖R • w - R • u‖ := by rw [smul_sub]
          _ ≤ ρ := hρ_diam v (R • w) (R • u) hw_cellR hu
      have h1' : ‖w - u‖ ≤ ρ / R := (le_div_iff₀ hR_pos).mpr (by linarith)
      calc ‖A.chart k w - A.chart k u‖ ≤ (1 + ε) * ‖w - u‖ := hbl
        _ ≤ 2 * (ρ / R) := mul_le_mul (by linarith) h1' (norm_nonneg _) (by norm_num)
        _ = 2 * ρ / R := by ring
    have hseg_cell : ∀ w' ∈ cellR v, ∀ s ∈ Set.Icc (0 : ℝ) 1, ((1 - s) • w + s • w') ∈ cellR v := by
      intro w' hw' s hs
      change R • ((1 - s) • w + s • w') ∈ unitLatticeCell Λ v
      have heq : R • ((1 - s) • w + s • w') = (1 - s) • (R • w) + s • (R • w') := by
        rw [smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
        congr 2 <;> ring
      rw [heq]
      exact unitLatticeCell_convex Λ v hw_cellR hw' (by linarith [hs.2]) hs.1 (by ring)
    by_cases h1 : cellR v ⊆ box k
    · by_cases h2 : A.chart k '' cellR v ⊆ A.piece k
      · have h3 : ¬ ∀ x ∈ A.chart k '' cellR v, S₀ / R ≤ Metric.infDist x A.seam :=
          fun h3 => hnot_ret ⟨h1, h2, h3⟩
        push Not at h3
        obtain ⟨z, ⟨w', hw', rfl⟩, hz_lt⟩ := h3
        have htri := Metric.infDist_le_infDist_add_dist (x := A.chart k w) (y := A.chart k w') (s := A.seam)
        have hdist : dist (A.chart k w) (A.chart k w') ≤ 2 * ρ / R := by
          rw [dist_eq_norm]; exact hdist_cell w' hw' (hbox_sub2 k (h1 hw'))
        have heq : (S₀ + 2 * ρ) / R = S₀ / R + 2 * ρ / R := by ring
        linarith
      · rw [Set.not_subset] at h2
        obtain ⟨_, ⟨w', hw', rfl⟩, hw'_not⟩ := h2
        let γ : ℝ → Euc d := fun s => (1 - s) • w + s • w'
        have hγ_box : ∀ s ∈ Set.Icc (0 : ℝ) 1, γ s ∈ box2 k := fun s hs =>
          hbox_sub2 k (h1 (hseg_cell w' hw' s hs))
        let S_seg : Set ℝ := { s : ℝ | A.chart k (γ s) ∈ A.piece k }
        have h0S : (0 : ℝ) ∈ S_seg := by simpa [S_seg, γ] using hy_pk
        have h1S : (1 : ℝ) ∉ S_seg := by simpa [S_seg, γ] using hw'_not
        obtain ⟨s, hsI, hs1, hs2⟩ := exists_mem_closure_inter_closure_diff_Icc h0S h1S
        have hcont_c : ContinuousOn (fun t => A.chart k (γ t)) (Set.Icc (0 : ℝ) 1) :=
          (A.chart_continuousOn k).comp (by dsimp only [γ]; fun_prop : Continuous γ).continuousOn hγ_box
        have hz_M : A.chart k (γ s) ∈ M.carrier := A.chart_maps_to k (γ s) (hγ_box s hsI)
        have hz_cl1 : A.chart k (γ s) ∈ closure (A.piece k) := by
          have hmem := mem_closure_image_of_continuousOn hcont_c Set.inter_subset_right hsI hs1
          refine closure_mono ?_ hmem
          rintro _ ⟨t, ⟨htS, _⟩, rfl⟩; exact htS
        have hz_cl2 : A.chart k (γ s) ∈ closure (M.carrier \ A.piece k) := by
          have hmem := mem_closure_image_of_continuousOn hcont_c Set.sdiff_subset hsI hs2
          refine closure_mono ?_ hmem
          rintro _ ⟨t, ⟨htI, htS⟩, rfl⟩
          exact ⟨A.chart_maps_to k (γ t) (hγ_box t htI), htS⟩
        have hz_seam : A.chart k (γ s) ∈ A.seam :=
          A.rel_frontier_subset_seam k ⟨⟨hz_M, hz_cl1⟩, hz_cl2⟩
        calc Metric.infDist (A.chart k w) A.seam
            ≤ dist (A.chart k w) (A.chart k (γ s)) := Metric.infDist_le_dist_of_mem hz_seam
          _ = ‖A.chart k w - A.chart k (γ s)‖ := dist_eq_norm _ _
          _ ≤ 2 * ρ / R := hdist_cell (γ s) (hseg_cell w' hw' s hsI) (hγ_box s hsI)
          _ ≤ (S₀ + 2 * ρ) / R := by gcongr; dsimp only [S₀]; linarith
    · rw [Set.not_subset] at h1
      obtain ⟨w', hw', hw'_not⟩ := h1
      obtain ⟨s, hsI, hs_fr⟩ := exists_segment_mem_frontier_coordBox hw_box hw'_not
      let u : Euc d := (1 - s) • w + s • w'
      have hu_box : u ∈ box k := by
        have hcl : u ∈ closure (box k) := hs_fr.1
        rwa [(isCompact_coordBox (A.halfSide k)).isClosed.closure_eq] at hcl
      have hz_seam : A.chart k u ∈ A.seam := A.face_subset_seam k ⟨u, hs_fr, rfl⟩
      calc Metric.infDist (A.chart k w) A.seam
          ≤ dist (A.chart k w) (A.chart k u) := Metric.infDist_le_dist_of_mem hz_seam
        _ = ‖A.chart k w - A.chart k u‖ := dist_eq_norm _ _
        _ ≤ 2 * ρ / R := hdist_cell u (hseg_cell w' hw' s hsI) (hbox_sub2 k hu_box)
        _ ≤ (S₀ + 2 * ρ) / R := by gcongr; dsimp only [S₀]; linarith
  have hM_omit_vol : M.volMeasure M_omit = ENNReal.ofReal (((N - n₀ : ℕ) : ℝ) * (M.vol / (N : ℝ))) := by
    have hU_meas : MeasurableSet (⋃ α : Fin n₀, E α) := MeasurableSet.iUnion hE_meas
    rw [measure_sdiff (Set.iUnion_subset hE_subM) hU_meas.nullMeasurableSet (measure_ne_top _ _),
      M.vol_eq, hUnion_vol, ← ENNReal.ofReal_sub _ (mul_nonneg (Nat.cast_nonneg n₀) (div_nonneg M.vol_pos.le hN_posR.le))]
    congr 1
    have hcast : ((N - n₀ : ℕ) : ℝ) = (N : ℝ) - (n₀ : ℝ) := Nat.cast_sub hn₀_le
    rw [hcast]
    field_simp [hN_posR.ne']
  have hM_omit_bound : (M.volMeasure M_omit).toReal ≤ C_omit * M.vol / R := by
    have h1 : (M.volMeasure M_omit).toReal ≤ A.seamConst * ((S₀ + 2 * ρ) / R) :=
      calc (M.volMeasure M_omit).toReal
          ≤ (M.volMeasure { y ∈ M.carrier | Metric.infDist y A.seam ≤ (S₀ + 2 * ρ) / R }).toReal :=
            ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hM_omit_sub)
        _ ≤ A.seamConst * ((S₀ + 2 * ρ) / R) := A.seam_tubular_bound _ (by positivity)
    have h2 : A.seamConst * ((S₀ + 2 * ρ) / R) = C_omit * M.vol / R := by
      dsimp only [C_omit]; field_simp [M.vol_pos.ne']
    linarith
  have hmN_bound : ((N - n₀ : ℕ) : ℝ) ≤ C_omit * ((N : ℝ) / R) := by
    have h1 : ((N - n₀ : ℕ) : ℝ) * (M.vol / (N : ℝ)) ≤ C_omit * M.vol / R := by
      rwa [hM_omit_vol, ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _) (div_nonneg M.vol_pos.le hN_posR.le))] at hM_omit_bound
    have h2 := mul_le_mul_of_nonneg_right h1 (div_pos hN_posR M.vol_pos).le
    have hlhs : ((N - n₀ : ℕ) : ℝ) * (M.vol / (N : ℝ)) * ((N : ℝ) / M.vol) = ((N - n₀ : ℕ) : ℝ) := by
      field_simp [M.vol_pos.ne', hN_posR.ne']
    have hrhs : C_omit * M.vol / R * ((N : ℝ) / M.vol) = C_omit * ((N : ℝ) / R) := by
      field_simp [M.vol_pos.ne']
    linarith
  obtain ⟨ext, hext_eq, hext_mem, hext_sep⟩ :=
    greedy_extend_separated M hd1 (by omega : 1 ≤ N) hc₀_pos hc₀_vol (N - n₀) n₀ (by omega)
      x₀ hx₀_mem hx₀_sep
  let eFin : Fin N ≃ Fin (n₀ + (N - n₀)) := finCongr (by omega)
  let x : Fin N → Euc m := fun i => ext (eFin i)
  have hx_mem : ∀ i : Fin N, x i ∈ M.carrier := fun i => hext_mem (eFin i)
  have hx_sep : ∀ i j : Fin N, i ≠ j → c₀ ≤ R * ‖x i - x j‖ := fun i j hne =>
    hext_sep (eFin i) (eFin j) (fun h => hne (eFin.injective h))
  have hx_inj : Function.Injective x := by
    intro i j hij
    by_contra hne
    have := hx_sep i j hne
    rw [hij, sub_self, norm_zero, mul_zero] at this
    linarith
  have hx_ret : ∀ α : Fin n₀, x ⟨α.1, by omega⟩ = x₀ α := by
    intro α
    dsimp only [x]
    have hcast : eFin ⟨α.1, by omega⟩ = Fin.castAdd (N - n₀) α := by ext; simp [eFin]
    rw [hcast, hext_eq α]
  exact ⟨⟨x, hx_mem, hx_inj⟩, n₀, hn₀_le, kOf, vOf, E, hx_sep, hE_meas, hE_piece, hE_disj, hE_vol,
    fun α => by change x ⟨α.1, by omega⟩ ∈ E α; rw [hx_ret α]; exact hx₀_in_E α,
    fun α y hy => by change R * ‖y - x ⟨α.1, by omega⟩‖ ≤ 2 * ρ; rw [hx_ret α]; exact hE_diam α y hy,
    fun α β hk hv => eU.injective (Subtype.ext (Prod.ext hk hv)),
    fun α β hk => by
      change (1 + ε)⁻¹ * ‖Λ.point (vOf α) - Λ.point (vOf β)‖ ≤ R * ‖x ⟨α.1, by omega⟩ - x ⟨β.1, by omega⟩‖
      rw [hx_ret α, hx_ret β]; exact hsame_chart_lb α β hk,
    hM_omit_bound, hmN_bound⟩

/-- Single-`N` step of Lemma 4.1(3) (eq. 4.2): given the retained cells and thresholds for a
fixed `N`, proves `gaussH M.vol d x t ≤ Θ_Λ(t (1 + ε)^(-2)) + η`. -/
private lemma patch_recovery_limsup_step {d m N n₀ : ℕ} (M : HomogeneousManifold d m)
    (Λ : UnitLattice d) (hd : 2 ≤ d) (hN : 2 ≤ N) (hn₀_le : n₀ ≤ N)
    {ρ c₀ ε C_omit t η : ℝ} (hρ_pos : 0 < ρ) (hc₀_pos : 0 < c₀)
    (hc₀_le_rad : c₀ ≤ M.ahlforsRadius) (hε0 : 0 < ε) (hε4 : ε < 1 / 4) (hC_omit_pos : 0 < C_omit)
    (ht0 : 0 < t) (hη0 : 0 < η)
    (hR_ge1 : 1 ≤ microScale M.vol d N)
    (hcross_N : Real.sqrt (microScale M.vol d N) / (2 * microScale M.vol d N) ≤
      (M.atlas ε hε0 (by linarith)).crossRadius)
    (K₀ : ℕ) (hK₀_ge1 : 1 ≤ K₀)
    (hK₀_N : (K₀ : ℝ) * c₀ ≤ Real.sqrt (microScale M.vol d N) / 2)
    (hK₀_tail : (M.ahlforsUpperConst / M.ahlforsLowerConst * 2 ^ d) *
      Real.exp (-Real.pi * t * c₀ ^ 2 * (K₀ : ℝ) ^ 2 / 2) *
      (∑' k : ℕ, ((k : ℝ) + 2) ^ d * Real.exp (-Real.pi * t * c₀ ^ 2 / 2 * (k : ℝ) ^ 2)) ≤ η / 2)
    (hbdry_N : 2 * (1 + (M.ahlforsUpperConst / M.ahlforsLowerConst * 2 ^ d) *
      (∑' k : ℕ, ((k : ℝ) + 2) ^ d * Real.exp (-Real.pi * t * c₀ ^ 2 / 2 * (k : ℝ) ^ 2))) *
      ((C_omit + (M.atlas ε hε0 (by linarith)).seamConst * (1 + 2 * ρ) / M.vol) /
        Real.sqrt (microScale M.vol d N)) ≤ η / 2)
    (x : Fin N → Euc m) (hx_mem : ∀ i, x i ∈ M.carrier)
    (hx_sep : ∀ i j : Fin N, i ≠ j → c₀ ≤ microScale M.vol d N * ‖x i - x j‖)
    (kOf : Fin n₀ → Fin (M.atlas ε hε0 (by linarith)).numCharts)
    (vOf : Fin n₀ → (Fin d → ℤ))
    (E : Fin n₀ → Set (Euc m))
    (hE_meas : ∀ α, MeasurableSet (E α))
    (hE_piece : ∀ α, E α ⊆ (M.atlas ε hε0 (by linarith)).piece (kOf α))
    (hE_disj : Pairwise (fun α β => Disjoint (E α) (E β)))
    (hE_vol : ∀ α, M.volMeasure (E α) = ENNReal.ofReal (M.vol / (N : ℝ)))
    (hx_in_E : ∀ α, x ⟨α.1, by omega⟩ ∈ E α)
    (hE_diam : ∀ α, ∀ y ∈ E α, microScale M.vol d N * ‖y - x ⟨α.1, by omega⟩‖ ≤ 2 * ρ)
    (hkv_inj : ∀ α β : Fin n₀, kOf α = kOf β → vOf α = vOf β → α = β)
    (hsame_lb : ∀ α β : Fin n₀, kOf α = kOf β →
      (1 + ε)⁻¹ * ‖Λ.point (vOf α) - Λ.point (vOf β)‖ ≤
        microScale M.vol d N * ‖x ⟨α.1, by omega⟩ - x ⟨β.1, by omega⟩‖)
    (hmN_bound : ((N - n₀ : ℕ) : ℝ) ≤ C_omit * ((N : ℝ) / microScale M.vol d N)) :
    gaussH M.vol d x t ≤ Λ.thetaSeries (t * (1 + ε) ^ (-2 : ℝ)) + η := by
  have hd1 : 1 ≤ d := by omega
  let A := M.atlas ε hε0 (by linarith)
  let C_ann : ℝ := M.ahlforsUpperConst / M.ahlforsLowerConst * 2 ^ d
  let S_t : ℝ := ∑' k : ℕ, ((k : ℝ) + 2) ^ d * Real.exp (-Real.pi * t * c₀ ^ 2 / 2 * (k : ℝ) ^ 2)
  have hS_t_nn : 0 ≤ S_t := tsum_nonneg fun _ => by positivity
  let C_row : ℝ := 1 + C_ann * S_t
  have hC_row_pos : 0 < C_row := by
    have := M.ahlforsUpperConst_pos; have := M.ahlforsLowerConst_pos; positivity
  let C_bdry : ℝ := C_omit + A.seamConst * (1 + 2 * ρ) / M.vol
  let R : ℝ := microScale M.vol d N
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR_ge1
  have hN_posR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hRad : c₀ / (2 * R) ≤ M.ahlforsRadius := by
    calc c₀ / (2 * R) ≤ c₀ / 1 := by gcongr; linarith
      _ = c₀ := div_one c₀
      _ ≤ M.ahlforsRadius := hc₀_le_rad
  have hrow_all : ∀ i : Fin N,
      (∑ j : Fin N, Real.exp (-Real.pi * t * (R * ‖x i - x j‖) ^ 2)) ≤ C_row := by
    intro i
    have hsplit : (∑ j : Fin N, Real.exp (-Real.pi * t * (R * ‖x i - x j‖) ^ 2)) =
        1 + ∑ j ∈ Finset.univ.filter (fun j : Fin N => i ≠ j),
          Real.exp (-Real.pi * t * (R * ‖x i - x j‖) ^ 2) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      simp only [sub_self, norm_zero, mul_zero, sq, Real.exp_zero]
      congr 1
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext j; simp [eq_comm]
    rw [hsplit]
    have hsub : Finset.univ.filter (fun j : Fin N => i ≠ j) ⊆
        Finset.univ.filter (fun j : Fin N => ((1 : ℕ) : ℝ) * c₀ ≤ R * ‖x i - x j‖) := by
      intro j hj
      rw [Finset.mem_filter] at hj ⊢
      exact ⟨Finset.mem_univ j, by simpa using hx_sep i j hj.2⟩
    have htb := separated_tail_row_bound M hd1 (by omega) hc₀_pos hx_mem hx_sep hRad i ht0 1 le_rfl
    have hexp1 : Real.exp (-Real.pi * t * c₀ ^ 2 * ((1 : ℕ) : ℝ) ^ 2 / 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by
        have h1 : 0 ≤ Real.pi * t * c₀ ^ 2 * ((1 : ℕ) : ℝ) ^ 2 / 2 := by positivity
        have h2 : -Real.pi * t * c₀ ^ 2 * ((1 : ℕ) : ℝ) ^ 2 / 2 =
          -(Real.pi * t * c₀ ^ 2 * ((1 : ℕ) : ℝ) ^ 2 / 2) := by ring
        linarith)
    have hCann_nn : 0 ≤ C_ann := by
      have := M.ahlforsUpperConst_pos; have := M.ahlforsLowerConst_pos; positivity
    have hle1 : (∑ j ∈ Finset.univ.filter (fun j : Fin N => i ≠ j),
        Real.exp (-Real.pi * t * (R * ‖x i - x j‖) ^ 2)) ≤ C_ann * S_t :=
      calc _ ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin N => ((1 : ℕ) : ℝ) * c₀ ≤ R * ‖x i - x j‖),
            Real.exp (-Real.pi * t * (R * ‖x i - x j‖) ^ 2) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => (Real.exp_pos _).le
        _ ≤ C_ann * Real.exp (-Real.pi * t * c₀ ^ 2 * ((1 : ℕ) : ℝ) ^ 2 / 2) * S_t := htb
        _ ≤ C_ann * 1 * S_t := by gcongr
        _ = C_ann * S_t := by ring
    dsimp only [C_row]; linarith
  let L_R : ℝ := Real.sqrt R
  have hLR_ge1 : 1 ≤ L_R := by dsimp only [L_R]; rw [Real.one_le_sqrt]; exact hR_ge1
  let I_ret : Finset (Fin n₀) :=
    Finset.univ.filter (fun α : Fin n₀ => L_R / R ≤ Metric.infDist (x ⟨α.1, by omega⟩) A.seam)
  let f_emb : Fin n₀ ↪ Fin N :=
    ⟨fun α => ⟨α.1, by omega⟩, fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
  let I_N : Finset (Fin N) := I_ret.map f_emb
  let B_ret : Finset (Fin n₀) := Finset.univ \ I_ret
  have hB_ret_card : (B_ret.card : ℝ) ≤ (A.seamConst * (1 + 2 * ρ) / M.vol) * ((N : ℝ) / L_R) := by
    have : IsFiniteMeasure M.volMeasure := M.isFiniteMeasure
    have hpw : Set.PairwiseDisjoint (B_ret : Set (Fin n₀)) E :=
      fun α _ β _ hne => hE_disj hne
    have hvol_B : M.volMeasure (⋃ α ∈ B_ret, E α) =
        ENNReal.ofReal ((B_ret.card : ℝ) * (M.vol / (N : ℝ))) := by
      rw [measure_biUnion_finset hpw fun α _ => hE_meas α]
      simp_rw [hE_vol]
      rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    have hsub_seam : (⋃ α ∈ B_ret, E α) ⊆
        { y ∈ M.carrier | Metric.infDist y A.seam ≤ (L_R + 2 * ρ) / R } := by
      intro y hy
      simp only [Set.mem_iUnion] at hy
      obtain ⟨α, hαB, hyE⟩ := hy
      have hyM : y ∈ M.carrier := A.piece_cover ▸ Set.mem_iUnion.mpr ⟨kOf α, hE_piece α hyE⟩
      have hα_lt : Metric.infDist (x ⟨α.1, by omega⟩) A.seam < L_R / R := by
        have hnot : α ∉ I_ret := (Finset.mem_sdiff.mp hαB).2
        simp only [I_ret, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot
        exact hnot
      have hdy : dist y (x ⟨α.1, by omega⟩) ≤ 2 * ρ / R := by
        rw [dist_eq_norm, le_div_iff₀ hR_pos]; linarith [hE_diam α y hyE]
      have htri := Metric.infDist_le_infDist_add_dist (x := y) (y := x ⟨α.1, by omega⟩) (s := A.seam)
      have heq : (L_R + 2 * ρ) / R = L_R / R + 2 * ρ / R := by ring
      exact ⟨hyM, by linarith⟩
    have hle_meas : (B_ret.card : ℝ) * (M.vol / (N : ℝ)) ≤ A.seamConst * ((L_R + 2 * ρ) / R) := by
      have h1 := ENNReal.toReal_mono (measure_ne_top M.volMeasure _) (measure_mono hsub_seam)
      rw [hvol_B, ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _) (div_nonneg M.vol_pos.le hN_posR.le))] at h1
      exact le_trans h1 (A.seam_tubular_bound _ (by positivity))
    have hLR_le : (L_R + 2 * ρ) / R ≤ (1 + 2 * ρ) / L_R := by
      have hLR_pos : 0 < L_R := by linarith
      have hsq : L_R * L_R = R := Real.mul_self_sqrt hR_pos.le
      rw [div_le_div_iff₀ hR_pos hLR_pos, ← hsq]
      have hdiff : (1 + 2 * ρ) * (L_R * L_R) - (L_R + 2 * ρ) * L_R =
          2 * ρ * L_R * (L_R - 1) := by ring
      have hnn : 0 ≤ 2 * ρ * L_R * (L_R - 1) := by
        have h1 : 0 ≤ L_R - 1 := by linarith
        positivity
      linarith
    have h2 := mul_le_mul_of_nonneg_right (le_trans hle_meas (mul_le_mul_of_nonneg_left hLR_le A.seamConst_pos.le))
      (div_pos hN_posR M.vol_pos).le
    have hlhs : (B_ret.card : ℝ) * (M.vol / (N : ℝ)) * ((N : ℝ) / M.vol) = (B_ret.card : ℝ) := by
      field_simp [M.vol_pos.ne', hN_posR.ne']
    have hrhs : A.seamConst * ((1 + 2 * ρ) / L_R) * ((N : ℝ) / M.vol) =
        A.seamConst * (1 + 2 * ρ) / M.vol * ((N : ℝ) / L_R) := by ring
    linarith
  have hout_card : (((Finset.univ \ I_N).card : ℝ) / (N : ℝ)) ≤ C_bdry / L_R := by
    have hcard_eq : (Finset.univ \ I_N).card = (N - n₀) + B_ret.card := by
      have hIN_card : I_N.card = I_ret.card := Finset.card_map f_emb
      have hB_card : B_ret.card = n₀ - I_ret.card := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
      have hI_le : I_ret.card ≤ n₀ := by simpa using Finset.card_le_univ I_ret
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hIN_card, hB_card]
      omega
    rw [hcard_eq, Nat.cast_add, add_div]
    have h1 : ((N - n₀ : ℕ) : ℝ) / (N : ℝ) ≤ C_omit / L_R := by
      have hR_ge_LR : L_R ≤ R := by
        have hsq : L_R * L_R = R := Real.mul_self_sqrt hR_pos.le; nlinarith
      have hLR_pos : 0 < L_R := by linarith
      calc ((N - n₀ : ℕ) : ℝ) / (N : ℝ) ≤ C_omit / R := by
            rw [div_le_iff₀ hN_posR]
            have : C_omit / R * (N : ℝ) = C_omit * ((N : ℝ) / R) := by ring
            linarith
        _ ≤ C_omit / L_R := div_le_div_of_nonneg_left hC_omit_pos.le hLR_pos hR_ge_LR
    have h2 : (B_ret.card : ℝ) / (N : ℝ) ≤ (A.seamConst * (1 + 2 * ρ) / M.vol) / L_R := by
      rw [div_le_iff₀ hN_posR]
      have : A.seamConst * (1 + 2 * ρ) / M.vol / L_R * (N : ℝ) =
          A.seamConst * (1 + 2 * ρ) / M.vol * ((N : ℝ) / L_R) := by ring
      linarith
    dsimp only [C_bdry]
    linarith [add_div C_omit (A.seamConst * (1 + 2 * ρ) / M.vol) L_R]
  have hint_row : ∀ α ∈ I_ret,
      (∑ j ∈ I_N, Real.exp (-Real.pi * t * (R * ‖x ⟨α.1, by omega⟩ - x j‖) ^ 2)) ≤
        Λ.thetaSeries (t * (1 + ε) ^ (-2 : ℝ)) + η / 2 := by
    intro α hα
    rw [Finset.sum_map]
    let sameC : Finset (Fin n₀) := I_ret.filter (fun β => kOf β = kOf α)
    let diffC : Finset (Fin n₀) := I_ret.filter (fun β => kOf β ≠ kOf α)
    have hdisj_cd : Disjoint sameC diffC := by
      rw [Finset.disjoint_filter]; intro β _ h1 h2; exact h2 h1
    have hun_cd : sameC ∪ diffC = I_ret := by
      ext β; simp only [sameC, diffC, Finset.mem_union, Finset.mem_filter]
      by_cases h : kOf β = kOf α <;> simp [h]
    rw [← hun_cd, Finset.sum_union hdisj_cd]
    have hsame_le :
        (∑ β ∈ sameC, Real.exp (-Real.pi * t * (R * ‖x ⟨α.1, by omega⟩ - x (f_emb β)‖) ^ 2)) ≤
          Λ.thetaSeries (t * (1 + ε) ^ (-2 : ℝ)) := by
      have ht'_pos : 0 < t * (1 + ε) ^ (-2 : ℝ) := by positivity
      have hterm_le : ∀ β ∈ sameC,
          Real.exp (-Real.pi * t * (R * ‖x ⟨α.1, by omega⟩ - x (f_emb β)‖) ^ 2) ≤
            Real.exp (-Real.pi * (t * (1 + ε) ^ (-2 : ℝ)) * ‖Λ.point (vOf α - vOf β)‖ ^ 2) := by
        intro β hβ
        have hk : kOf α = kOf β := (Finset.mem_filter.mp hβ).2.symm
        have hlb := hsame_lb α β hk
        have hpt_sub : Λ.point (vOf α) - Λ.point (vOf β) = Λ.point (vOf α - vOf β) := by
          rw [← unitLatticeLinMap_int, ← unitLatticeLinMap_int, ← unitLatticeLinMap_int, ← map_sub]
          congr 1; ext i; simp
        rw [hpt_sub] at hlb
        have hlb' : (1 + ε)⁻¹ * ‖Λ.point (vOf α - vOf β)‖ ≤ R * ‖x ⟨α.1, by omega⟩ - x (f_emb β)‖ := hlb
        apply Real.exp_le_exp.mpr
        have hsq : ((1 + ε)⁻¹ * ‖Λ.point (vOf α - vOf β)‖) ^ 2 ≤
            (R * ‖x ⟨α.1, by omega⟩ - x (f_emb β)‖) ^ 2 := by
          have hnn : 0 ≤ (1 + ε)⁻¹ * ‖Λ.point (vOf α - vOf β)‖ := by positivity
          nlinarith [hlb', hnn]
        have hpow : (1 + ε) ^ (-2 : ℝ) = ((1 + ε)⁻¹) ^ 2 := by
          rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by linarith),
            Real.rpow_natCast, inv_pow]
        rw [hpow]
        have hmul : Real.pi * t * (((1 + ε)⁻¹) ^ 2 * ‖Λ.point (vOf α - vOf β)‖ ^ 2) ≤
            Real.pi * t * (R * ‖x ⟨α.1, by omega⟩ - x (f_emb β)‖) ^ 2 := by
          rw [← mul_pow]; gcongr
        linarith
      have hmap_inj : Set.InjOn (fun β : Fin n₀ => vOf α - vOf β) (sameC : Set (Fin n₀)) := by
        intro β₁ hβ₁ β₂ hβ₂ heq
        have hv : vOf β₁ = vOf β₂ := by
          have h1 := congrArg (fun u => vOf α - u) heq; simpa using h1
        have hk₁ : kOf β₁ = kOf α := (Finset.mem_filter.mp hβ₁).2
        have hk₂ : kOf β₂ = kOf α := (Finset.mem_filter.mp hβ₂).2
        exact hkv_inj β₁ β₂ (hk₁.trans hk₂.symm) hv
      calc (∑ β ∈ sameC, Real.exp (-Real.pi * t * (R * ‖x ⟨α.1, by omega⟩ - x (f_emb β)‖) ^ 2))
          ≤ ∑ β ∈ sameC, Real.exp (-Real.pi * (t * (1 + ε) ^ (-2 : ℝ)) * ‖Λ.point (vOf α - vOf β)‖ ^ 2) :=
            Finset.sum_le_sum hterm_le
        _ = ∑ v ∈ sameC.image (fun β => vOf α - vOf β),
              Real.exp (-Real.pi * (t * (1 + ε) ^ (-2 : ℝ)) * ‖Λ.point v‖ ^ 2) :=
            (Finset.sum_image (f := fun v : Fin d → ℤ =>
              Real.exp (-Real.pi * (t * (1 + ε) ^ (-2 : ℝ)) * ‖Λ.point v‖ ^ 2))
              fun β₁ hβ₁ β₂ hβ₂ heq => hmap_inj hβ₁ hβ₂ heq).symm
        _ ≤ Λ.thetaSeries (t * (1 + ε) ^ (-2 : ℝ)) :=
            (unitLattice_theta_summable Λ ht'_pos).sum_le_tsum _ fun _ _ => (Real.exp_pos _).le
    have hdiff_le :
        (∑ β ∈ diffC, Real.exp (-Real.pi * t * (R * ‖x ⟨α.1, by omega⟩ - x (f_emb β)‖) ^ 2)) ≤
          η / 2 := by
      have hsub : diffC.map f_emb ⊆
          Finset.univ.filter (fun j : Fin N => (K₀ : ℝ) * c₀ ≤ R * ‖x ⟨α.1, by omega⟩ - x j‖) := by
        intro j hj
        rw [Finset.mem_map] at hj
        obtain ⟨β, hβ, rfl⟩ := hj
        have hk_ne : kOf α ≠ kOf β := Ne.symm (Finset.mem_filter.mp hβ).2
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        have hge_LR : L_R / 2 ≤ R * ‖x ⟨α.1, by omega⟩ - x (f_emb β)‖ := by
          by_contra hlt
          push Not at hlt
          have hlt' : ‖x ⟨α.1, by omega⟩ - x (f_emb β)‖ < L_R / (2 * R) := by
            rw [lt_div_iff₀ (by positivity)]; linarith
          have hcross := A.cross_piece_hits_seam (kOf α) (kOf β) hk_ne
            (x ⟨α.1, by omega⟩) (hE_piece α (hx_in_E α))
            (x (f_emb β)) (hE_piece β (hx_in_E β))
            (le_trans hlt'.le hcross_N)
          have hα_seam : L_R / R ≤ Metric.infDist (x ⟨α.1, by omega⟩) A.seam :=
            (Finset.mem_filter.mp hα).2
          have heq : 2 * (L_R / (2 * R)) = L_R / R := by ring
          linarith
        exact le_trans hK₀_N hge_LR
      have htb := separated_tail_row_bound M hd1 (by omega) hc₀_pos hx_mem hx_sep hRad
        ⟨α.1, by omega⟩ ht0 K₀ hK₀_ge1
      calc (∑ β ∈ diffC, Real.exp (-Real.pi * t * (R * ‖x ⟨α.1, by omega⟩ - x (f_emb β)‖) ^ 2))
          = ∑ j ∈ diffC.map f_emb, Real.exp (-Real.pi * t * (R * ‖x ⟨α.1, by omega⟩ - x j‖) ^ 2) :=
            (Finset.sum_map diffC f_emb
              (fun j : Fin N => Real.exp (-Real.pi * t * (R * ‖x ⟨α.1, by omega⟩ - x j‖) ^ 2))).symm
        _ ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin N => (K₀ : ℝ) * c₀ ≤ R * ‖x ⟨α.1, by omega⟩ - x j‖),
              Real.exp (-Real.pi * t * (R * ‖x ⟨α.1, by omega⟩ - x j‖) ^ 2) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => (Real.exp_pos _).le
        _ ≤ C_ann * Real.exp (-Real.pi * t * c₀ ^ 2 * (K₀ : ℝ) ^ 2 / 2) * S_t := htb
        _ ≤ η / 2 := hK₀_tail
    linarith
  dsimp only [gaussH]
  let O_N : Finset (Fin N) := Finset.univ \ I_N
  have hdisj_IO : Disjoint I_N O_N := disjoint_sdiff_self_right
  have hun_IO : I_N ∪ O_N = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ I_N)
  have hsum_split :
      (∑ i : Fin N, ∑ j : Fin N, Real.exp (-Real.pi * t * (R * ‖x i - x j‖) ^ 2)) =
      (∑ i ∈ I_N, ∑ j ∈ I_N, Real.exp (-Real.pi * t * (R * ‖x i - x j‖) ^ 2)) +
      (∑ i ∈ I_N, ∑ j ∈ O_N, Real.exp (-Real.pi * t * (R * ‖x i - x j‖) ^ 2)) +
      (∑ i ∈ O_N, ∑ j : Fin N, Real.exp (-Real.pi * t * (R * ‖x i - x j‖) ^ 2)) := by
    have houter : (∑ i : Fin N, ∑ j : Fin N, Real.exp (-Real.pi * t * (R * ‖x i - x j‖) ^ 2)) =
        (∑ i ∈ I_N, ∑ j : Fin N, Real.exp (-Real.pi * t * (R * ‖x i - x j‖) ^ 2)) +
        (∑ i ∈ O_N, ∑ j : Fin N, Real.exp (-Real.pi * t * (R * ‖x i - x j‖) ^ 2)) := by
      rw [← Finset.sum_union hdisj_IO, hun_IO]
    have h1 : (∑ i ∈ I_N, ∑ j : Fin N, Real.exp (-Real.pi * t * (R * ‖x i - x j‖) ^ 2)) =
        (∑ i ∈ I_N, ∑ j ∈ I_N, Real.exp (-Real.pi * t * (R * ‖x i - x j‖) ^ 2)) +
        (∑ i ∈ I_N, ∑ j ∈ O_N, Real.exp (-Real.pi * t * (R * ‖x i - x j‖) ^ 2)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_union hdisj_IO, hun_IO]
    rw [houter, h1]
  rw [hsum_split]
  have hA : (∑ i ∈ I_N, ∑ j ∈ I_N, Real.exp (-Real.pi * t * (R * ‖x i - x j‖) ^ 2)) ≤
      (N : ℝ) * (Λ.thetaSeries (t * (1 + ε) ^ (-2 : ℝ)) + η / 2) := by
    rw [Finset.sum_map]
    have hle_I : (I_ret.card : ℝ) ≤ (N : ℝ) := by
      have h1 : I_ret.card ≤ n₀ := by simpa using Finset.card_le_univ I_ret
      exact_mod_cast le_trans h1 hn₀_le
    have hth_nn : 0 ≤ Λ.thetaSeries (t * (1 + ε) ^ (-2 : ℝ)) + η / 2 := by
      have h1 : 0 ≤ Λ.thetaSeries (t * (1 + ε) ^ (-2 : ℝ)) :=
        tsum_nonneg fun _ => (Real.exp_pos _).le
      linarith
    calc (∑ α ∈ I_ret, ∑ j ∈ I_N, Real.exp (-Real.pi * t * (R * ‖x (f_emb α) - x j‖) ^ 2))
        ≤ ∑ _α ∈ I_ret, (Λ.thetaSeries (t * (1 + ε) ^ (-2 : ℝ)) + η / 2) :=
          Finset.sum_le_sum fun α hα => hint_row α hα
      _ = (I_ret.card : ℝ) * (Λ.thetaSeries (t * (1 + ε) ^ (-2 : ℝ)) + η / 2) := by
          simp [Finset.sum_const]; ring
      _ ≤ (N : ℝ) * (Λ.thetaSeries (t * (1 + ε) ^ (-2 : ℝ)) + η / 2) := by gcongr
  have hB : (∑ i ∈ I_N, ∑ j ∈ O_N, Real.exp (-Real.pi * t * (R * ‖x i - x j‖) ^ 2)) ≤
      (O_N.card : ℝ) * C_row := by
    rw [Finset.sum_comm]
    calc (∑ j ∈ O_N, ∑ i ∈ I_N, Real.exp (-Real.pi * t * (R * ‖x i - x j‖) ^ 2))
        ≤ ∑ j ∈ O_N, ∑ i : Fin N, Real.exp (-Real.pi * t * (R * ‖x j - x i‖) ^ 2) := by
          refine Finset.sum_le_sum fun j _ => ?_
          have hsym : (∑ i ∈ I_N, Real.exp (-Real.pi * t * (R * ‖x i - x j‖) ^ 2)) =
              ∑ i ∈ I_N, Real.exp (-Real.pi * t * (R * ‖x j - x i‖) ^ 2) :=
            Finset.sum_congr rfl fun i _ => by rw [norm_sub_rev]
          rw [hsym]
          exact Finset.sum_le_univ_sum_of_nonneg fun _ => (Real.exp_pos _).le
      _ ≤ ∑ _j ∈ O_N, C_row := Finset.sum_le_sum fun j _ => hrow_all j
      _ = (O_N.card : ℝ) * C_row := by simp [Finset.sum_const]
  have hC : (∑ i ∈ O_N, ∑ j : Fin N, Real.exp (-Real.pi * t * (R * ‖x i - x j‖) ^ 2)) ≤
      (O_N.card : ℝ) * C_row := by
    calc (∑ i ∈ O_N, ∑ j : Fin N, Real.exp (-Real.pi * t * (R * ‖x i - x j‖) ^ 2))
        ≤ ∑ _i ∈ O_N, C_row := Finset.sum_le_sum fun i _ => hrow_all i
      _ = (O_N.card : ℝ) * C_row := by simp [Finset.sum_const]
  have htot := add_le_add (add_le_add hA hB) hC
  calc (1 / (N : ℝ)) * _
      ≤ (1 / (N : ℝ)) * ((N : ℝ) * (Λ.thetaSeries (t * (1 + ε) ^ (-2 : ℝ)) + η / 2) +
          (O_N.card : ℝ) * C_row + (O_N.card : ℝ) * C_row) := by gcongr
    _ = (Λ.thetaSeries (t * (1 + ε) ^ (-2 : ℝ)) + η / 2) +
          2 * C_row * ((O_N.card : ℝ) / (N : ℝ)) := by
          field_simp [hN_posR.ne']; ring
    _ ≤ (Λ.thetaSeries (t * (1 + ε) ^ (-2 : ℝ)) + η / 2) +
          2 * C_row * (C_bdry / L_R) := by gcongr
    _ ≤ (Λ.thetaSeries (t * (1 + ε) ^ (-2 : ℝ)) + η / 2) + η / 2 := by linarith [hbdry_N]
    _ = Λ.thetaSeries (t * (1 + ε) ^ (-2 : ℝ)) + η := by ring

/-- Lemma 4.1(3) (eq. 4.2): pointwise `limsup` bound `H_N(t) ≤ Θ_Λ(t (1 + ε)^(-2)) + η`
for the patch-lattice configurations constructed by `patch_recovery_build_N`. -/
private lemma patch_recovery_limsup {d m : ℕ} (M : HomogeneousManifold d m) (Λ : UnitLattice d)
    (hd : 2 ≤ d) {ρ c₀ ε C_omit : ℝ} (hρ_pos : 0 < ρ) (hc₀_pos : 0 < c₀)
    (hc₀_le_rad : c₀ ≤ M.ahlforsRadius) (hε0 : 0 < ε) (hε4 : ε < 1 / 4) (hC_omit_pos : 0 < C_omit)
    (N₀ : ℕ) (hN₀_ge2 : 2 ≤ N₀)
    (X_hi : ∀ N : ℕ, N₀ ≤ N → Config M.carrier N)
    (n0_hi : ∀ N : ℕ, N₀ ≤ N → ℕ)
    (hn0_hi : ∀ N (hN : N₀ ≤ N), n0_hi N hN ≤ N)
    (kOf_hi : ∀ N (hN : N₀ ≤ N), Fin (n0_hi N hN) → Fin (M.atlas ε hε0 (by linarith)).numCharts)
    (vOf_hi : ∀ N (hN : N₀ ≤ N), Fin (n0_hi N hN) → (Fin d → ℤ))
    (E_hi : ∀ N (hN : N₀ ≤ N), Fin (n0_hi N hN) → Set (Euc m))
    (hsep_hi : ∀ N (hN : N₀ ≤ N) (i j : Fin N), i ≠ j → c₀ ≤ microScale M.vol d N * ‖(X_hi N hN).1 i - (X_hi N hN).1 j‖)
    (hE_meas_hi : ∀ N (hN : N₀ ≤ N) (α : Fin (n0_hi N hN)), MeasurableSet (E_hi N hN α))
    (hE_piece_hi : ∀ N (hN : N₀ ≤ N) (α : Fin (n0_hi N hN)), E_hi N hN α ⊆ (M.atlas ε hε0 (by linarith)).piece (kOf_hi N hN α))
    (hE_disj_hi : ∀ N (hN : N₀ ≤ N), Pairwise (fun α β : Fin (n0_hi N hN) => Disjoint (E_hi N hN α) (E_hi N hN β)))
    (hE_vol_hi : ∀ N (hN : N₀ ≤ N) (α : Fin (n0_hi N hN)), M.volMeasure (E_hi N hN α) = ENNReal.ofReal (M.vol / (N : ℝ)))
    (hx_in_hi : ∀ N (hN : N₀ ≤ N) (α : Fin (n0_hi N hN)), (X_hi N hN).1 ⟨α.1, by have := hn0_hi N hN; omega⟩ ∈ E_hi N hN α)
    (hE_diam_hi : ∀ N (hN : N₀ ≤ N) (α : Fin (n0_hi N hN)), ∀ y ∈ E_hi N hN α,
      microScale M.vol d N * ‖y - (X_hi N hN).1 ⟨α.1, by have := hn0_hi N hN; omega⟩‖ ≤ 2 * ρ)
    (hkv_inj_hi : ∀ N (hN : N₀ ≤ N) (α β : Fin (n0_hi N hN)), kOf_hi N hN α = kOf_hi N hN β → vOf_hi N hN α = vOf_hi N hN β → α = β)
    (hsame_lb_hi : ∀ N (hN : N₀ ≤ N) (α β : Fin (n0_hi N hN)), kOf_hi N hN α = kOf_hi N hN β →
      (1 + ε)⁻¹ * ‖Λ.point (vOf_hi N hN α) - Λ.point (vOf_hi N hN β)‖ ≤
        microScale M.vol d N * ‖(X_hi N hN).1 ⟨α.1, by have := hn0_hi N hN; omega⟩ - (X_hi N hN).1 ⟨β.1, by have := hn0_hi N hN; omega⟩‖)
    (hmN_hi : ∀ N (hN : N₀ ≤ N), ((N - n0_hi N hN : ℕ) : ℝ) ≤ C_omit * ((N : ℝ) / microScale M.vol d N))
    (X : ∀ N : ℕ, Config M.carrier N)
    (hX_eq : ∀ N (hN : N₀ ≤ N), X N = X_hi N hN)
    {t η : ℝ} (ht0 : 0 < t) (hη0 : 0 < η) :
    ∀ᶠ N : ℕ in atTop,
      gaussH M.vol d (X N).1 t ≤ Λ.thetaSeries (t * (1 + ε) ^ (-2 : ℝ)) + η := by
  have hd_pos : 0 < d := by omega
  have hd_posR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
  let A := M.atlas ε hε0 (by linarith)
  let C_ann : ℝ := M.ahlforsUpperConst / M.ahlforsLowerConst * 2 ^ d
  let S_t : ℝ := ∑' k : ℕ, ((k : ℝ) + 2) ^ d * Real.exp (-Real.pi * t * c₀ ^ 2 / 2 * (k : ℝ) ^ 2)
  have hS_t_nn : 0 ≤ S_t := tsum_nonneg fun _ => by positivity
  let C_row : ℝ := 1 + C_ann * S_t
  have hC_row_pos : 0 < C_row := by
    have := M.ahlforsUpperConst_pos; have := M.ahlforsLowerConst_pos; positivity
  have hR_tendsto : Tendsto (fun N : ℕ => microScale M.vol d N) atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    let B : ℝ := max b 1
    refine ⟨Nat.ceil (M.vol * B ^ d) + 1, fun N hN => ?_⟩
    have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hN_ge : M.vol * B ^ d ≤ (N : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast (by omega : Nat.ceil (M.vol * B ^ d) ≤ N))
    have hpow : B ^ (d : ℝ) ≤ (microScale M.vol d N) ^ (d : ℝ) := by
      rw [Real.rpow_natCast, microScale_rpow_d M.vol_pos hd_pos (by omega)]
      rw [le_div_iff₀ M.vol_pos]; linarith
    have hR_pos : 0 < microScale M.vol d N := microScale_pos M.vol_pos (by omega)
    exact le_trans (le_max_left b 1)
      ((Real.rpow_le_rpow_iff hB_pos.le hR_pos.le hd_posR).mp hpow)
  have hev_cross : ∀ᶠ N : ℕ in atTop,
      Real.sqrt (microScale M.vol d N) / (2 * microScale M.vol d N) ≤ A.crossRadius := by
    filter_upwards [hR_tendsto.eventually_ge_atTop (max 1 ((1 / (2 * A.crossRadius)) ^ 2 + 1))] with N hR
    have hR_pos : 0 < microScale M.vol d N := lt_of_lt_of_le zero_lt_one (le_trans (le_max_left _ _) hR)
    have hsq : 1 / (2 * A.crossRadius) ≤ Real.sqrt (microScale M.vol d N) := by
      refine (Real.le_sqrt (by have := A.crossRadius_pos; positivity) hR_pos.le).mpr ?_
      linarith [le_max_right (1 : ℝ) ((1 / (2 * A.crossRadius)) ^ 2 + 1)]
    have h1 : Real.sqrt (microScale M.vol d N) / (2 * microScale M.vol d N) =
        1 / (2 * Real.sqrt (microScale M.vol d N)) := by
      have hsq_pos : 0 < Real.sqrt (microScale M.vol d N) := Real.sqrt_pos.mpr hR_pos
      have hm : Real.sqrt (microScale M.vol d N) * Real.sqrt (microScale M.vol d N) =
          microScale M.vol d N := Real.mul_self_sqrt hR_pos.le
      field_simp [hR_pos.ne', hsq_pos.ne']; linarith
    rw [h1, div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ (by have := A.crossRadius_pos; positivity)] at hsq
    linarith
  let C_bdry : ℝ := C_omit + A.seamConst * (1 + 2 * ρ) / M.vol
  have hev_bdry : ∀ᶠ N : ℕ in atTop,
      2 * C_row * (C_bdry / Real.sqrt (microScale M.vol d N)) ≤ η / 2 := by
    let B : ℝ := max 1 ((4 * C_row * C_bdry / η) ^ 2 + 1)
    filter_upwards [hR_tendsto.eventually_ge_atTop B] with N hR
    have hR_pos : 0 < microScale M.vol d N :=
      lt_of_lt_of_le zero_lt_one (le_trans (le_max_left _ _) hR)
    have hCbdry_nn : 0 ≤ C_bdry := by
      dsimp only [C_bdry]; have := A.seamConst_pos; have := M.vol_pos; positivity
    have hsq : 4 * C_row * C_bdry / η ≤ Real.sqrt (microScale M.vol d N) := by
      refine (Real.le_sqrt (by positivity) hR_pos.le).mpr ?_
      linarith [le_max_right (1 : ℝ) ((4 * C_row * C_bdry / η) ^ 2 + 1)]
    have hsq_pos : 0 < Real.sqrt (microScale M.vol d N) := Real.sqrt_pos.mpr hR_pos
    rw [show 2 * C_row * (C_bdry / Real.sqrt (microScale M.vol d N)) =
        (2 * C_row * C_bdry) / Real.sqrt (microScale M.vol d N) by ring,
      div_le_iff₀ hsq_pos]
    rw [div_le_iff₀ hη0] at hsq
    linarith
  have hex_K₀ : ∃ K₀ : ℕ, 1 ≤ K₀ ∧
      C_ann * Real.exp (-Real.pi * t * c₀ ^ 2 * (K₀ : ℝ) ^ 2 / 2) * S_t ≤ η / 2 := by
    have htend : Tendsto (fun K : ℕ =>
        C_ann * Real.exp (-Real.pi * t * c₀ ^ 2 * (K : ℝ) ^ 2 / 2) * S_t) atTop (nhds 0) := by
      have h1 : Tendsto (fun K : ℕ => -Real.pi * t * c₀ ^ 2 * (K : ℝ) ^ 2 / 2) atTop atBot := by
        have ha : 0 < Real.pi * t * c₀ ^ 2 / 2 := by positivity
        have hsq : Tendsto (fun K : ℕ => (K : ℝ) ^ 2) atTop atTop :=
          (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop
        have hmul : Tendsto (fun K : ℕ => -(Real.pi * t * c₀ ^ 2 / 2) * (K : ℝ) ^ 2) atTop atBot :=
          Filter.Tendsto.const_mul_atTop_of_neg (by linarith) hsq
        exact hmul.congr fun K => by ring
      have h2 : Tendsto (fun K : ℕ => Real.exp (-Real.pi * t * c₀ ^ 2 * (K : ℝ) ^ 2 / 2)) atTop (nhds 0) :=
        Real.tendsto_exp_atBot.comp h1
      simpa using (h2.const_mul C_ann).mul_const S_t
    obtain ⟨K, hK⟩ := (tendsto_order.mp htend).2 (η / 2) (by linarith) |>.exists_forall_of_atTop
    exact ⟨max K 1, le_max_right _ _, (hK (max K 1) (le_max_left _ _)).le⟩
  obtain ⟨K₀, hK₀_ge1, hK₀_tail⟩ := hex_K₀
  have hev_K₀ : ∀ᶠ N : ℕ in atTop,
      (K₀ : ℝ) * c₀ ≤ Real.sqrt (microScale M.vol d N) / 2 := by
    filter_upwards [hR_tendsto.eventually_ge_atTop ((2 * (K₀ : ℝ) * c₀) ^ 2 + 1)] with N hR
    have hR_nn : 0 ≤ microScale M.vol d N := le_trans (by positivity) hR
    have hsq : 2 * (K₀ : ℝ) * c₀ ≤ Real.sqrt (microScale M.vol d N) :=
      (Real.le_sqrt (by positivity) hR_nn).mpr (by linarith)
    linarith
  filter_upwards [Filter.eventually_ge_atTop N₀, hR_tendsto.eventually_ge_atTop 1,
    hev_cross, hev_bdry, hev_K₀] with N hN hR_ge1 hcross_N hbdry_N hK₀_N
  rw [hX_eq N hN]
  exact patch_recovery_limsup_step M Λ hd (by omega) (hn0_hi N hN) hρ_pos hc₀_pos hc₀_le_rad
    hε0 hε4 hC_omit_pos ht0 hη0 hR_ge1 hcross_N K₀ hK₀_ge1 hK₀_N hK₀_tail hbdry_N
    (X_hi N hN).1 (X_hi N hN).2.1 (hsep_hi N hN) (kOf_hi N hN) (vOf_hi N hN) (E_hi N hN)
    (hE_meas_hi N hN) (hE_piece_hi N hN) (hE_disj_hi N hN) (hE_vol_hi N hN)
    (hx_in_hi N hN) (hE_diam_hi N hN) (hkv_inj_hi N hN) (hsame_lb_hi N hN) (hmN_hi N hN)

/-- Combined Lemmas 4.1 and 4.2: for every `HomogeneousManifold d m` (`d ≥ 2`) and
`UnitLattice d`, there exist universal constants `c₀, C₃ > 0` (independent of `ε, N`) such that
for every `ε ∈ (0, 1/4)` there exist `C₄ > 0`, `N₀ ≥ 2`, and configurations `X : ∀ N, Config M.carrier N`
satisfying the small-`t` mixed-Hessian bound (eq. 4.4), the large-`t` exponential bound (eq. 4.5),
and the pointwise `limsup` bound `H_N(t) ≤ Θ_Λ(t (1 + ε)^(-2)) + o(1)` (eq. 4.2). -/
theorem patch_recovery_exists {d m : ℕ} (M : HomogeneousManifold d m) (Λ : UnitLattice d)
    (hd : 2 ≤ d) :
    ∃ (c₀ C₃ : ℝ), 0 < c₀ ∧ 0 < C₃ ∧
      ∀ (ε : ℝ), 0 < ε → ε < 1 / 4 →
        ∃ (C₄ : ℝ) (N₀ : ℕ), 0 < C₄ ∧ 2 ≤ N₀ ∧
          ∃ (X : ∀ N : ℕ, Config M.carrier N),
            (∀ N : ℕ, N₀ ≤ N → ∀ t : ℝ, 0 < t → t ≤ 1 →
              gaussD M.volMeasure M.basePoint M.vol d (X N).1 t ≤
                C₃ * t ^ (1 - (d : ℝ) / 2) +
                (C₄ / microScale M.vol d N) * min (N : ℝ) (t ^ (-(d : ℝ) / 2))) ∧
            (∀ N : ℕ, N₀ ≤ N → ∀ t : ℝ, 1 ≤ t →
              gaussH M.vol d (X N).1 t - 1 ≤ C₃ * Real.exp (-Real.pi * c₀ ^ 2 * t / 2)) ∧
            (∀ t : ℝ, 0 < t → ∀ η : ℝ, 0 < η →
              ∀ᶠ N : ℕ in atTop,
                gaussH M.vol d (X N).1 t ≤ Λ.thetaSeries (t * (1 + ε) ^ (-2 : ℝ)) + η) := by
  have hd1 : 1 ≤ d := by omega
  have hd_pos : 0 < d := by omega
  have hd_posR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
  obtain ⟨ρ, hρ_pos, hρ_diam⟩ := unitLatticeCell_diam_bound Λ
  obtain ⟨ℓ, hℓ_pos, hℓ_sep⟩ := unitLattice_min_dist_pos Λ
  obtain ⟨C₀, hC₀_pos, _, hB_bound⟩ := (t01_charts_row_integral_and_bochner.2.2.1 d m M hd).2.1
  let c₀ : ℝ := min (ℓ / 2) (min 1 (min M.ahlforsRadius
    ((1 / (4 * M.ahlforsUpperConst)) ^ (1 / (d : ℝ)))))
  have hc₀_pos : 0 < c₀ := by
    have hrad := M.ahlforsRadius_pos
    have hup := M.ahlforsUpperConst_pos
    exact lt_min (by positivity) (lt_min zero_lt_one (lt_min hrad (Real.rpow_pos_of_pos (by positivity) _)))
  have hc₀_le_half_ell : c₀ ≤ ℓ / 2 := min_le_left _ _
  have hc₀_le_one : c₀ ≤ 1 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hc₀_le_rad : c₀ ≤ M.ahlforsRadius :=
    le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
  have hc₀_vol : M.ahlforsUpperConst * c₀ ^ d < 1 / 2 := by
    have hc_le : c₀ ≤ (1 / (4 * M.ahlforsUpperConst)) ^ (1 / (d : ℝ)) :=
      le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
    have hpow : c₀ ^ d ≤ 1 / (4 * M.ahlforsUpperConst) := by
      calc c₀ ^ d = c₀ ^ (d : ℝ) := (Real.rpow_natCast c₀ d).symm
        _ ≤ ((1 / (4 * M.ahlforsUpperConst)) ^ (1 / (d : ℝ))) ^ (d : ℝ) :=
            Real.rpow_le_rpow hc₀_pos.le hc_le hd_posR.le
        _ = (1 / (4 * M.ahlforsUpperConst)) ^ ((1 / (d : ℝ)) * (d : ℝ)) :=
            (Real.rpow_mul (by have := M.ahlforsUpperConst_pos; positivity) _ _).symm
        _ = 1 / (4 * M.ahlforsUpperConst) := by
            rw [one_div_mul_cancel hd_posR.ne', Real.rpow_one]
    have hmul : M.ahlforsUpperConst * c₀ ^ d ≤ 1 / 4 := by
      have hA := M.ahlforsUpperConst_pos
      calc M.ahlforsUpperConst * c₀ ^ d ≤ M.ahlforsUpperConst * (1 / (4 * M.ahlforsUpperConst)) := by gcongr
        _ = 1 / 4 := by field_simp [hA.ne']
    linarith
  obtain ⟨C', hC'_pos, hsmall_row⟩ := separated_small_t_row_bound M hd hc₀_pos
  let D_cell : ℝ := 2 * ρ
  let C_hess : ℝ := 10 * Real.pi * D_cell ^ 2 * Real.exp (2 * Real.pi * D_cell ^ 2)
  let C_ret : ℝ := 2 * C_hess * C' * (4 : ℝ) ^ ((d : ℝ) / 2)
  let C_tail : ℝ := (M.ahlforsUpperConst / M.ahlforsLowerConst * 2 ^ d) *
    ∑' k : ℕ, ((k : ℝ) + 2) ^ d * Real.exp (-Real.pi * c₀ ^ 2 / 2 * (k : ℝ) ^ 2)
  let C₃ : ℝ := max (max C_ret C_tail) 1
  have hC₃_pos : 0 < C₃ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨c₀, C₃, hc₀_pos, hC₃_pos, ?_⟩
  intro ε hε0 hε4
  let A := M.atlas ε hε0 (by linarith)
  let S₀ : ℝ := 4 * ρ + 4
  let R_min : ℝ := max 1 (2 / A.crossRadius)
  have hR_min_pos : 0 < R_min := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let N₀ : ℕ := max 2 (Nat.ceil (M.vol * R_min ^ d) + 1)
  have hN₀_ge2 : 2 ≤ N₀ := le_max_left _ _
  have hR_ge_min : ∀ N : ℕ, N₀ ≤ N → R_min ≤ microScale M.vol d N := by
    intro N hN
    have hN_ge : M.vol * R_min ^ d ≤ (N : ℝ) := by
      have h1 : Nat.ceil (M.vol * R_min ^ d) ≤ N := le_trans (by omega : _ ≤ N₀) hN
      exact le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
    have hpow : R_min ^ (d : ℝ) ≤ (microScale M.vol d N) ^ (d : ℝ) := by
      rw [Real.rpow_natCast, microScale_rpow_d M.vol_pos hd_pos (by omega)]
      rw [le_div_iff₀ M.vol_pos]; linarith
    have hR_pos : 0 < microScale M.vol d N := microScale_pos M.vol_pos (by omega)
    exact (Real.rpow_le_rpow_iff hR_min_pos.le hR_pos.le hd_posR).mp hpow
  let C_omit : ℝ := A.seamConst * (S₀ + 2 * ρ) / M.vol
  have hC_omit_pos : 0 < C_omit := by
    have := A.seamConst_pos; have := M.vol_pos; positivity
  let C₄ : ℝ := 4 * (C' + C₀) * C_omit
  have hC₄_pos : 0 < C₄ := by positivity
  -- Build single-`N` configs for all `N ≥ N₀` via `patch_recovery_build_N`
  have hbuild : ∀ N : ℕ, N₀ ≤ N →
      ∃ (X : Config M.carrier N) (n₀ : ℕ) (hn₀ : n₀ ≤ N)
        (kOf : Fin n₀ → Fin A.numCharts) (vOf : Fin n₀ → (Fin d → ℤ))
        (E : Fin n₀ → Set (Euc m)),
        (∀ i j : Fin N, i ≠ j → c₀ ≤ microScale M.vol d N * ‖X.1 i - X.1 j‖) ∧
        (∀ α, MeasurableSet (E α)) ∧
        (∀ α, E α ⊆ A.piece (kOf α)) ∧
        Pairwise (fun α β => Disjoint (E α) (E β)) ∧
        (∀ α, M.volMeasure (E α) = ENNReal.ofReal (M.vol / (N : ℝ))) ∧
        (∀ α, X.1 ⟨α.1, by omega⟩ ∈ E α) ∧
        (∀ α, ∀ y ∈ E α, microScale M.vol d N * ‖y - X.1 ⟨α.1, by omega⟩‖ ≤ 2 * ρ) ∧
        (∀ α β : Fin n₀, kOf α = kOf β → vOf α = vOf β → α = β) ∧
        (∀ α β : Fin n₀, kOf α = kOf β →
          (1 + ε)⁻¹ * ‖Λ.point (vOf α) - Λ.point (vOf β)‖ ≤
            microScale M.vol d N * ‖X.1 ⟨α.1, by omega⟩ - X.1 ⟨β.1, by omega⟩‖) ∧
        (M.volMeasure (M.carrier \ ⋃ α : Fin n₀, E α)).toReal ≤ C_omit * M.vol / microScale M.vol d N ∧
        ((N - n₀ : ℕ) : ℝ) ≤ C_omit * ((N : ℝ) / microScale M.vol d N) := by
    intro N hN
    have hR1 : 1 ≤ microScale M.vol d N := le_trans (le_max_left _ _) (hR_ge_min N hN)
    have hR_cross : 2 / microScale M.vol d N ≤ A.crossRadius := by
      have h2 : 2 / A.crossRadius ≤ microScale M.vol d N := le_trans (le_max_right _ _) (hR_ge_min N hN)
      have hRpos : 0 < microScale M.vol d N := lt_of_lt_of_le zero_lt_one hR1
      rw [div_le_iff₀ hRpos]
      rw [div_le_iff₀ A.crossRadius_pos] at h2
      linarith
    exact patch_recovery_build_N M Λ hd (by omega) hρ_pos hρ_diam hℓ_sep hc₀_pos
      hc₀_le_half_ell hc₀_le_one hc₀_vol hε0 hε4 hR1 hR_cross
  choose X_hi n0_hi hn0_hi kOf_hi vOf_hi E_hi hsep_hi hE_meas_hi hE_piece_hi hE_disj_hi hE_vol_hi
    hx_in_hi hE_diam_hi hkv_inj_hi hsame_lb_hi hMomit_hi hmN_hi using hbuild
  let X : ∀ N : ℕ, Config M.carrier N := fun N =>
    if h : N₀ ≤ N then X_hi N h else Classical.choice (config_nonempty M hd1 N)
  refine ⟨C₄, N₀, hC₄_pos, hN₀_ge2, X, ?_, ?_, ?_⟩
  · -- (1) Small-`t` bound (eq. 4.4)
    intro N hN t ht0 ht1
    have hXN : X N = X_hi N hN := by simp only [X, hN, ↓reduceDIte]
    rw [hXN]
    have hR1 : 1 ≤ microScale M.vol d N := le_trans (le_max_left _ _) (hR_ge_min N hN)
    have hRad : c₀ / (2 * microScale M.vol d N) ≤ M.ahlforsRadius := by
      calc c₀ / (2 * microScale M.vol d N) ≤ c₀ / 1 := by gcongr; linarith
        _ = c₀ := div_one c₀
        _ ≤ M.ahlforsRadius := hc₀_le_rad
    have hE_subM : ∀ α : Fin (n0_hi N hN), E_hi N hN α ⊆ M.carrier := fun α =>
      Set.Subset.trans (hE_piece_hi N hN α) (fun y hy => A.piece_cover ▸ Set.mem_iUnion.mpr ⟨_, hy⟩)
    have hstep := patch_recovery_small_t_bound M (by omega) (hn0_hi N hN) (_c₀ := c₀)
      hρ_pos hC₀_pos hC'_pos hC_omit_pos
      (hB_bound N (by omega)) (X_hi N hN).1 (X_hi N hN).2.1
      (fun t' ht'0 ht'1 i => hsmall_row N (by omega) (X_hi N hN).1 (X_hi N hN).2.1 (hsep_hi N hN) hRad t' ht'0 ht'1 i)
      (E_hi N hN) (hE_meas_hi N hN) hE_subM (hE_disj_hi N hN) (hE_vol_hi N hN)
      (hE_diam_hi N hN) (hMomit_hi N hN) (hmN_hi N hN) ht0 ht1
    have hC_le : C_ret ≤ C₃ := le_trans (le_max_left _ _) (le_max_left _ _)
    have h1 : C_ret * t ^ (1 - (d : ℝ) / 2) ≤ C₃ * t ^ (1 - (d : ℝ) / 2) :=
      mul_le_mul_of_nonneg_right hC_le (Real.rpow_nonneg ht0.le _)
    dsimp only [C₄]
    linarith
  · -- (2) Large-`t` bound (eq. 4.5)
    intro N hN t ht1
    have hXN : X N = X_hi N hN := by simp only [X, hN, ↓reduceDIte]
    rw [hXN]
    have hR1 : 1 ≤ microScale M.vol d N := le_trans (le_max_left _ _) (hR_ge_min N hN)
    have hRad : c₀ / (2 * microScale M.vol d N) ≤ M.ahlforsRadius := by
      calc c₀ / (2 * microScale M.vol d N) ≤ c₀ / 1 := by gcongr; linarith
        _ = c₀ := div_one c₀
        _ ≤ M.ahlforsRadius := hc₀_le_rad
    have hlt := separated_large_t_bound M hd1 (by omega) hc₀_pos (X_hi N hN).2.1
      (hsep_hi N hN) hRad ht1
    have hC_le : C_tail ≤ C₃ := le_trans (le_max_right _ _) (le_max_left _ _)
    calc gaussH M.vol d (X_hi N hN).1 t - 1
        ≤ C_tail * Real.exp (-Real.pi * c₀ ^ 2 * t / 2) := hlt
      _ ≤ C₃ * Real.exp (-Real.pi * c₀ ^ 2 * t / 2) := by gcongr
  · -- (3) Pointwise `limsup` bound (eq. 4.2)
    intro t ht0 η hη0
    exact patch_recovery_limsup M Λ hd hρ_pos hc₀_pos hc₀_le_rad hε0 hε4 hC_omit_pos N₀ hN₀_ge2
      X_hi n0_hi hn0_hi kOf_hi vOf_hi E_hi hsep_hi hE_meas_hi hE_piece_hi hE_disj_hi hE_vol_hi
      hx_in_hi hE_diam_hi hkv_inj_hi hsame_lb_hi hmN_hi X (fun N hN => by simp only [X, hN, ↓reduceDIte])
      ht0 hη0

end SphericalCrystallization
