-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SphericalCrystallization.Manifold.Defs
public import SphericalCrystallization.Manifold.Geodesic
public import SphericalCrystallization.Manifold.Tangent
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.TangentCone.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

/-!
# Shortest paths, their initial velocities, and the tangent spaces

On a compact submanifold points with finite geodesic distance are joined by a shortest path of constant
speed. Because geodesic and chordal distances agree to third order, such a path has a velocity at its
initial point, and this velocity differs from the chord by a term of second order.
-/

public section

namespace SphericalCrystallization

open scoped Topology ENNReal
open MeasureTheory Filter

variable {d m : ℕ} {M : Set (Euc m)}

theorem geodesicDist_le_eVariationOn {γ : ℝ → Euc m} {a b : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn γ (Set.Icc a b)) (hm : Set.MapsTo γ (Set.Icc a b) M) :
    geodesicDist M (γ a) (γ b) ≤ eVariationOn γ (Set.Icc a b) := by
  have hφ : Set.MapsTo (fun τ : ℝ => a + τ * (b - a)) (Set.Icc 0 1) (Set.Icc a b) := fun τ hτ =>
    ⟨by nlinarith [hτ.1], by nlinarith [hτ.2]⟩
  have hp : IsPathIn M (γ a) (γ b) (γ ∘ fun τ : ℝ => a + τ * (b - a)) :=
    ⟨hc.comp (by fun_prop) hφ, hm.comp hφ, by simp, by simp⟩
  refine (iInf₂_le _ hp).trans (eVariationOn.comp_le_of_monotoneOn γ _ (fun s _ t _ hst => ?_) hφ)
  have : 0 ≤ (t - s) * (b - a) := mul_nonneg (by linarith) (by linarith)
  linarith

theorem exists_path_lt {x y : Euc m} {c : ℝ≥0∞} (h : geodesicDist M x y < c) :
    ∃ γ : ℝ → Euc m, IsPathIn M x y γ ∧ eVariationOn γ (Set.Icc 0 1) < c := by
  unfold geodesicDist at h
  obtain ⟨γ, h⟩ := iInf_lt_iff.mp h
  obtain ⟨hγ, h⟩ := iInf_lt_iff.mp h
  exact ⟨γ, hγ, h⟩

/-- The geodesic distance is continuous on `M × M`, also where it is infinite. -/
theorem GraphSystem.continuousOn_geodesicDist (𝔾 : GraphSystem d M) :
    ContinuousOn (fun p : Euc m × Euc m => geodesicDist M p.1 p.2) (M ×ˢ M) := by
  obtain ⟨C, ρ, hC, hρ, hle⟩ := 𝔾.exists_geodesicDist_le
  rintro ⟨x₀, y₀⟩ ⟨hx₀, hy₀⟩
  simp only at hx₀ hy₀
  set e : Euc m × Euc m → ℝ≥0∞ := fun p =>
    ENNReal.ofReal (‖p.1 - x₀‖ * (1 + C * ‖p.1 - x₀‖ ^ 2)) +
      ENNReal.ofReal (‖p.2 - y₀‖ * (1 + C * ‖p.2 - y₀‖ ^ 2)) with he
  have he0 : Tendsto e (𝓝[M ×ˢ M] (x₀, y₀)) (𝓝 0) := by
    have g : ∀ f : Euc m × Euc m → ℝ, Continuous f → Continuous fun p => ENNReal.ofReal (f p) :=
      fun f hf => ENNReal.continuous_ofReal.comp hf
    have h1 : Continuous e := by
      rw [he]
      exact (g (fun p => ‖p.1 - x₀‖ * (1 + C * ‖p.1 - x₀‖ ^ 2)) (by fun_prop)).add
        (g (fun p => ‖p.2 - y₀‖ * (1 + C * ‖p.2 - y₀‖ ^ 2)) (by fun_prop))
    have h2 : e (x₀, y₀) = 0 := by simp [he]
    rw [← h2]
    exact h1.continuousWithinAt.tendsto
  have hnear : ∀ᶠ p in 𝓝[M ×ˢ M] (x₀, y₀), geodesicDist M p.1 p.2 ≤ geodesicDist M x₀ y₀ + e p ∧
      geodesicDist M x₀ y₀ ≤ geodesicDist M p.1 p.2 + e p := by
    have h1 : ∀ᶠ p in 𝓝[M ×ˢ M] (x₀, y₀), ‖p.1 - x₀‖ < ρ ∧ ‖p.2 - y₀‖ < ρ := by
      refine nhdsWithin_le_nhds ?_
      have h2 : Continuous fun p : Euc m × Euc m => ‖p.1 - x₀‖ := by fun_prop
      have h3 : Continuous fun p : Euc m × Euc m => ‖p.2 - y₀‖ := by fun_prop
      exact (h2.tendsto' (x₀, y₀) 0 (by simp) |>.eventually (gt_mem_nhds hρ)).and
        (h3.tendsto' (x₀, y₀) 0 (by simp) |>.eventually (gt_mem_nhds hρ))
    filter_upwards [h1, self_mem_nhdsWithin] with p hp hpM
    have h4 := hle p.1 hpM.1 x₀ hx₀ hp.1.le
    have h5 := hle p.2 hpM.2 y₀ hy₀ hp.2.le
    constructor
    · calc geodesicDist M p.1 p.2 ≤ geodesicDist M p.1 x₀ + geodesicDist M x₀ p.2 :=
            geodesicDist_triangle _ _ _
        _ ≤ geodesicDist M p.1 x₀ + (geodesicDist M x₀ y₀ + geodesicDist M y₀ p.2) := by
            gcongr; exact geodesicDist_triangle _ _ _
        _ = geodesicDist M x₀ y₀ + (geodesicDist M p.1 x₀ + geodesicDist M p.2 y₀) := by
            rw [geodesicDist_comm y₀ p.2]; ring
        _ ≤ _ := by gcongr; exact add_le_add h4 h5
    · calc geodesicDist M x₀ y₀ ≤ geodesicDist M x₀ p.1 + geodesicDist M p.1 y₀ :=
            geodesicDist_triangle _ _ _
        _ ≤ geodesicDist M x₀ p.1 + (geodesicDist M p.1 p.2 + geodesicDist M p.2 y₀) := by
            gcongr; exact geodesicDist_triangle _ _ _
        _ = geodesicDist M p.1 p.2 + (geodesicDist M p.1 x₀ + geodesicDist M p.2 y₀) := by
            rw [geodesicDist_comm x₀ p.1]; ring
        _ ≤ _ := by gcongr; exact add_le_add h4 h5
  have hup : Tendsto (fun p => geodesicDist M x₀ y₀ + e p) (𝓝[M ×ˢ M] (x₀, y₀))
      (𝓝 (geodesicDist M x₀ y₀)) := by simpa using he0.const_add (geodesicDist M x₀ y₀)
  have hlo : Tendsto (fun p => geodesicDist M x₀ y₀ - e p) (𝓝[M ×ˢ M] (x₀, y₀))
      (𝓝 (geodesicDist M x₀ y₀)) := by
    have h1 := ENNReal.Tendsto.sub (tendsto_const_nhds (x := geodesicDist M x₀ y₀)) he0
      (Or.inr ENNReal.zero_ne_top)
    simpa using h1
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hup
    (hnear.mono fun p hp => tsub_le_iff_right.mpr hp.2) (hnear.mono fun p hp => hp.1)

theorem GraphSystem.tendsto_geodesicDist (𝔾 : GraphSystem d M) {x y : Euc m} (hx : x ∈ M) (hy : y ∈ M)
    {u v : ℕ → Euc m} (hu : ∀ n, u n ∈ M) (hv : ∀ n, v n ∈ M) (hux : Tendsto u atTop (𝓝 x))
    (hvy : Tendsto v atTop (𝓝 y)) :
    Tendsto (fun n => geodesicDist M (u n) (v n)) atTop (𝓝 (geodesicDist M x y)) := by
  have h1 : Tendsto (fun n => (u n, v n)) atTop (𝓝[M ×ˢ M] (x, y)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hux.prodMk_nhds hvy, Eventually.of_forall fun n => ⟨hu n, hv n⟩⟩
  have h3 : ContinuousWithinAt (fun p : Euc m × Euc m => geodesicDist M p.1 p.2) (M ×ˢ M) (x, y) :=
    𝔾.continuousOn_geodesicDist (x, y) (Set.mk_mem_prod hx hy)
  have h4 := h3.tendsto.comp h1
  simp only [Function.comp_def] at h4
  exact h4

theorem ofReal_add_mul {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (D : ℝ≥0∞) :
    ENNReal.ofReal a * D + ENNReal.ofReal b * D = ENNReal.ofReal (a + b) * D := by
  rw [ENNReal.ofReal_add ha hb, add_mul]

private theorem split_sum {D : ℝ≥0∞} {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ENNReal.ofReal t * D + ENNReal.ofReal (1 - t) * D = D := by
  rw [ofReal_add_mul ht.1 (by linarith [ht.2])]; simp

/-- Points that almost divide the distance in a given ratio. -/
private theorem GraphSystem.exists_almost_split (𝔾 : GraphSystem d M) {x y : Euc m} (hx : x ∈ M)
    (hD : geodesicDist M x y ≠ ⊤) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ z ∈ M, geodesicDist M x z = ENNReal.ofReal t * geodesicDist M x y ∧
      geodesicDist M z y ≤ ENNReal.ofReal (1 - t) * geodesicDist M x y + ε := by
  obtain ⟨D, hDdef⟩ : ∃ D, D = geodesicDist M x y := ⟨_, rfl⟩
  rw [← hDdef] at hD ⊢
  have htD : ENNReal.ofReal t * D ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hD
  have hsum := split_sum (D := D) ht
  have htle : ENNReal.ofReal t * D ≤ D := by
    calc ENNReal.ofReal t * D ≤ ENNReal.ofReal t * D + ENNReal.ofReal (1 - t) * D := le_self_add
      _ = D := hsum
  have hlt0 : geodesicDist M x y < D + ε := by rw [← hDdef]; exact ENNReal.lt_add_right hD hε
  obtain ⟨γ, ⟨hc, hm, h0, h1⟩, hlt⟩ := exists_path_lt hlt0
  have hf : ContinuousOn (fun s => geodesicDist M x (γ s)) (Set.Icc 0 1) :=
    𝔾.continuousOn_geodesicDist.comp (f := fun s => (x, γ s)) (continuousOn_const.prodMk hc)
      fun s hs => ⟨hx, hm hs⟩
  have hmem : ENNReal.ofReal t * D ∈ Set.Icc (geodesicDist M x (γ 0)) (geodesicDist M x (γ 1)) := by
    rw [h0, h1, geodesicDist_self hx, ← hDdef]
    exact ⟨bot_le, htle⟩
  obtain ⟨s, hs, hsD⟩ := intermediate_value_Icc zero_le_one hf hmem
  simp only at hsD
  refine ⟨γ s, hm hs, hsD, ?_⟩
  have hs1 : Set.Icc 0 s ⊆ Set.Icc (0 : ℝ) 1 := Set.Icc_subset_Icc_right hs.2
  have hs2 : Set.Icc s 1 ⊆ Set.Icc (0 : ℝ) 1 := Set.Icc_subset_Icc_left hs.1
  have v1 := geodesicDist_le_eVariationOn hs.1 (hc.mono hs1) (hm.mono_left hs1)
  have v2 := geodesicDist_le_eVariationOn hs.2 (hc.mono hs2) (hm.mono_left hs2)
  have hadd := eVariationOn.Icc_add_Icc γ (s := Set.univ) hs.1 hs.2 (Set.mem_univ _)
  simp only [Set.univ_inter] at hadd
  rw [h0, hsD] at v1
  rw [h1] at v2
  have h3 : ENNReal.ofReal t * D + geodesicDist M (γ s) y ≤
      ENNReal.ofReal t * D + (ENNReal.ofReal (1 - t) * D + ε) := by
    rw [← add_assoc, hsum]
    refine (add_le_add v1 v2).trans ?_
    rw [hadd]; exact hlt.le
  exact (ENNReal.add_le_add_iff_left htD).mp h3

/-- Between two points of a compact submanifold there are points that divide the distance in any ratio. -/
theorem GraphSystem.exists_split (𝔾 : GraphSystem d M) (hM : IsCompact M) {x y : Euc m} (hx : x ∈ M)
    (hy : y ∈ M) (hD : geodesicDist M x y ≠ ⊤) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∃ z ∈ M, geodesicDist M x z = ENNReal.ofReal t * geodesicDist M x y ∧
      geodesicDist M z y = ENNReal.ofReal (1 - t) * geodesicDist M x y := by
  have hstep : ∀ n : ℕ, ∃ z ∈ M, geodesicDist M x z = ENNReal.ofReal t * geodesicDist M x y ∧
      geodesicDist M z y ≤ ENNReal.ofReal (1 - t) * geodesicDist M x y + (((n + 1 : ℕ) : ℝ≥0∞))⁻¹ :=
    fun n => 𝔾.exists_almost_split hx hD ht (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _))
  choose z hzM hz1 hz2 using hstep
  obtain ⟨a, haM, φ, hφ, hlim⟩ := hM.tendsto_subseq hzM
  have hw1 := 𝔾.tendsto_geodesicDist hx haM (fun _ : ℕ => hx) (fun n => hzM (φ n)) tendsto_const_nhds hlim
  have hw2 := 𝔾.tendsto_geodesicDist haM hy (fun n => hzM (φ n)) (fun _ : ℕ => hy) hlim tendsto_const_nhds
  have e1 : geodesicDist M x a = ENNReal.ofReal t * geodesicDist M x y := by
    simp only [Function.comp_apply, hz1] at hw1
    exact tendsto_nhds_unique hw1 tendsto_const_nhds
  have hinv : Tendsto (fun n : ℕ => ENNReal.ofReal (1 - t) * geodesicDist M x y +
      (((φ n + 1 : ℕ) : ℝ≥0∞))⁻¹) atTop (𝓝 (ENNReal.ofReal (1 - t) * geodesicDist M x y)) := by
    have h1 : Tendsto (fun n : ℕ => (((n + 1 : ℕ) : ℝ≥0∞))⁻¹) atTop (𝓝 0) :=
      ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
    have h2 := (h1.comp hφ.tendsto_atTop).const_add (ENNReal.ofReal (1 - t) * geodesicDist M x y)
    rw [add_zero] at h2
    exact h2
  have e2 : geodesicDist M a y ≤ ENNReal.ofReal (1 - t) * geodesicDist M x y :=
    le_of_tendsto_of_tendsto' hw2 hinv fun n => hz2 _
  refine ⟨a, haM, e1, le_antisymm e2 ?_⟩
  have h3 : ENNReal.ofReal t * geodesicDist M x y + ENNReal.ofReal (1 - t) * geodesicDist M x y ≤
      ENNReal.ofReal t * geodesicDist M x y + geodesicDist M a y := by
    rw [split_sum ht, ← e1]
    exact geodesicDist_triangle x a y
  exact (ENNReal.add_le_add_iff_left (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hD)).mp h3

/-- Finitely many points of a shortest path. -/
private theorem GraphSystem.exists_finite_path (𝔾 : GraphSystem d M) (hM : IsCompact M) {x y : Euc m}
    (hx : x ∈ M) (hy : y ∈ M) (hD : geodesicDist M x y ≠ ⊤) (F : Finset ℝ) :
    ∃ f : ℝ → Euc m, (∀ s, f s ∈ M) ∧ f 0 = x ∧ f 1 = y ∧
      ∀ s t : ℝ, (s ∈ F ∧ 0 < s ∧ s < 1 ∨ s = 0 ∨ s = 1) → (t ∈ F ∧ 0 < t ∧ t < 1 ∨ t = 0 ∨ t = 1) →
        s ≤ t → geodesicDist M (f s) (f t) = ENNReal.ofReal (t - s) * geodesicDist M x y := by
  classical
  set D := geodesicDist M x y with hDdef
  induction F using Finset.induction_on_max with
  | empty =>
    refine ⟨fun s => if s = 1 then y else x, fun s => ?_, by simp, by simp, fun s t hs ht hst => ?_⟩
    · simp only; split_ifs <;> assumption
    · simp only [Finset.notMem_empty, false_and, false_or] at hs ht
      rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
      · simp [geodesicDist_self hx]
      · simp [hDdef]
      · norm_num at hst
      · simp [geodesicDist_self hy]
  | insert a F hF ih =>
    obtain ⟨f, hfM, hf0, hf1, hfd⟩ := ih
    by_cases ha : 0 < a ∧ a < 1
    swap
    · refine ⟨f, hfM, hf0, hf1, fun s t hs ht hst => hfd s t ?_ ?_ hst⟩
      · rcases hs with ⟨hs, hs'⟩ | hs
        · rcases Finset.mem_insert.mp hs with rfl | hs
          · exact absurd hs' ha
          · exact Or.inl ⟨hs, hs'⟩
        · exact Or.inr hs
      · rcases ht with ⟨ht, ht'⟩ | ht
        · rcases Finset.mem_insert.mp ht with rfl | ht
          · exact absurd ht' ha
          · exact Or.inl ⟨ht, ht'⟩
        · exact Or.inr ht
    -- the largest earlier parameter
    obtain ⟨b, hb, hbmax⟩ := (insert 0 (F.filter fun s => 0 < s ∧ s < 1)).exists_max_image id
      ⟨0, Finset.mem_insert_self _ _⟩
    have hb' : (b ∈ F ∧ 0 < b ∧ b < 1 ∨ b = 0 ∨ b = 1) ∧ 0 ≤ b ∧ b < a := by
      rcases Finset.mem_insert.mp hb with rfl | hb
      · exact ⟨Or.inr (Or.inl rfl), le_rfl, ha.1⟩
      · rw [Finset.mem_filter] at hb
        exact ⟨Or.inl hb, hb.2.1.le, hF b hb.1⟩
    obtain ⟨hbG, hb0, hba⟩ := hb'
    have hb1 : 0 < 1 - b := by linarith [ha.2]
    have hby := hfd b 1 hbG (Or.inr (Or.inr rfl)) (by linarith)
    rw [hf1] at hby
    have hbyt : geodesicDist M (f b) y ≠ ⊤ := by
      rw [hby]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hD
    obtain ⟨z, hzM, hz1, hz2⟩ := 𝔾.exists_split hM (hfM b) hy hbyt (t := (a - b) / (1 - b))
      ⟨div_nonneg (by linarith) hb1.le, (div_le_one hb1).mpr (by linarith [ha.2])⟩
    have hz1' : geodesicDist M (f b) z = ENNReal.ofReal (a - b) * D := by
      rw [hz1, hby, ← mul_assoc, ← ENNReal.ofReal_mul (div_nonneg (by linarith) hb1.le),
        div_mul_cancel₀ _ hb1.ne']
    have hz2' : geodesicDist M z y = ENNReal.ofReal (1 - a) * D := by
      have h1 : 1 - (a - b) / (1 - b) = (1 - a) / (1 - b) := by field_simp; ring
      rw [hz2, hby, h1, ← mul_assoc, ← ENNReal.ofReal_mul (div_nonneg (by linarith [ha.2]) hb1.le),
        div_mul_cancel₀ _ hb1.ne']
    have hle : ∀ s : ℝ, (s ∈ F ∧ 0 < s ∧ s < 1 ∨ s = 0 ∨ s = 1) → s < a →
        geodesicDist M (f s) z = ENNReal.ofReal (a - s) * D := fun s hs hsa => by
      have hs0 : 0 ≤ s ∧ s ≤ b := by
        rcases hs with hs | rfl | rfl
        · exact ⟨hs.2.1.le, hbmax s (Finset.mem_insert_of_mem (Finset.mem_filter.mpr hs))⟩
        · exact ⟨le_rfl, hb0⟩
        · linarith [ha.2]
      have h1 := hfd s b hs hbG hs0.2
      have h2 := hfd s 1 hs (Or.inr (Or.inr rfl)) (by linarith)
      rw [hf1] at h2
      refine le_antisymm ?_ ?_
      · refine (geodesicDist_triangle _ (f b) _).trans ?_
        rw [h1, hz1', ofReal_add_mul (by linarith) (by linarith)]
        exact le_of_eq (by congr 2; ring)
      · have h3 := geodesicDist_triangle (M := M) (f s) z y
        rw [h2, hz2'] at h3
        have h4 : ENNReal.ofReal (1 - s) * D = ENNReal.ofReal (a - s) * D + ENNReal.ofReal (1 - a) * D := by
          rw [ofReal_add_mul (by linarith) (by linarith [ha.2])]; congr 2; ring
        rw [h4] at h3
        exact (ENNReal.add_le_add_iff_right (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hD)).mp h3
    refine ⟨Function.update f a z, fun s => ?_, ?_, ?_, fun s t hs ht hst => ?_⟩
    · by_cases h : s = a
      · rw [h, Function.update_self]; exact hzM
      · rw [Function.update_of_ne h]; exact hfM s
    · rw [Function.update_of_ne ha.1.ne]; exact hf0
    · rw [Function.update_of_ne ha.2.ne']; exact hf1
    · by_cases hsa : s = a
      · by_cases hta : t = a
        · rw [hsa, hta, Function.update_self, geodesicDist_self hzM]; simp
        · have ht1 : t = 1 := by
            rcases ht with ⟨ht, -⟩ | rfl | rfl
            · rcases Finset.mem_insert.mp ht with h | h
              · exact absurd h hta
              · linarith [hF t h]
            · linarith [ha.1]
            · rfl
          rw [hsa, ht1, Function.update_self, Function.update_of_ne ha.2.ne', hf1, hz2']
      · have hs' : s ∈ F ∧ 0 < s ∧ s < 1 ∨ s = 0 ∨ s = 1 := by
          rcases hs with ⟨hs, hs'⟩ | hs
          · exact Or.inl ⟨(Finset.mem_insert.mp hs).resolve_left hsa, hs'⟩
          · exact Or.inr hs
        by_cases hta : t = a
        · rw [hta, Function.update_self, Function.update_of_ne hsa]
          exact hle s hs' (lt_of_le_of_ne (hta ▸ hst) hsa)
        · have ht' : t ∈ F ∧ 0 < t ∧ t < 1 ∨ t = 0 ∨ t = 1 := by
            rcases ht with ⟨ht, ht'⟩ | ht
            · exact Or.inl ⟨(Finset.mem_insert.mp ht).resolve_left hta, ht'⟩
            · exact Or.inr ht
          rw [Function.update_of_ne hsa, Function.update_of_ne hta]
          exact hfd s t hs' ht' hst

theorem toReal_norm_le {x y : Euc m} (h : geodesicDist M x y ≠ ⊤) :
    ‖x - y‖ ≤ (geodesicDist M x y).toReal :=
  (ENNReal.ofReal_le_iff_le_toReal h).mp (ofReal_norm_sub_le_geodesicDist x y)

/-- Points of a compact submanifold with finite geodesic distance are joined by a shortest path of constant
speed. -/
theorem GraphSystem.exists_shortest_path (𝔾 : GraphSystem d M) (hM : IsCompact M) {x y : Euc m}
    (hx : x ∈ M) (hy : y ∈ M) (hD : geodesicDist M x y ≠ ⊤) :
    ∃ γ : ℝ → Euc m, IsPathIn M x y γ ∧ ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      geodesicDist M (γ s) (γ t) = ENNReal.ofReal |s - t| * geodesicDist M x y := by
  classical
  set D := geodesicDist M x y with hDdef
  set S : Set (ℝ → Euc m) := Set.pi Set.univ fun _ => M with hS
  have hSc : IsCompact S := isCompact_univ_pi fun _ => hM
  let P : ℝ × ℝ → Set (ℝ → Euc m) := fun p => S ∩ {f | f 0 = x ∧ f 1 = y ∧
    (0 ≤ p.1 → p.1 ≤ p.2 → p.2 ≤ 1 → geodesicDist M (f p.1) (f p.2) = ENNReal.ofReal (p.2 - p.1) * D)}
  have hPc : ∀ p, IsClosed (P p) := fun p => by
    have h0 : IsClosed (S ∩ {f : ℝ → Euc m | f 0 = x ∧ f 1 = y}) :=
      hSc.isClosed.inter ((isClosed_eq (continuous_apply 0) continuous_const).inter
        (isClosed_eq (continuous_apply 1) continuous_const))
    by_cases hp : 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ 1
    · have h1 : ContinuousOn (fun f : ℝ → Euc m => geodesicDist M (f p.1) (f p.2)) S :=
        𝔾.continuousOn_geodesicDist.comp (f := fun f : ℝ → Euc m => (f p.1, f p.2))
          (((continuous_apply p.1).prodMk (continuous_apply p.2)).continuousOn) fun f hf =>
            ⟨hf p.1 (Set.mem_univ _), hf p.2 (Set.mem_univ _)⟩
      have h2 := h1.preimage_isClosed_of_isClosed hSc.isClosed
        (isClosed_singleton (x := ENNReal.ofReal (p.2 - p.1) * D))
      have h3 : P p = (S ∩ {f : ℝ → Euc m | f 0 = x ∧ f 1 = y}) ∩
          (S ∩ (fun f : ℝ → Euc m => geodesicDist M (f p.1) (f p.2)) ⁻¹'
            {ENNReal.ofReal (p.2 - p.1) * D}) := by
        ext f
        constructor
        · rintro ⟨h4, h5, h6, h7⟩
          exact ⟨⟨h4, h5, h6⟩, h4, h7 hp.1 hp.2.1 hp.2.2⟩
        · rintro ⟨⟨h4, h5, h6⟩, -, h7⟩
          exact ⟨h4, h5, h6, fun _ _ _ => h7⟩
      rw [h3]
      exact h0.inter h2
    · have h3 : P p = S ∩ {f : ℝ → Euc m | f 0 = x ∧ f 1 = y} := by
        ext f
        constructor
        · rintro ⟨h4, h5, h6, -⟩; exact ⟨h4, h5, h6⟩
        · rintro ⟨h4, h5, h6⟩
          exact ⟨h4, h5, h6, fun a b c => absurd ⟨a, b, c⟩ hp⟩
      rw [h3]
      exact h0
  obtain ⟨γ, hγS, hγ⟩ := hSc.inter_iInter_nonempty P hPc fun u => by
    obtain ⟨f, hfM, hf0, hf1, hfd⟩ := 𝔾.exists_finite_path hM hx hy hD
      (u.image Prod.fst ∪ u.image Prod.snd)
    have hfS : f ∈ S := fun s _ => hfM s
    refine ⟨f, hfS, Set.mem_iInter₂.mpr fun p hp => ⟨hfS, hf0, hf1, fun h1 h2 h3 => ?_⟩⟩
    refine hfd p.1 p.2 ?_ ?_ h2
    · rcases h1.eq_or_lt with h | h
      · exact Or.inr (Or.inl h.symm)
      · rcases (h2.trans h3).eq_or_lt with h' | h'
        · exact Or.inr (Or.inr h')
        · exact Or.inl ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp), h, h'⟩
    · rcases (h1.trans h2).eq_or_lt with h | h
      · exact Or.inr (Or.inl h.symm)
      · rcases h3.eq_or_lt with h' | h'
        · exact Or.inr (Or.inr h')
        · exact Or.inl ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp), h, h'⟩
  have hγ' : ∀ p, γ ∈ P p := fun p => Set.mem_iInter.mp hγ p
  have hord : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, s ≤ t →
      geodesicDist M (γ s) (γ t) = ENNReal.ofReal |s - t| * D := fun s hs t ht hst => by
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    exact (hγ' (s, t)).2.2.2 hs.1 hst ht.2
  have hall : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      geodesicDist M (γ s) (γ t) = ENNReal.ofReal |s - t| * D := fun s hs t ht => by
    rcases le_total s t with h | h
    · exact hord s hs t ht h
    · rw [geodesicDist_comm, abs_sub_comm]; exact hord t ht s hs h
  refine ⟨γ, ⟨?_, fun s _ => hγS s (Set.mem_univ _), (hγ' (0, 0)).2.1, (hγ' (0, 0)).2.2.1⟩, hall⟩
  refine (LipschitzOnWith.of_dist_le_mul (K := Real.toNNReal D.toReal) fun s hs t ht => ?_).continuousOn
  have h1 : geodesicDist M (γ s) (γ t) ≠ ⊤ := by
    rw [hall s hs t ht]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hD
  have h2 := toReal_norm_le h1
  rw [hall s hs t ht, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _)] at h2
  rw [dist_eq_norm, Real.dist_eq, Real.coe_toNNReal _ ENNReal.toReal_nonneg, mul_comm]
  exact h2

/-! ### The initial velocity -/

/-- Stewart's identity. -/
private theorem norm_sub_combination_sq (a b c : Euc m) (l : ℝ) :
    ‖b - ((1 - l) • a + l • c)‖ ^ 2 =
      (1 - l) * ‖a - b‖ ^ 2 + l * ‖b - c‖ ^ 2 - l * (1 - l) * ‖a - c‖ ^ 2 := by
  have h1 : b - ((1 - l) • a + l • c) = (1 - l) • (b - a) + l • (b - c) := by module
  have h2 : a - c = (b - c) - (b - a) := by abel
  rw [h1, h2, norm_sub_rev a b, norm_add_sq_real ((1 - l) • (b - a)) (l • (b - c)),
    norm_sub_sq_real (b - c) (b - a), norm_smul, norm_smul, mul_pow, mul_pow, real_inner_smul_left,
    real_inner_smul_right, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
    real_inner_comm (b - a) (b - c)]
  ring

/-- The difference quotients of a path whose chords have almost full length. -/
private theorem norm_quotient_sub_le_half {γ : ℝ → Euc m} {l C ρ : ℝ} (hl : 0 ≤ l) (hC : 0 < C)
    (hup : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ 1 → ‖γ s - γ t‖ ≤ l * (t - s))
    (hlow : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → l * t ≤ ρ → l * t * (1 - C * (l * t) ^ 2) ≤ ‖γ 0 - γ t‖)
    (hCρ : C * ρ ^ 2 ≤ 1) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) (hts : t ≤ 2 * s) (ht : t ≤ 1)
    (htρ : l * t ≤ ρ) :
    ‖s⁻¹ • (γ s - γ 0) - t⁻¹ • (γ t - γ 0)‖ ≤ 2 * (C + 1) * l ^ 2 * t := by
  have ht0 : 0 < t := hs.trans_le hst
  obtain ⟨k, hk⟩ : ∃ k, k = s / t := ⟨_, rfl⟩
  have hks : s = k * t := by rw [hk]; field_simp
  have hk1 : k ≤ 1 := by rw [hk]; exact (div_le_one ht0).mpr hst
  have hk2 : 1 / 2 ≤ k := by rw [hk, div_le_div_iff₀ two_pos ht0]; linarith
  set τ := l * t with hτ
  have hτ0 : 0 ≤ τ := by positivity
  set w := γ s - ((1 - k) • γ 0 + k • γ t) with hw
  have h1 := hup 0 s le_rfl hs.le (hst.trans ht)
  have h2 := hup s t hs.le hst ht
  have h3 := hlow t ht0.le ht htρ
  have h1' : ‖γ 0 - γ s‖ ≤ k * τ := h1.trans (le_of_eq (by rw [hks, hτ]; ring))
  have h2' : ‖γ s - γ t‖ ≤ (1 - k) * τ := h2.trans (le_of_eq (by rw [hks, hτ]; ring))
  have hCτ : C * τ ^ 2 ≤ 1 := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hτ0 htρ 2) hC.le).trans hCρ
  have h4 : 0 ≤ τ * (1 - C * τ ^ 2) := mul_nonneg hτ0 (by linarith)
  have q1 : ‖γ 0 - γ s‖ ^ 2 ≤ (k * τ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1' 2
  have q2 : ‖γ s - γ t‖ ^ 2 ≤ ((1 - k) * τ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2' 2
  have q3 : (τ * (1 - C * τ ^ 2)) ^ 2 ≤ ‖γ 0 - γ t‖ ^ 2 := pow_le_pow_left₀ h4 h3 2
  have hw2 : ‖w‖ ^ 2 ≤ 2 * C * k * τ ^ 4 := by
    rw [hw, norm_sub_combination_sq]
    have hk0 : 0 ≤ k := by linarith
    have hk' : 0 ≤ 1 - k := by linarith
    have r1 := mul_le_mul_of_nonneg_left q1 hk'
    have r2 := mul_le_mul_of_nonneg_left q2 hk0
    have r3 := mul_le_mul_of_nonneg_left q3 (mul_nonneg hk0 hk')
    have e : (1 - k) * (k * τ) ^ 2 + k * ((1 - k) * τ) ^ 2 - k * (1 - k) * (τ * (1 - C * τ ^ 2)) ^ 2 =
        2 * C * k * τ ^ 4 - (2 * C * k * τ ^ 4 * k + k * (1 - k) * (C * τ ^ 3) ^ 2) := by ring
    have e2 : 0 ≤ 2 * C * k * τ ^ 4 * k + k * (1 - k) * (C * τ ^ 3) ^ 2 := by positivity
    linarith
  have hwb : ‖w‖ ≤ s * (2 * (C + 1) * l ^ 2 * t) := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    refine hw2.trans ?_
    have e : (s * (2 * (C + 1) * l ^ 2 * t)) ^ 2 = 4 * (C + 1) ^ 2 * k ^ 2 * τ ^ 4 := by
      rw [hks, hτ]; ring
    rw [e]
    have hk0 : 0 ≤ k := by linarith
    have e3 : 2 * C * k ≤ 4 * (C + 1) ^ 2 * k ^ 2 := by
      have e4 : 2 * C ≤ 4 * (C + 1) ^ 2 * k := by nlinarith [sq_nonneg (C + 1), sq_nonneg C]
      calc 2 * C * k ≤ (4 * (C + 1) ^ 2 * k) * k := mul_le_mul_of_nonneg_right e4 hk0
        _ = _ := by ring
    exact mul_le_mul_of_nonneg_right e3 (by positivity)
  have hq : s⁻¹ • (γ s - γ 0) - t⁻¹ • (γ t - γ 0) = s⁻¹ • w := by
    have e : t⁻¹ = s⁻¹ * k := by rw [hk]; field_simp
    rw [e, hw]; module
  rw [hq, norm_smul, norm_inv, Real.norm_of_nonneg hs.le, inv_mul_le_iff₀ hs]
  exact hwb

private theorem norm_quotient_sub_le {γ : ℝ → Euc m} {l C ρ : ℝ} (hl : 0 ≤ l) (hC : 0 < C)
    (hup : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ 1 → ‖γ s - γ t‖ ≤ l * (t - s))
    (hlow : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → l * t ≤ ρ → l * t * (1 - C * (l * t) ^ 2) ≤ ‖γ 0 - γ t‖)
    (hCρ : C * ρ ^ 2 ≤ 1) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) (ht : t ≤ 1) (htρ : l * t ≤ ρ) :
    ‖s⁻¹ • (γ s - γ 0) - t⁻¹ • (γ t - γ 0)‖ ≤ 4 * (C + 1) * l ^ 2 * t := by
  have key : ∀ n : ℕ, ∀ t : ℝ, s ≤ t → t ≤ 2 ^ n * s → t ≤ 1 → l * t ≤ ρ →
      ‖s⁻¹ • (γ s - γ 0) - t⁻¹ • (γ t - γ 0)‖ ≤ 4 * (C + 1) * l ^ 2 * t := by
    intro n
    induction n with
    | zero =>
      intro t h1 h2 _ _
      have h3 : t = s := le_antisymm (by simpa using h2) h1
      rw [h3, sub_self, norm_zero]; positivity
    | succ n ih =>
      intro t h1 h2 h3 h4
      have ht0 : 0 < t := hs.trans_le h1
      by_cases h5 : t ≤ 2 * s
      · refine (norm_quotient_sub_le_half hl hC hup hlow hCρ hs h1 h5 h3 h4).trans ?_
        have : 0 ≤ 2 * (C + 1) * l ^ 2 * t := by positivity
        linarith
      · rw [not_le] at h5
        have h6 := ih (t / 2) (by linarith) (by rw [pow_succ] at h2; linarith) (by linarith)
          (by nlinarith)
        have h7 := norm_quotient_sub_le_half hl hC hup hlow hCρ (s := t / 2) (t := t) (by linarith)
          (by linarith) (by linarith) h3 h4
        have h8 := norm_sub_le_norm_sub_add_norm_sub (s⁻¹ • (γ s - γ 0))
          ((t / 2)⁻¹ • (γ (t / 2) - γ 0)) (t⁻¹ • (γ t - γ 0))
        linarith
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (t / s) (one_lt_two (α := ℝ))
  refine key n t hst ?_ ht htρ
  rw [div_lt_iff₀ hs] at hn
  exact hn.le

/-- Data of shortest paths used for their velocities. -/
private theorem GraphSystem.exists_chord_bounds (𝔾 : GraphSystem d M) :
    ∃ C ρ : ℝ, 0 < C ∧ 0 < ρ ∧ C * ρ ^ 2 ≤ 1 ∧ ∀ x ∈ M, ∀ y ∈ M, geodesicDist M x y ≠ ⊤ →
      (geodesicDist M x y).toReal ≤ ρ →
      (geodesicDist M x y).toReal * (1 - C * (geodesicDist M x y).toReal ^ 2) ≤ ‖x - y‖ := by
  obtain ⟨C, ρ, hC, hρ, hle⟩ := 𝔾.exists_geodesicDist_le
  refine ⟨C, min ρ (min 1 (1 / C)), hC, by positivity, ?_, fun x hx y hy ht hr => ?_⟩
  · have h1 : min ρ (min 1 (1 / C)) ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
    have h2 : min ρ (min 1 (1 / C)) ≤ 1 / C := (min_le_right _ _).trans (min_le_right _ _)
    have h0 : 0 < min ρ (min 1 (1 / C)) := by positivity
    rw [le_div_iff₀ hC] at h2
    nlinarith
  · set g := (geodesicDist M x y).toReal with hg
    have hc := toReal_norm_le ht
    rw [← hg] at hc
    have h1 := ENNReal.toReal_le_of_le_ofReal (by positivity)
      (hle x hx y hy (hc.trans (hr.trans (min_le_left _ _))))
    rw [← hg] at h1
    have hc0 := norm_nonneg (x - y)
    have h2 : ‖x - y‖ ^ 3 ≤ g ^ 3 := by gcongr
    have h3 : C * ‖x - y‖ ^ 3 ≤ C * g ^ 3 := by gcongr
    nlinarith

/-- The two bounds for the path of a logarithmic vector. -/
private theorem path_bounds {x y : Euc m} {γ : ℝ → Euc m} (hγ : IsPathIn M x y γ)
    (hD : geodesicDist M x y ≠ ⊤)
    (hd : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      geodesicDist M (γ s) (γ t) = ENNReal.ofReal |s - t| * geodesicDist M x y) {C ρ : ℝ}
    (hlow : ∀ x ∈ M, ∀ y ∈ M, geodesicDist M x y ≠ ⊤ → (geodesicDist M x y).toReal ≤ ρ →
      (geodesicDist M x y).toReal * (1 - C * (geodesicDist M x y).toReal ^ 2) ≤ ‖x - y‖) :
    (∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ 1 → ‖γ s - γ t‖ ≤ (geodesicDist M x y).toReal * (t - s)) ∧
    ∀ t : ℝ, 0 ≤ t → t ≤ 1 → (geodesicDist M x y).toReal * t ≤ ρ →
      (geodesicDist M x y).toReal * t * (1 - C * ((geodesicDist M x y).toReal * t) ^ 2) ≤ ‖γ 0 - γ t‖ := by
  have hr : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ 1 → geodesicDist M (γ s) (γ t) ≠ ⊤ ∧
      (geodesicDist M (γ s) (γ t)).toReal = (geodesicDist M x y).toReal * (t - s) := fun s t h1 h2 h3 => by
    rw [hd s ⟨h1, h2.trans h3⟩ t ⟨h1.trans h2, h3⟩]
    refine ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hD, ?_⟩
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _), abs_sub_comm,
      abs_of_nonneg (by linarith), mul_comm]
  refine ⟨fun s t h1 h2 h3 => ?_, fun t h1 h2 h3 => ?_⟩
  · obtain ⟨h4, h5⟩ := hr s t h1 h2 h3
    rw [← h5]; exact toReal_norm_le h4
  · obtain ⟨h4, h5⟩ := hr 0 t le_rfl h1 h2
    rw [sub_zero] at h5
    have h6 := hlow (γ 0) (hγ.2.1 ⟨le_rfl, zero_le_one⟩) (γ t) (hγ.2.1 ⟨h1, h2⟩) h4 (by rw [h5]; exact h3)
    rwa [h5] at h6

/-- A shortest path of constant speed has a velocity at its initial point. -/
theorem GraphSystem.exists_isLogVector (𝔾 : GraphSystem d M) (hM : IsCompact M) {x y : Euc m} (hx : x ∈ M)
    (hy : y ∈ M) (hD : geodesicDist M x y ≠ ⊤) : ∃ u : Euc m, IsLogVector M x y u := by
  obtain ⟨C, ρ, hC, hρ, hCρ, hlow⟩ := 𝔾.exists_chord_bounds
  obtain ⟨γ, hγ, hd⟩ := 𝔾.exists_shortest_path hM hx hy hD
  obtain ⟨hup, hlo⟩ := path_bounds hγ hD hd hlow
  set l := (geodesicDist M x y).toReal with hl
  have hl0 : 0 ≤ l := ENNReal.toReal_nonneg
  set q : ℝ → Euc m := fun s => s⁻¹ • (γ s - γ 0) with hq
  set t₀ := min 1 (ρ / (l + 1)) with ht₀
  have ht₀0 : 0 < t₀ := by positivity
  have ht₀1 : t₀ ≤ 1 := min_le_left _ _
  have ht₀ρ : l * t₀ ≤ ρ := by
    have h1 : t₀ ≤ ρ / (l + 1) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  set B := 4 * (C + 1) * l ^ 2 with hB
  have hB0 : 0 ≤ B := by positivity
  have hqb : ∀ s t : ℝ, 0 < s → s ≤ t → t ≤ t₀ → ‖q s - q t‖ ≤ B * t := fun s t hs hst ht =>
    norm_quotient_sub_le hl0 hC hup hlo hCρ hs hst (ht.trans ht₀1)
      ((mul_le_mul_of_nonneg_left ht hl0).trans ht₀ρ)
  set σ : ℕ → ℝ := fun n => t₀ / ((n : ℝ) + 1) with hσ
  have hσ0 : ∀ n, 0 < σ n := fun n => by positivity
  have hσle : ∀ n k : ℕ, n ≤ k → σ k ≤ σ n := fun n k hnk => by
    have : (n : ℝ) ≤ k := by exact_mod_cast hnk
    simp only [hσ]; gcongr
  have hσt : ∀ n, σ n ≤ t₀ := fun n => by
    have := hσle 0 n (Nat.zero_le n)
    simpa [hσ] using this
  have hσlim : Tendsto σ atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul t₀
    simpa [hσ, div_eq_mul_inv] using this
  have hcau : CauchySeq fun n => q (σ n) := by
    refine cauchySeq_of_le_tendsto_0' (fun n => B * σ n) (fun n k hnk => ?_) (by simpa using hσlim.const_mul B)
    rw [dist_comm, dist_eq_norm]
    exact hqb _ _ (hσ0 k) (hσle n k hnk) (hσt n)
  obtain ⟨u, hu⟩ := cauchySeq_tendsto_of_complete hcau
  have hqu : ∀ t : ℝ, 0 < t → t ≤ t₀ → ‖q t - u‖ ≤ B * t := fun t ht htt => by
    have h1 : Tendsto (fun n => ‖q (σ n) - q t‖) atTop (𝓝 ‖u - q t‖) := (hu.sub_const _).norm
    rw [norm_sub_rev]
    refine le_of_tendsto h1 ?_
    filter_upwards [hσlim.eventually (gt_mem_nhds ht)] with n hn
    exact hqb _ _ (hσ0 n) hn.le htt
  refine ⟨u, γ, hγ, hd, ?_⟩
  rw [hasDerivWithinAt_iff_tendsto_slope, tendsto_iff_norm_sub_tendsto_zero]
  have hset : Set.Ici (0 : ℝ) \ {0} = Set.Ioi 0 := by
    ext t; simp [lt_iff_le_and_ne, eq_comm]
  rw [hset]
  have hlim : Tendsto (fun t : ℝ => B * t) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Continuous fun t : ℝ => B * t := by fun_prop
    have h2 := h1.tendsto 0
    rw [mul_zero] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  refine squeeze_zero' (Eventually.of_forall fun t => norm_nonneg _) ?_ hlim
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds ht₀0)] with t ht htt
  have h1 : slope γ 0 t = q t := by rw [slope_def_module, sub_zero]
  rw [h1]
  exact hqu t ht htt.le

/-- The logarithmic vector differs from the chord by a term of second order. -/
theorem GraphSystem.exists_norm_isLogVector_sub_le (𝔾 : GraphSystem d M) :
    ∃ C ρ : ℝ, 0 < C ∧ 0 < ρ ∧ ∀ x ∈ M, ∀ y ∈ M, geodesicDist M x y ≠ ⊤ →
      (geodesicDist M x y).toReal ≤ ρ → ∀ u : Euc m, IsLogVector M x y u →
        ‖u - (y - x)‖ ≤ C * (geodesicDist M x y).toReal ^ 2 := by
  obtain ⟨C, ρ, hC, hρ, hCρ, hlow⟩ := 𝔾.exists_chord_bounds
  refine ⟨4 * (C + 1), ρ, by positivity, hρ, fun x hx y hy hD hle u hu => ?_⟩
  obtain ⟨γ, hγ, hd, hder⟩ := hu
  obtain ⟨hup, hlo⟩ := path_bounds hγ hD hd hlow
  set l := (geodesicDist M x y).toReal with hl
  rw [hasDerivWithinAt_iff_tendsto_slope] at hder
  have hset : Set.Ici (0 : ℝ) \ {0} = Set.Ioi 0 := by
    ext t; simp [lt_iff_le_and_ne, eq_comm]
  rw [hset] at hder
  have h1 : Tendsto (fun t => ‖slope γ 0 t - (y - x)‖) (𝓝[>] 0) (𝓝 ‖u - (y - x)‖) :=
    (hder.sub_const _).norm
  refine le_of_tendsto h1 ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds one_pos)] with t ht ht1
  have h2 := norm_quotient_sub_le ENNReal.toReal_nonneg hC hup hlo hCρ ht (le_of_lt ht1) le_rfl
    (by rw [mul_one]; exact hle)
  rw [inv_one, one_smul, mul_one, hγ.2.2.1, hγ.2.2.2] at h2
  rw [slope_def_module, sub_zero, hγ.2.2.1]
  exact h2

/-! ### The tangent space -/

/-- The tangent cone of `M` at `x` is the image of `ι x`. -/
theorem GraphSystem.tangentConeAt_eq (𝔾 : GraphSystem d M) {x : Euc m} (hx : x ∈ M) :
    tangentConeAt ℝ M x = Set.range (𝔾.ι x) := by
  have hK := 𝔾.K_pos
  refine Set.Subset.antisymm (fun y hy => ?_) ?_
  · obtain ⟨α, l, hl, c, v, hv0, hvM, hcv⟩ := exists_fun_of_mem_tangentConeAt hy
    refine ⟨𝔾.coord x y, ?_⟩
    have hP : Continuous fun w : Euc m => w - 𝔾.ι x (𝔾.coord x w) := by
      have h1 := (𝔾.ι x).continuous.comp (𝔾.coord x).continuous
      exact continuous_id.sub h1
    have h1 : Tendsto (fun n => ‖c n • v n - 𝔾.ι x (𝔾.coord x (c n • v n))‖) l
        (𝓝 ‖y - 𝔾.ι x (𝔾.coord x y)‖) := (hP.norm.tendsto y).comp hcv
    have h2 : Tendsto (fun n => 𝔾.K * ‖c n • v n‖ * ‖v n‖) l (𝓝 0) := by
      have h3 := (hcv.norm.const_mul 𝔾.K).mul hv0.norm
      simpa using h3
    have h4 : ‖y - 𝔾.ι x (𝔾.coord x y)‖ ≤ 0 := by
      refine le_of_tendsto_of_tendsto h1 h2 ?_
      have h5 : ∀ᶠ n in l, ‖v n‖ < 𝔾.r := by
        have h6 := hv0.norm
        rw [norm_zero] at h6
        exact h6.eventually (gt_mem_nhds 𝔾.r_pos)
      filter_upwards [h5, hvM] with n hn hnM
      have h6 := 𝔾.norm_sub_ι_coord_le hx hnM (by rwa [add_sub_cancel_left])
      rw [add_sub_cancel_left] at h6
      have h7 : c n • v n - 𝔾.ι x (𝔾.coord x (c n • v n)) =
          c n • (v n - 𝔾.ι x (𝔾.coord x (v n))) := by simp only [map_smul, smul_sub]
      rw [h7, norm_smul, norm_smul]
      calc ‖c n‖ * _ ≤ ‖c n‖ * (𝔾.K * ‖v n‖ ^ 2) := by gcongr
        _ = _ := by ring
    exact (sub_eq_zero.mp (norm_le_zero_iff.mp h4)).symm
  · rintro _ ⟨u, rfl⟩
    have h0 : (0 : Euc d) ∈ Metric.ball (0 : Euc d) 𝔾.r := Metric.mem_ball_self 𝔾.r_pos
    have h1 := (𝔾.hasFDerivAt hx h0).hasFDerivWithinAt (s := Metric.ball 0 𝔾.r)
    rw [(𝔾.spec x hx).fderiv_zero] at h1
    have h2 := h1.mapsTo_tangent_cone
    rw [(𝔾.spec x hx).map_zero] at h2
    have h3 : u ∈ tangentConeAt ℝ (Metric.ball (0 : Euc d) 𝔾.r) 0 := by
      rw [tangentConeAt_of_mem_nhds (Metric.isOpen_ball.mem_nhds h0)]; exact Set.mem_univ _
    refine tangentConeAt_mono ?_ (h2 h3)
    rintro _ ⟨v, hv, rfl⟩
    exact (𝔾.spec x hx).mem v hv

end SphericalCrystallization
