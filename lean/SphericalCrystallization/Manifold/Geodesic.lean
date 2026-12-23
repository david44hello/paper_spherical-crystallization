-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SphericalCrystallization.Manifold.Defs
public import SphericalCrystallization.Manifold.Tangent
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Tactic.Linarith

/-! # Properties of the geodesic distance -/

public section

namespace SphericalCrystallization

open scoped Topology ENNReal ContDiff
open MeasureTheory Filter

variable {d m : ℕ} {M : Set (Euc m)}

theorem geodesicDist_self {x : Euc m} (hx : x ∈ M) : geodesicDist M x x = 0 := by
  refine le_antisymm ?_ bot_le
  have h : IsPathIn M x x fun _ => x := ⟨continuousOn_const, fun _ _ => hx, rfl, rfl⟩
  refine (iInf₂_le (fun _ => x) h).trans (le_of_eq ?_)
  exact eVariationOn.constant_on (Set.subsingleton_singleton.anti (by rintro _ ⟨_, _, rfl⟩; rfl))

theorem geodesicDist_comm (x y : Euc m) : geodesicDist M x y = geodesicDist M y x := by
  have h : ∀ x y : Euc m, geodesicDist M x y ≤ geodesicDist M y x := fun x y => by
    refine le_iInf₂ fun γ hγ => ?_
    have hmaps : Set.MapsTo (fun t : ℝ => 1 - t) (Set.Icc 0 1) (Set.Icc 0 1) := fun t ht =>
      ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hpath : IsPathIn M x y (γ ∘ fun t : ℝ => 1 - t) :=
      ⟨hγ.1.comp (by fun_prop) hmaps, hγ.2.1.comp hmaps, by simp [hγ.2.2.2], by simp [hγ.2.2.1]⟩
    refine (iInf₂_le _ hpath).trans (eVariationOn.comp_le_of_antitoneOn γ _ ?_ hmaps)
    exact fun s _ t _ hst => by linarith
  exact le_antisymm (h x y) (h y x)

theorem geodesicDist_triangle (x y z : Euc m) :
    geodesicDist M x z ≤ geodesicDist M x y + geodesicDist M y z := by
  unfold geodesicDist
  rw [ENNReal.iInf₂_add]
  refine le_iInf₂ fun γ hγ => ?_
  rw [ENNReal.add_iInf₂]
  refine le_iInf₂ fun γ' hγ' => ?_
  obtain ⟨hc, hM, h0, h1⟩ := hγ
  obtain ⟨hc', hM', h0', h1'⟩ := hγ'
  set β : ℝ → Euc m := fun t => if t ≤ 1 / 2 then γ (2 * t) else γ' (2 * t - 1) with hβ
  have hm : Set.MapsTo (fun t : ℝ => 2 * t) (Set.Icc 0 (1 / 2)) (Set.Icc 0 1) := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hm' : Set.MapsTo (fun t : ℝ => 2 * t - 1) (Set.Icc (1 / 2) 1) (Set.Icc 0 1) := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have he : Set.EqOn β (γ ∘ fun t : ℝ => 2 * t) (Set.Icc 0 (1 / 2)) := fun t ht => by
    simp only [hβ, Function.comp_apply, if_pos ht.2]
  have he' : Set.EqOn β (γ' ∘ fun t : ℝ => 2 * t - 1) (Set.Icc (1 / 2) 1) := fun t ht => by
    rcases ht.1.eq_or_lt with h | h
    · subst h
      have h2 : (2 : ℝ) * (1 / 2) = 1 := by norm_num
      simp only [hβ, Function.comp_apply, le_refl, if_true, h2, sub_self]
      rw [h1, h0']
    · simp only [hβ, Function.comp_apply, if_neg (not_le.mpr h)]
  have hun : Set.Icc (0 : ℝ) 1 = Set.Icc 0 (1 / 2) ∪ Set.Icc (1 / 2) 1 :=
    (Set.Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)).symm
  have hpath : IsPathIn M x z β := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hun]
      exact ((hc.comp (by fun_prop) hm).congr he).union_of_isClosed
        ((hc'.comp (by fun_prop) hm').congr he') isClosed_Icc isClosed_Icc
    · rw [hun]
      rintro t (ht | ht)
      · rw [he ht]; exact hM (hm ht)
      · rw [he' ht]; exact hM' (hm' ht)
    · rw [he ⟨le_rfl, by norm_num⟩]; simpa using h0
    · rw [he' ⟨by norm_num, le_rfl⟩]
      have h2 : (2 : ℝ) * 1 - 1 = 1 := by norm_num
      simp only [Function.comp_apply, h2]
      exact h1'
  refine (iInf₂_le β hpath).trans ?_
  have hadd := eVariationOn.Icc_add_Icc β (s := Set.univ) (a := 0) (b := 1 / 2) (c := 1)
    (by norm_num) (by norm_num) (Set.mem_univ _)
  simp only [Set.univ_inter] at hadd
  rw [← hadd, eVariationOn.congr he, eVariationOn.congr he']
  refine add_le_add (eVariationOn.comp_le_of_monotoneOn γ _ ?_ hm)
    (eVariationOn.comp_le_of_monotoneOn γ' _ ?_ hm')
  · exact fun s _ t _ hst => by linarith
  · exact fun s _ t _ hst => by linarith

theorem ofReal_norm_sub_le_geodesicDist (x y : Euc m) :
    ENNReal.ofReal ‖x - y‖ ≤ geodesicDist M x y := by
  refine le_iInf₂ fun γ hγ => ?_
  have h := eVariationOn.edist_le γ (s := Set.Icc (0 : ℝ) 1) (Set.left_mem_Icc.mpr zero_le_one)
    (Set.right_mem_Icc.mpr zero_le_one)
  rw [hγ.2.2.1, hγ.2.2.2] at h
  rwa [← dist_eq_norm, ← edist_dist]

/-- The path in `M` above the segment from `0` to the projection of `y - x`. -/
theorem GraphSystem.exists_graph_path (𝔾 : GraphSystem d M) {x y : Euc m} (hx : x ∈ M) (hy : y ∈ M)
    (hxy : ‖x - y‖ < 𝔾.r) : ∃ γ : ℝ → Euc m, IsPathIn M x y γ ∧
      LipschitzOnWith (Real.toNNReal (‖x - y‖ * (1 + 𝔾.K ^ 2 * ‖x - y‖ ^ 2))) γ (Set.Icc 0 1) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖x - γ t‖ ≤ ‖x - y‖ * (1 + 𝔾.K ^ 2 * ‖x - y‖ ^ 2) := by
  set v := 𝔾.coord x (y - x) with hv
  set c := ‖x - y‖ with hc
  have hc0 : 0 ≤ c := norm_nonneg _
  have hvc : ‖v‖ ≤ c := by rw [hc, norm_sub_rev]; exact 𝔾.norm_coord_le x _
  have htv : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖t • v‖ ≤ c := fun t ht => by
    rw [norm_smul, Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hvc
  have hL : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖𝔾.G x (s • v) - 𝔾.G x (t • v)‖ ≤ c * (1 + 𝔾.K ^ 2 * c ^ 2) * |s - t| := fun s hs t ht => by
    refine (𝔾.norm_G_sub_G_le hx hxy (htv t ht) (htv s hs)).trans ?_
    rw [← sub_smul, norm_smul, Real.norm_eq_abs]
    calc _ ≤ (1 + 𝔾.K ^ 2 * c ^ 2) * (|s - t| * c) := by gcongr
      _ = _ := by ring
  have hlip : LipschitzOnWith (Real.toNNReal (c * (1 + 𝔾.K ^ 2 * c ^ 2))) (fun t : ℝ => 𝔾.G x (t • v))
      (Set.Icc 0 1) := by
    refine LipschitzOnWith.of_dist_le_mul fun s hs t ht => ?_
    rw [dist_eq_norm, Real.dist_eq, Real.coe_toNNReal _ (by positivity)]
    exact hL s hs t ht
  have h0 : 𝔾.G x ((0 : ℝ) • v) = x := by rw [zero_smul, (𝔾.spec x hx).map_zero]
  have h1 : 𝔾.G x ((1 : ℝ) • v) = y := by
    rw [one_smul, hv]; exact 𝔾.G_coord hx hy (by rwa [norm_sub_rev])
  refine ⟨fun t : ℝ => 𝔾.G x (t • v), ⟨hlip.continuousOn, fun t ht => ?_, h0, h1⟩, hlip, fun t ht => ?_⟩
  · exact (𝔾.spec x hx).mem _ (mem_ball_zero_iff.mpr ((htv t ht).trans_lt hxy))
  · have h2 := hL 0 ⟨le_rfl, zero_le_one⟩ t ht
    rw [h0, zero_sub, abs_neg, abs_of_nonneg ht.1] at h2
    exact h2.trans (mul_le_of_le_one_right (by positivity) ht.2)

/-- For close points the geodesic distance is the chordal distance up to a term of third order. -/
theorem GraphSystem.exists_geodesicDist_le (𝔾 : GraphSystem d M) :
    ∃ C ρ : ℝ, 0 < C ∧ 0 < ρ ∧ ∀ x ∈ M, ∀ y ∈ M, ‖x - y‖ ≤ ρ →
      geodesicDist M x y ≤ ENNReal.ofReal (‖x - y‖ * (1 + C * ‖x - y‖ ^ 2)) := by
  have hr := 𝔾.r_pos
  have hK := 𝔾.K_pos
  refine ⟨𝔾.K ^ 2, 𝔾.r / 2, by positivity, by positivity, fun x hx y hy hxy => ?_⟩
  obtain ⟨γ, hγ, hlip, -⟩ := 𝔾.exists_graph_path hx hy (by linarith)
  refine (iInf₂_le γ hγ).trans ?_
  have h := hlip.comp_eVariationOn_le (g := id) (s := Set.Icc (0 : ℝ) 1) (Set.mapsTo_id _)
  rw [Function.comp_id, eVariationOn_id_Icc, sub_zero, ENNReal.ofReal_one, mul_one] at h
  exact h

/-- Close points of `M` are joined by paths in `M` that stay close to the first point. -/
theorem GraphSystem.exists_short_path (𝔾 : GraphSystem d M) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ x ∈ M, ∀ y ∈ M, ‖x - y‖ ≤ ρ →
      ∃ γ : ℝ → Euc m, ContinuousOn γ (Set.Icc 0 1) ∧ γ 0 = x ∧ γ 1 = y ∧
        ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ M ∧ ‖x - γ t‖ ≤ 2 * ‖x - y‖ := by
  have hr := 𝔾.r_pos
  have hK := 𝔾.K_pos
  refine ⟨min (𝔾.r / 2) (1 / 𝔾.K), by positivity, fun x hx y hy hxy => ?_⟩
  have h1 : ‖x - y‖ < 𝔾.r := by have := hxy.trans (min_le_left _ _); linarith
  have h2 : 𝔾.K * ‖x - y‖ ≤ 1 := by
    have := hxy.trans (min_le_right _ _)
    rw [le_div_iff₀ hK] at this
    linarith
  obtain ⟨γ, hγ, -, hd⟩ := 𝔾.exists_graph_path hx hy h1
  refine ⟨γ, hγ.1, hγ.2.2.1, hγ.2.2.2, fun t ht => ⟨hγ.2.1 ht, (hd t ht).trans ?_⟩⟩
  have h3 : 𝔾.K ^ 2 * ‖x - y‖ ^ 2 ≤ 1 := by
    rw [← mul_pow]; exact pow_le_one₀ (by positivity) h2
  nlinarith [norm_nonneg (x - y)]

theorem geodesicDist_of_notMem {x y : Euc m} (hx : x ∉ M) : geodesicDist M x y = ⊤ := by
  refine iInf₂_eq_top.mpr fun γ hγ => absurd ?_ hx
  rw [← hγ.2.2.1]
  exact hγ.2.1 (Set.left_mem_Icc.mpr zero_le_one)

theorem GraphSystem.measurable_geodesicDist (𝔾 : GraphSystem d M) (hM : IsClosed M) {x : Euc m}
    (hx : x ∈ M) : Measurable fun z => geodesicDist M z x := by
  obtain ⟨C, ρ, hC, hρ, hle⟩ := 𝔾.exists_geodesicDist_le
  refine measurable_of_Iio fun c => ?_
  set S : Set (Euc m) := (fun z => geodesicDist M z x) ⁻¹' Set.Iio c with hS
  have hSM : S ⊆ M := fun z hz => by
    by_contra h
    have hz' : geodesicDist M z x < c := hz
    rw [geodesicDist_of_notMem h] at hz'
    exact not_top_lt hz'
  have hSeq : S = M \ closure (M \ S) := by
    refine Set.Subset.antisymm (fun z hz => ⟨hSM hz, ?_⟩) fun z hz => ?_
    · rw [mem_closure_iff_nhds]
      push Not
      have hzc : geodesicDist M z x < c := hz
      have hcont : Tendsto (fun z' => ENNReal.ofReal (‖z' - z‖ * (1 + C * ‖z' - z‖ ^ 2)) +
          geodesicDist M z x) (𝓝 z) (𝓝 (geodesicDist M z x)) := by
        have h1 : Tendsto (fun z' : Euc m => ‖z' - z‖ * (1 + C * ‖z' - z‖ ^ 2)) (𝓝 z) (𝓝 0) := by
          have h2 : Continuous fun z' : Euc m => ‖z' - z‖ * (1 + C * ‖z' - z‖ ^ 2) := by fun_prop
          simpa using h2.tendsto z
        have h3 := (ENNReal.tendsto_ofReal h1).add_const (geodesicDist M z x)
        simpa using h3
      refine ⟨_, inter_mem (hcont.eventually (gt_mem_nhds hzc)) (Metric.ball_mem_nhds z hρ), ?_⟩
      rw [Set.eq_empty_iff_forall_notMem]
      rintro z' ⟨⟨h1, h2⟩, h3, h4⟩
      refine h4 ?_
      rw [Metric.mem_ball, dist_eq_norm] at h2
      exact ((geodesicDist_triangle z' z x).trans
        (add_le_add_left (hle z' h3 z (hSM hz) h2.le) _)).trans_lt h1
    · by_contra h
      exact hz.2 (subset_closure ⟨hz.1, h⟩)
  rw [hSeq]
  exact hM.measurableSet.diff isClosed_closure.measurableSet

end SphericalCrystallization
