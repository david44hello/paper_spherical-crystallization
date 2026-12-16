-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SphericalCrystallization.Theorems.T03_Periodization

@[expose] public section

namespace SphericalCrystallization

open scoped BigOperators Topology ENNReal Matrix Classical Polynomial
open MeasureTheory Filter

/-! ### Part 2: Fatou Lower Bounds, `L^1` Squeeze, and Vague Radial Shell Convergence -/

/-- Unified Fatou lower bound on `Set.Ioi 0`: if `f N t ≥ -g t` (`g ≥ 0` integrable) and
`liminf_{N → ∞} f N t ≥ f_lim t` pointwise on `Set.Ioi 0`, then
`liminf_{N → ∞} ∫ t in Ioi 0, f N t ≥ ∫ t in Ioi 0, f_lim t`. -/
lemma liminf_integral_ge_of_lower_bound {f : ℕ → ℝ → ℝ} {f_lim g : ℝ → ℝ}
    (hf_int : ∀ N : ℕ, 2 ≤ N → IntegrableOn (f N) (Set.Ioi 0) volume)
    (hflim_int : IntegrableOn f_lim (Set.Ioi 0) volume)
    (hg_int : IntegrableOn g (Set.Ioi 0) volume)
    (hlower : ∀ N : ℕ, 2 ≤ N → ∀ t ∈ Set.Ioi (0 : ℝ), -g t ≤ f N t)
    (hliminf : ∀ t ∈ Set.Ioi (0 : ℝ), ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, f_lim t - ε ≤ f N t) :
    ∀ ε : ℝ, 0 < ε →
      ∀ᶠ N : ℕ in atTop, (∫ t in Set.Ioi (0 : ℝ), f_lim t) - ε ≤ ∫ t in Set.Ioi (0 : ℝ), f N t := by
  intro ε hε
  -- Work with g' t = max (g t) (-f_lim t) so both f (n + 2) t + g' t ≥ 0 AND f_lim t + g' t ≥ 0!
  let g' : ℝ → ℝ := fun t => max (g t) (-f_lim t)
  have hg'_int : IntegrableOn g' (Set.Ioi 0) volume := hg_int.sup hflim_int.neg
  have hflim_g'_nn : ∀ t : ℝ, 0 ≤ f_lim t + g' t := fun t => by
    dsimp only [g']; linarith [le_max_right (g t) (-f_lim t)]
  have hf_g'_nn : ∀ N : ℕ, 2 ≤ N → ∀ t ∈ Set.Ioi (0 : ℝ), 0 ≤ f N t + g' t := fun N hN t ht => by
    dsimp only [g']; linarith [hlower N hN t ht, le_max_left (g t) (-f_lim t)]
  let F : ℕ → ℝ → ℝ≥0∞ := fun n t => ENNReal.ofReal (f (n + 2) t + g' t)
  have hF_meas : ∀ n : ℕ, AEMeasurable (F n) (volume.restrict (Set.Ioi (0 : ℝ))) := fun n =>
    ((hf_int (n + 2) (by omega)).add hg'_int).aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hfatou := lintegral_liminf_le' (μ := volume.restrict (Set.Ioi (0 : ℝ))) (u := (atTop : Filter ℕ)) hF_meas
  have hpt_le : ∀ᵐ t ∂(volume.restrict (Set.Ioi (0 : ℝ))),
      ENNReal.ofReal (f_lim t + g' t) ≤ liminf (fun n : ℕ => F n t) atTop := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ => ?_
    have hδ_pos : 0 < (δ : ℝ) := NNReal.coe_pos.mpr hδ
    have hev : ∀ᶠ n : ℕ in atTop, f_lim t - (δ : ℝ) ≤ f (n + 2) t :=
      (tendsto_add_atTop_nat 2).eventually (hliminf t ht (δ : ℝ) hδ_pos)
    have hlim_ge : ENNReal.ofReal (f_lim t + g' t - (δ : ℝ)) ≤ liminf (fun n : ℕ => F n t) atTop := by
      refine le_liminf_of_le (f := (atTop : Filter ℕ)) (by isBoundedDefault) ?_
      filter_upwards [hev] with n hn
      exact ENNReal.ofReal_le_ofReal (by linarith)
    calc ENNReal.ofReal (f_lim t + g' t)
        = ENNReal.ofReal ((f_lim t + g' t - (δ : ℝ)) + (δ : ℝ)) := by ring_nf
      _ ≤ ENNReal.ofReal (f_lim t + g' t - (δ : ℝ)) + ENNReal.ofReal (δ : ℝ) :=
          ENNReal.ofReal_add_le
      _ ≤ liminf (fun n : ℕ => F n t) atTop + (δ : ℝ≥0∞) := by
          rw [ENNReal.ofReal_coe_nnreal]
          gcongr
  have hflim_g'_int : IntegrableOn (fun t : ℝ => f_lim t + g' t) (Set.Ioi 0) volume :=
    hflim_int.add hg'_int
  have hLHS : ENNReal.ofReal ((∫ t in Set.Ioi (0 : ℝ), f_lim t) + ∫ t in Set.Ioi (0 : ℝ), g' t) ≤
      ∫⁻ t in Set.Ioi (0 : ℝ), liminf (fun n : ℕ => F n t) atTop := by
    rw [← integral_add hflim_int hg'_int,
      ofReal_integral_eq_lintegral_ofReal hflim_g'_int
        (Eventually.of_forall fun t => hflim_g'_nn t)]
    exact lintegral_mono_ae hpt_le
  have hRHS_eq : ∀ n : ℕ,
      (∫⁻ t in Set.Ioi (0 : ℝ), F n t) =
        ENNReal.ofReal ((∫ t in Set.Ioi (0 : ℝ), f (n + 2) t) + ∫ t in Set.Ioi (0 : ℝ), g' t) := by
    intro n
    have hfg_n : IntegrableOn (fun t : ℝ => f (n + 2) t + g' t) (Set.Ioi 0) volume :=
      (hf_int (n + 2) (by omega)).add hg'_int
    rw [← integral_add (hf_int (n + 2) (by omega)) hg'_int,
      ofReal_integral_eq_lintegral_ofReal hfg_n
        (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
            exact hf_g'_nn (n + 2) (by omega) t ht)]
  simp_rw [hRHS_eq] at hfatou
  have hcomb : ENNReal.ofReal ((∫ t in Set.Ioi (0 : ℝ), f_lim t) + ∫ t in Set.Ioi (0 : ℝ), g' t) ≤
      liminf (fun n : ℕ =>
        ENNReal.ofReal ((∫ t in Set.Ioi (0 : ℝ), f (n + 2) t) + ∫ t in Set.Ioi (0 : ℝ), g' t)) atTop :=
    le_trans hLHS hfatou
  let L : ℝ := (∫ t in Set.Ioi (0 : ℝ), f_lim t) + ∫ t in Set.Ioi (0 : ℝ), g' t
  have hev_n : ∀ᶠ n : ℕ in atTop,
      (∫ t in Set.Ioi (0 : ℝ), f_lim t) - ε ≤ ∫ t in Set.Ioi (0 : ℝ), f (n + 2) t := by
    by_cases hL_le : L ≤ ε
    · refine Eventually.of_forall fun n => ?_
      have hnn : 0 ≤ (∫ t in Set.Ioi (0 : ℝ), f (n + 2) t) + ∫ t in Set.Ioi (0 : ℝ), g' t := by
        rw [← integral_add (hf_int (n + 2) (by omega)) hg'_int]
        exact setIntegral_nonneg measurableSet_Ioi fun t ht => hf_g'_nn (n + 2) (by omega) t ht
      dsimp only [L] at hL_le; linarith
    · push Not at hL_le
      have hlt : ENNReal.ofReal (L - ε) <
          liminf (fun n : ℕ =>
            ENNReal.ofReal ((∫ t in Set.Ioi (0 : ℝ), f (n + 2) t) + ∫ t in Set.Ioi (0 : ℝ), g' t)) atTop :=
        lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)) hcomb
      have hev_en := eventually_lt_of_lt_liminf hlt
      filter_upwards [hev_en] with n hn
      have hnn : 0 ≤ (∫ t in Set.Ioi (0 : ℝ), f (n + 2) t) + ∫ t in Set.Ioi (0 : ℝ), g' t := by
        rw [← integral_add (hf_int (n + 2) (by omega)) hg'_int]
        exact setIntegral_nonneg measurableSet_Ioi fun t ht => hf_g'_nn (n + 2) (by omega) t ht
      have hle := (ENNReal.ofReal_le_ofReal_iff hnn).mp (le_of_lt hn)
      dsimp only [L] at hle; linarith
  rw [eventually_atTop] at hev_n ⊢
  obtain ⟨N₀, hN₀⟩ := hev_n
  refine ⟨N₀ + 2, fun N hN => ?_⟩
  have h1 := hN₀ (N - 2) (by omega)
  rwa [show N - 2 + 2 = N by omega] at h1

/-- Lifting a uniform-over-sequences asymptotic lower bound to `sInf`. -/
lemma eventually_le_sInf_of_forall_seq {α : ℕ → Type*} (hne : ∀ N, Nonempty (α N))
    (E : ∀ N, α N → ℝ) (a b : ℕ → ℝ) (hb : ∀ N, 2 ≤ N → 0 < b N)
    (_hbdd : ∀ N, 2 ≤ N → BddBelow { e : ℝ | ∃ X : α N, e = E N X })
    {c : ℝ}
    (hseq : ∀ X : ∀ N, α N, ∀ ε > 0, ∀ᶠ N in atTop, c - ε ≤ (E N (X N) - a N) / b N) :
    ∀ ε > 0, ∀ᶠ N in atTop, c - ε ≤ (sInf { e : ℝ | ∃ X : α N, e = E N X } - a N) / b N := by
  intro ε hε
  by_contra hnot
  have hfreq : ∃ᶠ N : ℕ in atTop,
      (sInf { e : ℝ | ∃ X : α N, e = E N X } - a N) / b N < c - ε := by
    rw [Filter.not_eventually] at hnot
    exact hnot.mono fun N hN => not_le.mp hN
  have hpick : ∀ N : ℕ, ∃ X : α N,
      (2 ≤ N ∧ (sInf { e : ℝ | ∃ Y : α N, e = E N Y } - a N) / b N < c - ε) →
        (E N X - a N) / b N < c - ε / 2 := by
    intro N
    by_cases hcond : 2 ≤ N ∧ (sInf { e : ℝ | ∃ Y : α N, e = E N Y } - a N) / b N < c - ε
    · have hbN : 0 < b N := hb N hcond.1
      have hlt_inf : sInf { e : ℝ | ∃ Y : α N, e = E N Y } < a N + b N * (c - ε / 2) := by
        have h1 := (div_lt_iff₀ hbN).mp hcond.2
        nlinarith
      obtain ⟨Y0⟩ := hne N
      have hS_ne : { e : ℝ | ∃ Y : α N, e = E N Y }.Nonempty := ⟨E N Y0, Y0, rfl⟩
      obtain ⟨e, ⟨X, rfl⟩, he_lt⟩ := exists_lt_of_csInf_lt hS_ne hlt_inf
      refine ⟨X, fun _ => ?_⟩
      rw [div_lt_iff₀ hbN]; linarith
    · obtain ⟨X0⟩ := hne N
      exact ⟨X0, fun h => absurd h hcond⟩
  choose X hX using hpick
  have hev_X := hseq X (ε / 2) (half_pos hε)
  have hfreq2 : ∃ᶠ N : ℕ in atTop,
      2 ≤ N ∧ (sInf { e : ℝ | ∃ Y : α N, e = E N Y } - a N) / b N < c - ε :=
    hfreq.and_eventually (eventually_ge_atTop 2) |>.mono fun _ ⟨h1, h2⟩ => ⟨h2, h1⟩
  obtain ⟨N, hN_cond, hN_ge⟩ := (hfreq2.and_eventually hev_X).exists
  linarith [hX N hN_cond]

/-- Lifting a uniform-over-sequences asymptotic upper bound to `sSup`. -/
lemma eventually_sSup_le_of_forall_seq {α : ℕ → Type*} (hne : ∀ N, Nonempty (α N))
    (E : ∀ N, α N → ℝ) (a b : ℕ → ℝ) (hb : ∀ N, 2 ≤ N → 0 < b N)
    (_hbdd : ∀ N, 2 ≤ N → BddAbove { e : ℝ | ∃ X : α N, e = E N X })
    {c : ℝ}
    (hseq : ∀ X : ∀ N, α N, ∀ ε > 0, ∀ᶠ N in atTop, (E N (X N) - a N) / b N ≤ c + ε) :
    ∀ ε > 0, ∀ᶠ N in atTop, (sSup { e : ℝ | ∃ X : α N, e = E N X } - a N) / b N ≤ c + ε := by
  intro ε hε
  by_contra hnot
  have hfreq : ∃ᶠ N : ℕ in atTop,
      c + ε < (sSup { e : ℝ | ∃ X : α N, e = E N X } - a N) / b N := by
    rw [Filter.not_eventually] at hnot
    exact hnot.mono fun N hN => not_le.mp hN
  have hpick : ∀ N : ℕ, ∃ X : α N,
      (2 ≤ N ∧ c + ε < (sSup { e : ℝ | ∃ Y : α N, e = E N Y } - a N) / b N) →
        c + ε / 2 < (E N X - a N) / b N := by
    intro N
    by_cases hcond : 2 ≤ N ∧ c + ε < (sSup { e : ℝ | ∃ Y : α N, e = E N Y } - a N) / b N
    · have hbN : 0 < b N := hb N hcond.1
      have hlt_sup : a N + b N * (c + ε / 2) < sSup { e : ℝ | ∃ Y : α N, e = E N Y } := by
        have h1 := (lt_div_iff₀ hbN).mp hcond.2
        nlinarith
      obtain ⟨Y0⟩ := hne N
      have hS_ne : { e : ℝ | ∃ Y : α N, e = E N Y }.Nonempty := ⟨E N Y0, Y0, rfl⟩
      obtain ⟨e, ⟨X, rfl⟩, he_gt⟩ := exists_lt_of_lt_csSup hS_ne hlt_sup
      refine ⟨X, fun _ => ?_⟩
      rw [lt_div_iff₀ hbN]; linarith
    · obtain ⟨X0⟩ := hne N
      exact ⟨X0, fun h => absurd h hcond⟩
  choose X hX using hpick
  have hev_X := hseq X (ε / 2) (half_pos hε)
  have hfreq2 : ∃ᶠ N : ℕ in atTop,
      2 ≤ N ∧ c + ε < (sSup { e : ℝ | ∃ Y : α N, e = E N Y } - a N) / b N :=
    hfreq.and_eventually (eventually_ge_atTop 2) |>.mono fun _ ⟨h1, h2⟩ => ⟨h2, h1⟩
  obtain ⟨N, hN_cond, hN_le⟩ := (hfreq2.and_eventually hev_X).exists
  linarith [hX N hN_cond]

/-- Unified `L^1` squeeze lemma (eq. 3.37): if `f N t ≥ -g t`, `liminf f N t ≥ f_lim t`,
and `∫ f N → ∫ f_lim`, then `∫ |f N - f_lim| → 0`. -/
lemma tendsto_l1_of_liminf_and_integral_tendsto {f : ℕ → ℝ → ℝ} {f_lim g : ℝ → ℝ}
    (hf_int : ∀ N : ℕ, 2 ≤ N → IntegrableOn (f N) (Set.Ioi 0) volume)
    (hflim_int : IntegrableOn f_lim (Set.Ioi 0) volume)
    (hg_int : IntegrableOn g (Set.Ioi 0) volume)
    (hlower : ∀ N : ℕ, 2 ≤ N → ∀ t ∈ Set.Ioi (0 : ℝ), -g t ≤ f N t)
    (hliminf : ∀ t ∈ Set.Ioi (0 : ℝ), ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, f_lim t - ε ≤ f N t)
    (hint_lim : Tendsto (fun N : ℕ => ∫ t in Set.Ioi (0 : ℝ), f N t) atTop
      (nhds (∫ t in Set.Ioi (0 : ℝ), f_lim t))) :
    Tendsto (fun N : ℕ => ∫ t in Set.Ioi (0 : ℝ), |f N t - f_lim t|) atTop (nhds 0) := by
  let wNeg : ℕ → ℝ → ℝ := fun n t => max (f_lim t - f (n + 2) t) 0
  have hwNeg_lim : Tendsto (fun n : ℕ => ∫ t in Set.Ioi (0 : ℝ), wNeg n t) atTop (nhds 0) := by
    have hdom_int : IntegrableOn (fun t => max (g t) 0 + |f_lim t|) (Set.Ioi 0) volume :=
      (hg_int.sup integrableOn_zero).add hflim_int.norm
    have hlim0 : Tendsto (fun n : ℕ => ∫ t in Set.Ioi (0 : ℝ), wNeg n t) atTop
        (nhds (∫ _ in Set.Ioi (0 : ℝ), (0 : ℝ))) := by
      refine tendsto_integral_of_dominated_convergence (fun t => max (g t) 0 + |f_lim t|)
        (fun n => ((hflim_int.sub (hf_int (n + 2) (by omega))).aestronglyMeasurable).sup
          aestronglyMeasurable_const)
        hdom_int ?_ ?_
      · intro n
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        dsimp only [wNeg]
        have hnn : 0 ≤ max (f_lim t - f (n + 2) t) 0 := le_max_right _ _
        rw [Real.norm_eq_abs, abs_of_nonneg hnn]
        refine max_le ?_ (add_nonneg (le_max_right _ _) (abs_nonneg _))
        have h1 := hlower (n + 2) (by omega) t ht
        have h2 : f_lim t ≤ |f_lim t| := le_abs_self _
        have h3 : g t ≤ max (g t) 0 := le_max_left _ _
        linarith
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        rw [Metric.tendsto_atTop]
        intro ε hε
        have hev : ∀ᶠ n : ℕ in atTop, f_lim t - ε / 2 ≤ f (n + 2) t :=
          (tendsto_add_atTop_nat 2).eventually (hliminf t ht (ε / 2) (half_pos hε))
        obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev
        refine ⟨N₀, fun n hn => ?_⟩
        dsimp only [wNeg]
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (le_max_right _ _)]
        exact max_lt (by linarith [hN₀ n hn]) hε
    simpa only [integral_zero] using hlim0
  have hshift_lim : Tendsto (fun n : ℕ => ∫ t in Set.Ioi (0 : ℝ), |f (n + 2) t - f_lim t|) atTop (nhds 0) := by
    have hsub_lim : Tendsto (fun n : ℕ =>
        (∫ t in Set.Ioi (0 : ℝ), f (n + 2) t) - ∫ t in Set.Ioi (0 : ℝ), f_lim t) atTop (nhds 0) := by
      have h1 := (hint_lim.comp (tendsto_add_atTop_nat 2)).sub
        (tendsto_const_nhds (x := ∫ t in Set.Ioi (0 : ℝ), f_lim t))
      rw [sub_self] at h1
      exact h1
    have hcomb := hsub_lim.add (hwNeg_lim.const_mul 2)
    rw [mul_zero, add_zero] at hcomb
    refine hcomb.congr fun n => ?_
    have hdiff_int : IntegrableOn (fun t : ℝ => f (n + 2) t - f_lim t) (Set.Ioi 0) volume :=
      (hf_int (n + 2) (by omega)).sub hflim_int
    have hw_int : IntegrableOn (fun t : ℝ => 2 * wNeg n t) (Set.Ioi 0) volume :=
      ((hflim_int.sub (hf_int (n + 2) (by omega))).sup integrableOn_zero).const_mul 2
    rw [← integral_sub (hf_int (n + 2) (by omega)) hflim_int, ← integral_const_mul,
      ← integral_add hdiff_int hw_int]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    dsimp only [wNeg]
    rcases le_total (f (n + 2) t) (f_lim t) with hle | hge
    · rw [max_eq_left (by linarith), abs_of_nonpos (by linarith)]; ring
    · rw [max_eq_right (by linarith), abs_of_nonneg (by linarith)]; ring
  rw [Metric.tendsto_atTop] at hshift_lim ⊢
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := hshift_lim ε hε
  refine ⟨N₀ + 2, fun N hN => ?_⟩
  have h1 := hN₀ (N - 2) (by omega)
  rwa [show N - 2 + 2 = N by omega] at h1

/-- Monotonicity recovery (eq. 3.38): if `∫_{Ioc a b} |H_N(t) - Θ_Λ(t)| dt → 0` for every
`0 < a < b`, then `H_N(t) → Θ_Λ(t)` pointwise for every `t > 0`. -/
lemma tendsto_gaussH_of_l1 {d m : ℕ} (Λ : UnitLattice d) (M : HomogeneousManifold d m)
    (X : ∀ N : ℕ, Config M.carrier N)
    (hl1 : ∀ a b : ℝ, 0 < a → a < b →
      Tendsto (fun N : ℕ => ∫ t in Set.Ioc a b, |gaussH M.vol d (X N).1 t - Λ.thetaSeries t|)
        atTop (nhds 0)) :
    ∀ t : ℝ, 0 < t → Tendsto (fun N : ℕ => gaussH M.vol d (X N).1 t) atTop (nhds (Λ.thetaSeries t)) := by
  intro t ht
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hcont : ContinuousAt Λ.thetaSeries t :=
    (unitLattice_theta_continuousOn Λ).continuousAt (Ioi_mem_nhds ht)
  obtain ⟨δ0, hδ0_pos, hδ0⟩ := Metric.continuousAt_iff.mp hcont (ε / 2) (half_pos hε)
  let δ : ℝ := min (t / 2) (δ0 / 2)
  have hδ_pos : 0 < δ := by positivity
  have ht_sub_pos : 0 < t - δ := by
    have : δ ≤ t / 2 := min_le_left _ _; linarith
  have hH_anti : ∀ N : ℕ, ∀ u v : ℝ, u ≤ v → gaussH M.vol d (X N).1 v ≤ gaussH M.vol d (X N).1 u := by
    intro N u v huv
    unfold gaussH
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    apply Real.exp_le_exp.mpr
    have hnn : 0 ≤ Real.pi * (microScale M.vol d N * ‖(X N).1 i - (X N).1 j‖) ^ 2 := by positivity
    nlinarith
  have hH_cont : ∀ N : ℕ, Continuous (gaussH M.vol d (X N).1) := fun N => by
    unfold gaussH; fun_prop
  have hL_cont : ContinuousOn Λ.thetaSeries (Set.Icc (t - δ) (t + δ)) :=
    (unitLattice_theta_continuousOn Λ).mono fun u hu => lt_of_lt_of_le ht_sub_pos hu.1
  have hl1_L := hl1 (t - δ) t ht_sub_pos (by linarith)
  have hl1_R := hl1 t (t + δ) ht (by linarith)
  obtain ⟨N1, hN1⟩ := eventually_atTop.mp (hl1_L.eventually (Iio_mem_nhds (by positivity : 0 < δ * (ε / 2))))
  obtain ⟨N2, hN2⟩ := eventually_atTop.mp (hl1_R.eventually (Iio_mem_nhds (by positivity : 0 < δ * (ε / 2))))
  refine ⟨max N1 N2, fun N hN => ?_⟩
  have hvol_L : (volume (Set.Ioc (t - δ) t)).toReal = δ := by
    rw [Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith)]; ring
  have hvol_R : (volume (Set.Ioc t (t + δ))).toReal = δ := by
    rw [Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith)]; ring
  have hint_H_L : IntegrableOn (gaussH M.vol d (X N).1) (Set.Ioc (t - δ) t) volume :=
    (hH_cont N).continuousOn.integrableOn_compact isCompact_Icc |>.mono_set Set.Ioc_subset_Icc_self
  have hint_H_R : IntegrableOn (gaussH M.vol d (X N).1) (Set.Ioc t (t + δ)) volume :=
    (hH_cont N).continuousOn.integrableOn_compact isCompact_Icc |>.mono_set Set.Ioc_subset_Icc_self
  have hint_L_L : IntegrableOn Λ.thetaSeries (Set.Ioc (t - δ) t) volume :=
    (hL_cont.mono fun u hu => ⟨hu.1, le_trans hu.2 (by linarith)⟩).integrableOn_compact isCompact_Icc
      |>.mono_set Set.Ioc_subset_Icc_self
  have hint_L_R : IntegrableOn Λ.thetaSeries (Set.Ioc t (t + δ)) volume :=
    (hL_cont.mono fun u hu => ⟨le_trans (by linarith) hu.1, hu.2⟩).integrableOn_compact isCompact_Icc
      |>.mono_set Set.Ioc_subset_Icc_self
  -- Upper bound from [t - δ, t]
  have hupper : gaussH M.vol d (X N).1 t < Λ.thetaSeries t + ε := by
    have h1 : δ * gaussH M.vol d (X N).1 t ≤ ∫ u in Set.Ioc (t - δ) t, gaussH M.vol d (X N).1 u := by
      calc δ * gaussH M.vol d (X N).1 t
          = ∫ _ in Set.Ioc (t - δ) t, gaussH M.vol d (X N).1 t := by
            rw [setIntegral_const, smul_eq_mul, measureReal_def, hvol_L]
        _ ≤ ∫ u in Set.Ioc (t - δ) t, gaussH M.vol d (X N).1 u :=
            setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne)) hint_H_L
              measurableSet_Ioc fun u hu => hH_anti N u t hu.2
    have h2 : (∫ u in Set.Ioc (t - δ) t, gaussH M.vol d (X N).1 u) ≤
        (∫ u in Set.Ioc (t - δ) t, Λ.thetaSeries u) +
        (∫ u in Set.Ioc (t - δ) t, |gaussH M.vol d (X N).1 u - Λ.thetaSeries u|) := by
      have habs_L : IntegrableOn (fun u => |gaussH M.vol d (X N).1 u - Λ.thetaSeries u|) (Set.Ioc (t - δ) t) volume :=
        (hint_H_L.sub hint_L_L).abs
      rw [← integral_add hint_L_L habs_L]
      refine setIntegral_mono_on hint_H_L (hint_L_L.add habs_L)
        measurableSet_Ioc fun u _ => by linarith [le_abs_self (gaussH M.vol d (X N).1 u - Λ.thetaSeries u)]
    have h3 : (∫ u in Set.Ioc (t - δ) t, Λ.thetaSeries u) ≤ δ * (Λ.thetaSeries t + ε / 2) := by
      calc (∫ u in Set.Ioc (t - δ) t, Λ.thetaSeries u)
          ≤ ∫ _ in Set.Ioc (t - δ) t, (Λ.thetaSeries t + ε / 2) := by
            refine setIntegral_mono_on hint_L_L (integrableOn_const (hs := measure_Ioc_lt_top.ne))
              measurableSet_Ioc fun u hu => ?_
            have hd : dist u t < δ0 := by
              rw [Real.dist_eq, abs_of_nonpos (by linarith [hu.2])]
              have : δ ≤ δ0 / 2 := min_le_right _ _; linarith [hu.1]
            have := hδ0 hd
            rw [Real.dist_eq] at this; linarith [(abs_lt.mp this).2]
        _ = δ * (Λ.thetaSeries t + ε / 2) := by
            rw [setIntegral_const, smul_eq_mul, measureReal_def, hvol_L]
    have h4 := hN1 N (le_trans (le_max_left _ _) hN)
    nlinarith
  -- Lower bound from [t, t + δ]
  have hlower_bd : Λ.thetaSeries t - ε < gaussH M.vol d (X N).1 t := by
    have h1 : (∫ u in Set.Ioc t (t + δ), gaussH M.vol d (X N).1 u) ≤ δ * gaussH M.vol d (X N).1 t := by
      calc (∫ u in Set.Ioc t (t + δ), gaussH M.vol d (X N).1 u)
          ≤ ∫ _ in Set.Ioc t (t + δ), gaussH M.vol d (X N).1 t :=
            setIntegral_mono_on hint_H_R (integrableOn_const (hs := measure_Ioc_lt_top.ne))
              measurableSet_Ioc fun u hu => hH_anti N t u (le_of_lt hu.1)
        _ = δ * gaussH M.vol d (X N).1 t := by
            rw [setIntegral_const, smul_eq_mul, measureReal_def, hvol_R]
    have h2 : (∫ u in Set.Ioc t (t + δ), Λ.thetaSeries u) -
        (∫ u in Set.Ioc t (t + δ), |gaussH M.vol d (X N).1 u - Λ.thetaSeries u|) ≤
        ∫ u in Set.Ioc t (t + δ), gaussH M.vol d (X N).1 u := by
      have habs_R : IntegrableOn (fun u => |gaussH M.vol d (X N).1 u - Λ.thetaSeries u|) (Set.Ioc t (t + δ)) volume :=
        (hint_H_R.sub hint_L_R).abs
      rw [← integral_sub hint_L_R habs_R]
      refine setIntegral_mono_on (hint_L_R.sub habs_R) hint_H_R
        measurableSet_Ioc fun u _ => by linarith [neg_abs_le (gaussH M.vol d (X N).1 u - Λ.thetaSeries u)]
    have h3 : δ * (Λ.thetaSeries t - ε / 2) ≤ ∫ u in Set.Ioc t (t + δ), Λ.thetaSeries u := by
      calc δ * (Λ.thetaSeries t - ε / 2)
          = ∫ _ in Set.Ioc t (t + δ), (Λ.thetaSeries t - ε / 2) := by
            rw [setIntegral_const, smul_eq_mul, measureReal_def, hvol_R]
        _ ≤ ∫ u in Set.Ioc t (t + δ), Λ.thetaSeries u := by
            refine setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne)) hint_L_R
              measurableSet_Ioc fun u hu => ?_
            have hd : dist u t < δ0 := by
              rw [Real.dist_eq, abs_of_nonneg (by linarith [hu.1])]
              have : δ ≤ δ0 / 2 := min_le_right _ _; linarith [hu.2]
            have := hδ0 hd
            rw [Real.dist_eq] at this; linarith [(abs_lt.mp this).1]
    have h4 := hN2 N (le_trans (le_max_right _ _) hN)
    nlinarith
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

/-- Vague radial shell convergence (eqs. 3.39–3.40) from pointwise Gaussian saturation
`H_N(t) → Θ_Λ(t)` for all `t > 0`, via Weierstrass approximation on `[0, 1]`. -/
lemma vague_radial_convergence_of_gaussH_tendsto {d m : ℕ} (Λ : UnitLattice d)
    (M : HomogeneousManifold d m) (X : ∀ N : ℕ, Config M.carrier N)
    (hsat : ∀ t : ℝ, 0 < t →
      Tendsto (fun N : ℕ => gaussH M.vol d (X N).1 t) atTop (nhds (Λ.thetaSeries t)))
    (f : ℝ → ℝ) (hf_cont : Continuous f)
    (hf_supp : ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ r : ℝ, R₀ ≤ r → f r = 0) :
    Tendsto
      (fun N : ℕ =>
        (1 / (N : ℝ)) * ∑ i : Fin N, ∑ j : Fin N,
          if i = j then (0 : ℝ) else f (microScale M.vol d N * ‖(X N).1 i - (X N).1 j‖))
      atTop
      (nhds (∑' n : Fin d → ℤ, if n = 0 then (0 : ℝ) else f ‖Λ.point n‖)) := by
  obtain ⟨R₀, hR₀_pos, hR₀⟩ := hf_supp
  -- Define g(u) = u⁻¹ * f(√(-log u / π)) on (0, 1], g(0) = 0; identically 0 near 0!
  let g : ℝ → ℝ := fun u =>
    if u ≤ 0 then 0 else u⁻¹ * f (Real.sqrt (-Real.log u / Real.pi))
  have hg_cont : ContinuousOn g (Set.Icc (0 : ℝ) 1) := by
    intro u hu
    by_cases hu_pos : 0 < u
    · have hmem : Set.Ioi (0 : ℝ) ∈ 𝓝 u := Ioi_mem_nhds hu_pos
      have hc : ContinuousAt (fun x : ℝ => x⁻¹ * f (Real.sqrt (-Real.log x / Real.pi))) u := by
        refine (continuousAt_inv₀ hu_pos.ne').mul ?_
        refine (hf_cont.continuousAt).comp ?_
        exact Real.continuous_sqrt.continuousAt.comp
          (((Real.continuousAt_log hu_pos.ne').neg).div_const Real.pi)
      have hev : g =ᶠ[𝓝 u] (fun x : ℝ => x⁻¹ * f (Real.sqrt (-Real.log x / Real.pi))) := by
        filter_upwards [hmem] with x hx
        dsimp only [g]; simp only [not_le.mpr hx, ↓reduceIte]
      exact (hc.congr hev.symm).continuousWithinAt
    · have hu0 : u = 0 := le_antisymm (not_lt.mp hu_pos) hu.1
      subst hu0
      let u_cut : ℝ := Real.exp (-Real.pi * R₀ ^ 2)
      have hu_cut_pos : 0 < u_cut := Real.exp_pos _
      have hev0 : g =ᶠ[𝓝 (0 : ℝ)] (fun _ => (0 : ℝ)) := by
        filter_upwards [Iio_mem_nhds hu_cut_pos] with x hx
        dsimp only [g]
        by_cases hx0 : x ≤ 0
        · simp [hx0]
        · simp only [hx0, ↓reduceIte]
          have hx_pos : 0 < x := lt_of_not_ge hx0
          have hlog_lt : Real.log x < -Real.pi * R₀ ^ 2 := by
            rw [← Real.log_exp (-Real.pi * R₀ ^ 2)]
            exact Real.log_lt_log hx_pos hx
          have hge_R0 : R₀ ≤ Real.sqrt (-Real.log x / Real.pi) := by
            rw [← Real.sqrt_sq hR₀_pos.le]
            apply Real.sqrt_le_sqrt
            rw [le_div_iff₀ Real.pi_pos]
            linarith
          rw [hR₀ _ hge_R0, mul_zero]
      exact ((continuousAt_const : ContinuousAt (fun _ : ℝ => (0 : ℝ)) 0).congr hev0.symm).continuousWithinAt
  have hg_eval : ∀ r : ℝ, 0 ≤ r →
      Real.exp (-Real.pi * r ^ 2) * g (Real.exp (-Real.pi * r ^ 2)) = f r := by
    intro r hr
    have hu_pos : 0 < Real.exp (-Real.pi * r ^ 2) := Real.exp_pos _
    dsimp only [g]
    simp only [not_le.mpr hu_pos, ↓reduceIte]
    rw [Real.log_exp, show -(-Real.pi * r ^ 2) / Real.pi = r ^ 2 by field_simp [Real.pi_pos.ne'],
      Real.sqrt_sq hr, mul_inv_cancel_left₀ hu_pos.ne']
  -- Summability of f ‖Λ.point n‖ (finitely many nonzero terms, or bounded by C * exp(-π ‖v‖^2)!)
  have hf_le_exp : ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 0 ≤ r → |f r| ≤ C * Real.exp (-Real.pi * r ^ 2) := by
    obtain ⟨M_f, hM_f⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := R₀)).exists_bound_of_continuousOn hf_cont.continuousOn
    refine ⟨max M_f 1 * Real.exp (Real.pi * R₀ ^ 2), by positivity, fun r hr => ?_⟩
    by_cases hr_le : r ≤ R₀
    · have hf_bd : |f r| ≤ max M_f 1 := le_trans (hM_f r ⟨hr, hr_le⟩) (le_max_left _ _)
      have hexp_ge : 1 ≤ Real.exp (Real.pi * R₀ ^ 2) * Real.exp (-Real.pi * r ^ 2) := by
        rw [← Real.exp_add]
        exact Real.one_le_exp (by
          have : r ^ 2 ≤ R₀ ^ 2 := pow_le_pow_left₀ hr hr_le 2
          nlinarith [Real.pi_pos])
      calc |f r| ≤ max M_f 1 * 1 := by linarith
        _ ≤ max M_f 1 * (Real.exp (Real.pi * R₀ ^ 2) * Real.exp (-Real.pi * r ^ 2)) :=
            mul_le_mul_of_nonneg_left hexp_ge (by positivity)
        _ = (max M_f 1 * Real.exp (Real.pi * R₀ ^ 2)) * Real.exp (-Real.pi * r ^ 2) := by ring
    · rw [hR₀ r (le_of_not_ge hr_le), abs_zero]; positivity
  obtain ⟨Cf, hCf, hCf_le⟩ := hf_le_exp
  have hf_lat_summ : Summable (fun n : Fin d → ℤ => if n = 0 then (0 : ℝ) else f ‖Λ.point n‖) := by
    refine Summable.of_norm_bounded (g := fun n => Cf * Real.exp (-Real.pi * 1 * ‖Λ.point n‖ ^ 2))
      ((unitLattice_theta_summable Λ zero_lt_one).mul_left Cf) fun n => ?_
    by_cases hn : n = 0
    · simp only [hn, ↓reduceIte, norm_zero]; positivity
    · simp only [hn, ↓reduceIte, Real.norm_eq_abs, mul_one]
      exact hCf_le ‖Λ.point n‖ (norm_nonneg _)
  -- Main ε-approximation via Weierstrass on [0, 1]
  rw [Metric.tendsto_atTop]
  intro ε hε
  let M_th : ℝ := Λ.thetaSeries 1 + 1
  have hM_th_pos : 0 < M_th := by
    have := unitLattice_theta_sub_one_nonneg Λ zero_lt_one; dsimp only [M_th]; linarith
  let η : ℝ := ε / (4 * M_th)
  have hη_pos : 0 < η := by positivity
  obtain ⟨P, hP⟩ := exists_polynomial_near_of_continuousOn 0 1 g hg_cont η hη_pos
  have hP_rad : ∀ r : ℝ, 0 ≤ r →
      |Real.exp (-Real.pi * r ^ 2) * P.eval (Real.exp (-Real.pi * r ^ 2)) - f r| ≤
        η * Real.exp (-Real.pi * r ^ 2) := by
    intro r hr
    let u : ℝ := Real.exp (-Real.pi * r ^ 2)
    have hu_mem : u ∈ Set.Icc (0 : ℝ) 1 := ⟨Real.exp_nonneg _,
      Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos, sq_nonneg r])⟩
    rw [← hg_eval r hr, ← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
    exact mul_le_mul_of_nonneg_right (le_of_lt (hP u hu_mem)) (Real.exp_nonneg _)
  -- Evaluate polynomial sum for X N and for Λ
  have hP_eval_N : ∀ N : ℕ, 2 ≤ N →
      (1 / (N : ℝ)) * (∑ i : Fin N, ∑ j : Fin N,
        if i = j then (0 : ℝ)
        else Real.exp (-Real.pi * (microScale M.vol d N * ‖(X N).1 i - (X N).1 j‖) ^ 2) *
          P.eval (Real.exp (-Real.pi * (microScale M.vol d N * ‖(X N).1 i - (X N).1 j‖) ^ 2))) =
      ∑ k ∈ Finset.range (P.natDegree + 1),
        P.coeff k * (gaussH M.vol d (X N).1 ((k : ℝ) + 1) - 1) := by
    intro N hN
    have hN_pos : 0 < N := by omega
    have hpoly_eq : ∀ u : ℝ, u * P.eval u = ∑ k ∈ Finset.range (P.natDegree + 1), P.coeff k * u ^ (k + 1) := by
      intro u
      rw [Polynomial.eval_eq_sum_range, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    have hexp_pow : ∀ (r : ℝ) (k : ℕ),
        (Real.exp (-Real.pi * r ^ 2)) ^ (k + 1) = Real.exp (-Real.pi * ((k : ℝ) + 1) * r ^ 2) := by
      intro r k; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have hstep1 : ∀ i j : Fin N,
        (if i = j then (0 : ℝ)
        else Real.exp (-Real.pi * (microScale M.vol d N * ‖(X N).1 i - (X N).1 j‖) ^ 2) *
          P.eval (Real.exp (-Real.pi * (microScale M.vol d N * ‖(X N).1 i - (X N).1 j‖) ^ 2))) =
        ∑ k ∈ Finset.range (P.natDegree + 1),
          P.coeff k * (if i = j then (0 : ℝ)
            else Real.exp (-Real.pi * ((k : ℝ) + 1) * (microScale M.vol d N * ‖(X N).1 i - (X N).1 j‖) ^ 2)) := by
      intro i j
      by_cases hij : i = j
      · simp [hij]
      · simp only [hij, ↓reduceIte, hpoly_eq, hexp_pow]
    simp_rw [hstep1]
    have hswap1 :
        (∑ i : Fin N, ∑ j : Fin N, ∑ k ∈ Finset.range (P.natDegree + 1),
          P.coeff k * (if i = j then (0 : ℝ)
            else Real.exp (-Real.pi * ((k : ℝ) + 1) * (microScale M.vol d N * ‖(X N).1 i - (X N).1 j‖) ^ 2))) =
        ∑ k ∈ Finset.range (P.natDegree + 1), P.coeff k *
          (∑ i : Fin N, ∑ j : Fin N, if i = j then (0 : ℝ)
            else Real.exp (-Real.pi * ((k : ℝ) + 1) * (microScale M.vol d N * ‖(X N).1 i - (X N).1 j‖) ^ 2)) := by
      calc (∑ i : Fin N, ∑ j : Fin N, ∑ k ∈ Finset.range (P.natDegree + 1),
              P.coeff k * (if i = j then (0 : ℝ)
                else Real.exp (-Real.pi * ((k : ℝ) + 1) * (microScale M.vol d N * ‖(X N).1 i - (X N).1 j‖) ^ 2)))
          = ∑ i : Fin N, ∑ k ∈ Finset.range (P.natDegree + 1), ∑ j : Fin N,
              P.coeff k * (if i = j then (0 : ℝ)
                else Real.exp (-Real.pi * ((k : ℝ) + 1) * (microScale M.vol d N * ‖(X N).1 i - (X N).1 j‖) ^ 2)) :=
            Finset.sum_congr rfl fun i _ => Finset.sum_comm
        _ = ∑ k ∈ Finset.range (P.natDegree + 1), ∑ i : Fin N, ∑ j : Fin N,
              P.coeff k * (if i = j then (0 : ℝ)
                else Real.exp (-Real.pi * ((k : ℝ) + 1) * (microScale M.vol d N * ‖(X N).1 i - (X N).1 j‖) ^ 2)) :=
            Finset.sum_comm
        _ = ∑ k ∈ Finset.range (P.natDegree + 1), P.coeff k *
              (∑ i : Fin N, ∑ j : Fin N, if i = j then (0 : ℝ)
                else Real.exp (-Real.pi * ((k : ℝ) + 1) * (microScale M.vol d N * ‖(X N).1 i - (X N).1 j‖) ^ 2)) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
    rw [hswap1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [gaussH_sub_one M.vol d (X N).1 ((k : ℝ) + 1) hN_pos]; ring
  have hP_eval_L :
      (∑' n : Fin d → ℤ,
        if n = 0 then (0 : ℝ)
        else Real.exp (-Real.pi * ‖Λ.point n‖ ^ 2) * P.eval (Real.exp (-Real.pi * ‖Λ.point n‖ ^ 2))) =
      ∑ k ∈ Finset.range (P.natDegree + 1), P.coeff k * (Λ.thetaSeries ((k : ℝ) + 1) - 1) := by
    have hpoly_eq : ∀ u : ℝ, u * P.eval u = ∑ k ∈ Finset.range (P.natDegree + 1), P.coeff k * u ^ (k + 1) := by
      intro u; rw [Polynomial.eval_eq_sum_range, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    have hexp_pow : ∀ (r : ℝ) (k : ℕ),
        (Real.exp (-Real.pi * r ^ 2)) ^ (k + 1) = Real.exp (-Real.pi * ((k : ℝ) + 1) * r ^ 2) := by
      intro r k; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have hterm_eq : ∀ n : Fin d → ℤ,
        (if n = 0 then (0 : ℝ)
        else Real.exp (-Real.pi * ‖Λ.point n‖ ^ 2) * P.eval (Real.exp (-Real.pi * ‖Λ.point n‖ ^ 2))) =
        ∑ k ∈ Finset.range (P.natDegree + 1),
          P.coeff k * (if n = 0 then (0 : ℝ)
            else Real.exp (-Real.pi * ((k : ℝ) + 1) * ‖Λ.point n‖ ^ 2)) := by
      intro n
      by_cases hn : n = 0
      · simp [hn]
      · simp only [hn, ↓reduceIte, hpoly_eq, hexp_pow]
    simp_rw [hterm_eq]
    have hsumm_k : ∀ k ∈ Finset.range (P.natDegree + 1),
        Summable (fun n : Fin d → ℤ =>
          P.coeff k * (if n = 0 then (0 : ℝ) else Real.exp (-Real.pi * ((k : ℝ) + 1) * ‖Λ.point n‖ ^ 2))) := by
      intro k _
      have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hs := unitLattice_theta_summable Λ hk_pos
      have hs_off : Summable (fun n : Fin d → ℤ =>
          if n = 0 then (0 : ℝ) else Real.exp (-Real.pi * ((k : ℝ) + 1) * ‖Λ.point n‖ ^ 2)) :=
        Summable.of_nonneg_of_le (fun n => by split_ifs <;> [exact le_rfl; exact Real.exp_nonneg _])
          (fun n => by split_ifs <;> [exact Real.exp_nonneg _; exact le_rfl]) hs
      exact hs_off.mul_left _
    rw [Summable.tsum_finsetSum hsumm_k]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [tsum_mul_left, ← unitLattice_theta_sub_one_eq Λ (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
  -- Polynomial sum converges as N → ∞
  have hP_tendsto : Tendsto
      (fun N : ℕ => ∑ k ∈ Finset.range (P.natDegree + 1),
        P.coeff k * (gaussH M.vol d (X N).1 ((k : ℝ) + 1) - 1))
      atTop
      (nhds (∑ k ∈ Finset.range (P.natDegree + 1), P.coeff k * (Λ.thetaSeries ((k : ℝ) + 1) - 1))) := by
    refine tendsto_finsetSum _ fun k _ => ?_
    exact ((hsat ((k : ℝ) + 1) (by positivity)).sub tendsto_const_nhds).const_mul (P.coeff k)
  obtain ⟨N1, hN1⟩ := eventually_atTop.mp (hP_tendsto.eventually
    (Metric.ball_mem_nhds _ (by linarith : (0 : ℝ) < ε / 4)))
  obtain ⟨N2, hN2⟩ := eventually_atTop.mp ((hsat 1 zero_lt_one).eventually
    (Iio_mem_nhds (by linarith : Λ.thetaSeries 1 < Λ.thetaSeries 1 + 1)))
  -- Bound the approximation error on Λ
  have hL_err : |(∑ k ∈ Finset.range (P.natDegree + 1), P.coeff k * (Λ.thetaSeries ((k : ℝ) + 1) - 1)) -
      (∑' n : Fin d → ℤ, if n = 0 then (0 : ℝ) else f ‖Λ.point n‖)| ≤ η * (Λ.thetaSeries 1 - 1) := by
    rw [← hP_eval_L]
    have hP_summ : Summable (fun n : Fin d → ℤ =>
        if n = 0 then (0 : ℝ)
        else Real.exp (-Real.pi * ‖Λ.point n‖ ^ 2) * P.eval (Real.exp (-Real.pi * ‖Λ.point n‖ ^ 2))) := by
      refine Summable.of_norm_bounded (g := fun n =>
          (η + Cf) * Real.exp (-Real.pi * 1 * ‖Λ.point n‖ ^ 2))
        ((unitLattice_theta_summable Λ zero_lt_one).mul_left _) fun n => ?_
      by_cases hn : n = 0
      · simp only [hn, ↓reduceIte, norm_zero]; positivity
      · simp only [hn, ↓reduceIte, Real.norm_eq_abs, mul_one]
        have h1 := hP_rad ‖Λ.point n‖ (norm_nonneg _)
        have h2 := hCf_le ‖Λ.point n‖ (norm_nonneg _)
        have htri : |Real.exp (-Real.pi * ‖Λ.point n‖ ^ 2) * P.eval (Real.exp (-Real.pi * ‖Λ.point n‖ ^ 2))| ≤
            |Real.exp (-Real.pi * ‖Λ.point n‖ ^ 2) * P.eval (Real.exp (-Real.pi * ‖Λ.point n‖ ^ 2)) - f ‖Λ.point n‖| +
            |f ‖Λ.point n‖| := by
          have := abs_add_le
            (Real.exp (-Real.pi * ‖Λ.point n‖ ^ 2) * P.eval (Real.exp (-Real.pi * ‖Λ.point n‖ ^ 2)) - f ‖Λ.point n‖)
            (f ‖Λ.point n‖)
          simpa using this
        linarith
    rw [← hP_summ.tsum_sub hf_lat_summ]
    have hdiff_summ : Summable (fun n : Fin d → ℤ =>
        (if n = 0 then (0 : ℝ)
          else Real.exp (-Real.pi * ‖Λ.point n‖ ^ 2) * P.eval (Real.exp (-Real.pi * ‖Λ.point n‖ ^ 2))) -
        (if n = 0 then (0 : ℝ) else f ‖Λ.point n‖)) := hP_summ.sub hf_lat_summ
    have hnorm_summ : Summable (fun n : Fin d → ℤ =>
        ‖(if n = 0 then (0 : ℝ)
          else Real.exp (-Real.pi * ‖Λ.point n‖ ^ 2) * P.eval (Real.exp (-Real.pi * ‖Λ.point n‖ ^ 2))) -
         (if n = 0 then (0 : ℝ) else f ‖Λ.point n‖)‖) := by
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
        ((unitLattice_theta_summable Λ zero_lt_one).mul_left η)
      by_cases hn : n = 0
      · simp only [hn, ↓reduceIte, sub_self, norm_zero]; positivity
      · simp only [hn, ↓reduceIte, Real.norm_eq_abs, mul_one]
        exact hP_rad ‖Λ.point n‖ (norm_nonneg _)
    have hs_off1 : Summable (fun n : Fin d → ℤ =>
        η * (if n = 0 then (0 : ℝ) else Real.exp (-Real.pi * 1 * ‖Λ.point n‖ ^ 2))) :=
      (Summable.of_nonneg_of_le (fun n => by split_ifs <;> [exact le_rfl; exact Real.exp_nonneg _])
        (fun n => by split_ifs <;> [exact Real.exp_nonneg _; exact le_rfl])
        (unitLattice_theta_summable Λ zero_lt_one)).mul_left η
    calc |∑' n : Fin d → ℤ,
            ((if n = 0 then (0 : ℝ)
              else Real.exp (-Real.pi * ‖Λ.point n‖ ^ 2) * P.eval (Real.exp (-Real.pi * ‖Λ.point n‖ ^ 2))) -
             (if n = 0 then (0 : ℝ) else f ‖Λ.point n‖))|
        ≤ ∑' n : Fin d → ℤ,
            ‖(if n = 0 then (0 : ℝ)
              else Real.exp (-Real.pi * ‖Λ.point n‖ ^ 2) * P.eval (Real.exp (-Real.pi * ‖Λ.point n‖ ^ 2))) -
             (if n = 0 then (0 : ℝ) else f ‖Λ.point n‖)‖ :=
          norm_tsum_le_tsum_norm hnorm_summ
      _ ≤ ∑' n : Fin d → ℤ, η * (if n = 0 then (0 : ℝ) else Real.exp (-Real.pi * 1 * ‖Λ.point n‖ ^ 2)) := by
          refine hnorm_summ.tsum_le_tsum (fun n => ?_) hs_off1
          by_cases hn : n = 0
          · simp [hn]
          · simp only [hn, ↓reduceIte, Real.norm_eq_abs, mul_one]
            exact hP_rad ‖Λ.point n‖ (norm_nonneg _)
      _ = η * (Λ.thetaSeries 1 - 1) := by
          rw [tsum_mul_left, ← unitLattice_theta_sub_one_eq Λ zero_lt_one]
  refine ⟨max (max N1 N2) 2, fun N hN => ?_⟩
  have hN2_ge : 2 ≤ N := le_trans (le_max_right _ _) hN
  have hN_pos : 0 < N := by omega
  -- Bound the approximation error on X N
  have hN_err : |(1 / (N : ℝ)) * (∑ i : Fin N, ∑ j : Fin N,
        if i = j then (0 : ℝ) else f (microScale M.vol d N * ‖(X N).1 i - (X N).1 j‖)) -
      (∑ k ∈ Finset.range (P.natDegree + 1), P.coeff k * (gaussH M.vol d (X N).1 ((k : ℝ) + 1) - 1))| ≤
      η * (gaussH M.vol d (X N).1 1 - 1) := by
    rw [← hP_eval_N N hN2_ge, ← mul_sub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (N : ℝ)),
      gaussH_sub_one M.vol d (X N).1 1 hN_pos, ← mul_assoc, mul_comm η, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    calc |∑ i : Fin N, ((∑ j : Fin N, if i = j then (0 : ℝ) else f (microScale M.vol d N * ‖(X N).1 i - (X N).1 j‖)) -
            (∑ j : Fin N, if i = j then (0 : ℝ)
              else Real.exp (-Real.pi * (microScale M.vol d N * ‖(X N).1 i - (X N).1 j‖) ^ 2) *
                P.eval (Real.exp (-Real.pi * (microScale M.vol d N * ‖(X N).1 i - (X N).1 j‖) ^ 2))))|
        ≤ ∑ i : Fin N, |(∑ j : Fin N, if i = j then (0 : ℝ) else f (microScale M.vol d N * ‖(X N).1 i - (X N).1 j‖)) -
            (∑ j : Fin N, if i = j then (0 : ℝ)
              else Real.exp (-Real.pi * (microScale M.vol d N * ‖(X N).1 i - (X N).1 j‖) ^ 2) *
                P.eval (Real.exp (-Real.pi * (microScale M.vol d N * ‖(X N).1 i - (X N).1 j‖) ^ 2)))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin N, η * ∑ j : Fin N, if i = j then (0 : ℝ)
            else Real.exp (-Real.pi * 1 * (microScale M.vol d N * ‖(X N).1 i - (X N).1 j‖) ^ 2) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [← Finset.sum_sub_distrib, Finset.mul_sum]
          calc |∑ j : Fin N, ((if i = j then (0 : ℝ) else f (microScale M.vol d N * ‖(X N).1 i - (X N).1 j‖)) -
                  (if i = j then (0 : ℝ)
                    else Real.exp (-Real.pi * (microScale M.vol d N * ‖(X N).1 i - (X N).1 j‖) ^ 2) *
                      P.eval (Real.exp (-Real.pi * (microScale M.vol d N * ‖(X N).1 i - (X N).1 j‖) ^ 2))))|
              ≤ ∑ j : Fin N, |(if i = j then (0 : ℝ) else f (microScale M.vol d N * ‖(X N).1 i - (X N).1 j‖)) -
                  (if i = j then (0 : ℝ)
                    else Real.exp (-Real.pi * (microScale M.vol d N * ‖(X N).1 i - (X N).1 j‖) ^ 2) *
                      P.eval (Real.exp (-Real.pi * (microScale M.vol d N * ‖(X N).1 i - (X N).1 j‖) ^ 2)))| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ j : Fin N, η * (if i = j then (0 : ℝ)
                  else Real.exp (-Real.pi * 1 * (microScale M.vol d N * ‖(X N).1 i - (X N).1 j‖) ^ 2)) := by
                refine Finset.sum_le_sum fun j _ => ?_
                by_cases hij : i = j
                · simp [hij]
                · simp only [hij, ↓reduceIte, mul_one]
                  rw [abs_sub_comm]
                  exact hP_rad _ (mul_nonneg (microScale_pos M.vol_pos hN_pos).le (norm_nonneg _))
  have hmid : |(∑ k ∈ Finset.range (P.natDegree + 1), P.coeff k * (gaussH M.vol d (X N).1 ((k : ℝ) + 1) - 1)) -
      (∑ k ∈ Finset.range (P.natDegree + 1), P.coeff k * (Λ.thetaSeries ((k : ℝ) + 1) - 1))| < ε / 4 := by
    simpa [Metric.mem_ball, Real.dist_eq] using hN1 N (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN)
  have hH1_lt : gaussH M.vol d (X N).1 1 < M_th :=
    hN2 N (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN)
  have hη_bound1 : η * (gaussH M.vol d (X N).1 1 - 1) ≤ ε / 4 := by
    have h1 : gaussH M.vol d (X N).1 1 - 1 ≤ M_th := by linarith
    calc η * (gaussH M.vol d (X N).1 1 - 1) ≤ η * M_th := mul_le_mul_of_nonneg_left h1 hη_pos.le
      _ = ε / 4 := by dsimp only [η]; field_simp [hM_th_pos.ne']
  have hη_bound2 : η * (Λ.thetaSeries 1 - 1) ≤ ε / 4 := by
    have h1 : Λ.thetaSeries 1 - 1 ≤ M_th := by dsimp only [M_th]; linarith
    calc η * (Λ.thetaSeries 1 - 1) ≤ η * M_th := mul_le_mul_of_nonneg_left h1 hη_pos.le
      _ = ε / 4 := by dsimp only [η]; field_simp [hM_th_pos.ne']
  rw [Real.dist_eq]
  have htri := abs_sub_le
    ((1 / (N : ℝ)) * ∑ i : Fin N, ∑ j : Fin N,
      if i = j then (0 : ℝ) else f (microScale M.vol d N * ‖(X N).1 i - (X N).1 j‖))
    (∑ k ∈ Finset.range (P.natDegree + 1), P.coeff k * (gaussH M.vol d (X N).1 ((k : ℝ) + 1) - 1))
    (∑' n : Fin d → ℤ, if n = 0 then (0 : ℝ) else f ‖Λ.point n‖)
  have htri2 := abs_sub_le
    (∑ k ∈ Finset.range (P.natDegree + 1), P.coeff k * (gaussH M.vol d (X N).1 ((k : ℝ) + 1) - 1))
    (∑ k ∈ Finset.range (P.natDegree + 1), P.coeff k * (Λ.thetaSeries ((k : ℝ) + 1) - 1))
    (∑' n : Fin d → ℤ, if n = 0 then (0 : ℝ) else f ‖Λ.point n‖)
  linarith

/-! ### Part 3: Target 03 Main Theorem (All Five Energy Regimes + Shell Saturation) -/

/-- Helper: pointwise `liminf` of `gaussD - 1` (and `gaussD`) from `gaussH_universal_liminf_ge`
and `t01` convergence `B_N(t) → t^(-d/2)`. -/
lemma gaussB_tendsto_pointwise {d m : ℕ} (M : HomogeneousManifold d m) (hd : 2 ≤ d)
    {t : ℝ} (ht : 0 < t) :
    Tendsto (fun N : ℕ => gaussB M.volMeasure M.basePoint M.vol d N t) atTop
      (nhds (t ^ (-(d : ℝ) / 2))) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := (t01_charts_row_integral_and_bochner.2.2.1 d m M hd).2.2.2 t t ht le_rfl (ε / 2) (half_pos hε)
  refine ⟨N₀, fun N hN => ?_⟩
  rw [Real.dist_eq]
  exact lt_of_le_of_lt (hN₀ N hN t ⟨le_rfl, le_rfl⟩) (half_lt_self hε)

/-- Helper: integrability of the five Mellin integrands on `Set.Ioi 0` for any `N ≥ 2` and `X`. -/
lemma mellin_integrands_integrableOn {d m N : ℕ} (M : HomogeneousManifold d m)
    (X : Config M.carrier N) (hd : 2 ≤ d) (hN : 2 ≤ N) :
    (∀ s : ℝ, 0 < s → s < (d : ℝ) →
      IntegrableOn (fun t : ℝ => t ^ (s / 2 - 1) * (gaussD M.volMeasure M.basePoint M.vol d X.1 t - 1))
        (Set.Ioi 0) volume) ∧
    (∀ s : ℝ, -2 < s → s < 0 →
      IntegrableOn (fun t : ℝ => t ^ (s / 2 - 1) * gaussD M.volMeasure M.basePoint M.vol d X.1 t)
        (Set.Ioi 0) volume) ∧
    IntegrableOn (fun t : ℝ =>
      (gaussD M.volMeasure M.basePoint M.vol d X.1 t - 1 + Real.exp (-Real.pi * t)) / t)
      (Set.Ioi 0) volume ∧
    IntegrableOn (fun t : ℝ =>
      if t ≤ 1 then t ^ ((d : ℝ) / 2 - 1) * (gaussD M.volMeasure M.basePoint M.vol d X.1 t - 1)
      else t ^ ((d : ℝ) / 2 - 1) * (gaussH M.vol d X.1 t - 1))
      (Set.Ioi 0) volume := by
  have hd_pos : 0 < d := by omega
  have hN_pos : 0 < N := by omega
  have hR_pos : 0 < microScale M.vol d N := microScale_pos M.vol_pos hN_pos
  let R : ℝ := microScale M.vol d N
  obtain ⟨C₀, hC₀, _, hB_le⟩ := (t01_charts_row_integral_and_bochner.2.2.1 d m M hd).2.1
  have hB_cont : ContinuousOn (gaussB M.volMeasure M.basePoint M.vol d N) (Set.Ioi (0 : ℝ)) := by
    unfold gaussB
    exact continuousOn_const.mul ((rowIntegral_continuousOn M).comp
      (continuousOn_const.mul continuousOn_id) fun t ht => mul_pos (sq_pos_of_pos hR_pos) ht)
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- 0 < s < d: subtract H - 1 and B
    intro s hs0 hsd
    have hH := (rieszEnergy_mellin_pos M X hN hs0).1
    have hB_int : IntegrableOn (fun t : ℝ => t ^ (s / 2 - 1) * gaussB M.volMeasure M.basePoint M.vol d N t)
        (Set.Ioi 0) volume := by
      have h01 : IntegrableOn (fun t : ℝ => t ^ (s / 2 - 1) * gaussB M.volMeasure M.basePoint M.vol d N t)
          (Set.Ioc 0 1) volume := by
        refine Integrable.mono' ((integral_Ioc_zero_one_rpow (by linarith : -1 < s / 2 - 1)).1.const_mul (C₀ * (N : ℝ)))
          (((continuousOn_id.rpow_const fun t ht => Or.inl ht.1.ne').mul
            (hB_cont.mono Set.Ioc_subset_Ioi_self)).aestronglyMeasurable measurableSet_Ioc) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        have hB_nn : 0 ≤ gaussB M.volMeasure M.basePoint M.vol d N t :=
          mul_nonneg (div_nonneg (Nat.cast_nonneg N) M.vol_pos.le) (integral_nonneg fun _ => Real.exp_nonneg _)
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg ht.1.le _) hB_nn), mul_comm (C₀ * (N : ℝ))]
        exact mul_le_mul_of_nonneg_left
          (le_trans (hB_le N hN t ht.1) (mul_le_mul_of_nonneg_left (min_le_left _ _) hC₀.le))
          (Real.rpow_nonneg ht.1.le _)
      have h1i : IntegrableOn (fun t : ℝ => t ^ (s / 2 - 1) * gaussB M.volMeasure M.basePoint M.vol d N t)
          (Set.Ioi 1) volume := by
        refine Integrable.mono' ((integral_Ioi_one_rpow (by linarith : s / 2 - (d : ℝ) / 2 - 1 < -1)).1.const_mul C₀)
          (((continuousOn_id.rpow_const fun t ht => Or.inl (lt_trans zero_lt_one ht).ne').mul
            (hB_cont.mono (Set.Ioi_subset_Ioi zero_le_one))).aestronglyMeasurable measurableSet_Ioi) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have ht0 : 0 < t := lt_trans zero_lt_one ht
        have hB_nn : 0 ≤ gaussB M.volMeasure M.basePoint M.vol d N t :=
          mul_nonneg (div_nonneg (Nat.cast_nonneg N) M.vol_pos.le) (integral_nonneg fun _ => Real.exp_nonneg _)
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg ht0.le _) hB_nn)]
        have hle := le_trans (hB_le N hN t ht0) (mul_le_mul_of_nonneg_left (min_le_right _ _) hC₀.le)
        calc t ^ (s / 2 - 1) * gaussB M.volMeasure M.basePoint M.vol d N t
            ≤ t ^ (s / 2 - 1) * (C₀ * t ^ (-(d : ℝ) / 2)) := mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg ht0.le _)
          _ = C₀ * (t ^ (s / 2 - 1) * t ^ (-(d : ℝ) / 2)) := by ring
          _ = C₀ * t ^ (s / 2 - (d : ℝ) / 2 - 1) := by congr 1; rw [← Real.rpow_add ht0]; congr 1; ring
      rw [← Set.Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1)]
      exact h01.union h1i
    exact (hH.sub hB_int).congr_fun (fun t _ => by dsimp only [Pi.sub_apply]; unfold gaussD; ring) measurableSet_Ioi
  · -- -2 < s < 0: subtract (N - B) and (N - H)
    intro s hs0 hs1
    have hq0 : -1 < s / 2 := by linarith
    have hq1 : s / 2 < 0 := by linarith
    have hH_int0 : IntegrableOn (fun t : ℝ => (1 / (N : ℝ)) * ∑ i : Fin N, ∑ j : Fin N,
        t ^ (s / 2 - 1) * (1 - Real.exp (-Real.pi * t * (R * ‖X.1 i - X.1 j‖) ^ 2)))
        (Set.Ioi 0) volume :=
      (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
        (mellin_rpow_neg hq0 hq1 (mul_nonneg hR_pos.le (norm_nonneg _))).1).const_mul _
    have hH_int : IntegrableOn (fun t : ℝ => t ^ (s / 2 - 1) * ((N : ℝ) - gaussH M.vol d X.1 t))
        (Set.Ioi 0) volume := by
      refine hH_int0.congr_fun (fun t _ => ?_) measurableSet_Ioi
      show (1 / (N : ℝ)) * ∑ i : Fin N, ∑ j : Fin N,
          t ^ (s / 2 - 1) * (1 - Real.exp (-Real.pi * t * (R * ‖X.1 i - X.1 j‖) ^ 2)) =
        t ^ (s / 2 - 1) * ((N : ℝ) - gaussH M.vol d X.1 t)
      rw [sub_gaussH M.vol d X.1 t hN_pos, ← mul_assoc, mul_comm (t ^ (s / 2 - 1)), mul_assoc]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [R]
      rw [Finset.mul_sum]
    have hC := contRieszEnergy_mellin_neg M hs0 hs1
    have hchg := integrableOn_Ioi_comp_mul_left (sq_pos_of_pos hR_pos) hC.1
    have hB_int0 : IntegrableOn
        (fun t : ℝ => (N : ℝ) / M.vol * (R ^ 2) ^ (-(s / 2 - 1)) *
          ((R ^ 2 * t) ^ (s / 2 - 1) * (M.vol - rowIntegral M.volMeasure M.basePoint (R ^ 2 * t))))
        (Set.Ioi 0) volume := hchg.1.const_mul _
    have hB_int : IntegrableOn (fun t : ℝ => t ^ (s / 2 - 1) * ((N : ℝ) - gaussB M.volMeasure M.basePoint M.vol d N t))
        (Set.Ioi 0) volume := by
      refine hB_int0.congr_fun (fun t ht => ?_) measurableSet_Ioi
      dsimp only
      unfold gaussB
      dsimp only [R]
      rw [Real.mul_rpow (sq_nonneg (microScale M.vol d N)) ht.le]
      have hcanc : (microScale M.vol d N ^ 2) ^ (-(s / 2 - 1)) * (microScale M.vol d N ^ 2) ^ (s / 2 - 1) = 1 := by
        rw [← Real.rpow_add (sq_pos_of_pos hR_pos), neg_add_cancel, Real.rpow_zero]
      have hfac : (N : ℝ) - (N : ℝ) / M.vol * rowIntegral M.volMeasure M.basePoint (microScale M.vol d N ^ 2 * t) =
          (N : ℝ) / M.vol * (M.vol - rowIntegral M.volMeasure M.basePoint (microScale M.vol d N ^ 2 * t)) := by
        field_simp [M.vol_pos.ne']
      rw [hfac]
      calc (N : ℝ) / M.vol * (microScale M.vol d N ^ 2) ^ (-(s / 2 - 1)) *
              ((microScale M.vol d N ^ 2) ^ (s / 2 - 1) * t ^ (s / 2 - 1) *
                (M.vol - rowIntegral M.volMeasure M.basePoint (microScale M.vol d N ^ 2 * t)))
          = (N : ℝ) / M.vol * ((microScale M.vol d N ^ 2) ^ (-(s / 2 - 1)) * (microScale M.vol d N ^ 2) ^ (s / 2 - 1)) *
              (t ^ (s / 2 - 1) * (M.vol - rowIntegral M.volMeasure M.basePoint (microScale M.vol d N ^ 2 * t))) := by ring
        _ = t ^ (s / 2 - 1) * ((N : ℝ) / M.vol *
              (M.vol - rowIntegral M.volMeasure M.basePoint (microScale M.vol d N ^ 2 * t))) := by
            rw [hcanc]; ring
    exact (hB_int.sub hH_int).congr_fun (fun t _ => by dsimp only [Pi.sub_apply]; unfold gaussD; ring) measurableSet_Ioi
  · -- log: integrable on Ioc 0 1 (bounded) and on Ioi 1 (H - 1 + exp(-π t) + B)
    have hcont : ContinuousOn
        (fun t : ℝ => (gaussD M.volMeasure M.basePoint M.vol d X.1 t - 1 + Real.exp (-Real.pi * t)) / t)
        (Set.Ioi (0 : ℝ)) := by
      refine ContinuousOn.div ?_ continuousOn_id fun t ht => ht.ne'
      have hH_c : Continuous (gaussH M.vol d X.1) := by unfold gaussH; fun_prop
      exact ((hH_c.continuousOn.sub hB_cont).sub continuousOn_const).add (by fun_prop)
    have h01 : IntegrableOn
        (fun t : ℝ => (gaussD M.volMeasure M.basePoint M.vol d X.1 t - 1 + Real.exp (-Real.pi * t)) / t)
        (Set.Ioc 0 1) volume := by
      -- Express as (H - 1 - (N - 1) exp(-π t))/t - (B - N exp(-π t))/t
      -- Even simpler: |D(t) - 1 + exp(-π t)| / t ≤ (|N - H(t)| + |N - B(t)| + (1 - exp(-π t))) / t ≤ const on (0, 1]!
      obtain ⟨D, hD_pos, hD⟩ := manifold_diameter M
      have : IsFiniteMeasure M.volMeasure := M.isFiniteMeasure
      refine Integrable.mono' (integrableOn_const (C := 2 * (N : ℝ) * Real.pi * R ^ 2 * D ^ 2 + Real.pi)
        (hs := measure_Ioc_lt_top.ne))
        ((hcont.mono Set.Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rw [Real.norm_eq_abs, abs_div, abs_of_pos ht.1, div_le_iff₀ ht.1]
      have hH_diff : |(N : ℝ) - gaussH M.vol d X.1 t| ≤ (N : ℝ) * Real.pi * R ^ 2 * D ^ 2 * t := by
        rw [sub_gaussH M.vol d X.1 t hN_pos, abs_of_nonneg (mul_nonneg (by positivity)
          (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
            sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by
              have hnn : 0 ≤ Real.pi * t * (microScale M.vol d N * ‖X.1 i - X.1 j‖) ^ 2 :=
                mul_nonneg (mul_nonneg Real.pi_pos.le ht.1.le) (sq_nonneg _)
              linarith))))]
        calc (1 / (N : ℝ)) * ∑ i : Fin N, ∑ j : Fin N,
              (1 - Real.exp (-Real.pi * t * (R * ‖X.1 i - X.1 j‖) ^ 2))
            ≤ (1 / (N : ℝ)) * ∑ _i : Fin N, ∑ _j : Fin N, Real.pi * R ^ 2 * D ^ 2 * t := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_) (by positivity)
              have h1 := Real.add_one_le_exp (-Real.pi * t * (R * ‖X.1 i - X.1 j‖) ^ 2)
              have hsq : ‖X.1 i - X.1 j‖ ^ 2 ≤ D ^ 2 :=
                pow_le_pow_left₀ (norm_nonneg _) (hD _ (X.2.1 i) _ (X.2.1 j)) 2
              have hmul : (R * ‖X.1 i - X.1 j‖) ^ 2 ≤ R ^ 2 * D ^ 2 := by rw [mul_pow]; gcongr
              have h3 : Real.pi * t * (R * ‖X.1 i - X.1 j‖) ^ 2 ≤ Real.pi * t * (R ^ 2 * D ^ 2) :=
                mul_le_mul_of_nonneg_left hmul (mul_nonneg Real.pi_pos.le ht.1.le)
              linarith
          _ = (N : ℝ) * Real.pi * R ^ 2 * D ^ 2 * t := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              field_simp [Nat.cast_ne_zero.mpr hN_pos.ne']
      have hB_diff : |(N : ℝ) - gaussB M.volMeasure M.basePoint M.vol d N t| ≤
          (N : ℝ) * Real.pi * R ^ 2 * D ^ 2 * t := by
        have hB_le_N : gaussB M.volMeasure M.basePoint M.vol d N t ≤ (N : ℝ) := by
          unfold gaussB
          have hb := rowIntegral_le_vol M M.basePoint (mul_pos (sq_pos_of_pos hR_pos) ht.1)
          calc (N : ℝ) / M.vol * rowIntegral M.volMeasure M.basePoint (R ^ 2 * t)
              ≤ (N : ℝ) / M.vol * M.vol := mul_le_mul_of_nonneg_left hb (div_nonneg (Nat.cast_nonneg N) M.vol_pos.le)
            _ = (N : ℝ) := div_mul_cancel₀ _ M.vol_pos.ne'
        rw [abs_of_nonneg (by linarith)]
        unfold gaussB
        have hfac : (N : ℝ) - (N : ℝ) / M.vol * rowIntegral M.volMeasure M.basePoint (R ^ 2 * t) =
            (N : ℝ) / M.vol * (M.vol - rowIntegral M.volMeasure M.basePoint (R ^ 2 * t)) := by
          field_simp [M.vol_pos.ne']
        rw [hfac]
        have hmem : ∀ᵐ y ∂M.volMeasure, y ∈ M.carrier := by rw [ae_iff]; exact M.vol_compl_zero
        have hdiff_vol : M.vol - rowIntegral M.volMeasure M.basePoint (R ^ 2 * t) =
            ∫ y, (1 - Real.exp (-Real.pi * (R ^ 2 * t) * ‖M.basePoint - y‖ ^ 2)) ∂M.volMeasure := by
          rw [integral_sub (integrable_const (1 : ℝ))
            (integrable_exp_volMeasure M M.basePoint (mul_nonneg (sq_nonneg R) ht.1.le)),
            integral_const_volMeasure M 1, mul_one]; rfl
        rw [hdiff_vol]
        have hle_int : (∫ y, (1 - Real.exp (-Real.pi * (R ^ 2 * t) * ‖M.basePoint - y‖ ^ 2)) ∂M.volMeasure) ≤
            M.vol * (Real.pi * R ^ 2 * D ^ 2 * t) := by
          calc (∫ y, (1 - Real.exp (-Real.pi * (R ^ 2 * t) * ‖M.basePoint - y‖ ^ 2)) ∂M.volMeasure)
              ≤ ∫ _ : Euc m, Real.pi * R ^ 2 * D ^ 2 * t ∂M.volMeasure := by
                refine integral_mono_ae ((integrable_const (1 : ℝ)).sub
                  (integrable_exp_volMeasure M M.basePoint (mul_nonneg (sq_nonneg R) ht.1.le)))
                  (integrable_const _) ?_
                filter_upwards [hmem] with y hy
                have h1 := Real.add_one_le_exp (-Real.pi * (R ^ 2 * t) * ‖M.basePoint - y‖ ^ 2)
                have hsq : ‖M.basePoint - y‖ ^ 2 ≤ D ^ 2 :=
                  pow_le_pow_left₀ (norm_nonneg _) (hD _ M.basePoint_mem _ hy) 2
                have h3 : Real.pi * (R ^ 2 * t) * ‖M.basePoint - y‖ ^ 2 ≤ Real.pi * (R ^ 2 * t) * D ^ 2 :=
                  mul_le_mul_of_nonneg_left hsq (mul_nonneg Real.pi_pos.le (mul_nonneg (sq_nonneg R) ht.1.le))
                linarith
            _ = M.vol * (Real.pi * R ^ 2 * D ^ 2 * t) := integral_const_volMeasure M _
        calc (N : ℝ) / M.vol * (∫ y, (1 - Real.exp (-Real.pi * (R ^ 2 * t) * ‖M.basePoint - y‖ ^ 2)) ∂M.volMeasure)
            ≤ (N : ℝ) / M.vol * (M.vol * (Real.pi * R ^ 2 * D ^ 2 * t)) :=
              mul_le_mul_of_nonneg_left hle_int (div_nonneg (Nat.cast_nonneg N) M.vol_pos.le)
          _ = (N : ℝ) * Real.pi * R ^ 2 * D ^ 2 * t := by field_simp [M.vol_pos.ne']
      have hexp_diff : |1 - Real.exp (-Real.pi * t)| ≤ Real.pi * t := by
        have h1 := Real.add_one_le_exp (-Real.pi * t)
        have h2 : Real.exp (-Real.pi * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos, ht.1])
        rw [abs_of_nonneg (by linarith)]; linarith
      have hdecomp : gaussD M.volMeasure M.basePoint M.vol d X.1 t - 1 + Real.exp (-Real.pi * t) =
          ((N : ℝ) - gaussB M.volMeasure M.basePoint M.vol d N t) - ((N : ℝ) - gaussH M.vol d X.1 t) -
          (1 - Real.exp (-Real.pi * t)) := by unfold gaussD; ring
      rw [hdecomp]
      have htri1 := abs_sub ((N : ℝ) - gaussB M.volMeasure M.basePoint M.vol d N t -
        ((N : ℝ) - gaussH M.vol d X.1 t)) (1 - Real.exp (-Real.pi * t))
      have htri2 := abs_sub ((N : ℝ) - gaussB M.volMeasure M.basePoint M.vol d N t)
        ((N : ℝ) - gaussH M.vol d X.1 t)
      linarith
    have h1i : IntegrableOn
        (fun t : ℝ => (gaussD M.volMeasure M.basePoint M.vol d X.1 t - 1 + Real.exp (-Real.pi * t)) / t)
        (Set.Ioi 1) volume := by
      have hH_pos := (rieszEnergy_mellin_pos M X hN zero_lt_two).1.mono_set (Set.Ioi_subset_Ioi zero_le_one)
      have hB_dom : IntegrableOn (fun t : ℝ => C₀ * t ^ (-(d : ℝ) / 2 - 1)) (Set.Ioi 1) volume :=
        (integral_Ioi_one_rpow (by
          have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
          linarith)).1.const_mul C₀
      have hexp_dom : IntegrableOn (fun t : ℝ => Real.exp (-Real.pi * t)) (Set.Ioi 1) volume :=
        integrableOn_exp_mul_Ioi (by linarith [Real.pi_pos] : -Real.pi < 0) 1
      refine Integrable.mono' ((hH_pos.add hB_dom).add hexp_dom)
        ((hcont.mono (Set.Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable measurableSet_Ioi) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : 0 < t := lt_trans zero_lt_one ht
      have ht1 : (1 : ℝ) ≤ t := le_of_lt ht
      have hH_ge1 : 1 ≤ gaussH M.vol d X.1 t := (t01_charts_row_integral_and_bochner.2.2.2 d m N M X t hd hN ht0).2
      have hB_nn : 0 ≤ gaussB M.volMeasure M.basePoint M.vol d N t :=
        mul_nonneg (div_nonneg (Nat.cast_nonneg N) M.vol_pos.le) (integral_nonneg fun _ => Real.exp_nonneg _)
      have hB_bd : gaussB M.volMeasure M.basePoint M.vol d N t ≤ C₀ * t ^ (-(d : ℝ) / 2) :=
        le_trans (hB_le N hN t ht0) (mul_le_mul_of_nonneg_left (min_le_right _ _) hC₀.le)
      rw [Real.norm_eq_abs, abs_div, abs_of_pos ht0]
      have habs : |gaussD M.volMeasure M.basePoint M.vol d X.1 t - 1 + Real.exp (-Real.pi * t)| ≤
          (gaussH M.vol d X.1 t - 1) + gaussB M.volMeasure M.basePoint M.vol d N t + Real.exp (-Real.pi * t) := by
        unfold gaussD
        rw [abs_le]; constructor <;> linarith [Real.exp_pos (-Real.pi * t)]
      calc |gaussD M.volMeasure M.basePoint M.vol d X.1 t - 1 + Real.exp (-Real.pi * t)| / t
          ≤ ((gaussH M.vol d X.1 t - 1) + gaussB M.volMeasure M.basePoint M.vol d N t + Real.exp (-Real.pi * t)) / t :=
            div_le_div_of_nonneg_right habs ht0.le
        _ = (gaussH M.vol d X.1 t - 1) / t + gaussB M.volMeasure M.basePoint M.vol d N t / t +
            Real.exp (-Real.pi * t) / t := by ring
        _ ≤ t ^ ((2 : ℝ) / 2 - 1) * (gaussH M.vol d X.1 t - 1) + C₀ * t ^ (-(d : ℝ) / 2 - 1) +
            Real.exp (-Real.pi * t) := by
            have h1 : (gaussH M.vol d X.1 t - 1) / t ≤ t ^ ((2 : ℝ) / 2 - 1) * (gaussH M.vol d X.1 t - 1) := by
              rw [show (2 : ℝ) / 2 - 1 = 0 by norm_num, Real.rpow_zero, one_mul]
              exact div_le_self (by linarith) ht1
            have h2 : gaussB M.volMeasure M.basePoint M.vol d N t / t ≤ C₀ * t ^ (-(d : ℝ) / 2 - 1) := by
              calc gaussB M.volMeasure M.basePoint M.vol d N t / t
                  ≤ (C₀ * t ^ (-(d : ℝ) / 2)) / t := div_le_div_of_nonneg_right hB_bd ht0.le
                _ = C₀ * (t ^ (-(d : ℝ) / 2) * t ^ (-1 : ℝ)) := by rw [Real.rpow_neg_one, div_eq_mul_inv]; ring
                _ = C₀ * t ^ (-(d : ℝ) / 2 - 1) := by congr 1; rw [← Real.rpow_add ht0]; rfl
            have h3 : Real.exp (-Real.pi * t) / t ≤ Real.exp (-Real.pi * t) :=
              div_le_self (Real.exp_nonneg _) ht1
            linarith
    rw [← Set.Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1)]
    exact h01.union h1i
  · -- s = d: piecewise on Ioc 0 1 and Ioi 1
    have hH := (rieszEnergy_mellin_pos M X hN (Nat.cast_pos.mpr hd_pos)).1
    have hB01 : IntegrableOn (fun t : ℝ => t ^ ((d : ℝ) / 2 - 1) * gaussB M.volMeasure M.basePoint M.vol d N t)
        (Set.Ioc 0 1) volume := by
      have hp_ge1 : (1 : ℝ) ≤ (d : ℝ) / 2 := by
        have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
        linarith
      refine Integrable.mono' (integrableOn_const (C := C₀ * (N : ℝ)) (hs := measure_Ioc_lt_top.ne))
        (((continuousOn_id.rpow_const fun t ht => Or.inl ht.1.ne').mul
          (hB_cont.mono Set.Ioc_subset_Ioi_self)).aestronglyMeasurable measurableSet_Ioc) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have hB_nn : 0 ≤ gaussB M.volMeasure M.basePoint M.vol d N t :=
        mul_nonneg (div_nonneg (Nat.cast_nonneg N) M.vol_pos.le) (integral_nonneg fun _ => Real.exp_nonneg _)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg ht.1.le _) hB_nn)]
      calc t ^ ((d : ℝ) / 2 - 1) * gaussB M.volMeasure M.basePoint M.vol d N t
          ≤ 1 * (C₀ * (N : ℝ)) := mul_le_mul (Real.rpow_le_one ht.1.le ht.2 (by linarith))
            (le_trans (hB_le N hN t ht.1) (mul_le_mul_of_nonneg_left (min_le_left _ _) hC₀.le)) hB_nn zero_le_one
        _ = C₀ * (N : ℝ) := one_mul _
    have h01 : IntegrableOn (fun t : ℝ =>
        if t ≤ 1 then t ^ ((d : ℝ) / 2 - 1) * (gaussD M.volMeasure M.basePoint M.vol d X.1 t - 1)
        else t ^ ((d : ℝ) / 2 - 1) * (gaussH M.vol d X.1 t - 1)) (Set.Ioc 0 1) volume :=
      ((hH.mono_set Set.Ioc_subset_Ioi_self).sub hB01).congr_fun
        (fun t ht => by dsimp only [Pi.sub_apply]; simp only [ht.2, ↓reduceIte]; unfold gaussD; ring)
        measurableSet_Ioc
    have h1i : IntegrableOn (fun t : ℝ =>
        if t ≤ 1 then t ^ ((d : ℝ) / 2 - 1) * (gaussD M.volMeasure M.basePoint M.vol d X.1 t - 1)
        else t ^ ((d : ℝ) / 2 - 1) * (gaussH M.vol d X.1 t - 1)) (Set.Ioi 1) volume :=
      (hH.mono_set (Set.Ioi_subset_Ioi zero_le_one)).congr_fun
        (fun t ht => by simp only [not_le.mpr ht, ↓reduceIte]) measurableSet_Ioi
    rw [← Set.Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1)]
    exact h01.union h1i

/-- Integrability of the five lattice Mellin integrands on `Set.Ioi 0`. -/
lemma lattice_mellin_integrands_integrableOn {d : ℕ} (Λ : UnitLattice d) (hd : 2 ≤ d) :
    (∀ s : ℝ, (d : ℝ) < s →
      IntegrableOn (fun t : ℝ => t ^ (s / 2 - 1) * (Λ.thetaSeries t - 1)) (Set.Ioi 0) volume) ∧
    (∀ s : ℝ, 0 < s → s < (d : ℝ) →
      IntegrableOn (fun t : ℝ => t ^ (s / 2 - 1) * (Λ.thetaSeries t - 1 - t ^ (-(d : ℝ) / 2)))
        (Set.Ioi 0) volume) ∧
    (∀ s : ℝ, -2 < s → s < 0 →
      IntegrableOn (fun t : ℝ => t ^ (s / 2 - 1) * (Λ.thetaSeries t - t ^ (-(d : ℝ) / 2)))
        (Set.Ioi 0) volume) ∧
    IntegrableOn (fun t : ℝ => (Λ.thetaSeries t - 1 - t ^ (-(d : ℝ) / 2) + Real.exp (-Real.pi * t)) / t)
      (Set.Ioi 0) volume ∧
    IntegrableOn (fun t : ℝ =>
      if t ≤ 1 then t ^ ((d : ℝ) / 2 - 1) * (Λ.thetaSeries t - 1 - t ^ (-(d : ℝ) / 2))
      else t ^ ((d : ℝ) / 2 - 1) * (Λ.thetaSeries t - 1))
      (Set.Ioi 0) volume := by
  let p : ℝ := (d : ℝ) / 2
  have hp_pos : 0 < p := by
    dsimp only [p]
    have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro s hs
    have hinv := unitLattice_theta_inv_integral Λ (s / 2)
    have h01_p := (integral_Ioc_zero_one_rpow (by dsimp only [p]; linarith : -1 < s / 2 - p - 1)).1
    have h01_1 := (integral_Ioc_zero_one_rpow (by linarith : -1 < s / 2 - 1)).1
    have h01 : IntegrableOn (fun t : ℝ => t ^ (s / 2 - 1) * (Λ.thetaSeries t - 1)) (Set.Ioc 0 1) volume :=
      ((hinv.1.add h01_p).sub h01_1).congr_fun (fun t ht => by
        dsimp only [Pi.sub_apply, Pi.add_apply]
        rw [unitLattice_theta_poisson Λ ht.1]
        have hpow : t ^ (s / 2 - 1) * t ^ (-(d : ℝ) / 2) = t ^ (s / 2 - p - 1) := by
          rw [← Real.rpow_add ht.1]; congr 1; dsimp only [p]; ring
        linarith [hpow]) measurableSet_Ioc
    have h1i : IntegrableOn (fun t : ℝ => t ^ (s / 2 - 1) * (Λ.thetaSeries t - 1)) (Set.Ioi 1) volume :=
      (unitLattice_theta_rpow_integrableOn Λ (s / 2 - 1)).congr_fun (fun _ _ => mul_comm _ _) measurableSet_Ioi
    rw [← Set.Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1)]; exact h01.union h1i
  · intro s hs0 hsd
    have hinv := unitLattice_theta_inv_integral Λ (s / 2)
    have h01 : IntegrableOn (fun t : ℝ => t ^ (s / 2 - 1) * (Λ.thetaSeries t - 1 - t ^ (-(d : ℝ) / 2)))
        (Set.Ioc 0 1) volume :=
      (hinv.1.sub (integral_Ioc_zero_one_rpow (by linarith : -1 < s / 2 - 1)).1).congr_fun
        (fun t ht => by dsimp only [Pi.sub_apply]; rw [unitLattice_theta_poisson Λ ht.1]; ring) measurableSet_Ioc
    have h1i : IntegrableOn (fun t : ℝ => t ^ (s / 2 - 1) * (Λ.thetaSeries t - 1 - t ^ (-(d : ℝ) / 2)))
        (Set.Ioi 1) volume :=
      ((unitLattice_theta_rpow_integrableOn Λ (s / 2 - 1)).sub
        (integral_Ioi_one_rpow (by dsimp only [p]; linarith : s / 2 - p - 1 < -1)).1).congr_fun
        (fun t ht => by
          dsimp only [Pi.sub_apply]
          have ht0 : 0 < t := lt_trans zero_lt_one ht
          have hpow : t ^ (s / 2 - 1) * t ^ (-(d : ℝ) / 2) = t ^ (s / 2 - p - 1) := by
            rw [← Real.rpow_add ht0]; congr 1; dsimp only [p]; ring
          linarith [hpow]) measurableSet_Ioi
    rw [← Set.Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1)]; exact h01.union h1i
  · intro s _ hs1
    have hinv := unitLattice_theta_inv_integral Λ (s / 2)
    have h01 : IntegrableOn (fun t : ℝ => t ^ (s / 2 - 1) * (Λ.thetaSeries t - t ^ (-(d : ℝ) / 2)))
        (Set.Ioc 0 1) volume :=
      hinv.1.congr_fun (fun t ht => by rw [unitLattice_theta_poisson Λ ht.1]; ring) measurableSet_Ioc
    have h1i : IntegrableOn (fun t : ℝ => t ^ (s / 2 - 1) * (Λ.thetaSeries t - t ^ (-(d : ℝ) / 2)))
        (Set.Ioi 1) volume :=
      (((unitLattice_theta_rpow_integrableOn Λ (s / 2 - 1)).add
        (integral_Ioi_one_rpow (by linarith : s / 2 - 1 < -1)).1).sub
        (integral_Ioi_one_rpow (by linarith : s / 2 - p - 1 < -1)).1).congr_fun
        (fun t ht => by
          dsimp only [Pi.sub_apply, Pi.add_apply]
          have ht0 : 0 < t := lt_trans zero_lt_one ht
          have hpow : t ^ (s / 2 - 1) * t ^ (-(d : ℝ) / 2) = t ^ (s / 2 - p - 1) := by
            rw [← Real.rpow_add ht0]; congr 1; dsimp only [p]; ring
          linarith [hpow]) measurableSet_Ioi
    rw [← Set.Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1)]; exact h01.union h1i
  · have hh := hasDerivAt_pi_neg_rpow_mul_Gamma_add_one
    have hinv := unitLattice_theta_inv_integral Λ 0
    have h01 : IntegrableOn (fun t : ℝ => (Λ.thetaSeries t - 1 - t ^ (-(d : ℝ) / 2) + Real.exp (-Real.pi * t)) / t)
        (Set.Ioc 0 1) volume :=
      (hinv.1.add hh.1).congr_fun (fun t ht => by
        dsimp only [Pi.add_apply]
        rw [unitLattice_theta_poisson Λ ht.1, zero_sub, Real.rpow_neg_one]
        field_simp [ht.1.ne']; ring) measurableSet_Ioc
    have h1i : IntegrableOn (fun t : ℝ => (Λ.thetaSeries t - 1 - t ^ (-(d : ℝ) / 2) + Real.exp (-Real.pi * t)) / t)
        (Set.Ioi 1) volume :=
      (((unitLattice_theta_rpow_integrableOn Λ (-1 : ℝ)).sub
        (integral_Ioi_one_rpow (by linarith : -p - 1 < -1)).1).add hh.2.1).congr_fun
        (fun t ht => by
          dsimp only [Pi.add_apply, Pi.sub_apply]
          have ht0 : 0 < t := lt_trans zero_lt_one ht
          rw [Real.rpow_neg_one]
          have hpow : t ^ (-(d : ℝ) / 2) / t = t ^ (-p - 1) := by
            rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add ht0]; congr 1; dsimp only [p]; ring
          rw [← hpow]; field_simp [ht0.ne']) measurableSet_Ioi
    rw [← Set.Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1)]; exact h01.union h1i
  · have hinv := unitLattice_theta_inv_integral Λ p
    have h01 : IntegrableOn (fun t : ℝ =>
        if t ≤ 1 then t ^ ((d : ℝ) / 2 - 1) * (Λ.thetaSeries t - 1 - t ^ (-(d : ℝ) / 2))
        else t ^ ((d : ℝ) / 2 - 1) * (Λ.thetaSeries t - 1)) (Set.Ioc 0 1) volume :=
      (hinv.1.sub (integral_Ioc_zero_one_rpow (by linarith : -1 < p - 1)).1).congr_fun
        (fun t ht => by dsimp only [Pi.sub_apply, p]; simp only [ht.2, ↓reduceIte]; rw [unitLattice_theta_poisson Λ ht.1]; ring)
        measurableSet_Ioc
    have h1i : IntegrableOn (fun t : ℝ =>
        if t ≤ 1 then t ^ ((d : ℝ) / 2 - 1) * (Λ.thetaSeries t - 1 - t ^ (-(d : ℝ) / 2))
        else t ^ ((d : ℝ) / 2 - 1) * (Λ.thetaSeries t - 1)) (Set.Ioi 1) volume :=
      (unitLattice_theta_rpow_integrableOn Λ (p - 1)).congr_fun
        (fun t ht => by dsimp only [p]; simp only [not_le.mpr ht, ↓reduceIte]; ring) measurableSet_Ioi
    rw [← Set.Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1)]; exact h01.union h1i

/-- Target 03 (Propositions 3.1 and 3.3, eqs. (3.3), (3.31)--(3.40)):
Universal Gaussian periodization lower bound, universal energy bounds in all five regimes,
Gaussian saturation `H_N(t) → Θ_Λ(t)`, and vague radial shell convergence `ν_N → ν_Λ`. -/
theorem t03_universal_gaussian_lower_bound_and_shell_saturation
    (d m : ℕ) (Λ : UnitLattice d) (M : HomogeneousManifold d m)
    (hmag : IsMagicLattice d Λ) (huo : GaussianUniversalOptimality Λ) :
    (∀ (X : ∀ N : ℕ, Config M.carrier N) (t : ℝ), 0 < t →
      ∀ ε : ℝ, 0 < ε →
        ∀ᶠ N : ℕ in atTop, Λ.thetaSeries t - ε ≤ gaussH M.vol d (X N).1 t) ∧
    (∀ s : ℝ, 0 < s → s < (d : ℝ) → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ N : ℕ in atTop,
        Λ.epsteinZeta s - ε ≤
          (optRieszEnergy M.carrier s N - contRieszEnergy M.probMeasure s * (N : ℝ) ^ 2) /
            (M.vol ^ (-s / (d : ℝ)) * (N : ℝ) ^ (1 + s / (d : ℝ)))) ∧
    (∀ s : ℝ, -2 < s → s < 0 → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ N : ℕ in atTop,
        (optRieszEnergy M.carrier s N - contRieszEnergy M.probMeasure s * (N : ℝ) ^ 2) /
            (M.vol ^ (-s / (d : ℝ)) * (N : ℝ) ^ (1 + s / (d : ℝ))) ≤
          Λ.epsteinZeta s + ε) ∧
    (∀ ε : ℝ, 0 < ε →
      ∀ᶠ N : ℕ in atTop,
        Λ.epsteinZetaDerivZero - ε ≤
          (optLogEnergy M.carrier N - contLogEnergy M.probMeasure * (N : ℝ) ^ 2 +
            (1 / (d : ℝ)) * (N : ℝ) * Real.log (N : ℝ) -
            (Real.log M.vol / (d : ℝ)) * (N : ℝ)) / (N : ℝ)) ∧
    (∀ ε : ℝ, 0 < ε →
      ∀ᶠ N : ℕ in atTop,
        criticalEnergyConst M.volMeasure M.basePoint M.vol Λ - ε ≤
          (optRieszEnergy M.carrier (d : ℝ) N -
            (unitBallVol d / M.vol) * (N : ℝ) ^ 2 * Real.log (N : ℝ)) / (N : ℝ) ^ 2) ∧
    (∀ s : ℝ, (d : ℝ) < s → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ N : ℕ in atTop,
        Λ.epsteinZeta s - ε ≤
          optRieszEnergy M.carrier s N /
            (M.vol ^ (-s / (d : ℝ)) * (N : ℝ) ^ (1 + s / (d : ℝ)))) ∧
    (∀ (X : ∀ N : ℕ, Config M.carrier N),
      ((∃ s : ℝ, 0 < s ∧ s < (d : ℝ) ∧
          Tendsto (fun N : ℕ =>
            (rieszEnergy s (X N).1 - contRieszEnergy M.probMeasure s * (N : ℝ) ^ 2) /
              (M.vol ^ (-s / (d : ℝ)) * (N : ℝ) ^ (1 + s / (d : ℝ))))
            atTop (nhds (Λ.epsteinZeta s))) ∨
       (∃ s : ℝ, -2 < s ∧ s < 0 ∧
          Tendsto (fun N : ℕ =>
            (rieszEnergy s (X N).1 - contRieszEnergy M.probMeasure s * (N : ℝ) ^ 2) /
              (M.vol ^ (-s / (d : ℝ)) * (N : ℝ) ^ (1 + s / (d : ℝ))))
            atTop (nhds (Λ.epsteinZeta s))) ∨
       (Tendsto (fun N : ℕ =>
          (logEnergy (X N).1 - contLogEnergy M.probMeasure * (N : ℝ) ^ 2 +
            (1 / (d : ℝ)) * (N : ℝ) * Real.log (N : ℝ) -
            (Real.log M.vol / (d : ℝ)) * (N : ℝ)) / (N : ℝ))
          atTop (nhds Λ.epsteinZetaDerivZero)) ∨
       (Tendsto (fun N : ℕ =>
          (rieszEnergy (d : ℝ) (X N).1 -
            (unitBallVol d / M.vol) * (N : ℝ) ^ 2 * Real.log (N : ℝ)) / (N : ℝ) ^ 2)
          atTop (nhds (criticalEnergyConst M.volMeasure M.basePoint M.vol Λ))) ∨
       (∃ s : ℝ, (d : ℝ) < s ∧
          Tendsto (fun N : ℕ =>
            rieszEnergy s (X N).1 /
              (M.vol ^ (-s / (d : ℝ)) * (N : ℝ) ^ (1 + s / (d : ℝ))))
            atTop (nhds (Λ.epsteinZeta s)))) →
      (∀ t : ℝ, 0 < t →
        Tendsto (fun N : ℕ => gaussH M.vol d (X N).1 t) atTop (nhds (Λ.thetaSeries t))) ∧
      (∀ f : ℝ → ℝ, Continuous f → (∃ R₀ : ℝ, 0 < R₀ ∧ ∀ r : ℝ, R₀ ≤ r → f r = 0) →
        Tendsto
          (fun N : ℕ =>
            (1 / (N : ℝ)) * ∑ i : Fin N, ∑ j : Fin N,
              if i = j then (0 : ℝ) else f (microScale M.vol d N * ‖(X N).1 i - (X N).1 j‖))
          atTop
          (nhds (∑' n : Fin d → ℤ, if n = 0 then (0 : ℝ) else f ‖Λ.point n‖)))) := by
  have hd : 2 ≤ d := two_le_of_isMagicLattice hmag
  have hd_pos : 0 < d := by omega
  let p : ℝ := (d : ℝ) / 2
  have hp_pos : 0 < p := by
    dsimp only [p]
    have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  obtain ⟨C₀, hC₀, _, hB_le⟩ := (t01_charts_row_integral_and_bochner.2.2.1 d m M hd).2.1
  obtain ⟨D, hD_pos, hD⟩ := manifold_diameter M
  have hlat_int := lattice_mellin_integrands_integrableOn Λ hd
  have hcfg_ne : ∀ N : ℕ, Nonempty (Config M.carrier N) := fun N => config_nonempty M (by omega) N
  -- Helper: pointwise liminf of D_N(t) ≥ Θ_Λ(t) - t^(-p)
  have hD_liminf : ∀ (X : ∀ N, Config M.carrier N) (t : ℝ), 0 < t → ∀ ε > 0,
      ∀ᶠ N in atTop, (Λ.thetaSeries t - t ^ (-(d : ℝ) / 2)) - ε ≤
        gaussD M.volMeasure M.basePoint M.vol d (X N).1 t := by
    intro X t ht ε hε
    have hH := gaussH_universal_liminf_ge Λ M hmag huo X ht (ε / 2) (half_pos hε)
    have hB := (gaussB_tendsto_pointwise M hd ht).eventually
      (Iio_mem_nhds (by linarith : t ^ (-(d : ℝ) / 2) < t ^ (-(d : ℝ) / 2) + ε / 2))
    filter_upwards [hH, hB] with N hHN hBN
    unfold gaussD; linarith
  -- Helper: from ∫ |f_N - f_lim| → 0 with weight w and optional B_N shift, get L^1 on compact [a, b]
  have hl1_compact : ∀ (X : ∀ N, Config M.carrier N) (w : ℝ → ℝ)
      (f : ℕ → ℝ → ℝ) (f_lim : ℝ → ℝ),
      (∀ a b : ℝ, 0 < a → a < b → ∃ m_w : ℝ, 0 < m_w ∧ ∀ t ∈ Set.Ioc a b, m_w ≤ w t) →
      (∀ N : ℕ, 2 ≤ N → ∀ t ∈ Set.Ioi (0 : ℝ),
        w t * |gaussH M.vol d (X N).1 t - Λ.thetaSeries t| ≤
          |f N t - f_lim t| + w t * |gaussB M.volMeasure M.basePoint M.vol d N t - t ^ (-(d : ℝ) / 2)|) →
      (∀ N : ℕ, 2 ≤ N → IntegrableOn (f N) (Set.Ioi 0) volume) →
      IntegrableOn f_lim (Set.Ioi 0) volume →
      Tendsto (fun N : ℕ => ∫ t in Set.Ioi (0 : ℝ), |f N t - f_lim t|) atTop (nhds 0) →
      ∀ t : ℝ, 0 < t → Tendsto (fun N : ℕ => gaussH M.vol d (X N).1 t) atTop (nhds (Λ.thetaSeries t)) := by
    intro X w f f_lim hw_pos hpt_dom hf_int hflim_int hl1_all
    refine tendsto_gaussH_of_l1 Λ M X fun a b ha hab => ?_
    obtain ⟨m_w, hm_w, hmw_le⟩ := hw_pos a b ha hab
    have hB_unif := (t01_charts_row_integral_and_bochner.2.2.1 d m M hd).2.2.2 a b ha hab.le
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N1, hN1⟩ := eventually_atTop.mp (hl1_all.eventually
      (Iio_mem_nhds (by positivity : 0 < m_w * (ε / 2))))
    obtain ⟨N2, hN2⟩ := hB_unif (ε / (2 * (b - a))) (by positivity)
    refine ⟨max (max N1 N2) 2, fun N hN => ?_⟩
    have hN2_ge : 2 ≤ N := le_trans (le_max_right _ _) hN
    have hH_cont : Continuous (gaussH M.vol d (X N).1) := by unfold gaussH; fun_prop
    have hL_cont : ContinuousOn Λ.thetaSeries (Set.Icc a b) :=
      (unitLattice_theta_continuousOn Λ).mono fun t ht => lt_of_lt_of_le ha ht.1
    have hHL_int : IntegrableOn (fun t => |gaussH M.vol d (X N).1 t - Λ.thetaSeries t|) (Set.Ioc a b) volume :=
      ((hH_cont.continuousOn.sub hL_cont).abs).integrableOn_compact isCompact_Icc |>.mono_set Set.Ioc_subset_Icc_self
    have hfl_abs : IntegrableOn (fun t => |f N t - f_lim t|) (Set.Ioi 0) volume :=
      ((hf_int N hN2_ge).sub hflim_int).abs
    have hfl_int : IntegrableOn (fun t => m_w⁻¹ * |f N t - f_lim t|) (Set.Ioc a b) volume :=
      (hfl_abs.mono_set (fun t ht => lt_trans ha ht.1)).const_mul m_w⁻¹
    have hvol_ab : (volume (Set.Ioc a b)).toReal = b - a := by
      rw [Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith)]
    have hle_ab : (∫ t in Set.Ioc a b, |gaussH M.vol d (X N).1 t - Λ.thetaSeries t|) ≤
        m_w⁻¹ * (∫ t in Set.Ioi (0 : ℝ), |f N t - f_lim t|) + (b - a) * (ε / (2 * (b - a))) := by
      have h1 : (∫ t in Set.Ioc a b, |gaussH M.vol d (X N).1 t - Λ.thetaSeries t|) ≤
          ∫ t in Set.Ioc a b, (m_w⁻¹ * |f N t - f_lim t| + ε / (2 * (b - a))) := by
        refine setIntegral_mono_on hHL_int (hfl_int.add (integrableOn_const (hs := measure_Ioc_lt_top.ne)))
          measurableSet_Ioc fun t ht => ?_
        have ht0 : 0 < t := lt_trans ha ht.1
        have hw_t : m_w ≤ w t := hmw_le t ht
        have hw_pos_t : 0 < w t := lt_of_lt_of_le hm_w hw_t
        have hdom := hpt_dom N hN2_ge t ht0
        have hB_t := hN2 N (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN) t ⟨le_of_lt ht.1, ht.2⟩
        have hdiv : |gaussH M.vol d (X N).1 t - Λ.thetaSeries t| ≤
            (w t)⁻¹ * |f N t - f_lim t| + |gaussB M.volMeasure M.basePoint M.vol d N t - t ^ (-(d : ℝ) / 2)| := by
          have := mul_le_mul_of_nonneg_left hdom (inv_nonneg.mpr hw_pos_t.le)
          rw [inv_mul_cancel_left₀ hw_pos_t.ne', mul_add, inv_mul_cancel_left₀ hw_pos_t.ne'] at this
          exact this
        have hinv_le : (w t)⁻¹ ≤ m_w⁻¹ := (inv_le_inv₀ hw_pos_t hm_w).mpr hw_t
        have hmul := mul_le_mul_of_nonneg_right hinv_le (abs_nonneg (f N t - f_lim t))
        linarith
      have h2 : (∫ t in Set.Ioc a b, |f N t - f_lim t|) ≤ ∫ t in Set.Ioi (0 : ℝ), |f N t - f_lim t| :=
        setIntegral_mono_set (((hf_int N hN2_ge).sub hflim_int).abs)
          (Eventually.of_forall fun _ => abs_nonneg _)
          (Eventually.of_forall fun t ht => lt_trans ha ht.1)
      rw [integral_add hfl_int (integrableOn_const (hs := measure_Ioc_lt_top.ne)),
        integral_const_mul, setIntegral_const, smul_eq_mul, measureReal_def, hvol_ab] at h1
      have hm2 := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hm_w.le)
      linarith
    have hnn : 0 ≤ ∫ t in Set.Ioc a b, |gaussH M.vol d (X N).1 t - Λ.thetaSeries t| :=
      setIntegral_nonneg measurableSet_Ioc fun _ _ => abs_nonneg _
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
    have hN1_lt := hN1 N (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN)
    have hterm1 : m_w⁻¹ * (∫ t in Set.Ioi (0 : ℝ), |f N t - f_lim t|) < ε / 2 := by
      have := mul_lt_mul_of_pos_left hN1_lt (inv_pos.mpr hm_w)
      rwa [inv_mul_cancel_left₀ hm_w.ne'] at this
    have hterm2 : (b - a) * (ε / (2 * (b - a))) = ε / 2 := by
      have hba : b - a ≠ 0 := by linarith
      field_simp [hba]
    linarith
  -- Assemble all 7 conjuncts of Target 03!
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Proposition 3.1
    intro X t ht ε hε
    exact gaussH_universal_liminf_ge Λ M hmag huo X ht ε hε
  · -- (2) Universal lower bound: 0 < s < d
    intro s hs0 hsd
    have hK_pos : 0 < mellinK (s / 2) :=
      div_pos (Real.rpow_pos_of_pos Real.pi_pos _) (Real.Gamma_pos_of_pos (by linarith))
    let g : ℝ → ℝ := fun t => if t ≤ 1 then t ^ (s / 2 - 1) else C₀ * t ^ (s / 2 - (d : ℝ) / 2 - 1)
    have hg_int : IntegrableOn g (Set.Ioi 0) volume := by
      have hg01 : IntegrableOn (fun t : ℝ => t ^ (s / 2 - 1)) (Set.Ioc 0 1) volume :=
        (integral_Ioc_zero_one_rpow (by linarith : -1 < s / 2 - 1)).1
      have hg1i : IntegrableOn (fun t : ℝ => C₀ * t ^ (s / 2 - (d : ℝ) / 2 - 1)) (Set.Ioi 1) volume :=
        (integral_Ioi_one_rpow (by linarith : s / 2 - (d : ℝ) / 2 - 1 < -1)).1.const_mul C₀
      rw [← Set.Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1)]
      exact (hg01.congr_fun (fun t ht => by dsimp only [g]; simp only [ht.2, ↓reduceIte]) measurableSet_Ioc).union
        (hg1i.congr_fun (fun t ht => by dsimp only [g]; simp only [not_le.mpr ht, ↓reduceIte]) measurableSet_Ioi)
    simp only [optRieszEnergy, hs0, ↓reduceIte]
    refine eventually_le_sInf_of_forall_seq hcfg_ne (fun _ X => rieszEnergy s X.1)
      (fun N => contRieszEnergy M.probMeasure s * (N : ℝ) ^ 2)
      (fun N => M.vol ^ (-s / (d : ℝ)) * (N : ℝ) ^ (1 + s / (d : ℝ)))
      (fun N hN => mul_pos (Real.rpow_pos_of_pos M.vol_pos _) (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _))
      (fun N _ => ⟨0, by rintro _ ⟨X, rfl⟩; unfold rieszEnergy; exact Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => by split_ifs <;> [exact le_rfl; exact Real.rpow_nonneg (norm_nonneg _) _]⟩)
      (fun X ε hε => ?_)
    have hfat := liminf_integral_ge_of_lower_bound
      (f := fun N t => t ^ (s / 2 - 1) * (gaussD M.volMeasure M.basePoint M.vol d (X N).1 t - 1))
      (f_lim := fun t => t ^ (s / 2 - 1) * (Λ.thetaSeries t - 1 - t ^ (-(d : ℝ) / 2)))
      (g := g)
      (fun N hN => (mellin_integrands_integrableOn M (X N) hd hN).1 s hs0 hsd)
      (hlat_int.2.1 s hs0 hsd) hg_int
      (fun N hN t ht => by
        dsimp only [g]
        have hDB := t01_charts_row_integral_and_bochner.2.2.2 d m N M (X N) t hd hN ht
        by_cases ht1 : t ≤ 1
        · simp only [ht1, ↓reduceIte]
          have h1 : -1 ≤ gaussD M.volMeasure M.basePoint M.vol d (X N).1 t - 1 := by linarith [hDB.1]
          have := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg ht.le (s / 2 - 1)); linarith
        · simp only [ht1, ↓reduceIte]
          have hB_bd : gaussB M.volMeasure M.basePoint M.vol d N t ≤ C₀ * t ^ (-(d : ℝ) / 2) :=
            le_trans (hB_le N hN t ht) (mul_le_mul_of_nonneg_left (min_le_right _ _) hC₀.le)
          have h1 : -(C₀ * t ^ (-(d : ℝ) / 2)) ≤ gaussD M.volMeasure M.basePoint M.vol d (X N).1 t - 1 := by
            unfold gaussD; linarith [hDB.2]
          have h2 := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg ht.le (s / 2 - 1))
          have hpow : t ^ (s / 2 - 1) * (C₀ * t ^ (-(d : ℝ) / 2)) = C₀ * t ^ (s / 2 - (d : ℝ) / 2 - 1) := by
            rw [← mul_assoc, mul_comm (t ^ (s / 2 - 1)), mul_assoc, ← Real.rpow_add ht]; congr 2; ring
          linarith)
      (fun t ht δ hδ => by
        have ht_pos : 0 < t ^ (s / 2 - 1) := Real.rpow_pos_of_pos ht _
        filter_upwards [hD_liminf X t ht (δ / t ^ (s / 2 - 1)) (div_pos hδ ht_pos)] with N hN
        have hmul := mul_le_mul_of_nonneg_left hN ht_pos.le
        rw [mul_sub, mul_div_cancel₀ _ ht_pos.ne'] at hmul
        linarith)
      (ε / mellinK (s / 2)) (div_pos hε hK_pos)
    filter_upwards [eventually_ge_atTop 2, hfat] with N hN hF
    have hpre_pos : 0 < M.vol ^ (-s / (d : ℝ)) * (N : ℝ) ^ (1 + s / (d : ℝ)) :=
      mul_pos (Real.rpow_pos_of_pos M.vol_pos _) (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _)
    rw [rieszEnergy_mellin_subcrit M (X N) hd hN hs0 hsd,
      mul_assoc, mul_div_cancel_left₀ _ hpre_pos.ne', epsteinZeta_eq_subcrit Λ hs0 hsd]
    have hmul := mul_le_mul_of_nonneg_left hF hK_pos.le
    rw [mul_sub, mul_div_cancel₀ _ hK_pos.ne'] at hmul
    linarith
  · -- (3) Universal upper bound: -2 < s < 0
    intro s hs0 hs1
    have hK_neg : mellinK (s / 2) < 0 := by
      unfold mellinK
      have hG_neg : Real.Gamma (s / 2) < 0 := by
        have hrec := Real.Gamma_add_one (by linarith : s / 2 ≠ 0)
        have hpos : 0 < Real.Gamma (s / 2 + 1) := Real.Gamma_pos_of_pos (by linarith)
        nlinarith
      exact div_neg_of_pos_of_neg (Real.rpow_pos_of_pos Real.pi_pos _) hG_neg
    simp only [optRieszEnergy, not_lt.mpr hs1.le, ↓reduceIte]
    refine eventually_sSup_le_of_forall_seq hcfg_ne (fun _ X => rieszEnergy s X.1)
      (fun N => contRieszEnergy M.probMeasure s * (N : ℝ) ^ 2)
      (fun N => M.vol ^ (-s / (d : ℝ)) * (N : ℝ) ^ (1 + s / (d : ℝ)))
      (fun N hN => mul_pos (Real.rpow_pos_of_pos M.vol_pos _) (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _))
      (fun N _ => ⟨(N : ℝ) ^ 2 * D ^ (-s), by
        rintro _ ⟨X, rfl⟩; unfold rieszEnergy
        calc (∑ i : Fin N, ∑ j : Fin N, if i = j then (0 : ℝ) else ‖X.1 i - X.1 j‖ ^ (-s))
            ≤ ∑ _i : Fin N, ∑ _j : Fin N, D ^ (-s) :=
              Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
                split_ifs
                · exact Real.rpow_nonneg hD_pos.le _
                · exact Real.rpow_le_rpow (norm_nonneg _) (hD _ (X.2.1 i) _ (X.2.1 j)) (by linarith)
          _ = (N : ℝ) ^ 2 * D ^ (-s) := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring⟩)
      (fun X ε hε => ?_)
    have hfat := liminf_integral_ge_of_lower_bound
      (f := fun N t => t ^ (s / 2 - 1) * gaussD M.volMeasure M.basePoint M.vol d (X N).1 t)
      (f_lim := fun t => t ^ (s / 2 - 1) * (Λ.thetaSeries t - t ^ (-(d : ℝ) / 2)))
      (g := fun _ => (0 : ℝ))
      (fun N hN => (mellin_integrands_integrableOn M (X N) hd hN).2.1 s hs0 hs1)
      (hlat_int.2.2.1 s hs0 hs1) integrableOn_zero
      (fun N hN t ht => by
        rw [neg_zero]
        exact mul_nonneg (Real.rpow_nonneg ht.le _)
          (t01_charts_row_integral_and_bochner.2.2.2 d m N M (X N) t hd hN ht).1)
      (fun t ht δ hδ => by
        have ht_pos : 0 < t ^ (s / 2 - 1) := Real.rpow_pos_of_pos ht _
        filter_upwards [hD_liminf X t ht (δ / t ^ (s / 2 - 1)) (div_pos hδ ht_pos)] with N hN
        have hmul := mul_le_mul_of_nonneg_left hN ht_pos.le
        rw [mul_sub, mul_div_cancel₀ _ ht_pos.ne'] at hmul
        exact hmul)
      (ε / (-mellinK (s / 2))) (div_pos hε (neg_pos.mpr hK_neg))
    filter_upwards [eventually_ge_atTop 2, hfat] with N hN hF
    have hpre_pos : 0 < M.vol ^ (-s / (d : ℝ)) * (N : ℝ) ^ (1 + s / (d : ℝ)) :=
      mul_pos (Real.rpow_pos_of_pos M.vol_pos _) (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _)
    rw [rieszEnergy_mellin_neg M (X N) hN hs0 hs1,
      mul_assoc, mul_div_cancel_left₀ _ hpre_pos.ne', epsteinZeta_eq_neg Λ hs0 hs1]
    have hmul := mul_le_mul_of_nonneg_left hF (neg_pos.mpr hK_neg).le
    rw [mul_sub, mul_div_cancel₀ _ (neg_pos.mpr hK_neg).ne'] at hmul
    linarith
  · -- (4) Universal lower bound: logarithmic energy
    let g : ℝ → ℝ := fun t => if t ≤ 1 then (1 - Real.exp (-Real.pi * t)) / t else C₀ * t ^ (-(d : ℝ) / 2 - 1)
    have hg_int : IntegrableOn g (Set.Ioi 0) volume := by
      have hh := hasDerivAt_pi_neg_rpow_mul_Gamma_add_one
      have h01_raw : IntegrableOn (fun t : ℝ => -((Real.exp (-Real.pi * t) - 1) / t)) (Set.Ioc 0 1) volume := hh.1.neg
      have h01 : IntegrableOn g (Set.Ioc 0 1) volume :=
        h01_raw.congr_fun (fun t ht => by dsimp only [g]; simp only [ht.2, ↓reduceIte]; ring) measurableSet_Ioc
      have h1i_raw : IntegrableOn (fun t : ℝ => C₀ * t ^ (-(d : ℝ) / 2 - 1)) (Set.Ioi 1) volume :=
        (integral_Ioi_one_rpow (by
          have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
          linarith : -(d : ℝ) / 2 - 1 < -1)).1.const_mul C₀
      have h1i : IntegrableOn g (Set.Ioi 1) volume :=
        h1i_raw.congr_fun (fun t ht => by dsimp only [g]; simp only [not_le.mpr ht, ↓reduceIte]) measurableSet_Ioi
      rw [← Set.Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1)]; exact h01.union h1i
    have hrew_log : ∀ N : ℕ,
        optLogEnergy M.carrier N - contLogEnergy M.probMeasure * (N : ℝ) ^ 2 +
            (1 / (d : ℝ)) * (N : ℝ) * Real.log (N : ℝ) - (Real.log M.vol / (d : ℝ)) * (N : ℝ) =
        sInf { E : ℝ | ∃ X : Config M.carrier N, E = logEnergy X.1 } -
          (contLogEnergy M.probMeasure * (N : ℝ) ^ 2 -
            (1 / (d : ℝ)) * (N : ℝ) * Real.log (N : ℝ) + (Real.log M.vol / (d : ℝ)) * (N : ℝ)) := by
      intro N; unfold optLogEnergy; ring
    simp_rw [hrew_log]
    refine eventually_le_sInf_of_forall_seq hcfg_ne (fun _ X => logEnergy X.1)
      (fun N => contLogEnergy M.probMeasure * (N : ℝ) ^ 2 -
        (1 / (d : ℝ)) * (N : ℝ) * Real.log (N : ℝ) + (Real.log M.vol / (d : ℝ)) * (N : ℝ))
      (fun N => (N : ℝ))
      (fun N hN => Nat.cast_pos.mpr (by omega))
      (fun N _ => ⟨-((N : ℝ) ^ 2 * max (Real.log D) 0), by
        rintro _ ⟨X, rfl⟩; unfold logEnergy
        have hsum_le : (∑ i : Fin N, ∑ j : Fin N, if i = j then (0 : ℝ) else Real.log ‖X.1 i - X.1 j‖) ≤
            (N : ℝ) ^ 2 * max (Real.log D) 0 := by
          calc (∑ i : Fin N, ∑ j : Fin N, if i = j then (0 : ℝ) else Real.log ‖X.1 i - X.1 j‖)
              ≤ ∑ _i : Fin N, ∑ _j : Fin N, max (Real.log D) 0 :=
                Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
                  split_ifs with hij
                  · exact le_max_right _ _
                  · have hpos : 0 < ‖X.1 i - X.1 j‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h => hij (X.2.2 h))
                    exact le_trans (Real.log_le_log hpos (hD _ (X.2.1 i) _ (X.2.1 j))) (le_max_left _ _)
            _ = (N : ℝ) ^ 2 * max (Real.log D) 0 := by
                simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
        linarith⟩)
      (fun X ε hε => ?_)
    have hfat := liminf_integral_ge_of_lower_bound
      (f := fun N t => (gaussD M.volMeasure M.basePoint M.vol d (X N).1 t - 1 + Real.exp (-Real.pi * t)) / t)
      (f_lim := fun t => (Λ.thetaSeries t - 1 - t ^ (-(d : ℝ) / 2) + Real.exp (-Real.pi * t)) / t)
      (g := g)
      (fun N hN => (mellin_integrands_integrableOn M (X N) hd hN).2.2.1)
      hlat_int.2.2.2.1 hg_int
      (fun N hN t ht => by
        dsimp only [g]
        have hDB := t01_charts_row_integral_and_bochner.2.2.2 d m N M (X N) t hd hN ht
        by_cases ht1 : t ≤ 1
        · simp only [ht1, ↓reduceIte]
          rw [← neg_div]; apply div_le_div_of_nonneg_right _ ht.le; linarith [hDB.1]
        · simp only [ht1, ↓reduceIte]
          have hB_bd : gaussB M.volMeasure M.basePoint M.vol d N t ≤ C₀ * t ^ (-(d : ℝ) / 2) :=
            le_trans (hB_le N hN t ht) (mul_le_mul_of_nonneg_left (min_le_right _ _) hC₀.le)
          have h1 : -(C₀ * t ^ (-(d : ℝ) / 2)) ≤ gaussD M.volMeasure M.basePoint M.vol d (X N).1 t - 1 + Real.exp (-Real.pi * t) := by
            unfold gaussD; linarith [hDB.2, Real.exp_pos (-Real.pi * t)]
          have h2 := div_le_div_of_nonneg_right h1 ht.le
          have hpow : -(C₀ * t ^ (-(d : ℝ) / 2)) / t = -(C₀ * t ^ (-(d : ℝ) / 2 - 1)) := by
            rw [neg_div, div_eq_mul_inv, mul_assoc, ← Real.rpow_neg_one, ← Real.rpow_add ht]; rfl
          linarith)
      (fun t ht δ hδ => by
        filter_upwards [hD_liminf X t ht (δ * t) (mul_pos hδ ht)] with N hN
        have h1 := div_le_div_of_nonneg_right (show (Λ.thetaSeries t - 1 - t ^ (-(d : ℝ) / 2) +
            Real.exp (-Real.pi * t)) - δ * t ≤
            gaussD M.volMeasure M.basePoint M.vol d (X N).1 t - 1 + Real.exp (-Real.pi * t) by linarith) ht.le
        rw [sub_div, mul_div_cancel_right₀ _ ht.ne'] at h1
        exact h1)
      (2 * ε) (by linarith)
    filter_upwards [eventually_ge_atTop 2, hfat] with N hN hF
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog := logEnergy_mellin M (X N) hd hN
    have hnum : logEnergy (X N).1 - (contLogEnergy M.probMeasure * (N : ℝ) ^ 2 -
        1 / (d : ℝ) * (N : ℝ) * Real.log (N : ℝ) + Real.log M.vol / (d : ℝ) * (N : ℝ)) =
        logEnergy (X N).1 - contLogEnergy M.probMeasure * (N : ℝ) ^ 2 +
        1 / (d : ℝ) * (N : ℝ) * Real.log (N : ℝ) - Real.log M.vol / (d : ℝ) * (N : ℝ) := by ring
    rw [hnum, hlog]
    have hdiv : ((N : ℝ) / 2) * (∫ t in Set.Ioi (0 : ℝ),
        (gaussD M.volMeasure M.basePoint M.vol d (X N).1 t - 1 + Real.exp (-Real.pi * t)) / t) / (N : ℝ) =
        (1 / 2 : ℝ) * ∫ t in Set.Ioi (0 : ℝ),
          (gaussD M.volMeasure M.basePoint M.vol d (X N).1 t - 1 + Real.exp (-Real.pi * t)) / t := by
      field_simp [hN_pos.ne']
    rw [hdiv]
    unfold UnitLattice.epsteinZetaDerivZero
    linarith
  · -- (5) Universal lower bound: critical s = d
    obtain ⟨rem, hrem_lim, hrem_eq⟩ := rieszEnergy_mellin_crit M hd
    have hK_pos : 0 < mellinK p / M.vol :=
      div_pos (div_pos (Real.rpow_pos_of_pos Real.pi_pos _) (Real.Gamma_pos_of_pos hp_pos)) M.vol_pos
    let g : ℝ → ℝ := fun t => if t ≤ 1 then t ^ (p - 1) else 0
    have hg_int : IntegrableOn g (Set.Ioi 0) volume := by
      rw [← Set.Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1)]
      exact ((integral_Ioc_zero_one_rpow (by linarith : -1 < p - 1)).1.congr_fun
          (fun t ht => by dsimp only [g]; simp only [ht.2, ↓reduceIte]) measurableSet_Ioc).union
        (integrableOn_zero.congr_fun
          (fun t ht => by dsimp only [g]; simp only [not_le.mpr ht, ↓reduceIte]) measurableSet_Ioi)
    have hd_real_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
    simp only [optRieszEnergy, hd_real_pos, ↓reduceIte]
    refine eventually_le_sInf_of_forall_seq hcfg_ne (fun _ X => rieszEnergy (d : ℝ) X.1)
      (fun N => (unitBallVol d / M.vol) * (N : ℝ) ^ 2 * Real.log (N : ℝ))
      (fun N => (N : ℝ) ^ 2)
      (fun N hN => sq_pos_of_pos (Nat.cast_pos.mpr (by omega)))
      (fun N _ => ⟨0, by rintro _ ⟨X, rfl⟩; unfold rieszEnergy; exact Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => by split_ifs <;> [exact le_rfl; exact Real.rpow_nonneg (norm_nonneg _) _]⟩)
      (fun X ε hε => ?_)
    have hfat := liminf_integral_ge_of_lower_bound
      (f := fun N t => if t ≤ 1 then t ^ (p - 1) * (gaussD M.volMeasure M.basePoint M.vol d (X N).1 t - 1)
        else t ^ (p - 1) * (gaussH M.vol d (X N).1 t - 1))
      (f_lim := fun t => if t ≤ 1 then t ^ (p - 1) * (Λ.thetaSeries t - 1 - t ^ (-(d : ℝ) / 2))
        else t ^ (p - 1) * (Λ.thetaSeries t - 1))
      (g := g)
      (fun N hN => (mellin_integrands_integrableOn M (X N) hd hN).2.2.2)
      hlat_int.2.2.2.2 hg_int
      (fun N hN t ht => by
        dsimp only [g]
        have hDB := t01_charts_row_integral_and_bochner.2.2.2 d m N M (X N) t hd hN ht
        by_cases ht1 : t ≤ 1
        · simp only [ht1, ↓reduceIte]
          have := mul_le_mul_of_nonneg_left (show -1 ≤ gaussD M.volMeasure M.basePoint M.vol d (X N).1 t - 1 by linarith [hDB.1])
            (Real.rpow_nonneg ht.le (p - 1))
          linarith
        · simp only [ht1, ↓reduceIte, neg_zero]
          exact mul_nonneg (Real.rpow_nonneg ht.le _) (by linarith [hDB.2]))
      (fun t ht δ hδ => by
        have ht_pos : 0 < t ^ (p - 1) := Real.rpow_pos_of_pos ht _
        by_cases ht1 : t ≤ 1
        · filter_upwards [hD_liminf X t ht (δ / t ^ (p - 1)) (div_pos hδ ht_pos)] with N hN
          simp only [ht1, ↓reduceIte]
          have hmul := mul_le_mul_of_nonneg_left hN ht_pos.le
          rw [mul_sub, mul_div_cancel₀ _ ht_pos.ne'] at hmul; linarith
        · filter_upwards [gaussH_universal_liminf_ge Λ M hmag huo X ht (δ / t ^ (p - 1)) (div_pos hδ ht_pos)] with N hN
          simp only [ht1, ↓reduceIte]
          have hmul := mul_le_mul_of_nonneg_left hN ht_pos.le
          rw [mul_sub, mul_div_cancel₀ _ ht_pos.ne'] at hmul; linarith)
      (ε / (2 * (mellinK p / M.vol))) (by positivity)
    have hrem_ev := hrem_lim.eventually (Ioi_mem_nhds (neg_lt_zero.mpr (div_pos hε (mul_pos zero_lt_two hK_pos))))
    have hjL_eq : (∫ t in Set.Ioi (0 : ℝ),
        if t ≤ 1 then t ^ (p - 1) * (Λ.thetaSeries t - 1 - t ^ (-(d : ℝ) / 2))
        else t ^ (p - 1) * (Λ.thetaSeries t - 1)) = Λ.epsteinRegularPart := by
      rw [← Set.Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1),
        setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
          (hlat_int.2.2.2.2.mono_set Set.Ioc_subset_Ioi_self)
          (hlat_int.2.2.2.2.mono_set (Set.Ioi_subset_Ioi zero_le_one))]
      unfold UnitLattice.epsteinRegularPart
      congr 1
      · refine setIntegral_congr_fun measurableSet_Ioc fun t ht => by simp only [ht.2, ↓reduceIte]
      · refine setIntegral_congr_fun measurableSet_Ioi fun t ht => by simp only [not_le.mpr ht, ↓reduceIte]
    filter_upwards [eventually_ge_atTop 2, hfat, hrem_ev] with N hN hF hR_sm
    have hN2_pos : (0 : ℝ) < (N : ℝ) ^ 2 := sq_pos_of_pos (Nat.cast_pos.mpr (by omega))
    have hsplit_N :
        (∫ t in Set.Ioi (0 : ℝ),
          if t ≤ 1 then t ^ (p - 1) * (gaussD M.volMeasure M.basePoint M.vol d (X N).1 t - 1)
          else t ^ (p - 1) * (gaussH M.vol d (X N).1 t - 1)) =
        (∫ t in Set.Ioc (0 : ℝ) 1, t ^ (p - 1) * (gaussD M.volMeasure M.basePoint M.vol d (X N).1 t - 1)) +
        (∫ t in Set.Ioi (1 : ℝ), t ^ (p - 1) * (gaussH M.vol d (X N).1 t - 1)) := by
      have hint_N := (mellin_integrands_integrableOn M (X N) hd hN).2.2.2
      rw [← Set.Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1),
        setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
          (hint_N.mono_set Set.Ioc_subset_Ioi_self) (hint_N.mono_set (Set.Ioi_subset_Ioi zero_le_one))]
      dsimp only [p]
      congr 1
      · refine setIntegral_congr_fun measurableSet_Ioc fun t ht => by simp only [ht.2, ↓reduceIte]
      · refine setIntegral_congr_fun measurableSet_Ioi fun t ht => by simp only [not_le.mpr ht, ↓reduceIte]
    rw [hrem_eq N (X N) hN, add_sub_cancel_left]
    have hdiv : (mellinK p / M.vol) * (N : ℝ) ^ 2 *
        (manifoldCritConst M.volMeasure M.basePoint d - Real.log M.vol / p + rem N +
          (∫ t in Set.Ioc (0 : ℝ) 1, t ^ (p - 1) * (gaussD M.volMeasure M.basePoint M.vol d (X N).1 t - 1)) +
          (∫ t in Set.Ioi (1 : ℝ), t ^ (p - 1) * (gaussH M.vol d (X N).1 t - 1))) / (N : ℝ) ^ 2 =
        (mellinK p / M.vol) * (manifoldCritConst M.volMeasure M.basePoint d - Real.log M.vol / p + rem N +
          ∫ t in Set.Ioi (0 : ℝ),
            if t ≤ 1 then t ^ (p - 1) * (gaussD M.volMeasure M.basePoint M.vol d (X N).1 t - 1)
            else t ^ (p - 1) * (gaussH M.vol d (X N).1 t - 1)) := by
      rw [hsplit_N]; field_simp [hN2_pos.ne']; ring
    rw [hdiv]
    unfold criticalEnergyConst
    rw [hjL_eq] at hF
    have h1 : (mellinK p / M.vol) * (rem N +
        ((∫ t in Set.Ioi (0 : ℝ),
          if t ≤ 1 then t ^ (p - 1) * (gaussD M.volMeasure M.basePoint M.vol d (X N).1 t - 1)
          else t ^ (p - 1) * (gaussH M.vol d (X N).1 t - 1)) - Λ.epsteinRegularPart)) ≥ -ε := by
      have hsum : -(ε / (mellinK p / M.vol)) ≤ rem N +
          ((∫ t in Set.Ioi (0 : ℝ),
            if t ≤ 1 then t ^ (p - 1) * (gaussD M.volMeasure M.basePoint M.vol d (X N).1 t - 1)
            else t ^ (p - 1) * (gaussH M.vol d (X N).1 t - 1)) - Λ.epsteinRegularPart) := by
        have hhalf : ε / (2 * (mellinK p / M.vol)) + ε / (2 * (mellinK p / M.vol)) = ε / (mellinK p / M.vol) := by ring
        linarith
      have hm := mul_le_mul_of_nonneg_left hsum hK_pos.le
      rw [mul_neg, mul_div_cancel₀ _ hK_pos.ne'] at hm
      exact hm
    dsimp only [p] at h1 ⊢
    linarith
  · -- (6) Universal lower bound: hypersingular s > d
    intro s hs
    have hs_pos : 0 < s := lt_trans (Nat.cast_pos.mpr hd_pos) hs
    have hK_pos : 0 < mellinK (s / 2) :=
      div_pos (Real.rpow_pos_of_pos Real.pi_pos _) (Real.Gamma_pos_of_pos (by linarith))
    have hev := eventually_le_sInf_of_forall_seq (c := Λ.epsteinZeta s) hcfg_ne (fun _ X => rieszEnergy s X.1)
      (fun _ => 0)
      (fun N => M.vol ^ (-s / (d : ℝ)) * (N : ℝ) ^ (1 + s / (d : ℝ)))
      (fun N hN => mul_pos (Real.rpow_pos_of_pos M.vol_pos _) (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _))
      (fun N _ => ⟨0, by rintro _ ⟨X, rfl⟩; unfold rieszEnergy; exact Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => by split_ifs <;> [exact le_rfl; exact Real.rpow_nonneg (norm_nonneg _) _]⟩)
      (fun X ε hε => ?_)
    · intro ε hε
      filter_upwards [hev ε hε] with N hN
      simpa only [optRieszEnergy, hs_pos, ↓reduceIte, sub_zero] using hN
    · have hfat := liminf_integral_ge_of_lower_bound
        (f := fun N t => t ^ (s / 2 - 1) * (gaussH M.vol d (X N).1 t - 1))
        (f_lim := fun t => t ^ (s / 2 - 1) * (Λ.thetaSeries t - 1))
        (g := fun _ => (0 : ℝ))
        (fun N hN => (rieszEnergy_mellin_pos M (X N) hN hs_pos).1)
        (hlat_int.1 s hs) integrableOn_zero
        (fun N hN t ht => by
          rw [neg_zero]
          exact mul_nonneg (Real.rpow_nonneg ht.le _)
            (by linarith [(t01_charts_row_integral_and_bochner.2.2.2 d m N M (X N) t hd hN ht).2]))
        (fun t ht δ hδ => by
          have ht_pos : 0 < t ^ (s / 2 - 1) := Real.rpow_pos_of_pos ht _
          filter_upwards [gaussH_universal_liminf_ge Λ M hmag huo X ht (δ / t ^ (s / 2 - 1)) (div_pos hδ ht_pos)] with N hN
          have hmul := mul_le_mul_of_nonneg_left hN ht_pos.le
          rw [mul_sub, mul_div_cancel₀ _ ht_pos.ne'] at hmul; linarith)
        (ε / mellinK (s / 2)) (div_pos hε hK_pos)
      have hZ_eq : Λ.epsteinZeta s = mellinK (s / 2) * ∫ t in Set.Ioi (0 : ℝ), t ^ (s / 2 - 1) * (Λ.thetaSeries t - 1) := by
        -- From epsteinZeta_eq_direct and the split already used in T02_MellinEpstein!
        have hinv := unitLattice_theta_inv_integral Λ (s / 2)
        have h01_p := integral_Ioc_zero_one_rpow (by dsimp only [p]; linarith : -1 < s / 2 - p - 1)
        have h01_1 := integral_Ioc_zero_one_rpow (by linarith : -1 < s / 2 - 1)
        have h1i := unitLattice_theta_rpow_integrableOn Λ (s / 2 - 1)
        unfold UnitLattice.epsteinZeta
        simp only [hs_pos.ne', ↓reduceIte]
        congr 1
        rw [← Set.Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1),
          setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
            ((hlat_int.1 s hs).mono_set Set.Ioc_subset_Ioi_self)
            ((hlat_int.1 s hs).mono_set (Set.Ioi_subset_Ioi zero_le_one))]
        have h01_eq : ∀ t ∈ Set.Ioc (0 : ℝ) 1, t ^ (s / 2 - 1) * (Λ.thetaSeries t - 1) =
            t ^ (s / 2 - 1) * (t ^ (-(d : ℝ) / 2) * (Λ.dual.thetaSeries t⁻¹ - 1)) + t ^ (s / 2 - p - 1) - t ^ (s / 2 - 1) := by
          intro t ht; rw [unitLattice_theta_poisson Λ ht.1]
          have hpow : t ^ (s / 2 - 1) * t ^ (-(d : ℝ) / 2) = t ^ (s / 2 - p - 1) := by
            rw [← Real.rpow_add ht.1]; congr 1; dsimp only [p]; ring
          linarith [hpow]
        have hadd01 : IntegrableOn (fun t : ℝ => t ^ (s / 2 - 1) * (t ^ (-(d : ℝ) / 2) * (Λ.dual.thetaSeries t⁻¹ - 1)) +
            t ^ (s / 2 - p - 1)) (Set.Ioc 0 1) volume := hinv.1.add h01_p.1
        rw [setIntegral_congr_fun measurableSet_Ioc h01_eq, integral_sub hadd01 h01_1.1,
          integral_add hinv.1 h01_p.1, hinv.2, h01_p.2, h01_1.2,
          integral_add h1i (unitLattice_theta_rpow_integrableOn Λ.dual (p - s / 2 - 1))]
        have hcomm : (∫ t in Set.Ioi (1 : ℝ), t ^ (s / 2 - 1) * (Λ.thetaSeries t - 1)) =
            ∫ t in Set.Ioi (1 : ℝ), (Λ.thetaSeries t - 1) * t ^ (s / 2 - 1) :=
          setIntegral_congr_fun measurableSet_Ioi fun _ _ => mul_comm _ _
        rw [hcomm, show s / 2 - p - 1 + 1 = s / 2 - p by ring, show s / 2 - 1 + 1 = s / 2 by ring]
        dsimp only [p]; ring
      filter_upwards [eventually_ge_atTop 2, hfat] with N hN hF
      have hpre_pos : 0 < M.vol ^ (-s / (d : ℝ)) * (N : ℝ) ^ (1 + s / (d : ℝ)) :=
        mul_pos (Real.rpow_pos_of_pos M.vol_pos _) (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _)
      rw [sub_zero, (rieszEnergy_mellin_pos M (X N) hN hs_pos).2,
        mul_assoc, mul_div_cancel_left₀ _ hpre_pos.ne', hZ_eq]
      have hmul := mul_le_mul_of_nonneg_left hF hK_pos.le
      rw [mul_sub, mul_div_cancel₀ _ hK_pos.ne'] at hmul
      linarith
  · -- (7) Gaussian saturation H_N(t) → Θ_Λ(t) and vague radial shell convergence ν_N → ν_Λ
    intro X hregime
    have hsat : ∀ t : ℝ, 0 < t →
        Tendsto (fun N : ℕ => gaussH M.vol d (X N).1 t) atTop (nhds (Λ.thetaSeries t)) := by
      -- Helper for positive lower bound of t^α on [a, b] ⊂ (0, ∞)
      have hrpow_lb : ∀ (α : ℝ) (a b : ℝ), 0 < a → a < b →
          ∃ m_w : ℝ, 0 < m_w ∧ ∀ t ∈ Set.Ioc a b, m_w ≤ t ^ α := by
        intro α a b ha hab
        refine ⟨min (a ^ α) (b ^ α), lt_min (Real.rpow_pos_of_pos ha _) (Real.rpow_pos_of_pos (lt_trans ha hab) _),
          fun t ht => ?_⟩
        by_cases hα : 0 ≤ α
        · exact le_trans (min_le_left _ _) (Real.rpow_le_rpow ha.le (le_of_lt ht.1) hα)
        · exact le_trans (min_le_right _ _) (Real.rpow_le_rpow_of_nonpos (lt_trans ha ht.1) ht.2 (le_of_not_ge hα))
      rcases hregime with ⟨s, hs0, hsd, hlim⟩ | ⟨s, hs0, hs1, hlim⟩ | hlim | hlim | ⟨s, hs, hlim⟩
      · -- Case 1: 0 < s < d
        have hK_pos : 0 < mellinK (s / 2) :=
          div_pos (Real.rpow_pos_of_pos Real.pi_pos _) (Real.Gamma_pos_of_pos (by linarith))
        let g : ℝ → ℝ := fun t => if t ≤ 1 then t ^ (s / 2 - 1) else C₀ * t ^ (s / 2 - (d : ℝ) / 2 - 1)
        have hg_int : IntegrableOn g (Set.Ioi 0) volume := by
          have hg01 : IntegrableOn (fun t : ℝ => t ^ (s / 2 - 1)) (Set.Ioc 0 1) volume :=
            (integral_Ioc_zero_one_rpow (by linarith : -1 < s / 2 - 1)).1
          have hg1i : IntegrableOn (fun t : ℝ => C₀ * t ^ (s / 2 - (d : ℝ) / 2 - 1)) (Set.Ioi 1) volume :=
            (integral_Ioi_one_rpow (by linarith : s / 2 - (d : ℝ) / 2 - 1 < -1)).1.const_mul C₀
          rw [← Set.Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1)]
          exact (hg01.congr_fun (fun t ht => by dsimp only [g]; simp only [ht.2, ↓reduceIte]) measurableSet_Ioc).union
            (hg1i.congr_fun (fun t ht => by dsimp only [g]; simp only [not_le.mpr ht, ↓reduceIte]) measurableSet_Ioi)
        have hint_lim : Tendsto
            (fun N : ℕ => ∫ t in Set.Ioi (0 : ℝ), t ^ (s / 2 - 1) * (gaussD M.volMeasure M.basePoint M.vol d (X N).1 t - 1))
            atTop
            (nhds (∫ t in Set.Ioi (0 : ℝ), t ^ (s / 2 - 1) * (Λ.thetaSeries t - 1 - t ^ (-(d : ℝ) / 2)))) := by
          have h1 := hlim.div_const (mellinK (s / 2))
          rw [epsteinZeta_eq_subcrit Λ hs0 hsd, mul_div_cancel_left₀ _ hK_pos.ne'] at h1
          refine h1.congr' ?_
          filter_upwards [eventually_ge_atTop 2] with N hN
          have hpre_pos : 0 < M.vol ^ (-s / (d : ℝ)) * (N : ℝ) ^ (1 + s / (d : ℝ)) :=
            mul_pos (Real.rpow_pos_of_pos M.vol_pos _) (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _)
          rw [rieszEnergy_mellin_subcrit M (X N) hd hN hs0 hsd, mul_assoc,
            mul_div_cancel_left₀ _ hpre_pos.ne', mul_div_cancel_left₀ _ hK_pos.ne']
        have hl1 := tendsto_l1_of_liminf_and_integral_tendsto
          (fun N hN => (mellin_integrands_integrableOn M (X N) hd hN).1 s hs0 hsd)
          (hlat_int.2.1 s hs0 hsd) hg_int
          (fun N hN t ht => by
            dsimp only [g]
            have hDB := t01_charts_row_integral_and_bochner.2.2.2 d m N M (X N) t hd hN ht
            by_cases ht1 : t ≤ 1
            · simp only [ht1, ↓reduceIte]
              have := mul_le_mul_of_nonneg_left (show -1 ≤ gaussD M.volMeasure M.basePoint M.vol d (X N).1 t - 1 by linarith [hDB.1])
                (Real.rpow_nonneg ht.le (s / 2 - 1)); linarith
            · simp only [ht1, ↓reduceIte]
              have hB_bd := le_trans (hB_le N hN t ht) (mul_le_mul_of_nonneg_left (min_le_right _ _) hC₀.le)
              have h1 : -(C₀ * t ^ (-(d : ℝ) / 2)) ≤ gaussD M.volMeasure M.basePoint M.vol d (X N).1 t - 1 := by
                unfold gaussD; linarith [hDB.2]
              have h2 := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg ht.le (s / 2 - 1))
              have hpow : t ^ (s / 2 - 1) * (C₀ * t ^ (-(d : ℝ) / 2)) = C₀ * t ^ (s / 2 - (d : ℝ) / 2 - 1) := by
                rw [← mul_assoc, mul_comm (t ^ (s / 2 - 1)), mul_assoc, ← Real.rpow_add ht]; congr 2; ring
              linarith)
          (fun t ht δ hδ => by
            have ht_pos : 0 < t ^ (s / 2 - 1) := Real.rpow_pos_of_pos ht _
            filter_upwards [hD_liminf X t ht (δ / t ^ (s / 2 - 1)) (div_pos hδ ht_pos)] with N hN
            have hmul := mul_le_mul_of_nonneg_left hN ht_pos.le
            rw [mul_sub, mul_div_cancel₀ _ ht_pos.ne'] at hmul; linarith)
          hint_lim
        exact hl1_compact X (fun t => t ^ (s / 2 - 1)) _ _ (hrpow_lb (s / 2 - 1))
          (fun N _ t ht => by
            rw [← mul_sub, abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht _), ← mul_add]
            refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg ht.le _)
            unfold gaussD
            have := abs_add_le (gaussH M.vol d (X N).1 t - gaussB M.volMeasure M.basePoint M.vol d N t - 1 -
              (Λ.thetaSeries t - 1 - t ^ (-(d : ℝ) / 2))) (gaussB M.volMeasure M.basePoint M.vol d N t - t ^ (-(d : ℝ) / 2))
            convert this using 2; ring)
          (fun N hN => (mellin_integrands_integrableOn M (X N) hd hN).1 s hs0 hsd)
          (hlat_int.2.1 s hs0 hsd) hl1
      · -- Case 2: -2 < s < 0
        have hK_neg : mellinK (s / 2) < 0 := by
          unfold mellinK
          have hG_neg : Real.Gamma (s / 2) < 0 := by
            have hrec := Real.Gamma_add_one (by linarith : s / 2 ≠ 0)
            have hpos : 0 < Real.Gamma (s / 2 + 1) := Real.Gamma_pos_of_pos (by linarith)
            nlinarith
          exact div_neg_of_pos_of_neg (Real.rpow_pos_of_pos Real.pi_pos _) hG_neg
        have hint_lim : Tendsto
            (fun N : ℕ => ∫ t in Set.Ioi (0 : ℝ), t ^ (s / 2 - 1) * gaussD M.volMeasure M.basePoint M.vol d (X N).1 t)
            atTop
            (nhds (∫ t in Set.Ioi (0 : ℝ), t ^ (s / 2 - 1) * (Λ.thetaSeries t - t ^ (-(d : ℝ) / 2)))) := by
          have h1 := hlim.div_const (mellinK (s / 2))
          rw [epsteinZeta_eq_neg Λ hs0 hs1, mul_div_cancel_left₀ _ hK_neg.ne] at h1
          refine h1.congr' ?_
          filter_upwards [eventually_ge_atTop 2] with N hN
          have hpre_pos : 0 < M.vol ^ (-s / (d : ℝ)) * (N : ℝ) ^ (1 + s / (d : ℝ)) :=
            mul_pos (Real.rpow_pos_of_pos M.vol_pos _) (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _)
          rw [rieszEnergy_mellin_neg M (X N) hN hs0 hs1, mul_assoc,
            mul_div_cancel_left₀ _ hpre_pos.ne', mul_div_cancel_left₀ _ hK_neg.ne]
        have hl1 := tendsto_l1_of_liminf_and_integral_tendsto
          (fun N hN => (mellin_integrands_integrableOn M (X N) hd hN).2.1 s hs0 hs1)
          (hlat_int.2.2.1 s hs0 hs1) integrableOn_zero
          (fun N hN t ht => by
            rw [neg_zero]
            exact mul_nonneg (Real.rpow_nonneg ht.le _)
              (t01_charts_row_integral_and_bochner.2.2.2 d m N M (X N) t hd hN ht).1)
          (fun t ht δ hδ => by
            have ht_pos : 0 < t ^ (s / 2 - 1) := Real.rpow_pos_of_pos ht _
            filter_upwards [hD_liminf X t ht (δ / t ^ (s / 2 - 1)) (div_pos hδ ht_pos)] with N hN
            have hmul := mul_le_mul_of_nonneg_left hN ht_pos.le
            rw [mul_sub, mul_div_cancel₀ _ ht_pos.ne'] at hmul; exact hmul)
          hint_lim
        exact hl1_compact X (fun t => t ^ (s / 2 - 1)) _ _ (hrpow_lb (s / 2 - 1))
          (fun N _ t ht => by
            rw [← mul_sub, abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht _), ← mul_add]
            refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg ht.le _)
            unfold gaussD
            have := abs_add_le (gaussH M.vol d (X N).1 t - gaussB M.volMeasure M.basePoint M.vol d N t -
              (Λ.thetaSeries t - t ^ (-(d : ℝ) / 2))) (gaussB M.volMeasure M.basePoint M.vol d N t - t ^ (-(d : ℝ) / 2))
            convert this using 2; ring)
          (fun N hN => (mellin_integrands_integrableOn M (X N) hd hN).2.1 s hs0 hs1)
          (hlat_int.2.2.1 s hs0 hs1) hl1
      · -- Case 3: logarithmic
        let g : ℝ → ℝ := fun t => if t ≤ 1 then (1 - Real.exp (-Real.pi * t)) / t else C₀ * t ^ (-(d : ℝ) / 2 - 1)
        have hg_int : IntegrableOn g (Set.Ioi 0) volume := by
          have hh := hasDerivAt_pi_neg_rpow_mul_Gamma_add_one
          have h01_raw : IntegrableOn (fun t : ℝ => -((Real.exp (-Real.pi * t) - 1) / t)) (Set.Ioc 0 1) volume := hh.1.neg
          have h01 : IntegrableOn g (Set.Ioc 0 1) volume :=
            h01_raw.congr_fun (fun t ht => by dsimp only [g]; simp only [ht.2, ↓reduceIte]; ring) measurableSet_Ioc
          have h1i_raw : IntegrableOn (fun t : ℝ => C₀ * t ^ (-(d : ℝ) / 2 - 1)) (Set.Ioi 1) volume :=
            (integral_Ioi_one_rpow (by
              have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
              linarith : -(d : ℝ) / 2 - 1 < -1)).1.const_mul C₀
          have h1i : IntegrableOn g (Set.Ioi 1) volume :=
            h1i_raw.congr_fun (fun t ht => by dsimp only [g]; simp only [not_le.mpr ht, ↓reduceIte]) measurableSet_Ioi
          rw [← Set.Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1)]; exact h01.union h1i
        have hint_lim : Tendsto
            (fun N : ℕ => ∫ t in Set.Ioi (0 : ℝ),
              (gaussD M.volMeasure M.basePoint M.vol d (X N).1 t - 1 + Real.exp (-Real.pi * t)) / t)
            atTop
            (nhds (∫ t in Set.Ioi (0 : ℝ), (Λ.thetaSeries t - 1 - t ^ (-(d : ℝ) / 2) + Real.exp (-Real.pi * t)) / t)) := by
          have h1 := hlim.const_mul 2
          unfold UnitLattice.epsteinZetaDerivZero at h1
          rw [show (2 : ℝ) * ((1 / 2 : ℝ) * ∫ t in Set.Ioi (0 : ℝ),
              (Λ.thetaSeries t - 1 - t ^ (-(d : ℝ) / 2) + Real.exp (-Real.pi * t)) / t) =
            ∫ t in Set.Ioi (0 : ℝ), (Λ.thetaSeries t - 1 - t ^ (-(d : ℝ) / 2) + Real.exp (-Real.pi * t)) / t by ring] at h1
          refine h1.congr' ?_
          filter_upwards [eventually_ge_atTop 2] with N hN
          have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          rw [logEnergy_mellin M (X N) hd hN]; field_simp [hN_ne]
        have hl1 := tendsto_l1_of_liminf_and_integral_tendsto
          (fun N hN => (mellin_integrands_integrableOn M (X N) hd hN).2.2.1)
          hlat_int.2.2.2.1 hg_int
          (fun N hN t ht => by
            dsimp only [g]
            have hDB := t01_charts_row_integral_and_bochner.2.2.2 d m N M (X N) t hd hN ht
            by_cases ht1 : t ≤ 1
            · simp only [ht1, ↓reduceIte]; rw [← neg_div]; apply div_le_div_of_nonneg_right _ ht.le; linarith [hDB.1]
            · simp only [ht1, ↓reduceIte]
              have hB_bd := le_trans (hB_le N hN t ht) (mul_le_mul_of_nonneg_left (min_le_right _ _) hC₀.le)
              have h1 : -(C₀ * t ^ (-(d : ℝ) / 2)) ≤ gaussD M.volMeasure M.basePoint M.vol d (X N).1 t - 1 + Real.exp (-Real.pi * t) := by
                unfold gaussD; linarith [hDB.2, Real.exp_pos (-Real.pi * t)]
              have h2 := div_le_div_of_nonneg_right h1 ht.le
              have hpow : -(C₀ * t ^ (-(d : ℝ) / 2)) / t = -(C₀ * t ^ (-(d : ℝ) / 2 - 1)) := by
                rw [neg_div, div_eq_mul_inv, mul_assoc, ← Real.rpow_neg_one, ← Real.rpow_add ht]; rfl
              linarith)
          (fun t ht δ hδ => by
            filter_upwards [hD_liminf X t ht (δ * t) (mul_pos hδ ht)] with N hN
            have h1 := div_le_div_of_nonneg_right (show (Λ.thetaSeries t - 1 - t ^ (-(d : ℝ) / 2) +
                Real.exp (-Real.pi * t)) - δ * t ≤
                gaussD M.volMeasure M.basePoint M.vol d (X N).1 t - 1 + Real.exp (-Real.pi * t) by linarith) ht.le
            rw [sub_div, mul_div_cancel_right₀ _ ht.ne'] at h1; exact h1)
          hint_lim
        exact hl1_compact X (fun t => t ^ (-1 : ℝ)) _ _ (hrpow_lb (-1))
          (fun N _ t ht => by
            rw [Real.rpow_neg_one, ← sub_div, abs_div, abs_of_pos ht, div_eq_inv_mul, ← mul_add]
            refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr ht.le)
            unfold gaussD
            have := abs_add_le (gaussH M.vol d (X N).1 t - gaussB M.volMeasure M.basePoint M.vol d N t - 1 +
              Real.exp (-Real.pi * t) - (Λ.thetaSeries t - 1 - t ^ (-(d : ℝ) / 2) + Real.exp (-Real.pi * t)))
              (gaussB M.volMeasure M.basePoint M.vol d N t - t ^ (-(d : ℝ) / 2))
            convert this using 2; ring)
          (fun N hN => (mellin_integrands_integrableOn M (X N) hd hN).2.2.1)
          hlat_int.2.2.2.1 hl1
      · -- Case 4: critical s = d
        obtain ⟨rem, hrem_lim, hrem_eq⟩ := rieszEnergy_mellin_crit M hd
        have hK_pos : 0 < mellinK p / M.vol :=
          div_pos (div_pos (Real.rpow_pos_of_pos Real.pi_pos _) (Real.Gamma_pos_of_pos hp_pos)) M.vol_pos
        let g : ℝ → ℝ := fun t => if t ≤ 1 then t ^ (p - 1) else 0
        have hg_int : IntegrableOn g (Set.Ioi 0) volume := by
          rw [← Set.Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1)]
          exact ((integral_Ioc_zero_one_rpow (by linarith : -1 < p - 1)).1.congr_fun
              (fun t ht => by dsimp only [g]; simp only [ht.2, ↓reduceIte]) measurableSet_Ioc).union
            (integrableOn_zero.congr_fun
              (fun t ht => by dsimp only [g]; simp only [not_le.mpr ht, ↓reduceIte]) measurableSet_Ioi)
        have hjL_eq : (∫ t in Set.Ioi (0 : ℝ),
            if t ≤ 1 then t ^ (p - 1) * (Λ.thetaSeries t - 1 - t ^ (-(d : ℝ) / 2))
            else t ^ (p - 1) * (Λ.thetaSeries t - 1)) = Λ.epsteinRegularPart := by
          rw [← Set.Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1),
            setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
              (hlat_int.2.2.2.2.mono_set Set.Ioc_subset_Ioi_self)
              (hlat_int.2.2.2.2.mono_set (Set.Ioi_subset_Ioi zero_le_one))]
          unfold UnitLattice.epsteinRegularPart
          congr 1
          · refine setIntegral_congr_fun measurableSet_Ioc fun t ht => by simp only [ht.2, ↓reduceIte]
          · refine setIntegral_congr_fun measurableSet_Ioi fun t ht => by simp only [not_le.mpr ht, ↓reduceIte]
        have hint_lim : Tendsto
            (fun N : ℕ => ∫ t in Set.Ioi (0 : ℝ),
              if t ≤ 1 then t ^ (p - 1) * (gaussD M.volMeasure M.basePoint M.vol d (X N).1 t - 1)
              else t ^ (p - 1) * (gaussH M.vol d (X N).1 t - 1))
            atTop
            (nhds (∫ t in Set.Ioi (0 : ℝ),
              if t ≤ 1 then t ^ (p - 1) * (Λ.thetaSeries t - 1 - t ^ (-(d : ℝ) / 2))
              else t ^ (p - 1) * (Λ.thetaSeries t - 1))) := by
          rw [hjL_eq]
          have h1 := ((hlim.div_const (mellinK p / M.vol)).sub hrem_lim).sub
            (tendsto_const_nhds (x := manifoldCritConst M.volMeasure M.basePoint d - Real.log M.vol / p))
          have htarget : criticalEnergyConst M.volMeasure M.basePoint M.vol Λ / (mellinK p / M.vol) - 0 -
              (manifoldCritConst M.volMeasure M.basePoint d - Real.log M.vol / p) = Λ.epsteinRegularPart := by
            unfold criticalEnergyConst; dsimp only [p]
            rw [mul_div_cancel_left₀ _ hK_pos.ne']; ring
          rw [htarget] at h1
          refine h1.congr' ?_
          filter_upwards [eventually_ge_atTop 2] with N hN
          have hN2_pos : (0 : ℝ) < (N : ℝ) ^ 2 := sq_pos_of_pos (Nat.cast_pos.mpr (by omega))
          have hint_N := (mellin_integrands_integrableOn M (X N) hd hN).2.2.2
          have hsplit_N :
              (∫ t in Set.Ioi (0 : ℝ),
                if t ≤ 1 then t ^ (p - 1) * (gaussD M.volMeasure M.basePoint M.vol d (X N).1 t - 1)
                else t ^ (p - 1) * (gaussH M.vol d (X N).1 t - 1)) =
              (∫ t in Set.Ioc (0 : ℝ) 1, t ^ (p - 1) * (gaussD M.volMeasure M.basePoint M.vol d (X N).1 t - 1)) +
              (∫ t in Set.Ioi (1 : ℝ), t ^ (p - 1) * (gaussH M.vol d (X N).1 t - 1)) := by
            rw [← Set.Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1),
              setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
                (hint_N.mono_set Set.Ioc_subset_Ioi_self) (hint_N.mono_set (Set.Ioi_subset_Ioi zero_le_one))]
            dsimp only [p]
            congr 1
            · refine setIntegral_congr_fun measurableSet_Ioc fun t ht => by simp only [ht.2, ↓reduceIte]
            · refine setIntegral_congr_fun measurableSet_Ioi fun t ht => by simp only [not_le.mpr ht, ↓reduceIte]
          rw [hrem_eq N (X N) hN, add_sub_cancel_left, hsplit_N]
          dsimp only [p]
          have hK_ne : mellinK ((d : ℝ) / 2) ≠ 0 :=
            (div_pos (Real.rpow_pos_of_pos Real.pi_pos _) (Real.Gamma_pos_of_pos hp_pos)).ne'
          field_simp [hN2_pos.ne', hK_ne, M.vol_pos.ne']
          ring
        have hl1 := tendsto_l1_of_liminf_and_integral_tendsto
          (fun N hN => (mellin_integrands_integrableOn M (X N) hd hN).2.2.2)
          hlat_int.2.2.2.2 hg_int
          (fun N hN t ht => by
            dsimp only [g]
            have hDB := t01_charts_row_integral_and_bochner.2.2.2 d m N M (X N) t hd hN ht
            by_cases ht1 : t ≤ 1
            · simp only [ht1, ↓reduceIte]
              have := mul_le_mul_of_nonneg_left (show -1 ≤ gaussD M.volMeasure M.basePoint M.vol d (X N).1 t - 1 by linarith [hDB.1])
                (Real.rpow_nonneg ht.le (p - 1)); linarith
            · simp only [ht1, ↓reduceIte, neg_zero]
              exact mul_nonneg (Real.rpow_nonneg ht.le _) (by linarith [hDB.2]))
          (fun t ht δ hδ => by
            have ht_pos : 0 < t ^ (p - 1) := Real.rpow_pos_of_pos ht _
            by_cases ht1 : t ≤ 1
            · filter_upwards [hD_liminf X t ht (δ / t ^ (p - 1)) (div_pos hδ ht_pos)] with N hN
              simp only [ht1, ↓reduceIte]
              have hmul := mul_le_mul_of_nonneg_left hN ht_pos.le
              rw [mul_sub, mul_div_cancel₀ _ ht_pos.ne'] at hmul; linarith
            · filter_upwards [gaussH_universal_liminf_ge Λ M hmag huo X ht (δ / t ^ (p - 1)) (div_pos hδ ht_pos)] with N hN
              simp only [ht1, ↓reduceIte]
              have hmul := mul_le_mul_of_nonneg_left hN ht_pos.le
              rw [mul_sub, mul_div_cancel₀ _ ht_pos.ne'] at hmul; linarith)
          hint_lim
        exact hl1_compact X (fun t => t ^ (p - 1)) _ _ (hrpow_lb (p - 1))
          (fun N _ t ht => by
            by_cases ht1 : t ≤ 1
            · simp only [ht1, ↓reduceIte]
              rw [← mul_sub, abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht _), ← mul_add]
              refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg ht.le _)
              unfold gaussD
              have := abs_add_le (gaussH M.vol d (X N).1 t - gaussB M.volMeasure M.basePoint M.vol d N t - 1 -
                (Λ.thetaSeries t - 1 - t ^ (-(d : ℝ) / 2))) (gaussB M.volMeasure M.basePoint M.vol d N t - t ^ (-(d : ℝ) / 2))
              convert this using 2; ring
            · simp only [ht1, ↓reduceIte]
              rw [← mul_sub, abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht _), ← mul_add]
              refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg ht.le _)
              have hrew : gaussH M.vol d (X N).1 t - 1 - (Λ.thetaSeries t - 1) =
                  gaussH M.vol d (X N).1 t - Λ.thetaSeries t := by ring
              rw [hrew]; linarith [abs_nonneg (gaussB M.volMeasure M.basePoint M.vol d N t - t ^ (-(d : ℝ) / 2))])
          (fun N hN => (mellin_integrands_integrableOn M (X N) hd hN).2.2.2)
          hlat_int.2.2.2.2 hl1
      · -- Case 5: hypersingular s > d
        have hs_pos : 0 < s := lt_trans (Nat.cast_pos.mpr hd_pos) hs
        have hK_pos : 0 < mellinK (s / 2) :=
          div_pos (Real.rpow_pos_of_pos Real.pi_pos _) (Real.Gamma_pos_of_pos (by linarith))
        have hZ_eq : Λ.epsteinZeta s = mellinK (s / 2) * ∫ t in Set.Ioi (0 : ℝ), t ^ (s / 2 - 1) * (Λ.thetaSeries t - 1) := by
          have hinv := unitLattice_theta_inv_integral Λ (s / 2)
          have h01_p := integral_Ioc_zero_one_rpow (by dsimp only [p]; linarith : -1 < s / 2 - p - 1)
          have h01_1 := integral_Ioc_zero_one_rpow (by linarith : -1 < s / 2 - 1)
          have h1i := unitLattice_theta_rpow_integrableOn Λ (s / 2 - 1)
          unfold UnitLattice.epsteinZeta
          simp only [hs_pos.ne', ↓reduceIte]
          congr 1
          rw [← Set.Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1),
            setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
              ((hlat_int.1 s hs).mono_set Set.Ioc_subset_Ioi_self)
              ((hlat_int.1 s hs).mono_set (Set.Ioi_subset_Ioi zero_le_one))]
          have h01_eq : ∀ t ∈ Set.Ioc (0 : ℝ) 1, t ^ (s / 2 - 1) * (Λ.thetaSeries t - 1) =
              t ^ (s / 2 - 1) * (t ^ (-(d : ℝ) / 2) * (Λ.dual.thetaSeries t⁻¹ - 1)) + t ^ (s / 2 - p - 1) - t ^ (s / 2 - 1) := by
            intro t ht; rw [unitLattice_theta_poisson Λ ht.1]
            have hpow : t ^ (s / 2 - 1) * t ^ (-(d : ℝ) / 2) = t ^ (s / 2 - p - 1) := by
              rw [← Real.rpow_add ht.1]; congr 1; dsimp only [p]; ring
            linarith [hpow]
          have hadd01 : IntegrableOn (fun t : ℝ => t ^ (s / 2 - 1) * (t ^ (-(d : ℝ) / 2) * (Λ.dual.thetaSeries t⁻¹ - 1)) +
              t ^ (s / 2 - p - 1)) (Set.Ioc 0 1) volume := hinv.1.add h01_p.1
          rw [setIntegral_congr_fun measurableSet_Ioc h01_eq, integral_sub hadd01 h01_1.1,
            integral_add hinv.1 h01_p.1, hinv.2, h01_p.2, h01_1.2,
            integral_add h1i (unitLattice_theta_rpow_integrableOn Λ.dual (p - s / 2 - 1))]
          have hcomm : (∫ t in Set.Ioi (1 : ℝ), t ^ (s / 2 - 1) * (Λ.thetaSeries t - 1)) =
              ∫ t in Set.Ioi (1 : ℝ), (Λ.thetaSeries t - 1) * t ^ (s / 2 - 1) :=
            setIntegral_congr_fun measurableSet_Ioi fun _ _ => mul_comm _ _
          rw [hcomm, show s / 2 - p - 1 + 1 = s / 2 - p by ring, show s / 2 - 1 + 1 = s / 2 by ring]
          dsimp only [p]; ring
        have hint_lim : Tendsto
            (fun N : ℕ => ∫ t in Set.Ioi (0 : ℝ), t ^ (s / 2 - 1) * (gaussH M.vol d (X N).1 t - 1))
            atTop (nhds (∫ t in Set.Ioi (0 : ℝ), t ^ (s / 2 - 1) * (Λ.thetaSeries t - 1))) := by
          have h1 := hlim.div_const (mellinK (s / 2))
          rw [hZ_eq, mul_div_cancel_left₀ _ hK_pos.ne'] at h1
          refine h1.congr' ?_
          filter_upwards [eventually_ge_atTop 2] with N hN
          have hpre_pos : 0 < M.vol ^ (-s / (d : ℝ)) * (N : ℝ) ^ (1 + s / (d : ℝ)) :=
            mul_pos (Real.rpow_pos_of_pos M.vol_pos _) (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _)
          rw [(rieszEnergy_mellin_pos M (X N) hN hs_pos).2, mul_assoc,
            mul_div_cancel_left₀ _ hpre_pos.ne', mul_div_cancel_left₀ _ hK_pos.ne']
        have hl1 := tendsto_l1_of_liminf_and_integral_tendsto
          (fun N hN => (rieszEnergy_mellin_pos M (X N) hN hs_pos).1)
          (hlat_int.1 s hs) integrableOn_zero
          (fun N hN t ht => by
            rw [neg_zero]
            exact mul_nonneg (Real.rpow_nonneg ht.le _)
              (by linarith [(t01_charts_row_integral_and_bochner.2.2.2 d m N M (X N) t hd hN ht).2]))
          (fun t ht δ hδ => by
            have ht_pos : 0 < t ^ (s / 2 - 1) := Real.rpow_pos_of_pos ht _
            filter_upwards [gaussH_universal_liminf_ge Λ M hmag huo X ht (δ / t ^ (s / 2 - 1)) (div_pos hδ ht_pos)] with N hN
            have hmul := mul_le_mul_of_nonneg_left hN ht_pos.le
            rw [mul_sub, mul_div_cancel₀ _ ht_pos.ne'] at hmul; linarith)
          hint_lim
        exact hl1_compact X (fun t => t ^ (s / 2 - 1)) _ _ (hrpow_lb (s / 2 - 1))
          (fun N _ t ht => by
            rw [← mul_sub, abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht _), ← mul_add]
            refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg ht.le _)
            have hrew : gaussH M.vol d (X N).1 t - 1 - (Λ.thetaSeries t - 1) =
                gaussH M.vol d (X N).1 t - Λ.thetaSeries t := by ring
            rw [hrew]; linarith [abs_nonneg (gaussB M.volMeasure M.basePoint M.vol d N t - t ^ (-(d : ℝ) / 2))])
          (fun N hN => (rieszEnergy_mellin_pos M (X N) hN hs_pos).1)
          (hlat_int.1 s hs) hl1
    exact ⟨hsat, fun f hf_cont hf_supp =>
      vague_radial_convergence_of_gaussH_tendsto Λ M X hsat f hf_cont hf_supp⟩

end SphericalCrystallization
