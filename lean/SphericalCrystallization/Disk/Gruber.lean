-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SphericalCrystallization.Core.Basic
import SphericalCrystallization.Theorems.T10_DiskCounterexamples
import SphericalCrystallization.Sphere.Optimizers

/-! # Gruber's hexagonal conjecture fails on the closed unit disk (Proposition 1.5) -/

@[expose] public section

namespace SphericalCrystallization

open scoped Topology ENNReal
open MeasureTheory Filter

/-- **Proposition 1.5.** On the closed unit disk `D` no sequence of minimizers of the logarithmic energy
and no sequence of minimizers of the Coulomb energy is asymptotically regular hexagonal with the spacing
`√(2π / (√3 N))` that belongs to the area `π` of `D`: there are no `ε_N → 0` and no exceptional sets `E N`
of `o(N)` points such that every other point has exactly six other points within `11/10` of the spacing,
in cyclic order, with all distances to it and between neighbors within the factor `1 ± ε_N` of the
spacing. -/
theorem gruber_conjecture_fails_on_disk (X : ∀ N : ℕ, Config closedUnitDisk N)
    (hX : IsDiskMinimizingSequence X) :
    ¬ ∃ (ε : ℕ → ℝ) (E : ∀ N : ℕ, Finset (Fin N)),
      Tendsto ε atTop (𝓝 0) ∧
      Tendsto (fun N : ℕ => ((E N).card : ℝ) / (N : ℝ)) atTop (𝓝 0) ∧
      ∀ N : ℕ, ∀ i : Fin N, i ∉ E N →
        IsGruberGood (fun x y => ‖x - y‖) (X N).1 (Real.sqrt (2 * Real.pi / (Real.sqrt 3 * N))) (ε N) i := by
  classical
  rintro ⟨ε, E, hε, hE, hgood⟩
  have hσ : ∀ N : ℕ, Real.sqrt (2 * Real.pi / (Real.sqrt 3 * N)) = gruberSpacing Real.pi N := fun N => rfl
  rcases hX with hX | hX
  · have hopt : ∀ N : ℕ, 2 ≤ N → logEnergy (X N).1 = optLogEnergy closedUnitDisk N := fun N hN => by
      have hl : IsLeast {E : ℝ | ∃ Y : Config closedUnitDisk N, E = logEnergy Y.1} (logEnergy (X N).1) := by
        refine ⟨⟨X N, rfl⟩, ?_⟩
        rintro _ ⟨Y, rfl⟩
        exact hX N hN Y
      exact hl.csInf_eq.symm
    have h1 := (log_minimizer_gruber_good_tendsto_zero X ε hopt hε).add hE
    rw [add_zero] at h1
    have h2 : ∀ᶠ N : ℕ in atTop, (1 : ℝ) ≤ ((Finset.univ.filter (fun i : Fin N =>
        IsGruberGood (fun x y => ‖x - y‖) (X N).1 (gruberSpacing Real.pi N) (ε N) i)).card : ℝ) / (N : ℝ) +
          ((E N).card : ℝ) / (N : ℝ) := by
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
      rw [← add_div, le_div_iff₀ hN0, one_mul]
      have hsub : (Finset.univ : Finset (Fin N)) ⊆ (Finset.univ.filter (fun i : Fin N =>
          IsGruberGood (fun x y => ‖x - y‖) (X N).1 (gruberSpacing Real.pi N) (ε N) i)) ∪ E N := by
        intro i _
        rw [Finset.mem_union, Finset.mem_filter]
        by_cases hi : i ∈ E N
        · exact Or.inr hi
        · exact Or.inl ⟨Finset.mem_univ i, hσ N ▸ hgood N i hi⟩
      have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      rw [Finset.card_univ, Fintype.card_fin] at hcard
      exact_mod_cast hcard
    have h3 := ge_of_tendsto h1 h2
    linarith
  · have hopt : ∀ N : ℕ, 2 ≤ N → rieszEnergy 1 (X N).1 = optRieszEnergy closedUnitDisk 1 N := fun N hN => by
      rw [optRieszEnergy, if_pos one_pos]
      have hl : IsLeast {E : ℝ | ∃ Y : Config closedUnitDisk N, E = rieszEnergy 1 Y.1}
          (rieszEnergy 1 (X N).1) := by
        refine ⟨⟨X N, rfl⟩, ?_⟩
        rintro _ ⟨Y, rfl⟩
        exact hX N hN Y
      exact hl.csInf_eq.symm
    have h1 := coulomb_minimizer_gruber_fail_fraction X ε hopt hε
    have h2 : ∀ᶠ N : ℕ in atTop, (1 / 2 - Real.sqrt 3 / (2 * Real.pi)) / 2 ≤ ((E N).card : ℝ) / (N : ℝ) := by
      filter_upwards [h1] with N hN
      refine le_trans hN (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg N))
      have hsub : (Finset.univ.filter (fun i : Fin N =>
          ¬ IsGruberGood (fun x y => ‖x - y‖) (X N).1 (gruberSpacing Real.pi N) (ε N) i)) ⊆ E N := by
        intro i hi
        by_contra hiE
        exact (Finset.mem_filter.mp hi).2 (hσ N ▸ hgood N i hiE)
      exact_mod_cast Finset.card_le_card hsub
    have h3 := ge_of_tendsto hE h2
    have hlt := sqrt3_div_two_pi_lt_half
    linarith

/-- For every `N` there are `N` different points of the closed unit disk with minimal logarithmic energy,
and `N` different points with minimal Coulomb energy. -/
theorem exists_disk_minimizers (N : ℕ) :
    (∃ X : Config closedUnitDisk N, ∀ Y : Config closedUnitDisk N, logEnergy X.1 ≤ logEnergy Y.1) ∧
    (∃ X : Config closedUnitDisk N, ∀ Y : Config closedUnitDisk N, rieszEnergy 1 X.1 ≤ rieszEnergy 1 Y.1) := by
  have hS : IsCompact closedUnitDisk := isCompact_closedBall _ _
  have hne : Nonempty (Config closedUnitDisk N) := by
    obtain ⟨X₀⟩ := nonempty_config_unitSphere le_rfl N
    exact ⟨⟨X₀.1, fun i => Metric.sphere_subset_closedBall (X₀.2.1 i), X₀.2.2⟩⟩
  exact ⟨exists_minimizer_log_of_isCompact hS N hne, exists_minimizer_riesz_of_isCompact hS one_pos N hne⟩

end SphericalCrystallization
