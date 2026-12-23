-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SphericalCrystallization.Manifold.Coordinates
public import SphericalCrystallization.Manifold.GramSchmidt
public import SphericalCrystallization.Sphere.Scale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Frame coordinates seen from two close points -/

public section

namespace SphericalCrystallization

open scoped Topology ENNReal ContDiff
open MeasureTheory Filter

theorem FrameField.recenter {d m : ℕ} (hd : 1 ≤ d) {M : Set (Euc m)} {𝔾 : GraphSystem d M}
    (Φ : FrameField 𝔾) {inj C₀ : ℝ} (hΦ : IsInjRadius Φ inj C₀) {A : ℝ} (hA : 0 < A) (b T : ℝ)
    (hb : 0 < b) (hT : 0 < T) :
    ∃ (C : ℝ) (N₀ : ℕ), 0 < C ∧
      ∀ (N : ℕ), N₀ ≤ N →
        ∀ z ∈ M, ∀ x ∈ M,
          geodesicDist M z x ≠ ⊤ → (geodesicDist M z x).toReal < inj →
          ‖microScale A d N • Φ.logCoord z x‖ ≤ b →
          ∃ P : Euc d ≃ₗᵢ[ℝ] Euc d,
            ∀ y ∈ M,
              geodesicDist M z y ≠ ⊤ → (geodesicDist M z y).toReal < inj →
              ‖microScale A d N • Φ.logCoord z y‖ ≤ b + 2 * T + 3 →
              geodesicDist M x y ≠ ⊤ ∧ (geodesicDist M x y).toReal < inj ∧
              ‖microScale A d N • Φ.logCoord x y -
                P (microScale A d N • Φ.logCoord z y - microScale A d N • Φ.logCoord z x)‖ ≤
                C / microScale A d N := by
  obtain ⟨C₂, δ, hC₂, hδ, hiso⟩ := exists_isometry_near d
  have hinj := hΦ.inj_pos
  have hC₀ := hΦ.C_pos
  set c : ℝ := 2 * b + 2 * T + 3 with hc
  have hcpos : 0 < c := by positivity
  set D : ℝ := 1 + 4 / inj + C₀ + C₀ / δ with hD
  have hDpos : 0 < D := by positivity
  obtain ⟨N₀, hN₀⟩ := exists_le_microScale hA hd (c * D)
  refine ⟨(5 * C₀ + C₂ * C₀) * c ^ 2, N₀, by positivity, fun N hN z hz x hx hzxt hzx hbx => ?_⟩
  set R := microScale A d N with hR
  have hR1 : c * D ≤ R := hN₀ N hN
  have hR0 : 0 < R := lt_of_lt_of_le (by positivity) hR1
  set r := R⁻¹ with hr
  have hr0 : 0 < r := inv_pos.mpr hR0
  have hRr : R * r = 1 := mul_inv_cancel₀ hR0.ne'
  set s := c * r with hs
  have hs0 : 0 < s := by positivity
  have hsD : s * D ≤ 1 := by
    calc s * D = c * D * r := by rw [hs]; ring
      _ ≤ R * r := by gcongr
      _ = 1 := hRr
  have hs1 : s ≤ 1 := by
    have h1 : s * 1 ≤ s * D := by
      gcongr; rw [hD]
      have : 0 ≤ 4 / inj + C₀ + C₀ / δ := by positivity
      linarith
    linarith
  have hsinj : 4 * s ≤ inj := by
    have h1 : s * (4 / inj) ≤ s * D := by
      gcongr; rw [hD]
      have : 0 ≤ 1 + C₀ + C₀ / δ := by positivity
      linarith
    have h2 : s * (4 / inj) ≤ 1 := h1.trans hsD
    rw [mul_div_assoc', div_le_one hinj] at h2
    linarith
  have hsC : C₀ * s ≤ 1 := by
    have h1 : s * C₀ ≤ s * D := by
      gcongr; rw [hD]
      have : 0 ≤ 1 + 4 / inj + C₀ / δ := by positivity
      linarith
    linarith
  have hsδ : C₀ * s ≤ δ := by
    have h1 : s * (C₀ / δ) ≤ s * D := by
      gcongr; rw [hD]
      have : 0 ≤ 1 + 4 / inj + C₀ := by positivity
      linarith
    have h2 : s * (C₀ / δ) ≤ 1 := h1.trans hsD
    rw [mul_div_assoc', div_le_one hδ] at h2
    linarith
  have hdist : ∀ p ∈ M, ∀ q ∈ M, geodesicDist M p q ≠ ⊤ → (geodesicDist M p q).toReal < inj →
      ∀ β : ℝ, ‖R • Φ.logCoord p q‖ ≤ β → ‖p - q‖ ≤ β * r := fun p hp q hq ht hlt β hβ => by
    rw [norm_smul, Real.norm_of_nonneg hR0.le, hΦ.norm_logCoord p hp q hq ht hlt.le] at hβ
    have h1 : ‖p - q‖ ≤ (geodesicDist M p q).toReal :=
      (ENNReal.ofReal_le_iff_le_toReal ht).mp (ofReal_norm_sub_le_geodesicDist p q)
    rw [hr, ← div_eq_mul_inv, le_div_iff₀ hR0]
    nlinarith
  have h1 : ‖z - x‖ ≤ b * r := hdist z hz x hx hzxt hzx b hbx
  have h1s : ‖z - x‖ ≤ s := h1.trans (by rw [hs]; gcongr; linarith)
  -- the change of frames
  let Q : Euc d →L[ℝ] Euc d :=
    (ContinuousLinearMap.adjoint (Φ.F x).toContinuousLinearMap).comp (Φ.F z).toContinuousLinearMap
  have hQa : ∀ u, Q u = Φ.coord x (Φ.F z u) := fun u => rfl
  have hQ : ∀ u v : Euc d, |@inner ℝ _ _ (Q u) (Q v) - @inner ℝ _ _ u v| ≤
      C₀ * ‖z - x‖ * ‖u‖ * ‖v‖ := fun u v => by
    have h2 : @inner ℝ _ _ (Q u) (Q v) - @inner ℝ _ _ u v =
        @inner ℝ _ _ (Φ.F x (Φ.coord x (Φ.F z u)) - Φ.F z (Φ.coord z (Φ.F z u))) (Φ.F z v) := by
      rw [hQa, hQa, Φ.inner_coord, inner_sub_left, Φ.coord_F, LinearIsometry.inner_map_map]
    have h3 := hΦ.frame_close x hx z hz (by rw [norm_sub_rev]; linarith) (Φ.F z u)
    rw [LinearIsometry.norm_map, norm_sub_rev x z] at h3
    rw [h2]
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [LinearIsometry.norm_map]
    gcongr
  have hηδ : C₀ * ‖z - x‖ ≤ δ := (mul_le_mul_of_nonneg_left h1s hC₀.le).trans hsδ
  obtain ⟨P, hP⟩ := hiso Q (C₀ * ‖z - x‖) hηδ hQ
  refine ⟨P, fun y hy hzyt hzy hby => ?_⟩
  have h2 : ‖z - y‖ ≤ (b + 2 * T + 3) * r := hdist z hz y hy hzyt hzy _ hby
  have h2s : ‖z - y‖ ≤ s := h2.trans (by rw [hs]; gcongr; linarith)
  have h3s : ‖x - y‖ ≤ s := by
    have h4 := norm_sub_le_norm_sub_add_norm_sub x z y
    rw [norm_sub_rev x z] at h4
    calc ‖x - y‖ ≤ b * r + (b + 2 * T + 3) * r := by linarith
      _ = s := by rw [hs, hc]; ring
  obtain ⟨hxyt, hxyle⟩ := hΦ.chord_to_geod x hx y hy (by linarith)
  have hxy : (geodesicDist M x y).toReal < inj := by
    have h4 : C₀ * ‖x - y‖ ^ 2 ≤ 1 := by
      calc C₀ * ‖x - y‖ ^ 2 ≤ C₀ * s ^ 2 := by gcongr
        _ = (C₀ * s) * s := by ring
        _ ≤ 1 * 1 := by gcongr
        _ = 1 := one_mul 1
    have h5 : ‖x - y‖ * (1 + C₀ * ‖x - y‖ ^ 2) ≤ s * (1 + 1) := by gcongr
    linarith
  refine ⟨hxyt, hxy, ?_⟩
  have hcube : ∀ {t : ℝ}, 0 ≤ t → t ≤ s → C₀ * t ^ 3 ≤ C₀ * s ^ 2 := by
    intro t ht0 ht
    have h4 : t ^ 3 ≤ s ^ 3 := by gcongr
    have h5 : s ^ 3 ≤ s ^ 2 := by nlinarith [sq_nonneg s]
    exact mul_le_mul_of_nonneg_left (h4.trans h5) hC₀.le
  have hsq : ∀ {t : ℝ}, 0 ≤ t → t ≤ s → C₀ * t ^ 2 ≤ C₀ * s ^ 2 := by
    intro t ht0 ht; gcongr
  have e1 := (hΦ.logCoord_sub x hx y hy hxyt hxy.le).trans (hcube (norm_nonneg _) h3s)
  have e2 := (hΦ.logCoord_sub z hz y hy hzyt hzy.le).trans (hcube (norm_nonneg _) h2s)
  have e3 := (hΦ.logCoord_sub z hz x hx hzxt hzx.le).trans (hcube (norm_nonneg _) h1s)
  have t2 := (hΦ.almost_tangent z hz y hy (by linarith)).trans (hsq (norm_nonneg _) h2s)
  have t3 := (hΦ.almost_tangent z hz x hx (by linarith)).trans (hsq (norm_nonneg _) h1s)
  set k := Φ.coord z (y - x) with hk
  have hkn : ‖k‖ ≤ s := (Φ.norm_coord_le z _).trans (by rwa [norm_sub_rev])
  have hkyx : k = Φ.coord z (y - z) - Φ.coord z (x - z) := by
    rw [hk, ← Φ.coord_sub, sub_sub_sub_cancel_right]
  have f1 : ‖Φ.coord x (y - x) - Q k‖ ≤ 2 * (C₀ * s ^ 2) := by
    have h4 : Φ.coord x (y - x) - Q k = Φ.coord x (((y - z) - Φ.F z (Φ.coord z (y - z))) -
        ((x - z) - Φ.F z (Φ.coord z (x - z)))) := by
      rw [hQa, ← Φ.coord_sub, hkyx, map_sub]
      congr 1
      abel
    rw [h4]
    refine (Φ.norm_coord_le x _).trans ((norm_sub_le _ _).trans ?_)
    linarith
  have f2 : ‖P k - Q k‖ ≤ C₂ * C₀ * s ^ 2 := by
    refine (hP k).trans ?_
    calc C₂ * (C₀ * ‖z - x‖) * ‖k‖ ≤ C₂ * (C₀ * s) * s := by gcongr
      _ = _ := by ring
  have key : Φ.logCoord x y - P (Φ.logCoord z y - Φ.logCoord z x) =
      (Φ.logCoord x y - Φ.coord x (y - x)) + (Φ.coord x (y - x) - Q k) - (P k - Q k) -
        P ((Φ.logCoord z y - Φ.coord z (y - z)) - (Φ.logCoord z x - Φ.coord z (x - z))) := by
    have h5 : P ((Φ.logCoord z y - Φ.coord z (y - z)) - (Φ.logCoord z x - Φ.coord z (x - z))) =
        P (Φ.logCoord z y - Φ.logCoord z x) - P k := by
      rw [← map_sub, hkyx]
      congr 1
      abel
    rw [h5]; abel
  have hbound : ‖Φ.logCoord x y - P (Φ.logCoord z y - Φ.logCoord z x)‖ ≤
      (5 * C₀ + C₂ * C₀) * s ^ 2 := by
    rw [key]
    refine (norm_sub_le _ _).trans ?_
    rw [LinearIsometryEquiv.norm_map]
    have h6 := norm_sub_le ((Φ.logCoord x y - Φ.coord x (y - x)) + (Φ.coord x (y - x) - Q k)) (P k - Q k)
    have h7 := norm_add_le (Φ.logCoord x y - Φ.coord x (y - x)) (Φ.coord x (y - x) - Q k)
    have h8 := norm_sub_le (Φ.logCoord z y - Φ.coord z (y - z)) (Φ.logCoord z x - Φ.coord z (x - z))
    linarith
  rw [← smul_sub, map_smul, ← smul_sub, norm_smul, Real.norm_of_nonneg hR0.le]
  calc R * ‖Φ.logCoord x y - P (Φ.logCoord z y - Φ.logCoord z x)‖
      ≤ R * ((5 * C₀ + C₂ * C₀) * s ^ 2) := by gcongr
    _ = (5 * C₀ + C₂ * C₀) * c ^ 2 * (R * r) * r := by rw [hs]; ring
    _ = (5 * C₀ + C₂ * C₀) * c ^ 2 / R := by rw [hRr, hr]; ring

end SphericalCrystallization
