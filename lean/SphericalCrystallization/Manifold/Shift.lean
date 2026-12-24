-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SphericalCrystallization.Manifold.Step
public import SphericalCrystallization.Sphere.Scale
import Mathlib.Tactic

/-! # Small shifts of a submanifold in frame coordinates -/

public section

namespace SphericalCrystallization

open scoped Topology ENNReal ContDiff
open MeasureTheory Filter

/-- Frame coordinates at two points of the same piece. -/
private theorem coord_sub_coord_le {d m : ℕ} {M : Set (Euc m)} {𝔾 : GraphSystem d M} (Φ : FrameField 𝔾)
    {k : Fin Φ.atlas.numCharts} {z' z : Euc m} (hj : z' ∈ Φ.atlas.piece k) (hk : z ∈ Φ.atlas.piece k)
    (w : Euc m) : ‖Φ.coord z' w - Φ.coord z w‖ ≤ Φ.C * ‖z' - z‖ * ‖w‖ := by
  have hCΦ := Φ.C_pos
  obtain ⟨u, hu⟩ : ∃ u, u = Φ.coord z' w - Φ.coord z w := ⟨_, rfl⟩
  rw [← hu]
  have h1 : ‖u‖ ^ 2 = @inner ℝ _ _ (Φ.F z' u - Φ.F z u) w := by
    rw [inner_sub_left, ← Φ.inner_coord, ← Φ.inner_coord, ← inner_sub_right, ← hu,
      real_inner_self_eq_norm_sq]
  have h2 : ‖u‖ ^ 2 ≤ (Φ.C * ‖z' - z‖ * ‖w‖) * ‖u‖ := by
    rw [h1]
    calc _ ≤ ‖Φ.F z' u - Φ.F z u‖ * ‖w‖ := real_inner_le_norm _ _
      _ ≤ (Φ.C * ‖z' - z‖ * ‖u‖) * ‖w‖ := by gcongr; exact Φ.lip k z' hj z hk u
      _ = _ := by ring
  rcases (norm_nonneg u).eq_or_lt with h7 | h7
  · rw [← h7]; positivity
  · rw [pow_two] at h2
    exact le_of_mul_le_mul_right h2 h7

private theorem logCoord_shift_le {d m : ℕ} {M : Set (Euc m)} {𝔾 : GraphSystem d M} (Φ : FrameField 𝔾)
    {z' z x : Euc m} {v : Euc d} {a b c : ℝ}
    (e1 : ‖Φ.logCoord z' x - Φ.coord z' (x - z')‖ ≤ a) (e2 : ‖Φ.logCoord z x - Φ.coord z (x - z)‖ ≤ a)
    (e3 : ‖Φ.coord z' (x - z') - Φ.coord z (x - z')‖ ≤ b) (e4 : ‖Φ.coord z (z' - z) - v‖ ≤ c) :
    ‖Φ.logCoord z' x - (Φ.logCoord z x - v)‖ ≤ 2 * a + b + c := by
  have key : Φ.logCoord z' x - (Φ.logCoord z x - v) =
      (Φ.logCoord z' x - Φ.coord z' (x - z')) - (Φ.logCoord z x - Φ.coord z (x - z)) +
        (Φ.coord z' (x - z') - Φ.coord z (x - z')) - (Φ.coord z (z' - z) - v) := by
    have h1 : Φ.coord z (x - z') = Φ.coord z (x - z) - Φ.coord z (z' - z) := by
      rw [← Φ.coord_sub, sub_sub_sub_cancel_right]
    rw [h1]; abel
  rw [key]
  refine (norm_sub_le _ _).trans ?_
  have h1 := norm_add_le ((Φ.logCoord z' x - Φ.coord z' (x - z')) -
    (Φ.logCoord z x - Φ.coord z (x - z))) (Φ.coord z' (x - z') - Φ.coord z (x - z'))
  have h2 := norm_sub_le (Φ.logCoord z' x - Φ.coord z' (x - z')) (Φ.logCoord z x - Φ.coord z (x - z))
  linarith

private theorem scale_bounds {K V c q i C r : ℝ} (hK : 0 ≤ K) (hV : 0 ≤ V) (hc : 0 < c) (hq : 0 ≤ q)
    (hi : 0 < i) (hC : 0 ≤ C) (hr : 0 ≤ r)
    (h : r * (1 + K * V + 2 * V / c + 4 * q / i + q + C * q) ≤ 1) :
    r * (K * V) ≤ 1 ∧ 2 * V * r ≤ c ∧ 4 * (q * r) ≤ i ∧ q * r ≤ 1 ∧ C * (q * r) ≤ 1 := by
  have p1 : 0 ≤ r * (K * V) := by positivity
  have p2 : 0 ≤ r * (2 * V / c) := by positivity
  have p3 : 0 ≤ r * (4 * q / i) := by positivity
  have p4 : 0 ≤ r * q := by positivity
  have p5 : 0 ≤ r * (C * q) := by positivity
  have hsum : r * (1 + K * V + 2 * V / c + 4 * q / i + q + C * q) =
      r + r * (K * V) + r * (2 * V / c) + r * (4 * q / i) + r * q + r * (C * q) := by ring
  rw [hsum] at h
  have h2 : r * (2 * V / c) ≤ 1 := by linarith
  have h3 : r * (4 * q / i) ≤ 1 := by linarith
  rw [mul_div_assoc', div_le_one hc] at h2
  rw [mul_div_assoc', div_le_one hi] at h3
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- Away from the seams, a quadratically accurate frame step acts as a translation in
rescaled logarithmic coordinates, with an error of first order in the scale. -/
private theorem step_logCoord_estimate
    {d m : ℕ} {M : Set (Euc m)} {𝔾 : GraphSystem d M}
    (Φ : FrameField 𝔾) {inj C₀ : ℝ} (hΦ : IsInjRadius Φ inj C₀)
    (K : ℝ) (hK : 0 < K) (v : Euc d) (L : ℝ) (hL : 0 < L) :
    ∃ D ε : ℝ, 0 < D ∧ 0 < ε ∧
      ∀ r : ℝ, 0 < r → r ≤ ε →
        ∀ T : Euc m → Euc m,
          (∀ z ∈ M, T z ∈ M) →
          (∀ z ∈ M, ‖T z - z - Φ.F z (r • v)‖ ≤ K * ‖r • v‖ ^ 2) →
          ∀ z ∈ M, 8 * ‖v‖ * r < Metric.infDist z Φ.atlas.seam →
            ∀ x ∈ M,
              geodesicDist M z x ≠ ⊤ →
              (geodesicDist M z x).toReal < inj →
              ‖r⁻¹ • Φ.logCoord z x‖ ≤ L →
              geodesicDist M (T z) x ≠ ⊤ ∧
                (geodesicDist M (T z) x).toReal < inj ∧
                ‖r⁻¹ • Φ.logCoord (T z) x - (r⁻¹ • Φ.logCoord z x - v)‖ ≤ D * r := by
  have hinj := hΦ.inj_pos
  have hC₀ := hΦ.C_pos
  have hCΦ := Φ.C_pos
  have hcr := Φ.atlas.crossRadius_pos
  set V := ‖v‖ with hV
  have hV0 : 0 ≤ V := norm_nonneg v
  set q := L + 2 * V with hq
  have hq0 : 0 < q := by positivity
  set E := 1 + K * V + 2 * V / Φ.atlas.crossRadius + 4 * q / inj + q + C₀ * q with hE
  have hE0 : 0 < E := by positivity
  refine ⟨2 * C₀ * q ^ 2 + 2 * V * q * Φ.C + K * V ^ 2 + 1, 1 / E, by positivity, by positivity,
    fun r hr hrE T hTM hTe z hz hfar x hx ht hlt hbx => ?_⟩
  have hrE1 : r * E ≤ 1 := by rwa [le_div_iff₀ hE0] at hrE
  obtain ⟨s1, s2, s3, s4, s5⟩ := scale_bounds hK.le hV0 hcr hq0.le hinj hC₀.le hr.le hrE1
  have hrv : ‖r • v‖ = r * V := by rw [norm_smul, Real.norm_of_nonneg hr.le]
  have he := hTe z hz
  rw [hrv] at he
  set z' := T z with hz'
  have hzM' : z' ∈ M := hTM z hz
  have hmove : ‖z' - z‖ ≤ 2 * V * r := by
    have h1 := norm_add_le (z' - z - Φ.F z (r • v)) (Φ.F z (r • v))
    rw [sub_add_cancel, LinearIsometry.norm_map, hrv] at h1
    have h2 : K * (r * V) ^ 2 ≤ r * V := by
      calc K * (r * V) ^ 2 = (r * (K * V)) * (r * V) := by ring
        _ ≤ 1 * (r * V) := by gcongr
        _ = r * V := one_mul _
    linarith
  -- both points lie in the same piece
  obtain ⟨k, hk⟩ : ∃ k, z ∈ Φ.atlas.piece k := by
    rw [← Φ.atlas.piece_cover] at hz; exact Set.mem_iUnion.mp hz
  obtain ⟨j, hj⟩ : ∃ j, z' ∈ Φ.atlas.piece j := by
    rw [← Φ.atlas.piece_cover] at hzM'; exact Set.mem_iUnion.mp hzM'
  have hjk : j = k := by
    by_contra h
    have h1 := Φ.atlas.cross_piece_hits_seam k j (Ne.symm h) z hk z' hj
      (by rw [norm_sub_rev]; exact hmove.trans s2)
    rw [norm_sub_rev] at h1
    have h2 : 0 ≤ V * r := by positivity
    linarith
  rw [hjk] at hj
  -- distances
  have hlog := hΦ.norm_logCoord z hz x hx ht hlt.le
  rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hr).le, hlog, inv_mul_le_iff₀ hr] at hbx
  have hzx : ‖z - x‖ ≤ L * r := by
    have h1 : ‖z - x‖ ≤ (geodesicDist M z x).toReal :=
      (ENNReal.ofReal_le_iff_le_toReal ht).mp (ofReal_norm_sub_le_geodesicDist z x)
    linarith
  have hzxq : ‖z - x‖ ≤ q * r := hzx.trans (by rw [hq]; gcongr; linarith)
  have hzx' : ‖z' - x‖ ≤ q * r := by
    have h1 := norm_sub_le_norm_sub_add_norm_sub z' z x
    calc ‖z' - x‖ ≤ 2 * V * r + L * r := by linarith
      _ = q * r := by rw [hq]; ring
  obtain ⟨ht', hle'⟩ := hΦ.chord_to_geod z' hzM' x hx (by linarith)
  have hsmall : C₀ * ‖z' - x‖ ^ 2 ≤ 1 := by
    calc C₀ * ‖z' - x‖ ^ 2 ≤ C₀ * (q * r) ^ 2 := by gcongr
      _ = (C₀ * (q * r)) * (q * r) := by ring
      _ ≤ 1 * 1 := by gcongr
      _ = 1 := one_mul 1
  have hlt' : (geodesicDist M z' x).toReal < inj := by
    have h1 : ‖z' - x‖ * (1 + C₀ * ‖z' - x‖ ^ 2) ≤ (q * r) * (1 + 1) := by gcongr
    have h2 : 0 < q * r := by positivity
    linarith
  refine ⟨ht', hlt', ?_⟩
  have hcube : ∀ {t : ℝ}, 0 ≤ t → t ≤ q * r → C₀ * t ^ 3 ≤ C₀ * (q * r) ^ 2 := by
    intro t ht0 ht1
    have h4 : t ^ 3 ≤ (q * r) ^ 3 := by gcongr
    have h5 : (q * r) ^ 3 ≤ (q * r) ^ 2 := by nlinarith [sq_nonneg (q * r)]
    exact mul_le_mul_of_nonneg_left (h4.trans h5) hC₀.le
  have e1 := (hΦ.logCoord_sub z' hzM' x hx ht' hlt'.le).trans (hcube (norm_nonneg _) hzx')
  have e2 := (hΦ.logCoord_sub z hz x hx ht hlt.le).trans (hcube (norm_nonneg _) hzxq)
  have e3 : ‖Φ.coord z' (x - z') - Φ.coord z (x - z')‖ ≤ Φ.C * (2 * V * r) * (q * r) := by
    refine (coord_sub_coord_le Φ hj hk _).trans ?_
    rw [norm_sub_rev x z']
    gcongr
  have e4 : ‖Φ.coord z (z' - z) - r • v‖ ≤ K * (r * V) ^ 2 := by
    have h1 : Φ.coord z (z' - z) - r • v = Φ.coord z (z' - z - Φ.F z (r • v)) := by
      rw [Φ.coord_sub z (z' - z) (Φ.F z (r • v)), Φ.coord_F]
    rw [h1]
    exact (Φ.norm_coord_le z _).trans he
  have hbound : ‖Φ.logCoord z' x - (Φ.logCoord z x - r • v)‖ ≤
      (2 * C₀ * q ^ 2 + 2 * V * q * Φ.C + K * V ^ 2) * r ^ 2 :=
    (logCoord_shift_le Φ e1 e2 e3 e4).trans (le_of_eq (by ring))
  have hscale : r⁻¹ • Φ.logCoord z' x - (r⁻¹ • Φ.logCoord z x - v) =
      r⁻¹ • (Φ.logCoord z' x - (Φ.logCoord z x - r • v)) := by
    rw [smul_sub, smul_sub, inv_smul_smul₀ hr.ne']
  rw [hscale, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hr).le, inv_mul_le_iff₀ hr]
  refine hbound.trans ?_
  have hsum : r * ((2 * C₀ * q ^ 2 + 2 * V * q * Φ.C + K * V ^ 2 + 1) * r) =
      (2 * C₀ * q ^ 2 + 2 * V * q * Φ.C + K * V ^ 2) * r ^ 2 + r ^ 2 := by ring
  rw [hsum]
  exact le_add_of_nonneg_right (sq_nonneg r)

theorem FrameField.shift_invariance {d m : ℕ} (hd : 1 ≤ d) {M : Set (Euc m)} (hM : IsCompact M)
    (hfin : IsFiniteMeasure (surfaceMeasure d M)) {𝔾 : GraphSystem d M} (Φ : FrameField 𝔾) {inj C₀ : ℝ}
    (hΦ : IsInjRadius Φ inj C₀) {A : ℝ} (hA : 0 < A) (v : Euc d) (L : ℝ) (hL : 0 < L) :
    ∃ (C : ℝ) (N₀ : ℕ), 0 < C ∧
      ∀ (N : ℕ), N₀ ≤ N →
        ∃ (T : Euc m → Euc m) (bad : Set (Euc m)),
          Measurable T ∧ MeasurableSet bad ∧
          (surfaceMeasure d M bad).toReal ≤ C / microScale A d N ∧
          (∀ z ∈ M \ bad, T z ∈ M) ∧
          (∀ g : Euc m → ℝ, Measurable g → ∀ B : ℝ, 0 ≤ B → (∀ z ∈ M, |g z| ≤ B) →
            |(∫ z, g (T z) ∂surfaceMeasure d M) - ∫ z, g z ∂surfaceMeasure d M| ≤
              (C / microScale A d N) * B) ∧
          (∀ z ∈ M \ bad, ∀ x ∈ M,
            geodesicDist M z x ≠ ⊤ → (geodesicDist M z x).toReal < inj →
            ‖microScale A d N • Φ.logCoord z x‖ ≤ L →
            geodesicDist M (T z) x ≠ ⊤ ∧ (geodesicDist M (T z) x).toReal < inj ∧
            ‖microScale A d N • Φ.logCoord (T z) x - (microScale A d N • Φ.logCoord z x - v)‖ ≤
              C / microScale A d N) := by
  by_cases hv : v = 0
  · subst v
    refine ⟨1, 0, by norm_num, ?_⟩
    intro N hN
    have hscale : 0 ≤ microScale A d N := by
      unfold microScale
      positivity
    have hcoef : 0 ≤ (1 : ℝ) / microScale A d N :=
      div_nonneg zero_le_one hscale
    refine ⟨id, ∅, measurable_id, MeasurableSet.empty, ?_, ?_, ?_, ?_⟩
    · simpa only [measure_empty, ENNReal.toReal_zero] using hcoef
    · intro z hz
      exact hz.1
    · intro g hg B hB hgB
      simpa only [id_eq, sub_self, abs_zero] using mul_nonneg hcoef hB
    · intro z hz x hx hfinite hdist hnorm
      refine ⟨hfinite, hdist, ?_⟩
      simpa only [id_eq, sub_zero, sub_self, norm_zero] using hcoef
  · have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    obtain ⟨K, δ, hK, hδ, hstep⟩ := Φ.exists_step_integral hM hfin
    obtain ⟨D, ε, hD, hε, hgeom⟩ :=
      step_logCoord_estimate Φ hΦ K hK v L hL
    let C : ℝ := K * ‖v‖ + Φ.atlas.seamConst * (8 * ‖v‖) + D
    have hKN : 0 ≤ K * ‖v‖ :=
      mul_nonneg hK.le (norm_nonneg v)
    have hSN : 0 ≤ Φ.atlas.seamConst * (8 * ‖v‖) :=
      mul_nonneg Φ.atlas.seamConst_pos.le (by positivity)
    have hC : 0 < C := by
      dsimp [C]
      linarith
    have hCK : K * ‖v‖ ≤ C := by
      dsimp [C]
      linarith
    have hCS : Φ.atlas.seamConst * (8 * ‖v‖) ≤ C := by
      dsimp [C]
      linarith
    have hCD : D ≤ C := by
      dsimp [C]
      linarith
    obtain ⟨N₀, hN₀⟩ :=
      exists_le_microScale hA hd (max (1 : ℝ) (max (1 / ε) (‖v‖ / δ)))
    refine ⟨C, N₀, hC, ?_⟩
    intro N hN
    let R : ℝ := microScale A d N
    have hRbound : max (1 : ℝ) (max (1 / ε) (‖v‖ / δ)) ≤ R :=
      hN₀ N hN
    have hRone : (1 : ℝ) ≤ R :=
      le_trans (le_max_left _ _) hRbound
    have hRlarge : max (1 / ε) (‖v‖ / δ) ≤ R :=
      le_trans (le_max_right _ _) hRbound
    have hRε : 1 / ε ≤ R :=
      le_trans (le_max_left _ _) hRlarge
    have hRδ : ‖v‖ / δ ≤ R :=
      le_trans (le_max_right _ _) hRlarge
    have hR : 0 < R := lt_of_lt_of_le zero_lt_one hRone
    let r : ℝ := 1 / R
    have hr : 0 < r := one_div_pos.mpr hR
    have hrε : r ≤ ε := by
      change 1 / R ≤ ε
      apply (div_le_iff₀ hR).mpr
      have h := (div_le_iff₀ hε).mp hRε
      nlinarith only [h]
    have hrvnorm : ‖r • v‖ = r * ‖v‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    have hsmall : ‖r • v‖ ≤ δ := by
      rw [hrvnorm]
      have h : ‖v‖ ≤ R * δ := (div_le_iff₀ hδ).mp hRδ
      have h' : ‖v‖ / R ≤ δ := (div_le_iff₀ hR).mpr (by
        nlinarith only [h])
      simpa only [r, div_eq_mul_inv, one_mul, mul_comm] using h'
    have hrinv : r⁻¹ = R := by
      simp [r]
    obtain ⟨T, hTm, hTmem, hTerror, hTint⟩ := hstep (r • v) hsmall
    let bad : Set (Euc m) :=
      {z ∈ M | Metric.infDist z Φ.atlas.seam ≤ 8 * ‖v‖ * r}
    have hinf : Continuous (fun z : Euc m => Metric.infDist z Φ.atlas.seam) :=
      Metric.continuous_infDist_pt Φ.atlas.seam
    have hbad : MeasurableSet bad := by
      change MeasurableSet
        (M ∩ {z : Euc m | Metric.infDist z Φ.atlas.seam ≤ 8 * ‖v‖ * r})
      exact hM.isClosed.measurableSet.inter
        (isClosed_le hinf continuous_const).measurableSet
    refine ⟨T, bad, hTm, hbad, ?_, ?_, ?_, ?_⟩
    · change (surfaceMeasure d M bad).toReal ≤ C / R
      calc
        (surfaceMeasure d M bad).toReal
            ≤ Φ.atlas.seamConst * (8 * ‖v‖ * r) := by
              simpa only [bad] using
                Φ.atlas.seam_tubular_bound (8 * ‖v‖ * r) (by positivity)
        _ = (Φ.atlas.seamConst * (8 * ‖v‖)) * r := by ring
        _ ≤ C * r := mul_le_mul_of_nonneg_right hCS hr.le
        _ = C / R := by
          dsimp [r]
          ring
    · intro z hz
      exact hTmem z hz.1
    · intro g hg B hB hgB
      change
        |(∫ z, g (T z) ∂surfaceMeasure d M) - ∫ z, g z ∂surfaceMeasure d M| ≤
          (C / R) * B
      calc
        |(∫ z, g (T z) ∂surfaceMeasure d M) - ∫ z, g z ∂surfaceMeasure d M|
            ≤ K * ‖r • v‖ * B := hTint g hg B hB hgB
        _ = (K * ‖v‖) * r * B := by
          rw [hrvnorm]
          ring
        _ ≤ (C * r) * B :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hCK hr.le) hB
        _ = (C / R) * B := by
          dsimp [r]
          ring
    · intro z hz x hx hfinite hdist hnorm
      have hfar : 8 * ‖v‖ * r < Metric.infDist z Φ.atlas.seam := by
        apply lt_of_not_ge
        intro hs
        exact hz.2 ⟨hz.1, hs⟩
      have hnorm' : ‖r⁻¹ • Φ.logCoord z x‖ ≤ L := by
        simpa only [hrinv] using hnorm
      obtain ⟨hfinite', hdist', herr⟩ :=
        hgeom r hr hrε T hTmem hTerror z hz.1 hfar x hx hfinite hdist hnorm'
      refine ⟨hfinite', hdist', ?_⟩
      change
        ‖R • Φ.logCoord (T z) x - (R • Φ.logCoord z x - v)‖ ≤ C / R
      calc
        ‖R • Φ.logCoord (T z) x - (R • Φ.logCoord z x - v)‖
            ≤ D * r := by
              simpa only [hrinv] using herr
        _ ≤ C * r := mul_le_mul_of_nonneg_right hCD hr.le
        _ = C / R := by
          dsimp [r]
          ring

end SphericalCrystallization
