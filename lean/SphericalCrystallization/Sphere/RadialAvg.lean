-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SphericalCrystallization.Sphere.Defs
import SphericalCrystallization.Sphere.Local
import SphericalCrystallization.Sphere.Scale
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Averages of radial functions in normal coordinates -/

public section

namespace SphericalCrystallization

open scoped Topology ENNReal Pointwise
open MeasureTheory Filter

private theorem exists_support_radius {d : ℕ} {f : Euc d → ℝ} (hfc : HasCompactSupport f) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ u, L ≤ ‖u‖ → f u = 0 := by
  obtain ⟨L₀, hL₀⟩ := hfc.isCompact.isBounded.subset_closedBall (0 : Euc d)
  refine ⟨max L₀ 0 + 1, by linarith [le_max_right L₀ 0], fun u hu => ?_⟩
  by_contra h
  have h1 := mem_closedBall_zero_iff.mp (hL₀ (subset_tsupport f h))
  linarith [le_max_left L₀ 0]

private theorem exists_radial_modulus {d : ℕ} (hd : 1 ≤ d) {f : Euc d → ℝ} (hf : Continuous f)
    (hfc : HasCompactSupport f) (hrad : ∀ u v : Euc d, ‖u‖ = ‖v‖ → f u = f v) {κ : ℝ} (hκ : 0 < κ) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ u v : Euc d, |‖u‖ - ‖v‖| < τ → |f u - f v| ≤ κ := by
  obtain ⟨τ, hτ, h⟩ := Metric.uniformContinuous_iff.mp (hfc.uniformContinuous_of_continuous hf) κ hκ
  refine ⟨τ, hτ, fun u v huv => ?_⟩
  let e : Euc d := EuclideanSpace.single ⟨0, hd⟩ 1
  have he : ‖e‖ = 1 := by simp [e]
  have hn : ∀ u : Euc d, ‖u‖ = ‖(‖u‖ • e)‖ := fun u => by rw [norm_smul, he, mul_one, norm_norm]
  rw [hrad u _ (hn u), hrad v _ (hn v), ← Real.dist_eq]
  refine (h ?_).le
  rw [dist_eq_norm, ← sub_smul, norm_smul, he, mul_one, Real.norm_eq_abs]
  exact huv

/-- The rescaled radii `R j` and `R t` are close if `r` is close to `t` and `j` is close to `r`. -/
private theorem abs_radii_sub_lt {R L τ η C t r j : ℝ} (ht : 0 ≤ t) (hr : 0 ≤ r) (hL : 1 ≤ L) (hR : 1 ≤ R)
    (hτ : 0 < τ) (hη1 : η ≤ 1 / 4) (hη2 : 2 * L * η ≤ τ / 4) (hC : 64 * |C| * L ^ 3 ≤ R * τ) (hRt : R * t < 2 * L)
    (h1 : (1 - η) * t ≤ r) (h2 : r ≤ (1 + η) * t) (h3 : r ≤ j) (h4 : j ≤ r * (1 + C * r ^ 2)) :
    |R * j - R * t| < τ := by
  have hR0 : 0 < R := by linarith
  have hC0 := abs_nonneg C
  have h5 : R * r ≤ 5 / 2 * L := by
    have h6 : R * r ≤ R * ((1 + η) * t) := by gcongr
    have h7 : 0 ≤ R * t := by positivity
    nlinarith
  have h8 : j ≤ r + |C| * r ^ 3 := by
    have : C * r ^ 3 ≤ |C| * r ^ 3 := by gcongr; exact le_abs_self C
    nlinarith
  have hηt : η * (R * t) ≤ τ / 4 := by
    rcases le_or_gt 0 η with h | h
    · nlinarith
    · nlinarith [mul_nonneg hR0.le ht]
  have h9 : R * (|C| * r ^ 3) ≤ τ / 4 := by
    have h10 : (R * r) ^ 3 ≤ (5 / 2 * L) ^ 3 := by gcongr
    have h11 : |C| * (R * r) ^ 3 ≤ |C| * (5 / 2 * L) ^ 3 := by gcongr
    have h12 : |C| * (5 / 2 * L) ^ 3 ≤ R * τ / 4 := by
      have : |C| * (5 / 2 * L) ^ 3 = 125 / 8 * (|C| * L ^ 3) := by ring
      have h0 : 0 ≤ |C| * L ^ 3 := by positivity
      rw [this]; linarith
    have h13 : R * (R * (|C| * r ^ 3)) ≤ |C| * (R * r) ^ 3 := by
      have e : |C| * (R * r) ^ 3 = R * (R * (R * (|C| * r ^ 3))) := by ring
      rw [e]
      have h14 : 0 ≤ R * (R * (|C| * r ^ 3)) := by positivity
      calc R * (R * (|C| * r ^ 3)) = 1 * (R * (R * (|C| * r ^ 3))) := (one_mul _).symm
        _ ≤ R * (R * (R * (|C| * r ^ 3))) := by gcongr
    refine le_of_mul_le_mul_left ?_ hR0
    linarith
  have h15 : R * j ≤ R * r + R * (|C| * r ^ 3) := by rw [← mul_add]; gcongr
  have h16 : R * r ≤ R * t + η * (R * t) := by
    calc R * r ≤ R * ((1 + η) * t) := by gcongr
      _ = _ := by ring
  have h17 : R * t - η * (R * t) ≤ R * r := by
    calc _ = R * ((1 - η) * t) := by ring
      _ ≤ _ := by gcongr
  have h18 : R * r ≤ R * j := by gcongr
  rw [abs_lt]
  constructor <;> linarith

/-- The comparison in one chart. -/
private theorem abs_radial_sub_le {d m : ℕ} {S : Set (Euc m)} {μ : Measure (Euc m)} {x : Euc m} {a η : ℝ}
    {ψ : Euc d → Euc m} (hψ : IsVolChart S μ x a η ψ) (hη : η ≤ 1 / 4) {f : Euc d → ℝ}
    (hf : Continuous f) {M : ℝ} (hM : ∀ u, ‖f u‖ ≤ M) {L : ℝ} (hL1 : 1 ≤ L)
    (hL : ∀ u, L ≤ ‖u‖ → f u = 0) {R κ : ℝ} (hR : 0 < R) (hRa : 6 * L ≤ R * a) {G : Set (Euc m)}
    (hG : MeasurableSet G) {J : Euc m → Euc d} (hJ : Measurable J)
    (hlow : ∀ z ∈ G, z ∈ S ∧ ‖z - x‖ ≤ ‖J z‖)
    (hnear : ∀ z ∈ S, R * ‖z - x‖ < 3 * L → z ∈ G)
    (hclose : ∀ z ∈ S, ∀ w : Euc d, R * ‖w‖ < 2 * L →
      ((1 - η) * ‖w‖ ≤ ‖z - x‖ ∧ ‖z - x‖ ≤ (1 + η) * ‖w‖) → R * ‖z - x‖ < 3 * L →
        |f (R • J z) - f (R • w)| ≤ κ) :
    |R ^ d * (∫ z in G, f (R • J z) ∂μ) - ∫ u : Euc d, f u| ≤
      κ * (volume (Metric.ball (0 : Euc d) (2 * L))).toReal := by
  have ha : 0 < a := by
    by_contra h
    nlinarith [mul_nonneg hR.le (neg_nonneg.mpr (not_lt.mp h))]
  set B := Metric.ball (0 : Euc d) (R⁻¹ * (2 * L)) with hB
  have hmemB : ∀ w : Euc d, w ∈ B ↔ R * ‖w‖ < 2 * L := by
    intro w
    rw [hB, mem_ball_zero_iff, inv_mul_eq_div, lt_div_iff₀ hR, mul_comm]
  have hBa : B ⊆ Metric.ball 0 a := by
    intro w hw
    rw [mem_ball_zero_iff]
    refine lt_of_mul_lt_mul_left ?_ hR.le
    linarith [(hmemB w).mp hw]
  have hBm : MeasurableSet B := measurableSet_ball
  have hw : ∀ w ∈ B, ψ w ∈ S ∧ ((1 - η) * ‖w‖ ≤ ‖ψ w - x‖ ∧ ‖ψ w - x‖ ≤ (1 + η) * ‖w‖) ∧
      R * ‖ψ w - x‖ < 3 * L := by
    intro w hwB
    have h1 := hψ.lower w (hBa hwB) 0 (Metric.mem_ball_self ha)
    have h2 := hψ.upper w (hBa hwB) 0 (Metric.mem_ball_self ha)
    rw [hψ.map_zero, sub_zero] at h1 h2
    refine ⟨hψ.mem w (hBa hwB), ⟨h1, h2⟩, ?_⟩
    have h3 := (hmemB w).mp hwB
    have h4 : R * ‖ψ w - x‖ ≤ R * ((1 + η) * ‖w‖) := by gcongr
    have h5 : R * ((1 + η) * ‖w‖) ≤ 5 / 4 * (R * ‖w‖) := by
      nlinarith [mul_nonneg hR.le (norm_nonneg w)]
    linarith
  have hsub : ψ '' B ⊆ G := by
    rintro _ ⟨w, hwB, rfl⟩
    obtain ⟨h1, -, h2⟩ := hw w hwB
    exact hnear _ h1 h2
  -- only the image of `B` contributes to the integral
  have e1 : ∫ z in G, f (R • J z) ∂μ = ∫ z in ψ '' B, f (R • J z) ∂μ := by
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hG hsub fun z hz => ?_
    by_contra hne
    have h1 : R * ‖J z‖ < L := by
      by_contra hle
      refine hne (hL _ ?_)
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR]
      exact not_lt.mp hle
    obtain ⟨hzS, hzJ⟩ := hlow z hz.1
    have h2 : R * ‖z - x‖ < L := lt_of_le_of_lt (by gcongr) h1
    have h3 : ‖z - x‖ < a / 2 := lt_of_mul_lt_mul_left (by linarith : R * ‖z - x‖ < R * (a / 2)) hR.le
    obtain ⟨w, hwa, rfl⟩ := hψ.surj z hzS h3
    have h4 := hψ.lower w hwa 0 (Metric.mem_ball_self ha)
    rw [hψ.map_zero, sub_zero] at h4
    refine hz.2 ⟨w, (hmemB w).mpr ?_, rfl⟩
    have h5 : 3 / 4 * ‖w‖ ≤ ‖ψ w - x‖ := le_trans (by gcongr; linarith) h4
    have h6 : R * (3 / 4 * ‖w‖) ≤ R * ‖ψ w - x‖ := by gcongr
    linarith
  have e2 : ∫ z in ψ '' B, f (R • J z) ∂μ = ∫ w in B, f (R • J (ψ w)) :=
    hψ.setIntegral_image (by linarith) hBm hBa fun z => f (R • J z)
  have e3 : ∫ u : Euc d, f u = R ^ d * ∫ w in B, f (R • w) := by
    have h1 := Measure.setIntegral_comp_smul_of_pos (volume : Measure (Euc d)) f B hR
    have h2 : R • B = Metric.ball (0 : Euc d) (2 * L) := by
      rw [hB, smul_ball hR.ne', smul_zero, Real.norm_eq_abs, abs_of_pos hR, ← mul_assoc,
        mul_inv_cancel₀ hR.ne', one_mul]
    have h3 : ∫ u in Metric.ball (0 : Euc d) (2 * L), f u = ∫ u, f u := by
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu => hL u ?_
      rw [mem_ball_zero_iff, not_lt] at hu
      linarith
    rw [h1, h2, h3, finrank_euclideanSpace_fin, smul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ (pow_pos hR d).ne', one_mul]
  have hfinB : volume B ≠ ⊤ := measure_ball_lt_top.ne
  have hfin : IsFiniteMeasure ((volume : Measure (Euc d)).restrict B) := ⟨by
    rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have hψm : AEMeasurable ψ (volume.restrict B) :=
    ((hψ.continuousOn.mono hBa).aestronglyMeasurable hBm).aemeasurable
  have i1 : IntegrableOn (fun w => f (R • J (ψ w))) B := by
    refine Integrable.of_bound (AEMeasurable.aestronglyMeasurable ?_) M (ae_of_all _ fun w => hM _)
    exact hf.measurable.comp_aemeasurable ((hJ.comp_aemeasurable hψm).const_smul R)
  have i2 : IntegrableOn (fun w : Euc d => f (R • w)) B :=
    Integrable.of_bound (hf.comp (continuous_const_smul R)).aestronglyMeasurable M (ae_of_all _ fun w => hM _)
  have hbound : ‖∫ w in B, (f (R • J (ψ w)) - f (R • w))‖ ≤ κ * volume.real B := by
    refine norm_setIntegral_le_of_norm_le_const hfinB.lt_top fun w hwB => ?_
    obtain ⟨h1, h2, h3⟩ := hw w hwB
    exact hclose _ h1 w ((hmemB w).mp hwB) h2 h3
  have hvol : R ^ d * volume.real B = (volume (Metric.ball (0 : Euc d) (2 * L))).toReal := by
    have h1 : volume B = ENNReal.ofReal (R⁻¹ ^ d) * volume (Metric.ball (0 : Euc d) (2 * L)) := by
      have h2 := Measure.addHaar_ball_mul_of_pos (volume : Measure (Euc d)) (0 : Euc d) (inv_pos.mpr hR)
        (2 * L)
      rwa [finrank_euclideanSpace_fin] at h2
    rw [measureReal_def, h1, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ← mul_assoc,
      ← mul_pow, mul_inv_cancel₀ hR.ne', one_pow, one_mul]
  rw [e1, e2, e3, ← mul_sub, ← integral_sub i1 i2, abs_mul, abs_of_pos (pow_pos hR d), ← hvol]
  calc R ^ d * |∫ w in B, (f (R • J (ψ w)) - f (R • w))| ≤ R ^ d * (κ * volume.real B) := by
        gcongr
        exact hbound
    _ = _ := by ring

/-- `J z x` are coordinates of `x` seen from `z` whose length agrees with the distance to third order, and
`G x` is the set of points `z` where they are used. Rescaled averages of a radial function converge to its
integral over `ℝ^d`, uniformly in the center `x`. -/
theorem HasVolCharts.tendsto_radial_avg {d m : ℕ} (hd : 1 ≤ d) {S : Set (Euc m)}
    {μ : Measure (Euc m)} [IsFiniteMeasure μ] (hc : HasVolCharts d S μ) {A : ℝ} (hA : 0 < A)
    (J : Euc m → Euc m → Euc d) (G : Euc m → Set (Euc m))
    (hGS : ∀ x ∈ S, G x ⊆ S) (hGm : ∀ x ∈ S, MeasurableSet (G x))
    (hJm : ∀ x ∈ S, Measurable fun z => J z x)
    (hlow : ∀ x ∈ S, ∀ z ∈ G x, ‖z - x‖ ≤ ‖J z x‖)
    {ρ C : ℝ} (hρ : 0 < ρ)
    (hnear : ∀ x ∈ S, ∀ z ∈ S, ‖z - x‖ < ρ →
      z ∈ G x ∧ ‖J z x‖ ≤ ‖z - x‖ * (1 + C * ‖z - x‖ ^ 2))
    (f : Euc d → ℝ) (hf : Continuous f) (hfc : HasCompactSupport f)
    (hrad : ∀ u v : Euc d, ‖u‖ = ‖v‖ → f u = f v) :
    Tendsto (fun N : ℕ =>
      sSup {e : ℝ | ∃ x ∈ S,
        e = |((N : ℝ) / A) * (∫ z in G x, f (microScale A d N • J z x) ∂μ) - ∫ u : Euc d, f u|})
      atTop (𝓝 0) := by
  obtain ⟨L, hL1, hL⟩ := exists_support_radius hfc
  obtain ⟨M, hM⟩ := hfc.exists_bound_of_continuous hf
  set W := (volume (Metric.ball (0 : Euc d) (2 * L))).toReal with hW
  have hW0 : 0 ≤ W := ENNReal.toReal_nonneg
  refine Metric.tendsto_atTop.mpr fun ε hε => ?_
  set κ := ε / (2 * (W + 1)) with hκ
  have hκ0 : 0 < κ := by positivity
  have hκW : κ * W ≤ ε / 2 := by
    rw [hκ, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
    nlinarith
  obtain ⟨τ, hτ, hmod⟩ := exists_radial_modulus hd hf hfc hrad hκ0
  set η := min (1 / 4) (τ / (8 * L)) with hη
  have hη0 : 0 < η := by positivity
  have hη1 : η ≤ 1 / 4 := min_le_left _ _
  have hη2 : 2 * L * η ≤ τ / 4 := by
    have h1 : η ≤ τ / (8 * L) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  obtain ⟨a, ha, hch⟩ := hc η hη0
  obtain ⟨N₀, hN₀⟩ := exists_le_microScale hA hd (3 * L / ρ + 6 * L / a + 64 * |C| * L ^ 3 / τ + 1)
  refine ⟨N₀, fun N hN => ?_⟩
  set R := microScale A d N with hR
  have hRl := hN₀ N hN
  have q1 : 0 ≤ 3 * L / ρ := by positivity
  have q2 : 0 ≤ 6 * L / a := by positivity
  have q3 : 0 ≤ 64 * |C| * L ^ 3 / τ := by positivity
  have hR1 : 1 ≤ R := by linarith
  have hR0 : 0 < R := by linarith
  have hRρ : 3 * L ≤ R * ρ := (div_le_iff₀ hρ).mp (by linarith)
  have hRa : 6 * L ≤ R * a := (div_le_iff₀ ha).mp (by linarith)
  have hRτ : 64 * |C| * L ^ 3 ≤ R * τ := (div_le_iff₀ hτ).mp (by linarith)
  have hle : ∀ e ∈ {e : ℝ | ∃ x ∈ S,
      e = |((N : ℝ) / A) * (∫ z in G x, f (R • J z x) ∂μ) - ∫ u : Euc d, f u|}, e ≤ ε / 2 := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨ψ, hψ⟩ := hch x hx
    refine le_trans ?_ hκW
    rw [← microScale_pow hA hd N, ← hR]
    refine abs_radial_sub_le hψ hη1 hf hM hL1 hL hR0 (by linarith) (hGm x hx) (hJm x hx) ?_ ?_ ?_
    · exact fun z hz => ⟨hGS x hx hz, hlow x hx z hz⟩
    · intro z hz hzx
      refine (hnear x hx z hz ?_).1
      have h1 : R * ‖z - x‖ < R * ρ := by linarith
      exact lt_of_mul_lt_mul_left h1 hR0.le
    · intro z hz w hw hzw hzx
      -- the length of `J z x` is close to the length of `w`
      have h1 : ‖z - x‖ < ρ := lt_of_mul_lt_mul_left (by linarith : R * ‖z - x‖ < R * ρ) hR0.le
      obtain ⟨hzG, hup⟩ := hnear x hx z hz h1
      refine hmod _ _ ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hR0]
      exact abs_radii_sub_lt (norm_nonneg _) (norm_nonneg _) hL1 hR1 hτ hη1 hη2 hRτ hw hzw.1 hzw.2
        (hlow x hx z hzG) hup
  have h1 : sSup {e : ℝ | ∃ x ∈ S,
      e = |((N : ℝ) / A) * (∫ z in G x, f (R • J z x) ∂μ) - ∫ u : Euc d, f u|} ≤ ε / 2 :=
    Real.sSup_le hle (by positivity)
  have h2 : 0 ≤ sSup {e : ℝ | ∃ x ∈ S,
      e = |((N : ℝ) / A) * (∫ z in G x, f (R • J z x) ∂μ) - ∫ u : Euc d, f u|} :=
    Real.sSup_nonneg fun e ⟨_, _, he⟩ => he ▸ abs_nonneg _
  rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg h2]
  linarith

end SphericalCrystallization
