-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SphericalCrystallization.Manifold.Coordinates
public import SphericalCrystallization.Manifold.Tangent
import Mathlib.Geometry.Euclidean.Volume.Measure
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

/-! # Short steps on a submanifold -/

public section

namespace SphericalCrystallization

open scoped Topology ENNReal ContDiff
open MeasureTheory Filter

namespace FrameField

variable {d m : ℕ} {M : Set (Euc m)} {𝔾 : GraphSystem d M}

private theorem mem_of_mem_piece (Φ : FrameField 𝔾)
    {k : Fin Φ.atlas.numCharts} {z : Euc m} (hz : z ∈ Φ.atlas.piece k) :
    z ∈ M := by
  rw [← Φ.atlas.piece_cover]
  exact Set.mem_iUnion.mpr ⟨k, hz⟩

/-- The graph coordinates at a piece's center reconstruct every point of that piece. -/
private theorem graph_coord_eq_on_piece (Φ : FrameField 𝔾)
    {k : Fin Φ.atlas.numCharts} {z : Euc m} (hz : z ∈ Φ.atlas.piece k) :
    𝔾.G (Φ.center k) (𝔾.coord (Φ.center k) (z - Φ.center k)) = z := by
  have hzM : z ∈ M := mem_of_mem_piece Φ hz
  have hnear : ‖z - Φ.center k‖ < 𝔾.r := by
    have h := Φ.piece_near k z hz
    linarith [𝔾.r_pos]
  obtain ⟨u, hu, hGu⟩ :=
    (𝔾.spec (Φ.center k) (Φ.center_mem k)).surj z hzM hnear
  have hcoord := 𝔾.coord_G_sub (Φ.center_mem k) hu
  rw [hGu] at hcoord
  rw [hcoord]
  exact hGu

/-- A step expressed in the fixed graph coordinates associated with one atlas piece. -/
private noncomputable def stepOnPiece (Φ : FrameField 𝔾)
    (k : Fin Φ.atlas.numCharts) (v : Euc d) (z : Euc m) : Euc m :=
  𝔾.G (Φ.center k)
    (𝔾.coord (Φ.center k) (z - Φ.center k) +
      𝔾.coord (Φ.center k) (Φ.F z v))

/-- The graph step stays on the manifold and has the required quadratic approximation. -/
private theorem stepOnPiece_spec (Φ : FrameField 𝔾)
    (k : Fin Φ.atlas.numCharts) (v : Euc d) (z : Euc m)
    (hz : z ∈ Φ.atlas.piece k) (hv : ‖v‖ ≤ 𝔾.r / 4) :
    stepOnPiece Φ k v z ∈ M ∧
      ‖stepOnPiece Φ k v z - z - Φ.F z v‖ ≤ 𝔾.K * ‖v‖ ^ 2 := by
  let w : Euc d := 𝔾.coord (Φ.center k) (z - Φ.center k)
  let b : Euc d := 𝔾.coord (Φ.center k) (Φ.F z v)
  have hzM : z ∈ M := mem_of_mem_piece Φ hz
  have hw_norm : ‖w‖ ≤ 𝔾.r / 4 :=
    (𝔾.norm_coord_le (Φ.center k) (z - Φ.center k)).trans
      (Φ.piece_near k z hz)
  have hb_norm : ‖b‖ ≤ ‖v‖ := by
    calc
      ‖b‖ ≤ ‖Φ.F z v‖ := 𝔾.norm_coord_le (Φ.center k) (Φ.F z v)
      _ = ‖v‖ := (Φ.F z).norm_map v
  have hw : w ∈ Metric.ball (0 : Euc d) 𝔾.r := by
    rw [Metric.mem_ball, dist_zero_right]
    linarith [𝔾.r_pos]
  have hwb : w + b ∈ Metric.ball (0 : Euc d) 𝔾.r := by
    rw [Metric.mem_ball, dist_zero_right]
    have hadd := norm_add_le w b
    linarith [𝔾.r_pos]
  have hrecon : 𝔾.G (Φ.center k) w = z :=
    graph_coord_eq_on_piece Φ hz
  have hderiv :
      fderiv ℝ (𝔾.G (Φ.center k)) w b = Φ.F z v := by
    simpa only [hrecon, Φ.tangent z hzM v] using
      (𝔾.fderiv_coord_ι (Φ.center_mem k) hw
        (𝔾.coord z (Φ.F z v)))
  have hcancel : w + b - w = b := by
    simp
  have htaylor :
      ‖𝔾.G (Φ.center k) (w + b) - z - Φ.F z v‖ ≤ 𝔾.K * ‖b‖ ^ 2 := by
    simpa only [hcancel, hrecon, hderiv] using
      (𝔾.norm_G_sub_le (Φ.center_mem k) hw hwb)
  have hb_sq : ‖b‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    simpa only [pow_two] using
      (mul_le_mul hb_norm hb_norm (norm_nonneg b) (norm_nonneg v))
  change 𝔾.G (Φ.center k) (w + b) ∈ M ∧
    ‖𝔾.G (Φ.center k) (w + b) - z - Φ.F z v‖ ≤ 𝔾.K * ‖v‖ ^ 2
  constructor
  · exact (𝔾.spec (Φ.center k) (Φ.center_mem k)).mem (w + b) hwb
  · exact htaylor.trans
      (mul_le_mul_of_nonneg_left hb_sq (le_of_lt 𝔾.K_pos))

/-- A function that is continuous on each piece of an atlas can be extended to a measurable function. -/
private theorem exists_measurable_of_pieces
    (𝒜 : BiLipschitzAtlas d m M (surfaceMeasure d M) (1 / 4)) (f : Fin 𝒜.numCharts → Euc m → Euc m)
    (hf : ∀ k, ContinuousOn (f k) (𝒜.piece k)) :
    ∃ T : Euc m → Euc m, Measurable T ∧ ∀ k, ∀ z ∈ 𝒜.piece k, T z = f k z := by
  classical
  refine ⟨fun z => ∑ k, (𝒜.piece k).indicator (f k) z, ?_, fun k z hz => ?_⟩
  · refine Finset.measurable_sum _ fun k _ => ?_
    exact (hf k).measurable_piecewise (continuousOn_const (c := (0 : Euc m))) (𝒜.piece_measurable k)
  · simp only
    rw [Finset.sum_eq_single k, Set.indicator_of_mem hz]
    · intro j _ hjk
      exact Set.indicator_of_notMem (fun hj => Set.disjoint_left.mp (𝒜.piece_disjoint hjk) hj hz) _
    · intro h; exact absurd (Finset.mem_univ k) h

/-- A map that does not shrink distances by more than a factor `c` does not shrink the `n`-dimensional
measure by more than `c ^ n`. -/
private theorem hausdorff_le_image {n p : ℕ} {f : Euc p → Euc p} {s : Set (Euc p)} {c : ℝ} (hc : 0 < c)
    (hf : ∀ x ∈ s, ∀ y ∈ s, c * ‖x - y‖ ≤ ‖f x - f y‖) :
    Measure.euclideanHausdorffMeasure n s ≤
      ENNReal.ofReal (c⁻¹ ^ n) * Measure.euclideanHausdorffMeasure n (f '' s) := by
  let K : NNReal := ⟨c⁻¹, by positivity⟩
  have hK : AntilipschitzWith K (fun x : s => f x) := by
    refine AntilipschitzWith.of_le_mul_dist fun x y => ?_
    have h := hf x x.2 y y.2
    rw [Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
    change ‖(x : Euc p) - y‖ ≤ c⁻¹ * ‖f x - f y‖
    rw [inv_mul_eq_div, le_div_iff₀ hc]
    linarith
  have h1 := hK.le_hausdorffMeasure_image (d := (n : ℝ)) (Nat.cast_nonneg n) Set.univ
  have h2 : (fun x : s => f x) '' Set.univ = f '' s := by
    ext y; simp
  have h3 : Measure.hausdorffMeasure (n : ℝ) (Set.univ : Set s) = Measure.hausdorffMeasure (n : ℝ) s := by
    have h4 := (isometry_subtype_coe (s := s)).hausdorffMeasure_image (d := (n : ℝ))
      (Or.inl (Nat.cast_nonneg n)) Set.univ
    rw [← h4, Set.image_univ, Subtype.range_coe]
  rw [h2, h3] at h1
  have h6 : ENNReal.ofReal (c⁻¹ ^ n) = (K : ℝ≥0∞) ^ (n : ℝ) := by
    rw [ENNReal.rpow_natCast, ENNReal.ofReal_pow (by positivity)]
    congr 1
    exact ENNReal.ofReal_eq_coe_nnreal _
  rw [Measure.euclideanHausdorffMeasure_def, Measure.smul_apply, Measure.smul_apply, h6, mul_smul_comm]
  gcongr

private theorem inv_pow_le {n : ℕ} {x : ℝ} (hx : 0 ≤ x) (hx2 : x ≤ 1 / 2) :
    ((1 - x)⁻¹) ^ n ≤ 1 + 3 ^ n * (2 * x) := by
  have h1 : (1 - x)⁻¹ ≤ 1 + 2 * x := by
    rw [inv_le_comm₀ (by linarith) (by linarith), inv_le_iff_one_le_mul₀ (by linarith)]
    nlinarith
  have h2 : ∀ k : ℕ, (1 + 2 * x) ^ k ≤ 1 + 3 ^ k * (2 * x) := fun k => by
    induction k with
    | zero => simp; linarith
    | succ k ih =>
      have h3 : (1 : ℝ) ≤ 3 ^ k := one_le_pow₀ (by norm_num)
      calc (1 + 2 * x) ^ (k + 1) = (1 + 2 * x) ^ k * (1 + 2 * x) := pow_succ _ _
        _ ≤ (1 + 3 ^ k * (2 * x)) * (1 + 2 * x) := by gcongr
        _ = 1 + (2 * x) * (1 + 3 ^ k + 3 ^ k * (2 * x)) := by ring
        _ ≤ 1 + (2 * x) * (3 ^ k + 3 ^ k + 3 ^ k * 1) := by gcongr; linarith
        _ = _ := by ring
  have h4 : 0 ≤ (1 - x)⁻¹ := inv_nonneg.mpr (by linarith)
  exact (pow_le_pow_left₀ h4 h1 n).trans (h2 n)

/-- The displacement of the step is Lipschitz on each piece, with a constant proportional to `‖v‖`. -/
private theorem stepOnPiece_lip (Φ : FrameField 𝔾) (k : Fin Φ.atlas.numCharts) (v : Euc d)
    (hv : ‖v‖ ≤ 𝔾.r / 4) : ∀ z ∈ Φ.atlas.piece k, ∀ z' ∈ Φ.atlas.piece k,
      ‖(stepOnPiece Φ k v z - z) - (stepOnPiece Φ k v z' - z')‖ ≤
        ((1 + 𝔾.K ^ 2 * (𝔾.r / 2) ^ 2) * Φ.C + 𝔾.K) * ‖v‖ * ‖z - z'‖ := by
  intro z hz z' hz'
  have hr := 𝔾.r_pos
  have hK := 𝔾.K_pos
  set a := Φ.center k with ha
  have haM : a ∈ M := Φ.center_mem k
  set w := 𝔾.coord a (z - a) with hw
  set w' := 𝔾.coord a (z' - a) with hw'
  set β := 𝔾.coord a (Φ.F z v) with hβ
  set β' := 𝔾.coord a (Φ.F z' v) with hβ'
  have hwn : ‖w‖ ≤ 𝔾.r / 4 := (𝔾.norm_coord_le a _).trans (Φ.piece_near k z hz)
  have hwn' : ‖w'‖ ≤ 𝔾.r / 4 := (𝔾.norm_coord_le a _).trans (Φ.piece_near k z' hz')
  have hβn : ‖β‖ ≤ 𝔾.r / 4 :=
    ((𝔾.norm_coord_le a _).trans ((Φ.F z).norm_map v).le).trans hv
  have hβv : ‖β'‖ ≤ ‖v‖ := (𝔾.norm_coord_le a _).trans ((Φ.F z').norm_map v).le
  have hβn' : ‖β'‖ ≤ 𝔾.r / 4 := hβv.trans hv
  have hGw : 𝔾.G a w = z := graph_coord_eq_on_piece Φ hz
  have hGw' : 𝔾.G a w' = z' := graph_coord_eq_on_piece Φ hz'
  have hsplit : (stepOnPiece Φ k v z - z) - (stepOnPiece Φ k v z' - z') =
      (𝔾.G a (w + β) - 𝔾.G a (w + β')) +
        ((𝔾.G a (w + β') - 𝔾.G a w) - (𝔾.G a (w' + β') - 𝔾.G a w')) := by
    rw [hGw, hGw']
    change (𝔾.G a (w + β) - z) - (𝔾.G a (w' + β') - z') = _
    abel
  have hww : ‖w - w'‖ ≤ ‖z - z'‖ := by
    rw [hw, hw', ← map_sub, sub_sub_sub_cancel_right]; exact 𝔾.norm_coord_le a _
  have h1 : ‖𝔾.G a (w + β) - 𝔾.G a (w + β')‖ ≤
      (1 + 𝔾.K ^ 2 * (𝔾.r / 2) ^ 2) * (Φ.C * ‖z - z'‖ * ‖v‖) := by
    have h2 := 𝔾.norm_G_sub_G_le haM (by linarith : 𝔾.r / 2 < 𝔾.r)
      ((norm_add_le w β').trans (by linarith)) ((norm_add_le w β).trans (by linarith))
    refine h2.trans ?_
    have h3 : ‖w + β - (w + β')‖ ≤ Φ.C * ‖z - z'‖ * ‖v‖ := by
      rw [add_sub_add_left_eq_sub, hβ, hβ', ← map_sub]
      exact (𝔾.norm_coord_le a _).trans (Φ.lip k z hz z' hz' v)
    gcongr
  have h4 : ‖(𝔾.G a (w + β') - 𝔾.G a w) - (𝔾.G a (w' + β') - 𝔾.G a w')‖ ≤
      𝔾.K * ‖v‖ * ‖w - w'‖ := by
    have hin : ∀ s ∈ Metric.closedBall (0 : Euc d) (𝔾.r / 4), s ∈ Metric.ball (0 : Euc d) 𝔾.r ∧
        s + β' ∈ Metric.ball (0 : Euc d) 𝔾.r := fun s hs => by
      rw [mem_closedBall_zero_iff] at hs
      exact ⟨mem_ball_zero_iff.mpr (by linarith),
        mem_ball_zero_iff.mpr ((norm_add_le _ _).trans_lt (by linarith))⟩
    refine (convex_closedBall (0 : Euc d) (𝔾.r / 4)).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := fun s => 𝔾.G a (s + β') - 𝔾.G a s)
      (f' := fun s => fderiv ℝ (𝔾.G a) (s + β') - fderiv ℝ (𝔾.G a) s) (fun s hs => ?_) (fun s hs => ?_)
      (mem_closedBall_zero_iff.mpr hwn') (mem_closedBall_zero_iff.mpr hwn)
    · obtain ⟨h5, h6⟩ := hin s hs
      have h7 : HasFDerivAt (fun s => 𝔾.G a (s + β')) (fderiv ℝ (𝔾.G a) (s + β')) s :=
        (hasFDerivAt_comp_add_right β').mpr (𝔾.hasFDerivAt haM h6)
      exact (h7.sub (𝔾.hasFDerivAt haM h5)).hasFDerivWithinAt
    · obtain ⟨h5, h6⟩ := hin s hs
      have h7 := (𝔾.spec a haM).fderiv_lip (s + β') h6 s h5
      rw [add_sub_cancel_left] at h7
      exact h7.trans (by gcongr)
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  have h8 : 𝔾.K * ‖v‖ * ‖w - w'‖ ≤ 𝔾.K * ‖v‖ * ‖z - z'‖ := by gcongr
  calc _ ≤ (1 + 𝔾.K ^ 2 * (𝔾.r / 2) ^ 2) * (Φ.C * ‖z - z'‖ * ‖v‖) + 𝔾.K * ‖v‖ * ‖z - z'‖ :=
        add_le_add h1 (h4.trans h8)
    _ = _ := by ring

/-- The piecewise graph step is measurable and hardly shrinks surface measure on each piece. -/
private theorem exists_step_piecewise_volume (Φ : FrameField 𝔾) (hM : IsClosed M) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧
      ∀ v : Euc d, ‖v‖ ≤ δ → ∃ T : Euc m → Euc m, Measurable T ∧
        (∀ k, ∀ z ∈ Φ.atlas.piece k, T z = stepOnPiece Φ k v z) ∧
        ∀ k, ∀ A ⊆ Φ.atlas.piece k, MeasurableSet A →
          MeasurableSet (T '' A) ∧
            surfaceMeasure d M A ≤
              ENNReal.ofReal (1 + C * ‖v‖) * surfaceMeasure d M (T '' A) := by
  classical
  have hr := 𝔾.r_pos
  have hK := 𝔾.K_pos
  have hCΦ := Φ.C_pos
  set C₃ : ℝ := (1 + 𝔾.K ^ 2 * (𝔾.r / 2) ^ 2) * Φ.C + 𝔾.K with hC₃
  have hC₃0 : 0 < C₃ := by positivity
  refine ⟨3 ^ d * (2 * C₃), min (𝔾.r / 4) (1 / (2 * C₃)), by positivity, by positivity, fun v hv => ?_⟩
  have hvr : ‖v‖ ≤ 𝔾.r / 4 := hv.trans (min_le_left _ _)
  have hvC : C₃ * ‖v‖ ≤ 1 / 2 := by
    have h1 := hv.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  have hlip : ∀ k, ∀ z ∈ Φ.atlas.piece k, ∀ z' ∈ Φ.atlas.piece k,
      ‖(stepOnPiece Φ k v z - z) - (stepOnPiece Φ k v z' - z')‖ ≤ C₃ * ‖v‖ * ‖z - z'‖ :=
    fun k => stepOnPiece_lip Φ k v hvr
  have hcont : ∀ k, ContinuousOn (stepOnPiece Φ k v) (Φ.atlas.piece k) := fun k => by
    refine (LipschitzOnWith.of_dist_le_mul (K := Real.toNNReal (1 + C₃ * ‖v‖))
      fun z hz z' hz' => ?_).continuousOn
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (by positivity)]
    have h1 := hlip k z hz z' hz'
    have h2 := norm_add_le ((stepOnPiece Φ k v z - z) - (stepOnPiece Φ k v z' - z')) (z - z')
    have h3 : (stepOnPiece Φ k v z - z) - (stepOnPiece Φ k v z' - z') + (z - z') =
        stepOnPiece Φ k v z - stepOnPiece Φ k v z' := by abel
    rw [h3] at h2
    linarith
  obtain ⟨T, hTm, hT⟩ := exists_measurable_of_pieces Φ.atlas _ hcont
  refine ⟨T, hTm, hT, fun k A hA hAm => ?_⟩
  have himg : T '' A = stepOnPiece Φ k v '' A := Set.image_congr fun z hz => hT k z (hA hz)
  have hlow : ∀ z ∈ A, ∀ z' ∈ A,
      (1 - C₃ * ‖v‖) * ‖z - z'‖ ≤ ‖stepOnPiece Φ k v z - stepOnPiece Φ k v z'‖ := fun z hz z' hz' => by
    have h1 := hlip k z (hA hz) z' (hA hz')
    have h2 := norm_sub_le (stepOnPiece Φ k v z - stepOnPiece Φ k v z')
      ((stepOnPiece Φ k v z - z) - (stepOnPiece Φ k v z' - z'))
    have h3 : stepOnPiece Φ k v z - stepOnPiece Φ k v z' -
        ((stepOnPiece Φ k v z - z) - (stepOnPiece Φ k v z' - z')) = z - z' := by abel
    rw [h3] at h2
    linarith
  have hinj : Set.InjOn (stepOnPiece Φ k v) A := fun z hz z' hz' h => by
    have h1 := hlow z hz z' hz'
    rw [h, sub_self, norm_zero] at h1
    have h2 := norm_nonneg (z - z')
    exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith))
  rw [himg]
  refine ⟨hAm.image_of_continuousOn_injOn ((hcont k).mono hA) hinj, ?_⟩
  have hAM : A ⊆ M := fun z hz => mem_of_mem_piece Φ (hA hz)
  have hSM : stepOnPiece Φ k v '' A ⊆ M := by
    rintro _ ⟨z, hz, rfl⟩
    exact (stepOnPiece_spec Φ k v z (hA hz) hvr).1
  rw [surfaceMeasure, Measure.restrict_apply' hM.measurableSet, Measure.restrict_apply' hM.measurableSet,
    Set.inter_eq_left.mpr hAM, Set.inter_eq_left.mpr hSM]
  refine (hausdorff_le_image (n := d) (by linarith : 0 < 1 - C₃ * ‖v‖) hlow).trans ?_
  gcongr
  exact (inv_pow_le (by positivity) hvC).trans (le_of_eq (by ring))

/-- A map that moves each point `z` of `M` by the frame vector `v`, up to a quadratic term. On each piece
of the atlas it hardly shrinks distances, so it hardly shrinks volumes. -/
theorem exists_step (Φ : FrameField 𝔾) (hM : IsClosed M) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ v : Euc d, ‖v‖ ≤ δ → ∃ T : Euc m → Euc m, Measurable T ∧
      (∀ z ∈ M, T z ∈ M) ∧ (∀ z ∈ M, ‖T z - z - Φ.F z v‖ ≤ C * ‖v‖ ^ 2) ∧
      ∀ k, ∀ A ⊆ Φ.atlas.piece k, MeasurableSet A → MeasurableSet (T '' A) ∧
        surfaceMeasure d M A ≤ ENNReal.ofReal (1 + C * ‖v‖) * surfaceMeasure d M (T '' A) := by
  obtain ⟨C₀, δ₀, hC₀, hδ₀, hstep⟩ := exists_step_piecewise_volume Φ hM
  refine ⟨max C₀ 𝔾.K, min δ₀ (𝔾.r / 4),
    lt_of_lt_of_le hC₀ (le_max_left C₀ 𝔾.K),
    lt_min hδ₀ (by linarith [𝔾.r_pos]), ?_⟩
  intro v hv
  have hvδ₀ : ‖v‖ ≤ δ₀ := hv.trans (min_le_left _ _)
  have hvr : ‖v‖ ≤ 𝔾.r / 4 := hv.trans (min_le_right _ _)
  obtain ⟨T, hTmeas, hTpiece, hTvol⟩ := hstep v hvδ₀
  refine ⟨T, hTmeas, ?_, ?_, ?_⟩
  · intro z hz
    have hzcover : z ∈ ⋃ k, Φ.atlas.piece k := by
      rw [Φ.atlas.piece_cover]
      exact hz
    obtain ⟨k, hzk⟩ := Set.mem_iUnion.mp hzcover
    rw [hTpiece k z hzk]
    exact (stepOnPiece_spec Φ k v z hzk hvr).1
  · intro z hz
    have hzcover : z ∈ ⋃ k, Φ.atlas.piece k := by
      rw [Φ.atlas.piece_cover]
      exact hz
    obtain ⟨k, hzk⟩ := Set.mem_iUnion.mp hzcover
    rw [hTpiece k z hzk]
    exact (stepOnPiece_spec Φ k v z hzk hvr).2.trans
      (mul_le_mul_of_nonneg_right (le_max_right C₀ 𝔾.K) (sq_nonneg ‖v‖))
  · intro k A hA hAm
    obtain ⟨himage, hvol⟩ := hTvol k A hA hAm
    refine ⟨himage, hvol.trans ?_⟩
    have hfactor :
        ENNReal.ofReal (1 + C₀ * ‖v‖) ≤
          ENNReal.ofReal (1 + max C₀ 𝔾.K * ‖v‖) :=
      ENNReal.ofReal_le_ofReal
        (add_le_add (le_refl 1)
          (mul_le_mul_of_nonneg_right (le_max_left C₀ 𝔾.K) (norm_nonneg v)))
    gcongr

/-- At a sufficiently small scale, the quadratic approximation gives a linear displacement bound. -/
private theorem displacement_le_two_norm (Φ : FrameField 𝔾)
    {C : ℝ} {v : Euc d} {T : Euc m → Euc m}
    (hsmall : C * ‖v‖ ≤ 1)
    (hquad : ∀ z ∈ M, ‖T z - z - Φ.F z v‖ ≤ C * ‖v‖ ^ 2) :
    ∀ z ∈ M, ‖T z - z‖ ≤ 2 * ‖v‖ := by
  have hquadratic : C * ‖v‖ ^ 2 ≤ ‖v‖ := by
    calc
      C * ‖v‖ ^ 2 = (C * ‖v‖) * ‖v‖ := by rw [pow_two, mul_assoc]
      _ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right hsmall (norm_nonneg v)
      _ = ‖v‖ := one_mul _
  intro z hz
  calc
    ‖T z - z‖ = ‖(T z - z - Φ.F z v) + Φ.F z v‖ := by rw [sub_add_cancel]
    _ ≤ ‖T z - z - Φ.F z v‖ + ‖Φ.F z v‖ := norm_add_le _ _
    _ ≤ C * ‖v‖ ^ 2 + ‖v‖ :=
      add_le_add (hquad z hz) (le_of_eq ((Φ.F z).norm_map v))
    _ ≤ ‖v‖ + ‖v‖ := add_le_add hquadratic (le_refl ‖v‖)
    _ = 2 * ‖v‖ := (two_mul _).symm

/-- If the image of a measure is at most `(1 + κ) (μ + n μ|β)`, then integrals of bounded functions grow
by little. -/
private theorem integral_comp_le_of_map_le {μ : Measure (Euc m)} [IsFiniteMeasure μ] {T : Euc m → Euc m}
    (hTm : Measurable T) {κ : ℝ} (hκ : 0 ≤ κ) (n : ℕ) {β : Set (Euc m)}
    (hle : Measure.map T μ ≤ ENNReal.ofReal (1 + κ) • (μ + (n : ℝ≥0∞) • μ.restrict β))
    (h : Euc m → ℝ) (hh : Measurable h) {B : ℝ} (hB : 0 ≤ B) (hhB : ∀ z, |h z| ≤ B) :
    ∫ z, h (T z) ∂μ ≤ (∫ z, h z ∂μ) + 2 * κ * μ.real Set.univ * B +
      (1 + κ) * (n * (2 * B * μ.real β)) := by
  set ν := ENNReal.ofReal (1 + κ) • (μ + (n : ℝ≥0∞) • μ.restrict β) with hν
  have hnfin : IsFiniteMeasure ((n : ℝ≥0∞) • μ.restrict β) := Measure.smul_finite _ (ENNReal.natCast_ne_top n)
  have hνfin : IsFiniteMeasure ν := Measure.smul_finite _ ENNReal.ofReal_ne_top
  have hbd : ∀ {ρ : Measure (Euc m)} [IsFiniteMeasure ρ], Integrable h ρ := fun {ρ} _ =>
    Integrable.of_bound hh.aestronglyMeasurable B (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs]; exact hhB z)
  have hbd1 : ∀ {ρ : Measure (Euc m)} [IsFiniteMeasure ρ], Integrable (fun z => h z + B) ρ :=
    fun {ρ} _ => hbd.add (integrable_const B)
  have h0 : ∀ z, 0 ≤ h z + B := fun z => by linarith [(abs_le.mp (hhB z)).1]
  have h2B : ∀ z, h z + B ≤ 2 * B := fun z => by linarith [(abs_le.mp (hhB z)).2]
  have e1 : ∫ z, (h (T z) + B) ∂μ = ∫ z, (h z + B) ∂(Measure.map T μ) :=
    (integral_map hTm.aemeasurable (hh.add_const B).aestronglyMeasurable).symm
  have e2 : ∫ z, (h z + B) ∂(Measure.map T μ) ≤ ∫ z, (h z + B) ∂ν :=
    integral_mono_measure hle (ae_of_all _ h0) hbd1
  have e3 : ∫ z, (h z + B) ∂ν = (1 + κ) * ((∫ z, (h z + B) ∂μ) + n * ∫ z in β, (h z + B) ∂μ) := by
    rw [hν, integral_smul_measure, integral_add_measure hbd1 hbd1, integral_smul_measure,
      ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_natCast, smul_eq_mul, smul_eq_mul]
  have e4 : ∫ z in β, (h z + B) ∂μ ≤ 2 * B * μ.real β := by
    calc ∫ z in β, (h z + B) ∂μ ≤ ∫ _z in β, 2 * B ∂μ :=
          integral_mono hbd1 (integrable_const _) h2B
      _ = 2 * B * μ.real β := by rw [setIntegral_const, smul_eq_mul, mul_comm]
  have e5 : ∫ z, (h z + B) ∂μ ≤ 2 * B * μ.real Set.univ := by
    calc ∫ z, (h z + B) ∂μ ≤ ∫ _z, 2 * B ∂μ := integral_mono hbd1 (integrable_const _) h2B
      _ = 2 * B * μ.real Set.univ := by rw [integral_const, smul_eq_mul, mul_comm]
  have hcomp : Integrable (fun z => h (T z)) μ :=
    Integrable.of_bound (hh.comp hTm).aestronglyMeasurable B (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs]; exact hhB _)
  have e6 : ∫ z, (h (T z) + B) ∂μ = (∫ z, h (T z) ∂μ) + μ.real Set.univ * B := by
    rw [integral_add hcomp (integrable_const B), integral_const, smul_eq_mul]
  have e7 : ∫ z, (h z + B) ∂μ = (∫ z, h z ∂μ) + μ.real Set.univ * B := by
    rw [integral_add hbd (integrable_const B), integral_const, smul_eq_mul]
  have e8 : (1 + κ) * (n * ∫ z in β, (h z + B) ∂μ) ≤ (1 + κ) * (n * (2 * B * μ.real β)) := by gcongr
  have e9 : κ * ∫ z, (h z + B) ∂μ ≤ κ * (2 * B * μ.real Set.univ) := mul_le_mul_of_nonneg_left e5 hκ
  rw [e3] at e2
  rw [← e1, e6] at e2
  have e11 : (1 + κ) * ((∫ z, (h z + B) ∂μ) + n * ∫ z in β, (h z + B) ∂μ) =
      (∫ z, (h z + B) ∂μ) + κ * (∫ z, (h z + B) ∂μ) + (1 + κ) * (n * ∫ z in β, (h z + B) ∂μ) := by ring
  rw [e11] at e2
  linarith

/-- The images of different pieces meet only close to the seams. -/
private theorem map_le_of_piecewise_volume {μ : Measure (Euc m)} (hμM : μ Mᶜ = 0)
    (𝒜 : BiLipschitzAtlas d m M μ (1 / 4)) (hM : IsClosed M) {L t : ℝ}
    (ht : 0 < t) (htc : 2 * t ≤ 𝒜.crossRadius) {T : Euc m → Euc m} (hTm : Measurable T)
    (hTM : ∀ z ∈ M, T z ∈ M) (hTd : ∀ z ∈ M, ‖T z - z‖ ≤ 2 * t)
    (hvol : ∀ k, ∀ A ⊆ 𝒜.piece k, MeasurableSet A → MeasurableSet (T '' A) ∧
      μ A ≤ ENNReal.ofReal (1 + L * t) * μ (T '' A)) :
    Measure.map T μ ≤ ENNReal.ofReal (1 + L * t) • (μ +
      (𝒜.numCharts : ℝ≥0∞) •
        μ.restrict {x ∈ M | Metric.infDist x 𝒜.seam ≤ 4 * t}) := by
  set β := {x ∈ M | Metric.infDist x 𝒜.seam ≤ 4 * t} with hβ
  have hβm : MeasurableSet β := hM.measurableSet.inter
    (isClosed_le (Metric.continuous_infDist_pt _) continuous_const).measurableSet
  have hpM : ∀ k, 𝒜.piece k ⊆ M := fun k z hz => by
    rw [← 𝒜.piece_cover]; exact Set.mem_iUnion.mpr ⟨k, hz⟩
  refine Measure.le_iff.mpr fun E hE => ?_
  rw [Measure.map_apply hTm hE, Measure.smul_apply, Measure.add_apply, Measure.smul_apply,
    Measure.restrict_apply hE, smul_eq_mul, smul_eq_mul]
  set F := T ⁻¹' E with hF
  have hFm : MeasurableSet F := hTm hE
  let P : Fin 𝒜.numCharts → Set (Euc m) := fun k => F ∩ 𝒜.piece k
  let Q : Fin 𝒜.numCharts → Set (Euc m) := fun k => T '' P k
  have hPm : ∀ k, MeasurableSet (P k) := fun k => hFm.inter (𝒜.piece_measurable k)
  have hQm : ∀ k, MeasurableSet (Q k) := fun k => (hvol k (P k) Set.inter_subset_right (hPm k)).1
  have hQE : ∀ k, Q k ⊆ E := by rintro k _ ⟨z, hz, rfl⟩; exact hz.1
  have hmeet : ∀ j k, j ≠ k → Q j ∩ Q k ⊆ β := by
    rintro j k hjk p ⟨⟨z, hz, rfl⟩, ⟨z', hz', h⟩⟩
    have hzM := hpM j hz.2
    have hzM' := hpM k hz'.2
    have hpp : T z ∈ M := hTM z hzM
    refine ⟨hpp, ?_⟩
    have h1 := hTd z hzM
    have h2 := hTd z' hzM'
    rw [h] at h2
    rw [← 𝒜.piece_cover] at hpp
    obtain ⟨l, hl⟩ := Set.mem_iUnion.mp hpp
    by_cases hlj : l = j
    · have hlk : l ≠ k := by rw [hlj]; exact hjk
      have := 𝒜.cross_piece_hits_seam l k hlk (T z) hl z' hz'.2 (h2.trans htc)
      linarith
    · have := 𝒜.cross_piece_hits_seam l j hlj (T z) hl z hz.2 (h1.trans htc)
      linarith
  have hcover : μ F ≤ ∑ k, μ (P k) := by
    have h1 : F ⊆ (⋃ k, P k) ∪ Mᶜ := by
      intro z hz
      by_cases hzM : z ∈ M
      · left
        rw [← 𝒜.piece_cover] at hzM
        obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hzM
        exact Set.mem_iUnion.mpr ⟨k, hz, hk⟩
      · exact Or.inr hzM
    refine (measure_mono h1).trans ((measure_union_le _ _).trans ?_)
    rw [hμM, add_zero]
    exact measure_iUnion_fintype_le _ _
  have hsum : ∑ k, μ (Q k) ≤ μ E + (𝒜.numCharts : ℝ≥0∞) * μ (E ∩ β) := by
    have h1 : ∀ k, μ (Q k) = μ (Q k \ β) + μ (Q k ∩ β) := fun k => by
      rw [add_comm]; exact (measure_inter_add_diff _ hβm).symm
    simp only [h1]
    rw [Finset.sum_add_distrib]
    refine add_le_add ?_ ?_
    · have h2 : Pairwise (Function.onFun Disjoint fun k => Q k \ β) := fun j k hjk => by
        refine Set.disjoint_left.mpr fun p hp hp' => ?_
        exact hp.2 (hmeet j k hjk ⟨hp.1, hp'.1⟩)
      calc ∑ k, μ (Q k \ β) = μ (⋃ k, Q k \ β) := by
            rw [measure_iUnion h2 fun k => (hQm k).diff hβm, tsum_fintype]
        _ ≤ μ E := measure_mono (Set.iUnion_subset fun k => Set.diff_subset.trans (hQE k))
    · calc ∑ k, μ (Q k ∩ β) ≤ ∑ _k : Fin 𝒜.numCharts, μ (E ∩ β) :=
            Finset.sum_le_sum fun k _ => measure_mono (Set.inter_subset_inter_left _ (hQE k))
        _ = _ := by simp
  calc μ F ≤ ∑ k, μ (P k) := hcover
    _ ≤ ∑ k, ENNReal.ofReal (1 + L * t) * μ (Q k) :=
        Finset.sum_le_sum fun k _ => (hvol k (P k) Set.inter_subset_right (hPm k)).2
    _ = ENNReal.ofReal (1 + L * t) * ∑ k, μ (Q k) := (Finset.mul_sum _ _ _).symm
    _ ≤ _ := by gcongr

/-- Linear seam-volume control converts piecewise image-volume lower bounds and a small displacement
into an integral distortion estimate. -/
private theorem integral_estimate_of_piecewise_volume
    (𝒜 : BiLipschitzAtlas d m M (surfaceMeasure d M) (1 / 4))
    (hM : IsClosed M) (hfin : IsFiniteMeasure (surfaceMeasure d M))
    (L : ℝ) (hL : 0 < L) :
    ∃ D η : ℝ, 0 < D ∧ 0 < η ∧
      ∀ t : ℝ, 0 < t → t ≤ η → ∀ T : Euc m → Euc m,
        Measurable T →
        (∀ z ∈ M, T z ∈ M) →
        (∀ z ∈ M, ‖T z - z‖ ≤ 2 * t) →
        (∀ k, ∀ A ⊆ 𝒜.piece k, MeasurableSet A → MeasurableSet (T '' A) ∧
          surfaceMeasure d M A ≤
            ENNReal.ofReal (1 + L * t) * surfaceMeasure d M (T '' A)) →
        ∀ g : Euc m → ℝ, Measurable g → ∀ B : ℝ, 0 ≤ B →
          (∀ z ∈ M, |g z| ≤ B) →
          |(∫ z, g (T z) ∂surfaceMeasure d M) - ∫ z, g z ∂surfaceMeasure d M| ≤
            D * t * B := by
  set n : ℝ := (𝒜.numCharts : ℝ) with hn
  set mM := (surfaceMeasure d M).real Set.univ with hm
  have hm0 : 0 ≤ mM := measureReal_nonneg
  have hcr := 𝒜.crossRadius_pos
  have hsc := 𝒜.seamConst_pos
  refine ⟨2 * L * mM + (1 + L * (𝒜.crossRadius / 2)) * (n * (2 * (𝒜.seamConst * 4))) + 1,
    𝒜.crossRadius / 2, by positivity, by positivity, fun t ht htη T hTm hTM hTd hvol g hg B hB hgB => ?_⟩
  -- replace `g` by a function that is bounded everywhere
  set g₁ : Euc m → ℝ := fun z => max (-B) (min B (g z)) with hg₁
  have hg₁m : Measurable g₁ := measurable_const.max (measurable_const.min hg)
  have hg₁b : ∀ z, |g₁ z| ≤ B := fun z =>
    abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hg₁S : ∀ z ∈ M, g₁ z = g z := by
    intro z hz
    have h := abs_le.mp (hgB z hz)
    simp only [hg₁]
    rw [min_eq_right h.2, max_eq_right h.1]
  have hae : ∀ᵐ z ∂surfaceMeasure d M, z ∈ M := ae_restrict_mem hM.measurableSet
  have e1 : ∫ z, g (T z) ∂surfaceMeasure d M = ∫ z, g₁ (T z) ∂surfaceMeasure d M :=
    integral_congr_ae (hae.mono fun z hz => (hg₁S _ (hTM z hz)).symm)
  have e2 : ∫ z, g z ∂surfaceMeasure d M = ∫ z, g₁ z ∂surfaceMeasure d M :=
    integral_congr_ae (hae.mono fun z hz => (hg₁S _ hz).symm)
  rw [e1, e2]
  have hμM : surfaceMeasure d M Mᶜ = 0 := by
    rw [surfaceMeasure, Measure.restrict_apply hM.measurableSet.compl, Set.compl_inter_self, measure_empty]
  have hle := map_le_of_piecewise_volume hμM 𝒜 hM ht (by linarith) hTm hTM hTd hvol
  have hβ := 𝒜.seam_tubular_bound (4 * t) (by positivity)
  have hκ : 1 + L * t ≤ 1 + L * (𝒜.crossRadius / 2) := by gcongr
  have hmain : ∀ h : Euc m → ℝ, Measurable h → (∀ z, |h z| ≤ B) →
      (∫ z, h (T z) ∂surfaceMeasure d M) ≤ (∫ z, h z ∂surfaceMeasure d M) +
        (2 * L * mM + (1 + L * (𝒜.crossRadius / 2)) * (n * (2 * (𝒜.seamConst * 4)))) * t * B := by
    intro h hh hhB
    refine (integral_comp_le_of_map_le hTm (by positivity : 0 ≤ L * t) _ hle h hh hB hhB).trans ?_
    have h3 : (1 + L * t) * ((𝒜.numCharts : ℝ) * (2 * B *
        (surfaceMeasure d M).real {x ∈ M | Metric.infDist x 𝒜.seam ≤ 4 * t})) ≤
          (1 + L * (𝒜.crossRadius / 2)) * (n * (2 * B * (𝒜.seamConst * (4 * t)))) := by
      gcongr
      exact hβ
    rw [← hm]
    linarith
  have h1 := hmain g₁ hg₁m hg₁b
  have h2 := hmain (fun z => -g₁ z) hg₁m.neg (fun z => by rw [abs_neg]; exact hg₁b z)
  rw [integral_neg, integral_neg] at h2
  have h3 : 0 ≤ 1 * t * B := by positivity
  rw [abs_le]
  constructor <;> linarith

/-- The step almost preserves integrals. -/
theorem exists_step_integral (Φ : FrameField 𝔾) (hM : IsCompact M)
    (hfin : IsFiniteMeasure (surfaceMeasure d M)) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ v : Euc d, ‖v‖ ≤ δ → ∃ T : Euc m → Euc m, Measurable T ∧
      (∀ z ∈ M, T z ∈ M) ∧ (∀ z ∈ M, ‖T z - z - Φ.F z v‖ ≤ C * ‖v‖ ^ 2) ∧
      ∀ g : Euc m → ℝ, Measurable g → ∀ B : ℝ, 0 ≤ B → (∀ z ∈ M, |g z| ≤ B) →
        |(∫ z, g (T z) ∂surfaceMeasure d M) - ∫ z, g z ∂surfaceMeasure d M| ≤ C * ‖v‖ * B := by
  classical
  obtain ⟨C₀, δ₀, hC₀, hδ₀, hstep⟩ := Φ.exists_step hM.isClosed
  obtain ⟨D, η, hD, hη, hintegral⟩ :=
    integral_estimate_of_piecewise_volume Φ.atlas hM.isClosed hfin C₀ hC₀
  refine ⟨max C₀ D, min δ₀ (min η C₀⁻¹),
    lt_of_lt_of_le hC₀ (le_max_left C₀ D),
    lt_min hδ₀ (lt_min hη (inv_pos.mpr hC₀)), ?_⟩
  intro v hv
  by_cases hvzero : v = 0
  · subst v
    refine ⟨id, measurable_id, ?_, ?_, ?_⟩
    · intro z hz
      exact hz
    · intro z hz
      simp
    · intro g hg B hB hgB
      simp
  · have hvδ₀ : ‖v‖ ≤ δ₀ := le_trans hv (min_le_left _ _)
    have hvsmall : ‖v‖ ≤ min η C₀⁻¹ := le_trans hv (min_le_right _ _)
    have hvη : ‖v‖ ≤ η := le_trans hvsmall (min_le_left _ _)
    have hvinv : ‖v‖ ≤ C₀⁻¹ := le_trans hvsmall (min_le_right _ _)
    have hCsmall : C₀ * ‖v‖ ≤ 1 := by
      calc
        C₀ * ‖v‖ ≤ C₀ * C₀⁻¹ :=
          mul_le_mul_of_nonneg_left hvinv (le_of_lt hC₀)
        _ = 1 := mul_inv_cancel₀ (ne_of_gt hC₀)
    obtain ⟨T, hTmeas, hTM, hTquad, hTvol⟩ := hstep v hvδ₀
    have hdisp : ∀ z ∈ M, ‖T z - z‖ ≤ 2 * ‖v‖ :=
      displacement_le_two_norm Φ hCsmall hTquad
    refine ⟨T, hTmeas, hTM, ?_, ?_⟩
    · intro z hz
      exact (hTquad z hz).trans
        (mul_le_mul_of_nonneg_right (le_max_left C₀ D) (sq_nonneg ‖v‖))
    · intro g hg B hB hgB
      have hbound :=
        hintegral ‖v‖ (norm_pos_iff.mpr hvzero) hvη T hTmeas hTM hdisp hTvol
          g hg B hB hgB
      exact hbound.trans
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_right C₀ D) (norm_nonneg v)) hB)

end FrameField

end SphericalCrystallization
