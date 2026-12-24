-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SphericalCrystallization.Manifold.Defs
public import SphericalCrystallization.Manifold.Assembly
public import SphericalCrystallization.Manifold.LogMap
import SphericalCrystallization.Sphere.Scale
import SphericalCrystallization.Theorems.T02_MellinEpstein
import SphericalCrystallization.Theorems.T04_CriticalHypersingular
import SphericalCrystallization.Theorems.T06_LargeTLimit
import SphericalCrystallization.Theorems.T07_EquidistRigidity
import SphericalCrystallization.Theorems.T08_LocalCrystallization
import SphericalCrystallization.Theorems.T09_GruberStolarsky
import Mathlib.Tactic

/-!
# Theorems 1.1 and 1.4 for homogeneous submanifolds

`M ⊂ ℝ^m` is a nonempty compact smooth submanifold of dimension `d ∈ {2, 8, 24}` on which the isometries of
`ℝ^m` that preserve `M` act transitively. `Λ` is the triangular lattice, the `E_8` lattice or the Leech
lattice, scaled to covolume `1`.
-/

public section

namespace SphericalCrystallization

open scoped Topology ENNReal
open MeasureTheory Filter

variable {d m : ℕ} {M : Set (Euc m)}

theorem IsMagicLattice.two_le {Λ : UnitLattice d} (hΛ : IsMagicLattice d Λ) : 2 ≤ d := by
  by_contra h
  have h1 : d = 0 ∨ d = 1 := by omega
  rcases h1 with rfl | rfl <;> simp [IsMagicLattice] at hΛ

theorem HomogeneousManifold.probMeasure_eq (H : HomogeneousManifold d m)
    (hv : H.volMeasure = surfaceMeasure d H.carrier) : H.probMeasure = surfaceProb d H.carrier := by
  rw [HomogeneousManifold.probMeasure, ← H.vol_eq, hv]; rfl

/-- **Theorem 1.1 (1).** Given the published universal optimality of `Λ` (`huo`), near-optimal point sets are
uniformly distributed on `M`. The paper states Theorem 1.1 for `s ≥ d` or `M = S^d` and refers to its
companion for the rest (Remark 1.3 (a)). Here it is proved for every `s > -2`, `s ≠ 0`, and for the
logarithmic energy on every `M`. -/
theorem uniform_distribution (hs : IsSmoothSubmanifold d M) (hh : IsExtrinsicallyHomogeneous M)
    (hc : IsCompact M) (hne : M.Nonempty) {Λ : UnitLattice d} (hΛ : IsMagicLattice d Λ)
    (huo : GaussianUniversalOptimality Λ) (X : ∀ N : ℕ, Config M N) (hX : NearOptimalAny M d X)
    (f : Euc m → ℝ) (hf : Continuous f) :
    Tendsto (fun N : ℕ => (1 / (N : ℝ)) * ∑ i : Fin N, f ((X N).1 i)) atTop
      (𝓝 (∫ x, f x ∂surfaceProb d M)) := by
  have hd := hΛ.two_le
  obtain ⟨𝔾, Φ, H, hcar, hvol, hv, -, -, -, -⟩ := exists_homogeneousManifold (by omega) hs hh hc hne
  subst hcar
  rw [← H.probMeasure_eq hvol]
  exact t07_part1_equidistribution d m Λ H X hΛ huo hX f hf

/-- The frame at `x` spans the tangent space. -/
theorem FrameField.tangentConeAt_eq {𝔾 : GraphSystem d M} (Φ : FrameField 𝔾) {x : Euc m} (hx : x ∈ M) :
    tangentConeAt ℝ M x = Set.range (Φ.F x) := by
  rw [𝔾.tangentConeAt_eq hx]
  ext w
  constructor
  · rintro ⟨u, rfl⟩
    refine ⟨Φ.coord x (𝔾.ι x u), ?_⟩
    rw [Φ.F_coord hx, 𝔾.coord_ι]
  · rintro ⟨u, rfl⟩
    exact ⟨𝔾.coord x (Φ.F x u), Φ.tangent x hx u⟩

/-- The logarithmic vector differs from the projected chord by a term of second order. -/
theorem FrameField.exists_log_sub_tangent_le {𝔾 : GraphSystem d M} (Φ : FrameField 𝔾) {inj C₀ : ℝ}
    (hΦ : IsInjRadius Φ inj C₀) :
    ∃ C ρ : ℝ, 0 < C ∧ 0 < ρ ∧ ∀ x ∈ M, ∀ y ∈ M, geodesicDist M x y ≠ ⊤ →
      (geodesicDist M x y).toReal ≤ ρ → ∀ u : Euc m, IsLogVector M x y u →
        ‖u - Φ.F x (Φ.coord x (y - x))‖ ≤ C * (geodesicDist M x y).toReal ^ 2 := by
  obtain ⟨C, ρ, hC, hρ, hle⟩ := 𝔾.exists_norm_isLogVector_sub_le
  have hinj := hΦ.inj_pos
  have hC₀ := hΦ.C_pos
  refine ⟨C + C₀, min ρ inj, by positivity, by positivity, fun x hx y hy ht hg u hu => ?_⟩
  have h1 := hle x hx y hy ht (hg.trans (min_le_left _ _)) u hu
  have h2 := toReal_norm_le ht
  have h3 := hΦ.almost_tangent x hx y hy (h2.trans (hg.trans (min_le_right _ _)))
  have h4 : ‖x - y‖ ^ 2 ≤ (geodesicDist M x y).toReal ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
  have h5 := norm_add_le (u - (y - x)) ((y - x) - Φ.F x (Φ.coord x (y - x)))
  rw [sub_add_sub_cancel] at h5
  have h6 : C₀ * ‖x - y‖ ^ 2 ≤ C₀ * (geodesicDist M x y).toReal ^ 2 := by gcongr
  linarith

private theorem scaled_log_sub_le {F : Euc d →ₗᵢ[ℝ] Euc m} {O : Euc d ≃ₗᵢ[ℝ] Euc d} {u : Euc m}
    {k p : Euc d} {R T C g δ : ℝ} (hR : 0 < R) (hT : 0 ≤ T) (hC : 0 ≤ C) (h1 : ‖u - F k‖ ≤ C * g ^ 2)
    (h2 : g ≤ T / R) (h3 : ‖R • k - O p‖ ≤ δ) (hg : 0 ≤ g := by positivity) :
    ‖R • u - F.comp O.toLinearIsometry p‖ ≤ C * (T ^ 2 / R) + δ := by
  have e : R • u - F.comp O.toLinearIsometry p = R • (u - F k) + F (R • k - O p) := by
    rw [map_sub, map_smul, smul_sub]
    change R • u - F (O p) = _
    abel
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ?_ (by rwa [LinearIsometry.norm_map]))
  rw [norm_smul, Real.norm_of_nonneg hR.le]
  calc R * ‖u - F k‖ ≤ R * (C * g ^ 2) := by gcongr
    _ ≤ R * (C * (T / R) ^ 2) := by gcongr
    _ = C * (T ^ 2 / R) := by field_simp

private theorem point_sub (Λ : UnitLattice d) (n k : Fin d → ℤ) :
    Λ.point n - Λ.point k = Λ.point (n - k) := by
  simp only [UnitLattice.point, ← map_sub, ← Matrix.mulVec_sub]
  congr 2
  ext i; simp

/-- If the vectors `v j` are close to different points of a rotated lattice, then moving each of them to its
lattice point is a bijection. -/
private theorem exists_bijOn_of_close {N : ℕ} {Λ : UnitLattice d} {c T δ : ℝ}
    (hmin : ∀ n : Fin d → ℤ, n ≠ 0 → c ≤ ‖Λ.point n‖) (hδ : 2 * δ < c) {W : Set (Fin N)}
    {φ : Fin N → Fin d → ℤ} (hinj : Set.InjOn φ W) (him : φ '' W = {n | ‖Λ.point n‖ ≤ T})
    {v : Fin N → Euc m} {O : Euc d →ₗᵢ[ℝ] Euc m} (hv : ∀ j ∈ W, ‖v j - O (Λ.point (φ j))‖ ≤ δ) :
    ∃ ψ : Euc m → Euc m,
      Set.BijOn ψ (v '' W) (O '' (Λ.pointSet ∩ Metric.closedBall 0 T)) ∧ ∀ w ∈ v '' W, ‖ψ w - w‖ ≤ δ := by
  classical
  have hvinj : Set.InjOn v W := fun j hj k hk h => by
    refine hinj hj hk ?_
    by_contra hne
    have h1 := hmin (φ j - φ k) (sub_ne_zero.mpr hne)
    rw [← point_sub, ← O.norm_map, map_sub] at h1
    have h2 := hv j hj
    have h3 := hv k hk
    have h4 := norm_sub_le (v k - O (Λ.point (φ k))) (v j - O (Λ.point (φ j)))
    have h5 : v k - O (Λ.point (φ k)) - (v j - O (Λ.point (φ j))) =
        O (Λ.point (φ j)) - O (Λ.point (φ k)) := by rw [h]; abel
    rw [h5] at h4
    linarith
  have hex : ∀ w, ∃ p : Euc m, ∀ j ∈ W, v j = w → p = O (Λ.point (φ j)) := fun w => by
    by_cases hw : ∃ j ∈ W, v j = w
    · obtain ⟨j, hj, hjw⟩ := hw
      exact ⟨_, fun k hk hkw => by rw [hvinj hk hj (hkw.trans hjw.symm)]⟩
    · exact ⟨0, fun j hj hjw => absurd ⟨j, hj, hjw⟩ hw⟩
  choose ψ hψ using hex
  have hψv : ∀ j ∈ W, ψ (v j) = O (Λ.point (φ j)) := fun j hj => hψ (v j) j hj rfl
  refine ⟨ψ, ⟨?_, ?_, ?_⟩, ?_⟩
  · rintro _ ⟨j, hj, rfl⟩
    rw [hψv j hj]
    have h1 : φ j ∈ {n | ‖Λ.point n‖ ≤ T} := him ▸ ⟨j, hj, rfl⟩
    exact ⟨_, ⟨⟨φ j, rfl⟩, mem_closedBall_zero_iff.mpr h1⟩, rfl⟩
  · rintro _ ⟨j, hj, rfl⟩ _ ⟨k, hk, rfl⟩ h
    rw [hψv j hj, hψv k hk] at h
    rw [hinj hj hk (unitLattice_point_injective Λ (O.injective h))]
  · rintro _ ⟨_, ⟨⟨n, rfl⟩, hn⟩, rfl⟩
    have h1 : n ∈ φ '' W := by rw [him]; exact mem_closedBall_zero_iff.mp hn
    obtain ⟨j, hj, rfl⟩ := h1
    exact ⟨v j, ⟨j, hj, rfl⟩, hψv j hj⟩
  · rintro _ ⟨j, hj, rfl⟩
    rw [hψv j hj, norm_sub_rev]
    exact hv j hj

/-- **Theorem 1.1 (2).** Given the published universal optimality of `Λ` (`huo`) and, for `d = 8` and
`d = 24`, the uniqueness in Corollary 1.5 of [CKMRV22] (`huniq`): around all but `o(N)` of its points a
near-optimal point set looks like a rotated or reflected copy of the lattice `Λ`. There are radii `T_N → ∞`, tolerances
`δ_N → 0` and exceptional sets `E_N` with `o(N)` elements such that for every `N ≥ 2` and every other point `x` there are a
linear isometry `O` of `ℝ^d` onto the tangent space of `M` at `x` and a bijection from the rescaled window
around `x` to the points of `O Λ` in the closed ball of radius `T_N`, which moves every point by at most
`δ_N`. Here `R = (N / A)^(1/d)`, and `ρ₀` is any positive number, for example the injectivity radius of
`M`. -/
theorem local_crystallization (hs : IsSmoothSubmanifold d M) (hh : IsExtrinsicallyHomogeneous M)
    (hc : IsCompact M) (hne : M.Nonempty) {Λ : UnitLattice d} (hΛ : IsMagicLattice d Λ)
    (huo : GaussianUniversalOptimality Λ) (huniq : d ≠ 2 → GaussianPeriodicUniqueness Λ)
    (X : ∀ N : ℕ, Config M N) (hX : NearOptimalAny M d X) {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀)
    (L : Euc m → Euc m → Euc m) (hL : IsInverseExp M ρ₀ L) :
    ∃ (T δ : ℕ → ℝ) (E : ∀ N : ℕ, Finset (Fin N)),
      Tendsto T atTop atTop ∧ Tendsto δ atTop (𝓝 0) ∧
      Tendsto (fun N : ℕ => ((E N).card : ℝ) / (N : ℝ)) atTop (𝓝 0) ∧
      ∀ N : ℕ, 2 ≤ N →
        0 < T N ∧ T N / ((N : ℝ) / surfaceArea d M) ^ (1 / (d : ℝ)) < ρ₀ ∧
        ∀ i : Fin N, i ∉ E N →
          ∃ (O : Euc d →ₗᵢ[ℝ] Euc m) (φ : Euc m → Euc m),
            Set.range O = tangentConeAt ℝ M ((X N).1 i) ∧
            Set.BijOn φ
              (rescaledWindow M L (((N : ℝ) / surfaceArea d M) ^ (1 / (d : ℝ))) (T N) (X N).1 ((X N).1 i))
              (O '' (Λ.pointSet ∩ Metric.closedBall 0 (T N))) ∧
            ∀ v ∈ rescaledWindow M L (((N : ℝ) / surfaceArea d M) ^ (1 / (d : ℝ))) (T N) (X N).1
              ((X N).1 i), ‖φ v - v‖ ≤ δ N := by
  classical
  have hd := hΛ.two_le
  obtain ⟨𝔾, Φ, H, hcar, hvol, hv, hgeo, -, htan, hΦ⟩ :=
    exists_homogeneousManifold (by omega) hs hh hc hne
  subst hcar
  obtain ⟨T, δ, E, hT, -, hTR, hδ, -, hE, hgood⟩ :=
    t08_universal_local_lattice_crystallization d m Λ H X hΛ huo huniq hX
  obtain ⟨C, ρ₁, hC, hρ₁, hlog⟩ := Φ.exists_log_sub_tangent_le hΦ
  obtain ⟨c, hc0, hcmin⟩ := unitLattice_min_norm_pos Λ (by omega : 1 ≤ d)
  set R : ℕ → ℝ := fun N => microScale H.vol d N with hRdef
  have hRv : ∀ N : ℕ, ((N : ℝ) / surfaceArea d H.carrier) ^ (1 / (d : ℝ)) = R N := fun N => by
    simp only [hRdef, hv]; rfl
  simp only [hRv]
  have hRlim : Tendsto R atTop atTop := tendsto_microScale H.vol_pos (by omega)
  have hRpos : ∀ N : ℕ, 2 ≤ N → 0 < R N := fun N hN => by
    have h1 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    exact Real.rpow_pos_of_pos (div_pos h1 H.vol_pos) _
  have hsq : Tendsto (fun N => T N ^ 2 / R N) atTop (𝓝 0) := by
    have h1 := hTR.pow 2
    rw [zero_pow two_ne_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with N hN
    rw [div_pow, Real.sq_sqrt (hRpos N hN).le]
  have hlin : Tendsto (fun N => T N / R N) atTop (𝓝 0) := by
    have h1 : Tendsto (fun N => (Real.sqrt (R N))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hRlim)
    have h2 := hTR.mul h1
    rw [mul_zero] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with N hN
    change T N / Real.sqrt (R N) * (Real.sqrt (R N))⁻¹ = _
    rw [← div_eq_mul_inv, div_div, Real.mul_self_sqrt (hRpos N hN).le]
  set δ' : ℕ → ℝ := fun N => C * (T N ^ 2 / R N) + δ N with hδ'
  have hδ'lim : Tendsto δ' atTop (𝓝 0) := by simpa using (hsq.const_mul C).add hδ
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hgood.and ((hT.eventually_ge_atTop 1).and
    ((hlin.eventually (gt_mem_nhds (lt_min hρ₀ hρ₁))).and
      (hδ'lim.eventually (gt_mem_nhds (by positivity : 0 < c / 2))))))
  refine ⟨fun N => if N₁ ≤ N then T N else ρ₀ * R N / 2, δ',
    fun N => if N₁ ≤ N then E N else Finset.univ, ?_, hδ'lim, ?_, fun N hN2 => ?_⟩
  · refine hT.congr' ?_
    filter_upwards [eventually_ge_atTop N₁] with N hN
    rw [ite_eq_left hN]
  · refine hE.congr' ?_
    filter_upwards [eventually_ge_atTop N₁] with N hN
    rw [ite_eq_left hN]
  have hR0 := hRpos N hN2
  by_cases hN : N₁ ≤ N
  swap
  · simp only [ite_eq_right hN]
    refine ⟨by positivity, ?_, fun i hi => absurd (Finset.mem_univ i) hi⟩
    rw [div_lt_iff₀ hR0]
    nlinarith [mul_pos hρ₀ hR0]
  simp only [ite_eq_left hN]
  obtain ⟨hgoodN, hT1, hTRN, hδN⟩ := hN₁ N hN
  have hT0 : 0 < T N := by linarith
  refine ⟨hT0, hTRN.trans_le (min_le_left _ _), fun i hi => ?_⟩
  obtain ⟨-, -, O, φ, -, hφinj, hφim, hφδ⟩ := hgoodN i hi
  set x := (X N).1 i with hx
  have hxM : x ∈ H.carrier := (X N).2.1 i
  set W : Set (Fin N) := (H.intrinsicWindowIdx (X N).1 (T N) i : Set (Fin N)) with hW
  have hWmem : ∀ j, j ∈ W ↔ geodesicDist H.carrier x ((X N).1 j) ≤ ENNReal.ofReal (T N / R N) := fun j => by
    have h1 : j ∈ W ↔ geodesicDist H.carrier x ((X N).1 j) ≠ ⊤ ∧
        (geodesicDist H.carrier x ((X N).1 j)).toReal ≤ T N / R N := by
      rw [hW, Finset.mem_coe, HomogeneousManifold.intrinsicWindowIdx, Finset.mem_filter, hgeo]
      simp [hRdef, hx]
    rw [h1]
    constructor
    · rintro ⟨h2, h3⟩
      exact (ENNReal.le_ofReal_iff_toReal_le h2 (by positivity)).mpr h3
    · intro h2
      have h3 := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h2
      exact ⟨h3, (ENNReal.le_ofReal_iff_toReal_le h3 (by positivity)).mp h2⟩
  have hwin : rescaledWindow H.carrier L (R N) (T N) (X N).1 x =
      (fun j => R N • L x ((X N).1 j)) '' W := by
    ext v
    constructor
    · rintro ⟨j, hj, rfl⟩; exact ⟨j, (hWmem j).mpr hj, rfl⟩
    · rintro ⟨j, hj, rfl⟩; exact ⟨j, (hWmem j).mp hj, rfl⟩
  have hclose : ∀ j ∈ W, ‖R N • L x ((X N).1 j) - (Φ.F x).comp O.toLinearIsometry (Λ.point (φ j))‖ ≤
      δ' N := fun j hj => by
    have hyM : (X N).1 j ∈ H.carrier := (X N).2.1 j
    have h1 := (hWmem j).mp hj
    have h2 := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h1
    have h3 := (ENNReal.le_ofReal_iff_toReal_le h2 (by positivity)).mp h1
    have h4 : geodesicDist H.carrier x ((X N).1 j) < ENNReal.ofReal ρ₀ :=
      h1.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hρ₀).mpr (hTRN.trans_le (min_le_left _ _)))
    have h5 := hlog x hxM _ hyM h2 (h3.trans (hTRN.le.trans (min_le_right _ _))) _ (hL x hxM _ hyM h4)
    have h6 := (hφδ j hj).2
    rw [htan] at h6
    exact scaled_log_sub_le hR0 hT0.le hC.le h5 h3 h6
  refine ⟨(Φ.F x).comp O.toLinearIsometry, ?_⟩
  obtain ⟨ψ, hψ1, hψ2⟩ := exists_bijOn_of_close hcmin (by linarith : 2 * δ' N < c) hφinj hφim hclose
  refine ⟨ψ, ?_, by rw [hwin]; exact hψ1, by rw [hwin]; exact hψ2⟩
  rw [Φ.tangentConeAt_eq hxM]
  ext w
  constructor
  · rintro ⟨u, rfl⟩; exact ⟨O u, rfl⟩
  · rintro ⟨u, rfl⟩
    refine ⟨O.symm u, ?_⟩
    change Φ.F x (O (O.symm u)) = Φ.F x u
    rw [LinearIsometryEquiv.apply_symm_apply]

/-- **Theorem 1.1 (3).** Given the published universal optimality of the triangular lattice (`huo`),
near-optimal point sets on a surface `M` of area `A` are asymptotically regular
hexagonal of edge length `σ_N = √(2A / (√3 N))`. -/
theorem hexagonal_on_surface (hs : IsSmoothSubmanifold 2 M) (hh : IsExtrinsicallyHomogeneous M)
    (hc : IsCompact M) (hne : M.Nonempty) (huo : GaussianUniversalOptimality triangularLattice)
    (X : ∀ N : ℕ, Config M N) (hX : NearOptimalAny M 2 X) :
    IsAsymptoticallyHexagonalOn M (fun N => Real.sqrt (2 * surfaceArea 2 M / (Real.sqrt 3 * N))) X := by
  classical
  obtain ⟨𝔾, Φ, H, hcar, hvol, hv, hgeo, -, -, -⟩ := exists_homogeneousManifold one_le_two hs hh hc hne
  subst hcar
  obtain ⟨ε, E, hε, -, hE, hgood⟩ :=
    t09_part1_of_t08 m H X
      (t08_universal_local_lattice_crystallization 2 m triangularLattice H X rfl huo (fun h => absurd rfl h) hX)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hgood
  refine ⟨ε, fun N => if N₀ ≤ N then E N else Finset.univ, hε, ?_, ?_⟩
  · refine hE.congr' ?_
    filter_upwards [eventually_ge_atTop N₀] with N hN
    rw [ite_eq_left hN]
  · intro N i hi
    have hi : i ∉ if N₀ ≤ N then E N else Finset.univ := hi
    by_cases hN : N₀ ≤ N
    swap
    · rw [ite_eq_right hN] at hi
      exact absurd (Finset.mem_univ i) hi
    rw [ite_eq_left hN] at hi
    obtain ⟨nbr, hinj, hne', hgeod, hchord, hrad, hedge⟩ := hN₀ N hN i hi
    have hσ : gruberSpacing H.vol N = Real.sqrt (2 * surfaceArea 2 H.carrier / (Real.sqrt 3 * N)) := by
      rw [hv]; rfl
    rw [hσ] at hgeod hchord hrad hedge
    set σ := Real.sqrt (2 * surfaceArea 2 H.carrier / (Real.sqrt 3 * N)) with hσdef
    have hσ0 : 0 ≤ σ := Real.sqrt_nonneg _
    have hmem : ∀ g : ℝ≥0∞, g ≠ ⊤ → |g.toReal - σ| ≤ ε N * σ →
        g ∈ Set.Icc (ENNReal.ofReal ((1 - ε N) * σ)) (ENNReal.ofReal ((1 + ε N) * σ)) := fun g hg h => by
      have h1 := abs_le.mp h
      constructor
      · exact ENNReal.ofReal_le_of_le_toReal (by linarith)
      · rw [← ENNReal.ofReal_toReal hg]
        exact ENNReal.ofReal_le_ofReal (by linarith)
    have hmem' : ∀ c : ℝ, 0 ≤ c → |c - σ| ≤ ε N * σ → ENNReal.ofReal c ∈
        Set.Icc (ENNReal.ofReal ((1 - ε N) * σ)) (ENNReal.ofReal ((1 + ε N) * σ)) := fun c hc h =>
      hmem _ ENNReal.ofReal_ne_top (by rwa [ENNReal.toReal_ofReal hc])
    rw [hgeo] at hgeod
    refine ⟨nbr, hinj, hne', fun dist hdist => ?_⟩
    rcases hdist with rfl | hdist
    · refine ⟨hgeod, fun k => ?_, fun k => ?_⟩
      · have h := hrad k
        rw [hgeo] at h
        exact hmem _ h.1 h.2.1
      · have h := hedge k
        rw [hgeo] at h
        exact hmem _ h.1 h.2.1
    · rw [Set.mem_singleton_iff] at hdist
      subst hdist
      refine ⟨fun j => ?_, fun k => hmem' _ (norm_nonneg _) (hrad k).2.2,
        fun k => hmem' _ (norm_nonneg _) (hedge k).2.2⟩
      rw [← hchord j]
      exact ENNReal.ofReal_le_ofReal_iff (by positivity)

/-- The inverse exponential map in Theorem 1.1 (2) exists: points of `M` with finite geodesic distance are
joined by a shortest path of constant speed, and it has an initial velocity. -/
theorem exists_isInverseExp (hs : IsSmoothSubmanifold d M) (hh : IsExtrinsicallyHomogeneous M)
    (hc : IsCompact M) (ρ₀ : ℝ) : ∃ L : Euc m → Euc m → Euc m, IsInverseExp M ρ₀ L := by
  classical
  rcases M.eq_empty_or_nonempty with rfl | hne
  · exact ⟨fun _ _ => 0, fun x hx => absurd hx (Set.notMem_empty x)⟩
  obtain ⟨𝔾⟩ := hs.nonempty_graphSystem hh hne
  have h : ∀ x y : Euc m, ∃ u : Euc m, x ∈ M → y ∈ M → geodesicDist M x y < ENNReal.ofReal ρ₀ →
      IsLogVector M x y u := fun x y => by
    by_cases hxy : x ∈ M ∧ y ∈ M ∧ geodesicDist M x y < ENNReal.ofReal ρ₀
    · obtain ⟨u, hu⟩ := 𝔾.exists_isLogVector hc hxy.1 hxy.2.1 (ne_top_of_lt hxy.2.2)
      exact ⟨u, fun _ _ _ => hu⟩
    · exact ⟨0, fun h1 h2 h3 => absurd ⟨h1, h2, h3⟩ hxy⟩
  choose L hL using h
  exact ⟨L, fun x hx y hy hxy => hL x y hx hy hxy⟩

/-- The double integral `I_s(M)` converges for `0 < s < d`. -/
private theorem integrable_rieszKernel {d m : ℕ} (H : HomogeneousManifold d m) (hd : 2 ≤ d) {s : ℝ}
    (hs0 : 0 < s) (hsd : s < d) :
    Integrable (fun p : Euc m × Euc m => ‖p.1 - p.2‖ ^ (-s)) (H.probMeasure.prod H.probMeasure) := by
  have hσ : IsProbabilityMeasure H.probMeasure := probMeasure_isProbabilityMeasure H
  have hq0 : 0 < s / 2 := by linarith
  have hJ := (contRieszEnergy_mellin_subcrit H hd hs0 hsd).1
  let F : (Euc m × Euc m) × ℝ → ℝ := fun z => z.2 ^ (s / 2 - 1) * Real.exp (-Real.pi * z.2 * ‖z.1.1 - z.1.2‖ ^ 2)
  have hFm : Measurable F := by dsimp only [F]; fun_prop
  have hexp : ∀ u : ℝ, 0 < u → Integrable (fun p : Euc m × Euc m => Real.exp (-Real.pi * u * ‖p.1 - p.2‖ ^ 2))
      (H.probMeasure.prod H.probMeasure) := by
    intro u hu
    refine Integrable.mono' (integrable_const (1 : ℝ)) (by fun_prop) (Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    have : 0 ≤ Real.pi * u * ‖p.1 - p.2‖ ^ 2 := by positivity
    linarith
  have hrow : ∀ u : ℝ, 0 < u →
      ∫ p : Euc m × Euc m, Real.exp (-Real.pi * u * ‖p.1 - p.2‖ ^ 2) ∂(H.probMeasure.prod H.probMeasure) =
        H.vol⁻¹ * rowIntegral H.volMeasure H.basePoint u := by
    intro u hu
    rw [integral_prod _ (hexp u hu)]
    have hae : ∀ᵐ x ∂H.probMeasure, ∫ y, Real.exp (-Real.pi * u * ‖x - y‖ ^ 2) ∂H.probMeasure =
        H.vol⁻¹ * rowIntegral H.volMeasure H.basePoint u := by
      have hmem : ∀ᵐ x ∂H.probMeasure, x ∈ H.carrier := by rw [ae_iff]; exact probMeasure_compl_zero H
      filter_upwards [hmem] with x hx
      rw [integral_probMeasure, ← rowIntegral_eq_basePoint H hx u]
      rfl
    rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul]
  have hF : Integrable F ((H.probMeasure.prod H.probMeasure).prod (volume.restrict (Set.Ioi (0 : ℝ)))) := by
    refine (integrable_prod_iff' hFm.aestronglyMeasurable).mpr ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hu0 : (0 : ℝ) < u := hu
      exact (hexp u hu0).const_mul (u ^ (s / 2 - 1))
    · refine (hJ.const_mul H.vol⁻¹).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hu0 : (0 : ℝ) < u := hu
      have h1 : ∀ p : Euc m × Euc m, ‖F (p, u)‖ =
          u ^ (s / 2 - 1) * Real.exp (-Real.pi * u * ‖p.1 - p.2‖ ^ 2) := fun p =>
        Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hu0.le _) (Real.exp_pos _).le)
      simp only [h1]
      rw [integral_const_mul, hrow u hu0]
      ring
  have hK : 0 < mellinK (s / 2) := div_pos (Real.rpow_pos_of_pos Real.pi_pos _) (Real.Gamma_pos_of_pos hq0)
  have hdiag : ∀ᵐ p ∂(H.probMeasure.prod H.probMeasure), p.1 ≠ p.2 := by
    have hmeas : MeasurableSet {p : Euc m × Euc m | p.1 = p.2} := measurableSet_eq_fun measurable_fst measurable_snd
    rw [ae_iff]
    simp only [not_not]
    rw [Measure.measure_prod_null hmeas]
    refine Eventually.of_forall fun x => ?_
    have hset : Prod.mk x ⁻¹' {p : Euc m × Euc m | p.1 = p.2} = {x} := by
      ext y; exact eq_comm
    show H.probMeasure (Prod.mk x ⁻¹' {p : Euc m × Euc m | p.1 = p.2}) = 0
    rw [hset]
    rw [HomogeneousManifold.probMeasure, Measure.smul_apply, volMeasure_singleton_zero H (by omega) x, smul_zero]
  refine (hF.integral_prod_left.const_mul (mellinK (s / 2))).congr ?_
  filter_upwards [hdiag] with p hp
  have hm := (mellin_rpow_pos hq0 (norm_pos_iff.mpr (sub_ne_zero.mpr hp))).2
  rw [show -2 * (s / 2) = -s by ring] at hm
  exact hm.symm

/-- The double integral `I_s(M)` converges for `0 < s < d`. -/
theorem integrable_riesz_surfaceProb (hs : IsSmoothSubmanifold d M) (hh : IsExtrinsicallyHomogeneous M)
    (hc : IsCompact M) (hne : M.Nonempty) (hd : 2 ≤ d) {s : ℝ} (hs0 : 0 < s) (hsd : s < d) :
    Integrable (fun p : Euc m × Euc m => ‖p.1 - p.2‖ ^ (-s)) ((surfaceProb d M).prod (surfaceProb d M)) := by
  obtain ⟨𝔾, Φ, H, hcar, hvol, hv, -, -, -, -⟩ := exists_homogeneousManifold (by omega) hs hh hc hne
  subst hcar
  rw [← H.probMeasure_eq hvol]
  exact integrable_rieszKernel H hd hs0 hsd

/-- **Theorem 1.4 (1).** Given the published universal optimality of `Λ` (`huo`), the expansion of the optimal
energy at the critical exponent `s = d`. The constant `C_{d,d}(M)` is the limit of `I_s(M) + A^(-s/d) Z_Λ(s)` as
`s` tends to `d` from below. The double integral `I_s(M)` converges for `0 < s < d`. -/
theorem critical_energy (hs : IsSmoothSubmanifold d M) (hh : IsExtrinsicallyHomogeneous M)
    (hc : IsCompact M) (hne : M.Nonempty) {Λ : UnitLattice d} (hΛ : IsMagicLattice d Λ)
    (huo : GaussianUniversalOptimality Λ) :
    (∀ s : ℝ, 0 < s → s < d → Integrable (fun p : Euc m × Euc m => ‖p.1 - p.2‖ ^ (-s))
      ((surfaceProb d M).prod (surfaceProb d M))) ∧
    ∃ C : ℝ,
      Tendsto (fun s : ℝ => contRieszEnergy (surfaceProb d M) s +
        surfaceArea d M ^ (-s / (d : ℝ)) * Λ.epsteinZeta s) (𝓝[<] (d : ℝ)) (𝓝 C) ∧
      Tendsto (fun N : ℕ => (optRieszEnergy M (d : ℝ) N -
        unitBallVol d / surfaceArea d M * (N : ℝ) ^ 2 * Real.log N) / (N : ℝ) ^ 2) atTop (𝓝 C) := by
  have hd := hΛ.two_le
  refine ⟨fun s hs0 hsd => integrable_riesz_surfaceProb hs hh hc hne hd hs0 hsd, ?_⟩
  obtain ⟨𝔾, Φ, H, hcar, hvol, hv, -, -, -, -⟩ := exists_homogeneousManifold (by omega) hs hh hc hne
  subst hcar
  have h1 := pole_cancellation_tendsto H Λ hd
  have h2 := critical_asymptotic Λ H hΛ huo
  rw [H.probMeasure_eq hvol, hv] at h1
  rw [hv] at h2
  exact ⟨_, h1, h2⟩

/-- **Theorem 1.4 (2).** Given the published universal optimality of `Λ` (`huo`), the optimal energy for
`s > d`. The Epstein zeta function is the convergent sum
of `‖v‖^(-s)` over the nonzero lattice vectors. -/
theorem hypersingular_energy (hs : IsSmoothSubmanifold d M) (hh : IsExtrinsicallyHomogeneous M)
    (hc : IsCompact M) (hne : M.Nonempty) {Λ : UnitLattice d} (hΛ : IsMagicLattice d Λ)
    (huo : GaussianUniversalOptimality Λ) {s : ℝ} (hsd : (d : ℝ) < s) :
    Tendsto (fun N : ℕ => optRieszEnergy M s N / (N : ℝ) ^ (1 + s / (d : ℝ))) atTop
      (𝓝 (surfaceArea d M ^ (-s / (d : ℝ)) * Λ.epsteinZetaDirect s)) := by
  have hd := hΛ.two_le
  obtain ⟨𝔾, Φ, H, hcar, hvol, hv, -, -, -, -⟩ := exists_homogeneousManifold (by omega) hs hh hc hne
  subst hcar
  have h1 := hypersingular_asymptotic Λ H hΛ huo hsd
  rw [epsteinZeta_eq_direct Λ hd hsd] at h1
  have hA : 0 < H.vol ^ (-s / (d : ℝ)) := Real.rpow_pos_of_pos H.vol_pos _
  have h2 := h1.const_mul (H.vol ^ (-s / (d : ℝ)))
  rw [hv] at h2 hA
  refine h2.congr fun N => ?_
  change surfaceArea d H.carrier ^ (-s / (d : ℝ)) * _ = _
  change 0 < surfaceArea d H.carrier ^ (-s / (d : ℝ)) at hA
  change surfaceArea d H.carrier ^ (-s / (d : ℝ)) * (optRieszEnergy H.carrier s N /
    (surfaceArea d H.carrier ^ (-s / (d : ℝ)) * (N : ℝ) ^ (1 + s / (d : ℝ)))) = _
  rw [mul_div_assoc', mul_div_mul_left _ _ hA.ne']

end SphericalCrystallization
