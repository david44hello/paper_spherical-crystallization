-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SphericalCrystallization.Core.Basic

@[expose] public section

namespace SphericalCrystallization

open scoped BigOperators Topology ENNReal Matrix Classical
open MeasureTheory Filter

/-- Target 01 (Lemmas 2.1 core, 2.3, and Bochner positivity eq. (3.2)):
(1) Lower-triangular volume-normalizing Jacobian identity (`det DΦ = J`, eq. 2.3) and
    segment-integral `(1 + ε)`-bi-Lipschitz chordal bound (eqs. 2.4--2.5);
(2) Basepoint independence, global upper bound `b(u) ≤ C₀ min(1, u^(-d/2))`, short-time
    asymptotic `b(u) = u^(-d/2)(1 + O(u⁻¹))`, and uniform compact convergence
    `B_N(t) → t^(-d/2)` of the Gaussian row integral on any extrinsically homogeneous
    `d`-manifold `M ⊂ ℝ^m` (`d ≥ 2`);
(3) Bochner nonnegativity `D_N(t) ≥ 0` and `H_N(t) ≥ 1` for every finite configuration
    on `M` and every `t > 0`. -/
theorem t01_charts_row_integral_and_bochner :
    (∀ (d : ℕ) (hd : 0 < d) (A : Matrix (Fin d) (Fin d) ℝ) (J : ℝ),
      (∀ i j : Fin d, i < j → A i j = 0) →
      (∀ i : Fin d, i.1 + 1 < d → A i i = 1) →
      (∀ i : Fin d, i.1 + 1 = d → A i i = J) →
      A.det = J) ∧
    (∀ (d m : ℕ) (ε : ℝ) (ψ : Euc d → Euc m) (ι₀ : Euc d →L[ℝ] Euc m) (a : ℝ),
      0 < ε → ε < 1 / 2 → 0 < a →
      (∀ w : Euc d, ‖ι₀ w‖ = ‖w‖) →
      ContDiff ℝ 1 ψ →
      (∀ w : Euc d, (∀ r : Fin d, |w r| ≤ 2 * a) →
        ‖fderiv ℝ ψ w - ι₀‖ ≤ ε / (1 + ε)) →
      ∀ w w' : Euc d,
        (∀ r : Fin d, |w r| ≤ 2 * a) → (∀ r : Fin d, |w' r| ≤ 2 * a) →
        (1 + ε)⁻¹ * ‖w - w'‖ ≤ ‖ψ w - ψ w'‖ ∧ ‖ψ w - ψ w'‖ ≤ (1 + ε) * ‖w - w'‖) ∧
    (∀ (d m : ℕ) (M : HomogeneousManifold d m), 2 ≤ d →
      (∀ x ∈ M.carrier, ∀ u : ℝ, 0 < u →
        rowIntegral M.volMeasure x u = rowIntegral M.volMeasure M.basePoint u) ∧
      (∃ C₀ : ℝ, 0 < C₀ ∧
        (∀ u : ℝ, 0 < u →
          rowIntegral M.volMeasure M.basePoint u ≤
            C₀ * min 1 (u ^ (-(d : ℝ) / 2))) ∧
        (∀ N : ℕ, 2 ≤ N → ∀ t : ℝ, 0 < t →
          gaussB M.volMeasure M.basePoint M.vol d N t ≤
            C₀ * min (N : ℝ) (t ^ (-(d : ℝ) / 2)))) ∧
      (∃ C₁ u₀ : ℝ, 0 < C₁ ∧ 0 < u₀ ∧
        ∀ u : ℝ, u₀ ≤ u →
          |rowIntegral M.volMeasure M.basePoint u - u ^ (-(d : ℝ) / 2)| ≤
            C₁ * u ^ (-(d : ℝ) / 2 - 1)) ∧
      (∀ a b : ℝ, 0 < a → a ≤ b →
        ∀ η : ℝ, 0 < η →
          ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ t ∈ Set.Icc a b,
            |gaussB M.volMeasure M.basePoint M.vol d N t - t ^ (-(d : ℝ) / 2)| ≤ η)) ∧
    (∀ (d m N : ℕ) (M : HomogeneousManifold d m) (X : Config M.carrier N) (t : ℝ),
      2 ≤ d → 2 ≤ N → 0 < t →
      0 ≤ gaussD M.volMeasure M.basePoint M.vol d X.1 t ∧
      1 ≤ gaussH M.vol d X.1 t) := by
  sorry

/-- Target 02 (Lemma 3.2, eqs. (3.12)--(3.19) and eq. (1.11)):
(1) All five exact Mellin identities for `E_s(X_N)` (`s > d`, `0 < s < d`, `-2 < s < 0`,
    critical `s = d`) and `E_log(X_N)` on any `HomogeneousManifold d m` (`d ≥ 2`);
(2) Gaussian Poisson summation `Θ_Λ(t) = t^(-d/2) Θ_{Λ^*}(t⁻¹)` and exact Epstein zeta
    identities (`s > d`, `0 < s < d`, `-2 < s < 0`, and derivative `Z'_Λ(0)`) for every
    `UnitLattice d` (`d ≥ 2`);
(3) Exact analytic-continuation pole-cancellation limit
    `lim_{s → d⁻} [I_s(M) + A^(-s/d) Z_Λ(s)] = C_{d,d}(M) = (K(p)/A)(c_M + j_Λ - log A / p)`. -/
theorem t02_exact_mellin_identities_and_pole_cancellation :
    (∀ (d m N : ℕ) (M : HomogeneousManifold d m) (X : Config M.carrier N),
      2 ≤ d → 2 ≤ N →
      (∀ s : ℝ, (d : ℝ) < s →
        rieszEnergy s X.1 =
          M.vol ^ (-s / (d : ℝ)) * (N : ℝ) ^ (1 + s / (d : ℝ)) * mellinK (s / 2) *
            ∫ t in Set.Ioi (0 : ℝ), t ^ (s / 2 - 1) * (gaussH M.vol d X.1 t - 1)) ∧
      (∀ s : ℝ, 0 < s → s < (d : ℝ) →
        rieszEnergy s X.1 - contRieszEnergy M.probMeasure s * (N : ℝ) ^ 2 =
          M.vol ^ (-s / (d : ℝ)) * (N : ℝ) ^ (1 + s / (d : ℝ)) * mellinK (s / 2) *
            ∫ t in Set.Ioi (0 : ℝ),
              t ^ (s / 2 - 1) * (gaussD M.volMeasure M.basePoint M.vol d X.1 t - 1)) ∧
      (∀ s : ℝ, -2 < s → s < 0 →
        rieszEnergy s X.1 - contRieszEnergy M.probMeasure s * (N : ℝ) ^ 2 =
          M.vol ^ (-s / (d : ℝ)) * (N : ℝ) ^ (1 + s / (d : ℝ)) * mellinK (s / 2) *
            ∫ t in Set.Ioi (0 : ℝ),
              t ^ (s / 2 - 1) * gaussD M.volMeasure M.basePoint M.vol d X.1 t) ∧
      (logEnergy X.1 - contLogEnergy M.probMeasure * (N : ℝ) ^ 2 +
          (1 / (d : ℝ)) * (N : ℝ) * Real.log (N : ℝ) -
          (Real.log M.vol / (d : ℝ)) * (N : ℝ) =
        ((N : ℝ) / 2) * ∫ t in Set.Ioi (0 : ℝ),
          (gaussD M.volMeasure M.basePoint M.vol d X.1 t - 1 + Real.exp (-Real.pi * t)) / t)) ∧
    (∀ (d m : ℕ) (M : HomogeneousManifold d m), 2 ≤ d →
      ∃ rem : ℕ → ℝ, Tendsto rem atTop (nhds 0) ∧
        ∀ (N : ℕ) (X : Config M.carrier N), 2 ≤ N →
          rieszEnergy (d : ℝ) X.1 =
            (unitBallVol d / M.vol) * (N : ℝ) ^ 2 * Real.log (N : ℝ) +
            (mellinK ((d : ℝ) / 2) / M.vol) * (N : ℝ) ^ 2 *
              (manifoldCritConst M.volMeasure M.basePoint d -
                Real.log M.vol / ((d : ℝ) / 2) + rem N +
                (∫ t in Set.Ioc (0 : ℝ) 1,
                  t ^ ((d : ℝ) / 2 - 1) *
                    (gaussD M.volMeasure M.basePoint M.vol d X.1 t - 1)) +
                (∫ t in Set.Ioi (1 : ℝ),
                  t ^ ((d : ℝ) / 2 - 1) * (gaussH M.vol d X.1 t - 1)))) ∧
    (∀ (d : ℕ) (Λ : UnitLattice d), 2 ≤ d →
      (∀ t : ℝ, 0 < t → Λ.thetaSeries t = t ^ (-(d : ℝ) / 2) * Λ.dual.thetaSeries t⁻¹) ∧
      (∀ s : ℝ, (d : ℝ) < s → Λ.epsteinZeta s = Λ.epsteinZetaDirect s) ∧
      (∀ s : ℝ, 0 < s → s < (d : ℝ) →
        Λ.epsteinZeta s = mellinK (s / 2) *
          ∫ t in Set.Ioi (0 : ℝ),
            t ^ (s / 2 - 1) * (Λ.thetaSeries t - 1 - t ^ (-(d : ℝ) / 2))) ∧
      (∀ s : ℝ, -2 < s → s < 0 →
        Λ.epsteinZeta s = mellinK (s / 2) *
          ∫ t in Set.Ioi (0 : ℝ),
            t ^ (s / 2 - 1) * (Λ.thetaSeries t - t ^ (-(d : ℝ) / 2))) ∧
      HasDerivAt Λ.epsteinZeta Λ.epsteinZetaDerivZero 0) ∧
    (∀ (d m : ℕ) (M : HomogeneousManifold d m) (Λ : UnitLattice d), 2 ≤ d →
      Tendsto
        (fun s : ℝ => contRieszEnergy M.probMeasure s + M.vol ^ (-s / (d : ℝ)) * Λ.epsteinZeta s)
        (𝓝[<] (d : ℝ))
        (nhds (criticalEnergyConst M.volMeasure M.basePoint M.vol Λ))) := by
  sorry

/-- Target 03 (Propositions 3.1 and 3.3, eqs. (3.3), (3.31)--(3.40)):
Given Euclidean Gaussian universal optimality of `Λ_d` (`d ∈ {2, 8, 24}`):
(1) Simultaneous padded-box periodization yields `liminf_{N → ∞} H_N(t) ≥ Θ_{Λ_d}(t)`
    for every sequence `(X_N)` on `M` and every `t > 0` without assuming equidistribution;
(2) Universal energy lower bounds (and upper bound for `-2 < s < 0`) in all five regimes;
(3) Any sequence `(X_N)` whose energy attains the universal asymptotic constant in any of
    the five regimes satisfies pointwise Gaussian saturation `H_N(t) → Θ_{Λ_d}(t)` for all
    `t > 0` and vague convergence of off-diagonal radial pair-count measures `ν_N → ν_{Λ_d}`
    against every compactly supported continuous test on `[0, ∞)`. -/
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
  sorry

/-- Target 04 (Theorem 1.2, Lemmas 4.1--4.2, and Proposition 4.3, eqs. (1.10)--(1.12)):
(1) Exact mixed-Hessian double-difference integral formula for `G_t(x, y) = exp(-π t ‖x - y‖^2)`
    (eqs. 4.11--4.12);
(2) Sharp critical Riesz energy asymptotic (`s = d`, Brauchart--Hardin--Saff Conjecture 5 with
    remainder `o(N^2)`): `E_d(M; N) = (ω_d / A) N^2 log N + C_{d,d}(M) N^2 + o(N^2)`;
(3) Sharp hypersingular Riesz energy asymptotic (`s > d`):
    `E_s(M; N) = A^(-s/d) Z_{Λ_d}(s) N^(1 + s/d) + o(N^(1 + s/d))`;
(4) Exact `S^2` specialization: `ω_2 = π`, `ω_2 / (4π) = 1/4`, and `I_s(S^2) = 2^(1 - s) / (2 - s)`
    for `0 < s < 2`. -/
theorem t04_critical_and_hypersingular_asymptotics :
    (∀ (m : ℕ) (t : ℝ) (y₁ y₂ w z : Euc m), 0 < t →
      Real.exp (-Real.pi * t * ‖y₁ - y₂‖ ^ 2) - Real.exp (-Real.pi * t * ‖y₁ - z‖ ^ 2) -
        Real.exp (-Real.pi * t * ‖w - y₂‖ ^ 2) + Real.exp (-Real.pi * t * ‖w - z‖ ^ 2) =
      ∫ u in Set.Icc (0 : ℝ) 1, ∫ v in Set.Icc (0 : ℝ) 1,
        (2 * Real.pi * t * @inner ℝ _ _ (w - y₁) (z - y₂) -
          4 * Real.pi ^ 2 * t ^ 2 *
            @inner ℝ _ _ (w - y₁) ((y₁ + u • (w - y₁)) - (y₂ + v • (z - y₂))) *
            @inner ℝ _ _ (z - y₂) ((y₁ + u • (w - y₁)) - (y₂ + v • (z - y₂)))) *
          Real.exp (-Real.pi * t * ‖(y₁ + u • (w - y₁)) - (y₂ + v • (z - y₂))‖ ^ 2)) ∧
    (∀ (d m : ℕ) (Λ : UnitLattice d) (M : HomogeneousManifold d m),
      IsMagicLattice d Λ → GaussianUniversalOptimality Λ →
      Tendsto
        (fun N : ℕ =>
          (optRieszEnergy M.carrier (d : ℝ) N -
            (unitBallVol d / M.vol) * (N : ℝ) ^ 2 * Real.log (N : ℝ)) / (N : ℝ) ^ 2)
        atTop
        (nhds (criticalEnergyConst M.volMeasure M.basePoint M.vol Λ)) ∧
      (∀ s : ℝ, (d : ℝ) < s →
        Tendsto
          (fun N : ℕ =>
            optRieszEnergy M.carrier s N /
              (M.vol ^ (-s / (d : ℝ)) * (N : ℝ) ^ (1 + s / (d : ℝ))))
          atTop
          (nhds (Λ.epsteinZeta s)))) ∧
    (unitBallVol 2 = Real.pi ∧
      unitBallVol 2 / (4 * Real.pi) = 1 / 4 ∧
      ∀ s : ℝ, 0 < s → s < 2 →
        (1 / 2 : ℝ) * ∫ t in Set.Icc (-1 : ℝ) 1, (Real.sqrt (2 * (1 - t))) ^ (-s) =
          (2 : ℝ) ^ (1 - s) / (2 - s)) := by
  sorry

/-- Target 05 (Lemmas 5.1 and 5.2, eqs. (5.2)--(5.10), 100% unconditional):
(1) For every `d ≥ 2` and `m₀ ≥ 2`, the monic integer polynomial
    `P_{m₀}(X) = ∏_{j=1}^d (X - 2 m₀ j) - 2` is irreducible over `ℚ` (Eisenstein at `p = 2`)
    and has `d` distinct real roots;
(2) Density in `SL_d^±(ℝ)` of unit-covolume lattices `Γ ⊂ ℝ^d` whose dual lattice `Γ^*`
    obeys a uniform coordinate-product floor `∏_{j=1}^d |k_j| ≥ c_Γ > 0` for all `k ∈ Γ^* \ {0}`;
(3) Uniform polylogarithmic box discrepancy `|#((α Γ + x) ∩ B) - α^(-d) |B|| ≤ C_1 log^d(2 T)`
    for all `T ≥ 2`, `α ≥ 1`, `x ∈ ℝ^d`, and axis-aligned boxes `B` of side lengths in `[0, T]`. -/
theorem t05_dual_lattice_floor_and_box_discrepancy :
    (∀ (d m₀ : ℕ), 2 ≤ d → 2 ≤ m₀ →
      let P : Polynomial ℤ :=
        (∏ j : Fin d, (Polynomial.X - Polynomial.C (2 * (m₀ : ℤ) * ((j.1 : ℤ) + 1)))) -
          Polynomial.C 2
      Irreducible (Polynomial.map (Int.castRingHom ℚ) P) ∧
      ∃ r : Fin d → ℝ, StrictMono r ∧
        ∀ j : Fin d, Polynomial.aeval (r j) P = 0) ∧
    (∀ (d : ℕ) (B : Matrix (Fin d) (Fin d) ℝ) (ε : ℝ),
      2 ≤ d → |B.det| = 1 → 0 < ε →
      ∃ (Γ : UnitLattice d) (cΓ : ℝ), 0 < cΓ ∧
        (∀ i j : Fin d, |Γ.basis i j - B i j| < ε) ∧
        (∀ n : Fin d → ℤ, n ≠ 0 → cΓ ≤ ∏ j : Fin d, |(Γ.dual.point n) j|)) ∧
    (∀ (d : ℕ) (Γ : UnitLattice d) (cΓ : ℝ),
      2 ≤ d → 0 < cΓ →
      (∀ n : Fin d → ℤ, n ≠ 0 → cΓ ≤ ∏ j : Fin d, |(Γ.dual.point n) j|) →
      ∃ C₁ : ℝ, 0 < C₁ ∧
        ∀ (T α : ℝ) (x : Euc d) (a b : Fin d → ℝ),
          2 ≤ T → 1 ≤ α →
          (∀ j : Fin d, 0 ≤ b j - a j ∧ b j - a j ≤ T) →
          |((Set.ncard { n : Fin d → ℤ |
              ∀ j : Fin d, a j ≤ α * (Γ.point n) j + x j ∧
                α * (Γ.point n) j + x j ≤ b j } : ℝ) -
            α ^ (-(d : ℝ)) * ∏ j : Fin d, (b j - a j))| ≤
            C₁ * (Real.log (2 * T)) ^ d) := by
  sorry

/-- Target 06 (Theorem 1.3, Lemmas 5.3--5.5, and Theorem 5.6, eqs. (1.13)--(1.14), (5.19)):
(1) Exact 1D integration-by-parts identity for finite atomic minus Lebesgue signed measures
    (base step of eq. 5.19);
(2) Theorem 1.3(1): Exact second-order subcritical Riesz energy on every compact smooth
    extrinsically homogeneous `d`-manifold `M` (`d ∈ {2, 8, 24}`, `-2 < s < d`, `s ≠ 0`):
    `E_s(M; N) = I_s(M) N^2 + A^(-s/d) Z_{Λ_d}(s) N^(1 + s/d) + o(N^(1 + s/d))`;
(3) Theorem 1.3(2): Exact second-order logarithmic energy on every such `M`:
    `E_log(M; N) = W_log(M) N^2 - (1/d) N log N + ((1/d) log A + Z'_{Λ_d}(0)) N + o(N)`. -/
theorem t06_double_box_ibp_and_subcritical_log_asymptotics :
    (∀ (a b : ℝ) (f f' : ℝ → ℝ) (P : Finset ℝ),
      a ≤ b → (∀ p ∈ P, p ∈ Set.Icc a b) →
      ContinuousOn f' (Set.Icc a b) →
      (∀ x ∈ Set.Icc a b, HasDerivAt f (f' x) x) →
      (∑ p ∈ P, f p) - (∫ x in Set.Icc a b, f x) =
        f b * ((P.card : ℝ) - (b - a)) -
          ∫ x in Set.Icc a b, f' x * (((P.filter (fun p => p ≤ x)).card : ℝ) - (x - a))) ∧
    (∀ (d m : ℕ) (Λ : UnitLattice d) (M : HomogeneousManifold d m),
      IsMagicLattice d Λ → GaussianUniversalOptimality Λ →
      (∀ s : ℝ, -2 < s → s < (d : ℝ) → s ≠ 0 →
        Tendsto
          (fun N : ℕ =>
            (optRieszEnergy M.carrier s N - contRieszEnergy M.probMeasure s * (N : ℝ) ^ 2) /
              (M.vol ^ (-s / (d : ℝ)) * (N : ℝ) ^ (1 + s / (d : ℝ))))
          atTop
          (nhds (Λ.epsteinZeta s))) ∧
      Tendsto
        (fun N : ℕ =>
          (optLogEnergy M.carrier N - contLogEnergy M.probMeasure * (N : ℝ) ^ 2 +
            (1 / (d : ℝ)) * (N : ℝ) * Real.log (N : ℝ)) / (N : ℝ))
        atTop
        (nhds (Real.log M.vol / (d : ℝ) + Λ.epsteinZetaDerivZero))) := by
  sorry

/-- Target 07 (Theorem 1.1(1), Lemma 6.1, Lemma 6.3 algebraic rigidity & `d = 2` uniqueness,
and Lemma 6.4):
(1) Macroscopic uniform distribution: every near-optimal sequence `(X_N)` for any `s > -2`
    or logarithmic energy converges weakly to `σ_M`;
(2) Even-integral lattice covolume bound (`det P ≥ 1`, and `det P ≥ 3` in `d = 2` since
    `det P ≡ 0 or 3 (mod 4)`) and unconditional `d = 2` binary quadratic-form uniqueness:
    every unit-covolume lattice `L ⊂ ℝ^2` with `3^(1/4) L` even-integral is isometric to `Λ_2`
    (no `[Ope26a]` uniqueness input used);
(3) In `d ∈ {8, 24}`, given `[CKMRV22]` lattice uniqueness (`GaussianPeriodicUniqueness Λ`),
    any random unit-covolume lattice with expected theta energy `≤ Θ_Λ(t)` is a.s. isometric to `Λ`. -/
theorem t07_macroscopic_equidistribution_and_even_lattice_rigidity :
    (∀ (d m : ℕ) (Λ : UnitLattice d) (M : HomogeneousManifold d m)
      (X : ∀ N : ℕ, Config M.carrier N),
      IsMagicLattice d Λ → GaussianUniversalOptimality Λ → NearOptimalAny M.carrier d X →
      ∀ f : Euc m → ℝ, Continuous f →
        Tendsto
          (fun N : ℕ => (1 / (N : ℝ)) * ∑ i : Fin N, f ((X N).1 i))
          atTop
          (nhds (∫ x, f x ∂M.probMeasure))) ∧
    (∀ (a b c : ℤ), Even a → Even c → 0 < a → a ≤ c → 2 * |b| ≤ a → a * c - b ^ 2 = 3 →
      a = 2 ∧ (b = 1 ∨ b = -1) ∧ c = 2) ∧
    (∀ (L : UnitLattice 2),
      (∀ n : Fin 2 → ℤ, ∃ k : ℤ, ‖evenScale 2 • L.point n‖ ^ 2 = 2 * (k : ℝ)) →
      L.IsIsometric triangularLattice) ∧
    (∀ (d : ℕ) (B : Matrix (Fin d) (Fin d) ℝ),
      MagicDim d → B.det ≠ 0 →
      (∀ j : Fin d, ∃ k : ℤ,
        ‖evenScale d • (EuclideanSpace.equiv (Fin d) ℝ).symm (fun i => B i j)‖ ^ 2 =
          2 * (k : ℝ)) →
      (∀ j₁ j₂ : Fin d, ∃ k : ℤ,
        @inner ℝ _ _
          (evenScale d • (EuclideanSpace.equiv (Fin d) ℝ).symm (fun i => B i j₁))
          (evenScale d • (EuclideanSpace.equiv (Fin d) ℝ).symm (fun i => B i j₂)) =
          (k : ℝ)) →
      (1 : ℝ) ≤ |B.det|) ∧
    (∀ (d : ℕ) (Λ : UnitLattice d) (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω)
      [IsProbabilityMeasure μ] (L : Ω → UnitLattice d) (t : ℝ),
      (d = 8 ∨ d = 24) → IsMagicLattice d Λ → GaussianPeriodicUniqueness Λ → 0 < t →
      Integrable (fun ω => (L ω).thetaSeries t) μ →
      (∫ ω, (L ω).thetaSeries t ∂μ) ≤ Λ.thetaSeries t →
      ∀ᵐ ω ∂μ, (L ω).IsIsometric Λ) := by
  sorry

/-- Target 08 (Theorem 1.1(2), Lemmas 6.2, 6.3, 6.5, and Theorem 6.7, eqs. (1.7)--(1.8), (6.16)):
For every `d ∈ {2, 8, 24}`, `M : HomogeneousManifold d m`, and every near-optimal sequence `(X_N)`
for any Riesz exponent `s > -2` (`s ≠ 0`) or logarithmic energy, there exist `T_N → ∞` outside
the shell set `𝒮 = {‖v‖ : v ∈ Λ_d \ {0}}` with `T_N = o(R^(1/2))`, tolerances `δ_N → 0`, and
exceptional sets `E_N ⊂ Fin N` with `#E_N / N → 0` such that eventually for every `i ∉ E_N`:
the intrinsic and chordal `T_N`-windows coincide, and there exist `O_i ∈ O(d)` and a bijection
matching the rescaled local window to `O_i Λ_d ∩ B(0, T_N)` within `δ_N` simultaneously in
normal coordinates and in orthogonal tangent-projected coordinates. -/
theorem t08_universal_local_lattice_crystallization
    (d m : ℕ) (Λ : UnitLattice d) (M : HomogeneousManifold d m)
    (X : ∀ N : ℕ, Config M.carrier N)
    (hmag : IsMagicLattice d Λ)
    (huo : GaussianUniversalOptimality Λ)
    (huniq : d ≠ 2 → GaussianPeriodicUniqueness Λ)
    (hnear : NearOptimalAny M.carrier d X) :
    ∃ (T δ : ℕ → ℝ) (E : ∀ N : ℕ, Finset (Fin N)),
      Tendsto T atTop atTop ∧
      (∀ N : ℕ, T N ∉ Λ.shellRadii) ∧
      Tendsto (fun N : ℕ => T N / Real.sqrt (microScale M.vol d N)) atTop (nhds 0) ∧
      Tendsto δ atTop (nhds 0) ∧
      (∀ N : ℕ, 0 < δ N) ∧
      Tendsto (fun N : ℕ => ((E N).card : ℝ) / (N : ℝ)) atTop (nhds 0) ∧
      ∀ᶠ N : ℕ in atTop, ∀ i : Fin N, i ∉ E N →
        M.intrinsicWindowIdx (X N).1 (T N) i = M.chordalWindowIdx (X N).1 (T N) i ∧
        (∀ j ∈ M.intrinsicWindowIdx (X N).1 (T N) i,
          (M.geodDist ((X N).1 i) ((X N).1 j)).toReal < T N / microScale M.vol d N ∧
          microScale M.vol d N * ‖(X N).1 i - (X N).1 j‖ < T N) ∧
        ∃ (O : Euc d ≃ₗᵢ[ℝ] Euc d) (φ : Fin N → (Fin d → ℤ)),
          φ i = 0 ∧
          Set.InjOn φ (M.intrinsicWindowIdx (X N).1 (T N) i : Set (Fin N)) ∧
          φ '' (M.intrinsicWindowIdx (X N).1 (T N) i : Set (Fin N)) =
            { n : Fin d → ℤ | ‖Λ.point n‖ ≤ T N } ∧
          ∀ j ∈ M.intrinsicWindowIdx (X N).1 (T N) i,
            ‖microScale M.vol d N • M.invExp ((X N).1 i) ((X N).1 j) - O (Λ.point (φ j))‖ ≤ δ N ∧
            ‖microScale M.vol d N • M.tanProj ((X N).1 i) ((X N).1 j - (X N).1 i) -
              O (Λ.point (φ j))‖ ≤ δ N := by
  sorry

/-- Target 09 (Theorem 1.1(3)--(4), Lemma 6.6, and Corollary 6.8, eqs. (1.9), (6.19)--(6.25)):
(1) Resolution of Gruber's (2000, §7.1) hexagonal crystallization conjecture on `S^2` and every
    compact smooth extrinsically homogeneous 2-manifold `M` of area `A`: for every near-optimal
    sequence `(X_N)` for any Riesz exponent `s > -2` or log energy, outside `o(N)` exceptions
    every point satisfies Gruber's exact closed-`1.1 σ_N`-ball 6-neighbor regular hexagonal
    pattern in both intrinsic geodesic distance `ϱ_M` and chordal distance `‖x - y‖`, with
    `σ_N = √(8π / (√3 N))` on `S^2` and exact spherical identity `ϱ_{S^2}(x, y) = 2 arcsin(‖x - y‖ / 2)`;
(2) Stolarsky's invariance principle on `S^d` (`d ≥ 2`): exact identity
    `𝒟_2(X_N)^2 - 𝒟_2^*(N)^2 = (κ_d / N^2)(E_{-1}(S^d; N) - E_{-1}(X_N))`;
(3) Crystallization of optimal `L^2` spherical-cap discrepancy configurations on `S^d`
    (`d ∈ {2, 8, 24}`) with gap `o(N^(-1 - 1/d))`. -/
theorem t09_gruber_hexagonal_conjecture_and_stolarsky_discrepancy :
    (∀ (m : ℕ) (M : HomogeneousManifold 2 m) (X : ∀ N : ℕ, Config M.carrier N),
      GaussianUniversalOptimality triangularLattice → NearOptimalAny M.carrier 2 X →
      ∃ (ε : ℕ → ℝ) (E : ∀ N : ℕ, Finset (Fin N)),
        Tendsto ε atTop (nhds 0) ∧ (∀ N : ℕ, 0 < ε N) ∧
        Tendsto (fun N : ℕ => ((E N).card : ℝ) / (N : ℝ)) atTop (nhds 0) ∧
        ∀ᶠ N : ℕ in atTop, ∀ i : Fin N, i ∉ E N →
          IsGruberGoodPair M.geodDist (fun x y => ‖x - y‖) (X N).1
            (gruberSpacing M.vol N) (ε N) i) ∧
    (∀ (N : ℕ), gruberSpacing (4 * Real.pi) N = Real.sqrt (8 * Real.pi / (Real.sqrt 3 * (N : ℝ)))) ∧
    (∀ x y : Euc 3, x ∈ unitSphere 2 → y ∈ unitSphere 2 →
      Real.arccos (@inner ℝ _ _ x y) = 2 * Real.arcsin (‖x - y‖ / 2)) ∧
    (∀ (d : ℕ) (σ : Measure (Euc (d + 1))) [IsProbabilityMeasure σ],
      2 ≤ d → σ (unitSphere d)ᶜ = 0 →
      (∀ U : Euc (d + 1) ≃ₗᵢ[ℝ] Euc (d + 1), Measure.map U σ = σ) →
      (∀ (N : ℕ) (X : Config (unitSphere d) N), 2 ≤ N →
        l2CapDiscrepancySq d σ X.1 =
          stolarskyKappa d * (contRieszEnergy σ (-1) - (1 / (N : ℝ) ^ 2) * rieszEnergy (-1) X.1) ∧
        l2CapDiscrepancySq d σ X.1 - optL2CapDiscrepancySq d σ N =
          (stolarskyKappa d / (N : ℝ) ^ 2) *
            (optRieszEnergy (unitSphere d) (-1) N - rieszEnergy (-1) X.1))) ∧
    (∀ (d : ℕ) (Λ : UnitLattice d) (M : HomogeneousManifold d (d + 1))
      (X : ∀ N : ℕ, Config M.carrier N),
      IsMagicLattice d Λ → GaussianUniversalOptimality Λ →
      (d ≠ 2 → GaussianPeriodicUniqueness Λ) →
      M.carrier = unitSphere d →
      (∀ U : Euc (d + 1) ≃ₗᵢ[ℝ] Euc (d + 1), Measure.map U M.probMeasure = M.probMeasure) →
      Tendsto
        (fun N : ℕ =>
          (l2CapDiscrepancySq d M.probMeasure (X N).1 -
            optL2CapDiscrepancySq d M.probMeasure N) * (N : ℝ) ^ (1 + 1 / (d : ℝ)))
        atTop (nhds 0) →
      NearOptimalRiesz M.carrier d (-1) X) := by
  sorry

/-- Target 10 (Proposition 1.4 and Proposition 7.1, eqs. (7.1)--(7.4), 100% unconditional):
Refutation of Gruber's (2000, §7.2) closed-disk equilibrium-configuration conjecture on
`D = { x ∈ ℝ^2 : ‖x‖ ≤ 1 }` with spacing `σ_N = √(2π / (√3 N))`:
(1) Logarithmic minimizers: every minimizer point lies on `∂D` (via the complex maximum
    modulus principle), so along any sequence of logarithmic minimizers and any tolerance
    `ε_N → 0`, the fraction of Gruber-good points tends to `0`;
(2) M. Riesz's Coulomb equilibrium measure `dν(y) = dy / (2π √(1 - ‖y‖^2))` is a probability
    measure on `D` with constant Coulomb potential `π/2` everywhere on `D`, is the unique
    minimizer of `ℐ(μ)` among finite-energy probability measures on `D`, and puts mass `1/2`
    on the outer annulus `√3/2 ≤ ‖y‖ ≤ 1` (`a = 1/4`), exceeding the hexagonal packing
    ceiling `√3 / (2π) < 1/2`;
(3) Coulomb minimizers: their empirical measures converge weakly to `ν`, and along any
    sequence of Coulomb minimizers and any tolerance `ε_N → 0`, eventually at least a
    strictly positive fraction `(1/2 - √3/(2π)) / 2` of particles fail Gruber's prescribed
    `σ_N`-spacing condition. -/
theorem t10_disk_counterexamples_gruber_refutation :
    (∀ (N : ℕ) (X : Config closedUnitDisk N), 2 ≤ N →
      logEnergy X.1 = optLogEnergy closedUnitDisk N →
      ∀ i : Fin N, ‖X.1 i‖ = 1) ∧
    (∀ (X : ∀ N : ℕ, Config closedUnitDisk N) (ε : ℕ → ℝ),
      (∀ N : ℕ, 2 ≤ N → logEnergy (X N).1 = optLogEnergy closedUnitDisk N) →
      Tendsto ε atTop (nhds 0) →
      Tendsto
        (fun N : ℕ =>
          ((Finset.univ.filter (fun i : Fin N =>
            IsGruberGood (fun x y => ‖x - y‖) (X N).1
              (gruberSpacing Real.pi N) (ε N) i)).card : ℝ) / (N : ℝ))
        atTop (nhds 0)) ∧
    (rieszDiskMeasure closedUnitDisk = 1 ∧
      rieszDiskMeasure closedUnitDiskᶜ = 0 ∧
      (∀ x ∈ closedUnitDisk, ∫ y, ‖x - y‖⁻¹ ∂rieszDiskMeasure = Real.pi / 2) ∧
      (∀ μ : Measure (Euc 2), IsProbabilityMeasure μ → NullSingletonClass μ → μ closedUnitDiskᶜ = 0 →
        Integrable (Function.uncurry fun x y : Euc 2 => ‖x - y‖⁻¹) (μ.prod μ) →
        Real.pi / 2 ≤ coulombEnergy2D μ ∧
          (coulombEnergy2D μ = Real.pi / 2 ↔ μ = rieszDiskMeasure)) ∧
      (rieszDiskMeasure { y : Euc 2 | Real.sqrt 3 / 2 ≤ ‖y‖ ∧ ‖y‖ ≤ 1 }).toReal = 1 / 2 ∧
      Real.sqrt 3 / (2 * Real.pi) < 1 / 2) ∧
    (∀ (X : ∀ N : ℕ, Config closedUnitDisk N) (ε : ℕ → ℝ),
      (∀ N : ℕ, 2 ≤ N → rieszEnergy 1 (X N).1 = optRieszEnergy closedUnitDisk 1 N) →
      Tendsto ε atTop (nhds 0) →
      (∀ f : Euc 2 → ℝ, Continuous f →
        Tendsto
          (fun N : ℕ => (1 / (N : ℝ)) * ∑ i : Fin N, f ((X N).1 i))
          atTop (nhds (∫ y, f y ∂rieszDiskMeasure))) ∧
      ∀ᶠ N : ℕ in atTop,
        ((Finset.univ.filter (fun i : Fin N =>
          ¬ IsGruberGood (fun x y => ‖x - y‖) (X N).1
            (gruberSpacing Real.pi N) (ε N) i)).card : ℝ) / (N : ℝ) ≥
          (1 / 2 - Real.sqrt 3 / (2 * Real.pi)) / 2) := by
  sorry

end SphericalCrystallization
