import MLEJets.Bridge.NlBetaNoisyCG_52m

/-!
# `prop:nlbeta`(c), `H₁ = {η₀}`, for a general `NlBetaFamily` under the package `NlBetaAss_52m`, on `Θ × S`

Paper: `supp/part2.tex` l.536–539 (`p ∈ Θ × H × S`, `Θ` a compact box with `ϑ₀` in its interior, `S` a compact subset
of `(0,∞)` with `σ₀²` in its interior, maximisation over `Θ × H₁ × S`), `ass:nlbeta` (l.540–560), `prop:nlbeta`(c)
(l.572–574).

* `noisyRawSet_52m Θ S n`: the local image of `Θ × S` (`{u : ϑ(n, jet u) ∈ Θ, σ₀²e^{Δₙₑuₑ/σ₀²} ∈ S}`, the model's own
  noise-variance coordinate);
* `noisyRawSet_sub_52m`, `noisyRawSet_balls_52m`: it lies in `noisyRawU κ₀ Θ` when `|log(s/σ₀²)| ≤ κ₀` on `S`, and it
  contains every ball eventually when `ϑ₀ ∈ int Θ` and `S ∈ 𝓝σ₀²`;
* **`nlbeta_c_eta0_paper_52m`**: for `P` satisfying `NlBetaAss_52m` (the paper's `ass:nlbeta` with `ass:F`), every
  envelope constant `C_* ≥ C_{*,0}` (a Lean device of the representation, not in the paper), every `κ` with
  `|log(s/σ₀²)| ≤ κ₀ < κ` on `S`: every maximiser of the likelihood over `Θ × {η₀} × S` is efficient,
  `Δₙ⁻¹(ϑ̂ − ϑ₀) = Γₙ⁻¹Zₙ + o_P(1)`. Remaining inputs: those of `nlbeta_c_eta0_G_52m` that are not in the package
  (the orders of `prop:nlbeta`(a), (V3), the truncation level, (K), `cor:far`(c), (d3), the chaos bound).
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBeta

open MeasureTheory Filter Topology Set Metric GaussianLean GaussianLean.Skeleton MLEJets.Bridge
open GaussianLean.L2Compression ProbabilityTheory
open AsymptoticStats (UnifQuadApproxOn)
open MLEJets.Bridge.P1ScoreFamily (jetΔ nc)
open scoped ENNReal Matrix
open Matrix

variable {d : ℕ}

namespace NlBetaFamily

variable {q r : ℕ} (P : NlBetaFamily q r d)
  (D2ℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ))
  (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (Δ : ℕ → Fin (q + 1) → ℝ)
  (hΔ : ∀ n a, 0 < Δ n a) (σ0sq : ℝ) (hσ : 0 < σ0sq)

/-- **The local image of `Θ × S`**: `{u : ϑ(n, jet u) ∈ Θ, σ₀²exp(Δₙₑuₑ/σ₀²) ∈ S}`. -/
def noisyRawSet_52m (Θ : Set (Fin q → ℝ)) (S : Set ℝ) (n : ℕ) : Set (P2Vec (q + 1)) :=
  {u | P.cptN L (jetΔ Δ) n (jetRest q u.ofLp) ∈ Θ ∧ σ0sq * Real.exp (nc Δ σ0sq n * u (Fin.last q)) ∈ S}

include hσ in
lemma noisyRawSet_sub_52m {Θ : Set (Fin q → ℝ)} {S : Set ℝ} {κ0 : ℝ}
    (hS : ∀ s ∈ S, |Real.log (s / σ0sq)| ≤ κ0) (n : ℕ) :
    P.noisyRawSet_52m L Δ σ0sq Θ S n ⊆ P.noisyRawU_52m L Δ σ0sq κ0 Θ n := by
  intro u hu
  refine ⟨hu.1, ?_⟩
  have h := hS _ hu.2
  rwa [mul_div_cancel_left₀ _ hσ.ne', Real.log_exp] at h

include hΔ hσ in
lemma noisyRawSet_balls_52m {Θ : Set (Fin q → ℝ)} {S : Set ℝ} (hΘ : Θ ∈ 𝓝 P.ϑ0) (hS : S ∈ 𝓝 σ0sq)
    (hΔ0 : ∀ a, Tendsto (fun n => Δ n a) atTop (𝓝 0))
    (hβL : Tendsto (fun n => Δ n (Fin.castSucc P.iβ) * L n) atTop (𝓝 0)) (T : ℝ) :
    ∀ᶠ n in atTop, closedBall (0 : P2Vec (q + 1)) T ⊆ P.noisyRawSet_52m L Δ σ0sq Θ S n := by
  obtain ⟨ρ, hρ, hΘρ⟩ := Metric.mem_nhds_iff.1 hΘ
  obtain ⟨δ, hδ, hSδ⟩ := Metric.mem_nhds_iff.1 hS
  -- `t ↦ σ₀²eᵗ` is continuous at `0`
  have hexpCts : ContinuousAt (fun t : ℝ => σ0sq * Real.exp t) 0 := by fun_prop
  obtain ⟨τ, hτ, hτδ⟩ := Metric.continuousAt_iff.1 hexpCts δ hδ
  have hc : Tendsto (fun n => nc Δ σ0sq n * max T 0) atTop (𝓝 0) := by
    have := ((hΔ0 (Fin.last q)).div_const σ0sq).mul_const (max T 0)
    simpa [nc] using this
  filter_upwards [P.cptN_near L (jetΔ Δ) (fun a => hΔ0 (Fin.castSucc a)) hβL T ρ hρ,
    hc.eventually (gt_mem_nhds hτ)] with n hn hcn u hu
  have hu' : ‖u‖ ≤ T := by simpa using hu
  refine ⟨hΘρ (hn _ ((norm_ofLp_le_52m u).trans hu')), hSδ ?_⟩
  have h1 : |u (Fin.last q)| ≤ max T 0 := by
    have := PiLp.norm_apply_le u (Fin.last q)
    rw [Real.norm_eq_abs] at this
    exact (this.trans hu').trans (le_max_left _ _)
  have hc0 : 0 ≤ nc Δ σ0sq n := div_nonneg (hΔ n _).le hσ.le
  have ht : dist (nc Δ σ0sq n * u (Fin.last q)) 0 < τ := by
    rw [dist_zero_right, Real.norm_eq_abs, abs_mul, abs_of_nonneg hc0]
    exact (mul_le_mul_of_nonneg_left h1 hc0).trans_lt hcn
  have := hτδ ht
  simpa using this

/-- **`prop:nlbeta`(c), `H₁ = {η₀}`, for a general family satisfying `ass:nlbeta` + `ass:F` (`NlBetaAss_52m`), ML over
`Θ × {η₀} × S`**: there is `C_{*,0}` such that for every envelope constant `C_* ≥ C_{*,0}`, every `κ > κ₀`
(`|log(s/σ₀²)| ≤ κ₀` on `S`), and the remaining inputs on the model `modelG_52m` (see the module doc), every
maximiser over the local image of `Θ × S` expands: `Δₙ⁻¹(ϑ̂ − ϑ₀) = Γₙ⁻¹Zₙ + o_P(1)`. -/
theorem nlbeta_c_eta0_paper_52m {Θ Θ' : Set (Fin q → ℝ)} {H H' : Set (P2Vec r)} {βlo βhi : ℝ} {γ : Fin q → ℝ}
    {γ' c C : ℝ} (h : P.NlBetaAss_52m Θ Θ' H H' βlo βhi γ γ' D2ℓ c C)
    {S : Set ℝ} (hS : S ∈ 𝓝 σ0sq) {κ0 : ℝ} (hSκ : ∀ s ∈ S, |Real.log (s / σ0sq)| ≤ κ0) :
    ∃ Cs0 : ℝ, ∀ Cs κ : ℝ, Cs0 ≤ Cs → κ0 < κ →
    ∀ (A0 : P2Atoms (q + 1) r K) (wN : ℝ → ℝ) (Cn : ℝ), (∀ t, 0 ≤ wN t) → 0 ≤ Cn →
    1 ≤ d → ∀ {D : Set (EuclideanSpace ℝ (Fin d))}, Bornology.IsBounded D → (∀ n j, xd n j ∈ D) →
    (∀ᶠ n in atTop, 0 < K n) →
    (∀ a, Tendsto (fun n => Δ n a) atTop (𝓝 0)) →
    Tendsto (fun n => Δ n (Fin.castSucc P.iβ) * L n) atTop (𝓝 0) → Tendsto L atTop atTop →
    ∀ {cE CE : ℝ}, 0 < cE →
    (∀ᶠ n in atTop, P2EigIn ((P.modelG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd Δ hΔ σ0sq hσ κ Cs A0 wN
      Cn).Γn n P.η0) cE CE) →
    ∀ {Cnz : ℝ}, ((∀ᶠ n in atTop, Δ n (Fin.last q) ^ 2 * (K n : ℝ) ≤ Cnz) ∧
      Tendsto (fun n => Δ n (Fin.last q)) atTop (𝓝 0)) →
    P.V3_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd Δ hΔ σ0sq hσ κ Cs →
    ∀ (Atr : ℕ → ℝ), (∀ᶠ n in atTop, 1 ≤ Atr n) → ∀ {Bb : ℝ},
    (∀ᶠ n in atTop, max (2 * 2 / L n) 0 * Real.log (1 + Atr n) ≤ Bb) →
    Tendsto (fun n => (K n : ℝ) * Atr n ^ ((d : ℝ) - (P.β0 + d / 2))) atTop (𝓝 0) →
    ∀ (Ds : P2Design (P.modelG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd Δ hΔ σ0sq hσ κ Cs A0 wN Cn)),
    (Ds.nlbeta → (Ds.fill ∨ Ds.locregBeta) →
      (P.modelG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd Δ hΔ σ0sq hσ κ Cs A0 wN Cn).HypK
        (P2near (P.modelG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd Δ hΔ σ0sq hσ κ Cs A0 wN Cn)
          (Fin.castSucc P.iβ) L 2 (P.noisyRawSet_52m L Δ σ0sq Θ S))) →
    P2HypCorFarNoise2 Ds (Fin.castSucc P.iβ) L (P.noisyRawSet_52m L Δ σ0sq Θ S) {P.η0} →
    (let hc := (P.noisyCov L K xd Δ hΔ σ0sq hσ).isCovModel
          ((P.atomsG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd Δ hΔ σ0sq hσ κ Cs A0 wN Cn).withL2Local
            (P.noisyRepB_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd Δ hΔ σ0sq hσ
              (fun n => max (2 * 2 / L n) 0) κ Cs) d)
     UnifQuadApproxOn (GaussianLean.Skeleton.LK.Pb hc.cov.toExper hc.cov.toExper.η₀)
        (fun n u η ω => hc.cov.toExper.L n u η ω - hc.cov.toExper.L n 0 η ω) (fun n => hc.cov.toExper.Z n hc.cov.toExper.η₀)
        (fun n => hc.cov.toExper.Γ n hc.cov.toExper.η₀) {P.η0}) →
    (let hc := (P.noisyCov L K xd Δ hΔ σ0sq hσ).isCovModel
          ((P.atomsG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd Δ hΔ σ0sq hσ κ Cs A0 wN Cn).withL2Local
            (P.noisyRepB_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd Δ hΔ σ0sq hσ
              (fun n => max (2 * 2 / L n) 0) κ Cs) d)
     let M := P.modelG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd Δ hΔ σ0sq hσ κ Cs A0 wN Cn
     ∀ {c' : ℝ}, 0 < c' → ∀ {ε : ℝ≥0∞}, 0 < ε → ∃ T : ℝ, ∀ᶠ n in atTop,
        multivariateGaussian 0 (hc.cov.Sig n 0 hc.cov.η₀) {y | ∃ u ∈ {u : Fin (q + 1) → ℝ | WithLp.toLp 2 u ∈
          P2near M (Fin.castSucc P.iβ) L 2 (P.noisyRawSet_52m L Δ σ0sq Θ S) n},
          T < ‖u‖ ∧ ∃ η ∈ ({P.η0} : Set (P2Vec r)), c' * ‖u‖ ^ 2 ≤
            |(1 / 2) * (quadForm ((hc.cov.wh n hc.cov.η₀)ᵀ * hc.cov.chaosMat n u η * hc.cov.wh n hc.cov.η₀) y -
              (hc.cov.chaosMat n u η).trace)|} ≤ ε) →
    Ds.nlbeta → (Ds.fill ∨ Ds.locregBeta) →
    let M := P.modelG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd Δ hΔ σ0sq hσ κ Cs A0 wN Cn
    ∀ uh eh, M.IsMax M.L (P.noisyRawSet_52m L Δ σ0sq Θ S) {P.η0} uh eh → M.Expand uh P.η0 := by
  obtain ⟨R, BH, hN⟩ := h.quNearF_52m
  have hN2 := h.quNearF2log_52m
  refine ⟨max (CsN R (C + Real.log 2) BH) 1, ?_⟩
  intro Cs κ hCs hκ A0 wN Cn hwN hCn hd D hD hxD hK hΔ0 hβL hLt cE CE hcE hEig Cnz hnoise hV3 Atr hA1 Bb hbA hKA
    Ds hKid hfar hd3 hfarC hb hdes
  have hwm : ∀ j, Measurable (fun ω : EuclideanSpace ℝ (Fin d) => GaussianLean.R1.wP (γ j) ω) := fun j => by
    unfold GaussianLean.R1.wP; exact (measurable_const.add measurable_norm).pow_const _
  have hκ0 : 0 ≤ κ0 := by
    obtain ⟨s, hs⟩ := Filter.nonempty_of_mem hS
    exact (abs_nonneg _).trans (hSκ s hs)
  obtain ⟨θlo, θhi, hbox⟩ := h.box
  have hΘc : IsCompact Θ := by rw [hbox]; exact isCompact_Icc
  have hΘn : Θ ∈ 𝓝 P.ϑ0 := mem_interior_iff_mem_nhds.1 h.mem_int
  exact P.nlbeta_c_eta0_G_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd Δ hΔ σ0sq hσ κ Cs A0 wN Cn hwN hCn hd
    hD hxD hK hN hN2 hwm hCs (κ0 := κ0 + (κ - κ0) / 2) (by linarith) (by linarith) hΘc h.isOpen' h.sub h.ϑ0_mem_52m
    (fun n => (P.noisyRawSet_sub_52m L Δ σ0sq hσ (fun s hs => (hSκ s hs).trans (by linarith)) n))
    (fun T => P.noisyRawSet_balls_52m L Δ hΔ σ0sq hσ hΘn hS hΔ0 hβL T) hΔ0 hβL hLt hcE hEig hnoise hV3 Atr hA1
    hbA hKA Ds hKid hfar hd3 hfarC hb hdes

end NlBetaFamily

end MLEJets.NlBeta
