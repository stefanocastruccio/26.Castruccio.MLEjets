import MLEJets.IntermediateConcrete
import MLEJets.DesignsIIIPaper

/-!
# Main-text `thm:designs` (Theorem `thm:main1`(a), parts (i)–(iii)) on the concrete Part 1 model, assembled

`designs_paper`: from `gd-ass:boundary` (score and density parts, `A > 0`), `f₀` and the score symbols even, the
symbols of `DrE` at `η₀` equal to `s`, `D` bounded with `|∂D| = 0` and `|D̄| > 0`, `n` distinct design points of `D`
(`ass:design` where the clause says "designs without large gaps"), and, for (iii), the hypotheses of
`gd-cor:minimax` on the submodel `θ₀ + xe_J` (`designs_iii_paper`):

* (i) `(I_n)_{ττ} = n/2` for the leading term (`s_τ ≡ 1`), every design;
* (ii) for every `b ≠ J` (order `γ_b < d/2`): `(I_n)_{bb} ≤ Cn^{1-2γ_b/d}` on every design, and
  `log (I_n)_{bb}/log n → 1 - 2γ_b/d` under `ass:design`; at the boundary order `(I_n)_{JJ}/log n → κ_J` and
  `I^eff_n/log n → κ_J` under `ass:design`;
* (iii) no measurable estimator, on any design, has local minimax risk below `1/(κ_J log n)`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.Part1Lower

open Filter Topology MeasureTheory Matrix GaussianLean GaussianLean.R1 GaussianLean.Taper Set
open scoped InnerProductSpace

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

set_option maxHeartbeats 1000000 in
/-- **Main-text `thm:designs`, (i)–(iii), on the concrete Part 1 model.** `κ_J = |D̄|A|B₁|/(2(2π)^d)`
(`= |D̄|A|S^{d-1}|/(2d(2π)^d)`, written `|D̄|/(2(2π)^d)·A·Vd/d`). -/
theorem designs_paper (hd : 0 < d) (J : Fin q) {s : Fin q → E → ℝ} {γ : Fin q → ℝ} {A : ℝ}
    (hB : BoundaryScoreAss d q J s γ A) (hA : 0 < A) (hseven : ∀ b ω, s b (-ω) = s b ω)
    (C : Bridge.P1CovData q N d) {β : ℝ} (hDen : BoundaryDensityAss d C.f0 β)
    (heven : ∀ ω, C.f0 (-ω) = C.f0 ω)
    (hx : ∀ n, Function.Injective (C.x n)) (hpos : ∀ n u η ω, 0 < C.F n u η ω)
    {DrE : ℕ → (Fin q → ℝ) → N → E → ((Fin q → ℝ) →L[ℝ] ℝ)}
    (hdrm : ∀ n η a, Measurable fun ω => DrE n 0 η ω (Pi.single a 1))
    (hdri : ∀ n η a, Integrable fun ω => DrE n 0 η ω (Pi.single a 1) * C.f0 ω)
    (hDs : ∀ n b ω, DrE n 0 C.η0 ω (Pi.single b 1) = s b ω)
    {D : Set E} (hD : Bornology.IsBounded D) (hfr : volume (frontier D) = 0)
    (hvol : 0 < (volume (closure D)).toReal) (hKn : ∀ n, C.K n = n) (hxD : ∀ n j, C.x n j ∈ D)
    (τ : Fin q) (hτ : ∀ ω, s τ ω = 1)
    -- (iii): the submodel `θ₀ + x e_J`
    {Fd : ℕ → ℝ → E → ℝ}
    (hFd : ∀ n x ω, HasDerivAt (fun t => C.F n (t • Pi.single J 1) C.η0 ω) (Fd n x ω) x)
    (hFdm : ∀ n x, Measurable (Fd n x)) (hFdc : ∀ n ω, Continuous fun x => Fd n x ω)
    (hdom : ∀ n x₀, ∃ ε > 0, ∃ B : E → ℝ, Integrable B ∧ ∀ x ∈ Metric.ball x₀ ε, ∀ ω, |Fd n x ω| ≤ B ω)
    (hlip : ∀ n x, ∃ ε > 0, ∃ b : E → ℝ, Integrable b ∧ ∀ ω, ∀ t ∈ Metric.ball (0 : ℝ) ε,
      |C.F n ((x + t) • Pi.single J 1) C.η0 ω - C.F n (x • Pi.single J 1) C.η0 ω| ≤ b ω * |t|)
    {δ₀ Cf Mf : ℝ} (hδ₀ : 0 < δ₀)
    (hUf : ∀ n x, |x| ≤ δ₀ → DensityRatio (fCurve C J n x) Cf Mf)
    (hUeven : ∀ n x, |x| ≤ δ₀ → ∀ ω, fCurve C J n x (-ω) = fCurve C J n x ω)
    (hUslow : ∀ R : ℝ, ∀ η > 0, ∃ ρ : ℝ, ∀ n x, |x| ≤ δ₀ → ∀ ω ζ : E, ρ ≤ ‖ω‖ → ‖ζ‖ ≤ R →
      fCurve C J n x ω ≤ (1 + η) * fCurve C J n x (ω + ζ))
    (hUbdd : ∃ B : ℝ, ∀ n x, |x| ≤ δ₀ → ∀ ω, |Fd n x ω / fCurve C J n x ω| ≤ B)
    (hUA : ∀ η > 0, ∃ δ > 0, ∃ ρ : ℝ, ∀ n x, |x| ≤ δ → ∀ ω : E, ρ ≤ ‖ω‖ →
      (Fd n x ω / fCurve C J n x ω) ^ 2 ≤ (A + η) * ‖ω‖ ^ (-(d : ℝ))) :
    -- (i)
    (∀ n, (C.toCovData hx hpos DrE).info n C.η0 τ τ = (n : ℝ) / 2) ∧
    -- (ii), below the boundary order: every design
    (∀ b, b ≠ J → ∃ Cu : ℝ, ∀ n : ℕ, 1 ≤ n →
      (C.toCovData hx hpos DrE).info n C.η0 b b ≤ Cu * (n : ℝ) ^ (1 - 2 * γ b / d)) ∧
    -- (ii), below the boundary order: designs without large gaps reach the bound up to `n^{o(1)}`
    (AssDesign D C.x → ∀ b, b ≠ J →
      Tendsto (fun n : ℕ => Real.log ((C.toCovData hx hpos DrE).info n C.η0 b b) / Real.log n) atTop
        (𝓝 (1 - 2 * γ b / d))) ∧
    -- (ii), boundary order: reached exactly, also for the efficient information
    (AssDesign D C.x →
      Tendsto (fun n : ℕ => (C.toCovData hx hpos DrE).info n C.η0 J J / Real.log n) atTop
        (𝓝 ((volume (closure D)).toReal / (2 * (2 * Real.pi) ^ d) * (A * Vd d) / d)) ∧
      Tendsto (fun n : ℕ => GaussianLean.Skeleton.P2effInfo ((C.toCovData hx hpos DrE).info n C.η0) J /
        Real.log n) atTop (𝓝 ((volume (closure D)).toReal / (2 * (2 * Real.pi) ^ d) * (A * Vd d) / d))) ∧
    -- (iii)
    (∀ (θhat : ∀ n, EuclideanSpace ℝ (Fin (C.K n)) → ℝ), (∀ n, Measurable (θhat n)) → ∀ θ0 : ℝ, ∀ c : ℝ,
      c < 1 / ((volume (closure D)).toReal * A * Vd d / (2 * d * (2 * Real.pi) ^ d)) →
      ∀ᶠ M in atTop, ∀ᶠ n : ℕ in atTop,
        ∃ x ∈ Icc (-(M / √(Real.log n))) (M / √(Real.log n)),
          ENNReal.ofReal c < ENNReal.ofReal (Real.log n) *
            ∫⁻ y, ENNReal.ofReal ((θhat n y - θ0 - x) ^ 2) ∂(ProbabilityTheory.multivariateGaussian 0
              (C.Sig n (x • Pi.single J 1) C.η0))) := by
  obtain ⟨Cf0, hf⟩ := hDen.densityRatio C.f0_meas
  refine ⟨fun n => ?_, fun b hb => designs_ii_upper_concrete hd J hB C hx hpos hdri hDs hf hDen.slowVar heven hD
    hvol hKn hxD b hb, fun hdes b hb => designs_ii_intermediate_concrete hd J hB hA hseven C hDen heven hx hpos hdrm
    hdri hDs hD hfr hvol hKn hxD hdes b hb, fun hdes => designs_ii_boundary_concrete hd J hB hA hseven C hDen
    heven hx hpos hdrm hdri hDs hD hfr hvol hKn hxD hdes, fun θhat hT θ0 c hc =>
    designs_iii_paper hd J hA C hx hpos hD hvol hKn hxD hFd hFdm hFdc hdom hlip hδ₀ hUf hUeven hUslow hUbdd hUA
      hT θ0 hc⟩
  have h := designs_i_concrete C hx hpos hdri τ (fun n ω => (hDs n τ ω).trans (hτ ω)) n
  rw [h, hKn n]

end MLEJets.Part1Lower
