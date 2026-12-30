import MLEJets.NlBetaQuOrders
import MLEJets.Bridge.P1CorVerifyDPaper

/-!
# `cor:verify`(d), unknown smoothness: Assumption `ass:info` on separated quasi-uniform designs

Paper: `supp/part1.tex` l.256-257 (`cor:verify`(d): "With unknown smoothness, Assumption `ass:info` holds if moreover
the points are at least `cn^{-1/d}` apart and Assumption `ass:nlbeta`(i)–(ii) holds"), `ass:quasi` l.601-605,
Construction 3 l.607-611, `prop:quorders` l.613-636; `supp/part2.tex` `ass:nlbeta` l.541-552 (centred coordinates
l.537-540), `ass:nlnondeg` l.94-98; `supp/notation.tex` `ass:info` l.51-53.

**`NlBetaFamily.cor_verify_d_paper_unknown`**. Model: the noiseless data on the design, spectral density
`f_{ϑ,η} = exp ℓ_{ϑ,η}` of a general `NlBetaFamily` (smoothness coordinate `β`, log-scale `τ`, any further jet
coordinates; not only Matérn), in the coordinates centred at `Lₙ` (`τ^c = τ − 2(β−β₀)Lₙ`), with
`|Lₙ − (1/d)log n| ≤ B_L` (the paper's `L = (1/d)log n` is `B_L = 0`); `Iₙ = NlBetaFamily.Iβ` is its Fisher information
(`½tr(Σ⁻¹Σ'ₐΣ⁻¹Σ'_b)`, `Σ'ₐ` the covariance of the `u`-derivative `DrC` of `f/f₀`, `hasFDerivAt_r`).
Hypotheses → paper:
* `ass:quasi`: `x n` injective in a bounded `D`, `Kₙ → ∞`; the fill distance on a set `K₂` with nonempty interior is
  `≤ C_fKₙ^{-1/d}`; every two points are `≥ c_sKₙ^{-1/d}` apart.
* `ass:nlbeta`(i) at the truth (with Assumption F(i),(iii) and the gradient bound on `log f`): the two-sided power
  bound on `f₀` and `|∂_βℓ₀ + 2log(1+|ω|)| ≤ C_β` are fields of the family; `hLd, hLb`:
  `|∇_ω log f₀| ≤ C_L(1+|ω|)⁻¹` off the origin (gives `ass:tr-density`(ii)); `hsdiff`, `hβgrad`: the scores are
  differentiable in `ω`, `|∇s_β| ≤ C_g(1+|ω|)⁻¹`; `hsenv`, `hsgrad`: `|s_a| ≤ C_ew_{γ_a}`, `|∇s_a| ≤ C_gw_{γ_a+1}`,
  `0 ≤ 2γ_a ≤ d`, for the coordinates other than `τ`, `β`.
* `ass:nlbeta`(ii): `hgr` (the normalised Gram matrix of `1`, `s_β^{(K)}`, `s_a` in `L²(1 ≤ |ω| ≤ K)` has eigenvalues
  `≥ λ` for large `K`; `sigK K b` is the score of `b` centred at `K`), `hbl` (`ass:nlnondeg`:
  `b_a(K)² = ∫_{1≤|ω|≤K}s_a² ≥ c∫_{1≤|ω|≤K}w_{γ_a}²`).
Conclusions (`m_τ = 1`, `m_β = 1 + |log{(1+|ω|)n^{-1/d}}|`, `m_a = w_{γ_a}`, `menvβ = ∫_{|ω|<n^{1/d}}m_a²`):
1. `vᵀIₙv ≥ cΣ_av_a²∫m_a²` (the lower bound of `prop:quorders`);
2. Assumption `ass:info`: `I_{n,aa} ≥ c∫m_a²`, `λ_min(Γₙ) ≥ c` for `Γₙ = ΔₙIₙΔₙ`, `Δₙ = diag(Iₙ)^{-1/2}`;
3. its unknown-smoothness clause: `∫m_β⁴dμ_T ≤ Cn` and the points `n^{-(1/d+1)}` apart (`n ≥ 1/c_s`).

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.NlBeta

open Filter Topology MeasureTheory Matrix Metric Set GaussianLean GaussianLean.Skeleton GaussianLean.R1
  GaussianLean.Taper MLEJets.Part1Lower

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

namespace NlBetaFamily

variable {q r : ℕ} (P : NlBetaFamily q r d)

/-- **`cor:verify`(d), unknown smoothness: Assumption `ass:info`** (see the module docstring). -/
theorem cor_verify_d_paper_unknown (hd : 1 ≤ d) (L : ℕ → ℝ) (Kd : ℕ → ℕ) (x : ∀ n, Fin (Kd n) → E)
    (hx : ∀ n, Function.Injective (x n))
    (Lω : E → (E →L[ℝ] ℝ)) {CL : ℝ} (hCL : 0 ≤ CL)
    (hLd : ∀ ω : E, ω ≠ 0 → HasFDerivAt (fun ω => P.ℓ P.ϑ0 P.η0 ω) (Lω ω) ω)
    (hLb : ∀ ω : E, ω ≠ 0 → ‖Lω ω‖ ≤ CL * wP 1 ω)
    (γ : Fin q → ℝ) (hγ : ∀ b, 0 ≤ γ b ∧ 2 * γ b ≤ d) {Ce Cg : ℝ}
    (hsdiff : ∀ b, Differentiable ℝ (P.sc b))
    (hsenv : ∀ b, b ≠ P.iτ → b ≠ P.iβ → ∀ ω, |P.sc b ω| ≤ Ce * wP (γ b) ω)
    (hsgrad : ∀ b, b ≠ P.iτ → b ≠ P.iβ → ∀ ω, ‖fderiv ℝ (P.sc b) ω‖ ≤ Cg * wP (γ b + 1) ω)
    (hβgrad : ∀ ω, ‖fderiv ℝ (P.sc P.iβ) ω‖ ≤ Cg * (1 + ‖ω‖)⁻¹)
    (hgr : ∃ lam > (0 : ℝ), ∀ᶠ K' : ℝ in atTop, ∀ w : Fin q → ℝ,
      lam * ∑ b, w b ^ 2 * ∫ ω in (closedAnnulus 1 K' : Set E), P.sigK K' b ω ^ 2 ≤
        ∫ ω in (closedAnnulus 1 K' : Set E), (∑ b, w b * P.sigK K' b ω) ^ 2)
    (hbl : ∃ cb > (0 : ℝ), ∀ᶠ K' : ℝ in atTop, ∀ b, b ≠ P.iτ → b ≠ P.iβ →
      cb * bSqP d (γ b) K' ≤ ∫ ω in (closedAnnulus 1 K' : Set E), P.sc b ω ^ 2)
    {D : Set E} (hDb : Bornology.IsBounded D) (hxD : ∀ n j, x n j ∈ D)
    {K₂ : Set E} (hK₂ : (interior K₂).Nonempty) (hK : Tendsto (fun n => (Kd n : ℝ)) atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ K₂, ∃ i, dist (x n i) y ≤ Ch * (Kd n : ℝ) ^ (-(1 / (d : ℝ))))
    {cs : ℝ} (hcs : 0 < cs)
    (hsep : ∀ n j k, j ≠ k → cs * (Kd n : ℝ) ^ (-(1 / (d : ℝ))) ≤ dist (x n j) (x n k))
    {BL : ℝ} (hL : ∀ n, |L n - Real.log (Kd n) / d| ≤ BL) :
    (∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ v : Fin q → ℝ,
      c * ∑ a, v a ^ 2 * P.menvβ Kd γ n a ≤ v ⬝ᵥ (P.Iβ L Kd x hx n *ᵥ v)) ∧
    (∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, (∀ a, c * P.menvβ Kd γ n a ≤ P.Iβ L Kd x hx n a a) ∧
      ∀ u : Fin q → ℝ, c * (u ⬝ᵥ u) ≤ GaussianLean.Skeleton.LK.quad (diagonal (fun a => 1 / √(P.Iβ L Kd x hx n a a)) *
        P.Iβ L Kd x hx n * diagonal (fun a => 1 / √(P.Iβ L Kd x hx n a a))) u) ∧
    (∃ C : ℝ, ∀ n, 1 ≤ Kd n →
      ∫⁻ ω, ENNReal.ofReal (MLEJets.Part1Partials.mBeta (Kd n : ℝ) d ω ^ 4)
          ∂(volume.withDensity (GaussianLean.Christoffel.christDens P.f0 (Finset.univ.image (x n)))) ≤
        ENNReal.ofReal (C * Kd n) ∧
      (1 / cs ≤ (Kd n : ℝ) → ∀ j k, j ≠ k → (Kd n : ℝ) ^ (-(1 / (d : ℝ) + 1)) ≤ dist (x n j) (x n k))) := by
  have hii : SlowVar P.f0 := MLEJets.Bridge.slowVar_of_gradLog (ℓ0 := fun ω => P.ℓ P.ϑ0 P.η0 ω) Lω hCL hLd hLb
  exact P.nlbetaN_quorders hd L Kd x hx hii γ hγ hsdiff hsenv hsgrad hβgrad hgr hbl hDb hxD hK₂ hK hfill hcs hsep hL

end NlBetaFamily

end MLEJets.NlBeta
