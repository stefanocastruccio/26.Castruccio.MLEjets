import Mathlib
import MLEJets.Bridge.CorQuadPaper_53q
import MLEJets.Bridge.NRate_53s

/-!
# `cor:quad`(b), defect D5 of the second review fixed

Paper: `supp/part1.tex` l.867, Corollary `cor:quad`, setting (b).

**D5.** In the paper, the clauses of (b) hold under its preamble (`f = e^τ g_θ`, no nuisance, `ass:ellip`,
`ass:scorebounds` with known smoothness, `|∇_ω log f| ≤ Cw₁` at the truth, `ass:nlnondeg`). Only the design-(II)
sentence ("exact order, maximum likelihood attains `I^eff`") is "under the conditions of Corollary `cor:verify`(d)",
i.e. it also needs `ass:nlglobal` (score and gradient bounds at every parameter of `Θ`, and global high-frequency
identifiability). `cor_quad_paper_b_53q` assumed these for the whole theorem. In **`cor_quad_paper_b_53s`** the nine
binders `Lω AL hAL hLd hLb Sω hSd hSb hglob` are removed from the theorem; they are premises of the design-(II)
conjunct only. `hbl` and `hgr` (`ass:nlnondeg`) stay global. Every other clause (the uniform information bound, the
two upper products, the design-(I) almost-sure clause, the limits, the conditional limits, the variances) is proved
from its components directly, without `ass:nlglobal`.

Also:
* **M6**: the bundle holds for **every** continuous modification `Y'` of the field (`Y'`, `hYc`, `hYm`, `hmod` are
  hypotheses); one exists by `exists_contMod_specMeasure_52x`, and the witness `cor_quad_paper_b_nonvac_53s` uses it.
* **`n/N^d ≍ n^{1-a}`**: two new conjuncts, `n/N^d = n^{1-a}` on design (I) (`designI_ratio_53s`) and
  `#cells/N^d ∼ |D̄|^a #cells^{1-a}` on design (II) (`strat_ratio_53s`).

No `sorry`, no new axiom.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Real Metric Matrix WithLp Asymptotics Set
open scoped Topology NNReal

namespace MLEJets.CorQuadR53s

open GaussianLean GaussianLean.Skeleton.LK MLEJets.Bridge MLEJets.StratInfoR53i AsymptoticStats.RandomDesign
open GaussianLean.ContPathR52s GaussianLean.ContPathR52x MLEJets.ContPathBridgeR52y
open MLEJets.ContPathBridgeR52s MLEJets.ContPathBridgeR52x MLEJets.ContPathBridgeR53b MLEJets.PolarR53e
open MLEJets.QuadCoupR53e MLEJets.QuadMLR53i MLEJets.StratMLR53k MLEJets.CorQuadR53q MLEJets.NRateR53s

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

variable {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N]

set_option maxHeartbeats 16000000 in
/-- **`cor:quad`, setting (b)** (a coordinate `θ_b` of order `γ_j < d/2`, any jet, no nuisance coordinates), designs
(I) and (II), all clauses for one model `Pe` and for **any** continuous modification `Y'`, with the paper's
`V_j = κ_χ(G⁻¹)_{jj}/D_{N,jj}` and `eff(χ)`. Under the preamble of (b) only (no `ass:nlglobal`):
`eff(χ) > 0`, `κ_χ = L^d/(|D̄| eff(χ))`, `(G⁻¹)_{jj} > 0`; `#cells ∼ |D̄|h^{-d}`; `n/N^d = n^{1-a}` (I),
`#cells/N^d ∼ |D̄|^a#cells^{1-a}` (II); the limit, the coupling and the conditional weak convergence on both designs;
`V_j ∼ K_jN^{-(d-2γ_j)}`; `∃ C, ∀ design, (I_n)_{bb} ≤ Cn^{1-2γ_j/d}`;
`∃ C, eventually, ∀ realisation, (I_n)_{bb}V_j ≤ C(n/N^d)^{1-2γ_j/d}` on (I) and on (II); on (I), almost surely,
`log((I_n)_{bb}V_j)/log n → (1-a)(1-2γ_j/d)`. **Under the conditions of `cor:verify`(d) in addition** (premises of
that conjunct only, D5): on (II) the exact order of `I^eff_n(θ_b)V_j`, `ass:info`, `ass:ident` and maximum
likelihood. -/
theorem cor_quad_paper_b_53s {J : ℕ} {f χ : E → ℝ} {b e : Fin (J + 1) → E → ℝ}
    {μ : Fin (J + 1) → ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR L K₀ : ℝ} [IsFiniteMeasure (specMeasure_52s f)]
    -- the field (Theorem 3, known smoothness)
    (HC : Microergodic.AssC b e β γ γR) (HAB : Microergodic.AssAB f b μ β γR) (hd : 0 < d)
    (hβd : (d : ℝ) < 2 * β) (hγ0 : γ 0 = 0) (hmono : StrictMono γ) (hγle : ∀ j, γ j ≤ d / 2)
    (hγR : (d : ℝ) / 2 < γR) (heven : ∀ ω, f (-ω) = f ω)
    (hχ : Taper.IsTaper χ) (hχ0 : ∃ t, χ t ≠ 0) {x₀ : Fin d → ℝ}
    (hbox : tsupport χ ⊆ {x : E | ∀ i, x₀ i ≤ x i ∧ x i ≤ x₀ i + L}) (hL : 0 < L) (hK : 0 < K₀)
    {D : Set E} (hDb : Bornology.IsBounded D) (hfr : volume (frontier D) = 0)
    (hvol : 0 < (volume (closure D)).toReal) (hsupp : tsupport χ ⊆ interior D)
    {ρ : Measure E} [IsProbabilityMeasure ρ] {p : E → ℝ≥0} {p₀ : ℝ} (hD : DesignI volume ρ p χ p₀)
    (hρD : ρ Dᶜ = 0) {c : ℝ} (hc : 0 < c)
    (hlow : ENNReal.ofReal c • volume.restrict D ≤ ρ)
    {h : ℕ → ℝ} (hh : Tendsto h atTop (𝓝[>] 0)) (hhpos : ∀ m, 0 < h m)
    -- any continuous modification `Y'` of the field (M6: `∀` continuous modification, not `∃`)
    (Y' : E → (E → ℝ) → ℝ) (hYc : ∀ ω, Continuous fun t => Y' t ω) (hYm : ∀ t, Measurable (Y' t))
    (hmod : ∀ t, Y' t =ᵐ[gaussianField (specMeasure_52s f)] fun ω => ω t)
    -- the family: `ass:ellip`, `ass:scorebounds` (`P : P1ScoreLocal'`, `C²`), no nuisance
    {q : ℕ} (P : P1ScoreLocal' q N d) {R : ℝ} (hR : 0 < R) {Θ : Set (Fin q → ℝ)} (hΘc : IsCompact Θ)
    (hΘcv : Convex ℝ Θ) (hΘU : Θ ⊆ P.U) (hΘ : Θ ∈ 𝓝 P.θ0) (hC2 : P.ScoreC2)
    (hγd : ∀ a, 2 * P.γ a ≤ d)
    (hdiff : ∀ a, Differentiable ℝ fun ω : E => P.Dℓ P.θ0 P.η0 ω (Pi.single a 1))
    (hgrad : ∃ Cg : ℝ, ∀ a (ω : E), ‖fderiv ℝ (fun ω : E => P.Dℓ P.θ0 P.η0 ω (Pi.single a 1)) ω‖ ≤
      Cg * GaussianLean.R1.wP (P.γ a + 1) ω)
    -- `|∇_ω log f| ≤ Cw₁` at the truth
    (hfd : Differentiable ℝ fun ω => Real.exp (P.ℓ P.θ0 P.η0 ω)) {Cl : ℝ}
    (hlog : ∀ ω (k : Fin d), |fderiv ℝ (fun ξ => Real.log (Real.exp (P.ℓ P.θ0 P.η0 ξ))) ω
      (EuclideanSpace.single k 1)| ≤ Cl / (1 + ‖ω‖))
    -- `ass:nlnondeg` (part of the preamble of (b))
    (hbl : ∃ cb > 0, ∀ᶠ K' : ℝ in atTop, ∀ a,
      cb * ∫ ω in (closedAnnulus 1 K' : Set E), (1 + ‖ω‖) ^ (-(2 * P.γ a)) ≤
      ∫ ω in (closedAnnulus 1 K' : Set E), P.Dℓ P.θ0 P.η0 ω (Pi.single a 1) ^ 2)
    (hgr : ∃ lam > 0, ∀ᶠ K' : ℝ in atTop, ∀ v : Fin q → ℝ,
      lam * ∑ a, v a ^ 2 * ∫ ω in (closedAnnulus 1 K' : Set E), P.Dℓ P.θ0 P.η0 ω (Pi.single a 1) ^ 2 ≤
        ∫ ω in (closedAnnulus 1 K' : Set E), (∑ a, v a * P.Dℓ P.θ0 P.η0 ω (Pi.single a 1)) ^ 2)
    [FiniteDimensional ℝ N] [MeasurableSpace N] [BorelSpace N] {H : Set N}
    (hH : H ⊆ P.H') (hHR : H ⊆ Metric.ball P.η0 R) (hHc : IsCompact H) (hHv : Convex ℝ H) (hη₀ : P.η0 ∈ H)
    (hint : (intrinsicInterior ℝ H).Nonempty) {ηs : N} (hηs : ηs ∈ H)
    -- the coordinate, the band exponents and the paper's variance `V_j = κ_χ(G⁻¹)_{jj}/D_{N,jj}`
    (j : Fin (J + 1)) (hj : γ j < d / 2) (bI : Fin q) (hγb : P.γ bI = γ j)
    {aI aII : ℝ} (haI0 : 0 < aI) (haI : aI < MLEJets.Quad.aIid β d) (haII0 : 0 < aII)
    (haII : aII < MLEJets.Quad.aStrat β d) {VI VII : ℕ → ℝ}
    (hVI : ∀ n : ℕ, VI n = kappaChi_53b L χ * ((GcContBd_52y e γ)⁻¹) j j /
      contD_53b b χ L K₀ (cutoff_53b aI ((n : ℝ) ^ (-(1 / (d : ℝ))))) j)
    (hVII : ∀ m, VII m = kappaChi_53b L χ * ((GcContBd_52y e γ)⁻¹) j j /
      contD_53b b χ L K₀ (cutoff_53b aII (h m)) j) :
    let S := (μ 0 ^ 2 * kappaChi_53b L χ) • (GcContBd_52y e γ)⁻¹
    let eff := MLEJets.TaperEff.effTap volume χ D
    let Pe := (P1ScoreLocal.retΘ P.toLocal hΘc hΘcv hΘU (mem_of_mem_nhds hΘ)).extend R hR
    -- D1: `eff(χ) > 0`, `κ_χ = L^d/(|D̄| eff(χ))`, `(G⁻¹)_{jj} > 0`
    (0 < eff ∧ kappaChi_53b L χ = L ^ (d : ℝ) / ((volume (closure D)).toReal * eff) ∧
      ∀ j, 0 < ((GcContBd_52y e γ)⁻¹) j j) ∧
    -- design (II): `n = #cells ∼ |D̄| h^{-d}`
    Tendsto (fun m => h m ^ (-(d : ℝ)) / ((stratCells_53i D (h m)).ncard / (volume (closure D)).toReal))
      atTop (𝓝 1) ∧
    -- `n/N^d ≍ n^{1-a}`: exactly `n^{1-a}` on design (I), `∼ |D̄|^a n^{1-a}` on design (II)
    (∀ n : ℕ, 0 < n → (n : ℝ) / (((n : ℝ) ^ (-(1 / (d : ℝ)))) ^ (-aI)) ^ (d : ℝ) = (n : ℝ) ^ (1 - aI)) ∧
    ((fun m => ((stratCells_53i D (h m)).ncard : ℝ) / (h m ^ (-aII)) ^ (d : ℝ)) ~[atTop]
      fun m => (volume (closure D)).toReal ^ aII * ((stratCells_53i D (h m)).ncard : ℝ) ^ (1 - aII)) ∧
    -- the limit and the conditional limit, both designs
    (TendstoInDistribution (fun (n : ℕ) ω => MLEJets.Quad.sqrtDiag
        (contD_53b b χ L K₀ (cutoff_53b aI ((n : ℝ) ^ (-(1 / (d : ℝ))))))
        (MLEJets.Quad.vartheta (quadMuHat_53e b χ L K₀ Y' (fun k => quadErrI_53e n p Y' χ (freqPt L k))
          (cutoff_53b aI ((n : ℝ) ^ (-(1 / (d : ℝ))))) ω) - MLEJets.Quad.vartheta (toLp 2 μ))) atTop
      (fun ω => (μ 0)⁻¹ • ω)
      (fun _ => (gaussianField (specMeasure_52s f)).prod (Measure.infinitePi fun _ : ℕ => ρ))
      (multivariateGaussian 0 S) ∧
      HasLaw (fun ω : EuclideanSpace ℝ (Fin (J + 1)) => (μ 0)⁻¹ • ω)
        (multivariateGaussian 0 (kappaChi_53b L χ • (GcContBd_52y e γ)⁻¹)) (multivariateGaussian 0 S)) ∧
    (TendstoInDistribution (fun m ω => MLEJets.Quad.sqrtDiag (contD_53b b χ L K₀ (cutoff_53b aII (h m)))
        (MLEJets.Quad.vartheta (quadMuHat_53e b χ L K₀ Y'
          (fun k => quadErrII_53i (D := D) (hs := h) m Y' χ (freqPt L k)) (cutoff_53b aII (h m)) ω) -
          MLEJets.Quad.vartheta (toLp 2 μ))) atTop
      (fun ω => (μ 0)⁻¹ • ω) (fun _ => (gaussianField (specMeasure_52s f)).prod (stratLaw_53i D h))
      (multivariateGaussian 0 S)) ∧
    (∀ ε : ℝ, 0 < ε → AsymptoticStats.TendstoInProb (fun _ => Measure.infinitePi fun _ : ℕ => ρ) atTop
      (fun (n : ℕ) Θ => ((gaussianField (specMeasure_52s f))
        {y | ε ≤ ‖quadDiffI_53e b χ L K₀ Y' p aI n (y, Θ)‖}).toReal) 0) ∧
    (∀ ε : ℝ, 0 < ε → AsymptoticStats.TendstoInProb (fun _ => stratLaw_53i D h) atTop
      (fun m Θ => ((gaussianField (specMeasure_52s f))
        {y | ε ≤ ‖quadDiffII_53i b χ L K₀ Y' D h aII m (y, Θ)‖}).toReal) 0) ∧
    -- D2: conditional weak convergence given the design, (I) and (II), every bounded Lipschitz `g`
    (∀ (g : EuclideanSpace ℝ (Fin (J + 1)) → ℝ) (Kg : ℝ≥0) (Mg : ℝ), LipschitzWith Kg g → (∀ x, |g x| ≤ Mg) →
      AsymptoticStats.TendstoInProb (fun _ => Measure.infinitePi fun _ : ℕ => ρ) atTop
        (fun (n : ℕ) Θ => ∫ y, g (MLEJets.Quad.sqrtDiag
          (contD_53b b χ L K₀ (cutoff_53b aI ((n : ℝ) ^ (-(1 / (d : ℝ))))))
          (MLEJets.Quad.vartheta (quadMuHat_53e b χ L K₀ Y' (fun k => quadErrI_53e n p Y' χ (freqPt L k))
            (cutoff_53b aI ((n : ℝ) ^ (-(1 / (d : ℝ))))) (y, Θ)) - MLEJets.Quad.vartheta (toLp 2 μ)))
            ∂(gaussianField (specMeasure_52s f)))
        (∫ z, g ((μ 0)⁻¹ • z) ∂(multivariateGaussian 0 S))) ∧
    (∀ (g : EuclideanSpace ℝ (Fin (J + 1)) → ℝ) (Kg : ℝ≥0) (Mg : ℝ), LipschitzWith Kg g → (∀ x, |g x| ≤ Mg) →
      AsymptoticStats.TendstoInProb (fun _ => stratLaw_53i D h) atTop
        (fun m Θ => ∫ y, g (MLEJets.Quad.sqrtDiag (contD_53b b χ L K₀ (cutoff_53b aII (h m)))
          (MLEJets.Quad.vartheta (quadMuHat_53e b χ L K₀ Y'
            (fun k => quadErrII_53i (D := D) (hs := h) m Y' χ (freqPt L k)) (cutoff_53b aII (h m)) (y, Θ)) -
            MLEJets.Quad.vartheta (toLp 2 μ))) ∂(gaussianField (specMeasure_52s f)))
        (∫ z, g ((μ 0)⁻¹ • z) ∂(multivariateGaussian 0 S))) ∧
    -- the variance `V_j ∼ K_j N^{-(d-2γ_j)}`, both designs
    (VI ~[atTop] fun n : ℕ => 2 * ((d : ℝ) - 2 * γ j) * (2 * π) ^ (d : ℝ) * ((GcContBd_52y e γ)⁻¹) j j /
        ((volume (closure D)).toReal * eff * sphNormSq_53e e j) *
        (((n : ℝ) ^ (-(1 / (d : ℝ)))) ^ (-aI)) ^ (-((d : ℝ) - 2 * γ j))) ∧
    (VII ~[atTop] fun m => 2 * ((d : ℝ) - 2 * γ j) * (2 * π) ^ (d : ℝ) * ((GcContBd_52y e γ)⁻¹) j j /
        ((volume (closure D)).toReal * eff * sphNormSq_53e e j) * (h m ^ (-aII)) ^ (-((d : ℝ) - 2 * γ j))) ∧
    -- `(I_n)_{bb} ≤ C n^{1-2γ_j/d}` for every design
    (∃ C, ∀ (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → E) (hx : ∀ n, Function.Injective (x n)), (∀ n k, x n k ∈ D) →
      ∀ n, 1 ≤ K n → Pe.Iθ K x hx n bI bI ≤ C * (K n : ℝ) ^ (1 - 2 * Pe.γ bI / d)) ∧
    -- `(I_n)_{bb}V_j ≤ C(n/N^d)^{1-2γ_j/d}`, design (I), every realisation of distinct points of `D`
    (∃ C, ∀ᶠ n : ℕ in atTop, ∀ Θ' : ℕ → E, ∀ hx : ∀ n, Function.Injective (firstN_53e n Θ'),
      (∀ n k, firstN_53e n Θ' k ∈ D) → Pe.Iθ (fun n => n) (fun n => firstN_53e n Θ') hx n bI bI * VI n ≤
        C * ((n : ℝ) / (((n : ℝ) ^ (-(1 / (d : ℝ)))) ^ (-aI)) ^ (d : ℝ)) ^ (1 - 2 * γ j / d)) ∧
    -- the same, design (II), every realisation
    (∃ C, ∀ᶠ m in atTop, ∀ (T : ℕ → (Fin d → ℤ) → E) (hT : ∀ m j, cube (h m) j ⊆ D → T m j ∈ cube (h m) j),
        designInfo_53i Pe (stratDesign_53i D (h m) (T m)) (stratInj_53i hDb hhpos hT m) bI bI * VII m ≤
          C * (((stratCells_53i D (h m)).ncard : ℝ) / (h m ^ (-aII)) ^ (d : ℝ)) ^ (1 - 2 * γ j / d)) ∧
    -- design (II), under the conditions of `cor:verify`(d) (`ass:nlglobal`: score and gradient bounds at every
    -- parameter, global high-frequency identifiability), which are premises of this clause only (D5):
    -- exact order and maximum likelihood, every realisation
    (∀ (Lω : (Fin q → ℝ) → E → (E →L[ℝ] ℝ)) (AL : ℝ), 0 ≤ AL →
      (∀ θ ∈ Θ, ∀ ω : E, ω ≠ 0 → HasFDerivAt (P.ℓ θ P.η0) (Lω θ ω) ω) →
      (∀ θ ∈ Θ, ∀ ω : E, ω ≠ 0 → ‖Lω θ ω‖ ≤ AL * GaussianLean.R1.wP 1 ω) →
      ∀ (Sω : (Fin q → ℝ) → Fin q → E → (E →L[ℝ] ℝ)),
      (∀ θ ∈ Θ, ∀ a, ∀ ω : E, ω ≠ 0 →
        HasFDerivAt (fun ω' : E => P.Dℓ θ P.η0 ω' (Pi.single a 1)) (Sω θ a ω) ω) →
      (∀ θ ∈ Θ, ∀ a, ∀ ω : E, ω ≠ 0 →
        ‖Sω θ a ω‖ ≤ AL * (GaussianLean.R1.wP (P.γ a) ω * GaussianLean.R1.wP 1 ω)) →
      (∃ c > (0 : ℝ), ∃ C : ℝ, ∀ᶠ K' : ℝ in atTop, ∀ θ ∈ Θ,
        c * ∑ a, (θ a - P.θ0 a) ^ 2 * (∫ ω in closedBall (0 : E) K', GaussianLean.R1.wP (P.γ a) ω ^ 2) - C ≤
          ∫ ω in closedBall (0 : E) K', (Real.exp (P.ℓ θ P.η0 ω) / Real.exp (P.ℓ P.θ0 P.η0 ω) - 1) ^ 2) →
    ∀ (T : ℕ → (Fin d → ℤ) → E) (hT : ∀ m j, cube (h m) j ⊆ D → T m j ∈ cube (h m) j),
      ∃ m₀ : ℕ, (∀ m, 1 ≤ (stratCells_53i D (h (m + m₀))).ncard) ∧
      let K : ℕ → ℕ := fun m => (stratCells_53i D (h (m + m₀))).ncard
      let x : ∀ m, Fin (K m) → E := fun m => stratDesign_53i D (h (m + m₀)) (T (m + m₀))
      let hx : ∀ m, Function.Injective (x m) := fun _ =>
        stratDesign_injective_53i (stratCells_finite_53i hDb (hhpos _)) (hhpos _) (hT _)
      let M := P1ScoreFamily.model Pe K x hx Θ D (P1ScoreFamily.fieldO Pe K x hx D)
        (P1ScoreFamily.trG Pe K x hx) (P1ScoreFamily.klG Pe K x hx) (P1ScoreFamily.klM' Pe K x hx)
      (∃ c > (0 : ℝ), ∀ᶠ m in atTop,
        c * ((K m : ℝ) / (h (m + m₀) ^ (-aII)) ^ (d : ℝ)) ^ (1 - 2 * γ j / d) ≤ 1 / (M.I m)⁻¹ bI bI * VII (m + m₀)) ∧
      (∃ C : ℝ, ∀ᶠ m in atTop,
        1 / (M.I m)⁻¹ bI bI * VII (m + m₀) ≤ C * ((K m : ℝ) / (h (m + m₀) ^ (-aII)) ^ (d : ℝ)) ^ (1 - 2 * γ j / d)) ∧
      InfoAss M ∧ IdentAss M H ∧
      (∀ H₁ ∈ ({{ηs}, H} : Set (Set N)), ∀ S : ∀ n, EuclideanSpace ℝ (Fin (K n)) → (Fin q → ℝ) × N,
        MaxSel M.E.L (Pb M.E M.E.η₀) M.Uθ H₁ S →
        ConvP (Pb M.E M.E.η₀) (fun n ω => ‖(S n ω).1 - (M.E.Γ n M.E.η₀)⁻¹ *ᵥ M.E.Z n M.E.η₀ ω‖) ∧
        ∀ η ∈ H, ExpandsUnder M.E (fun n ω => (S n ω).1) η η ∧ AttainsAt M.E (fun n ω => (S n ω).1) η)) ∧
    -- design (I), almost surely: `(I_n)_{bb}V_j = n^{(1-a)(1-2γ_j/d)+o(1)}`
    (∀ᵐ Θ' ∂(Measure.infinitePi fun _ : ℕ => ρ), ∃ hx : ∀ n, Function.Injective (firstN_53e n Θ'),
      Tendsto (fun n : ℕ => Real.log (Pe.Iθ (fun n => n) (fun n => firstN_53e n Θ') hx n bI bI * VI n) /
        Real.log n) atTop (𝓝 ((1 - aI) * (1 - 2 * γ j / d))))  := by

  intro S eff Pe
  have := nontrivial_freq_53e hd
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hβ : 0 ≤ β := by linarith
  have hR' : ∀ j, γ j < γR := fun j => lt_of_le_of_lt (hγle j) hγR
  have HV := contBasisValue_of_assC_52s HC hβ hγ0 hmono hR'
  have hχC : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t => (χ t : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp hχ.smooth
  have hsC : HasCompactSupport (fun t => (χ t : ℂ)) := hχ.compact.comp_left Complex.ofReal_zero
  have hχ0' := paperFT_ne_zero_52x hχ hχ0
  have hρac : ρ ≪ volume := by rw [hD.dens]; exact withDensity_absolutelyContinuous _ _
  have heff : 0 < eff := effTap_pos_53q hχ hχ0 hfr hvol
  have hGj : ∀ j, 0 < ((GcContBd_52y e γ)⁻¹) j j := ginv_diag_pos_53q HC hd hβd hγ0 hmono hγle hγR
  have hVI' : ∀ n : ℕ, VI n = L ^ (d : ℝ) / ((volume (closure D)).toReal * eff) * ((GcContBd_52y e γ)⁻¹) j j /
      contD_53b b χ L K₀ (cutoff_53b aI ((n : ℝ) ^ (-(1 / (d : ℝ))))) j := fun n => by
    rw [hVI, V_paper_eq_53q hχ hχ0 L hfr hvol]
  have hVII' : ∀ m, VII m = L ^ (d : ℝ) / ((volume (closure D)).toReal * eff) * ((GcContBd_52y e γ)⁻¹) j j /
      contD_53b b χ L K₀ (cutoff_53b aII (h m)) j := fun m => by
    rw [hVII, V_paper_eq_53q hχ hχ0 L hfr hvol]
  have hZ : HasLaw (id : EuclideanSpace ℝ (Fin (J + 1)) → EuclideanSpace ℝ (Fin (J + 1)))
      (multivariateGaussian 0 S) (multivariateGaussian 0 S) := HasLaw.id
  set Dr := P1ScoreLocal.retΘ P.toLocal hΘc hΘcv hΘU (mem_of_mem_nhds hΘ)
  have hsc : ∀ a ω, Pe.sc a ω = P.Dℓ P.θ0 P.η0 ω (Pi.single a 1) := P1ScoreLocal'.ret_sc_q P Dr hR
  have hℓ : (fun ω => Real.exp (Pe.ℓ Pe.θ0 Pe.η0 ω)) = fun ω => Real.exp (P.ℓ P.θ0 P.η0 ω) :=
    funext fun ω => by rw [P1ScoreLocal'.ret_ℓ_truth_q P Dr hR]
  have hγbe : Pe.γ bI = γ j := hγb
  have hd1 : 1 ≤ d := hd
  refine ⟨⟨heff, kappaChi_eq_effTap_53q hχ hχ0 L hfr hvol, hGj⟩,
    (tendsto_n_strat_53i hd hDb hfr hvol hh).2,
    fun n hn => designI_ratio_53s hd aI hn, strat_ratio_53s hd hDb hfr hvol hh aII,
    quad_limit_designI_53i HC HAB hd hβd hγ0 hmono hγle hγR heven hχ hχ0 hbox hL hK hYc hYm hmod hD hZ haI0 haI,
    (quad_limit_strat_53i HC HAB hd hβd hγ0 hmono hγle hγR heven hχ hχ0 hbox hL hK hYc hYm hmod hDb hsupp hh hhpos
      hZ haII0 haII).1,
    cor_quad_conditional_designI_53e HC HAB hd hβd hγ0 hmono hγle hγR heven hχ hχ0 hL hK hYc hYm hmod hD haI0 haI,
    cor_quad_conditional_strat_53i HC HAB hd hβd hγ0 hmono hγle hγR heven hχ hχ0 hL hK hYc hYm hmod hDb hsupp hh
      hhpos haII0 haII,
    fun g Kg Mg hg hgb => cond_limit_designI_53q HC HAB hd hβd hγ0 hmono hγle hγR heven hχ hχ0 hbox hL hK hYc hYm
      hmod hD haI0 haI hg hgb,
    fun g Kg Mg hg hgb => cond_limit_strat_53q HC HAB hd hβd hγ0 hmono hγle hγR heven hχ hχ0 hbox hL hK hYc hYm
      hmod hDb hsupp hh hhpos haII0 haII hg hgb,
    ?_, ?_,
    MLEJets.Bridge.P1ScoreFamily.UnifR53q.info_upper_unif_53q Pe hd hDb bI (by rw [hγbe]; exact hj),
    ?_, b_upper_strat_unif_53q Pe HV HC.e_even HC.e_ne hχC hsC hχ0' hd hL hK haII0 j hj hvol heff (hGj j) hDb hfr
      hvol hh hhpos hVII' bI hγbe,
    fun Lω AL hAL hLd hLb Sω hSd hSb hglob T hT => cor_quad_b_strat_d_53i P hR hΘc hΘcv hΘU hΘ hd1 hC2 hDb hfr
      hvol hh hhpos T hT hγd hdiff hgrad hbl hgr Lω hAL hLd hLb Sω hSd hSb hglob hH hHR hHc hHv hη₀ hint hηs HV
      HC.e_even HC.e_ne hχC hsC hχ0' hL hK haII0 j hj hvol heff (hGj j) hVII' bI hγb, ?_⟩
  · have h1 := contV_equiv_53b HV HC.e_even HC.e_ne hχC hsC hχ0' hd hL hK haI0 (tendsto_hIid_53e hd) j hj hvol heff
      hVI'
    rwa [ejConst_eq_53e hd j hj] at h1
  · have h1 := contV_equiv_53b HV HC.e_even HC.e_ne hχC hsC hχ0' hd hL hK haII0 hh j hj hvol heff hVII'
    rwa [ejConst_eq_53e hd j hj] at h1
  · obtain ⟨C, hC⟩ := b_upper_designI_unif_53q Pe HV HC.e_even HC.e_ne hχC hsC hχ0' hd hL hK haI0 j hj hvol heff
      (hGj j) hVI' hDb bI hγbe
    exact ⟨C, hC.mono fun n hn Θ' hx hxD => hn (fun n => firstN_53e n Θ') hx hxD⟩
  · have hfd' : Differentiable ℝ fun ω => Real.exp (Pe.ℓ Pe.θ0 Pe.η0 ω) := by rw [hℓ]; exact hfd
    have hlog' : ∀ ω (k : Fin d), |fderiv ℝ (fun ξ => Real.log (Real.exp (Pe.ℓ Pe.θ0 Pe.η0 ξ))) ω
        (EuclideanSpace.single k 1)| ≤ Cl / (1 + ‖ω‖) := by
      have e : (fun ξ => Real.log (Real.exp (Pe.ℓ Pe.θ0 Pe.η0 ξ))) =
          fun ξ => Real.log (Real.exp (P.ℓ P.θ0 P.η0 ξ)) := funext fun ξ => by
        rw [P1ScoreLocal'.ret_ℓ_truth_q P Dr hR]
      rw [e]; exact hlog
    obtain ⟨Cg, hCg⟩ := hgrad
    obtain ⟨cb, hcb, hblev⟩ := hbl
    have hscb : Pe.sc bI = fun ω => P.Dℓ P.θ0 P.η0 ω (Pi.single bI 1) := funext (hsc bI)
    exact MLEJets.QuadMLR53k.cor_quad_b_designI_ae_nl_53k HV HC.e_even HC.e_ne hχC hsC hχ0' hd hL hK haI0 j hj hvol
      heff (hGj j) hVI' hDb hfr hvol hρac hρD hc hlow Pe hfd' hlog' bI hγbe (by rw [hscb]; exact hdiff bI)
      (Cgr := Cg) (fun ω => by rw [hscb]; exact hCg bI ω)
      ⟨cb, hcb, hblev.mono fun K hK => by rw [hscb]; exact hK bI⟩

end MLEJets.CorQuadR53s
