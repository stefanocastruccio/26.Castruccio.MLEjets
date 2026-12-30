import Mathlib
import MLEJets.Bridge.CorQuadEff_53q
import MLEJets.Bridge.CondDesign_53q

/-!
# `cor:quad` assembled, review defects fixed

Paper: `supp/part1.tex` l.867, Corollary `cor:quad`, and the Matérn sentence after it. 

* **D1** (`V_j` is the paper's `V_j`). The variances are now **defined by the paper's formula**
  `V_j = κ_χ(G⁻¹)_{jj}/D_{N,jj}`: `κ_χ = kappaChi_53b L χ` and `G = GcContBd_52y e γ` are the objects of the limit law.
  There is no free `eff` and no free `G_j`. Every constant is stated with the paper's taper efficiency
  `eff(χ) = (∫χ²)²/(|D|∫χ⁴) = TaperEff.effTap volume χ D` (a `let`). Each bundle also states:
  - `eff(χ) > 0`;
  - `κ_χ = L^d/(|D̄| eff(χ))` (`kappaChi_eq_effTap_53q`);
  - in setting (a), `(G⁻¹)_{jj} = 1` (`ginv_J1_53q`, `ginv_J0_53q`); in (b), `(G⁻¹)_{jj} > 0` (`ginv_diag_pos_53q`).
* **D2** (conditionally on the design). Each bundle states the conditional weak convergence on both designs: for
  every bounded Lipschitz `g`,
  `T ↦ ∫ g(D_N^{1/2}(ϑ(μ̂^T(y, T)) - ϑ)) dP_Y(y) → ∫ g(μ₀⁻¹z) dN(0, μ₀²κ_χG⁻¹)(z)` in probability over the design
  (`cond_limit_designI_53q`, `cond_limit_strat_53q`). The coupling conjuncts of 53k are kept.
* **D3** (`J = 1`, design (I)). The almost-sure clause keeps the information conjuncts of
  `ml_efficient_designI_ae_53i`: `I_n(τ) = n/2`, `ΔIΔ → Γ` (`thm:gdlan`(a)), `InfoAss M` and `IdentAss M H`.
* **D4** (quantifier order in (b)). The three (b) bounds are stated with `∃ C` before `∀ design`. The design-(I) and
  design-(II) products are stated as `∃ C, ∀ᶠ n, ∀ realisation`, so `n₀` does not depend on the realisation
  (`info_upper_unif_53q`, `b_upper_designI_unif_53q`, `b_upper_strat_unif_53q`).
* M3: on design (II), `#cells ∼ |D̄|h^{-d}` is stated.
* M5: `ρ ≪ vol` is dropped (it follows from `DesignI.dens`).

The bundles: **`cor_quad_paper_53q`** (setting (a), `J = 1`), **`cor_quad_paper_tau_53q`** (setting (a), `J = 0`),
**`cor_quad_paper_b_53q`** (setting (b), any jet).

No `sorry`, no new axiom.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Real Metric Matrix WithLp Asymptotics Set
open scoped Topology NNReal

namespace MLEJets.CorQuadR53q

open GaussianLean GaussianLean.Skeleton.LK MLEJets.Bridge MLEJets.StratInfoR53i AsymptoticStats.RandomDesign
open GaussianLean.ContPathR52s GaussianLean.ContPathR52x MLEJets.ContPathBridgeR52y
open MLEJets.ContPathBridgeR52s MLEJets.ContPathBridgeR52x MLEJets.ContPathBridgeR53b MLEJets.PolarR53e
open MLEJets.QuadCoupR53e MLEJets.QuadMLR53i MLEJets.StratMLR53k

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

variable {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N]

set_option maxHeartbeats 16000000 in
/-- **`cor:quad`, setting (a) with one boundary coefficient** (`J = 1`, `γ₁ = d/2`, no nuisance coordinates,
`ass:L` in `(τ, θ₁)` with `σ₁ = ẽ₁`), designs (I) and (II), with the paper's `V_j = κ_χ(G⁻¹)_{jj}/D_{N,jj}` and the
paper's `eff(χ)`:
* the continuous modification `Y'`;
* `eff(χ) > 0`, `κ_χ = L^d/(|D̄| eff(χ))`, `(G⁻¹)_{jj} = 1`; `#cells ∼ |D̄|h^{-d}` on design (II);
* the limit on both designs, `D_N^{1/2}(ϑ̂^T - ϑ) ⇒ N(0, κ_χG⁻¹)`;
* conditionally on the design: the coupling and the conditional weak convergence (every bounded Lipschitz `g`);
* `V₀ ∼ 2(2π)^d/(|D̄| eff(χ) |B₁| N^d)`, `V₁ ∼ 2(2π)^d/(|D̄| eff(χ) ‖ẽ₁‖² log N)` on both designs;
* (a), design (I), almost surely: `I^eff_n(τ)V_τ ∼ (2π)^d/(|D̄| eff(χ)|B₁|)·n/N^d`, `I^eff_n(θ₁)V₁ → 1/(a eff(χ))`,
  `I_n(τ) = n/2`, `ΔIΔ → Γ`, `ass:info`, `ass:ident`, and maximum likelihood is efficient;
* (a), design (II), every realisation: the same two products (`n = #cells`), and maximum likelihood on the
  stratified designs. -/
theorem cor_quad_paper_53q {f χ : E → ℝ} {b e : Fin 2 → E → ℝ} {μ : Fin 2 → ℝ} {β : ℝ}
    {γ : Fin 2 → ℝ} {γR L K₀ : ℝ} [IsFiniteMeasure (specMeasure_52s f)]
    -- the field (Assumptions A–C of Theorem 3, known smoothness)
    (HC : Microergodic.AssC b e β γ γR) (HAB : Microergodic.AssAB f b μ β γR) (hd : 0 < d)
    (hβd : (d : ℝ) < 2 * β) (hγ0 : γ 0 = 0) (hγ1 : γ 1 = d / 2)
    (hγR : (d : ℝ) / 2 < γR) (heven : ∀ ω, f (-ω) = f ω)
    -- the taper and the band
    (hχ : Taper.IsTaper χ) (hχ0 : ∃ t, χ t ≠ 0) {x₀ : Fin d → ℝ}
    (hbox : tsupport χ ⊆ {x : E | ∀ i, x₀ i ≤ x i ∧ x i ≤ x₀ i + L}) (hL : 0 < L) (hK : 0 < K₀)
    -- the domain, `χ ∈ C_c^∞(D°)`
    {D : Set E} (hDb : Bornology.IsBounded D) (hfr : volume (frontier D) = 0)
    (hvol : 0 < (volume (closure D)).toReal) (hsupp : tsupport χ ⊆ interior D)
    -- design (I): i.i.d. points with density `p ≥ p₀` where `χ ≠ 0`, `ρ` supported on `D`, `ρ ≥ c·vol` on `D`
    {ρ : Measure E} [IsProbabilityMeasure ρ] {p : E → ℝ≥0} {p₀ : ℝ} (hD : DesignI volume ρ p χ p₀)
    (hρD : ρ Dᶜ = 0) {c : ℝ} (hc : 0 < c)
    (hlow : ENNReal.ofReal c • volume.restrict D ≤ ρ)
    -- design (II): cell sizes `h_m → 0`
    {h : ℕ → ℝ} (hh : Tendsto h atTop (𝓝[>] 0)) (hhpos : ∀ m, 0 < h m)
    -- the family (`ass:L` in the coordinates `τ`, `θ₁`), `σ₁ = ẽ₁`, no nuisance coordinates
    (P : P1ScoreLocal' 2 N d) {R : ℝ} (hR : 0 < R)
    {lo hi : Fin 2 → ℝ} (hΘb : ∀ a, lo a < P.θ0 a ∧ P.θ0 a < hi a) (hΘU : Icc lo hi ⊆ P.U)
    (hC2 : P.ScoreC2)
    (hu : ∀ ω, P.Dℓ P.θ0 P.η0 ω (Pi.single 0 1) = 1) (hγ0P : P.γ 0 = 0)
    (hγP : ∀ j : Fin 1, P.γ j.succ = (d : ℝ) / 2)
    (hdiff : ∀ j : Fin 1, Differentiable ℝ fun ω => P.Dℓ P.θ0 P.η0 ω (Pi.single j.succ 1)) {Cg : ℝ}
    (hgrad : ∀ (j : Fin 1) ω, ‖fderiv ℝ (fun ω => P.Dℓ P.θ0 P.η0 ω (Pi.single j.succ 1)) ω‖ ≤
      Cg * GaussianLean.R1.wP ((d : ℝ) / 2 + 1) ω)
    {Cω ρ1 : ℝ} (hCω : 0 ≤ Cω) (hℓd : ∀ ω, ρ1 ≤ ‖ω‖ → DifferentiableAt ℝ (P.ℓ P.θ0 P.η0) ω)
    (hℓb : ∀ ω, ρ1 ≤ ‖ω‖ → ‖fderiv ℝ (P.ℓ P.θ0 P.η0) ω‖ ≤ Cω / (1 + ‖ω‖))
    {σ : Fin 1 → E → ℝ} {M : ℝ} (hσm : ∀ j, Measurable (σ j)) (hσb : ∀ j ω, |σ j ω| ≤ M)
    (hlim : ∀ η > 0, ∃ R : ℝ, ∀ (j : Fin 1) ω, R ≤ ‖ω‖ →
      |‖ω‖ ^ ((d : ℝ) / 2) * P.Dℓ P.θ0 P.η0 ω (Pi.single j.succ 1) - Part1Lower.dirN (σ j) ω| ≤ η)
    (hA : (Part1Lower.gramDir σ).PosDef)
    (G : (Fin 1 → ℝ) → E → ℝ) (hfac : ∀ ϑ ∈ Icc lo hi, ∀ ω, P.ℓ ϑ P.η0 ω = ϑ 0 + G (Fin.tail ϑ) ω)
    (hσe : ∀ y ∈ sphere (0 : E) 1, σ 0 y = e 1 y / e 0 y)
    [FiniteDimensional ℝ N] [MeasurableSpace N] [BorelSpace N]
    {H : Set N} (hH : H ⊆ P.H') (hHR : H ⊆ Metric.ball P.η0 R) (hHc : IsCompact H) (hHv : Convex ℝ H)
    (hη₀ : P.η0 ∈ H) (hint : (intrinsicInterior ℝ H).Nonempty) {ηs : N} (hηs : ηs ∈ H)
    -- the band exponents and the paper's variances `V_j = κ_χ(G⁻¹)_{jj}/D_{N,jj}`
    {aI aII : ℝ} (haI0 : 0 < aI) (haI : aI < MLEJets.Quad.aIid β d) (haII0 : 0 < aII)
    (haII : aII < MLEJets.Quad.aStrat β d)
    {V0I V1I V0II V1II : ℕ → ℝ}
    (hV0I : ∀ n : ℕ, V0I n = kappaChi_53b L χ * ((GcContBd_52y e γ)⁻¹) 0 0 /
      contD_53b b χ L K₀ (cutoff_53b aI ((n : ℝ) ^ (-(1 / (d : ℝ))))) 0)
    (hV1I : ∀ n : ℕ, V1I n = kappaChi_53b L χ * ((GcContBd_52y e γ)⁻¹) 1 1 /
      contD_53b b χ L K₀ (cutoff_53b aI ((n : ℝ) ^ (-(1 / (d : ℝ))))) 1)
    (hV0II : ∀ m, V0II m = kappaChi_53b L χ * ((GcContBd_52y e γ)⁻¹) 0 0 /
      contD_53b b χ L K₀ (cutoff_53b aII (h m)) 0)
    (hV1II : ∀ m, V1II m = kappaChi_53b L χ * ((GcContBd_52y e γ)⁻¹) 1 1 /
      contD_53b b χ L K₀ (cutoff_53b aII (h m)) 1) :
    let S := (μ 0 ^ 2 * kappaChi_53b L χ) • (GcContBd_52y e γ)⁻¹
    let eff := MLEJets.TaperEff.effTap volume χ D
    let Pe := (P1ScoreLocal.retΘ P.toLocal isCompact_Icc (convex_Icc lo hi) hΘU
      (mem_of_mem_nhds (box_nhds hΘb))).extend R hR
    ∃ Y' : E → (E → ℝ) → ℝ, (∀ ω, Continuous fun t => Y' t ω) ∧ (∀ t, Measurable (Y' t)) ∧
      (∀ t, Y' t =ᵐ[gaussianField (specMeasure_52s f)] fun ω => ω t) ∧
    -- D1: `eff(χ) > 0`, `κ_χ = L^d/(|D̄| eff(χ))`, `(G⁻¹)_{jj} = 1`
    (0 < eff ∧ kappaChi_53b L χ = L ^ (d : ℝ) / ((volume (closure D)).toReal * eff) ∧
      ∀ j, ((GcContBd_52y e γ)⁻¹) j j = 1) ∧
    -- design (II): `n = #cells ∼ |D̄| h^{-d}`
    Tendsto (fun m => h m ^ (-(d : ℝ)) / ((stratCells_53i D (h m)).ncard / (volume (closure D)).toReal))
      atTop (𝓝 1) ∧
    -- the limit, design (I)
    (TendstoInDistribution (fun (n : ℕ) ω => MLEJets.Quad.sqrtDiag
        (contD_53b b χ L K₀ (cutoff_53b aI ((n : ℝ) ^ (-(1 / (d : ℝ))))))
        (MLEJets.Quad.vartheta (quadMuHat_53e b χ L K₀ Y' (fun k => quadErrI_53e n p Y' χ (freqPt L k))
          (cutoff_53b aI ((n : ℝ) ^ (-(1 / (d : ℝ))))) ω) - MLEJets.Quad.vartheta (toLp 2 μ))) atTop
      (fun ω => (μ 0)⁻¹ • ω)
      (fun _ => (gaussianField (specMeasure_52s f)).prod (Measure.infinitePi fun _ : ℕ => ρ))
      (multivariateGaussian 0 S) ∧
      HasLaw (fun ω : EuclideanSpace ℝ (Fin 2) => (μ 0)⁻¹ • ω)
        (multivariateGaussian 0 (kappaChi_53b L χ • (GcContBd_52y e γ)⁻¹)) (multivariateGaussian 0 S)) ∧
    -- the limit, design (II)
    (TendstoInDistribution (fun m ω => MLEJets.Quad.sqrtDiag (contD_53b b χ L K₀ (cutoff_53b aII (h m)))
        (MLEJets.Quad.vartheta (quadMuHat_53e b χ L K₀ Y'
          (fun k => quadErrII_53i (D := D) (hs := h) m Y' χ (freqPt L k)) (cutoff_53b aII (h m)) ω) -
          MLEJets.Quad.vartheta (toLp 2 μ))) atTop
      (fun ω => (μ 0)⁻¹ • ω) (fun _ => (gaussianField (specMeasure_52s f)).prod (stratLaw_53i D h))
      (multivariateGaussian 0 S)) ∧
    -- also conditionally on the design, (I) and (II)
    (∀ ε : ℝ, 0 < ε → AsymptoticStats.TendstoInProb (fun _ => Measure.infinitePi fun _ : ℕ => ρ) atTop
      (fun (n : ℕ) Θ => ((gaussianField (specMeasure_52s f))
        {y | ε ≤ ‖quadDiffI_53e b χ L K₀ Y' p aI n (y, Θ)‖}).toReal) 0) ∧
    (∀ ε : ℝ, 0 < ε → AsymptoticStats.TendstoInProb (fun _ => stratLaw_53i D h) atTop
      (fun m Θ => ((gaussianField (specMeasure_52s f))
        {y | ε ≤ ‖quadDiffII_53i b χ L K₀ Y' D h aII m (y, Θ)‖}).toReal) 0) ∧
    -- D2: conditional weak convergence given the design, (I) and (II), every bounded Lipschitz `g`
    (∀ (g : EuclideanSpace ℝ (Fin 2) → ℝ) (Kg : ℝ≥0) (Mg : ℝ), LipschitzWith Kg g → (∀ x, |g x| ≤ Mg) →
      AsymptoticStats.TendstoInProb (fun _ => Measure.infinitePi fun _ : ℕ => ρ) atTop
        (fun (n : ℕ) Θ => ∫ y, g (MLEJets.Quad.sqrtDiag
          (contD_53b b χ L K₀ (cutoff_53b aI ((n : ℝ) ^ (-(1 / (d : ℝ))))))
          (MLEJets.Quad.vartheta (quadMuHat_53e b χ L K₀ Y' (fun k => quadErrI_53e n p Y' χ (freqPt L k))
            (cutoff_53b aI ((n : ℝ) ^ (-(1 / (d : ℝ))))) (y, Θ)) - MLEJets.Quad.vartheta (toLp 2 μ)))
            ∂(gaussianField (specMeasure_52s f)))
        (∫ z, g ((μ 0)⁻¹ • z) ∂(multivariateGaussian 0 S))) ∧
    (∀ (g : EuclideanSpace ℝ (Fin 2) → ℝ) (Kg : ℝ≥0) (Mg : ℝ), LipschitzWith Kg g → (∀ x, |g x| ≤ Mg) →
      AsymptoticStats.TendstoInProb (fun _ => stratLaw_53i D h) atTop
        (fun m Θ => ∫ y, g (MLEJets.Quad.sqrtDiag (contD_53b b χ L K₀ (cutoff_53b aII (h m)))
          (MLEJets.Quad.vartheta (quadMuHat_53e b χ L K₀ Y'
            (fun k => quadErrII_53i (D := D) (hs := h) m Y' χ (freqPt L k)) (cutoff_53b aII (h m)) (y, Θ)) -
            MLEJets.Quad.vartheta (toLp 2 μ))) ∂(gaussianField (specMeasure_52s f)))
        (∫ z, g ((μ 0)⁻¹ • z) ∂(multivariateGaussian 0 S))) ∧
    -- the variances, (I) and (II)
    (V0I ~[atTop] (fun n : ℕ => 2 * (2 * π) ^ (d : ℝ) / ((volume (closure D)).toReal * eff *
        (volume : Measure E).real (ball 0 1) * (((n : ℝ) ^ (-(1 / (d : ℝ)))) ^ (-aI)) ^ (d : ℝ))) ∧
      V1I ~[atTop] (fun n : ℕ => 2 * (2 * π) ^ (d : ℝ) / ((volume (closure D)).toReal * eff *
        sphNormSq_53e e 1 * (aI * Real.log (1 / (n : ℝ) ^ (-(1 / (d : ℝ)))))))) ∧
    (V0II ~[atTop] (fun m => 2 * (2 * π) ^ (d : ℝ) / ((volume (closure D)).toReal * eff *
        (volume : Measure E).real (ball 0 1) * (h m ^ (-aII)) ^ (d : ℝ))) ∧
      V1II ~[atTop] (fun m => 2 * (2 * π) ^ (d : ℝ) / ((volume (closure D)).toReal * eff *
        sphNormSq_53e e 1 * (aII * Real.log (1 / h m))))) ∧
    -- (a), design (I), almost surely
    (∀ᵐ Θ ∂(Measure.infinitePi fun _ : ℕ => ρ), ∃ hx : ∀ n, Function.Injective (firstN_53e n Θ),
      let x : ∀ n, Fin n → E := fun n => firstN_53e n Θ
      let M := P1ScoreFamily.model Pe (fun n => n + 1) (fun n => x (n + 1)) (fun n => hx (n + 1)) (Icc lo hi) D
        (P1ScoreFamily.fieldO Pe (fun n => n + 1) (fun n => x (n + 1)) (fun n => hx (n + 1)) D)
        (P1ScoreFamily.trG Pe (fun n => n + 1) (fun n => x (n + 1)) (fun n => hx (n + 1)))
        (P1ScoreFamily.klG Pe (fun n => n + 1) (fun n => x (n + 1)) (fun n => hx (n + 1)))
        (P1ScoreFamily.klM' Pe (fun n => n + 1) (fun n => x (n + 1)) (fun n => hx (n + 1)))
      let cD := 2 * ((volume (closure D)).toReal / (2 * d * (2 * π) ^ d))
      ((fun n => 1 / (Pe.Iθ (fun n => n) x hx n)⁻¹ 0 0 * V0I n) ~[atTop]
          (fun n : ℕ => (2 * π) ^ (d : ℝ) /
            ((volume (closure D)).toReal * eff * (volume : Measure E).real (ball 0 1)) *
            ((n : ℝ) / (((n : ℝ) ^ (-(1 / (d : ℝ)))) ^ (-aI)) ^ (d : ℝ))) ∧
        Tendsto (fun n => 1 / (Pe.Iθ (fun n => n) x hx n)⁻¹ 1 1 * V1I n) atTop (𝓝 (1 / (aI * eff)))) ∧
      -- D3: the information conjuncts of `ml_efficient_designI_ae_53i`
      (∀ n, Pe.Iθ (fun n => n) x hx n 0 0 = n / 2) ∧
      (∀ a b : Fin 2, Tendsto (fun n => gdlanDelta cD (Part1Lower.gramDir σ) n (finSuccEquiv 1 a) *
          Pe.Iθ (fun n => n) x hx n a b * gdlanDelta cD (Part1Lower.gramDir σ) n (finSuccEquiv 1 b)) atTop
        (𝓝 (gdlanGamma (Part1Lower.gramDir σ) (finSuccEquiv 1 a) (finSuccEquiv 1 b)))) ∧
      InfoAss M ∧ IdentAss M H ∧
      (∀ H₁ ∈ ({{ηs}, H} : Set (Set N)), ∀ S : ∀ n, EuclideanSpace ℝ (Fin (n + 1)) → (Fin 2 → ℝ) × N,
        MaxSel M.E.L (Pb M.E M.E.η₀) M.Uθ H₁ S →
        ConvP (Pb M.E M.E.η₀) (fun n ω => ‖(S n ω).1 - (M.E.Γ n M.E.η₀)⁻¹ *ᵥ M.E.Z n M.E.η₀ ω‖) ∧
        ∀ η ∈ H, ExpandsUnder M.E (fun n ω => (S n ω).1) η η ∧ AttainsAt M.E (fun n ω => (S n ω).1) η)) ∧
    -- (a), design (II), every realisation: the information–variance products
    (∀ Θ : StratSpace_53i D h, ∀ hΘ : (∀ i (j : ↥(cellsF_53i D (h i))), Θ i j ∈ cube (h i) j.1),
      (fun m => 1 / (designInfo_53i Pe (stratDesign_53i D (h m) (realize_53i Θ m))
          (stratInj_53i hDb hhpos (realize_mem_53i hDb hhpos hΘ) m))⁻¹ 0 0 * V0II m)
        ~[atTop] (fun m => (2 * π) ^ (d : ℝ) /
          ((volume (closure D)).toReal * eff * (volume : Measure E).real (ball 0 1)) *
          ((stratCells_53i D (h m)).ncard / (h m ^ (-aII)) ^ (d : ℝ))) ∧
      Tendsto (fun m => 1 / (designInfo_53i Pe (stratDesign_53i D (h m) (realize_53i Θ m))
          (stratInj_53i hDb hhpos (realize_mem_53i hDb hhpos hΘ) m))⁻¹ 1 1 * V1II m) atTop
        (𝓝 (1 / (aII * eff)))) ∧
    -- (a), design (II), every realisation: maximum likelihood on the stratified designs
    (∀ (T : ℕ → (Fin d → ℤ) → E) (hT : ∀ m j, cube (h m) j ⊆ D → T m j ∈ cube (h m) j),
      ∃ m₀ : ℕ, (∀ m, 1 ≤ (stratCells_53i D (h (m + m₀))).ncard) ∧
      let K : ℕ → ℕ := fun m => (stratCells_53i D (h (m + m₀))).ncard
      let x : ∀ m, Fin (K m) → E := fun m => stratDesign_53i D (h (m + m₀)) (T (m + m₀))
      let hx : ∀ m, Function.Injective (x m) := fun m =>
        stratInj_53i hDb (fun m => hhpos (m + m₀)) (fun m => hT (m + m₀)) m
      let M := P1ScoreFamily.model Pe K x hx (Icc lo hi) D (P1ScoreFamily.fieldO Pe K x hx D)
        (P1ScoreFamily.trG Pe K x hx) (P1ScoreFamily.klG Pe K x hx) (P1ScoreFamily.klM' Pe K x hx)
      InfoAss M ∧ IdentAss M H ∧
      (∀ H₁ ∈ ({{ηs}, H} : Set (Set N)), ∀ S : ∀ n, EuclideanSpace ℝ (Fin (K n)) → (Fin 2 → ℝ) × N,
        MaxSel M.E.L (Pb M.E M.E.η₀) M.Uθ H₁ S →
        ConvP (Pb M.E M.E.η₀) (fun n ω => ‖(S n ω).1 - (M.E.Γ n M.E.η₀)⁻¹ *ᵥ M.E.Z n M.E.η₀ ω‖) ∧
        ∀ η ∈ H, ExpandsUnder M.E (fun n ω => (S n ω).1) η η ∧ AttainsAt M.E (fun n ω => (S n ω).1) η))  := by
  intro S eff Pe
  have hmono : StrictMono γ := by
    refine Fin.strictMono_iff_lt_succ.2 fun i => ?_
    fin_cases i
    simp only [Fin.zero_eta, Fin.isValue, Fin.castSucc_zero, Fin.succ_zero_eq_one, hγ0, hγ1]
    have : (0 : ℝ) < d := by exact_mod_cast hd
    linarith
  have hγle : ∀ j, γ j ≤ d / 2 := fun j => by
    fin_cases j
    · simp only [Fin.zero_eta, Fin.isValue, hγ0]; have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith
    · simp only [Fin.mk_one, Fin.isValue, hγ1]; exact le_rfl
  have hρac : ρ ≪ volume := by rw [hD.dens]; exact withDensity_absolutelyContinuous _ _
  have heff : 0 < eff := effTap_pos_53q hχ hχ0 hfr hvol
  have hG : ∀ j, ((GcContBd_52y e γ)⁻¹) j j = 1 := ginv_J1_53q HC hd hβd hγ0 hγ1 hγR
  have hV0I' : ∀ n : ℕ, V0I n = L ^ (d : ℝ) / ((volume (closure D)).toReal * eff) * 1 /
      contD_53b b χ L K₀ (cutoff_53b aI ((n : ℝ) ^ (-(1 / (d : ℝ))))) 0 := fun n => by
    rw [hV0I, V_paper_eq_53q hχ hχ0 L hfr hvol, hG]
  have hV1I' : ∀ n : ℕ, V1I n = L ^ (d : ℝ) / ((volume (closure D)).toReal * eff) * 1 /
      contD_53b b χ L K₀ (cutoff_53b aI ((n : ℝ) ^ (-(1 / (d : ℝ))))) 1 := fun n => by
    rw [hV1I, V_paper_eq_53q hχ hχ0 L hfr hvol, hG]
  have hV0II' : ∀ m, V0II m = L ^ (d : ℝ) / ((volume (closure D)).toReal * eff) * 1 /
      contD_53b b χ L K₀ (cutoff_53b aII (h m)) 0 := fun m => by
    rw [hV0II, V_paper_eq_53q hχ hχ0 L hfr hvol, hG]
  have hV1II' : ∀ m, V1II m = L ^ (d : ℝ) / ((volume (closure D)).toReal * eff) * 1 /
      contD_53b b χ L K₀ (cutoff_53b aII (h m)) 1 := fun m => by
    rw [hV1II, V_paper_eq_53q hχ hχ0 L hfr hvol, hG]
  obtain ⟨Y', hYc, hYm, hmod, hlI, hlII, hcI, hcII, hVI, hVII, hae, hIIprod, hIIml⟩ :=
    cor_quad_paper_53k HC HAB hd hβd hγ0 hγ1 hγR heven hχ hχ0 hbox hL hK hDb hfr hvol hsupp hD hρac hρD hc hlow
      hh hhpos P hR hΘb hΘU hC2 hu hγ0P hγP hdiff hgrad hCω hℓd hℓb hσm hσb hlim hA G hfac hσe hH hHR hHc hHv hη₀
      hint hηs haI0 haI haII0 haII heff hV0I' hV1I' hV0II' hV1II'
  have hml := ml_efficient_designI_ae_53i P hR hd hΘb hΘU hC2 hDb hfr hvol hρac hρD hc hlow hu hγ0P hγP hdiff hgrad
    hCω hℓd hℓb hσm hσb hlim hA G hfac hH hHR hHc hHv hη₀ hint hηs
  refine ⟨Y', hYc, hYm, hmod, ⟨heff, kappaChi_eq_effTap_53q hχ hχ0 L hfr hvol, hG⟩,
    (tendsto_n_strat_53i hd hDb hfr hvol hh).2, hlI, hlII, hcI, hcII,
    fun g Kg Mg hg hgb => cond_limit_designI_53q HC HAB hd hβd hγ0 hmono hγle hγR heven hχ hχ0 hbox hL hK hYc hYm
      hmod hD haI0 haI hg hgb,
    fun g Kg Mg hg hgb => cond_limit_strat_53q HC HAB hd hβd hγ0 hmono hγle hγR heven hχ hχ0 hbox hL hK hYc hYm
      hmod hDb hsupp hh hhpos haII0 haII hg hgb,
    hVI, hVII, ?_, hIIprod, hIIml⟩
  filter_upwards [hae, hml] with Θ h1 h2
  obtain ⟨hx, hprod, hmlc⟩ := h1
  obtain ⟨_hx, a1, a2, a3, a4, -, -⟩ := h2
  exact ⟨hx, hprod, a1, a2, a3, a4, hmlc⟩

set_option maxHeartbeats 16000000 in
/-- **`cor:quad`, setting (a) without boundary coefficient** (`J = 0`, the jet `τ`), designs (I) and (II), with the
paper's `V_τ = κ_χ(G⁻¹)_{00}/D_{N,00}` and `eff(χ)`: as `cor_quad_paper_53q`, with `I^eff_n(τ) = n/2`,
`I^eff_n(τ)V_τ ∼ (2π)^d/(|D̄| eff(χ)|B₁|)·n/N^d`, `ass:info`, `ass:ident` and maximum likelihood on both designs. -/
theorem cor_quad_paper_tau_53q {f χ : E → ℝ} {b e : Fin 1 → E → ℝ} {μ : Fin 1 → ℝ} {β : ℝ}
    {γ : Fin 1 → ℝ} {γR L K₀ : ℝ} [IsFiniteMeasure (specMeasure_52s f)]
    (HC : Microergodic.AssC b e β γ γR) (HAB : Microergodic.AssAB f b μ β γR) (hd : 0 < d)
    (hβd : (d : ℝ) < 2 * β) (hγ0 : γ 0 = 0) (hγR : (d : ℝ) / 2 < γR) (heven : ∀ ω, f (-ω) = f ω)
    (hχ : Taper.IsTaper χ) (hχ0 : ∃ t, χ t ≠ 0) {x₀ : Fin d → ℝ}
    (hbox : tsupport χ ⊆ {x : E | ∀ i, x₀ i ≤ x i ∧ x i ≤ x₀ i + L}) (hL : 0 < L) (hK : 0 < K₀)
    {D : Set E} (hDb : Bornology.IsBounded D) (hfr : volume (frontier D) = 0)
    (hvol : 0 < (volume (closure D)).toReal) (hsupp : tsupport χ ⊆ interior D)
    {ρ : Measure E} [IsProbabilityMeasure ρ] {p : E → ℝ≥0} {p₀ : ℝ} (hD : DesignI volume ρ p χ p₀)
    (hρD : ρ Dᶜ = 0)
    {h : ℕ → ℝ} (hh : Tendsto h atTop (𝓝[>] 0)) (hhpos : ∀ m, 0 < h m)
    (P : P1ScoreLocal' 1 N d) {R : ℝ} (hR : 0 < R)
    {lo hi : Fin 1 → ℝ} (hΘb : ∀ a, lo a < P.θ0 a ∧ P.θ0 a < hi a) (hΘU : Icc lo hi ⊆ P.U)
    (hC2 : P.ScoreC2) (hu : ∀ ω, P.Dℓ P.θ0 P.η0 ω (Pi.single 0 1) = 1) (hγ0P : P.γ 0 = 0)
    (g : E → ℝ) (hfac : ∀ θ ∈ Icc lo hi, ∀ ω, P.ℓ θ P.η0 ω = θ 0 + g ω)
    [FiniteDimensional ℝ N] [MeasurableSpace N] [BorelSpace N]
    {H : Set N} (hH : H ⊆ P.H') (hHR : H ⊆ Metric.ball P.η0 R) (hHc : IsCompact H) (hHv : Convex ℝ H)
    (hη₀ : P.η0 ∈ H) (hint : (intrinsicInterior ℝ H).Nonempty) {ηs : N} (hηs : ηs ∈ H)
    {aI aII : ℝ} (haI0 : 0 < aI) (haI : aI < MLEJets.Quad.aIid β d) (haII0 : 0 < aII)
    (haII : aII < MLEJets.Quad.aStrat β d) {V0I V0II : ℕ → ℝ}
    (hV0I : ∀ n : ℕ, V0I n = kappaChi_53b L χ * ((GcContBd_52y e γ)⁻¹) 0 0 /
      contD_53b b χ L K₀ (cutoff_53b aI ((n : ℝ) ^ (-(1 / (d : ℝ))))) 0)
    (hV0II : ∀ m, V0II m = kappaChi_53b L χ * ((GcContBd_52y e γ)⁻¹) 0 0 /
      contD_53b b χ L K₀ (cutoff_53b aII (h m)) 0) :
    let S := (μ 0 ^ 2 * kappaChi_53b L χ) • (GcContBd_52y e γ)⁻¹
    let eff := MLEJets.TaperEff.effTap volume χ D
    let Pe := (P1ScoreLocal.retΘ P.toLocal isCompact_Icc (convex_Icc lo hi) hΘU
      (mem_of_mem_nhds (box_nhds hΘb))).extend R hR
    ∃ Y' : E → (E → ℝ) → ℝ, (∀ ω, Continuous fun t => Y' t ω) ∧ (∀ t, Measurable (Y' t)) ∧
      (∀ t, Y' t =ᵐ[gaussianField (specMeasure_52s f)] fun ω => ω t) ∧
    -- D1: `eff(χ) > 0`, `κ_χ = L^d/(|D̄| eff(χ))`, `(G⁻¹)_{jj} = 1`
    (0 < eff ∧ kappaChi_53b L χ = L ^ (d : ℝ) / ((volume (closure D)).toReal * eff) ∧
      ∀ j, ((GcContBd_52y e γ)⁻¹) j j = 1) ∧
    -- design (II): `n = #cells ∼ |D̄| h^{-d}`
    Tendsto (fun m => h m ^ (-(d : ℝ)) / ((stratCells_53i D (h m)).ncard / (volume (closure D)).toReal))
      atTop (𝓝 1) ∧
    (TendstoInDistribution (fun (n : ℕ) ω => MLEJets.Quad.sqrtDiag
        (contD_53b b χ L K₀ (cutoff_53b aI ((n : ℝ) ^ (-(1 / (d : ℝ))))))
        (MLEJets.Quad.vartheta (quadMuHat_53e b χ L K₀ Y' (fun k => quadErrI_53e n p Y' χ (freqPt L k))
          (cutoff_53b aI ((n : ℝ) ^ (-(1 / (d : ℝ))))) ω) - MLEJets.Quad.vartheta (toLp 2 μ))) atTop
      (fun ω => (μ 0)⁻¹ • ω)
      (fun _ => (gaussianField (specMeasure_52s f)).prod (Measure.infinitePi fun _ : ℕ => ρ))
      (multivariateGaussian 0 S) ∧
      HasLaw (fun ω : EuclideanSpace ℝ (Fin 1) => (μ 0)⁻¹ • ω)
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
    (∀ (g : EuclideanSpace ℝ (Fin 1) → ℝ) (Kg : ℝ≥0) (Mg : ℝ), LipschitzWith Kg g → (∀ x, |g x| ≤ Mg) →
      AsymptoticStats.TendstoInProb (fun _ => Measure.infinitePi fun _ : ℕ => ρ) atTop
        (fun (n : ℕ) Θ => ∫ y, g (MLEJets.Quad.sqrtDiag
          (contD_53b b χ L K₀ (cutoff_53b aI ((n : ℝ) ^ (-(1 / (d : ℝ))))))
          (MLEJets.Quad.vartheta (quadMuHat_53e b χ L K₀ Y' (fun k => quadErrI_53e n p Y' χ (freqPt L k))
            (cutoff_53b aI ((n : ℝ) ^ (-(1 / (d : ℝ))))) (y, Θ)) - MLEJets.Quad.vartheta (toLp 2 μ)))
            ∂(gaussianField (specMeasure_52s f)))
        (∫ z, g ((μ 0)⁻¹ • z) ∂(multivariateGaussian 0 S))) ∧
    (∀ (g : EuclideanSpace ℝ (Fin 1) → ℝ) (Kg : ℝ≥0) (Mg : ℝ), LipschitzWith Kg g → (∀ x, |g x| ≤ Mg) →
      AsymptoticStats.TendstoInProb (fun _ => stratLaw_53i D h) atTop
        (fun m Θ => ∫ y, g (MLEJets.Quad.sqrtDiag (contD_53b b χ L K₀ (cutoff_53b aII (h m)))
          (MLEJets.Quad.vartheta (quadMuHat_53e b χ L K₀ Y'
            (fun k => quadErrII_53i (D := D) (hs := h) m Y' χ (freqPt L k)) (cutoff_53b aII (h m)) (y, Θ)) -
            MLEJets.Quad.vartheta (toLp 2 μ))) ∂(gaussianField (specMeasure_52s f)))
        (∫ z, g ((μ 0)⁻¹ • z) ∂(multivariateGaussian 0 S))) ∧
    V0I ~[atTop] (fun n : ℕ => 2 * (2 * π) ^ (d : ℝ) / ((volume (closure D)).toReal * eff *
        (volume : Measure E).real (ball 0 1) * (((n : ℝ) ^ (-(1 / (d : ℝ)))) ^ (-aI)) ^ (d : ℝ))) ∧
    V0II ~[atTop] (fun m => 2 * (2 * π) ^ (d : ℝ) / ((volume (closure D)).toReal * eff *
        (volume : Measure E).real (ball 0 1) * (h m ^ (-aII)) ^ (d : ℝ))) ∧
    (∀ᵐ Θ ∂(Measure.infinitePi fun _ : ℕ => ρ), ∃ hx : ∀ n, Function.Injective (firstN_53e n Θ),
      let x : ∀ n, Fin n → E := fun n => firstN_53e n Θ
      let M := P1ScoreFamily.model Pe (fun n => n + 1) (fun n => x (n + 1)) (fun n => hx (n + 1)) (Icc lo hi) D
        (P1ScoreFamily.fieldO Pe (fun n => n + 1) (fun n => x (n + 1)) (fun n => hx (n + 1)) D)
        (P1ScoreFamily.trG Pe (fun n => n + 1) (fun n => x (n + 1)) (fun n => hx (n + 1)))
        (P1ScoreFamily.klG Pe (fun n => n + 1) (fun n => x (n + 1)) (fun n => hx (n + 1)))
        (P1ScoreFamily.klM' Pe (fun n => n + 1) (fun n => x (n + 1)) (fun n => hx (n + 1)))
      (∀ n, 1 / (Pe.Iθ (fun n => n) x hx n)⁻¹ 0 0 = (n : ℝ) / 2) ∧
      ((fun n => 1 / (Pe.Iθ (fun n => n) x hx n)⁻¹ 0 0 * V0I n) ~[atTop]
          (fun n : ℕ => (2 * π) ^ (d : ℝ) /
            ((volume (closure D)).toReal * eff * (volume : Measure E).real (ball 0 1)) *
            ((n : ℝ) / (((n : ℝ) ^ (-(1 / (d : ℝ)))) ^ (-aI)) ^ (d : ℝ)))) ∧
      InfoAss M ∧ IdentAss M H ∧
      (∀ H₁ ∈ ({{ηs}, H} : Set (Set N)), ∀ S : ∀ n, EuclideanSpace ℝ (Fin (n + 1)) → (Fin 1 → ℝ) × N,
        MaxSel M.E.L (Pb M.E M.E.η₀) M.Uθ H₁ S →
        ConvP (Pb M.E M.E.η₀) (fun n ω => ‖(S n ω).1 - (M.E.Γ n M.E.η₀)⁻¹ *ᵥ M.E.Z n M.E.η₀ ω‖) ∧
        ∀ η ∈ H, ExpandsUnder M.E (fun n ω => (S n ω).1) η η ∧ AttainsAt M.E (fun n ω => (S n ω).1) η)) ∧
    (∀ (T : ℕ → (Fin d → ℤ) → E) (hT : ∀ m j, cube (h m) j ⊆ D → T m j ∈ cube (h m) j),
      ∃ m₀ : ℕ, (∀ m, 1 ≤ (stratCells_53i D (h (m + m₀))).ncard) ∧
      let K : ℕ → ℕ := fun m => (stratCells_53i D (h (m + m₀))).ncard
      let x : ∀ m, Fin (K m) → E := fun m => stratDesign_53i D (h (m + m₀)) (T (m + m₀))
      let hx : ∀ m, Function.Injective (x m) := fun m =>
        stratInj_53i hDb (fun m => hhpos (m + m₀)) (fun m => hT (m + m₀)) m
      let M := P1ScoreFamily.model Pe K x hx (Icc lo hi) D (P1ScoreFamily.fieldO Pe K x hx D)
        (P1ScoreFamily.trG Pe K x hx) (P1ScoreFamily.klG Pe K x hx) (P1ScoreFamily.klM' Pe K x hx)
      (∀ m, 1 / (Pe.Iθ K x hx m)⁻¹ 0 0 = (K m : ℝ) / 2) ∧
      ((fun m => 1 / (Pe.Iθ K x hx m)⁻¹ 0 0 * V0II (m + m₀)) ~[atTop]
          (fun m => (2 * π) ^ (d : ℝ) /
            ((volume (closure D)).toReal * eff * (volume : Measure E).real (ball 0 1)) *
            ((K m : ℝ) / (h (m + m₀) ^ (-aII)) ^ (d : ℝ)))) ∧
      InfoAss M ∧ IdentAss M H ∧
      (∀ H₁ ∈ ({{ηs}, H} : Set (Set N)), ∀ S : ∀ n, EuclideanSpace ℝ (Fin (K n)) → (Fin 1 → ℝ) × N,
        MaxSel M.E.L (Pb M.E M.E.η₀) M.Uθ H₁ S →
        ConvP (Pb M.E M.E.η₀) (fun n ω => ‖(S n ω).1 - (M.E.Γ n M.E.η₀)⁻¹ *ᵥ M.E.Z n M.E.η₀ ω‖) ∧
        ∀ η ∈ H, ExpandsUnder M.E (fun n ω => (S n ω).1) η η ∧ AttainsAt M.E (fun n ω => (S n ω).1) η))  := by
  intro S eff Pe
  have hmono : StrictMono γ := fun i j hij => absurd hij (by rw [Subsingleton.elim i j]; exact lt_irrefl _)
  have hγle : ∀ j, γ j ≤ d / 2 := fun j => by
    rw [Subsingleton.elim j 0, hγ0]; have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith
  have hρac : ρ ≪ volume := by rw [hD.dens]; exact withDensity_absolutelyContinuous _ _
  have heff : 0 < eff := effTap_pos_53q hχ hχ0 hfr hvol
  have hG : ∀ j, ((GcContBd_52y e γ)⁻¹) j j = 1 := ginv_J0_53q HC hd hβd hγ0 hγR
  have hV0I' : ∀ n : ℕ, V0I n = L ^ (d : ℝ) / ((volume (closure D)).toReal * eff) * 1 /
      contD_53b b χ L K₀ (cutoff_53b aI ((n : ℝ) ^ (-(1 / (d : ℝ))))) 0 := fun n => by
    rw [hV0I, V_paper_eq_53q hχ hχ0 L hfr hvol, hG]
  have hV0II' : ∀ m, V0II m = L ^ (d : ℝ) / ((volume (closure D)).toReal * eff) * 1 /
      contD_53b b χ L K₀ (cutoff_53b aII (h m)) 0 := fun m => by
    rw [hV0II, V_paper_eq_53q hχ hχ0 L hfr hvol, hG]
  obtain ⟨Y', hYc, hYm, hmod, hlI, hlII, hcI, hcII, hVI, hVII, hae, hII⟩ :=
    cor_quad_paper_tau_53k HC HAB hd hβd hγ0 hγR heven hχ hχ0 hbox hL hK hDb hfr hvol hsupp hD hρac hρD hh hhpos
      P hR hΘb hΘU hC2 hu hγ0P g hfac hH hHR hHc hHv hη₀ hint hηs haI0 haI haII0 haII heff hV0I' hV0II'
  exact ⟨Y', hYc, hYm, hmod, ⟨heff, kappaChi_eq_effTap_53q hχ hχ0 L hfr hvol, hG⟩,
    (tendsto_n_strat_53i hd hDb hfr hvol hh).2, hlI, hlII, hcI, hcII,
    fun g Kg Mg hg hgb => cond_limit_designI_53q HC HAB hd hβd hγ0 hmono hγle hγR heven hχ hχ0 hbox hL hK hYc hYm
      hmod hD haI0 haI hg hgb,
    fun g Kg Mg hg hgb => cond_limit_strat_53q HC HAB hd hβd hγ0 hmono hγle hγR heven hχ hχ0 hbox hL hK hYc hYm
      hmod hDb hsupp hh hhpos haII0 haII hg hgb,
    hVI, hVII, hae, hII⟩

set_option maxHeartbeats 16000000 in
/-- **`cor:quad`, setting (b)** (a coordinate `θ_b` of order `γ_j < d/2`, any jet, no nuisance coordinates), designs
(I) and (II), all clauses for one model `Pe`, with the paper's `V_j = κ_χ(G⁻¹)_{jj}/D_{N,jj}` and `eff(χ)`:
the continuous modification; `eff(χ) > 0`, `κ_χ = L^d/(|D̄| eff(χ))`, `(G⁻¹)_{jj} > 0`; `#cells ∼ |D̄|h^{-d}`; the
limit, the coupling and the conditional weak convergence on both designs; `V_j ∼ K_jN^{-(d-2γ_j)}`;
`∃ C, ∀ design, (I_n)_{bb} ≤ Cn^{1-2γ_j/d}`; `∃ C, eventually, ∀ realisation, (I_n)_{bb}V_j ≤ C(n/N^d)^{1-2γ_j/d}` on
(I) and on (II); on (II), under `cor:verify`(d), the exact order of `I^eff_n(θ_b)V_j`, `ass:info`, `ass:ident` and
maximum likelihood; on (I), almost surely, `log((I_n)_{bb}V_j)/log n → (1-a)(1-2γ_j/d)`. -/
theorem cor_quad_paper_b_53q {J : ℕ} {f χ : E → ℝ} {b e : Fin (J + 1) → E → ℝ}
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
    -- the conditions of `cor:verify`(d) (design (II): exact order and maximum likelihood)
    (hbl : ∃ cb > 0, ∀ᶠ K' : ℝ in atTop, ∀ a,
      cb * ∫ ω in (closedAnnulus 1 K' : Set E), (1 + ‖ω‖) ^ (-(2 * P.γ a)) ≤
      ∫ ω in (closedAnnulus 1 K' : Set E), P.Dℓ P.θ0 P.η0 ω (Pi.single a 1) ^ 2)
    (hgr : ∃ lam > 0, ∀ᶠ K' : ℝ in atTop, ∀ v : Fin q → ℝ,
      lam * ∑ a, v a ^ 2 * ∫ ω in (closedAnnulus 1 K' : Set E), P.Dℓ P.θ0 P.η0 ω (Pi.single a 1) ^ 2 ≤
        ∫ ω in (closedAnnulus 1 K' : Set E), (∑ a, v a * P.Dℓ P.θ0 P.η0 ω (Pi.single a 1)) ^ 2)
    (Lω : (Fin q → ℝ) → E → (E →L[ℝ] ℝ)) {AL : ℝ} (hAL : 0 ≤ AL)
    (hLd : ∀ θ ∈ Θ, ∀ ω : E, ω ≠ 0 → HasFDerivAt (P.ℓ θ P.η0) (Lω θ ω) ω)
    (hLb : ∀ θ ∈ Θ, ∀ ω : E, ω ≠ 0 → ‖Lω θ ω‖ ≤ AL * GaussianLean.R1.wP 1 ω)
    (Sω : (Fin q → ℝ) → Fin q → E → (E →L[ℝ] ℝ))
    (hSd : ∀ θ ∈ Θ, ∀ a, ∀ ω : E, ω ≠ 0 →
      HasFDerivAt (fun ω' : E => P.Dℓ θ P.η0 ω' (Pi.single a 1)) (Sω θ a ω) ω)
    (hSb : ∀ θ ∈ Θ, ∀ a, ∀ ω : E, ω ≠ 0 →
      ‖Sω θ a ω‖ ≤ AL * (GaussianLean.R1.wP (P.γ a) ω * GaussianLean.R1.wP 1 ω))
    (hglob : ∃ c > (0 : ℝ), ∃ C : ℝ, ∀ᶠ K' : ℝ in atTop, ∀ θ ∈ Θ,
      c * ∑ a, (θ a - P.θ0 a) ^ 2 * (∫ ω in closedBall (0 : E) K', GaussianLean.R1.wP (P.γ a) ω ^ 2) - C ≤
        ∫ ω in closedBall (0 : E) K', (Real.exp (P.ℓ θ P.η0 ω) / Real.exp (P.ℓ P.θ0 P.η0 ω) - 1) ^ 2)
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
    ∃ Y' : E → (E → ℝ) → ℝ, (∀ ω, Continuous fun t => Y' t ω) ∧ (∀ t, Measurable (Y' t)) ∧
      (∀ t, Y' t =ᵐ[gaussianField (specMeasure_52s f)] fun ω => ω t) ∧
    -- D1: `eff(χ) > 0`, `κ_χ = L^d/(|D̄| eff(χ))`, `(G⁻¹)_{jj} > 0`
    (0 < eff ∧ kappaChi_53b L χ = L ^ (d : ℝ) / ((volume (closure D)).toReal * eff) ∧
      ∀ j, 0 < ((GcContBd_52y e γ)⁻¹) j j) ∧
    -- design (II): `n = #cells ∼ |D̄| h^{-d}`
    Tendsto (fun m => h m ^ (-(d : ℝ)) / ((stratCells_53i D (h m)).ncard / (volume (closure D)).toReal))
      atTop (𝓝 1) ∧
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
    -- design (II), under `cor:verify`(d): exact order and maximum likelihood, every realisation
    (∀ (T : ℕ → (Fin d → ℤ) → E) (hT : ∀ m j, cube (h m) j ⊆ D → T m j ∈ cube (h m) j),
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
  obtain ⟨Y', hYc, hYm, hmod, hlI, hlII, hcI, hcII, hVIe, hVIIe, -, -, -, hdII, hae⟩ :=
    cor_quad_paper_b_53k HC HAB hd hβd hγ0 hmono hγle hγR heven hχ hχ0 hbox hL hK hDb hfr hvol hsupp hD hρac hρD
      hc hlow hh hhpos P hR hΘc hΘcv hΘU hΘ hC2 hγd hdiff hgrad hfd hlog hbl hgr Lω hAL hLd hLb Sω hSd hSb hglob
      hH hHR hHc hHv hη₀ hint hηs j hj bI hγb haI0 haI haII0 haII heff (hGj j) hVI' hVII'
  have hγbe : Pe.γ bI = γ j := hγb
  refine ⟨Y', hYc, hYm, hmod, ⟨heff, kappaChi_eq_effTap_53q hχ hχ0 L hfr hvol, hGj⟩,
    (tendsto_n_strat_53i hd hDb hfr hvol hh).2, hlI, hlII, hcI, hcII,
    fun g Kg Mg hg hgb => cond_limit_designI_53q HC HAB hd hβd hγ0 hmono hγle hγR heven hχ hχ0 hbox hL hK hYc hYm
      hmod hD haI0 haI hg hgb,
    fun g Kg Mg hg hgb => cond_limit_strat_53q HC HAB hd hβd hγ0 hmono hγle hγR heven hχ hχ0 hbox hL hK hYc hYm
      hmod hDb hsupp hh hhpos haII0 haII hg hgb,
    hVIe, hVIIe,
    MLEJets.Bridge.P1ScoreFamily.UnifR53q.info_upper_unif_53q Pe hd hDb bI (by rw [hγbe]; exact hj),
    ?_, b_upper_strat_unif_53q Pe HV HC.e_even HC.e_ne hχC hsC hχ0' hd hL hK haII0 j hj hvol heff (hGj j) hDb hfr
      hvol hh hhpos hVII' bI hγbe, hdII, hae⟩
  obtain ⟨C, hC⟩ := b_upper_designI_unif_53q Pe HV HC.e_even HC.e_ne hχC hsC hχ0' hd hL hK haI0 j hj hvol heff
    (hGj j) hVI' hDb bI hγbe
  exact ⟨C, hC.mono fun n hn Θ' hx hxD => hn (fun n => firstN_53e n Θ') hx hxD⟩

set_option maxHeartbeats 16000000 in
/-- **`cor:quad`(a), `J = 1`, for one model (M1)**: `cor_quad_paper_53q` with the linkage hypotheses
`exp(ℓ(ϑ₀, η₀)) = f` (the family's true density is the field's spectral density) and `ϑ₀ = (log μ₀, μ₁/μ₀)` (its
truth is `ϑ(μ)`), which then also hold for the extended family `Pe` on which the information and maximum-likelihood
clauses are stated. -/
theorem cor_quad_paper_linked_53q {f χ : E → ℝ} {b e : Fin 2 → E → ℝ} {μ : Fin 2 → ℝ} {β : ℝ}
    {γ : Fin 2 → ℝ} {γR L K₀ : ℝ} [IsFiniteMeasure (specMeasure_52s f)]
    -- the field (Assumptions A–C of Theorem 3, known smoothness)
    (HC : Microergodic.AssC b e β γ γR) (HAB : Microergodic.AssAB f b μ β γR) (hd : 0 < d)
    (hβd : (d : ℝ) < 2 * β) (hγ0 : γ 0 = 0) (hγ1 : γ 1 = d / 2)
    (hγR : (d : ℝ) / 2 < γR) (heven : ∀ ω, f (-ω) = f ω)
    -- the taper and the band
    (hχ : Taper.IsTaper χ) (hχ0 : ∃ t, χ t ≠ 0) {x₀ : Fin d → ℝ}
    (hbox : tsupport χ ⊆ {x : E | ∀ i, x₀ i ≤ x i ∧ x i ≤ x₀ i + L}) (hL : 0 < L) (hK : 0 < K₀)
    -- the domain, `χ ∈ C_c^∞(D°)`
    {D : Set E} (hDb : Bornology.IsBounded D) (hfr : volume (frontier D) = 0)
    (hvol : 0 < (volume (closure D)).toReal) (hsupp : tsupport χ ⊆ interior D)
    -- design (I): i.i.d. points with density `p ≥ p₀` where `χ ≠ 0`, `ρ` supported on `D`, `ρ ≥ c·vol` on `D`
    {ρ : Measure E} [IsProbabilityMeasure ρ] {p : E → ℝ≥0} {p₀ : ℝ} (hD : DesignI volume ρ p χ p₀)
    (hρD : ρ Dᶜ = 0) {c : ℝ} (hc : 0 < c)
    (hlow : ENNReal.ofReal c • volume.restrict D ≤ ρ)
    -- design (II): cell sizes `h_m → 0`
    {h : ℕ → ℝ} (hh : Tendsto h atTop (𝓝[>] 0)) (hhpos : ∀ m, 0 < h m)
    -- the family (`ass:L` in the coordinates `τ`, `θ₁`), `σ₁ = ẽ₁`, no nuisance coordinates
    (P : P1ScoreLocal' 2 N d) {R : ℝ} (hR : 0 < R)
    {lo hi : Fin 2 → ℝ} (hΘb : ∀ a, lo a < P.θ0 a ∧ P.θ0 a < hi a) (hΘU : Icc lo hi ⊆ P.U)
    (hC2 : P.ScoreC2)
    (hu : ∀ ω, P.Dℓ P.θ0 P.η0 ω (Pi.single 0 1) = 1) (hγ0P : P.γ 0 = 0)
    (hγP : ∀ j : Fin 1, P.γ j.succ = (d : ℝ) / 2)
    (hdiff : ∀ j : Fin 1, Differentiable ℝ fun ω => P.Dℓ P.θ0 P.η0 ω (Pi.single j.succ 1)) {Cg : ℝ}
    (hgrad : ∀ (j : Fin 1) ω, ‖fderiv ℝ (fun ω => P.Dℓ P.θ0 P.η0 ω (Pi.single j.succ 1)) ω‖ ≤
      Cg * GaussianLean.R1.wP ((d : ℝ) / 2 + 1) ω)
    {Cω ρ1 : ℝ} (hCω : 0 ≤ Cω) (hℓd : ∀ ω, ρ1 ≤ ‖ω‖ → DifferentiableAt ℝ (P.ℓ P.θ0 P.η0) ω)
    (hℓb : ∀ ω, ρ1 ≤ ‖ω‖ → ‖fderiv ℝ (P.ℓ P.θ0 P.η0) ω‖ ≤ Cω / (1 + ‖ω‖))
    {σ : Fin 1 → E → ℝ} {M : ℝ} (hσm : ∀ j, Measurable (σ j)) (hσb : ∀ j ω, |σ j ω| ≤ M)
    (hlim : ∀ η > 0, ∃ R : ℝ, ∀ (j : Fin 1) ω, R ≤ ‖ω‖ →
      |‖ω‖ ^ ((d : ℝ) / 2) * P.Dℓ P.θ0 P.η0 ω (Pi.single j.succ 1) - Part1Lower.dirN (σ j) ω| ≤ η)
    (hA : (Part1Lower.gramDir σ).PosDef)
    (G : (Fin 1 → ℝ) → E → ℝ) (hfac : ∀ ϑ ∈ Icc lo hi, ∀ ω, P.ℓ ϑ P.η0 ω = ϑ 0 + G (Fin.tail ϑ) ω)
    (hσe : ∀ y ∈ sphere (0 : E) 1, σ 0 y = e 1 y / e 0 y)
    [FiniteDimensional ℝ N] [MeasurableSpace N] [BorelSpace N]
    {H : Set N} (hH : H ⊆ P.H') (hHR : H ⊆ Metric.ball P.η0 R) (hHc : IsCompact H) (hHv : Convex ℝ H)
    (hη₀ : P.η0 ∈ H) (hint : (intrinsicInterior ℝ H).Nonempty) {ηs : N} (hηs : ηs ∈ H)
    -- the band exponents and the paper's variances `V_j = κ_χ(G⁻¹)_{jj}/D_{N,jj}`
    {aI aII : ℝ} (haI0 : 0 < aI) (haI : aI < MLEJets.Quad.aIid β d) (haII0 : 0 < aII)
    (haII : aII < MLEJets.Quad.aStrat β d)
    {V0I V1I V0II V1II : ℕ → ℝ}
    (hV0I : ∀ n : ℕ, V0I n = kappaChi_53b L χ * ((GcContBd_52y e γ)⁻¹) 0 0 /
      contD_53b b χ L K₀ (cutoff_53b aI ((n : ℝ) ^ (-(1 / (d : ℝ))))) 0)
    (hV1I : ∀ n : ℕ, V1I n = kappaChi_53b L χ * ((GcContBd_52y e γ)⁻¹) 1 1 /
      contD_53b b χ L K₀ (cutoff_53b aI ((n : ℝ) ^ (-(1 / (d : ℝ))))) 1)
    (hV0II : ∀ m, V0II m = kappaChi_53b L χ * ((GcContBd_52y e γ)⁻¹) 0 0 /
      contD_53b b χ L K₀ (cutoff_53b aII (h m)) 0)
    (hV1II : ∀ m, V1II m = kappaChi_53b L χ * ((GcContBd_52y e γ)⁻¹) 1 1 /
      contD_53b b χ L K₀ (cutoff_53b aII (h m)) 1)
    -- M1: the family is the model of the field: its true density is `f`, its truth is `ϑ(μ)`
    (hlink : ∀ ω, Real.exp (P.ℓ P.θ0 P.η0 ω) = f ω) (hθ : P.θ0 = ![Real.log (μ 0), μ 1 / μ 0]) :
    let S := (μ 0 ^ 2 * kappaChi_53b L χ) • (GcContBd_52y e γ)⁻¹
    let eff := MLEJets.TaperEff.effTap volume χ D
    let Pe := (P1ScoreLocal.retΘ P.toLocal isCompact_Icc (convex_Icc lo hi) hΘU
      (mem_of_mem_nhds (box_nhds hΘb))).extend R hR
    ((∀ ω, Real.exp (Pe.ℓ Pe.θ0 Pe.η0 ω) = f ω) ∧ Pe.θ0 = ![Real.log (μ 0), μ 1 / μ 0]) ∧
    ∃ Y' : E → (E → ℝ) → ℝ, (∀ ω, Continuous fun t => Y' t ω) ∧ (∀ t, Measurable (Y' t)) ∧
      (∀ t, Y' t =ᵐ[gaussianField (specMeasure_52s f)] fun ω => ω t) ∧
    -- D1: `eff(χ) > 0`, `κ_χ = L^d/(|D̄| eff(χ))`, `(G⁻¹)_{jj} = 1`
    (0 < eff ∧ kappaChi_53b L χ = L ^ (d : ℝ) / ((volume (closure D)).toReal * eff) ∧
      ∀ j, ((GcContBd_52y e γ)⁻¹) j j = 1) ∧
    -- design (II): `n = #cells ∼ |D̄| h^{-d}`
    Tendsto (fun m => h m ^ (-(d : ℝ)) / ((stratCells_53i D (h m)).ncard / (volume (closure D)).toReal))
      atTop (𝓝 1) ∧
    -- the limit, design (I)
    (TendstoInDistribution (fun (n : ℕ) ω => MLEJets.Quad.sqrtDiag
        (contD_53b b χ L K₀ (cutoff_53b aI ((n : ℝ) ^ (-(1 / (d : ℝ))))))
        (MLEJets.Quad.vartheta (quadMuHat_53e b χ L K₀ Y' (fun k => quadErrI_53e n p Y' χ (freqPt L k))
          (cutoff_53b aI ((n : ℝ) ^ (-(1 / (d : ℝ))))) ω) - MLEJets.Quad.vartheta (toLp 2 μ))) atTop
      (fun ω => (μ 0)⁻¹ • ω)
      (fun _ => (gaussianField (specMeasure_52s f)).prod (Measure.infinitePi fun _ : ℕ => ρ))
      (multivariateGaussian 0 S) ∧
      HasLaw (fun ω : EuclideanSpace ℝ (Fin 2) => (μ 0)⁻¹ • ω)
        (multivariateGaussian 0 (kappaChi_53b L χ • (GcContBd_52y e γ)⁻¹)) (multivariateGaussian 0 S)) ∧
    -- the limit, design (II)
    (TendstoInDistribution (fun m ω => MLEJets.Quad.sqrtDiag (contD_53b b χ L K₀ (cutoff_53b aII (h m)))
        (MLEJets.Quad.vartheta (quadMuHat_53e b χ L K₀ Y'
          (fun k => quadErrII_53i (D := D) (hs := h) m Y' χ (freqPt L k)) (cutoff_53b aII (h m)) ω) -
          MLEJets.Quad.vartheta (toLp 2 μ))) atTop
      (fun ω => (μ 0)⁻¹ • ω) (fun _ => (gaussianField (specMeasure_52s f)).prod (stratLaw_53i D h))
      (multivariateGaussian 0 S)) ∧
    -- also conditionally on the design, (I) and (II)
    (∀ ε : ℝ, 0 < ε → AsymptoticStats.TendstoInProb (fun _ => Measure.infinitePi fun _ : ℕ => ρ) atTop
      (fun (n : ℕ) Θ => ((gaussianField (specMeasure_52s f))
        {y | ε ≤ ‖quadDiffI_53e b χ L K₀ Y' p aI n (y, Θ)‖}).toReal) 0) ∧
    (∀ ε : ℝ, 0 < ε → AsymptoticStats.TendstoInProb (fun _ => stratLaw_53i D h) atTop
      (fun m Θ => ((gaussianField (specMeasure_52s f))
        {y | ε ≤ ‖quadDiffII_53i b χ L K₀ Y' D h aII m (y, Θ)‖}).toReal) 0) ∧
    -- D2: conditional weak convergence given the design, (I) and (II), every bounded Lipschitz `g`
    (∀ (g : EuclideanSpace ℝ (Fin 2) → ℝ) (Kg : ℝ≥0) (Mg : ℝ), LipschitzWith Kg g → (∀ x, |g x| ≤ Mg) →
      AsymptoticStats.TendstoInProb (fun _ => Measure.infinitePi fun _ : ℕ => ρ) atTop
        (fun (n : ℕ) Θ => ∫ y, g (MLEJets.Quad.sqrtDiag
          (contD_53b b χ L K₀ (cutoff_53b aI ((n : ℝ) ^ (-(1 / (d : ℝ))))))
          (MLEJets.Quad.vartheta (quadMuHat_53e b χ L K₀ Y' (fun k => quadErrI_53e n p Y' χ (freqPt L k))
            (cutoff_53b aI ((n : ℝ) ^ (-(1 / (d : ℝ))))) (y, Θ)) - MLEJets.Quad.vartheta (toLp 2 μ)))
            ∂(gaussianField (specMeasure_52s f)))
        (∫ z, g ((μ 0)⁻¹ • z) ∂(multivariateGaussian 0 S))) ∧
    (∀ (g : EuclideanSpace ℝ (Fin 2) → ℝ) (Kg : ℝ≥0) (Mg : ℝ), LipschitzWith Kg g → (∀ x, |g x| ≤ Mg) →
      AsymptoticStats.TendstoInProb (fun _ => stratLaw_53i D h) atTop
        (fun m Θ => ∫ y, g (MLEJets.Quad.sqrtDiag (contD_53b b χ L K₀ (cutoff_53b aII (h m)))
          (MLEJets.Quad.vartheta (quadMuHat_53e b χ L K₀ Y'
            (fun k => quadErrII_53i (D := D) (hs := h) m Y' χ (freqPt L k)) (cutoff_53b aII (h m)) (y, Θ)) -
            MLEJets.Quad.vartheta (toLp 2 μ))) ∂(gaussianField (specMeasure_52s f)))
        (∫ z, g ((μ 0)⁻¹ • z) ∂(multivariateGaussian 0 S))) ∧
    -- the variances, (I) and (II)
    (V0I ~[atTop] (fun n : ℕ => 2 * (2 * π) ^ (d : ℝ) / ((volume (closure D)).toReal * eff *
        (volume : Measure E).real (ball 0 1) * (((n : ℝ) ^ (-(1 / (d : ℝ)))) ^ (-aI)) ^ (d : ℝ))) ∧
      V1I ~[atTop] (fun n : ℕ => 2 * (2 * π) ^ (d : ℝ) / ((volume (closure D)).toReal * eff *
        sphNormSq_53e e 1 * (aI * Real.log (1 / (n : ℝ) ^ (-(1 / (d : ℝ)))))))) ∧
    (V0II ~[atTop] (fun m => 2 * (2 * π) ^ (d : ℝ) / ((volume (closure D)).toReal * eff *
        (volume : Measure E).real (ball 0 1) * (h m ^ (-aII)) ^ (d : ℝ))) ∧
      V1II ~[atTop] (fun m => 2 * (2 * π) ^ (d : ℝ) / ((volume (closure D)).toReal * eff *
        sphNormSq_53e e 1 * (aII * Real.log (1 / h m))))) ∧
    -- (a), design (I), almost surely
    (∀ᵐ Θ ∂(Measure.infinitePi fun _ : ℕ => ρ), ∃ hx : ∀ n, Function.Injective (firstN_53e n Θ),
      let x : ∀ n, Fin n → E := fun n => firstN_53e n Θ
      let M := P1ScoreFamily.model Pe (fun n => n + 1) (fun n => x (n + 1)) (fun n => hx (n + 1)) (Icc lo hi) D
        (P1ScoreFamily.fieldO Pe (fun n => n + 1) (fun n => x (n + 1)) (fun n => hx (n + 1)) D)
        (P1ScoreFamily.trG Pe (fun n => n + 1) (fun n => x (n + 1)) (fun n => hx (n + 1)))
        (P1ScoreFamily.klG Pe (fun n => n + 1) (fun n => x (n + 1)) (fun n => hx (n + 1)))
        (P1ScoreFamily.klM' Pe (fun n => n + 1) (fun n => x (n + 1)) (fun n => hx (n + 1)))
      let cD := 2 * ((volume (closure D)).toReal / (2 * d * (2 * π) ^ d))
      ((fun n => 1 / (Pe.Iθ (fun n => n) x hx n)⁻¹ 0 0 * V0I n) ~[atTop]
          (fun n : ℕ => (2 * π) ^ (d : ℝ) /
            ((volume (closure D)).toReal * eff * (volume : Measure E).real (ball 0 1)) *
            ((n : ℝ) / (((n : ℝ) ^ (-(1 / (d : ℝ)))) ^ (-aI)) ^ (d : ℝ))) ∧
        Tendsto (fun n => 1 / (Pe.Iθ (fun n => n) x hx n)⁻¹ 1 1 * V1I n) atTop (𝓝 (1 / (aI * eff)))) ∧
      -- D3: the information conjuncts of `ml_efficient_designI_ae_53i`
      (∀ n, Pe.Iθ (fun n => n) x hx n 0 0 = n / 2) ∧
      (∀ a b : Fin 2, Tendsto (fun n => gdlanDelta cD (Part1Lower.gramDir σ) n (finSuccEquiv 1 a) *
          Pe.Iθ (fun n => n) x hx n a b * gdlanDelta cD (Part1Lower.gramDir σ) n (finSuccEquiv 1 b)) atTop
        (𝓝 (gdlanGamma (Part1Lower.gramDir σ) (finSuccEquiv 1 a) (finSuccEquiv 1 b)))) ∧
      InfoAss M ∧ IdentAss M H ∧
      (∀ H₁ ∈ ({{ηs}, H} : Set (Set N)), ∀ S : ∀ n, EuclideanSpace ℝ (Fin (n + 1)) → (Fin 2 → ℝ) × N,
        MaxSel M.E.L (Pb M.E M.E.η₀) M.Uθ H₁ S →
        ConvP (Pb M.E M.E.η₀) (fun n ω => ‖(S n ω).1 - (M.E.Γ n M.E.η₀)⁻¹ *ᵥ M.E.Z n M.E.η₀ ω‖) ∧
        ∀ η ∈ H, ExpandsUnder M.E (fun n ω => (S n ω).1) η η ∧ AttainsAt M.E (fun n ω => (S n ω).1) η)) ∧
    -- (a), design (II), every realisation: the information–variance products
    (∀ Θ : StratSpace_53i D h, ∀ hΘ : (∀ i (j : ↥(cellsF_53i D (h i))), Θ i j ∈ cube (h i) j.1),
      (fun m => 1 / (designInfo_53i Pe (stratDesign_53i D (h m) (realize_53i Θ m))
          (stratInj_53i hDb hhpos (realize_mem_53i hDb hhpos hΘ) m))⁻¹ 0 0 * V0II m)
        ~[atTop] (fun m => (2 * π) ^ (d : ℝ) /
          ((volume (closure D)).toReal * eff * (volume : Measure E).real (ball 0 1)) *
          ((stratCells_53i D (h m)).ncard / (h m ^ (-aII)) ^ (d : ℝ))) ∧
      Tendsto (fun m => 1 / (designInfo_53i Pe (stratDesign_53i D (h m) (realize_53i Θ m))
          (stratInj_53i hDb hhpos (realize_mem_53i hDb hhpos hΘ) m))⁻¹ 1 1 * V1II m) atTop
        (𝓝 (1 / (aII * eff)))) ∧
    -- (a), design (II), every realisation: maximum likelihood on the stratified designs
    (∀ (T : ℕ → (Fin d → ℤ) → E) (hT : ∀ m j, cube (h m) j ⊆ D → T m j ∈ cube (h m) j),
      ∃ m₀ : ℕ, (∀ m, 1 ≤ (stratCells_53i D (h (m + m₀))).ncard) ∧
      let K : ℕ → ℕ := fun m => (stratCells_53i D (h (m + m₀))).ncard
      let x : ∀ m, Fin (K m) → E := fun m => stratDesign_53i D (h (m + m₀)) (T (m + m₀))
      let hx : ∀ m, Function.Injective (x m) := fun m =>
        stratInj_53i hDb (fun m => hhpos (m + m₀)) (fun m => hT (m + m₀)) m
      let M := P1ScoreFamily.model Pe K x hx (Icc lo hi) D (P1ScoreFamily.fieldO Pe K x hx D)
        (P1ScoreFamily.trG Pe K x hx) (P1ScoreFamily.klG Pe K x hx) (P1ScoreFamily.klM' Pe K x hx)
      InfoAss M ∧ IdentAss M H ∧
      (∀ H₁ ∈ ({{ηs}, H} : Set (Set N)), ∀ S : ∀ n, EuclideanSpace ℝ (Fin (K n)) → (Fin 2 → ℝ) × N,
        MaxSel M.E.L (Pb M.E M.E.η₀) M.Uθ H₁ S →
        ConvP (Pb M.E M.E.η₀) (fun n ω => ‖(S n ω).1 - (M.E.Γ n M.E.η₀)⁻¹ *ᵥ M.E.Z n M.E.η₀ ω‖) ∧
        ∀ η ∈ H, ExpandsUnder M.E (fun n ω => (S n ω).1) η η ∧ AttainsAt M.E (fun n ω => (S n ω).1) η))  := by
  intro S eff Pe
  refine ⟨⟨fun ω => (congrArg Real.exp (P1ScoreLocal'.ret_ℓ_truth_q P _ hR ω)).trans (hlink ω), hθ⟩, ?_⟩
  exact cor_quad_paper_53q HC HAB hd hβd hγ0 hγ1 hγR heven hχ hχ0 hbox hL hK hDb hfr hvol hsupp hD hρD hc hlow hh
    hhpos P hR hΘb hΘU hC2 hu hγ0P hγP hdiff hgrad hCω hℓd hℓb hσm hσb hlim hA G hfac hσe hH hHR hHc hHv hη₀ hint
    hηs haI0 haI haII0 haII hV0I hV1I hV0II hV1II

end MLEJets.CorQuadR53q
