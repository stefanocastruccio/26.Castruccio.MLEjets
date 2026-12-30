import MLEJets.GridTaper.ClosedformBundleAllSharp

/-!
# `cor:closedform`, all clauses, with the companion CLT conjoined in (a2) and (b)-general

**`closedform_all_sharp_clt`** is `closedform_all_sharp` with the companion central limit theorem
(`Microergodic.thm_grid_a_J_full`, Theorem 5(a) of Castruccio (2026) on grids) added to clause (a2)
(any linear jet model, boundary coordinate) and to clause (b) for any companion model with `J = 0`, so that
every clause now states both the CLT of the spectral moment estimator and its efficiency against the bound.
Review item (6).

No `sorry`, no `axiom`.
-/

open Real MeasureTheory Filter Topology GaussianLean ProbabilityTheory AsymptoticStats Microergodic Metric
open GaussianLean.Poisson

namespace MLEJets.Bridge.MaternGrid

namespace MaternParams

/-- **`cor:closedform`, all clauses**, explicit efficiencies, with the companion CLT in (a1), (a2), (b)-Matérn and
(b)-general. -/
theorem closedform_all_sharp_clt
    -- (a1): Matérn range, `d = 4`
    (P : MaternParams 4) {L K₀ c : ℝ} {χ : Freq 4 → ℝ} {Dd : Set (Freq 4)}
    {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)} {Pr : (N : ℕ) → Measure (Ω N)}
    [∀ N, IsProbabilityMeasure (Pr N)]
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    (Q : MaternRange.RangeParams 4) (hQh : ∀ n, Q.h n = P.h n) (hpw : Q.pw = P.pw)
    (hL : 0 < L) (hK₀ : 0 < K₀) (hc0 : 0 < c) (hc1 : c < 1) (hh0 : Tendsto P.h atTop (𝓝 0))
    (hχs : ContDiff ℝ (⊤ : ℕ∞) χ) (hχc : HasCompactSupport χ)
    (hcube : ∃ a : Freq 4, tsupport χ ⊆ {x | ∀ i, a i ≤ x i ∧ x i ≤ a i + L})
    (hχD : tsupport χ ⊆ Dd) (hχ0 : χ 0 ≠ 0) (hD : MeasurableSet Dd) (hDf : volume Dd ≠ ⊤)
    (hgrid : ∀ n (k : Fin 4 → ℤ), P.h n • zE k ∈ Dd ↔ ∃ j, P.m n j = k)
    (ξ : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin ((P.compDesign1 L K₀ c χ).n N)))
    (hξ : ∀ N, HasLaw (ξ N) (multivariateGaussian 0 ((P.compDesign1 L K₀ c χ).S P.fC N)) (Pr N))
    {Y : Ω' → EuclideanSpace ℝ (Fin 2)}
    (hY : HasLaw Y (multivariateGaussian 0 ((P.μJ1 0 ^ 2 * kappaChi χ L) •
      (gridGc (eJ1 (d := 4)) P.pw γJ1 c)⁻¹)) P')
    -- (a2), (a3): any linear jet model, boundary coordinate `j`
    {d₂ J₂ : ℕ} {D₂ : GridDesign d₂ J₂} {f₂ : Freq d₂ → ℝ} {μ₂ : Fin (J₂ + 1) → ℝ}
    {e₂ : Fin (J₂ + 1) → Freq d₂ → ℝ} {β₂ : ℝ} {γ₂ : Fin (J₂ + 1) → ℝ} {γR₂ : ℝ}
    (M₂ : GridModelPaper D₂ f₂ μ₂ e₂ β₂ γ₂ γR₂) (j : Fin (J₂ + 1)) (hj : γ₂ j = d₂ / 2)
    {Dd₂ : Set (Freq d₂)} (hχD₂ : tsupport D₂.χ ⊆ Dd₂) (hχ0₂ : D₂.χ 0 ≠ 0) (hD₂ : MeasurableSet Dd₂)
    (hDf₂ : volume Dd₂ ≠ ⊤) (hG₂ : MLEJets.ClosedformA2W.WhGrowth D₂ f₂ γ₂ (volume.real Dd₂))
    {Γ₂ : Matrix (Fin (J₂ + 1)) (Fin (J₂ + 1)) ℝ}
    (hΓ₂ : Tendsto (fun N => GaussianLean.DecoupledInverse.normalize
      (MLEJets.ClosedformA2W.whMat D₂ f₂ (volume.real Dd₂) N)) atTop (𝓝 Γ₂)) (hΓpd₂ : Γ₂.PosDef)
    {Ω₂ : ℕ → Type*} {mΩ₂ : ∀ N, MeasurableSpace (Ω₂ N)} {Pr₂ : (N : ℕ) → Measure (Ω₂ N)}
    [∀ N, IsProbabilityMeasure (Pr₂ N)]
    {Ω₂' : Type*} {mΩ₂' : MeasurableSpace Ω₂'} {P₂' : Measure Ω₂'} [IsProbabilityMeasure P₂']
    (ξ₂ : (N : ℕ) → Ω₂ N → EuclideanSpace ℝ (Fin (D₂.n N)))
    (hξ₂ : ∀ N, HasLaw (ξ₂ N) (multivariateGaussian 0 (D₂.S f₂ N)) (Pr₂ N))
    {Y₂ : Ω₂' → EuclideanSpace ℝ (Fin (J₂ + 1))}
    (hY₂ : HasLaw Y₂ (multivariateGaussian 0
      ((μ₂ 0 ^ 2 * kappaChi D₂.χ D₂.L) • (gridGc e₂ β₂ γ₂ D₂.c)⁻¹)) P₂')
    -- (b): Matérn leading term, `ν` known, `1 ≤ d ≤ 3`
    {d : ℕ} (Pb : MaternParams d) {Lb K₀b cb : ℝ} {χb : Freq d → ℝ} {Ddb : Set (Freq d)}
    {Ωb : ℕ → Type*} {mΩb : ∀ N, MeasurableSpace (Ωb N)} {Prb : (N : ℕ) → Measure (Ωb N)}
    [∀ N, IsProbabilityMeasure (Prb N)]
    {Ωb' : Type*} {mΩb' : MeasurableSpace Ωb'} {Pb' : Measure Ωb'} [IsProbabilityMeasure Pb']
    (hd : 1 ≤ d) (hd3 : d ≤ 3)
    (hLb : 0 < Lb) (hK₀b : 0 < K₀b) (hc0b : 0 < cb) (hc1b : cb < 1) (hh0b : Tendsto Pb.h atTop (𝓝 0))
    (hχsb : ContDiff ℝ (⊤ : ℕ∞) χb) (hχcb : HasCompactSupport χb)
    (hcubeb : ∃ a : Freq d, tsupport χb ⊆ {x | ∀ i, a i ≤ x i ∧ x i ≤ a i + Lb})
    (hχDb : tsupport χb ⊆ Ddb) (hχ0b : χb 0 ≠ 0) (hDb : MeasurableSet Ddb) (hDfb : volume Ddb ≠ ⊤)
    (hgridb : ∀ n (k : Fin d → ℤ), Pb.h n • zE k ∈ Ddb ↔ ∃ j, Pb.m n j = k)
    (ξb : (N : ℕ) → Ωb N → EuclideanSpace ℝ (Fin ((Pb.compDesign Lb K₀b cb χb Pb.bM).n N)))
    (hξb : ∀ N, HasLaw (ξb N) (multivariateGaussian 0 ((Pb.compDesign Lb K₀b cb χb Pb.bM).S Pb.fC N)) (Prb N))
    {Yb : Ωb' → EuclideanSpace ℝ (Fin 1)}
    (hYb : HasLaw Yb (multivariateGaussian 0 ((Pb.μM 0 ^ 2 * kappaChi χb Lb) •
      (gridGc (eM (d := d)) Pb.pw (fun _ => (0 : ℝ)) cb)⁻¹)) Pb')
    -- (b): any companion model with `J = 0`
    {d₀ : ℕ} {D₀ : GridDesign d₀ 0} {f₀ : Freq d₀ → ℝ} {μ₀ : Fin 1 → ℝ}
    {e₀ : Fin 1 → Freq d₀ → ℝ} {β₀ : ℝ} {γ₀ : Fin 1 → ℝ} {γR₀ : ℝ} (M₀ : GridModelPaper D₀ f₀ μ₀ e₀ β₀ γ₀ γR₀)
    {Dd₀ : Set (Freq d₀)} (hχD₀ : tsupport D₀.χ ⊆ Dd₀) (hχ0₀ : D₀.χ 0 ≠ 0) (hD₀ : MeasurableSet Dd₀)
    (hDf₀ : volume Dd₀ ≠ ⊤)
    {Ω₀ : ℕ → Type*} {mΩ₀ : ∀ N, MeasurableSpace (Ω₀ N)} {Pr₀ : (N : ℕ) → Measure (Ω₀ N)}
    [∀ N, IsProbabilityMeasure (Pr₀ N)]
    {Ω₀' : Type*} {mΩ₀' : MeasurableSpace Ω₀'} {P₀' : Measure Ω₀'} [IsProbabilityMeasure P₀']
    (ξ₀ : (N : ℕ) → Ω₀ N → EuclideanSpace ℝ (Fin (D₀.n N)))
    (hξ₀ : ∀ N, HasLaw (ξ₀ N) (multivariateGaussian 0 (D₀.S f₀ N)) (Pr₀ N))
    {Y₀ : Ω₀' → EuclideanSpace ℝ (Fin (0 + 1))}
    (hY₀ : HasLaw Y₀ (multivariateGaussian 0
      ((μ₀ 0 ^ 2 * kappaChi D₀.χ D₀.L) • (gridGc e₀ β₀ γ₀ D₀.c)⁻¹)) P₀') :
    -- headline + (a1)
    ((∃ W : Ω' → ℝ,
      TendstoInDistribution (fun N ω => Real.sqrt (gramDiag ((P.compDesign1 L K₀ c χ).K N)
          ((P.compDesign1 L K₀ c χ).a N) 1) *
          ((P.pilot2 ((P.compDesign1 L K₀ c χ).est N (ξ N ω).ofLp)).2 - P.α0 ^ 2)) atTop W Pr P' ∧
      HasLaw W (gaussianReal 0 (kappaChi χ L / P.pw ^ 2).toNNReal) P') ∧
    0 < MLEJets.TaperEff.effTap volume χ Dd ∧ MLEJets.TaperEff.effTap volume χ Dd < 1 ∧
      Tendsto (fun n => (Q.model.withJNorm (volume.real Dd / (2 * π) ^ 4)).Δ n 1 ^ 2 *
        (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ 1 1 /
        (kappaChi χ L / P.pw ^ 2 / gramDiag ((P.compDesign1 L K₀ c χ).K n) ((P.compDesign1 L K₀ c χ).a n) 1))
        atTop (𝓝 (MLEJets.TaperEff.effTap volume χ Dd)) ∧
      Tendsto (fun n => (kappaChi χ L / P.pw ^ 2 /
          gramDiag ((P.compDesign1 L K₀ c χ).K n) ((P.compDesign1 L K₀ c χ).a n) 1) /
        ((Q.model.withJNorm (volume.real Dd / (2 * π) ^ 4)).Δ n 1 ^ 2 * (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ 1 1))
        atTop (𝓝 (MLEJets.TaperEff.effTap volume χ Dd)⁻¹)) ∧
    -- (a2) + (a3), with the companion CLT (`thm_grid_a_J_full`)
    ((gridGc e₂ β₂ γ₂ D₂.c).PosDef ∧
    TendstoInDistribution
      (fun N ω => Matrix.toEuclideanCLM (𝕜 := ℝ) (sqrtD (D₂.K N) (D₂.a N))
        (WithLp.toLp 2 (D₂.est N (ξ₂ N ω).ofLp) - WithLp.toLp 2 μ₂))
      atTop Y₂ Pr₂ P₂' ∧
    Tendsto (fun N => (MLEJets.ClosedformA2W.whMat D₂ f₂ (volume.real Dd₂) N)⁻¹ j j /
        (μ₂ 0 ^ 2 * kappaChi D₂.χ D₂.L * (gridGc e₂ β₂ γ₂ D₂.c)⁻¹ j j / gramDiag (D₂.K N) (D₂.a N) j)) atTop
        (𝓝 (MLEJets.TaperEff.effTap volume D₂.χ Dd₂)) ∧
      MLEJets.TaperEff.effTap volume D₂.χ Dd₂ < 1) ∧
    -- headline + (b), Matérn
    (TendstoInDistribution
      (fun N ω => Matrix.toEuclideanCLM (𝕜 := ℝ)
        (sqrtD ((Pb.compDesign Lb K₀b cb χb Pb.bM).K N) ((Pb.compDesign Lb K₀b cb χb Pb.bM).a N))
        (WithLp.toLp 2 ((Pb.compDesign Lb K₀b cb χb Pb.bM).est N (ξb N ω).ofLp) - WithLp.toLp 2 Pb.μM))
      atTop Yb Prb Pb' ∧
    0 < (MLEJets.TaperEff.effTap volume χb Ddb * (volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1) * (cb * π) ^ d / (2 * π) ^ d)) ∧ (MLEJets.TaperEff.effTap volume χb Ddb * (volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1) * (cb * π) ^ d / (2 * π) ^ d)) < 1 ∧
      Tendsto (fun n => (Pb.μM 0 ^ 2 * (Pb.model.toAB.withJNorm (volume.real Ddb / (2 * π) ^ d)).Δ n 0 ^ 2) /
        (Pb.μM 0 ^ 2 * kappaChi χb Lb * (gridGc (eM (d := d)) Pb.pw (fun _ => (0 : ℝ)) cb)⁻¹ 0 0 /
          gramDiag ((Pb.compDesign Lb K₀b cb χb Pb.bM).K n) ((Pb.compDesign Lb K₀b cb χb Pb.bM).a n) 0)) atTop
          (𝓝 (MLEJets.TaperEff.effTap volume χb Ddb * (volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1) * (cb * π) ^ d / (2 * π) ^ d))) ∧
      Tendsto (fun n => (Pb.μM 0 ^ 2 * kappaChi χb Lb * (gridGc (eM (d := d)) Pb.pw (fun _ => (0 : ℝ)) cb)⁻¹ 0 0 /
          gramDiag ((Pb.compDesign Lb K₀b cb χb Pb.bM).K n) ((Pb.compDesign Lb K₀b cb χb Pb.bM).a n) 0) /
        (Pb.μM 0 ^ 2 * (Pb.model.toAB.withJNorm (volume.real Ddb / (2 * π) ^ d)).Δ n 0 ^ 2)) atTop
          (𝓝 (MLEJets.TaperEff.effTap volume χb Ddb * (volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1) * (cb * π) ^ d / (2 * π) ^ d))⁻¹)) ∧
    -- (b), any `J = 0` model, with the companion CLT (`thm_grid_a_J_full`)
    ((gridGc e₀ β₀ γ₀ D₀.c).PosDef ∧
    TendstoInDistribution
      (fun N ω => Matrix.toEuclideanCLM (𝕜 := ℝ) (sqrtD (D₀.K N) (D₀.a N))
        (WithLp.toLp 2 (D₀.est N (ξ₀ N ω).ofLp) - WithLp.toLp 2 μ₀))
      atTop Y₀ Pr₀ P₀' ∧
    Tendsto (fun n => (μ₀ 0 ^ 2 * (MLEJets.ClosedformBBound.jTauTau (volume.real Dd₀) (D₀.h n) d₀)⁻¹) /
        (μ₀ 0 ^ 2 * kappaChi D₀.χ D₀.L * (gridGc e₀ β₀ γ₀ D₀.c)⁻¹ 0 0 / gramDiag (D₀.K n) (D₀.a n) 0)) atTop
      (𝓝 (MLEJets.TaperEff.effTap volume D₀.χ Dd₀ *
        (volume.real (ball (0 : EuclideanSpace ℝ (Fin d₀)) 1) * (D₀.c * π) ^ d₀ / (2 * π) ^ d₀))) ∧
    MLEJets.TaperEff.effTap volume D₀.χ Dd₀ *
      (volume.real (ball (0 : EuclideanSpace ℝ (Fin d₀)) 1) * (D₀.c * π) ^ d₀ / (2 * π) ^ d₀) < 1) := by
  obtain ⟨hA1, ⟨hA2, hA3⟩, hB, ⟨hB0, hB0'⟩⟩ := closedform_all_sharp P Q hQh hpw hL hK₀ hc0 hc1 hh0 hχs hχc hcube
    hχD hχ0 hD hDf hgrid ξ hξ hY M₂ j hj hχD₂ hχ0₂ hD₂ hDf₂ hG₂ hΓ₂ hΓpd₂ Pb hd hd3 hLb hK₀b hc0b hc1b hh0b
    hχsb hχcb hcubeb hχDb hχ0b hDb hDfb hgridb ξb hξb hYb M₀ hχD₀ hχ0₀ hD₀ hDf₀
  obtain ⟨hpd₂, hclt₂⟩ := thm_grid_a_J_full D₂ f₂ μ₂ e₂ β₂ γ₂ γR₂ M₂ ξ₂ hξ₂ hY₂
  obtain ⟨hpd₀, hclt₀⟩ := thm_grid_a_J_full D₀ f₀ μ₀ e₀ β₀ γ₀ γR₀ M₀ ξ₀ hξ₀ hY₀
  exact ⟨hA1, ⟨hpd₂, hclt₂, hA2, hA3⟩, hB, ⟨hpd₀, hclt₀, hB0, hB0'⟩⟩

end MaternParams

end MLEJets.Bridge.MaternGrid
