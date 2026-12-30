import MLEJets.GridTaper.ClosedformHeadline
import MLEJets.GridTaper.ClosedformA2Close
import MLEJets.GridTaper.ClosedformBGeneral

/-!
# `cor:closedform` (paper `sections/part1.tex:93-99`), the whole corollary in one statement

**`closedform_all`** is the conjunction of
* **headline + (a1)** (`closedform_headline_a`, Matérn range, `d = 4`): CLT of `α̂²` at rate `√D_{N,11}`, and
  `bnd/var → eff ∈ (0,1]`, `var/bnd → eff⁻¹` (same rate as ML), `eff < 1` for a non-flat taper;
* **(a2)** (`MLEJets.ClosedformA2W.closedform_a2_whittle`, coefficient of the boundary order, any linear jet model
  `GridModelPaper`, Whittle bound `Ĩ_{h,jj}⁻¹`): `bnd/var → eff_tap`;
* **(a3)** (the taper efficiency, same theorem): `eff_tap ≤ 1`, and `eff_tap < 1` unless the taper is flat;
* **headline + (b)** (`closedform_headline_b`, Matérn leading term, `ν` known, `1 ≤ d ≤ 3`): companion CLT for
  `μ̂₀`, `bnd/var → eff ∈ (0,1)`, `var/bnd → eff⁻¹`; and (`closedform_b_general`) for any `GridModelPaper` with
  `J = 0`, any `d`: `bnd/var → eff_tap · eff_freq < 1`.

Hypotheses left: only the paper's model and design in every clause (Matérn parameters / `GridModelPaper`,
smooth compactly supported taper in `D`, grid in `D`, Gaussian data, `0 < c < 1`, `γ_j = d/2` for (a2)).
Restrictions that are the library's, not the paper's: (b)-Matérn has `d ≤ 3` (the library's Matérn companion
model needs `γ_R = 2 > d/2`); the general `J = 0` clause of (b) has no restriction on `d`. In (a2) the bound is
the inverse of the diagonal Whittle information `Ĩ_{h,jj}` (the paper's comparison object).

No `sorry`, no `axiom`.
-/

open Real MeasureTheory Filter Topology GaussianLean ProbabilityTheory AsymptoticStats Microergodic Metric
open GaussianLean.Poisson

namespace MLEJets.Bridge.MaternGrid

namespace MaternParams

/-- **`cor:closedform`, all clauses.** -/
theorem closedform_all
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
    (hDf₂ : volume Dd₂ ≠ ⊤)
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
    (hDf₀ : volume Dd₀ ≠ ⊤) :
    -- headline + (a1)
    ((∃ W : Ω' → ℝ,
      TendstoInDistribution (fun N ω => Real.sqrt (gramDiag ((P.compDesign1 L K₀ c χ).K N)
          ((P.compDesign1 L K₀ c χ).a N) 1) *
          ((P.pilot2 ((P.compDesign1 L K₀ c χ).est N (ξ N ω).ofLp)).2 - P.α0 ^ 2)) atTop W Pr P' ∧
      HasLaw W (gaussianReal 0 (kappaChi χ L / P.pw ^ 2).toNNReal) P') ∧
    ∃ eff : ℝ, 0 < eff ∧ eff ≤ 1 ∧
      Tendsto (fun n => (Q.model.withJNorm (volume.real Dd / (2 * π) ^ 4)).Δ n 1 ^ 2 *
        (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ 1 1 /
        (kappaChi χ L / P.pw ^ 2 / gramDiag ((P.compDesign1 L K₀ c χ).K n) ((P.compDesign1 L K₀ c χ).a n) 1))
        atTop (𝓝 eff) ∧
      Tendsto (fun n => (kappaChi χ L / P.pw ^ 2 /
          gramDiag ((P.compDesign1 L K₀ c χ).K n) ((P.compDesign1 L K₀ c χ).a n) 1) /
        ((Q.model.withJNorm (volume.real Dd / (2 * π) ^ 4)).Δ n 1 ^ 2 * (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ 1 1))
        atTop (𝓝 eff⁻¹) ∧
      ((¬ ∀ᵐ x ∂(volume.restrict Dd), χ x ^ 2 = (∫ y, χ y ^ 2) / volume.real Dd) → eff < 1)) ∧
    -- (a2) + (a3)
    (Tendsto (fun N => (MLEJets.ClosedformA2W.whInfo D₂ f₂ (volume.real Dd₂) j N)⁻¹ /
        (μ₂ 0 ^ 2 * kappaChi D₂.χ D₂.L * (gridGc e₂ β₂ γ₂ D₂.c)⁻¹ j j / gramDiag (D₂.K N) (D₂.a N) j)) atTop
        (𝓝 (MLEJets.TaperEff.effTap volume D₂.χ Dd₂)) ∧
      MLEJets.TaperEff.effTap volume D₂.χ Dd₂ ≤ 1 ∧
      ((¬ ∀ᵐ x ∂(volume.restrict Dd₂), D₂.χ x ^ 2 = (∫ y, D₂.χ y ^ 2) / volume.real Dd₂) →
        MLEJets.TaperEff.effTap volume D₂.χ Dd₂ < 1)) ∧
    -- headline + (b), Matérn
    (TendstoInDistribution
      (fun N ω => Matrix.toEuclideanCLM (𝕜 := ℝ)
        (sqrtD ((Pb.compDesign Lb K₀b cb χb Pb.bM).K N) ((Pb.compDesign Lb K₀b cb χb Pb.bM).a N))
        (WithLp.toLp 2 ((Pb.compDesign Lb K₀b cb χb Pb.bM).est N (ξb N ω).ofLp) - WithLp.toLp 2 Pb.μM))
      atTop Yb Prb Pb' ∧
    ∃ eff : ℝ, 0 < eff ∧ eff < 1 ∧
      Tendsto (fun n => (Pb.μM 0 ^ 2 * (Pb.model.toAB.withJNorm (volume.real Ddb / (2 * π) ^ d)).Δ n 0 ^ 2) /
        (Pb.μM 0 ^ 2 * kappaChi χb Lb * (gridGc (eM (d := d)) Pb.pw (fun _ => (0 : ℝ)) cb)⁻¹ 0 0 /
          gramDiag ((Pb.compDesign Lb K₀b cb χb Pb.bM).K n) ((Pb.compDesign Lb K₀b cb χb Pb.bM).a n) 0)) atTop
          (𝓝 eff) ∧
      Tendsto (fun n => (Pb.μM 0 ^ 2 * kappaChi χb Lb * (gridGc (eM (d := d)) Pb.pw (fun _ => (0 : ℝ)) cb)⁻¹ 0 0 /
          gramDiag ((Pb.compDesign Lb K₀b cb χb Pb.bM).K n) ((Pb.compDesign Lb K₀b cb χb Pb.bM).a n) 0) /
        (Pb.μM 0 ^ 2 * (Pb.model.toAB.withJNorm (volume.real Ddb / (2 * π) ^ d)).Δ n 0 ^ 2)) atTop
          (𝓝 eff⁻¹)) ∧
    -- (b), any `J = 0` model
    (Tendsto (fun n => (μ₀ 0 ^ 2 * (MLEJets.ClosedformBBound.jTauTau (volume.real Dd₀) (D₀.h n) d₀)⁻¹) /
        (μ₀ 0 ^ 2 * kappaChi D₀.χ D₀.L * (gridGc e₀ β₀ γ₀ D₀.c)⁻¹ 0 0 / gramDiag (D₀.K n) (D₀.a n) 0)) atTop
      (𝓝 (MLEJets.TaperEff.effTap volume D₀.χ Dd₀ *
        (volume.real (ball (0 : EuclideanSpace ℝ (Fin d₀)) 1) * (D₀.c * π) ^ d₀ / (2 * π) ^ d₀))) ∧
    MLEJets.TaperEff.effTap volume D₀.χ Dd₀ *
      (volume.real (ball (0 : EuclideanSpace ℝ (Fin d₀)) 1) * (D₀.c * π) ^ d₀ / (2 * π) ^ d₀) < 1) :=
  ⟨P.closedform_headline_a Q hQh hpw hL hK₀ hc0 hc1 hh0 hχs hχc hcube hχD hχ0 hD hDf hgrid ξ hξ hY,
    MLEJets.ClosedformA2W.closedform_a2_general_whittle M₂ j hj hχD₂ hχ0₂ hD₂ hDf₂,
    Pb.closedform_headline_b hd hd3 hLb hK₀b hc0b hc1b hh0b hχsb hχcb hcubeb hχDb hχ0b hDb hDfb hgridb ξb hξb hYb,
    MLEJets.ClosedformBMatern.closedform_b_general M₀ hχD₀ hχ0₀ hD₀ hDf₀⟩

end MaternParams

end MLEJets.Bridge.MaternGrid
