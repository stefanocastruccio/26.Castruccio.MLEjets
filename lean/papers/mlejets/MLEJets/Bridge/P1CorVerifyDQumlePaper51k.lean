import MLEJets.Bridge.P1CorVerifyDQumle51k
import MLEJets.NlBetaQuFR2

/-!
# `prop:qumle` at paper level: the far region without named inputs

* **`cor_verify_d_qumle_paper_51k`**: the ML expansion of `prop:qumle` (`cor:verify`(d), unknown smoothness) on the
  concrete Gaussian experiment, with the far-region data of `cor:far`(b) built (`quFar_blocksS`) and its (FR2) input
  `lem:nlsparse`(b) proved (`quFR2S_of_paper`, `κ₁ = 2/b₋`). The inputs are those of `cor_verify_d_qumle_F3`
  (51i) without the block data, plus `QuFarF` (`ass:nlbeta`(i) on `Θ_c × H`: two-sided power bounds with the
  smoothness coordinate, the nuisance bound, the `ω`-gradient bound; `ass:nlbeta`(iii) on `Θₙ × H₁`), the gradient
  clause of `ass:nlbeta`(i) at every `ω` with `log f` differentiable (`hgradAll`), and `C₀ > 1` (the paper: `C₀ ≥ 2`).
  The remaining named inputs are those of 51i: `LikThm` (thm:lk-main) and the joint `C²` clause of `QuNearF3`.
* **`qumle_far_claim_paper_51k`**: the second claim of `prop:qumle` from the same hypotheses.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBeta

open Filter Topology MeasureTheory Matrix Metric Set GaussianLean GaussianLean.Skeleton MLEJets.Bridge
open GaussianLean.Skeleton.LK GaussianLean.R1 GaussianLean.L2Compression GaussianLean.L2CosSin
  MLEJets.QuClose MLEJets.Part1Lower GaussianLean.Taper
open scoped ENNReal

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

namespace NlBetaFamily

variable {q r : ℕ} (P : NlBetaFamily q r d)

/-- **`prop:qumle` (first claim, ML expansion) at paper level**: the far region of `cor:far`(b) constructed, (FR2)
(`lem:nlsparse`(b)) proved (`quFR2S_of_paper`). Inputs beyond 51i: `QuFarF` (`ass:nlbeta`(i),(iii)), the gradient
clause of `ass:nlbeta`(i) at every `ω` (`hgradAll`), `C₀ > 1`. -/
theorem cor_verify_d_qumle_paper_51k [MeasurableSpace (P2Vec r)]
    (hd : 1 ≤ d) (L : ℕ → ℝ) (Kd : ℕ → ℕ) (x : ∀ n, Fin (Kd n) → E)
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
    {BL : ℝ} (hL : ∀ n, |L n - Real.log (Kd n) / d| ≤ BL) (hK1 : ∀ n, 1 ≤ Kd n)
    {Θn Θc : Set (Fin q → ℝ)} {H H₁ : Set (P2Vec r)} {RΘ CF BH : ℝ}
    (hN : P.QuNearF Θc H (fun j => wP (γ j)) RΘ CF BH)
    {D2ℓ : (Fin q → ℝ) → P2Vec r → E → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ)}
    (hN2 : P.QuNearF2 Θc H (fun j => wP (γ j)) CF D2ℓ)
    {ρ : ℝ} (hρ : 0 < ρ) (hΘn0 : ball P.ϑ0 ρ ⊆ Θn) (hmargin : ∀ θ ∈ Θn, ball θ ρ ⊆ Θc)
    {C0 : ℝ} (hC0 : 0 < C0)
    (hHc : IsCompact H) (hHcv : Convex ℝ H) (hHi : (intrinsicInterior ℝ H).Nonempty) (hH₁ : H₁ ⊆ H)
    (hH₁c : IsClosed H₁) (hH₁n : H₁.Nonempty)
    (Wh : (P.p1CovC L Kd x (P.ΔP L Kd x hx)).Whitening)
    (O : Opq (fun n => EuclideanSpace ℝ (Fin (Kd n))) q (P2Vec r))
    (hLK : LikThm ((P.p1CovC L Kd x (P.ΔP L Kd x hx)).toCovData hx (P.p1CovC_pos L Kd x (P.ΔP L Kd x hx))
      (P.DrC L (P.ΔP L Kd x hx))).toExper
      (P.repQ L Kd x (P.ΔP L Kd x hx) Wh D2ℓ (fun j => wP (γ j)) (cutP (2 * C0) L) RΘ CF BH Θc H
        (P.klG1 L Kd x hx) (P.klG2 L Kd x hx)) O)
    {CG : ℝ} (hF3 : P.QuNearF3 Θc γ CG)
    {c4 C4 : ℝ} (hc4 : 0 < c4)
    (hIV : ∀ s : ℝ, 0 < s → s ≤ 1 / 2 → ∀ᶠ n in atTop,
      ∀ u ∈ P.calU L (P.ΔP L Kd x hx) Θn (cutP C0 L) n,
        c4 * P.QpT L (P.ΔP L Kd x hx) n u γ (s * (Kd n : ℝ) ^ ((d : ℝ)⁻¹)) ≤
          (∫ ω in closedBall (0 : E) (s * (Kd n : ℝ) ^ ((d : ℝ)⁻¹)),
            (P.p1CovC L Kd x (P.ΔP L Kd x hx)).rE n u P.η0 ω ^ 2) + C4)
    {βm βp cP CP Mη G cb K₀ : ℝ} {Lωf : (Fin q → ℝ) → P2Vec r → E → (E →L[ℝ] ℝ)}
    (hFar : P.QuFarF Θc Θn H H₁ βm βp cP CP Mη G cb K₀ Lωf) (hMη : 0 ≤ Mη) (hG : 0 ≤ G) (hC0' : 1 < C0)
    (hgradAll : ∀ θ ∈ Θc, ∀ η ∈ H, Differentiable ℝ (P.ℓ θ η) ∧
      ∀ ω, ‖fderiv ℝ (P.ℓ θ η) ω‖ ≤ G * (1 + ‖ω‖)⁻¹)
    {η₁ : P2Vec r} (hη₁ : η₁ ∈ H₁)
    {S : ∀ n, EuclideanSpace ℝ (Fin (Kd n)) → (Fin q → ℝ) × P2Vec r}
    (hS : MaxSel ((P.p1CovC L Kd x (P.ΔP L Kd x hx)).toCovData hx (P.p1CovC_pos L Kd x (P.ΔP L Kd x hx))
      (P.DrC L (P.ΔP L Kd x hx))).toExper.L
      (Pb ((P.p1CovC L Kd x (P.ΔP L Kd x hx)).toCovData hx (P.p1CovC_pos L Kd x (P.ΔP L Kd x hx))
      (P.DrC L (P.ΔP L Kd x hx))).toExper
        ((P.p1CovC L Kd x (P.ΔP L Kd x hx)).toCovData hx (P.p1CovC_pos L Kd x (P.ΔP L Kd x hx))
      (P.DrC L (P.ΔP L Kd x hx))).toExper.η₀) (fun n => {u | P.cptN L (P.ΔP L Kd x hx) n u ∈ Θn}) H₁ S) :
    ConvP (Pb ((P.p1CovC L Kd x (P.ΔP L Kd x hx)).toCovData hx (P.p1CovC_pos L Kd x (P.ΔP L Kd x hx))
      (P.DrC L (P.ΔP L Kd x hx))).toExper
        ((P.p1CovC L Kd x (P.ΔP L Kd x hx)).toCovData hx (P.p1CovC_pos L Kd x (P.ΔP L Kd x hx))
      (P.DrC L (P.ΔP L Kd x hx))).toExper.η₀)
      (fun n ω => ‖(S n ω).1 - (((P.p1CovC L Kd x (P.ΔP L Kd x hx)).toCovData hx (P.p1CovC_pos L Kd x (P.ΔP L Kd x hx))
      (P.DrC L (P.ΔP L Kd x hx))).toExper.Γ n
        ((P.p1CovC L Kd x (P.ΔP L Kd x hx)).toCovData hx (P.p1CovC_pos L Kd x (P.ΔP L Kd x hx))
      (P.DrC L (P.ΔP L Kd x hx))).toExper.η₀)⁻¹ *ᵥ
        ((P.p1CovC L Kd x (P.ΔP L Kd x hx)).toCovData hx (P.p1CovC_pos L Kd x (P.ΔP L Kd x hx))
      (P.DrC L (P.ΔP L Kd x hx))).toExper.Z n
        ((P.p1CovC L Kd x (P.ΔP L Kd x hx)).toCovData hx (P.p1CovC_pos L Kd x (P.ΔP L Kd x hx))
      (P.DrC L (P.ΔP L Kd x hx))).toExper.η₀ ω‖) := by
  have hβ0 := hFar.βrange _ hN.mem0
  have hβm : (d : ℝ) / 2 < βm := by have := hFar.βlo; linarith
  have hd00 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hbq : 0 < (βm + d / 2) / 2 := div_pos (by linarith) two_pos
  obtain ⟨a₀, Lχ, ha₀, hLχ, ε, hFR2, Cε, η', hη', hεr⟩ := P.quFR2S_of_paper hd Kd x hK hK1 hK₂ hfill hN hFar
    hgradAll (κ₁ := 2 / ((βm + d / 2) / 2)) (by rw [div_mul_cancel₀ _ hbq.ne']; norm_num)
  obtain ⟨c₀, B, hbud, hκB, hlog, -⟩ := P.quFar_blocksS hd L Kd x hx (P.ΔP L Kd x hx) hK hK1 hcs hsep hL hN hFar
    hMη hG hHc hρ hΘn0 hη₁ hC0' ha₀ (by positivity) hLχ (halfSpaceLike_lex (by omega)) hFR2 hη' hεr
  exact P.cor_verify_d_qumle_F3 hd L Kd x hx Lω hCL hLd hLb γ hγ hsdiff hsenv hsgrad hβgrad hgr hbl hDb hxD hK₂ hK
    hfill hcs hsep hL hK1 hN hN2 hρ hΘn0 hmargin hC0 hHc hHcv hHi hH₁ hH₁c hH₁n Wh O hLK hF3 hc4 hIV
    (fun n => P.calU_subset_U L (P.ΔP L Kd x hx) Θn (cutP C0 L) n)
    (fun n => P.diff_calU_subset_farSet L (P.ΔP L Kd x hx) Θn H₁ (cutP C0 L) n) B hbud hκB hlog hη₁ hS

/-- **The second claim of `prop:qumle`** from the paper's far-region hypotheses: with probability `→ 1` the
log-likelihood ratio is `< −(c/2)n(log n)^{-C}` on the far set `Afₙ = {(u,η) : ϑ(n,u) ∈ Θₙ,
|β − β₀| > C₀/Lₙ, η ∈ H₁}` (`n = Kₙ` the number of points). The only named analytic input is `QuFR2`
(`lem:nlsparse`(b)). -/
theorem qumle_far_claim_paper_51k [MeasurableSpace (P2Vec r)] (hd : 1 ≤ d) (L : ℕ → ℝ) (Kd : ℕ → ℕ)
    (x : ∀ n, Fin (Kd n) → E) (hx : ∀ n, Function.Injective (x n)) (Δ : ℕ → Fin q → ℝ)
    (hK : Tendsto (fun n => (Kd n : ℝ)) atTop atTop) (hK1 : ∀ n, 1 ≤ Kd n)
    {cs : ℝ} (hcs : 0 < cs) (hsep : ∀ n j k, j ≠ k → cs * (Kd n : ℝ) ^ (-(1 / (d : ℝ))) ≤ dist (x n j) (x n k))
    {BL : ℝ} (hL : ∀ n, |L n - Real.log (Kd n) / d| ≤ BL)
    {Θc Θn : Set (Fin q → ℝ)} {H H₁ : Set (P2Vec r)} {w₀ : Fin q → E → ℝ} {RΘ CF BH : ℝ}
    (hN : P.QuNearF Θc H w₀ RΘ CF BH) {βm βp cP CP Mη G cb K₀ : ℝ}
    {Lωf : (Fin q → ℝ) → P2Vec r → E → (E →L[ℝ] ℝ)}
    (hFar : P.QuFarF Θc Θn H H₁ βm βp cP CP Mη G cb K₀ Lωf) (hMη : 0 ≤ Mη) (hG : 0 ≤ G)
    (hHc : IsCompact H) {ρ : ℝ} (hρ : 0 < ρ) (hΘn0 : ball P.ϑ0 ρ ⊆ Θn) {η₁ : P2Vec r} (hη₁ : η₁ ∈ H₁)
    {C0 : ℝ} (hC0 : 1 < C0)
    {K₂ : Set E} (hK₂ : (interior K₂).Nonempty) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ K₂, ∃ i, dist (x n i) y ≤ Ch * (Kd n : ℝ) ^ (-(1 / (d : ℝ))))
    (hgradAll : ∀ θ ∈ Θc, ∀ η ∈ H, Differentiable ℝ (P.ℓ θ η) ∧
      ∀ ω, ‖fderiv ℝ (P.ℓ θ η) ω‖ ≤ G * (1 + ‖ω‖)⁻¹) :
    ∃ c CL : ℝ, 0 < c ∧
      Tendsto (fun n => Pb ((P.p1CovC L Kd x Δ).toCovData hx (P.p1CovC_pos L Kd x Δ) (P.DrC L Δ)).toExper
        ((P.p1CovC L Kd x Δ).toCovData hx (P.p1CovC_pos L Kd x Δ) (P.DrC L Δ)).toExper.η₀ n
        {ω | ∃ θ ∈ P.farSet L Δ Θn H₁ (cutP C0 L) n, -(c / 2 * Kd n * Real.log (Kd n) ^ (-CL)) ≤
          ((P.p1CovC L Kd x Δ).toCovData hx (P.p1CovC_pos L Kd x Δ) (P.DrC L Δ)).toExper.L n θ.1 θ.2 ω})
        atTop (𝓝 0) := by
  have hβ0 := hFar.βrange _ hN.mem0
  have hβm : (d : ℝ) / 2 < βm := by have := hFar.βlo; linarith
  have hd00 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hbq : 0 < (βm + d / 2) / 2 := div_pos (by linarith) two_pos
  obtain ⟨a₀, Lχ, ha₀, hLχ, ε, hFR2, Cε, η', hη', hεr⟩ := P.quFR2S_of_paper hd Kd x hK hK1 hK₂ hfill hN hFar
    hgradAll (κ₁ := 2 / ((βm + d / 2) / 2)) (by rw [div_mul_cancel₀ _ hbq.ne']; norm_num)
  obtain ⟨c₀, B, hbud, hκB, hlog, c, CL, hc, hrate⟩ := P.quFar_blocksS hd L Kd x hx Δ hK hK1 hcs hsep hL hN hFar
    hMη hG hHc hρ hΘn0 hη₁ hC0 ha₀ (by positivity) hLχ (halfSpaceLike_lex (by omega)) hFR2 hη' hεr
  exact ⟨c, CL, hc, P.qumle_far_claim L Kd x hx Δ B hbud hκB hlog hrate⟩

end NlBetaFamily

end MLEJets.NlBeta
