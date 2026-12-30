import MLEJets.NlBetaQuK
import MLEJets.Bridge.P1CorVerifyDQumlePaper

/-!
# `prop:qumle` at paper level with (K) reduced to (ID1) for the truncated symbol

Paper: `supp/part1.tex` l.656-680 (`prop:qumle`). `cor_verify_d_qumle_paper` took (K) (`HK`) as a named input for
the representation's divergence atoms. Here the atoms are the **Gaussian divergences** of the noiseless data
(`klG1`, `klG2`: `KL(N(0,Σₙ(u)) ‖ N(0,Σₙ(0)))` and the reverse) and (K) on `Uₙ` is derived (`nlbetaN_K`:
`prop:kl-ID`(a),(b) without noise, the spectrum (F1) on `𝒰ₙ ⊇ Uₙ`, `lem:kl-main`(a), the truncation tail by
`lem:tr-sigma`(b),(d)) from **(ID1) for the truncated symbol** `r^≤` (`= r` on `{|ω| ≤ Aₙ}`, `= c_p` beyond):
`tr(E(r^≤)²) ≥ c₁|u|² − C₁` on `Uₙ`, `|c_p| ≤ C_p`.

* **`nlbetaN_K_paper`**: (K) on `Uₙ` at paper level;
* **`cor_verify_d_qumle_paper_ID1`**: `prop:qumle`'s expansion with the named inputs (ID1) for `r^≤`, the far bound and
  `thm:lk-main`;
* `cor_verify_all_51i_ID1`: `cor_verify_all_51i_paper` ∧ `cor_verify_d_qumle_paper_ID1`.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBeta

open Filter Topology MeasureTheory Matrix Metric Set GaussianLean GaussianLean.Skeleton MLEJets.Bridge
open GaussianLean.Skeleton.LK GaussianLean.R1 GaussianLean.L2Compression GaussianLean.L2CosSin
open scoped ENNReal

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

namespace NlBetaFamily

variable {q r : ℕ} (P : NlBetaFamily q r d)

/-- `KL(N(0,Σₙ(u,η₀)) ‖ N(0,Σₙ(0,η₀)))` for the noiseless data with the norming `Δ = diag(Iₙ)^{-1/2}`. -/
def klG1 (L : ℕ → ℝ) (Kd : ℕ → ℕ) (x : ∀ n, Fin (Kd n) → E) (hx : ∀ n, Function.Injective (x n)) (n : ℕ)
    (u : Fin q → ℝ) : ℝ :=
  (InformationTheory.klDiv
    (ProbabilityTheory.multivariateGaussian 0 ((P.p1CovC L Kd x (P.ΔP L Kd x hx)).Sig n u P.η0))
    (ProbabilityTheory.multivariateGaussian 0 ((P.p1CovC L Kd x (P.ΔP L Kd x hx)).Sig n 0 P.η0))).toReal

/-- `KL(N(0,Σₙ(0,η₀)) ‖ N(0,Σₙ(u,η₀)))`. -/
def klG2 (L : ℕ → ℝ) (Kd : ℕ → ℕ) (x : ∀ n, Fin (Kd n) → E) (hx : ∀ n, Function.Injective (x n)) (n : ℕ)
    (u : Fin q → ℝ) : ℝ :=
  (InformationTheory.klDiv
    (ProbabilityTheory.multivariateGaussian 0 ((P.p1CovC L Kd x (P.ΔP L Kd x hx)).Sig n 0 P.η0))
    (ProbabilityTheory.multivariateGaussian 0 ((P.p1CovC L Kd x (P.ΔP L Kd x hx)).Sig n u P.η0))).toReal

/-- **(ID1) for the truncated symbol** on `Uₙ` (the named input of (K)): `tr(E(r^≤)²) ≥ c₁|u|² − C₁`,
`r^≤ = r` on `{|ω| ≤ Aₙ}`, `= c_p(u)` beyond, `|c_p| ≤ C_p`. -/
def ID1Trunc (L : ℕ → ℝ) (Kd : ℕ → ℕ) (x : ∀ n, Fin (Kd n) → E) (Δ : ℕ → Fin q → ℝ)
    (Wh : (P.p1CovC L Kd x Δ).Whitening) (Atr : ℕ → ℝ) (U : ℕ → Set (Fin q → ℝ)) : Prop :=
  ∃ c₁ C₁ Cp : ℝ, 0 < c₁ ∧ ∀ᶠ n in atTop, ∀ u ∈ U n, ∃ cp : ℝ, |cp| ≤ Cp ∧
    c₁ * ‖u‖ ^ 2 - C₁ ≤
      (l2Mat (csMeas volume) (csBasis (P.p1CovC L Kd x Δ).f0 ((P.p1CovC L Kd x Δ).x n) (Wh.W n)⁻¹)
        (fun p => P.rTr L Kd x Δ n u cp (Atr n) p.1) *
      l2Mat (csMeas volume) (csBasis (P.p1CovC L Kd x Δ).f0 ((P.p1CovC L Kd x Δ).x n) (Wh.W n)⁻¹)
        (fun p => P.rTr L Kd x Δ n u cp (Atr n) p.1)).trace

/-- **`prop:qumle` at paper level, maximum-likelihood clause, with (K) derived**: as `cor_verify_d_qumle_paper`, with
the representation's divergence atoms the Gaussian divergences of the data (`klG1`, `klG2`) and (K) on `Uₙ` derived
from **(ID1) for the truncated symbol** (`ID1Trunc`, band `Aₙ = K^{A₀}`). Named inputs: (ID1) for `r^≤`, the far
bound, `thm:lk-main` (`LikThm`), the Markov bound at `(0,η₁)`. -/
theorem cor_verify_d_qumle_paper_ID1 [MeasurableSpace (P2Vec r)] {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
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
    (Wh : (P.p1CovC L Kd x (P.ΔP L Kd x hx)).Whitening) (X : Exper Ω q (P2Vec r)) (hX0 : X.η₀ = P.η0) (O : Opq Ω q (P2Vec r))
    (hΓ : ∀ n, X.Γ n X.η₀ = diagonal (P.ΔP L Kd x hx n) * P.Iβ L Kd x hx n * diagonal (P.ΔP L Kd x hx n))
    (hLK : LikThm X (P.repQ L Kd x (P.ΔP L Kd x hx) Wh D2ℓ (fun j => wP (γ j)) (cutP (2 * C0) L) RΘ CF BH Θc H
      (P.klG1 L Kd x hx) (P.klG2 L Kd x hx)) O)
    (hID1 : P.ID1Trunc L Kd x (P.ΔP L Kd x hx) Wh (fun n => (Kd n : ℝ) ^ A0P P.β0 d)
      (P.calU L (P.ΔP L Kd x hx) Θn (cutP C0 L)))
    {U : ℕ → Set (Fin q → ℝ)} (hsub : ∀ n, P.calU L (P.ΔP L Kd x hx) Θn (cutP C0 L) n ⊆ U n)
    (hfar : ∀ M : ℝ, Tendsto (fun n => Pb X X.η₀ n
      {ω | ∃ u ∈ U n \ P.calU L (P.ΔP L Kd x hx) Θn (cutP C0 L) n, ∃ η ∈ H₁, -M ≤ X.L n u η ω}) atTop (𝓝 0))
    {η₁ : P2Vec r} (hη₁ : η₁ ∈ H₁)
    (hMarkov : ∀ n (M : ℝ), Pb X η₁ n {ω | X.L n 0 η₁ ω < -M} ≤ ENNReal.ofReal (Real.exp (-M)))
    {S : ∀ n, Ω n → (Fin q → ℝ) × P2Vec r} (hS : MaxSel X.L (Pb X X.η₀) U H₁ S) :
    ConvP (Pb X X.η₀) (fun n ω => ‖(S n ω).1 - (X.Γ n X.η₀)⁻¹ *ᵥ X.Z n X.η₀ ω‖) := by
  have hd0 : 0 < d := hd
  obtain ⟨hP, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := P.nlbetaN_near_paper hd L Kd x hx Lω hCL hLd hLb γ hγ
    hsdiff hsenv hsgrad hβgrad hgr hbl hDb hxD hK₂ hK hfill hcs hsep hL hK1 hN hN2 hρ hΘn0 hmargin hC0 hHc hHcv
    hHi hH₁ hH₁c hH₁n Wh (P.klG1 L Kd x hx) (P.klG2 L Kd x hx)
  obtain ⟨-, hΔ0, -, -, hβA⟩ := P.nlbetaN_norming hd L Kd x hx Lω hCL hLd hLb γ hγ hsdiff hsenv hsgrad
    hβgrad hgr hbl hDb hxD hK₂ hK hfill hcs hsep hL
  have hΔnn : ∀ n a, 0 ≤ P.ΔP L Kd x hx n a := fun n a => by simp only [ΔP]; positivity
  obtain ⟨hb0, hbn, hbb, hs, hA, hbA, hrate, hΔβ, hβL, hbΔ⟩ :=
    P.rates_paper hd0 L Kd hK hK1 hL (fun n => P.ΔP L Kd x hx n P.iβ) (fun n => hΔnn n P.iβ) hβA hC0
  have hUsub : ∀ᶠ n in atTop, P.calU L (P.ΔP L Kd x hx) Θn (cutP C0 L) n ⊆
      P.calU L (P.ΔP L Kd x hx) Θc (cutP (2 * C0) L) n := Eventually.of_forall fun n u hu => by
    refine ⟨hmargin _ hu.1 (mem_ball_self hρ), hu.2.trans ?_⟩
    unfold cutP; gcongr; linarith
  obtain ⟨c', C', hc', hKL⟩ := P.nlbetaN_K hd0 L Kd x (P.ΔP L Kd x hx) hN hcs hx hK1 hsep (cutP (2 * C0) L)
    (pbar := 4 * (2 * bbarP P.β0 d + bbarP P.β0 d)) hbb.le (by linarith) hs hbn _
    (hA.eventually_ge_atTop 1) hrate Wh _ _ _ _ _ h1 hUsub hID1
  exact P.cor_verify_d_qumle_paper hd L Kd x hx Lω hCL hLd hLb γ hγ hsdiff hsenv hsgrad hβgrad hgr hbl hDb hxD
    hK₂ hK hfill hcs hsep hL hK1 hN hN2 hρ hΘn0 hmargin hC0 hHc hHcv hHi hH₁ hH₁c hH₁n Wh _ _ X hX0 O hΓ hLK
    ⟨c', C', hc', hKL⟩ hsub hfar hη₁ hMarkov hS

end NlBetaFamily

end MLEJets.NlBeta

namespace MLEJets.Bridge

/-- **`cor:verify`, all parts, with `prop:qumle` at paper level and (K) reduced to (ID1)**:
`cor_verify_all_51i_paper` ∧ `cor_verify_d_qumle_paper_ID1`. -/
theorem cor_verify_all_51i_ID1.{u, v, w, y, z} :
    (type_of% @cor_verify_all_51i_paper.{u, v, w, y, z}) ∧
      (type_of% @MLEJets.NlBeta.NlBetaFamily.cor_verify_d_qumle_paper_ID1) :=
  ⟨@cor_verify_all_51i_paper, @MLEJets.NlBeta.NlBetaFamily.cor_verify_d_qumle_paper_ID1⟩

end MLEJets.Bridge
