import MLEJets.Bridge.P1CorVerifyDQumleK
import MLEJets.Bridge.FarU

/-!
# `prop:qumle` on the concrete Gaussian experiment of the noiseless data

Paper: `supp/part1.tex` l.656-680 (`prop:qumle`). `cor_verify_d_qumle_paper_ID1` is stated for an abstract
experiment `X` with the links `X.η₀ = η₀`, `Γₙ = ΔₙIₙΔₙ` and the Markov bound at `(0,η₁)` as inputs, and the far
region as a probability statement. Here `X` is **the Gaussian experiment of the noiseless data** in centred
coordinates with `Δ = diag(Iₙ)^{-1/2}` (`(p1CovC …).toCovData … DrC`, `CovData.toExper`), so:

* `DrC_zero_scale`, `Sig_zero_indep`, **`info_scale`**: the Fisher information in the normed coordinates is
  `ΔₙIₙΔₙ` (`Iₙ = Iβ`, the information in centred coordinates with `Δ = 1`);
* the links `X.η₀ = η₀`, `Γₙ = ΔₙIₙΔₙ` and the Markov bound (`pb_logLik_lt_le`) are proved;
* the far region is taken in the form (U2) of `thm:far-U` (`farDensProb`, the density form of the conclusion of
  `cor:far`, `hfar_of_farDensProb`);
* **`cor_verify_d_qumle_concrete`**: every maximiser of the likelihood over `Uₙ × H₁` satisfies
  `Δₙ⁻¹(ϑ̂ − ϑ₀) = Γₙ⁻¹Zₙ + o_P(1)`, with the named inputs **(ID1) for the truncated symbol**, **(U2)** on the far set,
  and `thm:lk-main` (`LikThm`).

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBeta

open Filter Topology MeasureTheory Matrix Metric Set GaussianLean GaussianLean.Skeleton MLEJets.Bridge
open GaussianLean.Skeleton.LK GaussianLean.R1
open scoped ENNReal

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

namespace NlBetaFamily

variable {q r : ℕ} (P : NlBetaFamily q r d)

lemma tr_smul4 {k : ℕ} (S A B : Matrix (Fin k) (Fin k) ℝ) (a b : ℝ) :
    (S * (a • A) * S * (b • B)).trace / 2 = a * ((S * A * S * B).trace / 2) * b := by
  have e : S * (a • A) * S * (b • B) = (a * b) • (S * A * S * B) := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, mul_comm a b]
  rw [e, trace_smul, smul_eq_mul]
  ring

/-- `∂_{u_a}r` at `u = 0` scales with the norming: `DrC_Δ(eₐ) = Δₐ·DrC_1(eₐ)`. -/
lemma DrC_zero_scale (L : ℕ → ℝ) (Δ : ℕ → Fin q → ℝ) (n : ℕ) (η : P2Vec r) (ω : E) (a : Fin q) :
    P.DrC L Δ n 0 η ω (Pi.single a 1) = Δ n a * P.DrC L (fun _ _ => 1) n 0 η ω (Pi.single a 1) := by
  rw [P.DrC_single_eta, P.DrC_single_eta]
  simp only [cptN_zero]
  ring

/-- `Σₙ(0,η)` does not depend on the norming. -/
lemma Sig_zero_indep (L : ℕ → ℝ) (Kd : ℕ → ℕ) (x : ∀ n, Fin (Kd n) → E) (Δ Δ' : ℕ → Fin q → ℝ) (n : ℕ)
    (η : P2Vec r) : (P.p1CovC L Kd x Δ).Sig n 0 η = (P.p1CovC L Kd x Δ').Sig n 0 η := by
  simp only [P1CovData.Sig, p1CovC, cptN_zero]

/-- **The Fisher information in the normed coordinates** is `ΔₙIₙΔₙ`. -/
theorem info_scale (L : ℕ → ℝ) (Kd : ℕ → ℕ) (x : ∀ n, Fin (Kd n) → E) (hx : ∀ n, Function.Injective (x n))
    (Δ : ℕ → Fin q → ℝ) (n : ℕ) :
    ((P.p1CovC L Kd x Δ).toCovData hx (P.p1CovC_pos L Kd x Δ) (P.DrC L Δ)).info n P.η0 =
      diagonal (Δ n) * P.Iβ L Kd x hx n * diagonal (Δ n) := by
  have hS : ∀ a, (P.p1CovC L Kd x Δ).dSigE (P.DrC L Δ) n P.η0 a =
      Δ n a • (P.p1CovC L Kd x (fun _ _ => 1)).dSigE (P.DrC L (fun _ _ => 1)) n P.η0 a := fun a => by
    simp only [P1CovData.dSigE]
    rw [← specCov_const_mul]
    congr 1
    funext ω
    rw [P.DrC_zero_scale]
    simp only [p1CovC_f0]
    ring
  ext a b
  simp only [diagonal_mul, mul_diagonal, Iβ, CovData.info, of_apply, P1CovData.toCovData]
  rw [hS a, hS b, P.Sig_zero_indep L Kd x Δ (fun _ _ => 1) n P.η0]
  exact tr_smul4 _ _ _ _ _

/-- **`prop:qumle` on the concrete Gaussian experiment** (centred coordinates, `Δ = diag(Iₙ)^{-1/2}`): under the
hypotheses of `nlbetaN_near_paper`, every maximiser of the likelihood of the noiseless data over `Uₙ × H₁`
(`Uₙ ⊇ 𝒰(Θ_n, C₀/Lₙ)`) satisfies `Δₙ⁻¹(ϑ̂ − ϑ₀) = Γₙ⁻¹Zₙ + o_P(1)`. Named inputs: **(ID1) for the truncated symbol**
on `𝒰(Θ_n, C₀/Lₙ)` (`ID1Trunc`, band `Aₙ = K^{A₀}`), **(U2)** of `thm:far-U` on a far set `Aₙ ⊇ (Uₙ \ 𝒰(Θ_n,
C₀/Lₙ)) × H₁` (`farDensProb` at `κₙ/2`, `κₙ → ∞`: the conclusion of `cor:far`), and `thm:lk-main` (`LikThm`). -/
theorem cor_verify_d_qumle_concrete [MeasurableSpace (P2Vec r)]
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
    (hID1 : P.ID1Trunc L Kd x (P.ΔP L Kd x hx) Wh (fun n => (Kd n : ℝ) ^ A0P P.β0 d)
      (P.calU L (P.ΔP L Kd x hx) Θn (cutP C0 L)))
    {U : ℕ → Set (Fin q → ℝ)} (hsub : ∀ n, P.calU L (P.ΔP L Kd x hx) Θn (cutP C0 L) n ⊆ U n)
    {Af : ℕ → Set ((Fin q → ℝ) × P2Vec r)}
    (hAf : ∀ n, (U n \ P.calU L (P.ΔP L Kd x hx) Θn (cutP C0 L) n) ×ˢ H₁ ⊆ Af n) {κ : ℕ → ℝ}
    (hκ : Tendsto κ atTop atTop)
    (hD : Tendsto (fun n => farDensProb ((P.p1CovC L Kd x (P.ΔP L Kd x hx)).toCovData hx (P.p1CovC_pos L Kd x (P.ΔP L Kd x hx))
      (P.DrC L (P.ΔP L Kd x hx))) n (Af n) (κ n / 2)) atTop (𝓝 0))
    {η₁ : P2Vec r} (hη₁ : η₁ ∈ H₁)
    {S : ∀ n, EuclideanSpace ℝ (Fin (Kd n)) → (Fin q → ℝ) × P2Vec r}
    (hS : MaxSel ((P.p1CovC L Kd x (P.ΔP L Kd x hx)).toCovData hx (P.p1CovC_pos L Kd x (P.ΔP L Kd x hx))
      (P.DrC L (P.ΔP L Kd x hx))).toExper.L
      (Pb ((P.p1CovC L Kd x (P.ΔP L Kd x hx)).toCovData hx (P.p1CovC_pos L Kd x (P.ΔP L Kd x hx))
      (P.DrC L (P.ΔP L Kd x hx))).toExper
        ((P.p1CovC L Kd x (P.ΔP L Kd x hx)).toCovData hx (P.p1CovC_pos L Kd x (P.ΔP L Kd x hx))
      (P.DrC L (P.ΔP L Kd x hx))).toExper.η₀) U H₁ S) :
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
  have hX := (((P.p1CovC L Kd x (P.ΔP L Kd x hx)).toCovData hx (P.p1CovC_pos L Kd x (P.ΔP L Kd x hx))
      (P.DrC L (P.ΔP L Kd x hx)))).isCovExper_toExper
  exact P.cor_verify_d_qumle_paper_ID1 hd L Kd x hx Lω hCL hLd hLb γ hγ hsdiff hsenv hsgrad hβgrad hgr hbl hDb hxD
    hK₂ hK hfill hcs hsep hL hK1 hN hN2 hρ hΘn0 hmargin hC0 hHc hHcv hHi hH₁ hH₁c hH₁n Wh _ rfl O (fun n => P.info_scale L Kd x hx (P.ΔP L Kd x hx) n) hLK hID1 hsub
    (hfar_of_farDensProb hX hAf hκ hD) hη₁ (pb_logLik_lt_le hX η₁) hS

end NlBetaFamily

end MLEJets.NlBeta

namespace MLEJets.Bridge

/-- **`cor:verify`, all parts, with `prop:qumle` on the concrete Gaussian experiment**: `cor_verify_all_51i_ID1` ∧
`cor_verify_d_qumle_concrete` (named inputs: (ID1) for the truncated symbol, (U2), `thm:lk-main`). -/
theorem cor_verify_all_51i_concrete.{u, v, w, y, z} :
    (type_of% @cor_verify_all_51i_ID1.{u, v, w, y, z}) ∧
      (type_of% @MLEJets.NlBeta.NlBetaFamily.cor_verify_d_qumle_concrete) :=
  ⟨@cor_verify_all_51i_ID1, @MLEJets.NlBeta.NlBetaFamily.cor_verify_d_qumle_concrete⟩

end MLEJets.Bridge
