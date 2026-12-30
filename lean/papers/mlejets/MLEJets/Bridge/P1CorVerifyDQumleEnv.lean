import MLEJets.NlBetaQuID1
import MLEJets.NlBetaQuDecomp
import MLEJets.Bridge.P1CorVerifyDQumleConcrete
import MLEJets.Bridge.P1CorVerifyAll51i

/-!
# `prop:qumle` on the concrete Gaussian experiment with (ID1) for `r^≤` derived from symbol-level envelope data

Paper: `supp/part1.tex` l.656-680 (`prop:qumle`, proof, *(K) on `Uₙ`*: "The non-constant part `g_p^≤` of `r^≤` has an
envelope system on `𝒦` (power systems […] plus a logarithmic one with `B = C|β − β₀|`) […] The verification of (ID1)
in the proof of `prop:quident` applies to `r^≤`, with `ass:nlbeta`(iv) at the scale `K`").

* **`id1Trunc_of_quSymEnv`**: `ID1Trunc` (the trace bound `tr(E(r^≤)²) ≥ c₁|u|² − C₁` on `Uₙ`) for any norming `Δ`,
  whitening, band `Aₙ` and sets `Uₙ`, from the symbol-level data `QuSymEnv` of `r^≤` at the Construction-3 scales
  `K = t/h_n` (`id1_of_quSymEnv`: Construction 3, `lem:tv-sum`(d), the bookkeeping, band and identification bounds).
* **`cor_verify_d_qumle_env`**: `cor_verify_d_qumle_concrete` with the named input `ID1Trunc` replaced by this data
  (the Fourier-analytic part of (ID1) is proved; what remains are the properties of the symbol `r^≤` itself: its
  envelope system on `𝒦`, the mixed Rayleigh decomposition, and `ass:nlbeta`(iv) at scale `K`).
* **`cor_verify_d_qumle_decomp`**: the same with the mixed decomposition of `r^≤` proved (`decomp_rTr`,
  `quSymEnv_rTr`); the named input is `QuRemEnv` (envelope system of `r^≤ − c` on `𝒦` dominating the decomposition
  weights, band bound `ass:nlbeta`(iv) at scale `K`, identification bound `c_U|u|² − C_U ≤ ∫(r^≤)²`).
* `cor_verify_all_51i_env`: `cor_verify_all_51i_final` ∧ `cor_verify_d_qumle_env` ∧ `id1_of_quSymEnv` ∧
  `cor_verify_d_qumle_decomp` ∧ `decomp_rTr`.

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

/-- **(ID1) for the truncated symbol from symbol-level data**: `ID1Trunc` for any norming, whitening, band and
sets `Uₙ`, if eventually (for each Construction-3 scale `t`) every `u ∈ Uₙ` has a constant `c_p`, `|c_p| ≤ C_p`, with
`QuSymEnv` for `r^≤` at `K = t/h_n` and identification bound `c_U|u|² − C_U`. -/
theorem id1Trunc_of_quSymEnv (hd : 1 ≤ d) (L : ℕ → ℝ) (Kd : ℕ → ℕ) (x : ∀ n, Fin (Kd n) → E)
    (hx : ∀ n, Function.Injective (x n)) (Δ : ℕ → Fin q → ℝ) (Wh : (P.p1CovC L Kd x Δ).Whitening)
    (Atr : ℕ → ℝ) (U : ℕ → Set (Fin q → ℝ))
    (hii : SlowVar P.f0) {Dc : Set E} (hDci : (interior Dc).Nonempty) (h : ℕ → ℝ) (hh : ∀ n, 0 < h n)
    (hh0 : Tendsto h atTop (𝓝 0)) (hfillc : ∀ᶠ n in atTop, ∀ y ∈ Dc, ∃ i, dist (x n i) y ≤ h n)
    (ρc : ℕ → ℝ) (hρT : Tendsto ρc atTop atTop) (hρK : ∀ c : ℝ, 0 < c → ∀ᶠ n in atTop, ρc n ≤ c / h n)
    {p : ℕ} (γe : Fin p → ℝ) (hγe : ∀ b, 0 ≤ γe b ∧ 2 * γe b ≤ d)
    {Ce₀ Ae C0e Cse cB CB cU CU Cp : ℝ} (hCe₀ : 0 ≤ Ce₀) (hAe : 0 ≤ Ae) (hC0e : 0 < C0e) (hcB : 0 < cB)
    (hcU : 0 < cU)
    (hEnv : ∀ t : ℝ, 0 < t → t ≤ 1 / 2 → ∀ᶠ n in atTop, ∀ u ∈ U n, ∃ cp : ℝ, |cp| ≤ Cp ∧
        QuSymEnv P.f0 γe Ce₀ Ae C0e Cse cB CB (ρc n) (t / h n) (P.rTr L Kd x Δ n u cp (Atr n))
          (cU * ‖u‖ ^ 2 - CU)) :
    P.ID1Trunc L Kd x Δ Wh Atr U := by
  obtain ⟨c₁, C₁, hc₁, H⟩ := id1_of_quSymEnv (P.p1CovC L Kd x Δ) hd P.c0_pos P.C0_pos P.dim_lt P.lo P.hi
    P.f0_even P.integrable_logW_f0 hii hx hDci h hh hh0 hfillc ρc hρT hρK γe hγe hCe₀ hAe hC0e hcB U
    (fun u : Fin q → ℝ => ‖u‖) (fun n u cp => P.rTr L Kd x Δ n u cp (Atr n))
    (fun t ht0 ht2 => ⟨cU, CU, hcU, hEnv t ht0 ht2⟩)
  exact ⟨c₁, C₁, Cp, hc₁, H.mono fun n hn u hu => hn Wh u hu⟩

/-- **`prop:qumle` on the concrete Gaussian experiment, with (ID1) for `r^≤` derived from symbol-level data**:
`cor_verify_d_qumle_concrete` with `ID1Trunc` replaced by `QuSymEnv` for `r^≤` (band `Aₙ = K^{A₀}`) on `Uₙ`. -/
theorem cor_verify_d_qumle_env [MeasurableSpace (P2Vec r)]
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
    (hii : SlowVar P.f0) {Dc : Set E} (hDci : (interior Dc).Nonempty) (h : ℕ → ℝ) (hh : ∀ n, 0 < h n)
    (hh0 : Tendsto h atTop (𝓝 0)) (hfillc : ∀ᶠ n in atTop, ∀ y ∈ Dc, ∃ i, dist (x n i) y ≤ h n)
    (ρc : ℕ → ℝ) (hρT : Tendsto ρc atTop atTop) (hρK : ∀ c : ℝ, 0 < c → ∀ᶠ n in atTop, ρc n ≤ c / h n)
    {p : ℕ} (γe : Fin p → ℝ) (hγe : ∀ b, 0 ≤ γe b ∧ 2 * γe b ≤ d)
    {Ce₀ Ae C0e Cse cB CB cU CU Cp : ℝ} (hCe₀ : 0 ≤ Ce₀) (hAe : 0 ≤ Ae) (hC0e : 0 < C0e) (hcB : 0 < cB)
    (hcU : 0 < cU)
    (hEnv : ∀ t : ℝ, 0 < t → t ≤ 1 / 2 → ∀ᶠ n in atTop,
      ∀ u ∈ P.calU L (P.ΔP L Kd x hx) Θn (cutP C0 L) n, ∃ cp : ℝ, |cp| ≤ Cp ∧
        QuSymEnv P.f0 γe Ce₀ Ae C0e Cse cB CB (ρc n) (t / h n)
          (P.rTr L Kd x (P.ΔP L Kd x hx) n u cp ((Kd n : ℝ) ^ A0P P.β0 d)) (cU * ‖u‖ ^ 2 - CU))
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
  exact P.cor_verify_d_qumle_concrete hd L Kd x hx Lω hCL hLd hLb γ hγ hsdiff hsenv hsgrad hβgrad hgr hbl hDb hxD
    hK₂ hK hfill hcs hsep hL hK1 hN hN2 hρ hΘn0 hmargin hC0 hHc hHcv hHi hH₁ hH₁c hH₁n Wh O hLK
    (P.id1Trunc_of_quSymEnv hd L Kd x hx _ Wh _ _ hii hDci h hh hh0 hfillc ρc hρT hρK γe hγe hCe₀ hAe hC0e hcB
      hcU hEnv) hsub hAf hκ hD hη₁ hS

/-- **`prop:qumle` on the concrete Gaussian experiment, with the mixed decomposition of `r^≤` proved**:
`cor_verify_d_qumle_env` with `QuSymEnv` replaced by the remaining data `QuRemEnv` (envelope system on `𝒦`, band and
identification bounds); `c_p = cpT`, `B_m = (1+C_F)R + B_H + 2B_b`, `B_b = 2C₀(log 2 + A₀d(1+B_L))`. -/
theorem cor_verify_d_qumle_decomp [MeasurableSpace (P2Vec r)]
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
    (hii : SlowVar P.f0) {Dc : Set E} (hDci : (interior Dc).Nonempty) (h : ℕ → ℝ) (hh : ∀ n, 0 < h n)
    (hh0 : Tendsto h atTop (𝓝 0)) (hfillc : ∀ᶠ n in atTop, ∀ y ∈ Dc, ∃ i, dist (x n i) y ≤ h n)
    (ρc : ℕ → ℝ) (hρT : Tendsto ρc atTop atTop) (hρK : ∀ c : ℝ, 0 < c → ∀ᶠ n in atTop, ρc n ≤ c / h n)
    {Ce₀ Ae C0e Cse cB CB cU CU : ℝ} (hCe₀ : 0 ≤ Ce₀) (hAe : 0 ≤ Ae) (hC0e : 0 < C0e) (hcB : 0 < cB)
    (hcU : 0 < cU)
    (hRem : ∀ t : ℝ, 0 < t → t ≤ 1 / 2 → ∀ᶠ n in atTop,
      ∀ u ∈ P.calU L (P.ΔP L Kd x hx) Θn (cutP C0 L) n,
        P.QuRemEnv L Kd x (P.ΔP L Kd x hx) n u ((Kd n : ℝ) ^ A0P P.β0 d) γ CF
          ((1 + CF) * RΘ + BH + 2 * (2 * C0 * (Real.log 2 + A0P P.β0 d * d * (1 + BL))))
          Ce₀ Ae C0e Cse cB CB (ρc n) (t / h n) (cU * ‖u‖ ^ 2 - CU))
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
  have hd0 : 0 < d := hd
  obtain ⟨-, hΔ0, -, -, hβA⟩ := P.nlbetaN_norming hd L Kd x hx Lω hCL hLd hLb γ hγ hsdiff hsenv hsgrad
    hβgrad hgr hbl hDb hxD hK₂ hK hfill hcs hsep hL
  have hΔnn : ∀ n a, 0 ≤ P.ΔP L Kd x hx n a := fun n a => by simp only [ΔP]; positivity
  obtain ⟨-, -, -, -, -, hbA, -⟩ :=
    P.rates_paper hd0 L Kd hK hK1 hL (fun n => P.ΔP L Kd x hx n P.iβ) (fun n => hΔnn n P.iβ) hβA hC0
  refine P.cor_verify_d_qumle_env hd L Kd x hx Lω hCL hLd hLb γ hγ hsdiff hsenv hsgrad hβgrad hgr hbl hDb hxD
    hK₂ hK hfill hcs hsep hL hK1 hN hN2 hρ hΘn0 hmargin hC0 hHc hHcv hHi hH₁ hH₁c hH₁n Wh O hLK
    hii hDci h hh hh0 hfillc ρc hρT hρK (P.γT γ) (P.γT_bounds γ hγ) hCe₀ hAe hC0e hcB hcU
    (Cse := Cse) (CB := CB) (CU := CU) (Cp := Real.exp ((1 + CF) * RΘ + BH + 2 * (2 * C0 * (Real.log 2 + A0P P.β0 d * d * (1 + BL)))) + 1)
    (fun t ht0 ht2 => (hRem t ht0 ht2).mono fun n hn u hu => ?_) hsub hAf hκ hD hη₁ hS
  have hu' : u ∈ P.calU L (P.ΔP L Kd x hx) Θc (cutP (2 * C0) L) n := by
    refine ⟨hmargin _ hu.1 (mem_ball_self hρ), hu.2.trans ?_⟩
    unfold cutP; gcongr; linarith
  have hA0 : (0 : ℝ) ≤ (Kd n : ℝ) ^ A0P P.β0 d := by positivity
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hcp⟩ := P.decomp_rTr L Kd x (P.ΔP L Kd x hx) γ hN (cutP (2 * C0) L) hu'
    hA0 (hbA n)
  exact ⟨_, hcp, P.quSymEnv_rTr L Kd x (P.ΔP L Kd x hx) γ hN (cutP (2 * C0) L) hu' hA0 (hbA n) (hn u hu)⟩

end NlBetaFamily

end MLEJets.NlBeta

namespace MLEJets.Bridge

/-- ** summary, with (ID1) for `r^≤` reduced to symbol-level data**. -/
theorem cor_verify_all_51i_env.{u, v, w, y, z} :
    (type_of% @cor_verify_all_51i_final.{u, v, w, y, z}) ∧
      (type_of% @MLEJets.NlBeta.NlBetaFamily.cor_verify_d_qumle_env) ∧
      (type_of% @MLEJets.NlBeta.id1_of_quSymEnv) ∧
      (type_of% @MLEJets.NlBeta.NlBetaFamily.cor_verify_d_qumle_decomp) ∧
      (type_of% @MLEJets.NlBeta.NlBetaFamily.decomp_rTr) :=
  ⟨@cor_verify_all_51i_final, @MLEJets.NlBeta.NlBetaFamily.cor_verify_d_qumle_env,
    @MLEJets.NlBeta.id1_of_quSymEnv, @MLEJets.NlBeta.NlBetaFamily.cor_verify_d_qumle_decomp,
    @MLEJets.NlBeta.NlBetaFamily.decomp_rTr⟩

end MLEJets.Bridge
