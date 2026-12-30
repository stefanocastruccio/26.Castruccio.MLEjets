import MLEJets.NlBetaQuEnvR
import MLEJets.Bridge.P1CorVerifyDQumleEnv

/-!
# `prop:qumle` on the concrete Gaussian experiment with the envelope system of `r^≤` derived

Paper: `supp/part1.tex` l.656-680 (`prop:qumle`, proof, *(K) on `Uₙ`*), `supp/part2.tex` l.541-555
(`ass:nlbeta`).

* **`cor_verify_d_qumle_band`**: `cor_verify_d_qumle_decomp` with `QuRemEnv` derived (`quRemEnv_of_band`: the mixed
  envelope system of `r^≤ − c_K` on `𝒦`, `envSys_rTr`). The inputs for (ID1) are now:
  - `QuNearG`: the ω-gradient bound of the centred log ratio on `Θ_c` (from `ass:nlbeta`(i), Assumption F(iii) at
    every point, by symmetry of mixed derivatives — an input in this form);
  - `hhA`: `h_n⁻¹ ≤ Aₙ = K^{A₀}` (the band contains the Construction-3 scale);
  - `hBand`: for each Construction-3 scale `t`, eventually on `Uₙ`, the band bound
    `c_B((c_K² + δ_β²)K^d + Σ_bδ_b²b_{γ_b}(K)²) ≤ ∫_{ρ≤|ω|≤K}(r^≤)² + C_B` at `K = t/h_n` (`ass:nlbeta`(iv) at scale
    `K`, with `c_K = e^{δ_τ−2δ_βlog K} − 1` the centring at `K`) and the identification bound
    `c_U|u|² − C_U ≤ ∫_{ρ≤|ω|≤K}(r^≤)²` (`ass:nlbeta`(iv) combined with `Q^{(K)} ≍ |u|²`, the norming).
* `cor_verify_all_51i_band`: `cor_verify_all_51i_env` ∧ `cor_verify_d_qumle_band` ∧ `envSys_rTr` ∧
  `quRemEnv_of_band`.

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

/-- **`prop:qumle` on the concrete Gaussian experiment with the envelope system of `r^≤` derived** (see the module
docstring). -/
theorem cor_verify_d_qumle_band [MeasurableSpace (P2Vec r)]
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
    {CG : ℝ} {Lg : (Fin q → ℝ) → E → (E →L[ℝ] ℝ)} (hG : P.QuNearG Θc γ CG Lg)
    (hhA : ∀ᶠ n in atTop, (h n)⁻¹ ≤ (Kd n : ℝ) ^ A0P P.β0 d)
    {cB CB cU CU : ℝ} (hcB : 0 < cB) (hcU : 0 < cU)
    (hBand : ∀ t : ℝ, 0 < t → t ≤ 1 / 2 → ∀ᶠ n in atTop,
      ∀ u ∈ P.calU L (P.ΔP L Kd x hx) Θn (cutP C0 L) n,
        cB * ((P.cKT L (P.ΔP L Kd x hx) n u (t / h n) ^ 2 + P.dlt L (P.ΔP L Kd x hx) n u P.iβ ^ 2) *
            (t / h n) ^ d + ∑ b, P.BvT L (P.ΔP L Kd x hx) n u b ^ 2 * bSqP d (P.γT γ b) (t / h n)) ≤
          (∫ ω in (closedAnnulus (ρc n) (t / h n) : Set E), P.rTr L Kd x (P.ΔP L Kd x hx) n u
            (P.cpT L (P.ΔP L Kd x hx) n u ((Kd n : ℝ) ^ A0P P.β0 d)) ((Kd n : ℝ) ^ A0P P.β0 d) ω ^ 2) + CB ∧
        cU * ‖u‖ ^ 2 - CU ≤ ∫ ω in (closedAnnulus (ρc n) (t / h n) : Set E), P.rTr L Kd x (P.ΔP L Kd x hx) n u
            (P.cpT L (P.ΔP L Kd x hx) n u ((Kd n : ℝ) ^ A0P P.β0 d)) ((Kd n : ℝ) ^ A0P P.β0 d) ω ^ 2)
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
  have hCF := hN.CF_nonneg
  have hCG := hG.nonneg
  set Bm := (1 + CF) * RΘ + BH + 2 * (2 * C0 * (Real.log 2 + A0P P.β0 d * d * (1 + BL)))
  have hE := Real.exp_pos Bm
  refine P.cor_verify_d_qumle_decomp hd L Kd x hx Lω hCL hLd hLb γ hγ hsdiff hsenv hsgrad hβgrad hgr hbl hDb hxD
    hK₂ hK hfill hcs hsep hL hK1 hN hN2 hρ hΘn0 hmargin hC0 hHc hHcv hHi hH₁ hH₁c hH₁n Wh O hLK
    hii hDci h hh hh0 hfillc ρc hρT hρK
    (Ce₀ := 4 * (Real.exp Bm * (CF + 2)) + Real.exp Bm * (CG * 2 ^ ((d : ℝ) / 2 + 1) + 4))
    (Ae := 4 * (Real.exp Bm * (CF + 2)) + Real.exp Bm * (CG * 2 ^ ((d : ℝ) / 2 + 1) + 4))
    (C0e := (4 * (Real.exp Bm * (CF + 2)) + Real.exp Bm * (CG * 2 ^ ((d : ℝ) / 2 + 1) + 4)) /
      (Real.exp Bm * (CF + 1)))
    (Cse := (2 : ℝ) ^ ((d : ℝ) / 2 + 1)) (CB := CB) (CU := CU)
    (by positivity) (by positivity) (by positivity) hcB hcU (fun t ht0 ht2 => ?_) hsub hAf hκ hD hη₁ hS
  have hKt : Tendsto (fun n => t / h n) atTop atTop := by
    have := (tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨hh0, Eventually.of_forall hh⟩)).const_mul_atTop
      ht0
    refine this.congr fun n => ?_
    simp only [Function.comp, div_eq_mul_inv]
  filter_upwards [hBand t ht0 ht2, hhA, hKt.eventually_ge_atTop 1, hρT.eventually_ge_atTop 2] with n hn hA1 hK1' hρ2
    u hu
  have hu' : u ∈ P.calU L (P.ΔP L Kd x hx) Θc (cutP (2 * C0) L) n := by
    refine ⟨hmargin _ hu.1 (mem_ball_self hρ), hu.2.trans ?_⟩
    unfold cutP; gcongr; linarith
  have hKA : 3 / 2 * (t / h n) ≤ (Kd n : ℝ) ^ A0P P.β0 d := by
    have hhn := hh n
    have : 3 / 2 * (t / h n) ≤ (h n)⁻¹ := by
      rw [div_eq_mul_inv]
      have hi : 0 < (h n)⁻¹ := inv_pos.2 hhn
      have h3 : 3 / 2 * t ≤ 1 := by linarith
      have := mul_le_mul_of_nonneg_right h3 hi.le
      calc 3 / 2 * (t * (h n)⁻¹) = 3 / 2 * t * (h n)⁻¹ := by ring
        _ ≤ 1 * (h n)⁻¹ := this
        _ = _ := one_mul _
    linarith
  obtain ⟨hb1, hb2⟩ := hn u hu
  exact P.quRemEnv_of_band hd L Kd x (P.ΔP L Kd x hx) γ hγ hN hG (cutP (2 * C0) L) hu' (hbA n) hK1' hKA hρ2
    hb1 hb2

end NlBetaFamily

end MLEJets.NlBeta

namespace MLEJets.Bridge

/-- ** summary, with the envelope system of `r^≤` derived**. -/
theorem cor_verify_all_51i_band.{u, v, w, y, z} :
    (type_of% @cor_verify_all_51i_env.{u, v, w, y, z}) ∧
      (type_of% @MLEJets.NlBeta.NlBetaFamily.cor_verify_d_qumle_band) ∧
      (type_of% @MLEJets.NlBeta.NlBetaFamily.envSys_rTr) ∧
      (type_of% @MLEJets.NlBeta.NlBetaFamily.quRemEnv_of_band) :=
  ⟨@cor_verify_all_51i_env, @MLEJets.NlBeta.NlBetaFamily.cor_verify_d_qumle_band,
    @MLEJets.NlBeta.NlBetaFamily.envSys_rTr, @MLEJets.NlBeta.NlBetaFamily.quRemEnv_of_band⟩

end MLEJets.Bridge
