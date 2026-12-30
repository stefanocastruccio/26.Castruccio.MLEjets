import MLEJets.NlBetaQuQlow
import MLEJets.Bridge.P1CorVerifyDQumleBand

/-!
# `prop:qumle` on the concrete Gaussian experiment: (ID1) for `r^≤` from the band bound

Paper: `supp/part1.tex` l.656-680 (`prop:qumle`, proof, *(K) on `Uₙ`*), `supp/part2.tex` l.541-555
(`ass:nlbeta`(iv)), proof of `prop:quident` (`Q^{(K)} ≥ c|u|²` in the norming).

* `id1Trunc_of_quSymEnv'`: `ID1Trunc` from `QuSymEnv` with identification constants depending on the
  Construction-3 scale `t`.
* **`cor_verify_d_qumle_qlow`**: `cor_verify_d_qumle_band` without the identification bound: it is derived from the
  band bound and `Q_lower` (`Q_K(u) ≥ c(t)|u|²` on `𝒰ₙ`), with the norming weights
  `K^dΔ_τ² ≥ c`, `K^dΔ_β² ≥ c`, `Δ_b²b_{γ_b}(K)² ≥ c` at `K = t/h_n` from `info_diag_le_menv` (`I_aa ≤ C∫m_a²`),
  `menvβ_tau`, `menvβ_beta_le`, `menvβ_pow_le`, `bSqP_tendsto_atTop`, and `|Lₙ − log K| ≤ M̄`. The design scale is
  quasi-uniform: `h_nK_n^{1/d} ∈ [c_h, C_h]` (`hhK`).
  `h_n⁻¹ ≤ Aₙ` (the band contains the Construction-3 scale) follows from `hhK` and `A₀ > 1/d`.
  The remaining inputs for (ID1): `QuNearG` (ω-gradient of the centred log ratio) and the band bound `hBand`
  (`ass:nlbeta`(iv) at scale `K = t/h_n`, on the annulus `ρ ≤ |ω| ≤ K`, centred at `K`).
* `cor_verify_all_51i_qlow`: `cor_verify_all_51i_band` ∧ `cor_verify_d_qumle_qlow` ∧ `Q_lower`.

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

/-- `ID1Trunc` from `QuSymEnv` with identification constants depending on the Construction-3 scale. -/
theorem id1Trunc_of_quSymEnv' (hd : 1 ≤ d) (L : ℕ → ℝ) (Kd : ℕ → ℕ) (x : ∀ n, Fin (Kd n) → E)
    (hx : ∀ n, Function.Injective (x n)) (Δ : ℕ → Fin q → ℝ) (Wh : (P.p1CovC L Kd x Δ).Whitening)
    (Atr : ℕ → ℝ) (U : ℕ → Set (Fin q → ℝ))
    (hii : SlowVar P.f0) {Dc : Set E} (hDci : (interior Dc).Nonempty) (h : ℕ → ℝ) (hh : ∀ n, 0 < h n)
    (hh0 : Tendsto h atTop (𝓝 0)) (hfillc : ∀ᶠ n in atTop, ∀ y ∈ Dc, ∃ i, dist (x n i) y ≤ h n)
    (ρc : ℕ → ℝ) (hρT : Tendsto ρc atTop atTop) (hρK : ∀ c : ℝ, 0 < c → ∀ᶠ n in atTop, ρc n ≤ c / h n)
    {p : ℕ} (γe : Fin p → ℝ) (hγe : ∀ b, 0 ≤ γe b ∧ 2 * γe b ≤ d)
    {Ce₀ Ae C0e Cse cB CB Cp : ℝ} (hCe₀ : 0 ≤ Ce₀) (hAe : 0 ≤ Ae) (hC0e : 0 < C0e) (hcB : 0 < cB)
    (hEnv : ∀ t : ℝ, 0 < t → t ≤ 1 / 2 → ∃ cU CU : ℝ, 0 < cU ∧ ∀ᶠ n in atTop, ∀ u ∈ U n, ∃ cp : ℝ,
      |cp| ≤ Cp ∧ QuSymEnv P.f0 γe Ce₀ Ae C0e Cse cB CB (ρc n) (t / h n) (P.rTr L Kd x Δ n u cp (Atr n))
          (cU * ‖u‖ ^ 2 - CU)) :
    P.ID1Trunc L Kd x Δ Wh Atr U := by
  obtain ⟨c₁, C₁, hc₁, H⟩ := id1_of_quSymEnv (P.p1CovC L Kd x Δ) hd P.c0_pos P.C0_pos P.dim_lt P.lo P.hi
    P.f0_even P.integrable_logW_f0 hii hx hDci h hh hh0 hfillc ρc hρT hρK γe hγe hCe₀ hAe hC0e hcB U
    (fun u : Fin q → ℝ => ‖u‖) (fun n u cp => P.rTr L Kd x Δ n u cp (Atr n)) hEnv
  exact ⟨c₁, C₁, Cp, hc₁, H.mono fun n hn u hu => hn Wh u hu⟩

set_option maxHeartbeats 4000000 in
/-- **`prop:qumle` on the concrete Gaussian experiment, (ID1) for `r^≤` from the band bound** (see the module
docstring). -/
theorem cor_verify_d_qumle_qlow [MeasurableSpace (P2Vec r)]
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
    (hhK : ∃ ch Ch' : ℝ, 0 < ch ∧ 0 < Ch' ∧ ∀ᶠ n in atTop,
      ch ≤ h n * (Kd n : ℝ) ^ ((d : ℝ)⁻¹) ∧ h n * (Kd n : ℝ) ^ ((d : ℝ)⁻¹) ≤ Ch')
    {cB CB : ℝ} (hcB : 0 < cB)
    (hBand : ∀ t : ℝ, 0 < t → t ≤ 1 / 2 → ∀ᶠ n in atTop,
      ∀ u ∈ P.calU L (P.ΔP L Kd x hx) Θn (cutP C0 L) n,
        cB * ((P.cKT L (P.ΔP L Kd x hx) n u (t / h n) ^ 2 + P.dlt L (P.ΔP L Kd x hx) n u P.iβ ^ 2) *
            (t / h n) ^ d + ∑ b, P.BvT L (P.ΔP L Kd x hx) n u b ^ 2 * bSqP d (P.γT γ b) (t / h n)) ≤
          (∫ ω in (closedAnnulus (ρc n) (t / h n) : Set E), P.rTr L Kd x (P.ΔP L Kd x hx) n u
            (P.cpT L (P.ΔP L Kd x hx) n u ((Kd n : ℝ) ^ A0P P.β0 d)) ((Kd n : ℝ) ^ A0P P.β0 d) ω ^ 2) + CB)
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
  classical
  have hd0 : 0 < d := hd
  obtain ⟨-, hΔ0, -, -, hβA⟩ := P.nlbetaN_norming hd L Kd x hx Lω hCL hLd hLb γ hγ hsdiff hsenv hsgrad
    hβgrad hgr hbl hDb hxD hK₂ hK hfill hcs hsep hL
  have hΔnn : ∀ n a, 0 ≤ P.ΔP L Kd x hx n a := fun n a => by simp only [ΔP]; positivity
  obtain ⟨-, -, hbb, -, -, hbA, -⟩ :=
    P.rates_paper hd0 L Kd hK hK1 hL (fun n => P.ΔP L Kd x hx n P.iβ) (fun n => hΔnn n P.iβ) hβA hC0
  -- `hₙ⁻¹ ≤ Aₙ` from `hₙKₙ^{1/d} ≥ c_h` and `A₀ > 1/d`
  have hhA : ∀ᶠ n in atTop, (h n)⁻¹ ≤ (Kd n : ℝ) ^ A0P P.β0 d := by
    obtain ⟨ch, Ch', hch, hCh', hhK'⟩ := hhK
    have hβ0 : 0 < P.β0 := by
      have := P.dim_lt
      have : (0 : ℝ) < d := by exact_mod_cast hd0
      linarith
    have hA0d : (d : ℝ)⁻¹ < A0P P.β0 d := by
      have h1 : (d : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hd)
      have h2 : 0 < 2 * P.β0 / (d * (8 * bbarP P.β0 d)) := by
        have : (0 : ℝ) < d := by exact_mod_cast hd0
        positivity
      unfold A0P; linarith
    have hpow : Tendsto (fun n => (Kd n : ℝ) ^ (A0P P.β0 d - (d : ℝ)⁻¹)) atTop atTop :=
      (tendsto_rpow_atTop (sub_pos.2 hA0d)).comp hK
    filter_upwards [hpow.eventually_ge_atTop (1 / ch), hhK'] with n h1 h2
    have hKn : (0 : ℝ) < Kd n := by have := hK1 n; exact_mod_cast (show 0 < Kd n by omega)
    set s := (Kd n : ℝ) ^ ((d : ℝ)⁻¹)
    have hs0 : 0 < s := by positivity
    have hhn := hh n
    have e1 : (h n)⁻¹ ≤ s * (1 / ch) := by
      rw [inv_le_iff_one_le_mul₀ hhn]
      have := h2.1
      calc (1 : ℝ) = ch * (1 / ch) := by field_simp
        _ ≤ h n * s * (1 / ch) := mul_le_mul_of_nonneg_right this (by positivity)
        _ = _ := by ring
    have e2 : s * (1 / ch) ≤ s * (Kd n : ℝ) ^ (A0P P.β0 d - (d : ℝ)⁻¹) := mul_le_mul_of_nonneg_left h1 hs0.le
    have e3 : s * (Kd n : ℝ) ^ (A0P P.β0 d - (d : ℝ)⁻¹) = (Kd n : ℝ) ^ A0P P.β0 d := by
      simp only [s]; rw [← Real.rpow_add hKn]; ring_nf
    linarith
  obtain ⟨-, ⟨ci, hci, Hinfo⟩, -⟩ := P.cor_verify_d_paper_unknown hd L Kd x hx Lω hCL hLd hLb γ hγ hsdiff
    hsenv hsgrad hβgrad hgr hbl hDb hxD hK₂ hK hfill hcs hsep hL
  obtain ⟨Cu, hCu, Hup⟩ := P.info_diag_le_menv hd0 L Kd x hx hDb hxD hcs hsep hL γ (fun b => (hγ b).1) hsenv
  have hmpos : ∀ᶠ n in atTop, ∀ a, 0 < P.menvβ Kd γ n a := by
    rw [eventually_all]; exact fun a => (P.menvβ_tendsto hd0 Kd γ hγ hK a).eventually_gt_atTop 0
  obtain ⟨ch, Ch', hch, hCh', hhK'⟩ := hhK
  have hCF := hN.CF_nonneg
  have hCG := hG.nonneg
  have hBL : 0 ≤ BL := (abs_nonneg _).trans (hL 0)
  set Bb := 2 * C0 * (Real.log 2 + A0P P.β0 d * d * (1 + BL))
  set Bm := (1 + CF) * RΘ + BH + 2 * Bb
  have hE := Real.exp_pos Bm
  set M := 4 * (Real.exp Bm * (CF + 2)) + Real.exp Bm * (CG * 2 ^ ((d : ℝ) / 2 + 1) + 4)
  have hM : 0 < M := by positivity
  set V1 := max (volume.real (ball (0 : E) 1)) 1
  set IS := max (intSConst (volume : Measure E) 2) 1
  set Vb : Fin q → ℝ := fun a => ∫ ω in (closedAnnulus 0 1 : Set E), R1.wP (γ a) ω ^ 2
  have key : ∀ t : ℝ, 0 < t → t ≤ 1 / 2 → ∃ cU CU : ℝ, 0 < cU ∧ ∀ᶠ n in atTop,
      ∀ u ∈ P.calU L (P.ΔP L Kd x hx) Θn (cutP C0 L) n, ∃ cp : ℝ, |cp| ≤ Real.exp Bm + 1 ∧
        QuSymEnv P.f0 (P.γT γ) M M (M / (Real.exp Bm * (CF + 1))) ((2 : ℝ) ^ ((d : ℝ) / 2 + 1)) cB CB (ρc n)
          (t / h n) (P.rTr L Kd x (P.ΔP L Kd x hx) n u cp ((Kd n : ℝ) ^ A0P P.β0 d)) (cU * ‖u‖ ^ 2 - CU) := by
    intro t ht0 ht2
    set cτ := (t / Ch') ^ d / (Cu * V1)
    set cβ := (t / Ch') ^ d / (Cu * IS)
    set l := max (Ch' / t) 1
    set cb := 1 / (2 * Cu * l ^ d)
    set Mb := BL + |Real.log (ch / t)| + |Real.log (Ch' / t)|
    have hV1 : 1 ≤ V1 := le_max_right _ _
    have hIS : 1 ≤ IS := le_max_right _ _
    have hl1 : 1 ≤ l := le_max_right _ _
    have hcτ : 0 < cτ := by positivity
    have hcβ : 0 < cβ := by positivity
    have hcb : 0 < cb := by positivity
    have hcQ := cQf_pos (Bm := Bm) (Mb := Mb) hcτ hcβ hcb
    have hKt : Tendsto (fun n => t / h n) atTop atTop := by
      have := (tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨hh0, Eventually.of_forall hh⟩)).const_mul_atTop
        ht0
      refine this.congr fun n => ?_
      simp only [Function.comp, div_eq_mul_inv]
    have hbs : ∀ᶠ n in atTop, ∀ a, Vb a ≤ bSqP d (γ a) (t / h n) := by
      rw [eventually_all]; intro a
      exact ((bSqP_tendsto_atTop hd0 (hγ a).1 (hγ a).2).comp hKt).eventually_ge_atTop (Vb a)
    refine ⟨cB * cQf Bm Mb cτ cβ cb, CB, by positivity, ?_⟩
    filter_upwards [hBand t ht0 ht2, hhA, hKt.eventually_ge_atTop 1, hρT.eventually_ge_atTop 2, hhK', Hinfo,
      hmpos, hbs] with n hn hA1 hK1' hρ2 hhn hinf hmp hbsn u hu
    have hu' : u ∈ P.calU L (P.ΔP L Kd x hx) Θc (cutP (2 * C0) L) n := by
      refine ⟨hmargin _ hu.1 (mem_ball_self hρ), hu.2.trans ?_⟩
      unfold cutP; gcongr; linarith
    have hhn0 := hh n
    have hKA : 3 / 2 * (t / h n) ≤ (Kd n : ℝ) ^ A0P P.β0 d := by
      have : 3 / 2 * (t / h n) ≤ (h n)⁻¹ := by
        rw [div_eq_mul_inv]
        have hi : 0 < (h n)⁻¹ := inv_pos.2 hhn0
        have h3 : 3 / 2 * t ≤ 1 := by linarith
        have := mul_le_mul_of_nonneg_right h3 hi.le
        calc 3 / 2 * (t * (h n)⁻¹) = 3 / 2 * t * (h n)⁻¹ := by ring
          _ ≤ 1 * (h n)⁻¹ := this
          _ = _ := one_mul _
      linarith
    have hA0 : (0 : ℝ) ≤ (Kd n : ℝ) ^ A0P P.β0 d := by positivity
    -- scales
    set K := t / h n with hKdef
    have hK0 : 0 < K := by positivity
    have hKd1 : (1 : ℝ) ≤ Kd n := by exact_mod_cast hK1 n
    set s := (Kd n : ℝ) ^ ((d : ℝ)⁻¹) with hsdef
    have hs0 : 0 < s := by positivity
    have hsd : s ^ d = Kd n := Real.rpow_inv_natCast_pow (Nat.cast_nonneg _) hd0.ne'
    have hKs : t / Ch' * s ≤ K := by
      simp only [hKdef]
      rw [div_mul_eq_mul_div, div_le_div_iff₀ hCh' hhn0]
      have := hhn.2
      nlinarith
    have hsK : s ≤ l * K := by
      have h1 : s ≤ Ch' / t * K := by
        have := hKs
        rw [div_mul_eq_mul_div, div_le_iff₀ hCh'] at this
        rw [div_mul_eq_mul_div, le_div_iff₀ ht0]; linarith
      exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hK0.le)
    have hKd : (t / Ch') ^ d * (Kd n : ℝ) ≤ K ^ d := by
      rw [← hsd, ← mul_pow]
      exact pow_le_pow_left₀ (by positivity) hKs d
    -- the norming
    have hI : ∀ a, 0 < P.Iβ L Kd x hx n a a := fun a => lt_of_lt_of_le (mul_pos hci (hmp a)) (hinf.1 a)
    have hΔsq : ∀ a, P.ΔP L Kd x hx n a ^ 2 = 1 / P.Iβ L Kd x hx n a a := fun a => by
      simp only [ΔP]; rw [div_pow, one_pow, Real.sq_sqrt (hI a).le]
    have hIup := Hup n (hK1 n)
    have hlow : ∀ a, 1 / (Cu * P.menvβ Kd γ n a) ≤ P.ΔP L Kd x hx n a ^ 2 := fun a => by
      rw [hΔsq]
      exact one_div_le_one_div_of_le (hI a) (hIup a)
    have hτ : cτ ≤ K ^ d * P.ΔP L Kd x hx n P.iτ ^ 2 := by
      have hm := P.menvβ_tau hd0 Kd γ n
      have hmle : P.menvβ Kd γ n P.iτ ≤ Kd n * V1 := by
        rw [hm]; exact mul_le_mul_of_nonneg_left (le_max_left _ _) (Nat.cast_nonneg _)
      have h1 : 1 / (Cu * (Kd n * V1)) ≤ P.ΔP L Kd x hx n P.iτ ^ 2 :=
        (one_div_le_one_div_of_le (mul_pos hCu (hmp _)) (mul_le_mul_of_nonneg_left hmle hCu.le)).trans (hlow _)
      calc cτ = (t / Ch') ^ d * Kd n * (1 / (Cu * (Kd n * V1))) := by
            simp only [cτ]; field_simp
        _ ≤ K ^ d * P.ΔP L Kd x hx n P.iτ ^ 2 := mul_le_mul hKd h1 (by positivity) (by positivity)
    have hβ : cβ ≤ K ^ d * P.ΔP L Kd x hx n P.iβ ^ 2 := by
      have hmle : P.menvβ Kd γ n P.iβ ≤ Kd n * IS := by
        refine (P.menvβ_beta_le hd Kd γ (hK1 n)).trans ?_
        rw [mul_comm]; exact mul_le_mul_of_nonneg_left (le_max_left _ _) (Nat.cast_nonneg _)
      have h1 : 1 / (Cu * (Kd n * IS)) ≤ P.ΔP L Kd x hx n P.iβ ^ 2 :=
        (one_div_le_one_div_of_le (mul_pos hCu (hmp _)) (mul_le_mul_of_nonneg_left hmle hCu.le)).trans (hlow _)
      calc cβ = (t / Ch') ^ d * Kd n * (1 / (Cu * (Kd n * IS))) := by
            simp only [cβ]; field_simp
        _ ≤ K ^ d * P.ΔP L Kd x hx n P.iβ ^ 2 := mul_le_mul hKd h1 (by positivity) (by positivity)
    have hb : ∀ a, a ≠ P.iτ → a ≠ P.iβ → cb ≤ P.ΔP L Kd x hx n a ^ 2 * bSqP d (γ a) K := by
      intro a h1 h2
      have hmle := P.menvβ_pow_le Kd γ (fun b => (hγ b).1) h1 h2 hl1 hK1' hsK
      have hV0 : 0 ≤ Vb a := setIntegral_nonneg (closedAnnulus_measurableSet _ _) fun ω _ => sq_nonneg _
      have hB := hbsn a
      have hBpos : 0 < bSqP d (γ a) K := by
        have := mul_pos hci (hmp a)
        have hle : P.menvβ Kd γ n a ≤ l ^ d * (Vb a + bSqP d (γ a) K) := hmle
        rcases (bSqP_nonneg' (d := d) (γ a) K).lt_or_eq with hlt | heq
        · exact hlt
        · exfalso
          rw [← heq] at hle hB
          have hVb : Vb a = 0 := le_antisymm hB hV0
          rw [hVb] at hle
          simp at hle
          linarith [hmp a]
      have hden : 0 < Cu * P.menvβ Kd γ n a := mul_pos hCu (hmp a)
      have h3 : Cu * P.menvβ Kd γ n a ≤ Cu * (l ^ d * (2 * bSqP d (γ a) K)) := by
        refine mul_le_mul_of_nonneg_left (hmle.trans ?_) hCu.le
        exact mul_le_mul_of_nonneg_left (by simp only [Vb] at hB ⊢; linarith) (by positivity)
      have h4 : 1 / (Cu * (l ^ d * (2 * bSqP d (γ a) K))) ≤ P.ΔP L Kd x hx n a ^ 2 :=
        (one_div_le_one_div_of_le hden h3).trans (hlow a)
      calc cb = 1 / (Cu * (l ^ d * (2 * bSqP d (γ a) K))) * bSqP d (γ a) K := by
            simp only [cb]; field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right h4 hBpos.le
    have hMb : |L n - Real.log K| ≤ Mb := by
      have h1 := hL n
      have hls : Real.log (Kd n) / d = Real.log s := by
        rw [hsdef, Real.log_rpow (by positivity)]; field_simp
      have hsK' : s / K = h n * s / t := by simp only [hKdef]; field_simp
      have hlo : ch / t ≤ s / K := by
        rw [hsK']; exact div_le_div_of_nonneg_right (by linarith [hhn.1, mul_comm (h n) s]) ht0.le
      have hhi : s / K ≤ Ch' / t := by
        rw [hsK']; exact div_le_div_of_nonneg_right (by linarith [hhn.2, mul_comm (h n) s]) ht0.le
      have hl1' : Real.log (ch / t) ≤ Real.log (s / K) := Real.log_le_log (by positivity) hlo
      have hl2' : Real.log (s / K) ≤ Real.log (Ch' / t) := Real.log_le_log (by positivity) hhi
      have hlog : Real.log s - Real.log K = Real.log (s / K) := (Real.log_div hs0.ne' hK0.ne').symm
      have habs : |Real.log (s / K)| ≤ |Real.log (ch / t)| + |Real.log (Ch' / t)| := by
        rw [abs_le]; constructor
        · have := neg_abs_le (Real.log (ch / t)); have := abs_nonneg (Real.log (Ch' / t)); linarith
        · have := le_abs_self (Real.log (Ch' / t)); have := abs_nonneg (Real.log (ch / t)); linarith
      have e : L n - Real.log K = (L n - Real.log (Kd n) / d) + (Real.log s - Real.log K) := by rw [hls]; ring
      rw [e, hlog]
      refine (abs_add_le _ _).trans ?_
      simp only [Mb]; linarith
    have hQ := P.Q_lower L (P.ΔP L Kd x hx) γ hN (cutP (2 * C0) L) hu' (hbA n) hK1' (by linarith) hcτ hcβ hcb
      hτ hβ hb hMb
    have hid : cB * cQf Bm Mb cτ cβ cb * ‖u‖ ^ 2 - CB ≤
        ∫ ω in (closedAnnulus (ρc n) K : Set E), P.rTr L Kd x (P.ΔP L Kd x hx) n u
          (P.cpT L (P.ΔP L Kd x hx) n u ((Kd n : ℝ) ^ A0P P.β0 d)) ((Kd n : ℝ) ^ A0P P.β0 d) ω ^ 2 := by
      have := mul_le_mul_of_nonneg_left hQ hcB.le
      have hn' := hn u hu
      linarith
    obtain ⟨-, -, -, -, -, -, -, -, -, -, hcp⟩ := P.decomp_rTr L Kd x (P.ΔP L Kd x hx) γ hN (cutP (2 * C0) L) hu'
      hA0 (hbA n)
    exact ⟨_, hcp, P.quSymEnv_rTr L Kd x (P.ΔP L Kd x hx) γ hN (cutP (2 * C0) L) hu' hA0 (hbA n)
      (P.quRemEnv_of_band hd L Kd x (P.ΔP L Kd x hx) γ hγ hN hG (cutP (2 * C0) L) hu' (hbA n) hK1' hKA hρ2
        (hn u hu) hid)⟩
  exact P.cor_verify_d_qumle_concrete hd L Kd x hx Lω hCL hLd hLb γ hγ hsdiff hsenv hsgrad hβgrad hgr hbl hDb hxD
    hK₂ hK hfill hcs hsep hL hK1 hN hN2 hρ hΘn0 hmargin hC0 hHc hHcv hHi hH₁ hH₁c hH₁n Wh O hLK
    (P.id1Trunc_of_quSymEnv' hd L Kd x hx _ Wh _ _ hii hDci h hh hh0 hfillc ρc hρT hρK (P.γT γ)
      (P.γT_bounds γ hγ) hM.le hM.le (div_pos hM (mul_pos hE (by linarith : (0 : ℝ) < CF + 1))) hcB key) hsub hAf hκ hD hη₁ hS

end NlBetaFamily

end MLEJets.NlBeta

namespace MLEJets.Bridge

/-- ** summary, with (ID1) for `r^≤` from the band bound**. -/
theorem cor_verify_all_51i_qlow.{u, v, w, y, z} :
    (type_of% @cor_verify_all_51i_band.{u, v, w, y, z}) ∧
      (type_of% @MLEJets.NlBeta.NlBetaFamily.cor_verify_d_qumle_qlow) ∧
      (type_of% @MLEJets.NlBeta.NlBetaFamily.Q_lower) :=
  ⟨@cor_verify_all_51i_band, @MLEJets.NlBeta.NlBetaFamily.cor_verify_d_qumle_qlow,
    @MLEJets.NlBeta.NlBetaFamily.Q_lower⟩

end MLEJets.Bridge
