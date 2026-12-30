import MLEJets.NlBetaQuBall
import MLEJets.Bridge.P1CorVerifyDQumleQlow

/-!
# `prop:qumle` on the concrete Gaussian experiment: (ID1) for `r^≤` from `ass:nlbeta`(iv) on the ball

Paper: `supp/part2.tex` l.551-553 (`ass:nlbeta`(iv)), `supp/part1.tex` l.656-680 (`prop:qumle`).

* `inv_h_le_A` (general): `h_n⁻¹ ≤ K_n^{A}` eventually, from `h_nK_n^{1/d} ≥ c_h` and `A > 1/d`.
* **`cor_verify_d_qumle_ball`**: `cor_verify_d_qumle_qlow` with the annulus band bound replaced by
  **`ass:nlbeta`(iv) as stated in the paper**: `c₄Q^p_K(u) ≤ ∫_{|ω|≤K}(f_{ϑ(n,u)}/f₀ − 1)² + C₄` at the
  Construction-3 scales `K = t/h_n`, `Q^p_K = ((τ−τ₀)^{c,K})² + (β−β₀)²)K^d + Σ_{b≠τ,β}(θ_b−ϑ₀_b)²b_{γ_b}(K)²`
  (`QpT`, coordinates centred at `K`), on `Uₙ`; the inner ball `{|ω| < ρ_n}` is excised (`band_of_ball`) for an
  inner radius growing slowly: `ρ_n^d(1+log(1+K))²/K^d → 0` and `ρ_n^d/b_{γ_b}(K)² → 0` (`hρ1`, `hρ2`).
  The remaining inputs for (ID1) are `QuNearG` and `ass:nlbeta`(iv) itself.
* `cor_verify_all_51i_ball`: `cor_verify_all_51i_qlow` ∧ `cor_verify_d_qumle_ball` ∧ `band_of_ball`.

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

/-- `h_n⁻¹ ≤ K_n^{A}` eventually, from `h_nK_n^{1/d} ≥ c_h` and `A > 1/d`. -/
theorem inv_h_le_A (Kd : ℕ → ℕ) (hK : Tendsto (fun n => (Kd n : ℝ)) atTop atTop) (hK1 : ∀ n, 1 ≤ Kd n)
    (h : ℕ → ℝ) (hh : ∀ n, 0 < h n) {ch : ℝ} (hch : 0 < ch)
    (hhK : ∀ᶠ n in atTop, ch ≤ h n * (Kd n : ℝ) ^ ((d : ℝ)⁻¹)) {A : ℝ} (hA : (d : ℝ)⁻¹ < A) :
    ∀ᶠ n in atTop, (h n)⁻¹ ≤ (Kd n : ℝ) ^ A := by
  have hpow : Tendsto (fun n => (Kd n : ℝ) ^ (A - (d : ℝ)⁻¹)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.2 hA)).comp hK
  filter_upwards [hpow.eventually_ge_atTop (1 / ch), hhK] with n h1 h2
  have hKn : (0 : ℝ) < Kd n := by have := hK1 n; exact_mod_cast (show 0 < Kd n by omega)
  set s := (Kd n : ℝ) ^ ((d : ℝ)⁻¹)
  have hs0 : 0 < s := by positivity
  have hhn := hh n
  have e1 : (h n)⁻¹ ≤ s * (1 / ch) := by
    rw [inv_le_iff_one_le_mul₀ hhn]
    calc (1 : ℝ) = ch * (1 / ch) := by field_simp
      _ ≤ h n * s * (1 / ch) := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = _ := by ring
  have e2 : s * (1 / ch) ≤ s * (Kd n : ℝ) ^ (A - (d : ℝ)⁻¹) := mul_le_mul_of_nonneg_left h1 hs0.le
  have e3 : s * (Kd n : ℝ) ^ (A - (d : ℝ)⁻¹) = (Kd n : ℝ) ^ A := by
    simp only [s]; rw [← Real.rpow_add hKn]; ring_nf
  linarith

namespace NlBetaFamily

variable {q r : ℕ} (P : NlBetaFamily q r d)

set_option maxHeartbeats 4000000 in
/-- **`prop:qumle` on the concrete Gaussian experiment, (ID1) for `r^≤` from `ass:nlbeta`(iv) on the ball** (see
the module docstring). -/
theorem cor_verify_d_qumle_ball [MeasurableSpace (P2Vec r)]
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
    (hρ1 : ∀ t : ℝ, 0 < t → Tendsto (fun n => ρc n ^ d * (1 + Real.log (1 + t / h n)) ^ 2 / (t / h n) ^ d)
      atTop (𝓝 0))
    (hρ2 : ∀ t : ℝ, 0 < t → ∀ a, a ≠ P.iτ → a ≠ P.iβ →
      Tendsto (fun n => ρc n ^ d / bSqP d (γ a) (t / h n)) atTop (𝓝 0))
    {c4 C4 : ℝ} (hc4 : 0 < c4)
    (hIV : ∀ t : ℝ, 0 < t → t ≤ 1 / 2 → ∀ᶠ n in atTop,
      ∀ u ∈ P.calU L (P.ΔP L Kd x hx) Θn (cutP C0 L) n,
        c4 * P.QpT L (P.ΔP L Kd x hx) n u γ (t / h n) ≤
          (∫ ω in closedBall (0 : E) (t / h n),
            (P.p1CovC L Kd x (P.ΔP L Kd x hx)).rE n u P.η0 ω ^ 2) + C4)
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
    exact inv_h_le_A Kd hK hK1 h hh hch (hhK'.mono fun n hn => hn.1) hA0d
  have hCF := hN.CF_nonneg
  set Bb := 2 * C0 * (Real.log 2 + A0P P.β0 d * d * (1 + BL))
  set Bm := (1 + CF) * RΘ + BH + 2 * Bb
  have hE := Real.exp_pos Bm
  set V := volume.real (ball (0 : E) 1)
  set Θ := 6 * Real.exp Bm ^ 2 * (2 + CF) ^ 2 * (1 + q) * V / c4
  have hΘ : 0 ≤ Θ := by have : (0 : ℝ) ≤ V := measureReal_nonneg; positivity
  refine P.cor_verify_d_qumle_qlow hd L Kd x hx Lω hCL hLd hLb γ hγ hsdiff hsenv hsgrad hβgrad hgr hbl hDb hxD
    hK₂ hK hfill hcs hsep hL hK1 hN hN2 hρ hΘn0 hmargin hC0 hHc hHcv hHi hH₁ hH₁c hH₁n Wh O hLK
    hii hDci h hh hh0 hfillc ρc hρT hρK hG hhK (cB := c4 / (2 * Real.exp Bm ^ 2)) (CB := C4) (by positivity)
    (fun t ht0 ht2 => ?_) hsub hAf hκ hD hη₁ hS
  have hKt : Tendsto (fun n => t / h n) atTop atTop := by
    have := (tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨hh0, Eventually.of_forall hh⟩)).const_mul_atTop
      ht0
    refine this.congr fun n => ?_
    simp only [Function.comp, div_eq_mul_inv]
  have hs1 : ∀ᶠ n in atTop, Θ * ρc n ^ d * (1 + Real.log (1 + t / h n)) ^ 2 ≤ (t / h n) ^ d := by
    filter_upwards [((hρ1 t ht0).eventually (ge_mem_nhds (by positivity : (0 : ℝ) < 1 / (Θ + 1)))),
      hKt.eventually_ge_atTop 1] with n hn hK1n
    have hKd : 0 < (t / h n) ^ d := by positivity
    rw [div_le_iff₀ hKd] at hn
    have : Θ * (ρc n ^ d * (1 + Real.log (1 + t / h n)) ^ 2) ≤ Θ * (1 / (Θ + 1) * (t / h n) ^ d) :=
      mul_le_mul_of_nonneg_left hn hΘ
    have h2 : Θ * (1 / (Θ + 1) * (t / h n) ^ d) ≤ (t / h n) ^ d := by
      rw [← mul_assoc, mul_one_div]
      have : Θ / (Θ + 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      nlinarith
    nlinarith
  have hs2 : ∀ᶠ n in atTop, ∀ a, a ≠ P.iτ → a ≠ P.iβ → Θ * ρc n ^ d ≤ bSqP d (γ a) (t / h n) := by
    rw [eventually_all]; intro a
    by_cases h1 : a = P.iτ
    · exact Eventually.of_forall fun n h => absurd h1 h
    by_cases h2 : a = P.iβ
    · exact Eventually.of_forall fun n _ h => absurd h2 h
    filter_upwards [((hρ2 t ht0 a h1 h2).eventually (ge_mem_nhds (by positivity : (0 : ℝ) < 1 / (Θ + 1)))),
      ((bSqP_tendsto_atTop hd0 (hγ a).1 (hγ a).2).comp hKt).eventually_gt_atTop 0] with n hn hpos' _ _
    have hpos : 0 < bSqP d (γ a) (t / h n) := hpos'
    rw [div_le_iff₀ hpos] at hn
    have : Θ * ρc n ^ d ≤ Θ * (1 / (Θ + 1) * bSqP d (γ a) (t / h n)) := mul_le_mul_of_nonneg_left hn hΘ
    have h3 : Θ * (1 / (Θ + 1) * bSqP d (γ a) (t / h n)) ≤ bSqP d (γ a) (t / h n) := by
      rw [← mul_assoc, mul_one_div]
      have : Θ / (Θ + 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      have hb0 : 0 ≤ bSqP d (γ a) (t / h n) := hpos.le
      nlinarith
    linarith
  filter_upwards [hIV t ht0 ht2, hhA, hKt.eventually_ge_atTop 1, hρT.eventually_ge_atTop 0, hρK t ht0, hs1, hs2]
    with n hn hA1 hK1' hρ0 hρKn hs1n hs2n u hu
  have hu' : u ∈ P.calU L (P.ΔP L Kd x hx) Θc (cutP (2 * C0) L) n := by
    refine ⟨hmargin _ hu.1 (mem_ball_self hρ), hu.2.trans ?_⟩
    unfold cutP; gcongr; linarith
  have hhn0 := hh n
  have hKA : t / h n ≤ (Kd n : ℝ) ^ A0P P.β0 d := by
    have : t / h n ≤ (h n)⁻¹ := by
      rw [div_eq_mul_inv]
      have hi : 0 < (h n)⁻¹ := inv_pos.2 hhn0
      have h3 : t ≤ 1 := by linarith
      calc t * (h n)⁻¹ ≤ 1 * (h n)⁻¹ := mul_le_mul_of_nonneg_right h3 hi.le
        _ = _ := one_mul _
    linarith
  exact P.band_of_ball hd L Kd x (P.ΔP L Kd x hx) γ hN (cutP (2 * C0) L) hu' (hbA n) hK1' hKA hρ0 hρKn hc4
    hs1n (fun a h1 h2 => hs2n a h1 h2) (hn u hu)

end NlBetaFamily

end MLEJets.NlBeta

namespace MLEJets.Bridge

/-- ** summary, with (ID1) for `r^≤` from `ass:nlbeta`(iv) on the ball**. -/
theorem cor_verify_all_51i_ball.{u, v, w, y, z} :
    (type_of% @cor_verify_all_51i_qlow.{u, v, w, y, z}) ∧
      (type_of% @MLEJets.NlBeta.NlBetaFamily.cor_verify_d_qumle_ball) ∧
      (type_of% @MLEJets.NlBeta.NlBetaFamily.band_of_ball) :=
  ⟨@cor_verify_all_51i_qlow, @MLEJets.NlBeta.NlBetaFamily.cor_verify_d_qumle_ball,
    @MLEJets.NlBeta.NlBetaFamily.band_of_ball⟩

end MLEJets.Bridge
