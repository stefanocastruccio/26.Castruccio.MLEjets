import MLEJets.NlBetaQuNear
import MLEJets.Bridge.P1TruncKL

/-!
# `prop:qumle`, (K) on `Uₙ`: reduction to (ID1) for the truncated symbol

Paper: `supp/part1.tex` l.668-678 (proof of `prop:qumle`, *(K) on `Uₙ`*): "This is Proposition `prop:kl-ID` without
noise, with `r = r_{ϑ,η₀}`, `E = ΠrΠ`, the spectrum condition (F1), […] and the truncation (b) at `Aₙ = n^{C₂}`, which
keeps the constant part of `r`. […] we take `r^≤ = c_p + g_p^≤`, `g_p^≤ = g_p1_{|ω|≤n^{C₂}}`. […] The hypothesis of (b)
holds: `∫(r − r^≤)²dμ_T = ∫_{|ω|>n^{C₂}}(r − c_p)²dμ_T ≤ …` […] `tr(E²) ≥ cQ^{(K)}(ϑ) − C ≥ c|u|² − C` on `Uₙ`, and the
divergences are comparable."

For the noiseless β-model (`p1CovC`) on separated designs:

* `rTr`: the truncated symbol `r^≤ = r` on `{|ω| ≤ A}`, `= c_p` beyond (`= c_p + (r − c_p)1_{|ω|≤A}`);
* **`tail_trunc_calU`**: `∫(r − r^≤)²dμ_T ≤ C(1 + c_p²)K^{2β₀/d}A^{d−(2β₀−p̄)}` on `𝒰ₙ` (`lem:tr-sigma`(b),(d));
* the truncation step `tr(Eₙ(u)²) ≥ ½tr(E(r^≤)²) − ∫(r − r^≤)²dμ_T` is `P1CovData.trace_ge_trunc`;
* **`nlbetaN_K`**: (K) on `Uₙ ⊆ 𝒰ₙ`, both Gaussian divergences `≥ c|u|² − C`, from (F1) on `𝒰ₙ` and **(ID1) for
  the truncated symbol**, `tr(E(r^≤)²) ≥ c₁|u|² − C₁` with `|c_p| ≤ C` (the remaining named input: the
  verification of (ID1) in the proof of `prop:quident`, Construction 3 at `K = ε/h`, `lem:quclose`(c),
  `ass:nlbeta`(iv) at the scale `K`).

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBeta

open MeasureTheory Filter Topology Set Metric GaussianLean GaussianLean.Skeleton MLEJets.Bridge Matrix
open GaussianLean.Skeleton.LK GaussianLean.L2Compression GaussianLean.L2CosSin

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

namespace NlBetaFamily

variable {q r : ℕ} (P : NlBetaFamily q r d)

/-- **The truncated symbol** `r^≤ = r` on `{|ω| ≤ A}`, `= c_p` beyond. -/
def rTr (L : ℕ → ℝ) (Kd : ℕ → ℕ) (x : ∀ n, Fin (Kd n) → E) (Δ : ℕ → Fin q → ℝ) (n : ℕ) (u : Fin q → ℝ)
    (cp A : ℝ) (ω : E) : ℝ :=
  if ‖ω‖ ≤ A then (P.p1CovC L Kd x Δ).rE n u P.η0 ω else cp

lemma measurable_rTr (L : ℕ → ℝ) (Kd : ℕ → ℕ) (x : ∀ n, Fin (Kd n) → E) (Δ : ℕ → Fin q → ℝ) (n : ℕ)
    (u : Fin q → ℝ) (cp A : ℝ) : Measurable (P.rTr L Kd x Δ n u cp A) := by
  unfold rTr
  exact Measurable.ite (measurableSet_le measurable_norm measurable_const)
    (P1CovData.measurable_rE _ n u P.η0) measurable_const

/-- The remainder `r − r^≤ = (r − c_p)1_{|ω|>A}`. -/
lemma rE_sub_rTr (L : ℕ → ℝ) (Kd : ℕ → ℕ) (x : ∀ n, Fin (Kd n) → E) (Δ : ℕ → Fin q → ℝ) (n : ℕ)
    (u : Fin q → ℝ) (cp A : ℝ) (ω : E) :
    (P.p1CovC L Kd x Δ).rE n u P.η0 ω - P.rTr L Kd x Δ n u cp A ω =
      (closedBall (0 : E) A)ᶜ.indicator (fun ω => (P.p1CovC L Kd x Δ).rE n u P.η0 ω - cp) ω := by
  unfold rTr
  by_cases h : ‖ω‖ ≤ A
  · rw [ite_eq_left h, sub_self, indicator_of_notMem (by simpa using h)]
  · rw [ite_eq_right h, indicator_of_mem (by simpa using h)]

/-- **The truncation tail on `𝒰ₙ`** (`prop:kl-ID`(b), hypothesis; `lem:tr-sigma`(b),(d)): on `c_sK^{-1/d}`-separated
designs, for `u ∈ 𝒰ₙ` with `bₙ ≤ b̄`, `4b̄ ≤ p̄`, `2β₀ − p̄ > d`, `A ≥ 1`: `(r − c_p)²D_n` is integrable on `{|ω| > A}`
and `∫_{|ω|>A}(r − c_p)²dμ_T ≤ 2(e^{2B₀} + (1+|c_p|)²)·C_tK^{2β₀/d}A^{d−(2β₀−p̄)}`. -/
theorem tail_trunc_calU (hd : 0 < d) (L : ℕ → ℝ) (Kd : ℕ → ℕ) (x : ∀ n, Fin (Kd n) → E) (Δ : ℕ → Fin q → ℝ)
    {Θc : Set (Fin q → ℝ)} {H : Set (P2Vec r)} {w : Fin q → E → ℝ} {RΘ CF BH : ℝ}
    (hN : P.QuNearF Θc H w RΘ CF BH)
    {cs : ℝ} (hcs : 0 < cs) {pbar bbar : ℝ} (hbbar : 0 ≤ bbar) (hpb : 4 * bbar ≤ pbar)
    (hs : (d : ℝ) < 2 * P.β0 - pbar) :
    ∃ Ct : ℝ, 0 ≤ Ct ∧ ∀ (Wh : (P.p1CovC L Kd x Δ).Whitening) (b : ℕ → ℝ) (n : ℕ), 1 ≤ Kd n →
      Function.Injective (x n) →
      (∀ j k, j ≠ k → cs * (Kd n : ℝ) ^ (-(1 / (d : ℝ))) ≤ dist (x n j) (x n k)) → b n ≤ bbar →
      ∀ A : ℝ, 1 ≤ A → ∀ u ∈ P.calU L Δ Θc b n, ∀ cp : ℝ,
      IntegrableOn (fun ω => ((P.p1CovC L Kd x Δ).rE n u P.η0 ω - cp) ^ 2 * (P.p1CovC L Kd x Δ).gD n ω)
        (closedBall (0 : E) A)ᶜ ∧
      ∫ ω in (closedBall (0 : E) A)ᶜ, ((P.p1CovC L Kd x Δ).rE n u P.η0 ω - cp) ^ 2 *
          (P.p1CovC L Kd x Δ).gD n ω ≤
        (2 * (Real.exp (2 * ((1 + CF) * RΘ + BH)) + (1 + |cp|) ^ 2)) *
          (Ct * ((Kd n : ℝ) ^ (2 * P.β0 / d) * A ^ ((d : ℝ) - (2 * P.β0 - pbar)))) := by
  have hp0 : 0 ≤ pbar := by linarith
  obtain ⟨Ct, hCt, htail⟩ := P.tail_gD_le hd L Kd x Δ hcs hp0 hs
  refine ⟨Ct, hCt, fun Wh b n hK hx hsep hbn A hA u hu cp => ?_⟩
  have hb0 : 0 ≤ b n := (abs_nonneg _).trans hu.2
  obtain ⟨-, hgrow, -⟩ := P.range_calU L Kd x Δ hN b hu hN.η0mem
  set B0 := Real.exp ((1 + CF) * RΘ + BH)
  refine htail Wh n hK hx hsep A hA (fun ω => ((P.p1CovC L Kd x Δ).rE n u P.η0 ω - cp) ^ 2)
    (2 * (Real.exp (2 * ((1 + CF) * RΘ + BH)) + (1 + |cp|) ^ 2)) (4 * b n) (by positivity) (by linarith)
    (((P1CovData.measurable_rE _ n u P.η0).sub_const cp).pow_const 2) (fun ω => sq_nonneg _) (fun ω hω => ?_)
  have hpos : (0:ℝ) < 1 + ‖ω‖ := by linarith [norm_nonneg ω]
  have h1 : 1 ≤ (1 + ‖ω‖) ^ (4 * b n) := Real.one_le_rpow (by linarith [norm_nonneg ω]) (by linarith)
  have hr0 : 0 ≤ 1 + (P.p1CovC L Kd x Δ).rE n u P.η0 ω := by rw [P.one_add_rE]; exact (Real.exp_pos _).le
  have hg := hgrow ω
  have hsq : (1 + (P.p1CovC L Kd x Δ).rE n u P.η0 ω) ^ 2 ≤ Real.exp (2 * ((1 + CF) * RΘ + BH)) *
      (1 + ‖ω‖) ^ (4 * b n) := by
    have e1 : Real.exp (2 * ((1 + CF) * RΘ + BH)) = B0 ^ 2 := by rw [← Real.exp_natCast_mul]; ring_nf
    have e2 : (1 + ‖ω‖) ^ (4 * b n) = ((1 + ‖ω‖) ^ (2 * b n)) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hpos.le]; ring_nf
    rw [e1, e2, ← mul_pow]
    exact pow_le_pow_left₀ hr0 hg 2
  have hsplit : ((P.p1CovC L Kd x Δ).rE n u P.η0 ω - cp) ^ 2 ≤
      2 * (1 + (P.p1CovC L Kd x Δ).rE n u P.η0 ω) ^ 2 + 2 * (1 + |cp|) ^ 2 := by
    have : ((P.p1CovC L Kd x Δ).rE n u P.η0 ω - cp) = (1 + (P.p1CovC L Kd x Δ).rE n u P.η0 ω) - (1 + cp) := by
      ring
    rw [this]
    have h2 : (1 + cp) ^ 2 ≤ (1 + |cp|) ^ 2 := by
      rw [← sq_abs (1 + cp)]
      exact pow_le_pow_left₀ (abs_nonneg _) ((abs_add_le 1 cp).trans (by simp)) 2
    nlinarith [sq_nonneg ((1 + (P.p1CovC L Kd x Δ).rE n u P.η0 ω) + (1 + cp))]
  have hc2 : (1 + |cp|) ^ 2 ≤ (1 + |cp|) ^ 2 * (1 + ‖ω‖) ^ (4 * b n) :=
    le_mul_of_one_le_right (by positivity) h1
  nlinarith

/-- **(K) on `Uₙ` for the noiseless β-model** (`prop:kl-ID`(a),(b) without noise, `lem:kl-main`(a)): if
`Uₙ ⊆ 𝒰ₙ`, (F1) holds on `𝒰ₙ × H` (`η₀ ∈ H`), and **(ID1) for the truncated symbol** holds,
`tr(E(r^≤_{u})²) ≥ c₁|u|² − C₁` on `Uₙ` with `r^≤ = r` on `{|ω| ≤ Aₙ}` and `= c_p(u)` beyond, `|c_p| ≤ C_p`, then
both Gaussian divergences are `≥ c|u|² − C` on `Uₙ`. The truncation tail is bounded by `lem:tr-sigma`(b),(d) under
the rate `K^{2β₀/d}Aₙ^{d−(2β₀−p̄)} → 0`. -/
theorem nlbetaN_K (hd : 0 < d) (L : ℕ → ℝ) (Kd : ℕ → ℕ) (x : ∀ n, Fin (Kd n) → E) (Δ : ℕ → Fin q → ℝ)
    {Θc : Set (Fin q → ℝ)} {H : Set (P2Vec r)} {w : Fin q → E → ℝ} {RΘ CF BH : ℝ}
    (hN : P.QuNearF Θc H w RΘ CF BH)
    {cs : ℝ} (hcs : 0 < cs) (hx : ∀ n, Function.Injective (x n)) (hK1 : ∀ n, 1 ≤ Kd n)
    (hsep : ∀ n j k, j ≠ k → cs * (Kd n : ℝ) ^ (-(1 / (d : ℝ))) ≤ dist (x n j) (x n k))
    (b : ℕ → ℝ) {pbar bbar : ℝ} (hbbar : 0 ≤ bbar) (hpb : 4 * bbar ≤ pbar) (hs : (d : ℝ) < 2 * P.β0 - pbar)
    (hbn : ∀ᶠ n in atTop, b n ≤ bbar) (Atr : ℕ → ℝ) (hA1 : ∀ᶠ n in atTop, 1 ≤ Atr n)
    (hrate : Tendsto (fun n => (Kd n : ℝ) ^ (2 * P.β0 / d) * Atr n ^ ((d : ℝ) - (2 * P.β0 - pbar))) atTop (𝓝 0))
    (Wh : (P.p1CovC L Kd x Δ).Whitening)
    (DrE : ℕ → (Fin q → ℝ) → P2Vec r → E → ((Fin q → ℝ) →L[ℝ] ℝ))
    (D2rE : ℕ → Fin q → (Fin q → ℝ) → P2Vec r → E → ((Fin q → ℝ) →L[ℝ] ℝ)) (Me : ℕ → Fin q → E → ℝ)
    (kl₁ kl₂ : ℕ → (Fin q → ℝ) → ℝ)
    (hF1 : HF1 ((P.p1CovC L Kd x Δ).toRepTr Wh DrE D2rE Me (P.calU L Δ Θc b) H kl₁ kl₂) (P.calU L Δ Θc b) H)
    {U : ℕ → Set (Fin q → ℝ)} (hUsub : ∀ᶠ n in atTop, U n ⊆ P.calU L Δ Θc b n)
    (hID1 : ∃ c₁ C₁ Cp : ℝ, 0 < c₁ ∧ ∀ᶠ n in atTop, ∀ u ∈ U n, ∃ cp : ℝ, |cp| ≤ Cp ∧
      c₁ * ‖u‖ ^ 2 - C₁ ≤
        (l2Mat (csMeas volume) (csBasis (P.p1CovC L Kd x Δ).f0 ((P.p1CovC L Kd x Δ).x n) (Wh.W n)⁻¹)
          (fun p => P.rTr L Kd x Δ n u cp (Atr n) p.1) *
        l2Mat (csMeas volume) (csBasis (P.p1CovC L Kd x Δ).f0 ((P.p1CovC L Kd x Δ).x n) (Wh.W n)⁻¹)
          (fun p => P.rTr L Kd x Δ n u cp (Atr n) p.1)).trace) :
    ∃ c' C' : ℝ, 0 < c' ∧ ∀ᶠ n in atTop, ∀ u ∈ U n,
      c' * ‖u‖ ^ 2 - C' ≤ (InformationTheory.klDiv
        (ProbabilityTheory.multivariateGaussian 0 ((P.p1CovC L Kd x Δ).Sig n u P.η0))
        (ProbabilityTheory.multivariateGaussian 0 ((P.p1CovC L Kd x Δ).Sig n 0 P.η0))).toReal ∧
      c' * ‖u‖ ^ 2 - C' ≤ (InformationTheory.klDiv
        (ProbabilityTheory.multivariateGaussian 0 ((P.p1CovC L Kd x Δ).Sig n 0 P.η0))
        (ProbabilityTheory.multivariateGaussian 0 ((P.p1CovC L Kd x Δ).Sig n u P.η0))).toReal := by
  obtain ⟨Ct, hCt, htail⟩ := P.tail_trunc_calU hd L Kd x Δ hN hcs hbbar hpb hs
  obtain ⟨c₁, C₁, Cp, hc₁, hID⟩ := hID1
  obtain ⟨cF, CF', hcF, hF⟩ := hF1
  set Kc := 2 * (Real.exp (2 * ((1 + CF) * RΘ + BH)) + (1 + Cp) ^ 2)
  have hr := (hrate.const_mul Ct).const_mul Kc
  simp only [mul_zero] at hr
  refine P1CovData.kl_lower_of_trace Wh hx (P.p1CovC_pos L Kd x Δ) ⟨cF, CF', hcF, ?_⟩
    ⟨c₁ / 2, C₁ / 2 + 1, by positivity, ?_⟩
  · filter_upwards [hF, hUsub] with n hn hU u hu i
    exact hn u (hU hu) P.η0 hN.η0mem i
  · filter_upwards [hID, hUsub, hbn, hA1, hr.eventually (ge_mem_nhds one_pos)] with n hn hU hbn' hA hrn u hu
    obtain ⟨cp, hcp, hcu⟩ := hn u hu
    obtain ⟨hint, hbd⟩ := htail Wh b n (hK1 n) (hx n) (hsep n) hbn' (Atr n) hA u (hU hu) cp
    have key := P1CovData.trace_ge_trunc Wh n u P.η0 cp (Atr n) (P.measurable_rTr L Kd x Δ n u cp (Atr n))
      (fun ω hω => by simp only [rTr, ite_eq_left hω]) (fun ω hω => by simp only [rTr, ite_eq_right (not_le.2 hω)]) hint
    change _ ≤ (P1CovData.Emat Wh n u P.η0 * P1CovData.Emat Wh n u P.η0).trace
    have hK2 : 2 * (Real.exp (2 * ((1 + CF) * RΘ + BH)) + (1 + |cp|) ^ 2) ≤ Kc := by
      have : (1 + |cp|) ^ 2 ≤ (1 + Cp) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
      simp only [Kc]; linarith
    have hrate0 : 0 ≤ Ct * ((Kd n : ℝ) ^ (2 * P.β0 / d) * Atr n ^ ((d : ℝ) - (2 * P.β0 - pbar))) := by
      have : (0:ℝ) ≤ Atr n := by linarith
      positivity
    have hbd' := hbd.trans (mul_le_mul_of_nonneg_right hK2 hrate0)
    linarith

end NlBetaFamily

end MLEJets.NlBeta
