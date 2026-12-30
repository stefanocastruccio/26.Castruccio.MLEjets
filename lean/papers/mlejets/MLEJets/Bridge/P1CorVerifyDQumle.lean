import MLEJets.NlBetaQuNear
import MLEJets.Bridge.P1CorVerifyAll51g

/-!
# `cor:verify`(d), unknown smoothness: the near region of `prop:qumle` and the maximum-likelihood assembly

Paper: `supp/part1.tex` l.656-680 (`prop:qumle` and its proof), `cor:verify`(d) l.254-259.

For the noiseless model with the smoothness as a coordinate (`NlBetaFamily`, `p1CovC`, centred coordinates), on
separated quasi-uniform designs, with the truncated `L²` route (`MLEJets.Bridge.P1TruncVerify`) and the envelope
`M_a = C_*(|Δₐ|mₐ)(1+|ω|)^{2bₙ}` (`MeC`):

* `rate_mono`: the tail rates are monotone in the exponent.
* **`nlbetaN_near_hyps`** (*Near region* of the proof of `prop:qumle`): (F1)–(F5), (E), (N), (B) on
  `𝒰ₙ × H`, `𝒰ₙ = {u : ϑ(n,u) ∈ Θ_c, |Δ_βu_β| ≤ bₙ}` (convex, containing every ball), **including nuisance values
  `η ∈ H`**, from `ass:F`(i)–(ii) on `Θ_c × H` and the nuisance bracket (`QuNearF`, `QuNearF2`), the design
  (separated, in a bounded set), the truncation band `Aₙ` with its rate, the norming facts
  (`Δ → 0`, `|Δ_β|(1 + log(1+Aₙ) + |Lₙ|) → 0`, `EigBdd Γ`) and the (V3) clauses `∫(|Δₐ|mₐ)²dμ_T ≤ C`,
  `∫(|Δₐ|mₐ)⁴dμ_T → 0` (inputs here; `pa-lem:verify`(iii) and the moment clause).
* **`nlbetaN_hypP`**: (P) for `Uₙ = 𝒰ₙ(Θ_n, b')` and `𝒰ₙ(Θ_c, b)` (convexity, balls, cubes proved; the clauses on
  `H`, `H₁` are inputs).
* **`cor_verify_d_qumle`** (`prop:qumle`, maximum-likelihood clause, conditional): every maximiser over `Uₙ × H₁`
  has `û = Γₙ⁻¹Zₙ + o_P(1)` (`mle_near_far`), given in addition **(K)** on `Uₙ` (`prop:kl-ID` with truncation and
  `ass:nlbeta`(iv): not formalised), the **far bound** (`thm:far-U` with `ass:nlbeta`(iii): not formalised for this
  representation), `thm:lk-main` (`LikThm`, the library's named tool) and the Markov bound at `(0,η₁)`.
* `cor_verify_all_51i`: `cor_verify_all_51g` ∧ `nlbetaN_near_hyps` ∧ `cor_verify_d_qumle`.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBeta

open MeasureTheory Filter Topology Set Metric GaussianLean GaussianLean.Skeleton MLEJets.Bridge
open GaussianLean.Skeleton.LK Matrix

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The tail rates are monotone in the exponent: `p ≤ p'`, `Aₙ ≥ 1` and `K^cA^{d−(2β₀−p')} → 0` give
`K^cA^{d−(2β₀−p)} → 0`. -/
lemma rate_mono {K A : ℕ → ℝ} {c β p p' : ℝ} (hK : ∀ n, 0 ≤ K n) (hA : ∀ᶠ n in atTop, 1 ≤ A n) (hp : p ≤ p')
    (h : Tendsto (fun n => K n ^ c * A n ^ ((d : ℝ) - (2 * β - p'))) atTop (𝓝 0)) :
    Tendsto (fun n => K n ^ c * A n ^ ((d : ℝ) - (2 * β - p))) atTop (𝓝 0) := by
  refine squeeze_zero' (hA.mono fun n hn => ?_) ?_ h
  · have := hK n
    have : (0:ℝ) ≤ A n := by linarith
    positivity
  · filter_upwards [hA] with n hn
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn (by linarith))
      (Real.rpow_nonneg (hK n) _)

namespace NlBetaFamily

variable {q r : ℕ} (P : NlBetaFamily q r d)

/-- **Near region of `prop:qumle`** (`pa-lem:verify` with the truncated `thm:lk-verify`, `L²` route): for the
noiseless β-model, the representation `toRepTr` with symbol derivatives `DrC`, `D2rN` and envelope `MeC` satisfies
on `𝒰ₙ × H` (convex): (F1), (F2), (F3), (F4), (F5), (E), (N), (B). Inputs: `ass:F`(i)–(ii) on `Θ_c × H` and the
nuisance bracket (`hN`, `hN2`, `w` measurable); a `c_sK^{-1/d}`-separated design of distinct points in a bounded
set; the cut `0 ≤ bₙ ≤ b̄`, `δ > 0`, `2β₀ − 4(2b̄+δ) > d`; a band `Aₙ → ∞` with `bₙlog(1+Aₙ) ≤ B_b` and
`K^{2β₀/d}Aₙ^{d−(2β₀−4(2b̄+δ))} → 0`; the balls in `𝒰ₙ` (`balls_calU`); `Δ → 0`,
`|Δ_β|(1 + log(1+Aₙ) + |Lₙ|) → 0` and `EigBdd Γ` (`nlbetaN_norming`); the (V3) clauses `hL2`, `hL4`. -/
theorem nlbetaN_near_hyps (hd : 0 < d) (L : ℕ → ℝ) (Kd : ℕ → ℕ) (x : ∀ n, Fin (Kd n) → E)
    (Δ : ℕ → Fin q → ℝ) {Θc : Set (Fin q → ℝ)} {H : Set (P2Vec r)} {w : Fin q → E → ℝ} {RΘ CF BH : ℝ}
    (hN : P.QuNearF Θc H w RΘ CF BH) {D2ℓ : (Fin q → ℝ) → P2Vec r → E → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ)}
    (hN2 : P.QuNearF2 Θc H w CF D2ℓ) (hwm : ∀ j, Measurable (w j))
    {cs : ℝ} (hcs : 0 < cs) (hx : ∀ n, Function.Injective (x n)) (hK : ∀ n, 1 ≤ Kd n)
    (hsep : ∀ n j k, j ≠ k → cs * (Kd n : ℝ) ^ (-(1 / (d : ℝ))) ≤ dist (x n j) (x n k))
    {Dset : Set E} (hDb : Bornology.IsBounded Dset) (hxD : ∀ n j, x n j ∈ Dset)
    (b : ℕ → ℝ) (hb0 : ∀ n, 0 ≤ b n) {bbar δ : ℝ} (hbbar : 0 ≤ bbar) (hδ : 0 < δ)
    (hs : (d : ℝ) < 2 * P.β0 - 4 * (2 * bbar + δ)) (hbn : ∀ᶠ n in atTop, b n ≤ bbar)
    (Atr : ℕ → ℝ) (hA : Tendsto Atr atTop atTop) {Bb : ℝ} (hbA : ∀ᶠ n in atTop, b n * Real.log (1 + Atr n) ≤ Bb)
    (hrate : Tendsto (fun n => (Kd n : ℝ) ^ (2 * P.β0 / d) *
      Atr n ^ ((d : ℝ) - (2 * P.β0 - 4 * (2 * bbar + δ)))) atTop (𝓝 0))
    (hball : ∀ T : ℝ, ∀ᶠ n in atTop, closedBall (0 : Fin q → ℝ) T ⊆ P.calU L Δ Θc b n)
    (hΔ : ∀ a, Tendsto (fun n => Δ n a) atTop (𝓝 0))
    (hΔβ : Tendsto (fun n => |Δ n P.iβ| * (1 + Real.log (1 + Atr n) + |L n|)) atTop (𝓝 0))
    {Γ : ℕ → Matrix (Fin q) (Fin q) ℝ} (hEig : EigBdd Γ)
    (hL2 : ∃ C' : ℝ, ∀ᶠ n in atTop, ∀ a, ∫⁻ ω, ENNReal.ofReal ((|Δ n a| * P.menvC w L n a ω) ^ 2)
      ∂(P.p1CovC L Kd x Δ).μT n ≤ ENNReal.ofReal C')
    (hL4 : ∀ a, Tendsto (fun n => ∫⁻ ω, ENNReal.ofReal ((|Δ n a| * P.menvC w L n a ω) ^ 4)
      ∂(P.p1CovC L Kd x Δ).μT n) atTop (𝓝 0))
    (Wh : (P.p1CovC L Kd x Δ).Whitening) (kl₁ kl₂ : ℕ → (Fin q → ℝ) → ℝ) :
    (∀ n, Convex ℝ (P.calU L Δ Θc b n)) ∧
    HF1 ((P.p1CovC L Kd x Δ).toRepTr Wh (P.DrC L Δ) (P.D2rN D2ℓ L Δ) (P.MeC w L Δ b (CsN RΘ CF BH))
      (P.calU L Δ Θc b) H kl₁ kl₂) (P.calU L Δ Θc b) H ∧
    HF2 ((P.p1CovC L Kd x Δ).toRepTr Wh (P.DrC L Δ) (P.D2rN D2ℓ L Δ) (P.MeC w L Δ b (CsN RΘ CF BH))
      (P.calU L Δ Θc b) H kl₁ kl₂) H ∧
    HF3 ((P.p1CovC L Kd x Δ).toRepTr Wh (P.DrC L Δ) (P.D2rN D2ℓ L Δ) (P.MeC w L Δ b (CsN RΘ CF BH))
      (P.calU L Δ Θc b) H kl₁ kl₂) ∧
    HF4 ((P.p1CovC L Kd x Δ).toRepTr Wh (P.DrC L Δ) (P.D2rN D2ℓ L Δ) (P.MeC w L Δ b (CsN RΘ CF BH))
      (P.calU L Δ Θc b) H kl₁ kl₂) Γ ∧
    HF5 ((P.p1CovC L Kd x Δ).toRepTr Wh (P.DrC L Δ) (P.D2rN D2ℓ L Δ) (P.MeC w L Δ b (CsN RΘ CF BH))
      (P.calU L Δ Θc b) H kl₁ kl₂) ∧
    HE ((P.p1CovC L Kd x Δ).toRepTr Wh (P.DrC L Δ) (P.D2rN D2ℓ L Δ) (P.MeC w L Δ b (CsN RΘ CF BH))
      (P.calU L Δ Θc b) H kl₁ kl₂) (P.calU L Δ Θc b) H ∧
    HN1 ((P.p1CovC L Kd x Δ).toRepTr Wh (P.DrC L Δ) (P.D2rN D2ℓ L Δ) (P.MeC w L Δ b (CsN RΘ CF BH))
      (P.calU L Δ Θc b) H kl₁ kl₂) (P.calU L Δ Θc b) H ∧
    HN2 ((P.p1CovC L Kd x Δ).toRepTr Wh (P.DrC L Δ) (P.D2rN D2ℓ L Δ) (P.MeC w L Δ b (CsN RΘ CF BH))
      (P.calU L Δ Θc b) H kl₁ kl₂) (P.calU L Δ Θc b) H ∧
    HB ((P.p1CovC L Kd x Δ).toRepTr Wh (P.DrC L Δ) (P.D2rN D2ℓ L Δ) (P.MeC w L Δ b (CsN RΘ CF BH))
      (P.calU L Δ Θc b) H kl₁ kl₂) H := by
  have hA1 : ∀ᶠ n in atTop, 1 ≤ Atr n := hA.eventually_ge_atTop 1
  have hK0 : ∀ n, (0 : ℝ) ≤ (Kd n : ℝ) := fun n => Nat.cast_nonneg _
  have hCs : 0 ≤ CsN RΘ CF BH := zero_le_one.trans (le_max_right _ _)
  have hp1 : 2 * bbar ≤ 4 * (2 * bbar + δ) := by linarith
  have hp2 : 2 * bbar + δ ≤ 4 * (2 * bbar + δ) := by linarith
  have hr1 := rate_mono (d := d) (β := P.β0) hK0 hA1 hp1 hrate
  have hr2 := rate_mono (d := d) (β := P.β0) hK0 hA1 hp2 hrate
  have hNB := hNB_tr Wh (P.DrC L Δ) (P.D2rN D2ℓ L Δ) (P.MeC w L Δ b (CsN RΘ CF BH)) (P.calU L Δ Θc b) H kl₁ kl₂
  refine ⟨fun n => P.convex_calU L Δ hN.conv b n,
    P.nlbetaN_hF1_calU hd L Kd x Δ hN hcs hx hK hsep b hb0 hbbar (by linarith) hbn Atr hA1 hbA hr1 Wh _ _ _ _ _,
    P.nlbetaN_hF2 hd L Kd x Δ hN hcs hx hK hsep b hb0 hbbar hδ (by linarith) hbn Atr hA1 hbA hr2 hball hΔ hΔβ Wh
      _ _ _ _,
    hF3_tr Wh _ _ _ _ _ _ _,
    P.nlbetaN_hF4 hd L Kd x Δ hN.w0 hN.w1 hwm hCs hcs hx hK hsep b hb0 hbbar hδ hs hbn Atr hA hbA hrate hΔ hΔβ
      hEig hL2 hL4 Wh _ _ _ _,
    hF5_tr Wh _ _ _ _ _ _ _ (P.nlbetaN_dens hd L Kd x Δ hDb hx hxD),
    P.nlbetaN_hE_calU L Kd x Δ hN hN2 b hb0 Wh kl₁ kl₂, hNB.1.1, hNB.1.2, hNB.2⟩

/-- **(P)** for the near region of `prop:qumle`: `Uₙ = 𝒰ₙ(Θ_n, b')` (the image of `Θ_near`) and
`𝒰ₙ = 𝒰ₙ(Θ_c, b)`. Convexity of `𝒰ₙ` and the cube clause `Uₙ⁺ ⊆ 𝒰ₙ` are proved (`convex_calU`, `cubeHull_calU`:
`Θ_n` keeps a margin `ρ` inside `Θ_c`, `b'ₙ + |Δ_β| ≤ bₙ`, `Δ → 0`, `Δ_βLₙ → 0`); the balls and the clauses on
`H`, `H₁` are inputs (the balls follow from `balls_calU`). -/
theorem nlbetaN_hypP (L : ℕ → ℝ) (Δ : ℕ → Fin q → ℝ) {Θn Θc : Set (Fin q → ℝ)} (hΘc : Convex ℝ Θc) {ρ : ℝ}
    (hρ : 0 < ρ) (hmargin : ∀ θ ∈ Θn, ball θ ρ ⊆ Θc) (b b' : ℕ → ℝ)
    (hbb : ∀ᶠ n in atTop, b' n + |Δ n P.iβ| ≤ b n)
    (hΔ : ∀ a, Tendsto (fun n => Δ n a) atTop (𝓝 0))
    (hβL : Tendsto (fun n => Δ n P.iβ * L n) atTop (𝓝 0))
    (hball : ∀ T : ℝ, ∀ᶠ n in atTop, closedBall (0 : Fin q → ℝ) T ⊆ P.calU L Δ Θc b n)
    (hUball : ∀ T : ℝ, ∀ᶠ n in atTop, closedBall (0 : Fin q → ℝ) T ⊆ P.calU L Δ Θn b' n)
    {H H₁ : Set (P2Vec r)} (hHc : IsCompact H) (hHcv : Convex ℝ H) (hη0 : P.η0 ∈ H)
    (hHi : (intrinsicInterior ℝ H).Nonempty) (hH₁ : H₁ ⊆ H) (hH₁c : IsClosed H₁) (hH₁n : H₁.Nonempty) :
    HypP (P.calU L Δ Θn b') (P.calU L Δ Θc b) H H₁ P.η0 := by
  have hev : ∀ᶠ n in atTop, ∀ a, |Δ n a| + 2 * |Δ n P.iβ * L n| < ρ := by
    rw [eventually_all]; intro a
    have h := ((hΔ a).abs.add ((hβL.abs).const_mul 2))
    rw [abs_zero, mul_zero, add_zero] at h
    exact h.eventually (gt_mem_nhds hρ)
  refine ⟨fun n => P.convex_calU L Δ hΘc b n, hball, hUball, ?_, hHc, hHcv, hη0, hHi, hH₁, hH₁c, hH₁n⟩
  filter_upwards [hbb, hev] with n h1 h2
  exact P.cubeHull_calU L Δ hmargin b b' n h1 h2

/-- **`prop:qumle`, maximum-likelihood clause** (conditional on (K), the far bound and `thm:lk-main`): for the
noiseless β-model on separated quasi-uniform designs, in centred coordinates, with the representation of the
near region (`nlbetaN_near_hyps`) and (P) (`nlbetaN_hypP`), every maximiser of the likelihood over `Uₙ × H₁`
satisfies `û = Γₙ⁻¹Zₙ + o_P(1)`. Named inputs beyond those of `nlbetaN_near_hyps` and `nlbetaN_hypP`:
`thm:lk-main` (`LikThm`), **(K)** on `Uₙ` (`prop:kl-ID` with truncation, `ass:nlbeta`(iv)), the **far bound**
(`thm:far-U`, `ass:nlbeta`(iii)), and the Markov bound at `(0,η₁)`. -/
theorem cor_verify_d_qumle [MeasurableSpace (P2Vec r)] {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (hd : 0 < d) (L : ℕ → ℝ) (Kd : ℕ → ℕ) (x : ∀ n, Fin (Kd n) → E)
    (Δ : ℕ → Fin q → ℝ) {Θn Θc : Set (Fin q → ℝ)} {H H₁ : Set (P2Vec r)} {w : Fin q → E → ℝ} {RΘ CF BH : ℝ}
    (hN : P.QuNearF Θc H w RΘ CF BH) {D2ℓ : (Fin q → ℝ) → P2Vec r → E → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ)}
    (hN2 : P.QuNearF2 Θc H w CF D2ℓ) (hwm : ∀ j, Measurable (w j))
    {cs : ℝ} (hcs : 0 < cs) (hx : ∀ n, Function.Injective (x n)) (hK : ∀ n, 1 ≤ Kd n)
    (hsep : ∀ n j k, j ≠ k → cs * (Kd n : ℝ) ^ (-(1 / (d : ℝ))) ≤ dist (x n j) (x n k))
    {Dset : Set E} (hDb : Bornology.IsBounded Dset) (hxD : ∀ n j, x n j ∈ Dset)
    (b b' : ℕ → ℝ) (hb0 : ∀ n, 0 ≤ b n) {bbar δ : ℝ} (hbbar : 0 ≤ bbar) (hδ : 0 < δ)
    (hs : (d : ℝ) < 2 * P.β0 - 4 * (2 * bbar + δ)) (hbn : ∀ᶠ n in atTop, b n ≤ bbar)
    (Atr : ℕ → ℝ) (hA : Tendsto Atr atTop atTop) {Bb : ℝ} (hbA : ∀ᶠ n in atTop, b n * Real.log (1 + Atr n) ≤ Bb)
    (hrate : Tendsto (fun n => (Kd n : ℝ) ^ (2 * P.β0 / d) *
      Atr n ^ ((d : ℝ) - (2 * P.β0 - 4 * (2 * bbar + δ)))) atTop (𝓝 0))
    {ρ : ℝ} (hρ : 0 < ρ) (hmargin : ∀ θ ∈ Θn, ball θ ρ ⊆ Θc) (hbb : ∀ᶠ n in atTop, b' n + |Δ n P.iβ| ≤ b n)
    (hball : ∀ T : ℝ, ∀ᶠ n in atTop, closedBall (0 : Fin q → ℝ) T ⊆ P.calU L Δ Θc b n)
    (hUball : ∀ T : ℝ, ∀ᶠ n in atTop, closedBall (0 : Fin q → ℝ) T ⊆ P.calU L Δ Θn b' n)
    (hHc : IsCompact H) (hHcv : Convex ℝ H) (hHi : (intrinsicInterior ℝ H).Nonempty) (hH₁ : H₁ ⊆ H)
    (hH₁c : IsClosed H₁) (hH₁n : H₁.Nonempty)
    (hΔ : ∀ a, Tendsto (fun n => Δ n a) atTop (𝓝 0))
    (hβL : Tendsto (fun n => Δ n P.iβ * L n) atTop (𝓝 0))
    (hΔβ : Tendsto (fun n => |Δ n P.iβ| * (1 + Real.log (1 + Atr n) + |L n|)) atTop (𝓝 0))
    (hL2 : ∃ C' : ℝ, ∀ᶠ n in atTop, ∀ a, ∫⁻ ω, ENNReal.ofReal ((|Δ n a| * P.menvC w L n a ω) ^ 2)
      ∂(P.p1CovC L Kd x Δ).μT n ≤ ENNReal.ofReal C')
    (hL4 : ∀ a, Tendsto (fun n => ∫⁻ ω, ENNReal.ofReal ((|Δ n a| * P.menvC w L n a ω) ^ 4)
      ∂(P.p1CovC L Kd x Δ).μT n) atTop (𝓝 0))
    (Wh : (P.p1CovC L Kd x Δ).Whitening) (kl₁ kl₂ : ℕ → (Fin q → ℝ) → ℝ)
    (X : Exper Ω q (P2Vec r)) (hX0 : X.η₀ = P.η0) (O : Opq Ω q (P2Vec r))
    (hEig : EigBdd (fun n => X.Γ n X.η₀))
    (hLK : LikThm X ((P.p1CovC L Kd x Δ).toRepTr Wh (P.DrC L Δ) (P.D2rN D2ℓ L Δ) (P.MeC w L Δ b (CsN RΘ CF BH))
      (P.calU L Δ Θc b) H kl₁ kl₂) O)
    (hKL : HK ((P.p1CovC L Kd x Δ).toRepTr Wh (P.DrC L Δ) (P.D2rN D2ℓ L Δ) (P.MeC w L Δ b (CsN RΘ CF BH))
      (P.calU L Δ Θc b) H kl₁ kl₂) (P.calU L Δ Θn b'))
    {U : ℕ → Set (Fin q → ℝ)} (hsub : ∀ n, P.calU L Δ Θn b' n ⊆ U n)
    (hfar : ∀ M : ℝ, Tendsto (fun n => Pb X X.η₀ n
      {ω | ∃ u ∈ U n \ P.calU L Δ Θn b' n, ∃ η ∈ H₁, -M ≤ X.L n u η ω}) atTop (𝓝 0))
    {η₁ : P2Vec r} (hη₁ : η₁ ∈ H₁)
    (hMarkov : ∀ n (M : ℝ), Pb X η₁ n {ω | X.L n 0 η₁ ω < -M} ≤ ENNReal.ofReal (Real.exp (-M)))
    {S : ∀ n, Ω n → (Fin q → ℝ) × P2Vec r} (hS : MaxSel X.L (Pb X X.η₀) U H₁ S) :
    ConvP (Pb X X.η₀) (fun n ω => ‖(S n ω).1 - (X.Γ n X.η₀)⁻¹ *ᵥ X.Z n X.η₀ ω‖) := by
  obtain ⟨-, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := P.nlbetaN_near_hyps hd L Kd x Δ hN hN2 hwm hcs hx hK hsep
    hDb hxD b hb0 hbbar hδ hs hbn Atr hA hbA hrate hball hΔ hΔβ hEig hL2 hL4 Wh kl₁ kl₂
  have hP : HypP (P.calU L Δ Θn b') (P.calU L Δ Θc b) H H₁ X.η₀ := by
    rw [hX0]
    exact P.nlbetaN_hypP L Δ hN.conv hρ hmargin b b' hbb hΔ hβL hball hUball hHc hHcv hN.η0mem hHi hH₁ hH₁c
      hH₁n
  have hAll : AllHyp X ((P.p1CovC L Kd x Δ).toRepTr Wh (P.DrC L Δ) (P.D2rN D2ℓ L Δ)
      (P.MeC w L Δ b (CsN RΘ CF BH)) (P.calU L Δ Θc b) H kl₁ kl₂) (P.calU L Δ Θn b') (P.calU L Δ Θc b) H H₁ :=
    ⟨hP, h1, h2, h3, h4, h5, h6, h7, h8, hKL, h9⟩
  exact mle_near_far_tr hLK hAll hsub hfar hη₁ hMarkov hS

end NlBetaFamily

end MLEJets.NlBeta

namespace MLEJets.Bridge

/-- **`cor:verify`, all parts, with the near region and the (conditional) maximum-likelihood clause of (d) with unknown
smoothness**: `cor_verify_all_51g` ∧ `nlbetaN_near_hyps` (the near region of `prop:qumle`, (F1)–(F5), (E), (N), (B)
on `𝒰ₙ × H`) ∧ `cor_verify_d_qumle` (`prop:qumle`'s expansion given (K), the far bound and `thm:lk-main`). -/
theorem cor_verify_all_51i.{u, v, w, y, z} :
    (type_of% @cor_verify_all_51g.{u, v, w, y, z}) ∧
      (type_of% @MLEJets.NlBeta.NlBetaFamily.nlbetaN_near_hyps) ∧
      (type_of% @MLEJets.NlBeta.NlBetaFamily.cor_verify_d_qumle) :=
  ⟨@cor_verify_all_51g, @MLEJets.NlBeta.NlBetaFamily.nlbetaN_near_hyps,
    @MLEJets.NlBeta.NlBetaFamily.cor_verify_d_qumle⟩

end MLEJets.Bridge
