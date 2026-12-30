import MLEJets.Bridge.ContrChaosRepQ51y
import MLEJets.Bridge.P1PropQumle51oLip

/-!
# the contrast nuisance remainder for `repQ`, derived

* `NlBetaFamily.contrNuisRem_repQ`: `ContrNuisRem (contrCov C A).toExper H₁` under `AllHyp` of the full data with
  `repQ` and the rates of `nuisDm_trace_tendsto_repQ` (chaos equicontinuity `contrChaosEqui_repQ` derived);
* `NlBetaFamily.contrNuisRem_repQ_paper`: the same at paper level (rates from `nlbetaN_norming`, `rates_paper`, as in
  `lkNuisRemPtK_repQ`), for the paper norming `ΔP` and cut `cutP (2C₀)`.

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

/-- **`ContrNuisRem` for the contrast data of `repQ` under `AllHyp`** (pointwise part and both equicontinuities
derived). -/
theorem contrNuisRem_repQ (hd : 0 < d) (L : ℕ → ℝ) (Kd : ℕ → ℕ) (x : ∀ n, Fin (Kd n) → E)
    (Δ : ℕ → Fin q → ℝ) (hx : ∀ n, Function.Injective (x n)) (Wh : (P.p1CovC L Kd x Δ).Whitening)
    (D2ℓ : (Fin q → ℝ) → P2Vec r → E → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ)) (γ : Fin q → ℝ) (b : ℕ → ℝ)
    (RΘ CF BH : ℝ) {Θc : Set (Fin q → ℝ)} {H H' : Set (P2Vec r)} (kl₁ kl₂ : ℕ → (Fin q → ℝ) → ℝ)
    (hN : P.QuNearF Θc H (fun j => GaussianLean.R1.wP (γ j)) RΘ CF BH)
    {γ' Cη : ℝ} {Dη : (Fin q → ℝ) → P2Vec r → E → (P2Vec r →L[ℝ] ℝ)}
    {D2η : (Fin q → ℝ) → P2Vec r → E → (P2Vec r →L[ℝ] P2Vec r →L[ℝ] ℝ)}
    {Dθη : (Fin q → ℝ) → P2Vec r → E → ((Fin q → ℝ) →L[ℝ] P2Vec r →L[ℝ] ℝ)}
    (hSB : P.QuNuisSB Θc H H' (fun j => GaussianLean.R1.wP (γ j)) γ' Cη Dη D2η Dθη) {K Dm : ℝ} (hK : 0 ≤ K)
    (hdec : ∀ θ ∈ Θc, ∀ η ∈ H, ∀ ω, |P.ℓ θ η ω - P.ℓ θ P.η0 ω| ≤ K * GaussianLean.R1.wP γ' ω)
    (hDm : ∀ η ∈ H, ‖η - P.η0‖ ≤ Dm)
    (hdens : ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ n ω, (P.p1CovC L Kd x Δ).DT n ω ≤ ENNReal.ofReal C₀)
    (hΔ : ∀ a, Tendsto (fun n => Δ n a) atTop (𝓝 0)) (hΔL : Tendsto (fun n => Δ n P.iβ * L n) atTop (𝓝 0))
    {cs : ℝ} (hcs : 0 < cs) (hK1 : ∀ n, 1 ≤ Kd n)
    (hsep : ∀ n j k, j ≠ k → cs * (Kd n : ℝ) ^ (-(1 / (d : ℝ))) ≤ dist (x n j) (x n k))
    {pbar bbar : ℝ} (hbbar : 0 ≤ bbar) (hpb : 2 * bbar ≤ pbar) (hs : (d : ℝ) < 2 * P.β0 - pbar)
    (hbn : ∀ᶠ n in atTop, b n ≤ bbar) (Atr : ℕ → ℝ) (hA1 : ∀ᶠ n in atTop, 1 ≤ Atr n)
    (hrate : Tendsto (fun n => (Kd n : ℝ) ^ (2 * P.β0 / d) * Atr n ^ ((d : ℝ) - (2 * P.β0 - pbar))) atTop (𝓝 0))
    (hΔA : Tendsto (fun n => Δ n P.iβ * Real.log (1 + Atr n)) atTop (𝓝 0)) (hb0 : Tendsto b atTop (𝓝 0))
    {k : ℕ → ℕ} (A : ∀ n, Matrix (Fin (Kd n)) (Fin (k n)) ℝ) (hA : ∀ n, Function.Injective (A n).mulVec)
    (U 𝒰 : ℕ → Set (Fin q → ℝ)) (Ha H₁ : Set (P2Vec r))
    (hAll : AllHyp ((P.p1CovC L Kd x Δ).toCovData hx (P.p1CovC_pos L Kd x Δ) (P.DrC L Δ)).toExper
      (P.repQ L Kd x Δ Wh D2ℓ (fun j => GaussianLean.R1.wP (γ j)) b RΘ CF BH Θc H kl₁ kl₂) U 𝒰 Ha H₁)
    {s' bbar' : ℝ} (hs' : (d : ℝ) < s') (hsb' : 4 * bbar' ≤ 2 * γ' - s') (hb' : ∀ᶠ n in atTop, b n ≤ bbar') :
    ContrNuisRem (contrCov ((P.p1CovC L Kd x Δ).toCovData hx (P.p1CovC_pos L Kd x Δ) (P.DrC L Δ)) A hA).toExper H₁ :=
  P.contrNuisRem_repQ_of_chaosEqui hd L Kd x Δ hx Wh D2ℓ γ b RΘ CF BH kl₁ kl₂ hN (hSB := hSB) (hK := hK)
    (hdec := hdec) (hDm := hDm) (hdens := hdens) (hΔ := hΔ) (hΔL := hΔL) (hcs := hcs) (hK1 := hK1) (hsep := hsep)
    (hbbar := hbbar) (hpb := hpb) (hs := hs) (hbn := hbn) (Atr := Atr) (hA1 := hA1) (hrate := hrate) (hΔA := hΔA)
    (hb0 := hb0) (A := A) (hA := hA) U 𝒰 Ha H₁ hAll
    (P.contrChaosEqui_repQ L Kd x Δ hx Wh D2ℓ γ b RΘ CF BH kl₁ kl₂ hN hSB hK hdec hs' hsb' hdens hb' A hA
      U 𝒰 Ha H₁ hAll)

/-- **`ContrNuisRem` for the contrast data of `repQ`, paper level**: from `AllHyp` of the full data (paper norming,
cut `cutP (2C₀)`) and the paper hypotheses of `lkNuisRemPtK_repQ`. -/
theorem contrNuisRem_repQ_paper [MeasurableSpace (P2Vec r)] (hd : 1 ≤ d) (L : ℕ → ℝ) (Kd : ℕ → ℕ) (x : ∀ n, Fin (Kd n) → E)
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
    {Θc : Set (Fin q → ℝ)} {H H' : Set (P2Vec r)} {RΘ CF BH : ℝ}
    (hN : P.QuNearF Θc H (fun j => GaussianLean.R1.wP (γ j)) RΘ CF BH) (hHc : IsCompact H)
    {γ' Cη : ℝ} {Dη : (Fin q → ℝ) → P2Vec r → E → (P2Vec r →L[ℝ] ℝ)}
    {D2η : (Fin q → ℝ) → P2Vec r → E → (P2Vec r →L[ℝ] P2Vec r →L[ℝ] ℝ)}
    {Dθη : (Fin q → ℝ) → P2Vec r → E → ((Fin q → ℝ) →L[ℝ] P2Vec r →L[ℝ] ℝ)}
    (hSB : P.QuNuisSB Θc H H' (fun j => GaussianLean.R1.wP (γ j)) γ' Cη Dη D2η Dθη)
    (Wh : (P.p1CovC L Kd x (P.ΔP L Kd x hx)).Whitening)
    (D2ℓ : (Fin q → ℝ) → P2Vec r → E → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ)) {C0 : ℝ} (hC0 : 0 < C0)
    {k : ℕ → ℕ} (A : ∀ n, Matrix (Fin (Kd n)) (Fin (k n)) ℝ) (hA : ∀ n, Function.Injective (A n).mulVec)
    (U 𝒰 : ℕ → Set (Fin q → ℝ)) (Ha H₁ : Set (P2Vec r))
    (hAll : AllHyp ((P.p1CovC L Kd x (P.ΔP L Kd x hx)).toCovData hx (P.p1CovC_pos L Kd x (P.ΔP L Kd x hx)) (P.DrC L (P.ΔP L Kd x hx))).toExper
      (P.repQ L Kd x (P.ΔP L Kd x hx) Wh D2ℓ (fun j => GaussianLean.R1.wP (γ j)) (cutP (2 * C0) L) RΘ CF BH Θc H
        (P.klG1 L Kd x hx) (P.klG2 L Kd x hx)) U 𝒰 Ha H₁) :
    ContrNuisRem (contrCov ((P.p1CovC L Kd x (P.ΔP L Kd x hx)).toCovData hx (P.p1CovC_pos L Kd x (P.ΔP L Kd x hx)) (P.DrC L (P.ΔP L Kd x hx))) A hA).toExper H₁ := by
  have hd0 : 0 < d := hd
  obtain ⟨-, hΔa, -, -, hβA⟩ := P.nlbetaN_norming hd L Kd x hx Lω hCL hLd hLb γ hγ hsdiff hsenv hsgrad hβgrad hgr
    hbl hDb hxD hK₂ hK hfill hcs hsep hL
  have hΔnn : ∀ n a, 0 ≤ (P.ΔP L Kd x hx) n a := fun n a => by simp only [ΔP]; positivity
  obtain ⟨-, hbn, hbb, hs, hApow, -, hrate, hβlog, hβL, -⟩ :=
    P.rates_paper hd0 L Kd hK hK1 hL (fun n => (P.ΔP L Kd x hx) n P.iβ) (fun n => hΔnn n P.iβ) hβA hC0
  obtain ⟨Dm, hDm'⟩ := (hHc.isBounded.sub (Bornology.isBounded_singleton (x := P.η0))).exists_norm_le
  have hDm : ∀ η ∈ H, ‖η - P.η0‖ ≤ max Dm 0 := fun η hη =>
    (hDm' _ (Set.sub_mem_sub hη rfl)).trans (le_max_left _ _)
  have hCη : 0 ≤ Cη := by
    have h := (norm_nonneg _).trans (hSB.dη_bd P.ϑ0 hN.mem0 P.η0 (hSB.sub' hN.η0mem) 0)
    have : 0 < GaussianLean.R1.wP γ' (0 : E) := by unfold GaussianLean.R1.wP; positivity
    exact nonneg_of_mul_nonneg_left h this
  have hdec := hSB.decay P hN.η0mem hDm
  have hA1 : ∀ᶠ n in atTop, 1 ≤ ((Kd n : ℝ) ^ A0P P.β0 d) := hApow.eventually (eventually_ge_atTop 1)
  have hΔA : Tendsto (fun n => (P.ΔP L Kd x hx) n P.iβ * Real.log (1 + (Kd n : ℝ) ^ A0P P.β0 d)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hβlog
    filter_upwards [hA1] with n hA
    have hl : 0 ≤ Real.log (1 + (Kd n : ℝ) ^ A0P P.β0 d) := Real.log_nonneg (by linarith)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hl]
    have := abs_nonneg (L n)
    nlinarith [abs_nonneg ((P.ΔP L Kd x hx) n P.iβ)]
  have hγ' := hSB.γ'_gt
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd0
  have hbbar0 : 0 < (γ' - d / 2) / 4 := by linarith
  have hb : ∀ᶠ n in atTop, cutP (2 * C0) L n ≤ (γ' - d / 2) / 4 :=
    ((cutP_tendsto_zero hd0 L Kd hK hL (2 * C0)).eventually (gt_mem_nhds hbbar0)).mono fun n hn => hn.le
  exact P.contrNuisRem_repQ hd0 L Kd x (P.ΔP L Kd x hx) hx Wh D2ℓ γ (cutP (2 * C0) L) RΘ CF BH
    (P.klG1 L Kd x hx) (P.klG2 L Kd x hx) hN hSB (mul_nonneg hCη (le_max_right _ _)) hdec hDm
    (P.nlbetaN_dens hd0 L Kd x _ hDb hx hxD) hΔa hβL hcs hK1 hsep hbb.le (by linarith) hs hbn _ hA1 hrate hΔA
    (cutP_tendsto_zero hd0 L Kd hK hL (2 * C0)) A hA U 𝒰 Ha H₁ hAll
    (s' := γ' + d / 2) (bbar' := (γ' - d / 2) / 4) (by linarith) (by linarith) hb

end NlBetaFamily

end MLEJets.NlBeta
