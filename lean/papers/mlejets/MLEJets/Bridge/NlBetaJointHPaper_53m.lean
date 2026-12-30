import MLEJets.Bridge.NlBetaFieldJ_53m
import MLEJets.Bridge.NlBetaNoisyJointH_52u
import MLEJets.Bridge.MaternNlBetaC_53m

/-!
# `prop:nlbeta`(c) with the nuisance maximised over a compact `H`, general family

Paper: `supp/part2.tex`, `ass:nlbeta`(i) ("the nuisance satisfies the bounds of Section `sec:nuggetlan` uniformly"),
`sec:nuggetlan` (the nuisance satisfies `ass:scorebounds` on `U × H'`), `supp/notation.tex` `ass:scorebounds`
(`|∂_η log f| ≤ C w_{γ'}` on `U × H'`), `prop:nlbeta`(c) with `H₁ = H`.

* **`NlBetaAssH_53m`**: the package extension. `NlBetaAss_52m` bounds the nuisance score only at `ϑ₀` (field `nuis`,
  `NuisScoreBound`); `ass:scorebounds` bounds it on `U × H'` with `U ⊇ Θ'` the parameter neighbourhood, i.e. jointly
  in `(ϑ, η)`. The extension adds exactly this bound: `‖∇_η ℓ(ϑ,η,ω)‖ ≤ C w_{γ'}(ω)` on `Θ' × H'`.
* `NlBetaAssH_53m.etaDecay_53m`: the uniform-in-`ϑ` nuisance bracket `|ℓ(ϑ,η,ω) − ℓ(ϑ,η₀,ω)| ≤ C R_H w_{γ'}(ω)` on
  `Θ' × H'` (mean value inequality on the convex `H'`); `etaScore_log_53m`: the log form
  `‖∇_η ℓ‖ ≤ max C 0 · (1 + log(1+|ω|))` (since `w_{γ'} ≤ 1`).
* **`nlbeta_c_jointH_paper_53m`**: every joint maximiser over the raw `Θ × H × S` expands, for a general family, from
  `NlBetaAssH_53m`, `QuNearF3w`, `ass:infoeps`, locations in a bounded set and a quasi-uniform design, plus the four
  uniform-in-`η` inputs (FarH), (d3H), `hdiff`, (ChH) of 52u. Compared with `nlbeta_c_jointH_52u`, the field bound
  (ID1) is derived (`nlbeta_field_J_53m`, the 53c chain with the field bound as conclusion).
* **`maternOn_nlBetaAssH_53m`**: the extension holds for every Matérn family (`MaternOn_52t`): the log-density does
  not depend on the nuisance on `Θ'`, so its `η`-derivative is `0`. With 53h's `famW_nlBetaAss`
  (`famW_nlBetaAssH_53m`) the extended package is satisfiable; for Matérn the joint conclusion itself is
  `R53m.matern_nlbeta_c_d4_jointH_paper_53m`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBeta

open MeasureTheory Filter Topology Set Metric GaussianLean GaussianLean.Skeleton MLEJets.Bridge
open GaussianLean.L2Compression ProbabilityTheory GaussianLean.Taper
open AsymptoticStats (UnifQuadApproxOn)
open MLEJets.Bridge.P1ScoreFamily (jetΔ nc)
open scoped ENNReal Matrix

variable {d : ℕ}

namespace NlBetaFamily

variable {q r : ℕ} (P : NlBetaFamily q r d)

/-- **The package extension for the nuisance over `H`**: `ass:nlbeta` (`NlBetaAss_52m`) together with the nuisance
score bound of `ass:scorebounds` on `Θ' × H'` (not only at `ϑ₀`): `‖∇_η ℓ(ϑ,η,ω)‖ ≤ C w_{γ'}(ω)`. -/
structure NlBetaAssH_53m (Θ Θ' : Set (Fin q → ℝ)) (H H' : Set (P2Vec r)) (βlo βhi : ℝ) (γ : Fin q → ℝ)
    (γ' : ℝ) (D2ℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ))
    (c C : ℝ) : Prop where
  base : P.NlBetaAss_52m Θ Θ' H H' βlo βhi γ γ' D2ℓ c C
  etaScore : ∀ θ ∈ Θ', ∀ η ∈ H', ∀ ω : EuclideanSpace ℝ (Fin d), ∃ G : P2Vec r →L[ℝ] ℝ,
    HasFDerivWithinAt (fun e => P.ℓ θ e ω) G H' η ∧ ‖G‖ ≤ C * GaussianLean.R1.wP γ' ω

variable {P} {Θ Θ' : Set (Fin q → ℝ)} {H H' : Set (P2Vec r)} {βlo βhi : ℝ} {γ : Fin q → ℝ} {γ' c C : ℝ}
  {D2ℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ)}

/-- **The nuisance bracket, uniformly in `ϑ ∈ Θ'`**: `|ℓ(ϑ,η,ω) − ℓ(ϑ,η₀,ω)| ≤ C R_H w_{γ'}(ω)` on `Θ' × H'`. -/
theorem NlBetaAssH_53m.etaDecay_53m (h : P.NlBetaAssH_53m Θ Θ' H H' βlo βhi γ γ' D2ℓ c C) :
    ∃ RH : ℝ, ∀ θ ∈ Θ', ∀ η ∈ H', ∀ ω : EuclideanSpace ℝ (Fin d),
      |P.ℓ θ η ω - P.ℓ θ P.η0 ω| ≤ C * RH * GaussianLean.R1.wP γ' ω := by
  obtain ⟨Cη, RH, hN⟩ := h.base.nuis
  refine ⟨RH, fun θ hθ η hη ω => ?_⟩
  classical
  choose G hG hGb using fun e he => h.etaScore θ hθ e he ω
  have hmv := hN.convex.norm_image_sub_le_of_norm_hasFDerivWithin_le (f := fun e => P.ℓ θ e ω)
    (f' := fun e => if he : e ∈ H' then G e he else 0) (C := C * GaussianLean.R1.wP γ' ω)
    (fun e he => by simpa [he] using hG e he) (fun e he => by simpa [he] using hGb e he) hN.mem hη
  rw [Real.norm_eq_abs] at hmv
  have hC : 0 ≤ C * GaussianLean.R1.wP γ' ω := (norm_nonneg _).trans (hGb _ hN.mem)
  calc _ ≤ C * GaussianLean.R1.wP γ' ω * ‖η - P.η0‖ := hmv
    _ ≤ C * GaussianLean.R1.wP γ' ω * RH := mul_le_mul_of_nonneg_left (hN.bd η hη) hC
    _ = C * RH * GaussianLean.R1.wP γ' ω := by ring

/-- **The log form of the extension**: `‖∇_η ℓ(ϑ,η,ω)‖ ≤ max C 0 · (1 + log(1+|ω|))` on `Θ' × H'` (the form used by the
far-region cells in `η`, as the `ϑ`-score bound in 53h's (FR1)). -/
theorem NlBetaAssH_53m.etaScore_log_53m (h : P.NlBetaAssH_53m Θ Θ' H H' βlo βhi γ γ' D2ℓ c C) :
    ∀ θ ∈ Θ', ∀ η ∈ H', ∀ ω : EuclideanSpace ℝ (Fin d), ∃ G : P2Vec r →L[ℝ] ℝ,
      HasFDerivWithinAt (fun e => P.ℓ θ e ω) G H' η ∧ ‖G‖ ≤ max C 0 * (1 + Real.log (1 + ‖ω‖)) := by
  obtain ⟨Cη, RH, hN⟩ := h.base.nuis
  have hγ0 : 0 ≤ γ' := by have := (Nat.cast_nonneg d : (0 : ℝ) ≤ d); linarith [hN.gt]
  intro θ hθ η hη ω
  obtain ⟨G, hG, hGb⟩ := h.etaScore θ hθ η hη ω
  refine ⟨G, hG, hGb.trans ?_⟩
  have hw0 : 0 ≤ GaussianLean.R1.wP γ' ω := by unfold GaussianLean.R1.wP; positivity
  have hw1 : GaussianLean.R1.wP γ' ω ≤ 1 := by
    unfold GaussianLean.R1.wP
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg ω]) (by linarith)
  have hl : 0 ≤ Real.log (1 + ‖ω‖) := Real.log_nonneg (by linarith [norm_nonneg ω])
  calc C * GaussianLean.R1.wP γ' ω ≤ max C 0 * GaussianLean.R1.wP γ' ω :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) hw0
    _ ≤ max C 0 * 1 := mul_le_mul_of_nonneg_left hw1 (le_max_right _ _)
    _ ≤ max C 0 * (1 + Real.log (1 + ‖ω‖)) := mul_le_mul_of_nonneg_left (by linarith) (le_max_right _ _)

variable (P)
variable (D2ℓ) (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (σ0sq : ℝ)
  (hσ : 0 < σ0sq)

set_option maxHeartbeats 8000000 in
/-- **`prop:nlbeta`(c), joint maximisation over the compact `H`, general family** (`H₁ = H`): every exact joint
maximiser of the likelihood over the raw `Θ × H × S` expands, `Δₙ⁻¹(ϑ̂ − ϑ₀) = Γₙ⁻¹Zₙ(η₀) + o_P(1)`, under the
extended package `NlBetaAssH_53m`, `ass:F`(iii) at every point (`QuNearF3w`), `ass:infoeps`, locations in a bounded
set and a quasi-uniform design (`prop:nlorders`: fill distance `≤ C_h max(Kₙ,1)^{-1/d}` on `D₂`, LPR degree `m`),
and the four uniform-in-`η` inputs of `thm:far-U` that remain: (FarH), (d3H), `hdiff`, (ChH). The field bound (ID1)
of `nlbeta_c_jointH_52u` is derived (`nlbeta_field_J_53m`). -/
theorem nlbeta_c_jointH_paper_53m (h : P.NlBetaAssH_53m Θ Θ' H H' βlo βhi γ γ' D2ℓ c C)
    {CG : ℝ} (hF3 : P.QuNearF3w Θ' γ CG)
    {S : Set ℝ} (hS : S ∈ 𝓝 σ0sq) {κ0 : ℝ} (hSκ : ∀ s ∈ S, |Real.log (s / σ0sq)| ≤ κ0)
    (hLn : ∀ n, L n = Lsc P.β0 (K n)) (hK : Tendsto K atTop atTop) :
    ∃ Cs0 : ℝ, ∀ Cs κ : ℝ, Cs0 ≤ Cs → κ0 < κ →
    ∀ (A0 : P2Atoms (q + 1) r K) (wN : ℝ → ℝ) (Cn : ℝ), (∀ t, 0 ≤ wN t) → 0 ≤ Cn →
    1 ≤ d → ∀ {D : Set (EuclideanSpace ℝ (Fin d))}, Bornology.IsBounded D → (∀ n j, xd n j ∈ D) →
    P.NlBetaInfoEps_52u L K xd σ0sq (fun j => GaussianLean.R1.wP (γ j)) →
    ∀ {D₂ : Set (EuclideanSpace ℝ (Fin d))}, (interior D₂).Nonempty → ∀ (m : ℕ), d ≤ m →
    2 * P.β0 < 2 * (m : ℝ) + 2 → closeExp d m < 1 - d / (2 * P.β0) → ∀ {Ch : ℝ}, 0 < Ch →
    (∀ᶠ n in atTop, ∀ y ∈ D₂, ∃ i, dist (xd n i) y ≤ Ch * max (K n : ℝ) 1 ^ (-(1 / (d : ℝ)))) →
    let hc := (P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).isCovModel
      ((P.atomsG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq)
        σ0sq hσ κ Cs A0 wN Cn).withL2Local (P.noisyRepB_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd
          (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ (fun n => max (2 * 2 / L n) 0) κ Cs) d)
    let M := P.modelG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd (P.natΔ L K xd σ0sq)
      (P.natΔ_pos L K xd σ0sq) σ0sq hσ κ Cs A0 wN Cn
    let U := P.noisyRawSet_52m L (P.natΔ L K xd σ0sq) σ0sq Θ S
    -- (FarH)
    P2FarBound M (P2far M (Fin.castSucc P.iβ) L 2 U H) →
    -- (d3H)
    UnifQuadApproxOn (GaussianLean.Skeleton.LK.Pb hc.cov.toExper hc.cov.toExper.η₀)
      (fun n u η ω => hc.cov.toExper.L n u η ω - hc.cov.toExper.L n 0 η ω)
      (fun n => hc.cov.toExper.Z n hc.cov.toExper.η₀) (fun n => hc.cov.toExper.Γ n hc.cov.toExper.η₀) H →
    -- the Hilbert–Schmidt nuisance bound
    ∀ {Cd : ℝ}, (∀ᶠ n in atTop, ∀ u ∈ P2near M (Fin.castSucc P.iβ) L 2 U n, ∀ η ∈ H,
      ((hc.cov.Ef n u.ofLp η - hc.cov.Ef n u.ofLp hc.cov.η₀) *
        (hc.cov.Ef n u.ofLp η - hc.cov.Ef n u.ofLp hc.cov.η₀)).trace ≤ Cd) →
    -- (ChH)
    (∀ {c' : ℝ}, 0 < c' → ∀ {ε' : ℝ≥0∞}, 0 < ε' → ∃ T : ℝ, ∀ᶠ n in atTop,
      multivariateGaussian 0 (hc.cov.Sig n 0 hc.cov.η₀) {y | ∃ u ∈ {u : Fin (q + 1) → ℝ | WithLp.toLp 2 u ∈
        P2near M (Fin.castSucc P.iβ) L 2 U n}, T < ‖u‖ ∧ ∃ η ∈ H, c' * ‖u‖ ^ 2 ≤
          |(1 / 2) * (quadForm ((hc.cov.wh n hc.cov.η₀)ᵀ * hc.cov.chaosMat n u η * hc.cov.wh n hc.cov.η₀) y -
            (hc.cov.chaosMat n u η).trace)|} ≤ ε') →
    ∀ uh eh, M.IsMax M.L U H uh eh → M.Expand uh P.η0 := by
  obtain ⟨Cs0, hF⟩ := P.nlbeta_field_J_53m L K xd D2ℓ σ0sq hσ h.base hF3 hS hSκ hLn hK
  refine ⟨Cs0, ?_⟩
  intro Cs κ hCs hκ A0 wN Cn hwN hCn hd D hD hxD hIE D₂ hD₂ m hmd hβm hm Ch hCh hfill
  obtain ⟨c₁, C₁, ε, hc₁, hε, hε0, hfield⟩ := hF Cs κ hCs hκ A0 wN Cn hwN hCn hd hD hxD hIE hD₂ m hmd hβm hm hCh
    hfill
  exact P.nlbeta_c_jointH_52u D2ℓ L K xd σ0sq hσ h.base hS hSκ hLn hK Cs κ hκ A0 wN Cn hd hD hxD hIE hc₁ hε hε0
    hfield

end NlBetaFamily

end MLEJets.NlBeta

namespace MLEJets.Bridge.MaternNlBetaR53m

open MeasureTheory Filter Topology Set GaussianLean MLEJets.NlBeta MLEJets.NlBeta.NlBetaFamily
open MLEJets.Bridge.MaternNlBetaR52t GaussianLean.Skeleton

variable {d : ℕ}

/-- **The package extension holds for every Matérn family**: on `Θ'` the log-density does not depend on the
nuisance (`MaternOn_52t.ell`), so `∇_η ℓ = 0`. -/
theorem maternOn_nlBetaAssH_53m {r : ℕ} {P : NlBetaFamily 3 r d} {Θ Θ' : Set (Fin 3 → ℝ)} {H H' : Set (P2Vec r)}
    {βlo βhi : ℝ} {γ : Fin 3 → ℝ} {γ' c C : ℝ}
    {D2ℓ : (Fin 3 → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → Fin 3 → ((Fin 3 → ℝ) →L[ℝ] ℝ)}
    (hM : MaternOn_52t P Θ') (h : P.NlBetaAss_52m Θ Θ' H H' βlo βhi γ γ' D2ℓ c C) :
    P.NlBetaAssH_53m Θ Θ' H H' βlo βhi γ γ' D2ℓ c C := by
  refine ⟨h, fun θ hθ η hη ω => ⟨0, ?_, ?_⟩⟩
  · have e : (fun e => P.ℓ θ e ω) = fun _ => mEll θ ω := funext fun e => hM.ell θ hθ e ω
    rw [e]
    exact hasFDerivWithinAt_const _ _ _
  · rw [norm_zero]
    have h2 := h.twoSided θ hθ η hη ω
    have hp : 0 < (1 + ‖ω‖) ^ (-(2 * θ P.iβ)) := Real.rpow_pos_of_pos (by positivity) _
    have hC : 0 ≤ C := by
      by_contra hneg
      have : C * (1 + ‖ω‖) ^ (-(2 * θ P.iβ)) < 0 := mul_neg_of_neg_of_pos (lt_of_not_ge hneg) hp
      linarith [Real.exp_pos (P.ℓ θ η ω), h2.2]
    have hw : 0 ≤ GaussianLean.R1.wP γ' ω := by unfold GaussianLean.R1.wP; positivity
    positivity

/-- **The extended package is satisfiable**: the Matérn instance `famW` of 53h (`d ≥ 4`). -/
theorem famW_nlBetaAssH_53m (hd4 : 4 ≤ d) (hd : 1 ≤ d) :
    ∃ c : ℝ, (MaternNlBetaR53h.famW hd).NlBetaAssH_53m (MaternNlBetaR53h.thWb d)
      (MaternNlBetaR53h.thW d) {0} {0} ((d : ℝ) - 1 / 8) ((d : ℝ) + 1) (fun _ => 2) d
      (fun θ _ ω a => mD2ℓ θ ω a) c (MaternNlBetaR53h.CW d) := by
  obtain ⟨c, h⟩ := MaternNlBetaR53h.famW_nlBetaAss hd4
  exact ⟨c, maternOn_nlBetaAssH_53m (MaternNlBetaR53h.famW_maternOn hd) h⟩

end MLEJets.Bridge.MaternNlBetaR53m
