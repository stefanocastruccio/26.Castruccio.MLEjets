import MLEJets.Bridge.NlBetaRptLan_53v

/-!
# (Rpt) discharged — `prop:nlbeta`(c) jointly over a compact `H`, general family, with (FarH) the only
named input

Paper: `supp/part2.tex` l.538 (ML over `Θ × H₁ × S`, `H₁ = H` compact), l.572–574 (`prop:nlbeta`(c)),
l.69–72 (`thm:lk-main`(c1)–(c4) at every `η ∈ H`); `supp/tool_lik.tex` l.300–320 (Steps 2–3 of `thm:lk-main`(d)).

* **`nuisRem_M_53v`**: the nuisance remainder `Rₙ(u,η) = Lₙ(u,η) − Lₙ(0,η) − (Lₙ(u,η₀) − Lₙ(0,η₀))` at fixed
  `(u,η)`, `η ∈ H`, tends to `0` in `P₀`-probability (natural norming, ass:infoeps): `lan_eta_53v` (LAN at `η`),
  `nlbeta_lan_53l` (LAN at `η₀`), `nlbeta_stab_eta_nat_ev_52u` ((c1)–(c3)); the LAN remainder at `η` is a stage
  statistic and moves to `P₀` by contiguity (as 52c's `affModelK_nuisRem_M_52c`).
* **`nuisRem_pt_53v`**: (Rpt) in the coordinates of the covariance data of any atoms of the model.
* **`nlbeta_c_jointH_paper_53v`**: `nlbeta_c_jointH_paper_Rpt_53o` with (Rpt) derived. **Named input: (FarH) only.**

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBeta

open MeasureTheory Filter Topology Set Metric GaussianLean GaussianLean.Skeleton MLEJets.Bridge
open GaussianLean.L2Compression GaussianLean.L2Noisy GaussianLean.Taper
open AsymptoticStats (ConvP)
open scoped InnerProductSpace

variable {d : ℕ}

namespace NlBetaFamily

variable {q r : ℕ} (P : NlBetaFamily q r d)
  (D2ℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ))
  (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (σ0sq : ℝ) (hσ : 0 < σ0sq)

set_option maxHeartbeats 4000000 in
/-- **The nuisance remainder at a fixed `(u,η)`, `η ∈ H`, tends to `0` under `P₀`** (general family, natural
norming, ass:infoeps; the general-family `affModelK_nuisRem_M_52c`). -/
theorem nuisRem_M_53v {Θ Θ' : Set (Fin q → ℝ)} {H H' : Set (P2Vec r)} {βlo βhi : ℝ}
    {γ : Fin q → ℝ} {γ' c C : ℝ} (h : P.NlBetaAss_52m Θ Θ' H H' βlo βhi γ γ' D2ℓ c C)
    (hLn : ∀ n, L n = Lsc P.β0 (K n)) (hK : Tendsto K atTop atTop)
    (hIE : P.NlBetaInfoEps_52u L K xd σ0sq (fun j => GaussianLean.R1.wP (γ j)))
    (A : P2Atoms (q + 1) r K) (hd : 1 ≤ d) {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D)
    (hxD : ∀ n j, xd n j ∈ D) (u : P2Vec (q + 1)) {η : P2Vec r} (hη : η ∈ H) :
    let M := (P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toModel A
    ConvP (Ω := fun _ => M.Ω) (fun _ => M.QM M.η0)
      (fun n ω => M.L n u η ω - M.L n 0 η ω - (M.L n u M.η0 ω - M.L n 0 M.η0 ω)) := by
  intro M
  set G := (P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toGauss with hG
  have hγj : ∀ j, 0 ≤ γ j ∧ 2 * γ j ≤ d := fun j => ⟨h.γ_nonneg j, by linarith [h.γ_le j]⟩
  obtain ⟨hΔj, hβL, -⟩ := P.nlbeta_infoEps_rates_52u (L := L) (K := K) (xd := xd) (σ0sq := σ0sq) (hσ := hσ)
    hd γ hγj hLn hK hIE
  have hω := P.hω_of_infoEps_52u (L := L) (K := K) (σ0sq := σ0sq) (hσ := hσ) (xd := xd) hd γ hγj hLn hK hIE
  have hnz := P.natΔ_noise L K xd σ0sq hσ hd hD hxD A hK
  have hΔ0 : ∀ a, Tendsto (fun n => P.natΔ L K xd σ0sq n a) atTop (𝓝 0) := by
    intro a
    induction a using Fin.lastCases with
    | last => exact hnz.2
    | cast i => exact hΔj i
  obtain ⟨hΓ, hZ, hcon, -⟩ := P.nlbeta_stab_eta_nat_ev_52u D2ℓ L K xd σ0sq hσ h hLn hK A hd hD hxD one_pos
    hΔj hβL hω hη
  have hLAN : M.LAN η := P.lan_eta_53v L K xd σ0sq hσ D2ℓ h hLn hK (P.natΔ L K xd σ0sq)
    (P.natΔ_pos L K xd σ0sq) hΔ0 hβL hnz hω A hD hxD hη
  have hLAN0 : M.LAN M.η0 := P.nlbeta_lan_53l L K xd σ0sq hσ D2ℓ h hLn hK hIE A hd hD hxD
  have hbdd : ∃ T, ∀ n : ℕ, ‖(fun _ : ℕ => u) n‖ ≤ T := ⟨‖u‖, fun _ => le_rfl⟩
  set Aη : ℕ → M.Ω → ℝ := fun n ω => M.L n u η ω - M.L n 0 η ω -
    (inner ℝ u (M.Z n η ω) - (1 / 2) * P2qf (M.Γn n η) u) with hAη
  set A0' : ℕ → M.Ω → ℝ := fun n ω => M.L n u M.η0 ω - M.L n 0 M.η0 ω -
    (inner ℝ u (M.Z n M.η0 ω) - (1 / 2) * P2qf (M.Γn n M.η0) u) with hA0
  have h1 : ConvP (Ω := fun _ => M.Ω) (fun _ => M.QM η) (fun n ω => ‖Aη n ω‖) :=
    (tendstoInMeasure_zero_iff_convP_norm _ _).1 (hLAN.1 (fun _ => u) hbdd)
  have h1' : ConvP (Ω := fun _ => M.Ω) (fun _ => M.QM M.η0) (fun n ω => ‖Aη n ω‖) := by
    refine G.convP_stage_transfer' A hcon.1 (fun n ω ω' hω => ?_) h1
    show ‖G.logLikY n u η (WithLp.toLp 2 (ω n)) - G.logLikY n 0 η (WithLp.toLp 2 (ω n)) -
        (inner ℝ u ((G.toModel A).score n 0 η ω) - (1 / 2) * P2qf (M.Γn n η) u)‖ =
      ‖G.logLikY n u η (WithLp.toLp 2 (ω' n)) - G.logLikY n 0 η (WithLp.toLp 2 (ω' n)) -
        (inner ℝ u ((G.toModel A).score n 0 η ω') - (1 / 2) * P2qf (M.Γn n η) u)‖
    have hs : (G.toModel A).score n 0 η ω = (G.toModel A).score n 0 η ω' :=
      G.isStageStat_score A (fun _ => 0) η n ω ω' hω
    rw [hω, hs]
  have h2 : ConvP (Ω := fun _ => M.Ω) (fun _ => M.QM M.η0) (fun n ω => ‖A0' n ω‖) :=
    (tendstoInMeasure_zero_iff_convP_norm _ _).1 (hLAN0.1 (fun _ => u) hbdd)
  have h3 : ConvP (Ω := fun _ => M.Ω) (fun _ => M.QM M.η0) (fun n ω => ‖M.Z n η ω - M.Z n M.η0 ω‖) :=
    (tendstoInMeasure_zero_iff_convP_norm _ _).1 hZ
  have h4 : Tendsto (fun n => P2qf (M.Γn n η) u - P2qf (M.Γn n M.η0) u) atTop (𝓝 0) := by
    have hc : Continuous fun B : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ => P2qf B u := by
      unfold P2qf; fun_prop
    have := (hc.tendsto 0).comp hΓ
    simp only [Function.comp_def] at this
    have e : P2qf (0 : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ) u = 0 := by simp [P2qf]
    rw [e] at this
    refine this.congr fun n => ?_
    rw [P2qf_sub]
  have hsum := ((h1'.add h2).add (h3.const_mul ‖u‖)).add
    (ConvP.of_tendsto (P := fun _ => M.QM M.η0) (h4.abs.const_mul (1 / 2) |>.trans_eq (by simp) :
      Tendsto (fun n => (1 / 2) * |P2qf (M.Γn n η) u - P2qf (M.Γn n M.η0) u|) atTop (𝓝 0)))
  refine hsum.of_abs_le fun n ω => ?_
  have e : M.L n u η ω - M.L n 0 η ω - (M.L n u M.η0 ω - M.L n 0 M.η0 ω) =
      Aη n ω - A0' n ω + inner ℝ u (M.Z n η ω - M.Z n M.η0 ω) -
        (1 / 2) * (P2qf (M.Γn n η) u - P2qf (M.Γn n M.η0) u) := by
    simp only [hAη, hA0, inner_sub_right]; ring
  rw [e]
  have hi : |inner ℝ u (M.Z n η ω - M.Z n M.η0 ω)| ≤ ‖u‖ * ‖M.Z n η ω - M.Z n M.η0 ω‖ :=
    abs_real_inner_le_norm _ _
  have hn1 := abs_norm (Aη n ω)
  have hn2 := abs_norm (A0' n ω)
  have hpos : 0 ≤ ‖Aη n ω‖ + ‖A0' n ω‖ + ‖u‖ * ‖M.Z n η ω - M.Z n M.η0 ω‖ +
      (1 / 2) * |P2qf (M.Γn n η) u - P2qf (M.Γn n M.η0) u| := by positivity
  rw [abs_of_nonneg hpos]
  have t1 := abs_sub (Aη n ω - A0' n ω + inner ℝ u (M.Z n η ω - M.Z n M.η0 ω))
    ((1 / 2) * (P2qf (M.Γn n η) u - P2qf (M.Γn n M.η0) u))
  have t2 := abs_add_le (Aη n ω - A0' n ω) (inner ℝ u (M.Z n η ω - M.Z n M.η0 ω))
  have t3 := abs_sub (Aη n ω) (A0' n ω)
  have t4 : |(1 / 2) * (P2qf (M.Γn n η) u - P2qf (M.Γn n M.η0) u)| =
      (1 / 2) * |P2qf (M.Γn n η) u - P2qf (M.Γn n M.η0) u| := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  rw [Real.norm_eq_abs] at hn1 hn2 ⊢
  simp only [Real.norm_eq_abs] at hpos ⊢
  linarith

set_option maxHeartbeats 4000000 in
/-- **(Rpt) for a general family** (natural norming, ass:infoeps), in the coordinates of the covariance data of the
model with any atoms: for every `u`, `η ∈ H`, `ε > 0`, `P₀(|Rₙ(u,η)| ≥ ε) → 0`. -/
theorem nuisRem_pt_53v {Θ Θ' : Set (Fin q → ℝ)} {H H' : Set (P2Vec r)} {βlo βhi : ℝ}
    {γ : Fin q → ℝ} {γ' c C : ℝ} (h : P.NlBetaAss_52m Θ Θ' H H' βlo βhi γ γ' D2ℓ c C)
    (hLn : ∀ n, L n = Lsc P.β0 (K n)) (hK : Tendsto K atTop atTop)
    (hIE : P.NlBetaInfoEps_52u L K xd σ0sq (fun j => GaussianLean.R1.wP (γ j)))
    (A : P2Atoms (q + 1) r K) (hd : 1 ≤ d) {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D)
    (hxD : ∀ n j, xd n j ∈ D) :
    let hc := (P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).isCovModel A
    ∀ (u : Fin (q + 1) → ℝ), ∀ η ∈ H, ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => LK.Pb hc.cov.toExper hc.cov.toExper.η₀ n
        {y | ε ≤ |LK.nuisRem hc.cov.toExper n u η y|}) atTop (𝓝 0) := by
  intro hc u η hη ε hε
  exact nuisRem_pt_of_M_53v hc u η
    (P.nuisRem_M_53v D2ℓ L K xd σ0sq hσ h hLn hK hIE A hd hD hxD (WithLp.toLp 2 u) hη) ε hε

set_option maxHeartbeats 8000000 in
/-- **`prop:nlbeta`(c), joint maximisation over the compact `H`, general family: (Rpt) discharged.**
`nlbeta_c_jointH_paper_Rpt_53o` with the pointwise nuisance remainder derived (`nuisRem_pt_53v`: LAN at every
`η ∈ H` (`lan_eta_53v`), (c1)–(c3), contiguity). Every exact joint maximiser over the raw `Θ × H × S` satisfies
`Δₙ⁻¹(ϑ̂ − ϑ₀) = Γₙ⁻¹Zₙ(η₀) + o_P(1)`. **Named input: (FarH) only** (cor:far(c) on `{|β − β₀| ≥ 2/Lₙ} × H`). -/
theorem nlbeta_c_jointH_paper_53v {Θ Θ' : Set (Fin q → ℝ)} {H H' : Set (P2Vec r)} {βlo βhi : ℝ}
    {γ : Fin q → ℝ} {γ' c C : ℝ}
    {Dηℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → (P2Vec r →L[ℝ] ℝ)}
    (h : P.NlBetaAssH2_53o Θ Θ' H H' βlo βhi γ γ' D2ℓ Dηℓ c C)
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
    let M := P.modelG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd (P.natΔ L K xd σ0sq)
      (P.natΔ_pos L K xd σ0sq) σ0sq hσ κ Cs A0 wN Cn
    let U := P.noisyRawSet_52m L (P.natΔ L K xd σ0sq) σ0sq Θ S
    -- (FarH)
    P2FarBound M (P2far M (Fin.castSucc P.iβ) L 2 U H) →
    ∀ uh eh, M.IsMax M.L U H uh eh → M.Expand uh P.η0 := by
  obtain ⟨Cs0, hmain⟩ := P.nlbeta_c_jointH_paper_Rpt_53o D2ℓ L K xd σ0sq hσ h hF3 hS hSκ hLn hK
  refine ⟨Cs0, ?_⟩
  intro Cs κ hCs hκ A0 wN Cn hwN hCn hd D hD hxD hIE D₂ hD₂ m hmd hβm hm Ch hCh hfill M U hfar
  exact hmain Cs κ hCs hκ A0 wN Cn hwN hCn hd hD hxD hIE hD₂ m hmd hβm hm hCh hfill hfar
    (P.nuisRem_pt_53v D2ℓ L K xd σ0sq hσ h.base hLn hK hIE _ hd hD hxD)

end NlBetaFamily

end MLEJets.NlBeta
