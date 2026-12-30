import MLEJets.Bridge.NlBetaFarHPaper_54b

/-!
# `prop:nlbeta`(c) over `Θ × H₁ × S` for ANY nonempty `H₁ ⊆ H`, general family

Paper: `supp/part2.tex` (`prop:nlbeta`(c): maximisation over `Θ × H₁ × S`, `H₁ = H`, `{η*}` or `{η₀}`),
`supp/tool_far.tex` (`thm:far-U`: comparison of a maximiser with `Lₙ(0,η₁)` for a fixed `η₁ ∈ H₁`, `O_P(1)` by
contiguity, `thm:lk-main`(c3)), `supp/semipar.tex` ("Unknown smoothness": `H₁ = {(η*,0)}` or `H × {0}`, which need not
contain the true nuisance).

* `P2IsCovModel.lowerTight_of_contig_55c`: Le Cam's first lemma at the comparison point, `Lₙ(0,η₁)` is lower tight
  under `P₀` if `P₀` is contiguous to `P_{ϑ₀,η₁}`;
* **`P2IsCovModel.expand_joint_H1_55c`**: 52c's `expand_joint_cov_52c` (joint maximisation over `Uₙ × H`) for an
  arbitrary `H₁ ⊆ H` with a contiguous comparison point `η₁ ∈ H₁`;
* **`nlbeta_c_H1_paper_55c`**: `prop:nlbeta`(c) for a general family under `NlBetaAssH2_53o`, for every nonempty
  `H₁ ⊆ H` (no closedness needed for exact maximisers; `η₀ ∉ H₁` allowed). No named input besides ass:infoeps.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace GaussianLean.Skeleton

open MeasureTheory Filter Topology Matrix ProbabilityTheory MLEJets.Bridge GaussianLean
open GaussianLean.Skeleton.LK
open AsymptoticStats (UnifQuadApproxOn UnifScoreApprox)
open scoped ENNReal

variable {q r : ℕ} {M : P2Model q r}
  {Sig : ∀ n, P2Vec q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
  {dSig : ∀ n, Fin q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
  {SigN : ∀ n, P2Vec q → P2Vec r → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
  {dSigN : ∀ n, P2Vec r → Fin q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}

/-- **Le Cam's first lemma at the comparison point** (`thm:lk-main`(c3) ⇒ `Lₙ(0,η₁)` lower tight under `P₀`). -/
theorem _root_.MLEJets.Bridge.P2IsCovModel.lowerTight_of_contig_55c (hc : P2IsCovModel M Sig dSig SigN dSigN)
    {η₁ : P2Vec r} (hcon : P2Contig (fun n => M.Pn n 0 η₁) (fun n => M.Pn n 0 M.η0)) :
    P2LowerTight (M.QM M.η0) (fun n ω => M.L n 0 η₁ ω) := by
  have hcg := contig_of_mapContig (hc.contig_cov hcon)
  have hX := hc.cov.isCovExper_toExper
  have hE := bddBelowP_of_contig hcg (pb_logLik_lt_le hX η₁)
  have hC := hc.covLik
  intro ε hε
  obtain ⟨T, hT⟩ := hE (ENNReal.ofReal ε) (ENNReal.ofReal_pos.2 hε)
  refine ⟨T, hT.mono fun n hn => le_trans ?_ hn⟩
  show _ ≤ (multivariateGaussian 0 (hc.cov.Sig n 0 hc.cov.η₀)) {y | hc.cov.logLik n 0 η₁ y < -T}
  rw [← hC.map_data n]
  refine measure_le_map_of_ae ((PiLp.continuous_toLp 2 _).measurable.comp_aemeasurable (hC.data_meas n))
    ((hc.likPath n).mono fun ω hω hs => ?_)
  have h1 := hω 0 η₁
  have hs' : M.L n 0 η₁ ω < -T := hs
  rw [h1] at hs'
  exact hs'

/-- **Joint ML over `Uₙ × H₁`, any `H₁ ⊆ H`** with a comparison point `η₁ ∈ H₁` whose law is contiguous: from the four
uniform-in-`η` inputs over `H` ((FarH), (d3H), (KH), (ChH) of `expand_joint_cov_52c`). -/
theorem _root_.MLEJets.Bridge.P2IsCovModel.expand_joint_H1_55c
    (hc : P2IsCovModel M Sig dSig SigN dSigN) (iβ : Fin q) (Lh : ℕ → ℝ) (U : ℕ → Set (P2Vec q))
    {H H₁ : Set (P2Vec r)} (hH1 : H₁ ⊆ H) {η₁ : P2Vec r} (hη₁ : η₁ ∈ H₁)
    (hcon : P2Contig (fun n => M.Pn n 0 η₁) (fun n => M.Pn n 0 M.η0))
    (hfar : P2FarBound M (P2far M iβ Lh 2 U H))
    (hUb : ∀ T : ℝ, ∀ᶠ n in atTop, Metric.closedBall (0 : P2Vec q) T ⊆ P2near M iβ Lh 2 U n)
    (hEig : GaussianLean.Skeleton.LK.EigBdd (fun n => M.Γn n M.η0))
    (hd3 : UnifQuadApproxOn (GaussianLean.Skeleton.LK.Pb hc.cov.toExper hc.cov.toExper.η₀)
      (fun n u η ω => hc.cov.toExper.L n u η ω - hc.cov.toExper.L n 0 η ω)
      (fun n => hc.cov.toExper.Z n hc.cov.toExper.η₀) (fun n => hc.cov.toExper.Γ n hc.cov.toExper.η₀) H)
    {c C₀ : ℝ} (hc0 : 0 < c)
    (hkl : ∀ᶠ n in atTop, ∀ u ∈ P2near M iβ Lh 2 U n, ∀ η ∈ H, c * ‖u‖ ^ 2 - C₀ ≤ hc.cov.klM n u.ofLp η)
    (hfarC : ∀ {c' : ℝ}, 0 < c' → ∀ {ε : ℝ≥0∞}, 0 < ε → ∃ T : ℝ, ∀ᶠ n in atTop,
      multivariateGaussian 0 (hc.cov.Sig n 0 hc.cov.η₀) {y | ∃ u ∈ {u : Fin q → ℝ | WithLp.toLp 2 u ∈
        P2near M iβ Lh 2 U n}, T < ‖u‖ ∧ ∃ η ∈ H, c' * ‖u‖ ^ 2 ≤
          |(1 / 2) * (quadForm ((hc.cov.wh n hc.cov.η₀)ᵀ * hc.cov.chaosMat n u η * hc.cov.wh n hc.cov.η₀) y -
            (hc.cov.chaosMat n u η).trace)|} ≤ ε) :
    ∀ uh eh, M.IsMax M.L U H₁ uh eh → M.Expand uh M.η0 := by
  intro uh eh hmax
  have hcmp := hc.lowerTight_of_contig_55c hcon
  have hcov : ∀ n, ∀ u ∈ U n, u ∉ P2near M iβ Lh 2 U n → ∀ η ∈ H₁, (u, η) ∈ P2far M iβ Lh 2 U H n := by
    intro n u hu hnu η hη
    refine ⟨hu, ?_, hH1 hη⟩
    by_contra hc
    exact hnu ⟨hu, lt_of_not_ge hc⟩
  have h0 : ∀ᶠ n in atTop, (0 : P2Vec q) ∈ U n := by
    filter_upwards [hUb 0] with n hn
    exact (hn (Metric.mem_closedBall_self le_rfl)).1
  have hin := M.max_in_near hcov h0 hη₁ (by intro K; exact hfar K) hcmp (M.isAsMax_of_max hmax)
  have hsubn : ∀ n, P2near M iβ Lh 2 U n ⊆ U n := fun n u hu => hu.1
  have hnearmax := M.isAsMax_near hsubn (M.isAsMax_of_max hmax) hin
  have hC := hc.covLik
  have hd3' : UnifQuadApproxOn (GaussianLean.Skeleton.LK.Pb hc.cov.toExper hc.cov.toExper.η₀)
      (fun n u η ω => hc.cov.toExper.L n u η ω - hc.cov.toExper.L n 0 η ω)
      (fun n => hc.cov.toExper.Z n hc.cov.toExper.η₀) (fun n => hc.cov.toExper.Γ n hc.cov.toExper.η₀) H₁ := by
    intro T ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hd3 T ε hε) (fun _ => zero_le)
      fun n => measure_mono ?_
    rintro ω ⟨u, hu, η, hη, h⟩
    exact ⟨u, hu, η, hH1 hη, h⟩
  exact expand_of_covPath_of_far hc.cov (M.QM M.η0) (fun n ω => WithLp.toLp 2 (M.data n ω))
    (fun n => (PiLp.continuous_toLp 2 _).measurable.comp_aemeasurable (hC.data_meas n)) hC.map_data
    hUb (Lik := M.L) (fun n => (hc.likPath n).mono fun ω h u η _ => h u η) (Z := fun n => M.Z n M.η0)
    hC.Z_eq hC.Γ_eq hEig hnearmax hd3' hc0 (hkl.mono fun n hn u hu η hη => hn u hu η (hH1 hη))
    (fun hc' _ hε => by
      obtain ⟨T, hT⟩ := hfarC hc' hε
      refine ⟨T, hT.mono fun n hn => le_trans (measure_mono ?_) hn⟩
      rintro y ⟨u, hu, hTu, η, hη, h⟩
      exact ⟨u, hu, hTu, η, hH1 hη, h⟩)
    hη₁ (contig_of_mapContig (hc.contig_cov hcon))

end GaussianLean.Skeleton

namespace MLEJets.NlBeta

open MeasureTheory Filter Topology Set Metric GaussianLean GaussianLean.Skeleton MLEJets.Bridge Module Matrix
open GaussianLean.L2Compression ProbabilityTheory GaussianLean.Taper
open AsymptoticStats (UnifQuadApproxOn)
open scoped InnerProductSpace ENNReal

variable {d : ℕ}

namespace NlBetaFamily

variable {q r : ℕ} (P : NlBetaFamily q r d) {Θ Θ' : Set (Fin q → ℝ)} {H H' : Set (P2Vec r)} {βlo βhi : ℝ}
  {γ : Fin q → ℝ} {γ' c C : ℝ}
  (D2ℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ))
  {Dηℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → (P2Vec r →L[ℝ] ℝ)}
  (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (σ0sq : ℝ) (hσ : 0 < σ0sq)

set_option maxHeartbeats 16000000 in
/-- **`prop:nlbeta`(c) over `Θ × H₁ × S` for every nonempty `H₁ ⊆ H`, general family** (`H₁ = H`, `{η*}`, `{η₀}`, …;
`η₀ ∈ H₁` is NOT required). Under `NlBetaAssH2_53o` (`ass:nlbeta` + `ass:scorebounds` on `Θ' × H'`), `QuNearF3w`,
ass:infoeps, locations in a bounded set and a quasi-uniform design, every exact maximiser over the raw
`Θ × H₁ × S` satisfies `Δₙ⁻¹(ϑ̂ − ϑ₀) = Γₙ⁻¹Zₙ(η₀) + o_P(1)`. The uniform inputs of `thm:far-U` over `H` ((FarH),
(d3H), (KH), (ChH)) are derived as in 53o/53v/54b; the comparison point is `(ϑ₀,η₁)`, `η₁ ∈ H₁`, with contiguity from
`thm:lk-main`(c3) (`nlbeta_stab_eta_nat_ev_52u`). -/
theorem nlbeta_c_H1_paper_55c (h : P.NlBetaAssH2_53o Θ Θ' H H' βlo βhi γ γ' D2ℓ Dηℓ c C)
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
    ∀ H₁ ⊆ H, H₁.Nonempty → ∀ uh eh, M.IsMax M.L U H₁ uh eh → M.Expand uh P.η0 := by
  obtain ⟨CsF, hF⟩ := P.nlbeta_field_J_53m L K xd D2ℓ σ0sq hσ h.base hF3 hS hSκ hLn hK
  obtain ⟨Cs1, hA12⟩ := h.base.eta0_A12_53o L K xd σ0sq hσ hLn hK
  obtain ⟨Cs2, hA3⟩ := h.eta0_A3_53o L K xd σ0sq hσ hLn hK
  obtain ⟨Cs3, hA3d⟩ := h.eta0_A3dir_53o L K xd σ0sq hσ hLn hK
  have hb := h.base
  obtain ⟨R, BH, hN⟩ := hb.quNearF_52m
  have hN2 := hb.quNearF2log_52m
  refine ⟨max (max CsF (max Cs1 (max Cs2 Cs3))) (max (CsN R (C + Real.log 2) BH) 1), ?_⟩
  intro Cs κ hCs hκ A0 wN Cn hwN hCn hd D hD hxD hIE D₂ hD₂ m hmd hβm hm Ch hCh hfill M U H₁ hH1 hne
  obtain ⟨η₁, hη₁⟩ := hne
  have hκ0 : 0 ≤ κ0 := by
    obtain ⟨s, hs⟩ := Filter.nonempty_of_mem hS
    exact (abs_nonneg _).trans (hSκ s hs)
  have hκp : 0 < κ := lt_of_le_of_lt hκ0 hκ
  have hCa : max CsF (max Cs1 (max Cs2 Cs3)) ≤ Cs := (le_max_left _ _).trans hCs
  have hCsN : max (CsN R (C + Real.log 2) BH) 1 ≤ Cs := (le_max_right _ _).trans hCs
  have hCF : CsF ≤ Cs := (le_max_left _ _).trans hCa
  have hCb : max Cs1 (max Cs2 Cs3) ≤ Cs := (le_max_right _ _).trans hCa
  have hC1 : Cs1 ≤ Cs := (le_max_left _ _).trans hCb
  have hCc : max Cs2 Cs3 ≤ Cs := (le_max_right _ _).trans hCb
  have hC2 : Cs2 ≤ Cs := (le_max_left _ _).trans hCc
  have hC3 : Cs3 ≤ Cs := (le_max_right _ _).trans hCc
  let At : P2Atoms (q + 1) r K := ((P.atomsG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq)
        σ0sq hσ κ Cs A0 wN Cn).withL2Local (P.noisyRepB_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd
          (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ (fun n => max (2 * 2 / L n) 0) κ Cs) d)
  let hc := (P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).isCovModel At
  -- rates and orders
  have hγ : ∀ j, 0 ≤ γ j ∧ 2 * γ j ≤ d := fun j => ⟨hb.γ_nonneg j, by linarith [hb.γ_le j]⟩
  obtain ⟨hΔj, hβL, cE, hcE, hEig⟩ := P.nlbeta_infoEps_rates_52u L K xd σ0sq hσ hd γ hγ hLn hK hIE
  have hnz := P.natΔ_noise L K xd σ0sq hσ hd hD hxD A0 hK
  have hΔ0 : ∀ a, Tendsto (fun n => P.natΔ L K xd σ0sq n a) atTop (𝓝 0) := by
    intro a
    induction a using Fin.lastCases with
    | last => exact hnz.2
    | cast i => exact hΔj i
  have hω := P.hω_of_infoEps_52u L K σ0sq hσ xd hd γ hγ hLn hK hIE
  obtain ⟨hLt, -, -, -⟩ := trunc_natural_52m P.dim_lt hLn hK
  -- (A1)–(A3) at `η₀`
  obtain ⟨h1, h2⟩ := hA12 Cs κ hC1 hκp A0 hd hD hxD hIE
  have h3 := hA3 Cs κ hC2 hκp A0 hd hD hxD hIE
  have h3d := hA3d Cs κ hC3 hκp A0 hd hD hxD hIE
  -- (FarH)
  have hfar := nlbeta_FarH_54b L K xd σ0sq hσ h hd hLn hK hS hSκ hD₂ hCh hfill κ Cs A0 wN Cn
  -- (Rpt), the chaos and KL equicontinuity, (d3H)
  have hpt := P.nuisRem_pt_53v D2ℓ L K xd σ0sq hσ hb hLn hK hIE At hd hD hxD
  have hKe := h.KEqui_53o L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ At
    hD hxD hκ0 hκ hΔ0 hβL hLt h1 h3d
  have hV := fun T t ε ht hε => h.chaosEqui_53o L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ At
    hD hxD hκ0 hκ hΔ0 hβL hLt h1 h2 h3 T t ε ht hε
  have hwm : ∀ j, Measurable (fun ω : EuclideanSpace ℝ (Fin d) => GaussianLean.R1.wP (γ j) ω) := fun j => by
    unfold GaussianLean.R1.wP; exact (measurable_const.add measurable_norm).pow_const _
  obtain ⟨hint2, hint4, hL2, hL4⟩ := P.V3ev_of_orders_52u D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd
    (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ κ Cs hD hxD hwm (fun j ω => wP_nonneg _ ω) hω hnz
  obtain ⟨hbΔ, hbt⟩ := P.band_props_52m L (P.natΔ L K xd σ0sq) hLt hβL
  obtain ⟨ρ', hρ', hΘρ'⟩ := Metric.isOpen_iff.1 hb.isOpen' P.ϑ0 hb.ϑ0_mem_52m
  have hLM := P.noisyRepB_localM_ev_52u D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd (P.natΔ L K xd σ0sq)
    (P.natΔ_pos L K xd σ0sq) σ0sq hσ
    (fun n => max (2 * 2 / L n) 0) κ Cs hN hN2 hwm (fun n => le_max_right _ _) hκp hCsN hρ' hΘρ' hΔ0 hβL hbΔ hbt
    hint4 hL2 hL4
  have hR := P.noisyRepB_regL4_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd (P.natΔ L K xd σ0sq)
    (P.natΔ_pos L K xd σ0sq) σ0sq hσ
    (fun n => max (2 * 2 / L n) 0) κ Cs hwm hint2 hint4
  obtain ⟨Cη, RH', hNS⟩ := hb.nuis
  have hη0' : P.η0 ∈ H' := hNS.sub hb.η0mem
  have hbase := P.nlbeta_d3_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd (P.natΔ L K xd σ0sq)
    (P.natΔ_pos L K xd σ0sq) σ0sq hσ κ Cs A0 wN Cn
    hb.isOpen' hb.ϑ0_mem_52m (fun θ hθ ω a => hb.D2 θ hθ P.η0 hη0' ω a) (fun ω a => hb.D2cont P.η0 hη0' ω a)
    hΔ0 hβL hLM hR
  have hX := CovData.isCovExper_toExper hc.cov
  have hd3 := GaussianLean.Skeleton.LK.unifQuadApproxOn_of_base_nuisRem hc.cov.toExper hbase
    (contrNuisRem_of_pt_equi hb.Hcpt hpt fun T t ε ht hε =>
      covNuisRemEqui_of_chaos_kl hX (H := H) hb.η0mem subset_rfl hV hKe T t ε ht hε)
  -- (ChH)
  have hU : ∀ n, U n ⊆ P.noisyRawU_52m L (P.natΔ L K xd σ0sq) σ0sq κ0 Θ n := fun n =>
    P.noisyRawSet_sub_52m L (P.natΔ L K xd σ0sq) σ0sq hσ hSκ n
  have hsig := h.sigTailData_of_eta0_53o L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ At
    hD hxD hκ0 hκ hΔ0 hβL hLt hU h1 h2 h3
  -- (KH)
  obtain ⟨c₁, C₁, ε, hc₁, hε, hε0, hfield⟩ := hF Cs κ hCF hκ A0 wN Cn hwN hCn hd hD hxD hIE hD₂ m hmd hβm hm hCh
    hfill
  obtain ⟨Cd, hdiff⟩ := h.toH_53o.hdiff_53m L K xd σ0sq hσ hd hD hxD hLn hK S κ Cs A0 wN Cn
  obtain ⟨cK, CK, hcK, htr⟩ := P.nlbeta_htr_rawSet_52u D2ℓ L K xd σ0sq hσ hb.sub hN hSκ hκ Cs A0 wN Cn hD hxD hK hω
    hc₁ hε hε0 hfield
  obtain ⟨c', C', hc', hkl⟩ := P.nlbeta_KH_52u D2ℓ L K xd σ0sq hσ hb.sub hN hSκ hκ0 hκ Cs A0 wN Cn hd hLn hK hβL hcK
    htr hdiff
  -- balls in the near region
  have hΘn : Θ ∈ 𝓝 P.ϑ0 := mem_interior_iff_mem_nhds.1 hb.mem_int
  have hUb : ∀ T : ℝ, ∀ᶠ n in atTop, Metric.closedBall (0 : P2Vec (q + 1)) T ⊆
      P2near M (Fin.castSucc P.iβ) L 2 U n := by
    intro T
    set T' := max T 0 + 1 with hT'
    have hT'0 : 0 < T' := by positivity
    have hΔL' : Tendsto (fun n => |P.natΔ L K xd σ0sq n (Fin.castSucc P.iβ) * L n|) atTop (𝓝 0) := by
      simpa using hβL.abs
    have hev := hΔL'.eventually (gt_mem_nhds (show (0 : ℝ) < 2 / T' by positivity))
    filter_upwards [P.noisyRawSet_balls_52m L (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ hΘn hS hΔ0
      hβL T, hev, hLt.eventually_gt_atTop 0] with n h1 h2 h3 u hu
    refine ⟨h1 hu, ?_⟩
    have hu' : |u (Fin.castSucc P.iβ)| ≤ T' := by
      have := PiLp.norm_apply_le u (Fin.castSucc P.iβ)
      rw [Real.norm_eq_abs] at this
      have := mem_closedBall_zero_iff.1 hu
      linarith [le_max_left T 0]
    have hΔpos : 0 < M.Δ n (Fin.castSucc P.iβ) := P.natΔ_pos L K xd σ0sq n _
    show |M.Δ n (Fin.castSucc P.iβ) * u (Fin.castSucc P.iβ)| < 2 / L n
    rw [abs_mul, lt_div_iff₀ h3, abs_of_pos hΔpos]
    rw [abs_mul, abs_of_pos h3] at h2
    have h2' : |M.Δ n (Fin.castSucc P.iβ)| * L n < 2 / T' := h2
    rw [abs_of_pos hΔpos] at h2'
    calc M.Δ n (Fin.castSucc P.iβ) * |u (Fin.castSucc P.iβ)| * L n
        ≤ M.Δ n (Fin.castSucc P.iβ) * T' * L n := by gcongr
      _ = (M.Δ n (Fin.castSucc P.iβ) * L n) * T' := by ring
      _ < 2 / T' * T' := mul_lt_mul_of_pos_right h2' hT'0
      _ = 2 := by field_simp
  have hEigB : GaussianLean.Skeleton.LK.EigBdd (fun n => M.Γn n M.η0) :=
    MLEJets.MeanE.eigBdd_of_euclid hcE ((hEig At).mono fun n hn u => hn u)
  -- (c3) at the comparison point
  obtain ⟨-, -, hcon, -⟩ := P.nlbeta_stab_eta_nat_ev_52u D2ℓ L K xd σ0sq hσ hb hLn hK At hd hD hxD one_pos
    hΔj hβL hω (hH1 hη₁)
  exact hc.expand_joint_H1_55c (Fin.castSucc P.iβ) L U hH1 hη₁ hcon.1 hfar hUb hEigB hd3 hc' hkl
    (fun hc' _ hε' => farChaos_of_tailHSBody (R53f.tailHSBody_of_sigData_53f hsig) hc' hε')

end NlBetaFamily

end MLEJets.NlBeta
