import MLEJets.Bridge.GridCentNuisBoxPaper_51h
import MLEJets.Bridge.GridCentNuisPaperG0_51h
import MLEJets.Bridge.P3LeCam1

/-!
# thm:jointbeta on a box with arbitrary `β`-range for a closed `H₁` not containing `η₀`

The comparison point of `max_in_near` is a point `η* ∈ H₁` (lower tightness of the true log-likelihood ratio at
`(ϑ₀,η*)` from Le Cam's first lemma and the mutual contiguity of `thm:lk-main`(c3), `centNuisS_ingredients`).

* `farB`, `centNuisU_farLik_clip`: the far bound of the true likelihood (unclipped far link) under the clipped
  model's law `P₀`.
* `cons_of_farB_51h` (general): consistency in `β` from a far bound and lower tightness at a comparison point `ηc ∈ H₁`.
* `centNuis_lowerTight_likU`: lower tightness of `centNuisLikU(0,η*)` under `P₀` from contiguity.
* **`centNuis_jointbeta_box_paper_G0_51h`**: thm:jointbeta (ML) over `Θb × H₁`, `η* ∈ H₁` closed (`η₀ ∉ H₁`
  allowed), Assumption G only at `η₀`, hypotheses on the box `Θb` only; norming `Δ_h(η*)`.  Non-paper inputs:
  `hKunifEta`, `hball` (G1'), `hJpos` (G3).

No `sorry`, no `axiom`.
-/

noncomputable section
set_option autoImplicit false

open Classical

namespace MLEJets.Bridge

open Real MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton
open GaussianLean.TaperGrid GaussianLean.Poisson MLEJets.FarGrid MLEJets.Partials19b

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {r p d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)





open ProbabilityTheory AsymptoticStats GaussianLean.L2Compression

/-- The far region `{|β-β₀| ≥ 1/log(1/h)} × H` over `centU Θb`, with an explicit norming `Δ`. -/
def farB {r : ℕ} (x₀ : Jet p) (Θb : Set (Jet p)) (h : ℕ → ℝ) (Δ : ℕ → Fin (p + 2) → ℝ) (H : Set (P3Vec r))
    (n : ℕ) : Set (P3Vec (p + 2) × P3Vec r) :=
  {w | w.1 ∈ centU x₀ Θb h Δ n ∧ 1 / Real.log (1 / h n) ≤ |Δ n (iBeta p) * w.1 (iBeta p)| ∧ w.2 ∈ H}

/-- **Consistency in `β` from a far bound, comparison point `ηc ∈ H₁`** (general). -/
theorem cons_of_farB_51h {r : ℕ} (M : P3Model (p + 2) r) {Lik : ℕ → P3Vec (p + 2) → P3Vec r → M.Ω → ℝ}
    {x₀ : Jet p} {Θb Θ : Set (Jet p)} {h : ℕ → ℝ} {Δ : ℕ → Fin (p + 2) → ℝ} {H H1 : Set (P3Vec r)} {ηc : P3Vec r}
    (hh : ∀ n, 0 < h n) (htend : Tendsto h atTop (𝓝 0)) (hx₀Θ : x₀ ∈ Θb) (hH1 : H1 ⊆ H) (hηc : ηc ∈ H1)
    (hfar : ∀ K : ℝ, Tendsto (fun n => M.QM M.η0 {ω | ∃ w ∈ farB x₀ Θb h Δ H n, -K ≤ Lik n w.1 w.2 ω}) atTop (𝓝 0))
    (hcmp : P3LowerTight (M.QM M.η0) (fun n ω => Lik n 0 ηc ω))
    {δ : ℝ} (hδ : 0 < δ) (hslab : ∀ x ∈ Θb, |x.2.2 - x₀.2.2| ≤ δ → x ∈ Θ)
    {uh : ℕ → M.Ω → P3Vec (p + 2)} {eh : ℕ → M.Ω → P3Vec r} (hmax : M.IsMax Lik (centU x₀ Θb h Δ) H1 uh eh) :
    Tendsto (fun n => M.QM M.η0 {ω | uh n ω ∉ centU x₀ Θ h Δ n}) atTop (𝓝 0) := by
  have h0 : ∀ᶠ n in atTop, (0 : P3Vec (p + 2)) ∈ centU x₀ Θb h Δ n := by
    refine Eventually.of_forall fun n => ?_
    show centMap x₀ (h n) (Δ n) 0 ∈ Θb
    rw [centMap_zero]
    exact hx₀Θ
  have hnear := max_in_near_lik M (Unear := fun n => {u | u ∈ centU x₀ Θb h Δ n ∧
      |Δ n (iBeta p) * u (iBeta p)| < 1 / Real.log (1 / h n)})
    (far := farB x₀ Θb h Δ H)
    (fun n u hu hun η hη => ⟨hu, not_lt.1 fun hlt => hun ⟨hu, hlt⟩, hH1 hη⟩) h0 hηc hfar hcmp
    (M.isAsMax_of_max hmax)
  have hh' : Tendsto h atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.2 ⟨htend, Eventually.of_forall hh⟩
  have h2 : Tendsto (fun n => Real.log (1 / h n)) atTop atTop := by
    simp only [one_div]
    exact Real.tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero.comp hh')
  have h3 : Tendsto (fun n => 1 / Real.log (1 / h n)) atTop (𝓝 0) := by
    simp only [one_div]
    exact tendsto_inv_atTop_zero.comp (by simpa only [one_div] using h2)
  have hev : ∀ᶠ n in atTop, 1 / Real.log (1 / h n) < δ := h3.eventually (gt_mem_nhds hδ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hnear (Eventually.of_forall fun n => bot_le) ?_
  filter_upwards [hev] with n hn
  refine measure_mono fun ω hω => ?_
  simp only [Set.mem_ofPred_eq] at hω ⊢
  intro hin
  apply hω
  have hb : centMap x₀ (h n) (Δ n) (uh n ω) ∈ Θb := hin.1
  show centMap x₀ (h n) (Δ n) (uh n ω) ∈ Θ
  refine hslab _ hb ?_
  rw [centMap_beta]
  have := hin.2
  rw [add_sub_cancel_left]
  linarith

section farClip

variable {L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    {H H' : Set (P3Vec r)} {η0 : P3Vec r} {γ' CN : ℝ}
    {dηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {dηpd : P3Vec r → Jet p → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}

variable (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd) (hU : IsOpen U) (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U)
    (N : ℕ → ℕ) (Δ : ℕ → Fin (p + 2) → ℝ) (noise : Option (Fin (p + 2))) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hΔ : ∀ n a, 0 < Δ n a) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n))

/-- The far bound of the true likelihood on `farB` (from `centNuisU_farBound`), under the clipped model's `P₀`. -/
theorem centNuisU_farLik_clip (hKη : ∀ e ∈ H, centAssKi (L e) U γ) (hd : 1 ≤ d) (htend : Tendsto h atTop (𝓝 0))
    (hHc : Convex ℝ H)
    (hKunifEta : ∃ Cg : ℝ, ∀ e ∈ H, ∀ x ∈ U, ∀ ω, Partials19b.gradNorm (L e x) ω ≤ Cg * Partials19b.wEnv 1 ω)
    {Θb : Set (Jet p)} (hband : centBandK (L η0) x₀ Θb h)
    {Dd : Set E} (hDd : Bornology.IsBounded Dd) (hDint : (interior Dd).Nonempty)
    (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    (hΘc : IsCompact Θb) (hΘv : Convex ℝ Θb) (hx₀Θ : x₀ ∈ Θb) (hΘU : Θb ⊆ U) (A : P3Atoms (p + 2) r N) (K : ℝ) :
    Tendsto (fun n => ((centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.toModel A).QM
      ((centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.toModel A).η0
      {ω | ∃ w ∈ farB x₀ Θb h Δ H n, -K ≤ centNuisLikU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm n w.1 w.2 ω})
      atTop (𝓝 0) := by
  have h1 := centNuisU_farBound hH hU hx₀ N Δ noise h m hΔ hh hh1 hm hKη hd htend hHc hKunifEta hband hDd hDint
    hgrid hΘc hΘv hx₀Θ hΘU A K
  have h2 : Tendsto (fun n => ((centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.seqLaw η0).1
      {ω : ∀ k, Fin (N k) → ℝ | ∃ w ∈ farB x₀ Θb h Δ H n,
        -K ≤ centNuisLikU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm n w.1 w.2 ω}) atTop (𝓝 0) := h1
  refine h2.congr fun n => ?_
  exact centNuisU_seqLaw_apply hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm hKη η0 _

/-- **Le Cam's first lemma for the true likelihood**: lower tightness of `centNuisLikU(0,η*)` under `P₀` from the
mutual contiguity of `P_{ϑ₀,η*}` and `P₀`. -/
theorem centNuis_lowerTight_likU (hKη : ∀ e ∈ H, centAssKi (L e) U γ) (A : P3Atoms (p + 2) r N) (ηs : P3Vec r)
    (hmc : P3MutContig (fun n => ((centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.toModel A).Pn n 0 ηs)
      (fun n => ((centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.toModel A).Pn n 0
        ((centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.toModel A).η0)) :
    P3LowerTight (((centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.toModel A).QM
      ((centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.toModel A).η0)
      (fun n ω => centNuisLikU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm n 0 ηs ω) := by
  have hLC := p3HypLeCam1_of_covModel
    ((centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.isCovModel_toModel A) ηs hmc
  intro ε hε
  obtain ⟨K, hK⟩ := hLC ε hε
  refine ⟨K, hK.mono fun n hn => ?_⟩
  have e : {ω : ∀ k, Fin (N k) → ℝ | centNuisLikU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm n 0 ηs ω < -K} =
      {ω | ((centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.toModel A).L n 0 ηs ω < -K} := by
    ext ω
    show centNuisLikU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm n 0 ηs ω < -K ↔
      ((centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.toModel A).L n 0 ηs ω < -K
    rw [centNuisLikU_eq hH hKη hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm A n 0 ηs ω
      (centSlice_pt_zero hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm n ηs)]
  show ((centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.toModel A).QM
      ((centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.toModel A).η0
      {ω : ∀ k, Fin (N k) → ℝ | centNuisLikU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm n 0 ηs ω < -K} ≤ _
  exact (congrArg (fun S => ((centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.toModel A).QM
      ((centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.toModel A).η0 S) e).le.trans hn

end farClip

section boxG0

variable {L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    {H H' : Set (P3Vec r)} {η0 : P3Vec r} {γ' CN C2 : ℝ}
    {dηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {dηpd : P3Vec r → Jet p → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {d2ηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] P3Vec r →L[ℝ] ℝ}

set_option maxHeartbeats 6400000 in
/-- **thm:jointbeta (ML) over `Θb × H₁`, `η* ∈ H₁` closed (`η₀ ∉ H₁` allowed), for the true likelihood**,
hypotheses on the box `Θb` only (arbitrary `β`-range), Assumption G only at `η₀`: every exact maximiser satisfies
`ûₙ = Γₙ⁻¹Zₙ + o_P(1)` in the norming `Δ_h(η*)` under `P₀`, and `ûₙ ⇒ N(0,Γ⁻¹)`.  Non-paper: `hKunifEta`, `hball`,
`hJpos`. -/
theorem centNuis_jointbeta_box_paper_G0_51h (hHU : AssHSU L x₀ U γ H H' η0 γ' CN dηL dηpd)
    (h2 : AssH2S L U H' γ' C2 dηL d2ηL) (hHc : Convex ℝ H) (hHi : (interior H).Nonempty) (hU : IsOpen U)
    (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U) (hd : 1 ≤ d) (N : ℕ → ℕ) (hN : ∀ n, 0 < N n) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    {ηs : P3Vec r} (hηs : ηs ∈ H)
    {Γ : Matrix (Fin (p + 2)) (Fin (p + 2)) ℝ}
    (hG20 : Tendsto (fun n => P3norm (fun a => centDelta Dd (L η0) x₀ h n a)
      (p3JmatS h (fun n a => centSym (L η0) x₀ (h n) a) ((volume (closure Dd)).toReal / (2 * π) ^ d) n)) atTop (𝓝 Γ))
    (hJpos : ∀ n a, 0 < (volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
        ∫ ω in gridCube (d := d) (h n) 0, centSym (L ηs) x₀ (h n) a ω * centSym (L ηs) x₀ (h n) a ω)
    (hΓ : Γ.PosDef) (hKη : ∀ e ∈ H, centAssKi (L e) U γ)
    (hKunifEta : ∃ Cg : ℝ, ∀ e ∈ H, ∀ x ∈ U, ∀ ω, Partials19b.gradNorm (L e x) ω ≤ Cg * Partials19b.wEnv 1 ω)
    (hG0 : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (h n) 0, centEnv γ (h n) a ω ^ 2 ≤
      C * ((volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
        ∫ ω in gridCube (d := d) (h n) 0, centSym (L η0) x₀ (h n) a ω * centSym (L η0) x₀ (h n) a ω))
    {Θb : Set (Jet p)} (hΘbc : IsCompact Θb) (hΘbv : Convex ℝ Θb) (hΘbU : Θb ⊆ U) (hΘbn : Θb ∈ 𝓝 x₀)
    (hbandb : centBandK (L η0) x₀ Θb h) (hKiiib : centKiii (L η0) x₀ Θb h (centDelta Dd (L η0) x₀ h))
    {δ : ℝ} (hδ : 0 < δ) (hδε : δ < cmEps d x₀ / 2)
    (hball : ∀ x ∈ Θb, |x.2.2 - x₀.2.2| ≤ δ → dist x x₀ < 1) :
    ∃ C₀ Cn : ℝ, ∀ Cr, C₀ ≤ Cr → ∀ (A0 : P3Atoms (p + 2) r N) (nobs : ℕ → ℝ)
    (H1 : Set (P3Vec r))
    (hH1 : H1 ⊆ H) (hcl : IsClosed H1) (hηsH1 : ηs ∈ H1),
    let Lik := centNuisLikU hHU.toAssHS hKη hU hx₀ N (centDelta Dd (L ηs) x₀ h) none h m
      (centDelta_pos (hHU.toAssHS.F ηs hηs) hd hh hh1 hDd0 (AssHS.assG_eta_of_eta0 hHU.toAssHS hU hx₀ hd hh hh1 htend hDd0 hG0 hG20 hηs hJpos).1) hh hh1 hm
    ∀ uh eh, ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs (AssHS.assG_eta_of_eta0 hHU.toAssHS hU hx₀ hd hh hh1 htend hDd0 hG0 hG20 hηs hJpos).1).toModel
        (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs (AssHS.assG_eta_of_eta0 hHU.toAssHS hU hx₀ hd hh hh1 htend hDd0 hG0 hG20 hηs hJpos).1 Cr Cn A0)).IsMax Lik (centU x₀ Θb h (centDelta Dd (L ηs) x₀ h)) H1 uh eh →
      ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs (AssHS.assG_eta_of_eta0 hHU.toAssHS hU hx₀ hd hh hh1 htend hDd0 hG0 hG20 hηs hJpos).1).toModel
        (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs (AssHS.assG_eta_of_eta0 hHU.toAssHS hU hx₀ hd hh hh1 htend hDd0 hG0 hG20 hηs hJpos).1 Cr Cn A0)).Expand uh ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs (AssHS.assG_eta_of_eta0 hHU.toAssHS hU hx₀ hd hh hh1 htend hDd0 hG0 hG20 hηs hJpos).1).toModel
        (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs (AssHS.assG_eta_of_eta0 hHU.toAssHS hU hx₀ hd hh hh1 htend hDd0 hG0 hG20 hηs hJpos).1 Cr Cn A0)).η0 ∧
      ((∀ n, AEMeasurable (uh n) (((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs (AssHS.assG_eta_of_eta0 hHU.toAssHS hU hx₀ hd hh hh1 htend hDd0 hG0 hG20 hηs hJpos).1).toModel
        (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs (AssHS.assG_eta_of_eta0 hHU.toAssHS hU hx₀ hd hh hh1 htend hDd0 hG0 hG20 hηs hJpos).1 Cr Cn A0)).QM ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs (AssHS.assG_eta_of_eta0 hHU.toAssHS hU hx₀ hd hh hh1 htend hDd0 hG0 hG20 hηs hJpos).1).toModel
        (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs (AssHS.assG_eta_of_eta0 hHU.toAssHS hU hx₀ hd hh hh1 htend hDd0 hG0 hG20 hηs hJpos).1 Cr Cn A0)).η0)) →
        TendstoInDistribution uh atTop id (fun _ => ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs (AssHS.assG_eta_of_eta0 hHU.toAssHS hU hx₀ hd hh hh1 htend hDd0 hG0 hG20 hηs hJpos).1).toModel
        (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs (AssHS.assG_eta_of_eta0 hHU.toAssHS hU hx₀ hd hh hh1 htend hDd0 hG0 hG20 hηs hJpos).1 Cr Cn A0)).QM ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs (AssHS.assG_eta_of_eta0 hHU.toAssHS hU hx₀ hd hh hh1 htend hDd0 hG0 hG20 hηs hJpos).1).toModel
        (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs (AssHS.assG_eta_of_eta0 hHU.toAssHS hU hx₀ hd hh hh1 htend hDd0 hG0 hG20 hηs hJpos).1 Cr Cn A0)).η0)
          (multivariateGaussian 0 Γ⁻¹)) := by
  have GS := AssHS.assG_eta_of_eta0 hHU.toAssHS hU hx₀ hd hh hh1 htend hDd0 hG0 hG20 hηs hJpos
  obtain ⟨hbandK0, hΘc, hΘv, hx₀Θ, hΘ, hKiii0, hΘ', hΘ'o, hΘ'v, hsub, hΘn, hΘb, hslab⟩ :=
    auxBox_51h (L0 := L η0) hU hUc hbandb hKiiib hΘbc hΘbv hΘbU hΘbn hδ hδε hball
  obtain ⟨C₀, Cn, hT⟩ := centNuis_jointbeta_paper_G0_51h hHU h2 hHc hHi hU hUc hx₀ hd N hN h m hh hh1 hm htend hDm
    hDd hDd0 hDf hgrid hηs hG20 hJpos hΓ hKη hKunifEta hbandK0 hΘc hΘv hx₀Θ hΘ hG0 hKiii0 hΘ' hΘ'o hΘ'v hsub hΘn
  refine ⟨C₀, Cn, fun Cr hCr A0 nobs H1 hH1 hcl hηsH1 => ?_⟩
  intro Lik uh eh hmax
  set M := (centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs GS.1).toModel
    (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs GS.1 Cr Cn A0) with hMdef
  have hloc : ∀ uh' eh', M.IsMax Lik (centU x₀ {x | x ∈ Θb ∧ |x.2.2 - x₀.2.2| ≤ δ} h (centDelta Dd (L ηs) x₀ h))
      H1 uh' eh' → M.Expand uh' M.η0 := fun uh' eh' h' =>
    (hT Cr hCr A0 nobs H1 hH1 hcl hηsH1 uh' eh'
      (isMax_clip_of_likU hHU.toAssHS hKη hU hUc hx₀ N (centDelta Dd (L ηs) x₀ h) none h m
        (centDelta_pos (hHU.toAssHS.F ηs hηs) hd hh hh1 hDd0 GS.1) hh hh1 hm
        (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs GS.1 Cr Cn A0) hΘ h')).1
  obtain ⟨u0, e0, hex⟩ := exists_isMax_likU hHU.toAssHS hKη hU hUc hx₀ N (centDelta Dd (L ηs) x₀ h) none h m
    (centDelta_pos (hHU.toAssHS.F ηs hηs) hd hh hh1 hDd0 GS.1) hh hh1 hm
    (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs GS.1 Cr Cn A0)
    hΘc (fun x hx => (hΘ x hx).1.1) hx₀Θ hH1 hcl ⟨ηs, hηsH1⟩
  obtain ⟨hΓ0, -, -, -, -, hcondH⟩ := centNuisS_ingredients hHU.toAssHS hU hUc hx₀ hd N none h m hh hh1 hm htend
    hDm hDd hDd0 hDf hgrid hηs GS.1 GS.2.1 hΓ (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs GS.1 Cr Cn A0)
  have hcmp := centNuis_lowerTight_likU hHU.toAssHS hU hUc hx₀ N (centDelta Dd (L ηs) x₀ h) none h m
    (centDelta_pos (hHU.toAssHS.F ηs hηs) hd hh hh1 hDd0 GS.1) hh hh1 hm hKη
    (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs GS.1 Cr Cn A0) ηs (hcondH ηs hηs).1
  have hfar := fun K => centNuisU_farLik_clip hHU.toAssHS hU hUc hx₀ N (centDelta Dd (L ηs) x₀ h) none h m
    (centDelta_pos (hHU.toAssHS.F ηs hηs) hd hh hh1 hDd0 GS.1) hh hh1 hm hKη hd htend hHc hKunifEta hbandb hDd
    (interior_nonempty_of_vol_51h hDd0 hDf) hgrid hΘbc hΘbv (hΘb hx₀Θ) hΘbU
    (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs GS.1 Cr Cn A0) K
  have hcons := cons_of_farB_51h M hh htend (hΘb hx₀Θ) hH1 hηsH1 hfar hcmp hδ hslab hmax
  have hexp := P3Model.expand_localise M (fun n u hu => hΘb hu) hloc hex hmax hcons
  obtain ⟨-, -, -, hclt⟩ := hcondH η0 hHU.toAssHS.η0_mem
  exact ⟨hexp, fun hm' => M.asN_of_expand hexp hclt hΓ0 hΓ hm'⟩

end boxG0

end MLEJets.Bridge
