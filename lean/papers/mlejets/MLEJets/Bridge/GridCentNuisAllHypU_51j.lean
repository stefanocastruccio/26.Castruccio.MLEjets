import MLEJets.Bridge.GridCentNuisFieldU_51j

/-!
# G4 groundwork: all hypotheses of `sec:lk-hyp` on the near region for the unclipped centred nuisance model (51j)

`centNuis_allHyp_paperU_51j`: for the model `centNuisCovU` normed by `Δ_h(η₀)` with the atoms `cnJAtoms_KU`, every
closed nonempty `H₁ ⊆ H`: `AllHyp nobs (P3near(2, centU Θ')) (P3near(1, centU Θ)) H H₁` ((P), (F1)–(F5), (E), (N),
(K), (B)), from the paper's hypotheses of thm:jointbeta (and G2) — `allHyp_near_one` with the inputs assembled in the
U-chain (`cnRepJ_hypGlobalVerif_KU`, `cnJ_localF5U`, `cnHypPU`, the grid links of `cnGridU`, `centNuisRawNearU`,
`cnGrid_pcKLowerFromU`). This is the input `AllHyp` of the field statements (lk-field (i)–(iv), `P3EtaC1`).

No `sorry`, no `axiom`.
-/

noncomputable section
set_option autoImplicit false

open Classical

namespace MLEJets.Bridge

open Real MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton
open GaussianLean.TaperGrid GaussianLean.Poisson MLEJets.FarGrid MLEJets.Partials19b
open ProbabilityTheory AsymptoticStats GaussianLean.L2Compression GaussianLean.Density
open P3Model P3Grid

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {r p d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

section allHypU

variable {L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    {H H' : Set (P3Vec r)} {η0 : P3Vec r} {γ' CN C2 : ℝ}
    {dηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {dηpd : P3Vec r → Jet p → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {d2ηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] P3Vec r →L[ℝ] ℝ}

set_option maxHeartbeats 6400000 in
/-- **All the hypotheses of `sec:lk-hyp` on the near region**, unclipped model, norming `Δ_h(η₀)`. -/
theorem centNuis_allHyp_paperU_51j (hHU : AssHSU L x₀ U γ H H' η0 γ' CN dηL dηpd)
    (h2 : AssH2S L U H' γ' C2 dηL d2ηL) (hHc : Convex ℝ H) (hHi : (interior H).Nonempty) (hU : IsOpen U)
    (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U) (hd : 1 ≤ d) (N : ℕ → ℕ) (hN : ∀ n, 0 < N n) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    (hG0 : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (h n) 0, centEnv γ (h n) a ω ^ 2 ≤
      C * ((volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
        ∫ ω in gridCube (d := d) (h n) 0, centSym (L η0) x₀ (h n) a ω * centSym (L η0) x₀ (h n) a ω))
    {Γ : Matrix (Fin (p + 2)) (Fin (p + 2)) ℝ}
    (hG2 : Tendsto (fun n => P3norm (fun a => centDelta Dd (L η0) x₀ h n a)
      (p3JmatS h (fun n a => centSym (L η0) x₀ (h n) a) ((volume (closure Dd)).toReal / (2 * π) ^ d) n)) atTop (𝓝 Γ))
    (hΓ : Γ.PosDef) (hKη : ∀ e ∈ H, centAssKi (L e) U γ)
    (hKunifEta : ∃ Cg : ℝ, ∀ e ∈ H, ∀ x ∈ U, ∀ ω, Partials19b.gradNorm (L e x) ω ≤ Cg * Partials19b.wEnv 1 ω)
    {Θ : Set (Jet p)} (hbandK0 : centBandK (L η0) x₀ Θ h) (hΘc : IsCompact Θ) (hΘv : Convex ℝ Θ) (hx₀Θ : x₀ ∈ Θ)
    (hΘ : ∀ x ∈ Θ, x ∈ U ∧ |x.2.2 - x₀.2.2| < cmEps d x₀ / 2)
    (hKiii0 : centKiii (L η0) x₀ Θ h (centDelta Dd (L η0) x₀ h)) {Θ' : Set (Jet p)}
    (hΘ' : ∀ x ∈ Θ', x ∈ U ∧ |x.2.2 - x₀.2.2| < cmEps d x₀ / 2)
    (hΘ'o : IsOpen Θ') (hΘ'v : Convex ℝ Θ') (hsub : Θ ⊆ Θ') (hΘn : Θ ∈ 𝓝 x₀) :
    ∃ C₀ Cn : ℝ, ∀ Cr, C₀ ≤ Cr → ∀ (A0 : P3Atoms (p + 2) r N) (nobs : ℕ → ℝ) (H1 : Set (P3Vec r)),
      H1 ⊆ H → IsClosed H1 → H1.Nonempty →
      let M := (centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0).toModel
        (cnJAtoms_KU 2 hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0 Cr Cn A0)
      M.AllHyp nobs (P3near M (iBeta p) (fun n => Real.log (1 / h n)) (2 * 1) (centU x₀ Θ' h (centDelta Dd (L η0) x₀ h)))
        (P3near M (iBeta p) (fun n => Real.log (1 / h n)) 1 (centU x₀ Θ h (centDelta Dd (L η0) x₀ h))) H H1 := by
  have hH := hHU.toAssHS
  have hΔ := (centDelta_pos (hH.F η0 hH.η0_mem) hd hh hh1 hDd0 hG0)
  have hgrid' : ∀ n j, h n • zE (m n j) ∈ Dd := fun n j => (hgrid n (m n j)).2 ⟨j, rfl⟩
  have hcD : 0 < (volume (closure Dd)).toReal / (2 * π) ^ d := div_pos hDd0 (pow_pos (by positivity) _)
  have hES := centEnv_gridEnvSys_of_assF (hH.F η0 hH.η0_mem) hd hh hh1 htend hΔ hcD (fun n a => rfl) hG0.choose_spec
  have hscale := centDelta_log_tendsto_zero hh hh1 (fun n a => (hΔ n a).le) hES
  obtain ⟨Cb, hCb, hsymb0⟩ := cnGrid_pcSymbNearU hH hKη hU hx₀ N (centDelta Dd (L η0) x₀ h) none h m (centDelta_pos (hH.F η0 hH.η0_mem) hd hh hh1 hDd0 hG0) hh hh1 hm Θ htend (Θ' := Θ')
    (fun x hx => (hΘ' x hx).1)
  obtain ⟨C₁, Cn, hglob⟩ := cnRepJ_hypGlobalVerif_KU hKη hU hx₀ N (centDelta Dd (L η0) x₀ h) none h m hΔ hh hh1 hm 2 (by norm_num)
    (γ := γ) hHU h2 hUc hHc hHi hN hDd hDd0 hgrid' hES
  obtain ⟨C3, hloc⟩ := cnJ_localF5U hHU hKη hU hUc hx₀ hd N h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid hH.η0_mem
    hG0 hG2 hΓ
  have hCs1 : (0 : ℝ) < max Cb 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  refine ⟨max C₁ C3, Cn, fun Cr hCr A0 nobs H1 hH1 hcl hne => ?_⟩
  intro M
  obtain ⟨hL, hF5⟩ := hloc Cr ((le_max_right _ _).trans hCr) Cn A0 nobs
  have hcalU0 : ∀ᶠ n in atTop, ∀ u ∈ (centU x₀ Θ' h (centDelta Dd (L η0) x₀ h)) n,
      (centSliceU hH hKη hU hx₀ N (centDelta Dd (L η0) x₀ h) none h m (centDelta_pos (hH.F η0 hH.η0_mem) hd hh hh1 hDd0 hG0) hh hh1 hm η0).pt n (WithLp.toLp 2 u.ofLp) ∈ (centSliceU hH hKη hU hx₀ N (centDelta Dd (L η0) x₀ h) none h m (centDelta_pos (hH.F η0 hH.η0_mem) hd hh hh1 hDd0 hG0) hh hh1 hm η0).Θ' n ∧
      |centDelta Dd (L η0) x₀ h n (Fin.succ (Fin.last p)) * u.ofLp (Fin.succ (Fin.last p))| < cmEps d x₀ / 2 :=
    Eventually.of_forall fun n u hu => by
      rw [WithLp.toLp_ofLp]
      exact ⟨(hΘ' _ hu).1, centU_beta_lt (fun x hx => (hΘ' x hx).2) hu⟩
  have hnear := P3near_two_sub_cnNear_KU hH hKη hU hx₀ N (centDelta Dd (L η0) x₀ h) none h m (centDelta_pos (hH.F η0 hH.η0_mem) hd hh hh1 hDd0 hG0) hh hh1 hm M rfl (fun n => rfl) (fun n => rfl) _ hcalU0
  have hgl := hglob Cr ((le_max_left _ _).trans hCr) A0 d _ hnear
    (cnGridU hH hKη hU hx₀ N (centDelta Dd (L η0) x₀ h) none h m (centDelta_pos (hH.F η0 hH.η0_mem) hd hh hh1 hDd0 hG0) hh hh1 hm Θ (cnJAtoms_KU 2 hH hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hH.η0_mem hG0 Cr Cn A0)) nobs
  exact allHyp_near_one
    ((centNuisDU hH hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hH.η0_mem hG0).isCovModel_toModel
      (cnJAtoms_KU 2 hH hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hH.η0_mem hG0 Cr Cn A0)).toP3IsCovAt
    (cnGrid_nearLinkU hH hKη hU hx₀ N (centDelta Dd (L η0) x₀ h) none h m (centDelta_pos (hH.F η0 hH.η0_mem) hd hh hh1 hDd0 hG0) hh hh1 hm Θ hΘ _ htend hscale)
    (cnGrid_kLinkU hH hKη hU hx₀ N (centDelta Dd (L η0) x₀ h) none h m (centDelta_pos (hH.F η0 hH.η0_mem) hd hh hh1 hDd0 hG0) hh hh1 hm Θ _) nobs
    (cnHypPU hHU hHc hKη hU hUc hx₀ hd N h m hh hh1 hm htend hDd0 hH.η0_mem hG0 hΘc hΘ'o hΘ'v hsub hΘn _) hL hF5 hgl
    ((hsymb0 _).mono (le_max_left Cb 1) (fun n a ω => mul_nonneg (hΔ n a).le (centEnv_nonneg _ a ω)))
    (hCb.trans (le_max_left _ _))
    (centEnvNear (fun j => ((hH.F η0 hH.η0_mem).order j).1) hh hh1 htend)
    (centNuisRawNearU hH hKη hU hx₀ N (centDelta Dd (L η0) x₀ h) none h m (centDelta_pos (hH.F η0 hH.η0_mem) hd hh hh1 hDd0 hG0) hh hh1 hm Θ (R := (hΘc.isBounded.subset_closedBall x₀).choose)
      (fun x hx => Metric.mem_closedBall.1 ((hΘc.isBounded.subset_closedBall x₀).choose_spec hx)) _)
    (cnGrid_pcKLowerFromU hH hKη hU hx₀ N h m hh hh1 hm hUc (L0 := L η0) (by rw [cnH_of_mem hH.η0_mem]) hd htend
      hDm hDd hDd0 hDf hgrid hG0 hΔ Θ (fun x hx => (hΘ x hx).1) hCs1 _ _)
    (cnGrid_pcKSpecU hH hKη hU hx₀ N (centDelta Dd (L η0) x₀ h) none h m (centDelta_pos (hH.F η0 hH.η0_mem) hd hh hh1 hDd0 hG0) hh hh1 hm Θ _ htend _) ⟨hKη, hKunifEta⟩ hKiii0 (Or.inr ⟨hH, C2, d2ηL, h2⟩) hH1 hcl hne

end allHypU

end MLEJets.Bridge
