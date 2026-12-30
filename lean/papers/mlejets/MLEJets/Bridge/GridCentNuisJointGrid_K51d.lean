import MLEJets.Bridge.GridCentNuisGrid_K51d

/-!
# `thm:jointbeta`, centred model with nuisance: reductions with the grid structure fixed to `cnGrid`

* **`centNuis_jointbeta_reduce_grid_51d`** (ML), **`centNuis_jointbeta_reml_reduce_grid_51d`** (REML),
  **`centNuis_jointbeta_prof_reduce_grid_51d`** (profile ML): the `_far_51d` reductions with `G = cnGrid Θ A`
  (atoms = the paper's assumptions), `calU = centU Θ'` for a second box `Θ'` (domain of `centModel`), and the near
  link `LN`, the K-link `LK`, `hcalU`, `hsymb` (for every `Cs ≥ Cs₀`), `hspec`, `hAu`, `hband`, `hKiii`, `hHb`
  discharged from: K(i) at every `η ∈ H` (`hKη`), `hKunifEta`, K(ii) at `η₀` (`hbandK0`), K(iii) at `η₀`
  (`hKiii0`, coordinates normed by `Δ_h(η*)`), Assumption H, `AssH2S`.

Remaining inputs: `hL` (`Local`), `hF5`, `hP` (`HypP (centU Θ') (centU Θ) H H`), `hlow` (`lem:pc-K` lower bound;
`hMenv` for the profile criterion).

No `sorry`, no `axiom`.
-/

noncomputable section

universe u
set_option autoImplicit false

namespace MLEJets.Bridge

open Real MeasureTheory Filter Topology Matrix ProbabilityTheory GaussianLean GaussianLean.Skeleton
open GaussianLean.Poisson MLEJets.Partials19b AsymptoticStats GaussianLean.TaperGrid GaussianLean.L2Compression
open P3Model P3Grid

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {p r d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

section redGrid

variable {L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    {H H' : Set (P3Vec r)} {η0 : P3Vec r} {γ' CN C2 : ℝ}
    {dηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {dηpd : P3Vec r → Jet p → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {d2ηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] P3Vec r →L[ℝ] ℝ}

set_option maxHeartbeats 6400000 in
/-- **centNuis_jointbeta_reduce_grid_51d**: `centNuis_jointbeta_reduce_far_51d` with the grid structure fixed to `cnGrid` (atoms = the paper's
assumptions K(i) at every `η` with `hKunifEta`, K(ii)/K(iii) at `η₀`, Assumption H, thm:jointbeta's `|∂²_η log f| ≤ Cw_{γ'}`),
`calU = centU Θ'`, and `LN`, `LK`, `hcalU`, `hsymb` (for every `Cs ≥ Cs₀`), `hspec`, `hAu`, `hband`, `hKiii`, `hHb`
discharged. Remaining: `hL`, `hF5`, `hP`, `hlow` (and `hMenv` for the profile criterion). -/
theorem centNuis_jointbeta_reduce_grid_51d (hHU : AssHSU L x₀ U γ H H' η0 γ' CN dηL dηpd)
    (h2 : AssH2S L U H' γ' C2 dηL d2ηL) (hHc : Convex ℝ H) (hHi : (interior H).Nonempty) (hU : IsOpen U)
    (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U) (hd : 1 ≤ d) (N : ℕ → ℕ) (hN : ∀ n, 0 < N n) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    {ηs : P3Vec r} (hηs : ηs ∈ H)
    (hG : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (h n) 0, centEnv γ (h n) a ω ^ 2 ≤
      C * ((volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
        ∫ ω in gridCube (d := d) (h n) 0, centSym (L ηs) x₀ (h n) a ω * centSym (L ηs) x₀ (h n) a ω))
    {Γ : Matrix (Fin (p + 2)) (Fin (p + 2)) ℝ}
    (hG2 : Tendsto (fun n => P3norm (fun a => centDelta Dd (L ηs) x₀ h n a)
      (p3JmatS h (fun n a => centSym (L ηs) x₀ (h n) a) ((volume (closure Dd)).toReal / (2 * π) ^ d) n)) atTop (𝓝 Γ))
    (hΓ : Γ.PosDef) (hKη : ∀ e ∈ H, centAssKi (L e) U γ)
    (hKunifEta : ∃ Cg : ℝ, ∀ e ∈ H, ∀ x ∈ U, ∀ ω, Partials19b.gradNorm (L e x) ω ≤ Cg * Partials19b.wEnv 1 ω)
    {Θ : Set (Jet p)} (hbandK0 : centBandK (L η0) x₀ Θ h) (hΘc : IsCompact Θ) (hΘv : Convex ℝ Θ) (hx₀Θ : x₀ ∈ Θ)
    (hΘ : ∀ x ∈ Θ, (x ∈ U ∧ dist x x₀ < 1) ∧ |x.2.2 - x₀.2.2| < cmEps d x₀ / 2)
    (hKiii0 : centKiii (L η0) x₀ Θ h (centDelta Dd (L ηs) x₀ h)) {Θ' : Set (Jet p)}
    (hΘ' : ∀ x ∈ Θ', (x ∈ U ∧ dist x x₀ < 1) ∧ |x.2.2 - x₀.2.2| < cmEps d x₀ / 2) :
    ∃ Cs₀ : ℝ, ∀ Cs, Cs₀ ≤ Cs → ∃ C₀ Cn : ℝ, ∀ Cr, C₀ ≤ Cr → ∀ (A0 : P3Atoms (p + 2) r N) (nobs : ℕ → ℝ)
    (hL : ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).toModel
        (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A0)).Local nobs)
    (hF5 : ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).toModel
        (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A0)).HypF5)
    (H1 : Set (P3Vec r))
    (hP : ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).toModel
        (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A0)).HypP (centU x₀ Θ' h (centDelta Dd (L ηs) x₀ h)) (centU x₀ Θ h (centDelta Dd (L ηs) x₀ h)) H H)
    (hlow : P3PcKLowerFrom (cnGrid hHU.toAssHS hU hUc hx₀ N (centDelta Dd (L ηs) x₀ h) none h m (centDelta_pos (hHU.toAssHS.F ηs hηs) hd hh hh1 hDd0 hG) hh hh1 hm Θ (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A0)) h (centSlice hHU.toAssHS hU hUc hx₀ N (centDelta Dd (L ηs) x₀ h) none h m (centDelta_pos (hHU.toAssHS.F ηs hηs) hd hh hh1 hDd0 hG) hh hh1 hm η0).fuN
      (fun n u => (centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).Sig n u
        (centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).η0)
      (p3mbar ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).toModel
        (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A0)).Δ (fun n a ω => centEnv γ (h n) a ω) Cs)
      (P3near ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).toModel
        (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A0)) (iBeta p) (fun n => Real.log (1 / h n)) 1 (centU x₀ Θ h (centDelta Dd (L ηs) x₀ h))))
    (hH1 : H1 ⊆ H) (hcl : IsClosed H1) (hηsH1 : ηs ∈ H1),
    P3JointMLTarget ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).toModel
        (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A0)) (centU x₀ Θ h (centDelta Dd (L ηs) x₀ h)) H1 Γ := by
  have hΔ := centDelta_pos (hHU.toAssHS.F ηs hηs) hd hh hh1 hDd0 hG
  have hcD : 0 < (volume (closure Dd)).toReal / (2 * π) ^ d := div_pos hDd0 (pow_pos (by positivity) _)
  have hES := centEnv_gridEnvSys_of_assF (hHU.toAssHS.F ηs hηs) hd hh hh1 htend hΔ hcD (fun n a => rfl) hG.choose_spec
  have hscale := centDelta_log_tendsto_zero hh hh1 (fun n a => (hΔ n a).le) hES
  obtain ⟨Cb, hCb, hsymb0⟩ := cnGrid_pcSymbNear hHU.toAssHS hU hUc hx₀ N (centDelta Dd (L ηs) x₀ h) none h m (centDelta_pos (hHU.toAssHS.F ηs hηs) hd hh hh1 hDd0 hG) hh hh1 hm Θ htend (Θ' := Θ') (fun x hx => (hΘ' x hx).1)
  refine ⟨Cb, fun Cs hCs => ?_⟩
  obtain ⟨C₀, Cn, hred⟩ := centNuis_jointbeta_reduce_far_51d hHU h2 hHc hHi hU hUc hx₀ hd N hN h m hh hh1 hm htend hDm hDd hDd0 hDf
    hgrid hηs hG hG2 hΓ hKη hKunifEta hbandK0 hΘc hΘv hx₀Θ hΘ (fu := (centSlice hHU.toAssHS hU hUc hx₀ N (centDelta Dd (L ηs) x₀ h) none h m (centDelta_pos (hHU.toAssHS.F ηs hηs) hd hh hh1 hDd0 hG) hh hh1 hm η0).fuN)
    (Dr := (fun n v ω => (centSlice hHU.toAssHS hU hUc hx₀ N (centDelta Dd (L ηs) x₀ h) none h m (centDelta_pos (hHU.toAssHS.F ηs hηs) hd hh hh1 hDd0 hG) hh hh1 hm η0).DrN n v η0 (WithLp.toLp 2 ω, 0))) (Cs := Cs)
  have hcalU0 : ∀ᶠ n in atTop, ∀ u ∈ (centU x₀ Θ' h (centDelta Dd (L ηs) x₀ h)) n,
      (centSlice hHU.toAssHS hU hUc hx₀ N (centDelta Dd (L ηs) x₀ h) none h m (centDelta_pos (hHU.toAssHS.F ηs hηs) hd hh hh1 hDd0 hG) hh hh1 hm η0).pt n (WithLp.toLp 2 u.ofLp) ∈
      (centSlice hHU.toAssHS hU hUc hx₀ N (centDelta Dd (L ηs) x₀ h) none h m (centDelta_pos (hHU.toAssHS.F ηs hηs) hd hh hh1 hDd0 hG) hh hh1 hm η0).Θ' n :=
    Eventually.of_forall fun n u hu => by
      rw [WithLp.toLp_ofLp]
      obtain ⟨⟨h1, h2⟩, h3⟩ := hΘ' _ hu
      exact ⟨⟨h1, Metric.mem_ball.2 h2⟩, h3⟩
  refine ⟨C₀, Cn, fun Cr hCr A0 nobs hL hF5 H1 hP hlow hH1 hcl hηsH1 => ?_⟩
  exact hred Cr hCr A0 nobs (cnGrid hHU.toAssHS hU hUc hx₀ N (centDelta Dd (L ηs) x₀ h) none h m (centDelta_pos (hHU.toAssHS.F ηs hηs) hd hh hh1 hDd0 hG) hh hh1 hm Θ (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A0)) (centU x₀ Θ' h (centDelta Dd (L ηs) x₀ h)) (cnGrid_nearLink hHU.toAssHS hU hUc hx₀ N (centDelta Dd (L ηs) x₀ h) none h m (centDelta_pos (hHU.toAssHS.F ηs hηs) hd hh hh1 hDd0 hG) hh hh1 hm Θ hΘ (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A0) htend hscale) (cnGrid_kLink hHU.toAssHS hU hUc hx₀ N (centDelta Dd (L ηs) x₀ h) none h m (centDelta_pos (hHU.toAssHS.F ηs hηs) hd hh hh1 hDd0 hG) hh hh1 hm Θ (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A0)) hL hF5 H1 hP hcalU0 ((hsymb0 (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A0)).mono hCs (fun n a ω => mul_nonneg (hΔ n a).le (centEnv_nonneg _ a ω))) (hCb.trans hCs) hlow (cnGrid_pcKSpec hHU.toAssHS hU hUc hx₀ N (centDelta Dd (L ηs) x₀ h) none h m (centDelta_pos (hHU.toAssHS.F ηs hηs) hd hh hh1 hDd0 hG) hh hh1 hm Θ (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A0) htend _) ⟨hKη, hKunifEta⟩ hbandK0 hKiii0 ⟨hHU.toAssHS, C2, d2ηL, h2⟩ hH1 hcl hηsH1

set_option maxHeartbeats 6400000 in
/-- **centNuis_jointbeta_reml_reduce_grid_51d**: `centNuis_jointbeta_reml_reduce_far_51d` with the grid structure fixed to `cnGrid` (atoms = the paper's
assumptions K(i) at every `η` with `hKunifEta`, K(ii)/K(iii) at `η₀`, Assumption H, thm:jointbeta's `|∂²_η log f| ≤ Cw_{γ'}`),
`calU = centU Θ'`, and `LN`, `LK`, `hcalU`, `hsymb` (for every `Cs ≥ Cs₀`), `hspec`, `hAu`, `hband`, `hKiii`, `hHb`
discharged. Remaining: `hL`, `hF5`, `hP`, `hlow` (and `hMenv` for the profile criterion). -/
theorem centNuis_jointbeta_reml_reduce_grid_51d (hHU : AssHSU L x₀ U γ H H' η0 γ' CN dηL dηpd)
    (h2 : AssH2S L U H' γ' C2 dηL d2ηL) (hHc : Convex ℝ H) (hHi : (interior H).Nonempty) (hU : IsOpen U)
    (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U) (hd : 1 ≤ d) (N : ℕ → ℕ) (hN : ∀ n, 0 < N n) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    {ηs : P3Vec r} (hηs : ηs ∈ H)
    (hG : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (h n) 0, centEnv γ (h n) a ω ^ 2 ≤
      C * ((volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
        ∫ ω in gridCube (d := d) (h n) 0, centSym (L ηs) x₀ (h n) a ω * centSym (L ηs) x₀ (h n) a ω))
    {Γ : Matrix (Fin (p + 2)) (Fin (p + 2)) ℝ}
    (hG2 : Tendsto (fun n => P3norm (fun a => centDelta Dd (L ηs) x₀ h n a)
      (p3JmatS h (fun n a => centSym (L ηs) x₀ (h n) a) ((volume (closure Dd)).toReal / (2 * π) ^ d) n)) atTop (𝓝 Γ))
    (hΓ : Γ.PosDef) (hKη : ∀ e ∈ H, centAssKi (L e) U γ)
    (hKunifEta : ∃ Cg : ℝ, ∀ e ∈ H, ∀ x ∈ U, ∀ ω, Partials19b.gradNorm (L e x) ω ≤ Cg * Partials19b.wEnv 1 ω)
    {Θ : Set (Jet p)} (hbandK0 : centBandK (L η0) x₀ Θ h) (hΘc : IsCompact Θ) (hΘv : Convex ℝ Θ) (hx₀Θ : x₀ ∈ Θ)
    (hΘ : ∀ x ∈ Θ, (x ∈ U ∧ dist x x₀ < 1) ∧ |x.2.2 - x₀.2.2| < cmEps d x₀ / 2)
    (hKiii0 : centKiii (L η0) x₀ Θ h (centDelta Dd (L ηs) x₀ h)) {Θ' : Set (Jet p)}
    (hΘ' : ∀ x ∈ Θ', (x ∈ U ∧ dist x x₀ < 1) ∧ |x.2.2 - x₀.2.2| < cmEps d x₀ / 2) :
    ∃ Cs₀ : ℝ, ∀ Cs, Cs₀ ≤ Cs → ∃ C₀ Cn : ℝ, ∀ Cr, C₀ ≤ Cr → ∀ (A00 : P3Atoms (p + 2) r N)
    {r₀ : ℕ} {k : ℕ → ℕ} (X : ∀ n, Matrix (Fin (N n)) (Fin r₀) ℝ) (hX : ∀ n, Function.Injective (X n).mulVec)
    (Ac : ∀ n, Matrix (Fin (N n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = N n)
    (nobs : ℕ → ℝ)
    (hL : ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).Local nobs)
    (hF5 : ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).HypF5)
    (H1 : Set (P3Vec r))
    (hP : ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).HypP (centU x₀ Θ' h (centDelta Dd (L ηs) x₀ h)) (centU x₀ Θ h (centDelta Dd (L ηs) x₀ h)) H H)
    (hlow : P3PcKLowerFrom (cnGrid hHU.toAssHS hU hUc hx₀ N (centDelta Dd (L ηs) x₀ h) none h m (centDelta_pos (hHU.toAssHS.F ηs hηs) hd hh hh1 hDd0 hG) hh hh1 hm Θ ((cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00).withReml (centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).toCovData Ac (fun n => contrasts_injective (X n) (hX n) (Ac n) (hspan n) (hk n)))) h (centSlice hHU.toAssHS hU hUc hx₀ N (centDelta Dd (L ηs) x₀ h) none h m (centDelta_pos (hHU.toAssHS.F ηs hηs) hd hh hh1 hDd0 hG) hh hh1 hm η0).fuN (fun n u => (centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).Sig n u (centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).η0)
      (p3mbar ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).Δ (fun n a ω => centEnv γ (h n) a ω) Cs) (P3near ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk) (iBeta p) (fun n => Real.log (1 / h n)) 1 (centU x₀ Θ h (centDelta Dd (L ηs) x₀ h))))
    (hH1 : H1 ⊆ H) (hcl : IsClosed H1) (hηsH1 : ηs ∈ H1),
    ∀ uh eh, ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).IsMax ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).Lreml (centU x₀ Θ h (centDelta Dd (L ηs) x₀ h)) H1 uh eh →
      ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).Expand uh ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).η0 ∧
      ((∀ n, AEMeasurable (uh n) (((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).QM ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).η0)) →
        TendstoInDistribution uh atTop id (fun _ => ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).QM ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).η0) (multivariateGaussian 0 Γ⁻¹)) := by
  have hΔ := centDelta_pos (hHU.toAssHS.F ηs hηs) hd hh hh1 hDd0 hG
  have hcD : 0 < (volume (closure Dd)).toReal / (2 * π) ^ d := div_pos hDd0 (pow_pos (by positivity) _)
  have hES := centEnv_gridEnvSys_of_assF (hHU.toAssHS.F ηs hηs) hd hh hh1 htend hΔ hcD (fun n a => rfl) hG.choose_spec
  have hscale := centDelta_log_tendsto_zero hh hh1 (fun n a => (hΔ n a).le) hES
  obtain ⟨Cb, hCb, hsymb0⟩ := cnGrid_pcSymbNear hHU.toAssHS hU hUc hx₀ N (centDelta Dd (L ηs) x₀ h) none h m (centDelta_pos (hHU.toAssHS.F ηs hηs) hd hh hh1 hDd0 hG) hh hh1 hm Θ htend (Θ' := Θ') (fun x hx => (hΘ' x hx).1)
  refine ⟨Cb, fun Cs hCs => ?_⟩
  obtain ⟨C₀, Cn, hred⟩ := centNuis_jointbeta_reml_reduce_far_51d hHU h2 hHc hHi hU hUc hx₀ hd N hN h m hh hh1 hm htend hDm hDd hDd0 hDf
    hgrid hηs hG hG2 hΓ hKη hKunifEta hbandK0 hΘc hΘv hx₀Θ hΘ (fu := (centSlice hHU.toAssHS hU hUc hx₀ N (centDelta Dd (L ηs) x₀ h) none h m (centDelta_pos (hHU.toAssHS.F ηs hηs) hd hh hh1 hDd0 hG) hh hh1 hm η0).fuN)
    (Dr := (fun n v ω => (centSlice hHU.toAssHS hU hUc hx₀ N (centDelta Dd (L ηs) x₀ h) none h m (centDelta_pos (hHU.toAssHS.F ηs hηs) hd hh hh1 hDd0 hG) hh hh1 hm η0).DrN n v η0 (WithLp.toLp 2 ω, 0))) (Cs := Cs)
  have hcalU0 : ∀ᶠ n in atTop, ∀ u ∈ (centU x₀ Θ' h (centDelta Dd (L ηs) x₀ h)) n,
      (centSlice hHU.toAssHS hU hUc hx₀ N (centDelta Dd (L ηs) x₀ h) none h m (centDelta_pos (hHU.toAssHS.F ηs hηs) hd hh hh1 hDd0 hG) hh hh1 hm η0).pt n (WithLp.toLp 2 u.ofLp) ∈
      (centSlice hHU.toAssHS hU hUc hx₀ N (centDelta Dd (L ηs) x₀ h) none h m (centDelta_pos (hHU.toAssHS.F ηs hηs) hd hh hh1 hDd0 hG) hh hh1 hm η0).Θ' n :=
    Eventually.of_forall fun n u hu => by
      rw [WithLp.toLp_ofLp]
      obtain ⟨⟨h1, h2⟩, h3⟩ := hΘ' _ hu
      exact ⟨⟨h1, Metric.mem_ball.2 h2⟩, h3⟩
  refine ⟨C₀, Cn, fun Cr hCr A00 r₀ k X hX Ac hspan hk nobs hL hF5 H1 hP hlow hH1 hcl hηsH1 => ?_⟩
  exact hred Cr hCr A00 X hX Ac hspan hk nobs (cnGrid hHU.toAssHS hU hUc hx₀ N (centDelta Dd (L ηs) x₀ h) none h m (centDelta_pos (hHU.toAssHS.F ηs hηs) hd hh hh1 hDd0 hG) hh hh1 hm Θ ((cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00).withReml (centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).toCovData Ac (fun n => contrasts_injective (X n) (hX n) (Ac n) (hspan n) (hk n)))) (centU x₀ Θ' h (centDelta Dd (L ηs) x₀ h)) (cnGrid_nearLink hHU.toAssHS hU hUc hx₀ N (centDelta Dd (L ηs) x₀ h) none h m (centDelta_pos (hHU.toAssHS.F ηs hηs) hd hh hh1 hDd0 hG) hh hh1 hm Θ hΘ ((cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00).withReml (centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).toCovData Ac (fun n => contrasts_injective (X n) (hX n) (Ac n) (hspan n) (hk n))) htend hscale) (cnGrid_kLink hHU.toAssHS hU hUc hx₀ N (centDelta Dd (L ηs) x₀ h) none h m (centDelta_pos (hHU.toAssHS.F ηs hηs) hd hh hh1 hDd0 hG) hh hh1 hm Θ ((cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00).withReml (centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).toCovData Ac (fun n => contrasts_injective (X n) (hX n) (Ac n) (hspan n) (hk n)))) hL hF5 H1 hP hcalU0 ((hsymb0 ((cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00).withReml (centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).toCovData Ac (fun n => contrasts_injective (X n) (hX n) (Ac n) (hspan n) (hk n)))).mono hCs (fun n a ω => mul_nonneg (hΔ n a).le (centEnv_nonneg _ a ω))) (hCb.trans hCs) hlow (cnGrid_pcKSpec hHU.toAssHS hU hUc hx₀ N (centDelta Dd (L ηs) x₀ h) none h m (centDelta_pos (hHU.toAssHS.F ηs hηs) hd hh hh1 hDd0 hG) hh hh1 hm Θ ((cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00).withReml (centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).toCovData Ac (fun n => contrasts_injective (X n) (hX n) (Ac n) (hspan n) (hk n))) htend _) ⟨hKη, hKunifEta⟩ hbandK0 hKiii0 ⟨hHU.toAssHS, C2, d2ηL, h2⟩ hH1 hcl hηsH1

set_option maxHeartbeats 6400000 in
/-- **centNuis_jointbeta_prof_reduce_grid_51d**: `centNuis_jointbeta_prof_reduce_far_51d` with the grid structure fixed to `cnGrid` (atoms = the paper's
assumptions K(i) at every `η` with `hKunifEta`, K(ii)/K(iii) at `η₀`, Assumption H, thm:jointbeta's `|∂²_η log f| ≤ Cw_{γ'}`),
`calU = centU Θ'`, and `LN`, `LK`, `hcalU`, `hsymb` (for every `Cs ≥ Cs₀`), `hspec`, `hAu`, `hband`, `hKiii`, `hHb`
discharged. Remaining: `hL`, `hF5`, `hP`, `hlow` (and `hMenv` for the profile criterion). -/
theorem centNuis_jointbeta_prof_reduce_grid_51d (hHU : AssHSU L x₀ U γ H H' η0 γ' CN dηL dηpd)
    (h2 : AssH2S L U H' γ' C2 dηL d2ηL) (hHc : Convex ℝ H) (hHi : (interior H).Nonempty) (hU : IsOpen U)
    (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U) (hd : 1 ≤ d) (N : ℕ → ℕ) (hN : ∀ n, 0 < N n) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    {ηs : P3Vec r} (hηs : ηs ∈ H)
    (hG : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (h n) 0, centEnv γ (h n) a ω ^ 2 ≤
      C * ((volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
        ∫ ω in gridCube (d := d) (h n) 0, centSym (L ηs) x₀ (h n) a ω * centSym (L ηs) x₀ (h n) a ω))
    {Γ : Matrix (Fin (p + 2)) (Fin (p + 2)) ℝ}
    (hG2 : Tendsto (fun n => P3norm (fun a => centDelta Dd (L ηs) x₀ h n a)
      (p3JmatS h (fun n a => centSym (L ηs) x₀ (h n) a) ((volume (closure Dd)).toReal / (2 * π) ^ d) n)) atTop (𝓝 Γ))
    (hΓ : Γ.PosDef) (hKη : ∀ e ∈ H, centAssKi (L e) U γ)
    (hKunifEta : ∃ Cg : ℝ, ∀ e ∈ H, ∀ x ∈ U, ∀ ω, Partials19b.gradNorm (L e x) ω ≤ Cg * Partials19b.wEnv 1 ω)
    {Θ : Set (Jet p)} (hbandK0 : centBandK (L η0) x₀ Θ h) (hΘc : IsCompact Θ) (hΘv : Convex ℝ Θ) (hx₀Θ : x₀ ∈ Θ)
    (hΘ : ∀ x ∈ Θ, (x ∈ U ∧ dist x x₀ < 1) ∧ |x.2.2 - x₀.2.2| < cmEps d x₀ / 2)
    (hKiii0 : centKiii (L η0) x₀ Θ h (centDelta Dd (L ηs) x₀ h)) {Θ' : Set (Jet p)}
    (hΘ' : ∀ x ∈ Θ', (x ∈ U ∧ dist x x₀ < 1) ∧ |x.2.2 - x₀.2.2| < cmEps d x₀ / 2) :
    ∃ Cs₀ : ℝ, ∀ Cs, Cs₀ ≤ Cs → ∃ C₀ Cn : ℝ, ∀ Cr, C₀ ≤ Cr → ∀ (A00 : P3Atoms (p + 2) r N)
    {r₀ : ℕ} {k : ℕ → ℕ} (X : ∀ n, Matrix (Fin (N n)) (Fin r₀) ℝ) (hX : ∀ n, Function.Injective (X n).mulVec)
    (Ac : ∀ n, Matrix (Fin (N n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = N n)
    (nobs : ℕ → ℝ)
    (hMenv : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ a x, (cnJRep hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr).M n a x ≤ ε)
    (hL : ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).Local nobs)
    (hF5 : ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).HypF5)
    (H1 : Set (P3Vec r))
    (hP : ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).HypP (centU x₀ Θ' h (centDelta Dd (L ηs) x₀ h)) (centU x₀ Θ h (centDelta Dd (L ηs) x₀ h)) H H)
    (hlow : P3PcKLowerFrom (cnGrid hHU.toAssHS hU hUc hx₀ N (centDelta Dd (L ηs) x₀ h) none h m (centDelta_pos (hHU.toAssHS.F ηs hηs) hd hh hh1 hDd0 hG) hh hh1 hm Θ ((cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00).withReml (centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).toCovData Ac (fun n => contrasts_injective (X n) (hX n) (Ac n) (hspan n) (hk n)))) h (centSlice hHU.toAssHS hU hUc hx₀ N (centDelta Dd (L ηs) x₀ h) none h m (centDelta_pos (hHU.toAssHS.F ηs hηs) hd hh hh1 hDd0 hG) hh hh1 hm η0).fuN (fun n u => (centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).Sig n u (centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).η0)
      (p3mbar ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).Δ (fun n a ω => centEnv γ (h n) a ω) Cs) (P3near ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk) (iBeta p) (fun n => Real.log (1 / h n)) 1 (centU x₀ Θ h (centDelta Dd (L ηs) x₀ h))))
    (hH1 : H1 ⊆ H) (hcl : IsClosed H1) (hηsH1 : ηs ∈ H1),
    ∀ uh eh, ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).IsMax (p3Lpr (M := ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk))
          (meanDataOfSpan (centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).toCovData X hX Ac hspan hk)) (centU x₀ Θ h (centDelta Dd (L ηs) x₀ h)) H1 uh eh →
      ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).Expand uh ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).η0 ∧
      ((∀ n, AEMeasurable (uh n) (((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).QM ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).η0)) →
        TendstoInDistribution uh atTop id (fun _ => ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).QM ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).η0) (multivariateGaussian 0 Γ⁻¹)) := by
  have hΔ := centDelta_pos (hHU.toAssHS.F ηs hηs) hd hh hh1 hDd0 hG
  have hcD : 0 < (volume (closure Dd)).toReal / (2 * π) ^ d := div_pos hDd0 (pow_pos (by positivity) _)
  have hES := centEnv_gridEnvSys_of_assF (hHU.toAssHS.F ηs hηs) hd hh hh1 htend hΔ hcD (fun n a => rfl) hG.choose_spec
  have hscale := centDelta_log_tendsto_zero hh hh1 (fun n a => (hΔ n a).le) hES
  obtain ⟨Cb, hCb, hsymb0⟩ := cnGrid_pcSymbNear hHU.toAssHS hU hUc hx₀ N (centDelta Dd (L ηs) x₀ h) none h m (centDelta_pos (hHU.toAssHS.F ηs hηs) hd hh hh1 hDd0 hG) hh hh1 hm Θ htend (Θ' := Θ') (fun x hx => (hΘ' x hx).1)
  refine ⟨Cb, fun Cs hCs => ?_⟩
  obtain ⟨C₀, Cn, hred⟩ := centNuis_jointbeta_prof_reduce_far_51d hHU h2 hHc hHi hU hUc hx₀ hd N hN h m hh hh1 hm htend hDm hDd hDd0 hDf
    hgrid hηs hG hG2 hΓ hKη hKunifEta hbandK0 hΘc hΘv hx₀Θ hΘ (fu := (centSlice hHU.toAssHS hU hUc hx₀ N (centDelta Dd (L ηs) x₀ h) none h m (centDelta_pos (hHU.toAssHS.F ηs hηs) hd hh hh1 hDd0 hG) hh hh1 hm η0).fuN)
    (Dr := (fun n v ω => (centSlice hHU.toAssHS hU hUc hx₀ N (centDelta Dd (L ηs) x₀ h) none h m (centDelta_pos (hHU.toAssHS.F ηs hηs) hd hh hh1 hDd0 hG) hh hh1 hm η0).DrN n v η0 (WithLp.toLp 2 ω, 0))) (Cs := Cs)
  have hcalU0 : ∀ᶠ n in atTop, ∀ u ∈ (centU x₀ Θ' h (centDelta Dd (L ηs) x₀ h)) n,
      (centSlice hHU.toAssHS hU hUc hx₀ N (centDelta Dd (L ηs) x₀ h) none h m (centDelta_pos (hHU.toAssHS.F ηs hηs) hd hh hh1 hDd0 hG) hh hh1 hm η0).pt n (WithLp.toLp 2 u.ofLp) ∈
      (centSlice hHU.toAssHS hU hUc hx₀ N (centDelta Dd (L ηs) x₀ h) none h m (centDelta_pos (hHU.toAssHS.F ηs hηs) hd hh hh1 hDd0 hG) hh hh1 hm η0).Θ' n :=
    Eventually.of_forall fun n u hu => by
      rw [WithLp.toLp_ofLp]
      obtain ⟨⟨h1, h2⟩, h3⟩ := hΘ' _ hu
      exact ⟨⟨h1, Metric.mem_ball.2 h2⟩, h3⟩
  refine ⟨C₀, Cn, fun Cr hCr A00 r₀ k X hX Ac hspan hk nobs hMenv hL hF5 H1 hP hlow hH1 hcl hηsH1 => ?_⟩
  exact hred Cr hCr A00 X hX Ac hspan hk nobs hMenv (cnGrid hHU.toAssHS hU hUc hx₀ N (centDelta Dd (L ηs) x₀ h) none h m (centDelta_pos (hHU.toAssHS.F ηs hηs) hd hh hh1 hDd0 hG) hh hh1 hm Θ ((cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00).withReml (centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).toCovData Ac (fun n => contrasts_injective (X n) (hX n) (Ac n) (hspan n) (hk n)))) (centU x₀ Θ' h (centDelta Dd (L ηs) x₀ h)) (cnGrid_nearLink hHU.toAssHS hU hUc hx₀ N (centDelta Dd (L ηs) x₀ h) none h m (centDelta_pos (hHU.toAssHS.F ηs hηs) hd hh hh1 hDd0 hG) hh hh1 hm Θ hΘ ((cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00).withReml (centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).toCovData Ac (fun n => contrasts_injective (X n) (hX n) (Ac n) (hspan n) (hk n))) htend hscale) (cnGrid_kLink hHU.toAssHS hU hUc hx₀ N (centDelta Dd (L ηs) x₀ h) none h m (centDelta_pos (hHU.toAssHS.F ηs hηs) hd hh hh1 hDd0 hG) hh hh1 hm Θ ((cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00).withReml (centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).toCovData Ac (fun n => contrasts_injective (X n) (hX n) (Ac n) (hspan n) (hk n)))) hL hF5 H1 hP hcalU0 ((hsymb0 ((cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00).withReml (centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).toCovData Ac (fun n => contrasts_injective (X n) (hX n) (Ac n) (hspan n) (hk n)))).mono hCs (fun n a ω => mul_nonneg (hΔ n a).le (centEnv_nonneg _ a ω))) (hCb.trans hCs) hlow (cnGrid_pcKSpec hHU.toAssHS hU hUc hx₀ N (centDelta Dd (L ηs) x₀ h) none h m (centDelta_pos (hHU.toAssHS.F ηs hηs) hd hh hh1 hDd0 hG) hh hh1 hm Θ ((cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00).withReml (centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).toCovData Ac (fun n => contrasts_injective (X n) (hX n) (Ac n) (hspan n) (hk n))) htend _) ⟨hKη, hKunifEta⟩ hbandK0 hKiii0 ⟨hHU.toAssHS, C2, d2ηL, h2⟩ hH1 hcl hηsH1

end redGrid

end MLEJets.Bridge
