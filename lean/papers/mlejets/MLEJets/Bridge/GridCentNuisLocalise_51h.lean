import MLEJets.Bridge.GridCentNuisPaperG0_51h
import MLEJets.Bridge.P3CentModelU

/-!
# Towards removing the clipping of `centModel` in thm:jointbeta: the unclipped nuisance model and localisation

The thm:jointbeta theorems/51h hold for the nuisance model `centNuisCov`, whose slices are the clipped
centred models `centModel` (parameter set `U ∩ B(ϑ₀,1) ∩ {|β-β₀| < ε₀/2}`, the density at `ϑ₀` used outside), for
boxes `Θ ⊆ Θ'` inside that clipping domain. Here:

* `centSliceU`, `centNuisCovU`: the **unclipped** nuisance model, slices `centModelU` (parameter set `A_h⁻¹U`, the
  paper's `Θ'`, Assumption K(i) at every `η ∈ H`): its likelihood is the true Gaussian likelihood of the grid data at
  every `(ϑ, η) ∈ U × H`.
* `centNuisCovU_F_eq`, `_Sig_eq`, `_Sig_zero_eq`, `_dSig_eq`; model level `centNuisU_QM_eq`, `_Z_eq`, `_Γn_eq`,
  `_L_eq`: the two models agree at the truth (laws `P_{ϑ₀,η}`, scores `Zₙ(η)`, informations `Γₙ(η)`) and their
  likelihoods agree on the clipping domain.
* `P3Model.expand_localise`: **localisation** (general): if every maximiser over a smaller set `Uₛ ⊆ U_b` has the
  expansion, a maximiser over `Uₛ × H₁` exists, and a maximiser over `U_b × H₁` lies in `Uₛ` with probability
  tending to one, then it has the expansion.
* **`centNuis_jointbeta_unclipped_51h`** (ML, `η₀ ∈ H₁`): for the unclipped model and **any** compact `Θ_b ⊆ U`
  (the paper's box), every joint maximiser over `Θ_b × H₁` satisfies the conclusion of thm:jointbeta (expansion in the
  paper's norming `Δ_h(η₀)` and `⇒ N(0,Γ⁻¹)`), given a small box `Θ ⊆ Θ_b` in the clipping domain with the
  hypotheses of `centNuis_jointbeta_paper_eta0_51h`, **consistency** (`hcons`: the maximiser lies in `Θ` with
  probability tending to one) and **existence** of a maximiser over `Θ × H₁` (`hex`). The conclusion is not weakened;
  the remaining inputs `hcons`, `hex` are proof steps (consistency: `thm:far-U`(a) and `cor:lk-near` on the whole
  box), not assumptions of the paper.
* `centNuisLremlU`, `centNuisLprU` (true REML / profile criteria), `centNuisLremlU_eq`, `centNuisLprU_eq`,
  `isMax_clip_of_lremlU`, `isMax_clip_of_lprU`, and **`centNuis_jointbeta_reml_unclipped_51h`**,
  **`centNuis_jointbeta_prof_unclipped_51h`**: the same for REML and profile ML.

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

/-! ## Localisation (general) -/

section localise

variable {q r' : ℕ}

open Classical in
/-- **Localisation**: an exact maximiser over `U_b × H₁` that lies in `Uₛ ⊆ U_b` with probability tending to one
has the expansion of the maximisers over `Uₛ × H₁`, provided one maximiser over `Uₛ × H₁` exists. -/
theorem P3Model.expand_localise (M : P3Model q r') {Lik : ℕ → P3Vec q → P3Vec r' → M.Ω → ℝ}
    {Us Ub : ℕ → Set (P3Vec q)} {H1 : Set (P3Vec r')} (hsub : ∀ n, Us n ⊆ Ub n)
    (hloc : ∀ uh eh, M.IsMax Lik Us H1 uh eh → M.Expand uh M.η0)
    {u0 : ℕ → M.Ω → P3Vec q} {e0 : ℕ → M.Ω → P3Vec r'} (hex : M.IsMax Lik Us H1 u0 e0)
    {uh : ℕ → M.Ω → P3Vec q} {eh : ℕ → M.Ω → P3Vec r'} (hmax : M.IsMax Lik Ub H1 uh eh)
    (hcons : Tendsto (fun n => M.QM M.η0 {ω | uh n ω ∉ Us n}) atTop (𝓝 0)) :
    M.Expand uh M.η0 := by
  set uh' : ℕ → M.Ω → P3Vec q := fun n ω => if uh n ω ∈ Us n then uh n ω else u0 n ω
  set eh' : ℕ → M.Ω → P3Vec r' := fun n ω => if uh n ω ∈ Us n then eh n ω else e0 n ω
  have hmax' : M.IsMax Lik Us H1 uh' eh' := by
    intro n ω
    by_cases hω : uh n ω ∈ Us n
    · simp only [uh', eh', ite_eq_left hω]
      obtain ⟨-, he, hle⟩ := hmax n ω
      exact ⟨hω, he, fun u hu η hη => hle u (hsub n hu) η hη⟩
    · simp only [uh', eh', ite_eq_right hω]
      exact hex n ω
  have hexp' := hloc uh' eh' hmax'
  unfold P3Model.Expand at hexp' ⊢
  intro ε hε
  have h1 := hexp' ε hε
  have hsum := h1.add hcons
  rw [zero_add] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ => zero_le) fun n => ?_
  refine (measure_mono ?_).trans (measure_union_le _ _)
  intro ω hω
  by_cases hin : uh n ω ∈ Us n
  · left
    have : uh' n ω = uh n ω := ite_eq_left hin
    simp only [Set.mem_ofPred_eq] at hω ⊢
    rwa [this]
  · right
    exact hin

end localise

/-! ## The unclipped nuisance model -/

section unclipped

variable {L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    {H H' : Set (P3Vec r)} {η0 : P3Vec r} {γ' CN : ℝ}
    {dηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {dηpd : P3Vec r → Jet p → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}

variable (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd) (hKη : ∀ e ∈ H, centAssKi (L e) U γ) (hU : IsOpen U)
    (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U)
    (N : ℕ → ℕ) (Δ : ℕ → Fin (p + 2) → ℝ) (noise : Option (Fin (p + 2))) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hΔ : ∀ n a, 0 < Δ n a) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n))

/-- **The unclipped centred model at the nuisance value `cnH e`** (`centModelU`: parameter set `A_h⁻¹U`). -/
noncomputable def centSliceU (e : P3Vec r) : P3FoldModelN (p + 2) r d :=
  centModelU (hH.E _ (cnH_mem hH.η0_mem e)) (hH.F _ (cnH_mem hH.η0_mem e)) hU hx₀
    (hH.logScale _ (cnH_mem hH.η0_mem e)) (hKη _ (cnH_mem hH.η0_mem e)) N e Δ noise h m hΔ hh hh1 hm

/-- **The unclipped folded covariance data of the centred grid model with nuisance**: `F n u η` is the folded true
density `(f_{A_h(ϑ₀^c+Δₙu), cnH η})_h` whenever `A_h(ϑ₀^c+Δₙu) ∈ U`. -/
noncomputable def centNuisCovU : P3FoldCov (p + 2) r d where
  N := N
  η0 := η0
  Δ := Δ
  noise := noise
  h := h
  x n j := h n • GaussianLean.Poisson.zE (m n j)
  F n u η := (centSliceU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm η).toFoldCov.F n u η
  dF n η a := (centSliceU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm η).toFoldCov.dF n η a
  Δ_pos := hΔ
  F_int n u η := (centSliceU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm η).toFoldCov.F_int n u η
  dF_meas n η a := (centSliceU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm η).toFoldCov.dF_meas n η a
  lip n η a := (centSliceU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm η).toFoldCov.lip n η a
  deriv n η a := (centSliceU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm η).toFoldCov.deriv n η a
  pd n u η := (centSliceU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm η).toFoldCov.pd n u η

/-- The folded densities of the clipped and the unclipped models agree on the clipping domain. -/
lemma centNuisCovU_F_eq (n : ℕ) (u : P3Vec (p + 2)) (η : P3Vec r)
    (hu : (centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η).pt n u ∈ cmTheta d x₀ U (h n)) :
    (centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).F n u η =
      (centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).F n u η := by
  have e1 : (centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η).ptS n u =
      (centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η).pt n u := ite_eq_left hu
  have e2 : (centSliceU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm η).ptS n u =
      (centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η).pt n u := ite_eq_left hu.1.1
  show foldE (h n) ((centSliceU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm η).fθ n
      ((centSliceU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm η).ptS n u)) =
    foldE (h n) ((centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η).fθ n
      ((centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η).ptS n u))
  rw [e1, e2]
  rfl

lemma centSlice_pt_zero (n : ℕ) (η : P3Vec r) :
    (centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η).pt n 0 ∈ cmTheta d x₀ U (h n) := by
  have e : (centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η).pt n 0 =
      (centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η).ϑ0 := by
    unfold P3FoldModelN.pt
    ext b
    simp
  rw [e]
  exact (centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η).mem0 n

lemma centNuisCovU_x_eq (n : ℕ) :
    (centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).x n =
      (centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).x n := rfl

lemma centNuisCovU_dF_eq (n : ℕ) (η : P3Vec r) (a : Fin (p + 2)) :
    (centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).dF n η a =
      (centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).dF n η a := rfl

lemma centNuisCovU_Sig_eq (n : ℕ) (u : P3Vec (p + 2)) (η : P3Vec r)
    (hu : (centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η).pt n u ∈ cmTheta d x₀ U (h n)) :
    (centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.Sig n u η =
      (centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.Sig n u η := by
  show (centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).Sig n u η =
    (centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).Sig n u η
  unfold P3FoldCov.Sig
  rw [centNuisCovU_F_eq hH hKη hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm n u η hu,
    centNuisCovU_x_eq hH hKη hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm n]
  rfl

lemma centNuisCovU_dSig_eq (n : ℕ) (η : P3Vec r) (a : Fin (p + 2)) :
    (centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.dSig n η a =
      (centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.dSig n η a := by
  show (centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).dSig n η a =
    (centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).dSig n η a
  unfold P3FoldCov.dSig
  rw [centNuisCovU_dF_eq hH hKη hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm n η a,
    centNuisCovU_x_eq hH hKη hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm n]
  rfl

/-- **The true (unclipped) log-likelihood ratio** `log φ_{Σₙ(u,η)}(yₙ) - log φ_{Σₙ(0,η₀)}(yₙ)` of the grid data, with
`Σₙ(u,η)` the covariance of the folded density `f_{A_h(ϑ₀^c+Δₙu),η}` for every `A_h(ϑ₀^c+Δₙu) ∈ U` (`centNuisCovU`),
as a function on the sample space `∏ₙ ℝ^{Nₙ}`. -/
noncomputable def centNuisLikU (n : ℕ) (u : P3Vec (p + 2)) (η : P3Vec r) (ω : ∀ k, Fin (N k) → ℝ) : ℝ :=
  (centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.logLikY n u η (WithLp.toLp 2 (ω n))

/-- On the clipping domain the true likelihood is that of the clipped model `centNuisCov`. -/
lemma centNuisLikU_eq (A : P3Atoms (p + 2) r N) (n : ℕ) (u : P3Vec (p + 2)) (η : P3Vec r)
    (ω : ∀ k, Fin (N k) → ℝ)
    (hu : (centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η).pt n u ∈ cmTheta d x₀ U (h n)) :
    centNuisLikU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm n u η ω =
      ((centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.toModel A).L n u η ω := by
  unfold centNuisLikU P3CovData.logLikY P3Model.L P3Model.logLikY
  have e0 : (centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.η0 = η0 := rfl
  rw [e0, centNuisCovU_Sig_eq hH hKη hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm n u η hu,
    centNuisCovU_Sig_eq hH hKη hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm n 0 η0
      (centSlice_pt_zero hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm n η0)]
  rfl

/-- `centU Θ` lies in the clipping domain when `Θ` does. -/
lemma centU_pt_mem_cmTheta {Θ : Set (Jet p)}
    (hΘ : ∀ x ∈ Θ, (x ∈ U ∧ dist x x₀ < 1) ∧ |x.2.2 - x₀.2.2| < cmEps d x₀ / 2) (n : ℕ) (η : P3Vec r)
    {u : P3Vec (p + 2)} (hu : u ∈ centU x₀ Θ h Δ n) :
    (centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η).pt n u ∈ cmTheta d x₀ U (h n) := by
  obtain ⟨⟨h1, h2⟩, h3⟩ := hΘ _ hu
  refine ⟨⟨h1, ?_⟩, ?_⟩
  · rw [Metric.mem_ball]; exact h2
  · exact h3

/-- A maximiser of the true likelihood over `centU Θ × H₁` (`Θ` in the clipping domain) maximises the likelihood of the
clipped model there. -/
lemma isMax_clip_of_likU (A : P3Atoms (p + 2) r N) {Θ : Set (Jet p)}
    (hΘ : ∀ x ∈ Θ, (x ∈ U ∧ dist x x₀ < 1) ∧ |x.2.2 - x₀.2.2| < cmEps d x₀ / 2) {H1 : Set (P3Vec r)}
    {uh : ℕ → (∀ k, Fin (N k) → ℝ) → P3Vec (p + 2)} {eh : ℕ → (∀ k, Fin (N k) → ℝ) → P3Vec r}
    (hmax : ((centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.toModel A).IsMax
      (centNuisLikU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm) (centU x₀ Θ h Δ) H1 uh eh) :
    ((centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.toModel A).IsMax
      ((centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.toModel A).L (centU x₀ Θ h Δ) H1 uh eh := by
  intro n ω
  obtain ⟨hu, he, hle⟩ := hmax n ω
  refine ⟨hu, he, fun u hu' η hη => ?_⟩
  have := hle u hu' η hη
  rwa [centNuisLikU_eq hH hKη hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm A n u η ω
      (centU_pt_mem_cmTheta hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm hΘ n η hu'),
    centNuisLikU_eq hH hKη hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm A n (uh n ω) (eh n ω) ω
      (centU_pt_mem_cmTheta hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm hΘ n (eh n ω) hu)] at this

/-- **The true (unclipped) REML criterion**: the Gaussian log-likelihood ratio of the contrasts `Aₙᵀyₙ` with covariance
`AₙᵀΣₙ(u,η)Aₙ`, `Σₙ` that of `centNuisCovU`. -/
noncomputable def centNuisLremlU {k : ℕ → ℕ} (Ac : ∀ n, Matrix (Fin (N n)) (Fin (k n)) ℝ)
    (hAc : ∀ n, Function.Injective (Ac n).mulVec) (n : ℕ) (u : P3Vec (p + 2)) (η : P3Vec r)
    (ω : ∀ k, Fin (N k) → ℝ) : ℝ :=
  (contrCov (centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.toCovData Ac hAc).logLik n
    (WithLp.ofLp u) η (matCLM (Ac n)ᵀ (WithLp.toLp 2 (ω n)))

/-- On the clipping domain the true REML criterion is that of the clipped model. -/
lemma centNuisLremlU_eq (A : P3Atoms (p + 2) r N) {k : ℕ → ℕ} (Ac : ∀ n, Matrix (Fin (N n)) (Fin (k n)) ℝ)
    (hAc : ∀ n, Function.Injective (Ac n).mulVec) (n : ℕ) (u : P3Vec (p + 2)) (η : P3Vec r)
    (ω : ∀ k, Fin (N k) → ℝ)
    (hu : (centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η).pt n u ∈ cmTheta d x₀ U (h n)) :
    centNuisLremlU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm Ac hAc n u η ω =
      ((centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.toModel
        (A.withReml (centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.toCovData Ac hAc)).Lreml
        n u η ω := by
  show (contrCov (centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.toCovData Ac hAc).logLik n
      (WithLp.ofLp u) η (matCLM (Ac n)ᵀ (WithLp.toLp 2 (ω n))) =
    (contrCov (centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.toCovData Ac hAc).logLik n
      (WithLp.ofLp u) η (matCLM (Ac n)ᵀ (WithLp.toLp 2 (ω n)))
  unfold CovData.logLik
  have e1' : (centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.toCovData.Sig n (WithLp.ofLp u) η =
      (centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.toCovData.Sig n (WithLp.ofLp u) η := by
    show (centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.Sig n (WithLp.toLp 2 (WithLp.ofLp u)) η =
      (centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.Sig n (WithLp.toLp 2 (WithLp.ofLp u)) η
    rw [WithLp.toLp_ofLp]
    exact centNuisCovU_Sig_eq hH hKη hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm n u η hu
  have e0' : (centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.toCovData.Sig n 0
      (centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.toCovData.η₀ =
      (centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.toCovData.Sig n 0
      (centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.toCovData.η₀ := by
    show (centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.Sig n (WithLp.toLp 2 0) η0 =
      (centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.Sig n (WithLp.toLp 2 0) η0
    exact centNuisCovU_Sig_eq hH hKη hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm n 0 η0
      (centSlice_pt_zero hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm n η0)
  simp only [contrCov]
  rw [e1', e0']
  rfl

lemma isMax_clip_of_lremlU (A : P3Atoms (p + 2) r N) {k : ℕ → ℕ} (Ac : ∀ n, Matrix (Fin (N n)) (Fin (k n)) ℝ)
    (hAc : ∀ n, Function.Injective (Ac n).mulVec) {Θ : Set (Jet p)}
    (hΘ : ∀ x ∈ Θ, (x ∈ U ∧ dist x x₀ < 1) ∧ |x.2.2 - x₀.2.2| < cmEps d x₀ / 2) {H1 : Set (P3Vec r)}
    {uh : ℕ → (∀ k, Fin (N k) → ℝ) → P3Vec (p + 2)} {eh : ℕ → (∀ k, Fin (N k) → ℝ) → P3Vec r}
    (hmax : ((centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.toModel
        (A.withReml (centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.toCovData Ac hAc)).IsMax
      (centNuisLremlU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm Ac hAc) (centU x₀ Θ h Δ) H1 uh eh) :
    ((centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.toModel
        (A.withReml (centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.toCovData Ac hAc)).IsMax
      ((centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.toModel
        (A.withReml (centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.toCovData Ac hAc)).Lreml
      (centU x₀ Θ h Δ) H1 uh eh := by
  intro n ω
  obtain ⟨hu, he, hle⟩ := hmax n ω
  refine ⟨hu, he, fun u hu' η hη => ?_⟩
  have := hle u hu' η hη
  rwa [centNuisLremlU_eq hH hKη hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm A Ac hAc n u η ω
      (centU_pt_mem_cmTheta hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm hΘ n η hu'),
    centNuisLremlU_eq hH hKη hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm A Ac hAc n (uh n ω) (eh n ω) ω
      (centU_pt_mem_cmTheta hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm hΘ n (eh n ω) hu)] at this

/-- **The true (unclipped) profile criterion** `Lprₙ(u,η)` (mean `Xₙξ` profiled out) with the covariance `Σₙ(u,η)` of
`centNuisCovU`. -/
noncomputable def centNuisLprU {r₀ : ℕ} {k : ℕ → ℕ} (X : ∀ n, Matrix (Fin (N n)) (Fin r₀) ℝ)
    (hX : ∀ n, Function.Injective (X n).mulVec) (Ac : ∀ n, Matrix (Fin (N n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = N n)
    (n : ℕ) (u : P3Vec (p + 2)) (η : P3Vec r) (ω : ∀ k, Fin (N k) → ℝ) : ℝ :=
  (meanDataOfSpan (centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.toCovData X hX Ac hspan hk).Lpr
    n (WithLp.ofLp u) η (WithLp.toLp 2 (ω n))

/-- On the clipping domain the true profile criterion is that of the clipped model. -/
lemma centNuisLprU_eq (A : P3Atoms (p + 2) r N) {r₀ : ℕ} {k : ℕ → ℕ} (X : ∀ n, Matrix (Fin (N n)) (Fin r₀) ℝ)
    (hX : ∀ n, Function.Injective (X n).mulVec) (Ac : ∀ n, Matrix (Fin (N n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = N n)
    (n : ℕ) (u : P3Vec (p + 2)) (η : P3Vec r) (ω : ∀ k, Fin (N k) → ℝ)
    (hu : (centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η).pt n u ∈ cmTheta d x₀ U (h n)) :
    centNuisLprU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm X hX Ac hspan hk n u η ω =
      p3Lpr (M := (centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.toModel A)
        (meanDataOfSpan (centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.toCovData X hX Ac hspan hk)
        n u η ω := by
  show (meanDataOfSpan (centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.toCovData X hX Ac hspan
      hk).Lpr n (WithLp.ofLp u) η (WithLp.toLp 2 (ω n)) =
    (meanDataOfSpan (centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.toCovData X hX Ac hspan
      hk).Lpr n (WithLp.ofLp u) η (WithLp.toLp 2 (ω n))
  unfold MLEJets.MeanE.MeanData.Lpr
  have e1' : (centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.toCovData.Sig n (WithLp.ofLp u) η =
      (centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.toCovData.Sig n (WithLp.ofLp u) η := by
    show (centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.Sig n (WithLp.toLp 2 (WithLp.ofLp u)) η =
      (centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.Sig n (WithLp.toLp 2 (WithLp.ofLp u)) η
    rw [WithLp.toLp_ofLp]
    exact centNuisCovU_Sig_eq hH hKη hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm n u η hu
  have e0' : (centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.toCovData.Sig n 0
      (centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.toCovData.η₀ =
      (centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.toCovData.Sig n 0
      (centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.toCovData.η₀ := by
    show (centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.Sig n (WithLp.toLp 2 0) η0 =
      (centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.Sig n (WithLp.toLp 2 0) η0
    exact centNuisCovU_Sig_eq hH hKη hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm n 0 η0
      (centSlice_pt_zero hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm n η0)
  simp only [meanDataOfSpan]
  rw [e1', e0']
  rfl

lemma isMax_clip_of_lprU (A : P3Atoms (p + 2) r N) {r₀ : ℕ} {k : ℕ → ℕ} (X : ∀ n, Matrix (Fin (N n)) (Fin r₀) ℝ)
    (hX : ∀ n, Function.Injective (X n).mulVec) (Ac : ∀ n, Matrix (Fin (N n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = N n)
    {Θ : Set (Jet p)}
    (hΘ : ∀ x ∈ Θ, (x ∈ U ∧ dist x x₀ < 1) ∧ |x.2.2 - x₀.2.2| < cmEps d x₀ / 2) {H1 : Set (P3Vec r)}
    {uh : ℕ → (∀ k, Fin (N k) → ℝ) → P3Vec (p + 2)} {eh : ℕ → (∀ k, Fin (N k) → ℝ) → P3Vec r}
    (hmax : ((centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.toModel A).IsMax
      (centNuisLprU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm X hX Ac hspan hk) (centU x₀ Θ h Δ) H1 uh eh) :
    ((centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.toModel A).IsMax
      (p3Lpr (M := (centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.toModel A)
        (meanDataOfSpan (centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.toCovData X hX Ac hspan hk))
      (centU x₀ Θ h Δ) H1 uh eh := by
  intro n ω
  obtain ⟨hu, he, hle⟩ := hmax n ω
  refine ⟨hu, he, fun u hu' η hη => ?_⟩
  have := hle u hu' η hη
  rwa [centNuisLprU_eq hH hKη hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm A X hX Ac hspan hk n u η ω
      (centU_pt_mem_cmTheta hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm hΘ n η hu'),
    centNuisLprU_eq hH hKη hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm A X hX Ac hspan hk n (uh n ω) (eh n ω) ω
      (centU_pt_mem_cmTheta hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm hΘ n (eh n ω) hu)] at this

end unclipped



/-! ## thm:jointbeta for the true likelihood on the paper's box, given consistency -/

section paperBox

variable {L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    {H H' : Set (P3Vec r)} {η0 : P3Vec r} {γ' CN C2 : ℝ}
    {dηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {dηpd : P3Vec r → Jet p → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {d2ηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] P3Vec r →L[ℝ] ℝ}

set_option maxHeartbeats 6400000 in
/-- **thm:jointbeta (ML, `η₀ ∈ H₁`) for the true likelihood on any parameter box, by localisation**: for any `Θ_b ⊇ Θ` (the paper's box; `Θ` a small box in the clipping domain satisfying the hypotheses of
`centNuis_jointbeta_paper_eta0_51h`), every maximiser `(ϑ̂, η̂)` of the **true** likelihood (`centNuisLikU`) over
`Θ_b × H₁` satisfies the conclusion of thm:jointbeta in the paper's norming `Δ_h(η₀)` under the true law `P₀`
(`M.QM M.η0`, the law of the grid data at `(ϑ₀, η₀)`), provided (i) a maximiser over `Θ × H₁` exists and (ii)
**consistency**: `P₀(ϑ̂ ∉ Θ) → 0`. Inputs (i)–(ii) are proof steps (existence by compactness and continuity;
consistency by `thm:far-U`(a) and `cor:lk-near` on all of `Θ_b`), not assumptions of the paper; they are what remains
to remove the clipping. -/
theorem centNuis_jointbeta_unclipped_51h (hHU : AssHSU L x₀ U γ H H' η0 γ' CN dηL dηpd)
    (h2 : AssH2S L U H' γ' C2 dηL d2ηL) (hHc : Convex ℝ H) (hHi : (interior H).Nonempty) (hU : IsOpen U)
    (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U) (hd : 1 ≤ d) (N : ℕ → ℕ) (hN : ∀ n, 0 < N n) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    {Γ : Matrix (Fin (p + 2)) (Fin (p + 2)) ℝ}
    (hG2 : Tendsto (fun n => P3norm (fun a => centDelta Dd (L η0) x₀ h n a)
      (p3JmatS h (fun n a => centSym (L η0) x₀ (h n) a) ((volume (closure Dd)).toReal / (2 * π) ^ d) n)) atTop (𝓝 Γ))
    (hΓ : Γ.PosDef) (hKη : ∀ e ∈ H, centAssKi (L e) U γ)
    (hKunifEta : ∃ Cg : ℝ, ∀ e ∈ H, ∀ x ∈ U, ∀ ω, Partials19b.gradNorm (L e x) ω ≤ Cg * Partials19b.wEnv 1 ω)
    {Θ : Set (Jet p)} (hbandK0 : centBandK (L η0) x₀ Θ h) (hΘc : IsCompact Θ) (hΘv : Convex ℝ Θ) (hx₀Θ : x₀ ∈ Θ)
    (hΘ : ∀ x ∈ Θ, (x ∈ U ∧ dist x x₀ < 1) ∧ |x.2.2 - x₀.2.2| < cmEps d x₀ / 2)
    (hG0 : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (h n) 0, centEnv γ (h n) a ω ^ 2 ≤
      C * ((volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
        ∫ ω in gridCube (d := d) (h n) 0, centSym (L η0) x₀ (h n) a ω * centSym (L η0) x₀ (h n) a ω))
    (hKiii0 : centKiii (L η0) x₀ Θ h (centDelta Dd (L η0) x₀ h)) {Θ' : Set (Jet p)}
    (hΘ' : ∀ x ∈ Θ', (x ∈ U ∧ dist x x₀ < 1) ∧ |x.2.2 - x₀.2.2| < cmEps d x₀ / 2)
    (hΘ'o : IsOpen Θ') (hΘ'v : Convex ℝ Θ') (hsub : Θ ⊆ Θ') (hΘn : Θ ∈ 𝓝 x₀)
    {Θb : Set (Jet p)} (hΘb : Θ ⊆ Θb) :
    ∃ C₀ Cn : ℝ, ∀ Cr, C₀ ≤ Cr → ∀ (A0 : P3Atoms (p + 2) r N) (nobs : ℕ → ℝ) (H1 : Set (P3Vec r)),
    H1 ⊆ H → IsClosed H1 → η0 ∈ H1 →
    let Lik := centNuisLikU hHU.toAssHS hKη hU hx₀ N (centDelta Dd (L η0) x₀ h) none h m (centDelta_pos (hHU.toAssHS.F η0 hHU.toAssHS.η0_mem) hd hh hh1 hDd0 hG0) hh hh1 hm
    ∀ uh eh,
      ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0).toModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0 Cr Cn A0)).IsMax Lik (centU x₀ Θb h (centDelta Dd (L η0) x₀ h)) H1 uh eh →
      (∃ u0 e0,
        ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0).toModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0 Cr Cn A0)).IsMax Lik (centU x₀ Θ h (centDelta Dd (L η0) x₀ h)) H1 u0 e0) →
      Tendsto (fun n => ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0).toModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0 Cr Cn A0)).QM ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0).toModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0 Cr Cn A0)).η0 {ω | uh n ω ∉ centU x₀ Θ h (centDelta Dd (L η0) x₀ h) n}) atTop (𝓝 0) →
      ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0).toModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0 Cr Cn A0)).Expand uh ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0).toModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0 Cr Cn A0)).η0 ∧ ((∀ n, AEMeasurable (uh n) (((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0).toModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0 Cr Cn A0)).QM ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0).toModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0 Cr Cn A0)).η0)) →
        TendstoInDistribution uh atTop id (fun _ => ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0).toModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0 Cr Cn A0)).QM ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0).toModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0 Cr Cn A0)).η0) (multivariateGaussian 0 Γ⁻¹)) := by
  obtain ⟨C₀, Cn, hT⟩ := centNuis_jointbeta_paper_eta0_51h hHU h2 hHc hHi hU hUc hx₀ hd N hN h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid hG2 hΓ hKη hKunifEta hbandK0 hΘc hΘv hx₀Θ hΘ hG0 hKiii0 hΘ' hΘ'o hΘ'v hsub hΘn
  refine ⟨C₀, Cn, fun Cr hCr A0 nobs H1 hH1 hcl hη0H1 => ?_⟩
  set M := (centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0).toModel
    (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0 Cr Cn A0) with hMdef
  intro Lik uh eh hmax hex hcons
  obtain ⟨u0, e0, hex⟩ := hex
  have hloc : ∀ uh' eh', M.IsMax Lik (centU x₀ Θ h (centDelta Dd (L η0) x₀ h)) H1 uh' eh' → M.Expand uh' M.η0 := fun uh' eh' h' =>
    (hT Cr hCr A0 nobs H1 hH1 hcl hη0H1 uh' eh'
      (isMax_clip_of_likU hHU.toAssHS hKη hU hUc hx₀ N (centDelta Dd (L η0) x₀ h) none h m (centDelta_pos (hHU.toAssHS.F η0 hHU.toAssHS.η0_mem) hd hh hh1 hDd0 hG0) hh hh1 hm (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0 Cr Cn A0) hΘ h')).1
  have hsub : ∀ n, centU x₀ Θ h (centDelta Dd (L η0) x₀ h) n ⊆ centU x₀ Θb h (centDelta Dd (L η0) x₀ h) n := fun n u hu => hΘb hu
  have hexp := P3Model.expand_localise M hsub hloc hex hmax hcons
  refine ⟨hexp, fun hm' => ?_⟩
  obtain ⟨hΓ0, -, -, -, -, hcondH⟩ := centNuisS_ingredients hHU.toAssHS hU hUc hx₀ hd N none h m hh hh1 hm htend
    hDm hDd hDd0 hDf hgrid hHU.toAssHS.η0_mem hG0 hG2 hΓ (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0 Cr Cn A0)
  obtain ⟨-, -, -, hclt⟩ := hcondH η0 hHU.toAssHS.η0_mem
  exact M.asN_of_expand hexp hclt hΓ0 hΓ hm'

set_option maxHeartbeats 6400000 in
/-- **thm:jointbeta (REML, `η₀ ∈ H₁`) for the true restricted likelihood on any parameter box, by localisation**:
the REML counterpart of `centNuis_jointbeta_unclipped_51h` (criterion `centNuisLremlU`: the Gaussian log-likelihood
ratio of the contrasts `Aₙᵀyₙ` with the true covariance `AₙᵀΣₙ(u,η)Aₙ` on `A_h⁻¹U × H`); inputs (i) existence of a
maximiser over `Θ × H₁` and (ii) consistency `P₀(ϑ̂ ∉ Θ) → 0`, as there. -/
theorem centNuis_jointbeta_reml_unclipped_51h (hHU : AssHSU L x₀ U γ H H' η0 γ' CN dηL dηpd)
    (h2 : AssH2S L U H' γ' C2 dηL d2ηL) (hHc : Convex ℝ H) (hHi : (interior H).Nonempty) (hU : IsOpen U)
    (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U) (hd : 1 ≤ d) (N : ℕ → ℕ) (hN : ∀ n, 0 < N n) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    {Γ : Matrix (Fin (p + 2)) (Fin (p + 2)) ℝ}
    (hG2 : Tendsto (fun n => P3norm (fun a => centDelta Dd (L η0) x₀ h n a)
      (p3JmatS h (fun n a => centSym (L η0) x₀ (h n) a) ((volume (closure Dd)).toReal / (2 * π) ^ d) n)) atTop (𝓝 Γ))
    (hΓ : Γ.PosDef) (hKη : ∀ e ∈ H, centAssKi (L e) U γ)
    (hKunifEta : ∃ Cg : ℝ, ∀ e ∈ H, ∀ x ∈ U, ∀ ω, Partials19b.gradNorm (L e x) ω ≤ Cg * Partials19b.wEnv 1 ω)
    {Θ : Set (Jet p)} (hbandK0 : centBandK (L η0) x₀ Θ h) (hΘc : IsCompact Θ) (hΘv : Convex ℝ Θ) (hx₀Θ : x₀ ∈ Θ)
    (hΘ : ∀ x ∈ Θ, (x ∈ U ∧ dist x x₀ < 1) ∧ |x.2.2 - x₀.2.2| < cmEps d x₀ / 2)
    (hG0 : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (h n) 0, centEnv γ (h n) a ω ^ 2 ≤
      C * ((volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
        ∫ ω in gridCube (d := d) (h n) 0, centSym (L η0) x₀ (h n) a ω * centSym (L η0) x₀ (h n) a ω))
    (hKiii0 : centKiii (L η0) x₀ Θ h (centDelta Dd (L η0) x₀ h)) {Θ' : Set (Jet p)}
    (hΘ' : ∀ x ∈ Θ', (x ∈ U ∧ dist x x₀ < 1) ∧ |x.2.2 - x₀.2.2| < cmEps d x₀ / 2)
    (hΘ'o : IsOpen Θ') (hΘ'v : Convex ℝ Θ') (hsub : Θ ⊆ Θ') (hΘn : Θ ∈ 𝓝 x₀)
    {Θb : Set (Jet p)} (hΘb : Θ ⊆ Θb) :
    ∃ C₀ Cn : ℝ, ∀ Cr, C₀ ≤ Cr → ∀ (A00 : P3Atoms (p + 2) r N)
    {r₀ : ℕ} {k : ℕ → ℕ} (X : ∀ n, Matrix (Fin (N n)) (Fin r₀) ℝ) (hX : ∀ n, Function.Injective (X n).mulVec)
    (Ac : ∀ n, Matrix (Fin (N n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = N n)
    (nobs : ℕ → ℝ) (H1 : Set (P3Vec r)), H1 ⊆ H → IsClosed H1 → η0 ∈ H1 →
    ∀ uh eh, ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0).remlModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0 Cr Cn A00) X hX Ac hspan hk).IsMax (centNuisLremlU hHU.toAssHS hKη hU hx₀ N (centDelta Dd (L η0) x₀ h) none h m (centDelta_pos (hHU.toAssHS.F η0 hHU.toAssHS.η0_mem) hd hh hh1 hDd0 hG0) hh hh1 hm Ac (fun n => contrasts_injective (X n) (hX n) (Ac n) (hspan n) (hk n))) (centU x₀ Θb h (centDelta Dd (L η0) x₀ h)) H1 uh eh →
      (∃ u0 e0, ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0).remlModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0 Cr Cn A00) X hX Ac hspan hk).IsMax (centNuisLremlU hHU.toAssHS hKη hU hx₀ N (centDelta Dd (L η0) x₀ h) none h m (centDelta_pos (hHU.toAssHS.F η0 hHU.toAssHS.η0_mem) hd hh hh1 hDd0 hG0) hh hh1 hm Ac (fun n => contrasts_injective (X n) (hX n) (Ac n) (hspan n) (hk n))) (centU x₀ Θ h (centDelta Dd (L η0) x₀ h)) H1 u0 e0) →
      Tendsto (fun n => ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0).remlModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0 Cr Cn A00) X hX Ac hspan hk).QM ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0).remlModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0 Cr Cn A00) X hX Ac hspan hk).η0 {ω | uh n ω ∉ centU x₀ Θ h (centDelta Dd (L η0) x₀ h) n}) atTop (𝓝 0) →
      ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0).remlModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0 Cr Cn A00) X hX Ac hspan hk).Expand uh ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0).remlModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0 Cr Cn A00) X hX Ac hspan hk).η0 ∧ ((∀ n, AEMeasurable (uh n) (((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0).remlModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0 Cr Cn A00) X hX Ac hspan hk).QM ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0).remlModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0 Cr Cn A00) X hX Ac hspan hk).η0)) →
        TendstoInDistribution uh atTop id (fun _ => ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0).remlModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0 Cr Cn A00) X hX Ac hspan hk).QM ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0).remlModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0 Cr Cn A00) X hX Ac hspan hk).η0) (multivariateGaussian 0 Γ⁻¹)) := by
  obtain ⟨C₀, Cn, hT⟩ := centNuis_jointbeta_reml_paper_eta0_51h hHU h2 hHc hHi hU hUc hx₀ hd N hN h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid hG2 hΓ hKη hKunifEta hbandK0 hΘc hΘv hx₀Θ hΘ hG0 hKiii0 hΘ' hΘ'o hΘ'v hsub hΘn
  refine ⟨C₀, Cn, fun Cr hCr A00 r₀ k X hX Ac hspan hk nobs H1 hH1 hcl hη0H1 => ?_⟩
  set M := ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0).remlModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0 Cr Cn A00) X hX Ac hspan hk) with hMdef
  intro uh eh hmax hex hcons
  obtain ⟨u0, e0, hex⟩ := hex
  have hloc : ∀ uh' eh', M.IsMax (centNuisLremlU hHU.toAssHS hKη hU hx₀ N (centDelta Dd (L η0) x₀ h) none h m (centDelta_pos (hHU.toAssHS.F η0 hHU.toAssHS.η0_mem) hd hh hh1 hDd0 hG0) hh hh1 hm Ac (fun n => contrasts_injective (X n) (hX n) (Ac n) (hspan n) (hk n))) (centU x₀ Θ h (centDelta Dd (L η0) x₀ h)) H1 uh' eh' → M.Expand uh' M.η0 :=
    fun uh' eh' h' => (hT Cr hCr A00 X hX Ac hspan hk nobs H1 hH1 hcl hη0H1 uh' eh'
      (isMax_clip_of_lremlU hHU.toAssHS hKη hU hUc hx₀ N (centDelta Dd (L η0) x₀ h) none h m (centDelta_pos (hHU.toAssHS.F η0 hHU.toAssHS.η0_mem) hd hh hh1 hDd0 hG0) hh hh1 hm (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0 Cr Cn A00) Ac (fun n => contrasts_injective (X n) (hX n) (Ac n) (hspan n) (hk n)) hΘ h')).1
  have hsub : ∀ n, centU x₀ Θ h (centDelta Dd (L η0) x₀ h) n ⊆ centU x₀ Θb h (centDelta Dd (L η0) x₀ h) n := fun n u hu => hΘb hu
  have hexp := P3Model.expand_localise M hsub hloc hex hmax hcons
  refine ⟨hexp, fun hm' => ?_⟩
  obtain ⟨hΓ0, -, -, -, -, hcondH⟩ := centNuisS_ingredients hHU.toAssHS hU hUc hx₀ hd N none h m hh hh1 hm htend
    hDm hDd hDd0 hDf hgrid hHU.toAssHS.η0_mem hG0 hG2 hΓ ((cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0 Cr Cn A00).withReml (centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0).toCovData Ac (fun n => contrasts_injective (X n) (hX n) (Ac n) (hspan n) (hk n)))
  obtain ⟨-, -, -, hclt⟩ := hcondH η0 hHU.toAssHS.η0_mem
  exact M.asN_of_expand hexp hclt hΓ0 hΓ hm'

set_option maxHeartbeats 6400000 in
/-- **thm:jointbeta (profile ML, `η₀ ∈ H₁`) for the true profile likelihood on any parameter box, by localisation**:
the profile counterpart of `centNuis_jointbeta_unclipped_51h` (criterion `centNuisLprU`: the profile log-likelihood
ratio, mean `Xₙξ` profiled out, with the true covariance `Σₙ(u,η)` on `A_h⁻¹U × H`); inputs (i) existence of a
maximiser over `Θ × H₁` and (ii) consistency `P₀(ϑ̂ ∉ Θ) → 0`, as there. -/
theorem centNuis_jointbeta_prof_unclipped_51h (hHU : AssHSU L x₀ U γ H H' η0 γ' CN dηL dηpd)
    (h2 : AssH2S L U H' γ' C2 dηL d2ηL) (hHc : Convex ℝ H) (hHi : (interior H).Nonempty) (hU : IsOpen U)
    (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U) (hd : 1 ≤ d) (N : ℕ → ℕ) (hN : ∀ n, 0 < N n) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    {Γ : Matrix (Fin (p + 2)) (Fin (p + 2)) ℝ}
    (hG2 : Tendsto (fun n => P3norm (fun a => centDelta Dd (L η0) x₀ h n a)
      (p3JmatS h (fun n a => centSym (L η0) x₀ (h n) a) ((volume (closure Dd)).toReal / (2 * π) ^ d) n)) atTop (𝓝 Γ))
    (hΓ : Γ.PosDef) (hKη : ∀ e ∈ H, centAssKi (L e) U γ)
    (hKunifEta : ∃ Cg : ℝ, ∀ e ∈ H, ∀ x ∈ U, ∀ ω, Partials19b.gradNorm (L e x) ω ≤ Cg * Partials19b.wEnv 1 ω)
    {Θ : Set (Jet p)} (hbandK0 : centBandK (L η0) x₀ Θ h) (hΘc : IsCompact Θ) (hΘv : Convex ℝ Θ) (hx₀Θ : x₀ ∈ Θ)
    (hΘ : ∀ x ∈ Θ, (x ∈ U ∧ dist x x₀ < 1) ∧ |x.2.2 - x₀.2.2| < cmEps d x₀ / 2)
    (hG0 : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (h n) 0, centEnv γ (h n) a ω ^ 2 ≤
      C * ((volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
        ∫ ω in gridCube (d := d) (h n) 0, centSym (L η0) x₀ (h n) a ω * centSym (L η0) x₀ (h n) a ω))
    (hKiii0 : centKiii (L η0) x₀ Θ h (centDelta Dd (L η0) x₀ h)) {Θ' : Set (Jet p)}
    (hΘ' : ∀ x ∈ Θ', (x ∈ U ∧ dist x x₀ < 1) ∧ |x.2.2 - x₀.2.2| < cmEps d x₀ / 2)
    (hΘ'o : IsOpen Θ') (hΘ'v : Convex ℝ Θ') (hsub : Θ ⊆ Θ') (hΘn : Θ ∈ 𝓝 x₀)
    {Θb : Set (Jet p)} (hΘb : Θ ⊆ Θb) :
    ∃ C₀ Cn : ℝ, ∀ Cr, C₀ ≤ Cr → ∀ (A00 : P3Atoms (p + 2) r N)
    {r₀ : ℕ} {k : ℕ → ℕ} (X : ∀ n, Matrix (Fin (N n)) (Fin r₀) ℝ) (hX : ∀ n, Function.Injective (X n).mulVec)
    (Ac : ∀ n, Matrix (Fin (N n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = N n)
    (nobs : ℕ → ℝ) (H1 : Set (P3Vec r)), H1 ⊆ H → IsClosed H1 → η0 ∈ H1 →
    ∀ uh eh, ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0).remlModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0 Cr Cn A00) X hX Ac hspan hk).IsMax (centNuisLprU hHU.toAssHS hKη hU hx₀ N (centDelta Dd (L η0) x₀ h) none h m (centDelta_pos (hHU.toAssHS.F η0 hHU.toAssHS.η0_mem) hd hh hh1 hDd0 hG0) hh hh1 hm X hX Ac hspan hk) (centU x₀ Θb h (centDelta Dd (L η0) x₀ h)) H1 uh eh →
      (∃ u0 e0, ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0).remlModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0 Cr Cn A00) X hX Ac hspan hk).IsMax (centNuisLprU hHU.toAssHS hKη hU hx₀ N (centDelta Dd (L η0) x₀ h) none h m (centDelta_pos (hHU.toAssHS.F η0 hHU.toAssHS.η0_mem) hd hh hh1 hDd0 hG0) hh hh1 hm X hX Ac hspan hk) (centU x₀ Θ h (centDelta Dd (L η0) x₀ h)) H1 u0 e0) →
      Tendsto (fun n => ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0).remlModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0 Cr Cn A00) X hX Ac hspan hk).QM ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0).remlModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0 Cr Cn A00) X hX Ac hspan hk).η0 {ω | uh n ω ∉ centU x₀ Θ h (centDelta Dd (L η0) x₀ h) n}) atTop (𝓝 0) →
      ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0).remlModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0 Cr Cn A00) X hX Ac hspan hk).Expand uh ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0).remlModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0 Cr Cn A00) X hX Ac hspan hk).η0 ∧ ((∀ n, AEMeasurable (uh n) (((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0).remlModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0 Cr Cn A00) X hX Ac hspan hk).QM ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0).remlModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0 Cr Cn A00) X hX Ac hspan hk).η0)) →
        TendstoInDistribution uh atTop id (fun _ => ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0).remlModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0 Cr Cn A00) X hX Ac hspan hk).QM ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0).remlModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0 Cr Cn A00) X hX Ac hspan hk).η0) (multivariateGaussian 0 Γ⁻¹)) := by
  obtain ⟨C₀, Cn, hT⟩ := centNuis_jointbeta_prof_paper_eta0_51h hHU h2 hHc hHi hU hUc hx₀ hd N hN h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid hG2 hΓ hKη hKunifEta hbandK0 hΘc hΘv hx₀Θ hΘ hG0 hKiii0 hΘ' hΘ'o hΘ'v hsub hΘn
  refine ⟨C₀, Cn, fun Cr hCr A00 r₀ k X hX Ac hspan hk nobs H1 hH1 hcl hη0H1 => ?_⟩
  set M := ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0).remlModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0 Cr Cn A00) X hX Ac hspan hk) with hMdef
  intro uh eh hmax hex hcons
  obtain ⟨u0, e0, hex⟩ := hex
  have hloc : ∀ uh' eh', M.IsMax (centNuisLprU hHU.toAssHS hKη hU hx₀ N (centDelta Dd (L η0) x₀ h) none h m (centDelta_pos (hHU.toAssHS.F η0 hHU.toAssHS.η0_mem) hd hh hh1 hDd0 hG0) hh hh1 hm X hX Ac hspan hk) (centU x₀ Θ h (centDelta Dd (L η0) x₀ h)) H1 uh' eh' → M.Expand uh' M.η0 :=
    fun uh' eh' h' => (hT Cr hCr A00 X hX Ac hspan hk nobs H1 hH1 hcl hη0H1 uh' eh'
      (isMax_clip_of_lprU hHU.toAssHS hKη hU hUc hx₀ N (centDelta Dd (L η0) x₀ h) none h m (centDelta_pos (hHU.toAssHS.F η0 hHU.toAssHS.η0_mem) hd hh hh1 hDd0 hG0) hh hh1 hm ((cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0 Cr Cn A00).withReml (centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0).toCovData Ac (fun n => contrasts_injective (X n) (hX n) (Ac n) (hspan n) (hk n))) X hX Ac hspan hk hΘ h')).1
  have hsub : ∀ n, centU x₀ Θ h (centDelta Dd (L η0) x₀ h) n ⊆ centU x₀ Θb h (centDelta Dd (L η0) x₀ h) n := fun n u hu => hΘb hu
  have hexp := P3Model.expand_localise M hsub hloc hex hmax hcons
  refine ⟨hexp, fun hm' => ?_⟩
  obtain ⟨hΓ0, -, -, -, -, hcondH⟩ := centNuisS_ingredients hHU.toAssHS hU hUc hx₀ hd N none h m hh hh1 hm htend
    hDm hDd hDd0 hDf hgrid hHU.toAssHS.η0_mem hG0 hG2 hΓ ((cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0 Cr Cn A00).withReml (centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0).toCovData Ac (fun n => contrasts_injective (X n) (hX n) (Ac n) (hspan n) (hk n)))
  obtain ⟨-, -, -, hclt⟩ := hcondH η0 hHU.toAssHS.η0_mem
  exact M.asN_of_expand hexp hclt hΓ0 hΓ hm'

end paperBox

end MLEJets.Bridge
