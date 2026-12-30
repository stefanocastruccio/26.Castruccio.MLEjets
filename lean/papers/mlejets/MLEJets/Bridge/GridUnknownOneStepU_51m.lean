import MLEJets.Bridge.GridUnknownOneStepEta_51j
import MLEJets.Bridge.GridCentNuisPaperU_51j
import MLEJets.Bridge.GridCompanion5bFallback
import MLEJets.Bridge.GridCoverage50c

/-!
# Review gap G-1 for `thm:grid`: the unknown-smoothness one-step and coverage clauses on the UNCLIPPED model

The 50c/51j clauses (`grid_paper_F_unknown` (b), `..._companion5b_ev_FB`, `..._onestep_eta_51j`,
`grid_paper_F_unknown_coverage`, `..._coverage_eta_51j`) are stated on the clipped surrogate `centNuisCov` (parameter
set `cmTheta`), whose score and information differ from the true model's outside `cmTheta`. Here they are restated on
the unclipped model `centNuisCovU` (`F n u η` is the true folded density whenever `A_h(ϑ₀ᶜ+Δₙu) ∈ U`, the paper's
guard), so the one-step estimator is the paper's `ũ + (ΔÎΔ)⁻¹Δ∇ℓ_h(ũ,η*)` with the TRUE score, and the standard errors
use the TRUE information.

* **`grid_paper_F_unknown_onestep_U_51m`**: any `η* ∈ H`, any `O_P(1)` pilot from the grid data, ANY `Î` admissible in
  the sense of `thm:onestep` (`Δ(Î − I_h(ũ,η*))Δ → 0` in `P₀`-probability, computed from the grid data): efficient
  under every `η ∈ H`, `⇒ N(0,Γ⁻¹)`. Norming `Δ_h(ηs)` (`ηs = η₀`: the paper's).
* **`grid_paper_F_unknown_onestep_U_exact_51m`**: the case `Î = I_h(ũ,η*)` (true information), no admissibility input.
* **`centNuisCovU_QM_eq`**: the data law `P_{ϑ₀,η}` of the clipped and unclipped models coincide (so every statement
  about the pilot under `P₀`, e.g. the Thm 5(b) companion pilot, transfers verbatim).
* **`grid_paper_F_unknown_companion5b_U_51m`**: one step from the Thm 5(b) companion pilot (with fallback), unclipped.
* **`grid_paper_F_unknown_coverage_U_51m`**, **`grid_paper_F_unknown_coverage_eta_U_51m`**: standard errors from the
  true information at `(Tₙ, η*)`, nominal coverage, on the unclipped model.

Extra input versus the clipped statements: `hKη` (K(i) at every `η ∈ H`, `ass:globalbeta`, as for the 51l joint
theorems).

No `sorry`, no `axiom`.
-/

noncomputable section

set_option autoImplicit false

namespace MLEJets.Bridge

open Real Set MeasureTheory Filter Topology Matrix ProbabilityTheory GaussianLean GaussianLean.Skeleton
open GaussianLean.Poisson MLEJets.Partials19b AsymptoticStats GaussianLean.TaperGrid GaussianLean.L2Compression
open Microergodic

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {p r d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

section oneStepU

/-- The exact information at the pilot is admissible. -/
theorem P3Model.admissibleI_exact_51m {q r' : ℕ} (M : P3Model q r') (es : P3Vec r') (ut : ℕ → M.Ω → P3Vec q) :
    M.AdmissibleI es ut (fun n ω => M.Info n (ut n ω) es) := by
  intro i j
  simp only [sub_self, P3norm, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_apply]
  intro ε hε; simp [hε.ne']

variable {L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    {H H' : Set (P3Vec r)} {η0 : P3Vec r} {γ' CN : ℝ}
    {dηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {dηpd : P3Vec r → Jet p → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}

set_option maxHeartbeats 1600000 in
/-- **`thm:grid`(c)(b) on the unclipped model: the paper's one-step estimator, any admissible `Î`.** -/
theorem grid_paper_F_unknown_onestep_U_51m (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd)
    (hKη : ∀ e ∈ H, centAssKi (L e) U γ) (hU : IsOpen U)
    (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U) (hd : 1 ≤ d) (N : ℕ → ℕ) (noise : Option (Fin (p + 2))) (h : ℕ → ℝ)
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
    (hΓ : Γ.PosDef)
    (A : P3Atoms (p + 2) r (centNuisCovU hH hKη hU hx₀ N (centDelta Dd (L ηs) x₀ h) noise h m
      (centDelta_pos (hH.F ηs hηs) hd hh hh1 hDd0 hG) hh hh1 hm).toCovData.N) :
    let D := (centNuisCovU hH hKη hU hx₀ N (centDelta Dd (L ηs) x₀ h) noise h m
      (centDelta_pos (hH.F ηs hηs) hd hh hh1 hDd0 hG) hh hh1 hm).toCovData
    let P := D.toModel A
    ∀ es ∈ H, ∀ (ut : ℕ → P.Ω → P3Vec (p + 2)) (Ihat : ℕ → P.Ω → Matrix (Fin (p + 2)) (Fin (p + 2)) ℝ)
      (T : ℕ → P.Ω → P3Vec (p + 2)),
      P3OP (P.QM P.η0) ut → D.IsStageStat ut → D.IsStageStat Ihat → P.AdmissibleI es ut Ihat →
      P.IsOneStep es (centCalU (hH.E ηs hηs) (hH.F ηs hηs) hU hUc hx₀ (hH.logScale ηs hηs) N ηs
        (centDelta Dd (L ηs) x₀ h) noise h m (centDelta_pos (hH.F ηs hηs) hd hh hh1 hDd0 hG) hh hh1 hm) ut Ihat T →
      ∀ η ∈ H, P.Expand T η ∧ ((∀ n, AEMeasurable (T n) (P.QM η)) →
        TendstoInDistribution T atTop id (fun _ => P.QM η) (ProbabilityTheory.multivariateGaussian 0 Γ⁻¹)) := by
  intro D P es hes ut Ihat T hpilot hstat hIs hadm hT η hη
  obtain ⟨hΓ0, -, -, hcondH⟩ := centNuisS_ingredientsU hH hKη hU hx₀ hd N noise h m hh hh1 hm htend hDm
    hDd hDd0 hDf hgrid hηs hG hG2 hΓ A
  have hΔ := centDelta_pos (hH.F ηs hηs) hd hh hh1 hDd0 hG
  have hcD : 0 < (volume (closure Dd)).toReal / (2 * π) ^ d := div_pos hDd0 (pow_pos (by positivity) _)
  have hES := centEnv_gridEnvSys_of_assF (hH.F ηs hηs) hd hh hh1 htend hΔ hcD (fun n a => rfl) hG.choose_spec
  have hgrid' : ∀ n j, h n • zE (m n j) ∈ Dd := fun n j => (hgrid n (m n j)).2 ⟨j, rfl⟩
  have hΔ0 := centDelta_tendsto_zero (fun n a => (hΔ n a).le) hES
  have hΔlog := centDelta_log_tendsto_zero hh hh1 (fun n a => (hΔ n a).le) hES
  have hballs := fun T => centCalU_ball (hH.E ηs hηs) (hH.F ηs hηs) hU hUc hx₀ (hH.logScale ηs hηs) N ηs _ noise h m
    hΔ hh hh1 hm hΔ0 hΔlog T
  obtain ⟨hsc, hinfo⟩ := centNuis_unif_paperU hH hKη hU hx₀ N _ noise h m hΔ hh hh1 hm hDd hDd0 hgrid' hES A hes
  obtain ⟨c, C, hc0, hEig⟩ := P3_eig_of_tendsto hΓ0 hΓ
  have hcm := D.isCovModel_toModel A
  have hGa := hcm.toP3IsCovAt.isGaussian.toModel
  have hexp0 : P.Expand T P.η0 := P3Model.p3_expand_oneStep_of_unif hGa hc0 hEig hsc hinfo hballs hpilot hadm hT
  have hTs : D.IsStageStat T := by
    intro n ω ω' hω
    have hu := hstat n ω ω' hω
    have hI : Ihat n ω = Ihat n ω' := hIs n ω ω' hω
    have hs := D.isStageStat_score A (fun _ => ut n ω') es n ω ω' hω
    rw [hT n ω, hT n ω', hu, hI]
    simp only at hs
    rw [hs]
  obtain ⟨hMC, hZ, -, hclt⟩ := hcondH η hη
  have hexp : P.Expand T η := D.expand_transfer_stat A hMC.2 hZ
    (hEig.mono fun n hn v => P3act_inv_le_of_eigIn hc0 hn v) hTs hexp0
  exact ⟨hexp, fun hm => P.asN_of_expand hexp hclt hΓ0 hΓ hm⟩

/-- **The data laws of the clipped and the unclipped models coincide** (`P_{ϑ₀,η}` only uses `Σₙ(0,η)`, and
`A_h(ϑ₀ᶜ) = ϑ₀ ∈ cmTheta`). -/
theorem centNuisCovU_QM_eq (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd)
    (hKη : ∀ e ∈ H, centAssKi (L e) U γ) (hU : IsOpen U) (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U)
    (N : ℕ → ℕ) (Δ : ℕ → Fin (p + 2) → ℝ) (noise : Option (Fin (p + 2))) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hΔ : ∀ n a, 0 < Δ n a) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (AU Ac : P3Atoms (p + 2) r N) (η : P3Vec r) :
    @Eq (Measure (∀ n, Fin (N n) → ℝ))
      (((centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.toModel AU).QM η)
      (((centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.toModel Ac).QM η) := by
  have e3 : ∀ n, (centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.law n 0 η =
      (centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.law n 0 η := fun n => by
    unfold P3CovData.law
    rw [centNuisCovU_Sig_eq hH hKη hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm n 0 η
      (centSlice_pt_zero hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm n η)]
    rfl
  change Measure.infinitePi (fun n => (centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.law n 0 η) =
    Measure.infinitePi (fun n => (centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.law n 0 η)
  exact congrArg Measure.infinitePi (funext e3)


set_option maxHeartbeats 1600000 in
/-- **`thm:grid`(c)(b) on the unclipped model, `Î = I_h(ũ,η*)` (the true information at the pilot).** -/
theorem grid_paper_F_unknown_onestep_U_exact_51m (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd)
    (hKη : ∀ e ∈ H, centAssKi (L e) U γ) (hU : IsOpen U)
    (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U) (hd : 1 ≤ d) (N : ℕ → ℕ) (noise : Option (Fin (p + 2))) (h : ℕ → ℝ)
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
    (hΓ : Γ.PosDef)
    (A : P3Atoms (p + 2) r (centNuisCovU hH hKη hU hx₀ N (centDelta Dd (L ηs) x₀ h) noise h m
      (centDelta_pos (hH.F ηs hηs) hd hh hh1 hDd0 hG) hh hh1 hm).toCovData.N) :
    let D := (centNuisCovU hH hKη hU hx₀ N (centDelta Dd (L ηs) x₀ h) noise h m
      (centDelta_pos (hH.F ηs hηs) hd hh hh1 hDd0 hG) hh hh1 hm).toCovData
    let P := D.toModel A
    ∀ es ∈ H, ∀ (ut : ℕ → P.Ω → P3Vec (p + 2)) (T : ℕ → P.Ω → P3Vec (p + 2)),
      P3OP (P.QM P.η0) ut → D.IsStageStat ut →
      P.IsOneStep es (centCalU (hH.E ηs hηs) (hH.F ηs hηs) hU hUc hx₀ (hH.logScale ηs hηs) N ηs
        (centDelta Dd (L ηs) x₀ h) noise h m (centDelta_pos (hH.F ηs hηs) hd hh hh1 hDd0 hG) hh hh1 hm) ut
        (fun n ω => P.Info n (ut n ω) es) T →
      ∀ η ∈ H, P.Expand T η ∧ ((∀ n, AEMeasurable (T n) (P.QM η)) →
        TendstoInDistribution T atTop id (fun _ => P.QM η) (ProbabilityTheory.multivariateGaussian 0 Γ⁻¹)) := by
  intro D P es hes ut T hpilot hstat hT
  refine grid_paper_F_unknown_onestep_U_51m hH hKη hU hUc hx₀ hd N noise h m hh hh1 hm htend hDm hDd hDd0 hDf
    hgrid hηs hG hG2 hΓ A es hes ut _ T hpilot hstat ?_ ?_ hT
  · intro n ω ω' hω
    simp only [hstat n ω ω' hω]
  · exact P3Model.admissibleI_exact_51m P es ut

/-- **The fallback 5(b) pilot is `O_P(1)` under `P_{ϑ₀,η₀}` of the unclipped model** (`centPilot5bFB_OP_ev`, with the
stage law of `centNuisCovU`: `Σₙ(0,η₀)` is the same as for the clipped model). -/
theorem centPilot5bFB_OP_evU {J : ℕ} (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd)
    (hKη : ∀ e ∈ H, centAssKi (L e) U γ) (hU : IsOpen U) (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U)
    (N : ℕ → ℕ) (Δ : ℕ → Fin (p + 2) → ℝ) (noise : Option (Fin (p + 2))) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hΔ : ∀ n a, 0 < Δ n a) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n))
    {Lc K₀ cc : ℝ} {χ : Freq d → ℝ} {bβ eβ ℓ : ℝ → Fin (J + 1) → Freq d → ℝ}
    {μ : Fin (J + 1) → ℝ} {β : ℝ} {γc : Fin (J + 1) → ℝ} {γR lo hi b₀ : ℝ} (hb₀ : b₀ ∈ Set.Ioo lo hi)
    (hreg : C5b.RegC2 bβ eβ (centFC L η0 x₀) lo hi)
    (Mc : GridModelPaperEv (C5b.withBasis (gridDes h N m Lc K₀ cc χ (bβ β)) (bβ β)) (centFC L η0 x₀) μ (eβ β) β
      γc γR)
    (hD : C5b.AssD bβ eβ ℓ lo hi β γc γR)
    {η : ℝ} (hη1 : (d : ℝ) / (8 * β) < η) (hη2 : η < min (1 / 2) (1 - d / (4 * min (C5b.gam1 γc γR) 2)))
    {g : ℕ → (Fin (J + 2) → ℝ) → P3Vec (p + 2)}
    (hg : LinkOK5b Δ (ofJet x₀)
      (fun n => GaussianLean.gramDiag ((gridDes h N m Lc K₀ cc χ (bβ β)).K n)
        (C5b.aE (gridDes h N m Lc K₀ cc χ (bβ β)) bβ n μ β)) (C5b.snoc μ β) g)
    (A : P3Atoms (p + 2) r (centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.N) :
    P3OP (((centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.toModel A).QM
        ((centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.toModel A).η0)
      (centPilot5bFB x₀ N Δ h m Lc K₀ cc χ bβ β η lo hi b₀ g) := by
  set C := (centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData
  set M := centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η0
  obtain ⟨N₀, Ms⟩ := Mc.exists_shift
  have hξ : ∀ n, HasLaw (fun ω : C.Ω =>
        (WithLp.toLp 2 (ω n) : EuclideanSpace ℝ (Fin ((gridDes h N m Lc K₀ cc χ (bβ β)).n n))))
      (multivariateGaussian 0 ((gridDes h N m Lc K₀ cc χ (bβ β)).S (centFC L η0 x₀) n))
      ((C.toModel A).QM (C.toModel A).η0) := fun n => by
    have hS : M.toFoldCov.Sig n 0 η0 = (gridDes M.h M.N M.m Lc K₀ cc χ (bβ β)).S (centFC L η0 x₀) n :=
      P3FoldModelN.sig_eq_gridDes' (centSlice_fθ_zero hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm) Ms n η0
    have h1 : C.Sig n 0 C.η0 = M.toFoldCov.Sig n 0 η0 :=
      (centNuisCovU_Sig_eq hH hKη hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm n 0 η0
        (centSlice_pt_zero hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm n η0)).trans
        (centNuisCov_Sig hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm n 0 η0)
    exact P3CovData.hasLaw_stage_of_sig C A n (h1.trans hS)
  exact pilot5bFB_OP_ev hb₀ hreg Mc hD hη1 hη2 ((C.toModel A).QM (C.toModel A).η0) _ hξ hg

set_option maxHeartbeats 3200000 in
/-- **`thm:grid`(c)(b), one step from the Thm 5(b) companion pilot (with fallback), on the unclipped model**: the
pilot `centPilot5bFB` is `O_P(1)` under `P₀` (`centPilot5bFB_OP_ev`, the data law being the same for both models,
`centNuisCovU_QM_eq`); the paper's one-step estimator from it, with any admissible `Î` (first conjunct) or with the true
information at the pilot (second conjunct), is efficient under every `η ∈ H`. -/
theorem grid_paper_F_unknown_companion5b_U_51m {J : ℕ} (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd)
    (hKη : ∀ e ∈ H, centAssKi (L e) U γ) (hU : IsOpen U)
    (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U) (hd : 1 ≤ d) (N : ℕ → ℕ) (noise : Option (Fin (p + 2))) (h : ℕ → ℝ)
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
    (hΓ : Γ.PosDef)
    (A : P3Atoms (p + 2) r (centNuisCovU hH hKη hU hx₀ N (centDelta Dd (L ηs) x₀ h) noise h m
      (centDelta_pos (hH.F ηs hηs) hd hh hh1 hDd0 hG) hh hh1 hm).toCovData.N)
    {Lc K₀ cc : ℝ} {χ : Freq d → ℝ} {bβ eβ ℓ : ℝ → Fin (J + 1) → Freq d → ℝ}
    {μ : Fin (J + 1) → ℝ} {β : ℝ} {γc : Fin (J + 1) → ℝ} {γR lo hi : ℝ}
    {b₀ : ℝ} (hb₀ : b₀ ∈ Ioo lo hi)
    (hreg : C5b.RegC2 bβ eβ (centFC L η0 x₀) lo hi)
    (Mc : GridModelPaperEv (C5b.withBasis (gridDes h N m Lc K₀ cc χ (bβ β)) (bβ β)) (centFC L η0 x₀) μ (eβ β) β
      γc γR)
    (hD : C5b.AssD bβ eβ ℓ lo hi β γc γR)
    {η : ℝ} (hη1 : (d : ℝ) / (8 * β) < η) (hη2 : η < min (1 / 2) (1 - d / (4 * min (C5b.gam1 γc γR) 2)))
    {g : ℕ → (Fin (J + 2) → ℝ) → P3Vec (p + 2)}
    (hg : LinkOK5b (centDelta Dd (L ηs) x₀ h) (ofJet x₀)
      (fun n => GaussianLean.gramDiag ((gridDes h N m Lc K₀ cc χ (bβ β)).K n)
        (C5b.aE (gridDes h N m Lc K₀ cc χ (bβ β)) bβ n μ β)) (C5b.snoc μ β) g) :
    let D := (centNuisCovU hH hKη hU hx₀ N (centDelta Dd (L ηs) x₀ h) noise h m
      (centDelta_pos (hH.F ηs hηs) hd hh hh1 hDd0 hG) hh hh1 hm).toCovData
    let P := D.toModel A
    let ut := centPilot5bFB x₀ N (centDelta Dd (L ηs) x₀ h) h m Lc K₀ cc χ bβ β η lo hi b₀ g
    let calU := centCalU (hH.E ηs hηs) (hH.F ηs hηs) hU hUc hx₀ (hH.logScale ηs hηs) N ηs
        (centDelta Dd (L ηs) x₀ h) noise h m (centDelta_pos (hH.F ηs hηs) hd hh hh1 hDd0 hG) hh hh1 hm
    ∀ es ∈ H,
    (∀ (Ihat : ℕ → P.Ω → Matrix (Fin (p + 2)) (Fin (p + 2)) ℝ) (T : ℕ → P.Ω → P3Vec (p + 2)),
      D.IsStageStat Ihat → P.AdmissibleI es ut Ihat → P.IsOneStep es calU ut Ihat T →
      ∀ η ∈ H, P.Expand T η ∧ ((∀ n, AEMeasurable (T n) (P.QM η)) →
        TendstoInDistribution T atTop id (fun _ => P.QM η) (ProbabilityTheory.multivariateGaussian 0 Γ⁻¹))) ∧
    (∀ (T : ℕ → P.Ω → P3Vec (p + 2)), P.IsOneStep es calU ut (fun n ω => P.Info n (ut n ω) es) T →
      ∀ η ∈ H, P.Expand T η ∧ ((∀ n, AEMeasurable (T n) (P.QM η)) →
        TendstoInDistribution T atTop id (fun _ => P.QM η) (ProbabilityTheory.multivariateGaussian 0 Γ⁻¹))) := by
  intro D P ut calU es hes
  have hΔ := centDelta_pos (hH.F ηs hηs) hd hh hh1 hDd0 hG
  have hpilot : P3OP (P.QM P.η0) ut := centPilot5bFB_OP_evU hH hKη hU hUc hx₀ N (centDelta Dd (L ηs) x₀ h) noise h m
    hΔ hh hh1 hm hb₀ hreg Mc hD hη1 hη2 hg A
  have hstat : D.IsStageStat ut := fun n ω ω' hω => by simp only [ut, centPilot5bFB, hω]
  refine ⟨fun Ihat T hIs hadm hT => ?_, fun T hT => ?_⟩
  · exact grid_paper_F_unknown_onestep_U_51m hH hKη hU hUc hx₀ hd N noise h m hh hh1 hm htend hDm hDd hDd0 hDf
      hgrid hηs hG hG2 hΓ A es hes ut Ihat T hpilot hstat hIs hadm hT
  · exact grid_paper_F_unknown_onestep_U_exact_51m hH hKη hU hUc hx₀ hd N noise h m hh hh1 hm htend hDm hDd hDd0
      hDf hgrid hηs hG hG2 hΓ A es hes ut T hpilot hstat hT

set_option maxHeartbeats 1600000 in
/-- **`thm:grid`(c)(b), standard errors and coverage on the unclipped model**: for every `η* ∈ H` (the paper:
`η* = η₀` or the value held fixed), every `η` and every `Tₙ ⇒ N(0,Γ⁻¹)` under `P_{ϑ₀,η}`, the standard errors from
the TRUE information at `(Tₙ, η*)` are consistent and the studentized coordinates have nominal coverage. -/
theorem grid_paper_F_unknown_coverage_U_51m (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd)
    (hKη : ∀ e ∈ H, centAssKi (L e) U γ) (hU : IsOpen U)
    (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U) (hd : 1 ≤ d) (N : ℕ → ℕ) (noise : Option (Fin (p + 2))) (h : ℕ → ℝ)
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
    (hΓ : Γ.PosDef)
    (A : P3Atoms (p + 2) r (centNuisCovU hH hKη hU hx₀ N (centDelta Dd (L ηs) x₀ h) noise h m
      (centDelta_pos (hH.F ηs hηs) hd hh hh1 hDd0 hG) hh hh1 hm).toCovData.N) :
    let P := (centNuisCovU hH hKη hU hx₀ N (centDelta Dd (L ηs) x₀ h) noise h m
      (centDelta_pos (hH.F ηs hηs) hd hh hh1 hDd0 hG) hh hh1 hm).toCovData.toModel A
    ∀ es ∈ H, ∀ η (T : ℕ → P.Ω → P3Vec (p + 2)), TendstoInDistribution T atTop id (fun _ => P.QM η)
        (multivariateGaussian 0 Γ⁻¹) → ∀ a : Fin (p + 2),
      (∀ i j, TendstoInProb (Ω := fun _ => P.Ω) (fun _ => P.QM η) atTop
        (fun n ω => P3norm (P.Δ n) (P.Info n (T n ω) es) i j) (Γ i j)) ∧
      0 < Γ⁻¹ a a ∧
      TendstoInProb (Ω := fun _ => P.Ω) (fun _ => P.QM η) atTop (fun n ω => P3Model.seLoc P es a n (T n ω))
        (Real.sqrt (Γ⁻¹ a a)) ∧
      ((∀ n, AEMeasurable (fun ω => P3Model.seLoc P es a n (T n ω)) (P.QM η)) →
        TendstoInDistribution (fun n ω => T n ω a / P3Model.seLoc P es a n (T n ω)) atTop id
          (fun _ => P.QM η) (gaussianReal 0 1) ∧
        ∀ z : ℝ, Tendsto (fun n => P.QM η {ω | |T n ω a| ≤ z * P3Model.seLoc P es a n (T n ω)}) atTop
          (𝓝 (gaussianReal 0 1 (Icc (-z) z)))) := by
  intro P es hes η T hT a
  obtain ⟨hΓ0, -, -, -⟩ := centNuisS_ingredientsU hH hKη hU hx₀ hd N noise h m hh hh1 hm htend hDm
    hDd hDd0 hDf hgrid hηs hG hG2 hΓ A
  have hΔ := centDelta_pos (hH.F ηs hηs) hd hh hh1 hDd0 hG
  have hcD : 0 < (volume (closure Dd)).toReal / (2 * π) ^ d := div_pos hDd0 (pow_pos (by positivity) _)
  have hES := centEnv_gridEnvSys_of_assF (hH.F ηs hηs) hd hh hh1 htend hΔ hcD (fun n a => rfl) hG.choose_spec
  have hgrid' : ∀ n j, h n • zE (m n j) ∈ Dd := fun n j => (hgrid n (m n j)).2 ⟨j, rfl⟩
  obtain ⟨-, hinfo⟩ := centNuis_unif_paperU hH hKη hU hx₀ N _ noise h m hΔ hh hh1 hm hDd hDd0 hgrid' hES A hes
  exact P3Model.studentized_coverage hinfo hΓ hΓ0 hT a

/-- `J_h(0)` of the unclipped centred slice model is the Whittle matrix of the truth. -/
lemma centModelU_JwS_zero {L' : Jet p → (Fin d → ℝ) → ℝ} (hE : AssE L' x₀ U) (hF : AssF L' x₀ U γ)
    (hU : IsOpen U) (hx₀ : x₀ ∈ U) (hLS : ∀ x ω, L' x ω = x.1 + L' (0, x.2) ω) (hK : centAssKi L' U γ)
    (N : ℕ → ℕ) (e : P3Vec r) (Δ : ℕ → Fin (p + 2) → ℝ) (noise : Option (Fin (p + 2))) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hΔ : ∀ n a, 0 < Δ n a) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (cD : ℝ) (n : ℕ) :
    (centModelU hE hF hU hx₀ hLS hK N e Δ noise h m hΔ hh hh1 hm).JwS cD n 0 =
      p3JmatS h (fun n a => centSym L' x₀ (h n) a) cD n := by
  set M := centModelU hE hF hU hx₀ hLS hK N e Δ noise h m hΔ hh hh1 hm
  have hs : ∀ a, M.symS n 0 a = centSym L' x₀ (h n) a := fun a => by
    funext ω
    unfold P3FoldModelN.symS
    rw [M.ptS_zero]
    show foldSum (h n) (fun ω => Real.exp (L' (cent x₀.2.2 (h n) (ofJet x₀)) ω) *
      pd L' (cent x₀.2.2 (h n) (ofJet x₀)) (centLin (h n) (EuclideanSpace.single a 1)) ω) ω /
      foldSum (h n) (fun ω => Real.exp (L' (cent x₀.2.2 (h n) (ofJet x₀)) ω)) ω = _
    rw [cent_ofJet]; rfl
  ext a b
  simp only [P3FoldModelN.JwS, p3JmatS, Matrix.of_apply, hs]
  rfl

set_option maxHeartbeats 3200000 in
/-- **`thm:grid`(c)(b) on the unclipped model with the Whittle information**: the paper's one-step estimator at any
`η* ∈ H`, norming `Δ_h(η₀)`, with `Î` the Whittle information `J_h(ũ,η*)` of the TRUE (unclipped) model at the pilot,
or the true information `I_h(ũ,η*)`. -/
theorem grid_paper_F_unknown_onestep_U_whittle_51m (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd)
    (hKη : ∀ e ∈ H, centAssKi (L e) U γ) (hU : IsOpen U)
    (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U) (hd : 1 ≤ d) (N : ℕ → ℕ) (noise : Option (Fin (p + 2))) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    (hG0 : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (h n) 0, centEnv γ (h n) a ω ^ 2 ≤
      C * ((volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
        ∫ ω in gridCube (d := d) (h n) 0, centSym (L η0) x₀ (h n) a ω * centSym (L η0) x₀ (h n) a ω))
    {Γ : Matrix (Fin (p + 2)) (Fin (p + 2)) ℝ}
    (hG20 : Tendsto (fun n => P3norm (fun a => centDelta Dd (L η0) x₀ h n a)
      (p3JmatS h (fun n a => centSym (L η0) x₀ (h n) a) ((volume (closure Dd)).toReal / (2 * π) ^ d) n)) atTop (𝓝 Γ))
    (hΓ : Γ.PosDef)
    (A : P3Atoms (p + 2) r (centNuisCovU hH hKη hU hx₀ N (centDelta Dd (L η0) x₀ h) noise h m
      (centDelta_pos (hH.F η0 hH.η0_mem) hd hh hh1 hDd0 hG0) hh hh1 hm).toCovData.N) :
    let cD := (volume (closure Dd)).toReal / (2 * π) ^ d
    let D := (centNuisCovU hH hKη hU hx₀ N (centDelta Dd (L η0) x₀ h) noise h m
      (centDelta_pos (hH.F η0 hH.η0_mem) hd hh hh1 hDd0 hG0) hh hh1 hm).toCovData
    let P := D.toModel A
    ∀ es (hes : es ∈ H), ∀ (ut : ℕ → P.Ω → P3Vec (p + 2)) (Ihat : ℕ → P.Ω → Matrix (Fin (p + 2)) (Fin (p + 2)) ℝ)
      (T : ℕ → P.Ω → P3Vec (p + 2)),
      P3OP (P.QM P.η0) ut → D.IsStageStat ut →
      (Ihat = (fun n ω => P.Info n (ut n ω) es) ∨
        Ihat = (fun n ω => (centModelU (hH.E es hes) (hH.F es hes) hU hx₀ (hH.logScale es hes) (hKη es hes) N es
          (centDelta Dd (L η0) x₀ h) noise h m (centDelta_pos (hH.F η0 hH.η0_mem) hd hh hh1 hDd0 hG0) hh hh1 hm).JwS
            cD n (ut n ω))) →
      P.IsOneStep es (centCalU (hH.E η0 hH.η0_mem) (hH.F η0 hH.η0_mem) hU hUc hx₀ (hH.logScale η0 hH.η0_mem) N η0
        (centDelta Dd (L η0) x₀ h) noise h m (centDelta_pos (hH.F η0 hH.η0_mem) hd hh hh1 hDd0 hG0) hh hh1 hm) ut Ihat T →
      ∀ η ∈ H, P.Expand T η ∧ ((∀ n, AEMeasurable (T n) (P.QM η)) →
        TendstoInDistribution T atTop id (fun _ => P.QM η) (ProbabilityTheory.multivariateGaussian 0 Γ⁻¹)) := by
  intro cD D P es hes ut Ihat T hpilot hstat hIh hT η hη
  obtain ⟨hΓ0, -, -, -⟩ := centNuisS_ingredientsU hH hKη hU hx₀ hd N noise h m hh hh1 hm htend hDm
    hDd hDd0 hDf hgrid hH.η0_mem hG0 hG20 hΓ A
  have hΔ := centDelta_pos (hH.F η0 hH.η0_mem) hd hh hh1 hDd0 hG0
  have hcD : 0 < cD := div_pos hDd0 (pow_pos (by positivity) _)
  have hES := centEnv_gridEnvSys_of_assF (hH.F η0 hH.η0_mem) hd hh hh1 htend hΔ hcD (fun n a => rfl) hG0.choose_spec
  have hgrid' : ∀ n j, h n • zE (m n j) ∈ Dd := fun n j => (hgrid n (m n j)).2 ⟨j, rfl⟩
  obtain ⟨hsc, hinfo⟩ := centNuis_unif_paperU hH hKη hU hx₀ N _ noise h m hΔ hh hh1 hm hDd hDd0 hgrid' hES A hes
  set Ms := centModelU (hH.E es hes) (hH.F es hes) hU hx₀ (hH.logScale es hes) (hKη es hes) N es
    (centDelta Dd (L η0) x₀ h) noise h m hΔ hh hh1 hm with hMs
  -- Whittle information at `η*`: continuity in `u`
  have hW : ∀ T' ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ u : P3Vec (p + 2), ‖u‖ ≤ T' → ∀ a b,
      |P3norm (Ms.Δ n) (Ms.JwS cD n u - Ms.JwS cD n 0) a b| ≤ ε := by
    obtain ⟨Cb, -, hLoc⟩ := centModelU_localM_Cs (hH.E es hes) (hH.F es hes) hU hx₀ (hH.logScale es hes) (hKη es hes)
      N es _ noise h m hΔ hh hh1 hm hDd hDd0 hgrid' hES
    exact P3FoldModelN.whittleS_cont (M := Ms) (Cs := max Cb 1) (cD := cD)
      (le_max_right _ _ |>.trans' zero_le_one) hcD.le (hLoc (max Cb 1) le_rfl (fun _ _ => 0))
      (fun n a => (continuous_centEnv (hh n) a).measurable) (fun n a ω => centEnv_nonneg _ a ω)
      (fun n a => (centEnv_bdd (fun j => ((hH.F es hes).order j).1) (hh n) (hh1 n)).imp fun B hB ω => hB a ω) hES
      (fun n v hv a => ((hH.E es hes).cont _ hv).measurable.mul (measurable_pd_of_mem (hH.E es hes) (hH.F es hes) hU hv _))
  have hpc := AssHS.whittle_eta_sub_tendsto hH hU hx₀ hd hh hh1 htend hDd0 hG0 hes
  have e0s : ∀ n, Ms.JwS cD n 0 = p3JmatS h (fun n a => centSym (L es) x₀ (h n) a) cD n := fun n =>
    centModelU_JwS_zero (hH.E es hes) (hH.F es hes) hU hx₀ (hH.logScale es hes) (hKη es hes) N es _ noise h m hΔ hh hh1
      hm cD n
  have hcv : ∀ (f : ℕ → Matrix (Fin (p + 2)) (Fin (p + 2)) ℝ), Tendsto f atTop (𝓝 0) → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n in atTop, ∀ i j, |f n i j| ≤ ε := fun f hf ε hε =>
    eventually_all.2 fun i => eventually_all.2 fun j => by
      have hij : Tendsto (fun n => f n i j) atTop (𝓝 0) := by
        simpa using tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hf i) j
      exact (hij.eventually (Metric.closedBall_mem_nhds (0 : ℝ) hε)).mono fun n hn => by
        simpa [Real.dist_eq] using hn
  -- `Δ_h(η₀)J_h(η₀)Δ_h(η₀) - Γₙ(η₀) → 0` (both tend to `Γ`)
  have hJ0 : Tendsto (fun n => P3norm (P.Δ n) (p3JmatS h (fun n a => centSym (L η0) x₀ (h n) a) cD n) -
      P.Γn n P.η0) atTop (𝓝 0) := by
    have := hG20.sub hΓ0
    rw [sub_self] at this
    exact this
  have hadm : P.AdmissibleI es ut Ihat := by
    rcases hIh with rfl | rfl
    · exact P3Model.admissibleI_exact_51m P es ut
    · intro i j
      refine P3_oP_of_OP_unif (P.QM P.η0) (fun n u => P3norm (P.Δ n) (Ms.JwS cD n u - P.Info n u es) i j)
        ut (fun T' ε hε => ?_) hpilot
      filter_upwards [hW T' (ε / 4) (by positivity), hcv _ hpc (ε / 4) (by positivity),
        hcv _ hJ0 (ε / 4) (by positivity), hinfo T' (ε / 4) (by positivity)] with n h1 h2 h3 h4 u hu
      have a1 := abs_le.1 (h1 u hu i j)
      have a2 := abs_le.1 (h2 i j)
      have a3 := abs_le.1 (h3 i j)
      have a4 := abs_le.1 (h4 u hu i j)
      have e1 : P3norm (Ms.Δ n) (Ms.JwS cD n u - Ms.JwS cD n 0) i j =
          P3norm (P.Δ n) (Ms.JwS cD n u) i j - P3norm (P.Δ n) (Ms.JwS cD n 0) i j := by
        rw [P3norm_sub, Matrix.sub_apply]; rfl
      have e2 : P3norm (centDelta Dd (L η0) x₀ h n)
          (p3JmatS h (fun n a => centSym (L es) x₀ (h n) a) cD n -
            p3JmatS h (fun n a => centSym (L η0) x₀ (h n) a) cD n) i j =
          P3norm (P.Δ n) (Ms.JwS cD n 0) i j -
            P3norm (P.Δ n) (p3JmatS h (fun n a => centSym (L η0) x₀ (h n) a) cD n) i j := by
        rw [e0s, P3norm_sub, Matrix.sub_apply]; rfl
      rw [e1] at a1
      rw [e2] at a2
      simp only [Matrix.sub_apply] at a3 a4
      have e : P3norm (P.Δ n) (Ms.JwS cD n u - P.Info n u es) i j =
          P3norm (P.Δ n) (Ms.JwS cD n u) i j - P3norm (P.Δ n) (P.Info n u es) i j := by
        rw [P3norm_sub, Matrix.sub_apply]
      rw [e]
      exact abs_le.2 ⟨by linarith, by linarith⟩
  have hIs : D.IsStageStat Ihat := by
    intro n ω ω' hω
    have hu := hstat n ω ω' hω
    rcases hIh with rfl | rfl <;> simp only [hu]
  exact grid_paper_F_unknown_onestep_U_51m hH hKη hU hUc hx₀ hd N noise h m hh hh1 hm htend hDm hDd hDd0 hDf
    hgrid hH.η0_mem hG0 hG20 hΓ A es hes ut Ihat T hpilot hstat hIs hadm hT η hη

end oneStepU


end MLEJets.Bridge
