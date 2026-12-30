import MLEJets.Bridge.GridGlobalMLEDecoupled_53z
import MLEJets.Bridge.GridGlobalMleXi51aa

/-!
# `cor:reml` on grids, nuisance held at `η*`, under `thm:globalmle`'s own hypotheses (review 55f, B1)

`centNuis_globalmle_{reml,prof}_xi_51aa` required Assumption H on a set containing the whole box `Θ` and assumed that the
normalised information at `η*` has the limit `Γ`. Here, as in `thm_globalmle_paper_53z` for maximum likelihood:

* Assumption H holds on the local `U ∋ ϑ₀` only; Assumptions E, F and `ass:K`(i) are for `ϑ ↦ f_{ϑ,η*}` on `Θ' = U₂ ⊇ Θ`;
* the limit of the information at `η*` is derived from the one at the truth (`AssHS.assG_eta_of_eta0`).

`expand_transfer_star_55j`, `expand_transfer_norm0_55j`: the transfer of 53z for ANY statistic with the expansion in the model
at `η*`, whatever the criterion it maximises. **`centNuis_globalmle_reml_paper_55j`**, **`centNuis_globalmle_prof_paper_55j`**.
-/

noncomputable section
set_option autoImplicit false

namespace MLEJets.Bridge.GlobalMLER55j

open MLEJets.Bridge.GlobalMLER53z GaussianLean.L2Compression
open Real MeasureTheory Filter Topology Matrix ProbabilityTheory GaussianLean GaussianLean.Skeleton
open GaussianLean.Poisson MLEJets.Partials19b AsymptoticStats GaussianLean.TaperGrid MLEJets.Bridge

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {p r d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

variable {L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U U₂ : Set (Jet p)} {γ : Fin p → ℝ}
    {H H' : Set (P3Vec r)} {η0 : P3Vec r} {γ' CN : ℝ}
    {dηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {dηpd : P3Vec r → Jet p → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}

variable (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd) (hU : IsOpen U) (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U)

set_option maxHeartbeats 6400000 in
/-- An estimator with the expansion in the model at `η*` has it, and the limit law, under every `P_{ϑ₀,η}`, `η ∈ H`
(norming `Δ_h(η*)`). -/
theorem expand_transfer_star_55j (hd : 1 ≤ d)
    (N : ℕ → ℕ) (hN : ∀ n, 0 < N n) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    {ηs : P3Vec r} (hηs : ηs ∈ H)
    (hE₂ : AssE (L ηs) x₀ U₂) (hF₂ : AssF (L ηs) x₀ U₂ γ) (hU₂ : IsOpen U₂) (hUc₂ : Convex ℝ U₂)
    (hx₀₂ : x₀ ∈ U₂) (hK₂ : centAssKi (L ηs) U₂ γ)
    (hG : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (h n) 0, centEnv γ (h n) a ω ^ 2 ≤
      C * ((volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
        ∫ ω in gridCube (d := d) (h n) 0, centSym (L ηs) x₀ (h n) a ω * centSym (L ηs) x₀ (h n) a ω))
    {Γ : Matrix (Fin (p + 2)) (Fin (p + 2)) ℝ}
    (hG2 : Tendsto (fun n => P3norm (fun a => centDelta Dd (L ηs) x₀ h n a)
      (p3JmatS h (fun n a => centSym (L ηs) x₀ (h n) a) ((volume (closure Dd)).toReal / (2 * π) ^ d) n)) atTop (𝓝 Γ))
    (hΓ : Γ.PosDef)
    (A : P3Atoms (p + 2) r (centNuisCov hH hU hUc hx₀ N (centDelta Dd (L ηs) x₀ h) none h m
      (centDelta_pos (hH.F ηs hηs) hd hh hh1 hDd0 hG) hh hh1 hm).toCovData.N) :
    let D := (centNuisCov hH hU hUc hx₀ N (centDelta Dd (L ηs) x₀ h) none h m
      (centDelta_pos (hH.F ηs hηs) hd hh hh1 hDd0 hG) hh hh1 hm).toCovData
    let P := D.toModel A
    ∀ (Cs : ℝ) (A0 : P3Atoms (p + 2) r
        (cgMU hE₂ hF₂ hU₂ hx₀₂ (hH.logScale ηs hηs) hK₂ N ηs none h m hh hh1 hm
          (centDelta_pos hF₂ hd hh hh1 hDd0 hG)).toFoldCov.toCovData.N),
      let Ps := (cgMU hE₂ hF₂ hU₂ hx₀₂ (hH.logScale ηs hηs) hK₂ N ηs none h m hh hh1 hm
          (centDelta_pos hF₂ hd hh hh1 hDd0 hG)).toFoldCov.toCovData.toModel
        (cgAU hE₂ hF₂ hU₂ hx₀₂ (hH.logScale ηs hηs) hK₂ N ηs none h m hh hh1 hm
          (centDelta_pos hF₂ hd hh hh1 hDd0 hG) Cs A0)
      ∀ (uh : ℕ → (∀ k, Fin (N k) → ℝ) → P3Vec (p + 2)), Ps.Expand uh Ps.η0 →
        D.IsStageStat uh →
        ∀ η ∈ H, P.Expand uh η ∧ ((∀ n, AEMeasurable (fun ω : P.Ω => uh n ω) (P.QM η)) →
          TendstoInDistribution (fun n (ω : P.Ω) => uh n ω) atTop id (fun _ => P.QM η)
            (multivariateGaussian 0 Γ⁻¹)) := by
  intro D P
  have hΔ := centDelta_pos (hH.F ηs hηs) hd hh hh1 hDd0 hG
  obtain ⟨hΓ0, -, -, -, -, hcondH⟩ := centNuisS_ingredients hH hU hUc hx₀ hd N none h m hh hh1 hm htend hDm hDd
    hDd0 hDf hgrid hηs hG hG2 hΓ A
  intro Cs A0 Ps uh hexpS hs η hη
  have e1 := centNuisCov_QM_eq_53z hH hU hUc hx₀ N _ none h m hΔ hh hh1 hm hηs hE₂ hF₂ hU₂ hx₀₂ hK₂ ηs A
    (cgAU hE₂ hF₂ hU₂ hx₀₂ (hH.logScale ηs hηs) hK₂ N ηs none h m hh hh1 hm hΔ Cs A0)
  have e2 : (fun n (ω : ∀ k, Fin (N k) → ℝ) => uh n ω - P3act (P.Γn n ηs)⁻¹ (P.Z n ηs ω)) =
      fun n ω => uh n ω - P3act (Ps.Γn n Ps.η0)⁻¹ (Ps.Z n Ps.η0 ω) := by
    funext n ω
    rw [show P.Γn n ηs = Ps.Γn n Ps.η0 from centNuisCov_Γn_eq_53z hH hU hUc hx₀ N _ none h m hΔ hh hh1 hm hηs
      hE₂ hF₂ hU₂ hx₀₂ hK₂ ηs A
      (cgAU hE₂ hF₂ hU₂ hx₀₂ (hH.logScale ηs hηs) hK₂ N ηs none h m hh hh1 hm hΔ Cs A0) n,
      show P.Z n ηs ω = Ps.Z n Ps.η0 ω from centNuisCov_Z_eq_53z hH hU hUc hx₀ N _ none h m hΔ hh hh1 hm hηs
      hE₂ hF₂ hU₂ hx₀₂ hK₂ ηs A
      (cgAU hE₂ hF₂ hU₂ hx₀₂ (hH.logScale ηs hηs) hK₂ N ηs none h m hh hh1 hm hΔ Cs A0) n ω]
  have hT1 : TendstoInMeasure (α := ∀ k, Fin (N k) → ℝ) (P.QM ηs)
      (fun n ω => uh n ω - P3act (P.Γn n ηs)⁻¹ (P.Z n ηs ω)) atTop 0 := by
    rw [show (P.QM ηs : Measure (∀ k, Fin (N k) → ℝ)) = Ps.QM Ps.η0 from e1, e2]
    exact hexpS
  obtain ⟨hMCs, hZs, hΓs, hclts⟩ := hcondH ηs hηs
  have hOP : P3OP (P.QM ηs) (fun n => P.Z n ηs) := p3OP_of_tendstoInDistribution hclts
  have hdet : Γ.det ≠ 0 := hΓ.det_pos.ne'
  have hA : Tendsto (fun n => ‖P3act (P.Γn n ηs)⁻¹ - P3act (P.Γn n P.η0)⁻¹‖) atTop (𝓝 0) := by
    have h1 := (continuous_P3act.tendsto _).comp (P3_tendsto_inv hΓs hdet)
    have h2 := (continuous_P3act.tendsto _).comp (P3_tendsto_inv hΓ0 hdet)
    have := (h1.sub h2).norm
    simpa using this
  have hT2 : P.Expand uh ηs := by
    have hsum := tendstoInMeasure_add_zero hT1 (tendstoInMeasure_clm_of_OP hA hOP)
    unfold P3Model.Expand
    refine hsum.congr_left (fun n => ae_of_all _ fun ω => ?_)
    exact sub_add_sub_cancel _ _ _
  obtain ⟨c0, C0, hc0, hEig⟩ := P3_eig_of_tendsto hΓ0 hΓ
  have hK' : ∀ᶠ n in atTop, ∀ v, ‖P3act ((D.toModel A).Γn n D.η0)⁻¹ v‖ ≤ c0⁻¹ * ‖v‖ :=
    hEig.mono fun n hn v => P3act_inv_le_of_eigIn hc0 hn v
  obtain ⟨hMC, hZη, -, hclt⟩ := hcondH η hη
  have hexp : P.Expand uh η := D.expand_transfer_stat_from A hMCs.1 hZs hMC.2 hZη hK' hs hT2
  exact ⟨hexp, fun hm' => P.asN_of_expand hexp hclt hΓ0 hΓ hm'⟩

set_option maxHeartbeats 6400000 in
/-- The same in the paper's norming `Δ_h(η₀)`. -/
theorem expand_transfer_norm0_55j (hd : 1 ≤ d)
    (N : ℕ → ℕ) (hN : ∀ n, 0 < N n) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    {ηs : P3Vec r} (hηs : ηs ∈ H)
    (hE₂ : AssE (L ηs) x₀ U₂) (hF₂ : AssF (L ηs) x₀ U₂ γ) (hU₂ : IsOpen U₂) (hUc₂ : Convex ℝ U₂)
    (hx₀₂ : x₀ ∈ U₂) (hK₂ : centAssKi (L ηs) U₂ γ)
    (hG : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (h n) 0, centEnv γ (h n) a ω ^ 2 ≤
      C * ((volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
        ∫ ω in gridCube (d := d) (h n) 0, centSym (L ηs) x₀ (h n) a ω * centSym (L ηs) x₀ (h n) a ω))
    {Γ : Matrix (Fin (p + 2)) (Fin (p + 2)) ℝ}
    (hG2 : Tendsto (fun n => P3norm (fun a => centDelta Dd (L ηs) x₀ h n a)
      (p3JmatS h (fun n a => centSym (L ηs) x₀ (h n) a) ((volume (closure Dd)).toReal / (2 * π) ^ d) n)) atTop (𝓝 Γ))
    (hΓ : Γ.PosDef)
    (A : P3Atoms (p + 2) r (centNuisCov hH hU hUc hx₀ N (centDelta Dd (L ηs) x₀ h) none h m
      (centDelta_pos (hH.F ηs hηs) hd hh hh1 hDd0 hG) hh hh1 hm).toCovData.N)
    (hG0 : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (h n) 0, centEnv γ (h n) a ω ^ 2 ≤
      C * ((volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
        ∫ ω in gridCube (d := d) (h n) 0, centSym (L η0) x₀ (h n) a ω * centSym (L η0) x₀ (h n) a ω))
    (hG20 : Tendsto (fun n => P3norm (fun a => centDelta Dd (L η0) x₀ h n a)
      (p3JmatS h (fun n a => centSym (L η0) x₀ (h n) a) ((volume (closure Dd)).toReal / (2 * π) ^ d) n)) atTop (𝓝 Γ))
    (B : P3Atoms (p + 2) r (centNuisCov hH hU hUc hx₀ N (centDelta Dd (L η0) x₀ h) none h m
      (centDelta_pos (hH.F η0 hH.η0_mem) hd hh hh1 hDd0 hG0) hh hh1 hm).toCovData.N) :
    let P := (centNuisCov hH hU hUc hx₀ N (centDelta Dd (L ηs) x₀ h) none h m
      (centDelta_pos (hH.F ηs hηs) hd hh hh1 hDd0 hG) hh hh1 hm).toCovData.toModel A
    let D0 := (centNuisCov hH hU hUc hx₀ N (centDelta Dd (L η0) x₀ h) none h m
      (centDelta_pos (hH.F η0 hH.η0_mem) hd hh hh1 hDd0 hG0) hh hh1 hm).toCovData
    let P0 := D0.toModel B
    ∀ (Cs : ℝ) (A0 : P3Atoms (p + 2) r
        (cgMU hE₂ hF₂ hU₂ hx₀₂ (hH.logScale ηs hηs) hK₂ N ηs none h m hh hh1 hm
          (centDelta_pos hF₂ hd hh hh1 hDd0 hG)).toFoldCov.toCovData.N),
      let Ps := (cgMU hE₂ hF₂ hU₂ hx₀₂ (hH.logScale ηs hηs) hK₂ N ηs none h m hh hh1 hm
          (centDelta_pos hF₂ hd hh hh1 hDd0 hG)).toFoldCov.toCovData.toModel
        (cgAU hE₂ hF₂ hU₂ hx₀₂ (hH.logScale ηs hηs) hK₂ N ηs none h m hh hh1 hm
          (centDelta_pos hF₂ hd hh hh1 hDd0 hG) Cs A0)
      ∀ (uh : ℕ → (∀ k, Fin (N k) → ℝ) → P3Vec (p + 2)), Ps.Expand uh Ps.η0 → D0.IsStageStat uh →
        ∀ η ∈ H,
          P0.Expand (fun n ω => P3act (Matrix.diagonal fun a =>
            centDelta Dd (L ηs) x₀ h n a / centDelta Dd (L η0) x₀ h n a) (uh n ω)) η ∧
          ((∀ n, AEMeasurable (fun ω : P0.Ω => P3act (Matrix.diagonal fun a =>
              centDelta Dd (L ηs) x₀ h n a / centDelta Dd (L η0) x₀ h n a) (uh n ω)) (P0.QM η)) →
            TendstoInDistribution (fun n (ω : P0.Ω) => P3act (Matrix.diagonal fun a =>
              centDelta Dd (L ηs) x₀ h n a / centDelta Dd (L η0) x₀ h n a) (uh n ω)) atTop id
              (fun _ => P0.QM η) (multivariateGaussian 0 Γ⁻¹)) := by
  intro P D0 P0
  have hΔs := centDelta_pos (hH.F ηs hηs) hd hh hh1 hDd0 hG
  have hΔ0 := centDelta_pos (hH.F η0 hH.η0_mem) hd hh hh1 hDd0 hG0
  have hC := expand_transfer_star_55j hH hU hUc hx₀ hd N hN h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid
    hηs hE₂ hF₂ hU₂ hUc₂ hx₀₂ hK₂ hG hG2 hΓ A
  obtain ⟨hΓ0, -, -, -, -, hcondH⟩ := centNuisS_ingredients hH hU hUc hx₀ hd N none h m hh hh1 hm htend hDm hDd
    hDd0 hDf hgrid hηs hG hG2 hΓ A
  obtain ⟨hΓ00, -, -, -, -, hcondH0⟩ := centNuisS_ingredients hH hU hUc hx₀ hd N none h m hh hh1 hm htend hDm hDd
    hDd0 hDf hgrid hH.η0_mem hG0 hG20 hΓ B
  intro Cs A0 Ps uh hexpS hs η hη
  have hs' : (centNuisCov hH hU hUc hx₀ N (centDelta Dd (L ηs) x₀ h) none h m hΔs hh hh1 hm).toCovData.IsStageStat
      uh := fun n ω ω' hω => hs n ω ω' hω
  obtain ⟨hexp1, -⟩ := hC Cs A0 uh hexpS hs' η hη
  -- `lem:pc-norm`: `Δ_h(η*)/Δ_h(η₀) → 1`
  have hdiag : ∀ a, 0 < Γ a a := fun a => hΓ.diag_pos
  have hent : ∀ (f : ℕ → Matrix (Fin (p + 2)) (Fin (p + 2)) ℝ), Tendsto f atTop (𝓝 Γ) → ∀ a,
      Tendsto (fun n => f n a a) atTop (𝓝 (Γ a a)) := fun f hf a =>
    tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hf a) a
  have hr : ∀ a, Tendsto (fun n => centDelta Dd (L ηs) x₀ h n a / centDelta Dd (L η0) x₀ h n a) atTop (𝓝 1) := by
    intro a
    have t1 := hent _ hΓ0 a
    have t0 := hent _ hΓ00 a
    have hq : Tendsto (fun n => P.Γn n P.η0 a a / P0.Γn n P0.η0 a a) atTop (𝓝 1) := by
      have := t1.div t0 (hdiag a).ne'
      rwa [div_self (hdiag a).ne'] at this
    have hsq : (fun n => P.Γn n P.η0 a a / P0.Γn n P0.η0 a a) =ᶠ[atTop]
        fun n => (centDelta Dd (L ηs) x₀ h n a / centDelta Dd (L η0) x₀ h n a) ^ 2 := by
      filter_upwards [t0.eventually_ne (hdiag a).ne'] with n hn
      have e := centNuisCov_Γn_norm hH hU hUc hx₀ N (centDelta Dd (L ηs) x₀ h) (centDelta Dd (L η0) x₀ h) none h m
        hΔs hΔ0 hh hh1 hm A B n η0 a a
      have e' : P0.Γn n P0.η0 a a = (centDelta Dd (L η0) x₀ h n a / centDelta Dd (L ηs) x₀ h n a) *
          (centDelta Dd (L η0) x₀ h n a / centDelta Dd (L ηs) x₀ h n a) * P.Γn n P.η0 a a := e
      rw [e'] at hn ⊢
      have h1 := (hΔs n a).ne'
      have h2 := (hΔ0 n a).ne'
      have h3 : P.Γn n P.η0 a a ≠ 0 := fun h0 => hn (by rw [h0, mul_zero])
      field_simp
    have h2 := hq.congr' hsq
    have h3 := ((Real.continuous_sqrt.tendsto 1).comp h2)
    rw [Real.sqrt_one] at h3
    refine h3.congr fun n => ?_
    simp only [Function.comp_apply]
    exact Real.sqrt_sq (div_pos (hΔs n a) (hΔ0 n a)).le
  obtain ⟨-, -, -, hclt1⟩ := hcondH η hη
  have hexp0 := centNuisCov_expand_norm hH hU hUc hx₀ N _ _ none h m hΔs hΔ0 hh hh1 hm A B hΓ η uh hr hΓ0 hΓ00
    hclt1 hexp1
  obtain ⟨-, -, -, hclt0⟩ := hcondH0 η hη
  exact ⟨hexp0, fun hm' => P0.asN_of_expand hexp0 hclt0 hΓ00 hΓ hm'⟩

set_option maxHeartbeats 6400000 in
/-- **`cor:reml` on grids, REML, nuisance held at `η* ∈ H`, every `ξ`**, hypotheses of `thm:globalmle`: Assumption H on the
local `U`; E, F, `ass:K`(i) for the model at `η*` on `Θ' ⊇ Θ`; G at the truth, its growth part at `η*`. -/
theorem centNuis_globalmle_reml_paper_55j (hd : 1 ≤ d)
    (N : ℕ → ℕ) (hN : ∀ n, 0 < N n) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    {ηs : P3Vec r} (hηs : ηs ∈ H)
    (hE₂ : AssE (L ηs) x₀ U₂) (hF₂ : AssF (L ηs) x₀ U₂ γ) (hU₂ : IsOpen U₂) (hUc₂ : Convex ℝ U₂)
    (hx₀₂ : x₀ ∈ U₂) (hK₂ : centAssKi (L ηs) U₂ γ)
    (hG : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (h n) 0, centEnv γ (h n) a ω ^ 2 ≤
      C * ((volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
        ∫ ω in gridCube (d := d) (h n) 0, centSym (L ηs) x₀ (h n) a ω * centSym (L ηs) x₀ (h n) a ω))
    {Γ : Matrix (Fin (p + 2)) (Fin (p + 2)) ℝ}
    (hΓ : Γ.PosDef)
    {Θ : Set (Jet p)} (hΘc : IsCompact Θ) (hΘv : Convex ℝ Θ) (hΘn : Θ ∈ 𝓝 x₀) (hΘU : Θ ⊆ U₂)
    (hband : centBandK (L ηs) x₀ Θ h) (hKiii : centKiii (L ηs) x₀ Θ h (centDelta Dd (L ηs) x₀ h))
    (nobs : ℕ → ℝ)
    {r₀ : ℕ} {k : ℕ → ℕ} (X : ∀ n, Matrix (Fin (N n)) (Fin r₀) ℝ) (hX : ∀ n, Function.Injective (X n).mulVec)
    (Ac : ∀ n, Matrix (Fin (N n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = N n)
    (A : P3Atoms (p + 2) r (centNuisCov hH hU hUc hx₀ N (centDelta Dd (L ηs) x₀ h) none h m
      (centDelta_pos (hH.F ηs hηs) hd hh hh1 hDd0 hG) hh hh1 hm).toCovData.N)
    (hG0 : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (h n) 0, centEnv γ (h n) a ω ^ 2 ≤
      C * ((volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
        ∫ ω in gridCube (d := d) (h n) 0, centSym (L η0) x₀ (h n) a ω * centSym (L η0) x₀ (h n) a ω))
    (hG20 : Tendsto (fun n => P3norm (fun a => centDelta Dd (L η0) x₀ h n a)
      (p3JmatS h (fun n a => centSym (L η0) x₀ (h n) a) ((volume (closure Dd)).toReal / (2 * π) ^ d) n)) atTop (𝓝 Γ))
    (B : P3Atoms (p + 2) r (centNuisCov hH hU hUc hx₀ N (centDelta Dd (L η0) x₀ h) none h m
      (centDelta_pos (hH.F η0 hH.η0_mem) hd hh hh1 hDd0 hG0) hh hh1 hm).toCovData.N) :
    let P := (centNuisCov hH hU hUc hx₀ N (centDelta Dd (L ηs) x₀ h) none h m
      (centDelta_pos (hH.F ηs hηs) hd hh hh1 hDd0 hG) hh hh1 hm).toCovData.toModel A
    let D0 := (centNuisCov hH hU hUc hx₀ N (centDelta Dd (L η0) x₀ h) none h m
      (centDelta_pos (hH.F η0 hH.η0_mem) hd hh hh1 hDd0 hG0) hh hh1 hm).toCovData
    let P0 := D0.toModel B
    ∃ Cs : ℝ, ∀ A0 : P3Atoms (p + 2) r
        (cgMU hE₂ hF₂ hU₂ hx₀₂ (hH.logScale ηs hηs) hK₂ N ηs none h m hh hh1 hm
          (centDelta_pos hF₂ hd hh hh1 hDd0 hG)).toFoldCov.toCovData.N,
      let Ps := (cgMU hE₂ hF₂ hU₂ hx₀₂ (hH.logScale ηs hηs) hK₂ N ηs none h m hh hh1 hm
          (centDelta_pos hF₂ hd hh hh1 hDd0 hG)).toFoldCov.toCovData.toModel
        (cgAU hE₂ hF₂ hU₂ hx₀₂ (hH.logScale ηs hηs) hK₂ N ηs none h m hh hh1 hm
          (centDelta_pos hF₂ hd hh hh1 hDd0 hG) Cs
          (A0.withReml (cgMU hE₂ hF₂ hU₂ hx₀₂ (hH.logScale ηs hηs) hK₂ N ηs none h m hh hh1 hm
            (centDelta_pos hF₂ hd hh hh1 hDd0 hG)).toFoldCov.toCovData.toCovData Ac
            (fun n => contrasts_injective (X n) (hX n) (Ac n) (hspan n) (hk n))))
      ∀ (ξ : Fin r₀ → ℝ) (uh : ℕ → (∀ k, Fin (N k) → ℝ) → P3Vec (p + 2)) eh,
        Ps.IsMax Ps.Lreml (centU x₀ Θ h (centDelta Dd (L ηs) x₀ h)) {Ps.η0} uh eh → D0.IsStageStat uh →
        ∀ η ∈ H,
          P0.Expand (fun n ω => P3act (Matrix.diagonal fun a =>
            centDelta Dd (L ηs) x₀ h n a / centDelta Dd (L η0) x₀ h n a) (uh n (regShift N X ξ ω))) η ∧
          ((∀ n, AEMeasurable (fun ω : P0.Ω => P3act (Matrix.diagonal fun a =>
              centDelta Dd (L ηs) x₀ h n a / centDelta Dd (L η0) x₀ h n a) (uh n (regShift N X ξ ω))) (P0.QM η)) →
            TendstoInDistribution (fun n (ω : P0.Ω) => P3act (Matrix.diagonal fun a =>
              centDelta Dd (L ηs) x₀ h n a / centDelta Dd (L η0) x₀ h n a) (uh n (regShift N X ξ ω))) atTop id
              (fun _ => P0.QM η) (multivariateGaussian 0 Γ⁻¹)) := by
  intro P D0 P0
  have hF := hH.F ηs hηs
  have hγ : ∀ j, 0 ≤ γ j := fun j => (hF.order j).1
  have hJpos : ∀ n a, 0 < (volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
      ∫ ω in gridCube (d := d) (h n) 0, centSym (L ηs) x₀ (h n) a ω * centSym (L ηs) x₀ (h n) a ω := by
    obtain ⟨CG, hCG⟩ := id hG
    exact fun n a => centJ_pos hγ hd (hh n) (hh1 n) (div_pos hDd0 (pow_pos (by positivity) _)) a (hCG n a)
  have hG2 := (AssHS.assG_eta_of_eta0 hH hU hx₀ hd hh hh1 htend hDd0 hG0 hG20 hηs hJpos).2.1
  obtain ⟨Cs, hC⟩ := grid_paper_globalmle_unknown_box_reml hE₂ hF₂ hU₂ hUc₂ hx₀₂
    (hH.logScale ηs hηs) hK₂ hd N hN ηs h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid hG hG2 hΓ hΘc hΘv hΘn hΘU
    hband hKiii nobs X hX Ac hspan hk
  refine ⟨Cs, fun A0 => ?_⟩
  intro Ps ξ uh eh hmax hs
  refine expand_transfer_norm0_55j hH hU hUc hx₀ hd N hN h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid
    hηs hE₂ hF₂ hU₂ hUc₂ hx₀₂ hK₂ hG hG2 hΓ A hG0 hG20 B Cs _ (fun n ω => uh n (regShift N X ξ ω))
    ((hC A0).2 _ (fun n ω => eh n (regShift N X ξ ω)) ?_).1 ?_
  · intro n ω
    obtain ⟨h1, h2, h3⟩ := hmax n (regShift N X ξ ω)
    refine ⟨h1, h2, fun u hu η hη => ?_⟩
    have := h3 u hu η hη
    exact (P3Atoms.withReml_shift A0 _ Ac (fun n => contrasts_injective (X n) (hX n) (Ac n) (hspan n) (hk n)) X hspan n u η (ω n) ξ).symm.trans_le
      (this.trans_eq (P3Atoms.withReml_shift A0 _ Ac (fun n => contrasts_injective (X n) (hX n) (Ac n) (hspan n) (hk n)) X hspan n
        (uh n (regShift N X ξ ω)) (eh n (regShift N X ξ ω)) (ω n) ξ))
  · intro n ω ω' hω
    exact hs n _ _ (by simp only [regShift, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, hω]; rfl)

set_option maxHeartbeats 6400000 in
/-- **`cor:reml` on grids, profile likelihood, nuisance held at `η* ∈ H`, every `ξ`**; hypotheses as for REML. -/
theorem centNuis_globalmle_prof_paper_55j (hd : 1 ≤ d)
    (N : ℕ → ℕ) (hN : ∀ n, 0 < N n) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    {ηs : P3Vec r} (hηs : ηs ∈ H)
    (hE₂ : AssE (L ηs) x₀ U₂) (hF₂ : AssF (L ηs) x₀ U₂ γ) (hU₂ : IsOpen U₂) (hUc₂ : Convex ℝ U₂)
    (hx₀₂ : x₀ ∈ U₂) (hK₂ : centAssKi (L ηs) U₂ γ)
    (hG : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (h n) 0, centEnv γ (h n) a ω ^ 2 ≤
      C * ((volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
        ∫ ω in gridCube (d := d) (h n) 0, centSym (L ηs) x₀ (h n) a ω * centSym (L ηs) x₀ (h n) a ω))
    {Γ : Matrix (Fin (p + 2)) (Fin (p + 2)) ℝ}
    (hΓ : Γ.PosDef)
    {Θ : Set (Jet p)} (hΘc : IsCompact Θ) (hΘv : Convex ℝ Θ) (hΘn : Θ ∈ 𝓝 x₀) (hΘU : Θ ⊆ U₂)
    (hband : centBandK (L ηs) x₀ Θ h) (hKiii : centKiii (L ηs) x₀ Θ h (centDelta Dd (L ηs) x₀ h))
    (nobs : ℕ → ℝ)
    {r₀ : ℕ} {k : ℕ → ℕ} (X : ∀ n, Matrix (Fin (N n)) (Fin r₀) ℝ) (hX : ∀ n, Function.Injective (X n).mulVec)
    (Ac : ∀ n, Matrix (Fin (N n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = N n)
    (A : P3Atoms (p + 2) r (centNuisCov hH hU hUc hx₀ N (centDelta Dd (L ηs) x₀ h) none h m
      (centDelta_pos (hH.F ηs hηs) hd hh hh1 hDd0 hG) hh hh1 hm).toCovData.N)
    (hG0 : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (h n) 0, centEnv γ (h n) a ω ^ 2 ≤
      C * ((volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
        ∫ ω in gridCube (d := d) (h n) 0, centSym (L η0) x₀ (h n) a ω * centSym (L η0) x₀ (h n) a ω))
    (hG20 : Tendsto (fun n => P3norm (fun a => centDelta Dd (L η0) x₀ h n a)
      (p3JmatS h (fun n a => centSym (L η0) x₀ (h n) a) ((volume (closure Dd)).toReal / (2 * π) ^ d) n)) atTop (𝓝 Γ))
    (B : P3Atoms (p + 2) r (centNuisCov hH hU hUc hx₀ N (centDelta Dd (L η0) x₀ h) none h m
      (centDelta_pos (hH.F η0 hH.η0_mem) hd hh hh1 hDd0 hG0) hh hh1 hm).toCovData.N) :
    let P := (centNuisCov hH hU hUc hx₀ N (centDelta Dd (L ηs) x₀ h) none h m
      (centDelta_pos (hH.F ηs hηs) hd hh hh1 hDd0 hG) hh hh1 hm).toCovData.toModel A
    let D0 := (centNuisCov hH hU hUc hx₀ N (centDelta Dd (L η0) x₀ h) none h m
      (centDelta_pos (hH.F η0 hH.η0_mem) hd hh hh1 hDd0 hG0) hh hh1 hm).toCovData
    let P0 := D0.toModel B
    ∃ Cs : ℝ, ∀ A0 : P3Atoms (p + 2) r
        (cgMU hE₂ hF₂ hU₂ hx₀₂ (hH.logScale ηs hηs) hK₂ N ηs none h m hh hh1 hm
          (centDelta_pos hF₂ hd hh hh1 hDd0 hG)).toFoldCov.toCovData.N,
      let Ps := (cgMU hE₂ hF₂ hU₂ hx₀₂ (hH.logScale ηs hηs) hK₂ N ηs none h m hh hh1 hm
          (centDelta_pos hF₂ hd hh hh1 hDd0 hG)).toFoldCov.toCovData.toModel
        (cgAU hE₂ hF₂ hU₂ hx₀₂ (hH.logScale ηs hηs) hK₂ N ηs none h m hh hh1 hm
          (centDelta_pos hF₂ hd hh hh1 hDd0 hG) Cs
          (A0.withReml (cgMU hE₂ hF₂ hU₂ hx₀₂ (hH.logScale ηs hηs) hK₂ N ηs none h m hh hh1 hm
            (centDelta_pos hF₂ hd hh hh1 hDd0 hG)).toFoldCov.toCovData.toCovData Ac
            (fun n => contrasts_injective (X n) (hX n) (Ac n) (hspan n) (hk n))))
      let Dm := meanDataOfSpan (cgMU hE₂ hF₂ hU₂ hx₀₂ (hH.logScale ηs hηs) hK₂ N ηs none h m hh hh1 hm
            (centDelta_pos hF₂ hd hh hh1 hDd0 hG)).toFoldCov.toCovData.toCovData X hX Ac hspan hk
      ∀ (ξ : Fin r₀ → ℝ) (uh : ℕ → (∀ k, Fin (N k) → ℝ) → P3Vec (p + 2)) eh,
        Ps.IsMax (p3Lpr (M := Ps) Dm) (centU x₀ Θ h (centDelta Dd (L ηs) x₀ h)) {Ps.η0} uh eh → D0.IsStageStat uh →
        ∀ η ∈ H,
          P0.Expand (fun n ω => P3act (Matrix.diagonal fun a =>
            centDelta Dd (L ηs) x₀ h n a / centDelta Dd (L η0) x₀ h n a) (uh n (regShift N X ξ ω))) η ∧
          ((∀ n, AEMeasurable (fun ω : P0.Ω => P3act (Matrix.diagonal fun a =>
              centDelta Dd (L ηs) x₀ h n a / centDelta Dd (L η0) x₀ h n a) (uh n (regShift N X ξ ω))) (P0.QM η)) →
            TendstoInDistribution (fun n (ω : P0.Ω) => P3act (Matrix.diagonal fun a =>
              centDelta Dd (L ηs) x₀ h n a / centDelta Dd (L η0) x₀ h n a) (uh n (regShift N X ξ ω))) atTop id
              (fun _ => P0.QM η) (multivariateGaussian 0 Γ⁻¹)) := by
  intro P D0 P0
  have hF := hH.F ηs hηs
  have hγ : ∀ j, 0 ≤ γ j := fun j => (hF.order j).1
  have hJpos : ∀ n a, 0 < (volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
      ∫ ω in gridCube (d := d) (h n) 0, centSym (L ηs) x₀ (h n) a ω * centSym (L ηs) x₀ (h n) a ω := by
    obtain ⟨CG, hCG⟩ := id hG
    exact fun n a => centJ_pos hγ hd (hh n) (hh1 n) (div_pos hDd0 (pow_pos (by positivity) _)) a (hCG n a)
  have hG2 := (AssHS.assG_eta_of_eta0 hH hU hx₀ hd hh hh1 htend hDd0 hG0 hG20 hηs hJpos).2.1
  obtain ⟨Cs, hC⟩ := grid_paper_globalmle_unknown_box_prof hE₂ hF₂ hU₂ hUc₂ hx₀₂
    (hH.logScale ηs hηs) hK₂ hd N hN ηs h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid hG hG2 hΓ hΘc hΘv hΘn hΘU
    hband hKiii nobs X hX Ac hspan hk
  refine ⟨Cs, fun A0 => ?_⟩
  intro Ps Dm ξ uh eh hmax hs
  refine expand_transfer_norm0_55j hH hU hUc hx₀ hd N hN h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid
    hηs hE₂ hF₂ hU₂ hUc₂ hx₀₂ hK₂ hG hG2 hΓ A hG0 hG20 B Cs _ (fun n ω => uh n (regShift N X ξ ω))
    ((hC A0).2 _ (fun n ω => eh n (regShift N X ξ ω)) ?_).1 ?_
  · intro n ω
    obtain ⟨h1, h2, h3⟩ := hmax n (regShift N X ξ ω)
    refine ⟨h1, h2, fun u hu η hη => ?_⟩
    have := h3 u hu η hη
    exact (lpr_add_regressors _ X hX Ac hspan hk n u.ofLp η (ω n) ξ).symm.trans_le
      (this.trans_eq (lpr_add_regressors _ X hX Ac hspan hk n
        (uh n (regShift N X ξ ω)).ofLp (eh n (regShift N X ξ ω)) (ω n) ξ))
  · intro n ω ω' hω
    exact hs n _ _ (by simp only [regShift, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, hω]; rfl)

end MLEJets.Bridge.GlobalMLER55j
