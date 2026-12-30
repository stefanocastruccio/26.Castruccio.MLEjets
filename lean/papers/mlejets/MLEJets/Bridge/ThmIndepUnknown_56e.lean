import MLEJets.Bridge.GridFieldLaw_56e
import MLEJets.Bridge.P3CentNuisPaper
import MLEJets.Bridge.GridCentNuisEtaFieldU_51j

/-!
# `thm:indep` (asymptotic independence and the limit experiment), unknown smoothness

Centred coordinates, Assumption H with Assumptions E-G. See `ThmIndepPaper_56e.lean` for the row.
**`thm_indep_unknown_56e`**.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace MLEJets.Bridge

open Real MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton
open GaussianLean.TaperGrid GaussianLean.Poisson MLEJets.FarGrid MLEJets.Partials19b
open scoped Matrix.Norms.L2Operator

variable {p r d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

variable {L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    {H H' : Set (P3Vec r)} {η0 : P3Vec r} {γ' CN : ℝ}
    {dηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {dηpd : P3Vec r → Jet p → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}

/-- `|log f_{ϑ₀,η} - log f_{ϑ₀,η₀}| ≤ C_N‖η-η₀‖ w_{γ'}` (Assumption H(i), integrated along `[η₀,η] ⊆ H'`). -/
lemma logS_sub_le_56e (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd) (hx₀ : x₀ ∈ U) {η : P3Vec r} (hη : η ∈ H)
    (ω : E) : |L η x₀ (WithLp.ofLp ω) - L η0 x₀ (WithLp.ofLp ω)| ≤ CN * ‖η - η0‖ * (1 + ‖ω‖) ^ (-γ') := by
  have h := hH.convex.norm_image_sub_le_of_norm_hasFDerivWithin_le (f := fun e' => L e' x₀ (WithLp.ofLp ω))
    (f' := fun e' => dηL e' x₀ (WithLp.ofLp ω)) (C := CN * Partials19b.wEnv γ' (WithLp.ofLp ω))
    (fun e' he' => (hH.hasDeriv_L x₀ hx₀ e' he' _).hasFDerivWithinAt)
    (fun e' he' => hH.bd_L x₀ hx₀ e' he' _) (hH.H_sub hH.η0_mem) (hH.H_sub hη)
  rw [Real.norm_eq_abs] at h
  have hw : Partials19b.wEnv γ' (WithLp.ofLp ω) = (1 + ‖ω‖) ^ (-γ') := by
    unfold Partials19b.wEnv; rw [Partials19b.eNorm_eq_norm_toLp, WithLp.toLp_ofLp]
  rw [hw] at h
  calc _ ≤ _ := h
    _ = _ := by ring

set_option maxHeartbeats 1000000 in
/-- **`thm:indep`, unknown smoothness** (Assumption H with Assumptions E-G), centred coordinates
`ϑ^c = (τ - 2(β-β₀)log(1/h), θ, β)`. `D`: the grid data model with `Δ_h = diag(Ĩ_h(η₀))^{-1/2}` (`centDelta`);
`centMap x₀ (h n) Δₙ u` is the raw parameter of `ϑ₀^c + Δ_hu`. Conjuncts: the data laws are those of the field with
spectral density `f_{ϑ,η}`, `ϑ^c = ϑ₀^c+Δ_hu` (`∈ U` for small `h`); `ΔₙIₙ(η₀)Δₙ → Γ`; (a), (b), (c) of the theorem
(`FieldIndep_56e`). -/
theorem thm_indep_unknown_56e (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd) (hU : IsOpen U) (hUc : Convex ℝ U)
    (hx₀ : x₀ ∈ U) (hd : 1 ≤ d) (N : ℕ → ℕ) (hN : ∀ n, 0 < N n) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hDint : Dd ⊆ closure (interior Dd))
    (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    (hG : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (h n) 0, centEnv γ (h n) a ω ^ 2 ≤
      C * ((volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
        ∫ ω in gridCube (d := d) (h n) 0, centSym (L η0) x₀ (h n) a ω * centSym (L η0) x₀ (h n) a ω))
    {Γ : Matrix (Fin (p + 2)) (Fin (p + 2)) ℝ}
    (hG2 : Tendsto (fun n => P3norm (fun a => centDelta Dd (L η0) x₀ h n a)
      (p3JmatS h (fun n a => centSym (L η0) x₀ (h n) a) ((volume (closure Dd)).toReal / (2 * π) ^ d) n)) atTop (𝓝 Γ))
    (hΓ : Γ.PosDef) :
    let D := (centNuisCov hH hU hUc hx₀ N (centDelta Dd (L η0) x₀ h) none h m
      (centDelta_pos (hH.F η0 hH.η0_mem) hd hh hh1 hDd0 hG) hh hh1 hm).toCovData
    let x : ∀ n, Fin (N n) → E := fun n j => h n • zE (m n j)
    let μ : P3Vec r → Measure E := fun η => specMeas_56e fun ξ => Real.exp (L (cnH H η0 η) x₀ ξ)
    (∀ u : P3Vec (p + 2), ∀ᶠ n in atTop, centMap x₀ (h n) (centDelta Dd (L η0) x₀ h n) u ∈ U ∧ ∀ η ∈ H,
      IsFieldDataLaw_56e (D.law n u η) (x n)
        (fun ξ => Real.exp (L η (centMap x₀ (h n) (centDelta Dd (L η0) x₀ h n) u) ξ))) ∧
    Tendsto (fun n => P3norm (D.Δ n) (Matrix.of fun a b => D.infoU n 0 D.η0 a b / (D.Δ n a * D.Δ n b))) atTop (𝓝 Γ) ∧
    ∃ _ : ∀ η, IsFiniteMeasure (μ η), FieldIndep_56e D μ x Dd H id Γ := by
  intro D x μ
  have hF := hH.F η0 hH.η0_mem
  have hΔpos := centDelta_pos hF hd hh hh1 hDd0 hG
  obtain ⟨CG, hCG⟩ := id hG
  have hcD : 0 < (volume (closure Dd)).toReal / (2 * π) ^ d := div_pos hDd0 (pow_pos (by positivity) _)
  have hES := centEnv_gridEnvSys_of_assF hF hd hh hh1 htend hΔpos hcD (fun n a => rfl) hCG
  have hgrid' : ∀ n j, h n • zE (m n j) ∈ Dd := fun n j => (hgrid n _).2 ⟨j, rfl⟩
  have hΔ0 := centDelta_tendsto_zero (fun n a => (hΔpos n a).le) hES
  have hΔlog := centDelta_log_tendsto_zero hh hh1 (fun n a => (hΔpos n a).le) hES
  set C := centNuisCov hH hU hUc hx₀ N (centDelta Dd (L η0) x₀ h) none h m hΔpos hh hh1 hm with hCdef
  -- the folded densities
  set Sl := centSlice hH hU hUc hx₀ N (centDelta Dd (L η0) x₀ h) none h m hΔpos hh hh1 hm with hSl
  have hdens : ∀ (n : ℕ) (v : P3Vec (p + 2)) (η : P3Vec r), v ∈ cmTheta d x₀ U (h n) →
      SpecDens_56e (fun ξ => Real.exp (L (cnH H η0 η) (cent x₀.2.2 (h n) v) ξ)) := fun n v η hv =>
    ⟨fun ξ => (Real.exp_pos _).le, (Sl η).fθ_meas n v hv, (Sl η).s n, (Sl η).s_gt n, (Sl η).B n, (Sl η).hi n v hv⟩
  have hFu : ∀ (n : ℕ) (u : P3Vec (p + 2)) (η : P3Vec r), (Sl η).pt n u ∈ cmTheta d x₀ U (h n) →
      ∀ ω ∈ (Ch (h n) : Set E), C.F n u η ω = foldSum (h n)
        (fun ξ => Real.exp (L (cnH H η0 η) (cent x₀.2.2 (h n) ((Sl η).pt n u)) ξ)) (WithLp.ofLp ω) := by
    intro n u η hu ω _
    have e : (Sl η).ptS n u = (Sl η).pt n u := ite_eq_left hu
    show foldE (h n) ((Sl η).fθ n ((Sl η).ptS n u)) ω = _
    rw [e]; rfl
  have hx : ∀ n i, ∃ k : Fin d → ℤ, C.x n i = C.h n • GaussianLean.Poisson.zE k := fun n i => ⟨m n i, rfl⟩
  have hp0 : ∀ n η, (Sl η).pt n 0 = ofJet x₀ := by
    intro n η
    show ofJet x₀ + WithLp.toLp 2 (fun b => centDelta Dd (L η0) x₀ h n b * (0 : P3Vec (p + 2)) b) = _
    ext b; simp
  have hm0 : ∀ n, ofJet x₀ ∈ cmTheta d x₀ U (h n) := fun n => (Sl η0).mem0 n
  have hd0 : ∀ η, SpecDens_56e (fun ξ => Real.exp (L (cnH H η0 η) x₀ ξ)) := fun η => by
    have := hdens 0 (ofJet x₀) η (hm0 0)
    simpa only [cent_ofJet] using this
  have hfin : ∀ η, IsFiniteMeasure (μ η) := fun η => (hd0 η).isFiniteMeasure
  have hcov : ∀ n η i j, D.Sig n 0 η i j = spectralCov (μ η) (x n i - x n j) := by
    intro n η i j
    refine sig_eq_spectralCov_56e C (hh n) (hd0 η) (fun ω hω => ?_) (hx n) i j
    have h1 := hFu n 0 η (by rw [hp0]; exact hm0 n) ω hω
    rw [hp0, cent_ofJet] at h1
    exact h1
  refine ⟨fun u => ?_, ?_, hfin, ?_⟩
  · have hball := centModel_ball_sub (hH.E _ (cnH_mem hH.η0_mem η0)) (hH.F _ (cnH_mem hH.η0_mem η0)) hU hUc hx₀
      (hH.logScale _ (cnH_mem hH.η0_mem η0)) N η0 (centDelta Dd (L η0) x₀ h) none h m hΔpos hh hh1 hm hΔ0 hΔlog
      ‖WithLp.ofLp u‖
    filter_upwards [hball] with n hn
    have hu : (Sl η0).pt n u ∈ cmTheta d x₀ U (h n) := (hn (mem_closedBall_zero_iff.2 le_rfl)).1
    refine ⟨hu.1.1, fun η hη => ?_⟩
    have h1 := law_eq_field_56e C (hh n) (hdens n _ η hu) (hFu n u η hu) (hx n)
    rw [cnH_of_mem hη] at h1
    exact h1
  all_goals
    obtain ⟨hΓ0, -, -, -, -, hcondH⟩ := centNuisS_ingredients hH hU hUc hx₀ hd N none h m hh hh1 hm htend hDm hDd hDd0
      hDf hgrid hH.η0_mem hG hG2 hΓ (P3Atoms.triv (p + 2) r N)
  · exact hΓ0
  · obtain ⟨hg, hcond⟩ := centNuis_conds hH hU hUc hx₀ N (centDelta Dd (L η0) x₀ h) none h m hΔpos hh hh1 hm hDd hDd0
      hgrid' hES (P3Atoms.triv (p + 2) r N)
    have hDD : FieldDesignDense Dd x := fieldDesignDense_grid_gen h m hN hh hDint htend hgrid
    have hequiv : ∀ η ∈ H, AsymptoticStats.FieldEquiv (μ D.η0) Dd (gaussianField (μ η)) := by
      intro η hη
      obtain ⟨c, C, hc, hC, hb⟩ := cnFieldDens_bounds hH η0
      obtain ⟨c', C', hc', hC', hb'⟩ := cnFieldDens_bounds hH η
      refine fieldEquiv_of_log_56e (hd0 η0) (hd0 η) (s := 2 * x₀.2.2) (γ' := γ') (K := CN * ‖η - η0‖) (C := C)
        (C' := C') hc hc' ?_ ?_ (mul_nonneg hH.CN_nonneg (norm_nonneg _)) (fun ω => (hb ω).1) (fun ω => (hb ω).2)
        (fun ω => (hb' ω).1) (fun ω => (hb' ω).2) (fun ω => ?_) hDd
      · have := (hH.E η0 hH.η0_mem).decay; have := Nat.cast_nonneg (α := ℝ) d; linarith
      · have := hH.γ'_gt; linarith
      · rw [Real.log_exp, Real.log_exp, cnH_of_mem hη, cnH_of_mem hH.η0_mem]
        exact logS_sub_le_56e hH hx₀ hη ω
    exact fieldIndep_of_lan_56e hcov (P3Atoms.triv (p + 2) r N) hDD hH.η0_mem tendsto_id hΓ hequiv hg hΓ0
      (G := fun n η => (D.toModel (P3Atoms.triv (p + 2) r N)).Γn n η) (fun η hη => (hcondH η hη).2.2.1)
      (fun η hη => (hcondH η hη).1) (fun η hη => (hcond η hη).2.2.2.2.1)
      (fun η hη u => (hcond η hη).2.2.2.2.2.1 (fun _ => u) ⟨‖u‖, fun _ => le_rfl⟩)

end MLEJets.Bridge

