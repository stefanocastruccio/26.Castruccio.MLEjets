import MLEJets.Bridge.GridMaternClause4Nuis
import MLEJets.Bridge.GridMaternFarBandNuis
import MLEJets.Bridge.GridKunifEtaNhds_51l

/-!
# `cor:matern`(a), `d ≤ 3`, unknown `ν`: the remaining Matérn hypotheses of `thm:grid`

Matérn jet `log f = τ - β log(a + |ω|²)` (`nL`, `a = α²` the nuisance, `β = ν + d/2`, `τ = log(C_νσ²α^{2ν})`),
on the paper box `Θ' = nBox τl τu βl βu` (`d < 2βl`), nuisance set `H = B̄(c,ρ)`, `H' = B(c,ρ')`, `ρ < ρ' < c₀`
(every compact interval `[a₋, a₊] ⊂ (0,∞)` of squared ranges is of this form).

The hypotheses of the paper-level thm:grid theorems that were not yet verified for Matérn:

* **`nd2ηL`, `nassH2S_box`**: thm:jointbeta's second-order nuisance bound `|∂²_a log f| ≤ C₂ w₂` on `Θ' × H'`
  (`∂²_a log f = β (a+|ω|²)⁻²`);
* **`nGlobalBetaGrad_box`**: `ass:globalbeta`'s gradient clause `|∇_ω log f| ≤ C w₁` on `Θ' × H` (from
  `nL_grad_unif`);
* **`ncentAssKi_H`**: `ass:K`(i) for every `f_{·,a}`, `a ∈ H` (from `ncentAssKi_box`);
* `nH_interior`: `H` has nonempty interior (`ρ > 0`); `H` is convex.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option autoImplicit false

open Real MeasureTheory Filter Topology Set GaussianLean GaussianLean.Skeleton
open MLEJets.Partials19b

namespace MLEJets.Bridge.MaternNuisD3

open MLEJets.Bridge

set_option linter.unusedSectionVars false

variable {d : ℕ}

/-- `∂²_a log f = β(a+|ω|²)⁻² da⊗da`. -/
noncomputable def nd2ηL (e : P3Vec 1) (x : Jet 0) (ω : Fin d → ℝ) : P3Vec 1 →L[ℝ] P3Vec 1 →L[ℝ] ℝ :=
  ((x.2.2 * ((e.ofLp 0 + nsq ω) ^ 2)⁻¹) • proj0).smulRight proj0

lemma hasFDerivAt_dηL (x : Jet 0) {e : P3Vec 1} (ω : Fin d → ℝ) (he : 0 < e.ofLp 0) :
    HasFDerivAt (fun e' : P3Vec 1 => dηL e' x ω) (nd2ηL e x ω) e := by
  have hp : proj0 e + nsq ω ≠ 0 := by
    show e.ofLp 0 + nsq ω ≠ 0; linarith [nsq_nonneg ω]
  have h1 : HasFDerivAt (fun e' : P3Vec 1 => proj0 e' + nsq ω) proj0 e :=
    (proj0.hasFDerivAt).add_const _
  have h2 : HasFDerivAt (fun e' : P3Vec 1 => (proj0 e' + nsq ω)⁻¹)
      ((-((proj0 e + nsq ω) ^ 2)⁻¹) • proj0) e := by
    have := (hasDerivAt_inv hp).comp_hasFDerivAt e h1
    exact this
  have h3 : HasFDerivAt (fun e' : P3Vec 1 => -x.2.2 * (proj0 e' + nsq ω)⁻¹)
      ((-x.2.2) • ((-((proj0 e + nsq ω) ^ 2)⁻¹) • proj0)) e := h2.const_mul (-x.2.2)
  have h4 := h3.smul_const proj0
  have heq : ((-x.2.2) • ((-((proj0 e + nsq ω) ^ 2)⁻¹) • proj0)).smulRight proj0 = nd2ηL e x ω := by
    simp only [nd2ηL, smul_smul]
    congr 2
    show -x.2.2 * -((e.ofLp 0 + nsq ω) ^ 2)⁻¹ = x.2.2 * ((e.ofLp 0 + nsq ω) ^ 2)⁻¹
    ring
  rw [heq] at h4
  exact h4

/-- **thm:jointbeta's `AssH2` for the Matérn range on the paper box**: `|∂²_a log f| ≤ C₂ w₂` on `Θ' × H'`. -/
theorem nassH2S_box {τl τu βl βu : ℝ} {c : P3Vec 1} {ρ' : ℝ} (hc : ρ' < c.ofLp 0) :
    AssH2S (nL (d := d)) (nBox τl τu βl βu) (Metric.ball c ρ') 2
      ((|βl| + |βu| + 1) * (2 * (1 + 1 / (c.ofLp 0 - ρ'))) / (c.ofLp 0 - ρ')) dηL nd2ηL := by
  set a' := c.ofLp 0 - ρ'
  have ha' : 0 < a' := by simp only [a']; linarith
  have hlo : ∀ e ∈ Metric.ball c ρ', a' < e.ofLp 0 := fun e he => by
    have h1 := MaternGrid.abs_coord_sub_le e c
    rw [Metric.mem_ball, dist_eq_norm] at he
    have := (abs_lt.1 (h1.trans_lt he)).1
    simp only [a']; linarith
  have hpos : ∀ e ∈ Metric.ball c ρ', 0 < e.ofLp 0 := fun e he => ha'.trans (hlo e he)
  set K := 2 * (1 + 1 / a')
  have hK0 : 0 < K := mul_pos two_pos (add_pos one_pos (one_div_pos.2 ha'))
  have hinv : ∀ e ∈ Metric.ball c ρ', ∀ ω : Fin d → ℝ, (e.ofLp 0 + nsq ω)⁻¹ ≤ K * Partials19b.wEnv 2 ω :=
    fun e he ω =>
    (inv_anti₀ (by linarith [nsq_nonneg ω]) (by linarith [hlo e he])).trans (inv_le_wEnv_two ha' ω)
  have hB : (0 : ℝ) ≤ |βl| + |βu| + 1 := by positivity
  refine ⟨fun x _ e he ω => hasFDerivAt_dηL x ω (hpos e he), by positivity, fun x hx e he ω => ?_⟩
  have hp : 0 < e.ofLp 0 + nsq ω := by linarith [nsq_nonneg ω, hpos e he]
  have hpa : a' ≤ e.ofLp 0 + nsq ω := by linarith [nsq_nonneg ω, hlo e he]
  have hnp : ‖proj0‖ ≤ 1 := MaternGrid.MaternParams.norm_proj_le
  have hw := Partials19b.wEnv_nonneg 2 ω
  calc ‖nd2ηL e x ω‖ ≤ ‖(x.2.2 * ((e.ofLp 0 + nsq ω) ^ 2)⁻¹) • proj0‖ * ‖proj0‖ := by
        simp only [nd2ηL]; rw [ContinuousLinearMap.norm_smulRight_apply]
    _ ≤ |x.2.2 * ((e.ofLp 0 + nsq ω) ^ 2)⁻¹| * 1 := by
        refine mul_le_mul (norm_smul_proj0_le _) hnp (norm_nonneg _) (abs_nonneg _)
    _ = |x.2.2| * (e.ofLp 0 + nsq ω)⁻¹ * (e.ofLp 0 + nsq ω)⁻¹ := by
        rw [mul_one, abs_mul, abs_of_pos (inv_pos.2 (pow_pos hp 2)), pow_two, mul_inv]; ring
    _ ≤ (|βl| + |βu| + 1) * (K * Partials19b.wEnv 2 ω) * a'⁻¹ := by
        have hb : |x.2.2| ≤ |βl| + |βu| + 1 := (nBox_b hx).trans (le_add_of_nonneg_right zero_le_one)
        refine mul_le_mul (mul_le_mul hb (hinv e he ω) (inv_nonneg.2 hp.le) hB) (inv_anti₀ ha' hpa)
          (inv_nonneg.2 hp.le) (mul_nonneg hB (mul_nonneg hK0.le hw))
    _ = (|βl| + |βu| + 1) * K / a' * Partials19b.wEnv 2 ω := by field_simp

/-- **`ass:globalbeta`'s gradient clause for Matérn on `Θ' × H`**: `|∇_ω log f_{ϑ,a}| ≤ C w₁` with one `C`. -/
theorem nGlobalBetaGrad_box {τl τu βl βu : ℝ} {c : P3Vec 1} {ρ ρ' : ℝ} (hρ : ρ < ρ') (hc : ρ' < c.ofLp 0) :
    AssGlobalBetaGradLog (nL (d := d)) (nBox τl τu βl βu) (Metric.closedBall c ρ) := by
  have ham : 0 < c.ofLp 0 - ρ := by linarith
  obtain ⟨C, -, hC⟩ := nL_grad_unif (d := d) (τl := τl) (τu := τu) (βl := βl) (βu := βu) ham
  refine ⟨C, fun e he x hx ω => hC e ?_ x hx ω⟩
  have h1 := MaternGrid.abs_coord_sub_le e c
  rw [Metric.mem_closedBall, dist_eq_norm] at he
  have := (abs_le.1 (h1.trans he)).1
  linarith

/-- **`ass:K`(i) for every `f_{·,a}`, `a ∈ H`**. -/
theorem ncentAssKi_H {τl τu βl βu : ℝ} (hβl : (d : ℝ) < 2 * βl) {c : P3Vec 1} {ρ ρ' : ℝ} (hρ : ρ < ρ')
    (hc : ρ' < c.ofLp 0) :
    ∀ e ∈ Metric.closedBall c ρ, centAssKi (nL (d := d) e) (nBox τl τu βl βu) γ0 :=
  fun e he => ncentAssKi_box (pos_of_mem_H hρ hc he) hβl

lemma nH_interior {c : P3Vec 1} {ρ : ℝ} (hρ0 : 0 < ρ) : (interior (Metric.closedBall c ρ)).Nonempty :=
  ⟨c, by rw [mem_interior_iff_mem_nhds]; exact Metric.closedBall_mem_nhds c hρ0⟩

end MLEJets.Bridge.MaternNuisD3
