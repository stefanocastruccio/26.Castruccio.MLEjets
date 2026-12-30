import MLEJets.Bridge.GridMaternNuisBand
import MLEJets.Bridge.GridPaperFUnified
/-!
# Assumption H for the Matérn range on the paper box (towards clause 4 of `thm:grid` with a nuisance)

`nassHS`/`nassHSU` (Assumption H, `ass:H`, with the range `a = e₀` as the nuisance, `H = B̄(c,ρ)`, `H' = B(c,ρ')`,
`γ' = 2`, `d ≤ 3`) are stated on `U = nU β₀ = ℝ × (β₀-1, β₀+1)`. Here on the paper box `Θ' = nBox τl τu βl βu`
(`ass:K`, `source/part3.tex` l. 689), the `U` that `thm:globalmle`/`thm:jointbeta` use:

* `nassHS_box`, **`nassHSU_box`**: Assumption H (with the uniform F(ii), F(iii)-gradient bounds of `AssHSU`) on
  `nBox`, `C_N = (|βl|+|βu|+1)·2(1 + 1/(c₀-ρ'))`.

No `sorry`, no `axiom`.
-/

noncomputable section

open Real MeasureTheory Filter Topology Set GaussianLean GaussianLean.Skeleton
open MLEJets.Partials19b

namespace MLEJets.Bridge.MaternNuisD3

open MLEJets.Bridge

set_option linter.unusedSectionVars false

variable {d : ℕ}

/-- **Assumption H for the Matérn range on the paper box** (`nassHS` with `U = nBox`). -/
theorem nassHS_box (hd3 : d ≤ 3) {τ₀ β₀ τl τu βl βu : ℝ} (hβ : (d : ℝ) < 2 * β₀) {c η0 : P3Vec 1} {ρ ρ' : ℝ} (hρ : ρ < ρ')
    (hc : ρ' < c.ofLp 0) (hη0 : η0 ∈ Metric.closedBall c ρ) :
    AssHS (nL (d := d)) (nX0 τ₀ β₀) (nBox τl τu βl βu) γ0 (Metric.closedBall c ρ) (Metric.ball c ρ') η0 2
      ((|βl| + |βu| + 1) * (2 * (1 + 1 / (c.ofLp 0 - ρ')))) dηL dηpd := by
  set a' := c.ofLp 0 - ρ'
  have ha' : 0 < a' := by simp only [a']; linarith
  have hlo : ∀ e ∈ Metric.ball c ρ', a' < e.ofLp 0 := fun e he => by
    have h1 := MaternGrid.abs_coord_sub_le e c
    rw [Metric.mem_ball, dist_eq_norm] at he
    have := (abs_lt.1 (h1.trans_lt he)).1
    simp only [a']; linarith
  have hsub : Metric.closedBall c ρ ⊆ Metric.ball c ρ' := Metric.closedBall_subset_ball hρ
  have hpos : ∀ e ∈ Metric.ball c ρ', 0 < e.ofLp 0 := fun e he => ha'.trans (hlo e he)
  set K := 2 * (1 + 1 / a')
  have hK0 : 0 < K := mul_pos two_pos (add_pos one_pos (one_div_pos.2 ha'))
  have hinv : ∀ e ∈ Metric.ball c ρ', ∀ ω : Fin d → ℝ, (e.ofLp 0 + nsq ω)⁻¹ ≤ K * Partials19b.wEnv 2 ω := fun e he ω =>
    (inv_anti₀ (by linarith [nsq_nonneg ω]) (by linarith [hlo e he])).trans (inv_le_wEnv_two ha' ω)
  have hB : (0 : ℝ) ≤ |βl| + |βu| + 1 := by positivity
  refine
    { isOpen := Metric.isOpen_ball
      convex := convex_ball _ _
      H_compact := isCompact_closedBall _ _
      H_sub := hsub
      η0_mem := hη0
      γ'_gt := by
        have : (d : ℝ) ≤ 3 := by exact_mod_cast hd3
        linarith
      CN_nonneg := by positivity
      C2 := fun ω => ?_
      hasDeriv_L := fun x _ e he ω => hasFDerivAt_aux x.1 x.2.2 ω (hpos e he)
      hasDeriv_pd := fun x _ e he v ω => by
        simp_rw [pd_nL]; exact hasFDerivAt_aux v.1 v.2.2 ω (hpos e he)
      bd_L := fun x hx e he ω => ?_
      bd_tau := fun x _ e he ω => ?_
      bd_th := fun x _ e he j => j.elim0
      bd_be := fun x _ e he ω => ?_
      E := fun e he => nassE_on (hpos e (hsub he)) hβ _
      F := fun e he => nassF_on (hpos e (hsub he)) τ₀ β₀ _
      logScale := fun e _ x ω => nL_logScale e x ω }
  · have h1 : ContDiff ℝ 2 (fun z : Jet 0 × P3Vec 1 => proj0 z.2 + nsq ω) :=
      (proj0.contDiff.comp contDiff_snd).add contDiff_const
    have hp : ∀ z ∈ nBox τl τu βl βu ×ˢ Metric.ball c ρ', proj0 z.2 + nsq ω ≠ 0 := fun z hz => by
      show z.2.ofLp 0 + nsq ω ≠ 0; linarith [nsq_nonneg ω, hpos z.2 hz.2]
    exact (contDiff_fst.fst.contDiffOn.sub (contDiff_fst.snd.snd.contDiffOn.mul (h1.contDiffOn.log hp)))
  · refine (norm_smul_proj0_le _).trans ?_
    have hp : 0 < e.ofLp 0 + nsq ω := by linarith [nsq_nonneg ω, hpos e he]
    rw [abs_mul, abs_neg, abs_of_pos (inv_pos.2 hp), mul_assoc]
    exact mul_le_mul ((nBox_b hx).trans (le_add_of_nonneg_right zero_le_one)) (hinv e he ω) (inv_nonneg.2 hp.le) hB
  · refine (norm_smul_proj0_le _).trans ?_
    simp [eTau]; exact mul_nonneg (mul_nonneg hB hK0.le) (Partials19b.wEnv_nonneg 2 ω)
  · refine (norm_smul_proj0_le _).trans ?_
    have hp : 0 < e.ofLp 0 + nsq ω := by linarith [nsq_nonneg ω, hpos e he]
    simp only [eBe]
    rw [abs_mul, abs_neg, abs_one, one_mul, abs_of_pos (inv_pos.2 hp), mul_assoc]
    have := hinv e he ω
    have : 0 ≤ K * Partials19b.wEnv 2 ω := mul_nonneg hK0.le (Partials19b.wEnv_nonneg 2 ω)
    have := abs_nonneg βl
    have := abs_nonneg βu
    nlinarith

/-- **Assumption H (uniform form `AssHSU`) for the Matérn range on the paper box**. -/
theorem nassHSU_box (hd3 : d ≤ 3) {τ₀ β₀ τl τu βl βu : ℝ} (hβ : (d : ℝ) < 2 * β₀) {c η0 : P3Vec 1} {ρ ρ' : ℝ}
    (hρ : ρ < ρ') (hc : ρ' < c.ofLp 0) (hη0 : η0 ∈ Metric.closedBall c ρ) :
    AssHSU (nL (d := d)) (nX0 τ₀ β₀) (nBox τl τu βl βu) γ0 (Metric.closedBall c ρ) (Metric.ball c ρ') η0 2
      ((|βl| + |βu| + 1) * (2 * (1 + 1 / (c.ofLp 0 - ρ')))) dηL dηpd where
  toAssHS := nassHS_box hd3 hβ hρ hc hη0
  second_unif := ⟨0, fun e _ x _ ω => ⟨fun j => j.elim0, fun j => j.elim0, by rw [pd2_nL, abs_zero]⟩⟩
  grad_unif := (nassHSU (τ₀ := τ₀) hd3 hβ hρ hc hη0).grad_unif

end MLEJets.Bridge.MaternNuisD3
