import MLEJets.Bridge.P1CorVerifyAPaper
import MLEJets.Bridge.P1CorVerifyAMultiWitness
import MLEJets.Bridge.P1MainWitness

/-!
# `cor_verify_a_paper` is not vacuous: `τ` and two boundary coordinates, direction-dependent `σ`, `d = 4`

The family `mLocal` of `P1CorVerifyAMultiWitness` (`log f_{ϑ,η} = τ + θ₁v + θ₂u + ηw₃ − 5log(1+|ω|)`,
`σ₁ ≡ 1/2`, `σ₂(y) = y₁²`, `𝒜 ≻ 0`) on the box `Θ = [−1/2, 1/2]³`, the cube design of `[0,1]⁴`, `H = B̄(0,1/4)`:
every hypothesis of `cor_verify_a_paper` is discharged, including the scale structure `f = e^τg_θ` (`m_fac`) and
the gradient bound of `ass:L`(i) for `|ω| ≥ 1` (`mℓ0_hasFDerivAt`, `mℓ0_grad`).

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Set Real Matrix GaussianLean GaussianLean.Skeleton.LK Metric

local notation "E4" => EuclideanSpace ℝ (Fin 4)

/-- The box `[−1/2, 1/2]³`: lower corner. -/
noncomputable def mlo : Fin 3 → ℝ := fun _ => -1 / 2
/-- The box `[−1/2, 1/2]³`: upper corner. -/
noncomputable def mhi : Fin 3 → ℝ := fun _ => 1 / 2

lemma m_box : ∀ a, mlo a < mLocal.θ0 a ∧ mLocal.θ0 a < mhi a := fun a => by
  show (-1 / 2 : ℝ) < (0 : Fin 3 → ℝ) a ∧ (0 : Fin 3 → ℝ) a < 1 / 2
  norm_num

lemma m_boxU : Icc mlo mhi ⊆ mLocal.U := by
  intro ϑ hϑ
  show ϑ ∈ ball (0 : Fin 3 → ℝ) 1
  rw [mem_ball_zero_iff]
  refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)).2 fun a => ?_) (by norm_num)
  rw [Real.norm_eq_abs, abs_le]
  have h1 := hϑ.1 a
  have h2 := hϑ.2 a
  simp only [mlo, mhi] at h1 h2
  constructor <;> linarith

lemma mℓ0_eq : mLocal.ℓ mLocal.θ0 mLocal.η0 = fun ω : E4 => -5 * Real.log (1 + ‖ω‖) := by
  funext ω
  show mℓ 0 0 ω = _
  simp [mℓ]

lemma mℓ0_hasFDerivAt {ω : E4} (hω : ω ≠ 0) :
    HasFDerivAt (fun ω : E4 => -5 * Real.log (1 + ‖ω‖))
      ((-5 * (1 / (1 + ‖ω‖))) • fderiv ℝ (fun ω : E4 => ‖ω‖) ω) ω := by
  have hn : HasFDerivAt (fun ω : E4 => ‖ω‖) (fderiv ℝ (fun ω : E4 => ‖ω‖) ω) ω :=
    (differentiableAt_id.norm ℝ hω).hasFDerivAt
  have hpos : (1 : ℝ) + ‖ω‖ ≠ 0 := by positivity
  have hh : HasDerivAt (fun t : ℝ => -5 * Real.log (1 + t)) (-5 * (1 / (1 + ‖ω‖))) ‖ω‖ := by
    have h1 : HasDerivAt (fun t : ℝ => 1 + t) 1 ‖ω‖ := (hasDerivAt_id ‖ω‖).const_add 1
    have h2 := (h1.log hpos).const_mul (-5)
    convert h2 using 1
  exact hh.comp_hasFDerivAt (f := fun ω : E4 => ‖ω‖) ω hn

lemma mℓ0_diff : ∀ ω : E4, 1 ≤ ‖ω‖ → DifferentiableAt ℝ (mLocal.ℓ mLocal.θ0 mLocal.η0) ω := fun ω hω => by
  rw [mℓ0_eq]
  exact (mℓ0_hasFDerivAt (norm_pos_iff.1 (by linarith))).differentiableAt

lemma mℓ0_grad : ∀ ω : E4, 1 ≤ ‖ω‖ → ‖fderiv ℝ (mLocal.ℓ mLocal.θ0 mLocal.η0) ω‖ ≤ 5 / (1 + ‖ω‖) :=
  fun ω hω => by
  rw [mℓ0_eq, (mℓ0_hasFDerivAt (norm_pos_iff.1 (by linarith))).fderiv, norm_smul]
  have hL : ‖fderiv ℝ (fun ω : E4 => ‖ω‖) ω‖ ≤ 1 := by
    simpa using norm_fderiv_le_of_lipschitz ℝ (lipschitzWith_one_norm (E := E4)) (x₀ := ω)
  have hpos : (0 : ℝ) < 1 + ‖ω‖ := by positivity
  have hneg : (-5 * (1 / (1 + ‖ω‖)) : ℝ) < 0 := by
    have : 0 < 1 / (1 + ‖ω‖) := by positivity
    linarith
  have e : ‖(-5 * (1 / (1 + ‖ω‖)) : ℝ)‖ = 5 / (1 + ‖ω‖) := by
    rw [Real.norm_eq_abs, abs_of_neg hneg]
    ring
  rw [e]
  calc 5 / (1 + ‖ω‖) * ‖fderiv ℝ (fun ω : E4 => ‖ω‖) ω‖ ≤ 5 / (1 + ‖ω‖) * 1 :=
        mul_le_mul_of_nonneg_left hL (by positivity)
    _ = 5 / (1 + ‖ω‖) := mul_one _

/-- `log g_θ(ω) = θ₁v(ω) + θ₂u(ω) − 5log(1+|ω|)`. -/
noncomputable def mG (t : Fin 2 → ℝ) (ω : E4) : ℝ := t 0 * vB ω + t 1 * uB ω - 5 * Real.log (1 + ‖ω‖)

lemma m_fac : ∀ ϑ ∈ Icc mlo mhi, ∀ ω, mLocal.ℓ ϑ mLocal.η0 ω = ϑ 0 + mG (Fin.tail ϑ) ω := by
  intro ϑ _ ω
  show mℓ ϑ 0 ω = _
  simp only [mℓ, mG, Fin.tail]
  simp
  ring

/-- **`cor_verify_a_paper` is not vacuous**: all its hypotheses hold for `mLocal` (`τ` and two boundary
coordinates, direction-dependent `σ₂`), the box `[−1/2,1/2]³`, the cube design of `[0,1]⁴` and `H = B̄(0,1/4)`;
the statement is the conclusion of `cor_verify_a_paper` there (`I_ττ = n/2`, `ΔₙIₙΔₙ → Γ`, `ass:info`,
`ass:ident`, `thm:main1`(b)). -/
theorem cor_verify_a_paper_witness :
    type_of% (mLocal.cor_verify_a_paper (R := 1 / 2) (by norm_num) (by norm_num)
      (Part1Lower.cubePt_injective (d := 4) (by norm_num)) (Dset := Part1Lower.unitCube 4) m_box m_boxU
      mLocal_scoreC2 Part1Lower.unitCube_bounded
      (Part1Lower.unitCube_convex.addHaar_frontier volume) (by rw [Part1Lower.unitCube_volume]; norm_num)
      (fun n j => Part1Lower.cubePt_mem j) (Part1Lower.assDesign_cube (by norm_num))
      (fun ω => by rw [mLocal_sc]; simp) rfl
      (fun j => (show mLocal.γ j.succ = 2 by fin_cases j <;> rfl).trans (by norm_num))
      (fun j => by rw [mLocal_scj]; fin_cases j; exacts [vB_differentiable, uB_differentiable]) (Cg := 20)
      (fun j ω => by
        rw [mLocal_scj]
        fin_cases j
        · exact (vB_grad ω).trans (by
            have : 0 ≤ GaussianLean.R1.wP (((4 : ℕ) : ℝ) / 2 + 1) ω := by
              show 0 ≤ (1 + ‖ω‖) ^ _; positivity
            linarith)
        · exact uB_grad ω)
      (by norm_num : (0 : ℝ) ≤ 5) mℓ0_diff mℓ0_grad
      (σ := mσ) (M := 1) (fun j => (mσ_cont j).measurable) mσ_bound
      (fun η hη => by
        obtain ⟨R1, h1⟩ := vB_lim2 η hη
        obtain ⟨R2, h2⟩ := uB_lim2 η hη
        refine ⟨max R1 R2, fun j ω hω => ?_⟩
        have hs := congrFun (mLocal_scj j) ω
        rw [hs, rpow_four_half]
        fin_cases j
        · have := h1 ω ((le_max_left _ _).trans hω)
          simpa [mσ, Part1Lower.dirN] using this
        · exact h2 ω ((le_max_right _ _).trans hω))
      mσ_gram_posDef mG m_fac (H := bH) (closedBall_subset_ball (by norm_num))
      (closedBall_subset_ball (by norm_num)) (isCompact_closedBall _ _)
      (convex_closedBall _ _) (mem_closedBall_self (by norm_num))
      (Set.Nonempty.intrinsicInterior (convex_closedBall _ _) ⟨0, mem_closedBall_self (by norm_num)⟩)
      (ηs := 0) (mem_closedBall_self (by norm_num))) :=
  mLocal.cor_verify_a_paper (R := 1 / 2) (by norm_num) (by norm_num)
      (Part1Lower.cubePt_injective (d := 4) (by norm_num)) (Dset := Part1Lower.unitCube 4) m_box m_boxU
      mLocal_scoreC2 Part1Lower.unitCube_bounded
      (Part1Lower.unitCube_convex.addHaar_frontier volume) (by rw [Part1Lower.unitCube_volume]; norm_num)
      (fun n j => Part1Lower.cubePt_mem j) (Part1Lower.assDesign_cube (by norm_num))
      (fun ω => by rw [mLocal_sc]; simp) rfl
      (fun j => (show mLocal.γ j.succ = 2 by fin_cases j <;> rfl).trans (by norm_num))
      (fun j => by rw [mLocal_scj]; fin_cases j; exacts [vB_differentiable, uB_differentiable]) (Cg := 20)
      (fun j ω => by
        rw [mLocal_scj]
        fin_cases j
        · exact (vB_grad ω).trans (by
            have : 0 ≤ GaussianLean.R1.wP (((4 : ℕ) : ℝ) / 2 + 1) ω := by
              show 0 ≤ (1 + ‖ω‖) ^ _; positivity
            linarith)
        · exact uB_grad ω)
      (by norm_num : (0 : ℝ) ≤ 5) mℓ0_diff mℓ0_grad
      (σ := mσ) (M := 1) (fun j => (mσ_cont j).measurable) mσ_bound
      (fun η hη => by
        obtain ⟨R1, h1⟩ := vB_lim2 η hη
        obtain ⟨R2, h2⟩ := uB_lim2 η hη
        refine ⟨max R1 R2, fun j ω hω => ?_⟩
        have hs := congrFun (mLocal_scj j) ω
        rw [hs, rpow_four_half]
        fin_cases j
        · have := h1 ω ((le_max_left _ _).trans hω)
          simpa [mσ, Part1Lower.dirN] using this
        · exact h2 ω ((le_max_right _ _).trans hω))
      mσ_gram_posDef mG m_fac (H := bH) (closedBall_subset_ball (by norm_num))
      (closedBall_subset_ball (by norm_num)) (isCompact_closedBall _ _)
      (convex_closedBall _ _) (mem_closedBall_self (by norm_num))
      (Set.Nonempty.intrinsicInterior (convex_closedBall _ _) ⟨0, mem_closedBall_self (by norm_num)⟩)
      (ηs := 0) (mem_closedBall_self (by norm_num))

/-! ### The "`τ` only" case: `instLocal1` in `d = 2` -/

/-- The interval `[−1/2, 1/2]` (as a box in `ℝ¹`): lower corner. -/
noncomputable def tlo : Fin 1 → ℝ := fun _ => -1 / 2
/-- Upper corner. -/
noncomputable def thi : Fin 1 → ℝ := fun _ => 1 / 2

/-- The `τ`-only witness family in `d = 2`: `log f_{τ,η} = τ + ηw₂ − 3log(1+|ω|)`. -/
noncomputable abbrev tLocal : P1ScoreLocal' 1 ℝ 2 :=
  instLocal1 3 2 (by norm_num) (by norm_num)

lemma t_box : ∀ a, tlo a < tLocal.θ0 a ∧ tLocal.θ0 a < thi a := fun a => by
  show (-1 / 2 : ℝ) < (0 : Fin 1 → ℝ) a ∧ (0 : Fin 1 → ℝ) a < 1 / 2
  norm_num

lemma t_boxU : Icc tlo thi ⊆ tLocal.U := by
  intro ϑ hϑ
  show ϑ ∈ ball (0 : Fin 1 → ℝ) 1
  rw [mem_ball_zero_iff]
  refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)).2 fun a => ?_) (by norm_num)
  rw [Real.norm_eq_abs, abs_le]
  have h1 := hϑ.1 a
  have h2 := hϑ.2 a
  simp only [tlo, thi] at h1 h2
  constructor <;> linarith

lemma t_fac : ∀ θ ∈ Icc tlo thi, ∀ ω : EuclideanSpace ℝ (Fin 2),
    tLocal.ℓ θ tLocal.η0 ω = θ 0 + (-3 * Real.log (1 + ‖ω‖)) := by
  intro θ _ ω
  show instℓ1 3 2 θ 0 ω = _
  simp only [instℓ1]
  ring

/-- **`cor_verify_a_tau_only` is not vacuous**: all its hypotheses hold for the scale family `tLocal` on the
cube design of `[0,1]²` (no `ass:design` used), `Θ = [−1/2, 1/2]`, `H = B̄(0,1/4)`. -/
theorem cor_verify_a_tau_only_witness :
    type_of% (tLocal.cor_verify_a_tau_only (R := 1 / 2) (by norm_num)
      (Part1Lower.cubePt_injective (d := 2) (by norm_num)) (Dset := Part1Lower.unitCube 2) t_box t_boxU
      (instLocal1_scoreC2 3 2 (by norm_num) (by norm_num)) Part1Lower.unitCube_bounded
      (fun n j => Part1Lower.cubePt_mem j) (fun ω => by simp [tLocal, instLocal1, P1ScoreFamily.toLocal', instFamily1])
      rfl _ t_fac (H := bH) (closedBall_subset_ball (by norm_num))
      (closedBall_subset_ball (by norm_num)) (isCompact_closedBall _ _)
      (convex_closedBall _ _) (mem_closedBall_self (by norm_num))
      (Set.Nonempty.intrinsicInterior (convex_closedBall _ _) ⟨0, mem_closedBall_self (by norm_num)⟩)
      (ηs := 0) (mem_closedBall_self (by norm_num))) :=
  tLocal.cor_verify_a_tau_only (R := 1 / 2) (by norm_num)
      (Part1Lower.cubePt_injective (d := 2) (by norm_num)) (Dset := Part1Lower.unitCube 2) t_box t_boxU
      (instLocal1_scoreC2 3 2 (by norm_num) (by norm_num)) Part1Lower.unitCube_bounded
      (fun n j => Part1Lower.cubePt_mem j) (fun ω => by simp [tLocal, instLocal1, P1ScoreFamily.toLocal', instFamily1])
      rfl _ t_fac (H := bH) (closedBall_subset_ball (by norm_num))
      (closedBall_subset_ball (by norm_num)) (isCompact_closedBall _ _)
      (convex_closedBall _ _) (mem_closedBall_self (by norm_num))
      (Set.Nonempty.intrinsicInterior (convex_closedBall _ _) ⟨0, mem_closedBall_self (by norm_num)⟩)
      (ηs := 0) (mem_closedBall_self (by norm_num))

end MLEJets.Bridge
