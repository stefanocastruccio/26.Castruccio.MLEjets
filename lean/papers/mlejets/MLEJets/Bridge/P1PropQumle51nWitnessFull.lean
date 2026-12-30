import MLEJets.Bridge.P1PropQumle51nR0
import MLEJets.Bridge.P1PropQumle51nWitness
import MLEJets.Bridge.P1CorVerifyDQumleWitnessIV
import MLEJets.Bridge.P1CorVerifyDQumleWitnessGrad51k

/-!
# `prop:qumle` with unknown smoothness is not vacuous: the full statement on the witness

Every hypothesis of `prop_qumle_paper_51n_r0` (hence of `prop_qumle_paper_51n_full`) holds for the witness
family `w2fam` (`d = 1`, `log f = τ − b(β)log(1+ω²)`, no nuisance) on the centred grid of `[0,1]` with `Kₙ = n + 1`
points, `Lₙ = log Kₙ`, `Θ_c = ball(ϑ₀,1/16)`, `Θₙ = ball(ϑ₀,1/32)`, `H = H₁ = {0}`, `C₀ = 2`, the square-root
whitening; the statement is the conclusion there: both claims of `prop:qumle` for every maximiser selection.

* **`prop_qumle_paper_51n_witness`**.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBeta.Witness

open MeasureTheory Filter Topology Set Metric GaussianLean Module GaussianLean.R1 MLEJets.Part1Lower
open GaussianLean.Skeleton

local notation "E1" => EuclideanSpace ℝ (Fin 1)

/-- The `ass:nlbeta`(iv) input of the witness at `C₀ = 2` (`w2_hIV`). -/
lemma w2_hIV2 : ∃ c4 : ℝ, 0 < c4 ∧ ∀ s : ℝ, 0 < s → s ≤ 1 / 2 → ∀ᶠ n in atTop,
      ∀ u ∈ w2fam.calU (fun n => Real.log ((n + 1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ))
        (w2fam.ΔP (fun n => Real.log ((n + 1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ)) (fun n => n + 1)
          (fun n => cubePt 1 (n + 1)) (fun n => cubePt_injective one_pos (n + 1))) Θnw
        (cutP 2 (fun n => Real.log ((n + 1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ))) n,
      c4 * w2fam.QpT (fun n => Real.log ((n + 1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ))
          (w2fam.ΔP (fun n => Real.log ((n + 1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ)) (fun n => n + 1)
            (fun n => cubePt 1 (n + 1)) (fun n => cubePt_injective one_pos (n + 1))) n u (fun _ => 0)
          (s * (((fun n : ℕ => n + 1) n : ℕ) : ℝ) ^ (((1 : ℕ) : ℝ)⁻¹)) ≤
        (∫ ω in closedBall (0 : E1) (s * (((fun n : ℕ => n + 1) n : ℕ) : ℝ) ^ (((1 : ℕ) : ℝ)⁻¹)),
          (w2fam.p1CovC (fun n => Real.log ((n + 1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ)) (fun n => n + 1)
            (fun n => cubePt 1 (n + 1))
            (w2fam.ΔP (fun n => Real.log ((n + 1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ)) (fun n => n + 1)
              (fun n => cubePt 1 (n + 1)) (fun n => cubePt_injective one_pos (n + 1)))).rE n u w2fam.η0 ω ^ 2) + 0 :=
  w2_hIV _ (fun n => n + 1) (fun n => cubePt 1 (n + 1)) _ (fun _ => 0) w_hK (fun n => Nat.le_add_left 1 n) w_hL
    (by norm_num : (0 : ℝ) ≤ 2) (ball_subset_ball (by norm_num))

/-- **`prop:qumle` is not vacuous** (see the module docstring): the statement is the conclusion of
`prop_qumle_paper_51n_r0` on the witness, for every maximiser selection `S`. -/
theorem prop_qumle_paper_51n_witness (O : LK.Opq (fun n => EuclideanSpace ℝ (Fin ((fun n : ℕ => n + 1) n))) 2
    (P2Vec 0)) (S : ∀ n, EuclideanSpace ℝ (Fin ((fun n : ℕ => n + 1) n)) → (Fin 2 → ℝ) × P2Vec 0) :
    type_of% (w2fam.prop_qumle_paper_51n_r0 le_rfl (fun n => Real.log ((n + 1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ))
      (fun n => n + 1) (fun n => cubePt 1 (n + 1)) (fun n => cubePt_injective one_pos (n + 1))
      (MLEJets.Bridge.smLωE (d := 1) 2) (by norm_num : (0 : ℝ) ≤ 4) w2_hLd w2_hLb (fun _ => 0)
      (fun _ => ⟨le_rfl, by norm_num⟩) w2_hsdiff (Ce := 0) (fun b h0 h1 => (w2_vac h0 h1).elim)
      (Cg := 4) (fun b h0 h1 => (w2_vac h0 h1).elim) w2_hβgrad w2_hgr w2_hbl (unitCube_bounded (d := 1))
      (fun n j => cubePt_mem j) (MLEJets.Bridge.unitCube_interior_nonempty (d := 1)) w_hK
      (MLEJets.Bridge.cubePt_fill_succ (d := 1) one_pos) (by norm_num : (0 : ℝ) < 1)
      (fun n j k hjk => cubePt1_sep n j k hjk) w_hL (fun n => Nat.le_add_left 1 n) w2_QuNearF w2_QuNearF2
      (by norm_num : (0 : ℝ) < 1 / 32) (subset_refl Θnw) Θnw_margin (by norm_num : (0 : ℝ) < 2)
      (singleton_nonempty _) (subset_refl _)
      ((w2fam.p1CovC (fun n => Real.log ((n + 1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ)) (fun n => n + 1)
        (fun n => cubePt 1 (n + 1)) (w2fam.ΔP (fun n => Real.log ((n + 1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ))
          (fun n => n + 1) (fun n => cubePt 1 (n + 1)) (fun n => cubePt_injective one_pos (n + 1)))).sqrtWhitening
        (fun n => cubePt_injective one_pos (n + 1)))
      O (fun _ _ => continuousOn_const) (w2_QuNearF3w (fun _ => 0)) (Classical.choose_spec w2_hIV2).1
      (Classical.choose_spec w2_hIV2).2 w2_QuFarB le_rfl (by norm_num : (1 : ℝ) < 2) w2_gradAll (S := S)) :=
  w2fam.prop_qumle_paper_51n_r0 le_rfl (fun n => Real.log ((n + 1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ))
      (fun n => n + 1) (fun n => cubePt 1 (n + 1)) (fun n => cubePt_injective one_pos (n + 1))
      (MLEJets.Bridge.smLωE (d := 1) 2) (by norm_num : (0 : ℝ) ≤ 4) w2_hLd w2_hLb (fun _ => 0)
      (fun _ => ⟨le_rfl, by norm_num⟩) w2_hsdiff (Ce := 0) (fun b h0 h1 => (w2_vac h0 h1).elim)
      (Cg := 4) (fun b h0 h1 => (w2_vac h0 h1).elim) w2_hβgrad w2_hgr w2_hbl (unitCube_bounded (d := 1))
      (fun n j => cubePt_mem j) (MLEJets.Bridge.unitCube_interior_nonempty (d := 1)) w_hK
      (MLEJets.Bridge.cubePt_fill_succ (d := 1) one_pos) (by norm_num : (0 : ℝ) < 1)
      (fun n j k hjk => cubePt1_sep n j k hjk) w_hL (fun n => Nat.le_add_left 1 n) w2_QuNearF w2_QuNearF2
      (by norm_num : (0 : ℝ) < 1 / 32) (subset_refl Θnw) Θnw_margin (by norm_num : (0 : ℝ) < 2)
      (singleton_nonempty _) (subset_refl _)
      ((w2fam.p1CovC (fun n => Real.log ((n + 1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ)) (fun n => n + 1)
        (fun n => cubePt 1 (n + 1)) (w2fam.ΔP (fun n => Real.log ((n + 1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ))
          (fun n => n + 1) (fun n => cubePt 1 (n + 1)) (fun n => cubePt_injective one_pos (n + 1)))).sqrtWhitening
        (fun n => cubePt_injective one_pos (n + 1)))
      O (fun _ _ => continuousOn_const) (w2_QuNearF3w (fun _ => 0)) (Classical.choose_spec w2_hIV2).1
      (Classical.choose_spec w2_hIV2).2 w2_QuFarB le_rfl (by norm_num : (1 : ℝ) < 2) w2_gradAll (S := S)

end MLEJets.NlBeta.Witness
