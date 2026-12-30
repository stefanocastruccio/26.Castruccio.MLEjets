import MLEJets.Bridge.GridnoisePaper_57f
import MLEJets.Bridge.GridnoiseWitness_57f
import MLEJets.Bridge.Part2LocReg_55i
import MLEJets.Bridge.ThmPart2_55j
import MLEJets.Bridge.VClauseInterior_53t
noncomputable section
set_option autoImplicit false
namespace RvK2
open Real MeasureTheory Filter Topology Matrix Set GaussianLean GaussianLean.Skeleton GaussianLean.Skeleton.LK Metric
open MLEJets MLEJets.Bridge
variable {q r d : ℕ}

/-- `thm:part2`(a)(iii) on the noisy grid, from the hypotheses of `thm:nugget` only: information of every jet term as large as the
model allows, also with the other coordinates and the noise variance estimated; the boundary order included. -/
theorem gridnoise_a_iii (P : P1ScoreLocal' q (P2Vec r) d) (hd : 1 ≤ d)
    (hB : GradB2_56d (P.ℓ P.θ0 P.η0) (fun a ω => P.Dℓ P.θ0 P.η0 ω (Pi.single a 1)) P.γ) (hγd : ∀ j, 2 * P.γ j ≤ d)
    {σ : ℝ} (hσ : 0 < σ) {Dd : Set (EuclideanSpace ℝ (Fin d))} {h : ℕ → ℝ} {K : ℕ → ℕ} {m : ∀ n, Fin (K n) → Fin d → ℤ}
    {x : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)}
    (G : GridDesign_56d Dd h K m x) {N : ℕ → ℝ} {c₁ c₂ : ℝ} (hN : NoiseFreq_56d d P.s h N c₁ c₂)
    {Γ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ} (hC : P.AssCNoise_56d Dd σ h N Γ)
    (D : P1ScoreLocal.RetData (P1ScoreLocal'.toLocal P)) {R : ℝ} (hR : 0 < R) :
    let Q := P1ScoreLocal.RetData.extend D R hR
    (∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ j : Fin q, c * Q.Jε K n j ≤ Q.rawInfo K x σ n (Fin.castSucc j) (Fin.castSucc j)) ∧
    (∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ j : Fin q, c * Q.Jε K n j ≤ P2effInfo (Q.rawInfo K x σ n) (Fin.castSucc j)) := by
  intro Q
  have hIE : Q.InfoEpsJet K x σ := gridnoise_jet_57f P hd hB hγd hσ G hN hC D hR
  have hK := gridnoise_card_57f hd G
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  have hpos : ∀ᶠ n in atTop, ∀ j : Fin q, 0 < Q.Jε K n j :=
    eventually_all.2 fun j => (Q.Jε_tendsto K hK j (hγd j)).eventually_gt_atTop 0
  have hee : ∀ᶠ n in atTop, 0 < Q.rawInfo K x σ n (Fin.last q) (Fin.last q) := by
    have h1 := Q.rawInfo_ee_tendsto K x σ hσ G.bdd (gridnoise_mem_57f G) hK
    filter_upwards [h1.eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < 1)), hK.eventually_gt_atTop 0] with n hn h0
    have h2 : (0 : ℝ) < ((K n : ℕ) : ℝ) / (2 * σ ^ 2) := by positivity
    exact (div_pos_iff_of_pos_right h2).1 hn
  exact ⟨hIE.1, Q.effInfo_of_infoEpsJet_55i hIE hpos hee⟩

/-- `ass:tr-density`(ii) from (B2) at the truth. -/
lemma slowVar_of_gradB2 {ℓ0 : EuclideanSpace ℝ (Fin d) → ℝ} {sc : Fin q → EuclideanSpace ℝ (Fin d) → ℝ} {γ : Fin q → ℝ}
    (hB : GradB2_56d ℓ0 sc γ) : GaussianLean.Taper.SlowVar fun ω => Real.exp (ℓ0 ω) := by
  obtain ⟨Cg, h1, -⟩ := hB.grad
  refine MLEJets.CorQuadR53t.slowVar_of_logGrad_53t (Cl := Cg) hB.dℓ.exp fun ω k => ?_
  simp only [Real.log_exp]
  have h2 := (fderiv ℝ ℓ0 ω).le_opNorm (EuclideanSpace.single k 1)
  have h3 : ‖(EuclideanSpace.single k 1 : EuclideanSpace ℝ (Fin d))‖ = 1 := by simp
  rw [h3, mul_one, Real.norm_eq_abs] at h2
  exact h2.trans ((h1 ω).trans_eq (div_eq_mul_inv _ _).symm)

lemma slowVar_ext (P : P1ScoreLocal' q (P2Vec r) d)
    (hB : GradB2_56d (P.ℓ P.θ0 P.η0) (fun a ω => P.Dℓ P.θ0 P.η0 ω (Pi.single a 1)) P.γ)
    (D : P1ScoreLocal.RetData (P1ScoreLocal'.toLocal P)) {R : ℝ} (hR : 0 < R) :
    GaussianLean.Taper.SlowVar fun ω : EuclideanSpace ℝ (Fin d) => Real.exp ((P1ScoreLocal.RetData.extend D R hR).ℓ
      (P1ScoreLocal.RetData.extend D R hR).θ0 (P1ScoreLocal.RetData.extend D R hR).η0 ω) := by
  have e : (P1ScoreLocal.RetData.extend D R hR).ℓ (P1ScoreLocal.RetData.extend D R hR).θ0
      (P1ScoreLocal.RetData.extend D R hR).η0 = P.ℓ P.θ0 P.η0 := funext fun ω => P1ScoreLocal'.ext_ell0_53x P D hR ω
  rw [e]; exact slowVar_of_gradB2 hB

/-- `thm:part2`(a)(i),(ii) applies: its hypotheses follow from those of `thm:nugget`. -/
theorem gridnoise_a_i_ii (P : P1ScoreLocal' q (P2Vec r) d) (hd : 1 ≤ d)
    (hB : GradB2_56d (P.ℓ P.θ0 P.η0) (fun a ω => P.Dℓ P.θ0 P.η0 ω (Pi.single a 1)) P.γ) (hγd : ∀ j, 2 * P.γ j ≤ d)
    {σ : ℝ} (hσ : 0 < σ) {Dd : Set (EuclideanSpace ℝ (Fin d))} {h : ℕ → ℝ} {K : ℕ → ℕ} {m : ∀ n, Fin (K n) → Fin d → ℤ}
    {x : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)} (G : GridDesign_56d Dd h K m x)
    (D : P1ScoreLocal.RetData (P1ScoreLocal'.toLocal P)) {R : ℝ} (hR : 0 < R) :
    type_of% ((P1ScoreLocal.RetData.extend D R hR).part2_a_every_design_paper_51m hσ (D.W_open.mem_nhds D.θ0_mem) hd hγd
      (slowVar_ext P hB D hR) G.bdd G.vol) :=
  (P1ScoreLocal.RetData.extend D R hR).part2_a_every_design_paper_51m hσ (D.W_open.mem_nhds D.θ0_mem) hd hγd
      (slowVar_ext P hB D hR) G.bdd G.vol

/-- `thm:gridnoise`, all sentences. -/
theorem thm_gridnoise_bundle :
    (type_of% @P1ScoreLocal'.thm_nugget_paper_56d) ∧ (type_of% @P1ScoreLocal'.gridnoise_56w) ∧
    (type_of% @gridnoise_bound_56w) ∧ (type_of% @gridnoise_a_i_ii) ∧ (type_of% @gridnoise_a_iii) ∧ (type_of% @gridnoise_Gamma_57f) ∧
    (type_of% @gridnoise_onestep_57f) ∧ (type_of% @gridnoise_law_57f) ∧ (type_of% @gridnoise_ml_57f) ∧
    (type_of% @gridnoise_reml_57f) :=
  ⟨@P1ScoreLocal'.thm_nugget_paper_56d, @P1ScoreLocal'.gridnoise_56w, @gridnoise_bound_56w, @gridnoise_a_i_ii, @gridnoise_a_iii,
    @gridnoise_Gamma_57f, @gridnoise_onestep_57f, @gridnoise_law_57f, @gridnoise_ml_57f, @gridnoise_reml_57f⟩
end RvK2
