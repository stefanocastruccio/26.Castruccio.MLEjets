import MLEJets.Bridge.ThmPart2BLin_55a
import MLEJets.Bridge.BvmProperModel_52h
import MLEJets.Bridge.NoisyHypsWitness_52v

/-!
# complements to `thm:part2`(b) (smoothness known)

* **`P1ScoreFamily.part2_b_onestep_lin_eta_55g`**: the paper's one-step estimator (noise variance linear), nuisance held
  at any `η* ∈ H'`, data from `P_{ϑ₀,η}` for ANY `η ∈ H'` ("whatever the value of the nuisance"); `ass:infoeps` at the
  truth only. `part2_b_onestep_lin_55a` is the case `η = η₀`.
* **`P1ScoreFamily.part2_b_exists_max_55g`**: a maximiser of the likelihood over `Θ × H₁ × S` exists (compact sets).
* **`matern_part2_b_55g`**: non-vacuity. For the Matérn family with known smoothness, `d ≤ 3`, the range a genuine
  nuisance, on the cube grid, every hypothesis of `part2_b_ml_lin_55a` and `part2_b_onestep_lin_eta_55g` holds: a joint
  maximiser exists and is efficient at the truth, and so is a one-step estimator whose nuisance is held at a wrong value.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton Metric Set
open GaussianLean.Skeleton.LK ProbabilityTheory GaussianLean.Density

/-- The one-step expansion at `(ϑ₀,η)`, nuisance held at `ηs`, for a covariance model (chart coordinates). -/
def OneStepAt_55g {m : ℕ → ℕ} {q : ℕ} {N : Type*} (C : CovData m q N) (ηs η : N) : Prop :=
  ∀ T : ∀ n, EuclideanSpace ℝ (Fin (m n)) → Fin q → ℝ,
    AsymptoticStats.BddP (Pb C.toExper η) (fun n ω => ‖T n ω‖) →
    ∀ Ihat : ∀ n, EuclideanSpace ℝ (Fin (m n)) → Matrix (Fin q) (Fin q) ℝ,
    (∀ i j, AsymptoticStats.ConvP (Pb C.toExper η) (fun n ω => Ihat n ω i j - C.toExper.I n (T n ω) ηs i j)) →
    AsymptoticStats.ConvP (Pb C.toExper η) (fun n ω =>
      ‖oneStepEst C.toExper.sc Ihat T ηs n ω - (C.toExper.Γ n η)⁻¹ *ᵥ C.toExper.Z n η ω‖)

lemma scoreField_withη_55g {m : ℕ → ℕ} {q : ℕ} {N : Type*} (C : CovData m q N) (η' : N) :
    ({ C with η₀ := η' } : CovData m q N).scoreField = C.scoreField := by
  funext n u η y a
  unfold CovData.scoreField
  simp only [CovData.logLik_withη]
  rw [deriv_add_const]

lemma infoField_withη_55g {m : ℕ → ℕ} {q : ℕ} {N : Type*} (C : CovData m q N) (η' : N) :
    ({ C with η₀ := η' } : CovData m q N).infoField = C.infoField := by
  funext n u η
  unfold CovData.infoField
  rw [scoreField_withη_55g]

/-- `OneStepAt_55g` does not depend on the reference point of the likelihood ratio. -/
lemma oneStepAt_withη_55g {m : ℕ → ℕ} {q : ℕ} {N : Type*} (C : CovData m q N) (η' : N) {ηs η : N}
    (h : OneStepAt_55g ({ C with η₀ := η' } : CovData m q N) ηs η) : OneStepAt_55g C ηs η := by
  intro T hT Ihat hadm
  have e1 : ({ C with η₀ := η' } : CovData m q N).toExper.I = C.toExper.I := infoField_withη_55g C η'
  have e2 : ({ C with η₀ := η' } : CovData m q N).toExper.sc = C.toExper.sc := scoreField_withη_55g C η'
  have h1 := h T hT Ihat (by rw [e1]; exact hadm)
  rw [e2] at h1
  exact h1

namespace P1ScoreFamily

variable {q r d : ℕ} (P : P1ScoreFamily q (P2Vec r) d) (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
  (σ0sq : ℝ) (hσ : 0 < σ0sq)

local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "Δw" => P1ScoreFamily.natΔ P K x σ0sq
local notation "Cw" => P1ScoreFamily.noisyCov P K x (P1ScoreFamily.natΔ P K x σ0sq)
  (P1ScoreFamily.natΔ_pos P K x σ0sq) σ0sq hσ

set_option maxHeartbeats 1600000 in
/-- **`thm:part2`(b), the paper's one-step estimator, nuisance held at any `η* ∈ H'`, whatever the value `η ∈ H'` of
the nuisance** (`thm:efficiency`(b)). -/
theorem part2_b_onestep_lin_eta_55g (hU : P.U ∈ 𝓝 P.θ0) (hd : 1 ≤ d) (hγd : ∀ j, 2 * P.γ j ≤ d)
    {D : Set E} (hK : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop) (hD : Bornology.IsBounded D)
    (hxD : ∀ n j, x n j ∈ D) (hjet : P.InfoEpsJet K x σ0sq) {η : P2Vec r} (hη : η ∈ P.H')
    {ηs : P2Vec r} (hηs : ηs ∈ P.H') (hD2c : ∀ a ω, ContinuousOn (fun θ => P.D2ℓ a θ ηs ω) P.U)
    {Tl : ∀ n, EuclideanSpace ℝ (Fin (K n)) → Fin (q + 1) → ℝ}
    (hT : AsymptoticStats.BddP (Pb (Cw).covData.toExper η) (fun n ω => ‖Tl n ω‖))
    {Il : ∀ n, EuclideanSpace ℝ (Fin (K n)) → Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ}
    (hadm : ∀ i j, AsymptoticStats.ConvP (Pb (Cw).covData.toExper η)
      (fun n (ω : EuclideanSpace ℝ (Fin (K n))) => Il n ω i j -
        (kLin_53p (Δw) σ0sq n (Tl n ω) i)⁻¹ * (Cw).covData.toExper.I n (noisyLinG (Δw) σ0sq n (Tl n ω)) ηs i j *
          (kLin_53p (Δw) σ0sq n (Tl n ω) j)⁻¹)) :
    P.EffK_55a K x σ0sq hσ (fun n ω => oneStepLin_53p (Δw) σ0sq n (Tl n ω) (Il n ω)
      ((Cw).covData.toExper.sc n (noisyLinG (Δw) σ0sq n (Tl n ω)) ηs ω)) η := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  have hj := P.jetInfoLower_of_infoEpsJet hK hγd hjet
  have hjη := P.jetInfoLower_rebase_52f K x σ0sq hσ hU hd hγd hD hxD hK hj hη
  obtain ⟨hΔ0, hnJ, hnE⟩ := P.natΔ_V3 K x σ0sq hσ (P2Atoms.triv (q + 1) r K) hD hxD hK hγd
    (P.hinfo_of_jetInfoLower K x σ0sq hj)
  have hK1 : ∀ᶠ n in atTop, 1 ≤ K n := hK.eventually_ge_atTop 1 |>.mono fun n hn => by exact_mod_cast hn
  have hEig := P.noisy_eigBdd_eta_IE1_52b K x σ0sq hσ hd hγd hK hj hD hxD hη hjη
  have hΔp : ∀ n, 0 < (Δw) n (Fin.last q) := fun n => P.natΔ_pos K x σ0sq n (Fin.last q)
  have hTw := bddP_noisyLinG_53p (Δw) hσ hΔp (hΔ0 _) hT
  have hadm' := convP_admissible_lin_53p (Δw) hσ hΔp (hΔ0 _) hT hadm
  -- the family rebased at `η`, same norming
  have hC := P.covData_rebase_eq K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ hη
  have hEig' : EigBdd fun n => ((P.rebase hη).noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq
      hσ).covData.info n (P.rebase hη).η0 := by
    simpa only [P.covData_rebase_info K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ hη, rebase_η0] using hEig
  have key : OneStepAt_55g ((P.rebase hη).noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData
      ηs η := fun T hT Ihat hadm =>
    ((P.rebase hη).noisy_onestep_star_52f K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ hU hd hD
      hxD hK1 hΔ0 hnJ hnE hηs hD2c hEig' hT hadm).1
  rw [hC] at key
  have hlog := oneStepAt_withη_55g _ η key _ hTw _ hadm'
  have hB := bddP_inv_score_eta_55a (Cw).covData (η := η) hEig
  have hself : AsymptoticStats.ConvP (Pb (Cw).covData.toExper η) (fun n ω =>
      ‖((Cw).covData.toExper.Γ n η)⁻¹ *ᵥ (Cw).covData.toExper.Z n η ω -
        ((Cw).covData.toExper.Γ n η)⁻¹ *ᵥ (Cw).covData.toExper.Z n η ω‖) := by
    exact AsymptoticStats.ConvP.of_abs_le (AsymptoticStats.ConvP.const_mul hlog (0 : ℝ)) fun n ω => by
      simp only [sub_self, norm_zero, abs_zero]; exact abs_nonneg _
  refine P.effK_of_expand_55a K x σ0sq hσ hU hd hγd hK hj hD hxD hη ?_
  exact convP_onestep_lin_53p (Δw) hσ hΔp (hΔ0 _) hT
    (fun n ω hv => onestep_conj_eq_53p (Δw) hσ n (hΔp n) (Tl n ω) hv _ _) hlog hself hB

/-- `Σₙ(u,η)` of the noisy model is continuous on `{p3Loc u ∈ U} × H'`. -/
theorem continuousOn_noisySig_55g (n : ℕ) :
    ContinuousOn (fun z : (Fin (q + 1) → ℝ) × P2Vec r => (Cw).covData.Sig n z.1 z.2)
      {z | p3Loc P.θ0 (jetΔ (Δw) n) (jetRest q z.1) ∈ P.U ∧ z.2 ∈ P.H'} := by
  have h1 := P.continuousOn_Sig_joint K x (jetΔ (Δw)) n
  have hm : Continuous fun z : (Fin (q + 1) → ℝ) × P2Vec r => (jetRest q z.1, z.2) :=
    ((jetRest q).continuous.comp continuous_fst).prodMk continuous_snd
  have h2 := h1.comp hm.continuousOn (s := {z | p3Loc P.θ0 (jetΔ (Δw) n) (jetRest q z.1) ∈ P.U ∧ z.2 ∈ P.H'})
    (fun z hz => hz)
  have h3 : Continuous fun z : (Fin (q + 1) → ℝ) × P2Vec r =>
      (σ0sq * Real.exp ((Δw) n (Fin.last q) * z.1 (Fin.last q) / σ0sq)) • (1 : Matrix (Fin (K n)) (Fin (K n)) ℝ) := by
    fun_prop
  exact h2.add h3.continuousOn

include hσ in
/-- The local parameter set `Δₙ⁻¹(Θ × S − (ϑ₀,σ₀²))` is compact. -/
theorem noisyLocSetS_compact_55g {Θ : Set (Fin q → ℝ)} (hΘ : IsCompact Θ) {S : Set ℝ} (hSc : IsCompact S)
    (hSp : S ⊆ Ioi 0) (n : ℕ) : IsCompact (P.noisyLocSetS (Δw) σ0sq Θ S n) := by
  have hΔp := P.natΔ_pos K x σ0sq
  set g : (Fin q → ℝ) × ℝ → Fin (q + 1) → ℝ := fun z => Fin.snoc (fun j => (z.1 j - P.θ0 j) / (Δw) n (Fin.castSucc j))
    (σ0sq * Real.log (z.2 / σ0sq) / (Δw) n (Fin.last q)) with hg
  have hc : ContinuousOn g (Θ ×ˢ S) := by
    refine continuousOn_pi.2 fun a => ?_
    induction a using Fin.lastCases with
    | last =>
      simp only [hg, Fin.snoc_last]
      refine ContinuousOn.div_const (continuousOn_const.mul (ContinuousOn.log ?_ fun z hz => ?_)) _
      · exact (continuous_snd.div_const _).continuousOn
      · exact (div_pos (hSp hz.2) hσ).ne'
    | cast j =>
      simp only [hg, Fin.snoc_castSucc]
      exact (((continuous_apply j).comp continuous_fst).sub continuous_const).div_const _ |>.continuousOn
  have e : P.noisyLocSetS (Δw) σ0sq Θ S n = g '' (Θ ×ˢ S) := by
    ext u
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨(_, _), ⟨h1, h2⟩, ?_⟩
      funext a
      induction a using Fin.lastCases with
      | last =>
        have := (hΔp n (Fin.last q)).ne'
        have h3 := hσ.ne'
        simp only [hg, Fin.snoc_last]
        rw [mul_div_cancel_left₀ _ h3, Real.log_exp]; field_simp
      | cast j =>
        have := (hΔp n (Fin.castSucc j)).ne'
        simp only [hg, Fin.snoc_castSucc, p3Loc, jetΔ, jetRest_apply, Pi.add_apply]
        field_simp; ring
    · rintro ⟨⟨θ, s⟩, ⟨h1, h2⟩, rfl⟩
      refine ⟨?_, ?_⟩
      · have : p3Loc P.θ0 (jetΔ (Δw) n) (jetRest q (g (θ, s))) = θ := by
          funext j
          have := (hΔp n (Fin.castSucc j)).ne'
          simp only [hg, p3Loc, jetΔ, jetRest_apply, Fin.snoc_castSucc, Pi.add_apply]
          field_simp; ring
        rw [this]; exact h1
      · have : σ0sq * Real.exp ((Δw) n (Fin.last q) * g (θ, s) (Fin.last q) / σ0sq) = s := by
          have h3 := (hΔp n (Fin.last q)).ne'
          have h4 := hσ.ne'
          simp only [hg, Fin.snoc_last]
          rw [show (Δw) n (Fin.last q) * (σ0sq * Real.log (s / σ0sq) / (Δw) n (Fin.last q)) / σ0sq =
            Real.log (s / σ0sq) by field_simp, Real.exp_log (div_pos (hSp h2) hσ)]
          field_simp
        rw [this]; exact h2
  rw [e]; exact (hΘ.prod hSc).image_of_continuousOn hc

/-- **A maximiser of the likelihood over `Θ × H₁ × S` exists** (`Θ ⊆ U`, `H₁ ⊆ H'`, `S ⊂ (0,∞)` compact and
nonempty), for every data vector, smoothness known. -/
theorem part2_b_exists_max_55g {Θ : Set (Fin q → ℝ)} (hΘc : IsCompact Θ) (hΘ0 : P.θ0 ∈ Θ) (hΘU : Θ ⊆ P.U)
    {S : Set ℝ} (hSc : IsCompact S) (hSp : S ⊆ Ioi 0) (hS0 : σ0sq ∈ S) {H₁ : Set (P2Vec r)} (hH₁ : IsCompact H₁)
    (hne : H₁.Nonempty) (hH' : H₁ ⊆ P.H') :
    ∃ Sh : ∀ n, EuclideanSpace ℝ (Fin ((Cw).K n)) → (Fin (q + 1) → ℝ) × P2Vec r, ∀ n ω,
      LK.IsMaxOn (fun u η => (Cw).covData.toExper.L n u η ω) (P.noisyLocSetS (Δw) σ0sq Θ S n) H₁ (Sh n ω) := by
  have key : ∀ n (ω : EuclideanSpace ℝ (Fin ((Cw).K n))), ∃ z : (Fin (q + 1) → ℝ) × P2Vec r,
      LK.IsMaxOn (fun u η => (Cw).covData.toExper.L n u η ω) (P.noisyLocSetS (Δw) σ0sq Θ S n) H₁ z := by
    intro n ω
    have h0 : (0 : Fin (q + 1) → ℝ) ∈ P.noisyLocSetS (Δw) σ0sq Θ S n := by
      refine ⟨?_, ?_⟩
      · have : p3Loc P.θ0 (jetΔ (Δw) n) (jetRest q 0) = P.θ0 := by rw [map_zero, p3Loc_zero]
        rw [this]; exact hΘ0
      · simpa using hS0
    have hcpt := (P.noisyLocSetS_compact_55g K x σ0sq hσ hΘc hSc hSp n).prod hH₁
    obtain ⟨m, hm⟩ := hne
    have hct : ContinuousOn (fun z : (Fin (q + 1) → ℝ) × P2Vec r => (Cw).covData.Sig n z.1 z.2)
        (P.noisyLocSetS (Δw) σ0sq Θ S n ×ˢ H₁) :=
      (P.continuousOn_noisySig_55g K x σ0sq hσ n).mono fun z hz => ⟨hΘU hz.1.1, hH' hz.2⟩
    have hlog := MLEJets.Bridge.continuousOn_log_mvGaussianPDFReal
      (S := fun z : (Fin (q + 1) → ℝ) × P2Vec r => (Cw).covData.Sig n z.1 z.2) hct
      (fun z _ => (Cw).covData.Sig_pd n z.1 z.2) ω
    obtain ⟨z, hz, hmax⟩ := hcpt.exists_isMaxOn ⟨(0, m), h0, hm⟩ hlog
    refine ⟨z, hz.1, hz.2, fun u hu η hη => ?_⟩
    have h2 := isMaxOn_iff.1 hmax (u, η) ⟨hu, hη⟩
    have h3 : ∀ u' η', (Cw).covData.toExper.L n u' η' ω =
        Real.log (mvGaussianPDFReal ((Cw).covData.Sig n u' η') ω) -
          Real.log (mvGaussianPDFReal ((Cw).covData.Sig n 0 (Cw).covData.η₀) ω) := fun u' η' =>
      Real.log_div (mvGaussianPDFReal_pos ((Cw).covData.Sig_pd n _ _) _).ne'
        (mvGaussianPDFReal_pos ((Cw).covData.Sig_pd n _ _) _).ne'
    show (Cw).covData.toExper.L n u η ω ≤ (Cw).covData.toExper.L n z.1 z.2 ω
    rw [h3, h3]
    exact sub_le_sub_right h2 _
  choose Sh hSh using key
  exact ⟨Sh, hSh⟩

end P1ScoreFamily

namespace R55g

open MLEJets.Bridge.NoisyScaleR52v MLEJets.Part1Lower

variable {d : ℕ}

set_option maxHeartbeats 2000000 in
/-- **Non-vacuity of `part2_b_ml_lin_55a` and `part2_b_onestep_lin_eta_55g`** (see the module docstring): Matérn, smoothness
`s/2` known, `d ≤ 3`, log-range the nuisance, `Kₙ = n` cube grid, `Θ = [−½,½]`, `H = B̄(0,½)`, `S = [σ₀²/2, 2σ₀²]`. -/
theorem matern_part2_b_55g (s : ℝ) (hs : (d : ℝ) < s) (hd4 : (d : ℝ) < 4) (hd : 1 ≤ d) {σ0sq : ℝ} (hσ : 0 < σ0sq) :
    let P := maternNoisy_52v s hs hd4
    let C := P.noisyCov (fun n => n) (cubePt d) (P.natΔ (fun n => n) (cubePt d) σ0sq)
      (P.natΔ_pos (fun n => n) (cubePt d) σ0sq) σ0sq hσ
    -- a joint maximiser over `Θ × H × S` exists and is efficient at the truth
    (∃ Sh : ∀ n, EuclideanSpace ℝ (Fin (C.K n)) → (Fin (1 + 1) → ℝ) × P2Vec 1,
      MaxSel C.covData.toExper.L (Pb C.covData.toExper P.η0)
        (P.noisyLocSetS (P.natΔ (fun n => n) (cubePt d) σ0sq) σ0sq (closedBall 0 (1 / 2))
          (Icc (σ0sq / 2) (2 * σ0sq))) (closedBall 0 (1 / 2)) Sh ∧
      P.EffK_55a (fun n => n) (cubePt d) σ0sq hσ
        (fun n ω => P1ScoreFamily.noisyLinH (P.natΔ (fun n => n) (cubePt d) σ0sq) σ0sq n (Sh n ω).1) P.η0) ∧
    -- the one-step estimator from the pilot `ϑ₀`, exact information, nuisance held at any `η*`, at every `η`
    ∀ η ∈ ball (0 : P2Vec 1) 1, ∀ ηs ∈ ball (0 : P2Vec 1) 1,
      P.EffK_55a (fun n => n) (cubePt d) σ0sq hσ (fun n ω =>
        oneStepLin_53p (P.natΔ (fun n => n) (cubePt d) σ0sq) σ0sq n 0
          (Matrix.of fun i j => (kLin_53p (P.natΔ (fun n => n) (cubePt d) σ0sq) σ0sq n 0 i)⁻¹ *
            C.covData.toExper.I n (P1ScoreFamily.noisyLinG (P.natΔ (fun n => n) (cubePt d) σ0sq) σ0sq n 0) ηs i j *
              (kLin_53p (P.natΔ (fun n => n) (cubePt d) σ0sq) σ0sq n 0 j)⁻¹)
          (C.covData.toExper.sc n (P1ScoreFamily.noisyLinG (P.natΔ (fun n => n) (cubePt d) σ0sq) σ0sq n 0) ηs ω)) η := by
  intro P C
  have hU := maternNoisy_U_52v (d := d) s hs hd4
  have hγd := maternNoisy_γd_52v (d := d) s hs hd4
  have hQ := cube_quasiUnifK2_52v (d := d) hd
  have hIE := maternNoisy_infoEpsJet_52v (d := d) s hs hd4 hσ hd unitCube_bounded hQ cube_tendsto_52v
  have hsub : closedBall (0 : Fin 1 → ℝ) (1 / 2) ⊆ ball 0 1 := closedBall_subset_ball (by norm_num)
  have hsubH : closedBall (0 : P2Vec 1) (1 / 2) ⊆ ball 0 1 := closedBall_subset_ball (by norm_num)
  have hSp : Icc (σ0sq / 2) (2 * σ0sq) ⊆ Ioi 0 := fun t ht => lt_of_lt_of_le (by positivity) ht.1
  have h0H : (0 : P2Vec 1) ∈ closedBall (0 : P2Vec 1) (1 / 2) := mem_closedBall_self (by norm_num)
  constructor
  · obtain ⟨Sh, hSh⟩ := P.part2_b_exists_max_55g (fun n => n) (cubePt d) σ0sq hσ
      (isCompact_closedBall (0 : Fin 1 → ℝ) (1 / 2)) (mem_closedBall_self (by norm_num)) hsub isCompact_Icc hSp
      (⟨by linarith, by linarith⟩ : σ0sq ∈ Icc (σ0sq / 2) (2 * σ0sq))
      (isCompact_closedBall (0 : P2Vec 1) (1 / 2)) ⟨0, h0H⟩ hsubH
    have hMS : MaxSel C.covData.toExper.L (Pb C.covData.toExper P.η0)
        (P.noisyLocSetS (P.natΔ (fun n => n) (cubePt d) σ0sq) σ0sq (closedBall 0 (1 / 2))
          (Icc (σ0sq / 2) (2 * σ0sq))) (closedBall 0 (1 / 2)) Sh := by
      refine tendsto_const_nhds.congr fun n => ?_
      have : {ω | ¬ LK.IsMaxOn (fun u η => C.covData.toExper.L n u η ω)
          (P.noisyLocSetS (P.natΔ (fun n => n) (cubePt d) σ0sq) σ0sq (closedBall 0 (1 / 2))
            (Icc (σ0sq / 2) (2 * σ0sq)) n) (closedBall 0 (1 / 2)) (Sh n ω)} = ∅ :=
        Set.eq_empty_iff_forall_notMem.2 fun ω hω => hω (hSh n ω)
      rw [this, measure_empty]
    refine ⟨Sh, hMS, ?_⟩
    exact P.part2_b_ml_lin_55a (fun n => n) (cubePt d) σ0sq hσ hU hd hγd cube_tendsto_52v unitCube_bounded
      (fun n j => cubePt_mem j) hIE (maternNoisy_jointC2_52v s hs hd4) (isCompact_closedBall 0 (1 / 2))
      (convex_closedBall _ _) hsubH subset_rfl ⟨0, h0H⟩ h0H (closedBall_mem_nhds _ (by norm_num))
      ⟨1 / 2, by norm_num, fun θ hθ θ' hθ' => by
        have h1 := mem_closedBall_zero_iff.1 hθ
        refine mem_ball_zero_iff.2 ?_
        calc ‖θ'‖ = ‖(θ' - θ) + θ‖ := by rw [sub_add_cancel]
          _ ≤ ‖θ' - θ‖ + ‖θ‖ := norm_add_le _ _
          _ < 1 := by linarith⟩
      isCompact_Icc hSp (Icc_mem_nhds (by linarith) (by linarith))
      (maternNoisy_hkl_lin_52v s hs hd4 hσ hd unitCube_bounded hQ cube_tendsto_52v isBounded_closedBall isCompact_Icc
        hSp) hMS
  · intro η hη ηs hηs
    refine P.part2_b_onestep_lin_eta_55g (fun n => n) (cubePt d) σ0sq hσ hU hd hγd cube_tendsto_52v unitCube_bounded
      (fun n j => cubePt_mem j) hIE hη hηs (fun a ω => continuousOn_const) (Tl := fun _ _ => 0) ?_ ?_
    · intro δ hδ
      refine ⟨1, Eventually.of_forall fun n => ?_⟩
      have : {ω : EuclideanSpace ℝ (Fin (C.K n)) | (1 : ℝ) < |‖(0 : Fin (1 + 1) → ℝ)‖|} = ∅ :=
        Set.eq_empty_iff_forall_notMem.2 fun ω hω => by
          have h1 : (1 : ℝ) < |‖(0 : Fin (1 + 1) → ℝ)‖| := hω
          rw [norm_zero, abs_zero] at h1; linarith
      show (Pb C.covData.toExper η n)
        {ω : EuclideanSpace ℝ (Fin (C.K n)) | (1 : ℝ) < |‖(0 : Fin (1 + 1) → ℝ)‖|} ≤ δ
      rw [this, measure_empty]; exact le_of_lt hδ
    · intro i j
      have h0 : AsymptoticStats.ConvP (Pb C.covData.toExper η)
          (fun n (ω : EuclideanSpace ℝ (Fin (C.K n))) => (0 : ℝ)) := by
        intro δ hδ
        refine tendsto_const_nhds.congr fun n => ?_
        have : {ω : EuclideanSpace ℝ (Fin (C.K n)) | δ ≤ |(0 : ℝ)|} = ∅ :=
          Set.eq_empty_iff_forall_notMem.2 fun ω hω => by
            have h1 : δ ≤ |(0 : ℝ)| := hω
            rw [abs_zero] at h1; linarith
        rw [this, measure_empty]
      exact h0.of_abs_le fun n ω => by
        simp only [Matrix.of_apply]; rw [sub_self]

end R55g

end MLEJets.Bridge
end
