import MLEJets.Part2PaperF
import MLEJets.Bridge.P1CorVerifyWitness

/-!
# A witness for `part2_paper_F` (main-text `thm:part2`): a family with a smooth boundary-order score

The family `log f_{θ,η}(ω) = θ v(ω) − 5 log(1+|ω|)` on `ℝ⁴`, `v(ω) = (2+2|ω|²)^{-1}` (the score of `P1CorVerifyWitness`),
one jet coordinate `θ` of order `γ = 2 = d/2` (the boundary order: `|ω|⁴v² → 1/4`), the nuisance `η ∈ ℝ^r` inert,
`U = H' = B̄(0,1)`, `θ₀ = 0`, `η₀ = 0`. Together with the noise variance `σ₀² > 0` the noisy model has the two
coordinates `(θ, σ_ε²)`.

* `wFamily`: the family (`P1ScoreFamily 1 (P2Vec r) 4`).
* `wFamily_nlNondegAt`: `NlNondegAt η` at every `η` (slow variation of `f₀ = (1+|ω|)^{-5}`; the score `v` is smooth
  with `|∇v| ≤ 8(1+|ω|)^{-3}`; `∫_{1≤|ω|≤K'}v² ≥ ¼∫_{1≤|ω|≤K'}(1+|ω|)^{-4}`; the Gram bound with `λ = 1`, `q = 1`).
* `wFamily_boundary`: the boundary-order premise of `part2_paper_F` with `A = 1/4`.
* `part2_paper_F_witness`: every conclusion of `part2_paper_F` for this family on `D = B̄(0,1) ⊆ ℝ⁴`, all premises
  discharged. So the collector is not vacuous (with `q = 1`: the Gram condition `hgr` is trivial for one coordinate).

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.Bridge.Part2Witness

open MeasureTheory Filter Topology Matrix Set Metric GaussianLean GaussianLean.Skeleton GaussianLean.Skeleton.LK
  GaussianLean.R1 MLEJets.Bridge

local notation "E4" => EuclideanSpace ℝ (Fin 4)

variable {r : ℕ}

/-- The log-density `θ v(ω) − 5 log(1+|ω|)`. -/
def wℓ (θ : Fin 1 → ℝ) (_η : P2Vec r) (ω : E4) : ℝ := θ 0 * vB ω - 5 * Real.log (1 + ‖ω‖)

/-- Its `θ`-gradient `v(ω)e₀*`. -/
def wDℓ (ω : E4) : (Fin 1 → ℝ) →L[ℝ] ℝ := vB ω • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0

lemma wDℓ_single (ω : E4) (b : Fin 1) : wDℓ ω (Pi.single b 1) = vB ω := by
  fin_cases b; simp [wDℓ]

lemma wℓ_zero (η : P2Vec r) (ω : E4) : wℓ 0 η ω = bℓ 0 0 ω := by simp [wℓ, bℓ]

lemma exp_wℓ_zero (η : P2Vec r) (ω : E4) : Real.exp (wℓ 0 η ω) = (1 + ‖ω‖) ^ (-(5 : ℝ)) := by
  rw [Real.rpow_def_of_pos (by positivity)]; simp [wℓ]; ring_nf

/-- **The family** (`θ₀ = 0`, `η₀ = 0`, `U = H' = B̄(0,1)`, `C_ℓ = 1`, `γ = 2`, `γ' = 3`, `s = 5`). -/
def wFamily (r : ℕ) : P1ScoreFamily 1 (P2Vec r) 4 where
  ℓ := wℓ
  Dℓ _ _ ω := wDℓ ω
  D2ℓ _ _ _ _ := 0
  Dηℓ _ _ _ := 0
  DηDℓ _ _ _ _ := 0
  θ0 := 0
  η0 := 0
  s := 5
  γ _ := 2
  γ' := 3
  U := Metric.closedBall 0 1
  H' := Metric.closedBall 0 1
  Cℓ := 1
  RU := 1
  RH := 1
  s_gt := by norm_num
  γ_nonneg _ := by norm_num
  γ'_gt := by norm_num
  U_convex := convex_closedBall _ _
  H'_convex := convex_closedBall _ _
  θ0_mem := Metric.mem_closedBall_self zero_le_one
  η0_mem := Metric.mem_closedBall_self zero_le_one
  U_bd θ h := by simpa [dist_eq_norm] using h
  H'_bd η h := by simpa [dist_eq_norm] using h
  Cℓ_nonneg := zero_le_one
  d1 θ η ω := by
    have e : (fun t : Fin 1 → ℝ => wℓ t η ω) = fun t => wDℓ ω t + (-(5 * Real.log (1 + ‖ω‖))) := by
      funext t; simp [wℓ, wDℓ]; ring
    rw [e]; exact (wDℓ ω).hasFDerivAt.add_const _
  d2 a θ η ω := hasFDerivAt_const _ _
  dη θ _ η _ ω := hasFDerivAt_const _ _
  dηd a θ _ η _ ω := hasFDerivAt_const _ _
  meas θ η := by
    unfold wℓ
    exact (measurable_const.mul vB_meas).sub
      (measurable_const.mul (Real.measurable_log.comp (measurable_const.add measurable_norm)))
  measD θ η a := by simp only [wDℓ_single]; exact vB_meas
  even θ η ω := by simp [wℓ, vB_even]
  c0 := 1
  C0 := 1
  c0_pos := one_pos
  lo ω := by rw [exp_wℓ_zero, one_mul]
  hi ω := by rw [exp_wℓ_zero, one_mul]
  b1 θ _ η _ a ω := by
    rw [wDℓ_single, abs_of_pos (vB_pos ω), one_mul]; exact vB_le ω
  b2 θ _ η _ a b ω := by
    have : |((0 : (Fin 1 → ℝ) →L[ℝ] ℝ) (Pi.single b 1))| = 0 := by simp
    refine this.le.trans ?_
    exact mul_nonneg zero_le_one (mul_nonneg (wN_nonneg _ _) (wN_nonneg _ _))
  bη θ _ η _ ω := by
    rw [norm_zero]; exact mul_nonneg zero_le_one (wN_nonneg _ _)
  bηd a θ _ η _ ω := by
    rw [norm_zero]; exact mul_nonneg zero_le_one (mul_nonneg (wN_nonneg _ _) (wN_nonneg _ _))
  locDom θ η := by
    refine ⟨1, one_pos, max (Real.exp (‖θ‖ + 1)) 1, fun t ht ω => ⟨?_, fun a => ?_⟩⟩
    · have ht' : ‖t‖ ≤ ‖θ‖ + 1 := by
        have := norm_le_norm_add_norm_sub' t θ
        rw [Metric.mem_ball, dist_eq_norm] at ht; linarith
      have h0 : |t 0| ≤ ‖θ‖ + 1 := by
        have := norm_le_pi_norm t 0; rw [Real.norm_eq_abs] at this; linarith
      have w1 := (vB_pos ω).le
      have w1' := vB_le_one ω
      have hb : t 0 * vB ω ≤ ‖θ‖ + 1 := by
        calc t 0 * vB ω ≤ |t 0| * vB ω := mul_le_mul_of_nonneg_right (le_abs_self _) w1
          _ ≤ |t 0| * 1 := mul_le_mul_of_nonneg_left w1' (abs_nonneg _)
          _ ≤ ‖θ‖ + 1 := by rw [mul_one]; exact h0
      have e : Real.exp (wℓ t η ω) = Real.exp (t 0 * vB ω) * (1 + ‖ω‖) ^ (-(5 : ℝ)) := by
        rw [Real.rpow_def_of_pos (by positivity), ← Real.exp_add]; unfold wℓ; ring_nf
      rw [e]
      exact mul_le_mul_of_nonneg_right ((Real.exp_le_exp.2 hb).trans (le_max_left _ _)) (by positivity)
    · show |wDℓ ω (Pi.single a 1)| ≤ _
      rw [wDℓ_single, abs_of_pos (vB_pos ω)]
      exact (vB_le_one ω).trans (le_max_right _ _)

lemma wFamily_score (θ : Fin 1 → ℝ) (η : P2Vec r) (ω : E4) (b : Fin 1) :
    (wFamily r).Dℓ θ η ω (Pi.single b 1) = vB ω := wDℓ_single ω b

lemma vB_continuous : Continuous vB := vB_differentiable.continuous

lemma integrableOn_annulus {g : E4 → ℝ} (hg : Continuous g) (K' : ℝ) :
    IntegrableOn g (closedAnnulus 1 K' : Set E4) :=
  hg.continuousOn.integrableOn_compact (closedAnnulus_isCompact _ _)

/-- `(1/4)(1+|ω|)^{-4} ≤ v(ω)²`. -/
lemma quarter_wpow_le_vB_sq (ω : E4) : 1 / 4 * (1 + ‖ω‖) ^ (-(2 * (2 : ℝ))) ≤ vB ω ^ 2 := by
  set x := ‖ω‖
  have hx : 0 ≤ x := norm_nonneg _
  have e : (1 + x) ^ (-(2 * (2 : ℝ))) = ((1 + x) ^ 4)⁻¹ := by
    rw [show -(2 * (2 : ℝ)) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity), Real.rpow_natCast]
  rw [e]
  unfold vB
  have h1 : 2 + 2 * x ^ 2 ≤ 2 * (1 + x) ^ 2 := by nlinarith
  have h2 : (2 + 2 * x ^ 2) ^ 2 ≤ 4 * (1 + x) ^ 4 := by
    have := pow_le_pow_left₀ (by positivity) h1 2
    nlinarith
  rw [inv_pow, show (1 : ℝ) / 4 * ((1 + x) ^ 4)⁻¹ = (4 * (1 + x) ^ 4)⁻¹ by rw [mul_inv]; norm_num]
  exact inv_anti₀ (by positivity) h2

/-- **`NlNondegAt η` for the witness family, at every `η`.** -/
theorem wFamily_nlNondegAt (η : P2Vec r) : (wFamily r).NlNondegAt η := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- slow variation of `f₀ = (1+|ω|)^{-5}` (`b_slow`)
    intro R ε hε
    obtain ⟨ρ, hρ⟩ := b_slow (max R 1) (by positivity) ε hε
    refine ⟨ρ, fun ω ζ hω hζ => ?_⟩
    have h := hρ ω ζ hω (hζ.trans (le_max_left _ _))
    show Real.exp (wℓ 0 η ω) ≤ (1 + ε) * Real.exp (wℓ 0 η (ω + ζ))
    rw [wℓ_zero, wℓ_zero]
    rwa [div_le_iff₀ (Real.exp_pos _)] at h
  · intro b
    have e : (fun ω : E4 => (wFamily r).Dℓ (wFamily r).θ0 η ω (Pi.single b 1)) = vB :=
      funext fun ω => wFamily_score _ _ _ _
    rw [e]; exact vB_differentiable
  · refine ⟨8, fun b ω => ?_⟩
    have e : (fun ω : E4 => (wFamily r).Dℓ (wFamily r).θ0 η ω (Pi.single b 1)) = vB :=
      funext fun ω => wFamily_score _ _ _ _
    rw [e]
    have hg : (wFamily r).γ b + 1 = ((4 : ℕ) : ℝ) / 2 + 1 := by
      show (2 : ℝ) + 1 = _; norm_num
    rw [hg]; exact vB_grad ω
  · refine ⟨1 / 4, by norm_num, Eventually.of_forall fun K' b => ?_⟩
    have e : ∀ ω : E4, (wFamily r).Dℓ (wFamily r).θ0 η ω (Pi.single b 1) ^ 2 = vB ω ^ 2 := fun ω => by
      rw [wFamily_score]
    simp only [e]
    show 1 / 4 * ∫ ω in (closedAnnulus 1 K' : Set E4), (1 + ‖ω‖) ^ (-(2 * (2 : ℝ))) ≤ _
    rw [← integral_const_mul]
    refine setIntegral_mono_on ?_ ?_ (closedAnnulus_measurableSet _ _) fun ω _ => quarter_wpow_le_vB_sq ω
    · exact (integrableOn_annulus (continuous_const.mul
        (Continuous.rpow_const (f := fun ω : E4 => 1 + ‖ω‖) (by fun_prop) fun ω => Or.inl (ne_of_gt (by positivity)))) K')
    · exact integrableOn_annulus (vB_continuous.pow 2) K'
  · refine ⟨1, one_pos, Eventually.of_forall fun K' v => ?_⟩
    simp only [Fin.sum_univ_one, one_mul, mul_pow]
    rw [integral_const_mul]

/-- `U = B̄(0,1)` is a neighbourhood of `θ₀ = 0`. -/
lemma wFamily_U : (wFamily r).U ∈ 𝓝 (wFamily r).θ0 := Metric.closedBall_mem_nhds _ one_pos

/-- **The boundary-order premise of `part2_paper_F`** for the witness: `d ≤ 2γ_J` and
`limsup |ω|⁴ s_J(ω)² ≤ 1/4`. -/
lemma wFamily_boundary :
    ((4 : ℕ) : ℝ) ≤ 2 * (wFamily r).γ 0 ∧
    ∀ ε > 0, ∃ R : ℝ, ∀ ω : E4, R ≤ ‖ω‖ →
      ‖ω‖ ^ 4 * (wFamily r).Dℓ (wFamily r).θ0 (wFamily r).η0 ω (Pi.single 0 1) ^ 2 ≤ 1 / 4 + ε := by
  refine ⟨by show ((4 : ℕ) : ℝ) ≤ 2 * 2; norm_num, fun ε hε => ?_⟩
  obtain ⟨R, hR⟩ := vB_lim ε hε
  refine ⟨R, fun ω hω => ?_⟩
  rw [wFamily_score]
  linarith [(abs_le.1 (hR ω hω)).2]

/-- `D = B̄(0,1) ⊆ ℝ⁴` has positive volume. -/
lemma vol_closedBall_pos : 0 < (volume (closure (closedBall (0 : E4) 1))).toReal := by
  rw [closure_closedBall]
  exact ENNReal.toReal_pos (measure_closedBall_pos _ _ one_pos).ne' measure_closedBall_lt_top.ne

/-- **`part2_paper_F` is not vacuous**: for the witness family on `D = B̄(0,1) ⊆ ℝ⁴`, with any noise variance
`σ₀² > 0`, every premise of `part2_paper_F` is discharged (`NlNondegAt η₀` by `wFamily_nlNondegAt`), so all its
clauses hold; the boundary clause applies to `J = 0` with `A = 1/4` (`wFamily_boundary`). -/
theorem part2_paper_F_witness {σ0sq : ℝ} (hσ : 0 < σ0sq) :
    (wFamily r).NlNondegAt (wFamily r).η0 ∧ (∀ η, (wFamily r).NlNondegAt η) ∧
    ((4 : ℕ) : ℝ) ≤ 2 * (wFamily r).γ 0 ∧
    (∀ ε > 0, ∃ R : ℝ, ∀ ω : E4, R ≤ ‖ω‖ →
      ‖ω‖ ^ 4 * (wFamily r).Dℓ (wFamily r).θ0 (wFamily r).η0 ω (Pi.single 0 1) ^ 2 ≤ 1 / 4 + ε) ∧
    -- the full conclusion of `part2_paper_F`, instantiated
    (let P := wFamily r
     ∀ (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → E4), P1ScoreFamily.QuasiUnif (closedBall (0 : E4) 1) K x →
      Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop →
      ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ J : Fin 1, 2 * P.γ J = (4 : ℕ) →
        c * Real.log ((K n : ℕ) : ℝ) ≤ P2effInfo (P.rawInfo K x σ0sq n) (Fin.castSucc J)) := by
  have hF := (wFamily r).part2_paper_F hσ wFamily_U (by norm_num)
    (fun j => by show (2 : ℝ) * 2 ≤ ((4 : ℕ) : ℝ); norm_num) (wFamily_nlNondegAt _)
    (isBounded_closedBall (x := (0 : E4)) (r := 1)) vol_closedBall_pos
  obtain ⟨hb1, hb2⟩ := wFamily_boundary (r := r)
  exact ⟨wFamily_nlNondegAt _, wFamily_nlNondegAt, hb1, hb2,
    fun K x hQ hK => (hF.2.2.2.1 K x hQ hK).2.2⟩

end MLEJets.Bridge.Part2Witness
