import MLEJets.Bridge.NlRegularAS_56d
import MLEJets.Bridge.PropNlKLPaper_56d

/-!
# `prop:nlregular` (locally regular designs), and the witness for `prop:nlkl`

Paper: `supp/part2.tex`, `ass:nlregular`, `prop:nlregular`: "Propositions `prop:nlorders` and `prop:nlkl` hold for every design
satisfying Assumption `ass:nlregular`, and in particular, almost surely, for independent points with a density bounded above and
below on `D` (for which the assumption holds for all large `n`)."

* **`nlregular_design_56d`**: every design of `ass:nlregular` (`AssNlRegularK_55i`, repeats allowed, `s = 2β₀`);
* **`nlregular_random_56d`**: independent points, almost every realisation;
* **`prop_nlregular_paper_56d`**: the bundle;
* `maternNoisyLocal_nlGlobal_56d`, `nlkl_nonvac_56d`, `nlregular_nonvac_56d`: the hypotheses are satisfiable.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Matrix Set Metric GaussianLean GaussianLean.Skeleton ProbabilityTheory
open NoisyScaleR52v

namespace P1ScoreLocal'

variable {q r d : ℕ} (P : P1ScoreLocal' q (P2Vec r) d)

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **The conclusions of `prop:nlorders` and `prop:nlkl`** for the design `x` (`Kₙ` locations): `vᵀIₙv ≥ c∑_a v_a²J^ε_{n,a}` on the
jet span and `ass:infoeps` (three clauses); and, for every parameter set satisfying `ass:nlglobal`, the two divergence bounds
and `ass:identeps`. -/
def OrdersAndKL_56d (σ0sq : ℝ) (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → E) : Prop :=
  (P.JetInfoLower_53x K x σ0sq ∧ P.InfoEps_53x K x σ0sq) ∧
  ∀ (Θ : Set (Fin q → ℝ)) (H : Set (P2Vec r)) (S : Set ℝ), P.AssNlGlobal_56d σ0sq Θ H S →
    (∃ c C : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ θ ∈ Θ, ∀ σ2 ∈ S,
      c * P.locSq_56d K x σ0sq n θ σ2 - C ≤
        (InformationTheory.klDiv (P.noisyLaw_56d (x n) θ σ2) (P.noisyLaw_56d (x n) P.θ0 σ0sq)).toReal ∧
      c * P.locSq_56d K x σ0sq n θ σ2 - C ≤
        (InformationTheory.klDiv (P.noisyLaw_56d (x n) P.θ0 σ0sq) (P.noisyLaw_56d (x n) θ σ2)).toReal) ∧
    P.AssIdentEps_56d K x σ0sq Θ H S

set_option maxHeartbeats 1000000 in
/-- **`prop:nlregular`, first part**: under `ass:nlnondeg`, for every design in a bounded `D` satisfying `ass:nlregular`. -/
theorem nlregular_design_56d {σ0sq : ℝ} (hσ : 0 < σ0sq) (hd : 1 ≤ d) (hγd : ∀ j, 2 * P.γ j ≤ d) (hnd : P.NlNondegAt_53x)
    {D : Set E} (hD : Bornology.IsBounded D) (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → E) (hK : Tendsto K atTop atTop)
    (hdes : P1ScoreFamily.AssNlRegularK_55i P.s D K x) : P.OrdersAndKL_56d σ0sq K x := by
  refine ⟨?_, fun Θ H S hg => P.nlkl_local_56d hσ hd hγd hnd hg hD K x hK (Or.inr hdes)⟩
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  have hKR : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hK
  -- an extension with `U` a neighbourhood of the truth
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 P.U_open P.θ0 P.θ0_mem
  have hsub : closedBall P.θ0 (δ / 2) ⊆ P.U := (closedBall_subset_ball (by linarith)).trans hball
  obtain ⟨Dr, εm, hεm, hmarg⟩ := (P1ScoreLocal'.toLocal P).exists_retData (isCompact_closedBall P.θ0 (δ / 2))
    (convex_closedBall _ _) hsub (mem_closedBall_self (by positivity))
  have hU : Dr.W ∈ 𝓝 P.θ0 := by
    refine Filter.mem_of_superset (Metric.ball_mem_nhds P.θ0 hεm) fun θ hθ => ?_
    exact hmarg P.θ0 (mem_closedBall_self (by positivity)) θ (by rw [← dist_eq_norm]; exact hθ)
  have hnd' := (P.nlNondegAt_ext_53x Dr one_pos).2 hnd
  have hJL := (Dr.extend 1 one_pos).jetInfoLower_locreg_55i hσ hU hd hγd hnd' hD hdes hKR
  have hIE := (Dr.extend 1 one_pos).infoEpsJet_locreg_55i hσ hU hd hγd hnd' hD hdes hKR
  have hee := (Dr.extend 1 one_pos).rawInfo_ee_tendsto K x σ0sq hσ hD hdes.1 hKR
  rw [P.rawInfo_ext_53x K x σ0sq Dr one_pos] at hee
  refine ⟨(P.jetInfoLower_ext_53x K x σ0sq Dr one_pos).1 hJL,
    (P.infoEpsJet_ext_53x K x σ0sq Dr one_pos).1 hIE, 1 / (4 * σ0sq ^ 2), by positivity, ?_⟩
  filter_upwards [hee.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
    hKR.eventually_gt_atTop 0] with n hn hKn
  have hν : 0 < ((K n : ℕ) : ℝ) / (2 * σ0sq ^ 2) := by positivity
  rw [lt_div_iff₀ hν] at hn
  have : 1 / (4 * σ0sq ^ 2) * (K n : ℝ) = 1 / 2 * ((K n : ℝ) / (2 * σ0sq ^ 2)) := by field_simp; ring
  linarith

variable {Ω : Type*} [MeasurableSpace Ω] {ℙr : Measure Ω} [IsProbabilityMeasure ℙr]

/-- **`prop:nlregular`, second part**: for each `n` let the design be `n` independent points with a density `ρ`, `c ≤ ρ ≤ C` on the
bounded set `D` with nonempty interior (`X n i = Y i`: the first `n` points of one sequence). For almost every realisation the
sequence of designs satisfies `ass:nlregular`, and `prop:nlorders` and `prop:nlkl` hold for it. -/
theorem nlregular_random_56d {σ0sq : ℝ} (hσ : 0 < σ0sq) (hd : 1 ≤ d) (hγd : ∀ j, 2 * P.γ j ≤ d) (hnd : P.NlNondegAt_53x)
    {D : Set E} (hD : Bornology.IsBounded D) (hDm : MeasurableSet D) (hDi : (interior D).Nonempty)
    {ρ : E → ℝ} (hρm : Measurable ρ) {c C : ℝ} (hc : 0 < c) (hρ : ∀ x ∈ D, c ≤ ρ x ∧ ρ x ≤ C)
    {X : ℕ → ℕ → Ω → E} (hind : ∀ n, iIndepFun (X n) ℙr) (hm : ∀ n i, Measurable (X n i))
    (hlaw : ∀ n i, ℙr.map (X n i) = (volume.restrict D).withDensity fun x => ENNReal.ofReal (ρ x)) :
    ∀ᵐ ω ∂ℙr, P1ScoreFamily.AssNlRegularK_55i P.s D (fun n => n) (fun n (j : Fin n) => X n j ω) ∧
      P.OrdersAndKL_56d σ0sq (fun n => n) (fun n (j : Fin n) => X n j ω) := by
  filter_upwards [assNlRegularK_ae_56d hd P.s_gt hDm hDi hρm hc hρ hind hm hlaw] with ω hω
  exact ⟨hω, P.nlregular_design_56d hσ hd hγd hnd hD _ _ tendsto_id hω⟩

end P1ScoreLocal'

/-! ### Witnesses -/

set_option maxHeartbeats 1000000 in
/-- **`ass:nlglobal` holds for the Matérn family with noise** (`d ≤ 3`, `log f = τ − (s/2)log(e^η + |ω|²)`), `Θ = [−½,½]`,
`H = {η₀}`, `S = [σ₀²/2, 2σ₀²]`. -/
theorem maternNoisyLocal_nlGlobal_56d {d : ℕ} (s : ℝ) (hs : (d : ℝ) < s) (hd4 : (d : ℝ) < 4) {σ0sq : ℝ} (hσ : 0 < σ0sq) :
    (maternNoisyLocal_52v s hs hd4).AssNlGlobal_56d σ0sq (Icc (fun _ => -(1 / 2)) fun _ => 1 / 2)
      {(maternNoisyLocal_52v s hs hd4).η0} (Icc (σ0sq / 2) (2 * σ0sq)) := by
  set P := maternNoisyLocal_52v s hs hd4
  have hθ0 : P.θ0 = 0 := rfl
  have hℓ : ∀ θ η ω, P.ℓ θ η ω = P.ℓ P.θ0 η ω + (θ 0 - P.θ0 0) := maternNoisy_scale_52v s hs hd4
  have hsc : ∀ θ η ω b, P.Dℓ θ η ω (Pi.single b 1) = 1 := maternNoisy_score_52v s hs hd4
  have hγ : ∀ a, P.γ a = 0 := fun _ => rfl
  have hΘU : Icc (fun _ : Fin 1 => -(1 / 2 : ℝ)) (fun _ => 1 / 2) ⊆ P.U := fun θ hθ => by
    show θ ∈ ball (0 : Fin 1 → ℝ) 1
    rw [mem_ball_zero_iff]
    refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)).2 fun i => ?_) (by norm_num)
    rw [Real.norm_eq_abs, abs_le]; exact ⟨hθ.1 i, hθ.2 i⟩
  refine ⟨⟨⟨_, _, rfl⟩, ?_, hΘU, isCompact_singleton, convex_singleton _, Or.inr rfl, rfl,
    singleton_subset_iff.2 P.η0_mem, isCompact_Icc, fun t ht => ?_, Icc_mem_nhds (by linarith) (by linarith)⟩,
    fun θ _ ω _ => ?_, fun θ _ a ω _ => ?_, ⟨0, fun θ _ a ω _ => ?_⟩, Real.exp (-1), Real.exp_pos _, 0,
    Eventually.of_forall fun K' θ hθ => ?_⟩
  · rw [hθ0]
    refine Filter.mem_of_superset (Metric.ball_mem_nhds (0 : Fin 1 → ℝ) (by norm_num : (0 : ℝ) < 1 / 2)) fun θ hθ => ?_
    have h1 : ∀ i, |θ i| ≤ 1 / 2 := fun i => (norm_le_pi_norm θ i).trans (mem_ball_zero_iff.1 hθ).le
    exact ⟨fun i => (abs_le.1 (h1 i)).1, fun i => (abs_le.1 (h1 i)).2⟩
  · exact lt_of_lt_of_le (by positivity : (0 : ℝ) < σ0sq / 2) ht.1
  · show DifferentiableAt ℝ (fun ω : EuclideanSpace ℝ (Fin d) => mℓ_52v s θ P.η0 ω) ω
    unfold mℓ_52v
    have h1 : DifferentiableAt ℝ (fun ω : EuclideanSpace ℝ (Fin d) => Real.exp (P.η0 0) + ‖ω‖ ^ 2) ω :=
      (differentiableAt_const _).add (differentiableAt_id.norm_sq ℝ)
    exact (differentiableAt_const _).sub ((h1.log (by positivity)).const_mul _)
  · simp only [hsc]; exact differentiableAt_const _
  · simp only [hsc]; simp
  · have hr : ∀ ω, Real.exp (P.ℓ θ P.η0 ω) / Real.exp (P.ℓ P.θ0 P.η0 ω) - 1 = Real.exp (θ 0) - 1 := fun ω => by
      rw [← Real.exp_sub, hℓ θ, hθ0]; simp
    have ht : |θ 0| ≤ 1 / 2 := abs_le.2 ⟨hθ.1 0, hθ.2 0⟩
    have h1 := abs_exp_sub_one_ge_52v ht
    have h2 : Real.exp (-1) * θ 0 ^ 2 ≤ (Real.exp (θ 0) - 1) ^ 2 := by
      have h3 := pow_le_pow_left₀ (by positivity) h1 2
      rw [mul_pow, sq_abs, sq_abs, ← Real.exp_nat_mul] at h3
      refine le_trans (le_of_eq ?_) h3
      norm_num
    simp only [hr]
    simp only [hγ, Fin.sum_univ_one, hθ0, Pi.zero_apply, sub_zero, neg_zero, Real.rpow_zero, one_pow]
    rw [integral_const, integral_const, smul_eq_mul, smul_eq_mul, mul_one, ← mul_assoc]
    refine (mul_le_mul_of_nonneg_right h2 measureReal_nonneg).trans (le_of_eq (mul_comm _ _))

/-- **`prop:nlkl` is not vacuous**: Matérn family with noise, `d ≤ 3`, cube grid. -/
theorem nlkl_nonvac_56d {d : ℕ} (s : ℝ) (hs : (d : ℝ) < s) (hd4 : (d : ℝ) < 4) (hd : 1 ≤ d) {σ0sq : ℝ} (hσ : 0 < σ0sq) :
    (maternNoisyLocal_52v s hs hd4).AssIdentEps_56d (fun n => n) (MLEJets.Part1Lower.cubePt d) σ0sq
      (Icc (fun _ => -(1 / 2)) fun _ => 1 / 2) {(maternNoisyLocal_52v s hs hd4).η0} (Icc (σ0sq / 2) (2 * σ0sq)) :=
  ((maternNoisyLocal_52v s hs hd4).prop_nlkl_paper_56d hσ hd (fun j => by show 2 * (0 : ℝ) ≤ d; simp)
    (maternNoisyLocal_nlNondeg_53x s hs hd4) (maternNoisyLocal_nlGlobal_56d s hs hd4 hσ)
    MLEJets.Part1Lower.unitCube_bounded _ _ tendsto_id (cube_quasiUnifK2_52v hd)).2

/-- **`prop:nlregular` is not vacuous**: independent uniform points on the unit ball exist, so there is a design satisfying
`ass:nlregular`, and the Matérn family satisfies the conclusions for it, `ass:identeps` included. -/
theorem nlregular_nonvac_56d {d : ℕ} (s : ℝ) (hs : (d : ℝ) < s) (hd4 : (d : ℝ) < 4) (hd : 1 ≤ d) {σ0sq : ℝ} (hσ : 0 < σ0sq) :
    ∃ x : ∀ n : ℕ, Fin n → EuclideanSpace ℝ (Fin d),
      P1ScoreFamily.AssNlRegularK_55i s (closedBall 0 1) (fun n => n) x ∧
      (maternNoisyLocal_52v s hs hd4).OrdersAndKL_56d σ0sq (fun n => n) x ∧
      (maternNoisyLocal_52v s hs hd4).AssIdentEps_56d (fun n => n) x σ0sq
        (Icc (fun _ => -(1 / 2)) fun _ => 1 / 2) {(maternNoisyLocal_52v s hs hd4).η0} (Icc (σ0sq / 2) (2 * σ0sq)) := by
  set D : Set (EuclideanSpace ℝ (Fin d)) := closedBall 0 1
  have hv0 : volume D ≠ 0 := (measure_closedBall_pos volume _ one_pos).ne'
  have hvT : volume D ≠ ⊤ := measure_closedBall_lt_top.ne
  set c : ℝ := (volume D).toReal⁻¹
  have hc : 0 < c := inv_pos.2 (ENNReal.toReal_pos hv0 hvT)
  set ν : Measure (EuclideanSpace ℝ (Fin d)) := (volume.restrict D).withDensity fun _ => ENNReal.ofReal c
  have hν : IsProbabilityMeasure ν := ⟨by
    simp only [ν, withDensity_const, Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
    rw [ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos hv0 hvT), ENNReal.ofReal_toReal hvT, ENNReal.inv_mul_cancel hv0 hvT]⟩
  set Pr : Measure (ℕ → EuclideanSpace ℝ (Fin d)) := Measure.infinitePi fun _ => ν
  have hind : iIndepFun (fun (i : ℕ) (ω : ℕ → EuclideanSpace ℝ (Fin d)) => ω i) Pr :=
    iIndepFun_infinitePi (P := fun _ : ℕ => ν) (X := fun _ => id) (fun _ => measurable_id)
  have hlaw : ∀ i : ℕ, Pr.map (fun ω => ω i) = ν := fun i => Measure.infinitePi_map_eval (μ := fun _ : ℕ => ν) i
  have h := (maternNoisyLocal_52v s hs hd4).nlregular_random_56d (ℙr := Pr) hσ hd
    (fun j => by show 2 * (0 : ℝ) ≤ d; simp) (maternNoisyLocal_nlNondeg_53x s hs hd4) isBounded_closedBall
    isClosed_closedBall.measurableSet ⟨0, ball_subset_interior_closedBall (mem_ball_self one_pos)⟩
    (measurable_const (a := c)) hc (fun x _ => ⟨le_rfl, le_rfl⟩) (X := fun _ i ω => ω i) (fun _ => hind)
    (fun _ i => measurable_pi_apply i) (fun _ i => hlaw i)
  obtain ⟨ω, h1, h2⟩ := h.exists
  exact ⟨_, h1, h2, (h2.2 _ _ _ (maternNoisyLocal_nlGlobal_56d s hs hd4 hσ)).2⟩

/-- **`prop:nlregular`** (bundle; clause → declaration):
* `prop:nlorders` and `prop:nlkl` on every design satisfying `ass:nlregular` → `P1ScoreLocal'.nlregular_design_56d`;
* almost surely for independent points with a density bounded above and below on `D`, and the assumption holds for them →
  `P1ScoreLocal'.nlregular_random_56d` (from `AsymptoticStats.RandomDesign.nliid_ae_56d`, `assNlRegularK_ae_56d`);
* non-vacuity → `nlregular_nonvac_56d`. -/
theorem prop_nlregular_paper_56d :
    (type_of% @P1ScoreLocal'.nlregular_design_56d) ∧ (type_of% @P1ScoreLocal'.nlregular_random_56d) ∧
    (type_of% @assNlRegularK_ae_56d) ∧ (type_of% @nlregular_nonvac_56d) :=
  ⟨@P1ScoreLocal'.nlregular_design_56d, @P1ScoreLocal'.nlregular_random_56d, @assNlRegularK_ae_56d,
    @nlregular_nonvac_56d⟩

end MLEJets.Bridge
end
