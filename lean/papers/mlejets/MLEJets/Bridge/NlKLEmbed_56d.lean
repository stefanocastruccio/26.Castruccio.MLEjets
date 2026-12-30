import MLEJets.Bridge.NlDesign_55f
import MLEJets.Bridge.Part2LocReg_55i

/-!
# a family with known smoothness inside the family with the smoothness as a coordinate

Paper: `supp/part2.tex`, `prop:nlkl` (the smoothness is known). The test-vector machinery for general designs with noise
((ID1), `Id1At_55f`) is stated for `NlBetaFamily`. A `P1ScoreFamily` with `s = 2β₀` is the restriction to `β = β₀`, `τ' = 0` of

`ℓ'(ϑ, τ', β) = ℓ(ϑ) + τ' − (b(β) − β₀)·2log(1+|ω|)`, `b(β) = β₀ + δ sin((β−β₀)/δ)`, `δ = (s−d)/4`

(`b` keeps the exponent above `d/2` at every parameter value).

* `P1ScoreFamily.toBeta_56d`: the family; `toBeta_ell_56d`: `ℓ' = ℓ` on `τ' = 0`, `β = β₀`;
* `NlDesign_56d`: the design hypothesis of `prop:nlorders`, or `ass:nlregular`; `lprDesign_56d`: either gives `LprDesign_55f`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.Bridge.P1ScoreFamily

open MeasureTheory Filter Topology Matrix Set Metric GaussianLean GaussianLean.Skeleton GaussianLean.Skeleton.LK
  GaussianLean.R1 GaussianLean.Taper MLEJets.NlMass MLEJets.Part1Lower MLEJets.NlBeta

variable {q r d : ℕ} (P : P1ScoreFamily q (P2Vec r) d)

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The jet coordinates among `q + 2`. -/
def jetsL_56d (q : ℕ) : (Fin (q + 2) → ℝ) →L[ℝ] (Fin q → ℝ) :=
  ContinuousLinearMap.pi fun a => ContinuousLinearMap.proj a.castSucc.castSucc

lemma jetsL_apply_56d (v : Fin (q + 2) → ℝ) (a : Fin q) : jetsL_56d q v a = v a.castSucc.castSucc := rfl

lemma jetsL_norm_le_56d (v : Fin (q + 2) → ℝ) : ‖jetsL_56d q v‖ ≤ ‖v‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg v)).2 fun a => norm_le_pi_norm v _

/-- The clamp `δ = (s−d)/4`. -/
def clamp_56d : ℝ := (P.s - d) / 4

lemma clamp_pos_56d : 0 < P.clamp_56d := by unfold clamp_56d; linarith [P.s_gt]

/-- `δ sin((β−β₀)/δ)`. -/
def bdev_56d (b : ℝ) : ℝ := P.clamp_56d * Real.sin ((b - P.s / 2) / P.clamp_56d)

lemma bdev_zero_56d : P.bdev_56d (P.s / 2) = 0 := by simp [bdev_56d]

lemma abs_bdev_le_56d (b : ℝ) : |P.bdev_56d b| ≤ P.clamp_56d := by
  rw [bdev_56d, abs_mul, abs_of_pos P.clamp_pos_56d]
  exact mul_le_of_le_one_right P.clamp_pos_56d.le (Real.abs_sin_le_one _)

lemma hasDerivAt_bdev_56d (b : ℝ) :
    HasDerivAt P.bdev_56d (Real.cos ((b - P.s / 2) / P.clamp_56d)) b := by
  have h := ((((hasDerivAt_id b).sub_const (P.s / 2)).div_const P.clamp_56d).sin).const_mul P.clamp_56d
  refine h.congr_deriv ?_
  have := P.clamp_pos_56d.ne'
  simp only [id]; field_simp

/-- The extended log density. -/
def ellB_56d (ϑ : Fin (q + 2) → ℝ) (η : P2Vec r) (ω : E) : ℝ :=
  P.ℓ (jetsL_56d q ϑ) η ω + ϑ (Fin.last (q + 1)) -
    P.bdev_56d (ϑ (Fin.last q).castSucc) * (2 * Real.log (1 + ‖ω‖))

/-- Its derivative in the parameter. -/
def DellB_56d (ϑ : Fin (q + 2) → ℝ) (η : P2Vec r) (ω : E) : (Fin (q + 2) → ℝ) →L[ℝ] ℝ :=
  (P.Dℓ (jetsL_56d q ϑ) η ω).comp (jetsL_56d q) + ContinuousLinearMap.proj (Fin.last (q + 1)) -
    (2 * Real.log (1 + ‖ω‖)) • (Real.cos ((ϑ (Fin.last q).castSucc - P.s / 2) / P.clamp_56d) •
      (ContinuousLinearMap.proj (Fin.last q).castSucc : (Fin (q + 2) → ℝ) →L[ℝ] ℝ))

lemma hasFDerivAt_ellB_56d (ϑ : Fin (q + 2) → ℝ) (η : P2Vec r) (ω : E) :
    HasFDerivAt (fun t => P.ellB_56d t η ω) (P.DellB_56d ϑ η ω) ϑ := by
  have h1 := (P.d1 (jetsL_56d q ϑ) η ω).comp ϑ (jetsL_56d q).hasFDerivAt
  have h2 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (q + 2) => ℝ) (Fin.last (q + 1))).hasFDerivAt (x := ϑ)
  have h3 := (P.hasDerivAt_bdev_56d (ϑ (Fin.last q).castSucc)).comp_hasFDerivAt ϑ
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (q + 2) => ℝ) (Fin.last q).castSucc).hasFDerivAt
  exact (h1.add h2).sub (h3.mul_const _)

lemma DellB_apply_56d (ϑ : Fin (q + 2) → ℝ) (η : P2Vec r) (ω : E) (v : Fin (q + 2) → ℝ) :
    P.DellB_56d ϑ η ω v = P.Dℓ (jetsL_56d q ϑ) η ω (jetsL_56d q v) + v (Fin.last (q + 1)) -
      (2 * Real.log (1 + ‖ω‖)) * (Real.cos ((ϑ (Fin.last q).castSucc - P.s / 2) / P.clamp_56d) *
        v (Fin.last q).castSucc) := rfl

lemma jetsL_single_last_56d : jetsL_56d q (Pi.single (Fin.last (q + 1)) 1) = 0 := by
  funext a; rw [jetsL_apply_56d]
  exact Pi.single_eq_of_ne (Fin.castSucc_ne_last _) _

lemma jetsL_single_beta_56d : jetsL_56d q (Pi.single (Fin.last q).castSucc 1) = 0 := by
  funext a; rw [jetsL_apply_56d]
  refine Pi.single_eq_of_ne (fun h => ?_) _
  exact Fin.castSucc_ne_last a (Fin.castSucc_injective _ h)

lemma jetsL_single_jet_56d (a : Fin q) : jetsL_56d q (Pi.single a.castSucc.castSucc 1) = Pi.single a 1 := by
  funext b; rw [jetsL_apply_56d]
  by_cases h : b = a
  · subst h; simp
  · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne]
    exact fun h' => h (Fin.castSucc_injective _ (Fin.castSucc_injective _ h'))

lemma DellB_tau_56d (ϑ : Fin (q + 2) → ℝ) (η : P2Vec r) (ω : E) :
    P.DellB_56d ϑ η ω (Pi.single (Fin.last (q + 1)) 1) = 1 := by
  have h : (Pi.single (Fin.last (q + 1)) (1 : ℝ) : Fin (q + 2) → ℝ) (Fin.last q).castSucc = 0 :=
    Pi.single_eq_of_ne (Fin.castSucc_ne_last _) _
  rw [DellB_apply_56d]
  simp [h, jetsL_single_last_56d]

lemma DellB_beta_56d (ϑ : Fin (q + 2) → ℝ) (η : P2Vec r) (ω : E) :
    P.DellB_56d ϑ η ω (Pi.single (Fin.last q).castSucc 1) =
      -(2 * Real.log (1 + ‖ω‖) * Real.cos ((ϑ (Fin.last q).castSucc - P.s / 2) / P.clamp_56d)) := by
  have h : (Pi.single (Fin.last q).castSucc (1 : ℝ) : Fin (q + 2) → ℝ) (Fin.last (q + 1)) = 0 :=
    Pi.single_eq_of_ne (Fin.castSucc_ne_last _).symm _
  rw [DellB_apply_56d]
  simp [h, jetsL_single_beta_56d]

lemma DellB_jet_56d (ϑ : Fin (q + 2) → ℝ) (η : P2Vec r) (ω : E) (a : Fin q) :
    P.DellB_56d ϑ η ω (Pi.single a.castSucc.castSucc 1) = P.Dℓ (jetsL_56d q ϑ) η ω (Pi.single a 1) := by
  have h : (Pi.single a.castSucc.castSucc (1 : ℝ) : Fin (q + 2) → ℝ) (Fin.last (q + 1)) = 0 :=
    Pi.single_eq_of_ne (Fin.castSucc_ne_last _).symm _
  have h' : (Pi.single a.castSucc.castSucc (1 : ℝ) : Fin (q + 2) → ℝ) (Fin.last q).castSucc = 0 :=
    Pi.single_eq_of_ne (fun h => Fin.castSucc_ne_last a (Fin.castSucc_injective _ h).symm) _
  rw [DellB_apply_56d]
  simp [h, jetsL_single_jet_56d, h']

/-- The truth: the jets of `P`, `β = s/2`, `τ' = 0`. -/
def th0B_56d (θ : Fin q → ℝ) : Fin (q + 2) → ℝ :=
  Fin.snoc (α := fun _ => ℝ) (Fin.snoc (α := fun _ => ℝ) θ (P.s / 2)) 0

lemma th0B_jets_56d (θ : Fin q → ℝ) : jetsL_56d q (P.th0B_56d θ) = θ := by
  funext a; simp [jetsL_apply_56d, th0B_56d]

lemma th0B_beta_56d (θ : Fin q → ℝ) : P.th0B_56d θ (Fin.last q).castSucc = P.s / 2 := by simp [th0B_56d]

lemma th0B_tau_56d (θ : Fin q → ℝ) : P.th0B_56d θ (Fin.last (q + 1)) = 0 := by simp [th0B_56d]

lemma ellB_th0B_56d (θ : Fin q → ℝ) (η : P2Vec r) (ω : E) : P.ellB_56d (P.th0B_56d θ) η ω = P.ℓ θ η ω := by
  simp [ellB_56d, th0B_jets_56d, th0B_beta_56d, th0B_tau_56d, bdev_zero_56d]

lemma locDomB_56d (ϑ : Fin (q + 2) → ℝ) (η : P2Vec r) : ∃ ε > 0, ∃ K s' : ℝ, (d : ℝ) < s' ∧ ∀ t ∈ ball ϑ ε, ∀ ω : E,
    Real.exp (P.ellB_56d t η ω) ≤ K * (1 + ‖ω‖) ^ (-s') ∧
      ∀ a, |P.DellB_56d t η ω (Pi.single a 1)| ≤ K * (1 + Real.log (1 + ‖ω‖)) := by
  obtain ⟨ε, hε, K, hK⟩ := P.locDom (jetsL_56d q ϑ) η
  have hK0 : 0 < K := by
    have h := (Real.exp_pos _).trans_le (hK _ (mem_ball_self hε) 0).1
    exact pos_of_mul_pos_left h (by positivity)
  have hδ := P.clamp_pos_56d
  set T := |ϑ (Fin.last (q + 1))| + 1
  have hT : 1 ≤ Real.exp T := Real.one_le_exp (by positivity)
  refine ⟨min ε 1, lt_min hε one_pos, K * Real.exp T + 2, P.s - 2 * P.clamp_56d, ?_, fun t ht ω => ⟨?_, fun a => ?_⟩⟩
  · unfold clamp_56d; linarith [P.s_gt]
  all_goals
    have hω : 0 ≤ ‖ω‖ := norm_nonneg ω
    have hlog : 0 ≤ Real.log (1 + ‖ω‖) := Real.log_nonneg (by linarith)
    have htb : jetsL_56d q t ∈ ball (jetsL_56d q ϑ) ε := by
      rw [mem_ball, dist_eq_norm, ← map_sub]
      refine (jetsL_norm_le_56d _).trans_lt ?_
      rw [mem_ball, dist_eq_norm] at ht
      exact ht.trans_le (min_le_left _ _)
    obtain ⟨h1, h2⟩ := hK _ htb ω
  · have hτ : t (Fin.last (q + 1)) ≤ T := by
      have h3 := norm_le_pi_norm (t - ϑ) (Fin.last (q + 1))
      rw [mem_ball, dist_eq_norm] at ht
      have h4 := h3.trans (ht.le.trans (min_le_right _ _))
      rw [Pi.sub_apply, Real.norm_eq_abs] at h4
      have := le_abs_self (t (Fin.last (q + 1)) - ϑ (Fin.last (q + 1)))
      have := le_abs_self (ϑ (Fin.last (q + 1)))
      simp only [T]; linarith
    have hb : -(P.bdev_56d (t (Fin.last q).castSucc) * (2 * Real.log (1 + ‖ω‖))) ≤
        Real.log (1 + ‖ω‖) * (2 * P.clamp_56d) := by
      have := (abs_le.1 (P.abs_bdev_le_56d (t (Fin.last q).castSucc))).1
      nlinarith
    have hp : (0 : ℝ) < 1 + ‖ω‖ := by linarith
    calc Real.exp (P.ellB_56d t η ω) ≤ Real.exp (P.ℓ (jetsL_56d q t) η ω + T + Real.log (1 + ‖ω‖) * (2 * P.clamp_56d)) := by
          refine Real.exp_le_exp.2 ?_; unfold ellB_56d; linarith
      _ = Real.exp (P.ℓ (jetsL_56d q t) η ω) * Real.exp T * (1 + ‖ω‖) ^ (2 * P.clamp_56d) := by
          rw [Real.exp_add, Real.exp_add, Real.rpow_def_of_pos hp]
      _ ≤ K * (1 + ‖ω‖) ^ (-P.s) * Real.exp T * (1 + ‖ω‖) ^ (2 * P.clamp_56d) := by gcongr
      _ = K * Real.exp T * (1 + ‖ω‖) ^ (-(P.s - 2 * P.clamp_56d)) := by
          rw [show -(P.s - 2 * P.clamp_56d) = -P.s + 2 * P.clamp_56d by ring, Real.rpow_add hp]; ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · have hKT : K ≤ K * Real.exp T := le_mul_of_one_le_right hK0.le hT
    induction a using Fin.lastCases with
    | last => rw [P.DellB_tau_56d, abs_one]; nlinarith
    | cast a =>
      induction a using Fin.lastCases with
      | last =>
        rw [P.DellB_beta_56d, abs_neg, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * Real.log (1 + ‖ω‖))]
        have := Real.abs_cos_le_one ((t (Fin.last q).castSucc - P.s / 2) / P.clamp_56d)
        have := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 2 * Real.log (1 + ‖ω‖))
        nlinarith
      | cast a => rw [P.DellB_jet_56d]; refine (h2 a).trans ?_; nlinarith

/-- **The family with the smoothness as a coordinate that contains `P`.** -/
def toBeta_56d : NlBetaFamily (q + 2) r d where
  ℓ := P.ellB_56d
  Dℓ := P.DellB_56d
  ϑ0 := P.th0B_56d P.θ0
  η0 := P.η0
  iτ := Fin.last (q + 1)
  iβ := (Fin.last q).castSucc
  τβ := (Fin.castSucc_ne_last _).symm
  β0 := P.s / 2
  β0_eq := P.th0B_beta_56d _
  dim_lt := by linarith [P.s_gt]
  d1 := P.hasFDerivAt_ellB_56d
  meas θ η := ((P.meas _ _).add_const _).sub (((measurable_const.add measurable_norm).log.const_mul _).const_mul _)
  measD θ η a := by
    induction a using Fin.lastCases with
    | last => simp only [P.DellB_tau_56d]; exact measurable_const
    | cast a =>
      induction a using Fin.lastCases with
      | last =>
        simp only [P.DellB_beta_56d]
        exact (((measurable_const.add measurable_norm).log.const_mul _).mul_const _).neg
      | cast a => simp only [P.DellB_jet_56d]; exact P.measD _ _ a
  even θ η ω := by simp only [ellB_56d, norm_neg, P.even]
  c0 := P.c0
  C0 := P.C0
  c0_pos := P.c0_pos
  lo ω := by rw [P.ellB_th0B_56d, mul_div_cancel₀ _ two_ne_zero]; exact P.lo ω
  hi ω := by rw [P.ellB_th0B_56d, mul_div_cancel₀ _ two_ne_zero]; exact P.hi ω
  score_τ := P.DellB_tau_56d
  Cβ := 0
  score_β ω := by rw [P.DellB_beta_56d, P.th0B_beta_56d]; simp
  locDom := P.locDomB_56d

lemma toBeta_f0_56d : P.toBeta_56d.f0 = fun ω => Real.exp (P.ℓ P.θ0 P.η0 ω) :=
  funext fun ω => congrArg Real.exp (P.ellB_th0B_56d _ _ ω)

/-! ### The design -/

/-- **The designs of `prop:nlorders` or of `ass:nlregular`** (`s = 2β₀`): locations in `D`, counted with multiplicity, with
fill distance `O(n^{-1/d})` on a set with nonempty interior, or locally regular. -/
def NlDesign_56d (s : ℝ) (D : Set E) (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → E) : Prop :=
  QuasiUnifK2 D K x ∨ AssNlRegularK_55i s D K x

lemma NlDesign_56d.mem {s : ℝ} {D : Set E} {K : ℕ → ℕ} {x : ∀ n, Fin (K n) → E} (h : NlDesign_56d s D K x) :
    ∀ n j, x n j ∈ D := h.elim (fun h => h.1) fun h => h.1

theorem lprDesign_56d (hd : 1 ≤ d) {s : ℝ} (hs : (d : ℝ) < s) {D : Set E} {K : ℕ → ℕ} {x : ∀ n, Fin (K n) → E}
    (hK : Tendsto K atTop atTop) (h : NlDesign_56d s D K x) : LprDesign_55f (s / 2) (s / 2 - 1) K x := by
  have e : 2 * (s / 2) = s := by ring
  rcases h with h | ⟨h1, m, h2, h3, h4, h5⟩
  · exact lprDesign_of_quasiUnif_55f hd _ (by linarith) hK h
  · exact lprDesign_of_nlRegular_55f hd hK ⟨h1, m, h2, by linarith, by linarith, by rw [e]; exact h4, h5⟩

end MLEJets.Bridge.P1ScoreFamily
end
