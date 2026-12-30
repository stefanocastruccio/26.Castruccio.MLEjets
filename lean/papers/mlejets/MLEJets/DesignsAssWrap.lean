import MLEJets.DesignsPaper
import GaussianLean.Tapers.SlowLogGrad

/-!
# From the paper's assumptions to `gd-ass:boundary` (`BoundaryScoreAss`, `BoundaryDensityAss`)

The proof of `M-thm:designs` (supp/part1.tex) starts: "Assumptions `ass:ellip` and `ass:score` (with
`|∇_ω log f| ≤ Cw_1`) give Assumption `ass:tr-density` at the truth", and for (ii) at the boundary order invokes
`gd-thm:lower`, "whose Assumption `gd-ass:boundary` is the hypothesis of (ii) at the boundary order". Here:

* `AssEllipP` is `ass:ellip` at the truth (`β₀ > d/2`, `f` even and continuous, `c(1+|ω|)^{-2β₀} ≤ f ≤ C(1+|ω|)^{-2β₀}`);
* `AssScoreRegjet` is `ass:score`(a) at the truth for the jet score symbols `s_a = ∂_{θ_a} log f` (`|s_a| ≤ Cw_{γ_a}`,
  `ω`-gradients smaller by the factor `w_1`) together with `ass:regjet` (`|∂_{ω_k} log f| ≤ C/(1+|ω|)`,
  `s_a² ~ A_a|ω|^{-2γ_a}` with `A_a > 0`);
* `boundaryDensityAss_of_paper`: `ass:ellip` + slow variation ⟹ `BoundaryDensityAss` (`gd-ass:boundary`, density part);
* `boundaryScoreAss_of_paper`: `ass:score`(a) + `ass:regjet` + "of lower order" (`γ_a < d/2`, `a ≠ J`) + "cannot be
  confused with it asymptotically" (the normalised Gram condition, the only clause of `gd-ass:boundary` not implied by
  `ass:score`/`ass:regjet`, and which the main-text statement of thm:designs (ii) states as its proviso) ⟹
  `BoundaryScoreAss` (`b_a(K) ≥ cK^{d/2-γ_a}` from `A_a > 0`, as in the proof of `M-thm:designs`).
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.Part1Lower

open Filter Topology MeasureTheory Set GaussianLean GaussianLean.R1 Metric

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **`ass:ellip`** at the truth. -/
structure AssEllipP (d : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ) (β : ℝ) : Prop where
  beta : (d : ℝ) / 2 < β
  even : ∀ ω, f (-ω) = f ω
  cont : Continuous f
  bounds : ∃ c C, 0 < c ∧ ∀ ω, c * (1 + ‖ω‖) ^ (-(2 * β)) ≤ f ω ∧ f ω ≤ C * (1 + ‖ω‖) ^ (-(2 * β))

/-- **`ass:score`(a) at the truth for the jet score symbols, and `ass:regjet`**: `|s_a| ≤ Cw_{γ_a}`, `s_a`
differentiable in `ω` with gradient `≤ Cw_{γ_a}w_1`; `log f` varies slowly in frequency
(`|∂_{ω_k} log f| ≤ C/(1+|ω|)`); `s_a(ω)² ~ A_a|ω|^{-2γ_a}`, `A_a > 0`. -/
structure AssScoreRegjet (d q : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ) (s : Fin q → EuclideanSpace ℝ (Fin d) → ℝ)
    (γ A : Fin q → ℝ) : Prop where
  γ_nonneg : ∀ a, 0 ≤ γ a
  env : ∃ C, ∀ a ω, |s a ω| ≤ C * wP (γ a) ω
  diff : ∀ a, Differentiable ℝ (s a)
  grad : ∃ C, ∀ a ω, ‖fderiv ℝ (s a) ω‖ ≤ C * (wP (γ a) ω * wP 1 ω)
  f_diff : Differentiable ℝ f
  logGrad : ∃ C, ∀ ω (k : Fin d),
    |fderiv ℝ (fun ξ => Real.log (f ξ)) ω (EuclideanSpace.single k 1)| ≤ C / (1 + ‖ω‖)
  A_pos : ∀ a, 0 < A a
  asymp : ∀ a, ∀ η > 0, ∃ R : ℝ, ∀ ω : EuclideanSpace ℝ (Fin d), R ≤ ‖ω‖ → |‖ω‖ ^ (2 * γ a) * s a ω ^ 2 - A a| ≤ η

lemma AssEllipP.pos {f : E → ℝ} {β : ℝ} (h : AssEllipP d f β) (ω : E) : 0 < f ω := by
  obtain ⟨c, C, hc, hb⟩ := h.bounds
  exact lt_of_lt_of_le (by positivity) (hb ω).1

/-- **`ass:ellip` + slow variation of `log f` ⟹ `gd-ass:boundary` (density part).** -/
theorem boundaryDensityAss_of_paper {f : E → ℝ} {β : ℝ} (hE : AssEllipP d f β) (hdiff : Differentiable ℝ f)
    {C : ℝ} (hC : ∀ ω (k : Fin d), |fderiv ℝ (fun ξ => Real.log (f ξ)) ω (EuclideanSpace.single k 1)| ≤ C / (1 + ‖ω‖)) :
    BoundaryDensityAss d f β where
  two_beta := by linarith [hE.beta]
  bounds := hE.bounds
  slow := fun R hR ε hε => by
    obtain ⟨ρ₀, h⟩ := slow_of_logGrad_unif (d := d) C hR hε
    exact ⟨ρ₀, fun ω ζ hω hζ => (div_le_iff₀ (hE.pos _)).2 (h f hE.pos hdiff hC ω ζ hω hζ)⟩

lemma wP_le_one {γ : ℝ} (hγ : 0 ≤ γ) (ω : E) : wP γ ω ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg ω]) (by linarith)

lemma wP_mul_wP_one (γ : ℝ) (ω : E) : wP γ ω * wP 1 ω = wP (γ + 1) ω := by
  unfold wP
  rw [← Real.rpow_add (by positivity), neg_add]

/-- `vol(closedBall 0 r) = r^d vol(ball 0 1)` in `ℝ^d` (real form). -/
lemma volReal_closedBall (r : ℝ) (hr : 0 ≤ r) :
    (volume : Measure E).real (closedBall (0 : E) r) = r ^ d * (volume : Measure E).real (ball (0 : E) 1) := by
  rw [measureReal_def, Measure.addHaar_closedBall _ _ hr, finrank_euclideanSpace_fin, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), measureReal_def]

/-- **`A_a > 0` gives `b_a(K) ≥ cK^{d/2-γ_a}`** (proof of `M-thm:designs`(ii)), one `c` for every coordinate. -/
theorem bPaper_blow_of_asymp (hd : 0 < d) {q : ℕ} {s : Fin q → E → ℝ} {γ A : Fin q → ℝ} (hγ : ∀ a, 0 ≤ γ a)
    (hA : ∀ a, 0 < A a) (hcont : ∀ a, Continuous (s a))
    (hasymp : ∀ a, ∀ η > 0, ∃ R : ℝ, ∀ ω : E, R ≤ ‖ω‖ → |‖ω‖ ^ (2 * γ a) * s a ω ^ 2 - A a| ≤ η) :
    ∃ c > 0, ∀ᶠ K in atTop, ∀ a, c * K ^ ((d : ℝ) / 2 - γ a) ≤ bPaper s a K := by
  obtain ⟨m, hm0, hm⟩ : ∃ m > 0, ∀ a, m ≤ A a := by
    rcases isEmpty_or_nonempty (Fin q) with h | h
    · exact ⟨1, one_pos, fun a => (IsEmpty.false a).elim⟩
    · obtain ⟨a₀, ha₀⟩ := Finite.exists_min A
      exact ⟨A a₀, hA a₀, ha₀⟩
  set v := (volume : Measure E).real (ball (0 : E) 1)
  have hv : 0 < v := by
    show 0 < ((volume : Measure E) (ball (0 : E) 1)).toReal
    exact ENNReal.toReal_pos (measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne
  refine ⟨Real.sqrt (m * v / 4), by positivity, ?_⟩
  rw [eventually_all]
  intro a
  obtain ⟨R, hR⟩ := hasymp a (A a / 2) (by linarith [hA a])
  set R' := max R 1
  have hR'1 : 1 ≤ R' := le_max_right _ _
  filter_upwards [eventually_ge_atTop R', (tendsto_pow_atTop hd.ne').eventually_ge_atTop (2 * R' ^ d)]
    with K hK hKd
  have hK0 : 0 < K := by linarith
  set S := closedBall (0 : E) K \ closedBall (0 : E) R'
  have hint : IntegrableOn (fun ω => s a ω ^ 2) (closedBall (0 : E) K) :=
    ((hcont a).pow 2).continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have hlow : ∀ ω ∈ S, A a / 2 / K ^ (2 * γ a) ≤ s a ω ^ 2 := fun ω hω => by
    have h1 : R' < ‖ω‖ := by simpa [S, mem_closedBall, dist_zero_right] using hω.2
    have h2 : ‖ω‖ ≤ K := by simpa [mem_closedBall, dist_zero_right] using hω.1
    have hω0 : 0 < ‖ω‖ := by linarith
    have h3 := hR ω (by linarith [le_max_left R 1])
    have h4 : A a / 2 ≤ ‖ω‖ ^ (2 * γ a) * s a ω ^ 2 := by linarith [(abs_le.1 h3).1]
    have hp : 0 < ‖ω‖ ^ (2 * γ a) := Real.rpow_pos_of_pos hω0 _
    have hpK : ‖ω‖ ^ (2 * γ a) ≤ K ^ (2 * γ a) :=
      Real.rpow_le_rpow hω0.le h2 (by linarith [hγ a])
    rw [div_le_iff₀ (Real.rpow_pos_of_pos hK0 _)]
    nlinarith [sq_nonneg (s a ω)]
  have hSm : MeasurableSet S := measurableSet_closedBall.diff measurableSet_closedBall
  have hvolS : (volume : Measure E).real S = (K ^ d - R' ^ d) * v := by
    rw [measureReal_sdiff (closedBall_subset_closedBall hK) measurableSet_closedBall
      (h₁ := measure_closedBall_lt_top.ne),
      volReal_closedBall K hK0.le, volReal_closedBall R' (by linarith)]
    ring
  have hI : A a / 2 / K ^ (2 * γ a) * ((K ^ d - R' ^ d) * v) ≤
      ∫ ω in closedBall (0 : E) K, s a ω ^ 2 := by
    calc A a / 2 / K ^ (2 * γ a) * ((K ^ d - R' ^ d) * v) = ∫ _ω in S, A a / 2 / K ^ (2 * γ a) := by
          rw [setIntegral_const, hvolS, smul_eq_mul, mul_comm]
      _ ≤ ∫ ω in S, s a ω ^ 2 :=
          setIntegral_mono_on (integrableOn_const
              ((measure_mono sdiff_subset).trans_lt measure_closedBall_lt_top).ne eNorm_ne_top)
            (hint.mono_set sdiff_subset) hSm hlow
      _ ≤ ∫ ω in closedBall (0 : E) K, s a ω ^ 2 :=
          setIntegral_mono_set hint (Eventually.of_forall fun _ => sq_nonneg _)
            (Eventually.of_forall sdiff_subset)
  unfold bPaper
  refine Real.le_sqrt_of_sq_le ?_
  rw [mul_pow, Real.sq_sqrt (by positivity), ← Real.rpow_natCast,
    ← Real.rpow_mul hK0.le]
  have hexp : K ^ (((d : ℝ) / 2 - γ a) * ((2 : ℕ) : ℝ)) = K ^ d / K ^ (2 * γ a) := by
    rw [← Real.rpow_natCast K d, ← Real.rpow_sub hK0]
    congr 1; push_cast; ring
  rw [hexp]
  refine le_trans ?_ hI
  have hKR : K ^ d / 2 ≤ K ^ d - R' ^ d := by linarith
  have hpK : 0 < K ^ (2 * γ a) := Real.rpow_pos_of_pos hK0 _
  have e1 : m * v / 4 * (K ^ d / K ^ (2 * γ a)) = (m / 2 * ((K ^ d / 2) * v)) / K ^ (2 * γ a) := by ring
  have e2 : A a / 2 / K ^ (2 * γ a) * ((K ^ d - R' ^ d) * v) =
      (A a / 2 * ((K ^ d - R' ^ d) * v)) / K ^ (2 * γ a) := by ring
  rw [e1, e2]
  refine div_le_div_of_nonneg_right ?_ hpK.le
  have hKd0 : 0 ≤ K ^ d / 2 := by positivity
  exact mul_le_mul (by linarith [hm a]) (mul_le_mul_of_nonneg_right hKR hv.le) (by positivity)
    (by linarith [hA a])

/-- **`ass:score`(a) + `ass:regjet` + "of lower order and cannot be confused with it asymptotically" ⟹
`gd-ass:boundary` (score part)**, with `A = A_J`. -/
theorem boundaryScoreAss_of_paper (hd : 0 < d) {q : ℕ} (J : Fin q) {f : E → ℝ} {s : Fin q → E → ℝ}
    {γ A : Fin q → ℝ} (hS : AssScoreRegjet d q f s γ A) (hγJ : γ J = (d : ℝ) / 2)
    (hlow : ∀ a, a ≠ J → γ a < (d : ℝ) / 2)
    (hgram : ∃ cG > 0, ∀ᶠ K in atTop, ∀ x : {i : Fin q // i ≠ J} → ℝ,
      cG * (x ⬝ᵥ x) ≤ ∫ ω in (closedAnnulus 1 K : Set E), (∑ i, x i * (s i ω / bPaper s i K)) ^ 2) :
    BoundaryScoreAss d q J s γ (A J) where
  diff := hS.diff
  bdd := by
    obtain ⟨C, hC⟩ := hS.env
    refine ⟨max C 0, fun a ω => (hC a ω).trans ?_⟩
    calc C * wP (γ a) ω ≤ max C 0 * wP (γ a) ω :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by unfold wP; positivity)
      _ ≤ max C 0 * 1 := mul_le_mul_of_nonneg_left (wP_le_one (hS.γ_nonneg a) ω) (le_max_right _ _)
      _ = max C 0 := mul_one _
  γJ := hγJ
  γa := fun a ha => ⟨hS.γ_nonneg a, hlow a ha⟩
  grad := by
    obtain ⟨C, hC⟩ := hS.grad
    exact ⟨C, fun a ω => (hC a ω).trans_eq (by rw [wP_mul_wP_one])⟩
  limJ := fun η hη => by
    obtain ⟨R, hR⟩ := hS.asymp J η hη
    refine ⟨R, fun ω hω => ?_⟩
    have h := hR ω hω
    rwa [hγJ, show 2 * ((d : ℝ) / 2) = (d : ℕ) by ring, Real.rpow_natCast] at h
  env := by
    obtain ⟨C, hC⟩ := hS.env
    exact ⟨C, fun a _ ω => hC a ω⟩
  blow := by
    obtain ⟨c, hc, h⟩ := bPaper_blow_of_asymp hd hS.γ_nonneg hS.A_pos (fun a => (hS.diff a).continuous)
      hS.asymp
    exact ⟨c, hc, h.mono fun K hK a _ => hK a⟩
  gram := hgram

end MLEJets.Part1Lower
