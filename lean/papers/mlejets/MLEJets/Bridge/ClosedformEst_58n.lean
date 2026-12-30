import MLEJets.Bridge.ClausesM_58n
import MLEJets.Bridge.ClosedformUnknown_58n
import MLEJets.GridTaper.Companion5bFallback
import MLEJets.GridTaper.ClosedformA1Unknown
/-! # `cor:closedform`, smoothness unknown: the limit of the estimator itself, without measurability hypotheses
`cor_closedform_estimator`: every coordinate of the spectral moment estimator, in coordinates centred at any `l_N` (raw: `l = 0`), minus the truth and divided
by the square root of the variance `avL` of `RvKP.cor_closedform_unknown`, tends to `N(0,1)`. -/
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace RvQ

section Prob
open MeasureTheory ProbabilityTheory Filter Topology Matrix AsymptoticStats
open scoped InnerProductSpace
variable {p : ℕ} {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)} {P : ∀ N, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
  {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']

/-- `X_N ⇒ N(0,Σ)` and `w_NᵀΣw_N = 1` give `w_NᵀX_N ⇒ N(0,1)`; `w_N` need not converge. -/
theorem inner_clt {Sg : Matrix (Fin p) (Fin p) ℝ} (hS : Sg.PosDef) {X : ∀ N, Ω N → EuclideanSpace ℝ (Fin p)} {Y : Ω' → EuclideanSpace ℝ (Fin p)}
    (hY : HasLaw Y (multivariateGaussian 0 Sg) P') (hX : TendstoInDistribution X atTop Y P P') {w : ℕ → EuclideanSpace ℝ (Fin p)}
    (hw : ∀ᶠ N in atTop, (w N).ofLp ⬝ᵥ Sg *ᵥ (w N).ofLp = 1) :
    TendstoInDistribution (fun N ω => ⟪w N, X N ω⟫_ℝ) atTop id P (gaussianReal 0 1) := by
  have hwb : ∀ᶠ N in atTop, w N ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin p)) (√(∑ j, Sg⁻¹ j j)) := by
    filter_upwards [hw] with N hN
    rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq]
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun j _ => ?_)
    have := RvKA.quad_cauchy hS j (w N).ofLp
    rw [hN, mul_one] at this
    rw [Real.norm_eq_abs, sq_abs]; exact this
  have hm : ∀ N, AEMeasurable (fun ω => ⟪w N, X N ω⟫_ℝ) (P N) := fun N => by
    have := hX.forall_aemeasurable N
    exact (measurable_const.inner measurable_id).comp_aemeasurable this
  refine ⟨hm, aemeasurable_id, ?_⟩
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨w0, -, ms, hms, hlim⟩ := tendsto_subseq_of_frequently_bounded (Metric.isBounded_closedBall)
    ((hns.eventually hwb).frequently)
  refine ⟨ms, ?_⟩
  have hnm : Tendsto (fun k => ns (ms k)) atTop atTop := hns.comp hms.tendsto_atTop
  have h1 : w0.ofLp ⬝ᵥ Sg *ᵥ w0.ofLp = 1 := by
    have hc : Continuous fun v : EuclideanSpace ℝ (Fin p) => v.ofLp ⬝ᵥ Sg *ᵥ v.ofLp := by
      have h0 : Continuous fun v : EuclideanSpace ℝ (Fin p) => v.ofLp := PiLp.continuous_ofLp 2 _
      exact h0.dotProduct (Continuous.matrix_mulVec continuous_const h0)
    have h2 := (hc.tendsto w0).comp hlim
    refine tendsto_nhds_unique h2 (tendsto_const_nhds.congr' ?_)
    filter_upwards [hnm.eventually hw] with k hk; exact hk.symm
  have hsub : TendstoInDistribution (fun k => X (ns (ms k))) atTop Y (fun k => P (ns (ms k))) P' :=
    ⟨fun k => hX.forall_aemeasurable _, hX.aemeasurable_limit, hX.tendsto.comp hnm⟩
  have h3 := TendstoInDistribution.clm_apply_of_tendsto (A := fun k => innerSL ℝ (w (ns (ms k)))) (L := innerSL ℝ w0) hsub
    (((innerSL ℝ).continuous.tendsto w0).comp hlim)
  have hlaw : P'.map (fun ω => (innerSL ℝ w0) (Y ω)) = (gaussianReal 0 1).map id := by
    have h4 := (hY.inner_multivariateGaussian hS.posSemidef w0).map_eq
    rw [Measure.map_id]
    rw [h1] at h4
    simpa using h4
  have h5 := h3.tendsto
  have e : (P'.map (fun ω => (innerSL ℝ w0) (Y ω))).toProbabilityMeasure = ((gaussianReal 0 1).map id).toProbabilityMeasure :=
    Subtype.ext hlaw
  rw [e] at h5
  exact h5

/-- A deterministic bound `‖Q‖ ≤ s_N‖X‖` with `X = O_P(1)` gives `Q = O_P(s_N)`. -/
lemma bigO_det {E : Type*} [SeminormedAddCommGroup E] {X : ∀ N, Ω N → E} {Q : ∀ N, Ω N → ℝ} {s : ℕ → ℝ} (hX : IsBigOP P atTop X 1)
    (h : ∀ᶠ N in atTop, ∀ ω, ‖Q N ω‖ ≤ s N * ‖X N ω‖) : IsBigOP P atTop Q s := by
  have h1 : IsBigOP P atTop (fun N (_ : Ω N) => s N) s := isBigOP_of_isBigO (Asymptotics.isBigO_refl _ _)
  have h2 := h1.of_norm_le_mul hX (W := Q) 1 (h.mono fun N hN ω => (hN ω).trans (by
    rw [one_mul]; exact mul_le_mul_of_nonneg_right (Real.le_norm_self _) (norm_nonneg _)))
  rwa [mul_one] at h2
end Prob

section Est
open Real MeasureTheory ProbabilityTheory Filter Topology GaussianLean Microergodic Metric Set Microergodic.C5b Matrix AsymptoticStats RvKP
open scoped InnerProductSpace
variable {d J : ℕ} {D : GridDesign d J} {bβ eβ ℓ : ℝ → Fin (J + 1) → Freq d → ℝ} {f : Freq d → ℝ}
  {μ : Fin (J + 1) → ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR lo hi : ℝ}

lemma ite_alg (p q s : Prop) [Decidable p] [Decidable q] [Decidable s] (r t a : ℝ) :
    r * ((if p then 1 else 0) + if q ∧ s then a else 0) * t = (if p then r * t else 0) + if s then (if q then a * (r * t) else 0) else 0 := by
  by_cases hp : p <;> by_cases hq : q <;> by_cases hs : s <;> simp [hp, hq, hs] <;> ring

/-- The estimator of Theorem 5(b), its leading coefficient centred at `l`: `(μ̂₀ - 2μ̂₀(β̂-β)l, μ̂_1, …, μ̂_J, β̂)`; `l = 0` is the raw output. -/
def estL (D : GridDesign d J) (bβ : ℝ → Fin (J + 1) → Freq d → ℝ) (N : ℕ) (β l βt : ℝ) (y : Fin (D.n N) → ℝ) : Fin (J + 2) → ℝ :=
  Function.update (gnStep D bβ N βt y) 0 (gnStep D bβ N βt y 0 - 2 * gnStep D bβ N βt y 0 * (gnStep D bβ N βt y (Fin.last _) - β) * l)

lemma estL_zero (N : ℕ) (βt : ℝ) (y : Fin (D.n N) → ℝ) : estL D bβ N β 0 βt y = gnStep D bβ N βt y := by
  unfold estL; rw [mul_zero, sub_zero, Function.update_eq_self]

lemma estL_measurable (N : ℕ) (β l : ℝ) (hB : ∀ j m, Measurable fun β' => Bh D bβ N β' j m) (i : Fin (J + 2)) :
    Measurable fun z : ℝ × (Fin (D.n N) → ℝ) => estL D bβ N β l z.1 z.2 i := by
  have hgn := gnStep_measurable D bβ N hB
  unfold estL
  by_cases hi : i = 0
  · subst hi
    simp only [Function.update_self]
    have h0 := (measurable_pi_apply 0).comp hgn
    have hl := (measurable_pi_apply (Fin.last _)).comp hgn
    exact h0.sub (((h0.const_mul 2).mul (hl.sub_const β)).mul_const _)
  · simp only [Function.update_of_ne hi]
    exact (measurable_pi_apply i).comp hgn

/-- The standardised error of coordinate `i`. -/
def stdErr (D : GridDesign d J) (bβ eβ ℓ : ℝ → Fin (J + 1) → Freq d → ℝ) (μ : Fin (J + 1) → ℝ) (β : ℝ) (γ : Fin (J + 1) → ℝ) (l : ℕ → ℝ)
    (i : Fin (J + 2)) (N : ℕ) (βt : ℝ) (y : Fin (D.n N) → ℝ) : ℝ :=
  (estL D bβ N β (l N) βt y i - snoc μ β i) / √(avL D bβ eβ ℓ μ β γ (l N) N i i)

theorem est_clt (Mo : GridModelPaper (withBasis D (bβ β)) f μ (eβ β) β γ γR) (A : AssD bβ eβ ℓ lo hi β γ γR) (R : RegC2 bβ eβ f lo hi)
    (HB : ∀ N j m, Measurable fun β' => Bh D bβ N β' j m)
    {Ω : ℕ → Type} {mΩ : ∀ N, MeasurableSpace (Ω N)} {P : (N : ℕ) → Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    (ξ : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin (D.n N))) (hξ : ∀ N, HasLaw (ξ N) (multivariateGaussian 0 (D.S f N)) (P N))
    (βt : (N : ℕ) → (Fin (D.n N) → ℝ) → ℝ) (hβm : ∀ N, Measurable (βt N))
    (hrate : IsLittleOP P atTop (fun N ω => βt N (ξ N ω).ofLp - β) (pilotRateH D)) (l : ℕ → ℝ) (i : Fin (J + 2)) :
    TendstoInDistribution (fun N ω => stdErr D bβ eβ ℓ μ β γ l i N (βt N (ξ N ω).ofLp) (ξ N ω).ofLp) atTop id P (gaussianReal 0 1) := by
  classical
  have hlast : (Fin.last (J + 1)) ≠ 0 := Fin.last_pos.ne'
  obtain ⟨hG, -, hclt, -⟩ := thm5b'_of_HB (ℓ := ℓ) HB R Mo A
  set G := gridGec (eβ β) (ℓ β 0) β γ D.c
  set k2 := μ 0 ^ 2 * kappaChi D.χ D.L
  have hμ := Mo.density.mu0_pos
  have hk2 : 0 < k2 := by
    have hc : Continuous D.χ := Mo.design.chi_smooth.continuous
    obtain ⟨m, hm⟩ := Mo.design.chi_hit 0
    have hL : 0 < D.L := Mo.design.L_pos
    obtain ⟨-, -, -, h2, h4, -⟩ := RvM.taper_facts_x (χ := D.χ) (Dd := tsupport D.χ) Mo.design.chi_smooth Mo.design.chi_compact subset_rfl ⟨_, hm⟩
      (IsCompact.measure_lt_top Mo.design.chi_compact).ne
    have : 0 < kappaChi D.χ D.L := by unfold kappaChi; positivity
    positivity
  set Sg := k2 • G⁻¹
  have hS : Sg.PosDef := hG.inv.smul hk2
  have hY : HasLaw (id : EuclideanSpace ℝ (Fin (J + 2)) → _) (multivariateGaussian 0 Sg) (multivariateGaussian 0 Sg) := ⟨aemeasurable_id, Measure.map_id⟩
  set T : ∀ N, Ω N → EuclideanSpace ℝ (Fin (J + 2)) := fun N ω => Matrix.toEuclideanCLM (𝕜 := ℝ) (sqrtD (D.K N) (aE D bβ N μ β))
    (WithLp.toLp 2 (thetaHatC D bβ N β (βt N (ξ N ω).ofLp) (ξ N ω).ofLp) - WithLp.toLp 2 (snoc μ β))
  have hT : TendstoInDistribution T atTop id P (multivariateGaussian 0 Sg) := hclt Ω mΩ P ξ hξ βt hβm hrate _ _ _ id hY
  have hTO : IsBigOP P atTop T 1 := TendstoInDistribution.isBigOP_one hT
  have hTi : ∀ N ω j, (T N ω).ofLp j = √(dgE D bβ μ β N j) * (thetaHatC D bβ N β (βt N (ξ N ω).ofLp) (ξ N ω).ofLp j - snoc μ β j) := fun N ω j => by
    simp only [T, Matrix.ofLp_toEuclideanCLM, sqrtD, mulVec_diagonal]; rfl
  have hTn : ∀ N ω j, |(T N ω).ofLp j| ≤ ‖T N ω‖ := fun N ω j => PiLp.norm_apply_le (T N ω) j
  have hdg : ∀ᶠ N in atTop, ∀ j, 0 < dgE D bβ μ β N j := Filter.eventually_all.2 fun j => (aE_diag_tendsto R Mo A j).eventually_gt_atTop 0
  -- the raw leading coefficient is consistent
  set g : ∀ N, Ω N → Fin (J + 2) → ℝ := fun N ω => gnStep D bβ N (βt N (ξ N ω).ofLp) (ξ N ω).ofLp
  set Lg : ℕ → ℝ := fun N => Real.log (Nh D N)
  have hc0 : ∀ N ω, thetaHatC D bβ N β (βt N (ξ N ω).ofLp) (ξ N ω).ofLp 0 = g N ω 0 - 2 * g N ω 0 * (g N ω (Fin.last _) - β) * Lg N := fun N ω => by
    simp [thetaHatC, g, Lg]
  have hcj : ∀ N ω j, j ≠ 0 → thetaHatC D bβ N β (βt N (ξ N ω).ofLp) (ξ N ω).ofLp j = g N ω j := fun N ω j hj => by
    simp [thetaHatC, g, Function.update_of_ne hj]
  have hsl : (snoc μ β : Fin (J + 2) → ℝ) (Fin.last _) = β := by simp [snoc]
  have hs0 : (snoc μ β : Fin (J + 2) → ℝ) 0 = μ 0 := by
    show (snoc μ β : Fin (J + 2) → ℝ) (Fin.castSucc 0) = _; simp only [snoc, Fin.snoc_castSucc]
  set r0 : ℕ → ℝ := fun N => (√(dgE D bβ μ β N 0))⁻¹
  set rl : ℕ → ℝ := fun N => (√(dgE D bβ μ β N (Fin.last _)))⁻¹
  have hr0 : Tendsto r0 atTop (𝓝 0) := tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp (aE_diag_tendsto R Mo A 0))
  have hrl : Tendsto rl atTop (𝓝 0) := tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp (aE_diag_tendsto R Mo A _))
  have hLr : Tendsto (fun N => |Lg N| * rl N) atTop (𝓝 0) := by
    have hs := hrl.add (logNh_sq_div_sqrt_diag R Mo A)
    rw [add_zero] at hs
    refine squeeze_zero (fun N => mul_nonneg (abs_nonneg _) (inv_nonneg.2 (Real.sqrt_nonneg _))) (fun N => ?_) hs
    have hle : |Lg N| ≤ 1 + Lg N ^ 2 := by nlinarith [sq_nonneg (|Lg N| - 1), sq_abs (Lg N)]
    refine (mul_le_mul_of_nonneg_right hle (inv_nonneg.2 (Real.sqrt_nonneg _))).trans (le_of_eq ?_)
    rw [add_mul, one_mul, div_eq_mul_inv]; rfl
  have hX0 : ∀ᶠ N in atTop, ∀ ω, |g N ω (Fin.last _) - β| ≤ rl N * ‖T N ω‖ := by
    filter_upwards [hdg] with N hN ω
    have h1 := hTi N ω (Fin.last _)
    rw [hcj N ω _ hlast, hsl] at h1
    have h2 := hTn N ω (Fin.last _)
    have hs := Real.sqrt_pos.2 (hN (Fin.last _))
    rw [h1, abs_mul, abs_of_pos hs] at h2
    rw [inv_mul_eq_div, le_div_iff₀ hs]; linarith
  set s : ℕ → ℝ := fun N => r0 N + 2 * μ 0 * (|Lg N| * rl N)
  have hs : Tendsto s atTop (𝓝 0) := by simpa using hr0.add (hLr.const_mul (2 * μ 0))
  have hW : IsLittleOP P atTop (fun N ω => 2 * (g N ω (Fin.last _) - β) * Lg N) 1 := by
    have h1 : IsBigOP P atTop (fun N ω => 2 * (g N ω (Fin.last _) - β) * Lg N) (fun N => 2 * (|Lg N| * rl N)) := bigO_det hTO (by
      filter_upwards [hX0] with N hN ω
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_two]
      have := mul_le_mul_of_nonneg_left (hN ω) (by positivity : 0 ≤ 2 * |Lg N|)
      calc 2 * |g N ω (Fin.last _) - β| * |Lg N| = 2 * |Lg N| * |g N ω (Fin.last _) - β| := by ring
        _ ≤ _ := this
        _ = _ := by ring)
    exact h1.trans_isLittleO ((Asymptotics.isLittleO_one_iff ℝ).2 (by simpa using hLr.const_mul 2))
  have hQ : IsBigOP P atTop (fun N ω => thetaHatC D bβ N β (βt N (ξ N ω).ofLp) (ξ N ω).ofLp 0 - μ 0 + 2 * μ 0 * (g N ω (Fin.last _) - β) * Lg N) s :=
    bigO_det hTO (by
      filter_upwards [hX0, hdg] with N hN hN' ω
      have h1 := hTi N ω 0
      rw [hs0] at h1
      have h2 := hTn N ω 0
      have hs := Real.sqrt_pos.2 (hN' 0)
      rw [h1, abs_mul, abs_of_pos hs] at h2
      have h3 : |thetaHatC D bβ N β (βt N (ξ N ω).ofLp) (ξ N ω).ofLp 0 - μ 0| ≤ r0 N * ‖T N ω‖ := by
        rw [inv_mul_eq_div, le_div_iff₀ hs]; linarith
      have h4 : |2 * μ 0 * (g N ω (Fin.last _) - β) * Lg N| ≤ 2 * μ 0 * (|Lg N| * rl N) * ‖T N ω‖ := by
        rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 * μ 0)]
        have := mul_le_mul_of_nonneg_left (hN ω) (by positivity : 0 ≤ 2 * μ 0 * |Lg N|)
        calc _ = 2 * μ 0 * |Lg N| * |g N ω (Fin.last _) - β| := by ring
          _ ≤ _ := this
          _ = _ := by ring
      rw [Real.norm_eq_abs]
      refine (abs_add_le _ _).trans ((add_le_add h3 h4).trans (le_of_eq ?_))
      simp only [s]; ring)
  have he : IsLittleOP P atTop (fun N ω => g N ω 0 - μ 0) 1 :=
    (isBigOP_of_mul_one_sub hQ hW (fun N ω => by rw [hc0]; ring)).trans_isLittleO ((Asymptotics.isLittleO_one_iff ℝ).2 hs)
  -- the direction
  set a : ℕ → ℝ := fun N => 2 * μ 0 * (Lg N - l N)
  set x : ℕ → Fin (J + 2) → ℝ := fun N j => (√(dgE D bβ μ β N j))⁻¹ * ((if j = i then 1 else 0) + if i = 0 ∧ j = Fin.last _ then a N else 0)
  have hx : ∀ N, avL D bβ eβ ℓ μ β γ (l N) N i i = x N ⬝ᵥ Sg *ᵥ x N := fun N => by
    have e1 : avL D bβ eβ ℓ μ β γ (l N) N i i = (Pi.single i (1 : ℝ) : Fin (J + 2) → ℝ) ⬝ᵥ avL D bβ eβ ℓ μ β γ (l N) N *ᵥ Pi.single i 1 := by simp
    have e2 : avE D bβ eβ ℓ μ β γ N = (diagonal fun j => (√(dgE D bβ μ β N j))⁻¹) * Sg * (diagonal fun j => (√(dgE D bβ μ β N j))⁻¹)ᵀ := by
      ext j k; rw [diagonal_transpose, mul_diagonal, diagonal_mul]; simp only [avE, Sg, Matrix.smul_apply, smul_eq_mul]
      show k2 * G⁻¹ j k / _ = _
      rw [div_eq_mul_inv, mul_inv]; ring
    rw [e1]; unfold avL
    rw [form_conj, e2, form_conj]
    have e3 : (diagonal fun j => (√(dgE D bβ μ β N j))⁻¹)ᵀ *ᵥ ((shr (2 * μ 0 * (Real.log (Nh D N) - l N)) : Matrix (Fin (J + 2)) (Fin (J + 2)) ℝ)ᵀ *ᵥ Pi.single i 1) = x N := by
      funext j
      rw [diagonal_transpose, mulVec_diagonal]
      simp only [x, a, Lg, mulVec_single_one, col_apply, transpose_apply, shr, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
      congr 2
      · exact if_congr eq_comm rfl rfl
      · exact if_congr (and_congr eq_comm eq_comm) rfl rfl
    rw [e3]
  have hxi : ∀ᶠ N in atTop, 0 < avL D bβ eβ ℓ μ β γ (l N) N i i := by
    filter_upwards [hdg] with N hN
    rw [hx]
    have hne : x N ≠ 0 := fun h0 => by
      have h1 := congrFun h0 i
      have hs := (inv_pos.2 (Real.sqrt_pos.2 (hN i))).ne'
      have h2 : ¬ (i = 0 ∧ i = Fin.last _) := fun h => hlast (h.2.symm.trans h.1)
      simp only [x, h2, ite_true, ite_false, add_zero, mul_one, Pi.zero_apply] at h1
      exact hs h1
    simpa using hS.dotProduct_mulVec_pos hne
  set v : ℕ → ℝ := fun N => √(avL D bβ eβ ℓ μ β γ (l N) N i i)
  set w : ℕ → EuclideanSpace ℝ (Fin (J + 2)) := fun N => WithLp.toLp 2 ((v N)⁻¹ • x N)
  have hw : ∀ᶠ N in atTop, (w N).ofLp ⬝ᵥ Sg *ᵥ (w N).ofLp = 1 := by
    filter_upwards [hxi] with N hN
    have hv : 0 < v N := Real.sqrt_pos.2 hN
    simp only [w, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    rw [← hx, ← Real.sq_sqrt hN.le]
    show (v N)⁻¹ * ((v N)⁻¹ * v N ^ 2) = 1
    field_simp
  have main := inner_clt hS hY hT hw
  refine tendstoInDistribution_of_isLittleOP_sub main ?_ fun N => ?_
  · -- the remainder
    set Cw := √(Sg⁻¹ (Fin.last _) (Fin.last _))
    have hrem := he.of_norm_le_mul hTO (W := fun N ω => stdErr D bβ eβ ℓ μ β γ l i N (βt N (ξ N ω).ofLp) (ξ N ω).ofLp - ⟪w N, T N ω⟫_ℝ) (Cw / μ 0) (by
      filter_upwards [hdg, hxi, hw] with N hN hN2 hN3 ω
      have hv : 0 < v N := Real.sqrt_pos.2 hN2
      have hin : ⟪w N, T N ω⟫_ℝ = (v N)⁻¹ * ∑ j, x N j * (T N ω).ofLp j := by
        simp only [w, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
      have hterm : ∀ j, (√(dgE D bβ μ β N j))⁻¹ * (T N ω).ofLp j = thetaHatC D bβ N β (βt N (ξ N ω).ofLp) (ξ N ω).ofLp j - snoc μ β j := fun j => by
        rw [hTi, ← mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.2 (hN j)).ne', one_mul]
      have hsum : ∑ j, x N j * (T N ω).ofLp j = (thetaHatC D bβ N β (βt N (ξ N ω).ofLp) (ξ N ω).ofLp i - snoc μ β i) +
          if i = 0 then a N * (g N ω (Fin.last _) - β) else 0 := by
        have : ∀ j, x N j * (T N ω).ofLp j = (if j = i then (thetaHatC D bβ N β (βt N (ξ N ω).ofLp) (ξ N ω).ofLp j - snoc μ β j) else 0) +
            if j = Fin.last _ then (if i = 0 then a N * (thetaHatC D bβ N β (βt N (ξ N ω).ofLp) (ξ N ω).ofLp j - snoc μ β j) else 0) else 0 := fun j => by
          rw [← hterm j]; simp only [x]
          exact ite_alg _ _ _ _ _ _
        simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        rw [hcj N ω _ hlast, hsl]
      have hstd : stdErr D bβ eβ ℓ μ β γ l i N (βt N (ξ N ω).ofLp) (ξ N ω).ofLp = (v N)⁻¹ * (estL D bβ N β (l N) (βt N (ξ N ω).ofLp) (ξ N ω).ofLp i - snoc μ β i) := by
        unfold stdErr; rw [div_eq_inv_mul]
      rw [hin, hsum, hstd]
      by_cases hi : i = 0
      · subst hi
        have e1 : estL D bβ N β (l N) (βt N (ξ N ω).ofLp) (ξ N ω).ofLp 0 = g N ω 0 - 2 * g N ω 0 * (g N ω (Fin.last _) - β) * l N := by simp [estL, g]
        have hwl : (w N).ofLp (Fin.last _) = (v N)⁻¹ * ((√(dgE D bβ μ β N (Fin.last _)))⁻¹ * a N) := by
          simp [w, x, hlast]
        have hwb : |(w N).ofLp (Fin.last _)| ≤ Cw := by
          have := RvKA.quad_cauchy hS (Fin.last _) (w N).ofLp
          rw [hN3, mul_one] at this
          exact Real.abs_le_sqrt this
        have hXl : g N ω (Fin.last _) - β = (√(dgE D bβ μ β N (Fin.last _)))⁻¹ * (T N ω).ofLp (Fin.last _) := by rw [hterm, hcj N ω _ hlast, hsl]
        have e2 : (v N)⁻¹ * (estL D bβ N β (l N) (βt N (ξ N ω).ofLp) (ξ N ω).ofLp 0 - snoc μ β 0) -
            (v N)⁻¹ * (thetaHatC D bβ N β (βt N (ξ N ω).ofLp) (ξ N ω).ofLp 0 - snoc μ β 0 + if (0 : Fin (J + 2)) = 0 then a N * (g N ω (Fin.last _) - β) else 0) =
            (g N ω 0 - μ 0) / μ 0 * ((w N).ofLp (Fin.last _) * (T N ω).ofLp (Fin.last _)) := by
          have e3 : (w N).ofLp (Fin.last _) * (T N ω).ofLp (Fin.last _) = (v N)⁻¹ * a N * (g N ω (Fin.last _) - β) := by rw [hwl, hXl]; ring
          rw [e3, e1, hc0, ite_eq_left rfl]
          simp only [a]
          field_simp
          ring
        rw [e2, Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos hμ, abs_mul]
        have h1 := mul_le_mul hwb (hTn N ω (Fin.last _)) (abs_nonneg _) (Real.sqrt_nonneg _)
        calc |g N ω 0 - μ 0| / μ 0 * (|(w N).ofLp (Fin.last _)| * |(T N ω).ofLp (Fin.last _)|) ≤ |g N ω 0 - μ 0| / μ 0 * (Cw * ‖T N ω‖) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = Cw / μ 0 * (‖g N ω 0 - μ 0‖ * ‖T N ω‖) := by rw [Real.norm_eq_abs]; ring
      · have e1 : estL D bβ N β (l N) (βt N (ξ N ω).ofLp) (ξ N ω).ofLp i = g N ω i := by simp [estL, g, Function.update_of_ne hi]
        rw [e1, hcj N ω i hi, ite_eq_right hi, add_zero, sub_self, norm_zero]; positivity)
    rwa [mul_one] at hrem
  · have hof : Measurable fun x : EuclideanSpace ℝ (Fin (D.n N)) => x.ofLp := (PiLp.continuous_ofLp 2 _).measurable
    exact ((((estL_measurable N β (l N) (HB N) i).comp (((hβm N).comp hof).prodMk hof)).sub_const _).div_const _).comp_aemeasurable (hξ N).aemeasurable

/-- **`cor:closedform`, smoothness unknown: the limit of the estimator itself.** Model and hypotheses of `RvKP.cor_closedform_unknown` (those of companion
Theorem 5(b)), no measurability hypothesis on the basis. The pilot `β̃` is replaced by a fixed `b₀ ∈ (lo,hi)` when it leaves the interval on which the
family is defined, an event of probability tending to zero (first claim). For every pilot with the rate of Theorem 5(b), every centring `l_N` (`0`: the
raw leading coefficient; `log(1/h)`: the paper's), every coordinate `i`: `(θ̂^{(l)} - θ)_i/√(avL)_{ii} ⇒ N(0,1)`. -/
theorem cor_closedform_estimator (Mo : GridModelPaperEv (withBasis D (bβ β)) f μ (eβ β) β γ γR) (A : AssD bβ eβ ℓ lo hi β γ γR)
    (R : RegC2 bβ eβ f lo hi) {b₀ : ℝ} (hb₀ : b₀ ∈ Ioo lo hi)
    {Ω : ℕ → Type} {mΩ : ∀ N, MeasurableSpace (Ω N)} {P : (N : ℕ) → Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    (ξ : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin (D.n N))) (hξ : ∀ N, HasLaw (ξ N) (multivariateGaussian 0 (D.S f N)) (P N))
    (βt : (N : ℕ) → (Fin (D.n N) → ℝ) → ℝ) (hβm : ∀ N, Measurable (βt N))
    (hrate : IsLittleOP P atTop (fun N ω => βt N (ξ N ω).ofLp - β) (pilotRateH D)) :
    Tendsto (fun N => P N {ω | βt N (ξ N ω).ofLp ∉ Ioo lo hi}) atTop (𝓝 0) ∧
    ∀ (l : ℕ → ℝ) (i : Fin (J + 2)), TendstoInDistribution
      (fun N ω => stdErr D bβ eβ ℓ μ β γ l i N (clampB lo hi b₀ (βt N (ξ N ω).ofLp)) (ξ N ω).ofLp) atTop id P (gaussianReal 0 1) := by
  have hE : ∀ x ∈ Ioo lo hi, clampFam lo hi b₀ bβ x = bβ x := fun x hx => clampFam_of_mem hx
  have hβ : β ∈ Ioo lo hi := A.mem
  have hle := pilotRateH_le_one D Mo.design.h_pos Mo.design.h_tendsto
  constructor
  · set δ := min (β - lo) (hi - β)
    have hδ : 0 < δ := lt_min (by linarith [hβ.1]) (by linarith [hβ.2])
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hrate (δ / 2) (by linarith)) (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [hle] with N hN
    refine measure_mono fun ω hω => ?_
    simp only [Set.mem_ofPred_eq] at hω ⊢
    by_contra hcon
    push Not at hcon
    refine hω ?_
    have h1 : |βt N (ξ N ω).ofLp - β| < δ := by
      rw [← Real.norm_eq_abs]
      calc _ ≤ δ / 2 * ‖pilotRateH D N‖ := hcon
        _ ≤ δ / 2 * 1 := mul_le_mul_of_nonneg_left hN (by linarith)
        _ < δ := by linarith
    rw [abs_lt] at h1
    exact ⟨by linarith [min_le_left (β - lo) (hi - β)], by linarith [min_le_right (β - lo) (hi - β)]⟩
  · intro l i
    obtain ⟨N₀, Ms⟩ := Mo.exists_shift
    have Ms' : GridModelPaper (withBasis (D.shift N₀) (clampFam lo hi b₀ bβ β)) f μ (eβ β) β γ γR := by rw [hE β hβ]; exact Ms
    have hr := isLittleOP_clampB (b₀ := b₀) hrate hle hβ
    have hcm : ∀ N, Measurable fun y => clampB lo hi b₀ (βt N y) := fun N => (measurable_clampB lo hi b₀).comp (hβm N)
    have hag : ∀ N ω, stdErr D (clampFam lo hi b₀ bβ) eβ ℓ μ β γ l i N (clampB lo hi b₀ (βt N (ξ N ω).ofLp)) (ξ N ω).ofLp =
        stdErr D bβ eβ ℓ μ β γ l i N (clampB lo hi b₀ (βt N (ξ N ω).ofLp)) (ξ N ω).ofLp := fun N ω => by
      unfold stdErr estL avL avE dgE
      rw [gnStep_agree D hE (clampB_mem hb₀ _), aE_agree D hE hβ N μ]
    have H := est_clt (ℓ := ℓ) Ms' (A.of_agree hE) (R.of_agree hE) (HB_clampFam (D.shift N₀) A hb₀) (Ω := fun N => Ω (N + N₀)) (P := fun N => P (N + N₀))
      (fun N => ξ (N + N₀)) (fun N => hξ (N + N₀)) (fun N y => clampB lo hi b₀ (βt (N + N₀) y)) (fun N => hcm (N + N₀))
      (fun ε hε => (hr ε hε).comp (tendsto_add_atTop_nat N₀)) (fun N => l (N + N₀)) i
    have hof : ∀ N, Measurable fun x : EuclideanSpace ℝ (Fin (D.n N)) => x.ofLp := fun N => (PiLp.continuous_ofLp 2 _).measurable
    have hm : ∀ N, AEMeasurable (fun ω => stdErr D (clampFam lo hi b₀ bβ) eβ ℓ μ β γ l i N (clampB lo hi b₀ (βt N (ξ N ω).ofLp)) (ξ N ω).ofLp) (P N) := fun N =>
      ((((estL_measurable N β (l N) (HB_clampFam D A hb₀ N) i).comp (((hcm N).comp (hof N)).prodMk (hof N))).sub_const _).div_const _).comp_aemeasurable
        (hξ N).aemeasurable
    have F : TendstoInDistribution (fun N ω => stdErr D (clampFam lo hi b₀ bβ) eβ ℓ μ β γ l i N (clampB lo hi b₀ (βt N (ξ N ω).ofLp)) (ξ N ω).ofLp) atTop id P (gaussianReal 0 1) :=
      ⟨hm, aemeasurable_id, (tendsto_add_atTop_iff_nat (f := fun N => ((P N).map fun ω => stdErr D (clampFam lo hi b₀ bβ) eβ ℓ μ β γ l i N
        (clampB lo hi b₀ (βt N (ξ N ω).ofLp)) (ξ N ω).ofLp).toProbabilityMeasure) N₀).1 H.tendsto⟩
    simpa only [hag] using F

/-- The gridded ratio pilot has the rate asked for, for `η` in the range of Theorem 5(b). -/
theorem ratioPilot_rate (Mo : GridModelPaperEv (withBasis D (bβ β)) f μ (eβ β) β γ γR) (A : AssD bβ eβ ℓ lo hi β γ γR) (R : RegC2 bβ eβ f lo hi)
    {η : ℝ} (h1 : (d : ℝ) / (8 * β) < η) (h2 : η < min (1 / 2) (1 - d / (4 * min (gam1 γ γR) 2)))
    {Ω : ℕ → Type} {mΩ : ∀ N, MeasurableSpace (Ω N)} {P : (N : ℕ) → Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    (ξ : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin (D.n N))) (hξ : ∀ N, HasLaw (ξ N) (multivariateGaussian 0 (D.S f N)) (P N)) :
    IsLittleOP P atTop (fun N ω => ratioPilot D η N (ξ N ω).ofLp - β) (pilotRateH D) := by
  obtain ⟨N₀, Ms⟩ := Mo.exists_shift
  obtain ⟨-, -, -, h4⟩ := thm5bFallback (D.shift N₀) bβ eβ ℓ f μ β γ γR lo hi β A.mem R Ms A
  have h5 := h4 η h1 h2 (fun N => Ω (N + N₀)) (fun N => mΩ (N + N₀)) (fun N => P (N + N₀)) (fun N => ξ (N + N₀)) (fun N => hξ (N + N₀))
  exact fun ε hε => (tendsto_add_atTop_iff_nat N₀).1 (h5 ε hε)

lemma ratioPilot_meas (D : GridDesign d J) (η : ℝ) (N : ℕ) : Measurable (ratioPilot D η N) := by
  unfold ratioPilot
  refine Measurable.const_mul (Finset.measurable_sum _ fun m _ => ?_) _
  exact Real.measurable_log.comp ((measurable_coefVal_normSq _).div (measurable_coefVal_normSq _))

/-- `cor_closedform_estimator` for the pilot of the companion paper: no hypothesis on the pilot is left but the range of `η`. -/
theorem cor_closedform_estimator_ratio (Mo : GridModelPaperEv (withBasis D (bβ β)) f μ (eβ β) β γ γR) (A : AssD bβ eβ ℓ lo hi β γ γR)
    (R : RegC2 bβ eβ f lo hi) {b₀ : ℝ} (hb₀ : b₀ ∈ Ioo lo hi) {η : ℝ} (h1 : (d : ℝ) / (8 * β) < η) (h2 : η < min (1 / 2) (1 - d / (4 * min (gam1 γ γR) 2)))
    {Ω : ℕ → Type} {mΩ : ∀ N, MeasurableSpace (Ω N)} {P : (N : ℕ) → Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    (ξ : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin (D.n N))) (hξ : ∀ N, HasLaw (ξ N) (multivariateGaussian 0 (D.S f N)) (P N)) (l : ℕ → ℝ) (i : Fin (J + 2)) :
    TendstoInDistribution (fun N ω => stdErr D bβ eβ ℓ μ β γ l i N (clampB lo hi b₀ (ratioPilot D η N (ξ N ω).ofLp)) (ξ N ω).ofLp) atTop id P (gaussianReal 0 1) :=
  (cor_closedform_estimator (ℓ := ℓ) Mo A R hb₀ ξ hξ _ (ratioPilot_meas D η) (ratioPilot_rate (ℓ := ℓ) Mo A R h1 h2 ξ hξ)).2 l i
end Est
end RvQ

