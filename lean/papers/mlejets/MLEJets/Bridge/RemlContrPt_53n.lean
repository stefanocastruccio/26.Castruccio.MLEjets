import MLEJets.Bridge.RemlGlsTSeq_53n
import MLEJets.Bridge.DprL4_51v

/-!
# the pointwise nuisance remainder of the contrasts from that of the full data

For regressors/contrasts data `D` over covariance data `C` with a whitened form `Σₙ(u,η) = Vₙ(I+Eₙ(u,η))Vₙᵀ`
(spectrum of `I+E` in `[c₁,C₁]` on `𝒰ₙ × H`, and the quadratic-form Lipschitz bound in `u` of `dAdm_Dpr_ev_gen`):

* **`R53n.contrNuisPt_gen_53n`**: if the full-data nuisance remainder `Rₙ(u,η)` tends to `0` in `P₀`-probability at
  `(u,η)`, `η, η₀ ∈ H`, so does the nuisance remainder of the contrast experiment `contrCov C A` (under its own
  law `N(0,AᵀΣ₀A)`). Proof: `Rᴬₙ(u,η)(Aᵀy) = Rₙ(u,η)(y) − (mixed Dpr) + ½(mixed T)(y)` (`contr_nuisRem_eq_53n`);
  the mixed `Dpr` is deterministic and `o(1)` (`dAdm_Dpr_ev_gen`); the two `u`-increments of `T` tend to `0` in
  probability (`glsT_abs_tendsto_53n`), because `‖E(u,η) − E(0,η)‖_op → 0` by the Lipschitz bound.
* **`R53n.contrNuisPt_L4_53n`**: the same from the hypotheses of `MeanData.dAdm_Dpr_ev_L4` (an `L²` representation
  with (F1), (E), (F2) on `H`, `EnvInt`, …).

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.Bridge.R53n

open MeasureTheory Filter Topology Set Matrix ProbabilityTheory GaussianLean GaussianLean.Skeleton.LK
open MLEJets.MeanE GaussianLean.L2Compression
open scoped ENNReal Matrix.Norms.L2Operator

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {m : ℕ → ℕ} {r₀ : ℕ}

/-- Measurability of the nuisance remainder of a covariance experiment. -/
lemma measurable_nuisRem_53n {k : ℕ → ℕ} (C : CovData k q N) (n : ℕ) (u : Fin q → ℝ) (η : N) :
    Measurable (fun y => nuisRem C.toExper n u η y) := by
  have hlog : ∀ (u' : Fin q → ℝ) (η' : N), Measurable (fun y => C.logLik n u' η' y) := fun u' η' => by
    unfold CovData.logLik
    exact Real.measurable_log.comp ((GaussianLean.Density.measurable_mvGaussianPDFReal _).div
      (GaussianLean.Density.measurable_mvGaussianPDFReal _))
  exact ((hlog u η).sub (hlog 0 η)).sub ((hlog u C.η₀).sub (hlog 0 C.η₀))

/-- **The law of the contrasts**: probabilities of the contrast experiment are `P₀`-probabilities of `Aᵀy`. -/
lemma contr_prob_eq_53n (D : MeanData m q N r₀) (n : ℕ) (u : Fin q → ℝ) (η : N) (ε : ℝ) :
    Pb (contrCov D.C D.A D.A_inj).toExper D.C.η₀ n
        {w | ε ≤ |nuisRem (contrCov D.C D.A D.A_inj).toExper n u η w|} =
      multivariateGaussian 0 (D.C.Sig n 0 D.C.η₀)
        {y | ε ≤ |nuisRem (contrCov D.C D.A D.A_inj).toExper n u η (AsymptoticStats.matCLM (D.A n)ᵀ y)|} := by
  have hlaw : multivariateGaussian 0 ((D.A n)ᵀ * D.C.Sig n 0 D.C.η₀ * D.A n) =
      (multivariateGaussian 0 (D.C.Sig n 0 D.C.η₀)).map (AsymptoticStats.matCLM (D.A n)ᵀ) := by
    have := AsymptoticStats.map_contrast_multivariateGaussian (D.AM n) (0 : Fin r₀ → ℝ)
      (D.C.Sig_pd n 0 D.C.η₀).posSemidef
    rw [mulVec_zero] at this
    simpa using this.symm
  show multivariateGaussian 0 ((D.A n)ᵀ * D.C.Sig n 0 D.C.η₀ * D.A n) _ = _
  rw [hlaw, Measure.map_apply (AsymptoticStats.matCLM (D.A n)ᵀ).continuous.measurable]
  · rfl
  · exact measurableSet_le measurable_const (measurable_nuisRem_53n _ n u η).abs

/-- `‖E(u,η) − E(0,η)‖ → 0` from the quadratic-form Lipschitz bound. -/
lemma tendsto_E_sub_53n {E : ∀ n, (Fin q → ℝ) → N → Matrix (Fin (m n)) (Fin (m n)) ℝ}
    (hEh : ∀ n u η, (E n u η).IsHermitian) {H : Set N}
    (hLip : ∀ T ε : ℝ, 0 ≤ T → 0 < ε → ∀ᶠ n in atTop, ∀ u v : Fin q → ℝ, ‖u‖ ≤ T → ‖v‖ ≤ T → ∀ η ∈ H,
      ∀ y : Fin (m n) → ℝ, |y ⬝ᵥ E n u η *ᵥ y - y ⬝ᵥ E n v η *ᵥ y| ≤ q * ε * (y ⬝ᵥ y) * ‖u - v‖)
    (u : Fin q → ℝ) {η : N} (hη : η ∈ H) :
    Tendsto (fun n => ‖E n u η - E n 0 η‖) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro δ hδ
  set ε' := δ / (2 * ((q : ℝ) * ‖u‖ + 1)) with hε'
  have hε'0 : 0 < ε' := by positivity
  filter_upwards [hLip ‖u‖ ε' (norm_nonneg _) hε'0] with n hn
  have hB : 0 ≤ (q : ℝ) * ε' * ‖u‖ := by positivity
  have hle : ‖E n u η - E n 0 η‖ ≤ q * ε' * ‖u‖ := by
    refine norm_le_of_quad ((hEh n u η).sub (hEh n 0 η)) hB fun y => ?_
    have := hn u 0 le_rfl (by simp) η hη y
    rw [sub_zero] at this
    rw [sub_mulVec, dotProduct_sub]
    calc _ ≤ q * ε' * (y ⬝ᵥ y) * ‖u‖ := this
      _ = q * ε' * ‖u‖ * (y ⬝ᵥ y) := by ring
  rw [dist_zero_right, norm_norm]
  refine lt_of_le_of_lt hle ?_
  have h1 : (q : ℝ) * ε' * ‖u‖ = δ * ((q * ‖u‖) / (2 * ((q : ℝ) * ‖u‖ + 1))) := by
    rw [hε']; field_simp
  rw [h1]
  have h2 : (q * ‖u‖) / (2 * ((q : ℝ) * ‖u‖ + 1)) < 1 := by
    rw [div_lt_one (by positivity)]; nlinarith [norm_nonneg u, (Nat.cast_nonneg q : (0 : ℝ) ≤ q)]
  nlinarith

set_option maxHeartbeats 1000000 in
/-- **The pointwise nuisance remainder of the contrasts from that of the full data** (see the module docstring). -/
theorem contrNuisPt_gen_53n (D : MeanData m q N r₀) {V : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ}
    {E : ∀ n, (Fin q → ℝ) → N → Matrix (Fin (m n)) (Fin (m n)) ℝ} (hEh : ∀ n u η, (E n u η).IsHermitian)
    (hSig : ∀ n u η, D.C.Sig n u η = V n * (1 + E n u η) * (V n)ᵀ) (hE0 : ∀ n, E n 0 D.C.η₀ = 0)
    {𝒰 : ℕ → Set (Fin q → ℝ)} {H : Set N} {c₁ C₁ : ℝ} (hc₁ : 0 < c₁)
    (hS : ∀ᶠ n in atTop, ∀ u ∈ 𝒰 n, ∀ η ∈ H, ∀ i,
      c₁ ≤ 1 + (hEh n u η).eigenvalues i ∧ 1 + (hEh n u η).eigenvalues i ≤ C₁)
    (hLip : ∀ T ε : ℝ, 0 ≤ T → 0 < ε → ∀ᶠ n in atTop, ∀ u v : Fin q → ℝ, ‖u‖ ≤ T → ‖v‖ ≤ T → ∀ η ∈ H,
      ∀ y : Fin (m n) → ℝ, |y ⬝ᵥ E n u η *ᵥ y - y ⬝ᵥ E n v η *ᵥ y| ≤ q * ε * (y ⬝ᵥ y) * ‖u - v‖)
    (hball : ∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : Fin q → ℝ) T ⊆ 𝒰 n) (hη0 : D.C.η₀ ∈ H)
    (u : Fin q → ℝ) {η : N} (hη : η ∈ H)
    (hfull : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => Pb D.C.toExper D.C.η₀ n {y | ε ≤ |nuisRem D.C.toExper n u η y|}) atTop (𝓝 0))
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => Pb (contrCov D.C D.A D.A_inj).toExper D.C.η₀ n
      {w | ε ≤ |nuisRem (contrCov D.C D.A D.A_inj).toExper n u η w|}) atTop (𝓝 0) := by
  -- invertibility of `V`
  have hVV : ∀ n, D.C.Sig n 0 D.C.η₀ = V n * (V n)ᵀ := fun n => by
    rw [hSig, hE0, add_zero, Matrix.mul_one]
  have hV : ∀ n, IsUnit (V n).det := fun n => by
    have h := (D.C.Sig_pd n 0 D.C.η₀).det_pos
    rw [hVV, det_mul, det_transpose] at h
    exact isUnit_iff_ne_zero.2 fun h0 => by rw [h0, mul_zero] at h; exact lt_irrefl _ h
  -- spectra
  set C' := max C₁ 1
  have hC' : 0 < C' := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hsp : ∀ η' ∈ H, ∀ᶠ n in atTop,
      (∀ i, c₁ ≤ 1 + (hEh n u η').eigenvalues i ∧ 1 + (hEh n u η').eigenvalues i ≤ C') ∧
      (∀ i, c₁ ≤ 1 + (hEh n 0 η').eigenvalues i ∧ 1 + (hEh n 0 η').eigenvalues i ≤ C') := fun η' hη' => by
    filter_upwards [hS, hball ‖u‖] with n hn hb
    have hu : u ∈ 𝒰 n := hb (by simp)
    have h0 : (0 : Fin q → ℝ) ∈ 𝒰 n := hb (by simp)
    exact ⟨fun i => ⟨(hn u hu η' hη' i).1, (hn u hu η' hη' i).2.trans (le_max_left _ _)⟩,
      fun i => ⟨(hn 0 h0 η' hη' i).1, (hn 0 h0 η' hη' i).2.trans (le_max_left _ _)⟩⟩
  -- the two increments of `T`
  have hT : ∀ η' ∈ H, ∀ ε' : ℝ, 0 < ε' → Tendsto (fun n => multivariateGaussian 0 (D.C.Sig n 0 D.C.η₀)
      {y : EuclideanSpace ℝ (Fin (m n)) | ε' ≤ |glsT_53n (D.C.Sig n u η')⁻¹ (D.Mx n) y.ofLp -
        glsT_53n (D.C.Sig n 0 η')⁻¹ (D.Mx n) y.ofLp|}) atTop (𝓝 0) := fun η' hη' ε' hε' => by
    have h := glsT_abs_tendsto_53n V hV (fun n => E n u η') (fun n => E n 0 η') (fun n => hEh n u η')
      (fun n => hEh n 0 η') hc₁ hC' (hsp η' hη') (tendsto_E_sub_53n hEh hLip u hη') D.Mx D.M_inj hε'
    simpa only [hVV, hSig] using h
  -- the profile correction
  obtain ⟨D', hD'adm, hD'eq⟩ := D.dAdm_Dpr_ev_gen hEh hSig hE0 hc₁ hS hLip hball (Eventually.of_forall
    fun n => subset_rfl)
  set ε' := ε / (8 * (‖u‖ + 1))
  have hε' : 0 < ε' := by positivity
  have hDpr : ∀ᶠ n in atTop, |D.Dpr n u η - D.Dpr n 0 η - (D.Dpr n u D.C.η₀ - D.Dpr n 0 D.C.η₀)| < ε / 4 := by
    filter_upwards [hD'adm.2 ‖u‖ ε' hε', hD'eq] with n hn he
    rw [← he]
    have h1 := hn u 0 le_rfl (by simp) η hη
    have h2 := hn u 0 le_rfl (by simp) D.C.η₀ hη0
    rw [sub_zero] at h1 h2
    have h3 : 2 * (ε' * ‖u‖) < ε / 4 := by
      have e : 2 * (ε' * ‖u‖) = ε / 4 * (‖u‖ / (‖u‖ + 1)) := by simp only [ε']; field_simp; ring
      rw [e]
      have : ‖u‖ / (‖u‖ + 1) < 1 := by rw [div_lt_one (by positivity)]; linarith
      nlinarith
    calc _ ≤ |D' n u η - D' n 0 η| + |D' n u D.C.η₀ - D' n 0 D.C.η₀| := abs_sub _ _
      _ ≤ ε' * ‖u‖ + ε' * ‖u‖ := add_le_add h1 h2
      _ < ε / 4 := by linarith
  -- combination
  have hsum := ((hfull (ε / 4) (by positivity)).add (hT η hη (ε / 2) (by positivity))).add
    (hT D.C.η₀ hη0 (ε / 2) (by positivity))
  rw [add_zero, add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Eventually.of_forall fun n => zero_le) ?_
  filter_upwards [hDpr] with n hn
  rw [contr_prob_eq_53n]
  refine (measure_mono fun y hy => ?_).trans ((measure_union_le _ _).trans
    (add_le_add_left (measure_union_le _ _) _))
  simp only [mem_ofPred_eq, mem_union] at hy ⊢
  rw [contr_nuisRem_eq_53n] at hy
  by_contra hcon
  simp only [not_or, not_le] at hcon
  obtain ⟨⟨h1, h2⟩, h3⟩ := hcon
  have h1' : |nuisRem D.C.toExper n u η y| < ε / 4 := h1
  have key : |nuisRem D.C.toExper n u η y -
      (D.Dpr n u η - D.Dpr n 0 η - (D.Dpr n u D.C.η₀ - D.Dpr n 0 D.C.η₀)) +
      (1 / 2) * (glsT_53n (D.C.Sig n u η)⁻¹ (D.Mx n) y.ofLp - glsT_53n (D.C.Sig n 0 η)⁻¹ (D.Mx n) y.ofLp -
        (glsT_53n (D.C.Sig n u D.C.η₀)⁻¹ (D.Mx n) y.ofLp -
          glsT_53n (D.C.Sig n 0 D.C.η₀)⁻¹ (D.Mx n) y.ofLp))| < ε := by
    rw [abs_lt] at h1' h2 h3 hn ⊢
    constructor <;> linarith [h1'.1, h1'.2, h2.1, h2.2, h3.1, h3.2, hn.1, hn.2]
  linarith

set_option maxHeartbeats 1000000 in
/-- **The pointwise nuisance remainder of the contrasts, `L²` form**: the hypotheses of
`MeanData.dAdm_Dpr_ev_L4`, `η, η₀ ∈ H`, and the full-data remainder at `(u,η)`. -/
theorem contrNuisPt_L4_53n (D : MeanData m q N r₀) {X : Type*} [MeasurableSpace X]
    {R : MLEJets.Bridge.L2Rep q N m X}
    {V : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ} (hW : R.WhitensCov D.C.Sig V) (hη : R.η₀ = D.C.η₀)
    {𝒰 : ℕ → Set (Fin q → ℝ)} {H : Set N} {c₁ C₁ : ℝ} (hc₁ : 0 < c₁) (hS : R.SpecOn 𝒰 H c₁ C₁)
    (hE : R.HE 𝒰 H) (hF2 : R.HF2 H)
    (hrm : ∀ n u η, AEStronglyMeasurable (R.r n u η) (R.ν n))
    (hdm : ∀ n a u η, AEStronglyMeasurable (R.dr n a u η) (R.ν n)) (hI : ∀ᶠ n in atTop, R.EnvInt n)
    (hr0 : ∀ᶠ n in atTop, ∀ η ∈ H, Integrable (fun x => |R.r n 0 η x| * chrW (R.φ n) x) (R.ν n))
    (hball : ∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : Fin q → ℝ) T ⊆ 𝒰 n) (hη0 : D.C.η₀ ∈ H)
    (u : Fin q → ℝ) {η : N} (hηH : η ∈ H)
    (hfull : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => Pb D.C.toExper D.C.η₀ n {y | ε ≤ |nuisRem D.C.toExper n u η y|}) atTop (𝓝 0))
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => Pb (contrCov D.C D.A D.A_inj).toExper D.C.η₀ n
      {w | ε ≤ |nuisRem (contrCov D.C D.A D.A_inj).toExper n u η w|}) atTop (𝓝 0) := by
  refine contrNuisPt_gen_53n D (V := V) (E := fun n u η => R.Eη n u η)
    (fun n u η => l2Mat_isHermitian _ _) (fun n u η => sig_eq_of_whitens_l2 D.C hW n u η)
    (fun n => by
      show l2Mat (R.ν n) (R.φ n) (R.r n 0 D.C.η₀) = 0
      have : R.r n 0 D.C.η₀ = 0 := funext fun x => hη ▸ R.r_zero n x
      rw [this]; ext i l; simp [l2Mat]) hc₁ hS ?_ hball hη0 u hηH hfull ε hε
  intro T ε hT hε
  filter_upwards [hF2 T ε hε, hE, hI, hr0, hball (T + 1)] with n h2 hEn hIn hr0n hbn u v hu hv η hη y
  exact MLEJets.Bridge.L2Rep.quad_Eη_sub_le_L4 hT hε.le (fun w hw => hEn w (hbn hw) η hη) (fun w => hrm n w η)
    (fun w a => hdm n a w η) hIn (hr0n η hη) (fun w hw a => h2 w hw η hη a) hu hv y

end MLEJets.Bridge.R53n
