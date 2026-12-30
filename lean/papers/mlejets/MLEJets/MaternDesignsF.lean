import MLEJets.DesignsPaperF
import MLEJets.MaternDesigns

/-!
# The paper's assumptions for the Matérn witness, and `designs_paper_F` on it

For `maternP1 hα hβ id (cubePt 4)` (`f_u = e^{u₁}(αe^{u₀/α}+|ω|²)^{-β}`, `d = 4`, `θ_J = u₀`, `τ = u₁`):
`ass:ellip` (`maternAssEllip`), `ass:score`(a) + `ass:regjet` at the truth with `γ = (2,0)`, `A = (β²,1)`
(`maternAssScoreRegjet`), the uniformity clause on the submodel `|x| ≤ 1` (`maternAssUnifCurve`), and
**`designs_matern_F`**: `designs_paper_F` on the witness, (ii) at the boundary order and (iii) for the full model.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.Part1Lower

open Filter Topology MeasureTheory Set GaussianLean GaussianLean.R1 GaussianLean.Taper Metric
open scoped InnerProductSpace

local notation "E4" => EuclideanSpace ℝ (Fin 4)

/-- `1/(a+|ω|²) ≤ 2max(1,1/a₁)w_2(ω)` for `a ≥ a₁ > 0`. -/
lemma inv_add_sq_le_wP2 {d : ℕ} {a₁ a : ℝ} (ha₁ : 0 < a₁) (h : a₁ ≤ a) (ω : EuclideanSpace ℝ (Fin d)) :
    1 / (a + ‖ω‖ ^ 2) ≤ 2 * max 1 (1 / a₁) * wP 2 ω := by
  set r := ‖ω‖
  set M := max 1 (1 / a₁)
  have hr : 0 ≤ r := norm_nonneg _
  have hM1 : 1 ≤ M := le_max_left _ _
  have hMa : 1 ≤ M * a := by
    have : 1 ≤ M * a₁ := by
      calc (1 : ℝ) = 1 / a₁ * a₁ := by field_simp
        _ ≤ M * a₁ := mul_le_mul_of_nonneg_right (le_max_right _ _) ha₁.le
    nlinarith
  have hw : wP 2 ω = 1 / (1 + r) ^ 2 := by
    unfold wP; rw [Real.rpow_neg (by linarith), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      one_div]
  have ha : 0 < a := lt_of_lt_of_le ha₁ h
  rw [hw, div_le_iff₀ (by positivity),
    show 2 * M * (1 / (1 + r) ^ 2) * (a + r ^ 2) = 2 * M * (a + r ^ 2) / (1 + r) ^ 2 by ring,
    le_div_iff₀ (by positivity), one_mul]
  nlinarith [sq_nonneg (r - 1), mul_le_mul_of_nonneg_right hM1 (sq_nonneg r)]

/-- `|∂_{ω_k} log (a+|ω|²)^{-β}| ≤ 2β(3/2 + 1/(2a₁))/(1+|ω|)` for `a ≥ a₁ > 0`. -/
lemma maternDens_logGrad {d : ℕ} {a₁ a β : ℝ} (ha₁ : 0 < a₁) (h : a₁ ≤ a) (hβ : 0 ≤ β)
    (ω : EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    |fderiv ℝ (fun ξ => Real.log (maternDens a β ξ)) ω (EuclideanSpace.single k 1)| ≤
      2 * β * (3 / 2 + 1 / (2 * a₁)) / (1 + ‖ω‖) := by
  have ha : 0 < a := lt_of_lt_of_le ha₁ h
  have he : (fun ξ : EuclideanSpace ℝ (Fin d) => Real.log (maternDens a β ξ)) =
      fun ξ => -β * Real.log (a + ‖ξ‖ ^ 2) := funext fun ξ => by
    simp only [maternDens]; rw [Real.log_rpow (by positivity)]
  have hP : a + ‖ω‖ ^ 2 ≠ 0 := by positivity
  have hd := (((hasStrictFDerivAt_norm_sq ω).hasFDerivAt.const_add a).log hP).const_mul (-β)
  have hfd : fderiv ℝ (fun ξ : EuclideanSpace ℝ (Fin d) => -β * Real.log (a + ‖ξ‖ ^ 2)) ω
      (EuclideanSpace.single k 1) = -β * ((a + ‖ω‖ ^ 2)⁻¹ * (2 * ⟪ω, EuclideanSpace.single k (1 : ℝ)⟫_ℝ)) := by
    rw [hd.fderiv]; simp
  rw [he, hfd]
  set r := ‖ω‖
  have hin : |⟪ω, EuclideanSpace.single k (1 : ℝ)⟫_ℝ| ≤ r := by
    have := abs_real_inner_le_norm ω (EuclideanSpace.single k (1 : ℝ))
    have hn1 : ‖EuclideanSpace.single k (1 : ℝ)‖ = 1 := by simp
    rwa [hn1, mul_one] at this
  have hP0 : 0 < a + r ^ 2 := by positivity
  rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg hβ, abs_of_pos (inv_pos.2 hP0), abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hr : 0 ≤ r := norm_nonneg _
  rw [le_div_iff₀ (by positivity)]
  have key : r * (1 + r) ≤ (3 / 2 + 1 / (2 * a₁)) * (a + r ^ 2) := by
    have h1 : 1 / 2 ≤ (1 / (2 * a₁)) * a := by
      rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]; nlinarith
    nlinarith [sq_nonneg (r - 1), (by positivity : 0 ≤ 1 / (2 * a₁))]
  calc β * ((a + r ^ 2)⁻¹ * (2 * |⟪ω, EuclideanSpace.single k 1⟫_ℝ|)) * (1 + r)
      ≤ β * ((a + r ^ 2)⁻¹ * (2 * r)) * (1 + r) := by gcongr
    _ = 2 * β * (r * (1 + r)) / (a + r ^ 2) := by field_simp
    _ ≤ 2 * β * ((3 / 2 + 1 / (2 * a₁)) * (a + r ^ 2)) / (a + r ^ 2) := by gcongr
    _ = 2 * β * (3 / 2 + 1 / (2 * a₁)) := by field_simp

lemma maternDens_differentiable {d : ℕ} {a : ℝ} (ha : 0 < a) (β : ℝ) :
    Differentiable ℝ (maternDens (d := d) a β) := fun ω =>
  ((differentiableAt_const a).add ((hasStrictFDerivAt_norm_sq ω).hasFDerivAt.differentiableAt)).rpow_const
    (Or.inl (by positivity : (0 : ℝ) < a + ‖ω‖ ^ 2).ne')

/-- `∂_x` of the score along the submodel, `x ↦ -βe^{x/α}/(αe^{x/α}+|ω|²)`. -/
def maternS2 (α β x : ℝ) (ω : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  ((-β * (Real.exp (x / α) * (1 / α))) * (α * Real.exp (x / α) + ‖ω‖ ^ 2) -
    (-β * Real.exp (x / α)) * Real.exp (x / α)) / (α * Real.exp (x / α) + ‖ω‖ ^ 2) ^ 2

lemma maternAssEllip {α β : ℝ} (hα : 0 < α) (hβ : 2 < β) : AssEllipP 4 (maternDens α β) β where
  beta := by norm_num; linarith
  even := maternDens_even α β
  cont := maternDens_continuous hα β
  bounds := (maternBoundaryDensity (d := 4) hα (by push_cast; linarith)).bounds

lemma maternAssScoreRegjet {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    AssScoreRegjet 4 2 (maternDens α β) (maternScore α β) ![2, 0] ![β ^ 2, 1] where
  γ_nonneg := fun a => by fin_cases a <;> simp
  env := by
    refine ⟨max (β * (2 * max 1 (1 / α))) 1, fun a ω => ?_⟩
    fin_cases a
    · show |-β / (α + ‖ω‖ ^ 2)| ≤ _ * wP 2 ω
      rw [abs_div, abs_neg, abs_of_pos hβ, abs_of_pos (by positivity), div_eq_mul_one_div]
      calc β * (1 / (α + ‖ω‖ ^ 2)) ≤ β * (2 * max 1 (1 / α) * wP 2 ω) :=
            mul_le_mul_of_nonneg_left (inv_add_sq_le_wP2 hα le_rfl ω) hβ.le
        _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by unfold wP; positivity)
    · show |(1 : ℝ)| ≤ _ * wP 0 ω
      simp only [wP, neg_zero, Real.rpow_zero, mul_one, abs_one]
      exact le_max_right _ _
  diff := (maternBoundaryScore hα hβ).diff
  grad := by
    obtain ⟨C, hC⟩ := (maternBoundaryScore hα hβ).grad
    exact ⟨C, fun a ω => (hC a ω).trans_eq (by rw [wP_mul_wP_one])⟩
  f_diff := maternDens_differentiable hα β
  logGrad := ⟨_, fun ω k => maternDens_logGrad hα le_rfl hβ.le ω k⟩
  A_pos := fun a => by
    fin_cases a
    · exact pow_pos hβ 2
    · norm_num
  asymp := fun a η hη => by
    fin_cases a
    · obtain ⟨R, hR⟩ := (maternBoundaryScore hα hβ).limJ η hη
      refine ⟨R, fun ω hω => ?_⟩
      have h := hR ω hω
      simp only [Fin.zero_eta, Matrix.cons_val_zero]
      rwa [show (2 : ℝ) * 2 = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    · refine ⟨0, fun ω _ => ?_⟩
      simp [maternScore_one, hη.le]

lemma maternS2_eq {α : ℝ} (hα : 0 < α) (β x : ℝ) (ω : EuclideanSpace ℝ (Fin 4)) :
    maternS2 α β x ω = -β * Real.exp (x / α) * ‖ω‖ ^ 2 / (α * (α * Real.exp (x / α) + ‖ω‖ ^ 2) ^ 2) := by
  have hP : 0 < α * Real.exp (x / α) + ‖ω‖ ^ 2 := by positivity
  unfold maternS2
  field_simp
  ring

lemma maternAssUnifCurve {α β : ℝ} (hα : 0 < α) (hβ : 2 < β) :
    AssUnifCurve (maternP1 hα hβ id (cubePt 4)) 0 (fun _ => maternFd α β) (fun _ => maternS2 α β) 1 := by
  have hβ0 : 0 < β := by linarith
  set a₁ := α * Real.exp (-1 / α)
  have ha₁ : 0 < a₁ := by positivity
  have hlow : ∀ x : ℝ, |x| ≤ 1 → a₁ ≤ α * Real.exp (x / α) := fun x hx =>
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (div_le_div_of_nonneg_right (by linarith [neg_abs_le x])
      hα.le)) hα.le
  have hup : ∀ x : ℝ, |x| ≤ 1 → Real.exp (x / α) ≤ Real.exp (1 / α) := fun x hx =>
    Real.exp_le_exp.2 (div_le_div_of_nonneg_right ((le_abs_self x).trans hx) hα.le)
  have hc : ∀ n x, fCurve (maternP1 hα hβ id (cubePt 4)) 0 n x = maternDens (α * Real.exp (x / α)) β :=
    fun n x => funext fun ω => maternCurve hα hβ n x ω
  refine ⟨fun n x _ => by rw [hc]; exact maternDens_differentiable (by positivity) β, ⟨_, fun n x hx ω k => by
    rw [hc]; exact maternDens_logGrad ha₁ (hlow x hx) hβ0.le ω k⟩, ⟨β * Real.exp (1 / α) * (2 * max 1 (1 / a₁)),
    fun n x hx ω => ?_⟩, fun n x _ ω => ?_, ⟨β * Real.exp (1 / α) / α * (2 * max 1 (1 / a₁)), fun n x hx ω => ?_⟩,
    fun n x _ ω => by rw [hc, maternDens_even]⟩
  · rw [hc, maternFd_div hα, abs_div, abs_mul, abs_neg, abs_of_pos hβ0, abs_of_pos (Real.exp_pos _),
      abs_of_pos (by positivity), div_eq_mul_one_div, show (((4 : ℕ) : ℝ) / 2) = 2 by norm_num]
    calc β * Real.exp (x / α) * (1 / (α * Real.exp (x / α) + ‖ω‖ ^ 2))
        ≤ β * Real.exp (1 / α) * (2 * max 1 (1 / a₁) * wP 2 ω) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hup x hx) hβ0.le) (inv_add_sq_le_wP2 ha₁ (hlow x hx) ω)
            (by positivity) (by positivity)
      _ = _ := by ring
  · -- the derivative of the score in `x`
    have hh : HasDerivAt (fun s : ℝ => α * Real.exp (s / α) + ‖ω‖ ^ 2) (Real.exp (x / α)) x := by
      have := (((hasDerivAt_id x).div_const α).exp.const_mul α).add_const (‖ω‖ ^ 2)
      simp only [id] at this
      convert this using 1
      field_simp
    have hn : HasDerivAt (fun s : ℝ => -β * Real.exp (s / α)) (-β * (Real.exp (x / α) * (1 / α))) x := by
      have := ((hasDerivAt_id x).div_const α).exp.const_mul (-β)
      simpa only [id] using this
    have hq := hn.div hh (by positivity)
    refine hq.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    show maternFd α β t ω / fCurve (maternP1 hα hβ id (cubePt 4)) 0 n t ω = _
    rw [hc, maternFd_div hα]
    rfl
  · rw [maternS2_eq hα, show (((4 : ℕ) : ℝ) / 2) = 2 by norm_num]
    have hP : 0 < α * Real.exp (x / α) + ‖ω‖ ^ 2 := by positivity
    have hr : ‖ω‖ ^ 2 ≤ α * Real.exp (x / α) + ‖ω‖ ^ 2 := by
      have : 0 < α * Real.exp (x / α) := by positivity
      linarith
    rw [abs_div, abs_mul, abs_mul, abs_neg, abs_of_pos hβ0, abs_of_pos (Real.exp_pos _),
      abs_of_nonneg (sq_nonneg _), abs_of_pos (by positivity)]
    calc β * Real.exp (x / α) * ‖ω‖ ^ 2 / (α * (α * Real.exp (x / α) + ‖ω‖ ^ 2) ^ 2)
        ≤ β * Real.exp (x / α) * (α * Real.exp (x / α) + ‖ω‖ ^ 2) /
            (α * (α * Real.exp (x / α) + ‖ω‖ ^ 2) ^ 2) := by gcongr
      _ = β * Real.exp (x / α) / α * (1 / (α * Real.exp (x / α) + ‖ω‖ ^ 2)) := by field_simp
      _ ≤ β * Real.exp (1 / α) / α * (2 * max 1 (1 / a₁) * wP 2 ω) :=
          mul_le_mul (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hup x hx) hβ0.le) hα.le)
            (inv_add_sq_le_wP2 ha₁ (hlow x hx) ω) (by positivity) (by positivity)
      _ = β * Real.exp (1 / α) / α * (2 * max 1 (1 / a₁)) * wP 2 ω := by ring

set_option maxHeartbeats 1000000 in
/-- **`designs_paper_F` on the Matérn witness**: every hypothesis discharged from the paper-level assumptions
(`maternAssEllip`, `maternAssScoreRegjet`, `maternAssUnifCurve`, the Gram condition, `ass:design` for the cube
design). (i) `(I_n)_{ττ} = n/2`; (ii) `(I_n)_{JJ}/log n → β²/(64π²)`, `I^eff/log n → β²/(64π²)`; (iii) for the
full model: for every measurable estimator of the range coordinate and `c < 64π²/β²`, eventually in `M` and `n`
some `u ∈ ℝ²` with `‖u‖ ≤ M(log n)^{-1/2}` has `log n · E_u(θ̂ - θ₀ - u₀)² > c`. -/
theorem designs_matern_F {α β : ℝ} (hα : 0 < α) (hβ : 2 < β) :
    let C := maternP1 hα hβ id (cubePt 4)
    let I := C.toCovData (fun n => cubePt_injective (by norm_num) n) (fun _ u _ ω => maternFam_pos hα β u ω)
      (maternDrE α β)
    (∀ n, I.info n C.η0 1 1 = (n : ℝ) / 2) ∧
    Tendsto (fun n : ℕ => I.info n C.η0 0 0 / Real.log n) atTop (𝓝 (β ^ 2 / (64 * Real.pi ^ 2))) ∧
    Tendsto (fun n : ℕ => GaussianLean.Skeleton.P2effInfo (I.info n C.η0) 0 / Real.log n) atTop
      (𝓝 (β ^ 2 / (64 * Real.pi ^ 2))) ∧
    (∀ (θhat : ∀ n, EuclideanSpace ℝ (Fin (C.K n)) → ℝ), (∀ n, Measurable (θhat n)) → ∀ θ0 : ℝ, ∀ c : ℝ,
      c < 64 * Real.pi ^ 2 / β ^ 2 →
      ∀ᶠ M in atTop, ∀ᶠ n : ℕ in atTop,
        ∃ u : Fin 2 → ℝ, ‖u‖ ≤ M / √(Real.log n) ∧
          ENNReal.ofReal c < ENNReal.ofReal (Real.log n) *
            ∫⁻ y, ENNReal.ofReal ((θhat n y - (θ0 + u 0)) ^ 2) ∂(ProbabilityTheory.multivariateGaussian 0
              (C.Sig n u C.η0))) := by
  intro C I
  have hβ0 : 0 < β := by linarith
  have hx : ∀ n, Function.Injective (C.x n) := fun n => cubePt_injective (by norm_num) n
  have hdrm : ∀ n η a, Measurable fun ω => maternDrE α β n 0 η ω (Pi.single a 1) := fun n η a => by
    have : (fun ω => maternDrE α β n 0 η ω (Pi.single a 1)) = maternScore α β a :=
      funext fun ω => maternDrE_zero hα β n η a ω
    rw [this]; exact maternScore_measurable α β a
  have hdri := Bridge.P1CovData.integrable_dSig_of_dom (C := C) (maternDrE α β) hdrm
    (fun n η a => maternDrE_dom hα hβ n η a)
  have hDs : ∀ n b ω, maternDrE α β n 0 C.η0 ω (Pi.single b 1) = maternScore α β b ω :=
    fun n b ω => maternDrE_zero hα β n C.η0 b ω
  -- the submodel inputs
  have hFd : ∀ n x ω, HasDerivAt (fun t => C.F n (t • Pi.single 0 1) C.η0 ω) (maternFd α β x ω) x := by
    intro n x ω
    have h := maternFd_hasDerivAt hα β ω x
    refine h.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    exact maternCurve hα hβ n t ω
  have hlip : ∀ n x, ∃ ε > 0, ∃ b : E4 → ℝ, Integrable b ∧ ∀ ω, ∀ t ∈ Metric.ball (0 : ℝ) ε,
      |C.F n ((x + t) • Pi.single 0 1) C.η0 ω - C.F n (x • Pi.single 0 1) C.η0 ω| ≤ b ω * |t| := by
    intro n x
    obtain ⟨B, hB, hBb⟩ := maternFd_dom hα hβ x
    refine ⟨1, one_pos, B, hB, fun ω t ht => ?_⟩
    have hmv := (convex_ball x 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun s => C.F n (s • Pi.single 0 1) C.η0 ω) (f' := fun s => maternFd α β s ω)
      (fun s _ => (hFd n s ω).hasDerivWithinAt) (fun s hs => by rw [Real.norm_eq_abs]; exact hBb s hs ω)
      (Metric.mem_ball_self one_pos) (by
        rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left]
        rwa [Metric.mem_ball, Real.dist_eq, sub_zero] at ht)
    simpa [Real.norm_eq_abs] using hmv
  have hFds : ∀ (n : ℕ) (ω : E4), maternFd α β 0 ω / C.f0 ω = maternScore α β 0 ω := fun n ω => by
    have h := maternFd_div hα β 0 ω
    simp only [zero_div, Real.exp_zero, mul_one] at h
    exact h
  have hgram := (maternBoundaryScore hα hβ0).gram
  have hD := designs_paper_F (d := 4) (by norm_num) 0 C (maternAssEllip hα hβ) (maternAssScoreRegjet hα hβ0)
    (by norm_num) (fun a => by fin_cases a <;> intro hne <;> first | exact absurd rfl hne | norm_num) hgram
    (maternScore_even α β) hx (fun _ u _ ω => maternFam_pos hα β u ω) (DrE := maternDrE α β) hdrm hdri hDs
    unitCube_bounded (unitCube_convex.addHaar_frontier volume) (by rw [unitCube_volume]; norm_num)
    (fun n => rfl) (fun n j => cubePt_mem j) 1 (maternScore_one α β) (Fd := fun _ => maternFd α β) hFd
    (fun n x => (maternFd_continuous_ω hα β x).measurable) (fun n ω => maternFd_continuous_x hα β ω)
    (fun n x₀ => by obtain ⟨B, hB, hBb⟩ := maternFd_dom hα hβ x₀; exact ⟨1, one_pos, B, hB, hBb⟩) hlip hFds
    one_pos (maternAssUnifCurve hα hβ)
  obtain ⟨hi, -, -, hbd, -, hfull⟩ := hD
  have hdes := assDesign_cube (d := 4) (by norm_num)
  have hA0 : (![β ^ 2, 1] : Fin 2 → ℝ) 0 = β ^ 2 := rfl
  have hκ : (volume (closure (unitCube 4))).toReal / (2 * (2 * Real.pi) ^ 4) * ((![β ^ 2, 1] : Fin 2 → ℝ) 0 *
      Vd 4) / ((4 : ℕ) : ℝ) = β ^ 2 / (64 * Real.pi ^ 2) := by
    rw [hA0, unitCube_volume, Vd_four]; push_cast; field_simp; ring
  have hκ' : 1 / ((volume (closure (unitCube 4))).toReal * (![β ^ 2, 1] : Fin 2 → ℝ) 0 * Vd 4 /
      (2 * ((4 : ℕ) : ℝ) * (2 * Real.pi) ^ 4)) = 64 * Real.pi ^ 2 / β ^ 2 := by
    rw [hA0, unitCube_volume, Vd_four]; push_cast; field_simp; ring
  obtain ⟨hb1, hb2⟩ := hbd hdes
  rw [hκ] at hb1 hb2
  exact ⟨hi, hb1, hb2, fun θhat hT θ0 c hc => hfull θhat hT θ0 c (by rw [hκ']; exact hc)⟩

end MLEJets.Part1Lower
