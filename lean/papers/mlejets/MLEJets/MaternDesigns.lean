import MLEJets.MaternWitness
import MLEJets.DesignsPaper

/-!
# Main-text `thm:designs` on the Matérn witness (`d = 4`, unit cube)

The concrete Matérn data `maternP1 hα hβ id (cubePt 4)` of `MaternWitness.lean` (`f_u = e^{u₁}(αe^{u₀/α}+|ω|²)^{-β}`,
`θ_J = u₀`, `τ = u₁`): every hypothesis of `designs_paper` is discharged.

* `maternDens_slow_unif`, `maternDens_ratio_unif`: `ass:tr-density`(i)–(ii) for `(a+|ω|²)^{-β}` with the same
  constants for all `a` in a compact subset of `(0,∞)` (the uniformity hypothesis of `gd-cor:minimax`);
* `maternFd`: the derivative of `x ↦ f_{xe₀}`, its local domination, continuity and the score bounds
  `|s_x| ≤ β/α`, `s_x² ≤ β²e^{2x/α}|ω|^{-4}`;
* **`designs_matern_witness`**: (i) `(I_n)_{ττ} = n/2`; (ii) `(I_n)_{ττ} ≤ Cn`, `log (I_n)_{ττ}/log n → 1`;
  `(I_n)_{JJ}/log n → β²/(64π²)` and `I^eff_n/log n → β²/(64π²)`; (iii) every measurable estimator of the range
  coordinate has local minimax risk at least `64π²/(β² log n)` asymptotically.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.Part1Lower

open Filter Topology MeasureTheory Set GaussianLean GaussianLean.Taper

local notation "E4" => EuclideanSpace ℝ (Fin 4)

/-- `ass:tr-density`(ii) for `(a + |ω|²)^{-ν}`, one `ρ` for every `a > 0` (proof of `maternBoundaryDensity`). -/
theorem maternDens_slow_unif {d : ℕ} {ν : ℝ} (hν0 : 0 ≤ ν) {R : ℝ} (hR : 0 < R) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ₀ : ℝ, ∀ a : ℝ, 0 < a → ∀ ω ζ : EuclideanSpace ℝ (Fin d), ρ₀ ≤ ‖ω‖ → ‖ζ‖ ≤ R →
      maternDens a ν ω ≤ (1 + ε) * maternDens a ν (ω + ζ) := by
  have hcont : ContinuousAt (fun t : ℝ => (1 + t) ^ ν) 0 :=
    ((continuous_const.add continuous_id).rpow_const fun _ => Or.inr hν0).continuousAt
  obtain ⟨δ, hδ, hδc⟩ := Metric.continuousAt_iff.1 hcont ε hε
  set c := 2 * R + R ^ 2
  have hc : 0 < c := by positivity
  refine ⟨max 1 (2 * c / δ), fun α hα ω ζ hω hζ => ?_⟩
  set x := ‖ω‖
  set y := ‖ω + ζ‖
  have hx1 : 1 ≤ x := le_trans (le_max_left _ _) hω
  have hx0 : 0 < x := by linarith
  have hy : y ≤ x + R := (norm_add_le _ _).trans (by linarith)
  have hy0 : 0 ≤ y := norm_nonneg _
  have hP : 0 < α + x ^ 2 := by positivity
  have hQ : 0 < α + y ^ 2 := by positivity
  have hfpos : 0 < maternDens α ν (ω + ζ) := Real.rpow_pos_of_pos hQ _
  have hratio : maternDens α ν ω / maternDens α ν (ω + ζ) = ((α + y ^ 2) / (α + x ^ 2)) ^ ν := by
    show (α + x ^ 2) ^ (-ν) / (α + y ^ 2) ^ (-ν) = _
    rw [Real.rpow_neg hP.le, Real.rpow_neg hQ.le, inv_div_inv, Real.div_rpow hQ.le hP.le]
  rw [← div_le_iff₀ hfpos, hratio]
  have hr : (α + y ^ 2) / (α + x ^ 2) ≤ 1 + c / x := by
    rw [div_le_iff₀ hP]
    have hcx : c * x ≤ c / x * (α + x ^ 2) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hx0]; nlinarith
    have : y ^ 2 ≤ (x + R) ^ 2 := pow_le_pow_left₀ hy0 hy 2
    nlinarith
  have hcxδ : c / x < δ := by
    rw [div_lt_iff₀ hx0]
    have h2 : 2 * c / δ ≤ x := le_trans (le_max_right _ _) hω
    rw [div_le_iff₀ hδ] at h2
    nlinarith
  have hcx0 : 0 ≤ c / x := by positivity
  have h3 := hδc (x := c / x) (by rw [Real.dist_eq, sub_zero, abs_of_nonneg hcx0]; exact hcxδ)
  simp only [add_zero, Real.one_rpow, Real.dist_eq] at h3
  have h4 : ((α + y ^ 2) / (α + x ^ 2)) ^ ν ≤ (1 + c / x) ^ ν :=
    Real.rpow_le_rpow (by positivity) hr hν0
  linarith [(abs_lt.1 h3).2]

/-- `ass:tr-density`(i) for `(a + |ω|²)^{-ν}` with one constant for all `a ∈ [a₁, a₂]`. -/
theorem maternDens_ratio_unif {d : ℕ} {ν : ℝ} (hν : (d : ℝ) < 2 * ν) {a₁ a₂ : ℝ} (ha₁ : 0 < a₁) :
    ∃ Cf : ℝ, ∀ a, a₁ ≤ a → a ≤ a₂ → DensityRatio (maternDens (d := d) a ν) Cf (2 * ν) := by
  have hν0 : 0 ≤ ν := by have : (0 : ℝ) ≤ d := by positivity
                         linarith
  have ha₂ : 0 < max a₂ a₁ := lt_max_of_lt_right ha₁
  obtain ⟨c₁, C₁, hc₁, hb₁⟩ := (maternBoundaryDensity (d := d) ha₁ hν).bounds
  obtain ⟨c₂, C₂, hc₂, hb₂⟩ := (maternBoundaryDensity (d := d) ha₂ hν).bounds
  refine ⟨C₁ / c₂, fun a h1 h2 => ?_⟩
  have ha : 0 < a := lt_of_lt_of_le ha₁ h1
  have hmono : ∀ {b b' : ℝ}, 0 < b → b ≤ b' → ∀ ω : EuclideanSpace ℝ (Fin d),
      maternDens b' ν ω ≤ maternDens b ν ω := fun {b b'} hb hbb' ω =>
    Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
  refine ⟨fun ω => maternDens_pos ha ν ω, (maternDens_continuous ha ν).measurable, by linarith, fun ω η => ?_⟩
  exact peetre_upper hc₂ (by linarith) (fun ω => ((hb₂ ω).1).trans (hmono ha (h2.trans (le_max_left _ _)) ω))
    (fun ω => (hmono ha₁ h1 ω).trans (hb₁ ω).2) ω η

/-- The derivative of `x ↦ f_{xe₀}(ω) = (αe^{x/α} + |ω|²)^{-β}`. -/
def maternFd (α β x : ℝ) (ω : E4) : ℝ := Real.exp (x / α) * (-β) * (α * Real.exp (x / α) + ‖ω‖ ^ 2) ^ (-β - 1)

lemma maternFd_hasDerivAt {α : ℝ} (hα : 0 < α) (β : ℝ) (ω : E4) (x : ℝ) :
    HasDerivAt (fun t => maternDens (α * Real.exp (t / α)) β ω) (maternFd α β x ω) x := by
  have hh : HasDerivAt (fun s : ℝ => α * Real.exp (s / α) + ‖ω‖ ^ 2) (Real.exp (x / α)) x := by
    have := (((hasDerivAt_id x).div_const α).exp.const_mul α).add_const (‖ω‖ ^ 2)
    simp only [id] at this
    convert this using 1
    field_simp
  have hp := hh.rpow_const (p := -β) (Or.inl (by positivity))
  convert hp using 1
  all_goals first | (simp only [maternFd]; ring) | (funext t; rfl) | rfl

lemma maternCurve {α β : ℝ} (hα : 0 < α) (hβ : 2 < β) (n : ℕ) (x : ℝ) (ω : E4) :
    fCurve (maternP1 hα hβ id (cubePt 4)) 0 n x ω = maternDens (α * Real.exp (x / α)) β ω := by
  simp [fCurve, maternP1, maternFam]

lemma maternFd_div {α : ℝ} (hα : 0 < α) (β x : ℝ) (ω : E4) :
    maternFd α β x ω / maternDens (α * Real.exp (x / α)) β ω =
      -β * Real.exp (x / α) / (α * Real.exp (x / α) + ‖ω‖ ^ 2) := by
  have hP : 0 < α * Real.exp (x / α) + ‖ω‖ ^ 2 := by positivity
  have hf : 0 < (α * Real.exp (x / α) + ‖ω‖ ^ 2) ^ (-β) := Real.rpow_pos_of_pos hP _
  simp only [maternFd, maternDens]
  rw [Real.rpow_sub_one hP.ne']
  field_simp

lemma maternFd_continuous_x {α : ℝ} (hα : 0 < α) (β : ℝ) (ω : E4) : Continuous fun x => maternFd α β x ω := by
  have he : Continuous fun x : ℝ => Real.exp (x / α) := Real.continuous_exp.comp (continuous_id.div_const α)
  exact (he.mul continuous_const).mul ((continuous_const.mul he).add continuous_const |>.rpow_const
    fun x => Or.inl (add_pos_of_pos_of_nonneg (mul_pos hα (Real.exp_pos _)) (sq_nonneg _)).ne')

lemma maternFd_continuous_ω {α : ℝ} (hα : 0 < α) (β x : ℝ) : Continuous (maternFd α β x) := by
  exact continuous_const.mul ((continuous_const.add (continuous_norm.pow 2)).rpow_const
    fun ω => Or.inl (add_pos_of_pos_of_nonneg (mul_pos hα (Real.exp_pos _)) (sq_nonneg _)).ne')

/-- Local domination of `maternFd`: on `|x - x₀| < 1`, `|Fd_x| ≤ βe^{M/α}(αe^{-M/α}+|ω|²)^{-β-1}`, `M = |x₀|+1`. -/
lemma maternFd_dom {α β : ℝ} (hα : 0 < α) (hβ : 2 < β) (x₀ : ℝ) :
    ∃ B : E4 → ℝ, Integrable B ∧ ∀ x ∈ Metric.ball x₀ 1, ∀ ω, |maternFd α β x ω| ≤ B ω := by
  set M := |x₀| + 1
  set a₁ := α * Real.exp (-M / α)
  have ha₁ : 0 < a₁ := by positivity
  refine ⟨fun ω => β * Real.exp (M / α) * maternDens a₁ (β + 1) ω,
    (maternDens_integrable ha₁ (by push_cast; linarith)).const_mul _, fun x hx ω => ?_⟩
  have hxM : |x| ≤ M := by
    rw [Metric.mem_ball, Real.dist_eq] at hx
    have := abs_sub_abs_le_abs_sub x x₀
    simp only [M]; linarith
  have hβ0 : 0 < β := by linarith
  have hP : 0 < α * Real.exp (x / α) + ‖ω‖ ^ 2 := by positivity
  have he1 : Real.exp (x / α) ≤ Real.exp (M / α) :=
    Real.exp_le_exp.2 (div_le_div_of_nonneg_right ((le_abs_self x).trans hxM) hα.le)
  have he2 : a₁ ≤ α * Real.exp (x / α) := by
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (div_le_div_of_nonneg_right ?_ hα.le)) hα.le
    linarith [neg_abs_le x]
  have hr : (α * Real.exp (x / α) + ‖ω‖ ^ 2) ^ (-β - 1) ≤ maternDens a₁ (β + 1) ω := by
    simp only [maternDens]
    rw [show -(β + 1) = -β - 1 by ring]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
  have hr0 : 0 ≤ (α * Real.exp (x / α) + ‖ω‖ ^ 2) ^ (-β - 1) := (Real.rpow_pos_of_pos hP _).le
  simp only [maternFd]
  rw [abs_mul, abs_mul, abs_neg, abs_of_pos (Real.exp_pos _), abs_of_pos hβ0, abs_of_nonneg hr0]
  calc Real.exp (x / α) * β * (α * Real.exp (x / α) + ‖ω‖ ^ 2) ^ (-β - 1)
      = β * Real.exp (x / α) * (α * Real.exp (x / α) + ‖ω‖ ^ 2) ^ (-β - 1) := by ring
    _ ≤ β * Real.exp (M / α) * maternDens a₁ (β + 1) ω := by
      gcongr

set_option maxHeartbeats 1000000 in
/-- **Main-text `thm:designs` on the Matérn witness** (`d = 4`, `D = [0,1]⁴`, the cube design, `θ_J = u₀` the range
coordinate with `A = β²`, `τ = u₁`): (i) `(I_n)_{ττ} = n/2`; (ii) `(I_n)_{ττ} ≤ Cn` and `log(I_n)_{ττ}/log n → 1`;
`(I_n)_{JJ}/log n → β²/(64π²)`, `I^eff_n/log n → β²/(64π²)`; (iii) for every measurable estimator `θ̂_n` and every
`c < 64π²/β²`, eventually in `M` and `n`, some `|x| ≤ M(log n)^{-1/2}` has `log n · E_{xe₀}(θ̂_n − θ₀ − x)² > c`. -/
theorem designs_matern_witness {α β : ℝ} (hα : 0 < α) (hβ : 2 < β) :
    let C := maternP1 hα hβ id (cubePt 4)
    let I := C.toCovData (fun n => cubePt_injective (by norm_num) n) (fun _ u _ ω => maternFam_pos hα β u ω)
      (maternDrE α β)
    (∀ n, I.info n C.η0 1 1 = (n : ℝ) / 2) ∧
    (∃ Cu : ℝ, ∀ n : ℕ, 1 ≤ n → I.info n C.η0 1 1 ≤ Cu * (n : ℝ) ^ (1 : ℝ)) ∧
    Tendsto (fun n : ℕ => Real.log (I.info n C.η0 1 1) / Real.log n) atTop (𝓝 1) ∧
    Tendsto (fun n : ℕ => I.info n C.η0 0 0 / Real.log n) atTop (𝓝 (β ^ 2 / (64 * Real.pi ^ 2))) ∧
    Tendsto (fun n : ℕ => GaussianLean.Skeleton.P2effInfo (I.info n C.η0) 0 / Real.log n) atTop
      (𝓝 (β ^ 2 / (64 * Real.pi ^ 2))) ∧
    (∀ (θhat : ∀ n, EuclideanSpace ℝ (Fin (C.K n)) → ℝ), (∀ n, Measurable (θhat n)) → ∀ θ0 : ℝ, ∀ c : ℝ,
      c < 64 * Real.pi ^ 2 / β ^ 2 →
      ∀ᶠ M in atTop, ∀ᶠ n : ℕ in atTop,
        ∃ x ∈ Icc (-(M / √(Real.log n))) (M / √(Real.log n)),
          ENNReal.ofReal c < ENNReal.ofReal (Real.log n) *
            ∫⁻ y, ENNReal.ofReal ((θhat n y - θ0 - x) ^ 2) ∂(ProbabilityTheory.multivariateGaussian 0
              (C.Sig n (x • (Pi.single 0 1 : Fin 2 → ℝ)) C.η0))) := by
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
  obtain ⟨Cf, hCf⟩ := maternDens_ratio_unif (d := 4) (ν := β) (by push_cast; linarith)
    (a₁ := α * Real.exp (-1 / α)) (a₂ := α * Real.exp (1 / α)) (by positivity)
  have hUf : ∀ n x, |x| ≤ 1 → DensityRatio (fCurve C 0 n x) Cf (2 * β) := by
    intro n x hx1
    have e : fCurve C 0 n x = maternDens (α * Real.exp (x / α)) β := funext fun ω => maternCurve hα hβ n x ω
    rw [e]
    refine hCf _ (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (div_le_div_of_nonneg_right ?_ hα.le)) hα.le)
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (div_le_div_of_nonneg_right ?_ hα.le)) hα.le)
    · linarith [neg_abs_le x]
    · linarith [le_abs_self x]
  have hUeven : ∀ n x, |x| ≤ 1 → ∀ ω, fCurve C 0 n x (-ω) = fCurve C 0 n x ω := by
    intro n x _ ω
    rw [maternCurve hα hβ, maternCurve hα hβ, maternDens_even]
  have hUslow : ∀ R : ℝ, ∀ η > 0, ∃ ρ : ℝ, ∀ n x, |x| ≤ 1 → ∀ ω ζ : E4, ρ ≤ ‖ω‖ → ‖ζ‖ ≤ R →
      fCurve C 0 n x ω ≤ (1 + η) * fCurve C 0 n x (ω + ζ) := by
    intro R η hη
    obtain ⟨ρ, hρ⟩ := maternDens_slow_unif (d := 4) hβ0.le (lt_max_of_lt_right one_pos : (0 : ℝ) < max R 1) hη
    refine ⟨ρ, fun n x _ ω ζ hω hζ => ?_⟩
    rw [maternCurve hα hβ, maternCurve hα hβ]
    exact hρ _ (by positivity) ω ζ hω (hζ.trans (le_max_left _ _))
  have hUbdd : ∃ B : ℝ, ∀ n x, |x| ≤ 1 → ∀ ω, |maternFd α β x ω / fCurve C 0 n x ω| ≤ B := by
    refine ⟨β / α, fun n x _ ω => ?_⟩
    rw [maternCurve hα hβ, maternFd_div hα, abs_div, abs_mul, abs_neg, abs_of_pos hβ0,
      abs_of_pos (Real.exp_pos _), abs_of_pos (by positivity)]
    rw [div_le_div_iff₀ (by positivity) hα]
    have : α * Real.exp (x / α) ≤ α * Real.exp (x / α) + ‖ω‖ ^ 2 := by nlinarith [sq_nonneg ‖ω‖]
    nlinarith [Real.exp_pos (x / α)]
  have hUA : ∀ η > 0, ∃ δ > 0, ∃ ρ : ℝ, ∀ n x, |x| ≤ δ → ∀ ω : E4, ρ ≤ ‖ω‖ →
      (maternFd α β x ω / fCurve C 0 n x ω) ^ 2 ≤ (β ^ 2 + η) * ‖ω‖ ^ (-((4 : ℕ) : ℝ)) := by
    intro η hη
    set δ := α / 2 * Real.log (1 + η / β ^ 2)
    have hηβ : 0 < η / β ^ 2 := by positivity
    have hδ : 0 < δ := mul_pos (by positivity) (Real.log_pos (by linarith))
    refine ⟨δ, hδ, 1, fun n x hx ω hω => ?_⟩
    have hω0 : 0 < ‖ω‖ := by linarith
    rw [maternCurve hα hβ, maternFd_div hα]
    set e := Real.exp (x / α)
    have he : e ^ 2 ≤ 1 + η / β ^ 2 := by
      have : e ^ 2 = Real.exp (2 * (x / α)) := by rw [← Real.exp_natCast_mul]; norm_num [e]
      rw [this, ← Real.exp_log (by positivity : (0 : ℝ) < 1 + η / β ^ 2)]
      refine Real.exp_le_exp.2 ?_
      have : x ≤ δ := (le_abs_self x).trans hx
      have h2 : 2 * (x / α) ≤ 2 * (δ / α) := by gcongr
      calc 2 * (x / α) ≤ 2 * (δ / α) := h2
        _ = Real.log (1 + η / β ^ 2) := by simp only [δ]; field_simp
    have hP : ‖ω‖ ^ 2 ≤ α * e + ‖ω‖ ^ 2 := by have : 0 < α * e := by positivity
                                              linarith
    have hpow : ‖ω‖ ^ (-((4 : ℕ) : ℝ)) = 1 / (‖ω‖ ^ 2) ^ 2 := by
      rw [Real.rpow_neg hω0.le, Real.rpow_natCast]; ring
    rw [hpow, div_pow, neg_mul, neg_sq, mul_pow]
    rw [div_le_iff₀ (by positivity)]
    have h1 : (β ^ 2 + η) * (1 / (‖ω‖ ^ 2) ^ 2) * (α * e + ‖ω‖ ^ 2) ^ 2 ≥ β ^ 2 + η := by
      have hq : (‖ω‖ ^ 2) ^ 2 ≤ (α * e + ‖ω‖ ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) hP 2
      rw [mul_assoc, ge_iff_le]
      refine le_mul_of_one_le_right (by positivity) ?_
      rw [one_div_mul_eq_div, le_div_iff₀ (by positivity), one_mul]; exact hq
    have h2 : β ^ 2 * e ^ 2 ≤ β ^ 2 + η := by
      have := mul_le_mul_of_nonneg_left he (sq_nonneg β)
      rw [mul_add, mul_one, mul_div_cancel₀ _ (by positivity)] at this; exact this
    linarith
  have hD := designs_paper (d := 4) (by norm_num) 0 (maternBoundaryScore hα hβ0) (by positivity)
    (maternScore_even α β) C (maternBoundaryDensity (d := 4) hα (by push_cast; linarith))
    (maternDens_even α β) hx (fun _ u _ ω => maternFam_pos hα β u ω) (DrE := maternDrE α β) hdrm hdri hDs
    unitCube_bounded (unitCube_convex.addHaar_frontier volume) (by rw [unitCube_volume]; norm_num)
    (fun n => rfl) (fun n j => cubePt_mem j) 1 (maternScore_one α β) hFd
    (fun n x => (maternFd_continuous_ω hα β x).measurable) (fun n ω => maternFd_continuous_x hα β ω)
    (fun n x₀ => by obtain ⟨B, hB, hBb⟩ := maternFd_dom hα hβ x₀; exact ⟨1, one_pos, B, hB, hBb⟩) hlip
    one_pos hUf hUeven hUslow hUbdd hUA
  obtain ⟨hi, hup, hint, hbd, hmm⟩ := hD
  have hdes := assDesign_cube (d := 4) (by norm_num)
  have hκ : (volume (closure (unitCube 4))).toReal / (2 * (2 * Real.pi) ^ 4) * (β ^ 2 * Vd 4) / ((4 : ℕ) : ℝ) =
      β ^ 2 / (64 * Real.pi ^ 2) := by
    rw [unitCube_volume, Vd_four]; push_cast; field_simp; ring
  have hκ' : 1 / ((volume (closure (unitCube 4))).toReal * β ^ 2 * Vd 4 / (2 * ((4 : ℕ) : ℝ) *
      (2 * Real.pi) ^ 4)) = 64 * Real.pi ^ 2 / β ^ 2 := by
    rw [unitCube_volume, Vd_four]; push_cast; field_simp; ring
  have hγ1 : (1 : ℝ) - 2 * (![2, 0] : Fin 2 → ℝ) 1 / ((4 : ℕ) : ℝ) = 1 := by simp
  obtain ⟨hb1, hb2⟩ := hbd hdes
  rw [hκ] at hb1 hb2
  obtain ⟨Cu, hCu⟩ := hup 1 (by decide)
  refine ⟨hi, ⟨Cu, fun n hn => by have := hCu n hn; rwa [hγ1] at this⟩, by
    have := hint hdes 1 (by decide); rwa [hγ1] at this, hb1, hb2, fun θhat hT θ0 c hc => ?_⟩
  exact hmm θhat hT θ0 c (by rw [hκ']; exact hc)

end MLEJets.Part1Lower
