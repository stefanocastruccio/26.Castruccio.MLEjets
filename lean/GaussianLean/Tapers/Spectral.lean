import GaussianLean.Tapers.Decay

/-!
# Fourier tapers IV: tapered exponentials in `L²(f)` (`gd-lem:taperc`) (route 3)

For a spectral density `f` with the ratio bound of Assumption `ass:tr-density`(i) (`DensityRatio f C_f M_f`) and a
nonzero taper `g` (`χ`, possibly complex), with `F = 𝓕g` and `q_k = F(· - k)`:

* `‖q_k‖²_f ≥ c f(k)` for all `k` (`qnorm_ge`), `c > 0` depending only on `g`, `C_f`, `M_f` (uniform over the
  densities with these constants: `qnorm_ge_uniform`; likewise `qinner_le_uniform`, `qinner_normalized_le_uniform`); the proof uses a ball on
  which `|𝓕g| ≥ c₀` (Fourier injectivity), so it needs only `g ≢ 0`, as in the paper;
* `|⟨q_l,q_k⟩_f| ≤ C_M √(f(k)f(l)) (1+|k-l|)^{-M}` and `|⟨ũ_l, ũ_k⟩| ≤ C_M (1+|k-l|)^{-M}` (`qinner_le`,
  `qinner_normalized_le`): `gd-lem:taperc`(2), first claim;
* `∫ W f |ũ_k|² ≤ C W(k)` when `W(ω) ≤ (1+|ω-k|)^A W(k)`, and `‖G ũ_k‖ ≤ C B w_γ(k)` when `|G| ≤ B w_γ`
  (`weighted_qnorm_le`, `symbol_qnorm_le`): `gd-lem:taperc`(4);
* the quantitative form `|‖q_k‖² - f(k)∫|F|²| ≤ f(k)(ε ∫|F|² + (C_f+1) τ_R)` (`qnorm_sub_le`) and, under
  Assumption `ass:tr-density`(ii) (`SlowVar`), `‖q_k‖² = (2π)^d ‖χ‖₂² f(k) {1+o(1)}` (`qnorm_asymp`):
  `gd-lem:taperc`(1).
-/


noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace GaussianLean.Taper

open MeasureTheory

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- Assumption `ass:tr-density`(i) (ratio part): `f > 0` measurable with
`f(ω)/f(η) ≤ C_f (1+|ω-η|)^{M_f}`. (`M_f ≥ 0` is listed as a field; it follows from the ratio bound when
`V ≠ 0`, so this adds nothing.) Evenness and integrability of `f` are not needed here. -/
structure DensityRatio (f : V → ℝ) (Cf Mf : ℝ) : Prop where
  pos : ∀ ω, 0 < f ω
  meas : Measurable f
  Mf_nonneg : 0 ≤ Mf
  ratio : ∀ ω η, f ω ≤ Cf * (1 + ‖ω - η‖) ^ Mf * f η

lemma DensityRatio.one_le_Cf {f : V → ℝ} {Cf Mf : ℝ} (hf : DensityRatio f Cf Mf) : 1 ≤ Cf := by
  have h := hf.ratio 0 0
  simp only [sub_self, norm_zero, add_zero, Real.one_rpow, mul_one] at h
  have := hf.pos 0
  nlinarith

/-- `‖q_k‖²_{L²(f)} = ∫ f |F(ω - k)|²`, where `F = 𝓕χ` and `q_k = F(· - k)`. -/
def qnorm (f : V → ℝ) (F : V → ℂ) (k : V) : ℝ := ∫ ω, f ω * ‖F (ω - k)‖ ^ 2

/-- `⟨q_l, q_k⟩_{L²(f)} = ∫ f q_l conj(q_k)`. -/
def qinner (f : V → ℝ) (F : V → ℂ) (k l : V) : ℂ :=
  ∫ ω, ((f ω : ℝ) : ℂ) * ((starRingEnd ℂ) (F (ω - k)) * F (ω - l))

lemma DensityRatio.integrable_qnorm {f : V → ℝ} {Cf Mf : ℝ} (hf : DensityRatio f Cf Mf) {F : V → ℂ}
    (hF : RapidDecay F) (hc : Continuous F) (k : V) :
    Integrable (fun ω => f ω * ‖F (ω - k)‖ ^ 2) := by
  have hw := (hF.integrable_weight_sq hc Mf).comp_sub_right k
  refine (hw.const_mul (Cf * f k)).mono' ?_ ?_
  · exact (hf.meas.aestronglyMeasurable.mul
      ((hc.comp (continuous_id.sub continuous_const)).norm.pow 2).aestronglyMeasurable)
  · refine Filter.Eventually.of_forall (fun ω => ?_)
    have h1 := hf.ratio ω k
    have h2 := (hf.pos ω).le
    rw [Real.norm_of_nonneg (by positivity)]
    calc f ω * ‖F (ω - k)‖ ^ 2 ≤ (Cf * (1 + ‖ω - k‖) ^ Mf * f k) * ‖F (ω - k)‖ ^ 2 := by gcongr
      _ = Cf * f k * ((1 + ‖ω - k‖) ^ Mf * ‖F (ω - k)‖ ^ 2) := by ring

/-- **`gd-lem:taperc`, first claim**: `‖q_k‖² ≥ c f(k)` for all `k`, with `c > 0` depending only on the taper
and on `C_f`, `M_f`: uniform over all densities `f` with the same ratio constants. -/
theorem qnorm_ge_uniform {g : V → ℂ} (hg : IsCTaper g) (hne : ∃ x, g x ≠ 0) {Cf Mf : ℝ} (hCf : 0 < Cf) :
    ∃ c > 0, ∀ f : V → ℝ, DensityRatio f Cf Mf → ∀ k : V, c * f k ≤ qnorm f (angFT g) k := by
  obtain ⟨ζ₀, r, hr, c₀, hc₀, hball⟩ := hg.exists_ball_angFT_ge hne
  set K := Cf * (1 + (‖ζ₀‖ + r)) ^ Mf
  have hK : 0 < K := by have : 0 < 1 + (‖ζ₀‖ + r) := by positivity
                        positivity
  set vB := (volume : Measure V).real (Metric.ball (0 : V) r)
  have hvB : 0 < vB := by
    simp only [vB, Measure.real]
    exact ENNReal.toReal_pos (Metric.measure_ball_pos _ _ hr).ne' measure_ball_lt_top.ne
  refine ⟨c₀ ^ 2 / K * vB, by positivity, fun f hf k => ?_⟩
  set s := Metric.ball (k + ζ₀) r
  have hint := hf.integrable_qnorm hg.rapidDecay hg.continuous_angFT k
  have hlow : ∀ ω ∈ s, c₀ ^ 2 / K * f k ≤ f ω * ‖angFT g (ω - k)‖ ^ 2 := by
    intro ω hω
    have hd : (ω - k) ∈ Metric.ball ζ₀ r := by
      rw [Metric.mem_ball, dist_eq_norm]
      rw [Metric.mem_ball, dist_eq_norm] at hω
      have : ω - k - ζ₀ = ω - (k + ζ₀) := by abel
      rwa [this]
    have hF : c₀ ≤ ‖angFT g (ω - k)‖ := hball _ hd
    have hkω : ‖k - ω‖ ≤ ‖ζ₀‖ + r := by
      have : k - ω = -((ω - k - ζ₀) + ζ₀) := by abel
      rw [this, norm_neg]
      calc ‖ω - k - ζ₀ + ζ₀‖ ≤ ‖ω - k - ζ₀‖ + ‖ζ₀‖ := norm_add_le _ _
        _ ≤ r + ‖ζ₀‖ := by
          have : ‖ω - k - ζ₀‖ < r := by rw [← dist_eq_norm]; exact hd
          linarith
        _ = ‖ζ₀‖ + r := by ring
    have hrat := hf.ratio k ω
    have hpow : (1 + ‖k - ω‖) ^ Mf ≤ (1 + (‖ζ₀‖ + r)) ^ Mf :=
      Real.rpow_le_rpow (by positivity) (by linarith) hf.Mf_nonneg
    have hfω : f k ≤ K * f ω := by
      calc f k ≤ Cf * (1 + ‖k - ω‖) ^ Mf * f ω := hrat
        _ ≤ Cf * (1 + (‖ζ₀‖ + r)) ^ Mf * f ω := by
          gcongr; exact (hf.pos ω).le
    have h1 : f k / K ≤ f ω := by rw [div_le_iff₀ hK]; linarith
    have h2 : c₀ ^ 2 ≤ ‖angFT g (ω - k)‖ ^ 2 := pow_le_pow_left₀ hc₀.le hF 2
    calc c₀ ^ 2 / K * f k = c₀ ^ 2 * (f k / K) := by ring
      _ ≤ ‖angFT g (ω - k)‖ ^ 2 * f ω :=
          mul_le_mul h2 h1 (by have := hf.pos k; positivity) (by positivity)
      _ = _ := by ring
  have hset := setIntegral_ge_of_const_le_real (μ := volume) Metric.isOpen_ball.measurableSet
    measure_ball_lt_top.ne hlow hint.integrableOn
  have hvol : (volume : Measure V).real s = vB := by
    simp only [s, vB, Measure.real]
    rw [Measure.addHaar_ball_center]
  rw [hvol] at hset
  calc c₀ ^ 2 / K * vB * f k = c₀ ^ 2 / K * f k * vB := by ring
    _ ≤ ∫ ω in s, f ω * ‖angFT g (ω - k)‖ ^ 2 := hset
    _ ≤ qnorm f (angFT g) k := by
        apply setIntegral_le_integral hint
        exact Filter.Eventually.of_forall (fun ω => by have := (hf.pos ω).le; positivity)

/-- `gd-lem:taperc`, first claim, for one density (`qnorm_ge_uniform`). -/
theorem qnorm_ge {f : V → ℝ} {Cf Mf : ℝ} (hf : DensityRatio f Cf Mf) {g : V → ℂ} (hg : IsCTaper g)
    (hne : ∃ x, g x ≠ 0) :
    ∃ c > 0, ∀ k : V, c * f k ≤ qnorm f (angFT g) k := by
  obtain ⟨c, hc, h⟩ := qnorm_ge_uniform hg hne (lt_of_lt_of_le one_pos hf.one_le_Cf)
  exact ⟨c, hc, h f hf⟩


/-- Geometric mean of the ratio bounds at `k` and `l`:
`f(ω) ≤ C_f √(f(k) f(l)) (1+|ω-k|)^{M_f/2} (1+|ω-l|)^{M_f/2}`. -/
lemma DensityRatio.le_geom {f : V → ℝ} {Cf Mf : ℝ} (hf : DensityRatio f Cf Mf) (ω k l : V) :
    f ω ≤ Cf * Real.sqrt (f k * f l) * ((1 + ‖ω - k‖) ^ (Mf / 2) * (1 + ‖ω - l‖) ^ (Mf / 2)) := by
  have hk := one_add_norm_pos (ω - k)
  have hl := one_add_norm_pos (ω - l)
  have hCf : 0 ≤ Cf := by linarith [hf.one_le_Cf]
  have h1 := hf.ratio ω k
  have h2 := hf.ratio ω l
  have hfω := (hf.pos ω).le
  have hsq : f ω ^ 2 ≤ (Cf * (1 + ‖ω - k‖) ^ Mf * f k) * (Cf * (1 + ‖ω - l‖) ^ Mf * f l) := by
    rw [sq]; exact mul_le_mul h1 h2 hfω (by have := (hf.pos k).le; positivity)
  have hs := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq hfω] at hs
  refine hs.trans (le_of_eq ?_)
  have e1 : Real.sqrt ((1 + ‖ω - k‖) ^ Mf) = (1 + ‖ω - k‖) ^ (Mf / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hk.le]; ring_nf
  have e2 : Real.sqrt ((1 + ‖ω - l‖) ^ Mf) = (1 + ‖ω - l‖) ^ (Mf / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hl.le]; ring_nf
  have hfk := (hf.pos k).le
  have hfl := (hf.pos l).le
  have : (Cf * (1 + ‖ω - k‖) ^ Mf * f k) * (Cf * (1 + ‖ω - l‖) ^ Mf * f l) =
      (Cf * Cf) * ((1 + ‖ω - k‖) ^ Mf * (1 + ‖ω - l‖) ^ Mf) * (f k * f l) := by ring
  rw [this, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_mul_self hCf,
    Real.sqrt_mul (by positivity), e1, e2]
  ring

/-- **`gd-lem:taperc`(2), first claim, unnormalized**: for every `M ≥ 0`,
`|⟨q_l, q_k⟩_f| ≤ C_M √(f(k) f(l)) (1+|k-l|)^{-M}`. -/
theorem qinner_le_uniform {Cf Mf : ℝ} (hCf : 0 ≤ Cf) {F : V → ℂ} (hF : RapidDecay F)
    (hc : Continuous F) (M : ℝ) (hM : 0 ≤ M) :
    ∃ C, 0 ≤ C ∧ ∀ f : V → ℝ, DensityRatio f Cf Mf →
      ∀ k l : V, ‖qinner f F k l‖ ≤ C * Real.sqrt (f k * f l) * (1 + ‖k - l‖) ^ (-M) := by
  obtain ⟨C, hC0, hC⟩ := hF.offdiag_le (Mf / 2) M hM
  refine ⟨Cf * C, by positivity, fun f hf k l => ?_⟩
  set G : V → ℝ := fun ω => (1 + ‖ω - k‖) ^ (Mf / 2) * ‖F (ω - k)‖ * ((1 + ‖ω - l‖) ^ (Mf / 2) * ‖F (ω - l)‖)
  have hGi : Integrable G := hF.offdiag_integrable hc (Mf / 2) k l
  have hs : 0 ≤ Real.sqrt (f k * f l) := Real.sqrt_nonneg _
  calc ‖qinner f F k l‖ ≤ ∫ ω, ‖((f ω : ℝ) : ℂ) * ((starRingEnd ℂ) (F (ω - k)) * F (ω - l))‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ ω, Cf * Real.sqrt (f k * f l) * G ω := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall (fun ω => norm_nonneg _))
          (hGi.const_mul _) (Filter.Eventually.of_forall (fun ω => ?_))
        have hgeom := hf.le_geom ω k l
        simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hf.pos ω), RCLike.norm_conj]
        calc f ω * (‖F (ω - k)‖ * ‖F (ω - l)‖)
            ≤ (Cf * Real.sqrt (f k * f l) * ((1 + ‖ω - k‖) ^ (Mf / 2) * (1 + ‖ω - l‖) ^ (Mf / 2))) *
                (‖F (ω - k)‖ * ‖F (ω - l)‖) := by gcongr
          _ = Cf * Real.sqrt (f k * f l) * G ω := by simp only [G]; ring
    _ = Cf * Real.sqrt (f k * f l) * ∫ ω, G ω := integral_const_mul _ _
    _ ≤ Cf * Real.sqrt (f k * f l) * (C * (1 + ‖k - l‖) ^ (-M)) := by gcongr; exact hC k l
    _ = Cf * C * Real.sqrt (f k * f l) * (1 + ‖k - l‖) ^ (-M) := by ring

/-- `|⟨q_l,q_k⟩_f| ≤ C_M √(f(k)f(l)) (1+|k-l|)^{-M}` for one density (`qinner_le_uniform`). -/
theorem qinner_le {f : V → ℝ} {Cf Mf : ℝ} (hf : DensityRatio f Cf Mf) {F : V → ℂ} (hF : RapidDecay F)
    (hc : Continuous F) (M : ℝ) (hM : 0 ≤ M) :
    ∃ C, 0 ≤ C ∧ ∀ k l : V, ‖qinner f F k l‖ ≤ C * Real.sqrt (f k * f l) * (1 + ‖k - l‖) ^ (-M) := by
  obtain ⟨C, hC, h⟩ := qinner_le_uniform (Mf := Mf) (by linarith [hf.one_le_Cf] : 0 ≤ Cf) hF hc M hM
  exact ⟨C, hC, h f hf⟩

/-- **`gd-lem:taperc`(2), first claim**: for the normalized `ũ_k = q_k/‖q_k‖`,
`|⟨ũ_l, ũ_k⟩| ≤ C_M (1+|k-l|)^{-M}` for every `M ≥ 0`, uniformly in `k, l ∈ ℝ^d`. -/
theorem qinner_normalized_le_uniform {g : V → ℂ} (hg : IsCTaper g) (hne : ∃ x, g x ≠ 0) {Cf Mf : ℝ}
    (hCf : 0 < Cf) (M : ℝ) (hM : 0 ≤ M) :
    ∃ C, 0 ≤ C ∧ ∀ f : V → ℝ, DensityRatio f Cf Mf → ∀ k l : V,
      ‖qinner f (angFT g) k l‖ / Real.sqrt (qnorm f (angFT g) k * qnorm f (angFT g) l) ≤
        C * (1 + ‖k - l‖) ^ (-M) := by
  obtain ⟨c, hc, hlow'⟩ := qnorm_ge_uniform hg hne hCf (Mf := Mf)
  obtain ⟨C, hC0, hC'⟩ := qinner_le_uniform (Mf := Mf) hCf.le hg.rapidDecay hg.continuous_angFT M hM
  refine ⟨C / c, by positivity, fun f hf k l => ?_⟩
  have hlow := hlow' f hf
  have hC := hC' f hf
  have hfk := hf.pos k
  have hfl := hf.pos l
  have hqk : c * f k ≤ qnorm f (angFT g) k := hlow k
  have hql : c * f l ≤ qnorm f (angFT g) l := hlow l
  have hsq : c * Real.sqrt (f k * f l) ≤ Real.sqrt (qnorm f (angFT g) k * qnorm f (angFT g) l) := by
    have : c * Real.sqrt (f k * f l) = Real.sqrt ((c * f k) * (c * f l)) := by
      rw [show (c * f k) * (c * f l) = (c * c) * (f k * f l) by ring,
        Real.sqrt_mul (mul_self_nonneg c) (f k * f l), Real.sqrt_mul_self hc.le]
    rw [this]
    exact Real.sqrt_le_sqrt (mul_le_mul hqk hql (by positivity) (by nlinarith [mul_pos hc hfk]))
  have hpos : 0 < c * Real.sqrt (f k * f l) := by positivity
  rw [div_le_iff₀ (lt_of_lt_of_le hpos hsq)]
  calc ‖qinner f (angFT g) k l‖ ≤ C * Real.sqrt (f k * f l) * (1 + ‖k - l‖) ^ (-M) := hC k l
    _ = C / c * (1 + ‖k - l‖) ^ (-M) * (c * Real.sqrt (f k * f l)) := by field_simp
    _ ≤ C / c * (1 + ‖k - l‖) ^ (-M) * Real.sqrt (qnorm f (angFT g) k * qnorm f (angFT g) l) := by
        gcongr

/-- `gd-lem:taperc`(2), first claim, for one density (`qinner_normalized_le_uniform`). -/
theorem qinner_normalized_le {f : V → ℝ} {Cf Mf : ℝ} (hf : DensityRatio f Cf Mf) {g : V → ℂ}
    (hg : IsCTaper g) (hne : ∃ x, g x ≠ 0) (M : ℝ) (hM : 0 ≤ M) :
    ∃ C, 0 ≤ C ∧ ∀ k l : V,
      ‖qinner f (angFT g) k l‖ / Real.sqrt (qnorm f (angFT g) k * qnorm f (angFT g) l) ≤
        C * (1 + ‖k - l‖) ^ (-M) := by
  obtain ⟨C, hC, h⟩ := qinner_normalized_le_uniform hg hne (lt_of_lt_of_le one_pos hf.one_le_Cf) M hM
  exact ⟨C, hC, h f hf⟩

/-- **`gd-lem:taperc`(4)**: if `W ≥ 0` is measurable with `W(ω) ≤ (1+|ω-k|)^A W(k)`, then
`∫ W f |q_k|² ≤ C W(k) ‖q_k‖²`, i.e. `∫ W f |ũ_k|² ≤ C W(k)`, with `C` depending only on `A`, the taper and
`C_f`, `M_f` (the paper states it for `A ≤ d`; any fixed `A` works). -/
theorem weighted_qnorm_le {f : V → ℝ} {Cf Mf : ℝ} (hf : DensityRatio f Cf Mf) {g : V → ℂ}
    (hg : IsCTaper g) (hne : ∃ x, g x ≠ 0) (A : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ (k : V) (W : V → ℝ), (∀ ω, 0 ≤ W ω) →
      (∀ ω, W ω ≤ (1 + ‖ω - k‖) ^ A * W k) →
      ∫ ω, W ω * (f ω * ‖angFT g (ω - k)‖ ^ 2) ≤ C * W k * qnorm f (angFT g) k := by
  obtain ⟨c, hc, hlow⟩ := qnorm_ge hf hg hne
  set F := angFT g
  have hint := hg.rapidDecay.integrable_weight_sq hg.continuous_angFT (A + Mf)
  set J := ∫ ζ, (1 + ‖ζ‖) ^ (A + Mf) * ‖F ζ‖ ^ 2
  have hJ : 0 ≤ J := integral_nonneg (fun ζ => by have := one_add_norm_pos ζ; positivity)
  have hCf : 0 ≤ Cf := by linarith [hf.one_le_Cf]
  refine ⟨Cf * J / c, by positivity, fun k W hW0 hW => ?_⟩
  have hfk := hf.pos k
  have hWk := hW0 k
  have hb : ∀ ω, W ω * (f ω * ‖F (ω - k)‖ ^ 2) ≤
      W k * Cf * f k * ((1 + ‖ω - k‖) ^ (A + Mf) * ‖F (ω - k)‖ ^ 2) := by
    intro ω
    have hp := one_add_norm_pos (ω - k)
    have h1 := hW ω
    have h2 := hf.ratio ω k
    calc W ω * (f ω * ‖F (ω - k)‖ ^ 2)
        ≤ ((1 + ‖ω - k‖) ^ A * W k) * ((Cf * (1 + ‖ω - k‖) ^ Mf * f k) * ‖F (ω - k)‖ ^ 2) := by
          apply mul_le_mul h1 _ (by have := (hf.pos ω).le; positivity) (by positivity)
          gcongr
      _ = W k * Cf * f k * (((1 + ‖ω - k‖) ^ A * (1 + ‖ω - k‖) ^ Mf) * ‖F (ω - k)‖ ^ 2) := by ring
      _ = _ := by rw [← Real.rpow_add hp]
  calc ∫ ω, W ω * (f ω * ‖F (ω - k)‖ ^ 2)
      ≤ ∫ ω, W k * Cf * f k * ((1 + ‖ω - k‖) ^ (A + Mf) * ‖F (ω - k)‖ ^ 2) :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall (fun ω => by
            have := (hf.pos ω).le; have := hW0 ω; positivity))
          ((hint.comp_sub_right k).const_mul _) (Filter.Eventually.of_forall hb)
    _ = W k * Cf * f k * J := by
        rw [integral_const_mul, integral_sub_right_eq_self (fun ζ : V => (1 + ‖ζ‖) ^ (A + Mf) * ‖F ζ‖ ^ 2) k]
    _ = Cf * J / c * W k * (c * f k) := by field_simp
    _ ≤ Cf * J / c * W k * qnorm f F k := by gcongr; exact hlow k

/-- **`gd-lem:taperc`(4), uniform form with the paper's constant `C_W`**: if `W ≥ 0` with
`W(ω) ≤ C_W (1+|ω-k|)^A W(k)`, then `∫ W f |q_k|² ≤ C W(k) ‖q_k‖²`, with `C` depending only on `A`, `C_W`, the taper
and `C_f`, `M_f` (the same `C` for every density with these ratio constants). -/
theorem weighted_qnorm_le_uniform {g : V → ℂ} (hg : IsCTaper g) (hne : ∃ x, g x ≠ 0) {Cf Mf : ℝ}
    (hCf : 0 < Cf) (A CW : ℝ) (hCW : 0 ≤ CW) :
    ∃ C, 0 ≤ C ∧ ∀ f : V → ℝ, DensityRatio f Cf Mf → ∀ (k : V) (W : V → ℝ), (∀ ω, 0 ≤ W ω) →
      (∀ ω, W ω ≤ CW * (1 + ‖ω - k‖) ^ A * W k) →
      ∫ ω, W ω * (f ω * ‖angFT g (ω - k)‖ ^ 2) ≤ C * W k * qnorm f (angFT g) k := by
  obtain ⟨c, hc, hlow'⟩ := qnorm_ge_uniform hg hne hCf (Mf := Mf)
  set F := angFT g
  have hint := hg.rapidDecay.integrable_weight_sq hg.continuous_angFT (A + Mf)
  set J := ∫ ζ, (1 + ‖ζ‖) ^ (A + Mf) * ‖F ζ‖ ^ 2
  have hJ : 0 ≤ J := integral_nonneg (fun ζ => by have := one_add_norm_pos ζ; positivity)
  refine ⟨CW * Cf * J / c, by positivity, fun f hf k W hW0 hW => ?_⟩
  have hlow := hlow' f hf
  have hfk := hf.pos k
  have hWk := hW0 k
  have hb : ∀ ω, W ω * (f ω * ‖F (ω - k)‖ ^ 2) ≤
      CW * W k * Cf * f k * ((1 + ‖ω - k‖) ^ (A + Mf) * ‖F (ω - k)‖ ^ 2) := by
    intro ω
    have hp := one_add_norm_pos (ω - k)
    have h1 := hW ω
    have h2 := hf.ratio ω k
    calc W ω * (f ω * ‖F (ω - k)‖ ^ 2)
        ≤ (CW * (1 + ‖ω - k‖) ^ A * W k) * ((Cf * (1 + ‖ω - k‖) ^ Mf * f k) * ‖F (ω - k)‖ ^ 2) := by
          apply mul_le_mul h1 _ (by have := (hf.pos ω).le; positivity) (by positivity)
          gcongr
      _ = CW * W k * Cf * f k * (((1 + ‖ω - k‖) ^ A * (1 + ‖ω - k‖) ^ Mf) * ‖F (ω - k)‖ ^ 2) := by ring
      _ = _ := by rw [← Real.rpow_add hp]
  calc ∫ ω, W ω * (f ω * ‖F (ω - k)‖ ^ 2)
      ≤ ∫ ω, CW * W k * Cf * f k * ((1 + ‖ω - k‖) ^ (A + Mf) * ‖F (ω - k)‖ ^ 2) :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall (fun ω => by
            have := (hf.pos ω).le; have := hW0 ω; positivity))
          ((hint.comp_sub_right k).const_mul _) (Filter.Eventually.of_forall hb)
    _ = CW * W k * Cf * f k * J := by
        rw [integral_const_mul, integral_sub_right_eq_self (fun ζ : V => (1 + ‖ζ‖) ^ (A + Mf) * ‖F ζ‖ ^ 2) k]
    _ = CW * Cf * J / c * W k * (c * f k) := by field_simp
    _ ≤ CW * Cf * J / c * W k * qnorm f F k := by gcongr; exact hlow k

/-- Peetre for the power weights `w_γ(ω) = (1+|ω|)^{-γ}`: `w_γ(ω)² ≤ (1+|ω-k|)^{2γ} w_γ(k)²`, `γ ≥ 0`
(the weight `W = w_γ²` of `gd-lem:taperc`(4), with `A = 2γ`). -/
lemma wgamma_sq_le (γ : ℝ) (hγ : 0 ≤ γ) (ω k : V) :
    (1 + ‖ω‖) ^ (-(2 * γ)) ≤ (1 + ‖ω - k‖) ^ (2 * γ) * (1 + ‖k‖) ^ (-(2 * γ)) := by
  have hω := one_add_norm_pos ω
  have hk := one_add_norm_pos k
  have hd := one_add_norm_pos (ω - k)
  have hpe : 1 + ‖k‖ ≤ (1 + ‖ω‖) * (1 + ‖ω - k‖) := by
    have := peetre ω 0 k
    simpa [norm_neg] using this
  have h1 : ((1 + ‖ω‖) * (1 + ‖ω - k‖)) ^ (-(2 * γ)) ≤ (1 + ‖k‖) ^ (-(2 * γ)) :=
    Real.rpow_le_rpow_of_nonpos hk hpe (by linarith)
  rw [Real.mul_rpow hω.le hd.le] at h1
  have h2 : (1 + ‖ω - k‖) ^ (2 * γ) * (1 + ‖ω - k‖) ^ (-(2 * γ)) = 1 := by
    rw [← Real.rpow_add hd]; simp
  calc (1 + ‖ω‖) ^ (-(2 * γ)) = (1 + ‖ω - k‖) ^ (2 * γ) * ((1 + ‖ω‖) ^ (-(2 * γ)) * (1 + ‖ω - k‖) ^ (-(2 * γ))) := by
        rw [mul_comm ((1 + ‖ω‖) ^ (-(2 * γ))), ← mul_assoc, h2, one_mul]
    _ ≤ _ := by gcongr

/-- **`gd-lem:taperc`(4), "in particular"**: if `|G| ≤ B w_γ`, `γ ≥ 0`, then `‖G ũ_k‖² ≤ C B² w_γ(k)²`, i.e.
`∫ |G|² f |q_k|² ≤ C B² (1+|k|)^{-2γ} ‖q_k‖²`. -/
theorem symbol_qnorm_le_uniform {g : V → ℂ} (hg : IsCTaper g) (hne : ∃ x, g x ≠ 0) {Cf Mf : ℝ}
    (hCf : 0 < Cf) (γ : ℝ) (hγ : 0 ≤ γ) :
    ∃ C, 0 ≤ C ∧ ∀ f : V → ℝ, DensityRatio f Cf Mf → ∀ (k : V) (G : V → ℝ) (B : ℝ), (∀ ω, |G ω| ≤ B * (1 + ‖ω‖) ^ (-γ)) →
      ∫ ω, G ω ^ 2 * (f ω * ‖angFT g (ω - k)‖ ^ 2) ≤
        C * (B ^ 2 * (1 + ‖k‖) ^ (-(2 * γ))) * qnorm f (angFT g) k := by
  obtain ⟨C, hC0, hC⟩ := weighted_qnorm_le_uniform hg hne hCf (Mf := Mf) (2 * γ) 1 zero_le_one
  refine ⟨C, hC0, fun f hf k G B hG => ?_⟩
  set W : V → ℝ := fun ω => B ^ 2 * (1 + ‖ω‖) ^ (-(2 * γ))
  have hW0 : ∀ ω, 0 ≤ W ω := fun ω => by have := one_add_norm_pos ω; positivity
  have hWk : ∀ ω, W ω ≤ (1 + ‖ω - k‖) ^ (2 * γ) * W k := by
    intro ω
    have := wgamma_sq_le γ hγ ω k
    simp only [W]
    have hB : 0 ≤ B ^ 2 := sq_nonneg B
    calc B ^ 2 * (1 + ‖ω‖) ^ (-(2 * γ)) ≤ B ^ 2 * ((1 + ‖ω - k‖) ^ (2 * γ) * (1 + ‖k‖) ^ (-(2 * γ))) := by
          gcongr
      _ = _ := by ring
  have hGW : ∀ ω, G ω ^ 2 ≤ W ω := by
    intro ω
    have hω := one_add_norm_pos ω
    have h1 := hG ω
    have hB : 0 ≤ B * (1 + ‖ω‖) ^ (-γ) := le_trans (abs_nonneg _) h1
    have h2 : G ω ^ 2 ≤ (B * (1 + ‖ω‖) ^ (-γ)) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    calc G ω ^ 2 ≤ (B * (1 + ‖ω‖) ^ (-γ)) ^ 2 := h2
      _ = W ω := by
        simp only [W]; rw [mul_pow]; congr 1
        rw [← Real.rpow_natCast, ← Real.rpow_mul hω.le]; congr 1; push_cast; ring
  have hint := hf.integrable_qnorm hg.rapidDecay hg.continuous_angFT k
  calc ∫ ω, G ω ^ 2 * (f ω * ‖angFT g (ω - k)‖ ^ 2)
      ≤ ∫ ω, W ω * (f ω * ‖angFT g (ω - k)‖ ^ 2) := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall (fun ω => by
            have := (hf.pos ω).le; positivity)) ?_ (Filter.Eventually.of_forall (fun ω => ?_))
        · refine (hint.const_mul (B ^ 2)).mono' ?_ ?_
          · exact ((continuous_const.mul ((continuous_const.add continuous_norm).rpow_const
              (fun ω => Or.inl (one_add_norm_pos ω).ne'))).aestronglyMeasurable).mul hint.1
          · refine Filter.Eventually.of_forall (fun ω => ?_)
            have hω := one_add_norm_pos ω
            have hle : (1 + ‖ω‖) ^ (-(2 * γ)) ≤ 1 :=
              Real.rpow_le_one_of_one_le_of_nonpos (one_le_one_add_norm ω) (by linarith)
            rw [Real.norm_of_nonneg (by have := (hf.pos ω).le; positivity)]
            simp only [W]
            have : 0 ≤ f ω * ‖angFT g (ω - k)‖ ^ 2 := by have := (hf.pos ω).le; positivity
            calc B ^ 2 * (1 + ‖ω‖) ^ (-(2 * γ)) * (f ω * ‖angFT g (ω - k)‖ ^ 2)
                ≤ B ^ 2 * 1 * (f ω * ‖angFT g (ω - k)‖ ^ 2) := by gcongr
              _ = B ^ 2 * (f ω * ‖angFT g (ω - k)‖ ^ 2) := by ring
        · exact mul_le_mul_of_nonneg_right (hGW ω) (by have := (hf.pos ω).le; positivity)
    _ ≤ C * W k * qnorm f (angFT g) k := hC f hf k W hW0 (fun ω => by rw [one_mul]; exact hWk ω)

/-- `gd-lem:taperc`(4), "in particular", for one density (`symbol_qnorm_le_uniform`). -/
theorem symbol_qnorm_le {f : V → ℝ} {Cf Mf : ℝ} (hf : DensityRatio f Cf Mf) {g : V → ℂ}
    (hg : IsCTaper g) (hne : ∃ x, g x ≠ 0) (γ : ℝ) (hγ : 0 ≤ γ) :
    ∃ C, 0 ≤ C ∧ ∀ (k : V) (G : V → ℝ) (B : ℝ), (∀ ω, |G ω| ≤ B * (1 + ‖ω‖) ^ (-γ)) →
      ∫ ω, G ω ^ 2 * (f ω * ‖angFT g (ω - k)‖ ^ 2) ≤
        C * (B ^ 2 * (1 + ‖k‖) ^ (-(2 * γ))) * qnorm f (angFT g) k := by
  obtain ⟨C, hC, h⟩ := symbol_qnorm_le_uniform hg hne (lt_of_lt_of_le one_pos hf.one_le_Cf) γ hγ
  exact ⟨C, hC, h f hf⟩

/-- Plancherel for a taper, squared norms: `∫ |𝓕g|² = (2π)^d ∫ |g|²`. -/
theorem integral_norm_sq_angFT {g : V → ℂ} (hg : IsCTaper g) :
    ∫ ξ, ‖angFT g ξ‖ ^ 2 = (2 * Real.pi) ^ Module.finrank ℝ V * ∫ x, ‖g x‖ ^ 2 := by
  have h := angFT_plancherel hg.toSchwartz hg.toSchwartz
  simp only [hg.coe_toSchwartz, IsCTaper.toSchwartz_apply, Complex.conj_mul'] at h
  have h1 : ∫ ξ, ((‖angFT g ξ‖ : ℂ)) ^ 2 = ((∫ ξ, ‖angFT g ξ‖ ^ 2 : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]; push_cast; rfl
  have h2 : ∫ x, ((‖g x‖ : ℂ)) ^ 2 = ((∫ x, ‖g x‖ ^ 2 : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]; push_cast; rfl
  rw [h1, h2] at h
  exact_mod_cast h

lemma RapidDecay.integrable_sq {F : V → ℂ} (hF : RapidDecay F) (hc : Continuous F) :
    Integrable (fun ζ => ‖F ζ‖ ^ 2) := by
  simpa using hF.integrable_weight_sq hc 0

/-- **`gd-lem:taperc`(1), quantitative core**: if `|f(k+ζ) - f(k)| ≤ ε f(k)` for `|ζ| ≤ R`, then
`|‖q_k‖² - f(k) ∫|F|²| ≤ f(k) (ε ∫|F|² + (C_f+1) τ_R)`, `τ_R = ∫_{|ζ|>R} (1+|ζ|)^{M_f} |F|²`. -/
theorem qnorm_sub_le {f : V → ℝ} {Cf Mf : ℝ} (hf : DensityRatio f Cf Mf) {F : V → ℂ} (hF : RapidDecay F)
    (hc : Continuous F) (k : V) (R ε : ℝ) (hR : 0 ≤ R) (hε : ∀ ζ : V, ‖ζ‖ ≤ R → |f (ζ + k) - f k| ≤ ε * f k) :
    |qnorm f F k - f k * ∫ ζ, ‖F ζ‖ ^ 2| ≤
      f k * (ε * (∫ ζ, ‖F ζ‖ ^ 2) + (Cf + 1) * ∫ ζ in {ζ : V | R < ‖ζ‖}, (1 + ‖ζ‖) ^ Mf * ‖F ζ‖ ^ 2) := by
  have hfk := hf.pos k
  have hCf := hf.one_le_Cf
  set S := {ζ : V | R < ‖ζ‖}
  have hS : MeasurableSet S := measurableSet_lt measurable_const measurable_norm
  set w : V → ℝ := fun ζ => (1 + ‖ζ‖) ^ Mf * ‖F ζ‖ ^ 2
  have hw : Integrable w := hF.integrable_weight_sq hc Mf
  have hF2 : Integrable (fun ζ => ‖F ζ‖ ^ 2) := hF.integrable_sq hc
  have hI1 : Integrable (fun ζ => f (ζ + k) * ‖F ζ‖ ^ 2) := by
    have := (hf.integrable_qnorm hF hc k).comp_add_right k
    simpa using this
  have hq : qnorm f F k = ∫ ζ, f (ζ + k) * ‖F ζ‖ ^ 2 := by
    unfold qnorm
    have := integral_sub_right_eq_self (μ := (volume : Measure V)) (fun ζ => f (ζ + k) * ‖F ζ‖ ^ 2) k
    simp only [sub_add_cancel] at this
    exact this
  have hε0 : 0 ≤ ε := by
    have h0 := hε 0 (by rw [norm_zero]; exact hR)
    simp only [zero_add, sub_self, abs_zero] at h0
    exact nonneg_of_mul_nonneg_left h0 hfk
  set Bd : V → ℝ := fun ζ => ε * f k * ‖F ζ‖ ^ 2 + (Cf + 1) * f k * S.indicator w ζ
  have hBd : Integrable Bd :=
    (hF2.const_mul (ε * f k)).add ((hw.indicator hS).const_mul ((Cf + 1) * f k))
  have hpt : ∀ ζ, |(f (ζ + k) - f k) * ‖F ζ‖ ^ 2| ≤ Bd ζ := by
    intro ζ
    have hw0 : 0 ≤ w ζ := by have := one_add_norm_pos ζ; positivity
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ‖F ζ‖ ^ 2)]
    by_cases hζ : ‖ζ‖ ≤ R
    · have hind : 0 ≤ S.indicator w ζ := Set.indicator_nonneg (fun _ _ => hw0) ζ
      calc |f (ζ + k) - f k| * ‖F ζ‖ ^ 2 ≤ ε * f k * ‖F ζ‖ ^ 2 := by gcongr; exact hε ζ hζ
        _ ≤ Bd ζ := by
          simp only [Bd]
          have : 0 ≤ (Cf + 1) * f k * S.indicator w ζ := by positivity
          linarith
    · have hmem : ζ ∈ S := by simp only [S, Set.mem_ofPred_eq]; linarith
      rw [show Bd ζ = ε * f k * ‖F ζ‖ ^ 2 + (Cf + 1) * f k * w ζ by simp [Bd, Set.indicator_of_mem hmem]]
      have hone : 1 ≤ (1 + ‖ζ‖) ^ Mf := Real.one_le_rpow (one_le_one_add_norm ζ) hf.Mf_nonneg
      have hr := hf.ratio (ζ + k) k
      simp only [add_sub_cancel_right] at hr
      have hfz := (hf.pos (ζ + k)).le
      have habs : |f (ζ + k) - f k| ≤ (Cf + 1) * (1 + ‖ζ‖) ^ Mf * f k := by
        rw [abs_le]; constructor <;> nlinarith
      have : 0 ≤ ε * f k * ‖F ζ‖ ^ 2 := by positivity
      calc |f (ζ + k) - f k| * ‖F ζ‖ ^ 2 ≤ (Cf + 1) * (1 + ‖ζ‖) ^ Mf * f k * ‖F ζ‖ ^ 2 := by gcongr
        _ = (Cf + 1) * f k * w ζ := by simp only [w]; ring
        _ ≤ _ := by linarith
  have hdiff : qnorm f F k - f k * ∫ ζ, ‖F ζ‖ ^ 2 = ∫ ζ, (f (ζ + k) - f k) * ‖F ζ‖ ^ 2 := by
    rw [hq, ← integral_const_mul, ← integral_sub hI1 (hF2.const_mul _)]
    congr 1; ext ζ; ring
  rw [hdiff]
  calc |∫ ζ, (f (ζ + k) - f k) * ‖F ζ‖ ^ 2| ≤ ∫ ζ, |(f (ζ + k) - f k) * ‖F ζ‖ ^ 2| :=
        abs_integral_le_integral_abs
    _ ≤ ∫ ζ, Bd ζ := integral_mono_of_nonneg (Filter.Eventually.of_forall (fun _ => abs_nonneg _)) hBd
        (Filter.Eventually.of_forall hpt)
    _ = ε * f k * (∫ ζ, ‖F ζ‖ ^ 2) + (Cf + 1) * f k * ∫ ζ in S, w ζ := by
        simp only [Bd]
        rw [integral_add (hF2.const_mul _) ((hw.indicator hS).const_mul _), integral_const_mul,
          integral_const_mul, integral_indicator hS]
    _ = _ := by ring

/-- Assumption `ass:tr-density`(ii): `δ_R(ρ) = sup{f(ω)/f(ω+ζ) : |ω| ≥ ρ, |ζ| ≤ R} → 1` as `ρ → ∞`, for every `R`
(as `δ_R ≥ 1`, this is: for every `η > 0` eventually `f(ω) ≤ (1+η) f(ω+ζ)`). -/
def SlowVar (f : V → ℝ) : Prop :=
  ∀ R : ℝ, ∀ η > 0, ∃ ρ : ℝ, ∀ ω ζ : V, ρ ≤ ‖ω‖ → ‖ζ‖ ≤ R → f ω ≤ (1 + η) * f (ω + ζ)

/-- **`gd-lem:taperc`(1)**: under Assumption `ass:tr-density`(i)–(ii),
`‖q_k‖² = (2π)^d ‖χ‖₂² f(k) {1 + o(1)}` as `|k| → ∞`: for every `η > 0` there is `ρ` with
`|‖q_k‖² - (2π)^d‖χ‖² f(k)| ≤ η (2π)^d ‖χ‖² f(k)` for `|k| ≥ ρ`. -/
theorem qnorm_asymp {f : V → ℝ} {Cf Mf : ℝ} (hf : DensityRatio f Cf Mf) (hii : SlowVar f)
    {g : V → ℂ} (hg : IsCTaper g) (hne : ∃ x, g x ≠ 0) :
    ∀ η > 0, ∃ ρ : ℝ, ∀ k : V, ρ ≤ ‖k‖ →
      |qnorm f (angFT g) k - (2 * Real.pi) ^ Module.finrank ℝ V * (∫ x, ‖g x‖ ^ 2) * f k| ≤
        η * ((2 * Real.pi) ^ Module.finrank ℝ V * (∫ x, ‖g x‖ ^ 2) * f k) := by
  intro η hη
  set F := angFT g
  have hF := hg.rapidDecay
  have hc := hg.continuous_angFT
  rw [← integral_norm_sq_angFT hg]
  set N := ∫ ζ, ‖F ζ‖ ^ 2
  -- `N > 0`: apply `qnorm_ge` to the constant density
  have hN : 0 < N := by
    have h1 : DensityRatio (fun _ : V => (1 : ℝ)) 1 0 :=
      ⟨fun _ => one_pos, measurable_const, le_rfl, fun _ _ => by simp⟩
    obtain ⟨c, hc0, hlow⟩ := qnorm_ge h1 hg hne
    have := hlow 0
    simp only [qnorm, sub_zero, one_mul, mul_one] at this
    linarith
  have hCf := hf.one_le_Cf
  obtain ⟨Ct, hCt0, hCt⟩ := hF.tail_le hc Mf 1 zero_le_one
  set η' := min 1 (η / 4)
  have hη'0 : 0 < η' := lt_min one_pos (by positivity)
  have hη'1 : η' ≤ 1 := min_le_left _ _
  have hη'4 : η' ≤ η / 4 := min_le_right _ _
  set R := 2 * (Cf + 1) * (Ct + 1) / (η * N)
  have hR : 0 ≤ R := by positivity
  have htail : (Cf + 1) * ∫ ζ in {ζ : V | R < ‖ζ‖}, (1 + ‖ζ‖) ^ Mf * ‖F ζ‖ ^ 2 ≤ η / 2 * N := by
    have h1 := hCt R hR
    rw [Real.rpow_neg_one] at h1
    have hR1 : 0 < 1 + R := by linarith
    have h2 : Ct * (1 + R)⁻¹ ≤ (Ct + 1) / R := by
      have hRpos : 0 < R := by positivity
      rw [← div_eq_mul_inv, div_le_div_iff₀ hR1 hRpos]; nlinarith
    calc (Cf + 1) * ∫ ζ in {ζ : V | R < ‖ζ‖}, (1 + ‖ζ‖) ^ Mf * ‖F ζ‖ ^ 2
        ≤ (Cf + 1) * ((Ct + 1) / R) := by gcongr; linarith
      _ = η / 2 * N := by simp only [R]; field_simp
  obtain ⟨ρ₀, hρ₀⟩ := hii R η' hη'0
  refine ⟨ρ₀ + R, fun k hk => ?_⟩
  have hfk := hf.pos k
  have hε : ∀ ζ : V, ‖ζ‖ ≤ R → |f (ζ + k) - f k| ≤ (2 * η') * f k := by
    intro ζ hζ
    have h1 : f k ≤ (1 + η') * f (k + ζ) := hρ₀ k ζ (by linarith) hζ
    have h2 : f (k + ζ) ≤ (1 + η') * f (k + ζ + -ζ) := by
      refine hρ₀ (k + ζ) (-ζ) ?_ (by rwa [norm_neg])
      have : ‖k‖ ≤ ‖k + ζ‖ + ‖ζ‖ := by
        calc ‖k‖ = ‖(k + ζ) - ζ‖ := by rw [add_sub_cancel_right]
          _ ≤ ‖k + ζ‖ + ‖ζ‖ := norm_sub_le _ _
      linarith
    rw [add_neg_cancel_right] at h2
    rw [add_comm ζ k]
    have hfz := (hf.pos (k + ζ)).le
    rw [abs_le]; constructor <;> nlinarith
  have hmain := qnorm_sub_le hf hF hc k R (2 * η') hR hε
  calc |qnorm f F k - N * f k| = |qnorm f F k - f k * N| := by rw [mul_comm]
    _ ≤ f k * (2 * η' * N + (Cf + 1) * ∫ ζ in {ζ : V | R < ‖ζ‖}, (1 + ‖ζ‖) ^ Mf * ‖F ζ‖ ^ 2) := hmain
    _ ≤ f k * (η / 2 * N + η / 2 * N) := by gcongr; nlinarith
    _ = η * (N * f k) := by ring

end GaussianLean.Taper
