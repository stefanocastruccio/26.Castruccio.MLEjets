import MLEJets.Bridge.RkhsAbs_56e
import MLEJets.Bridge.GridFieldLaw_56e
import GaussianLean.Fourier.ChristoffelPeriodic
import GaussianLean.Traces.GramFoldingEq

/-!
# The reproducing kernel of the span of the waves `e_t`, `t ∈ S`, in `L²(f dω)`

`S ⊂ ℝ^d` bounded, `f` a density with `f(ω) ≤ C_F(1+|ζ|)^M f(ω-ζ)`.
* `waveLp_58e f t`: the class of `e^{i⟨t,·⟩}` in `L²(f dω)`; `HS_58e f S`: the closed span over `t ∈ S`;
* `evVec_58e f S η`: the vector of `H_S` with `⟪k_η, p⟫ = p(η)`; `KS_58e f S ω η = ⟪k_ω, k_η⟫`: the reproducing kernel;
* `evVec_spec_58e`; `rep_ae_58e`, `rep_cont_58e`: every `p ∈ H_S` has the continuous version `ω ↦ ⟪k_ω, p⟫`;
* `Kh_58e f S T ω η`: the kernel of the span over a finite `T ⊂ S`; it is a trigonometric polynomial (`Kh_trig_58e`),
  `Kh → KS` when every point of `S` is a limit of points of `T` (`tendsto_Kh_58e`).

No `sorry`, no `axiom`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Set GaussianLean GaussianLean.Christoffel GaussianLean.TaperGrid
open scoped InnerProductSpace ENNReal Real

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

variable (f : (Fin d → ℝ) → ℝ) [IsFiniteMeasure (specMeas_56e f)]

lemma memLp_wave_58e (t : E) : MemLp (wave t) 2 (specMeas_56e f) :=
  MemLp.of_bound (continuous_wave t).aestronglyMeasurable 1 (ae_of_all _ fun ω => (norm_wave t ω).le)

/-- The class of the plane wave `e^{i⟨t,·⟩}` in `L²(f dω)`. -/
def waveLp_58e (t : E) : Lp ℂ 2 (specMeas_56e f) := (memLp_wave_58e f t).toLp

/-- The closed span of the waves `e^{i⟨t,·⟩}`, `t ∈ S`, in `L²(f dω)`. -/
def HS_58e (S : Set E) : Submodule ℂ (Lp ℂ 2 (specMeas_56e f)) := clSpan_56e fun t : S => waveLp_58e f t

instance (S : Set E) : CompleteSpace (HS_58e f S) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

open Classical in
/-- The evaluation vector `k_η ∈ H_S`: `⟪k_η, e_t⟫ = e_t(η)` for `t ∈ S` (`0` if there is none). -/
def evVec_58e (S : Set E) (η : E) : Lp ℂ 2 (specMeas_56e f) :=
  if h : ∃ k ∈ HS_58e f S, ∀ t ∈ S, ⟪k, waveLp_58e f t⟫_ℂ = wave t η then h.choose else 0

/-- **The reproducing kernel of `H_S`**, `K_S(ω,η) = ⟪k_ω, k_η⟫`. -/
def KS_58e (S : Set E) (ω η : E) : ℂ := ⟪evVec_58e f S ω, evVec_58e f S η⟫_ℂ

/-- The kernel of the span over a finite set `T` of frequencies, `⟪k_ω, P_T k_η⟫`. -/
def Kh_58e (S : Set E) (T : Finset E) (ω η : E) : ℂ :=
  ⟪evVec_58e f S ω, (HS_58e f (T : Set E)).starProjection (evVec_58e f S η)⟫_ℂ

variable {f}

lemma le_of_sq_le_sq_58e {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b := abs_le_of_sq_le_sq' h hb |>.2

lemma coeFn_trig_58e (T : Finset E) (a : E → ℂ) :
    (∑ t ∈ T, a t • waveLp_58e f t : Lp ℂ 2 (specMeas_56e f)) =ᵐ[specMeas_56e f] trigPoly T a := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    filter_upwards [Lp.coeFn_zero ℂ 2 (specMeas_56e f)] with ω h
    rw [Finset.sum_empty, h]; simp [trigPoly]
  | insert t T ht ih =>
    rw [Finset.sum_insert ht]
    filter_upwards [Lp.coeFn_add (a t • waveLp_58e f t) (∑ t ∈ T, a t • waveLp_58e f t),
      Lp.coeFn_smul (a t) (waveLp_58e f t), (memLp_wave_58e f t).coeFn_toLp, ih] with ω h1 h2 h3 h4
    rw [h1, Pi.add_apply, h2, h4, Pi.smul_apply, smul_eq_mul]
    have h3' : (waveLp_58e f t : E → ℂ) ω = wave t ω := h3
    rw [h3', trigPoly, trigPoly, Finset.sum_insert ht]

/-- Integration against `f dω`. -/
lemma lintegral_spec_58e (hm : Measurable f) {g : E → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ ω, g ω ∂(specMeas_56e f) = ∫⁻ ω, g ω * ENNReal.ofReal (f (WithLp.ofLp ω)) := by
  have h : Measurable fun ω : E => ENNReal.ofReal (f (WithLp.ofLp ω)) :=
    (hm.comp (PiLp.continuous_ofLp 2 _).measurable).ennreal_ofReal
  rw [specMeas_56e, lintegral_withDensity_eq_lintegral_mul _ h hg]
  exact lintegral_congr fun ω => mul_comm _ _

/-- `‖∑ a_t e_t‖² = ∫ |p|² f`. -/
lemma norm_sq_trig_58e (hm : Measurable f) (T : Finset E) (a : E → ℂ) :
    ENNReal.ofReal (‖(∑ t ∈ T, a t • waveLp_58e f t : Lp ℂ 2 (specMeas_56e f))‖ ^ 2) =
      ∫⁻ ω, ‖trigPoly T a ω‖ₑ ^ 2 * ENNReal.ofReal (f (WithLp.ofLp ω)) := by
  set p := (∑ t ∈ T, a t • waveLp_58e f t : Lp ℂ 2 (specMeas_56e f))
  have h1 : ENNReal.ofReal (‖p‖ ^ 2) = ∫⁻ ω, ‖p ω‖ₑ ^ 2 ∂(specMeas_56e f) := by
    have hi : Integrable (fun ω => ‖p ω‖ ^ 2) (specMeas_56e f) := (Lp.memLp p).integrable_norm_pow two_ne_zero
    have h2 : ‖p‖ ^ 2 = ∫ ω, ‖p ω‖ ^ 2 ∂(specMeas_56e f) := by
      have h3 := congrArg Complex.re (L2.inner_def (𝕜 := ℂ) p p)
      rw [inner_self_eq_norm_sq_to_K] at h3
      have h4 : ∀ ω, ⟪p ω, p ω⟫_ℂ = ((‖p ω‖ ^ 2 : ℝ) : ℂ) := fun ω => by
        rw [inner_self_eq_norm_sq_to_K]; norm_cast
      simp only [h4] at h3
      rw [integral_complex_ofReal, Complex.ofReal_re] at h3
      rw [← h3]; norm_cast
    rw [h2, ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => sq_nonneg _)]
    exact lintegral_congr fun ω => by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rw [h1, ← lintegral_spec_58e hm ((continuous_trigPoly T a).measurable.eNorm.pow_const 2)]
  exact lintegral_congr_ae ((coeFn_trig_58e T a).mono fun ω h => by beta_reduce; rw [h])

/-- Hypotheses on the density: positive, measurable, with the ratio bound. -/
structure DensR_58e (f : (Fin d → ℝ) → ℝ) (CF M : ℝ) : Prop where
  CF_nonneg : 0 ≤ CF
  pos : ∀ ω, 0 < f ω
  meas : Measurable f
  ratio : ∀ ω ζ : E, f (WithLp.ofLp ω) ≤ CF * (1 + ‖ζ‖) ^ M * f (WithLp.ofLp (ω - ζ))

/-- **Existence and properties of the evaluation vectors**: `C₀` depends only on `S`, `C_F`, `M`. -/
theorem evVec_spec_58e {S : Set E} (hS : Bornology.IsBounded S) (CF M : ℝ) (hCF : 0 ≤ CF) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ (f : (Fin d → ℝ) → ℝ) [IsFiniteMeasure (specMeas_56e f)], DensR_58e f CF M →
      ∀ η : E, evVec_58e f S η ∈ HS_58e f S ∧ (∀ t ∈ S, ⟪evVec_58e f S η, waveLp_58e f t⟫_ℂ = wave t η) ∧
        ‖evVec_58e f S η‖ ^ 2 ≤ C₀ / f (WithLp.ofLp η) := by
  obtain ⟨C₀, hC₀, hb⟩ := christoffel_bound hS CF M hCF
  refine ⟨C₀, hC₀, fun f _ hf η => ?_⟩
  have hfη := hf.pos (WithLp.ofLp η)
  set C := √(C₀ / f (WithLp.ofLp η))
  have key : ∀ a : S →₀ ℂ, ‖a.sum fun i c => c * wave (i : E) η‖ ≤ C * ‖a.sum fun i c => c • waveLp_58e f i‖ := by
    classical
    intro a
    set T : Finset E := a.support.map (Function.Embedding.subtype _)
    set b : E → ℂ := fun t => if h : t ∈ S then a ⟨t, h⟩ else 0
    have e1 : (a.sum fun i c => c * wave (i : E) η) = trigPoly T b η := by
      rw [trigPoly, Finset.sum_map, Finsupp.sum]
      exact Finset.sum_congr rfl fun i _ => by simp [b]
    have e2 : (a.sum fun i c => c • waveLp_58e f i) = ∑ t ∈ T, b t • waveLp_58e f t := by
      rw [Finset.sum_map, Finsupp.sum]
      exact Finset.sum_congr rfl fun i _ => by simp [b]
    rw [e1, e2]
    set p := (∑ t ∈ T, b t • waveLp_58e f t : Lp ℂ 2 (specMeas_56e f))
    have h1 := hb (fun ω => f (WithLp.ofLp ω)) (fun ω => hf.pos _)
      (hf.meas.comp (PiLp.continuous_ofLp 2 _).measurable) hf.ratio T (by
        intro t ht
        obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 ht
        exact i.2) b (‖p‖ ^ 2) (sq_nonneg _) (by
        rw [norm_sq_trig_58e hf.meas]) η
    have h2 : ‖trigPoly T b η‖ ^ 2 ≤ (C * ‖p‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity), div_mul_eq_mul_div, le_div_iff₀ hfη]
      linarith
    exact le_of_sq_le_sq_58e (by positivity) h2
  obtain ⟨k, hk, hkv, hkn⟩ := exists_eval_56e (fun t : S => waveLp_58e f t) (fun t => wave (t : E) η)
    (Real.sqrt_nonneg _) key
  have hex : ∃ k ∈ HS_58e f S, ∀ t ∈ S, ⟪k, waveLp_58e f t⟫_ℂ = wave t η := ⟨k, hk, fun t ht => hkv ⟨t, ht⟩⟩
  have hdef : evVec_58e f S η = hex.choose := by unfold evVec_58e; rw [dite_eq_left hex]
  have hsp := hex.choose_spec
  have hkk : hex.choose = k := eval_unique_56e hsp.1 hk fun t => (hsp.2 t t.2).trans (hkv t).symm
  rw [hdef]
  refine ⟨hsp.1, hsp.2, ?_⟩
  rw [hkk]
  calc ‖k‖ ^ 2 ≤ C ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hkn 2
    _ = _ := Real.sq_sqrt (by positivity)

/-- Elements of the span of the waves over `S` are trigonometric polynomials with frequencies in `S`. -/
lemma span_trig_58e {S : Set E} {p : Lp ℂ 2 (specMeas_56e f)}
    (hp : p ∈ Submodule.span ℂ (range fun t : S => waveLp_58e f t)) :
    ∃ (T : Finset E) (a : E → ℂ), (∀ t ∈ T, t ∈ S) ∧ p = ∑ t ∈ T, a t • waveLp_58e f t := by
  classical
  obtain ⟨a, rfl⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).1 hp
  refine ⟨a.support.map (Function.Embedding.subtype _), fun t => if h : t ∈ S then a ⟨t, h⟩ else 0, ?_, ?_⟩
  · intro t ht
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 ht
    exact i.2
  · rw [Finset.sum_map, Finsupp.sum]
    exact Finset.sum_congr rfl fun i _ => by simp

/-- What is used of the evaluation vectors at one density. -/
structure EvSpec_58e (f : (Fin d → ℝ) → ℝ) [IsFiniteMeasure (specMeas_56e f)] (S : Set E) (C₀ : ℝ) : Prop where
  mem : ∀ η, evVec_58e f S η ∈ HS_58e f S
  eval : ∀ η, ∀ t ∈ S, ⟪evVec_58e f S η, waveLp_58e f t⟫_ℂ = wave t η
  bound : ∀ η, ‖evVec_58e f S η‖ ^ 2 ≤ C₀ / f (WithLp.ofLp η)

lemma EvSpec_58e.eval_trig {S : Set E} {C₀ : ℝ} (h : EvSpec_58e f S C₀) {T : Finset E} (hT : ∀ t ∈ T, t ∈ S) (a : E → ℂ) (ω : E) :
    ⟪evVec_58e f S ω, ∑ t ∈ T, a t • waveLp_58e f t⟫_ℂ = trigPoly T a ω := by
  rw [inner_sum, trigPoly]
  exact Finset.sum_congr rfl fun t ht => by rw [inner_smul_right, h.eval ω t (hT t ht)]

/-- **The continuous version**: for `p ∈ H_S`, `p(ω) = ⟪k_ω, p⟫` for almost every `ω`. -/
theorem EvSpec_58e.rep_ae {S : Set E} {C₀ : ℝ} (h : EvSpec_58e f S C₀) {p : Lp ℂ 2 (specMeas_56e f)} (hp : p ∈ HS_58e f S) :
    (fun ω => ⟪evVec_58e f S ω, p⟫_ℂ) =ᵐ[specMeas_56e f] p := by
  obtain ⟨u, hu, hul⟩ := mem_closure_iff_seq_limit.1
    (show p ∈ closure (Submodule.span ℂ (range fun t : S => waveLp_58e f t) : Set _) from hp)
  choose T a hT hua using fun n => span_trig_58e (hu n)
  obtain ⟨ns, hmono, hns⟩ := (tendstoInMeasure_of_tendsto_Lp hul).exists_seq_tendsto_ae
  have hall : ∀ᵐ ω ∂(specMeas_56e f), ∀ n, u n ω = trigPoly (T n) (a n) ω := ae_all_iff.2 fun n => by
    have := coeFn_trig_58e (f := f) (T n) (a n)
    rw [← hua n] at this; exact this
  filter_upwards [hns, hall] with ω h1 h2
  have h3 : Tendsto (fun n => ⟪evVec_58e f S ω, u n⟫_ℂ) atTop (𝓝 ⟪evVec_58e f S ω, p⟫_ℂ) :=
    Filter.Tendsto.inner tendsto_const_nhds hul
  have h4 : ∀ n, ⟪evVec_58e f S ω, u n⟫_ℂ = u n ω := fun n => by rw [h2 n, hua n]; exact h.eval_trig (hT n) _ ω
  simp only [h4] at h3
  have h5 : Tendsto (fun i => u (ns i) ω) atTop (𝓝 ⟪evVec_58e f S ω, p⟫_ℂ) := by
    exact h3.comp hmono.tendsto_atTop
  exact tendsto_nhds_unique h5 h1

lemma EvSpec_58e.meas {S : Set E} {C₀ : ℝ} (h : EvSpec_58e f S C₀) {p : Lp ℂ 2 (specMeas_56e f)} (hp : p ∈ HS_58e f S) :
    Measurable fun ω => ⟪evVec_58e f S ω, p⟫_ℂ := by
  obtain ⟨u, hu, hul⟩ := mem_closure_iff_seq_limit.1
    (show p ∈ closure (Submodule.span ℂ (range fun t : S => waveLp_58e f t) : Set _) from hp)
  choose T a hT hua using fun n => span_trig_58e (hu n)
  refine measurable_of_tendsto_metrizable (f := fun n ω => trigPoly (T n) (a n) ω)
    (fun n => (continuous_trigPoly (T n) (a n)).measurable) (tendsto_pi_nhds.2 fun ω => ?_)
  have h3 : Tendsto (fun n => ⟪evVec_58e f S ω, u n⟫_ℂ) atTop (𝓝 ⟪evVec_58e f S ω, p⟫_ℂ) :=
    Filter.Tendsto.inner tendsto_const_nhds hul
  exact h3.congr fun n => by rw [hua n]; exact h.eval_trig (hT n) _ ω

/-- `∫ |⟪k_ω,p⟫|² f(ω)dω = ‖p‖²` for `p ∈ H_S`. -/
theorem EvSpec_58e.lint_rep {S : Set E} {C₀ : ℝ} (h : EvSpec_58e f S C₀) (hm : Measurable f)
    {p : Lp ℂ 2 (specMeas_56e f)} (hp : p ∈ HS_58e f S) :
    ∫⁻ ω, ‖⟪evVec_58e f S ω, p⟫_ℂ‖ₑ ^ 2 * ENNReal.ofReal (f (WithLp.ofLp ω)) = ENNReal.ofReal (‖p‖ ^ 2) := by
  have hme := h.meas hp
  have h1 : ENNReal.ofReal (‖p‖ ^ 2) = ∫⁻ ω, ‖p ω‖ₑ ^ 2 ∂(specMeas_56e f) := by
    have hi : Integrable (fun ω => ‖p ω‖ ^ 2) (specMeas_56e f) := (Lp.memLp p).integrable_norm_pow two_ne_zero
    have h2 : ‖p‖ ^ 2 = ∫ ω, ‖p ω‖ ^ 2 ∂(specMeas_56e f) := by
      have h3 := congrArg Complex.re (L2.inner_def (𝕜 := ℂ) p p)
      rw [inner_self_eq_norm_sq_to_K] at h3
      have h4 : ∀ ω, ⟪p ω, p ω⟫_ℂ = ((‖p ω‖ ^ 2 : ℝ) : ℂ) := fun ω => by
        rw [inner_self_eq_norm_sq_to_K]; norm_cast
      simp only [h4] at h3
      rw [integral_complex_ofReal, Complex.ofReal_re] at h3
      rw [← h3]; norm_cast
    rw [h2, ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => sq_nonneg _)]
    exact lintegral_congr fun ω => by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rw [h1, ← lintegral_spec_58e hm (hme.eNorm.pow_const 2)]
  exact lintegral_congr_ae ((h.rep_ae hp).mono fun ω h => by beta_reduce at h ⊢; rw [h])

/-- `t ↦ e^{i⟨t,·⟩}` is continuous in `L²(f dω)`. -/
theorem continuous_waveLp_58e : Continuous fun t : E => waveLp_58e f t := by
  refine continuous_iff_continuousAt.2 fun t => ?_
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have h0 : ∀ s, ‖waveLp_58e f s - waveLp_58e f t‖ ^ 2 = ∫ ω, ‖wave s ω - wave t ω‖ ^ 2 ∂(specMeas_56e f) := by
    intro s
    have hm : MemLp (fun ω => wave s ω - wave t ω) 2 (specMeas_56e f) := (memLp_wave_58e f s).sub (memLp_wave_58e f t)
    have e : waveLp_58e f s - waveLp_58e f t = MemLp.toLp _ hm := (MemLp.toLp_sub (memLp_wave_58e f s) (memLp_wave_58e f t)).symm
    have h3 := congrArg Complex.re (L2.inner_def (𝕜 := ℂ) (MemLp.toLp _ hm) (MemLp.toLp _ hm))
    rw [inner_self_eq_norm_sq_to_K] at h3
    have h4 : ∫ ω, ⟪MemLp.toLp _ hm ω, MemLp.toLp _ hm ω⟫_ℂ ∂(specMeas_56e f) = ((∫ ω, ‖wave s ω - wave t ω‖ ^ 2 ∂(specMeas_56e f) : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal]
      refine integral_congr_ae (hm.coeFn_toLp.mono fun ω h => ?_)
      beta_reduce
      rw [h, inner_self_eq_norm_sq_to_K]; norm_cast
    rw [h4, Complex.ofReal_re] at h3
    rw [e, ← h3]; norm_cast
  have h1 : Tendsto (fun s => ∫ ω, ‖wave s ω - wave t ω‖ ^ 2 ∂(specMeas_56e f)) (𝓝 t) (𝓝 (∫ _ω, (0 : ℝ) ∂(specMeas_56e f))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => 4) (Eventually.of_forall fun s =>
      (((continuous_wave s).sub (continuous_wave t)).norm.pow 2).aestronglyMeasurable)
      (Eventually.of_forall fun s => ae_of_all _ fun ω => ?_) (integrable_const _) (ae_of_all _ fun ω => ?_)
    · have h2 := norm_sub_le (wave s ω) (wave t ω)
      rw [norm_wave, norm_wave] at h2
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      nlinarith [norm_nonneg (wave s ω - wave t ω)]
    · have h2 : Continuous fun s : E => ‖wave s ω - wave t ω‖ ^ 2 := by unfold wave; fun_prop
      simpa using h2.tendsto t
  rw [integral_zero] at h1
  have h2 := h1.sqrt
  rw [Real.sqrt_zero] at h2
  refine h2.congr fun s => ?_
  rw [← h0, Real.sqrt_sq (norm_nonneg _)]

/-- **Strong convergence of the projections onto the spans over the finite sets `T a`**, when every point of `S` is a limit
of points of closures: `S` lies in the closure of `S₁` and every point of `S₁` is a limit of points `t a ∈ T a`. -/
theorem tendsto_projS_58e {α : Type*} {l : Filter α} {S S₁ : Set E} (hS : S ⊆ closure S₁) (T : α → Submodule ℂ (Lp ℂ 2 (specMeas_56e f)))
    [∀ a, (T a).HasOrthogonalProjection]
    (hT : ∀ t ∈ S₁, ∃ y : α → E, (∀ᶠ a in l, waveLp_58e f (y a) ∈ T a) ∧ Tendsto y l (𝓝 t))
    {x : Lp ℂ 2 (specMeas_56e f)} (hx : x ∈ HS_58e f S) :
    Tendsto (fun a => (T a).starProjection x) l (𝓝 x) := by
  have hsub : HS_58e f S ≤ clSpan_56e fun t : S₁ => waveLp_58e f t := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 ?_) (Submodule.isClosed_topologicalClosure _)
    rintro _ ⟨t, rfl⟩
    have h1 : MapsTo (fun t : E => waveLp_58e f t) S₁ (clSpan_56e fun t : S₁ => waveLp_58e f t) := fun s hs =>
      mem_clSpan_56e (fun t : S₁ => waveLp_58e f t) ⟨s, hs⟩
    have h2 := h1.closure continuous_waveLp_58e (hS t.2)
    have h3 : IsClosed (clSpan_56e fun t : S₁ => waveLp_58e f t : Set (Lp ℂ 2 (specMeas_56e f))) :=
      Submodule.isClosed_topologicalClosure _
    rwa [h3.closure_eq] at h2
  refine tendsto_proj_56e (fun t : S₁ => waveLp_58e f t) T (fun t => ?_) (hsub hx)
  obtain ⟨y, hy, hyl⟩ := hT t t.2
  exact ⟨fun a => waveLp_58e f (y a), hy, (continuous_waveLp_58e.tendsto _).comp hyl⟩

end MLEJets.Bridge
#print axioms MLEJets.Bridge.EvSpec_58e.lint_rep
#print axioms MLEJets.Bridge.tendsto_projS_58e
