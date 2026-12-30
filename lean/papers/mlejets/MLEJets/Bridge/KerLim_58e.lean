import MLEJets.Bridge.KerEv_58e
import MLEJets.Bridge.KerAlg_58e
import MLEJets.Bridge.LipBoundary_56e

/-!
# The limit kernel `Π_D` and `Π_h → Π_D`

`f` a density on `ℝ^d`, `D` bounded with a Lipschitz boundary, `e_t(ω) = e^{-i⟨t,ω⟩}` (`wave (-t)`).
* `HS_58e f (-D)`: the closed span of `{e_t : t ∈ D}` in `L²(f dω)`; `KS_58e f (-D)`: its reproducing kernel;
* `PiD_58e f D ω η = f(ω)^{1/2}f(η)^{1/2}K_D(ω,η)`; `diagD_58e f D ω = Π_D(ω,ω)`;
* `kerPi_eq_58e`: `Π_h(ω,η) = f_h(ω)^{1/2}f_h(η)^{1/2}⟪k_ω, P_hk_η⟫`, `P_h` the projection onto the span of the waves of the grid;
* `tendsto_fold_58e`, `tendsto_kerPi_58e`: `g_h → g`, `Π_h → Π_D` pointwise; `PiD_marg_58e`: `∫|Π_D(ω,η)|²dη = Π_D(ω,ω)`.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace MLEJets.Bridge

open MeasureTheory Set Matrix Filter Topology GaussianLean GaussianLean.TaperGrid GaussianLean.Christoffel MLEJets.TraceR56g
open GaussianLean.Poisson
open scoped Real InnerProductSpace ComplexConjugate ENNReal Pointwise

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- `Π_D(ω,η) = f(ω)^{1/2}f(η)^{1/2}K_D(ω,η)`, `K_D` the reproducing kernel of the closed span of `{e^{-i⟨t,·⟩} : t ∈ D}`. -/
def PiD_58e (f : (Fin d → ℝ) → ℝ) [IsFiniteMeasure (specMeas_56e f)] (D : Set (EuclideanSpace ℝ (Fin d)))
    (ω η : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ((√(f (WithLp.ofLp ω)) : ℝ) : ℂ) * ((√(f (WithLp.ofLp η)) : ℝ) : ℂ) * KS_58e f (-D) ω η

/-- `Π_D(ω,ω)`. -/
def diagD_58e (f : (Fin d → ℝ) → ℝ) [IsFiniteMeasure (specMeas_56e f)] (D : Set (EuclideanSpace ℝ (Fin d)))
    (ω : EuclideanSpace ℝ (Fin d)) : ℝ := (PiD_58e f D ω ω).re

lemma gwave_eq_58e (h : ℝ) (q : Fin d → ℤ) (ω : E) : gwave h q ω = wave (-(h • zE q)) ω := by
  unfold gwave wave
  rw [inner_neg_left, real_inner_comm ω]; push_cast; ring_nf

lemma smul_zE_inj_58e {h : ℝ} (hh : 0 < h) : Function.Injective fun q : Fin d → ℤ => h • (zE q : E) := by
  intro a b hab
  have h1 : (zE a : E) = zE b := smul_right_injective E hh.ne' hab
  funext i
  have := congrArg (fun x : E => x i) h1
  simpa [zE, zvec] using this

section Gram

variable {n : ℕ} {f : (Fin d → ℝ) → ℝ} [IsFiniteMeasure (specMeas_56e f)] {h : ℝ} {m : Fin n → Fin d → ℤ}

/-- The span of the waves of the grid points in `L²(f dω)`. -/
def Wh_58e (f : (Fin d → ℝ) → ℝ) [IsFiniteMeasure (specMeas_56e f)] (h : ℝ) (m : Fin n → Fin d → ℤ) :
    Submodule ℂ (Lp ℂ 2 (specMeas_56e f)) := Submodule.span ℂ (Set.range fun k => waveLp_58e f (-(h • zE (m k))))

instance : (Wh_58e f h m).HasOrthogonalProjection := hasProj_span_56g _

set_option maxHeartbeats 1600000 in
/-- The Gram matrix is `Σ[f]`. -/
lemma gram_wave_58e (hf : GridSymb_56g h f) (hpos : ∀ ω, 0 < f ω) (l k : Fin n) :
    ⟪waveLp_58e f (-(h • zE (m l))), waveLp_58e f (-(h • zE (m k)))⟫_ℂ = ((SigG_56g h m f l k : ℝ) : ℂ) := by
  have hfE : Integrable (fun ω : E => f (WithLp.ofLp ω)) :=
    (PiLp.volume_preserving_ofLp (ι := Fin d)).integrable_comp_emb
      (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurableEmbedding |>.2 hf.integrable
  set θ : E → ℝ := fun ω => ∑ i, ω i * (h * m l i - h * m k i)
  have hw : ∀ ω : E, conj (wave (-(h • zE (m l))) ω) * wave (-(h • zE (m k))) ω = Complex.exp ((θ ω : ℂ) * Complex.I) := by
    intro ω
    unfold wave
    rw [← Complex.exp_conj, ← Complex.exp_add]
    congr 1
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
    have : θ ω = -⟪-(h • zE (m l)), ω⟫_ℝ + ⟪-(h • zE (m k)), ω⟫_ℝ := by
      simp only [θ, inner_neg_left, PiLp.inner_apply, zE, zvec, PiLp.smul_apply, smul_eq_mul, RCLike.inner_apply, conj_trivial]
      rw [neg_neg, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [this]; push_cast; ring
  have hθc : Continuous θ := by fun_prop
  rw [L2.inner_def]
  have e1 : ∫ ω, ⟪waveLp_58e f (-(h • zE (m l))) ω, waveLp_58e f (-(h • zE (m k))) ω⟫_ℂ ∂(specMeas_56e f) =
      ∫ ω, Complex.exp ((θ ω : ℂ) * Complex.I) ∂(specMeas_56e f) := by
    refine integral_congr_ae ?_
    filter_upwards [(memLp_wave_58e f (-(h • zE (m l)))).coeFn_toLp, (memLp_wave_58e f (-(h • zE (m k)))).coeFn_toLp] with ω h1 h2
    have h1' : (waveLp_58e f (-(h • zE (m l))) : E → ℂ) ω = wave (-(h • zE (m l))) ω := h1
    have h2' : (waveLp_58e f (-(h • zE (m k))) : E → ℂ) ω = wave (-(h • zE (m k))) ω := h2
    rw [h1', h2', ← hw, RCLike.inner_apply, mul_comm]
  have hfm : Measurable fun ω : E => f (WithLp.ofLp ω) := hf.measurable.comp (PiLp.continuous_ofLp 2 _).measurable
  rw [e1, specMeas_56e, integral_withDensity_eq_integral_toReal_smul hfm.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have ic : Integrable fun ω : E => f (WithLp.ofLp ω) * Real.cos (θ ω) :=
    hfE.mul_bdd (c := 1) (Real.continuous_cos.comp hθc).aestronglyMeasurable
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
  have is : Integrable fun ω : E => f (WithLp.ofLp ω) * Real.sin (θ ω) :=
    hfE.mul_bdd (c := 1) (Real.continuous_sin.comp hθc).aestronglyMeasurable
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact Real.abs_sin_le_one _)
  have e2 : ∀ ω : E, (ENNReal.ofReal (f (WithLp.ofLp ω))).toReal • Complex.exp ((θ ω : ℂ) * Complex.I) =
      ((f (WithLp.ofLp ω) * Real.cos (θ ω) : ℝ) : ℂ) + ((f (WithLp.ofLp ω) * Real.sin (θ ω) : ℝ) : ℂ) * Complex.I := by
    intro ω
    rw [ENNReal.toReal_ofReal (hpos _).le, Complex.exp_mul_I, Complex.real_smul]; push_cast; ring
  simp only [e2]
  rw [integral_add ic.ofReal (is.ofReal.mul_const _), integral_mul_const, integral_complex_ofReal, integral_complex_ofReal]
  have hodd : ∫ ω : E, f (WithLp.ofLp ω) * Real.sin (θ ω) = 0 := by
    have h1 := integral_neg_eq_self (fun ω : E => f (WithLp.ofLp ω) * Real.sin (θ ω)) volume
    have h2 : ∀ ω : E, f (WithLp.ofLp (-ω)) * Real.sin (θ (-ω)) = -(f (WithLp.ofLp ω) * Real.sin (θ ω)) := by
      intro ω
      have : θ (-ω) = -θ ω := by simp [θ, Finset.sum_neg_distrib]
      rw [this, Real.sin_neg, WithLp.ofLp_neg, hf.even]; ring
    simp only [h2, integral_neg] at h1
    linarith
  rw [hodd]
  have hcos : ∫ ω : E, f (WithLp.ofLp ω) * Real.cos (θ ω) = SigG_56g h m f l k := by
    have := (PiLp.volume_preserving_ofLp (ι := Fin d)).integral_comp
      (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurableEmbedding
      (fun ω : Fin d → ℝ => f ω * Real.cos (∑ i, ω i * (h * m l i - h * m k i)))
    exact this
  rw [hcos]; simp

/-- **`Π_h(ω,η) = f_h(ω)^{1/2}f_h(η)^{1/2}⟪k_ω, P_hk_η⟫`.** -/
theorem kerPi_eq_58e (hh : 0 < h) (hm : Function.Injective m) (hf : GridSymb_56g h f) (hpos : ∀ ω, 0 < f ω) {S : Set E}
    {C₀ : ℝ} (hE : EvSpec_58e f S C₀) (hS : ∀ k, -(h • zE (m k)) ∈ S) (ω η : E) :
    kerPi_56g h m f ω η = ((√(foldE h f ω) : ℝ) : ℂ) * ((√(foldE h f η) : ℝ) : ℂ) *
      ⟪evVec_58e f S ω, (Wh_58e f h m).starProjection (evVec_58e f S η)⟫_ℂ := by
  have hp := projOp_eq_56g (fun k => waveLp_58e f (-(h • zE (m k)))) (SigG_56g h m f) (sig_unit_56g hh hf hpos hm)
    (gram_wave_58e hf hpos)
  have hp' : (Wh_58e f h m).starProjection = projOp_56g (fun k => waveLp_58e f (-(h • zE (m k)))) (SigG_56g h m f)⁻¹ := hp.symm
  rw [hp', projOp_apply_56g, inner_sum, Finset.mul_sum, kerPi_56g]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [inner_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [inner_smul_right, hE.eval ω _ (hS k), ← inner_conj_symm, hE.eval η _ (hS l)]
  simp only [vFun_56g, gwave_eq_58e, map_mul, Complex.conj_ofReal]; ring

end Gram

/-- **`g_h(ω) → g(ω)`** as `h → 0`. -/
theorem tendsto_fold_58e {g : (Fin d → ℝ) → ℝ} {C s : ℝ} (hs : (d : ℝ) < s) (hg : ∀ ω, |g ω| ≤ C * (1 + ‖ω‖) ^ (-s)) (ω : E) :
    Tendsto (fun h => foldE h g ω) (𝓝[>] 0) (𝓝 (g (WithLp.ofLp ω))) := by
  classical
  set x := WithLp.ofLp ω
  have hs0 : 0 < s := (Nat.cast_nonneg d).trans_lt hs
  have hC : 0 ≤ C := by
    have := (abs_nonneg _).trans (hg 0); simpa using this
  -- majorant of the aliases
  have hq1 : ∀ q : Fin d → ℤ, q ≠ 0 → 1 ≤ ‖intVec q‖ := fun q hq => by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hq
    have h1 : (1 : ℝ) ≤ |(q i : ℝ)| := by exact_mod_cast Int.one_le_abs hi
    exact h1.trans (by simpa [intVec] using norm_le_pi_norm (intVec q) i)
  have hsum : Summable fun q : Fin d → ℤ => (1 + ‖intVec q‖) ^ (-s) := by
    have := summable_fold_dom (B := 1) (d := d) (h := 2 * π) (by positivity) hs 0
    have e : 2 * π / (2 * π) = 1 := div_self (by positivity)
    simpa [e] using this
  set δ : ℝ := min 1 (π / (1 + ‖x‖))
  have hδ : 0 < δ := lt_min one_pos (by positivity)
  have hbd : ∀ h ∈ Ioo (0 : ℝ) δ, ∀ q : Fin d → ℤ, q ≠ 0 → 
      |g (x + (2 * π / h) • intVec q)| ≤ C * h ^ s * (2 ^ s * (1 + ‖intVec q‖) ^ (-s)) := by
    intro h hh q hq
    have hh0 := hh.1
    have hx : ‖x‖ ≤ π / h := by
      have := (hh.2.le.trans (min_le_right _ _))
      rw [le_div_iff₀ (by positivity)] at this
      rw [le_div_iff₀ hh0]; nlinarith [norm_nonneg x]
    have hq' := hq1 q hq
    have h1 : (1 + ‖intVec q‖) / (2 * h) ≤ 1 + ‖x + (2 * π / h) • intVec q‖ := by
      have h2 : ‖(2 * π / h) • intVec q‖ ≤ ‖x + (2 * π / h) • intVec q‖ + ‖x‖ := by
        have := norm_sub_le (x + (2 * π / h) • intVec q) x
        rwa [add_sub_cancel_left] at this
      rw [norm_smul, Real.norm_of_nonneg (by positivity)] at h2
      have h3 : (1 + ‖intVec q‖) / (2 * h) ≤ π / h * ‖intVec q‖ := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hh0]
        have := Real.pi_gt_three
        nlinarith [mul_pos hh0 (by linarith : (0 : ℝ) < ‖intVec q‖)]
      have h4 : 2 * π / h * ‖intVec q‖ = π / h * ‖intVec q‖ + π / h * ‖intVec q‖ := by ring
      have h5 : π / h ≤ π / h * ‖intVec q‖ := le_mul_of_one_le_right (by positivity) hq'
      linarith
    refine (hg _).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hC
    calc _ ≤ ((1 + ‖intVec q‖) / (2 * h)) ^ (-s) := Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by linarith)
      _ = _ := by
        rw [Real.div_rpow (by positivity) (by positivity), Real.rpow_neg (by positivity : (0 : ℝ) ≤ 2 * h), div_inv_eq_mul,
          Real.mul_rpow (by positivity) hh0.le]; ring
  set K := ∑' q : Fin d → ℤ, 2 ^ s * (1 + ‖intVec q‖) ^ (-s)
  have hmain : ∀ᶠ h in 𝓝[>] (0 : ℝ), |foldE h g ω - g x| ≤ C * h ^ s * K := by
    filter_upwards [Ioo_mem_nhdsGT hδ] with h hh
    have hS : Summable fun q : Fin d → ℤ => g (x + (2 * π / h) • intVec q) :=
      (summable_fold_of_le hh.1 hs (g := fun ω => |g ω|) (fun _ => abs_nonneg _) hg x).of_abs
    have e1 : foldE h g ω = g x + ∑' q : Fin d → ℤ, if q = 0 then 0 else g (x + (2 * π / h) • intVec q) := by
      have := hS.tsum_eq_add_tsum_ite (0 : Fin d → ℤ)
      have e0 : g (x + (2 * π / h) • intVec (0 : Fin d → ℤ)) = g x := by
        congr 1; ext i; simp [intVec]
      rw [e0] at this; exact this
    rw [e1, add_sub_cancel_left]
    have h2 : ∀ q : Fin d → ℤ, ‖(if q = 0 then 0 else g (x + (2 * π / h) • intVec q) : ℝ)‖ ≤
        C * h ^ s * (2 ^ s * (1 + ‖intVec q‖) ^ (-s)) := fun q => by
      have h0 := hh.1
      by_cases hq : q = 0
      · simp only [hq, ite_true, norm_zero]; positivity
      · simp only [hq, ite_false]; exact hbd h hh q hq
    have h3 := tsum_of_norm_bounded ((hsum.mul_left (2 ^ s)).mul_left (C * h ^ s)).hasSum h2
    rwa [tsum_mul_left] at h3
  have hz : Tendsto (fun h : ℝ => C * h ^ s * K) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun h : ℝ => h ^ s) (𝓝[>] 0) (𝓝 0) := by
      have := (Real.continuousAt_rpow_const 0 s (Or.inr hs0.le)).tendsto
      rw [Real.zero_rpow hs0.ne'] at this
      exact this.mono_left nhdsWithin_le_nhds
    simpa using (h1.const_mul C).mul_const K
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hmain hz

/-- A set with a Lipschitz boundary lies in the closure of its interior. -/
lemma lip_subset_closure_interior_58e {D : Set E} (hL : LipBoundary_56e D) : D ⊆ closure (interior D) := by
  intro x hx
  by_cases hi : x ∈ interior D
  · exact subset_closure hi
  have hfr : x ∈ frontier D := ⟨subset_closure hx, hi⟩
  obtain ⟨e, r, L, φ, he, hr, -, hφ, hb⟩ := hL x hfr
  have h1 : φ x ≤ ⟪e, x⟫_ℝ := by
    by_contra hlt
    push Not at hlt
    exact (hb x (Metric.mem_ball_self hr)).2 hlt (subset_closure hx)
  rw [Metric.mem_closure_iff]
  intro ε hε
  set s := min (ε / 2) (r / 2)
  have hs : 0 < s := lt_min (by positivity) (by positivity)
  have hd : dist (x + s • e) x = s := by rw [dist_eq_norm, add_sub_cancel_left, norm_smul, he, mul_one, Real.norm_of_nonneg hs.le]
  refine ⟨x + s • e, (hb _ ?_).1 ?_, ?_⟩
  · rw [Metric.mem_ball, hd]; exact (min_le_right _ _).trans_lt (by linarith)
  · rw [hφ, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, he]; linarith
  · rw [dist_comm, hd]; exact (min_le_left _ _).trans_lt (by linarith)

/-- The full grid designs: `m h` enumerates `{q : h q ∈ D}`, without repetition. -/
structure FullGrid_58e (D : Set (EuclideanSpace ℝ (Fin d))) (N : ℝ → ℕ) (m : ∀ h, Fin (N h) → Fin d → ℤ) : Prop where
  inj : ∀ h, 0 < h → Function.Injective (m h)
  mem : ∀ h, 0 < h → ∀ q : Fin d → ℤ, (∃ k, m h k = q) ↔ h • (zE q : EuclideanSpace ℝ (Fin d)) ∈ D

/-- Every point of `ℝ^d` is a limit of grid points. -/
lemma exists_grid_58e (t : E) : ∃ q : ℝ → Fin d → ℤ, Tendsto (fun h => h • (zE (q h) : E)) (𝓝[>] 0) (𝓝 t) := by
  refine ⟨fun h i => round (t i / h), ?_⟩
  have hc : ∀ i, Tendsto (fun h : ℝ => h * (round (t i / h) : ℝ)) (𝓝[>] 0) (𝓝 (t i)) := by
    intro i
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hz : Tendsto (fun h : ℝ => h * (1 / 2)) (𝓝[>] 0) (𝓝 0) := by
      have : Tendsto (fun h : ℝ => h * (1 / 2)) (𝓝 0) (𝓝 (0 * (1 / 2))) := (continuous_id.mul continuous_const).tendsto 0
      rw [zero_mul] at this; exact this.mono_left nhdsWithin_le_nhds
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hz
    filter_upwards [self_mem_nhdsWithin] with h hh
    have hh' : 0 < h := hh
    have e : h * (round (t i / h) : ℝ) - t i = -(h * (t i / h - round (t i / h))) := by field_simp; ring
    rw [e, norm_neg, norm_mul, Real.norm_of_nonneg hh'.le, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (abs_sub_round _) hh'.le
  have h2 : Tendsto (fun h : ℝ => fun i => h * (round (t i / h) : ℝ)) (𝓝[>] 0) (𝓝 (WithLp.ofLp t)) := tendsto_pi_nhds.2 hc
  have h3 := ((PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).tendsto _).comp h2
  refine h3.congr fun h => ?_
  ext i; simp [zE, zvec]

section Limit

variable {D : Set (EuclideanSpace ℝ (Fin d))} {N : ℝ → ℕ} {m : ∀ h, Fin (N h) → Fin d → ℤ}
  {f : (Fin d → ℝ) → ℝ} [IsFiniteMeasure (specMeas_56e f)] {C s C₀ : ℝ}

/-- **Step 1: `Π_h(ω,η) → Π_D(ω,η)`.** -/
theorem tendsto_kerPi_58e (hL : LipBoundary_56e D) (hG : FullGrid_58e D N m) (hs : (d : ℝ) < s) (hfm : Measurable f)
    (hfe : ∀ ω, f (-ω) = f ω) (hpos : ∀ ω, 0 < f ω) (hC : ∀ ω, |f ω| ≤ C * (1 + ‖ω‖) ^ (-s))
    (hE : EvSpec_58e f (-D) C₀) (ω η : E) :
    Tendsto (fun h => kerPi_56g h (m h) f ω η) (𝓝[>] 0) (𝓝 (PiD_58e f D ω η)) := by
  have h1 : Tendsto (fun h => (Wh_58e f h (m h)).starProjection (evVec_58e f (-D) η)) (𝓝[>] 0) (𝓝 (evVec_58e f (-D) η)) := by
    refine tendsto_projS_58e (S := -D) (S₁ := -(interior D)) ?_ _ (fun t ht => ?_) (hE.mem η)
    · intro x hx
      have h2 := lip_subset_closure_interior_58e hL (Set.mem_neg.1 hx)
      have h3 : MapsTo (fun y : E => -y) (interior D) (-(interior D)) := fun y hy => by simpa using hy
      have h4 := h3.closure continuous_neg h2
      simpa using h4
    · obtain ⟨q, hq⟩ := exists_grid_58e (-t)
      refine ⟨fun h => -(h • zE (q h)), ?_, by simpa using hq.neg⟩
      have ht' : interior D ∈ 𝓝 (-t) := isOpen_interior.mem_nhds (Set.mem_neg.1 ht)
      filter_upwards [hq ht', self_mem_nhdsWithin] with h h5 hh
      obtain ⟨k, hk⟩ := (hG.mem h hh (q h)).2 (interior_subset h5)
      rw [← hk]
      exact Submodule.subset_span ⟨k, rfl⟩
  have h2 : Tendsto (fun h => ⟪evVec_58e f (-D) ω, (Wh_58e f h (m h)).starProjection (evVec_58e f (-D) η)⟫_ℂ) (𝓝[>] 0)
      (𝓝 (KS_58e f (-D) ω η)) := Filter.Tendsto.inner tendsto_const_nhds h1
  have h3 : ∀ ξ : E, Tendsto (fun h => ((√(foldE h f ξ) : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 ((√(f (WithLp.ofLp ξ)) : ℝ) : ℂ)) := fun ξ =>
    (Complex.continuous_ofReal.tendsto _).comp (tendsto_fold_58e hs hC ξ).sqrt
  refine (((h3 ω).mul (h3 η)).mul h2).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  refine (kerPi_eq_58e hh (hG.inj h hh) (gridSymb_of_le_56g hh hs hfm hfe hC) hpos hE (fun k => ?_) ω η).symm
  rw [Set.neg_mem_neg]
  exact (hG.mem h hh _).1 ⟨k, rfl⟩

omit [IsFiniteMeasure (specMeas_56e f)] in
lemma diagPi_ofReal_58e {n : ℕ} (h : ℝ) (m : Fin n → Fin d → ℤ) (ω : E) :
    kerPi_56g h m f ω ω = ((diagPi_56g h m f ω : ℝ) : ℂ) := (Complex.conj_eq_iff_re.1 (ker_conj_58e ω ω)).symm

/-- `Π_D(ω,ω) = f(ω)‖k_ω‖²`. -/
lemma diagD_eq_58e (hpos : ∀ ω, 0 < f ω) (ω : E) : diagD_58e f D ω = f (WithLp.ofLp ω) * ‖evVec_58e f (-D) ω‖ ^ 2 := by
  have h1 : ⟪evVec_58e f (-D) ω, evVec_58e f (-D) ω⟫_ℂ = ((‖evVec_58e f (-D) ω‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K]; norm_cast
  rw [diagD_58e, PiD_58e, KS_58e, h1, ← Complex.ofReal_mul, Real.mul_self_sqrt (hpos _).le, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- `Π_D(η,ω) = conj Π_D(ω,η)`, so `|Π_D|` is symmetric. -/
lemma PiD_symm_58e (ω η : E) : ‖PiD_58e f D ω η‖ = ‖PiD_58e f D η ω‖ := by
  rw [PiD_58e, PiD_58e, KS_58e, KS_58e, ← inner_conj_symm (evVec_58e f (-D) ω)]
  simp only [norm_mul, RCLike.norm_conj]; ring

/-- **`∫|Π_D(ω,η)|²dη = Π_D(ω,ω)`.** -/
theorem PiD_marg_58e (hfm : Measurable f) (hpos : ∀ ω, 0 < f ω) (hE : EvSpec_58e f (-D) C₀) (ω : E) :
    Integrable (fun η => ‖PiD_58e f D ω η‖ ^ 2) ∧ ∫ η, ‖PiD_58e f D ω η‖ ^ 2 = diagD_58e f D ω := by
  have h1 := hE.lint_rep hfm (hE.mem ω)
  have hfE : Measurable fun η : E => f (WithLp.ofLp η) := hfm.comp (PiLp.continuous_ofLp 2 _).measurable
  have hme := hE.meas (hE.mem ω)
  have e : ∀ η, ENNReal.ofReal (‖PiD_58e f D ω η‖ ^ 2) = ENNReal.ofReal (f (WithLp.ofLp ω)) *
      (‖⟪evVec_58e f (-D) η, evVec_58e f (-D) ω⟫_ℂ‖ₑ ^ 2 * ENNReal.ofReal (f (WithLp.ofLp η))) := by
    intro η
    rw [PiD_symm_58e, PiD_58e, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, mul_pow, mul_pow,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (hpos _).le,
      Real.sq_sqrt (hpos _).le, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (sq_nonneg _),
      ← ENNReal.ofReal_mul (hpos _).le, KS_58e]
    congr 1; ring
  have h2 : ∫⁻ η, ENNReal.ofReal (‖PiD_58e f D ω η‖ ^ 2) = ENNReal.ofReal (diagD_58e f D ω) := by
    have hM : Measurable fun η : E => ‖⟪evVec_58e f (-D) η, evVec_58e f (-D) ω⟫_ℂ‖ₑ ^ 2 * ENNReal.ofReal (f (WithLp.ofLp η)) :=
      (hme.eNorm.pow_const 2).mul hfE.ennreal_ofReal
    simp only [e]
    rw [lintegral_const_mul _ hM, h1, ← ENNReal.ofReal_mul (hpos _).le,
      diagD_eq_58e hpos]
  have hm : AEStronglyMeasurable (fun η => ‖PiD_58e f D ω η‖ ^ 2) volume := by
    have : (fun η => ‖PiD_58e f D ω η‖ ^ 2) = fun η => (√(f (WithLp.ofLp η)) * √(f (WithLp.ofLp ω)) *
        ‖⟪evVec_58e f (-D) η, evVec_58e f (-D) ω⟫_ℂ‖) ^ 2 := by
      funext η
      rw [PiD_symm_58e, PiD_58e, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _), KS_58e]
    rw [this]
    exact (((hfE.sqrt.mul_const _).mul hme.norm).pow_const 2).aestronglyMeasurable
  have hd0 : 0 ≤ diagD_58e f D ω := by rw [diagD_eq_58e hpos]; exact mul_nonneg (hpos _).le (sq_nonneg _)
  refine ⟨⟨hm, ?_⟩, ?_⟩
  · rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => sq_nonneg _), h2]; exact ENNReal.ofReal_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => sq_nonneg _) hm, h2, ENNReal.toReal_ofReal hd0]

end Limit

end MLEJets.Bridge
#print axioms MLEJets.Bridge.tendsto_kerPi_58e
#print axioms MLEJets.Bridge.PiD_marg_58e
