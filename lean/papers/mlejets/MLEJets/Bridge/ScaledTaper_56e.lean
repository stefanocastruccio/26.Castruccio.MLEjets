import MLEJets.Bridge.LipBoundary_56e
import GaussianLean.Fourier.ChristoffelRate
import GaussianLean.Fourier.TaperChristoffel
import MLEJets.SecondOrder

/-!
# Smoothed indicators at scale `w` and the kernels `ScaledKernels` of a Lipschitz domain

* `smInd_56e φ S w = 1_S * φ_w`, `φ_w = w^{-d}φ(·/w)`: a taper with values in `[0,1]`, equal to `1` at `x` when
  `B̄(x,w) ⊆ S` and to `0` when `B̄(x,w) ∩ S = ∅`, with `|F[1_S * φ_w](ξ)| ≤ |S| C_N (1+w|ξ|)^{-N}` (`smInd_decay_56e`);
* `scaledKernels_56e`: `ScaledKernels D C_D N C` for every `N` when `D` is bounded with a Lipschitz boundary.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace MLEJets.Bridge

open MeasureTheory Set Metric Filter Topology GaussianLean GaussianLean.Taper GaussianLean.Christoffel Module
open scoped ENNReal InnerProductSpace Real ContDiff

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V]

/-- `(1_S * φ_w)(x) = ∫ 1_S(x - wz)φ(z) dz`. -/
def smInd_56e (φ : V → ℝ) (S : Set V) (w : ℝ) (x : V) : ℝ := ∫ z, S.indicator (fun _ => (1 : ℝ)) (x - w • z) * φ z

/-- A mollifier: a nonnegative taper of integral one supported in the closed unit ball. -/
structure Moll_56e (φ : V → ℝ) : Prop where
  taper : IsTaper φ
  nonneg : ∀ x, 0 ≤ φ x
  int_one : ∫ x, φ x = 1
  supp : ∀ x, φ x ≠ 0 → ‖x‖ ≤ 1

lemma exists_moll_56e : ∃ φ : V → ℝ, Moll_56e φ := by
  let b : ContDiffBump (0 : V) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  refine ⟨b.normed volume, ⟨b.contDiff_normed, b.hasCompactSupport_normed⟩, b.nonneg_normed, b.integral_normed, ?_⟩
  intro x hx
  have h : x ∈ Function.support (b.normed volume) := hx
  rw [b.support_normed_eq, mem_ball_zero_iff] at h
  exact h.le

variable {φ : V → ℝ} {S : Set V} {w : ℝ}

lemma Moll_56e.integrable (h : Moll_56e φ) : Integrable φ :=
  h.taper.smooth.continuous.integrable_of_hasCompactSupport h.taper.compact

lemma smInd_integrand_56e (hφ : Moll_56e φ) (hS : MeasurableSet S) (x : V) :
    Integrable fun z => S.indicator (fun _ => (1 : ℝ)) (x - w • z) * φ z := by
  refine hφ.integrable.bdd_mul (c := 1) ?_ (ae_of_all _ fun z => ?_)
  · exact ((measurable_const.indicator hS).comp (measurable_const.sub (measurable_id.const_smul w))).aestronglyMeasurable
  · by_cases h : x - w • z ∈ S <;> simp [h]

lemma smInd_mem_56e (hφ : Moll_56e φ) (hS : MeasurableSet S) (x : V) : 0 ≤ smInd_56e φ S w x ∧ smInd_56e φ S w x ≤ 1 := by
  constructor
  · exact integral_nonneg fun z => mul_nonneg (indicator_nonneg (fun _ _ => zero_le_one) _) (hφ.nonneg z)
  · rw [← hφ.int_one]
    refine integral_mono (smInd_integrand_56e hφ hS x) hφ.integrable fun z => ?_
    exact mul_le_of_le_one_left (hφ.nonneg z) (indicator_le_self' (fun _ _ => zero_le_one) _ |>.trans (le_refl _))

lemma smInd_one_56e (hφ : Moll_56e φ) (hw : 0 < w) {x : V} (hx : closedBall x w ⊆ S) : smInd_56e φ S w x = 1 := by
  rw [← hφ.int_one]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  by_cases hz : φ z = 0
  · simp [hz]
  · have : x - w • z ∈ S := hx (by
      rw [mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hw]
      exact mul_le_of_le_one_right hw.le (hφ.supp z hz))
    simp [this]

lemma smInd_zero_56e (hφ : Moll_56e φ) (hw : 0 < w) {x : V} (hx : Disjoint (closedBall x w) S) :
    smInd_56e φ S w x = 0 := by
  refine integral_eq_zero_of_ae (ae_of_all _ fun z => ?_)
  by_cases hz : φ z = 0
  · simp [hz]
  · have : x - w • z ∉ S := fun h => Set.disjoint_left.1 hx (by
      rw [mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hw]
      exact mul_le_of_le_one_right hw.le (hφ.supp z hz)) h
    simp [this]

/-- `1_S * φ_w` as a convolution with a smooth compactly supported function. -/
lemma smInd_eq_conv_56e (hw : 0 < w) (x : V) :
    smInd_56e φ S w x = (convolution (fun u => (w ^ finrank ℝ V)⁻¹ * φ (w⁻¹ • u)) (S.indicator fun _ => (1 : ℝ))
      (ContinuousLinearMap.mul ℝ ℝ) volume) x := by
  unfold smInd_56e
  rw [convolution_def]
  simp only [ContinuousLinearMap.mul_apply']
  have h := Measure.integral_comp_inv_smul_of_nonneg (volume : Measure V)
    (fun z => S.indicator (fun _ => (1 : ℝ)) (x - w • z) * φ z) hw.le
  simp only [smul_inv_smul₀ hw.ne', smul_eq_mul] at h
  have e : ∀ t, (w ^ finrank ℝ V)⁻¹ * φ (w⁻¹ • t) * S.indicator (fun _ => (1 : ℝ)) (x - t) =
      (w ^ finrank ℝ V)⁻¹ * (S.indicator (fun _ => (1 : ℝ)) (x - t) * φ (w⁻¹ • t)) := fun t => by ring
  simp only [e]
  rw [integral_const_mul, h, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]

lemma smInd_taper_56e (hφ : Moll_56e φ) (hS : MeasurableSet S) (hSb : Bornology.IsBounded S) (hw : 0 < w) :
    IsTaper (smInd_56e φ S w) := by
  have e : smInd_56e φ S w = convolution (fun u => (w ^ finrank ℝ V)⁻¹ * φ (w⁻¹ • u)) (S.indicator fun _ => (1 : ℝ))
      (ContinuousLinearMap.mul ℝ ℝ) volume := funext fun x => smInd_eq_conv_56e hw x
  constructor
  · rw [e]
    refine HasCompactSupport.contDiff_convolution_left _ ?_ ?_ ?_
    · have h1 : HasCompactSupport fun u => φ (w⁻¹ • u) := hφ.taper.compact.comp_smul (inv_ne_zero hw.ne')
      exact h1.mul_left (f := fun _ => (w ^ finrank ℝ V)⁻¹)
    · exact contDiff_const.mul (hφ.taper.smooth.comp (contDiff_const_smul _))
    · exact ((integrable_indicator_iff hS).2 (integrableOn_const hSb.measure_lt_top.ne)).locallyIntegrable
  · refine HasCompactSupport.of_support_subset_isCompact (K := cthickening w (closure S))
      (hSb.isCompact_closure.cthickening) fun x hx => ?_
    by_contra hxn
    refine hx (smInd_zero_56e hφ hw (Set.disjoint_left.2 fun y hy hyS => hxn ?_))
    exact mem_cthickening_of_dist_le x y w _ (subset_closure hyS) (by rw [dist_comm]; exact hy)

/-- **The transform of `1_S * φ_w` factorises**: `F[1_S * φ_w](ξ) = F1_S(ξ)·Fφ(wξ)`. -/
lemma angFT_smInd_56e (hφ : Moll_56e φ) (hS : MeasurableSet S) (hSb : Bornology.IsBounded S) (ξ : V) :
    angFT (cplx (smInd_56e φ S w)) ξ = angFT (cplx (S.indicator fun _ => (1 : ℝ))) ξ * angFT (cplx φ) (w • ξ) := by
  set I := S.indicator (fun _ : V => (1 : ℝ)) with hI
  have hIi : Integrable I := (integrable_indicator_iff hS).2 (integrableOn_const hSb.measure_lt_top.ne)
  have hIm : Measurable I := measurable_const.indicator hS
  set G : V × V → ℂ := fun p => Complex.exp (((⟪p.1, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) *
    (((I (p.1 - w • p.2) * φ p.2 : ℝ)) : ℂ) with hG
  have hsh : MeasurePreserving (fun p : V × V => (p.1 - w • p.2, p.2)) (volume.prod volume) (volume.prod volume) := by
    have h := (MeasurePreserving.id (volume : Measure V)).skew_product (g := fun a b => b - w • a)
      ((measurable_snd.sub (measurable_fst.const_smul w)))
      (ae_of_all _ fun a => (measurePreserving_sub_right (volume : Measure V) (w • a)).map_eq)
    have h2 := (Measure.measurePreserving_swap (μ := (volume : Measure V)) (ν := (volume : Measure V)))
    exact (h2.comp (h.comp h2))
  have hF : Integrable (fun p : V × V => I p.1 * φ p.2) (volume.prod volume) := hIi.mul_prod hφ.integrable
  have hF2 : Integrable (fun p : V × V => I (p.1 - w • p.2) * φ p.2) (volume.prod volume) :=
    hsh.integrable_comp_of_integrable hF
  have hGi : Integrable G (volume.prod volume) := by
    refine hF2.ofReal.bdd_mul (c := 1) ?_ (ae_of_all _ fun p => ?_)
    · exact (by fun_prop : Continuous fun p : V × V => Complex.exp (((⟪p.1, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I)).aestronglyMeasurable
    · rw [Complex.norm_exp_ofReal_mul_I]
  have h1 : angFT (cplx (smInd_56e φ S w)) ξ = ∫ x, ∫ z, G (x, z) := by
    unfold angFT cplx smInd_56e
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    beta_reduce
    rw [← integral_complex_ofReal, ← integral_const_mul]
  rw [h1, integral_integral_swap hGi]
  have h3 : ∀ z, ∫ x, G (x, z) = angFT (cplx I) ξ * (Complex.exp (((⟪z, w • ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) * (φ z : ℂ)) := by
    intro z
    rw [← integral_add_right_eq_self (fun x => G (x, z)) (w • z)]
    unfold angFT cplx
    rw [← integral_mul_const]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [hG, add_sub_cancel_right, inner_add_left, inner_smul_left, inner_smul_right, conj_trivial]
    push_cast
    rw [add_mul, Complex.exp_add]
    ring
  simp only [h3]
  rw [integral_const_mul]
  rfl

/-- **Decay at scale `w`**: `|F[1_S * φ_w](ξ)| ≤ |S| C (1+w|ξ|)^{-N}`, `C` depending on `φ`, `N` only. -/
theorem smInd_decay_56e (hφ : Moll_56e φ) (N : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : Set V) (w : ℝ), MeasurableSet S →
    Bornology.IsBounded S → 0 < w → ∀ ξ,
      ‖angFT (cplx (smInd_56e φ S w)) ξ‖ ≤ (volume S).toReal * C * (1 + w * ‖ξ‖) ^ (-N) := by
  obtain ⟨C, hC, h⟩ := hφ.taper.cplx.decay N
  refine ⟨C, hC, fun S w hS hSb hw ξ => ?_⟩
  rw [angFT_smInd_56e hφ hS hSb, norm_mul, mul_assoc]
  refine mul_le_mul ?_ ?_ (norm_nonneg _) ENNReal.toReal_nonneg
  · unfold angFT
    refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    have : ∀ x, ‖Complex.exp (((⟪x, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) * cplx (S.indicator fun _ => (1 : ℝ)) x‖ =
        S.indicator (fun _ => (1 : ℝ)) x := fun x => by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
      by_cases hx : x ∈ S <;> simp [cplx, hx]
    simp only [this]
    rw [integral_indicator hS]; simp [Measure.real]
  · have := h (w • ξ)
    rwa [norm_smul, Real.norm_eq_abs, abs_of_pos hw] at this

open FourierTransform SchwartzMap in
/-- **Christoffel kernel of a taper**: a taper `ψ` equal to one on `D` gives the kernel `(2π)^{-d}ψ̌`. -/
theorem kernel_of_taper_56e {D : Set V} {ψ : V → ℝ} (hψ : IsTaper ψ) (h1 : ∀ x ∈ D, ψ x = 1) {A : ℝ}
    (hA : ∫ x, ψ x ^ 2 ≤ A) :
    ∃ K : ChristoffelKernel D (((2 * π) ^ finrank ℝ V)⁻¹ * A), ∀ ζ,
      K.φ ζ = (((2 * π) ^ finrank ℝ V)⁻¹ : ℝ) * angFT (cplx ψ) ζ := by
  set d := finrank ℝ V
  have h2π : (0 : ℝ) < 2 * π := by positivity
  set c₀ : ℝ := ((2 * π) ^ d)⁻¹ with hc₀
  set S : 𝓢(V, ℂ) := hψ.cplx.toSchwartz
  have hS : ∀ x, S x = (ψ x : ℂ) := fun x => rfl
  set G : 𝓢(V, ℂ) := 𝓕⁻ S
  set L : V ≃L[ℝ] V := (LinearEquiv.smulOfNeZero ℝ V (2 * π)⁻¹ (inv_ne_zero h2π.ne')).toContinuousLinearEquiv
  set Φ : 𝓢(V, ℂ) := c₀ • compCLMOfContinuousLinearEquiv ℂ L G
  have hΦ : ∀ ζ, Φ ζ = (c₀ : ℂ) * G ((2 * π)⁻¹ • ζ) := fun ζ => by simp [Φ, L, Complex.real_smul]
  refine ⟨{ φ := Φ, cont := Φ.continuous, decay := ?_, repr := ?_, l2 := ?_ }, fun ζ => ?_⟩
  · intro N
    refine ⟨2 ^ N * (Finset.Iic (N, 0)).sup (fun m => SchwartzMap.seminorm ℂ m.1 m.2) Φ, fun ζ => ?_⟩
    simpa using one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (N, 0)) le_rfl le_rfl Φ ζ
  · intro t ht
    have hG : ∀ v, (𝓕 (G : V → ℂ)) v = (ψ v : ℂ) := fun v => by
      rw [← fourier_coe, show 𝓕 G = S from fourier_fourierInv_eq S, hS]
    set f : V → ℂ := fun v => (c₀ : ℂ) * (G v * wave t (-((2 * π) • v)))
    have e1 : (fun ζ => Φ ζ * wave t (-ζ)) = fun ζ => f ((2 * π)⁻¹ • ζ) := by
      funext ζ
      simp only [f, hΦ, smul_smul, mul_inv_cancel₀ h2π.ne', one_smul]
      ring
    rw [e1, Measure.integral_comp_inv_smul_of_nonneg volume _ h2π.le, integral_const_mul]
    have e2 : ∫ v, G v * wave t (-((2 * π) • v)) = 𝓕 (G : V → ℂ) t := by
      rw [Real.fourier_eq']
      refine integral_congr_ae (ae_of_all _ fun v => ?_)
      simp only [wave, smul_eq_mul, inner_neg_right, inner_smul_right, real_inner_comm t v]
      rw [mul_comm]; congr 2; push_cast; ring
    rw [e2, hG, h1 t ht, Complex.ofReal_one, mul_one, Complex.real_smul, hc₀]
    push_cast
    exact mul_inv_cancel₀ (by positivity)
  · have hint : ∀ g : 𝓢(V, ℂ), Integrable (fun x => ‖g x‖ ^ 2) :=
      fun g => (g.memLp 2 two_ne_zero).integrable_norm_pow two_ne_zero
    have hl : ∀ g : 𝓢(V, ℂ), ∫⁻ x, ‖g x‖ₑ ^ 2 = ENNReal.ofReal (∫ x, ‖g x‖ ^ 2) := fun g => by
      rw [ofReal_integral_eq_lintegral_ofReal (hint g) (ae_of_all _ fun x => by positivity)]
      refine lintegral_congr fun x => ?_
      rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    have hPl : ∫ x, ‖G x‖ ^ 2 = ∫ x, ‖S x‖ ^ 2 := integral_norm_sq_fourierInv S
    have hΦ2 : ∫ ζ, ‖Φ ζ‖ ^ 2 = c₀ * ∫ x, ‖G x‖ ^ 2 := by
      have e : (fun ζ => ‖Φ ζ‖ ^ 2) = fun ζ => c₀ ^ 2 * ‖G ((2 * π)⁻¹ • ζ)‖ ^ 2 := by
        funext ζ
        rw [hΦ, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      rw [e, integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg volume (fun x => ‖G x‖ ^ 2) h2π.le, smul_eq_mul,
        ← mul_assoc, hc₀]
      congr 1
      field_simp
      rfl
    have hS2 : ∫ x, ‖S x‖ ^ 2 = ∫ x, ψ x ^ 2 := integral_congr_ae (ae_of_all _ fun x => by
      show ‖(ψ x : ℂ)‖ ^ 2 = _
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs])
    show ∫⁻ x, ‖Φ x‖ₑ ^ 2 ≤ _
    rw [hl Φ, hΦ2, hPl, hS2]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hA (by positivity))
  · show Φ ζ = _
    rw [hΦ]
    exact congrArg (fun z : ℂ => (c₀ : ℂ) * z) (angFT_schwartz hψ.cplx.toSchwartz ζ).symm

/-- **`ScaledKernels` for a bounded set with a Lipschitz boundary** (every order `N`). -/
theorem scaledKernels_56e {D : Set V} (hD : Bornology.IsBounded D) (hL : LipBoundary_56e D) (N : ℝ) :
    ∃ CD Cdec : ℝ, 0 ≤ CD ∧ ScaledKernels D CD N Cdec := by
  obtain ⟨φ, hφ⟩ := exists_moll_56e (V := V)
  obtain ⟨C₁, hC₁, hdec⟩ := smInd_decay_56e hφ N
  obtain ⟨C₂, hC₂, hvol⟩ := volume_outer_56e hD hL
  set c₀ : ℝ := ((2 * π) ^ finrank ℝ V)⁻¹
  set A := (volume (closure D)).toReal
  have hA : 0 ≤ A := ENNReal.toReal_nonneg
  refine ⟨C₂ * 3, c₀ * ((A + C₂ * 3) * C₁), by positivity, fun w hw hw1 => ?_⟩
  set S := thickening (2 * w) D
  have hSm : MeasurableSet S := isOpen_thickening.measurableSet
  have hSb : Bornology.IsBounded S := hD.thickening
  have hψ := smInd_taper_56e hφ hSm hSb hw
  set ψ := smInd_56e φ S w
  have hψm := fun x => smInd_mem_56e (w := w) hφ hSm x
  have hvS : ∀ v, 0 < v → v ≤ 4 → (volume (thickening v D)).toReal ≤ A + C₂ * v := fun v h0 h2 =>
    ENNReal.toReal_le_of_le_ofReal (by positivity) (hvol v h0 h2)
  have hout : ∀ x, x ∉ thickening (3 * w) D → ψ x = 0 := fun x hx => by
    refine smInd_zero_56e hφ hw (Set.disjoint_left.2 fun y hy hyS => hx ?_)
    obtain ⟨z, hz, hyz⟩ := mem_thickening_iff.1 hyS
    refine mem_thickening_iff.2 ⟨z, hz, ?_⟩
    have : dist x y ≤ w := by rw [dist_comm]; exact hy
    linarith [dist_triangle x y z]
  have hint : ∫ x, ψ x ^ 2 ≤ A + C₂ * 3 * w := by
    have hTm : MeasurableSet (thickening (3 * w) D) := isOpen_thickening.measurableSet
    have hTf : volume (thickening (3 * w) D) ≠ ⊤ := hD.thickening.measure_lt_top.ne
    calc ∫ x, ψ x ^ 2 ≤ ∫ x, (thickening (3 * w) D).indicator (fun _ => (1 : ℝ)) x := by
          refine integral_mono_of_nonneg (ae_of_all _ fun x => sq_nonneg _)
            ((integrable_indicator_iff hTm).2 (integrableOn_const hTf)) (ae_of_all _ fun x => ?_)
          by_cases hx : x ∈ thickening (3 * w) D
          · beta_reduce
            rw [indicator_of_mem hx]
            nlinarith [(hψm x).1, (hψm x).2]
          · beta_reduce
            rw [indicator_of_notMem hx, hout x hx]; simp
      _ = (volume (thickening (3 * w) D)).toReal := by rw [integral_indicator hTm]; simp [Measure.real]
      _ ≤ A + C₂ * (3 * w) := hvS _ (by positivity) (by linarith)
      _ = _ := by ring
  obtain ⟨K, hK⟩ := kernel_of_taper_56e (D := D) hψ (fun x hx => smInd_one_56e hφ hw fun y hy =>
    mem_thickening_iff.2 ⟨x, hx, (mem_closedBall.1 hy).trans_lt (by linarith)⟩) hint
  refine ⟨K, fun ζ => ?_⟩
  rw [hK, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_assoc]
  refine mul_le_mul_of_nonneg_left ((hdec S w hSm hSb hw ζ).trans ?_) (by positivity)
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hC₁) (by positivity)
  exact (hvS (2 * w) (by positivity) (by linarith)).trans (by nlinarith)

end MLEJets.Bridge

#print axioms MLEJets.Bridge.scaledKernels_56e
