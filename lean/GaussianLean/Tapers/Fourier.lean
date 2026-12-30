import Mathlib

/-!
# Fourier tapers I: the angular Fourier transform, rapid decay, Parseval (route 3 library)

General library (namespace `GaussianLean.Taper`, no paper notation) for the taper constructions of the supplement
(`sec:tv-taper`, `sec:taper`, `sec:far-sparse`). Ambient space: any finite-dimensional real inner product space `V`
with its Lebesgue (Haar) measure; `d = finrank ℝ V`.

* `angFT g ξ = ∫ g(x) e^{i⟨x,ξ⟩} dx` is the paper's transform `𝓕g` (angular frequency, `+` sign); it is Mathlib's inverse
  transform at `ξ/(2π)` (`angFT_eq_fourierInv`).
* `IsTaper χ` (real) / `IsCTaper g` (complex): smooth with compact support (`χ ∈ C_c^∞`). A taper is a Schwartz
  function (`IsCTaper.toSchwartz`), so `|𝓕g(ξ)| ≤ C_N (1+|ξ|)^{-N}` for every `N` (`IsCTaper.decay`).
* Modulation: `𝓕(g e^{-i⟨k,·⟩}) = 𝓕g(· - k)` (`angFT_modul`), i.e. `q_k = 𝓕χ(· - k)`.
* Plancherel in angular form `∫ conj(𝓕f) 𝓕g = (2π)^d ∫ conj(f) g` (`angFT_plancherel`) and the paper's Parseval identity
  `∫ conj(q_k) q_l = (2π)^d ĉ(l-k)` (`integral_conj_q_mul_q`), `ĉ(m) = ∫ χ² e^{-i⟨m,x⟩}` (`chat`).
* Fourier injectivity on tapers and a ball on which `|𝓕g| ≥ c > 0` (`IsCTaper.exists_ball_angFT_ge`), existence of
  tapers `0 ≤ χ ≤ 1` with prescribed small support and `∫χ > 0` (`exists_taper`).

What Mathlib provides: the Fourier transform on inner product spaces (`𝓕`, `𝓕⁻`), Schwartz space with the Fourier
transform as a map on it, inversion and Plancherel for Schwartz functions, `HasCompactSupport.toSchwartzMap`, bump
functions `ContDiffBump`. What is new here: the angular normalization, the rapid-decay statement in the form used by
the paper, modulation, Parseval for tapered exponentials, the nonvanishing ball.
-/

noncomputable section
set_option linter.unusedSectionVars false
namespace GaussianLean.Taper
open MeasureTheory Complex
open scoped FourierTransform RealInnerProductSpace ContDiff
set_option autoImplicit false

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- The paper's Fourier transform `𝓕g(ξ) = ∫ g(x) e^{i⟨x,ξ⟩} dx` (angular frequency). -/
def angFT (g : V → ℂ) (ξ : V) : ℂ := ∫ x, Complex.exp (((⟪x, ξ⟫ : ℝ) : ℂ) * I) * g x

theorem angFT_eq_fourierInv (g : V → ℂ) (ξ : V) :
    angFT g ξ = 𝓕⁻ g ((2 * Real.pi)⁻¹ • ξ) := by
  rw [Real.fourierInv_eq']
  unfold angFT
  congr 1; ext x
  rw [smul_eq_mul, inner_smul_right]
  congr 3
  have : (2 * Real.pi) ≠ 0 := by positivity
  push_cast
  field_simp

theorem angFT_schwartz (φ : SchwartzMap V ℂ) (ξ : V) :
    angFT φ ξ = (𝓕⁻ φ) ((2 * Real.pi)⁻¹ • ξ) := by
  rw [angFT_eq_fourierInv, SchwartzMap.fourierInv_coe]

theorem one_add_norm_le_two_pi (ξ : V) :
    1 + ‖ξ‖ ≤ 2 * Real.pi * (1 + ‖(2 * Real.pi)⁻¹ • ξ‖) := by
  have hp : 0 < 2 * Real.pi := by positivity
  have h1 : 1 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hp), mul_add, mul_one, ← mul_assoc,
    mul_inv_cancel₀ hp.ne', one_mul]
  linarith

/-- Decay of the transform of a Schwartz function, integer powers. -/
theorem angFT_schwartz_decay (φ : SchwartzMap V ℂ) (k : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ ξ : V, (1 + ‖ξ‖) ^ k * ‖angFT φ ξ‖ ≤ C := by
  set ψ : SchwartzMap V ℂ := 𝓕⁻ φ
  set S := (Finset.Iic (k, 0)).sup (fun m => SchwartzMap.seminorm ℝ m.1 m.2) ψ
  have hS : 0 ≤ S := apply_nonneg _ _
  refine ⟨(2 * Real.pi) ^ k * (2 ^ k * S), by positivity, fun ξ => ?_⟩
  set x := (2 * Real.pi)⁻¹ • ξ
  have h1 := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (k, 0)) le_rfl le_rfl ψ x
  rw [norm_iteratedFDeriv_zero] at h1
  rw [angFT_schwartz]
  calc (1 + ‖ξ‖) ^ k * ‖ψ x‖ ≤ (2 * Real.pi * (1 + ‖x‖)) ^ k * ‖ψ x‖ := by
        gcongr; exact one_add_norm_le_two_pi ξ
    _ = (2 * Real.pi) ^ k * ((1 + ‖x‖) ^ k * ‖ψ x‖) := by rw [mul_pow]; ring
    _ ≤ (2 * Real.pi) ^ k * (2 ^ k * S) := by gcongr


/-- Decay of the transform of a Schwartz function, real powers: `|𝓕φ(ξ)| ≤ C (1+|ξ|)^{-N}`. -/
theorem angFT_schwartz_decay_rpow (φ : SchwartzMap V ℂ) (N : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ ξ : V, ‖angFT φ ξ‖ ≤ C * (1 + ‖ξ‖) ^ (-N) := by
  obtain ⟨C, hC0, hC⟩ := angFT_schwartz_decay φ ⌈N⌉₊
  refine ⟨C, hC0, fun ξ => ?_⟩
  have hb : 1 ≤ 1 + ‖ξ‖ := by linarith [norm_nonneg ξ]
  have hpos : 0 < 1 + ‖ξ‖ := by linarith
  have hk : (1 + ‖ξ‖) ^ N ≤ (1 + ‖ξ‖) ^ (⌈N⌉₊ : ℕ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hb (Nat.le_ceil N)
  have hNpos : 0 < (1 + ‖ξ‖) ^ N := Real.rpow_pos_of_pos hpos N
  rw [Real.rpow_neg hpos.le, ← div_eq_mul_inv, le_div_iff₀ hNpos]
  calc ‖angFT φ ξ‖ * (1 + ‖ξ‖) ^ N ≤ ‖angFT φ ξ‖ * (1 + ‖ξ‖) ^ (⌈N⌉₊ : ℕ) := by gcongr
    _ = (1 + ‖ξ‖) ^ (⌈N⌉₊ : ℕ) * ‖angFT φ ξ‖ := mul_comm _ _
    _ ≤ C := hC ξ

/-- A complex taper: smooth and compactly supported. -/
structure IsCTaper (g : V → ℂ) : Prop where
  smooth : ContDiff ℝ ∞ g
  compact : HasCompactSupport g

/-- A (real) taper `χ ∈ C_c^∞`. -/
structure IsTaper (χ : V → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ χ
  compact : HasCompactSupport χ

/-- The complexification `x ↦ (χ x : ℂ)` of a real function. -/
def cplx (χ : V → ℝ) : V → ℂ := fun x => (χ x : ℂ)

theorem IsTaper.cplx {χ : V → ℝ} (hχ : IsTaper χ) : IsCTaper (cplx χ) where
  smooth := ofRealCLM.contDiff.comp hχ.smooth
  compact := hχ.compact.comp_left Complex.ofReal_zero

/-- A complex taper as a Schwartz function. -/
def IsCTaper.toSchwartz {g : V → ℂ} (hg : IsCTaper g) : SchwartzMap V ℂ :=
  hg.compact.toSchwartzMap hg.smooth

@[simp] theorem IsCTaper.toSchwartz_apply {g : V → ℂ} (hg : IsCTaper g) (x : V) :
    hg.toSchwartz x = g x := rfl

theorem IsCTaper.coe_toSchwartz {g : V → ℂ} (hg : IsCTaper g) : (hg.toSchwartz : V → ℂ) = g := rfl

/-- **Rapid decay of the Fourier transform of a taper**: for every `N`,
`|𝓕g(ξ)| ≤ C_N (1+|ξ|)^{-N}`. -/
theorem IsCTaper.decay {g : V → ℂ} (hg : IsCTaper g) (N : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ ξ : V, ‖angFT g ξ‖ ≤ C * (1 + ‖ξ‖) ^ (-N) := by
  simpa [hg.coe_toSchwartz] using angFT_schwartz_decay_rpow hg.toSchwartz N

/-- Modulation by `e^{-i⟨k,x⟩}`. -/
def modul (k : V) (g : V → ℂ) : V → ℂ := fun x => Complex.exp (-(((⟪x, k⟫ : ℝ) : ℂ) * I)) * g x

theorem IsCTaper.modul {g : V → ℂ} (hg : IsCTaper g) (k : V) : IsCTaper (modul k g) where
  smooth := by
    unfold Taper.modul
    apply ContDiff.mul _ hg.smooth
    apply Complex.contDiff_exp.comp
    apply ContDiff.neg
    apply ContDiff.mul _ contDiff_const
    exact ofRealCLM.contDiff.comp ((contDiff_id.inner ℝ contDiff_const))
  compact := hg.compact.mul_left

/-- **Modulation shifts the Fourier transform**: `𝓕(g e^{-i⟨k,·⟩})(ξ) = 𝓕g(ξ - k)`. -/
theorem angFT_modul (g : V → ℂ) (k ξ : V) : angFT (modul k g) ξ = angFT g (ξ - k) := by
  unfold angFT Taper.modul
  congr 1; ext x
  rw [← mul_assoc, ← Complex.exp_add, inner_sub_right]
  congr 2
  push_cast; ring


/-- **Plancherel, angular form**: `∫ conj(𝓕f) 𝓕g = (2π)^d ∫ conj f g`. -/
theorem angFT_plancherel (f g : SchwartzMap V ℂ) :
    ∫ ξ, (starRingEnd ℂ) (angFT f ξ) * angFT g ξ =
      ((2 * Real.pi) ^ Module.finrank ℝ V : ℝ) * ∫ x, (starRingEnd ℂ) (f x) * g x := by
  have h := SchwartzMap.integral_inner_fourierInv_fourierInv f g
  simp only [RCLike.inner_apply] at h
  have h' : ∫ ξ, (starRingEnd ℂ) ((𝓕⁻ f) ξ) * (𝓕⁻ g) ξ = ∫ x, (starRingEnd ℂ) (f x) * g x := by
    simpa only [mul_comm] using h
  have hc := Measure.integral_comp_smul (μ := (volume : Measure V))
    (fun y => (starRingEnd ℂ) ((𝓕⁻ f) y) * (𝓕⁻ g) y) ((2 * Real.pi)⁻¹)
  simp only [angFT_schwartz]
  rw [hc, h']
  rw [inv_pow, inv_inv, abs_of_pos (by positivity), Complex.real_smul]


/-- `ĉ(m) = ∫ χ(x)² e^{-i⟨m,x⟩} dx`. -/
def chat (χ : V → ℝ) (m : V) : ℂ := ∫ x, ((χ x ^ 2 : ℝ) : ℂ) * Complex.exp (-(((⟪x, m⟫ : ℝ) : ℂ) * I))

theorem conj_exp_inner_I (x k : V) :
    (starRingEnd ℂ) (Complex.exp (-(((⟪x, k⟫ : ℝ) : ℂ) * I))) = Complex.exp (((⟪x, k⟫ : ℝ) : ℂ) * I) := by
  rw [← Complex.exp_conj]; congr 1; simp [Complex.conj_ofReal]

/-- **Parseval for tapered exponentials** (`sec:tv-taper`): with `q_k = 𝓕(χ e^{-i⟨k,·⟩}) = 𝓕χ(· - k)`,
`∫ conj(q_k) q_l dω = (2π)^d ĉ(l - k)`. -/
theorem integral_conj_q_mul_q {χ : V → ℝ} (hχ : IsTaper χ) (k l : V) :
    ∫ ξ, (starRingEnd ℂ) (angFT (cplx χ) (ξ - k)) * angFT (cplx χ) (ξ - l) =
      ((2 * Real.pi) ^ Module.finrank ℝ V : ℝ) * chat χ (l - k) := by
  have hk := hχ.cplx.modul k
  have hl := hχ.cplx.modul l
  have h := angFT_plancherel hk.toSchwartz hl.toSchwartz
  simp only [IsCTaper.coe_toSchwartz, angFT_modul] at h
  rw [h]
  congr 1
  unfold chat
  congr 1; ext x
  simp only [Taper.modul, cplx, map_mul, conj_exp_inner_I,
    Complex.conj_ofReal]
  have : Complex.exp (((⟪x, k⟫ : ℝ) : ℂ) * I) * Complex.exp (-(((⟪x, l⟫ : ℝ) : ℂ) * I)) =
      Complex.exp (-(((⟪x, l - k⟫ : ℝ) : ℂ) * I)) := by
    rw [← Complex.exp_add, inner_sub_right]; congr 1; push_cast; ring
  rw [← this]; push_cast; ring

/-- The Fourier transform of a taper is continuous. -/
theorem IsCTaper.continuous_angFT {g : V → ℂ} (hg : IsCTaper g) : Continuous (angFT g) := by
  have : angFT g = fun ξ => (𝓕⁻ hg.toSchwartz) ((2 * Real.pi)⁻¹ • ξ) := by
    ext ξ; rw [← angFT_schwartz, hg.coe_toSchwartz]
  rw [this]
  exact (SchwartzMap.continuous _).comp (continuous_const_smul _)

/-- **Fourier injectivity for tapers**: a nonzero taper has a Fourier transform that is not
identically zero. -/
theorem IsCTaper.exists_angFT_ne_zero {g : V → ℂ} (hg : IsCTaper g) (hne : ∃ x, g x ≠ 0) :
    ∃ ζ, angFT g ζ ≠ 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨x, hx⟩ := hne
  have h0 : 𝓕⁻ hg.toSchwartz = 0 := by
    ext y
    have := hcon ((2 * Real.pi) • y)
    rw [← hg.coe_toSchwartz, angFT_schwartz, smul_smul, inv_mul_cancel₀ (by positivity),
      one_smul] at this
    simpa using this
  have h1 : hg.toSchwartz = 0 := by
    rw [← FourierTransform.fourier_fourierInv_eq (F := SchwartzMap V ℂ) hg.toSchwartz, h0]
    simp
  apply hx
  rw [← hg.toSchwartz_apply, h1]; rfl

/-- A nonzero taper has `|𝓕g| ≥ c > 0` on some ball. -/
theorem IsCTaper.exists_ball_angFT_ge {g : V → ℂ} (hg : IsCTaper g) (hne : ∃ x, g x ≠ 0) :
    ∃ ζ₀ : V, ∃ r > 0, ∃ c > 0, ∀ ζ ∈ Metric.ball ζ₀ r, c ≤ ‖angFT g ζ‖ := by
  obtain ⟨ζ₀, hζ⟩ := hg.exists_angFT_ne_zero hne
  have hpos : 0 < ‖angFT g ζ₀‖ := norm_pos_iff.2 hζ
  have hc : ContinuousAt (fun ζ => ‖angFT g ζ‖) ζ₀ := (hg.continuous_angFT.norm).continuousAt
  have hev : ∀ᶠ ζ in nhds ζ₀, ‖angFT g ζ₀‖ / 2 < ‖angFT g ζ‖ :=
    continuousAt_const.eventually_lt hc (by linarith)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  exact ⟨ζ₀, r, hr, ‖angFT g ζ₀‖ / 2, by positivity, fun ζ hζ => (hball ζ hζ).le⟩

/-- **Existence of tapers**: for every point `c` and radius `r > 0` there is a taper
`0 ≤ χ ≤ 1` supported in the open ball `B(c,r)` (closed support included), equal to `1` at `c`,
with `∫ χ > 0`. -/
theorem exists_taper (c : V) {r : ℝ} (hr : 0 < r) :
    ∃ χ : V → ℝ, IsTaper χ ∧ tsupport χ ⊆ Metric.ball c r ∧ (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧
      χ c = 1 ∧ 0 < ∫ x, χ x := by
  let b : ContDiffBump c := ⟨r / 4, r / 2, by positivity, by linarith⟩
  refine ⟨b, ⟨b.contDiff, b.hasCompactSupport⟩, ?_, fun x => ⟨b.nonneg, b.le_one⟩,
    b.one_of_mem_closedBall (Metric.mem_closedBall_self (by positivity)), b.integral_pos⟩
  rw [b.tsupport_eq]
  exact Metric.closedBall_subset_ball (by show r / 2 < r; linarith)

end GaussianLean.Taper
