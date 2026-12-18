import GaussianLean.Poisson.Euclidean
import GaussianLean.Tapers.Decay

/-!
# Poisson summation in `ℝ^d` III: scaled lattices, grids, tapers (route 4 library)

Angular convention `𝓕g(ξ) = angFT g ξ = ∫ g(x) e^{i⟨x,ξ⟩} dx`; `ĝ(ξ) = 𝓕g(-ξ) = ∫ g e^{-i⟨ξ,x⟩}`.

* `angFT_scale_mod`: `𝓕[g(h·) e^{-i⟨ω,h·⟩}](ξ) = h^{-d} 𝓕g(ξ/h - ω)`.
* Stability of `Decay` under dilation, translation, bounded multipliers (`Decay.comp_smul`, `Decay.comp_add`,
  `Decay.mul_bdd`); a taper and its transform decay with every exponent (`IsCTaper.decay_self`, `IsCTaper.decay_FT`).
* **Grid Poisson** (`hasSum_poisson_grid`): for the grid `hℤ^d`,
  `h^d ∑_{m} g(hm) e^{-i⟨ω,hm⟩} = ∑_{q∈ℤ^d} 𝓕g(-ω - (2π/h)q) = ∑_q ĝ(ω + 2πq/h)`.
* **Dual-lattice Poisson** (`hasSum_poisson_dual`): for the lattice `Λ = (2π/L)ℤ^d`,
  `∑_{n} 𝓕g(-(2π/L)n) e^{i⟨(2π/L)n, y⟩} = L^d ∑_{p∈ℤ^d} g(y + Lp)`, i.e. `∑_{m∈Λ} ĝ(m) e^{i⟨m,y⟩} = L^d (periodized g)(y)`.
-/

noncomputable section
set_option linter.unusedSectionVars false
namespace GaussianLean.Poisson
open MeasureTheory Complex Set GaussianLean.Taper
open scoped Real RealInnerProductSpace
set_option autoImplicit false

section General
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- **Dilation and modulation**: `𝓕[g(h·) e^{-i⟨ω,h·⟩}](ξ) = h^{-d} 𝓕g(h⁻¹ξ - ω)`. -/
theorem angFT_scale_mod (g : V → ℂ) {h : ℝ} (hh : 0 < h) (ω ξ : V) :
    angFT (fun y => g (h • y) * Complex.exp (-(((⟪ω, h • y⟫ : ℝ) : ℂ) * I))) ξ =
      (((h ^ Module.finrank ℝ V)⁻¹ : ℝ) : ℂ) * angFT g (h⁻¹ • ξ - ω) := by
  set φ : V → ℂ := fun z => Complex.exp (((⟪z, h⁻¹ • ξ - ω⟫ : ℝ) : ℂ) * I) * g z
  have hc := Measure.integral_comp_smul (μ := (volume : Measure V)) φ h
  have hpt : ∀ y : V, φ (h • y) = Complex.exp (((⟪y, ξ⟫ : ℝ) : ℂ) * I) *
      (g (h • y) * Complex.exp (-(((⟪ω, h • y⟫ : ℝ) : ℂ) * I))) := by
    intro y
    simp only [φ]
    rw [mul_comm (g _), ← mul_assoc, ← Complex.exp_add]
    congr 2
    rw [inner_sub_right, inner_smul_left, inner_smul_right, real_inner_comm ω (h • y)]
    simp only [RCLike.conj_to_real]
    rw [← mul_assoc, mul_inv_cancel₀ hh.ne', one_mul]
    push_cast; ring
  unfold angFT
  simp_rw [← hpt]
  rw [hc]
  rw [abs_of_pos (by positivity), Complex.real_smul]

end General

/-! ### Decay is stable under dilation, translation and bounded multipliers -/

section DecayLemmas
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem Decay.comp_smul {G : V → ℂ} {N : ℝ} (hG : Decay G N) (hN : 0 ≤ N) {h : ℝ} (hh : 0 < h) :
    Decay (fun x => G (h • x)) N := by
  obtain ⟨C, hC0, hC⟩ := hG
  set a := min 1 h
  have ha : 0 < a := lt_min one_pos hh
  refine ⟨C * a ^ (-N), by positivity, fun x => ?_⟩
  refine (hC _).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hC0
  have hx := one_add_norm_pos' x
  have h1 : a * (1 + ‖x‖) ≤ 1 + ‖h • x‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hh]
    have : a ≤ 1 := min_le_left _ _
    have : a ≤ h := min_le_right _ _
    nlinarith [norm_nonneg x]
  calc (1 + ‖h • x‖) ^ (-N) ≤ (a * (1 + ‖x‖)) ^ (-N) :=
        decay_rpow_mono (by positivity) h1 hN
    _ = a ^ (-N) * (1 + ‖x‖) ^ (-N) := Real.mul_rpow ha.le hx.le

theorem Decay.comp_add {G : V → ℂ} {N : ℝ} (hG : Decay G N) (hN : 0 ≤ N) (a : V) :
    Decay (fun x => G (x + a)) N := by
  obtain ⟨C, hC0, hC⟩ := hG
  refine ⟨C * (1 + ‖a‖) ^ N, by positivity, fun x => ?_⟩
  refine (hC _).trans ?_
  rw [mul_assoc, add_comm x a]
  exact mul_le_mul_of_nonneg_left (shift_bound a x hN) hC0

theorem Decay.mul_bdd {G : V → ℂ} {N : ℝ} (hG : Decay G N) {u : V → ℂ} {B : ℝ} (hB : 0 ≤ B)
    (hu : ∀ x, ‖u x‖ ≤ B) : Decay (fun x => G x * u x) N := by
  obtain ⟨C, hC0, hC⟩ := hG
  refine ⟨C * B, by positivity, fun x => ?_⟩
  rw [norm_mul]
  have := Real.rpow_pos_of_pos (one_add_norm_pos' x) (-N)
  calc ‖G x‖ * ‖u x‖ ≤ (C * (1 + ‖x‖) ^ (-N)) * B :=
        mul_le_mul (hC x) (hu x) (norm_nonneg _) (by positivity)
    _ = C * B * (1 + ‖x‖) ^ (-N) := by ring

theorem Decay.const_mul {G : V → ℂ} {N : ℝ} (hG : Decay G N) (c : ℂ) : Decay (fun x => c * G x) N := by
  have := hG.mul_bdd (u := fun _ => c) (norm_nonneg c) (fun _ => le_rfl)
  simpa [mul_comm] using this

theorem Decay.mono {G : V → ℂ} {N N' : ℝ} (hG : Decay G N) (hN : N' ≤ N) : Decay G N' := by
  obtain ⟨C, hC0, hC⟩ := hG
  refine ⟨C, hC0, fun x => (hC x).trans ?_⟩
  refine mul_le_mul_of_nonneg_left ?_ hC0
  exact Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg x]) (by linarith)

/-- A continuous compactly supported function decays with every exponent `N ≥ 0`. -/
theorem decay_of_compact {g : V → ℂ} (hc : Continuous g) (hs : HasCompactSupport g) {N : ℝ} (hN : 0 ≤ N) :
    Decay g N := by
  obtain ⟨B, hB⟩ := hc.bounded_above_of_compact_support hs
  obtain ⟨R, hR⟩ := hs.isCompact.isBounded.exists_norm_le
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  set R' := max R 0
  refine ⟨B * (1 + R') ^ N, by positivity, fun x => ?_⟩
  by_cases hx : x ∈ tsupport g
  · have hxR : ‖x‖ ≤ R' := (hR x hx).trans (le_max_left _ _)
    have hp := one_add_norm_pos' x
    have h1 : (1 + R') ^ N * (1 + ‖x‖) ^ (-N) ≥ 1 := by
      rw [Real.rpow_neg hp.le, ← div_eq_mul_inv, ge_iff_le, one_le_div (Real.rpow_pos_of_pos hp N)]
      exact Real.rpow_le_rpow hp.le (by linarith) hN
    calc ‖g x‖ ≤ B := hB x
      _ ≤ B * ((1 + R') ^ N * (1 + ‖x‖) ^ (-N)) := le_mul_of_one_le_right hB0 h1
      _ = B * (1 + R') ^ N * (1 + ‖x‖) ^ (-N) := by ring
  · rw [image_eq_zero_of_notMem_tsupport hx, norm_zero]
    have := Real.rpow_pos_of_pos (one_add_norm_pos' x) (-N)
    positivity

end DecayLemmas

section Tapers
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

theorem _root_.GaussianLean.Taper.IsCTaper.decay_self {g : V → ℂ} (hg : IsCTaper g) {N : ℝ} (hN : 0 ≤ N) : Decay g N :=
  decay_of_compact hg.smooth.continuous hg.compact hN

theorem _root_.GaussianLean.Taper.IsCTaper.decay_FT {g : V → ℂ} (hg : IsCTaper g) (N : ℝ) : Decay (angFT g) N :=
  hg.decay N

end Tapers

/-! ### Grids and dual lattices on `EuclideanSpace ℝ ι` -/

variable {ι : Type*} [Fintype ι]

lemma finrank_euclid : Module.finrank ℝ (EuclideanSpace ℝ ι) = Fintype.card ι := finrank_euclideanSpace

/-- **Poisson summation on the grid `hℤ^d`** (angular convention). If `g` is continuous and `g`, `𝓕g` decay with an
exponent `N > d`, then for `h > 0` and every frequency `ω`,
`h^d ∑_{m∈ℤ^d} g(hm) e^{-i⟨ω,hm⟩} = ∑_{q∈ℤ^d} 𝓕g(-(2π/h)q - ω)`, i.e. `∑_q ĝ(ω + 2πq/h)` with `ĝ(ξ) = 𝓕g(-ξ)`. -/
theorem hasSum_poisson_grid {g : EuclideanSpace ℝ ι → ℂ} (hc : Continuous g) {N : ℝ}
    (hN : (Fintype.card ι : ℝ) < N) (hg : Decay g N) (hF : Decay (angFT g) N) {h : ℝ} (hh : 0 < h)
    (ω : EuclideanSpace ℝ ι) :
    HasSum (fun q : ι → ℤ => angFT g (-((2 * π / h) • zE q) - ω))
      ((h ^ Fintype.card ι : ℝ) * ∑' m : ι → ℤ, g (h • zE m) *
        Complex.exp (-(((⟪ω, h • zE m⟫ : ℝ) : ℂ) * I))) := by
  have hN0 : 0 ≤ N := le_trans (Nat.cast_nonneg _) hN.le
  set G : EuclideanSpace ℝ ι → ℂ := fun y => g (h • y) * Complex.exp (-(((⟪ω, h • y⟫ : ℝ) : ℂ) * I))
  have hGc : Continuous G := by
    simp only [G]
    have : Continuous fun y : EuclideanSpace ℝ ι => ⟪ω, h • y⟫ :=
      continuous_const.inner (continuous_const_smul h)
    fun_prop
  have hGd : Decay G N := by
    refine (hg.comp_smul hN0 hh).mul_bdd zero_le_one fun x => ?_
    rw [Complex.norm_exp]; simp
  have hFT : angFT G = fun ξ => (((h ^ Fintype.card ι)⁻¹ : ℝ) : ℂ) * angFT g (h⁻¹ • ξ - ω) := by
    funext ξ; rw [angFT_scale_mod g hh ω ξ, finrank_euclid]
  have hFd : Decay (angFT G) N := by
    rw [hFT]
    refine Decay.const_mul ?_ _
    have := (hF.comp_add hN0 (-ω)).comp_smul hN0 (inv_pos.2 hh)
    simpa [sub_eq_add_neg] using this
  have hP := hasSum_poisson_euclid hGc hN hGd hFd 0
  simp only [zero_add, inner_zero_right, Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero,
    mul_one] at hP
  rw [hFT] at hP
  have hP2 := hP.mul_left ((h ^ Fintype.card ι : ℝ) : ℂ)
  have hh' : ((h ^ Fintype.card ι : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (pow_pos hh _).ne'
  convert hP2 using 1
  funext q
  simp only
  rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ (pow_pos hh _).ne', Complex.ofReal_one, one_mul]
  congr 1
  rw [show (2 * π / h) = h⁻¹ * (2 * π) by ring, ← smul_smul]
  simp only [neg_smul, smul_neg]

/-- **Poisson summation for the dual lattice `(2π/L)ℤ^d`** (angular convention). If `g` is continuous and `g`, `𝓕g`
decay with an exponent `N > d`, then for `L > 0` and every `y`,
`∑_{n∈ℤ^d} 𝓕g(-(2π/L)n) e^{i⟨(2π/L)n, y⟩} = L^d ∑_{p∈ℤ^d} g(y + Lp)`. -/
theorem hasSum_poisson_dual {g : EuclideanSpace ℝ ι → ℂ} (hc : Continuous g) {N : ℝ}
    (hN : (Fintype.card ι : ℝ) < N) (hg : Decay g N) (hF : Decay (angFT g) N) {L : ℝ} (hL : 0 < L)
    (y : EuclideanSpace ℝ ι) :
    HasSum (fun n : ι → ℤ => angFT g (-((2 * π / L) • zE n)) *
        Complex.exp ((((⟪(2 * π / L) • zE n, y⟫ : ℝ)) : ℂ) * I))
      ((L ^ Fintype.card ι : ℝ) * ∑' p : ι → ℤ, g (y + L • zE p)) := by
  have hN0 : 0 ≤ N := le_trans (Nat.cast_nonneg _) hN.le
  set G : EuclideanSpace ℝ ι → ℂ := fun x => g (L • x) * Complex.exp (-(((⟪(0 : EuclideanSpace ℝ ι), L • x⟫ : ℝ) : ℂ) * I))
  have hG : ∀ x, G x = g (L • x) := by intro x; simp [G]
  have hGc : Continuous G := by
    have : G = fun x => g (L • x) := funext hG
    rw [this]; exact hc.comp (continuous_const_smul L)
  have hGd : Decay G N := by
    have : G = fun x => g (L • x) := funext hG
    rw [this]; exact hg.comp_smul hN0 hL
  have hFT : angFT G = fun ξ => (((L ^ Fintype.card ι)⁻¹ : ℝ) : ℂ) * angFT g (L⁻¹ • ξ) := by
    funext ξ; rw [angFT_scale_mod g hL 0 ξ, finrank_euclid, sub_zero]
  have hFd : Decay (angFT G) N := by
    rw [hFT]; exact (hF.comp_smul hN0 (inv_pos.2 hL)).const_mul _
  have hP := hasSum_poisson_euclid hGc hN hGd hFd (L⁻¹ • y)
  rw [hFT] at hP
  have hP2 := hP.mul_left ((L ^ Fintype.card ι : ℝ) : ℂ)
  convert hP2 using 1
  · funext n
    rw [← mul_assoc, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ (pow_pos hL _).ne',
      Complex.ofReal_one, one_mul]
    congr 2
    · rw [show (2 * π / L) = L⁻¹ * (2 * π) by ring, ← smul_smul]
      simp only [neg_smul, smul_neg]
    · rw [inner_smul_left, inner_smul_right]
      simp only [RCLike.conj_to_real]
      push_cast
      field_simp
  · congr 2
    funext p
    rw [hG, smul_add, smul_smul, mul_inv_cancel₀ hL.ne', one_smul]

end GaussianLean.Poisson
