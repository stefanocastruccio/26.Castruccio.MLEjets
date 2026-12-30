import GaussianLean.Tapers.NoiseComponents
import GaussianLean.Matrices.SchurOpNorm
import GaussianLean.Matrices.RealComplexCovariance

/-!
# `lem:nlsparse`(a): the noise matrices (route 3)

With `g_k = χ e^{-i⟨k,·⟩}`, `k ∈ Λ = (2π/L)ℤ^d`, the noise coefficients `a(g)` an abstract linear map with
`(W4)` `‖a(g)‖² ≤ κ‖g‖₂²`, and `f₀(k) ≥ f_min` on `±𝒦_R`, the normalised noise matrices
`N_{kl} = ⟨a(g_k)/f₀(k)^{1/2}, a(g_l)/f₀(l)^{1/2}⟩`, `N'_{kl} = ⟨a(g_k)/f₀(k)^{1/2}, a(g_{-l})/f₀(l)^{1/2}⟩`
satisfy `‖N‖, ‖N'‖ ≤ ε²` and `‖N(N,N')‖ ≤ 2ε²` with `ε² = L^d B² κ / f_min` (`nlsparse_noise`): the displayed
orthogonality bound of the proof (`tv_noise`, via `taper_laurent`) gives `‖∑_k c_k a(g_{±k})/f₀(k)^{1/2}‖ ≤ ε|c|`,
and the Gram bound `l2_opNorm_gram_le` gives the two matrices; `far_real` the real block. With `κ = C/n`,
`f_min ≥ c(1+K)^{-2β₀}`, `K = N_n/M_n`, `tv_noise_power_n` gives `ε² ≤ C M_n^{-2β₀}`, the `ε'_n` of the paper
(`nlsparse_noise_rate`).
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace GaussianLean.Taper

open MeasureTheory
open scoped InnerProductSpace Matrix.Norms.L2Operator

variable {d : ℕ}

/-- Coefficient-vector form of `tv_noise` on a finite index set, indexed by its subtype. -/
lemma tv_noise_subtype (a : Fin d → ℝ) {L : ℝ} (hL : 0 < L) {K1 : Set (EuclideanSpace ℝ (Fin d))}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A : (EuclideanSpace ℝ (Fin d) → ℂ) →ₗ[ℂ] H) {κ : ℝ} (hκ : 0 ≤ κ)
    (hW4 : ∀ g : EuclideanSpace ℝ (Fin d) → ℂ, MemLp g 2 → Function.support g ⊆ K1 →
      ‖A g‖ ^ 2 ≤ κ * ∫ x, ‖g x‖ ^ 2)
    {χ : EuclideanSpace ℝ (Fin d) → ℝ} (hc : Continuous χ) {B : ℝ} (hB : ∀ x, |χ x| ≤ B)
    (hQ : Function.support χ ⊆ cube a L) (hK : Function.support χ ⊆ K1)
    (T : Finset (Fin d → ℤ)) (pn : (Fin d → ℤ) → ℝ) {fmin : ℝ} (hfmin : 0 < fmin)
    (hlow : ∀ k ∈ T, fmin ≤ pn k ^ 2) (c : (Fin d → ℤ) → ℂ) :
    ‖∑ k ∈ T, c k • (((1 / pn k : ℝ) : ℂ) • A (fun x => (χ x : ℂ) * emi (lat L k) x))‖ ≤
      Real.sqrt (L ^ d * B ^ 2 * κ / fmin) * Real.sqrt (∑ k ∈ T, ‖c k‖ ^ 2) := by
  have h := tv_noise a hL A hκ hW4 hc hB hQ hK T pn (fun _ => fmin) one_pos hfmin
    (fun k hk => by simpa using hlow k hk) (fun _ _ => le_rfl) 1 c
  rw [← Real.sqrt_mul (by
      have := Real.sqrt_nonneg (∑ k ∈ T, ‖c k‖ ^ 2)
      have hB0 : 0 ≤ B ^ 2 := sq_nonneg B
      have : 0 ≤ L ^ d := pow_nonneg hL.le d
      positivity)]
  refine Real.le_sqrt_of_sq_le ?_
  calc _ ≤ _ := h
    _ = _ := by ring

/-- **`lem:nlsparse`(a), noise matrices.** -/
theorem nlsparse_noise (a : Fin d → ℝ) {L : ℝ} (hL : 0 < L) {K1 : Set (EuclideanSpace ℝ (Fin d))}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A : (EuclideanSpace ℝ (Fin d) → ℂ) →ₗ[ℂ] H) {κ : ℝ} (hκ : 0 ≤ κ)
    (hW4 : ∀ g : EuclideanSpace ℝ (Fin d) → ℂ, MemLp g 2 → Function.support g ⊆ K1 →
      ‖A g‖ ^ 2 ≤ κ * ∫ x, ‖g x‖ ^ 2)
    {χ : EuclideanSpace ℝ (Fin d) → ℝ} (hc : Continuous χ) {B : ℝ} (hB : ∀ x, |χ x| ≤ B)
    (hQ : Function.support χ ⊆ cube a L) (hK : Function.support χ ⊆ K1)
    (S : Finset (Fin d → ℤ)) (f : EuclideanSpace ℝ (Fin d) → ℝ) {fmin : ℝ} (hfmin : 0 < fmin)
    (hfm : ∀ k ∈ S, fmin ≤ f (lat L k)) :
    let w : S → H := fun k =>
      ((1 / Real.sqrt (f (lat L k)) : ℝ) : ℂ) • A (fun x => (χ x : ℂ) * emi (lat L k) x)
    let w' : S → H := fun k =>
      ((1 / Real.sqrt (f (lat L k)) : ℝ) : ℂ) • A (fun x => (χ x : ℂ) * emi (lat L (-(k : Fin d → ℤ))) x)
    ‖(Matrix.of fun k l => ⟪w k, w l⟫_ℂ : Matrix S S ℂ)‖ ≤ L ^ d * B ^ 2 * κ / fmin ∧
      ‖(Matrix.of fun k l => ⟪w k, w' l⟫_ℂ : Matrix S S ℂ)‖ ≤ L ^ d * B ^ 2 * κ / fmin ∧
      ‖GaussianLean.realCov (Matrix.of fun k l => ⟪w k, w l⟫_ℂ : Matrix S S ℂ)
          (Matrix.of fun k l => ⟪w k, w' l⟫_ℂ)‖ ≤ 2 * (L ^ d * B ^ 2 * κ / fmin) := by
  intro w w'
  set ε := Real.sqrt (L ^ d * B ^ 2 * κ / fmin) with hεdef
  have hε : 0 ≤ ε := Real.sqrt_nonneg _
  have hεε : ε * ε = L ^ d * B ^ 2 * κ / fmin :=
    Real.mul_self_sqrt (by have : 0 ≤ L ^ d := pow_nonneg hL.le d; positivity)
  -- extension of a coefficient vector on `S` by zero
  have hnorm : ∀ c : S → ℂ, Real.sqrt (∑ k ∈ S, ‖(fun k => if h : k ∈ S then c ⟨k, h⟩ else 0) k‖ ^ 2) =
      ‖(WithLp.toLp 2 c : EuclideanSpace ℂ S)‖ := by
    intro c
    rw [EuclideanSpace.norm_eq, ← Finset.sum_coe_sort S]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    simp
  have hpos : ∀ k ∈ S, fmin ≤ Real.sqrt (f (lat L k)) ^ 2 := fun k hk => by
    rw [Real.sq_sqrt (hfmin.le.trans (hfm k hk))]; exact hfm k hk
  have hw : ∀ c : S → ℂ, ‖∑ k, c k • w k‖ ≤ ε * ‖(WithLp.toLp 2 c : EuclideanSpace ℂ S)‖ := by
    intro c
    set c' : (Fin d → ℤ) → ℂ := fun k => if h : k ∈ S then c ⟨k, h⟩ else 0
    have := tv_noise_subtype a hL A hκ hW4 hc hB hQ hK S (fun k => Real.sqrt (f (lat L k))) hfmin hpos c'
    rw [hnorm c] at this
    refine le_trans (le_of_eq ?_) this
    rw [← Finset.sum_coe_sort S]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [c', w]
  have hw' : ∀ c : S → ℂ, ‖∑ k, c k • w' k‖ ≤ ε * ‖(WithLp.toLp 2 c : EuclideanSpace ℂ S)‖ := by
    intro c
    set c' : (Fin d → ℤ) → ℂ := fun k => if h : k ∈ S then c ⟨k, h⟩ else 0
    have hinj : Set.InjOn (fun k : Fin d → ℤ => -k) S := fun x _ y _ h => neg_injective h
    have hpos' : ∀ k ∈ S.image (fun k => -k), fmin ≤ Real.sqrt (f (lat L (-k))) ^ 2 := by
      intro k hk
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk
      simpa using hpos j hj
    have := tv_noise_subtype a hL A hκ hW4 hc hB hQ hK (S.image fun k => -k)
      (fun k => Real.sqrt (f (lat L (-k)))) hfmin hpos' (fun k => c' (-k))
    rw [Finset.sum_image hinj, Finset.sum_image hinj] at this
    simp only [neg_neg] at this
    rw [hnorm c] at this
    refine le_trans (le_of_eq ?_) this
    rw [← Finset.sum_coe_sort S]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [c', w']
  have h1 := GaussianLean.l2_opNorm_gram_le w w hε hε hw hw
  have h2 := GaussianLean.l2_opNorm_gram_le w w' hε hε hw hw'
  rw [hεε] at h1 h2
  refine ⟨h1, h2, ?_⟩
  have := (GaussianLean.far_real (Matrix.of fun k l => ⟪w k, w l⟫_ℂ : Matrix S S ℂ)
    (Matrix.of fun k l => ⟪w k, w' l⟫_ℂ)).2.2
  linarith

/-- **`lem:nlsparse`(a), noise rate `ε'_n = CM_n^{-2β₀}`**: with `κ = C₁/n` in `(W4)`, `f₀ ≥ c₀(1+|ω|)^{-2β₀}`
and the frequencies in the ball `|k| ≤ K = M_n^{-1}n^{1/(2β₀)}` (`K ≥ 1`), the noise matrices of `nlsparse_noise`
are bounded by `ε'_n = L^dB²C₁2^{2β₀}c₀^{-1} M_n^{-2β₀}` (`f_min = c₀(1+K)^{-2β₀}`, `tv_noise_power_n`). -/
theorem nlsparse_noise_rate (a : Fin d → ℝ) {L : ℝ} (hL : 0 < L) {K1 : Set (EuclideanSpace ℝ (Fin d))}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A : (EuclideanSpace ℝ (Fin d) → ℂ) →ₗ[ℂ] H) {C₁ n β₀ Mn c₀ : ℝ} (hC₁ : 0 ≤ C₁) (hn : 0 < n)
    (hβ₀ : 0 < β₀) (hMn : 0 < Mn) (hc₀ : 0 < c₀)
    (hW4 : ∀ g : EuclideanSpace ℝ (Fin d) → ℂ, MemLp g 2 → Function.support g ⊆ K1 →
      ‖A g‖ ^ 2 ≤ C₁ / n * ∫ x, ‖g x‖ ^ 2)
    {χ : EuclideanSpace ℝ (Fin d) → ℝ} (hc : Continuous χ) {B : ℝ} (hB : ∀ x, |χ x| ≤ B)
    (hQ : Function.support χ ⊆ cube a L) (hK : Function.support χ ⊆ K1)
    (S : Finset (Fin d → ℤ)) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (hf : ∀ ω, c₀ * (1 + ‖ω‖) ^ (-(2 * β₀)) ≤ f ω) (hK1 : 1 ≤ Mn⁻¹ * n ^ (1 / (2 * β₀)))
    (hS : ∀ k ∈ S, ‖lat L k‖ ≤ Mn⁻¹ * n ^ (1 / (2 * β₀))) :
    let ε' := L ^ d * B ^ 2 * C₁ * 2 ^ (2 * β₀) / c₀ * Mn ^ (-(2 * β₀))
    let w : S → H := fun k =>
      ((1 / Real.sqrt (f (lat L k)) : ℝ) : ℂ) • A (fun x => (χ x : ℂ) * emi (lat L k) x)
    let w' : S → H := fun k =>
      ((1 / Real.sqrt (f (lat L k)) : ℝ) : ℂ) • A (fun x => (χ x : ℂ) * emi (lat L (-(k : Fin d → ℤ))) x)
    ‖(Matrix.of fun k l => ⟪w k, w l⟫_ℂ : Matrix S S ℂ)‖ ≤ ε' ∧
      ‖(Matrix.of fun k l => ⟪w k, w' l⟫_ℂ : Matrix S S ℂ)‖ ≤ ε' ∧
      ‖GaussianLean.realCov (Matrix.of fun k l => ⟪w k, w l⟫_ℂ : Matrix S S ℂ)
          (Matrix.of fun k l => ⟪w k, w' l⟫_ℂ)‖ ≤ 2 * ε' := by
  intro ε' w w'
  set K' := Mn⁻¹ * n ^ (1 / (2 * β₀))
  have hK'1 : 0 < 1 + K' := by linarith
  set fmin := c₀ * (1 + K') ^ (-(2 * β₀))
  have hfmin : 0 < fmin := by positivity
  have hfm : ∀ k ∈ S, fmin ≤ f (lat L k) := fun k hk =>
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith [hS k hk])
      (by linarith)) hc₀.le).trans (hf _)
  have hκ : 0 ≤ C₁ / n := by positivity
  obtain ⟨h1, h2, h3⟩ := nlsparse_noise a hL A hκ hW4 hc hB hQ hK S f hfmin hfm
  have hX : L ^ d * B ^ 2 * (C₁ / n) / fmin ≤ ε' := by
    have hpow := tv_noise_power_n hβ₀ hMn hn hC₁ hK1
    have e : L ^ d * B ^ 2 * (C₁ / n) / fmin =
        L ^ d * B ^ 2 / c₀ * (C₁ / n * (1 + K') ^ (2 * β₀)) := by
      simp only [fmin]
      rw [Real.rpow_neg hK'1.le]
      field_simp
    rw [e]
    calc L ^ d * B ^ 2 / c₀ * (C₁ / n * (1 + K') ^ (2 * β₀))
        ≤ L ^ d * B ^ 2 / c₀ * (C₁ * 2 ^ (2 * β₀) * Mn ^ (-(2 * β₀))) :=
          mul_le_mul_of_nonneg_left hpow (by have := pow_nonneg hL.le d; positivity)
      _ = ε' := by simp only [ε']; ring
  exact ⟨h1.trans hX, h2.trans hX, h3.trans (by linarith)⟩

end GaussianLean.Taper
