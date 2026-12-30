import GaussianLean.Fourier.ChristoffelGrid
import GaussianLean.Tapers.GridNorms

/-!
# A rate in the sharp Christoffel bound (`prop:secondorder`, Part 2 supplement)

Paper: `supp/part2.tex`, proof of `prop:secondorder`. The sharp bound `christoffel_sharp_gen` (`gd-lem:christ`(2)) is
qualitative (`1+ε` for `κ_R ≤ 1+η`). With a family of kernels adapted to the frequency (`ψ_w = 1_{D_w} * φ_w`,
`w = |ω|^{-1/4}`, `R = |ω|^{1/2}`) it becomes `F(ω)|p(ω)|² ≤ {|D̄|(2π)^{-d} + C|ω|^{-1/4}}‖p‖²`.

* `ScaledKernels D C_D N C`: for each `0 < w ≤ 1` a Christoffel kernel with `∫|φ|² ≤ (2π)^{-d}(|D̄| + C_D w)` and
  `|φ(ζ)| ≤ C(1+w|ζ|)^{-N}`. For a Lipschitz domain this is the paper's `ψ_w` (`‖ψ_w‖₂² ≤ |D_{2w}| ≤ |D| + Cw`,
  `|ψ̌_w(ξ)| ≤ C_K(1+w|ξ|)^{-K}`); here it is an input.
* `tail_scaled`: `∫_{|ζ|>R}|φ|²(1+|ζ|)^s ≤ C² w^{-(s+d)}(1+wR)^{-(2N-s-d-1)}∫(1+|u|)^{-(d+1)}`.
* `rate_algebra`, `christoffel_rate_gen`: with `x = w ∈ (0,1]`, `R = x^{-2}`, `κ_R ≤ 1 + C_κx²` and the local-mass
  inputs at radius `R`: `F(ω)|p(ω)|² ≤ (|D̄|(2π)^{-d} + Cx)N`, `C` depending only on the constants.
* `setIntegral_le_of_rate`: integrating a pointwise rate `P ≤ c + C_r(1+|ω|)^{-1/4}` (`|ω| ≥ ρ`), `P ≤ C₀`, against
  `0 ≤ g ≤ C_s(1+|ω|)^{-d}`: `∫_S gP ≤ c∫_S g + B`, `B` independent of `S`.
* Grid case (`E = ℝ^d`): `kappa_rate_of_gridGrad` (`F_h(ω) ≤ exp(2C_gR/|ω|)F_h(ω-ζ)`, the quantitative form of
  `kappa_of_gridGrad`), `norm_le_of_mem_Ch`, and `christoffel_grid_rate`: on `C_h`, `|ω| ≥ 8`,
  `F_h(ω)|p(ω)|² ≤ {|D̄|(2π)^{-d} + C(1+|ω|)^{-1/4}}‖p‖²_{F,h}` for `h ≤ h₀`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace GaussianLean.Christoffel

open MeasureTheory Complex Set Filter Topology Module
open scoped ENNReal NNReal Real InnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- **Frequency-adapted Christoffel kernels** (input of `prop:secondorder`): for every `0 < w ≤ 1` a Christoffel kernel
for `D` with `∫|φ|² ≤ (2π)^{-d}(|D̄| + C_D w)` and `|φ(ζ)| ≤ C(1+w|ζ|)^{-N}`. In the paper `φ = (2π)^{-d}ψ̌_w`,
`ψ_w = 1_{D_w} * φ_w`, for a Lipschitz domain `D`. -/
def ScaledKernels (D : Set V) (CD N Cdec : ℝ) : Prop :=
  ∀ w : ℝ, 0 < w → w ≤ 1 → ∃ K : ChristoffelKernel D (((2 * π) ^ finrank ℝ V)⁻¹ *
      ((volume (closure D)).toReal + CD * w)), ∀ ζ, ‖K.φ ζ‖ ≤ Cdec * (1 + w * ‖ζ‖) ^ (-N)

/-- **Weighted tail of a scaled kernel.** If `|φ(ζ)| ≤ C(1+w|ζ|)^{-N}`, `0 < w ≤ 1`, `s ≥ 0`, `R ≥ 0` and
`m = 2N - s - (d+1) ≥ 0`, then `∫_{|ζ|>R}|φ|²(1+|ζ|)^s ≤ C² w^{-(s+d)}(1+wR)^{-m}∫(1+|u|)^{-(d+1)}`. -/
theorem tail_scaled {φ : V → ℂ} {C w R N s : ℝ} (hw0 : 0 < w) (hw1 : w ≤ 1) (hs : 0 ≤ s) (hR : 0 ≤ R)
    (hm : 0 ≤ 2 * N - s - (finrank ℝ V + 1)) (hdec : ∀ ζ, ‖φ ζ‖ ≤ C * (1 + w * ‖ζ‖) ^ (-N)) :
    ∫⁻ ζ in (Metric.closedBall (0 : V) R)ᶜ, ‖φ ζ‖ₑ ^ 2 * ENNReal.ofReal ((1 + ‖ζ‖) ^ s) ≤
      ENNReal.ofReal (C ^ 2 * w ^ (-(s + finrank ℝ V)) * (1 + w * R) ^ (-(2 * N - s - (finrank ℝ V + 1))) *
        ∫ u : V, (1 + ‖u‖) ^ (-((finrank ℝ V : ℝ) + 1))) := by
  set d : ℝ := (finrank ℝ V : ℝ) with hd
  set m := 2 * N - s - (d + 1)
  set g : V → ℝ := fun u => (1 + ‖u‖) ^ (-(d + 1))
  set K := C ^ 2 * w ^ (-s) * (1 + w * R) ^ (-m)
  have hK : 0 ≤ K := by positivity
  have hgi : Integrable g := integrable_one_add_norm (by simp [d])
  have hg0 : ∀ u, 0 ≤ g u := fun u => by positivity
  -- pointwise bound
  have hpt : ∀ ζ ∈ (Metric.closedBall (0 : V) R)ᶜ, ‖φ ζ‖ ^ 2 * (1 + ‖ζ‖) ^ s ≤ K * g (w • ζ) := by
    intro ζ hζ
    have hζR : R < ‖ζ‖ := by simpa using hζ
    set a := 1 + w * ‖ζ‖ with ha
    have ha1 : 1 ≤ a := by have : 0 ≤ w * ‖ζ‖ := by positivity
                           linarith
    have ha0 : 0 < a := by linarith
    have haR : 1 + w * R ≤ a := by have := mul_le_mul_of_nonneg_left hζR.le hw0.le; linarith
    have hgw : g (w • ζ) = a ^ (-(d + 1)) := by
      simp only [g, norm_smul, Real.norm_of_nonneg hw0.le, ha]
    have h1 : ‖φ ζ‖ ^ 2 ≤ C ^ 2 * a ^ (-(2 * N)) := by
      have h0 : 0 ≤ ‖φ ζ‖ := norm_nonneg _
      have := hdec ζ
      calc ‖φ ζ‖ ^ 2 ≤ (C * a ^ (-N)) ^ 2 := pow_le_pow_left₀ h0 this 2
        _ = C ^ 2 * a ^ (-(2 * N)) := by
          rw [mul_pow, ← Real.rpow_natCast (a ^ (-N)), ← Real.rpow_mul ha0.le]; congr 2; push_cast; ring
    have h2 : (1 + ‖ζ‖) ^ s ≤ w ^ (-s) * a ^ s := by
      have hle : 1 + ‖ζ‖ ≤ a / w := by
        rw [le_div_iff₀ hw0]; nlinarith [norm_nonneg ζ]
      calc (1 + ‖ζ‖) ^ s ≤ (a / w) ^ s := Real.rpow_le_rpow (by positivity) hle hs
        _ = w ^ (-s) * a ^ s := by
          rw [Real.div_rpow ha0.le hw0.le, Real.rpow_neg hw0.le]; ring
    have h3 : a ^ (-m) ≤ (1 + w * R) ^ (-m) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) haR (by linarith)
    have hsplit : a ^ (-(2 * N)) * a ^ s = a ^ (-m) * a ^ (-(d + 1)) := by
      rw [← Real.rpow_add ha0, ← Real.rpow_add ha0]; congr 1; simp only [m]; ring
    calc ‖φ ζ‖ ^ 2 * (1 + ‖ζ‖) ^ s ≤ (C ^ 2 * a ^ (-(2 * N))) * (w ^ (-s) * a ^ s) :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = C ^ 2 * w ^ (-s) * (a ^ (-m) * a ^ (-(d + 1))) := by rw [← hsplit]; ring
      _ ≤ C ^ 2 * w ^ (-s) * ((1 + w * R) ^ (-m) * a ^ (-(d + 1))) := by gcongr
      _ = K * g (w • ζ) := by rw [hgw]; ring
  have hscale : ∫ ζ, g (w • ζ) = (w ^ finrank ℝ V)⁻¹ * ∫ u, g u := by
    rw [Measure.integral_comp_smul, smul_eq_mul, abs_of_nonneg (by positivity)]
  have hgwi : Integrable fun ζ : V => g (w • ζ) := by
    have := hgi.comp_smul (μ := volume) hw0.ne'
    exact this
  calc ∫⁻ ζ in (Metric.closedBall (0 : V) R)ᶜ, ‖φ ζ‖ₑ ^ 2 * ENNReal.ofReal ((1 + ‖ζ‖) ^ s)
      ≤ ∫⁻ ζ in (Metric.closedBall (0 : V) R)ᶜ, ENNReal.ofReal (K * g (w • ζ)) := by
        refine setLIntegral_mono' measurableSet_closedBall.compl fun ζ hζ => ?_
        rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal (hpt ζ hζ)
    _ ≤ ∫⁻ ζ, ENNReal.ofReal (K * g (w • ζ)) := setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal (∫ ζ, K * g (w • ζ)) :=
        (ofReal_integral_eq_lintegral_ofReal (hgwi.const_mul K)
          (ae_of_all _ fun ζ => mul_nonneg hK (hg0 _))).symm
    _ = _ := by
        rw [integral_const_mul, hscale]
        congr 1
        have hw' : w ^ (-(s + d)) = w ^ (-s) * (w ^ finrank ℝ V)⁻¹ := by
          rw [neg_add, Real.rpow_add hw0, Real.rpow_neg hw0.le (d), Real.rpow_natCast]
        rw [hw']
        simp only [K, m, d]; ring

/-- The constant of `christoffel_rate_gen`. -/
def rateConst (c A CD Cκ Q : ℝ) : ℝ :=
  c * CD + Cκ * (c * (A + CD)) + 2 * √((1 + Cκ) * (c * (A + CD))) * √Q + Q

/-- **Algebra of the rate**: for `0 < x ≤ 1`, `κ = 1 + C_κx²`, `X = c(A + C_D x)`, `Y = Qx⁴` (all constants `≥ 0`),
`(√(κX) + √Y)² ≤ cA + rateConst·x`. -/
lemma rate_algebra {c A CD Cκ Q x : ℝ} (hc : 0 ≤ c) (hA : 0 ≤ A) (hCD : 0 ≤ CD) (hCκ : 0 ≤ Cκ) (hQ : 0 ≤ Q)
    (hx0 : 0 < x) (hx1 : x ≤ 1) :
    (√((1 + Cκ * x ^ 2) * (c * (A + CD * x))) + √(Q * x ^ 4)) ^ 2 ≤ c * A + rateConst c A CD Cκ Q * x := by
  have hx2 : x ^ 2 ≤ x := by nlinarith
  have hx4 : x ^ 4 ≤ x ^ 2 := by nlinarith [sq_nonneg x, mul_pos hx0 hx0]
  have hkX0 : 0 ≤ (1 + Cκ * x ^ 2) * (c * (A + CD * x)) := by positivity
  have hkX : (1 + Cκ * x ^ 2) * (c * (A + CD * x)) ≤ c * A + (c * CD + Cκ * (c * (A + CD))) * x := by
    have h1 : c * (A + CD * x) ≤ c * (A + CD) := by gcongr; nlinarith
    have h2 : Cκ * x ^ 2 * (c * (A + CD * x)) ≤ Cκ * x * (c * (A + CD)) := by
      have : 0 ≤ c * (A + CD * x) := by positivity
      calc Cκ * x ^ 2 * (c * (A + CD * x)) ≤ Cκ * x * (c * (A + CD * x)) := by gcongr
        _ ≤ Cκ * x * (c * (A + CD)) := by gcongr
    nlinarith
  set B := √((1 + Cκ) * (c * (A + CD)))
  have haB : √((1 + Cκ * x ^ 2) * (c * (A + CD * x))) ≤ B := by
    refine Real.sqrt_le_sqrt ?_
    have h1 : c * (A + CD * x) ≤ c * (A + CD) := by gcongr; nlinarith
    have h2 : 1 + Cκ * x ^ 2 ≤ 1 + Cκ := by
      have : x ^ 2 ≤ 1 := by nlinarith
      nlinarith
    exact mul_le_mul h2 h1 (by positivity) (by positivity)
  have hb : √(Q * x ^ 4) = √Q * x ^ 2 := by
    rw [Real.sqrt_mul hQ, show x ^ 4 = (x ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  rw [hb, add_sq, Real.sq_sqrt hkX0, mul_pow, Real.sq_sqrt hQ]
  have hB0 : 0 ≤ B := Real.sqrt_nonneg _
  have hQ0 : 0 ≤ √Q := Real.sqrt_nonneg _
  have h3 : 2 * √((1 + Cκ * x ^ 2) * (c * (A + CD * x))) * (√Q * x ^ 2) ≤ 2 * B * √Q * x := by
    have : √((1 + Cκ * x ^ 2) * (c * (A + CD * x))) * (√Q * x ^ 2) ≤ B * (√Q * x) :=
      mul_le_mul haB (by gcongr) (by positivity) hB0
    nlinarith
  have h4 : Q * (x ^ 2) ^ 2 ≤ Q * x := by
    have : (x ^ 2) ^ 2 ≤ x := by nlinarith
    exact mul_le_mul_of_nonneg_left this hQ
  unfold rateConst
  nlinarith

/-- **`gd-lem:christ`(2) with a rate** (proof of `prop:secondorder`, general norm). Let `D` be bounded with
frequency-adapted kernels `ScaledKernels D C_D N C` of order `2N ≥ 2(M+r) + 2d + 5`. There is `C` (depending only on
the constants) such that for every weight `F > 0` with the ratio bound `(C_F, M)`, every finite `T ⊆ D`, every
`0 < x ≤ 1`, every squared norm with the local-mass inputs at radius `R = x^{-2}`, every `ω` with
`κ_R(ω) ≤ 1 + C_κx²` and every `p` with frequencies in `T`, `nrm p ≤ N₀`:
`F(ω)|p(ω)|² ≤ (|D̄|(2π)^{-d} + Cx)N₀`. (The paper takes `x = w = |ω|^{-1/4}`.) -/
theorem christoffel_rate_gen {D : Set V} {CF M r Cd Cκ CD N Cdec : ℝ} (hCF : 0 ≤ CF) (hCd : 0 ≤ Cd)
    (hCκ : 0 ≤ Cκ) (hCD : 0 ≤ CD) (hMr : 0 ≤ M + r)
    (hN : 2 * (M + r) + 2 * (finrank ℝ V : ℝ) + 5 ≤ 2 * N) (hker : ScaledKernels D CD N Cdec) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ F : V → ℝ, (∀ x, 0 < F x) → Measurable F →
      (∀ ω ζ, F ω ≤ CF * (1 + ‖ζ‖) ^ M * F (ω - ζ)) →
      ∀ (T : Finset V), (∀ t ∈ T, t ∈ D) → ∀ nrm : (V → ℂ) → ℝ≥0∞, ∀ x : ℝ, 0 < x → x ≤ 1 →
      LocalMass F T nrm (x ^ 2)⁻¹ r Cd →
      ∀ ω, (∀ ζ, ‖ζ‖ ≤ (x ^ 2)⁻¹ → F ω ≤ (1 + Cκ * x ^ 2) * F (ω - ζ)) →
      ∀ (a : V → ℂ) (N₀ : ℝ), 0 ≤ N₀ → nrm (trigPoly T a) ≤ ENNReal.ofReal N₀ →
      F ω * ‖trigPoly T a ω‖ ^ 2 ≤
        ((volume (closure D)).toReal / (2 * π) ^ finrank ℝ V + C * x) * N₀ := by
  set d : ℝ := (finrank ℝ V : ℝ)
  set I := ∫ u : V, (1 + ‖u‖) ^ (-(d + 1))
  have hI : 0 ≤ I := integral_nonneg fun u => by positivity
  set c : ℝ := ((2 * π) ^ finrank ℝ V)⁻¹
  have hc : 0 ≤ c := by positivity
  set A := (volume (closure D)).toReal
  have hA : 0 ≤ A := ENNReal.toReal_nonneg
  set Q := CF * Cd * (Cdec ^ 2 * I)
  have hQ : 0 ≤ Q := by positivity
  refine ⟨rateConst c A CD Cκ Q, ?_, fun F hF hFm hratio T hT nrm x hx0 hx1 hL ω hκ a N₀ hN0 hNb => ?_⟩
  · unfold rateConst; positivity
  obtain ⟨K, hKd⟩ := hker x hx0 hx1
  obtain ⟨H1, H2⟩ := localMass_apply hCd hL a ω hNb
  set s := M + r
  have hd0 : 0 ≤ d := Nat.cast_nonneg _
  have hm : 0 ≤ 2 * N - s - (d + 1) := by linarith
  have hR : 0 ≤ (x ^ 2)⁻¹ := by positivity
  have ht := tail_scaled (φ := K.φ) hx0 hx1 hMr hR hm hKd
  -- the tail is `≤ C² I x⁴`
  have hYle : Cdec ^ 2 * x ^ (-(s + d)) * (1 + x * (x ^ 2)⁻¹) ^ (-(2 * N - s - (d + 1))) * I ≤
      Cdec ^ 2 * I * x ^ 4 := by
    have hxi : x * (x ^ 2)⁻¹ = x⁻¹ := by field_simp
    rw [hxi]
    have h1 : (1 + x⁻¹) ^ (-(2 * N - s - (d + 1))) ≤ x⁻¹ ^ (-(2 * N - s - (d + 1))) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
    have h2 : x⁻¹ ^ (-(2 * N - s - (d + 1))) = x ^ (2 * N - s - (d + 1)) := by
      rw [Real.inv_rpow hx0.le, ← Real.rpow_neg hx0.le, neg_neg]
    have h3 : x ^ (-(s + d)) * x ^ (2 * N - s - (d + 1)) ≤ x ^ (4 : ℝ) := by
      rw [← Real.rpow_add hx0]
      exact Real.rpow_le_rpow_of_exponent_ge hx0 hx1 (by linarith)
    have h4 : (x ^ (4 : ℝ)) = x ^ 4 := by norm_cast
    have hC2 : 0 ≤ Cdec ^ 2 := sq_nonneg _
    calc Cdec ^ 2 * x ^ (-(s + d)) * (1 + x⁻¹) ^ (-(2 * N - s - (d + 1))) * I
        ≤ Cdec ^ 2 * x ^ (-(s + d)) * x ^ (2 * N - s - (d + 1)) * I := by
          rw [← h2]; gcongr
      _ = Cdec ^ 2 * I * (x ^ (-(s + d)) * x ^ (2 * N - s - (d + 1))) := by ring
      _ ≤ Cdec ^ 2 * I * x ^ 4 := by rw [← h4]; gcongr
  have hYb : ∫⁻ ζ in (Metric.closedBall 0 (x ^ 2)⁻¹)ᶜ, ‖K.φ ζ‖ₑ ^ 2 * ENNReal.ofReal ((1 + ‖ζ‖) ^ (M + r)) ≤
      ENNReal.ofReal (Cdec ^ 2 * I * x ^ 4) := ht.trans (ENNReal.ofReal_le_ofReal hYle)
  have hXb : ∫⁻ ζ in Metric.closedBall 0 (x ^ 2)⁻¹, ‖K.φ ζ‖ₑ ^ 2 ≤ ENNReal.ofReal (c * (A + CD * x)) :=
    (setLIntegral_le_lintegral _ _).trans K.l2
  have hcore := core_split K.φ _ K.cont (continuous_trigPoly T a) ω (K.reproduce hT a ω) F hF hFm
    (by positivity : 0 ≤ 1 + Cκ * x ^ 2) hCF hN0 (by positivity : 0 ≤ c * (A + CD * x))
    (by positivity : 0 ≤ Cdec ^ 2 * I * x ^ 4) hCd hκ (hratio ω) H1 H2 hXb hYb
  refine hcore.trans (mul_le_mul_of_nonneg_right ?_ hN0)
  have := rate_algebra (Q := Q) hc hA hCD hCκ hQ hx0 hx1
  have e : CF * Cd * (Cdec ^ 2 * I * x ^ 4) = Q * x ^ 4 := by simp only [Q]; ring
  rw [e]
  refine this.trans_eq ?_
  simp only [c, A]; ring

/-- **Integrating a pointwise Christoffel rate.** On a measurable `S`, if `0 ≤ g ≤ C_s(1+|ω|)^{-d}`, `P ≤ C₀`, and
`P ≤ c + C_r(1+|ω|)^{-1/4}` for `|ω| ≥ ρ`, then `∫_S gP ≤ c∫_S g + C_s(C_r + C₀(1+ρ)^{1/4})∫(1+|u|)^{-(d+1/4)}`; the
remainder does not depend on `S` (in `prop:secondorder`, `S = C_h`, `g = s_J²`, `P = Π(ω,ω)`). -/
theorem setIntegral_le_of_rate {S : Set V} (hS : MeasurableSet S) {g P : V → ℝ} {c C0 Cr Cs ρ : ℝ}
    (hc : 0 ≤ c) (hC0 : 0 ≤ C0) (hCr : 0 ≤ Cr) (hCs : 0 ≤ Cs) (hρ : 0 ≤ ρ)
    (hg0 : ∀ ω ∈ S, 0 ≤ g ω) (hgb : ∀ ω ∈ S, g ω ≤ Cs * (1 + ‖ω‖) ^ (-(finrank ℝ V : ℝ)))
    (hPC0 : ∀ ω ∈ S, P ω ≤ C0) (hPr : ∀ ω ∈ S, ρ ≤ ‖ω‖ → P ω ≤ c + Cr * (1 + ‖ω‖) ^ (-(1 / 4 : ℝ)))
    (hgi : IntegrableOn g S) (hgPi : IntegrableOn (fun ω => g ω * P ω) S) :
    ∫ ω in S, g ω * P ω ≤ c * (∫ ω in S, g ω) +
      Cs * (Cr + C0 * (1 + ρ) ^ (1 / 4 : ℝ)) * ∫ u : V, (1 + ‖u‖) ^ (-((finrank ℝ V : ℝ) + 1 / 4)) := by
  set d : ℝ := (finrank ℝ V : ℝ)
  set K := Cs * (Cr + C0 * (1 + ρ) ^ (1 / 4 : ℝ))
  have hK : 0 ≤ K := by positivity
  set E : V → ℝ := fun u => K * (1 + ‖u‖) ^ (-(d + 1 / 4))
  have hEi : Integrable E := (integrable_one_add_norm (by simp [d])).const_mul K
  have hE0 : ∀ u, 0 ≤ E u := fun u => by positivity
  have hpt : ∀ ω ∈ S, g ω * P ω ≤ c * g ω + E ω := by
    intro ω hω
    set u := 1 + ‖ω‖
    have hu : 1 ≤ u := by simp only [u]; linarith [norm_nonneg ω]
    have hu0 : 0 < u := by linarith
    have hsplit : u ^ (-(d + 1 / 4)) = u ^ (-d) * u ^ (-(1 / 4 : ℝ)) := by
      rw [← Real.rpow_add hu0]; ring_nf
    have hgω := hg0 ω hω
    have hb := hgb ω hω
    have hq0 : 0 ≤ u ^ (-(1 / 4 : ℝ)) := by positivity
    have hd0 : 0 ≤ u ^ (-d) := by positivity
    by_cases hωρ : ρ ≤ ‖ω‖
    · have h1 : g ω * P ω ≤ g ω * (c + Cr * u ^ (-(1 / 4 : ℝ))) :=
        mul_le_mul_of_nonneg_left (hPr ω hω hωρ) hgω
      have h2 : g ω * (Cr * u ^ (-(1 / 4 : ℝ))) ≤ Cs * u ^ (-d) * (Cr * u ^ (-(1 / 4 : ℝ))) :=
        mul_le_mul_of_nonneg_right hb (by positivity)
      have h3 : Cs * Cr ≤ K := by
        simp only [K]; have : 0 ≤ C0 * (1 + ρ) ^ (1 / 4 : ℝ) := by positivity
        nlinarith
      have h4 : Cs * u ^ (-d) * (Cr * u ^ (-(1 / 4 : ℝ))) ≤ E ω := by
        simp only [E]; rw [hsplit]
        calc Cs * u ^ (-d) * (Cr * u ^ (-(1 / 4 : ℝ))) = (Cs * Cr) * (u ^ (-d) * u ^ (-(1 / 4 : ℝ))) := by ring
          _ ≤ K * (u ^ (-d) * u ^ (-(1 / 4 : ℝ))) := by gcongr
      nlinarith
    · push Not at hωρ
      have h1 : g ω * P ω ≤ g ω * C0 := mul_le_mul_of_nonneg_left (hPC0 ω hω) hgω
      have h2 : g ω * C0 ≤ Cs * u ^ (-d) * C0 := mul_le_mul_of_nonneg_right hb hC0
      have h5 : 1 ≤ (1 + ρ) ^ (1 / 4 : ℝ) * u ^ (-(1 / 4 : ℝ)) := by
        rw [Real.rpow_neg hu0.le, ← div_eq_mul_inv, le_div_iff₀ (by positivity), one_mul]
        exact Real.rpow_le_rpow hu0.le (by simp only [u]; linarith) (by norm_num)
      have h4 : Cs * u ^ (-d) * C0 ≤ E ω := by
        simp only [E, K]; rw [hsplit]
        have hCr' : 0 ≤ Cs * Cr * (u ^ (-d) * u ^ (-(1 / 4 : ℝ))) := by positivity
        have : Cs * u ^ (-d) * C0 ≤ Cs * u ^ (-d) * C0 * ((1 + ρ) ^ (1 / 4 : ℝ) * u ^ (-(1 / 4 : ℝ))) :=
          le_mul_of_one_le_right (by positivity) h5
        nlinarith
      have : 0 ≤ c * g ω := mul_nonneg hc hgω
      linarith
  calc ∫ ω in S, g ω * P ω ≤ ∫ ω in S, (c * g ω + E ω) :=
        setIntegral_mono_on hgPi ((hgi.const_mul c).add hEi.integrableOn) hS hpt
    _ = c * (∫ ω in S, g ω) + ∫ ω in S, E ω := by
        rw [integral_add (hgi.const_mul c) hEi.integrableOn, integral_const_mul]
    _ ≤ c * (∫ ω in S, g ω) + ∫ ω, E ω :=
        add_le_add_right (setIntegral_le_integral hEi (ae_of_all _ hE0)) _
    _ = _ := by simp only [E, K, d]; rw [integral_const_mul]

/-! ## Kernel decomposition (Step 0 of the proof of `prop:secondlimit`) -/

/-- **Step 0 of `prop:secondlimit`** (`2ab = a² + b² - (a-b)²` under a symmetric kernel). Let `k` be a symmetric kernel
`k(ω,η) = k(η,ω)` on `X × X` with marginal `∫k(ω,η)dη = π(ω)` (for `k = |Π(ω,η)|²`, `π(ω) = Π(ω,ω)`). If
`s(ω)²k` and `s(ω)s(η)k` are integrable on `X × X`, then
`∬s(ω)s(η)k = ∫s²π - ½∬{s(ω)-s(η)}²k`. -/
theorem integral_kernel_decomp {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
    (s pd : X → ℝ) (k : X × X → ℝ) (hsym : ∀ ω η, k (ω, η) = k (η, ω))
    (hmarg : ∀ ω, ∫ η, k (ω, η) ∂μ = pd ω)
    (h1 : Integrable (fun z : X × X => s z.1 ^ 2 * k z) (μ.prod μ))
    (h2 : Integrable (fun z : X × X => s z.1 * s z.2 * k z) (μ.prod μ)) :
    ∫ z, s z.1 * s z.2 * k z ∂(μ.prod μ) =
      ∫ ω, s ω ^ 2 * pd ω ∂μ - (1 / 2) * ∫ z, (s z.1 - s z.2) ^ 2 * k z ∂(μ.prod μ) := by
  have hk : ∀ z : X × X, k z.swap = k z := fun z => hsym z.2 z.1
  have hswap : ∫ z, s z.2 ^ 2 * k z ∂(μ.prod μ) = ∫ z, s z.1 ^ 2 * k z ∂(μ.prod μ) := by
    rw [← integral_prod_swap (fun z : X × X => s z.1 ^ 2 * k z)]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [Prod.fst_swap, hk]
  have h1' : Integrable (fun z : X × X => s z.2 ^ 2 * k z) (μ.prod μ) := by
    have := h1.swap
    refine this.congr (ae_of_all _ fun z => ?_)
    simp only [Function.comp_apply, Prod.fst_swap, hk]
  have hexp : ∫ z, (s z.1 - s z.2) ^ 2 * k z ∂(μ.prod μ) =
      ∫ z, s z.1 ^ 2 * k z ∂(μ.prod μ) + ∫ z, s z.2 ^ 2 * k z ∂(μ.prod μ) -
        2 * ∫ z, s z.1 * s z.2 * k z ∂(μ.prod μ) := by
    have e : (fun z : X × X => (s z.1 - s z.2) ^ 2 * k z) =
        fun z => (s z.1 ^ 2 * k z + s z.2 ^ 2 * k z) - 2 * (s z.1 * s z.2 * k z) := by
      funext z; ring
    have h12 : Integrable (fun z : X × X => s z.1 ^ 2 * k z + s z.2 ^ 2 * k z) (μ.prod μ) := h1.add h1'
    rw [e, integral_sub h12 (h2.const_mul 2), integral_add h1 h1', integral_const_mul]
  have hmarg' : ∫ z, s z.1 ^ 2 * k z ∂(μ.prod μ) = ∫ ω, s ω ^ 2 * pd ω ∂μ := by
    rw [integral_prod _ h1]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    simp only
    rw [integral_const_mul, hmarg]
  rw [hexp, hswap, hmarg']
  ring

/-! ## Grids -/

section Grid

open GaussianLean.TaperGrid

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **Quantitative local slow variation** (the step `log κ_R(ω) ≤ 2C_gR/|ω|` of `lem:christoffel`): under
`GridGrad`, for `h > 0`, `ω ∈ C_h`, `0 ≤ 2R ≤ |ω|`, `|ζ| ≤ R`: `F_h(ω) ≤ exp(2C_gR/|ω|)F_h(ω-ζ)`. -/
theorem kappa_rate_of_gridGrad {F : ℝ → E → ℝ} {Cg : ℝ} (hg : GridGrad F Cg) (hpos : ∀ h, 0 < h → ∀ ω, 0 < F h ω)
    {h : ℝ} (hh : 0 < h) {ω : E} (hω : ω ∈ Ch h) {R : ℝ} (h2R : 2 * R ≤ ‖ω‖) (hω0 : 0 < ‖ω‖)
    (ζ : E) (hζ : ‖ζ‖ ≤ R) :
    F h ω ≤ Real.exp (2 * Cg * R / ‖ω‖) * F h (ω - ζ) := by
  have hCg := hg.Cg_nonneg
  set s := segment ℝ (ω - ζ) ω
  have hseg : ∀ x ∈ s, ‖ω‖ / 2 ≤ GaussianLean.distH h x := by
    intro x hx
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := hx
    have hx' : ω - (a • (ω - ζ) + b • ω) = a • ζ := by
      have : a • (ω - ζ) + b • ω = (a + b) • ω - a • ζ := by rw [smul_sub, add_smul]; abel
      rw [this, hab, one_smul]; abel
    have hd := distH_le_add h ω (a • (ω - ζ) + b • ω)
    rw [hx', norm_smul, Real.norm_of_nonneg ha] at hd
    have haz : a * ‖ζ‖ ≤ R := by
      have : a ≤ 1 := by linarith
      calc a * ‖ζ‖ ≤ 1 * ‖ζ‖ := by gcongr
        _ ≤ R := by linarith
    have := norm_le_distH_of_mem_Ch hh hω
    linarith
  have hdiff : ∀ x ∈ s, DifferentiableAt ℝ (fun y => Real.log (F h y)) x :=
    fun x _ => ((hg.diff h hh) x).log (hpos h hh x).ne'
  have hbound : ∀ x ∈ s, ‖fderiv ℝ (fun y => Real.log (F h y)) x‖ ≤ 2 * Cg / ‖ω‖ := by
    intro x hx
    have hd := hseg x hx
    refine (hg.grad h hh x).trans ?_
    rw [← div_eq_mul_inv, div_le_div_iff₀ (by linarith [GaussianLean.distH_nonneg h x]) hω0]
    nlinarith
  have hmv := (convex_segment (ω - ζ) ω).norm_image_sub_le_of_norm_fderiv_le hdiff hbound
    (left_mem_segment ℝ (ω - ζ) ω) (right_mem_segment ℝ (ω - ζ) ω)
  simp only [sub_sub_cancel, Real.norm_eq_abs] at hmv
  have hΔ : Real.log (F h ω) - Real.log (F h (ω - ζ)) ≤ 2 * Cg * R / ‖ω‖ := by
    refine (le_abs_self _).trans (hmv.trans ?_)
    rw [div_mul_eq_mul_div]
    gcongr
  have hF1 := hpos h hh ω
  have hF2 := hpos h hh (ω - ζ)
  have : Real.log (F h ω) ≤ Real.log (Real.exp (2 * Cg * R / ‖ω‖) * F h (ω - ζ)) := by
    rw [Real.log_mul (Real.exp_pos _).ne' hF2.ne', Real.log_exp]; linarith
  exact (Real.log_le_log_iff hF1 (by positivity)).1 this

/-- On the cell, `|ω| ≤ √d·π/h`. -/
lemma norm_le_of_mem_Ch {h : ℝ} (hh : 0 < h) {ω : E} (hω : ω ∈ Ch h) : ‖ω‖ ≤ √d * (π / h) := by
  rw [EuclideanSpace.norm_eq]
  have hph : 0 ≤ π / h := by positivity
  have hsum : ∑ i, ‖ω.ofLp i‖ ^ 2 ≤ d * (π / h) ^ 2 := by
    calc ∑ i, ‖ω.ofLp i‖ ^ 2 ≤ ∑ _i : Fin d, (π / h) ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [Real.norm_eq_abs, sq_abs]
          have := hω i
          have h0 : 0 ≤ |ω i| := abs_nonneg _
          nlinarith [sq_abs (ω i)]
      _ = d * (π / h) ^ 2 := by simp
  calc √(∑ i, ‖ω.ofLp i‖ ^ 2) ≤ √(d * (π / h) ^ 2) := Real.sqrt_le_sqrt hsum
    _ = √d * (π / h) := by rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hph]

/-- `e^y ≤ 1 + y e^y` for `y ≥ 0`. -/
lemma exp_le_one_add_mul_exp {y : ℝ} : Real.exp y ≤ 1 + y * Real.exp y := by
  have h := Real.add_one_le_exp (-y)
  have he := Real.exp_pos y
  have : Real.exp (-y) * Real.exp y = 1 := by rw [← Real.exp_add]; simp
  nlinarith

/-- `(√√u)⁻¹ = u^{-1/4}`. -/
lemma inv_sqrt_sqrt {u : ℝ} (hu : 0 ≤ u) : (√(√u))⁻¹ = u ^ (-(1 / 4 : ℝ)) := by
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hu, Real.rpow_neg hu]; norm_num

/-- **`lem:christoffel`(2) with a rate** (proof of `prop:secondorder`). Under the hypotheses of `christoffel_grid`
(ratio bound for `h ≤ 1`, `GridGrad`), with frequency-adapted kernels `ScaledKernels D C_D N C` (`2N ≥ 2(M+r)+2d+5`),
there are `C ≥ 0`, `h₀ ∈ (0,1]` with: for `0 < h ≤ h₀`, every finite `T ⊆ D` with the periodic local-mass inputs at
every radius `R < π/h`, every `ω ∈ C_h` with `|ω| ≥ 8` and every `p` with frequencies in `T`, `‖p‖²_{F,h} ≤ N₀`:
`F_h(ω)|p(ω)|² ≤ {|D̄|(2π)^{-d} + C(1+|ω|)^{-1/4}}N₀`. -/
theorem christoffel_grid_rate {D : Set E} (F : ℝ → E → ℝ) {Cg CF M r Cd CD N Cdec : ℝ} (hCF : 0 ≤ CF)
    (hCd : 0 ≤ Cd) (hCD : 0 ≤ CD) (hMr : 0 ≤ M + r) (hN : 2 * (M + r) + 2 * (d : ℝ) + 5 ≤ 2 * N)
    (hker : ScaledKernels D CD N Cdec)
    (hpos : ∀ h, 0 < h → ∀ ω, 0 < F h ω) (hmeas : ∀ h, Measurable (F h))
    (hratio : ∀ h, 0 < h → h ≤ 1 → ∀ ω ζ, F h ω ≤ CF * (1 + ‖ζ‖) ^ M * F h (ω - ζ))
    (hg : GridGrad F Cg) :
    ∃ C h₀ : ℝ, 0 ≤ C ∧ 0 < h₀ ∧ h₀ ≤ 1 ∧ ∀ h, 0 < h → h ≤ h₀ → ∀ (T : Finset E), (∀ t ∈ T, t ∈ D) →
      (∀ R, 0 ≤ R → R < π / h → LocalMass (F h) T (gridNorm F h) R r Cd) →
      ∀ ω ∈ Ch h, 8 ≤ ‖ω‖ → ∀ (a : E → ℂ) (N₀ : ℝ), 0 ≤ N₀ → gridNorm F h (trigPoly T a) ≤ ENNReal.ofReal N₀ →
      F h ω * ‖trigPoly T a ω‖ ^ 2 ≤
        ((volume (closure D)).toReal / (2 * π) ^ finrank ℝ E + C * (1 + ‖ω‖) ^ (-(1 / 4 : ℝ))) * N₀ := by
  have hCg := hg.Cg_nonneg
  set Cκ := 4 * Cg * Real.exp (4 * Cg)
  have hCκ : 0 ≤ Cκ := by positivity
  have hN' : 2 * (M + r) + 2 * (finrank ℝ E : ℝ) + 5 ≤ 2 * N := by simpa using hN
  obtain ⟨C, hC, hrate⟩ := christoffel_rate_gen (V := E) hCF hCd hCκ hCD hMr hN' hker
  set h₀ := min 1 (π / (√d + 2))
  have hh₀ : 0 < h₀ := lt_min one_pos (by positivity)
  refine ⟨C, h₀, hC, hh₀, min_le_left _ _, fun h hh hhh₀ T hT hL ω hω hω8 a N₀ hN0 hNb => ?_⟩
  set n := ‖ω‖
  set u := 1 + n
  have hu0 : 0 < u := by positivity
  set x := (√(√u))⁻¹ with hx
  have hsu : 0 < √u := Real.sqrt_pos.2 hu0
  have hssu : 0 < √(√u) := Real.sqrt_pos.2 hsu
  have hx0 : 0 < x := inv_pos.2 hssu
  have hx2 : x ^ 2 = (√u)⁻¹ := by rw [hx, inv_pow, Real.sq_sqrt hsu.le]
  have hRx : (x ^ 2)⁻¹ = √u := by rw [hx2, inv_inv]
  have hx1 : x ≤ 1 := by
    rw [hx]; refine inv_le_one_of_one_le₀ ?_
    rw [Real.one_le_sqrt, Real.one_le_sqrt]; simp only [u, n]; linarith [norm_nonneg ω]
  -- radius `R = √u < π/h`
  have hRh : √u < π / h := by
    set t := π / h
    have ht : √d + 2 ≤ t := by
      have h1 : h ≤ π / (√d + 2) := hhh₀.trans (min_le_right _ _)
      rw [le_div_iff₀ (by positivity)] at h1
      rw [le_div_iff₀ hh]; linarith
    have hn : n ≤ √d * t := norm_le_of_mem_Ch hh hω
    have hsd : 0 ≤ √(d : ℝ) := Real.sqrt_nonneg _
    have hut : u < t ^ 2 := by
      simp only [u]; nlinarith
    calc √u < √(t ^ 2) := Real.sqrt_lt_sqrt hu0.le hut
      _ = t := Real.sqrt_sq (by linarith)
  -- `κ_R ≤ 1 + C_κx²`
  have hn0 : 0 < n := by linarith
  have h2R : 2 * √u ≤ n := by
    have : √u ≤ n / 2 := by
      rw [Real.sqrt_le_left (by linarith)]
      simp only [u]; nlinarith
    linarith
  have hκ : ∀ ζ, ‖ζ‖ ≤ (x ^ 2)⁻¹ → F h ω ≤ (1 + Cκ * x ^ 2) * F h (ω - ζ) := by
    intro ζ hζ
    rw [hRx] at hζ
    refine (kappa_rate_of_gridGrad hg hpos hh hω h2R hn0 ζ hζ).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (hpos h hh _).le
    set y := 2 * Cg * √u / n
    have hy0 : 0 ≤ y := by positivity
    have hyx : y ≤ 4 * Cg * x ^ 2 := by
      rw [hx2]
      have hsq : √u * √u = u := Real.mul_self_sqrt hu0.le
      have : √u / n ≤ 2 * (√u)⁻¹ := by
        rw [div_le_iff₀ hn0]
        field_simp
        nlinarith
      simp only [y]
      calc 2 * Cg * √u / n = 2 * Cg * (√u / n) := by ring
        _ ≤ 2 * Cg * (2 * (√u)⁻¹) := by gcongr
        _ = _ := by ring
    have hx21 : x ^ 2 ≤ 1 := by nlinarith
    have hy4 : y ≤ 4 * Cg := by nlinarith
    calc Real.exp y ≤ 1 + y * Real.exp y := exp_le_one_add_mul_exp
      _ ≤ 1 + (4 * Cg * x ^ 2) * Real.exp (4 * Cg) := by
          gcongr
      _ = 1 + Cκ * x ^ 2 := by simp only [Cκ]; ring
  have hLx : LocalMass (F h) T (gridNorm F h) (x ^ 2)⁻¹ r Cd := by
    rw [hRx]; exact hL _ hsu.le hRh
  have hmain := hrate (F h) (hpos h hh) (hmeas h) (hratio h hh (hhh₀.trans (min_le_left _ _))) T hT
    (gridNorm F h) x hx0 hx1 hLx ω hκ a N₀ hN0 hNb
  rwa [hx, inv_sqrt_sqrt hu0.le] at hmain

end Grid

end GaussianLean.Christoffel
