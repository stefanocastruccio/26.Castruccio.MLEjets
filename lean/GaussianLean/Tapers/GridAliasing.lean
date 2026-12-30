import GaussianLean.Poisson.Grid

/-!
# Tapered exponentials on grids I: Poisson identity and aliasing (`lem:taper`, `sec:taper`) (route 4)

On `ℝ^d = EuclideanSpace ℝ (Fin d)`, grid `G_h = hℤ^d`, a real taper `χ` (smooth, compact support), `k ∈ ℝ^d`:

* `gridVec h χ k m = h^d χ(hm) e^{i⟨k,hm⟩}` is the paper's `a^k_t`, `t = hm` (extended by zero off the design: `χ` vanishes
  there), and `gridFT h χ k ω = ∑_m a^k_{hm} e^{-i⟨ω,hm⟩}` its transform `\widehat{a^k}(ω)`;
* `chiHat χ ξ = ∫ χ e^{-i⟨ξ,x⟩} = 𝓕χ(-ξ)` (the paper's `\hat χ`);
* **Poisson identity** (`hasSum_gridFT`): `\widehat{a^k}(ω) = ∑_{q∈ℤ^d} \hat χ(ω - k + 2πq/h)`;
* **Aliasing bound** (`alias_bound`): for `ω ∈ C_h = [-π/h, π/h]^d`, `k ∈ C_h^δ = [-(1-δ)π/h,(1-δ)π/h]^d` and `h ≤ 1`,
  `|\widehat{a^k}(ω) - \hat χ(ω - k)| ≤ C_M h^M` for every `M ≥ 0`, `C_M` depending only on `χ`, `δ`, `M`, `d`
  (the first step of the proof of `lem:taper`), through the separation `|ω - k + 2πq/h| ≥ δπ|q|_∞/h`
  (`sep_bound`).
-/

noncomputable section
set_option linter.unusedSectionVars false
namespace GaussianLean.TaperGrid
open MeasureTheory Complex Set GaussianLean.Taper GaussianLean.Poisson
open scoped Real RealInnerProductSpace
set_option autoImplicit false

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The paper's `\hat χ(ξ) = ∫ χ(x) e^{-i⟨ξ,x⟩} dx = 𝓕χ(-ξ)`. -/
def chiHat (χ : E → ℝ) (ξ : E) : ℂ := angFT (cplx χ) (-ξ)

/-- The grid vector `a^k_t = h^d χ(t) e^{i⟨k,t⟩}` at `t = hm`. -/
def gridVec (h : ℝ) (χ : E → ℝ) (k : E) (m : Fin d → ℤ) : ℂ :=
  ((h ^ d : ℝ) : ℂ) * ((χ (h • zE m) : ℝ) : ℂ) * Complex.exp ((((⟪k, h • zE m⟫ : ℝ)) : ℂ) * I)

/-- Its transform `\widehat{a^k}(ω) = ∑_t a^k_t e^{-i⟨ω,t⟩}`. -/
def gridFT (h : ℝ) (χ : E → ℝ) (k ω : E) : ℂ :=
  ∑' m : Fin d → ℤ, gridVec h χ k m * Complex.exp (-((((⟪ω, h • zE m⟫ : ℝ)) : ℂ) * I))

lemma card_fin_d : (Fintype.card (Fin d) : ℝ) = d := by simp

/-- **Poisson identity for tapered exponentials on grids**:
`\widehat{a^k}(ω) = ∑_{q∈ℤ^d} \hat χ(ω - k + (2π/h) q)`. -/
theorem hasSum_gridFT {χ : E → ℝ} (hχ : IsTaper χ) {h : ℝ} (hh : 0 < h) (k ω : E) :
    HasSum (fun q : Fin d → ℤ => chiHat χ (ω - k + (2 * π / h) • zE q)) (gridFT h χ k ω) := by
  set g : E → ℂ := modul (-k) (cplx χ)
  have hg : IsCTaper g := hχ.cplx.modul (-k)
  have hN : (Fintype.card (Fin d) : ℝ) < d + 1 := by rw [card_fin_d]; linarith
  have hP := hasSum_poisson_grid hg.smooth.continuous hN (hg.decay_self (by positivity))
    (hg.decay_FT _) hh ω
  have e1 : ∀ q : Fin d → ℤ, angFT g (-((2 * π / h) • zE q) - ω) =
      chiHat χ (ω - k + (2 * π / h) • zE q) := by
    intro q
    simp only [g, angFT_modul, chiHat]
    congr 1; abel
  simp only [e1] at hP
  convert hP using 1
  simp only [Fintype.card_fin, gridFT]
  rw [← tsum_mul_left]
  congr 1; funext m
  simp only [gridVec, g, modul, cplx]
  rw [inner_neg_right, real_inner_comm k]
  push_cast
  ring_nf

/-! ### Separation and aliasing -/

/-- `C_h = [-π/h, π/h]^d`. -/
def Ch (h : ℝ) : Set E := {ω | ∀ i, |ω i| ≤ π / h}

/-- `C_h^δ = [-(1-δ)π/h, (1-δ)π/h]^d`. -/
def Chd (h δ : ℝ) : Set E := {k | ∀ i, |k i| ≤ (1 - δ) * π / h}

/-- **Separation**: for `ω ∈ C_h`, `k ∈ C_h^δ` (`0 < δ ≤ 1`, `h > 0`) and every `q ∈ ℤ^d`,
`|ω - k + 2πq/h| ≥ (δπ/h) |q|_∞`. -/
theorem sep_bound {h δ : ℝ} (hh : 0 < h) (hδ : 0 < δ) (hδ1 : δ ≤ 1) {ω k : E} (hω : ω ∈ Ch h)
    (hk : k ∈ Chd h δ) (q : Fin d → ℤ) :
    δ * π / h * ‖zvec q‖ ≤ ‖ω - k + (2 * π / h) • zE q‖ := by
  have hpos : 0 < δ * π / h := by positivity
  rw [← le_div_iff₀' hpos]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  rw [le_div_iff₀' hpos]
  have hcoord : |ω i - k i + 2 * π / h * q i| ≤ ‖ω - k + (2 * π / h) • zE q‖ := by
    have := PiLp.norm_apply_le (ω - k + (2 * π / h) • zE q) i
    simpa [zE, Real.norm_eq_abs] using this
  refine le_trans ?_ hcoord
  have hωi := hω i
  have hki := hk i
  simp only [zvec_apply, Real.norm_eq_abs]
  rcases eq_or_ne (q i) 0 with hq | hq
  · simp [hq]
  · have hq1 : (1 : ℝ) ≤ |(q i : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hq
    have h2 : 2 * π / h * |(q i : ℝ)| - (π / h + (1 - δ) * π / h) ≤ |ω i - k i + 2 * π / h * q i| := by
      have : |2 * π / h * q i| = 2 * π / h * |(q i : ℝ)| := by
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π / h)]
      have tri : |2 * π / h * q i| ≤ |ω i - k i + 2 * π / h * q i| + |ω i| + |k i| := by
        have := abs_sub_le (2 * π / h * q i) (ω i - k i + 2 * π / h * q i) 0
        have e : 2 * π / h * (q i : ℝ) - (ω i - k i + 2 * π / h * q i) = k i - ω i := by ring
        calc |2 * π / h * (q i : ℝ)| ≤ |ω i - k i + 2 * π / h * q i| + |k i - ω i| := by
              have := abs_sub_abs_le_abs_sub (2 * π / h * (q i : ℝ)) (ω i - k i + 2 * π / h * q i)
              rw [e] at this; linarith
          _ ≤ |ω i - k i + 2 * π / h * q i| + (|k i| + |ω i|) := by
              gcongr; exact abs_sub (k i) (ω i)
          _ = _ := by ring
      linarith
    have hpi : 0 < π / h := by positivity
    have : δ * π / h * |(q i : ℝ)| ≤ 2 * π / h * |(q i : ℝ)| - (π / h + (1 - δ) * π / h) := by
      have e1 : δ * π / h * |(q i : ℝ)| = δ * (π / h) * |(q i : ℝ)| := by ring
      have e2 : 2 * π / h * |(q i : ℝ)| - (π / h + (1 - δ) * π / h) =
          (π / h) * (2 * |(q i : ℝ)| - (2 - δ)) := by ring
      rw [e1, e2]
      have : δ * |(q i : ℝ)| ≤ 2 * |(q i : ℝ)| - (2 - δ) := by nlinarith
      nlinarith
    linarith

/-- `|q|_∞ ≥ 1` for `q ≠ 0`. -/
lemma one_le_norm_zvec {q : Fin d → ℤ} (hq : q ≠ 0) : 1 ≤ ‖zvec q‖ := by
  obtain ⟨i, hi⟩ : ∃ i, q i ≠ 0 := by
    by_contra h; push Not at h; exact hq (funext h)
  have h1 : (1 : ℝ) ≤ |(q i : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hi
  refine h1.trans ?_
  have := norm_le_pi_norm (zvec q) i
  simpa [Real.norm_eq_abs] using this

/-- **Aliasing bound** (first step of the proof of `lem:taper`): for every `M ≥ 0` there is `C` with
`|\widehat{a^k}(ω) - \hat χ(ω - k)| ≤ C h^M` for all `h ∈ (0,1]`, `ω ∈ C_h`, `k ∈ C_h^δ`. -/
theorem alias_bound {χ : E → ℝ} (hχ : IsTaper χ) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (M : ℝ) (hM : 0 ≤ M) :
    ∃ C, 0 ≤ C ∧ ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ ω k : E, ω ∈ Ch h → k ∈ Chd h δ →
      ‖gridFT h χ k ω - chiHat χ (ω - k)‖ ≤ C * h ^ M := by
  set N : ℝ := M + d + 1
  have hN : (Fintype.card (Fin d) : ℝ) < N := by rw [card_fin_d]; simp only [N]; linarith
  have hN0 : 0 ≤ N := by simp only [N]; positivity
  have hMN : M ≤ N := by simp only [N]; linarith
  obtain ⟨C0, hC0, hC0b⟩ := hχ.cplx.decay N
  have hS := summable_one_add_norm_zvec (ι := Fin d) hN
  set S := ∑' q : Fin d → ℤ, (1 + ‖zvec q‖) ^ (-N)
  have hS0 : 0 ≤ S := tsum_nonneg fun q => (Real.rpow_pos_of_pos (one_add_norm_pos' _) _).le
  set a : ℝ := δ * π / 2
  have ha : 0 < a := by positivity
  refine ⟨C0 * a ^ (-N) * S, by positivity, fun h hh hh1 ω k hω hk => ?_⟩
  -- the series minus its `q = 0` term
  have hsum := hasSum_gridFT hχ hh k ω
  have h0 : (fun q : Fin d → ℤ => chiHat χ (ω - k + (2 * π / h) • zE q)) 0 = chiHat χ (ω - k) := by
    have hz : zvec (0 : Fin d → ℤ) = 0 := by ext; simp
    simp [zE, hz]
  have hsub := hsum.sub (hasSum_ite_eq (0 : Fin d → ℤ) (chiHat χ (ω - k)))
  rw [← h0] at hsub
  -- termwise bound
  set b : (Fin d → ℤ) → ℝ := fun q => C0 * a ^ (-N) * h ^ M * (1 + ‖zvec q‖) ^ (-N)
  have hb : HasSum b (C0 * a ^ (-N) * h ^ M * S) := (hS.hasSum).mul_left _
  have hbound : ∀ q : Fin d → ℤ, ‖chiHat χ (ω - k + (2 * π / h) • zE q) -
      (if q = 0 then (fun q : Fin d → ℤ => chiHat χ (ω - k + (2 * π / h) • zE q)) 0 else 0)‖ ≤ b q := by
    intro q
    have hbq : 0 ≤ b q := by
      have := Real.rpow_pos_of_pos (one_add_norm_pos' (zvec q)) (-N)
      have : 0 ≤ h ^ M := Real.rpow_nonneg hh.le M
      simp only [b]; positivity
    by_cases hq : q = 0
    · subst hq; simpa using hbq
    · simp only [hq, ite_false, sub_zero]
      set ξ := ω - k + (2 * π / h) • zE q
      have hsep := sep_bound hh hδ hδ1 hω hk q
      have hq1 := one_le_norm_zvec hq
      -- `1 + |ξ| ≥ (a/h)(1+|q|)`
      have hlow : a / h * (1 + ‖zvec q‖) ≤ 1 + ‖ξ‖ := by
        have : a / h * (1 + ‖zvec q‖) ≤ δ * π / h * ‖zvec q‖ := by
          have e : a / h * (1 + ‖zvec q‖) = δ * π / h * ((1 + ‖zvec q‖) / 2) := by
            simp only [a]; ring
          rw [e]; gcongr; linarith
        linarith
      have hξ : ‖chiHat χ ξ‖ ≤ C0 * (1 + ‖ξ‖) ^ (-N) := by
        have := hC0b (-ξ); simpa [chiHat] using this
      have hah : 0 < a / h := by positivity
      calc ‖chiHat χ ξ‖ ≤ C0 * (1 + ‖ξ‖) ^ (-N) := hξ
        _ ≤ C0 * (a / h * (1 + ‖zvec q‖)) ^ (-N) := by
            gcongr ?_ * ?_
            exact decay_rpow_mono (by positivity) hlow hN0
        _ = C0 * a ^ (-N) * h ^ N * (1 + ‖zvec q‖) ^ (-N) := by
            rw [Real.mul_rpow hah.le (one_add_norm_pos' _).le, Real.div_rpow ha.le hh.le,
              Real.rpow_neg hh.le, div_eq_mul_inv, inv_inv]
            ring
        _ ≤ C0 * a ^ (-N) * h ^ M * (1 + ‖zvec q‖) ^ (-N) := by
            have h4 := Real.rpow_pos_of_pos (one_add_norm_pos' (zvec q)) (-N)
            have hpow : h ^ N ≤ h ^ M := Real.rpow_le_rpow_of_exponent_ge hh hh1 hMN
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by positivity)) h4.le
  have := hsub.norm_le_of_bounded hb hbound
  rw [h0] at this
  calc ‖gridFT h χ k ω - chiHat χ (ω - k)‖ ≤ C0 * a ^ (-N) * h ^ M * S := this
    _ = C0 * a ^ (-N) * S * h ^ M := by ring

end GaussianLean.TaperGrid
