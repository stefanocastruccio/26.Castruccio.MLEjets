import GaussianLean.Tapers.CloseTestVectors
import GaussianLean.Tapers.GridCross

/-!
# `gd-lem:close`(b): the coefficients `a_n = c_n/‖q_n‖` and the lattice count

The inputs of `close_b_ratio` that were hypotheses there, discharged:

* `#S ≤ (L/π+1)^d K^d` for lattice points `(2π/L)n` in the ball of radius `K ≥ 1` (`card_lat_le_rpow`,
  from `card_lat_le_of_norm_le`);
* `∑|c_n|²/‖q_n‖² ≤ 2^{2β}/(c₀c_f) · K^{2β} ∑|c_n|²` (`sum_tvCoef_sq_le`), from `‖q_n‖² ≥ c₀ f(n)`
  (`qnorm_ge_unif`, `gd-lem:taperc`, uniform in `f` with the same ratio constants) and the lower power
  bound `f ≥ c_f(1+|ω|)^{-2β}` (`qnorm_ge_power`);
* linearity: `𝓜g - 𝓕g = ∑ a_n (p_n - q_n)` for `g = χ∑a_n e^{-i⟨(2π/L)n,·⟩}`, `p_n = 𝓜(χe^{-i⟨(2π/L)n,·⟩})`,
  `q_n = 𝓕(χe^{-i⟨(2π/L)n,·⟩})` (`lprM_finsetSum`, `lprM_sub_angFT_tvComb`);
* the corollary `close_b_tv`: `‖∑ c_n (p_n - q_n)/‖q_n‖‖²_{L²(f)} ≤ ε² |c|²` with the explicit `ε²` of
  `close_b_ratio` (the paper's `ε²` in `gd-lem:close`, second claim).
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace GaussianLean.Taper

open MeasureTheory Complex GaussianLean.TaperGrid
open scoped ENNReal RealInnerProductSpace

universe u

section General

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- `∑ |c_n|²/q_n ≤ (∑|c_n|²)/μ` when `q_n ≥ μ > 0` (with `|c_n/√q_n|² = |c_n|²/q_n`). -/
theorem sum_norm_div_sqrt_sq_le {κ : Type*} (S : Finset κ) (c : κ → ℂ) (q : κ → ℝ) {μ : ℝ}
    (hμ : 0 < μ) (hq : ∀ n ∈ S, μ ≤ q n) :
    ∑ n ∈ S, ‖c n / (Real.sqrt (q n) : ℂ)‖ ^ 2 ≤ (∑ n ∈ S, ‖c n‖ ^ 2) / μ := by
  rw [Finset.sum_div]
  refine Finset.sum_le_sum fun n hn => ?_
  have hq0 : 0 < q n := hμ.trans_le (hq n hn)
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), div_pow,
    Real.sq_sqrt hq0.le]
  exact div_le_div_of_nonneg_left (sq_nonneg _) hμ (hq n hn)

/-- **Linearity of `𝓜`** on finite sums, when each `u_j g_n` is integrable. -/
theorem lprM_finsetSum {ι κ : Type*} [Fintype ι] (t : ι → V) (u : ι → V → ℝ) (S : Finset κ)
    (a : κ → ℂ) (g : κ → V → ℂ) (hint : ∀ j, ∀ n ∈ S, Integrable (fun x => (u j x : ℂ) * g n x))
    (ω : V) :
    lprM t u (fun x => ∑ n ∈ S, a n * g n x) ω = ∑ n ∈ S, a n * lprM t u (g n) ω := by
  simp only [lprM, lprCoef, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hint' : ∀ n ∈ S, Integrable (fun x => (u j x : ℂ) * (a n * g n x)) := fun n hn => by
    have := (hint j n hn).const_mul (a n)
    refine this.congr (Filter.Eventually.of_forall fun x => ?_)
    simp only; ring
  rw [integral_finsetSum S hint', Finset.sum_mul]
  refine Finset.sum_congr rfl fun n _ => ?_
  have e : (fun x => (u j x : ℂ) * (a n * g n x)) = fun x => a n * ((u j x : ℂ) * g n x) := by
    ext x; ring
  rw [e, integral_const_mul]; ring

end General

section Cube

variable {d : ℕ}

/-- **Lattice count**: the points `(2π/L)n` of `Λ` in the ball of radius `K ≥ 1` number at most
`(L/π+1)^d K^d`. -/
theorem card_lat_le_rpow {L K : ℝ} (hL : 0 < L) (hK : 1 ≤ K) {S : Finset (Fin d → ℤ)}
    (hS : ∀ n ∈ S, ‖lat L n‖ ≤ K) : (S.card : ℝ) ≤ (L / Real.pi + 1) ^ d * K ^ (d : ℝ) := by
  refine (card_lat_le_of_norm_le hL (by linarith) hS).trans ?_
  rw [Real.rpow_natCast, ← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ d
  have h0 : 0 < L / Real.pi := by positivity
  have e : K * L / Real.pi = L / Real.pi * K := by ring
  rw [e]; nlinarith

theorem tvComb_eq_sum (χ : EuclideanSpace ℝ (Fin d) → ℝ) (L : ℝ) (S : Finset (Fin d → ℤ))
    (a : (Fin d → ℤ) → ℂ) :
    tvComb χ L S a = fun x => ∑ n ∈ S, a n * modul (lat L n) (cplx χ) x := by
  ext x; simp only [tvComb, modul, cplx, emi, Finset.mul_sum, neg_mul]
  refine Finset.sum_congr rfl fun n _ => by ring

/-- **Linearity identity** (`gd-lem:close`(b), `lem:quclose`(b)): with `g_n = χ e^{-i⟨(2π/L)n,·⟩}`,
`p_n = 𝓜g_n`, `q_n = 𝓕g_n`, `𝓜(χP) - 𝓕(χP) = ∑_n a_n (p_n - q_n)`. -/
theorem lprM_sub_angFT_tvComb {ι : Type*} [Fintype ι] {t : ι → EuclideanSpace ℝ (Fin d)}
    {u : ι → EuclideanSpace ℝ (Fin d) → ℝ} {K₁ : Set (EuclideanSpace ℝ (Fin d))} {h CW κ : ℝ} {m : ℕ}
    (hW : IsLPRWeights t u K₁ h CW κ m) {χ : EuclideanSpace ℝ (Fin d) → ℝ} (hc : Continuous χ)
    (hcs : HasCompactSupport χ) (hK₁ : ∀ x, x ∉ K₁ → χ x = 0) (L : ℝ) (S : Finset (Fin d → ℤ))
    (a : (Fin d → ℤ) → ℂ) (ω : EuclideanSpace ℝ (Fin d)) :
    lprM t u (tvComb χ L S a) ω - angFT (tvComb χ L S a) ω =
      ∑ n ∈ S, a n * (lprM t u (modul (lat L n) (cplx χ)) ω - angFT (modul (lat L n) (cplx χ)) ω) := by
  have hcc : HasCompactSupport (cplx χ) := hcs.comp_left Complex.ofReal_zero
  have hgn : ∀ n, Integrable (modul (lat L n) (cplx χ)) := fun n => by
    have hcont : Continuous (modul (lat L n) (cplx χ)) := by unfold modul cplx; fun_prop
    exact hcont.integrable_of_hasCompactSupport hcc.mul_left
  have hgs : ∀ n, ∀ x, x ∉ K₁ → modul (lat L n) (cplx χ) x = 0 := fun n x hx => by
    simp [modul, cplx, hK₁ x hx]
  rw [angFT_tvComb hc hcs, tvComb_eq_sum,
    lprM_finsetSum t u S a _ (fun j n _ => hW.integrable_mul (hgn n) (hgs n) j)]
  simp only [angFT_modul, mul_sub, Finset.sum_sub_distrib]

/-- The coefficients `a_n = c_n/‖q_n‖_f` of `gd-lem:close`(b), `q_n = χ̌(· - (2π/L)n)`. -/
def tvCoef (f χ : EuclideanSpace ℝ (Fin d) → ℝ) (L : ℝ) (c : (Fin d → ℤ) → ℂ) (n : Fin d → ℤ) : ℂ :=
  c n / (Real.sqrt (qnorm f (angFT (cplx χ)) (lat L n)) : ℂ)

/-- **`‖q_k‖² ≥ c₀c_f 2^{-2β} K^{-2β}` for `|k| ≤ K`** (`gd-lem:taperc`, `qnorm_ge_unif`, with the lower
power bound on `f`); `c₀` depends only on `χ`, `C_r`, `M_r`. -/
theorem qnorm_ge_power {χ : EuclideanSpace ℝ (Fin d) → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0)
    {Cr Mr : ℝ} (hCr : 0 < Cr) :
    ∃ c₀ > 0, ∀ f : EuclideanSpace ℝ (Fin d) → ℝ, DensityRatio f Cr Mr → ∀ {cf β : ℝ}, 0 < cf → 0 ≤ β →
      (∀ ω, cf * (1 + ‖ω‖) ^ (-(2 * β)) ≤ f ω) → ∀ {K : ℝ}, 1 ≤ K → ∀ k : EuclideanSpace ℝ (Fin d),
      ‖k‖ ≤ K → c₀ * cf * (2 : ℝ) ^ (-(2 * β)) * K ^ (-(2 * β)) ≤ qnorm f (angFT (cplx χ)) k := by
  obtain ⟨x0, hx0⟩ := hne
  obtain ⟨c₀, hc₀, hq⟩ := qnorm_ge_unif hχ.cplx ⟨x0, by simpa [cplx] using hx0⟩ hCr
  refine ⟨c₀, hc₀, fun f hf cf β hcf hβ hfl K hK k hk => ?_⟩
  refine le_trans ?_ (hq f hf k)
  have h1 : (2 * K) ^ (-(2 * β)) ≤ (1 + ‖k‖) ^ (-(2 * β)) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
  rw [Real.mul_rpow (by norm_num) (by linarith)] at h1
  calc c₀ * cf * (2 : ℝ) ^ (-(2 * β)) * K ^ (-(2 * β))
      = c₀ * (cf * ((2 : ℝ) ^ (-(2 * β)) * K ^ (-(2 * β)))) := by ring
    _ ≤ c₀ * (cf * (1 + ‖k‖) ^ (-(2 * β))) := by gcongr
    _ ≤ c₀ * f k := by gcongr; exact hfl k

/-- **`∑|a_n|² ≤ M K^{2β}`** for `a_n = c_n/‖q_n‖` (`gd-lem:close`(b), from `gd-lem:taperc`(1)), with
`M = 2^{2β}/(c₀c_f) · ∑|c_n|²`. -/
theorem sum_tvCoef_sq_le {χ : EuclideanSpace ℝ (Fin d) → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0)
    {Cr Mr : ℝ} (hCr : 0 < Cr) :
    ∃ c₀ > 0, ∀ f : EuclideanSpace ℝ (Fin d) → ℝ, DensityRatio f Cr Mr → ∀ {cf β : ℝ}, 0 < cf → 0 ≤ β →
      (∀ ω, cf * (1 + ‖ω‖) ^ (-(2 * β)) ≤ f ω) → ∀ {K L : ℝ}, 1 ≤ K → ∀ (S : Finset (Fin d → ℤ)),
      (∀ n ∈ S, ‖lat L n‖ ≤ K) → ∀ c : (Fin d → ℤ) → ℂ,
      ∑ n ∈ S, ‖tvCoef f χ L c n‖ ^ 2 ≤ (2 : ℝ) ^ (2 * β) / (c₀ * cf) * (∑ n ∈ S, ‖c n‖ ^ 2) * K ^ (2 * β) := by
  obtain ⟨c₀, hc₀, hq⟩ := qnorm_ge_power hχ hne hCr
  refine ⟨c₀, hc₀, fun f hf cf β hcf hβ hfl K L hK S hS c => ?_⟩
  have hK0 : 0 < K := by linarith
  have hμ : 0 < c₀ * cf * (2 : ℝ) ^ (-(2 * β)) * K ^ (-(2 * β)) := by positivity
  refine (sum_norm_div_sqrt_sq_le S c _ hμ fun n hn => hq f hf hcf hβ hfl hK _ (hS n hn)).trans
    (le_of_eq ?_)
  rw [Real.rpow_neg (by norm_num), Real.rpow_neg hK0.le]
  have : (0 : ℝ) < 2 ^ (2 * β) := by positivity
  have : 0 < K ^ (2 * β) := by positivity
  field_simp

/-- **`gd-lem:close`(b), test-vector form**: for a taper `χ ≢ 0`, `|χ| ≤ 1`, supported in a cube of side `L`
and in `K₁`, a density `f` with the ratio bound (`DensityRatio f C_r M_r`) and
`c_f(1+|ω|)^{-2β} ≤ f ≤ C_f(1+|ω|)^{-2β}`, lattice points `S ⊆ {|(2π/L)n| ≤ K}` and any `c`,
with `g = χ∑_n c_n e^{-i⟨(2π/L)n,·⟩}/‖q_n‖_f` (so `𝓜g - 𝓕g = ∑ c_n(p_n - q_n)/‖q_n‖`,
`lprM_sub_angFT_tvComb`): `‖𝓜g - 𝓕g‖²_{L²(f)} ≤ ε²|c|²` with
`ε² = 2^{2β}/(c₀c_f) {A₁ (hK)^{2m+2} λ^{2m+2+d} K^{2d} + (A₂ + (L/π+1)^d A₃) λ^{-2β}}`.
The decay constant `C_G` of `χ̌` (any `C_G` with `|χ̌(ζ)| ≤ C_G(1+|ζ|)^{-N}`) exists by `IsCTaper.decay`. -/
theorem close_b_tv {χ : EuclideanSpace ℝ (Fin d) → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0)
    {Cr Mr : ℝ} (hCr : 0 < Cr) :
    ∃ C₀ c₀ : ℝ, 0 ≤ C₀ ∧ 0 < c₀ ∧ ∀ {ι : Type u} [Fintype ι] (t : ι → EuclideanSpace ℝ (Fin d))
    (u : ι → EuclideanSpace ℝ (Fin d) → ℝ) (K₁ : Set (EuclideanSpace ℝ (Fin d))) (h CW κ : ℝ) (m : ℕ),
    IsLPRWeights t u K₁ h CW κ m → 1 ≤ d →
    ∀ (a0 : Fin d → ℝ) {L : ℝ}, 0 < L → (∀ x, |χ x| ≤ 1) → Function.support χ ⊆ cube a0 L →
    (∀ x, x ∉ K₁ → χ x = 0) →
    ∀ {K lam β cf Cf CG N : ℝ}, 1 ≤ K → 2 ≤ lam → lam * K * h ≤ 1 → (d : ℝ) < 2 * β →
    2 * β < 2 * (m : ℝ) + 2 + d → (d : ℝ) + 2 * β ≤ N →
    (∀ ζ, ‖angFT (cplx χ) ζ‖ ≤ CG * (1 + ‖ζ‖) ^ (-N)) →
    ∀ (S : Finset (Fin d → ℤ)), (∀ n ∈ S, ‖lat L n‖ ≤ K) → ∀ (c : (Fin d → ℤ) → ℂ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ}, DensityRatio f Cr Mr → 0 < cf →
    (∀ ω, cf * (1 + ‖ω‖) ^ (-(2 * β)) ≤ f ω) → (∀ ω, f ω ≤ Cf * (1 + ‖ω‖) ^ (-(2 * β))) →
      ∫⁻ ω, ENNReal.ofReal (f ω) *
          ‖lprM t u (tvComb χ L S (tvCoef f χ L c)) ω - angFT (tvComb χ L S (tvCoef f χ L c)) ω‖ₑ ^ 2 ≤
        ENNReal.ofReal ((2 : ℝ) ^ (2 * β) / (c₀ * cf) *
          (Cf * max (CW + 1) (CW ^ (m + 2) * ((m : ℝ) + 3)) ^ 2 * (∫ x, χ x ^ 2) * L ^ d *
              ballRpowConst (EuclideanSpace ℝ (Fin d)) (2 * (m : ℝ) + 2 - 2 * β) *
              ((h * K) ^ (2 * m + 2) * lam ^ (2 * (m : ℝ) + 2 + d) * K ^ (2 * (d : ℝ))) +
            (2 * 3 ^ d * dyadicSum d β * Cf * C₀ * CW * L ^ d +
              (L / Real.pi + 1) ^ d *
                (2 * Cf * CG ^ 2 * ((2 : ℝ) ^ N) ^ 2 * decayConst (EuclideanSpace ℝ (Fin d)) N)) *
              lam ^ (-(2 * β))) * ∑ n ∈ S, ‖c n‖ ^ 2) := by
  obtain ⟨C₀, hC₀, hb⟩ := close_b_ratio.{u} (d := d)
  obtain ⟨c₀, hc₀, hsum⟩ := sum_tvCoef_sq_le hχ hne hCr
  refine ⟨C₀, c₀, hC₀, hc₀, fun t u K₁ h CW κ m hW hd a0 L hL h1 hsupp hK₁ K lam β cf Cf CG N hK hlam
    hΩh hβ hβm hN hGb S hS c f hf hcf hfl hfu => ?_⟩
  have hβ0 : 0 ≤ β := by have : (0 : ℝ) ≤ d := by positivity
                         linarith
  refine (hb t u K₁ h CW κ m hW hd a0 hL hχ.smooth.continuous h1 hsupp hK₁
    hχ.cplx.continuous_angFT.measurable hK hlam hΩh hβ hβm hN hGb S (tvCoef f χ L c) hS
    (card_lat_le_rpow hL hK hS) (hsum f hf hcf hβ0 hfl hK S hS c) hf.meas (fun ω => (hf.pos ω).le)
    hfu).trans (le_of_eq ?_)
  congr 1; ring

end Cube

end GaussianLean.Taper
