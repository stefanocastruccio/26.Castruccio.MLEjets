import Mathlib
import GaussianLean.Densities.LoewnerBrackets

/-!
# The far-region bound `prop:far` of the MLE-jets paper

* `prop_far`: the bound `eq:far-main`, from (FR1), (FR3) and the affinity bound of `lem:nlaffinity` (an explicit hypothesis).
  The general Markov and Loewner-bracket steps are in `GaussianLean.Densities.LoewnerBrackets`.
-/

namespace GaussianLean

open MeasureTheory Real Matrix
open scoped ENNReal

/-- **Far-region bound** (`prop:far`, inequality `eq:far-main`), for `Y ~ N(0, Σ)` on `ℝⁿ` with Lebesgue densities.

Setting: parameters `θ ∈ Θfar` with covariances `Sig θ` are covered by the cubes `Q ∈ s` (`𝒩ₙ = #s ≥ 1`); (FR1) brackets
`Sm Q ≤ Sig θ ≤ Sp Q` on each cube and `Sp Q ≤ e^δ Sm Q`, and `|x_k(f⁺_Q) - x_k(p_Q)| ≤ δ'` (`xp`, `xc`); (FR3)
`∑_k min{x_k(p_Q)², 1} ≥ c₀ m / L²`, `m = 2 #𝒦`. The event `sup_θ L_n(θ) ≥ -t` is written `sup_θ φ_θ ≥ e^{-t} φ₀`
(densities are positive, so this is the same event).

Named hypothesis `hAff` (**affinity bound**, `lem:nlaffinity` combined with the monotonicity of the Hellinger affinity under
the linear map `Y ↦ 𝐗` [Le Cam–Yang]): the Hellinger affinity `∫ (φ₀ φ_{Σ⁺_Q})^{1/2}` is at most
`exp{-(c_A ∑_k min{x_k(f⁺_Q)², 1} - C_A m ε̄²)}`. It is assumed: the Ostrowski/affinity algebra is in `Ostrowski.lean`, but
the Gaussian affinity formula and its monotonicity under linear maps are not in Mathlib (no density for
`multivariateGaussian`). -/
theorem prop_far_slack {Θ ι κ : Type*} (s : Finset ι) (hs : s.Nonempty) (Θfar : Set Θ) (cube : ι → Set Θ)
    (hcover : ∀ θ ∈ Θfar, ∃ Q ∈ s, θ ∈ cube Q)
    (S₀ : Matrix (Fin n) (Fin n) ℝ) (Sig : Θ → Matrix (Fin n) (Fin n) ℝ) (Sm Sp : ι → Matrix (Fin n) (Fin n) ℝ)
    (hSig : ∀ θ, (Sig θ).PosDef) (hSm : ∀ Q, (Sm Q).PosDef) (hSp : ∀ Q, (Sp Q).PosDef)
    (δ δ' cA CA εbar c₀ L t R : ℝ) (hcA : 0 ≤ cA)
    (hbr1 : ∀ Q ∈ s, ∀ θ ∈ cube Q, (Sig θ - Sm Q).PosSemidef)
    (hbr2 : ∀ Q ∈ s, ∀ θ ∈ cube Q, (Sp Q - Sig θ).PosSemidef)
    (hbrδ : ∀ Q ∈ s, (exp δ • Sm Q - Sp Q).PosSemidef)
    (K : Finset κ) (xp xc : ι → κ → ℝ) (hδ' : ∀ Q ∈ s, ∀ k ∈ K, |xp Q k - xc Q k| ≤ δ')
    (hsep : ∀ Q ∈ s, c₀ * (2 * K.card) / L ^ 2 ≤ ∑ k ∈ K, min (xc Q k ^ 2) 1)
    (hAff : ∀ Q ∈ s, ∫⁻ x, (ENNReal.ofReal (gaussDens S₀ x) * ENNReal.ofReal (gaussDens (Sp Q) x)) ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal (exp (-(cA * ∑ k ∈ K, min (xp Q k ^ 2) 1 - CA * (2 * K.card) * εbar ^ 2 - R)))) :
    volume.withDensity (fun x => ENNReal.ofReal (gaussDens S₀ x))
        {x | ENNReal.ofReal (exp (-t)) * ENNReal.ofReal (gaussDens S₀ x) ≤
          ⨆ θ ∈ Θfar, ENNReal.ofReal (gaussDens (Sig θ) x)} ≤
      ENNReal.ofReal (s.card * exp (t / 2 + n * δ / 4 + cA * (2 * K.card) * δ' + CA * (2 * K.card) * εbar ^ 2
        - cA * c₀ * (2 * K.card) / L ^ 2 + R)) := by
  set m : ℝ := 2 * K.card
  set Kc : ℝ≥0∞ := ENNReal.ofReal (exp (n * δ / 2))
  have hmeas : ∀ T : Matrix (Fin n) (Fin n) ℝ, Measurable fun x => ENNReal.ofReal (gaussDens T x) := by
    intro T; unfold gaussDens; fun_prop
  -- the brackets on each cube
  have hbr : ∀ Q ∈ s, ∀ θ ∈ cube Q, ∀ x, ENNReal.ofReal (gaussDens (Sig θ) x) ≤
      Kc * ENNReal.ofReal (gaussDens (Sp Q) x) := by
    intro Q hQ θ hθ x
    have h1 := gaussDens_le_bracket (hSm Q) (hSig θ) (hSp Q) (hbr1 Q hQ θ hθ) (hbr2 Q hQ θ hθ) x
    have h2 := det_ratio_le (hSm Q) (hSp Q) (hbrδ Q hQ)
    have hg : 0 ≤ gaussDens (Sp Q) x := by
      unfold gaussDens
      have := rpow_nonneg (hSp Q).det_pos.le (-(1 : ℝ) / 2)
      positivity
    rw [← ENNReal.ofReal_mul (exp_pos _).le]
    exact ENNReal.ofReal_le_ofReal (h1.trans (by gcongr))
  have hmain := far_markov_union volume s hs Θfar cube hcover (hmeas S₀) (fun θ x => ENNReal.ofReal
    (gaussDens (Sig θ) x)) (fun Q x => ENNReal.ofReal (gaussDens (Sp Q) x)) (fun Q => hmeas _) Kc hbr t
  refine hmain.trans ?_
  -- each term
  set E := t / 2 + n * δ / 4 + cA * m * δ' + CA * m * εbar ^ 2 - cA * c₀ * m / L ^ 2 + R
  have hterm : ∀ Q ∈ s, ENNReal.ofReal (exp (t / 2)) * Kc ^ (1 / 2 : ℝ) *
      ∫⁻ x, (ENNReal.ofReal (gaussDens S₀ x) * ENNReal.ofReal (gaussDens (Sp Q) x)) ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal (exp E) := by
    intro Q hQ
    have hK : Kc ^ (1 / 2 : ℝ) = ENNReal.ofReal (exp (n * δ / 4)) := by
      rw [ENNReal.ofReal_rpow_of_nonneg (exp_pos _).le (by norm_num), ← exp_mul]; ring_nf
    -- lower bound on the sum
    have hsum : ∑ k ∈ K, min (xc Q k ^ 2) 1 - m * δ' ≤ ∑ k ∈ K, min (xp Q k ^ 2) 1 := by
      have : ∀ k ∈ K, min (xc Q k ^ 2) 1 - 2 * δ' ≤ min (xp Q k ^ 2) 1 := by
        intro k hk
        have h1 := abs_min_sq_one_sub_le (xp Q k) (xc Q k)
        have h2 := hδ' Q hQ k hk
        rw [abs_le] at h1; linarith
      have := Finset.sum_le_sum this
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at this
      simp only [m]; linarith
    have hexp : -(cA * ∑ k ∈ K, min (xp Q k ^ 2) 1 - CA * m * εbar ^ 2 - R) ≤
        cA * m * δ' + CA * m * εbar ^ 2 - cA * c₀ * m / L ^ 2 + R := by
      have h3 := hsep Q hQ
      have : cA * (c₀ * m / L ^ 2) ≤ cA * ∑ k ∈ K, min (xp Q k ^ 2) 1 + cA * (m * δ') := by
        rw [← mul_add]; exact mul_le_mul_of_nonneg_left (by linarith) hcA
      have e : cA * c₀ * m / L ^ 2 = cA * (c₀ * m / L ^ 2) := by ring
      rw [e]; linarith
    calc ENNReal.ofReal (exp (t / 2)) * Kc ^ (1 / 2 : ℝ) *
          ∫⁻ x, (ENNReal.ofReal (gaussDens S₀ x) * ENNReal.ofReal (gaussDens (Sp Q) x)) ^ (1 / 2 : ℝ)
        ≤ ENNReal.ofReal (exp (t / 2)) * ENNReal.ofReal (exp (n * δ / 4)) *
          ENNReal.ofReal (exp (cA * m * δ' + CA * m * εbar ^ 2 - cA * c₀ * m / L ^ 2 + R)) := by
          rw [hK]; gcongr
          exact (hAff Q hQ).trans (ENNReal.ofReal_le_ofReal (exp_le_exp.2 hexp))
      _ = ENNReal.ofReal (exp E) := by
          rw [← ENNReal.ofReal_mul (exp_pos _).le, ← ENNReal.ofReal_mul (mul_pos (exp_pos _) (exp_pos _)).le, ← exp_add,
            ← exp_add]
          congr 2; simp only [E]; ring
  calc ∑ Q ∈ s, ENNReal.ofReal (exp (t / 2)) * Kc ^ (1 / 2 : ℝ) *
        ∫⁻ x, (ENNReal.ofReal (gaussDens S₀ x) * ENNReal.ofReal (gaussDens (Sp Q) x)) ^ (1 / 2 : ℝ)
      ≤ ∑ _Q ∈ s, ENNReal.ofReal (exp E) := Finset.sum_le_sum hterm
    _ = ENNReal.ofReal (s.card * exp E) := by
        rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

/-- **Far-region bound** (`prop:far`, inequality `eq:far-main`): `prop_far_slack` with `R = 0`. -/
theorem prop_far {Θ ι κ : Type*} (s : Finset ι) (hs : s.Nonempty) (Θfar : Set Θ) (cube : ι → Set Θ)
    (hcover : ∀ θ ∈ Θfar, ∃ Q ∈ s, θ ∈ cube Q)
    (S₀ : Matrix (Fin n) (Fin n) ℝ) (Sig : Θ → Matrix (Fin n) (Fin n) ℝ) (Sm Sp : ι → Matrix (Fin n) (Fin n) ℝ)
    (hSig : ∀ θ, (Sig θ).PosDef) (hSm : ∀ Q, (Sm Q).PosDef) (hSp : ∀ Q, (Sp Q).PosDef)
    (δ δ' cA CA εbar c₀ L t : ℝ) (hcA : 0 ≤ cA)
    (hbr1 : ∀ Q ∈ s, ∀ θ ∈ cube Q, (Sig θ - Sm Q).PosSemidef)
    (hbr2 : ∀ Q ∈ s, ∀ θ ∈ cube Q, (Sp Q - Sig θ).PosSemidef)
    (hbrδ : ∀ Q ∈ s, (exp δ • Sm Q - Sp Q).PosSemidef)
    (K : Finset κ) (xp xc : ι → κ → ℝ) (hδ' : ∀ Q ∈ s, ∀ k ∈ K, |xp Q k - xc Q k| ≤ δ')
    (hsep : ∀ Q ∈ s, c₀ * (2 * K.card) / L ^ 2 ≤ ∑ k ∈ K, min (xc Q k ^ 2) 1)
    (hAff : ∀ Q ∈ s, ∫⁻ x, (ENNReal.ofReal (gaussDens S₀ x) * ENNReal.ofReal (gaussDens (Sp Q) x)) ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal (exp (-(cA * ∑ k ∈ K, min (xp Q k ^ 2) 1 - CA * (2 * K.card) * εbar ^ 2)))) :
    volume.withDensity (fun x => ENNReal.ofReal (gaussDens S₀ x))
        {x | ENNReal.ofReal (exp (-t)) * ENNReal.ofReal (gaussDens S₀ x) ≤
          ⨆ θ ∈ Θfar, ENNReal.ofReal (gaussDens (Sig θ) x)} ≤
      ENNReal.ofReal (s.card * exp (t / 2 + n * δ / 4 + cA * (2 * K.card) * δ' + CA * (2 * K.card) * εbar ^ 2
        - cA * c₀ * (2 * K.card) / L ^ 2)) := by
  have h := prop_far_slack s hs Θfar cube hcover S₀ Sig Sm Sp hSig hSm hSp δ δ' cA CA εbar c₀ L t 0 hcA hbr1 hbr2
    hbrδ K xp xc hδ' hsep (fun Q hQ => by simpa using hAff Q hQ)
  simpa using h

/-- The arithmetic consequences in `prop:far`: with `κₙ = c_A c₀ m/L²`, if `nδ/4 + c_A m δ' + C_A m ε̄² ≤ κₙ/2`, the right
side of `eq:far-main` is at most `𝒩ₙ e^{t/2 - κₙ/2}`, and at `t = κₙ/2` it is at most `𝒩ₙ e^{-κₙ/4}`. -/
theorem far_rhs_le (N n δ δ' cA CA εbar c₀ L m t : ℝ) (hN : 0 ≤ N)
    (h : n * δ / 4 + cA * m * δ' + CA * m * εbar ^ 2 ≤ cA * c₀ * m / L ^ 2 / 2) :
    N * exp (t / 2 + n * δ / 4 + cA * m * δ' + CA * m * εbar ^ 2 - cA * c₀ * m / L ^ 2) ≤
      N * exp (t / 2 - cA * c₀ * m / L ^ 2 / 2) ∧
    N * exp (cA * c₀ * m / L ^ 2 / 2 / 2 + n * δ / 4 + cA * m * δ' + CA * m * εbar ^ 2 - cA * c₀ * m / L ^ 2) ≤
      N * exp (-(cA * c₀ * m / L ^ 2) / 4) := by
  constructor <;> exact mul_le_mul_of_nonneg_left (exp_le_exp.2 (by linarith)) hN

/-- Asymptotic consequence in `prop:far`: if `κₙ → ∞` and `log 𝒩ₙ = o(κₙ)` (`𝒩ₙ ≥ 1`), then `𝒩ₙ e^{-κₙ/4} → 0`. -/
theorem far_tendsto_zero (N κ : ℕ → ℝ) (hN : ∀ k, 1 ≤ N k) (hκ : Filter.Tendsto κ Filter.atTop Filter.atTop)
    (ho : Filter.Tendsto (fun k => log (N k) / κ k) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun k => N k * exp (-κ k / 4)) Filter.atTop (nhds 0) := by
  have hev : ∀ᶠ k in Filter.atTop, N k * exp (-κ k / 4) = exp (κ k * (log (N k) / κ k - 1 / 4)) := by
    filter_upwards [hκ.eventually_gt_atTop 0] with k hk
    rw [show κ k * (log (N k) / κ k - 1 / 4) = log (N k) + (-κ k / 4) by field_simp; ring, exp_add,
      exp_log (lt_of_lt_of_le one_pos (hN k))]
  refine Filter.Tendsto.congr' (Filter.EventuallyEq.symm hev) ?_
  refine tendsto_exp_atBot.comp ?_
  have h2 : Filter.Tendsto (fun k => log (N k) / κ k - 1 / 4) Filter.atTop (nhds (0 - 1 / 4)) :=
    ho.sub tendsto_const_nhds
  exact Filter.Tendsto.atTop_mul_neg (by norm_num) hκ h2

end GaussianLean
