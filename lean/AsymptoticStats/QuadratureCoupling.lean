import Mathlib
import AsymptoticStats.ProbLimits
/-!
# `lem:quadcoup`: coupling of the quadrature estimator with the continuous-path estimator

Abstract form of Lemma `lem:quadcoup` (Section `sec:quad` of the MLE-jets paper). For each `N` we are given, on a
probability space `(Ω N, P N)`, a finite family of complex random variables `X_k` (continuous-path coefficients)
and `E_k = X^T_k - X_k` (quadrature errors), `k ∈ κ N` (the frequency set `𝒦_N`), regressors `a_i(k)` and
normalisations `B₀(k) > 0`. With `H_N = Σ_k a(k) a(k)ᵀ` (`quadGram`), `D_N = diag H_N`, the estimators are
`μ̂ = H_N⁻¹ Σ_k a(k) |X_k|²/B₀(k)` and `μ̂^T = H_N⁻¹ Σ_k a(k) |X_k + E_k|²/B₀(k)` (`quadEst`).

`quadcoup`: if `‖(D^{-1/2} H D^{-1/2})⁻¹‖ = O(1)` (entrywise, eventually), the size bounds `quad-eq:sizes` hold,
the cross terms satisfy `E|Σ_k c_k conj(X_k) E_k|² ≤ η_N Σ_k |c_k|² v_k` for all complex `c`, and
(i) `D_ii^{-1/2} Σ_k |k|^{2β-γ_i} e_k² → 0`, (ii) `η_N D_ii⁻¹ Σ_k |k|^{2β-2γ_i} → 0`,
then `D_ii^{1/2}(μ̂^T - μ̂)_i → 0` in probability for every `i`.

Departure from the paper's statement: the hypothesis `E(E_k | Y) = 0` is not needed once the cross-term bound is
stated for the second moment `E|Σ c_k conj(X_k) E_k|²` (as in `lem:quadleak`); the centring is what makes that
bound hold, and it is used in `QuadLeak`. The invertibility of `H_N` is not needed either (Lean's `⁻¹` is total,
and the identity `D^{1/2} H⁻¹ = (D^{-1/2} H D^{-1/2})⁻¹ D^{-1/2}` holds unconditionally).
-/

open MeasureTheory Filter AsymptoticStats Matrix
open scoped Topology ComplexConjugate ENNReal

set_option linter.unusedSectionVars false

namespace AsymptoticStats

section Defs

variable {κ : Type*} [Fintype κ] {m : ℕ}

/-- `H = Σ_k a(k) a(k)ᵀ`. -/
def quadGram (a : Fin m → κ → ℝ) : Matrix (Fin m) (Fin m) ℝ := fun i j => ∑ k, a i k * a j k

/-- The estimator `H⁻¹ Σ_k a(k) |Z_k|² / B₀(k)` computed from coefficients `Z`. -/
noncomputable def quadEst (a : Fin m → κ → ℝ) (B0 : κ → ℝ) (Z : κ → ℂ) : Fin m → ℝ :=
  (quadGram a)⁻¹ *ᵥ fun i => ∑ k, a i k * ‖Z k‖ ^ 2 / B0 k

/-- The normalised Gram matrix `D^{-1/2} H D^{-1/2}`, `D = diag H`. -/
noncomputable def quadNormGram (a : Fin m → κ → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  diagonal (fun i => (Real.sqrt (quadGram a i i))⁻¹) * quadGram a *
    diagonal (fun i => (Real.sqrt (quadGram a i i))⁻¹)

/-- `D^{1/2} H⁻¹ w = (D^{-1/2} H D^{-1/2})⁻¹ (D^{-1/2} w)` when `D > 0`. -/
lemma sqrt_mul_inv_mulVec (a : Fin m → κ → ℝ) (hD : ∀ i, 0 < quadGram a i i) (w : Fin m → ℝ) (i : Fin m) :
    Real.sqrt (quadGram a i i) * ((quadGram a)⁻¹ *ᵥ w) i =
      ((quadNormGram a)⁻¹ *ᵥ fun j => (Real.sqrt (quadGram a j j))⁻¹ * w j) i := by
  set Dm := diagonal (fun i => (Real.sqrt (quadGram a i i))⁻¹)
  set Dp := diagonal (fun i => Real.sqrt (quadGram a i i))
  have hne : ∀ i, Real.sqrt (quadGram a i i) ≠ 0 := fun i => (Real.sqrt_pos.2 (hD i)).ne'
  have hDm : Dm⁻¹ = Dp := by
    refine inv_eq_left_inv ?_
    simp only [Dp, Dm, diagonal_mul_diagonal]
    rw [← diagonal_one]; congr 1; funext j; exact mul_inv_cancel₀ (hne j)
  have hpm : Dp * Dm = 1 := by
    simp only [Dp, Dm, diagonal_mul_diagonal]
    rw [← diagonal_one]; congr 1; funext j; exact mul_inv_cancel₀ (hne j)
  have hinv : (quadNormGram a)⁻¹ = Dp * (quadGram a)⁻¹ * Dp := by
    simp only [quadNormGram]
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, ← hDm, ← Matrix.mul_assoc]
  have hw : (fun j => (Real.sqrt (quadGram a j j))⁻¹ * w j) = Dm *ᵥ w := by
    funext j; simp [Dm, mulVec_diagonal]
  rw [hw, hinv, mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, hpm, Matrix.mul_one, ← mulVec_mulVec]
  simp [Dp, mulVec_diagonal]

end Defs

/-! ### Markov's inequality in the `ConvP` form -/

section Markov

variable {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] {P : ∀ N, Measure (Ω N)}

/-- **Markov**: if `E|Xₙ| ≤ bₙ → 0` (eventually, as a lower integral) then `Xₙ = o_P(1)`. -/
theorem convP_of_lintegral_abs_le {X : ∀ N, Ω N → ℝ} (hm : ∀ N, AEMeasurable (X N) (P N)) {b : ℕ → ℝ}
    (hb : Tendsto b atTop (𝓝 0))
    (h : ∀ᶠ N in atTop, ∫⁻ ω, ENNReal.ofReal |X N ω| ∂P N ≤ ENNReal.ofReal (b N)) : ConvP P X := by
  intro ε hε
  have hε0 : ENNReal.ofReal ε ≠ 0 := (ENNReal.ofReal_pos.2 hε).ne'
  have hlim : Tendsto (fun N => ENNReal.ofReal (b N) / ENNReal.ofReal ε) atTop (𝓝 0) := by
    have := ENNReal.tendsto_ofReal hb
    rw [ENNReal.ofReal_zero] at this
    simpa using ENNReal.Tendsto.div_const this (Or.inr hε0)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [h] with N hN
  refine le_trans (measure_mono fun ω (hω : ε ≤ |X N ω|) => ?_)
    (le_trans (meas_ge_le_lintegral_div (by fun_prop) hε0 ENNReal.ofReal_ne_top)
      (ENNReal.div_le_div_right hN _))
  exact ENNReal.ofReal_le_ofReal hω

/-- **Chebyshev**: if `E Xₙ² ≤ bₙ → 0` (eventually, as a lower integral) then `Xₙ = o_P(1)`. -/
theorem convP_of_lintegral_sq_le {X : ∀ N, Ω N → ℝ} (hm : ∀ N, AEMeasurable (X N) (P N)) {b : ℕ → ℝ}
    (hb : Tendsto b atTop (𝓝 0))
    (h : ∀ᶠ N in atTop, ∫⁻ ω, ENNReal.ofReal (X N ω ^ 2) ∂P N ≤ ENNReal.ofReal (b N)) : ConvP P X := by
  refine ConvP.of_lintegral_sq hm ?_
  have := ENNReal.tendsto_ofReal hb
  rw [ENNReal.ofReal_zero] at this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds this
    (Eventually.of_forall fun _ => zero_le) h

end Markov

/-! ### The coupling lemma -/

section Coupling

variable {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] {P : ∀ N, Measure (Ω N)}
  [∀ N, IsProbabilityMeasure (P N)] {κ : ℕ → Type*} [∀ N, Fintype (κ N)] {m : ℕ}

lemma normSq_add_sub_normSq (x e : ℂ) : ‖x + e‖ ^ 2 - ‖x‖ ^ 2 = ‖e‖ ^ 2 + 2 * (conj x * e).re := by
  rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.normSq_add]
  have : (x * conj e).re = (conj x * e).re := by simp [Complex.mul_re]
  rw [this]; ring

/-- **`lem:quadcoup`** (abstract form). Notation: `X N k`, `E N k` are the coefficients and errors, `a N i k` the
regressors, `B0 N k` the normalisations, `nk N k = |k|`, `v_k = E|X_k|²`, `e_k² = E|E_k|²`; `Ca, cB, Cv` are the
constants of `quad-eq:sizes`, `M` the bound on the entries of `(D^{-1/2} H D^{-1/2})⁻¹`, `η` the cross-term
constants. Conclusion: `D_{N,ii}^{1/2} (μ̂^T_N - μ̂_N)_i → 0` in probability, for every `i`. -/
theorem quadcoup (X E : ∀ N, κ N → Ω N → ℂ) (a : ∀ N, Fin m → κ N → ℝ) (B0 nk : ∀ N, κ N → ℝ)
    (β : ℝ) (γ : Fin m → ℝ) (Ca cB Cv M : ℝ) (η : ℕ → ℝ)
    -- measurability and integrability of the random variables
    (hXm : ∀ N k, AEStronglyMeasurable (X N k) (P N)) (hEm : ∀ N k, AEStronglyMeasurable (E N k) (P N))
    (hEi : ∀ N k, Integrable (fun ω => ‖E N k ω‖ ^ 2) (P N))
    (hXEi : ∀ N k, Integrable (fun ω => ‖X N k ω * E N k ω‖ ^ 2) (P N))
    -- the Gram matrix: positive diagonal, bounded inverse of the normalised Gram matrix
    (hD : ∀ N i, 0 < quadGram (a N) i i)
    (hHt : ∀ᶠ N in atTop, ∀ i j, |(quadNormGram (a N))⁻¹ i j| ≤ M)
    -- the size bounds `quad-eq:sizes`
    (hnk : ∀ N k, 0 < nk N k) (hcB : 0 < cB)
    (hv : ∀ N k, ∫ ω, ‖X N k ω‖ ^ 2 ∂P N ≤ Cv * nk N k ^ (-2 * β))
    (hB0 : ∀ N k, cB * nk N k ^ (-2 * β) ≤ B0 N k)
    (ha : ∀ N i k, |a N i k| ≤ Ca * nk N k ^ (-γ i))
    -- the cross-term bound of `lem:quadleak`
    (hη0 : ∀ N, 0 ≤ η N)
    (hcross : ∀ N (c : κ N → ℂ), ∫ ω, ‖∑ k, c k * conj (X N k ω) * E N k ω‖ ^ 2 ∂P N ≤
      η N * ∑ k, ‖c k‖ ^ 2 * ∫ ω, ‖X N k ω‖ ^ 2 ∂P N)
    -- conditions (i) and (ii)
    (hi : ∀ i, Tendsto (fun N => (Real.sqrt (quadGram (a N) i i))⁻¹ *
      ∑ k, nk N k ^ (2 * β - γ i) * ∫ ω, ‖E N k ω‖ ^ 2 ∂P N) atTop (𝓝 0))
    (hii : ∀ i, Tendsto (fun N => η N * (quadGram (a N) i i)⁻¹ * ∑ k, nk N k ^ (2 * β - 2 * γ i))
      atTop (𝓝 0)) (i : Fin m) :
    ConvP P (fun N ω => Real.sqrt (quadGram (a N) i i) *
      (quadEst (a N) (B0 N) (fun k => X N k ω + E N k ω) i - quadEst (a N) (B0 N) (fun k => X N k ω) i)) := by
  -- notation
  set D : ∀ N, Fin m → ℝ := fun N j => quadGram (a N) j j with hDdef
  have hB0pos : ∀ N k, 0 < B0 N k := fun N k =>
    lt_of_lt_of_le (mul_pos hcB (Real.rpow_pos_of_pos (hnk N k) _)) (hB0 N k)
  -- the two parts of `δ`
  let A : ∀ N, Fin m → Ω N → ℝ := fun N j ω =>
    (Real.sqrt (D N j))⁻¹ * ∑ k, a N j k * ‖E N k ω‖ ^ 2 / B0 N k
  let c : ∀ N, Fin m → κ N → ℂ := fun N j k => (((Real.sqrt (D N j))⁻¹ * a N j k / B0 N k : ℝ) : ℂ)
  let Bt : ∀ N, Fin m → Ω N → ℝ := fun N j ω =>
    2 * (∑ k, c N j k * conj (X N k ω) * E N k ω).re
  -- the difference of the estimators
  have hdiff : ∀ N ω, Real.sqrt (D N i) *
      (quadEst (a N) (B0 N) (fun k => X N k ω + E N k ω) i - quadEst (a N) (B0 N) (fun k => X N k ω) i) =
      ((quadNormGram (a N))⁻¹ *ᵥ fun j => A N j ω + Bt N j ω) i := by
    intro N ω
    simp only [quadEst]
    rw [← Pi.sub_apply, ← mulVec_sub, sqrt_mul_inv_mulVec (a N) (hD N)]
    congr 2; funext j
    simp only [Pi.sub_apply, A, Bt, c, hDdef, Complex.re_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_assoc, Complex.re_ofReal_mul]
    have := normSq_add_sub_normSq (X N k ω) (E N k ω)
    linear_combination ((Real.sqrt (quadGram (a N) j j))⁻¹ * a N j k / B0 N k) * this
  -- measurability
  have hAm : ∀ j N, AEMeasurable (A N j) (P N) := fun j N => by
    refine (AEStronglyMeasurable.const_mul ?_ _).aemeasurable
    refine Finset.aestronglyMeasurable_fun_sum _ fun k _ => ?_
    exact ((continuous_const.mul (continuous_norm.pow 2)).div_const _).comp_aestronglyMeasurable (hEm N k)
  have hBm : ∀ j N, AEMeasurable (Bt N j) (P N) := fun j N => by
    refine (AEStronglyMeasurable.const_mul ?_ _).aemeasurable
    refine Complex.continuous_re.comp_aestronglyMeasurable ?_
    refine Finset.aestronglyMeasurable_fun_sum _ fun k _ => ?_
    exact ((continuous_const.mul Complex.continuous_conj).comp_aestronglyMeasurable (hXm N k)).mul (hEm N k)
  -- size bound for `|a|/B0`
  have hsize : ∀ N j k, |a N j k| / B0 N k ≤ Ca / cB * nk N k ^ (2 * β - γ j) := by
    intro N j k
    have hp : 0 < nk N k ^ (-2 * β) := Real.rpow_pos_of_pos (hnk N k) _
    rw [div_le_iff₀ (hB0pos N k)]
    calc |a N j k| ≤ Ca * nk N k ^ (-γ j) := ha N j k
      _ = Ca / cB * nk N k ^ (2 * β - γ j) * (cB * nk N k ^ (-2 * β)) := by
          rw [show 2 * β - γ j = -γ j - (-2 * β) by ring, Real.rpow_sub (hnk N k)]
          have := hp.ne'; have := hcB.ne'
          field_simp
          rw [mul_div_assoc, div_self (Real.rpow_pos_of_pos (hnk N k) _).ne', mul_one]
      _ ≤ Ca / cB * nk N k ^ (2 * β - γ j) * B0 N k := by
          refine mul_le_mul_of_nonneg_left (hB0 N k) ?_
          have : 0 ≤ Ca := by
            by_contra hC; push Not at hC
            have := ha N j k
            have : Ca * nk N k ^ (-γ j) < 0 := mul_neg_of_neg_of_pos hC (Real.rpow_pos_of_pos (hnk N k) _)
            linarith [abs_nonneg (a N j k)]
          exact mul_nonneg (div_nonneg this hcB.le) (Real.rpow_nonneg (hnk N k).le _)
  -- `A_j → 0` in probability (Markov)
  have hA : ∀ j, ConvP P (A · j) := by
    intro j
    refine convP_of_lintegral_abs_le (hAm j) (b := fun N => Ca / cB * ((Real.sqrt (D N j))⁻¹ *
      ∑ k, nk N k ^ (2 * β - γ j) * ∫ ω, ‖E N k ω‖ ^ 2 ∂P N)) (by simpa using (hi j).const_mul (Ca / cB))
      (Eventually.of_forall fun N => ?_)
    set F : Ω N → ℝ := fun ω => ∑ k, (Real.sqrt (D N j))⁻¹ * (|a N j k| / B0 N k) * ‖E N k ω‖ ^ 2
    have hFi : Integrable F (P N) := integrable_finsetSum _ fun k _ => (hEi N k).const_mul _
    have hle : ∀ ω, |A N j ω| ≤ F ω := by
      intro ω
      simp only [A, F]
      rw [abs_mul, abs_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _))]
      refine le_trans (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
        (inv_nonneg.2 (Real.sqrt_nonneg _))) ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => le_of_eq ?_
      rw [abs_div, abs_mul, abs_of_pos (hB0pos N k), abs_of_nonneg (sq_nonneg ‖E N k ω‖)]; ring
    calc ∫⁻ ω, ENNReal.ofReal |A N j ω| ∂P N ≤ ∫⁻ ω, ENNReal.ofReal (F ω) ∂P N :=
          lintegral_mono fun ω => ENNReal.ofReal_le_ofReal (hle ω)
      _ = ENNReal.ofReal (∫ ω, F ω ∂P N) :=
          (ofReal_integral_eq_lintegral_ofReal hFi (Eventually.of_forall fun ω =>
            le_trans (abs_nonneg _) (hle ω))).symm
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          simp only [F]
          rw [integral_finsetSum _ fun k _ => (hEi N k).const_mul _, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_le_sum fun k _ => ?_
          rw [integral_const_mul]
          have he : 0 ≤ ∫ ω, ‖E N k ω‖ ^ 2 ∂P N := integral_nonneg fun _ => sq_nonneg _
          have hs := hsize N j k
          have hq : 0 ≤ (Real.sqrt (D N j))⁻¹ := inv_nonneg.2 (Real.sqrt_nonneg _)
          calc (Real.sqrt (D N j))⁻¹ * (|a N j k| / B0 N k) * ∫ ω, ‖E N k ω‖ ^ 2 ∂P N
              ≤ (Real.sqrt (D N j))⁻¹ * (Ca / cB * nk N k ^ (2 * β - γ j)) * ∫ ω, ‖E N k ω‖ ^ 2 ∂P N :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs hq) he
            _ = _ := by ring
  -- `Bt_j → 0` in probability (Chebyshev)
  have hB : ∀ j, ConvP P (Bt · j) := by
    intro j
    have hlim := (hii j).const_mul (4 * (Ca / cB) ^ 2 * Cv)
    rw [mul_zero] at hlim
    refine convP_of_lintegral_sq_le (hBm j) hlim (Eventually.of_forall fun N => ?_)
    set G : Ω N → ℝ := fun ω => ‖∑ k, c N j k * conj (X N k ω) * E N k ω‖ ^ 2
    have hGi : Integrable G (P N) := by
      have hsum : Integrable (fun ω => (Fintype.card (κ N) : ℝ) *
          ∑ k, ‖c N j k‖ ^ 2 * ‖X N k ω * E N k ω‖ ^ 2) (P N) :=
        (integrable_finsetSum _ fun k _ => (hXEi N k).const_mul _).const_mul _
      refine hsum.mono' ?_ (Eventually.of_forall fun ω => ?_)
      · refine (Finset.aestronglyMeasurable_fun_sum _ fun k _ => ?_).norm.pow 2
        exact ((continuous_const.mul Complex.continuous_conj).comp_aestronglyMeasurable (hXm N k)).mul
          (hEm N k)
      · simp only [G]
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        refine le_trans (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2) ?_
        refine le_trans (sq_sum_le_card_mul_sum_sq (s := Finset.univ)) ?_
        rw [Finset.card_univ]
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => le_of_eq ?_) (Nat.cast_nonneg _)
        rw [norm_mul, norm_mul, Complex.norm_conj, norm_mul, mul_pow, mul_pow, mul_pow]; ring
    have hle : ∀ ω, Bt N j ω ^ 2 ≤ 4 * G ω := by
      intro ω
      simp only [Bt, G]
      have := Complex.abs_re_le_norm (∑ k, c N j k * conj (X N k ω) * E N k ω)
      have h2 : (∑ k, c N j k * conj (X N k ω) * E N k ω).re ^ 2 ≤
          ‖∑ k, c N j k * conj (X N k ω) * E N k ω‖ ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) this 2
      nlinarith
    have hcv : ∑ k, ‖c N j k‖ ^ 2 * ∫ ω, ‖X N k ω‖ ^ 2 ∂P N ≤
        (Ca / cB) ^ 2 * Cv * ((D N j)⁻¹ * ∑ k, nk N k ^ (2 * β - 2 * γ j)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      have hn := hnk N k
      have hck : ‖c N j k‖ ^ 2 = (D N j)⁻¹ * (|a N j k| / B0 N k) ^ 2 := by
        simp only [c, Complex.norm_real, Real.norm_eq_abs, sq_abs]
        rw [mul_div_assoc, mul_pow, inv_pow, Real.sq_sqrt (hD N j).le, div_pow, div_pow, sq_abs]
      rw [hck]
      have hs := hsize N j k
      have h0 : 0 ≤ |a N j k| / B0 N k := div_nonneg (abs_nonneg _) (hB0pos N k).le
      have hs2 : (|a N j k| / B0 N k) ^ 2 ≤ (Ca / cB * nk N k ^ (2 * β - γ j)) ^ 2 :=
        pow_le_pow_left₀ h0 hs 2
      have hvk := hv N k
      have hvk0 : 0 ≤ ∫ ω, ‖X N k ω‖ ^ 2 ∂P N := integral_nonneg fun _ => sq_nonneg _
      have hDi : 0 ≤ (D N j)⁻¹ := inv_nonneg.2 (hD N j).le
      have hprod : (Ca / cB * nk N k ^ (2 * β - γ j)) ^ 2 * (Cv * nk N k ^ (-2 * β)) =
          (Ca / cB) ^ 2 * Cv * nk N k ^ (2 * β - 2 * γ j) := by
        calc (Ca / cB * nk N k ^ (2 * β - γ j)) ^ 2 * (Cv * nk N k ^ (-2 * β))
            = (Ca / cB) ^ 2 * Cv * (nk N k ^ (2 * β - γ j) * nk N k ^ (2 * β - γ j) * nk N k ^ (-2 * β)) := by
              ring
          _ = _ := by
              rw [← Real.rpow_add hn, ← Real.rpow_add hn,
                show 2 * β - γ j + (2 * β - γ j) + -2 * β = 2 * β - 2 * γ j by ring]
      calc (D N j)⁻¹ * (|a N j k| / B0 N k) ^ 2 * ∫ ω, ‖X N k ω‖ ^ 2 ∂P N
          ≤ (D N j)⁻¹ * (Ca / cB * nk N k ^ (2 * β - γ j)) ^ 2 * (Cv * nk N k ^ (-2 * β)) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left hs2 hDi) hvk hvk0 ?_
            exact mul_nonneg hDi (sq_nonneg _)
        _ = _ := by rw [mul_assoc, hprod]; ring
    calc ∫⁻ ω, ENNReal.ofReal (Bt N j ω ^ 2) ∂P N ≤ ∫⁻ ω, ENNReal.ofReal (4 * G ω) ∂P N :=
          lintegral_mono fun ω => ENNReal.ofReal_le_ofReal (hle ω)
      _ = ENNReal.ofReal (∫ ω, 4 * G ω ∂P N) :=
          (ofReal_integral_eq_lintegral_ofReal (hGi.const_mul 4) (Eventually.of_forall fun ω =>
            mul_nonneg (by norm_num) (sq_nonneg _))).symm
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [integral_const_mul]
          have h1 := hcross N (c N j)
          have h2 := mul_le_mul_of_nonneg_left hcv (hη0 N)
          have : 4 * ∫ ω, G ω ∂P N ≤ 4 * (η N * ((Ca / cB) ^ 2 * Cv *
              ((D N j)⁻¹ * ∑ k, nk N k ^ (2 * β - 2 * γ j)))) := by
            simp only [G]; linarith
          refine this.trans_eq ?_
          simp only [hDdef]; ring
  -- conclusion
  have hsum : ConvP P (fun N ω => M * ∑ j, |A N j ω + Bt N j ω|) :=
    (ConvP.sum Finset.univ fun j _ => ((hA j).add (hB j)).abs).const_mul M
  refine hsum.of_abs_le_ae ?_
  filter_upwards [hHt] with N hN
  refine Eventually.of_forall fun ω => ?_
  rw [hdiff N ω]
  have hM : 0 ≤ M := le_trans (abs_nonneg _) (hN i i)
  rw [abs_of_nonneg (mul_nonneg hM (Finset.sum_nonneg fun _ _ => abs_nonneg _))]
  simp only [mulVec, dotProduct]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (hN i j) (abs_nonneg _)

end Coupling

end AsymptoticStats
