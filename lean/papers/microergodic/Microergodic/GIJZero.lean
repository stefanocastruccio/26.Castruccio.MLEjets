import Mathlib
import Microergodic.GIRates
import GaussianLean.Lattice.Counting
import GaussianLean.Matrices.GramDeviation

/-!
# Theorem `thm:grid`(a): the rate of the leading coordinate, and the case `J = 0`
(paper: `results.tex`, Theorem `thm:grid`(a), "`D_{N,jj} ≍ h^{2γ_j-d}`"; `appendix.tex`, Section `app:grid`,
"Riemann sums": `G_c` is a correlation matrix)

* `normGram_diag`: the diagonal of `H̃ = D^{-1/2}HD^{-1/2}` is `1` where `D_jj > 0`;
* `GcHyp.gridGc_diag`: the diagonal of `G_c` is `1` (it is a positive definite correlation matrix);
* `GridModelPaper.K_eq`: the frequency set of the design is the library's `freqSet` (half lattice, `K₀ ≤ |k| ≤ cπ/h`);
* `GridModelPaper.diag_rate_zero`: `D_{N,00} = #𝒦_N ≥ c h^{-d}` (`a^h_0 ≡ 1`; lower lattice count
  `card_annulus_lower`), the `j = 0` case of the field `diag_rate`;
* for `J = 0` (one basis function, e.g. the Matérn family with known `ν`, `μ_0 = C_ν σ²α^{2ν}`), `H̃_N = 1 = G_c`
  eventually, so `diag_rate` and `normGram_tendsto` are derived (`GridModelPaper.toAnalyticF_J0`), and
  `thm_grid_a_J0` / `grid_pilot_J0` hold under the localization inputs `GridLocInputs` only.
-/

open MeasureTheory ProbabilityTheory Filter Matrix GaussianLean AsymptoticStats Metric
open scoped Real Topology

namespace Microergodic

variable {d J : ℕ}

/-- The diagonal of the normalized Gram matrix is `1` where `D_jj > 0`. -/
lemma normGram_diag {ι : Type*} {p : ℕ} (K : Finset ι) (a : ι → Fin p → ℝ) (j : Fin p)
    (hj : 0 < gramDiag K a j) : normGram K a j j = 1 := by
  rw [normGram_apply', gramOn_apply_diag, Real.mul_self_sqrt hj.le, div_self hj.ne']

namespace GcHyp

variable {e : Fin (J + 1) → Freq d → ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ} {c : ℝ} (H : GcHyp e β γ c)
include H

/-- **The diagonal of `G_c` is `1`.** -/
theorem gridGc_diag (i : Fin (J + 1)) : gridGc e β γ c i i = 1 := by
  have hpos := H.gridGc_posDef.diag_pos (i := i)
  unfold gridGc at hpos ⊢
  by_cases hb : γ i = (d : ℝ) / 2 ∨ γ i = (d : ℝ) / 2
  · rw [ite_eq_left hb, ite_eq_left rfl]
  · rw [ite_eq_right hb] at hpos ⊢
    set I := ∫ u in closedBall (0 : Freq d) (c * π), ‖u‖ ^ (-(2 * γ i)) * gDir e β γ i u ^ 2
    have hI : ∫ u in closedBall (0 : Freq d) (c * π), ‖u‖ ^ (-(γ i + γ i)) * gDir e β γ i u * gDir e β γ i u = I := by
      refine integral_congr_ae (Eventually.of_forall fun u => ?_)
      simp only [show -(γ i + γ i) = -(2 * γ i) by ring, sq, mul_assoc]
    rw [hI, Real.sqrt_mul_self_eq_abs] at hpos ⊢
    rcases lt_trichotomy I 0 with h | h | h
    · rw [abs_of_neg h, div_neg, div_self h.ne] at hpos; linarith
    · rw [h] at hpos; simp at hpos
    · rw [abs_of_pos h, div_self h.ne']

end GcHyp

namespace GridModelPaper

variable {D : GridDesign d J} {f : Freq d → ℝ} {μ : Fin (J + 1) → ℝ} {e : Fin (J + 1) → Freq d → ℝ}
  {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR : ℝ} (M : GridModelPaper D f μ e β γ γR)
include M

/-- The frequency set of the design is the library's half-lattice set `freqSet`. -/
lemma K_eq (N : ℕ) : D.K N = GaussianLean.freqSet d D.L D.K₀ (D.c * π / D.h N) := by
  ext m
  rw [GridDesign.K, mem_freqSet M.design.L_pos, GaussianLean.mem_freqSet M.design.L_pos]
  rfl

/-- `a^h_0 ≡ 1`, so `D_{N,00} = #𝒦_N`. -/
lemma gramDiag_zero (N : ℕ) : gramDiag (D.K N) (D.a N) 0 = (D.K N).card := by
  unfold gramDiag
  rw [Finset.card_eq_sum_ones, Nat.cast_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hB := M.positivity.B0_pos N k
  simp only [GridDesign.a]
  rw [show gridB (D.b 0) D.χ (D.h N) (D.t N) (freqPt D.L k) = D.B0 N k from rfl, div_self hB.ne']
  norm_num

/-- **`D_{N,00} ≥ c h^{-d}`** (the `j = 0` case of `diag_rate`). -/
theorem diag_rate_zero : ∃ c > 0, ∀ᶠ N in atTop,
    c * (if γ 0 < d / 2 then D.h N ^ (2 * γ 0 - d) else Real.log (1 / D.h N)) ≤ gramDiag (D.K N) (D.a N) 0 := by
  have hd : (0 : ℝ) < d / 2 := by have := M.d_pos; positivity
  have h0 : γ 0 < d / 2 := by rw [M.gamma_zero]; exact hd
  simp only [ite_eq_left h0]
  simp only [M.gamma_zero, mul_zero, zero_sub]
  have hc := M.design.c_pos
  have hRp : ∀ N, 0 < D.c * π / D.h N := fun N => div_pos (mul_pos hc Real.pi_pos) (M.design.h_pos N)
  have hR : Tendsto (fun N => D.c * π / D.h N) atTop atTop := by
    have := tendsto_inv_nhdsGT_zero.comp M.h_nhdsGT
    simpa [div_eq_mul_inv] using this.const_mul_atTop (mul_pos hc Real.pi_pos)
  obtain ⟨c', hc', hev⟩ := card_annulus_lower M.d_pos M.design.L_pos M.design.K0_pos hRp hR le_rfl zero_lt_one le_rfl
  refine ⟨c' * (D.c * π) ^ d, mul_pos hc' (pow_pos (mul_pos hc Real.pi_pos) _), ?_⟩
  filter_upwards [hev] with N hN
  have hhN := M.design.h_pos N
  rw [M.gramDiag_zero N, M.K_eq N]
  have hsub : (((GaussianLean.freqSet d D.L D.K₀ (D.c * π / D.h N)).filter fun k =>
      0 * (D.c * π / D.h N) < ‖freqPt D.L k‖ ∧ ‖freqPt D.L k‖ < 1 * (D.c * π / D.h N)).card : ℝ) ≤
      (GaussianLean.freqSet d D.L D.K₀ (D.c * π / D.h N)).card := by
    exact_mod_cast Finset.card_filter_le _ _
  have e : c' * (D.c * π) ^ d * D.h N ^ (-(d : ℝ)) = c' * (D.c * π / D.h N) ^ d := by
    rw [Real.rpow_neg hhN.le, Real.rpow_natCast, div_pow]; ring
  rw [e]
  exact hN.trans hsub

end GridModelPaper

/-- For `J = 0`, `H̃_N = 1 = G_c` eventually. -/
theorem GridModelPaper.normGram_tendsto_J0 {D : GridDesign d 0} {f : Freq d → ℝ} {μ : Fin 1 → ℝ} {e : Fin 1 → Freq d → ℝ}
    {β : ℝ} {γ : Fin 1 → ℝ} {γR : ℝ} (M : GridModelPaper D f μ e β γ γR) :
    Tendsto (fun N => normGram (D.K N) (D.a N)) atTop (𝓝 (gridGc e β γ D.c)) := by
  obtain ⟨c, hc, hev⟩ := M.diag_rate_zero
  have hd : (0 : ℝ) < d / 2 := by have := M.d_pos; positivity
  have h0 : γ 0 < d / 2 := by rw [M.gamma_zero]; exact hd
  simp only [h0, ite_true] at hev
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hev] with N hN
  have hpos : 0 < gramDiag (D.K N) (D.a N) 0 :=
    lt_of_lt_of_le (mul_pos hc (Real.rpow_pos_of_pos (M.design.h_pos N) _)) hN
  ext i j
  fin_cases i; fin_cases j
  simp only [Fin.zero_eta, Fin.isValue]
  rw [M.gcHyp.gridGc_diag 0, normGram_diag _ _ 0 hpos]


/-- **The localization inputs** of `app:grid` (uniform Lemma `lem:loc` row sums and weight concentration, and the
three Step-2 limits): for `J = 0` these are all that remains of `GridAnalyticInputs`. -/
structure GridLocInputs (D : GridDesign d J) (f : Freq d → ℝ) (μ : Fin (J + 1) → ℝ) : Prop where
  loc_rowSum : ∃ ρ, ∀ N, ∀ k ∈ D.K N, locRowSum (D.S f N) (D.w N) (D.K N) k ≤ ρ
  loc_eps_decay : ∃ η₂ : (Fin d → ℤ) → ℝ, Tendsto η₂ cofinite (𝓝 0) ∧ ∀ N, ∀ k ∈ D.K N,
    ∑ l ∈ D.K N, (rSq (D.S f N) (D.w N) k l + pSq (D.S f N) (D.w N) k l) *
      |epsC (D.S f N) (D.w N) (D.B0 N) (μ 0) l| ≤ η₂ k
  step2_symm : ∀ t, Tendsto (fun N => ∑ k ∈ D.K N, ∑ l ∈ D.K N, rSq (D.S f N) (D.w N) k l *
      (uW (D.K N) (D.a N) t k - uW (D.K N) (D.a N) t l) ^ 2) atTop (𝓝 0)
  step2_complete : ∀ t, Tendsto (fun N => ∑ k ∈ D.K N, uW (D.K N) (D.a N) t k ^ 2 *
      |∑ l ∈ D.K N, rSq (D.S f N) (D.w N) k l - kappaChi D.χ D.L|) atTop (𝓝 0)
  step2_conj : ∀ t, Tendsto (fun N => ∑ k ∈ D.K N, ∑ l ∈ D.K N, |uW (D.K N) (D.a N) t k| *
      |uW (D.K N) (D.a N) t l| * pSq (D.S f N) (D.w N) k l) atTop (𝓝 0)

/-- For `J = 0` the model and the localization inputs give `GridAnalyticInputsF`. -/
theorem GridModelPaper.toAnalyticF_J0 {D : GridDesign d 0} {f : Freq d → ℝ} {μ : Fin 1 → ℝ}
    {e : Fin 1 → Freq d → ℝ} {β : ℝ} {γ : Fin 1 → ℝ} {γR : ℝ} (M : GridModelPaper D f μ e β γ γR)
    (A : GridLocInputs D f μ) : GridAnalyticInputsF D f μ e β γ where
  diag_rate j := by
    fin_cases j; exact M.diag_rate_zero
  normGram_tendsto := M.normGram_tendsto_J0
  loc_rowSum := A.loc_rowSum
  loc_eps_decay := A.loc_eps_decay
  step2_symm := A.step2_symm
  step2_complete := A.step2_complete
  step2_conj := A.step2_conj

/-- **Theorem `thm:grid`(a) with one basis function (`J = 0`)**: on the paper's model, under the localization
inputs only, `D_N^{1/2}(μ̂^h_{N,0} - μ_0) ⇒ N(0, μ₀²κ_χ)` (`G_c = 1`). -/
theorem thm_grid_a_J0 (D : GridDesign d 0) (f : Freq d → ℝ) (μ : Fin 1 → ℝ) (e : Fin 1 → Freq d → ℝ) (β : ℝ)
    (γ : Fin 1 → ℝ) (γR : ℝ) (M : GridModelPaper D f μ e β γ γR) (A : GridLocInputs D f μ)
    {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)} {P : (N : ℕ) → Measure (Ω N)}
    [∀ N, IsProbabilityMeasure (P N)]
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    (ξ : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin (D.n N)))
    (hξ : ∀ N, HasLaw (ξ N) (multivariateGaussian 0 (D.S f N)) (P N))
    {Y : Ω' → EuclideanSpace ℝ (Fin 1)}
    (hY : HasLaw Y (multivariateGaussian 0 ((μ 0 ^ 2 * kappaChi D.χ D.L) • (1 : Matrix (Fin 1) (Fin 1) ℝ))) P') :
    TendstoInDistribution
      (fun N ω => Matrix.toEuclideanCLM (𝕜 := ℝ) (sqrtD (D.K N) (D.a N))
        (WithLp.toLp 2 (D.est N (ξ N ω).ofLp) - WithLp.toLp 2 μ))
      atTop Y P P' := by
  have hG : gridGc e β γ D.c = 1 := by
    ext i j; fin_cases i; fin_cases j
    simp only [Fin.zero_eta, Fin.isValue, Matrix.one_apply_eq]
    exact M.gcHyp.gridGc_diag 0
  have hY' : HasLaw Y (multivariateGaussian 0
      ((μ 0 ^ 2 * kappaChi D.χ D.L) • (gridGc e β γ D.c)⁻¹)) P' := by
    rwa [hG, inv_one]
  exact (thm_grid_a_F D f μ e β γ γR M (M.toAnalyticF_J0 A) ξ hξ hY').2

/-- **The pilot for `J = 0`** under the localization inputs only: `Δ_h⁻¹(log μ̂^h_{N,0} - log μ_0) = O_P(1)`,
`Δ_h = h^{d/2}`. -/
theorem grid_pilot_J0 (D : GridDesign d 0) (f : Freq d → ℝ) (μ : Fin 1 → ℝ) (e : Fin 1 → Freq d → ℝ) (β : ℝ)
    (γ : Fin 1 → ℝ) (γR : ℝ) (M : GridModelPaper D f μ e β γ γR) (A : GridLocInputs D f μ)
    {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)} {P : (N : ℕ) → Measure (Ω N)}
    [∀ N, IsProbabilityMeasure (P N)]
    (ξ : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin (D.n N)))
    (hξ : ∀ N, HasLaw (ξ N) (multivariateGaussian 0 (D.S f N)) (P N)) :
    IsBigOP P atTop (fun N ω => (D.h N ^ ((d : ℝ) / 2))⁻¹ *
      (Real.log (D.est N (ξ N ω).ofLp 0) - Real.log (μ 0))) 1 :=
  (grid_pilot_local D f μ e β γ γR M (M.toAnalyticF_J0 A) ξ hξ).1

end Microergodic
