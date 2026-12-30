import MLEJets.KLIdent
import MLEJets.Bridge.IdentifyP2
import GaussianLean.Matrices.WhitenedTrace
import GaussianLean.GaussianMeasures.KLMap
import MLEJets.Bridge.L2Rep
import MLEJets.DeriveResUnif
import AsymptoticStats.LogDetLoewner

/-!
# Part 2, (K) from the spectrum bracket and the trace identification bound

Paper: `supp/tool_kl.tex`, `lem:kl-main`(a) and `prop:kl-ID`(a) (the step "`tr(E_u²) ≥ c|u|² - C` and spectrum in
`[c₀,C₀]` give both Kullback–Leibler divergences `≥ c'|u|² - C'`"); used in `prop:nlkl` (`supp/part2.tex`).
Part 2 analogue of the last step of `hypPcK_of_link` (`MLEJets.Bridge.ComposePart3Info`).

* **`P2IsCovAt.hypK_of_trace`**: for a Gaussian Part 2 model (`P2IsCovAt`), if `c₀Σₙ(0) ≤ Σₙ(u) ≤ C₀Σₙ(0)` on `Uₙ`
  and `tr((Σₙ(0)⁻¹Σₙ(u) - I)²) ≥ c|u|² - C` on `Uₙ`, then `M.HypK U` (`exists_whiten_diag_bracket`, `kl_ID_klDiv`,
  `klDiv_map_ofLp`).
* `L2Rep.sig_bracket_of_eig`, `L2Rep.trace_sig_sq_eq`: for an `L²` representation `R` whitening `Σ` at `η₀`
  (`Σₙ(u,η₀) = Wₙ(I + Eₙ(u))Wₙᵀ`, `Σₙ(0,η₀) = WₙWₙᵀ`), the spectrum of `I + Eₙ(u)` in `[c,C]` gives
  `cΣₙ(0) ≤ Σₙ(u) ≤ CΣₙ(0)`, and `tr((Σₙ(0)⁻¹Σₙ(u) - I)²) = tr(Eₙ(u)²)`.

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton GaussianLean.L2Compression

set_option linter.unusedSectionVars false

variable {q r : ℕ} {M : P2Model q r} {Sig : ∀ n, P2Vec q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
  {dSig : ∀ n, Fin q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}

/-- **(K) from the spectrum bracket and the trace bound** (`lem:kl-main`(a), `prop:kl-ID`(a)). -/
theorem P2IsCovAt.hypK_of_trace (hc : P2IsCovAt M Sig dSig) {U : ℕ → Set (P2Vec q)} {c₀ C₀ : ℝ} (hc₀ : 0 < c₀)
    (hbr : ∀ᶠ n in atTop, ∀ u ∈ U n, ∀ x : Fin (M.N n) → ℝ,
      c₀ * (x ⬝ᵥ (Sig n 0 *ᵥ x)) ≤ x ⬝ᵥ (Sig n u *ᵥ x) ∧ x ⬝ᵥ (Sig n u *ᵥ x) ≤ C₀ * (x ⬝ᵥ (Sig n 0 *ᵥ x)))
    {c C : ℝ} (hcpos : 0 < c)
    (htr : ∀ᶠ n in atTop, ∀ u ∈ U n, c * ‖u‖ ^ 2 - C ≤ (((Sig n 0)⁻¹ * Sig n u - 1) * ((Sig n 0)⁻¹ * Sig n u - 1)).trace) :
    M.HypK U := by
  set m := (1 / 2) / max ((Real.sqrt C₀ + 1) ^ 2) (C₀ ^ 2 * (Real.sqrt c₀⁻¹ + 1) ^ 2)
  have hm : 0 < m := by
    have : 0 < (Real.sqrt C₀ + 1) ^ 2 := by positivity
    exact div_pos (by norm_num) (lt_of_lt_of_le this (le_max_left _ _))
  refine ⟨m * c, m * C, by positivity, ?_⟩
  filter_upwards [hbr, htr] with n hbrn htrn u hu
  obtain ⟨B, lam, hB, hB0, hB1, hlam, hsum⟩ :=
    exists_whiten_diag_bracket (hc.Sig_pd n 0) (hc.Sig_pd n u) (hbrn u hu)
  have hT : c * ‖u‖ ^ 2 - C ≤ ∑ i, (lam i - 1) ^ 2 := by rw [hsum]; exact htrn u hu
  obtain ⟨h1, h2⟩ := GaussianLean.R1.kl_ID_klDiv (Sig n 0) (Sig n u) B (hc.Sig_pd n 0) (hc.Sig_pd n u) hB lam hc₀
    hlam hB0 hB1 hT
  rw [hc.Pn_eq n u, hc.Pn_eq n 0, klDiv_map_ofLp, klDiv_map_ofLp]
  exact ⟨ENNReal.ofReal_le_of_le_toReal h1, ENNReal.ofReal_le_of_le_toReal h2⟩

namespace L2Rep

variable {N : Type*} {m : ℕ → ℕ} {X : Type*} [MeasurableSpace X] (R : L2Rep q N m X)
  {S : ∀ n, (Fin q → ℝ) → N → Matrix (Fin (m n)) (Fin (m n)) ℝ} {W : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ}

lemma sig_eq_conj (hW : R.WhitensCov S W) (n : ℕ) (u : Fin q → ℝ) :
    S n u R.η₀ = W n * (1 + R.Eη n u R.η₀) * (W n)ᵀ :=
  MLEJets.DeriveRes.eq_conj_of_inv (hW n).1 ((hW n).2.2 u R.η₀)

/-- **Bracket from the spectrum**: eigenvalues of `I + Eₙ(u)` in `[c,C]` give `cΣₙ(0) ≤ Σₙ(u) ≤ CΣₙ(0)`. -/
theorem sig_bracket_of_eig (hW : R.WhitensCov S W) (n : ℕ) (u : Fin q → ℝ) {c C : ℝ}
    (h : ∀ i, c ≤ 1 + (l2Mat_isHermitian (ν := R.ν n) (R.φ n) (R.r n u R.η₀)).eigenvalues i ∧
      1 + (l2Mat_isHermitian (ν := R.ν n) (R.φ n) (R.r n u R.η₀)).eigenvalues i ≤ C) (x : Fin (m n) → ℝ) :
    c * (x ⬝ᵥ (S n 0 R.η₀ *ᵥ x)) ≤ x ⬝ᵥ (S n u R.η₀ *ᵥ x) ∧
      x ⬝ᵥ (S n u R.η₀ *ᵥ x) ≤ C * (x ⬝ᵥ (S n 0 R.η₀ *ᵥ x)) := by
  have h0 : S n 0 R.η₀ = (W n)ᵀᵀ * 1 * (W n)ᵀ := by rw [transpose_transpose, Matrix.mul_one, (hW n).2.1]
  have h1 : S n u R.η₀ = (W n)ᵀᵀ * (1 + R.Eη n u R.η₀) * (W n)ᵀ := by
    rw [transpose_transpose]; exact R.sig_eq_conj hW n u
  rw [h0, h1, AsymptoticStats.dotProduct_congr_rect, AsymptoticStats.dotProduct_congr_rect, one_mulVec]
  exact AsymptoticStats.quad_one_add_mem_of_eigenvalues _ h _

/-- **The trace of the divergence**: `tr((Σₙ(0)⁻¹Σₙ(u) - I)²) = tr(Eₙ(u)²)`. -/
theorem trace_sig_sq_eq (hW : R.WhitensCov S W) (n : ℕ) (u : Fin q → ℝ) :
    (((S n 0 R.η₀)⁻¹ * S n u R.η₀ - 1) * ((S n 0 R.η₀)⁻¹ * S n u R.η₀ - 1)).trace =
      (R.Eη n u R.η₀ * R.Eη n u R.η₀).trace := by
  set E := R.Eη n u R.η₀
  have hu : IsUnit (W n).det := (hW n).1
  have hut : IsUnit (W n)ᵀ.det := by rwa [det_transpose]
  have hA : (S n 0 R.η₀)⁻¹ * S n u R.η₀ - 1 = ((W n)ᵀ)⁻¹ * E * (W n)ᵀ := by
    rw [R.sig_eq_conj hW n u, ← (hW n).2.1, Matrix.mul_inv_rev]
    have e1 : ((W n)ᵀ)⁻¹ * (W n)⁻¹ * (W n * (1 + E) * (W n)ᵀ) = ((W n)ᵀ)⁻¹ * (1 + E) * (W n)ᵀ := by
      simp only [Matrix.mul_assoc, nonsing_inv_mul_cancel_left _ _ hu]
    rw [e1, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, nonsing_inv_mul _ hut]
    abel
  rw [hA]
  have e2 : ((W n)ᵀ)⁻¹ * E * (W n)ᵀ * (((W n)ᵀ)⁻¹ * E * (W n)ᵀ) = ((W n)ᵀ)⁻¹ * (E * E) * (W n)ᵀ := by
    simp only [Matrix.mul_assoc, mul_nonsing_inv_cancel_left _ _ hut]
  rw [e2, Matrix.trace_mul_cycle, mul_nonsing_inv _ hut, Matrix.one_mul]

end L2Rep

end MLEJets.Bridge
