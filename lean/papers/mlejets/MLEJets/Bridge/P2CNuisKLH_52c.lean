import MLEJets.Bridge.P2CNuisMLJointH_52c
import MLEJets.Bridge.P2HypKTrace
import MLEJets.Bridge.P3PcKGrid

/-!
# `thm:part2`(c): the divergence bound (K) with the nuisance free

Paper: `supp/part2.tex`, proof of `prop:nlbeta`(c), (K) on `Uₙ` (l.612–622): "`Proposition kl-ID` … In (ID1),
Assumption `ass:nlbeta`(iv) at `K = K'` replaces …", where `ass:nlbeta`(iv) (l.551–553) is stated "with the nuisance
at `η₀`". 

This file reduces (KH) to the bound at `η₀` plus a Hilbert–Schmidt perturbation bound in the nuisance:

* `CovData.toReal_klDiv_eq_klM_eta`: `KL(N(0,Σₙ(0,η₀)) ‖ N(0,Σₙ(u,η))) = 𝒦ₙ(u,η)` for EVERY `η` (the base-point
  version `toReal_klDiv_eq_klM` is at `η₀`);
* **`CovData.klM_lower_of_bracket`**: a Loewner bracket `c₀Σₙ(0,η₀) ≤ Σₙ(u,η) ≤ C₀Σₙ(0,η₀)` and
  `tr(Eₙ(u,η)²) ≥ cY − C` give `𝒦ₙ(u,η) ≥ m(cY − C)` (`Eₙ(u,η) = WΣₙ(u,η)Wᵀ − I`, `W` the whitening at `η₀`);
* **`CovData.trace_Ef_sq_transfer`**: `tr(Eₙ(u,η)²) ≥ ½tr(Eₙ(u,η₀)²) − tr((Eₙ(u,η) − Eₙ(u,η₀))²)`;
* **`CovData.klM_lower_H`**: (KH) on `Uₙ × H` from the bracket on `Uₙ × H`, the trace bound at `η₀` on `Uₙ` and a
  uniform bound `tr((Eₙ(u,η) − Eₙ(u,η₀))²) ≤ C_d` on `Uₙ × H`.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Matrix ProbabilityTheory GaussianLean.Skeleton.LK GaussianLean Set

variable {m : ℕ → ℕ} {q : ℕ} {N : Type*}

namespace CovData

variable (C : CovData m q N)

lemma posDef_one_add_Ef (n : ℕ) (u : Fin q → ℝ) (η : N) : (1 + C.Ef n u η).PosDef := by
  have e : 1 + C.Ef n u η = C.wh n C.η₀ * C.Sig n u η * (C.wh n C.η₀)ᵀ := by
    simp only [CovData.Ef]; abel
  rw [e]; exact posDef_congr (C.Sig_pd n u η) (C.isUnit_det_wh n C.η₀)

/-- **`𝒦ₙ(u,η)` is the Kullback–Leibler divergence** `KL(N(0,Σₙ(0,η₀)) ‖ N(0,Σₙ(u,η)))`, for every `η`. -/
theorem toReal_klDiv_eq_klM_eta (n : ℕ) (u : Fin q → ℝ) (η : N) :
    (InformationTheory.klDiv (multivariateGaussian 0 (C.Sig n 0 C.η₀))
      (multivariateGaussian 0 (C.Sig n u η))).toReal = C.klM n u η := by
  have hP : (1 + C.Ef n u η).PosDef := C.posDef_one_add_Ef n u η
  have hE : (C.Ef n u η).IsHermitian := by
    have h := hP.isHermitian
    have e : C.Ef n u η = (1 + C.Ef n u η) - 1 := by abel
    rw [e]; exact h.sub isHermitian_one
  have hpos : ∀ i, 0 < 1 + hE.eigenvalues i := one_add_eigenvalues_pos hE hP
  obtain ⟨hEq, hVV⟩ := real_spectral _ hE
  set V : Matrix (Fin (m n)) (Fin (m n)) ℝ := (hE.eigenvectorUnitary : Matrix (Fin (m n)) (Fin (m n)) ℝ)
  set W := C.wh n C.η₀
  set B := Vᵀ * W
  have hcj : ∀ S : Matrix (Fin (m n)) (Fin (m n)) ℝ, B * S * Bᵀ = Vᵀ * (W * S * Wᵀ) * V := fun S => by
    simp only [B, transpose_mul, transpose_transpose, Matrix.mul_assoc]
  have hB0 : B * C.Sig n 0 C.η₀ * Bᵀ = 1 := by
    rw [hcj, C.wh_whiten, Matrix.mul_one, hVV]
  have hB1 : B * C.Sig n u η * Bᵀ = diagonal (fun i => 1 + hE.eigenvalues i) := by
    have h1 : W * C.Sig n u η * Wᵀ = 1 + C.Ef n u η := by simp [W, CovData.Ef]
    have h2 : Vᵀ * (V * diagonal (fun i => hE.eigenvalues i) * Vᵀ) * V =
        (Vᵀ * V) * diagonal (fun i => hE.eigenvalues i) * (Vᵀ * V) := by simp only [Matrix.mul_assoc]
    rw [hcj, h1]
    conv_lhs => rw [hEq]
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hVV, h2, hVV, Matrix.one_mul, Matrix.mul_one]
    ext i j
    by_cases hij : i = j
    · simp [hij]
    · simp [hij]
  have hBu : IsUnit B := by
    refine (Matrix.isUnit_iff_isUnit_det B).2 ?_
    rw [det_mul]
    refine IsUnit.mul ?_ (C.isUnit_det_wh n C.η₀)
    have h := congrArg det hVV
    rw [det_mul, det_one] at h
    exact isUnit_iff_ne_zero.2 fun h0 => by rw [h0, zero_mul] at h; exact zero_ne_one h
  rw [klDiv_multivariateGaussian_reverse _ _ B (C.Sig_pd n 0 C.η₀) (C.Sig_pd n u η) hBu _ hpos hB0 hB1,
    CovData.klM_eq_klPart, klPart_eq_sum_phi hE hpos]
  rfl

/-- `tr((Σₙ(0,η₀)⁻¹Σₙ(u,η) − I)²) = tr(Eₙ(u,η)²)`. -/
lemma trace_inv_mul_sub_one_sq_eq_Ef (n : ℕ) (u : Fin q → ℝ) (η : N) :
    (((C.Sig n 0 C.η₀)⁻¹ * C.Sig n u η - 1) * ((C.Sig n 0 C.η₀)⁻¹ * C.Sig n u η - 1)).trace =
      (C.Ef n u η * C.Ef n u η).trace := by
  rw [trace_inv_mul_sub_one_sq (C.wh_whiten n C.η₀)]
  rfl

/-- **The divergence from a Loewner bracket and the trace**: `c₀Σₙ(0,η₀) ≤ Σₙ(u,η) ≤ C₀Σₙ(0,η₀)` and
`tr(Eₙ(u,η)²) ≥ cY − C` give `𝒦ₙ(u,η) ≥ m(cY − C)`, `m = ½/max((√C₀+1)², C₀²(√c₀⁻¹+1)²)`. -/
theorem klM_lower_of_bracket (n : ℕ) (u : Fin q → ℝ) (η : N) {c₀ C₀ : ℝ} (hc₀ : 0 < c₀)
    (hbr : ∀ x : Fin (m n) → ℝ, c₀ * (x ⬝ᵥ (C.Sig n 0 C.η₀ *ᵥ x)) ≤ x ⬝ᵥ (C.Sig n u η *ᵥ x) ∧
      x ⬝ᵥ (C.Sig n u η *ᵥ x) ≤ C₀ * (x ⬝ᵥ (C.Sig n 0 C.η₀ *ᵥ x)))
    {c C' Y : ℝ} (hT : c * Y - C' ≤ (C.Ef n u η * C.Ef n u η).trace) :
    (1 / 2) / max ((Real.sqrt C₀ + 1) ^ 2) (C₀ ^ 2 * (Real.sqrt c₀⁻¹ + 1) ^ 2) * c * Y -
      (1 / 2) / max ((Real.sqrt C₀ + 1) ^ 2) (C₀ ^ 2 * (Real.sqrt c₀⁻¹ + 1) ^ 2) * C' ≤ C.klM n u η := by
  obtain ⟨B, lam, hB, hB0, hB1, hlam, hsum⟩ :=
    exists_whiten_diag_bracket (C.Sig_pd n 0 C.η₀) (C.Sig_pd n u η) hbr
  have hT' : c * Y - C' ≤ ∑ i, (lam i - 1) ^ 2 := by
    rw [hsum, C.trace_inv_mul_sub_one_sq_eq_Ef]; exact hT
  obtain ⟨-, h2⟩ := GaussianLean.R1.kl_ID_klDiv (C.Sig n 0 C.η₀) (C.Sig n u η) B (C.Sig_pd n 0 C.η₀)
    (C.Sig_pd n u η) hB lam hc₀ hlam hB0 hB1 hT'
  rw [C.toReal_klDiv_eq_klM_eta] at h2
  exact h2

lemma Ef_isHermitian (n : ℕ) (u : Fin q → ℝ) (η : N) : (C.Ef n u η).IsHermitian := by
  have h := (C.posDef_one_add_Ef n u η).isHermitian
  have e : C.Ef n u η = (1 + C.Ef n u η) - 1 := by abel
  rw [e]; exact h.sub isHermitian_one

/-- **Trace transfer in the nuisance**: `tr(Eₙ(u,η)²) ≥ ½tr(Eₙ(u,η')²) − tr((Eₙ(u,η) − Eₙ(u,η'))²)`. -/
theorem trace_Ef_sq_transfer (n : ℕ) (u : Fin q → ℝ) (η η' : N) :
    (1 / 2) * (C.Ef n u η' * C.Ef n u η').trace -
      ((C.Ef n u η - C.Ef n u η') * (C.Ef n u η - C.Ef n u η')).trace ≤ (C.Ef n u η * C.Ef n u η).trace := by
  have h1 := C.Ef_isHermitian n u η
  have h2 := C.Ef_isHermitian n u η'
  rw [AsymptoticStats.trace_mul_self_eq_sum_entries_sq h1, AsymptoticStats.trace_mul_self_eq_sum_entries_sq h2,
    AsymptoticStats.trace_mul_self_eq_sum_entries_sq (h1.sub h2), Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  simp only [Matrix.sub_apply]
  nlinarith [sq_nonneg (C.Ef n u η i j + (C.Ef n u η i j - C.Ef n u η' i j))]

/-- **(K) on `Uₙ × H` from the bound at `η₀` and the nuisance perturbation**: if on `Uₙ × H` the Loewner bracket
`c₀Σₙ(0,η₀) ≤ Σₙ(u,η) ≤ C₀Σₙ(0,η₀)` holds, `tr(Eₙ(u,η₀)²) ≥ c|u|² − C` on `Uₙ` (the identification bound at
`η₀`, which is what `ass:nlbeta`(iv) gives), and `tr((Eₙ(u,η) − Eₙ(u,η₀))²) ≤ C_d` on `Uₙ × H`, then
`𝒦ₙ(u,η) ≥ c'|u|² − C'` on `Uₙ × H`. -/
theorem klM_lower_H {U : ℕ → Set (Fin q → ℝ)} {H : Set N} {c₀ C₀ : ℝ} (hc₀ : 0 < c₀)
    (hbr : ∀ᶠ n in atTop, ∀ u ∈ U n, ∀ η ∈ H, ∀ x : Fin (m n) → ℝ,
      c₀ * (x ⬝ᵥ (C.Sig n 0 C.η₀ *ᵥ x)) ≤ x ⬝ᵥ (C.Sig n u η *ᵥ x) ∧
        x ⬝ᵥ (C.Sig n u η *ᵥ x) ≤ C₀ * (x ⬝ᵥ (C.Sig n 0 C.η₀ *ᵥ x)))
    {c C' : ℝ} (hc : 0 < c)
    (htr : ∀ᶠ n in atTop, ∀ u ∈ U n, c * ‖u‖ ^ 2 - C' ≤ (C.Ef n u C.η₀ * C.Ef n u C.η₀).trace)
    {Cd : ℝ}
    (hdiff : ∀ᶠ n in atTop, ∀ u ∈ U n, ∀ η ∈ H,
      ((C.Ef n u η - C.Ef n u C.η₀) * (C.Ef n u η - C.Ef n u C.η₀)).trace ≤ Cd) :
    ∃ c' C'' : ℝ, 0 < c' ∧ ∀ᶠ n in atTop, ∀ u ∈ U n, ∀ η ∈ H, c' * ‖u‖ ^ 2 - C'' ≤ C.klM n u η := by
  set mm := (1 / 2) / max ((Real.sqrt C₀ + 1) ^ 2) (C₀ ^ 2 * (Real.sqrt c₀⁻¹ + 1) ^ 2) with hmm
  have hm : 0 < mm := by
    have : 0 < (Real.sqrt C₀ + 1) ^ 2 := by positivity
    exact div_pos (by norm_num) (lt_of_lt_of_le this (le_max_left _ _))
  refine ⟨mm * (c / 2), mm * (C' / 2 + Cd), by positivity, ?_⟩
  filter_upwards [hbr, htr, hdiff] with n hb ht hd u hu η hη
  have hT : (c / 2) * ‖u‖ ^ 2 - (C' / 2 + Cd) ≤ (C.Ef n u η * C.Ef n u η).trace := by
    have h1 := C.trace_Ef_sq_transfer n u η C.η₀
    have h2 := ht u hu
    have h3 := hd u hu η hη
    linarith
  have := C.klM_lower_of_bracket n u η hc₀ (hb u hu η hη) hT
  rw [← hmm] at this
  linarith

end CovData

end MLEJets.Bridge
