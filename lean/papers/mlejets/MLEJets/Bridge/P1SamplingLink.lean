import MLEJets.Bridge.ComposePart1Verify
import MLEJets.Bridge.KLComparableLink

/-!
# Part 1: the pointwise fields of `P1VerifyLink` for a finite representation sampling the continuous symbol

`P1VerifyLink` (`Bridge/ComposePart1Verify.lean`, input L2) asks, among other things, that the skeleton's atoms
`F1pt` and `sigDR` be controlled by the range of the continuous symbol `r_{u,η}(ω)` and by `sup_ω |∂_{u_a}r_{u,η}(ω)|`
(`F1_of_range`, `sigDR_le`). When the atoms are the matrix forms of a finite representation `F` (as in
`FinRep.toRep`, `Bridge/ConcreteLinks.lean`: `F1pt` is the spectrum of `I + Φᵀdiag(r)Φ`, `sigDR = ‖diag(∂_{u_a}r)Φ‖`)
and `F` *samples* the continuous symbol at frequencies `ωₙⱼ` (`F.r n u η j = r n u η (ωₙⱼ)`,
`F.dr n a u η j = dr n a u η (ωₙⱼ)`), both fields hold, from `ΦᵀΦ = I` alone:

* `eigen_one_add_symMat_of_range`: if `c ≤ 1 + gⱼ ≤ C` for all `j`, every eigenvalue of `I + Φᵀdiag(g)Φ` lies in
  `[c, C]` (the spectrum of `I + E` lies in the range of `1 + R`, `sec:lk-setting`);
* `sig_le_of_abs_le`: `|gⱼ| ≤ B` for all `j` gives `σ(G) = ‖diag(g)Φ‖ ≤ B`;
* `F1_of_range_of_samples`, `sigDR_le_of_samples`: the two fields of `P1VerifyLink` for the construction
  `F.toRep C 𝒰 H` under sampling;
* `Ept_of_samples`: (E) at a point for `F` when its derivative data and envelopes sample those of the continuous
  symbol (the field `Ept_of` for a representation whose `Ept` is `F.Ept`).

All class 1.
-/

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Matrix GaussianLean.Skeleton.LK Set

set_option linter.unusedSectionVars false

section Range

variable {K k : ℕ} (Φ : Matrix (Fin K) (Fin k) ℝ)

/-- **The spectrum of `I + Φᵀdiag(g)Φ` lies in the range of `1 + g`** for an isometry `Φ` (`ΦᵀΦ = I`). -/
theorem eigen_one_add_symMat_of_range (hΦ : Φᵀ * Φ = 1) (g : Fin K → ℝ) {c C : ℝ}
    (h : ∀ j, c ≤ 1 + g j ∧ 1 + g j ≤ C) (i : Fin k) :
    c ≤ 1 + (symMat_isHermitian Φ g).eigenvalues i ∧ 1 + (symMat_isHermitian Φ g).eigenvalues i ≤ C := by
  refine AsymptoticStats.eigenvalues_one_add_mem_of_quad _ (fun x => ?_) i
  set y := Φ *ᵥ x
  have hxx : x ⬝ᵥ x = ∑ j, y j * y j := by
    have : x ⬝ᵥ x = x ⬝ᵥ ((Φᵀ * Φ) *ᵥ x) := by rw [hΦ, one_mulVec]
    rw [this, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, transpose_transpose]; rfl
  have hq : x ⬝ᵥ ((1 + symMat Φ g) *ᵥ x) = ∑ j, (1 + g j) * (y j * y j) := by
    have e : (1 : Matrix (Fin k) (Fin k) ℝ) + symMat Φ g = Φᵀ * diagonal (fun j => 1 + g j) * Φ := by
      rw [symMat, show diagonal (fun j => 1 + g j) = 1 + diagonal g by rw [← diagonal_one, diagonal_add],
        Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hΦ]
    rw [e, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, transpose_transpose]
    simp only [dotProduct, mulVec_diagonal, y]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hq, hxx, Finset.mul_sum, Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (h j).1 (mul_self_nonneg _),
    Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (h j).2 (mul_self_nonneg _)⟩

/-- **`σ(G) ≤ B` from `|gⱼ| ≤ B`** for an isometry `Φ` (`0 ≤ B` is needed only when `K = 0`). -/
theorem sig_le_of_abs_le (hΦ : Φᵀ * Φ = 1) (g : Fin K → ℝ) {B : ℝ} (hB : 0 ≤ B) (h : ∀ j, |g j| ≤ B) :
    sig Φ g ≤ B :=
  (sig_le_sup Φ hΦ g).trans ((pi_norm_le_iff_of_nonneg hB).2 fun j => by rw [Real.norm_eq_abs]; exact h j)

end Range

section Samples

variable {m : ℕ → ℕ} {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ}

/-- `F` samples the continuous symbol `r` and its first `u`-derivatives `dr` at the frequencies `ωₙⱼ`. -/
structure SamplesSymbol (F : FinRep q N m) (ωs : ∀ n, Fin (F.K n) → EuclideanSpace ℝ (Fin d))
    (r : ℕ → (Fin q → ℝ) → N → EuclideanSpace ℝ (Fin d) → ℝ)
    (dr : ℕ → Fin q → (Fin q → ℝ) → N → EuclideanSpace ℝ (Fin d) → ℝ) : Prop where
  r_eq : ∀ n u η j, F.r n u η j = r n u η (ωs n j)
  dr_eq : ∀ n a u η j, F.dr n a u η j = dr n a u η (ωs n j)

variable {F : FinRep q N m} {ωs : ∀ n, Fin (F.K n) → EuclideanSpace ℝ (Fin d)}
  {r : ℕ → (Fin q → ℝ) → N → EuclideanSpace ℝ (Fin d) → ℝ}
  {dr : ℕ → Fin q → (Fin q → ℝ) → N → EuclideanSpace ℝ (Fin d) → ℝ}

/-- **Field `F1_of_range` of `P1VerifyLink`** for the construction `F.toRep C 𝒰 H` when `F` samples `r`. -/
theorem F1_of_range_of_samples (hs : SamplesSymbol F ωs r dr) (C : CovData m q N) (𝒰 : ℕ → Set (Fin q → ℝ))
    (H : Set N) (n : ℕ) (u : Fin q → ℝ) (η : N) (c C' : ℝ)
    (h : ∀ ω, c ≤ 1 + r n u η ω ∧ 1 + r n u η ω ≤ C') : (F.toRep C 𝒰 H).F1pt c C' n u η := fun i =>
  eigen_one_add_symMat_of_range (F.Φ n) (F.Φ_iso n) (F.r n u η) (fun j => by rw [hs.r_eq]; exact h _) i

/-- **Field `sigDR_le` of `P1VerifyLink`** for the construction `F.toRep C 𝒰 H` when `F` samples `dr`. -/
theorem sigDR_le_of_samples (hs : SamplesSymbol F ωs r dr) (C : CovData m q N) (𝒰 : ℕ → Set (Fin q → ℝ))
    (H : Set N) (n : ℕ) (a : Fin q) (u : Fin q → ℝ) (η : N) (B : ℝ) (h : ∀ ω, |dr n a u η ω| ≤ B) :
    (F.toRep C 𝒰 H).sigDR n a u η ≤ B :=
  sig_le_of_abs_le (F.Φ n) (F.Φ_iso n) _ ((abs_nonneg _).trans (h 0)) fun j => by rw [hs.dr_eq]; exact h _

/-- **(E) at a point for `F` from the continuous bounds** (`Ept_of` for a representation whose `Ept` is `F.Ept`):
if `F`'s symbol has the derivatives `Dr`, `D2r` at `(u,η)` (as in `F.Ept`), `F.dr` samples `dr`, the second
derivatives sample `d2r` and the envelopes `F.M` sample `Mc`, then the pointwise bounds `|dr| ≤ Mc_a`,
`|d2r| ≤ Mc_aMc_b` on all frequencies give `F.Ept n u η`. -/
theorem Ept_of_samples (hs : SamplesSymbol F ωs r dr) (Mc : ℕ → Fin q → EuclideanSpace ℝ (Fin d) → ℝ)
    (d2r : ℕ → Fin q → Fin q → (Fin q → ℝ) → N → EuclideanSpace ℝ (Fin d) → ℝ)
    (hM : ∀ n a j, F.M n a j = Mc n a (ωs n j))
    (hd2 : ∀ n a b u η j, F.D2r n a u η j (Pi.single b 1) = d2r n a b u η (ωs n j))
    {n : ℕ} {u : Fin q → ℝ} {η : N}
    (hdiff : ∀ j, HasFDerivAt (fun v => F.r n v η j) (F.Dr n u η j) u ∧
      ∀ a, HasFDerivAt (fun v => F.Dr n v η j (Pi.single a 1)) (F.D2r n a u η j) u)
    (h1 : ∀ a ω, |dr n a u η ω| ≤ Mc n a ω) (h2 : ∀ a b ω, |d2r n a b u η ω| ≤ Mc n a ω * Mc n b ω) :
    F.Ept n u η := fun j => by
  refine ⟨(hdiff j).1, (hdiff j).2, fun a => ?_, fun a b => ?_⟩
  · have := hs.dr_eq n a u η j
    simp only [FinRep.dr] at this
    rw [this, hM]; exact h1 a _
  · rw [hd2, hM, hM]; exact h2 a b _

end Samples

end MLEJets.Bridge
