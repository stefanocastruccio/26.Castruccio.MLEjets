import MLEJets.Bridge.P2CNuisTailH_52j
import MLEJets.Bridge.ContrNuisRem51y

/-!
# `TailHSBody` of the contrast data from covariance-level data (53f, general)

Paper: `supp/tool_lik.tex` l.304–309 (Step 2 of thm:lk-main(d)) and l.342 ("the hypotheses hold for `(V_A, Π_A)`").

* **`R53f.trace_compress_53f`**: for `G` symmetric with whitenings `WGWᵀ = I`, `W_A(AᵀGA)W_Aᵀ = I` and `M`
  symmetric, `tr((AᵀGA)⁻¹AᵀMA(AᵀGA)⁻¹AᵀMA) ≤ tr(G⁻¹MG⁻¹M)` (the Fisher information of the contrasts is at most that
  of the full data; `hs2_coiso_conj_le` with `Q = W_A AᵀGWᵀ`, `QQᵀ = I`).
* **`R53f.SigTailData_53f`** (covariance-level data on the cylinders: a `C¹` derivative `D` of `Σ∘ψ`, a Loewner bracket,
  `tr((Σ₀⁻¹Σ − I)²) ≤ C(1+‖u‖)²`, `tr(Σ₀⁻¹∂ᵢΣΣ₀⁻¹∂ᵢΣ) ≤ C`, the lattice tail) and
  **`R53f.tailHSBody_of_sigData_53f`**: such data give `TailHSBody`.
* **`R53f.SigTailData_53f.contr_53f`**: the data pass to the contrasts `AᵀΣA` (derivative `AᵀDA`, the bracket
  restricted to `range A`, both traces by `trace_compress_53f`); hence **`R53f.tailHSBody_contr_of_sigData_53f`**.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.Bridge.R53f

open MeasureTheory Filter Topology Set GaussianLean GaussianLean.Skeleton MLEJets.Bridge Matrix
open MLEJets.Bridge.R52j
open AsymptoticStats (dirMat MatC1On MatDerivWithin)
open GaussianLean.Skeleton.LK (cubeHull)
open scoped ENNReal

section Compress

variable {mm kk : ℕ}

/-- If `WSWᵀ = I` then `S⁻¹ = WᵀW`. -/
lemma inv_eq_of_whiten_53f {S W : Matrix (Fin mm) (Fin mm) ℝ} (hW : W * S * Wᵀ = 1) : S⁻¹ = Wᵀ * W := by
  have h1 : Wᵀ * (W * S) = 1 := mul_eq_one_comm.1 (by simpa [Matrix.mul_assoc] using hW)
  exact Matrix.inv_eq_left_inv (by rw [Matrix.mul_assoc]; exact h1)

/-- If `WSWᵀ = I` and `N` is symmetric, `tr(S⁻¹NS⁻¹N) = ‖WNWᵀ‖²_HS`. -/
lemma trace_inv_sq_eq_hs2_53f {S W N : Matrix (Fin mm) (Fin mm) ℝ} (hW : W * S * Wᵀ = 1) (hN : Nᵀ = N) :
    (S⁻¹ * N * S⁻¹ * N).trace = hs2 (W * N * Wᵀ) := by
  have hs : (W * N * Wᵀ)ᵀ = W * N * Wᵀ := by simp [Matrix.transpose_mul, hN, Matrix.mul_assoc]
  rw [hs2_of_symm hs, inv_eq_of_whiten_53f hW]
  rw [show Wᵀ * W * N * (Wᵀ * W) * N = Wᵀ * (W * N * Wᵀ * W * N) by simp only [Matrix.mul_assoc],
    Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

/-- **Compression of the Fisher information**: `tr((AᵀGA)⁻¹AᵀMA(AᵀGA)⁻¹AᵀMA) ≤ tr(G⁻¹MG⁻¹M)` for `G`, `M`
symmetric, given whitenings of `G` and of `AᵀGA`. -/
theorem trace_compress_53f {G M W : Matrix (Fin mm) (Fin mm) ℝ} {A : Matrix (Fin mm) (Fin kk) ℝ}
    {WA : Matrix (Fin kk) (Fin kk) ℝ} (hG : Gᵀ = G) (hM : Mᵀ = M) (hW : W * G * Wᵀ = 1)
    (hWA : WA * (Aᵀ * G * A) * WAᵀ = 1) :
    ((Aᵀ * G * A)⁻¹ * (Aᵀ * M * A) * (Aᵀ * G * A)⁻¹ * (Aᵀ * M * A)).trace ≤ (G⁻¹ * M * G⁻¹ * M).trace := by
  have hMA : (Aᵀ * M * A)ᵀ = Aᵀ * M * A := by simp [Matrix.transpose_mul, hM, Matrix.mul_assoc]
  rw [trace_inv_sq_eq_hs2_53f hWA hMA, trace_inv_sq_eq_hs2_53f hW hM]
  -- `G Wᵀ W = I`
  have hGWW : G * (Wᵀ * W) = 1 := by
    have h1 : Wᵀ * (W * G) = 1 := mul_eq_one_comm.1 (by simpa [Matrix.mul_assoc] using hW)
    exact mul_eq_one_comm.1 (by rw [Matrix.mul_assoc]; exact h1)
  have hWWG : Wᵀ * W * G = 1 := by
    have := congrArg Matrix.transpose hGWW
    simpa [Matrix.transpose_mul, hG, Matrix.mul_assoc] using this
  set Q : Matrix (Fin kk) (Fin mm) ℝ := WA * Aᵀ * G * Wᵀ with hQ
  have hQQ : Q * Qᵀ = 1 := by
    have e : Q * Qᵀ = WA * (Aᵀ * (G * (Wᵀ * W) * G) * A) * WAᵀ := by
      simp only [hQ, Matrix.transpose_mul, Matrix.transpose_transpose, hG, Matrix.mul_assoc]
    rw [e, hGWW, Matrix.one_mul, ← hWA]
  have hconj : Q * (W * M * Wᵀ) * Qᵀ = WA * (Aᵀ * M * A) * WAᵀ := by
    have e : Q * (W * M * Wᵀ) * Qᵀ = WA * (Aᵀ * (G * (Wᵀ * W)) * M * ((Wᵀ * W) * G) * A) * WAᵀ := by
      simp only [hQ, Matrix.transpose_mul, Matrix.transpose_transpose, hG, Matrix.mul_assoc]
    rw [e, hGWW, hWWG]; simp only [Matrix.mul_one, Matrix.mul_assoc]
  rw [← hconj]
  exact hs2_coiso_conj_le hQQ _

end Compress

section SigData

variable {m : ℕ → ℕ} {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N]

/-- **Covariance-level data for Step 2 of thm:lk-main(d)** on `U × H₁` (the form in which verified the
inputs for `affCovK`): an affine parametrization `η = Lp + η₀` of `H₁`, lattice centres `ctr` covering `U`, a
derivative `D` of `(u,p) ↦ Σₙ(u, Lp + η₀)` on the cylinders `cyl(ctr) × Hc` (continuous, symmetric), a Loewner
bracket `cΣ₀ ≤ Σ ≤ C₁Σ₀`, `tr(Σ₀⁻¹MΣ₀⁻¹M) ≤ C_g(1+‖u‖)²` for `M = Σ − Σ₀`, `tr(Σ₀⁻¹∂ᵢΣΣ₀⁻¹∂ᵢΣ) ≤ C_d`, and the
lattice tail. -/
def SigTailData_53f (C : CovData m q N) (U : ℕ → Set (Fin q → ℝ)) (H₁ : Set N) : Prop :=
  ∃ (r : ℕ) (L : EuclideanSpace ℝ (Fin r) →L[ℝ] N) (H₁' Hc : Set (EuclideanSpace ℝ (Fin r))) (s : ℝ)
    (ctr : ℕ → ℕ → Fin q → ℝ)
    (D : ∀ n, (Fin q → ℝ) × EuclideanSpace ℝ (Fin r) → Fin (m n) → Fin (m n) →
      ((Fin q → ℝ) × EuclideanSpace ℝ (Fin r)) →L[ℝ] ℝ) (c C₁ Cg Cd : ℝ),
    0 < c ∧ H₁ ⊆ (fun p => L p + C.η₀) '' H₁' ∧ H₁' ⊆ Hc ∧ Convex ℝ Hc ∧ IsCompact Hc ∧ (interior Hc).Nonempty ∧
    1 < s ∧ ((q + r : ℕ) : ℝ) < s ∧
    (∀ᶠ n in atTop, ∀ u ∈ U n, ∃ j, ‖u - ctr n j‖ ≤ 1 / 2) ∧
    (∀ᶠ n in atTop, ∀ j, ∀ z ∈ cyl (ctr n j) Hc,
      MatDerivWithin (fun z => C.Sig n z.1 (L z.2 + C.η₀)) (D n z) (cyl (ctr n j) Hc) z) ∧
    (∀ᶠ n in atTop, ∀ j, ∀ i l, ContinuousOn (fun z => D n z i l) (cyl (ctr n j) Hc)) ∧
    (∀ n z i l, D n z i l = D n z l i) ∧
    (∀ᶠ n in atTop, ∀ j, ∀ z ∈ cyl (ctr n j) Hc, ∀ x, c * (x ⬝ᵥ (C.Sig n 0 C.η₀ *ᵥ x)) ≤
        x ⬝ᵥ (C.Sig n z.1 (L z.2 + C.η₀) *ᵥ x) ∧
      x ⬝ᵥ (C.Sig n z.1 (L z.2 + C.η₀) *ᵥ x) ≤ C₁ * (x ⬝ᵥ (C.Sig n 0 C.η₀ *ᵥ x))) ∧
    (∀ᶠ n in atTop, ∀ j, ∀ z ∈ cyl (ctr n j) Hc,
      ((C.Sig n 0 C.η₀)⁻¹ * (C.Sig n z.1 (L z.2 + C.η₀) - C.Sig n 0 C.η₀) * (C.Sig n 0 C.η₀)⁻¹ *
        (C.Sig n z.1 (L z.2 + C.η₀) - C.Sig n 0 C.η₀)).trace ≤ Cg * (1 + ‖z.1‖) ^ 2) ∧
    (∀ᶠ n in atTop, ∀ j, ∀ z ∈ cyl (ctr n j) Hc, ∀ i,
      ((C.Sig n 0 C.η₀)⁻¹ * dirMat (D n z) (stdBasis q r i) * (C.Sig n 0 C.η₀)⁻¹ *
        dirMat (D n z) (stdBasis q r i)).trace ≤ Cd) ∧
    (∀ ε > (0 : ℝ≥0∞), ∃ T : ℝ, 1 ≤ T ∧ ∀ᶠ n in atTop,
      ∑' j, (if T ≤ ‖ctr n j‖ then (ENNReal.ofReal ‖ctr n j‖ ^ s)⁻¹ else 0) ≤ ε)

lemma sig_symm_53f (C : CovData m q N) (n : ℕ) (u : Fin q → ℝ) (η : N) : (C.Sig n u η)ᵀ = C.Sig n u η :=
  (C.Sig_pd n u η).isHermitian

lemma inv_mul_sub_one_53f (C : CovData m q N) (n : ℕ) (u : Fin q → ℝ) (η : N) :
    (C.Sig n 0 C.η₀)⁻¹ * C.Sig n u η - 1 = (C.Sig n 0 C.η₀)⁻¹ * (C.Sig n u η - C.Sig n 0 C.η₀) := by
  have hu : IsUnit (C.Sig n 0 C.η₀).det := (C.Sig_pd n 0 C.η₀).det_pos.ne'.isUnit
  rw [Matrix.mul_sub, Matrix.nonsing_inv_mul _ hu]

/-- **`TailHSBody` from covariance-level data** (chaos matrix `C¹` by `chaosMat_matC1On_of_Sig_52j`, the bounds by
`trace_chaosMat_sq_le_gen` and `trace_dirMat_chaosDer_le_52j`). -/
theorem tailHSBody_of_sigData_53f {C : CovData m q N} {U : ℕ → Set (Fin q → ℝ)} {H₁ : Set N}
    (h : SigTailData_53f C U H₁) : TailHSBody C U H₁ := by
  obtain ⟨r, L, H₁', Hc, s, ctr, D, c, C₁, Cg, Cd, hc, hH₁, hH₁c, hcv, hcp, hint, hs1, hsk, hcov, hD, hDc, hDs, hbr,
    hE2, hD2, hlat⟩ := h
  have hψ : (fun p : EuclideanSpace ℝ (Fin r) => L p + C.η₀) 0 = C.η₀ := by simp
  refine ⟨r, L, H₁', Hc, s, ctr, fun n => chaosDer_52j C (fun p => L p + C.η₀) 0 n (D n),
    max (c⁻¹ ^ 2 * Cg) (c⁻¹ ^ 4 * Cd), hH₁, hH₁c, hcv, hcp, hint, hs1, hsk, hcov, ?_, ?_, hlat⟩
  · filter_upwards [hD, hDc] with n h1 h2 j
    exact chaosMat_matC1On_of_Sig_52j C (fun p => L p + C.η₀) hψ n (D n) (h1 j) (h2 j)
      (fun z _ i l => hDs n z i l)
  · filter_upwards [hbr, hE2, hD2] with n hbn hEn hDn j z hz
    have hb := hbn j z hz
    constructor
    · rw [C.comp_chaosMat (fun p => L p + C.η₀) hψ]
      have hE : (C.Ef n z.1 (L z.2 + C.η₀)).IsHermitian := by
        have h := C.St_symm n z.1 (L z.2 + C.η₀)
        rw [C.St_eq] at h
        have : (C.Ef n z.1 (L z.2 + C.η₀))ᵀ = C.Ef n z.1 (L z.2 + C.η₀) := by
          have h2 := congrArg (fun X => X - 1) h
          simpa [Matrix.transpose_add] using h2
        exact this
      have hsp : ∀ i, c ≤ 1 + hE.eigenvalues i := fun i =>
        (GaussianLean.eigenvalues_one_add_mem_of_quad' hE (St_quad_bracket_52j C n z.1 _ hb) i).1
      have hQ : IsOrth (1 : Matrix (Fin (m n)) (Fin (m n)) ℝ) := ⟨by simp, by simp⟩
      have hS : C.St n z.1 (L z.2 + C.η₀) = cj 1 (1 + C.Ef n z.1 (L z.2 + C.η₀)) := by
        rw [C.St_eq]; simp [cj]
      have h1 := trace_chaosMat_sq_le_gen (C' := C) hQ hE hc hsp hS
      have hEs : (C.Ef n z.1 (L z.2 + C.η₀))ᵀ = C.Ef n z.1 (L z.2 + C.η₀) := hE
      rw [hs2_of_symm hEs, ← C.trace_inv_mul_sub_one_sq_eq_Ef, inv_mul_sub_one_53f, ← Matrix.mul_assoc] at h1
      have hc2 : 0 ≤ c⁻¹ ^ 2 := by positivity
      refine h1.trans ?_
      calc c⁻¹ ^ 2 * ((C.Sig n 0 C.η₀)⁻¹ * (C.Sig n z.1 (L z.2 + C.η₀) - C.Sig n 0 C.η₀) * (C.Sig n 0 C.η₀)⁻¹ *
            (C.Sig n z.1 (L z.2 + C.η₀) - C.Sig n 0 C.η₀)).trace ≤ c⁻¹ ^ 2 * (Cg * (1 + ‖z.1‖) ^ 2) := by
            refine mul_le_mul_of_nonneg_left ?_ hc2
            simpa only [Matrix.mul_assoc] using hEn j z hz
        _ = (c⁻¹ ^ 2 * Cg) * (1 + ‖z.1‖) ^ 2 := by ring
        _ ≤ max (c⁻¹ ^ 2 * Cg) (c⁻¹ ^ 4 * Cd) * (1 + ‖z.1‖) ^ 2 :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
    · intro i
      have hsym : (dirMat (D n z) (stdBasis q r i))ᵀ = dirMat (D n z) (stdBasis q r i) := by
        ext a b; simp [dirMat, hDs n z b a]
      have h1 := trace_dirMat_chaosDer_le_52j C (fun p => L p + C.η₀) hψ n (D n) z (stdBasis q r i) hc hb hsym
      refine h1.trans ?_
      have hc4 : 0 ≤ c⁻¹ ^ 4 := by positivity
      exact (mul_le_mul_of_nonneg_left (hDn j z hz i) hc4).trans (le_max_right _ _)

/-- `x ⬝ (AᵀSA)x = (Ax) ⬝ S(Ax)`. -/
lemma dot_AtSA_53f {a b : ℕ} (A : Matrix (Fin a) (Fin b) ℝ) (S : Matrix (Fin a) (Fin a) ℝ) (x : Fin b → ℝ) :
    x ⬝ᵥ ((Aᵀ * S * A) *ᵥ x) = (A *ᵥ x) ⬝ᵥ (S *ᵥ (A *ᵥ x)) := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    Matrix.transpose_transpose]

/-- The entries of `AᵀSA`. -/
lemma AtSA_apply_53f {a b : ℕ} (A : Matrix (Fin a) (Fin b) ℝ) (S : Matrix (Fin a) (Fin a) ℝ) (i l : Fin b) :
    (Aᵀ * S * A) i l = ∑ k, ∑ j, (A j i * A k l) * S j k := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring

/-- The contrast derivative `AᵀDA`, entrywise. -/
def contrDer_53f {a b : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (A : Matrix (Fin a) (Fin b) ℝ)
    (D : Fin a → Fin a → E →L[ℝ] ℝ) : Fin b → Fin b → E →L[ℝ] ℝ :=
  fun i l => ∑ k, ∑ j, (A j i * A k l) • D j k

lemma dirMat_contrDer_53f {a b : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : Matrix (Fin a) (Fin b) ℝ) (D : Fin a → Fin a → E →L[ℝ] ℝ) (v : E) :
    dirMat (contrDer_53f A D) v = Aᵀ * dirMat D v * A := by
  ext i l
  rw [AtSA_apply_53f]
  simp [dirMat, contrDer_53f]

/-- **The covariance-level data pass to the contrasts** `AᵀΣA` (derivative `AᵀDA`; bracket on `range A`; both
traces by `trace_compress_53f`). -/
theorem SigTailData_53f.contr_53f {k : ℕ → ℕ} {C : CovData m q N} {U : ℕ → Set (Fin q → ℝ)} {H₁ : Set N}
    (A : ∀ n, Matrix (Fin (m n)) (Fin (k n)) ℝ) (hA : ∀ n, Function.Injective (A n).mulVec)
    (h : SigTailData_53f C U H₁) : SigTailData_53f (contrCov C A hA) U H₁ := by
  obtain ⟨r, L, H₁', Hc, s, ctr, D, c, C₁, Cg, Cd, hc, hH₁, hH₁c, hcv, hcp, hint, hs1, hsk, hcov, hD, hDc, hDs, hbr,
    hE2, hD2, hlat⟩ := h
  have hη : (contrCov C A hA).η₀ = C.η₀ := rfl
  have hSig : ∀ n u η, (contrCov C A hA).Sig n u η = (A n)ᵀ * C.Sig n u η * A n := fun _ _ _ => rfl
  refine ⟨r, L, H₁', Hc, s, ctr, fun n z => contrDer_53f (A n) (D n z), c, C₁, Cg, Cd, hc, hH₁, hH₁c, hcv, hcp,
    hint, hs1, hsk, hcov, ?_, ?_, ?_, ?_, ?_, ?_, hlat⟩
  · filter_upwards [hD] with n hn j z hz i l
    have e : (fun z : (Fin q → ℝ) × EuclideanSpace ℝ (Fin r) =>
        (contrCov C A hA).Sig n z.1 (L z.2 + (contrCov C A hA).η₀) i l) =
        fun z => ∑ k', ∑ j', (A n j' i * A n k' l) * C.Sig n z.1 (L z.2 + C.η₀) j' k' := by
      funext z; rw [hSig, hη, AtSA_apply_53f]
    rw [e]
    exact HasFDerivWithinAt.fun_sum fun k' _ => HasFDerivWithinAt.fun_sum fun j' _ =>
      (hn j z hz j' k').const_mul (A n j' i * A n k' l)
  · filter_upwards [hDc] with n hn j i l
    exact continuousOn_finsetSum _ fun k' _ => continuousOn_finsetSum _ fun j' _ =>
      (hn j j' k').const_smul (A n j' i * A n k' l)
  · intro n z i l
    simp only [contrDer_53f]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k' _ => Finset.sum_congr rfl fun j' _ => ?_
    rw [hDs n z k' j']; congr 1; ring
  · filter_upwards [hbr] with n hn j z hz x
    rw [hSig, hSig, hη, dot_AtSA_53f, dot_AtSA_53f]
    exact hn j z hz (A n *ᵥ x)
  · filter_upwards [hE2] with n hn j z hz
    rw [hSig, hSig, hη, ← Matrix.sub_mul, ← Matrix.mul_sub]
    refine le_trans ?_ (hn j z hz)
    have hM : (C.Sig n z.1 (L z.2 + C.η₀) - C.Sig n 0 C.η₀)ᵀ = C.Sig n z.1 (L z.2 + C.η₀) - C.Sig n 0 C.η₀ := by
      rw [Matrix.transpose_sub, sig_symm_53f, sig_symm_53f]
    exact trace_compress_53f (sig_symm_53f C n 0 C.η₀) hM (C.wh_whiten n C.η₀)
      ((contrCov C A hA).wh_whiten n C.η₀)
  · filter_upwards [hD2] with n hn j z hz i
    rw [dirMat_contrDer_53f, hSig, hη]
    refine le_trans ?_ (hn j z hz i)
    have hM : (dirMat (D n z) (stdBasis q r i))ᵀ = dirMat (D n z) (stdBasis q r i) := by
      ext a b; simp [dirMat, hDs n z b a]
    exact trace_compress_53f (sig_symm_53f C n 0 C.η₀) hM (C.wh_whiten n C.η₀)
      ((contrCov C A hA).wh_whiten n C.η₀)

/-- **`TailHSBody` of the contrasts from covariance-level data of the full data.** -/
theorem tailHSBody_contr_of_sigData_53f {k : ℕ → ℕ} {C : CovData m q N} {U : ℕ → Set (Fin q → ℝ)} {H₁ : Set N}
    (A : ∀ n, Matrix (Fin (m n)) (Fin (k n)) ℝ) (hA : ∀ n, Function.Injective (A n).mulVec)
    (h : SigTailData_53f C U H₁) : TailHSBody (contrCov C A hA) U H₁ :=
  tailHSBody_of_sigData_53f (h.contr_53f A hA)

end SigData

end MLEJets.Bridge.R53f
