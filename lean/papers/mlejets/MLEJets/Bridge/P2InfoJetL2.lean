import MLEJets.Bridge.P2InfoJet
import GaussianLean.Traces.NoisyBasisTraceL2

/-!
# `I_{n,aa} ≤ ½∫ s_a² dμ^ε_T` for an unbounded score symbol

Paper: `supp/part2.tex`, proof of `prop:nlbeta`(a), upper bounds: "By Lemma `gd-lem:bessel`(c), `eq:tr-noisyk` and
`|s_β^c| ≤ Cm_β`, `I_{n,ββ} ≤ C∫m_β² min{1, n(1+|ω|)^{-2β₀}}`." The smoothness score has a logarithmic envelope, so
`info_jet_le_integral` (bounded symbols, `P2NlMassHyp`) does not apply.

* **`P2CovData.info_le_integral_L2`**: on the concrete noisy model, for a jet coordinate `a ≠ e` whose normalised
  derivative is `Δₙₐ⁻¹∂_{u_a}f = s·f₀` with `s` measurable and `s²f₀ ∈ L¹`, `I_{n,aa} ≤ ½∫ s² k^ε_T f₀`.
  The trace link is `hs_l2Mat_noisyBasisN_L2`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton Metric Module
open GaussianLean.L2Noisy GaussianLean.L2Compression
open scoped ENNReal MatrixOrder

namespace P2CovData

variable {q r d : ℕ} {C : P2CovData q r d}

lemma whitenSqrt_eq_of (n : ℕ) {f0 : EuclideanSpace ℝ (Fin d) → ℝ} (hF0 : C.F n 0 C.η0 = f0) :
    C.whitenSqrt n * (C.whitenSqrt n)ᵀ = specCov volume (C.x n) f0 + C.σ0sq • 1 := by
  rw [whitenSqrt, transpose_sqrt, cfcSqrt_mul_cfcSqrt (C.Sig_pd n 0 C.η0), Sig_zero, Sf, hF0]

/-- **`I_{n,aa} ≤ ½∫ s² dμ^ε_T`, unbounded symbol** (`a ≠ e`, every design): `Δₙₐ⁻¹∂_{u_a}f = s f₀` with `s`
measurable and `s²f₀` integrable. -/
theorem info_le_integral_L2 (A : P2Atoms q r C.K) (n : ℕ) {f0 : EuclideanSpace ℝ (Fin d) → ℝ}
    (hF0 : C.F n 0 C.η0 = f0) (hpos : ∀ ω, 0 < f0 ω) (hfm : Measurable f0) {a : Fin q} (ha : a ≠ C.e)
    {s : EuclideanSpace ℝ (Fin d) → ℝ} (hsm : Measurable s)
    (hs : ∀ ω, (C.Δ n a)⁻¹ * C.dF n C.η0 a ω = s ω * f0 ω) (hs2 : Integrable (fun ω => s ω ^ 2 * f0 ω)) :
    (C.toModel A).Info n 0 (C.toModel A).η0 a a ≤ (∫ ω, s ω ^ 2 * gramDensEps volume (C.x n) f0 C.σ0sq ω) / 2 := by
  have hfi : Integrable f0 := hF0 ▸ C.F_int n 0 C.η0
  have hsf : Integrable (fun ω => s ω * f0 ω) := by
    refine ((hs2.add hfi).div_const 2).mono' (hsm.mul hfm).aestronglyMeasurable
      (Eventually.of_forall fun ω => ?_)
    have hf := (hpos ω).le
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hf]
    have : |s ω| ≤ (s ω ^ 2 + 1) / 2 := by nlinarith [sq_abs (s ω), abs_nonneg (s ω), sq_nonneg (|s ω| - 1)]
    calc |s ω| * f0 ω ≤ (s ω ^ 2 + 1) / 2 * f0 ω := mul_le_mul_of_nonneg_right this hf
      _ = (s ω ^ 2 * f0 ω + f0 ω) / 2 := by ring
  have hWW := C.whitenSqrt_eq_of n hF0
  have hI := congrFun (congrFun ((C.isCovModel A).toP2IsCovAt.Info_eq n) a) a
  rw [hI, Matrix.of_apply]
  change ((C.Sig n 0 C.η0)⁻¹ * C.dSig n C.η0 a * (C.Sig n 0 C.η0)⁻¹ * C.dSig n C.η0 a :
    Matrix (Fin (C.K n)) (Fin (C.K n)) ℝ).trace / 2 ≤ _
  have hwh := inv_whiten_eq (C.whitenSqrt_unit n) hWW
  have hwh' : (C.whitenSqrt n)⁻¹ * C.Sig n 0 C.η0 * (C.whitenSqrt n)⁻¹ᵀ = 1 := by
    rw [Sig_zero, Sf, hF0]; exact hwh
  have hdS : (C.whitenSqrt n)⁻¹ * C.dSig n C.η0 a * (C.whitenSqrt n)⁻¹ᵀ =
      l2Mat (noisyMeasN volume (C.K n)) (noisyBasisN f0 (C.x n) (C.whitenSqrt n)⁻¹ C.σ0sq)
        (Sum.elim (fun p => s p.1) fun _ => 0) := by
    have hsf' : (fun ω => s ω * f0 ω) = fun ω => (C.Δ n a)⁻¹ * C.dF n C.η0 a ω := by
      funext ω; rw [hs]
    rw [l2Mat_noisyBasisN (fun ω => (hpos ω).le) hfm hsm.aestronglyMeasurable hsf (C.x n) _ C.σ0sq_pos.le 0, hsf',
      specCov_const_mul, dSig, ite_eq_right_iff.2 (fun h => absurd h ha), zero_smul, add_zero, zero_mul,
      zero_smul, add_zero]
  rw [trace_whiten₂ hwh', hdS]
  set L := l2Mat (noisyMeasN volume (C.K n)) (noisyBasisN f0 (C.x n) (C.whitenSqrt n)⁻¹ C.σ0sq)
    (Sum.elim (fun p => s p.1) fun _ => 0) with hL
  have hsymm : ∀ i l, L i l = L l i := fun i l => by
    simp only [hL, l2Mat, Matrix.of_apply]; congr 1; funext z; ring
  have htr : (L * L).trace = ∑ i, ∑ l, L i l ^ 2 := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, sq]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by rw [hsymm l i]
  have hhs := hs_l2Mat_noisyBasisN_L2 (μ := volume) hpos hfm hfi (C.x n) (C.whitenSqrt n)
    (C.whitenSqrt_unit n) C.σ0sq_pos hWW hsm hs2
  rw [← hL] at hhs
  rw [htr]
  linarith

end P2CovData

end MLEJets.Bridge
