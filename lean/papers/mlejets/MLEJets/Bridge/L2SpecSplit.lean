import MLEJets.Bridge.P2L2BaseAtoms
import GaussianLean.Matrices.L2CompressionUnbdd

/-!
# (F1) for unbounded symbols by splitting off a set of small Christoffel mass (`lem:tr-sigma`, truncated case)

`eigen_l2Mat_of_range` gives the spectrum of `I + ΠGΠ` in `[c,C]` from `c ≤ 1 + g ≤ C` a.e. With measurement error the
ratio `f_p/f₀` is bounded only on `{|ω| ≤ A}` (`supp/part2.tex`, proof of `prop:nlbeta`(b), "Spectral ratio";
`supp/tool_lik.tex`, `thm:lk-verify`, truncated case): off a set `S` the symbol is only `1 + g ≥ 0`, with small
Christoffel mass. This file gives:

* **`eigen_l2Mat_of_range_split`**: `c ≤ 1 + g ≤ C` on `S`, `1 + g ≥ 0` off `S`, `∫_{Sᶜ}Π ≤ ε`,
  `∫_{Sᶜ}(1+g)Π ≤ ε'` give every eigenvalue of `I + ΠGΠ` in `[c(1−ε), C + ε']`;
* **`norm_l2Mat_le_of_split`**: then `‖ΠGΠ‖ ≤ max(C−1, 1−c) + ∫_{Sᶜ}|g|Π`;
* **`P2Atoms.l2Spec_split`**: the corresponding (F1) bounds (`specLo`, `specHi`, `sigR`) for `P2Atoms.withL2Spec`.
-/

namespace GaussianLean.L2Compression

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

variable {X : Type*} [MeasurableSpace X] {ν : Measure X} {k : ℕ} {φ : Fin k → X → ℝ}

/-- **(F1), split case**: `c ≤ 1 + g ≤ C` on a measurable `S`, `1 + g ≥ 0` off `S`, `|g|Π ∈ L¹`,
`∫_{Sᶜ}Π ≤ ε` and `∫_{Sᶜ}(1+g)Π ≤ ε'` give every eigenvalue of `I + ΠGΠ` in `[c(1−ε), C + ε']`. -/
theorem eigen_l2Mat_of_range_split (hφ : L2Ortho ν φ) {g : X → ℝ} (hgm : AEStronglyMeasurable g ν)
    (hgi : Integrable (fun x => |g x| * chrW φ x) ν) {S : Set X} (hS : MeasurableSet S) {c C ε ε' : ℝ}
    (hc : 0 ≤ c) (hC : 0 ≤ C) (hin : ∀ x ∈ S, c ≤ 1 + g x ∧ 1 + g x ≤ C) (hout : ∀ x ∉ S, 0 ≤ 1 + g x)
    (hε : ∫ x in Sᶜ, chrW φ x ∂ν ≤ ε) (hε' : ∫ x in Sᶜ, (1 + g x) * chrW φ x ∂ν ≤ ε') (i : Fin k) :
    c * (1 - ε) ≤ 1 + (l2Mat_isHermitian (ν := ν) φ g).eigenvalues i ∧
      1 + (l2Mat_isHermitian (ν := ν) φ g).eigenvalues i ≤ C + ε' := by
  refine AsymptoticStats.eigenvalues_one_add_mem_of_quad _ (fun v => ?_) i
  have hL := memLp_lin hφ v
  have hL2 : Integrable (fun x => lin φ v x ^ 2) ν := hL.integrable_sq
  have hgL : Integrable (fun x => g x * lin φ v x ^ 2) ν := integrable_symb_mul_lin_sq hφ hgm hgi v
  have hC0 := integrable_chrW hφ
  have hvv : v ⬝ᵥ v = ∫ x, lin φ v x ^ 2 ∂ν := by
    rw [integral_lin_sq hφ]; simp [dotProduct, sq]
  have hi1 : Integrable (fun x => (1 + g x) * lin φ v x ^ 2) ν :=
    (hL2.add hgL).congr (Filter.Eventually.of_forall fun x => by simp only [Pi.add_apply]; ring)
  have hq : v ⬝ᵥ ((1 + l2Mat ν φ g) *ᵥ v) = ∫ x, (1 + g x) * lin φ v x ^ 2 ∂ν := by
    rw [add_mulVec, one_mulVec, dotProduct_add, quad_l2Mat_of_integrable hφ hgm hgi, hvv,
      ← integral_add hL2 hgL]
    congr 1; ext x; ring
  have hgC : Integrable (fun x => (1 + g x) * chrW φ x) ν := by
    refine (hC0.add hgi).mono' ((aestronglyMeasurable_const.add hgm).mul hC0.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x => ?_)
    have h0 := chrW_nonneg φ x
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h0]
    simp only [Pi.add_apply]
    nlinarith [abs_add_le 1 (g x), abs_one (α := ℝ)]
  have hv0 : 0 ≤ v ⬝ᵥ v := by rw [hvv]; exact integral_nonneg fun x => sq_nonneg _
  -- `∫_{Sᶜ} lin² ≤ (v⬝v) ε`
  have hout2 : ∫ x in Sᶜ, lin φ v x ^ 2 ∂ν ≤ (v ⬝ᵥ v) * ε := by
    calc ∫ x in Sᶜ, lin φ v x ^ 2 ∂ν ≤ ∫ x in Sᶜ, (v ⬝ᵥ v) * chrW φ x ∂ν :=
          setIntegral_mono hL2.integrableOn (hC0.const_mul _).integrableOn fun x => lin_sq_le' φ v x
      _ = (v ⬝ᵥ v) * ∫ x in Sᶜ, chrW φ x ∂ν := integral_const_mul _ _
      _ ≤ (v ⬝ᵥ v) * ε := mul_le_mul_of_nonneg_left hε hv0
  have hsplit2 := integral_add_compl hS hL2
  have hsplit1 := integral_add_compl hS hi1
  rw [hq]
  constructor
  · -- lower bound
    have hlo : ∫ x in S, c * lin φ v x ^ 2 ∂ν ≤ ∫ x in S, (1 + g x) * lin φ v x ^ 2 ∂ν :=
      setIntegral_mono_on (hL2.const_mul c).integrableOn hi1.integrableOn hS fun x hx =>
        mul_le_mul_of_nonneg_right (hin x hx).1 (sq_nonneg _)
    have hnn : 0 ≤ ∫ x in Sᶜ, (1 + g x) * lin φ v x ^ 2 ∂ν :=
      setIntegral_nonneg hS.compl fun x hx => mul_nonneg (hout x hx) (sq_nonneg _)
    rw [integral_const_mul] at hlo
    rw [← hsplit1]
    have : c * (1 - ε) * (v ⬝ᵥ v) ≤ c * ∫ x in S, lin φ v x ^ 2 ∂ν := by
      have h1 : (v ⬝ᵥ v) - (v ⬝ᵥ v) * ε ≤ ∫ x in S, lin φ v x ^ 2 ∂ν := by
        rw [hvv] at hout2 ⊢; linarith
      calc c * (1 - ε) * (v ⬝ᵥ v) = c * ((v ⬝ᵥ v) - (v ⬝ᵥ v) * ε) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h1 hc
    linarith
  · -- upper bound
    have hup : ∫ x in S, (1 + g x) * lin φ v x ^ 2 ∂ν ≤ ∫ x in S, C * lin φ v x ^ 2 ∂ν :=
      setIntegral_mono_on hi1.integrableOn (hL2.const_mul C).integrableOn hS fun x hx =>
        mul_le_mul_of_nonneg_right (hin x hx).2 (sq_nonneg _)
    have hup2 : ∫ x in Sᶜ, (1 + g x) * lin φ v x ^ 2 ∂ν ≤ ∫ x in Sᶜ, (v ⬝ᵥ v) * ((1 + g x) * chrW φ x) ∂ν :=
      setIntegral_mono_on hi1.integrableOn (hgC.const_mul _).integrableOn hS.compl fun x hx => by
        have := mul_le_mul_of_nonneg_left (lin_sq_le' φ v x) (hout x hx)
        linarith
    rw [integral_const_mul] at hup hup2
    have hS2 : ∫ x in S, lin φ v x ^ 2 ∂ν ≤ v ⬝ᵥ v := by
      rw [hvv]; exact setIntegral_le_integral hL2 (Filter.Eventually.of_forall fun x => sq_nonneg _)
    have h3 : (v ⬝ᵥ v) * ∫ x in Sᶜ, (1 + g x) * chrW φ x ∂ν ≤ (v ⬝ᵥ v) * ε' :=
      mul_le_mul_of_nonneg_left hε' hv0
    have h4 : C * ∫ x in S, lin φ v x ^ 2 ∂ν ≤ C * (v ⬝ᵥ v) := mul_le_mul_of_nonneg_left hS2 hC
    rw [← hsplit1]
    nlinarith

/-- **`‖ΠGΠ‖` in the split case**: `c ≤ 1 + g ≤ C` on `S` and `|g|Π ∈ L¹` give
`‖ΠGΠ‖ ≤ max(C−1, 1−c) + ∫_{Sᶜ}|g|Π`. -/
theorem norm_l2Mat_le_of_split (hφ : L2Ortho ν φ) {g : X → ℝ} (hgm : AEStronglyMeasurable g ν)
    (hgi : Integrable (fun x => |g x| * chrW φ x) ν) {S : Set X} (hS : MeasurableSet S) {c C : ℝ}
    (hin : ∀ x ∈ S, c ≤ 1 + g x ∧ 1 + g x ≤ C) (hcC : c ≤ C) :
    ‖l2Mat ν φ g‖ ≤ max (C - 1) (1 - c) + ∫ x, Sᶜ.indicator (fun x => |g x|) x * chrW φ x ∂ν := by
  have hδ : 0 ≤ max (C - 1) (1 - c) := by
    rcases le_total 1 C with h | h
    · exact le_max_of_le_left (by linarith)
    · exact le_max_of_le_right (by linarith)
  refine norm_l2Mat_le_split hφ hgm (hgm.norm.indicator hS.compl) (fun x => ?_) ?_ hδ fun x => ?_
  · by_cases hx : x ∈ Sᶜ
    · rw [Set.indicator_of_mem hx]; exact abs_nonneg _
    · rw [Set.indicator_of_notMem hx]
  · refine hgi.mono' ((hgm.norm.indicator hS.compl).mul (integrable_chrW hφ).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x => ?_)
    have h0 := chrW_nonneg φ x
    by_cases hx : x ∈ Sᶜ
    · rw [Set.indicator_of_mem hx]
      simp only [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_nonneg h0, le_refl]
    · rw [Set.indicator_of_notMem hx, zero_mul, norm_zero]
      exact mul_nonneg (abs_nonneg _) h0
  · by_cases hx : x ∈ S
    · have h := hin x hx
      rw [Set.indicator_of_notMem (show x ∉ Sᶜ from fun h' => h' hx), add_zero, abs_le]
      constructor
      · have := le_max_right (C - 1) (1 - c); linarith
      · have := le_max_left (C - 1) (1 - c); linarith
    · rw [Set.indicator_of_mem (show x ∈ Sᶜ from hx)]
      exact le_add_of_nonneg_left hδ

end GaussianLean.L2Compression

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton GaussianLean.L2Compression
open scoped Matrix.Norms.L2Operator

variable {q r : ℕ} {X : Type*} [MeasurableSpace X] {N : ℕ → ℕ}

/-- **(F1) bounds for `withL2Spec` atoms at one `(n,u,η)`, split case**: with `g = r_{u,η}`, `Nₙ ≥ 1`, `c > 0`,
`c ≤ 1 + g ≤ C` on `S`, `1 + g ≥ 0` off `S`, `∫_{Sᶜ}Π ≤ ε`, `∫_{Sᶜ}(1+g)Π ≤ ε'` and `∫_{Sᶜ}|g|Π ≤ ε'`:
`specLo ≥ c(1−ε)`, `specHi ≤ C + ε'`, `sigR ≤ max(C−1,1−c) + ε'`. -/
theorem P2Atoms.l2Spec_split (A : P2Atoms q r N) (R : L2Rep q (P2Vec r) N X) {n : ℕ} (hn : 0 < N n)
    {u : P2Vec q} {η : P2Vec r} (hgm : AEStronglyMeasurable (R.r n u.ofLp η) (R.ν n))
    (hgi : Integrable (fun x => |R.r n u.ofLp η x| * chrW (R.φ n) x) (R.ν n)) {S : Set X} (hS : MeasurableSet S)
    {c C ε ε' : ℝ} (hc : 0 ≤ c) (hcC : c ≤ C) (hin : ∀ x ∈ S, c ≤ 1 + R.r n u.ofLp η x ∧ 1 + R.r n u.ofLp η x ≤ C)
    (hout : ∀ x ∉ S, 0 ≤ 1 + R.r n u.ofLp η x) (hε : ∫ x in Sᶜ, chrW (R.φ n) x ∂R.ν n ≤ ε)
    (hε' : ∫ x in Sᶜ, (1 + R.r n u.ofLp η x) * chrW (R.φ n) x ∂R.ν n ≤ ε')
    (hε'' : ∫ x in Sᶜ, |R.r n u.ofLp η x| * chrW (R.φ n) x ∂R.ν n ≤ ε') :
    c * (1 - ε) ≤ (A.withL2Spec R).specLo n u η ∧ (A.withL2Spec R).specHi n u η ≤ C + ε' ∧
      (A.withL2Spec R).sigR n u η ≤ max (C - 1) (1 - c) + ε' := by
  haveI : Nonempty (Fin (N n)) := ⟨⟨0, hn⟩⟩
  have hC : 0 ≤ C := hc.trans hcC
  have he := fun i => eigen_l2Mat_of_range_split (R.ortho n) hgm hgi hS hc hC hin hout hε hε' i
  refine ⟨le_ciInf fun i => (he i).1, ciSup_le fun i => (he i).2, ?_⟩
  show ‖l2Mat (R.ν n) (R.φ n) (R.r n u.ofLp η)‖ ≤ _
  refine (norm_l2Mat_le_of_split (R.ortho n) hgm hgi hS hin hcC).trans (add_le_add le_rfl ?_)
  have e : ∫ x, Sᶜ.indicator (fun x => |R.r n u.ofLp η x|) x * chrW (R.φ n) x ∂R.ν n =
      ∫ x in Sᶜ, |R.r n u.ofLp η x| * chrW (R.φ n) x ∂R.ν n := by
    rw [← integral_indicator hS.compl]
    congr 1; ext x
    by_cases hx : x ∈ Sᶜ
    · simp [Set.indicator_of_mem hx]
    · simp [Set.indicator_of_notMem hx]
  rw [e]; exact hε''

end MLEJets.Bridge
