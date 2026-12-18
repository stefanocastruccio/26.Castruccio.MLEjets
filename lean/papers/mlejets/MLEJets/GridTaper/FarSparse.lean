import MLEJets.GridTaper.Sparse
import MLEJets.GridTaper.TaperGrad
import GaussianLean.Matrices.SchurOpNorm
import GaussianLean.Tapers.RateTools
import GaussianLean.Matrices.RealComplexCovariance

/-!
# `lem:far-sparse`: normalised covariance and pseudo-covariance on a sparse lattice (route 4)

For a finite `S ⊂ C_h^δ` whose distinct points differ by `a q`, `q ∈ ℤ^d∖{0}`, and with `k + l ∈ aℤ^d∖{0}` for all
`k, l ∈ S` (the lattice `𝒦_R`, `a = 2πR/L_χ`, in an open half-space), the matrices
`Ĉ_{kl} = ⟨Φa^k,Φa^l⟩_F / (2κ{F(k)F(l)}^{1/2})`, `P̂_{kl} = ⟨Φa^k,Φa^{-l}⟩_F / (2κ{F(k)F(l)}^{1/2})`
(`farC`, `farP`, `2κ = (2π)^d‖χ‖₂²`) satisfy, if the diagonal relative error `|‖Φa^k‖² - 2κF(k)| ≤ e·2κF(k)` holds
at `±k`, `‖Ĉ - I‖ ≤ e + (1+e)(C a^{-M} + C #S h^M)` and `‖P̂‖ ≤ (1+e)(C a^{-M} + C #S h^M)` (`far_sparse_matrices`),
by `taper_two`, the separated-lattice sums `sep_sum_le` (`lattice_sep_sum`) and Schur's test (`l2_opNorm_le_of_sym_rowsum`);
`eq:far-real` (`far_real`) then bounds the real covariance `‖N(Ĉ,P̂) - I‖`, i.e. `far-H2` with `ε'_n = 0`.
`far_sparse_grid` takes `e = η` from `lem:taper`(1) (`taper_one_grad`; points of `B_h` have `|k| ≥ π/(4h) → ∞`).

`far_sparse_matrices_unif`: the same with `C`, `h₀` depending only on the class constants (uniformly over `𝒢_h`).
The `O(h)` diagonal and the assembled uniform statement are `taper_one_lip_unif`, `far_sparse_unif`
(`MLEJets.Partials19a`). Not covered (see `COVERAGE_mlejets.md`): `GridHyp`, `LipAt` for `F_h = g_h`
(`lem:fold`, `lem:foldgen` for a single `g`), and the identification of `E X_k \bar X_l`, `E X_k X_l` with `Pkl`
(`eq:form`).
-/

noncomputable section
set_option linter.unusedSectionVars false
namespace GaussianLean.TaperGrid
open MeasureTheory Complex Set GaussianLean.Taper GaussianLean.Poisson
open scoped Real RealInnerProductSpace Matrix.Norms.L2Operator
set_option autoImplicit false

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- `2κ = (2π)^d ‖χ‖₂²`. -/
def twoKappa (χ : E → ℝ) : ℝ := (2 * π) ^ d * ∫ x, χ x ^ 2

/-- Normalised covariance `Ĉ_{kl} = ⟨Φa^k,Φa^l⟩_F / {2κF(k) · 2κF(l)}^{1/2}` on `S`. -/
def farC (F : E → ℝ) (h : ℝ) (χ : E → ℝ) (S : Finset E) : Matrix S S ℂ := fun k l =>
  Pkl F h χ k l / ((Real.sqrt (twoKappa χ * F k * (twoKappa χ * F l)) : ℝ) : ℂ)

/-- Normalised pseudo-covariance `P̂_{kl} = ⟨Φa^k,Φa^{-l}⟩_F / {2κF(k) · 2κF(l)}^{1/2}` on `S`. -/
def farP (F : E → ℝ) (h : ℝ) (χ : E → ℝ) (S : Finset E) : Matrix S S ℂ := fun k l =>
  Pkl F h χ k (-l) / ((Real.sqrt (twoKappa χ * F k * (twoKappa χ * F l)) : ℝ) : ℂ)

lemma twoKappa_pos {χ : E → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0) : 0 < twoKappa χ := by
  have := integral_norm_sq_chiHat_pos hχ hne
  rwa [integral_norm_sq_chiHat hχ] at this

lemma Pkl_self (F : E → ℝ) (h : ℝ) (χ : E → ℝ) (k : E) : Pkl F h χ k k = (Nk F h χ k : ℂ) := by
  unfold Pkl Nk
  rw [← integral_complex_ofReal]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  simp only
  rw [Complex.conj_mul']
  push_cast; ring

lemma neg_mem_Chd {h δ : ℝ} {k : E} (hk : k ∈ Chd h δ) : -k ∈ Chd h δ := by
  intro i
  simpa [PiLp.neg_apply, abs_neg] using hk i

/-- Entry transfer from the exact normalisation `{‖Φa^k‖²‖Φa^l‖²}^{1/2}` to `{w_k w_l}^{1/2}`. -/
lemma entry_transfer {P : ℂ} {νk νl wk wl e T : ℝ} (hwk : 0 < wk) (hwl : 0 < wl) (he : 0 ≤ e) (he1 : e < 1)
    (hk : |νk - wk| ≤ e * wk) (hl : |νl - wl| ≤ e * wl) (hT : ‖P‖ / Real.sqrt (νk * νl) ≤ T) :
    ‖P / ((Real.sqrt (wk * wl) : ℝ) : ℂ)‖ ≤ (1 + e) * T := by
  have hνk : 0 < νk := by
    have := (abs_le.mp hk).1; nlinarith
  have hνl : 0 < νl := by
    have := (abs_le.mp hl).1; nlinarith
  have hs : 0 < Real.sqrt (νk * νl) := Real.sqrt_pos.mpr (mul_pos hνk hνl)
  have ht : 0 < Real.sqrt (wk * wl) := Real.sqrt_pos.mpr (mul_pos hwk hwl)
  have hst : Real.sqrt (νk * νl) ≤ (1 + e) * Real.sqrt (wk * wl) := by
    rw [← Real.sqrt_sq (by linarith : (0 : ℝ) ≤ 1 + e), ← Real.sqrt_mul (by positivity)]
    refine Real.sqrt_le_sqrt ?_
    have h1 : νk ≤ (1 + e) * wk := by have := (abs_le.mp hk).2; linarith
    have h2 : νl ≤ (1 + e) * wl := by have := (abs_le.mp hl).2; linarith
    calc νk * νl ≤ ((1 + e) * wk) * ((1 + e) * wl) :=
          mul_le_mul h1 h2 hνl.le (by positivity)
      _ = (1 + e) ^ 2 * (wk * wl) := by ring
  have hT0 : 0 ≤ T := le_trans (by positivity) hT
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg ht.le]
  have hP : ‖P‖ ≤ T * Real.sqrt (νk * νl) := by rwa [div_le_iff₀ hs] at hT
  rw [div_le_iff₀ ht]
  calc ‖P‖ ≤ T * Real.sqrt (νk * νl) := hP
    _ ≤ T * ((1 + e) * Real.sqrt (wk * wl)) := mul_le_mul_of_nonneg_left hst hT0
    _ = (1 + e) * T * Real.sqrt (wk * wl) := by ring

set_option maxHeartbeats 1000000 in
/-- **`lem:far-sparse`, matrix bounds, uniformly over the class** (given the diagonal relative error `e`): for `M > d`
there are `C`, `h₀ > 0`, depending only on `β, C_f, c₀, C_I` (hypotheses (i), (iii), (iv)), `χ`, `δ`, `M`, such that
for every family `F` in the class (`GridHyp F β Cf c0 CI`; e.g. `F_h = g_h`, `g ∈ 𝒢_h`), for `h ≤ h₀`, `a > 0`, `0 ≤ e < 1` and every finite `S ⊂ C_h^δ` with `F_h(-k) = F_h(k)`, diagonal relative
errors `≤ e` at `±k`, distinct points differing by `a q` (`q ∈ ℤ^d∖{0}`) and `-l - k ∈ aℤ^d∖{0}` for all `k, l ∈ S`:
`‖Ĉ - I‖ ≤ e + (1+e)(C a^{-M} + C #S h^M)` and `‖P̂‖ ≤ (1+e)(C a^{-M} + C #S h^M)`. -/
theorem far_sparse_matrices_unif {β Cf c0 CI δ : ℝ} (hβ : 0 ≤ β) (hCf : 0 < Cf) (hc0 : 0 < c0) (hCI : 0 ≤ CI)
    {χ : E → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0) (hδ : 0 < δ) (hδ1 : δ ≤ 1) {M : ℝ} (hM : (d : ℝ) < M) :
    ∃ C, 0 ≤ C ∧ ∃ h0 > 0, ∀ F : ℝ → E → ℝ, GridHyp F β Cf c0 CI →
      ∀ h : ℝ, 0 < h → h ≤ h0 → ∀ a : ℝ, 0 < a → ∀ e : ℝ, 0 ≤ e → e < 1 →
      ∀ S : Finset E, (∀ k ∈ S, k ∈ Chd h δ) → (∀ k ∈ S, F h (-k) = F h k) →
      (∀ k ∈ S, |Nk (F h) h χ k - twoKappa χ * F h k| ≤ e * (twoKappa χ * F h k) ∧
        |Nk (F h) h χ (-k) - twoKappa χ * F h (-k)| ≤ e * (twoKappa χ * F h (-k))) →
      (∀ k ∈ S, ∀ l ∈ S, k ≠ l → ∃ q : Fin d → ℤ, q ≠ 0 ∧ l = k + a • zE q) →
      (∀ k ∈ S, ∀ l ∈ S, ∃ q : Fin d → ℤ, q ≠ 0 ∧ -l = k + a • zE q) →
        ‖farC (F h) h χ S - 1‖ ≤ e + (1 + e) * (C * a ^ (-M) + C * S.card * h ^ M) ∧
          ‖farP (F h) h χ S‖ ≤ (1 + e) * (C * a ^ (-M) + C * S.card * h ^ M) := by
  have hM0 : 0 ≤ M := le_trans (Nat.cast_nonneg _) hM.le
  obtain ⟨C2, hC2, h0, hh0, hbound⟩ := taper_two_unif hβ hCf hc0 hCI hχ hne hδ hδ1 M hM0
  obtain ⟨C3, hC3, hsep'⟩ := sep_sum_le (d := d) hM
  have hsep : ∀ a : ℝ, 0 < a → ∀ (T : Finset E) (v : E → E), Set.InjOn v T →
      (∀ l ∈ T, ∃ q : Fin d → ℤ, q ≠ 0 ∧ v l = a • zE q) → ∑ l ∈ T, (1 + ‖v l‖) ^ (-M) ≤ C3 * a ^ (-M) := by
    intro a ha T v hv hq
    choose! qf hqf0 hqf using hq
    exact hsep' a ha T qf (fun l hl l' hl' he => hv hl hl' (by rw [hqf l hl, hqf l' hl', he])) hqf0 v hqf
  have hN0 := twoKappa_pos hχ hne
  refine ⟨C2 * C3 + C2, by positivity, min h0 1, lt_min hh0 one_pos,
    fun F hF h hh hh0'' a ha e he he1 S hS hev hdiag hdiff hsum => ?_⟩
  have hh0' : h ≤ h0 := hh0''.trans (min_le_left _ _)
  have hFp : ∀ ω, 0 < F h ω := (hF.ratio h hh (hh0''.trans (min_le_right _ _))).pos
  have hw : ∀ ω, 0 < twoKappa χ * F h ω := fun ω => mul_pos hN0 (hFp ω)
  have hhM : 0 ≤ h ^ M := Real.rpow_nonneg hh.le M
  have haM : 0 ≤ a ^ (-M) := Real.rpow_nonneg ha.le _
  set B := C2 * C3 + C2 with hB
  -- off-diagonal majorants
  set ψ : E → E → ℝ := fun k l => (1 + e) * (C2 * (1 + ‖k - l‖) ^ (-M) + C2 * h ^ M) with hψ
  set ψP : E → E → ℝ := fun k l => (1 + e) * (C2 * (1 + ‖k + l‖) ^ (-M) + C2 * h ^ M) with hψP
  have hrowsum : ∀ (T : Finset E) (v : E → E), Set.InjOn v T →
      (∀ l ∈ T, ∃ q : Fin d → ℤ, q ≠ 0 ∧ v l = a • zE q) → T.card ≤ S.card →
      ∑ l ∈ T, (1 + e) * (C2 * (1 + ‖v l‖) ^ (-M) + C2 * h ^ M) ≤
        (1 + e) * (B * a ^ (-M) + B * S.card * h ^ M) := by
    intro T v hv hq hcard
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    have h1 := hsep a ha T v hv hq
    have h2 : (T.card : ℝ) ≤ S.card := by exact_mod_cast hcard
    have : C2 * (∑ l ∈ T, (1 + ‖v l‖) ^ (-M)) ≤ C2 * (C3 * a ^ (-M)) := mul_le_mul_of_nonneg_left h1 hC2
    have h3 : (T.card : ℝ) * (C2 * h ^ M) ≤ S.card * (C2 * h ^ M) :=
      mul_le_mul_of_nonneg_right h2 (by positivity)
    nlinarith [mul_nonneg hC2 hC3, mul_nonneg (mul_nonneg hC2 hC3) haM, mul_nonneg hC2 haM,
      mul_nonneg (mul_nonneg (mul_nonneg hC2 hC3) (Nat.cast_nonneg S.card : (0 : ℝ) ≤ S.card)) hhM]
  have hB0 : 0 ≤ (1 + e) * (B * a ^ (-M) + B * S.card * h ^ M) := by positivity
  constructor
  · -- covariance
    set φ' : E → E → ℝ := fun k l => if k = l then e else ψ k l with hφ'
    refine GaussianLean.l2_opNorm_le_of_sym_rowsum _ (fun k l : S => φ' k l) (by positivity) ?_ ?_ ?_
    · intro k l
      by_cases hkl : (k : E) = l
      · have : k = l := Subtype.ext hkl
        subst this
        simp only [φ', ite_eq_left rfl, Matrix.sub_apply, Matrix.one_apply_eq, farC, Pkl_self]
        have hwk := hw k
        rw [Real.sqrt_mul_self hwk.le]
        rw [show ((Nk (F h) h χ k : ℝ) : ℂ) / ((twoKappa χ * F h k : ℝ) : ℂ) - 1 =
            ((Nk (F h) h χ k / (twoKappa χ * F h k) - 1 : ℝ) : ℂ) by push_cast; ring]
        rw [Complex.norm_real, Real.norm_eq_abs,
          show Nk (F h) h χ k / (twoKappa χ * F h k) - 1 = (Nk (F h) h χ k - twoKappa χ * F h k) /
            (twoKappa χ * F h k) by have := (hFp k).ne'; have := hN0.ne'; field_simp, abs_div, abs_of_pos hwk, div_le_iff₀ hwk]
        exact (hdiag k k.2).1
      · have hne' : k ≠ l := fun h' => hkl (congrArg Subtype.val h')
        simp only [φ', ite_eq_right hkl, Matrix.sub_apply, Matrix.one_apply_ne hne', sub_zero, farC]
        exact entry_transfer (hw k) (hw l) he he1 (hdiag k k.2).1 (hdiag l l.2).1
          (hbound F hF h hh hh0' k (hS k k.2) l (hS l l.2))
    · intro k l
      simp only [φ', ψ]
      by_cases hkl : (k : E) = l
      · rw [ite_eq_left hkl, ite_eq_left hkl.symm]
      · rw [ite_eq_right hkl, ite_eq_right (Ne.symm hkl), norm_sub_rev]
    · intro k
      rw [Finset.sum_coe_sort S (φ' k), ← Finset.add_sum_erase S _ k.2]
      simp only [φ', ite_eq_left rfl]
      have : ∑ l ∈ S.erase k, (if (k : E) = l then e else ψ k l) =
          ∑ l ∈ S.erase k, (1 + e) * (C2 * (1 + ‖(fun l => l - (k : E)) l‖) ^ (-M) + C2 * h ^ M) := by
        refine Finset.sum_congr rfl fun l hl => ?_
        rw [ite_eq_right (Finset.ne_of_mem_erase hl).symm, norm_sub_rev]
      rw [this]
      have := hrowsum (S.erase k) (fun l => l - (k : E)) (fun x _ y _ hxy => sub_left_injective hxy)
        (fun l hl => by
          obtain ⟨q, hq0, hq⟩ := hdiff k k.2 l (Finset.mem_of_mem_erase hl) (Finset.ne_of_mem_erase hl).symm
          exact ⟨q, hq0, by rw [hq]; abel⟩)
        (Finset.card_erase_le)
      linarith
  · -- pseudo-covariance
    refine GaussianLean.l2_opNorm_le_of_sym_rowsum _ (fun k l : S => ψP k l) (by positivity) ?_ ?_ ?_
    · intro k l
      simp only [farP, ψP]
      have hFl : F h l = F h (-(l : E)) := (hev l l.2).symm
      rw [hFl]
      have := entry_transfer (hw k) (hw (-(l : E))) he he1 (hdiag k k.2).1 (hdiag l l.2).2
        (hbound F hF h hh hh0' k (hS k k.2) (-(l : E)) (neg_mem_Chd (hS l l.2)))
      rwa [sub_neg_eq_add] at this
    · intro k l
      simp only [ψP, add_comm (k : E)]
    · intro k
      rw [Finset.sum_coe_sort S (ψP k)]
      have : ∑ l ∈ S, ψP k l =
          ∑ l ∈ S, (1 + e) * (C2 * (1 + ‖(fun l => -l - (k : E)) l‖) ^ (-M) + C2 * h ^ M) := by
        refine Finset.sum_congr rfl fun l _ => ?_
        simp only [ψP]
        rw [show -l - (k : E) = -((k : E) + l) by abel, norm_neg]
      rw [this]
      exact hrowsum S (fun l => -l - (k : E)) (fun x _ y _ hxy => by simpa using hxy)
        (fun l hl => by
          obtain ⟨q, hq0, hq⟩ := hsum k k.2 l hl
          exact ⟨q, hq0, by rw [hq]; abel⟩) le_rfl

/-- **`lem:far-sparse`, matrix bounds** for one family `F` (corollary of `far_sparse_matrices_unif`). -/
theorem far_sparse_matrices {F : ℝ → E → ℝ} {β Cf c0 CI δ : ℝ} (hF : GridHyp F β Cf c0 CI)
    {χ : E → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0) (hδ : 0 < δ) (hδ1 : δ ≤ 1) {M : ℝ} (hM : (d : ℝ) < M) :
    ∃ C, 0 ≤ C ∧ ∃ h0 > 0, ∀ h : ℝ, 0 < h → h ≤ h0 → ∀ a : ℝ, 0 < a → ∀ e : ℝ, 0 ≤ e → e < 1 →
      ∀ S : Finset E, (∀ k ∈ S, k ∈ Chd h δ) → (∀ k ∈ S, F h (-k) = F h k) →
      (∀ k ∈ S, |Nk (F h) h χ k - twoKappa χ * F h k| ≤ e * (twoKappa χ * F h k) ∧
        |Nk (F h) h χ (-k) - twoKappa χ * F h (-k)| ≤ e * (twoKappa χ * F h (-k))) →
      (∀ k ∈ S, ∀ l ∈ S, k ≠ l → ∃ q : Fin d → ℤ, q ≠ 0 ∧ l = k + a • zE q) →
      (∀ k ∈ S, ∀ l ∈ S, ∃ q : Fin d → ℤ, q ≠ 0 ∧ -l = k + a • zE q) →
        ‖farC (F h) h χ S - 1‖ ≤ e + (1 + e) * (C * a ^ (-M) + C * S.card * h ^ M) ∧
          ‖farP (F h) h χ S‖ ≤ (1 + e) * (C * a ^ (-M) + C * S.card * h ^ M) := by
  obtain ⟨C, hC, h0, hh0, H⟩ :=
    far_sparse_matrices_unif hF.beta_nonneg hF.Cf_pos hF.c0_pos hF.CI_nonneg hχ hne hδ hδ1 hM
  exact ⟨C, hC, h0, hh0, H F hF⟩

/-- **`lem:far-sparse`** (assembled, `o(1)` diagonal): under (i)–(iv) of `sec:taper` (`GridHyp`, `GridGrad`) with
`F_h` even, for every `η ∈ (0,1)` and `M > d` there are `C`, `ρ`, `h₀ > 0` such that for `h ≤ h₀`, `a > 0` and every
finite `S ⊂ C_h^δ ∩ {|k| ≥ ρ}` with the lattice/half-space structure, `‖Ĉ - I‖ ≤ η + (1+η)(C a^{-M} + C #S h^M)`,
`‖P̂‖ ≤ (1+η)(C a^{-M} + C #S h^M)`, and the real covariance of `(Re X_k, Im X_k)`, normalised by `D_g`, satisfies
`‖N(Ĉ,P̂) - I‖ ≤ η + 2(1+η)(C a^{-M} + C #S h^M)` (`far-H2`, `ε'_n = 0`). -/
theorem far_sparse_grid {F : ℝ → E → ℝ} {β Cf c0 CI Cg δ : ℝ} (hF : GridHyp F β Cf c0 CI) (hg : GridGrad F Cg)
    (heven : ∀ h, 0 < h → ∀ ω, F h (-ω) = F h ω)
    {χ : E → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0) (hδ : 0 < δ) (hδ1 : δ ≤ 1) {M : ℝ} (hM : (d : ℝ) < M)
    (η : ℝ) (hη : 0 < η) (hη1 : η < 1) :
    ∃ C, 0 ≤ C ∧ ∃ ρ : ℝ, ∃ h0 > 0, ∀ h : ℝ, 0 < h → h ≤ h0 → ∀ a : ℝ, 0 < a →
      ∀ S : Finset E, (∀ k ∈ S, k ∈ Chd h δ ∧ ρ ≤ ‖k‖) →
      (∀ k ∈ S, ∀ l ∈ S, k ≠ l → ∃ q : Fin d → ℤ, q ≠ 0 ∧ l = k + a • zE q) →
      (∀ k ∈ S, ∀ l ∈ S, ∃ q : Fin d → ℤ, q ≠ 0 ∧ -l = k + a • zE q) →
        ‖farC (F h) h χ S - 1‖ ≤ η + (1 + η) * (C * a ^ (-M) + C * S.card * h ^ M) ∧
          ‖farP (F h) h χ S‖ ≤ (1 + η) * (C * a ^ (-M) + C * S.card * h ^ M) ∧
          ‖GaussianLean.realCov (farC (F h) h χ S) (farP (F h) h χ S) - 1‖ ≤
            η + 2 * ((1 + η) * (C * a ^ (-M) + C * S.card * h ^ M)) := by
  obtain ⟨C, hC, h1, hh1, hmat⟩ := far_sparse_matrices hF hχ hne hδ hδ1 hM
  obtain ⟨ρ, h2, hh2, hone⟩ := taper_one_grad hF hg hχ hne hδ hδ1 η hη
  refine ⟨C, hC, ρ, min h1 h2, lt_min hh1 hh2, fun h hh hh0 a ha S hS hdiff hsum => ?_⟩
  have hdiag : ∀ k ∈ S, |Nk (F h) h χ k - twoKappa χ * F h k| ≤ η * (twoKappa χ * F h k) ∧
      |Nk (F h) h χ (-k) - twoKappa χ * F h (-k)| ≤ η * (twoKappa χ * F h (-k)) := fun k hk =>
    ⟨hone h hh (hh0.trans (min_le_right _ _)) k (hS k hk).1 (hS k hk).2,
      hone h hh (hh0.trans (min_le_right _ _)) (-k) (neg_mem_Chd (hS k hk).1) (by rw [norm_neg]; exact (hS k hk).2)⟩
  obtain ⟨hc, hp⟩ := hmat h hh (hh0.trans (min_le_left _ _)) a ha η hη.le hη1 S (fun k hk => (hS k hk).1)
    (fun k hk => heven h hh k) hdiag hdiff hsum
  refine ⟨hc, hp, ?_⟩
  have := (GaussianLean.far_real (farC (F h) h χ S) (farP (F h) h χ S)).1
  have hp0 : 0 ≤ (1 + η) * (C * a ^ (-M) + C * S.card * h ^ M) := le_trans (norm_nonneg _) hp
  linarith

end GaussianLean.TaperGrid
