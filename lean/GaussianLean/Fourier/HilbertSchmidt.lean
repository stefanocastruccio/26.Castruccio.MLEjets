import Mathlib
import GaussianLean.Lattice.Peetre
import GaussianLean.Fourier.Localization
/-!
# Localized Fourier analysis VIII: the analytic core of `‖𝒯 - I‖²_HS ≤ C_U ∫ r²` (hypothesis H4)
(paper: `identifiability.tex`, proof of Theorem `thm:fisher`(b), items 1–3, used with `s_Δ` replaced by
`r = f'/f - 1` in the equivalence half of Theorem `thm:dichotomy`; the quantitative form of
Skorokhod–Yadrenko, Lemma §2 / Theorem 4)

The paper's chain is
`‖𝒯 - I‖²_HS = ‖P M_r P‖²_HS ≤ ‖M_r P‖²_HS = ∑_k ∫ r² f |g_k|² = ∫ r² f ∑_k |g_k|² ≤ C_D ∫ r²`
for an orthonormal basis `(g_k)` of `𝒲 = closure{ψ̂ : ψ ∈ L²(D)} ⊆ L²(f dω)`. We prove:
* **item 1** (`pointwise_bound_of_reproducing`): if `G = G ⋆ Z` (for `ψ = ζψ`, `ψ̂ = (2π)^{-d} ψ̂ ⋆ ζ̂`, i.e.
  `Z = (2π)^{-d} ζ̂`, a rapidly decreasing function) and `∫ f|G|² < ∞`, then
  `|G(ω)|² f(ω) ≤ C_D ∫ f |G|²`, with `C_D` independent of `G` and `ω` (Cauchy–Schwarz + Peetre);
* **item 2** (`sum_norm_sq_eval_le`): in any complex inner product space, if a linear functional satisfies
  `|ev x|² ≤ K ‖x‖²`, then `∑_{k ∈ s} |ev g_k|² ≤ K` for every orthonormal family (point evaluation on `𝒲`);
* **item 3** (`hs_sum_le`): if `∑_{k ∈ s} |g_k(ω)|² ≤ C_D / f(ω)` for all finite `s`, then
  `∑_k ∫ r² f |g_k|² ≤ C_D ∫ r²` (monotone convergence, in `[0, ∞]`);
* `hs_le_of_reduction`: the conclusion of H4 (`ClassicalFacts.hs_le`) from the operator-theoretic reduction
  `hsSq ≤ ∑_k ∫ r² f |g_k|²` (the first two steps of the chain, which need the covariance operators on `L²(U)`
  and are not formalized) and the pointwise bound of item 2.
-/

open Real MeasureTheory Complex Finset
open scoped ComplexConjugate ENNReal InnerProductSpace

noncomputable section

set_option linter.unusedSectionVars false

namespace GaussianLean

/-! ### An elementary optimization: `x ≤ λA/2 + B/(2λ)` for all `λ > 0` gives `x² ≤ AB` -/

lemma sq_le_mul_of_forall_amgm {x A B : ℝ} (hx : 0 ≤ x) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h : ∀ t : ℝ, 0 < t → x ≤ t * A / 2 + B / (2 * t)) : x ^ 2 ≤ A * B := by
  rcases hx.lt_or_eq with hx | hx
  · rcases hA.lt_or_eq with hA' | hA'
    · have := h (x / A) (div_pos hx hA')
      have e : x / A * A / 2 + B / (2 * (x / A)) = x / 2 + A * B / (2 * x) := by
        field_simp
      rw [e] at this
      have : x / 2 ≤ A * B / (2 * x) := by linarith
      rw [le_div_iff₀ (by positivity)] at this
      nlinarith
    · exfalso
      have := h (B / x + 1) (by positivity)
      rw [← hA', mul_zero, zero_div, zero_add] at this
      have h2 : B / (2 * (B / x + 1)) < x := by
        rw [div_lt_iff₀ (by positivity)]
        have : B = x * (B / x) := by field_simp
        nlinarith
      linarith
  · rw [← hx]; simp; positivity

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-! ### Item 1: the pointwise bound on `𝒲` -/

/-- **Item 1.** For `f` with `c(1+|ω|)^{-s} ≤ f ≤ C(1+|ω|)^{-s}` and `Z` continuous and rapidly decreasing there is
`C_D` such that every `G` with `∫ f|G|² < ∞` and `G(ω) = ∫ G(ξ) Z(ω-ξ) dξ` satisfies
`|G(ω)|² f(ω) ≤ C_D ∫ f |G|²`. -/
theorem pointwise_bound_of_reproducing {f : V → ℝ} {c C s : ℝ} (hc : 0 < c)
    (hlow : ∀ ω, c * (1 + ‖ω‖) ^ (-s) ≤ f ω) (hup : ∀ ω, f ω ≤ C * (1 + ‖ω‖) ^ (-s))
    {Z : V → ℂ} (hZ : RapidDecay Z) (hZc : Continuous Z) :
    ∃ CD : ℝ, 0 ≤ CD ∧ ∀ G : V → ℂ, AEStronglyMeasurable G →
      Integrable (fun ξ => f ξ * ‖G ξ‖ ^ 2) → ∀ ω, G ω = (∫ ξ, G ξ * Z (ω - ξ)) →
        ‖G ω‖ ^ 2 * f ω ≤ CD * ∫ ξ, f ξ * ‖G ξ‖ ^ 2 := by
  have hfpos : ∀ x, 0 < f x := fun x =>
    lt_of_lt_of_le (mul_pos hc (rpow_pos_of_pos (by positivity) _)) (hlow x)
  have hC : 0 < C := by
    have h1 := (hlow 0).trans (hup 0)
    have hp : 0 < (1 + ‖(0 : V)‖) ^ (-s) := rpow_pos_of_pos (by positivity) _
    nlinarith
  set J := ∫ η : V, (1 + ‖η‖) ^ |s| * ‖Z η‖ ^ 2
  have hJ : 0 ≤ J := integral_nonneg fun η => by positivity
  have hJint := integrable_weight_normSq hZ hZc |s|
  refine ⟨(C / c) * J, by have := div_pos hC hc; positivity, fun G hGm hGint ω hrep => ?_⟩
  set A := ∫ ξ, f ξ * ‖G ξ‖ ^ 2
  have hA : 0 ≤ A := integral_nonneg fun ξ => mul_nonneg (hfpos ξ).le (sq_nonneg _)
  have hfω := hfpos ω
  set B := (C / c) * J / f ω
  have hB : 0 ≤ B := by have := div_pos hC hc; positivity
  -- the translated weight is integrable with integral `J`
  have hJint' : Integrable (fun ξ => (1 + ‖ω - ξ‖) ^ |s| * ‖Z (ω - ξ)‖ ^ 2) :=
    hJint.comp_sub_left ω
  have hJeq : ∫ ξ, (1 + ‖ω - ξ‖) ^ |s| * ‖Z (ω - ξ)‖ ^ 2 = J :=
    integral_sub_left_eq_self (fun η : V => (1 + ‖η‖) ^ |s| * ‖Z η‖ ^ 2) (μ := volume) ω
  have key : ∀ t : ℝ, 0 < t → ‖G ω‖ ≤ t * A / 2 + B / (2 * t) := by
    intro t ht
    have hpt : ∀ ξ, ‖G ξ * Z (ω - ξ)‖ ≤ (t / 2) * (f ξ * ‖G ξ‖ ^ 2) +
        (1 / (2 * t)) * ((C / c) / f ω * ((1 + ‖ω - ξ‖) ^ |s| * ‖Z (ω - ξ)‖ ^ 2)) := by
      intro ξ
      rw [norm_mul]
      have hfξ := hfpos ξ
      -- `1/f(ξ) ≤ (C/c)(1+|ω-ξ|)^{|s|}/f(ω)`
      have hpl := peetre_lower_abs hc hlow hup ξ ω
      rw [norm_sub_rev] at hpl
      have hinv : 1 / f ξ ≤ (C / c) / f ω * (1 + ‖ω - ξ‖) ^ |s| := by
        have hw : 0 < (1 + ‖ω - ξ‖) ^ |s| := rpow_pos_of_pos (by positivity) _
        rw [rpow_neg (by positivity)] at hpl
        rw [div_le_iff₀ hfξ]
        have : c / C * ((1 + ‖ω - ξ‖) ^ |s|)⁻¹ * f ω * ((C / c) / f ω * (1 + ‖ω - ξ‖) ^ |s|) = 1 := by
          field_simp
        nlinarith [mul_le_mul_of_nonneg_right hpl
          (by positivity : (0:ℝ) ≤ (C / c) / f ω * (1 + ‖ω - ξ‖) ^ |s|)]
      -- AM-GM: `xy ≤ (t/2) f x² + y²/(2 t f)`
      set x := ‖G ξ‖
      set y := ‖Z (ω - ξ)‖
      have amgm : x * y ≤ (t / 2) * (f ξ * x ^ 2) + (1 / (2 * t)) * (y ^ 2 * (1 / f ξ)) := by
        have h0 : 0 ≤ (t * f ξ * x - y) ^ 2 := sq_nonneg _
        have e : (t / 2) * (f ξ * x ^ 2) + (1 / (2 * t)) * (y ^ 2 * (1 / f ξ)) - x * y =
            (t * f ξ * x - y) ^ 2 / (2 * t * f ξ) := by field_simp; ring
        have : 0 ≤ (t * f ξ * x - y) ^ 2 / (2 * t * f ξ) := by positivity
        linarith
      calc x * y ≤ (t / 2) * (f ξ * x ^ 2) + (1 / (2 * t)) * (y ^ 2 * (1 / f ξ)) := amgm
        _ ≤ (t / 2) * (f ξ * x ^ 2) +
            (1 / (2 * t)) * (y ^ 2 * ((C / c) / f ω * (1 + ‖ω - ξ‖) ^ |s|)) := by
            gcongr
        _ = _ := by ring
    have hint : Integrable (fun ξ => (t / 2) * (f ξ * ‖G ξ‖ ^ 2) +
        (1 / (2 * t)) * ((C / c) / f ω * ((1 + ‖ω - ξ‖) ^ |s| * ‖Z (ω - ξ)‖ ^ 2))) :=
      (hGint.const_mul _).add ((hJint'.const_mul _).const_mul _)
    have := norm_integral_le_of_norm_le hint (Filter.Eventually.of_forall hpt)
    rw [integral_add (hGint.const_mul _) ((hJint'.const_mul _).const_mul _), integral_const_mul,
      integral_const_mul, integral_const_mul, hJeq] at this
    rw [hrep]
    calc _ ≤ _ := this
      _ = t * A / 2 + B / (2 * t) := by simp only [A, B]; field_simp
  have := sq_le_mul_of_forall_amgm (norm_nonneg _) hA hB key
  calc ‖G ω‖ ^ 2 * f ω ≤ A * B * f ω := mul_le_mul_of_nonneg_right this hfω.le
    _ = (C / c) * J * A := by simp only [B]; field_simp

/-! ### Item 2: point evaluation and orthonormal families -/

/-- **Item 2.** If a linear functional `ev` on a complex inner product space satisfies `|ev x|² ≤ K ‖x‖²`, then
`∑_{k ∈ s} |ev g_k|² ≤ K` for every orthonormal family `(g_k)` and finite `s`. -/
theorem sum_norm_sq_eval_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {ι : Type*}
    {g : ι → E} (hg : Orthonormal ℂ g) (ev : E →ₗ[ℂ] ℂ) {K : ℝ} (hK : 0 ≤ K) (hev : ∀ x, ‖ev x‖ ^ 2 ≤ K * ‖x‖ ^ 2)
    (s : Finset ι) : ∑ k ∈ s, ‖ev (g k)‖ ^ 2 ≤ K := by
  set S := ∑ k ∈ s, ‖ev (g k)‖ ^ 2
  set x : E := ∑ k ∈ s, conj (ev (g k)) • g k
  have hS0 : 0 ≤ S := sum_nonneg fun _ _ => sq_nonneg _
  have hevx : ev x = (S : ℂ) := by
    simp only [x, map_sum, map_smul, smul_eq_mul, S]
    push_cast
    refine sum_congr rfl fun k _ => ?_
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
  have h0 : ⟪x, x⟫_ℂ = ∑ k ∈ s, ((‖ev (g k)‖ ^ 2 : ℝ) : ℂ) := by
    rw [show ⟪x, x⟫_ℂ = _ from hg.inner_sum (fun k => conj (ev (g k))) (fun k => conj (ev (g k))) s]
    refine sum_congr rfl fun k _ => ?_
    rw [Complex.conj_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hxx : ‖x‖ ^ 2 = S := by
    rw [← @inner_self_eq_norm_sq ℂ, h0, ← Complex.ofReal_sum, RCLike.re_to_complex, Complex.ofReal_re]
  have h := hev x
  rw [hevx, hxx, Complex.norm_real, Real.norm_eq_abs, sq_abs] at h
  rcases hS0.lt_or_eq with hS | hS
  · nlinarith
  · rw [← hS]; exact hK

/-! ### Item 3: the Hilbert–Schmidt sum -/

/-- **Item 3.** If `∑_{k ∈ s} |g_k(ω)|² ≤ C_D / f(ω)` for every finite `s` and every `ω`, then
`∑_k ∫ r² f |g_k|² ≤ C_D ∫ r²` (in `[0, ∞]`). -/
theorem hs_sum_le {ι : Type*} [Countable ι] {f r : V → ℝ} (hfpos : ∀ ω, 0 < f ω)
    (g : ι → V → ℂ) (hgm : ∀ k, AEMeasurable (fun ω => ENNReal.ofReal (r ω ^ 2 * f ω * ‖g k ω‖ ^ 2)))
    {CD : ℝ} (hCD : 0 ≤ CD) (hpt : ∀ ω (s : Finset ι), ∑ k ∈ s, ‖g k ω‖ ^ 2 ≤ CD / f ω) :
    ∑' k, ∫⁻ ω, ENNReal.ofReal (r ω ^ 2 * f ω * ‖g k ω‖ ^ 2) ≤
      ENNReal.ofReal CD * ∫⁻ ω, ENNReal.ofReal (r ω ^ 2) := by
  rw [← lintegral_tsum hgm, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro ω
  dsimp only
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun t => ?_
  rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => by have := hfpos ω; positivity),
    ← ENNReal.ofReal_mul hCD]
  apply ENNReal.ofReal_le_ofReal
  have hfω := hfpos ω
  calc ∑ k ∈ t, r ω ^ 2 * f ω * ‖g k ω‖ ^ 2 = r ω ^ 2 * f ω * ∑ k ∈ t, ‖g k ω‖ ^ 2 := by
        rw [mul_sum]
    _ ≤ r ω ^ 2 * f ω * (CD / f ω) :=
        mul_le_mul_of_nonneg_left (hpt ω t) (by positivity)
    _ = CD * r ω ^ 2 := by field_simp

/-! ### Assembly -/

/-- **Items 1 + 2 in a Hilbert-space model of `𝒲`.** Let `E` be a complex inner product space and
`j : E →ₗ[ℂ] (V → ℂ)` realize its elements as functions with `‖x‖² = ∫ f |j x|²`, each `j x` measurable and
reproduced by `Z` (`j x = (j x) ⋆ Z`; for `𝒲` this is `ψ̂ = (2π)^{-d} ψ̂ ⋆ ζ̂`). Then every orthonormal family
`(g_k)` of `E` satisfies `∑_{k ∈ s} |j g_k (ω)|² ≤ C_D / f(ω)`. -/
theorem sum_sq_le_of_model {f : V → ℝ} {c C s : ℝ} (hc : 0 < c)
    (hlow : ∀ ω, c * (1 + ‖ω‖) ^ (-s) ≤ f ω) (hup : ∀ ω, f ω ≤ C * (1 + ‖ω‖) ^ (-s))
    {Z : V → ℂ} (hZ : RapidDecay Z) (hZc : Continuous Z) :
    ∃ CD : ℝ, 0 ≤ CD ∧ ∀ (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
      (j : E →ₗ[ℂ] (V → ℂ)),
      (∀ x, AEStronglyMeasurable (j x)) → (∀ x, Integrable (fun ξ => f ξ * ‖j x ξ‖ ^ 2)) →
      (∀ x, ‖x‖ ^ 2 = ∫ ξ, f ξ * ‖j x ξ‖ ^ 2) → (∀ x ω, j x ω = ∫ ξ, j x ξ * Z (ω - ξ)) →
      ∀ {ι : Type*} (g : ι → E), Orthonormal ℂ g → ∀ ω (t : Finset ι),
        ∑ k ∈ t, ‖j (g k) ω‖ ^ 2 ≤ CD / f ω := by
  have hfpos : ∀ x, 0 < f x := fun x =>
    lt_of_lt_of_le (mul_pos hc (rpow_pos_of_pos (by positivity) _)) (hlow x)
  obtain ⟨CD, hCD, hpt⟩ := pointwise_bound_of_reproducing hc hlow hup hZ hZc
  refine ⟨CD, hCD, fun E _ _ j hm hint hnorm hrep ι g hg ω t => ?_⟩
  set ev : E →ₗ[ℂ] ℂ := (LinearMap.proj ω).comp j
  have hev : ∀ x, ‖ev x‖ ^ 2 ≤ CD / f ω * ‖x‖ ^ 2 := by
    intro x
    have h := hpt (j x) (hm x) (hint x) ω (hrep x ω)
    rw [hnorm x]
    have hfω := hfpos ω
    show ‖j x ω‖ ^ 2 ≤ _
    rw [div_mul_eq_mul_div, le_div_iff₀ hfω]
    exact h
  exact sum_norm_sq_eval_le hg ev (div_nonneg hCD (hfpos ω).le) hev t

/-- **The conclusion of H4** (`ClassicalFacts.hs_le`) from the operator-theoretic reduction. If
`hsSq ≤ ∑_k ∫ r² f |g_k|²` for a family of functions with `∑_{k ∈ s} |g_k(ω)|² ≤ C_D / f(ω)` (the reduction
`‖𝒯 - I‖²_HS = ‖P M_r P‖²_HS ≤ ‖M_r P‖²_HS = ∑_k ∫ r² f |g_k|²` of the paper, with `(g_k)` an orthonormal basis of `𝒲`,
for which `sum_sq_le_of_model` gives the pointwise bound), then `hsSq ≤ C_D ∫ r²`. -/
theorem hs_le_of_reduction {ι : Type*} [Countable ι] {f r : V → ℝ} (hfpos : ∀ ω, 0 < f ω)
    (g : ι → V → ℂ) (hgm : ∀ k, AEMeasurable (fun ω => ENNReal.ofReal (r ω ^ 2 * f ω * ‖g k ω‖ ^ 2)))
    {CD : ℝ} (hCD : 0 ≤ CD) (hpt : ∀ ω (s : Finset ι), ∑ k ∈ s, ‖g k ω‖ ^ 2 ≤ CD / f ω)
    {hsSq : ℝ≥0∞} (hred : hsSq ≤ ∑' k, ∫⁻ ω, ENNReal.ofReal (r ω ^ 2 * f ω * ‖g k ω‖ ^ 2)) :
    ∃ C : NNReal, hsSq ≤ C * ∫⁻ ω, ENNReal.ofReal (r ω ^ 2) :=
  ⟨CD.toNNReal, hred.trans (hs_sum_le hfpos g hgm hCD hpt)⟩

end GaussianLean
