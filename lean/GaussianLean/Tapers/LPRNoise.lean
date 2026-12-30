import GaussianLean.Tapers.PVecEpsU
import GaussianLean.Tapers.NoiseComponents

/-!
# Noise components of the LPR test vectors (`lem:tv-noise` for the LPR coefficients)

`tv_noise` is stated for an abstract `ℂ`-linear coefficient map `A`. The LPR coefficients
`a_j(g) = ∫ u_j g` (`lprCoef`) are linear only on integrable functions, so this file proves the bound directly
for them, with the same proof (linearity on the tapered exponentials, (W4) `bessel`, `taper_laurent`):

* `lprCoef_noise`: `∑_j |∑_k c_k a_j(χe^{-i⟨k,·⟩})|² ≤ κB²L^d∑|c_k|²`;
* `pCoef_noise`: for the normalized coefficients `a_j(g_k)/‖p_k‖` (`pCoef`), with `‖p_k‖² ≥ P₀`,
  `∑_j |∑_k c_k pCoef_k(j)|² ≤ κB²L^d/P₀ ∑|c_k|²`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace GaussianLean.Taper

open MeasureTheory GaussianLean.WeightedL2

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

lemma modul_eq_mul_emi (k : E) (χ : E → ℝ) (x : E) : modul k (cplx χ) x = (χ x : ℂ) * emi k x := by
  simp only [modul, cplx, emi]; ring

/-- The integrands `u_j · χe^{-i⟨k,·⟩}` are integrable (`|u_j| ≤ C_W` on `K₁`, `χ = 0` off `K₁`). -/
lemma integrable_lpr_modul {ι : Type*} [Fintype ι] {t : ι → E} {u : ι → E → ℝ} {K₁ : Set E} {h CW κ : ℝ}
    {m : ℕ} (hW : IsLPRWeights t u K₁ h CW κ m) {χ : E → ℝ} (hc : Continuous χ) (hcs : HasCompactSupport χ)
    (hK₁ : ∀ x, x ∉ K₁ → χ x = 0) (k : E) (j : ι) :
    Integrable fun x => (u j x : ℂ) * modul k (cplx χ) x := by
  have hint : Integrable fun x => CW * ‖χ x‖ :=
    ((hc.norm.integrable_of_hasCompactSupport hcs.norm)).const_mul CW
  refine hint.mono' ?_ (Filter.Eventually.of_forall fun x => ?_)
  · refine ((Complex.measurable_ofReal.comp (hW.measurable j)).aestronglyMeasurable).mul ?_
    rw [show modul k (cplx χ) = fun x => (χ x : ℂ) * emi k x from funext (modul_eq_mul_emi k χ)]
    exact ((Complex.continuous_ofReal.comp hc).mul (continuous_emi k)).aestronglyMeasurable
  · rw [norm_mul, modul_eq_mul_emi, norm_mul, norm_emi, mul_one, Complex.norm_real, Complex.norm_real]
    by_cases hx : x ∈ K₁
    · have h1 : |u j x| ≤ CW :=
        (Finset.single_le_sum (f := fun j => |u j x|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)).trans
          (hW.sum_abs_le x hx)
      exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    · rw [hK₁ x hx]; simp

/-- **`lem:tv-noise` for the LPR coefficients** (unnormalized). -/
theorem lprCoef_noise {ι : Type*} [Fintype ι] {t : ι → E} {u : ι → E → ℝ} {K₁ : Set E} {h CW κ : ℝ}
    {m : ℕ} (hW : IsLPRWeights t u K₁ h CW κ m) (a : Fin d → ℝ) {L : ℝ} (hL : 0 < L) {χ : E → ℝ}
    (hc : Continuous χ) (hcs : HasCompactSupport χ) {B : ℝ} (hB : ∀ x, |χ x| ≤ B)
    (hQ : Function.support χ ⊆ cube a L) (hK₁ : ∀ x, x ∉ K₁ → χ x = 0) (S : Finset (Fin d → ℤ))
    (c : ↥S → ℂ) :
    ∑ j, ‖∑ i : ↥S, c i * lprCoef u (modul (lat L i.1) (cplx χ)) j‖ ^ 2 ≤
      κ * (B ^ 2 * (L ^ d * ∑ i, ‖c i‖ ^ 2)) := by
  classical
  set c' : (Fin d → ℤ) → ℂ := fun n => if hn : n ∈ S then c ⟨n, hn⟩ else 0
  set G : E → ℂ := fun x => (χ x : ℂ) * ∑ i : ↥S, c i * emi (lat L i.1) x
  have hlin : ∀ j, ∑ i : ↥S, c i * lprCoef u (modul (lat L i.1) (cplx χ)) j = lprCoef u G j := by
    intro j
    simp only [lprCoef]
    simp_rw [← integral_const_mul]
    rw [← integral_finsetSum _ fun i _ =>
      (integrable_lpr_modul hW hc hcs hK₁ (lat L i.1) j).const_mul (c i)]
    congr 1
    funext x
    simp only [G, Finset.mul_sum, modul_eq_mul_emi]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp_rw [hlin]
  have hGc : Continuous G := (Complex.continuous_ofReal.comp hc).mul
    (continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_emi _))
  have hGs : ∀ x, χ x = 0 → G x = 0 := fun x hx => by simp [G, hx]
  have hGcs : HasCompactSupport G :=
    HasCompactSupport.intro hcs.isCompact (fun x hx => hGs x (image_eq_zero_of_notMem_tsupport hx))
  have hbes := hW.bessel G (hGc.memLp_of_hasCompactSupport hGcs) (fun x hx => hGs x (hK₁ x hx))
  obtain ⟨-, -, h3⟩ := taper_laurent a hL hc hB hQ S c'
  have hsum : ∀ x, ∑ i : ↥S, c i * emi (lat L i.1) x = ∑ n ∈ S, c' n * emi (lat L n) x := fun x => by
    rw [← Finset.sum_coe_sort S]
    exact Finset.sum_congr rfl fun i _ => by simp only [c', dite_eq_left i.2]
  have hGn : ∫ x, ‖G x‖ ^ 2 = ∫ x, χ x ^ 2 * ‖∑ n ∈ S, c' n * emi (lat L n) x‖ ^ 2 := by
    congr 1; ext x
    simp only [G, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, hsum]
  have hc' : ∑ n ∈ S, ‖c' n‖ ^ 2 = ∑ i, ‖c i‖ ^ 2 := sum_dite_norm_sq S c
  rw [hc'] at h3
  rw [hGn] at hbes
  exact hbes.trans (mul_le_mul_of_nonneg_left h3 hW.kappa_nonneg)

/-- **`lem:tv-noise` for the normalized LPR coefficients `pCoef = a_j(g_k)/‖p_k‖`**, with `‖p_k‖² ≥ P₀ > 0`. -/
theorem pCoef_noise {ι : Type*} [Fintype ι] {t : ι → E} {u : ι → E → ℝ} {K₁ : Set E} {h CW κ : ℝ}
    {m : ℕ} (hW : IsLPRWeights t u K₁ h CW κ m) (a : Fin d → ℝ) {L : ℝ} (hL : 0 < L) {χ : E → ℝ}
    (hc : Continuous χ) (hcs : HasCompactSupport χ) {B : ℝ} (hB : ∀ x, |χ x| ≤ B)
    (hQ : Function.support χ ⊆ cube a L) (hK₁ : ∀ x, x ∉ K₁ → χ x = 0) (f : E → ℝ) (S : Finset (Fin d → ℤ))
    {P₀ : ℝ} (hP₀ : 0 < P₀) (hlow : ∀ i : ↥S, P₀ ≤ ‖pVec f χ t u (lat L i.1)‖ ^ 2) (c : ↥S → ℂ) :
    ∑ j, ‖∑ i : ↥S, c i * pCoef f χ t u (lat L i.1) j‖ ^ 2 ≤
      κ * B ^ 2 * L ^ d / P₀ * ∑ i, ‖c i‖ ^ 2 := by
  set pn : ↥S → ℝ := fun i => ‖pVec f χ t u (lat L i.1)‖
  have hpn : ∀ i, 0 < pn i := fun i => by
    have h2 : 0 < pn i ^ 2 := hP₀.trans_le (hlow i)
    exact lt_of_le_of_ne (norm_nonneg _) fun h0 => by rw [← h0] at h2; simp at h2
  have e : ∀ j, ∑ i : ↥S, c i * pCoef f χ t u (lat L i.1) j =
      ∑ i : ↥S, (c i * ((pn i : ℂ))⁻¹) * lprCoef u (modul (lat L i.1) (cplx χ)) j := fun j =>
    Finset.sum_congr rfl fun i _ => by simp only [pCoef, pn]; ring
  simp_rw [e]
  refine (lprCoef_noise hW a hL hc hcs hB hQ hK₁ S _).trans ?_
  have hterm : ∀ i : ↥S, ‖c i * ((pn i : ℂ))⁻¹‖ ^ 2 ≤ ‖c i‖ ^ 2 / P₀ := fun i => by
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hpn i), mul_pow, inv_pow,
      ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (sq_nonneg _) hP₀ (hlow i)
  have hs := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hterm i
  rw [← Finset.sum_div] at hs
  have hκ := hW.kappa_nonneg
  have hL' : 0 ≤ L ^ d := pow_nonneg hL.le d
  calc κ * (B ^ 2 * (L ^ d * ∑ i, ‖c i * ((pn i : ℂ))⁻¹‖ ^ 2))
      ≤ κ * (B ^ 2 * (L ^ d * ((∑ i, ‖c i‖ ^ 2) / P₀))) := by gcongr
    _ = _ := by field_simp

/-- **`‖p_k‖² ≥ (9/16)‖q_k‖²`** from `gd-lem:close`(b) with `ε ≤ 1/4` (`‖p_k − q_k‖ ≤ ε‖q_k‖`). -/
theorem pVec_norm_sq_ge {ι : Type*} [Fintype ι] {t : ι → E} {u : ι → E → ℝ} {K₁ : Set E}
    {h CW κ : ℝ} {m : ℕ} (hW : IsLPRWeights t u K₁ h CW κ m) {f : E → ℝ} {Cf Mf : ℝ}
    (hf : DensityRatio f Cf Mf) (hfi : Integrable f) {χ : E → ℝ} (hχ : IsTaper χ)
    (hK₁ : ∀ x, x ∉ K₁ → χ x = 0) (L : ℝ) (S : Finset (Fin d → ℤ)) {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 4)
    (hb : ∀ c : (Fin d → ℤ) → ℂ, ∫⁻ ω, ENNReal.ofReal (f ω) *
        ‖lprM t u (tvComb χ L S (tvCoef f χ L c)) ω - angFT (tvComb χ L S (tvCoef f χ L c)) ω‖ₑ ^ 2 ≤
      ENNReal.ofReal (ε ^ 2 * ∑ n ∈ S, ‖c n‖ ^ 2)) (n : Fin d → ℤ) (hn : n ∈ S) :
    9 / 16 * qnorm f (angFT (cplx χ)) (lat L n) ≤ ‖pVec f χ t u (lat L n)‖ ^ 2 := by
  classical
  have h1 := norm_sum_pVec_sub_qVec_le hW hf hfi hχ hK₁ L S hε0 hb (Pi.single n 1)
  rw [Finset.sum_eq_single n (fun j _ hj => by simp [Pi.single_apply, hj]) (fun h' => absurd hn h'),
    Finset.sum_eq_single n (fun j _ hj => by simp [Pi.single_apply, hj]) (fun h' => absurd hn h')] at h1
  simp only [Pi.single_eq_same, one_smul, norm_one, one_pow, Real.sqrt_one, mul_one] at h1
  set P := pVec f χ t u (lat L n)
  set Q := qVec f χ (lat L n)
  have hQ : ‖Q‖ ^ 2 = qnorm f (angFT (cplx χ)) (lat L n) := by
    have h0 : 0 ≤ qnorm f (angFT (cplx χ)) (lat L n) :=
      integral_nonneg fun ω => by have := (hf.pos ω).le; positivity
    rw [TaperGrid.norm_qVec hf hfi hχ, Real.sq_sqrt h0]
  rw [← hQ]
  rcases (norm_nonneg Q).eq_or_lt with h0 | h0
  · rw [← h0]; simp
  rw [norm_smul, norm_inv, Complex.norm_real, norm_norm, inv_mul_le_iff₀ h0] at h1
  have h2 : ‖Q‖ - ‖P - Q‖ ≤ ‖P‖ := by
    have := norm_sub_norm_le Q (Q - P)
    rw [sub_sub_cancel, ← norm_neg (Q - P), neg_sub] at this
    linarith
  have h3 : 3 / 4 * ‖Q‖ ≤ ‖P‖ := by nlinarith
  nlinarith [norm_nonneg P]

end GaussianLean.Taper
