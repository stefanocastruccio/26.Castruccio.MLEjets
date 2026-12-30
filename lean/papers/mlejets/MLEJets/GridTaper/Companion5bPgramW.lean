import Mathlib
import GaussianLean.PeriodogramRegression.Normality
/-!
# The periodogram-regression CLT with slowly growing regressors

(companion paper, supplement `app:unknownbeta`, Proposition `onestep`, step (e): the extended CLT for the regressors
`(a^h_0, …, a^h_J, λ^h_N)`. The smoothness regressor `λ^h_N(k) = -μ_0{2 log(|hk|/cπ) - L_c(hk)} + o(1)` is not
bounded on `𝒦_N`: it is `O(log(1/h))`, while `D_{N,ββ} ≍ h^{-d}`.)

`periodogram_regression_clt` (`GaussianLean.PeriodogramRegression.Normality`) uses the boundedness `|a_j(k)| ≤ A`
only in Step 1 (bias) and Step 3 (`max_k |u_t(k)| → 0`). Both go through with the Lindeberg-type condition
`|a_j(k)| ≤ A_{N,j}`, `A_{N,j}/D_{N,jj}^{1/2} → 0` (`PgramInputsW.regressor_small`). This file proves:

* `bias_ratio_tendsto_zero_w`: Step 1's bias bound under `A_N/√D_N → 0`;
* `PgramInputsW` and `periodogram_regression_clt_w`: `D_N^{1/2}(μ̂_N - μ) ⇒ N(0, μ₀²κG⁻¹)`;
* `PgramInputs.toW`: the bounded case is a special case.
-/

open MeasureTheory ProbabilityTheory Filter Matrix Finset
open scoped Topology RealInnerProductSpace

namespace GaussianLean

variable {ι : Type*} {n p : ℕ}

/-- **Bias bound with slowly growing regressors**: `|ϱ_N(k)| ≤ η(k)`, `∑ η² < ∞`, `|a_N(k)| ≤ A_N`,
`A_N/√D_N → 0`, `D_N → ∞` give `D_N^{-1/2} ∑_k a_N(k)ϱ_N(k) → 0`. -/
theorem bias_ratio_tendsto_zero_w (K : ℕ → Finset ι) (a ρ : ℕ → ι → ℝ) (η : ι → ℝ)
    (hρ : ∀ N, ∀ k ∈ K N, |ρ N k| ≤ η k) (hη : Summable fun k => η k ^ 2) (A : ℕ → ℝ)
    (ha : ∀ N, ∀ k ∈ K N, |a N k| ≤ A N)
    (hA : Tendsto (fun N => A N / Real.sqrt (∑ k ∈ K N, a N k ^ 2)) atTop (𝓝 0))
    (hD : Tendsto (fun N => ∑ k ∈ K N, a N k ^ 2) atTop atTop) :
    Tendsto (fun N => (∑ k ∈ K N, a N k * ρ N k) / Real.sqrt (∑ k ∈ K N, a N k ^ 2)) atTop (𝓝 0) := by
  classical
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨F, hF⟩ := (summable_iff_vanishing.mp hη) (Metric.ball 0 ((ε / 2) ^ 2))
    (Metric.ball_mem_nhds _ (by positivity))
  set CF : ℝ := ∑ k ∈ F, |η k|
  have hCF : 0 ≤ CF := sum_nonneg fun _ _ => abs_nonneg _
  set r : ℝ := ε / (2 * (CF + 1))
  have hr : 0 < r := by positivity
  have hev := (hD.eventually_ge_atTop 1).and ((Metric.tendsto_nhds.mp hA) r hr)
  obtain ⟨N0, hN0⟩ := eventually_atTop.mp hev
  refine ⟨N0, fun N hN => ?_⟩
  obtain ⟨hD1, hAr⟩ := hN0 N hN
  set D := ∑ k ∈ K N, a N k ^ 2
  have hDpos : 0 < Real.sqrt D := Real.sqrt_pos.mpr (by linarith)
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hDpos, div_lt_iff₀ hDpos] at hAr
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hDpos, div_lt_iff₀ hDpos]
  have hsplit : ∑ k ∈ K N, a N k * ρ N k =
      ∑ k ∈ K N ∩ F, a N k * ρ N k + ∑ k ∈ K N \ F, a N k * ρ N k :=
    (sum_inter_add_sum_sdiff _ _ _).symm
  have hfin : |∑ k ∈ K N ∩ F, a N k * ρ N k| ≤ |A N| * CF := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ k ∈ K N ∩ F, |a N k * ρ N k| ≤ ∑ k ∈ K N ∩ F, |A N| * |η k| := by
          refine sum_le_sum fun k hk => ?_
          have hkK := (mem_inter.mp hk).1
          rw [abs_mul]
          refine mul_le_mul ((ha N k hkK).trans (le_abs_self _)) ((hρ N k hkK).trans (le_abs_self _))
            (abs_nonneg _) (abs_nonneg _)
      _ ≤ ∑ k ∈ F, |A N| * |η k| := sum_le_sum_of_subset_of_nonneg inter_subset_right fun _ _ _ => by positivity
      _ = |A N| * CF := by rw [mul_sum]
  have htail : |∑ k ∈ K N \ F, a N k * ρ N k| ≤ Real.sqrt D * (ε / 2) := by
    have hcs := sum_mul_sq_le_sq_mul_sq (K N \ F) (a N) (ρ N)
    have hA2 : ∑ k ∈ K N \ F, a N k ^ 2 ≤ D :=
      sum_le_sum_of_subset_of_nonneg sdiff_subset fun _ _ _ => sq_nonneg _
    have hρ2 : ∑ k ∈ K N \ F, ρ N k ^ 2 ≤ (ε / 2) ^ 2 := by
      have h1 : ∑ k ∈ K N \ F, ρ N k ^ 2 ≤ ∑ k ∈ K N \ F, η k ^ 2 := by
        refine sum_le_sum fun k hk => ?_
        have := hρ N k (mem_sdiff.mp hk).1
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) this 2
      have h2 := hF (K N \ F) disjoint_sdiff_self_left
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at h2
      linarith [le_abs_self (∑ k ∈ K N \ F, η k ^ 2)]
    have : (∑ k ∈ K N \ F, a N k * ρ N k) ^ 2 ≤ (Real.sqrt D * (ε / 2)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by linarith)]
      exact hcs.trans (mul_le_mul hA2 hρ2 (sum_nonneg fun _ _ => sq_nonneg _) (by linarith))
    exact abs_le_of_sq_le_sq' this (by positivity) |>.2 |> fun h => abs_le.mpr
      ⟨by nlinarith [abs_le_of_sq_le_sq' this (by positivity)], h⟩
  have hrCF : r * CF < ε / 2 := by
    simp only [r]
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  have hCFlt : |A N| * CF < Real.sqrt D * (ε / 2) :=
    calc |A N| * CF ≤ (r * Real.sqrt D) * CF := mul_le_mul_of_nonneg_right hAr.le hCF
      _ = Real.sqrt D * (r * CF) := by ring
      _ < Real.sqrt D * (ε / 2) := mul_lt_mul_of_pos_left hrCF hDpos
  rw [hsplit]
  calc |∑ k ∈ K N ∩ F, a N k * ρ N k + ∑ k ∈ K N \ F, a N k * ρ N k|
      ≤ |∑ k ∈ K N ∩ F, a N k * ρ N k| + |∑ k ∈ K N \ F, a N k * ρ N k| := abs_add_le _ _
    _ < Real.sqrt D * (ε / 2) + Real.sqrt D * (ε / 2) := by linarith
    _ = ε * Real.sqrt D := by ring

/-- **The inputs of the periodogram-regression CLT with slowly growing regressors**: `PgramInputs` with the bound
`|a_j(k)| ≤ A` replaced by `|a_j(k)| ≤ A_{N,j}`, `A_{N,j}/D_{N,jj}^{1/2} → 0`. -/
structure PgramInputsW {d : ℕ → ℕ} (S : (N : ℕ) → Matrix (Fin (d N)) (Fin (d N)) ℝ)
    (K : ℕ → Finset ι) (w : (N : ℕ) → ι → Fin (d N) → ℂ) (a : ℕ → ι → Fin p → ℝ) (B0 : ℕ → ι → ℝ)
    (μ : Fin p → ℝ) (μ0 κ : ℝ) (G : Matrix (Fin p) (Fin p) ℝ) : Prop where
  posSemidef : ∀ N, (S N).PosSemidef
  mu0_ne : μ0 ≠ 0
  kappa_nonneg : 0 ≤ κ
  gram_posDef : G.PosDef
  diag_tendsto : ∀ j, Tendsto (fun N => gramDiag (K N) (a N) j) atTop atTop
  normGram_tendsto : Tendsto (fun N => normGram (K N) (a N)) atTop (𝓝 G)
  /-- Lindeberg-type bound on the regressors: `|a_j(k)| ≤ A_{N,j}`, `A_{N,j}/√D_{N,jj} → 0` -/
  regressor_small : ∃ A : ℕ → Fin p → ℝ, (∀ N, ∀ k ∈ K N, ∀ j, |a N k j| ≤ A N j) ∧
    ∀ j, Tendsto (fun N => A N j / Real.sqrt (gramDiag (K N) (a N) j)) atTop (𝓝 0)
  B0_ne : ∀ N, ∀ k ∈ K N, B0 N k ≠ 0
  var_pos : ∀ N, ∀ k ∈ K N, 0 < coefVar (S N) (w N) k
  remainder : ∃ η : ι → ℝ, (Summable fun k => η k ^ 2) ∧
    ∀ N, ∀ k ∈ K N, |coefVar (S N) (w N) k / B0 N k - a N k ⬝ᵥ μ| ≤ η k
  eps_bdd : ∃ E, 0 ≤ E ∧ ∀ N, ∀ k ∈ K N, |epsC (S N) (w N) (B0 N) μ0 k| ≤ E
  loc_rowSum : ∃ ρ, ∀ N, ∀ k ∈ K N, locRowSum (S N) (w N) (K N) k ≤ ρ
  loc_sqRowSum : ∃ CW, ∀ N, ∀ k ∈ K N, ∑ l ∈ K N, (rSq (S N) (w N) k l + pSq (S N) (w N) k l) ≤ CW
  step2_factors : ∀ t, Tendsto (fun N => ∑ k ∈ K N, uW (K N) (a N) t k ^ 2 *
      (|epsC (S N) (w N) (B0 N) μ0 k| + ∑ l ∈ K N, (rSq (S N) (w N) k l + pSq (S N) (w N) k l) *
        |epsC (S N) (w N) (B0 N) μ0 l|)) atTop (𝓝 0)
  step2_symm : ∀ t, Tendsto (fun N => ∑ k ∈ K N, ∑ l ∈ K N, rSq (S N) (w N) k l *
      (uW (K N) (a N) t k - uW (K N) (a N) t l) ^ 2) atTop (𝓝 0)
  step2_complete : ∀ t, Tendsto (fun N => ∑ k ∈ K N, uW (K N) (a N) t k ^ 2 *
      |∑ l ∈ K N, rSq (S N) (w N) k l - κ|) atTop (𝓝 0)
  step2_conj : ∀ t, Tendsto (fun N => ∑ k ∈ K N, ∑ l ∈ K N, |uW (K N) (a N) t k| *
      |uW (K N) (a N) t l| * pSq (S N) (w N) k l) atTop (𝓝 0)

section StepsW

variable {d : ℕ → ℕ} {S : (N : ℕ) → Matrix (Fin (d N)) (Fin (d N)) ℝ}
  {K : ℕ → Finset ι} {w : (N : ℕ) → ι → Fin (d N) → ℂ} {a : ℕ → ι → Fin p → ℝ} {B0 : ℕ → ι → ℝ}
  {μ : Fin p → ℝ} {μ0 κ : ℝ} {G : Matrix (Fin p) (Fin p) ℝ}

/-- The bounded case: `PgramInputs` gives `PgramInputsW` (with `A_{N,j} = A`). -/
theorem PgramInputs.toW (H : PgramInputs S K w a B0 μ μ0 κ G) : PgramInputsW S K w a B0 μ μ0 κ G where
  posSemidef := H.posSemidef
  mu0_ne := H.mu0_ne
  kappa_nonneg := H.kappa_nonneg
  gram_posDef := H.gram_posDef
  diag_tendsto := H.diag_tendsto
  normGram_tendsto := H.normGram_tendsto
  regressor_small := by
    obtain ⟨A, hA⟩ := H.regressor_bdd
    refine ⟨fun _ _ => A, hA, fun j => ?_⟩
    have := (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp (H.diag_tendsto j))).const_mul A
    simpa [div_eq_mul_inv] using this
  B0_ne := H.B0_ne
  var_pos := H.var_pos
  remainder := H.remainder
  eps_bdd := H.eps_bdd
  loc_rowSum := H.loc_rowSum
  loc_sqRowSum := H.loc_sqRowSum
  step2_factors := H.step2_factors
  step2_symm := H.step2_symm
  step2_complete := H.step2_complete
  step2_conj := H.step2_conj

lemma PgramInputsW.symm (H : PgramInputsW S K w a B0 μ μ0 κ G) (N : ℕ) : (S N)ᵀ = S N := by
  simpa [conjTranspose_eq_transpose_of_trivial] using (H.posSemidef N).isHermitian.eq

lemma PgramInputsW.isUnit_G (H : PgramInputsW S K w a B0 μ μ0 κ G) : IsUnit G.det :=
  isUnit_iff_ne_zero.mpr H.gram_posDef.det_pos.ne'

lemma PgramInputsW.eventually_diag_pos (H : PgramInputsW S K w a B0 μ μ0 κ G) :
    ∀ᶠ N in atTop, ∀ j, 0 < gramDiag (K N) (a N) j :=
  eventually_all.mpr fun j => (H.diag_tendsto j).eventually_gt_atTop 0

lemma PgramInputsW.eventually_isUnit (H : PgramInputsW S K w a B0 μ μ0 κ G) :
    ∀ᶠ N in atTop, IsUnit (gramOn (K N) (a N)).det := by
  have hdet : Tendsto (fun N => (normGram (K N) (a N)).det) atTop (𝓝 G.det) :=
    ((continuous_id.matrix_det).tendsto G).comp H.normGram_tendsto
  filter_upwards [hdet.eventually_ne H.isUnit_G.ne_zero] with N hN
  exact isUnit_gramOn_of_normGram _ _ (isUnit_iff_ne_zero.mpr hN)

lemma PgramInputsW.tendsto_inv (H : PgramInputsW S K w a B0 μ μ0 κ G) :
    Tendsto (fun N => (normGram (K N) (a N))⁻¹) atTop (𝓝 G⁻¹) :=
  tendsto_matrix_inv H.normGram_tendsto H.isUnit_G

lemma PgramInputsW.tendsto_sum_uW_sq (H : PgramInputsW S K w a B0 μ μ0 κ G) (t : Fin p → ℝ) :
    Tendsto (fun N => ∑ k ∈ K N, uW (K N) (a N) t k ^ 2) atTop (𝓝 (t ⬝ᵥ (G⁻¹ *ᵥ t))) := by
  have hlim : Tendsto (fun N => t ⬝ᵥ ((normGram (K N) (a N))⁻¹ *ᵥ t)) atTop (𝓝 (t ⬝ᵥ (G⁻¹ *ᵥ t))) :=
    ((show Continuous fun B : Matrix (Fin p) (Fin p) ℝ => t ⬝ᵥ (B *ᵥ t) by fun_prop).tendsto _).comp
      H.tendsto_inv
  refine hlim.congr' ?_
  filter_upwards [H.eventually_diag_pos, H.eventually_isUnit] with N hDN hHN
  rw [sum_uW_sq _ _ _ hHN]
  have := normalized_inv (gramOn (K N) (a N)) hHN (gramDiag (K N) (a N)) hDN
  rw [sqrtD, this]
  rfl

/-- **Step 1 (bias)** with slowly growing regressors. -/
lemma PgramInputsW.step1 (H : PgramInputsW S K w a B0 μ μ0 κ G) (t : Fin p → ℝ) :
    Tendsto (fun N => (pgramM (K N) (w N) (a N) (B0 N) t * S N).trace - t ⬝ᵥ (sqrtD (K N) (a N) *ᵥ μ))
      atTop (𝓝 0) := by
  obtain ⟨η, hη, hC3⟩ := H.remainder
  obtain ⟨A, hA, hAs⟩ := H.regressor_small
  set ϱ : ℕ → ι → ℝ := fun N k => coefVar (S N) (w N) k / B0 N k - a N k ⬝ᵥ μ
  have hb : ∀ j, Tendsto (fun N => (∑ k ∈ K N, a N k j * ϱ N k) /
      Real.sqrt (∑ k ∈ K N, a N k j ^ 2)) atTop (𝓝 0) := fun j =>
    bias_ratio_tendsto_zero_w K (fun N k => a N k j) ϱ η hC3 hη (fun N => A N j)
      (fun N k hk => hA N k hk j) (hAs j) (H.diag_tendsto j)
  have hbv : Tendsto (fun N => invSqrtD (K N) (a N) *ᵥ ∑ k ∈ K N, ϱ N k • a N k) atTop (𝓝 0) := by
    refine tendsto_pi_nhds.mpr fun j => ?_
    refine (hb j).congr fun N => ?_
    simp only [invSqrtD, mulVec_diagonal, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, gramDiag]
    rw [div_eq_inv_mul]
    congr 1
    exact sum_congr rfl fun k _ => mul_comm _ _
  have hcont : Continuous fun q : Matrix (Fin p) (Fin p) ℝ × (Fin p → ℝ) => t ⬝ᵥ (q.1 *ᵥ q.2) :=
    continuous_const.dotProduct (continuous_fst.matrix_mulVec continuous_snd)
  have hlim := (hcont.tendsto (G⁻¹, 0)).comp (H.tendsto_inv.prodMk_nhds hbv)
  simp only [Function.comp_def, mulVec_zero, dotProduct_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [H.eventually_diag_pos, H.eventually_isUnit] with N hDN hHN
  have e := bias_identity (K N) (w N) (a N) (B0 N) μ t (S N) hHN
  rw [sqrtD_mul_inv _ _ hDN hHN, ← mulVec_mulVec] at e
  exact e.symm

/-- **Step 2 (variance)**. -/
lemma PgramInputsW.step2 (H : PgramInputsW S K w a B0 μ μ0 κ G) (t : Fin p → ℝ) :
    Tendsto (fun N => 2 * (pgramM (K N) (w N) (a N) (B0 N) t * S N * pgramM (K N) (w N) (a N) (B0 N) t *
      S N).trace) atTop (𝓝 (t ⬝ᵥ (((μ0 ^ 2 * κ) • G⁻¹) *ᵥ t))) := by
  obtain ⟨E, hE0, hC2⟩ := H.eps_bdd
  obtain ⟨CW, hW⟩ := H.loc_sqRowSum
  have hvl := variance_limit K (fun N => uW (K N) (a N) t) (fun N => epsC (S N) (w N) (B0 N) μ0)
    (fun N => rSq (S N) (w N)) (fun N => pSq (S N) (w N))
    (fun N k l => rSq_nonneg (H.posSemidef N) _ k l) (fun N k l => pSq_nonneg (H.posSemidef N) _ k l)
    (fun N k l => rSq_symm (H.symm N) _ k l) (fun N k l => pSq_symm (H.symm N) _ k l)
    hE0 hW hC2 (H.tendsto_sum_uW_sq t) (H.step2_factors t) (H.step2_symm t) (H.step2_complete t)
    (H.step2_conj t)
  have hid : ∀ N, 2 * (pgramM (K N) (w N) (a N) (B0 N) t * S N * pgramM (K N) (w N) (a N) (B0 N) t *
      S N).trace = μ0 ^ 2 * ∑ k ∈ K N, ∑ l ∈ K N, uW (K N) (a N) t k * uW (K N) (a N) t l *
        (1 + epsC (S N) (w N) (B0 N) μ0 k) * (1 + epsC (S N) (w N) (B0 N) μ0 l) *
        (rSq (S N) (w N) k l + pSq (S N) (w N) k l) := by
    intro N
    rw [two_trace_pgramM _ _ _ _ t (H.symm N), Finset.mul_sum]
    refine sum_congr rfl fun k hk => ?_
    rw [Finset.mul_sum]
    refine sum_congr rfl fun l hl => ?_
    have hvk := (H.var_pos N k hk).ne'
    have hvl := (H.var_pos N l hl).ne'
    have hbk := H.B0_ne N k hk
    have hbl := H.B0_ne N l hl
    have hμ := H.mu0_ne
    simp only [rSq, pSq, epsC, add_sub_cancel]
    unfold coefVar at hvk hvl ⊢
    field_simp
  rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
  have := hvl.const_mul (μ0 ^ 2)
  rw [show μ0 ^ 2 * (κ * t ⬝ᵥ (G⁻¹ *ᵥ t)) = μ0 ^ 2 * κ * t ⬝ᵥ (G⁻¹ *ᵥ t) by ring] at this
  exact this.congr fun N => (hid N).symm

/-- **Step 3 (no dominant eigenvalue)** with slowly growing regressors: `max_k |u_t(k)| → 0` now comes from
`A_{N,j}/√D_{N,jj} → 0`. -/
lemma PgramInputsW.step3 (H : PgramInputsW S K w a B0 μ μ0 κ G) (t : Fin p → ℝ) :
    Tendsto (fun N => ((pgramM (K N) (w N) (a N) (B0 N) t * S N) ^ 4).trace) atTop (𝓝 0) := by
  classical
  obtain ⟨A, hA, hAs⟩ := H.regressor_small
  obtain ⟨E, hE0, hC2⟩ := H.eps_bdd
  obtain ⟨ρ, hloc⟩ := H.loc_rowSum
  set y : ℕ → Fin p → ℝ := fun N => (normGram (K N) (a N))⁻¹ *ᵥ t
  set β : ℕ → ℝ := fun N => ∑ j, |y N j| * ((Real.sqrt (gramDiag (K N) (a N) j))⁻¹ * A N j)
  have hy : Tendsto y atTop (𝓝 (G⁻¹ *ᵥ t)) :=
    ((continuous_id.matrix_mulVec continuous_const).tendsto _).comp H.tendsto_inv
  have hβ : Tendsto β atTop (𝓝 0) := by
    have : Tendsto β atTop (𝓝 (∑ j : Fin p, |(G⁻¹ *ᵥ t) j| * 0)) := by
      refine tendsto_finsetSum _ fun j _ => ?_
      refine Tendsto.mul ((continuous_abs.tendsto _).comp ((continuous_apply j).tendsto _ |>.comp hy)) ?_
      exact (hAs j).congr fun N => by rw [div_eq_inv_mul]
    simpa using this
  set c : ℝ := |μ0| * (1 + E)
  have hrhs : Tendsto (fun N => 2 * (c * β N) ^ 2 * ρ ^ 4 * (c ^ 2 * ∑ k ∈ K N, uW (K N) (a N) t k ^ 2))
      atTop (𝓝 (2 * (c * 0) ^ 2 * ρ ^ 4 * (c ^ 2 * t ⬝ᵥ (G⁻¹ *ᵥ t)))) :=
    (((hβ.const_mul c).pow 2).const_mul 2 |>.mul_const _).mul ((H.tendsto_sum_uW_sq t).const_mul _)
  simp only [mul_zero, zero_pow two_ne_zero, zero_mul] at hrhs
  refine squeeze_zero_norm' ?_ hrhs
  filter_upwards [H.eventually_diag_pos, H.eventually_isUnit] with N hDN hHN
  have hsymm : ((normGram (K N) (a N))⁻¹)ᵀ = (normGram (K N) (a N))⁻¹ := by
    rw [transpose_nonsing_inv, normGram_transpose]
  have hu : ∀ k ∈ K N, |uW (K N) (a N) t k| ≤ β N := by
    intro k hk
    rw [uW_eq_normGram _ _ hDN hHN, dotProduct_mulVec, ← hsymm, vecMul_transpose]
    simp only [invSqrtD, mulVec_diagonal, dotProduct, β, y]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
    rw [abs_mul, abs_mul]
    gcongr
    · rw [abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
    · exact hA N k hk j
  have hvB : ∀ k ∈ K N, coefVar (S N) (w N) k / B0 N k = μ0 * (1 + epsC (S N) (w N) (B0 N) μ0 k) := by
    intro k hk
    have := H.B0_ne N k hk
    have := H.mu0_ne
    simp only [epsC, add_sub_cancel]
    field_simp
  have hvBle : ∀ k ∈ K N, |coefVar (S N) (w N) k / B0 N k| ≤ c := by
    intro k hk
    rw [hvB k hk, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    calc |1 + epsC (S N) (w N) (B0 N) μ0 k| ≤ |1| + |epsC (S N) (w N) (B0 N) μ0 k| := abs_add_le _ _
      _ ≤ 1 + E := by rw [abs_one]; linarith [hC2 N k hk]
  have h := abs_trace_quadSum_pow_four_le (H.symm N) (fun k : K N => w N k)
    (fun k : K N => uW (K N) (a N) t k / B0 N k) (fun k => H.var_pos N k k.2) (ρ := ρ) (δ := c * β N)
    (fun k => by
      have := hloc N k k.2
      simp only [locRowSum, coefVar] at this
      rw [← Finset.sum_coe_sort (K N)] at this
      exact this)
    (fun k => by
      have e : uW (K N) (a N) t k / B0 N k * (coefCov (S N) (w N k) (w N k)).re =
          uW (K N) (a N) t k * (coefVar (S N) (w N) k / B0 N k) := by unfold coefVar; ring
      rw [e, abs_mul, mul_comm c]
      exact mul_le_mul (hu k k.2) (hvBle k k.2) (abs_nonneg _) ((abs_nonneg _).trans (hu k k.2)))
  rw [Real.norm_eq_abs]
  refine h.trans ?_
  have hsum : ∑ k : K N, (uW (K N) (a N) t k / B0 N k * (coefCov (S N) (w N k) (w N k)).re) ^ 2 ≤
      c ^ 2 * ∑ k ∈ K N, uW (K N) (a N) t k ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_coe_sort (K N)]
    refine sum_le_sum fun k _ => ?_
    have e : uW (K N) (a N) t k / B0 N k * (coefCov (S N) (w N k) (w N k)).re =
        uW (K N) (a N) t k * (coefVar (S N) (w N) k / B0 N k) := by unfold coefVar; ring
    have hx : (coefVar (S N) (w N) k / B0 N k) ^ 2 ≤ c ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hvBle k k.2) 2
    rw [e, mul_pow, mul_comm (c ^ 2)]
    exact mul_le_mul_of_nonneg_left hx (sq_nonneg _)
  have h2 : 0 ≤ 2 * (c * β N) ^ 2 * ρ ^ 4 := by positivity
  calc 2 * (c * β N) ^ 2 * ρ ^ 4 *
        ∑ k : K N, (uW (K N) (a N) t k / B0 N k * (coefCov (S N) (w N k) (w N k)).re) ^ 2
      ≤ 2 * (c * β N) ^ 2 * ρ ^ 4 * (c ^ 2 * ∑ k ∈ K N, uW (K N) (a N) t k ^ 2) :=
        mul_le_mul_of_nonneg_left hsum h2
    _ = _ := rfl

end StepsW

/-- **The periodogram-regression CLT with slowly growing regressors**: under `PgramInputsW`,
`D_N^{1/2}(μ̂_N - μ) ⇒ N(0, μ₀² κ G⁻¹)`. -/
theorem periodogram_regression_clt_w
    {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)} {P : (N : ℕ) → Measure (Ω N)}
    [∀ N, IsProbabilityMeasure (P N)]
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {d : ℕ → ℕ} {S : (N : ℕ) → Matrix (Fin (d N)) (Fin (d N)) ℝ}
    {K : ℕ → Finset ι} {w : (N : ℕ) → ι → Fin (d N) → ℂ} {a : ℕ → ι → Fin p → ℝ} {B0 : ℕ → ι → ℝ}
    {μ : Fin p → ℝ} {μ0 κ : ℝ} {G : Matrix (Fin p) (Fin p) ℝ}
    (H : PgramInputsW S K w a B0 μ μ0 κ G)
    (ξ : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin (d N)))
    (hξ : ∀ N, HasLaw (ξ N) (multivariateGaussian 0 (S N)) (P N))
    {Y : Ω' → EuclideanSpace ℝ (Fin p)} (hY : HasLaw Y (multivariateGaussian 0 ((μ0 ^ 2 * κ) • G⁻¹)) P') :
    TendstoInDistribution
      (fun N ω => Matrix.toEuclideanCLM (𝕜 := ℝ) (sqrtD (K N) (a N))
        (WithLp.toLp 2 (lsPgram (K N) (w N) (a N) (B0 N) (ξ N ω).ofLp) - WithLp.toLp 2 μ))
      atTop Y P P' := by
  refine tendstoInDistribution_affine_quadForm d S H.posSemidef ξ hξ _ ?_
    (fun N t => pgramM (K N) (w N) (a N) (B0 N) t) (fun N t => pgramM_transpose _ _ _ _ t)
    (fun N t => t ⬝ᵥ (sqrtD (K N) (a N) *ᵥ μ)) ?_ H.step1 ((μ0 ^ 2 * κ) • G⁻¹) ?_ H.step2 H.step3 hY
  · intro N
    have hc : Continuous fun x : EuclideanSpace ℝ (Fin (d N)) => Matrix.toEuclideanCLM (𝕜 := ℝ)
        (sqrtD (K N) (a N)) (WithLp.toLp 2 (lsPgram (K N) (w N) (a N) (B0 N) x.ofLp) - WithLp.toLp 2 μ) := by
      refine (Matrix.toEuclideanCLM (𝕜 := ℝ) (sqrtD (K N) (a N))).continuous.comp ?_
      refine Continuous.sub ?_ continuous_const
      exact (PiLp.continuous_toLp 2 _).comp
        ((continuous_lsPgram _ _ _ _).comp (PiLp.continuous_ofLp 2 _))
    exact hc.measurable.comp_aemeasurable (hξ N).aemeasurable
  · intro N ω t
    rw [quadForm, ← inner_lsPgram (K N) (w N) (a N) (B0 N) μ t]
    simp [PiLp.inner_apply, dotProduct, mulVec_sub]
  · exact H.gram_posDef.inv.posSemidef.smul (by have := H.kappa_nonneg; positivity)

end GaussianLean
