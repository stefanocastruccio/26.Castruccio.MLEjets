import GaussianLean.Traces.LoewnerHS

/-!
# Trace and Bessel for spectral covariance matrices (`gd-thm:bound`(a), `gd-lem:bessel`)

**Matrix Bessel inequality** (`trace_inv_mul_le_of_block`): if `G ⪰ 0`, `M`, `Q` are symmetric and the block form
`aᵀGa + 2aᵀMb + bᵀQb` is nonnegative (the Gram matrix of `(e_t)` and `(s e_t)` in `L²(f)`), then
`tr(G⁻¹MG⁻¹M) ≤ tr(G⁻¹Q)` (Schur complement `Q - MG⁻¹M ⪰ 0`, then `tr(XY) ≥ 0`).

**Spectral covariance matrices.** For points `x_1, …, x_n` of a real inner product space and a weight `w`,
`specCov x w = (∫ cos⟨ω, x_j - x_k⟩ w(ω) dω)_{jk}` (the real part of `∫ e^{i⟨ω, x_j - x_k⟩} w`, which is the whole of it
when `w` is even). With `Σ = specCov x f`, `Σ̇ = specCov x (s f)` (`∂_vΣ`, `s = ∂_v log f`), `Q = specCov x (s² f)` and the
design density `gramDens x f = f · e*Σ⁻¹e = f ∑_{jk}(Σ⁻¹)_{jk}cos⟨ω, x_j - x_k⟩` (`k_T f` in the form `e(ω)*Σ⁻¹e(ω)`):

* `specCov_block_nonneg`: the block form is `∫ |∑_j (a_j + b_j s) e^{i⟨ω,x_j⟩}|² f ≥ 0`;
* `integral_mul_gramDens`: `∫ g k_T f = tr(Σ⁻¹ specCov x (g f))`; `integral_gramDens`: `μ_T(ℝ^d) = n`;
* `info_le_half_integral_gramDens` (`gd-thm:bound`(a)): `½tr(Σ⁻¹Σ̇Σ⁻¹Σ̇) ≤ ½∫ s² dμ_T`;
  `info_eq_of_const`: equality `= nc²/2` when `s ≡ c`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace GaussianLean

open Matrix MeasureTheory
open scoped InnerProductSpace

/-- The Schur complement `Q - MG⁻¹M ⪰ 0` from the block form (`G ⪰ 0` invertible; any index type). -/
theorem schur_posSemidef_of_block {ι : Type*} [Fintype ι] [DecidableEq ι] (G M Q : Matrix ι ι ℝ)
    (hG : G.PosSemidef) (hdet : IsUnit G.det) (hM : Mᵀ = M) (hQ : Qᵀ = Q)
    (hblock : ∀ a b : ι → ℝ, 0 ≤ a ⬝ᵥ (G *ᵥ a) + 2 * (a ⬝ᵥ (M *ᵥ b)) + b ⬝ᵥ (Q *ᵥ b)) :
    (Q - M * G⁻¹ * M).PosSemidef := by
  have hGt : Gᵀ = G := by
    have := hG.1; rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at this
  have hGit : (G⁻¹)ᵀ = G⁻¹ := by rw [Matrix.transpose_nonsing_inv, hGt]
  refine posSemidef_iff_dotProduct_mulVec.2 ⟨?_, fun x => ?_⟩
  · simp only [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_sub, transpose_mul, hM, hQ, hGit,
      Matrix.mul_assoc]
  · simp only [star_trivial]
    set y := M *ᵥ x
    set z := G⁻¹ *ᵥ y
    have h := hblock (-z) x
    have e1 : (-z) ⬝ᵥ (G *ᵥ (-z)) = z ⬝ᵥ y := by
      rw [mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg, mulVec_mulVec,
        Matrix.mul_nonsing_inv _ hdet, one_mulVec]
    have e2 : (-z) ⬝ᵥ (M *ᵥ x) = -(z ⬝ᵥ y) := by rw [neg_dotProduct]
    have e3 : x ⬝ᵥ ((Q - M * G⁻¹ * M) *ᵥ x) = x ⬝ᵥ (Q *ᵥ x) - y ⬝ᵥ z := by
      have hxM : x ᵥ* M = y := by simp only [y]; rw [← vecMul_transpose, hM]
      rw [sub_mulVec, dotProduct_sub, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec x M, hxM]
    rw [e1, e2] at h
    rw [e3, dotProduct_comm y z]
    linarith

/-- **Matrix Bessel inequality** (any index type). -/
theorem trace_inv_mul_le_of_block {ι : Type*} [Fintype ι] [DecidableEq ι] (G M Q : Matrix ι ι ℝ)
    (hG : G.PosSemidef) (hM : Mᵀ = M) (hQ : Qᵀ = Q)
    (hblock : ∀ a b : ι → ℝ, 0 ≤ a ⬝ᵥ (G *ᵥ a) + 2 * (a ⬝ᵥ (M *ᵥ b)) + b ⬝ᵥ (Q *ᵥ b)) :
    (G⁻¹ * M * G⁻¹ * M).trace ≤ (G⁻¹ * Q).trace := by
  by_cases hdet : IsUnit G.det
  swap
  · rw [Matrix.nonsing_inv_apply_not_isUnit _ hdet]; simp
  have h := trace_mul_nonneg_of_posSemidef hG.inv (schur_posSemidef_of_block G M Q hG hdet hM hQ hblock)
  simp only [Matrix.mul_sub, trace_sub] at h
  have : G⁻¹ * (M * G⁻¹ * M) = G⁻¹ * M * G⁻¹ * M := by simp only [Matrix.mul_assoc]
  rw [this] at h
  linarith

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasurableSpace V] [BorelSpace V]
  {μ : Measure V}

/-- The spectral covariance matrix `(∫ cos⟨ω, x_j - x_k⟩ w(ω) dμ)_{jk}`. -/
def specCov {n : ℕ} (μ : Measure V) (x : Fin n → V) (w : V → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun j k => ∫ ω, Real.cos ⟪ω, x j - x k⟫_ℝ * w ω ∂μ

lemma specCov_symm {n : ℕ} (x : Fin n → V) (w : V → ℝ) : (specCov μ x w)ᵀ = specCov μ x w := by
  ext j k
  simp only [specCov, transpose_apply, of_apply]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  simp only
  rw [← neg_sub (x j), inner_neg_right, Real.cos_neg]

lemma specCov_comm {n : ℕ} (x : Fin n → V) (w : V → ℝ) (j k : Fin n) :
    specCov μ x w j k = specCov μ x w k j := by
  have := congrFun (congrFun (specCov_symm (μ := μ) x w) k) j
  rw [transpose_apply] at this
  exact this

lemma continuous_cos_inner (y : V) : Continuous fun ω : V => Real.cos ⟪ω, y⟫_ℝ :=
  Real.continuous_cos.comp (continuous_id.inner continuous_const)

/-- `∫ (∑_{jk} C_{jk} cos⟨ω, x_j - x_k⟩) w = ∑_{jk} C_{jk} (specCov x w)_{jk}`. -/
lemma integral_sum_cos {n : ℕ} (x : Fin n → V) (C : Fin n → Fin n → ℝ) {w : V → ℝ} (hw : Integrable w μ) :
    ∫ ω, (∑ j, ∑ k, C j k * Real.cos ⟪ω, x j - x k⟫_ℝ) * w ω ∂μ = ∑ j, ∑ k, C j k * specCov μ x w j k := by
  have hint : ∀ j k, Integrable (fun ω => Real.cos ⟪ω, x j - x k⟫_ℝ * w ω) μ := fun j k =>
    hw.bdd_mul (continuous_cos_inner _).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => by simpa using Real.abs_cos_le_one _)
  simp only [Finset.sum_mul]
  rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => ?_]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_finsetSum _ fun k _ => ?_]
    · refine Finset.sum_congr rfl fun k _ => ?_
      simp only [specCov, of_apply, mul_assoc]
      exact integral_const_mul _ _
    · simpa only [mul_assoc] using (hint j k).const_mul (C j k)
  · simpa only [mul_assoc] using (hint j k).const_mul (C j k)

lemma dotProduct_specCov {n : ℕ} (x : Fin n → V) (u v : Fin n → ℝ) {w : V → ℝ} (hw : Integrable w μ) :
    u ⬝ᵥ (specCov μ x w *ᵥ v) = ∫ ω, (∑ j, ∑ k, (u j * v k) * Real.cos ⟪ω, x j - x k⟫_ℝ) * w ω ∂μ := by
  rw [integral_sum_cos x _ hw]
  simp only [dotProduct, mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  ring

/-- `∑_{jk} u_jv_k cos(θ_j - θ_k) = (∑u_j cos θ_j)(∑v_k cos θ_k) + (∑u_j sin θ_j)(∑v_k sin θ_k)`. -/
lemma sum_cos_sub {n : ℕ} (x : Fin n → V) (u v : Fin n → ℝ) (ω : V) :
    ∑ j, ∑ k, (u j * v k) * Real.cos ⟪ω, x j - x k⟫_ℝ =
      (∑ j, u j * Real.cos ⟪ω, x j⟫_ℝ) * (∑ k, v k * Real.cos ⟪ω, x k⟫_ℝ) +
        (∑ j, u j * Real.sin ⟪ω, x j⟫_ℝ) * (∑ k, v k * Real.sin ⟪ω, x k⟫_ℝ) := by
  rw [Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [inner_sub_right, Real.cos_sub]; ring

/-- **Block positivity**: `aᵀΣa + 2aᵀΣ̇b + bᵀQb = ∫|∑_j(a_j + b_j s)e^{i⟨ω,x_j⟩}|² f ≥ 0`. -/
theorem specCov_block_nonneg {n : ℕ} (x : Fin n → V) {f s : V → ℝ} (hf0 : ∀ ω, 0 ≤ f ω) (hf : Integrable f μ)
    (hsf : Integrable (fun ω => s ω * f ω) μ) (hssf : Integrable (fun ω => s ω ^ 2 * f ω) μ) (a b : Fin n → ℝ) :
    0 ≤ a ⬝ᵥ (specCov μ x f *ᵥ a) + 2 * (a ⬝ᵥ (specCov μ x (fun ω => s ω * f ω) *ᵥ b)) +
      b ⬝ᵥ (specCov μ x (fun ω => s ω ^ 2 * f ω) *ᵥ b) := by
  rw [dotProduct_specCov x a a hf, dotProduct_specCov x a b hsf, dotProduct_specCov x b b hssf]
  set P : (Fin n → ℝ) → (Fin n → ℝ) → V → ℝ := fun u v ω => ∑ j, ∑ k, (u j * v k) * Real.cos ⟪ω, x j - x k⟫_ℝ
  have hPb : ∀ u v, ∃ c, ∀ ω, ‖P u v ω‖ ≤ c := fun u v =>
    ⟨∑ j, ∑ k, |u j * v k|, fun ω => by
      refine (Real.norm_eq_abs _ ▸ Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)⟩
  have hPm : ∀ u v, AEStronglyMeasurable (P u v) μ := fun u v =>
    (continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun k _ =>
      continuous_const.mul (continuous_cos_inner _)).aestronglyMeasurable
  have hI : ∀ u v {w : V → ℝ}, Integrable w μ → Integrable (fun ω => P u v ω * w ω) μ := fun u v w hw => by
    obtain ⟨c, hc⟩ := hPb u v
    exact hw.bdd_mul (hPm u v) (Filter.Eventually.of_forall hc)
  have hpt : ∀ ω, 0 ≤ (P a a ω * f ω + 2 * (P a b ω * (s ω * f ω))) + P b b ω * (s ω ^ 2 * f ω) := by
    intro ω
    simp only [P, sum_cos_sub]
    set A1 := ∑ j, a j * Real.cos ⟪ω, x j⟫_ℝ
    set A2 := ∑ j, a j * Real.sin ⟪ω, x j⟫_ℝ
    set B1 := ∑ j, b j * Real.cos ⟪ω, x j⟫_ℝ
    set B2 := ∑ j, b j * Real.sin ⟪ω, x j⟫_ℝ
    have : (A1 * A1 + A2 * A2) * f ω + 2 * ((A1 * B1 + A2 * B2) * (s ω * f ω)) +
        (B1 * B1 + B2 * B2) * (s ω ^ 2 * f ω) = ((A1 + s ω * B1) ^ 2 + (A2 + s ω * B2) ^ 2) * f ω := by ring
    rw [this]
    exact mul_nonneg (by positivity) (hf0 ω)
  have hnn := integral_nonneg (μ := μ) hpt
  have h1 : ∫ ω, (P a a ω * f ω + 2 * (P a b ω * (s ω * f ω))) + P b b ω * (s ω ^ 2 * f ω) ∂μ =
      (∫ ω, (P a a ω * f ω + 2 * (P a b ω * (s ω * f ω))) ∂μ) + ∫ ω, P b b ω * (s ω ^ 2 * f ω) ∂μ :=
    integral_add ((hI a a hf).add ((hI a b hsf).const_mul 2)) (hI b b hssf)
  have h2 : ∫ ω, (P a a ω * f ω + 2 * (P a b ω * (s ω * f ω))) ∂μ =
      (∫ ω, P a a ω * f ω ∂μ) + ∫ ω, 2 * (P a b ω * (s ω * f ω)) ∂μ :=
    integral_add (hI a a hf) ((hI a b hsf).const_mul 2)
  have h3 : ∫ ω, 2 * (P a b ω * (s ω * f ω)) ∂μ = 2 * ∫ ω, P a b ω * (s ω * f ω) ∂μ := integral_const_mul _ _
  change 0 ≤ (∫ ω, P a a ω * f ω ∂μ) + 2 * (∫ ω, P a b ω * (s ω * f ω) ∂μ) + ∫ ω, P b b ω * (s ω ^ 2 * f ω) ∂μ
  linarith

/-- The design density `k_T f = f · e*Σ⁻¹e = f ∑_{jk}(Σ⁻¹)_{jk} cos⟨ω, x_j - x_k⟩`. -/
def gramDens {n : ℕ} (μ : Measure V) (x : Fin n → V) (f : V → ℝ) (ω : V) : ℝ :=
  f ω * ∑ j, ∑ k, (specCov μ x f)⁻¹ j k * Real.cos ⟪ω, x j - x k⟫_ℝ

/-- `∫ g dμ_T = tr(Σ⁻¹ specCov x (g f))`. -/
theorem integral_mul_gramDens {n : ℕ} (x : Fin n → V) {f g : V → ℝ} (hgf : Integrable (fun ω => g ω * f ω) μ) :
    ∫ ω, g ω * gramDens μ x f ω ∂μ = ((specCov μ x f)⁻¹ * specCov μ x (fun ω => g ω * f ω)).trace := by
  have h := integral_sum_cos (μ := μ) x (fun j k => (specCov μ x f)⁻¹ j k) hgf
  have e : (fun ω => g ω * gramDens μ x f ω) =
      fun ω => (∑ j, ∑ k, (specCov μ x f)⁻¹ j k * Real.cos ⟪ω, x j - x k⟫_ℝ) * (g ω * f ω) := by
    funext ω; simp only [gramDens]; ring
  rw [e, h]
  simp only [Matrix.trace, diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  rw [specCov_comm x _ j k]

/-- **Mass of the spectral measure of the design**: `μ_T(ℝ^d) = ∫ k_T f = tr(Σ⁻¹Σ) = n` for invertible `Σ`. -/
theorem integral_gramDens {n : ℕ} (x : Fin n → V) {f : V → ℝ} (hf : Integrable f μ)
    (hdet : IsUnit (specCov μ x f).det) : ∫ ω, gramDens μ x f ω ∂μ = n := by
  have h := integral_mul_gramDens (μ := μ) x (g := fun _ => 1) (f := f) (by simpa using hf)
  simp only [one_mul] at h
  rw [h, show (fun ω => f ω) = f from rfl, Matrix.nonsing_inv_mul _ hdet, trace_one, Fintype.card_fin]

/-- **`gd-thm:bound`(a)** in direction `v`: with `Σ = specCov x f`, `Σ̇ = specCov x (s f)` and `s = s_v`,
`vᵀI_Tv = ½tr(Σ⁻¹Σ̇Σ⁻¹Σ̇) ≤ ½∫ s² k_T f`. -/
theorem info_le_half_integral_gramDens {n : ℕ} (x : Fin n → V) {f s : V → ℝ} (hf0 : ∀ ω, 0 ≤ f ω)
    (hf : Integrable f μ) (hsf : Integrable (fun ω => s ω * f ω) μ) (hssf : Integrable (fun ω => s ω ^ 2 * f ω) μ) :
    (1 / 2 : ℝ) * ((specCov μ x f)⁻¹ * specCov μ x (fun ω => s ω * f ω) * (specCov μ x f)⁻¹ *
        specCov μ x (fun ω => s ω * f ω)).trace ≤
      (1 / 2 : ℝ) * ∫ ω, s ω ^ 2 * gramDens μ x f ω ∂μ := by
  rw [integral_mul_gramDens x hssf]
  refine mul_le_mul_of_nonneg_left (trace_inv_mul_le_of_block _ _ _ ?_ (specCov_symm x _) (specCov_symm x _)
    (specCov_block_nonneg x hf0 hf hsf hssf)) (by norm_num)
  refine posSemidef_iff_dotProduct_mulVec.2 ⟨?_, fun a => ?_⟩
  · simpa [IsHermitian, conjTranspose_eq_transpose_of_trivial] using specCov_symm (μ := μ) x f
  · have := specCov_block_nonneg (μ := μ) x hf0 hf hsf hssf a 0
    simpa using this

/-- **Equality case of `gd-thm:bound`(a)**: for a constant score `s ≡ c`, `½tr(Σ⁻¹Σ̇Σ⁻¹Σ̇) = nc²/2 = ½∫ c² k_T f`. -/
theorem info_eq_of_const {n : ℕ} (x : Fin n → V) {f : V → ℝ} (hf : Integrable f μ)
    (hdet : IsUnit (specCov μ x f).det) (c : ℝ) :
    (1 / 2 : ℝ) * ((specCov μ x f)⁻¹ * specCov μ x (fun ω => c * f ω) * (specCov μ x f)⁻¹ *
        specCov μ x (fun ω => c * f ω)).trace = n * c ^ 2 / 2 ∧
      (1 / 2 : ℝ) * ∫ ω, c ^ 2 * gramDens μ x f ω ∂μ = n * c ^ 2 / 2 := by
  have hc : specCov μ x (fun ω => c * f ω) = c • specCov μ x f := by
    ext j k
    rw [Matrix.smul_apply]
    simp only [specCov, of_apply, smul_eq_mul]
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    simp only; ring
  constructor
  · rw [hc]
    have h1 : (specCov μ x f)⁻¹ * (c • specCov μ x f) = c • (1 : Matrix (Fin n) (Fin n) ℝ) := by
      rw [Matrix.mul_smul, Matrix.nonsing_inv_mul _ hdet]
    rw [show (specCov μ x f)⁻¹ * (c • specCov μ x f) * (specCov μ x f)⁻¹ * (c • specCov μ x f) =
      ((specCov μ x f)⁻¹ * (c • specCov μ x f)) * ((specCov μ x f)⁻¹ * (c • specCov μ x f)) by
        simp only [Matrix.mul_assoc], h1]
    simp [trace_smul]; ring
  · rw [integral_const_mul, integral_gramDens x hf hdet]; ring

/-- `Σ = specCov x f ⪰ 0` for `f ≥ 0`. -/
theorem specCov_posSemidef {n : ℕ} (x : Fin n → V) {f : V → ℝ} (hf0 : ∀ ω, 0 ≤ f ω) (hf : Integrable f μ) :
    (specCov μ x f).PosSemidef := by
  refine posSemidef_iff_dotProduct_mulVec.2 ⟨?_, fun a => ?_⟩
  · simpa [IsHermitian, conjTranspose_eq_transpose_of_trivial] using specCov_symm (μ := μ) x f
  · have := specCov_block_nonneg (μ := μ) x (s := fun _ => 0) hf0 hf (by simp) (by simp) a 0
    simpa using this

/-- `k_T f ≥ 0`: `∑_{jk}(Σ⁻¹)_{jk}cos(θ_j - θ_k) = cᵀΣ⁻¹c + sᵀΣ⁻¹s` with `c_j = cos θ_j`, `s_j = sin θ_j`. -/
theorem gramDens_nonneg {n : ℕ} (x : Fin n → V) {f : V → ℝ} (hf0 : ∀ ω, 0 ≤ f ω) (hf : Integrable f μ) (ω : V) :
    0 ≤ gramDens μ x f ω := by
  have hP := (specCov_posSemidef (μ := μ) x hf0 hf).inv
  set A := (specCov μ x f)⁻¹
  set c : Fin n → ℝ := fun j => Real.cos ⟪ω, x j⟫_ℝ
  set sn : Fin n → ℝ := fun j => Real.sin ⟪ω, x j⟫_ℝ
  have e : ∑ j, ∑ k, A j k * Real.cos ⟪ω, x j - x k⟫_ℝ = c ⬝ᵥ (A *ᵥ c) + sn ⬝ᵥ (A *ᵥ sn) := by
    simp only [dotProduct, mulVec, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    simp only [c, sn, inner_sub_right, Real.cos_sub]; ring
  have h1 := (posSemidef_iff_dotProduct_mulVec.1 hP).2 c
  have h2 := (posSemidef_iff_dotProduct_mulVec.1 hP).2 sn
  simp only [star_trivial] at h1 h2
  unfold gramDens
  rw [e]
  exact mul_nonneg (hf0 ω) (by linarith)

lemma measurable_gramDens {n : ℕ} (x : Fin n → V) {f : V → ℝ} (hfm : Measurable f) :
    Measurable (gramDens μ x f) :=
  hfm.mul (Finset.measurable_sum _ fun j _ => Finset.measurable_sum _ fun k _ =>
    measurable_const.mul (continuous_cos_inner _).measurable)

/-- `∫ g k_T f` is finite for `g f` integrable: `|k_T f| ≤ f ∑|Σ⁻¹_{jk}|`. -/
lemma integrable_mul_gramDens {n : ℕ} (x : Fin n → V) {f g : V → ℝ} (hfm : Measurable f)
    (hgf : Integrable (fun ω => g ω * f ω) μ) : Integrable (fun ω => g ω * gramDens μ x f ω) μ := by
  have hb : ∀ ω, ‖∑ j, ∑ k, (specCov μ x f)⁻¹ j k * Real.cos ⟪ω, x j - x k⟫_ℝ‖ ≤
      ∑ j, ∑ k, |(specCov μ x f)⁻¹ j k| := fun ω => by
    refine (Real.norm_eq_abs _ ▸ Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  have := hgf.bdd_mul (c := ∑ j, ∑ k, |(specCov μ x f)⁻¹ j k|)
    ((Finset.measurable_sum _ fun j _ => Finset.measurable_sum _ fun k _ =>
      measurable_const.mul (continuous_cos_inner _).measurable).aestronglyMeasurable)
    (Filter.Eventually.of_forall hb)
  refine this.congr (Filter.Eventually.of_forall fun ω => ?_)
  simp only [gramDens, Pi.mul_apply]; ring

/-- **`gd-thm:bound`(a) in measure form**: `vᵀI_Tv ≤ ½∫ s² dμ_T` with `μ_T = k_T f λ`, as `[0, ∞]`-valued integrals. -/
theorem info_le_lintegral_gramDens {n : ℕ} (x : Fin n → V) {f s : V → ℝ} (hf0 : ∀ ω, 0 ≤ f ω)
    (hfm : Measurable f) (hsm : Measurable s)
    (hf : Integrable f μ) (hsf : Integrable (fun ω => s ω * f ω) μ) (hssf : Integrable (fun ω => s ω ^ 2 * f ω) μ) :
    ENNReal.ofReal ((1 / 2 : ℝ) * ((specCov μ x f)⁻¹ * specCov μ x (fun ω => s ω * f ω) * (specCov μ x f)⁻¹ *
        specCov μ x (fun ω => s ω * f ω)).trace) ≤
      2⁻¹ * ∫⁻ ω, ENNReal.ofReal (s ω ^ 2) ∂(μ.withDensity fun ω => ENNReal.ofReal (gramDens μ x f ω)) := by
  refine (ENNReal.ofReal_le_ofReal (info_le_half_integral_gramDens x hf0 hf hsf hssf)).trans (le_of_eq ?_)
  have hm1 : Measurable fun ω => ENNReal.ofReal (gramDens μ x f ω) :=
    ENNReal.measurable_ofReal.comp (measurable_gramDens x hfm)
  have hm2 : Measurable fun ω => ENNReal.ofReal (s ω ^ 2) := ENNReal.measurable_ofReal.comp (hsm.pow_const 2)
  rw [ENNReal.ofReal_mul (by norm_num), ofReal_integral_eq_lintegral_ofReal (integrable_mul_gramDens x hfm hssf)
      (Filter.Eventually.of_forall fun ω => mul_nonneg (sq_nonneg _) (gramDens_nonneg x hf0 hf ω)),
    lintegral_withDensity_eq_lintegral_mul _ hm1 hm2]
  congr 1
  · rw [one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
  · refine lintegral_congr fun ω => ?_
    simp only [Pi.mul_apply]
    rw [← ENNReal.ofReal_mul (gramDens_nonneg x hf0 hf ω), mul_comm]

/-- **Mass in `[0, ∞]`**: `∫ k_T f = n`. -/
theorem lintegral_gramDens {n : ℕ} (x : Fin n → V) {f : V → ℝ} (hf0 : ∀ ω, 0 ≤ f ω) (hfm : Measurable f)
    (hf : Integrable f μ) (hdet : IsUnit (specCov μ x f).det) :
    ∫⁻ ω, ENNReal.ofReal (gramDens μ x f ω) ∂μ = n := by
  have hi := integrable_mul_gramDens (μ := μ) x (g := fun _ => 1) hfm (by simpa using hf)
  simp only [one_mul] at hi
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall (gramDens_nonneg x hf0 hf)),
    integral_gramDens x hf hdet]
  simp

end GaussianLean
