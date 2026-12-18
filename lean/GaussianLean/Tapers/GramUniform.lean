import GaussianLean.Tapers.SpectralGram
import GaussianLean.Tapers.SparseGram
import GaussianLean.Tapers.WeightedL2
import GaussianLean.Tapers.LaurentSymbol
import GaussianLean.Traces.ModelCloseness

/-!
# A uniform bound on the normalized Gram matrix of tapered exponentials

`gd-lem:taperc`(2), first claim (`|⟨ũ_l,ũ_k⟩| ≤ C_M(1+|k-l|)^{-M}` for all `k, l`, under `ass:tr-density`(i) only),
with Schur's test over the lattice `Λ = (2π/L)ℤ^d`:

* `gram_quad_le_unif`: `|∑_{k,l∈S} c̄_k c_l G̃_{kl}| ≤ γ ∑_{k∈S}|c_k|²` for every finite `S ⊂ ℤ^d`, with `γ` independent
  of `S` (no condition `|k| ≥ ρ`, unlike `gram_op_asymp`);
* `norm_sum_nrmz_qVec_le`: the same in `L²(f)`: `‖∑_k c_k q_k/‖q_k‖‖ ≤ √γ |c|`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace GaussianLean.TaperGrid

open MeasureTheory GaussianLean.Taper GaussianLean.WeightedL2
open scoped Real InnerProductSpace ComplexConjugate

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **Uniform Schur bound for the normalized taper Gram matrix on lattice subsets.** -/
theorem gram_quad_le_unif {f : E → ℝ} {Cf Mf : ℝ} (hf : DensityRatio f Cf Mf) {χ : E → ℝ} (hχ : IsTaper χ)
    (hne : ∃ x, χ x ≠ 0) {L : ℝ} (hL : 0 < L) :
    ∃ γ, 0 ≤ γ ∧ ∀ (S : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ),
      ‖∑ k ∈ S, ∑ l ∈ S, (starRingEnd ℂ) (c k) * c l * gramT f χ (lat L k) (lat L l)‖ ≤
        γ * ∑ n ∈ S, ‖c n‖ ^ 2 := by
  have hne' : ∃ x, cplx χ x ≠ 0 := by
    obtain ⟨x, hx⟩ := hne; exact ⟨x, by simpa [cplx] using hx⟩
  set M : ℝ := (d : ℝ) + 1
  have hM : 0 ≤ M := by positivity
  obtain ⟨C1, hC1, hfar⟩ := qinner_normalized_le hf hχ.cplx hne' M hM
  obtain ⟨Cs, hCs, hsep⟩ := lattice_sep_sum (d := d) (M := M) (by simp only [M]; linarith)
  set aL := 2 * π / L
  have haL : 0 < aL := by positivity
  refine ⟨C1 * (1 + Cs * aL ^ (-M)), by positivity, fun S c => ?_⟩
  have hdiff : ∀ k l : Fin d → ℤ, lat L k - lat L l = lat L (k - l) := fun k l => (lat_sub L l k).symm
  set φ : (Fin d → ℤ) → (Fin d → ℤ) → ℝ := fun k l => C1 * (1 + ‖lat L (k - l)‖) ^ (-M)
  have hφsym : ∀ k l, φ k l = φ l k := by
    intro k l
    have : ‖lat L (k - l)‖ = ‖lat L (l - k)‖ := by rw [← hdiff, ← hdiff, norm_sub_rev]
    simp only [φ, this]
  have hEφ : ∀ k ∈ S, ∀ l ∈ S, ‖gramT f χ (lat L k) (lat L l)‖ ≤ φ k l := by
    intro k _ l _
    have := hfar (lat L k) (lat L l)
    rw [hdiff] at this
    rw [gramT, norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact this
  have hinj : ∀ (k : Fin d → ℤ) (T : Finset (Fin d → ℤ)), Set.InjOn (fun l => k - l) (T : Set (Fin d → ℤ)) :=
    fun k T x _ y _ hxy => sub_right_injective hxy
  have hrow : ∀ k ∈ S, ∑ l ∈ S, φ k l ≤ C1 * (1 + Cs * aL ^ (-M)) := by
    intro k _
    have hsplit : ∑ l ∈ S, φ k l ≤ C1 + ∑ l ∈ S.erase k, φ k l := by
      by_cases hk : k ∈ S
      · rw [← Finset.add_sum_erase S _ hk]
        have : φ k k = C1 := by
          simp only [φ, sub_self]
          have : lat L (0 : Fin d → ℤ) = 0 := by ext i; simp [lat]
          rw [this, norm_zero, add_zero, Real.one_rpow, mul_one]
        rw [this]
      · rw [Finset.erase_eq_of_notMem hk]; linarith
    have hoff : ∑ l ∈ S.erase k, (1 + ‖lat L (k - l)‖) ^ (-M) ≤ Cs * aL ^ (-M) := by
      rw [← Finset.sum_image (f := fun m => (1 + ‖lat L m‖) ^ (-M)) (hinj k _)]
      have h0 : (0 : Fin d → ℤ) ∉ (S.erase k).image (fun l => k - l) := by
        intro hm
        obtain ⟨l, hl, hl0⟩ := Finset.mem_image.mp hm
        exact (Finset.mem_erase.mp hl).1 (sub_eq_zero.mp hl0).symm
      have := hsep aL haL _ h0
      simpa only [lat_eq] using this
    calc ∑ l ∈ S, φ k l ≤ C1 + ∑ l ∈ S.erase k, φ k l := hsplit
      _ = C1 + C1 * ∑ l ∈ S.erase k, (1 + ‖lat L (k - l)‖) ^ (-M) := by rw [Finset.mul_sum]
      _ ≤ C1 + C1 * (Cs * aL ^ (-M)) := by gcongr
      _ = _ := by ring
  exact quad_le_of_rowsum S _ φ _ hEφ hφsym hrow c

/-- `‖q_k‖_{L²(f)} = √(qnorm)`. -/
lemma norm_qVec {f : E → ℝ} {Cf Mf : ℝ} (hf : DensityRatio f Cf Mf) (hfi : Integrable f) {χ : E → ℝ}
    (hχ : IsTaper χ) (k : E) : ‖qVec f χ k‖ = Real.sqrt (qnorm f (angFT (cplx χ)) k) := by
  have h := inner_qVec hf.meas (fun ω => (hf.pos ω).le) hfi hχ k k
  rw [qinner_self] at h
  have h1 : ‖⟪qVec f χ k, qVec f χ k⟫_ℂ‖ = ‖qVec f χ k‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm]
  have h2 : ‖qVec f χ k‖ ^ 2 = qnorm f (angFT (cplx χ)) k := by
    rw [← h1, h, Complex.norm_real, Real.norm_of_nonneg]
    exact integral_nonneg fun ω => mul_nonneg (hf.pos ω).le (sq_nonneg _)
  rw [← h2, Real.sqrt_sq (norm_nonneg _)]

/-- **The model Gram bound in `L²(f)`**: `‖∑_{k∈S} c_k q_k/‖q_k‖‖ ≤ √γ (∑|c_k|²)^{1/2}`, `γ` independent of `S`. -/
theorem norm_sum_nrmz_qVec_le {f : E → ℝ} {Cf Mf : ℝ} (hf : DensityRatio f Cf Mf) (hfi : Integrable f)
    {χ : E → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0) {L : ℝ} (hL : 0 < L) :
    ∃ γ, 0 ≤ γ ∧ ∀ (S : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ),
      ‖∑ k ∈ S, c k • GaussianLean.ModelClose.nrmz ℂ (qVec f χ (lat L k))‖ ≤
        Real.sqrt γ * Real.sqrt (∑ n ∈ S, ‖c n‖ ^ 2) := by
  obtain ⟨γ, hγ, hG⟩ := gram_quad_le_unif hf hχ hne hL
  refine ⟨γ, hγ, fun S c => ?_⟩
  set v : (Fin d → ℤ) → Lp ℂ 2 (wμ volume f) := fun k => GaussianLean.ModelClose.nrmz ℂ (qVec f χ (lat L k))
  have hinner : ∀ k l, ⟪v k, v l⟫_ℂ = gramT f χ (lat L k) (lat L l) := by
    intro k l
    simp only [v, GaussianLean.ModelClose.nrmz, inner_smul_left, inner_smul_right, norm_qVec hf hfi hχ,
      inner_qVec hf.meas (fun ω => (hf.pos ω).le) hfi hχ, gramT]
    have hq : ∀ k, 0 ≤ qnorm f (angFT (cplx χ)) k := fun k =>
      integral_nonneg fun ω => mul_nonneg (hf.pos ω).le (sq_nonneg _)
    rw [Real.sqrt_mul (hq _), Complex.ofReal_mul]
    simp only [RCLike.conj_ofReal, Complex.conj_ofReal]
    field_simp
    rw [map_div₀, map_one, RCLike.conj_ofReal]
    simp only [show ∀ x : ℝ, (RCLike.ofReal x : ℂ) = (x : ℂ) from fun x => rfl]
    ring
  have hsq : ‖∑ k ∈ S, c k • v k‖ ^ 2 ≤ γ * ∑ n ∈ S, ‖c n‖ ^ 2 := by
    have e : ⟪∑ k ∈ S, c k • v k, ∑ k ∈ S, c k • v k⟫_ℂ =
        ∑ k ∈ S, ∑ l ∈ S, (starRingEnd ℂ) (c k) * c l * gramT f χ (lat L k) (lat L l) := by
      rw [sum_inner]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [inner_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [inner_smul_left, inner_smul_right, hinner]; ring
    have hn : ‖⟪∑ k ∈ S, c k • v k, ∑ k ∈ S, c k • v k⟫_ℂ‖ = ‖∑ k ∈ S, c k • v k‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm]
    rw [← hn, e]
    exact hG S c
  have hs : 0 ≤ ∑ n ∈ S, ‖c n‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [← Real.sqrt_mul hγ, ← Real.sqrt_sq (norm_nonneg _)]
  exact Real.sqrt_le_sqrt hsq

end GaussianLean.TaperGrid
