import GaussianLean.Tapers.SpectralRates
import GaussianLean.Matrices.GramPerturb

/-!
# `gd-lem:taperc` on a sparse set of frequencies: the normalised Gram matrix of tapered exponentials

For a density `f` with the ratio bound (`DensityRatio f C_f M_f`) and the gradient bound `|∇ log f| ≤ C_g(1+|ω|)^{-1}`
(`LogGrad f C_g`), a nonzero taper `χ`, `G = 𝓕χ`, `N₂ = ∫|G|² = (2π)^d‖χ‖₂²` and `q_k = G(· - k)` in `L²(f)`, the
entries of the Gram matrix normalised by the nominal values `N₂ f(k)` (not by the exact norms `‖q_k‖²`) are
`gramN f χ k l = ⟨q_k, q_l⟩_f / {N₂f(k) N₂f(l)}^{1/2}` (`qinner f G k l = ∫ f \bar q_k q_l`).

* `qinner_self`: `⟨q_k,q_k⟩ = ‖q_k‖²`;
* `qnorm_rel_le`: `|‖q_k‖²/(N₂ f(k)) - 1| ≤ e(R, K₀) = 2C_ge^{C_g} R/K₀ + (C_f+1)τ_{-1}τ_R/N₂` for `|k| ≥ K₀ ≥ 2R`
  (`qnorm_rate`, `gd-lem:taperc`(1) with rate);
* `taper_sparse_gram` (`taper_sparse_gram_unif`: `C` uniform over the densities with the same constants): for any
  finite family of frequencies `k_i` with `|k_i| ≥ K₀` and a second family `k'_i`
  (`|k'_i| ≥ K₀`, `|k_i - k'_j| = |k_j - k'_i|`):
  `‖(gramN(k_i,k_j)) - I‖ ≤ e + C(1+e)ρ` and `‖(gramN(k_i,k'_j))‖ ≤ C(1+e)ρ'`, where
  `ρ ≥ ∑_{j≠i}(1+|k_i-k_j|)^{-M}` and `ρ' ≥ ∑_j (1+|k_i-k'_j|)^{-M}` (Schur's test with the off-diagonal decay
  `qinner_normalized_le`, `gd-lem:taperc`(2)). On a lattice with separation `s` the sums are `≤ C s^{-M}`; with
  `k'_j = -k_j` in a half-space this is the pseudo-covariance of `lem:far-sparse`/`lem:nlsparse`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace GaussianLean.Taper

open MeasureTheory
open scoped Matrix.Norms.L2Operator

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- `N₂ = ∫ |𝓕χ|²`. -/
def tN2 (χ : V → ℝ) : ℝ := ∫ ζ, ‖angFT (cplx χ) ζ‖ ^ 2

/-- Gram entries normalised by the nominal values `N₂ f(k)`. -/
def gramN (f χ : V → ℝ) (k l : V) : ℂ :=
  qinner f (angFT (cplx χ)) k l / ((Real.sqrt (tN2 χ * f k * (tN2 χ * f l)) : ℝ) : ℂ)

/-- The relative diagonal error of `gd-lem:taperc`(1) with rate. -/
def taperErr (χ : V → ℝ) (Cf Cg a R K₀ : ℝ) : ℝ :=
  2 * Cg * Real.exp Cg * (R / K₀) +
    (Cf + 1) * (tauR (angFT (cplx χ)) a (-1) * tauR (angFT (cplx χ)) a R) / tN2 χ

lemma qinner_self (f : V → ℝ) (G : V → ℂ) (k : V) : qinner f G k k = (qnorm f G k : ℂ) := by
  unfold qinner qnorm
  rw [← integral_complex_ofReal]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  simp only
  rw [Complex.conj_mul']
  push_cast; ring

lemma tN2_pos {χ : V → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0) : 0 < tN2 χ := by
  have h1 : DensityRatio (fun _ : V => (1 : ℝ)) 1 0 :=
    ⟨fun _ => one_pos, measurable_const, le_rfl, fun _ _ => by simp⟩
  have hne' : ∃ x, cplx χ x ≠ 0 := by
    obtain ⟨x, hx⟩ := hne; exact ⟨x, by simpa [cplx] using hx⟩
  obtain ⟨c, hc, hlow⟩ := qnorm_ge h1 hχ.cplx hne'
  have := hlow 0
  simp only [qnorm, sub_zero, one_mul, mul_one] at this
  exact lt_of_lt_of_le hc this

/-- `|‖q_k‖²/(N₂f(k)) - 1| ≤ e` (`qnorm_rate`). -/
theorem qnorm_rel_le {f : V → ℝ} {Cf Mf Cg : ℝ} (hf : DensityRatio f Cf Mf) (hg : LogGrad f Cg)
    {χ : V → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0) {a : ℝ} (ha : Mf ≤ a) {R K₀ : ℝ} (hR : 0 ≤ R)
    (hRK : 2 * R ≤ K₀) (hK₀ : 0 < K₀) (k : V) (hk : K₀ ≤ ‖k‖) :
    |qnorm f (angFT (cplx χ)) k - tN2 χ * f k| ≤ taperErr χ Cf Cg a R K₀ * (tN2 χ * f k) := by
  have hN := tN2_pos hχ hne
  have hfk := hf.pos k
  have hCg := hg.Cg_nonneg
  have h := qnorm_rate hf hg hχ.cplx.rapidDecay hχ.cplx.continuous_angFT ha k hR (hRK.trans hk)
  have hRk : R / ‖k‖ ≤ R / K₀ := div_le_div_of_nonneg_left hR hK₀ hk
  rw [show tN2 χ * f k = f k * ∫ ζ, ‖angFT (cplx χ) ζ‖ ^ 2 by rw [tN2]; ring]
  refine h.trans (le_of_eq_of_le rfl ?_)
  unfold taperErr
  rw [← tN2]
  have hτ : 0 ≤ (Cf + 1) * (tauR (angFT (cplx χ)) a (-1) * tauR (angFT (cplx χ)) a R) := by
    have := hf.one_le_Cf
    have := tauR_nonneg (angFT (cplx χ)) a (-1)
    have := tauR_nonneg (angFT (cplx χ)) a R
    positivity
  have e1 : (2 * Cg * Real.exp Cg * (R / K₀) + (Cf + 1) * (tauR (angFT (cplx χ)) a (-1) *
      tauR (angFT (cplx χ)) a R) / tN2 χ) * (f k * tN2 χ) =
      f k * (2 * Cg * Real.exp Cg * (R / K₀) * tN2 χ +
        (Cf + 1) * (tauR (angFT (cplx χ)) a (-1) * tauR (angFT (cplx χ)) a R)) := by
    field_simp
  rw [e1]
  gcongr

set_option maxHeartbeats 800000 in
/-- **`gd-lem:taperc` on sparse frequency sets** (normalised Gram and cross-Gram matrices), with `C` uniform over
the class of densities with the same `DensityRatio` constants `C_f, M_f` and `LogGrad` constant `C_g`
(`qinner_normalized_le_uniform`): `C` depends only on `χ, C_f, M_f, M`. -/
theorem taper_sparse_gram_unif {Cf Mf Cg : ℝ} (hCf : 0 < Cf)
    {χ : V → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0) {a : ℝ} (ha : Mf ≤ a) (M : ℝ) (hM : 0 ≤ M) :
    ∃ C, 0 ≤ C ∧ ∀ f : V → ℝ, DensityRatio f Cf Mf → LogGrad f Cg →
      ∀ {K : Type} [Fintype K] [DecidableEq K] (pts pts' : K → V) {R K₀ ρ ρ' : ℝ}, 0 ≤ R → 2 * R ≤ K₀ → 0 < K₀ → 0 ≤ ρ → 0 ≤ ρ' →
      (∀ i, K₀ ≤ ‖pts i‖) → (∀ i, K₀ ≤ ‖pts' i‖) →
      (∀ i, ∑ j ∈ Finset.univ.erase i, (1 + ‖pts i - pts j‖) ^ (-M) ≤ ρ) →
      (∀ i, ∑ j, (1 + ‖pts i - pts' j‖) ^ (-M) ≤ ρ') →
      (∀ i j, ‖pts i - pts' j‖ = ‖pts j - pts' i‖) →
      ‖(Matrix.of fun i j => gramN f χ (pts i) (pts j) : Matrix K K ℂ) - 1‖ ≤
          taperErr χ Cf Cg a R K₀ + C * (1 + taperErr χ Cf Cg a R K₀) * ρ ∧
        ‖(Matrix.of fun i j => gramN f χ (pts i) (pts' j) : Matrix K K ℂ)‖ ≤
          C * (1 + taperErr χ Cf Cg a R K₀) * ρ' := by
  have hne' : ∃ x, cplx χ x ≠ 0 := by
    obtain ⟨x, hx⟩ := hne; exact ⟨x, by simpa [cplx] using hx⟩
  obtain ⟨C, hC, hoff'⟩ := qinner_normalized_le_uniform hχ.cplx hne' hCf (Mf := Mf) M hM
  refine ⟨C, hC, fun f hf hg {K} _ _ pts pts' R K₀ ρ ρ' hR hRK hK₀ hρ hρ' hpts hpts' hrow hrow' hsym => ?_⟩
  have hoff := hoff' f hf
  set e := taperErr χ Cf Cg a R K₀
  set G := angFT (cplx χ)
  have hN := tN2_pos hχ hne
  have hrel := qnorm_rel_le hf hg hχ hne ha hR hRK hK₀
  have he : 0 ≤ e := by
    have := hf.one_le_Cf
    have := hg.Cg_nonneg
    have := tauR_nonneg G a (-1)
    have := tauR_nonneg G a R
    simp only [e, taperErr]
    positivity
  -- generic entry bound
  have hentry : ∀ k l : V, K₀ ≤ ‖k‖ → K₀ ≤ ‖l‖ →
      ‖gramN f χ k l‖ ≤ (1 + e) * (C * (1 + ‖k - l‖) ^ (-M)) := by
    intro k l hk hl
    have hfk := hf.pos k
    have hfl := hf.pos l
    have hqk : qnorm f G k ≤ (1 + e) * (tN2 χ * f k) := by
      have := (abs_le.mp (hrel k hk)).2; linarith
    have hql : qnorm f G l ≤ (1 + e) * (tN2 χ * f l) := by
      have := (abs_le.mp (hrel l hl)).2; linarith
    have hqk0 : 0 < qnorm f G k := by
      obtain ⟨c, hc, hlow⟩ := qnorm_ge hf hχ.cplx hne'
      exact lt_of_lt_of_le (by positivity) (hlow k)
    have hql0 : 0 < qnorm f G l := by
      obtain ⟨c, hc, hlow⟩ := qnorm_ge hf hχ.cplx hne'
      exact lt_of_lt_of_le (by positivity) (hlow l)
    have hT := hoff k l
    have hs : 0 < Real.sqrt (qnorm f G k * qnorm f G l) := Real.sqrt_pos.mpr (by positivity)
    have hw : 0 < Real.sqrt (tN2 χ * f k * (tN2 χ * f l)) := Real.sqrt_pos.mpr (by positivity)
    have hst : Real.sqrt (qnorm f G k * qnorm f G l) ≤ (1 + e) * Real.sqrt (tN2 χ * f k * (tN2 χ * f l)) := by
      rw [← Real.sqrt_sq (by linarith : (0 : ℝ) ≤ 1 + e), ← Real.sqrt_mul (by positivity)]
      refine Real.sqrt_le_sqrt ?_
      calc qnorm f G k * qnorm f G l ≤ ((1 + e) * (tN2 χ * f k)) * ((1 + e) * (tN2 χ * f l)) :=
            mul_le_mul hqk hql hql0.le (by positivity)
        _ = (1 + e) ^ 2 * (tN2 χ * f k * (tN2 χ * f l)) := by ring
    unfold gramN
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hw.le, div_le_iff₀ hw]
    rw [div_le_iff₀ hs] at hT
    have hTn : 0 ≤ C * (1 + ‖k - l‖) ^ (-M) := by positivity
    calc ‖qinner f G k l‖ ≤ C * (1 + ‖k - l‖) ^ (-M) * Real.sqrt (qnorm f G k * qnorm f G l) := hT
      _ ≤ C * (1 + ‖k - l‖) ^ (-M) * ((1 + e) * Real.sqrt (tN2 χ * f k * (tN2 χ * f l))) :=
          mul_le_mul_of_nonneg_left hst hTn
      _ = _ := by ring
  constructor
  · have h := GaussianLean.opNorm_sub_one_le_of_entries
      (Matrix.of fun i j => gramN f χ (pts i) (pts j) : Matrix K K ℂ)
      (fun i j => (1 + e) * (C * (1 + ‖pts i - pts j‖) ^ (-M))) he
      (by positivity : 0 ≤ C * (1 + e) * ρ) (fun i => ?_)
      (fun i j _ => by simpa using hentry _ _ (hpts i) (hpts j)) (fun i j => by rw [norm_sub_rev])
      (fun i => ?_)
    · exact h
    · have hk := hpts i
      have hfk := hf.pos (pts i)
      have hw : 0 < tN2 χ * f (pts i) := by positivity
      have hd : gramN f χ (pts i) (pts i) - 1 = (((qnorm f G (pts i) - tN2 χ * f (pts i)) /
          (tN2 χ * f (pts i)) : ℝ) : ℂ) := by
        unfold gramN
        rw [qinner_self, Real.sqrt_mul_self hw.le]
        push_cast
        field_simp
        rfl
      simp only [Matrix.of_apply]
      rw [hd, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hw, div_le_iff₀ hw]
      exact hrel _ hk
    · calc ∑ j ∈ Finset.univ.erase i, (1 + e) * (C * (1 + ‖pts i - pts j‖) ^ (-M))
          = C * (1 + e) * ∑ j ∈ Finset.univ.erase i, (1 + ‖pts i - pts j‖) ^ (-M) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
        _ ≤ C * (1 + e) * ρ := mul_le_mul_of_nonneg_left (hrow i) (by positivity)
  · refine GaussianLean.l2_opNorm_le_of_sym_rowsum _
      (fun i j => (1 + e) * (C * (1 + ‖pts i - pts' j‖) ^ (-M))) (by positivity)
      (fun i j => by simpa using hentry _ _ (hpts i) (hpts' j)) (fun i j => by rw [hsym]) (fun i => ?_)
    calc ∑ j, (1 + e) * (C * (1 + ‖pts i - pts' j‖) ^ (-M))
        = C * (1 + e) * ∑ j, (1 + ‖pts i - pts' j‖) ^ (-M) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      _ ≤ C * (1 + e) * ρ' := mul_le_mul_of_nonneg_left (hrow' i) (by positivity)

/-- `taper_sparse_gram_unif` for one density. -/
theorem taper_sparse_gram {f : V → ℝ} {Cf Mf Cg : ℝ} (hf : DensityRatio f Cf Mf) (hg : LogGrad f Cg)
    {χ : V → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0) {a : ℝ} (ha : Mf ≤ a) (M : ℝ) (hM : 0 ≤ M) :
    ∃ C, 0 ≤ C ∧ ∀ {K : Type} [Fintype K] [DecidableEq K] (pts pts' : K → V) {R K₀ ρ ρ' : ℝ}, 0 ≤ R → 2 * R ≤ K₀ → 0 < K₀ → 0 ≤ ρ → 0 ≤ ρ' →
      (∀ i, K₀ ≤ ‖pts i‖) → (∀ i, K₀ ≤ ‖pts' i‖) →
      (∀ i, ∑ j ∈ Finset.univ.erase i, (1 + ‖pts i - pts j‖) ^ (-M) ≤ ρ) →
      (∀ i, ∑ j, (1 + ‖pts i - pts' j‖) ^ (-M) ≤ ρ') →
      (∀ i j, ‖pts i - pts' j‖ = ‖pts j - pts' i‖) →
      ‖(Matrix.of fun i j => gramN f χ (pts i) (pts j) : Matrix K K ℂ) - 1‖ ≤
          taperErr χ Cf Cg a R K₀ + C * (1 + taperErr χ Cf Cg a R K₀) * ρ ∧
        ‖(Matrix.of fun i j => gramN f χ (pts i) (pts' j) : Matrix K K ℂ)‖ ≤
          C * (1 + taperErr χ Cf Cg a R K₀) * ρ' := by
  obtain ⟨C, hC, h⟩ := taper_sparse_gram_unif (Cg := Cg) (lt_of_lt_of_le one_pos hf.one_le_Cf) hχ hne ha M hM
  exact ⟨C, hC, h f hf hg⟩

end GaussianLean.Taper
