import MLEJets.FarBlockRowsFreq
import MLEJets.NlSparseNoise

/-!
# `lem:nlsparse`(a), noise matrix for the rows of (FR2): `‖Δ(D)W_SW_SᵀΔ(D)‖ ≤ ν`

Paper: `supp/tool_far.tex`, `lem:nlsparse`(a) (the noise matrices `N`, `N'` of the statistic
`X_k = ∑_j \bar a_j(k) Y(t_j)`, with `(W4)` `∑_j |a_j(g)|² ≤ κ‖g‖₂²`). General (any design, any LPR weights).

* `lprSub`, `lprLin`, **`lprExt`**: the coefficient map `g ↦ (a_j(g))_j = (∫ u_j g)_j` is linear on the functions for
  which all `u_j g` are integrable; `lprExt` is a linear extension to all functions (`LinearMap.exists_extend`), so
  `nlsparse_noise` (stated for an abstract linear map `A`) applies with `A = lprExt u`.
* `mem_lprSub`: `L²` functions supported in a finite-measure subset of `K₁` lie in that subspace ((W1)-(W2)).
* `realCov_ofReal_mul`: `realCov(cC, cP) = c realCov(C, P)` for real `c`.
* **`nlsparse_noise_rows`**: for the rows `w_m = \bar a(ν m)` on `S ≃ S'` (`lat L (e m) = ν m`) and nominal values
  `D(m) = ½N₂(χ)g(ν m)`, `‖Δ(D)W_SW_SᵀΔ(D)‖ ≤ 2L^dB²κ/(f_min N₂(χ))` (the (ii) input `h2` of `affFR2_of_parts`).
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace GaussianLean

open MeasureTheory Matrix Complex GaussianLean.WeightedL2 GaussianLean.Taper
open scoped InnerProductSpace ComplexConjugate Matrix.Norms.L2Operator

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

section Lin

/-- The functions `g` with all `u_j g` integrable (a `ℂ`-submodule). -/
def lprSub {N : ℕ} (u : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) : Submodule ℂ (EuclideanSpace ℝ (Fin d) → ℂ) where
  carrier := {g | ∀ j, Integrable (fun x => (u j x : ℂ) * g x)}
  add_mem' := fun {g h} hg hh j => by
    refine ((hg j).add (hh j)).congr (Filter.Eventually.of_forall fun x => ?_)
    simp [mul_add]
  zero_mem' := fun j => by simp
  smul_mem' := fun c g hg j => by
    have := (hg j).const_mul c
    refine this.congr (Filter.Eventually.of_forall fun x => ?_)
    simp only [Pi.smul_apply, smul_eq_mul]
    ring

/-- The coefficient map `g ↦ (a_j(g))_j` on `lprSub u`. -/
def lprLin {N : ℕ} (u : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) : lprSub u →ₗ[ℂ] EuclideanSpace ℂ (Fin N) where
  toFun g := WithLp.toLp 2 (fun j => lprCoef u (g : E → ℂ) j)
  map_add' g h := by
    ext j
    simp only [Submodule.coe_add, PiLp.add_apply, lprCoef, Pi.add_apply, mul_add]
    exact integral_add (g.2 j) (h.2 j)
  map_smul' c g := by
    ext j
    simp only [Submodule.coe_smul, PiLp.smul_apply, lprCoef, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [← integral_const_mul]
    congr 1
    funext x
    ring

/-- A linear extension of the coefficient map to all functions. -/
def lprExt {N : ℕ} (u : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) :
    (EuclideanSpace ℝ (Fin d) → ℂ) →ₗ[ℂ] EuclideanSpace ℂ (Fin N) :=
  Classical.choose (LinearMap.exists_extend (lprLin u))

theorem lprExt_apply {N : ℕ} (u : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) {g : E → ℂ} (hg : g ∈ lprSub u) (j : Fin N) : lprExt u g j = lprCoef u g j := by
  have h := Classical.choose_spec (LinearMap.exists_extend (lprLin u))
  have := congrArg (fun F : lprSub u →ₗ[ℂ] EuclideanSpace ℂ (Fin N) => F ⟨g, hg⟩ j) h
  simpa [lprExt, lprLin] using this

/-- `L²` functions supported in a finite-measure measurable `T ⊆ K₁` are in `lprSub u` ((W1), (W2)). -/
theorem mem_lprSub {N : ℕ} (u : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) {K₁ : Set E} {CW : ℝ} (hu : ∀ j, Measurable (u j)) (hsum : ∀ x ∈ K₁, ∑ j, |u j x| ≤ CW)
    {T : Set E} (hT : MeasurableSet T) (hTf : volume T ≠ ⊤) (hTK : T ⊆ K₁) {g : E → ℂ} (hg : MemLp g 2)
    (hgs : Function.support g ⊆ T) : g ∈ lprSub u := by
  have hgi : Integrable g := by
    rw [← integrableOn_iff_integrable_of_support_subset hgs]
    haveI : IsFiniteMeasure (volume.restrict T) := ⟨by
      rw [Measure.restrict_apply_univ]; exact hTf.lt_top⟩
    exact (hg.restrict T).integrable one_le_two
  intro j
  refine Integrable.mono' (hgi.norm.const_mul CW)
    (((Complex.measurable_ofReal.comp (hu j)).aestronglyMeasurable).mul hgi.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x => ?_)
  by_cases hx : g x = 0
  · simp [hx]
  · have hxK : x ∈ K₁ := hTK (hgs hx)
    have hj : |u j x| ≤ CW :=
      (Finset.single_le_sum (f := fun j => |u j x|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)).trans
        (hsum x hxK)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hj (norm_nonneg _)

end Lin

/-- `realCov(cC, cP) = c realCov(C, P)` for real `c`. -/
theorem realCov_ofReal_mul {K : Type*} (c : ℝ) (C P : Matrix K K ℂ) :
    realCov (Matrix.of fun k l => (c : ℂ) * C k l) (Matrix.of fun k l => (c : ℂ) * P k l) = c • realCov C P := by
  ext (i | i) (j | j) <;>
    simp [realCov, Complex.re_ofReal_mul, Complex.im_ofReal_mul] <;> ring

set_option maxHeartbeats 800000 in
/-- **`lem:nlsparse`(a), the noise matrix of the (FR2) rows**: rows `w_m = \bar a(ν m)` on `S`, labels matched with
`S' ⊆ ℤ^d` by `e` (`lat L (e m) = ν m`), nominal values `D(m) = ½N₂(χ)g(ν m)`, `g ≥ f_min > 0` on `lat L S'`:
`‖Δ(D)W_SW_SᵀΔ(D)‖ ≤ 2L^dB²κ/(f_min N₂(χ))`. -/
theorem nlsparse_noise_rows {χ : E → ℝ} (hc : Continuous χ) (hcs : HasCompactSupport χ) {B : ℝ}
    (hB : ∀ x, |χ x| ≤ B) (a0 : Fin d → ℝ) {L : ℝ} (hL : 0 < L) (hQ : Function.support χ ⊆ cube a0 L)
    {Nn : ℕ} {t : Fin Nn → E} {u : Fin Nn → E → ℝ} {K₁ : Set E} {h CW κ : ℝ} {m : ℕ}
    (hW : IsLPRWeights t u K₁ h CW κ m) (hχK : ∀ x, x ∉ K₁ → χ x = 0)
    {κ' : Type*} [DecidableEq κ'] (ν : κ' → E) (g : E → ℝ) (hg0 : ∀ ω, 0 ≤ g ω)
    (S : Finset κ') (S' : Finset (Fin d → ℤ)) (e : S ≃ S') (he : ∀ m : S, lat L ((e m : S') : Fin d → ℤ) = ν m)
    (htN : 0 < tN2 χ) {fmin : ℝ} (hfmin : 0 < fmin) (hfm : ∀ k ∈ S', fmin ≤ g (lat L k)) :
    ‖nrmDiag (nomOn (fun m => tN2 χ / 2 * g (ν m)) S) *
        (rowsOn (fun m => nlRows χ u (ν m)) S * (rowsOn (fun m => nlRows χ u (ν m)) S)ᵀ) *
        nrmDiag (nomOn (fun m => tN2 χ / 2 * g (ν m)) S)‖ ≤ 2 * (L ^ d * B ^ 2 * κ / fmin) / tN2 χ := by
  set A := lprExt u with hAdef
  have hsuppK : Function.support χ ⊆ K₁ := fun x hx => by
    by_contra h'; exact hx (hχK x h')
  have hTm : MeasurableSet (Function.support χ) := hc.isOpen_support.measurableSet
  have hTf : volume (Function.support χ) ≠ ⊤ :=
    (measure_mono (subset_tsupport χ)).trans_lt hcs.isCompact.measure_lt_top |>.ne
  have hmem : ∀ g' : E → ℂ, MemLp g' 2 → Function.support g' ⊆ Function.support χ → g' ∈ lprSub u :=
    fun g' hg' hs => mem_lprSub u hW.measurable hW.sum_abs_le hTm hTf hsuppK hg' hs
  have hW4 : ∀ g' : E → ℂ, MemLp g' 2 → Function.support g' ⊆ Function.support χ →
      ‖A g'‖ ^ 2 ≤ κ * ∫ x, ‖g' x‖ ^ 2 := by
    intro g' hg' hs
    rw [EuclideanSpace.norm_sq_eq]
    have e1 : ∀ j, ‖A g' j‖ = ‖lprCoef u g' j‖ := fun j => by rw [hAdef, lprExt_apply u (hmem g' hg' hs)]
    simp only [e1]
    exact hW.bessel g' hg' fun x hx => by
      by_contra h'
      exact hx (hsuppK (hs h'))
  have hgk : ∀ k : E, (fun x => (χ x : ℂ) * emi k x) ∈ lprSub u := by
    intro k
    refine hmem _ ?_ ?_
    · have hcont : Continuous fun x => (χ x : ℂ) * emi k x :=
        (Complex.continuous_ofReal.comp hc).mul (continuous_emi k)
      have hcs' : HasCompactSupport fun x => (χ x : ℂ) * emi k x :=
        (hcs.comp_left Complex.ofReal_zero).mul_right
      exact hcont.memLp_of_hasCompactSupport hcs'
    · intro x hx
      by_contra h'
      apply hx
      have : χ x = 0 := by simpa using h'
      simp [this]
  have hmod : ∀ k : E, modul k (cplx χ) = fun x => (χ x : ℂ) * emi k x := by
    intro k; funext x; simp [modul, cplx, emi, neg_mul, mul_comm]
  have hAk : ∀ k : E, ∀ j, A (fun x => (χ x : ℂ) * emi k x) j = lprCoef u (modul k (cplx χ)) j := by
    intro k j; rw [hAdef, lprExt_apply u (hgk k), hmod]
  obtain ⟨-, -, h3⟩ := nlsparse_noise a0 hL A hW.kappa_nonneg hW4 hc hB hQ subset_rfl S' g hfmin hfm
  set N' : Matrix S' S' ℂ := Matrix.of fun k l : S' =>
    ⟪((1 / Real.sqrt (g (lat L k)) : ℝ) : ℂ) • A (fun x => (χ x : ℂ) * emi (lat L k) x),
      ((1 / Real.sqrt (g (lat L l)) : ℝ) : ℂ) • A (fun x => (χ x : ℂ) * emi (lat L l) x)⟫_ℂ
  set P' : Matrix S' S' ℂ := Matrix.of fun k l : S' =>
    ⟪((1 / Real.sqrt (g (lat L k)) : ℝ) : ℂ) • A (fun x => (χ x : ℂ) * emi (lat L k) x),
      ((1 / Real.sqrt (g (lat L l)) : ℝ) : ℂ) • A (fun x => (χ x : ℂ) * emi (lat L (-((l : S') : Fin d → ℤ))) x)⟫_ℂ
  change ‖realCov N' P'‖ ≤ _ at h3
  -- the Gram matrix of the rows
  set W : κ' → Fin Nn → ℂ := fun m => nlRows χ u (ν m)
  have hrow : rowsOn W S * (rowsOn W S)ᵀ = (1 / 2 : ℝ) •
      realCov (Matrix.of fun k l : S => ∑ i, W k i * conj (W l i))
        (Matrix.of fun k l : S => ∑ i, W k i * W l i) := by
    have := mul_mul_transpose_realRows (fun k : S => W k) (1 : Matrix (Fin Nn) (Fin Nn) ℝ)
    rw [Matrix.mul_one] at this
    rw [rowsOn, this]
    congr 2 <;> ext k l <;> simp [Matrix.one_apply, apply_ite]
  have hsc : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
      (((Real.sqrt (2 * (tN2 χ / 2 * x) * (2 * (tN2 χ / 2 * y)))) : ℝ) : ℂ)⁻¹ =
        ((tN2 χ)⁻¹ : ℝ) * (((1 / Real.sqrt x : ℝ) : ℂ) * ((1 / Real.sqrt y : ℝ) : ℂ)) := by
    intro x y hx hy
    have e2 : 2 * (tN2 χ / 2 * x) * (2 * (tN2 χ / 2 * y)) = tN2 χ ^ 2 * (x * y) := by ring
    rw [e2, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq htN.le, Real.sqrt_mul hx]
    push_cast
    rw [mul_inv, mul_inv, one_div, one_div]
  have hC : (Matrix.of fun k l : S => (∑ i, W k i * conj (W l i)) /
      ((Real.sqrt (2 * (tN2 χ / 2 * g (ν k)) * (2 * (tN2 χ / 2 * g (ν l)))) : ℝ) : ℂ)) =
      Matrix.of fun k l => (((tN2 χ)⁻¹ : ℝ) : ℂ) * N'.submatrix e e k l := by
    ext k l
    rw [Matrix.of_apply, Matrix.of_apply, div_eq_mul_inv, hsc _ _ (hg0 _) (hg0 _)]
    simp only [Matrix.submatrix_apply, N', Matrix.of_apply, he]
    rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, PiLp.inner_apply]
    simp only [hAk, W, nlRows, Complex.conj_conj, RCLike.inner_apply]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [starRingEnd_apply]
    ring
  have hP : (Matrix.of fun k l : S => (∑ i, W k i * W l i) /
      ((Real.sqrt (2 * (tN2 χ / 2 * g (ν k)) * (2 * (tN2 χ / 2 * g (ν l)))) : ℝ) : ℂ)) =
      Matrix.of fun k l => (((tN2 χ)⁻¹ : ℝ) : ℂ) * P'.submatrix e e k l := by
    ext k l
    rw [Matrix.of_apply, Matrix.of_apply, div_eq_mul_inv, hsc _ _ (hg0 _) (hg0 _)]
    simp only [Matrix.submatrix_apply, P', Matrix.of_apply, he]
    rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, PiLp.inner_apply, lat_neg, he]
    simp only [hAk, W, nlRows, Complex.conj_conj, RCLike.inner_apply, lprCoef_modul_neg]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [starRingEnd_apply]
    ring
  have hnorm := realCov_normalize (Matrix.of fun k l : S => ∑ i, W k i * conj (W l i))
    (Matrix.of fun k l : S => ∑ i, W k i * W l i) (D := fun k : S => 2 * (tN2 χ / 2 * g (ν k)))
    (fun k => by have := hg0 (ν k); have := htN.le; positivity)
  simp only [Matrix.of_apply] at hnorm
  have hdiag : nrmDiag (nomOn (fun k => 2 * (tN2 χ / 2 * g (ν k))) S) =
      diagonal (Sum.elim (fun k : S => (Real.sqrt (2 * (tN2 χ / 2 * g (ν k))))⁻¹)
        (fun k : S => (Real.sqrt (2 * (tN2 χ / 2 * g (ν k))))⁻¹)) := by
    unfold nrmDiag
    congr 1
    funext p; cases p <;> rfl
  have key : nrmDiag (nomOn (fun m => tN2 χ / 2 * g (ν m)) S) * (rowsOn W S * (rowsOn W S)ᵀ) *
      nrmDiag (nomOn (fun m => tN2 χ / 2 * g (ν m)) S) =
      (tN2 χ)⁻¹ • (realCov N' P').submatrix (Sum.map e e) (Sum.map e e) := by
    rw [hrow, nrmDiag_half, nomOn_two, hdiag, ← hnorm, hC, hP, realCov_ofReal_mul, realCov_submatrix]
  change ‖nrmDiag (nomOn (fun m => tN2 χ / 2 * g (ν m)) S) * (rowsOn W S * (rowsOn W S)ᵀ) *
      nrmDiag (nomOn (fun m => tN2 χ / 2 * g (ν m)) S)‖ ≤ _
  rw [key, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr htN)]
  have hre := l2_opNorm_reindex (Equiv.sumCongr e e).symm (realCov N' P')
  rw [reindex_apply, Equiv.symm_symm] at hre
  rw [show (Sum.map e e : S ⊕ S → S' ⊕ S') = ⇑(Equiv.sumCongr e e) from rfl, hre, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left h3 (inv_nonneg.mpr htN.le)

end GaussianLean

namespace GaussianLean

open MeasureTheory Matrix Complex GaussianLean.WeightedL2 GaussianLean.Taper
open scoped InnerProductSpace ComplexConjugate Matrix.Norms.L2Operator

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **The noise matrix of the (FR2) rows on the band `𝒦 = bandIdx d (2πR/L) K H` of (FR3)**: rows
`w_m = \bar a(s m)`, `s = 2πR/L`, nominal values `½N₂(χ)g(sm)`, `g ≥ c₀(1+|ω|)^{-2β}`:
`‖Δ(D)W_SW_SᵀΔ(D)‖ ≤ 2L^dB²κ/(c₀(1+K)^{-2β}N₂(χ))` for every `S ⊆ 𝒦` (`h2` of `affFR2_of_parts`). -/
theorem nlsparse_noise_rows_band {χ : E → ℝ} (hc : Continuous χ) (hcs : HasCompactSupport χ) {B : ℝ}
    (hB : ∀ x, |χ x| ≤ B) (a0 : Fin d → ℝ) {L : ℝ} (hL : 0 < L) (hQ : Function.support χ ⊆ cube a0 L)
    {Nn : ℕ} {t : Fin Nn → E} {u : Fin Nn → E → ℝ} {K₁ : Set E} {h CW κ : ℝ} {m : ℕ}
    (hW : IsLPRWeights t u K₁ h CW κ m) (hχK : ∀ x, x ∉ K₁ → χ x = 0) (htN : 0 < tN2 χ)
    (g : E → ℝ) (hg0 : ∀ ω, 0 ≤ g ω) {c₀ β K : ℝ} (hc₀ : 0 < c₀) (hβ : 0 ≤ β) (hK : 0 ≤ K)
    (hlow : ∀ ω, c₀ * (1 + ‖ω‖) ^ (-(2 * β)) ≤ g ω) (R : ℕ) (hR : 0 < R) (H : Set E) (v : E)
    (hH : HalfSpaceLike H v) (S : Finset (Fin d → ℤ)) (hS : S ⊆ bandIdx d (2 * Real.pi * R / L) K H) :
    ‖nrmDiag (nomOn (fun k => tN2 χ / 2 * g (lcPt d (2 * Real.pi * R / L) k)) S) *
        (rowsOn (fun k => nlRows χ u (lcPt d (2 * Real.pi * R / L) k)) S *
          (rowsOn (fun k => nlRows χ u (lcPt d (2 * Real.pi * R / L) k)) S)ᵀ) *
        nrmDiag (nomOn (fun k => tN2 χ / 2 * g (lcPt d (2 * Real.pi * R / L) k)) S)‖ ≤
      2 * (L ^ d * B ^ 2 * κ / (c₀ * (1 + K) ^ (-(2 * β)))) / tN2 χ := by
  obtain ⟨hS1, -, -, -, he⟩ := band_nlsparse_set hL hR hH hS
  have hfmin : 0 < c₀ * (1 + K) ^ (-(2 * β)) := by
    have : 0 < 1 + K := by linarith
    positivity
  refine nlsparse_noise_rows hc hcs hB a0 hL hQ hW hχK (fun k => lcPt d (2 * Real.pi * R / L) k) g hg0 S
    (S.map (smulEmb R hR)) (Finset.equivMap (smulEmb R hR) S) he htN hfmin (fun k hk => ?_)
  refine le_trans ?_ (hlow _)
  refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by positivity) ?_ ?_) hc₀.le
  · linarith [hS1 k hk]
  · linarith

end GaussianLean

namespace GaussianLean.Taper

variable {d : ℕ}

/-- **A taper for `lem:nlsparse`(a) in a ball**: for `c ∈ ℝ^d`, `r > 0` there is a taper `χ ≠ 0`, `|χ| ≤ 1`,
vanishing outside `B̄(c,r)` and supported in the cube `∏[cᵢ - r, cᵢ + r]` (side `2r`). -/
theorem exists_taper_ball_cube (c : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) :
    ∃ χ : EuclideanSpace ℝ (Fin d) → ℝ, IsTaper χ ∧ (∃ x, χ x ≠ 0) ∧ (∀ x, |χ x| ≤ 1) ∧
      Function.support χ ⊆ cube (fun i => c i - r) (2 * r) ∧
      ∀ x, x ∉ Metric.closedBall c r → χ x = 0 := by
  obtain ⟨χ, hχ, hts, h01, hc1, -⟩ := exists_taper c hr
  have hsb : Function.support χ ⊆ Metric.ball c r := (subset_tsupport χ).trans hts
  refine ⟨χ, hχ, ⟨c, by rw [hc1]; norm_num⟩, fun x => by rw [abs_of_nonneg (h01 x).1]; exact (h01 x).2,
    fun x hx i => ?_, fun x hx => ?_⟩
  · have hxb := hsb hx
    rw [Metric.mem_ball] at hxb
    have hi : dist (x i) (c i) ≤ dist x c := PiLp.dist_apply_le x c i
    rw [Real.dist_eq] at hi
    have := abs_le.1 (hi.trans hxb.le)
    constructor <;> linarith
  · by_contra h'
    exact hx (Metric.ball_subset_closedBall (hsb h'))

end GaussianLean.Taper
