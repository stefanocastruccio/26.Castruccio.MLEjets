import MLEJets.Bridge.NlSparseClass_56c
import MLEJets.Bridge.NlBetaFarFR2Loose_55f
import MLEJets.Bridge.NlDesign_55f

/-!
# The sparse statistic of `lem:nlsparse` and (FR2) for given weights

With weights `u` (W1)-(W4) on a sub-design `t`, `s = 2πR/L_χ`, and a finite set `S` of labels `m` of points `k = sm`:

* `statX χ Lχ R S u`: the real rows `(Re a_t(g_k), Im a_t(g_k))`, `g_k = χe^{-i⟨k,·⟩}`, i.e. `𝐗 = statX · Y`;
* `kap χ = ½(2π)^d‖χ‖₂²`; `Dnom χ Lχ R S g`: the diagonal `κg(k)`, repeated for `Re`, `Im`;
* `normX χ Lχ R S u g M = D_g^{-1/2}(statX · M · statXᵀ)D_g^{-1/2}` (`normA`: the same for `conj X_k`, equal norms): with `M = Σ[g]` this is `D_g^{-1/2}A[g]D_g^{-1/2}`,
  with `M = I` it is `D_g^{-1/2}A^εD_g^{-1/2}`.

`nlsparse_a_weights_56c`, `nlsparse_b_weights_56c`: the bounds of (FR2) uniformly over `𝒢` and over all weights with given
constants. No bound `|χ| ≤ 1` is assumed (the normalised rows do not change when `χ` is multiplied by a constant).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

open Real MeasureTheory Matrix GaussianLean GaussianLean.Taper Metric Filter Topology
open scoped Matrix.Norms.L2Operator

namespace MLEJets.Far56c

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- `κ = ½(2π)^d‖χ‖₂²`. -/
def kap (χ : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ := (2 * π) ^ d * (∫ x, χ x ^ 2) / 2

lemma tN2_eq_kap {χ : EuclideanSpace ℝ (Fin d) → ℝ} (hχ : IsTaper χ) : tN2 χ / 2 = kap χ := by
  unfold kap tN2
  rw [integral_norm_sq_angFT hχ.cplx, finrank_euclideanSpace, Fintype.card_fin]
  congr 2
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp [cplx, Complex.norm_real, sq_abs]

/-- The rows `(Re, Im)` of `conj X_k`, `k ∈ S` (library form `nlRows`; see `statX` for the paper's rows). -/
def statRows {n : ℕ} (χ : EuclideanSpace ℝ (Fin d) → ℝ) (Lχ : ℝ) (R : ℕ) (S : Finset (Fin d → ℤ))
    (u : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) : Matrix (S ⊕ S) (Fin n) ℝ :=
  rowsOn (fun k => nlRows χ u (lcPt d (2 * π * R / Lχ) k)) S

/-- The nominal variances `κg(k)`. -/
def Dnom (χ : EuclideanSpace ℝ (Fin d) → ℝ) (Lχ : ℝ) (R : ℕ) (S : Finset (Fin d → ℤ))
    (g : EuclideanSpace ℝ (Fin d) → ℝ) : S ⊕ S → ℝ :=
  nomOn (fun k => kap χ * g (lcPt d (2 * π * R / Lχ) k)) S

/-- `D_g^{-1/2}(W M Wᵀ)D_g^{-1/2}`. -/
def normA {n : ℕ} (χ : EuclideanSpace ℝ (Fin d) → ℝ) (Lχ : ℝ) (R : ℕ) (S : Finset (Fin d → ℤ))
    (u : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (g : EuclideanSpace ℝ (Fin d) → ℝ) (M : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (S ⊕ S) (S ⊕ S) ℝ :=
  nrmDiag (Dnom χ Lχ R S g) * (statRows χ Lχ R S u * M * (statRows χ Lχ R S u)ᵀ) * nrmDiag (Dnom χ Lχ R S g)

/-- **The rows of the paper's statistic** `𝐗 = (U_k,V_k)_{k ∈ S}`, `X_k = U_k + iV_k = ∑_t a_t(g_k)Y(t)`,
`a_t(g) = ∫u_tg` (`lprCoef`), `g_k = χe^{-i⟨k,·⟩}` (`modul k χ`). -/
def statX {n : ℕ} (χ : EuclideanSpace ℝ (Fin d) → ℝ) (Lχ : ℝ) (R : ℕ) (S : Finset (Fin d → ℤ))
    (u : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) : Matrix (S ⊕ S) (Fin n) ℝ :=
  Matrix.of (Sum.elim (fun k t => (lprCoef u (modul (lcPt d (2 * π * R / Lχ) k) (cplx χ)) t).re)
    (fun k t => (lprCoef u (modul (lcPt d (2 * π * R / Lχ) k) (cplx χ)) t).im))

/-- `D_g^{-1/2}(X-rows · M · X-rowsᵀ)D_g^{-1/2}`: `D_g^{-1/2}A[g]D_g^{-1/2}` for `M = Σ[g]`, `D_g^{-1/2}A^εD_g^{-1/2}` for
`M = I`. -/
def normX {n : ℕ} (χ : EuclideanSpace ℝ (Fin d) → ℝ) (Lχ : ℝ) (R : ℕ) (S : Finset (Fin d → ℤ))
    (u : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (g : EuclideanSpace ℝ (Fin d) → ℝ) (M : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (S ⊕ S) (S ⊕ S) ℝ :=
  nrmDiag (Dnom χ Lχ R S g) * (statX χ Lχ R S u * M * (statX χ Lχ R S u)ᵀ) * nrmDiag (Dnom χ Lχ R S g)

/-- The sign change `V_k ↦ -V_k` (`statRows` are the rows of `conj X_k`). -/
def sgnJ (S : Finset (Fin d → ℤ)) : Matrix (S ⊕ S) (S ⊕ S) ℝ := diagonal (Sum.elim (fun _ => 1) (fun _ => -1))

lemma sgnJ_mul_self (S : Finset (Fin d → ℤ)) : sgnJ S * sgnJ S = 1 := by
  unfold sgnJ; rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1
  funext i; rcases i with k | k <;> simp

lemma sgnJ_norm_le (S : Finset (Fin d → ℤ)) : ‖sgnJ S‖ ≤ 1 := by
  unfold sgnJ
  rw [Matrix.l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
  rcases i with k | k <;> simp

lemma statX_eq {n : ℕ} (χ : EuclideanSpace ℝ (Fin d) → ℝ) (Lχ : ℝ) (R : ℕ) (S : Finset (Fin d → ℤ))
    (u : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) : statX χ Lχ R S u = sgnJ S * statRows χ Lχ R S u := by
  ext i j
  rw [sgnJ, diagonal_mul]
  rcases i with k | k <;> simp [statX, statRows, rowsOn, realRows, nlRows]

lemma normX_eq {n : ℕ} (χ : EuclideanSpace ℝ (Fin d) → ℝ) (Lχ : ℝ) (R : ℕ) (S : Finset (Fin d → ℤ))
    (u : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (g : EuclideanSpace ℝ (Fin d) → ℝ) (M : Matrix (Fin n) (Fin n) ℝ) :
    normX χ Lχ R S u g M = sgnJ S * normA χ Lχ R S u g M * sgnJ S := by
  have hT : (sgnJ S)ᵀ = sgnJ S := diagonal_transpose _
  have hc : nrmDiag (Dnom χ Lχ R S g) * sgnJ S = sgnJ S * nrmDiag (Dnom χ Lχ R S g) := by
    unfold nrmDiag sgnJ; rw [diagonal_mul_diagonal, diagonal_mul_diagonal]; congr 1; funext i; ring
  unfold normX normA
  rw [statX_eq, transpose_mul, hT]
  calc _ = (nrmDiag (Dnom χ Lχ R S g) * sgnJ S) * (statRows χ Lχ R S u * M * (statRows χ Lχ R S u)ᵀ) *
        (sgnJ S * nrmDiag (Dnom χ Lχ R S g)) := by simp only [Matrix.mul_assoc]
    _ = (sgnJ S * nrmDiag (Dnom χ Lχ R S g)) * (statRows χ Lχ R S u * M * (statRows χ Lχ R S u)ᵀ) *
        (nrmDiag (Dnom χ Lχ R S g) * sgnJ S) := congr (congrArg _ (congrFun (congrArg _ hc) _)) hc.symm
    _ = _ := by simp only [Matrix.mul_assoc]

lemma norm_sgnJ_conj_le (S : Finset (Fin d → ℤ)) (X : Matrix (S ⊕ S) (S ⊕ S) ℝ) : ‖sgnJ S * X * sgnJ S‖ ≤ ‖X‖ := by
  have h := sgnJ_norm_le S
  calc _ ≤ ‖sgnJ S * X‖ * ‖sgnJ S‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ (‖sgnJ S‖ * ‖X‖) * ‖sgnJ S‖ := mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
    _ ≤ (1 * ‖X‖) * 1 := by gcongr
    _ = _ := by ring

lemma norm_normX_sub_one_le {n : ℕ} (χ : EuclideanSpace ℝ (Fin d) → ℝ) (Lχ : ℝ) (R : ℕ) (S : Finset (Fin d → ℤ))
    (u : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (g : EuclideanSpace ℝ (Fin d) → ℝ) (M : Matrix (Fin n) (Fin n) ℝ) :
    ‖normX χ Lχ R S u g M - 1‖ ≤ ‖normA χ Lχ R S u g M - 1‖ := by
  have : normX χ Lχ R S u g M - 1 = sgnJ S * (normA χ Lχ R S u g M - 1) * sgnJ S := by
    rw [normX_eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, sgnJ_mul_self]
  rw [this]; exact norm_sgnJ_conj_le S _

lemma norm_normX_le {n : ℕ} (χ : EuclideanSpace ℝ (Fin d) → ℝ) (Lχ : ℝ) (R : ℕ) (S : Finset (Fin d → ℤ))
    (u : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (g : EuclideanSpace ℝ (Fin d) → ℝ) (M : Matrix (Fin n) (Fin n) ℝ) :
    ‖normX χ Lχ R S u g M‖ ≤ ‖normA χ Lχ R S u g M‖ := by
  rw [normX_eq]; exact norm_sgnJ_conj_le S _

/-- The normalised rows `D_g^{-1/2}W`. -/
def Mrows {n : ℕ} (χ : EuclideanSpace ℝ (Fin d) → ℝ) (Lχ : ℝ) (R : ℕ) (S : Finset (Fin d → ℤ))
    (u : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (g : EuclideanSpace ℝ (Fin d) → ℝ) : Matrix (S ⊕ S) (Fin n) ℝ :=
  nrmDiag (Dnom χ Lχ R S g) * statRows χ Lχ R S u

lemma normA_eq {n : ℕ} (χ : EuclideanSpace ℝ (Fin d) → ℝ) (Lχ : ℝ) (R : ℕ) (S : Finset (Fin d → ℤ))
    (u : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (g : EuclideanSpace ℝ (Fin d) → ℝ) (M : Matrix (Fin n) (Fin n) ℝ) :
    normA χ Lχ R S u g M = Mrows χ Lχ R S u g * M * (Mrows χ Lχ R S u g)ᵀ := by
  have : (nrmDiag (Dnom χ Lχ R S g))ᵀ = nrmDiag (Dnom χ Lχ R S g) := diagonal_transpose _
  unfold normA Mrows
  rw [transpose_mul, this]
  simp only [Matrix.mul_assoc]

/-- The normalised rows depend on `g` only through its values at the points of `S`. -/
lemma Mrows_congr {n : ℕ} (χ : EuclideanSpace ℝ (Fin d) → ℝ) (Lχ : ℝ) (R : ℕ) (S : Finset (Fin d → ℤ))
    (u : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) {g g' : EuclideanSpace ℝ (Fin d) → ℝ}
    (h : ∀ k ∈ S, g (lcPt d (2 * π * R / Lχ) k) = g' (lcPt d (2 * π * R / Lχ) k)) :
    Mrows χ Lχ R S u g = Mrows χ Lχ R S u g' := by
  have : Dnom χ Lχ R S g = Dnom χ Lχ R S g' := by
    funext i
    rcases i with k | k <;> simp only [Dnom, nomOn, Sum.elim_inl, Sum.elim_inr] <;> rw [h _ k.2]
  unfold Mrows; rw [this]

/-- The normalised rows do not change when `χ` is multiplied by `B > 0`. -/
lemma Mrows_scale {n : ℕ} (χ : EuclideanSpace ℝ (Fin d) → ℝ) (Lχ : ℝ) (R : ℕ) (S : Finset (Fin d → ℤ))
    (u : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (g : EuclideanSpace ℝ (Fin d) → ℝ) {B : ℝ} (hB : 0 < B) :
    Mrows (fun x => B * χ x) Lχ R S u g = Mrows χ Lχ R S u g := by
  have hk : kap (fun x => B * χ x) = B ^ 2 * kap χ := by
    unfold kap
    rw [show (fun x => (B * χ x) ^ 2) = fun x => B ^ 2 * χ x ^ 2 from funext fun x => by ring, integral_const_mul]; ring
  have hr : ∀ k j, nlRows (fun x => B * χ x) u k j = (B : ℂ) * nlRows χ u k j := by
    intro k j
    have : lprCoef u (modul k (cplx fun x => B * χ x)) j = (B : ℂ) * lprCoef u (modul k (cplx χ)) j := by
      unfold lprCoef
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [modul, cplx]; push_cast; ring
    unfold nlRows; rw [this, map_mul, Complex.conj_ofReal]
  have hs : ∀ y : ℝ, (Real.sqrt (B ^ 2 * y))⁻¹ * B = (Real.sqrt y)⁻¹ := by
    intro y
    rw [Real.sqrt_mul (sq_nonneg B), Real.sqrt_sq hB.le, mul_inv]
    field_simp
  ext i j
  simp only [Mrows, nrmDiag, diagonal_mul]
  have hD : Dnom (fun x => B * χ x) Lχ R S g i = B ^ 2 * Dnom χ Lχ R S g i := by
    rcases i with k | k <;> simp only [Dnom, nomOn, Sum.elim_inl, Sum.elim_inr] <;> rw [hk] <;> ring
  have hW : statRows (fun x => B * χ x) Lχ R S u i j = B * statRows χ Lχ R S u i j := by
    rcases i with k | k <;> simp only [statRows, rowsOn, realRows, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, hr] <;>
      simp
  rw [hD, hW, ← hs (Dnom χ Lχ R S g i)]; ring

/-- **(FR2) for `𝒢` from (FR2) for densities smooth at the origin.** -/
lemma fr2_of_smooth {n : ℕ} (χ : EuclideanSpace ℝ (Fin d) → ℝ) (Lχ : ℝ) (R : ℕ) (S : Finset (Fin d → ℤ))
    (u : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (t : Fin n → EuclideanSpace ℝ (Fin d))
    {g g₁ g₂ : EuclideanSpace ℝ (Fin d) → ℝ} (hg : Integrable g) (hg₁ : Integrable g₁) (hg₂ : Integrable g₂)
    (hS : ∀ k ∈ S, 1 ≤ ‖lcPt d (2 * π * R / Lχ) k‖) (h1 : ∀ ω, 1 ≤ ‖ω‖ → g₁ ω = g ω) (h2 : ∀ ω, 1 ≤ ‖ω‖ → g₂ ω = g ω)
    {Λ ε : ℝ} (hΛ : 0 ≤ Λ) (hle : ∀ ω, |g ω - g₁ ω| ≤ Λ * (g₂ ω - g₁ ω))
    (e₁ : ‖normA χ Lχ R S u g₁ (specCov volume t g₁) - 1‖ ≤ ε) (e₂ : ‖normA χ Lχ R S u g₂ (specCov volume t g₂) - 1‖ ≤ ε) :
    ‖normA χ Lχ R S u g (specCov volume t g) - 1‖ ≤ (1 + 2 * Λ) * ε := by
  rw [normA_eq] at e₁ e₂ ⊢
  rw [Mrows_congr χ Lχ R S u (g := g₁) (g' := g) fun k hk => h1 _ (hS k hk)] at e₁
  rw [Mrows_congr χ Lχ R S u (g := g₂) (g' := g) fun k hk => h2 _ (hS k hk)] at e₂
  refine (norm_rows_le_of_smooth _ t hg hg₁ hg₂ hΛ hle e₁ e₂).trans (le_of_eq (by ring))

lemma ClassGb.integrable {b c C : ℝ} {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : ClassGb b c C g) (hc : 0 < c)
    (hb : (d : ℝ) < 2 * b) : Integrable g :=
  integrable_of_power hg.cont (fun ω => (lt_of_lt_of_le (by positivity) (hg.lower ω)).le) hg.upper hb

/-- A bound of a taper and its normalisation. -/
lemma exists_taper_scale {χ : EuclideanSpace ℝ (Fin d) → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0) :
    ∃ B > (0 : ℝ), ∃ χ₁ : EuclideanSpace ℝ (Fin d) → ℝ, IsTaper χ₁ ∧ (∃ x, χ₁ x ≠ 0) ∧ (∀ x, |χ₁ x| ≤ 1) ∧
      (Function.support χ₁ = Function.support χ) ∧ χ = fun x => B * χ₁ x := by
  obtain ⟨B₀, hB₀⟩ := hχ.smooth.continuous.bounded_above_of_compact_support hχ.compact
  set B := |B₀| + 1
  have hB : 0 < B := by positivity
  refine ⟨B, hB, fun x => B⁻¹ * χ x, ⟨contDiff_const.mul hχ.smooth, hχ.compact.mul_left⟩, ?_, fun x => ?_, ?_, ?_⟩
  · obtain ⟨x, hx⟩ := hne; exact ⟨x, mul_ne_zero (inv_ne_zero hB.ne') hx⟩
  · rw [abs_mul, abs_of_pos (inv_pos.2 hB), inv_mul_le_iff₀ hB, mul_one]
    exact (hB₀ x).trans (by simp only [B]; linarith [le_abs_self B₀])
  · ext x; simp [hB.ne']
  · funext x; field_simp

/-- The band `𝒦_R`: the points of `RΛ ∩ {K/2 ≤ |ω| ≤ K}` in the open half-space `{⟨v,ω⟩ > 0}`, `Λ = (2π/L_χ)ℤ^d`. -/
def KR (Lχ : ℝ) (R : ℕ) (K : ℝ) (v : EuclideanSpace ℝ (Fin d)) : Finset (Fin d → ℤ) :=
  bandIdx d (2 * π * R / Lχ) K (openHalf v)

lemma one_le_norm_of_mem_KR {Lχ K : ℝ} {R : ℕ} {v : EuclideanSpace ℝ (Fin d)} (hL : 0 < Lχ) (hR : 0 < R) (hK : 2 ≤ K)
    {k : Fin d → ℤ} (hk : k ∈ KR Lχ R K v) : 1 ≤ ‖lcPt d (2 * π * R / Lχ) k‖ := by
  have hR' : (0 : ℝ) < R := by exact_mod_cast hR
  have := ((mem_bandIdx (by positivity) k).1 hk).1
  have h1 : K / 2 ≤ ‖lcPt d (2 * π * R / Lχ) k‖ := this.1
  linarith

/-- The `𝓛`-dependence: for large `n`, `𝓛 = log n/(2β₀) ≥ 1`, `K = n^{1/(2β₀)}𝓛^{-κ₁} ≥ 2`. -/
lemma nlK_large {β₀ : ℝ} (hβ₀ : 0 < β₀) (κ₁ : ℝ) :
    ∃ n₀ : ℝ, 1 ≤ n₀ ∧ ∀ n, n₀ ≤ n → 1 ≤ nlLsc β₀ n ∧ 2 ≤ nlK β₀ κ₁ n := by
  obtain ⟨x₀, hx₀, h⟩ := nl_band_choices κ₁ 0
  refine ⟨Real.exp (2 * β₀ * x₀), Real.one_le_exp (by positivity), fun n hn => ?_⟩
  have hn0 : 0 < n := (Real.exp_pos _).trans_le hn
  have hx : x₀ ≤ nlLsc β₀ n := by
    have : 2 * β₀ * x₀ ≤ Real.log n := (Real.le_log_iff_exp_le hn0).2 hn
    unfold nlLsc; rw [le_div_iff₀ (by positivity)]; linarith
  have hKeq : nlK β₀ κ₁ n = (nlLsc β₀ n ^ κ₁)⁻¹ * Real.exp (nlLsc β₀ n) := by
    unfold nlK
    rw [Real.rpow_def_of_pos hn0]; congr 2; unfold nlLsc; ring
  have h2 := (h _ hx).2.1
  rw [hKeq]
  exact ⟨hx₀.trans hx, by linarith⟩

/-- **`lem:nlsparse`(a) for given weights**, uniformly over all weights (W1)-(W4) with constants `C_W, κ₀`, bandwidth
`h ≤ n^{-1/d+δ}`, and over `𝒢`. -/
theorem nlsparse_a_weights_56c (hd : 1 ≤ d) {βlo βhi β₀ c C : ℝ} (hc : 0 < c) (hC : 0 < C) (hβ : (d : ℝ) / 2 < βlo)
    (hlo : βlo ≤ β₀) (hhi : β₀ ≤ βhi) {χ : EuclideanSpace ℝ (Fin d) → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0)
    (a0 : Fin d → ℝ) {Lχ : ℝ} (hL : 0 < Lχ) (hsupp : Function.support χ ⊆ Taper.cube a0 Lχ)
    {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1) (m : ℕ)
    (hm : (d : ℝ) / (2 * β₀) < (m + 1) * (1 / d - 1 / (2 * β₀))) (hm2 : 2 * (βhi + 1) < 2 * (m : ℝ) + 2 + d)
    (κ₁ : ℝ) {κ₂ : ℝ} (hκ₂ : 0 < κ₂) (CW κ₀ : ℝ) (hκ₀ : 0 ≤ κ₀) (Smax : ℝ) (hSm : 0 ≤ Smax) :
    ∃ δ > (0 : ℝ), ∃ C' ≥ (0 : ℝ), ∃ n₀ : ℝ, ∀ n : ℝ, n₀ ≤ n → ∀ (N : ℕ) (t : Fin N → EuclideanSpace ℝ (Fin d))
      (u : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) (K₁ : Set (EuclideanSpace ℝ (Fin d))) (h κ : ℝ),
      IsLPRWeights t u K₁ h CW κ m → (∀ x, x ∉ K₁ → χ x = 0) → h ≤ n ^ (-(1 / (d : ℝ)) + δ) → κ ≤ κ₀ / n →
      let L := nlLsc β₀ n
      let R := ⌈L ^ 2⌉₊
      let S := KR Lχ R (nlK β₀ κ₁ n) v
      (∀ g, ClassG d βlo βhi c C g → ‖normA χ Lχ R S u g (specCov volume t g) - 1‖ ≤ C' * L ^ (-κ₂)) ∧
      (statRows χ Lχ R S u * (statRows χ Lχ R S u)ᵀ).PosSemidef ∧
      ∀ f₀ : EuclideanSpace ℝ (Fin d) → ℝ, (∀ ω, c * (1 + ‖ω‖) ^ (-(2 * β₀)) ≤ f₀ ω) → ∀ s2, 0 ≤ s2 → s2 ≤ Smax →
        s2 * ‖normA χ Lχ R S u f₀ 1‖ ≤ C' * (L ^ κ₁) ^ (-(2 * β₀)) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hβ₀ : 0 < β₀ := by linarith
  obtain ⟨B, hB, χ₁, hχ₁, hne₁, h11, hs1, hχe⟩ := exists_taper_scale hχ hne
  obtain ⟨c', hc', C'', hC'', Cg, Λ, hΛ, hsm⟩ := exists_smoothing (d := d) (c := c) (C := C) (B := βhi + 1) hc hC (by linarith)
  obtain ⟨δ, hδ, hs, hmδ⟩ := exists_delta_55f (m := m) hd hβ₀ hm
  have hbm : (d : ℝ) / 2 < bMin d βlo := by unfold bMin; linarith
  have hbm' : bMin d βlo ≤ βhi + 1 := by unfold bMin; linarith
  obtain ⟨Ca, n₁, hCa, HN⟩ := nlsparse_rows_band_tilt_loose_55f hχ₁ hne₁ hd a0 hL h11 (by rw [hs1]; exact hsupp)
    (Cr := C'' / c') (Mr := 2 * (βhi + 1)) (Cg := Cg) (cf := c') (Cf := C'') (a := 2 * (βhi + 1))
    (N := d + 2 * (βhi + 1)) (b₁ := bMin d βlo) (b₂ := βhi + 1) (D := 1) (by positivity) le_rfl CW m (by linarith) hm2 le_rfl hc'
    one_pos (bm := bMin d βlo) (κ₂ := κ₂) (β₀ := β₀) (κ₁ := κ₁) (δ' := δ) (by linarith) le_rfl hκ₂ hβ₀ hs rfl hmδ
  obtain ⟨n₂, hn₂1, hn₂⟩ := nlK_large hβ₀ κ₁
  have htN : 0 < tN2 χ₁ := tN2_pos hχ₁ hne₁
  set Cn := 2 * (Lχ ^ d * 1 ^ 2 * κ₀ * 2 ^ (2 * β₀) / c) / tN2 χ₁
  have hCn : 0 ≤ Cn := by positivity
  refine ⟨δ, hδ, (1 + 2 * Λ) * Ca + Smax * Cn, by positivity, max n₁ n₂, fun n hn N t u K₁ h κ hW hχK hh hκ => ?_⟩
  intro L R S
  obtain ⟨hL1, hK2⟩ := hn₂ n ((le_max_right _ _).trans hn)
  have hn1 : 1 ≤ n := hn₂1.trans ((le_max_right _ _).trans hn)
  have hn0 : 0 < n := by linarith
  have hLR : L ≤ R := by
    have h1 : L ≤ L ^ 2 := by nlinarith
    exact h1.trans (Nat.le_ceil _)
  have hR : 0 < R := by
    have : (0 : ℝ) < R := by linarith
    exact_mod_cast this
  have hχK₁ : ∀ x, x ∉ K₁ → χ₁ x = 0 := fun x hx => by
    have := hχK x hx; rw [hχe] at this
    exact (mul_eq_zero.1 this).resolve_left hB.ne'
  have hL0 : 0 < L := by linarith
  refine ⟨fun g hg => ?_, ?_, fun f₀ hf₀ s2 hs2 hs2' => ?_⟩
  · obtain ⟨b, hb1, hb2, hg⟩ := hg
    obtain ⟨g₁, g₂, hi, hle⟩ := hsm b (by linarith) hb2 g hg
    have hgi : ∀ i : Fin 2, Integrable (![g₁, g₂] i) := fun i =>
      integrable_of_power (hi i).1.diff.continuous (fun ω => (lt_of_lt_of_le (by positivity) ((hi i).2.2.1 ω)).le)
        (hi i).2.2.2.1 (by linarith)
    have hE : ∀ i : Fin 2, ‖normA χ Lχ R S u (![g₁, g₂] i) (specCov volume t (![g₁, g₂] i)) - 1‖ ≤ Ca * L ^ (-κ₂) := by
      intro i
      obtain ⟨k1, k2, k3, k4, k5⟩ := hi i
      have := HN b 0 hb1 hb2 le_rfl (![g₁, g₂] i) (densityRatio_class hc' (by linarith) hb2 k1.diff.continuous.measurable k3 k4)
        k1 k2 (by simpa using k3) k4 k1.diff.continuous.measurable (hgi i)
        (fun ω => (lt_of_lt_of_le (by positivity) (k3 ω)).le) t u K₁ h κ hW hχK₁ n ((le_max_left _ _).trans hn) hh
        (by simp) R hR hLR (openHalf v) v (halfSpaceLike_open hv) S (Finset.Subset.refl _)
      rw [normA_eq, hχe, Mrows_scale χ₁ Lχ R S u _ hB, ← normA_eq]
      simp only [tN2_eq_kap hχ₁] at this
      exact this
    have := fr2_of_smooth χ Lχ R S u t (hg.integrable hc (by linarith)) (hgi 0) (hgi 1)
      (fun k hk => one_le_norm_of_mem_KR hL hR hK2 hk) (hi 0).2.2.2.2 (hi 1).2.2.2.2 hΛ hle (hE 0) (hE 1)
    refine this.trans ?_
    have hp : 0 ≤ L ^ (-κ₂) := by positivity
    calc _ = (1 + 2 * Λ) * Ca * L ^ (-κ₂) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [mul_nonneg hSm hCn]) hp
  · simpa [conjTranspose_eq_transpose_of_trivial] using posSemidef_self_mul_conjTranspose (statRows χ Lχ R S u)
  · have hK0 : 0 ≤ nlK β₀ κ₁ n := by linarith
    have hk0 := hW.kappa_nonneg
    have hf0 : ∀ ω, 0 ≤ f₀ ω := fun ω => (lt_of_lt_of_le (by positivity) (hf₀ ω)).le
    have := nlsparse_noise_rows_band hχ₁.smooth.continuous hχ₁.compact h11 a0 hL (by rw [hs1]; exact hsupp) hW hχK₁ htN f₀
      hf0 hc hβ₀.le hK0 hf₀ R hR (openHalf v) v (halfSpaceLike_open hv) S (Finset.Subset.refl _)
    have e1 : ‖normA χ Lχ R S u f₀ 1‖ ≤ 2 * (Lχ ^ d * 1 ^ 2 * κ / (c * (1 + nlK β₀ κ₁ n) ^ (-(2 * β₀)))) / tN2 χ₁ := by
      rw [normA_eq, hχe, Mrows_scale χ₁ Lχ R S u _ hB, ← normA_eq]
      simp only [tN2_eq_kap hχ₁] at this ⊢
      unfold normA; rw [Matrix.mul_one]
      exact this
    have hq : κ * (1 + nlK β₀ κ₁ n) ^ (2 * β₀) ≤ κ₀ * 2 ^ (2 * β₀) * (L ^ κ₁) ^ (-(2 * β₀)) := by
      have h1 : (1 + nlK β₀ κ₁ n) ^ (2 * β₀) ≤ (2 * nlK β₀ κ₁ n) ^ (2 * β₀) :=
        Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)
      have h2 : (2 * nlK β₀ κ₁ n) ^ (2 * β₀) = 2 ^ (2 * β₀) * ((L ^ κ₁) ^ (-(2 * β₀)) * n) := by
        have hLk : 0 < L ^ κ₁ := by positivity
        rw [Real.mul_rpow (by norm_num) hK0]
        congr 1
        unfold nlK
        rw [Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow hLk.le, ← Real.rpow_neg hLk.le, ← Real.rpow_mul hn0.le,
          show 1 / (2 * β₀) * (2 * β₀) = 1 by field_simp, Real.rpow_one]
      calc _ ≤ κ₀ / n * (2 ^ (2 * β₀) * ((L ^ κ₁) ^ (-(2 * β₀)) * n)) := by
            rw [← h2]; exact mul_le_mul hκ h1 (by positivity) (div_nonneg hκ₀ hn0.le)
        _ = _ := by field_simp
    have h1K : 0 < 1 + nlK β₀ κ₁ n := by linarith
    have e2 : 2 * (Lχ ^ d * 1 ^ 2 * κ / (c * (1 + nlK β₀ κ₁ n) ^ (-(2 * β₀)))) / tN2 χ₁ ≤ Cn * (L ^ κ₁) ^ (-(2 * β₀)) := by
      rw [Real.rpow_neg h1K.le]
      calc _ = 2 * (Lχ ^ d * 1 ^ 2 * (κ * (1 + nlK β₀ κ₁ n) ^ (2 * β₀)) / c) / tN2 χ₁ := by field_simp
        _ ≤ 2 * (Lχ ^ d * 1 ^ 2 * (κ₀ * 2 ^ (2 * β₀) * (L ^ κ₁) ^ (-(2 * β₀))) / c) / tN2 χ₁ := by gcongr
        _ = _ := by simp only [Cn]; ring
    have hp : 0 ≤ (L ^ κ₁) ^ (-(2 * β₀)) := by positivity
    calc _ ≤ Smax * (Cn * (L ^ κ₁) ^ (-(2 * β₀))) := mul_le_mul hs2' (e1.trans e2) (norm_nonneg _) hSm
      _ = Smax * Cn * (L ^ κ₁) ^ (-(2 * β₀)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [mul_nonneg (by linarith : (0:ℝ) ≤ 1 + 2 * Λ) hCa]) hp

/-- `𝓛 = (1/d)log n`, `K = n^{1/d}𝓛^{-κ₁}` of part (b). -/
def quK (d : ℕ) (κ₁ n : ℝ) : ℝ := n ^ (1 / (d : ℝ)) * (Real.log n / d) ^ (-κ₁)

/-- **`lem:nlsparse`(b) for given weights**, bandwidth `h ≤ C_h n^{-1/d}`, uniformly over the weights and `𝒢`. -/
theorem nlsparse_b_weights_56c (hd : 1 ≤ d) {βlo βhi c C : ℝ} (hc : 0 < c) (hC : 0 < C) (hβ : (d : ℝ) / 2 < βlo)
    (hhi : βlo ≤ βhi) {χ : EuclideanSpace ℝ (Fin d) → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0)
    (a0 : Fin d → ℝ) {Lχ : ℝ} (hL : 0 < Lχ) (hsupp : Function.support χ ⊆ Taper.cube a0 Lχ)
    {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1) (m : ℕ) (hm : βhi + d + 1 ≤ m)
    {κ₁ : ℝ} (hκ₁ : 0 < κ₁) (M : ℝ) (CW Ch : ℝ) (hCh : 0 < Ch) :
    ∃ C' ≥ (0 : ℝ), ∃ n₀ : ℝ, ∀ n : ℝ, n₀ ≤ n → ∀ (N : ℕ) (t : Fin N → EuclideanSpace ℝ (Fin d))
      (u : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) (K₁ : Set (EuclideanSpace ℝ (Fin d))) (h κ : ℝ),
      IsLPRWeights t u K₁ h CW κ m → IsCompact K₁ → (∀ x, x ∉ K₁ → χ x = 0) → 0 < h → h ≤ Ch * n ^ (-(1 / (d : ℝ))) →
      let L := Real.log n / d
      let R := ⌈L ^ 2⌉₊
      let S := KR Lχ R (quK d κ₁ n) v
      ∀ g, ClassG d βlo βhi c C g → ‖normA χ Lχ R S u g (specCov volume t g) - 1‖ ≤
        C' * (L ^ (-(κ₁ * bMin d βlo)) * Real.log L + L ^ (-(2 * M) + 2 * d)) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  obtain ⟨B, hB, χ₁, hχ₁, hne₁, h11, hs1, hχe⟩ := exists_taper_scale hχ hne
  obtain ⟨c', hc', C'', hC'', Cg, Λ, hΛ, hsm⟩ := exists_smoothing (d := d) (c := c) (C := C) (B := βhi + 1) hc hC (by linarith)
  have hbm : (d : ℝ) / 2 < bMin d βlo := by unfold bMin; linarith
  have hbm' : bMin d βlo ≤ βhi + 1 := by unfold bMin; linarith
  set M' := max (2 * M - 2 * d) (d + 1)
  obtain ⟨Ca, x₀, hCa, HB⟩ := nlsparse_b_rows_unif CW m hχ₁ hne₁ a0 hL h11 (by rw [hs1]; exact hsupp)
    (Cr := C'' / c') (Mr := 2 * (βhi + 1)) (Cg := Cg) (bm := bMin d βlo) (bp := βhi + 1) (cf := c') (Cf := C'')
    (M₁ := 2 * (βhi + 1) + d) (a := 2 * (βhi + 1)) (by positivity) (by linarith) (by linarith) hc' hC''.le le_rfl (by linarith) le_rfl
    (M := M') (lt_of_lt_of_le (by linarith) (le_max_right _ _)) κ₁
  obtain ⟨x₁, hx₁1, hx₁⟩ := nl_band_choices κ₁ 0
  -- `C_h 𝓛^{-κ₁} ≤ 1/2`
  have hlim : Tendsto (fun x : ℝ => Ch * x ^ (-κ₁)) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop hκ₁).const_mul Ch
  obtain ⟨x₂, hx₂⟩ := eventually_atTop.1 (hlim.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  set y₀ := max (max x₀ x₁) (max x₂ (Real.exp 1))
  set Cb := max 1 (Ch ^ bMin d βlo)
  have hCb : 1 ≤ Cb := le_max_left _ _
  refine ⟨(1 + 2 * Λ) * (Ca * Cb), by positivity, Real.exp (d * y₀), fun n hn N t u K₁ h κ hW hK₁ hχK hh hhn => ?_⟩
  intro L R S g hg
  have hn0 : 0 < n := (Real.exp_pos _).trans_le hn
  have hLy : y₀ ≤ L := by
    have : d * y₀ ≤ Real.log n := (Real.le_log_iff_exp_le hn0).2 hn
    show _ ≤ Real.log n / d
    rw [le_div_iff₀ hd0]; linarith
  have l0 : x₀ ≤ L := ((le_max_left _ _).trans (le_max_left _ _)).trans hLy
  have l1 : x₁ ≤ L := ((le_max_right _ _).trans (le_max_left _ _)).trans hLy
  have l2 : x₂ ≤ L := ((le_max_left _ _).trans (le_max_right _ _)).trans hLy
  have l3 : Real.exp 1 ≤ L := ((le_max_right _ _).trans (le_max_right _ _)).trans hLy
  have hL1 : 1 ≤ L := (Real.one_le_exp (by norm_num)).trans l3
  have hL0 : 0 < L := by linarith
  have hlogL : 1 ≤ Real.log L := (Real.le_log_iff_exp_le hL0).2 l3
  have hNn : n ^ (1 / (d : ℝ)) = Real.exp L := by
    rw [Real.rpow_def_of_pos hn0]; congr 1; simp only [L]; ring
  have hKeq : quK d κ₁ n = (L ^ κ₁)⁻¹ * Real.exp L := by
    unfold quK; rw [hNn, Real.rpow_neg hL0.le, mul_comm]
  obtain ⟨hK1, hK2, -⟩ := hx₁ L l1
  rw [← hKeq] at hK1 hK2
  have hLR : L ≤ R := by
    have h1 : L ≤ L ^ 2 := by nlinarith
    exact h1.trans (Nat.le_ceil _)
  have hR : 0 < R := by
    have : (0 : ℝ) < R := by linarith
    exact_mod_cast this
  have hχK₁ : ∀ x, x ∉ K₁ → χ₁ x = 0 := fun x hx => by
    have := hχK x hx; rw [hχe] at this
    exact (mul_eq_zero.1 this).resolve_left hB.ne'
  set ε := h * quK d κ₁ n
  have hε0 : 0 < ε := mul_pos hh (by linarith)
  have hεle : ε ≤ Ch * L ^ (-κ₁) := by
    calc ε ≤ Ch * n ^ (-(1 / (d : ℝ))) * quK d κ₁ n := mul_le_mul_of_nonneg_right hhn (by linarith)
      _ = Ch * L ^ (-κ₁) * (n ^ (-(1 / (d : ℝ))) * n ^ (1 / (d : ℝ))) := by unfold quK; ring
      _ = _ := by rw [← Real.rpow_add hn0, neg_add_cancel, Real.rpow_zero, mul_one]
  have hε2 : ε ≤ 1 / 2 := hεle.trans (hx₂ L l2)
  have hhε : h ≤ ε := by simp only [ε]; nlinarith
  have hKε : (L ^ κ₁)⁻¹ * Real.exp L ≤ ε / h := by rw [← hKeq]; simp only [ε]; rw [mul_div_cancel_left₀ _ hh.ne']
  obtain ⟨b, hb1, hb2, hg⟩ := hg
  obtain ⟨g₁, g₂, hi, hle⟩ := hsm b (by linarith) hb2 g hg
  have hgi : ∀ i : Fin 2, Integrable (![g₁, g₂] i) := fun i =>
    integrable_of_power (hi i).1.diff.continuous (fun ω => (lt_of_lt_of_le (by positivity) ((hi i).2.2.1 ω)).le)
      (hi i).2.2.2.1 (by linarith)
  have hE : ∀ i : Fin 2, ‖normA χ Lχ R S u (![g₁, g₂] i) (specCov volume t (![g₁, g₂] i)) - 1‖ ≤
      Ca * (ε ^ b + L ^ (-M')) := by
    intro i
    obtain ⟨k1, k2, k3, k4, k5⟩ := hi i
    have := HB b hb1 hb2 (![g₁, g₂] i) (densityRatio_class hc' (by linarith) hb2 k1.diff.continuous.measurable k3 k4)
      k1 k2 k3 k4 t u K₁ h κ hW hK₁ hχK₁ hh (ε := ε) (Lsc := L) R hR l0 hhε hε2 hLR hKε (openHalf v) v
      (halfSpaceLike_open hv) S (by rw [← hKeq]; exact Finset.Subset.refl _)
    rw [normA_eq, hχe, Mrows_scale χ₁ Lχ R S u _ hB, ← normA_eq]
    simp only [tN2_eq_kap hχ₁] at this
    exact this
  have := fr2_of_smooth χ Lχ R S u t (hg.integrable hc (by linarith)) (hgi 0) (hgi 1)
    (fun k hk => one_le_norm_of_mem_KR hL hR (by linarith) hk) (hi 0).2.2.2.2 (hi 1).2.2.2.2 hΛ hle (hE 0) (hE 1)
  refine this.trans ?_
  -- the rate
  have r1 : ε ^ b ≤ Cb * L ^ (-(κ₁ * bMin d βlo)) := by
    have hb0 : 0 ≤ bMin d βlo := by linarith
    calc ε ^ b ≤ ε ^ bMin d βlo := Real.rpow_le_rpow_of_exponent_ge hε0 (by linarith) hb1
      _ ≤ (Ch * L ^ (-κ₁)) ^ bMin d βlo := Real.rpow_le_rpow hε0.le hεle hb0
      _ = Ch ^ bMin d βlo * L ^ (-(κ₁ * bMin d βlo)) := by
          rw [Real.mul_rpow hCh.le (by positivity), ← Real.rpow_mul hL0.le]; ring_nf
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  have r2 : L ^ (-M') ≤ L ^ (-(2 * M) + 2 * d) :=
    Real.rpow_le_rpow_of_exponent_le hL1 (by have := le_max_left (2 * M - 2 * (d : ℝ)) (d + 1); simp only [M']; linarith)
  have p1 : 0 < L ^ (-(κ₁ * bMin d βlo)) := by positivity
  have p2 : 0 < L ^ (-(2 * M) + 2 * d) := by positivity
  have r3 : ε ^ b + L ^ (-M') ≤ Cb * (L ^ (-(κ₁ * bMin d βlo)) * Real.log L + L ^ (-(2 * M) + 2 * d)) := by
    have : Cb * L ^ (-(κ₁ * bMin d βlo)) ≤ Cb * (L ^ (-(κ₁ * bMin d βlo)) * Real.log L) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_right p1.le hlogL) (by linarith)
    nlinarith
  calc (1 + 2 * Λ) * (Ca * (ε ^ b + L ^ (-M'))) ≤
        (1 + 2 * Λ) * (Ca * (Cb * (L ^ (-(κ₁ * bMin d βlo)) * Real.log L + L ^ (-(2 * M) + 2 * d)))) := by gcongr
    _ = _ := by ring

end MLEJets.Far56c
