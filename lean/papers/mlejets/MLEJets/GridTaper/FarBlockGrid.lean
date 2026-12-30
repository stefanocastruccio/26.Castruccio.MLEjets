import MLEJets.GridTaper.FarSparseFold
import MLEJets.FarDensity
import GaussianLean.Tapers.GridEqForm
import GaussianLean.Matrices.NormalizedBracket
import GaussianLean.Lattice.TsumDerivSymb

/-!
# `lem:far-sparse` on the grid model: the statistic `𝐗`, `eq:form`, and the blocks `FarBlock` (setting (a))

Grid design `t_i = h m_i` (`m` injective, `i ∈ ι`), the real covariance matrix `Σ[g] = covMat` (dot product) of an
even spectral density `g` (`FoldDens`), a taper `χ` vanishing at the grid points outside the design, and a finite set
`S` of frequencies. `X_k = h^d∑_i χ(t_i)e^{-ik·t_i}Y(t_i) = ∑_i conj(a^k_i) Y(t_i)` (`a^k = gridVec h χ k`), and `W`
the real matrix of rows `(Re X_k, Im X_k)_{k∈S}` (`Wgrid`, rows indexed by `S ⊕ S`). Then:

* `Wgrid_cov` (`eq:form` + `eq:far-real`): `WΣ[g]Wᵀ = ½ realCov(C, P)` with `C_{kl} = P_{kl}(g_h)`,
  `P_{kl} = P_{k,-l}(g_h)` (`Pkl`), i.e. `E X_k\bar X_l = ⟨Φa^k,Φa^l⟩_{g_h}`, `E X_kX_l = ⟨Φa^k,Φa^{-l}⟩_{g_h}`;
* `Wgrid_normalized`: normalized by `D_g = diag(κ g_h(k))` on both copies (`dVec`, `κ = ½(2π)^d‖χ‖₂²`), this is the
  matrix `N(Ĉ,P̂) = realCov(farC, farP)` of `lem:far-sparse`;
* `Wgrid_brackets`: `‖N(Ĉ,P̂) - I‖ ≤ ε` gives `(1-ε)D_g ≤ WΣ[g]Wᵀ ≤ (1+ε)D_g`;
* `farBlockGrid`: a `FarBlock` (FR2, no noise: `Σ_n = 0`, `ε'` free) for the truth `f₀` and a candidate `g`, from the two
  normalized bounds; the injectivity of `W` follows from the lower bracket;
* `farBlockGrid_of_class`: the same with both normalized bounds taken from `far_sparse_fold_range` (uniformly over the
  class `𝒢_h`, on any `S` in the band `B_h` with the lattice/half-space structure), `ε = C_d h + 2(1+C_d h)(C a^{-M} +
  C #S h^M)`.
-/

noncomputable section
set_option linter.unusedSectionVars false
namespace MLEJets.FarGrid
open MeasureTheory Complex Matrix GaussianLean GaussianLean.TaperGrid GaussianLean.Poisson GaussianLean.Taper
open scoped Real ComplexConjugate Matrix.Norms.L2Operator
set_option autoImplicit false

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

variable {ι : Type*} [Fintype ι]

/-- The complex rows of the statistic: `X_k = ∑_i conj(a^k_i) Y(t_i)`. -/
def xRows (h : ℝ) (χ : E → ℝ) (m : ι → Fin d → ℤ) (S : Finset E) : S → ι → ℂ :=
  fun k i => conj (gridVec h χ k (m i))

/-- The real matrix `W` of rows `(Re X_k, Im X_k)_{k ∈ S}`. -/
def Wgrid (h : ℝ) (χ : E → ℝ) (m : ι → Fin d → ℤ) (S : Finset E) : Matrix (S ⊕ S) ι ℝ :=
  realRows (xRows h χ m S)

/-- The grid covariance matrix `Σ[g]` of the design `t_i = h m_i`. -/
abbrev gridSig (B : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) →L[ℝ] ℝ) (h : ℝ) (m : ι → Fin d → ℤ) (g : (Fin d → ℝ) → ℝ) :
    Matrix ι ι ℝ :=
  covMat volume B (fun i => h • intVec (m i)) g

/-- The nominal variances `κ g_h(k)` of `Re X_k`, `Im X_k` (`2κ = twoKappa χ`). -/
def dVec (χ : E → ℝ) (F : E → ℝ) (S : Finset E) : S ⊕ S → ℝ :=
  Sum.elim (fun k => twoKappa χ * F k / 2) (fun k => twoKappa χ * F k / 2)

variable (B : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) →L[ℝ] ℝ)

/-- **`eq:form` for `𝐗`.** `WΣ[g]Wᵀ = ½ realCov(C, P)`, `C_{kl} = P_{kl}(g_h)`, `P_{kl} = P_{k,-l}(g_h)`. -/
theorem Wgrid_cov {h : ℝ} (hh : 0 < h) (hBdot : ∀ ω x, B ω x = ∑ j, ω j * x j)
    {m : ι → Fin d → ℤ} (hm : Function.Injective m) {χ : E → ℝ}
    (hχ : ∀ n, n ∉ Set.range m → χ (h • zE n) = 0) {g : (Fin d → ℝ) → ℝ} (hg : FoldDens h g) (S : Finset E) :
    Wgrid h χ m S * gridSig B h m g * (Wgrid h χ m S)ᵀ = (1 / 2 : ℝ) •
      realCov (Matrix.of fun k l : S => Pkl (foldE h g) h χ k l)
        (Matrix.of fun k l : S => Pkl (foldE h g) h χ k (-l)) := by
  rw [Wgrid, mul_mul_transpose_realRows]
  congr 2
  · ext k l
    simp only [of_apply, xRows, Complex.conj_conj]
    exact covMat_grid_quad_gridVec B hh hBdot hm hχ hg k l
  · ext k l
    simp only [of_apply, xRows]
    rw [← covMat_grid_quad_gridVec B hh hBdot hm hχ hg k (-l)]
    simp only [conj_gridVec]

lemma Wgrid_cov_isHermitian (h : ℝ) (χ : E → ℝ) (m : ι → Fin d → ℤ) (S : Finset E) (g : (Fin d → ℝ) → ℝ) :
    (Wgrid h χ m S * gridSig B h m g * (Wgrid h χ m S)ᵀ).IsHermitian := by
  have := isHermitian_mul_mul_conjTranspose (Wgrid h χ m S) (covMat_symm volume B (fun i => h • intVec (m i)) g)
  simpa [conjTranspose_eq_transpose_of_trivial] using this

/-- **Normalization by `D_g`**: `D_g^{-1/2} WΣ[g]Wᵀ D_g^{-1/2} = N(Ĉ, P̂)`. -/
theorem Wgrid_normalized {h : ℝ} (hh : 0 < h) (hBdot : ∀ ω x, B ω x = ∑ j, ω j * x j)
    {m : ι → Fin d → ℤ} (hm : Function.Injective m) {χ : E → ℝ}
    (hχ : ∀ n, n ∉ Set.range m → χ (h • zE n) = 0) {g : (Fin d → ℝ) → ℝ} (hg : FoldDens h g) (S : Finset E)
    (hD : ∀ k : S, 0 ≤ twoKappa χ * foldE h g k) :
    diagonal (fun p => (Real.sqrt (dVec χ (foldE h g) S p))⁻¹) * (Wgrid h χ m S * gridSig B h m g *
        (Wgrid h χ m S)ᵀ) * diagonal (fun p => (Real.sqrt (dVec χ (foldE h g) S p))⁻¹) =
      realCov (farC (foldE h g) h χ S) (farP (foldE h g) h χ S) := by
  rw [Wgrid_cov B hh hBdot hm hχ hg S]
  have e1 : farC (foldE h g) h χ S = Matrix.of fun k l : S => Pkl (foldE h g) h χ k l /
      ((Real.sqrt (twoKappa χ * foldE h g k * (twoKappa χ * foldE h g l)) : ℝ) : ℂ) := rfl
  have e2 : farP (foldE h g) h χ S = Matrix.of fun k l : S => Pkl (foldE h g) h χ k (-l) /
      ((Real.sqrt (twoKappa χ * foldE h g k * (twoKappa χ * foldE h g l)) : ℝ) : ℂ) := rfl
  have hn := realCov_normalize (Matrix.of fun k l : S => Pkl (foldE h g) h χ k l)
    (Matrix.of fun k l : S => Pkl (foldE h g) h χ k (-l)) hD
  simp only [of_apply] at hn
  rw [e1, e2, hn]
  set Δ := diagonal (Sum.elim (fun k : S => (Real.sqrt (twoKappa χ * foldE h g k))⁻¹)
    (fun k : S => (Real.sqrt (twoKappa χ * foldE h g k))⁻¹))
  have hΔ : diagonal (fun p => (Real.sqrt (dVec χ (foldE h g) S p))⁻¹) = Real.sqrt 2 • Δ := by
    rw [← diagonal_smul]
    congr 1
    ext (k | k) <;>
    · simp only [dVec, Sum.elim_inl, Sum.elim_inr, Pi.smul_apply, smul_eq_mul]
      rw [Real.sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 2), inv_div, div_eq_mul_inv, mul_comm]
  rw [hΔ]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have h2 := Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  convert one_smul ℝ (Δ * realCov (Matrix.of fun k l : S => Pkl (foldE h g) h χ k l)
    (Matrix.of fun k l : S => Pkl (foldE h g) h χ k (-l)) * Δ) using 2
  linear_combination (1 / 2 : ℝ) * h2

/-- **Brackets** from `‖N(Ĉ,P̂) - I‖ ≤ ε`: `(1-ε)D_g ≤ WΣ[g]Wᵀ ≤ (1+ε)D_g`. -/
theorem Wgrid_brackets {h : ℝ} (hh : 0 < h) (hBdot : ∀ ω x, B ω x = ∑ j, ω j * x j)
    {m : ι → Fin d → ℤ} (hm : Function.Injective m) {χ : E → ℝ}
    (hχ : ∀ n, n ∉ Set.range m → χ (h • zE n) = 0) {g : (Fin d → ℝ) → ℝ} (hg : FoldDens h g) (S : Finset E)
    (hD : ∀ k : S, 0 < twoKappa χ * foldE h g k) {ε : ℝ}
    (hN : ‖realCov (farC (foldE h g) h χ S) (farP (foldE h g) h χ S) - 1‖ ≤ ε) :
    ((1 + ε) • diagonal (dVec χ (foldE h g) S) - Wgrid h χ m S * gridSig B h m g * (Wgrid h χ m S)ᵀ).PosSemidef ∧
      (Wgrid h χ m S * gridSig B h m g * (Wgrid h χ m S)ᵀ - (1 - ε) • diagonal (dVec χ (foldE h g) S)).PosSemidef :=
  bracket_of_normalized (Wgrid_cov_isHermitian B h χ m S g)
    (fun p => by cases p <;> simp only [dVec, Sum.elim_inl, Sum.elim_inr] <;> linarith [hD ‹_›])
    (by rw [Wgrid_normalized B hh hBdot hm hχ hg S fun k => (hD k).le]; exact hN)

/-- `vecMul` of a matrix whose Gram form `WΣWᵀ` dominates a positive diagonal is injective. -/
lemma vecMul_injective_of_lower {κ' : Type*} [Fintype κ'] [DecidableEq κ'] (W : Matrix κ' ι ℝ) (S : Matrix ι ι ℝ)
    {D : κ' → ℝ} (hD : ∀ p, 0 < D p) {c : ℝ} (hc : 0 < c) (hl : (W * S * Wᵀ - c • diagonal D).PosSemidef) :
    Function.Injective W.vecMul := by
  intro x y hxy
  have hz : (x - y) ᵥ* W = 0 := by rw [sub_vecMul]; exact sub_eq_zero.2 hxy
  have h1 := hl.dotProduct_mulVec_nonneg (x - y)
  have h2 : (x - y) ⬝ᵥ ((W * S * Wᵀ) *ᵥ (x - y)) = 0 := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, mulVec_transpose, hz, mulVec_zero, mulVec_zero, dotProduct_zero]
  rw [star_trivial, sub_mulVec, dotProduct_sub, h2, smul_mulVec, dotProduct_smul, smul_eq_mul] at h1
  have hq : (x - y) ⬝ᵥ (diagonal D *ᵥ (x - y)) = ∑ p, (x - y) p * (D p * (x - y) p) := by
    simp only [dotProduct, mulVec_diagonal]
  rw [hq] at h1
  have hnn : ∀ p ∈ Finset.univ, 0 ≤ (x - y) p * (D p * (x - y) p) := fun p _ => by
    have := hD p; nlinarith [mul_self_nonneg ((x - y) p)]
  have hsum : ∑ p, (x - y) p * (D p * (x - y) p) = 0 := by
    have := Finset.sum_nonneg hnn
    nlinarith
  have h3 : ∀ p, (x - y) p = 0 := by
    intro p
    have h4 := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hsum p (Finset.mem_univ p)
    have hp := hD p
    have : D p * ((x - y) p * (x - y) p) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · exact mul_self_eq_zero.1 h
  funext p
  have := h3 p
  simp only [Pi.sub_apply] at this
  linarith

/-- The densities of the class (two-sided power bounds, `s > d`, even, measurable) satisfy `FoldDens` on every grid
of step `h ∈ (0,1]`. -/
theorem foldDens_of_bounds {g : (Fin d → ℝ) → ℝ} {c C s h : ℝ} (hc : 0 < c)
    (hlo : ∀ η, c * (1 + ‖η‖) ^ (-s) ≤ g η) (hhi : ∀ η, g η ≤ C * (1 + ‖η‖) ^ (-s)) (hs : (d : ℝ) < s)
    (hmeas : Measurable g) (heven : ∀ η, g (-η) = g η) (hh : 0 < h) (hh1 : h ≤ 1) : FoldDens h g := by
  have hg0 : ∀ η, 0 ≤ g η := fun η => le_trans (by positivity) (hlo η)
  have hint : Integrable g :=
    ((integrable_one_add_norm (μ := (volume : Measure (Fin d → ℝ))) (r := s)
      (by rwa [Module.finrank_fin_fun])).const_mul C).mono' hmeas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => by rw [Real.norm_eq_abs, abs_of_nonneg (hg0 ω)]; exact hhi ω)
  have hC : 0 ≤ C := by have := (hg0 0).trans (hhi 0); simp at this; linarith
  have hgb : ∀ η, |g η| ≤ C * (1 + ‖η‖) ^ (-s) := fun η => by rw [abs_of_nonneg (hg0 η)]; exact hhi η
  refine ⟨hint, hmeas, hg0, heven, summable_fold_of_le hh hs hg0 hhi, ?_⟩
  have hE : IntegrableOn (foldE (d := d) h g) (Ch h) := by
    refine Measure.integrableOn_of_bounded (M := C * foldOneConst 1 s d) (volume_Ch_ne_top _)
      ((measurable_foldSum hmeas h).comp (PiLp.continuous_ofLp 2 _).measurable).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs]
    exact (abs_foldSum_le hs hh hgb _).trans (mul_le_mul_of_nonneg_left (foldSum_wpow_le hs hh hh1 _) hC)
  exact (integrableOn_Ch_iff_ccell h _).1 hE

/-- `(A.submatrix e id) Σ (A.submatrix e id)ᵀ = (AΣAᵀ).submatrix e e`. -/
lemma submatrix_mul_mul_transpose {κ' μ : Type*} [Fintype κ'] (A : Matrix κ' ι ℝ) (S : Matrix ι ι ℝ)
    (e : μ ≃ κ') :
    A.submatrix e id * S * (A.submatrix e id)ᵀ = (A * S * Aᵀ).submatrix e e := by
  ext i j; simp [Matrix.mul_apply]

lemma smul_submatrix_sub {κ' μ : Type*} (A A' : Matrix κ' κ' ℝ) (e : μ ≃ κ') (c : ℝ) :
    c • A.submatrix e e - A'.submatrix e e = (c • A - A').submatrix e e := by ext; simp

lemma submatrix_sub_smul {κ' μ : Type*} (A A' : Matrix κ' κ' ℝ) (e : μ ≃ κ') (c : ℝ) :
    A.submatrix e e - c • A'.submatrix e e = (A - c • A').submatrix e e := by ext; simp

/-- **A block `FarBlock` of the statistic `𝐗` on the grid** (FR2 without noise, `Σ_n = 0`): for the truth `f₀` and a
candidate `g`, from `‖N(Ĉ,P̂)[f₀] - I‖ ≤ ε + ε'`, `‖N(Ĉ,P̂)[g] - I‖ ≤ ε`, `ε + ε' < 1`. The rows of `W` are
`(Re X_k, Im X_k)_{k ∈ S}` (indexed by `Fin #(S ⊕ S)`), `d₀ = κ f_{0,h}(k)`, `d_g = κ g_h(k)`. -/
def farBlockGrid {n : ℕ} {h : ℝ} (hh : 0 < h) (hBdot : ∀ ω x, B ω x = ∑ j, ω j * x j)
    {m : Fin n → Fin d → ℤ} (hm : Function.Injective m) {χ : E → ℝ}
    (hχ : ∀ q, q ∉ Set.range m → χ (h • zE q) = 0) {f₀ g : (Fin d → ℝ) → ℝ} (hf₀ : FoldDens h f₀)
    (hg : FoldDens h g) (S : Finset E) (hD₀ : ∀ k : S, 0 < twoKappa χ * foldE h f₀ k)
    (hDg : ∀ k : S, 0 < twoKappa χ * foldE h g k) {ε ε' : ℝ} (hε' : 0 ≤ ε') (hε1 : ε + ε' < 1)
    (hN₀ : ‖realCov (farC (foldE h f₀) h χ S) (farP (foldE h f₀) h χ S) - 1‖ ≤ ε + ε')
    (hNg : ‖realCov (farC (foldE h g) h χ S) (farP (foldE h g) h χ S) - 1‖ ≤ ε) :
    GaussianLean.FarBlock (gridSig B h m f₀) (gridSig B h m g) 0 ε ε' :=
  let e : Fin (Fintype.card (S ⊕ S)) ≃ S ⊕ S := (Fintype.equivFin (S ⊕ S)).symm
  have hpos : ∀ {F : E → ℝ}, (∀ k : S, 0 < twoKappa χ * F k) → ∀ p, 0 < dVec χ F S p := fun hF p => by
    cases p <;> simp only [dVec, Sum.elim_inl, Sum.elim_inr] <;> linarith [hF ‹_›]
  have hdiag : ∀ F : E → ℝ, diagonal (dVec χ F S ∘ e) = (diagonal (dVec χ F S)).submatrix e e :=
    fun F => (submatrix_diagonal_equiv _ e).symm
  have hb₀ := Wgrid_brackets B hh hBdot hm hχ hf₀ S hD₀ hN₀
  have hbg := Wgrid_brackets B hh hBdot hm hχ hg S hDg hNg
  have hl₀ : ((Wgrid h χ m S).submatrix e id * gridSig B h m f₀ * ((Wgrid h χ m S).submatrix e id)ᵀ -
      (1 - (ε + ε')) • diagonal (dVec χ (foldE h f₀) S ∘ e)).PosSemidef := by
    rw [submatrix_mul_mul_transpose, hdiag, submatrix_sub_smul, posSemidef_submatrix_equiv]
    exact hb₀.2
  { m := Fintype.card (S ⊕ S)
    W := (Wgrid h χ m S).submatrix e id
    hW := vecMul_injective_of_lower _ _ (fun p => hpos hD₀ (e p)) (by linarith) hl₀
    d₀ := dVec χ (foldE h f₀) S ∘ e
    dg := dVec χ (foldE h g) S ∘ e
    hd₀ := fun p => hpos hD₀ (e p)
    hdg := fun p => hpos hDg (e p)
    hA₀u := by
      rw [submatrix_mul_mul_transpose, hdiag, smul_submatrix_sub, posSemidef_submatrix_equiv]
      exact hb₀.1
    hA₀l := hl₀
    hsu := by
      rw [submatrix_mul_mul_transpose, hdiag, smul_submatrix_sub, posSemidef_submatrix_equiv]
      exact hbg.1
    hsl := by
      rw [submatrix_mul_mul_transpose, hdiag, submatrix_sub_smul, posSemidef_submatrix_equiv]
      exact hbg.2
    hn0 := by simp only [Matrix.mul_zero, Matrix.zero_mul]; exact PosSemidef.zero
    hn := by
      simp only [Matrix.mul_zero, Matrix.zero_mul, sub_zero]
      exact (PosSemidef.diagonal fun p => (hpos hD₀ (e p)).le).smul hε' }

/-- **`lem:far-sparse` ⟹ (FR2) blocks on the grid, uniformly over the class `𝒢_h`.** For the paper's class (even,
measurable, `c(1+|η|)^{-s} ≤ g ≤ C(1+|η|)^{-s}`, `s ∈ [s₋,s₊]`, `d < s₋`, differentiable off the origin with
`|∇g| ≤ A w₁ g`) there are `C_s, C_d, h₀` such that for `h ≤ min(h₀, 1)`, `a > 0`, any `N₀`, every truth `f₀` and
candidate `g` of the class and every `S ⊂ B_h` with the lattice/half-space structure and `#S ≤ N₀`, there is a block
`FarBlock(Σ[f₀], Σ[g], 0, ε, 0)` of the statistic `𝐗 = (Re X_k, Im X_k)_{k∈S}`, with
`ε = C_d h + 2(1 + C_d h)(C_s a^{-M} + C_s N₀ h^M)` provided `ε < 1`. -/
theorem farBlockGrid_of_class {c C sm sp A : ℝ} (hc : 0 < c) (hcC : c ≤ C) (hsm : (d : ℝ) < sm) (hA : 0 ≤ A)
    {χ : E → ℝ} (hχt : IsTaper χ) (hne : ∃ x, χ x ≠ 0) {M : ℝ} (hM : (d : ℝ) < M) :
    ∃ Cs, 0 ≤ Cs ∧ ∃ Cd, 0 ≤ Cd ∧ ∃ h0 > 0, ∀ h : ℝ, 0 < h → h ≤ h0 → h ≤ 1 → ∀ a : ℝ, 0 < a → ∀ N₀ : ℕ,
      Cd * h + 2 * ((1 + Cd * h) * (Cs * a ^ (-M) + Cs * N₀ * h ^ M)) < 1 →
      ∀ {n : ℕ} (hBdot : ∀ ω x, B ω x = ∑ j, ω j * x j) {m : Fin n → Fin d → ℤ} (hm : Function.Injective m)
      (hχ : ∀ q, q ∉ Set.range m → χ (h • zE q) = 0)
      (f₀ g : (Fin d → ℝ) → ℝ) (f₀' g' : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ) (s₀ s : ℝ),
      sm ≤ s₀ → s₀ ≤ sp → sm ≤ s → s ≤ sp →
      (∀ η, c * (1 + ‖η‖) ^ (-s₀) ≤ f₀ η) → (∀ η, f₀ η ≤ C * (1 + ‖η‖) ^ (-s₀)) → Measurable f₀ →
      (∀ η, f₀ (-η) = f₀ η) → (∀ y, y ≠ 0 → HasFDerivAt f₀ (f₀' y) y) →
      (∀ y, y ≠ 0 → ‖f₀' y‖ ≤ A * wEnv 1 y * f₀ y) →
      (∀ η, c * (1 + ‖η‖) ^ (-s) ≤ g η) → (∀ η, g η ≤ C * (1 + ‖η‖) ^ (-s)) → Measurable g →
      (∀ η, g (-η) = g η) → (∀ y, y ≠ 0 → HasFDerivAt g (g' y) y) →
      (∀ y, y ≠ 0 → ‖g' y‖ ≤ A * wEnv 1 y * g y) →
      ∀ S : Finset E, S.card ≤ N₀ → (∀ k ∈ S, π / (4 * h) ≤ ‖k‖ ∧ ‖k‖ ≤ π / (2 * h)) →
      (∀ k ∈ S, ∀ l ∈ S, k ≠ l → ∃ q : Fin d → ℤ, q ≠ 0 ∧ l = k + a • zE q) →
      (∀ k ∈ S, ∀ l ∈ S, ∃ q : Fin d → ℤ, q ≠ 0 ∧ -l = k + a • zE q) →
      Nonempty (GaussianLean.FarBlock (gridSig B h m f₀) (gridSig B h m g) 0
        (Cd * h + 2 * ((1 + Cd * h) * (Cs * a ^ (-M) + Cs * N₀ * h ^ M))) 0) := by
  obtain ⟨Cs, hCs, Cd, hCd, h0, hh0, H⟩ := far_sparse_fold_range hc hcC hsm hA hχt hne hM
  refine ⟨Cs, hCs, Cd, hCd, h0, hh0, fun h hh hh0' hh1 a ha N₀ hε1 n hBdot m hm hχ f₀ g f₀' g' s₀ s
    hs₀1 hs₀2 hs1 hs2 hlo₀ hhi₀ hmeas₀ hev₀ hd₀ hd₀' hlo hhi hmeas hev hd hd' S hS hband hdiff hsum => ?_⟩
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hκ := twoKappa_pos hχt hne
  set ε := Cd * h + 2 * ((1 + Cd * h) * (Cs * a ^ (-M) + Cs * N₀ * h ^ M))
  have hmono : Cd * h + 2 * ((1 + Cd * h) * (Cs * a ^ (-M) + Cs * S.card * h ^ M)) ≤ ε := by
    have h1 : (0 : ℝ) ≤ 1 + Cd * h := by positivity
    have h2 : Cs * S.card * h ^ M ≤ Cs * N₀ * h ^ M :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by exact_mod_cast hS) hCs) (by positivity)
    have := mul_le_mul_of_nonneg_left (add_le_add_left h2 (Cs * a ^ (-M))) h1
    linarith
  have hN₀ := (H s₀ hs₀1 hs₀2 f₀ f₀' hlo₀ hhi₀ hmeas₀ hev₀ hd₀ hd₀' h hh hh0' a ha S hband hdiff hsum).2
  have hNg := (H s hs1 hs2 g g' hlo hhi hmeas hev hd hd' h hh hh0' a ha S hband hdiff hsum).2
  have hD : ∀ {F : (Fin d → ℝ) → ℝ} {s' : ℝ}, sm ≤ s' → (∀ η, c * (1 + ‖η‖) ^ (-s') ≤ F η) →
      (∀ η, F η ≤ C * (1 + ‖η‖) ^ (-s')) → ∀ k : S, 0 < twoKappa χ * foldE h F k :=
    fun hs' hl hu k => mul_pos hκ (foldSum_pos hc hl hu (hsm.trans_le hs') hh _)
  exact ⟨farBlockGrid B hh hBdot hm hχ
    (foldDens_of_bounds hc hlo₀ hhi₀ (hsm.trans_le hs₀1) hmeas₀ hev₀ hh hh1)
    (foldDens_of_bounds hc hlo hhi (hsm.trans_le hs1) hmeas hev hh hh1) S
    (hD hs₀1 hlo₀ hhi₀) (hD hs1 hlo hhi) le_rfl (by rwa [add_zero]) (by rw [add_zero]; exact hN₀.trans hmono)
    (hNg.trans hmono)⟩

/-! ### The split `𝒦₊ / 𝒦₋` -/

/-- The labels of the rows of a block on `S`: row `p ↦ k` for both `Re X_k`, `Im X_k`. -/
def rowLabel (S : Finset E) (i : Fin (Fintype.card (S ⊕ S))) : E :=
  Sum.elim (fun k : S => (k : E)) (fun k : S => (k : E)) ((Fintype.equivFin (S ⊕ S)).symm i)

/-- Each `k` labels exactly `2·1_{k ∈ S}` rows. -/
lemma card_rowLabel (S : Finset E) (k : E) :
    (Finset.univ.filter fun i => rowLabel S i = k).card = if k ∈ S then 2 else 0 := by
  rw [Finset.card_filter]
  have e1 := (Fintype.equivFin (S ⊕ S)).symm.sum_comp (fun p => if Sum.elim (fun k : S => (k : E))
    (fun k : S => (k : E)) p = k then 1 else 0)
  have e2 : ∑ x : S, (if (x : E) = k then 1 else 0) = if k ∈ S then 1 else 0 := by
    rw [Finset.sum_coe_sort S (fun x => if x = k then 1 else 0), Finset.sum_ite_eq']
  unfold rowLabel
  rw [e1, Fintype.sum_sum_type]
  calc _ = (if k ∈ S then 1 else 0) + (if k ∈ S then 1 else 0) := congrArg₂ (· + ·) e2 e2
    _ = _ := by split_ifs <;> rfl

lemma dVec_eq (χ F : E → ℝ) (S : Finset E) (i : Fin (Fintype.card (S ⊕ S))) :
    dVec χ F S ((Fintype.equivFin (S ⊕ S)).symm i) = twoKappa χ * F (rowLabel S i) / 2 := by
  unfold rowLabel
  cases (Fintype.equivFin (S ⊕ S)).symm i <;> rfl

lemma rowLabel_mem (S : Finset E) (i : Fin (Fintype.card (S ⊕ S))) : rowLabel S i ∈ S := by
  unfold rowLabel
  cases (Fintype.equivFin (S ⊕ S)).symm i <;> simp

/-- **The split `𝒦₊ = {x_k ≥ -1}`, `𝒦₋ = {x_k < -1}`** (`lem:nlaffinity`), `x_k = log(g_h(k)/f_{0,h}(k))`: the two
blocks of `farBlockGrid` on `𝒦₊`, `𝒦₋`, the order conditions `d₀ ≤ e d_g` on `𝒦₊`, `d_g ≤ e^{-1}d₀` on `𝒦₋`, the
labels (each `k ∈ 𝒦` labels exactly two rows: `Re X_k`, `Im X_k`) and `log(d_g/d₀) = x_k` on `𝒦₊`; given the
normalized bounds on every subset of `𝒦` (as `far_sparse_fold_range`/`farBlockGrid_of_class` give). -/
theorem farBlockGrid_split {n : ℕ} {h : ℝ} (hh : 0 < h) (hBdot : ∀ ω x, B ω x = ∑ j, ω j * x j)
    {m : Fin n → Fin d → ℤ} (hm : Function.Injective m) {χ : E → ℝ}
    (hχ : ∀ q, q ∉ Set.range m → χ (h • zE q) = 0) {f₀ g : (Fin d → ℝ) → ℝ} (hf₀ : FoldDens h f₀)
    (hg : FoldDens h g) (K : Finset E) (hκ : 0 < twoKappa χ) (hp₀ : ∀ k, 0 < foldE h f₀ k)
    (hpg : ∀ k, 0 < foldE h g k) {ε ε' : ℝ} (hε' : 0 ≤ ε') (hε1 : ε + ε' < 1)
    (hN : ∀ S ⊆ K, ‖realCov (farC (foldE h f₀) h χ S) (farP (foldE h f₀) h χ S) - 1‖ ≤ ε + ε' ∧
      ‖realCov (farC (foldE h g) h χ S) (farP (foldE h g) h χ S) - 1‖ ≤ ε) :
    let x : E → ℝ := fun k => Real.log (foldE h g k / foldE h f₀ k)
    ∃ bp bm : GaussianLean.FarBlock (gridSig B h m f₀) (gridSig B h m g) 0 ε ε',
      (∀ i, bp.d₀ i ≤ Real.exp 1 * bp.dg i) ∧ (∀ j, bm.dg j ≤ Real.exp (-1) * bm.d₀ j) ∧
      ∃ (kp : Fin bp.m → E) (km : Fin bm.m → E), (∀ i, kp i ∈ K) ∧ (∀ j, km j ∈ K) ∧
        (∀ k ∈ K, (Finset.univ.filter fun i => kp i = k).card + (Finset.univ.filter fun j => km j = k).card = 2) ∧
        ∀ i, Real.log (bp.dg i / bp.d₀ i) = x (kp i) := by
  intro x
  set Kp := K.filter fun k => -1 ≤ x k
  set Km := K.filter fun k => x k < -1
  have hD₀ : ∀ (S : Finset E) (k : S), 0 < twoKappa χ * foldE h f₀ k := fun _ k => mul_pos hκ (hp₀ k)
  have hDg : ∀ (S : Finset E) (k : S), 0 < twoKappa χ * foldE h g k := fun _ k => mul_pos hκ (hpg k)
  let bp := farBlockGrid B hh hBdot hm hχ hf₀ hg Kp (hD₀ Kp) (hDg Kp) hε' hε1
    (hN Kp (Finset.filter_subset _ _)).1 (hN Kp (Finset.filter_subset _ _)).2
  let bm := farBlockGrid B hh hBdot hm hχ hf₀ hg Km (hD₀ Km) (hDg Km) hε' hε1
    (hN Km (Finset.filter_subset _ _)).1 (hN Km (Finset.filter_subset _ _)).2
  have hx : ∀ k, Real.exp (x k) = foldE h g k / foldE h f₀ k := fun k =>
    Real.exp_log (div_pos (hpg k) (hp₀ k))
  have hplus : ∀ i : Fin (Fintype.card (Kp ⊕ Kp)), dVec χ (foldE h f₀) Kp ((Fintype.equivFin (Kp ⊕ Kp)).symm i) ≤
      Real.exp 1 * dVec χ (foldE h g) Kp ((Fintype.equivFin (Kp ⊕ Kp)).symm i) := by
    intro i
    rw [dVec_eq, dVec_eq]
    have hmem := (Finset.mem_filter.1 (rowLabel_mem Kp i)).2
    set k := rowLabel Kp i
    have h1 : Real.exp (-1) ≤ foldE h g k / foldE h f₀ k := by rw [← hx]; exact Real.exp_le_exp.2 hmem
    rw [le_div_iff₀ (hp₀ k)] at h1
    have h2 : foldE h f₀ k ≤ Real.exp 1 * foldE h g k := by
      have := mul_le_mul_of_nonneg_left h1 (Real.exp_pos 1).le
      rwa [← mul_assoc, ← Real.exp_add, show (1 : ℝ) + -1 = 0 by norm_num, Real.exp_zero, one_mul] at this
    have := mul_le_mul_of_nonneg_left h2 hκ.le
    nlinarith
  have hminus : ∀ j : Fin (Fintype.card (Km ⊕ Km)), dVec χ (foldE h g) Km ((Fintype.equivFin (Km ⊕ Km)).symm j) ≤
      Real.exp (-1) * dVec χ (foldE h f₀) Km ((Fintype.equivFin (Km ⊕ Km)).symm j) := by
    intro j
    rw [dVec_eq, dVec_eq]
    have hmem := (Finset.mem_filter.1 (rowLabel_mem Km j)).2
    set k := rowLabel Km j
    have h1 : foldE h g k / foldE h f₀ k ≤ Real.exp (-1) := by rw [← hx]; exact Real.exp_le_exp.2 hmem.le
    rw [div_le_iff₀ (hp₀ k)] at h1
    have := mul_le_mul_of_nonneg_left h1 hκ.le
    nlinarith
  have hlog : ∀ i : Fin (Fintype.card (Kp ⊕ Kp)),
      Real.log (dVec χ (foldE h g) Kp ((Fintype.equivFin (Kp ⊕ Kp)).symm i) /
        dVec χ (foldE h f₀) Kp ((Fintype.equivFin (Kp ⊕ Kp)).symm i)) = x (rowLabel Kp i) := by
    intro i
    rw [dVec_eq, dVec_eq]
    congr 1
    have := hκ.ne'
    field_simp
  have hcard : ∀ k ∈ K, (Finset.univ.filter fun i => rowLabel Kp i = k).card +
      (Finset.univ.filter fun j => rowLabel Km j = k).card = 2 := by
    intro k hk
    have hp : k ∈ Kp ↔ -1 ≤ x k := by simp only [Kp, Finset.mem_filter, hk, true_and]
    have hm' : k ∈ Km ↔ x k < -1 := by simp only [Km, Finset.mem_filter, hk, true_and]
    rw [card_rowLabel, card_rowLabel]
    by_cases hk' : -1 ≤ x k
    · rw [ite_eq_left (hp.2 hk'), ite_eq_right fun h' => absurd (hm'.1 h') (not_lt.2 hk')]
    · rw [ite_eq_right fun h' => hk' (hp.1 h'), ite_eq_left (hm'.2 (lt_of_not_ge hk'))]
  exact ⟨bp, bm, hplus, hminus, rowLabel Kp, rowLabel Km,
    fun i => (Finset.mem_filter.1 (rowLabel_mem Kp i)).1, fun j => (Finset.mem_filter.1 (rowLabel_mem Km j)).1,
    hcard, hlog⟩

end MLEJets.FarGrid
