import MLEJets.Bridge.TrSetting_57g
import GaussianLean.Densities.WhitenedLikelihood
import GaussianLean.GaussianMeasures.KLComparison
import AsymptoticStats.QuadFormCLT
import AsymptoticStats.Contiguity

/-!
# `lem:tr-kl`, paper form

Paper: `supp/tool_trace.tex`, Lemma `lem:tr-kl`. Setting and notation: `TrSetting_57g` (any design, with or without noise,
`H = L²(f₀) ⊕ ℓ²`). True density `f₀`, noise sd `s`; at the parameter value `p` density `f_p`, noise sd `s_p`
(`s_p = 0 ↔ s = 0`), `∫f_p²/f₀ < ∞`; `R_p = r_p ⊕ r_n`, `r_p = f_p/f₀ - 1`, `r_n = s_p²/s² - 1`; `E_p = ΠR_pΠ` with matrix
`Emat_57g = Σ₀^{-1/2}M[R_p]Σ₀^{-1/2}` in the basis `φ`; `P_p = N(0,Σ_p)`, `P₀ = N(0,Σ₀)`; `λ_i` the eigenvalues of `I + E_p`.
Main statement `lem_tr_kl_paper_57g`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace MLEJets.TrR57g

open MeasureTheory ProbabilityTheory InformationTheory Matrix GaussianLean GaussianLean.Density MLEJets.TraceR56g
open scoped InnerProductSpace

variable {d n : ℕ}

/-- The matrix of `ΠGΠ` in the basis `φ`: `Σ₀^{-1/2}M[G]Σ₀^{-1/2}`. -/
def Emat_57g (f₀ : EuclideanSpace ℝ (Fin d) → ℝ) (s : ℝ) (t : Fin n → EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (c : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  invSqrt (Sig0_57g f₀ s t) * Mmat_57g f₀ s t g c * invSqrt (Sig0_57g f₀ s t)

/-- `r_p = f_p/f₀ - 1`. -/
def rp_57g (f₀ fp : EuclideanSpace ℝ (Fin d) → ℝ) (ω : EuclideanSpace ℝ (Fin d)) : ℝ := fp ω / f₀ ω - 1

/-- `r_n = σ_ε²(p)/σ_ε² - 1`. -/
def rn_57g (s sp : ℝ) : ℝ := sp ^ 2 / s ^ 2 - 1

lemma Emat_isHermitian_57g (f₀ : EuclideanSpace ℝ (Fin d) → ℝ) (s : ℝ) (t : Fin n → EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (c : ℝ) : (1 + Emat_57g f₀ s t g c).IsHermitian := by
  rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, Emat_57g]
  simp only [transpose_add, transpose_one, transpose_mul, transpose_invSqrt, Mmat_transpose_57g, Matrix.mul_assoc]

/-- The eigenvalues `λ₁,…,λₙ` of `I + E_p`. -/
def lam_57g (f₀ : EuclideanSpace ℝ (Fin d) → ℝ) (s : ℝ) (t : Fin n → EuclideanSpace ℝ (Fin d))
    (fp : EuclideanSpace ℝ (Fin d) → ℝ) (sp : ℝ) : Fin n → ℝ :=
  (Emat_isHermitian_57g f₀ s t (rp_57g f₀ fp) (rn_57g s sp)).eigenvalues

/-- `ψ(x) = log(1+x) - x/(1+x)`. -/
def psi_57g (x : ℝ) : ℝ := Real.log (1 + x) - x / (1 + x)

section Sig

variable {f₀ fp : EuclideanSpace ℝ (Fin d) → ℝ} {s sp : ℝ} {t : Fin n → EuclideanSpace ℝ (Fin d)}

lemma symb_rp_57g (hf : Dens_57g f₀) (hfp : Dens_57g fp) (h2 : Integrable fun ω => fp ω ^ 2 / f₀ ω) :
    Symb_57g f₀ (rp_57g f₀ fp) := by
  refine ⟨(hfp.measurable.div hf.measurable).sub_const 1, fun ω => by simp only [rp_57g, hf.even, hfp.even], ?_⟩
  refine ((h2.sub (hfp.integrable.const_mul 2)).add hf.integrable).congr (Filter.Eventually.of_forall fun ω => ?_)
  have := (hf.pos ω).ne'
  simp only [Pi.add_apply, Pi.sub_apply, rp_57g]; field_simp; ring

/-- **`Σ_p = M[1+R_p] = Σ₀ + M[R_p]`.** -/
lemma Sigp_eq_57g (hf : Dens_57g f₀) (hfp : Dens_57g fp) (hs : s = 0 ↔ sp = 0) :
    Sig0_57g fp sp t = Sig0_57g f₀ s t + Mmat_57g f₀ s t (rp_57g f₀ fp) (rn_57g s sp) := by
  have e1 : specCov volume t (fun ω => rp_57g f₀ fp ω * f₀ ω) = specCov volume t fp - specCov volume t f₀ := by
    ext j k
    simp only [specCov, Matrix.sub_apply, of_apply]
    have hc := fun {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : Integrable u) =>
      (integrable_mul_cos' hu (t j - t k)).congr (Filter.Eventually.of_forall fun ω => mul_comm _ _)
    rw [← integral_sub (hc hfp.integrable) (hc hf.integrable)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    have := (hf.pos ω).ne'
    simp only [rp_57g]; field_simp
  have e2 : rn_57g s sp * s ^ 2 = sp ^ 2 - s ^ 2 := by
    by_cases h0 : s = 0
    · simp [h0, hs.1 h0]
    · unfold rn_57g; field_simp
  rw [Sig0_57g, Sig0_57g, Mmat_57g, e1, e2, sub_smul]; abel

/-- **`Σ₀^{-1/2}Σ_pΣ₀^{-1/2} = I + E_p`.** -/
lemma whiten_Sigp_57g (hf : Dens_57g f₀) (hfp : Dens_57g fp) (hs : s = 0 ↔ sp = 0) (ht : GoodPts_57g s t) :
    invSqrt (Sig0_57g f₀ s t) * Sig0_57g fp sp t * (invSqrt (Sig0_57g f₀ s t))ᵀ =
      1 + Emat_57g f₀ s t (rp_57g f₀ fp) (rn_57g s sp) := by
  rw [Sigp_eq_57g hf hfp hs, Matrix.mul_add, Matrix.add_mul, invSqrt_whiten (Sig0_posDef_57g hf ht), transpose_invSqrt]
  rfl

lemma goodPts_p_57g (hs : s = 0 ↔ sp = 0) (ht : GoodPts_57g s t) : GoodPts_57g sp t :=
  ht.imp (fun h h' => h (hs.2 h')) id

end Sig

/-! ### Matrix part -/

/-- Diagonalisation of the whitened covariance. -/
lemma diag_whiten_57g {S₀ Sp A : Matrix (Fin n) (Fin n) ℝ} (h₀ : S₀.PosDef) (hSp : Sp.PosDef) (hA : A.IsHermitian)
    (hAe : invSqrt S₀ * Sp * (invSqrt S₀)ᵀ = A) :
    (∀ i, 0 < hA.eigenvalues i) ∧
    (∃ B : Matrix (Fin n) (Fin n) ℝ, IsUnit B ∧ B * S₀ * Bᵀ = 1 ∧ B * Sp * Bᵀ = diagonal hA.eigenvalues) ∧
    A.det = ∏ i, hA.eigenvalues i ∧ (A⁻¹).trace = ∑ i, (hA.eigenvalues i)⁻¹ ∧
    ((A - 1) * (A - 1)).trace = ∑ i, (hA.eigenvalues i - 1) ^ 2 := by
  have hAp : A.PosDef := hAe ▸ posDef_congr hSp (isUnit_det_invSqrt h₀)
  have hpos : ∀ i, 0 < hA.eigenvalues i := fun i => hAp.eigenvalues_pos i
  obtain ⟨hEq, hV⟩ := real_spectral A hA
  set V : Matrix (Fin n) (Fin n) ℝ := (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  have hVV : V * Vᵀ = 1 := mul_eq_one_comm.mp hV
  have hd : Vᵀ * A * V = diagonal hA.eigenvalues := by
    conv_lhs => rw [hEq]
    calc Vᵀ * (V * diagonal hA.eigenvalues * Vᵀ) * V = (Vᵀ * V) * diagonal hA.eigenvalues * (Vᵀ * V) := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [hV, Matrix.one_mul, Matrix.mul_one]
  have hAV : A = V * diagonal hA.eigenvalues * Vᵀ := hEq
  refine ⟨hpos, ⟨Vᵀ * invSqrt S₀, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · refine IsUnit.mul ?_ ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_det_invSqrt h₀))
    exact IsUnit.of_mul_eq_one _ hV
  · calc Vᵀ * invSqrt S₀ * S₀ * (Vᵀ * invSqrt S₀)ᵀ = Vᵀ * (invSqrt S₀ * S₀ * (invSqrt S₀)ᵀ) * V := by
          simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
      _ = 1 := by rw [invSqrt_whiten h₀, Matrix.mul_one, hV]
  · calc Vᵀ * invSqrt S₀ * Sp * (Vᵀ * invSqrt S₀)ᵀ = Vᵀ * (invSqrt S₀ * Sp * (invSqrt S₀)ᵀ) * V := by
          simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
      _ = _ := by rw [hAe, hd]
  · simpa using hA.det_eq_prod_eigenvalues
  · have hinv : A⁻¹ = V * diagonal (fun i => (hA.eigenvalues i)⁻¹) * Vᵀ := by
      refine Matrix.inv_eq_right_inv ?_
      refine (congrArg (· * (V * diagonal (fun i => (hA.eigenvalues i)⁻¹) * Vᵀ)) hAV).trans ?_
      calc V * diagonal hA.eigenvalues * Vᵀ * (V * diagonal (fun i => (hA.eigenvalues i)⁻¹) * Vᵀ) =
            V * (diagonal hA.eigenvalues * (Vᵀ * V) * diagonal (fun i => (hA.eigenvalues i)⁻¹)) * Vᵀ := by
              simp only [Matrix.mul_assoc]
        _ = 1 := by
            rw [hV, Matrix.mul_one, diagonal_mul_diagonal]
            simp only [mul_inv_cancel₀ (hpos _).ne', diagonal_one, Matrix.mul_one, hVV]
    rw [hinv, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hV, Matrix.one_mul, trace_diagonal]
  · have h1 : A - 1 = V * diagonal (fun i => hA.eigenvalues i - 1) * Vᵀ := by
      have : diagonal (fun i => hA.eigenvalues i - 1) = diagonal hA.eigenvalues - 1 := by
        rw [← diagonal_one, diagonal_sub]
      rw [this, Matrix.mul_sub, Matrix.sub_mul, ← hAV, Matrix.mul_one, hVV]
    rw [h1]
    calc (V * diagonal (fun i => hA.eigenvalues i - 1) * Vᵀ * (V * diagonal (fun i => hA.eigenvalues i - 1) * Vᵀ)).trace =
          (V * (diagonal (fun i => hA.eigenvalues i - 1) * (Vᵀ * V) * diagonal (fun i => hA.eigenvalues i - 1)) * Vᵀ).trace := by
            simp only [Matrix.mul_assoc]
      _ = _ := by
          rw [hV, Matrix.mul_one, diagonal_mul_diagonal, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hV, Matrix.one_mul,
            trace_diagonal]
          exact Finset.sum_congr rfl fun i _ => by ring

/-- **`lem:tr-kl`.** -/
theorem lem_tr_kl_paper_57g :
    -- identities, for every design, truth and parameter value
    (∀ (d n : ℕ) (f₀ fp : EuclideanSpace ℝ (Fin d) → ℝ) (s sp : ℝ) (t : Fin n → EuclideanSpace ℝ (Fin d)),
      Dens_57g f₀ → Dens_57g fp → (Integrable fun ω => fp ω ^ 2 / f₀ ω) → (s = 0 ↔ sp = 0) → GoodPts_57g s t →
      let P₀ := multivariateGaussian 0 (Sig0_57g f₀ s t)
      let Pp := multivariateGaussian 0 (Sig0_57g fp sp t)
      let Ep := Emat_57g f₀ s t (rp_57g f₀ fp) (rn_57g s sp)
      let Np := Ep * (1 + Ep)⁻¹
      let lam := lam_57g f₀ s t fp sp
      let K := (1 / 2) * ∑ i, psi_57g (lam i - 1)
      -- `E_p = ΠR_pΠ`: `Ep` is its matrix in the basis `φ`; `Σ₀^{-1/2}Σ_pΣ₀^{-1/2} = I + E_p`; `λ_i > 0`
      (∀ i j, ⟪phi_57g f₀ s t i, cmp_57g f₀ s t (rp_57g f₀ fp) (rn_57g s sp) (phi_57g f₀ s t j)⟫_ℂ = (Ep i j : ℂ)) ∧
      invSqrt (Sig0_57g f₀ s t) * Sig0_57g fp sp t * invSqrt (Sig0_57g f₀ s t) = 1 + Ep ∧
      (∀ i, 0 < lam i) ∧
      -- `Z = Σ₀^{-1/2}Y ~ N(0,I_n)` under `P₀`
      P₀.map (toEuclideanCLM (𝕜 := ℝ) (invSqrt (Sig0_57g f₀ s t))) = multivariateGaussian 0 1 ∧
      -- `log(dP_p/dP₀) = ½{ZᵀN_pZ - tr N_p} - ½∑ψ(λ_i - 1)`, `Z = Σ₀^{-1/2}Y`
      (∀ᵐ y ∂P₀, Real.log (Pp.rnDeriv P₀ y).toReal =
        (1 / 2) * ((invSqrt (Sig0_57g f₀ s t) *ᵥ y.ofLp) ⬝ᵥ (Np *ᵥ (invSqrt (Sig0_57g f₀ s t) *ᵥ y.ofLp)) - Np.trace) - K) ∧
      -- the divergence of `P₀` from `P_p`, and of `P_p` from `P₀`
      klDiv P₀ Pp ≠ ⊤ ∧ (klDiv P₀ Pp).toReal = K ∧
      K = (1 / 2) * ∑ i, (Real.log (lam i) - 1 + (lam i)⁻¹) ∧
      klDiv Pp P₀ ≠ ⊤ ∧ (klDiv Pp P₀).toReal = (1 / 2) * ∑ i, (lam i - 1 - Real.log (lam i)) ∧
      -- `‖E_p‖²_HS = ∑(λ_i - 1)² = tr(ΠR_pΠR_pΠ)`
      HasHS_56g (cmp_57g f₀ s t (rp_57g f₀ fp) (rn_57g s sp)) (∑ i, (lam i - 1) ^ 2) ∧
      HasTr_56g (cmp_57g f₀ s t (rp_57g f₀ fp) (rn_57g s sp) ∘L cmp_57g f₀ s t (rp_57g f₀ fp) (rn_57g s sp))
        ((∑ i, (lam i - 1) ^ 2 : ℝ) : ℂ)) ∧
    -- both divergences are comparable with `‖E_p‖²_HS`; `c`, `C` depend only on `c₀`, `C₀`
    (∀ c₀ C₀ : ℝ, 0 < c₀ → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ (d n : ℕ) (f₀ fp : EuclideanSpace ℝ (Fin d) → ℝ) (s sp : ℝ) (t : Fin n → EuclideanSpace ℝ (Fin d)),
      Dens_57g f₀ → Dens_57g fp → (Integrable fun ω => fp ω ^ 2 / f₀ ω) → (s = 0 ↔ sp = 0) → GoodPts_57g s t →
      (∀ i, c₀ ≤ lam_57g f₀ s t fp sp i ∧ lam_57g f₀ s t fp sp i ≤ C₀) →
      ∀ T : ℝ, HasHS_56g (cmp_57g f₀ s t (rp_57g f₀ fp) (rn_57g s sp)) T →
        (c * T ≤ (klDiv (multivariateGaussian 0 (Sig0_57g f₀ s t)) (multivariateGaussian 0 (Sig0_57g fp sp t))).toReal ∧
          (klDiv (multivariateGaussian 0 (Sig0_57g f₀ s t)) (multivariateGaussian 0 (Sig0_57g fp sp t))).toReal ≤ C * T) ∧
        (c * T ≤ (klDiv (multivariateGaussian 0 (Sig0_57g fp sp t)) (multivariateGaussian 0 (Sig0_57g f₀ s t))).toReal ∧
          (klDiv (multivariateGaussian 0 (Sig0_57g fp sp t)) (multivariateGaussian 0 (Sig0_57g f₀ s t))).toReal ≤ C * T)) ∧
    -- `E(ZᵀNZ - tr N)² = 2‖N‖²_HS`, `N` real symmetric, `Z ~ N(0,I_n)`
    (∀ (n : ℕ) (N : Matrix (Fin n) (Fin n) ℝ), Nᵀ = N →
      ∫ z, (z.ofLp ⬝ᵥ (N *ᵥ z.ofLp) - N.trace) ^ 2 ∂(multivariateGaussian 0 (1 : Matrix (Fin n) (Fin n) ℝ)) =
        2 * ∑ i, ∑ j, N i j ^ 2) := by
  have hbasic : ∀ (d n : ℕ) (f₀ fp : EuclideanSpace ℝ (Fin d) → ℝ) (s sp : ℝ) (t : Fin n → EuclideanSpace ℝ (Fin d)),
      Dens_57g f₀ → Dens_57g fp → (Integrable fun ω => fp ω ^ 2 / f₀ ω) → (s = 0 ↔ sp = 0) → GoodPts_57g s t →
      HasHS_56g (cmp_57g f₀ s t (rp_57g f₀ fp) (rn_57g s sp)) (∑ i, (lam_57g f₀ s t fp sp i - 1) ^ 2) ∧
      ((Sig0_57g f₀ s t)⁻¹ * Mmat_57g f₀ s t (rp_57g f₀ fp) (rn_57g s sp) * (Sig0_57g f₀ s t)⁻¹ *
        Mmat_57g f₀ s t (rp_57g f₀ fp) (rn_57g s sp)).trace = ∑ i, (lam_57g f₀ s t fp sp i - 1) ^ 2 := by
    intro d n f₀ fp s sp t hf hfp h2 hs ht
    have hr := symb_rp_57g hf hfp h2
    have hS0 := Sig0_posDef_57g hf ht
    have hSp := Sig0_posDef_57g hfp (goodPts_p_57g hs ht)
    obtain ⟨_, _, _, _, h5⟩ := diag_whiten_57g hS0 hSp
      (Emat_isHermitian_57g f₀ s t (rp_57g f₀ fp) (rn_57g s sp)) (whiten_Sigp_57g hf hfp hs ht)
    have e : ((Sig0_57g f₀ s t)⁻¹ * Mmat_57g f₀ s t (rp_57g f₀ fp) (rn_57g s sp) * (Sig0_57g f₀ s t)⁻¹ *
        Mmat_57g f₀ s t (rp_57g f₀ fp) (rn_57g s sp)).trace = ∑ i, (lam_57g f₀ s t fp sp i - 1) ^ 2 := by
      rw [trace_whiten₂ (invSqrt_whiten hS0), transpose_invSqrt]
      rw [add_sub_cancel_left] at h5
      exact h5
    exact ⟨e ▸ hasHS_cmp_57g hf ht hr _, e⟩
  refine ⟨?_, ?_, ?_⟩
  · intro d n f₀ fp s sp t hf hfp h2 hs ht P₀ Pp Ep Np lam K
    have hr := symb_rp_57g hf hfp h2
    have hS0 := Sig0_posDef_57g hf ht
    have hSp := Sig0_posDef_57g hfp (goodPts_p_57g hs ht)
    have hw := whiten_Sigp_57g hf hfp hs ht
    have hH := Emat_isHermitian_57g f₀ s t (rp_57g f₀ fp) (rn_57g s sp)
    obtain ⟨h1, ⟨B, hB, hB0, hB1⟩, h3, h4, _⟩ := diag_whiten_57g hS0 hSp hH hw
    have hKeq : K = (1 / 2) * ∑ i, (Real.log (lam i) - 1 + (lam i)⁻¹) := by
      simp only [K, psi_57g]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      have : lam i ≠ 0 := (h1 i).ne'
      rw [add_sub_cancel, sub_div, div_self this, one_div]; ring
    obtain ⟨hHS, htr⟩ := hbasic d n f₀ fp s sp t hf hfp h2 hs ht
    refine ⟨inner_phi_cmp_57g hf ht hr _, by simpa only [transpose_invSqrt] using hw, h1,
      by rw [map_multivariateGaussian _ _ hS0.posSemidef, invSqrt_whiten hS0], ?_,
      AsymptoticStats.klDiv_multivariateGaussian_ne_top _ _ hSp hS0, ?_, hKeq,
      AsymptoticStats.klDiv_multivariateGaussian_ne_top _ _ hS0 hSp, ?_, hHS, ?_⟩
    · filter_upwards [rnDeriv_multivariateGaussian hS0 hSp] with y hy
      rw [hy, ENNReal.toReal_ofReal (div_pos (mvGaussianPDFReal_pos hSp y) (mvGaussianPDFReal_pos hS0 y)).le,
        log_mvGaussianPDFReal_ratio hS0 hSp (invSqrt_whiten hS0), hw]
      simp only [add_sub_cancel_left]
      have hAu : IsUnit (1 + Ep).det := by
        rw [h3]; exact isUnit_iff_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun i _ => (h1 i).ne')
      have hN : Np.trace = ∑ i, (1 - (lam i)⁻¹) := by
        have : Np = 1 - (1 + Ep)⁻¹ := by
          have h := Matrix.mul_nonsing_inv _ hAu
          rw [Matrix.add_mul, Matrix.one_mul] at h
          exact eq_sub_of_add_eq' h
        rw [this, trace_sub, trace_one, h4, Finset.sum_sub_distrib]; simp [lam, lam_57g]
      have hK2 : K = (1 / 2) * (Real.log (1 + Ep).det - Np.trace) := by
        rw [hKeq, h3, Real.log_prod fun i _ => (h1 i).ne', hN, ← Finset.sum_sub_distrib]
        congr 1; exact Finset.sum_congr rfl fun i _ => by simp only [lam, lam_57g]; ring
      rw [hK2]
    · rw [hKeq, klDiv_multivariateGaussian_reverse _ _ B hS0 hSp hB _ h1 hB0 hB1]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by rw [Real.log_inv]; simp only [lam, lam_57g]; ring
    · have hl' : B * Sig0_57g fp sp t * Bᵀ = diagonal fun i => ((Real.toNNReal (lam i) : NNReal) : ℝ) := by
        rw [hB1]; congr 1; funext i; exact (Real.coe_toNNReal _ (h1 i).le).symm
      rw [klDiv_multivariateGaussian _ _ B hS0.posSemidef hSp.posSemidef hB _ (fun i => (Real.toNNReal_pos.2 (h1 i)).ne') hB0 hl']
      congr 1
      exact Finset.sum_congr rfl fun i _ => by
        have : ((Real.toNNReal (lam i) : NNReal) : ℝ) = lam i := Real.coe_toNNReal _ (h1 i).le
        change ((Real.toNNReal (lam i) : NNReal) : ℝ) - 1 - Real.log ((Real.toNNReal (lam i) : NNReal) : ℝ) = _
        rw [this]
    · rw [← htr]; exact hasTr_cmp_cmp_57g hf hr hr _ _
  · intro c₀ C₀ hc₀
    set b := max C₀ c₀
    have hb : 0 < b := lt_of_lt_of_le hc₀ (le_max_right _ _)
    set u1 := (1 / 2 : ℝ) / (Real.sqrt b + 1) ^ 2
    set u2 := (1 / 2 : ℝ) / (b ^ 2 * (Real.sqrt c₀⁻¹ + 1) ^ 2)
    set w1 := (1 / 2 : ℝ) / c₀
    set w2 := (1 / 2 : ℝ) / (c₀ ^ 2 * b⁻¹)
    have hu1 : 0 < u1 := by positivity
    have hu2 : 0 < u2 := by positivity
    have hw1 : 0 < w1 := by positivity
    have hw2 : 0 < w2 := by positivity
    refine ⟨min u1 u2, max w1 w2, lt_min hu1 hu2, lt_max_of_lt_left hw1, ?_⟩
    intro d n f₀ fp s sp t hf hfp h2 hs ht hlam T hT
    have hS0 := Sig0_posDef_57g hf ht
    have hSp := Sig0_posDef_57g hfp (goodPts_p_57g hs ht)
    obtain ⟨_, ⟨B, hB, hB0, hB1⟩, _, _, _⟩ := diag_whiten_57g hS0 hSp
      (Emat_isHermitian_57g f₀ s t (rp_57g f₀ fp) (rn_57g s sp)) (whiten_Sigp_57g hf hfp hs ht)
    have hTe : T = ∑ i, (lam_57g f₀ s t fp sp i - 1) ^ 2 := by
      have h := (hbasic d n f₀ fp s sp t hf hfp h2 hs ht).1
      exact le_antisymm (HasHS_le_56g hT h fun _ => le_rfl) (HasHS_le_56g h hT fun _ => le_rfl)
    have hT0 : 0 ≤ T := hTe ▸ Finset.sum_nonneg fun _ _ => sq_nonneg _
    obtain ⟨k1, k2, k3, k4⟩ := klDiv_multivariateGaussian_comparable _ _ B hS0 hSp hB (lam_57g f₀ s t fp sp) hc₀
      (fun i => ⟨(hlam i).1, (hlam i).2.trans (le_max_left C₀ c₀)⟩) hB0 hB1
    rw [← hTe] at k1 k2 k3 k4
    refine ⟨⟨le_trans ?_ k3, k4.trans ?_⟩, ⟨le_trans ?_ k1, k2.trans ?_⟩⟩
    · rw [mul_div_right_comm]; exact mul_le_mul_of_nonneg_right (min_le_right _ _) hT0
    · rw [mul_div_right_comm]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) hT0
    · rw [mul_div_right_comm]; exact mul_le_mul_of_nonneg_right (min_le_left _ _) hT0
    · rw [mul_div_right_comm]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) hT0
  · intro n N hN
    have h := AsymptoticStats.integral_quadForm_mul (1 : Matrix (Fin n) (Fin n) ℝ) N N PosSemidef.one hN hN
    simp only [Matrix.mul_one] at h
    have e : (N * N).trace = ∑ i, ∑ j, N i j ^ 2 := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [← congrFun (congrFun hN j) i, transpose_apply, sq]
    rw [← e, ← h]
    exact integral_congr_ae (Filter.Eventually.of_forall fun z => by simp only [quadForm]; ring)


end MLEJets.TrR57g
