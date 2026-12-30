import MLEJets.Bridge.GdLemBesselPaper_57g
import MLEJets.Bridge.LemTrKlPaper_57g

/-!
# `lem:tr-rep`, paper form

Paper: `supp/tool_trace.tex`, Lemma `lem:tr-rep`. Setting: `TrSetting_57g`, any design, with or without noise.
(a) `lem_tr_rep_a_paper_57g`: the `v_k` are independent with Gram matrix `Σ₀`; `M[G]_{kl} = ⟨Gv_k,v_l⟩ = ∫e^{i⟨t_k-t_l,ω⟩}gf₀ + cσ_ε²δ_{kl}`;
`φ` is an orthonormal basis of `V`; `Σ₀^{-1/2}M[G]Σ₀^{-1/2}` is the matrix of `ΠGΠ` in it; the two trace identities;
`Σ_p = Σ₀^{1/2}(I+E_p)Σ₀^{1/2}`. (Mathlib's `⟪x,y⟫` is the paper's `⟨y,x⟩`.) `r_n` is used only when `σ_ε ≠ 0`: for `s = 0` the
second component of `V` is `0` and `Σ_p` has no noise term.
(b) `lem_tr_rep_b_paper_57g`: `I_{n,ij} = ½tr(ΠS_iΠS_j)`, `S_a = s_a ⊕ 0`, `S_ε = 0 ⊕ σ_ε^{-2}I`, `I_n` the Fisher information.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace MLEJets.TrR57g

open MeasureTheory ProbabilityTheory Matrix GaussianLean MLEJets.TraceR56g
open scoped InnerProductSpace ComplexConjugate MatrixOrder Matrix.Norms.L2Operator

variable {d n q : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

lemma act_obs_57g {f₀ : E → ℝ} {s : ℝ} {t : Fin n → E} (hf : Dens_57g f₀) {g : E → ℝ} (hg : Symb_57g f₀ g) (c : ℝ)
    (k : Fin n) : act_57g f₀ g c (obs_57g f₀ s t k) = Gobs_57g f₀ s t g c k := by
  have h := act_sum_57g (s := s) (t := t) hf hg c (Pi.single k 1)
  have e : ∀ w : Fin n → HE_57g f₀ n, ∑ j, (Pi.single k (1 : ℂ) : Fin n → ℂ) j • w j = w k := fun w => by
    rw [Finset.sum_eq_single k (fun j _ hj => by simp [hj]) (by simp)]; simp
  rwa [e, e] at h

/-- `Σ_p = Σ₀ + M[R_p]`; `σ_ε(p)` may vanish. -/
lemma Sigp_eq'_57g {f₀ fp : E → ℝ} {s sp : ℝ} {t : Fin n → E} (hf : Dens_57g f₀) (hfp : Dens_57g fp)
    (hs : s = 0 → sp = 0) : Sig0_57g fp sp t = Sig0_57g f₀ s t + Mmat_57g f₀ s t (rp_57g f₀ fp) (rn_57g s sp) := by
  have e1 := Sigp_eq_57g (s := 0) (sp := 0) (t := t) hf hfp Iff.rfl
  have e2 : rn_57g s sp * s ^ 2 = sp ^ 2 - s ^ 2 := by
    by_cases h0 : s = 0
    · simp [h0, hs h0]
    · unfold rn_57g; field_simp
  have e3 : specCov volume t fp = specCov volume t f₀ + specCov volume t (fun ω => rp_57g f₀ fp ω * f₀ ω) := by
    simpa [Sig0_57g, Mmat_57g] using e1
  rw [Sig0_57g, Sig0_57g, Mmat_57g, e2, e3, sub_smul]; abel

/-- **`lem:tr-rep`(a).** -/
theorem lem_tr_rep_a_paper_57g {f₀ : EuclideanSpace ℝ (Fin d) → ℝ} {s : ℝ} {t : Fin n → EuclideanSpace ℝ (Fin d)}
    (hf : Dens_57g f₀) (ht : GoodPts_57g s t) :
    -- the `v_k` are independent, with Gram matrix `Σ₀`, positive definite
    LinearIndependent ℂ (obs_57g f₀ s t) ∧
    (∀ k l, ⟪obs_57g f₀ s t l, obs_57g f₀ s t k⟫_ℂ = (Sig0_57g f₀ s t k l : ℂ)) ∧ (Sig0_57g f₀ s t).PosDef ∧
    -- `φ_i = ∑_k(Σ₀^{-1/2})_{ik}v_k` is an orthonormal basis of `V`
    IsONB_57g f₀ s t (phi_57g f₀ s t) ∧
    (∀ (g : E → ℝ) (c : ℝ), Symb_57g f₀ g →
      -- `M[G]_{kl} = ⟨Gv_k,v_l⟩ = ∫e^{i⟨t_k-t_l,ω⟩}g f₀ + cσ_ε²δ_{kl}`
      (∀ k l, ⟪obs_57g f₀ s t l, act_57g f₀ g c (obs_57g f₀ s t k)⟫_ℂ = (Mmat_57g f₀ s t g c k l : ℂ) ∧
        (Mmat_57g f₀ s t g c k l : ℂ) = (∫ ω, Complex.exp (Complex.I * (⟪t k - t l, ω⟫_ℝ : ℂ)) * ((g ω * f₀ ω : ℝ) : ℂ)) +
          (if k = l then ((c * s ^ 2 : ℝ) : ℂ) else 0)) ∧
      -- the matrix of `ΠGΠ` in the basis `φ`
      (∀ x, cmp_57g f₀ s t g c x = Pi_57g f₀ s t (act_57g f₀ g c (Pi_57g f₀ s t x))) ∧
      (∀ i j, ⟪phi_57g f₀ s t i, cmp_57g f₀ s t g c (phi_57g f₀ s t j)⟫_ℂ =
        ((invSqrt (Sig0_57g f₀ s t) * Mmat_57g f₀ s t g c * invSqrt (Sig0_57g f₀ s t)) i j : ℂ)) ∧
      -- `tr(Σ₀⁻¹M[G]) = tr(ΠGΠ)`, `tr(Σ₀⁻¹M[G]Σ₀⁻¹M[G']) = tr(ΠGΠ·ΠG'Π)`
      HasTr_56g (cmp_57g f₀ s t g c) (((Sig0_57g f₀ s t)⁻¹ * Mmat_57g f₀ s t g c).trace : ℝ) ∧
      ∀ (g' : E → ℝ) (c' : ℝ), Symb_57g f₀ g' → HasTr_56g (cmp_57g f₀ s t g c ∘L cmp_57g f₀ s t g' c')
        (((Sig0_57g f₀ s t)⁻¹ * Mmat_57g f₀ s t g c * (Sig0_57g f₀ s t)⁻¹ * Mmat_57g f₀ s t g' c').trace : ℝ)) ∧
    -- `Σ_p = Σ₀^{1/2}(I+E_p)Σ₀^{1/2}`; `Ep` is the matrix of `E_p = ΠR_pΠ` in `φ`
    (∀ (fp : E → ℝ) (sp : ℝ), Dens_57g fp → (s = 0 → sp = 0) →
      Sig0_57g fp sp t = CFC.sqrt (Sig0_57g f₀ s t) * (1 + Emat_57g f₀ s t (rp_57g f₀ fp) (rn_57g s sp)) *
        CFC.sqrt (Sig0_57g f₀ s t) ∧
      ((Integrable fun ω => fp ω ^ 2 / f₀ ω) → ∀ i j,
        ⟪phi_57g f₀ s t i, cmp_57g f₀ s t (rp_57g f₀ fp) (rn_57g s sp) (phi_57g f₀ s t j)⟫_ℂ =
          (Emat_57g f₀ s t (rp_57g f₀ fp) (rn_57g s sp) i j : ℂ))) := by
  have hS := Sig0_posDef_57g hf ht
  have hsym : ∀ k l, Sig0_57g f₀ s t l k = Sig0_57g f₀ s t k l := fun k l =>
    congrFun (congrFun (Sig0_transpose_57g (f₀ := f₀) (s := s) (t := t)) k) l
  refine ⟨?_, fun k l => by rw [gram_obs_57g hf, hsym], hS, phi_isONB_57g hf ht, ?_, ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro a ha
    -- `Σ₀ ā = 0`
    have h2 : ∀ l, ∑ k, (Sig0_57g f₀ s t l k : ℂ) * a k = 0 := fun l => by
      have h := congrArg (fun x => ⟪obs_57g f₀ s t l, x⟫_ℂ) ha
      simp only [inner_sum, inner_smul_right, gram_obs_57g hf, inner_zero_right] at h
      rw [← h]; exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    intro p
    have h3 : ∑ l, (((Sig0_57g f₀ s t)⁻¹ p l : ℝ) : ℂ) * ∑ k, (Sig0_57g f₀ s t l k : ℂ) * a k = a p := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      have h4 : ∀ k, ∑ l, (((Sig0_57g f₀ s t)⁻¹ p l : ℝ) : ℂ) * ((Sig0_57g f₀ s t l k : ℂ) * a k) =
          (if p = k then (1 : ℂ) else 0) * a k := fun k => by
        have h := congrFun (congrFun (Matrix.nonsing_inv_mul _ (Sig0_unit_57g hf ht)) p) k
        rw [Matrix.mul_apply, Matrix.one_apply] at h
        have h5 := congrArg (fun r : ℝ => (r : ℂ)) h
        push_cast at h5
        have h6 : ((if p = k then (1 : ℝ) else 0 : ℝ) : ℂ) = if p = k then (1 : ℂ) else 0 := by split_ifs <;> simp
        rw [← h6, ← h5, Finset.sum_mul]
        exact Finset.sum_congr rfl fun l _ => by ring
      rw [Finset.sum_congr rfl fun k _ => h4 k]; simp
    rw [← h3]; simp [h2]
  · intro g c hg
    have hMs : ∀ k l, Mmat_57g f₀ s t g c l k = Mmat_57g f₀ s t g c k l := fun k l =>
      congrFun (congrFun (Mmat_transpose_57g (f₀ := f₀) (s := s) (t := t) g c) k) l
    refine ⟨fun k l => ⟨by rw [act_obs_57g hf hg, inner_obs_Gobs_57g hf hg, hMs], ?_⟩,
      cmp_apply_57g hf ht hg c, inner_phi_cmp_57g hf ht hg c, hasTr_cmp_57g hf hg c,
      fun g' c' hg' => hasTr_cmp_cmp_57g hf hg hg' c c'⟩
    have h := integral_even_ek_57g (t := t) (symb_integrable_57g hf hg) (fun ω => by simp only [hg.even, hf.even]) l k
    have e : (specCov volume t (fun ω => g ω * f₀ ω) k l : ℂ) =
        ∫ ω, Complex.exp (Complex.I * (⟪t k - t l, ω⟫_ℝ : ℂ)) * ((g ω * f₀ ω : ℝ) : ℂ) := by
      rw [specCov_comm, ← h]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
      have h1 : conj (ek_57g t l ω) * ek_57g t k ω = Complex.exp (Complex.I * (⟪t k - t l, ω⟫_ℝ : ℂ)) := by
        unfold ek_57g
        rw [← Complex.exp_conj, ← Complex.exp_add]
        congr 1
        simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, inner_sub_left]
        push_cast; ring
      simp only [h1]; ring
    rw [← e]
    simp only [Mmat_57g, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs <;> push_cast <;> ring
  · intro fp sp hfp hs
    refine ⟨?_, fun h2 => inner_phi_cmp_57g hf ht (symb_rp_57g hf hfp h2) _⟩
    have hu := isUnit_det_sqrt hS
    have hR := cfcSqrt_mul_cfcSqrt hS
    rw [Sigp_eq'_57g hf hfp hs, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hR, Emat_57g, invSqrt]
    congr 1
    calc Mmat_57g f₀ s t (rp_57g f₀ fp) (rn_57g s sp) =
          (CFC.sqrt (Sig0_57g f₀ s t) * (CFC.sqrt (Sig0_57g f₀ s t))⁻¹) * Mmat_57g f₀ s t (rp_57g f₀ fp) (rn_57g s sp) *
            ((CFC.sqrt (Sig0_57g f₀ s t))⁻¹ * CFC.sqrt (Sig0_57g f₀ s t)) := by
          rw [Matrix.mul_nonsing_inv _ hu, Matrix.nonsing_inv_mul _ hu, Matrix.one_mul, Matrix.mul_one]
      _ = _ := by simp only [Matrix.mul_assoc]

/-- **`lem:tr-rep`(b), `eq:infotrace`.** Index `some a`: a coordinate of the spectral density; `none`: the noise variance
`σ_ε²` (with measurement error, `s ≠ 0`). -/
theorem lem_tr_rep_b_paper_57g {fam : (Fin q → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ} {θ : Fin q → ℝ} {s : ℝ}
    {t : Fin n → EuclideanSpace ℝ (Fin d)} (h : SpecFam_57g fam θ) (ht : GoodPts_57g s t) (i j : Option (Fin q))
    (hi : i = none → s ≠ 0) (hj : j = none → s ≠ 0) :
    -- `∂_iΣ = M[S_i]`
    HasDerivAt (covCurve_57g fam θ s t i) (Mmat_57g (fam θ) s t (symS1_57g fam θ i) (symS2_57g s i)) 0 ∧
    Symb_57g (fam θ) (symS1_57g fam θ i) ∧
    ∃ T : ℝ, HasTr_56g (cmp_57g (fam θ) s t (symS1_57g fam θ i) (symS2_57g s i) ∘L
        cmp_57g (fam θ) s t (symS1_57g fam θ j) (symS2_57g s j)) (T : ℂ) ∧
      fisher_57g fam θ s t i j = 1 / 2 * T :=
  ⟨hasDerivAt_covCurve_57g h i hi, symS_symb_57g h i, _,
    hasTr_cmp_cmp_57g h.dens (symS_symb_57g h i) (symS_symb_57g h j) _ _, fisher_eq_57g h ht i j hi hj⟩

end MLEJets.TrR57g
