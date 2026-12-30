import MLEJets.Bridge.LemTrKlPaper_57g
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace MLEJets.TrR57g.RevB
open MeasureTheory ProbabilityTheory InformationTheory Matrix GaussianLean GaussianLean.Density MLEJets.TraceR56g MLEJets.TrR57g
open scoped InnerProductSpace
variable {d n : ℕ}

/-- What the lemma needs at `p`: `f_p` measurable, integrable, even (not necessarily positive); no noise at `p` if there is none at
the truth; and "`λ₁,…,λₙ > 0`" as the lemma says. The noise variance at `p` may be `0` when the truth has noise. -/
structure DensP (f₀ fp : EuclideanSpace ℝ (Fin d) → ℝ) (s sp : ℝ) (t : Fin n → EuclideanSpace ℝ (Fin d)) : Prop where
  measurable : Measurable fp
  integrable : Integrable fp
  even : ∀ ω, fp (-ω) = fp ω
  noise : s = 0 → sp = 0
  lam_pos : ∀ i, 0 < lam_57g f₀ s t fp sp i

variable {f₀ fp : EuclideanSpace ℝ (Fin d) → ℝ} {s sp : ℝ} {t : Fin n → EuclideanSpace ℝ (Fin d)}

lemma symb_gen (hf : Dens_57g f₀) (hfp : DensP f₀ fp s sp t) (h2 : Integrable fun ω => fp ω ^ 2 / f₀ ω) :
    Symb_57g f₀ (rp_57g f₀ fp) := by
  refine ⟨(hfp.measurable.div hf.measurable).sub_const 1, fun ω => by simp only [rp_57g, hf.even, hfp.even], ?_⟩
  refine ((h2.sub (hfp.integrable.const_mul 2)).add hf.integrable).congr (Filter.Eventually.of_forall fun ω => ?_)
  have := (hf.pos ω).ne'
  simp only [Pi.add_apply, Pi.sub_apply, rp_57g]; field_simp; ring

lemma sigp_gen (hf : Dens_57g f₀) (hfp : DensP f₀ fp s sp t) :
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
    · simp [h0, hfp.noise h0]
    · unfold rn_57g; field_simp
  rw [Sig0_57g, Sig0_57g, Mmat_57g, e1, e2, sub_smul]; abel

lemma whiten_gen (hf : Dens_57g f₀) (hfp : DensP f₀ fp s sp t) (ht : GoodPts_57g s t) :
    invSqrt (Sig0_57g f₀ s t) * Sig0_57g fp sp t * (invSqrt (Sig0_57g f₀ s t))ᵀ =
      1 + Emat_57g f₀ s t (rp_57g f₀ fp) (rn_57g s sp) := by
  rw [sigp_gen hf hfp, Matrix.mul_add, Matrix.add_mul, invSqrt_whiten (Sig0_posDef_57g hf ht), transpose_invSqrt]
  rfl

lemma DensP.sigp_pos (hfp : DensP f₀ fp s sp t) (hf : Dens_57g f₀) (ht : GoodPts_57g s t) :
    (Sig0_57g fp sp t).PosDef := by
  have hS0 := Sig0_posDef_57g hf ht
  have hu := isUnit_det_invSqrt hS0
  have hA : (1 + Emat_57g f₀ s t (rp_57g f₀ fp) (rn_57g s sp)).PosDef :=
    (Emat_isHermitian_57g f₀ s t _ _).posDef_iff_eigenvalues_pos.2 hfp.lam_pos
  have hw := whiten_gen hf hfp ht
  set W := invSqrt (Sig0_57g f₀ s t)
  have hWT : Wᵀ = W := transpose_invSqrt _
  have h1 := posDef_congr hA (B := W⁻¹) (by rw [det_nonsing_inv]; exact hu.ringInverse)
  rw [← hw, hWT, transpose_nonsing_inv, hWT] at h1
  convert h1 using 1
  rw [Matrix.mul_assoc W, ← Matrix.mul_assoc W⁻¹, Matrix.nonsing_inv_mul _ hu, Matrix.one_mul, Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ hu, Matrix.mul_one]

/-- The canonical hypotheses imply these. -/
lemma DensP.of (hf : Dens_57g f₀) (hfp : Dens_57g fp) (hs : s = 0 ↔ sp = 0) (ht : GoodPts_57g s t) :
    DensP f₀ fp s sp t :=
  ⟨hfp.measurable, hfp.integrable, hfp.even, hs.1, (diag_whiten_57g (Sig0_posDef_57g hf ht)
    (Sig0_posDef_57g hfp (goodPts_p_57g hs ht)) (Emat_isHermitian_57g f₀ s t _ _) (whiten_Sigp_57g hf hfp hs ht)).1⟩

/-- **`lem:tr-kl`.** -/
theorem lem_tr_kl_gen :
    -- identities, for every design, truth and parameter value
    (∀ (d n : ℕ) (f₀ fp : EuclideanSpace ℝ (Fin d) → ℝ) (s sp : ℝ) (t : Fin n → EuclideanSpace ℝ (Fin d)),
      Dens_57g f₀ → DensP f₀ fp s sp t → (Integrable fun ω => fp ω ^ 2 / f₀ ω) → GoodPts_57g s t →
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
      Dens_57g f₀ → DensP f₀ fp s sp t → (Integrable fun ω => fp ω ^ 2 / f₀ ω) → GoodPts_57g s t →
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
      Dens_57g f₀ → DensP f₀ fp s sp t → (Integrable fun ω => fp ω ^ 2 / f₀ ω) → GoodPts_57g s t →
      HasHS_56g (cmp_57g f₀ s t (rp_57g f₀ fp) (rn_57g s sp)) (∑ i, (lam_57g f₀ s t fp sp i - 1) ^ 2) ∧
      ((Sig0_57g f₀ s t)⁻¹ * Mmat_57g f₀ s t (rp_57g f₀ fp) (rn_57g s sp) * (Sig0_57g f₀ s t)⁻¹ *
        Mmat_57g f₀ s t (rp_57g f₀ fp) (rn_57g s sp)).trace = ∑ i, (lam_57g f₀ s t fp sp i - 1) ^ 2 := by
    intro d n f₀ fp s sp t hf hfp h2 ht
    have hr := symb_gen hf hfp h2
    have hS0 := Sig0_posDef_57g hf ht
    have hSp := hfp.sigp_pos hf ht
    obtain ⟨_, _, _, _, h5⟩ := diag_whiten_57g hS0 hSp
      (Emat_isHermitian_57g f₀ s t (rp_57g f₀ fp) (rn_57g s sp)) (whiten_gen hf hfp ht)
    have e : ((Sig0_57g f₀ s t)⁻¹ * Mmat_57g f₀ s t (rp_57g f₀ fp) (rn_57g s sp) * (Sig0_57g f₀ s t)⁻¹ *
        Mmat_57g f₀ s t (rp_57g f₀ fp) (rn_57g s sp)).trace = ∑ i, (lam_57g f₀ s t fp sp i - 1) ^ 2 := by
      rw [trace_whiten₂ (invSqrt_whiten hS0), transpose_invSqrt]
      rw [add_sub_cancel_left] at h5
      exact h5
    exact ⟨e ▸ hasHS_cmp_57g hf ht hr _, e⟩
  refine ⟨?_, ?_, ?_⟩
  · intro d n f₀ fp s sp t hf hfp h2 ht P₀ Pp Ep Np lam K
    have hr := symb_gen hf hfp h2
    have hS0 := Sig0_posDef_57g hf ht
    have hSp := hfp.sigp_pos hf ht
    have hw := whiten_gen hf hfp ht
    have hH := Emat_isHermitian_57g f₀ s t (rp_57g f₀ fp) (rn_57g s sp)
    obtain ⟨h1, ⟨B, hB, hB0, hB1⟩, h3, h4, _⟩ := diag_whiten_57g hS0 hSp hH hw
    have hKeq : K = (1 / 2) * ∑ i, (Real.log (lam i) - 1 + (lam i)⁻¹) := by
      simp only [K, psi_57g]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      have : lam i ≠ 0 := (h1 i).ne'
      rw [add_sub_cancel, sub_div, div_self this, one_div]; ring
    obtain ⟨hHS, htr⟩ := hbasic d n f₀ fp s sp t hf hfp h2 ht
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
    intro d n f₀ fp s sp t hf hfp h2 ht hlam T hT
    have hS0 := Sig0_posDef_57g hf ht
    have hSp := hfp.sigp_pos hf ht
    obtain ⟨_, ⟨B, hB, hB0, hB1⟩, _, _, _⟩ := diag_whiten_57g hS0 hSp
      (Emat_isHermitian_57g f₀ s t (rp_57g f₀ fp) (rn_57g s sp)) (whiten_gen hf hfp ht)
    have hTe : T = ∑ i, (lam_57g f₀ s t fp sp i - 1) ^ 2 := by
      have h := (hbasic d n f₀ fp s sp t hf hfp h2 ht).1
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


end MLEJets.TrR57g.RevB
