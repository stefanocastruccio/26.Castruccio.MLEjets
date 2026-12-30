import MLEJets.Bridge.TrSetting_57g
import MLEJets.Bridge.LemTrSigmaPaper_55e

/-!
# Orthonormal bases of `V`, the Christoffel function and the spectral measure

Setting of `TrSetting_57g`. The Christoffel function `k = christK_55e f₀ s t` (`sup{|w₁(ω)|² : w ∈ V, ‖w‖ ≤ 1}`) and the
spectral measure `μ = muT_55e f₀ s t`, `dμ = k f₀ dω`, are the objects of `lem:tr-sigma` (`LemTrSigmaPaper_55e`).
* `vNormSq_eq_57g`: `‖w_c‖²` there is the norm of `∑c_kv_k` in `L²(f₀) ⊕ ℓ²`;
* `christK_eq_57g`: `k(ω) = q(ω) = ∑_{jk}(Σ₀⁻¹)_{jk}cos⟨ω,t_j-t_k⟩ = e(ω)*Σ₀⁻¹e(ω)`;
* `integral_muT_57g`: `∫g dμ = tr(Σ₀⁻¹Σ[gf₀])`;
* `IsONB_57g φ`: `φ₁,…,φₙ` is an orthonormal basis of `V`; `christK_onb_57g`: `k(ω) = ∑_i|φ_{i,1}(ω)|²`;
  `sum_act_57g`, `sum_sq_onb_57g`: traces in any orthonormal basis of `V`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace MLEJets.TrR57g

open MeasureTheory Matrix GaussianLean GaussianLean.R1 MLEJets.TraceR56g MLEJets.TrSigmaR55e MLEJets.Wendland
open scoped InnerProductSpace ComplexConjugate ENNReal

variable {d n : ℕ} {f₀ : EuclideanSpace ℝ (Fin d) → ℝ} {s : ℝ} {t : Fin n → EuclideanSpace ℝ (Fin d)}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- `w_c = ∑_kc_kv_k ∈ V`. -/
def wv_57g (f₀ : EuclideanSpace ℝ (Fin d) → ℝ) (s : ℝ) (t : Fin n → EuclideanSpace ℝ (Fin d)) (c : Fin n → ℂ) :
    HE_57g f₀ n := ∑ k, c k • obs_57g f₀ s t k

/-- `φ₁,…,φₙ` is an orthonormal basis of `V` (`dim V = n`). -/
def IsONB_57g (f₀ : EuclideanSpace ℝ (Fin d) → ℝ) (s : ℝ) (t : Fin n → EuclideanSpace ℝ (Fin d))
    (φ : Fin n → HE_57g f₀ n) : Prop :=
  Orthonormal ℂ φ ∧ Submodule.span ℂ (Set.range φ) = VE_57g f₀ s t

/-- `q(ω) = e(ω)*Σ₀⁻¹e(ω)`. -/
def qf_57g (f₀ : EuclideanSpace ℝ (Fin d) → ℝ) (s : ℝ) (t : Fin n → EuclideanSpace ℝ (Fin d))
    (ω : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ j, ∑ k, (Sig0_57g f₀ s t)⁻¹ j k * Real.cos ⟪ω, t j - t k⟫_ℝ

lemma trig_eq_57g (c : Fin n → ℂ) (ω : E) : trig t c ω = ∑ k, c k * ek_57g t k ω := rfl

lemma inv_symm_57g (k l : Fin n) : (Sig0_57g f₀ s t)⁻¹ k l = (Sig0_57g f₀ s t)⁻¹ l k := by
  have : ((Sig0_57g f₀ s t)⁻¹)ᵀ = (Sig0_57g f₀ s t)⁻¹ := by rw [transpose_nonsing_inv, Sig0_transpose_57g]
  exact (congrFun (congrFun this k) l).symm

/-- `∑_{kl}(Σ₀⁻¹)_{kl}conj(e_k)e_l = q`. -/
lemma sum_inv_ek_57g (ω : E) :
    ∑ k, ∑ l, (((Sig0_57g f₀ s t)⁻¹ k l : ℝ) : ℂ) * (conj (ek_57g t k ω) * ek_57g t l ω) = (qf_57g f₀ s t ω : ℂ) := by
  have e : ∀ k l, conj (ek_57g t k ω) * ek_57g t l ω =
      ((Real.cos ⟪ω, t k - t l⟫_ℝ : ℝ) : ℂ) - ((Real.sin ⟪ω, t k - t l⟫_ℝ : ℝ) : ℂ) * Complex.I := by
    intro k l
    have h1 : conj (ek_57g t k ω) * ek_57g t l ω = Complex.exp (((-⟪ω, t k - t l⟫_ℝ : ℝ) : ℂ) * Complex.I) := by
      unfold ek_57g
      rw [← Complex.exp_conj, ← Complex.exp_add]
      congr 1
      simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, inner_sub_right, real_inner_comm ω]
      push_cast; ring
    rw [h1, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  have hz : ∑ k, ∑ l, (((Sig0_57g f₀ s t)⁻¹ k l : ℝ) : ℂ) * ((Real.sin ⟪ω, t k - t l⟫_ℝ : ℝ) : ℂ) = 0 := by
    have h : ∑ k, ∑ l, (((Sig0_57g f₀ s t)⁻¹ k l : ℝ) : ℂ) * ((Real.sin ⟪ω, t k - t l⟫_ℝ : ℝ) : ℂ) =
        -∑ k, ∑ l, (((Sig0_57g f₀ s t)⁻¹ k l : ℝ) : ℂ) * ((Real.sin ⟪ω, t k - t l⟫_ℝ : ℝ) : ℂ) := by
      conv_lhs => rw [Finset.sum_comm]
      simp only [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
      rw [inv_symm_57g l k, ← neg_sub (t k), inner_neg_right, Real.sin_neg]; push_cast; ring
    exact self_eq_neg.1 h
  simp only [e, mul_sub, Finset.sum_sub_distrib, ← mul_assoc, ← Finset.sum_mul, hz, zero_mul, sub_zero]
  simp only [qf_57g]; push_cast; rfl

/-! ### The norm on `V` -/

lemma inner_self_57g (x : HE_57g f₀ n) : ⟪x, x⟫_ℂ = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
  rw [inner_self_eq_norm_sq_to_K]; norm_cast

lemma act_fst_snd_57g (u : HE_57g f₀ n) (hu : MemLp (fun ω => (1 : ℂ) * u.fst ω) 2 (nuF_57g f₀)) :
    ‖act_57g f₀ (fun _ => 1) 0 u‖ = ‖u.fst‖ ∧ ‖act_57g f₀ (fun _ => 0) 1 u‖ = ‖u.snd‖ := by
  have h1 : cls_57g f₀ (fun ω => ((1 : ℝ) : ℂ) * u.fst ω) = u.fst := by
    have hu' : MemLp (fun ω => ((1 : ℝ) : ℂ) * u.fst ω) 2 (nuF_57g f₀) := by simpa using hu
    refine Lp.ext ((cls_coe_57g hu').trans (Filter.Eventually.of_forall fun ω => ?_))
    simp
  have h2 : cls_57g f₀ (fun ω => ((0 : ℝ) : ℂ) * u.fst ω) = 0 := by
    have hu' : MemLp (fun ω => ((0 : ℝ) : ℂ) * u.fst ω) 2 (nuF_57g f₀) := by simp
    refine Lp.ext ((cls_coe_57g hu').trans ?_)
    filter_upwards [Lp.coeFn_zero ℂ 2 (nuF_57g f₀)] with ω h
    rw [h]; simp
  constructor
  · rw [act_57g, h1, WithLp.prod_norm_eq_of_L2]; simp
  · rw [act_57g, h2, WithLp.prod_norm_eq_of_L2]; simp

lemma memLp_one_mul_57g (u : HE_57g f₀ n) : MemLp (fun ω => (1 : ℂ) * u.fst ω) 2 (nuF_57g f₀) := by
  simpa using Lp.memLp u.fst

/-- **`‖w_c‖²`**: the norm of `lem:tr-sigma` is the norm of `L²(f₀) ⊕ ℓ²`. -/
lemma vNormSq_eq_57g (hf : Dens_57g f₀) (c : Fin n → ℂ) :
    vNormSq_55e f₀ s t c = ENNReal.ofReal (‖wv_57g f₀ s t c‖ ^ 2) := by
  have hI := hf.integrable
  have htb : Integrable fun ω => ‖trig t c ω‖ ^ 2 * f₀ ω := by
    have hm : Measurable (trig t c) := (continuous_trig_55e c).measurable
    refine hI.bdd_mul (c := (∑ j, ‖c j‖) ^ 2) (hm.norm.pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_trig_le t c ω) 2
  have h1 : ‖wv_57g f₀ s t c‖ ^ 2 = (∑ k, ∑ l, conj (c k) * c l * (Sig0_57g f₀ s t k l : ℂ)).re := by
    rw [← Complex.ofReal_re (‖wv_57g f₀ s t c‖ ^ 2)]
    congr 1
    have : ((‖wv_57g f₀ s t c‖ ^ 2 : ℝ) : ℂ) = ⟪wv_57g f₀ s t c, wv_57g f₀ s t c⟫_ℂ := by
      rw [inner_self_eq_norm_sq_to_K]; norm_cast
    rw [this]
    simp only [wv_57g, inner_sum, sum_inner, inner_smul_left, inner_smul_right, gram_obs_57g hf, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  have h2 := quadC_specCov_55e hI hf.even t c
  have h3 : (∑ k, ∑ l, conj (c k) * c l * (Sig0_57g f₀ s t k l : ℂ)).re =
      (∫ ω, ‖trig t c ω‖ ^ 2 * f₀ ω) + s ^ 2 * ∑ k, ‖c k‖ ^ 2 := by
    have h4 : ∫ ω, ‖trig t c ω‖ ^ 2 * f₀ ω = quadC ((specCov volume t f₀).map ((↑) : ℝ → ℂ)) c := by
      rw [h2]; exact integral_congr_ae (Filter.Eventually.of_forall fun ω => mul_comm _ _)
    rw [h4]
    have h5 : ((s ^ 2 * ∑ k, ‖c k‖ ^ 2 : ℝ) : ℂ) = ∑ k, ∑ l, conj (c k) * c l * (((s ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)) k l : ℂ) := by
      push_cast
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_eq_single k (fun l _ hl => by simp [Ne.symm hl]) (by simp)]
      have : conj (c k) * c k = ((‖c k‖ ^ 2 : ℝ) : ℂ) := by
        rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
      rw [this]; simp; ring
    rw [← Complex.ofReal_re (s ^ 2 * ∑ k, ‖c k‖ ^ 2), h5]
    unfold quadC
    rw [← Complex.add_re]
    congr 1
    simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, Pi.star_apply, Finset.mul_sum, ← Finset.sum_add_distrib,
      Sig0_57g, Matrix.add_apply]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    simp only [RCLike.star_def]; push_cast; ring
  rw [h1, h3, vNormSq_55e, ENNReal.ofReal_add
    (integral_nonneg fun ω => mul_nonneg (sq_nonneg _) (hf.pos ω).le)
    (mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)),
    ofReal_integral_eq_lintegral_ofReal htb
      (Filter.Eventually.of_forall fun ω => mul_nonneg (sq_nonneg _) (hf.pos ω).le)]

/-! ### The Christoffel function -/

/-- The evaluation vector: `⟨K_ω,w_c⟩ = w_{c,1}(ω)`, `‖K_ω‖² = q(ω)`. -/
def coefK_57g (f₀ : EuclideanSpace ℝ (Fin d) → ℝ) (s : ℝ) (t : Fin n → EuclideanSpace ℝ (Fin d))
    (ω : EuclideanSpace ℝ (Fin d)) (l : Fin n) : ℂ :=
  ∑ k, (((Sig0_57g f₀ s t)⁻¹ k l : ℝ) : ℂ) * conj (ek_57g t k ω)

lemma inner_K_57g (hf : Dens_57g f₀) (ht : GoodPts_57g s t) (c : Fin n → ℂ) (ω : E) :
    ⟪wv_57g f₀ s t (coefK_57g f₀ s t ω), wv_57g f₀ s t c⟫_ℂ = trig t c ω := by
  have hG := Sig0_unit_57g hf ht
  have h0 : ∀ p, ⟪wv_57g f₀ s t (coefK_57g f₀ s t ω), obs_57g f₀ s t p⟫_ℂ = ek_57g t p ω := by
    intro p
    simp only [wv_57g, sum_inner, inner_smul_left, gram_obs_57g hf, coefK_57g, map_sum, map_mul, Complex.conj_ofReal,
      Complex.conj_conj, Finset.sum_mul]
    rw [Finset.sum_comm]
    have : ∀ k, ∑ l, (((Sig0_57g f₀ s t)⁻¹ k l : ℝ) : ℂ) * ek_57g t k ω * (Sig0_57g f₀ s t l p : ℂ) =
        (if k = p then 1 else 0) * ek_57g t k ω := by
      intro k
      have h := congrFun (congrFun (Matrix.nonsing_inv_mul (Sig0_57g f₀ s t) hG) k) p
      rw [Matrix.mul_apply, Matrix.one_apply] at h
      have h2 := congrArg (fun r : ℝ => (r : ℂ)) h
      push_cast at h2
      have h3 : ((if k = p then (1 : ℝ) else 0 : ℝ) : ℂ) = if k = p then (1 : ℂ) else 0 := by split_ifs <;> simp
      rw [← h3, ← h2, Finset.sum_mul]
      exact Finset.sum_congr rfl fun l _ => by ring
    simp only [this]; simp
  conv_lhs => rw [show wv_57g f₀ s t c = ∑ k, c k • obs_57g f₀ s t k from rfl]
  rw [inner_sum, trig_eq_57g]
  exact Finset.sum_congr rfl fun k _ => by rw [inner_smul_right, h0]

lemma norm_K_57g (hf : Dens_57g f₀) (ht : GoodPts_57g s t) (ω : E) :
    ‖wv_57g f₀ s t (coefK_57g f₀ s t ω)‖ ^ 2 = qf_57g f₀ s t ω := by
  have h := inner_K_57g hf ht (coefK_57g f₀ s t ω) ω
  rw [inner_self_57g, trig_eq_57g] at h
  have h2 : ∑ k, coefK_57g f₀ s t ω k * ek_57g t k ω = (qf_57g f₀ s t ω : ℂ) := by
    rw [← sum_inv_ek_57g, Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [coefK_57g, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [h2] at h
  exact Complex.ofReal_injective h

lemma qf_nonneg_57g (hf : Dens_57g f₀) (ht : GoodPts_57g s t) (ω : E) : 0 ≤ qf_57g f₀ s t ω := by
  rw [← norm_K_57g hf ht]; exact sq_nonneg _

/-- `|w₁(ω)|² ≤ ‖w‖²q(ω)`. -/
lemma trig_sq_le_57g (hf : Dens_57g f₀) (ht : GoodPts_57g s t) (c : Fin n → ℂ) (ω : E) :
    ‖trig t c ω‖ ^ 2 ≤ ‖wv_57g f₀ s t c‖ ^ 2 * qf_57g f₀ s t ω := by
  rw [← inner_K_57g hf ht c ω, ← norm_K_57g hf ht, mul_comm, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2

/-- **`k(ω) = e(ω)*Σ₀⁻¹e(ω)`.** -/
theorem christK_eq_57g (hf : Dens_57g f₀) (ht : GoodPts_57g s t) (ω : E) :
    christK_55e f₀ s t ω = ENNReal.ofReal (qf_57g f₀ s t ω) := by
  have hq := qf_nonneg_57g hf ht ω
  refine le_antisymm (iSup₂_le fun c hc => ENNReal.ofReal_le_ofReal ?_) ?_
  · rw [vNormSq_eq_57g hf, ENNReal.ofReal_le_one] at hc
    exact (trig_sq_le_57g hf ht c ω).trans (mul_le_of_le_one_left hq hc)
  · rcases hq.eq_or_lt with h0 | h0
    · rw [← h0]; simp
    set a : ℂ := ((1 / √(qf_57g f₀ s t ω) : ℝ) : ℂ)
    have ha : ‖a‖ ^ 2 = 1 / qf_57g f₀ s t ω := by
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow, Real.sq_sqrt hq, one_pow]
    refine le_iSup₂_of_le (f := fun (c : Fin n → ℂ) (_ : vNormSq_55e f₀ s t c ≤ 1) => ENNReal.ofReal (‖trig t c ω‖ ^ 2))
      (fun k => a * coefK_57g f₀ s t ω k) ?_ ?_
    · rw [vNormSq_smul_55e hf.measurable, vNormSq_eq_57g hf, norm_K_57g hf ht, ha, ← ENNReal.ofReal_mul (by positivity),
        one_div_mul_cancel h0.ne', ENNReal.ofReal_one]
    · refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
      rw [trig_smul_55e, norm_mul, mul_pow, ha, ← inner_K_57g hf ht, inner_self_57g, norm_K_57g hf ht, Complex.norm_real,
        Real.norm_eq_abs, sq_abs]
      field_simp

lemma measurable_qf_57g : Measurable (qf_57g f₀ s t) :=
  Finset.measurable_sum _ fun _ _ => Finset.measurable_sum _ fun _ _ =>
    measurable_const.mul (continuous_cos_inner _).measurable

/-- `dμ = q f₀dω`. -/
lemma muT_eq_57g (hf : Dens_57g f₀) (ht : GoodPts_57g s t) :
    muT_55e f₀ s t = volume.withDensity fun ω => ENNReal.ofReal (qf_57g f₀ s t ω * f₀ ω) := by
  have : christK_55e f₀ s t = fun ω => ENNReal.ofReal (qf_57g f₀ s t ω) := funext (christK_eq_57g hf ht)
  rw [muT_55e, this, ← withDensity_mul _ hf.measurable.ennreal_ofReal measurable_qf_57g.ennreal_ofReal]
  congr 1; funext ω
  rw [Pi.mul_apply, ← ENNReal.ofReal_mul (hf.pos ω).le, mul_comm]

/-- **`∫g dμ = tr(Σ₀⁻¹Σ[gf₀])`**, and `g` is `μ`-integrable. -/
theorem integral_muT_57g (hf : Dens_57g f₀) (ht : GoodPts_57g s t) {g : E → ℝ} (hgi : Integrable fun ω => g ω * f₀ ω) :
    Integrable g (muT_55e f₀ s t) ∧
    ∫ ω, g ω ∂(muT_55e f₀ s t) = ((Sig0_57g f₀ s t)⁻¹ * specCov volume t (fun ω => g ω * f₀ ω)).trace := by
  have hm : Measurable fun ω => ENNReal.ofReal (qf_57g f₀ s t ω * f₀ ω) :=
    (measurable_qf_57g.mul hf.measurable).ennreal_ofReal
  have h0 : ∀ ω, 0 ≤ qf_57g f₀ s t ω * f₀ ω := fun ω => mul_nonneg (qf_nonneg_57g hf ht ω) (hf.pos ω).le
  have hqb : ∀ ω, ‖qf_57g f₀ s t ω‖ ≤ ∑ j, ∑ k, |(Sig0_57g f₀ s t)⁻¹ j k| := fun ω => by
    refine (Real.norm_eq_abs _ ▸ Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  rw [muT_eq_57g hf ht]
  constructor
  · rw [integrable_withDensity_iff hm (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine (hgi.bdd_mul measurable_qf_57g.aestronglyMeasurable (Filter.Eventually.of_forall hqb)).congr
      (Filter.Eventually.of_forall fun ω => ?_)
    simp only [ENNReal.toReal_ofReal (h0 ω)]; ring
  · rw [integral_withDensity_eq_integral_toReal_smul hm (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    have e : ∀ ω, (ENNReal.ofReal (qf_57g f₀ s t ω * f₀ ω)).toReal • g ω =
        (∑ j, ∑ k, (Sig0_57g f₀ s t)⁻¹ j k * Real.cos ⟪ω, t j - t k⟫_ℝ) * (g ω * f₀ ω) := fun ω => by
      rw [ENNReal.toReal_ofReal (h0 ω), smul_eq_mul, qf_57g]; ring
    refine (integral_congr_ae (Filter.Eventually.of_forall e)).trans ?_
    refine (integral_sum_cos t (fun j k => (Sig0_57g f₀ s t)⁻¹ j k) hgi).trans ?_
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by rw [specCov_comm t _ k j]

/-! ### Orthonormal bases of `V` -/

/-- An orthonormal basis has coefficients `U` in the `v_k`, and `Uᵀconj(U) = Σ₀⁻¹`. -/
lemma onb_coef_57g (hf : Dens_57g f₀) (ht : GoodPts_57g s t) {φ : Fin n → HE_57g f₀ n} (hφ : Orthonormal ℂ φ)
    {U : Matrix (Fin n) (Fin n) ℂ} (hU : ∀ i, φ i = wv_57g f₀ s t (U i)) :
    Uᵀ * U.map conj = ((Sig0_57g f₀ s t)⁻¹).map ((↑) : ℝ → ℂ) := by
  have h1 : U.map conj * (Sig0_57g f₀ s t).map ((↑) : ℝ → ℂ) * Uᵀ = 1 := by
    ext i j
    have h := orthonormal_iff_ite.1 hφ i j
    rw [hU, hU] at h
    simp only [wv_57g, inner_sum, sum_inner, inner_smul_left, inner_smul_right, gram_obs_57g hf, Finset.mul_sum] at h
    rw [Matrix.one_apply, ← h]
    simp only [Matrix.mul_apply, Matrix.map_apply, transpose_apply, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have h2 : (Sig0_57g f₀ s t).map ((↑) : ℝ → ℂ) * (Uᵀ * U.map conj) = 1 := by
    rw [Matrix.mul_assoc] at h1
    rw [← Matrix.mul_assoc]; exact mul_eq_one_comm.1 h1
  have h3 : ((Sig0_57g f₀ s t)⁻¹).map ((↑) : ℝ → ℂ) * (Sig0_57g f₀ s t).map ((↑) : ℝ → ℂ) = 1 := by
    have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M.map (Complex.ofRealHom))
      (Matrix.nonsing_inv_mul _ (Sig0_unit_57g hf ht))
    simp only [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)] at h
    exact h
  calc Uᵀ * U.map conj = ((Sig0_57g f₀ s t)⁻¹).map ((↑) : ℝ → ℂ) * (Sig0_57g f₀ s t).map ((↑) : ℝ → ℂ) *
        (Uᵀ * U.map conj) := by rw [h3, Matrix.one_mul]
    _ = _ := by rw [Matrix.mul_assoc, h2, Matrix.mul_one]

lemma onb_exists_57g {φ : Fin n → HE_57g f₀ n} (hφ : IsONB_57g f₀ s t φ) :
    ∃ U : Matrix (Fin n) (Fin n) ℂ, ∀ i, φ i = wv_57g f₀ s t (U i) := by
  have h : ∀ i, ∃ c : Fin n → ℂ, φ i = wv_57g f₀ s t c := fun i => by
    have hi : φ i ∈ VE_57g f₀ s t := hφ.2 ▸ Submodule.subset_span ⟨i, rfl⟩
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hi
    exact ⟨c, hc.symm⟩
  choose U hU using h
  exact ⟨U, hU⟩

/-- **`k(ω) = ∑_i|φ_{i,1}(ω)|²`** for every orthonormal basis `φ_i = ∑_kU_{ik}v_k` of `V`,
`φ_{i,1}(ω) = ∑_kU_{ik}e^{i⟨t_k,ω⟩}`. -/
theorem christK_onb_57g (hf : Dens_57g f₀) (ht : GoodPts_57g s t) {φ : Fin n → HE_57g f₀ n} (hφ : Orthonormal ℂ φ)
    {U : Matrix (Fin n) (Fin n) ℂ} (hU : ∀ i, φ i = wv_57g f₀ s t (U i)) (ω : E) :
    christK_55e f₀ s t ω = ENNReal.ofReal (∑ i, ‖trig t (U i) ω‖ ^ 2) := by
  rw [christK_eq_57g hf ht]
  congr 1
  have h := onb_coef_57g hf ht hφ hU
  have h2 : ((∑ i, ‖trig t (U i) ω‖ ^ 2 : ℝ) : ℂ) = (qf_57g f₀ s t ω : ℂ) := by
    rw [← sum_inv_ek_57g]
    have hkl : ∀ k l, (((Sig0_57g f₀ s t)⁻¹ k l : ℝ) : ℂ) = ∑ i, U i l * conj (U i k) := fun k l => by
      have := congrFun (congrFun h l) k
      rw [Matrix.mul_apply, Matrix.map_apply, inv_symm_57g] at this
      rw [← this]; simp only [transpose_apply, Matrix.map_apply]
    push_cast
    have e : ∀ i, ((‖trig t (U i) ω‖ : ℂ)) ^ 2 =
        ∑ k, ∑ l, conj (U i k) * U i l * (conj (ek_57g t k ω) * ek_57g t l ω) := fun i => by
      have : ((‖trig t (U i) ω‖ : ℂ)) ^ 2 = conj (trig t (U i) ω) * trig t (U i) ω := by
        rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]; push_cast; rfl
      rw [this, trig_eq_57g, map_sum, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by rw [map_mul]; ring
    simp only [e, hkl, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => by ring
  exact_mod_cast h2.symm

lemma act_wv_57g (hf : Dens_57g f₀) {g : E → ℝ} (hg : Symb_57g f₀ g) (c : ℝ) (a : Fin n → ℂ) :
    act_57g f₀ g c (wv_57g f₀ s t a) = ∑ k, a k • Gobs_57g f₀ s t g c k := act_sum_57g hf hg c a

/-- `∑_i⟨Gφ_i,G'φ_i⟩ = tr(Σ₀⁻¹M[GG'])`. -/
lemma sum_act_57g (hf : Dens_57g f₀) (ht : GoodPts_57g s t) {φ : Fin n → HE_57g f₀ n} (hφ : IsONB_57g f₀ s t φ)
    {g g' : E → ℝ} (hg : Symb_57g f₀ g) (hg' : Symb_57g f₀ g') (c c' : ℝ) :
    ∑ i, ⟪act_57g f₀ g c (φ i), act_57g f₀ g' c' (φ i)⟫_ℂ =
      (((Sig0_57g f₀ s t)⁻¹ * Mmat_57g f₀ s t (fun ω => g ω * g' ω) (c * c')).trace : ℝ) := by
  obtain ⟨U, hU⟩ := onb_exists_57g hφ
  have h := onb_coef_57g hf ht hφ.1 hU
  have hkl : ∀ k l, (((Sig0_57g f₀ s t)⁻¹ k l : ℝ) : ℂ) = ∑ i, U i k * conj (U i l) := fun k l => by
    have := congrFun (congrFun h k) l
    rw [Matrix.mul_apply, Matrix.map_apply] at this
    rw [← this]; simp only [transpose_apply, Matrix.map_apply]
  simp only [hU, act_wv_57g hf hg, act_wv_57g hf hg', inner_sum, sum_inner, inner_smul_left, inner_smul_right,
    inner_Gobs_57g hf hg hg', Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.mul_sum]
  push_cast
  simp only [hkl, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => by ring

/-- `∑_{ij}|⟨Gφ_i,φ_j⟩|² = tr(Σ₀⁻¹M[G]Σ₀⁻¹M[G])`. -/
lemma sum_sq_onb_57g (hf : Dens_57g f₀) (ht : GoodPts_57g s t) {φ : Fin n → HE_57g f₀ n} (hφ : IsONB_57g f₀ s t φ)
    {g : E → ℝ} (hg : Symb_57g f₀ g) (c : ℝ) :
    ∑ i, ∑ j, ‖⟪act_57g f₀ g c (φ i), φ j⟫_ℂ‖ ^ 2 =
      ((Sig0_57g f₀ s t)⁻¹ * Mmat_57g f₀ s t g c * (Sig0_57g f₀ s t)⁻¹ * Mmat_57g f₀ s t g c).trace := by
  obtain ⟨U, hU⟩ := onb_exists_57g hφ
  have h := onb_coef_57g hf ht hφ.1 hU
  set P : Matrix (Fin n) (Fin n) ℂ := U.map conj
  set M : Matrix (Fin n) (Fin n) ℂ := (Mmat_57g f₀ s t g c).map ((↑) : ℝ → ℂ)
  set A := P * M * Uᵀ
  have hA : ∀ i j, ⟪act_57g f₀ g c (φ i), φ j⟫_ℂ = A i j := by
    intro i j
    rw [hU, hU, act_wv_57g hf hg]
    simp only [wv_57g, inner_sum, sum_inner, inner_smul_left, inner_smul_right, inner_Gobs_obs_57g hf hg, A, P, M,
      Matrix.mul_apply, Matrix.map_apply, transpose_apply, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have hAH : ∀ i j, conj (A i j) = A j i := by
    intro i j
    simp only [A, P, M, Matrix.mul_apply, Matrix.map_apply, transpose_apply, Finset.sum_mul, map_sum, map_mul,
      Complex.conj_conj, Complex.conj_ofReal]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [← congrFun (congrFun (Mmat_transpose_57g (f₀ := f₀) (s := s) (t := t) g c) a) b, transpose_apply]; ring
  have e : ((∑ i, ∑ j, ‖A i j‖ ^ 2 : ℝ) : ℂ) = (A * A).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    push_cast
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [← hAH i j, mul_comm, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]; push_cast; rfl
  have e2 : (A * A).trace = (((Sig0_57g f₀ s t)⁻¹ * Mmat_57g f₀ s t g c * (Sig0_57g f₀ s t)⁻¹ *
      Mmat_57g f₀ s t g c).trace : ℝ) := by
    have h1 : (A * A).trace = ((Uᵀ * P) * M * (Uᵀ * P) * M).trace := by
      calc (A * A).trace = (P * (M * (Uᵀ * P) * M * Uᵀ)).trace := by simp only [A, Matrix.mul_assoc]
        _ = (M * (Uᵀ * P) * M * Uᵀ * P).trace := Matrix.trace_mul_comm _ _
        _ = ((M * (Uᵀ * P)) * (M * (Uᵀ * P))).trace := by simp only [Matrix.mul_assoc]
        _ = ((Uᵀ * P) * (M * (Uᵀ * P) * M)).trace := by
            rw [Matrix.mul_assoc M, Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
        _ = _ := by simp only [Matrix.mul_assoc]
    rw [h1, h]
    have h2 : ∀ X Y : Matrix (Fin n) (Fin n) ℝ, X.map ((↑) : ℝ → ℂ) * Y.map ((↑) : ℝ → ℂ) = (X * Y).map ((↑) : ℝ → ℂ) :=
      fun X Y => (Matrix.map_mul (f := Complex.ofRealHom)).symm
    simp only [M, h2]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.map_apply]; push_cast; rfl
  simp only [hA]
  exact_mod_cast e.trans e2

/-- `φ_i = ∑_k(Σ₀^{-1/2})_{ik}v_k` is an orthonormal basis of `V`. -/
lemma phi_isONB_57g (hf : Dens_57g f₀) (ht : GoodPts_57g s t) : IsONB_57g f₀ s t (phi_57g f₀ s t) := by
  have hS := Sig0_posDef_57g hf ht
  set R := invSqrt (Sig0_57g f₀ s t)
  have hRu := isUnit_det_invSqrt hS
  have hw := invSqrt_whiten hS
  constructor
  · rw [orthonormal_iff_ite]
    intro i j
    simp only [phi_57g, inner_sum, sum_inner, inner_smul_left, inner_smul_right, gram_obs_57g hf, Complex.conj_ofReal,
      Finset.mul_sum]
    have h := congrFun (congrFun hw i) j
    rw [Matrix.one_apply] at h
    simp only [Matrix.mul_apply, transpose_apply, Finset.sum_mul] at h
    have h2 := congrArg (fun r : ℝ => (r : ℂ)) h
    push_cast at h2
    have h3 : ((if i = j then (1 : ℝ) else 0 : ℝ) : ℂ) = if i = j then (1 : ℂ) else 0 := by split_ifs <;> simp
    rw [← h3, ← h2]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  · refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
    · rintro _ ⟨i, rfl⟩
      exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
    · rintro _ ⟨p, rfl⟩
      have : obs_57g f₀ s t p = ∑ i, ((R⁻¹ p i : ℝ) : ℂ) • phi_57g f₀ s t i := by
        simp only [phi_57g, Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        have h : ∀ k, ∑ i, (((R⁻¹ p i : ℝ) : ℂ) * ((R i k : ℝ) : ℂ)) • obs_57g f₀ s t k =
            (if p = k then (1 : ℂ) else 0) • obs_57g f₀ s t k := fun k => by
          rw [← Finset.sum_smul]
          congr 1
          have h := congrFun (congrFun (Matrix.nonsing_inv_mul R hRu) p) k
          rw [Matrix.mul_apply, Matrix.one_apply] at h
          have h2 := congrArg (fun r : ℝ => (r : ℂ)) h
          push_cast at h2
          rw [h2]; split_ifs <;> simp
        rw [Finset.sum_congr rfl fun k _ => h k]; simp
      rw [SetLike.mem_coe, this]
      exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)

end MLEJets.TrR57g
