import MLEJets.Bridge.TrBasis_57g
import MLEJets.Bridge.TrFisher_57g

/-!
# `gd-lem:bessel`, paper form

Paper: `supp/tool_trace.tex`, Lemma `gd-lem:bessel`. Setting: `TrSetting_57g` (any design, with or without noise,
`H = L²(f₀) ⊕ ℓ²`, `g` real even with `∫g²f₀ < ∞`), `φ` ANY orthonormal basis of `V` (`IsONB_57g`), `φ_i = (φ_{i,1},φ_{i,2})`
`= ((φ i).fst, (φ i).snd)`; `μ = muT_55e f₀ s t`, `dμ = k f₀dω`, `k = christK_55e f₀ s t` the Christoffel function
`sup{|w₁(ω)|² : w ∈ V, ‖w‖ ≤ 1}`; `Σ_f = specCov volume t f₀ = Σ₀ - σ_ε²I`; `ΠGΠ = cmp_57g`, `GΠ = GPi_57g`. Fisher
information: `fisher_57g` under `SpecFam_57g` (`lem:tr-rep`(b)). Main statement: `gd_lem_bessel_paper_57g`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace MLEJets.TrR57g

open MeasureTheory ProbabilityTheory Matrix GaussianLean MLEJets.TraceR56g MLEJets.TrSigmaR55e MLEJets.Wendland
open scoped InnerProductSpace ComplexConjugate ENNReal

variable {d n q : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

section

variable {f₀ : EuclideanSpace ℝ (Fin d) → ℝ} {s : ℝ} {t : Fin n → EuclideanSpace ℝ (Fin d)}

lemma trace_Mmat_57g (g : E → ℝ) (c : ℝ) : ((Sig0_57g f₀ s t)⁻¹ * Mmat_57g f₀ s t g c).trace =
    ((Sig0_57g f₀ s t)⁻¹ * specCov volume t (fun ω => g ω * f₀ ω)).trace + c * s ^ 2 * ((Sig0_57g f₀ s t)⁻¹).trace := by
  rw [Mmat_57g, Matrix.mul_add, trace_add, Matrix.mul_smul, Matrix.mul_one, trace_smul, smul_eq_mul]

lemma norm_split_57g (u : HE_57g f₀ n) : ‖u‖ ^ 2 = ‖u.fst‖ ^ 2 + ‖u.snd‖ ^ 2 := WithLp.prod_norm_sq_eq_of_L2 u

/-- `∑‖Gφ_i‖² = tr(Σ₀⁻¹M[G²])`. -/
lemma sum_norm_act_57g (hf : Dens_57g f₀) (ht : GoodPts_57g s t) {φ : Fin n → HE_57g f₀ n} (hφ : IsONB_57g f₀ s t φ)
    {g : E → ℝ} (hg : Symb_57g f₀ g) (c : ℝ) :
    ∑ i, ‖act_57g f₀ g c (φ i)‖ ^ 2 =
      ((Sig0_57g f₀ s t)⁻¹ * Mmat_57g f₀ s t (fun ω => g ω * g ω) (c * c)).trace := by
  have h := sum_act_57g hf ht hφ hg hg c c
  simp only [inner_self_57g] at h
  exact_mod_cast h

/-- `∑‖φ_{i,1}‖² = tr(Σ₀⁻¹Σ_f)`, `∑‖φ_{i,2}‖² = σ_ε²tr(Σ₀⁻¹)`. -/
lemma sum_parts_57g (hf : Dens_57g f₀) (ht : GoodPts_57g s t) {φ : Fin n → HE_57g f₀ n} (hφ : IsONB_57g f₀ s t φ) :
    ∑ i, ‖(φ i).fst‖ ^ 2 = ((Sig0_57g f₀ s t)⁻¹ * specCov volume t f₀).trace ∧
    ∑ i, ‖(φ i).snd‖ ^ 2 = s ^ 2 * ((Sig0_57g f₀ s t)⁻¹).trace ∧
    ∑ i, ‖(φ i).fst‖ ^ 2 + ∑ i, ‖(φ i).snd‖ ^ 2 = n := by
  have h1 := sum_norm_act_57g hf ht hφ (symb_const_57g hf 1) 0
  have h2 := sum_norm_act_57g hf ht hφ (symb_const_57g hf 0) 1
  simp only [(act_fst_snd_57g _ (memLp_one_mul_57g _)).1, trace_Mmat_57g] at h1
  simp only [(act_fst_snd_57g _ (memLp_one_mul_57g _)).2, trace_Mmat_57g] at h2
  have h0 : specCov volume t (fun ω => (0 : ℝ) * 0 * f₀ ω) = 0 := by ext j k; simp [specCov]
  refine ⟨by simpa using h1, ?_, ?_⟩
  · rw [h0] at h2; simpa using h2
  · rw [← Finset.sum_add_distrib]
    simp only [← norm_split_57g, hφ.1.1]; simp

lemma inv_trace_nonneg_57g (hf : Dens_57g f₀) (ht : GoodPts_57g s t) : 0 ≤ ((Sig0_57g f₀ s t)⁻¹).trace :=
  (Sig0_posDef_57g hf ht).inv.posSemidef.trace_nonneg

end

lemma spec_sum_57g {fam : (Fin q → ℝ) → E → ℝ} {θ : Fin q → ℝ} (h : SpecFam_57g fam θ) (v : Fin q → ℝ) :
    Symb_57g (fam θ) (fun ω => ∑ a, v a * score_57g fam θ a ω) ∧
    ∀ (s : ℝ) (t : Fin n → E), Mmat_57g (fam θ) s t (fun ω => ∑ a, v a * score_57g fam θ a ω) 0 =
      ∑ a, v a • Mmat_57g (fam θ) s t (score_57g fam θ a) 0 := by
  have hs := fun a => symb_score_57g h a
  refine ⟨⟨Finset.measurable_sum _ fun a _ => (hs a).measurable.const_mul _, fun ω => by simp only [(hs _).even], ?_⟩, ?_⟩
  · have : ∀ ω, (∑ a, v a * score_57g fam θ a ω) ^ 2 * fam θ ω =
        ∑ a, ∑ b, (v a * v b) * (score_57g fam θ a ω * score_57g fam θ b ω * fam θ ω) := fun ω => by
      rw [sq, Finset.sum_mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun b _ => by ring
    simp only [this]
    exact integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ =>
      (symb_mul_integrable_57g h.dens (hs a) (hs b)).const_mul _
  · intro s t
    ext j k
    simp only [Mmat_57g, zero_mul, zero_smul, add_zero, Matrix.sum_apply, Matrix.smul_apply, specCov, of_apply, smul_eq_mul]
    simp only [← integral_const_mul]
    rw [← integral_finsetSum]
    · refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
      simp only [Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by ring
    · intro a _
      exact ((integrable_mul_cos' (symb_integrable_57g h.dens (hs a)) (t j - t k)).congr
        (Filter.Eventually.of_forall fun ω => mul_comm _ _)).const_mul _

/-- `s_v = ∂_v log f_p = ∑_av_as_a`. -/
lemma hasDerivAt_dir_57g {fam : (Fin q → ℝ) → E → ℝ} {θ : Fin q → ℝ} (h : SpecFam_57g fam θ) (v : Fin q → ℝ) (ω : E) :
    HasDerivAt (fun τ : ℝ => Real.log (fam (θ + τ • v) ω)) (∑ a, v a * score_57g fam θ a ω) 0 := by
  obtain ⟨ε, hε, F, _, hb⟩ := h.near
  have hd := ((hb θ (Metric.mem_ball_self hε)).2.2 ω).1
  have hp := (h.dens.pos ω).ne'
  have hdir : ∀ v : Fin q → ℝ, HasDerivAt (fun τ : ℝ => Real.log (fam (θ + τ • v) ω))
      (fderiv ℝ (fun p => fam p ω) θ v / fam θ ω) 0 := by
    intro v
    have hd' : HasFDerivAt (fun p => fam p ω) (fderiv ℝ (fun p => fam p ω) θ) (θ + (0 : ℝ) • v) := by
      simpa using hd.hasFDerivAt
    have hl : HasDerivAt (fun τ : ℝ => θ + τ • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add θ
    have := (hd'.comp_hasDerivAt (0 : ℝ) hl).log (by simpa using hp)
    simpa using this
  have e : fderiv ℝ (fun p => fam p ω) θ v / fam θ ω = ∑ a, v a * score_57g fam θ a ω := by
    have h1 : ∀ a, score_57g fam θ a ω = fderiv ℝ (fun p => fam p ω) θ (Pi.single a 1) / fam θ ω := fun a =>
      (hdir (Pi.single a 1)).deriv
    simp only [h1]
    have hv : v = ∑ a, v a • (Pi.single a 1 : Fin q → ℝ) := by
      funext i; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hv]
    rw [map_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun a _ => by rw [map_smul, smul_eq_mul, mul_div_assoc]
  rw [← e]; exact hdir v

/-- **`gd-lem:bessel`.** -/
theorem gd_lem_bessel_paper_57g {f₀ : EuclideanSpace ℝ (Fin d) → ℝ} {s : ℝ} {t : Fin n → EuclideanSpace ℝ (Fin d)}
    (hf : Dens_57g f₀) (ht : GoodPts_57g s t) :
    -- for every orthonormal basis `φ` of `V`:
    (∀ φ : Fin n → HE_57g f₀ n, IsONB_57g f₀ s t φ →
      -- `φ_{i,1}` is a trigonometric polynomial, `k(ω) = ∑_i|φ_{i,1}(ω)|²`; `φ_{i,2} = 0` without noise
      (∃ U : Matrix (Fin n) (Fin n) ℂ, (∀ i, (φ i).fst =ᵐ[nuF_57g f₀] trig t (U i)) ∧
        ∀ ω, christK_55e f₀ s t ω = ENNReal.ofReal (∑ i, ‖trig t (U i) ω‖ ^ 2)) ∧
      (s = 0 → ∀ i, (φ i).snd = 0) ∧
      -- (a)
      muT_55e f₀ s t Set.univ = ENNReal.ofReal (∑ i, ‖(φ i).fst‖ ^ 2) ∧
      ∑ i, ‖(φ i).snd‖ ^ 2 = s ^ 2 * ((Sig0_57g f₀ s t)⁻¹).trace ∧
      -- (b), the sums over the basis
      ∀ (g : E → ℝ) (c : ℝ), Symb_57g f₀ g →
        HasHS_56g (cmp_57g f₀ s t g c) (∑ i, ∑ j, ‖⟪act_57g f₀ g c (φ i), φ j⟫_ℂ‖ ^ 2)) ∧
    -- (a), masses
    s ^ 2 * ((Sig0_57g f₀ s t)⁻¹).trace ≤ n ∧
    (s = 0 → muT_55e f₀ s t Set.univ = n) ∧
    muT_55e f₀ s t Set.univ = ENNReal.ofReal (n - s ^ 2 * ((Sig0_57g f₀ s t)⁻¹).trace) ∧
    n - s ^ 2 * ((Sig0_57g f₀ s t)⁻¹).trace = (specCov volume t f₀ * (Sig0_57g f₀ s t)⁻¹).trace ∧
    -- (b)
    (∀ (g : E → ℝ) (c : ℝ), Symb_57g f₀ g →
      Integrable (fun ω => g ω ^ 2) (muT_55e f₀ s t) ∧ Integrable g (muT_55e f₀ s t) ∧
      ∃ T : ℝ, HasTr_56g (cmp_57g f₀ s t g c ∘L cmp_57g f₀ s t g c) (T : ℂ) ∧ HasHS_56g (cmp_57g f₀ s t g c) T ∧
        HasHS_56g (GPi_57g f₀ s t g c)
          ((∫ ω, g ω ^ 2 ∂(muT_55e f₀ s t)) + c ^ 2 * s ^ 2 * ((Sig0_57g f₀ s t)⁻¹).trace) ∧
        T ≤ (∫ ω, g ω ^ 2 ∂(muT_55e f₀ s t)) + c ^ 2 * s ^ 2 * ((Sig0_57g f₀ s t)⁻¹).trace ∧
        HasTr_56g (cmp_57g f₀ s t g c)
          (((∫ ω, g ω ∂(muT_55e f₀ s t)) + c * s ^ 2 * ((Sig0_57g f₀ s t)⁻¹).trace : ℝ) : ℂ)) ∧
    -- (c)
    (∀ (q : ℕ) (fam : (Fin q → ℝ) → E → ℝ) (θ : Fin q → ℝ), SpecFam_57g fam θ → fam θ = f₀ →
      (∀ v : Fin q → ℝ,
        (∀ ω, HasDerivAt (fun τ : ℝ => Real.log (fam (θ + τ • v) ω)) (∑ a, v a * score_57g fam θ a ω) 0) ∧
        ∑ a, ∑ b, v a * v b * fisher_57g fam θ s t (some a) (some b) ≤
          (1 / 2) * ∫ ω, (∑ a, v a * score_57g fam θ a ω) ^ 2 ∂(muT_55e f₀ s t) ∧
        ∀ c : ℝ, (∀ ω, ∑ a, v a * score_57g fam θ a ω = c) → s = 0 →
          ∑ a, ∑ b, v a * v b * fisher_57g fam θ s t (some a) (some b) = n * c ^ 2 / 2 ∧
          (1 / 2) * ∫ ω, (∑ a, v a * score_57g fam θ a ω) ^ 2 ∂(muT_55e f₀ s t) = n * c ^ 2 / 2) ∧
      (s ≠ 0 → fisher_57g fam θ s t none none = (1 / 2) * ((Sig0_57g f₀ s t)⁻¹ * (Sig0_57g f₀ s t)⁻¹).trace ∧
        fisher_57g fam θ s t none none ≤ n / (2 * s ^ 4))) := by
  have hdet := Sig0_unit_57g hf ht
  have htr0 := inv_trace_nonneg_57g hf ht
  have hS0f : ((Sig0_57g f₀ s t)⁻¹ * specCov volume t f₀).trace = n - s ^ 2 * ((Sig0_57g f₀ s t)⁻¹).trace := by
    have h : specCov volume t f₀ = Sig0_57g f₀ s t - (s ^ 2) • 1 := by simp [Sig0_57g]
    rw [h, Matrix.mul_sub, Matrix.nonsing_inv_mul _ hdet, Matrix.mul_smul, Matrix.mul_one, trace_sub, trace_one, trace_smul,
      Fintype.card_fin, smul_eq_mul]
  have hmu : muT_55e f₀ s t Set.univ = ENNReal.ofReal (n - s ^ 2 * ((Sig0_57g f₀ s t)⁻¹).trace) := by
    obtain ⟨h1, h2⟩ := integral_muT_57g (g := fun _ => 1) hf ht (by simpa using hf.integrable)
    simp only [one_mul] at h2
    rw [hS0f] at h2
    have hfin : IsFiniteMeasure (muT_55e f₀ s t) := (integrable_const_iff_isFiniteMeasure one_ne_zero).1 h1
    rw [integral_const, smul_eq_mul, mul_one, Measure.real] at h2
    rw [← h2, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hle : s ^ 2 * ((Sig0_57g f₀ s t)⁻¹).trace ≤ n := by
    obtain ⟨_, h2, h3⟩ := sum_parts_57g hf ht (phi_isONB_57g hf ht)
    rw [← h2, ← h3]; exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  -- (b), generic part
  have hB : ∀ (g : E → ℝ) (c : ℝ), Symb_57g f₀ g →
      ((Sig0_57g f₀ s t)⁻¹ * Mmat_57g f₀ s t (fun ω => g ω * g ω) (c * c)).trace =
        (∫ ω, g ω ^ 2 ∂(muT_55e f₀ s t)) + c ^ 2 * s ^ 2 * ((Sig0_57g f₀ s t)⁻¹).trace := by
    intro g c hg
    have h := (integral_muT_57g (g := fun ω => g ω ^ 2) hf ht hg.sq).2
    rw [h, trace_Mmat_57g]; simp only [sq]
  have hBle : ∀ (g : E → ℝ) (c : ℝ), Symb_57g f₀ g →
      ((Sig0_57g f₀ s t)⁻¹ * Mmat_57g f₀ s t g c * (Sig0_57g f₀ s t)⁻¹ * Mmat_57g f₀ s t g c).trace ≤
        (∫ ω, g ω ^ 2 ∂(muT_55e f₀ s t)) + c ^ 2 * s ^ 2 * ((Sig0_57g f₀ s t)⁻¹).trace := fun g c hg =>
    hB g c hg ▸ HasHS_le_56g (hasHS_cmp_57g hf ht hg c) (hasHS_GPi_57g hf ht hg c) (norm_cmp_le_GPi_57g g c)
  refine ⟨?_, hle, fun h0 => by rw [hmu, h0]; simp, hmu, by rw [Matrix.trace_mul_comm, hS0f], ?_, ?_⟩
  · intro φ hφ
    obtain ⟨h1, h2, h3⟩ := sum_parts_57g hf ht hφ
    refine ⟨?_, ?_, by rw [hmu, h1, hS0f], h2, fun g c hg => ?_⟩
    · obtain ⟨U, hU⟩ := onb_exists_57g hφ
      refine ⟨U, fun i => ?_, christK_onb_57g hf ht hφ.1 hU⟩
      have hek : ∀ k, MemLp (ek_57g t k) 2 (nuF_57g f₀) := fun k => by
        simpa using memLp_Gek_57g (t := t) hf (symb_const_57g hf 1) k
      have hfst : (φ i).fst = ∑ k, U i k • cls_57g f₀ (ek_57g t k) := by
        rw [hU]
        change (WithLp.ofLp (∑ k, U i k • obs_57g f₀ s t k)).1 = _
        rw [WithLp.ofLp_sum, Prod.fst_sum]; rfl
      rw [hfst]
      refine (Lp.coeFn_fun_finsetSum _ _).trans ?_
      have : ∀ᵐ ω ∂(nuF_57g f₀), ∀ k : Fin n,
          (U i k • cls_57g f₀ (ek_57g t k) : Lp ℂ 2 (nuF_57g f₀)) ω = U i k * ek_57g t k ω := by
        refine ae_all_iff.2 fun k => ?_
        filter_upwards [Lp.coeFn_smul (U i k) (cls_57g f₀ (ek_57g t k)), cls_coe_57g (hek k)] with ω h1 h2
        rw [h1, Pi.smul_apply, h2, smul_eq_mul]
      filter_upwards [this] with ω h
      rw [trig_eq_57g]; exact Finset.sum_congr rfl fun k _ => h k
    · intro h0 i
      rw [h0] at h2
      have h4 : ∑ i, ‖(φ i).snd‖ ^ 2 = 0 := by simpa using h2
      have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg ‖(φ i).snd‖).1 h4 i (Finset.mem_univ i)
      simpa using this
    · rw [sum_sq_onb_57g hf ht hφ hg]; exact hasHS_cmp_57g hf ht hg c
  · intro g c hg
    obtain ⟨i1, e1⟩ := integral_muT_57g hf ht (symb_integrable_57g hf hg)
    refine ⟨(integral_muT_57g (g := fun ω => g ω ^ 2) hf ht hg.sq).1, i1, _, hasTr_cmp_cmp_57g hf hg hg c c,
      hasHS_cmp_57g hf ht hg c, hB g c hg ▸ hasHS_GPi_57g hf ht hg c, hBle g c hg, ?_⟩
    rw [e1, ← trace_Mmat_57g]; exact hasTr_cmp_57g hf hg c
  · intro q fam θ h hθ
    subst hθ
    refine ⟨fun v => ?_, fun hs => ?_⟩
    · obtain ⟨hv, hM⟩ := spec_sum_57g (n := n) h v
      have hI : ∑ a, ∑ b, v a * v b * fisher_57g fam θ s t (some a) (some b) =
          (1 / 2) * ((Sig0_57g (fam θ) s t)⁻¹ * Mmat_57g (fam θ) s t (fun ω => ∑ a, v a * score_57g fam θ a ω) 0 *
            (Sig0_57g (fam θ) s t)⁻¹ * Mmat_57g (fam θ) s t (fun ω => ∑ a, v a * score_57g fam θ a ω) 0).trace := by
        have hfis : ∀ a b : Fin q, fisher_57g fam θ s t (some a) (some b) = (1 / 2) * ((Sig0_57g (fam θ) s t)⁻¹ *
            Mmat_57g (fam θ) s t (score_57g fam θ a) 0 * (Sig0_57g (fam θ) s t)⁻¹ *
              Mmat_57g (fam θ) s t (score_57g fam θ b) 0).trace := fun a b =>
          fisher_eq_57g h ht (some a) (some b) (fun h => by cases h) (fun h => by cases h)
        rw [hM]
        simp only [hfis, Matrix.mul_sum, Matrix.sum_mul, trace_sum, Matrix.mul_smul, Matrix.smul_mul, trace_smul, smul_eq_mul,
          Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      have hle2 := hBle _ 0 hv
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, add_zero] at hle2
      refine ⟨hasDerivAt_dir_57g h v, by rw [hI]; linarith, fun c hc h0 => ?_⟩
      have h1 : ∫ ω, (∑ a, v a * score_57g fam θ a ω) ^ 2 ∂(muT_55e (fam θ) s t) = n * c ^ 2 := by
        simp only [hc, integral_const, smul_eq_mul]
        rw [Measure.real, hmu, h0]; simp
      refine ⟨?_, by rw [h1]; ring⟩
      have h2 : Mmat_57g (fam θ) s t (fun ω => ∑ a, v a * score_57g fam θ a ω) 0 = c • Sig0_57g (fam θ) s t := by
        simp only [hc, Mmat_57g, Sig0_57g, h0]
        ext j k
        simp only [specCov, zero_mul, zero_smul, add_zero, of_apply, Matrix.smul_apply, smul_eq_mul, Matrix.add_apply, ne_eq,
          OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Matrix.zero_apply]
        rw [← integral_const_mul]
        exact integral_congr_ae (Filter.Eventually.of_forall fun ω => by simp only; ring)
      rw [hI, h2, Matrix.mul_assoc (_ * _)]
      simp only [Matrix.mul_smul, Matrix.nonsing_inv_mul _ hdet, trace_smul, Matrix.mul_one, trace_one,
        Fintype.card_fin, smul_eq_mul]
      ring
    · have h1 : Mmat_57g (fam θ) s t (symS1_57g fam θ (none : Option (Fin q))) (symS2_57g s (none : Option (Fin q))) = 1 := by
        have h0 : specCov volume t (fun ω => symS1_57g fam θ (none : Option (Fin q)) ω * fam θ ω) = 0 := by
          ext j k; simp [specCov, symS1_57g]
        rw [Mmat_57g, h0, zero_add, symS2_57g, inv_mul_cancel₀ (pow_ne_zero 2 hs), one_smul]
      have h2 : fisher_57g fam θ s t none none =
          (1 / 2) * ((Sig0_57g (fam θ) s t)⁻¹ * (Sig0_57g (fam θ) s t)⁻¹).trace := by
        rw [fisher_eq_57g h ht _ _ (fun _ => hs) (fun _ => hs), h1, Matrix.mul_one, Matrix.mul_one]
      refine ⟨h2, ?_⟩
      have h3 := trace_inv_sq_le (Sig0_57g (fam θ) s t) (Sig0_posDef_57g h.dens ht).1 (s ^ 2) (by positivity)
        (by simpa [Sig0_57g] using specCov_posSemidef (μ := volume) t (fun ω => (h.dens.pos ω).le) h.dens.integrable)
      rw [h2]
      have e : (n : ℝ) / (2 * s ^ 4) = 1 / 2 * (n / (s ^ 2) ^ 2) := by field_simp
      rw [e]; linarith

end MLEJets.TrR57g
