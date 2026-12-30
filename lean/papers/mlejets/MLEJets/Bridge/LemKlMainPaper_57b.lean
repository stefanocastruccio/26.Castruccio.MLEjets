import MLEJets.Bridge.LemTvGenericPaper_57b
import MLEJets.Bridge.Design_57b
import MLEJets.PaperLemmas

/-!
# `lem:kl-main` (supp/tool_kl.tex) on `H = L²(ν) ⊕ ℂ^β` and for the paper's designs

General parts (`V ⊂ L²(ν) ⊕ ℂ^β` any finite-dimensional subspace, `R = r_p ⊕ r_n`, `μ = specMeas_57b V`):
* `kl_b_57b` = (b), `kl_c_57b` = (c), `kl_d_57b` = (d), `kl_e_57b` = (e); no finite matrices, no bounded symbols.

**`lem_kl_main_paper_57b`**: all of (a)-(e) for `P_p = N(0, Σ[f_p] + σ_ε²(p)I)`, `n` locations `t`, `V = span{v_k}`, `μ = μ_T`
(`muT_55e`), under `∫f_p²/f₀ < ∞`, `r_p = f_p/f₀ - 1 = c_p + g_p`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace MLEJets.TV57b

open MeasureTheory GaussianLean ProbabilityTheory
open GaussianLean.R1 (kappaU kl_b_scalar)
open MLEJets.TrSigmaR55e (muT_55e)
open scoped InnerProductSpace ComplexConjugate ENNReal

section General

variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} {β : Type*} [Fintype β] {K : Type*} [Fintype K]
  {V : Submodule ℂ (HS_57b ν β)} [FiniteDimensional ℂ V]

lemma sigK_add_const_57b {g : Ω → ℝ} {φ : Lp ℂ 2 ν} (hφ : ‖φ‖ = 1) (h : MemLp (mulF_57b g φ) 2 ν) (c : ℝ) :
    sigK_57b (fun ω => c + g ω) φ = c + sigK_57b g φ := by
  unfold sigK_57b
  have hi : Integrable (fun ω => c * ‖φ ω‖ ^ 2) ν :=
    ((Lp.memLp φ).integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)).const_mul c
  simp only [add_mul]
  rw [integral_add hi (int_mul_sq_57b h), integral_const_mul, int_norm_sq_57b, hφ]; ring

/-- **`lem:kl-main`(b).** `r_p = c_p + g_p`; `g ≥ min{‖G_U‖_op, max_k∑_l|⟨U_k,U_l⟩|²}` (for any `ε_W`). -/
theorem kl_b_57b {r : K → ℝ} {u : K → Lp ℂ 2 ν} {w : K → EuclideanSpace ℂ β} {εW : ℝ} (h : TestVec_57b V r u w εW)
    {gp : Ω → ℝ} (hg : Adm_57b V gp) (cp rn : ℝ) {g : ℝ}
    (hG : ‖gramOp_57b (testU_57b r u w)‖ ≤ g ∨ ∀ k, ∑ l, ‖⟪testU_57b r u w k, testU_57b r u w l⟫_ℂ‖ ^ 2 ≤ g)
    (gval : K → ℝ) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) :
    g⁻¹ * ((1 - η) / (1 + εW ^ 2) ^ 2 * ∑ k, (cp + gval k) ^ 2 - 2 / η * ∑ k, (sigK_57b gp (u k) - gval k) ^ 2 -
      2 / η * εW ^ 4 * Fintype.card K * rn ^ 2) ≤ trSq_57b (symOp_57b V (fun ω => cp + gp ω) rn) := by
  have hR : Adm_57b V fun ω => cp + gp ω := (adm_const_57b cp).add hg
  have hS := symm_symOp_57b hR rn
  have hl := lower_57b hS (fun k => ⟨testU_57b r u w k, h.mem k⟩) (fun k => h.unit k) (g := g) hG
  refine le_trans ?_ hl
  have hg0 : 0 ≤ g⁻¹ ∨ IsEmpty K := by
    rcases isEmpty_or_nonempty K with hK | ⟨⟨k⟩⟩
    · exact Or.inr hK
    · refine Or.inl (inv_nonneg.2 ?_)
      rcases hG with hG | hG
      · exact (norm_nonneg _).trans hG
      · exact (Finset.sum_nonneg fun _ _ => sq_nonneg _).trans (hG k)
  rcases hg0 with hg0 | hK
  swap
  · simp
  refine mul_le_mul_of_nonneg_left ?_ hg0
  have e : (1 - η) / (1 + εW ^ 2) ^ 2 * ∑ k, (cp + gval k) ^ 2 - 2 / η * ∑ k, (sigK_57b gp (u k) - gval k) ^ 2 -
      2 / η * εW ^ 4 * Fintype.card K * rn ^ 2 = ∑ k, ((1 - η) / (1 + εW ^ 2) ^ 2 * (cp + gval k) ^ 2 -
        2 / η * (sigK_57b gp (u k) - gval k) ^ 2 - 2 / η * εW ^ 4 * rn ^ 2) := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]; ring
  rw [e]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [h.quad hR rn k, Complex.ofReal_re, sigK_add_const_57b (h.uunit k) (mem_testU_57b h hg k)]
  have h1 := kl_b_scalar (r k) (cp + gval k) (sigK_57b gp (u k) - gval k) rn εW η (h.r_ge k).1 (h.r_le k) (h.r_ge k).2 hη hη1
  refine h1.trans (le_of_eq ?_)
  ring

/-- **`lem:kl-main`(c).** `μ(Ω) = tr{Π(1⊕0)Π}`, and `tr(E²) ≥ ¼r_n²(n - μ(Ω)/δ) - δ∫r_p²dμ` for `δ ∈ (0,¼]`, `n = dim V`. -/
theorem kl_c_57b {rp : Ω → ℝ} (hr : Adm_57b V rp) (rn : ℝ) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 4) :
    1 / 4 * rn ^ 2 * (Module.finrank ℂ V - (specMeas_57b V).real Set.univ / δ) - δ * ∫ ω, rp ω ^ 2 ∂(specMeas_57b V) ≤
      trSq_57b (symOp_57b V rp rn) := by
  have h1 := adm_const_57b (V := V) 1
  have hquad1 : ∀ w : V, (⟪(w : HS_57b ν β), symOp_57b V (fun _ => 1) 0 w⟫_ℂ).re = ‖(w : HS_57b ν β).fst‖ ^ 2 := fun w => by
    rw [quad_symOp_57b h1, Complex.ofReal_re, zero_mul, add_zero]; simp only [one_mul]; exact int_norm_sq_57b _
  obtain ⟨φ, hφ⟩ := noise_57b (symm_symOp_57b hr rn) (symm_symOp_57b h1 0) (fun w => by rw [hquad1]; positivity) hδ
    (by positivity : 0 ≤ 1 / 4 * rn ^ 2) (fun w => ‖symOp_57b V rp 0 w‖ ^ 2) (fun w => sq_nonneg _) fun w hw hwδ => by
      rw [hquad1] at hwδ
      set A := ∫ ω, rp ω * ‖(w : HS_57b ν β).fst ω‖ ^ 2 ∂ν with hA
      set a := ‖(w : HS_57b ν β).fst‖ ^ 2 with ha
      set b := ‖(w : HS_57b ν β).snd‖ ^ 2 with hb
      have hab : a + b = 1 := by
        have h2 := WithLp.prod_norm_sq_eq_of_L2 (w : HS_57b ν β)
        have h3 : ‖(w : HS_57b ν β)‖ = 1 := hw
        rw [h3, one_pow] at h2; exact h2.symm
      -- `A² ≤ δ‖r_pw₁‖²`
      have hAle : A ^ 2 ≤ δ * ‖symOp_57b V rp 0 w‖ ^ 2 := by
        have h2 := inner_mulL_57b (hr _ w.2)
        have h3 := norm_inner_le_norm (𝕜 := ℂ) (w : HS_57b ν β).fst (mulL_57b rp (w : HS_57b ν β).fst)
        rw [h2, Complex.norm_real, Real.norm_eq_abs] at h3
        have h4 := pow_le_pow_left₀ (abs_nonneg _) h3 2
        rw [sq_abs, mul_pow] at h4
        have h5 : ‖symOp_57b V rp 0 w‖ ^ 2 = ‖mulL_57b rp (w : HS_57b ν β).fst‖ ^ 2 := by
          rw [symOp_apply_57b hr, WithLp.prod_norm_sq_eq_of_L2]
          show ‖mulL_57b rp (w : HS_57b ν β).fst‖ ^ 2 + ‖((0 : ℝ) : ℂ) • (w : HS_57b ν β).snd‖ ^ 2 = _
          simp
        rw [h5]
        exact h4.trans (mul_le_mul_of_nonneg_right hwδ (sq_nonneg _))
      rw [quad_symOp_57b hr, Complex.ofReal_re]
      have hb1 : 1 / 4 ≤ b ^ 2 / 2 := by nlinarith
      nlinarith [sq_nonneg (rn * b + 2 * A), mul_le_mul_of_nonneg_left hb1 (sq_nonneg rn)]
  rw [hs_eq_int_57b φ hr, mass_57b.2] at hφ
  exact hφ

/-- **`lem:kl-main`(d)**, for the trace, the mass and the integral of (c). -/
theorem kl_d_57b {rp : Ω → ℝ} (hr : Adm_57b V rp) (rn : ℝ) {Q N' c₁ C₁ C₂ : ℝ} (hc₁ : 0 < c₁) (hC₂ : 0 < C₂) (hQ : 0 ≤ Q)
    (hb : c₁ * Q - C₁ * N' * rn ^ 2 - C₁ ≤ trSq_57b (symOp_57b V rp rn))
    (hI : ∫ ω, rp ω ^ 2 ∂(specMeas_57b V) ≤ C₂ * (Q + 1))
    (hN : (specMeas_57b V).real Set.univ ≤ min (1 / 4) (c₁ / (2 * C₂)) * Module.finrank ℂ V / 2)
    (hN' : C₁ * N' ≤ Module.finrank ℂ V / 32) :
    c₁ / 4 * Q + 1 / 32 * Module.finrank ℂ V * rn ^ 2 - (C₁ / 2 + c₁ / 4) ≤ trSq_57b (symOp_57b V rp rn) := by
  have := kl_combination _ Q (∫ ω, rp ω ^ 2 ∂(specMeas_57b V)) _ _ N' rn c₁ C₁ C₂ hc₁ hC₂ hQ (Nat.cast_nonneg _) hb
    (fun δ h1 h2 => kl_c_57b hr rn h1 h2) hI (integral_nonneg fun _ => sq_nonneg _) hN hN'
  refine le_trans (le_of_eq ?_) this
  ring

/-- **`lem:kl-main`(e)**: without noise (`w₂ = 0` on `V`). -/
theorem kl_e_57b (hV : ∀ w ∈ V, (w : HS_57b ν β).snd = 0) {gp : Ω → ℝ} (hg : Adm_57b V gp) (cp rn : ℝ) :
    trSq_57b (symOp_57b V (fun ω => cp + gp ω) rn) = Module.finrank ℂ V * cp ^ 2 +
        2 * cp * ∫ ω, gp ω ∂(specMeas_57b V) + trSq_57b (symOp_57b V gp 0) ∧
      (0 < Module.finrank ℂ V → 1 / 2 * Module.finrank ℂ V * cp ^ 2 + trSq_57b (symOp_57b V gp 0) -
        2 * (Module.finrank ℂ V : ℝ)⁻¹ * (∫ ω, gp ω ∂(specMeas_57b V)) ^ 2 ≤
          trSq_57b (symOp_57b V (fun ω => cp + gp ω) rn)) := by
  have e : trSq_57b (symOp_57b V (fun ω => cp + gp ω) rn) = Module.finrank ℂ V * cp ^ 2 +
        2 * cp * ∫ ω, gp ω ∂(specMeas_57b V) + trSq_57b (symOp_57b V gp 0) := by
    rw [symOp_snd_57b hV ((adm_const_57b cp).add hg) rn (cp + 0), symOp_add_57b (adm_const_57b cp) hg, symOp_const_57b,
      trSq_const_add_57b, trC_eq_int_57b hg]
  refine ⟨e, fun hn => ?_⟩
  rw [e]
  have hn' : (0 : ℝ) < Module.finrank ℂ V := by exact_mod_cast hn
  set m : ℝ := (Module.finrank ℂ V : ℝ)
  set x := ∫ ω, gp ω ∂(specMeas_57b V)
  have h1 : 0 ≤ 1 / 2 * m⁻¹ * (m * cp + 2 * x) ^ 2 := by positivity
  have h2 : 1 / 2 * m⁻¹ * (m * cp + 2 * x) ^ 2 = 1 / 2 * m * cp ^ 2 + 2 * cp * x + 2 * m⁻¹ * x ^ 2 := by
    field_simp; ring
  linarith

end General

/-- `I + R` with `1 + R` valued in `[c₀,C₀]` has its spectrum on `V` in `[c₀,C₀]`. -/
theorem spec_of_range_57b {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} {β : Type*} [Fintype β]
    {V : Submodule ℂ (HS_57b ν β)} [FiniteDimensional ℂ V] {rp : Ω → ℝ} (hr : Adm_57b V rp) (rn : ℝ) {c₀ C₀ : ℝ}
    (h : ∀ ω, c₀ ≤ 1 + rp ω ∧ 1 + rp ω ≤ C₀) (hn : (∀ w ∈ V, (w : HS_57b ν β).snd = 0) ∨ (c₀ ≤ 1 + rn ∧ 1 + rn ≤ C₀)) :
    SpecV_57b (symOp_57b V rp rn) c₀ C₀ := by
  refine (specV_iff_57b (symm_symOp_57b hr rn) c₀ C₀).2 fun w => ?_
  rw [quad_symOp_57b hr, Complex.ofReal_re]
  have h0 : ‖w‖ ^ 2 = ‖(w : HS_57b ν β).fst‖ ^ 2 + ‖(w : HS_57b ν β).snd‖ ^ 2 := WithLp.prod_norm_sq_eq_of_L2 _
  have hi := hr.int_one w.2
  have hi1 : Integrable (fun ω => ‖(w : HS_57b ν β).fst ω‖ ^ 2) ν :=
    (Lp.memLp _).integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
  have e1 := int_norm_sq_57b (w : HS_57b ν β).fst
  have h1 : c₀ * ‖(w : HS_57b ν β).fst‖ ^ 2 ≤ ‖(w : HS_57b ν β).fst‖ ^ 2 + ∫ ω, rp ω * ‖(w : HS_57b ν β).fst ω‖ ^ 2 ∂ν := by
    rw [← e1, ← integral_const_mul, ← integral_add hi1 hi]
    exact integral_mono (hi1.const_mul _) (hi1.add hi) fun ω => by
      simp only; nlinarith [mul_le_mul_of_nonneg_right (h ω).1 (sq_nonneg ‖(w : HS_57b ν β).fst ω‖)]
  have h2 : ‖(w : HS_57b ν β).fst‖ ^ 2 + ∫ ω, rp ω * ‖(w : HS_57b ν β).fst ω‖ ^ 2 ∂ν ≤ C₀ * ‖(w : HS_57b ν β).fst‖ ^ 2 := by
    rw [← e1, ← integral_const_mul, ← integral_add hi1 hi]
    exact integral_mono (hi1.add hi) (hi1.const_mul _) fun ω => by
      simp only; nlinarith [mul_le_mul_of_nonneg_right (h ω).2 (sq_nonneg ‖(w : HS_57b ν β).fst ω‖)]
  rw [h0]
  rcases hn with hn | hn
  · rw [hn _ w.2]; simp only [norm_zero]; constructor <;> nlinarith
  · have h3 := mul_le_mul_of_nonneg_right hn.1 (sq_nonneg ‖(w : HS_57b ν β).snd‖)
    have h4 := mul_le_mul_of_nonneg_right hn.2 (sq_nonneg ‖(w : HS_57b ν β).snd‖)
    constructor <;> nlinarith

/-! ### The paper's designs -/

lemma snd_zero_57b {d n : ℕ} {f₀ : EuclideanSpace ℝ (Fin d) → ℝ} (hI : Integrable f₀) (hpos : ∀ ω, 0 < f₀ ω)
    {t : Fin n → EuclideanSpace ℝ (Fin d)} :
    ∀ w ∈ VD_57b f₀ 0 t, (w : HS_57b (nuF_57b f₀) (Fin n)).snd = 0 := fun w hw => by
  obtain ⟨a, -, -, h⟩ := mem_VD_57b hI hpos hw
  ext k; rw [h k]; simp

/-- **`lem:kl-main`** (supp/tool_kl.tex) for `n` locations `t` in `ℝ^d`, noise s.d. `s = σ_ε` (`s = 0`: no noise, distinct
locations), `P₀ = N(0, Σ[f₀]+σ_ε²I)`, `P_p = N(0, Σ[f_p]+σ_ε²(p)I)` (`sp = σ_ε(p)`), `∫f_p²/f₀ < ∞` (`DensP_57b`);
`V = VD_57b f₀ s t`, `r_p = f_p/f₀ - 1`, `r_n = σ_ε²(p)/σ_ε² - 1` (`0` without noise), `tr(E_p²)` = `trSq_57b (symOp_57b V r_p r_n)`
`= tr(Σ₀⁻¹(Σ_p-Σ₀)Σ₀⁻¹(Σ_p-Σ₀))` (last conjunct), `μ = μ_T = muT_55e f₀ s t`, and `r_p = c_p + g_p`.
Conjuncts: (a) (constants before everything) with the instance `1+R_p ∈ [c₀,C₀]`; then, for each `p`, (b), (c), (d), (e). -/
theorem lem_kl_main_paper_57b :
    -- (a)
    (∀ c₀ C₀ : ℝ, 0 < c₀ → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ {d n : ℕ} {f₀ fp : EuclideanSpace ℝ (Fin d) → ℝ} {s sp : ℝ} {t : Fin n → EuclideanSpace ℝ (Fin d)},
        Integrable f₀ → (∀ ω, 0 < f₀ ω) → (∀ ω, f₀ (-ω) = f₀ ω) → Measurable f₀ → DensP_57b f₀ fp →
        (s = 0 → sp = 0) → (s ≠ 0 ∨ Function.Injective t) →
        (SpecV_57b (symOp_57b (VD_57b f₀ s t) (rP_57b f₀ fp) (rN_57b s sp)) c₀ C₀ ∨
          (∀ ω, c₀ ≤ 1 + rP_57b f₀ fp ω ∧ 1 + rP_57b f₀ fp ω ≤ C₀) ∧ (s ≠ 0 → c₀ ≤ 1 + rN_57b s sp ∧ 1 + rN_57b s sp ≤ C₀)) →
        let T := trSq_57b (symOp_57b (VD_57b f₀ s t) (rP_57b f₀ fp) (rN_57b s sp))
        let K₁ := (InformationTheory.klDiv (multivariateGaussian 0 (Sig_57b fp sp t))
          (multivariateGaussian 0 (Sig_57b f₀ s t))).toReal
        let K₂ := (InformationTheory.klDiv (multivariateGaussian 0 (Sig_57b f₀ s t))
          (multivariateGaussian 0 (Sig_57b fp sp t))).toReal
        c * T ≤ K₁ ∧ K₁ ≤ C * T ∧ c * T ≤ K₂ ∧ K₂ ≤ C * T) ∧
    ∀ {d n : ℕ} {f₀ fp : EuclideanSpace ℝ (Fin d) → ℝ} {s sp : ℝ} {t : Fin n → EuclideanSpace ℝ (Fin d)},
      Integrable f₀ → (∀ ω, 0 < f₀ ω) → (∀ ω, f₀ (-ω) = f₀ ω) → Measurable f₀ → DensP_57b f₀ fp →
      (s = 0 → sp = 0) → (s ≠ 0 ∨ Function.Injective t) →
      ∀ (cp : ℝ) (gp : EuclideanSpace ℝ (Fin d) → ℝ), (∀ ω, rP_57b f₀ fp ω = cp + gp ω) →
      let T := trSq_57b (symOp_57b (VD_57b f₀ s t) (rP_57b f₀ fp) (rN_57b s sp))
      -- (b)
      (∀ {K : Type} [Fintype K] (r : K → ℝ) (u : K → Lp ℂ 2 (nuF_57b f₀)) (w : K → EuclideanSpace ℂ (Fin n)) (εW : ℝ),
        TestVec_57b (VD_57b f₀ s t) r u w εW → ∀ g : ℝ,
        (‖gramOp_57b (testU_57b r u w)‖ ≤ g ∨ ∀ k, ∑ l, ‖⟪testU_57b r u w k, testU_57b r u w l⟫_ℂ‖ ^ 2 ≤ g) →
        ∀ (pt : K → EuclideanSpace ℝ (Fin d)) (η : ℝ), 0 < η → η ≤ 1 →
        g⁻¹ * ((1 - η) / (1 + εW ^ 2) ^ 2 * ∑ k, rP_57b f₀ fp (pt k) ^ 2 -
          2 / η * ∑ k, (sigK_57b gp (u k) - gp (pt k)) ^ 2 - 2 / η * εW ^ 4 * Fintype.card K * rN_57b s sp ^ 2) ≤ T) ∧
      -- (c)
      (trC_57b (symOp_57b (VD_57b f₀ s t) (fun _ => 1) 0) = (muT_55e f₀ s t).real Set.univ ∧
        ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 4 →
          1 / 4 * rN_57b s sp ^ 2 * (n - (muT_55e f₀ s t).real Set.univ / δ) -
            δ * ∫ ω, rP_57b f₀ fp ω ^ 2 ∂(muT_55e f₀ s t) ≤ T) ∧
      -- (d)
      (∀ Q N' c₁ C₁ C₂ : ℝ, 0 < c₁ → 0 < C₂ → 0 ≤ Q → c₁ * Q - C₁ * N' * rN_57b s sp ^ 2 - C₁ ≤ T →
        ∫ ω, rP_57b f₀ fp ω ^ 2 ∂(muT_55e f₀ s t) ≤ C₂ * (Q + 1) →
        ((muT_55e f₀ s t).real Set.univ ≤ min (1 / 4) (c₁ / (2 * C₂)) * n / 2 ∨
          (muT_55e f₀ s t).real Set.univ ≤ N' ∧ N' ≤ min (1 / 4) (c₁ / (2 * C₂)) * n / 2) → C₁ * N' ≤ n / 32 →
        c₁ / 4 * Q + 1 / 32 * n * rN_57b s sp ^ 2 - (C₁ / 2 + c₁ / 4) ≤ T) ∧
      -- (e)
      (s = 0 → T = n * cp ^ 2 + 2 * cp * ∫ ω, gp ω ∂(muT_55e f₀ s t) + trSq_57b (symOp_57b (VD_57b f₀ s t) gp 0) ∧
        (0 < n → 1 / 2 * n * cp ^ 2 + trSq_57b (symOp_57b (VD_57b f₀ s t) gp 0) -
          2 * (n : ℝ)⁻¹ * (∫ ω, gp ω ∂(muT_55e f₀ s t)) ^ 2 ≤ T)) ∧
      -- `tr(E_p²)` in terms of the covariance matrices
      T = ((Sig_57b f₀ s t)⁻¹ * (Sig_57b fp sp t - Sig_57b f₀ s t) *
        ((Sig_57b f₀ s t)⁻¹ * (Sig_57b fp sp t - Sig_57b f₀ s t))).trace := by
  refine ⟨fun c₀ C₀ hc₀ => ?_, ?_⟩
  · obtain ⟨c, C, hc, hC, h⟩ := kl_two_sided_57b (C₀ := C₀) hc₀
    refine ⟨c, C, hc, hC, fun {d n f₀ fp s sp t} hI hpos hev hfm hp hs hst hsp => ?_⟩
    refine h hI hpos hev hfm hp hs hst ?_
    rcases hsp with hsp | ⟨h1, h2⟩
    · exact hsp
    · obtain ⟨hrm, -, hr2⟩ := hp.rP_facts hI hpos hev hfm
      refine spec_of_range_57b (adm_design_57b hI hpos hfm hrm hr2) _ h1 ?_
      by_cases h0 : s = 0
      · subst h0; exact Or.inl (snd_zero_57b hI hpos)
      · exact Or.inr (h2 h0)
  · intro d n f₀ fp s sp t hI hpos hev hfm hp hs hst cp gp hcg T
    obtain ⟨hrm, hre, hr2⟩ := hp.rP_facts hI hpos hev hfm
    have hr := adm_design_57b (s := s) (t := t) hI hpos hfm hrm hr2
    have egp : gp = fun ω => rP_57b f₀ fp ω - cp := funext fun ω => by rw [hcg]; ring
    have er : rP_57b f₀ fp = fun ω => cp + gp ω := funext hcg
    have hg : Adm_57b (VD_57b f₀ s t) gp := by rw [egp]; exact hr.sub (adm_const_57b cp)
    have hμ := specMeas_design_57b (s := s) (t := t) hI hpos hev hfm hst
    obtain ⟨hfr, -, htr⟩ := trSq_design_57b (s := s) (t := t) hI hpos hev hfm hst hrm hre hr2 (rN_57b s sp)
    refine ⟨?_, ⟨?_, fun δ h1 h2 => ?_⟩, ?_, ?_, ?_⟩
    · intro K _ r u w εW h g hG pt η hη hη1
      have := kl_b_57b h hg cp (rN_57b s sp) hG (fun k => gp (pt k)) hη hη1
      rw [← er] at this
      simpa only [hcg] using this
    · rw [mass_57b.2, hμ]
    · have := kl_c_57b hr (rN_57b s sp) h1 h2
      rwa [hμ, hfr] at this
    · intro Q N' c₁ C₁ C₂ h1 h2 h3 h4 h5 h6 h7
      have := kl_d_57b hr (rN_57b s sp) h1 h2 h3 h4 (by rwa [hμ])
        (by rw [hμ, hfr]; rcases h6 with h6 | h6; exacts [h6, h6.1.trans h6.2]) (by rwa [hfr])
      rwa [hfr] at this
    · intro h0
      subst h0
      have := kl_e_57b (snd_zero_57b hI hpos) hg cp (rN_57b 0 sp)
      rw [← er, hμ, hfr] at this
      exact this
    · show T = _
      rw [Sig_add_57b hp hI hpos hs t, add_sub_cancel_left]; exact htr

end MLEJets.TV57b

#print axioms MLEJets.TV57b.lem_kl_main_paper_57b
