import MLEJets.Bridge.LemTrRepPaper_57g

/-!
# `lem:qucommute`, paper form

Paper: `supp/part1.tex`, Lemma `lem:qucommute`. Setting: `TrSetting_57g`: `H = L²(f₀) ⊕ ℓ²`, any design, with or without noise,
`S_J = g_J ⊕ c_JI`, `S_b = g_b ⊕ c_bI` multiplication operators with `∫g²f₀ < ∞` (not bounded). `S_JΠ = GPi_57g`,
`ΠS_JΠ = cmp_57g`, `tr(ΠS_JΠS_b) = tr(ΠS_JΠ·ΠS_bΠ)`, and `ΠS_JS_bΠ = (S_JΠ)*(S_bΠ)` (`prodCmp_57g`; `prodCmp_eq_57g`: this is
`Π(S_JS_b)Π`, the compression of multiplication by `g_Jg_b ⊕ c_Jc_b`, whenever `∫(g_Jg_b)²f₀ < ∞`).
`lem_qucommute_paper_57g`: for a sequence of designs, densities, noise levels and symbols; the `o(1)` depends only on `S_J`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace MLEJets.TrR57g

open MeasureTheory Matrix GaussianLean MLEJets.TraceR56g MLEJets.TrSigmaR55e Filter Topology
open scoped InnerProductSpace ComplexConjugate

variable {d n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- `ΠS_JS_bΠ = (S_JΠ)*(S_bΠ)`. -/
def prodCmp_57g (f₀ : EuclideanSpace ℝ (Fin d) → ℝ) (s : ℝ) (t : Fin n → EuclideanSpace ℝ (Fin d))
    (gJ : EuclideanSpace ℝ (Fin d) → ℝ) (cJ : ℝ) (gb : EuclideanSpace ℝ (Fin d) → ℝ) (cb : ℝ) :
    HE_57g f₀ n →L[ℂ] HE_57g f₀ n :=
  ContinuousLinearMap.adjoint (GPi_57g f₀ s t gJ cJ) ∘L GPi_57g f₀ s t gb cb

section

variable {f₀ : EuclideanSpace ℝ (Fin d) → ℝ} {s : ℝ} {t : Fin n → EuclideanSpace ℝ (Fin d)}

lemma GPi_obs_57g (hf : Dens_57g f₀) (ht : GoodPts_57g s t) {g : E → ℝ} (hg : Symb_57g f₀ g) (c : ℝ) (k : Fin n) :
    GPi_57g f₀ s t g c (obs_57g f₀ s t k) = Gobs_57g f₀ s t g c k := by
  rw [GPi_apply_57g hf ht hg, Pi_obs_57g, act_obs_57g hf hg]

lemma prodCmp_gen_57g (gJ : E → ℝ) (cJ : ℝ) (gb : E → ℝ) (cb : ℝ) : prodCmp_57g f₀ s t gJ cJ gb cb =
    genOp_57g (obs_57g f₀ s t) (fun k => ContinuousLinearMap.adjoint (GPi_57g f₀ s t gJ cJ) (Gobs_57g f₀ s t gb cb k))
      (Sig0_57g f₀ s t)⁻¹ := by
  exact comp_genOp_57g (ContinuousLinearMap.adjoint (GPi_57g f₀ s t gJ cJ)) (obs_57g f₀ s t) (Gobs_57g f₀ s t gb cb) _

lemma inner_adj_57g (hf : Dens_57g f₀) (ht : GoodPts_57g s t) {gJ gb : E → ℝ} (hJ : Symb_57g f₀ gJ) (hb : Symb_57g f₀ gb)
    (cJ cb : ℝ) (l k : Fin n) :
    ⟪obs_57g f₀ s t l, ContinuousLinearMap.adjoint (GPi_57g f₀ s t gJ cJ) (Gobs_57g f₀ s t gb cb k)⟫_ℂ =
      ((Mmat_57g f₀ s t (fun ω => gJ ω * gb ω) (cJ * cb) l k : ℝ) : ℂ) := by
  rw [ContinuousLinearMap.adjoint_inner_right, GPi_obs_57g hf ht hJ, inner_Gobs_57g hf hJ hb]

/-- `tr(ΠS_JS_bΠ) = tr(Σ₀⁻¹M[S_JS_b])`. -/
lemma hasTr_prodCmp_57g (hf : Dens_57g f₀) (ht : GoodPts_57g s t) {gJ gb : E → ℝ} (hJ : Symb_57g f₀ gJ)
    (hb : Symb_57g f₀ gb) (cJ cb : ℝ) : HasTr_56g (prodCmp_57g f₀ s t gJ cJ gb cb)
      (((Sig0_57g f₀ s t)⁻¹ * Mmat_57g f₀ s t (fun ω => gJ ω * gb ω) (cJ * cb)).trace : ℝ) := by
  have key := hasTr_genOp_57g (obs_57g f₀ s t)
    (fun k => ContinuousLinearMap.adjoint (GPi_57g f₀ s t gJ cJ) (Gobs_57g f₀ s t gb cb k)) (Sig0_57g f₀ s t)⁻¹
  rw [prodCmp_gen_57g]
  convert key using 1
  simp only [inner_adj_57g hf ht hJ hb, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  push_cast; rfl

/-- `ΠS_JS_bΠ` is the compression of multiplication by `g_Jg_b ⊕ c_Jc_b`. -/
theorem prodCmp_eq_57g (hf : Dens_57g f₀) (ht : GoodPts_57g s t) {gJ gb : E → ℝ} (hJ : Symb_57g f₀ gJ)
    (hb : Symb_57g f₀ gb) (hJb : Symb_57g f₀ fun ω => gJ ω * gb ω) (cJ cb : ℝ) :
    prodCmp_57g f₀ s t gJ cJ gb cb = cmp_57g f₀ s t (fun ω => gJ ω * gb ω) (cJ * cb) := by
  have hc : cmp_57g f₀ s t (fun ω => gJ ω * gb ω) (cJ * cb) = genOp_57g (obs_57g f₀ s t)
      (fun k => Pi_57g f₀ s t (Gobs_57g f₀ s t (fun ω => gJ ω * gb ω) (cJ * cb) k)) (Sig0_57g f₀ s t)⁻¹ :=
    comp_genOp_57g _ _ _ _
  rw [prodCmp_gen_57g, hc]
  congr 1
  funext k
  -- both sides are in `V` and have the same inner products with the `v_l`
  have hV : ∀ y, ContinuousLinearMap.adjoint (GPi_57g f₀ s t gJ cJ) y ∈ VE_57g f₀ s t := by
    intro y
    have h1 : GPi_57g f₀ s t gJ cJ = GPi_57g f₀ s t gJ cJ ∘L Pi_57g f₀ s t := by
      ext1 x
      rw [ContinuousLinearMap.comp_apply, GPi_apply_57g hf ht hJ, GPi_apply_57g hf ht hJ]
      congr 1
      exact (Submodule.starProjection_eq_self_iff.2 (Submodule.starProjection_apply_mem _ _)).symm
    have h2 : ContinuousLinearMap.adjoint (GPi_57g f₀ s t gJ cJ) y =
        Pi_57g f₀ s t (ContinuousLinearMap.adjoint (GPi_57g f₀ s t gJ cJ) y) := by
      refine ext_inner_left ℂ fun x => ?_
      rw [← inner_Pi_57g, ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right]
      conv_lhs => rw [h1, ContinuousLinearMap.comp_apply]
    rw [h2]; exact Submodule.starProjection_apply_mem _ _
  have hdiff : ContinuousLinearMap.adjoint (GPi_57g f₀ s t gJ cJ) (Gobs_57g f₀ s t gb cb k) -
      Pi_57g f₀ s t (Gobs_57g f₀ s t (fun ω => gJ ω * gb ω) (cJ * cb) k) ∈ VE_57g f₀ s t :=
    Submodule.sub_mem _ (hV _) (Submodule.starProjection_apply_mem _ _)
  rw [← sub_eq_zero, ← inner_self_eq_zero (𝕜 := ℂ)]
  refine Submodule.span_induction (p := fun w _ => ⟪w, ContinuousLinearMap.adjoint (GPi_57g f₀ s t gJ cJ)
    (Gobs_57g f₀ s t gb cb k) - Pi_57g f₀ s t (Gobs_57g f₀ s t (fun ω => gJ ω * gb ω) (cJ * cb) k)⟫_ℂ = 0) ?_ ?_ ?_ ?_ hdiff
  · rintro _ ⟨l, rfl⟩
    rw [inner_sub_right, inner_adj_57g hf ht hJ hb, inner_obs_Pi_57g, inner_obs_Gobs_57g hf hJb, sub_self]
  · simp
  · intro a c _ _ ha hc; rw [inner_add_left, ha, hc, add_zero]
  · intro r a _ ha; rw [inner_smul_left, ha, mul_zero]

/-- **Quantitative form**: `(tr(ΠS_JΠS_b) - tr(ΠS_JS_bΠ))² ≤ (‖S_JΠ‖² - ‖ΠS_JΠ‖²)‖S_bΠ‖²`, `‖ΠS_JΠ‖ ≤ ‖S_JΠ‖` (HS norms). -/
lemma qucommute_quant_57g (hf : Dens_57g f₀) (ht : GoodPts_57g s t) {gJ gb : E → ℝ} (hJ : Symb_57g f₀ gJ)
    (hb : Symb_57g f₀ gb) (cJ cb : ℝ) {A1 A2 Hb T1 T2 : ℝ} (hA1 : HasHS_56g (GPi_57g f₀ s t gJ cJ) A1)
    (hA2 : HasHS_56g (cmp_57g f₀ s t gJ cJ) A2) (hHb : HasHS_56g (GPi_57g f₀ s t gb cb) Hb)
    (hT1 : HasTr_56g (cmp_57g f₀ s t gJ cJ ∘L cmp_57g f₀ s t gb cb) (T1 : ℂ))
    (hT2 : HasTr_56g (prodCmp_57g f₀ s t gJ cJ gb cb) (T2 : ℂ)) :
    0 ≤ A2 ∧ 0 ≤ Hb ∧ A2 ≤ A1 ∧ (T1 - T2) ^ 2 ≤ (A1 - A2) * Hb := by
  have huniq : ∀ {T : HE_57g f₀ n →L[ℂ] HE_57g f₀ n} {a b : ℝ}, HasHS_56g T a → HasHS_56g T b → a = b :=
    fun h h' => le_antisymm (HasHS_le_56g h h' fun _ => le_rfl) (HasHS_le_56g h' h fun _ => le_rfl)
  have hnn : ∀ {T : HE_57g f₀ n →L[ℂ] HE_57g f₀ n} {a : ℝ}, HasHS_56g T a → 0 ≤ a := fun {T a} h => by
    obtain ⟨w, b, _⟩ := exists_hilbertBasis ℂ (HE_57g f₀ n)
    exact (h _ b).nonneg fun i => sq_nonneg _
  set W := (Sig0_57g f₀ s t)⁻¹
  set MJ := Mmat_57g f₀ s t gJ cJ
  set Mb := Mmat_57g f₀ s t gb cb
  have eA1 := huniq hA1 (hasHS_GPi_57g hf ht hJ cJ)
  have eA2 := huniq hA2 (hasHS_cmp_57g hf ht hJ cJ)
  have eHb := huniq hHb (hasHS_GPi_57g hf ht hb cb)
  have eT1 : T1 = (W * MJ * W * Mb).trace := Complex.ofReal_injective (hasTr_unique_56g hT1 (hasTr_cmp_cmp_57g hf hJ hb cJ cb))
  have eT2 : T2 = (W * Mmat_57g f₀ s t (fun ω => gJ ω * gb ω) (cJ * cb)).trace :=
    Complex.ofReal_injective (hasTr_unique_56g hT2 (hasTr_prodCmp_57g hf ht hJ hb cJ cb))
  have hcm := norm_cmp_le_GPi_57g (f₀ := f₀) (s := s) (t := t)
  set A2b := (W * Mb * W * Mb).trace
  have hA2b0 : 0 ≤ A2b := hnn (hasHS_cmp_57g hf ht hb cb)
  -- linearity of `M`
  have hint : ∀ {g g' : E → ℝ}, Symb_57g f₀ g → Symb_57g f₀ g' → ∀ (j k : Fin n),
      Integrable fun ω => Real.cos ⟪ω, t j - t k⟫_ℝ * (g ω * g' ω * f₀ ω) := fun hg hg' j k =>
    (integrable_mul_cos' (symb_mul_integrable_57g hf hg hg') (t j - t k)).congr
      (Eventually.of_forall fun ω => mul_comm _ _)
  have h1s := symb_const_57g hf 1
  have hlin1 : ∀ x : ℝ, Mmat_57g f₀ s t (fun ω => gJ ω + x * gb ω) (cJ + x * cb) = MJ + x • Mb := by
    intro x
    ext j k
    simp only [MJ, Mb, Mmat_57g, Matrix.add_apply, Matrix.smul_apply, specCov, of_apply, smul_eq_mul]
    have i1 := hint hJ h1s j k
    have i2 := hint hb h1s j k
    simp only [mul_one] at i1 i2
    have : ∫ ω, Real.cos ⟪ω, t j - t k⟫_ℝ * ((gJ ω + x * gb ω) * f₀ ω) =
        (∫ ω, Real.cos ⟪ω, t j - t k⟫_ℝ * (gJ ω * f₀ ω)) + x * ∫ ω, Real.cos ⟪ω, t j - t k⟫_ℝ * (gb ω * f₀ ω) := by
      rw [← integral_const_mul, ← integral_add i1 (i2.const_mul x)]
      exact integral_congr_ae (Eventually.of_forall fun ω => by simp only; ring)
    rw [this]; ring
  have hlin2 : ∀ x : ℝ, Mmat_57g f₀ s t (fun ω => (gJ ω + x * gb ω) * (gJ ω + x * gb ω)) ((cJ + x * cb) * (cJ + x * cb)) =
      Mmat_57g f₀ s t (fun ω => gJ ω * gJ ω) (cJ * cJ) + (2 * x) • Mmat_57g f₀ s t (fun ω => gJ ω * gb ω) (cJ * cb) +
        (x ^ 2) • Mmat_57g f₀ s t (fun ω => gb ω * gb ω) (cb * cb) := by
    intro x
    ext j k
    simp only [Mmat_57g, Matrix.add_apply, Matrix.smul_apply, specCov, of_apply, smul_eq_mul]
    have i1 := hint hJ hJ j k
    have i2 := hint hJ hb j k
    have i3 := hint hb hb j k
    have : ∫ ω, Real.cos ⟪ω, t j - t k⟫_ℝ * ((gJ ω + x * gb ω) * (gJ ω + x * gb ω) * f₀ ω) =
        (∫ ω, Real.cos ⟪ω, t j - t k⟫_ℝ * (gJ ω * gJ ω * f₀ ω)) +
          2 * x * (∫ ω, Real.cos ⟪ω, t j - t k⟫_ℝ * (gJ ω * gb ω * f₀ ω)) +
          x ^ 2 * ∫ ω, Real.cos ⟪ω, t j - t k⟫_ℝ * (gb ω * gb ω * f₀ ω) := by
      have i12 : Integrable fun ω => Real.cos ⟪ω, t j - t k⟫_ℝ * (gJ ω * gJ ω * f₀ ω) +
          2 * x * (Real.cos ⟪ω, t j - t k⟫_ℝ * (gJ ω * gb ω * f₀ ω)) := i1.add (i2.const_mul (2 * x))
      rw [← integral_const_mul, ← integral_const_mul, ← integral_add i1 (i2.const_mul _),
        ← integral_add i12 (i3.const_mul _)]
      exact integral_congr_ae (Eventually.of_forall fun ω => by simp only; ring)
    rw [this]; ring
  have hquad : ∀ x : ℝ, 0 ≤ (Hb - A2b) * (x * x) + 2 * (T2 - T1) * x + (A1 - A2) := by
    intro x
    have hx : Symb_57g f₀ fun ω => gJ ω + x * gb ω := by
      refine ⟨hJ.measurable.add (hb.measurable.const_mul x), fun ω => by simp only [hJ.even, hb.even], ?_⟩
      refine ((hJ.sq.add ((symb_mul_integrable_57g hf hJ hb).const_mul (2 * x))).add (hb.sq.const_mul (x ^ 2))).congr
        (Eventually.of_forall fun ω => ?_)
      simp only [Pi.add_apply]; ring
    have h := HasHS_le_56g (hasHS_cmp_57g hf ht hx (cJ + x * cb)) (hasHS_GPi_57g hf ht hx (cJ + x * cb)) (hcm _ _)
    rw [hlin1, hlin2] at h
    have e1 : (W * (MJ + x • Mb) * W * (MJ + x • Mb)).trace = A2 + 2 * x * T1 + x ^ 2 * A2b := by
      have hc : (W * Mb * W * MJ).trace = (W * MJ * W * Mb).trace := by
        rw [Matrix.mul_assoc (W * Mb), Matrix.trace_mul_comm, ← Matrix.mul_assoc]
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, trace_add, trace_smul, smul_eq_mul, hc]
      rw [eA2, eT1]; ring
    have e2 : (W * (Mmat_57g f₀ s t (fun ω => gJ ω * gJ ω) (cJ * cJ) +
        (2 * x) • Mmat_57g f₀ s t (fun ω => gJ ω * gb ω) (cJ * cb) +
        (x ^ 2) • Mmat_57g f₀ s t (fun ω => gb ω * gb ω) (cb * cb))).trace = A1 + 2 * x * T2 + x ^ 2 * Hb := by
      simp only [Matrix.mul_add, Matrix.mul_smul, trace_add, trace_smul, smul_eq_mul]
      rw [eA1, eT2, eHb]
    rw [e1, e2] at h
    nlinarith [h]
  have h1 : A2 ≤ A1 := HasHS_le_56g hA2 hA1 (hcm _ _)
  have hd := discrim_le_zero hquad
  rw [discrim] at hd
  refine ⟨hnn hA2, hnn hHb, h1, ?_⟩
  have : (A1 - A2) * (Hb - A2b) ≤ (A1 - A2) * Hb := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  nlinarith [this, hd]

end

/-- **`lem:qucommute`.** For every `n`: design `t n` of `N n` points, truth `f₀ n`, noise level `s n`, `S_{J} = gJ n ⊕ cJ n`.
Hypothesis: `‖S_JΠ‖²_HS = ‖ΠS_JΠ‖²_HS{1+δ_n}`, `δ_n → 0`. Conclusion: with some `ε_n → 0` (depending only on `δ`), for every
`S_b = gb ⊕ cb`: `|tr(ΠS_JΠS_b) - tr(ΠS_JS_bΠ)| ≤ ε_n‖ΠS_JΠ‖_HS‖S_bΠ‖_HS` and
`tr(ΠS_JS_bΠ) = ∫g_Jg_b dμ + c_Jc_bσ_ε²tr(Σ₀⁻¹)`. -/
theorem lem_qucommute_paper_57g {N : ℕ → ℕ} {f₀ : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} {s : ℕ → ℝ}
    {t : ∀ n, Fin (N n) → EuclideanSpace ℝ (Fin d)} (hf : ∀ n, Dens_57g (f₀ n)) (ht : ∀ n, GoodPts_57g (s n) (t n))
    {gJ : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} (hJ : ∀ n, Symb_57g (f₀ n) (gJ n)) (cJ : ℕ → ℝ)
    {A1 A2 δ : ℕ → ℝ} (hA1 : ∀ n, HasHS_56g (GPi_57g (f₀ n) (s n) (t n) (gJ n) (cJ n)) (A1 n))
    (hA2 : ∀ n, HasHS_56g (cmp_57g (f₀ n) (s n) (t n) (gJ n) (cJ n)) (A2 n))
    (hδ : Tendsto δ atTop (𝓝 0)) (hsharp : ∀ᶠ n in atTop, A1 n = A2 n * (1 + δ n)) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ n in atTop, ∀ (gb : EuclideanSpace ℝ (Fin d) → ℝ) (cb : ℝ),
      Symb_57g (f₀ n) gb → ∃ T1 T2 Hb : ℝ,
        HasTr_56g (cmp_57g (f₀ n) (s n) (t n) (gJ n) (cJ n) ∘L cmp_57g (f₀ n) (s n) (t n) gb cb) (T1 : ℂ) ∧
        HasTr_56g (prodCmp_57g (f₀ n) (s n) (t n) (gJ n) (cJ n) gb cb) (T2 : ℂ) ∧
        HasHS_56g (GPi_57g (f₀ n) (s n) (t n) gb cb) Hb ∧
        |T1 - T2| ≤ ε n * √(A2 n) * √Hb ∧
        Integrable (fun ω => gJ n ω * gb ω) (muT_55e (f₀ n) (s n) (t n)) ∧
        T2 = (∫ ω, gJ n ω * gb ω ∂(muT_55e (f₀ n) (s n) (t n))) +
          cJ n * cb * s n ^ 2 * ((Sig0_57g (f₀ n) (s n) (t n))⁻¹).trace := by
  refine ⟨fun n => √|δ n|, ?_, ?_⟩
  · have := (Real.continuous_sqrt.comp continuous_abs).tendsto 0 |>.comp hδ
    simp only [Function.comp_def, abs_zero, Real.sqrt_zero] at this
    exact this
  · filter_upwards [hsharp] with n hn gb cb hb
    obtain ⟨i1, e1⟩ := integral_muT_57g (hf n) (ht n) (symb_mul_integrable_57g (hf n) (hJ n) hb)
    refine ⟨_, _, _, hasTr_cmp_cmp_57g (hf n) (hJ n) hb (cJ n) cb, hasTr_prodCmp_57g (hf n) (ht n) (hJ n) hb (cJ n) cb,
      hasHS_GPi_57g (hf n) (ht n) hb cb, ?_, i1, by rw [trace_Mmat_57g, e1]⟩
    obtain ⟨h0, h1, _, h3⟩ := qucommute_quant_57g (hf n) (ht n) (hJ n) hb (cJ n) cb (hA1 n) (hA2 n)
      (hasHS_GPi_57g (hf n) (ht n) hb cb) (hasTr_cmp_cmp_57g (hf n) (hJ n) hb (cJ n) cb)
      (hasTr_prodCmp_57g (hf n) (ht n) (hJ n) hb (cJ n) cb)
    rw [← Real.sqrt_mul (abs_nonneg _), ← Real.sqrt_mul (mul_nonneg (abs_nonneg _) h0)]
    refine Real.abs_le_sqrt (h3.trans ?_)
    refine mul_le_mul_of_nonneg_right ?_ h1
    rw [hn, show A2 n * (1 + δ n) - A2 n = A2 n * δ n by ring, mul_comm (|δ n|)]
    exact mul_le_mul_of_nonneg_left (le_abs_self _) h0

end MLEJets.TrR57g
