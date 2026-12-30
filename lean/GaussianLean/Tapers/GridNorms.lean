import GaussianLean.Tapers.GridAliasing
import GaussianLean.Tapers.Spectral

/-!
# Tapered exponentials on grids II: norms on `C_h` (`lem:taper`, quantitative core) (route 4)

Folded representation (`sec:operator`): `‖Φa‖² = ∫_{C_h} F |â|²`, `⟨Φa,Φb⟩ = ∫_{C_h} F â conj(b̂)`. For a real taper `χ`,
`q_k = \hat χ(· - k)` and `\widehat{a^k} = q_k + e_k` on `C_h` with `|e_k| ≤ E` (`alias_bound`). With the paper's
hypothesis (i) on `F` (`DensityRatio F C_f (2β)`, R3 library):

* `chiHat` is continuous, rapidly decaying, `|\hat χ(ξ)| = |𝓕χ(ξ)|` (`norm_chiHat`), so `‖q_k‖²_{L²(F)}` is R3's
  `qnorm F (𝓕χ) k`;
* `C_h` is compact (`isCompact_Ch`), and `F·X` is integrable on `C_h` for continuous `X` (`integrableOn_F_mul`);
* weighted tails: `∫_{|ω-k|>R} (1+|ω-k|)^A F |G(ω-k)|² ≤ C_f F(k) ∫_{|ζ|>R} (1+|ζ|)^{A+M_f} |G|²` (`tail_shift`);
* off `C_h`, `|ω - k| > δπ/h` for `k ∈ C_h^δ` (`dist_of_not_mem_Ch`), so
  `0 ≤ ‖q_k‖²_{L²(F)} - ∫_{C_h} F|q_k|² ≤ C_f F(k) τ_{δπ/h}` (`qnorm_sub_Ik`);
* pointwise inequalities for `|a+e|²` and the resulting comparison of `‖Φa^k‖²` with `∫_{C_h}F|q_k|²`
  (`Nk_ge`, `abs_Nk_sub_Ik`).
-/

noncomputable section
set_option linter.unusedSectionVars false
namespace GaussianLean.TaperGrid
open MeasureTheory Complex Set GaussianLean.Taper GaussianLean.Poisson
open scoped Real RealInnerProductSpace
set_option autoImplicit false

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-! ### The transform `\hat χ` -/

lemma chiHat_continuous {χ : E → ℝ} (hχ : IsTaper χ) : Continuous (chiHat χ) :=
  hχ.cplx.continuous_angFT.comp continuous_neg

lemma chiHat_rapid {χ : E → ℝ} (hχ : IsTaper χ) : RapidDecay (chiHat χ) := by
  intro N
  obtain ⟨C, hC0, hC⟩ := hχ.cplx.decay N
  exact ⟨C, hC0, fun ξ => by simpa [chiHat] using hC (-ξ)⟩

lemma chiHat_bdd {χ : E → ℝ} (hχ : IsTaper χ) : ∃ B, 0 ≤ B ∧ ∀ ξ, ‖chiHat χ ξ‖ ≤ B := by
  obtain ⟨C, hC0, hC⟩ := chiHat_rapid hχ 0
  exact ⟨C, hC0, fun ξ => by simpa using hC ξ⟩

/-- `\hat χ = 𝓕(χ(-·))`. -/
lemma chiHat_eq (χ : E → ℝ) (ξ : E) : chiHat χ ξ = angFT (cplx (fun x => χ (-x))) ξ := by
  unfold chiHat angFT
  have := integral_neg_eq_self
    (fun x : E => Complex.exp (((⟪x, -ξ⟫ : ℝ) : ℂ) * I) * cplx χ x) volume
  rw [← this]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun x => ?_
  simp only [cplx, inner_neg_left, inner_neg_right, neg_neg]

lemma IsTaper.neg' {χ : E → ℝ} (hχ : IsTaper χ) : IsTaper (fun x => χ (-x)) where
  smooth := hχ.smooth.comp contDiff_neg
  compact := hχ.compact.comp_homeomorph (Homeomorph.neg _)

lemma qnorm_chiHat (F : E → ℝ) (χ : E → ℝ) (k : E) :
    qnorm F (chiHat χ) k = qnorm F (angFT (cplx (fun x => χ (-x)))) k := by
  unfold qnorm; simp_rw [chiHat_eq]

/-! ### The cube `C_h` -/

lemma isCompact_Ch (h : ℝ) : IsCompact (Ch h : Set E) := by
  have : (Ch h : Set E) = (EuclideanSpace.equiv (Fin d) ℝ) ⁻¹'
      (Set.Icc (fun _ => -(π / h)) (fun _ => π / h)) := by
    ext ω
    simp only [Ch, mem_ofPred_eq, mem_preimage, mem_Icc, Pi.le_def, abs_le]
    constructor
    · intro hω; exact ⟨fun i => (hω i).1, fun i => (hω i).2⟩
    · intro hω i; exact ⟨hω.1 i, hω.2 i⟩
  rw [this]
  exact (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph.isCompact_preimage.2 isCompact_Icc

lemma measurableSet_Ch (h : ℝ) : MeasurableSet (Ch h : Set E) :=
  (isCompact_Ch h).isClosed.measurableSet

/-- `C_h` has finite volume (round-26 merge; was in the MLE-jets paper folder). -/
lemma volume_Ch_ne_top (h : ℝ) : volume (Ch h : Set E) ≠ ⊤ :=
  (isCompact_Ch h).measure_lt_top.ne

lemma Chd_subset_Ch {h δ : ℝ} (hh : 0 < h) (hδ : 0 ≤ δ) : (Chd h δ : Set E) ⊆ Ch h := by
  intro k hk i
  refine (hk i).trans ?_
  have : (1 - δ) * π / h ≤ π / h := by
    rw [div_le_div_iff_of_pos_right hh]; nlinarith [Real.pi_pos]
  exact this

/-- Off `C_h`, `|ω - k| > δπ/h` for `k ∈ C_h^δ`. -/
lemma dist_of_not_mem_Ch {h δ : ℝ} {ω k : E} (hω : ω ∉ Ch h) (hk : k ∈ Chd h δ) :
    δ * π / h < ‖ω - k‖ := by
  simp only [Ch, mem_ofPred_eq, not_forall, not_le] at hω
  obtain ⟨i, hi⟩ := hω
  have hki := hk i
  have h1 : |ω i| - |k i| ≤ |(ω - k) i| := by
    have := abs_sub_abs_le_abs_sub (ω i) (k i); simpa using this
  have h2 : |(ω - k) i| ≤ ‖ω - k‖ := by
    have := PiLp.norm_apply_le (ω - k) i; simpa [Real.norm_eq_abs] using this
  have : δ * π / h = π / h - (1 - δ) * π / h := by ring
  linarith

/-! ### Integrability on `C_h` -/

variable {F : EuclideanSpace ℝ (Fin d) → ℝ} {Cf Mf : ℝ}

lemma _root_.GaussianLean.Taper.DensityRatio.le_at_zero (hF : DensityRatio F Cf Mf) (ω : E) :
    F ω ≤ Cf * (1 + ‖ω‖) ^ Mf * F 0 := by
  simpa using hF.ratio ω 0

lemma integrableOn_F_mul (hF : DensityRatio F Cf Mf) {X : E → ℝ} (hX : Continuous X) (h : ℝ) :
    IntegrableOn (fun ω => F ω * X ω) (Ch h) := by
  have hcont : Continuous fun ω : E => Cf * (1 + ‖ω‖) ^ Mf * F 0 * ‖X ω‖ := by
    have : Continuous fun ω : E => (1 + ‖ω‖) ^ Mf :=
      (continuous_const.add continuous_norm).rpow_const (fun ω => Or.inl (one_add_norm_pos' ω).ne')
    fun_prop
  refine Integrable.mono' (hcont.continuousOn.integrableOn_compact (isCompact_Ch h)) ?_ ?_
  · exact (hF.meas.mul hX.measurable).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun ω => ?_
    rw [norm_mul, Real.norm_of_nonneg (hF.pos ω).le]
    exact mul_le_mul_of_nonneg_right (hF.le_at_zero ω) (norm_nonneg _)

lemma integrableOn_F (hF : DensityRatio F Cf Mf) (h : ℝ) : IntegrableOn F (Ch h) := by
  simpa using integrableOn_F_mul hF (X := fun _ : E => (1 : ℝ)) continuous_const h

/-! ### Continuity of the grid transform -/

lemma summable_gridVec {χ : E → ℝ} (hχ : IsTaper χ) {h : ℝ} (hh : 0 < h) (k : E) :
    Summable fun m : Fin d → ℤ => ‖gridVec h χ k m‖ := by
  set N : ℝ := d + 1
  have hN : (Fintype.card (Fin d) : ℝ) < N := by rw [card_fin_d]; simp only [N]; linarith
  have hN0 : 0 ≤ N := by simp only [N]; positivity
  obtain ⟨C, hC0, hC⟩ := (hχ.cplx.decay_self hN0).comp_smul hN0 hh
  refine Summable.of_nonneg_of_le (fun m => norm_nonneg _) (fun m => ?_)
    ((summable_one_add_norm_zvec hN).mul_left (h ^ d * C))
  have h1 := hC (zE m)
  simp only [cplx] at h1
  have h3 : ‖zvec m‖ ≤ ‖(zE m : E)‖ := norm_le_norm_toLp (zvec m)
  have h2 : (1 + ‖(zE m : E)‖) ^ (-N) ≤ (1 + ‖zvec m‖) ^ (-N) :=
    decay_rpow_mono (one_add_norm_pos' _) (by linarith) hN0
  unfold gridVec
  rw [norm_mul, norm_mul, Complex.norm_exp]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero, Complex.ofReal_im,
    Complex.I_im, mul_one, sub_self, Real.exp_zero, mul_one, Complex.norm_real, Real.norm_eq_abs]
  rw [abs_of_pos (pow_pos hh d)]
  have : |χ (h • zE m)| ≤ C * (1 + ‖zvec m‖) ^ (-N) := by
    rw [← Real.norm_eq_abs]
    calc ‖χ (h • zE m)‖ = ‖((χ (h • zE m) : ℝ) : ℂ)‖ := by rw [Complex.norm_real]
      _ ≤ C * (1 + ‖(zE m : E)‖) ^ (-N) := h1
      _ ≤ C * (1 + ‖zvec m‖) ^ (-N) := mul_le_mul_of_nonneg_left h2 hC0
  calc h ^ d * |χ (h • zE m)| ≤ h ^ d * (C * (1 + ‖zvec m‖) ^ (-N)) :=
        mul_le_mul_of_nonneg_left this (by positivity)
    _ = h ^ d * C * (1 + ‖zvec m‖) ^ (-N) := by ring

lemma continuous_gridFT {χ : E → ℝ} (hχ : IsTaper χ) {h : ℝ} (hh : 0 < h) (k : E) :
    Continuous (gridFT h χ k) := by
  unfold gridFT
  refine continuous_tsum (fun m => ?_) (summable_gridVec hχ hh k) (fun m ω => ?_)
  · have : Continuous fun ω : E => ⟪ω, h • zE m⟫ := continuous_id.inner continuous_const
    fun_prop
  · rw [norm_mul, Complex.norm_exp]
    simp

/-! ### Pointwise inequalities -/

lemma sq_add_le' (a e : ℂ) : ‖a + e‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖e‖ ^ 2 := by
  have := norm_add_le a e
  nlinarith [norm_nonneg (a + e), norm_nonneg a, norm_nonneg e, sq_nonneg (‖a‖ - ‖e‖)]

lemma sq_add_ge' (a e : ℂ) : ‖a‖ ^ 2 / 2 - ‖e‖ ^ 2 ≤ ‖a + e‖ ^ 2 := by
  have h := sq_add_le' (a + e) (-e)
  simp only [add_neg_cancel_right, norm_neg] at h
  linarith

lemma abs_sq_add_sub (a e : ℂ) {ε : ℝ} (hε : 0 < ε) :
    |‖a + e‖ ^ 2 - ‖a‖ ^ 2| ≤ ε * ‖a‖ ^ 2 + (1 + 1 / ε) * ‖e‖ ^ 2 := by
  set x := ‖a + e‖; set y := ‖a‖; set z := ‖e‖
  have hx : 0 ≤ x := norm_nonneg _
  have hy : 0 ≤ y := norm_nonneg _
  have hz : 0 ≤ z := norm_nonneg _
  have h1 : x ≤ y + z := norm_add_le a e
  have h2 : y ≤ x + z := by
    have := norm_add_le (a + e) (-e); simpa [x, y, z] using this
  have hamgm : 2 * y * z ≤ ε * y ^ 2 + z ^ 2 / ε := by
    have h := sq_nonneg (ε * y - z)
    rw [div_eq_mul_inv]
    have : z ^ 2 * ε⁻¹ = z ^ 2 / ε := by rw [div_eq_mul_inv]
    have key : 2 * y * z * ε ≤ ε ^ 2 * y ^ 2 + z ^ 2 := by nlinarith
    have hε' : 0 < ε⁻¹ := inv_pos.2 hε
    calc 2 * y * z = 2 * y * z * ε * ε⁻¹ := by field_simp
      _ ≤ (ε ^ 2 * y ^ 2 + z ^ 2) * ε⁻¹ := by gcongr
      _ = ε * y ^ 2 + z ^ 2 * ε⁻¹ := by field_simp
  have hbound : |x ^ 2 - y ^ 2| ≤ 2 * y * z + z ^ 2 := by
    rw [abs_le]; constructor <;> nlinarith
  have : (1 + 1 / ε) * z ^ 2 = z ^ 2 + z ^ 2 / ε := by ring
  linarith

/-! ### Tails -/

/-- **Weighted tails under the ratio bound**:
`∫_{|ω-k|>R} (1+|ω-k|)^A F(ω) |G(ω-k)|² ≤ C_f F(k) ∫_{|ζ|>R} (1+|ζ|)^{A+M_f} |G(ζ)|²`. -/
theorem tail_shift (hF : DensityRatio F Cf Mf) {G : E → ℂ} (hG : RapidDecay G) (hc : Continuous G)
    (A : ℝ) (k : E) (R : ℝ) :
    ∫ ω in {ω : E | R < ‖ω - k‖}, (1 + ‖ω - k‖) ^ A * (F ω * ‖G (ω - k)‖ ^ 2) ≤
      Cf * F k * ∫ ζ in {ζ : E | R < ‖ζ‖}, (1 + ‖ζ‖) ^ (A + Mf) * ‖G ζ‖ ^ 2 := by
  set φ : E → ℝ := fun ζ => (1 + ‖ζ‖) ^ (A + Mf) * ‖G ζ‖ ^ 2
  have hφ : Integrable φ := hG.integrable_weight_sq hc (A + Mf)
  have hS0 : MeasurableSet {ζ : E | R < ‖ζ‖} := measurableSet_lt measurable_const measurable_norm
  have hSk : MeasurableSet {ω : E | R < ‖ω - k‖} :=
    measurableSet_lt measurable_const (measurable_norm.comp (measurable_id.sub measurable_const))
  have htrans : ∫ ω in {ω : E | R < ‖ω - k‖}, φ (ω - k) = ∫ ζ in {ζ : E | R < ‖ζ‖}, φ ζ := by
    rw [← integral_indicator hSk, ← integral_indicator hS0]
    have : ({ω : E | R < ‖ω - k‖}.indicator fun ω => φ (ω - k)) =
        fun ω => ({ζ : E | R < ‖ζ‖}.indicator φ) (ω - k) := by
      ext ω; simp [Set.indicator]
    rw [this]
    exact integral_sub_right_eq_self _ k
  have hCf : 0 ≤ Cf := by linarith [hF.one_le_Cf]
  calc ∫ ω in {ω : E | R < ‖ω - k‖}, (1 + ‖ω - k‖) ^ A * (F ω * ‖G (ω - k)‖ ^ 2)
      ≤ ∫ ω in {ω : E | R < ‖ω - k‖}, Cf * F k * φ (ω - k) := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun ω => ?_)
          ((hφ.comp_sub_right k).const_mul _).integrableOn (Filter.Eventually.of_forall fun ω => ?_)
        · have := one_add_norm_pos' (ω - k); have := (hF.pos ω).le; positivity
        · have hp := one_add_norm_pos' (ω - k)
          have h1 := hF.ratio ω k
          simp only [φ]
          rw [Real.rpow_add hp]
          have : 0 ≤ (1 + ‖ω - k‖) ^ A * ‖G (ω - k)‖ ^ 2 := by positivity
          calc (1 + ‖ω - k‖) ^ A * (F ω * ‖G (ω - k)‖ ^ 2)
              = F ω * ((1 + ‖ω - k‖) ^ A * ‖G (ω - k)‖ ^ 2) := by ring
            _ ≤ (Cf * (1 + ‖ω - k‖) ^ Mf * F k) * ((1 + ‖ω - k‖) ^ A * ‖G (ω - k)‖ ^ 2) :=
                mul_le_mul_of_nonneg_right h1 this
            _ = _ := by ring
    _ = Cf * F k * ∫ ζ in {ζ : E | R < ‖ζ‖}, φ ζ := by rw [integral_const_mul, htrans]

/-- The tail `τ(A, R) = ∫_{|ζ|>R} (1+|ζ|)^A |\hat χ(ζ)|²` (the paper's `τ_R`, `τ'_{R,A}`). -/
def tauT (χ : E → ℝ) (A R : ℝ) : ℝ := ∫ ζ in {ζ : E | R < ‖ζ‖}, (1 + ‖ζ‖) ^ A * ‖chiHat χ ζ‖ ^ 2

lemma tauT_nonneg (χ : E → ℝ) (A R : ℝ) : 0 ≤ tauT χ A R :=
  setIntegral_nonneg (measurableSet_lt measurable_const measurable_norm) fun ζ _ => by
    have := one_add_norm_pos' ζ; positivity

/-- `τ(A,R) ≤ C_M (1+R)^{-M}` (from R3's `RapidDecay.tail_le`). -/
lemma tauT_le {χ : E → ℝ} (hχ : IsTaper χ) (A M : ℝ) (hM : 0 ≤ M) :
    ∃ C, 0 ≤ C ∧ ∀ R, 0 ≤ R → tauT χ A R ≤ C * (1 + R) ^ (-M) :=
  (chiHat_rapid hχ).tail_le (chiHat_continuous hχ) A M hM

/-! ### `‖q_k‖²` on `C_h` versus on `ℝ^d` -/

/-- `∫_{C_h} F |q_k|²`. -/
def Ik (F : E → ℝ) (h : ℝ) (χ : E → ℝ) (k : E) : ℝ := ∫ ω in Ch h, F ω * ‖chiHat χ (ω - k)‖ ^ 2

/-- `‖Φ a^k‖² = ∫_{C_h} F |\widehat{a^k}|²`. -/
def Nk (F : E → ℝ) (h : ℝ) (χ : E → ℝ) (k : E) : ℝ := ∫ ω in Ch h, F ω * ‖gridFT h χ k ω‖ ^ 2

/-- `0 ≤ ‖q_k‖² - ∫_{C_h} F|q_k|² ≤ C_f F(k) τ(M_f, δπ/h)` for `k ∈ C_h^δ`. -/
theorem qnorm_sub_Ik (hF : DensityRatio F Cf Mf) {χ : E → ℝ} (hχ : IsTaper χ) {h δ : ℝ} {k : E}
    (hk : k ∈ Chd h δ) :
    0 ≤ qnorm F (chiHat χ) k - Ik F h χ k ∧
      qnorm F (chiHat χ) k - Ik F h χ k ≤ Cf * F k * tauT χ Mf (δ * π / h) := by
  have hint := hF.integrable_qnorm (chiHat_rapid hχ) (chiHat_continuous hχ) k
  have hsplit := integral_add_compl (measurableSet_Ch (d := d) h) hint
  have heq : qnorm F (chiHat χ) k - Ik F h χ k =
      ∫ ω in (Ch h)ᶜ, F ω * ‖chiHat χ (ω - k)‖ ^ 2 := by
    unfold qnorm Ik; linarith
  rw [heq]
  have hnn : ∀ ω, 0 ≤ F ω * ‖chiHat χ (ω - k)‖ ^ 2 := fun ω => by have := (hF.pos ω).le; positivity
  refine ⟨setIntegral_nonneg (measurableSet_Ch h).compl fun ω _ => hnn ω, ?_⟩
  have hSk : MeasurableSet {ω : E | δ * π / h < ‖ω - k‖} :=
    measurableSet_lt measurable_const (measurable_norm.comp (measurable_id.sub measurable_const))
  calc ∫ ω in (Ch h)ᶜ, F ω * ‖chiHat χ (ω - k)‖ ^ 2
      ≤ ∫ ω in {ω : E | δ * π / h < ‖ω - k‖}, F ω * ‖chiHat χ (ω - k)‖ ^ 2 := by
        refine setIntegral_mono_set hint.integrableOn (Filter.Eventually.of_forall hnn) ?_
        exact Filter.Eventually.of_forall fun ω hω => dist_of_not_mem_Ch hω hk
    _ = ∫ ω in {ω : E | δ * π / h < ‖ω - k‖}, (1 + ‖ω - k‖) ^ (0 : ℝ) *
          (F ω * ‖chiHat χ (ω - k)‖ ^ 2) := by simp
    _ ≤ Cf * F k * tauT χ Mf (δ * π / h) := by
        have := tail_shift hF (chiHat_rapid hχ) (chiHat_continuous hχ) 0 k (δ * π / h)
        simpa [tauT] using this

/-! ### `‖Φa^k‖²` versus `∫_{C_h} F|q_k|²` -/

/-- Integrated form of the pointwise inequalities, given `|\widehat{a^k} - q_k| ≤ E` on `C_h`. -/
theorem Nk_ge (hF : DensityRatio F Cf Mf) {χ : E → ℝ} (hχ : IsTaper χ) {h : ℝ} (hh : 0 < h) (k : E)
    {Eb : ℝ} (hE : ∀ ω ∈ Ch h, ‖gridFT h χ k ω - chiHat χ (ω - k)‖ ≤ Eb) :
    Ik F h χ k / 2 - Eb ^ 2 * ∫ ω in Ch h, F ω ≤ Nk F h χ k := by
  have hq : Continuous fun ω : E => ‖chiHat χ (ω - k)‖ ^ 2 :=
    ((chiHat_continuous hχ).comp (continuous_id.sub continuous_const)).norm.pow 2
  have ha : Continuous fun ω : E => ‖gridFT h χ k ω‖ ^ 2 := (continuous_gridFT hχ hh k).norm.pow 2
  have i1 := integrableOn_F_mul hF hq h
  have i2 := integrableOn_F_mul hF ha h
  have i3 := integrableOn_F hF h
  have : Ik F h χ k / 2 - Eb ^ 2 * ∫ ω in Ch h, F ω =
      ∫ ω in Ch h, (F ω * ‖chiHat χ (ω - k)‖ ^ 2 / 2 - Eb ^ 2 * F ω) := by
    rw [integral_sub (i1.div_const 2) (i3.const_mul _), integral_div, integral_const_mul]; rfl
  rw [this]
  refine setIntegral_mono_on ((i1.div_const 2).sub (i3.const_mul _)) i2 (measurableSet_Ch h)
    fun ω hω => ?_
  have hFω := (hF.pos ω).le
  have h1 := sq_add_ge' (chiHat χ (ω - k)) (gridFT h χ k ω - chiHat χ (ω - k))
  simp only [add_sub_cancel] at h1
  have h2 : ‖gridFT h χ k ω - chiHat χ (ω - k)‖ ^ 2 ≤ Eb ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (hE ω hω) 2
  nlinarith

theorem abs_Nk_sub_Ik (hF : DensityRatio F Cf Mf) {χ : E → ℝ} (hχ : IsTaper χ) {h : ℝ} (hh : 0 < h)
    (k : E) {Eb : ℝ} (hE : ∀ ω ∈ Ch h, ‖gridFT h χ k ω - chiHat χ (ω - k)‖ ≤ Eb) {ε : ℝ} (hε : 0 < ε) :
    |Nk F h χ k - Ik F h χ k| ≤ ε * Ik F h χ k + (1 + 1 / ε) * Eb ^ 2 * ∫ ω in Ch h, F ω := by
  have hq : Continuous fun ω : E => ‖chiHat χ (ω - k)‖ ^ 2 :=
    ((chiHat_continuous hχ).comp (continuous_id.sub continuous_const)).norm.pow 2
  have ha : Continuous fun ω : E => ‖gridFT h χ k ω‖ ^ 2 := (continuous_gridFT hχ hh k).norm.pow 2
  have i1 := integrableOn_F_mul hF hq h
  have i2 := integrableOn_F_mul hF ha h
  have i3 := integrableOn_F hF h
  have hdiff : Nk F h χ k - Ik F h χ k =
      ∫ ω in Ch h, (F ω * ‖gridFT h χ k ω‖ ^ 2 - F ω * ‖chiHat χ (ω - k)‖ ^ 2) := by
    rw [integral_sub i2 i1]; rfl
  have hrhs : ε * Ik F h χ k + (1 + 1 / ε) * Eb ^ 2 * ∫ ω in Ch h, F ω =
      ∫ ω in Ch h, (ε * (F ω * ‖chiHat χ (ω - k)‖ ^ 2) + (1 + 1 / ε) * Eb ^ 2 * F ω) := by
    rw [integral_add (i1.const_mul _) (i3.const_mul _), integral_const_mul, integral_const_mul]; rfl
  rw [hdiff, hrhs]
  refine (abs_integral_le_integral_abs).trans ?_
  refine setIntegral_mono_on (i2.sub i1).abs ((i1.const_mul _).add (i3.const_mul _))
    (measurableSet_Ch h) fun ω hω => ?_
  have hFω := (hF.pos ω).le
  have h1 := abs_sq_add_sub (chiHat χ (ω - k)) (gridFT h χ k ω - chiHat χ (ω - k)) hε
  simp only [add_sub_cancel] at h1
  have h2 : ‖gridFT h χ k ω - chiHat χ (ω - k)‖ ^ 2 ≤ Eb ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (hE ω hω) 2
  rw [← mul_sub, abs_mul, abs_of_nonneg hFω]
  have hpos : 0 ≤ 1 + 1 / ε := by positivity
  calc F ω * |‖gridFT h χ k ω‖ ^ 2 - ‖chiHat χ (ω - k)‖ ^ 2|
      ≤ F ω * (ε * ‖chiHat χ (ω - k)‖ ^ 2 + (1 + 1 / ε) * ‖gridFT h χ k ω - chiHat χ (ω - k)‖ ^ 2) :=
        mul_le_mul_of_nonneg_left h1 hFω
    _ ≤ F ω * (ε * ‖chiHat χ (ω - k)‖ ^ 2 + (1 + 1 / ε) * Eb ^ 2) := by gcongr
    _ = _ := by ring

end GaussianLean.TaperGrid
