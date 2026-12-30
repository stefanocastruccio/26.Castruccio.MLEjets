import MLEJets.Bridge.HilbertTrace_56g
import GaussianLean.Tapers.GridSpecCov
import AsymptoticStats.GaussianFisherTrace

/-!
# `lem:trace`, paper form on `L²(C_h)`

Paper: `supp/tool_trace.tex`, Lemma `lem:trace` and the paragraph "Grids" before it.

**Objects.** `C_h = [-π/h,π/h]^d` (`Ch h`), the grid points `t_i = h m_i` (`m : Fin n → ℤ^d` injective),
`Σ[g]_{ij} = ∫_{ℝ^d} g(ω)cos⟨ω,t_i-t_j⟩dω = ∫ g e^{i⟨ω,t_i-t_j⟩}` (`g` even; `SigG_56g`), `Σ_θ = Σ[f_θ]`,
`g_h = foldE h g`, `F = f_{θ,h}`.
* `H = L²(C_h,dω)`, complex (`L2Ch_56g`); `v_k = F^{1/2}e_k`, `e_k(ω) = e^{-i⟨ω,t_k⟩}` (`vF_56g`): `Φa = ∑_ka_kv_k = F^{1/2}â`,
  `V = {F^{1/2}â} = span{v_k}`;
* `S = mulOp_56g s`: multiplication by the bounded function `s`, a bounded operator on `H`;
* `Π = PiV_56g`: the orthogonal projection of `H` onto `V` (Mathlib's `starProjection`); `Π = ΦΣ_θ⁻¹Φ*` is proved;
* `kerPi_56g ω η = ∑_{kl}(Σ_θ⁻¹)_{kl}v_k(ω)conj v_l(η)`: the kernel of `Π` (proved), and
  `Π(ω,ω)` is its diagonal, `diagPi_56g`;
* `HasTr_56g T c`: `∑_i⟨b_i,Tb_i⟩ = c` in every Hilbert basis of `H`; `HasHS_56g T c`: `‖T‖²_HS = c`, likewise.
* Fisher information: `E_θ[∂_jℓ ∂_kℓ]`, `ℓ` the log-density of `N(0,Σ_θ)` (Mathlib's `multivariateGaussian`).

**`lem_trace_paper_56g`** bundles all claims. `GridSymb_56g h g`: `g` is measurable, integrable, even, with (absolutely)
convergent folded series, as is implicit in `Σ[g]`, `g_h`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace MLEJets.TraceR56g

open MeasureTheory Set Matrix GaussianLean GaussianLean.TaperGrid GaussianLean.Poisson
open scoped Real InnerProductSpace ComplexConjugate ENNReal

variable {d n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- Symbols for which `Σ[g]` and `g_h` make sense: measurable, integrable, even, folded series convergent. -/
structure GridSymb_56g (h : ℝ) (g : (Fin d → ℝ) → ℝ) : Prop where
  measurable : Measurable g
  integrable : Integrable g
  even : ∀ ω, g (-ω) = g ω
  summable : ∀ ω, Summable fun q : Fin d → ℤ => g (ω + (2 * π / h) • intVec q)

/-- `Σ[g]` on the points `t_i = h m_i`. -/
def SigG_56g (h : ℝ) (m : Fin n → Fin d → ℤ) (g : (Fin d → ℝ) → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => ∫ ω, g ω * Real.cos (∑ l, ω l * (h * m i l - h * m j l))

/-! ### The folding identity for signed symbols -/

/-- `∫_{C_h} g_h = ∫ g < ∞` for `g ≥ 0`. -/
lemma foldDens_of_56g {h : ℝ} (hh : 0 < h) {g : (Fin d → ℝ) → ℝ} (hg : GridSymb_56g h g) (h0 : ∀ ω, 0 ≤ g ω) :
    FoldDens h g := by
  refine ⟨hg.integrable, hg.measurable, h0, hg.even, hg.summable, ?_⟩
  have hm := measurable_foldSum hg.measurable h
  have hn : ∀ ω, 0 ≤ foldSum h g ω := foldSum_nonneg' h0
  rw [← integrableOn_congr_set_ae (hcell_ae_eq_ccell h)]
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hn), ← lintegral_indicator (measurableSet_hcell h)]
  set φ : (Fin d → ℝ) → ℝ≥0∞ := fun ω => ENNReal.ofReal (g ω)
  have hφ : Measurable φ := hg.measurable.ennreal_ofReal
  have e1 : ∀ ω, (hcell h).indicator (fun ω => ENNReal.ofReal (foldSum h g ω)) ω =
      ∑' q : Fin d → ℤ, (hcell h).indicator (fun ω => φ (ω + (2 * π / h) • intVec q)) ω := by
    intro ω
    by_cases hω : ω ∈ hcell h
    · simp only [indicator_of_mem hω, foldSum, φ]
      exact ENNReal.ofReal_tsum_of_nonneg (fun q => h0 _) (hg.summable ω)
    · simp [indicator_of_notMem hω]
  have e2 : ∀ q : Fin d → ℤ, ∫⁻ ω, (hcell h).indicator (fun ω => φ (ω + (2 * π / h) • intVec q)) ω =
      ∫⁻ ω, (hcell h).indicator 1 (ω + (2 * π / h) • intVec (-q)) * φ ω := by
    intro q
    rw [← lintegral_add_right_eq_self (fun ω => (hcell h).indicator 1 (ω + (2 * π / h) • intVec (-q)) * φ ω)
      ((2 * π / h) • intVec q)]
    refine lintegral_congr fun ω => ?_
    have : ω + (2 * π / h) • intVec q + (2 * π / h) • intVec (-q) = ω := by
      ext i; simp [intVec]
    simp only [this]
    by_cases hω : ω ∈ hcell h <;> simp [hω]
  simp_rw [e1]
  have m1 : ∀ q : Fin d → ℤ, Measurable ((hcell h).indicator fun ω => φ (ω + (2 * π / h) • intVec q)) := fun q =>
    (hφ.comp (measurable_id.add_const _)).indicator (measurableSet_hcell h)
  have m2 : ∀ q : Fin d → ℤ, Measurable fun ω =>
      (hcell h).indicator (1 : (Fin d → ℝ) → ℝ≥0∞) (ω + (2 * π / h) • intVec (-q)) * φ ω := fun q =>
    ((measurable_one.indicator (measurableSet_hcell h)).comp (measurable_id.add_const _)).mul hφ
  rw [lintegral_tsum fun q => (m1 q).aemeasurable]
  simp_rw [e2]
  rw [← lintegral_tsum fun q => (m2 q).aemeasurable]
  have e3 : ∀ ω, ∑' q : Fin d → ℤ, (hcell h).indicator 1 (ω + (2 * π / h) • intVec (-q)) * φ ω = φ ω := by
    intro ω
    rw [tsum_eq_single (-qrep h ω)]
    · rw [neg_neg, indicator_of_mem ((hcell_mem_iff hh ω _).2 rfl)]; simp
    · intro q hq
      rw [indicator_of_notMem fun hm => hq (by rw [← (hcell_mem_iff hh ω _).1 hm, neg_neg]), zero_mul]
  simp_rw [e3]
  have := hg.integrable.2
  rwa [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall h0)] at this

lemma GridSymb_56g.comb {h : ℝ} {g g' : (Fin d → ℝ) → ℝ} (hg : GridSymb_56g h g) (hg' : GridSymb_56g h g') (a b : ℝ) :
    GridSymb_56g h fun ω => a * g ω + b * g' ω :=
  ⟨(hg.measurable.const_mul a).add (hg'.measurable.const_mul b),
    (hg.integrable.const_mul a).add (hg'.integrable.const_mul b), fun ω => by simp only [hg.even, hg'.even],
    fun ω => ((hg.summable ω).mul_left a).add ((hg'.summable ω).mul_left b)⟩

lemma GridSymb_56g.abs {h : ℝ} {g : (Fin d → ℝ) → ℝ} (hg : GridSymb_56g h g) : GridSymb_56g h fun ω => |g ω| :=
  ⟨continuous_abs.measurable.comp hg.measurable, hg.integrable.abs, fun ω => by simp only [hg.even],
    fun ω => (hg.summable ω).abs⟩

/-- The dot product as a bilinear form. -/
def dotB_56g (d : ℕ) : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) →L[ℝ] ℝ :=
  ∑ j, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) j).smulRight
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) j)

lemma dotB_apply_56g (ω x : Fin d → ℝ) : dotB_56g d ω x = ∑ j, ω j * x j := by
  simp [dotB_56g, _root_.sum_apply]

lemma SigG_eq_covMat_56g (h : ℝ) (m : Fin n → Fin d → ℤ) (g : (Fin d → ℝ) → ℝ) :
    SigG_56g h m g = covMat volume (dotB_56g d) (fun i => h • intVec (m i)) g := by
  ext i j
  simp only [SigG_56g, covMat, Matrix.of_apply, dotB_apply_56g]
  simp [intVec]

lemma SigG_transpose_56g (h : ℝ) (m : Fin n → Fin d → ℤ) (g : (Fin d → ℝ) → ℝ) :
    (SigG_56g h m g)ᵀ = SigG_56g h m g := by
  ext i j
  simp only [SigG_56g, transpose_apply, Matrix.of_apply]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  simp only
  rw [← Real.cos_neg, ← Finset.sum_neg_distrib]
  congr 2
  exact Finset.sum_congr rfl fun l _ => by ring

/-- **`eq:form`, entries, signed `g`**: `Σ[g]_{ij} = ∫_{C_h}g_h conj(e_i)e_j`. -/
lemma SigG_entry_56g {h : ℝ} (hh : 0 < h) (m : Fin n → Fin d → ℤ) {g : (Fin d → ℝ) → ℝ} (hg : GridSymb_56g h g)
    (i j : Fin n) : ((SigG_56g h m g i j : ℝ) : ℂ) =
      ∫ ω in Ch h, ((foldE h g ω : ℝ) : ℂ) * (conj (gwave h (m i) ω) * gwave h (m j) ω) := by
  set p : (Fin d → ℝ) → ℝ := fun ω => 1 / 2 * |g ω| + 1 / 2 * g ω
  set q : (Fin d → ℝ) → ℝ := fun ω => 1 / 2 * |g ω| + (-1 / 2) * g ω
  have hpS : GridSymb_56g h p := hg.abs.comb hg _ _
  have hqS : GridSymb_56g h q := hg.abs.comb hg _ _
  have hp : FoldDens h p := foldDens_of_56g hh hpS fun ω => by
    simp only [p]; linarith [neg_abs_le (g ω)]
  have hq : FoldDens h q := foldDens_of_56g hh hqS fun ω => by
    simp only [q]; linarith [le_abs_self (g ω)]
  have hpq : ∀ ω, g ω = p ω - q ω := fun ω => by simp only [p, q]; ring
  have ef : ∀ ω : E, foldE h g ω = foldE h p ω - foldE h q ω := by
    intro ω
    simp only [foldE, foldSum]
    rw [← (hpS.summable _).tsum_sub (hqS.summable _)]
    exact tsum_congr fun k => hpq _
  have hcos : Continuous fun ω : Fin d → ℝ => Real.cos (∑ l, ω l * (h * m i l - h * m j l)) := by fun_prop
  have hI : ∀ {u : (Fin d → ℝ) → ℝ}, Integrable u →
      Integrable fun ω => u ω * Real.cos (∑ l, ω l * (h * m i l - h * m j l)) := fun hu =>
    hu.mul_bdd (c := 1) hcos.aestronglyMeasurable (Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
  have eS : SigG_56g h m g i j = SigG_56g h m p i j - SigG_56g h m q i j := by
    simp only [SigG_56g, Matrix.of_apply]
    rw [← integral_sub (hI hpS.integrable) (hI hqS.integrable)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    simp only; rw [hpq]; ring
  have hw : Continuous fun ω : E => conj (gwave h (m i) ω) * gwave h (m j) ω :=
    (Complex.continuous_conj.comp (continuous_gwave h (m i))).mul (continuous_gwave h (m j))
  rw [eS, Complex.ofReal_sub, SigG_eq_covMat_56g, SigG_eq_covMat_56g,
    covMat_grid_entry (dotB_56g d) hh dotB_apply_56g m hp i j, covMat_grid_entry (dotB_56g d) hh dotB_apply_56g m hq i j,
    ← integral_sub (integrableOn_w_mul hp.integrableOn_foldE hw) (integrableOn_w_mul hq.integrableOn_foldE hw)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  simp only; rw [ef]; push_cast; ring

lemma SigG_posDef_56g {h : ℝ} (hh : 0 < h) {m : Fin n → Fin d → ℤ} (hm : Function.Injective m)
    {f : (Fin d → ℝ) → ℝ} (hf : GridSymb_56g h f) (hpos : ∀ ω, 0 < f ω) : (SigG_56g h m f).PosDef := by
  have hF := foldDens_of_56g hh hf fun ω => (hpos ω).le
  rw [SigG_eq_covMat_56g, ← specCov_grid_eq_covMat (dotB_56g d) hh dotB_apply_56g m hF]
  exact specCov_grid_posDef hh (fun ω => (hf.summable _).tsum_pos (fun q => (hpos _).le) 0 (hpos _))
    hF.integrableOn_foldE hm

/-! ### The operators on `L²(C_h)` -/

/-- `L²(C_h, dω)`, complex. -/
abbrev L2Ch_56g (d : ℕ) (h : ℝ) : Type := Lp ℂ 2 (volume.restrict (Ch (d := d) h))

/-- `v_k(ω) = f_h(ω)^{1/2}e^{-i⟨ω,t_k⟩}`. -/
def vFun_56g (h : ℝ) (m : Fin n → Fin d → ℤ) (f : (Fin d → ℝ) → ℝ) (k : Fin n) (ω : E) : ℂ :=
  ((√(foldE h f ω) : ℝ) : ℂ) * gwave h (m k) ω

/-- The multiplication operator by a bounded measurable `s` on `L²(C_h)` (`0` if `s` is not essentially bounded). -/
def mulOp_56g (h : ℝ) (s : E → ℝ) : L2Ch_56g d h →L[ℂ] L2Ch_56g d h :=
  open Classical in
  if hs : MemLp (fun ω => ((s ω : ℝ) : ℂ)) ∞ (volume.restrict (Ch h)) then
    (ContinuousLinearMap.mul ℂ ℂ).holderL (volume.restrict (Ch (d := d) h)) ∞ 2 2 (hs.toLp _) else 0

/-- `Su = s·u`. -/
lemma mulOp_coe_56g {h : ℝ} {s : E → ℝ} (hsm : Measurable s) {B : ℝ} (hB : ∀ ω, |s ω| ≤ B) (u : L2Ch_56g d h) :
    mulOp_56g h s u =ᵐ[volume.restrict (Ch h)] fun ω => ((s ω : ℝ) : ℂ) * u ω := by
  have hs : MemLp (fun ω => ((s ω : ℝ) : ℂ)) ∞ (volume.restrict (Ch (d := d) h)) :=
    memLp_top_of_bound (Complex.measurable_ofReal.comp hsm).aestronglyMeasurable B
      (Filter.Eventually.of_forall fun ω => by simpa using hB ω)
  rw [mulOp_56g, dite_eq_left hs]
  have h1 := (ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r := 2) (hs.toLp _) u
  filter_upwards [h1, hs.coeFn_toLp] with ω h1 h2
  rw [ContinuousLinearMap.holderL_apply_apply, h1, h2]; rfl

lemma vFun_memLp_56g {h : ℝ} (hh : 0 < h) (m : Fin n → Fin d → ℤ) {f : (Fin d → ℝ) → ℝ} (hf : GridSymb_56g h f)
    (hpos : ∀ ω, 0 < f ω) (k : Fin n) : MemLp (vFun_56g h m f k) 2 (volume.restrict (Ch h)) := by
  have hF := (foldDens_of_56g hh hf fun ω => (hpos ω).le).integrableOn_foldE
  have hm : Measurable (foldE h f) := (measurable_foldSum hf.measurable h).comp (WithLp.measurable_ofLp ..)
  have hvm : Measurable (vFun_56g h m f k) :=
    (Complex.measurable_ofReal.comp hm.sqrt).mul (continuous_gwave h (m k)).measurable
  rw [memLp_two_iff_integrable_sq_norm hvm.aestronglyMeasurable]
  refine hF.congr (Filter.Eventually.of_forall fun ω => ?_)
  simp only [vFun_56g, norm_mul, norm_gwave, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  exact (Real.sq_sqrt (foldSum_nonneg' (fun ω => (hpos ω).le) _)).symm

/-- `v_k = Φe_k` as an element of `L²(C_h)`. -/
def vF_56g (h : ℝ) (m : Fin n → Fin d → ℤ) (f : (Fin d → ℝ) → ℝ) (k : Fin n) : L2Ch_56g d h :=
  open Classical in
  if hv : MemLp (vFun_56g h m f k) 2 (volume.restrict (Ch h)) then hv.toLp _ else 0

lemma vF_coe_56g {h : ℝ} (hh : 0 < h) (m : Fin n → Fin d → ℤ) {f : (Fin d → ℝ) → ℝ} (hf : GridSymb_56g h f)
    (hpos : ∀ ω, 0 < f ω) (k : Fin n) : vF_56g h m f k =ᵐ[volume.restrict (Ch h)] vFun_56g h m f k := by
  have hv := vFun_memLp_56g hh m hf hpos k
  rw [vF_56g, dite_eq_left hv]; exact hv.coeFn_toLp

/-- `V = {F^{1/2}â : a ∈ ℂⁿ} = span{v_k}`. -/
def VF_56g (h : ℝ) (m : Fin n → Fin d → ℤ) (f : (Fin d → ℝ) → ℝ) : Submodule ℂ (L2Ch_56g d h) :=
  Submodule.span ℂ (Set.range (vF_56g h m f))

instance (h : ℝ) (m : Fin n → Fin d → ℤ) (f : (Fin d → ℝ) → ℝ) : (VF_56g h m f).HasOrthogonalProjection :=
  hasProj_span_56g _

/-- `Π`: the orthogonal projection of `L²(C_h)` onto `V`. -/
def PiV_56g (h : ℝ) (m : Fin n → Fin d → ℤ) (f : (Fin d → ℝ) → ℝ) : L2Ch_56g d h →L[ℂ] L2Ch_56g d h :=
  (VF_56g h m f).starProjection

/-- The kernel of `Π = ΦΣ_θ⁻¹Φ*`: `Π(ω,η) = ∑_{kl}(Σ_θ⁻¹)_{kl}v_k(ω)conj v_l(η)`. -/
def kerPi_56g (h : ℝ) (m : Fin n → Fin d → ℤ) (f : (Fin d → ℝ) → ℝ) (ω η : E) : ℂ :=
  ∑ k, ∑ l, (((SigG_56g h m f)⁻¹ k l : ℝ) : ℂ) * (vFun_56g h m f k ω * conj (vFun_56g h m f l η))

/-- `Π(ω,ω)`. -/
def diagPi_56g (h : ℝ) (m : Fin n → Fin d → ℤ) (f : (Fin d → ℝ) → ℝ) (ω : E) : ℝ := (kerPi_56g h m f ω ω).re

lemma diagPi_eq_56g (h : ℝ) (m : Fin n → Fin d → ℤ) (f : (Fin d → ℝ) → ℝ) (ω : E) :
    kerPi_56g h m f ω ω = (diagPi_56g h m f ω : ℂ) := by
  refine (Complex.conj_eq_iff_re.1 ?_).symm
  have hT : ((SigG_56g h m f)⁻¹)ᵀ = (SigG_56g h m f)⁻¹ := by rw [transpose_nonsing_inv, SigG_transpose_56g]
  simp only [kerPi_56g, map_sum, map_mul, Complex.conj_ofReal, Complex.conj_conj]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  rw [← congrFun (congrFun hT l) k, transpose_apply]; ring

section Main

variable {h : ℝ} (hh : 0 < h) {m : Fin n → Fin d → ℤ} {f : (Fin d → ℝ) → ℝ} (hf : GridSymb_56g h f)
  (hpos : ∀ ω, 0 < f ω)
include hh hf hpos

/-- `⟨v_l, u⟩ = ∫ conj(v_l)u`. -/
lemma inner_v_56g (l : Fin n) (u : L2Ch_56g d h) :
    ⟪vF_56g h m f l, u⟫_ℂ = ∫ ω in Ch h, conj (vFun_56g h m f l ω) * u ω := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [vF_coe_56g hh m hf hpos l] with ω hω
  rw [hω, RCLike.inner_apply, mul_comm]

lemma vv_56g (l k : Fin n) (ω : E) : conj (vFun_56g h m f l ω) * vFun_56g h m f k ω =
    ((foldE h f ω : ℝ) : ℂ) * (conj (gwave h (m l) ω) * gwave h (m k) ω) := by
  have h0 : ((√(foldE h f ω) : ℝ) : ℂ) * ((√(foldE h f ω) : ℝ) : ℂ) = ((foldE h f ω : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt]; exact foldSum_nonneg' (fun ω => (hpos ω).le) _
  rw [← h0]; simp only [vFun_56g, map_mul, Complex.conj_ofReal]; ring

/-- `Φ*Φ = Σ_θ`. -/
lemma gram_56g (l k : Fin n) : ⟪vF_56g h m f l, vF_56g h m f k⟫_ℂ = ((SigG_56g h m f l k : ℝ) : ℂ) := by
  rw [inner_v_56g hh hf hpos, SigG_entry_56g hh m hf]
  refine integral_congr_ae ?_
  filter_upwards [vF_coe_56g hh m hf hpos k] with ω hω
  rw [hω, vv_56g hh hf hpos]

/-- `Φ*SΦ = Σ[g]` for `g_h = sF`. -/
lemma gram_symb_56g {g : (Fin d → ℝ) → ℝ} (hg : GridSymb_56g h g) {s : E → ℝ} (hsm : Measurable s) {B : ℝ}
    (hB : ∀ ω, |s ω| ≤ B) (hgs : ∀ ω, foldE h g ω = s ω * foldE h f ω) (l k : Fin n) :
    ⟪vF_56g h m f l, mulOp_56g h s (vF_56g h m f k)⟫_ℂ = ((SigG_56g h m g l k : ℝ) : ℂ) := by
  rw [inner_v_56g hh hf hpos, SigG_entry_56g hh m hg]
  refine integral_congr_ae ?_
  filter_upwards [vF_coe_56g hh m hf hpos k, mulOp_coe_56g hsm hB (vF_56g h m f k)] with ω h1 h2
  rw [h2, h1, hgs, mul_left_comm, vv_56g hh hf hpos]; push_cast; ring

/-- `S` is self-adjoint. -/
lemma mulOp_symm_56g {s : E → ℝ} (hsm : Measurable s) {B : ℝ} (hB : ∀ ω, |s ω| ≤ B) (u w : L2Ch_56g d h) :
    ⟪mulOp_56g h s u, w⟫_ℂ = ⟪u, mulOp_56g h s w⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [mulOp_coe_56g hsm hB u, mulOp_coe_56g hsm hB w] with ω h1 h2
  rw [h1, h2]; simp only [RCLike.inner_apply, map_mul, Complex.conj_ofReal]; ring

variable (hm : Function.Injective m)
include hm

lemma sig_unit_56g : IsUnit (SigG_56g h m f).det :=
  isUnit_iff_ne_zero.2 (SigG_posDef_56g hh hm hf hpos).det_pos.ne'

/-- **`Π = ΦΣ_θ⁻¹Φ*`.** -/
lemma PiV_eq_56g : PiV_56g h m f = projOp_56g (vF_56g h m f) (SigG_56g h m f)⁻¹ :=
  (projOp_eq_56g _ _ (sig_unit_56g hh hf hpos hm) (gram_56g hh hf hpos)).symm

/-- **`kerPi_56g` is the kernel of `Π`.** -/
lemma PiV_kernel_56g (u : L2Ch_56g d h) :
    PiV_56g h m f u =ᵐ[volume.restrict (Ch h)] fun ω => ∫ η in Ch h, kerPi_56g h m f ω η * u η := by
  have hi : ∀ l, Integrable (fun η => conj (vFun_56g h m f l η) * u η) (volume.restrict (Ch h)) := fun l =>
    ((vFun_memLp_56g hh m hf hpos l).star).integrable_mul (Lp.memLp u)
  rw [PiV_eq_56g hh hf hpos hm, projOp_apply_56g]
  have hc : ⇑(∑ k, ∑ l, ((((SigG_56g h m f)⁻¹ k l : ℝ) : ℂ) * ⟪vF_56g h m f l, u⟫_ℂ) • vF_56g h m f k)
      =ᵐ[volume.restrict (Ch h)] fun ω => ∑ k, ∑ l, (((SigG_56g h m f)⁻¹ k l : ℝ) : ℂ) *
        ⟪vF_56g h m f l, u⟫_ℂ * vFun_56g h m f k ω := by
    simp only [← Finset.sum_smul]
    refine (Lp.coeFn_fun_finsetSum _ _).trans ?_
    have h1 : ∀ᵐ ω ∂(volume.restrict (Ch h)), ∀ k : Fin n,
        ((∑ l, (((SigG_56g h m f)⁻¹ k l : ℝ) : ℂ) * ⟪vF_56g h m f l, u⟫_ℂ) • vF_56g h m f k : L2Ch_56g d h) ω =
          (∑ l, (((SigG_56g h m f)⁻¹ k l : ℝ) : ℂ) * ⟪vF_56g h m f l, u⟫_ℂ) * vFun_56g h m f k ω := by
      refine ae_all_iff.2 fun k => ?_
      filter_upwards [Lp.coeFn_smul (∑ l, (((SigG_56g h m f)⁻¹ k l : ℝ) : ℂ) * ⟪vF_56g h m f l, u⟫_ℂ) (vF_56g h m f k),
        vF_coe_56g hh m hf hpos k] with ω h1 h2
      rw [h1, Pi.smul_apply, h2, smul_eq_mul]
    filter_upwards [h1] with ω h1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [h1 k, Finset.sum_mul]
  refine hc.trans (Filter.Eventually.of_forall fun ω => ?_)
  simp only [kerPi_56g, Finset.sum_mul]
  rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => ?_]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_finsetSum _ fun l _ => ?_]
    · refine Finset.sum_congr rfl fun l _ => ?_
      rw [inner_v_56g hh hf hpos, mul_right_comm, ← integral_const_mul]
      exact integral_congr_ae (Filter.Eventually.of_forall fun η => by simp only; ring)
    · exact ((hi l).const_mul ((((SigG_56g h m f)⁻¹ k l : ℝ) : ℂ) * vFun_56g h m f k ω)).congr
        (Filter.Eventually.of_forall fun η => by simp only; ring)
  · exact ((hi l).const_mul ((((SigG_56g h m f)⁻¹ k l : ℝ) : ℂ) * vFun_56g h m f k ω)).congr
      (Filter.Eventually.of_forall fun η => by simp only; ring)

/-- **`tr(Σ_θ⁻¹Σ[g]Σ_θ⁻¹Σ[g']) = tr(SΠS'Π)`.** -/
theorem trace_eq_56g {g g' : (Fin d → ℝ) → ℝ} (hg : GridSymb_56g h g) (hg' : GridSymb_56g h g') {s s' : E → ℝ}
    (hsm : Measurable s) (hsm' : Measurable s') {B B' : ℝ} (hB : ∀ ω, |s ω| ≤ B) (hB' : ∀ ω, |s' ω| ≤ B')
    (hgs : ∀ ω, foldE h g ω = s ω * foldE h f ω) (hgs' : ∀ ω, foldE h g' ω = s' ω * foldE h f ω) :
    HasTr_56g (mulOp_56g h s ∘L PiV_56g h m f ∘L mulOp_56g h s' ∘L PiV_56g h m f)
      (((SigG_56g h m f)⁻¹ * SigG_56g h m g * (SigG_56g h m f)⁻¹ * SigG_56g h m g').trace : ℝ) := by
  have key := hasTr_mul_proj_56g (vF_56g h m f) (SigG_56g h m f)⁻¹
    (mulOp_56g h s ∘L PiV_56g h m f ∘L mulOp_56g h s')
  rw [← PiV_eq_56g hh hf hpos hm] at key
  change HasTr_56g ((mulOp_56g h s ∘L PiV_56g h m f ∘L mulOp_56g h s') ∘L PiV_56g h m f) _
  convert key using 1
  have e : ∀ l k, ⟪vF_56g h m f l, (mulOp_56g h s ∘L PiV_56g h m f ∘L mulOp_56g h s') (vF_56g h m f k)⟫_ℂ =
      (((SigG_56g h m g * (SigG_56g h m f)⁻¹ * SigG_56g h m g') l k : ℝ) : ℂ) := by
    intro l k
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, PiV_eq_56g hh hf hpos hm, projOp_apply_56g]
    simp only [map_sum, map_smul, inner_sum, inner_smul_right, gram_symb_56g hh hf hpos hg hsm hB hgs,
      gram_symb_56g hh hf hpos hg' hsm' hB' hgs', Matrix.mul_apply, Finset.sum_mul]
    push_cast
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  simp_rw [e]
  rw [show (SigG_56g h m f)⁻¹ * SigG_56g h m g * (SigG_56g h m f)⁻¹ * SigG_56g h m g' =
    (SigG_56g h m f)⁻¹ * (SigG_56g h m g * (SigG_56g h m f)⁻¹ * SigG_56g h m g') by simp only [Matrix.mul_assoc]]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply (M := (SigG_56g h m f)⁻¹)]
  push_cast; rfl

/-- **`‖SΠ‖²_HS = ∫_{C_h}s²Π(ω,ω)dω`.** -/
theorem hs_eq_56g {s : E → ℝ} (hsm : Measurable s) {B : ℝ} (hB : ∀ ω, |s ω| ≤ B) :
    HasHS_56g (mulOp_56g h s ∘L PiV_56g h m f) (∫ ω in Ch h, s ω ^ 2 * diagPi_56g h m f ω) := by
  have key := hasTr_mul_proj_56g (vF_56g h m f) (SigG_56g h m f)⁻¹
    (PiV_56g h m f ∘L mulOp_56g h s ∘L mulOp_56g h s)
  rw [← PiV_eq_56g hh hf hpos hm] at key
  refine hasHS_of_hasTr_56g (A := (PiV_56g h m f ∘L mulOp_56g h s ∘L mulOp_56g h s) ∘L PiV_56g h m f) (fun x => ?_) ?_
  · simp only [ContinuousLinearMap.comp_apply]
    rw [mulOp_symm_56g hh hf hpos hsm hB, PiV_56g, ← Submodule.inner_starProjection_left_eq_right]
  convert key using 1
  have hP : ∀ l, PiV_56g h m f (vF_56g h m f l) = vF_56g h m f l := fun l =>
    Submodule.starProjection_eq_self_iff.2 (Submodule.subset_span ⟨l, rfl⟩)
  have hi : ∀ k l, Integrable (fun ω => ((s ω : ℝ) : ℂ) ^ 2 * (conj (vFun_56g h m f l ω) * vFun_56g h m f k ω))
      (volume.restrict (Ch h)) := fun k l => by
    refine Integrable.bdd_mul (c := B ^ 2) (((vFun_memLp_56g hh m hf hpos l).star).integrable_mul
      (vFun_memLp_56g hh m hf hpos k)) ((Complex.measurable_ofReal.comp hsm).pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => ?_)
    rw [norm_pow, Complex.norm_real, Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hB ω) 2
  have e : ∀ l k, ⟪vF_56g h m f l, (PiV_56g h m f ∘L mulOp_56g h s ∘L mulOp_56g h s) (vF_56g h m f k)⟫_ℂ =
      ∫ ω in Ch h, ((s ω : ℝ) : ℂ) ^ 2 * (conj (vFun_56g h m f l ω) * vFun_56g h m f k ω) := by
    intro l k
    simp only [ContinuousLinearMap.comp_apply]
    rw [PiV_56g, ← Submodule.inner_starProjection_left_eq_right, ← PiV_56g, hP, inner_v_56g hh hf hpos]
    refine integral_congr_ae ?_
    filter_upwards [vF_coe_56g hh m hf hpos k, mulOp_coe_56g hsm hB (vF_56g h m f k),
      mulOp_coe_56g hsm hB (mulOp_56g h s (vF_56g h m f k))] with ω h1 h2 h3
    rw [h3, h2, h1]; ring
  simp only [e]
  rw [← integral_complex_ofReal]
  simp only [Complex.ofReal_mul, ← diagPi_eq_56g, kerPi_56g, Finset.mul_sum]
  have hi' : ∀ k l, Integrable (fun ω => ((s ω ^ 2 : ℝ) : ℂ) * ((((SigG_56g h m f)⁻¹ k l : ℝ) : ℂ) *
      (vFun_56g h m f k ω * conj (vFun_56g h m f l ω)))) (volume.restrict (Ch h)) := fun k l =>
    ((hi k l).const_mul (((SigG_56g h m f)⁻¹ k l : ℝ) : ℂ)).congr
      (Filter.Eventually.of_forall fun ω => by simp only; push_cast; ring)
  rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => hi' k l]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_finsetSum _ fun l _ => hi' k l]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun ω => by simp only; push_cast; ring)

end Main

/-- **`lem:trace`.** Grid design `t_i = h m_i` (distinct), `f = f_θ > 0`, `F = f_{θ,h}`. -/
theorem lem_trace_paper_56g {h : ℝ} (hh : 0 < h) {m : Fin n → Fin d → ℤ} (hm : Function.Injective m)
    {f : (Fin d → ℝ) → ℝ} (hf : GridSymb_56g h f) (hpos : ∀ ω, 0 < f ω) :
    -- the objects: `Σ_θ` is positive definite, `Π = ΦΣ_θ⁻¹Φ*` with kernel `Π(ω,η)`, `Π(ω,ω) = kerPi ω ω` (real)
    (SigG_56g h m f).PosDef ∧
    PiV_56g h m f = projOp_56g (vF_56g h m f) (SigG_56g h m f)⁻¹ ∧
    (∀ u : L2Ch_56g d h, PiV_56g h m f u =ᵐ[volume.restrict (Ch h)]
      fun ω => ∫ η in Ch h, kerPi_56g h m f ω η * u η) ∧
    (∀ ω, kerPi_56g h m f ω ω = (diagPi_56g h m f ω : ℂ)) ∧
    -- `tr(Σ_θ⁻¹Σ[g]Σ_θ⁻¹Σ[g']) = tr(SΠS'Π)`
    (∀ (g g' : (Fin d → ℝ) → ℝ) (s s' : E → ℝ) (B B' : ℝ), GridSymb_56g h g → GridSymb_56g h g' →
      (∀ ω, |s ω| ≤ B) → (∀ ω, |s' ω| ≤ B') →
      (∀ ω, foldE h g ω = s ω * foldE h f ω) → (∀ ω, foldE h g' ω = s' ω * foldE h f ω) →
      HasTr_56g (mulOp_56g h s ∘L PiV_56g h m f ∘L mulOp_56g h s' ∘L PiV_56g h m f)
        (((SigG_56g h m f)⁻¹ * SigG_56g h m g * (SigG_56g h m f)⁻¹ * SigG_56g h m g').trace : ℝ)) ∧
    -- `tr(SΠSΠ) = ‖ΠSΠ‖²_HS ≤ ‖SΠ‖²_HS = ∫_{C_h}s²Π(ω,ω)dω`
    (∀ (g : (Fin d → ℝ) → ℝ) (s : E → ℝ) (B : ℝ), GridSymb_56g h g → (∀ ω, |s ω| ≤ B) →
      (∀ ω, foldE h g ω = s ω * foldE h f ω) →
      ∃ T : ℝ, HasTr_56g (mulOp_56g h s ∘L PiV_56g h m f ∘L mulOp_56g h s ∘L PiV_56g h m f) (T : ℂ) ∧
        HasHS_56g (PiV_56g h m f ∘L mulOp_56g h s ∘L PiV_56g h m f) T ∧
        HasHS_56g (mulOp_56g h s ∘L PiV_56g h m f) (∫ ω in Ch h, s ω ^ 2 * diagPi_56g h m f ω) ∧
        T ≤ ∫ ω in Ch h, s ω ^ 2 * diagPi_56g h m f ω) ∧
    -- the Fisher information: `I_h(θ)_{jk} = ½tr(S_jΠS_kΠ)` if `∂_jΣ_θ = Σ[∂_jf_θ]`, `s_j = (∂_jf_θ)_h/f_{θ,h}` bounded
    (∀ (p : ℕ) (fam : (Fin p → ℝ) → (Fin d → ℝ) → ℝ) (θ : Fin p → ℝ) (df : Fin p → (Fin d → ℝ) → ℝ) (B : ℝ),
      fam θ = f →
      (∀ j ω, HasDerivAt (fun t : ℝ => fam (θ + t • Pi.single j 1) ω) (df j ω) 0) →
      (∀ j, GridSymb_56g h (df j)) → (∀ j ω, |foldE h (df j) ω / foldE h f ω| ≤ B) →
      (∀ j, HasDerivAt (fun t : ℝ => SigG_56g h m (fam (θ + t • Pi.single j 1))) (SigG_56g h m (df j)) 0) →
      ∀ j k, ∃ T : ℝ,
        HasTr_56g (mulOp_56g h (fun ω => foldE h (df j) ω / foldE h f ω) ∘L PiV_56g h m f ∘L
          mulOp_56g h (fun ω => foldE h (df k) ω / foldE h f ω) ∘L PiV_56g h m f) (T : ℂ) ∧
        ∫ y, deriv (fun t : ℝ => Real.log (GaussianLean.Density.mvGaussianPDFReal
              (SigG_56g h m (fam (θ + t • Pi.single j 1))) y)) 0 *
            deriv (fun t : ℝ => Real.log (GaussianLean.Density.mvGaussianPDFReal
              (SigG_56g h m (fam (θ + t • Pi.single k 1))) y)) 0
          ∂ProbabilityTheory.multivariateGaussian 0 (SigG_56g h m f) = 1 / 2 * T) := by
  have hF0 : ∀ ω : E, 0 < foldE h f ω := fun ω => (hf.summable _).tsum_pos (fun q => (hpos _).le) 0 (hpos _)
  have hmF : ∀ {u : (Fin d → ℝ) → ℝ}, GridSymb_56g h u → Measurable (foldE (d := d) h u) := fun hu =>
    (measurable_foldSum hu.measurable h).comp (WithLp.measurable_ofLp ..)
  have hsM : ∀ {u : (Fin d → ℝ) → ℝ} {s : E → ℝ}, GridSymb_56g h u → (∀ ω, foldE h u ω = s ω * foldE h f ω) →
      Measurable s := fun {u s} hu he => by
    have : s = fun ω => foldE h u ω / foldE h f ω := by
      funext ω; rw [he, mul_div_cancel_right₀ _ (hF0 ω).ne']
    rw [this]; exact (hmF hu).div (hmF hf)
  refine ⟨SigG_posDef_56g hh hm hf hpos, PiV_eq_56g hh hf hpos hm, PiV_kernel_56g hh hf hpos hm, diagPi_eq_56g h m f,
    fun g g' s s' B B' hg hg' hB hB' hgs hgs' =>
      trace_eq_56g hh hf hpos hm hg hg' (hsM hg hgs) (hsM hg' hgs') hB hB' hgs hgs', ?_, ?_⟩
  · intro g s B hg hB hgs
    have hsm := hsM hg hgs
    have h1 := trace_eq_56g hh hf hpos hm hg hg hsm hsm hB hB hgs hgs
    have h3 := hs_eq_56g hh hf hpos hm hsm hB
    have h2 : HasHS_56g (PiV_56g h m f ∘L mulOp_56g h s ∘L PiV_56g h m f)
        ((SigG_56g h m f)⁻¹ * SigG_56g h m g * (SigG_56g h m f)⁻¹ * SigG_56g h m g).trace := by
      -- `‖ΠSΠ‖²_HS = tr(ΠSΠSΠ)`, and `⟨v_l,ΠSΠSv_k⟩ = ⟨v_l,SΠSv_k⟩`
      have hP : ∀ l, PiV_56g h m f (vF_56g h m f l) = vF_56g h m f l := fun l =>
        Submodule.starProjection_eq_self_iff.2 (Submodule.subset_span ⟨l, rfl⟩)
      have k1 := hasTr_mul_proj_56g (vF_56g h m f) (SigG_56g h m f)⁻¹
        (mulOp_56g h s ∘L PiV_56g h m f ∘L mulOp_56g h s)
      have k2 := hasTr_mul_proj_56g (vF_56g h m f) (SigG_56g h m f)⁻¹
        (PiV_56g h m f ∘L mulOp_56g h s ∘L PiV_56g h m f ∘L mulOp_56g h s)
      rw [← PiV_eq_56g hh hf hpos hm] at k1 k2
      have e : ∀ l k, ⟪vF_56g h m f l, (PiV_56g h m f ∘L mulOp_56g h s ∘L PiV_56g h m f ∘L mulOp_56g h s)
          (vF_56g h m f k)⟫_ℂ = ⟪vF_56g h m f l, (mulOp_56g h s ∘L PiV_56g h m f ∘L mulOp_56g h s)
          (vF_56g h m f k)⟫_ℂ := by
        intro l k
        simp only [ContinuousLinearMap.comp_apply]
        conv_lhs => rw [PiV_56g, ← Submodule.inner_starProjection_left_eq_right, ← PiV_56g, hP]
      simp only [e] at k2
      rw [← hasTr_unique_56g h1 k1] at k2
      refine hasHS_of_hasTr_56g (fun x => ?_) k2
      simp only [ContinuousLinearMap.comp_apply]
      have hPP : ∀ y, PiV_56g h m f (PiV_56g h m f y) = PiV_56g h m f y := fun y =>
        Submodule.starProjection_eq_self_iff.2 (Submodule.starProjection_apply_mem _ _)
      have hPs : ∀ y z, ⟪PiV_56g h m f y, z⟫_ℂ = ⟪y, PiV_56g h m f z⟫_ℂ := fun y z =>
        Submodule.inner_starProjection_left_eq_right _ y z
      rw [hPs, hPP, ← hPs x, mulOp_symm_56g hh hf hpos hsm hB]
    refine ⟨_, h1, h2, h3, HasHS_le_56g h2 h3 fun x => ?_⟩
    simp only [ContinuousLinearMap.comp_apply]
    exact Submodule.norm_starProjection_apply_le _ _
  · intro p fam θ df B hθ _ hdf hB hcov j k
    refine ⟨_, trace_eq_56g hh hf hpos hm (hdf j) (hdf k) ((hmF (hdf j)).div (hmF hf)) ((hmF (hdf k)).div (hmF hf))
      (hB j) (hB k) (fun ω => (div_mul_cancel₀ _ (hF0 ω).ne').symm) (fun ω => (div_mul_cancel₀ _ (hF0 ω).ne').symm), ?_⟩
    exact AsymptoticStats.gaussian_fisher_trace (SigG_posDef_56g hh hm hf hpos) (by simp [hθ]) (by simp [hθ])
      (hcov j) (hcov k) (SigG_transpose_56g _ _ _) (SigG_transpose_56g _ _ _)

/-- The regularity hypotheses hold for every even measurable `g` with `|g| ≤ C(1+|ω|_∞)^{-r}`, `r > d`; so for `f_θ`
under `ass:A` and for `∂_jf_θ` under `ass:A`, `ass:B` (`|∂_jf_θ| ≤ Cw_jf_θ ≤ Cf_θ`). -/
lemma gridSymb_of_le_56g {h C r : ℝ} (hh : 0 < h) (hr : (d : ℝ) < r) {g : (Fin d → ℝ) → ℝ} (hm : Measurable g)
    (he : ∀ ω, g (-ω) = g ω) (hC : ∀ ω, |g ω| ≤ C * (1 + ‖ω‖) ^ (-r)) : GridSymb_56g h g :=
  ⟨hm, ((integrable_one_add_norm (μ := (volume : Measure (Fin d → ℝ))) (r := r) (by simpa using hr)).const_mul C).mono'
      hm.aestronglyMeasurable (Filter.Eventually.of_forall hC), he,
    fun ω => (summable_fold_of_le hh hr (g := fun ω => |g ω|) (fun _ => abs_nonneg _) hC ω).of_abs⟩

end MLEJets.TraceR56g
