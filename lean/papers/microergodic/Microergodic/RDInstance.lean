import Mathlib
import Microergodic.DichotomyProof
import Microergodic.GFRestriction
import GaussianLean.ComparisonOperator.Transport
import GaussianLean.ComparisonOperator.FourierPointwise
/-!
# Genuine `ft U`, `𝒯` and `hsSq` for a jet family (reduction step, piece C.4)

`DichotomyProof.lean` proves Theorem `thm:dichotomy` from `ClassicalFacts F P ft hsSq`, where `ft U` stands for
`{ψ̂ : ψ ∈ L²(U)}` and `hsSq θ θ' U` for `‖𝒯 - I‖²_HS`. Here these stand-ins are given by genuine objects:

* `ftL2 U = {ψ̂ : ψ ∈ L²(U)}` with `ψ̂(ω) = ∫ ψ(t) e^{i⟪ω,t⟫} dt` (`GaussianLean.fourierU volume ψ`), `ψ` real;
  `ftL2_toLp_mem_spectralSpace`: their `L²(f_θ dω)` classes lie in `spectralSpace μ_θ U`, and
  `closure_ftL2_eq_spectralSpace`: for `U` open they are dense in it (the paper's `𝒲` is the spectral space);
  `normEquiv_ftL2`: condition (i) for `ftL2` (Assumption `ass:A`); `spectralForm_eq_norm_sq`: the stand-in
  quadratic form `Q_f(ψ) = ∫ f |ψ̂|²` is the squared norm of `ψ̂` in `L²(f dω)`.
* `JetFamily.Regular F θ θ'` (`f_θ` integrable, measurable, positive; `f_θ'` measurable; `f_θ'/f_θ` bounded) and
  `regular_of_assumptionA` (Assumption `ass:A` + measurability ⇒ regular);
* `compOpFam F h U = 𝒯 = P_S M_{f_θ'/f_θ}|_S` on `S = spectralSpace (f_θ dω) U` (`GaussianLean.compOp`), and
  `hsSqGenuine F θ θ' U = ‖𝒯 - I‖²_HS` (`⊤` if not regular): `hsSqGenuine_eq`, `hsSqGenuine_eq_gaussOp` (it is also
  the HS norm of the Feldman–Hájek operator on the Gaussian space `H_θ(U)`, whose matrix is
  `⟪𝒯_H Y(s), Y(t)⟫ = E_{θ'}[Y(s)Y(t)]`), `hsSqGenuine_self` (`= 0` for `θ = θ'`),
  `tsum_diag_sq_le_hsSqGenuine` (the diagonal entries `t_k = ⟪(𝒯 - I)e_k, e_k⟫ = ∫ r |e_k|² dμ_θ` of an orthonormal
  family satisfy `∑ t_k² ≤ hsSq`, the shape used in `ClassicalFacts.tapered_cosines`).
* `jet_dichotomy_genuine`: Theorem `thm:dichotomy` for the genuine field laws `fieldLawOfDensity` and these genuine
  `ft`, `hsSq`; the remaining hypotheses are the fields of `ClassicalFacts` (Feldman–Hájek and the analytic lemmas).
-/

namespace Microergodic

open GaussianLean MeasureTheory
open scoped ENNReal NNReal InnerProductSpace

set_option linter.unusedSectionVars false

variable {d : ℕ}

/-! ### `ft U` -/

/-- **Genuine `ft U`**: `{ψ̂ : ψ ∈ L²(U)}`, `ψ̂(ω) = ∫ ψ(t) e^{i⟪ω, t⟫} dt`, `ψ` real, `ψ = 0` off `U`. -/
noncomputable def ftL2 (U : Set (Freq d)) : Set (Freq d → ℂ) :=
  {g | ∃ ψ : Freq d → ℝ, MemLp ψ 2 volume ∧ (∀ t ∉ U, ψ t = 0) ∧ g = fourierU volume ψ}

/-- Condition (i) for the genuine `ft U`, from Assumption `ass:A`. -/
theorem normEquiv_ftL2 {Θ : Type*} (F : JetFamily Θ d) (hA : F.AssumptionA) (θ θ' : Θ) (U : Set (Freq d)) :
    NormEquiv (F.f θ) (F.f θ') (ftL2 U) :=
  normEquiv_of_assumptionA F hA θ θ' _

/-- For `ψ ∈ L²(U)`, `U` bounded measurable, the `L²(μ)`-class of `ψ̂` lies in `spectralSpace μ U`. -/
theorem ftL2_toLp_mem_spectralSpace [DecidableEq (Freq d)] (μ : Measure (Freq d)) [IsFiniteMeasure μ]
    {U : Set (Freq d)} (hUm : MeasurableSet U) (hUb : Bornology.IsBounded U) {g : Freq d → ℂ}
    (hg : g ∈ ftL2 U) : ∃ hg2 : MemLp g 2 μ, hg2.toLp g ∈ spectralSpace μ U := by
  obtain ⟨ψ, hψ, hψU, rfl⟩ := hg
  have hfin : volume U ≠ ∞ := hUb.measure_lt_top.ne
  exact ⟨_, toLp_fourierU_mem_spectralSpace volume μ hUm hfin hψ hψU⟩

/-- **`𝒲 = spectralSpace`** on `ℝ^d` with Lebesgue measure: for `U` open, the closure of `{ψ̂ : ψ ∈ L²(U)}` in
`L²(μ)` is `closure span_ℝ{e_t : t ∈ U}`. -/
theorem closure_ftL2_eq_spectralSpace [DecidableEq (Freq d)] (μ : Measure (Freq d)) [IsFiniteMeasure μ]
    {U : Set (Freq d)} (hU : IsOpen U) :
    (ftL2Submodule volume μ U).topologicalClosure = spectralSpace μ U :=
  topologicalClosure_ftL2Submodule volume μ hU

/-- **`Q_f(ψ) = ‖ψ̂‖²_{L²(f dω)}`**: the stand-in quadratic form `spectralForm f g = ∫ f |g|² dω` is the squared
norm of `g` in `L²(f dω)` (for `f` measurable with `f dω` finite). -/
theorem spectralForm_eq_norm_sq {f : Freq d → ℝ} (hfm : Measurable f)
    [IsFiniteMeasure (spectralMeasure volume f)] {g : Freq d → ℂ}
    (hg : MemLp g 2 (spectralMeasure volume f)) :
    spectralForm f g = ENNReal.ofReal (‖hg.toLp g‖ ^ 2) := by
  set μ := spectralMeasure volume f with hμ
  have h1 : ‖hg.toLp g‖ ^ 2 = ∫ ω, ‖g ω‖ ^ 2 ∂μ := by
    rw [norm_sq_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp hg] with ω hω
    rw [hω]
  have hint : Integrable (fun ω => ‖g ω‖ ^ 2) μ := hg.integrable_norm_pow two_ne_zero
  rw [h1, ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall fun ω => sq_nonneg _),
    hμ, spectralMeasure, lintegral_withDensity_eq_lintegral_mul_non_measurable _ hfm.ennreal_ofReal
      (Filter.Eventually.of_forall fun ω => ENNReal.ofReal_lt_top), spectralForm]
  refine lintegral_congr fun ω => ?_
  simp only [Pi.mul_apply]
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-! ### `𝒯` and `hsSq` -/

namespace JetFamily

variable {Θ : Type*} (F : JetFamily Θ d)

/-- Regularity of a pair of spectral densities, under which `𝒯` is defined. -/
def Regular (θ θ' : Θ) : Prop :=
  Integrable (F.f θ) ∧ Measurable (F.f θ) ∧ Measurable (F.f θ') ∧ (∀ ω, 0 < F.f θ ω) ∧
    ∃ B : ℝ, ∀ ω, |F.f θ' ω / F.f θ ω| ≤ B

variable {F}

lemma Regular.isFiniteMeasure {θ θ' : Θ} (h : F.Regular θ θ') :
    IsFiniteMeasure (spectralMeasure volume (F.f θ)) :=
  isFiniteMeasure_spectralMeasure volume h.1

lemma Regular.aesm {θ θ' : Θ} (h : F.Regular θ θ') :
    AEStronglyMeasurable (fun ω => F.f θ' ω / F.f θ ω) (spectralMeasure volume (F.f θ)) :=
  (h.2.2.1.div h.2.1).aestronglyMeasurable

lemma Regular.bound {θ θ' : Θ} (h : F.Regular θ θ') :
    ∀ᵐ ω ∂(spectralMeasure volume (F.f θ)), |F.f θ' ω / F.f θ ω| ≤ h.2.2.2.2.choose :=
  Filter.Eventually.of_forall h.2.2.2.2.choose_spec

/-- Assumption `ass:A` and measurability of the densities give regularity. -/
theorem regular_of_assumptionA (hA : F.AssumptionA) (hmeas : ∀ θ, Measurable (F.f θ)) (θ θ' : Θ) :
    F.Regular θ θ' := by
  obtain ⟨c₁, C₁, hc₁, hC₁, hb₁⟩ := hA.bounds θ
  obtain ⟨c₂, C₂, hc₂, hC₂, hb₂⟩ := hA.bounds θ'
  have hpos : ∀ ω, 0 < F.f θ ω := fun ω =>
    lt_of_lt_of_le (mul_pos hc₁ (Real.rpow_pos_of_pos (by positivity) _)) (hb₁ ω).1
  refine ⟨integrable_of_assumptionA F hA (fun θ => (hmeas θ).aestronglyMeasurable) θ, hmeas θ, hmeas θ', hpos,
    C₂ / c₁, fun ω => ?_⟩
  have hp : 0 < (1 + ‖ω‖) ^ (-2 * F.β) := Real.rpow_pos_of_pos (by positivity) _
  have h0 : 0 ≤ F.f θ' ω := le_trans (by positivity) (hb₂ ω).1
  rw [abs_of_nonneg (div_nonneg h0 (hpos ω).le), div_le_div_iff₀ (hpos ω) hc₁]
  calc F.f θ' ω * c₁ ≤ C₂ * (1 + ‖ω‖) ^ (-2 * F.β) * c₁ := mul_le_mul_of_nonneg_right (hb₂ ω).2 hc₁.le
    _ = C₂ * (c₁ * (1 + ‖ω‖) ^ (-2 * F.β)) := by ring
    _ ≤ C₂ * F.f θ ω := mul_le_mul_of_nonneg_left (hb₁ ω).1 hC₂.le

end JetFamily

open JetFamily

variable [DecidableEq (Freq d)] {Θ : Type*} (F : JetFamily Θ d)

/-- **The genuine comparison operator** `𝒯 = P_S M_{f_θ'/f_θ}|_S` on `S = spectralSpace (f_θ dω) U`. -/
noncomputable def compOpFam {θ θ' : Θ} (h : F.Regular θ θ') (U : Set (Freq d))
    [IsFiniteMeasure (spectralMeasure volume (F.f θ))] :
    spectralSpace (spectralMeasure volume (F.f θ)) U →L[ℝ] spectralSpace (spectralMeasure volume (F.f θ)) U :=
  compOp (spectralMeasure volume (F.f θ)) h.aesm h.bound U

open Classical in
/-- **Genuine `hsSq θ θ' U = ‖𝒯 - I‖²_HS`** (`⊤` if the pair is not regular). -/
noncomputable def hsSqGenuine (θ θ' : Θ) (U : Set (Freq d)) : ℝ≥0∞ :=
  if h : F.Regular θ θ' then
    haveI := h.isFiniteMeasure
    hsNormSq (compOpFam F h U - 1)
  else ⊤

theorem hsSqGenuine_eq {θ θ' : Θ} (h : F.Regular θ θ') (U : Set (Freq d))
    [IsFiniteMeasure (spectralMeasure volume (F.f θ))] :
    hsSqGenuine F θ θ' U = hsNormSq (compOpFam F h U - 1) := by
  simp only [hsSqGenuine, h, ↓reduceDIte]

/-- `hsSq` is also the HS norm of the Feldman–Hájek operator on the Gaussian space `H_θ(U)`
(`GaussianLean.gaussOp`, `⟪𝒯_H Y(s), Y(t)⟫ = E_{θ'}[Y(s)Y(t)]`, `inner_gaussOp_fieldL2_density`). -/
theorem hsSqGenuine_eq_gaussOp {θ θ' : Θ} (h : F.Regular θ θ') (U : Set (Freq d))
    [IsFiniteMeasure (spectralMeasure volume (F.f θ))] :
    hsSqGenuine F θ θ' U = hsNormSq (gaussOp (spectralMeasure volume (F.f θ)) h.aesm h.bound U - 1) := by
  rw [hsSqGenuine_eq F h, hsNormSq_gaussOp_sub_one, compOpFam]

/-- `‖𝒯 - I‖_HS = 0` for `θ = θ'` (then `𝒯 = I`). -/
theorem hsSqGenuine_self {θ : Θ} (h : F.Regular θ θ) (U : Set (Freq d)) : hsSqGenuine F θ θ U = 0 := by
  have := h.isFiniteMeasure
  rw [hsSqGenuine_eq F h, compOpFam, compOp_sub_one]
  have hz : mulOp (spectralMeasure volume (F.f θ)) (h.aesm.sub aestronglyMeasurable_const)
      (ae_abs_sub_one_le _ h.bound) = 0 := by
    ext1 g
    refine Lp.ext ?_
    filter_upwards [mulOp_ae (spectralMeasure volume (F.f θ)) (h.aesm.sub aestronglyMeasurable_const)
      (ae_abs_sub_one_le _ h.bound) g, Lp.coeFn_zero ℂ 2 (spectralMeasure volume (F.f θ))] with ω h1 h2
    have e0 : (0 : Lp ℂ 2 (spectralMeasure volume (F.f θ)) →L[ℝ] Lp ℂ 2 (spectralMeasure volume (F.f θ))) g
        = 0 := rfl
    rw [h1, e0, h2]
    simp [div_self (h.2.2.2.1 ω).ne']
  have hc : compression (spectralSpace (spectralMeasure volume (F.f θ)) U)
      (0 : Lp ℂ 2 (spectralMeasure volume (F.f θ)) →L[ℝ] _) = 0 := by
    ext1 g; simp [compression_apply]
  rw [hz, hc, hsNormSq, hsSqWith]
  simp

/-- **Diagonal entries and `hsSq`**: for an orthonormal family `(e_k)` in `S = spectralSpace (f_θ dω) U`, the diagonal
entries `t_k = ⟪(𝒯 - I) e_k, e_k⟫ = ∫ (f_θ'/f_θ - 1) |e_k|² f_θ dω` satisfy `∑ t_k² ≤ hsSq θ θ' U`. -/
theorem tsum_diag_sq_le_hsSqGenuine {θ θ' : Θ} (h : F.Regular θ θ') (U : Set (Freq d))
    [IsFiniteMeasure (spectralMeasure volume (F.f θ))] {κ : Type*}
    {e : κ → spectralSpace (spectralMeasure volume (F.f θ)) U} (he : Orthonormal ℝ e) :
    ∑' k, ‖∫ ω, (F.f θ' ω / F.f θ ω - 1) * ‖(e k : Lp ℂ 2 (spectralMeasure volume (F.f θ))) ω‖ ^ 2
        ∂(spectralMeasure volume (F.f θ))‖ₑ ^ 2 ≤ hsSqGenuine F θ θ' U := by
  rw [hsSqGenuine_eq F h, compOpFam]
  exact tsum_diag_sq_le_hsNormSq _ h.aesm h.bound U he

/-- **Theorem `thm:dichotomy` with the genuine objects**: the laws are the genuine Gaussian field laws
`fieldLawOfDensity F.f`, `ft = ftL2` and `hsSq = hsSqGenuine F`; what remains assumed is `ClassicalFacts` for these
objects (Feldman–Hájek and the paper's analytic lemmas). -/
theorem jet_dichotomy_genuine (hA : F.AssumptionA) (hB : F.AssumptionB1)
    (heven : ∀ θ ω, F.f θ (-ω) = F.f θ ω) (hint : ∀ θ, Integrable (F.f θ))
    (H : ClassicalFacts F (fieldLawOfDensity F.f hint) ftL2 (hsSqGenuine F))
    (θ θ' : Θ) {D : Set (Freq d)} (hD : Bornology.IsBounded D) :
    (F.jetMap θ = F.jetMap θ' → LawEquiv (fieldLawOfDensity F.f hint) θ θ' D) ∧
      (F.jetMap θ ≠ F.jetMap θ' → (interior D).Nonempty →
        LawSingular (fieldLawOfDensity F.f hint) θ θ' D) :=
  jet_dichotomy F hA hB heven H θ θ' hD

end Microergodic
