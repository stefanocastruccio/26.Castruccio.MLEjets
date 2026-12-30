import MLEJets.Bridge.TrSetting_57g
import MLEJets.Bridge.LemTracePaper_56g
import MLEJets.Bridge.P3ChristDesignGrid

/-!
# `lem:pc-facts`, paper form on `L²(C_h)`

Paper: `supp/part3.tex`, Lemma `lem:pc-facts`; representation of `sec:operator`. For a weight `F > 0` on `ℝ^d` (even,
`Λ_h^*`-periodic) and the grid points `t_i = h m_i ∈ G_h` (distinct):
`H = L²(C_h)` (`L2Ch_56g`), `v_k = F^{1/2}e^{-i⟨ω,t_k⟩}` (`vG_57g`), `V = span{v_k} = {F^{1/2}â}` (`VG_57g`), `Π = PiG_57g` the orthogonal
projection onto `V`, `kerG_57g` its kernel, `Π(ω,ω) = diagG_57g`, `μ = muG_57g = Π(ω,ω)dω` on `C_h`; `G = mulOp_56g h g` the
multiplication operator by the bounded function `g`.

`GridWeight_57g CF M Cg F`: the hypotheses of the lemma for the family `(F_h)_{h}`. `lem_pc_facts_paper_57g`: (i)-(iii), the constants
depending only on `C_F`, `M = 2β`, `C_g`, `d`, `D` (chosen before `F`, `h`, the design). `lem_pc_facts_fold_57g`: the instances `F = f_{θ,h}`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace MLEJets.TrR57g

open MeasureTheory Matrix GaussianLean GaussianLean.TaperGrid GaussianLean.Poisson GaussianLean.Christoffel MLEJets.TraceR56g
open scoped InnerProductSpace ComplexConjugate ENNReal Real

variable {d n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The hypotheses on `F = (F_h)`: positive, even, `Λ_h^*`-periodic, `F(ω+ξ) ≤ C_F(1+|ξ|)^M F(ω)`, `|∇log F| ≤ C_g m₁`
(`GridGrad`: differentiable, `m₁ = (1+dist(·,Λ_h^*))^{-1}`). -/
structure GridWeight_57g (CF M Cg : ℝ) (F : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) : Prop where
  measurable : ∀ h, Measurable (F h)
  pos : ∀ h, 0 < h → ∀ ω, 0 < F h ω
  even : ∀ h, 0 < h → ∀ ω, F h (-ω) = F h ω
  periodic : ∀ h, 0 < h → ∀ q ω, F h (ω + dualPt h q) = F h ω
  ratio : ∀ h, 0 < h → h ≤ 1 → ∀ ω ξ, F h (ω + ξ) ≤ CF * (1 + ‖ξ‖) ^ M * F h ω
  grad : GridGrad F Cg

/-- `F^{1/2}(ω)e^{-i⟨ω,t_k⟩}`. -/
def vGf_57g (h : ℝ) (m : Fin n → Fin d → ℤ) (F : EuclideanSpace ℝ (Fin d) → ℝ) (k : Fin n) (ω : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ((√(F ω) : ℝ) : ℂ) * gwave h (m k) ω

/-- `v_k ∈ L²(C_h)`. -/
def vG_57g (h : ℝ) (m : Fin n → Fin d → ℤ) (F : EuclideanSpace ℝ (Fin d) → ℝ) (k : Fin n) : L2Ch_56g d h :=
  open Classical in
  if hv : MemLp (vGf_57g h m F k) 2 (volume.restrict (Ch h)) then hv.toLp _ else 0

/-- `Σ_F = (∫_{C_h}F e^{i⟨ω,t_j-t_k⟩})_{jk}`. -/
def SigF_57g (h : ℝ) (m : Fin n → Fin d → ℤ) (F : EuclideanSpace ℝ (Fin d) → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  specCov volume (fun j => h • zE (m j)) ((Ch h : Set (EuclideanSpace ℝ (Fin d))).indicator F)

/-- `V`. -/
def VG_57g (h : ℝ) (m : Fin n → Fin d → ℤ) (F : EuclideanSpace ℝ (Fin d) → ℝ) : Submodule ℂ (L2Ch_56g d h) :=
  Submodule.span ℂ (Set.range (vG_57g h m F))

instance (h : ℝ) (m : Fin n → Fin d → ℤ) (F : EuclideanSpace ℝ (Fin d) → ℝ) : (VG_57g h m F).HasOrthogonalProjection :=
  hasProj_span_56g _

/-- `Π`. -/
def PiG_57g (h : ℝ) (m : Fin n → Fin d → ℤ) (F : EuclideanSpace ℝ (Fin d) → ℝ) : L2Ch_56g d h →L[ℂ] L2Ch_56g d h :=
  (VG_57g h m F).starProjection

/-- The kernel `Π(ω,η) = ∑_{kl}(Σ_F⁻¹)_{kl}v_k(ω)conj v_l(η)`. -/
def kerG_57g (h : ℝ) (m : Fin n → Fin d → ℤ) (F : EuclideanSpace ℝ (Fin d) → ℝ) (ω η : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ∑ k, ∑ l, (((SigF_57g h m F)⁻¹ k l : ℝ) : ℂ) * (vGf_57g h m F k ω * conj (vGf_57g h m F l η))

/-- `Π(ω,ω)`. -/
def diagG_57g (h : ℝ) (m : Fin n → Fin d → ℤ) (F : EuclideanSpace ℝ (Fin d) → ℝ) (ω : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (kerG_57g h m F ω ω).re

/-- `μ = Π(ω,ω)dω` on `C_h`. -/
def muG_57g (h : ℝ) (m : Fin n → Fin d → ℤ) (F : EuclideanSpace ℝ (Fin d) → ℝ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  (volume.restrict (Ch h)).withDensity fun ω => ENNReal.ofReal (diagG_57g h m F ω)

section One

variable {h : ℝ} (hh : 0 < h) {m : Fin n → Fin d → ℤ} {F : EuclideanSpace ℝ (Fin d) → ℝ} (hFm : Measurable F)
  (hFi : IntegrableOn F (Ch h)) (hFe : ∀ ω, F (-ω) = F ω) (hpos : ∀ ω, 0 < F ω)
include hh hFm hFi hFe hpos

lemma vG_memLp_57g (k : Fin n) : MemLp (vGf_57g h m F k) 2 (volume.restrict (Ch h)) := by
  have hvm : Measurable (vGf_57g h m F k) :=
    (Complex.measurable_ofReal.comp hFm.sqrt).mul (continuous_gwave h (m k)).measurable
  rw [memLp_two_iff_integrable_sq_norm hvm.aestronglyMeasurable]
  refine hFi.congr (Filter.Eventually.of_forall fun ω => ?_)
  simp only [vGf_57g, norm_mul, norm_gwave, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  exact (Real.sq_sqrt (hpos ω).le).symm

lemma vG_coe_57g (k : Fin n) : vG_57g h m F k =ᵐ[volume.restrict (Ch h)] vGf_57g h m F k := by
  have hv := vG_memLp_57g hh hFm hFi hFe hpos (m := m) k
  rw [vG_57g, dite_eq_left hv]; exact hv.coeFn_toLp

lemma inner_vG_57g (l : Fin n) (u : L2Ch_56g d h) :
    ⟪vG_57g h m F l, u⟫_ℂ = ∫ ω in Ch h, conj (vGf_57g h m F l ω) * u ω := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [vG_coe_57g hh hFm hFi hFe hpos (m := m) l] with ω hω
  rw [hω, RCLike.inner_apply, mul_comm]

lemma gramG_57g (l k : Fin n) : ⟪vG_57g h m F l, vG_57g h m F k⟫_ℂ = ((SigF_57g h m F l k : ℝ) : ℂ) := by
  rw [inner_vG_57g hh hFm hFi hFe hpos]
  set u := (Ch h : Set E).indicator F
  have hu : Integrable u := (integrable_indicator_iff (measurableSet_Ch h)).2 hFi
  have hue : ∀ ω, u (-ω) = u ω := fun ω => by
    simp only [u]
    by_cases hω : ω ∈ (Ch h : Set E)
    · rw [Set.indicator_of_mem hω, Set.indicator_of_mem (neg_mem_Ch.2 hω), hFe]
    · rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem fun h' => hω (neg_mem_Ch.1 h')]
  have hg : ∀ (j : Fin n) (ω : E), gwave h (m j) ω = conj (ek_57g (fun j => h • zE (m j)) j ω) := fun j ω => by
    unfold gwave ek_57g
    rw [← Complex.exp_conj]
    congr 1
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, real_inner_comm ω]; ring
  have h1 := integral_even_ek_57g (t := fun j => h • zE (m j)) hu hue k l
  rw [SigF_57g, specCov_comm, ← h1, ← integral_indicator (measurableSet_Ch h)]
  refine integral_congr_ae ?_
  have h2 := (ae_restrict_iff' (measurableSet_Ch h)).1 (vG_coe_57g hh hFm hFi hFe hpos (m := m) k)
  filter_upwards [h2] with ω h2
  by_cases hω : ω ∈ (Ch h : Set E)
  · have h0 : ((√(F ω) : ℝ) : ℂ) * ((√(F ω) : ℝ) : ℂ) = ((F ω : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hpos ω).le]
    simp only [u, Set.indicator_of_mem hω]
    rw [h2 hω, ← h0]
    simp only [vGf_57g, map_mul, Complex.conj_ofReal, hg, Complex.conj_conj]; ring
  · simp only [u, Set.indicator_of_notMem hω]; simp

variable (hm : Function.Injective m)
include hm

lemma SigF_posDef_57g : (SigF_57g h m F).PosDef := specCov_grid_posDef hh hpos hFi hm

lemma SigF_unit_57g : IsUnit (SigF_57g h m F).det :=
  isUnit_iff_ne_zero.2 (SigF_posDef_57g hh hFm hFi hFe hpos hm).det_pos.ne'

omit hh hFm hFi hFe hpos hm in
lemma SigF_inv_symm_57g (k l : Fin n) : (SigF_57g h m F)⁻¹ k l = (SigF_57g h m F)⁻¹ l k := by
  have : ((SigF_57g h m F)⁻¹)ᵀ = (SigF_57g h m F)⁻¹ := by rw [transpose_nonsing_inv, SigF_57g, specCov_symm]
  exact (congrFun (congrFun this k) l).symm

lemma PiG_eq_57g : PiG_57g h m F = projOp_56g (vG_57g h m F) (SigF_57g h m F)⁻¹ :=
  (projOp_eq_56g _ _ (SigF_unit_57g hh hFm hFi hFe hpos hm) (gramG_57g hh hFm hFi hFe hpos)).symm

omit hh hFm hFi hFe hpos hm in
lemma diagG_eq_57g (ω : E) : kerG_57g h m F ω ω = (diagG_57g h m F ω : ℂ) := by
  refine (Complex.conj_eq_iff_re.1 ?_).symm
  simp only [kerG_57g, map_sum, map_mul, Complex.conj_ofReal, Complex.conj_conj]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by rw [SigF_inv_symm_57g l k]; ring

/-- `kerG_57g` is the kernel of `Π`. -/
lemma PiG_kernel_57g (u : L2Ch_56g d h) :
    PiG_57g h m F u =ᵐ[volume.restrict (Ch h)] fun ω => ∫ η in Ch h, kerG_57g h m F ω η * u η := by
  have hi : ∀ l, Integrable (fun η => conj (vGf_57g h m F l η) * u η) (volume.restrict (Ch h)) := fun l =>
    ((vG_memLp_57g hh hFm hFi hFe hpos (m := m) l).star).integrable_mul (Lp.memLp u)
  rw [PiG_eq_57g hh hFm hFi hFe hpos hm, projOp_apply_56g]
  have hc : ⇑(∑ k, ∑ l, ((((SigF_57g h m F)⁻¹ k l : ℝ) : ℂ) * ⟪vG_57g h m F l, u⟫_ℂ) • vG_57g h m F k)
      =ᵐ[volume.restrict (Ch h)] fun ω => ∑ k, ∑ l, (((SigF_57g h m F)⁻¹ k l : ℝ) : ℂ) *
        ⟪vG_57g h m F l, u⟫_ℂ * vGf_57g h m F k ω := by
    simp only [← Finset.sum_smul]
    refine (Lp.coeFn_fun_finsetSum _ _).trans ?_
    have h1 : ∀ᵐ ω ∂(volume.restrict (Ch h)), ∀ k : Fin n,
        ((∑ l, (((SigF_57g h m F)⁻¹ k l : ℝ) : ℂ) * ⟪vG_57g h m F l, u⟫_ℂ) • vG_57g h m F k : L2Ch_56g d h) ω =
          (∑ l, (((SigF_57g h m F)⁻¹ k l : ℝ) : ℂ) * ⟪vG_57g h m F l, u⟫_ℂ) * vGf_57g h m F k ω := by
      refine ae_all_iff.2 fun k => ?_
      filter_upwards [Lp.coeFn_smul (∑ l, (((SigF_57g h m F)⁻¹ k l : ℝ) : ℂ) * ⟪vG_57g h m F l, u⟫_ℂ) (vG_57g h m F k),
        vG_coe_57g hh hFm hFi hFe hpos (m := m) k] with ω h1 h2
      rw [h1, Pi.smul_apply, h2, smul_eq_mul]
    filter_upwards [h1] with ω h1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [h1 k, Finset.sum_mul]
  refine hc.trans (Filter.Eventually.of_forall fun ω => ?_)
  simp only [kerG_57g, Finset.sum_mul]
  have hj : ∀ k l, Integrable (fun η => (((SigF_57g h m F)⁻¹ k l : ℝ) : ℂ) *
      (vGf_57g h m F k ω * conj (vGf_57g h m F l η)) * u η) (volume.restrict (Ch h)) := fun k l =>
    ((hi l).const_mul ((((SigF_57g h m F)⁻¹ k l : ℝ) : ℂ) * vGf_57g h m F k ω)).congr
      (Filter.Eventually.of_forall fun η => by simp only; ring)
  rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => hj k l]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_finsetSum _ fun l _ => hj k l]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [inner_vG_57g hh hFm hFi hFe hpos, mul_right_comm, ← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun η => by simp only; ring)

/-- `∑_{kl}(Σ_F⁻¹)_{kl}∫ρ conj(v_l)v_k = ∫_{C_h}ρΠ(ω,ω)`, `ρ` bounded. -/
lemma sum_int_diagG_57g {ρ : E → ℝ} (hρm : Measurable ρ) {B : ℝ} (hB : ∀ ω, |ρ ω| ≤ B) :
    ∑ k, ∑ l, (((SigF_57g h m F)⁻¹ k l : ℝ) : ℂ) *
      ∫ ω in Ch h, ((ρ ω : ℝ) : ℂ) * (conj (vGf_57g h m F l ω) * vGf_57g h m F k ω) =
      ((∫ ω in Ch h, ρ ω * diagG_57g h m F ω : ℝ) : ℂ) := by
  have hi : ∀ k l, Integrable (fun ω => ((ρ ω : ℝ) : ℂ) * (conj (vGf_57g h m F l ω) * vGf_57g h m F k ω))
      (volume.restrict (Ch h)) := fun k l => by
    refine Integrable.bdd_mul (c := B) (((vG_memLp_57g hh hFm hFi hFe hpos (m := m) l).star).integrable_mul
      (vG_memLp_57g hh hFm hFi hFe hpos (m := m) k)) (Complex.measurable_ofReal.comp hρm).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => ?_)
    rw [Complex.norm_real, Real.norm_eq_abs]; exact hB ω
  rw [← integral_complex_ofReal]
  simp only [Complex.ofReal_mul, ← diagG_eq_57g, kerG_57g, Finset.mul_sum]
  have hi' : ∀ k l, Integrable (fun ω => ((ρ ω : ℝ) : ℂ) * ((((SigF_57g h m F)⁻¹ k l : ℝ) : ℂ) *
      (vGf_57g h m F k ω * conj (vGf_57g h m F l ω)))) (volume.restrict (Ch h)) := fun k l =>
    ((hi k l).const_mul (((SigF_57g h m F)⁻¹ k l : ℝ) : ℂ)).congr
      (Filter.Eventually.of_forall fun ω => by simp only; ring)
  rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => hi' k l]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_finsetSum _ fun l _ => hi' k l]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun ω => by simp only; ring)

lemma PiG_v_57g (l : Fin n) : PiG_57g h m F (vG_57g h m F l) = vG_57g h m F l :=
  Submodule.starProjection_eq_self_iff.2 (Submodule.subset_span ⟨l, rfl⟩)

/-- `tr(Π R Π) = ∫ρΠ(ω,ω)`, `R` multiplication by the bounded `ρ`. -/
lemma trG_57g {ρ : E → ℝ} (hρm : Measurable ρ) {B : ℝ} (hB : ∀ ω, |ρ ω| ≤ B) :
    HasTr_56g (PiG_57g h m F ∘L mulOp_56g h ρ ∘L PiG_57g h m F) ((∫ ω in Ch h, ρ ω * diagG_57g h m F ω : ℝ) : ℂ) := by
  have key := hasTr_mul_proj_56g (vG_57g h m F) (SigF_57g h m F)⁻¹ (PiG_57g h m F ∘L mulOp_56g h ρ)
  rw [← PiG_eq_57g hh hFm hFi hFe hpos hm] at key
  rw [← sum_int_diagG_57g hh hFm hFi hFe hpos hm hρm hB]
  change HasTr_56g ((PiG_57g h m F ∘L mulOp_56g h ρ) ∘L PiG_57g h m F) _
  convert key using 1
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  congr 1
  rw [ContinuousLinearMap.comp_apply, PiG_57g, ← Submodule.inner_starProjection_left_eq_right, ← PiG_57g,
    PiG_v_57g hh hFm hFi hFe hpos hm, inner_vG_57g hh hFm hFi hFe hpos]
  refine integral_congr_ae ?_
  filter_upwards [vG_coe_57g hh hFm hFi hFe hpos (m := m) k, mulOp_coe_56g hρm hB (vG_57g h m F k)] with ω h1 h2
  rw [h2, h1]; ring

/-- `‖GΠ‖²_HS = ∫g²Π(ω,ω)`. -/
lemma hsG_57g {g : E → ℝ} (hgm : Measurable g) {B : ℝ} (hB : ∀ ω, |g ω| ≤ B) :
    HasHS_56g (mulOp_56g h g ∘L PiG_57g h m F) (∫ ω in Ch h, g ω ^ 2 * diagG_57g h m F ω) := by
  have hB2 : ∀ ω, |g ω ^ 2| ≤ B ^ 2 := fun ω => by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hB ω) 2
  refine hasHS_of_hasTr_56g (A := PiG_57g h m F ∘L mulOp_56g h (fun ω => g ω ^ 2) ∘L PiG_57g h m F) (fun x => ?_)
    (trG_57g hh hFm hFi hFe hpos hm (hgm.pow_const 2) hB2)
  simp only [ContinuousLinearMap.comp_apply]
  set y := PiG_57g h m F x
  rw [PiG_57g, ← Submodule.inner_starProjection_left_eq_right, L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [mulOp_coe_56g hgm hB y, mulOp_coe_56g (hgm.pow_const 2) hB2 y] with ω h1 h2
  change ⟪y ω, (mulOp_56g h (fun ω => g ω ^ 2) y) ω⟫_ℂ = _
  rw [h1, h2]; simp only [RCLike.inner_apply, map_mul, Complex.conj_ofReal]; push_cast; ring

/-- The extremal bound: if `F(ω)|∑a_ke^{i⟨t_k,ω⟩}|² ≤ κN` whenever `∫_{C_h}F|∑a_ke^{i⟨t_k,·⟩}|² ≤ N`, then `0 ≤ Π(ω,ω) ≤ κ`. -/
lemma diagG_le_57g (ω : E) :
    0 ≤ diagG_57g h m F ω ∧ ∀ κ : ℝ, 0 ≤ κ → (∀ (a : Fin n → ℂ) (N : ℝ), 0 ≤ N →
      ∫⁻ η in Ch h, ‖∑ k, a k * wave (h • zE (m k)) η‖ₑ ^ 2 * ENNReal.ofReal (F η) ≤ ENNReal.ofReal N →
        F ω * ‖∑ k, a k * wave (h • zE (m k)) ω‖ ^ 2 ≤ κ * N) → diagG_57g h m F ω ≤ κ := by
  have hG := SigF_unit_57g hh hFm hFi hFe hpos hm
  set K : Fin n → ℂ := fun l => ∑ k, (((SigF_57g h m F)⁻¹ k l : ℝ) : ℂ) * conj (vGf_57g h m F k ω)
  set w : L2Ch_56g d h := ∑ l, K l • vG_57g h m F l
  have h0 : ∀ p, ⟪w, vG_57g h m F p⟫_ℂ = vGf_57g h m F p ω := by
    intro p
    simp only [w, K, sum_inner, inner_smul_left, gramG_57g hh hFm hFi hFe hpos, map_sum, map_mul, Complex.conj_ofReal,
      Complex.conj_conj, Finset.sum_mul]
    rw [Finset.sum_comm]
    have : ∀ k, ∑ l, (((SigF_57g h m F)⁻¹ k l : ℝ) : ℂ) * vGf_57g h m F k ω * (SigF_57g h m F l p : ℂ) =
        (if k = p then 1 else 0) * vGf_57g h m F k ω := by
      intro k
      have h1 := congrFun (congrFun (Matrix.nonsing_inv_mul (SigF_57g h m F) hG) k) p
      rw [Matrix.mul_apply, Matrix.one_apply] at h1
      have h2 := congrArg (fun r : ℝ => (r : ℂ)) h1
      push_cast at h2
      have h3 : ((if k = p then (1 : ℝ) else 0 : ℝ) : ℂ) = if k = p then (1 : ℂ) else 0 := by split_ifs <;> simp
      rw [← h3, ← h2, Finset.sum_mul]
      exact Finset.sum_congr rfl fun l _ => by ring
    simp only [this]; simp
  -- `∑K_lv_l(ω) = Π(ω,ω) = ‖w‖²`
  have hKd : ∑ l, K l * vGf_57g h m F l ω = (diagG_57g h m F ω : ℂ) := by
    rw [← diagG_eq_57g, kerG_57g]
    simp only [K, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by rw [SigF_inv_symm_57g l k]; ring
  have hw : ((‖w‖ ^ 2 : ℝ) : ℂ) = (diagG_57g h m F ω : ℂ) := by
    have h1 : ((‖w‖ ^ 2 : ℝ) : ℂ) = ⟪w, w⟫_ℂ := by rw [inner_self_eq_norm_sq_to_K]; norm_cast
    rw [h1, ← hKd]
    conv_lhs => rw [show w = ∑ l, K l • vG_57g h m F l from rfl, inner_sum]
    exact Finset.sum_congr rfl fun l _ => by rw [inner_smul_right]; exact congrArg _ (h0 l)
  have hw' : ‖w‖ ^ 2 = diagG_57g h m F ω := Complex.ofReal_injective hw
  have hnn : 0 ≤ diagG_57g h m F ω := hw' ▸ sq_nonneg _
  refine ⟨hnn, fun κ hκ hb => ?_⟩
  -- conjugated coefficients
  have hconj : ∀ (η : E), ∑ l, K l * vGf_57g h m F l η =
      ((√(F η) : ℝ) : ℂ) * conj (∑ k, conj (K k) * wave (h • zE (m k)) η) := by
    intro η
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    have : conj (wave (h • zE (m l)) η) = gwave h (m l) η := by
      unfold wave gwave
      rw [← Complex.exp_conj]; congr 1
      simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, real_inner_comm η]; ring
    rw [map_mul, Complex.conj_conj, this, vGf_57g]; ring
  have hnorm : ∀ η : E, ‖∑ l, K l * vGf_57g h m F l η‖ ^ 2 =
      F η * ‖∑ k, conj (K k) * wave (h • zE (m k)) η‖ ^ 2 := by
    intro η
    rw [hconj, norm_mul, Complex.norm_real, RCLike.norm_conj, mul_pow, Real.norm_eq_abs, sq_abs,
      Real.sq_sqrt (hpos η).le]
  have hwc : w =ᵐ[volume.restrict (Ch h)] fun η => ∑ l, K l * vGf_57g h m F l η := by
    refine (Lp.coeFn_fun_finsetSum _ _).trans ?_
    have h1 : ∀ᵐ η ∂(volume.restrict (Ch h)), ∀ k : Fin n,
        (K k • vG_57g h m F k : L2Ch_56g d h) η = K k * vGf_57g h m F k η := by
      refine ae_all_iff.2 fun k => ?_
      filter_upwards [Lp.coeFn_smul (K k) (vG_57g h m F k), vG_coe_57g hh hFm hFi hFe hpos (m := m) k] with η h1 h2
      rw [h1, Pi.smul_apply, h2, smul_eq_mul]
    filter_upwards [h1] with η h1
    exact Finset.sum_congr rfl fun k _ => h1 k
  have hN : ∫⁻ η in Ch h, ‖∑ k, conj (K k) * wave (h • zE (m k)) η‖ₑ ^ 2 * ENNReal.ofReal (F η) ≤
      ENNReal.ofReal (diagG_57g h m F ω) := by
    rw [← hw']
    have h1 : ENNReal.ofReal (‖w‖ ^ 2) = ∫⁻ η in Ch h, ‖w η‖ₑ ^ 2 := by
      rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, Lp.eNorm_def, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simp) (by simp),
        ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      · simp
      · exact Lp.aestronglyMeasurable w
    rw [h1]
    refine le_of_eq (lintegral_congr_ae ?_)
    filter_upwards [hwc] with η hη
    rw [hη, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_pow (norm_nonneg _), hnorm,
      ENNReal.ofReal_mul (hpos η).le, mul_comm]
  have h2 := hb (fun k => conj (K k)) _ hnn hN
  rw [← hnorm, hKd, Complex.norm_real, Real.norm_eq_abs, sq_abs] at h2
  rcases hnn.eq_or_lt with h3 | h3
  · rw [← h3]; exact hκ
  · exact le_of_mul_le_mul_right (by rw [← sq]; exact h2) h3

lemma measurable_diagG_57g : Measurable (diagG_57g h m F) := by
  unfold diagG_57g kerG_57g
  have hv : ∀ k, Measurable (vGf_57g h m F k) := fun k =>
    (Complex.measurable_ofReal.comp hFm.sqrt).mul (continuous_gwave h (m k)).measurable
  exact Complex.measurable_re.comp (Finset.measurable_sum _ fun k _ => Finset.measurable_sum _ fun l _ =>
    measurable_const.mul ((hv k).mul (Complex.continuous_conj.measurable.comp (hv l))))

/-- `∫g dμ = ∫_{C_h}gΠ(ω,ω)dω`. -/
lemma integral_muG_57g (g : E → ℝ) : ∫ ω, g ω ∂(muG_57g h m F) = ∫ ω in Ch h, g ω * diagG_57g h m F ω := by
  rw [muG_57g, integral_withDensity_eq_integral_toReal_smul
    (measurable_diagG_57g hh hFm hFi hFe hpos hm).ennreal_ofReal (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  simp only [ENNReal.toReal_ofReal (diagG_le_57g hh hFm hFi hFe hpos hm ω).1, smul_eq_mul, mul_comm]

lemma lintegral_muG_57g {G : E → ℝ≥0∞} (hG : Measurable G) {A : Set E} (hA : MeasurableSet A) :
    ∫⁻ ω in A, G ω ∂(muG_57g h m F) = ∫⁻ ω in Ch h ∩ A, G ω * ENNReal.ofReal (diagG_57g h m F ω) := by
  rw [muG_57g, setLIntegral_withDensity_eq_setLIntegral_mul _
    (measurable_diagG_57g hh hFm hFi hFe hpos hm).ennreal_ofReal hG hA, Measure.restrict_restrict hA, Set.inter_comm]
  exact lintegral_congr fun ω => by rw [Pi.mul_apply, mul_comm]

end One

/-- `(I+ΠRΠ)|_V` as an operator on `V`. -/
def specOp_57g (h : ℝ) (m : Fin n → Fin d → ℤ) (F r : EuclideanSpace ℝ (Fin d) → ℝ) :
    Module.End ℂ (VG_57g h m F) :=
  LinearMap.id + ((VG_57g h m F).orthogonalProjectionOnto ∘L mulOp_56g h r ∘L (VG_57g h m F).subtypeL).toLinearMap

/-- `σ(R) = sup{‖Rw‖ : w ∈ V, ‖w‖ = 1}` (as `≤ B` for a bound `B`), and (F1). -/
lemma spec_57g {h : ℝ} {m : Fin n → Fin d → ℤ} {F r : E → ℝ} (hrm : Measurable r) {B : ℝ} (hB : ∀ ω, |r ω| ≤ B) :
    (∀ w ∈ VG_57g h m F, ‖mulOp_56g h r w‖ ≤ B * ‖w‖) ∧
    ∀ c' C' : ℝ, (∀ ω, c' ≤ 1 + r ω ∧ 1 + r ω ≤ C') →
      (∀ w ∈ VG_57g h m F, ∃ x : ℝ, ⟪w, w + PiG_57g h m F (mulOp_56g h r (PiG_57g h m F w))⟫_ℂ = (x : ℂ) ∧
        c' * ‖w‖ ^ 2 ≤ x ∧ x ≤ C' * ‖w‖ ^ 2) ∧
      ∀ z ∈ spectrum ℂ (specOp_57g h m F r), ∃ x : ℝ, z = (x : ℂ) ∧ c' ≤ x ∧ x ≤ C' := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hnorm : ∀ w : L2Ch_56g d h, ‖mulOp_56g h r w‖ ≤ B * ‖w‖ := fun w => by
    refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    filter_upwards [mulOp_coe_56g hrm hB w] with ω h1
    rw [h1, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hB ω) (norm_nonneg _)
  refine ⟨fun w _ => hnorm w, fun c' C' hr => ?_⟩
  -- `⟨w,(1+R)w⟩ = ∫(1+r)|w|²`
  have hq : ∀ w : L2Ch_56g d h, ∃ x : ℝ, ⟪w, w + mulOp_56g h r w⟫_ℂ = (x : ℂ) ∧
      c' * ‖w‖ ^ 2 ≤ x ∧ x ≤ C' * ‖w‖ ^ 2 := by
    intro w
    have hi : Integrable (fun ω => ‖w ω‖ ^ 2) (volume.restrict (Ch h)) :=
      (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable w)).1 (Lp.memLp w)
    have hi2 : Integrable (fun ω => (1 + r ω) * ‖w ω‖ ^ 2) (volume.restrict (Ch h)) := by
      refine hi.bdd_mul (c := 1 + B) (measurable_const.add hrm).aestronglyMeasurable (Filter.Eventually.of_forall fun ω => ?_)
      rw [Real.norm_eq_abs]; exact (abs_add_le _ _).trans (by rw [abs_one]; linarith [hB ω])
    have hn : ‖w‖ ^ 2 = ∫ ω in Ch h, ‖w ω‖ ^ 2 := by
      have h1 : ((‖w‖ ^ 2 : ℝ) : ℂ) = ⟪w, w⟫_ℂ := by rw [inner_self_eq_norm_sq_to_K]; norm_cast
      rw [L2.inner_def] at h1
      have h2 : ∫ ω in Ch h, ⟪w ω, w ω⟫_ℂ = ((∫ ω in Ch h, ‖w ω‖ ^ 2 : ℝ) : ℂ) := by
        rw [← integral_complex_ofReal]
        refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
        simp only; rw [inner_self_eq_norm_sq_to_K]; norm_cast
      exact Complex.ofReal_injective (h1.trans h2)
    refine ⟨∫ ω in Ch h, (1 + r ω) * ‖w ω‖ ^ 2, ?_, ?_, ?_⟩
    · rw [L2.inner_def, ← integral_complex_ofReal]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_add w (mulOp_56g h r w), mulOp_coe_56g hrm hB w] with ω h1 h2
      rw [h1, Pi.add_apply, h2]
      have h3 : conj (w ω) * w ω = ((‖w ω‖ ^ 2 : ℝ) : ℂ) := by
        rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
      rw [Complex.ofReal_mul, ← h3]; simp only [RCLike.inner_apply]; push_cast; ring
    · rw [hn, ← integral_const_mul]
      exact integral_mono (hi.const_mul _) hi2 fun ω => mul_le_mul_of_nonneg_right (hr ω).1 (sq_nonneg _)
    · rw [hn, ← integral_const_mul]
      exact integral_mono hi2 (hi.const_mul _) fun ω => mul_le_mul_of_nonneg_right (hr ω).2 (sq_nonneg _)
  have hq' : ∀ w ∈ VG_57g h m F, ⟪w, w + PiG_57g h m F (mulOp_56g h r (PiG_57g h m F w))⟫_ℂ =
      ⟪w, w + mulOp_56g h r w⟫_ℂ := fun w hw => by
    have h1 : PiG_57g h m F w = w := Submodule.starProjection_eq_self_iff.2 hw
    rw [inner_add_right, inner_add_right, PiG_57g, ← Submodule.inner_starProjection_left_eq_right, ← PiG_57g, h1]
  refine ⟨fun w hw => by rw [hq' w hw]; exact hq w, fun z hz => ?_⟩
  have : FiniteDimensional ℂ (VG_57g h m F) := FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  obtain ⟨v, hv⟩ := (Module.End.hasEigenvalue_iff_mem_spectrum.2 hz).exists_hasEigenvector
  have hv0 : (0 : ℝ) < ‖(v : L2Ch_56g d h)‖ ^ 2 := by
    have : (v : L2Ch_56g d h) ≠ 0 := fun h0 => hv.2 (Subtype.ext h0)
    positivity
  have he : (v : L2Ch_56g d h) + PiG_57g h m F (mulOp_56g h r (PiG_57g h m F v)) = z • (v : L2Ch_56g d h) := by
    have h1 := congrArg (fun x : VG_57g h m F => (x : L2Ch_56g d h)) hv.apply_eq_smul
    have h2 : PiG_57g h m F (v : L2Ch_56g d h) = v := Submodule.starProjection_eq_self_iff.2 v.2
    rw [h2]; exact h1
  obtain ⟨x, hx, h1, h2⟩ := hq (v : L2Ch_56g d h)
  rw [← hq' _ v.2, he, inner_smul_right] at hx
  have h3 : ⟪(v : L2Ch_56g d h), (v : L2Ch_56g d h)⟫_ℂ = ((‖(v : L2Ch_56g d h)‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K]; norm_cast
  rw [h3] at hx
  set N := ‖(v : L2Ch_56g d h)‖ ^ 2
  refine ⟨x / N, ?_, (le_div_iff₀ hv0).2 h1, (div_le_iff₀ hv0).2 h2⟩
  rw [Complex.ofReal_div, ← hx, mul_div_cancel_right₀ _ (by exact_mod_cast hv0.ne')]

lemma GridWeight_57g.int {CF M Cg : ℝ} {F : ℝ → E → ℝ} (hF : GridWeight_57g CF M Cg F) {h : ℝ} (hh : 0 < h) :
    IntegrableOn (F h) (Ch h) :=
  (hF.grad.diff h hh).continuous.continuousOn.integrableOn_compact (isCompact_Ch h)

/-- `∑_ka_ke^{i⟨t_k,ω⟩}` as a `trigPoly`. -/
lemma sum_wave_57g [DecidableEq (EuclideanSpace ℝ (Fin d))] {t : Fin n → E} (ht : Function.Injective t) (a : Fin n → ℂ) (ω : E) :
    ∑ k, a k * wave (t k) ω = trigPoly (Finset.univ.image t) (Function.extend t a 0) ω := by
  rw [trigPoly, Finset.sum_image fun x _ y _ hxy => ht hxy]
  exact Finset.sum_congr rfl fun k _ => by rw [ht.extend_apply]

/-- **`lem:pc-facts`.** `D` bounded, `|D| > 0`, `|∂D| = 0`. -/
theorem lem_pc_facts_paper_57g {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hD0 : 0 < volume.real D)
    (hbd : volume (frontier D) = 0) (CF M Cg : ℝ) :
    -- (i) (F3) and (iii) (F1), every `h > 0`; `Π` is an integral operator with kernel `Π(ω,η)`
    (∀ F : ℝ → EuclideanSpace ℝ (Fin d) → ℝ, GridWeight_57g CF M Cg F → ∀ h, 0 < h →
      ∀ (n : ℕ) (m : Fin n → Fin d → ℤ), Function.Injective m →
      (∀ u : L2Ch_56g d h, PiG_57g h m (F h) u =ᵐ[volume.restrict (Ch h)]
        fun ω => ∫ η in Ch h, kerG_57g h m (F h) ω η * u η) ∧
      (∀ (g : EuclideanSpace ℝ (Fin d) → ℝ) (B : ℝ), Measurable g → (∀ ω, |g ω| ≤ B) →
        HasHS_56g (mulOp_56g h g ∘L PiG_57g h m (F h)) (∫ ω, g ω ^ 2 ∂(muG_57g h m (F h))) ∧
        HasTr_56g (PiG_57g h m (F h) ∘L mulOp_56g h (fun ω => |g ω|) ∘L PiG_57g h m (F h))
          ((∫ ω, |g ω| ∂(muG_57g h m (F h)) : ℝ) : ℂ)) ∧
      (∀ (r : EuclideanSpace ℝ (Fin d) → ℝ) (B : ℝ), Measurable r → (∀ ω, |r ω| ≤ B) →
        (∀ w ∈ VG_57g h m (F h), ‖mulOp_56g h r w‖ ≤ B * ‖w‖) ∧
        ∀ c' C' : ℝ, (∀ ω, c' ≤ 1 + r ω ∧ 1 + r ω ≤ C') →
          ∀ z ∈ spectrum ℂ (specOp_57g h m (F h) r), ∃ x : ℝ, z = (x : ℂ) ∧ c' ≤ x ∧ x ≤ C')) ∧
    -- (ii) (F5)
    (∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ F : ℝ → EuclideanSpace ℝ (Fin d) → ℝ, GridWeight_57g CF M Cg F → ∀ h, 0 < h → h ≤ 1 →
      ∀ (n : ℕ) (m : Fin n → Fin d → ℤ), Function.Injective m → (∀ k, h • zE (m k) ∈ D) →
      (∀ ω, kerG_57g h m (F h) ω ω = (diagG_57g h m (F h) ω : ℂ) ∧ 0 ≤ diagG_57g h m (F h) ω ∧
        diagG_57g h m (F h) ω ≤ C₀) ∧
      ∀ g : EuclideanSpace ℝ (Fin d) → ℝ, Measurable g → ∀ A : ℝ, 0 ≤ A →
        ∫⁻ ω in Metric.closedBall 0 A, ENNReal.ofReal |g ω| ∂(muG_57g h m (F h)) ≤
          ENNReal.ofReal C₀ * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) * ENNReal.ofReal (A ^ d) *
            ⨆ ω ∈ (Ch h ∩ Metric.closedBall 0 A : Set (EuclideanSpace ℝ (Fin d))), ENNReal.ofReal |g ω| ∧
        ∫⁻ ω in {ω | A < ‖ω‖}, ENNReal.ofReal (g ω ^ 2) ∂(muG_57g h m (F h)) ≤
          ENNReal.ofReal C₀ * ∫⁻ ω in Ch h ∩ {ω | A < ‖ω‖}, ENNReal.ofReal (g ω ^ 2)) ∧
    (∀ ε > 0, ∃ ρ₀ h₀ : ℝ, 0 < h₀ ∧ h₀ ≤ 1 ∧ ∀ F : ℝ → EuclideanSpace ℝ (Fin d) → ℝ, GridWeight_57g CF M Cg F →
      ∀ h, 0 < h → h ≤ h₀ → ∀ (n : ℕ) (m : Fin n → Fin d → ℤ), Function.Injective m → (∀ k, h • zE (m k) ∈ D) →
      ∀ ω ∈ Ch h, ρ₀ ≤ ‖ω‖ → diagG_57g h m (F h) ω ≤ (1 + ε) * (volume.real D / (2 * π) ^ d)) := by
  classical
  have hcl : (volume (closure D)).toReal = volume.real D := by
    rw [Measure.real]; congr 1
    refine le_antisymm ?_ (measure_mono subset_closure)
    calc volume (closure D) ≤ volume (D ∪ frontier D) := measure_mono (by rw [closure_eq_self_union_frontier])
      _ ≤ volume D + volume (frontier D) := measure_union_le _ _
      _ = volume D := by rw [hbd, add_zero]
  have hinj : ∀ {h : ℝ} (_ : 0 < h) {n : ℕ} {m : Fin n → Fin d → ℤ}, Function.Injective m →
      Function.Injective fun k => h • (zE (m k) : E) := by
    intro h hh n m hm a b hab
    refine hm (funext fun i => ?_)
    have h1 := congrFun (congrArg WithLp.ofLp hab) i
    have h2 : h * (m a i : ℝ) = h * (m b i : ℝ) := by simpa [zE, zvec] using h1
    exact_mod_cast mul_left_cancel₀ hh.ne' h2
  have hT : ∀ {h : ℝ} {n : ℕ} {m : Fin n → Fin d → ℤ}, (∀ k, h • (zE (m k) : E) ∈ D) →
      ∀ t ∈ Finset.univ.image fun k => h • (zE (m k) : E), t ∈ D ∧ ∃ k : Fin d → ℤ, t = latticePt d h k := by
    intro h n m hmD t ht
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 ht
    exact ⟨hmD k, m k, (latticePt_eq_smul_zE h (m k)).symm⟩
  -- a Christoffel bound for `T` gives the bound of `Π(ω,ω)`
  have hred : ∀ {F : ℝ → E → ℝ} (_ : GridWeight_57g CF M Cg F) {h : ℝ} (_ : 0 < h) {n : ℕ} {m : Fin n → Fin d → ℤ},
      Function.Injective m → ∀ (ω : E) (κ : ℝ), 0 ≤ κ → (∀ (a : E → ℂ) (N : ℝ), 0 ≤ N →
        gridNorm F h (trigPoly (Finset.univ.image fun k => h • (zE (m k) : E)) a) ≤ ENNReal.ofReal N →
        F h ω * ‖trigPoly (Finset.univ.image fun k => h • (zE (m k) : E)) a ω‖ ^ 2 ≤ κ * N) →
      diagG_57g h m (F h) ω ≤ κ := by
    intro F hF h hh n m hm ω κ hκ hb
    refine (diagG_le_57g hh (hF.measurable h) (hF.int hh) (hF.even h hh) (hF.pos h hh) hm ω).2 κ hκ fun a N hN hle => ?_
    simp only [sum_wave_57g (hinj hh hm)] at hle ⊢
    exact hb _ N hN hle
  have hratio : ∀ {F : ℝ → E → ℝ}, GridWeight_57g CF M Cg F → ∀ h, 0 < h → h ≤ 1 → ∀ ω ζ,
      F h ω ≤ max CF 0 * (1 + ‖ζ‖) ^ M * F h (ω - ζ) := fun hF h hh hh1 ω ζ => by
    have h1 := hF.ratio h hh hh1 (ω - ζ) ζ
    rw [sub_add_cancel] at h1
    refine h1.trans ?_
    have := (hF.pos h hh (ω - ζ)).le
    gcongr; exact le_max_left _ _
  refine ⟨fun F hF h hh n m hm => ?_, ?_, ?_⟩
  · have a1 := hF.measurable h
    have a2 := hF.int hh
    have a3 := hF.even h hh
    have a4 := hF.pos h hh
    refine ⟨PiG_kernel_57g hh a1 a2 a3 a4 hm, fun g B hg hB => ⟨?_, ?_⟩, fun r B hr hB => ?_⟩
    · rw [integral_muG_57g hh a1 a2 a3 a4 hm]; exact hsG_57g hh a1 a2 a3 a4 hm hg hB
    · rw [integral_muG_57g hh a1 a2 a3 a4 hm]
      exact trG_57g hh a1 a2 a3 a4 hm (continuous_abs.measurable.comp hg) (B := B) fun ω => by rw [abs_abs]; exact hB ω
    · obtain ⟨h1, h2⟩ := spec_57g (h := h) (m := m) (F := F h) hr hB
      exact ⟨h1, fun c' C' h => (h2 c' C' h).2⟩
  · obtain ⟨C₀, hC₀, hb⟩ := (christoffel_grid_periodic_unif hD (hcl ▸ hD0) (M := M) (le_max_right CF 0) le_rfl).1
    refine ⟨C₀, hC₀, fun F hF h hh hh1 n m hm hmD => ?_⟩
    have a1 := hF.measurable h
    have a2 := hF.int hh
    have a3 := hF.even h hh
    have a4 := hF.pos h hh
    have hle : ∀ ω, diagG_57g h m (F h) ω ≤ C₀ := fun ω => hred hF hh hm ω C₀ hC₀ fun a N hN hN' =>
      hb h hh hh1 (F h) a4 a1 (hF.periodic h hh) (hratio hF h hh hh1) _ (hT hmD) a N hN hN' ω
    refine ⟨fun ω => ⟨diagG_eq_57g ω, (diagG_le_57g hh a1 a2 a3 a4 hm ω).1, hle ω⟩, fun g hg A hA => ⟨?_, ?_⟩⟩
    · rw [lintegral_muG_57g hh a1 a2 a3 a4 hm (G := fun ω => ENNReal.ofReal |g ω|)
        (continuous_abs.measurable.comp hg).ennreal_ofReal
        Metric.isClosed_closedBall.measurableSet]
      exact setLIntegral_ball_mul_le (measurableSet_Ch h) (fun ω _ => ENNReal.ofReal_le_ofReal (hle ω)) hA
        fun ω hω => le_iSup₂ (f := fun ω (_ : ω ∈ (Ch h ∩ Metric.closedBall 0 A : Set E)) => ENNReal.ofReal |g ω|) ω hω
    · rw [lintegral_muG_57g hh a1 a2 a3 a4 hm (hg.pow_const 2).ennreal_ofReal
        (measurableSet_lt measurable_const measurable_norm)]
      exact setLIntegral_far_mul_le (measurableSet_Ch h) ENNReal.ofReal_ne_top
        (fun ω _ => ENNReal.ofReal_le_ofReal (hle ω)) A _
  · intro ε hε
    by_cases hCg : 0 ≤ Cg
    · obtain ⟨ρ₀, h₀, hh₀, hh₀1, hb⟩ :=
        (christoffel_grid_periodic_unif hD (hcl ▸ hD0) (M := M) (le_max_right CF 0) hCg).2 ε hε
      refine ⟨ρ₀, h₀, hh₀, hh₀1, fun F hF h hh hhh n m hm hmD ω hω hωρ => ?_⟩
      refine hred hF hh hm ω _ (by positivity) fun a N hN hN' => ?_
      have := hb F hF.pos hF.measurable hF.periodic (hratio hF) hF.grad h hh hhh _ (hT hmD) ω hω hωρ a N hN hN'
      rwa [hcl, finrank_euclideanSpace_fin] at this
    · exact ⟨0, 1, one_pos, le_rfl, fun F hF => absurd hF.grad.Cg_nonneg hCg⟩

/-- **The instances of `lem:pc-facts`**: `F = f_{θ,h}`, uniformly in `θ ∈ Θ'`, for even densities with
`c(1+|ω|)^{-s} ≤ f_θ ≤ C(1+|ω|)^{-s}`, `s > d` (`s = 2β`, resp. `2b`), `|∇_ωlog f_θ| ≤ A(1+|ω|)^{-1}` (`lem:fold`). -/
theorem lem_pc_facts_fold_57g {c C A s : ℝ} (hc : 0 < c) (hs : (d : ℝ) < s) (hA : 0 ≤ A) :
    ∃ CF Cg : ℝ, ∀ (f : (Fin d → ℝ) → ℝ) (f' : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ), Measurable f → (∀ ω, f (-ω) = f ω) →
      (∀ η, c * (1 + ‖(WithLp.toLp 2 η : EuclideanSpace ℝ (Fin d))‖) ^ (-s) ≤ f η) →
      (∀ η, f η ≤ C * (1 + ‖(WithLp.toLp 2 η : EuclideanSpace ℝ (Fin d))‖) ^ (-s)) →
      (∀ η, HasFDerivAt f (f' η) η) →
      (∀ η, ‖f' η‖ ≤ A * (1 + ‖(WithLp.toLp 2 η : EuclideanSpace ℝ (Fin d))‖)⁻¹ * f η) →
      GridWeight_57g CF s Cg fun h => foldE (d := d) h f := by
  refine ⟨foldOneConst C s d / (c * (max 1 √d) ^ (-s)), max 1 √d * A, fun f f' hm he hlo hhi hf hf' => ?_⟩
  have H := MLEJets.Bridge.p3PcFactsHyp_foldE_euclid hc hlo hhi hs hA hm hf hf'
  exact ⟨H.meas, H.pos, fun h _ ω => foldE_neg_of_even he ω, fun h _ => foldE_add_dual h f,
    fun h hh hh1 ω ξ => by simpa using H.ratio h hh hh1 (ω + ξ) ξ, H.grad⟩

end MLEJets.TrR57g
