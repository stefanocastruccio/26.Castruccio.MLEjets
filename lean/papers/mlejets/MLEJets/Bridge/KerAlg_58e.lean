import MLEJets.Bridge.LemTracePaper_56g

/-!
# Pointwise algebra of the kernel `Π(ω,η)` on `C_h`

`kerPi_56g h m f ω η`: the kernel of the projection of `L²(C_h)` onto `V = {F^{1/2}â}`.
* `ker_repro_58e`: `∫_{C_h}Π(ω,η)u(η)dη = u(ω)` for `u ∈ V`; `ker_marg_58e`: `∫_{C_h}|Π(ω,η)|²dη = Π(ω,ω)`;
* `trace_dbl_58e`: `tr(Σ⁻¹Σ[g]Σ⁻¹Σ[g]) = ∬_{C_h²}s(ω)s(η)|Π(ω,η)|²` for `g_h = s f_h`;
* `ker_loc_58e`: for `u ∈ V`, `N = ‖u‖² > 0`: `|u(ω)|²/N ≤ Π(ω,ω)` and
  `∫_{C_h∩A}|Π(ω,η)|²dη ≤ 2(Π(ω,ω) - |u(ω)|²/N) + 2|u(ω)|²/N² ∫_{C_h∩A}|u|²`;
* `ker_le_58e`: the extremal upper bound.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace MLEJets.Bridge

open MeasureTheory Set Matrix GaussianLean GaussianLean.TaperGrid MLEJets.TraceR56g
open scoped Real InnerProductSpace ComplexConjugate ENNReal

variable {d n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- `u = ∑_jc_jv_j`, pointwise. -/
def uV_58e (h : ℝ) (m : Fin n → Fin d → ℤ) (f : (Fin d → ℝ) → ℝ) (c : Fin n → ℂ) (ω : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ∑ j, c j * vFun_56g h m f j ω

variable {h : ℝ} (hh : 0 < h) {m : Fin n → Fin d → ℤ} {f : (Fin d → ℝ) → ℝ} (hf : GridSymb_56g h f)
  (hpos : ∀ ω, 0 < f ω)
include hh hf hpos

lemma uV_memLp_58e (c : Fin n → ℂ) : MemLp (uV_58e h m f c) 2 (volume.restrict (Ch h)) := by
  unfold uV_58e
  exact memLp_finsetSum _ fun j _ => (vFun_memLp_56g hh m hf hpos j).const_mul (c j)

lemma int_vv_58e (l k : Fin n) :
    Integrable (fun ω => conj (vFun_56g h m f l ω) * vFun_56g h m f k ω) (volume.restrict (Ch h)) :=
  ((vFun_memLp_56g hh m hf hpos l).star).integrable_mul (vFun_memLp_56g hh m hf hpos k)

lemma integral_vv_58e (l k : Fin n) :
    ∫ ω in Ch h, conj (vFun_56g h m f l ω) * vFun_56g h m f k ω = ((SigG_56g h m f l k : ℝ) : ℂ) := by
  rw [SigG_entry_56g hh m hf]
  exact integral_congr_ae (ae_of_all _ fun ω => vv_56g hh hf hpos l k ω)

lemma integral_vsv_58e {g : (Fin d → ℝ) → ℝ} (hg : GridSymb_56g h g) {s : E → ℝ}
    (hgs : ∀ ω, foldE h g ω = s ω * foldE h f ω) (l k : Fin n) :
    ∫ ω in Ch h, ((s ω : ℝ) : ℂ) * (conj (vFun_56g h m f l ω) * vFun_56g h m f k ω) = ((SigG_56g h m g l k : ℝ) : ℂ) := by
  rw [SigG_entry_56g hh m hg]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  beta_reduce
  rw [vv_56g hh hf hpos, hgs]; push_cast; ring

omit hh hf hpos in
lemma Sinv_symm_58e (k l : Fin n) : (SigG_56g h m f)⁻¹ k l = (SigG_56g h m f)⁻¹ l k := by
  have : ((SigG_56g h m f)⁻¹)ᵀ = (SigG_56g h m f)⁻¹ := by rw [transpose_nonsing_inv, SigG_transpose_56g]
  exact (congrFun (congrFun this k) l).symm

omit hh hf hpos in
lemma ker_conj_58e (ω η : E) : conj (kerPi_56g h m f ω η) = kerPi_56g h m f η ω := by
  simp only [kerPi_56g, map_sum, map_mul, Complex.conj_ofReal, Complex.conj_conj]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by rw [Sinv_symm_58e l k]; ring

omit hh hf hpos in
/-- `η ↦ Π(η,ω)` is an element of `V`. -/
lemma ker_uV_58e (ω η : E) : kerPi_56g h m f η ω =
    uV_58e h m f (fun k => ∑ l, (((SigG_56g h m f)⁻¹ k l : ℝ) : ℂ) * conj (vFun_56g h m f l ω)) η := by
  simp only [kerPi_56g, uV_58e, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

variable (hm : Function.Injective m)

include hm in
/-- **Reproducing property.** -/
theorem ker_repro_58e (c : Fin n → ℂ) (ω : E) :
    ∫ η in Ch h, kerPi_56g h m f ω η * uV_58e h m f c η = uV_58e h m f c ω := by
  have hG := sig_unit_56g hh hf hpos hm
  have e : ∀ η, kerPi_56g h m f ω η * uV_58e h m f c η = ∑ k, ∑ l, ∑ j,
      ((((SigG_56g h m f)⁻¹ k l : ℝ) : ℂ) * vFun_56g h m f k ω * c j) * (conj (vFun_56g h m f l η) * vFun_56g h m f j η) := by
    intro η
    rw [kerPi_56g, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [uV_58e, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp only [e]
  rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => integrable_finsetSum _ fun j _ =>
    (int_vv_58e hh hf hpos l j).const_mul _]
  have e2 : ∀ k, ∫ η in Ch h, ∑ l, ∑ j, ((((SigG_56g h m f)⁻¹ k l : ℝ) : ℂ) * vFun_56g h m f k ω * c j) *
      (conj (vFun_56g h m f l η) * vFun_56g h m f j η) = c k * vFun_56g h m f k ω := by
    intro k
    rw [integral_finsetSum _ fun l _ => integrable_finsetSum _ fun j _ => (int_vv_58e hh hf hpos l j).const_mul _]
    have e3 : ∀ l, ∫ η in Ch h, ∑ j, ((((SigG_56g h m f)⁻¹ k l : ℝ) : ℂ) * vFun_56g h m f k ω * c j) *
        (conj (vFun_56g h m f l η) * vFun_56g h m f j η) =
        ∑ j, ((((SigG_56g h m f)⁻¹ k l : ℝ) : ℂ) * vFun_56g h m f k ω * c j) * ((SigG_56g h m f l j : ℝ) : ℂ) := by
      intro l
      rw [integral_finsetSum _ fun j _ => (int_vv_58e hh hf hpos l j).const_mul _]
      exact Finset.sum_congr rfl fun j _ => by rw [integral_const_mul, integral_vv_58e hh hf hpos]
    simp only [e3]
    rw [Finset.sum_comm]
    have e4 : ∀ j, ∑ l, ((((SigG_56g h m f)⁻¹ k l : ℝ) : ℂ) * vFun_56g h m f k ω * c j) * ((SigG_56g h m f l j : ℝ) : ℂ) =
        (((1 : Matrix (Fin n) (Fin n) ℝ) k j : ℝ) : ℂ) * (vFun_56g h m f k ω * c j) := by
      intro j
      rw [← Matrix.nonsing_inv_mul _ hG, Matrix.mul_apply, Complex.ofReal_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun l _ => by push_cast; ring
    simp only [e4, Matrix.one_apply]
    rw [Finset.sum_eq_single k (fun j _ hj => by simp [hj.symm]) (fun h => absurd (Finset.mem_univ k) h)]
    simp [mul_comm]
  simp only [e2]; rfl

lemma ker_memLp_58e (ω : E) : MemLp (fun η => kerPi_56g h m f ω η) 2 (volume.restrict (Ch h)) := by
  have h1 := (uV_memLp_58e hh hf hpos (m := m)
    (fun k => ∑ l, (((SigG_56g h m f)⁻¹ k l : ℝ) : ℂ) * conj (vFun_56g h m f l ω))).star
  refine (memLp_congr_ae (ae_of_all _ fun η => ?_)).1 h1
  show conj (uV_58e h m f _ η) = _
  rw [← ker_uV_58e, ker_conj_58e]

include hm in
/-- `∫_{C_h}|Π(ω,η)|²dη = Π(ω,ω)`. -/
theorem ker_marg_58e (ω : E) : ∫ η in Ch h, ‖kerPi_56g h m f ω η‖ ^ 2 = diagPi_56g h m f ω := by
  have h1 := ker_repro_58e hh hf hpos hm
    (fun k => ∑ l, (((SigG_56g h m f)⁻¹ k l : ℝ) : ℂ) * conj (vFun_56g h m f l ω)) ω
  simp only [← ker_uV_58e] at h1
  have e : ∀ η, kerPi_56g h m f ω η * kerPi_56g h m f η ω = ((‖kerPi_56g h m f ω η‖ ^ 2 : ℝ) : ℂ) := fun η => by
    rw [← ker_conj_58e ω η, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp only [e] at h1
  rw [integral_complex_ofReal] at h1
  rw [diagPi_56g, ← h1, Complex.ofReal_re]

include hm in
theorem ker_diag_nonneg_58e (ω : E) : 0 ≤ diagPi_56g h m f ω := by
  rw [← ker_marg_58e hh hf hpos hm]; exact integral_nonneg fun _ => sq_nonneg _

include hm in
/-- **Lower bound and localisation.** -/
theorem ker_loc_58e (c : Fin n → ℂ) {Nn : ℝ} (hN : 0 < Nn) (hNn : ∫ η in Ch h, ‖uV_58e h m f c η‖ ^ 2 = Nn) (ω : E) :
    ‖uV_58e h m f c ω‖ ^ 2 / Nn ≤ diagPi_56g h m f ω ∧ ∀ A : Set E, MeasurableSet A →
      ∫ η in Ch h ∩ A, ‖kerPi_56g h m f ω η‖ ^ 2 ≤ 2 * (diagPi_56g h m f ω - ‖uV_58e h m f c ω‖ ^ 2 / Nn) +
        2 * (‖uV_58e h m f c ω‖ ^ 2 / Nn ^ 2 * ∫ η in Ch h ∩ A, ‖uV_58e h m f c η‖ ^ 2) := by
  set u := uV_58e h m f c
  set a : ℂ := u ω / Nn
  set D : E → ℂ := fun η => kerPi_56g h m f ω η - a * conj (u η)
  have hu : MemLp u 2 (volume.restrict (Ch h)) := uV_memLp_58e hh hf hpos c
  have hk := ker_memLp_58e hh hf hpos (m := m) ω
  have hD : MemLp D 2 (volume.restrict (Ch h)) := hk.sub (hu.star.const_mul a)
  have ik : Integrable (fun η => ‖kerPi_56g h m f ω η‖ ^ 2) (volume.restrict (Ch h)) := hk.integrable_norm_pow two_ne_zero
  have iu : Integrable (fun η => ‖u η‖ ^ 2) (volume.restrict (Ch h)) := hu.integrable_norm_pow two_ne_zero
  have iD : Integrable (fun η => ‖D η‖ ^ 2) (volume.restrict (Ch h)) := hD.integrable_norm_pow two_ne_zero
  have iku : Integrable (fun η => kerPi_56g h m f ω η * u η) (volume.restrict (Ch h)) := hk.integrable_mul hu
  have key : ∫ η in Ch h, ‖D η‖ ^ 2 = diagPi_56g h m f ω - ‖u ω‖ ^ 2 / Nn := by
    have e : ∀ η, ‖D η‖ ^ 2 = ‖kerPi_56g h m f ω η‖ ^ 2 - 2 * (conj a * (kerPi_56g h m f ω η * u η)).re + ‖a‖ ^ 2 * ‖u η‖ ^ 2 := by
      intro η
      simp only [D, ← Complex.normSq_eq_norm_sq, Complex.normSq_sub, map_mul, Complex.normSq_conj, Complex.conj_conj]
      rw [show kerPi_56g h m f ω η * (conj a * u η) = conj a * (kerPi_56g h m f ω η * u η) by ring]; ring
    have i2 : Integrable (fun η => 2 * (conj a * (kerPi_56g h m f ω η * u η)).re) (volume.restrict (Ch h)) :=
      ((iku.const_mul (conj a)).re).const_mul 2
    have i3 : ∫ η in Ch h, (conj a * (kerPi_56g h m f ω η * u η)).re = (conj a * u ω).re := by
      have h1 := integral_re (iku.const_mul (conj a))
      have h2 : ∫ η in Ch h, conj a * (kerPi_56g h m f ω η * u η) = conj a * u ω := by
        rw [integral_const_mul, ker_repro_58e hh hf hpos hm]
      rw [h2] at h1; exact h1
    simp only [e]
    rw [integral_add (f := fun η => ‖kerPi_56g h m f ω η‖ ^ 2 - 2 * (conj a * (kerPi_56g h m f ω η * u η)).re)
      (ik.sub i2) (iu.const_mul _), integral_sub ik i2, integral_const_mul, integral_const_mul, i3, hNn,
      ker_marg_58e hh hf hpos hm]
    have e1 : (conj a * u ω).re = ‖u ω‖ ^ 2 / Nn := by
      have : conj a * u ω = ((‖u ω‖ ^ 2 / Nn : ℝ) : ℂ) := by
        simp only [a, map_div₀, Complex.conj_ofReal]
        rw [div_mul_eq_mul_div, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
      rw [this, Complex.ofReal_re]
    have e2 : ‖a‖ ^ 2 = ‖u ω‖ ^ 2 / Nn ^ 2 := by
      simp only [a, norm_div, Complex.norm_real, Real.norm_eq_abs, div_pow, sq_abs]
    rw [e1, e2]; field_simp; ring
  have h0 : 0 ≤ ∫ η in Ch h, ‖D η‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
  refine ⟨by linarith, fun A hA => ?_⟩
  have hsub : (Ch h : Set E) ∩ A ⊆ Ch h := inter_subset_left
  have hle : ∀ η, ‖kerPi_56g h m f ω η‖ ^ 2 ≤ 2 * ‖D η‖ ^ 2 + 2 * (‖a‖ ^ 2 * ‖u η‖ ^ 2) := by
    intro η
    have h1 : kerPi_56g h m f ω η = D η + a * conj (u η) := by simp only [D]; ring
    have h2 : ‖kerPi_56g h m f ω η‖ ≤ ‖D η‖ + ‖a‖ * ‖u η‖ := by
      rw [h1]; refine (norm_add_le _ _).trans ?_
      rw [norm_mul, RCLike.norm_conj]
    have h3 := pow_le_pow_left₀ (norm_nonneg _) h2 2
    nlinarith [sq_nonneg (‖D η‖ - ‖a‖ * ‖u η‖)]
  have iD' : IntegrableOn (fun η => ‖D η‖ ^ 2) (Ch h ∩ A) := IntegrableOn.mono_set iD hsub
  have iu' : IntegrableOn (fun η => ‖u η‖ ^ 2) (Ch h ∩ A) := IntegrableOn.mono_set iu hsub
  have ik' : IntegrableOn (fun η => ‖kerPi_56g h m f ω η‖ ^ 2) (Ch h ∩ A) := IntegrableOn.mono_set ik hsub
  have h4 := integral_mono ik' ((iD'.const_mul 2).add ((iu'.const_mul (‖a‖ ^ 2)).const_mul 2)) hle
  have h5 : ∫ η in Ch h ∩ A, ‖D η‖ ^ 2 ≤ ∫ η in Ch h, ‖D η‖ ^ 2 :=
    setIntegral_mono_set iD (ae_of_all _ fun _ => sq_nonneg _) (ae_of_all _ fun x hx => hsub hx)
  have e2 : ‖a‖ ^ 2 = ‖u ω‖ ^ 2 / Nn ^ 2 := by
    simp only [a, norm_div, Complex.norm_real, Real.norm_eq_abs, div_pow, sq_abs]
  simp only [Pi.add_apply] at h4
  rw [integral_add (iD'.const_mul 2) ((iu'.const_mul (‖a‖ ^ 2)).const_mul 2), integral_const_mul, integral_const_mul,
    integral_const_mul, e2] at h4
  rw [key] at h5
  linarith

include hm in
/-- **Extremal upper bound**: if `|u(ω)|² ≤ B‖u‖²` on `V`, then `Π(ω,ω) ≤ B`. -/
theorem ker_le_58e (ω : E) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ c : Fin n → ℂ, ‖uV_58e h m f c ω‖ ^ 2 ≤ B * ∫ η in Ch h, ‖uV_58e h m f c η‖ ^ 2) : diagPi_56g h m f ω ≤ B := by
  have h1 := hB fun k => ∑ l, (((SigG_56g h m f)⁻¹ k l : ℝ) : ℂ) * conj (vFun_56g h m f l ω)
  simp only [← ker_uV_58e] at h1
  have h2 : ∫ η in Ch h, ‖kerPi_56g h m f η ω‖ ^ 2 = diagPi_56g h m f ω := by
    rw [← ker_marg_58e hh hf hpos hm]
    exact integral_congr_ae (ae_of_all _ fun η => by beta_reduce; rw [← ker_conj_58e ω η, RCLike.norm_conj])
  have h3 := ker_diag_nonneg_58e hh hf hpos hm ω
  have h4 : ‖kerPi_56g h m f ω ω‖ = diagPi_56g h m f ω := by
    have h5 := ker_conj_58e (h := h) (m := m) (f := f) ω ω
    have h6 : kerPi_56g h m f ω ω = ((diagPi_56g h m f ω : ℝ) : ℂ) := (Complex.conj_eq_iff_re.1 h5).symm
    rw [h6, Complex.norm_real, Real.norm_of_nonneg h3]
  rw [h2, h4] at h1
  rcases h3.eq_or_lt with h7 | h7
  · rw [← h7]; exact hB0
  · exact le_of_mul_le_mul_right (by rw [← sq]; exact h1) h7

/-- **The trace as a double integral.** -/
theorem trace_dbl_58e {g : (Fin d → ℝ) → ℝ} (hg : GridSymb_56g h g) {s : E → ℝ} (hsm : Measurable s) {B : ℝ}
    (hB : ∀ ω, |s ω| ≤ B) (hgs : ∀ ω, foldE h g ω = s ω * foldE h f ω) :
    Integrable (fun z : E × E => s z.1 * s z.2 * ‖kerPi_56g h m f z.1 z.2‖ ^ 2)
      ((volume.restrict (Ch h)).prod (volume.restrict (Ch h))) ∧
    ((SigG_56g h m f)⁻¹ * SigG_56g h m g * (SigG_56g h m f)⁻¹ * SigG_56g h m g).trace =
      ∫ z, s z.1 * s z.2 * ‖kerPi_56g h m f z.1 z.2‖ ^ 2 ∂((volume.restrict (Ch h)).prod (volume.restrict (Ch h))) := by
  set S := (SigG_56g h m f)⁻¹
  set P : Fin n → Fin n → E → ℂ := fun l k ω => ((s ω : ℝ) : ℂ) * (conj (vFun_56g h m f l ω) * vFun_56g h m f k ω)
  have iP : ∀ l k, Integrable (P l k) (volume.restrict (Ch h)) := fun l k =>
    (int_vv_58e hh hf hpos l k).bdd_mul (c := B) (Complex.measurable_ofReal.comp hsm).aestronglyMeasurable
      (ae_of_all _ fun ω => by rw [Complex.norm_real, Real.norm_eq_abs]; exact hB ω)
  have e : ∀ z : E × E, ((s z.1 * s z.2 * ‖kerPi_56g h m f z.1 z.2‖ ^ 2 : ℝ) : ℂ) =
      ∑ k, ∑ l, ∑ i, ∑ j, ((S k l : ℝ) : ℂ) * ((S i j : ℝ) : ℂ) * (P j k z.1 * P l i z.2) := by
    intro z
    have h1 : ((‖kerPi_56g h m f z.1 z.2‖ ^ 2 : ℝ) : ℂ) = kerPi_56g h m f z.1 z.2 * kerPi_56g h m f z.2 z.1 := by
      rw [← ker_conj_58e z.1 z.2, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [Complex.ofReal_mul, h1]
    rw [show kerPi_56g h m f z.1 z.2 = ∑ k, ∑ l, ((S k l : ℝ) : ℂ) * (vFun_56g h m f k z.1 * conj (vFun_56g h m f l z.2)) from rfl,
      show kerPi_56g h m f z.2 z.1 = ∑ i, ∑ j, ((S i j : ℝ) : ℂ) * (vFun_56g h m f i z.2 * conj (vFun_56g h m f j z.1)) from rfl]
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [P]; push_cast; ring
  have iT : ∀ k l i j, Integrable (fun z : E × E => ((S k l : ℝ) : ℂ) * ((S i j : ℝ) : ℂ) * (P j k z.1 * P l i z.2))
      ((volume.restrict (Ch h)).prod (volume.restrict (Ch h))) := fun k l i j =>
    ((iP j k).mul_prod (iP l i)).const_mul _
  have iS : Integrable (fun z : E × E => ((s z.1 * s z.2 * ‖kerPi_56g h m f z.1 z.2‖ ^ 2 : ℝ) : ℂ))
      ((volume.restrict (Ch h)).prod (volume.restrict (Ch h))) := by
    simp only [e]
    exact integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => integrable_finsetSum _ fun i _ =>
      integrable_finsetSum _ fun j _ => iT k l i j
  have iR := iS.re
  simp only [RCLike.re_to_complex, Complex.ofReal_re] at iR
  refine ⟨iR, Complex.ofReal_injective ?_⟩
  rw [← integral_complex_ofReal]
  simp only [e]
  rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => integrable_finsetSum _ fun i _ =>
    integrable_finsetSum _ fun j _ => iT k l i j]
  have hP : ∀ l k, ∫ ω in Ch h, P l k ω = ((SigG_56g h m g l k : ℝ) : ℂ) := fun l k =>
    integral_vsv_58e hh hf hpos hg hgs l k
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.sum_mul]
  push_cast
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_finsetSum _ fun l _ => integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => iT k l i j]
  have e5 : ∀ l, ∫ z : E × E, ∑ i, ∑ j, ((S k l : ℝ) : ℂ) * ((S i j : ℝ) : ℂ) * (P j k z.1 * P l i z.2)
      ∂((volume.restrict (Ch h)).prod (volume.restrict (Ch h))) =
      ∑ i, ∑ j, ((S k l : ℝ) : ℂ) * ((S i j : ℝ) : ℂ) * (((SigG_56g h m g j k : ℝ) : ℂ) * ((SigG_56g h m g l i : ℝ) : ℂ)) := by
    intro l
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => iT k l i j]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => iT k l i j]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_const_mul, integral_prod_mul, hP, hP]
  simp only [e5]
  -- both sides are the sum over `(j,i,l)` of `S k l · G l i · S i j · G j k`
  rw [Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ =>
    show _ = ((S k l : ℝ) : ℂ) * ((S i j : ℝ) : ℂ) * (((SigG_56g h m g j k : ℝ) : ℂ) * ((SigG_56g h m g l i : ℝ) : ℂ)) by ring]
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_comm]
  rw [Finset.sum_comm]

end MLEJets.Bridge
#print axioms MLEJets.Bridge.ker_loc_58e
#print axioms MLEJets.Bridge.ker_le_58e
#print axioms MLEJets.Bridge.trace_dbl_58e
