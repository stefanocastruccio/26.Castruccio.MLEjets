import MLEJets.Bridge.HilbTest_57b
import MLEJets.Bridge.Design_57b
import MLEJets.Bridge.LemTracePaper_56g
import MLEJets.GridTaper.PcLowerConstruction
import GaussianLean.Lattice.BandHalfSpace

/-!
# Test vectors on grids in `L²(C_h)`

`F > 0` on `ℝ^d`, `G_h = {h m_i : i < n}` (`m : Fin n → ℤ^d` injective), `v_i = F^{1/2}e^{-i⟨·,hm_i⟩} ∈ L²(C_h)` (`vG_58b`),
`Φa = ∑_ia_iv_i = F^{1/2}â` (`Phi_58b`), `V = {Φa}` (`VG_58b`), `S` = multiplication by `s` (`mulOp_56g`), restricted to `V`
(`SG_58b`), `a^k_t = h^dχ(t)e^{i⟨k,t⟩}` (`gridVec`), `u_k = Φa^k/‖Φa^k‖` (`uG_58b`).
* `Phi_coe_58b`: `Φa^k = F^{1/2}\widehat{a^k}`; `norm_Phi_58b`, `inner_Phi_58b`, `quad_Phi_58b`: `‖Φa^k‖² = N_k`, `⟨Φa^k,Φa^l⟩ = P_{kl}`,
  `⟨Φa^k,SΦa^k⟩ = sQ`;
* `trace_grid_58b`: for `F = f_h` (folded) and `g_h = sF`: `dim V = n`, `tr(SΠSΠ) = tr(Σ[f]⁻¹Σ[g]Σ[f]⁻¹Σ[g])`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace MLEJets.TV57b

open MeasureTheory Set GaussianLean GaussianLean.TaperGrid GaussianLean.Taper GaussianLean.Poisson
open MLEJets.TraceR56g (L2Ch_56g mulOp_56g mulOp_coe_56g GridSymb_56g SigG_56g SigG_entry_56g SigG_posDef_56g)
open scoped InnerProductSpace ComplexConjugate ENNReal

variable {d n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- `F^{1/2}e^{-i⟨ω,hm⟩}`. -/
def vGf_58b (h : ℝ) (F : E → ℝ) (m : Fin d → ℤ) (ω : E) : ℂ := ((√(F ω) : ℝ) : ℂ) * gwave h m ω

/-- `v_m = F^{1/2}e^{-i⟨·,hm⟩} ∈ L²(C_h)`. -/
def vG_58b (h : ℝ) (F : E → ℝ) (m : Fin d → ℤ) : L2Ch_56g d h :=
  open Classical in if hv : MemLp (vGf_58b h F m) 2 (volume.restrict (Ch h)) then hv.toLp _ else 0

/-- `Φa = F^{1/2}â`, `a ∈ ℂ^{G_h}`. -/
def Phi_58b (h : ℝ) (F : E → ℝ) (m : Fin n → Fin d → ℤ) (a : Fin n → ℂ) : L2Ch_56g d h := ∑ i, a i • vG_58b h F (m i)

/-- `V = {F^{1/2}â : a ∈ ℂ^{G_h}}`. -/
abbrev VG_58b (h : ℝ) (F : E → ℝ) (m : Fin n → Fin d → ℤ) : Submodule ℂ (L2Ch_56g d h) :=
  Submodule.span ℂ (Set.range fun i => vG_58b h F (m i))

/-- Multiplication by `s`, restricted to `V`. -/
def SG_58b (h : ℝ) (F : E → ℝ) (m : Fin n → Fin d → ℤ) (s : E → ℝ) : VG_58b h F m →ₗ[ℂ] L2Ch_56g d h :=
  (mulOp_56g h s : L2Ch_56g d h →ₗ[ℂ] L2Ch_56g d h) ∘ₗ (VG_58b h F m).subtype

/-- `a^k = (h^dχ(t)e^{i⟨k,t⟩})_{t ∈ G_h}`. -/
def aG_58b (h : ℝ) (χ : E → ℝ) (m : Fin n → Fin d → ℤ) (k : E) : Fin n → ℂ := fun i => gridVec h χ k (m i)

lemma Phi_mem_58b (h : ℝ) (F : E → ℝ) (m : Fin n → Fin d → ℤ) (a : Fin n → ℂ) : Phi_58b h F m a ∈ VG_58b h F m :=
  Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- `u_k = Φa^k/‖Φa^k‖ ∈ V`. -/
def uG_58b (h : ℝ) (F : E → ℝ) (χ : E → ℝ) (m : Fin n → Fin d → ℤ) (k : E) : VG_58b h F m :=
  ((‖Phi_58b h F m (aG_58b h χ m k)‖⁻¹ : ℝ) : ℂ) • ⟨Phi_58b h F m (aG_58b h χ m k), Phi_mem_58b h F m _⟩

lemma mulOp_symm_58b {h : ℝ} {s : E → ℝ} (hsm : Measurable s) {B : ℝ} (hB : ∀ ω, |s ω| ≤ B) (u w : L2Ch_56g d h) :
    ⟪mulOp_56g h s u, w⟫_ℂ = ⟪u, mulOp_56g h s w⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [mulOp_coe_56g hsm hB u, mulOp_coe_56g hsm hB w] with ω h1 h2
  rw [h1, h2]; simp only [RCLike.inner_apply, map_mul, Complex.conj_ofReal]; ring

lemma SG_symm_58b {h : ℝ} (F : E → ℝ) (m : Fin n → Fin d → ℤ) {s : E → ℝ} (hsm : Measurable s) {B : ℝ}
    (hB : ∀ ω, |s ω| ≤ B) : Symm_57b (SG_58b h F m s) := fun _ _ => mulOp_symm_58b hsm hB _ _

section Grid

variable {F : EuclideanSpace ℝ (Fin d) → ℝ} {Cf Mf : ℝ} (hF : DensityRatio F Cf Mf) {h : ℝ}
include hF

lemma vG_coe_58b (m : Fin d → ℤ) : vG_58b h F m =ᵐ[volume.restrict (Ch h)] vGf_58b h F m := by
  have hv : MemLp (vGf_58b h F m) 2 (volume.restrict (Ch h)) := by
    have hm : Measurable (vGf_58b h F m) :=
      (Complex.measurable_ofReal.comp hF.meas.sqrt).mul (continuous_gwave h m).measurable
    rw [memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable]
    refine (integrableOn_F hF h).congr (Filter.Eventually.of_forall fun ω => ?_)
    simp only [vGf_58b, norm_mul, norm_gwave, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    exact (Real.sq_sqrt (hF.pos ω).le).symm
  rw [vG_58b, dite_eq_left hv]; exact hv.coeFn_toLp

/-- `Φa = F^{1/2}∑_ia_ie^{-i⟨·,hm_i⟩}`. -/
lemma Phi_coe_58b (m : Fin n → Fin d → ℤ) (a : Fin n → ℂ) : Phi_58b h F m a =ᵐ[volume.restrict (Ch h)]
    fun ω => ((√(F ω) : ℝ) : ℂ) * ∑ i, a i * gwave h (m i) ω := by
  refine (Lp.coeFn_fun_finsetSum _ _).trans ?_
  have h1 : ∀ᵐ ω ∂(volume.restrict (Ch (d := d) h)), ∀ i, (a i • vG_58b h F (m i) : L2Ch_56g d h) ω =
      a i * vGf_58b h F (m i) ω := by
    refine ae_all_iff.2 fun i => ?_
    filter_upwards [Lp.coeFn_smul (a i) (vG_58b h F (m i)), vG_coe_58b hF (h := h) (m i)] with ω h1 h2
    rw [h1, Pi.smul_apply, h2, smul_eq_mul]
  filter_upwards [h1] with ω h1
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [h1 i, vGf_58b]; ring

omit hF in
/-- `\widehat{a^k}` is a sum over `G_h` when `χ` vanishes on `hℤ^d` outside `G_h`. -/
lemma gridFT_eq_58b {χ : E → ℝ} {m : Fin n → Fin d → ℤ} (hm : Function.Injective m)
    (hχ0 : ∀ p, p ∉ Set.range m → χ (h • zE p) = 0) (k ω : E) :
    gridFT h χ k ω = ∑ i, aG_58b h χ m k i * gwave h (m i) ω := by
  classical
  unfold gridFT
  rw [tsum_eq_sum (s := Finset.univ.image m) fun p hp => by
    have : p ∉ Set.range m := fun ⟨i, hi⟩ => hp (Finset.mem_image.2 ⟨i, Finset.mem_univ i, hi⟩)
    simp [gridVec, hχ0 p this]]
  rw [Finset.sum_image fun i _ j _ hij => hm hij]
  rfl

lemma Phi_a_coe_58b {χ : E → ℝ} {m : Fin n → Fin d → ℤ} (hm : Function.Injective m)
    (hχ0 : ∀ p, p ∉ Set.range m → χ (h • zE p) = 0) (k : E) :
    Phi_58b h F m (aG_58b h χ m k) =ᵐ[volume.restrict (Ch h)] fun ω => ((√(F ω) : ℝ) : ℂ) * gridFT h χ k ω := by
  refine (Phi_coe_58b hF m _).trans (Filter.Eventually.of_forall fun ω => ?_)
  simp only [gridFT_eq_58b hm hχ0]

/-- `⟨Φa^k,Φa^l⟩ = P_{kl}`. -/
lemma inner_Phi_58b {χ : E → ℝ} {m : Fin n → Fin d → ℤ} (hm : Function.Injective m)
    (hχ0 : ∀ p, p ∉ Set.range m → χ (h • zE p) = 0) (k l : E) :
    ⟪Phi_58b h F m (aG_58b h χ m k), Phi_58b h F m (aG_58b h χ m l)⟫_ℂ = Pkl F h χ k l := by
  rw [L2.inner_def, Pkl]
  refine integral_congr_ae ?_
  filter_upwards [Phi_a_coe_58b hF hm hχ0 k, Phi_a_coe_58b hF hm hχ0 l] with ω h1 h2
  have h0 : ((√(F ω) : ℝ) : ℂ) * ((√(F ω) : ℝ) : ℂ) = ((F ω : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hF.pos ω).le]
  rw [h1, h2, RCLike.inner_apply, map_mul, Complex.conj_ofReal, ← h0]; ring

/-- `‖Φa^k‖² = N_k`. -/
lemma norm_Phi_58b {χ : E → ℝ} {m : Fin n → Fin d → ℤ} (hm : Function.Injective m)
    (hχ0 : ∀ p, p ∉ Set.range m → χ (h • zE p) = 0) (k : E) : ‖Phi_58b h F m (aG_58b h χ m k)‖ ^ 2 = Nk F h χ k := by
  have h1 : ((‖Phi_58b h F m (aG_58b h χ m k)‖ ^ 2 : ℝ) : ℂ) = ((Nk F h χ k : ℝ) : ℂ) := by
    have h2 := inner_Phi_58b hF hm hχ0 k k
    have h3 : ⟪Phi_58b h F m (aG_58b h χ m k), Phi_58b h F m (aG_58b h χ m k)⟫_ℂ =
        ((‖Phi_58b h F m (aG_58b h χ m k)‖ ^ 2 : ℝ) : ℂ) := by rw [inner_self_eq_norm_sq_to_K]; norm_cast
    rw [← h3, h2, Pkl, Nk, ← integral_complex_ofReal]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    simp only
    rw [mul_comm (conj _), Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring
  exact Complex.ofReal_injective h1

/-- `⟨Φa^k,SΦa^k⟩ = ∫_{C_h}sF|\widehat{a^k}|²`. -/
lemma quad_Phi_58b {χ : E → ℝ} {m : Fin n → Fin d → ℤ} (hm : Function.Injective m)
    (hχ0 : ∀ p, p ∉ Set.range m → χ (h • zE p) = 0) {s : E → ℝ} (hsm : Measurable s) {B : ℝ} (hB : ∀ ω, |s ω| ≤ B) (k : E) :
    ⟪Phi_58b h F m (aG_58b h χ m k), mulOp_56g h s (Phi_58b h F m (aG_58b h χ m k))⟫_ℂ = ((sQ F s h χ k : ℝ) : ℂ) := by
  rw [L2.inner_def, sQ, ← integral_complex_ofReal]
  refine integral_congr_ae ?_
  filter_upwards [Phi_a_coe_58b hF hm hχ0 k, mulOp_coe_56g hsm hB (Phi_58b h F m (aG_58b h χ m k))] with ω h1 h2
  have h0 : ((√(F ω) : ℝ) : ℂ) * ((√(F ω) : ℝ) : ℂ) = ((F ω : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hF.pos ω).le]
  have h3 : gridFT h χ k ω * conj (gridFT h χ k ω) = ((‖gridFT h χ k ω‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [h2, h1, RCLike.inner_apply, map_mul, Complex.conj_ofReal, Complex.ofReal_mul, Complex.ofReal_mul, ← h0, ← h3]; ring

section U

variable {χ : EuclideanSpace ℝ (Fin d) → ℝ} {m : Fin n → Fin d → ℤ} (hm : Function.Injective m)
  (hχ0 : ∀ p, p ∉ Set.range m → χ (h • zE p) = 0)
include hm hχ0

/-- `‖u_k‖ = 1` if `‖Φa^k‖ > 0`. -/
lemma norm_uG_58b {k : E} (hk : 0 < Nk F h χ k) : ‖uG_58b h F χ m k‖ = 1 := by
  have h1 := norm_Phi_58b hF hm hχ0 k
  have h2 : 0 < ‖Phi_58b h F m (aG_58b h χ m k)‖ := by
    refine lt_of_le_of_ne (norm_nonneg _) fun h0 => ?_
    rw [← h0] at h1; simp at h1; linarith
  show ‖((‖Phi_58b h F m (aG_58b h χ m k)‖⁻¹ : ℝ) : ℂ) • Phi_58b h F m (aG_58b h χ m k)‖ = 1
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.2 h2), inv_mul_cancel₀ h2.ne']

/-- `|⟨u_k,u_l⟩| = |P_{kl}|/(N_kN_l)^{1/2}`. -/
lemma inner_uG_58b (k l : E) : ‖⟪(uG_58b h F χ m k : L2Ch_56g d h), (uG_58b h F χ m l : L2Ch_56g d h)⟫_ℂ‖ =
    ‖Pkl F h χ k l‖ / √(Nk F h χ k * Nk F h χ l) := by
  have h1 : ∀ k, √(Nk F h χ k) = ‖Phi_58b h F m (aG_58b h χ m k)‖ := fun k => by
    rw [← norm_Phi_58b hF hm hχ0 k, Real.sqrt_sq (norm_nonneg _)]
  rw [Real.sqrt_mul (Nk_nonneg hF h χ k), h1, h1]
  show ‖⟪((‖Phi_58b h F m (aG_58b h χ m k)‖⁻¹ : ℝ) : ℂ) • Phi_58b h F m (aG_58b h χ m k),
    ((‖Phi_58b h F m (aG_58b h χ m l)‖⁻¹ : ℝ) : ℂ) • Phi_58b h F m (aG_58b h χ m l)⟫_ℂ‖ = _
  rw [inner_smul_left, inner_smul_right, inner_Phi_58b hF hm hχ0, Complex.conj_ofReal, norm_mul, norm_mul, Complex.norm_real,
    Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 (norm_nonneg _)),
    abs_of_nonneg (inv_nonneg.2 (norm_nonneg _)), div_eq_mul_inv, mul_inv]
  ring

/-- **`σ_k = ⟨Su_k,u_k⟩ = sQ/N_k`.** -/
lemma sigma_uG_58b {s : E → ℝ} (hsm : Measurable s) {B : ℝ} (hB : ∀ ω, |s ω| ≤ B) (k : E) :
    (⟪(uG_58b h F χ m k : L2Ch_56g d h), SG_58b h F m s (uG_58b h F χ m k)⟫_ℂ).re = sQ F s h χ k / Nk F h χ k := by
  have e : ⟪(uG_58b h F χ m k : L2Ch_56g d h), SG_58b h F m s (uG_58b h F χ m k)⟫_ℂ =
      ((sQ F s h χ k / Nk F h χ k : ℝ) : ℂ) := by
    show ⟪((‖Phi_58b h F m (aG_58b h χ m k)‖⁻¹ : ℝ) : ℂ) • Phi_58b h F m (aG_58b h χ m k),
      mulOp_56g h s (((‖Phi_58b h F m (aG_58b h χ m k)‖⁻¹ : ℝ) : ℂ) • Phi_58b h F m (aG_58b h χ m k))⟫_ℂ = _
    rw [map_smul, inner_smul_left, inner_smul_right, quad_Phi_58b hF hm hχ0 hsm hB, Complex.conj_ofReal,
      ← norm_Phi_58b hF hm hχ0 k]
    push_cast; rw [div_eq_mul_inv, ← inv_pow]; ring
  rw [e, Complex.ofReal_re]

end U

end Grid

/-- **The step to the covariance trace** (`lem:trace`): for `F = f_h` and `g_h = sF`, `s` bounded,
`dim V = n` and `tr(SΠSΠ) = tr(Σ[f]⁻¹Σ[g]Σ[f]⁻¹Σ[g])`. -/
theorem trace_grid_58b {h : ℝ} (hh : 0 < h) {f g : (Fin d → ℝ) → ℝ} (hf : GridSymb_56g h f) (hpos : ∀ ω, 0 < f ω)
    (hg : GridSymb_56g h g) {Cf Mf : ℝ} (hF : DensityRatio (foldE h f) Cf Mf) {m : Fin n → Fin d → ℤ}
    (hm : Function.Injective m) {s : E → ℝ} (hsm : Measurable s) {B : ℝ} (hB : ∀ ω, |s ω| ≤ B)
    (hgs : ∀ ω, foldE h g ω = s ω * foldE h f ω) :
    Module.finrank ℂ (VG_58b h (foldE h f) m) = n ∧ trSq_57b (SG_58b h (foldE h f) m s) =
      ((SigG_56g h m f)⁻¹ * SigG_56g h m g * ((SigG_56g h m f)⁻¹ * SigG_56g h m g)).trace := by
  have key : ∀ i j ω, conj (vGf_58b h (foldE h f) (m i) ω) * vGf_58b h (foldE h f) (m j) ω =
      ((foldE h f ω : ℝ) : ℂ) * (conj (gwave h (m i) ω) * gwave h (m j) ω) := fun i j ω => by
    have h0 : ((√(foldE h f ω) : ℝ) : ℂ) * ((√(foldE h f ω) : ℝ) : ℂ) = ((foldE h f ω : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hF.pos ω).le]
    rw [← h0]; simp only [vGf_58b, map_mul, Complex.conj_ofReal]; ring
  have hG : IsUnit (SigG_56g h m f).det := isUnit_iff_ne_zero.2 (SigG_posDef_56g hh hm hf hpos).det_pos.ne'
  have h1 := trace_basis_57b (v := fun i => vG_58b h (foldE h f) (m i)) (G := SigG_56g h m f) (M := SigG_56g h m g) hG
    (fun i j => by
      rw [L2.inner_def, SigG_entry_56g hh m hf]
      refine integral_congr_ae ?_
      filter_upwards [vG_coe_58b hF (h := h) (m i), vG_coe_58b hF (h := h) (m j)] with ω h1 h2
      rw [h1, h2, RCLike.inner_apply, mul_comm, key])
    (SG_58b h (foldE h f) m s) (fun i j => by
      show ⟪vG_58b h (foldE h f) (m i), mulOp_56g h s (vG_58b h (foldE h f) (m j))⟫_ℂ = _
      rw [L2.inner_def, SigG_entry_56g hh m hg]
      refine integral_congr_ae ?_
      filter_upwards [vG_coe_58b hF (h := h) (m i), vG_coe_58b hF (h := h) (m j),
        mulOp_coe_56g hsm hB (vG_58b h (foldE h f) (m j))] with ω h1 h2 h3
      rw [h3, h1, h2, RCLike.inner_apply, hgs, Complex.ofReal_mul, mul_assoc ((s ω : ℝ) : ℂ) ((foldE h f ω : ℝ) : ℂ), ← key]; ring)
  exact ⟨h1.1, h1.2.2⟩

end MLEJets.TV57b
