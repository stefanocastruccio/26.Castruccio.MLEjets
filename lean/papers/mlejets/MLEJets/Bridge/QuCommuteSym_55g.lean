import MLEJets.Bridge.P2InfoJetL2
import MLEJets.NlNoiseBoundary

/-!
# `lem:qucommute` for the trace form of the information, and the Schur complement step

Paper: `supp/part1.tex` l.696–722 (`lem:qucommute`, `prop:qucommute`).

For the noisy data at locations `x`, `Σ = Σ[f₀] + σ²I`, the information between two score symbols `g`, `h` is
`trB(g,h) = ½tr(Σ⁻¹Σ[gf₀]Σ⁻¹Σ[hf₀])` (the paper's `½tr(ΠS_gΠS_h)`), and `μ^ε_T` has the density `gramDensEps`.

* `trB_self_le_55g`: `trB(g,g) ≤ ½∫g²dμ^ε_T` (`gd-lem:bessel`(b)).
* **`trB_decouple_55g`** (`lem:qucommute`): `(trB(g,h) − ½∫gh dμ)² ≤ (½∫g²dμ − trB(g,g))(½∫h²dμ − trB(h,h))`. The defect
  `½∫g²dμ − trB(g,g) = ½‖(I−Π)S_gΠ‖²_HS` is a nonnegative quadratic form in the symbol; this is its Cauchy–Schwarz
  inequality, so no operator `Π` is needed.
* **`quad_schur_55g`**: `v_J²(G_JJ − Σ_{b≠J}(G_Jb+G_bJ)²/(4c)) ≤ vᵀGv` if `G ≥ cI`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton Metric Module
open GaussianLean.L2Noisy GaussianLean.L2Compression
open scoped ENNReal MatrixOrder

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

section Sym

variable {m : ℕ} (x : Fin m → EuclideanSpace ℝ (Fin d)) (f0 : EuclideanSpace ℝ (Fin d) → ℝ) (σ2 : ℝ)

/-- `trB(g,h) = ½tr(Σ⁻¹Σ[gf₀]Σ⁻¹Σ[hf₀])`, `Σ = Σ[f₀] + σ²I`: the information between the score symbols `g`, `h`. -/
def trB_55g (g h : E → ℝ) : ℝ :=
  ((specCov volume x f0 + σ2 • (1 : Matrix (Fin m) (Fin m) ℝ))⁻¹ * specCov volume x (fun ω => g ω * f0 ω) *
    (specCov volume x f0 + σ2 • (1 : Matrix (Fin m) (Fin m) ℝ))⁻¹ * specCov volume x (fun ω => h ω * f0 ω)).trace / 2

lemma trB_symm_55g (g h : E → ℝ) : trB_55g x f0 σ2 g h = trB_55g x f0 σ2 h g := by
  unfold trB_55g
  rw [Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc]

lemma specCov_add_smul_55g {w₁ w₂ : E → ℝ} (h₁ : Integrable w₁) (h₂ : Integrable w₂) (t : ℝ) :
    specCov volume x (fun ω => w₁ ω + t * w₂ ω) = specCov volume x w₁ + t • specCov volume x w₂ := by
  have h3 : Integrable fun ω => (-t) * w₂ ω := h₂.const_mul _
  have := specCov_sub' (μ := volume) x h₁ h3
  rw [specCov_const_mul, neg_smul, sub_neg_eq_add] at this
  rw [← this]; congr 1; funext ω; ring

lemma sf_integrable_55g {f0 : E → ℝ} (hpos : ∀ ω, 0 < f0 ω) (hfm : Measurable f0) (hfi : Integrable f0) {g : E → ℝ}
    (hg : Measurable g) (hg2 : Integrable fun ω => g ω ^ 2 * f0 ω) : Integrable fun ω => g ω * f0 ω := by
  refine ((hg2.add hfi).div_const 2).mono' (hg.mul hfm).aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
  have hf := (hpos ω).le
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hf]
  have : |g ω| ≤ (g ω ^ 2 + 1) / 2 := by nlinarith [sq_abs (g ω), sq_nonneg (|g ω| - 1)]
  calc |g ω| * f0 ω ≤ (g ω ^ 2 + 1) / 2 * f0 ω := mul_le_mul_of_nonneg_right this hf
    _ = (g ω ^ 2 * f0 ω + f0 ω) / 2 := by ring

/-- `trB(g + th, g + th) = trB(g,g) + 2t trB(g,h) + t² trB(h,h)`. -/
lemma trB_expand_55g {f0 : E → ℝ} (hpos : ∀ ω, 0 < f0 ω) (hfm : Measurable f0) (hfi : Integrable f0) {g h : E → ℝ}
    (hg : Measurable g) (hg2 : Integrable fun ω => g ω ^ 2 * f0 ω) (hh : Measurable h)
    (hh2 : Integrable fun ω => h ω ^ 2 * f0 ω) (t : ℝ) :
    trB_55g x f0 σ2 (fun ω => g ω + t * h ω) (fun ω => g ω + t * h ω) =
      trB_55g x f0 σ2 g g + 2 * t * trB_55g x f0 σ2 g h + t ^ 2 * trB_55g x f0 σ2 h h := by
  have hs := trB_symm_55g x f0 σ2 h g
  have e : specCov volume x (fun ω => (g ω + t * h ω) * f0 ω) =
      specCov volume x (fun ω => g ω * f0 ω) + t • specCov volume x (fun ω => h ω * f0 ω) := by
    rw [← specCov_add_smul_55g x (sf_integrable_55g hpos hfm hfi hg hg2) (sf_integrable_55g hpos hfm hfi hh hh2)]
    congr 1; funext ω; ring
  simp only [trB_55g] at hs ⊢
  rw [e]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, trace_add, trace_smul, smul_eq_mul]
  linear_combination t * hs

/-- **`½‖ΠS_gΠ‖² ≤ ½∫g²dμ^ε_T`** (`gd-lem:bessel`(b)), any square integrable symbol. -/
theorem trB_self_le_55g {f0 : E → ℝ} (hpos : ∀ ω, 0 < f0 ω) (hfm : Measurable f0) (hfi : Integrable f0)
    {σ2 : ℝ} (hσ : 0 < σ2) {g : E → ℝ} (hg : Measurable g) (hg2 : Integrable fun ω => g ω ^ 2 * f0 ω) :
    trB_55g x f0 σ2 g g ≤ (∫ ω, g ω ^ 2 * gramDensEps volume x f0 σ2 ω) / 2 := by
  set S := specCov volume x f0 + σ2 • (1 : Matrix (Fin m) (Fin m) ℝ) with hS
  have hpd : S.PosDef := posDef_add_noise (specCov_posSemidef (μ := volume) x (fun ω => (hpos ω).le) hfi) hσ
  set W := CFC.sqrt S
  have hWW : W * Wᵀ = S := by
    simp only [W]; rw [transpose_sqrt, cfcSqrt_mul_cfcSqrt hpd]
  have hWu : IsUnit W.det := by
    have h1 : W.det * W.det = S.det := by rw [← hWW, det_mul, det_transpose]
    exact isUnit_iff_ne_zero.2 fun h0 => hpd.det_pos.ne' (by rw [← h1, h0, zero_mul])
  have hwh := inv_whiten_eq hWu hWW
  have hsf := sf_integrable_55g hpos hfm hfi hg hg2
  have hdS : W⁻¹ * specCov volume x (fun ω => g ω * f0 ω) * W⁻¹ᵀ =
      l2Mat (noisyMeasN volume m) (noisyBasisN f0 x W⁻¹ σ2) (Sum.elim (fun p => g p.1) fun _ => 0) := by
    rw [l2Mat_noisyBasisN (fun ω => (hpos ω).le) hfm hg.aestronglyMeasurable hsf x _ hσ.le 0, zero_mul, zero_smul,
      add_zero]
  unfold trB_55g
  rw [← hS, trace_whiten₂ hwh, hdS]
  set M := l2Mat (noisyMeasN volume m) (noisyBasisN f0 x W⁻¹ σ2) (Sum.elim (fun p => g p.1) fun _ => 0) with hM
  have hsymm : ∀ i l, M i l = M l i := fun i l => by
    simp only [hM, l2Mat, Matrix.of_apply]; congr 1; funext z; ring
  have htr : (M * M).trace = ∑ i, ∑ l, M i l ^ 2 := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, sq]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by rw [hsymm l i]
  have hhs := hs_l2Mat_noisyBasisN_L2 (μ := volume) hpos hfm hfi x W hWu hσ hWW hg hg2
  rw [← hM] at hhs
  rw [htr]
  linarith

lemma sq_dens_integrable_55g {f0 : E → ℝ} (hpos : ∀ ω, 0 < f0 ω) (hfm : Measurable f0) (hfi : Integrable f0)
    {σ2 : ℝ} (hσ : 0 < σ2) {g : E → ℝ} (hg : Measurable g) (hg2 : Integrable fun ω => g ω ^ 2 * f0 ω) :
    Integrable fun ω => g ω ^ 2 * gramDensEps volume x f0 σ2 ω := by
  have hk0 := gramDensEps_nonneg (μ := volume) x (fun ω => (hpos ω).le) hfi hσ
  refine (hg2.const_mul ((m : ℝ) / σ2)).mono' ((hg.pow_const 2).mul
    (measurable_gramDensEps x hfm σ2)).aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (hk0 ω))]
  have h1 := gramDensEps_le_noise (μ := volume) x (fun ω => (hpos ω).le) hfi hσ ω
  calc _ ≤ g ω ^ 2 * ((m : ℝ) * f0 ω / σ2) := mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
    _ = _ := by ring

lemma mul_dens_integrable_55g {f0 : E → ℝ} (hpos : ∀ ω, 0 < f0 ω) (hfm : Measurable f0) (hfi : Integrable f0)
    {σ2 : ℝ} (hσ : 0 < σ2) {g h : E → ℝ} (hg : Measurable g) (hg2 : Integrable fun ω => g ω ^ 2 * f0 ω)
    (hh : Measurable h) (hh2 : Integrable fun ω => h ω ^ 2 * f0 ω) :
    Integrable fun ω => g ω * h ω * gramDensEps volume x f0 σ2 ω := by
  have hk0 := gramDensEps_nonneg (μ := volume) x (fun ω => (hpos ω).le) hfi hσ
  refine ((sq_dens_integrable_55g x hpos hfm hfi hσ hg hg2).add
    (sq_dens_integrable_55g x hpos hfm hfi hσ hh hh2)).mono' ((hg.mul hh).mul
    (measurable_gramDensEps x hfm σ2)).aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hk0 ω), Pi.add_apply, ← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ (hk0 ω)
  rw [abs_mul]
  nlinarith [sq_abs (g ω), sq_abs (h ω), sq_nonneg (|g ω| - |h ω|), abs_nonneg (g ω), abs_nonneg (h ω)]

/-- **`lem:qucommute`** in trace form: Cauchy–Schwarz for the defect `½∫g²dμ − trB(g,g)`. -/
theorem trB_decouple_55g {f0 : E → ℝ} (hpos : ∀ ω, 0 < f0 ω) (hfm : Measurable f0) (hfi : Integrable f0)
    {σ2 : ℝ} (hσ : 0 < σ2) {g h : E → ℝ} (hg : Measurable g) (hg2 : Integrable fun ω => g ω ^ 2 * f0 ω)
    (hh : Measurable h) (hh2 : Integrable fun ω => h ω ^ 2 * f0 ω) :
    (trB_55g x f0 σ2 g h - (∫ ω, g ω * h ω * gramDensEps volume x f0 σ2 ω) / 2) ^ 2 ≤
      ((∫ ω, g ω ^ 2 * gramDensEps volume x f0 σ2 ω) / 2 - trB_55g x f0 σ2 g g) *
        ((∫ ω, h ω ^ 2 * gramDensEps volume x f0 σ2 ω) / 2 - trB_55g x f0 σ2 h h) := by
  set k := gramDensEps volume x f0 σ2
  have i1 := sq_dens_integrable_55g x hpos hfm hfi hσ hg hg2
  have i2 := sq_dens_integrable_55g x hpos hfm hfi hσ hh hh2
  have i3 := mul_dens_integrable_55g x hpos hfm hfi hσ hg hg2 hh hh2
  have key : ∀ t : ℝ, 0 ≤ ((∫ ω, h ω ^ 2 * k ω) / 2 - trB_55g x f0 σ2 h h) * (t * t) +
      (2 * ((∫ ω, g ω * h ω * k ω) / 2 - trB_55g x f0 σ2 g h)) * t +
      ((∫ ω, g ω ^ 2 * k ω) / 2 - trB_55g x f0 σ2 g g) := fun t => by
    have hm : Measurable fun ω => g ω + t * h ω := hg.add (hh.const_mul t)
    have hs2 : Integrable fun ω => (g ω + t * h ω) ^ 2 * f0 ω := by
      refine ((hg2.const_mul 2).add (hh2.const_mul (2 * t ^ 2))).mono'
        ((hm.pow_const 2).mul hfm).aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (hpos ω).le), Pi.add_apply]
      have : (g ω + t * h ω) ^ 2 ≤ 2 * g ω ^ 2 + 2 * t ^ 2 * h ω ^ 2 := by nlinarith [sq_nonneg (g ω - t * h ω)]
      calc _ ≤ (2 * g ω ^ 2 + 2 * t ^ 2 * h ω ^ 2) * f0 ω := mul_le_mul_of_nonneg_right this (hpos ω).le
        _ = _ := by ring
    have h1 := trB_self_le_55g x hpos hfm hfi hσ hm hs2
    rw [trB_expand_55g x σ2 hpos hfm hfi hg hg2 hh hh2 t] at h1
    have e : ∫ ω, (g ω + t * h ω) ^ 2 * k ω =
        (∫ ω, g ω ^ 2 * k ω) + 2 * t * (∫ ω, g ω * h ω * k ω) + t ^ 2 * ∫ ω, h ω ^ 2 * k ω := by
      have j3 : Integrable fun ω => 2 * t * (g ω * h ω * k ω) := i3.const_mul _
      have j2 : Integrable fun ω => t ^ 2 * (h ω ^ 2 * k ω) := i2.const_mul _
      have j12 : Integrable fun ω => g ω ^ 2 * k ω + 2 * t * (g ω * h ω * k ω) := i1.add j3
      rw [← integral_const_mul, ← integral_const_mul, ← integral_add i1 j3, ← integral_add j12 j2]
      refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
      ring
    change _ ≤ (∫ ω, (g ω + t * h ω) ^ 2 * k ω) / 2 at h1
    rw [e] at h1
    nlinarith
  have hD := discrim_le_zero key
  unfold discrim at hD
  nlinarith

end Sym

/-! ### The Schur complement step -/

/-- `v_J²(G_JJ − Σ_{b≠J}(G_Jb + G_bJ)²/(4c)) ≤ vᵀGv` when `G ≥ cI`. -/
theorem quad_schur_55g {p : ℕ} (G : Matrix (Fin p) (Fin p) ℝ) (J : Fin p) {c : ℝ} (hc : 0 < c)
    (hG : ∀ v : Fin p → ℝ, c * ∑ a, v a ^ 2 ≤ v ⬝ᵥ (G *ᵥ v)) (v : Fin p → ℝ) :
    v J ^ 2 * (G J J - (∑ b ∈ Finset.univ.erase J, (G J b + G b J) ^ 2) / (4 * c)) ≤ v ⬝ᵥ (G *ᵥ v) := by
  classical
  set z : Fin p → ℝ := Function.update v J 0
  have hv : v = v J • Pi.single J 1 + z := by
    funext a
    by_cases h : a = J
    · subst h; simp [z]
    · simp [z, h]
  have hzz := hG z
  have hquad : v ⬝ᵥ (G *ᵥ v) = v J ^ 2 * G J J + v J * ∑ b ∈ Finset.univ.erase J, (G J b + G b J) * z b +
      z ⬝ᵥ (G *ᵥ z) := by
    have e1 : (Pi.single J 1 : Fin p → ℝ) ⬝ᵥ (G *ᵥ z) = ∑ b, G J b * z b := by
      rw [single_one_dotProduct]; rfl
    have e2 : z ⬝ᵥ (G *ᵥ (Pi.single J 1 : Fin p → ℝ)) = ∑ b, G b J * z b := by
      rw [mulVec_single_one, dotProduct]; exact Finset.sum_congr rfl fun b _ => mul_comm _ _
    have e3 : (Pi.single J 1 : Fin p → ℝ) ⬝ᵥ (G *ᵥ (Pi.single J 1 : Fin p → ℝ)) = G J J := by
      rw [single_one_dotProduct, mulVec_single_one]; rfl
    have hzJ : z J = 0 := by simp [z]
    have e4 : ∑ b ∈ Finset.univ.erase J, (G J b + G b J) * z b = ∑ b, G J b * z b + ∑ b, G b J * z b := by
      rw [Finset.sum_erase _ (by rw [hzJ, mul_zero]), ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun b _ => by ring
    rw [e4, ← e1, ← e2, ← e3]
    conv_lhs => rw [hv]
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct, smul_dotProduct,
      dotProduct_smul, smul_eq_mul]
    ring
  have hz2 : ∑ b ∈ Finset.univ.erase J, z b ^ 2 = ∑ b, z b ^ 2 := by
    refine Finset.sum_erase _ ?_; simp [z]
  have hterm : ∑ b ∈ Finset.univ.erase J, (-(v J ^ 2 * (G J b + G b J) ^ 2 / (4 * c)) - c * z b ^ 2) ≤
      ∑ b ∈ Finset.univ.erase J, v J * ((G J b + G b J) * z b) := by
    refine Finset.sum_le_sum fun b _ => ?_
    have h4 : 0 ≤ (v J * (G J b + G b J) + 2 * c * z b) ^ 2 / (4 * c) := by positivity
    have e5 : (v J * (G J b + G b J) + 2 * c * z b) ^ 2 / (4 * c) =
        v J ^ 2 * (G J b + G b J) ^ 2 / (4 * c) + v J * ((G J b + G b J) * z b) + c * z b ^ 2 := by
      field_simp; ring
    linarith
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hz2, ← Finset.mul_sum, Finset.sum_neg_distrib, ← Finset.sum_div,
    ← Finset.mul_sum] at hterm
  rw [hquad]
  have e6 : v J ^ 2 * (G J J - (∑ b ∈ Finset.univ.erase J, (G J b + G b J) ^ 2) / (4 * c)) =
      v J ^ 2 * G J J - v J ^ 2 * (∑ b ∈ Finset.univ.erase J, (G J b + G b J) ^ 2) / (4 * c) := by ring
  rw [e6]
  linarith

end MLEJets.Bridge
end
