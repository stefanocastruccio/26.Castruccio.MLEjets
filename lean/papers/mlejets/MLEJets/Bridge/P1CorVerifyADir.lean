import Mathlib
import GaussianLean.Lattice.AnnulusCells
import GaussianLean.Matrices.QuadFormBounds
import MLEJets.LowerShells

/-!
# `cor:verify`(a) with several boundary coordinates: polar coordinates and the directional Gram matrix

Paper: `arxiv/ms.tex`, Corollary `S-cor:verify`(a), Assumption `S-ass:L`(iii) (`s_j(ω) = σ_j(ω̂)|ω|^{-d/2} +
o(|ω|^{-d/2})`, `𝒜_{jk} = ∫_{S^{d-1}}σ_jσ_k ≻ 0`), `κ_j = |D|𝒜_{jj}/{2d(2π)^d}`, proof of `S-thm:gdlan`(a).

General:
* `lintegral_polar_mul`, `integral_polar_mul`: polar coordinates for `Φ(x)ψ(|x|)` with `Φ` positively
  `0`-homogeneous: `∫_{x≠0} Φψ(|x|) = (∫_{S} Φ dμ_S)(∫_0^∞ ψ(r)r^{d-1}dr)`, `μ_S = μ.toSphere`
  (from Mathlib's `measurePreserving_homeomorphUnitSphereProd`).
* `integral_closedAnnulus_dir`: `∫_{a≤|ω|≤b} Φ(ω)|ω|^{-d} = (∫_S Φ) log(b/a)`.
* `dirN σ = σ(ω/|ω|)`, `gramDir σ` (`𝒜`), `integral_sphere_sq_eq_gram` (`∫_S σ_w² = wᵀ𝒜w`).
* **`logShell_dir_unif`**: under `S-ass:L`(iii) (uniform in `j`), for every `ε > 0`, eventually in `K` and for all
  `w`, `|∫_{1≤|ω|≤K} s_w² − (wᵀ𝒜w) log K| ≤ ε|w|² log K`. This is the directional replacement for
  `BoundaryScoreAss.sJ_sq_lower` (which needs `σ` constant), uniform in the direction `w`.
* `logShell_dir_two_sided`: with `𝒜 ≻ 0`, `c|w|² log K ≤ ∫_{1≤|ω|≤K}s_w² ≤ C|w|² log K`.
* `env_of_dir`: `|s_j| ≤ C(1+|ω|)^{-d/2}` from the directional expansion (directional `envJ`).
* `toSphere_real_univ` (`|S^{d-1}| = Vd d`) and `gramDir_const`: for constant `σ_j`, `𝒜_{jj} = A_j|S^{d-1}|`, so the
  paper's `κ_j` reduces to the `κ` of `gd-cor:universal` (consistency of the normalisation).

No `sorry`, no `axiom`.
-/

noncomputable section
set_option autoImplicit false

namespace MLEJets.Part1Lower

open MeasureTheory Filter Topology Set Metric Module Matrix
open scoped ENNReal

section Polar

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] (μ : Measure V) [μ.IsAddHaarMeasure]

/-- `∫⁻ ψ dμ_{(0,∞), r^n dr} = ∫⁻_{r>0} ψ(r) r^n dr`. -/
lemma lintegral_volumeIoiPow (n : ℕ) {ψ : ℝ → ℝ≥0∞} (hψ : Measurable ψ) :
    ∫⁻ r, ψ r ∂(Measure.volumeIoiPow n) = ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ n) * ψ r := by
  rw [Measure.volumeIoiPow]
  have h := lintegral_withDensity_eq_lintegral_mul (Measure.comap Subtype.val (volume : Measure ℝ))
    (by fun_prop : Measurable fun r : Ioi (0 : ℝ) => ENNReal.ofReal (r.val ^ n)) (hψ.comp measurable_subtypeVal)
  refine h.trans ?_
  exact lintegral_subtype_comap measurableSet_Ioi (fun r => ENNReal.ofReal (r ^ n) * ψ r)

/-- **Polar coordinates for products** (general): for `Φ` positively `0`-homogeneous and `ψ` radial,
`∫⁻_{x≠0} Φ(x)ψ(|x|) dμ = (∫⁻_{S} Φ dμ_S)(∫⁻_{r>0} ψ(r) r^{d-1} dr)`, `μ_S = μ.toSphere`. -/
theorem lintegral_polar_mul {Φ : V → ℝ≥0∞} (hΦ : Measurable Φ) (hhom : ∀ x : V, ∀ r : ℝ, 0 < r → Φ (r • x) = Φ x)
    {ψ : ℝ → ℝ≥0∞} (hψ : Measurable ψ) :
    ∫⁻ x in ({0}ᶜ : Set V), Φ x * ψ ‖x‖ ∂μ =
      (∫⁻ y : sphere (0 : V) 1, Φ y ∂μ.toSphere) *
        ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (finrank ℝ V - 1)) * ψ r := by
  rw [← lintegral_subtype_comap (measurableSet_singleton (0 : V)).compl]
  set G : sphere (0 : V) 1 × Ioi (0 : ℝ) → ℝ≥0∞ := fun p => Φ p.1 * ψ p.2 with hG
  have hcomp : ∀ x : ({0}ᶜ : Set V), Φ x * ψ ‖(x : V)‖ = G (homeomorphUnitSphereProd V x) := by
    intro x
    have hx : 0 < ‖(x : V)‖ := norm_pos_iff.2 x.2
    simp only [hG, homeomorphUnitSphereProd_apply_fst_coe, homeomorphUnitSphereProd_apply_snd_coe]
    rw [hhom _ _ (inv_pos.2 hx)]
  simp_rw [hcomp]
  rw [(Measure.measurePreserving_homeomorphUnitSphereProd μ).lintegral_comp_emb
    (homeomorphUnitSphereProd V).measurableEmbedding G]
  have h := lintegral_prod_mul (μ := μ.toSphere) (ν := Measure.volumeIoiPow (finrank ℝ V - 1))
    (hΦ.comp measurable_subtypeVal).aemeasurable (hψ.comp measurable_subtypeVal).aemeasurable
  refine h.trans ?_
  rw [← lintegral_volumeIoiPow _ hψ]
  rfl

/-- Real version of `lintegral_volumeIoiPow`. -/
lemma integral_volumeIoiPow (n : ℕ) (ψ : ℝ → ℝ) :
    ∫ r, ψ r ∂(Measure.volumeIoiPow n) = ∫ r in Ioi (0 : ℝ), r ^ n * ψ r := by
  rw [Measure.volumeIoiPow, integral_withDensity_eq_integral_toReal_smul
    (by fun_prop : Measurable fun r : Ioi (0 : ℝ) => ENNReal.ofReal (r.val ^ n))
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have h := integral_subtype_comap (μ := (volume : Measure ℝ)) (s := Ioi (0 : ℝ)) measurableSet_Ioi (fun r => r ^ n * ψ r)
  refine Eq.trans ?_ h
  refine integral_congr_ae (Eventually.of_forall fun r => ?_)
  have : 0 ≤ (r : ℝ) ^ n := pow_nonneg (le_of_lt r.2) n
  simp [ENNReal.toReal_ofReal this, smul_eq_mul]

/-- **Polar coordinates for products, real form** (general, no integrability needed). -/
theorem integral_polar_mul {Φ : V → ℝ} (hhom : ∀ x : V, ∀ r : ℝ, 0 < r → Φ (r • x) = Φ x) (ψ : ℝ → ℝ) :
    ∫ x in ({0}ᶜ : Set V), Φ x * ψ ‖x‖ ∂μ =
      (∫ y : sphere (0 : V) 1, Φ y ∂μ.toSphere) * ∫ r in Ioi (0 : ℝ), r ^ (finrank ℝ V - 1) * ψ r := by
  rw [← integral_subtype_comap (measurableSet_singleton (0 : V)).compl]
  set G : sphere (0 : V) 1 × Ioi (0 : ℝ) → ℝ := fun p => Φ p.1 * ψ p.2 with hG
  have hcomp : ∀ x : ({0}ᶜ : Set V), Φ x * ψ ‖(x : V)‖ = G (homeomorphUnitSphereProd V x) := by
    intro x
    have hx : 0 < ‖(x : V)‖ := norm_pos_iff.2 x.2
    simp only [hG, homeomorphUnitSphereProd_apply_fst_coe, homeomorphUnitSphereProd_apply_snd_coe]
    rw [hhom _ _ (inv_pos.2 hx)]
  simp_rw [hcomp]
  rw [(Measure.measurePreserving_homeomorphUnitSphereProd μ).integral_comp
    (homeomorphUnitSphereProd V).measurableEmbedding G]
  have h := integral_prod_mul (μ := μ.toSphere) (ν := Measure.volumeIoiPow (finrank ℝ V - 1))
    (fun y : sphere (0 : V) 1 => Φ y) (fun r : Ioi (0 : ℝ) => ψ r)
  refine h.trans ?_
  rw [← integral_volumeIoiPow _ ψ]

/-- `∫_a^b r^{d-1}r^{-d} dr = log(b/a)`. -/
lemma integral_Ioi_pow_indicator {k : ℕ} {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ r in Ioi (0 : ℝ), r ^ k * (Icc a b).indicator (fun r => r ^ (-((k + 1 : ℕ) : ℝ))) r =
      Real.log (b / a) := by
  have hsub : Icc a b ⊆ Ioi (0 : ℝ) := fun r hr => lt_of_lt_of_le ha hr.1
  have e : (fun r => r ^ k * (Icc a b).indicator (fun r => r ^ (-((k + 1 : ℕ) : ℝ))) r) =
      (Icc a b).indicator (fun r => r⁻¹) := by
    funext r
    by_cases hr : r ∈ Icc a b
    · have r0 : 0 < r := hsub hr
      rw [indicator_of_mem hr, indicator_of_mem hr, Real.rpow_neg r0.le, Real.rpow_natCast, pow_succ]
      field_simp
    · rw [indicator_of_notMem hr, indicator_of_notMem hr, mul_zero]
  rw [e, setIntegral_indicator measurableSet_Icc, inter_eq_right.2 hsub, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hab, integral_inv_of_pos ha (lt_of_lt_of_le ha hab)]

/-- **Directional log-shell integral** (general): for `Φ` positively `0`-homogeneous and `0 < a ≤ b`,
`∫_{a≤|ω|≤b} Φ(ω)|ω|^{-d} dω = (∫_{S^{d-1}} Φ) log(b/a)`. -/
theorem integral_closedAnnulus_dir [Nontrivial V] {Φ : V → ℝ}
    (hhom : ∀ x : V, ∀ r : ℝ, 0 < r → Φ (r • x) = Φ x) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ x in (GaussianLean.closedAnnulus a b : Set V), Φ x * ‖x‖ ^ (-(finrank ℝ V : ℝ)) ∂μ =
      (∫ y : sphere (0 : V) 1, Φ y ∂μ.toSphere) * Real.log (b / a) := by
  have hd : 0 < finrank ℝ V := finrank_pos
  set ψ : ℝ → ℝ := (Icc a b).indicator (fun r => r ^ (-(finrank ℝ V : ℝ))) with hψ
  have hsub : (GaussianLean.closedAnnulus a b : Set V) ⊆ {0}ᶜ := fun x hx h0 => by
    have : ‖x‖ = 0 := by rw [mem_singleton_iff.1 h0, norm_zero]
    have := hx.1; linarith
  have e1 : ∫ x in (GaussianLean.closedAnnulus a b : Set V), Φ x * ‖x‖ ^ (-(finrank ℝ V : ℝ)) ∂μ =
      ∫ x in ({0}ᶜ : Set V), Φ x * ψ ‖x‖ ∂μ := by
    have hpre : (GaussianLean.closedAnnulus a b : Set V) = ({0}ᶜ : Set V) ∩ (fun x : V => ‖x‖) ⁻¹' Icc a b := by
      ext x; constructor
      · intro hx; exact ⟨hsub hx, hx⟩
      · intro hx; exact hx.2
    have hm : MeasurableSet ((fun x : V => ‖x‖) ⁻¹' Icc a b) := measurableSet_Icc.preimage measurable_norm
    rw [hpre, ← setIntegral_indicator hm]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [hψ, Set.indicator, mem_preimage]
    split_ifs <;> simp
  rw [e1, integral_polar_mul μ hhom ψ]
  congr 1
  have := integral_Ioi_pow_indicator (k := finrank ℝ V - 1) ha hab
  rwa [Nat.sub_add_cancel hd] at this

end Polar

section Dir

variable {d q : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- `σ(ω/|ω|)`: the `0`-homogeneous extension of an angular function. -/
def dirN (σ : E → ℝ) (ω : E) : ℝ := σ (‖ω‖⁻¹ • ω)

lemma dirN_smul (σ : E → ℝ) (x : E) {r : ℝ} (hr : 0 < r) : dirN σ (r • x) = dirN σ x := by
  unfold dirN
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  congr 1
  rw [norm_smul, Real.norm_of_nonneg hr.le, smul_smul, mul_inv]
  congr 1; field_simp

lemma dirN_sphere (σ : E → ℝ) (y : sphere (0 : E) 1) : dirN σ y = σ y := by
  unfold dirN; rw [mem_sphere_zero_iff_norm.1 y.2, inv_one, one_smul]

lemma dirN_meas {σ : E → ℝ} (hσ : Measurable σ) : Measurable (dirN σ) := by
  unfold dirN; fun_prop

/-- The paper's Gram matrix `𝒜_{jk} = ∫_{S^{d-1}} σ_jσ_k` (surface measure `volume.toSphere`). -/
def gramDir (σ : Fin q → E → ℝ) : Matrix (Fin q) (Fin q) ℝ :=
  Matrix.of fun j k => ∫ y : sphere (0 : E) 1, σ j y * σ k y ∂(volume : Measure E).toSphere

lemma gramDir_symm (σ : Fin q → E → ℝ) : (gramDir σ).IsSymm := by
  ext j k; simp [gramDir, Matrix.transpose_apply, mul_comm]

/-- `∫_S σ_w² = wᵀ𝒜w` for `σ_w = ∑w_jσ_j` (bounded measurable `σ_j`). -/
lemma integral_sphere_sq_eq_gram {σ : Fin q → E → ℝ} (hσm : ∀ j, Measurable (σ j)) {M : ℝ}
    (hσb : ∀ j ω, |σ j ω| ≤ M) (w : Fin q → ℝ) :
    ∫ y : sphere (0 : E) 1, (∑ j, w j * σ j y) ^ 2 ∂(volume : Measure E).toSphere =
      w ⬝ᵥ (gramDir σ *ᵥ w) := by
  have hint : ∀ j k, Integrable (fun y : sphere (0 : E) 1 => w j * σ j y * (w k * σ k y))
      (volume : Measure E).toSphere := by
    intro j k
    refine Integrable.of_bound (C := |w j| * M * (|w k| * M)) ?_ (Eventually.of_forall fun y => ?_)
    · exact (((hσm j).comp measurable_subtypeVal).const_mul _ |>.mul
        (((hσm k).comp measurable_subtypeVal).const_mul _)).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
      have h0 : 0 ≤ M := (abs_nonneg _).trans (hσb j 0)
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hσb j _) (abs_nonneg _))
        (mul_le_mul_of_nonneg_left (hσb k _) (abs_nonneg _)) (by positivity) (by positivity)
  have e : ∀ y : sphere (0 : E) 1, (∑ j, w j * σ j y) ^ 2 = ∑ j, ∑ k, w j * σ j y * (w k * σ k y) := by
    intro y; rw [sq, Finset.sum_mul_sum]
  simp_rw [e]
  rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => hint j k]
  simp only [dotProduct, mulVec, gramDir, Matrix.of_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_finsetSum _ fun k _ => hint j k]
  refine Finset.sum_congr rfl fun k _ => ?_
  have e2 : (fun y : sphere (0 : E) 1 => w j * σ j y * (w k * σ k y)) =
      fun y : sphere (0 : E) 1 => (w j * w k) * (σ j y * σ k y) := by funext y; ring
  rw [e2, integral_const_mul]
  ring

/-- `(∑|w_j|)² ≤ q∑w_j²`. -/
lemma sum_abs_sq_le (w : Fin q → ℝ) : (∑ j, |w j|) ^ 2 ≤ q * ∑ j, w j ^ 2 := by
  have h := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun j => |w j|)
  simpa [sq_abs] using h

/-- Pointwise error at high frequency: if `||ω|^{d/2}s_j(ω) - σ_j(ω̂)| ≤ η` and `|σ_j| ≤ M`, then
`|s_w² - σ_w(ω̂)²|ω|^{-d}| ≤ (2Mη+η²)q|w|²|ω|^{-d}`. -/
lemma dir_err_far {s σ : Fin q → E → ℝ} {M η : ℝ} (hM : 0 ≤ M) (hη : 0 ≤ η) (hσb : ∀ j ω, |σ j ω| ≤ M)
    {ω : E} (hω : 0 < ‖ω‖) (hD : ∀ j, |‖ω‖ ^ ((d : ℝ) / 2) * s j ω - dirN (σ j) ω| ≤ η) (w : Fin q → ℝ) :
    |(∑ j, w j * s j ω) ^ 2 - (∑ j, w j * dirN (σ j) ω) ^ 2 * ‖ω‖ ^ (-(d : ℝ))| ≤
      (2 * M * η + η ^ 2) * q * (∑ j, w j ^ 2) * ‖ω‖ ^ (-(d : ℝ)) := by
  set t := ‖ω‖ ^ ((d : ℝ) / 2) with ht
  have ht0 : 0 < t := Real.rpow_pos_of_pos hω _
  have htt : ‖ω‖ ^ (-(d : ℝ)) = (t ^ 2)⁻¹ := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul hω.le, Real.rpow_neg hω.le]; norm_num
  set S := ∑ j, |w j|
  set σw := ∑ j, w j * dirN (σ j) ω
  set Dw := ∑ j, w j * (t * s j ω - dirN (σ j) ω)
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hσw : |σw| ≤ M * S := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [abs_mul, mul_comm M]
    exact mul_le_mul_of_nonneg_left (hσb j _) (abs_nonneg _)
  have hDw : |Dw| ≤ η * S := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [abs_mul, mul_comm η]
    exact mul_le_mul_of_nonneg_left (hD j) (abs_nonneg _)
  have hsw : t * (∑ j, w j * s j ω) = σw + Dw := by
    simp only [σw, Dw, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_; ring
  have hsw' : (∑ j, w j * s j ω) = (σw + Dw) / t := by rw [← hsw]; field_simp
  have hq := sum_abs_sq_le w
  rw [htt, hsw']
  have e : ((σw + Dw) / t) ^ 2 - σw ^ 2 * (t ^ 2)⁻¹ = (2 * σw * Dw + Dw ^ 2) * (t ^ 2)⁻¹ := by
    field_simp; ring
  rw [e, abs_mul, abs_of_pos (inv_pos.2 (pow_pos ht0 2))]
  refine mul_le_mul_of_nonneg_right ?_ (inv_pos.2 (pow_pos ht0 2)).le
  have h1 : |2 * σw * Dw + Dw ^ 2| ≤ (2 * M * η + η ^ 2) * S ^ 2 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_two, abs_pow]
    have := mul_le_mul hσw hDw (abs_nonneg _) (by positivity)
    have h2 : |Dw| ^ 2 ≤ (η * S) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hDw 2
    nlinarith
  refine h1.trans ?_
  have h3 : 0 ≤ 2 * M * η + η ^ 2 := by positivity
  calc (2 * M * η + η ^ 2) * S ^ 2 ≤ (2 * M * η + η ^ 2) * (q * ∑ j, w j ^ 2) :=
        mul_le_mul_of_nonneg_left hq h3
    _ = _ := by ring

/-- Pointwise bound at moderate frequency (`|ω| ≥ 1`): `|s_w² - σ_w²|ω|^{-d}| ≤ (C_b²+M²)q|w|²`. -/
lemma dir_err_near {s σ : Fin q → E → ℝ} {M Cb : ℝ} (hσb : ∀ j ω, |σ j ω| ≤ M) (hsb : ∀ j ω, |s j ω| ≤ Cb)
    {ω : E} (hω : 1 ≤ ‖ω‖) (w : Fin q → ℝ) :
    |(∑ j, w j * s j ω) ^ 2 - (∑ j, w j * dirN (σ j) ω) ^ 2 * ‖ω‖ ^ (-(d : ℝ))| ≤
      (Cb ^ 2 + M ^ 2) * q * (∑ j, w j ^ 2) := by
  set S := ∑ j, |w j|
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hb : ∀ (g : Fin q → E → ℝ) (B : ℝ), (∀ j ω, |g j ω| ≤ B) → |∑ j, w j * g j ω| ≤ B * S := by
    intro g B hg
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [abs_mul, mul_comm B]
    exact mul_le_mul_of_nonneg_left (hg j _) (abs_nonneg _)
  have h1 := hb s Cb hsb
  have h2 := hb (fun j => dirN (σ j)) M (fun j ω => hσb j _)
  have hp0 : 0 ≤ ‖ω‖ ^ (-(d : ℝ)) := Real.rpow_nonneg (norm_nonneg _) _
  have hp1 : ‖ω‖ ^ (-(d : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hω (by simp)
  have hq := sum_abs_sq_le w
  refine (abs_sub _ _).trans ?_
  rw [abs_pow, abs_mul, abs_pow, abs_of_nonneg hp0]
  have a1 : |∑ j, w j * s j ω| ^ 2 ≤ Cb ^ 2 * S ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have a2 : |∑ j, w j * dirN (σ j) ω| ^ 2 ≤ M ^ 2 * S ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
  have a3 : |∑ j, w j * dirN (σ j) ω| ^ 2 * ‖ω‖ ^ (-(d : ℝ)) ≤ M ^ 2 * S ^ 2 :=
    (mul_le_of_le_one_right (sq_nonneg _) hp1).trans a2
  calc _ ≤ (Cb ^ 2 + M ^ 2) * S ^ 2 := by linarith
    _ ≤ (Cb ^ 2 + M ^ 2) * (q * ∑ j, w j ^ 2) := mul_le_mul_of_nonneg_left hq (by positivity)
    _ = _ := by ring

/-- A measurable function bounded on `{a ≤ |ω| ≤ b}` is integrable there. -/
lemma intOn_closedAnnulus_of_bound {g : E → ℝ} (hg : Measurable g) {a b B : ℝ}
    (hB : ∀ ω ∈ (GaussianLean.closedAnnulus a b : Set E), |g ω| ≤ B) :
    IntegrableOn g (GaussianLean.closedAnnulus a b : Set E) :=
  Measure.integrableOn_of_bounded (M := B)
    ((measure_mono (fun ω (hω : ω ∈ (GaussianLean.closedAnnulus a b : Set E)) =>
      (mem_closedBall_zero_iff.2 hω.2 : ω ∈ closedBall (0 : E) b))).trans_lt measure_closedBall_lt_top).ne
    hg.aestronglyMeasurable
    ((ae_restrict_mem (GaussianLean.closedAnnulus_measurableSet a b)).mono fun ω hω => by
      rw [Real.norm_eq_abs]; exact hB ω hω)

/-- **Directional log-shell asymptotics, uniform in the direction** (general; the analytic core of the Gram matrix in
`thm:gdlan`(a) / `cor:verify`(a)). If `s_j(ω) = σ_j(ω̂)|ω|^{-d/2} + o(|ω|^{-d/2})` uniformly in `j` (`hlim`), with
`s_j`, `σ_j` bounded measurable, then for every `ε > 0`, for all large `K` and **all** `w`,
`|∫_{1≤|ω|≤K} s_w² - (wᵀ𝒜w) log K| ≤ ε|w|² log K`, `s_w = ∑w_js_j`, `𝒜_{jk} = ∫_{S^{d-1}}σ_jσ_k`. -/
theorem logShell_dir_unif (hd : 0 < d) {s σ : Fin q → E → ℝ} (hsm : ∀ j, Measurable (s j)) {Cb M : ℝ}
    (hsb : ∀ j ω, |s j ω| ≤ Cb) (hσm : ∀ j, Measurable (σ j)) (hσb : ∀ j ω, |σ j ω| ≤ M)
    (hlim : ∀ η > 0, ∃ R : ℝ, ∀ j ω, R ≤ ‖ω‖ → |‖ω‖ ^ ((d : ℝ) / 2) * s j ω - dirN (σ j) ω| ≤ η) :
    ∀ ε > 0, ∀ᶠ K : ℝ in atTop, ∀ w : Fin q → ℝ,
      |(∫ ω in (GaussianLean.closedAnnulus 1 K : Set E), (∑ j, w j * s j ω) ^ 2) -
          (w ⬝ᵥ (gramDir σ *ᵥ w)) * Real.log K| ≤ ε * (∑ j, w j ^ 2) * Real.log K := by
  intro ε hε
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hfin : (finrank ℝ E : ℝ) = d := by rw [finrank_euclideanSpace_fin]
  set M' := max M 0 with hM'
  have hM0 : 0 ≤ M' := le_max_right _ _
  have hσb' : ∀ j ω, |σ j ω| ≤ M' := fun j ω => (hσb j ω).trans (le_max_left _ _)
  set Vs : ℝ := ∫ _y : sphere (0 : E) 1, (1 : ℝ) ∂(volume : Measure E).toSphere with hVs
  have hVs0 : 0 ≤ Vs := integral_nonneg fun _ => zero_le_one
  set c : ℝ := (2 * M' + 1) * q * Vs + 1 with hc
  have hc0 : 0 < c := by positivity
  set η : ℝ := min 1 (ε / (2 * c)) with hη
  have hη0 : 0 < η := lt_min one_pos (by positivity)
  have hη1 : η ≤ 1 := min_le_left _ _
  have hηc : η ≤ ε / (2 * c) := min_le_right _ _
  obtain ⟨R, hR⟩ := hlim η hη0
  set R' := max R 1 with hR'
  have hR'1 : 1 ≤ R' := le_max_right _ _
  set B : ℝ := (Cb ^ 2 + M' ^ 2) * q with hB
  have hB0 : 0 ≤ B := by positivity
  set Vb : ℝ := (volume : Measure E).real (closedBall (0 : E) R') with hVb
  have hVb0 : 0 ≤ Vb := measureReal_nonneg
  filter_upwards [eventually_ge_atTop R', Real.tendsto_log_atTop.eventually_ge_atTop (2 * B * Vb / ε)]
    with K hK hlogK w
  have hK1 : 1 ≤ K := hR'1.trans hK
  have hlog0 : 0 ≤ Real.log K := Real.log_nonneg hK1
  set A : Set E := GaussianLean.closedAnnulus 1 K with hA
  have hAm : MeasurableSet A := GaussianLean.closedAnnulus_measurableSet _ _
  set nw := ∑ j, w j ^ 2 with hnw
  have hnw0 : 0 ≤ nw := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hpm : Measurable fun ω : E => ‖ω‖ ^ (-(d : ℝ)) := measurable_norm.pow_const _
  have hfm : Measurable fun ω => (∑ j, w j * s j ω) ^ 2 :=
    (Finset.measurable_sum _ fun j _ => (hsm j).const_mul _).pow_const 2
  have hgm : Measurable fun ω => (∑ j, w j * dirN (σ j) ω) ^ 2 * ‖ω‖ ^ (-(d : ℝ)) :=
    ((Finset.measurable_sum _ fun j _ => (dirN_meas (hσm j)).const_mul _).pow_const 2).mul hpm
  -- the main term
  have hgint : ∫ ω in A, (∑ j, w j * dirN (σ j) ω) ^ 2 * ‖ω‖ ^ (-(d : ℝ)) =
      (w ⬝ᵥ (gramDir σ *ᵥ w)) * Real.log K := by
    have h := integral_closedAnnulus_dir (V := E) volume (Φ := fun ω => (∑ j, w j * dirN (σ j) ω) ^ 2)
      (fun x r hr => by simp only [dirN_smul _ _ hr]) one_pos hK1
    rw [hfin, div_one] at h
    rw [h]
    congr 1
    simp_rw [dirN_sphere]
    exact integral_sphere_sq_eq_gram hσm hσb' w
  -- pointwise error bounds on `A`
  set c1 : ℝ := (2 * M' * η + η ^ 2) * q with hc1
  have hc10 : 0 ≤ c1 := by positivity
  have hnear : ∀ ω ∈ A, |(∑ j, w j * s j ω) ^ 2 - (∑ j, w j * dirN (σ j) ω) ^ 2 * ‖ω‖ ^ (-(d : ℝ))| ≤
      B * nw := fun ω hω => (dir_err_near (s := s) hσb' hsb hω.1 w).trans (le_of_eq (by rw [hB, hnw]))
  have hpt : ∀ ω ∈ A, |(∑ j, w j * s j ω) ^ 2 - (∑ j, w j * dirN (σ j) ω) ^ 2 * ‖ω‖ ^ (-(d : ℝ))| ≤
      nw * (c1 * ‖ω‖ ^ (-(d : ℝ)) + B * (closedBall (0 : E) R').indicator (fun _ => (1 : ℝ)) ω) := by
    intro ω hω
    have hω1 : 1 ≤ ‖ω‖ := hω.1
    have hp0 : 0 ≤ ‖ω‖ ^ (-(d : ℝ)) := Real.rpow_nonneg (norm_nonneg _) _
    have hi0 : 0 ≤ (closedBall (0 : E) R').indicator (fun _ => (1 : ℝ)) ω :=
      indicator_nonneg (fun _ _ => zero_le_one) _
    by_cases hfar : R' ≤ ‖ω‖
    · have h := dir_err_far (s := s) hM0 hη0.le hσb' (lt_of_lt_of_le one_pos hω1)
        (fun j => hR j ω ((le_max_left _ _).trans hfar)) w
      refine h.trans ?_
      have e : (2 * M' * η + η ^ 2) * q * (∑ j, w j ^ 2) * ‖ω‖ ^ (-(d : ℝ)) =
          nw * (c1 * ‖ω‖ ^ (-(d : ℝ))) := by rw [hc1, hnw]; ring
      rw [e]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (mul_nonneg hB0 hi0)) hnw0
    · have hin : ω ∈ closedBall (0 : E) R' := mem_closedBall_zero_iff.2 (not_le.1 hfar).le
      refine (hnear ω hω).trans ?_
      rw [indicator_of_mem hin, mul_one, mul_comm B nw]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (mul_nonneg hc10 hp0)) hnw0
  have hdiffI : IntegrableOn (fun ω => (∑ j, w j * s j ω) ^ 2 -
      (∑ j, w j * dirN (σ j) ω) ^ 2 * ‖ω‖ ^ (-(d : ℝ))) A :=
    intOn_closedAnnulus_of_bound (hfm.sub hgm) hnear
  have hgI : IntegrableOn (fun ω => (∑ j, w j * dirN (σ j) ω) ^ 2 * ‖ω‖ ^ (-(d : ℝ))) A :=
    intOn_closedAnnulus_of_bound hgm (B := (0 + M' ^ 2) * q * nw) fun ω hω => by
      have h := dir_err_near (s := fun _ _ => (0 : ℝ)) (Cb := 0) hσb' (fun _ _ => by simp) hω.1 w
      simp only [mul_zero, Finset.sum_const_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, zero_sub, abs_neg] at h
      exact h
  have hpI : IntegrableOn (fun ω : E => ‖ω‖ ^ (-(d : ℝ))) A :=
    intOn_closedAnnulus_of_bound hpm (B := 1) fun ω hω => by
      rw [abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      exact Real.rpow_le_one_of_one_le_of_nonpos hω.1 (by simp)
  have hiI : IntegrableOn ((closedBall (0 : E) R').indicator (fun _ => (1 : ℝ))) A :=
    intOn_closedAnnulus_of_bound ((measurable_const.indicator measurableSet_closedBall)) (B := 1)
      fun ω _ => by
        by_cases h : ω ∈ closedBall (0 : E) R' <;> simp [h]
  have hsplit : ∫ ω in A, (∑ j, w j * s j ω) ^ 2 =
      (∫ ω in A, ((∑ j, w j * s j ω) ^ 2 - (∑ j, w j * dirN (σ j) ω) ^ 2 * ‖ω‖ ^ (-(d : ℝ)))) +
        ∫ ω in A, (∑ j, w j * dirN (σ j) ω) ^ 2 * ‖ω‖ ^ (-(d : ℝ)) := by
    rw [← integral_add hdiffI hgI]; congr 1; funext ω; ring
  have hrad : ∫ ω in A, ‖ω‖ ^ (-(d : ℝ)) = Vs * Real.log K := by
    have h := integral_closedAnnulus_dir (V := E) volume (Φ := fun _ => (1 : ℝ)) (fun _ _ _ => rfl) one_pos hK1
    rw [hfin, div_one] at h
    simp only [one_mul] at h
    exact h
  have hind : ∫ ω in A, (closedBall (0 : E) R').indicator (fun _ => (1 : ℝ)) ω ≤ Vb := by
    rw [setIntegral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul, mul_one]
    exact measureReal_mono inter_subset_right measure_closedBall_lt_top.ne
  have hbound : |∫ ω in A, ((∑ j, w j * s j ω) ^ 2 - (∑ j, w j * dirN (σ j) ω) ^ 2 * ‖ω‖ ^ (-(d : ℝ)))| ≤
      nw * (c1 * (Vs * Real.log K) + B * Vb) := by
    refine (abs_integral_le_integral_abs).trans ?_
    have hRI : IntegrableOn (fun ω => nw * (c1 * ‖ω‖ ^ (-(d : ℝ)) +
        B * (closedBall (0 : E) R').indicator (fun _ => (1 : ℝ)) ω)) A :=
      ((hpI.const_mul c1).add (hiI.const_mul B)).const_mul nw
    refine (setIntegral_mono_on hdiffI.abs hRI hAm hpt).trans ?_
    rw [integral_const_mul, integral_add (hpI.const_mul c1) (hiI.const_mul B), integral_const_mul,
      integral_const_mul, hrad]
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left hind hB0)) hnw0
  rw [hsplit, hgint, add_sub_cancel_right]
  refine hbound.trans ?_
  -- arithmetic
  have h1 : c1 * Vs ≤ ε / 2 := by
    have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    have hcm : c1 ≤ (2 * M' + 1) * q * η := by
      rw [hc1]
      have : 2 * M' * η + η ^ 2 ≤ (2 * M' + 1) * η := by nlinarith
      nlinarith
    have hcc : (2 * M' + 1) * q * Vs ≤ c := by rw [hc]; linarith
    calc c1 * Vs ≤ (2 * M' + 1) * q * η * Vs := mul_le_mul_of_nonneg_right hcm hVs0
      _ = ((2 * M' + 1) * q * Vs) * η := by ring
      _ ≤ c * η := mul_le_mul_of_nonneg_right hcc hη0.le
      _ ≤ c * (ε / (2 * c)) := mul_le_mul_of_nonneg_left hηc hc0.le
      _ = ε / 2 := by field_simp
  have h2 : B * Vb ≤ ε / 2 * Real.log K := by
    have h := hlogK
    rw [div_le_iff₀ hε] at h
    linarith
  have h3 : c1 * (Vs * Real.log K) + B * Vb ≤ ε * Real.log K := by
    have := mul_le_mul_of_nonneg_right h1 hlog0
    nlinarith
  calc nw * (c1 * (Vs * Real.log K) + B * Vb) ≤ nw * (ε * Real.log K) := mul_le_mul_of_nonneg_left h3 hnw0
    _ = _ := by rw [hnw]; ring

/-- `|S^{d-1}| = Vd d` for the surface measure `volume.toSphere`. -/
lemma toSphere_real_univ (d : ℕ) :
    (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere.real univ = Vd d := by
  rw [Measure.real, Measure.toSphere_apply_univ, finrank_euclideanSpace_fin, ENNReal.toReal_mul,
    ENNReal.toReal_natCast]
  rfl

/-- **Consistency with the constant-`σ` case**: for constant `σ_j ≡ c_j`, `𝒜_{jk} = c_jc_k|S^{d-1}|`; in particular
`𝒜_{jj} = A_j|S^{d-1}|` with `A_j = c_j²`, so `κ_j = |D|𝒜_{jj}/{2d(2π)^d}` is the `κ` of `gd-cor:universal`. -/
lemma gramDir_const (c : Fin q → ℝ) (j k : Fin q) :
    gramDir (fun j (_ : E) => c j) j k = c j * c k * Vd d := by
  simp only [gramDir, Matrix.of_apply, integral_const, smul_eq_mul]
  rw [toSphere_real_univ]; ring

/-- A positive definite Gram matrix gives `wᵀ𝒜w ≥ λ|w|²`. -/
lemma gramDir_quad_lower {σ : Fin q → E → ℝ} (hA : (gramDir σ).PosDef) :
    ∃ lam > 0, ∀ w : Fin q → ℝ, lam * ∑ j, w j ^ 2 ≤ w ⬝ᵥ (gramDir σ *ᵥ w) := by
  obtain ⟨m, hm, h⟩ := GaussianLean.posDef_quad_lower _ hA
  refine ⟨m, hm, fun w => ?_⟩
  have := h (WithLp.toLp 2 w)
  rw [EuclideanSpace.real_norm_sq_eq] at this
  simpa using this

/-- **`b_w(K)² ≍ |w|² log K`, uniformly in `w`** (the directional nondegeneracy behind `thm:gdlan`(a) and `lem:gdkl`
with several boundary coordinates): under the hypotheses of `logShell_dir_unif` and `𝒜 ≻ 0`, there are
`0 < c ≤ C` with `c|w|² log K ≤ ∫_{1≤|ω|≤K} s_w² ≤ C|w|² log K` for all large `K` and all `w`. -/
theorem logShell_dir_two_sided (hd : 0 < d) {s σ : Fin q → E → ℝ} (hsm : ∀ j, Measurable (s j)) {Cb M : ℝ}
    (hsb : ∀ j ω, |s j ω| ≤ Cb) (hσm : ∀ j, Measurable (σ j)) (hσb : ∀ j ω, |σ j ω| ≤ M)
    (hlim : ∀ η > 0, ∃ R : ℝ, ∀ j ω, R ≤ ‖ω‖ → |‖ω‖ ^ ((d : ℝ) / 2) * s j ω - dirN (σ j) ω| ≤ η)
    (hA : (gramDir σ).PosDef) :
    ∃ c > 0, ∃ C, ∀ᶠ K : ℝ in atTop, ∀ w : Fin q → ℝ,
      c * (∑ j, w j ^ 2) * Real.log K ≤ ∫ ω in (GaussianLean.closedAnnulus 1 K : Set E), (∑ j, w j * s j ω) ^ 2 ∧
      ∫ ω in (GaussianLean.closedAnnulus 1 K : Set E), (∑ j, w j * s j ω) ^ 2 ≤ C * (∑ j, w j ^ 2) * Real.log K := by
  obtain ⟨lam, hlam, hlow⟩ := gramDir_quad_lower hA
  -- an upper bound for the quadratic form
  set Cg : ℝ := ∑ j, ∑ k, |gramDir σ j k| with hCg
  have hup : ∀ w : Fin q → ℝ, w ⬝ᵥ (gramDir σ *ᵥ w) ≤ Cg * ∑ j, w j ^ 2 := by
    intro w
    have e1 : w ⬝ᵥ (gramDir σ *ᵥ w) = ∑ j, ∑ k, w j * (gramDir σ j k * w k) := by
      simp only [dotProduct, mulVec, Finset.mul_sum]
    have e2 : Cg * ∑ j, w j ^ 2 = ∑ j, ∑ k, |gramDir σ j k| * ∑ i, w i ^ 2 := by
      rw [hCg, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by rw [Finset.sum_mul]
    rw [e1, e2]
    refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => ?_
    have h1 : w j * (gramDir σ j k * w k) ≤ |gramDir σ j k| * (|w j| * |w k|) := by
      calc w j * (gramDir σ j k * w k) ≤ |w j * (gramDir σ j k * w k)| := le_abs_self _
        _ = |gramDir σ j k| * (|w j| * |w k|) := by rw [abs_mul, abs_mul]; ring
    have h2 : |w j| * |w k| ≤ ∑ i, w i ^ 2 := by
      have hj : w j ^ 2 ≤ ∑ i, w i ^ 2 :=
        Finset.single_le_sum (f := fun i => w i ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
      have hk : w k ^ 2 ≤ ∑ i, w i ^ 2 :=
        Finset.single_le_sum (f := fun i => w i ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ k)
      nlinarith [sq_abs (w j), sq_abs (w k), sq_nonneg (|w j| - |w k|)]
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (abs_nonneg _))
  refine ⟨lam / 2, by positivity, Cg + lam / 2, ?_⟩
  filter_upwards [logShell_dir_unif hd hsm hsb hσm hσb hlim (lam / 2) (by positivity), eventually_ge_atTop 1]
    with K hK hK1 w
  have hlog := Real.log_nonneg hK1
  have h := abs_le.1 (hK w)
  have hl := mul_le_mul_of_nonneg_right (hlow w) hlog
  have hu := mul_le_mul_of_nonneg_right (hup w) hlog
  constructor <;> nlinarith

/-- **Boundary-order envelope from the directional expansion** (the directional analogue of
`BoundaryScoreAss.envJ`): `|s(ω)| ≤ C(1+|ω|)^{-d/2}`. -/
theorem env_of_dir {g σ : E → ℝ} {Cb M : ℝ} (hgb : ∀ ω, |g ω| ≤ Cb) (hσb : ∀ ω, |σ ω| ≤ M)
    (hlim : ∃ R : ℝ, ∀ ω, R ≤ ‖ω‖ → |‖ω‖ ^ ((d : ℝ) / 2) * g ω - dirN σ ω| ≤ 1) :
    ∃ C, 0 ≤ C ∧ ∀ ω, |g ω| ≤ C * (1 + ‖ω‖) ^ (-((d : ℝ) / 2)) := by
  obtain ⟨R, hR⟩ := hlim
  set R' := max R 1
  have hR'1 : 1 ≤ R' := le_max_right _ _
  have hCb : 0 ≤ max Cb 0 := le_max_right _ _
  have hM : 0 ≤ max M 0 := le_max_right _ _
  set C := max Cb 0 * (1 + R') ^ ((d : ℝ) / 2) + (max M 0 + 1) * 2 ^ ((d : ℝ) / 2)
  have hd2 : 0 ≤ (d : ℝ) / 2 := by positivity
  refine ⟨C, by positivity, fun ω => ?_⟩
  have hp : 0 < (1 + ‖ω‖) ^ ((d : ℝ) / 2) := Real.rpow_pos_of_pos (by positivity) _
  rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv, le_div_iff₀ hp]
  by_cases hfar : R' ≤ ‖ω‖
  · have hω1 : 1 ≤ ‖ω‖ := hR'1.trans hfar
    have hω0 : 0 < ‖ω‖ := by linarith
    have h1 := hR ω ((le_max_left _ _).trans hfar)
    have h2 : ‖ω‖ ^ ((d : ℝ) / 2) * |g ω| ≤ max M 0 + 1 := by
      have := abs_le.1 h1
      have hσ := abs_le.1 ((hσb (‖ω‖⁻¹ • ω)).trans (le_max_left M 0))
      have hpos : 0 < ‖ω‖ ^ ((d : ℝ) / 2) := Real.rpow_pos_of_pos hω0 _
      rcases abs_cases (g ω) with ⟨hg, _⟩ | ⟨hg, _⟩ <;> rw [hg] <;> simp only [dirN] at this <;> nlinarith
    have h3 : (1 + ‖ω‖) ^ ((d : ℝ) / 2) ≤ 2 ^ ((d : ℝ) / 2) * ‖ω‖ ^ ((d : ℝ) / 2) := by
      rw [← Real.mul_rpow (by norm_num) hω0.le]
      exact Real.rpow_le_rpow (by positivity) (by linarith) hd2
    calc |g ω| * (1 + ‖ω‖) ^ ((d : ℝ) / 2) ≤ |g ω| * (2 ^ ((d : ℝ) / 2) * ‖ω‖ ^ ((d : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
      _ = 2 ^ ((d : ℝ) / 2) * (‖ω‖ ^ ((d : ℝ) / 2) * |g ω|) := by ring
      _ ≤ 2 ^ ((d : ℝ) / 2) * (max M 0 + 1) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ ≤ C := by
          have : 0 ≤ max Cb 0 * (1 + R') ^ ((d : ℝ) / 2) := by positivity
          linarith [mul_comm (2 ^ ((d : ℝ) / 2)) (max M 0 + 1)]
  · have h3 : (1 + ‖ω‖) ^ ((d : ℝ) / 2) ≤ (1 + R') ^ ((d : ℝ) / 2) :=
      Real.rpow_le_rpow (by positivity) (by linarith [not_le.1 hfar]) hd2
    have hg := (hgb ω).trans (le_max_left Cb 0)
    calc |g ω| * (1 + ‖ω‖) ^ ((d : ℝ) / 2) ≤ max Cb 0 * (1 + R') ^ ((d : ℝ) / 2) :=
          mul_le_mul hg h3 hp.le hCb
      _ ≤ C := le_add_of_nonneg_right (by positivity)

end Dir

end MLEJets.Part1Lower
