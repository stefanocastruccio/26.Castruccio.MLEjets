import Mathlib
import MLEJets.Bridge.CorQuadContPath_53b

/-!
# P16: polar identities for the constants of `quad-eq:DN`

Paper, `sec:quad`, display `quad-eq:DN`: `D_{N,jj} ∼ ½‖ẽ_j‖²(L/2π)^d N^{d-2γ_j}/(d-2γ_j)` and, at the boundary,
`D_{N,JJ} ∼ ½‖ẽ_J‖²(L/2π)^d log N`, with `ẽ_j = e_j/e_0` and `‖·‖` the norm of `L²(S^{d-1})`; in the proof of
`prop:quad`(b), `‖ẽ_0‖² = |S^{d-1}| = d|B₁|`. proved these equivalents with the constants written as ball
integrals (`ballConst_53b`, `e1Const_53b`, `ejConst_53b`). Here they are identified with the paper's constants.

* `integral_polar_53e`: `∫ g(x/|x|) r(|x|) dμ = (∫_{S} g dσ)(∫_0^∞ t^{d-1} r(t) dt)` for an additive Haar measure
  `μ` and its surface measure `σ = μ.toSphere` (no integrability hypothesis needed);
* `sphNormSq_53e e j = ‖ẽ_j‖² = ∫_{S^{d-1}} (e_j/e_0)² dσ`;
* **`ballConst_eq_53e`**: `ballConst_53b e γ = |B₁|`;
* **`e1Const_eq_53e`**: `e1Const_53b d L e = ‖ẽ₁‖²`;
* **`ejConst_eq_53e`**: `ejConst_53b e γ j = ‖ẽ_j‖²` (`γ_j < d/2`);
* `sphNormSq_zero_53e`: `‖ẽ_0‖² = d|B₁|` (`= Vd d`); `sphNormSq_isotropic_53e`: `‖ẽ_j‖² = A·d|B₁|` when
  `ẽ_j² ≡ A` on the sphere (the isotropic case, in which the information side `designs_paper_F5` is stated with
  `A_j · Vd d`).

No `sorry`, no new axiom.
-/

set_option autoImplicit false

open MeasureTheory Filter Real Metric Set
open scoped Topology

namespace MLEJets.PolarR53e

open GaussianLean GaussianLean.ContPathR52s MLEJets.ContPathBridgeR53b

section Polar

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] [Nontrivial E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- Integral against `volumeIoiPow n`. -/
lemma integral_volumeIoiPow_53e (n : ℕ) (r : ℝ → ℝ) :
    ∫ t : Ioi (0 : ℝ), r t ∂(Measure.volumeIoiPow n) = ∫ t in Ioi (0 : ℝ), t ^ n * r t := by
  simp only [Measure.volumeIoiPow, ENNReal.ofReal]
  rw [integral_withDensity_eq_integral_smul,
    integral_subtype_comap measurableSet_Ioi fun a => Real.toNNReal (a ^ n) • r a,
    setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_]
  · rw [NNReal.smul_def, Real.coe_toNNReal _ (pow_nonneg (le_of_lt hx) _), smul_eq_mul]
  · exact (measurable_subtypeVal.pow_const _).real_toNNReal

/-- **Polar coordinates** for a product `g(x/|x|) r(|x|)`. -/
theorem integral_polar_53e (g : E → ℝ) (r : ℝ → ℝ) :
    ∫ x, g (‖x‖⁻¹ • x) * r ‖x‖ ∂μ =
      (∫ y : sphere (0 : E) 1, g y ∂μ.toSphere) *
        ∫ t in Ioi (0 : ℝ), t ^ (Module.finrank ℝ E - 1) * r t := by
  calc ∫ x, g (‖x‖⁻¹ • x) * r ‖x‖ ∂μ
      = ∫ x : ({(0 : E)}ᶜ : Set E), g (‖x.val‖⁻¹ • x.val) * r ‖x.val‖ ∂(μ.comap (↑)) := by
        rw [integral_subtype_comap (measurableSet_singleton _).compl
          (fun x => g (‖x‖⁻¹ • x) * r ‖x‖), restrict_compl_singleton]
    _ = ∫ p, g (p.1 : E) * r (p.2 : ℝ) ∂(μ.toSphere.prod (Measure.volumeIoiPow (Module.finrank ℝ E - 1))) := by
        simpa using (μ.measurePreserving_homeomorphUnitSphereProd).integral_comp
          (Homeomorph.measurableEmbedding _) (fun p => g (p.1 : E) * r (p.2 : ℝ))
    _ = (∫ y : sphere (0 : E) 1, g y ∂μ.toSphere) *
          ∫ t : Ioi (0 : ℝ), r t ∂(Measure.volumeIoiPow (Module.finrank ℝ E - 1)) :=
        integral_prod_mul (fun y : sphere (0 : E) 1 => g y) (fun t : Ioi (0 : ℝ) => r t)
    _ = _ := by rw [integral_volumeIoiPow_53e]

end Polar

variable {d : ℕ}

/-- `‖ẽ_j‖² = ∫_{S^{d-1}} (e_j/e_0)² dσ`, the squared norm in `L²(S^{d-1})` of `ẽ_j = e_j/e_0`. -/
noncomputable def sphNormSq_53e {J : ℕ} (e : Fin (J + 1) → Freq d → ℝ) (j : Fin (J + 1)) : ℝ :=
  ∫ y : sphere (0 : Freq d) 1, (e j y / e 0 y) ^ 2 ∂(volume : Measure (Freq d)).toSphere

lemma nontrivial_freq_53e (hd : 0 < d) : Nontrivial (Freq d) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  infer_instance

lemma finrank_freq_53e : Module.finrank ℝ (Freq d) = d := finrank_euclideanSpace_fin

lemma ae_ne_zero_53e (hd : 0 < d) : ∀ᵐ u ∂(volume : Measure (Freq d)), u ≠ 0 := by
  have := nontrivial_freq_53e hd
  exact ae_iff.2 (by simp)


/-- **`B₁ = |B₁|`**: `∫_{B₁} F₀² = vol(B₁)`, as `F₀ = ẽ₀|·|^0 = 1` off the origin. -/
theorem ballConst_eq_53e {J : ℕ} {e : Fin (J + 1) → Freq d → ℝ} {γ : Fin (J + 1) → ℝ} (hd : 0 < d)
    (he0 : ∀ y ∈ sphere (0 : Freq d) 1, 0 < e 0 y) (hγ0 : γ 0 = 0) :
    ballConst_53b e γ = (volume : Measure (Freq d)).real (closedBall 0 1) := by
  unfold ballConst_53b
  rw [setIntegral_congr_ae measurableSet_closedBall ((ae_ne_zero_53e hd).mono fun u hu _ => ?_),
    setIntegral_const, smul_eq_mul, mul_one]
  have hs : ‖u‖⁻¹ • u ∈ sphere (0 : Freq d) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hu)]
  have hp := (he0 _ hs).ne'
  simp only [profC_52s, hγ0, neg_zero, rpow_zero, mul_one, div_self hp]

/-- The ball integral as a full-space polar integral. -/
lemma setIntegral_closedBall_polar_53e (hd : 0 < d) (g : Freq d → ℝ) (r : ℝ → ℝ) :
    ∫ u in closedBall (0 : Freq d) 1, g (‖u‖⁻¹ • u) * r ‖u‖ =
      (∫ y : sphere (0 : Freq d) 1, g y ∂(volume : Measure (Freq d)).toSphere) *
        ∫ t in Ioi (0 : ℝ), t ^ (d - 1) * (Iic (1 : ℝ)).indicator r t := by
  have := nontrivial_freq_53e hd
  have hp := integral_polar_53e (volume : Measure (Freq d)) g (fun t => (Iic (1 : ℝ)).indicator r t)
  rw [finrank_freq_53e] at hp
  rw [← integral_indicator measurableSet_closedBall, ← hp]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  by_cases hu : ‖u‖ ≤ 1
  · have h1 : u ∈ closedBall (0 : Freq d) 1 := mem_closedBall_zero_iff.2 hu
    have h2 : ‖u‖ ∈ Iic (1 : ℝ) := hu
    simp only [indicator_of_mem h1, indicator_of_mem h2]
  · have h1 : u ∉ closedBall (0 : Freq d) 1 := fun h => hu (mem_closedBall_zero_iff.1 h)
    have h2 : ‖u‖ ∉ Iic (1 : ℝ) := hu
    simp only [indicator_of_notMem h1, indicator_of_notMem h2, mul_zero]

/-- The radial integral of the boundary constant: `∫_{1/2}^1 t^{d-1} t^{-d} dt = log 2`. -/
lemma radial_boundary_53e (hd : 0 < d) :
    ∫ t in Ioi (0 : ℝ), t ^ (d - 1) * (Iic (1 : ℝ)).indicator
      (fun t => t ^ (-(d : ℝ)) * (if 1 / 2 < t then 1 else 0)) t = Real.log 2 := by
  have hpt : ∀ t ∈ Ioi (0 : ℝ), t ^ (d - 1) * (Iic (1 : ℝ)).indicator
      (fun t => t ^ (-(d : ℝ)) * (if 1 / 2 < t then 1 else 0)) t = (Ioc (1 / 2 : ℝ) 1).indicator (fun t => t⁻¹) t := by
    intro t ht
    have ht0 : 0 < t := ht
    have hpow : (t ^ (d - 1) : ℝ) * t ^ (-(d : ℝ)) = t⁻¹ := by
      rw [← rpow_natCast, ← rpow_add ht0, Nat.cast_sub (Nat.one_le_iff_ne_zero.2 hd.ne'), Nat.cast_one,
        show ((d : ℝ) - 1 + -(d : ℝ)) = -1 by ring, rpow_neg_one]
    by_cases h1 : t ≤ 1
    · by_cases h2 : 1 / 2 < t
      · rw [indicator_of_mem (show t ∈ Iic (1 : ℝ) from h1), indicator_of_mem (show t ∈ Ioc (1 / 2 : ℝ) 1 from ⟨h2, h1⟩)]
        simp only [h2, ↓reduceIte, mul_one, hpow]
      · rw [indicator_of_mem (show t ∈ Iic (1 : ℝ) from h1),
          indicator_of_notMem (show t ∉ Ioc (1 / 2 : ℝ) 1 from fun h => h2 h.1)]
        simp only [h2, ↓reduceIte, mul_zero]
    · rw [indicator_of_notMem (show t ∉ Iic (1 : ℝ) from h1),
        indicator_of_notMem (show t ∉ Ioc (1 / 2 : ℝ) 1 from fun h => h1 h.2), mul_zero]
  rw [setIntegral_congr_fun measurableSet_Ioi hpt, setIntegral_indicator measurableSet_Ioc,
    show Ioi (0 : ℝ) ∩ Ioc (1 / 2) 1 = Ioc (1 / 2) 1 from
      inter_eq_right.2 fun t ht => (show (0 : ℝ) < t by linarith [ht.1]),
    ← intervalIntegral.integral_of_le (by norm_num), integral_inv_of_pos (by norm_num) (by norm_num)]
  norm_num

/-- **`e₁ = ‖ẽ₁‖²`** (P16, boundary coordinate). -/
theorem e1Const_eq_53e {e : Fin 2 → Freq d → ℝ} {L : ℝ} (hd : 0 < d) (hL : 0 < L) :
    e1Const_53b d L e = sphNormSq_53e e 1 := by
  have hX : (0 : ℝ) < (L / (2 * π)) ^ d := by positivity
  have hI : ∫ u in closedBall (0 : Freq d) 1,
      ‖u‖ ^ (-(d : ℝ)) * ((if 1 / 2 < ‖u‖ then 1 else 0) * (e 1 (‖u‖⁻¹ • u) / e 0 (‖u‖⁻¹ • u)) ^ 2) =
      sphNormSq_53e e 1 * Real.log 2 := by
    have := setIntegral_closedBall_polar_53e hd (fun y => (e 1 y / e 0 y) ^ 2)
      (fun t => t ^ (-(d : ℝ)) * (if 1 / 2 < t then 1 else 0))
    rw [radial_boundary_53e hd] at this
    rw [sphNormSq_53e, ← this]
    exact setIntegral_congr_fun measurableSet_closedBall fun u _ => by ring
  unfold e1Const_53b bdConst_53b
  rw [hI, rpow_natCast]
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  field_simp

/-- The radial integral of an interior constant: `∫_0^1 t^{d-1} t^{-2γ} dt = 1/(d-2γ)`. -/
lemma radial_interior_53e (hd : 0 < d) {γ : ℝ} (hγ : γ < d / 2) :
    ∫ t in Ioi (0 : ℝ), t ^ (d - 1) * (Iic (1 : ℝ)).indicator (fun t => t ^ (-(2 * γ))) t =
      1 / ((d : ℝ) - 2 * γ) := by
  have hx : 0 < (d : ℝ) - 2 * γ := by linarith
  have hpt : ∀ t ∈ Ioi (0 : ℝ), t ^ (d - 1) * (Iic (1 : ℝ)).indicator (fun t => t ^ (-(2 * γ))) t =
      (Ioc (0 : ℝ) 1).indicator (fun t => t ^ ((d : ℝ) - 1 - 2 * γ)) t := by
    intro t ht
    have ht0 : 0 < t := ht
    by_cases h1 : t ≤ 1
    · rw [indicator_of_mem (show t ∈ Iic (1 : ℝ) from h1), indicator_of_mem (show t ∈ Ioc (0 : ℝ) 1 from ⟨ht0, h1⟩),
        ← rpow_natCast, ← rpow_add ht0, Nat.cast_sub (Nat.one_le_iff_ne_zero.2 hd.ne'), Nat.cast_one]
      ring_nf
    · rw [indicator_of_notMem (show t ∉ Iic (1 : ℝ) from h1),
        indicator_of_notMem (show t ∉ Ioc (0 : ℝ) 1 from fun h => h1 h.2), mul_zero]
  rw [setIntegral_congr_fun measurableSet_Ioi hpt, setIntegral_indicator measurableSet_Ioc,
    show Ioi (0 : ℝ) ∩ Ioc 0 1 = Ioc 0 1 from inter_eq_right.2 fun t ht => ht.1,
    ← intervalIntegral.integral_of_le zero_le_one, integral_rpow (Or.inl (by linarith))]
  rw [show (d : ℝ) - 1 - 2 * γ + 1 = (d : ℝ) - 2 * γ by ring, one_rpow, zero_rpow hx.ne', sub_zero]

/-- **`e_j = ‖ẽ_j‖²`** (P16, interior coordinate `γ_j < d/2`). -/
theorem ejConst_eq_53e {J : ℕ} {e : Fin (J + 1) → Freq d → ℝ} {γ : Fin (J + 1) → ℝ} (hd : 0 < d)
    (j : Fin (J + 1)) (hγ : γ j < d / 2) :
    ejConst_53b e γ j = sphNormSq_53e e j := by
  have hx : 0 < (d : ℝ) - 2 * γ j := by linarith
  have hI : ∫ u in closedBall (0 : Freq d) 1, profC_52s e γ j u * profC_52s e γ j u =
      sphNormSq_53e e j * (1 / ((d : ℝ) - 2 * γ j)) := by
    have := setIntegral_closedBall_polar_53e hd (fun y => (e j y / e 0 y) ^ 2) (fun t => t ^ (-(2 * γ j)))
    rw [radial_interior_53e hd hγ] at this
    rw [sphNormSq_53e, ← this]
    refine setIntegral_congr_ae measurableSet_closedBall ((ae_ne_zero_53e hd).mono fun u hu _ => ?_)
    have hn : 0 < ‖u‖ := norm_pos_iff.2 hu
    simp only [profC_52s]
    rw [show -(2 * γ j) = -γ j + -γ j by ring, rpow_add hn]
    ring
  unfold ejConst_53b
  rw [hI]
  field_simp

/-- `‖ẽ_j‖² = A·d|B₁|` when `ẽ_j² ≡ A` on the sphere (isotropic direction function). -/
theorem sphNormSq_isotropic_53e {J : ℕ} {e : Fin (J + 1) → Freq d → ℝ} (j : Fin (J + 1)) {A : ℝ}
    (hA : ∀ y ∈ sphere (0 : Freq d) 1, (e j y / e 0 y) ^ 2 = A) :
    sphNormSq_53e e j = A * (d * (volume : Measure (Freq d)).real (ball 0 1)) := by
  unfold sphNormSq_53e
  have hc : ∫ y : sphere (0 : Freq d) 1, (e j y / e 0 y) ^ 2 ∂(volume : Measure (Freq d)).toSphere =
      ∫ _y : sphere (0 : Freq d) 1, A ∂(volume : Measure (Freq d)).toSphere :=
    integral_congr_ae (Eventually.of_forall fun y => hA y.1 y.2)
  rw [hc, integral_const, smul_eq_mul,
    Measure.toSphere_real_apply_univ, finrank_freq_53e]
  ring

/-- `‖ẽ_0‖² = |S^{d-1}| = d|B₁|`. -/
theorem sphNormSq_zero_53e {J : ℕ} {e : Fin (J + 1) → Freq d → ℝ}
    (he0 : ∀ y ∈ sphere (0 : Freq d) 1, 0 < e 0 y) :
    sphNormSq_53e e 0 = d * (volume : Measure (Freq d)).real (ball 0 1) := by
  rw [sphNormSq_isotropic_53e 0 (A := 1) fun y hy => by rw [div_self (he0 y hy).ne', one_pow], one_mul]

/-- `|B₁|` for the closed ball equals `|B₁|` for the open ball. -/
lemma volReal_closedBall_eq_ball_53e (hd : 0 < d) :
    (volume : Measure (Freq d)).real (closedBall 0 1) = (volume : Measure (Freq d)).real (ball 0 1) := by
  have := nontrivial_freq_53e hd
  rw [measureReal_def, measureReal_def, Measure.addHaar_closedBall_eq_addHaar_ball]

end MLEJets.PolarR53e
