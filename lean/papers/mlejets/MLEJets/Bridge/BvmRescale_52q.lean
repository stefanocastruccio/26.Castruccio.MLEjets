import MLEJets.Bridge.BvmProper_52h
import AsymptoticStats.Profile

/-!
# Bernstein–von Mises under a diagonal change of the local scale, and recentring

Generic tools to restate a Bernstein–von Mises conclusion (`BvMLik'`) obtained on one local scale (`v = Δ⋆⁻¹(ϑ − ϑ₀)`)
on another scale (`v' = Δ⁻¹(ϑ − ϑ₀) = ρ ⊙ v`, `ρ = Δ⋆/Δ → 1`), centred at another score and information:

* `dscale_52q ρ v = ρ ⊙ v`; `integral_comp_dscale_52q`, `integrable_comp_dscale_52q` (linear change of variables,
  `Real.map_linearMap_volume_pi_eq_smul_volume_pi`);
* `densDist_comp_dscale_52q` (the total-variation distance is invariant), `postMean_comp_dscale_52q`,
  `gaussKernel_comp_dscale_52q`;
* `rescale_inv_mulVec_52q`: `ρ ⊙ (DΓD)⁻¹(Dz) = Γ⁻¹z`, `D = diag ρ`;
* `bvmPrior_comp_dscale_52q`: admissible priors on the new scale give admissible priors on the old one;
* `convP_densDist_gauss_52q`: `‖N(Γ₁⁻¹z₁,Γ₁⁻¹) − N(Γ₂⁻¹z₂,Γ₂⁻¹)‖_TV → 0` in probability when `Γ₁ − Γ₂ → 0`,
  `z₁ − z₂ = o_P(1)`, `z₁ = O_P(1)`, eigenvalues in `[c,C]` (from `AsymptoticStats.bvm_tv`, with the quadratic
  log-likelihood `quadCrit Γ₁ z₁` and a flat prior);
* `bvmLik'_comp_embedding_add_52q`: `BvMLik'` along a measurable embedding of the nuisance, for a log-likelihood
  changed by a term free of `(u, η)` (another reference point);
* **`bvmLik'_rescale_52q`**: `BvMLik'` on the scale `v` centred at `Γ⁻¹Z` gives `BvMLik'` on the scale `ρ ⊙ v` centred
  at `Γ'⁻¹Z'`, when `ρ → 1`, `ρ⁻¹Γρ⁻¹ − Γ' → 0`, `ρ⁻¹ ⊙ Z − Z' = o_P(1)`, `Z = O_P(1)`.

No `sorry`, no `axiom`.
-/

set_option autoImplicit false

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Set Matrix GaussianLean.Skeleton.LK AsymptoticStats

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

variable {k : ℕ}

/-- Coordinatewise rescaling `ρ ⊙ v`. -/
def dscale_52q (ρ v : Fin k → ℝ) : Fin k → ℝ := fun a => ρ a * v a

lemma continuous_dscale_52q (ρ : Fin k → ℝ) : Continuous (dscale_52q ρ) :=
  continuous_pi fun a => continuous_const.mul (continuous_apply a)

lemma dscale_inv_dscale_52q (ρ : Fin k → ℝ) (hρ : ∀ a, ρ a ≠ 0) (v : Fin k → ℝ) :
    dscale_52q (fun a => (ρ a)⁻¹) (dscale_52q ρ v) = v := by
  funext a; simp only [dscale_52q]; rw [← mul_assoc, inv_mul_cancel₀ (hρ a), one_mul]

lemma dscale_dscale_inv_52q (ρ : Fin k → ℝ) (hρ : ∀ a, ρ a ≠ 0) (v : Fin k → ℝ) :
    dscale_52q ρ (dscale_52q (fun a => (ρ a)⁻¹) v) = v := by
  funext a; simp only [dscale_52q]; rw [← mul_assoc, mul_inv_cancel₀ (hρ a), one_mul]

/-- `v ↦ ρ ⊙ v` as a measurable equivalence. -/
def dscaleEquiv_52q (ρ : Fin k → ℝ) (hρ : ∀ a, ρ a ≠ 0) : (Fin k → ℝ) ≃ᵐ (Fin k → ℝ) where
  toFun := dscale_52q ρ
  invFun := dscale_52q (fun a => (ρ a)⁻¹)
  left_inv v := dscale_inv_dscale_52q ρ hρ v
  right_inv v := dscale_dscale_inv_52q ρ hρ v
  measurable_toFun := (continuous_dscale_52q ρ).measurable
  measurable_invFun := (continuous_dscale_52q _).measurable

/-- Lebesgue measure under `v ↦ ρ ⊙ v`. -/
lemma map_dscale_volume_52q (ρ : Fin k → ℝ) (hρ : ∀ a, ρ a ≠ 0) :
    Measure.map (dscale_52q ρ) volume = ENNReal.ofReal |(∏ a, ρ a)⁻¹| • (volume : Measure (Fin k → ℝ)) := by
  have hf : LinearMap.det (Matrix.diagonal ρ).mulVecLin ≠ 0 := by
    rw [Matrix.det_mulVecLin, Matrix.det_diagonal]; exact Finset.prod_ne_zero_iff.2 fun a _ => hρ a
  have h := Real.map_linearMap_volume_pi_eq_smul_volume_pi hf
  have e : (⇑(Matrix.diagonal ρ).mulVecLin) = dscale_52q ρ := by
    funext v a; simp [Matrix.mulVecLin_apply, Matrix.mulVec_diagonal, dscale_52q]
  rw [e, Matrix.det_mulVecLin, Matrix.det_diagonal] at h
  exact h

/-- **Change of variables** `∫ g(ρ ⊙ v) dv = |∏ρ|⁻¹ ∫ g`. -/
lemma integral_comp_dscale_52q (ρ : Fin k → ℝ) (hρ : ∀ a, ρ a ≠ 0) (g : (Fin k → ℝ) → ℝ) :
    ∫ v, g (dscale_52q ρ v) = |(∏ a, ρ a)⁻¹| * ∫ u, g u := by
  have h := integral_map_equiv (dscaleEquiv_52q ρ hρ) g (μ := volume)
  have e : (⇑(dscaleEquiv_52q ρ hρ)) = dscale_52q ρ := rfl
  rw [e, map_dscale_volume_52q ρ hρ, integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _),
    smul_eq_mul] at h
  exact h.symm

lemma integrable_comp_dscale_52q (ρ : Fin k → ℝ) (hρ : ∀ a, ρ a ≠ 0) {g : (Fin k → ℝ) → ℝ}
    (hg : Integrable g) : Integrable (fun v => g (dscale_52q ρ v)) := by
  have h := (integrable_map_equiv (dscaleEquiv_52q ρ hρ) g (μ := volume)).1
  have e : (⇑(dscaleEquiv_52q ρ hρ)) = dscale_52q ρ := rfl
  rw [e, map_dscale_volume_52q ρ hρ] at h
  exact h (hg.smul_measure ENNReal.ofReal_ne_top)

lemma jac_pos_52q (ρ : Fin k → ℝ) (hρ : ∀ a, ρ a ≠ 0) : 0 < |(∏ a, ρ a)⁻¹| :=
  abs_pos.2 (inv_ne_zero (Finset.prod_ne_zero_iff.2 fun a _ => hρ a))

/-- **The total-variation distance is invariant under `v ↦ ρ ⊙ v`**. -/
lemma densDist_comp_dscale_52q (ρ : Fin k → ℝ) (hρ : ∀ a, ρ a ≠ 0) (f g : (Fin k → ℝ) → ℝ) :
    densDist (fun v => f (dscale_52q ρ v)) (fun v => g (dscale_52q ρ v)) = densDist f g := by
  unfold densDist
  have hJ := jac_pos_52q ρ hρ
  set J := |(∏ a, ρ a)⁻¹|
  rw [integral_comp_dscale_52q ρ hρ f, integral_comp_dscale_52q ρ hρ g]
  have h3 := integral_comp_dscale_52q ρ hρ (fun u => |f u / (J * ∫ v, f v) - g u / (J * ∫ v, g v)|)
  rw [h3]
  have e : ∀ u, |f u / (J * ∫ v, f v) - g u / (J * ∫ v, g v)| =
      J⁻¹ * |f u / (∫ v, f v) - g u / ∫ v, g v| := by
    intro u
    rw [mul_comm J, mul_comm J, div_mul_eq_div_div, div_mul_eq_div_div, ← sub_div, abs_div, abs_of_pos hJ,
      div_eq_inv_mul]
  simp_rw [e]
  rw [integral_const_mul, ← mul_assoc, mul_inv_cancel₀ hJ.ne', one_mul]

/-- **The posterior mean under `v ↦ ρ ⊙ v`**: `mean_{f(ρ⊙·)}(vᵢ) = ρᵢ⁻¹ mean_f(uᵢ)`. -/
lemma postMean_comp_dscale_52q (ρ : Fin k → ℝ) (hρ : ∀ a, ρ a ≠ 0) (f : (Fin k → ℝ) → ℝ) (i : Fin k) :
    postMean (fun v => f (dscale_52q ρ v)) i = (ρ i)⁻¹ * postMean f i := by
  unfold postMean
  have hJ := jac_pos_52q ρ hρ
  have h1 := integral_comp_dscale_52q ρ hρ (fun u => (ρ i)⁻¹ * (u i * f u))
  have h2 := integral_comp_dscale_52q ρ hρ f
  have e : ∀ v, (ρ i)⁻¹ * (dscale_52q ρ v i * f (dscale_52q ρ v)) = v i * f (dscale_52q ρ v) := by
    intro v; simp only [dscale_52q]; rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (hρ i), one_mul]
  simp only [e] at h1
  rw [h1, h2, integral_const_mul, mul_div_mul_left _ _ hJ.ne', mul_div_assoc]

/-- **The Gaussian kernel under `v ↦ ρ ⊙ v`**: `exp Q_{Γ,z}(ρ ⊙ v) = exp Q_{ρΓρ, ρ⊙z}(v)`. -/
lemma gaussKernel_comp_dscale_52q (ρ : Fin k → ℝ) (Γ : Matrix (Fin k) (Fin k) ℝ) (z v : Fin k → ℝ) :
    gaussKernel Γ z (dscale_52q ρ v) =
      gaussKernel (Matrix.of fun a b => ρ a * ρ b * Γ a b) (dscale_52q ρ z) v := by
  unfold gaussKernel quadCrit
  congr 1
  simp only [dotProduct, mulVec, dscale_52q, of_apply, Finset.mul_sum]
  exact congrArg₂ (· - ·) (Finset.sum_congr rfl fun a _ => by ring)
    (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring)

/-- Generic algebra: `(DΓD)⁻¹(Dz) = D⁻¹Γ⁻¹z` for a positive diagonal `D`, i.e. `ρ ⊙ (DΓD)⁻¹(Dz) = Γ⁻¹z`. -/
lemma rescale_inv_mulVec_52q {k : ℕ} (ρ : Fin k → ℝ) (hρ : ∀ a, ρ a ≠ 0) (Γ : Matrix (Fin k) (Fin k) ℝ)
    (z : Fin k → ℝ) :
    (fun a => ρ a * ((Matrix.of fun a b => ρ a * ρ b * Γ a b)⁻¹ *ᵥ (fun a => ρ a * z a)) a) = Γ⁻¹ *ᵥ z := by
  set D : Matrix (Fin k) (Fin k) ℝ := Matrix.diagonal ρ
  have hD : IsUnit D.det := by
    rw [Matrix.det_diagonal]; exact (Finset.prod_ne_zero_iff.2 fun a _ => hρ a).isUnit
  have hM : (Matrix.of fun a b => ρ a * ρ b * Γ a b) = D * Γ * D := by
    ext a b
    simp [D, Matrix.diagonal_mul, Matrix.mul_diagonal]
    ring
  have hz : (fun a => ρ a * z a) = D *ᵥ z := by
    funext a; simp [D, Matrix.mulVec_diagonal]
  have hl : (fun a => ρ a * ((D * Γ * D)⁻¹ *ᵥ (D *ᵥ z)) a) = D *ᵥ ((D * Γ * D)⁻¹ *ᵥ (D *ᵥ z)) := by
    funext a; simp [D, Matrix.mulVec_diagonal]
  rw [hM, hz, hl, Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  congr 1
  rw [← Matrix.mul_assoc D D⁻¹, Matrix.mul_nonsing_inv _ hD, Matrix.one_mul, Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ hD, Matrix.mul_one]

/-- `|u ⬝ᵥ w| ≤ k ‖u‖ ‖w‖` (sup norms). -/
lemma abs_dotProduct_le_52q (u w : Fin k → ℝ) : |u ⬝ᵥ w| ≤ k * (‖u‖ * ‖w‖) := by
  unfold dotProduct
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ i, |u i * w i| ≤ ∑ _i : Fin k, ‖u‖ * ‖w‖ := Finset.sum_le_sum fun i _ => by
        rw [abs_mul]
        exact mul_le_mul (by simpa using norm_le_pi_norm u i) (by simpa using norm_le_pi_norm w i)
          (abs_nonneg _) (norm_nonneg _)
    _ = k * (‖u‖ * ‖w‖) := by simp

lemma dotProduct_self_nonneg_52q (x : Fin k → ℝ) : 0 ≤ x ⬝ᵥ x := by
  simpa using (sq_nonneg ‖x‖).trans (sq_norm_le_dotProduct_self x)

/-- The maximum of the quadratic criterion is at most `|C| k K²/2` when `‖Γ⁻¹z‖ ≤ K`. -/
lemma quadCrit_center_le_52q {Γ : Matrix (Fin k) (Fin k) ℝ} {c C K : ℝ} (hc : 0 < c)
    (hcoer : ∀ x, c * (x ⬝ᵥ x) ≤ x ⬝ᵥ Γ *ᵥ x) (hC : ∀ x, x ⬝ᵥ Γ *ᵥ x ≤ C * (x ⬝ᵥ x)) {z : Fin k → ℝ}
    (hK : ‖Γ⁻¹ *ᵥ z‖ ≤ K) : quadCrit Γ z (Γ⁻¹ *ᵥ z) ≤ |C| * k * K ^ 2 / 2 := by
  have hu := isUnit_det_of_coercive hc hcoer
  have hz : z = Γ *ᵥ (Γ⁻¹ *ᵥ z) := by rw [mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec]
  set m := Γ⁻¹ *ᵥ z with hm
  unfold quadCrit
  rw [hz]
  have h1 := hC m
  have h2 : m ⬝ᵥ m ≤ k * ‖m‖ ^ 2 := dotProduct_self_le_card_mul_sq_norm m
  have h3 : ‖m‖ ^ 2 ≤ K ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hK 2
  have hmm := dotProduct_self_nonneg_52q m
  have h4 : C * (m ⬝ᵥ m) ≤ |C| * (k * K ^ 2) := by
    calc C * (m ⬝ᵥ m) ≤ |C| * (m ⬝ᵥ m) := mul_le_mul_of_nonneg_right (le_abs_self C) hmm
      _ ≤ |C| * (k * K ^ 2) := mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left h3
          (Nat.cast_nonneg k))) (abs_nonneg C)
  have h5 : m ⬝ᵥ (Γ *ᵥ m) = m ⬝ᵥ Γ *ᵥ m := rfl
  rw [h5]
  nlinarith

/-- **Admissible priors on the scale `ρ ⊙ v` give admissible priors on the scale `v`** (`ρ → 1`). -/
lemma bvmPrior_comp_dscale_52q {N : Type*} [MeasurableSpace N] {U : ℕ → Set (Fin k → ℝ)} {H₁ : Set N}
    (ρ : ℕ → Fin k → ℝ) (hρ : ∀ n a, 0 < ρ n a) (hρ1 : ∀ a, Tendsto (fun n => ρ n a) atTop (𝓝 1))
    {p' : ℕ → (Fin k → ℝ) → ℝ} {πH : Measure N}
    (hp : BvMPrior (fun n => {v | dscale_52q (fun a => (ρ n a)⁻¹) v ∈ U n}) H₁ p' πH) :
    BvMPrior U H₁ (fun n u => p' n (dscale_52q (ρ n) u)) πH := by
  obtain ⟨⟨p₀, B, ⟨hp₀, hloc⟩, hB⟩, hU, hint, hprob, hπ⟩ := hp
  have hev : ∀ᶠ n in atTop, ∀ a, ρ n a ≤ 2 :=
    eventually_all.2 fun a => (hρ1 a).eventually (ge_mem_nhds (by norm_num))
  refine ⟨⟨p₀, B, ⟨hp₀, fun T δ hδ => ?_⟩, fun n u => hB n _⟩, fun n u hu => hU n _ ?_,
    fun n => integrable_comp_dscale_52q (ρ n) (fun a => (hρ n a).ne') (hint n), hprob, hπ⟩
  · filter_upwards [hloc (2 * T) δ hδ, hev] with n hn hn2 u hu
    refine hn _ ?_
    have hT : 0 ≤ T := (norm_nonneg u).trans hu
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun a => ?_
    rw [dscale_52q, Real.norm_eq_abs, abs_mul, abs_of_pos (hρ n a)]
    have : |u a| ≤ T := by simpa [Real.norm_eq_abs] using (norm_le_pi_norm u a).trans hu
    nlinarith [hn2 a, abs_nonneg (u a), (hρ n a).le]
  · show dscale_52q (fun a => (ρ n a)⁻¹) (dscale_52q (ρ n) u) ∉ U n
    rw [dscale_inv_dscale_52q (ρ n) (fun a => (hρ n a).ne')]
    exact hu

/-- **Total variation between two Gaussians with close parameters** (in probability): eigenvalues of `Γ₁ₙ`, `Γ₂ₙ`
eventually in `[c,C]`, `Γ₁ₙ − Γ₂ₙ → 0`, `z₁ − z₂ = o_P(1)`, `z₁ = O_P(1)` give
`‖N(Γ₁⁻¹z₁,Γ₁⁻¹) − N(Γ₂⁻¹z₂,Γ₂⁻¹)‖_TV → 0` in probability. Proof: `AsymptoticStats.bvm_tv` for the quadratic
log-likelihood `quadCrit Γ₁ z₁` with a flat prior. -/
theorem convP_densDist_gauss_52q {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    {Γ1 Γ2 : ℕ → Matrix (Fin k) (Fin k) ℝ} {z1 z2 : ∀ n, Ω n → Fin k → ℝ} {c C : ℝ} (hc : 0 < c)
    (h1 : ∀ᶠ n in atTop, (Γ1 n).IsSymm ∧ ∀ x, c * (x ⬝ᵥ x) ≤ x ⬝ᵥ Γ1 n *ᵥ x ∧ x ⬝ᵥ Γ1 n *ᵥ x ≤ C * (x ⬝ᵥ x))
    (h2 : ∀ᶠ n in atTop, (Γ2 n).IsSymm ∧ ∀ x, c * (x ⬝ᵥ x) ≤ x ⬝ᵥ Γ2 n *ᵥ x ∧ x ⬝ᵥ Γ2 n *ᵥ x ≤ C * (x ⬝ᵥ x))
    (hΓ : ∀ a b, Tendsto (fun n => Γ1 n a b - Γ2 n a b) atTop (𝓝 0))
    (hz : AsymptoticStats.ConvP P (fun n ω => ‖z1 n ω - z2 n ω‖)) (hz1 : AsymptoticStats.BddP P (fun n ω => ‖z1 n ω‖)) :
    AsymptoticStats.ConvP P (fun n ω => densDist (gaussKernel (Γ1 n) (z1 n ω)) (gaussKernel (Γ2 n) (z2 n ω))) := by
  classical
  set c' := min c 1 with hc'_def
  set C' := max C 1 with hC'_def
  have hc' : 0 < c' := lt_min hc one_pos
  let G : ℕ → Prop := fun n =>
    (Γ1 n).IsSymm ∧ ∀ x, c * (x ⬝ᵥ x) ≤ x ⬝ᵥ Γ1 n *ᵥ x ∧ x ⬝ᵥ Γ1 n *ᵥ x ≤ C * (x ⬝ᵥ x)
  let Γ1' : ℕ → Matrix (Fin k) (Fin k) ℝ := fun n => if G n then Γ1 n else 1
  have hgood : ∀ n, (Γ1' n).IsSymm ∧
      ∀ x, c' * (x ⬝ᵥ x) ≤ x ⬝ᵥ Γ1' n *ᵥ x ∧ x ⬝ᵥ Γ1' n *ᵥ x ≤ C' * (x ⬝ᵥ x) := by
    intro n
    by_cases hG : G n
    · simp only [Γ1', ite_eq_left hG]
      exact ⟨hG.1, fun x => ⟨le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _)
        (dotProduct_self_nonneg_52q x)) (hG.2 x).1,
        le_trans (hG.2 x).2 (mul_le_mul_of_nonneg_right (le_max_left _ _) (dotProduct_self_nonneg_52q x))⟩⟩
    · simp only [Γ1', ite_eq_right hG, one_mulVec]
      refine ⟨isSymm_one, fun x => ⟨?_, ?_⟩⟩
      · nlinarith [min_le_right c 1, dotProduct_self_nonneg_52q x]
      · nlinarith [le_max_right C 1, dotProduct_self_nonneg_52q x]
  have hev : ∀ᶠ n in atTop, Γ1' n = Γ1 n := h1.mono fun n hn => ite_eq_left hn
  have hΓ' : ∀ a b, Tendsto (fun n => Γ1' n a b - Γ2 n a b) atTop (𝓝 0) := fun a b =>
    (hΓ a b).congr' (hev.mono fun n hn =>
      (congrArg (fun M : Matrix (Fin k) (Fin k) ℝ => M a b - Γ2 n a b) hn).symm)
  have hz2 : AsymptoticStats.BddP P (fun n ω => ‖z2 n ω‖) := by
    refine (ConvP.add_bddP hz hz1).of_abs_le fun n ω => ?_
    rw [abs_norm]
    refine le_trans ?_ (le_abs_self _)
    calc ‖z2 n ω‖ = ‖-(z1 n ω - z2 n ω) + z1 n ω‖ := by congr 1; abel
      _ ≤ ‖-(z1 n ω - z2 n ω)‖ + ‖z1 n ω‖ := norm_add_le _ _
      _ = ‖z1 n ω - z2 n ω‖ + ‖z1 n ω‖ := by rw [norm_neg]
  -- (i) the quadratic log-likelihoods are uniformly close on balls
  have hA : UnifQuadApprox P (fun n u ω => quadCrit (Γ1' n) (z1 n ω) u) z2 Γ2 := by
    intro T ε hε
    set s : ℕ → ℝ := fun n => ∑ i, ∑ j, |Γ1' n i j - Γ2 n i j| with hs
    have hs0 : Tendsto s atTop (𝓝 0) := by
      have : Tendsto s atTop (𝓝 (∑ i : Fin k, ∑ j : Fin k, |(0 : ℝ)|)) :=
        tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => (hΓ' i j).abs
      simpa using this
    set T' := |T|
    have hev2 : ∀ᶠ n in atTop, s n * (k * T' ^ 2) < ε := by
      have := hs0.mul_const ((k : ℝ) * T' ^ 2)
      rw [zero_mul] at this
      exact this.eventually (gt_mem_nhds hε)
    set δ := ε / 2 / (k * T' + 1) with hδ_def
    have hkT : 0 ≤ (k : ℝ) * T' := by positivity
    have hδ : 0 < δ := by positivity
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hz δ hδ)
      (Eventually.of_forall fun _ => bot_le) ?_
    filter_upwards [hev2] with n hn
    refine measure_mono fun ω hω => ?_
    simp only [mem_ofPred_eq] at hω ⊢
    obtain ⟨u, hu, hle⟩ := hω
    by_contra hcon
    push Not at hcon
    rw [abs_norm] at hcon
    have hu' : ‖u‖ ≤ T' := hu.trans (le_abs_self T)
    have e : quadCrit (Γ1' n) (z1 n ω) u - quadCrit (Γ2 n) (z2 n ω) u =
        u ⬝ᵥ (z1 n ω - z2 n ω) - 1 / 2 * (u ⬝ᵥ (Γ1' n - Γ2 n) *ᵥ u) := by
      unfold quadCrit; rw [dotProduct_sub, sub_mulVec, dotProduct_sub]; ring
    rw [e] at hle
    have b1 := abs_dotProduct_le_52q u (z1 n ω - z2 n ω)
    have b2 := abs_dotProduct_mulVec_le_sum (Γ1' n - Γ2 n) u
    have b3 := dotProduct_self_le_card_mul_sq_norm u
    simp only [Matrix.sub_apply] at b2
    have hsn : 0 ≤ s n := by positivity
    have hu2 : ‖u‖ ^ 2 ≤ T' ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hu' 2
    have c1 : |u ⬝ᵥ (z1 n ω - z2 n ω)| ≤ k * T' * δ := by
      refine b1.trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul hu' hcon.le (norm_nonneg _) (abs_nonneg T))
        (Nat.cast_nonneg k)
    have c2 : |u ⬝ᵥ (Γ1' n - Γ2 n) *ᵥ u| ≤ s n * (k * T' ^ 2) := by
      refine b2.trans (mul_le_mul_of_nonneg_left (b3.trans ?_) hsn)
      exact mul_le_mul_of_nonneg_left hu2 (Nat.cast_nonneg k)
    have c3 : (k : ℝ) * T' * δ < ε / 2 := by
      rw [hδ_def, mul_div_assoc']
      rw [div_lt_iff₀ (by positivity)]
      nlinarith
    have c4 := abs_sub (u ⬝ᵥ (z1 n ω - z2 n ω)) (1 / 2 * (u ⬝ᵥ (Γ1' n - Γ2 n) *ᵥ u))
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at c4
    linarith
  -- (ii) tails
  have htail : PostTail P (fun n u ω => Real.exp (quadCrit (Γ1' n) (z1 n ω) u) * (fun _ _ => (1 : ℝ)) n u) := by
    intro ε hε η hη
    obtain ⟨M, hM⟩ := hz1 η hη
    set K := (k : ℝ) / c' * max M 0 with hK_def
    have hK0 : 0 ≤ K := by positivity
    set A := Real.exp (|C'| * k * K ^ 2 / 2) * Real.exp (c' * k * K ^ 2 / 2) with hA_def
    have hApos : 0 < A := by positivity
    have htg := tendsto_setIntegral_compl_closedBall
      (integrable_exp_neg_mul_dotProduct (q := k) (by positivity : 0 < c' / 4))
    obtain ⟨T₀, hT₀⟩ := eventually_atTop.1 (htg.eventually (gt_mem_nhds (div_pos hε hApos)))
    refine ⟨T₀, hM.mono fun n hn => le_trans (measure_mono fun ω hω => ?_) hn⟩
    simp only [mem_ofPred_eq] at hω ⊢
    by_contra hcon
    push Not at hcon
    rw [abs_norm] at hcon
    obtain ⟨hs, hb⟩ := hgood n
    have hKb : ‖(Γ1' n)⁻¹ *ᵥ z1 n ω‖ ≤ K :=
      (norm_inv_mulVec_le_of_coercive hc' (fun x => (hb x).1) _).trans
        (mul_le_mul_of_nonneg_left (hcon.trans (le_max_left _ _)) (by positivity))
    have hI := setIntegral_compl_gaussKernel_le hs hc' (fun x => (hb x).1) hKb T₀
    have hQ := quadCrit_center_le_52q hc' (fun x => (hb x).1) (fun x => (hb x).2) hKb
    have hτ := hT₀ T₀ le_rfl
    have hτ0 : 0 ≤ ∫ u in (Metric.closedBall (0 : Fin k → ℝ) T₀)ᶜ, Real.exp (-(c' / 4) * (u ⬝ᵥ u)) :=
      setIntegral_nonneg Metric.isClosed_closedBall.measurableSet.compl fun _ _ => (Real.exp_pos _).le
    have e : (∫ u in (Metric.closedBall (0 : Fin k → ℝ) T₀)ᶜ,
        Real.exp (quadCrit (Γ1' n) (z1 n ω) u) * (fun _ _ => (1 : ℝ)) n u) =
        ∫ u in (Metric.closedBall (0 : Fin k → ℝ) T₀)ᶜ, gaussKernel (Γ1' n) (z1 n ω) u := by
      simp only [mul_one]; rfl
    rw [e] at hω
    have h3 : Real.exp (quadCrit (Γ1' n) (z1 n ω) ((Γ1' n)⁻¹ *ᵥ z1 n ω)) * Real.exp (c' * k * K ^ 2 / 2) *
        ∫ u in (Metric.closedBall (0 : Fin k → ℝ) T₀)ᶜ, Real.exp (-(c' / 4) * (u ⬝ᵥ u)) ≤
        A * ∫ u in (Metric.closedBall (0 : Fin k → ℝ) T₀)ᶜ, Real.exp (-(c' / 4) * (u ⬝ᵥ u)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hQ) (Real.exp_pos _).le) hτ0
    have h4 : A * ∫ u in (Metric.closedBall (0 : Fin k → ℝ) T₀)ᶜ, Real.exp (-(c' / 4) * (u ⬝ᵥ u)) < ε := by
      rw [lt_div_iff₀ hApos] at hτ; linarith
    linarith
  have hint : ∀ n ω, Integrable fun u => Real.exp (quadCrit (Γ1' n) (z1 n ω) u) * (fun _ _ => (1 : ℝ)) n u :=
    fun n ω => by
      convert integrable_gaussKernel (hgood n).1 hc' (fun x => ((hgood n).2 x).1) (z1 n ω) using 1
      funext u; simp only [mul_one, gaussKernel]
  have hprior : PriorLocal (fun (_ : ℕ) (_ : Fin k → ℝ) => (1 : ℝ)) 1 :=
    ⟨one_pos, fun T δ hδ => Eventually.of_forall fun n u _ => by simp only [sub_self, abs_zero]; exact hδ.le⟩
  have hb := bvm_tv (L := fun n u ω => quadCrit (Γ1' n) (z1 n ω) u) (p := fun _ _ => (1 : ℝ)) (p₀ := 1)
    (fun _ _ => zero_le_one) hint hA hprior htail hc (h2.mono fun n hn => hn.1) (h2.mono fun n hn => hn.2) hz2
  unfold BvMStatement BvMTV at hb
  refine convP_congr_ev (hev.mono fun n hn => ?_) hb
  funext ω
  congr 1
  funext u
  simp only [mul_one, gaussKernel]
  rw [hn]

/-- **`BvMLik'` along a measurable embedding of the nuisance, for a log-likelihood changed by a term free of the
parameters** (`L'(u,η) = L(u,g η) + cₙ`, e.g. another reference point of the likelihood ratio): priors on `H₁'` are
pushed forward by `g`; the posterior does not see the constant factor `e^{cₙ}`. -/
theorem bvmLik'_comp_embedding_add_52q {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {N N' : Type*}
    [MeasurableSpace N] [MeasurableSpace N'] {P : ∀ n, Measure (Ω n)} {L : ∀ n, (Fin k → ℝ) → N → Ω n → ℝ}
    {L' : ∀ n, (Fin k → ℝ) → N' → Ω n → ℝ} {Z : ∀ n, Ω n → (Fin k → ℝ)} {Γ : ℕ → Matrix (Fin k) (Fin k) ℝ}
    {U : ℕ → Set (Fin k → ℝ)} {H₁ : Set N} {H₁' : Set N'} {g : N' → N} (hg : MeasurableEmbedding g)
    (hH : H₁' ⊆ g ⁻¹' H₁) (c : ∀ n, Ω n → ℝ) (hL : ∀ n u η ω, L' n u η ω = L n u (g η) ω + c n ω)
    (h : BvMLik' P L Z Γ U H₁) : BvMLik' P L' Z Γ U H₁' := by
  intro p πH hp
  have key : ∀ n ω, (fun u => margPost L' p πH n u ω) =
      fun u => Real.exp (c n ω) * margPost L p (πH.map g) n u ω := by
    intro n ω; funext u
    simp only [margPost, hL, Real.exp_add]
    rw [hg.lintegral_map]
    have : ∫⁻ η, ENNReal.ofReal (Real.exp (L n u (g η) ω) * Real.exp (c n ω)) ∂πH =
        ENNReal.ofReal (Real.exp (c n ω)) * ∫⁻ η, ENNReal.ofReal (Real.exp (L n u (g η) ω)) ∂πH := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      congr 1; funext η
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_comm]
    rw [this, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le]
    ring
  obtain ⟨hp1, hp2, hp3, hp4, hp5⟩ := hp
  have hp' : BvMPrior U H₁ p (πH.map g) := by
    refine ⟨hp1, hp2, hp3, (Measure.isProbabilityMeasure_map_iff hg.measurable.aemeasurable).2 hp4, ?_⟩
    rw [hg.map_apply]
    refine le_antisymm ((measure_mono ?_).trans hp5.le) bot_le
    intro x hx hx'
    exact hx (hH hx')
  obtain ⟨hTV, hM⟩ := h p _ hp'
  refine ⟨?_, fun i => ?_⟩
  · unfold BvMTV at hTV ⊢
    simp only [key, densDist_const_mul_left _ _ (Real.exp_pos _)]
    exact hTV
  · have := hM i
    simp only [key, postMean_const_mul_left _ (Real.exp_pos _)]
    exact this

/-- **Bernstein–von Mises on another local scale and with another centring.** Let `BvMLik'` hold for `L` on the
local scale `u` (sets `Uₙ`, centring `Γₙ⁻¹Zₙ`), with proper posteriors. Put `v = ρₙ ⊙ u` with `ρₙ → 1`
coordinatewise, and let `Γ'ₙ`, `Z'ₙ` satisfy `ρ⁻¹Γρ⁻¹ − Γ' → 0`, `ρ⁻¹ ⊙ Z − Z' = o_P(1)`, `Z = O_P(1)`, with eigenvalues
of `ρ⁻¹Γρ⁻¹` and `Γ'` eventually in `[c,C]`. Then `BvMLik'` holds for `v ↦ L(ρ⁻¹ ⊙ v)` on the sets
`{v | ρ⁻¹ ⊙ v ∈ Uₙ}`, centred at `Γ'ₙ⁻¹Z'ₙ` with covariance `Γ'ₙ⁻¹`: for every admissible prior on the new scale. -/
theorem bvmLik'_rescale_52q {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {N : Type*} [MeasurableSpace N]
    {P : ∀ n, Measure (Ω n)} {L : ∀ n, (Fin k → ℝ) → N → Ω n → ℝ} {Z Z' : ∀ n, Ω n → Fin k → ℝ}
    {Γ Γ' : ℕ → Matrix (Fin k) (Fin k) ℝ} {U : ℕ → Set (Fin k → ℝ)} {H₁ : Set N}
    (ρ : ℕ → Fin k → ℝ) (hρ : ∀ n a, 0 < ρ n a) (hρ1 : ∀ a, Tendsto (fun n => ρ n a) atTop (𝓝 1))
    (h : BvMLik' P L Z Γ U H₁)
    (hprop : ∀ p πH, BvMPrior U H₁ p πH → ∀ n ω, Integrable fun u => margPost L p πH n u ω)
    {c C : ℝ} (hc : 0 < c)
    (h1 : ∀ᶠ n in atTop, (Matrix.of fun a b => (ρ n a)⁻¹ * (ρ n b)⁻¹ * Γ n a b).IsSymm ∧
      ∀ x, c * (x ⬝ᵥ x) ≤ x ⬝ᵥ (Matrix.of fun a b => (ρ n a)⁻¹ * (ρ n b)⁻¹ * Γ n a b) *ᵥ x ∧
        x ⬝ᵥ (Matrix.of fun a b => (ρ n a)⁻¹ * (ρ n b)⁻¹ * Γ n a b) *ᵥ x ≤ C * (x ⬝ᵥ x))
    (h2 : ∀ᶠ n in atTop, (Γ' n).IsSymm ∧ ∀ x, c * (x ⬝ᵥ x) ≤ x ⬝ᵥ Γ' n *ᵥ x ∧ x ⬝ᵥ Γ' n *ᵥ x ≤ C * (x ⬝ᵥ x))
    (hΓ : ∀ a b, Tendsto (fun n => (ρ n a)⁻¹ * (ρ n b)⁻¹ * Γ n a b - Γ' n a b) atTop (𝓝 0))
    (hZb : AsymptoticStats.BddP P (fun n ω => ‖Z n ω‖))
    (hZ : AsymptoticStats.ConvP P (fun n ω => ‖dscale_52q (fun a => (ρ n a)⁻¹) (Z n ω) - Z' n ω‖)) :
    BvMLik' P (fun n v η ω => L n (dscale_52q (fun a => (ρ n a)⁻¹) v) η ω) Z' Γ'
      (fun n => {v | dscale_52q (fun a => (ρ n a)⁻¹) v ∈ U n}) H₁ := by
  intro p' πH hp'
  have hρ0 : ∀ n a, ρ n a ≠ 0 := fun n a => (hρ n a).ne'
  have hρi0 : ∀ n a, (ρ n a)⁻¹ ≠ 0 := fun n a => inv_ne_zero (hρ0 n a)
  have hp := bvmPrior_comp_dscale_52q ρ hρ hρ1 hp'
  obtain ⟨hTV, hMean⟩ := h _ πH hp
  set p : ℕ → (Fin k → ℝ) → ℝ := fun n u => p' n (dscale_52q (ρ n) u) with hp_def
  set Γ1 : ℕ → Matrix (Fin k) (Fin k) ℝ := fun n => Matrix.of fun a b => (ρ n a)⁻¹ * (ρ n b)⁻¹ * Γ n a b
    with hΓ1_def
  set z1 : ∀ n, Ω n → Fin k → ℝ := fun n ω => dscale_52q (fun a => (ρ n a)⁻¹) (Z n ω) with hz1_def
  have hw : ∀ n ω, (fun v => margPost (fun n v η ω => L n (dscale_52q (fun a => (ρ n a)⁻¹) v) η ω) p' πH n v ω) =
      fun v => margPost L p πH n (dscale_52q (fun a => (ρ n a)⁻¹) v) ω := by
    intro n ω; funext v
    simp only [margPost, hp_def]
    rw [dscale_dscale_inv_52q (ρ n) (hρ0 n)]
  -- `ρ⁻¹ ≤ 2` eventually, so `z₁ = O_P(1)`
  have hev2 : ∀ᶠ n in atTop, ∀ a, (ρ n a)⁻¹ ≤ 2 := eventually_all.2 fun a => by
    have := ((hρ1 a).inv₀ one_ne_zero)
    rw [inv_one] at this
    exact this.eventually (ge_mem_nhds (by norm_num))
  have hz1b : AsymptoticStats.BddP P (fun n ω => ‖z1 n ω‖) := by
    have hb := AsymptoticStats.BddP.mul (AsymptoticStats.BddP.const (P := P) (c := fun _ => (2 : ℝ)) 2
      (fun _ => by norm_num)) hZb
    refine hb.of_abs_le_ae (hev2.mono fun n hn => ae_of_all _ fun ω => ?_)
    rw [abs_norm, abs_mul, abs_norm, abs_two]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun a => ?_
    rw [hz1_def]
    simp only [dscale_52q, Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos (hρ n a)]
    exact mul_le_mul (hn a) (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (Z n ω) a) (abs_nonneg _)
      (by norm_num)
  have hgauss := convP_densDist_gauss_52q hc h1 h2 hΓ hZ hz1b
  refine ⟨?_, fun i => ?_⟩
  · unfold BvMTV at hTV ⊢
    refine (AsymptoticStats.ConvP.add hTV hgauss).of_abs_le_ae
      ((h1.and h2).mono fun n hn => ae_of_all _ fun ω => ?_)
    rw [hw n ω]
    have e1 : densDist (fun v => margPost L p πH n (dscale_52q (fun a => (ρ n a)⁻¹) v) ω)
        (gaussKernel (Γ1 n) (z1 n ω)) = densDist (fun u => margPost L p πH n u ω) (gaussKernel (Γ n) (Z n ω)) := by
      rw [← densDist_comp_dscale_52q (fun a => (ρ n a)⁻¹) (hρi0 n) (fun u => margPost L p πH n u ω)
        (gaussKernel (Γ n) (Z n ω))]
      congr 1
      funext v
      rw [gaussKernel_comp_dscale_52q]
    have hf0 := hprop p πH hp n ω
    have hf := integrable_comp_dscale_52q (g := fun u => margPost L p πH n u ω) (fun a => (ρ n a)⁻¹)
      (hρi0 n) hf0
    have hg := integrable_gaussKernel hn.1.1 hc (fun x => (hn.1.2 x).1) (z1 n ω)
    have hh := integrable_gaussKernel hn.2.1 hc (fun x => (hn.2.2 x).1) (Z' n ω)
    rw [abs_of_nonneg (densDist_nonneg _ _), abs_of_nonneg (add_nonneg (densDist_nonneg _ _) (densDist_nonneg _ _))]
    calc _ ≤ densDist (fun v => margPost L p πH n (dscale_52q (fun a => (ρ n a)⁻¹) v) ω)
          (gaussKernel (Γ1 n) (z1 n ω)) + densDist (gaussKernel (Γ1 n) (z1 n ω)) (gaussKernel (Γ' n) (Z' n ω)) :=
          densDist_triangle hf hg hh
      _ = _ := by rw [e1]
  · -- posterior mean
    have hpm : ∀ n ω, postMean (fun v => margPost (fun n v η ω => L n (dscale_52q (fun a => (ρ n a)⁻¹) v) η ω)
        p' πH n v ω) i = ρ n i * postMean (fun u => margPost L p πH n u ω) i := by
      intro n ω
      rw [hw n ω]
      have := postMean_comp_dscale_52q (fun a => (ρ n a)⁻¹) (hρi0 n) (fun u => margPost L p πH n u ω) i
      simp only [inv_inv] at this
      exact this
    have hcen := AsymptoticStats.convP_inv_mulVec_sub (Γ := Γ1) (Γ' := Γ') (Z := z1) (Z' := Z') hc
      (h1.mono fun n hn x => (hn.2 x).1) (h2.mono fun n hn x => (hn.2 x).1)
      (fun a b => by simpa [hΓ1_def] using (hΓ a b).neg)
      (by simpa only [norm_sub_rev] using hZ) hz1b
    have hid : ∀ n ω, ρ n i * ((Γ n)⁻¹ *ᵥ Z n ω) i = ((Γ1 n)⁻¹ *ᵥ z1 n ω) i := by
      intro n ω
      have h := congrFun (rescale_inv_mulVec_52q (fun a => (ρ n a)⁻¹) (hρi0 n) (Γ n) (Z n ω)) i
      rw [← h, ← mul_assoc, mul_inv_cancel₀ (hρ0 n i), one_mul]
      rfl
    have hρb : AsymptoticStats.BddP P (fun n _ => ρ n i) := by
      have hev := (hρ1 i).eventually (Metric.ball_mem_nhds (1 : ℝ) one_pos)
      refine AsymptoticStats.BddP.of_bound 2 (hev.mono fun n hn => ae_of_all _ fun _ => ?_)
      rw [Real.dist_eq, abs_lt] at hn
      rw [abs_le]
      constructor <;> linarith [hn.1, hn.2]
    have hc2 : AsymptoticStats.ConvP P (fun n ω => ((Γ1 n)⁻¹ *ᵥ z1 n ω) i - ((Γ' n)⁻¹ *ᵥ Z' n ω) i) :=
      hcen.of_abs_le fun n ω => by
        rw [abs_norm, ← abs_neg, neg_sub]
        exact (by simpa [Real.norm_eq_abs] using norm_le_pi_norm ((Γ' n)⁻¹ *ᵥ Z' n ω - (Γ1 n)⁻¹ *ᵥ z1 n ω) i)
    refine (AsymptoticStats.ConvP.add (hρb.mul_convP (hMean i)) hc2).of_abs_le fun n ω => le_of_eq ?_
    rw [hpm n ω, ← hid n ω]
    congr 1
    ring

end

end MLEJets.Bridge
