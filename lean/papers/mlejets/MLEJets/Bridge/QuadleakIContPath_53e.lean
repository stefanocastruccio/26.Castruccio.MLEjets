import Mathlib
import MLEJets.Bridge.CorQuadAQuad_53e
import GaussianLean.Quadrature.QuadratureError

/-!
# `lem:quadleak` (I) on the concrete field and an i.i.d. design

Design (I) of the paper: `t₁, t₂, … ` i.i.d. with law `ρ = p dt` (`DesignI`), the first `n` points form the design,
`X^T_k = n⁻¹ Σ_{i<n} χ(t_i)e^{-ik·t_i}Y(t_i)/p(t_i)` (`quadCoeffI`). The design space is the **fixed** space
`ℕ → ℝ^d` with the infinite product law `ρ^{⊗ℕ}` (`Measure.infinitePi`), so that all sample sizes live on one
probability space `field × design`, as in `cor_quad_a_*`.

* `infinitePi_map_firstN_53e`: the first `n` points of `ρ^{⊗ℕ}` have law `ρ^{⊗n}`;
* `quadErrI_53e`: `E_k = X^T_k - X_k` on `field × design`; `aestronglyMeasurable_quadErrI_53e`;
* `isContMod_53e`, `pathX_eq_pathCoeff_53e`: the library's `lem:quadleak` set-up is the round-52s/53b one;
* **`integral_quadErrI_sq_le_53e`**: `e_k² = E|E_k|² ≤ n⁻¹σ_Y²∫χ²/p` (`lem:quadleak` (I), `quadleakI_ek2`);
* **`quadErrI_cross_53e`**: the cross-term bound with `η_n = 3σ_Y²G n⁻¹∫χ²/p`, given the Schur bound `‖Γ‖ ≤ G`
  (`quadleakI_cross`).

Both bounds hold for the product-space (Bochner) integrals used by `lem:quadcoup`: they are proved through the
iterated integrals when the integrand is integrable on the product, and are trivial otherwise.

No `sorry`, no new axiom.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Real Metric
open scoped Topology ComplexConjugate NNReal InnerProductSpace

namespace MLEJets.QuadCoupR53e

open GaussianLean GaussianLean.ContPathR52s MLEJets.ContPathBridgeR53b

section Design

variable {E : Type*} [MeasurableSpace E]

/-- The first `n` points of an infinite sequence. -/
def firstN_53e (n : ℕ) (Θ : ℕ → E) : Fin n → E := fun i => Θ i

lemma measurable_firstN_53e (n : ℕ) : Measurable (firstN_53e (E := E) n) :=
  measurable_pi_iff.mpr fun i => measurable_pi_apply (i : ℕ)

/-- **The first `n` points of an i.i.d. sequence are i.i.d.**: `(ρ^{⊗ℕ}) ∘ firstN⁻¹ = ρ^{⊗n}`. -/
theorem infinitePi_map_firstN_53e (ρ : Measure E) [IsProbabilityMeasure ρ] (n : ℕ) :
    (Measure.infinitePi fun _ : ℕ => ρ).map (firstN_53e n) = Measure.pi fun _ : Fin n => ρ := by
  classical
  refine (Measure.pi_eq fun s hs => ?_).symm
  set t : ℕ → Set E := fun j => if h : j < n then s ⟨j, h⟩ else Set.univ with ht
  have hpre : firstN_53e n ⁻¹' Set.univ.pi s = Set.pi (Finset.range n : Set ℕ) t := by
    ext Θ
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Finset.coe_range, Set.mem_Iio,
      firstN_53e, ht]
    constructor
    · intro hΘ j hj
      simp only [hj, ↓reduceDIte]; exact hΘ ⟨j, hj⟩
    · intro hΘ i
      have := hΘ i i.2
      simpa only [i.2, ↓reduceDIte] using this
  have htm : ∀ j ∈ Finset.range n, MeasurableSet (t j) := fun j _ => by
    simp only [ht]; split_ifs with h
    · exact hs _
    · exact MeasurableSet.univ
  rw [Measure.map_apply (measurable_firstN_53e n) (MeasurableSet.univ_pi hs), hpre,
    Measure.infinitePi_pi _ htm, ← Fin.prod_univ_eq_prod_range (fun j => ρ (t j)) n]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [ht, i.2, ↓reduceDIte]

end Design

section Concrete

variable {d : ℕ} {f χ : Freq d → ℝ} [IsFiniteMeasure (specMeasure_52s f)]

/-- `E_k = X^T_k - X_k` for design (I) with `n` points on `field × (ℕ → ℝ^d)`. -/
noncomputable def quadErrI_53e (n : ℕ) (p : Freq d → ℝ≥0) (Y' : Freq d → (Freq d → ℝ) → ℝ) (χ : Freq d → ℝ)
    (x : Freq d) (ω : (Freq d → ℝ) × (ℕ → Freq d)) : ℂ :=
  quadCoeffI n p Y' χ x ω.1 (firstN_53e n ω.2) - pathCoeff_52s volume χ Y' x ω.1

lemma pathX_eq_pathCoeff_53e (Y' : Freq d → (Freq d → ℝ) → ℝ) (χ : Freq d → ℝ) (x : Freq d) (ω : Freq d → ℝ) :
    pathX volume Y' χ x ω = pathCoeff_52s volume χ Y' x ω := rfl

lemma isContMod_53e {Y' : Freq d → (Freq d → ℝ) → ℝ} (hYcont : ∀ ω, Continuous fun t => Y' t ω)
    (hm : ∀ t, Measurable (Y' t)) (hmod : ∀ t, Y' t =ᵐ[gaussianField (specMeasure_52s f)] fun ω => ω t) :
    IsContMod (specMeasure_52s f) Y' := ⟨hYcont, hm, hmod⟩

/-- The design-(I) error is measurable on `field × design`. -/
lemma measurable_quadErrI_53e {Y' : Freq d → (Freq d → ℝ) → ℝ} (hYcont : ∀ ω, Continuous fun t => Y' t ω)
    (hm : ∀ t, Measurable (Y' t)) {p : Freq d → ℝ≥0} (hp : Measurable p) (hχm : Measurable χ) (n : ℕ)
    (x : Freq d) : StronglyMeasurable (quadErrI_53e n p Y' χ x) := by
  have hY : Measurable (Function.uncurry Y') :=
    (stronglyMeasurable_uncurry_of_continuous hYcont hm).measurable
  have hQ : Measurable fun ω : (Freq d → ℝ) × (ℕ → Freq d) => quadCoeffI n p Y' χ x ω.1 (firstN_53e n ω.2) := by
    unfold quadCoeffI
    refine measurable_const.mul (Finset.measurable_sum _ fun i _ => ?_)
    have hti : Measurable fun ω : (Freq d → ℝ) × (ℕ → Freq d) => ω.2 (i : ℕ) :=
      (measurable_pi_apply (i : ℕ)).comp measurable_snd
    refine ((Complex.measurable_ofReal.comp ((hχm.comp hti).div (hp.coe_nnreal_real.comp hti))).mul
      ((continuous_ew x).measurable.comp hti)).mul (Complex.measurable_ofReal.comp ?_)
    exact hY.comp (hti.prodMk measurable_fst)
  exact (hQ.sub ((stronglyMeasurable_pathCoeff_53e hYcont hm hχm x).measurable.comp measurable_fst)).stronglyMeasurable

variable {Y' : Freq d → (Freq d → ℝ) → ℝ} {ρ : Measure (Freq d)} [IsProbabilityMeasure ρ] {p : Freq d → ℝ≥0}
  {p₀ : ℝ}

lemma measurable_uncurry_quadCoeffI_53e (hYcont : ∀ ω, Continuous fun t => Y' t ω) (hm : ∀ t, Measurable (Y' t))
    (hp : Measurable p) (hχm : Measurable χ) (n : ℕ) (x : Freq d) :
    Measurable (fun q : (Freq d → ℝ) × (Fin n → Freq d) => quadCoeffI n p Y' χ x q.1 q.2) := by
  have hYm : Measurable (Function.uncurry Y') :=
    (stronglyMeasurable_uncurry_of_continuous hYcont hm).measurable
  unfold quadCoeffI
  refine measurable_const.mul (Finset.measurable_sum _ fun i _ => ?_)
  have hti : Measurable fun ω : (Freq d → ℝ) × (Fin n → Freq d) => ω.2 i :=
    (measurable_pi_apply i).comp measurable_snd
  refine ((Complex.measurable_ofReal.comp ((hχm.comp hti).div (hp.coe_nnreal_real.comp hti))).mul
    ((continuous_ew x).measurable.comp hti)).mul (Complex.measurable_ofReal.comp ?_)
  exact hYm.comp (hti.prodMk measurable_fst)

lemma freqPt_injective_53e {L : ℝ} (hL : 0 < L) : Function.Injective (freqPt (d := d) L) := by
  intro m m' h
  funext i
  have := congrArg (fun v : Freq d => v i) h
  simp only [freqPt, latticePt_apply] at this
  have ha : 2 * π / L ≠ 0 := by positivity
  exact_mod_cast mul_left_cancel₀ ha this

/-- Integrals over `field × ρ^{⊗ℕ}` of functions of the first `n` points are iterated integrals over
`field` and `ρ^{⊗n}`, when the integrand is integrable on the product. -/
lemma integral_prod_firstN_53e (n : ℕ) {G : (Freq d → ℝ) → (Fin n → Freq d) → ℝ}
    (hG : Measurable (Function.uncurry G))
    (hI : Integrable (fun ω : (Freq d → ℝ) × (ℕ → Freq d) => G ω.1 (firstN_53e n ω.2))
      ((gaussianField (specMeasure_52s f)).prod (Measure.infinitePi fun _ : ℕ => ρ))) :
    ∫ ω, G ω.1 (firstN_53e n ω.2) ∂((gaussianField (specMeasure_52s f)).prod (Measure.infinitePi fun _ : ℕ => ρ)) =
      ∫ ω, ∫ θ, G ω θ ∂(Measure.pi fun _ : Fin n => ρ) ∂(gaussianField (specMeasure_52s f)) := by
  rw [integral_prod _ hI]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  simp only
  rw [← infinitePi_map_firstN_53e ρ n, integral_map (measurable_firstN_53e n).aemeasurable]
  exact (hG.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable

/-- **`lem:quadleak` (I), `e_k²`**: `E|E_k|² ≤ n⁻¹σ_Y²∫χ²/p` (`σ_Y² = K(0)`), for the product-space integral. -/
theorem integral_quadErrI_sq_le_53e (hD : DesignI volume ρ p χ p₀) {n : ℕ} (hn : 0 < n)
    (hYcont : ∀ ω, Continuous fun t => Y' t ω) (hm : ∀ t, Measurable (Y' t))
    (hmod : ∀ t, Y' t =ᵐ[gaussianField (specMeasure_52s f)] fun ω => ω t) (x : Freq d) :
    ∫ ω, ‖quadErrI_53e n p Y' χ x ω‖ ^ 2
        ∂((gaussianField (specMeasure_52s f)).prod (Measure.infinitePi fun _ : ℕ => ρ)) ≤
      (n : ℝ)⁻¹ * (spectralCov (specMeasure_52s f) 0 * ∫ t, χ t ^ 2 / p t) := by
  have hY := isContMod_53e hYcont hm hmod
  have hσ : 0 ≤ spectralCov (specMeasure_52s f) 0 := by
    simp only [spectralCov, inner_zero_right, Real.cos_zero]
    exact integral_nonneg fun _ => zero_le_one
  have hw : 0 ≤ ∫ t, χ t ^ 2 / p t := integral_nonneg fun t => div_nonneg (sq_nonneg _) (NNReal.coe_nonneg _)
  have hR : 0 ≤ (n : ℝ)⁻¹ * (spectralCov (specMeasure_52s f) 0 * ∫ t, χ t ^ 2 / p t) := by positivity
  by_cases hI : Integrable (fun ω => ‖quadErrI_53e n p Y' χ x ω‖ ^ 2)
      ((gaussianField (specMeasure_52s f)).prod (Measure.infinitePi fun _ : ℕ => ρ))
  · have hG : Measurable (Function.uncurry fun (ω : Freq d → ℝ) (θ : Fin n → Freq d) =>
        ‖quadCoeffI n p Y' χ x ω θ - pathX volume Y' χ x ω‖ ^ 2) := by
      exact ((measurable_uncurry_quadCoeffI_53e hYcont hm hD.meas hD.cont.measurable n x).sub ((stronglyMeasurable_pathCoeff_53e hYcont hm hD.cont.measurable x).measurable.comp
        measurable_fst)).norm.pow_const 2
    have := integral_prod_firstN_53e (f := f) (ρ := ρ) n hG hI
    rw [show (fun ω => ‖quadErrI_53e n p Y' χ x ω‖ ^ 2) = fun ω : (Freq d → ℝ) × (ℕ → Freq d) =>
      ‖quadCoeffI n p Y' χ x ω.1 (firstN_53e n ω.2) - pathX volume Y' χ x ω.1‖ ^ 2 from rfl, this,
      quadleakI_ek2 hY hD hn x]
    have hv : 0 ≤ coeffVar (specMeasure_52s f) volume Y' χ x := integral_nonneg fun _ => sq_nonneg _
    have hn' : (0 : ℝ) ≤ (n : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg _)
    nlinarith
  · rw [integral_undef hI]; exact hR

/-- **`lem:quadleak` (I), cross term**: `E|Σ_k c_k conj(X_k)E_k|² ≤ η_n Σ_k|c_k|²v_k` with
`η_n = 3σ_Y²G n⁻¹∫χ²/p`, given the Schur bound `‖Γ‖ ≤ G` in the weighted form `hΓ`, for the product-space
integrals. -/
theorem quadErrI_cross_53e (hD : DesignI volume ρ p χ p₀) {n : ℕ} (hn : 0 < n)
    (hYcont : ∀ ω, Continuous fun t => Y' t ω) (hm : ∀ t, Measurable (Y' t))
    (hmod : ∀ t, Y' t =ᵐ[gaussianField (specMeasure_52s f)] fun ω => ω t) {L : ℝ} (hL : 0 < L)
    (Ks : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ) {G : ℝ} (hG : 0 ≤ G)
    (hΓ : ∀ w : (Fin d → ℤ) → ℂ, ∫ ω, ‖∑ k ∈ Ks, w k * conj (pathCoeff_52s volume χ Y' (freqPt L k) ω)‖ ^ 2
        ∂(gaussianField (specMeasure_52s f)) ≤
      G * ∑ k ∈ Ks, ‖w k‖ ^ 2 * ∫ ω, ‖pathCoeff_52s volume χ Y' (freqPt L k) ω‖ ^ 2
        ∂(gaussianField (specMeasure_52s f))) :
    ∫ ω, ‖∑ k ∈ Ks, c k * conj (pathCoeff_52s volume χ Y' (freqPt L k) ω.1) *
        quadErrI_53e n p Y' χ (freqPt L k) ω‖ ^ 2
        ∂((gaussianField (specMeasure_52s f)).prod (Measure.infinitePi fun _ : ℕ => ρ)) ≤
      3 * spectralCov (specMeasure_52s f) 0 * G * (n : ℝ)⁻¹ * (∫ t, χ t ^ 2 / p t) *
        ∑ k ∈ Ks, ‖c k‖ ^ 2 * ∫ ω, ‖pathCoeff_52s volume χ Y' (freqPt L k) ω.1‖ ^ 2
          ∂((gaussianField (specMeasure_52s f)).prod (Measure.infinitePi fun _ : ℕ => ρ)) := by
  have hY := isContMod_53e hYcont hm hmod
  have hσ : 0 ≤ spectralCov (specMeasure_52s f) 0 := by
    simp only [spectralCov, inner_zero_right, Real.cos_zero]
    exact integral_nonneg fun _ => zero_le_one
  have hw : 0 ≤ ∫ t, χ t ^ 2 / p t := integral_nonneg fun t => div_nonneg (sq_nonneg _) (NNReal.coe_nonneg _)
  have hS : 0 ≤ ∑ k ∈ Ks, ‖c k‖ ^ 2 * ∫ ω, ‖pathCoeff_52s volume χ Y' (freqPt L k) ω.1‖ ^ 2
      ∂((gaussianField (specMeasure_52s f)).prod (Measure.infinitePi fun _ : ℕ => ρ)) :=
    Finset.sum_nonneg fun k _ => mul_nonneg (sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _)
  by_cases hI : Integrable (fun ω : (Freq d → ℝ) × (ℕ → Freq d) => ‖∑ k ∈ Ks, c k *
      conj (pathCoeff_52s volume χ Y' (freqPt L k) ω.1) * quadErrI_53e n p Y' χ (freqPt L k) ω‖ ^ 2)
      ((gaussianField (specMeasure_52s f)).prod (Measure.infinitePi fun _ : ℕ => ρ))
  swap
  · rw [integral_undef hI]; positivity
  -- reindexing by the lattice points `x k = freqPt L k`
  set x : (Fin d → ℤ) → Freq d := freqPt L with hx
  have hinj : ∀ a ∈ Ks, ∀ b ∈ Ks, x a = x b → a = b := fun a _ b _ h => freqPt_injective_53e hL h
  set g := Function.invFunOn x (Ks : Set (Fin d → ℤ))
  have hgx : ∀ k ∈ Ks, g (x k) = k := fun k hk =>
    Set.InjOn.leftInvOn_invFunOn (fun a ha b hb h => hinj a ha b hb h) hk
  set Ks' := Ks.image x
  set c' : Freq d → ℂ := fun y => c (g y)
  have hsum : ∀ {M : Type} [AddCommMonoid M] (F : ℂ → Freq d → M),
      ∑ k ∈ Ks, F (c k) (x k) = ∑ y ∈ Ks', F (c' y) y := by
    intro M _ F
    rw [Finset.sum_image hinj]
    exact Finset.sum_congr rfl fun k hk => by simp only [c', hgx k hk]
  have hΓ' : ∀ w : Freq d → ℂ, ∫ ω, ‖∑ y ∈ Ks', w y * conj (pathX volume Y' χ y ω)‖ ^ 2
      ∂(gaussianField (specMeasure_52s f)) ≤
      G * ∑ y ∈ Ks', ‖w y‖ ^ 2 * coeffVar (specMeasure_52s f) volume Y' χ y := by
    intro w
    simp only [Ks', Finset.sum_image hinj]
    exact hΓ fun k => w (x k)
  -- the integrand as a function of the field path and the first `n` points
  set Gf : (Freq d → ℝ) → (Fin n → Freq d) → ℝ := fun ω θ => ‖∑ k ∈ Ks, c k *
    conj (pathX volume Y' χ (x k) ω) * (quadCoeffI n p Y' χ (x k) ω θ - pathX volume Y' χ (x k) ω)‖ ^ 2
  have hGm : Measurable (Function.uncurry Gf) := by
    refine (Finset.measurable_sum _ fun k _ => ?_).norm.pow_const 2
    have hX : Measurable fun q : (Freq d → ℝ) × (Fin n → Freq d) => pathX volume Y' χ (x k) q.1 :=
      (stronglyMeasurable_pathCoeff_53e hYcont hm hD.cont.measurable (x k)).measurable.comp measurable_fst
    exact (measurable_const.mul (Complex.continuous_conj.measurable.comp hX)).mul
      ((measurable_uncurry_quadCoeffI_53e hYcont hm hD.meas hD.cont.measurable n (x k)).sub hX)
  have hI' : Integrable (fun ω : (Freq d → ℝ) × (ℕ → Freq d) => Gf ω.1 (firstN_53e n ω.2))
      ((gaussianField (specMeasure_52s f)).prod (Measure.infinitePi fun _ : ℕ => ρ)) := hI
  have hint := integral_prod_firstN_53e n hGm hI'
  have e1 : ∀ ω θ, Gf ω θ = ‖∑ y ∈ Ks', c' y * conj (pathX volume Y' χ y ω) *
      (quadCoeffI n p Y' χ y ω θ - pathX volume Y' χ y ω)‖ ^ 2 := fun ω θ => by
    simp only [Gf]
    rw [hsum (fun c y => c * conj (pathX volume Y' χ y ω) * (quadCoeffI n p Y' χ y ω θ - pathX volume Y' χ y ω))]
  have e2 : ∑ k ∈ Ks, ‖c k‖ ^ 2 * ∫ ω, ‖pathCoeff_52s volume χ Y' (freqPt L k) ω.1‖ ^ 2
      ∂((gaussianField (specMeasure_52s f)).prod (Measure.infinitePi fun _ : ℕ => ρ)) =
      ∑ y ∈ Ks', ‖c' y‖ ^ 2 * coeffVar (specMeasure_52s f) volume Y' χ y := by
    have hfst : ∀ k, ∫ ω, ‖pathCoeff_52s volume χ Y' (freqPt L k) ω.1‖ ^ 2
        ∂((gaussianField (specMeasure_52s f)).prod (Measure.infinitePi fun _ : ℕ => ρ)) =
        coeffVar (specMeasure_52s f) volume Y' χ (x k) := fun k => by
      rw [integral_fun_fst (fun ω => ‖pathCoeff_52s volume χ Y' (freqPt L k) ω‖ ^ 2), probReal_univ, one_smul]
      rfl
    simp only [hfst]
    exact hsum (fun c y => ‖c‖ ^ 2 * coeffVar (specMeasure_52s f) volume Y' χ y)
  calc ∫ ω, ‖∑ k ∈ Ks, c k * conj (pathCoeff_52s volume χ Y' (freqPt L k) ω.1) *
        quadErrI_53e n p Y' χ (freqPt L k) ω‖ ^ 2
          ∂((gaussianField (specMeasure_52s f)).prod (Measure.infinitePi fun _ : ℕ => ρ))
      = ∫ ω, ∫ θ, Gf ω θ ∂(Measure.pi fun _ : Fin n => ρ) ∂(gaussianField (specMeasure_52s f)) := hint
    _ = ∫ ω, ∫ θ, ‖∑ y ∈ Ks', c' y * conj (pathX volume Y' χ y ω) *
        (quadCoeffI n p Y' χ y ω θ - pathX volume Y' χ y ω)‖ ^ 2 ∂(Measure.pi fun _ : Fin n => ρ)
          ∂(gaussianField (specMeasure_52s f)) := by simp only [e1]
    _ ≤ _ := quadleakI_cross hY hD hn Ks' c' hG hΓ'
    _ = _ := by rw [e2]

end Concrete

end MLEJets.QuadCoupR53e
