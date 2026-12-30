import MLEJets.Bridge.NlBetaAssH2_53o

/-!
# the spectral entries of `Σₙ` are `C¹` jointly in `(ϑ, η)` for a general family

Paper: `supp/notation.tex` `ass:scorebounds` (`log f` twice continuously differentiable in the parameters on
`U × H'`, `|∂_aℓ| ≤ C w_a`, `|∂_βℓ + log(1+|ω|²)| ≤ C`, `|∂_ηℓ| ≤ C w_{γ'}`), `supp/tool_lik.tex` Step 2 of
`thm:lk-main`(d) (the `(u,η)`-derivatives of `Σₙ`). General-family form of 52j's `hasFDerivAt_integral_cexp_52j`,
`affSig_hasFDerivAt_uη_52j`, `affSig_C1_52j`.

For an affine map `Φ(v) = Φ₀ + A v` of a finite-dimensional parameter `v` into `(ϑ, η)`, with `Φ(v₀) ∈ Θ' × H'`:

* **`hasFDerivAt_specInt_53o`**: `v ↦ ∫cos⟨ω,y⟩ f_{Φ(v)}(ω)dω` has derivative
  `∫cos⟨ω,y⟩ f_{Φ(v₀)}(ω) J_{Φ(v₀)}(ω)∘A dω` at `v₀`, `J = (∂_ϑℓ, ∂_ηℓ)` (`jac_53o`) (dominated
  differentiation: `‖J‖ ≤ K(1+log(1+|ω|))` on `Θ' × H'`, `f ≤ C(1+|ω|)^{-2β₋}`, `2β₋ > d`).
* **`continuousOn_specIntDer_53o`**: the derivative is continuous on `Φ⁻¹(Θ' × H')` (dominated convergence with the
  joint continuity of `∂_ϑℓ`, `∂_ηℓ`).
* Ingredients: `norm_Dℓ_le_53o` (the log-score bound on `Θ' × H'`, all coordinates), `stronglyMeasurable_clm_53o`
  (a function into the dual of a finite-dimensional space is strongly measurable when its evaluations are measurable).
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBeta

open MeasureTheory Filter Topology Set Metric GaussianLean GaussianLean.Skeleton MLEJets.Bridge Module
open scoped InnerProductSpace
open MLEJets.Bridge.P1ScoreFamily (jetΔ nc)

variable {d : ℕ}

section Meas

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- A continuous linear functional on a finite-dimensional space is the combination of the coordinate functionals of
`finBasis` with coefficients its values on the basis. -/
lemma clm_eq_sum_53o (T : V →L[ℝ] ℝ) :
    T = ∑ i, T (Module.finBasis ℝ V i) • LinearMap.toContinuousLinearMap ((Module.finBasis ℝ V).coord i) := by
  ext v
  have hv := (Module.finBasis ℝ V).sum_repr v
  calc T v = T (∑ i, (Module.finBasis ℝ V).repr v i • Module.finBasis ℝ V i) := by rw [hv]
    _ = ∑ i, (Module.finBasis ℝ V).repr v i * T (Module.finBasis ℝ V i) := by
        rw [map_sum]; simp only [map_smul, smul_eq_mul]
    _ = _ := by simp [mul_comm]

/-- **Strong measurability of a dual-valued function from its evaluations.** -/
lemma stronglyMeasurable_clm_53o {α : Type*} [MeasurableSpace α] {f : α → V →L[ℝ] ℝ}
    (hf : ∀ v, Measurable fun a => f a v) : StronglyMeasurable f := by
  have e : f = fun a => ∑ i, f a (Module.finBasis ℝ V i) •
      LinearMap.toContinuousLinearMap ((Module.finBasis ℝ V).coord i) := funext fun a => clm_eq_sum_53o (f a)
  rw [e]
  exact Finset.stronglyMeasurable_fun_sum (f := fun i a => f a (Module.finBasis ℝ V i) •
    LinearMap.toContinuousLinearMap ((Module.finBasis ℝ V).coord i)) _
    fun i _ => (hf _).stronglyMeasurable.smul_const _

end Meas

namespace NlBetaFamily

variable {q r : ℕ} {P : NlBetaFamily q r d} {Θ Θ' : Set (Fin q → ℝ)} {H H' : Set (P2Vec r)} {βlo βhi : ℝ}
  {γ : Fin q → ℝ} {γ' c C : ℝ}
  {D2ℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ)}
  {Dηℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → (P2Vec r →L[ℝ] ℝ)}

/-- **The log-score bound on `Θ' × H'`**, every coordinate: `|∂_aℓ(ϑ,η,ω)| ≤ (C+2)(1+log(1+|ω|))`. -/
theorem NlBetaAss_52m.score_le_53o (h : P.NlBetaAss_52m Θ Θ' H H' βlo βhi γ γ' D2ℓ c C) :
    ∀ θ ∈ Θ', ∀ η ∈ H', ∀ (ω : EuclideanSpace ℝ (Fin d)) (a : Fin q),
      |P.Dℓ θ η ω (Pi.single a 1)| ≤ (C + 2) * (1 + Real.log (1 + ‖ω‖)) := by
  intro θ hθ η hη ω a
  have hC := h.C_nonneg_52m
  have hl : 0 ≤ Real.log (1 + ‖ω‖) := Real.log_nonneg (by linarith [norm_nonneg ω])
  by_cases ha : a = P.iτ
  · subst ha; rw [P.score_τ, abs_one]; nlinarith
  by_cases hb : a = P.iβ
  · subst hb
    have h1 := h.Fβ θ hθ η hη ω
    have h2 := log_one_add_sq_le_two_53h ‖ω‖ (norm_nonneg ω)
    have h3 : 0 ≤ Real.log (1 + ‖ω‖ ^ 2) := Real.log_nonneg (by nlinarith [norm_nonneg ω])
    have h4 : |P.Dℓ θ η ω (Pi.single P.iβ 1)| ≤ C + Real.log (1 + ‖ω‖ ^ 2) := by
      have := abs_sub (P.Dℓ θ η ω (Pi.single P.iβ 1) + Real.log (1 + ‖ω‖ ^ 2)) (Real.log (1 + ‖ω‖ ^ 2))
      rw [add_sub_cancel_right, abs_of_nonneg h3] at this
      linarith
    nlinarith
  · have h1 := h.Fj θ hθ η hη a ha hb ω
    have hw := wP_le_one (h.γ_nonneg a) ω
    have : C * GaussianLean.R1.wP (γ a) ω ≤ C := by nlinarith [wP_nonneg (γ a) ω]
    nlinarith

/-- **The operator norm of the score**: `‖∂_ϑℓ(ϑ,η,ω)‖ ≤ q(C+2)(1+log(1+|ω|))` on `Θ' × H'`. -/
theorem NlBetaAss_52m.norm_Dℓ_le_53o (h : P.NlBetaAss_52m Θ Θ' H H' βlo βhi γ γ' D2ℓ c C) :
    ∀ θ ∈ Θ', ∀ η ∈ H', ∀ ω : EuclideanSpace ℝ (Fin d),
      ‖P.Dℓ θ η ω‖ ≤ q * ((C + 2) * (1 + Real.log (1 + ‖ω‖))) := by
  intro θ hθ η hη ω
  have hC := h.C_nonneg_52m
  have hl : 0 ≤ Real.log (1 + ‖ω‖) := Real.log_nonneg (by linarith [norm_nonneg ω])
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y => ?_
  have hy : y = ∑ a, y a • (Pi.single a 1 : Fin q → ℝ) := by
    ext i; simp [Pi.single_apply, Finset.sum_apply]
  have e : P.Dℓ θ η ω y = ∑ a, y a * P.Dℓ θ η ω (Pi.single a 1) := by
    conv_lhs => rw [hy]
    simp [map_sum, smul_eq_mul]
  rw [e, Real.norm_eq_abs]
  calc |∑ a, y a * P.Dℓ θ η ω (Pi.single a 1)| ≤ ∑ a, |y a * P.Dℓ θ η ω (Pi.single a 1)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _a : Fin q, ‖y‖ * ((C + 2) * (1 + Real.log (1 + ‖ω‖))) := by
        refine Finset.sum_le_sum fun a _ => ?_
        rw [abs_mul]
        exact mul_le_mul (by simpa [Real.norm_eq_abs] using norm_le_pi_norm y a)
          (h.score_le_53o θ hθ η hη ω a) (abs_nonneg _) (norm_nonneg _)
    _ = q * ((C + 2) * (1 + Real.log (1 + ‖ω‖))) * ‖y‖ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

variable (P)

/-- **The joint parameter derivative along an affine map**: `J_{ϑ,η}(ω) ∘ A`, `J = (∂_ϑℓ, ∂_ηℓ)`. -/
def jac_53o {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (Dηℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → (P2Vec r →L[ℝ] ℝ))
    (θ : Fin q → ℝ) (η : P2Vec r) (ω : EuclideanSpace ℝ (Fin d)) (A : V →L[ℝ] (Fin q → ℝ) × P2Vec r) :
    V →L[ℝ] ℝ :=
  (P.Dℓ θ η ω).comp ((ContinuousLinearMap.fst ℝ _ _).comp A) +
    (Dηℓ θ η ω).comp ((ContinuousLinearMap.snd ℝ _ _).comp A)

variable {P}

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

lemma jac_apply_53o (θ : Fin q → ℝ) (η : P2Vec r) (ω : EuclideanSpace ℝ (Fin d))
    (A : V →L[ℝ] (Fin q → ℝ) × P2Vec r) (w : V) :
    P.jac_53o Dηℓ θ η ω A w = P.Dℓ θ η ω (A w).1 + Dηℓ θ η ω (A w).2 := rfl

/-- The pointwise derivative of `v ↦ f_{Φ(v)}(ω)`. -/
theorem NlBetaAssH2_53o.hasFDerivAt_expAff_53o (h : P.NlBetaAssH2_53o Θ Θ' H H' βlo βhi γ γ' D2ℓ Dηℓ c C)
    (Φ0 : (Fin q → ℝ) × P2Vec r) (A : V →L[ℝ] (Fin q → ℝ) × P2Vec r) (v : V)
    (hv : Φ0 + A v ∈ Θ' ×ˢ H') (ω : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun v => Real.exp (P.ℓ (Φ0 + A v).1 (Φ0 + A v).2 ω))
      (Real.exp (P.ℓ (Φ0 + A v).1 (Φ0 + A v).2 ω) • P.jac_53o Dηℓ (Φ0 + A v).1 (Φ0 + A v).2 ω A) v := by
  have hΦ : HasFDerivAt (fun v => Φ0 + A v) A v := A.hasFDerivAt.const_add Φ0
  have hJ := h.jointD _ hv.1 _ hv.2 ω
  have h1 := (hJ.comp v hΦ).exp
  refine h1.congr_fderiv ?_
  congr 1

variable [FiniteDimensional ℝ V]

/-- Measurability of the joint derivative in `ω`. -/
theorem NlBetaAssH2_53o.stronglyMeasurable_jac_53o (h : P.NlBetaAssH2_53o Θ Θ' H H' βlo βhi γ γ' D2ℓ Dηℓ c C)
    {θ : Fin q → ℝ} (hθ : θ ∈ Θ') {η : P2Vec r} (hη : η ∈ H') (A : V →L[ℝ] (Fin q → ℝ) × P2Vec r) :
    StronglyMeasurable fun ω => P.jac_53o Dηℓ θ η ω A := by
  refine stronglyMeasurable_clm_53o fun w => ?_
  have hm : Measurable fun ω => ∑ a, (A w).1 a * P.Dℓ θ η ω (Pi.single a 1) + Dηℓ θ η ω (A w).2 :=
    (Finset.measurable_sum _ fun a _ => measurable_const.mul (P.measD θ η a)).add
      (h.measurable_etaD_53o θ hθ η hη _)
  convert hm using 2 with ω
  rw [jac_apply_53o]
  congr 1
  have hy : (A w).1 = ∑ a, (A w).1 a • (Pi.single a 1 : Fin q → ℝ) := by
    ext i; simp [Pi.single_apply, Finset.sum_apply]
  conv_lhs => rw [hy]
  simp [map_sum, smul_eq_mul]

/-- The norm of the joint derivative on `Θ' × H'`. -/
theorem NlBetaAssH2_53o.norm_jac_le_53o (h : P.NlBetaAssH2_53o Θ Θ' H H' βlo βhi γ γ' D2ℓ Dηℓ c C)
    {θ : Fin q → ℝ} (hθ : θ ∈ Θ') {η : P2Vec r} (hη : η ∈ H') (A : V →L[ℝ] (Fin q → ℝ) × P2Vec r)
    (ω : EuclideanSpace ℝ (Fin d)) :
    ‖P.jac_53o Dηℓ θ η ω A‖ ≤ (q * (C + 2) + C) * (1 + Real.log (1 + ‖ω‖)) * ‖A‖ := by
  have hC := h.base.C_nonneg_52m
  have hl : 0 ≤ Real.log (1 + ‖ω‖) := Real.log_nonneg (by linarith [norm_nonneg ω])
  have h1 := h.base.norm_Dℓ_le_53o θ hθ η hη ω
  have h2 : ‖Dηℓ θ η ω‖ ≤ C * (1 + Real.log (1 + ‖ω‖)) := by
    refine (h.etaD_le θ hθ η hη ω).trans (mul_le_mul_of_nonneg_left ?_ hC)
    have hw := wP_le_one (show (0 : ℝ) ≤ γ' by
      obtain ⟨Cη, RH, hN⟩ := h.base.nuis
      have := hN.gt; have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith) ω
    linarith
  have hf : ‖(ContinuousLinearMap.fst ℝ (Fin q → ℝ) (P2Vec r)).comp A‖ ≤ ‖A‖ :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans (by
      have := ContinuousLinearMap.norm_fst_le ℝ (Fin q → ℝ) (P2Vec r)
      nlinarith [norm_nonneg A])
  have hs : ‖(ContinuousLinearMap.snd ℝ (Fin q → ℝ) (P2Vec r)).comp A‖ ≤ ‖A‖ :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans (by
      have := ContinuousLinearMap.norm_snd_le ℝ (Fin q → ℝ) (P2Vec r)
      nlinarith [norm_nonneg A])
  unfold jac_53o
  refine (norm_add_le _ _).trans ?_
  have e1 := (ContinuousLinearMap.opNorm_comp_le (P.Dℓ θ η ω)
    ((ContinuousLinearMap.fst ℝ (Fin q → ℝ) (P2Vec r)).comp A))
  have e2 := (ContinuousLinearMap.opNorm_comp_le (Dηℓ θ η ω)
    ((ContinuousLinearMap.snd ℝ (Fin q → ℝ) (P2Vec r)).comp A))
  have e1' := e1.trans (mul_le_mul h1 hf (norm_nonneg _) (by positivity))
  have e2' := e2.trans (mul_le_mul h2 hs (norm_nonneg _) (by positivity))
  nlinarith [norm_nonneg A]

/-- `f_{ϑ,η}(ω) ≤ C(1+|ω|)^{-2β₋}` on `Θ' × H'`. -/
theorem NlBetaAss_52m.exp_le_lo_53o (h : P.NlBetaAss_52m Θ Θ' H H' βlo βhi γ γ' D2ℓ c C)
    {θ : Fin q → ℝ} (hθ : θ ∈ Θ') {η : P2Vec r} (hη : η ∈ H') (ω : EuclideanSpace ℝ (Fin d)) :
    Real.exp (P.ℓ θ η ω) ≤ C * (1 + ‖ω‖) ^ (-(2 * βlo)) := by
  have hC := h.C_nonneg_52m
  refine (h.twoSided θ hθ η hη ω).2.trans (mul_le_mul_of_nonneg_left ?_ hC)
  exact Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg ω]) (by linarith [(h.βrange θ hθ).1])

set_option maxHeartbeats 4000000 in
/-- **Dominated differentiation of a spectral entry in the parameters**: for `Φ(v) = Φ₀ + Av`, `Φ(v₀) ∈ Θ' × H'`,
`v ↦ ∫cos⟨ω,y⟩f_{Φ(v)}(ω)dω` has derivative `∫cos⟨ω,y⟩f_{Φ(v₀)}(ω)·J_{Φ(v₀)}(ω)∘A dω` at `v₀`. -/
theorem NlBetaAssH2_53o.hasFDerivAt_specInt_53o (h : P.NlBetaAssH2_53o Θ Θ' H H' βlo βhi γ γ' D2ℓ Dηℓ c C)
    (Φ0 : (Fin q → ℝ) × P2Vec r) (A : V →L[ℝ] (Fin q → ℝ) × P2Vec r) {v0 : V}
    (hv0 : Φ0 + A v0 ∈ Θ' ×ˢ H') (y : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun v => ∫ ω, Real.cos ⟪ω, y⟫_ℝ * Real.exp (P.ℓ (Φ0 + A v).1 (Φ0 + A v).2 ω))
      (∫ ω, (Real.cos ⟪ω, y⟫_ℝ * Real.exp (P.ℓ (Φ0 + A v0).1 (Φ0 + A v0).2 ω)) •
        P.jac_53o Dηℓ (Φ0 + A v0).1 (Φ0 + A v0).2 ω A) v0 := by
  have hC := h.base.C_nonneg_52m
  set S := (fun v => Φ0 + A v) ⁻¹' (Θ' ×ˢ H') with hSdef
  have hSo : IsOpen S :=
    (h.base.isOpen'.prod h.isOpenH).preimage (continuous_const.add A.continuous)
  have hS : S ∈ 𝓝 v0 := hSo.mem_nhds hv0
  have hcy : Continuous fun ω : EuclideanSpace ℝ (Fin d) => Real.cos ⟪ω, y⟫_ℝ := continuous_cos_inner y
  set Kj := (q * (C + 2) + C) * ‖A‖ with hKj
  have hKj0 : 0 ≤ Kj := by positivity
  have hdfin : (d : ℝ) < 2 * βlo := h.base.βlo_gt
  have hbi : Integrable (fun ω : EuclideanSpace ℝ (Fin d) =>
      (1 + Real.log (1 + ‖ω‖)) ^ 1 * (1 + ‖ω‖) ^ (-(2 * βlo))) := integrable_logPow_mul 1 hdfin
  have hbound : ∀ v ∈ S, ∀ ω : EuclideanSpace ℝ (Fin d),
      ‖(Real.cos ⟪ω, y⟫_ℝ * Real.exp (P.ℓ (Φ0 + A v).1 (Φ0 + A v).2 ω)) •
        P.jac_53o Dηℓ (Φ0 + A v).1 (Φ0 + A v).2 ω A‖ ≤
        C * Kj * ((1 + Real.log (1 + ‖ω‖)) ^ 1 * (1 + ‖ω‖) ^ (-(2 * βlo))) := fun v hv ω => by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have he := h.base.exp_le_lo_53o hv.1 hv.2 ω
    have hj := h.norm_jac_le_53o hv.1 hv.2 A ω
    have hc1 := Real.abs_cos_le_one ⟪ω, y⟫_ℝ
    have hl : 0 ≤ 1 + Real.log (1 + ‖ω‖) := by
      have := Real.log_nonneg (by linarith [norm_nonneg ω] : (1 : ℝ) ≤ 1 + ‖ω‖); linarith
    calc |Real.cos ⟪ω, y⟫_ℝ| * Real.exp (P.ℓ (Φ0 + A v).1 (Φ0 + A v).2 ω) *
          ‖P.jac_53o Dηℓ (Φ0 + A v).1 (Φ0 + A v).2 ω A‖
        ≤ 1 * (C * (1 + ‖ω‖) ^ (-(2 * βlo))) * ((q * (C + 2) + C) * (1 + Real.log (1 + ‖ω‖)) * ‖A‖) :=
          mul_le_mul (mul_le_mul hc1 he (Real.exp_pos _).le zero_le_one) hj (norm_nonneg _) (by positivity)
      _ = C * Kj * ((1 + Real.log (1 + ‖ω‖)) ^ 1 * (1 + ‖ω‖) ^ (-(2 * βlo))) := by rw [hKj]; ring
  have hFint : Integrable fun ω : EuclideanSpace ℝ (Fin d) =>
      Real.cos ⟪ω, y⟫_ℝ * Real.exp (P.ℓ (Φ0 + A v0).1 (Φ0 + A v0).2 ω) := by
    have hwi : Integrable fun ω : EuclideanSpace ℝ (Fin d) => (1 + ‖ω‖) ^ (-(2 * βlo)) :=
      integrable_one_add_norm (by rw [finrank_euclideanSpace_fin]; exact hdfin)
    refine (hwi.const_mul C).mono' (hcy.measurable.mul (P.meas _ _).exp).aestronglyMeasurable
      (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc |Real.cos ⟪ω, y⟫_ℝ| * Real.exp (P.ℓ (Φ0 + A v0).1 (Φ0 + A v0).2 ω) ≤
        1 * (C * (1 + ‖ω‖) ^ (-(2 * βlo))) :=
          mul_le_mul (Real.abs_cos_le_one _) (h.base.exp_le_lo_53o hv0.1 hv0.2 ω) (Real.exp_pos _).le zero_le_one
      _ = C * (1 + ‖ω‖) ^ (-(2 * βlo)) := one_mul _
  have hF'meas : AEStronglyMeasurable (fun ω => (Real.cos ⟪ω, y⟫_ℝ *
      Real.exp (P.ℓ (Φ0 + A v0).1 (Φ0 + A v0).2 ω)) • P.jac_53o Dηℓ (Φ0 + A v0).1 (Φ0 + A v0).2 ω A) volume :=
    ((hcy.measurable.mul (P.meas _ _).exp).stronglyMeasurable.smul
      (h.stronglyMeasurable_jac_53o hv0.1 hv0.2 A)).aestronglyMeasurable
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun v ω => Real.cos ⟪ω, y⟫_ℝ * Real.exp (P.ℓ (Φ0 + A v).1 (Φ0 + A v).2 ω))
    (F' := fun v ω => (Real.cos ⟪ω, y⟫_ℝ * Real.exp (P.ℓ (Φ0 + A v).1 (Φ0 + A v).2 ω)) •
      P.jac_53o Dηℓ (Φ0 + A v).1 (Φ0 + A v).2 ω A) (bound := fun ω =>
      C * Kj * ((1 + Real.log (1 + ‖ω‖)) ^ 1 * (1 + ‖ω‖) ^ (-(2 * βlo)))) hS ?_ hFint
    hF'meas (ae_of_all _ fun ω v hv => hbound v hv ω) (hbi.const_mul _)
    (ae_of_all _ fun ω v hv => ?_)
  · exact Eventually.of_forall fun v => (hcy.measurable.mul (P.meas _ _).exp).aestronglyMeasurable
  · have := (h.hasFDerivAt_expAff_53o Φ0 A v hv ω).const_mul (Real.cos ⟪ω, y⟫_ℝ)
    refine this.congr_fderiv ?_
    rw [smul_smul]


set_option maxHeartbeats 4000000 in
/-- **The derivative of a spectral entry is continuous in the parameter** on `Φ⁻¹(Θ' × H')` (dominated
convergence; pointwise continuity from the joint continuity of `∂_ϑℓ`, `∂_ηℓ` and of `ℓ`). -/
theorem NlBetaAssH2_53o.continuousOn_specIntDer_53o (h : P.NlBetaAssH2_53o Θ Θ' H H' βlo βhi γ γ' D2ℓ Dηℓ c C)
    (Φ0 : (Fin q → ℝ) × P2Vec r) (A : V →L[ℝ] (Fin q → ℝ) × P2Vec r) (y : EuclideanSpace ℝ (Fin d)) :
    ContinuousOn (fun v => ∫ ω, (Real.cos ⟪ω, y⟫_ℝ * Real.exp (P.ℓ (Φ0 + A v).1 (Φ0 + A v).2 ω)) •
        P.jac_53o Dηℓ (Φ0 + A v).1 (Φ0 + A v).2 ω A) ((fun v => Φ0 + A v) ⁻¹' (Θ' ×ˢ H')) := by
  have hC := h.base.C_nonneg_52m
  set S := (fun v => Φ0 + A v) ⁻¹' (Θ' ×ˢ H') with hSdef
  have hcy : Continuous fun ω : EuclideanSpace ℝ (Fin d) => Real.cos ⟪ω, y⟫_ℝ := continuous_cos_inner y
  set Kj := (q * (C + 2) + C) * ‖A‖ with hKj
  have hdfin : (d : ℝ) < 2 * βlo := h.base.βlo_gt
  have hbi : Integrable (fun ω : EuclideanSpace ℝ (Fin d) =>
      (1 + Real.log (1 + ‖ω‖)) ^ 1 * (1 + ‖ω‖) ^ (-(2 * βlo))) := integrable_logPow_mul 1 hdfin
  have hbound : ∀ v ∈ S, ∀ ω : EuclideanSpace ℝ (Fin d),
      ‖(Real.cos ⟪ω, y⟫_ℝ * Real.exp (P.ℓ (Φ0 + A v).1 (Φ0 + A v).2 ω)) •
        P.jac_53o Dηℓ (Φ0 + A v).1 (Φ0 + A v).2 ω A‖ ≤
        C * Kj * ((1 + Real.log (1 + ‖ω‖)) ^ 1 * (1 + ‖ω‖) ^ (-(2 * βlo))) := fun v hv ω => by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have he := h.base.exp_le_lo_53o hv.1 hv.2 ω
    have hj := h.norm_jac_le_53o hv.1 hv.2 A ω
    have hc1 := Real.abs_cos_le_one ⟪ω, y⟫_ℝ
    have hl : 0 ≤ 1 + Real.log (1 + ‖ω‖) := by
      have := Real.log_nonneg (by linarith [norm_nonneg ω] : (1 : ℝ) ≤ 1 + ‖ω‖); linarith
    calc |Real.cos ⟪ω, y⟫_ℝ| * Real.exp (P.ℓ (Φ0 + A v).1 (Φ0 + A v).2 ω) *
          ‖P.jac_53o Dηℓ (Φ0 + A v).1 (Φ0 + A v).2 ω A‖
        ≤ 1 * (C * (1 + ‖ω‖) ^ (-(2 * βlo))) * ((q * (C + 2) + C) * (1 + Real.log (1 + ‖ω‖)) * ‖A‖) :=
          mul_le_mul (mul_le_mul hc1 he (Real.exp_pos _).le zero_le_one) hj (norm_nonneg _) (by positivity)
      _ = C * Kj * ((1 + Real.log (1 + ‖ω‖)) ^ 1 * (1 + ‖ω‖) ^ (-(2 * βlo))) := by rw [hKj]; ring
  have hΦc : Continuous fun v => Φ0 + A v := continuous_const.add A.continuous
  have hmaps : MapsTo (fun v => Φ0 + A v) S (Θ' ×ˢ H') := fun v hv => hv
  refine continuousOn_of_dominated
    (F := fun v ω => (Real.cos ⟪ω, y⟫_ℝ * Real.exp (P.ℓ (Φ0 + A v).1 (Φ0 + A v).2 ω)) •
      P.jac_53o Dηℓ (Φ0 + A v).1 (Φ0 + A v).2 ω A)
    (bound := fun ω => C * Kj * ((1 + Real.log (1 + ‖ω‖)) ^ 1 * (1 + ‖ω‖) ^ (-(2 * βlo))))
    (fun v hv => ((hcy.measurable.mul (P.meas _ _).exp).stronglyMeasurable.smul
      (h.stronglyMeasurable_jac_53o hv.1 hv.2 A)).aestronglyMeasurable)
    (fun v hv => ae_of_all _ fun ω => hbound v hv ω) (hbi.const_mul _) (ae_of_all _ fun ω => ?_)
  -- pointwise continuity
  have h1 : ContinuousOn (fun v => Real.cos ⟪ω, y⟫_ℝ * Real.exp (P.ℓ (Φ0 + A v).1 (Φ0 + A v).2 ω)) S :=
    fun v hv => ((h.hasFDerivAt_expAff_53o Φ0 A v hv ω).continuousAt.const_mul _).continuousWithinAt
  have h2 : ContinuousOn (fun v => P.Dℓ (Φ0 + A v).1 (Φ0 + A v).2 ω) S :=
    (h.contD ω).comp hΦc.continuousOn hmaps
  have h3 : ContinuousOn (fun v => Dηℓ (Φ0 + A v).1 (Φ0 + A v).2 ω) S :=
    (h.contDη ω).comp hΦc.continuousOn hmaps
  have h4 : ContinuousOn (fun v => P.jac_53o Dηℓ (Φ0 + A v).1 (Φ0 + A v).2 ω A) S :=
    (h2.clm_comp continuousOn_const).add (h3.clm_comp continuousOn_const)
  exact h1.smul h4


variable (P)

/-- **The affine parametrisation of the noisy model in `(u, p)`**: `(u, p) ↦ (ϑ(n,u) − ϑ₀, L_H p)`, so that
`(ϑ₀, η₀) + affUP(u,p) = (ϑ(n,u), η₀ + L_H p)`. -/
def affUP_53o (L : ℕ → ℝ) (Δ : ℕ → Fin (q + 1) → ℝ) (n : ℕ) {r' : ℕ}
    (Lp : EuclideanSpace ℝ (Fin r') →L[ℝ] P2Vec r) :
    ((Fin (q + 1) → ℝ) × EuclideanSpace ℝ (Fin r')) →L[ℝ] (Fin q → ℝ) × P2Vec r :=
  ((P.cclm (L n) (jetΔ Δ n)).comp ((jetRest q).comp (ContinuousLinearMap.fst ℝ _ _))).prod
    (Lp.comp (ContinuousLinearMap.snd ℝ _ _))

variable {P}

lemma affUP_fst_53o (L : ℕ → ℝ) (Δ : ℕ → Fin (q + 1) → ℝ) (n : ℕ) {r' : ℕ}
    (Lp : EuclideanSpace ℝ (Fin r') →L[ℝ] P2Vec r) (z : (Fin (q + 1) → ℝ) × EuclideanSpace ℝ (Fin r')) :
    ((P.ϑ0, P.η0) + P.affUP_53o L Δ n Lp z).1 = P.cpt L Δ n (WithLp.toLp 2 z.1) := by
  rw [P.cpt_toLp_52m]; rfl

lemma affUP_snd_53o (L : ℕ → ℝ) (Δ : ℕ → Fin (q + 1) → ℝ) (n : ℕ) {r' : ℕ}
    (Lp : EuclideanSpace ℝ (Fin r') →L[ℝ] P2Vec r) (z : (Fin (q + 1) → ℝ) × EuclideanSpace ℝ (Fin r')) :
    ((P.ϑ0, P.η0) + P.affUP_53o L Δ n Lp z).2 = Lp z.2 + P.η0 := by
  show P.η0 + Lp z.2 = _
  exact add_comm _ _

/-- The entries of `Σₙ(u, η₀ + L_H p)` as spectral integrals plus the noise. -/
lemma sigEntry_eq_53o (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (Δ : ℕ → Fin (q + 1) → ℝ) (hΔ : ∀ n a, 0 < Δ n a) (σ0sq : ℝ) (hσ : 0 < σ0sq) (n : ℕ) {r' : ℕ}
    (Lp : EuclideanSpace ℝ (Fin r') →L[ℝ] P2Vec r) (j k : Fin (K n)) :
    (fun z : (Fin (q + 1) → ℝ) × EuclideanSpace ℝ (Fin r') =>
      (P.noisyCov L K xd Δ hΔ σ0sq hσ).Sig n (WithLp.toLp 2 z.1) (Lp z.2 + P.η0) j k) =
    fun z => (∫ ω, Real.cos ⟪ω, xd n j - xd n k⟫_ℝ *
        Real.exp (P.ℓ ((P.ϑ0, P.η0) + P.affUP_53o L Δ n Lp z).1 ((P.ϑ0, P.η0) + P.affUP_53o L Δ n Lp z).2 ω)) +
      σ0sq * Real.exp (Δ n (Fin.last q) * z.1 (Fin.last q) / σ0sq) * (1 : Matrix (Fin (K n)) (Fin (K n)) ℝ) j k := by
  funext z
  rw [affUP_fst_53o, affUP_snd_53o]
  rfl


/-- **`Σₙ` is differentiable jointly in `(u, p)`** at every `(u,p)` with `(ϑ(n,u), η₀ + L_H p) ∈ Θ' × H'`. -/
theorem NlBetaAssH2_53o.sigEntry_differentiableAt_53o
    (h : P.NlBetaAssH2_53o Θ Θ' H H' βlo βhi γ γ' D2ℓ Dηℓ c C)
    (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (Δ : ℕ → Fin (q + 1) → ℝ) (hΔ : ∀ n a, 0 < Δ n a) (σ0sq : ℝ) (hσ : 0 < σ0sq) (n : ℕ) {r' : ℕ}
    (Lp : EuclideanSpace ℝ (Fin r') →L[ℝ] P2Vec r) (j k : Fin (K n))
    {z0 : (Fin (q + 1) → ℝ) × EuclideanSpace ℝ (Fin r')}
    (hz0 : (P.ϑ0, P.η0) + P.affUP_53o L Δ n Lp z0 ∈ Θ' ×ˢ H') :
    DifferentiableAt ℝ (fun z : (Fin (q + 1) → ℝ) × EuclideanSpace ℝ (Fin r') =>
      (P.noisyCov L K xd Δ hΔ σ0sq hσ).Sig n (WithLp.toLp 2 z.1) (Lp z.2 + P.η0) j k) z0 := by
  rw [sigEntry_eq_53o]
  refine DifferentiableAt.add (h.hasFDerivAt_specInt_53o (P.ϑ0, P.η0) _ hz0 _).differentiableAt ?_
  fun_prop

/-- **`Σₙ` is `C¹` jointly in `(u, p)`**: the derivative of each entry is continuous on the preimage of
`Θ' × H'` (general-family form of `affSig_C1_52j`). -/
theorem NlBetaAssH2_53o.continuousOn_fderiv_sigEntry_53o
    (h : P.NlBetaAssH2_53o Θ Θ' H H' βlo βhi γ γ' D2ℓ Dηℓ c C)
    (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (Δ : ℕ → Fin (q + 1) → ℝ) (hΔ : ∀ n a, 0 < Δ n a) (σ0sq : ℝ) (hσ : 0 < σ0sq) (n : ℕ) {r' : ℕ}
    (Lp : EuclideanSpace ℝ (Fin r') →L[ℝ] P2Vec r) (j k : Fin (K n)) :
    ContinuousOn (fun z0 => fderiv ℝ (fun z : (Fin (q + 1) → ℝ) × EuclideanSpace ℝ (Fin r') =>
      (P.noisyCov L K xd Δ hΔ σ0sq hσ).Sig n (WithLp.toLp 2 z.1) (Lp z.2 + P.η0) j k) z0)
      ((fun z => (P.ϑ0, P.η0) + P.affUP_53o L Δ n Lp z) ⁻¹' (Θ' ×ˢ H')) := by
  rw [sigEntry_eq_53o]
  set A := P.affUP_53o L Δ n Lp
  set g : (Fin (q + 1) → ℝ) × EuclideanSpace ℝ (Fin r') → ℝ :=
    fun z => σ0sq * Real.exp (Δ n (Fin.last q) * z.1 (Fin.last q) / σ0sq) *
      (1 : Matrix (Fin (K n)) (Fin (K n)) ℝ) j k with hg
  have hgC : ContDiff ℝ 1 g := by
    simp only [hg]
    fun_prop
  have hgd : ∀ z, DifferentiableAt ℝ g z := fun z => (hgC.differentiable one_ne_zero) z
  have hfd : ∀ z0 ∈ (fun z => (P.ϑ0, P.η0) + A z) ⁻¹' (Θ' ×ˢ H'),
      fderiv ℝ (fun z => (∫ ω, Real.cos ⟪ω, xd n j - xd n k⟫_ℝ *
        Real.exp (P.ℓ ((P.ϑ0, P.η0) + A z).1 ((P.ϑ0, P.η0) + A z).2 ω)) + g z) z0 =
      (∫ ω, (Real.cos ⟪ω, xd n j - xd n k⟫_ℝ * Real.exp (P.ℓ ((P.ϑ0, P.η0) + A z0).1 ((P.ϑ0, P.η0) + A z0).2 ω)) •
        P.jac_53o Dηℓ ((P.ϑ0, P.η0) + A z0).1 ((P.ϑ0, P.η0) + A z0).2 ω A) + fderiv ℝ g z0 := fun z0 hz0 =>
    ((h.hasFDerivAt_specInt_53o (P.ϑ0, P.η0) A hz0 _).add (hgd z0).hasFDerivAt).fderiv
  refine ContinuousOn.congr ?_ hfd
  exact (h.continuousOn_specIntDer_53o (P.ϑ0, P.η0) A _).add
    ((hgC.continuous_fderiv one_ne_zero).continuousOn)


/-- `|e^y − 1| ≤ e^{|y|}|y|`. -/
lemma abs_exp_sub_one_le_53o (y : ℝ) : |Real.exp y - 1| ≤ Real.exp |y| * |y| := by
  rcases le_total 0 y with hy0 | hy0
  · rw [abs_of_nonneg hy0, abs_of_nonneg (by linarith [Real.add_one_le_exp y])]
    have h2 := Real.add_one_le_exp (-y)
    rw [Real.exp_neg] at h2
    have hey := Real.exp_pos y
    have : Real.exp y * (1 - y) ≤ 1 := by
      have := mul_le_mul_of_nonneg_left h2 hey.le
      rw [mul_inv_cancel₀ hey.ne'] at this
      nlinarith
    nlinarith
  · rw [abs_of_nonpos hy0, abs_of_nonpos (by linarith [Real.exp_le_one_iff.2 hy0])]
    have h2 := Real.add_one_le_exp y
    have : 1 ≤ Real.exp (-y) := Real.one_le_exp (by linarith)
    nlinarith

set_option maxHeartbeats 4000000 in
/-- **The cross term of the `u`-derivative at `η`**: the symbol `∂_ϑℓ(ϑ,η₀)·y·(f_{ϑ,η} − f_{ϑ,η₀})` (the second
comparison term of `∂_uΣₙ(u,η) − ∂_uΣₙ(u,η₀)`; the first is `hderMixed_53o`) has
`tr(Σ₀⁻¹Σ[·]Σ₀⁻¹Σ[·]) ≤ ‖y‖² C_*` for `ϑ ∈ Θ'`, `|β − β₀| ≤ (2γ'−d)/16`, `η ∈ H'` (the log factor of the score is
absorbed by `w_{γ'}(1+|ω|)^{δ} = w_{γ'−δ}`, `2(γ'−δ) > d`). -/
theorem NlBetaAssH2_53o.hderCross_53o (h : P.NlBetaAssH2_53o Θ Θ' H H' βlo βhi γ γ' D2ℓ Dηℓ c C)
    (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (Δ : ℕ → Fin (q + 1) → ℝ)
    (hΔ : ∀ n a, 0 < Δ n a) (σ0sq : ℝ) (hσ : 0 < σ0sq)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hxD : ∀ n j, xd n j ∈ D) :
    ∃ Cst : ℝ, 0 ≤ Cst ∧ ∀ n : ℕ, ∀ θ ∈ Θ', |θ P.iβ - P.β0| ≤ (2 * γ' - d) / 16 → ∀ η ∈ H', ∀ y : Fin q → ℝ,
      (((P.noisyCov L K xd Δ hΔ σ0sq hσ).Sig n 0 P.η0)⁻¹ *
        specCov volume ((P.noisyCov L K xd Δ hΔ σ0sq hσ).x n)
          (fun ω => P.Dℓ θ P.η0 ω y * (Real.exp (P.ℓ θ η ω) - Real.exp (P.ℓ θ P.η0 ω))) *
        ((P.noisyCov L K xd Δ hΔ σ0sq hσ).Sig n 0 P.η0)⁻¹ *
        specCov volume ((P.noisyCov L K xd Δ hΔ σ0sq hσ).x n)
          (fun ω => P.Dℓ θ P.η0 ω y * (Real.exp (P.ℓ θ η ω) - Real.exp (P.ℓ θ P.η0 ω)))).trace
        ≤ ‖y‖ ^ 2 * Cst := by
  obtain ⟨Cη, RH', hN⟩ := h.base.nuis
  have hγ : (d : ℝ) < 2 * γ' := hN.gt
  have hC := h.base.C_nonneg_52m
  set δ := min ((2 * γ' - d) / 4) 1 with hδ
  have hδ0 : 0 < δ := lt_min (by linarith) one_pos
  have hδ1 : δ ≤ 1 := min_le_right _ _
  have hδ2 : δ ≤ (2 * γ' - d) / 4 := min_le_left _ _
  set γ'' := γ' - δ with hγ''
  have hγ''d : (d : ℝ) < 2 * γ'' := by rw [hγ'']; linarith
  obtain ⟨Cst, hCst, hT⟩ := h.base.hsEnv_53o hγ''d L K xd Δ hΔ σ0sq hσ hD hxD
  obtain ⟨RH, hdec⟩ := h.toH_53o.etaDecay_53m
  set B0 := max (C * RH) 0 with hB0
  have hB00 : 0 ≤ B0 := le_max_right _ _
  set Kc := q * (C + 2) * (Real.exp B0 * B0) * (2 / δ) with hKc
  have hKc0 : 0 ≤ Kc := by positivity
  have hη0' : P.η0 ∈ H' := hN.sub h.base.η0mem
  refine ⟨Kc ^ 2 * Cst, by positivity, fun n θ hθ hβ η hη y => ?_⟩
  have hβ' : |θ P.iβ - P.β0| ≤ (2 * γ'' - d) / 8 := by
    refine hβ.trans ?_; rw [hγ'']; linarith
  have hmeasD : Measurable fun ω => P.Dℓ θ P.η0 ω y := by
    have e : (fun ω => P.Dℓ θ P.η0 ω y) = fun ω => ∑ a, y a * P.Dℓ θ P.η0 ω (Pi.single a 1) := by
      funext ω
      have hy : y = ∑ a, y a • (Pi.single a 1 : Fin q → ℝ) := by
        ext i; simp [Pi.single_apply, Finset.sum_apply]
      conv_lhs => rw [hy]
      simp [map_sum, smul_eq_mul]
    rw [e]
    exact Finset.measurable_sum _ fun a _ => measurable_const.mul (P.measD θ P.η0 a)
  have hT' := hT n θ hθ hβ' P.η0 hη0' (Kc * ‖y‖) (by positivity)
    (fun ω => P.Dℓ θ P.η0 ω y * (Real.exp (P.ℓ θ η ω) - Real.exp (P.ℓ θ P.η0 ω)))
    (hmeasD.mul (((P.meas θ η).exp).sub ((P.meas θ P.η0).exp))) (fun ω => ?_)
  · calc _ ≤ (Kc * ‖y‖) ^ 2 * Cst := hT'
      _ = ‖y‖ ^ 2 * (Kc ^ 2 * Cst) := by ring
  -- the pointwise bound
  set x := ‖ω‖
  have hx : 0 ≤ x := norm_nonneg ω
  have hx1 : 0 < 1 + x := by linarith
  have hl : 0 ≤ Real.log (1 + x) := Real.log_nonneg (by linarith)
  have hγ0 : 0 ≤ γ' := by have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith
  have hw0 : 0 ≤ GaussianLean.R1.wP γ' ω := wP_nonneg_53o γ' ω
  have hw1 : GaussianLean.R1.wP γ' ω ≤ 1 := wP_le_one hγ0 ω
  -- the score
  have hs : |P.Dℓ θ P.η0 ω y| ≤ q * ((C + 2) * (1 + Real.log (1 + x))) * ‖y‖ := by
    rw [← Real.norm_eq_abs]
    exact ((P.Dℓ θ P.η0 ω).le_opNorm y).trans
      (mul_le_mul_of_nonneg_right (h.base.norm_Dℓ_le_53o θ hθ P.η0 hη0' ω) (norm_nonneg y))
  -- the density difference
  set z := P.ℓ θ η ω - P.ℓ θ P.η0 ω with hz
  have hzb : |z| ≤ B0 * GaussianLean.R1.wP γ' ω :=
    (hdec θ hθ η hη ω).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hw0)
  have hz1 : |z| ≤ B0 := hzb.trans (mul_le_of_le_one_right hB00 hw1)
  have hdiff : |Real.exp (P.ℓ θ η ω) - Real.exp (P.ℓ θ P.η0 ω)| ≤
      Real.exp B0 * (B0 * GaussianLean.R1.wP γ' ω) * Real.exp (P.ℓ θ P.η0 ω) := by
    have e : Real.exp (P.ℓ θ η ω) - Real.exp (P.ℓ θ P.η0 ω) = (Real.exp z - 1) * Real.exp (P.ℓ θ P.η0 ω) := by
      rw [hz, Real.exp_sub]; field_simp [(Real.exp_pos (P.ℓ θ P.η0 ω)).ne']
    rw [e, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_right ((abs_exp_sub_one_le_53o z).trans
      (mul_le_mul (Real.exp_le_exp.2 hz1) hzb (abs_nonneg _) (Real.exp_pos _).le)) (Real.exp_pos _).le
  -- the log factor
  have hlog : (1 + Real.log (1 + x)) * GaussianLean.R1.wP γ' ω ≤ 2 / δ * GaussianLean.R1.wP γ'' ω := by
    have h1 : Real.log (1 + x) ≤ (1 + x) ^ δ / δ := Real.log_le_rpow_div hx1.le hδ0
    have h2 : (1 : ℝ) ≤ (1 + x) ^ δ := Real.one_le_rpow (by linarith) hδ0.le
    have h3 : (1 : ℝ) ≤ (1 + x) ^ δ / δ := by
      rw [le_div_iff₀ hδ0]; nlinarith
    have hww : (1 + x) ^ δ * GaussianLean.R1.wP γ' ω = GaussianLean.R1.wP γ'' ω := by
      unfold GaussianLean.R1.wP
      rw [← Real.rpow_add hx1, hγ'']; congr 1; ring
    calc (1 + Real.log (1 + x)) * GaussianLean.R1.wP γ' ω ≤ (2 * ((1 + x) ^ δ / δ)) * GaussianLean.R1.wP γ' ω :=
          mul_le_mul_of_nonneg_right (by linarith) hw0
      _ = 2 / δ * ((1 + x) ^ δ * GaussianLean.R1.wP γ' ω) := by ring
      _ = 2 / δ * GaussianLean.R1.wP γ'' ω := by rw [hww]
  rw [abs_mul]
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  calc |P.Dℓ θ P.η0 ω y| * |Real.exp (P.ℓ θ η ω) - Real.exp (P.ℓ θ P.η0 ω)|
      ≤ (q * ((C + 2) * (1 + Real.log (1 + x))) * ‖y‖) *
          (Real.exp B0 * (B0 * GaussianLean.R1.wP γ' ω) * Real.exp (P.ℓ θ P.η0 ω)) :=
        mul_le_mul hs hdiff (abs_nonneg _) (by positivity)
    _ = q * (C + 2) * (Real.exp B0 * B0) * ‖y‖ * ((1 + Real.log (1 + x)) * GaussianLean.R1.wP γ' ω) *
          Real.exp (P.ℓ θ P.η0 ω) := by ring
    _ ≤ q * (C + 2) * (Real.exp B0 * B0) * ‖y‖ * (2 / δ * GaussianLean.R1.wP γ'' ω) *
          Real.exp (P.ℓ θ P.η0 ω) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog (by positivity)) (Real.exp_pos _).le
    _ = Kc * ‖y‖ * GaussianLean.R1.wP γ'' ω * Real.exp (P.ℓ θ P.η0 ω) := by rw [hKc]; ring


/-- A score applied to `y` is the combination of the coordinate scores. -/
lemma Dℓ_apply_eq_sum_53o (θ : Fin q → ℝ) (η : P2Vec r) (ω : EuclideanSpace ℝ (Fin d)) (y : Fin q → ℝ) :
    P.Dℓ θ η ω y = ∑ a, y a * P.Dℓ θ η ω (Pi.single a 1) := by
  have hy : y = ∑ a, y a • (Pi.single a 1 : Fin q → ℝ) := by
    ext i; simp [Pi.single_apply, Finset.sum_apply]
  conv_lhs => rw [hy]
  simp [map_sum, smul_eq_mul]

/-- **The mixed comparison bound in a general direction**: the symbol `(∂_ϑℓ(ϑ,η) − ∂_ϑℓ(ϑ,η₀))·y·f_{ϑ,η}` has
`tr(Σ₀⁻¹Σ[·]Σ₀⁻¹Σ[·]) ≤ (C R_H ∑ₐ|yₐ|)² C_*` for `ϑ ∈ Θ'`, `|β − β₀| ≤ (2γ'−d)/8`, `η ∈ H'`. -/
theorem NlBetaAssH2_53o.hderMixedDir_53o (h : P.NlBetaAssH2_53o Θ Θ' H H' βlo βhi γ γ' D2ℓ Dηℓ c C)
    (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (Δ : ℕ → Fin (q + 1) → ℝ)
    (hΔ : ∀ n a, 0 < Δ n a) (σ0sq : ℝ) (hσ : 0 < σ0sq)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hxD : ∀ n j, xd n j ∈ D) :
    ∃ Cst RH : ℝ, 0 ≤ Cst ∧ 0 ≤ RH ∧ ∀ n : ℕ, ∀ θ ∈ Θ', |θ P.iβ - P.β0| ≤ (2 * γ' - d) / 8 → ∀ η ∈ H',
      ∀ y : Fin q → ℝ,
      (((P.noisyCov L K xd Δ hΔ σ0sq hσ).Sig n 0 P.η0)⁻¹ *
        specCov volume ((P.noisyCov L K xd Δ hΔ σ0sq hσ).x n)
          (fun ω => (P.Dℓ θ η ω y - P.Dℓ θ P.η0 ω y) * Real.exp (P.ℓ θ η ω)) *
        ((P.noisyCov L K xd Δ hΔ σ0sq hσ).Sig n 0 P.η0)⁻¹ *
        specCov volume ((P.noisyCov L K xd Δ hΔ σ0sq hσ).x n)
          (fun ω => (P.Dℓ θ η ω y - P.Dℓ θ P.η0 ω y) * Real.exp (P.ℓ θ η ω))).trace
        ≤ (C * RH * ∑ a, |y a|) ^ 2 * Cst := by
  obtain ⟨Cη, RH', hN⟩ := h.base.nuis
  obtain ⟨Cst, hCst, hT⟩ := h.base.hsEnv_53o hN.gt L K xd Δ hΔ σ0sq hσ hD hxD
  obtain ⟨RH, hRH, hmix⟩ := h.mixedDecay_53o
  refine ⟨Cst, RH, hCst, hRH, fun n θ hθ hβ η hη y => ?_⟩
  have hC0 : 0 ≤ C := h.base.C_nonneg_52m
  have hmeas : ∀ η', Measurable fun ω => P.Dℓ θ η' ω y := fun η' => by
    have e : (fun ω => P.Dℓ θ η' ω y) = fun ω => ∑ a, y a * P.Dℓ θ η' ω (Pi.single a 1) :=
      funext fun ω => Dℓ_apply_eq_sum_53o θ η' ω y
    rw [e]
    exact Finset.measurable_sum _ fun a _ => measurable_const.mul (P.measD θ η' a)
  refine hT n θ hθ hβ η hη (C * RH * ∑ a, |y a|) (by positivity)
    (fun ω => (P.Dℓ θ η ω y - P.Dℓ θ P.η0 ω y) * Real.exp (P.ℓ θ η ω))
    (((hmeas η).sub (hmeas P.η0)).mul (P.meas θ η).exp) fun ω => ?_
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  rw [Dℓ_apply_eq_sum_53o θ η ω y, Dℓ_apply_eq_sum_53o θ P.η0 ω y, ← Finset.sum_sub_distrib]
  calc |∑ a, (y a * P.Dℓ θ η ω (Pi.single a 1) - y a * P.Dℓ θ P.η0 ω (Pi.single a 1))|
      ≤ ∑ a, |y a * P.Dℓ θ η ω (Pi.single a 1) - y a * P.Dℓ θ P.η0 ω (Pi.single a 1)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a, |y a| * (C * RH * GaussianLean.R1.wP γ' ω) := by
        refine Finset.sum_le_sum fun a _ => ?_
        rw [← mul_sub, abs_mul]
        exact mul_le_mul_of_nonneg_left (hmix θ hθ η hη ω a) (abs_nonneg _)
    _ = C * RH * (∑ a, |y a|) * GaussianLean.R1.wP γ' ω := by
        rw [← Finset.sum_mul]; ring


set_option maxHeartbeats 4000000 in
/-- Integrability of the parameter derivative of a spectral integrand on `Φ⁻¹(Θ' × H')`. -/
theorem NlBetaAssH2_53o.integrable_specIntDer_53o (h : P.NlBetaAssH2_53o Θ Θ' H H' βlo βhi γ γ' D2ℓ Dηℓ c C)
    (Φ0 : (Fin q → ℝ) × P2Vec r) (A : V →L[ℝ] (Fin q → ℝ) × P2Vec r) {v0 : V}
    (hv0 : Φ0 + A v0 ∈ Θ' ×ˢ H') (y : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun ω => (Real.cos ⟪ω, y⟫_ℝ * Real.exp (P.ℓ (Φ0 + A v0).1 (Φ0 + A v0).2 ω)) •
        P.jac_53o Dηℓ (Φ0 + A v0).1 (Φ0 + A v0).2 ω A) := by
  have hC := h.base.C_nonneg_52m
  have hcy : Continuous fun ω : EuclideanSpace ℝ (Fin d) => Real.cos ⟪ω, y⟫_ℝ := continuous_cos_inner y
  have hdfin : (d : ℝ) < 2 * βlo := h.base.βlo_gt
  have hbi : Integrable (fun ω : EuclideanSpace ℝ (Fin d) =>
      (1 + Real.log (1 + ‖ω‖)) ^ 1 * (1 + ‖ω‖) ^ (-(2 * βlo))) := integrable_logPow_mul 1 hdfin
  refine (hbi.const_mul (C * ((q * (C + 2) + C) * ‖A‖))).mono'
    ((hcy.measurable.mul (P.meas _ _).exp).stronglyMeasurable.smul
      (h.stronglyMeasurable_jac_53o hv0.1 hv0.2 A)).aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  have he := h.base.exp_le_lo_53o hv0.1 hv0.2 ω
  have hj := h.norm_jac_le_53o hv0.1 hv0.2 A ω
  have hc1 := Real.abs_cos_le_one ⟪ω, y⟫_ℝ
  have hl : 0 ≤ 1 + Real.log (1 + ‖ω‖) := by
    have := Real.log_nonneg (by linarith [norm_nonneg ω] : (1 : ℝ) ≤ 1 + ‖ω‖); linarith
  calc |Real.cos ⟪ω, y⟫_ℝ| * Real.exp (P.ℓ (Φ0 + A v0).1 (Φ0 + A v0).2 ω) *
        ‖P.jac_53o Dηℓ (Φ0 + A v0).1 (Φ0 + A v0).2 ω A‖
      ≤ 1 * (C * (1 + ‖ω‖) ^ (-(2 * βlo))) * ((q * (C + 2) + C) * (1 + Real.log (1 + ‖ω‖)) * ‖A‖) :=
        mul_le_mul (mul_le_mul hc1 he (Real.exp_pos _).le zero_le_one) hj (norm_nonneg _) (by positivity)
    _ = C * ((q * (C + 2) + C) * ‖A‖) * ((1 + Real.log (1 + ‖ω‖)) ^ 1 * (1 + ‖ω‖) ^ (-(2 * βlo))) := by ring

/-- **The derivative of an entry of `Σₙ(u, η₀ + L_H p)` applied to a direction**:
`∂_vΣₙ,jk = ∫cos⟨ω,x_j−x_k⟩ f_{Φ(z)}(ω)·J_{Φ(z)}(ω)(Av) dω + ∂_{v.1}σ_ε²(u)δ_jk`. -/
theorem NlBetaAssH2_53o.fderiv_sigEntry_apply_53o
    (h : P.NlBetaAssH2_53o Θ Θ' H H' βlo βhi γ γ' D2ℓ Dηℓ c C)
    (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (Δ : ℕ → Fin (q + 1) → ℝ) (hΔ : ∀ n a, 0 < Δ n a) (σ0sq : ℝ) (hσ : 0 < σ0sq) (n : ℕ) {r' : ℕ}
    (Lp : EuclideanSpace ℝ (Fin r') →L[ℝ] P2Vec r) (j k : Fin (K n))
    {z : (Fin (q + 1) → ℝ) × EuclideanSpace ℝ (Fin r')}
    (hz : (P.ϑ0, P.η0) + P.affUP_53o L Δ n Lp z ∈ Θ' ×ˢ H') (v : (Fin (q + 1) → ℝ) × EuclideanSpace ℝ (Fin r')) :
    fderiv ℝ (fun z : (Fin (q + 1) → ℝ) × EuclideanSpace ℝ (Fin r') =>
      (P.noisyCov L K xd Δ hΔ σ0sq hσ).Sig n (WithLp.toLp 2 z.1) (Lp z.2 + P.η0) j k) z v =
    (∫ ω, Real.cos ⟪ω, xd n j - xd n k⟫_ℝ *
        Real.exp (P.ℓ ((P.ϑ0, P.η0) + P.affUP_53o L Δ n Lp z).1 ((P.ϑ0, P.η0) + P.affUP_53o L Δ n Lp z).2 ω) *
        P.jac_53o Dηℓ ((P.ϑ0, P.η0) + P.affUP_53o L Δ n Lp z).1 ((P.ϑ0, P.η0) + P.affUP_53o L Δ n Lp z).2 ω
          (P.affUP_53o L Δ n Lp) v) +
      fderiv ℝ (fun u : Fin (q + 1) → ℝ => σ0sq * Real.exp (Δ n (Fin.last q) * u (Fin.last q) / σ0sq) *
        (1 : Matrix (Fin (K n)) (Fin (K n)) ℝ) j k) z.1 v.1 := by
  rw [sigEntry_eq_53o]
  set A := P.affUP_53o L Δ n Lp
  set G : (Fin (q + 1) → ℝ) → ℝ := fun u => σ0sq * Real.exp (Δ n (Fin.last q) * u (Fin.last q) / σ0sq) *
    (1 : Matrix (Fin (K n)) (Fin (K n)) ℝ) j k with hG
  have hGd : DifferentiableAt ℝ G z.1 := by simp only [hG]; fun_prop
  have hGz : HasFDerivAt (fun z : (Fin (q + 1) → ℝ) × EuclideanSpace ℝ (Fin r') => G z.1)
      ((fderiv ℝ G z.1).comp (ContinuousLinearMap.fst ℝ _ _)) z :=
    hGd.hasFDerivAt.comp z hasFDerivAt_fst
  have hI := h.hasFDerivAt_specInt_53o (P.ϑ0, P.η0) A hz (xd n j - xd n k)
  refine (congrArg (fun T => T v) (hI.add hGz).fderiv).trans ?_
  rw [show ∀ (T S : ((Fin (q + 1) → ℝ) × EuclideanSpace ℝ (Fin r')) →L[ℝ] ℝ) x, (T + S) x = T x + S x from
    fun _ _ _ => rfl]
  rw [ContinuousLinearMap.integral_apply (h.integrable_specIntDer_53o (P.ϑ0, P.η0) A hz (xd n j - xd n k))]
  rfl

end NlBetaFamily

end MLEJets.NlBeta
