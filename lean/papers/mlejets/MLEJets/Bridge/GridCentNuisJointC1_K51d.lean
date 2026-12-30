import MLEJets.Bridge.GridCentNuisHypN_K51d

/-!
# Joint `C¹` in `(ϑ^c, η)` of the folded density of the centred nuisance model; measurability tools

* `aesm_clm_of_apply`, `aesm_apply_of_open`, `aesm_fderivWithin_apply`, `aesm_fderivWithin_prod`: an
  `E →L[ℝ] ℝ`-valued map (`E` finite-dimensional) is a.e.-strongly measurable once its evaluations on an open set of
  directions are; a derivative within `A ×ˢ H` (`A` open, `H` convex with nonempty interior) of a family of
  measurable functions is measurable (difference quotients along directions into the set).
* `norm_clm_prod_le`: `‖T‖ ≤ ‖T∘inl‖ + ‖T∘inr‖` on a product.
* **`AssHS.foldSum_joint`**: for `y₀ ∈ U` with `β_{y₀} > d/2` and `e₀ ∈ H'`, the folded density
  `(y,η) ↦ ∑_q e^{L_η(y,ω_q)}` has Fréchet derivative `∑_q e^{L}D_{(y,η)}L` at `(y₀,e₀)`, and this derivative is
  continuous at `(y₀,e₀)` (Assumption H(i): `C²` of `L` in `(ϑ,η)` on `U × H'`, `|∂_ηL| ≤ C_N w_{γ'}`,
  `|∂_η∂_aL| ≤ C_N w_{γ'}w_a`; Assumptions E, F at `η₀`; folding domination `AssHS.foldDom`).

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

open Real Topology Filter MeasureTheory Matrix MLEJets.Partials19b GaussianLean GaussianLean.Skeleton
open GaussianLean.L2Compression GaussianLean.Poisson

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

section measTools

variable {X E F : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A map into `E →L[ℝ] ℝ` (`E` finite-dimensional) is a.e.-strongly measurable once all its evaluations are. -/
lemma aesm_clm_of_apply [FiniteDimensional ℝ E] {μ : Measure X} {T : X → E →L[ℝ] ℝ}
    (hT : ∀ v, AEStronglyMeasurable (fun x => T x v) μ) : AEStronglyMeasurable T μ := by
  classical
  let b := Module.finBasis ℝ E
  have hrepr : T = fun x => ∑ i, T x (b i) • LinearMap.toContinuousLinearMap (b.coord i) := by
    funext x
    refine ContinuousLinearMap.ext fun v => ?_
    simp [mul_comm]
    conv_lhs => rw [← b.sum_repr v]
    rw [map_sum]
    simp [map_smul, mul_comm]
  rw [hrepr]
  exact Finset.aestronglyMeasurable_fun_sum _ fun i _ => (hT (b i)).smul_const _

/-- Evaluations measurable on a nonempty open set of directions are measurable on every direction. -/
lemma aesm_apply_of_open {μ : Measure X} {T : X → E →L[ℝ] ℝ} {O : Set E} (hO : IsOpen O)
    (hne : O.Nonempty) (hT : ∀ v ∈ O, AEStronglyMeasurable (fun x => T x v) μ) (v : E) :
    AEStronglyMeasurable (fun x => T x v) μ := by
  obtain ⟨v0, hv0⟩ := hne
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hO v0 hv0
  set t : ℝ := ε / (2 * (‖v‖ + 1))
  have ht : 0 < t := by positivity
  have hmem : v0 + t • v ∈ O := by
    refine hb ?_
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
    have h1 : t * ‖v‖ ≤ t * (‖v‖ + 1) := mul_le_mul_of_nonneg_left (by linarith) ht.le
    have h2 : t * (‖v‖ + 1) = ε / 2 := by
      simp only [t]; field_simp
    linarith
  have e : (fun x => T x v) = fun x => t⁻¹ * (T x (v0 + t • v) - T x v0) := by
    funext x
    rw [map_add, map_smul, smul_eq_mul, add_sub_cancel_left, ← mul_assoc, inv_mul_cancel₀ ht.ne', one_mul]
  rw [e]
  exact ((hT _ hmem).sub (hT _ hv0)).const_mul _

/-- **Measurability of a derivative within a set along a direction into the set**: the difference quotients
`(k+1)(f(w + v/(k+1)) - f(w))` are measurable and converge to `T(v)`. -/
lemma aesm_fderivWithin_apply {μ : Measure X} {f : E → X → ℝ} {T : X → E →L[ℝ] ℝ} {S : Set E} {w v : E}
    (hf : ∀ w', AEStronglyMeasurable (f w') μ) (hd : ∀ x, HasFDerivWithinAt (fun w' => f w' x) (T x) S w)
    (hv : ∀ᶠ t in 𝓝[>] (0 : ℝ), w + t • v ∈ S) : AEStronglyMeasurable (fun x => T x v) μ := by
  have ht0 : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ tendsto_one_div_add_atTop_nhds_zero_nat
      (Eventually.of_forall fun k => by simp only [Set.mem_Ioi]; positivity)
  have hS : ∀ᶠ k : ℕ in atTop, w + ((1 : ℝ) / ((k : ℝ) + 1)) • v ∈ S := ht0.eventually hv
  have hdl : Tendsto (fun k : ℕ => ((1 : ℝ) / ((k : ℝ) + 1)) • v) atTop (𝓝 0) := by
    simpa using ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const v)
  have hcd : Tendsto (fun k : ℕ => ((k : ℝ) + 1) • ((1 : ℝ) / ((k : ℝ) + 1)) • v) atTop (𝓝 v) := by
    refine tendsto_const_nhds.congr' (Eventually.of_forall fun k => ?_)
    exact (by rw [smul_smul, mul_one_div_cancel (by positivity), one_smul] :
      ((k : ℝ) + 1) • ((1 : ℝ) / ((k : ℝ) + 1)) • v = v).symm
  have lim : ∀ x, Tendsto (fun k : ℕ => ((k : ℝ) + 1) • (f (w + ((1 : ℝ) / ((k : ℝ) + 1)) • v) x - f w x))
      atTop (𝓝 (T x v)) := fun x => (hd x).lim hdl hS hcd
  exact aestronglyMeasurable_of_tendsto_ae (f := fun (k : ℕ) x => ((k : ℝ) + 1) • (f (w + ((1 : ℝ) / ((k : ℝ) + 1)) • v) x - f w x)) atTop (fun k => AEStronglyMeasurable.const_smul ((hf (w + ((1 : ℝ) / ((k : ℝ) + 1)) • v)).sub (hf w)) ((k : ℝ) + 1)) (ae_of_all _ lim)

/-- **Measurability of a derivative within `A ×ˢ H`** (`A` open, `H` convex with nonempty interior, `E × F`
finite-dimensional): if `f w'` is measurable for every `w'` and `T x` is the derivative of `f · x` within `A ×ˢ H` at
`w ∈ A ×ˢ H`, then `T` is a.e.-strongly measurable. -/
lemma aesm_fderivWithin_prod [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] {μ : Measure X}
    {f : E × F → X → ℝ} {T : X → (E × F) →L[ℝ] ℝ} {A : Set E} {H : Set F} (hA : IsOpen A) (hHc : Convex ℝ H)
    (hHi : (interior H).Nonempty) {w : E × F} (hw : w ∈ A ×ˢ H)
    (hf : ∀ w', AEStronglyMeasurable (f w') μ) (hd : ∀ x, HasFDerivWithinAt (fun w' => f w' x) (T x) (A ×ˢ H) w) :
    AEStronglyMeasurable T μ := by
  refine aesm_clm_of_apply fun v => ?_
  set O : Set (E × F) := {v | w.2 + v.2 ∈ interior H}
  have hO : IsOpen O := isOpen_interior.preimage (continuous_const.add continuous_snd)
  have hne : O.Nonempty := by
    obtain ⟨i, hi⟩ := hHi
    exact ⟨(0, i - w.2), by simp only [O, Set.mem_ofPred_eq, add_sub_cancel]; exact hi⟩
  refine aesm_apply_of_open hO hne (fun v hv => aesm_fderivWithin_apply hf hd ?_) v
  have h1 : ∀ᶠ t in 𝓝 (0 : ℝ), w.1 + t • v.1 ∈ A := by
    have hc : Continuous fun t : ℝ => w.1 + t • v.1 := continuous_const.add (continuous_id.smul continuous_const)
    have := hc.continuousAt (x := 0) |>.preimage_mem_nhds (by simpa using hA.mem_nhds hw.1)
    exact this
  have h2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < 1 := by
    exact (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds
  filter_upwards [h1.filter_mono nhdsWithin_le_nhds, h2, self_mem_nhdsWithin] with t ht1 ht2 ht0
  refine ⟨ht1, ?_⟩
  have hv' : w.2 + v.2 ∈ H := interior_subset hv
  have ht0' : (0 : ℝ) ≤ t := le_of_lt ht0
  have := hHc hw.2 hv' (by linarith : (0 : ℝ) ≤ 1 - t) ht0' (by ring)
  have e : (1 - t) • w.2 + t • (w.2 + v.2) = w.2 + t • v.2 := by
    rw [smul_add, sub_smul, one_smul]; abel
  rw [e] at this
  exact this

/-- `‖T‖ ≤ ‖T ∘ inl‖ + ‖T ∘ inr‖` for a continuous linear map on a product (sup norm). -/
lemma norm_clm_prod_le {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] (T : (E × F) →L[ℝ] G) :
    ‖T‖ ≤ ‖T.comp (ContinuousLinearMap.inl ℝ E F)‖ + ‖T.comp (ContinuousLinearMap.inr ℝ E F)‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  have e : T v = T.comp (ContinuousLinearMap.inl ℝ E F) v.1 + T.comp (ContinuousLinearMap.inr ℝ E F) v.2 := by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ← map_add]
    simp
  rw [e]
  refine (norm_add_le _ _).trans ?_
  have h1 := (T.comp (ContinuousLinearMap.inl ℝ E F)).le_opNorm v.1
  have h2 := (T.comp (ContinuousLinearMap.inr ℝ E F)).le_opNorm v.2
  have h3 : ‖v.1‖ ≤ ‖v‖ := norm_fst_le v
  have h4 : ‖v.2‖ ≤ ‖v‖ := norm_snd_le v
  nlinarith [norm_nonneg (T.comp (ContinuousLinearMap.inl ℝ E F)), norm_nonneg (T.comp (ContinuousLinearMap.inr ℝ E F))]

end measTools

section jointFold

variable {r d p : ℕ}
variable {L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    {H H' : Set (P3Vec r)} {η0 : P3Vec r} {γ' CN : ℝ}
    {dηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {dηpd : P3Vec r → Jet p → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}

/-- The joint log-density `g_ξ(y,η) = L_η(y,ξ)`. -/
abbrev jL (L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ) (ξ : Fin d → ℝ) : Jet p × P3Vec r → ℝ := fun z => L z.2 z.1 ξ

/-- The termwise joint derivative field `∑_q e^{L}D_{(y,η)}L` of the folded density at frequency `ω`. -/
noncomputable def jFoldD (L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ) (hb : ℝ) (ω : Fin d → ℝ)
    (z : Jet p × P3Vec r) : (Jet p × P3Vec r) →L[ℝ] ℝ :=
  ∑' q : Fin d → ℤ, Real.exp (L z.2 z.1 (ω + (2 * π / hb) • intVec q)) •
    fderiv ℝ (jL L (ω + (2 * π / hb) • intVec q)) z

lemma AssHS.jL_hasFDerivAt (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd) (hU : IsOpen U)
    {z : Jet p × P3Vec r} (hz : z ∈ U ×ˢ H') (ξ : Fin d → ℝ) :
    HasFDerivAt (jL L ξ) (fderiv ℝ (jL L ξ) z) z :=
  (((hH.C2 ξ).contDiffAt ((hU.prod hH.isOpen).mem_nhds hz)).differentiableAt (by norm_num)).hasFDerivAt

lemma AssHS.jL_inr (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd) (hU : IsOpen U)
    {z : Jet p × P3Vec r} (hz : z ∈ U ×ˢ H') (ξ : Fin d → ℝ) :
    (fderiv ℝ (jL L ξ) z).comp (ContinuousLinearMap.inr ℝ (Jet p) (P3Vec r)) = dηL z.2 z.1 ξ := by
  obtain ⟨y, e⟩ := z
  have h1 : HasFDerivAt (fun e' => jL L ξ (y, e'))
      ((fderiv ℝ (jL L ξ) (y, e)).comp (ContinuousLinearMap.inr ℝ (Jet p) (P3Vec r))) e :=
    (hH.jL_hasFDerivAt hU hz ξ).comp e (hasFDerivAt_prodMk_right y e)
  exact h1.unique (hH.hasDeriv_L y hz.1 e hz.2 ξ)

lemma AssHS.jL_inl_apply (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd) (hU : IsOpen U)
    {z : Jet p × P3Vec r} (hz : z ∈ U ×ˢ H') (ξ : Fin d → ℝ) (v : Jet p) :
    (fderiv ℝ (jL L ξ) z).comp (ContinuousLinearMap.inl ℝ (Jet p) (P3Vec r)) v = pd (L z.2) z.1 v ξ := by
  obtain ⟨y, e⟩ := z
  have h1 : HasFDerivAt (fun y' => jL L ξ (y', e))
      ((fderiv ℝ (jL L ξ) (y, e)).comp (ContinuousLinearMap.inl ℝ (Jet p) (P3Vec r))) y :=
    HasFDerivAt.comp (g := jL L ξ) y (hH.jL_hasFDerivAt hU hz ξ) (hasFDerivAt_prodMk_left (𝕜 := ℝ) y e)
  obtain ⟨h2, h3⟩ := hH.hasFDerivAt_L_y hU hz.1 hz.2 ξ
  rw [h1.unique h2, h3]

/-- **Bound on the joint derivative of `L`** on `U × H'`: `‖D_{(y,η)}L_η(y,ξ)‖ ≤ K(‖η-η₀‖)(1 + log(1+|ξ|²))` with
`K(D) = 1 + (p+2)(C₀ + C_N D) + C_N` (Assumption F(i) at `η₀`, H(i): `bd_tau`, `bd_th`, `bd_be`, `bd_L` on `H'`). -/
theorem AssHS.norm_fderiv_jL_le (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd) (hU : IsOpen U) :
    ∃ C0 : ℝ, 0 ≤ C0 ∧ ∀ z ∈ U ×ˢ H', ∀ ξ : Fin d → ℝ,
      ‖fderiv ℝ (jL L ξ) z‖ ≤
        (1 + (p + 2) * (C0 + CN * ‖z.2 - η0‖) + CN) * (1 + Real.log (1 + nsq ξ)) := by
  obtain ⟨C, hC⟩ := (hH.F η0 hH.η0_mem).first
  have hγ : ∀ j, 0 ≤ γ j := fun j => ((hH.F η0 hH.η0_mem).order j).1
  have hCN := hH.CN_nonneg
  have hγ' : 0 ≤ γ' := by
    have := hH.γ'_gt; have : (0 : ℝ) ≤ (d : ℝ) / 2 := by positivity
    linarith
  refine ⟨max C 0, le_max_right _ _, fun z hz ξ => ?_⟩
  obtain ⟨y, e⟩ := z
  have hy : y ∈ U := hz.1
  have he : e ∈ H' := hz.2
  set Dn := ‖e - η0‖
  have hDn : 0 ≤ Dn := norm_nonneg _
  have hw1 := Partials19b.wEnv_le_one hγ' ξ
  have hℓ : 0 ≤ Real.log (1 + nsq ξ) := Real.log_nonneg (by linarith [nsq_nonneg ξ])
  have hC0 : C ≤ max C 0 := le_max_left _ _
  have hinr : ‖(fderiv ℝ (jL L ξ) (y, e)).comp (ContinuousLinearMap.inr ℝ (Jet p) (P3Vec r))‖ ≤ CN := by
    rw [hH.jL_inr hU hz ξ]
    exact (hH.bd_L y hy e he ξ).trans (mul_le_of_le_one_right hCN hw1)
  have hdiff : ∀ v : Jet p, (∀ e' ∈ H', ‖dηpd e' y v ξ‖ ≤ CN) →
      |pd (L e) y v ξ| ≤ |pd (L η0) y v ξ| + CN * Dn := fun v hB => by
    have h1 := hH.abs_pd_sub_le hy he (hH.H_sub hH.η0_mem) v ξ hB
    have := abs_sub_abs_le_abs_sub (pd (L e) y v ξ) (pd (L η0) y v ξ)
    linarith
  have htau : |pd (L e) y eTau ξ| ≤ 1 + CN * Dn := by
    have := hdiff eTau fun e' he' => (hH.bd_tau y hy e' he' ξ).trans (mul_le_of_le_one_right hCN hw1)
    rwa [hH.pd_tau_eq_one hH.η0_mem, abs_one] at this
  have hth : ∀ j, |pd (L e) y (eTh j) ξ| ≤ max C 0 + CN * Dn := fun j => by
    have h1 := hdiff (eTh j) fun e' he' => (hH.bd_th y hy e' he' j ξ).trans (by
      have := Partials19b.wEnv_nonneg (γ j) ξ
      have := Partials19b.wEnv_le_one (hγ j) ξ
      have := mul_le_mul hw1 (Partials19b.wEnv_le_one (hγ j) ξ) (Partials19b.wEnv_nonneg (γ j) ξ) zero_le_one
      nlinarith)
    have h2 := (hC y hy ξ).1 j
    have h3 : C * Partials19b.wEnv (γ j) ξ ≤ max C 0 := by
      have := Partials19b.wEnv_nonneg (γ j) ξ
      have := Partials19b.wEnv_le_one (hγ j) ξ
      calc C * Partials19b.wEnv (γ j) ξ ≤ max C 0 * Partials19b.wEnv (γ j) ξ :=
            mul_le_mul_of_nonneg_right hC0 (Partials19b.wEnv_nonneg _ _)
        _ ≤ max C 0 * 1 := mul_le_mul_of_nonneg_left (Partials19b.wEnv_le_one (hγ j) ξ) (le_max_right _ _)
        _ = max C 0 := mul_one _
    linarith
  have hbe : |pd (L e) y eBe ξ| ≤ max C 0 + Real.log (1 + nsq ξ) + CN * Dn := by
    have h1 := hdiff eBe fun e' he' => (hH.bd_be y hy e' he' ξ).trans (mul_le_of_le_one_right hCN hw1)
    have h2 := (hC y hy ξ).2
    have : |pd (L η0) y eBe ξ| ≤ C + Real.log (1 + nsq ξ) := by
      have e : pd (L η0) y eBe ξ = (pd (L η0) y eBe ξ + Real.log (1 + nsq ξ)) + (-Real.log (1 + nsq ξ)) := by ring
      rw [e]
      refine (abs_add_le _ _).trans ?_
      rw [abs_neg, abs_of_nonneg hℓ]
      linarith
    linarith
  have hinl : ‖(fderiv ℝ (jL L ξ) (y, e)).comp (ContinuousLinearMap.inl ℝ (Jet p) (P3Vec r))‖ ≤
      (1 + CN * Dn) + p * (max C 0 + CN * Dn) + (max C 0 + Real.log (1 + nsq ξ) + CN * Dn) := by
    refine (opNorm_jet_le _).trans ?_
    simp only [Real.norm_eq_abs, hH.jL_inl_apply hU hz ξ]
    have hs : ∑ j : Fin p, |pd (L e) y (eTh j) ξ| ≤ ∑ _j : Fin p, (max C 0 + CN * Dn) :=
      Finset.sum_le_sum fun j _ => hth j
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
    linarith
  have hT := norm_clm_prod_le (fderiv ℝ (jL L ξ) (y, e))
  have hK1 : 1 ≤ 1 + (p + 2) * (max C 0 + CN * Dn) + CN := by
    have : 0 ≤ ((p : ℝ) + 2) * (max C 0 + CN * Dn) := by positivity
    linarith
  have hpos : 0 ≤ ((p : ℝ) + 2) * (max C 0 + CN * Dn) := by positivity
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have hCD : 0 ≤ max C 0 + CN * Dn := by positivity
  calc ‖fderiv ℝ (jL L ξ) (y, e)‖ ≤ (1 + CN * Dn) + p * (max C 0 + CN * Dn) + (max C 0 + Real.log (1 + nsq ξ) + CN * Dn) + CN :=
        hT.trans (add_le_add hinl hinr)
    _ ≤ (1 + (p + 2) * (max C 0 + CN * Dn) + CN) + Real.log (1 + nsq ξ) := by
        have := le_max_right C 0
        nlinarith
    _ ≤ (1 + (p + 2) * (max C 0 + CN * Dn) + CN) * (1 + Real.log (1 + nsq ξ)) := by
        nlinarith [mul_le_mul_of_nonneg_right hK1 hℓ]

/-- **Joint `C¹` of the folded density** (see the module docstring). -/
theorem AssHS.foldSum_joint (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd) (hU : IsOpen U) (hUc : Convex ℝ U)
    (hx₀ : x₀ ∈ U) {y0 : Jet p} (hy0 : y0 ∈ U) (hβ : (d : ℝ) / 2 < y0.2.2) {e0 : P3Vec r} (he0 : e0 ∈ H')
    {hb : ℝ} (hhb : 0 < hb) (ω : Fin d → ℝ) :
    HasFDerivAt (fun z : Jet p × P3Vec r => foldSum hb (fun ξ => Real.exp (L z.2 z.1 ξ)) ω)
        (jFoldD L hb ω (y0, e0)) (y0, e0) ∧
      ContinuousAt (jFoldD L hb ω) (y0, e0) := by
  obtain ⟨δ, hδ, hsub, g, hg, hdom⟩ := hH.foldDom hU hUc hx₀ hH.η0_mem hy0 hβ hhb ω
  obtain ⟨δe, hδe, hballe⟩ := Metric.isOpen_iff.1 hH.isOpen e0 he0
  obtain ⟨C0, hC0, hbd⟩ := hH.norm_fderiv_jL_le (d := d) hU
  have hCN := hH.CN_nonneg
  set ρ := min δ δe
  have hρ : 0 < ρ := lt_min hδ hδe
  set Dm := ‖e0 - η0‖ + ρ
  set K := 1 + (p + 2) * (C0 + CN * Dm) + CN
  set B : Set (Jet p × P3Vec r) := Metric.ball (y0, e0) ρ
  set ξ : (Fin d → ℤ) → Fin d → ℝ := fun q => ω + (2 * π / hb) • intVec q
  have hB : ∀ z ∈ B, z.1 ∈ Metric.ball y0 δ ∧ z.2 ∈ H' ∧ ‖z.2 - η0‖ ≤ Dm := fun z hz => by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hz
    refine ⟨lt_of_lt_of_le hz.1 (min_le_left _ _), hballe (lt_of_lt_of_le hz.2 (min_le_right _ _)), ?_⟩
    have : ‖z.2 - e0‖ < ρ := by rw [← dist_eq_norm]; exact hz.2
    calc ‖z.2 - η0‖ = ‖(z.2 - e0) + (e0 - η0)‖ := by congr 1; abel
      _ ≤ ‖z.2 - e0‖ + ‖e0 - η0‖ := norm_add_le _ _
      _ ≤ Dm := by simp only [Dm]; linarith
  have hBU : ∀ z ∈ B, z ∈ U ×ˢ H' := fun z hz => ⟨hsub (hB z hz).1, (hB z hz).2.1⟩
  have hbound : ∀ (q : Fin d → ℤ) (z : Jet p × P3Vec r), z ∈ B →
      ‖Real.exp (L z.2 z.1 (ξ q)) • fderiv ℝ (jL L (ξ q)) z‖ ≤ Real.exp (CN * Dm) * K * g q := by
    intro q z hz
    obtain ⟨h1, h2, h3⟩ := hB z hz
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have hℓ : 0 ≤ Real.log (1 + nsq (ξ q)) := Real.log_nonneg (by linarith [nsq_nonneg (ξ q)])
    have e1 : Real.exp (L z.2 z.1 (ξ q)) ≤ Real.exp (CN * Dm) * Real.exp (L η0 z.1 (ξ q)) :=
      (hH.exp_L_le (hsub h1) h2 (ξ q)).trans (mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left h3 hCN)) (Real.exp_pos _).le)
    have e2 : ‖fderiv ℝ (jL L (ξ q)) z‖ ≤ K * (1 + Real.log (1 + nsq (ξ q))) := by
      refine (hbd z (hBU z hz) (ξ q)).trans (mul_le_mul_of_nonneg_right ?_ (by linarith))
      have := mul_le_mul_of_nonneg_left h3 hCN
      have : (p : ℝ) + 2 ≥ 0 := by positivity
      simp only [K]; nlinarith
    have e3 := hdom z.1 h1 q
    have hK0 : 0 ≤ K := by simp only [K]; positivity
    calc Real.exp (L z.2 z.1 (ξ q)) * ‖fderiv ℝ (jL L (ξ q)) z‖
        ≤ (Real.exp (CN * Dm) * Real.exp (L η0 z.1 (ξ q))) * (K * (1 + Real.log (1 + nsq (ξ q)))) :=
          mul_le_mul e1 e2 (norm_nonneg _) (by positivity)
      _ = Real.exp (CN * Dm) * K * (Real.exp (L η0 z.1 (ξ q)) * (1 + Real.log (1 + nsq (ξ q)))) := by ring
      _ ≤ Real.exp (CN * Dm) * K * g q := mul_le_mul_of_nonneg_left e3 (by positivity)
  have hf : ∀ (q : Fin d → ℤ) (z : Jet p × P3Vec r), z ∈ B →
      HasFDerivAt (fun z' : Jet p × P3Vec r => Real.exp (L z'.2 z'.1 (ξ q)))
        (Real.exp (L z.2 z.1 (ξ q)) • fderiv ℝ (jL L (ξ q)) z) z :=
    fun q z hz => (hH.jL_hasFDerivAt hU (hBU z hz) (ξ q)).exp
  have hc : (y0, e0) ∈ B := Metric.mem_ball_self hρ
  have hf0 : Summable fun q => Real.exp (L e0 y0 (ξ q)) := by
    refine Summable.of_nonneg_of_le (fun q => (Real.exp_pos _).le) (fun q => ?_) (hg.mul_left (Real.exp (CN * Dm)))
    obtain ⟨h1, h2, h3⟩ := hB _ hc
    have hℓ : 0 ≤ Real.log (1 + nsq (ξ q)) := Real.log_nonneg (by linarith [nsq_nonneg (ξ q)])
    have e1 : Real.exp (L e0 y0 (ξ q)) ≤ Real.exp (CN * Dm) * Real.exp (L η0 y0 (ξ q)) :=
      (hH.exp_L_le (hsub h1) h2 (ξ q)).trans (mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left h3 hCN)) (Real.exp_pos _).le)
    have e3 := hdom y0 h1 q
    have : Real.exp (L η0 y0 (ξ q)) ≤ g q := le_trans (by nlinarith [Real.exp_pos (L η0 y0 (ξ q))]) e3
    exact e1.trans (mul_le_mul_of_nonneg_left this (Real.exp_pos _).le)
  have hsum : Summable fun q => Real.exp (CN * Dm) * K * g q := hg.mul_left _
  refine ⟨?_, ?_⟩
  · exact hasFDerivAt_tsum_of_isPreconnected (f := fun q z => Real.exp (L z.2 z.1 (ξ q)))
      (f' := fun q z => Real.exp (L z.2 z.1 (ξ q)) • fderiv ℝ (jL L (ξ q)) z) hsum Metric.isOpen_ball
      (convex_ball _ _).isPreconnected hf hbound hc hf0 hc
  · have hcontq : ∀ q, ContinuousOn (fun z : Jet p × P3Vec r =>
        Real.exp (L z.2 z.1 (ξ q)) • fderiv ℝ (jL L (ξ q)) z) B := fun q =>
      (((hH.C2 (ξ q)).continuousOn.mono hBU).rexp).smul
        (((hH.C2 (ξ q)).continuousOn_fderiv_of_isOpen (hU.prod hH.isOpen) (by norm_num)).mono hBU)
    exact (continuousOn_tsum hcontq hsum hbound).continuousAt (Metric.isOpen_ball.mem_nhds hc)

end jointFold

end MLEJets.Bridge
