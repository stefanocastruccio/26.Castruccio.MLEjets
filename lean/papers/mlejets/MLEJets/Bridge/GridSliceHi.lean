import MLEJets.Bridge.GridSliceModel
import MLEJets.Bridge.P3JointMlePaperH

/-!
# `ass:H`(i) in the density form for the `β = β₀` slice (`P3AssHi` of `sliceModel`)

Paper `supp/part3.tex`, `ass:H`(i) (`ass:J`): `H'` open convex, `H ⊆ H'`, `f` `C²` in `(ϑ,η)` on `Θ' × H'`, with
`‖∂_ηf‖ ≤ C_Nw_{γ'}f` and `‖∂_η∂_af‖ ≤ C_Nw_{γ'}w_af`. For an `AssHSU` family (log-density form, `AssHS`(i)) the
`β = β₀` slice `sliceModel` satisfies the density form on `H'' = H' ∩ B(η₀,R+1)` (`R` a radius of `H` around `η₀`):

* `∂_ηf = f∂_ηL` (`sliceDηF`), `∂_η(d_af) = f(∂_aL ∂_ηL + ∂_η∂_aL)` (`sliceDηD`);
* the factor `|∂_aL| ≤ K w_a` on `U × H''` comes from F(i) at `η₀` (uniform constant, `AssHSU.slice_pd_bound`) and
  `AssHS`(i) for `∂_η∂_aL` integrated along `[η₀,η] ⊆ H'` (`|η - η₀| < R + 1`);
* `C²` in `(ϑ,η)` is `AssHS.C2` composed with the affine map `(v,η) ↦ ((v,β₀),η)`;
* `U_s` is convex (affine preimage of `U ∩ B(ϑ₀,1)`).

* **`AssHSU.slice_assHi`**: `∃ H'' ⊆ H'`, `C_N''`, `P3AssHi` of the slice with `γ'' = γ'`.

All class 1 (no `sorry`, no `axiom`).
-/

namespace MLEJets.Bridge

open Real Set Metric MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton MLEJets.Partials19b

local notation "wE" => MLEJets.Partials19b.wEnv

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {p r d : ℕ}

/-- `∂_η f_{(τ,θ),η} = f ∂_η L` on the slice. -/
noncomputable def sliceDηF (L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ)
    (dηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ) (β₀ : ℝ) (z : P3Vec (p + 1) × P3Vec r)
    (ω : Fin d → ℝ) : P3Vec r →L[ℝ] ℝ :=
  Real.exp (L z.2 (slJet β₀ z.1) ω) • dηL z.2 (slJet β₀ z.1) ω

/-- `∂_η d_af = f(∂_aL ∂_ηL + ∂_η∂_aL)` on the slice. -/
noncomputable def sliceDηD (L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ)
    (dηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ)
    (dηpd : P3Vec r → Jet p → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ) (β₀ : ℝ) (z : P3Vec (p + 1) × P3Vec r)
    (a : Fin (p + 1)) (ω : Fin d → ℝ) : P3Vec r →L[ℝ] ℝ :=
  Real.exp (L z.2 (slJet β₀ z.1) ω) •
    (pd (L z.2) (slJet β₀ z.1) (slDir a) ω • dηL z.2 (slJet β₀ z.1) ω + dηpd z.2 (slJet β₀ z.1) (slDir a) ω)

/-- `slJet β₀` is affine. -/
lemma slJet_comb (β₀ : ℝ) (v w : P3Vec (p + 1)) {a b : ℝ} (hab : a + b = 1) :
    slJet β₀ (a • v + b • w) = a • slJet β₀ v + b • slJet β₀ w := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp [slJet]
  · ext j; simp [slJet]
  · simp only [slJet, Prod.smul_snd, Prod.snd_add, smul_eq_mul]
    rw [← add_mul, hab, one_mul]

lemma sliceU_convex {U : Set (Jet p)} (hUc : Convex ℝ U) (x₀ : Jet p) : Convex ℝ (sliceU U x₀) := by
  intro v hv w hw a b ha hb hab
  show slJet x₀.2.2 (a • v + b • w) ∈ U ∩ ball x₀ 1
  rw [slJet_comb _ _ _ hab]
  exact (hUc.inter (convex_ball x₀ 1)) hv hw ha hb hab

lemma contDiff_slJet_prod (β₀ : ℝ) :
    ContDiff ℝ 2 (fun q : P3Vec (p + 1) × P3Vec r => (slJet β₀ q.1, q.2)) := by
  unfold slJet; fun_prop

section hi

variable {L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    {H H' : Set (P3Vec r)} {η0 : P3Vec r} {γ' CN : ℝ}
    {dηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {dηpd : P3Vec r → Jet p → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}

/-- `L_η(·,ω)` is differentiable at `x ∈ U` for every `η ∈ H'` (from the joint `C²` of `AssHS`(i)). -/
lemma AssHS.diffAt_x (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd) (hU : IsOpen U) {x : Jet p} (hx : x ∈ U)
    {e : P3Vec r} (he : e ∈ H') (ω : Fin d → ℝ) : DifferentiableAt ℝ (fun y => L e y ω) x := by
  have hc : ContDiffAt ℝ 2 (fun z : Jet p × P3Vec r => L z.2 z.1 ω) (x, e) :=
    (hH.C2 ω).contDiffAt ((hU.prod hH.isOpen).mem_nhds ⟨hx, he⟩)
  have hd := hc.differentiableAt (by norm_num)
  have hi : DifferentiableAt ℝ (fun y : Jet p => (y, e)) x := by fun_prop
  exact hd.comp x hi

/-- `‖∂_η∂_aL‖ ≤ C_N w_{γ'} w_a` along the slice directions, `η ∈ H'`. -/
lemma AssHS.bd_slDir (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd) {x : Jet p} (hx : x ∈ U) {e : P3Vec r}
    (he : e ∈ H') (a : Fin (p + 1)) (ω : Fin d → ℝ) :
    ‖dηpd e x (slDir a) ω‖ ≤ CN * (wE γ' ω * wE (slγ γ a) ω) := by
  refine Fin.cases ?_ (fun j => ?_) a
  · rw [show slDir (0 : Fin (p + 1)) = (eTau : Jet p) from rfl, show slγ γ 0 = 0 from rfl]
    simpa [Partials19b.wEnv] using hH.bd_tau x hx e he ω
  · exact hH.bd_th x hx e he j ω

/-- **`|∂_aL_η| ≤ K w_a` on `U × B(η₀,ρ) ∩ H'`** (F(i) at `η₀`, uniform; `AssHS`(i) integrated along `[η₀,η]`). -/
lemma AssHSU.pd_bound_H' (hH : AssHSU L x₀ U γ H H' η0 γ' CN dηL dηpd) (ρ : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ e ∈ H', ‖e - η0‖ ≤ ρ → ∀ x ∈ U, ∀ a ω,
      |pd (L e) x (slDir a) ω| ≤ K * wE (slγ γ a) ω := by
  obtain ⟨K1, hK1, h1⟩ := hH.slice_pd_bound
  have hCN := hH.CN_nonneg
  refine ⟨K1 + CN * max ρ 0, by positivity, fun e he hρ x hx a ω => ?_⟩
  have hwa := Partials19b.wEnv_nonneg (slγ γ a) ω
  have hB : ∀ e' ∈ H', ‖dηpd e' x (slDir a) ω‖ ≤ CN * wE (slγ γ a) ω := fun e' he' =>
    (hH.bd_slDir hx he' a ω).trans (mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left hwa (wEnv_le_one hH.γ'_nonneg ω)) hCN)
  have key := hH.convex.norm_image_sub_le_of_norm_hasFDerivWithin_le (f := fun e => pd (L e) x (slDir a) ω)
    (f' := fun e => dηpd e x (slDir a) ω) (fun e he => (hH.hasDeriv_pd x hx e he _ ω).hasFDerivWithinAt) hB
    (hH.H_sub hH.η0_mem) he
  rw [Real.norm_eq_abs] at key
  have h0 := h1 η0 hH.η0_mem x hx a ω
  have hρ' : ‖e - η0‖ ≤ max ρ 0 := hρ.trans (le_max_left _ _)
  have : CN * wE (slγ γ a) ω * ‖e - η0‖ ≤ CN * max ρ 0 * wE (slγ γ a) ω := by
    have := mul_le_mul_of_nonneg_left hρ' (mul_nonneg hCN hwa); linarith
  have e1 : pd (L e) x (slDir a) ω =
      (pd (L e) x (slDir a) ω - pd (L η0) x (slDir a) ω) + pd (L η0) x (slDir a) ω := by ring
  rw [e1]
  refine (abs_add_le _ _).trans ?_
  nlinarith

variable (hH : AssHSU L x₀ U γ H H' η0 γ' CN dηL dηpd) (hU : IsOpen U) (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U)
    (N : ℕ → ℕ) (Δ : ℕ → Fin (p + 1) → ℝ) (h : ℕ → ℝ) (m : ∀ n, Fin (N n) → (Fin d → ℤ))
    (hΔ : ∀ n a, 0 < Δ n a) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1) (hm : ∀ n, Function.Injective (m n))

/-- **`ass:H`(i) in the density form for the `β = β₀` slice** (`P3AssHi`), derived from `AssHSU`: on
`H'' = H' ∩ B(η₀,R+1)` (open, convex, `H ⊆ H'' ⊆ H'`), with `γ'' = γ'`, `∂_ηf = f∂_ηL` (`sliceDηF`) and
`∂_η d_af = f(∂_aL∂_ηL + ∂_η∂_aL)` (`sliceDηD`). -/
theorem AssHSU.slice_assHi : ∃ H'' : Set (P3Vec r), ∃ CN'' : ℝ, H'' ⊆ H' ∧
    (sliceModel hH hU hUc hx₀ N Δ h m hΔ hh hh1 hm).P3AssHi H'' γ' CN''
      (sliceDηF L dηL x₀.2.2) (sliceDηD L dηL dηpd x₀.2.2) := by
  obtain ⟨R, hR0, hR⟩ := hH.exists_radius
  obtain ⟨K, hK, hpd⟩ := hH.pd_bound_H' (R + 1)
  have hCN := hH.CN_nonneg
  set H'' := H' ∩ ball η0 (R + 1)
  have hsub : H'' ⊆ H' := inter_subset_left
  have hball : ∀ e ∈ H'', ‖e - η0‖ ≤ R + 1 := fun e he => by
    have := he.2; rw [mem_ball, dist_eq_norm] at this; exact this.le
  set β₀ := x₀.2.2
  refine ⟨H'', CN * (K + 1), hsub, ?_⟩
  refine
    { isOpen := hH.isOpen.inter isOpen_ball
      convex := hH.convex.inter (convex_ball _ _)
      γ'_gt := by have := hH.γ'_gt; linarith
      CN_nonneg := by positivity
      U_convex := sliceU_convex hUc x₀
      H_compact := hH.H_compact
      H_sub := fun e he => ⟨hH.H_sub he, by
        rw [mem_ball, dist_eq_norm]; linarith [hR e he]⟩
      pos := fun θ _ e _ ω => Real.exp_pos _
      C2 := fun ω => ?_
      hasDeriv_a := fun θ hθ e he a ω => ?_
      hasDeriv_fJ := fun θ hθ e he ω => ?_
      hasDeriv_dJ := fun θ hθ e he a ω => ?_
      bd_fJ := fun θ hθ e he ω => ?_
      bd_dJ := fun θ hθ e he a ω => ?_ }
  · have hmap : MapsTo (fun q : P3Vec (p + 1) × P3Vec r => (slJet β₀ q.1, q.2)) (sliceU U x₀ ×ˢ H'')
        (U ×ˢ H') := fun q hq => ⟨hq.1.1, hsub hq.2⟩
    exact ((hH.C2 ω).comp (contDiff_slJet_prod β₀).contDiffOn hmap).exp
  · set y := slJet β₀ θ
    have hy : y ∈ U := (show slJet x₀.2.2 θ ∈ U ∩ ball x₀ 1 from hθ).1
    have hd := hH.diffAt_x hU hy (hsub he) ω
    have hl : HasDerivAt (fun t : ℝ => y + t • slDir a) (slDir a) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (slDir a)).const_add y
    have h1 := (hd.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)).exp
    refine (h1.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
    · simp only [Function.comp_apply, zero_smul, add_zero, pd_eq_fderiv hd]
      show _ = sliceD L β₀ (θ, e) a ω
      simp [sliceD, sliceF, y, pd_eq_fderiv hd]
    · show sliceF L β₀ ((θ, e) + t • ((EuclideanSpace.single a 1 : P3Vec (p + 1)), (0 : P3Vec r))) ω = _
      simp only [Function.comp_apply, sliceF, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        smul_zero, add_zero, slJet_add_single, y]
  · exact (hH.hasDeriv_L _ (show slJet x₀.2.2 θ ∈ U ∩ ball x₀ 1 from hθ).1 e (hsub he) ω).exp
  · have h1 := (hH.hasDeriv_L _ (show slJet x₀.2.2 θ ∈ U ∩ ball x₀ 1 from hθ).1 e (hsub he) ω).exp
    have h2 := hH.hasDeriv_pd _ (show slJet x₀.2.2 θ ∈ U ∩ ball x₀ 1 from hθ).1 e (hsub he) (slDir a) ω
    refine ((h1.mul h2).congr_fderiv ?_)
    ext v
    simp [sliceDηD, smul_eq_mul]
    ring
  · set x := slJet β₀ θ
    show ‖Real.exp (L e x ω) • dηL e x ω‖ ≤ _ * _ * Real.exp (L e x ω)
    rw [wE_toLp, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have hb := hH.bd_L x (show slJet x₀.2.2 θ ∈ U ∩ ball x₀ 1 from hθ).1 e (hsub he) ω
    have hw := Partials19b.wEnv_nonneg γ' ω
    have : CN * wE γ' ω ≤ CN * (K + 1) * wE γ' ω := by
      have : CN ≤ CN * (K + 1) := by nlinarith
      exact mul_le_mul_of_nonneg_right this hw
    have hex := Real.exp_pos (L e x ω)
    nlinarith
  · set x := slJet β₀ θ
    show ‖sliceDηD L dηL dηpd β₀ (θ, e) a ω‖ ≤ _ * (_ * (1 + _) ^ (-slγ γ a)) * Real.exp (L e x ω)
    rw [wE_toLp, wE_toLp]
    simp only [sliceDηD]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have hwa := Partials19b.wEnv_nonneg (slγ γ a) ω
    have hw := Partials19b.wEnv_nonneg γ' ω
    have hp := hpd e (hsub he) (hball e he) x (show slJet x₀.2.2 θ ∈ U ∩ ball x₀ 1 from hθ).1 a ω
    have hL := hH.bd_L x (show slJet x₀.2.2 θ ∈ U ∩ ball x₀ 1 from hθ).1 e (hsub he) ω
    have hD := hH.bd_slDir (show slJet x₀.2.2 θ ∈ U ∩ ball x₀ 1 from hθ).1 (hsub he) a ω
    have hsum : ‖pd (L e) x (slDir a) ω • dηL e x ω + dηpd e x (slDir a) ω‖ ≤
        CN * (K + 1) * (wE γ' ω * wE (slγ γ a) ω) := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_eq_abs]
      have : |pd (L e) x (slDir a) ω| * ‖dηL e x ω‖ ≤ (K * wE (slγ γ a) ω) * (CN * wE γ' ω) :=
        mul_le_mul hp hL (norm_nonneg _) (by positivity)
      nlinarith
    have hex := Real.exp_pos (L e x ω)
    calc Real.exp (L e x ω) * ‖_‖ ≤ Real.exp (L e x ω) * (CN * (K + 1) * (wE γ' ω * wE (slγ γ a) ω)) :=
          mul_le_mul_of_nonneg_left hsum hex.le
      _ = _ := by ring

end hi

end MLEJets.Bridge
