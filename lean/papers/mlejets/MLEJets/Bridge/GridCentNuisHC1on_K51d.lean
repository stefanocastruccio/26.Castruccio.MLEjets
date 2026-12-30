import MLEJets.Bridge.GridCentNuisJointC1_K51d

/-!
# `HC1on` and `RegDer` of `cnRepJ` on the near set `cnNear_K K₀` × `H` (from the paper's assumptions)

For the joint representation `R = cnRepJ Cs` of the centred nuisance model:

* `cnY n u = A_h(ϑ₀ + Δₙu)` (affine in `u`), and on `𝒰ₙ × H` (`𝒰ₙ = {u : ϑ₀ + Δₙu ∈ Θ'ₙ}`, open)
  `r_{u,η}(x) = (∑_q e^{L_η(cnY u, ω_q)}) / F_{0,η₀}(x) - 1` (`cnRepJ_r_eq`);
* `cnDj n w x`: the joint derivative, built from `jFoldD` (`AssHS.foldSum_joint`); `cnRepJ_hasFDerivAt_joint`;
* **`cnRepJ_HC1on_K`**: `R.HC1on (cnNear_K K₀) H` for every `K₀ ≥ 0`, `Cs`: joint derivative within the set,
  continuous in `w`, measurable in `x` (difference quotients, `aesm_fderivWithin_prod`), bounded (its `u`-part is
  `cnDr`, bounded by `cnDr_bound_K`; its `η`-part is `cnLη`, bounded by `cnLη_norm_le_near_K`);
* **`cnRepJ_RegDer_K`**: `R.RegDer (cnNear_K K₀) H cnLη` (`∂_ur = cnDr`, `∂_ηr = cnLη` are the two blocks of the
  measurable joint derivative);
* **`cnRepJ_regMatchesL2_K`**: `cnRepJ_regMatchesL2_of_K` with `HC1on` and `RegDer` discharged (unconditional).

Inputs: Assumption H (`AssHS`: the `C²` clause in `(ϑ,η)` on `U × H'`, the bounds of H(i), E–F at `η ∈ H`),
`U` open convex, `ϑ₀ ∈ U`, `H` convex with nonempty interior (thm:jointbeta, supp/part3.tex l.775). No other input.

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

open Real Topology Filter MeasureTheory Matrix MLEJets.Partials19b GaussianLean GaussianLean.Skeleton
open GaussianLean.L2Compression GaussianLean.Poisson

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-- `‖T‖ ≤ ∑_a |T e_a|` on `ℝ^q` (sup norm). -/
lemma opNorm_pi_le_sum {q : ℕ} (T : (Fin q → ℝ) →L[ℝ] ℝ) : ‖T‖ ≤ ∑ a, |T (Pi.single a 1)| := by
  refine T.opNorm_le_bound (Finset.sum_nonneg fun a _ => abs_nonneg _) fun v => ?_
  have hv : v = ∑ a, v a • (Pi.single a (1 : ℝ) : Fin q → ℝ) := by
    ext b; simp [Pi.single_apply]
  conv_lhs => rw [hv]
  rw [map_sum]
  calc ‖∑ a, T (v a • (Pi.single a (1 : ℝ) : Fin q → ℝ))‖
      ≤ ∑ a, ‖T (v a • (Pi.single a (1 : ℝ) : Fin q → ℝ))‖ := norm_sum_le _ _
    _ ≤ ∑ a, |T (Pi.single a 1)| * ‖v‖ := Finset.sum_le_sum fun a _ => by
        rw [map_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_comm]
        exact mul_le_mul_of_nonneg_left (by simpa using norm_le_pi_norm v a) (abs_nonneg _)
    _ = _ := by rw [Finset.sum_mul]

variable {r d p : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

section cnHC1

variable {L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    {H H' : Set (P3Vec r)} {η0 : P3Vec r} {γ' CN : ℝ}
    {dηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {dηpd : P3Vec r → Jet p → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}

variable (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd) (hU : IsOpen U) (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U)
    (N : ℕ → ℕ) (Δ : ℕ → Fin (p + 2) → ℝ) (noise : Option (Fin (p + 2))) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hΔ : ∀ n a, 0 < Δ n a) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n))

/-- The centred jet `A_h(ϑ₀ + Δₙu)` (unclipped). -/
noncomputable abbrev cnY (n : ℕ) (u : Fin (p + 2) → ℝ) : Jet p :=
  cent x₀.2.2 (h n) ((centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η0).pt n (WithLp.toLp 2 u))

/-- The linear part of `cnY`. -/
noncomputable abbrev cnDY (n : ℕ) : (Fin (p + 2) → ℝ) →L[ℝ] Jet p :=
  (centLinCLM (h n)).comp (diagCLM ((centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η0).Δ n))

lemma cnY_hasFDerivAt (n : ℕ) (u : Fin (p + 2) → ℝ) :
    HasFDerivAt (cnY hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm n) (cnDY hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm n) u := by
  set S0 := centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η0
  have h1 := (hasFDerivAt_cent (p := p) x₀.2.2 (h n) (p3Loc (WithLp.ofLp S0.ϑ0) (S0.Δ n) u)).comp u
    (hasFDerivAt_p3Loc (WithLp.ofLp S0.ϑ0) (S0.Δ n) u)
  refine h1.congr_of_eventuallyEq (Eventually.of_forall fun v => ?_)
  show cent x₀.2.2 (h n) (S0.pt n (WithLp.toLp 2 v)) = cent x₀.2.2 (h n) (WithLp.toLp 2 (p3Loc (WithLp.ofLp S0.ϑ0) (S0.Δ n) v))
  rw [S0.pt_toLp_eq]

/-- The base density `F_{0,η₀}(x)`. -/
noncomputable abbrev cnF0x (n : ℕ) (x : E × Fin 2) : ℝ :=
  (centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η0).toFoldCov.F n 0 η0 x.1

/-- The unclipped joint symbol `Ψ(u,η) = (∑_q e^{L_η(cnY u, ω_q)}) / F_{0,η₀}(x) - 1`. -/
noncomputable abbrev cnPsi (n : ℕ) (x : E × Fin 2) (w : (Fin (p + 2) → ℝ) × P3Vec r) : ℝ :=
  foldSum (h n) (fun ξ => Real.exp (L w.2 (cnY hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm n w.1) ξ)) (WithLp.ofLp x.1) *
    (cnF0x hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm n x)⁻¹ - 1

/-- The joint derivative field. -/
noncomputable def cnDj (n : ℕ) (w : (Fin (p + 2) → ℝ) × P3Vec r) (x : E × Fin 2) :
    ((Fin (p + 2) → ℝ) × P3Vec r) →L[ℝ] ℝ :=
  (cnF0x hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm n x)⁻¹ •
    (jFoldD L (h n) (WithLp.ofLp x.1) (cnY hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm n w.1, w.2)).comp
      (((cnDY hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm n).comp
        (ContinuousLinearMap.fst ℝ (Fin (p + 2) → ℝ) (P3Vec r))).prod
        (ContinuousLinearMap.snd ℝ (Fin (p + 2) → ℝ) (P3Vec r)))

/-- On `𝒰ₙ`: `cnY u ∈ U` and `β_{cnY u} > d/2`. -/
lemma cnY_mem {n : ℕ} {u : Fin (p + 2) → ℝ}
    (hu : (centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η0).pt n (WithLp.toLp 2 u) ∈
      (centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η0).Θ' n) :
    cnY hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm n u ∈ U ∧
      (d : ℝ) / 2 < (cnY hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm n u).2.2 := by
  set S0 := centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η0
  have hv := S0.ptS_mem n (WithLp.toLp 2 u)
  rw [S0.ptS_of_mem hu] at hv
  refine ⟨hv.1.1, ?_⟩
  have h2 : |(jetOf (S0.pt n (WithLp.toLp 2 u))).2.2 - x₀.2.2| < cmEps d x₀ / 2 := hv.2
  have hdec := (hH.E η0 hH.η0_mem).decay
  have has : (d : ℝ) < 2 * x₀.2.2 - cmEps d x₀ := by unfold cmEps; linarith
  have e : (cnY hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm n u).2.2 = (jetOf (S0.pt n (WithLp.toLp 2 u))).2.2 := rfl
  rw [e]
  have := (abs_lt.1 h2).1
  linarith

/-- **`r = Ψ` on `𝒰ₙ × H`.** -/
lemma cnRepJ_r_eq (Cs : ℝ) (n : ℕ) {u : Fin (p + 2) → ℝ}
    (hu : (centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η0).pt n (WithLp.toLp 2 u) ∈
      (centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η0).Θ' n) {η : P3Vec r} (hη : η ∈ H) (x : E × Fin 2) :
    (cnRepJ hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm (γ := γ) Cs).r n u η x =
      cnPsi hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm n x (u, η) := by
  set S0 := centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η0
  unfold cnRepJ
  rw [centNuisRep_r, centSlice_F hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm hη n (WithLp.toLp 2 u),
    S0.ptS_of_mem hu, div_eq_mul_inv]
  rfl

/-- **Joint Fréchet derivative of `Ψ`** at `(u,η)`, `u ∈ 𝒰ₙ`, `η ∈ H'`, and continuity of the derivative field. -/
theorem cnPsi_hasFDerivAt (n : ℕ) (x : E × Fin 2) {u : Fin (p + 2) → ℝ}
    (hu : (centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η0).pt n (WithLp.toLp 2 u) ∈
      (centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η0).Θ' n) {η : P3Vec r} (hη : η ∈ H') :
    HasFDerivAt (cnPsi hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm n x)
        (cnDj hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm n (u, η) x) (u, η) ∧
      ContinuousAt (fun w => cnDj hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm n w x) (u, η) := by
  obtain ⟨hYU, hYβ⟩ := cnY_mem hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm hu
  obtain ⟨hΦ, hc⟩ := hH.foldSum_joint hU hUc hx₀ hYU hYβ hη (hh n) (WithLp.ofLp x.1)
  have hG : HasFDerivAt (fun w : (Fin (p + 2) → ℝ) × P3Vec r =>
      (cnY hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm n w.1, w.2))
      (((cnDY hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm n).comp
        (ContinuousLinearMap.fst ℝ (Fin (p + 2) → ℝ) (P3Vec r))).prod
        (ContinuousLinearMap.snd ℝ (Fin (p + 2) → ℝ) (P3Vec r))) (u, η) :=
    ((cnY_hasFDerivAt hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm n u).comp (u, η) hasFDerivAt_fst).prodMk
      hasFDerivAt_snd
  refine ⟨?_, ?_⟩
  · have h1 := ((hΦ.comp (u, η) hG).mul_const (cnF0x hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm n x)⁻¹).sub_const 1
    exact h1
  have hYc : Continuous (fun w : (Fin (p + 2) → ℝ) × P3Vec r =>
      (cnY hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm n w.1, w.2)) :=
    (continuous_iff_continuousAt.2 fun w =>
      ((cnY_hasFDerivAt hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm n w.1).continuousAt).comp
        continuous_fst.continuousAt).prodMk continuous_snd
  have hcomp : ContinuousAt (fun w : (Fin (p + 2) → ℝ) × P3Vec r =>
      jFoldD L (h n) (WithLp.ofLp x.1) (cnY hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm n w.1, w.2)) (u, η) :=
    ContinuousAt.comp (g := jFoldD L (h n) (WithLp.ofLp x.1)) hc hYc.continuousAt
  have e : (fun w => cnDj hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm n w x) = fun w =>
      (cnF0x hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm n x)⁻¹ •
        (jFoldD L (h n) (WithLp.ofLp x.1) (cnY hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm n w.1, w.2)).comp
          (((cnDY hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm n).comp
            (ContinuousLinearMap.fst ℝ (Fin (p + 2) → ℝ) (P3Vec r))).prod
            (ContinuousLinearMap.snd ℝ (Fin (p + 2) → ℝ) (P3Vec r))) := by
    funext w; unfold cnDj; rfl
  rw [e]
  exact (hcomp.clm_comp (continuousAt_const (y := ((cnDY hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm n).comp
            (ContinuousLinearMap.fst ℝ (Fin (p + 2) → ℝ) (P3Vec r))).prod
            (ContinuousLinearMap.snd ℝ (Fin (p + 2) → ℝ) (P3Vec r))))).const_smul
    (cnF0x hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm n x)⁻¹

/-- The joint derivative of `r` within `𝒰ₙ × H` is `cnDj`. -/
theorem cnRepJ_hasFDerivWithinAt_joint (Cs : ℝ) (n : ℕ) (x : E × Fin 2) {u : Fin (p + 2) → ℝ}
    (hu : (centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η0).pt n (WithLp.toLp 2 u) ∈
      (centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η0).Θ' n) {η : P3Vec r} (hη : η ∈ H) :
    HasFDerivWithinAt (fun w : (Fin (p + 2) → ℝ) × P3Vec r =>
        (cnRepJ hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm (γ := γ) Cs).r n w.1 w.2 x)
      (cnDj hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm n (u, η) x)
      ({v | (centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η0).pt n (WithLp.toLp 2 v) ∈
        (centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η0).Θ' n} ×ˢ H) (u, η) :=
  ((cnPsi_hasFDerivAt hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm n x hu (hH.H_sub hη)).1.hasFDerivWithinAt).congr
    (fun w hw => cnRepJ_r_eq hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm Cs n hw.1 hw.2 x)
    (cnRepJ_r_eq hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm Cs n hu hη x)

/-- `x ↦ cnDj n (u,η) x` is a.e.-strongly measurable (difference quotients of the measurable `r`). -/
theorem cnDj_aesm (hHc : Convex ℝ H) (hHi : (interior H).Nonempty) (Cs : ℝ) (n : ℕ) {u : Fin (p + 2) → ℝ}
    (hu : (centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η0).pt n (WithLp.toLp 2 u) ∈
      (centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η0).Θ' n) {η : P3Vec r} (hη : η ∈ H) :
    AEStronglyMeasurable (fun x => cnDj hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm n (u, η) x)
      ((cnRepJ hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm (γ := γ) Cs).ν n) :=
  aesm_fderivWithin_prod ((centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η0).isOpen_locSet n) hHc hHi
    (Set.mk_mem_prod hu hη)
    (f := fun w x => (cnRepJ hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm (γ := γ) Cs).r n w.1 w.2 x)
    (fun w' => centNuisRep_r_meas hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm
      (DrJ := cnDr hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm)
      (D2rJ := cnD2r hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm) (MeJ := cnMe (γ := γ) Δ h Cs) (ρJ := l2RhoD h)
      n w'.1 w'.2)
    (fun x => cnRepJ_hasFDerivWithinAt_joint hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm Cs n x hu hη)

/-- The `η`-block of `cnDj` is `cnLη` (unique derivatives within the convex `H` with nonempty interior). -/
theorem cnDj_inr (hHc : Convex ℝ H) (hHi : (interior H).Nonempty) (n : ℕ) {u : Fin (p + 2) → ℝ}
    (hu : (centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η0).pt n (WithLp.toLp 2 u) ∈
      (centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η0).Θ' n) {η : P3Vec r} (hη : η ∈ H) (x : E × Fin 2) :
    (cnDj hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm n (u, η) x).comp
      (ContinuousLinearMap.inr ℝ (Fin (p + 2) → ℝ) (P3Vec r)) = cnLη hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm n u η x := by
  have h1 := (cnPsi_hasFDerivAt hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm n x hu (hH.H_sub hη)).1.comp η
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) u η)
  have h1' : HasFDerivWithinAt (fun e => (cnRepJ hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm (γ := γ) 0).r n u e x)
      ((cnDj hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm n (u, η) x).comp
        (ContinuousLinearMap.inr ℝ (Fin (p + 2) → ℝ) (P3Vec r))) H η :=
    h1.hasFDerivWithinAt.congr (fun e he => cnRepJ_r_eq hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm 0 n hu he x)
      (cnRepJ_r_eq hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm 0 n hu hη x)
  have h2 := centNuisRep_cnLη_hasFDerivWithinAt hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm
    (DrJ := cnDr hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm)
    (D2rJ := cnD2r hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm) (MeJ := cnMe (γ := γ) Δ h 0) n u hu hη x
  exact (uniqueDiffOn_convex hHc hHi η hη).eq h1' h2

/-- The `u`-block of `cnDj` is `cnDr` (`∂_ur = cnDr` on the near set, from (E) of `cnRepJ`). -/
theorem cnDj_inl (hHU : AssHSU L x₀ U γ H H' η0 γ' CN dηL dηpd) (Knear : ℝ) (hKnear : 0 ≤ Knear) (n : ℕ)
    {u : Fin (p + 2) → ℝ} (hu : u ∈ cnNear_K hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm Knear n)
    {η : P3Vec r} (hη : η ∈ H) (x : E × Fin 2) :
    (cnDj hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm n (u, η) x).comp
      (ContinuousLinearMap.inl ℝ (Fin (p + 2) → ℝ) (P3Vec r)) = cnDr hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm n u η x := by
  obtain ⟨Cb, hCb, hE⟩ := cnRepJ_ept_K hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm Knear hKnear (γ := γ) hHU
  have h2 : HasFDerivAt (fun v => (cnRepJ hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm (γ := γ) Cb).r n v η x)
      (cnDr hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm n u η x) u :=
    (hE Cb le_rfl n u hu.1 hu.2 η hη x).1
  have h1 := (cnPsi_hasFDerivAt hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm n x hu.1 (hH.H_sub hη)).1.comp u
    (hasFDerivAt_prodMk_left (𝕜 := ℝ) u η)
  have hA := ((centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η0).isOpen_locSet n).mem_nhds hu.1
  have h1' : HasFDerivAt (fun v => (cnRepJ hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm (γ := γ) Cb).r n v η x)
      ((cnDj hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm n (u, η) x).comp
        (ContinuousLinearMap.inl ℝ (Fin (p + 2) → ℝ) (P3Vec r))) u :=
    h1.congr_of_eventuallyEq (Filter.mem_of_superset hA fun v hv =>
      cnRepJ_r_eq hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm Cb n hv hη x)
  exact h1'.unique h2

/-- **`HC1on` of `cnRepJ` on `cnNear_K K₀ × H`** (joint `C¹` in `(u,η)` with a continuous, measurable, bounded
derivative), from the paper's assumptions (see the module docstring). -/
theorem cnRepJ_HC1on_K (hHU : AssHSU L x₀ U γ H H' η0 γ' CN dηL dηpd) (hHc : Convex ℝ H)
    (hHi : (interior H).Nonempty) (Knear : ℝ) (hKnear : 0 ≤ Knear) (Cs : ℝ) :
    (cnRepJ hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm (γ := γ) Cs).HC1on
      (cnNear_K hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm Knear) H := by
  obtain ⟨K1, hK1, hb1⟩ := cnDr_bound_K hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm Knear hKnear (γ := γ)
  obtain ⟨Cn, hev⟩ := cnLη_norm_le_near_K hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm Knear hKnear hHc hHi
  filter_upwards [hev] with n hn
  obtain ⟨Benv, hBenv⟩ := centEnv_bdd (d := d) (γ := γ) (fun j => ((hH.F η0 hH.η0_mem).order j).1) (hh n) (hh1 n)
  have hγ' : 0 ≤ γ' := by
    have := hH.γ'_gt; have : (0 : ℝ) ≤ (d : ℝ) / 2 := by positivity
    linarith
  have hsub : cnNear_K hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm Knear n ×ˢ H ⊆
      {v | (centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η0).pt n (WithLp.toLp 2 v) ∈
        (centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η0).Θ' n} ×ˢ H :=
    fun w hw => ⟨hw.1.1, hw.2⟩
  refine ⟨fun w x => cnDj hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm n w x,
    ∑ a, K1 * (Δ n a * Benv) + max Cn 0, ?_, ?_, ?_, ?_⟩
  · rintro x ⟨u, η⟩ hw
    exact (cnRepJ_hasFDerivWithinAt_joint hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm Cs n x hw.1.1 hw.2).mono hsub
  · intro x
    rintro ⟨u, η⟩ hw
    exact (cnPsi_hasFDerivAt hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm n x hw.1.1 (hH.H_sub hw.2)).2.continuousWithinAt
  · rintro ⟨u, η⟩ hw
    exact cnDj_aesm hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm hHc hHi Cs n hw.1.1 hw.2
  · rintro x ⟨u, η⟩ hw
    have hT := norm_clm_prod_le (cnDj hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm n (u, η) x)
    rw [cnDj_inl hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm hHU Knear hKnear n hw.1 hw.2 x,
      cnDj_inr hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm hHc hHi n hw.1.1 hw.2 x] at hT
    have h1 : ‖cnDr hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm n u η x‖ ≤ ∑ a, K1 * (Δ n a * Benv) := by
      refine (opNorm_pi_le_sum _).trans (Finset.sum_le_sum fun a _ => ?_)
      refine (hb1 n u hw.1.1 hw.1.2 η x a).trans ?_
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hBenv a _) (hΔ n a).le) hK1
    have h2 : ‖cnLη hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm n u η x‖ ≤ max Cn 0 := by
      refine (hn u hw.1 η hw.2 x).trans ?_
      have hw1 : wN γ' (l2RhoD h n x) ≤ 1 := by
        unfold wN
        exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [abs_nonneg (l2RhoD h n x)]) (by linarith)
      have hw0 : 0 ≤ wN γ' (l2RhoD h n x) := by unfold wN; exact Real.rpow_nonneg (by positivity) _
      calc Cn * wN γ' (l2RhoD h n x) ≤ max Cn 0 * wN γ' (l2RhoD h n x) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) hw0
        _ ≤ max Cn 0 * 1 := mul_le_mul_of_nonneg_left hw1 (le_max_right _ _)
        _ = max Cn 0 := mul_one _
    linarith

/-- **`RegDer` of `cnRepJ` on `cnNear_K K₀ × H`** with the field `cnLη`. -/
theorem cnRepJ_RegDer_K (hHU : AssHSU L x₀ U γ H H' η0 γ' CN dηL dηpd) (hHc : Convex ℝ H)
    (hHi : (interior H).Nonempty) (Knear : ℝ) (hKnear : 0 ≤ Knear) (Cs : ℝ) :
    (cnRepJ hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm (γ := γ) Cs).RegDer
      (cnNear_K hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm Knear) H
      (cnLη hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm) := by
  refine Eventually.of_forall fun n u hu η hη => ⟨?_, ?_⟩
  · have e : (cnRepJ hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm (γ := γ) Cs).Dr n u η = fun x =>
        (cnDj hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm n (u, η) x).comp
          (ContinuousLinearMap.inl ℝ (Fin (p + 2) → ℝ) (P3Vec r)) := funext fun x =>
      (cnDj_inl hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm hHU Knear hKnear n hu hη x).symm
    rw [e]
    exact (continuous_id.clm_comp continuous_const).comp_aestronglyMeasurable
      (cnDj_aesm hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm hHc hHi Cs n hu.1 hη)
  · have e : cnLη hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm n u η = fun x =>
        (cnDj hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm n (u, η) x).comp
          (ContinuousLinearMap.inr ℝ (Fin (p + 2) → ℝ) (P3Vec r)) := funext fun x =>
      (cnDj_inr hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm hHc hHi n hu.1 hη x).symm
    rw [e]
    exact (continuous_id.clm_comp continuous_const).comp_aestronglyMeasurable
      (cnDj_aesm hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm hHc hHi Cs n hu.1 hη)

/-- **`P3RegMatchesL2` for `cnRepJ`, unconditional**: `cnRepJ_regMatchesL2_of_K` with `HC1on` (`cnRepJ_HC1on_K`) and
`RegDer` (`cnRepJ_RegDer_K`) discharged. -/
theorem cnRepJ_regMatchesL2_K (hHU : AssHSU L x₀ U γ H H' η0 γ' CN dηL dηpd) (hHc : Convex ℝ H)
    (hHi : (interior H).Nonempty) (Knear : ℝ) (hKnear : 0 ≤ Knear) {Dd : Set E} (hDd : Bornology.IsBounded Dd)
    (hDd0 : 0 < (volume (closure Dd)).toReal) (hgrid : ∀ n j, h n • zE (m n j) ∈ Dd) (Cs Cn : ℝ)
    (A0 A : P3Atoms (p + 2) r N)
    (hEA : ∀ n u η, A.envE n u η →
      (cnRepJ hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm (γ := γ) Cs).Ept n u.ofLp η)
    (hNA : ∀ n u η, A.nuis1 n u η →
      (cnNuisAtoms_K hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm Knear (γ := γ) Cs Cn A0).nuis1 n u η) :
    P3RegMatchesL2 ((centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.toModel A)
      (cnRepJ hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm (γ := γ) Cs) :=
  cnRepJ_regMatchesL2_of_K hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm Knear hKnear hDd hDd0 hgrid Cs Cn A0 A hEA hNA
    (cnRepJ_HC1on_K hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm hHU hHc hHi Knear hKnear Cs)
    (cnRepJ_RegDer_K hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm hHU hHc hHi Knear hKnear Cs)

end cnHC1

end MLEJets.Bridge
