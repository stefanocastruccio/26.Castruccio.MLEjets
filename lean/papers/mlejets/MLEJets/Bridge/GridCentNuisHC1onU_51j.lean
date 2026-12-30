import MLEJets.Bridge.GridCentNuisHypNU_51j
import MLEJets.Bridge.GridCentNuisHC1on_K51d

/-!
# `HC1on`, `RegDer` of `cnRepJU` on `cnNearU_K K₀ × H`

Re-run of `GridCentNuisHC1on_K51d` on `centNuisCovU` (names suffixed `U`).

No `sorry`, no `axiom`.
-/


namespace MLEJets.Bridge

open Real Topology Filter MeasureTheory Matrix MLEJets.Partials19b GaussianLean GaussianLean.Skeleton
open GaussianLean.L2Compression GaussianLean.Poisson

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {r d p : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

section cnHC1

variable {L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    {H H' : Set (P3Vec r)} {η0 : P3Vec r} {γ' CN : ℝ}
    {dηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {dηpd : P3Vec r → Jet p → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}

variable (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd) (hKη : ∀ e ∈ H, centAssKi (L e) U γ) (hU : IsOpen U)
    (hx₀ : x₀ ∈ U)
    (N : ℕ → ℕ) (Δ : ℕ → Fin (p + 2) → ℝ) (noise : Option (Fin (p + 2))) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hΔ : ∀ n a, 0 < Δ n a) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n))

/-- The centred jet `A_h(ϑ₀ + Δₙu)` (unclipped). -/
noncomputable abbrev cnYU (n : ℕ) (u : Fin (p + 2) → ℝ) : Jet p :=
  cent x₀.2.2 (h n) ((centSliceU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm η0).pt n (WithLp.toLp 2 u))

/-- The linear part of `cnYU`. -/
noncomputable abbrev cnDYU (n : ℕ) : (Fin (p + 2) → ℝ) →L[ℝ] Jet p :=
  (centLinCLM (h n)).comp (diagCLM ((centSliceU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm η0).Δ n))

lemma cnY_hasFDerivAtU (n : ℕ) (u : Fin (p + 2) → ℝ) :
    HasFDerivAt (cnYU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm n) (cnDYU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm n) u := by
  set S0 := centSliceU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm η0
  have h1 := (hasFDerivAt_cent (p := p) x₀.2.2 (h n) (p3Loc (WithLp.ofLp S0.ϑ0) (S0.Δ n) u)).comp u
    (hasFDerivAt_p3Loc (WithLp.ofLp S0.ϑ0) (S0.Δ n) u)
  refine h1.congr_of_eventuallyEq (Eventually.of_forall fun v => ?_)
  show cent x₀.2.2 (h n) (S0.pt n (WithLp.toLp 2 v)) = cent x₀.2.2 (h n) (WithLp.toLp 2 (p3Loc (WithLp.ofLp S0.ϑ0) (S0.Δ n) v))
  rw [S0.pt_toLp_eq]

/-- The base density `F_{0,η₀}(x)`. -/
noncomputable abbrev cnF0xU (n : ℕ) (x : E × Fin 2) : ℝ :=
  (centSliceU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm η0).toFoldCov.F n 0 η0 x.1

/-- The unclipped joint symbol `Ψ(u,η) = (∑_q e^{L_η(cnYU u, ω_q)}) / F_{0,η₀}(x) - 1`. -/
noncomputable abbrev cnPsiU (n : ℕ) (x : E × Fin 2) (w : (Fin (p + 2) → ℝ) × P3Vec r) : ℝ :=
  foldSum (h n) (fun ξ => Real.exp (L w.2 (cnYU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm n w.1) ξ)) (WithLp.ofLp x.1) *
    (cnF0xU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm n x)⁻¹ - 1

/-- The joint derivative field. -/
noncomputable def cnDjU (n : ℕ) (w : (Fin (p + 2) → ℝ) × P3Vec r) (x : E × Fin 2) :
    ((Fin (p + 2) → ℝ) × P3Vec r) →L[ℝ] ℝ :=
  (cnF0xU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm n x)⁻¹ •
    (jFoldD L (h n) (WithLp.ofLp x.1) (cnYU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm n w.1, w.2)).comp
      (((cnDYU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm n).comp
        (ContinuousLinearMap.fst ℝ (Fin (p + 2) → ℝ) (P3Vec r))).prod
        (ContinuousLinearMap.snd ℝ (Fin (p + 2) → ℝ) (P3Vec r)))

/-- On `𝒰ₙ`: `cnYU u ∈ U` and `β_{cnYU u} > d/2`. -/
lemma cnY_memU {n : ℕ} {u : Fin (p + 2) → ℝ}
    (hu : (centSliceU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm η0).pt n (WithLp.toLp 2 u) ∈
      (centSliceU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm η0).Θ' n) :
    cnYU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm n u ∈ U ∧
      (d : ℝ) / 2 < (cnYU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm n u).2.2 := by
  set S0 := centSliceU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm η0
  have hv := S0.ptS_mem n (WithLp.toLp 2 u)
  rw [S0.ptS_of_mem hu] at hv
  refine ⟨hv, ?_⟩
  obtain ⟨⟨βm, hβm, hβU⟩, -⟩ := hKη η0 hH.η0_mem
  exact lt_of_lt_of_le hβm (hβU _ hv)

/-- **`r = Ψ` on `𝒰ₙ × H`.** -/
lemma cnRepJ_r_eqU (Cs : ℝ) (n : ℕ) {u : Fin (p + 2) → ℝ}
    (hu : (centSliceU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm η0).pt n (WithLp.toLp 2 u) ∈
      (centSliceU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm η0).Θ' n) {η : P3Vec r} (hη : η ∈ H) (x : E × Fin 2) :
    (cnRepJU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm (γ := γ) Cs).r n u η x =
      cnPsiU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm n x (u, η) := by
  set S0 := centSliceU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm η0
  unfold cnRepJU
  rw [centNuisRep_rU, centSlice_FU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm hη n (WithLp.toLp 2 u),
    S0.ptS_of_mem hu, div_eq_mul_inv]
  rfl

/-- **Joint Fréchet derivative of `Ψ`** at `(u,η)`, `u ∈ 𝒰ₙ`, `η ∈ H'`, and continuity of the derivative field. -/
theorem cnPsi_hasFDerivAtU (hUc : Convex ℝ U) (n : ℕ) (x : E × Fin 2) {u : Fin (p + 2) → ℝ}
    (hu : (centSliceU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm η0).pt n (WithLp.toLp 2 u) ∈
      (centSliceU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm η0).Θ' n) {η : P3Vec r} (hη : η ∈ H') :
    HasFDerivAt (cnPsiU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm n x)
        (cnDjU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm n (u, η) x) (u, η) ∧
      ContinuousAt (fun w => cnDjU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm n w x) (u, η) := by
  obtain ⟨hYU, hYβ⟩ := cnY_memU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm hu
  obtain ⟨hΦ, hc⟩ := hH.foldSum_joint hU hUc hx₀ hYU hYβ hη (hh n) (WithLp.ofLp x.1)
  have hG : HasFDerivAt (fun w : (Fin (p + 2) → ℝ) × P3Vec r =>
      (cnYU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm n w.1, w.2))
      (((cnDYU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm n).comp
        (ContinuousLinearMap.fst ℝ (Fin (p + 2) → ℝ) (P3Vec r))).prod
        (ContinuousLinearMap.snd ℝ (Fin (p + 2) → ℝ) (P3Vec r))) (u, η) :=
    ((cnY_hasFDerivAtU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm n u).comp (u, η) hasFDerivAt_fst).prodMk
      hasFDerivAt_snd
  refine ⟨?_, ?_⟩
  · have h1 := ((hΦ.comp (u, η) hG).mul_const (cnF0xU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm n x)⁻¹).sub_const 1
    exact h1
  have hYc : Continuous (fun w : (Fin (p + 2) → ℝ) × P3Vec r =>
      (cnYU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm n w.1, w.2)) :=
    (continuous_iff_continuousAt.2 fun w =>
      ((cnY_hasFDerivAtU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm n w.1).continuousAt).comp
        continuous_fst.continuousAt).prodMk continuous_snd
  have hcomp : ContinuousAt (fun w : (Fin (p + 2) → ℝ) × P3Vec r =>
      jFoldD L (h n) (WithLp.ofLp x.1) (cnYU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm n w.1, w.2)) (u, η) :=
    ContinuousAt.comp (g := jFoldD L (h n) (WithLp.ofLp x.1)) hc hYc.continuousAt
  have e : (fun w => cnDjU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm n w x) = fun w =>
      (cnF0xU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm n x)⁻¹ •
        (jFoldD L (h n) (WithLp.ofLp x.1) (cnYU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm n w.1, w.2)).comp
          (((cnDYU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm n).comp
            (ContinuousLinearMap.fst ℝ (Fin (p + 2) → ℝ) (P3Vec r))).prod
            (ContinuousLinearMap.snd ℝ (Fin (p + 2) → ℝ) (P3Vec r))) := by
    funext w; unfold cnDjU; rfl
  rw [e]
  exact (hcomp.clm_comp (continuousAt_const (y := ((cnDYU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm n).comp
            (ContinuousLinearMap.fst ℝ (Fin (p + 2) → ℝ) (P3Vec r))).prod
            (ContinuousLinearMap.snd ℝ (Fin (p + 2) → ℝ) (P3Vec r))))).const_smul
    (cnF0xU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm n x)⁻¹

/-- The joint derivative of `r` within `𝒰ₙ × H` is `cnDjU`. -/
theorem cnRepJ_hasFDerivWithinAt_jointU (hUc : Convex ℝ U) (Cs : ℝ) (n : ℕ) (x : E × Fin 2) {u : Fin (p + 2) → ℝ}
    (hu : (centSliceU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm η0).pt n (WithLp.toLp 2 u) ∈
      (centSliceU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm η0).Θ' n) {η : P3Vec r} (hη : η ∈ H) :
    HasFDerivWithinAt (fun w : (Fin (p + 2) → ℝ) × P3Vec r =>
        (cnRepJU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm (γ := γ) Cs).r n w.1 w.2 x)
      (cnDjU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm n (u, η) x)
      ({v | (centSliceU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm η0).pt n (WithLp.toLp 2 v) ∈
        (centSliceU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm η0).Θ' n} ×ˢ H) (u, η) :=
  ((cnPsi_hasFDerivAtU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm hUc n x hu (hH.H_sub hη)).1.hasFDerivWithinAt).congr
    (fun w hw => cnRepJ_r_eqU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm Cs n hw.1 hw.2 x)
    (cnRepJ_r_eqU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm Cs n hu hη x)

/-- `x ↦ cnDjU n (u,η) x` is a.e.-strongly measurable (difference quotients of the measurable `r`). -/
theorem cnDj_aesmU (hUc : Convex ℝ U) (hHc : Convex ℝ H) (hHi : (interior H).Nonempty) (Cs : ℝ) (n : ℕ) {u : Fin (p + 2) → ℝ}
    (hu : (centSliceU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm η0).pt n (WithLp.toLp 2 u) ∈
      (centSliceU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm η0).Θ' n) {η : P3Vec r} (hη : η ∈ H) :
    AEStronglyMeasurable (fun x => cnDjU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm n (u, η) x)
      ((cnRepJU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm (γ := γ) Cs).ν n) :=
  aesm_fderivWithin_prod ((centSliceU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm η0).isOpen_locSet n) hHc hHi
    (Set.mk_mem_prod hu hη)
    (f := fun w x => (cnRepJU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm (γ := γ) Cs).r n w.1 w.2 x)
    (fun w' => centNuisRep_r_measU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm
      (DrJ := cnDrU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm)
      (D2rJ := cnD2rU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm) (MeJ := cnMe (γ := γ) Δ h Cs) (ρJ := l2RhoD h)
      n w'.1 w'.2)
    (fun x => cnRepJ_hasFDerivWithinAt_jointU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm hUc Cs n x hu hη)

/-- The `η`-block of `cnDjU` is `cnLηU` (unique derivatives within the convex `H` with nonempty interior). -/
theorem cnDj_inrU (hUc : Convex ℝ U) (hHc : Convex ℝ H) (hHi : (interior H).Nonempty) (n : ℕ) {u : Fin (p + 2) → ℝ}
    (hu : (centSliceU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm η0).pt n (WithLp.toLp 2 u) ∈
      (centSliceU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm η0).Θ' n) {η : P3Vec r} (hη : η ∈ H) (x : E × Fin 2) :
    (cnDjU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm n (u, η) x).comp
      (ContinuousLinearMap.inr ℝ (Fin (p + 2) → ℝ) (P3Vec r)) = cnLηU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm n u η x := by
  have h1 := (cnPsi_hasFDerivAtU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm hUc n x hu (hH.H_sub hη)).1.comp η
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) u η)
  have h1' : HasFDerivWithinAt (fun e => (cnRepJU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm (γ := γ) 0).r n u e x)
      ((cnDjU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm n (u, η) x).comp
        (ContinuousLinearMap.inr ℝ (Fin (p + 2) → ℝ) (P3Vec r))) H η :=
    h1.hasFDerivWithinAt.congr (fun e he => cnRepJ_r_eqU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm 0 n hu he x)
      (cnRepJ_r_eqU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm 0 n hu hη x)
  have h2 := centNuisRep_cnLη_hasFDerivWithinAtU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm
    (DrJ := cnDrU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm)
    (D2rJ := cnD2rU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm) (MeJ := cnMe (γ := γ) Δ h 0) n u hu hη x
  exact (uniqueDiffOn_convex hHc hHi η hη).eq h1' h2

/-- The `u`-block of `cnDjU` is `cnDrU` (`∂_ur = cnDrU` on the near set, from (E) of `cnRepJU`). -/
theorem cnDj_inlU (hUc : Convex ℝ U) (hHU : AssHSU L x₀ U γ H H' η0 γ' CN dηL dηpd) (Knear : ℝ) (hKnear : 0 ≤ Knear) (n : ℕ)
    {u : Fin (p + 2) → ℝ} (hu : u ∈ cnNearU_K hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm Knear n)
    {η : P3Vec r} (hη : η ∈ H) (x : E × Fin 2) :
    (cnDjU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm n (u, η) x).comp
      (ContinuousLinearMap.inl ℝ (Fin (p + 2) → ℝ) (P3Vec r)) = cnDrU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm n u η x := by
  obtain ⟨Cb, hCb, hE⟩ := cnRepJ_ept_KU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm Knear hKnear (γ := γ) hHU
  have h2 : HasFDerivAt (fun v => (cnRepJU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm (γ := γ) Cb).r n v η x)
      (cnDrU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm n u η x) u :=
    (hE Cb le_rfl n u hu.1 hu.2.1 hu.2.2 η hη x).1
  have h1 := (cnPsi_hasFDerivAtU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm hUc n x hu.1 (hH.H_sub hη)).1.comp u
    (hasFDerivAt_prodMk_left (𝕜 := ℝ) u η)
  have hA := ((centSliceU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm η0).isOpen_locSet n).mem_nhds hu.1
  have h1' : HasFDerivAt (fun v => (cnRepJU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm (γ := γ) Cb).r n v η x)
      ((cnDjU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm n (u, η) x).comp
        (ContinuousLinearMap.inl ℝ (Fin (p + 2) → ℝ) (P3Vec r))) u :=
    h1.congr_of_eventuallyEq (Filter.mem_of_superset hA fun v hv =>
      cnRepJ_r_eqU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm Cb n hv hη x)
  exact h1'.unique h2

/-- **`HC1on` of `cnRepJU` on `cnNearU_K K₀ × H`** (joint `C¹` in `(u,η)` with a continuous, measurable, bounded
derivative), from the paper's assumptions (see the module docstring). -/
theorem cnRepJ_HC1on_KU (hUc : Convex ℝ U) (hHU : AssHSU L x₀ U γ H H' η0 γ' CN dηL dηpd) (hHc : Convex ℝ H)
    (hHi : (interior H).Nonempty) (Knear : ℝ) (hKnear : 0 ≤ Knear) (Cs : ℝ) :
    (cnRepJU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm (γ := γ) Cs).HC1on
      (cnNearU_K hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm Knear) H := by
  obtain ⟨K1, hK1, hb1⟩ := cnDr_bound_KU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm Knear hKnear (γ := γ)
  obtain ⟨Cn, hev⟩ := cnLη_norm_le_near_KU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm Knear hKnear hUc hHc hHi
  filter_upwards [hev] with n hn
  obtain ⟨Benv, hBenv⟩ := centEnv_bdd (d := d) (γ := γ) (fun j => ((hH.F η0 hH.η0_mem).order j).1) (hh n) (hh1 n)
  have hγ' : 0 ≤ γ' := by
    have := hH.γ'_gt; have : (0 : ℝ) ≤ (d : ℝ) / 2 := by positivity
    linarith
  have hsub : cnNearU_K hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm Knear n ×ˢ H ⊆
      {v | (centSliceU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm η0).pt n (WithLp.toLp 2 v) ∈
        (centSliceU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm η0).Θ' n} ×ˢ H :=
    fun w hw => ⟨hw.1.1, hw.2⟩
  refine ⟨fun w x => cnDjU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm n w x,
    ∑ a, K1 * (Δ n a * Benv) + max Cn 0, ?_, ?_, ?_, ?_⟩
  · rintro x ⟨u, η⟩ hw
    exact (cnRepJ_hasFDerivWithinAt_jointU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm hUc Cs n x hw.1.1 hw.2).mono hsub
  · intro x
    rintro ⟨u, η⟩ hw
    exact (cnPsi_hasFDerivAtU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm hUc n x hw.1.1 (hH.H_sub hw.2)).2.continuousWithinAt
  · rintro ⟨u, η⟩ hw
    exact cnDj_aesmU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm hUc hHc hHi Cs n hw.1.1 hw.2
  · rintro x ⟨u, η⟩ hw
    have hT := norm_clm_prod_le (cnDjU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm n (u, η) x)
    rw [cnDj_inlU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm hUc hHU Knear hKnear n hw.1 hw.2 x,
      cnDj_inrU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm hUc hHc hHi n hw.1.1 hw.2 x] at hT
    have h1 : ‖cnDrU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm n u η x‖ ≤ ∑ a, K1 * (Δ n a * Benv) := by
      refine (opNorm_pi_le_sum _).trans (Finset.sum_le_sum fun a _ => ?_)
      refine (hb1 n u hw.1.1 hw.1.2.1 hw.1.2.2 η x a).trans ?_
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hBenv a _) (hΔ n a).le) hK1
    have h2 : ‖cnLηU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm n u η x‖ ≤ max Cn 0 := by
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

/-- **`RegDer` of `cnRepJU` on `cnNearU_K K₀ × H`** with the field `cnLηU`. -/
theorem cnRepJ_RegDer_KU (hUc : Convex ℝ U) (hHU : AssHSU L x₀ U γ H H' η0 γ' CN dηL dηpd) (hHc : Convex ℝ H)
    (hHi : (interior H).Nonempty) (Knear : ℝ) (hKnear : 0 ≤ Knear) (Cs : ℝ) :
    (cnRepJU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm (γ := γ) Cs).RegDer
      (cnNearU_K hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm Knear) H
      (cnLηU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm) := by
  refine Eventually.of_forall fun n u hu η hη => ⟨?_, ?_⟩
  · have e : (cnRepJU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm (γ := γ) Cs).Dr n u η = fun x =>
        (cnDjU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm n (u, η) x).comp
          (ContinuousLinearMap.inl ℝ (Fin (p + 2) → ℝ) (P3Vec r)) := funext fun x =>
      (cnDj_inlU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm hUc hHU Knear hKnear n hu hη x).symm
    rw [e]
    exact (continuous_id.clm_comp continuous_const).comp_aestronglyMeasurable
      (cnDj_aesmU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm hUc hHc hHi Cs n hu.1 hη)
  · have e : cnLηU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm n u η = fun x =>
        (cnDjU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm n (u, η) x).comp
          (ContinuousLinearMap.inr ℝ (Fin (p + 2) → ℝ) (P3Vec r)) := funext fun x =>
      (cnDj_inrU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm hUc hHc hHi n hu.1 hη x).symm
    rw [e]
    exact (continuous_id.clm_comp continuous_const).comp_aestronglyMeasurable
      (cnDj_aesmU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm hUc hHc hHi Cs n hu.1 hη)

/-- **`P3RegMatchesL2` for `cnRepJU`, unconditional**: `cnRepJ_regMatchesL2_of_KU` with `HC1on` (`cnRepJ_HC1on_KU`) and
`RegDer` (`cnRepJ_RegDer_KU`) discharged. -/
theorem cnRepJ_regMatchesL2_KU (hUc : Convex ℝ U) (hHU : AssHSU L x₀ U γ H H' η0 γ' CN dηL dηpd) (hHc : Convex ℝ H)
    (hHi : (interior H).Nonempty) (Knear : ℝ) (hKnear : 0 ≤ Knear) {Dd : Set E} (hDd : Bornology.IsBounded Dd)
    (hDd0 : 0 < (volume (closure Dd)).toReal) (hgrid : ∀ n j, h n • zE (m n j) ∈ Dd) (Cs Cn : ℝ)
    (A0 A : P3Atoms (p + 2) r N)
    (hEA : ∀ n u η, A.envE n u η →
      (cnRepJU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm (γ := γ) Cs).Ept n u.ofLp η)
    (hNA : ∀ n u η, A.nuis1 n u η →
      (cnNuisAtoms_KU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm Knear (γ := γ) Cs Cn A0).nuis1 n u η) :
    P3RegMatchesL2 ((centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.toModel A)
      (cnRepJU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm (γ := γ) Cs) :=
  cnRepJ_regMatchesL2_of_KU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm Knear hKnear hDd hDd0 hgrid Cs Cn A0 A hEA hNA
    (cnRepJ_HC1on_KU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm hUc hHU hHc hHi Knear hKnear Cs)
    (cnRepJ_RegDer_KU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm hUc hHU hHc hHi Knear hKnear Cs)

end cnHC1

end MLEJets.Bridge
