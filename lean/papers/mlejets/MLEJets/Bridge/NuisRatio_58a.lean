import MLEJets.Bridge.NuisDeriv_58a

/-!
# `lem:pc-nuis`: the ratio `r = f_{u,η,h}/F₁ - 1` at one stage and one frequency (58a)

`F₁ = f_{0,η₁,h}(ω)` is the base density (`η₁ = η₀` in (i), (iii); any `η₁ ∈ H` in (ii)).
-/

noncomputable section
set_option autoImplicit false

namespace MLEJets.Bridge

open Real Filter Topology GaussianLean GaussianLean.Skeleton MLEJets.Partials19b

variable {q r d : ℕ}
  {ℓ : (Fin q → ℝ) → P3Vec r → (Fin d → ℝ) → ℝ} {S : Set (Fin q → ℝ)} {H H' : Set (P3Vec r)}
  {η₀ : P3Vec r} {g : Fin q → ℝ} {k : Fin q → ℕ} {γ' : ℝ} {δ : Fin q → ℝ} {A h : ℝ}

/-- `r_{u,η}(ω)`. -/
abbrev rat_58a (ℓ : (Fin q → ℝ) → P3Vec r → (Fin d → ℝ) → ℝ) (h F₁ : ℝ) (ω : Fin d → ℝ) (u : Fin q → ℝ) (e : P3Vec r) : ℝ :=
  foldSum h (fun ξ => Real.exp (ℓ u e ξ)) ω / F₁ - 1

lemma inl_norm_58a (y : Fin q → ℝ) : ‖ContinuousLinearMap.inl ℝ (Fin q → ℝ) (P3Vec r) y‖ ≤ ‖y‖ := by simp [Prod.norm_def]
lemma inr_norm_58a (y : P3Vec r) : ‖ContinuousLinearMap.inr ℝ (Fin q → ℝ) (P3Vec r) y‖ ≤ ‖y‖ := by simp [Prod.norm_def]

/-- The first derivatives of `r` in `u` and in `η` near `(u,e)`. -/
theorem NuisStage_58a.ratio_first (T : NuisStage_58a ℓ S H H' η₀ g k γ' δ A h) {u : Fin q → ℝ} (hu : u ∈ S) {e : P3Vec r} (he : e ∈ H')
    (hdec : Dec_58a (fun ξ => Real.exp (ℓ u e ξ))) (F₁ : ℝ) (ω : Fin d → ℝ) :
    ∃ O ∈ 𝓝 ((u, e) : (Fin q → ℝ) × P3Vec r), O ⊆ S ×ˢ H' ∧ ∀ z ∈ O,
      Summable (fun i => fderiv ℝ (fz_58a ℓ (al_58a h ω i)) z) ∧
      HasFDerivAt (fun v => rat_58a ℓ h F₁ ω v z.2)
        (F₁⁻¹ • ∑' i, resJ_58a (ContinuousLinearMap.inl ℝ _ _) (fderiv ℝ (fz_58a ℓ (al_58a h ω i)) z)) z.1 ∧
      HasFDerivAt (fun e' => rat_58a ℓ h F₁ ω z.1 e')
        (F₁⁻¹ • ∑' i, resJ_58a (ContinuousLinearMap.inr ℝ _ _) (fderiv ℝ (fz_58a ℓ (al_58a h ω i)) z)) z.2 := by
  obtain ⟨ρ, hρ, hsub, hF⟩ := T.first_58a hu he hdec ω
  refine ⟨_, Metric.ball_mem_nhds _ hρ, hsub, fun z hz => ?_⟩
  obtain ⟨hs, hd⟩ := hF z hz
  have hR : HasFDerivAt (fun z : (Fin q → ℝ) × P3Vec r => Fz_58a ℓ h ω z / F₁ - 1)
      (F₁⁻¹ • ∑' i, fderiv ℝ (fz_58a ℓ (al_58a h ω i)) z) z := by
    have h1 := (hd.const_mul F₁⁻¹).sub_const 1
    refine h1.congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
    show _ / F₁ - 1 = F₁⁻¹ * _ - 1
    rw [div_eq_inv_mul]
  refine ⟨hs, ?_, ?_⟩
  · have h1 : HasFDerivAt (fun v : Fin q → ℝ => ((v, z.2) : (Fin q → ℝ) × P3Vec r)) (ContinuousLinearMap.inl ℝ _ _) z.1 :=
      (hasFDerivAt_id z.1).prodMk (hasFDerivAt_const z.2 z.1)
    have h2 := HasFDerivAt.comp (g := fun z : (Fin q → ℝ) × P3Vec r => Fz_58a ℓ h ω z / F₁ - 1) z.1 hR h1
    refine h2.congr_fderiv ?_
    rw [← ContinuousLinearMap.map_tsum (resJ_58a _) hs]; rfl
  · have h1 : HasFDerivAt (fun e' : P3Vec r => ((z.1, e') : (Fin q → ℝ) × P3Vec r)) (ContinuousLinearMap.inr ℝ _ _) z.2 :=
      (hasFDerivAt_const z.1 z.2).prodMk (hasFDerivAt_id z.2)
    have h2 := HasFDerivAt.comp (g := fun z : (Fin q → ℝ) × P3Vec r => Fz_58a ℓ h ω z / F₁ - 1) z.2 hR h1
    refine h2.congr_fderiv ?_
    rw [← ContinuousLinearMap.map_tsum (resJ_58a _) hs]; rfl

/-- `‖F₁⁻¹x‖ ≤ Cs²X` from `‖x‖ ≤ CsXF₀`, `F₀ ≤ CsF₁`. -/
lemma scale_58a {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {x : W} {F₀ F₁ Cs X : ℝ} (hF₁ : 0 < F₁) (hCs : 0 ≤ Cs) (hX : 0 ≤ X)
    (h01 : F₀ ≤ Cs * F₁) (hx : ‖x‖ ≤ Cs * X * F₀) : ‖F₁⁻¹ • x‖ ≤ Cs ^ 2 * X := by
  rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 hF₁).le, inv_mul_le_iff₀ hF₁]
  calc ‖x‖ ≤ Cs * X * F₀ := hx
    _ ≤ Cs * X * (Cs * F₁) := mul_le_mul_of_nonneg_left h01 (by positivity)
    _ = _ := by ring

set_option maxHeartbeats 1600000 in
theorem NuisStage_58a.ratio_mixed (T : NuisStage_58a ℓ S H H' η₀ g k γ' δ A h) {u : Fin q → ℝ} (hu : u ∈ S) {e : P3Vec r} (he : e ∈ H')
    (hdec : Dec_58a (fun ξ => Real.exp (ℓ u e ξ))) (F₁ : ℝ) (ω : Fin d → ℝ) :
    ∃ Lm : (Fin q → ℝ) →L[ℝ] P3Vec r →L[ℝ] ℝ,
      HasFDerivAt (fun v => fderiv ℝ (fun e' => rat_58a ℓ h F₁ ω v e') e) Lm u ∧
      ∀ a, Lm (Pi.single a 1) = F₁⁻¹ • ∑' i, resR_58a _ _ (fderiv ℝ (fderiv ℝ (fz_58a ℓ (al_58a h ω i))) (u, e) (eA_58a r a)) := by
  have hA := T.A_nonneg
  have hsd : 0 ≤ ∑ a, δ a := Finset.sum_nonneg fun a _ => T.δ_nonneg a
  obtain ⟨O, hO, hOs, hR⟩ := T.ratio_first hu he hdec F₁ ω
  obtain ⟨L', hL', hv⟩ := T.slice_58a (ContinuousLinearMap.inr ℝ (Fin q → ℝ) (P3Vec r)) inr_norm_58a hu he hdec (B := A * ∑ a, δ a)
    (by positivity) (fun t ht ξ a w => by
      have h1 := T.b3 t ht e he ξ a w
      rw [second_symm_58a T.O_open (T.c2 ξ) ⟨ht, he⟩] at h1
      refine h1.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      have hl := one_le_lamH h ξ
      have hP := T.P_le ξ a
      have hP0 := T.P_nonneg ξ a
      have hW := GaussianLean.wEnv_le_one T.γ'_nonneg ξ
      have hda : δ a ≤ ∑ a, δ a := Finset.single_le_sum (fun b _ => T.δ_nonneg b) (Finset.mem_univ a)
      rw [mul_assoc A]
      refine mul_le_mul_of_nonneg_left ?_ hA
      calc _ ≤ δ a * (GaussianLean.wEnv (g a) ξ * lamH h ξ ^ k a) * 1 :=
            mul_le_mul_of_nonneg_left hW (mul_nonneg (T.δ_nonneg a) hP0)
        _ ≤ (∑ a, δ a) * lamH h ξ ^ 2 := by
            rw [mul_one]
            exact mul_le_mul hda (hP.trans (by nlinarith)) hP0 hsd) ω
  refine ⟨F₁⁻¹ • L', ?_, fun a => ?_⟩
  · refine (hL'.const_smul F₁⁻¹).congr_of_eventuallyEq ?_
    have hc : Tendsto (fun v : Fin q → ℝ => ((v, e) : (Fin q → ℝ) × P3Vec r)) (𝓝 u) (𝓝 (u, e)) :=
      (continuous_id.prodMk continuous_const).tendsto u
    exact (hc.eventually hO).mono fun v hv => (hR _ hv).2.2.fderiv
  · show F₁⁻¹ • L' (Pi.single a 1) = _
    rw [(hv a).2]; rfl

set_option maxHeartbeats 1600000 in
theorem NuisStage_58a.ratio_uu (T : NuisStage_58a ℓ S H H' η₀ g k γ' δ A h) {u : Fin q → ℝ} (hu : u ∈ S) {e : P3Vec r} (heH : e ∈ H)
    (hdec : Dec_58a (fun ξ => Real.exp (ℓ u e ξ))) (F₁ : ℝ) (ω : Fin d → ℝ) (a : Fin q) :
    ∃ La : (Fin q → ℝ) →L[ℝ] ℝ,
      HasFDerivAt (fun v => fderiv ℝ (fun v' => rat_58a ℓ h F₁ ω v' e) v (Pi.single a 1)) La u ∧
      ∀ b, La (Pi.single b 1) = F₁⁻¹ • ∑' i, fderiv ℝ (fderiv ℝ (fz_58a ℓ (al_58a h ω i))) (u, e) (eA_58a r b) (eA_58a r a) := by
  have he := T.H_sub heH
  have hA := T.A_nonneg
  have hsd : 0 ≤ ∑ a, δ a := Finset.sum_nonneg fun a _ => T.δ_nonneg a
  obtain ⟨O, hO, hOs, hR⟩ := T.ratio_first hu he hdec F₁ ω
  obtain ⟨L', hL', hv⟩ := T.slice_58a (ContinuousLinearMap.inl ℝ (Fin q → ℝ) (P3Vec r)) inl_norm_58a hu he hdec
    (B := A * ((∑ a, δ a) * ∑ a, δ a)) (by positivity) (fun t ht ξ b y => by
      set D : (Fin q → ℝ) →L[ℝ] ℝ := (fderiv ℝ (fderiv ℝ (lz_58a ℓ ξ)) (t, e) (eA_58a r b)).comp (ContinuousLinearMap.inl ℝ _ _)
      have hl := one_le_lamH h ξ
      have h1 : ‖D‖ ≤ A * ((∑ a, δ a) * ∑ a, δ a) * lamH h ξ ^ 2 := by
        refine (clm_norm_le_sum_58a D).trans ?_
        have hdb : δ b ≤ ∑ a, δ a := Finset.single_le_sum (fun b _ => T.δ_nonneg b) (Finset.mem_univ b)
        calc ∑ c, ‖D (Pi.single c 1)‖ ≤ ∑ c, A * ((δ c * lamH h ξ) * ((∑ a, δ a) * lamH h ξ)) := Finset.sum_le_sum fun c _ => by
              refine (T.b4 t ht e heH ξ c b).trans (mul_le_mul_of_nonneg_left ?_ hA)
              exact mul_le_mul (mul_le_mul_of_nonneg_left (T.P_le ξ c) (T.δ_nonneg c)) (mul_le_mul hdb (T.P_le ξ b) (T.P_nonneg ξ b) hsd)
                (mul_nonneg (T.δ_nonneg b) (T.P_nonneg ξ b)) (mul_nonneg (T.δ_nonneg c) (by linarith))
          _ = _ := by rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_mul]; ring
      exact (D.le_opNorm y).trans (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))) ω
  have hea : HasFDerivAt (fun v => (F₁⁻¹ • ∑' i, resJ_58a (ContinuousLinearMap.inl ℝ (Fin q → ℝ) (P3Vec r))
      (fderiv ℝ (fz_58a ℓ (al_58a h ω i)) (v, e))) (Pi.single a (1 : ℝ) : Fin q → ℝ))
      ((ContinuousLinearMap.apply ℝ ℝ (Pi.single a (1 : ℝ) : Fin q → ℝ)).comp (F₁⁻¹ • L')) u :=
    HasFDerivAt.comp (g := fun D : (Fin q → ℝ) →L[ℝ] ℝ => D (Pi.single a 1)) u
      (ContinuousLinearMap.apply ℝ ℝ (Pi.single a (1 : ℝ) : Fin q → ℝ)).hasFDerivAt (hL'.const_smul F₁⁻¹)
  refine ⟨_, hea.congr_of_eventuallyEq ?_, fun b => ?_⟩
  · have hc : Tendsto (fun v : Fin q → ℝ => ((v, e) : (Fin q → ℝ) × P3Vec r)) (𝓝 u) (𝓝 (u, e)) :=
      (continuous_id.prodMk continuous_const).tendsto u
    exact (hc.eventually hO).mono fun v hv =>
      congrArg (fun D : (Fin q → ℝ) →L[ℝ] ℝ => D (Pi.single a 1)) (hR _ hv).2.1.fderiv
  · show F₁⁻¹ • (L' (Pi.single b 1)) (Pi.single a 1) = _
    rw [(hv b).2]
    congr 1
    exact ContinuousLinearMap.map_tsum (ContinuousLinearMap.apply ℝ ℝ (Pi.single a (1 : ℝ) : Fin q → ℝ)) (hv b).1

lemma comp_tsum_58a {ι X Y Z W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z] [NormedAddCommGroup W] [NormedSpace ℝ W] (R : Z →L[ℝ] W) (j : Y →L[ℝ] X)
    {D : ι → X →L[ℝ] Z} (hD : Summable fun i => ‖D i‖) : R.comp ((∑' i, D i).comp j) = ∑' i, R.comp ((D i).comp j) :=
  ContinuousLinearMap.map_tsum ((ContinuousLinearMap.compL ℝ Y Z W R).comp ((ContinuousLinearMap.compL ℝ Y X Z).flip j)) (Summable.of_norm hD)

set_option maxHeartbeats 1600000 in
theorem NuisStage_58a.ratio_second (T : NuisStage_58a ℓ S H H' η₀ g k γ' δ A h) (h5 : NuisSecond_58a ℓ S H' γ' A) {K : Set (P3Vec r)}
    (hK : Convex ℝ K) (hKH : K ⊆ H) {u : Fin q → ℝ} (hu : u ∈ S) {e : P3Vec r} (heK : e ∈ K)
    (hdec : Dec_58a (fun ξ => Real.exp (ℓ u e ξ))) (F₁ : ℝ) (ω : Fin d → ℝ)
    (hsum : Summable (fun i => ‖fderiv ℝ (fderiv ℝ (fz_58a ℓ (al_58a h ω i))) (u, e)‖)) :
    ContDiffWithinAt ℝ 2 (fun z : (Fin q → ℝ) × P3Vec r => rat_58a ℓ h F₁ ω z.1 z.2) (S ×ˢ K) (u, e) ∧
    HasFDerivWithinAt (fun e' => fderiv ℝ (fun e'' => rat_58a ℓ h F₁ ω u e'') e')
      (F₁⁻¹ • ∑' i, (resR_58a _ _).comp ((fderiv ℝ (fderiv ℝ (fz_58a ℓ (al_58a h ω i))) (u, e)).comp (ContinuousLinearMap.inr ℝ _ _))) K e := by
  have he := T.H_sub (hKH heK)
  obtain ⟨O, hO, hOs, hR⟩ := T.ratio_first hu he hdec F₁ ω
  obtain ⟨hC, hD⟩ := T.second_58a h5 hK hKH hu heK hdec ω
  refine ⟨(hC.div_const F₁).sub contDiffWithinAt_const, ?_⟩
  have hin : HasFDerivWithinAt (fun e' : P3Vec r => ((u, e') : (Fin q → ℝ) × P3Vec r)) (ContinuousLinearMap.inr ℝ _ _) K e :=
    ((hasFDerivAt_const u e).prodMk (hasFDerivAt_id e)).hasFDerivWithinAt
  have h1 := HasFDerivWithinAt.comp (g := fun z => ∑' i, fderiv ℝ (fz_58a ℓ (al_58a h ω i)) z) (t := S ×ˢ K) e hD hin
    (fun e' he' => ⟨hu, he'⟩)
  have h2 := HasFDerivAt.comp_hasFDerivWithinAt (g := resR_58a q r) e (resR_58a q r).hasFDerivAt h1
  have h3 := h2.const_smul F₁⁻¹
  have hval : (resR_58a q r).comp ((∑' i, fderiv ℝ (fderiv ℝ (fz_58a ℓ (al_58a h ω i))) (u, e)).comp (ContinuousLinearMap.inr ℝ _ _)) =
      ∑' i, (resR_58a _ _).comp ((fderiv ℝ (fderiv ℝ (fz_58a ℓ (al_58a h ω i))) (u, e)).comp (ContinuousLinearMap.inr ℝ _ _)) :=
    comp_tsum_58a (resR_58a q r) (ContinuousLinearMap.inr ℝ (Fin q → ℝ) (P3Vec r)) hsum
  have h3 := h3.congr_fderiv (congrArg (fun D => F₁⁻¹ • D) hval)
  have hc : Tendsto (fun e' : P3Vec r => ((u, e') : (Fin q → ℝ) × P3Vec r)) (𝓝 e) (𝓝 (u, e)) :=
    (continuous_const.prodMk continuous_id).tendsto e
  have hev : ∀ e', (u, e') ∈ O → fderiv ℝ (fun e'' => rat_58a ℓ h F₁ ω u e'') e' =
      F₁⁻¹ • resR_58a q r (∑' i, fderiv ℝ (fz_58a ℓ (al_58a h ω i)) (u, e')) := fun e' he' => by
    rw [(hR _ he').2.2.fderiv]
    congr 1
    exact (ContinuousLinearMap.map_tsum (resR_58a q r) (hR _ he').1).symm
  exact h3.congr_of_eventuallyEq ((hc.eventually hO).filter_mono nhdsWithin_le_nhds |>.mono hev) (hev e (mem_of_mem_nhds hO))

end MLEJets.Bridge
