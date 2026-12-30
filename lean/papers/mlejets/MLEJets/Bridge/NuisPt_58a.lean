import MLEJets.Bridge.NuisSeq_58a

/-!
# `lem:pc-nuis`: the bounds on `r`, uniformly in `u ∈ 𝒰ₙ`, in `η` and in the base point `η₁` (58a)
-/

noncomputable section
set_option autoImplicit false

namespace MLEJets.Bridge

open Real MeasureTheory Filter Topology GaussianLean GaussianLean.Skeleton MLEJets.Partials19b

variable {q r d : ℕ} {N : ℕ → ℕ} {h : ℕ → ℝ} {m : ∀ n, Fin (N n) → (Fin d → ℤ)}
  {ℓ : ℕ → (Fin q → ℝ) → P3Vec r → (Fin d → ℝ) → ℝ} {S : ℕ → Set (Fin q → ℝ)} {H H' : Set (P3Vec r)} {η₀ : P3Vec r}
  {g : Fin q → ℝ} {k : Fin q → ℕ} {γ' : ℝ} {δ : ℕ → Fin q → ℝ} {A : ℝ} {φ₀ : P3Vec r → (Fin d → ℝ) → ℝ} {c C s : ℝ}

/-- **The sets `𝒰ₙ` on which `lem:pc-symb`(a) or (b) applies at `η₀`**: for large `n`, `ϑ(u)` is in the parameter set and
`|log(f_{ϑ(u),η₀}/f_{ϑ₀,η₀})| ≤ C₀ + ε_nΛ_h` with `ε_n → 0`, `ε_n log(1/h_n) ≤ K` (`ε_n = 0` when the smoothness is known). -/
def NearSets_58a (h : ℕ → ℝ) (ℓ : ℕ → (Fin q → ℝ) → P3Vec r → (Fin d → ℝ) → ℝ) (S : ℕ → Set (Fin q → ℝ)) (η₀ : P3Vec r)
    (φ₀ : P3Vec r → (Fin d → ℝ) → ℝ) (c C s C₀ K : ℝ) (𝒰 : ℕ → Set (Fin q → ℝ)) : Prop :=
  ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ n in atTop, ∀ u ∈ 𝒰 n,
    u ∈ S n ∧ NearBase_56a (φ₀ η₀) (fun ξ => Real.exp (ℓ n u η₀ ξ)) c C s C₀ K (h n) (ε n)

/-- The bounds at one point, `F₁` the base value, `M a = δ_aM^h_a(ω)`, `m' = m_{γ'}(ω)`. -/
structure PtBounds_58a (ℓ : (Fin q → ℝ) → P3Vec r → (Fin d → ℝ) → ℝ) (S : Set (Fin q → ℝ)) (H H' : Set (P3Vec r)) (γ' A h F₁ : ℝ)
    (ω : Fin d → ℝ) (M : Fin q → ℝ) (m' Cb : ℝ) (u : Fin q → ℝ) (e : P3Vec r) : Prop where
  range : Cb⁻¹ ≤ 1 + rat_58a ℓ h F₁ ω u e ∧ 1 + rat_58a ℓ h F₁ ω u e ≤ Cb
  du : HasFDerivAt (fun v => rat_58a ℓ h F₁ ω v e) (fderiv ℝ (fun v => rat_58a ℓ h F₁ ω v e) u) u
  du_le : ∀ a, |fderiv ℝ (fun v => rat_58a ℓ h F₁ ω v e) u (Pi.single a 1)| ≤ Cb * M a
  dn : HasFDerivAt (fun e' => rat_58a ℓ h F₁ ω u e') (fderiv ℝ (fun e' => rat_58a ℓ h F₁ ω u e') e) e
  dn_le : ‖fderiv ℝ (fun e' => rat_58a ℓ h F₁ ω u e') e‖ ≤ Cb * m'
  mixed : ∃ Lm : (Fin q → ℝ) →L[ℝ] P3Vec r →L[ℝ] ℝ, HasFDerivAt (fun v => fderiv ℝ (fun e' => rat_58a ℓ h F₁ ω v e') e) Lm u ∧
    ∀ a, ‖Lm (Pi.single a 1)‖ ≤ Cb * (M a * m')
  uu : e ∈ H → ∀ a, HasFDerivAt (fun v => fderiv ℝ (fun v' => rat_58a ℓ h F₁ ω v' e) v (Pi.single a 1))
      (fderiv ℝ (fun v => fderiv ℝ (fun v' => rat_58a ℓ h F₁ ω v' e) v (Pi.single a 1)) u) u ∧
    ∀ b, |fderiv ℝ (fun v => fderiv ℝ (fun v' => rat_58a ℓ h F₁ ω v' e) v (Pi.single a 1)) u (Pi.single b 1)| ≤ Cb * (M a * M b)
  second : NuisSecond_58a ℓ S H' γ' A → ∀ K : Set (P3Vec r), Convex ℝ K → K ⊆ H → e ∈ K →
    ContDiffWithinAt ℝ 2 (fun z : (Fin q → ℝ) × P3Vec r => rat_58a ℓ h F₁ ω z.1 z.2) (S ×ˢ K) (u, e) ∧
    ∃ L2 : P3Vec r →L[ℝ] P3Vec r →L[ℝ] ℝ,
      HasFDerivWithinAt (fun e' => fderiv ℝ (fun e'' => rat_58a ℓ h F₁ ω u e'') e') L2 K e ∧ ‖L2‖ ≤ Cb * m'

theorem NuisSeq_58a.base_near' (T : NuisSeq_58a N h m ℓ S H H' η₀ g k γ' δ A φ₀ c C s) {C₀ K : ℝ} (hC₀ : 0 ≤ C₀) (hK : 0 ≤ K) (n : ℕ) :
    NearBase_56a (φ₀ η₀) (fun ξ => Real.exp (ℓ n 0 η₀ ξ)) c C s C₀ K (h n) 0 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := T.base_near n
  exact ⟨h1, h2, h3, h4.trans hK, h5, h6, h7, fun ξ => (h8 ξ).trans (by linarith)⟩

set_option maxHeartbeats 1600000 in
/-- **One constant `Cb` for all `n`, `u ∈ 𝒰ₙ`, `e`, `η₁`, `ω`**; it depends on `c, C, s, C₀, K, A, D₀, d` only, and the first `n`
does not depend on `e`, `η₁`. -/
theorem NuisSeq_58a.ptBounds {C₀ K D₀ : ℝ} (hc : 0 < c) (hC : 0 ≤ C) (hs : (d : ℝ) < s) (hA : 0 ≤ A)
    (hC₀ : 0 ≤ C₀) (hK : 0 ≤ K) (hD₀ : 0 ≤ D₀) :
    ∃ Cb : ℝ, 1 ≤ Cb ∧ ∀ {N : ℕ → ℕ} {h : ℕ → ℝ} {m : ∀ n, Fin (N n) → (Fin d → ℤ)}
      {ℓ : ℕ → (Fin q → ℝ) → P3Vec r → (Fin d → ℝ) → ℝ} {S : ℕ → Set (Fin q → ℝ)} {H H' : Set (P3Vec r)} {η₀ : P3Vec r}
      {g : Fin q → ℝ} {k : Fin q → ℕ} {γ' : ℝ} {δ : ℕ → Fin q → ℝ} {φ₀ : P3Vec r → (Fin d → ℝ) → ℝ},
      NuisSeq_58a N h m ℓ S H H' η₀ g k γ' δ A φ₀ c C s → ∀ 𝒰, NearSets_58a h ℓ S η₀ φ₀ c C s C₀ K 𝒰 →
      ∀ᶠ n in atTop, ∀ u ∈ 𝒰 n, ∀ e ∈ H', ‖e - η₀‖ ≤ D₀ → ∀ η₁ ∈ H', ‖η₁ - η₀‖ ≤ D₀ → ∀ ω : Fin d → ℝ,
        PtBounds_58a (ℓ n) (S n) H H' γ' A (h n) (foldSum (h n) (φ₀ η₁) ω) ω (fun a => δ n a * envM_58a (h n) g k a ω)
          (mEnv (h n) γ' ω) Cb u e := by
  obtain ⟨Cs, e₀, hCs, he₀, hB⟩ := stage_bounds_58a (q := q) (r := r) (d := d) (c := c) (C := C) (s := s) (C₀ := C₀) (K := K) (A := A)
    (D₀ := D₀) hc hC hs hK hA hD₀
  refine ⟨max 1 (Cs ^ 2), le_max_left _ _, fun {N h m ℓ S H H' η₀ g k γ' δ φ₀} T 𝒰 hU => ?_⟩
  obtain ⟨ε, hε, hev⟩ := hU
  have hsm : 0 < min e₀ ((s - d) / 2) := lt_min he₀ (by linarith)
  filter_upwards [hev, hε.eventually (gt_mem_nhds hsm)] with n hn hεn u hu e he hD η₁ hη₁ hD₁ ω
  obtain ⟨huS, hN⟩ := hn u hu
  have Tn := T.stage n
  have hφ : ∀ ξ, 0 < φ₀ η₀ ξ := fun ξ => by rw [← T.base n η₀ Tn.η0_mem' ξ]; exact Real.exp_pos _
  obtain ⟨⟨r0, r1, r2⟩, b1, b2, b3, b4, b5, b6, b7⟩ := hB (ℓ n) (S n) H H' η₀ g k γ' (δ n) (h n) (ε n) (φ₀ η₀) Tn u huS hN
    (hεn.le.trans (min_le_left _ _)) e he hD ω
  obtain ⟨⟨-, q1, q2⟩, -⟩ := hB (ℓ n) (S n) H H' η₀ g k γ' (δ n) (h n) 0 (φ₀ η₀) Tn 0 (T.zero_mem n) (T.base_near' hC₀ hK n) he₀.le η₁ hη₁ hD₁ ω
  rw [show (fun ξ => Real.exp (ℓ n 0 η₁ ξ)) = φ₀ η₁ from funext (T.base n η₁ hη₁)] at q1 q2
  set F₀ := foldSum (h n) (φ₀ η₀) ω
  set F₁ := foldSum (h n) (φ₀ η₁) ω
  set F := foldSum (h n) (fun ξ => Real.exp (ℓ n u e ξ)) ω with hF
  have hF₁ : 0 < F₁ := T.fold_pos n hη₁ ω
  have h01 : F₀ ≤ Cs * F₁ := by
    rw [le_div_iff₀ r0, inv_mul_le_iff₀ hCs] at q1; exact q1
  have h10 : F₁ ≤ Cs * F₀ := by rwa [div_le_iff₀ r0] at q2
  have hf0 : F₀ ≤ Cs * F := by
    rw [le_div_iff₀ r0, inv_mul_le_iff₀ hCs] at r1; exact r1
  have hf1 : F ≤ Cs * F₀ := by rwa [div_le_iff₀ r0] at r2
  have hdec : Dec_58a (fun ξ => Real.exp (ℓ n u e ξ)) :=
    dec_of_near_58a hc hC (Tn.nearBase huS he hD hφ hN) (hεn.le.trans (min_le_right _ _)) hs
  have hM : ∀ a, 0 ≤ δ n a * envM_58a (h n) g k a ω := fun a => mul_nonneg (Tn.δ_nonneg a) (envM_nonneg_58a _ _ _ _ _)
  have hm' : 0 ≤ mEnv (h n) γ' ω := mEnv_nonneg _ _ _
  have hup : ∀ {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {x : W} {X : ℝ}, 0 ≤ X → ‖x‖ ≤ Cs * X * F₀ →
      ‖F₁⁻¹ • x‖ ≤ max 1 (Cs ^ 2) * X := fun {W _ _ x X} hX hx =>
    (scale_58a hF₁ hCs.le hX h01 hx).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hX)
  obtain ⟨O, hO, -, hR⟩ := Tn.ratio_first huS he hdec F₁ ω
  obtain ⟨hsu, hdu, hdn⟩ := hR _ (mem_of_mem_nhds hO)
  have e1 : ∀ a, fderiv ℝ (fun v => rat_58a (ℓ n) (h n) F₁ ω v e) u (Pi.single a 1) =
      F₁⁻¹ • ∑' i, fderiv ℝ (fz_58a (ℓ n) (al_58a (h n) ω i)) (u, e) (eA_58a r a) := fun a => by
    rw [hdu.fderiv]
    show F₁⁻¹ • (∑' i, resJ_58a (ContinuousLinearMap.inl ℝ (Fin q → ℝ) (P3Vec r)) (fderiv ℝ (fz_58a (ℓ n) (al_58a (h n) ω i)) (u, e))) (Pi.single a 1) = _
    congr 1
    exact ContinuousLinearMap.map_tsum (ContinuousLinearMap.apply ℝ ℝ (Pi.single a (1 : ℝ) : Fin q → ℝ))
      ((resJ_58a (ContinuousLinearMap.inl ℝ (Fin q → ℝ) (P3Vec r))).summable hsu)
  have hCb1 : (max 1 (Cs ^ 2))⁻¹ ≤ (Cs ^ 2)⁻¹ := inv_anti₀ (by positivity) (le_max_right _ _)
  have er : 1 + rat_58a (ℓ n) (h n) F₁ ω u e = F / F₁ := by simp only [rat_58a]; ring
  refine ⟨?_, hdu.differentiableAt.hasFDerivAt, fun a => ?_, hdn.differentiableAt.hasFDerivAt, ?_, ?_, fun heH a => ?_, fun h5 K' hK' hK'H heK => ?_⟩
  · rw [er]
    refine ⟨hCb1.trans ?_, le_trans ?_ (le_max_right _ _)⟩
    · rw [le_div_iff₀ hF₁, inv_mul_le_iff₀ (by positivity)]
      calc F₁ ≤ Cs * F₀ := h10
        _ ≤ Cs * (Cs * F) := mul_le_mul_of_nonneg_left hf0 hCs.le
        _ = _ := by ring
    · rw [div_le_iff₀ hF₁]
      calc F ≤ Cs * F₀ := hf1
        _ ≤ Cs * (Cs * F₁) := mul_le_mul_of_nonneg_left h01 hCs.le
        _ = _ := by ring
  · rw [e1, ← Real.norm_eq_abs]; exact hup (hM a) (b2 a)
  · rw [hdn.fderiv]; exact hup hm' b3
  · obtain ⟨Lm, h1, h2⟩ := Tn.ratio_mixed huS he hdec F₁ ω
    exact ⟨Lm, h1, fun a => by rw [h2]; exact hup (mul_nonneg (hM a) hm') (b4 a)⟩
  · obtain ⟨La, h1, h2⟩ := Tn.ratio_uu huS heH hdec F₁ ω a
    refine ⟨h1.differentiableAt.hasFDerivAt, fun b => ?_⟩
    rw [h1.fderiv, h2, ← Real.norm_eq_abs]; exact hup (mul_nonneg (hM a) (hM b)) (b5 heH a b)
  · obtain ⟨h1, h2⟩ := Tn.ratio_second h5 hK' hK'H huS heK hdec F₁ ω (b7 h5 (hK'H heK))
    exact ⟨h1, _, h2, hup (W := P3Vec r →L[ℝ] P3Vec r →L[ℝ] ℝ) hm' (b6 h5)⟩

end MLEJets.Bridge
