import MLEJets.Bridge.VerCalc_56b

/-!
# Chain rule for `(u,η) ↦ F(θ₀ + Au, η)` and mean value bounds

`A : ℝ^q → ℝ^q` linear with `Ae_a = Δ_ae_a + ρ_ae_{σ(a)}` (raw coordinates: `ρ = 0`; centred coordinates: `ρ_β = 2LΔ_β`,
`σ(β) = τ`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace MLEJets.Verify56b

open Filter Topology Set

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N]

lemma clm_two_56b (T : (Fin q → ℝ) →L[ℝ] ℝ) (x y : ℝ) (a b : Fin q) :
    T (x • Pi.single a 1 + y • Pi.single b 1) = x * T (Pi.single a 1) + y * T (Pi.single b 1) := by
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

variable {F : (Fin q → ℝ) → N → ℝ} {U : Set (Fin q → ℝ)} {H : Set N}

/-- Second derivatives are symmetric. -/
lemma duu_symm_56b (hU : IsOpen U) (hH : IsOpen H)
    (hF : ContDiffOn ℝ 2 (fun p : (Fin q → ℝ) × N => F p.1 p.2) (U ×ˢ H)) {θ : Fin q → ℝ} (hθ : θ ∈ U) {η : N} (hη : η ∈ H)
    (a b : Fin q) : duu_56b F a b θ η = duu_56b F b a θ η := by
  have hc : ContDiffAt ℝ 2 (fun v => F v η) θ := by
    have h1 : ContDiffAt ℝ 2 (fun p : (Fin q → ℝ) × N => F p.1 p.2) (θ, η) :=
      hF.contDiffAt ((hU.prod hH).mem_nhds ⟨hθ, hη⟩)
    exact ContDiffAt.comp (g := fun p : (Fin q → ℝ) × N => F p.1 p.2) θ h1 (contDiffAt_id.prodMk contDiffAt_const)
  have hsym := hc.isSymmSndFDerivAt (by simp)
  have hd : DifferentiableAt ℝ (fderiv ℝ (fun v => F v η)) θ :=
    (hc.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have e : ∀ a b, duu_56b F a b θ η = fderiv ℝ (fderiv ℝ (fun v => F v η)) θ (Pi.single b 1) (Pi.single a 1) := fun a b => by
    unfold duu_56b du_56b
    have h2 := hd.hasFDerivAt.clm_apply (hasFDerivAt_const (Pi.single a (1 : ℝ) : Fin q → ℝ) θ)
    rw [h2.fderiv]
    simp
  rw [e, e]; exact hsym _ _

/-- **Chain rule**; see the module docstring. -/
theorem chain_56b (hU : IsOpen U) (hH : IsOpen H)
    (hF : ContDiffOn ℝ 2 (fun p : (Fin q → ℝ) × N => F p.1 p.2) (U ×ˢ H)) (θ0 : Fin q → ℝ)
    (A : (Fin q → ℝ) →L[ℝ] (Fin q → ℝ)) (Δ ρ : Fin q → ℝ) (σ : Fin q → Fin q)
    (hA : ∀ a, A (Pi.single a 1) = Δ a • Pi.single a 1 + ρ a • Pi.single (σ a) 1) :
    let 𝒰 : Set (Fin q → ℝ) := {u | θ0 + A u ∈ U}
    let G : (Fin q → ℝ) → N → ℝ := fun u η => F (θ0 + A u) η
    IsOpen 𝒰 ∧ ContDiffOn ℝ 2 (fun p : (Fin q → ℝ) × N => G p.1 p.2) (𝒰 ×ˢ H) ∧
    ∀ u ∈ 𝒰, ∀ η ∈ H,
      (∀ a, du_56b G a u η = Δ a * du_56b F a (θ0 + A u) η + ρ a * du_56b F (σ a) (θ0 + A u) η) ∧
      (∀ a b, duu_56b G a b u η = Δ a * (Δ b * duu_56b F a b (θ0 + A u) η + ρ b * duu_56b F a (σ b) (θ0 + A u) η) +
        ρ a * (Δ b * duu_56b F (σ a) b (θ0 + A u) η + ρ b * duu_56b F (σ a) (σ b) (θ0 + A u) η)) ∧
      dn_56b G u η = dn_56b F (θ0 + A u) η ∧ dnn_56b G u η = dnn_56b F (θ0 + A u) η ∧
      ∀ a, dun_56b G a u η = Δ a • dun_56b F a (θ0 + A u) η + ρ a • dun_56b F (σ a) (θ0 + A u) η := by
  intro 𝒰 G
  have hφc : Continuous fun u : Fin q → ℝ => θ0 + A u := by fun_prop
  have h𝒰 : IsOpen 𝒰 := hU.preimage hφc
  have hφ : ∀ u, HasFDerivAt (fun u : Fin q → ℝ => θ0 + A u) A u := fun u => A.hasFDerivAt.const_add θ0
  have hdu : ∀ v ∈ 𝒰, ∀ e ∈ H, ∀ a, du_56b G a v e = Δ a * du_56b F a (θ0 + A v) e + ρ a * du_56b F (σ a) (θ0 + A v) e := by
    intro v hv e he a
    have h1 : HasFDerivAt (fun v => F v e) (fderiv ℝ (fun v => F v e) (θ0 + A v)) (θ0 + A v) :=
      (has_du_56b hU hH hF hv he).differentiableAt.hasFDerivAt
    have h2 : HasFDerivAt (fun u => G u e) ((fderiv ℝ (fun v => F v e) (θ0 + A v)).comp A) v :=
      HasFDerivAt.comp (g := fun w => F w e) v h1 (hφ v)
    unfold du_56b
    rw [h2.fderiv]
    show fderiv ℝ (fun v => F v e) (θ0 + A v) (A (Pi.single a 1)) = _
    rw [hA a, clm_two_56b]
  refine ⟨h𝒰, ?_, fun u hu η hη => ⟨hdu u hu η hη, fun a b => ?_, rfl, rfl, fun a => ?_⟩⟩
  · refine ContDiffOn.comp (g := fun p : (Fin q → ℝ) × N => F p.1 p.2)
      (f := fun p : (Fin q → ℝ) × N => (θ0 + A p.1, p.2)) hF ?_ fun p hp => ⟨hp.1, hp.2⟩
    exact ((contDiff_const.add (A.contDiff.comp contDiff_fst)).prodMk contDiff_snd).contDiffOn
  · have hd : ∀ c, HasFDerivAt (fun v => du_56b F c (θ0 + A v) η)
        ((fderiv ℝ (fun v => du_56b F c v η) (θ0 + A u)).comp A) u := fun c => by
      have h1 : DifferentiableAt ℝ (fun v => du_56b F c v η) (θ0 + A u) :=
        DifferentiableAt.comp (g := fun p : (Fin q → ℝ) × N => du_56b F c p.1 p.2) (θ0 + A u) (du_diff_56b hU hH hF c hu hη)
          (hasFDerivAt_prodMk_left (θ0 + A u) η).differentiableAt
      exact HasFDerivAt.comp (g := fun v => du_56b F c v η) u h1.hasFDerivAt (hφ u)
    have h3 : (fun v => du_56b G a v η) =ᶠ[𝓝 u] fun v =>
        Δ a * du_56b F a (θ0 + A v) η + ρ a * du_56b F (σ a) (θ0 + A v) η := by
      filter_upwards [h𝒰.mem_nhds hu] with v hv using hdu v hv η hη a
    have h4 := ((hd a).const_mul (Δ a)).add ((hd (σ a)).const_mul (ρ a))
    have h5 : HasFDerivAt (fun v => Δ a * du_56b F a (θ0 + A v) η + ρ a * du_56b F (σ a) (θ0 + A v) η) _ u := h4
    have e : duu_56b G a b u η = Δ a * (fderiv ℝ (fun v => du_56b F a v η) (θ0 + A u) (A (Pi.single b 1))) +
        ρ a * (fderiv ℝ (fun v => du_56b F (σ a) v η) (θ0 + A u) (A (Pi.single b 1))) := by
      show fderiv ℝ (fun v => du_56b G a v η) u (Pi.single b 1) = _
      rw [h3.fderiv_eq, h5.fderiv]; rfl
    rw [e, hA b, clm_two_56b, clm_two_56b]; rfl
  · have hd : ∀ c, HasFDerivAt (fun e => du_56b F c (θ0 + A u) e) (dun_56b F c (θ0 + A u) η) η := fun c =>
      (DifferentiableAt.comp (g := fun p : (Fin q → ℝ) × N => du_56b F c p.1 p.2) η (du_diff_56b hU hH hF c hu hη)
        (hasFDerivAt_prodMk_right (θ0 + A u) η).differentiableAt).hasFDerivAt
    have h3 : (fun e => du_56b G a u e) =ᶠ[𝓝 η] fun e =>
        Δ a * du_56b F a (θ0 + A u) e + ρ a * du_56b F (σ a) (θ0 + A u) e := by
      filter_upwards [hH.mem_nhds hη] with e he using hdu u hu e he a
    have h4 := ((hd a).const_mul (Δ a)).add ((hd (σ a)).const_mul (ρ a))
    have h5 : HasFDerivAt (fun e => Δ a * du_56b F a (θ0 + A u) e + ρ a * du_56b F (σ a) (θ0 + A u) e)
      (Δ a • dun_56b F a (θ0 + A u) η + ρ a • dun_56b F (σ a) (θ0 + A u) η) η := h4
    show fderiv ℝ (fun e => du_56b G a u e) η = _
    rw [h3.fderiv_eq, h5.fderiv]

/-- Mean value bound in `θ`: `|F(θ,η) - F(θ₀,η)| ≤ ∑_a|θ_a - θ₀_a|B_a` if `|∂_aF| ≤ B_a` on the convex `U`. -/
theorem mv_theta_56b (hU : IsOpen U) (hH : IsOpen H) (hUc : Convex ℝ U)
    (hF : ContDiffOn ℝ 2 (fun p : (Fin q → ℝ) × N => F p.1 p.2) (U ×ˢ H)) {θ0 θ : Fin q → ℝ} (h0 : θ0 ∈ U) (hθ : θ ∈ U)
    {η : N} (hη : η ∈ H) {B : Fin q → ℝ} (hB : ∀ v ∈ U, ∀ a, |du_56b F a v η| ≤ B a) :
    |F θ η - F θ0 η| ≤ ∑ a, |θ a - θ0 a| * B a := by
  have hseg : ∀ s ∈ Icc (0 : ℝ) 1, θ0 + s • (θ - θ0) ∈ U := fun s hs => hUc.add_smul_sub_mem h0 hθ hs
  have hd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun s : ℝ => F (θ0 + s • (θ - θ0)) η)
      (fderiv ℝ (fun v => F v η) (θ0 + s • (θ - θ0)) (θ - θ0)) (Icc 0 1) s := fun s hs => by
    have h1 := (has_du_56b hU hH hF (hseg s hs) hη).differentiableAt.hasFDerivAt
    have h2 : HasDerivAt (fun s : ℝ => θ0 + s • (θ - θ0)) (θ - θ0) s := by
      simpa using ((hasDerivAt_id s).smul_const (θ - θ0)).const_add θ0
    exact (h1.comp_hasDerivAt s h2).hasDerivWithinAt
  have hb : ∀ s ∈ Icc (0 : ℝ) 1, ‖fderiv ℝ (fun v => F v η) (θ0 + s • (θ - θ0)) (θ - θ0)‖ ≤ ∑ a, |θ a - θ0 a| * B a := by
    intro s hs
    have e : θ - θ0 = ∑ a, (θ a - θ0 a) • (Pi.single a (1 : ℝ) : Fin q → ℝ) := by
      funext c; simp [Finset.sum_apply, Pi.single_apply]
    have hB' : ∀ a, |fderiv ℝ (fun v => F v η) (θ0 + s • (θ - θ0)) (Pi.single a 1)| ≤ B a := fun a => hB _ (hseg s hs) a
    generalize fderiv ℝ (fun v => F v η) (θ0 + s • (θ - θ0)) = T at hB' ⊢
    rw [e, map_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
    rw [map_smul, smul_eq_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hB' a) (abs_nonneg _)
  have h := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le hd hb (left_mem_Icc.2 zero_le_one)
    (right_mem_Icc.2 zero_le_one)
  simpa [Real.norm_eq_abs] using h

/-- Mean value bound in `η`. -/
theorem mv_eta_56b (hU : IsOpen U) (hH : IsOpen H) (hHc : Convex ℝ H)
    (hF : ContDiffOn ℝ 2 (fun p : (Fin q → ℝ) × N => F p.1 p.2) (U ×ˢ H)) {θ : Fin q → ℝ} (hθ : θ ∈ U) {η0 η : N}
    (h0 : η0 ∈ H) (hη : η ∈ H) {B : ℝ} (hB : ∀ e ∈ H, ‖dn_56b F θ e‖ ≤ B) : |F θ η - F θ η0| ≤ B * ‖η - η0‖ := by
  have h := hHc.norm_image_sub_le_of_norm_hasFDerivWithin_le (𝕜 := ℝ) (f := fun e => F θ e) (f' := fun e => dn_56b F θ e)
    (fun e he => ((has_dn_56b hU hH hF hθ he).differentiableAt.hasFDerivAt).hasFDerivWithinAt) hB h0 hη
  simpa [Real.norm_eq_abs] using h

end MLEJets.Verify56b
