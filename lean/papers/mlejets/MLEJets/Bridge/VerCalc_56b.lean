import Mathlib

/-!
# Partial derivatives of `r = exp(F - c) - 1` in `(u,η)`

For `F : (Fin q → ℝ) → N → ℝ` the operators `du_56b F a` (`∂_{u_a}`), `duu_56b F a b` (`∂_{u_b}∂_{u_a}`), `dn_56b F` (`∂_η`),
`dnn_56b F` (`∂_η²`), `dun_56b F a` (`∂_η∂_{u_a}`) are Mathlib's `fderiv`. If `F` is `C²` on an open `𝒰 × H`, so is
`r = exp(F - c) - 1`, and its partial derivatives there are `(1+r)` times the log-score expressions
(`supp/tool_lik.tex`, "Log-score form").
-/

noncomputable section
set_option autoImplicit false

namespace MLEJets.Verify56b

open Filter Topology Set

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N]

/-- `∂_{u_a}F(u,η)`. -/
def du_56b (F : (Fin q → ℝ) → N → ℝ) (a : Fin q) (u : Fin q → ℝ) (η : N) : ℝ :=
  fderiv ℝ (fun v => F v η) u (Pi.single a 1)
/-- `∂_{u_b}∂_{u_a}F(u,η)`. -/
def duu_56b (F : (Fin q → ℝ) → N → ℝ) (a b : Fin q) (u : Fin q → ℝ) (η : N) : ℝ :=
  fderiv ℝ (fun v => du_56b F a v η) u (Pi.single b 1)
/-- `∂_ηF(u,η)`. -/
def dn_56b (F : (Fin q → ℝ) → N → ℝ) (u : Fin q → ℝ) (η : N) : N →L[ℝ] ℝ := fderiv ℝ (fun e => F u e) η
/-- `∂_η²F(u,η)`. -/
def dnn_56b (F : (Fin q → ℝ) → N → ℝ) (u : Fin q → ℝ) (η : N) : N →L[ℝ] (N →L[ℝ] ℝ) :=
  fderiv ℝ (fun e => dn_56b F u e) η
/-- `∂_η∂_{u_a}F(u,η)`. -/
def dun_56b (F : (Fin q → ℝ) → N → ℝ) (a : Fin q) (u : Fin q → ℝ) (η : N) : N →L[ℝ] ℝ :=
  fderiv ℝ (fun e => du_56b F a u e) η

variable {F : (Fin q → ℝ) → N → ℝ} {𝒰 : Set (Fin q → ℝ)} {H : Set N}

section C2

variable (h𝒰 : IsOpen 𝒰) (hH : IsOpen H) (hF : ContDiffOn ℝ 2 (fun p : (Fin q → ℝ) × N => F p.1 p.2) (𝒰 ×ˢ H))

include h𝒰 hH hF

lemma joint_56b {u : Fin q → ℝ} (hu : u ∈ 𝒰) {η : N} (hη : η ∈ H) :
    HasFDerivAt (fun p : (Fin q → ℝ) × N => F p.1 p.2) (fderiv ℝ (fun p : (Fin q → ℝ) × N => F p.1 p.2) (u, η)) (u, η) :=
  ((hF.contDiffAt ((h𝒰.prod hH).mem_nhds ⟨hu, hη⟩)).differentiableAt (by norm_num)).hasFDerivAt

lemma has_du_56b {u : Fin q → ℝ} (hu : u ∈ 𝒰) {η : N} (hη : η ∈ H) :
    HasFDerivAt (fun v => F v η) ((fderiv ℝ (fun p : (Fin q → ℝ) × N => F p.1 p.2) (u, η)).comp
      (ContinuousLinearMap.inl ℝ (Fin q → ℝ) N)) u :=
  HasFDerivAt.comp (g := fun p : (Fin q → ℝ) × N => F p.1 p.2) u (joint_56b h𝒰 hH hF hu hη) (hasFDerivAt_prodMk_left u η)

lemma has_dn_56b {u : Fin q → ℝ} (hu : u ∈ 𝒰) {η : N} (hη : η ∈ H) :
    HasFDerivAt (fun e => F u e) ((fderiv ℝ (fun p : (Fin q → ℝ) × N => F p.1 p.2) (u, η)).comp
      (ContinuousLinearMap.inr ℝ (Fin q → ℝ) N)) η :=
  HasFDerivAt.comp (g := fun p : (Fin q → ℝ) × N => F p.1 p.2) η (joint_56b h𝒰 hH hF hu hη) (hasFDerivAt_prodMk_right u η)

lemma du_diff_56b (a : Fin q) {u : Fin q → ℝ} (hu : u ∈ 𝒰) {η : N} (hη : η ∈ H) :
    DifferentiableAt ℝ (fun p : (Fin q → ℝ) × N => du_56b F a p.1 p.2) (u, η) := by
  have hO := h𝒰.prod hH
  have h1 : ContDiffOn ℝ 1 (fderiv ℝ (fun p : (Fin q → ℝ) × N => F p.1 p.2)) (𝒰 ×ˢ H) :=
    hF.fderiv_of_isOpen hO (by norm_num)
  have h2 : DifferentiableAt ℝ (fun p : (Fin q → ℝ) × N =>
      fderiv ℝ (fun p : (Fin q → ℝ) × N => F p.1 p.2) p (Pi.single a 1, 0)) (u, η) :=
    ((h1.contDiffAt (hO.mem_nhds ⟨hu, hη⟩)).differentiableAt (by norm_num)).clm_apply (differentiableAt_const _)
  refine h2.congr_of_eventuallyEq ?_
  filter_upwards [hO.mem_nhds ⟨hu, hη⟩] with p hp
  unfold du_56b
  rw [(has_du_56b h𝒰 hH hF hp.1 hp.2).fderiv]
  rfl

lemma dn_diff_56b {u : Fin q → ℝ} (hu : u ∈ 𝒰) {η : N} (hη : η ∈ H) :
    DifferentiableAt ℝ (fun e => dn_56b F u e) η := by
  have hO := h𝒰.prod hH
  have h1 : ContDiffOn ℝ 1 (fderiv ℝ (fun p : (Fin q → ℝ) × N => F p.1 p.2)) (𝒰 ×ˢ H) :=
    hF.fderiv_of_isOpen hO (by norm_num)
  have h2 : DifferentiableAt ℝ (fun e : N => (fderiv ℝ (fun p : (Fin q → ℝ) × N => F p.1 p.2) (u, e)).comp
      (ContinuousLinearMap.inr ℝ (Fin q → ℝ) N)) η := by
    have h3 : DifferentiableAt ℝ (fun e : N => fderiv ℝ (fun p : (Fin q → ℝ) × N => F p.1 p.2) (u, e)) η :=
      ((h1.contDiffAt (hO.mem_nhds ⟨hu, hη⟩)).differentiableAt (by norm_num)).comp η
        (hasFDerivAt_prodMk_right u η).differentiableAt
    exact h3.clm_comp (differentiableAt_const _)
  refine h2.congr_of_eventuallyEq ?_
  filter_upwards [hH.mem_nhds hη] with e he
  exact (has_dn_56b h𝒰 hH hF hu he).fderiv

/-- **The partial derivatives of `r = exp(F - c) - 1`.** -/
theorem exp_calc_56b (c : ℝ) {u : Fin q → ℝ} (hu : u ∈ 𝒰) {η : N} (hη : η ∈ H) :
    let R : (Fin q → ℝ) → N → ℝ := fun v e => Real.exp (F v e - c) - 1
    let E := Real.exp (F u η - c)
    ContDiffOn ℝ 2 (fun p : (Fin q → ℝ) × N => R p.1 p.2) (𝒰 ×ˢ H) ∧
    (∀ a, du_56b R a u η = E * du_56b F a u η) ∧
    (∀ a b, duu_56b R a b u η = E * (duu_56b F a b u η + du_56b F a u η * du_56b F b u η)) ∧
    ‖dn_56b R u η‖ ≤ E * ‖dn_56b F u η‖ ∧
    ‖dnn_56b R u η‖ ≤ E * (‖dnn_56b F u η‖ + ‖dn_56b F u η‖ ^ 2) ∧
    ∀ a, ‖dun_56b R a u η‖ ≤ E * (‖dun_56b F a u η‖ + |du_56b F a u η| * ‖dn_56b F u η‖) := by
  intro R E
  have hE : 0 < E := Real.exp_pos _
  have hdu : ∀ v ∈ 𝒰, ∀ e ∈ H, HasFDerivAt (fun v => R v e) (Real.exp (F v e - c) • fderiv ℝ (fun v => F v e) v) v :=
    fun v hv e he => by
      have h := (has_du_56b h𝒰 hH hF hv he).differentiableAt.hasFDerivAt
      exact ((h.sub_const c).exp).sub_const 1
  have hdn : ∀ v ∈ 𝒰, ∀ e ∈ H, HasFDerivAt (fun e => R v e) (Real.exp (F v e - c) • dn_56b F v e) e :=
    fun v hv e he => by
      have h := (has_dn_56b h𝒰 hH hF hv he).differentiableAt.hasFDerivAt
      exact ((h.sub_const c).exp).sub_const 1
  have e1 : ∀ v ∈ 𝒰, ∀ e ∈ H, ∀ a, du_56b R a v e = Real.exp (F v e - c) * du_56b F a v e := fun v hv e he a => by
    unfold du_56b
    rw [(hdu v hv e he).fderiv]; rfl
  have e2 : ∀ v ∈ 𝒰, ∀ e ∈ H, dn_56b R v e = Real.exp (F v e - c) • dn_56b F v e := fun v hv e he =>
    (hdn v hv e he).fderiv
  -- derivatives of the exponential factor
  have hEu : HasFDerivAt (fun v => Real.exp (F v η - c)) (E • fderiv ℝ (fun v => F v η) u) u :=
    (((has_du_56b h𝒰 hH hF hu hη).differentiableAt.hasFDerivAt).sub_const c).exp
  have hEn : HasFDerivAt (fun e => Real.exp (F u e - c)) (E • dn_56b F u η) η :=
    (((has_dn_56b h𝒰 hH hF hu hη).differentiableAt.hasFDerivAt).sub_const c).exp
  refine ⟨?_, fun a => e1 u hu η hη a, fun a b => ?_, ?_, ?_, fun a => ?_⟩
  · exact ((hF.sub contDiffOn_const).exp).sub contDiffOn_const
  · have hd : HasFDerivAt (fun v => du_56b F a v η) (fderiv ℝ (fun v => du_56b F a v η) u) u :=
      (DifferentiableAt.comp (g := fun p : (Fin q → ℝ) × N => du_56b F a p.1 p.2) u (du_diff_56b h𝒰 hH hF a hu hη)
        (hasFDerivAt_prodMk_left u η).differentiableAt).hasFDerivAt
    have h1 := hEu.fun_mul hd
    have h2 : (fun v => du_56b R a v η) =ᶠ[𝓝 u] fun v => Real.exp (F v η - c) * du_56b F a v η := by
      filter_upwards [h𝒰.mem_nhds hu] with v hv using e1 v hv η hη a
    unfold duu_56b
    rw [h2.fderiv_eq, h1.fderiv]
    show E * fderiv ℝ (fun v => du_56b F a v η) u (Pi.single b 1) +
      du_56b F a u η * (E * fderiv ℝ (fun v => F v η) u (Pi.single b 1)) = _
    unfold du_56b; ring
  · rw [e2 u hu η hη, norm_smul, Real.norm_eq_abs, abs_of_pos hE]
  · have hd := (dn_diff_56b h𝒰 hH hF hu hη).hasFDerivAt
    have h1 := hEn.fun_smul hd
    have h2 : (fun e => dn_56b R u e) =ᶠ[𝓝 η] fun e => Real.exp (F u e - c) • dn_56b F u e := by
      filter_upwards [hH.mem_nhds hη] with e he using e2 u hu e he
    unfold dnn_56b
    rw [h2.fderiv_eq, h1.fderiv]
    refine (norm_add_le (E • fderiv ℝ (fun e => dn_56b F u e) η) ((E • dn_56b F u η).smulRight (dn_56b F u η))).trans ?_
    have h3 : ‖(E • dn_56b F u η).smulRight (dn_56b F u η)‖ ≤ E * ‖dn_56b F u η‖ ^ 2 := by
      rw [ContinuousLinearMap.norm_smulRight_apply, norm_smul, Real.norm_eq_abs, abs_of_pos hE]
      exact le_of_eq (by ring)
    have h4 : ‖E • fderiv ℝ (fun e => dn_56b F u e) η‖ ≤ E * ‖fderiv ℝ (fun e => dn_56b F u e) η‖ := by
      have := ContinuousLinearMap.opNorm_smul_le E (fderiv ℝ (fun e => dn_56b F u e) η)
      rwa [Real.norm_eq_abs, abs_of_pos hE] at this
    rw [mul_add]
    exact add_le_add h4 h3
  · have hd : HasFDerivAt (fun e => du_56b F a u e) (fderiv ℝ (fun e => du_56b F a u e) η) η :=
      (DifferentiableAt.comp (g := fun p : (Fin q → ℝ) × N => du_56b F a p.1 p.2) η (du_diff_56b h𝒰 hH hF a hu hη)
        (hasFDerivAt_prodMk_right u η).differentiableAt).hasFDerivAt
    have h1 := hEn.fun_mul hd
    have h2 : (fun e => du_56b R a u e) =ᶠ[𝓝 η] fun e => Real.exp (F u e - c) * du_56b F a u e := by
      filter_upwards [hH.mem_nhds hη] with e he using e1 u hu e he a
    unfold dun_56b
    rw [h2.fderiv_eq, h1.fderiv]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hE, mul_add]
    exact le_of_eq (by simp only [E]; ring)

end C2

end MLEJets.Verify56b
