import MLEJets.Bridge.FoldWithin_58a

/-!
# `lem:pc-nuis`: one stage, both smoothness settings (58a)

`ℓ u η ω = log f_{ϑ(u),η}(ω)`, `u` the local coordinate, on `S × H'` (`S` open, `H'` open convex). `δ_a = Δ_aa`;
`w_{g_a}Λ_h^{k_a}` is the envelope of the jet coordinate `a` (`k = 0`: smoothness known; `k_β = 1`: unknown).
`NuisStage_58a`: the pointwise bounds of Assumption H (and A–B / E–F at every `η ∈ H`). `stage_bounds_58a`: the folded bounds,
with a constant that depends on the constants of the hypotheses only.
-/

noncomputable section
set_option autoImplicit false

namespace MLEJets.Bridge

open Real Filter Topology GaussianLean GaussianLean.Skeleton MLEJets.Partials19b

variable {q r d : ℕ}

/-- The direction `∂_{u_a}` in `(u,η)`. -/
abbrev eA_58a (r : ℕ) {q : ℕ} (a : Fin q) : (Fin q → ℝ) × P3Vec r := (Pi.single a 1, 0)

/-- `ξ ↦ ℓ u η ξ` as a function of `z = (u,η)`. -/
abbrev lz_58a (ℓ : (Fin q → ℝ) → P3Vec r → (Fin d → ℝ) → ℝ) (ξ : Fin d → ℝ) : (Fin q → ℝ) × P3Vec r → ℝ := fun z => ℓ z.1 z.2 ξ

/-- `ξ ↦ f_{u,η}(ξ)` as a function of `z = (u,η)`. -/
abbrev fz_58a (ℓ : (Fin q → ℝ) → P3Vec r → (Fin d → ℝ) → ℝ) (ξ : Fin d → ℝ) : (Fin q → ℝ) × P3Vec r → ℝ :=
  fun z => Real.exp (ℓ z.1 z.2 ξ)

structure NuisStage_58a (ℓ : (Fin q → ℝ) → P3Vec r → (Fin d → ℝ) → ℝ) (S : Set (Fin q → ℝ)) (H H' : Set (P3Vec r))
    (η₀ : P3Vec r) (g : Fin q → ℝ) (k : Fin q → ℕ) (γ' : ℝ) (δ : Fin q → ℝ) (A h : ℝ) : Prop where
  S_open : IsOpen S
  H'_open : IsOpen H'
  H'_convex : Convex ℝ H'
  H_sub : H ⊆ H'
  η0_mem : η₀ ∈ H
  g_nonneg : ∀ a, 0 ≤ g a
  k_le : ∀ a, k a ≤ 1
  γ'_nonneg : 0 ≤ γ'
  δ_nonneg : ∀ a, 0 ≤ δ a
  A_nonneg : 0 ≤ A
  h_pos : 0 < h
  h_le : h ≤ 1
  c2 : ∀ ξ, ContDiffOn ℝ 2 (lz_58a ℓ ξ) (S ×ˢ H')
  /-- `|∂_{u_a}ℓ| ≤ Aδ_aw_aΛ^{k_a}` at `η₀` -/
  b1 : ∀ u ∈ S, ∀ ξ a, |fderiv ℝ (lz_58a ℓ ξ) (u, η₀) (eA_58a r a)| ≤ A * (δ a * (GaussianLean.wEnv (g a) ξ * lamH h ξ ^ k a))
  /-- `|∂_ηℓ| ≤ Aw'` -/
  b2 : ∀ u ∈ S, ∀ e ∈ H', ∀ ξ w, |fderiv ℝ (lz_58a ℓ ξ) (u, e) (0, w)| ≤ A * GaussianLean.wEnv γ' ξ * ‖w‖
  /-- `|∂_η∂_{u_a}ℓ| ≤ Aδ_aw'w_aΛ^{k_a}` -/
  b3 : ∀ u ∈ S, ∀ e ∈ H', ∀ ξ a w, |fderiv ℝ (fderiv ℝ (lz_58a ℓ ξ)) (u, e) (0, w) (eA_58a r a)| ≤
    A * (δ a * (GaussianLean.wEnv (g a) ξ * lamH h ξ ^ k a) * GaussianLean.wEnv γ' ξ) * ‖w‖
  /-- `|∂_{u_a}∂_{u_b}ℓ| ≤ Aδ_aδ_bw_aw_bΛ^{k_a+k_b}`, `η ∈ H` -/
  b4 : ∀ u ∈ S, ∀ e ∈ H, ∀ ξ a b, |fderiv ℝ (fderiv ℝ (lz_58a ℓ ξ)) (u, e) (eA_58a r b) (eA_58a r a)| ≤
    A * ((δ a * (GaussianLean.wEnv (g a) ξ * lamH h ξ ^ k a)) * (δ b * (GaussianLean.wEnv (g b) ξ * lamH h ξ ^ k b)))

/-- `|∂²_ηℓ| ≤ Aw'` on `S × H'`. -/
def NuisSecond_58a (ℓ : (Fin q → ℝ) → P3Vec r → (Fin d → ℝ) → ℝ) (S : Set (Fin q → ℝ)) (H' : Set (P3Vec r)) (γ' A : ℝ) : Prop :=
  ∀ u ∈ S, ∀ e ∈ H', ∀ ξ w w', |fderiv ℝ (fderiv ℝ (lz_58a ℓ ξ)) (u, e) (0, w) (0, w')| ≤ A * GaussianLean.wEnv γ' ξ * ‖w‖ * ‖w'‖

/-! ### Pointwise calculus -/

section calc58
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

lemma exp_first_58a {ℓ : Z → ℝ} {z : Z} (hd : DifferentiableAt ℝ ℓ z) (v : Z) :
    fderiv ℝ (fun z => Real.exp (ℓ z)) z v = Real.exp (ℓ z) * fderiv ℝ ℓ z v := by
  rw [hd.hasFDerivAt.exp.fderiv]; rfl

lemma exp_second_58a {ℓ : Z → ℝ} {O : Set Z} (ho : IsOpen O) (hℓ : ContDiffOn ℝ 2 ℓ O) {e : Z} (he : e ∈ O) (v w : Z) :
    fderiv ℝ (fderiv ℝ (fun e => Real.exp (ℓ e))) e v w =
      Real.exp (ℓ e) * (fderiv ℝ (fderiv ℝ ℓ) e v w + fderiv ℝ ℓ e v * fderiv ℝ ℓ e w) := by
  have hd : ∀ e' ∈ O, HasFDerivAt ℓ (fderiv ℝ ℓ e') e' := fun e' he' =>
    ((hℓ.contDiffAt (ho.mem_nhds he')).differentiableAt (by norm_num)).hasFDerivAt
  have hev : fderiv ℝ (fun e => Real.exp (ℓ e)) =ᶠ[𝓝 e] fun e' => Real.exp (ℓ e') • fderiv ℝ ℓ e' :=
    eventually_of_mem (ho.mem_nhds he) fun e' he' => (hd e' he').exp.fderiv
  have hD2 : DifferentiableAt ℝ (fderiv ℝ ℓ) e :=
    ((hℓ.contDiffAt (ho.mem_nhds he)).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have h3 : HasFDerivAt (fun e' => Real.exp (ℓ e') • fderiv ℝ ℓ e') (Real.exp (ℓ e) • fderiv ℝ (fderiv ℝ ℓ) e +
      (Real.exp (ℓ e) • fderiv ℝ ℓ e).smulRight (fderiv ℝ ℓ e)) e := (hd e he).exp.smul hD2.hasFDerivAt
  rw [hev.fderiv_eq, h3.fderiv]
  show Real.exp (ℓ e) * (fderiv ℝ (fderiv ℝ ℓ) e v w) + (Real.exp (ℓ e) * fderiv ℝ ℓ e v) * fderiv ℝ ℓ e w = _
  ring

lemma second_symm_58a {ℓ : Z → ℝ} {O : Set Z} (ho : IsOpen O) (hℓ : ContDiffOn ℝ 2 ℓ O) {e : Z} (he : e ∈ O) (v w : Z) :
    fderiv ℝ (fderiv ℝ ℓ) e v w = fderiv ℝ (fderiv ℝ ℓ) e w v :=
  ((hℓ.contDiffAt (ho.mem_nhds he)).isSymmSndFDerivAt (by simp)) v w

end calc58

/-- `‖D‖ ≤ ∑_a‖D e_a‖` (sup norm on `ℝ^q`). -/
lemma clm_norm_le_sum_58a {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] (D : (Fin q → ℝ) →L[ℝ] W) :
    ‖D‖ ≤ ∑ a, ‖D (Pi.single a 1)‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun _ _ => norm_nonneg _) fun v => ?_
  have hv : v = ∑ a, v a • (Pi.single a (1 : ℝ) : Fin q → ℝ) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv, map_sum]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [map_smul, norm_smul, mul_comm]
  exact mul_le_mul_of_nonneg_left (norm_le_pi_norm v a) (norm_nonneg _)

/-- `‖D‖ ≤ ∑_a‖D(e_a,0)‖ + ‖D(0,·)‖`. -/
lemma clm_prod_norm_58a {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] (D : ((Fin q → ℝ) × P3Vec r) →L[ℝ] W) {B : ℝ}
    (hB : 0 ≤ B) (h2 : ∀ w, ‖D (0, w)‖ ≤ B * ‖w‖) : ‖D‖ ≤ (∑ a, ‖D (eA_58a r a)‖) + B := by
  refine ContinuousLinearMap.opNorm_le_bound _ (add_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _) hB) fun z => ?_
  have e1 : D z = (D.comp (ContinuousLinearMap.inl ℝ _ _)) z.1 + D (0, z.2) := by
    show D z = D (z.1, 0) + D (0, z.2)
    rw [← map_add]; simp
  have h3 := (D.comp (ContinuousLinearMap.inl ℝ (Fin q → ℝ) (P3Vec r))).le_opNorm z.1
  have h4 := clm_norm_le_sum_58a (D.comp (ContinuousLinearMap.inl ℝ (Fin q → ℝ) (P3Vec r)))
  have h5 : ∑ a, ‖(D.comp (ContinuousLinearMap.inl ℝ (Fin q → ℝ) (P3Vec r))) (Pi.single a 1)‖ = ∑ a, ‖D (eA_58a r a)‖ := rfl
  rw [h5] at h4
  have h6 : ‖z.1‖ ≤ ‖z‖ := norm_fst_le z
  have h7 : ‖z.2‖ ≤ ‖z‖ := norm_snd_le z
  rw [e1, add_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact h3.trans (mul_le_mul h4 h6 (norm_nonneg _) (Finset.sum_nonneg fun _ _ => norm_nonneg _))
  · exact (h2 z.2).trans (mul_le_mul_of_nonneg_left h7 hB)

namespace NuisStage_58a

variable {ℓ : (Fin q → ℝ) → P3Vec r → (Fin d → ℝ) → ℝ} {S : Set (Fin q → ℝ)} {H H' : Set (P3Vec r)}
  {η₀ : P3Vec r} {g : Fin q → ℝ} {k : Fin q → ℕ} {γ' : ℝ} {δ : Fin q → ℝ} {A h : ℝ}
  (T : NuisStage_58a ℓ S H H' η₀ g k γ' δ A h)

include T

theorem O_open : IsOpen (S ×ˢ H') := T.S_open.prod T.H'_open

theorem η0_mem' : η₀ ∈ H' := T.H_sub T.η0_mem

theorem diff {u : Fin q → ℝ} (hu : u ∈ S) {e : P3Vec r} (he : e ∈ H') (ξ : Fin d → ℝ) :
    DifferentiableAt ℝ (lz_58a ℓ ξ) (u, e) :=
  ((T.c2 ξ).contDiffAt (T.O_open.mem_nhds ⟨hu, he⟩)).differentiableAt (by norm_num)

theorem diff2 {u : Fin q → ℝ} (hu : u ∈ S) {e : P3Vec r} (he : e ∈ H') (ξ : Fin d → ℝ) :
    DifferentiableAt ℝ (fderiv ℝ (lz_58a ℓ ξ)) (u, e) :=
  (((T.c2 ξ).contDiffAt (T.O_open.mem_nhds ⟨hu, he⟩)).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)

theorem P_nonneg (ξ : Fin d → ℝ) (a : Fin q) : 0 ≤ GaussianLean.wEnv (g a) ξ * lamH h ξ ^ k a :=
  mul_nonneg (GaussianLean.wEnv_nonneg _ _) (pow_nonneg (by linarith [one_le_lamH h ξ]) _)

theorem P_le (ξ : Fin d → ℝ) (a : Fin q) : GaussianLean.wEnv (g a) ξ * lamH h ξ ^ k a ≤ lamH h ξ := by
  have hl := one_le_lamH h ξ
  have h1 : lamH h ξ ^ k a ≤ lamH h ξ := (pow_le_pow_right₀ hl (T.k_le a)).trans (pow_one _).le
  calc _ ≤ 1 * lamH h ξ := mul_le_mul (GaussianLean.wEnv_le_one (T.g_nonneg a) ξ) h1 (by positivity) zero_le_one
    _ = _ := one_mul _

/-- `|∂_{u_a}ℓ| ≤ A(1+D₀)δ_aw_aΛ^{k_a}` for `e ∈ H'`, `|e-η₀| ≤ D₀`. -/
theorem b1' {u : Fin q → ℝ} (hu : u ∈ S) {e : P3Vec r} (he : e ∈ H') {D₀ : ℝ} (hD : ‖e - η₀‖ ≤ D₀) (ξ : Fin d → ℝ) (a : Fin q) :
    |fderiv ℝ (lz_58a ℓ ξ) (u, e) (eA_58a r a)| ≤ A * (1 + D₀) * (δ a * (GaussianLean.wEnv (g a) ξ * lamH h ξ ^ k a)) := by
  set P := GaussianLean.wEnv (g a) ξ * lamH h ξ ^ k a
  have hP : 0 ≤ P := T.P_nonneg ξ a
  have hA := T.A_nonneg
  have hδ := T.δ_nonneg a
  have hder : ∀ e' ∈ H', HasFDerivAt (fun e => fderiv ℝ (lz_58a ℓ ξ) (u, e) (eA_58a r a))
      (((fderiv ℝ (fderiv ℝ (lz_58a ℓ ξ)) (u, e')).comp (ContinuousLinearMap.inr ℝ _ _)).flip (eA_58a r a)) e' := fun e' he' => by
    have h1 : HasFDerivAt (fun e : P3Vec r => ((u, e) : (Fin q → ℝ) × P3Vec r)) (ContinuousLinearMap.inr ℝ _ _) e' :=
      (hasFDerivAt_const u e').prodMk (hasFDerivAt_id e')
    have h2 := (T.diff2 hu he' ξ).hasFDerivAt.comp e' h1
    simpa using h2.clm_apply (hasFDerivAt_const (eA_58a r a) e')
  have hmv := mv_56a T.H'_convex (fun e' he' => (hder e' he').differentiableAt) (B := A * (δ a * P)) (fun e' he' => by
    rw [(hder e' he').fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
    rw [Real.norm_eq_abs]
    refine (T.b3 u hu e' he' ξ a w).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (mul_nonneg hδ hP) (GaussianLean.wEnv_le_one T.γ'_nonneg ξ)) hA)
    T.η0_mem' he
  have h0 := T.b1 u hu ξ a
  have h3 : A * (δ a * P) * ‖e - η₀‖ ≤ A * (δ a * P) * D₀ := mul_le_mul_of_nonneg_left hD (by positivity)
  have h4 := abs_sub_abs_le_abs_sub (fderiv ℝ (lz_58a ℓ ξ) (u, e) (eA_58a r a)) (fderiv ℝ (lz_58a ℓ ξ) (u, η₀) (eA_58a r a))
  have h0' : |fderiv ℝ (lz_58a ℓ ξ) (u, η₀) (eA_58a r a)| ≤ A * (δ a * P) := h0
  have e1 : A * (1 + D₀) * (δ a * P) = A * (δ a * P) + A * (δ a * P) * D₀ := by ring
  rw [e1]; linarith

/-- `‖∂_zℓ‖ ≤ CΛ`. -/
theorem norm1 {u : Fin q → ℝ} (hu : u ∈ S) {e : P3Vec r} (he : e ∈ H') {D₀ : ℝ} (hD0 : 0 ≤ D₀) (hD : ‖e - η₀‖ ≤ D₀) (ξ : Fin d → ℝ) :
    ‖fderiv ℝ (lz_58a ℓ ξ) (u, e)‖ ≤ (A * (1 + D₀) * (∑ a, δ a) + A) * lamH h ξ := by
  have hA := T.A_nonneg
  have hl := one_le_lamH h ξ
  have hW0 := GaussianLean.wEnv_nonneg γ' ξ
  have hW := GaussianLean.wEnv_le_one T.γ'_nonneg ξ
  refine (clm_prod_norm_58a _ (mul_nonneg hA hW0) (fun w => by rw [Real.norm_eq_abs]; exact T.b2 u hu e he ξ w)).trans ?_
  have h1 : ∑ a, ‖fderiv ℝ (lz_58a ℓ ξ) (u, e) (eA_58a r a)‖ ≤ ∑ a, A * (1 + D₀) * (δ a * lamH h ξ) :=
    Finset.sum_le_sum fun a _ => by
      rw [Real.norm_eq_abs]
      exact (T.b1' hu he hD ξ a).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (T.P_le ξ a) (T.δ_nonneg a)) (by positivity))
  rw [← Finset.mul_sum, ← Finset.sum_mul] at h1
  have h2 : A * GaussianLean.wEnv γ' ξ ≤ A * lamH h ξ := mul_le_mul_of_nonneg_left (hW.trans hl) hA
  calc _ ≤ A * (1 + D₀) * ((∑ a, δ a) * lamH h ξ) + A * lamH h ξ := add_le_add h1 h2
    _ = _ := by ring

end NuisStage_58a

end MLEJets.Bridge
