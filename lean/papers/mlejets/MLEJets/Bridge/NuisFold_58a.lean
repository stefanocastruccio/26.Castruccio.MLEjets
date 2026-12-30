import MLEJets.Bridge.NuisStage_58a

/-!
# `lem:pc-nuis`: folded bounds at one stage (58a)

`stage_bounds_58a`: at `u` where `f_{u,η₀}` is comparable to the base `f₀` (`NearBase_56a`) and `e ∈ H'`, `|e-η₀| ≤ D₀`:
the folded ratio, `(∂_{u_a}f)_h`, `(∂_ηf)_h`, `(∂_{u_a}∂_ηf)_h`, `(∂_{u_a}∂_{u_b}f)_h` (`e ∈ H`), `(∂²_ηf)_h` (under
`|∂²_ηlog f| ≤ Aw'`), relative to `f_{0,h}`. The constant depends on `c, C, s, C₀, K, A, D₀, d` only.
-/

noncomputable section
set_option autoImplicit false

namespace MLEJets.Bridge

open Real Filter Topology GaussianLean GaussianLean.Skeleton MLEJets.Partials19b

variable {q r d : ℕ}

/-- Restriction of a functional of `(u,η)` to `η`. -/
def resR_58a (q r : ℕ) : (((Fin q → ℝ) × P3Vec r) →L[ℝ] ℝ) →L[ℝ] (P3Vec r →L[ℝ] ℝ) :=
  (ContinuousLinearMap.compL ℝ (P3Vec r) ((Fin q → ℝ) × P3Vec r) ℝ).flip (ContinuousLinearMap.inr ℝ (Fin q → ℝ) (P3Vec r))

@[simp] lemma resR_apply_58a (D : ((Fin q → ℝ) × P3Vec r) →L[ℝ] ℝ) (w : P3Vec r) : resR_58a q r D w = D (0, w) := rfl

/-- The envelope `M^h_a = m_{g_a}Λ̄_h^{k_a}`. -/
def envM_58a (h : ℝ) (g : Fin q → ℝ) (k : Fin q → ℕ) (a : Fin q) (ω : Fin d → ℝ) : ℝ :=
  mEnv h (g a) ω * LambdaBar h (dualLattice h) ω ^ k a

lemma envM_nonneg_58a (h : ℝ) (g : Fin q → ℝ) (k : Fin q → ℕ) (a : Fin q) (ω : Fin d → ℝ) : 0 ≤ envM_58a h g k a ω :=
  mul_nonneg (mEnv_nonneg _ _ _) (pow_nonneg (zero_le_one.trans (one_le_LambdaBar h (dualLattice h) ω)) _)

/-- The aliases of `ω`. -/
abbrev al_58a (h : ℝ) (ω : Fin d → ℝ) (q : Fin d → ℤ) : Fin d → ℝ := ω + (2 * π / h) • intVec q

variable {ℓ : (Fin q → ℝ) → P3Vec r → (Fin d → ℝ) → ℝ} {S : Set (Fin q → ℝ)} {H H' : Set (P3Vec r)}
  {η₀ : P3Vec r} {g : Fin q → ℝ} {k : Fin q → ℕ} {γ' : ℝ} {δ : Fin q → ℝ} {A h : ℝ}

theorem NuisStage_58a.nearBase (T : NuisStage_58a ℓ S H H' η₀ g k γ' δ A h) {u : Fin q → ℝ} (hu : u ∈ S) {e : P3Vec r} (he : e ∈ H') {D₀ : ℝ}
    (hD : ‖e - η₀‖ ≤ D₀) {f₀ : (Fin d → ℝ) → ℝ} {c C s C₀ K ε : ℝ} (hf₀ : ∀ ξ, 0 < f₀ ξ)
    (hN : NearBase_56a f₀ (fun ξ => Real.exp (ℓ u η₀ ξ)) c C s C₀ K h ε) :
    NearBase_56a f₀ (fun ξ => Real.exp (ℓ u e ξ)) c C s (C₀ + A * D₀) K h ε where
  h_pos := hN.h_pos
  h_le := hN.h_le
  e_nonneg := hN.e_nonneg
  e_log := hN.e_log
  lo := hN.lo
  hi := hN.hi
  pos ξ := Real.exp_pos _
  ratio ξ := by
    have hA := T.A_nonneg
    have hW := GaussianLean.wEnv_le_one T.γ'_nonneg ξ
    have hder : ∀ e' ∈ H', HasFDerivAt (fun e => ℓ u e ξ) ((fderiv ℝ (lz_58a ℓ ξ) (u, e')).comp (ContinuousLinearMap.inr ℝ _ _)) e' :=
      fun e' he' => (T.diff hu he' ξ).hasFDerivAt.comp e' ((hasFDerivAt_const u e').prodMk (hasFDerivAt_id e'))
    have hmv := mv_56a T.H'_convex (fun e' he' => (hder e' he').differentiableAt) (B := A) (fun e' he' => by
      rw [(hder e' he').fderiv]
      refine ContinuousLinearMap.opNorm_le_bound _ hA fun w => ?_
      rw [Real.norm_eq_abs]
      exact (T.b2 u hu e' he' ξ w).trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hA hW) (norm_nonneg _)))
      T.η0_mem' he
    have h1 := hN.ratio ξ
    have h2 : A * ‖e - η₀‖ ≤ A * D₀ := mul_le_mul_of_nonneg_left hD hA
    rw [Real.log_div (Real.exp_pos _).ne' (hf₀ ξ).ne', Real.log_exp] at h1 ⊢
    have h3 : ℓ u e ξ - Real.log (f₀ ξ) = (ℓ u η₀ ξ - Real.log (f₀ ξ)) + (ℓ u e ξ - ℓ u η₀ ξ) := by ring
    rw [h3]
    refine (abs_add_le _ _).trans ?_
    linarith

/-- `‖∂²_zℓ‖ ≤ CΛ²` for `e ∈ H`, under the bound on `∂²_ηℓ`. -/
theorem NuisStage_58a.norm2 (T : NuisStage_58a ℓ S H H' η₀ g k γ' δ A h) (h5 : NuisSecond_58a ℓ S H' γ' A) {u : Fin q → ℝ} (hu : u ∈ S)
    {e : P3Vec r} (he : e ∈ H) (ξ : Fin d → ℝ) :
    ‖fderiv ℝ (fderiv ℝ (lz_58a ℓ ξ)) (u, e)‖ ≤ (A * ((∑ a, δ a) * (∑ a, δ a) + 2 * (∑ a, δ a) + 1)) * lamH h ξ ^ 2 := by
  have hA := T.A_nonneg
  have heH := T.H_sub he
  have hl := one_le_lamH h ξ
  have hl2 : lamH h ξ ≤ lamH h ξ ^ 2 := by nlinarith
  have hW0 := GaussianLean.wEnv_nonneg γ' ξ
  have hW := GaussianLean.wEnv_le_one T.γ'_nonneg ξ
  have hP := T.P_nonneg ξ
  have hPl := T.P_le ξ
  have hδ := T.δ_nonneg
  set Λ := lamH h ξ
  set P : Fin q → ℝ := fun a => GaussianLean.wEnv (g a) ξ * Λ ^ k a
  set W := GaussianLean.wEnv γ' ξ
  set D := fderiv ℝ (fderiv ℝ (lz_58a ℓ ξ)) (u, e)
  set s := ∑ a, δ a
  have hs : 0 ≤ s := Finset.sum_nonneg fun a _ => hδ a
  have hPW : ∀ a, δ a * P a * W ≤ δ a * Λ := fun a =>
    (mul_le_of_le_one_right (mul_nonneg (hδ a) (hP a)) hW).trans (mul_le_mul_of_nonneg_left (hPl a) (hδ a))
  have b3' : ∀ a w, |D (eA_58a r a) (0, w)| ≤ A * (δ a * Λ) * ‖w‖ := fun a w => by
    rw [second_symm_58a T.O_open (T.c2 ξ) ⟨hu, heH⟩]
    exact (T.b3 u hu e heH ξ a w).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hPW a) hA) (norm_nonneg _))
  have n1 : ∀ b, ‖D (eA_58a r b)‖ ≤ A * (s * Λ) * (δ b * Λ) + A * (δ b * Λ) := fun b => by
    refine (clm_prod_norm_58a _ (B := A * (δ b * Λ)) (mul_nonneg hA (mul_nonneg (hδ b) (by linarith))) (b3' b)).trans
      (add_le_add_left ?_ _)
    calc ∑ a, ‖D (eA_58a r b) (eA_58a r a)‖ ≤ ∑ a, A * (δ a * Λ) * (δ b * Λ) := Finset.sum_le_sum fun a _ => by
          rw [Real.norm_eq_abs]
          refine (T.b4 u hu e he ξ a b).trans ?_
          rw [show A * (δ a * Λ) * (δ b * Λ) = A * ((δ a * Λ) * (δ b * Λ)) by ring]
          exact mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left (hPl a) (hδ a))
            (mul_le_mul_of_nonneg_left (hPl b) (hδ b)) (mul_nonneg (hδ b) (hP b)) (mul_nonneg (hδ a) (by linarith))) hA
      _ = _ := by rw [← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul]
  have n2 : ∀ w, ‖D (0, w)‖ ≤ (A * (s * Λ) + A) * ‖w‖ := fun w => by
    refine (clm_prod_norm_58a _ (B := A * ‖w‖) (by positivity) (fun w' => ?_)).trans ?_
    · rw [Real.norm_eq_abs]
      exact (h5 u hu e heH ξ w w').trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hA hW)
        (norm_nonneg _)) (norm_nonneg _))
    · rw [add_mul]
      refine add_le_add_left ?_ _
      calc ∑ a, ‖D (0, w) (eA_58a r a)‖ ≤ ∑ a, A * (δ a * Λ) * ‖w‖ := Finset.sum_le_sum fun a _ => by
            rw [Real.norm_eq_abs]
            exact (T.b3 u hu e heH ξ a w).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hPW a) hA) (norm_nonneg _))
        _ = _ := by rw [← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul]
  refine (clm_prod_norm_58a D (B := A * (s * Λ) + A) (by positivity) n2).trans ?_
  have n3 : ∑ b, ‖D (eA_58a r b)‖ ≤ A * (s * Λ) * (s * Λ) + A * (s * Λ) := by
    refine (Finset.sum_le_sum fun b _ => n1 b).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_mul]
  have t1 : A * s * Λ ≤ A * s * Λ ^ 2 := mul_le_mul_of_nonneg_left hl2 (by positivity)
  have t2 : A * 1 ≤ A * Λ ^ 2 := mul_le_mul_of_nonneg_left (hl.trans hl2) hA
  nlinarith

set_option maxHeartbeats 1600000 in
theorem stage_bounds_58a {c C s C₀ K A D₀ : ℝ} (hc : 0 < c) (hC : 0 ≤ C) (hs : (d : ℝ) < s) (hK : 0 ≤ K) (hA : 0 ≤ A) (hD₀ : 0 ≤ D₀) :
    ∃ Cs e₀ : ℝ, 0 < Cs ∧ 0 < e₀ ∧ ∀ (ℓ : (Fin q → ℝ) → P3Vec r → (Fin d → ℝ) → ℝ) (S : Set (Fin q → ℝ)) (H H' : Set (P3Vec r))
      (η₀ : P3Vec r) (g : Fin q → ℝ) (k : Fin q → ℕ) (γ' : ℝ) (δ : Fin q → ℝ) (h ε : ℝ) (f₀ : (Fin d → ℝ) → ℝ),
      NuisStage_58a ℓ S H H' η₀ g k γ' δ A h → ∀ u ∈ S, NearBase_56a f₀ (fun ξ => Real.exp (ℓ u η₀ ξ)) c C s C₀ K h ε → ε ≤ e₀ →
      ∀ e ∈ H', ‖e - η₀‖ ≤ D₀ → ∀ ω : Fin d → ℝ,
      (0 < foldSum h f₀ ω ∧ Cs⁻¹ ≤ foldSum h (fun ξ => Real.exp (ℓ u e ξ)) ω / foldSum h f₀ ω ∧
        foldSum h (fun ξ => Real.exp (ℓ u e ξ)) ω / foldSum h f₀ ω ≤ Cs) ∧
      Summable (fun q => ‖fderiv ℝ (fz_58a ℓ (al_58a h ω q)) (u, e)‖) ∧
      (∀ a, ‖∑' q, fderiv ℝ (fz_58a ℓ (al_58a h ω q)) (u, e) (eA_58a r a)‖ ≤ Cs * (δ a * envM_58a h g k a ω) * foldSum h f₀ ω) ∧
      (‖∑' q, resR_58a _ _ (fderiv ℝ (fz_58a ℓ (al_58a h ω q)) (u, e))‖ ≤ Cs * mEnv h γ' ω * foldSum h f₀ ω) ∧
      (∀ a, ‖∑' q, resR_58a _ _ (fderiv ℝ (fderiv ℝ (fz_58a ℓ (al_58a h ω q))) (u, e) (eA_58a r a))‖ ≤
        Cs * (δ a * envM_58a h g k a ω * mEnv h γ' ω) * foldSum h f₀ ω) ∧
      (e ∈ H → ∀ a b, ‖∑' q, fderiv ℝ (fderiv ℝ (fz_58a ℓ (al_58a h ω q))) (u, e) (eA_58a r b) (eA_58a r a)‖ ≤
        Cs * ((δ a * envM_58a h g k a ω) * (δ b * envM_58a h g k b ω)) * foldSum h f₀ ω) ∧
      (NuisSecond_58a ℓ S H' γ' A →
        ‖∑' q, (resR_58a _ _).comp ((fderiv ℝ (fderiv ℝ (fz_58a ℓ (al_58a h ω q))) (u, e)).comp (ContinuousLinearMap.inr ℝ _ _))‖ ≤
          Cs * mEnv h γ' ω * foldSum h f₀ ω) ∧
      (NuisSecond_58a ℓ S H' γ' A → e ∈ H →
        Summable (fun q => ‖fderiv ℝ (fderiv ℝ (fz_58a ℓ (al_58a h ω q))) (u, e)‖)) := by
  obtain ⟨C', e₀, hC', he₀, hcore⟩ := fold_core_56a (d := d) (C₀ := C₀ + A * D₀) hc hC hs hK
  set A1 := A * (1 + D₀) with hA1d
  have hA1 : 0 ≤ A1 := by positivity
  set Q := 1 + A1 + A + A * A1 + A1 * A1 + A * A with hQ
  have p1 : 0 ≤ A * A1 := by positivity
  have p2 : 0 ≤ A1 * A1 := by positivity
  have p3 : 0 ≤ A * A := by positivity
  have hQ1 : 1 ≤ Q := by simp only [Q]; linarith
  refine ⟨C' * Q, e₀, by positivity, he₀, fun ℓ S H H' η₀ g k γ' δ h ε f₀ T u hu hN hε e he hD ω => ?_⟩
  have hf₀ : ∀ ξ, 0 < f₀ ξ := fun ξ => lt_of_lt_of_le (by positivity) (hN.lo ξ)
  obtain ⟨⟨r0, r1, r2⟩, hv, -⟩ := hcore f₀ _ h ε (T.nearBase hu he hD hf₀ hN) hε ω
  have hδ := T.δ_nonneg
  have hP := fun ξ a => T.P_nonneg ξ a
  have hW0 := fun ξ : Fin d → ℝ => GaussianLean.wEnv_nonneg γ' ξ
  have hdf : ∀ ξ v, fderiv ℝ (fz_58a ℓ ξ) (u, e) v = Real.exp (ℓ u e ξ) * fderiv ℝ (lz_58a ℓ ξ) (u, e) v := fun ξ v =>
    exp_first_58a (T.diff hu he ξ) v
  have hdf2 : ∀ ξ v w, fderiv ℝ (fderiv ℝ (fz_58a ℓ ξ)) (u, e) v w = Real.exp (ℓ u e ξ) *
      (fderiv ℝ (fderiv ℝ (lz_58a ℓ ξ)) (u, e) v w + fderiv ℝ (lz_58a ℓ ξ) (u, e) v * fderiv ℝ (lz_58a ℓ ξ) (u, e) w) := fun ξ v w =>
    exp_second_58a T.O_open (T.c2 ξ) ⟨hu, he⟩ v w
  have b1 := fun ξ a => T.b1' hu he hD ξ a
  have b2 := fun ξ w => T.b2 u hu e he ξ w
  have b3 := fun ξ a w => T.b3 u hu e he ξ a w
  have hm := fun (t : ℝ) => mEnv_nonneg (d := d) h t ω
  have hM := fun a => envM_nonneg_58a h g k a ω
  -- enlarge the constant
  have hup : ∀ (x t : ℝ), 0 ≤ t → 0 ≤ x → x ≤ Q → C' * x * t * foldSum h f₀ ω ≤ C' * Q * t * foldSum h f₀ ω := fun x t ht hx hxQ =>
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hxQ hC'.le) ht) r0.le
  have hpad : ∀ x y : ℝ, |x + y| ≤ |x| + |y| := abs_add_le
  refine ⟨⟨r0, ?_, ?_⟩, ?_, fun a => ?_, ?_, fun a => ?_, fun heH a b => ?_, fun h5 => ?_, fun h5 heH => ?_⟩
  · refine (inv_anti₀ hC' (le_mul_of_one_le_right hC'.le hQ1)).trans r1
  · exact r2.trans (le_mul_of_one_le_right hC'.le hQ1)
  · refine (hv _ (fun ξ => fderiv ℝ (fz_58a ℓ ξ) (u, e)) 1 0 (A * (1 + D₀) * (∑ a, δ a) + A) (by norm_num) le_rfl
      (add_nonneg (mul_nonneg hA1 (Finset.sum_nonneg fun a _ => hδ a)) hA) (fun ξ => ?_)).1
    have h1 := (T.diff hu he ξ).hasFDerivAt.exp.fderiv
    have h2 : fderiv ℝ (fz_58a ℓ ξ) (u, e) = Real.exp (ℓ u e ξ) • fderiv ℝ (lz_58a ℓ ξ) (u, e) := h1
    rw [h2, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm, wEnv_zero', mul_one, pow_one]
    exact mul_le_mul_of_nonneg_right (T.norm1 hu he hD₀ hD ξ) (Real.exp_pos _).le
  · refine (hv ℝ (fun ξ => fderiv ℝ (fz_58a ℓ ξ) (u, e) (eA_58a r a)) (k a) (g a) (A1 * δ a) ((T.k_le a).trans (by norm_num))
      (T.g_nonneg a) (mul_nonneg hA1 (hδ a)) (fun ξ => ?_)).2.trans ?_
    · rw [hdf, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
      refine mul_le_mul_of_nonneg_right ((b1 ξ a).trans (le_of_eq ?_)) (Real.exp_pos _).le
      ring
    · refine le_trans (le_of_eq ?_) (hup A1 (δ a * envM_58a h g k a ω) (mul_nonneg (hδ a) (hM a)) hA1 (by simp only [Q]; linarith))
      unfold envM_58a; ring
  · refine (hv _ (fun ξ => resR_58a q r (fderiv ℝ (fz_58a ℓ ξ) (u, e))) 0 γ' A (by norm_num) T.γ'_nonneg hA (fun ξ => ?_)).2.trans ?_
    · refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (mul_nonneg (mul_nonneg hA (hW0 ξ)) (by positivity)) (Real.exp_pos _).le) fun w => ?_
      rw [resR_apply_58a, hdf, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), pow_zero, mul_one]
      calc Real.exp (ℓ u e ξ) * _ ≤ Real.exp (ℓ u e ξ) * (A * GaussianLean.wEnv γ' ξ * ‖w‖) :=
            mul_le_mul_of_nonneg_left (b2 ξ w) (Real.exp_pos _).le
        _ = _ := by ring
    · refine le_trans (le_of_eq ?_) (hup A (mEnv h γ' ω) (hm _) hA (by simp only [Q]; linarith))
      rw [pow_zero, mul_one]
  · refine (hv _ (fun ξ => resR_58a q r (fderiv ℝ (fderiv ℝ (fz_58a ℓ ξ)) (u, e) (eA_58a r a))) (k a) (g a + γ') ((A + A * A1) * δ a)
      ((T.k_le a).trans (by norm_num)) (add_nonneg (T.g_nonneg a) T.γ'_nonneg) (mul_nonneg (by positivity) (hδ a)) (fun ξ => ?_)).2.trans ?_
    · have hl : 0 ≤ lamH h ξ ^ k a := pow_nonneg (by linarith [one_le_lamH h ξ]) _
      have hwn := GaussianLean.wEnv_nonneg (g a + γ') ξ
      refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (hδ a)) hwn) hl) (Real.exp_pos _).le) fun w => ?_
      rw [resR_apply_58a, hdf2, second_symm_58a T.O_open (T.c2 ξ) ⟨hu, he⟩, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _),
        wEnv_add]
      have h3 := b3 ξ a w
      have h4 := mul_le_mul (b1 ξ a) (b2 ξ w) (abs_nonneg _) (mul_nonneg hA1 (mul_nonneg (hδ a) (hP ξ a)))
      rw [← abs_mul] at h4
      have h6 := (hpad _ _).trans (add_le_add h3 h4)
      refine (mul_le_mul_of_nonneg_left h6 (Real.exp_pos _).le).trans (le_of_eq ?_)
      simp only [A1]; ring
    · refine le_trans (le_of_eq ?_) (hup (A + A * A1) (δ a * envM_58a h g k a ω * mEnv h γ' ω) (mul_nonneg (mul_nonneg (hδ a) (hM a)) (hm _))
        (by positivity) (by simp only [Q]; linarith))
      rw [mEnv_add]; unfold envM_58a; ring
  · refine (hv ℝ (fun ξ => fderiv ℝ (fderiv ℝ (fz_58a ℓ ξ)) (u, e) (eA_58a r b) (eA_58a r a)) (k a + k b) (g a + g b)
      ((A + A1 * A1) * (δ a * δ b)) (by have := T.k_le a; have := T.k_le b; omega) (add_nonneg (T.g_nonneg a) (T.g_nonneg b))
      (mul_nonneg (by positivity) (mul_nonneg (hδ a) (hδ b))) (fun ξ => ?_)).2.trans ?_
    · rw [hdf2, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), wEnv_add, pow_add]
      have h4 := mul_le_mul (b1 ξ b) (b1 ξ a) (abs_nonneg _) (mul_nonneg hA1 (mul_nonneg (hδ b) (hP ξ b)))
      rw [← abs_mul] at h4
      have h6 := (hpad _ _).trans (add_le_add (T.b4 u hu e heH ξ a b) h4)
      refine (mul_le_mul_of_nonneg_left h6 (Real.exp_pos _).le).trans (le_of_eq ?_)
      simp only [A1]; ring
    · refine le_trans (le_of_eq ?_) (hup (A + A1 * A1) ((δ a * envM_58a h g k a ω) * (δ b * envM_58a h g k b ω))
        (mul_nonneg (mul_nonneg (hδ a) (hM a)) (mul_nonneg (hδ b) (hM b))) (by positivity) (by simp only [Q]; linarith))
      rw [mEnv_add, pow_add]; unfold envM_58a; ring
  · refine (hv _ (fun ξ => (resR_58a q r).comp ((fderiv ℝ (fderiv ℝ (fz_58a ℓ ξ)) (u, e)).comp (ContinuousLinearMap.inr ℝ _ _))) 0 γ'
      (A + A * A) (by norm_num) T.γ'_nonneg (by positivity) (fun ξ => ?_)).2.trans ?_
    · have hWl := GaussianLean.wEnv_le_one T.γ'_nonneg ξ
      have hc0 : 0 ≤ (A + A * A) * GaussianLean.wEnv γ' ξ * lamH h ξ ^ 0 * Real.exp (ℓ u e ξ) :=
        mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (hW0 ξ)) (by simp)) (Real.exp_pos _).le
      refine ContinuousLinearMap.opNorm_le_bound _ hc0 fun w => ?_
      refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hc0 (norm_nonneg _)) fun w' => ?_
      show ‖fderiv ℝ (fderiv ℝ (fz_58a ℓ ξ)) (u, e) (0, w) (0, w')‖ ≤ _
      rw [hdf2, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), pow_zero, mul_one]
      have h4 := mul_le_mul (b2 ξ w) (b2 ξ w') (abs_nonneg _) (mul_nonneg (mul_nonneg hA (hW0 ξ)) (norm_nonneg _))
      rw [← abs_mul] at h4
      have h6 := (hpad _ _).trans (add_le_add (h5 u hu e he ξ w w') h4)
      refine (mul_le_mul_of_nonneg_left h6 (Real.exp_pos _).le).trans ?_
      have h7 : GaussianLean.wEnv γ' ξ * GaussianLean.wEnv γ' ξ ≤ GaussianLean.wEnv γ' ξ := mul_le_of_le_one_right (hW0 ξ) hWl
      have h8 : A * A * (GaussianLean.wEnv γ' ξ * GaussianLean.wEnv γ' ξ) * (‖w‖ * ‖w'‖) ≤ A * A * GaussianLean.wEnv γ' ξ * (‖w‖ * ‖w'‖) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h7 p3) (by positivity)
      have h9 := mul_le_mul_of_nonneg_left h8 (Real.exp_pos (ℓ u e ξ)).le
      nlinarith
    · refine le_trans (le_of_eq ?_) (hup (A + A * A) (mEnv h γ' ω) (hm _) (by positivity) (by simp only [Q]; linarith))
      rw [pow_zero, mul_one]
  · set B1 := A * (1 + D₀) * (∑ a, δ a) + A
    set B2 := A * ((∑ a, δ a) * (∑ a, δ a) + 2 * (∑ a, δ a) + 1)
    have hsd : 0 ≤ ∑ a, δ a := Finset.sum_nonneg fun a _ => hδ a
    refine (hv _ (fun ξ => fderiv ℝ (fderiv ℝ (fz_58a ℓ ξ)) (u, e)) 2 0 (B2 + B1 * B1) le_rfl le_rfl (by positivity) (fun ξ => ?_)).1
    refine (second_pt_56a T.O_open (T.c2 ξ) ⟨hu, he⟩ (T.norm2 h5 hu heH ξ) (T.norm1 hu he hD₀ hD ξ)).trans (le_of_eq ?_)
    rw [wEnv_zero']; ring

end MLEJets.Bridge
