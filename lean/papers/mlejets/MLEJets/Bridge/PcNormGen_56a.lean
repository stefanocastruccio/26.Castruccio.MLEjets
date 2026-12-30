import MLEJets.Bridge.AdaptTrue_56a

/-!
# `lem:pc-norm` (change of norming): the generic part

* `norm_change_56a`: from `Δ(J* - J)Δ → 0` and `ΔJΔ → Γ`, `Δ = diag(J)^{-1/2}`, `Δ* = diag(J*)^{-1/2}`:
  `Δ*/Δ → 1` and `Δ*J*Δ* → Γ`;
* `expand_norm_iff_56a`: the equivalence of the expansions in the two normings, for the scores and laws of the true
  covariances `F n v e` at the unnormalized local parameter `v = Δu`.
-/

noncomputable section

set_option autoImplicit false

namespace MLEJets.Bridge

open Real Set MeasureTheory Filter Topology Matrix ProbabilityTheory GaussianLean GaussianLean.Skeleton
open AsymptoticStats GaussianLean.Density

set_option linter.unusedSectionVars false

variable {q r : ℕ}

theorem norm_change_56a {J0 Js : ℕ → Matrix (Fin q) (Fin q) ℝ} {δ0 δs : ℕ → Fin q → ℝ}
    (hJ0 : ∀ n a, 0 < J0 n a a) (hδ0 : ∀ n a, δ0 n a = (J0 n a a) ^ (-(1 : ℝ) / 2))
    (hδs : ∀ n a, 0 < Js n a a → δs n a = (Js n a a) ^ (-(1 : ℝ) / 2))
    (hsub : Tendsto (fun n => P3norm (δ0 n) (Js n - J0 n)) atTop (𝓝 0))
    {Γ : Matrix (Fin q) (Fin q) ℝ} (hΓ : Tendsto (fun n => P3norm (δ0 n) (J0 n)) atTop (𝓝 Γ)) :
    (∀ a, Tendsto (fun n => δs n a / δ0 n a) atTop (𝓝 1)) ∧
      Tendsto (fun n => P3norm (δs n) (Js n)) atTop (𝓝 Γ) := by
  have hδp : ∀ n a, 0 < δ0 n a := fun n a => by rw [hδ0]; exact rpow_pos_of_pos (hJ0 n a) _
  have hX : Tendsto (fun n => P3norm (δ0 n) (Js n)) atTop (𝓝 Γ) := by
    have := hsub.add hΓ
    rw [zero_add] at this
    refine this.congr fun n => ?_
    rw [P3norm_sub]; abel
  have hd : ∀ a, Tendsto (fun n => δ0 n a ^ 2 * Js n a a) atTop (𝓝 1) := fun a => by
    have h1 := (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hsub a) a).add_const 1
    simp only [Matrix.zero_apply, zero_add] at h1
    refine h1.congr fun n => ?_
    have h2 : δ0 n a ^ 2 * J0 n a a = 1 := by
      rw [hδ0, ← rpow_natCast, ← rpow_mul (hJ0 n a).le]
      norm_num
      rw [rpow_neg_one, inv_mul_cancel₀ (hJ0 n a).ne']
    rw [P3norm_apply, Matrix.sub_apply]
    linear_combination -h2
  have hr : ∀ a, Tendsto (fun n => δs n a / δ0 n a) atTop (𝓝 1) := fun a => by
    have h1 := (hd a).rpow_const (p := -(1 : ℝ) / 2) (Or.inl one_ne_zero)
    rw [one_rpow] at h1
    refine h1.congr' ?_
    filter_upwards [(hd a).eventually (lt_mem_nhds one_pos)] with n hn
    have hJs : 0 < Js n a a := by
      by_contra h
      exact absurd hn (not_lt.2 (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (not_lt.1 h)))
    rw [hδs n a hJs, mul_rpow (sq_nonneg _) hJs.le, ← rpow_natCast, ← rpow_mul (hδp n a).le]
    norm_num
    rw [rpow_neg_one]
    ring
  refine ⟨hr, tendsto_pi_nhds.2 fun a => tendsto_pi_nhds.2 fun b => ?_⟩
  have h1 := ((hr a).mul (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hX a) b)).mul (hr b)
  rw [one_mul, mul_one] at h1
  refine h1.congr fun n => ?_
  rw [P3norm_apply, P3norm_apply]
  have ha := (hδp n a).ne'
  have hb := (hδp n b).ne'
  field_simp

variable {m : ℕ → ℕ}

/-- The covariances in the local coordinate `u = Δ⁻¹v`. -/
def normS_56a (F : ∀ n, P3Vec q → P3Vec r → Matrix (Fin (m n)) (Fin (m n)) ℝ) (Δ : ℕ → Fin q → ℝ) :
    ∀ n, P3Vec q → P3Vec r → Matrix (Fin (m n)) (Fin (m n)) ℝ := fun n u e => F n (WithLp.toLp 2 fun b => Δ n b * u b) e

/-- `Δ⁻¹(ϑ̂-ϑ₀)`. -/
def normT_56a (Δ : ℕ → Fin q → ℝ) (ϑ0 : P3Vec q) (ϑh : ∀ n, EuclideanSpace ℝ (Fin (m n)) → P3Vec q) (n : ℕ)
    (y : EuclideanSpace ℝ (Fin (m n))) : P3Vec q := WithLp.toLp 2 fun a => (ϑh n y a - ϑ0 a) / Δ n a

lemma normS_law_56a (F : ∀ n, P3Vec q → P3Vec r → Matrix (Fin (m n)) (Fin (m n)) ℝ) (Δ Δ' : ℕ → Fin q → ℝ) (n : ℕ)
    (e : P3Vec r) : tLaw_56a (normS_56a F Δ) n 0 e = tLaw_56a (normS_56a F Δ') n 0 e := by
  unfold tLaw_56a normS_56a; simp

lemma normS_score_56a (F : ∀ n, P3Vec q → P3Vec r → Matrix (Fin (m n)) (Fin (m n)) ℝ) {Δ Δ' : ℕ → Fin q → ℝ} {n : ℕ}
    (hΔ : ∀ a, Δ n a ≠ 0) (e : P3Vec r) (y : EuclideanSpace ℝ (Fin (m n))) (a : Fin q) :
    tScore_56a (normS_56a F Δ') n 0 e y a = Δ' n a / Δ n a * tScore_56a (normS_56a F Δ) n 0 e y a := by
  show deriv (fun t : ℝ => Real.log (mvGaussianPDFReal (normS_56a F Δ' n (0 + t • EuclideanSpace.single a 1) e) y)) 0 =
    _ * deriv (fun t : ℝ => Real.log (mvGaussianPDFReal (normS_56a F Δ n (0 + t • EuclideanSpace.single a 1) e) y)) 0
  set g : ℝ → ℝ := fun t => Real.log (mvGaussianPDFReal (normS_56a F Δ n (0 + t • EuclideanSpace.single a 1) e) y)
  have e1 : (fun t : ℝ => Real.log (mvGaussianPDFReal (normS_56a F Δ' n (0 + t • EuclideanSpace.single a 1) e) y)) =
      fun t => g (Δ' n a / Δ n a * t) := by
    funext t
    simp only [g, normS_56a]
    congr 4
    congr 1
    funext b
    by_cases hb : b = a
    · subst hb
      have := hΔ b
      simp; field_simp
    · simp [hb]
  rw [e1, deriv_comp_mul_left]
  simp

/-- **The equivalence of the expansions in the two normings** (`lem:pc-norm`, last claim). -/
theorem expand_norm_iff_56a (F : ∀ n, P3Vec q → P3Vec r → Matrix (Fin (m n)) (Fin (m n)) ℝ) {Δ Δs : ℕ → Fin q → ℝ}
    (hΔ : ∀ n a, 0 < Δ n a) (hr : ∀ a, Tendsto (fun n => Δs n a / Δ n a) atTop (𝓝 1))
    {Γ : Matrix (Fin q) (Fin q) ℝ} (hΓ : Γ.PosDef) {Gs : ℕ → Matrix (Fin q) (Fin q) ℝ} (hG : Tendsto Gs atTop (𝓝 Γ))
    {e : P3Vec r} (hZ : BddP (fun n => tLaw_56a (normS_56a F Δ) n 0 e) (fun n y => ‖tScore_56a (normS_56a F Δ) n 0 e y‖))
    (ϑ0 : P3Vec q) (ϑh : ∀ n, EuclideanSpace ℝ (Fin (m n)) → P3Vec q) :
    ConvP (fun n => tLaw_56a (normS_56a F Δs) n 0 e)
        (fun n y => ‖normT_56a Δs ϑ0 ϑh n y - P3act (Gs n)⁻¹ (tScore_56a (normS_56a F Δs) n 0 e y)‖) ↔
      ConvP (fun n => tLaw_56a (normS_56a F Δ) n 0 e)
        (fun n y => ‖normT_56a Δ ϑ0 ϑh n y - P3act Γ⁻¹ (tScore_56a (normS_56a F Δ) n 0 e y)‖) := by
  have hl : (fun n => tLaw_56a (normS_56a F Δs) n 0 e) = fun n => tLaw_56a (normS_56a F Δ) n 0 e :=
    funext fun n => normS_law_56a F _ _ n e
  rw [hl]
  set P := fun n => tLaw_56a (normS_56a F Δ) n 0 e
  set Z := fun n y => tScore_56a (normS_56a F Δ) n 0 e y
  set ρ : ℕ → Fin q → ℝ := fun n a => Δs n a / Δ n a
  have hc : Continuous (fun M : Matrix (Fin q) (Fin q) ℝ => P3act M) :=
    LinearMap.continuous_of_finiteDimensional (Matrix.toEuclideanCLM (n := Fin q) (𝕜 := ℝ)).toAlgEquiv.toLinearMap
  have hmul : ∀ (M M' : Matrix (Fin q) (Fin q) ℝ) v, P3act (M * M') v = P3act M (P3act M' v) := fun M M' v => by
    show Matrix.toEuclideanCLM (𝕜 := ℝ) (M * M') v = _
    rw [map_mul]; rfl
  have hρ1 : Tendsto (fun n => Matrix.diagonal (ρ n)) atTop (𝓝 (1 : Matrix (Fin q) (Fin q) ℝ)) := by
    rw [← Matrix.diagonal_one]
    exact (continuous_id.matrix_diagonal.tendsto _).comp (tendsto_pi_nhds.2 hr)
  have hρ2 : Tendsto (fun n => Matrix.diagonal (fun a => (ρ n a)⁻¹)) atTop (𝓝 (1 : Matrix (Fin q) (Fin q) ℝ)) := by
    rw [← Matrix.diagonal_one]
    refine (continuous_id.matrix_diagonal.tendsto _).comp (tendsto_pi_nhds.2 fun a => ?_)
    have := (hr a).inv₀ one_ne_zero
    rwa [inv_one] at this
  have hGi : Tendsto (fun n => (Gs n)⁻¹) atTop (𝓝 Γ⁻¹) := LK.tendsto_inv_of_tendsto hG hΓ.det_pos.ne'
  set Mn : ℕ → Matrix (Fin q) (Fin q) ℝ := fun n =>
    Matrix.diagonal (fun a => (ρ n a)⁻¹) * Γ⁻¹ - (Gs n)⁻¹ * Matrix.diagonal (ρ n)
  have hM : Tendsto (fun n => ‖P3act (Mn n)‖) atTop (𝓝 0) := by
    have h1 : Tendsto Mn atTop (𝓝 0) := by
      have := (hρ2.mul_const Γ⁻¹).sub (hGi.mul hρ1)
      simpa using this
    have h2 := ((hc.tendsto _).comp h1).norm
    have h3 : P3act (0 : Matrix (Fin q) (Fin q) ℝ) = 0 := map_zero (Matrix.toEuclideanCLM (n := Fin q) (𝕜 := ℝ))
    rw [h3, norm_zero] at h2
    exact h2
  have hD1 : Tendsto (fun n => ‖P3act (Matrix.diagonal (ρ n))‖) atTop (𝓝 ‖P3act (1 : Matrix (Fin q) (Fin q) ℝ)‖) :=
    ((hc.tendsto _).comp hρ1).norm
  have hD2 : Tendsto (fun n => ‖P3act (Matrix.diagonal (fun a => (ρ n a)⁻¹))‖) atTop
      (𝓝 ‖P3act (1 : Matrix (Fin q) (Fin q) ℝ)‖) := ((hc.tendsto _).comp hρ2).norm
  set B := ‖P3act (1 : Matrix (Fin q) (Fin q) ℝ)‖ + 1
  have hMZ : ConvP P (fun n y => ‖P3act (Mn n)‖ * ‖Z n y‖) := (ConvP.of_tendsto (P := P) hM).mul_bddP hZ
  -- the two identities, for large `n` (`Δ*_{aa} ≠ 0`)
  have hne : ∀ᶠ n in atTop, ∀ a, ρ n a ≠ 0 :=
    eventually_all.2 fun a => ((hr a).eventually (lt_mem_nhds one_pos)).mono fun n hn => hn.ne'
  have hdiag : ∀ (v : Fin q → ℝ) (w : P3Vec q) a, P3act (Matrix.diagonal v) w a = v a * w a := fun v w a => by
    rw [P3act_apply]; simp [Matrix.diagonal_apply]
  have hZs : ∀ n y, tScore_56a (normS_56a F Δs) n 0 e y = P3act (Matrix.diagonal (ρ n)) (Z n y) := fun n y => by
    ext a; rw [hdiag]; exact normS_score_56a F (fun a => (hΔ n a).ne') e y a
  have hTs : ∀ n, (∀ a, ρ n a ≠ 0) → ∀ y, normT_56a Δs ϑ0 ϑh n y =
      P3act (Matrix.diagonal (fun a => (ρ n a)⁻¹)) (normT_56a Δ ϑ0 ϑh n y) := fun n hn y => by
    ext a; rw [hdiag]
    show _ / Δs n a = (Δs n a / Δ n a)⁻¹ * (_ / Δ n a)
    have h1 := (hΔ n a).ne'
    have h2 : Δs n a ≠ 0 := fun h => hn a (by simp [ρ, h])
    field_simp
  have hid : ∀ n, (∀ a, ρ n a ≠ 0) → ∀ y,
      normT_56a Δs ϑ0 ϑh n y - P3act (Gs n)⁻¹ (tScore_56a (normS_56a F Δs) n 0 e y) =
        P3act (Matrix.diagonal (fun a => (ρ n a)⁻¹)) (normT_56a Δ ϑ0 ϑh n y - P3act Γ⁻¹ (Z n y)) +
          P3act (Mn n) (Z n y) := fun n hn y => by
    have h1 : P3act (Mn n) (Z n y) = P3act (Matrix.diagonal (fun a => (ρ n a)⁻¹) * Γ⁻¹) (Z n y) -
        P3act ((Gs n)⁻¹ * Matrix.diagonal (ρ n)) (Z n y) := by
      show Matrix.toEuclideanCLM (𝕜 := ℝ) (_ - _) _ = _
      rw [map_sub]; rfl
    rw [h1, hmul, hmul, map_sub, hTs n hn, hZs]
    abel
  constructor
  · intro h
    have h2 := (h.add hMZ).const_mul B
    refine h2.of_abs_le_ae ?_
    filter_upwards [hne, hD1.eventually (gt_mem_nhds (lt_add_one _))] with n hn hB
    refine ae_of_all _ fun y => ?_
    rw [abs_norm]
    refine le_trans ?_ (le_abs_self _)
    have h3 := hid n hn y
    have h4 : normT_56a Δ ϑ0 ϑh n y - P3act Γ⁻¹ (Z n y) = P3act (Matrix.diagonal (ρ n))
        (normT_56a Δs ϑ0 ϑh n y - P3act (Gs n)⁻¹ (tScore_56a (normS_56a F Δs) n 0 e y) - P3act (Mn n) (Z n y)) := by
      rw [h3, add_sub_cancel_right, ← hmul, Matrix.diagonal_mul_diagonal]
      have : (fun a => ρ n a * (ρ n a)⁻¹) = fun _ => (1 : ℝ) := funext fun a => mul_inv_cancel₀ (hn a)
      rw [this, Matrix.diagonal_one]
      show _ = Matrix.toEuclideanCLM (𝕜 := ℝ) 1 _
      rw [map_one]; rfl
    rw [h4]
    refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul hB.le ?_ (norm_nonneg _) (by positivity))
    exact (norm_sub_le _ _).trans (add_le_add le_rfl (ContinuousLinearMap.le_opNorm _ _))
  · intro h
    have h2 := (h.const_mul B).add hMZ
    refine h2.of_abs_le_ae ?_
    filter_upwards [hne, hD2.eventually (gt_mem_nhds (lt_add_one _))] with n hn hB
    refine ae_of_all _ fun y => ?_
    rw [abs_norm, hid n hn y]
    refine le_trans ?_ (le_abs_self _)
    refine (norm_add_le _ _).trans (add_le_add ?_ (ContinuousLinearMap.le_opNorm _ _))
    exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hB.le (norm_nonneg _))

/-- The score `Z_h(e)` of the true covariances is `O_P(1)` under `P_{ϑ₀,e}`, `e ∈ H`. -/
theorem P3CovData.LocEq_56a.bddP_score {D : P3CovData q r} {A : P3Atoms q r D.N} {H : Set (P3Vec r)}
    {Γ : Matrix (Fin q) (Fin q) ℝ} {S : ∀ n, P3Vec q → P3Vec r → Matrix (Fin (D.N n)) (Fin (D.N n)) ℝ}
    (h : P3CovData.LocEq_56a D H S) (hF : D.NuisFacts_56a A H Γ) {η : P3Vec r} (hη : η ∈ H) :
    BddP (fun n => tLaw_56a S n 0 η) (fun n y => ‖tScore_56a S n 0 η y‖) := by
  have h0 := bddP_norm_of_tendstoInDistribution (hF.clt η hη)
  have h1 : BddP (Ω := fun _ => D.Ω) (fun _ => (D.toModel A).QM η)
      (fun n ω => ‖(WithLp.toLp 2 (D.covData.score n η (WithLp.toLp 2 (ω n))) : P3Vec q)‖) := by
    refine cast (congrArg _ ?_) h0
    funext n ω
    congr 1
    exact D.score_zero A n η ω
  have h2 := (D.bddP_stage_56a A (η := η)
    (fun n y => ‖(WithLp.toLp 2 (D.covData.score n η y) : P3Vec q)‖)).1 h1
  intro ε hε
  obtain ⟨K, hK⟩ := h2 ε hε
  refine ⟨K, ?_⟩
  filter_upwards [hK, h.law 0 hη, h.score hη] with n h1 h3 h4
  rw [h3] at h1
  rw [← h4]
  exact h1

end MLEJets.Bridge
