import MLEJets.Bridge.NuggetSymb_56d
import MLEJets.Bridge.NuggetInfoAbs_56d
import MLEJets.Bridge.P2NaturalNorm
import MLEJets.NlBetaInfo

/-!
# `thm:nugget`: `Δ_h(I_h − Ĩ^ε_h)Δ_h → 0`

Paper: `supp/part2.tex` l.12. `I_h` is the Fisher information of the noisy grid data about `(ϑ, σ_ε²)` (`rawInfo`), `Ĩ^ε_h` the
Whittle information with the folded density `g_h = f_h + σ_ε²(h/2π)^d` (`whitN_56d`).
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.Bridge

open Real MeasureTheory Filter Topology Matrix Set GaussianLean GaussianLean.Skeleton Metric
open GaussianLean.TaperGrid GaussianLean.Poisson GaussianLean.Christoffel

variable {q r d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **(B2) at the truth**: `log f₀` and the scores are differentiable in `ω`, `|∇log f₀| ≤ C(1+|ω|)^{-1}`,
`|∇s_a| ≤ Cw_{γ_a}(1+|ω|)^{-1}` (equivalent, given (B1), to the bounds on `∇f₀`, `∇∂_af₀`). -/
structure GradB2_56d (ℓ0 : E → ℝ) (sc : Fin q → E → ℝ) (γ : Fin q → ℝ) : Prop where
  dℓ : Differentiable ℝ ℓ0
  ds : ∀ a, Differentiable ℝ (sc a)
  grad : ∃ Cg : ℝ, (∀ ω, ‖fderiv ℝ ℓ0 ω‖ ≤ Cg * (1 + ‖ω‖)⁻¹) ∧
    ∀ a ω, ‖fderiv ℝ (sc a) ω‖ ≤ Cg * (1 + ‖ω‖) ^ (-γ a) * (1 + ‖ω‖)⁻¹

/-- The score symbols with noise: `s_a = (∂_af)_h/g_h` (jet), `s_ε = (h/2π)^d/g_h` (last coordinate). -/
def symN_56d (f : (Fin d → ℝ) → ℝ) (g : Fin q → (Fin d → ℝ) → ℝ) (σ h : ℝ) (a : Fin (q + 1)) (ω : Fin d → ℝ) : ℝ :=
  Fin.lastCases (motive := fun _ => ℝ) (kap_56d d h / gh_56d f σ h ω) (fun j => foldSum h (g j) ω / gh_56d f σ h ω) a

@[simp] lemma symN_last_56d (f : (Fin d → ℝ) → ℝ) (g : Fin q → (Fin d → ℝ) → ℝ) (σ h : ℝ) (ω : Fin d → ℝ) :
    symN_56d f g σ h (Fin.last q) ω = kap_56d d h / gh_56d f σ h ω := by simp [symN_56d]

@[simp] lemma symN_jet_56d (f : (Fin d → ℝ) → ℝ) (g : Fin q → (Fin d → ℝ) → ℝ) (σ h : ℝ) (j : Fin q) (ω : Fin d → ℝ) :
    symN_56d f g σ h (Fin.castSucc j) ω = foldSum h (g j) ω / gh_56d f σ h ω := by simp [symN_56d]

/-- The envelopes `m_aφ_h` (jet) and `1` (noise variance). -/
def envN_56d (γ : Fin q → ℝ) (s N h : ℝ) (a : Fin (q + 1)) (ω : Fin d → ℝ) : ℝ :=
  Fin.lastCases (motive := fun _ => ℝ) 1 (fun j => mEnv h (γ j) ω * phi_56d s N h ω) a

@[simp] lemma envN_last_56d (γ : Fin q → ℝ) (s N h : ℝ) (ω : Fin d → ℝ) : envN_56d γ s N h (Fin.last q) ω = 1 := by simp [envN_56d]
@[simp] lemma envN_jet_56d (γ : Fin q → ℝ) (s N h : ℝ) (j : Fin q) (ω : Fin d → ℝ) :
    envN_56d γ s N h (Fin.castSucc j) ω = mEnv h (γ j) ω * phi_56d s N h ω := by simp [envN_56d]

/-- **The Whittle information with noise**, `Ĩ^ε_h = |D|/(2(2π)^d)∫_{C_h}ssᵀ`. -/
def whitN_56d (Dd : Set E) (f : (Fin d → ℝ) → ℝ) (g : Fin q → (Fin d → ℝ) → ℝ) (σ h : ℝ) :
    Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ :=
  Matrix.of fun a b => (volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
    ∫ ω in gridCube (d := d) h 0, symN_56d f g σ h a ω * symN_56d f g σ h b ω

/-- `Δ_h = diag(Ĩ^ε_h)^{-1/2}`. -/
def delN_56d (Dd : Set E) (f : (Fin d → ℝ) → ℝ) (g : Fin q → (Fin d → ℝ) → ℝ) (σ h : ℝ) (a : Fin (q + 1)) : ℝ :=
  (whitN_56d Dd f g σ h a a) ^ (-(1 : ℝ) / 2)

/-- The part `C_h ∖ C_h^{1/2}` has volume at least `(π/h)^d`. -/
lemma vol_outer_56d (hd : 1 ≤ d) {h : ℝ} (hh : 0 < h) :
    (π / h) ^ d ≤ volume.real (gridCube (d := d) h 0 \ gridCube h (1 / 2)) := by
  have hsub := gridCube_subset (d := d) hh (by norm_num : (0:ℝ) ≤ 1 / 2) (by norm_num)
  have hr0 : 0 ≤ (1 - 0) * π / h := by positivity
  have hr12 : 0 ≤ (1 - 1 / 2) * π / h := by positivity
  rw [measureReal_sdiff hsub (gridCube_measurable h _) (volume_gridCube_ne_top h 0), measureReal_def,
    measureReal_def, volume_gridCube hr0, volume_gridCube hr12]
  have e1 : 2 * ((1 - 0) * π / h) = 2 * (π / h) := by ring
  have e2 : 2 * ((1 - 1 / 2) * π / h) = π / h := by ring
  rw [e1, e2, mul_pow]
  have : (2:ℝ) ≤ 2 ^ d := by
    calc (2:ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ d := pow_le_pow_right₀ (by norm_num) hd
  have : 0 ≤ (π / h) ^ d := by positivity
  nlinarith

namespace P1ScoreFamily

variable (P : P1ScoreFamily q (P2Vec r) d)

/-- The derivatives of `f₀` and `s_af₀` in the coordinates of `ℝ^d` with the sup norm. -/
lemma gradR_56d (hB : GradB2_56d (P.ℓ P.θ0 P.η0) P.sc P.γ) : ∃ A ≥ (0 : ℝ),
    (∃ f' : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ, (∀ η, HasFDerivAt P.f0R (f' η) η) ∧ ∀ η, ‖f' η‖ ≤ A * wEnv 1 η * P.f0R η) ∧
    ∀ a, (∀ η, |P.g0R a η| ≤ A * wEnv (P.γ a) η * P.f0R η) ∧
      ∃ g' : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ, (∀ η, HasFDerivAt (P.g0R a) (g' η) η) ∧
        ∀ η, ‖g' η‖ ≤ A * wEnv (P.γ a) η * wEnv 1 η * P.f0R η := by
  obtain ⟨Cg, h1, h2⟩ := hB.grad
  have hCg : 0 ≤ Cg := by have := (norm_nonneg _).trans (h1 0); simpa using this
  have hCl := P.Cℓ_nonneg
  let T : (Fin d → ℝ) →L[ℝ] E := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm.toContinuousLinearMap
  have hT : ‖T‖ ≤ √d := ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x => norm_toLp_le_sqrt x
  have hTd : ∀ η, HasFDerivAt (fun v : Fin d → ℝ => (WithLp.toLp 2 v : E)) T η := fun η => T.hasFDerivAt
  have hle : ∀ η : Fin d → ℝ, ‖η‖ ≤ ‖(WithLp.toLp 2 η : E)‖ := fun η => by
    simpa using MLEJets.PcLower.norm_ofLp_le (WithLp.toLp 2 η : E)
  have hw : ∀ γ : ℝ, 0 ≤ γ → ∀ η : Fin d → ℝ, (1 + ‖(WithLp.toLp 2 η : E)‖) ^ (-γ) ≤ wEnv γ η := fun γ hγ η =>
    rpow_le_rpow_of_nonpos (by positivity) (by linarith [hle η]) (by linarith)
  have hwN : ∀ γ : ℝ, 0 ≤ γ → ∀ η : Fin d → ℝ, wN γ ‖(WithLp.toLp 2 η : E)‖ ≤ wEnv γ η := fun γ hγ η => by
    have h := hw γ hγ η
    unfold wN; rw [abs_of_nonneg (norm_nonneg _)]; exact h
  have hw1 : ∀ η : Fin d → ℝ, (1 + ‖(WithLp.toLp 2 η : E)‖)⁻¹ ≤ wEnv 1 η := fun η => by
    have := hw 1 zero_le_one η; rwa [rpow_neg_one] at this
  have hw10 : ∀ η : Fin d → ℝ, 0 ≤ wEnv 1 η := wEnv_nonneg 1
  have hf0 : ∀ η, 0 < P.f0R η := fun η => Real.exp_pos _
  set A := (1 + P.Cℓ) * Cg * √d + Cg * √d + P.Cℓ
  have hs0 := Real.sqrt_nonneg (d : ℝ)
  have hA1 : Cg * √d ≤ A := by simp only [A]; nlinarith [mul_nonneg (mul_nonneg hCl hCg) hs0, mul_nonneg hCg hs0]
  have hA2 : P.Cℓ ≤ A := by simp only [A]; nlinarith [mul_nonneg (mul_nonneg hCl hCg) hs0, mul_nonneg hCg hs0]
  have hA3 : (1 + P.Cℓ) * Cg * √d ≤ A := by simp only [A]; nlinarith [mul_nonneg hCg hs0]
  have hA : 0 ≤ A := hCl.trans hA2
  have hder : ∀ η, HasFDerivAt P.f0R (P.f0R η • (fderiv ℝ (P.ℓ P.θ0 P.η0) (WithLp.toLp 2 η)).comp T) η := fun η =>
    ((hB.dℓ _).hasFDerivAt.comp η (hTd η)).exp
  have hn1 : ∀ η, ‖(fderiv ℝ (P.ℓ P.θ0 P.η0) (WithLp.toLp 2 η : E)).comp T‖ ≤ Cg * √d * wEnv 1 η := fun η =>
    calc _ ≤ ‖fderiv ℝ (P.ℓ P.θ0 P.η0) (WithLp.toLp 2 η : E)‖ * ‖T‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (Cg * wEnv 1 η) * √d := mul_le_mul ((h1 _).trans (mul_le_mul_of_nonneg_left (hw1 η) hCg)) hT (norm_nonneg _)
          (mul_nonneg hCg (hw10 η))
      _ = _ := by ring
  refine ⟨A, hA, ⟨_, hder, fun η => ?_⟩, fun a => ⟨fun η => ?_, _, fun η =>
    ((hB.ds a _).hasFDerivAt.comp η (hTd η)).mul (hder η), fun η => ?_⟩⟩
  · rw [norm_smul, Real.norm_of_nonneg (hf0 η).le, mul_comm]
    exact mul_le_mul_of_nonneg_right ((hn1 η).trans (mul_le_mul_of_nonneg_right hA1 (hw10 η))) (hf0 η).le
  · show |P.sc a (WithLp.toLp 2 η) * P.f0R η| ≤ _
    rw [abs_mul, abs_of_pos (hf0 η)]
    refine mul_le_mul_of_nonneg_right ((P.sc_abs_le a _).trans ?_) (hf0 η).le
    exact mul_le_mul hA2 (hwN _ (P.γ_nonneg a) η) (by unfold wN; positivity) hA
  · have hwγ := wEnv_nonneg (P.γ a) η
    have hs : |P.sc a (WithLp.toLp 2 η)| ≤ P.Cℓ * wEnv (P.γ a) η :=
      (P.sc_abs_le a _).trans (mul_le_mul_of_nonneg_left (hwN _ (P.γ_nonneg a) η) hCl)
    have h3 : ‖(fderiv ℝ (P.sc a) (WithLp.toLp 2 η : E)).comp T‖ ≤ Cg * √d * wEnv (P.γ a) η * wEnv 1 η :=
      calc _ ≤ ‖fderiv ℝ (P.sc a) (WithLp.toLp 2 η : E)‖ * ‖T‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ (Cg * wEnv (P.γ a) η * wEnv 1 η) * √d := mul_le_mul ((h2 a _).trans
              (mul_le_mul (mul_le_mul_of_nonneg_left (hw _ (P.γ_nonneg a) η) hCg) (hw1 η) (by positivity) (by positivity)))
              hT (norm_nonneg _) (by have := hw10 η; positivity)
        _ = _ := by ring
    refine (norm_add_le _ _).trans ?_
    have e1 : ‖(P.sc a (WithLp.toLp 2 η)) • (P.f0R η • (fderiv ℝ (P.ℓ P.θ0 P.η0) (WithLp.toLp 2 η : E)).comp T)‖ ≤
        P.Cℓ * wEnv (P.γ a) η * (P.f0R η * (Cg * √d * wEnv 1 η)) := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg (hf0 η).le]
      exact mul_le_mul hs (mul_le_mul_of_nonneg_left (hn1 η) (hf0 η).le) (mul_nonneg (hf0 η).le (norm_nonneg _)) (by positivity)
    have e2 : ‖P.f0R η • (fderiv ℝ (P.sc a) (WithLp.toLp 2 η : E)).comp T‖ ≤
        P.f0R η * (Cg * √d * wEnv (P.γ a) η * wEnv 1 η) := by
      rw [norm_smul, Real.norm_of_nonneg (hf0 η).le]; exact mul_le_mul_of_nonneg_left h3 (hf0 η).le
    refine (add_le_add e1 e2).trans ?_
    have h4 : 0 ≤ wEnv (P.γ a) η * wEnv 1 η * P.f0R η := by have := hw10 η; have := hf0 η; positivity
    calc _ = (1 + P.Cℓ) * Cg * √d * (wEnv (P.γ a) η * wEnv 1 η * P.f0R η) := by ring
      _ ≤ A * (wEnv (P.γ a) η * wEnv 1 η * P.f0R η) := mul_le_mul_of_nonneg_right hA3 h4
      _ = _ := by ring

lemma g0R_even_56d (a : Fin q) (η : Fin d → ℝ) : P.g0R a (-η) = P.g0R a η := by
  have e : (WithLp.toLp 2 (-η) : E) = -WithLp.toLp 2 η := rfl
  simp only [g0R, f0R, e, P.sc_even, P.even]

lemma f0R_even_56d (η : Fin d → ℝ) : P.f0R (-η) = P.f0R η := by
  have e : (WithLp.toLp 2 (-η) : E) = -WithLp.toLp 2 η := rfl
  simp only [f0R, e, P.even]

lemma f0R_meas_56d : Measurable P.f0R :=
  Real.measurable_exp.comp ((P.meas _ _).comp (PiLp.continuous_toLp 2 _).measurable)

lemma g0R_meas_56d (a : Fin q) : Measurable (P.g0R a) :=
  ((P.sc_meas a).comp (PiLp.continuous_toLp 2 _).measurable).mul P.f0R_meas_56d

/-- **The noisy information on a grid in folded form**: `I_h = ½tr(Σ[g_h]⁻¹Σ[s_ag_h]Σ[g_h]⁻¹Σ[s_bg_h])`. -/
theorem rawInfo_fold_56d {σ h : ℝ} (hσ : 0 < σ) (hh : 0 < h) (hh1 : h ≤ 1) (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → E) (n : ℕ)
    {m : Fin (K n) → Fin d → ℤ} (hm : Function.Injective m) (hx : x n = fun j => h • zE (m j)) :
    P.rawInfo K x σ n = trI_56d (fun j => h • zE (m j)) h (fun ω => foldE h P.f0R ω + σ * kap_56d d |h|)
      (symN_56d P.f0R P.g0R σ h) := by
  have hF := P.foldDens_f0R hh hh1
  have hk := kap_pos_56d (d := d) hh
  have hf0 : ∀ v, 0 < foldSum h P.f0R v := fun v =>
    foldSum_pos P.c0sup_pos P.f0R_lo_sup P.f0R_hi_sup P.s_gt hh v
  have hG0 : ∀ v, 0 < gh_56d P.f0R σ h v := fun v => by have := hf0 v; unfold gh_56d; positivity
  have hfin : volume (Ch h : Set E) ≠ ⊤ := by
    intro h0
    have := vol_ccell_56d (d := d) hh
    rw [measureReal_def, h0] at this
    simp only [ENNReal.toReal_top] at this
    have : 0 < (2 * π / h) ^ d := by positivity
    linarith
  have hS : P.S0 K x σ n = specCov volume (fun j => h • zE (m j))
      ((Ch h : Set E).indicator fun ω => foldE h P.f0R ω + σ * kap_56d d |h|) := by
    have e1 : specCov volume (x n) (fun ω => Real.exp (P.ℓ P.θ0 P.η0 ω)) =
        specCov volume (fun j => h • zE (m j)) ((Ch h : Set E).indicator (foldE h P.f0R)) := by
      rw [hx, ← specCov_grid_fold hh m hF]; rfl
    have e2 : ((Ch h : Set E).indicator fun ω => foldE h P.f0R ω + σ * kap_56d d |h|) =
        fun ω => (Ch h : Set E).indicator (foldE h P.f0R) ω + σ * (Ch h : Set E).indicator (fun _ => kap_56d d h) ω := by
      funext ω
      by_cases hω : ω ∈ (Ch h : Set E)
      · simp only [indicator_of_mem hω, abs_of_pos hh]
      · simp only [indicator_of_notMem hω, mul_zero, add_zero]
    rw [S0, e1, e2, MLEJets.NlBeta.specCov_add _ (hF.integrableOn_foldE.integrable_indicator (measurableSet_Ch h))
      (((integrableOn_const hfin).integrable_indicator (measurableSet_Ch h)).const_mul σ), specCov_const_mul,
      specCov_white_56d hh hm]
  have hD : ∀ a, P.rawDS K x n a = specCov volume (fun j => h • zE (m j)) ((Ch h : Set E).indicator fun ω =>
      symN_56d P.f0R P.g0R σ h a (WithLp.ofLp ω) * (foldE h P.f0R ω + σ * kap_56d d |h|)) := fun a => by
    have eG : ∀ ω : E, foldE h P.f0R ω + σ * kap_56d d |h| = gh_56d P.f0R σ h (WithLp.ofLp ω) := fun ω => by
      rw [abs_of_pos hh]; rfl
    simp only [eG]
    refine Fin.lastCases ?_ (fun j => ?_) a
    · have e1 : (fun ω : E => symN_56d P.f0R P.g0R σ h (Fin.last q) (WithLp.ofLp ω) * gh_56d P.f0R σ h (WithLp.ofLp ω)) =
          fun _ => kap_56d d h := funext fun ω => by rw [symN_last_56d, div_mul_cancel₀ _ (hG0 _).ne']
      rw [e1, specCov_white_56d hh hm]
      have e2 : P.rawDF (Fin.last q) = fun _ => 0 := by unfold rawDF; rw [dif_pos rfl]; rfl
      simp only [rawDS, e2, if_true, one_smul]
      have e3 : specCov volume (x n) (fun _ : E => (0 : ℝ)) = 0 := by ext i j; simp [specCov]
      rw [e3, zero_add]
    · have e1 : (fun ω : E => symN_56d P.f0R P.g0R σ h (Fin.castSucc j) (WithLp.ofLp ω) * gh_56d P.f0R σ h (WithLp.ofLp ω)) =
          foldE h (P.g0R j) := funext fun ω => by rw [symN_jet_56d, div_mul_cancel₀ _ (hG0 _).ne']; rfl
      have hne : Fin.castSucc j ≠ Fin.last q := (Fin.castSucc_lt_last j).ne
      have e2 : P.rawDF (Fin.castSucc j) = fun ω : E => (fun v => (P.sc j (WithLp.toLp 2 v) + P.Cℓ) * P.f0R v) (WithLp.ofLp ω) -
          (fun v => P.Cℓ * P.f0R v) (WithLp.ofLp ω) := by
        unfold rawDF; rw [dif_neg hne]; funext ω
        simp only [f0R, WithLp.toLp_ofLp, Fin.castPred_castSucc, sc]; ring
      have e3 : (fun v => (fun v => (P.sc j (WithLp.toLp 2 v) + P.Cℓ) * P.f0R v) v - (fun v => P.Cℓ * P.f0R v) v) = P.g0R j := by
        funext v; simp only [g0R]; ring
      rw [e1, rawDS, if_neg hne, zero_smul, add_zero, e2, hx,
        specCov_grid_fold_sub hh m (P.foldDens_shift hF j) (P.foldDens_const hF), e3]
  ext a b
  simp only [rawInfo, trI_56d, of_apply, hS, hD]

set_option maxHeartbeats 2000000 in
/-- **`thm:nugget`, information.** Assumptions A–B at the truth (`P`, `GradB2_56d`), `γ_a ≤ d/2`, the grid `G_h = hℤ^d ∩ D`
(`D` bounded, `|∂D| = 0`), `N_h ≍ h^{-d/(2β)}` and the first part of `ass:C` for `Ĩ^ε_h` with the envelopes `m_aφ_h`:
`Δ_h(I_h − Ĩ^ε_h)Δ_h → 0`, `Δ_h = diag(Ĩ^ε_h)^{-1/2} → 0`, `Δ_{h,εε}² ≤ Ch^d`. -/
theorem nugget_info_56d (hB : GradB2_56d (P.ℓ P.θ0 P.η0) P.sc P.γ) (hd : 1 ≤ d) (hγd : ∀ j, 2 * P.γ j ≤ d) {σ : ℝ} (hσ : 0 < σ)
    {h N : ℕ → ℝ} (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1) (htend : Tendsto h atTop (𝓝 0)) {c₁ c₂ : ℝ}
    (hN : NoiseFreq_56d d P.s h N c₁ c₂) (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → E) (m : ∀ n, Fin (K n) → Fin d → ℤ)
    (hm : ∀ n, Function.Injective (m n)) (hx : ∀ n, x n = fun j => h n • zE (m n j))
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    (hC1 : ∃ C : ℝ, ∀ n (j : Fin q), ∫ ω in gridCube (d := d) (h n) 0, (mEnv (h n) (P.γ j) ω * phi_56d P.s (N n) (h n) ω) ^ 2 ≤
      C * whitN_56d Dd P.f0R P.g0R σ (h n) (Fin.castSucc j) (Fin.castSucc j)) :
    (∀ n a, 0 < whitN_56d Dd P.f0R P.g0R σ (h n) a a) ∧ (∀ a, Tendsto (fun n => delN_56d Dd P.f0R P.g0R σ (h n) a) atTop (𝓝 0)) ∧
    (∃ C : ℝ, ∀ n, delN_56d Dd P.f0R P.g0R σ (h n) (Fin.last q) ^ 2 ≤ C * h n ^ d) ∧
    Tendsto (fun n => P3norm (delN_56d Dd P.f0R P.g0R σ (h n)) (P.rawInfo K x σ n - whitN_56d Dd P.f0R P.g0R σ (h n)))
      atTop (𝓝 0) := by
  classical
  obtain ⟨A, hA, ⟨f', hf, hf'⟩, hg⟩ := P.gradR_56d hB
  choose hgb g' hg' hg'b using hg
  have hc0 := P.c0sup_pos
  have hsg := P.s_gt
  have hs0 : 0 < P.s := lt_of_le_of_lt (Nat.cast_nonneg d) hsg
  set cD := (volume (closure Dd)).toReal / (2 * π) ^ d with hcD
  have hcD0 : 0 < cD := div_pos hDd0 (by positivity)
  set J := fun n => whitN_56d Dd P.f0R P.g0R σ (h n) with hJ
  set S : ℕ → Fin (q + 1) → (Fin d → ℝ) → ℝ := fun n => symN_56d P.f0R P.g0R σ (h n) with hS
  set Me : ℕ → Fin (q + 1) → (Fin d → ℝ) → ℝ := fun n => envN_56d P.γ P.s (N n) (h n) with hMe
  have hf0 : ∀ n v, 0 < foldSum (h n) P.f0R v := fun n v => foldSum_pos hc0 P.f0R_lo_sup P.f0R_hi_sup hsg (hh n) v
  have hk : ∀ n, 0 < kap_56d d (h n) := fun n => kap_pos_56d (hh n)
  have hG0 : ∀ n v, 0 < gh_56d P.f0R σ (h n) v := fun n v => by have := hf0 n v; have := hk n; unfold gh_56d; positivity
  -- bounds of the symbols
  have hsym : ∀ j, ∃ K ≥ (0 : ℝ), ∀ h N : ℝ, 0 < h → h ≤ 1 → 0 < N → c₁ ≤ N ^ P.s * h ^ d →
      (∀ ω, |foldSum h (P.g0R j) ω / gh_56d P.f0R σ h ω| ≤ K * (mEnv h (P.γ j) ω * phi_56d P.s N h ω)) ∧
      ∀ ω : Fin d → ℝ, ‖ω‖ ≤ π / h → ω ≠ 0 → ∃ D : (Fin d → ℝ) →L[ℝ] ℝ,
        HasFDerivAt (fun y => foldSum h (P.g0R j) y / gh_56d P.f0R σ h y) D ω ∧
          ‖D‖ ≤ K * (mEnv h (P.γ j) ω * phi_56d P.s N h ω) * mEnv h 1 ω := fun j =>
    symJ_bounds_56d hc0 P.f0R_lo_sup P.f0R_hi_sup hsg hσ hA hf hf' (P.γ_nonneg j) hA (fun η _ => hg' j η) (hgb j)
      (fun η _ => hg'b j η) hN.c₁_pos
  choose Kj hKj0 hKj using hsym
  set Kb := ∑ j, Kj j + σ⁻¹ * (1 + A)
  have hσi : 0 < σ⁻¹ := inv_pos.2 hσ
  have hsumK : 0 ≤ ∑ j, Kj j := Finset.sum_nonneg fun j _ => hKj0 j
  have hKb : 0 ≤ Kb := by positivity
  have hKjb : ∀ j, Kj j ≤ Kb := fun j =>
    (Finset.single_le_sum (fun j _ => hKj0 j) (Finset.mem_univ j)).trans (le_add_of_nonneg_right (by positivity))
  have hMe0 : ∀ n a ω, 0 ≤ Me n a ω := fun n a ω => by
    refine Fin.lastCases ?_ (fun j => ?_) a
    · simp [hMe]
    · simp only [hMe, envN_jet_56d]; exact mul_nonneg (mEnv_nonneg _ _ _) (phi_nonneg_56d (hN.pos n).le _)
  have hMe1 : ∀ n a ω, Me n a ω ≤ 1 := fun n a ω => by
    refine Fin.lastCases ?_ (fun j => ?_) a
    · simp [hMe]
    · simp only [hMe, envN_jet_56d]
      exact mul_le_one₀ (mEnv_le_one (P.γ_nonneg j) ω) (phi_nonneg_56d (hN.pos n).le _) (phi_le_one_56d _ _ _ _)
  have hMec : ∀ n a, Continuous (Me n a) := fun n a => by
    refine Fin.lastCases ?_ (fun j => ?_) a
    · simp only [hMe]
      have : envN_56d P.γ P.s (N n) (h n) (Fin.last q) = fun _ : Fin d → ℝ => (1 : ℝ) := funext fun ω => envN_last_56d _ _ _ _ _
      rw [this]; exact continuous_const
    · simp only [hMe]
      have : envN_56d P.γ P.s (N n) (h n) (Fin.castSucc j) = fun ω : Fin d → ℝ => mEnv (h n) (P.γ j) ω * phi_56d P.s (N n) (h n) ω :=
        funext fun ω => envN_jet_56d _ _ _ _ _ _
      rw [this]; exact (continuous_mEnv _ _).mul (phi_continuous_56d _ _ _)
  have hE := fun n ω => symE_bounds_56d (ω := ω) hc0 P.f0R_lo_sup P.f0R_hi_sup hsg hσ hA hf hf' (hh n)
  have hSb : ∀ n a ω, |S n a ω| ≤ Kb * Me n a ω := fun n a ω => by
    refine Fin.lastCases ?_ (fun j => ?_) a
    · simp only [hS, hMe, symN_last_56d, envN_last_56d, mul_one]
      rw [abs_of_pos (hE n ω).1]
      refine (hE n ω).2.1.trans ?_
      have : σ⁻¹ ≤ σ⁻¹ * (1 + A) := le_mul_of_one_le_right hσi.le (by linarith)
      linarith
    · simp only [hS, hMe, symN_jet_56d, envN_jet_56d]
      exact ((hKj j (h n) (N n) (hh n) (hh1 n) (hN.pos n) (hN.lo n)).1 ω).trans
        (mul_le_mul_of_nonneg_right (hKjb j) (mul_nonneg (mEnv_nonneg _ _ _) (phi_nonneg_56d (hN.pos n).le _)))
  have hSm : ∀ n a, Measurable (S n a) := fun n a => by
    have hmG : Measurable (gh_56d P.f0R σ (h n)) := (measurable_foldSum P.f0R_meas_56d _).add_const _
    refine Fin.lastCases ?_ (fun j => ?_) a
    · have : S n (Fin.last q) = fun ω => kap_56d d (h n) / gh_56d P.f0R σ (h n) ω := funext fun ω => symN_last_56d _ _ _ _ _
      rw [this]; exact measurable_const.div hmG
    · have : S n (Fin.castSucc j) = fun ω => foldSum (h n) (P.g0R j) ω / gh_56d P.f0R σ (h n) ω :=
        funext fun ω => symN_jet_56d _ _ _ _ _ _
      rw [this]; exact (measurable_foldSum (P.g0R_meas_56d j) _).div hmG
  have hSe : ∀ n a ω, S n a (-ω) = S n a ω := fun n a ω => by
    have e1 : gh_56d P.f0R σ (h n) (-ω) = gh_56d P.f0R σ (h n) ω := by
      unfold gh_56d; rw [foldSum_neg_of_even P.f0R_even_56d]
    refine Fin.lastCases ?_ (fun j => ?_) a
    · simp only [hS, symN_last_56d, e1]
    · simp only [hS, symN_jet_56d, e1, foldSum_neg_of_even (P.g0R_even_56d j)]
  have hSd : ∀ n a, ∀ y ∈ {ω : E | ω ∈ Ch (h n) ∧ 1 ≤ ‖ω‖}, ∃ D : E →L[ℝ] ℝ,
      HasFDerivAt (fun ω : E => S n a (WithLp.ofLp ω)) D y ∧
        ‖D‖ ≤ Kb * Me n a (WithLp.ofLp y) * mEnv (h n) 1 (WithLp.ofLp y) := fun n a y hy => by
    have hyn := norm_ofLp_le_of_mem_Ch hy.1 (hh n)
    have hy0 : WithLp.ofLp y ≠ 0 := by
      intro h0
      have : y = 0 := by simpa using congrArg (WithLp.toLp 2) h0
      have h2 := hy.2; rw [this, norm_zero] at h2; linarith
    have hm1 := mEnv_nonneg (d := d) (h n) 1 (WithLp.ofLp y)
    refine Fin.lastCases ?_ (fun j => ?_) a
    · obtain ⟨-, -, -, D, hD, hDb⟩ := hE n (WithLp.ofLp y)
      refine ⟨D.comp ofLpCLM, ?_, (ContinuousLinearMap.opNorm_comp_le _ _).trans
        ((mul_le_of_le_one_right (norm_nonneg _) norm_ofLpCLM_le).trans (hDb.trans ?_))⟩
      · simp only [hS, symN_last_56d]; exact hD.comp y ofLpCLM.hasFDerivAt
      · simp only [hMe, envN_last_56d, mul_one]
        refine mul_le_mul_of_nonneg_right ?_ hm1
        have : σ⁻¹ * A ≤ σ⁻¹ * (1 + A) := mul_le_mul_of_nonneg_left (by linarith) hσi.le
        linarith
    · obtain ⟨D, hD, hDb⟩ := (hKj j (h n) (N n) (hh n) (hh1 n) (hN.pos n) (hN.lo n)).2 _ hyn hy0
      refine ⟨D.comp ofLpCLM, ?_, (ContinuousLinearMap.opNorm_comp_le _ _).trans
        ((mul_le_of_le_one_right (norm_nonneg _) norm_ofLpCLM_le).trans (hDb.trans ?_))⟩
      · simp only [hS, symN_jet_56d]; exact hD.comp y ofLpCLM.hasFDerivAt
      · simp only [hMe, envN_jet_56d]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hKjb j)
          (mul_nonneg (mEnv_nonneg _ _ _) (phi_nonneg_56d (hN.pos n).le _))) hm1
  -- positivity of the diagonal
  obtain ⟨C1, hC1⟩ := hC1
  have hJpos : ∀ n j, 0 < J n (Fin.castSucc j) (Fin.castSucc j) := fun n j => by
    obtain ⟨cL, hcL, hL⟩ := int_env_pow_56d hN hsg hh hh1 (P.γ_nonneg j)
    have h1 := lt_of_lt_of_le (mul_pos hcL (rpow_pos_of_pos (hN.pos n) _)) ((hL n).trans (hC1 n j))
    have h2 : 0 ≤ J n (Fin.castSucc j) (Fin.castSucc j) := by
      simp only [hJ, whitN_56d, of_apply]
      exact mul_nonneg (by positivity) (integral_nonneg fun ω => mul_self_nonneg _)
    rcases h2.lt_or_eq with h3 | h3
    · exact h3
    · rw [show whitN_56d Dd P.f0R P.g0R σ (h n) (Fin.castSucc j) (Fin.castSucc j) = 0 from h3.symm, mul_zero] at h1
      exact absurd h1 (lt_irrefl _)
  -- the noise variance: `Ĩ_{εε} ≥ ch^{-d}`
  have hnoise : ∃ c > 0, ∀ n, c * (h n ^ d)⁻¹ ≤ J n (Fin.last q) (Fin.last q) := by
    set F1 := foldOneConst P.C0 P.s d * (2 / π) ^ P.s * (2 * π) ^ d
    have hC0 : 0 ≤ P.C0 := by
      have := (le_trans (by positivity) (P.f0R_lo_sup 0)).trans (P.f0R_hi_sup 0); simp at this; linarith
    have hF1 : 0 ≤ F1 := by have := foldOneConst_nonneg (d := d) (s := P.s) hC0; positivity
    set c := 1 / (F1 + σ)
    have hc : 0 < c := by positivity
    refine ⟨cD / 2 * (c ^ 2 * π ^ d), by positivity, fun n => ?_⟩
    have hn := hh n
    have hlow : ∀ ω ∈ gridCube (d := d) (h n) 0 \ gridCube (h n) (1 / 2), c ^ 2 ≤ S n (Fin.last q) ω * S n (Fin.last q) ω := fun ω hω => by
      have h1 := (fold_one hc0 P.f0R_lo_sup P.f0R_hi_sup hsg hn (hh1 n) ω).2
      have h2 := mEnv_le_outer hn hs0.le (by norm_num) le_rfl hω
      have h3 : foldSum (h n) P.f0R ω ≤ F1 * kap_56d d (h n) := by
        refine h1.trans ((mul_le_mul_of_nonneg_left h2 (foldOneConst_nonneg hC0)).trans ?_)
        have e1 : (2 * h n / π) ^ P.s ≤ (2 / π) ^ P.s * h n ^ d := by
          rw [show 2 * h n / π = 2 / π * h n by ring, mul_rpow (by positivity) hn.le]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [← rpow_natCast]; exact rpow_le_rpow_of_exponent_ge hn (hh1 n) hsg.le
        refine (mul_le_mul_of_nonneg_left e1 (foldOneConst_nonneg hC0)).trans (le_of_eq ?_)
        simp only [F1, kap_56d, div_pow]; field_simp
      have h4 : c ≤ S n (Fin.last q) ω := by
        simp only [hS, symN_last_56d]
        rw [div_le_div_iff₀ (by positivity) (hG0 n ω)]
        unfold gh_56d; nlinarith [hk n]
      rw [sq]; exact mul_le_mul h4 h4 hc.le (hc.le.trans h4)
    have hint : IntegrableOn (fun ω => S n (Fin.last q) ω * S n (Fin.last q) ω) (gridCube (d := d) (h n) 0) :=
      (memLp_two_gridCube_of_bound (hSm n _) (B := Kb) fun ω => (hSb n _ ω).trans (mul_le_of_le_one_right hKb (hMe1 n _ ω))).integrable_mul
        (memLp_two_gridCube_of_bound (hSm n _) (B := Kb) fun ω => (hSb n _ ω).trans (mul_le_of_le_one_right hKb (hMe1 n _ ω)))
    have h5 := setIntegral_ge_of_const_le_real ((gridCube_measurable (d := d) (h n) 0).diff (gridCube_measurable (h n) (1 / 2)))
      (measure_ne_top_of_subset Set.sdiff_subset (volume_gridCube_ne_top (h n) 0)) hlow (hint.mono_set Set.sdiff_subset)
    have h6 := setIntegral_mono_set hint (ae_of_all _ fun ω => mul_self_nonneg _)
      (Eventually.of_forall fun ω (hω : ω ∈ gridCube (d := d) (h n) 0 \ gridCube (h n) (1 / 2)) => hω.1)
    have h7 := mul_le_mul_of_nonneg_left (vol_outer_56d hd hn) (sq_nonneg c)
    simp only [hJ, whitN_56d, of_apply]
    calc cD / 2 * (c ^ 2 * π ^ d) * (h n ^ d)⁻¹ = cD / 2 * (c ^ 2 * (π / h n) ^ d) := by rw [div_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (h7.trans (h5.trans h6)) (by positivity)
  obtain ⟨cε, hcε, hJε⟩ := hnoise
  have hJall : ∀ n a, 0 < J n a a := fun n a => by
    refine Fin.lastCases ?_ (fun j => hJpos n j) a
    have := hh n
    exact lt_of_lt_of_le (by positivity) (hJε n)
  set Δ : ℕ → Fin (q + 1) → ℝ := fun n => delN_56d Dd P.f0R P.g0R σ (h n) with hΔ
  have hΔpos : ∀ n a, 0 < Δ n a := fun n a => rpow_pos_of_pos (hJall n a) _
  have hΔsq : ∀ n a, Δ n a ^ 2 = (J n a a)⁻¹ := fun n a => by
    simp only [hΔ, delN_56d]
    rw [← rpow_natCast, ← rpow_mul (hJall n a).le, show (-(1:ℝ) / 2 * ((2:ℕ):ℝ)) = -1 by norm_num, rpow_neg_one]
  set Ae : ℝ := ∑ j, P.γ j + P.s
  have hγs : 0 ≤ ∑ j, P.γ j := Finset.sum_nonneg fun j _ => P.γ_nonneg j
  have hΔε : ∀ n, Δ n (Fin.last q) ^ 2 ≤ cε⁻¹ * h n ^ d := fun n => by
    have hhd := pow_pos (hh n) d
    rw [hΔsq, ← inv_inv (cε⁻¹ * h n ^ d), mul_inv, inv_inv]
    exact inv_anti₀ (by positivity) (hJε n)
  have hjet : ∀ j, Tendsto (fun n => Δ n (Fin.castSucc j)) atTop (𝓝 0) ∧ GridEnvSys (d := d) h
      (fun n ω => mEnv (h n) (P.γ j) ω * phi_56d P.s (N n) (h n) ω) (fun n => Δ n (Fin.castSucc j)) (P.γ j + P.s) := fun j =>
    env_jet_56d hN hsg hh hh1 hd htend (P.γ_nonneg j) (hγd j) (fun n => hΔpos n _) (C := C1) fun n => by
      rw [hΔsq, inv_mul_le_iff₀ (hJpos n j), mul_comm]; exact hC1 n j
  have hnz := env_noise_56d hd hh htend (fun n => hΔpos n (Fin.last q)) hΔε (A := Ae) (by positivity)
  have hΔ0 : ∀ a, Tendsto (fun n => Δ n a) atTop (𝓝 0) := fun a => Fin.lastCases hnz.1 (fun j => (hjet j).1) a
  have henv : ∀ a, GridEnvSys (d := d) h (fun n => Me n a) (fun n => Δ n a) Ae := fun a => by
    refine Fin.lastCases ?_ (fun j => ?_) a
    · have : (fun n => Me n (Fin.last q)) = fun _ _ => 1 := funext fun n => funext fun ω => envN_last_56d _ _ _ _ _
      rw [this]; exact hnz.2
    · have : (fun n => Me n (Fin.castSucc j)) = fun n ω => mEnv (h n) (P.γ j) ω * phi_56d P.s (N n) (h n) ω :=
        funext fun n => funext fun ω => envN_jet_56d _ _ _ _ _ _
      rw [this]
      exact (hjet j).2.mono (add_le_add (Finset.single_le_sum (fun j _ => P.γ_nonneg j) (Finset.mem_univ j)) le_rfl)
        fun n ω => mul_nonneg (mEnv_nonneg _ _ _) (phi_nonneg_56d (hN.pos n).le _)
  refine ⟨hJall, hΔ0, ⟨_, hΔε⟩, ?_⟩
  -- the density `g_h`
  have hFG := gridHyp_foldE hc0 P.f0R_lo_sup P.f0R_hi_sup hsg P.f0R_meas_56d
  have hFP := p3PcFactsHyp_foldE hc0 P.f0R_lo_sup P.f0R_hi_sup hsg hA P.f0R_meas_56d hf hf'
  have hCF1 : 1 ≤ foldOneConst P.C0 P.s d / (P.c0 * (1 + d) ^ (-P.s)) := (hFG.ratio 1 one_pos le_rfl).one_le_Cf
  have hintF : ∀ h, 0 < h → h ≤ 1 → IntegrableOn (foldE (d := d) h P.f0R) (Ch h) := fun h hh hh1 =>
    (P.foldDens_f0R hh hh1).integrableOn_foldE
  have hG1 := gridHyp_add_56d hFG hintF hσ
  have hG2 := pcFacts_add_56d hFP hCF1 hs0.le hσ
  have hxg : ∀ n, P.rawInfo K x σ n = trI_56d (fun j => h n • zE (m n j)) (h n)
      (fun ω => foldE (h n) P.f0R ω + σ * kap_56d d |h n|) (S n) := fun n =>
    P.rawInfo_fold_56d hσ (hh n) (hh1 n) K x n (hm n) (hx n)
  have hfin : ∀ n, volume (Ch (h n) : Set E) ≠ ⊤ := fun n => by
    intro h0
    have := vol_ccell_56d (d := d) (hh n)
    rw [measureReal_def, h0] at this
    simp only [ENNReal.toReal_top] at this
    have := hh n
    have : 0 < (2 * π / h n) ^ d := by positivity
    linarith
  have key := info_sym_56d hh hh1 htend m hm (fun h ω => foldE h P.f0R ω + σ * kap_56d d |h|) hG2 hG1
    (fun h ω => by simp only [foldE_neg_of_even P.f0R_even_56d]) (fun n k ω => by simp only [foldE_add_dual]) hDm hDd hDd0 hDf hgrid
    (fun n => (hintF _ (hh n) (hh1 n)).add (integrableOn_const (hfin n))) (S := S) (Me := Me) hSm hSe hMe0 hMec hMe1 hKb hSb hSd
    Δ (A := Ae) (by positivity) henv (fun n a => ⟨hJall n a, rfl⟩)
  refine key.congr fun n => ?_
  rw [hxg n]; rfl

end P1ScoreFamily

end MLEJets.Bridge
end
