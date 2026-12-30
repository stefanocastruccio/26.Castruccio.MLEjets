import MLEJets.Bridge.NlKLSymb_56d
import MLEJets.Bridge.ThmPart2Lin_55i

/-!
# `prop:nlkl`, the bound on the concrete noisy covariance

`Σ(ϑ,σ²) = Σ[f_ϑ] + σ²I` (`nlSigK_56d`). For the designs of `prop:nlorders` and of `ass:nlregular` (`NlDesign_56d`, repeats
allowed) and under `ass:nlglobal`:

* `nlkl_trace_56d`: `tr((Σ₀⁻¹(Σ−Σ₀))²) ≥ c{∑_a(ϑ_a−ϑ₀_a)²J^ε_{n,a} + n(σ²−σ₀²)²} − C`, uniformly on `Θ × S`. The field
  bound (ID1) is `Id1At_55f` for the family `toBeta_56d`, at the symbol `r_ϑ` (no truncation, so its remainder is `0`); the
  noise bound is `P2CovData.trace_noise_lower` with (ID2);
* `nlkl_core_56d`: both Kullback–Leibler divergences, in the norm `|Δₙ⁻¹(ϑ^ε−ϑ₀^ε)|²`, `Δₙ = diag(Iₙ)^{-1/2}`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.Bridge.P1ScoreFamily

open MeasureTheory Filter Topology Matrix Set Metric GaussianLean GaussianLean.Skeleton GaussianLean.Skeleton.LK
  GaussianLean.R1 GaussianLean.Taper MLEJets.NlMass MLEJets.Part1Lower MLEJets.NlBeta ProbabilityTheory

variable {q r d : ℕ} (P : P1ScoreFamily q (P2Vec r) d)

local notation "E" => EuclideanSpace ℝ (Fin d)

local notation "wR" => GaussianLean.R1.wP

/-- The covariance `Σ[f_ϑ] + σ²I` of the noisy data at the locations `y`, nuisance at `η₀`. -/
def nlSigK_56d {k : ℕ} (y : Fin k → E) (θ : Fin q → ℝ) (σ2 : ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  specCov volume y (fun ω => Real.exp (P.ℓ θ P.η0 ω)) + σ2 • 1

lemma nlSigK_pd_56d {k : ℕ} (y : Fin k → E) (θ : Fin q → ℝ) {σ2 : ℝ} (h : 0 < σ2) : (P.nlSigK_56d y θ σ2).PosDef :=
  posDef_add_noise (specCov_posSemidef (μ := volume) y (fun ω => (Real.exp_pos _).le) (P.integrable_exp _ _)) h

/-- The local point of `toBeta_56d` that represents `(ϑ, σ²)`: unit norming, `L = 0`. -/
def uvec_56d (σ0sq : ℝ) (θ : Fin q → ℝ) (σ2 : ℝ) : P2Vec (q + 2 + 1) :=
  WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (P.th0B_56d θ - P.th0B_56d P.θ0) (σ0sq * Real.log (σ2 / σ0sq)))

variable (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (σ0sq : ℝ) (hσ : 0 < σ0sq)

local notation "CB" => NlBetaFamily.noisyCov P.toBeta_56d (fun _ => 0) K x (fun _ _ => 1) (fun _ _ => one_pos) σ0sq hσ

lemma cpt_uvec_56d (n : ℕ) (θ : Fin q → ℝ) (σ2 : ℝ) :
    P.toBeta_56d.cpt (fun _ => 0) (fun _ _ => 1) n (P.uvec_56d σ0sq θ σ2) = P.th0B_56d θ := by
  show P.th0B_56d P.θ0 + _ = _
  have e : (fun i : Fin (q + 2) => (P.uvec_56d σ0sq θ σ2) (Fin.castSucc i)) = P.th0B_56d θ - P.th0B_56d P.θ0 := by
    funext i; simp [uvec_56d]
  rw [e, cmap, uncentreCLM_apply]
  funext i
  simp [jetΔ]

lemma F_uvec_56d (n : ℕ) (θ : Fin q → ℝ) (σ2 : ℝ) :
    (CB).F n (P.uvec_56d σ0sq θ σ2) P.toBeta_56d.η0 = fun ω => Real.exp (P.ℓ θ P.η0 ω) := by
  funext ω
  show Real.exp (P.ellB_56d (P.toBeta_56d.cpt _ _ n _) P.η0 ω) = _
  rw [cpt_uvec_56d, P.ellB_th0B_56d]

lemma F_zero_56d (n : ℕ) : (CB).F n 0 P.toBeta_56d.η0 = fun ω => Real.exp (P.ℓ P.θ0 P.η0 ω) :=
  (P.toBeta_56d.noisy_F_zero _ K x _ _ σ0sq hσ n).trans P.toBeta_f0_56d

lemma nv_uvec_56d (n : ℕ) (θ : Fin q → ℝ) {σ2 : ℝ} (h : 0 < σ2) : (CB).nv n (P.uvec_56d σ0sq θ σ2) = σ2 := by
  show σ0sq * Real.exp (1 * (P.uvec_56d σ0sq θ σ2) (Fin.last (q + 2)) / σ0sq) = σ2
  have : (P.uvec_56d σ0sq θ σ2) (Fin.last (q + 2)) = σ0sq * Real.log (σ2 / σ0sq) := by simp [uvec_56d]
  rw [this, one_mul, mul_div_cancel_left₀ _ hσ.ne', Real.exp_log (by positivity), mul_div_cancel₀ _ hσ.ne']

lemma Sig_uvec_56d (n : ℕ) (θ : Fin q → ℝ) {σ2 : ℝ} (h : 0 < σ2) :
    (CB).Sig n (P.uvec_56d σ0sq θ σ2) P.toBeta_56d.η0 = P.nlSigK_56d (x n) θ σ2 := by
  unfold P2CovData.Sig nlSigK_56d
  rw [F_uvec_56d, P.nv_uvec_56d K x σ0sq hσ n θ h]; rfl

lemma Sig_zero_56d (n : ℕ) : (CB).Sig n 0 P.toBeta_56d.η0 = P.nlSigK_56d (x n) P.θ0 σ0sq := by
  unfold P2CovData.Sig nlSigK_56d
  rw [F_zero_56d, (CB).nv_zero]; rfl

/-- `Σ(ϑ,σ²) − Σ₀ = Σ[r_ϑf₀] + (σ²−σ₀²)I`. -/
lemma nlSigK_sub_56d {k : ℕ} (y : Fin k → E) (θ : Fin q → ℝ) (σ2 : ℝ) :
    P.nlSigK_56d y θ σ2 - P.nlSigK_56d y P.θ0 σ0sq =
      specCov volume y (fun ω => P.rTh θ ω * Real.exp (P.ℓ P.θ0 P.η0 ω)) + (σ2 - σ0sq) • 1 := by
  have e : (fun ω : E => P.rTh θ ω * Real.exp (P.ℓ P.θ0 P.η0 ω)) =
      fun ω => Real.exp (P.ℓ θ P.η0 ω) - Real.exp (P.ℓ P.θ0 P.η0 ω) := by
    funext ω
    rw [rTh, sub_mul, div_mul_cancel₀ _ (Real.exp_pos _).ne', one_mul]
  rw [e, specCov_sub' _ (P.integrable_exp _ _) (P.integrable_exp _ _), sub_smul]
  unfold nlSigK_56d; abel

include hσ in
/-- **(ID2)**: `tr((Σ₀⁻¹Σ[r_ϑf₀])²) ≤ C∑(ϑ_a−ϑ₀_a)²J^ε_{n,a}`. -/
theorem nlkl_ID2_56d [Nontrivial (EuclideanSpace ℝ (Fin d))] {D : Set E} (hD : Bornology.IsBounded D)
    (hxD : ∀ n j, x n j ∈ D) {Θ : Set (Fin q → ℝ)} {Ce : ℝ}
    (hr : ∀ θ ∈ Θ, ∀ ω : E, |P.rTh θ ω| ≤ Ce * ∑ a, |θ a - P.θ0 a| * wR (P.γ a) ω) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n, 1 ≤ K n → ∀ θ ∈ Θ,
      ((P.nlSigK_56d (x n) P.θ0 σ0sq)⁻¹ * specCov volume (x n) (fun ω => P.rTh θ ω * Real.exp (P.ℓ P.θ0 P.η0 ω)) *
        (P.nlSigK_56d (x n) P.θ0 σ0sq)⁻¹ *
          specCov volume (x n) (fun ω => P.rTh θ ω * Real.exp (P.ℓ P.θ0 P.η0 ω))).trace ≤
        C * ∑ a, (θ a - P.θ0 a) ^ 2 * P.Jε K n a := by
  obtain ⟨CJ, hCJ, hJ⟩ := P.int_wP_gram_56d K x σ0sq hσ hD hxD
  refine ⟨Ce ^ 2 * q * CJ, by positivity, fun n hn θ hθ => ?_⟩
  set f0 : E → ℝ := fun ω => Real.exp (P.ℓ P.θ0 P.η0 ω)
  have hf0 : ∀ ω, 0 < f0 ω := fun ω => Real.exp_pos _
  have hf0m : Measurable f0 := Real.measurable_exp.comp (P.meas _ _)
  have hf0i : Integrable f0 := P.integrable_exp _ _
  set k : E → ℝ := gramDensEps volume (x n) f0 σ0sq
  have hk0 : ∀ ω, 0 ≤ k ω := gramDensEps_nonneg (μ := volume) (x n) (fun ω => (hf0 ω).le) hf0i hσ
  have hkm : Measurable k := measurable_gramDensEps (μ := volume) (x n) hf0m σ0sq
  have hkN : ∀ ω, k ω ≤ (K n : ℝ) * f0 ω / σ0sq := fun ω =>
    gramDensEps_le_noise (μ := volume) (x n) (fun ω => (hf0 ω).le) hf0i hσ ω
  have hki : Integrable k := by
    refine ((hf0i.const_mul (K n : ℝ)).div_const σ0sq).mono' hkm.aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hk0 ω)]; exact hkN ω
  have hwi : ∀ a, Integrable fun ω => wR (P.γ a) ω ^ 2 * k ω := fun a => by
    refine hki.mono' (((wP_meas _).pow_const 2).mul hkm).aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (hk0 ω))]
    have h1 := wP_le_one (P.γ_nonneg a) ω
    have h2 := wP_nonneg (P.γ a) ω
    exact mul_le_of_le_one_left (hk0 ω) (pow_le_one₀ h2 h1)
  have hgm : Measurable (P.rTh θ) := P.rTh_meas θ
  have hsq : ∀ ω, P.rTh θ ω ^ 2 ≤ ∑ a, (Ce ^ 2 * q * (θ a - P.θ0 a) ^ 2) * wR (P.γ a) ω ^ 2 := fun ω => by
    have h1 := pow_le_pow_left₀ (abs_nonneg _) (hr θ hθ ω) 2
    rw [sq_abs] at h1
    refine h1.trans ?_
    have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin q)))
      (f := fun a => |θ a - P.θ0 a| * wR (P.γ a) ω)
    rw [Finset.card_univ, Fintype.card_fin] at hcs
    rw [mul_pow]
    refine (mul_le_mul_of_nonneg_left hcs (sq_nonneg Ce)).trans (le_of_eq ?_)
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [mul_pow, sq_abs]; ring
  have hsum1 : ∀ ω : E, ∑ a, (Ce ^ 2 * q * (θ a - P.θ0 a) ^ 2) * wR (P.γ a) ω ^ 2 ≤
      ∑ a, (Ce ^ 2 * q * (θ a - P.θ0 a) ^ 2) := fun ω => Finset.sum_le_sum fun a _ =>
    mul_le_of_le_one_right (by positivity) (pow_le_one₀ (wP_nonneg _ _) (wP_le_one (P.γ_nonneg a) ω))
  have hg2 : Integrable fun ω => P.rTh θ ω ^ 2 * f0 ω := by
    refine (hf0i.const_mul (∑ a, (Ce ^ 2 * q * (θ a - P.θ0 a) ^ 2))).mono'
      ((hgm.pow_const 2).mul hf0m).aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (hf0 ω).le)]
    exact mul_le_mul_of_nonneg_right ((hsq ω).trans (hsum1 ω)) (hf0 ω).le
  have hT := P2CovData.trace_specCov_sq_le (C := CB) n (P.F_zero_56d K x σ0sq hσ n) hf0 hf0m hgm hg2
  have eη : (CB).η0 = P.toBeta_56d.η0 := rfl
  rw [eη, P.Sig_zero_56d K x σ0sq hσ n] at hT
  refine hT.trans ?_
  have hSi : Integrable fun ω => ∑ a, (Ce ^ 2 * q * (θ a - P.θ0 a) ^ 2) * (wR (P.γ a) ω ^ 2 * k ω) :=
    integrable_finsetSum _ fun a _ => (hwi a).const_mul _
  calc ∫ ω, P.rTh θ ω ^ 2 * k ω ≤ ∫ ω, ∑ a, (Ce ^ 2 * q * (θ a - P.θ0 a) ^ 2) * (wR (P.γ a) ω ^ 2 * k ω) := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun ω => mul_nonneg (sq_nonneg _) (hk0 ω)) hSi
          (Eventually.of_forall fun ω => ?_)
        refine (mul_le_mul_of_nonneg_right (hsq ω) (hk0 ω)).trans (le_of_eq ?_)
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun a _ => by ring
    _ = ∑ a, (Ce ^ 2 * q * (θ a - P.θ0 a) ^ 2) * ∫ ω, wR (P.γ a) ω ^ 2 * k ω := by
        rw [integral_finsetSum _ fun a _ => (hwi a).const_mul _]
        exact Finset.sum_congr rfl fun a _ => integral_const_mul _ _
    _ ≤ ∑ a, (Ce ^ 2 * q * (θ a - P.θ0 a) ^ 2) * (CJ * P.Jε K n a) :=
        Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hJ n hn a) (by positivity)
    _ = _ := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring

/-- Combination of the field bound, with an error `ε·N`, and of the noise bound. -/
lemma nlkl_combine_56d {c₁ C₁ c₂ C₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hC₂ : 0 ≤ C₂) :
    ∃ c C ε : ℝ, 0 < c ∧ 0 < ε ∧ ∀ T Q N e : ℝ, 0 ≤ Q → 0 ≤ N → e ≤ ε → c₁ * Q - C₁ - e * N ≤ T →
      c₂ * N - C₂ * Q ≤ T → c * (Q + N) - C ≤ T := by
  set l : ℝ := min (1 / 2) (c₁ / (4 * (C₂ + 1)))
  have hl : 0 < l := lt_min (by norm_num) (by positivity)
  have hl2 : l ≤ 1 / 2 := min_le_left _ _
  have hlC : l * C₂ ≤ c₁ / 4 := by
    have h1 : l ≤ c₁ / (4 * (C₂ + 1)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith
  refine ⟨min (c₁ / 4) (l * c₂ / 2), |C₁|, l * c₂ / 2, by positivity, by positivity, ?_⟩
  intro T Q N e hQ hN he h1 h2
  have h3 := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ 1 - l)
  have h4 := mul_le_mul_of_nonneg_left h2 hl.le
  have h5 : (1 - l) * (e * N) ≤ l * c₂ / 2 * N := by
    have h6 : e * N ≤ l * c₂ / 2 * N := mul_le_mul_of_nonneg_right he hN
    have h7 : 0 ≤ l * c₂ / 2 * N := by positivity
    nlinarith
  have h8 : c₁ / 2 * Q ≤ (1 - l) * (c₁ * Q) := by
    have := mul_nonneg hc₁.le hQ; nlinarith
  have h9 : l * (C₂ * Q) ≤ c₁ / 4 * Q := by
    have := mul_le_mul_of_nonneg_right hlC hQ; linarith
  have h10 : (1 - l) * C₁ ≤ |C₁| := by
    have := le_abs_self C₁; have := abs_nonneg C₁
    nlinarith
  have h11 := mul_le_mul_of_nonneg_right (min_le_left (c₁ / 4) (l * c₂ / 2)) hQ
  have h12 := mul_le_mul_of_nonneg_right (min_le_right (c₁ / 4) (l * c₂ / 2)) hN
  linarith

include hσ in
set_option maxHeartbeats 4000000 in
/-- **The trace bound** of `prop:nlkl` (see the module docstring). -/
theorem nlkl_trace_56d (hd : 1 ≤ d) (hγd : ∀ a, 2 * P.γ a ≤ d)
    (hslow : SlowVar fun ω : E => Real.exp (P.ℓ P.θ0 P.η0 ω))
    {Θ : Set (Fin q → ℝ)} (hΘU : Θ ⊆ P.U) (hθ0 : P.θ0 ∈ Θ)
    (Lω : (Fin q → ℝ) → E → (E →L[ℝ] ℝ)) {A : ℝ}
    (hLd : ∀ θ ∈ Θ, ∀ ω : E, ω ≠ 0 → HasFDerivAt (P.ℓ θ P.η0) (Lω θ ω) ω)
    (hLdiff : ∀ θ ∈ Θ, ∀ ω : E, ω ≠ 0 →
      ‖Lω θ ω - Lω P.θ0 ω‖ ≤ A * ∑ a, |θ a - P.θ0 a| * (wR (P.γ a) ω * wR 1 ω))
    (hglob : ∃ c > (0 : ℝ), ∃ C : ℝ, ∀ᶠ K' : ℝ in atTop, ∀ θ ∈ Θ,
      c * ∑ a, (θ a - P.θ0 a) ^ 2 * (∫ ω in closedBall (0 : E) K', wR (P.γ a) ω ^ 2) - C ≤
        ∫ ω in closedBall (0 : E) K', P.rTh θ ω ^ 2)
    (hK : Tendsto K atTop atTop) {D : Set E} (hD : Bornology.IsBounded D) (hdes : NlDesign_56d P.s D K x) :
    ∃ c C : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ θ ∈ Θ, ∀ σ2 : ℝ, 0 < σ2 →
      c * ((∑ a, (θ a - P.θ0 a) ^ 2 * P.Jε K n a) + (K n : ℝ) * (σ2 - σ0sq) ^ 2) - C ≤
        ((P.nlSigK_56d (x n) P.θ0 σ0sq)⁻¹ * (P.nlSigK_56d (x n) θ σ2 - P.nlSigK_56d (x n) P.θ0 σ0sq) *
          (P.nlSigK_56d (x n) P.θ0 σ0sq)⁻¹ * (P.nlSigK_56d (x n) θ σ2 - P.nlSigK_56d (x n) P.θ0 σ0sq)).trace := by
  classical
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hs0 : 0 < P.s := lt_trans hdR P.s_gt
  have hKR : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hK
  set Np : ℕ → ℝ := fun n => noiseFreq (P.s / 2) (K n)
  have hNT : Tendsto Np atTop atTop := (tendsto_rpow_atTop (by positivity)).comp hKR
  have hN0 : ∀ n, 0 ≤ Np n := fun n => Real.rpow_nonneg (Nat.cast_nonneg _) _
  -- (ID1)
  have hId := NlBetaFamily.id1At_of_lprDesign_55f P.toBeta_56d (fun _ => 0) K x σ0sq hσ hd
    (by rw [P.toBeta_f0_56d]; exact hslow) hK (lprDesign_56d hd P.s_gt hK hdes)
  obtain ⟨C₀, Cs, cB, CB', cI, CI, hC₀, hCs, hcB, hcI, hQS⟩ :=
    P.nlkl_quSymEnv_56d hd hγd hΘU hθ0 Lω hLd hLdiff hglob hNT
  -- the scale of the noise envelope
  set rr : ℕ → ℝ := fun n => bSqP d 0 (Np n) / (K n : ℝ)
  have hrr0 : ∀ n, 0 ≤ rr n := fun n => div_nonneg (bSqP_nonneg_53c _ _) (Nat.cast_nonneg _)
  have hrrT : Tendsto rr atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => volume.real (ball (0 : E) 1) * ((K n : ℕ) : ℝ) ^ (-(1 - d / P.s))) atTop (𝓝 0) := by
      have h2 : 0 < 1 - d / P.s := by rw [sub_pos, div_lt_one hs0]; exact P.s_gt
      simpa using ((tendsto_rpow_neg_atTop h2).comp hKR).const_mul (volume.real (ball (0 : E) 1))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 (Eventually.of_forall hrr0) ?_
    filter_upwards [hKR.eventually_gt_atTop 0] with n hn
    have h2 := bSqP_zero_le_53c (d := d) (hN0 n)
    simp only [rr]
    rw [div_le_iff₀ hn]
    refine h2.trans (le_of_eq ?_)
    have h3 : Np n ^ d = ((K n : ℕ) : ℝ) ^ (d / P.s) := by
      simp only [Np, noiseFreq]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn.le]; congr 1; field_simp
    rw [h3, mul_assoc, ← Real.rpow_add_one hn.ne']
    congr 2; ring
  obtain ⟨hθT, hθ0', hεT, hε0⟩ := NlBetaFamily.theta_rate_53c hrr0 hrrT zero_le_one
  set θs : ℕ → ℝ := fun n => Real.sqrt (Real.sqrt (rr n)) + 1 / ((n : ℝ) + 1)
  have hρT : Tendsto (fun n => max 2 (Real.log (Np n))) atTop atTop :=
    tendsto_atTop_mono (fun n => le_max_right _ _) (Real.tendsto_log_atTop.comp hNT)
  have hρK : ∀ᶠ n in atTop, max 2 (Real.log (Np n)) ≤ Np n := by
    filter_upwards [hNT.eventually_ge_atTop 2] with n hn
    exact max_le hn ((Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith))
  set U : ℕ → Set (P2Vec (q + 2 + 1)) := fun _ => {u | ∃ θ ∈ Θ, ∃ σ2 : ℝ, 0 < σ2 ∧ u = P.uvec_56d σ0sq θ σ2}
  set S : ℕ → P2Vec (q + 2 + 1) → E → ℝ := fun n u =>
    P.rTh (jetsL_56d q (P.toBeta_56d.cpt (fun _ => 0) (fun _ _ => 1) n u))
  set I : ℕ → P2Vec (q + 2 + 1) → ℝ := fun n u =>
    cI * ∑ a, (jetsL_56d q (P.toBeta_56d.cpt (fun _ => 0) (fun _ _ => 1) n u) a - P.θ0 a) ^ 2 *
      bSqP d (P.γ a) (Np n) - CI
  have hjet : ∀ n θ σ2, jetsL_56d q (P.toBeta_56d.cpt (fun _ => 0) (fun _ _ => 1) n (P.uvec_56d σ0sq θ σ2)) = θ :=
    fun n θ σ2 => by rw [P.cpt_uvec_56d, P.th0B_jets_56d]
  obtain ⟨c₁, C₁, C₂, hc₁, hC₂, H1⟩ := hId (fun _ _ => 1) (fun _ _ => one_pos) _ hρT hρK θs hθT hθ0' P.γ
    (fun b => ⟨P.γ_nonneg b, hγd b⟩) hC₀.le le_rfl hC₀ hCs hcB U S I (by
      filter_upwards [hQS] with n hn
      rintro u ⟨θ, hθ, σ2, hσ2, rfl⟩
      simp only [S, I, hjet]
      rw [P.toBeta_f0_56d]
      exact hn θ hθ)
  -- (ID2) and the noise
  obtain ⟨Ce, Cg, hrb⟩ := P.rTh_bounds hΘU hθ0 Lω hLd hLdiff
  obtain ⟨C3, hC3, H2⟩ := P.nlkl_ID2_56d K x σ0sq hσ hD hdes.mem fun θ hθ => (hrb θ hθ).1
  set Dg : ℝ := (∫ ω : E, Real.exp (P.ℓ P.θ0 P.η0 ω)) + σ0sq
  have hDg : 0 < Dg := by
    have : 0 ≤ ∫ ω : E, Real.exp (P.ℓ P.θ0 P.η0 ω) := integral_nonneg fun ω => (Real.exp_pos _).le
    simp only [Dg]; linarith
  obtain ⟨c, C, ε, hc, hε, Hc⟩ := nlkl_combine_56d (c₁ := c₁ * cI / 2) (C₁ := c₁ * CI + C₁) (c₂ := 1 / (2 * Dg ^ 2))
    (C₂ := C3) (by positivity) (by positivity) hC3
  refine ⟨c, C, hc, ?_⟩
  have hεs : ∀ᶠ n in atTop, C₂ * (rr n / θs n ^ 2) ≤ ε := by
    have h1 := hεT.const_mul C₂
    rw [mul_zero] at h1
    filter_upwards [h1.eventually (ge_mem_nhds hε)] with n hn
    simpa [one_mul] using hn
  filter_upwards [H1, hεs, hKR.eventually_ge_atTop 1, P.Jε_le_bSqP_56d K hd hγd hK] with n h1 h2 h3 h4 θ hθ σ2 hσ2
  have hKn : 1 ≤ K n := by exact_mod_cast h3
  have hK0 : (0 : ℝ) < (K n : ℝ) := by linarith
  set u := P.uvec_56d σ0sq θ σ2
  have a1 := h1 u ⟨θ, hθ, σ2, hσ2, rfl⟩
  have a2 := (CB).trace_noise_lower n u
  have e0 : (CB).x n = x n := rfl
  have eη : (CB).η0 = P.toBeta_56d.η0 := rfl
  have eσ : (CB).σ0sq = σ0sq := rfl
  rw [eη, P.Sig_zero_56d K x σ0sq hσ n, P.Sig_uvec_56d K x σ0sq hσ n θ hσ2, P.nv_uvec_56d K x σ0sq hσ n θ hσ2, e0,
    P.F_uvec_56d K x σ0sq hσ, P.F_zero_56d K x σ0sq hσ, eσ] at a2
  rw [P.Sig_zero_56d K x σ0sq hσ n, P.Sig_uvec_56d K x σ0sq hσ n θ hσ2, P.nv_uvec_56d K x σ0sq hσ n θ hσ2, e0] at a1
  change c₁ * I n u - C₁ - C₂ * ((|σ2 - σ0sq| / θs n) ^ 2 * bSqP d 0 (noiseFreq P.toBeta_56d.β0 (K n))) -
      ((P.nlSigK_56d (x n) P.θ0 σ0sq)⁻¹ * (P.nlSigK_56d (x n) θ σ2 - P.nlSigK_56d (x n) P.θ0 σ0sq -
          (specCov volume (x n) (fun ω => S n u ω * P.toBeta_56d.f0 ω) +
            (σ2 - σ0sq) • (1 : Matrix (Fin (K n)) (Fin (K n)) ℝ))) *
        (P.nlSigK_56d (x n) P.θ0 σ0sq)⁻¹ * (P.nlSigK_56d (x n) θ σ2 - P.nlSigK_56d (x n) P.θ0 σ0sq -
          (specCov volume (x n) (fun ω => S n u ω * P.toBeta_56d.f0 ω) +
            (σ2 - σ0sq) • (1 : Matrix (Fin (K n)) (Fin (K n)) ℝ)))).trace ≤
    ((P.nlSigK_56d (x n) P.θ0 σ0sq)⁻¹ * (P.nlSigK_56d (x n) θ σ2 - P.nlSigK_56d (x n) P.θ0 σ0sq) *
      (P.nlSigK_56d (x n) P.θ0 σ0sq)⁻¹ * (P.nlSigK_56d (x n) θ σ2 - P.nlSigK_56d (x n) P.θ0 σ0sq)).trace at a1
  change 1 / 2 * (σ2 - σ0sq) ^ 2 * ((K n : ℝ) / Dg ^ 2) -
      ((P.nlSigK_56d (x n) P.θ0 σ0sq)⁻¹ *
          specCov volume (x n) (fun ω : E => Real.exp (P.ℓ θ P.η0 ω) - Real.exp (P.ℓ P.θ0 P.η0 ω)) *
        (P.nlSigK_56d (x n) P.θ0 σ0sq)⁻¹ *
          specCov volume (x n) (fun ω : E => Real.exp (P.ℓ θ P.η0 ω) - Real.exp (P.ℓ P.θ0 P.η0 ω))).trace ≤
    ((P.nlSigK_56d (x n) P.θ0 σ0sq)⁻¹ * (P.nlSigK_56d (x n) θ σ2 - P.nlSigK_56d (x n) P.θ0 σ0sq) *
      (P.nlSigK_56d (x n) P.θ0 σ0sq)⁻¹ * (P.nlSigK_56d (x n) θ σ2 - P.nlSigK_56d (x n) P.θ0 σ0sq)).trace at a2
  rw [P.nlSigK_sub_56d] at a1
  have eS : (fun ω => S n u ω * P.toBeta_56d.f0 ω) = fun ω => P.rTh θ ω * Real.exp (P.ℓ P.θ0 P.η0 ω) := by
    funext ω; simp only [S, u, hjet, P.toBeta_f0_56d]
  rw [eS, sub_self, Matrix.mul_zero, Matrix.trace_zero, sub_zero] at a1
  have a3 := H2 n hKn θ hθ
  have e1 : (fun ω : E => Real.exp (P.ℓ θ P.η0 ω) - Real.exp (P.ℓ P.θ0 P.η0 ω)) =
      fun ω => P.rTh θ ω * Real.exp (P.ℓ P.θ0 P.η0 ω) := by
    funext ω
    rw [rTh, sub_mul, div_mul_cancel₀ _ (Real.exp_pos _).ne', one_mul]
  rw [e1] at a2
  rw [P.nlSigK_sub_56d] at a2 ⊢
  set T := ((P.nlSigK_56d (x n) P.θ0 σ0sq)⁻¹ *
    (specCov volume (x n) (fun ω => P.rTh θ ω * Real.exp (P.ℓ P.θ0 P.η0 ω)) + (σ2 - σ0sq) • 1) *
    (P.nlSigK_56d (x n) P.θ0 σ0sq)⁻¹ *
    (specCov volume (x n) (fun ω => P.rTh θ ω * Real.exp (P.ℓ P.θ0 P.η0 ω)) + (σ2 - σ0sq) • 1)).trace
  set Q := ∑ a, (θ a - P.θ0 a) ^ 2 * P.Jε K n a
  have hQ : 0 ≤ Q := Finset.sum_nonneg fun a _ => mul_nonneg (sq_nonneg _) ENNReal.toReal_nonneg
  have hQb : Q ≤ 2 * ∑ a, (θ a - P.θ0 a) ^ 2 * bSqP d (P.γ a) (Np n) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    have := mul_le_mul_of_nonneg_left (h4 a) (sq_nonneg (θ a - P.θ0 a))
    linarith
  refine Hc T Q ((K n : ℝ) * (σ2 - σ0sq) ^ 2) (C₂ * (rr n / θs n ^ 2)) hQ (by positivity) h2 ?_ ?_
  · refine le_trans ?_ a1
    have e2 : I n u = cI * ∑ a, (θ a - P.θ0 a) ^ 2 * bSqP d (P.γ a) (Np n) - CI := by
      simp only [I, u, hjet]
    have e3 : (|σ2 - σ0sq| / θs n) ^ 2 * bSqP d 0 (noiseFreq P.toBeta_56d.β0 (K n)) =
        rr n / θs n ^ 2 * ((K n : ℝ) * (σ2 - σ0sq) ^ 2) := by
      show _ * bSqP d 0 (Np n) = _
      simp only [rr]
      rw [div_pow, sq_abs]; field_simp
    rw [e2, e3]
    have := mul_le_mul_of_nonneg_left hQb (by positivity : 0 ≤ c₁ * cI / 2)
    linarith
  · have h5 : 1 / (2 * Dg ^ 2) * ((K n : ℝ) * (σ2 - σ0sq) ^ 2) - C3 * Q =
        1 / 2 * (σ2 - σ0sq) ^ 2 * ((K n : ℝ) / Dg ^ 2) - C3 * Q := by field_simp
    exact h5.le.trans (le_trans (sub_le_sub_left a3 _) a2)

/-- **The spectrum of `I + E_p`**: if `m f₀ ≤ f_ϑ ≤ M f₀` and `mσ₀² ≤ σ² ≤ Mσ₀²`, then `mΣ₀ ≤ Σ ≤ MΣ₀`. -/
theorem nlkl_bracket_56d {k : ℕ} (y : Fin k → E) {θ : Fin q → ℝ} {σ2 m M : ℝ}
    (hf : ∀ ω : E, m * Real.exp (P.ℓ P.θ0 P.η0 ω) ≤ Real.exp (P.ℓ θ P.η0 ω) ∧
      Real.exp (P.ℓ θ P.η0 ω) ≤ M * Real.exp (P.ℓ P.θ0 P.η0 ω)) (hs : m * σ0sq ≤ σ2 ∧ σ2 ≤ M * σ0sq) (a : Fin k → ℝ) :
    m * (a ⬝ᵥ (P.nlSigK_56d y P.θ0 σ0sq *ᵥ a)) ≤ a ⬝ᵥ (P.nlSigK_56d y θ σ2 *ᵥ a) ∧
      a ⬝ᵥ (P.nlSigK_56d y θ σ2 *ᵥ a) ≤ M * (a ⬝ᵥ (P.nlSigK_56d y P.θ0 σ0sq *ᵥ a)) := by
  have e : ∀ θ s, a ⬝ᵥ (P.nlSigK_56d y θ s *ᵥ a) =
      a ⬝ᵥ (specCov volume y (fun ω => Real.exp (P.ℓ θ P.η0 ω)) *ᵥ a) + s * (a ⬝ᵥ a) := fun θ s => by
    simp only [nlSigK_56d, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add, dotProduct_smul,
      smul_eq_mul]
  have haa : 0 ≤ a ⬝ᵥ a := by simp only [dotProduct]; exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hs1 : ∀ c : ℝ, a ⬝ᵥ (specCov volume y (fun ω => c * Real.exp (P.ℓ P.θ0 P.η0 ω)) *ᵥ a) =
      c * (a ⬝ᵥ (specCov volume y (fun ω => Real.exp (P.ℓ P.θ0 P.η0 ω)) *ᵥ a)) := fun c => by
    rw [specCov_const_mul, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  have i0 := P.integrable_exp P.θ0 P.η0
  have i1 := P.integrable_exp θ P.η0
  have h1 := dot_specCov_le (μ := volume) y (i0.const_mul m) i1 (fun ω => (hf ω).1) a
  have h2 := dot_specCov_le (μ := volume) y i1 (i0.const_mul M) (fun ω => (hf ω).2) a
  rw [hs1] at h1 h2
  have h3 := mul_le_mul_of_nonneg_right hs.1 haa
  have h4 := mul_le_mul_of_nonneg_right hs.2 haa
  rw [e, e]
  constructor <;> nlinarith

include hσ in
set_option maxHeartbeats 2000000 in
/-- **`prop:nlkl` for a global family**: both divergences between the laws of the noisy data at `(ϑ, η₀, σ²)` and at the
truth are at least `c|Δₙ⁻¹(ϑ^ε−ϑ₀^ε)|² − C`, `|Δₙ⁻¹v|² = ∑_a I_{n,aa}v_a²`, uniformly on `Θ × S`. -/
theorem nlkl_core_56d (hd : 1 ≤ d) (hγd : ∀ a, 2 * P.γ a ≤ d)
    (hslow : SlowVar fun ω : E => Real.exp (P.ℓ P.θ0 P.η0 ω))
    {Θ : Set (Fin q → ℝ)} (hΘU : Θ ⊆ P.U) (hθ0 : P.θ0 ∈ Θ)
    (Lω : (Fin q → ℝ) → E → (E →L[ℝ] ℝ)) {A : ℝ}
    (hLd : ∀ θ ∈ Θ, ∀ ω : E, ω ≠ 0 → HasFDerivAt (P.ℓ θ P.η0) (Lω θ ω) ω)
    (hLdiff : ∀ θ ∈ Θ, ∀ ω : E, ω ≠ 0 →
      ‖Lω θ ω - Lω P.θ0 ω‖ ≤ A * ∑ a, |θ a - P.θ0 a| * (wR (P.γ a) ω * wR 1 ω))
    (hglob : ∃ c > (0 : ℝ), ∃ C : ℝ, ∀ᶠ K' : ℝ in atTop, ∀ θ ∈ Θ,
      c * ∑ a, (θ a - P.θ0 a) ^ 2 * (∫ ω in closedBall (0 : E) K', wR (P.γ a) ω ^ 2) - C ≤
        ∫ ω in closedBall (0 : E) K', P.rTh θ ω ^ 2)
    {S : Set ℝ} (hSc : IsCompact S) (hSp : S ⊆ Ioi 0)
    (hK : Tendsto K atTop atTop) {D : Set E} (hD : Bornology.IsBounded D) (hdes : NlDesign_56d P.s D K x) :
    ∃ c C : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ θ ∈ Θ, ∀ σ2 ∈ S,
      c * ((∑ a : Fin q, P.rawInfo K x σ0sq n (Fin.castSucc a) (Fin.castSucc a) * (θ a - P.θ0 a) ^ 2) +
          P.rawInfo K x σ0sq n (Fin.last q) (Fin.last q) * (σ2 - σ0sq) ^ 2) - C ≤
        (InformationTheory.klDiv (multivariateGaussian 0 (P.nlSigK_56d (x n) θ σ2))
          (multivariateGaussian 0 (P.nlSigK_56d (x n) P.θ0 σ0sq))).toReal ∧
      c * ((∑ a : Fin q, P.rawInfo K x σ0sq n (Fin.castSucc a) (Fin.castSucc a) * (θ a - P.θ0 a) ^ 2) +
          P.rawInfo K x σ0sq n (Fin.last q) (Fin.last q) * (σ2 - σ0sq) ^ 2) - C ≤
        (InformationTheory.klDiv (multivariateGaussian 0 (P.nlSigK_56d (x n) P.θ0 σ0sq))
          (multivariateGaussian 0 (P.nlSigK_56d (x n) θ σ2))).toReal := by
  classical
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  have hKR : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hK
  obtain ⟨c, C, hc, hT⟩ := P.nlkl_trace_56d K x σ0sq hσ hd hγd hslow hΘU hθ0 Lω hLd hLdiff hglob hK hD hdes
  obtain ⟨Cu, hCu, hU⟩ := P.rawInfo_jet_le K x σ0sq hσ hD hdes.mem hKR
  obtain ⟨α, β, hα, hSab⟩ := exists_Icc_of_isCompact hSc hSp
  -- the ratio of the densities
  set Kx : ℝ := P.Cℓ * (q * P.RU)
  have hRU : 0 ≤ P.RU := by simpa using P.U_bd P.θ0 P.θ0_mem
  have hratio : ∀ θ ∈ Θ, ∀ ω : E, |P.ℓ θ P.η0 ω - P.ℓ P.θ0 P.η0 ω| ≤ Kx := fun θ hθ ω => by
    have h1 := P.ell_loc_sub_le (δ := θ - P.θ0) (by rw [add_sub_cancel]; exact hΘU hθ) ω
    rw [add_sub_cancel] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ P.Cℓ_nonneg)
    calc _ ≤ ∑ _a : Fin q, P.RU := Finset.sum_le_sum fun a _ => by
          have h2 := (norm_le_pi_norm (θ - P.θ0) a).trans (P.U_bd θ (hΘU hθ))
          rw [Real.norm_eq_abs] at h2
          have h3 := wN_le_one (P.γ_nonneg a) ‖ω‖
          have h4 : 0 ≤ wN (P.γ a) ‖ω‖ := by unfold wN; positivity
          exact (mul_le_of_le_one_right (abs_nonneg _) h3).trans h2
      _ = q * P.RU := by simp
  set m : ℝ := min (Real.exp (-Kx)) (α / σ0sq)
  set M : ℝ := max (Real.exp Kx) (β / σ0sq)
  have hm : 0 < m := lt_min (Real.exp_pos _) (by positivity)
  set k0 : ℝ := (1 / 2) / max ((Real.sqrt M + 1) ^ 2) (M ^ 2 * (Real.sqrt m⁻¹ + 1) ^ 2)
  have hk0 : 0 < k0 := by
    have : 0 < (Real.sqrt M + 1) ^ 2 := by positivity
    exact div_pos (by norm_num) (lt_of_lt_of_le this (le_max_left _ _))
  set cu : ℝ := max Cu (1 / (2 * σ0sq ^ 2))
  have hcu : 0 < cu := lt_of_lt_of_le hCu (le_max_left _ _)
  refine ⟨k0 * c / cu, k0 * C, by positivity, ?_⟩
  filter_upwards [hT, hU] with n h1 h2 θ hθ σ2 hσ2
  have hσ2p : 0 < σ2 := hSp hσ2
  have h3 := h1 θ hθ σ2 hσ2p
  have p0 := P.nlSigK_pd_56d (x n) P.θ0 hσ
  have p1 := P.nlSigK_pd_56d (x n) θ hσ2p
  have hbr := P.nlkl_bracket_56d σ0sq (x n) (θ := θ) (σ2 := σ2) (m := m) (M := M) (fun ω => by
      have h4 := abs_le.1 (hratio θ hθ ω)
      have e0 := Real.exp_pos (P.ℓ P.θ0 P.η0 ω)
      have e1 : Real.exp (P.ℓ θ P.η0 ω) = Real.exp (P.ℓ θ P.η0 ω - P.ℓ P.θ0 P.η0 ω) * Real.exp (P.ℓ P.θ0 P.η0 ω) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [e1]
      exact ⟨mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (Real.exp_le_exp.2 h4.1)) e0.le,
        mul_le_mul_of_nonneg_right ((Real.exp_le_exp.2 h4.2).trans (le_max_left _ _)) e0.le⟩)
    ⟨by
      refine (mul_le_mul_of_nonneg_right (min_le_right _ _) hσ.le).trans ?_
      rw [div_mul_cancel₀ _ hσ.ne']; exact (hSab hσ2).1, by
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) hσ.le)
      rw [div_mul_cancel₀ _ hσ.ne']; exact (hSab hσ2).2⟩
  obtain ⟨k1, k2⟩ := NoisyScaleR52v.kl_ge_trace_of_bracket_52v p0 p1 hm hbr
  have htr : ((P.nlSigK_56d (x n) P.θ0 σ0sq)⁻¹ * P.nlSigK_56d (x n) θ σ2 - 1) *
      ((P.nlSigK_56d (x n) P.θ0 σ0sq)⁻¹ * P.nlSigK_56d (x n) θ σ2 - 1) =
      (P.nlSigK_56d (x n) P.θ0 σ0sq)⁻¹ * (P.nlSigK_56d (x n) θ σ2 - P.nlSigK_56d (x n) P.θ0 σ0sq) *
          (P.nlSigK_56d (x n) P.θ0 σ0sq)⁻¹ * (P.nlSigK_56d (x n) θ σ2 - P.nlSigK_56d (x n) P.θ0 σ0sq) := by
    have hu : IsUnit (P.nlSigK_56d (x n) P.θ0 σ0sq).det := (Matrix.isUnit_iff_isUnit_det _).1 p0.isUnit
    have : (P.nlSigK_56d (x n) P.θ0 σ0sq)⁻¹ * (P.nlSigK_56d (x n) θ σ2 - P.nlSigK_56d (x n) P.θ0 σ0sq) =
        (P.nlSigK_56d (x n) P.θ0 σ0sq)⁻¹ * P.nlSigK_56d (x n) θ σ2 - 1 := by
      rw [Matrix.mul_sub, Matrix.nonsing_inv_mul _ hu]
    rw [Matrix.mul_assoc _ (P.nlSigK_56d (x n) P.θ0 σ0sq)⁻¹, this]
  rw [htr] at k1 k2
  -- the norm
  have hV : (∑ a : Fin q, P.rawInfo K x σ0sq n (Fin.castSucc a) (Fin.castSucc a) * (θ a - P.θ0 a) ^ 2) +
      P.rawInfo K x σ0sq n (Fin.last q) (Fin.last q) * (σ2 - σ0sq) ^ 2 ≤
      cu * ((∑ a, (θ a - P.θ0 a) ^ 2 * P.Jε K n a) + (K n : ℝ) * (σ2 - σ0sq) ^ 2) := by
    rw [mul_add, Finset.mul_sum]
    refine add_le_add (Finset.sum_le_sum fun a _ => ?_) ?_
    · have hJ0 : 0 ≤ P.Jε K n a := ENNReal.toReal_nonneg
      have h5 := (h2 a).trans (mul_le_mul_of_nonneg_right (le_max_left Cu (1 / (2 * σ0sq ^ 2))) hJ0)
      have := mul_le_mul_of_nonneg_right h5 (sq_nonneg (θ a - P.θ0 a))
      linarith
    · have h5 : P.rawInfo K x σ0sq n (Fin.last q) (Fin.last q) ≤ cu * K n := by
        refine (P.noise_info_le_55i K x σ0sq hσ n).trans ?_
        have := mul_le_mul_of_nonneg_right (le_max_right Cu (1 / (2 * σ0sq ^ 2))) (Nat.cast_nonneg (α := ℝ) (K n))
        refine le_trans (le_of_eq ?_) this
        field_simp
      have := mul_le_mul_of_nonneg_right h5 (sq_nonneg (σ2 - σ0sq))
      linarith
  have hfin : k0 * c / cu * ((∑ a : Fin q, P.rawInfo K x σ0sq n (Fin.castSucc a) (Fin.castSucc a) *
      (θ a - P.θ0 a) ^ 2) + P.rawInfo K x σ0sq n (Fin.last q) (Fin.last q) * (σ2 - σ0sq) ^ 2) - k0 * C ≤
      k0 * ((P.nlSigK_56d (x n) P.θ0 σ0sq)⁻¹ * (P.nlSigK_56d (x n) θ σ2 - P.nlSigK_56d (x n) P.θ0 σ0sq) *
          (P.nlSigK_56d (x n) P.θ0 σ0sq)⁻¹ * (P.nlSigK_56d (x n) θ σ2 - P.nlSigK_56d (x n) P.θ0 σ0sq)).trace := by
    have h6 := mul_le_mul_of_nonneg_left hV (by positivity : 0 ≤ k0 * c / cu)
    have h7 := mul_le_mul_of_nonneg_left h3 hk0.le
    have e3 : k0 * c / cu * (cu * ((∑ a, (θ a - P.θ0 a) ^ 2 * P.Jε K n a) + (K n : ℝ) * (σ2 - σ0sq) ^ 2)) =
        k0 * (c * ((∑ a, (θ a - P.θ0 a) ^ 2 * P.Jε K n a) + (K n : ℝ) * (σ2 - σ0sq) ^ 2)) := by field_simp
    rw [e3] at h6
    linarith
  exact ⟨hfin.trans k1, hfin.trans k2⟩

end MLEJets.Bridge.P1ScoreFamily
end
