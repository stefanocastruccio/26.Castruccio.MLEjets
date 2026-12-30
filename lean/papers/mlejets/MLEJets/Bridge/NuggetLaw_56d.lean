import MLEJets.Bridge.NuggetLan_56d
import MLEJets.Bridge.LocalTruth_53x

/-!
# `thm:nugget`: local asymptotic normality for the paper's family, written with the laws of the noisy data

`NoisyLAN_56d`: LAN with limit `Γ` for the laws `N(0, Σ[f_ϑ] + σ_ε²I)`, local parameter `Δ^{-1}((ϑ,σ_ε²) − (ϑ₀,σ_{ε,0}²))`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.Bridge

open Real MeasureTheory Filter Topology Matrix Set GaussianLean GaussianLean.Skeleton GaussianLean.Skeleton.LK Metric
open ProbabilityTheory WithLp GaussianLean.Density

variable {q r d : ℕ}

/-- Convergence in distribution depends only on the laws. -/
lemma tid_of_map_eq_56d {ι : Type*} {l : Filter ι} {Ω₁ Ω₂ : ι → Type*} [∀ i, MeasurableSpace (Ω₁ i)] [∀ i, MeasurableSpace (Ω₂ i)]
    {μ : ∀ i, Measure (Ω₁ i)} {ν : ∀ i, Measure (Ω₂ i)} [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)]
    {F : Type*} [TopologicalSpace F] [MeasurableSpace F] [OpensMeasurableSpace F] {X : ∀ i, Ω₁ i → F} {Y : ∀ i, Ω₂ i → F}
    {Ω' : Type*} [MeasurableSpace Ω'] {Z : Ω' → F} {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    (h : TendstoInDistribution X l Z μ μ') (hY : ∀ i, AEMeasurable (Y i) (ν i)) (he : ∀ i, (ν i).map (Y i) = (μ i).map (X i)) :
    TendstoInDistribution Y l Z ν μ' := by
  refine ⟨hY, h.aemeasurable_limit, ?_⟩
  convert h.tendsto using 2 with i
  exact Subtype.ext (by simp [he i])

/-- A positive definite matrix has a positive lower eigenvalue bound. -/
lemma posDef_eigIn_56d {p : ℕ} {Γ : Matrix (Fin p) (Fin p) ℝ} (hΓ : Γ.PosDef) : ∃ c C : ℝ, 0 < c ∧ P2EigIn Γ c C := by
  have hcont : Continuous fun u : P2Vec p => P2qf Γ u := by
    unfold P2qf; fun_prop
  have hhom : ∀ (t : ℝ) (u : P2Vec p), P2qf Γ (t • u) = t ^ 2 * P2qf Γ u := fun t u => by
    simp only [P2qf, WithLp.ofLp_smul, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]; ring
  have hpos : ∀ u : P2Vec p, u ≠ 0 → 0 < P2qf Γ u := fun u hu => by
    have := hΓ.dotProduct_mulVec_pos (x := u.ofLp) (fun h => hu (by ext i; exact congrFun h i))
    simpa [P2qf] using this
  rcases (sphere (0 : P2Vec p) 1).eq_empty_or_nonempty with he | hne
  · refine ⟨1, 0, one_pos, fun u => ?_⟩
    have hu : u = 0 := by
      by_contra h0
      have : (‖u‖⁻¹ • u) ∈ sphere (0 : P2Vec p) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h0)]
      rw [he] at this; exact this
    subst hu; simp [P2qf]
  · obtain ⟨u0, hu0, hmin⟩ := (isCompact_sphere (0 : P2Vec p) 1).exists_isMinOn hne hcont.continuousOn
    obtain ⟨u1, hu1, hmax⟩ := (isCompact_sphere (0 : P2Vec p) 1).exists_isMaxOn hne hcont.continuousOn
    refine ⟨P2qf Γ u0, P2qf Γ u1, hpos u0 (fun h => by rw [h] at hu0; simp at hu0), fun u => ?_⟩
    by_cases h0 : u = 0
    · subst h0; simp [P2qf]
    · have hn := norm_ne_zero_iff.2 h0
      have hm : (‖u‖⁻¹ • u) ∈ sphere (0 : P2Vec p) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
      have h1 := hmin hm
      have h2 := hmax hm
      simp only [mem_setOf_eq] at h1 h2
      rw [hhom] at h1 h2
      have hp : 0 < ‖u‖ ^ 2 := by positivity
      have e : ‖u‖ ^ 2 * (‖u‖⁻¹ ^ 2 * P2qf Γ u) = P2qf Γ u := by field_simp
      constructor
      · have := mul_le_mul_of_nonneg_left h1 hp.le; rw [e] at this; linarith
      · have := mul_le_mul_of_nonneg_left h2 hp.le; rw [e] at this; linarith

lemma info_smul_56d {k : ℕ} (A B B' : Matrix (Fin k) (Fin k) ℝ) (s t : ℝ) :
    (A⁻¹ * (s • B) * A⁻¹ * (t • B')).trace / 2 = s * ((A⁻¹ * B * A⁻¹ * B').trace / 2) * t := by
  simp only [Matrix.mul_smul, Matrix.smul_mul, trace_smul, smul_eq_mul]; ring

lemma score_smul_56d {k : ℕ} (A B : Matrix (Fin k) (Fin k) ℝ) (s : ℝ) (z : EuclideanSpace ℝ (Fin k)) :
    s * ((quadForm (A⁻¹ * B * A⁻¹) z - (A⁻¹ * B).trace) / 2) =
      (quadForm (A⁻¹ * (s • B) * A⁻¹) z - (A⁻¹ * (s • B)).trace) / 2 := by
  simp only [quadForm, Matrix.mul_smul, Matrix.smul_mul, trace_smul, smul_eq_mul, smul_mulVec, dotProduct_smul]; ring

namespace P1ScoreLocal'

variable (P : P1ScoreLocal' q (P2Vec r) d) (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (σ0sq : ℝ)

/-- The covariance matrix `Σ[f_{ϑ,η₀}] + σ²I` of the noisy data at the locations `y`. -/
def noisySig_56d {k : ℕ} (y : Fin k → EuclideanSpace ℝ (Fin d)) (θ : Fin q → ℝ) (σ2 : ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  specCov volume y (fun ω => Real.exp (P.ℓ θ P.η0 ω)) + σ2 • 1

/-- The log-likelihood ratio of the noisy data at `(ϑ,σ²)` against `(ϑ₀,σ₀²)`. -/
def noisyLLR_56d {k : ℕ} (y : Fin k → EuclideanSpace ℝ (Fin d)) (θ : Fin q → ℝ) (σ2 : ℝ) (z : EuclideanSpace ℝ (Fin k)) : ℝ :=
  Real.log (mvGaussianPDFReal (P.noisySig_56d y θ σ2) z / mvGaussianPDFReal (P.noisySig_56d y P.θ0 σ0sq) z)

/-- The normalised score `Z_a = Δ_a∂_a log L` at the truth, `½{zᵀΣ⁻¹(Δ_aΣ'_a)Σ⁻¹z − tr(Σ⁻¹Δ_aΣ'_a)}`. -/
def noisyZ_56d (Δ : ℕ → Fin (q + 1) → ℝ) (n : ℕ) (z : EuclideanSpace ℝ (Fin (K n))) : Fin (q + 1) → ℝ := fun a =>
  (quadForm ((P.S0_53x K x σ0sq n)⁻¹ * (Δ n a • P.rawDS_53x K x n a) * (P.S0_53x K x σ0sq n)⁻¹) z -
    ((P.S0_53x K x σ0sq n)⁻¹ * (Δ n a • P.rawDS_53x K x n a)).trace) / 2

/-- The parameter `(ϑ₀ + (Δ_av_a)_a, σ₀² + Δ_εv_ε)`. -/
def locθ_56d (Δ : ℕ → Fin (q + 1) → ℝ) (n : ℕ) (v : Fin (q + 1) → ℝ) : Fin q → ℝ := fun a => P.θ0 a + Δ n (Fin.castSucc a) * v (Fin.castSucc a)

/-- **Local asymptotic normality of the model for `(ϑ, σ_ε²)` with norming `Δ` and limit `Γ`**: for every bounded sequence `v_n`,
under the truth, `log dP_{(ϑ₀,σ₀²)+Δv_n}/dP_{(ϑ₀,σ₀²)} = v_nᵀZ_n − ½v_nᵀΓv_n + o_P(1)`, and `Z_n ⇒ N(0,Γ)`. The noise variance is
the coordinate `σ_ε²` itself. -/
def NoisyLAN_56d (Δ : ℕ → Fin (q + 1) → ℝ) (Γ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ) : Prop :=
  (∀ v : ℕ → Fin (q + 1) → ℝ, (∃ T, ∀ n, ‖v n‖ ≤ T) →
    AsymptoticStats.ConvP (fun n => multivariateGaussian 0 (P.noisySig_56d (x n) P.θ0 σ0sq)) (fun n z =>
      P.noisyLLR_56d σ0sq (x n) (P.locθ_56d Δ n (v n)) (σ0sq + Δ n (Fin.last q) * v n (Fin.last q)) z -
        (v n ⬝ᵥ P.noisyZ_56d K x σ0sq Δ n z - (v n ⬝ᵥ (Γ *ᵥ v n)) / 2))) ∧
  TendstoInDistribution (fun n z => (toLp 2 (P.noisyZ_56d K x σ0sq Δ n z) : EuclideanSpace ℝ (Fin (q + 1)))) atTop id
    (fun n => multivariateGaussian 0 (P.noisySig_56d (x n) P.θ0 σ0sq)) (multivariateGaussian 0 Γ)

section Transfer

variable (D : P1ScoreLocal.RetData (P1ScoreLocal'.toLocal P)) {R : ℝ} (hR : 0 < R)

local notation "Q" => P1ScoreLocal.RetData.extend D R hR

include D hR in
set_option maxHeartbeats 1000000 in
/-- LAN for the paper's family, from the conditions (V3) at the norming `Δ` (`noisy_lanAt_56d` on an extension). -/
theorem noisyLAN_of_56d (hσ : 0 < σ0sq) (hd : 1 ≤ d) {Dd : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded Dd)
    (hxD : ∀ n j, x n j ∈ Dd) (hK : ∀ᶠ n in atTop, 1 ≤ K n) (Δ : ℕ → Fin (q + 1) → ℝ) (hΔ : ∀ n a, 0 < Δ n a)
    (hΔ0 : ∀ a, Tendsto (fun n => Δ n a) atTop (𝓝 0))
    (hnJ : ∃ Cn : ℝ, ∀ᶠ n in atTop, ∀ j : Fin q, Δ n (Fin.castSucc j) ^ 2 * P.Jε_53x K n j ≤ Cn)
    (hnE : ∃ Cn : ℝ, ∀ᶠ n in atTop, Δ n (Fin.last q) ^ 2 * (K n : ℝ) ≤ Cn)
    {Γ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ} (hΓp : Γ.PosDef)
    (hΓ : Tendsto (fun n => P3norm (Δ n) (P.rawInfo_53x K x σ0sq n)) atTop (𝓝 Γ)) : P.NoisyLAN_56d K x σ0sq Δ Γ := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  have hU : (Q).U ∈ 𝓝 (Q).θ0 := D.W_open.mem_nhds D.θ0_mem
  set C := (Q).noisyCov K x Δ hΔ σ0sq hσ with hCdef
  have hS0 : ∀ n, C.Sig n 0 (Q).η0 = P.S0_53x K x σ0sq n := fun n => by
    have h1 : (fun ω => Real.exp ((Q).ℓ (Q).θ0 (Q).η0 ω)) = fun ω => Real.exp (P.ℓ P.θ0 P.η0 ω) :=
      funext fun ω => by rw [ext_ell0_53x P D hR]
    refine ((Q).noisyCov_Sig_zero K x σ0sq hσ Δ hΔ n).trans ?_
    simp only [P1ScoreFamily.S0, S0_53x, h1]
    rfl
  have hdS : ∀ n a, C.dSig n (Q).η0 a = P.rawDS_53x K x n a := fun n a => by
    refine ((Q).noisyCov_dSig K x σ0sq hσ Δ hΔ n a).trans ?_
    have h3 : (Q).rawDF a = P.rawDF_53x a := by
      unfold P1ScoreFamily.rawDF rawDF_53x
      split_ifs with h
      · rfl
      · funext ω; rw [ext_ell0_53x P D hR, ext_Dell0_53x P D hR]
    simp only [P1ScoreFamily.rawDS, rawDS_53x, h3]
    rfl
  have hinfo : ∀ n, C.covData.toExper.Γ n P.η0 = P3norm (Δ n) (P.rawInfo_53x K x σ0sq n) := fun n => by
    ext a b
    rw [P3norm_apply]
    show (((C.Sig n 0 (Q).η0))⁻¹ * (Δ n a • C.dSig n (Q).η0 a) * (C.Sig n 0 (Q).η0)⁻¹ * (Δ n b • C.dSig n (Q).η0 b)).trace / 2 = _
    rw [hS0, hdS, hdS]
    exact info_smul_56d _ _ _ _ _
  have hZ : ∀ n z, C.covData.toExper.Z n P.η0 z = P.noisyZ_56d K x σ0sq Δ n z := fun n z => by
    funext a
    show (quadForm ((C.Sig n 0 (Q).η0)⁻¹ * (Δ n a • C.dSig n (Q).η0 a) * (C.Sig n 0 (Q).η0)⁻¹) z -
      ((C.Sig n 0 (Q).η0)⁻¹ * (Δ n a • C.dSig n (Q).η0 a)).trace) / 2 = _
    rw [hS0, hdS]; rfl
  have hnJ' : ∃ Cn : ℝ, ∀ᶠ n in atTop, ∀ j : Fin q, Δ n (Fin.castSucc j) ^ 2 * (Q).Jε K n j ≤ Cn := by
    rw [Jε_ext_53x P K D hR]; exact hnJ
  have hΓ' : Tendsto (fun n => C.covData.toExper.Γ n P.η0) atTop (𝓝 Γ) := hΓ.congr fun n => (hinfo n).symm
  have hEig : EigBdd fun n => C.covData.toExper.Γ n P.η0 := by
    obtain ⟨c, C', hc, hcC⟩ := posDef_eigIn_56d hΓp
    exact MLEJets.NlBeta.eigBdd_of_tendsto_sub_55l (W := fun _ => Γ) hc (Eventually.of_forall fun _ => hcC)
      (by simpa using hΓ'.sub_const Γ)
  have hL := (Q).noisy_lanAt_56d K x Δ hΔ σ0sq hσ hU hD hxD hK hΔ0 hnJ' hnE
  have hLl := lanAt_lin_55l C (hΔ0 (Fin.last q)) (η := P.η0) hEig hL
  have hchart := noiseChart_P1_55i (Q) K x Δ hΔ σ0sq hσ
  have hLaw0 : ∀ n, C.Sig n 0 (Q).η0 = P.noisySig_56d (x n) P.θ0 σ0sq := hS0
  refine ⟨fun v hv => ?_, ?_⟩
  · -- the expansion
    have h1 := hLl v hv
    obtain ⟨T, hT⟩ := hv
    have hT0 : 0 ≤ T := (norm_nonneg _).trans (hT 0)
    -- the quadratic term
    have hq : Tendsto (fun n => (v n ⬝ᵥ (Γ *ᵥ v n)) / 2 - quad (C.covData.toExper.Γ n P.η0) (v n) / 2) atTop (𝓝 0) := by
      have hsum : Tendsto (fun n => (∑ a, ∑ b, |(Γ - C.covData.toExper.Γ n P.η0) a b|) * T ^ 2 / 2) atTop (𝓝 0) := by
        have h2 : Tendsto (fun n => Γ - C.covData.toExper.Γ n P.η0) atTop (𝓝 0) := by
          simpa using hΓ'.const_sub Γ
        have h3 : ∀ a b, Tendsto (fun n => |(Γ - C.covData.toExper.Γ n P.η0) a b|) atTop (𝓝 0) := fun a b => by
          simpa using (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 h2 a) b).abs
        have h4 : Tendsto (fun n => ∑ a, ∑ b, |(Γ - C.covData.toExper.Γ n P.η0) a b|) atTop (𝓝 0) := by
          simpa using tendsto_finsetSum Finset.univ fun a _ => tendsto_finsetSum Finset.univ fun b _ => h3 a b
        simpa using (h4.mul_const (T ^ 2)).div_const 2
      refine squeeze_zero_norm (fun n => ?_) hsum
      have e : (v n ⬝ᵥ (Γ *ᵥ v n)) / 2 - quad (C.covData.toExper.Γ n P.η0) (v n) / 2 =
          (∑ a, ∑ b, (Γ - C.covData.toExper.Γ n P.η0) a b * (v n a * v n b)) / 2 := by
        rw [← sub_div]; congr 1
        simp only [quad, dotProduct, Matrix.mulVec, Finset.mul_sum, ← Finset.sum_sub_distrib, Matrix.sub_apply]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      rw [e, Real.norm_eq_abs, abs_div, abs_two]
      refine div_le_div_of_nonneg_right ?_ (by norm_num)
      rw [Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
      rw [Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
      rw [abs_mul, abs_mul, sq]
      have ha := (norm_le_pi_norm (v n) a).trans (hT n)
      have hb := (norm_le_pi_norm (v n) b).trans (hT n)
      rw [Real.norm_eq_abs] at ha hb
      exact mul_le_mul_of_nonneg_left (mul_le_mul ha hb (abs_nonneg _) hT0) (abs_nonneg _)
    have hPb : Pb C.linExper_55i P.η0 = fun n => multivariateGaussian 0 (P.noisySig_56d (x n) P.θ0 σ0sq) := funext fun n => by
      show multivariateGaussian 0 (C.Sig n (toLp 2 (P1ScoreFamily.noisyLinG C.Δ C.σ0sq n 0)) (Q).η0) = _
      rw [P1ScoreFamily.noisyLinG_zero, ← hLaw0]; rfl
    have h2 : AsymptoticStats.ConvP (Pb C.linExper_55i P.η0) (fun n z =>
      (C.linExper_55i.L n (v n) P.η0 z - C.linExper_55i.L n 0 P.η0 z) -
        (v n ⬝ᵥ C.linExper_55i.Z n P.η0 z - quad (C.linExper_55i.Γ n P.η0) (v n) / 2)) := h1
    rw [hPb] at h2
    have h3 := h2.add (AsymptoticStats.ConvP.of_tendsto (P := fun n => multivariateGaussian 0 (P.noisySig_56d (x n) P.θ0 σ0sq)) hq)
    -- for large `n` the parameter lies in the neighbourhood and the noise variance is positive
    have hprod : ∀ a, Tendsto (fun n => Δ n a * v n a) atTop (𝓝 0) := fun a => by
      refine squeeze_zero_norm (fun n => ?_) (by simpa using (hΔ0 a).mul_const T)
      rw [norm_mul, Real.norm_of_nonneg (hΔ n _).le]
      exact mul_le_mul_of_nonneg_left ((norm_le_pi_norm (v n) _).trans (hT n)) (hΔ n _).le
    have hev : ∀ᶠ n in atTop, P.locθ_56d Δ n (v n) ∈ D.W ∧ 0 < σ0sq + Δ n (Fin.last q) * v n (Fin.last q) := by
      have h4 : Tendsto (fun n => P.locθ_56d Δ n (v n)) atTop (𝓝 P.θ0) :=
        tendsto_pi_nhds.2 fun a => by simpa [locθ_56d] using (hprod (Fin.castSucc a)).const_add (P.θ0 a)
      have h6 : Tendsto (fun n => σ0sq + Δ n (Fin.last q) * v n (Fin.last q)) atTop (𝓝 σ0sq) := by
        simpa using (hprod (Fin.last q)).const_add σ0sq
      exact (h4.eventually (D.W_open.mem_nhds D.θ0_mem)).and (h6.eventually (lt_mem_nhds hσ))
    refine h3.congr_abs (hev.mono fun n hn => Eventually.of_forall fun z => ?_)
    have hSig : C.Sig n (toLp 2 (P1ScoreFamily.noisyLinG C.Δ C.σ0sq n (v n))) (Q).η0 =
        P.noisySig_56d (x n) (P.locθ_56d Δ n (v n)) (σ0sq + Δ n (Fin.last q) * v n (Fin.last q)) := by
      show specCov volume (C.x n) (C.F n (toLp 2 (P1ScoreFamily.noisyLinG C.Δ C.σ0sq n (v n))) (Q).η0) +
        C.nv n (toLp 2 (P1ScoreFamily.noisyLinG C.Δ C.σ0sq n (v n))) • 1 = _
      rw [hchart.nv_eq, hchart.F_jet n (toLp 2 (P1ScoreFamily.noisyLinG C.Δ C.σ0sq n (v n))) (toLp 2 (v n)) (Q).η0
        (fun j => P1ScoreFamily.noisyLinG_castSucc C.Δ C.σ0sq n (v n) j)]
      have e1 : C.F n (toLp 2 (v n)) (Q).η0 = fun ω => Real.exp (P.ℓ (P.locθ_56d Δ n (v n)) P.η0 ω) := funext fun ω =>
        congrArg Real.exp (D.ℓe_eq R hR hn.1 ⟨P.η0_mem, mem_ball_self hR⟩ ω)
      rw [e1]
      unfold noisySig_56d
      congr 2
      exact P1ScoreFamily.noisyLinG_noise C.Δ C.σ0sq_pos (C.Δ_pos n _) hn.2
    have hL0' : C.linExper_55i.L n 0 P.η0 z = 0 := by
      have hL0 : C.linExper_55i.L n 0 P.η0 z =
          Real.log (mvGaussianPDFReal (C.Sig n 0 (Q).η0) z / mvGaussianPDFReal (C.Sig n 0 (Q).η0) z) := by
        show C.covData.logLik n (P1ScoreFamily.noisyLinG C.Δ C.σ0sq n 0) (Q).η0 z = _
        rw [P1ScoreFamily.noisyLinG_zero]; rfl
      rw [hL0]
      by_cases h0 : mvGaussianPDFReal (C.Sig n 0 (Q).η0) z = 0
      · rw [h0]; simp
      · rw [div_self h0, Real.log_one]
    have hLv : C.linExper_55i.L n (v n) P.η0 z =
        P.noisyLLR_56d σ0sq (x n) (P.locθ_56d Δ n (v n)) (σ0sq + Δ n (Fin.last q) * v n (Fin.last q)) z := by
      show Real.log (mvGaussianPDFReal (C.Sig n (toLp 2 (P1ScoreFamily.noisyLinG C.Δ C.σ0sq n (v n))) (Q).η0) z /
        mvGaussianPDFReal (C.Sig n 0 (Q).η0) z) = _
      rw [hSig, hLaw0]; rfl
    have hZ' : C.linExper_55i.Z n P.η0 z = P.noisyZ_56d K x σ0sq Δ n z := hZ n z
    have hG' : C.linExper_55i.Γ n P.η0 = C.covData.toExper.Γ n P.η0 := rfl
    rw [hL0', hLv, hZ', hG']
    congr 1; ring
  · -- the limit law of the score
    set A := P2Atoms.triv (q + 1) r K
    set M := C.toModel A with hM
    have hcov := (C.isCovModel A).toP2IsCovAt
    have hlan := (Q).noisy_lan K x Δ hΔ σ0sq hσ A hU hD hxD hK hΔ0 hnJ' hnE
    have hGn : Tendsto (fun n => M.Γn n M.η0) atTop (𝓝 Γ) := by
      refine hΓ'.congr fun n => ?_
      rw [(C.isCovModel A).Γn_eq_info n M.η0]; rfl
    have h1 := hlan.2 id Γ strictMono_id hGn
    set f : ∀ n, (Fin (K n) → ℝ) → EuclideanSpace ℝ (Fin (q + 1)) := fun n y => toLp 2 (P.noisyZ_56d K x σ0sq Δ n (toLp 2 y)) with hf
    have hfm : ∀ n, Measurable (f n) := fun n => by
      refine (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.2 fun a => ?_)
      exact (((continuous_quadForm _).comp (PiLp.continuous_toLp 2 _)).measurable.sub_const _).div_const 2
    have h2 : ∀ n, M.Z n M.η0 =ᵐ[M.QM M.η0] fun ω => f n (M.data n ω) := fun n => by
      refine (hcov.score_eq n).trans (Eventually.of_forall fun ω => ?_)
      simp only [hf]
      congr 1; funext a
      show Δ n a * ((quadForm ((C.Sig n 0 (Q).η0)⁻¹ * C.dSig n (Q).η0 a * (C.Sig n 0 (Q).η0)⁻¹) _ -
        ((C.Sig n 0 (Q).η0)⁻¹ * C.dSig n (Q).η0 a).trace) / 2) = _
      rw [hS0, hdS]
      exact score_smul_56d _ _ _ _
    have h3 := tendstoInDistribution_congr_ae h2 h1
    refine tid_of_map_eq_56d h3 (fun n => ((hfm n).comp (WithLp.measurable_ofLp 2 _)).aemeasurable) fun n => ?_
    have h4 : (M.QM M.η0).map (M.data n) = (multivariateGaussian 0 (P.noisySig_56d (x n) P.θ0 σ0sq)).map WithLp.ofLp := by
      have h5 := M.Q_data n M.η0
      have h6 := hcov.Pn_eq n 0
      rw [← hLaw0]; exact h5.trans h6
    show (multivariateGaussian 0 (P.noisySig_56d (x n) P.θ0 σ0sq)).map (f n ∘ WithLp.ofLp) = (M.QM M.η0).map (f n ∘ M.data n)
    rw [← Measure.map_map (hfm n) (WithLp.measurable_ofLp 2 _), ← h4]
    exact AEMeasurable.map_map_of_aemeasurable (hfm n).aemeasurable (hcov.data_meas n)

end Transfer

end P1ScoreLocal'

end MLEJets.Bridge
end
