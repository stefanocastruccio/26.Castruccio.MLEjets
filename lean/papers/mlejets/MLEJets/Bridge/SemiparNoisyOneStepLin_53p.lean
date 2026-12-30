import MLEJets.Bridge.NoiseLinOneStep_53p
import MLEJets.Bridge.SemiparNoisyOneStepWorking_52q

/-!
# `thm:semipar` branches (ii), (iii): the PAPER's one-step estimator of the working family
(review 53l, D4, one-step part)

The 52q one-step of the working experiment (`semipar_noisy_onestep_working_{ii,iii}_52q`) is a Fisher-scoring step
in the logarithmic noise chart. Here the paper's estimator is used instead (`thm:efficiency`(b)). Its pilot `ṽ`, its
score and its information are all in the paper's local coordinate `Δₙ⁻¹(ϑ − ϑ₀)`, with the noise variance linear:

`T^lin = ṽ + Î_lin⁻¹ sc_lin(ṽ,η*)`, `sc_lin(ṽ,η*) = k(ṽ)⁻¹ ⊙ scₙ(noisyLinG ṽ, η*)` (`oneStepLin_53p`).

The second formula is the chain rule for `v ↦ ℓₙ(noisyLinG v)`: `noisyLinG_add_single_castSucc_53p` covers the jet
coordinates and `hasDerivAt_linG_ray_53p` the noise coordinate. Hypotheses, in the paper's coordinate:
* the pilot `ṽ` is `O_P(1)` under `P⋆`;
* `Î_lin` is admissible for the information in that coordinate, `I_lin(ṽ) = diag(k)⁻¹Iₙ(noisyLinG ṽ,η*)diag(k)⁻¹`.

* **`semipar_noisy_onestep_working_lin_ii_53p`**, **`semipar_noisy_onestep_working_lin_iii_53p`**: under `P⋆`,
  `T^lin = Γₙ⁻¹Zₙ + o_P(1)`, with the working `Γₙ`, `Zₙ`.

Proof sketch:
1. apply the 52q theorem to the log-chart one-step with pilot `noisyLinG ṽ` and `Î = diag(k)Î_lin diag(k)`
   (`bddP_noisyLinG_53p`, `convP_admissible_lin_53p`);
2. note that this one-step is `noisyLinG ṽ + k⁻¹ ⊙ δv`, `δv = Î_lin⁻¹ sc_lin` (`inv_diag_conj_mulVec_53p`);
3. conclude with `convP_onestep_lin_53p`.

No `sorry`, no `axiom`.
-/

set_option autoImplicit false

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton Metric Set
open GaussianLean.L2Noisy GaussianLean.L2Compression GaussianLean.L2CosSin GaussianLean.Skeleton.LK
open MLEJets.NlMass GaussianLean.R1 GaussianLean.Taper MLEJets.Part1Lower Module ProbabilityTheory

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

lemma measurable_noisyLinG_53p {q : ℕ} (Δ : ℕ → Fin (q + 1) → ℝ) (σ0sq : ℝ) (n : ℕ) :
    Measurable (P1ScoreFamily.noisyLinG Δ σ0sq n) := by
  refine measurable_pi_iff.2 fun i => ?_
  by_cases hi : i = Fin.last q
  · subst hi
    simp only [P1ScoreFamily.noisyLinG_last]
    fun_prop
  · simp only [P1ScoreFamily.noisyLinG, Function.update_of_ne hi]
    exact measurable_pi_apply i

lemma measurable_kLin_53p {q : ℕ} (Δ : ℕ → Fin (q + 1) → ℝ) (σ0sq : ℝ) (n : ℕ) (a : Fin (q + 1)) :
    Measurable fun v : Fin (q + 1) → ℝ => kLin_53p Δ σ0sq n v a := by
  by_cases ha : a = Fin.last q
  · subst ha
    simp only [kLin_last_53p]
    exact measurable_const.add (measurable_const.mul (measurable_pi_apply _))
  · simp only [kLin_53p, Function.update_of_ne ha]
    exact measurable_const

/-- The paper's one-step, on the good event, is the log-chart one-step with `Î = diag(k)Î_lin diag(k)`:
`noisyLinG ṽ + (diag(k)Î_lin diag(k))⁻¹ g = noisyLinG ṽ + k⁻¹ ⊙ Î_lin⁻¹(k⁻¹ ⊙ g)`. -/
lemma onestep_conj_eq_53p {q : ℕ} (Δ : ℕ → Fin (q + 1) → ℝ) {σ0sq : ℝ} (hσ : 0 < σ0sq) (n : ℕ)
    (hΔ : 0 < Δ n (Fin.last q)) (v : Fin (q + 1) → ℝ) (hv : Δ n (Fin.last q) / σ0sq * ‖v‖ ≤ 1 / 2)
    (M : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ) (g : Fin (q + 1) → ℝ) :
    P1ScoreFamily.noisyLinG Δ σ0sq n v +
        (Matrix.diagonal (kLin_53p Δ σ0sq n v) * M * Matrix.diagonal (kLin_53p Δ σ0sq n v))⁻¹ *ᵥ g =
      P1ScoreFamily.noisyLinG Δ σ0sq n v +
        fun a => (kLin_53p Δ σ0sq n v a)⁻¹ * (M⁻¹ *ᵥ fun b => (kLin_53p Δ σ0sq n v b)⁻¹ * g b) a := by
  have hs := div_pos hΔ hσ
  have hvl : |v (Fin.last q)| ≤ ‖v‖ := by
    have := norm_le_pi_norm v (Fin.last q); rwa [Real.norm_eq_abs] at this
  have hsv : |Δ n (Fin.last q) / σ0sq * v (Fin.last q)| ≤ 1 / 2 := by
    rw [abs_mul, abs_of_pos hs]; exact (mul_le_mul_of_nonneg_left hvl hs.le).trans hv
  have hk0 : 0 < 1 + Δ n (Fin.last q) / σ0sq * v (Fin.last q) := by linarith [(abs_le.1 hsv).1]
  rw [inv_diag_conj_mulVec_53p _ (kLin_ne_zero_53p Δ σ0sq n v hk0) M g]

namespace P1ScoreFamily

variable {q r d : ℕ} (P : P1ScoreFamily q (P2Vec r) d) (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
  (σ0sq : ℝ) (hσ : 0 < σ0sq)

local notation "E" => EuclideanSpace ℝ (Fin d)

variable {r' : ℕ} (A : AugCoord (P2Vec r) (P2Vec r')) (hs : HStar d P.γ')

local notation "PA" => P.augN A hs

local notation "ΔA" => P1ScoreFamily.natΔ (P.augN A hs) K x σ0sq

local notation "Δw" => P1ScoreFamily.natΔ P K x σ0sq

local notation "CA" => P1ScoreFamily.noisyCov (P.augN A hs) K x (P1ScoreFamily.natΔ (P.augN A hs) K x σ0sq)
  (P1ScoreFamily.natΔ_pos (P.augN A hs) K x σ0sq) σ0sq hσ

local notation "Cw" => P1ScoreFamily.noisyCov P K x (P1ScoreFamily.natΔ P K x σ0sq)
  (P1ScoreFamily.natΔ_pos P K x σ0sq) σ0sq hσ

/-- The generic last step for (ii) and (iii): from the 52q one-step conclusion for the conjugated log-chart
one-step to the paper's one-step. -/
theorem onestep_lin_of_log_53p (hd : 1 ≤ d) {D : Set E} (hD : Bornology.IsBounded D) (hxD : ∀ n j, x n j ∈ D)
    (hK : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop) {ηs : P2Vec r}
    {Tl : ∀ n, EuclideanSpace ℝ (Fin (K n)) → Fin (q + 1) → ℝ}
    (hT : AsymptoticStats.BddP (Pb (CA).covData.toExper (PA).η0) (fun n ω => ‖Tl n ω‖))
    {Il : ∀ n, EuclideanSpace ℝ (Fin (K n)) → Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ}
    {W : ∀ n, EuclideanSpace ℝ (Fin (K n)) → Fin (q + 1) → ℝ}
    (hcen : AsymptoticStats.ConvP (Pb (CA).covData.toExper (PA).η0) (fun n (ω : EuclideanSpace ℝ (Fin (K n))) =>
      ‖((Cw).covData.toExper.Γ n P.η0)⁻¹ *ᵥ (Cw).covData.toExper.Z n P.η0 ω - W n ω‖))
    (hW : AsymptoticStats.BddP (Pb (CA).covData.toExper (PA).η0) (fun n ω => ‖W n ω‖))
    (hlog : AsymptoticStats.ConvP (Pb (CA).covData.toExper (PA).η0) (fun n (ω : EuclideanSpace ℝ (Fin (K n))) =>
      ‖oneStepEst (Cw).covData.toExper.sc
        (fun n ω => Matrix.diagonal (kLin_53p (Δw) σ0sq n (Tl n ω)) * Il n ω *
          Matrix.diagonal (kLin_53p (Δw) σ0sq n (Tl n ω)))
        (fun n ω => noisyLinG (Δw) σ0sq n (Tl n ω)) ηs n ω -
        ((Cw).covData.toExper.Γ n P.η0)⁻¹ *ᵥ (Cw).covData.toExper.Z n P.η0 ω‖)) :
    AsymptoticStats.ConvP (Pb (CA).covData.toExper (PA).η0) (fun n (ω : EuclideanSpace ℝ (Fin (K n))) =>
      ‖oneStepLin_53p (Δw) σ0sq n (Tl n ω) (Il n ω)
          ((Cw).covData.toExper.sc n (noisyLinG (Δw) σ0sq n (Tl n ω)) ηs ω) -
        ((Cw).covData.toExper.Γ n P.η0)⁻¹ *ᵥ (Cw).covData.toExper.Z n P.η0 ω‖) := by
  have hΔ0 := P.natΔ_last_tendsto_53p K x σ0sq hσ hd hD hxD hK
  exact convP_onestep_lin_53p (Δw) hσ (fun n => P.natΔ_pos K x σ0sq n (Fin.last q)) hΔ0 hT
    (fun n ω hv => onestep_conj_eq_53p (Δw) hσ n (P.natΔ_pos K x σ0sq n (Fin.last q)) (Tl n ω) hv _ _) hlog hcen hW

set_option maxHeartbeats 1600000 in
include hσ in
/-- **`thm:semipar`(c), branch (ii): the paper's one-step estimator of the working family**, nuisance held at
`η* ∈ H'`. The pilot `ṽ` is in the paper's coordinate (noise variance linear) and is `O_P(1)` under `P⋆`. `Î_lin`
is admissible for the information in that coordinate, `diag(k)⁻¹Iₙ(noisyLinG ṽ,η*)diag(k)⁻¹`. Conclusion:
`T^lin = ṽ + Î_lin⁻¹sc_lin(ṽ,η*) = Γₙ⁻¹Zₙ + o_P(1)` under `P⋆` (working `Γₙ`, `Zₙ`). Hypotheses otherwise those of
`semipar_noisy_onestep_working_ii_52q`. -/
theorem semipar_noisy_onestep_working_lin_ii_53p (hU : P.U ∈ 𝓝 P.θ0) (hd : 1 ≤ d) (hγd : ∀ j, 2 * P.γ j ≤ d)
    {D : Set E} (hK : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop)
    (hD : Bornology.IsBounded D) (hxD : ∀ n j, x n j ∈ D) (hjet : P.InfoEpsJet K x σ0sq)
    {ηs : P2Vec r} (hηs : ηs ∈ P.H') (hD2c : ∀ a ω, ContinuousOn (fun θ => P.D2ℓ a θ ηs ω) P.U)
    {Tl : ∀ n, EuclideanSpace ℝ (Fin (K n)) → Fin (q + 1) → ℝ} (hTm : ∀ n, Measurable (Tl n))
    (hT : AsymptoticStats.BddP (Pb (CA).covData.toExper (PA).η0) (fun n ω => ‖Tl n ω‖))
    {Il : ∀ n, EuclideanSpace ℝ (Fin (K n)) → Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ}
    (hIm : ∀ n i j, Measurable fun ω => Il n ω i j)
    (hadm : ∀ i j, AsymptoticStats.ConvP (Pb (CA).covData.toExper (PA).η0)
      (fun n (ω : EuclideanSpace ℝ (Fin (K n))) => Il n ω i j -
        (kLin_53p (Δw) σ0sq n (Tl n ω) i)⁻¹ * (Cw).covData.toExper.I n (noisyLinG (Δw) σ0sq n (Tl n ω)) ηs i j *
          (kLin_53p (Δw) σ0sq n (Tl n ω) j)⁻¹)) :
    AsymptoticStats.ConvP (Pb (CA).covData.toExper (PA).η0) (fun n (ω : EuclideanSpace ℝ (Fin (K n))) =>
      ‖oneStepLin_53p (Δw) σ0sq n (Tl n ω) (Il n ω)
          ((Cw).covData.toExper.sc n (noisyLinG (Δw) σ0sq n (Tl n ω)) ηs ω) -
        ((Cw).covData.toExper.Γ n P.η0)⁻¹ *ᵥ (Cw).covData.toExper.Z n P.η0 ω‖) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  have hΔ0 := P.natΔ_last_tendsto_53p K x σ0sq hσ hd hD hxD hK
  have hΔp : ∀ n, 0 < (Δw) n (Fin.last q) := fun n => P.natΔ_pos K x σ0sq n (Fin.last q)
  have hTw := bddP_noisyLinG_53p (Δw) hσ hΔp hΔ0 hT
  have hadm' := convP_admissible_lin_53p (Δw) hσ hΔp hΔ0 hT hadm
  have hIm' : ∀ n i j, Measurable fun ω => (Matrix.diagonal (kLin_53p (Δw) σ0sq n (Tl n ω)) * Il n ω *
      Matrix.diagonal (kLin_53p (Δw) σ0sq n (Tl n ω))) i j := fun n i j => by
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal]
    exact (((measurable_kLin_53p _ _ n i).comp (hTm n)).mul (hIm n i j)).mul
      ((measurable_kLin_53p _ _ n j).comp (hTm n))
  obtain ⟨-, hlog⟩ := P.semipar_noisy_onestep_working_ii_52q K x σ0sq hσ A hs hU hd hγd hK hD hxD hjet hηs hD2c
    (fun n => (measurable_noisyLinG_53p _ _ n).comp (hTm n)) hTw hIm' hadm'
  have hjet' := P.jetInfoLower_of_infoEpsJet hK hγd hjet
  have hjetA := P.augN_jetInfoLower_of_c1_52f K x σ0sq hσ A hs hU hd hγd hD hxD hK hjet'
  have hEigA := (PA).noisy_eigBdd_eta_IE1_52b K x σ0sq hσ hd hγd hK hjetA hD hxD (PA).η0_mem hjetA
  have hBA := bddP_inv_score_52l (CA).covData hEigA
  have hcen := P.working_centre_52q K x σ0sq hσ A hs hU hd hγd hK hD hxD hjet' hjetA
  exact P.onestep_lin_of_log_53p K x σ0sq hσ A hs hd hD hxD hK hT hcen hBA hlog

set_option maxHeartbeats 1600000 in
include hσ in
/-- **`thm:semipar`(c), branch (iii): the paper's one-step estimator of the working family** (designs without large
gaps, `ass:nlnondeg` at the truth): the conclusion of `semipar_noisy_onestep_working_lin_ii_53p`. Hypotheses
otherwise those of `semipar_noisy_onestep_working_iii_52q`. -/
theorem semipar_noisy_onestep_working_lin_iii_53p (hU : P.U ∈ 𝓝 P.θ0) (hd : 1 ≤ d) (hγd : ∀ j, 2 * P.γ j ≤ d)
    (hnd : P.NlNondegAt P.η0) {D : Set E} (hD : Bornology.IsBounded D) (hQ : QuasiUnifK2 D K x)
    (hK : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop)
    {ηs : P2Vec r} (hηs : ηs ∈ P.H') (hD2c : ∀ a ω, ContinuousOn (fun θ => P.D2ℓ a θ ηs ω) P.U)
    {Tl : ∀ n, EuclideanSpace ℝ (Fin (K n)) → Fin (q + 1) → ℝ} (hTm : ∀ n, Measurable (Tl n))
    (hT : AsymptoticStats.BddP (Pb (CA).covData.toExper (PA).η0) (fun n ω => ‖Tl n ω‖))
    {Il : ∀ n, EuclideanSpace ℝ (Fin (K n)) → Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ}
    (hIm : ∀ n i j, Measurable fun ω => Il n ω i j)
    (hadm : ∀ i j, AsymptoticStats.ConvP (Pb (CA).covData.toExper (PA).η0)
      (fun n (ω : EuclideanSpace ℝ (Fin (K n))) => Il n ω i j -
        (kLin_53p (Δw) σ0sq n (Tl n ω) i)⁻¹ * (Cw).covData.toExper.I n (noisyLinG (Δw) σ0sq n (Tl n ω)) ηs i j *
          (kLin_53p (Δw) σ0sq n (Tl n ω) j)⁻¹)) :
    AsymptoticStats.ConvP (Pb (CA).covData.toExper (PA).η0) (fun n (ω : EuclideanSpace ℝ (Fin (K n))) =>
      ‖oneStepLin_53p (Δw) σ0sq n (Tl n ω) (Il n ω)
          ((Cw).covData.toExper.sc n (noisyLinG (Δw) σ0sq n (Tl n ω)) ηs ω) -
        ((Cw).covData.toExper.Γ n P.η0)⁻¹ *ᵥ (Cw).covData.toExper.Z n P.η0 ω‖) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  have hΔ0 := P.natΔ_last_tendsto_53p K x σ0sq hσ hd hD hQ.1 hK
  have hΔp : ∀ n, 0 < (Δw) n (Fin.last q) := fun n => P.natΔ_pos K x σ0sq n (Fin.last q)
  have hTw := bddP_noisyLinG_53p (Δw) hσ hΔp hΔ0 hT
  have hadm' := convP_admissible_lin_53p (Δw) hσ hΔp hΔ0 hT hadm
  have hIm' : ∀ n i j, Measurable fun ω => (Matrix.diagonal (kLin_53p (Δw) σ0sq n (Tl n ω)) * Il n ω *
      Matrix.diagonal (kLin_53p (Δw) σ0sq n (Tl n ω))) i j := fun n i j => by
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal]
    exact (((measurable_kLin_53p _ _ n i).comp (hTm n)).mul (hIm n i j)).mul
      ((measurable_kLin_53p _ _ n j).comp (hTm n))
  obtain ⟨-, hlog⟩ := P.semipar_noisy_onestep_working_iii_52q K x σ0sq hσ A hs hU hd hγd hnd hD hQ hK hηs hD2c
    (fun n => (measurable_noisyLinG_53p _ _ n).comp (hTm n)) hTw hIm' hadm'
  have hjet' : P.JetInfoLower K x σ0sq := by
    obtain ⟨-, D₂, hDi, Ch, hfill⟩ := hQ
    obtain ⟨a, b, c, e, f⟩ := hnd
    exact P.rawInfo_jet_lower_rep K x σ0sq hσ hd hγd a b c e f hDi hK hfill
  have hjetA := P.augN_jetInfoLower_52f K x σ0sq hσ A hs hd hγd hnd hQ hK
  have hEigA := (PA).noisy_eigBdd_eta_IE1_52b K x σ0sq hσ hd hγd hK hjetA hD hQ.1 (PA).η0_mem hjetA
  have hBA := bddP_inv_score_52l (CA).covData hEigA
  have hcen := P.working_centre_52q K x σ0sq hσ A hs hU hd hγd hK hD hQ.1 hjet' hjetA
  exact P.onestep_lin_of_log_53p K x σ0sq hσ A hs hd hD hQ.1 hK hT hcen hBA hlog

end P1ScoreFamily

end

end MLEJets.Bridge
