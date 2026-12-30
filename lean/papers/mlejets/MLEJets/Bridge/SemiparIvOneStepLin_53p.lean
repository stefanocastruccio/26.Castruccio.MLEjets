import MLEJets.Bridge.SemiparIvLin_53p
import MLEJets.Bridge.SemiparNoisyOneStepLin_53p

/-!
# `thm:semipar` branch (iv)(c): the PAPER's one-step estimator, nuisance at any `η* ∈ H`

The one-step of `semipar_iv_onestep_star_J_53p` is a Fisher-scoring step in the logarithmic noise chart. Here the
paper's estimator (`thm:efficiency`(b)) is used: pilot `ṽ`, score and information all in the paper's local
coordinate `Δₙ⁻¹(ϑ − ϑ₀)`, with the noise variance linear. Then

`T^lin = ṽ + (ΔÎ_linΔ)⁻¹ sc_lin(ṽ,η*)` (`oneStepLinP_53p`).

Here `sc_lin(ṽ,η*) = k(ṽ)⁻¹ ⊙ scₙ(noisyLinG ṽ, η*)` is the score of `v ↦ Lₙ(noisyLinG v, η*)`; this is the chain
rule, `hasDerivAt_linG_ray_53p`. `Î_lin` approximates the raw information in the paper's coordinate,
`diag(k)⁻¹Iₙ(noisyLinG ṽ,η*)diag(k)⁻¹`. The paper's estimator has no guard.

* **`semipar_iv_onestep_star_lin_J_53p`** (general jets, `ass:infoeps` of the working family as input) and
  **`semipar_iv_onestep_star_lin_53p`** (`(τ,β)` jets). Assume, under `f_⋆`: the pilot `ṽ` is `O_P(1)`, `Î_lin`
  is admissible in the paper's coordinate, and both are stage statistics. Then, under `f_⋆`:
  1. `T^lin = Γₙ⁻¹Zₙ + o_P(1)`;
  2. `T^lin = Γₙ⁻¹Z⋆ₙ + o_P(1)`;
  3. for measurable `T^lin`, `T^lin ⇒ N(0,Γ⁻¹)` along every subsequence with the working `Γₙ → Γ ≻ 0`.

Route:
1. the log-chart one-step with pilot `noisyLinG ṽ`, `Î = diag(k)Î_lin diag(k)` and `𝒰ₙ = ℝ^{q+1}` (so the only
   guard is `det Î ≠ 0`) expands, by `semipar_iv_onestep_star_J_53p`;
2. it equals `noisyLinG ṽ + k⁻¹ ⊙ δv`, `δv = (ΔÎ_linΔ)⁻¹sc_lin`, also when `det Î = 0` (both inverses then vanish);
3. `convP_onestep_lin_53p` gives the expansion of `T^lin = ṽ + δv`;
4. `star_of_working_53l` and `law_of_star_53l` give the other two clauses.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBeta

open MeasureTheory Filter Topology Set Metric GaussianLean GaussianLean.Taper GaussianLean.Skeleton MLEJets.Bridge
open GaussianLean.L2Compression GaussianLean.L2Noisy ProbabilityTheory
open MLEJets.Bridge.SemiparGrid52e (augJ augP augL augSet augP_J augL_J augJ_mem_augSet)
open scoped ENNReal Matrix

variable {d : ℕ}

/-- **The paper's one-step estimator** (`P2Vec` form): pilot `v` in the paper's coordinate, RAW information estimate
`Ilin`, log-chart score `g` at `noisyLinG v`: `v + (ΔIlinΔ)⁻¹(k(v)⁻¹ ⊙ g)`. -/
def oneStepLinP_53p {q : ℕ} (Δ : ℕ → Fin (q + 1) → ℝ) (σ0sq : ℝ) (n : ℕ) (v : P2Vec (q + 1))
    (Ilin : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ) (g : P2Vec (q + 1)) : P2Vec (q + 1) :=
  WithLp.toLp 2 (oneStepLin_53p Δ σ0sq n (WithLp.ofLp v) (P2norm (Δ n) Ilin) (WithLp.ofLp g))

/-- The pilot in the model coordinate. -/
def linGP_53p {q : ℕ} (Δ : ℕ → Fin (q + 1) → ℝ) (σ0sq : ℝ) (n : ℕ) (v : P2Vec (q + 1)) : P2Vec (q + 1) :=
  WithLp.toLp 2 (P1ScoreFamily.noisyLinG Δ σ0sq n (WithLp.ofLp v))

lemma P2norm_conj_53p {q : ℕ} (δ k : Fin q → ℝ) (A : Matrix (Fin q) (Fin q) ℝ) :
    P2norm δ (Matrix.diagonal k * A * Matrix.diagonal k) = Matrix.diagonal k * P2norm δ A * Matrix.diagonal k := by
  ext i j
  simp only [P2norm_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
  ring

lemma ofLp_add_P2act_53p {q : ℕ} (u g : P2Vec q) (M : Matrix (Fin q) (Fin q) ℝ) :
    WithLp.ofLp (u + P2act M g) = WithLp.ofLp u + M *ᵥ WithLp.ofLp g := by
  ext i
  simp [P2act_apply, Matrix.mulVec, dotProduct]

namespace NlBetaFamily

variable {q r : ℕ} (P : NlBetaFamily q r d)
  (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (σ0sq : ℝ) (hσ : 0 < σ0sq)

variable {γ' : ℝ} (hs : HStar d γ') (hγ : 0 ≤ γ')

/-- The model's score at a data-dependent parameter is a stage statistic when the parameter is. -/
lemma score_stage_53p (A : P2Atoms (q + 1) r K) (Δ : ℕ → Fin (q + 1) → ℝ) (hΔ : ∀ n a, 0 < Δ n a)
    {u : ℕ → (∀ n, Fin (K n) → ℝ) → P2Vec (q + 1)}
    (hu : (P.noisyCov L K xd Δ hΔ σ0sq hσ).toGauss.IsStageStat u) (η : P2Vec r) :
    (P.noisyCov L K xd Δ hΔ σ0sq hσ).toGauss.IsStageStat
      (fun n ω => ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).score n (u n ω) η ω) := fun n ω ω' h => by
  show WithLp.toLp 2 (fun a => deriv (fun t : ℝ => (P.noisyCov L K xd Δ hΔ σ0sq hσ).toGauss.logLikY n
      (u n ω + t • EuclideanSpace.single a 1) η (WithLp.toLp 2 (ω n))) 0) =
    WithLp.toLp 2 (fun a => deriv (fun t : ℝ => (P.noisyCov L K xd Δ hΔ σ0sq hσ).toGauss.logLikY n
      (u n ω' + t • EuclideanSpace.single a 1) η (WithLp.toLp 2 (ω' n))) 0)
  rw [hu n ω ω' h, h]

set_option maxHeartbeats 3200000 in
/-- **`thm:semipar`(iv)(c), the PAPER's one-step estimator of the working family, nuisance held at ANY `η* ∈ H`,
under `f_⋆`, general jets**. The pilot `ṽ` is in the paper's coordinate (noise variance linear), and `Î_lin` is the
raw information estimate in that coordinate. Assume, under `f_⋆`, that `ṽ` is `O_P(1)` and that `Î_lin` is
admissible for `diag(k)⁻¹Iₙ(noisyLinG ṽ,η*)diag(k)⁻¹`; both are stage statistics. Then, under `f_⋆`:
1. `T^lin = Γₙ⁻¹Zₙ + o_P(1)`;
2. `T^lin = Γₙ⁻¹Z⋆ₙ + o_P(1)`;
3. for measurable `T^lin`, `T^lin ⇒ N(0,Γ⁻¹)` along every subsequence with the working `Γₙ → Γ ≻ 0`. -/
theorem semipar_iv_onestep_star_lin_J_53p
    (D2ℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ))
    {Θ Θ' : Set (Fin q → ℝ)} {H H' : Set (P2Vec r)} {βlo βhi : ℝ}
    {γ : Fin q → ℝ} {c C : ℝ} (h : P.NlBetaAss_52m Θ Θ' H H' βlo βhi γ γ' D2ℓ c C)
    {Cg : ℝ} (hCg : 0 ≤ Cg)
    (hg : ∀ ω : EuclideanSpace ℝ (Fin d), ∃ G : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ, HasFDerivAt hs.h G ω ∧
      ‖G‖ ≤ Cg * (GaussianLean.R1.wP γ' ω * (1 + ‖ω‖)⁻¹))
    (hLn : ∀ n, L n = Lsc P.β0 (K n)) (hK : Tendsto K atTop atTop)
    (hIE : P.NlBetaInfoEps_52u L K xd σ0sq (fun j => GaussianLean.R1.wP (γ j)))
    (A0 : P2Atoms (q + 1) (r + 1) K) (Aw : P2Atoms (q + 1) r K) (hd : 1 ≤ d)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hxD : ∀ n j, xd n j ∈ D)
    (ηs : P2Vec r) (hηs : ηs ∈ H)
    (vt : ℕ → (∀ n, Fin (K n) → ℝ) → P2Vec (q + 1))
    (Il : ℕ → (∀ n, Fin (K n) → ℝ) → Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ)
    (hvs : (P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toGauss.IsStageStat vt)
    (hIs : (P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toGauss.IsStageStat Il)
    (hvt : P2OP (P.starLaw_53l hs hγ L K xd σ0sq hσ (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq)) vt)
    (hadm : ∀ i j, TendstoInMeasure
      (P.starLaw_53l hs hγ L K xd σ0sq hσ (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq))
      (fun n ω => P2norm (P.natΔ L K xd σ0sq n) (Il n ω) i j -
        (kLin_53p (P.natΔ L K xd σ0sq) σ0sq n (WithLp.ofLp (vt n ω)) i)⁻¹ *
          P2norm (P.natΔ L K xd σ0sq n)
            (((P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toModel Aw).Info n
              (linGP_53p (P.natΔ L K xd σ0sq) σ0sq n (vt n ω)) ηs) i j *
          (kLin_53p (P.natΔ L K xd σ0sq) σ0sq n (WithLp.ofLp (vt n ω)) j)⁻¹) atTop 0) :
    TendstoInMeasure (P.starLaw_53l hs hγ L K xd σ0sq hσ (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq))
        (fun n ω => oneStepLinP_53p (P.natΔ L K xd σ0sq) σ0sq n (vt n ω) (Il n ω)
            (((P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toModel Aw).score n
              (linGP_53p (P.natΔ L K xd σ0sq) σ0sq n (vt n ω)) ηs ω) -
          P2act (((P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toModel Aw).Γn n
            P.η0)⁻¹
          (((P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toModel Aw).Z n P.η0 ω))
        atTop 0 ∧
    TendstoInMeasure (P.starLaw_53l hs hγ L K xd σ0sq hσ (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq))
      (fun n ω => oneStepLinP_53p (P.natΔ L K xd σ0sq) σ0sq n (vt n ω) (Il n ω)
            (((P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toModel Aw).score n
              (linGP_53p (P.natΔ L K xd σ0sq) σ0sq n (vt n ω)) ηs ω) -
        P2act (((P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toModel Aw).Γn n
          P.η0)⁻¹
        ((((P.augW_53l hs hγ).noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toModel
          A0).Z n (augJ P.η0 1) ω)) atTop 0 ∧
    ((∀ n, AEMeasurable (fun ω => oneStepLinP_53p (P.natΔ L K xd σ0sq) σ0sq n (vt n ω) (Il n ω)
            (((P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toModel Aw).score n
              (linGP_53p (P.natΔ L K xd σ0sq) σ0sq n (vt n ω)) ηs ω))
        (P.starLaw_53l hs hγ L K xd σ0sq hσ (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq))) →
      ∀ (φ : ℕ → ℕ) (Γ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ), StrictMono φ →
      Tendsto (fun k => ((P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toModel
        Aw).Γn (φ k) P.η0) atTop (𝓝 Γ) → Γ.PosDef →
      TendstoInDistribution (fun k ω => oneStepLinP_53p (P.natΔ L K xd σ0sq) σ0sq (φ k) (vt (φ k) ω)
            (Il (φ k) ω)
            (((P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toModel Aw).score (φ k)
              (linGP_53p (P.natΔ L K xd σ0sq) σ0sq (φ k) (vt (φ k) ω)) ηs ω)) atTop id
        (fun _ => P.starLaw_53l hs hγ L K xd σ0sq hσ (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq))
        (multivariateGaussian 0 Γ⁻¹)) := by
  set Δ := P.natΔ L K xd σ0sq with hΔdef
  have hΔp : ∀ n a, 0 < Δ n a := P.natΔ_pos L K xd σ0sq
  set Dw := (P.noisyCov L K xd Δ hΔp σ0sq hσ).toGauss with hDw
  set Mw := (P.noisyCov L K xd Δ hΔp σ0sq hσ).toModel Aw with hMw
  set μ := P.starLaw_53l hs hγ L K xd σ0sq hσ Δ hΔp with hμ
  -- rates
  have hγj : ∀ j, 0 ≤ γ j ∧ 2 * γ j ≤ d := fun j => ⟨h.γ_nonneg j, by linarith [h.γ_le j]⟩
  obtain ⟨hΔj, hβL, cE, hcE, hEig⟩ := P.nlbeta_infoEps_rates_52u (L := L) (K := K) (xd := xd) (σ0sq := σ0sq)
    (hσ := hσ) hd γ hγj hLn hK hIE
  have hω := P.hω_of_infoEps_52u (L := L) (K := K) (σ0sq := σ0sq) (hσ := hσ) (xd := xd) hd γ hγj hLn hK hIE
  have hnz := P.natΔ_noise L K xd σ0sq hσ hd hD hxD Aw hK
  have hΔ0 : ∀ a, Tendsto (fun n => Δ n a) atTop (𝓝 0) := by
    intro a
    induction a using Fin.lastCases with
    | last => exact hnz.2
    | cast i => exact hΔj i
  have hΔl : ∀ n, 0 < Δ n (Fin.last q) := fun n => hΔp n _
  -- the log-chart pilot, information estimate and one-step
  set ut : ℕ → (∀ n, Fin (K n) → ℝ) → P2Vec (q + 1) := fun n ω => linGP_53p Δ σ0sq n (vt n ω) with hutdef
  set kk : ℕ → (∀ n, Fin (K n) → ℝ) → Fin (q + 1) → ℝ := fun n ω => kLin_53p Δ σ0sq n (WithLp.ofLp (vt n ω))
    with hkk
  set Ihat : ℕ → (∀ n, Fin (K n) → ℝ) → Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ :=
    fun n ω => Matrix.diagonal (kk n ω) * Il n ω * Matrix.diagonal (kk n ω) with hIhat
  classical
  set T : ℕ → (∀ n, Fin (K n) → ℝ) → P2Vec (q + 1) := fun n ω =>
    if ut n ω ∈ (fun _ : ℕ => (Set.univ : Set (P2Vec (q + 1)))) n ∧ (Ihat n ω).det ≠ 0 then
      ut n ω + P2act (P2norm (Δ n) (Ihat n ω))⁻¹ (Mw.score n (ut n ω) ηs ω) else ut n ω with hTdef
  have hT : Mw.IsOneStep ηs (fun _ => Set.univ) ut Ihat T := fun n ω => by
    simp only [hTdef]
    congr 1
  have huts : Dw.IsStageStat ut := fun n ω ω' hω => by
    simp only [hutdef, linGP_53p]; rw [hvs n ω ω' hω]
  have hIhs : Dw.IsStageStat Ihat := fun n ω ω' hω => by
    simp only [hIhat, hkk]; rw [hvs n ω ω' hω, hIs n ω ω' hω]
  have hsc := P.score_stage_53p L K xd σ0sq hσ Aw Δ hΔp huts ηs
  have hTs : Dw.IsStageStat T := fun n ω ω' hω => by
    have e := hsc n ω ω' hω
    dsimp only at e
    simp only [hTdef]
    rw [e, huts n ω ω' hω, hIhs n ω ω' hω]
  -- the pilot is `O_P(1)`
  have hvB : AsymptoticStats.BddP (Ω := fun _ => (∀ n, Fin (K n) → ℝ)) (fun _ => μ)
      (fun n ω => ‖WithLp.ofLp (vt n ω)‖) := bddP_ofLp_of_P2OP μ hvt
  have hut : P2OP μ ut := by
    have hb := (AsymptoticStats.BddP.const (P := fun _ => μ) (c := fun _ => Real.sqrt ((q + 1 : ℕ) : ℝ))
      (Real.sqrt ((q + 1 : ℕ) : ℝ)) (fun n => le_of_eq (abs_of_nonneg (Real.sqrt_nonneg _)))).mul
      (bddP_noisyLinG_53p Δ hσ hΔl hnz.2 hvB)
    refine P2OP_of_bddP_53p (hb.of_abs_le fun n ω => ?_)
    rw [abs_norm, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_norm]
    have := MLEJets.NlBetaW.norm_le_sqrt_card_mul_ofLp (ut n ω)
    simpa [hutdef, linGP_53p] using this
  -- admissibility of `Î`
  have hadmC : ∀ i j, AsymptoticStats.ConvP (Ω := fun _ => (∀ n, Fin (K n) → ℝ)) (fun _ => μ)
      (fun n ω => P2norm (Δ n) (Il n ω) i j -
        (kLin_53p Δ σ0sq n (WithLp.ofLp (vt n ω)) i)⁻¹ * P2norm (Δ n) (Mw.Info n (ut n ω) ηs) i j *
          (kLin_53p Δ σ0sq n (WithLp.ofLp (vt n ω)) j)⁻¹) := fun i j =>
    ((tendstoInMeasure_zero_iff_convP_norm _ _).1 (hadm i j)).of_abs_le fun n ω => by
      rw [Real.norm_eq_abs, abs_abs]
  have hadmL := convP_admissible_lin_53p Δ hσ hΔl hnz.2 hvB hadmC
  have hadm' : ∀ i j, TendstoInMeasure μ
      (fun n ω => P2norm (Δ n) (Ihat n ω - Mw.Info n (ut n ω) ηs) i j) atTop 0 := by
    intro i j
    refine (tendstoInMeasure_zero_iff_convP_norm _ _).2 ((hadmL i j).of_abs_le fun n ω => le_of_eq ?_)
    rw [Real.norm_eq_abs, abs_abs]
    congr 1
    rw [P2norm_sub, Matrix.sub_apply, hIhat, P2norm_conj_53p]
  -- the log-chart one-step expands
  obtain ⟨h1, -, -⟩ := P.semipar_iv_onestep_star_J_53p L K xd σ0sq hσ hs hγ D2ℓ h hCg hg hLn hK hIE A0 Aw hd hD hxD
    ηs hηs (fun _ => Set.univ) (fun _ => Eventually.of_forall fun _ => Set.subset_univ _) ut Ihat T huts hIhs hTs
    hut hadm' hT
  -- the bridge to the paper's one-step
  have hop := P.working_centre_op_star_53p L K xd σ0sq hσ hs hγ D2ℓ h hLn hK hIE A0 Aw hd hD hxD
  set g : ℕ → (∀ n, Fin (K n) → ℝ) → P2Vec (q + 1) := fun n ω => Mw.score n (ut n ω) ηs ω with hgdef
  set Tl : ℕ → (∀ n, Fin (K n) → ℝ) → P2Vec (q + 1) := fun n ω =>
    oneStepLinP_53p Δ σ0sq n (vt n ω) (Il n ω) (g n ω) with hTl
  set Vc : ℕ → (∀ n, Fin (K n) → ℝ) → P2Vec (q + 1) := fun n ω => P2act (Mw.Γn n P.η0)⁻¹ (Mw.Z n P.η0 ω)
    with hVc
  have hTw : ∀ n ω, Δ n (Fin.last q) / σ0sq * ‖WithLp.ofLp (vt n ω)‖ ≤ 1 / 2 →
      WithLp.ofLp (T n ω) = P1ScoreFamily.noisyLinG Δ σ0sq n (WithLp.ofLp (vt n ω)) +
        fun a => (kLin_53p Δ σ0sq n (WithLp.ofLp (vt n ω)) a)⁻¹ *
          ((P2norm (Δ n) (Il n ω))⁻¹ *ᵥ fun b => (kLin_53p Δ σ0sq n (WithLp.ofLp (vt n ω)) b)⁻¹ *
            WithLp.ofLp (g n ω) b) a := by
    intro n ω hv
    have e1 : WithLp.ofLp (T n ω) = P1ScoreFamily.noisyLinG Δ σ0sq n (WithLp.ofLp (vt n ω)) +
        (P2norm (Δ n) (Ihat n ω))⁻¹ *ᵥ WithLp.ofLp (g n ω) := by
      simp only [hTdef]
      split_ifs with hc
      · rw [ofLp_add_P2act_53p]; rfl
      · have hdet : (Ihat n ω).det = 0 := by
          by_contra hne; exact hc ⟨Set.mem_univ _, hne⟩
        have hdet' : (P2norm (Δ n) (Ihat n ω)).det = 0 := by
          simp [P2norm, Matrix.det_mul, hdet]
        have hinv : (P2norm (Δ n) (Ihat n ω))⁻¹ = 0 :=
          Matrix.nonsing_inv_apply_not_isUnit _ (by rw [hdet']; exact not_isUnit_zero)
        rw [hinv, Matrix.zero_mulVec, add_zero]
        rfl
    rw [e1, hIhat, P2norm_conj_53p]
    exact onestep_conj_eq_53p Δ hσ n (hΔl n) _ hv _ _
  have hTV : AsymptoticStats.ConvP (Ω := fun _ => (∀ n, Fin (K n) → ℝ)) (fun _ => μ)
      (fun n ω => ‖WithLp.ofLp (T n ω) - WithLp.ofLp (Vc n ω)‖) :=
    ((tendstoInMeasure_zero_iff_convP_norm _ _).1 h1).of_abs_le fun n ω => by
      rw [abs_norm, abs_norm]
      have := norm_ofLp_le_P2Vec (T n ω - Vc n ω)
      simpa using this
  have hVV : AsymptoticStats.ConvP (Ω := fun _ => (∀ n, Fin (K n) → ℝ)) (fun _ => μ)
      (fun n ω => ‖WithLp.ofLp (Vc n ω) - WithLp.ofLp (Vc n ω)‖) := by
    intro ε hε
    have he : ∀ n, {ω : (∀ n, Fin (K n) → ℝ) | ε ≤ |‖WithLp.ofLp (Vc n ω) - WithLp.ofLp (Vc n ω)‖|} = ∅ :=
      fun n => by
        ext ω
        simp only [sub_self, norm_zero, abs_zero, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
        exact hε
    simp only [he, measure_empty]
    exact tendsto_const_nhds
  have hbr := convP_onestep_lin_53p Δ hσ hΔl hnz.2 hvB hTw hTV hVV (bddP_ofLp_of_P2OP μ hop)
  have hl1 : TendstoInMeasure μ (fun n ω => Tl n ω - Vc n ω) atTop 0 := by
    refine (tendstoInMeasure_zero_iff_convP_norm _ _).2 ?_
    refine AsymptoticStats.ConvP.of_abs_le (hbr.const_mul (Real.sqrt ((q + 1 : ℕ) : ℝ))) fun n ω => ?_
    rw [abs_norm, abs_mul, abs_norm, abs_of_nonneg (Real.sqrt_nonneg _)]
    have := MLEJets.NlBetaW.norm_le_sqrt_card_mul_ofLp (Tl n ω - Vc n ω)
    simpa [hTl, oneStepLinP_53p, oneStepLin_53p] using this
  have hSt := P.augW_stab_53l L K xd hs hγ σ0sq hσ D2ℓ h hCg hg hLn hK hIE A0 hd hD hxD
  have hl2 := P.star_of_working_53l hs hγ L K xd σ0sq hσ A0 Aw Tl hSt hcE (hEig Aw) hl1
  refine ⟨hl1, hl2, fun hmeas φ Γ hφ hΓ hΓpd => ?_⟩
  have hωa := P.aug_V3Orders_53l L K σ0sq hσ hs hγ 1 ⟨zero_le_one, le_rfl⟩ γ Δ hω
  have hA1 := NlBetaAss_52m.aug_53l P hs hγ 1 ⟨zero_le_one, le_rfl⟩ h hCg hg
  have hLAN := (P.aug_52o hs hγ 1 ⟨zero_le_one, le_rfl⟩).nlbeta_lan_gen_53l L K xd σ0sq hσ (augD2ℓ_52o D2ℓ) hA1
    hLn hK Δ hΔp hΔ0 hβL hnz hωa A0 hD hxD
  exact P.law_of_star_53l L K xd σ0sq hσ hs hγ A0 Aw Tl hSt hLAN hl2 hmeas φ Γ hφ hΓ hΓpd

/-- **`thm:semipar`(iv)(c), the PAPER's one-step estimator, nuisance held at ANY `η* ∈ H`, under `f_⋆`, `(τ,β)`
jets**: as `semipar_iv_onestep_star_lin_J_53p`, with `ass:infoeps` of the working family derived (quasi-uniform
design). -/
theorem semipar_iv_onestep_star_lin_53p
    (D2ℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ))
    {Θ Θ' : Set (Fin q → ℝ)} {H H' : Set (P2Vec r)} {βlo βhi : ℝ}
    {γ : Fin q → ℝ} {c C : ℝ} (h : P.NlBetaAss_52m Θ Θ' H H' βlo βhi γ γ' D2ℓ c C)
    {Cg : ℝ} (hCg : 0 ≤ Cg)
    (hg : ∀ ω : EuclideanSpace ℝ (Fin d), ∃ G : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ, HasFDerivAt hs.h G ω ∧
      ‖G‖ ≤ Cg * (GaussianLean.R1.wP γ' ω * (1 + ‖ω‖)⁻¹))
    {CG : ℝ} (hF3 : P.QuNearF3w Θ' γ CG) (h2 : ∀ b : Fin q, b = P.iτ ∨ b = P.iβ)
    (hLn : ∀ n, L n = Lsc P.β0 (K n)) (hK : Tendsto K atTop atTop)
    (A0 : P2Atoms (q + 1) (r + 1) K) (Aw : P2Atoms (q + 1) r K) (hd : 1 ≤ d)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hxD : ∀ n j, xd n j ∈ D)
    {D₂ : Set (EuclideanSpace ℝ (Fin d))} (hD₂ : (interior D₂).Nonempty) (m : ℕ) (hmd : d ≤ m)
    (hβm : 2 * P.β0 < 2 * (m : ℝ) + 2) (hm : closeExp d m < 1 - d / (2 * P.β0)) {Ch : ℝ} (hCh : 0 < Ch)
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D₂, ∃ i, dist (xd n i) y ≤ Ch * max (K n : ℝ) 1 ^ (-(1 / (d : ℝ))))
    (ηs : P2Vec r) (hηs : ηs ∈ H)
    (vt : ℕ → (∀ n, Fin (K n) → ℝ) → P2Vec (q + 1))
    (Il : ℕ → (∀ n, Fin (K n) → ℝ) → Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ)
    (hvs : (P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toGauss.IsStageStat vt)
    (hIs : (P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toGauss.IsStageStat Il)
    (hvt : P2OP (P.starLaw_53l hs hγ L K xd σ0sq hσ (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq)) vt)
    (hadm : ∀ i j, TendstoInMeasure
      (P.starLaw_53l hs hγ L K xd σ0sq hσ (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq))
      (fun n ω => P2norm (P.natΔ L K xd σ0sq n) (Il n ω) i j -
        (kLin_53p (P.natΔ L K xd σ0sq) σ0sq n (WithLp.ofLp (vt n ω)) i)⁻¹ *
          P2norm (P.natΔ L K xd σ0sq n)
            (((P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toModel Aw).Info n
              (linGP_53p (P.natΔ L K xd σ0sq) σ0sq n (vt n ω)) ηs) i j *
          (kLin_53p (P.natΔ L K xd σ0sq) σ0sq n (WithLp.ofLp (vt n ω)) j)⁻¹) atTop 0) :
    TendstoInMeasure (P.starLaw_53l hs hγ L K xd σ0sq hσ (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq))
        (fun n ω => oneStepLinP_53p (P.natΔ L K xd σ0sq) σ0sq n (vt n ω) (Il n ω)
            (((P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toModel Aw).score n
              (linGP_53p (P.natΔ L K xd σ0sq) σ0sq n (vt n ω)) ηs ω) -
          P2act (((P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toModel Aw).Γn n
            P.η0)⁻¹
          (((P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toModel Aw).Z n P.η0 ω))
        atTop 0 ∧
    TendstoInMeasure (P.starLaw_53l hs hγ L K xd σ0sq hσ (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq))
      (fun n ω => oneStepLinP_53p (P.natΔ L K xd σ0sq) σ0sq n (vt n ω) (Il n ω)
            (((P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toModel Aw).score n
              (linGP_53p (P.natΔ L K xd σ0sq) σ0sq n (vt n ω)) ηs ω) -
        P2act (((P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toModel Aw).Γn n
          P.η0)⁻¹
        ((((P.augW_53l hs hγ).noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toModel
          A0).Z n (augJ P.η0 1) ω)) atTop 0 ∧
    ((∀ n, AEMeasurable (fun ω => oneStepLinP_53p (P.natΔ L K xd σ0sq) σ0sq n (vt n ω) (Il n ω)
            (((P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toModel Aw).score n
              (linGP_53p (P.natΔ L K xd σ0sq) σ0sq n (vt n ω)) ηs ω))
        (P.starLaw_53l hs hγ L K xd σ0sq hσ (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq))) →
      ∀ (φ : ℕ → ℕ) (Γ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ), StrictMono φ →
      Tendsto (fun k => ((P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toModel
        Aw).Γn (φ k) P.η0) atTop (𝓝 Γ) → Γ.PosDef →
      TendstoInDistribution (fun k ω => oneStepLinP_53p (P.natΔ L K xd σ0sq) σ0sq (φ k) (vt (φ k) ω)
            (Il (φ k) ω)
            (((P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toModel Aw).score (φ k)
              (linGP_53p (P.natΔ L K xd σ0sq) σ0sq (φ k) (vt (φ k) ω)) ηs ω)) atTop id
        (fun _ => P.starLaw_53l hs hγ L K xd σ0sq hσ (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq))
        (multivariateGaussian 0 Γ⁻¹)) :=
  P.semipar_iv_onestep_star_lin_J_53p L K xd σ0sq hσ hs hγ D2ℓ h hCg hg hLn hK
    (NlBetaAss_52m.infoEps_TB_53l P L K xd D2ℓ σ0sq hσ h hF3 h2 hLn hK Aw hd hD hxD hD₂ m hmd hβm hm hCh hfill)
    A0 Aw hd hD hxD ηs hηs vt Il hvs hIs hvt hadm

end NlBetaFamily

end MLEJets.NlBeta
