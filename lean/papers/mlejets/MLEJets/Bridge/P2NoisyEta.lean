import MLEJets.Bridge.P2NoisyMinimax
import MLEJets.Bridge.P1OneStepL2
import MLEJets.Bridge.OneStepMeasurable
import MLEJets.Bridge.P3OneStepL2
import MLEJets.Bridge.P1OneStepMeas

/-!
# Part 2: the local asymptotic minimax bound at every nuisance value `η ∈ H'` on the noisy model

Paper: `sections/part2.tex`, `thm:part2`(b): "no estimator of `ϑ^ε = (ϑ, σ_ε²)` does better than the bound of
Theorem `thm:efficiency`, **whatever the value of the nuisance**". Supplement `supp/part2.tex`, `sec:nuggetlan`.

`noisy_lamMinimax_paper` (`P2NoisyMinimax`) gives the bound at `η₀`. At `η ≠ η₀` the local experiments are
`N(0, Σ[f_{θ₀+Δₙu,η}] + σ_ε²(u)I)` with the norming `Δₙ` of the truth. The minimax theorem at `η`
(`lamMinimaxAt_of_cov`) only needs the LAN conditions in the whitened coordinates of `η` (`LANCond` of `Ew n η`,
`Dw n η`) and `‖Dw n η a‖ → 0`. These are the LAN conditions at the truth of the **re-based family**:

* `P1ScoreFamily.rebase P η`: the same family `f_{θ,η'} = exp ℓ`, with `η` as the reference nuisance (the
  `ass:ellip` bounds at `(θ₀,η)` follow from the range bound `ratio_bd`; `H'` is kept, its radius doubled).
  Its noisy data have the same covariance `Σₙ(u,η')` (definitionally) and the same derivatives `Σ'ₐ(η')`
  (`noisyDF_rebase`).
* `P2CovData.covData_rebase`: the bridges `covData` agree except for the reference point.
* **`noisy_lamMinimaxAt_eta`**: `LamMinimaxAt` at every `η ∈ H'` from the norming conditions (V3) of the truth
  (`noisy_gaussCond0` applied to the re-based family; (V3) does not involve the reference nuisance).
* `natΔ_V3`: (V3) for the natural norming `Δ = diag(Iₙ)^{-1/2}` from `I_{n,jj} ≥ cJ^ε` (the derivation inside
  `noisy_gaussCond0_natural`, as a lemma).
* **`noisy_lamMinimax_eta_paper`**: `thm:part2`(b), the local asymptotic minimax bound at **every** `η ∈ H'`, on
  quasi-uniform designs, from the paper's assumptions (the hypotheses of `noisy_lamMinimax_paper`), with the
  norming `diag(Iₙ)^{-1/2}` of the truth.

One-step part:
* `trivRep`, `hypC_trivRep` (general): the generic one-step/`(c)` theorems take a skeleton `HypC X Rp η` whose only
  used content is `EigBdd Γₙ(η₀)`; the carrier representation reduces it to that bound.
* `noisy_D2r_continuousOn`: continuity of `∂_u∂_{u_a}R_{u,η₀}` on balls (from `C²` of `log f` in `θ`).
* **`noisy_onestep_eta0`**: the one-step estimator expands and attains the bound at the truth
  (`onestep_of_l2RepAt` on `covData` with the noisy representation).
* `noisy_Sig_continuous`, `noisy_measurable_oneStepEst`: measurability of the one-step estimator.
* `CovData.eq_withη`, `CovData.scoreField_withη`, `CovData.infoField_withη`, `CovData.onestep_rebase` (general):
  changing the reference point of covariance data.
* **`noisy_onestep_eta`**, **`noisy_onestep_eta_paper`**: the one-step estimator at every `η ∈ H'` (data from
  `P_{ϑ₀,η}`), the latter from the paper's assumptions with the natural norming; the eigenvalue bound of `Γₙ(η)`
  (field (F4)) is kept as a hypothesis.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton Metric GaussianLean.Skeleton.LK
open GaussianLean.L2Noisy GaussianLean.L2Compression MLEJets.NlMass Module Set GaussianLean.R1 GaussianLean.Taper
open scoped ENNReal Matrix.Norms.L2Operator

variable {q r d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-! ### A carrier representation for `HypC`

The skeleton predicate `HypC X Rp η` of `thm:lk-main`(c) is a hypothesis of the generic theorems `c1_of_cov_eigen`,
`c5_of_cov_eigen`, `onestep_of_l2RepAt`, whose conclusions do not mention `Rp`; the only part of it these proofs use
is the eigenvalue bound `EigBdd Γₙ(η₀)` (field (F4)). `trivRep` is the representation whose pointwise predicates are
trivially true and whose measure and envelopes vanish, so that `HypC X trivRep η ↔ EigBdd Γₙ(η₀)`
(`hypC_trivRep`). -/

/-- The carrier representation (zero measure, zero envelopes, trivial pointwise predicates). -/
def trivRep (q : ℕ) (N : Type*) (d : ℕ) : Rep q N d where
  μ _ := 0
  M _ _ _ := 0
  w' _ := 0
  F1pt _ _ _ _ _ := True
  sigDR _ _ _ _ := 0
  Bessel _ := True
  Ept _ _ _ := True
  N1pt _ _ _ _ := True
  N2pt _ _ _ _ := True
  Bpt _ := True
  kl₁ _ _ := 0
  kl₂ _ _ := 0

/-- **`HypC` for the carrier representation** from the eigenvalue bound of the normed information at `η₀`. -/
theorem hypC_trivRep {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {q : ℕ} {N : Type*} [NormedAddCommGroup N]
    [NormedSpace ℝ N] {X : Exper Ω q N} (hE : EigBdd (fun n => X.Γ n X.η₀)) (η : N) :
    HypC X (trivRep q N d) η := by
  refine ⟨⟨fun T ε hε => Eventually.of_forall fun n u _ η' _ a => hε.le, Eventually.of_forall fun _ => trivial,
    ⟨hE, fun _ _ _ => le_rfl, ⟨0, Eventually.of_forall fun n a => by simp [trivRep]⟩,
      fun a => by simp [trivRep], fun a A ε hε => Eventually.of_forall fun n ω _ => hε.le⟩,
    fun T => Eventually.of_forall fun _ _ _ _ _ => trivial⟩,
    ⟨0, fun n A _ g _ => ⟨fun B _ => by simp [trivRep], by simp [trivRep]⟩⟩,
    ⟨1, 1, one_pos, Eventually.of_forall fun _ => trivial⟩,
    ⟨0, Eventually.of_forall fun _ _ _ _ _ => trivial⟩, trivial⟩

namespace P1ScoreFamily

section Rebase

variable {q' : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] (P : P1ScoreFamily q' N d)

/-- **The re-based family**: the same log-densities, with `η ∈ H'` as the reference nuisance. The bounds of
`ass:ellip` at `(θ₀,η)` are those at `(θ₀,η₀)` times `e^{∓K_r}` (`ratio_bd`); `‖η' - η‖ ≤ 2R_H` on `H'`. -/
def rebase {η : N} (hη : η ∈ P.H') : P1ScoreFamily q' N d :=
  { P with
    η0 := η
    RH := 2 * P.RH
    η0_mem := hη
    H'_bd := fun e he => by
      calc ‖e - η‖ = ‖(e - P.η0) - (η - P.η0)‖ := by congr 1; abel
        _ ≤ ‖e - P.η0‖ + ‖η - P.η0‖ := norm_sub_le _ _
        _ ≤ P.RH + P.RH := add_le_add (P.H'_bd e he) (P.H'_bd η hη)
        _ = 2 * P.RH := by ring
    c0 := Real.exp (-P.Kr) * P.c0
    C0 := Real.exp P.Kr * P.C0
    c0_pos := mul_pos (Real.exp_pos _) P.c0_pos
    lo := fun ω => by
      have h := (P.ratio_bd P.θ0_mem hη ω).1
      rw [le_div_iff₀ (Real.exp_pos _)] at h
      calc Real.exp (-P.Kr) * P.c0 * (1 + ‖ω‖) ^ (-P.s) = Real.exp (-P.Kr) * (P.c0 * (1 + ‖ω‖) ^ (-P.s)) := by
            ring
        _ ≤ Real.exp (-P.Kr) * Real.exp (P.ℓ P.θ0 P.η0 ω) :=
            mul_le_mul_of_nonneg_left (P.lo ω) (Real.exp_pos _).le
        _ ≤ _ := h
    hi := fun ω => by
      have h := (P.ratio_bd P.θ0_mem hη ω).2
      rw [div_le_iff₀ (Real.exp_pos _)] at h
      calc Real.exp (P.ℓ P.θ0 η ω) ≤ Real.exp P.Kr * Real.exp (P.ℓ P.θ0 P.η0 ω) := h
        _ ≤ Real.exp P.Kr * (P.C0 * (1 + ‖ω‖) ^ (-P.s)) :=
            mul_le_mul_of_nonneg_left (P.hi ω) (Real.exp_pos _).le
        _ = _ := by ring }

variable {η : N} (hη : η ∈ P.H')

@[simp] lemma rebase_ℓ : (P.rebase hη).ℓ = P.ℓ := rfl
@[simp] lemma rebase_Dℓ : (P.rebase hη).Dℓ = P.Dℓ := rfl
@[simp] lemma rebase_θ0 : (P.rebase hη).θ0 = P.θ0 := rfl
@[simp] lemma rebase_η0 : (P.rebase hη).η0 = η := rfl
@[simp] lemma rebase_U : (P.rebase hη).U = P.U := rfl
@[simp] lemma rebase_H' : (P.rebase hη).H' = P.H' := rfl

end Rebase

section Noisy

variable (P : P1ScoreFamily q (P2Vec r) d) (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
  (Δ : ℕ → Fin (q + 1) → ℝ) (hΔ : ∀ n a, 0 < Δ n a) (σ0sq : ℝ) (hσ : 0 < σ0sq)

/-- The field derivatives `∂_{u_a}f = Δₐ∂_{θ_a}ℓ·f` do not depend on the reference nuisance. -/
lemma noisyDF_rebase {η : P2Vec r} (hη : η ∈ P.H') : (P.rebase hη).noisyDF Δ = P.noisyDF Δ := by
  funext n e a ω
  unfold noisyDF
  by_cases h : a = Fin.last q
  · simp [h]
  · simp only [h, dite_false, DrE_single, rebase_ℓ, rebase_θ0, rebase_η0, rebase_Dℓ]
    have h1 := (Real.exp_pos (P.ℓ P.θ0 η ω)).ne'
    have h2 := (Real.exp_pos (P.ℓ P.θ0 P.η0 ω)).ne'
    field_simp

/-- The bridges of the family and of the re-based family agree, except for the reference point. -/
lemma covData_rebase_Sig {η : P2Vec r} (hη : η ∈ P.H') :
    ((P.rebase hη).noisyCov K x Δ hΔ σ0sq hσ).covData.Sig = (P.noisyCov K x Δ hΔ σ0sq hσ).covData.Sig := rfl

lemma covData_rebase_dSig {η : P2Vec r} (hη : η ∈ P.H') :
    ((P.rebase hη).noisyCov K x Δ hΔ σ0sq hσ).covData.dSig = (P.noisyCov K x Δ hΔ σ0sq hσ).covData.dSig := by
  funext n e a
  show Δ n a • ((Δ n a)⁻¹ • (specCov volume (x n) ((P.rebase hη).noisyDF Δ n e a) + _)) =
    Δ n a • ((Δ n a)⁻¹ • (specCov volume (x n) (P.noisyDF Δ n e a) + _))
  rw [P.noisyDF_rebase Δ hη]
  rfl

/-- **The minimax bound at every `η ∈ H'`** on the noisy model with norming `Δ` satisfying (V3) of the truth:
`LamMinimaxAt` of the experiment `N(0, Σ[f_{θ₀+Δu,η}] + σ_ε²(u)I)` at `η` (every estimator, every bowl-shaped
lower semicontinuous loss). Route: the LAN conditions at the truth of the re-based family (`noisy_gaussCond0`) are the
conditions `LANCond (Ew n η) (Dw n η)`, `‖Dw n η a‖ → 0` of the original bridge, then `lamMinimaxAt_of_cov`. -/
theorem noisy_lamMinimaxAt_eta [Nontrivial E] (hU : P.U ∈ 𝓝 P.θ0) {D : Set E}
    (hD : Bornology.IsBounded D) (hxD : ∀ n j, x n j ∈ D) (hK : ∀ᶠ n in atTop, 1 ≤ K n)
    (hΔ0 : ∀ a, Tendsto (fun n => Δ n a) atTop (𝓝 0))
    (hnJ : ∃ Cn : ℝ, ∀ᶠ n in atTop, ∀ j : Fin q, Δ n (Fin.castSucc j) ^ 2 * P.Jε K n j ≤ Cn)
    (hnE : ∃ Cn : ℝ, ∀ᶠ n in atTop, Δ n (Fin.last q) ^ 2 * (K n : ℝ) ≤ Cn) {η : P2Vec r} (hη : η ∈ P.H') :
    LamMinimaxAt (P.noisyCov K x Δ hΔ σ0sq hσ).covData.toExper η := by
  set P' := P.rebase hη
  set C := P.noisyCov K x Δ hΔ σ0sq hσ
  set C' := P'.noisyCov K x Δ hΔ σ0sq hσ
  have h0 := P'.noisy_gaussCond0 K x Δ hΔ σ0sq hσ (P2Atoms.triv (q + 1) r K) hU hD hxD hK hΔ0 hnJ hnE
  have g0 := C'.gaussCond0_covData (P2Atoms.triv (q + 1) r K) h0
  have hS : C'.covData.Sig = C.covData.Sig := P.covData_rebase_Sig K x Δ hΔ σ0sq hσ hη
  have hdS : C'.covData.dSig = C.covData.dSig := P.covData_rebase_dSig K x Δ hΔ σ0sq hσ hη
  have hη0 : C'.covData.η₀ = η := rfl
  have eEw : ∀ n u, C'.covData.Ew n C'.covData.η₀ u = C.covData.Ew n η u := fun n u => by
    simp only [CovData.Ew, CovData.wh]; rw [hS]; rfl
  have eDw : ∀ n a, C'.covData.Dw n C'.covData.η₀ a = C.covData.Dw n η a := fun n a => by
    simp only [CovData.Dw, CovData.wh]; rw [hS, hdS]; rfl
  have hlan := g0.lan
  have hn := g0.hnorm
  simp only [eEw, eDw] at hlan hn
  exact lamMinimaxAt_of_cov C.covData.isCovExper_toExper hlan hn

include hσ in
/-- **(V3) for the natural norming** `Δ = diag(Iₙ)^{-1/2}` (the derivation inside `noisy_gaussCond0_natural`): from
`Kₙ → ∞`, `2γ_j ≤ d` and the jet part of `ass:infoeps` (`I_{n,jj} ≥ cJ^ε_{n,j}`), `Δₙ → 0`, `Δₙⱼ²J^ε_{n,j} ≤ C` and
`Δₙₑ²Kₙ ≤ C`. -/
theorem natΔ_V3 [Nontrivial E] (A : P2Atoms (q + 1) r K) {D : Set E}
    (hD : Bornology.IsBounded D) (hxD : ∀ n j, x n j ∈ D) (hK : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop)
    (hγd : ∀ j, 2 * P.γ j ≤ d)
    (hinfo : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ j : Fin q,
      c * P.Jε K n j ≤ P.rawInfo K x σ0sq n (Fin.castSucc j) (Fin.castSucc j)) :
    (∀ a, Tendsto (fun n => P.natΔ K x σ0sq n a) atTop (𝓝 0)) ∧
    (∃ Cn : ℝ, ∀ᶠ n in atTop, ∀ j : Fin q, P.natΔ K x σ0sq n (Fin.castSucc j) ^ 2 * P.Jε K n j ≤ Cn) ∧
    (∃ Cn : ℝ, ∀ᶠ n in atTop, P.natΔ K x σ0sq n (Fin.last q) ^ 2 * (K n : ℝ) ≤ Cn) := by
  set C := P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ
  set M := C.toModel A
  obtain ⟨c, hc, hI⟩ := hinfo
  have hinfoM : ∀ n, M.Info n 0 M.η0 = P.rawInfo K x σ0sq n := fun n =>
    P.noisy_info_eq K x σ0sq hσ _ (P.natΔ_pos K x σ0sq) A n
  obtain ⟨-, -, hee, -⟩ := P.noisy_nlnoise K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ A hD hxD hK
  have hee' : ∀ᶠ n in atTop, ((K n : ℕ) : ℝ) / (4 * σ0sq ^ 2) ≤ P.rawInfo K x σ0sq n (Fin.last q) (Fin.last q) := by
    filter_upwards [hee.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
      hK.eventually_gt_atTop 0] with n hn hKn
    rw [hinfoM] at hn
    have hN : ((M.N n : ℕ) : ℝ) = ((K n : ℕ) : ℝ) := rfl
    rw [hN] at hn
    have hpos : 0 < ((K n : ℕ) : ℝ) / (2 * σ0sq ^ 2) := by positivity
    rw [lt_div_iff₀ hpos] at hn
    have : ((K n : ℕ) : ℝ) / (4 * σ0sq ^ 2) = 1 / 2 * (((K n : ℕ) : ℝ) / (2 * σ0sq ^ 2)) := by
      field_simp; ring
    linarith
  have hee_top : Tendsto (fun n => P.rawInfo K x σ0sq n (Fin.last q) (Fin.last q)) atTop atTop :=
    tendsto_atTop_mono' atTop hee' (hK.atTop_div_const (by positivity))
  have hjet_top : ∀ j : Fin q,
      Tendsto (fun n => P.rawInfo K x σ0sq n (Fin.castSucc j) (Fin.castSucc j)) atTop atTop := fun j =>
    tendsto_atTop_mono' atTop (hI.mono fun n h => h j) ((P.Jε_tendsto K hK j (hγd j)).const_mul_atTop hc)
  have hall_top : ∀ a, Tendsto (fun n => P.rawInfo K x σ0sq n a a) atTop atTop := fun a => by
    rcases Fin.eq_castSucc_or_eq_last a with ⟨j, rfl⟩ | rfl
    · exact hjet_top j
    · exact hee_top
  have hpos : ∀ᶠ n in atTop, ∀ a, 0 < P.rawInfo K x σ0sq n a a :=
    eventually_all.2 fun a => (hall_top a).eventually_gt_atTop 0
  have hnat : ∀ᶠ n in atTop, ∀ a, P.natΔ K x σ0sq n a = (Real.sqrt (P.rawInfo K x σ0sq n a a))⁻¹ :=
    hpos.mono fun n h a => by simp only [natΔ, ite_eq_left_iff]; exact absurd (h a)
  refine ⟨fun a => ?_, ?_, ?_⟩
  · have h1 : Tendsto (fun n => (Real.sqrt (P.rawInfo K x σ0sq n a a))⁻¹) atTop (𝓝 0) :=
      (Real.tendsto_sqrt_atTop.comp (hall_top a)).inv_tendsto_atTop
    exact h1.congr' (hnat.mono fun n h => (h a).symm)
  · refine ⟨c⁻¹, ?_⟩
    filter_upwards [hpos, hI] with n hp hIn j
    rw [P.natΔ_sq K x σ0sq (hp _)]
    have hp' := hp (Fin.castSucc j)
    rw [inv_mul_le_iff₀ hp']
    have := hIn j
    rw [show P.rawInfo K x σ0sq n (Fin.castSucc j) (Fin.castSucc j) * c⁻¹ =
      c⁻¹ * P.rawInfo K x σ0sq n (Fin.castSucc j) (Fin.castSucc j) by ring]
    rw [le_inv_mul_iff₀ hc]; linarith
  · refine ⟨4 * σ0sq ^ 2, ?_⟩
    filter_upwards [hpos, hee'] with n hp he
    rw [P.natΔ_sq K x σ0sq (hp _), inv_mul_le_iff₀ (hp _)]
    have h4 : 0 < 4 * σ0sq ^ 2 := by positivity
    rw [div_le_iff₀ h4] at he
    linarith

include hσ in
/-- **`thm:part2`(b), the local asymptotic minimax bound at every nuisance value `η ∈ H'`, on quasi-uniform designs,
from the paper's assumptions** (the hypotheses of `noisy_lamMinimax_paper`): the experiment
`N(0, Σ[f_{θ₀+Δu,η}] + σ_ε²(u)I)` of the noisy data, with the norming `Δₙ = diag(Iₙ)^{-1/2}` of the truth, satisfies
`LamMinimaxAt` at every `η ∈ H'`: no estimator of the jet terms and the noise variance does better than the bound
of `thm:efficiency`, whatever the value of the nuisance. -/
theorem noisy_lamMinimax_eta_paper (hU : P.U ∈ 𝓝 P.θ0) (hd : 1 ≤ d) (hγd : ∀ j, 2 * P.γ j ≤ d)
    (hslow : SlowVar fun ω : E => Real.exp (P.ℓ P.θ0 P.η0 ω))
    (hdiff : ∀ b, Differentiable ℝ fun ω : E => P.Dℓ P.θ0 P.η0 ω (Pi.single b 1))
    (hgrad : ∃ Cg : ℝ, ∀ b (ω : E),
      ‖fderiv ℝ (fun ω : E => P.Dℓ P.θ0 P.η0 ω (Pi.single b 1)) ω‖ ≤ Cg * wP (P.γ b + 1) ω)
    (hbl : ∃ cb > 0, ∀ᶠ K' : ℝ in atTop, ∀ b, cb * ∫ ω in (closedAnnulus 1 K' : Set E), (1 + ‖ω‖) ^ (-(2 * P.γ b)) ≤
      ∫ ω in (closedAnnulus 1 K' : Set E), P.Dℓ P.θ0 P.η0 ω (Pi.single b 1) ^ 2)
    (hgr : ∃ lam > 0, ∀ᶠ K' : ℝ in atTop, ∀ vj : Fin q → ℝ,
      lam * ∑ b, vj b ^ 2 * ∫ ω in (closedAnnulus 1 K' : Set E), P.Dℓ P.θ0 P.η0 ω (Pi.single b 1) ^ 2 ≤
        ∫ ω in (closedAnnulus 1 K' : Set E), (∑ b, vj b * P.Dℓ P.θ0 P.η0 ω (Pi.single b 1)) ^ 2)
    {D : Set E} (hDi : (interior D).Nonempty) (hx : ∀ n, Function.Injective (x n))
    (hK : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D, ∃ i, dist (x n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))))
    (hD : Bornology.IsBounded D) (hxD : ∀ n j, x n j ∈ D) :
    ∀ η ∈ P.H', LamMinimaxAt (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.toExper η := by
  intro η hη
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  obtain ⟨hΔ0, hnJ, hnE⟩ := P.natΔ_V3 K x σ0sq hσ (P2Atoms.triv (q + 1) r K) hD hxD hK hγd
    (P.noisy_hinfo K x σ0sq hσ hd hγd hslow hdiff hgrad hbl hgr hDi hx hK hfill)
  exact P.noisy_lamMinimaxAt_eta K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ hU hD hxD
    (hK.eventually_ge_atTop 1 |>.mono fun n hn => by exact_mod_cast hn) hΔ0 hnJ hnE hη

/-- `u ↦ ∂_u∂_{u_a}R_{u,η₀}` of the noisy representation is continuous on balls, eventually, when
`θ ↦ ∂²log f_{θ,η₀}` is continuous on `U ∈ 𝓝ϑ₀` (`ass:score`(a): `log f` is `C²`). -/
lemma noisy_D2r_continuousOn (hU : P.U ∈ 𝓝 P.θ0) (hΔ0 : ∀ a, Tendsto (fun n => Δ n a) atTop (𝓝 0))
    (hD2c : ∀ a ω, ContinuousOn (fun θ => P.D2ℓ a θ P.η0 ω) P.U) (T : ℝ) :
    ∀ᶠ n in atTop, ∀ a z, ContinuousOn (fun u => (P.noisyRep K x Δ hΔ σ0sq hσ).D2r n a u
      (P.noisyRep K x Δ hΔ σ0sq hσ).η₀ z) (Metric.closedBall 0 T) := by
  have hb := P.D2rE_continuousOn_balls (Δ := jetΔ Δ) (fun i => hΔ0 _) hU hD2c T
  filter_upwards [hb] with n hn a z
  show ContinuousOn (fun u => P.noisyD2r Δ σ0sq n a u P.η0 z) (Metric.closedBall 0 T)
  cases z with
  | inl p =>
    by_cases h : a = Fin.last q
    · simp only [noisyD2r, Sum.elim_inl, h, dite_true]; exact continuousOn_const
    · simp only [noisyD2r, Sum.elim_inl, h, dite_false]
      refine ContinuousOn.clm_comp ?_ continuousOn_const
      refine (hn (a.castPred h) p.1).comp (jetRest q).continuous.continuousOn fun u hu => ?_
      rw [Metric.mem_closedBall, dist_zero_right] at hu ⊢
      exact (norm_jetRest_le u).trans hu
  | inr j =>
    by_cases h : a = Fin.last q
    · simp only [noisyD2r, Sum.elim_inr, h, ite_true]
      refine Continuous.continuousOn (Continuous.smul (f := fun u : Fin (q + 1) → ℝ =>
        Real.exp (nc Δ σ0sq n * u (Fin.last q)) * nc Δ σ0sq n * nc Δ σ0sq n) ?_ continuous_const)
      exact ((Real.continuous_exp.comp (continuous_const.mul (continuous_apply _))).mul continuous_const).mul
        continuous_const
    · simp only [noisyD2r, Sum.elim_inr, h, ite_false]; exact continuousOn_const

/-- **The one-step estimator on the noisy model, at the truth** (`thm:part2`(b), one-step part, `thm:lk-main`(b)
with (c5)): with the norming `Δ` satisfying (V3), `θ ↦ ∂²log f_{θ,η₀}` continuous on `U`, the eigenvalues of the
normed information `Γₙ(η₀)` bounded above and below (field (F4) of `sec:lk-hyp`), a pilot `T = Δ⁻¹(ϑ̃ - ϑ₀) = O_P(1)`
and an admissible `Î` (`Î - Iₙ(T, η₀) → 0` in probability), the one-step estimator
`T + Î⁻¹ scₙ(T, η₀)` of the jet terms and the noise variance expands as `Γₙ⁻¹Zₙ + o_P(1)` and attains the bound
of `thm:efficiency` at the truth. Route: `onestep_of_l2RepAt` on the bridge `covData` with the noisy `L²`
representation (`noisy_localM`, `l2Rep_Reg`, `l2Rep_whitens`, `noisy_D2r_continuousOn`), `GaussCond0` from
`noisy_gaussCond0`, `NuisCondEigen` at `η₀` from `nuisCondEigen_base`, `HypC` from `hypC_trivRep`. -/
theorem noisy_onestep_eta0 [Nontrivial E] (hU : P.U ∈ 𝓝 P.θ0) {D : Set E}
    (hD : Bornology.IsBounded D) (hxD : ∀ n j, x n j ∈ D) (hK : ∀ᶠ n in atTop, 1 ≤ K n)
    (hΔ0 : ∀ a, Tendsto (fun n => Δ n a) atTop (𝓝 0))
    (hnJ : ∃ Cn : ℝ, ∀ᶠ n in atTop, ∀ j : Fin q, Δ n (Fin.castSucc j) ^ 2 * P.Jε K n j ≤ Cn)
    (hnE : ∃ Cn : ℝ, ∀ᶠ n in atTop, Δ n (Fin.last q) ^ 2 * (K n : ℝ) ≤ Cn)
    (hD2c : ∀ a ω, ContinuousOn (fun θ => P.D2ℓ a θ P.η0 ω) P.U)
    (hEig : EigBdd fun n => (P.noisyCov K x Δ hΔ σ0sq hσ).covData.info n P.η0)
    {T : ∀ n, EuclideanSpace ℝ (Fin (K n)) → Fin (q + 1) → ℝ}
    (hT : BddP (Pb (P.noisyCov K x Δ hΔ σ0sq hσ).covData.toExper P.η0) (fun n ω => ‖T n ω‖))
    {Ihat : ∀ n, EuclideanSpace ℝ (Fin (K n)) → Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ}
    (hadm : ∀ i j, ConvP (Pb (P.noisyCov K x Δ hΔ σ0sq hσ).covData.toExper P.η0)
      (fun n ω => Ihat n ω i j - (P.noisyCov K x Δ hΔ σ0sq hσ).covData.toExper.I n (T n ω) P.η0 i j)) :
    ExpandsUnder (P.noisyCov K x Δ hΔ σ0sq hσ).covData.toExper
        (oneStepEst (P.noisyCov K x Δ hΔ σ0sq hσ).covData.toExper.sc Ihat T P.η0) P.η0 P.η0 ∧
      AttainsAt (P.noisyCov K x Δ hΔ σ0sq hσ).covData.toExper
        (oneStepEst (P.noisyCov K x Δ hΔ σ0sq hσ).covData.toExper.sc Ihat T P.η0) P.η0 := by
  set C := P.noisyCov K x Δ hΔ σ0sq hσ
  set Bs := P.noisyBase K x Δ hΔ σ0sq hσ
  set R := P.noisyRep K x Δ hΔ σ0sq hσ
  set X := C.covData.toExper
  have hX : IsCovExper X C.covData := C.covData.isCovExper_toExper
  have h0 : GaussCond0 C.covData := C.gaussCond0_covData (P2Atoms.triv (q + 1) r K)
    (P.noisy_gaussCond0 K x Δ hΔ σ0sq hσ (P2Atoms.triv (q + 1) r K) hU hD hxD hK hΔ0 hnJ hnE)
  have hη0 : NuisCondEigen C.covData C.covData.η₀ := nuisCondEigen_base C.covData h0.lan h0.hnorm
  have hW : R.WhitensAt C.covData.Sig Bs.W :=
    L2Rep.whitensAt_of_whitensCov (C.l2Rep_whitens Bs (P.noisyDr Δ σ0sq) (P.noisyD2r Δ σ0sq) _)
  have hL : R.LocalM := P.noisy_localM K x Δ hΔ σ0sq hσ hU hD hxD hK hΔ0 hnJ hnE
  have hdm : ∀ n a, Measurable (C.dF n C.η0 a) := fun n a => by
    show Measurable (P.noisyDF Δ n P.η0 a)
    unfold noisyDF
    split_ifs with h
    · exact measurable_const
    · exact (P.hdr (jetΔ Δ) n _ 0 P.η0).mul (Real.measurable_exp.comp (P.meas _ _))
  have hFm : ∀ n u, Measurable (C.F n u C.η0) := fun n u => Real.measurable_exp.comp (P.meas _ _)
  have hR : R.Reg := P2CovData.l2Rep_Reg Bs (P.noisyDr Δ σ0sq) (P.noisyD2r Δ σ0sq) _
    (P.noisy_Dr0 K x Δ hΔ σ0sq hσ) hFm hdm
    (fun n a => ((P.measurable_noisyEnv σ0sq n a).const_mul _).const_mul _)
    (fun n a => ⟨P.nCs * (Δ n a * max 1 σ0sq⁻¹), fun z => by
      have hCs : 0 ≤ P.nCs := zero_le_one.trans (le_max_right _ _)
      rw [abs_of_nonneg (mul_nonneg hCs (mul_nonneg (hΔ n a).le (P.noisyEnv_nonneg hσ n a z)))]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (P.noisyEnv_le σ0sq n a z) (hΔ n a).le) hCs⟩)
  have hC2 := P.noisy_D2r_continuousOn K x Δ hΔ σ0sq hσ hU hΔ0 hD2c
  have hH : ∀ η, HypC X (trivRep (q + 1) (P2Vec r) d) η := hypC_trivRep hEig
  exact onestep_of_l2RepAt hX C.covData_isDeriv hW hL hR hC2 h0 hη0 hη0 _ (hH _) (hH _) hT hadm hη0 (hH _)

/-- `u ↦ Σₙ(u,η) = Σ[f_{θ₀+Δu,η}] + σ_ε²(u)I` is continuous (`continuous_Sig` of the field part, dominated
convergence). -/
lemma noisy_Sig_continuous (n : ℕ) (η : P2Vec r) :
    Continuous fun u => (P.noisyCov K x Δ hΔ σ0sq hσ).covData.Sig n u η := by
  have h1 := (P.continuous_Sig K x (jetΔ Δ) n η).comp (jetRest q).continuous
  have h2 : Continuous fun u : Fin (q + 1) → ℝ => σ0sq * Real.exp (Δ n (Fin.last q) * u (Fin.last q) / σ0sq) := by
    fun_prop
  exact h1.add (h2.smul continuous_const)

/-- **The one-step estimator of the noisy model is measurable** when the pilot and the entries of `Î` are
(`measurable_oneStepEst_of_cov`, `noisy_Sig_continuous`). -/
theorem noisy_measurable_oneStepEst {ηs : P2Vec r}
    {Ihat : ∀ n, EuclideanSpace ℝ (Fin (K n)) → Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ}
    {T : ∀ n, EuclideanSpace ℝ (Fin (K n)) → Fin (q + 1) → ℝ} (hT : ∀ n, Measurable (T n))
    (hI : ∀ n i j, Measurable fun ω => Ihat n ω i j) (n : ℕ) :
    Measurable (oneStepEst (P.noisyCov K x Δ hΔ σ0sq hσ).covData.toExper.sc Ihat T ηs n) :=
  measurable_oneStepEst_of_cov (CovData.isCovExper_toExper _)
    (fun n => P.noisy_Sig_continuous K x Δ hΔ σ0sq hσ n ηs) hT hI n

/-- Covariance data that agree in `Σ`, `Σ'` are the same up to the reference point. -/
lemma _root_.MLEJets.Bridge.CovData.eq_withη {m : ℕ → ℕ} {q' : ℕ} {N : Type*} {C₁ C₂ : CovData m q' N}
    (hS : C₁.Sig = C₂.Sig) (hD : C₁.dSig = C₂.dSig) : C₁ = { C₂ with η₀ := C₁.η₀ } := by
  cases C₁; cases C₂; simp_all

/-- The score field does not depend on the reference point of the log-likelihood ratio (it changes by a constant). -/
theorem _root_.MLEJets.Bridge.CovData.scoreField_withη {m : ℕ → ℕ} {q' : ℕ} {N : Type*} (C : CovData m q' N)
    (η : N) : ({ C with η₀ := η } : CovData m q' N).scoreField = C.scoreField := by
  funext n u e y a
  simp only [CovData.scoreField, CovData.logLik]
  have h : ∀ t : ℝ, Real.log (GaussianLean.Density.mvGaussianPDFReal (C.Sig n (u + t • Pi.single a 1) e) y /
      GaussianLean.Density.mvGaussianPDFReal (C.Sig n 0 η) y) =
      Real.log (GaussianLean.Density.mvGaussianPDFReal (C.Sig n (u + t • Pi.single a 1) e) y /
        GaussianLean.Density.mvGaussianPDFReal (C.Sig n 0 C.η₀) y) +
      (Real.log (GaussianLean.Density.mvGaussianPDFReal (C.Sig n 0 C.η₀) y) -
        Real.log (GaussianLean.Density.mvGaussianPDFReal (C.Sig n 0 η) y)) := fun t => by
    rw [Real.log_div (GaussianLean.Density.mvGaussianPDFReal_pos (C.Sig_pd n _ e) y).ne'
        (GaussianLean.Density.mvGaussianPDFReal_pos (C.Sig_pd n 0 η) y).ne',
      Real.log_div (GaussianLean.Density.mvGaussianPDFReal_pos (C.Sig_pd n _ e) y).ne'
        (GaussianLean.Density.mvGaussianPDFReal_pos (C.Sig_pd n 0 C.η₀) y).ne']
    ring
  simp_rw [h]
  rw [deriv_add_const]

/-- The information field does not depend on the reference point. -/
theorem _root_.MLEJets.Bridge.CovData.infoField_withη {m : ℕ → ℕ} {q' : ℕ} {N : Type*} (C : CovData m q' N)
    (η : N) : ({ C with η₀ := η } : CovData m q' N).infoField = C.infoField := by
  funext n u e
  simp only [CovData.infoField, CovData.scoreField_withη]

/-- **Re-basing the one-step theorem**: if `C₁` is `C₂` with reference point `η`, the one-step statement at the truth
of `C₁` is the one-step statement at `η` for `C₂` (expansion around `Γₙ(η)⁻¹Zₙ(η)`, attainment at `η`). -/
theorem _root_.MLEJets.Bridge.CovData.onestep_rebase {m : ℕ → ℕ} {q' : ℕ} {N : Type*} {C₁ C₂ : CovData m q' N}
    {η : N} (hC : C₁ = { C₂ with η₀ := η }) {T : ∀ n, EuclideanSpace ℝ (Fin (m n)) → Fin q' → ℝ}
    {Ihat : ∀ n, EuclideanSpace ℝ (Fin (m n)) → Matrix (Fin q') (Fin q') ℝ}
    (H : EigBdd (fun n => C₁.info n η) → BddP (Pb C₁.toExper η) (fun n ω => ‖T n ω‖) →
      (∀ i j, ConvP (Pb C₁.toExper η) (fun n ω => Ihat n ω i j - C₁.toExper.I n (T n ω) η i j)) →
      ExpandsUnder C₁.toExper (oneStepEst C₁.toExper.sc Ihat T η) η η ∧
        AttainsAt C₁.toExper (oneStepEst C₁.toExper.sc Ihat T η) η)
    (hEig : EigBdd fun n => C₂.info n η) (hT : BddP (Pb C₂.toExper η) (fun n ω => ‖T n ω‖))
    (hadm : ∀ i j, ConvP (Pb C₂.toExper η) (fun n ω => Ihat n ω i j - C₂.toExper.I n (T n ω) η i j)) :
    ConvP (Pb C₂.toExper η) (fun n ω => ‖oneStepEst C₂.toExper.sc Ihat T η n ω -
        (C₂.toExper.Γ n η)⁻¹ *ᵥ C₂.toExper.Z n η ω‖) ∧
      AttainsAt C₂.toExper (oneStepEst C₂.toExper.sc Ihat T η) η := by
  subst hC
  have hsc : ({ C₂ with η₀ := η } : CovData m q' N).toExper.sc = C₂.toExper.sc := C₂.scoreField_withη η
  have hI : ({ C₂ with η₀ := η } : CovData m q' N).toExper.I = C₂.toExper.I := C₂.infoField_withη η
  rw [hsc, hI] at H
  obtain ⟨h1, h2⟩ := H hEig hT hadm
  exact ⟨h1, h2⟩

/-- **The one-step estimator on the noisy model at every nuisance value `η ∈ H'`** (`thm:part2`(b), one-step part,
"whatever the value of the nuisance"): data from `P_{ϑ₀,η}`, norming `Δ` with (V3), `θ ↦ ∂²log f_{θ,η}` continuous on
`U`, `Γₙ(η)` with eigenvalues bounded above and below, a pilot `O_P(1)` under `P_{ϑ₀,η}` and `Î` admissible at `η`:
the one-step estimator `T + Î⁻¹scₙ(T,η)` satisfies `T₁ = Γₙ(η)⁻¹Zₙ(η) + o_P(1)` under `P_{ϑ₀,η}` and attains the bound
at `η`. Route: `noisy_onestep_eta0` for the re-based family (`rebase`), whose bridge is the original one with `η` as
the reference point (`covData_rebase_Sig`, `covData_rebase_dSig`, `CovData.onestep_rebase`). -/
theorem noisy_onestep_eta [Nontrivial E] (hU : P.U ∈ 𝓝 P.θ0) {D : Set E}
    (hD : Bornology.IsBounded D) (hxD : ∀ n j, x n j ∈ D) (hK : ∀ᶠ n in atTop, 1 ≤ K n)
    (hΔ0 : ∀ a, Tendsto (fun n => Δ n a) atTop (𝓝 0))
    (hnJ : ∃ Cn : ℝ, ∀ᶠ n in atTop, ∀ j : Fin q, Δ n (Fin.castSucc j) ^ 2 * P.Jε K n j ≤ Cn)
    (hnE : ∃ Cn : ℝ, ∀ᶠ n in atTop, Δ n (Fin.last q) ^ 2 * (K n : ℝ) ≤ Cn) {η : P2Vec r} (hη : η ∈ P.H')
    (hD2c : ∀ a ω, ContinuousOn (fun θ => P.D2ℓ a θ η ω) P.U)
    (hEig : EigBdd fun n => (P.noisyCov K x Δ hΔ σ0sq hσ).covData.info n η)
    {T : ∀ n, EuclideanSpace ℝ (Fin (K n)) → Fin (q + 1) → ℝ}
    (hT : BddP (Pb (P.noisyCov K x Δ hΔ σ0sq hσ).covData.toExper η) (fun n ω => ‖T n ω‖))
    {Ihat : ∀ n, EuclideanSpace ℝ (Fin (K n)) → Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ}
    (hadm : ∀ i j, ConvP (Pb (P.noisyCov K x Δ hΔ σ0sq hσ).covData.toExper η)
      (fun n ω => Ihat n ω i j - (P.noisyCov K x Δ hΔ σ0sq hσ).covData.toExper.I n (T n ω) η i j)) :
    ConvP (Pb (P.noisyCov K x Δ hΔ σ0sq hσ).covData.toExper η)
        (fun n ω => ‖oneStepEst (P.noisyCov K x Δ hΔ σ0sq hσ).covData.toExper.sc Ihat T η n ω -
          ((P.noisyCov K x Δ hΔ σ0sq hσ).covData.toExper.Γ n η)⁻¹ *ᵥ
            (P.noisyCov K x Δ hΔ σ0sq hσ).covData.toExper.Z n η ω‖) ∧
      AttainsAt (P.noisyCov K x Δ hΔ σ0sq hσ).covData.toExper
        (oneStepEst (P.noisyCov K x Δ hΔ σ0sq hσ).covData.toExper.sc Ihat T η) η :=
  CovData.onestep_rebase (C₁ := ((P.rebase hη).noisyCov K x Δ hΔ σ0sq hσ).covData)
    (CovData.eq_withη (P.covData_rebase_Sig K x Δ hΔ σ0sq hσ hη) (P.covData_rebase_dSig K x Δ hΔ σ0sq hσ hη))
    (fun hE hT' ha => (P.rebase hη).noisy_onestep_eta0 K x Δ hΔ σ0sq hσ hU hD hxD hK hΔ0 hnJ hnE hD2c hE hT' ha)
    hEig hT hadm

include hσ in
/-- **`thm:part2`(b), one-step part, at every `η ∈ H'`, on quasi-uniform designs, from the paper's assumptions**
(those of `noisy_lamMinimax_paper`) with the natural norming `Δ = diag(Iₙ)^{-1/2}` of the truth, plus: `log f` is
`C²` in `θ` at `η` (`hD2c`), `Γₙ(η)` has eigenvalues in `[c,C]` (field (F4)), a pilot `O_P(1)` under `P_{ϑ₀,η}` and
an admissible `Î`. -/
theorem noisy_onestep_eta_paper (hU : P.U ∈ 𝓝 P.θ0) (hd : 1 ≤ d) (hγd : ∀ j, 2 * P.γ j ≤ d)
    (hslow : SlowVar fun ω : E => Real.exp (P.ℓ P.θ0 P.η0 ω))
    (hdiff : ∀ b, Differentiable ℝ fun ω : E => P.Dℓ P.θ0 P.η0 ω (Pi.single b 1))
    (hgrad : ∃ Cg : ℝ, ∀ b (ω : E),
      ‖fderiv ℝ (fun ω : E => P.Dℓ P.θ0 P.η0 ω (Pi.single b 1)) ω‖ ≤ Cg * wP (P.γ b + 1) ω)
    (hbl : ∃ cb > 0, ∀ᶠ K' : ℝ in atTop, ∀ b, cb * ∫ ω in (closedAnnulus 1 K' : Set E), (1 + ‖ω‖) ^ (-(2 * P.γ b)) ≤
      ∫ ω in (closedAnnulus 1 K' : Set E), P.Dℓ P.θ0 P.η0 ω (Pi.single b 1) ^ 2)
    (hgr : ∃ lam > 0, ∀ᶠ K' : ℝ in atTop, ∀ vj : Fin q → ℝ,
      lam * ∑ b, vj b ^ 2 * ∫ ω in (closedAnnulus 1 K' : Set E), P.Dℓ P.θ0 P.η0 ω (Pi.single b 1) ^ 2 ≤
        ∫ ω in (closedAnnulus 1 K' : Set E), (∑ b, vj b * P.Dℓ P.θ0 P.η0 ω (Pi.single b 1)) ^ 2)
    {D : Set E} (hDi : (interior D).Nonempty) (hx : ∀ n, Function.Injective (x n))
    (hK : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D, ∃ i, dist (x n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))))
    (hD : Bornology.IsBounded D) (hxD : ∀ n j, x n j ∈ D) {η : P2Vec r} (hη : η ∈ P.H')
    (hD2c : ∀ a ω, ContinuousOn (fun θ => P.D2ℓ a θ η ω) P.U)
    (hEig : EigBdd fun n =>
      (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.info n η)
    {T : ∀ n, EuclideanSpace ℝ (Fin (K n)) → Fin (q + 1) → ℝ}
    (hT : BddP (Pb (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.toExper η)
      (fun n ω => ‖T n ω‖))
    {Ihat : ∀ n, EuclideanSpace ℝ (Fin (K n)) → Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ}
    (hadm : ∀ i j, ConvP (Pb (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.toExper η)
      (fun n ω => Ihat n ω i j -
        (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.toExper.I n (T n ω) η i j)) :
    let X := (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.toExper
    ConvP (Pb X η) (fun n ω => ‖oneStepEst X.sc Ihat T η n ω - (X.Γ n η)⁻¹ *ᵥ X.Z n η ω‖) ∧
      AttainsAt X (oneStepEst X.sc Ihat T η) η := by
  intro X
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  obtain ⟨hΔ0, hnJ, hnE⟩ := P.natΔ_V3 K x σ0sq hσ (P2Atoms.triv (q + 1) r K) hD hxD hK hγd
    (P.noisy_hinfo K x σ0sq hσ hd hγd hslow hdiff hgrad hbl hgr hDi hx hK hfill)
  exact P.noisy_onestep_eta K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ hU hD hxD
    (hK.eventually_ge_atTop 1 |>.mono fun n hn => by exact_mod_cast hn) hΔ0 hnJ hnE hη hD2c hEig hT hadm

end Noisy

end P1ScoreFamily

end MLEJets.Bridge
