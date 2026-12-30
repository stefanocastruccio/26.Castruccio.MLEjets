import MLEJets.Bridge.SemiparNoisyWorkingScale_52l
import MLEJets.Bridge.SemiparNoisyScore_52l
import AsymptoticStats.Profile
import MLEJets.GaussianEAbstract
import MLEJets.Bridge.BvmRescale_52q

/-!
# `thm:semipar`(c), measurement error: the working ML expansion centred at the WORKING `Γₙ⁻¹Zₙ`

 proved, for the working ML of branches (ii), (iii), `Δₙ⁻¹(ϑ̂ − ϑ₀) − Γₙ⋆⁻¹Zₙ⋆ → 0` in `P⋆`-probability, with
the centring `Γₙ⋆⁻¹Zₙ⋆` of the `h*`-model in its own norming `Δ⋆`. The paper (supp/semipar.tex, proof of (c)) writes
`Δₙ⁻¹(ϑ̂ − ϑ₀) = Γₙ⁻¹Z⋆ₙ + o_P(1)` with the working family's `Γₙ`; by (a) the working score `Zₙ` at `(ϑ₀,η₀)` differs
from `Z⋆ₙ` by `o_P(1)` under the truth. Here the centring is the working family's own `Γₙ⁻¹Zₙ` at `(ϑ₀,η₀)`, both in
the working norming `Δₙ`:

* `covData_score_congr_52q`, `covData_info_congr_52q` (generic covariance data): if `Σₙ(0,e) = Σ'ₙ(0,η)` and
  `Σ'ₐ(e) = ρₐΣ''ₐ(η)`, the scores and informations scale by `ρ`;
* `noisyCov_Sig_zero_congr_52q`, `noisyCov_dSig_ratio_52q`: the noisy covariance data of a family at `u = 0` does not
  depend on the norming, and its derivative matrices scale with it;
* `augN_noisyDF_slice_52q`, `augN_covData_dSig_slice_52q`: on the slice `ι(η,0)` the augmented derivative matrices are
  the working family's;
* `augN_slice_score_52q`, `augN_slice_info_52q`: the augmented score and information at `ι(η,0)` in the norming `Δ⋆`
  are `(Δ⋆/Δ) ⊙` the working family's at `η` in its norming `Δ`;
* `augN_inv_score_slice_52q`: `(Δ⋆/Δ) ⊙ Γ⋆ₙ(ι(η₀,0))⁻¹Zₙ(ι(η₀,0)) = Γₙ⁻¹Zₙ` (working);
* **`working_centre_52q`**: `Γₙ⁻¹Zₙ − Γₙ⋆⁻¹Zₙ⋆ → 0` in `P⋆`-probability (working family at `(ϑ₀,η₀)`, norming `Δ`);
* **`semipar_noisy_expand_centred_ii_52q`**, **`semipar_noisy_expand_centred_iii_52q`**: the working ML satisfies
  `Δₙ⁻¹(ϑ̂ − ϑ₀) − Γₙ⁻¹Zₙ → 0` in `P⋆`-probability, `Γₙ`, `Zₙ` the WORKING family's at `(ϑ₀,η₀)`.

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

/-- **Scores of covariance data scale with the derivative matrices** (generic). -/
lemma covData_score_congr_52q {m : ℕ → ℕ} {k : ℕ} {N N' : Type*} (C1 : CovData m k N) (C2 : CovData m k N')
    (n : ℕ) (e : N) (η : N') (ρ : Fin k → ℝ) (hS : C1.Sig n 0 e = C2.Sig n 0 η)
    (hD : ∀ a, C1.dSig n e a = ρ a • C2.dSig n η a) (y : EuclideanSpace ℝ (Fin (m n))) :
    C1.score n e y = fun a => ρ a * C2.score n η y a := by
  funext a
  simp only [CovData.score, hS, hD, Matrix.mul_smul, Matrix.smul_mul, trace_smul, smul_eq_mul, quadForm,
    Matrix.smul_mulVec, dotProduct_smul]
  ring

/-- **Informations of covariance data scale with the derivative matrices** (generic). -/
lemma covData_info_congr_52q {m : ℕ → ℕ} {k : ℕ} {N N' : Type*} (C1 : CovData m k N) (C2 : CovData m k N')
    (n : ℕ) (e : N) (η : N') (ρ : Fin k → ℝ) (hS : C1.Sig n 0 e = C2.Sig n 0 η)
    (hD : ∀ a, C1.dSig n e a = ρ a • C2.dSig n η a) (a b : Fin k) :
    C1.info n e a b = ρ a * ρ b * C2.info n η a b := by
  simp only [CovData.info, of_apply, hS, hD, Matrix.mul_smul, Matrix.smul_mul, trace_smul, smul_eq_mul]
  ring

namespace P1ScoreFamily

variable {q r d : ℕ} (P : P1ScoreFamily q (P2Vec r) d) (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
  (σ0sq : ℝ) (hσ : 0 < σ0sq)

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The noisy covariance at `u = 0` does not depend on the norming. -/
lemma noisyCov_Sig_zero_congr_52q (Δ Δ' : ℕ → Fin (q + 1) → ℝ) (hΔ : ∀ n a, 0 < Δ n a) (hΔ' : ∀ n a, 0 < Δ' n a)
    (n : ℕ) (η : P2Vec r) :
    @Eq (Matrix (Fin (K n)) (Fin (K n)) ℝ) ((P.noisyCov K x Δ hΔ σ0sq hσ).covData.Sig n 0 η)
      ((P.noisyCov K x Δ' hΔ' σ0sq hσ).covData.Sig n 0 η) := by
  show (P.noisyCov K x Δ hΔ σ0sq hσ).Sig n (WithLp.toLp 2 0) η = (P.noisyCov K x Δ' hΔ' σ0sq hσ).Sig n
    (WithLp.toLp 2 0) η
  simp only [P2CovData.Sig, noisyCov, WithLp.toLp_zero]
  congr 2
  · funext ω; rw [P.at_zero Δ n η ω, P.at_zero Δ' n η ω]
  · simp

/-- The noisy field derivative is linear in the norming coordinate. -/
lemma noisyDF_norming_52q (Δ : ℕ → Fin (q + 1) → ℝ) (n : ℕ) (η : P2Vec r) (a : Fin (q + 1)) :
    P.noisyDF Δ n η a = fun ω => Δ n a * P.noisyDF (fun _ _ => 1) n η a ω := by
  funext ω
  by_cases h : a = Fin.last q
  · simp [noisyDF, h]
  · simp only [noisyDF, h, dite_false, DrE_single, p3Loc_zero, jetΔ, Fin.castSucc_castPred]
    ring

/-- **The derivative matrices of the noisy covariance data scale with the norming**: `Σ'ₐ = Δₐ G_a` with `G_a` free of
the norming. -/
lemma noisyCov_dSig_norming_52q (Δ : ℕ → Fin (q + 1) → ℝ) (hΔ : ∀ n a, 0 < Δ n a) (n : ℕ) (η : P2Vec r)
    (a : Fin (q + 1)) :
    @Eq (Matrix (Fin (K n)) (Fin (K n)) ℝ) ((P.noisyCov K x Δ hΔ σ0sq hσ).covData.dSig n η a)
      (Δ n a • (P.noisyCov K x (fun _ _ => 1) (fun _ _ => one_pos) σ0sq hσ).covData.dSig n η a) := by
  have hΔa := (hΔ n a).ne'
  show Δ n a • ((Δ n a)⁻¹ • (specCov volume (x n) (P.noisyDF Δ n η a) +
    (if a = Fin.last q then Δ n (Fin.last q) else 0) • 1)) =
    Δ n a • ((1 : ℝ) • ((1 : ℝ)⁻¹ • (specCov volume (x n) (P.noisyDF (fun _ _ => 1) n η a) +
      (if a = Fin.last q then (1 : ℝ) else 0) • 1)))
  rw [P.noisyDF_norming_52q Δ n η a, specCov_const_mul, smul_smul, mul_inv_cancel₀ hΔa, one_smul, inv_one,
    one_smul, one_smul, smul_add, smul_smul]
  congr 1
  split_ifs with h
  · subst h; simp
  · simp

/-- **Ratio form**: `Σ'ₐ` in the norming `Δ` is `(Δₐ/Δ'ₐ)` times `Σ'ₐ` in the norming `Δ'`. -/
lemma noisyCov_dSig_ratio_52q (Δ Δ' : ℕ → Fin (q + 1) → ℝ) (hΔ : ∀ n a, 0 < Δ n a) (hΔ' : ∀ n a, 0 < Δ' n a)
    (n : ℕ) (η : P2Vec r) (a : Fin (q + 1)) :
    @Eq (Matrix (Fin (K n)) (Fin (K n)) ℝ) ((P.noisyCov K x Δ hΔ σ0sq hσ).covData.dSig n η a)
      ((Δ n a / Δ' n a) • (P.noisyCov K x Δ' hΔ' σ0sq hσ).covData.dSig n η a) := by
  have hΔa := (hΔ n a).ne'
  have hΔa' := (hΔ' n a).ne'
  show Δ n a • ((Δ n a)⁻¹ • (specCov volume (x n) (P.noisyDF Δ n η a) +
    (if a = Fin.last q then Δ n (Fin.last q) else 0) • 1)) =
    (Δ n a / Δ' n a) • (Δ' n a • ((Δ' n a)⁻¹ • (specCov volume (x n) (P.noisyDF Δ' n η a) +
    (if a = Fin.last q then Δ' n (Fin.last q) else 0) • 1)))
  rw [smul_smul, mul_inv_cancel₀ hΔa, one_smul, smul_smul (Δ' n a), mul_inv_cancel₀ hΔa', one_smul,
    P.noisyDF_norming_52q Δ n η a, P.noisyDF_norming_52q Δ' n η a, specCov_const_mul, specCov_const_mul,
    smul_add, smul_smul, smul_smul]
  congr 1
  · rw [div_mul_cancel₀ _ hΔa']
  · split_ifs with h
    · subst h; rw [div_mul_cancel₀ _ hΔa']
    · simp

variable {r' : ℕ} (A : AugCoord (P2Vec r) (P2Vec r')) (hs : HStar d P.γ')

local notation "PA" => P.augN A hs

/-- On the slice `ι(η,0)` the augmented field derivative is the working one. -/
lemma augN_noisyDF_slice_52q (Δ : ℕ → Fin (q + 1) → ℝ) (n : ℕ) (η : P2Vec r) (a : Fin (q + 1)) :
    (PA).noisyDF Δ n (A.ι (η, 0)) a = P.noisyDF Δ n η a := by
  funext ω
  by_cases h : a = Fin.last q
  · simp [noisyDF, h]
  · simp only [noisyDF, h, dite_false, DrE_single]
    have e1 : (PA).ℓ (p3Loc (PA).θ0 (jetΔ Δ n) 0) (A.ι (η, 0)) ω = P.ℓ (p3Loc P.θ0 (jetΔ Δ n) 0) η ω :=
      P.augN_ℓ_slice A hs _ _ ω
    have e2 : (PA).Dℓ (p3Loc (PA).θ0 (jetΔ Δ n) 0) (A.ι (η, 0)) ω = P.Dℓ (p3Loc P.θ0 (jetΔ Δ n) 0) η ω := by
      show P.Dℓ _ (A.π₁ (A.ι (η, 0))) ω = _
      rw [A.π₁_ι]
      rfl
    rw [e1, e2]
    have h1 := (Real.exp_pos ((PA).ℓ (PA).θ0 (PA).η0 ω)).ne'
    have h2 := (Real.exp_pos (P.ℓ P.θ0 P.η0 ω)).ne'
    field_simp

/-- On the slice `ι(η,0)` the augmented derivative matrices (same norming) are the working ones. -/
lemma augN_covData_dSig_slice_52q (Δ : ℕ → Fin (q + 1) → ℝ) (hΔ : ∀ n a, 0 < Δ n a) (n : ℕ) (η : P2Vec r)
    (a : Fin (q + 1)) :
    @Eq (Matrix (Fin (K n)) (Fin (K n)) ℝ) (((PA).noisyCov K x Δ hΔ σ0sq hσ).covData.dSig n (A.ι (η, 0)) a)
      ((P.noisyCov K x Δ hΔ σ0sq hσ).covData.dSig n η a) := by
  show Δ n a • ((Δ n a)⁻¹ • (specCov volume (x n) ((PA).noisyDF Δ n (A.ι (η, 0)) a) + _)) =
    Δ n a • ((Δ n a)⁻¹ • (specCov volume (x n) (P.noisyDF Δ n η a) + _))
  rw [P.augN_noisyDF_slice_52q A hs Δ n η a]
  rfl

local notation "ΔA" => P1ScoreFamily.natΔ (P.augN A hs) K x σ0sq

local notation "Δw" => P1ScoreFamily.natΔ P K x σ0sq

local notation "CA" => P1ScoreFamily.noisyCov (P.augN A hs) K x (P1ScoreFamily.natΔ (P.augN A hs) K x σ0sq)
  (P1ScoreFamily.natΔ_pos (P.augN A hs) K x σ0sq) σ0sq hσ

local notation "Cw" => P1ScoreFamily.noisyCov P K x (P1ScoreFamily.natΔ P K x σ0sq)
  (P1ScoreFamily.natΔ_pos P K x σ0sq) σ0sq hσ

/-- The augmented covariance at `(0, ι(η,0))` in the norming `Δ⋆` is the working one at `(0,η)` in the norming `Δ`
(stated at the type `Matrix (Fin (K n)) (Fin (K n)) ℝ`). -/
lemma augN_slice_Sig0_52q (n : ℕ) (η : P2Vec r) :
    @Eq (Matrix (Fin (K n)) (Fin (K n)) ℝ) ((CA).covData.Sig n 0 (A.ι (η, 0))) ((Cw).covData.Sig n 0 η) :=
  @Eq.trans (Matrix (Fin (K n)) (Fin (K n)) ℝ) _
    ((P.noisyCov K x (ΔA) ((PA).natΔ_pos K x σ0sq) σ0sq hσ).covData.Sig n 0 η) _
    (P.augN_noisyCov_Sig_slice A hs K x _ _ σ0sq hσ n 0 η)
    (P.noisyCov_Sig_zero_congr_52q K x σ0sq hσ _ _ _ _ n η)

/-- The augmented derivative matrices at `ι(η,0)` in the norming `Δ⋆` are `Δ⋆ₐ/Δₐ` times the working ones. -/
lemma augN_slice_dSig_52q (n : ℕ) (η : P2Vec r) (a : Fin (q + 1)) :
    @Eq (Matrix (Fin (K n)) (Fin (K n)) ℝ) ((CA).covData.dSig n (A.ι (η, 0)) a)
      (((ΔA) n a / (Δw) n a) • (Cw).covData.dSig n η a) :=
  @Eq.trans (Matrix (Fin (K n)) (Fin (K n)) ℝ) _
    ((P.noisyCov K x (ΔA) ((PA).natΔ_pos K x σ0sq) σ0sq hσ).covData.dSig n η a) _
    (P.augN_covData_dSig_slice_52q K x σ0sq hσ A hs _ _ n η a)
    (P.noisyCov_dSig_ratio_52q K x σ0sq hσ _ _ _ _ n η a)

/-- **The augmented score on the slice is the rescaled working score**: `Z⋆ₙ(ι(η,0)) = (Δ⋆/Δ) ⊙ Zₙ(η)`. -/
lemma augN_slice_score_52q (n : ℕ) (η : P2Vec r) (y : EuclideanSpace ℝ (Fin (K n))) :
    (CA).covData.toExper.Z n (A.ι (η, 0)) y = fun a => (ΔA) n a / (Δw) n a * (Cw).covData.toExper.Z n η y a :=
  covData_score_congr_52q (m := K) (CA).covData (Cw).covData n (A.ι (η, 0)) η (fun a => (ΔA) n a / (Δw) n a)
    (P.augN_slice_Sig0_52q K x σ0sq hσ A hs n η) (fun a => P.augN_slice_dSig_52q K x σ0sq hσ A hs n η a) y

/-- **The augmented information on the slice is the rescaled working information**. -/
lemma augN_slice_info_52q (n : ℕ) (η : P2Vec r) (a b : Fin (q + 1)) :
    (CA).covData.toExper.Γ n (A.ι (η, 0)) a b =
      (ΔA) n a / (Δw) n a * ((ΔA) n b / (Δw) n b) * (Cw).covData.toExper.Γ n η a b :=
  covData_info_congr_52q (m := K) (CA).covData (Cw).covData n (A.ι (η, 0)) η (fun a => (ΔA) n a / (Δw) n a)
    (P.augN_slice_Sig0_52q K x σ0sq hσ A hs n η) (fun a => P.augN_slice_dSig_52q K x σ0sq hσ A hs n η a) a b

/-- **`(Δ⋆/Δ) ⊙ Γ⋆ₙ(ι(η,0))⁻¹Z⋆ₙ(ι(η,0)) = Γₙ(η)⁻¹Zₙ(η)`**: the augmented centring on the slice, rescaled to the
working norming, is the working family's centring at `η`. -/
lemma augN_inv_score_slice_52q (n : ℕ) (η : P2Vec r) (y : EuclideanSpace ℝ (Fin (K n))) :
    (fun a => (ΔA) n a / (Δw) n a * (((CA).covData.toExper.Γ n (A.ι (η, 0)))⁻¹ *ᵥ
      (CA).covData.toExper.Z n (A.ι (η, 0)) y) a) =
      ((Cw).covData.toExper.Γ n η)⁻¹ *ᵥ (Cw).covData.toExper.Z n η y := by
  have hΓ : (CA).covData.toExper.Γ n (A.ι (η, 0)) =
      Matrix.of fun a b => (ΔA) n a / (Δw) n a * ((ΔA) n b / (Δw) n b) * (Cw).covData.toExper.Γ n η a b := by
    ext a b; rw [P.augN_slice_info_52q K x σ0sq hσ A hs n η a b]; rfl
  rw [hΓ, P.augN_slice_score_52q K x σ0sq hσ A hs n η y]
  exact rescale_inv_mulVec_52q (fun a => (ΔA) n a / (Δw) n a)
    (fun a => (div_pos ((PA).natΔ_pos K x σ0sq n a) (P.natΔ_pos K x σ0sq n a)).ne') _ _

set_option maxHeartbeats 800000 in
include hσ in
/-- **The working centring and the `h*`-model centring agree to first order**: with `ass:infoeps` of the working
family (`hjet`) and of the `h*`-model (`hjetA`) at the truth, `Γₙ⁻¹Zₙ − Γₙ⋆⁻¹Zₙ⋆ → 0` in `P⋆`-probability, where
`Γₙ`, `Zₙ` are the WORKING family's information and score at `(ϑ₀,η₀)` in its natural norming `Δₙ` and `Γₙ⋆`, `Zₙ⋆` those
of the `h*`-model at the truth in its natural norming `Δ⋆ₙ` (`thm:lk-main`(c1), (c2) for the augmented family). -/
theorem working_centre_52q (hU : P.U ∈ 𝓝 P.θ0) (hd : 1 ≤ d) (hγd : ∀ j, 2 * P.γ j ≤ d)
    {D : Set E} (hK : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop)
    (hD : Bornology.IsBounded D) (hxD : ∀ n j, x n j ∈ D) (hjet : P.JetInfoLower K x σ0sq)
    (hjetA : (PA).JetInfoLower K x σ0sq) :
    ConvP (Pb (CA).covData.toExper (PA).η0) (fun n (ω : EuclideanSpace ℝ (Fin (K n))) =>
      ‖((Cw).covData.toExper.Γ n P.η0)⁻¹ *ᵥ (Cw).covData.toExper.Z n P.η0 ω -
        ((CA).covData.toExper.Γ n (PA).η0)⁻¹ *ᵥ (CA).covData.toExper.Z n (PA).η0 ω‖) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  have hEig := (PA).noisy_eigBdd_eta_IE1_52b K x σ0sq hσ hd hγd hK hjetA hD hxD (PA).η0_mem hjetA
  have hρ := fun a => P.augN_natΔ_ratio_52f K x σ0sq hσ A hs hU hd hγd hD hxD hK hjet a
  have hc1 := P.augN_c1_raw_52f K x σ0sq hσ A hs hU hd hγd hD hxD hK hjet
  have eA : ∀ n a b, (CA).covData.toExper.Γ n (PA).η0 a b = (ΔA) n a * (ΔA) n b * (PA).rawInfo K x σ0sq n a b :=
    fun n a b => by
      have h := (CA).covData_info (P2Atoms.triv (q + 1) r' K) n a b
      rw [(PA).noisy_info_eq K x σ0sq hσ _ _ (P2Atoms.triv (q + 1) r' K) n] at h
      exact h
  have eP : ∀ n a b, (Cw).covData.toExper.Γ n P.η0 a b = (Δw) n a * (Δw) n b * P.rawInfo K x σ0sq n a b :=
    fun n a b => by
      have h := (Cw).covData_info (P2Atoms.triv (q + 1) r K) n a b
      rw [P.noisy_info_eq K x σ0sq hσ _ _ (P2Atoms.triv (q + 1) r K) n] at h
      exact h
  -- `Γ⋆ₙ(ι(η₀,0)) − Γ⋆ₙ → 0`
  have hΓs : ∀ a b, Tendsto (fun n => (CA).covData.toExper.Γ n (A.ι (P.η0, 0)) a b -
      (CA).covData.toExper.Γ n (PA).η0 a b) atTop (𝓝 0) := fun a b => by
    have h := ((hρ a).mul (hρ b)).mul (hc1 a b).neg
    rw [neg_zero, mul_zero] at h
    refine h.congr fun n => ?_
    rw [P.augN_slice_info_52q K x σ0sq hσ A hs n P.η0 a b, eP, eA]
    have h1 := (P.natΔ_pos K x σ0sq n a).ne'
    have h2 := (P.natΔ_pos K x σ0sq n b).ne'
    field_simp
    ring
  have hEigs : EigBdd (fun n => (CA).covData.toExper.Γ n (A.ι (P.η0, 0))) :=
    MLEJets.MeanE.eigBdd_of_tendsto_sub hEig hΓs
  obtain ⟨c₁, C₁, hc₁, hev₁⟩ := hEig
  obtain ⟨c₂, C₂, hc₂, hev₂⟩ := hEigs
  have hcoer : ∀ᶠ n in atTop, ∀ v, min c₁ c₂ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (CA).covData.toExper.Γ n (PA).η0 *ᵥ v :=
    hev₁.mono fun n hn v => le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _)
      (by simpa using (sq_nonneg ‖v‖).trans (AsymptoticStats.sq_norm_le_dotProduct_self v))) (hn v).1
  have hcoer' : ∀ᶠ n in atTop, ∀ v, min c₁ c₂ * (v ⬝ᵥ v) ≤
      v ⬝ᵥ (CA).covData.toExper.Γ n (A.ι (P.η0, 0)) *ᵥ v :=
    hev₂.mono fun n hn v => le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _)
      (by simpa using (sq_nonneg ‖v‖).trans (AsymptoticStats.sq_norm_le_dotProduct_self v))) (hn v).1
  have hZ := (P.semipar_noisy_score_52l K x σ0sq hσ A hs hU hd hγd hK hD hxD hjetA P.η0_mem).1
  have hZb := bddP_score_of_cov (CovData.isCovExper_toExper (CA).covData) (K := C₁)
    (hev₁.mono fun n hn v => (hn v).2)
  have h1 := AsymptoticStats.convP_inv_mulVec_sub (lt_min hc₁ hc₂) hcoer hcoer' hΓs hZ hZb
  have h2 := convP_rescale_52l h1 (bddP_inv_score_52l (CA).covData ⟨c₁, C₁, hc₁, hev₁⟩) hρ
  refine h2.of_abs_le fun n ω => le_of_eq ?_
  rw [P.augN_inv_score_slice_52q K x σ0sq hσ A hs n P.η0 ω]

set_option maxHeartbeats 800000 in
include hσ in
/-- **`thm:semipar`(c), branch (ii): the working ML expansion centred at the WORKING `Γₙ⁻¹Zₙ`**: with the hypotheses
of `semipar_noisy_expand_working_ii_52l`, for the working ML with the nuisance fixed at `η*` or maximised over `H`,
`Δₙ⁻¹(ϑ̂ − ϑ₀) − Γₙ⁻¹Zₙ → 0` in `P⋆`-probability, `Δₙ`, `Γₙ`, `Zₙ` the working family's natural norming, information
and score at `(ϑ₀,η₀)` (the paper's `Δₙ⁻¹(ϑ̂ − ϑ₀) = Γₙ⁻¹Zₙ + o_P(1)`, with `Zₙ − Zₙ⋆ = o_P(1)` by (a)). -/
theorem semipar_noisy_expand_centred_ii_52q (hU : P.U ∈ 𝓝 P.θ0) (hd : 1 ≤ d) (hγd : ∀ j, 2 * P.γ j ≤ d)
    {D : Set E} (hK : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop)
    (hD : Bornology.IsBounded D) (hxD : ∀ n j, x n j ∈ D) (hjet : P.InfoEpsJet K x σ0sq)
    (hJ : P.JointC2) {H : Set (P2Vec r)} (hHc : IsCompact H) (hHv : Convex ℝ H) (hη₀ : P.η0 ∈ H)
    (hH : H ⊆ P.H') {ηs : P2Vec r} (hηs : ηs ∈ H)
    {Θ : Set (Fin q → ℝ)} (hΘ : Θ ∈ 𝓝 P.θ0)
    (hΘU : ∃ ε > 0, ∀ θ ∈ Θ, ∀ θ' : Fin q → ℝ, ‖θ' - θ‖ < ε → θ' ∈ P.U)
    {Sσ : Set ℝ} (hSc : IsCompact Sσ) (hSpos : Sσ ⊆ Ioi 0) (hS0 : Sσ ∈ 𝓝 σ0sq)
    (hkl : ∃ c C₀ : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ v ∈ (PA).noisyLinSet (ΔA) σ0sq Θ Sσ n,
      c * ‖v‖ ^ 2 - C₀ ≤ (InformationTheory.klDiv
        (multivariateGaussian 0 ((CA).covData.Sig n (noisyLinG (ΔA) σ0sq n v) (PA).η0))
        (multivariateGaussian 0 ((CA).covData.Sig n 0 (PA).η0))).toReal) :
    let X := (CA).covData.toExper
    let Xw := (Cw).covData.toExper
    ∀ H₁ ∈ ({{A.ι (ηs, 0)}, A.ι '' (H ×ˢ {0})} : Set (Set (P2Vec r'))),
      ∀ S : ∀ n, EuclideanSpace ℝ (Fin ((CA).K n)) → (Fin (q + 1) → ℝ) × P2Vec r',
      MaxSel X.L (Pb X (PA).η0) ((PA).noisyLocSetS (ΔA) σ0sq Θ Sσ) H₁ S →
      ConvP (Pb X (PA).η0) (fun n (ω : EuclideanSpace ℝ (Fin (K n))) =>
        ‖(fun a => (ΔA) n a / (Δw) n a * (S n ω).1 a) - (Xw.Γ n P.η0)⁻¹ *ᵥ Xw.Z n P.η0 ω‖) := by
  intro X Xw H₁ hH₁ S hS
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  have hjet' := P.jetInfoLower_of_infoEpsJet hK hγd hjet
  have hjetA := P.augN_jetInfoLower_of_c1_52f K x σ0sq hσ A hs hU hd hγd hD hxD hK hjet'
  have h1 := P.semipar_noisy_expand_working_ii_52l K x σ0sq hσ A hs hU hd hγd hK hD hxD hjet hJ hHc hHv hη₀ hH hηs
    hΘ hΘU hSc hSpos hS0 hkl H₁ hH₁ S hS
  have h2 := P.working_centre_52q K x σ0sq hσ A hs hU hd hγd hK hD hxD hjet' hjetA
  refine AsymptoticStats.ConvP.of_abs_le (AsymptoticStats.ConvP.add h1 h2) fun n ω => ?_
  rw [abs_norm]
  refine (norm_sub_le_norm_sub_add_norm_sub _ ((X.Γ n (PA).η0)⁻¹ *ᵥ X.Z n (PA).η0 ω) _).trans ?_
  rw [norm_sub_rev ((X.Γ n (PA).η0)⁻¹ *ᵥ X.Z n (PA).η0 ω)]
  exact le_abs_self _

set_option maxHeartbeats 800000 in
include hσ in
/-- **`thm:semipar`(c), branch (iii): the working ML expansion centred at the WORKING `Γₙ⁻¹Zₙ`** (designs without
large gaps, `ass:nlnondeg` at the truth): the conclusion of `semipar_noisy_expand_centred_ii_52q`. -/
theorem semipar_noisy_expand_centred_iii_52q (hU : P.U ∈ 𝓝 P.θ0) (hd : 1 ≤ d) (hγd : ∀ j, 2 * P.γ j ≤ d)
    (hnd : P.NlNondegAt P.η0) {D : Set E} (hD : Bornology.IsBounded D) (hQ : QuasiUnifK2 D K x)
    (hK : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop)
    (hJ : P.JointC2) {H : Set (P2Vec r)} (hHc : IsCompact H) (hHv : Convex ℝ H) (hη₀ : P.η0 ∈ H)
    (hH : H ⊆ P.H') {ηs : P2Vec r} (hηs : ηs ∈ H)
    {Θ : Set (Fin q → ℝ)} (hΘ : Θ ∈ 𝓝 P.θ0)
    (hΘU : ∃ ε > 0, ∀ θ ∈ Θ, ∀ θ' : Fin q → ℝ, ‖θ' - θ‖ < ε → θ' ∈ P.U)
    {Sσ : Set ℝ} (hSc : IsCompact Sσ) (hSpos : Sσ ⊆ Ioi 0) (hS0 : Sσ ∈ 𝓝 σ0sq)
    (hkl : ∃ c C₀ : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ v ∈ (PA).noisyLinSet (ΔA) σ0sq Θ Sσ n,
      c * ‖v‖ ^ 2 - C₀ ≤ (InformationTheory.klDiv
        (multivariateGaussian 0 ((CA).covData.Sig n (noisyLinG (ΔA) σ0sq n v) (PA).η0))
        (multivariateGaussian 0 ((CA).covData.Sig n 0 (PA).η0))).toReal) :
    let X := (CA).covData.toExper
    let Xw := (Cw).covData.toExper
    ∀ H₁ ∈ ({{A.ι (ηs, 0)}, A.ι '' (H ×ˢ {0})} : Set (Set (P2Vec r'))),
      ∀ S : ∀ n, EuclideanSpace ℝ (Fin ((CA).K n)) → (Fin (q + 1) → ℝ) × P2Vec r',
      MaxSel X.L (Pb X (PA).η0) ((PA).noisyLocSetS (ΔA) σ0sq Θ Sσ) H₁ S →
      ConvP (Pb X (PA).η0) (fun n (ω : EuclideanSpace ℝ (Fin (K n))) =>
        ‖(fun a => (ΔA) n a / (Δw) n a * (S n ω).1 a) - (Xw.Γ n P.η0)⁻¹ *ᵥ Xw.Z n P.η0 ω‖) := by
  intro X Xw H₁ hH₁ S hS
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  have hjet' : P.JetInfoLower K x σ0sq := by
    obtain ⟨-, D₂, hDi, Ch, hfill⟩ := hQ
    obtain ⟨a, b, c, e, f⟩ := hnd
    exact P.rawInfo_jet_lower_rep K x σ0sq hσ hd hγd a b c e f hDi hK hfill
  have hjetA := P.augN_jetInfoLower_52f K x σ0sq hσ A hs hd hγd hnd hQ hK
  have h1 := P.semipar_noisy_expand_working_iii_52l K x σ0sq hσ A hs hU hd hγd hnd hD hQ hK hJ hHc hHv hη₀ hH hηs
    hΘ hΘU hSc hSpos hS0 hkl H₁ hH₁ S hS
  have h2 := P.working_centre_52q K x σ0sq hσ A hs hU hd hγd hK hD hQ.1 hjet' hjetA
  refine AsymptoticStats.ConvP.of_abs_le (AsymptoticStats.ConvP.add h1 h2) fun n ω => ?_
  rw [abs_norm]
  refine (norm_sub_le_norm_sub_add_norm_sub _ ((X.Γ n (PA).η0)⁻¹ *ᵥ X.Z n (PA).η0 ω) _).trans ?_
  rw [norm_sub_rev ((X.Γ n (PA).η0)⁻¹ *ᵥ X.Z n (PA).η0 ω)]
  exact le_abs_self _

end P1ScoreFamily

end

end MLEJets.Bridge
