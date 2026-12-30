import MLEJets.NlBetaQuNear
import MLEJets.NlBetaRep
import MLEJets.Bridge.L2LogEnvelope

/-!
# `prop:nlbeta`(b),(c), near region, general family: the noisy symbol derivatives and (V2)/(E) on `𝒰ₙ × H`

Paper: `supp/part2.tex`, proof of `prop:nlbeta`(b) and of the near region in (c) (l.594–620):
"(F1)–(F5), (E), (N), (B) by Theorem `thm:lk-verify`, truncated case, with `μ = μ^ε_T`, `e_n = (1+|ω|)^{κₙ}` […]
(V2): […] in centred coordinates `|∂ₐlog f| ≤ Cmₐ` and `|∂ₐ∂_b log f| ≤ Cmₐm_b` (Assumption F(i)–(ii); derivatives of
`∂_τ log f = 1` vanish), with the nuisance bounds, in log-score form."

For a GENERAL `NlBetaFamily` (not only the affine Matérn link) this file builds the derivative data of
the concrete noisy `L²` representation `NlBetaFamily.noisyRepM` (`NlBetaRep.lean`) and proves the log-score bounds
(V2) and (E) on the paper's near region. The field part reuses the noiseless general-family chain of `prop:qumle`
(`DrC`, `D2rN`, `V2_calU`, hypotheses `QuNearF` = ass:F(i) + nuisance bracket, `QuNearF2` = ass:F(ii)); the noise
part is that of the known-smoothness representation (`P1ScoreFamily.noisyDr`).

* `cpt_toLp_52m`: the noisy model's centred point is the noiseless one at the jet part, `cpt(u) = cptN(jetRest u)`.
* `noisyDrB_52m`, `noisyD2rB_52m`: first and second `u`-derivatives of the noisy symbol
  `R_{u,η} = (f_{u,η}/f₀ − 1) ⊕ (σ_ε²(u)/σ₀² − 1)`; `noisyEnvB_52m`: the envelopes
  `mₐ = menvC_a·(1+|ω|)^{2bₙ} ⊕ 0` (jet), `m_e = 0 ⊕ e^κ/σ₀²` (noise variance) — the truncated case of `thm:lk-verify`
  with `e_n = (1+|ω|)^{2bₙ}`, `κₙ = 2bₙ`.
* `noisyRepB_52m`: the representation with these data and `M = C_*Δm`.
* `noisyCalU_52m`: the noisy near region `{u : jet part ∈ 𝒰ₙ (image of Θ_c ∩ {|β−β₀| ≤ bₙ}), |Δₑuₑ/σ₀²| ≤ κ}`.
* **`noisyRepB_r_hasFDerivAt_52m`**, **`noisyRepB_Dr_hasFDerivAt_52m`**: the data are the derivatives.
* **`noisyDrB_zero_52m`**: at `(0,η₀)` the derivative is the noisy symbol derivative `dSymb` (the input `Dr0` of
  `noisy_stab_eta`, `lan_of_l2Rep_L4`).
* **`noisyRepB_V2_52m`**: (V2) on `𝒰ₙ × H`, every frequency, with `C_b = CsN R C_F B_H`.
* **`noisyRepB_HE_52m`**: (E) on `𝒰ₙ × H`.
* **`noisyRepB_localM_52m`**: `LocalM` of the representation from (V3) (the `L²`/`L⁴` envelope integrals and the
  local sup), the balls in `𝒰ₙ`, and ass:F(i)–(ii) (`localM_of_logBounds`).
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBeta

open MeasureTheory Filter Topology Set Metric GaussianLean GaussianLean.Skeleton MLEJets.Bridge
open MLEJets.Bridge.P1ScoreFamily (jetΔ nc)

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

namespace NlBetaFamily

variable {q r : ℕ} (P : NlBetaFamily q r d)

/-- The noisy model's centred point is the noiseless centred point of the jet part. -/
lemma cpt_toLp_52m (L : ℕ → ℝ) (Δ : ℕ → Fin (q + 1) → ℝ) (n : ℕ) (u : Fin (q + 1) → ℝ) :
    P.cpt L Δ n (WithLp.toLp 2 u) = P.cptN L (jetΔ Δ) n (jetRest q u) := by
  simp only [cpt, cptN, cclm_apply]
  rfl

/-- The centred direction of a jet coordinate is `cclm` of the coordinate vector. -/
lemma cdir_eq_cclm_52m (L : ℕ → ℝ) (Δ : ℕ → Fin (q + 1) → ℝ) (n : ℕ) (a : Fin q) :
    P.cdir L Δ n a = P.cclm (L n) (jetΔ Δ n) (Pi.single a 1) := by
  rw [cclm_apply, cdir]
  have := cmap_smul_single P.iτ P.iβ (L n) (jetΔ Δ n) 1 a
  rw [one_smul, one_smul] at this
  rw [this]

/-! ### The derivative data -/

/-- **The first `u`-derivative of the noisy symbol**: `DrC ∘ jetRest` on the field part, `e^{cₙuₑ}cₙ·projₑ` on the
noise part (`cₙ = Δₙₑ/σ₀²`). -/
def noisyDrB_52m (L : ℕ → ℝ) (Δ : ℕ → Fin (q + 1) → ℝ) (σ0sq : ℝ) (n : ℕ) (u : Fin (q + 1) → ℝ) (η : P2Vec r) :
    (E × Fin 2) ⊕ ℕ → ((Fin (q + 1) → ℝ) →L[ℝ] ℝ) :=
  Sum.elim (fun p => (P.DrC L (jetΔ Δ) n (jetRest q u) η p.1).comp (jetRest q))
    fun _ => (Real.exp (nc Δ σ0sq n * u (Fin.last q)) * nc Δ σ0sq n) • ContinuousLinearMap.proj (Fin.last q)

/-- **The second `u`-derivative of the noisy symbol** (`D2rN` on the field part, given the second derivative `D²ℓ`
of the log-density). -/
def noisyD2rB_52m (D2ℓ : (Fin q → ℝ) → P2Vec r → E → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ)) (L : ℕ → ℝ)
    (Δ : ℕ → Fin (q + 1) → ℝ) (σ0sq : ℝ) (n : ℕ) (a : Fin (q + 1)) (u : Fin (q + 1) → ℝ) (η : P2Vec r) :
    (E × Fin 2) ⊕ ℕ → ((Fin (q + 1) → ℝ) →L[ℝ] ℝ) :=
  Sum.elim (fun p => if h : a = Fin.last q then 0 else
      (P.D2rN D2ℓ L (jetΔ Δ) n (a.castPred h) (jetRest q u) η p.1).comp (jetRest q))
    fun _ => if a = Fin.last q then
      (Real.exp (nc Δ σ0sq n * u (Fin.last q)) * nc Δ σ0sq n * nc Δ σ0sq n) • ContinuousLinearMap.proj (Fin.last q)
      else 0

/-- **The envelopes** (truncated case, `e_n = (1+|ω|)^{2bₙ}`): `menvC_a·e_n ⊕ 0` for a jet coordinate `a`
(`menvC`: `1` for `τ`, `1 + |log(1+|ω|) − Lₙ|` for `β`, `w_j` otherwise), `0 ⊕ e^κ/σ₀²` for the noise variance. -/
def noisyEnvB_52m (w : Fin q → E → ℝ) (L : ℕ → ℝ) (b : ℕ → ℝ) (σ0sq κ : ℝ) (n : ℕ) (a : Fin (q + 1)) :
    (E × Fin 2) ⊕ ℕ → ℝ :=
  Sum.elim (fun p => if h : a = Fin.last q then 0 else
      P.menvC w L n (a.castPred h) p.1 * (1 + ‖p.1‖) ^ (2 * b n))
    fun _ => if a = Fin.last q then Real.exp κ / σ0sq else 0

/-- **The concrete noisy representation of the family with these data**, envelopes `M = C_*·Δ·m`. -/
def noisyRepB_52m (D2ℓ : (Fin q → ℝ) → P2Vec r → E → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ)) (w : Fin q → E → ℝ)
    (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → E) (Δ : ℕ → Fin (q + 1) → ℝ) (hΔ : ∀ n a, 0 < Δ n a)
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (b : ℕ → ℝ) (κ Cs : ℝ) :
    L2Rep (q + 1) (P2Vec r) K ((E × Fin 2) ⊕ ℕ) :=
  P.noisyRepM L K xd Δ hΔ σ0sq hσ (P.noisyDrB_52m L Δ σ0sq) (P.noisyD2rB_52m D2ℓ L Δ σ0sq)
    (fun n a z => Cs * (Δ n a * P.noisyEnvB_52m w L b σ0sq κ n a z))

/-- **The noisy near region** `{u : jet part in 𝒰ₙ = {ϑ(n,·) ∈ Θ_c, |Δ_βu_β| ≤ bₙ}, |cₙuₑ| ≤ κ}`: the image of
`(Θ_c ∩ {|β−β₀| ≤ bₙ}) × {σ₀²e^{t} : |t| ≤ κ}` in centred local coordinates. -/
def noisyCalU_52m (L : ℕ → ℝ) (Δ : ℕ → Fin (q + 1) → ℝ) (σ0sq : ℝ) (Θc : Set (Fin q → ℝ)) (b : ℕ → ℝ) (κ : ℝ)
    (n : ℕ) : Set (Fin (q + 1) → ℝ) :=
  {u | jetRest q u ∈ P.calU L (jetΔ Δ) Θc b n ∧ |nc Δ σ0sq n * u (Fin.last q)| ≤ κ}

/-! ### Evaluations on coordinate vectors -/

lemma noisyDrB_inl_52m (L : ℕ → ℝ) (Δ : ℕ → Fin (q + 1) → ℝ) (σ0sq : ℝ) (n : ℕ) (u : Fin (q + 1) → ℝ)
    (η : P2Vec r) (p : E × Fin 2) (a : Fin (q + 1)) :
    P.noisyDrB_52m L Δ σ0sq n u η (Sum.inl p) (Pi.single a 1) = if h : a = Fin.last q then 0 else
      P.DrC L (jetΔ Δ) n (jetRest q u) η p.1 (Pi.single (a.castPred h) 1) := by
  by_cases h : a = Fin.last q
  · subst h; simp [noisyDrB_52m, jetRest_single_last]
  · simp [noisyDrB_52m, h, jetRest_single_ne h]

lemma noisyDrB_inr_52m (L : ℕ → ℝ) (Δ : ℕ → Fin (q + 1) → ℝ) (σ0sq : ℝ) (n : ℕ) (u : Fin (q + 1) → ℝ)
    (η : P2Vec r) (j : ℕ) (a : Fin (q + 1)) :
    P.noisyDrB_52m L Δ σ0sq n u η (Sum.inr j) (Pi.single a 1) = if a = Fin.last q then
      Real.exp (nc Δ σ0sq n * u (Fin.last q)) * nc Δ σ0sq n else 0 := by
  by_cases h : a = Fin.last q
  · subst h; simp [noisyDrB_52m]
  · simp [noisyDrB_52m, h, Ne.symm h]

lemma noisyD2rB_inl_52m (D2ℓ : (Fin q → ℝ) → P2Vec r → E → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ)) (L : ℕ → ℝ)
    (Δ : ℕ → Fin (q + 1) → ℝ) (σ0sq : ℝ) (n : ℕ) (a : Fin (q + 1)) (u : Fin (q + 1) → ℝ) (η : P2Vec r)
    (p : E × Fin 2) (b : Fin (q + 1)) :
    P.noisyD2rB_52m D2ℓ L Δ σ0sq n a u η (Sum.inl p) (Pi.single b 1) = if h : a = Fin.last q then 0 else
      if h' : b = Fin.last q then 0 else
        P.D2rN D2ℓ L (jetΔ Δ) n (a.castPred h) (jetRest q u) η p.1 (Pi.single (b.castPred h') 1) := by
  by_cases h : a = Fin.last q
  · simp [noisyD2rB_52m, h]
  · by_cases h' : b = Fin.last q
    · subst h'; simp [noisyD2rB_52m, h, jetRest_single_last]
    · simp [noisyD2rB_52m, h, h', jetRest_single_ne h']

lemma noisyD2rB_inr_52m (D2ℓ : (Fin q → ℝ) → P2Vec r → E → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ)) (L : ℕ → ℝ)
    (Δ : ℕ → Fin (q + 1) → ℝ) (σ0sq : ℝ) (n : ℕ) (a : Fin (q + 1)) (u : Fin (q + 1) → ℝ) (η : P2Vec r) (j : ℕ)
    (b : Fin (q + 1)) :
    P.noisyD2rB_52m D2ℓ L Δ σ0sq n a u η (Sum.inr j) (Pi.single b 1) = if a = Fin.last q ∧ b = Fin.last q then
      Real.exp (nc Δ σ0sq n * u (Fin.last q)) * nc Δ σ0sq n * nc Δ σ0sq n else 0 := by
  by_cases h : a = Fin.last q
  · by_cases h' : b = Fin.last q
    · subst h h'; simp [noisyD2rB_52m]
    · simp [noisyD2rB_52m, h, h', Ne.symm h']
  · simp [noisyD2rB_52m, h]

/-! ### The data are the derivatives -/

variable (D2ℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ))
  (w : Fin q → EuclideanSpace ℝ (Fin d) → ℝ)
  (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (Δ : ℕ → Fin (q + 1) → ℝ) (hΔ : ∀ n a, 0 < Δ n a)
  (σ0sq : ℝ) (hσ : 0 < σ0sq) (b : ℕ → ℝ) (κ Cs : ℝ)

/-- The field symbol of the representation is the noiseless ratio at the jet part. -/
lemma noisyRepB_r_inl_52m (n : ℕ) (u : Fin (q + 1) → ℝ) (η : P2Vec r) (p : E × Fin 2) :
    (P.noisyRepB_52m D2ℓ w L K xd Δ hΔ σ0sq hσ b κ Cs).r n u η (Sum.inl p) =
      (P.p1CovC L K xd (jetΔ Δ)).F n (jetRest q u) η p.1 / (P.p1CovC L K xd (jetΔ Δ)).f0 p.1 - 1 := by
  show Real.exp (P.ℓ (P.cpt L Δ n (WithLp.toLp 2 u)) η p.1) / P.f0 p.1 - 1 = _
  rw [P.cpt_toLp_52m]
  rfl

/-- **The first derivative**: `noisyDrB_52m` is the Fréchet derivative of the noisy symbol in `u`, everywhere. -/
theorem noisyRepB_r_hasFDerivAt_52m (n : ℕ) (u : Fin (q + 1) → ℝ) (η : P2Vec r) (z : (E × Fin 2) ⊕ ℕ) :
    HasFDerivAt (fun v => (P.noisyRepB_52m D2ℓ w L K xd Δ hΔ σ0sq hσ b κ Cs).r n v η z)
      ((P.noisyRepB_52m D2ℓ w L K xd Δ hΔ σ0sq hσ b κ Cs).Dr n u η z) u := by
  cases z with
  | inl p =>
    have h := (P.hasFDerivAt_r L K xd (jetΔ Δ) n (jetRest q u) η p.1).comp u (jetRest q).hasFDerivAt
    have e : (fun v => (P.noisyRepB_52m D2ℓ w L K xd Δ hΔ σ0sq hσ b κ Cs).r n v η (Sum.inl p)) =
        (fun u' => (P.p1CovC L K xd (jetΔ Δ)).F n u' η p.1 / (P.p1CovC L K xd (jetΔ Δ)).f0 p.1 - 1) ∘
          (jetRest q) := by
      funext v; exact P.noisyRepB_r_inl_52m D2ℓ w L K xd Δ hΔ σ0sq hσ b κ Cs n v η p
    rw [e]
    exact h
  | inr j =>
    show HasFDerivAt (fun v : Fin (q + 1) → ℝ => σ0sq * Real.exp (Δ n (Fin.last q) * v (Fin.last q) / σ0sq) /
        σ0sq - 1) ((Real.exp (nc Δ σ0sq n * u (Fin.last q)) * nc Δ σ0sq n) •
          ContinuousLinearMap.proj (Fin.last q)) u
    have hp := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (q + 1) => ℝ) (Fin.last q)).hasFDerivAt
      (x := u)
    have h := ((hp.const_mul (nc Δ σ0sq n)).exp).sub_const 1
    refine (h.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun v => ?_)
    · ext w'; simp; ring
    · simp only [ContinuousLinearMap.proj_apply, nc]
      rw [mul_div_cancel_left₀ _ hσ.ne']
      ring_nf

/-- **The second derivative**: `noisyD2rB_52m` is the derivative of `u ↦ ∂_{u_a}R`, wherever `D²ℓ` is the
derivative of the score at the centred point. -/
theorem noisyRepB_Dr_hasFDerivAt_52m (n : ℕ) (u : Fin (q + 1) → ℝ) (η : P2Vec r)
    (hD2 : ∀ ω a, HasFDerivAt (fun t => P.Dℓ t η ω (Pi.single a 1))
      (D2ℓ (P.cptN L (jetΔ Δ) n (jetRest q u)) η ω a) (P.cptN L (jetΔ Δ) n (jetRest q u)))
    (z : (E × Fin 2) ⊕ ℕ) (a : Fin (q + 1)) :
    HasFDerivAt (fun v => (P.noisyRepB_52m D2ℓ w L K xd Δ hΔ σ0sq hσ b κ Cs).Dr n v η z (Pi.single a 1))
      ((P.noisyRepB_52m D2ℓ w L K xd Δ hΔ σ0sq hσ b κ Cs).D2r n a u η z) u := by
  cases z with
  | inl p =>
    show HasFDerivAt (fun v => P.noisyDrB_52m L Δ σ0sq n v η (Sum.inl p) (Pi.single a 1))
      (P.noisyD2rB_52m D2ℓ L Δ σ0sq n a u η (Sum.inl p)) u
    simp_rw [P.noisyDrB_inl_52m]
    by_cases h : a = Fin.last q
    · simp only [h, dite_true, noisyD2rB_52m, Sum.elim_inl]; exact hasFDerivAt_const _ _
    · simp only [h, dite_false, noisyD2rB_52m, Sum.elim_inl]
      exact (P.hasFDerivAt_DrN D2ℓ L K xd (jetΔ Δ) n (jetRest q u) η hD2 p.1 (a.castPred h)).comp u
        (jetRest q).hasFDerivAt
  | inr j =>
    show HasFDerivAt (fun v => P.noisyDrB_52m L Δ σ0sq n v η (Sum.inr j) (Pi.single a 1))
      (P.noisyD2rB_52m D2ℓ L Δ σ0sq n a u η (Sum.inr j)) u
    simp_rw [P.noisyDrB_inr_52m]
    by_cases h : a = Fin.last q
    · simp only [h, ite_true, noisyD2rB_52m, Sum.elim_inr]
      have hp := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (q + 1) => ℝ) (Fin.last q)).hasFDerivAt
        (x := u)
      have h2 := ((hp.const_mul (nc Δ σ0sq n)).exp).mul_const (nc Δ σ0sq n)
      refine h2.congr_fderiv ?_
      ext w'; simp; ring
    · simp only [h, ite_false, noisyD2rB_52m, Sum.elim_inr]; exact hasFDerivAt_const _ _

/-- **`Dr0`**: at `(0,η₀)` the derivative data are the noisy symbol derivative `dSymb` of the model (the input `hDr0`
of `noisy_stab_eta(_rates)` and of `lan_of_l2Rep_L4`). -/
theorem noisyDrB_zero_52m (n : ℕ) (a : Fin (q + 1)) (z : (E × Fin 2) ⊕ ℕ) :
    P.noisyDrB_52m L Δ σ0sq n 0 P.η0 z (Pi.single a 1) =
      P2CovData.dSymb (P.noisyBase L K xd Δ hΔ σ0sq hσ) n a z := by
  cases z with
  | inl p =>
    rw [P.noisyDrB_inl_52m]
    simp only [P2CovData.dSymb, Sum.elim_inl]
    by_cases h : a = Fin.last q
    · subst h
      simp [NlBetaFamily.noisyCov, NlBetaFamily.noisyDF]
    · simp only [h, dite_false]
      have hR : jetRest q (0 : Fin (q + 1) → ℝ) = 0 := map_zero _
      rw [hR]
      show (Real.exp (P.ℓ (P.cptN L (jetΔ Δ) n 0) P.η0 p.1) / P.f0 p.1) *
          P.Dℓ (P.cptN L (jetΔ Δ) n 0) P.η0 p.1 (P.cclm (L n) (jetΔ Δ n) (Pi.single (a.castPred h) 1)) =
        P.noisyDF L Δ n P.η0 a p.1 / P.f0 p.1
      simp only [noisyDF, h, dite_false, P.cptN_zero]
      rw [P.cdir_eq_cclm_52m]
      ring
  | inr j =>
    rw [P.noisyDrB_inr_52m]
    simp only [P2CovData.dSymb, Sum.elim_inr, Pi.zero_apply, mul_zero, Real.exp_zero, one_mul]
    by_cases h : a = Fin.last q
    · subst h; simp [NlBetaFamily.noisyCov, nc]
    · simp [NlBetaFamily.noisyCov, h]

/-! ### (V2) and (E) on the noisy near region -/

include hσ in
lemma noisyEnvB_nonneg_52m (hw0 : ∀ j ω, 0 ≤ w j ω) (hb0 : ∀ n, 0 ≤ b n) (n : ℕ) (a : Fin (q + 1))
    (z : (E × Fin 2) ⊕ ℕ) : 0 ≤ P.noisyEnvB_52m w L b σ0sq κ n a z := by
  cases z with
  | inl p =>
    by_cases h : a = Fin.last q
    · simp [noisyEnvB_52m, h]
    · simp only [noisyEnvB_52m, Sum.elim_inl, h, dite_false]
      exact mul_nonneg (P.menvC_nonneg w hw0 L n _ p.1) (by positivity)
  | inr j =>
    by_cases h : a = Fin.last q
    · simp only [noisyEnvB_52m, Sum.elim_inr, h, ite_true]; exact div_nonneg (Real.exp_pos _).le hσ.le
    · simp [noisyEnvB_52m, h]

/-- **(V2) on the noisy near region × `H`, at every frequency** (truncated case): for `u ∈ 𝒰ₙ`, `η ∈ H`,
`|∂ₐR| ≤ C_b(Δₐmₐ)` and `|∂_b∂ₐR| ≤ C_b(Δₐmₐ)(Δ_bm_b)` with `C_b = CsN R C_F B_H`, from ass:F(i)–(ii) on `Θ_c × H`
and the nuisance bracket (`QuNearF`, `QuNearF2`), `bₙ ≥ 0`, `κ ≥ 0`. -/
theorem noisyRepB_V2_52m {Θc : Set (Fin q → ℝ)} {H : Set (P2Vec r)} {R CF BH : ℝ}
    (hN : P.QuNearF Θc H w R CF BH) (hN2 : P.QuNearF2 Θc H w CF D2ℓ) (hb0 : ∀ n, 0 ≤ b n) (hκ : 0 ≤ κ)
    {n : ℕ} {u : Fin (q + 1) → ℝ} (hu : u ∈ P.noisyCalU_52m L Δ σ0sq Θc b κ n) {η : P2Vec r} (hη : η ∈ H)
    (z : (E × Fin 2) ⊕ ℕ) :
    (∀ a, |(P.noisyRepB_52m D2ℓ w L K xd Δ hΔ σ0sq hσ b κ Cs).Dr n u η z (Pi.single a 1)| ≤
      CsN R CF BH * (Δ n a * P.noisyEnvB_52m w L b σ0sq κ n a z)) ∧
    (∀ a a', |(P.noisyRepB_52m D2ℓ w L K xd Δ hΔ σ0sq hσ b κ Cs).D2r n a u η z (Pi.single a' 1)| ≤
      CsN R CF BH * ((Δ n a * P.noisyEnvB_52m w L b σ0sq κ n a z) *
        (Δ n a' * P.noisyEnvB_52m w L b σ0sq κ n a' z))) := by
  have hCF0 : 0 ≤ CF := hN.CF_nonneg
  have hCs1 : 1 ≤ CsN R CF BH := le_max_right _ _
  have hCsB : Real.exp ((1 + CF) * R + BH) * (CF + max CF 2 ^ 2) ≤ CsN R CF BH := le_max_left _ _
  have hCb : max CF 2 ≤ CF + max CF 2 ^ 2 := by
    have : 2 ≤ max CF 2 := le_max_right _ _
    nlinarith
  have hE0 : 0 ≤ Real.exp ((1 + CF) * R + BH) := (Real.exp_pos _).le
  cases z with
  | inl p =>
    set ω := p.1
    have hen : 1 ≤ (1 + ‖ω‖) ^ (2 * b n) :=
      Real.one_le_rpow (by linarith [norm_nonneg ω]) (by linarith [hb0 n])
    obtain ⟨h1, h2⟩ := P.V2_calU L K xd (jetΔ Δ) hN hN2 b hu.1 hη ω
    have hΔa : ∀ a (h : a ≠ Fin.last q), |jetΔ Δ n (a.castPred h)| = Δ n a := fun a h => by
      simp only [jetΔ, Fin.castSucc_castPred]; exact abs_of_pos (hΔ n a)
    refine ⟨fun a => ?_, fun a a' => ?_⟩
    · show |P.noisyDrB_52m L Δ σ0sq n u η (Sum.inl p) (Pi.single a 1)| ≤ _
      rw [P.noisyDrB_inl_52m]
      by_cases h : a = Fin.last q
      · simp [h, noisyEnvB_52m]
      · simp only [h, dite_false, noisyEnvB_52m, Sum.elim_inl]
        refine (h1 (a.castPred h)).trans ?_
        rw [hΔa a h]
        have hm := P.menvC_nonneg w hN.w0 L n (a.castPred h) ω
        have hp : 0 ≤ Δ n a * P.menvC w L n (a.castPred h) ω * (1 + ‖ω‖) ^ (2 * b n) := by
          have := (hΔ n a).le; positivity
        calc Real.exp ((1 + CF) * R + BH) * max CF 2 * (Δ n a * P.menvC w L n (a.castPred h) ω) *
              (1 + ‖ω‖) ^ (2 * b n)
            = (Real.exp ((1 + CF) * R + BH) * max CF 2) *
                (Δ n a * P.menvC w L n (a.castPred h) ω * (1 + ‖ω‖) ^ (2 * b n)) := by ring
          _ ≤ CsN R CF BH * (Δ n a * P.menvC w L n (a.castPred h) ω * (1 + ‖ω‖) ^ (2 * b n)) := by
              refine mul_le_mul_of_nonneg_right ?_ hp
              exact (mul_le_mul_of_nonneg_left hCb hE0).trans hCsB
          _ = _ := by ring
    · show |P.noisyD2rB_52m D2ℓ L Δ σ0sq n a u η (Sum.inl p) (Pi.single a' 1)| ≤ _
      rw [P.noisyD2rB_inl_52m]
      by_cases h : a = Fin.last q
      · simp only [h, dite_true, abs_zero]
        exact mul_nonneg (le_trans zero_le_one hCs1) (mul_nonneg
          (mul_nonneg (hΔ n _).le (P.noisyEnvB_nonneg_52m w L σ0sq hσ b κ hN.w0 hb0 n _ _))
          (mul_nonneg (hΔ n _).le (P.noisyEnvB_nonneg_52m w L σ0sq hσ b κ hN.w0 hb0 n _ _)))
      · by_cases h' : a' = Fin.last q
        · simp only [h, h', dite_true, dite_false, abs_zero]
          exact mul_nonneg (le_trans zero_le_one hCs1) (mul_nonneg
            (mul_nonneg (hΔ n _).le (P.noisyEnvB_nonneg_52m w L σ0sq hσ b κ hN.w0 hb0 n _ _))
            (mul_nonneg (hΔ n _).le (P.noisyEnvB_nonneg_52m w L σ0sq hσ b κ hN.w0 hb0 n _ _)))
        · simp only [h, h', dite_false, noisyEnvB_52m, Sum.elim_inl]
          refine (h2 (a.castPred h) (a'.castPred h')).trans ?_
          rw [hΔa a h, hΔa a' h']
          set ma := P.menvC w L n (a.castPred h) ω
          set mb := P.menvC w L n (a'.castPred h') ω
          set en := (1 + ‖ω‖) ^ (2 * b n)
          have hma := P.menvC_nonneg w hN.w0 L n (a.castPred h) ω
          have hmb := P.menvC_nonneg w hN.w0 L n (a'.castPred h') ω
          have hx : 0 ≤ (Δ n a * ma) * (Δ n a' * mb) := by
            have := (hΔ n a).le; have := (hΔ n a').le; positivity
          calc Real.exp ((1 + CF) * R + BH) * (CF + max CF 2 ^ 2) * ((Δ n a * ma) * (Δ n a' * mb)) * en
              ≤ CsN R CF BH * ((Δ n a * ma) * (Δ n a' * mb)) * en :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCsB hx) (by linarith)
            _ ≤ CsN R CF BH * ((Δ n a * ma) * (Δ n a' * mb)) * (en * en) := by
                refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (by linarith) hx)
                nlinarith
            _ = _ := by ring
  | inr j =>
    have hc0 : 0 ≤ nc Δ σ0sq n := div_nonneg (hΔ n _).le hσ.le
    have hex : Real.exp (nc Δ σ0sq n * u (Fin.last q)) ≤ Real.exp κ :=
      Real.exp_le_exp.2 ((le_abs_self _).trans hu.2)
    have hκ1 : 1 ≤ Real.exp κ := Real.one_le_exp hκ
    have hΔe : Δ n (Fin.last q) * (Real.exp κ / σ0sq) = Real.exp κ * nc Δ σ0sq n := by
      simp only [nc]; ring
    refine ⟨fun a => ?_, fun a a' => ?_⟩
    · show |P.noisyDrB_52m L Δ σ0sq n u η (Sum.inr j) (Pi.single a 1)| ≤ _
      rw [P.noisyDrB_inr_52m]
      by_cases h : a = Fin.last q
      · subst h
        simp only [ite_true, noisyEnvB_52m, Sum.elim_inr]
        rw [abs_of_nonneg (mul_nonneg (Real.exp_pos _).le hc0), hΔe]
        calc Real.exp (nc Δ σ0sq n * u (Fin.last q)) * nc Δ σ0sq n ≤ Real.exp κ * nc Δ σ0sq n :=
              mul_le_mul_of_nonneg_right hex hc0
          _ ≤ CsN R CF BH * (Real.exp κ * nc Δ σ0sq n) :=
              le_mul_of_one_le_left (mul_nonneg (by positivity) hc0) hCs1
      · simp [h, noisyEnvB_52m]
    · show |P.noisyD2rB_52m D2ℓ L Δ σ0sq n a u η (Sum.inr j) (Pi.single a' 1)| ≤ _
      rw [P.noisyD2rB_inr_52m]
      by_cases h : a = Fin.last q ∧ a' = Fin.last q
      · obtain ⟨rfl, rfl⟩ := h
        simp only [and_self, ite_true, noisyEnvB_52m, Sum.elim_inr]
        rw [abs_of_nonneg (by positivity), hΔe]
        have hk : Real.exp κ ≤ Real.exp κ * Real.exp κ := le_mul_of_one_le_left (by positivity) hκ1
        calc Real.exp (nc Δ σ0sq n * u (Fin.last q)) * nc Δ σ0sq n * nc Δ σ0sq n
            ≤ Real.exp κ * nc Δ σ0sq n * nc Δ σ0sq n := by gcongr
          _ ≤ (Real.exp κ * Real.exp κ) * nc Δ σ0sq n * nc Δ σ0sq n := by gcongr
          _ = (Real.exp κ * nc Δ σ0sq n) * (Real.exp κ * nc Δ σ0sq n) := by ring
          _ ≤ CsN R CF BH * ((Real.exp κ * nc Δ σ0sq n) * (Real.exp κ * nc Δ σ0sq n)) :=
              le_mul_of_one_le_left (by positivity) hCs1
      · simp only [h, ↓reduceIte, abs_zero]
        exact mul_nonneg (le_trans zero_le_one hCs1) (mul_nonneg
          (mul_nonneg (hΔ n _).le (P.noisyEnvB_nonneg_52m w L σ0sq hσ b κ hN.w0 hb0 n _ _))
          (mul_nonneg (hΔ n _).le (P.noisyEnvB_nonneg_52m w L σ0sq hσ b κ hN.w0 hb0 n _ _)))

/-- **The `hV2` input of `hE_of_bounds`/`localM_of_logBounds` on the noisy near region × `H`**: derivatives and the
(V2) bounds with `C_b = CsN R C_F B_H`. -/
theorem noisyRepB_V2full_52m {Θc : Set (Fin q → ℝ)} {H : Set (P2Vec r)} {R CF BH : ℝ}
    (hN : P.QuNearF Θc H w R CF BH) (hN2 : P.QuNearF2 Θc H w CF D2ℓ) (hb0 : ∀ n, 0 ≤ b n) (hκ : 0 ≤ κ)
    (n : ℕ) : ∀ u ∈ P.noisyCalU_52m L Δ σ0sq Θc b κ n, ∀ η ∈ H, ∀ z,
      HasFDerivAt (fun v => (P.noisyRepB_52m D2ℓ w L K xd Δ hΔ σ0sq hσ b κ Cs).r n v η z)
        ((P.noisyRepB_52m D2ℓ w L K xd Δ hΔ σ0sq hσ b κ Cs).Dr n u η z) u ∧
      (∀ a, HasFDerivAt (fun v => (P.noisyRepB_52m D2ℓ w L K xd Δ hΔ σ0sq hσ b κ Cs).Dr n v η z (Pi.single a 1))
        ((P.noisyRepB_52m D2ℓ w L K xd Δ hΔ σ0sq hσ b κ Cs).D2r n a u η z) u) ∧
      (∀ a, |(P.noisyRepB_52m D2ℓ w L K xd Δ hΔ σ0sq hσ b κ Cs).Dr n u η z (Pi.single a 1)| ≤
        CsN R CF BH * (Δ n a * P.noisyEnvB_52m w L b σ0sq κ n a z)) ∧
      (∀ a a', |(P.noisyRepB_52m D2ℓ w L K xd Δ hΔ σ0sq hσ b κ Cs).D2r n a u η z (Pi.single a' 1)| ≤
        CsN R CF BH * ((Δ n a * P.noisyEnvB_52m w L b σ0sq κ n a z) *
          (Δ n a' * P.noisyEnvB_52m w L b σ0sq κ n a' z))) := by
  intro u hu η hη z
  obtain ⟨h1, h2⟩ := P.noisyRepB_V2_52m D2ℓ w L K xd Δ hΔ σ0sq hσ b κ Cs hN hN2 hb0 hκ hu hη z
  exact ⟨P.noisyRepB_r_hasFDerivAt_52m D2ℓ w L K xd Δ hΔ σ0sq hσ b κ Cs n u η z,
    P.noisyRepB_Dr_hasFDerivAt_52m D2ℓ w L K xd Δ hΔ σ0sq hσ b κ Cs n u η
      (fun ω a => hN2.D2 _ hu.1.1 η hη ω a) z, h1, h2⟩

/-- **(E) on the noisy near region × `H`** (`thm:lk-verify`, truncated case), for any envelope constant
`C_* ≥ max(CsN R C_F B_H, 1)`. -/
theorem noisyRepB_HE_52m {Θc : Set (Fin q → ℝ)} {H : Set (P2Vec r)} {R CF BH : ℝ}
    (hN : P.QuNearF Θc H w R CF BH) (hN2 : P.QuNearF2 Θc H w CF D2ℓ) (hb0 : ∀ n, 0 ≤ b n) (hκ : 0 ≤ κ)
    (hCs : max (CsN R CF BH) 1 ≤ Cs) :
    (P.noisyRepB_52m D2ℓ w L K xd Δ hΔ σ0sq hσ b κ Cs).HE (P.noisyCalU_52m L Δ σ0sq Θc b κ) H :=
  (P.noisyRepB_52m D2ℓ w L K xd Δ hΔ σ0sq hσ b κ Cs).hE_of_bounds hCs (fun n a z => rfl)
    (fun n a z => mul_nonneg (hΔ n a).le (P.noisyEnvB_nonneg_52m w L σ0sq hσ b κ hN.w0 hb0 n a z))
    (Eventually.of_forall fun n => P.noisyRepB_V2full_52m D2ℓ w L K xd Δ hΔ σ0sq hσ b κ Cs hN hN2 hb0 hκ n)

end NlBetaFamily

end MLEJets.NlBeta
