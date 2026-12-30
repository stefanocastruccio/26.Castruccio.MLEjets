import MLEJets.Bridge.NlBetaFarFR1_53h
import MLEJets.Bridge.NlBetaAssH2_53o

/-!
# `cor:far`(c) over `Θ × H` for a general `NlBetaFamily` — the raw parametrisation and (FR1)

Paper: `supp/tool_far.tex`, `sec:far-brackets` (`lem:far-brackets`(i), `lem:nlbrackets`), for the general family of
`prop:nlbeta` with the nuisance ranging over the compact `H` (`supp/part2.tex` l.538, ML over `Θ × H₁ × S`).

The covariance of the concrete noisy model at `(u, η)` is `Σ[f_p] + p_e I` with the RAW parameter
`p = rawH(u,η) = (ϑ(n,u), σ_ε²(u), η) ∈ ℝ^{q+1+r}` and the family `f_p = exp ℓ(ϑ(p), η(p))`
(`noisyCov_Sig_eqH_54b`). On `{ϑ(p) ∈ Θ', η(p) ∈ H'}` its log-score is bounded by `(C+2)(1+log(1+|ω|))`: the
`ϑ`-directions as in 53h (`ass:F`(i), at every `η ∈ H'`), the `η`-directions by `|∂_ηℓ| ≤ Cw_{γ'} ≤ C`
(`etaD_le` of `NlBetaAssH2_53o`). The generic `farFR1_noisy` then gives the cover by cubes of side `ρ` in the
`q+1+r` raw coordinates (`η`-cells of width `ρ`), with brackets of size `δ = C'ρ log n`.

* `jH_54b`, `eH_54b`, `rawH_54b`, `fH_54b`, `C4H_54b`, `jCLM_54b`, `eCLM_54b`;
* `NlBetaAss_52m.score_leH_54b`, `NlBetaAssH2_53o.fH_score_le_54b`, `NlBetaAss_52m.fH_le_54b`,
  `noisyCov_Sig_eqH_54b`;
* **`NlBetaAssH2_53o.farFR1H_54b`** ((FR1) on any far set in `Θ × H`).
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBeta

open MeasureTheory Filter Topology Set GaussianLean GaussianLean.Skeleton MLEJets.Bridge MLEJets.FarBlocks
open scoped Matrix

variable {d : ℕ}

namespace NlBetaFamily

variable {q r : ℕ} (P : NlBetaFamily q r d)

/-- The `(ϑ, σ_ε²)` part of a raw vector `p ∈ ℝ^{q+1+r}`. -/
def jH_54b (p : Fin (q + 1 + r) → ℝ) : Fin (q + 1) → ℝ := fun i => p (Fin.castAdd r i)

/-- The nuisance part of a raw vector `p ∈ ℝ^{q+1+r}`. -/
def eH_54b (p : Fin (q + 1 + r) → ℝ) : P2Vec r := WithLp.toLp 2 (fun j => p (Fin.natAdd (q + 1) j))

/-- **Raw values of a point `(u, η)`**: `(ϑ(n,u), σ_ε²(u), η) ∈ ℝ^{q+1+r}`. -/
def rawH_54b (L : ℕ → ℝ) (Δ : ℕ → Fin (q + 1) → ℝ) (σ0sq : ℝ) (n : ℕ)
    (θ : (Fin (q + 1) → ℝ) × P2Vec r) : Fin (q + 1 + r) → ℝ :=
  Fin.append (P.rawG_53h L Δ σ0sq n θ.1) (WithLp.ofLp θ.2)

lemma jH_rawH_54b (L : ℕ → ℝ) (Δ : ℕ → Fin (q + 1) → ℝ) (σ0sq : ℝ) (n : ℕ)
    (θ : (Fin (q + 1) → ℝ) × P2Vec r) : jH_54b (P.rawH_54b L Δ σ0sq n θ) = P.rawG_53h L Δ σ0sq n θ.1 := by
  funext i; simp only [jH_54b, rawH_54b, Fin.append_left]

lemma eH_rawH_54b (L : ℕ → ℝ) (Δ : ℕ → Fin (q + 1) → ℝ) (σ0sq : ℝ) (n : ℕ)
    (θ : (Fin (q + 1) → ℝ) × P2Vec r) : eH_54b (P.rawH_54b L Δ σ0sq n θ) = θ.2 := by
  simp only [eH_54b, rawH_54b, Fin.append_right]

/-- **The family in raw coordinates**: `f_p = exp ℓ(ϑ(p), η(p))`. -/
def fH_54b (p : Fin (q + 1 + r) → ℝ) (ω : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.exp (P.ℓ (Fin.init (jH_54b p)) (eH_54b p) ω)

lemma fH_pos_54b (p : Fin (q + 1 + r) → ℝ) (ω : EuclideanSpace ℝ (Fin d)) : 0 < P.fH_54b p ω := Real.exp_pos _

/-- The bracket constant `C₄ = (q+1+r)(C+2)/2`. -/
def C4H_54b (q r : ℕ) (C : ℝ) : ℝ := ((q + 1 + r : ℕ) : ℝ) * (C + 2) / 2

lemma C4H_nonneg_54b {C : ℝ} (hC : 0 ≤ C) : 0 ≤ C4H_54b q r C := by unfold C4H_54b; positivity

/-- The projection `p ↦ ϑ(p)`. -/
def jCLM_54b (q r : ℕ) : (Fin (q + 1 + r) → ℝ) →L[ℝ] (Fin q → ℝ) :=
  ContinuousLinearMap.pi fun i =>
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (q + 1 + r) => ℝ) (Fin.castAdd r (Fin.castSucc i))

/-- The projection `p ↦ η(p)`. -/
def eCLM_54b (q r : ℕ) : (Fin (q + 1 + r) → ℝ) →L[ℝ] P2Vec r :=
  (EuclideanSpace.equiv (Fin r) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun j =>
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (q + 1 + r) => ℝ) (Fin.natAdd (q + 1) j))

lemma jCLM_apply_54b (p : Fin (q + 1 + r) → ℝ) : jCLM_54b q r p = Fin.init (jH_54b p) := rfl

lemma eCLM_apply_54b (p : Fin (q + 1 + r) → ℝ) : eCLM_54b q r p = eH_54b p := rfl

/-- **The covariance in raw coordinates**: `Σₙ(u,η) = Σ[f_{rawH(u,η)}] + σ_ε²(u) I`. -/
theorem noisyCov_Sig_eqH_54b (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (Δ : ℕ → Fin (q + 1) → ℝ) (hΔ : ∀ n a, 0 < Δ n a) (σ0sq : ℝ) (hσ : 0 < σ0sq) (n : ℕ)
    (θ : (Fin (q + 1) → ℝ) × P2Vec r) :
    @Eq (Matrix (Fin (K n)) (Fin (K n)) ℝ) ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toGauss.farCov.Sig n θ.1 θ.2)
      (specCov volume (xd n) (P.fH_54b (P.rawH_54b L Δ σ0sq n θ)) +
        (jH_54b (P.rawH_54b L Δ σ0sq n θ) (Fin.last q)) • 1) := by
  show specCov volume (xd n) (fun ω => Real.exp (P.ℓ (P.cpt L Δ n (WithLp.toLp 2 θ.1)) θ.2 ω)) +
      (σ0sq * Real.exp (Δ n (Fin.last q) * (WithLp.toLp 2 θ.1) (Fin.last q) / σ0sq)) • 1 = _
  rw [jH_rawH_54b, rawG_last_53h]
  congr 2
  funext ω
  simp only [fH_54b, jH_rawH_54b, eH_rawH_54b, rawG_init_53h]

variable {P} {Θ Θ' : Set (Fin q → ℝ)} {H H' : Set (P2Vec r)} {βlo βhi : ℝ} {γ : Fin q → ℝ} {γ' : ℝ}
  {D2ℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ)} {c C : ℝ}
  {Dηℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → (P2Vec r →L[ℝ] ℝ)}

/-- **The log-score bound on `Θ' × H'`** in the `ϑ`-directions: `|∂_aℓ(ϑ, η, ω)| ≤ (C+2)(1+log(1+|ω|))`. -/
theorem NlBetaAss_52m.score_leH_54b (h : P.NlBetaAss_52m Θ Θ' H H' βlo βhi γ γ' D2ℓ c C) :
    ∀ θ ∈ Θ', ∀ η ∈ H', ∀ (ω : EuclideanSpace ℝ (Fin d)) (a : Fin q),
      |P.Dℓ θ η ω (Pi.single a 1)| ≤ (C + 2) * (1 + Real.log (1 + ‖ω‖)) := by
  intro θ hθ η hη ω a
  have hC := h.C_nonneg_52m
  have hl : 0 ≤ Real.log (1 + ‖ω‖) := Real.log_nonneg (by linarith [norm_nonneg ω])
  by_cases ha : a = P.iτ
  · subst ha; rw [P.score_τ, abs_one]; nlinarith
  by_cases hb : a = P.iβ
  · subst hb
    have h1 := h.Fβ θ hθ η hη ω
    have h2 := log_one_add_sq_le_two_53h ‖ω‖ (norm_nonneg ω)
    have h3 : 0 ≤ Real.log (1 + ‖ω‖ ^ 2) := Real.log_nonneg (by nlinarith [norm_nonneg ω])
    have h4 : |P.Dℓ θ η ω (Pi.single P.iβ 1)| ≤ C + Real.log (1 + ‖ω‖ ^ 2) := by
      have := abs_sub (P.Dℓ θ η ω (Pi.single P.iβ 1) + Real.log (1 + ‖ω‖ ^ 2)) (Real.log (1 + ‖ω‖ ^ 2))
      rw [add_sub_cancel_right, abs_of_nonneg h3] at this
      linarith
    nlinarith
  · have h1 := h.Fj θ hθ η hη a ha hb ω
    have hw := wP_le_one (h.γ_nonneg a) ω
    have : C * GaussianLean.R1.wP (γ a) ω ≤ C := by nlinarith [wP_nonneg (γ a) ω]
    nlinarith

lemma jCLM_single_castAdd_54b (i : Fin (q + 1)) :
    jCLM_54b q r (Pi.single (Fin.castAdd r i) 1) = initCLM_53h q (Pi.single i 1) := by
  funext j
  simp only [jCLM_54b, initCLM_53h, ContinuousLinearMap.pi_apply, ContinuousLinearMap.proj_apply,
    Pi.single_apply, Fin.castAdd_inj]

lemma eCLM_single_castAdd_54b (i : Fin (q + 1)) :
    eCLM_54b q r (Pi.single (Fin.castAdd r i) 1) = 0 := by
  rw [eCLM_apply_54b]
  ext j
  simp only [eH_54b, Pi.single_apply]
  have : Fin.natAdd (q + 1) j ≠ Fin.castAdd r i := by
    intro e; have := congrArg Fin.val e; simp at this; omega
  simp [this]

lemma jCLM_single_natAdd_54b (j : Fin r) :
    jCLM_54b q r (Pi.single (Fin.natAdd (q + 1) j) 1) = 0 := by
  funext i
  simp only [jCLM_54b, ContinuousLinearMap.pi_apply, ContinuousLinearMap.proj_apply, Pi.single_apply,
    Pi.zero_apply]
  have : Fin.castAdd r (Fin.castSucc i) ≠ Fin.natAdd (q + 1) j := by
    intro e; have := congrArg Fin.val e; simp at this; omega
  simp [this]

lemma eCLM_single_natAdd_norm_54b (j : Fin r) :
    ‖eCLM_54b q r (Pi.single (Fin.natAdd (q + 1) j) 1)‖ ≤ 1 := by
  have e : eCLM_54b q r (Pi.single (Fin.natAdd (q + 1) j) 1) = PiLp.single 2 j (1 : ℝ) := by
    rw [eCLM_apply_54b]
    simp only [eH_54b, PiLp.single]
    congr 1
    funext k
    simp only [Pi.single_apply, Fin.natAdd_inj]
  rw [e, PiLp.norm_single, norm_one]

/-- The `p`-derivative of `log f_p(ω) = ℓ(ϑ(p), η(p), ω)` on `{ϑ(p) ∈ Θ', η(p) ∈ H'}`. -/
theorem NlBetaAssH2_53o.fH_hasFDerivWithinAt_54b (h : P.NlBetaAssH2_53o Θ Θ' H H' βlo βhi γ γ' D2ℓ Dηℓ c C)
    (U : Set (Fin (q + 1 + r) → ℝ)) (ω : EuclideanSpace ℝ (Fin d)) (y : Fin (q + 1 + r) → ℝ)
    (hy : jCLM_54b q r y ∈ Θ') (hy' : eCLM_54b q r y ∈ H') :
    HasFDerivWithinAt (fun p => Real.log (P.fH_54b p ω))
      (((P.Dℓ (jCLM_54b q r y) (eCLM_54b q r y) ω).coprod (Dηℓ (jCLM_54b q r y) (eCLM_54b q r y) ω)).comp
        ((jCLM_54b q r).prod (eCLM_54b q r))) U y := by
  have h1 := (h.jointD _ hy _ hy' ω).comp y ((jCLM_54b q r).prod (eCLM_54b q r)).hasFDerivAt
  refine (h1.congr_of_eventuallyEq (Eventually.of_forall fun p => ?_)).hasFDerivWithinAt
  simp only [fH_54b, Real.log_exp, Function.comp_apply, ContinuousLinearMap.prod_apply, jCLM_apply_54b,
    eCLM_apply_54b]

/-- The log-score of the raw family on `{ϑ(p) ∈ Θ', η(p) ∈ H'}`. -/
theorem NlBetaAssH2_53o.fH_score_le_54b (h : P.NlBetaAssH2_53o Θ Θ' H H' βlo βhi γ γ' D2ℓ Dηℓ c C)
    (ω : EuclideanSpace ℝ (Fin d)) (y : Fin (q + 1 + r) → ℝ) (hy : jCLM_54b q r y ∈ Θ')
    (hy' : eCLM_54b q r y ∈ H') (a : Fin (q + 1 + r)) :
    |(((P.Dℓ (jCLM_54b q r y) (eCLM_54b q r y) ω).coprod (Dηℓ (jCLM_54b q r y) (eCLM_54b q r y) ω)).comp
        ((jCLM_54b q r).prod (eCLM_54b q r))) (Pi.single a 1)| ≤ (C + 2) * (1 + Real.log (1 + ‖ω‖)) := by
  have hC := h.base.C_nonneg_52m
  have hl : 0 ≤ Real.log (1 + ‖ω‖) := Real.log_nonneg (by linarith [norm_nonneg ω])
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, ContinuousLinearMap.coprod_apply]
  induction a using Fin.addCases with
  | left i =>
    rw [jCLM_single_castAdd_54b, eCLM_single_castAdd_54b, map_zero, add_zero]
    induction i using Fin.lastCases with
    | last => rw [initCLM_single_last_53h, map_zero, abs_zero]; positivity
    | cast i => rw [initCLM_single_castSucc_53h]; exact h.base.score_leH_54b _ hy _ hy' ω i
  | right j =>
    rw [jCLM_single_natAdd_54b, map_zero, zero_add]
    have h1 := (Dηℓ (jCLM_54b q r y) (eCLM_54b q r y) ω).le_opNorm (eCLM_54b q r (Pi.single (Fin.natAdd (q + 1) j) 1))
    have h2 := h.etaD_le _ hy _ hy' ω
    have h3 := eCLM_single_natAdd_norm_54b (q := q) j
    have hw := wP_le_one (γ := γ') (by linarith [h.base.nuis.choose_spec.choose_spec.gt, (Nat.cast_nonneg d : (0:ℝ) ≤ d)]) ω
    have hw0 := wP_nonneg γ' ω
    rw [← Real.norm_eq_abs]
    have h4 : ‖Dηℓ (jCLM_54b q r y) (eCLM_54b q r y) ω‖ ≤ C := by nlinarith
    have h5 : ‖Dηℓ (jCLM_54b q r y) (eCLM_54b q r y) ω‖ * ‖eCLM_54b q r (Pi.single (Fin.natAdd (q + 1) j) 1)‖ ≤ C :=
      by nlinarith [norm_nonneg (Dηℓ (jCLM_54b q r y) (eCLM_54b q r y) ω),
        norm_nonneg (eCLM_54b q r (Pi.single (Fin.natAdd (q + 1) j) 1))]
    nlinarith

/-- `f_p ≤ C(1+|ω|)^{-2β₋}` on `{ϑ(p) ∈ Θ', η(p) ∈ H'}`. -/
theorem NlBetaAss_52m.fH_le_54b (h : P.NlBetaAss_52m Θ Θ' H H' βlo βhi γ γ' D2ℓ c C)
    (p : Fin (q + 1 + r) → ℝ) (hp : jCLM_54b q r p ∈ Θ') (hp' : eCLM_54b q r p ∈ H') (ω : EuclideanSpace ℝ (Fin d)) :
    P.fH_54b p ω ≤ C * (1 + ‖ω‖) ^ (-(2 * βlo)) := by
  have h1 := (h.twoSided _ hp _ hp' ω).2
  have hβ := (h.βrange _ hp).1
  have hb : (1 : ℝ) ≤ 1 + ‖ω‖ := by linarith [norm_nonneg ω]
  have h2 : (1 + ‖ω‖) ^ (-(2 * jCLM_54b q r p P.iβ)) ≤ (1 + ‖ω‖) ^ (-(2 * βlo)) :=
    Real.rpow_le_rpow_of_exponent_le hb (by linarith)
  exact h1.trans (mul_le_mul_of_nonneg_left h2 h.C_nonneg_52m)

set_option maxHeartbeats 1600000 in
/-- **(FR1) for the general family on a far set in `Θ × H`**: every far point `(u, η)` has `η ∈ H'`, raw jet values
in `Θ'`, all `q+1+r` raw coordinates `≤ R` in absolute value and noise variance `≥ σ₋`. The cover is by cubes of
side `ρ` in raw coordinates (`η`-cells included); `δ = C'ρ log n`; upper brackets
`Σ⁺_Q = Σ[f_{c_Q}e^{C₄ρX}] + (c_{Q,e} + ρ)I` with centres `c_Q` in the raw image of the far set. -/
theorem NlBetaAssH2_53o.farFR1H_54b (h : P.NlBetaAssH2_53o Θ Θ' H H' βlo βhi γ γ' D2ℓ Dηℓ c C) (hd : 1 ≤ d)
    (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (Δ : ℕ → Fin (q + 1) → ℝ) (hΔ : ∀ n a, 0 < Δ n a) (σ0sq : ℝ) (hσ : 0 < σ0sq) (n : ℕ)
    (Θfar : Set ((Fin (q + 1) → ℝ) × P2Vec r)) (hne : Θfar.Nonempty) {R σlo : ℝ} (hR0 : 0 ≤ R)
    (hΘ : ∀ θ ∈ Θfar, θ.2 ∈ H' ∧ Fin.init (P.rawG_53h L Δ σ0sq n θ.1) ∈ Θ' ∧
      ∀ i, |P.rawH_54b L Δ σ0sq n θ i| ≤ R)
    (hσl : ∀ θ ∈ Θfar, σlo ≤ P.rawG_53h L Δ σ0sq n θ.1 (Fin.last q))
    {ρ s : ℝ} (hρ : 0 < ρ) (hρ1 : C4H_54b q r C * ρ ≤ 1) (hρs : C4H_54b q r C * ρ ≤ 2 * βlo - s) (hs : (d : ℝ) < s)
    {n' C₂ C' Cρ : ℝ} (hn : 3 ≤ (K n : ℝ)) (hnn : n' = K n) (hC₂ : 0 ≤ C₂) (hσlo : 0 < σlo)
    (hρσ : ρ ≤ σlo / 2) (hρn : n' ^ (-Cρ) ≤ ρ)
    (hC' : 8 * C4H_54b q r C * (C₂ + 1) ≤ C') (hC'σ : 8 ≤ C' * σlo) (hexp : 2 + Cρ ≤ C₂ * (s - d))
    (hnK : 4 * (C * Real.exp 1 * d * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) / (s - d)) /
      (C' * σlo) ≤ n') :
    ∃ A : FarFR1 ((Fin (q + 1) → ℝ) × P2Vec r) (Fin (q + 1 + r) → ℤ)
        (fun θ => (P.noisyCov L K xd Δ hΔ σ0sq hσ).toGauss.farCov.Sig n θ.1 θ.2) Θfar,
      A.δ = C' * ρ * Real.log n' ∧ (A.s.card : ℝ) ≤ (4 * R / ρ + 2) ^ (q + 1 + r) ∧
      ∃ cc : (Fin (q + 1 + r) → ℤ) → (Fin (q + 1 + r) → ℝ),
        (∀ k, cc k ∈ (fun θ : (Fin (q + 1) → ℝ) × P2Vec r => P.rawH_54b L Δ σ0sq n θ) '' Θfar) ∧
        (∀ k, @Eq (Matrix (Fin (K n)) (Fin (K n)) ℝ) (A.Sp k) (specCov volume (xd n) (fun ω =>
          P.fH_54b (cc k) ω * Real.exp (C4H_54b q r C * ρ * (1 + Real.log (1 + ‖ω‖)))) +
          (jH_54b (cc k) (Fin.last q) + ρ) • 1)) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hC := h.base.C_nonneg_52m
  obtain ⟨Cη, RH, hN⟩ := h.base.nuis
  set U : Set (Fin (q + 1 + r) → ℝ) := {p | jCLM_54b q r p ∈ Θ' ∧ eCLM_54b q r p ∈ H'}
  have hU : Convex ℝ U := by
    have : U = jCLM_54b q r ⁻¹' Θ' ∩ eCLM_54b q r ⁻¹' H' := rfl
    rw [this]
    exact (h.base.convex'.linear_preimage (jCLM_54b q r).toLinearMap).inter
      (hN.convex.linear_preimage (eCLM_54b q r).toLinearMap)
  set φ : (Fin (q + 1) → ℝ) × P2Vec r → Fin (q + 1 + r) → ℝ := fun θ => P.rawH_54b L Δ σ0sq n θ
  set S := φ '' Θfar
  have hSU : S ⊆ U := by
    rintro _ ⟨θ, hθ, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [jCLM_apply_54b, jH_rawH_54b]; exact (hΘ θ hθ).2.1
    · rw [eCLM_apply_54b, eH_rawH_54b]; exact (hΘ θ hθ).1
  have hfi : ∀ p ∈ U, Integrable (P.fH_54b p) := fun p _ => P.integrable_exp _ _
  have hfS : ∀ p ∈ S, ∀ ω : EuclideanSpace ℝ (Fin d), P.fH_54b p ω ≤ C * (1 + ‖ω‖) ^ (-(2 * βlo)) :=
    fun p hp ω => h.base.fH_le_54b p (hSU hp).1 (hSU hp).2 ω
  have hSR : ∀ p ∈ S, ∀ i, |p i| ≤ R := by
    rintro _ ⟨θ, hθ, rfl⟩ i; exact (hΘ θ hθ).2.2 i
  have hnv : ∀ p ∈ U, ∀ p' ∈ U, ‖p - p'‖ ≤ ρ / 2 →
      |jH_54b p (Fin.last q) - jH_54b p' (Fin.last q)| ≤ ρ := fun p _ p' _ h => by
    have := norm_le_pi_norm (p - p') (Fin.castAdd r (Fin.last q))
    rw [Pi.sub_apply, Real.norm_eq_abs] at this
    simp only [jH_54b]
    linarith
  have hσS : ∀ p ∈ S, σlo ≤ jH_54b p (Fin.last q) := by
    rintro _ ⟨θ, hθ, rfl⟩; simp only [φ]; rw [jH_rawH_54b]; exact hσl θ hθ
  have hSig : ∀ θ ∈ Θfar, @Eq (Matrix (Fin (K n)) (Fin (K n)) ℝ)
      ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toGauss.farCov.Sig n θ.1 θ.2)
      (specCov volume (xd n) (P.fH_54b (φ θ)) + (jH_54b (φ θ) (Fin.last q)) • 1) := fun θ _ =>
    P.noisyCov_Sig_eqH_54b L K xd Δ hΔ σ0sq hσ n θ
  have hfr : (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) = d := by rw [finrank_euclideanSpace_fin]
  have hM : 0 ≤ C + 2 := by linarith
  obtain ⟨A, hAδ, hAcard, cc, hcS, -, hSp⟩ := farFR1_noisy volume (xd n) (q := q + 1 + r) (f := P.fH_54b)
    (fun p ω => P.fH_pos_54b p ω) hfi hU
    (F' := fun ω y => ((P.Dℓ (jCLM_54b q r y) (eCLM_54b q r y) ω).coprod
      (Dηℓ (jCLM_54b q r y) (eCLM_54b q r y) ω)).comp ((jCLM_54b q r).prod (eCLM_54b q r)))
    (fun ω y hy => h.fH_hasFDerivWithinAt_54b U ω y hy.1 hy.2) hM
    (fun ω y hy a => h.fH_score_le_54b ω y hy.1 hy.2 a) (nv := fun p => jH_54b p (Fin.last q)) hρ hnv hSU
    (hne.image φ) hR0 hSR hC hfS hρ1 hρs (by rw [hfr]; exact hs) hn hnn hC₂ hσlo hσS hρσ hρn hC' hC'σ
    (by rw [hfr]; exact hexp) (by rw [hfr]; exact hnK) φ Θfar (fun θ hθ => ⟨θ, hθ, rfl⟩)
    (fun θ => (P.noisyCov L K xd Δ hΔ σ0sq hσ).toGauss.farCov.Sig n θ.1 θ.2) hSig
  exact ⟨A, hAδ, hAcard, cc, hcS, hSp⟩

end NlBetaFamily

end MLEJets.NlBeta
