import MLEJets.Bridge.NlBetaNoisyTB_53c
import MLEJets.Bridge.FarFR1Rows
import MLEJets.Bridge.P2FarBlocksEv
import MLEJets.FarSepLogAffine

/-!
# `cor:far`(c) for a general `NlBetaFamily`: the raw parametrisation and (FR1)

Paper: `supp/tool_far.tex`, `sec:far-brackets` (`lem:far-brackets`(i), `lem:nlbrackets`), for the general family of
`prop:nlbeta` under `ass:nlbeta` (`NlBetaAss_52m`), nuisance fixed at `η₀`.

The covariance of the concrete noisy model at `(u, η₀)` is `Σ[f_{p}] + p_e I` with the RAW parameter
`p = rawG(u) = (ϑ(n,u), σ_ε²(u)) ∈ ℝ^{q+1}` and the family `f_p = exp ℓ(init p, η₀)` (`noisyCov_Sig_eq_53h`).
On `{init p ∈ Θ'}` its log-score is bounded by `(C+2)(1+log(1+|ω|))` (`ass:F`(i): `∂_τℓ = 1`,
`|∂_βℓ| ≤ C + log(1+|ω|²)`, `|∂_jℓ| ≤ Cw_j ≤ C`), and `f_p ≤ C(1+|ω|)^{-2β₋}` (`ass:nlbeta`(i)), so the generic
`farFR1_noisy` gives the cover by cubes of side `ρ` in raw coordinates with brackets of size `δ = C'ρ log n`.
Unlike the affine example, the bracket constant `C₄ = (q+1)(C+2)/2` does not grow with `n` (raw coordinates on the
compact `Θ` are bounded).

* `initCLM_53h`, `rawG_53h`, `fG_53h`, `C4G_53h`;
* `NlBetaAss_52m.score_le_53h`, `fG_hasFDerivWithinAt_53h`, `NlBetaAss_52m.fG_le_53h`, `noisyCov_Sig_eq_53h`;
* **`NlBetaAss_52m.farFR1_53h`** ((FR1) on any far set with raw values in `Θ'`, bounded, noise `≥ σ₋`).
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

/-- The projection `p ↦ init p = (p₀, …, p_{q-1})` as a continuous linear map. -/
def initCLM_53h (q : ℕ) : (Fin (q + 1) → ℝ) →L[ℝ] (Fin q → ℝ) :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (q + 1) => ℝ) (Fin.castSucc i)

lemma initCLM_apply_53h (p : Fin (q + 1) → ℝ) : initCLM_53h q p = Fin.init p := rfl

/-- **Raw values of a centred point**: `(ϑ(n,u), σ_ε²(u)) ∈ ℝ^{q+1}`. -/
def rawG_53h (L : ℕ → ℝ) (Δ : ℕ → Fin (q + 1) → ℝ) (σ0sq : ℝ) (n : ℕ) (u : Fin (q + 1) → ℝ) : Fin (q + 1) → ℝ :=
  Fin.snoc (α := fun _ => ℝ) (P.cpt L Δ n (WithLp.toLp 2 u))
    (σ0sq * Real.exp (Δ n (Fin.last q) * u (Fin.last q) / σ0sq))

lemma rawG_init_53h (L : ℕ → ℝ) (Δ : ℕ → Fin (q + 1) → ℝ) (σ0sq : ℝ) (n : ℕ) (u : Fin (q + 1) → ℝ) :
    Fin.init (P.rawG_53h L Δ σ0sq n u) = P.cpt L Δ n (WithLp.toLp 2 u) := by
  unfold rawG_53h; exact Fin.init_snoc _ _

lemma rawG_last_53h (L : ℕ → ℝ) (Δ : ℕ → Fin (q + 1) → ℝ) (σ0sq : ℝ) (n : ℕ) (u : Fin (q + 1) → ℝ) :
    P.rawG_53h L Δ σ0sq n u (Fin.last q) = σ0sq * Real.exp (Δ n (Fin.last q) * u (Fin.last q) / σ0sq) := by
  unfold rawG_53h; simp

lemma rawG_castSucc_53h (L : ℕ → ℝ) (Δ : ℕ → Fin (q + 1) → ℝ) (σ0sq : ℝ) (n : ℕ) (u : Fin (q + 1) → ℝ)
    (i : Fin q) : P.rawG_53h L Δ σ0sq n u (Fin.castSucc i) = P.cpt L Δ n (WithLp.toLp 2 u) i := by
  unfold rawG_53h; simp

/-- **The family in raw coordinates**: `f_p = exp ℓ(init p, η₀)` (the noise coordinate does not enter). -/
def fG_53h (p : Fin (q + 1) → ℝ) (ω : EuclideanSpace ℝ (Fin d)) : ℝ := Real.exp (P.ℓ (Fin.init p) P.η0 ω)

lemma fG_pos_53h (p : Fin (q + 1) → ℝ) (ω : EuclideanSpace ℝ (Fin d)) : 0 < P.fG_53h p ω := Real.exp_pos _

/-- The bracket constant `C₄ = (q+1)(C+2)/2`. -/
def C4G_53h (q : ℕ) (C : ℝ) : ℝ := ((q + 1 : ℕ) : ℝ) * (C + 2) / 2

lemma C4G_nonneg_53h {C : ℝ} (hC : 0 ≤ C) : 0 ≤ C4G_53h q C := by unfold C4G_53h; positivity

/-- **The covariance in raw coordinates** (nuisance at `η₀`): `Σₙ(u,η₀) = Σ[f_{rawG u}] + (rawG u)_e I`. -/
theorem noisyCov_Sig_eq_53h (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (Δ : ℕ → Fin (q + 1) → ℝ) (hΔ : ∀ n a, 0 < Δ n a) (σ0sq : ℝ) (hσ : 0 < σ0sq) (n : ℕ) (u : Fin (q + 1) → ℝ) :
    @Eq (Matrix (Fin (K n)) (Fin (K n)) ℝ) ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toGauss.farCov.Sig n u P.η0)
      (specCov volume (xd n) (P.fG_53h (P.rawG_53h L Δ σ0sq n u)) +
        (P.rawG_53h L Δ σ0sq n u (Fin.last q)) • 1) := by
  show specCov volume (xd n) (fun ω => Real.exp (P.ℓ (P.cpt L Δ n (WithLp.toLp 2 u)) P.η0 ω)) +
      (σ0sq * Real.exp (Δ n (Fin.last q) * (WithLp.toLp 2 u) (Fin.last q) / σ0sq)) • 1 = _
  rw [rawG_last_53h]
  congr 2
  funext ω
  simp only [fG_53h, rawG_init_53h]

variable {P} {Θ Θ' : Set (Fin q → ℝ)} {H H' : Set (P2Vec r)} {βlo βhi : ℝ} {γ : Fin q → ℝ} {γ' : ℝ}
  {D2ℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ)} {c C : ℝ}

lemma log_one_add_sq_le_two_53h (t : ℝ) (ht : 0 ≤ t) : Real.log (1 + t ^ 2) ≤ 2 * Real.log (1 + t) := by
  have e := Real.log_pow (1 + t) 2
  push_cast at e
  rw [← e]
  exact Real.log_le_log (by positivity) (by nlinarith)

lemma NlBetaAss_52m.η0_mem'_53h (h : P.NlBetaAss_52m Θ Θ' H H' βlo βhi γ γ' D2ℓ c C) : P.η0 ∈ H' := by
  obtain ⟨Cη, RH, hn⟩ := h.nuis; exact hn.mem

/-- **The log-score bound on `Θ'`**: `|∂_aℓ(ϑ, η₀, ω)| ≤ (C+2)(1+log(1+|ω|))` for every coordinate. -/
theorem NlBetaAss_52m.score_le_53h (h : P.NlBetaAss_52m Θ Θ' H H' βlo βhi γ γ' D2ℓ c C) :
    ∀ θ ∈ Θ', ∀ (ω : EuclideanSpace ℝ (Fin d)) (a : Fin q),
      |P.Dℓ θ P.η0 ω (Pi.single a 1)| ≤ (C + 2) * (1 + Real.log (1 + ‖ω‖)) := by
  intro θ hθ ω a
  have hC := h.C_nonneg_52m
  have hl : 0 ≤ Real.log (1 + ‖ω‖) := Real.log_nonneg (by linarith [norm_nonneg ω])
  have hη := h.η0_mem'_53h
  by_cases ha : a = P.iτ
  · subst ha; rw [P.score_τ, abs_one]; nlinarith
  by_cases hb : a = P.iβ
  · subst hb
    have h1 := h.Fβ θ hθ P.η0 hη ω
    have h2 := log_one_add_sq_le_two_53h ‖ω‖ (norm_nonneg ω)
    have h3 : 0 ≤ Real.log (1 + ‖ω‖ ^ 2) := Real.log_nonneg (by nlinarith [norm_nonneg ω])
    have h4 : |P.Dℓ θ P.η0 ω (Pi.single P.iβ 1)| ≤ C + Real.log (1 + ‖ω‖ ^ 2) := by
      have := abs_sub (P.Dℓ θ P.η0 ω (Pi.single P.iβ 1) + Real.log (1 + ‖ω‖ ^ 2)) (Real.log (1 + ‖ω‖ ^ 2))
      rw [add_sub_cancel_right, abs_of_nonneg h3] at this
      linarith
    nlinarith
  · have h1 := h.Fj θ hθ P.η0 hη a ha hb ω
    have hw := wP_le_one (h.γ_nonneg a) ω
    have : C * GaussianLean.R1.wP (γ a) ω ≤ C := by nlinarith [wP_nonneg (γ a) ω]
    nlinarith

/-- The `p`-derivative of `log f_p(ω) = ℓ(init p, η₀, ω)`. -/
theorem fG_hasFDerivWithinAt_53h (U : Set (Fin (q + 1) → ℝ)) (ω : EuclideanSpace ℝ (Fin d))
    (y : Fin (q + 1) → ℝ) :
    HasFDerivWithinAt (fun p => Real.log (P.fG_53h p ω)) ((P.Dℓ (Fin.init y) P.η0 ω).comp (initCLM_53h q)) U y := by
  have h1 : HasFDerivAt (fun p => P.ℓ (initCLM_53h q p) P.η0 ω) ((P.Dℓ (Fin.init y) P.η0 ω).comp (initCLM_53h q)) y :=
    (P.d1 (initCLM_53h q y) P.η0 ω).comp y (initCLM_53h q).hasFDerivAt
  refine (h1.congr_of_eventuallyEq (Eventually.of_forall fun p => ?_)).hasFDerivWithinAt
  simp only [fG_53h, Real.log_exp, initCLM_apply_53h]

lemma initCLM_single_castSucc_53h (i : Fin q) :
    initCLM_53h q (Pi.single (Fin.castSucc i) 1) = (Pi.single i 1 : Fin q → ℝ) := by
  funext j
  simp only [initCLM_apply_53h, Fin.init, Pi.single_apply, Fin.castSucc_inj]

lemma initCLM_single_last_53h : initCLM_53h q (Pi.single (Fin.last q) 1) = (0 : Fin q → ℝ) := by
  funext j
  simp only [initCLM_apply_53h, Fin.init, Pi.single_apply, Pi.zero_apply]
  simp [Fin.castSucc_ne_last j]

/-- The log-score of the raw family on `{init p ∈ Θ'}`. -/
theorem NlBetaAss_52m.fG_score_le_53h (h : P.NlBetaAss_52m Θ Θ' H H' βlo βhi γ γ' D2ℓ c C)
    (ω : EuclideanSpace ℝ (Fin d)) (y : Fin (q + 1) → ℝ) (hy : Fin.init y ∈ Θ') (a : Fin (q + 1)) :
    |((P.Dℓ (Fin.init y) P.η0 ω).comp (initCLM_53h q)) (Pi.single a 1)| ≤
      (C + 2) * (1 + Real.log (1 + ‖ω‖)) := by
  have hC := h.C_nonneg_52m
  have hl : 0 ≤ Real.log (1 + ‖ω‖) := Real.log_nonneg (by linarith [norm_nonneg ω])
  rw [ContinuousLinearMap.comp_apply]
  induction a using Fin.lastCases with
  | last => rw [initCLM_single_last_53h, map_zero, abs_zero]; positivity
  | cast i => rw [initCLM_single_castSucc_53h]; exact h.score_le_53h _ hy ω i

/-- `f_p ≤ C(1+|ω|)^{-2β₋}` on `{init p ∈ Θ'}`. -/
theorem NlBetaAss_52m.fG_le_53h (h : P.NlBetaAss_52m Θ Θ' H H' βlo βhi γ γ' D2ℓ c C)
    (p : Fin (q + 1) → ℝ) (hp : Fin.init p ∈ Θ') (ω : EuclideanSpace ℝ (Fin d)) :
    P.fG_53h p ω ≤ C * (1 + ‖ω‖) ^ (-(2 * βlo)) := by
  have h1 := (h.twoSided _ hp P.η0 h.η0_mem'_53h ω).2
  have hβ := (h.βrange _ hp).1
  have hb : (1 : ℝ) ≤ 1 + ‖ω‖ := by linarith [norm_nonneg ω]
  have h2 : (1 + ‖ω‖) ^ (-(2 * Fin.init p P.iβ)) ≤ (1 + ‖ω‖) ^ (-(2 * βlo)) :=
    Real.rpow_le_rpow_of_exponent_le hb (by linarith)
  exact h1.trans (mul_le_mul_of_nonneg_left h2 h.C_nonneg_52m)

set_option maxHeartbeats 1600000 in
/-- **(FR1) for the general family on a far set** (nuisance at `η₀`): every far point has raw values with
`init ∈ Θ'`, all coordinates `≤ R` in absolute value and noise variance `≥ σ₋`. The cover is by cubes of side `ρ`
in raw coordinates; `δ = C'ρ log n`; upper brackets `Σ⁺_Q = Σ[f_{c_Q}e^{C₄ρX}] + (c_{Q,e} + ρ)I` with centres
`c_Q` in the raw image of the far set. -/
theorem NlBetaAss_52m.farFR1_53h (h : P.NlBetaAss_52m Θ Θ' H H' βlo βhi γ γ' D2ℓ c C) (hd : 1 ≤ d)
    (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (Δ : ℕ → Fin (q + 1) → ℝ) (hΔ : ∀ n a, 0 < Δ n a) (σ0sq : ℝ) (hσ : 0 < σ0sq) (n : ℕ)
    (Θfar : Set ((Fin (q + 1) → ℝ) × P2Vec r)) (hne : Θfar.Nonempty) {R σlo : ℝ} (hR0 : 0 ≤ R)
    (hΘ : ∀ θ ∈ Θfar, θ.2 = P.η0 ∧ Fin.init (P.rawG_53h L Δ σ0sq n θ.1) ∈ Θ' ∧
      ∀ i, |P.rawG_53h L Δ σ0sq n θ.1 i| ≤ R)
    (hσl : ∀ θ ∈ Θfar, σlo ≤ P.rawG_53h L Δ σ0sq n θ.1 (Fin.last q))
    {ρ s : ℝ} (hρ : 0 < ρ) (hρ1 : C4G_53h q C * ρ ≤ 1) (hρs : C4G_53h q C * ρ ≤ 2 * βlo - s) (hs : (d : ℝ) < s)
    {n' C₂ C' Cρ : ℝ} (hn : 3 ≤ (K n : ℝ)) (hnn : n' = K n) (hC₂ : 0 ≤ C₂) (hσlo : 0 < σlo)
    (hρσ : ρ ≤ σlo / 2) (hρn : n' ^ (-Cρ) ≤ ρ)
    (hC' : 8 * C4G_53h q C * (C₂ + 1) ≤ C') (hC'σ : 8 ≤ C' * σlo) (hexp : 2 + Cρ ≤ C₂ * (s - d))
    (hnK : 4 * (C * Real.exp 1 * d * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) / (s - d)) /
      (C' * σlo) ≤ n') :
    ∃ A : FarFR1 ((Fin (q + 1) → ℝ) × P2Vec r) (Fin (q + 1) → ℤ)
        (fun θ => (P.noisyCov L K xd Δ hΔ σ0sq hσ).toGauss.farCov.Sig n θ.1 θ.2) Θfar,
      A.δ = C' * ρ * Real.log n' ∧ (A.s.card : ℝ) ≤ (4 * R / ρ + 2) ^ (q + 1) ∧
      ∃ cc : (Fin (q + 1) → ℤ) → (Fin (q + 1) → ℝ),
        (∀ k, cc k ∈ (fun θ : (Fin (q + 1) → ℝ) × P2Vec r => P.rawG_53h L Δ σ0sq n θ.1) '' Θfar) ∧
        (∀ k, @Eq (Matrix (Fin (K n)) (Fin (K n)) ℝ) (A.Sp k) (specCov volume (xd n) (fun ω =>
          P.fG_53h (cc k) ω * Real.exp (C4G_53h q C * ρ * (1 + Real.log (1 + ‖ω‖)))) +
          (cc k (Fin.last q) + ρ) • 1)) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hC := h.C_nonneg_52m
  set U : Set (Fin (q + 1) → ℝ) := {p | Fin.init p ∈ Θ'}
  have hU : Convex ℝ U := by
    have : U = initCLM_53h q ⁻¹' Θ' := rfl
    rw [this]; exact h.convex'.linear_preimage (initCLM_53h q).toLinearMap
  set φ : (Fin (q + 1) → ℝ) × P2Vec r → Fin (q + 1) → ℝ := fun θ => P.rawG_53h L Δ σ0sq n θ.1
  set S := φ '' Θfar
  have hSU : S ⊆ U := by
    rintro _ ⟨θ, hθ, rfl⟩; exact (hΘ θ hθ).2.1
  have hfi : ∀ p ∈ U, Integrable (P.fG_53h p) := fun p _ => P.integrable_exp _ _
  have hfS : ∀ p ∈ S, ∀ ω : EuclideanSpace ℝ (Fin d), P.fG_53h p ω ≤ C * (1 + ‖ω‖) ^ (-(2 * βlo)) :=
    fun p hp ω => h.fG_le_53h p (hSU hp) ω
  have hSR : ∀ p ∈ S, ∀ i, |p i| ≤ R := by
    rintro _ ⟨θ, hθ, rfl⟩ i; exact (hΘ θ hθ).2.2 i
  have hnv : ∀ p ∈ U, ∀ p' ∈ U, ‖p - p'‖ ≤ ρ / 2 → |p (Fin.last q) - p' (Fin.last q)| ≤ ρ := fun p _ p' _ h => by
    have := norm_le_pi_norm (p - p') (Fin.last q)
    rw [Pi.sub_apply, Real.norm_eq_abs] at this
    linarith
  have hσS : ∀ p ∈ S, σlo ≤ p (Fin.last q) := by
    rintro _ ⟨θ, hθ, rfl⟩; exact hσl θ hθ
  have hSig : ∀ θ ∈ Θfar, @Eq (Matrix (Fin (K n)) (Fin (K n)) ℝ)
      ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toGauss.farCov.Sig n θ.1 θ.2)
      (specCov volume (xd n) (P.fG_53h (φ θ)) + (φ θ (Fin.last q)) • 1) := by
    intro θ hθ
    rw [(hΘ θ hθ).1]
    exact P.noisyCov_Sig_eq_53h L K xd Δ hΔ σ0sq hσ n θ.1
  have hfr : (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) = d := by rw [finrank_euclideanSpace_fin]
  have hM : 0 ≤ C + 2 := by linarith
  obtain ⟨A, hAδ, hAcard, cc, hcS, -, hSp⟩ := farFR1_noisy volume (xd n) (q := q + 1) (f := P.fG_53h)
    (fun p ω => P.fG_pos_53h p ω) hfi hU (F' := fun ω y => (P.Dℓ (Fin.init y) P.η0 ω).comp (initCLM_53h q))
    (fun ω y _ => fG_hasFDerivWithinAt_53h U ω y) hM
    (fun ω y hy a => h.fG_score_le_53h ω y hy a) (nv := fun p => p (Fin.last q)) hρ hnv hSU
    (hne.image φ) hR0 hSR hC hfS hρ1 hρs (by rw [hfr]; exact hs) hn hnn hC₂ hσlo hσS hρσ hρn hC' hC'σ
    (by rw [hfr]; exact hexp) (by rw [hfr]; exact hnK) φ Θfar (fun θ hθ => ⟨θ, hθ, rfl⟩)
    (fun θ => (P.noisyCov L K xd Δ hΔ σ0sq hσ).toGauss.farCov.Sig n θ.1 θ.2) hSig
  exact ⟨A, hAδ, hAcard, cc, hcS, hSp⟩

end NlBetaFamily

end MLEJets.NlBeta
