import MLEJets.Bridge.NlBetaSigC1_53o
import MLEJets.Bridge.P2CNuisMLExistH_52c

/-!
# existence of the exact working maximiser over `Θ × H₁ × S`, general family

The ML clauses of `prop:nlbeta`(c) and `thm:semipar`(iv) are stated for every exact maximiser, at every `n`, that is a
function of the stage data. This file shows that the hypothesis is satisfiable for EVERY `n` (small `n` included): under
the package `NlBetaAssH2_53o`, for every compact nonempty `H₁ ⊆ H` and compact `S ⊆ (0,∞)` with `σ₀² ∈ S`, such a
maximiser exists.

* `isCompact_noisyRawSet_55c`: the raw set `Θ × S`, in the local coordinate, is compact at every `n`;
* `sig_contOn_55c`: `(u,η) ↦ Σₙ(u,η)` is continuous on `{ϑ(u) ∈ Θ'} × H'`;
* **`NlBetaAssH2_53o.exists_isMax_55c`**: existence of a stage-statistic maximiser over `noisyRawSet × H₁`.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBeta

open MeasureTheory Filter Topology Set Metric GaussianLean GaussianLean.Skeleton MLEJets.Bridge
open MLEJets.Bridge.P1ScoreFamily (jetΔ nc)

variable {d : ℕ}

namespace NlBetaFamily

variable {q r : ℕ} (P : NlBetaFamily q r d)

lemma continuous_cptU_55c (L : ℕ → ℝ) (Δ : ℕ → Fin (q + 1) → ℝ) (n : ℕ) :
    Continuous fun u : P2Vec (q + 1) => P.cptN L (jetΔ Δ) n (jetRest q u.ofLp) :=
  continuous_const.add ((P.cclm (L n) (jetΔ Δ n)).continuous.comp
    ((jetRest q).continuous.comp (PiLp.continuous_ofLp 2 _)))

/-- **The raw maximisation set is compact at every `n`** (`Θ`, `S` compact, `S ⊆ (0,∞)`, `Δₙ > 0`). -/
theorem isCompact_noisyRawSet_55c (L : ℕ → ℝ) (Δ : ℕ → Fin (q + 1) → ℝ) (hΔ : ∀ n a, 0 < Δ n a) {σ0sq : ℝ}
    (hσ : 0 < σ0sq) {Θ : Set (Fin q → ℝ)} (hΘ : IsCompact Θ) {S : Set ℝ} (hS : IsCompact S)
    (hSpos : ∀ s ∈ S, 0 < s) (n : ℕ) : IsCompact (P.noisyRawSet_52m L Δ σ0sq Θ S n) := by
  have hc1 := P.continuous_cptU_55c L Δ n
  have hc2 : Continuous fun u : P2Vec (q + 1) => σ0sq * Real.exp (nc Δ σ0sq n * u (Fin.last q)) := by fun_prop
  have hcl : IsClosed (P.noisyRawSet_52m L Δ σ0sq Θ S n) :=
    (hΘ.isClosed.preimage hc1).inter (hS.isClosed.preimage hc2)
  have hncp : 0 < nc Δ σ0sq n := div_pos (hΔ n _) hσ
  -- the inverse of the parametrisation
  let g : (Fin q → ℝ) × ℝ → P2Vec (q + 1) := fun p => WithLp.toLp 2
    (Fin.snoc (α := fun _ => ℝ) (fun j => (centre P.iτ P.iβ P.β0 (L n) p.1 j - P.ϑ0 j) / Δ n (Fin.castSucc j))
      (Real.log (p.2 / σ0sq) / nc Δ σ0sq n))
  have hg : ContinuousOn g (Θ ×ˢ S) := by
    refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 fun a => ?_)
    refine Fin.lastCases ?_ (fun j => ?_) a
    · simp only [Fin.snoc_last]
      refine ContinuousOn.div_const (ContinuousOn.log (continuousOn_snd.div_const _) fun p hp => ?_) _
      exact (div_pos (hSpos _ hp.2) hσ).ne'
    · simp only [Fin.snoc_castSucc]
      have : Continuous fun p : (Fin q → ℝ) × ℝ => centre P.iτ P.iβ P.β0 (L n) p.1 j := by
        simp only [centre, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        fun_prop
      exact ((this.sub continuous_const).div_const _).continuousOn
  refine ((hΘ.prod hS).image_of_continuousOn hg).of_isClosed_subset hcl fun u hu => ?_
  refine ⟨(P.cptN L (jetΔ Δ) n (jetRest q u.ofLp), σ0sq * Real.exp (nc Δ σ0sq n * u (Fin.last q))), ⟨hu.1, hu.2⟩, ?_⟩
  ext a
  refine Fin.lastCases ?_ (fun j => ?_) a
  · simp only [g, Fin.snoc_last]
    rw [mul_div_cancel_left₀ _ hσ.ne', Real.log_exp, mul_div_cancel_left₀ _ hncp.ne']
  · simp only [g, Fin.snoc_castSucc]
    rw [P.cptN_eq_uncentre, centre_uncentre _ P.τβ]
    simp only [Pi.add_apply, add_sub_cancel_left, jetRest_apply, jetΔ]
    rw [mul_div_cancel_left₀ _ (hΔ n _).ne']

lemma zero_mem_noisyRawSet_55c (L : ℕ → ℝ) (Δ : ℕ → Fin (q + 1) → ℝ) {σ0sq : ℝ} {Θ : Set (Fin q → ℝ)}
    (h0 : P.ϑ0 ∈ Θ) {S : Set ℝ} (hS : σ0sq ∈ S) (n : ℕ) :
    (0 : P2Vec (q + 1)) ∈ P.noisyRawSet_52m L Δ σ0sq Θ S n := by
  refine ⟨?_, ?_⟩
  · show P.cptN L (jetΔ Δ) n (jetRest q (0 : Fin (q + 1) → ℝ)) ∈ Θ
    simpa [cptN] using h0
  · show σ0sq * Real.exp (nc Δ σ0sq n * (0 : ℝ)) ∈ S
    simpa using hS

variable {P} {Θ Θ' : Set (Fin q → ℝ)} {H H' : Set (P2Vec r)} {βlo βhi : ℝ}
  {γ : Fin q → ℝ} {γ' c C : ℝ}
  {D2ℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ)}
  {Dηℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → (P2Vec r →L[ℝ] ℝ)}

/-- `(u,η) ↦ Σₙ(u,η)` is continuous on `{ϑ(u) ∈ Θ'} × H'`. -/
theorem NlBetaAssH2_53o.sig_contOn_55c (h : P.NlBetaAssH2_53o Θ Θ' H H' βlo βhi γ γ' D2ℓ Dηℓ c C)
    (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (Δ : ℕ → Fin (q + 1) → ℝ) (hΔ : ∀ n a, 0 < Δ n a) (σ0sq : ℝ) (hσ : 0 < σ0sq) (n : ℕ) :
    ContinuousOn (fun p : P2Vec (q + 1) × P2Vec r => (P.noisyCov L K xd Δ hΔ σ0sq hσ).Sig n p.1 p.2)
      {p | P.cpt L Δ n p.1 ∈ Θ' ∧ p.2 ∈ H'} := by
  intro p hp
  refine ContinuousAt.continuousWithinAt ?_
  refine tendsto_pi_nhds.2 fun j => tendsto_pi_nhds.2 fun k => ?_
  let Lp : EuclideanSpace ℝ (Fin r) →L[ℝ] P2Vec r := ContinuousLinearMap.id ℝ _
  have hz : (P.ϑ0, P.η0) + P.affUP_53o L Δ n Lp (p.1.ofLp, p.2 - P.η0) ∈ Θ' ×ˢ H' := by
    refine ⟨?_, ?_⟩
    · rw [affUP_fst_53o]; exact hp.1
    · rw [affUP_snd_53o]
      show p.2 - P.η0 + P.η0 ∈ H'
      rw [sub_add_cancel]; exact hp.2
  have hd := (h.sigEntry_differentiableAt_53o L K xd Δ hΔ σ0sq hσ n Lp j k hz).continuousAt
  have hm : ContinuousAt (fun p : P2Vec (q + 1) × P2Vec r => (p.1.ofLp, p.2 - P.η0)) p :=
    (((PiLp.continuous_ofLp 2 _).comp continuous_fst).prodMk (continuous_snd.sub continuous_const)).continuousAt
  have hcomp := ContinuousAt.comp (f := fun p : P2Vec (q + 1) × P2Vec r => (p.1.ofLp, p.2 - P.η0)) (x := p) (g := fun z : (Fin (q + 1) → ℝ) × EuclideanSpace ℝ (Fin r) =>
      (P.noisyCov L K xd Δ hΔ σ0sq hσ).Sig n (WithLp.toLp 2 z.1) (Lp z.2 + P.η0) j k) hd hm
  refine (hcomp.congr (Eventually.of_forall fun p' => ?_))
  show (P.noisyCov L K xd Δ hΔ σ0sq hσ).Sig n p'.1 (p'.2 - P.η0 + P.η0) j k = _
  rw [sub_add_cancel]

/-- **Existence, at every `n`, of an exact maximiser over `Θ × H₁ × S` computed from the stage data**, for every
compact nonempty `H₁ ⊆ H` (`H₁ = {η*}` and `H₁ = H` included). -/
theorem NlBetaAssH2_53o.exists_isMax_55c (h : P.NlBetaAssH2_53o Θ Θ' H H' βlo βhi γ γ' D2ℓ Dηℓ c C)
    (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (Δ : ℕ → Fin (q + 1) → ℝ) (hΔ : ∀ n a, 0 < Δ n a) (σ0sq : ℝ) (hσ : 0 < σ0sq) (A : P2Atoms (q + 1) r K)
    {S : Set ℝ} (hS : IsCompact S) (hSpos : ∀ s ∈ S, 0 < s) (hS0 : σ0sq ∈ S)
    {H₁ : Set (P2Vec r)} (hH1 : H₁ ⊆ H) (hHc : IsCompact H₁) (hne : H₁.Nonempty) :
    ∃ uh eh, ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).IsMax ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).L
        (P.noisyRawSet_52m L Δ σ0sq Θ S) H₁ uh eh ∧
      (P.noisyCov L K xd Δ hΔ σ0sq hσ).toGauss.IsStageStat uh ∧
      (P.noisyCov L K xd Δ hΔ σ0sq hσ).toGauss.IsStageStat eh := by
  set G := (P.noisyCov L K xd Δ hΔ σ0sq hσ).toGauss with hG
  obtain ⟨Cη, RH, hN⟩ := h.base.nuis
  obtain ⟨η₁, hη₁⟩ := hne
  have hΘc : IsCompact Θ := by obtain ⟨a, b, e⟩ := h.base.box; rw [e]; exact isCompact_Icc
  have hU := P.isCompact_noisyRawSet_55c L Δ hΔ hσ hΘc hS hSpos
  have hU0 := P.zero_mem_noisyRawSet_55c L Δ (interior_subset h.base.mem_int) hS0
  have key : ∀ n (y : Fin (K n) → ℝ), ∃ p ∈ P.noisyRawSet_52m L Δ σ0sq Θ S n ×ˢ H₁,
      IsMaxOn (fun p : P2Vec (q + 1) × P2Vec r => G.logLikY n p.1 p.2 (WithLp.toLp 2 y))
        (P.noisyRawSet_52m L Δ σ0sq Θ S n ×ˢ H₁) p := fun n y => by
    refine ((hU n).prod hHc).exists_isMaxOn ⟨(0, η₁), hU0 n, hη₁⟩ ?_
    have hsub : P.noisyRawSet_52m L Δ σ0sq Θ S n ×ˢ H₁ ⊆ {p | P.cpt L Δ n p.1 ∈ Θ' ∧ p.2 ∈ H'} := by
      rintro ⟨u, η⟩ ⟨hu, hη⟩
      refine ⟨?_, hN.sub (hH1 hη)⟩
      have := P.cpt_toLp_52m L Δ n u.ofLp
      show P.cpt L Δ n u ∈ Θ'
      rw [show u = WithLp.toLp 2 u.ofLp from rfl, this]
      exact h.base.sub hu.1
    have hlog := continuousOn_log_mvGaussianPDFReal (S := fun p : P2Vec (q + 1) × P2Vec r => G.Sig n p.1 p.2)
      ((h.sig_contOn_55c L K xd Δ hΔ σ0sq hσ n).mono hsub) (fun p _ => G.Sig_pd n p.1 p.2) (WithLp.toLp 2 y)
    exact hlog.sub continuousOn_const
  choose B hBU hBmax using key
  refine ⟨fun n ω => (B n (ω n)).1, fun n ω => (B n (ω n)).2, fun n ω => ⟨(hBU n (ω n)).1, (hBU n (ω n)).2,
    fun u hu η hη => isMaxOn_iff.1 (hBmax n (ω n)) (u, η) ⟨hu, hη⟩⟩, fun n ω ω' e => ?_, fun n ω ω' e => ?_⟩
  · show (B n (ω n)).1 = (B n (ω' n)).1
    rw [e]
  · show (B n (ω n)).2 = (B n (ω' n)).2
    rw [e]

end NlBetaFamily

end MLEJets.NlBeta
