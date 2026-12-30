import MLEJets.GridTaper.Companion5bCentred
import MLEJets.GridTaper.Companion5bCLTReduce
import MLEJets.GridTaper.Companion5bSlutskyLS
/-!
# Companion Theorem 5(b), conclusion (3): negligibility from the random Gram and score limits

(supplement `app:unknownbeta`, Proposition `onestep`, steps (d)–(e).)

Both the re-centred one-step estimator and the oracle are normalized least-squares fits (`thetaHatC_score_form`,
`oracle_score_form`):

  `D^{e 1/2}(θ̂^c - θ) = (Ĥ^c_N)⁻¹ ŝ^c_N`,   `D^{e 1/2}(μ̂^e - (μ,0)) = (H̃^e_N)⁻¹ s^e_N`,

with `Ĥ^c_N = D^{-1/2}𝓗^c D^{-1/2}` (`HcT`), `ŝ^c_N = D^{-1/2}∑_k Q∇m_k{Z_k - ∇m_kᵀ(μ, β - β̃)}` (`scT`),
`H̃^e_N = normGram 𝒦_N a^e` and `s^e_N = D^{-1/2}∑_k a^e_k{Z_k - (a^e_k)ᵀ(μ,0)}` (`sE`).
`negligible_of_score`: if `Ĥ^c_N → G_{e,c}` in probability and `ŝ^c_N - s^e_N = o_P(1)` (the content of steps
(b)–(d)), then `D^{e 1/2}(θ̂^c - θ) - D^{e 1/2}(μ̂^e - (μ,0)) = o_P(1)`, the negligibility input of
`clt3_of_negligible`. (`s^e_N = O_P(1)` and `P(𝓗(θ̃) singular) → 0` are proved here.)
-/

open MeasureTheory ProbabilityTheory Filter GaussianLean Metric Matrix AsymptoticStats
open scoped Real Topology

noncomputable section

namespace Microergodic.C5b

variable {d J : ℕ}

/-- `o_P` transfers along equality on events of probability tending to one. -/
lemma isLittleOP_of_eq_on {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)} {P : (N : ℕ) → Measure (Ω N)}
    {E : Type*} [SeminormedAddCommGroup E] {X Y : ∀ N, Ω N → E} {r : ℕ → ℝ}
    (S : ∀ N, Set (Ω N)) (hS : Tendsto (fun N => P N (S N)ᶜ) atTop (𝓝 0))
    (hXY : ∀ᶠ N in atTop, ∀ ω ∈ S N, X N ω = Y N ω) (hY : IsLittleOP P atTop Y r) :
    IsLittleOP P atTop X r := by
  intro ε hε
  have h2 : Tendsto (fun N => P N {ω | ε * ‖r N‖ < ‖Y N ω‖} + P N (S N)ᶜ) atTop (𝓝 0) := by
    simpa using (hY ε hε).add hS
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hXY] with N hN
  refine (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
  by_cases hωS : ω ∈ S N
  · left; simpa [hN ω hωS] using hω
  · right; exact hωS

/-- `P(det Â_N = 0) → 0` when `Â_N → G` in probability, `G` invertible. -/
lemma prob_det_zero {p : ℕ} {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)} {P : (N : ℕ) → Measure (Ω N)}
    (A : ∀ N, Ω N → Matrix (Fin p) (Fin p) ℝ) (G : Matrix (Fin p) (Fin p) ℝ) (hG : IsUnit G.det)
    (hA : TendstoInProb P atTop (fun N ω => toPi (A N ω)) (toPi G)) :
    Tendsto (fun N => P N {ω | (A N ω).det = 0}) atTop (𝓝 0) := by
  have hc : Continuous fun F : Fin p → Fin p → ℝ => (Matrix.of F).det := continuous_of_pi.matrix_det
  have hd := hA.continuousAt_comp hc.continuousAt
  have h := hd |G.det| (abs_pos.2 hG.ne_zero)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
    fun N => measure_mono fun ω hω => ?_
  simp only [Set.mem_ofPred_eq] at hω ⊢
  have e1 : (Matrix.of (toPi (A N ω))).det = (A N ω).det := rfl
  have e2 : (Matrix.of (toPi G)).det = G.det := rfl
  rw [e1, e2, hω, zero_sub, norm_neg, Real.norm_eq_abs]

section Defs

variable (D : GridDesign d J) (bβ : ℝ → Fin (J + 1) → Freq d → ℝ) (μ : Fin (J + 1) → ℝ) (β : ℝ)

/-- `∇m_k(θ̃)` at the pilot `β̃`. -/
def gT (N : ℕ) (βt : ℝ) (y : Fin (D.n N) → ℝ) : (Fin d → ℤ) → Fin (J + 2) → ℝ :=
  gradm D bβ N (muTilde D bβ N βt y) βt

/-- `c = 2μ̂_0 log N`. -/
def cT (N : ℕ) (βt : ℝ) (y : Fin (D.n N) → ℝ) : ℝ := 2 * gnStep D bβ N βt y 0 * Real.log (Nh D N)

/-- The normalized centred random Gram matrix `Ĥ^c_N = D^{-1/2}𝓗^c D^{-1/2}`. -/
def HcT (N : ℕ) (βt : ℝ) (y : Fin (D.n N) → ℝ) : Matrix (Fin (J + 2)) (Fin (J + 2)) ℝ :=
  invSqrtD (D.K N) (aE D bβ N μ β) * gramOn (D.K N) (fun m => Qc (cT D bβ N βt y) *ᵥ gT D bβ N βt y m) *
    invSqrtD (D.K N) (aE D bβ N μ β)

/-- The normalized centred random score `ŝ^c_N`. -/
def scT (N : ℕ) (βt : ℝ) (y : Fin (D.n N) → ℝ) : Fin (J + 2) → ℝ :=
  invSqrtD (D.K N) (aE D bβ N μ β) *ᵥ ∑ m ∈ D.K N,
    (Zk D bβ N βt y m - gT D bβ N βt y m ⬝ᵥ snoc μ (β - βt)) • (Qc (cT D bβ N βt y) *ᵥ gT D bβ N βt y m)

/-- The normalized oracle score `s^e_N`. -/
def sE (N : ℕ) (y : Fin (D.n N) → ℝ) : Fin (J + 2) → ℝ :=
  invSqrtD (D.K N) (aE D bβ N μ β) *ᵥ ∑ m ∈ D.K N,
    (Zk D bβ N β y m - aE D bβ N μ β m ⬝ᵥ snoc μ 0) • aE D bβ N μ β m

/-- **The oracle in score form**. -/
lemma oracle_score_form (N : ℕ) (y : Fin (D.n N) → ℝ) (hH : IsUnit (gramOn (D.K N) (aE D bβ N μ β)).det)
    (hδ : ∀ j, 0 < gramDiag (D.K N) (aE D bβ N μ β) j) :
    (oracleNorm D bβ μ β N y).ofLp = (normGram (D.K N) (aE D bβ N μ β))⁻¹ *ᵥ sE D bβ μ β N y := by
  rw [oracleNorm, ← WithLp.toLp_sub, ofLp_toEuclideanCLM]
  have e := ls_normalized_error _ hH _ hδ (∑ m ∈ D.K N, Zk D bβ N β y m • aE D bβ N μ β m) (snoc μ 0)
  have hs : ∑ m ∈ D.K N, Zk D bβ N β y m • aE D bβ N μ β m - gramOn (D.K N) (aE D bβ N μ β) *ᵥ snoc μ 0 =
      ∑ m ∈ D.K N, (Zk D bβ N β y m - aE D bβ N μ β m ⬝ᵥ snoc μ 0) • aE D bβ N μ β m := by
    rw [gramOn_mulVec, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => (sub_smul _ _ _).symm
  rw [hs] at e
  exact e

/-- **The re-centred one-step estimator in score form** (with `δ = D^e_N`). -/
lemma thetaNorm_score_form (N : ℕ) (βt : ℝ) (y : Fin (D.n N) → ℝ)
    (hH : IsUnit (gramOn (D.K N) (gT D bβ N βt y)).det) (hδ : ∀ j, 0 < gramDiag (D.K N) (aE D bβ N μ β) j) :
    (thetaNorm D bβ μ β N βt y).ofLp = (HcT D bβ μ β N βt y)⁻¹ *ᵥ scT D bβ μ β N βt y := by
  rw [thetaNorm, ← WithLp.toLp_sub, ofLp_toEuclideanCLM]
  simp only [WithLp.ofLp_toLp]
  exact thetaHatC_score_form D bβ N βt y hH _ hδ μ β

end Defs

variable {D : GridDesign d J} {bβ eβ ℓ : ℝ → Fin (J + 1) → Freq d → ℝ} {f : Freq d → ℝ}
  {μ : Fin (J + 1) → ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR lo hi : ℝ}

/-- **Negligibility of the one-step error** from the limits of the random normalized Gram matrix and score
(steps (b)–(d) of Proposition `onestep` are exactly `hG` and `hS`). -/
theorem negligible_of_score (R : RegC2 bβ eβ f lo hi)
    (Mo : GridModelPaper (withBasis D (bβ β)) f μ (eβ β) β γ γR) (A : AssD bβ eβ ℓ lo hi β γ γR)
    (H : LamRegInputs D bβ μ β (gridGec (eβ β) (ℓ β 0) β γ D.c) f)
    {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)} {P : (N : ℕ) → Measure (Ω N)}
    [∀ N, IsProbabilityMeasure (P N)]
    (ξ : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin (D.n N)))
    (hξ : ∀ N, HasLaw (ξ N) (multivariateGaussian 0 (D.S f N)) (P N))
    (βt : (N : ℕ) → (Fin (D.n N) → ℝ) → ℝ)
    (hG : TendstoInProb P atTop (fun N ω => toPi (HcT D bβ μ β N (βt N (ξ N ω).ofLp) (ξ N ω).ofLp))
      (toPi (gridGec (eβ β) (ℓ β 0) β γ D.c)))
    (hS : IsLittleOP P atTop (fun N ω => scT D bβ μ β N (βt N (ξ N ω).ofLp) (ξ N ω).ofLp -
      sE D bβ μ β N (ξ N ω).ofLp) 1) :
    IsLittleOP P atTop (fun N ω => thetaNorm D bβ μ β N (βt N (ξ N ω).ofLp) (ξ N ω).ofLp -
      oracleNorm D bβ μ β N (ξ N ω).ofLp) 1 := by
  set G := gridGec (eβ β) (ℓ β 0) β γ D.c
  have W := pgramInputsW_aE R Mo A H
  have hGu : IsUnit G.det := isUnit_iff_ne_zero.2 W.gram_posDef.det_pos.ne'
  -- a law for the limit, to use tightness of the oracle
  obtain ⟨Y, hY⟩ : ∃ Y : EuclideanSpace ℝ (Fin (J + 2)) → EuclideanSpace ℝ (Fin (J + 2)),
      HasLaw Y (multivariateGaussian 0 ((μ 0 ^ 2 * kappaChi D.χ D.L) • G⁻¹))
        (multivariateGaussian 0 ((μ 0 ^ 2 * kappaChi D.χ D.L) • G⁻¹)) :=
    ⟨id, HasLaw.id⟩
  have hO := oracleE_clt R Mo A H ξ hξ hY
  set L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (J + 2) => ℝ)).toContinuousLinearMap
  have hOb : AsymptoticStats.IsBigOP P atTop (fun N ω => (oracleNorm D bβ μ β N (ξ N ω).ofLp).ofLp) 1 :=
    (AsymptoticStats.TendstoInDistribution.isBigOP_one hO).clm L
  -- deterministic facts, eventually
  have hev : ∀ᶠ N in atTop, (∀ j, 0 < gramDiag (D.K N) (aE D bβ N μ β) j) ∧
      IsUnit (gramOn (D.K N) (aE D bβ N μ β)).det ∧ IsUnit (normGram (D.K N) (aE D bβ N μ β)).det := by
    have hdet : Tendsto (fun N => (normGram (D.K N) (aE D bβ N μ β)).det) atTop (𝓝 G.det) :=
      ((continuous_id.matrix_det).tendsto G).comp H.normGram_tendsto
    filter_upwards [W.eventually_diag_pos, W.eventually_isUnit, hdet.eventually_ne hGu.ne_zero] with N h1 h2 h3
    exact ⟨h1, h2, isUnit_iff_ne_zero.2 h3⟩
  -- `s^e_N = O_P(1)`
  have hNb : IsBigOP P atTop (fun N (_ : Ω N) => toPi (normGram (D.K N) (aE D bβ N μ β))) 1 := by
    refine isBigOP_of_isBigO ?_
    have ht : Tendsto (fun N => toPi (normGram (D.K N) (aE D bβ N μ β))) atTop (𝓝 (toPi G)) :=
      continuous_toPi.continuousAt.tendsto.comp H.normGram_tendsto
    exact ht.isBigO_one (F := ℝ)
  have hy : IsBigOP P atTop (fun N ω => sE D bβ μ β N (ξ N ω).ofLp) 1 := by
    have := hNb.of_norm_le_mul (W := fun N ω => sE D bβ μ β N (ξ N ω).ofLp) hOb ((J + 2 : ℕ) : ℝ) ?_
    · simpa using this
    filter_upwards [hev] with N hN ω
    have e := oracle_score_form D bβ μ β N (ξ N ω).ofLp hN.2.1 hN.1
    have e' : sE D bβ μ β N (ξ N ω).ofLp =
        normGram (D.K N) (aE D bβ N μ β) *ᵥ (oracleNorm D bβ μ β N (ξ N ω).ofLp).ofLp := by
      rw [e, mulVec_mulVec, mul_nonsing_inv _ hN.2.2, one_mulVec]
    rw [e']
    exact_mod_cast norm_mulVec_le_pi _ _
  -- Slutsky for the two fits
  have hLS := ls_slutsky (fun N ω => HcT D bβ μ β N (βt N (ξ N ω).ofLp) (ξ N ω).ofLp)
    (fun N => normGram (D.K N) (aE D bβ N μ β)) G hGu hG
    (continuous_toPi.continuousAt.tendsto.comp H.normGram_tendsto)
    (fun N ω => scT D bβ μ β N (βt N (ξ N ω).ofLp) (ξ N ω).ofLp) (fun N ω => sE D bβ μ β N (ξ N ω).ofLp) hS hy
  have hLS' := hLS.clm (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (J + 2) => ℝ)).symm.toContinuousLinearMap
  -- the event `{𝓗(θ̃) invertible}`
  set S : ∀ N, Set (Ω N) := fun N =>
    {ω | IsUnit (gramOn (D.K N) (gT D bβ N (βt N (ξ N ω).ofLp) (ξ N ω).ofLp)).det}
  have hSc : Tendsto (fun N => P N (S N)ᶜ) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (prob_det_zero _ G hGu hG) (fun _ => zero_le) fun N => measure_mono fun ω hω => ?_
    simp only [S, Set.mem_compl_iff, Set.mem_ofPred_eq, isUnit_iff_ne_zero, not_not] at hω
    simp only [Set.mem_ofPred_eq, HcT, gramOn_mulVec_left, det_mul, hω]
    ring
  refine isLittleOP_of_eq_on S hSc ?_ hLS'
  filter_upwards [hev] with N hN ω hω
  apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (J + 2) => ℝ)).injective
  simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply]
  change (thetaNorm D bβ μ β N _ _ - oracleNorm D bβ μ β N _).ofLp = _
  rw [WithLp.ofLp_sub, thetaNorm_score_form D bβ μ β N _ _ hω hN.1, oracle_score_form D bβ μ β N _ hN.2.1 hN.1]

end Microergodic.C5b
