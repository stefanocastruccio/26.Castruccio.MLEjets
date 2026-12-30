import MLEJets.Bridge.P2CNuisMLExist_51w

/-!
# `thm:part2`(c): existence of the joint maximum likelihood over a COMPACT nuisance set

Main text `thm:part2` (`sections/part2.tex` l.20–41), clause (c) l.36–37 ("maximum likelihood over all parameters
jointly, the nuisance and the noise variance included"); supplement `supp/part2.tex` l.536–539 (`p` ranges over
`Θ × H × S`, `H` compact convex; the likelihood is maximised over `Θ × H₁ × S`, `H₁ = H` or `{η*}`).

 proved the existence of a joint maximiser over `Θ × H₁ × S` only for FINITE `H₁` (wording point W1: the
paper takes existence for granted, and over a compact `H` it needs `Σₙ` continuous in the nuisance). Here:

* `NlBetaFamily.JointDomOn` (generic): local domination of `e^{ℓ}` jointly in `(θ, η)`, `η` in a set `H`;
* **`NlBetaFamily.noisy_Sig_continuous_uH`** (ANY `NlBetaFamily`): `(u, η) ↦ Σₙ(u, η)` is continuous on
  `P2Vec × H` when `(θ, η) ↦ ℓ(θ, η, ω)` is continuous on `ℝ^q × H` for every `ω` and `JointDomOn H` holds;
* `linkEll_continuousOn`, `linkEll_jointDomOn`: both hold for the Matérn link family of (c) as soon as the range
  function `a` is continuous on `H` (which the paper's nuisance bound `|∂_η log f| ≤ C w_γ'` on `H' ⊃ H` implies);
* **`affModelK_exists_isMax_jointH_52c`**: for the (c) model, every compact nonempty `H` with `a` continuous on `H`
  and every compact raw `Θr ∋` truth with `σ_ε² > 0`, there is a joint maximiser `(ϑ̂, η̂)` of the likelihood over
  `Θr × H` that is a statistic of the stage data (no dimension restriction, any design).

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBeta

open MeasureTheory Filter Topology Set Metric GaussianLean GaussianLean.Skeleton MLEJets.Bridge

variable {d : ℕ}

/-- **Joint local domination on a nuisance set `H`**: around every `(θ, η)`, `η ∈ H`, `e^{ℓ(t,η',ω)}` is dominated by
an integrable power `K(1+|ω|)^{-s'}`, `s' > d`, uniformly for `t` near `θ` and `η' ∈ H` near `η`. -/
def NlBetaFamily.JointDomOn {q r : ℕ} (P : NlBetaFamily q r d) (H : Set (P2Vec r)) : Prop :=
  ∀ θ : Fin q → ℝ, ∀ η ∈ H, ∃ ε > 0, ∃ K s' : ℝ, (d : ℝ) < s' ∧ ∀ t ∈ ball θ ε, ∀ η' ∈ H, dist η' η < ε →
    ∀ ω : EuclideanSpace ℝ (Fin d), Real.exp (P.ℓ t η' ω) ≤ K * (1 + ‖ω‖) ^ (-s')

/-- **`(u, η) ↦ Σₙ(u, η)` is continuous on `P2Vec × H`** for the noisy data of ANY `NlBetaFamily` whose log-density is
continuous in `(θ, η)` on `ℝ^q × H` and locally dominated jointly (`JointDomOn H`); dominated convergence. -/
theorem NlBetaFamily.noisy_Sig_continuous_uH {q r : ℕ} (P : NlBetaFamily q r d) (L : ℕ → ℝ) (K : ℕ → ℕ)
    (x : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (Δ : ℕ → Fin (q + 1) → ℝ) (hΔ : ∀ n a, 0 < Δ n a)
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (n : ℕ) {H : Set (P2Vec r)}
    (hjc : ∀ ω, Continuous fun p : (Fin q → ℝ) × H => P.ℓ p.1 p.2 ω)
    (hdom : P.JointDomOn H) :
    Continuous fun p : P2Vec (q + 1) × H => (P.noisyCov L K x Δ hΔ σ0sq hσ).Sig n p.1 p.2 := by
  have hp := P.continuous_cpt L Δ n
  have hmap : Continuous fun p : P2Vec (q + 1) × H => ((P.cpt L Δ n p.1, p.2) : (Fin q → ℝ) × H) :=
    (hp.comp continuous_fst).prodMk continuous_snd
  have hℓ : ∀ ω, Continuous fun p : P2Vec (q + 1) × H => P.ℓ (P.cpt L Δ n p.1) p.2 ω := fun ω =>
    (hjc ω).comp hmap
  have h1 : Continuous fun p : P2Vec (q + 1) × H =>
      specCov volume (x n) (fun ω => Real.exp (P.ℓ (P.cpt L Δ n p.1) p.2 ω)) := by
    refine continuous_specCov_of_dominated (β := P2Vec (q + 1) × H) (μ := (volume : Measure (EuclideanSpace ℝ (Fin d)))) (x n)
      (w := fun p ω => Real.exp (P.ℓ (P.cpt L Δ n p.1) p.2 ω))
      (fun p => (Real.measurable_exp.comp (P.meas _ _)).aestronglyMeasurable)
      (fun ω => Real.continuous_exp.comp (hℓ ω)) fun p₀ => ?_
    obtain ⟨ε, hε, Kc, s', hs', hK⟩ := hdom (P.cpt L Δ n p₀.1) p₀.2 p₀.2.2
    refine ⟨fun ω => Kc * (1 + ‖ω‖) ^ (-s'),
      (integrable_one_add_norm (by rw [finrank_euclideanSpace_fin]; exact hs')).const_mul Kc, ?_⟩
    have hc1 : ∀ᶠ p in 𝓝 p₀, P.cpt L Δ n p.1 ∈ ball (P.cpt L Δ n p₀.1) ε :=
      (hp.comp continuous_fst).continuousAt.preimage_mem_nhds (ball_mem_nhds _ hε)
    have hc2 : ∀ᶠ p in 𝓝 p₀, (p.2 : P2Vec r) ∈ ball (p₀.2 : P2Vec r) ε :=
      (continuous_subtypeVal.comp continuous_snd).continuousAt.preimage_mem_nhds (ball_mem_nhds _ hε)
    filter_upwards [hc1, hc2] with p hp1 hp2 ω
    rw [abs_of_pos (Real.exp_pos _)]
    exact hK _ hp1 _ p.2.2 (mem_ball.1 hp2) ω
  have h2 : Continuous fun p : P2Vec (q + 1) × H =>
      σ0sq * Real.exp (Δ n (Fin.last q) * p.1 (Fin.last q) / σ0sq) := by
    have : Continuous fun u : P2Vec (q + 1) => σ0sq * Real.exp (Δ n (Fin.last q) * u (Fin.last q) / σ0sq) := by
      fun_prop
    exact this.comp continuous_fst
  exact h1.add (h2.smul continuous_const)

section Link

variable {r : ℕ} (a : P2Vec r → ℝ) {βm β0 : ℝ} (B : SmLinkData βm β0)

lemma SmLinkData.continuous_b (B : SmLinkData βm β0) : Continuous B.b :=
  continuous_iff_continuousAt.2 fun β => (B.deriv β).continuousAt

/-- `(θ, η) ↦ ℓ(θ, η, ω)` of the Matérn link family is continuous on `ℝ² × H` when `a` is continuous on `H`. -/
lemma linkEll_continuous_H (ha : ∀ η, 0 < a η) {H : Set (P2Vec r)} (haH : ContinuousOn a H)
    (ω : EuclideanSpace ℝ (Fin d)) :
    Continuous fun p : (Fin 2 → ℝ) × H => linkEll (d := d) a B p.1 p.2 ω := by
  unfold linkEll
  have hA : Continuous fun p : (Fin 2 → ℝ) × H => a p.2 :=
    (continuousOn_iff_continuous_domRestrict.1 haH).comp continuous_snd
  have hlog : Continuous fun p : (Fin 2 → ℝ) × H => Real.log (a p.2 + ‖ω‖ ^ 2) :=
    (hA.add continuous_const).log fun p => (add_pos_of_pos_of_nonneg (ha _) (sq_nonneg _)).ne'
  have hb : Continuous fun p : (Fin 2 → ℝ) × H => B.b (p.1 1) :=
    B.continuous_b.comp ((continuous_apply 1).comp continuous_fst)
  exact ((continuous_apply 0).comp continuous_fst).sub (hb.mul hlog)

/-- **Joint local domination** of the Matérn link family on `H` when `a` is continuous on `H`. -/
lemma linkEll_jointDom (ha : ∀ η, 0 < a η) (hdm : (d : ℝ) < 2 * βm) {H : Set (P2Vec r)}
    (haH : ContinuousOn a H) (θ : Fin 2 → ℝ) (η : P2Vec r) (hη : η ∈ H) :
    ∃ ε > 0, ∃ K s' : ℝ, (d : ℝ) < s' ∧ ∀ t ∈ ball θ ε, ∀ η' ∈ H, dist η' η < ε →
      ∀ ω : EuclideanSpace ℝ (Fin d), Real.exp (linkEll a B t η' ω) ≤ K * (1 + ‖ω‖) ^ (-s') := by
  set A := a η
  have hA0 : 0 < A := ha η
  obtain ⟨δ, hδ, hδa⟩ := Metric.continuousOn_iff.1 haH η hη (A / 2) (by linarith)
  set c := min (A / 2) 1 / 2
  have hc0 : 0 < c := by have := lt_min (half_pos hA0) one_pos; positivity
  have hc1 : c ≤ 1 := by
    have : min (A / 2) 1 ≤ 1 := min_le_right _ _
    simp only [c]; linarith
  set Bb := B.b (θ 1 + 1)
  set K := Real.exp (θ 0 + 1) * c ^ (-Bb)
  refine ⟨min δ 1, lt_min hδ one_pos, K, 2 * βm, hdm, fun t ht η' hη' hd' ω => ?_⟩
  have ht' : dist t θ < 1 := (mem_ball.1 ht).trans_le (min_le_right _ _)
  have hdist : ∀ i, |t i - θ i| < 1 := fun i => by
    have := (norm_le_pi_norm (t - θ) i).trans_lt (by rwa [dist_eq_norm] at ht')
    simpa [Real.norm_eq_abs] using this
  have ht0 : t 0 ≤ θ 0 + 1 := by linarith [(abs_lt.1 (hdist 0)).2]
  have ht1 : t 1 ≤ θ 1 + 1 := by linarith [(abs_lt.1 (hdist 1)).2]
  have hb := B.lt (t 1)
  have hbB : B.b (t 1) ≤ Bb := B.mono ht1
  have hβm0 : 0 ≤ βm := by
    have : (0 : ℝ) ≤ d := by positivity
    linarith
  have hA' : A / 2 ≤ a η' := by
    have := hδa η' hη' (hd'.trans_le (min_le_left _ _))
    rw [Real.dist_eq] at this
    linarith [(abs_lt.1 this).1]
  set x := ‖ω‖
  have hx : 0 ≤ x := norm_nonneg _
  rw [exp_linkEll a B ha]
  set b := B.b (t 1)
  obtain ⟨hlo, -⟩ := sq_two_sided (ha η') x hx
  have hmin : c ≤ min (a η') 1 / 2 := by
    have : min (A / 2) 1 ≤ min (a η') 1 := min_le_min hA' le_rfl
    simp only [c]; linarith
  have hlo' : c * (1 + x) ^ 2 ≤ a η' + x ^ 2 :=
    (mul_le_mul_of_nonneg_right hmin (by positivity)).trans hlo
  have h1 : (a η' + x ^ 2) ^ (-b) ≤ (c * (1 + x) ^ 2) ^ (-b) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) hlo' (by linarith)
  have h2 : (c * (1 + x) ^ 2) ^ (-b) = c ^ (-b) * (1 + x) ^ (-(2 * b)) := by
    rw [Real.mul_rpow hc0.le (by positivity), show -(2 * b) = 2 * (-b) by ring,
      Real.rpow_mul (by positivity), Real.rpow_two]
  have h3 : c ^ (-b) ≤ c ^ (-Bb) := Real.rpow_le_rpow_of_exponent_ge hc0 hc1 (by linarith)
  have h4 : (1 + x) ^ (-(2 * b)) ≤ (1 + x) ^ (-(2 * βm)) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have h5 : Real.exp (t 0) ≤ Real.exp (θ 0 + 1) := Real.exp_le_exp.2 ht0
  calc Real.exp (t 0) * (a η' + x ^ 2) ^ (-b)
      ≤ Real.exp (θ 0 + 1) * (c ^ (-Bb) * (1 + x) ^ (-(2 * βm))) := by
        refine mul_le_mul h5 (h1.trans (h2.le.trans (mul_le_mul h3 h4 (by positivity) (by positivity))))
          (Real.rpow_nonneg (by linarith [ha η', sq_nonneg x]) _) (Real.exp_pos _).le
    _ = K * (1 + x) ^ (-(2 * βm)) := by ring

/-- **`JointDomOn H`** for the Matérn link family of (c) (any link data), `a` continuous on `H`. -/
lemma linkNlBeta_jointDomOn (ha : ∀ η, 0 < a η) (hdm : (d : ℝ) < 2 * βm) (hmβ : βm < β0) (τ0 : ℝ)
    (η0 : P2Vec r) {H : Set (P2Vec r)} (haH : ContinuousOn a H) :
    (linkNlBeta (d := d) a B ha hdm hmβ τ0 η0).JointDomOn H := fun θ η hη =>
  linkEll_jointDom a B ha hdm haH θ η hη

end Link

end MLEJets.NlBeta

namespace MLEJets.NlBetaW

open MLEJets.NlBeta MLEJets.Bridge
open Filter Topology MeasureTheory Set GaussianLean GaussianLean.Skeleton Matrix

variable {d : ℕ} {r : ℕ} (a : P2Vec r → ℝ) {βm β0 : ℝ} (ha : ∀ η, 0 < a η) (hdm : (d : ℝ) < 2 * βm)
  (hmβ : βm < β0) (Wq : WPar βm β0) (τ0 : ℝ) (η0 : P2Vec r)

/-- **Stage-datum joint maximiser over `Θr × H`** of the (c) model, `H` compact nonempty with `a` continuous on `H`,
`Θr` compact containing the truth with `σ_ε² > 0` on it. -/
theorem affModelK_exists_stageMaxH_52c (s : ℝ) (L : ℕ → ℝ) (K : ℕ → ℕ)
    (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (σ0sq : ℝ) (hσ : 0 < σ0sq)
    (A0 : P2Atoms (2 + 1) r K) (w : ℝ → ℝ) (Cn : ℝ)
    {Θr : Set (Fin 3 → ℝ)} (hΘc : IsCompact Θr) (hpos : ∀ p ∈ Θr, 0 < p 2) (h0 : ![0, 0, σ0sq] ∈ Θr)
    {H : Set (P2Vec r)} (hHc : IsCompact H) (hHne : H.Nonempty) (haH : ContinuousOn a H) :
    let M := affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn
    let U := fun n => {v : P2Vec (2 + 1) |
      rawV ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) σ0sq L n v.ofLp ∈ Θr}
    ∃ B : ∀ n, (Fin (K n) → ℝ) → P2Vec (2 + 1) × H, ∀ n y, (B n y).1 ∈ U n ∧
      ∀ u ∈ U n, ∀ η ∈ H,
        M.logLikY n u η (WithLp.toLp 2 y) ≤ M.logLikY n (B n y).1 (B n y).2 (WithLp.toLp 2 y) := by
  intro M U
  set P := linkNlBeta a Wq.data ha hdm hmβ τ0 η0
  have hΔ := P.natΔ_pos L K xd σ0sq
  have hU : ∀ n, IsCompact (U n) := fun n => isCompact_rawSlice hΔ hσ L n hΘc hpos
  have hU0 : ∀ n, (0 : P2Vec (2 + 1)) ∈ U n := fun n => by
    show rawV _ σ0sq L n (WithLp.ofLp (0 : P2Vec (2 + 1))) ∈ Θr
    convert h0 using 1
    ext i; fin_cases i <;> simp [rawV, affRaw]
  have : CompactSpace H := isCompact_iff_compactSpace.1 hHc
  obtain ⟨η₁, hη₁⟩ := hHne
  have hS : ∀ n, Continuous fun p : P2Vec (2 + 1) × H => M.Sig n p.1 p.2 := fun n =>
    P.noisy_Sig_continuous_uH L K xd (P.natΔ L K xd σ0sq) hΔ σ0sq hσ n
      (fun ω => linkEll_continuous_H a Wq.data ha haH ω) (linkNlBeta_jointDomOn a Wq.data ha hdm hmβ τ0 η0 haH)
  have key : ∀ n (y : Fin (K n) → ℝ), ∃ p ∈ U n ×ˢ (univ : Set H),
      IsMaxOn (fun p : P2Vec (2 + 1) × H => M.logLikY n p.1 p.2 (WithLp.toLp 2 y)) (U n ×ˢ univ) p :=
    fun n y => by
    refine ((hU n).prod isCompact_univ).exists_isMaxOn ⟨(0, ⟨η₁, hη₁⟩), hU0 n, mem_univ _⟩ ?_
    have hlog := continuousOn_log_mvGaussianPDFReal (S := fun p : P2Vec (2 + 1) × H => M.Sig n p.1 p.2)
      (K := U n ×ˢ univ) (hS n).continuousOn
      (fun p _ => (affCNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).toGauss.Sig_pd n p.1 p.2)
      (WithLp.toLp 2 y)
    exact hlog.sub continuousOn_const
  choose B hBU hBmax using key
  exact ⟨B, fun n y => ⟨(hBU n y).1, fun u hu η hη =>
    isMaxOn_iff.1 (hBmax n y) (u, ⟨η, hη⟩) ⟨hu, mem_univ _⟩⟩⟩

/-- **Existence of a stage-statistic JOINT maximiser over `Θr × H`, `H` compact** (the paper's `H₁ = H`, supp
l.536–539), for the (c) model in every dimension and on every design: `a` continuous on `H`, `Θr` compact with the
truth in it and `σ_ε² > 0` on it. -/
theorem affModelK_exists_isMax_jointH_52c (s : ℝ) (L : ℕ → ℝ) (K : ℕ → ℕ)
    (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (σ0sq : ℝ) (hσ : 0 < σ0sq)
    (A0 : P2Atoms (2 + 1) r K) (w : ℝ → ℝ) (Cn : ℝ)
    {Θr : Set (Fin 3 → ℝ)} (hΘc : IsCompact Θr) (hpos : ∀ p ∈ Θr, 0 < p 2) (h0 : ![0, 0, σ0sq] ∈ Θr)
    {H : Set (P2Vec r)} (hHc : IsCompact H) (hHne : H.Nonempty) (haH : ContinuousOn a H) :
    let M := affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn
    let U := fun n => {v : P2Vec (2 + 1) |
      rawV ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) σ0sq L n v.ofLp ∈ Θr}
    ∃ uh eh, M.IsMax M.L U H uh eh ∧
      (affCNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).toGauss.IsStageStat uh ∧
      (affCNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).toGauss.IsStageStat eh := by
  intro M U
  obtain ⟨B, hB⟩ := affModelK_exists_stageMaxH_52c a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn hΘc hpos h0
    hHc hHne haH
  refine ⟨fun n ω => (B n (ω n)).1, fun n ω => ((B n (ω n)).2 : P2Vec r),
    fun n ω => ⟨(hB n (ω n)).1, (B n (ω n)).2.2, fun u hu η hη => (hB n (ω n)).2 u hu η hη⟩, ?_, ?_⟩
  · intro n ω ω' hω
    show (B n (ω n)).1 = (B n (ω' n)).1
    rw [hω]
  · intro n ω ω' hω
    show ((B n (ω n)).2 : P2Vec r) = (B n (ω' n)).2
    rw [hω]

end MLEJets.NlBetaW
