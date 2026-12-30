import MLEJets.Bridge.P2CNuisMLJoint_51w
import MLEJets.Bridge.GridCentNuisExists_51h

noncomputable section
set_option autoImplicit false
namespace MLEJets.NlBeta
open MeasureTheory Filter Topology Set GaussianLean GaussianLean.Skeleton MLEJets.Bridge

variable {d : ℕ}

lemma NlBetaFamily.continuous_cpt {q r : ℕ} (P : NlBetaFamily q r d) (L : ℕ → ℝ) (Δ : ℕ → Fin (q + 1) → ℝ) (n : ℕ) :
    Continuous fun u : P2Vec (q + 1) => P.cpt L Δ n u := by
  unfold NlBetaFamily.cpt cmap
  refine continuous_const.add ((uncentreCLM _).continuous.comp ?_)
  fun_prop

/-- `u ↦ Σₙ(u,η)` is continuous for the noisy data of any `NlBetaFamily` (dominated convergence through `locDom`). -/
theorem NlBetaFamily.noisy_Sig_continuous_u {q r : ℕ} (P : NlBetaFamily q r d) (L : ℕ → ℝ) (K : ℕ → ℕ)
    (x : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (Δ : ℕ → Fin (q + 1) → ℝ) (hΔ : ∀ n a, 0 < Δ n a)
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (n : ℕ) (η : P2Vec r) :
    Continuous fun u => (P.noisyCov L K x Δ hΔ σ0sq hσ).Sig n u η := by
  have hp := P.continuous_cpt L Δ n
  have hℓ : ∀ ω, Continuous fun θ => P.ℓ θ η ω := fun ω =>
    continuous_iff_continuousAt.2 fun θ => (P.d1 θ η ω).continuousAt
  have h1 : Continuous fun u => specCov volume (x n) (fun ω => Real.exp (P.ℓ (P.cpt L Δ n u) η ω)) := by
    refine continuous_specCov_of_dominated (μ := volume) (x n)
      (w := fun u ω => Real.exp (P.ℓ (P.cpt L Δ n u) η ω))
      (fun u => (Real.measurable_exp.comp (P.meas _ _)).aestronglyMeasurable)
      (fun ω => Real.continuous_exp.comp ((hℓ ω).comp hp)) fun u₀ => ?_
    obtain ⟨ε, hε, Kc, s', hs', hK⟩ := P.locDom (P.cpt L Δ n u₀) η
    refine ⟨fun ω => Kc * (1 + ‖ω‖) ^ (-s'),
      (integrable_one_add_norm (by rw [finrank_euclideanSpace_fin]; exact hs')).const_mul Kc, ?_⟩
    filter_upwards [hp.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ hε)] with u hu ω
    rw [abs_of_pos (Real.exp_pos _)]
    exact (hK _ hu ω).1
  have h2 : Continuous fun u : P2Vec (q + 1) =>
      σ0sq * Real.exp (Δ n (Fin.last q) * u (Fin.last q) / σ0sq) := by fun_prop
  exact h1.add (h2.smul continuous_const)

end MLEJets.NlBeta

namespace MLEJets.NlBetaW

open MLEJets.NlBeta MLEJets.Bridge
open Filter Topology MeasureTheory Set GaussianLean GaussianLean.Skeleton Matrix

/-- Left inverse of `rawV` on `{p₂ > 0}`. -/
def rawInv (Δ : ℕ → Fin (2 + 1) → ℝ) (σ0sq : ℝ) (L : ℕ → ℝ) (n : ℕ) (p : Fin 3 → ℝ) : P2Vec (2 + 1) :=
  WithLp.toLp 2 ![(p 0 - 2 * L n * p 1) / Δ n 0, p 1 / Δ n 1, σ0sq / Δ n 2 * Real.log (p 2 / σ0sq)]

lemma rawInv_rawV {Δ : ℕ → Fin (2 + 1) → ℝ} (hΔ : ∀ n b, 0 < Δ n b) {σ0sq : ℝ} (hσ : 0 < σ0sq) (L : ℕ → ℝ)
    (n : ℕ) (v : P2Vec (2 + 1)) : rawInv Δ σ0sq L n (rawV Δ σ0sq L n v.ofLp) = v := by
  have h0 := (hΔ n 0).ne'
  have h1 := (hΔ n 1).ne'
  have h2 := (hΔ n 2).ne'
  ext i
  fin_cases i
  · simp [rawInv, rawV_apply0, rawV_apply1]
    field_simp
  · simp [rawInv, rawV_apply1]
    field_simp
  · simp only [rawInv, rawV_apply2]
    simp
    rw [mul_div_cancel_left₀ _ hσ.ne', Real.log_exp]
    field_simp

lemma continuousOn_rawInv (Δ : ℕ → Fin (2 + 1) → ℝ) {σ0sq : ℝ} (hσ : 0 < σ0sq) (L : ℕ → ℝ) (n : ℕ)
    {S : Set (Fin 3 → ℝ)} (hS : ∀ p ∈ S, 0 < p 2) : ContinuousOn (rawInv Δ σ0sq L n) S := by
  unfold rawInv
  refine (PiLp.continuous_toLp 2 _).comp_continuousOn ?_
  refine continuousOn_pi.2 fun i => ?_
  fin_cases i
  · exact (by fun_prop : Continuous fun p : Fin 3 → ℝ => (p 0 - 2 * L n * p 1) / Δ n 0).continuousOn
  · exact (by fun_prop : Continuous fun p : Fin 3 → ℝ => p 1 / Δ n 1).continuousOn
  · simp only [Fin.reduceFinMk, Fin.isValue, Matrix.cons_val]
    refine ContinuousOn.mul continuousOn_const ?_
    refine ContinuousOn.log ((continuous_apply 2).continuousOn.div_const _) fun p hp => ?_
    exact (div_pos (hS p hp) hσ).ne'

/-- **The slices of the raw parameter set are compact** when `Θr` is compact with `σ_ε² ≥ s₋ > 0` on it. -/
lemma isCompact_rawSlice {Δ : ℕ → Fin (2 + 1) → ℝ} (hΔ : ∀ n b, 0 < Δ n b) {σ0sq : ℝ} (hσ : 0 < σ0sq)
    (L : ℕ → ℝ) (n : ℕ) {Θr : Set (Fin 3 → ℝ)} (hΘc : IsCompact Θr) (hpos : ∀ p ∈ Θr, 0 < p 2) :
    IsCompact {v : P2Vec (2 + 1) | rawV Δ σ0sq L n v.ofLp ∈ Θr} := by
  have hc : Continuous fun v : P2Vec (2 + 1) => rawV Δ σ0sq L n v.ofLp := by
    unfold rawV affRaw
    refine continuous_pi fun i => ?_
    fin_cases i <;> simp <;> fun_prop
  refine (hΘc.image_of_continuousOn (continuousOn_rawInv Δ hσ L n hpos)).of_isClosed_subset
    (hΘc.isClosed.preimage hc) fun v hv => ⟨_, hv, rawInv_rawV hΔ hσ L n v⟩

variable {d : ℕ} {r : ℕ} (a : P2Vec r → ℝ) {βm β0 : ℝ} (ha : ∀ η, 0 < a η) (hdm : (d : ℝ) < 2 * βm)
  (hmβ : βm < β0) (Wq : WPar βm β0) (τ0 : ℝ) (η0 : P2Vec r)

/-- **Stage-datum maximiser on every slice `Θr × {η*}`** of the (c) model, for a compact raw parameter set `Θr`
containing the truth on which `σ_ε² > 0`. -/
theorem affModelK_exists_stageMax_51w (s : ℝ) (L : ℕ → ℝ) (K : ℕ → ℕ)
    (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (σ0sq : ℝ) (hσ : 0 < σ0sq)
    (A0 : P2Atoms (2 + 1) r K) (w : ℝ → ℝ) (Cn : ℝ)
    {Θr : Set (Fin 3 → ℝ)} (hΘc : IsCompact Θr) (hpos : ∀ p ∈ Θr, 0 < p 2) (h0 : ![0, 0, σ0sq] ∈ Θr)
    (ηs : P2Vec r) :
    let M := affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn
    let U := fun n => {v : P2Vec (2 + 1) |
      rawV ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) σ0sq L n v.ofLp ∈ Θr}
    ∃ B : ∀ n, (Fin (K n) → ℝ) → P2Vec (2 + 1), ∀ n y, B n y ∈ U n ∧
      ∀ u ∈ U n, M.logLikY n u ηs (WithLp.toLp 2 y) ≤ M.logLikY n (B n y) ηs (WithLp.toLp 2 y) := by
  intro M U
  set P := linkNlBeta a Wq.data ha hdm hmβ τ0 η0
  have hΔ := P.natΔ_pos L K xd σ0sq
  have hU : ∀ n, IsCompact (U n) := fun n => isCompact_rawSlice hΔ hσ L n hΘc hpos
  have hU0 : ∀ n, (0 : P2Vec (2 + 1)) ∈ U n := fun n => by
    show rawV _ σ0sq L n (WithLp.ofLp (0 : P2Vec (2 + 1))) ∈ Θr
    convert h0 using 1
    ext i; fin_cases i <;> simp [rawV, affRaw]
  have hS : ∀ n, Continuous fun u => M.Sig n u ηs := fun n =>
    P.noisy_Sig_continuous_u L K xd (P.natΔ L K xd σ0sq) hΔ σ0sq hσ n ηs
  have key : ∀ n (y : Fin (K n) → ℝ), ∃ u ∈ U n,
      IsMaxOn (fun u => M.logLikY n u ηs (WithLp.toLp 2 y)) (U n) u := fun n y => by
    refine (hU n).exists_isMaxOn ⟨0, hU0 n⟩ ?_
    have hlog := continuousOn_log_mvGaussianPDFReal (S := fun u => M.Sig n u ηs) (K := U n)
      (hS n).continuousOn (fun u _ => (affCNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).toGauss.Sig_pd n u ηs)
      (WithLp.toLp 2 y)
    exact hlog.sub continuousOn_const
  choose B hBU hBmax using key
  exact ⟨B, fun n y => ⟨hBU n y, fun u hu => isMaxOn_iff.1 (hBmax n y) u hu⟩⟩

/-- **Existence of a stage-statistic maximiser on every slice `Θr × {η*}`**. -/
theorem affModelK_exists_isMax_slice_51w (s : ℝ) (L : ℕ → ℝ) (K : ℕ → ℕ)
    (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (σ0sq : ℝ) (hσ : 0 < σ0sq)
    (A0 : P2Atoms (2 + 1) r K) (w : ℝ → ℝ) (Cn : ℝ)
    {Θr : Set (Fin 3 → ℝ)} (hΘc : IsCompact Θr) (hpos : ∀ p ∈ Θr, 0 < p 2) (h0 : ![0, 0, σ0sq] ∈ Θr)
    (ηs : P2Vec r) :
    let M := affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn
    let U := fun n => {v : P2Vec (2 + 1) |
      rawV ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) σ0sq L n v.ofLp ∈ Θr}
    ∃ u0 e0, M.IsMax M.L U {ηs} u0 e0 ∧
      (affCNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).toGauss.IsStageStat u0 := by
  intro M U
  obtain ⟨B, hB⟩ := affModelK_exists_stageMax_51w a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn hΘc hpos h0 ηs
  refine ⟨fun n ω => B n (ω n), fun _ _ => ηs, fun n ω => ⟨(hB n (ω n)).1, rfl, fun u hu η hη => ?_⟩, ?_⟩
  · rw [Set.mem_singleton_iff] at hη
    subst hη
    exact (hB n (ω n)).2 u hu
  · intro n ω ω' hω
    show B n (ω n) = B n (ω' n)
    rw [hω]

/-- **Existence of a stage-statistic JOINT maximiser over `Θr × H₁`**, `H₁` finite and nonempty, `Θr` compact. -/
theorem affModelK_exists_isMax_joint_51w (s : ℝ) (L : ℕ → ℝ) (K : ℕ → ℕ)
    (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (σ0sq : ℝ) (hσ : 0 < σ0sq)
    (A0 : P2Atoms (2 + 1) r K) (w : ℝ → ℝ) (Cn : ℝ)
    {Θr : Set (Fin 3 → ℝ)} (hΘc : IsCompact Θr) (hpos : ∀ p ∈ Θr, 0 < p 2) (h0 : ![0, 0, σ0sq] ∈ Θr)
    (H₁ : Finset (P2Vec r)) (hne : H₁.Nonempty) :
    let M := affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn
    let U := fun n => {v : P2Vec (2 + 1) |
      rawV ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) σ0sq L n v.ofLp ∈ Θr}
    ∃ uh eh, M.IsMax M.L U (H₁ : Set (P2Vec r)) uh eh ∧
      (affCNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).toGauss.IsStageStat uh ∧
      (affCNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).toGauss.IsStageStat eh := by
  intro M U
  classical
  have hsl := fun ηs => affModelK_exists_stageMax_51w a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn hΘc hpos
    h0 ηs
  choose B hB using hsl
  -- the best slice at each stage datum
  have key : ∀ n (y : Fin (K n) → ℝ), ∃ η ∈ H₁, ∀ η' ∈ H₁,
      M.logLikY n (B η' n y) η' (WithLp.toLp 2 y) ≤ M.logLikY n (B η n y) η (WithLp.toLp 2 y) :=
    fun n y => H₁.exists_max_image (fun η => M.logLikY n (B η n y) η (WithLp.toLp 2 y)) hne
  choose E hEH hEmax using key
  refine ⟨fun n ω => B (E n (ω n)) n (ω n), fun n ω => E n (ω n),
    fun n ω => ⟨(hB (E n (ω n)) n (ω n)).1, hEH n (ω n), fun u hu η hη => ?_⟩, ?_, ?_⟩
  · exact ((hB η n (ω n)).2 u hu).trans (hEmax n (ω n) η hη)
  · intro n ω ω' hω
    show B (E n (ω n)) n (ω n) = B (E n (ω' n)) n (ω' n)
    rw [hω]
  · intro n ω ω' hω
    show E n (ω n) = E n (ω' n)
    rw [hω]

/-- **`thm:part2`(c), maximum likelihood with the nuisance maximised JOINTLY over a finite `H₁`, compact `Θr`**
(`d ≤ 3`, prop:nlorders designs): a stage-statistic joint maximiser exists, and every one is efficient under `P₀`. -/
theorem affFamilyK_nlbeta_c_joint_cpt_51w (hd3 : d ≤ 3) (hd : 1 ≤ d) (s : ℝ) (hs : 0 ≤ s) (L : ℕ → ℝ)
    (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (hL : ∀ n, L n = Lsc β0 (K n))
    {D D₂ : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hDi : (interior D₂).Nonempty)
    (hxD : ∀ n j, xd n j ∈ D)
    (A0 : P2Atoms (2 + 1) r K) (hK : Tendsto K atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D₂, ∃ i, dist (xd n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))))
    {cK' : ℝ} (hcK' : 0 < cK') (hKn : ∀ᶠ n : ℕ in atTop, cK' * (n : ℝ) ≤ (K n : ℝ))
    (w : ℝ → ℝ) (Cn : ℝ) (hw : ∀ t, 0 ≤ w t) (hCn : 0 ≤ Cn) (hCh : 0 < Ch)
    (Θr : Set (Fin 3 → ℝ)) (hΘc : IsCompact Θr) {tlo thi blo bhi slo shi : ℝ} (hblo : 0 ≤ blo) (hbhi : 0 ≤ bhi)
    (hbW : blo ≤ Wq.h) (hslo : 0 < slo)
    (hΘr : ∀ v ∈ Θr, tlo ≤ v 0 ∧ v 0 ≤ thi ∧ -blo ≤ v 1 ∧ v 1 ≤ bhi ∧ slo ≤ v 2 ∧ v 2 ≤ shi)
    (hΘ0 : Θr ∈ 𝓝 ![0, 0, σ0sq]) (H₁ : Finset (P2Vec r)) (hne : H₁.Nonempty) :
    let M := affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn
    let U := fun n => {v : P2Vec (2 + 1) |
      rawV ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) σ0sq L n v.ofLp ∈ Θr}
    (∃ uh eh, M.IsMax M.L U (H₁ : Set (P2Vec r)) uh eh ∧
      (affCNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).toGauss.IsStageStat uh ∧
      (affCNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).toGauss.IsStageStat eh) ∧
    ∀ uh eh, M.IsMax M.L U (H₁ : Set (P2Vec r)) uh eh →
      (affCNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).toGauss.IsStageStat uh →
      (affCNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).toGauss.IsStageStat eh →
      M.Expand uh M.η0 := by
  intro M U
  have hpos : ∀ p ∈ Θr, 0 < p 2 := fun p hp => hslo.trans_le (hΘr p hp).2.2.2.2.1
  have h0 : ![0, 0, σ0sq] ∈ Θr := mem_of_mem_nhds hΘ0
  refine ⟨affModelK_exists_isMax_joint_51w a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn hΘc hpos h0 H₁ hne,
    affFamilyK_nlbeta_c_joint_51w a ha hdm hmβ Wq τ0 η0 hd3 hd s hs L K xd σ0sq hσ hL hD hDi hxD A0 hK hfill
      hcK' hKn w Cn hw hCn hCh Θr hblo hbhi hbW hslo hΘr hΘ0 H₁ fun ηs _ =>
      affModelK_exists_isMax_slice_51w a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn hΘc hpos h0 ηs⟩

end MLEJets.NlBetaW
