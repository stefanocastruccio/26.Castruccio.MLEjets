import MLEJets.Bridge.P1GenlanLam
import MLEJets.Bridge.OneStepMeasurable

/-!
# Part 1: measurability of the one-step estimator and non-vacuity of the minimax bound

* `continuous_specCov_of_dominated` (general): `b ↦ specCov μ x (w b)` is continuous if `b ↦ w b ω` is continuous and
  `w` is locally dominated by an integrable function (dominated convergence, entrywise).
* `P1ScoreFamily.continuous_Sig`: on the Part 1 data of a family, `u ↦ Σₙ(u,η)` is continuous for every `η` (the
  local power-law domination `locDom` of `exp ℓ` and the differentiability `d1` of `ℓ` in `θ`).
* `P1ScoreFamily.measurable_oneStepEst_model`: on the Part 1 model the one-step estimator is measurable as soon as the
  pilot and `Î` are.
* `exists_subseq_posDef_of_eigBdd` (general, Bolzano–Weierstrass): an eventually two-sided eigenvalue-bounded
  sequence of symmetric matrices has a subsequence converging to a positive definite limit.
* `genlan_paper_LAM_meas`: `genlan_paper_LAM` with the a.e.-measurability premise of `AttainsAt` discharged from a
  measurable pilot and measurable `Î`, and with the non-vacuity of the subsequence quantifier of `LamMinimaxAt`:
  for every `η ∈ H₂` there is a strictly monotone `φ` and `Γ ≻ 0` with `Γ_{φ k}(η) → Γ`.

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Matrix GaussianLean.Skeleton.LK GaussianLean Set

set_option linter.unusedSectionVars false

section General

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasurableSpace V] [BorelSpace V]
  {μ : Measure V} {β : Type*} [TopologicalSpace β] [FirstCountableTopology β]

/-- **Continuity of the spectral covariance in the weight** (dominated convergence). -/
theorem continuous_specCov_of_dominated {k : ℕ} (x : Fin k → V) {w : β → V → ℝ}
    (hm : ∀ b, AEStronglyMeasurable (w b) μ) (hc : ∀ ω, Continuous fun b => w b ω)
    (hdom : ∀ b₀, ∃ g : V → ℝ, Integrable g μ ∧ ∀ᶠ b in 𝓝 b₀, ∀ ω, |w b ω| ≤ g ω) :
    Continuous fun b => specCov μ x (w b) := by
  refine continuous_pi fun j => continuous_pi fun l => ?_
  simp only [specCov, of_apply]
  rw [continuous_iff_continuousAt]
  intro b₀
  obtain ⟨g, hg, hb⟩ := hdom b₀
  refine continuousAt_of_dominated (bound := g) (Eventually.of_forall fun b =>
    ((continuous_cos_inner _).aestronglyMeasurable.mul (hm b))) ?_ hg
    (Eventually.of_forall fun ω => ((continuous_const.mul (hc ω)).continuousAt))
  filter_upwards [hb] with b hb'
  refine Eventually.of_forall fun ω => ?_
  rw [Real.norm_eq_abs, abs_mul]
  calc |Real.cos _| * |w b ω| ≤ 1 * |w b ω| :=
        mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) (abs_nonneg _)
    _ ≤ g ω := by rw [one_mul]; exact hb' ω

end General

section Subseq

variable {q : ℕ}

/-- Entries of a symmetric matrix with `0 ≤ xᵀΓx ≤ C|x|²` are bounded by `C` (polarization). -/
lemma abs_entry_le_of_quad {Γ : Matrix (Fin q) (Fin q) ℝ} (hs : Γ.IsHermitian) {C : ℝ}
    (h : ∀ x : Fin q → ℝ, 0 ≤ quad Γ x ∧ quad Γ x ≤ C * (x ⬝ᵥ x)) (i j : Fin q) : |Γ i j| ≤ C := by
  have hsym : Γ j i = Γ i j := by
    have := congrFun (congrFun hs j) i
    simpa [conjTranspose_apply] using this.symm
  set e : Fin q → Fin q → ℝ := fun a => Pi.single a 1
  have hq : ∀ x y : Fin q → ℝ, quad Γ (x + y) - quad Γ (x - y) = 2 * (x ⬝ᵥ Γ *ᵥ y + y ⬝ᵥ Γ *ᵥ x) := by
    intro x y
    simp only [quad, mulVec_add, mulVec_sub, dotProduct_add, dotProduct_sub, add_dotProduct, sub_dotProduct]
    ring
  have hij : e i ⬝ᵥ Γ *ᵥ e j = Γ i j := by simp [e, mulVec_single, dotProduct_single, single_dotProduct]
  have hji : e j ⬝ᵥ Γ *ᵥ e i = Γ i j := by
    rw [← hsym]; simp [e, mulVec_single, dotProduct_single, single_dotProduct]
  have hn : ∀ s : ℝ, s = 1 ∨ s = -1 → (e i + s • e j) ⬝ᵥ (e i + s • e j) ≤ 4 := by
    intro s hs'
    have h1 : (e i + s • e j) ⬝ᵥ (e i + s • e j) = 1 + 2 * s * (if i = j then 1 else 0) + s ^ 2 := by
      simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul, e,
        dotProduct_single, single_dotProduct, Pi.single_apply]
      by_cases hij : i = j
      · subst hij; simp; ring
      · simp [hij, Ne.symm hij]; ring
    rw [h1]
    rcases hs' with rfl | rfl <;> split_ifs <;> norm_num
  have hp := h (e i + e j)
  have hm := h (e i - e j)
  have hn1 := hn 1 (Or.inl rfl)
  have hn2 := hn (-1) (Or.inr rfl)
  rw [one_smul] at hn1
  rw [neg_one_smul, ← sub_eq_add_neg] at hn2
  have hC : 0 ≤ C := by
    by_contra hC; push Not at hC
    have := h (e i)
    have h1 : e i ⬝ᵥ e i = 1 := by simp [e]
    rw [h1] at this; linarith [this.1, this.2]
  have key := hq (e i) (e j)
  rw [hij, hji] at key
  rw [abs_le]
  constructor <;> nlinarith [hp.1, hp.2, hm.1, hm.2, mul_le_mul_of_nonneg_left hn1 hC,
    mul_le_mul_of_nonneg_left hn2 hC]

/-- **Bolzano–Weierstrass for eigenvalue-bounded information matrices**: an eventually symmetric sequence with
`c|x|² ≤ xᵀΓₙx ≤ C|x|²` eventually has a subsequence converging to a positive definite limit. -/
theorem exists_subseq_posDef_of_eigBdd {Γ : ℕ → Matrix (Fin q) (Fin q) ℝ} (hs : ∀ n, (Γ n).IsHermitian)
    (hE : EigBdd Γ) : ∃ (φ : ℕ → ℕ) (Γl : Matrix (Fin q) (Fin q) ℝ), StrictMono φ ∧
      Tendsto (fun k => Γ (φ k)) atTop (𝓝 Γl) ∧ Γl.PosDef := by
  obtain ⟨c, C, hc, hb⟩ := hE
  let s : Set (Matrix (Fin q) (Fin q) ℝ) := Set.pi univ fun _ => Set.pi univ fun _ => Icc (-C) C
  have hsc : IsCompact s := isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  have hfreq : ∃ᶠ n in atTop, Γ n ∈ s := by
    refine (hb.mono fun n hn => ?_).frequently
    intro i _ j _
    have hq : ∀ x : Fin q → ℝ, 0 ≤ quad (Γ n) x ∧ quad (Γ n) x ≤ C * (x ⬝ᵥ x) := fun x =>
      ⟨le_trans (mul_nonneg hc.le (by
        simp only [dotProduct]; exact Finset.sum_nonneg fun i _ => mul_self_nonneg (x i))) (hn x).1, (hn x).2⟩
    exact abs_le.1 (abs_entry_le_of_quad (hs n) hq i j)
  haveI : FirstCountableTopology (Matrix (Fin q) (Fin q) ℝ) :=
    inferInstanceAs (FirstCountableTopology (Fin q → Fin q → ℝ))
  obtain ⟨Γl, -, φ, hφ, hT⟩ := hsc.tendsto_subseq' hfreq
  refine ⟨φ, Γl, hφ, hT, ?_⟩
  have hherm : Γl.IsHermitian := by
    ext i j
    have h1 : Tendsto (fun k => Γ (φ k) j i) atTop (𝓝 (Γl j i)) :=
      (hT.apply_nhds j).apply_nhds i
    have h2 : Tendsto (fun k => Γ (φ k) i j) atTop (𝓝 (Γl i j)) :=
      (hT.apply_nhds i).apply_nhds j
    have h3 : (fun k => Γ (φ k) j i) = fun k => Γ (φ k) i j := funext fun k => by
      have := congrFun (congrFun (hs (φ k)) i) j
      simpa [conjTranspose_apply] using this
    rw [h3] at h1
    simpa [conjTranspose_apply] using tendsto_nhds_unique h1 h2
  rw [posDef_iff_dotProduct_mulVec]
  refine ⟨hherm, fun x hx => ?_⟩
  have hcont : Continuous fun M : Matrix (Fin q) (Fin q) ℝ => quad M x :=
    continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const)
  have hlim : Tendsto (fun k => quad (Γ (φ k)) x) atTop (𝓝 (quad Γl x)) := hcont.continuousAt.tendsto.comp hT
  have hev : ∀ᶠ k in atTop, c * (x ⬝ᵥ x) ≤ quad (Γ (φ k)) x :=
    (hφ.tendsto_atTop.eventually hb).mono fun k hk => (hk x).1
  have hge := ge_of_tendsto hlim hev
  have hxx : 0 < x ⬝ᵥ x := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
    simp only [dotProduct]
    exact lt_of_lt_of_le (mul_self_pos.2 hi) (Finset.single_le_sum (f := fun i => x i * x i)
      (fun i _ => mul_self_nonneg (x i)) (Finset.mem_univ i))
  simpa [quad] using lt_of_lt_of_le (mul_pos hc hxx) hge

/-- The subsequence of `exists_subseq_posDef_of_eigBdd` also works for any `Γ'ₙ` with `Γ'ₙ - Γₙ → 0` entrywise. -/
theorem exists_subseq_posDef_of_eigBdd_near {Γ Γ' : ℕ → Matrix (Fin q) (Fin q) ℝ} (hs : ∀ n, (Γ n).IsHermitian)
    (hE : EigBdd Γ) (hd : ∀ i j, Tendsto (fun n => Γ' n i j - Γ n i j) atTop (𝓝 0)) :
    ∃ (φ : ℕ → ℕ) (Γl : Matrix (Fin q) (Fin q) ℝ), StrictMono φ ∧
      Tendsto (fun k => Γ' (φ k)) atTop (𝓝 Γl) ∧ Γl.PosDef := by
  obtain ⟨φ, Γl, hφ, hT, hpd⟩ := exists_subseq_posDef_of_eigBdd hs hE
  refine ⟨φ, Γl, hφ, tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_, hpd⟩
  have h1 : Tendsto (fun k => Γ (φ k) i j) atTop (𝓝 (Γl i j)) :=
    (hT.apply_nhds i).apply_nhds j
  have h2 := (hd i j).comp hφ.tendsto_atTop
  have := h2.add h1
  simp only [zero_add] at this
  refine this.congr fun k => ?_
  simp

end Subseq


section Model

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ}

/-- **`u ↦ Σₙ(u,η)` is continuous on the Part 1 data of a family** (dominated convergence: `exp ℓ` is locally
dominated by `K(1+|ω|)^{-s}` (`locDom`) and `θ ↦ ℓ(θ,η)(ω)` is differentiable (`d1`)). -/
theorem P1ScoreFamily.continuous_Sig (P : P1ScoreFamily q N d) (K : ℕ → ℕ)
    (x : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (Δ : ℕ → Fin q → ℝ) (n : ℕ) (η : N) :
    Continuous fun u => (P.cov K x Δ).Sig n u η := by
  have hp : Continuous fun u : Fin q → ℝ => p3Loc P.θ0 (Δ n) u := by unfold p3Loc; fun_prop
  have hℓ : ∀ ω, Continuous fun θ => P.ℓ θ η ω := fun ω =>
    continuous_iff_continuousAt.2 fun θ => (P.d1 θ η ω).continuousAt
  refine continuous_specCov_of_dominated (μ := volume) (x n)
    (w := fun u ω => Real.exp (P.ℓ (p3Loc P.θ0 (Δ n) u) η ω))
    (fun u => (Real.measurable_exp.comp (P.meas _ _)).aestronglyMeasurable)
    (fun ω => Real.continuous_exp.comp ((hℓ ω).comp hp)) fun u₀ => ?_
  obtain ⟨ε, hε, Kc, hK⟩ := P.locDom (p3Loc P.θ0 (Δ n) u₀) η
  refine ⟨fun ω => Kc * (1 + ‖ω‖) ^ (-P.s),
    (integrable_one_add_norm (by rw [finrank_euclideanSpace_fin]; exact P.s_gt)).const_mul Kc, ?_⟩
  filter_upwards [hp.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ hε)] with u hu ω
  rw [abs_of_pos (Real.exp_pos _)]
  exact (hK _ hu ω).1

variable [Nontrivial (EuclideanSpace ℝ (Fin d))] (P : P1ScoreFamily q N d) {K : ℕ → ℕ}
  {x : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)} (hx : ∀ n, Function.Injective (x n))
  {Θ : Set (Fin q → ℝ)} {Dset : Set (EuclideanSpace ℝ (Fin d))}
  {O : Opq (fun n => EuclideanSpace ℝ (Fin (K n))) q N} {trE2 kl₁ kl₂ : ℕ → (Fin q → ℝ) → ℝ}

local notation "𝓜" => P1ScoreFamily.model P K x hx Θ Dset O trE2 kl₁ kl₂

/-- **The one-step estimator of the Part 1 model is measurable** if the pilot and the entries of `Î` are. -/
theorem P1ScoreFamily.measurable_oneStepEst_model {ηs : N}
    {Ihat : ∀ n, EuclideanSpace ℝ (Fin (K n)) → Matrix (Fin q) (Fin q) ℝ}
    {T : ∀ n, EuclideanSpace ℝ (Fin (K n)) → Fin q → ℝ} (hT : ∀ n, Measurable (T n))
    (hI : ∀ n i j, Measurable fun ω => Ihat n ω i j) (n : ℕ) :
    Measurable (oneStepEst (𝓜).E.sc Ihat T ηs n) :=
  measurable_oneStepEst_of_cov (CovData.isCovExper_toExper _)
    (fun n => P.continuous_Sig K x (P.Δn K x hx) n ηs) hT hI n

/-- **Non-vacuity of the subsequence quantifier** on the Part 1 model: under `ass:info`, for every `η` with
`Γₙ(η) - Γₙ(η₀) → 0` (e.g. every `η ∈ H₂`, `thm:genlan`(c1)) there are a strictly monotone `φ` and `Γ ≻ 0` with
`Γ_{φ k}(η) → Γ`. -/
theorem P1ScoreFamily.exists_subseq_model (hKt : Tendsto K atTop atTop) (hγd : ∀ a, 2 * P.γ a ≤ d)
    (hinfo : InfoAss (𝓜)) {η : N}
    (hd : ∀ i j, Tendsto (fun n => (𝓜).E.Γ n η i j - (𝓜).E.Γ n (𝓜).E.η₀ i j) atTop (𝓝 0)) :
    ∃ (φ : ℕ → ℕ) (Γl : Matrix (Fin q) (Fin q) ℝ), StrictMono φ ∧
      Tendsto (fun k => (𝓜).E.Γ (φ k) η) atTop (𝓝 Γl) ∧ Γl.PosDef := by
  have hJ : ∀ a, Tendsto (fun n => (𝓜).Jm n a) atTop atTop := P.Jm_tendsto hKt hγd
  have hΓ : GammaLink (𝓜) := fun n => P.info_scale K x hx (P.Δn K x hx) n P.η0
  have hΔ : ∀ n a, (𝓜).Δ n a = 1 / √((𝓜).I n a a) := fun _ _ => rfl
  have hpsd : ∀ n, ((𝓜).I n).PosSemidef := fun n => CovData.info_posSemidef _ n _
  have hnorm := info_norming (𝓜) hΓ hΔ hpsd hJ hinfo
  exact exists_subseq_posDef_of_eigBdd_near (fun n => (CovData.info_posSemidef _ n _).isHermitian)
    hnorm.1 hd

end Model

section Paper

open WithLp

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ}
variable [Nontrivial (EuclideanSpace ℝ (Fin d))] (P : P1ScoreLocal' q N d) {R : ℝ} (hR : 0 < R) {K : ℕ → ℕ}
  {x : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)} (hx : ∀ n, Function.Injective (x n))
  {Dset : Set (EuclideanSpace ℝ (Fin d))} {trE2 kl₁ kl₂ : ℕ → (Fin q → ℝ) → ℝ} (Θ : Set (Fin q → ℝ))

local notation "𝓜" => P1ScoreFamily.model (P.toLocal.extend R hR) K x hx Θ Dset
  (P1ScoreFamily.fieldO (P.toLocal.extend R hR) K x hx Dset) trE2 kl₁ kl₂

attribute [local instance] model_isProbabilityMeasure

/-- **`thm:genlan` (Theorem 2(b)) on the Part 1 model, with the one-step attainment unconditional.** As
`genlan_paper_LAM`, with the estimator measurability made explicit (`hTm`: the pilot `T̃ₙ` is measurable, `hIm`: the
entries of `Îₙ` are measurable — implicit in "estimator"); then
1. the conclusions of `genlan_paper_F` (LAN, score moments/CLT, `LamAt`, (c1)–(c3) on `H₂`, field statements);
2. `LamMinimaxAt (𝓜).E η` for every `η ∈ H₂`;
3. **non-vacuity**: for every `η ∈ H₂` there are `φ` strictly monotone and `Γ ≻ 0` with `Γ_{φ k}(η) → Γ`;
4. for every `η ∈ H₂`: the one-step estimator is measurable (so `P_{ϑ₀,η}`-a.e. measurable), expands under
   `P_{ϑ₀,η}`, and **attains the bound** along every subsequence with `Γ_{φ k}(η) → Γ ≻ 0` (the body of `AttainsAt`,
   with both its premises — probability laws and a.e.-measurability — discharged). -/
theorem genlan_paper_LAM' (hD : Bornology.IsBounded Dset) (hxD : ∀ n j, x n j ∈ Dset) (hK : ∀ n, 1 ≤ K n)
    (hKt : Tendsto K atTop atTop) (hγd : ∀ a, 2 * P.γ a ≤ d) {H₂ Hc : Set N}
    (hHc : IsCompact Hc ∧ Convex ℝ Hc ∧ H₂ ⊆ Hc ∧ Hc ⊆ P.H') (hHcR : Hc ⊆ Metric.ball P.η0 R) (hη₀ : P.η0 ∈ H₂)
    (hinfo : InfoAss (𝓜)) {ηs : N} (hηs : ηs ∈ H₂) (hD2c : ∀ a ω, ContinuousOn (fun θ => P.D2ℓ a θ ηs ω) P.U)
    {T : ∀ n, EuclideanSpace ℝ (Fin (K n)) → Fin q → ℝ} (hTm : ∀ n, Measurable (T n))
    (hT : BddP (Pb (𝓜).E (𝓜).E.η₀) (fun n ω => ‖T n ω‖))
    {Ihat : ∀ n, EuclideanSpace ℝ (Fin (K n)) → Matrix (Fin q) (Fin q) ℝ}
    (hIm : ∀ n i j, Measurable fun ω => Ihat n ω i j)
    (hadm : ∀ i j, ConvP (Pb (𝓜).E (𝓜).E.η₀) (fun n ω => Ihat n ω i j - (𝓜).E.I n (T n ω) ηs i j)) :
    ((LANAt (𝓜).E (𝓜).E.η₀ ∧ ScoreMoments (𝓜).E ∧ ScoreCLT (𝓜).E ∧ LamAt (𝓜).E (𝓜).E.η₀) ∧
      (∀ η ∈ H₂, (∀ i j, Tendsto (fun n => (𝓜).E.Γ n η i j - (𝓜).E.Γ n (𝓜).E.η₀ i j) atTop (𝓝 0)) ∧
        ConvP (Pb (𝓜).E (𝓜).E.η₀) (fun n ω => ‖(𝓜).E.Z n η ω - (𝓜).E.Z n (𝓜).E.η₀ ω‖) ∧
        MutContig (Pb (𝓜).E (𝓜).E.η₀) (Pb (𝓜).E η)) ∧
      ((𝓜).Dense → (𝓜).O.indep ∧ (𝓜).O.expConv H₂)) ∧
    (∀ η ∈ H₂, LamMinimaxAt (𝓜).E η) ∧
    (∀ η ∈ H₂, ∃ (φ : ℕ → ℕ) (Γ : Matrix (Fin q) (Fin q) ℝ), StrictMono φ ∧
      Tendsto (fun k => (𝓜).E.Γ (φ k) η) atTop (𝓝 Γ) ∧ Γ.PosDef) ∧
    (∀ η ∈ H₂, (∀ n, Measurable (oneStepEst (𝓜).E.sc Ihat T ηs n)) ∧
      ExpandsUnder (𝓜).E (oneStepEst (𝓜).E.sc Ihat T ηs) η η ∧
      ∀ (φ : ℕ → ℕ) (Γ : Matrix (Fin q) (Fin q) ℝ), StrictMono φ →
        Tendsto (fun k => (𝓜).E.Γ (φ k) η) atTop (𝓝 Γ) → Γ.PosDef →
        AsymptoticStats.AttainsBound (Ω := fun k => EuclideanSpace ℝ (Fin (K (φ k))))
          (fun h k => (𝓜).E.P (φ k) h.ofLp η)
          (fun k ω => WithLp.toLp 2 (oneStepEst (𝓜).E.sc Ihat T ηs (φ k) ω)) Γ) := by
  obtain ⟨h1, h2, h3⟩ := genlan_paper_LAM P hR hx Θ (trE2 := trE2) (kl₁ := kl₁) (kl₂ := kl₂) hD hxD hK hKt hγd
    hHc hHcR hη₀ hinfo hηs hD2c hT hadm
  have hmeas : ∀ n, Measurable (oneStepEst (𝓜).E.sc Ihat T ηs n) :=
    (P.toLocal.extend R hR).measurable_oneStepEst_model hx hTm hIm
  refine ⟨h1, h2, fun η hη => ?_, fun η hη => ⟨hmeas, (h3 η hη).1, fun φ Γ hφ hΓ hpd => ?_⟩⟩
  · exact (P.toLocal.extend R hR).exists_subseq_model hx hKt hγd hinfo ((h1.2.1 η hη).1)
  · exact (h3 η hη).2 (fun n u => model_isProbabilityMeasure P hR hx Θ n u η)
      (fun n => (hmeas n).aemeasurable) φ Γ hφ hΓ hpd

end Paper

end MLEJets.Bridge
