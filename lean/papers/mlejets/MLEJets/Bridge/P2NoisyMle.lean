import MLEJets.Bridge.P1MleDerived
import MLEJets.Bridge.P2NoisyEig

/-!
# Maximum likelihood from the `L²` hypotheses, without a skeleton model

`genmle_b_of_norming_L2` (and every Part 1 maximum-likelihood statement built on it) reaches the `L²` inputs through
the skeleton `Model`: `AllHyp` comes from `VerifyLemma`, and `LkKLMat`, `LkTailHS`, `SigC1Hyp` are quantified over
`AllHyp`. The noisy model of Part 2 has no skeleton `Model`. This file states the maximum-likelihood expansion
directly for covariance data `C` with an `L²` representation `R` (any index space `X`, in particular the noisy one
`(ℝ^d × Fin 2) ⊕ ℕ`):

* **`mle_conv_of_l2`** (general): `ûₙ = Γₙ⁻¹Zₙ + o_P(1)` under `P₀` for every maximiser selection over `Uₙ × H₁`,
  from
  - the hypotheses of `lkSupMatWithin_l2` (d3) and of `lkTailHS_l2` (Step 2 of the rate), stated for `R`;
  - the Kullback–Leibler lower bound `𝒦ₙ(u,η) ≥ c‖u‖² - C` on `Uₙ × H` (the matrix form of `ass:ident`);
  - `EigBdd Γₙ(η₀)` and contiguity of `P_{ϑ₀,η₁}` for one `η₁ ∈ H₁`.
  The route is that of `genmle_b_of_norming_L2`: `lkSupMatWithin_l2` and `unifQuadApproxOn_of_lkSupMatCondWithin_comp`
  for (d3); `lkTailHS_l2`, `farChaos_of_tailHSBody`, `logLik_eq_chaos_sub_kl` and `bddP_of_maxSel_far` for the rate;
  `d1_of_unifQuadApproxOn` for the expansion.
* `L2Rep.hN1on_singleton`, `hNmixOn_singleton`, `hW_zero` (general): with `H = {η₀}` the nuisance conditions hold
  with `w = 0`, `Lη = 0`.
* `noisyRepM`: the noisy representation with the noise atoms at radius `K_n^{1/d}` (with radius `0`, as in
  `noisyRep`, (F5) is false: all `K_n` noise atoms lie in `{ρ ≤ 1}`); `noisyRepM_localM`, `noisyRepM_specOn`,
  `noisyRepM_bddOn`, `noisyRepM_hE`, `noisyRepM_regEnv`, `noisyRepM_regDer`, `noisyRepM_hC1on` on
  `noisyU × {η₀}`; `noisyU_convex`; `covData_rebase_info`.
* **`noisy_mle_fixed`**, **`noisy_mle_fixed_paper`** (at `η₀`), **`noisy_mle_fixed_eta_paper`** (at every
  `η ∈ H'`, data from `P_{ϑ₀,η}` via `rebase`): `thm:part2`(b), maximum likelihood with the nuisance fixed. Named:
  (F5) of `noisyRepM`, the parameter-set inclusions, and `ass:identeps` (the KL bound, an assumption of the paper).

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Matrix ProbabilityTheory Set GaussianLean GaussianLean.Skeleton.LK
open MLEJets.DeriveSup MLEJets.HSAnalysis
open scoped ENNReal

set_option linter.unusedSectionVars false

section Generic

variable {m : ℕ → ℕ} {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N]
  [MeasurableSpace N] [BorelSpace N] {X : Type*} [MeasurableSpace X]

/-- **The rate of maximisers from the KL lower bound and the far-region chaos bound** (as
`bddP_maxSel_of_cov_far_at`, with the two named conditions given for the sets at hand instead of under `AllHyp`). -/
theorem bddP_maxSel_of_kl_far {Xp : Exper (fun n => EuclideanSpace ℝ (Fin (m n))) q N} {C : CovData m q N}
    (hX : IsCovExper Xp C) {U : ℕ → Set (Fin q → ℝ)} {H H₁ : Set N} (hH₁ : H₁ ⊆ H)
    (h0 : ∀ᶠ n in atTop, (0 : Fin q → ℝ) ∈ U n)
    (hkl : ∃ c C₀ : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u ∈ U n, ∀ η ∈ H, c * ‖u‖ ^ 2 - C₀ ≤ C.klM n u η)
    (hfar : ∀ c : ℝ, 0 < c → ∀ ε : ℝ≥0∞, 0 < ε →
      ∃ T : ℝ, ∀ᶠ n in atTop, multivariateGaussian 0 (C.Sig n 0 C.η₀) {y | ∃ u ∈ U n, T < ‖u‖ ∧ ∃ η ∈ H₁,
        c * ‖u‖ ^ 2 ≤ |(1 / 2) * (quadForm ((C.wh n C.η₀)ᵀ * C.chaosMat n u η * C.wh n C.η₀) y -
          (C.chaosMat n u η).trace)|} ≤ ε)
    {η₁ : N} (hη₁ : η₁ ∈ H₁) (hcontig : Contig (Pb Xp η₁) (Pb Xp Xp.η₀))
    {S : ∀ n, EuclideanSpace ℝ (Fin (m n)) → (Fin q → ℝ) × N} (hS : MaxSel Xp.L (Pb Xp Xp.η₀) U H₁ S) :
    AsymptoticStats.BddP (Pb Xp Xp.η₀) (fun n ω => ‖(S n ω).1‖) := by
  have hfeasL : BddBelowP (Pb Xp Xp.η₀) (fun n ω => Xp.L n 0 η₁ ω) :=
    bddBelowP_of_contig hcontig (pb_logLik_lt_le hX η₁)
  have hPb : ∀ n, Pb Xp Xp.η₀ n = multivariateGaussian 0 (C.Sig n 0 C.η₀) := fun n => by
    simp only [Pb, hX.P_eq, hX.η₀_eq]
  refine bddP_of_maxSel_far h0 hη₁ hfeasL ?_ hS
  intro M ε hε
  obtain ⟨c, C₀, hc, hkl'⟩ := hkl
  obtain ⟨T, hT⟩ := hfar (c / 2) (half_pos hc) ε hε
  refine ⟨max T (Real.sqrt (2 * (M + C₀) / c)), ?_⟩
  filter_upwards [hT, hkl'] with n hn hkn
  rw [hPb]
  refine le_trans (measure_mono fun y hy => ?_) hn
  obtain ⟨u, hu, hTu, η, hη, hMu⟩ := hy
  refine ⟨u, hu, (le_max_left _ _).trans_lt hTu, η, hη, ?_⟩
  have hsq := (le_max_right _ _).trans_lt hTu
  have hu0 : 0 < ‖u‖ := (Real.sqrt_nonneg _).trans_lt hsq
  have hsq' : 2 * (M + C₀) / c < ‖u‖ ^ 2 := (Real.sqrt_lt' hu0).1 hsq
  have hsq'' : 2 * (M + C₀) < c * ‖u‖ ^ 2 := by
    rw [div_lt_iff₀ hc] at hsq'; linarith
  have hL := C.logLik_eq_chaos_sub_kl n u η y
  rw [hX.L_eq] at hMu
  have hk := hkn u hu η (hH₁ hη)
  refine le_trans ?_ (le_abs_self _)
  nlinarith

/-- **Maximum likelihood from the `L²` hypotheses, no skeleton model** (see the module docstring). The hypotheses
are those of `lkSupMatWithin_l2` and `lkTailHS_l2` for `R` on `𝒰ₙ × H` (with `Uₙ` the parameter sets, balls and
the cube hull of `Uₙ` inside `𝒰ₙ`), the KL lower bound on `Uₙ × H`, `EigBdd Γₙ(η₀)` and contiguity at one point of
`H₁`. -/
theorem mle_conv_of_l2 {Xp : Exper (fun n => EuclideanSpace ℝ (Fin (m n))) q N} {C : CovData m q N}
    (hX : IsCovExper Xp C) {R : L2Rep q N m X} {V : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ}
    (hW : R.WhitensCov C.Sig V) (hη : R.η₀ = C.η₀) (hdv : C.IsDeriv) (h2 : R.HF2 {R.η₀})
    {U 𝒰 : ℕ → Set (Fin q → ℝ)} {H H₁ : Set N} (h𝒰c : ∀ n, Convex ℝ (𝒰 n))
    (hball : ∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : Fin q → ℝ) T ⊆ 𝒰 n)
    (hUball : ∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : Fin q → ℝ) T ⊆ U n)
    (hhull : ∀ᶠ n in atTop, cubeHull (U n) ⊆ 𝒰 n) (hconv : Convex ℝ H) (hcpt : IsCompact H) (hη₀ : C.η₀ ∈ H)
    (hsub : H₁ ⊆ H) {c₁ C₁ : ℝ} (hc₁ : 0 < c₁) (hspec : R.SpecOn 𝒰 H c₁ C₁)
    (h4 : R.HF4) {C₀ : ℝ} {d' : ℕ} {w : ℝ → ℝ} (h5 : R.HF5 C₀ d') (hw : R.HW w) (hreg : R.RegEnv w)
    (hbdd : R.BddOn 𝒰 H) (hN1 : R.HN1on w 𝒰 H) (hE : R.HE 𝒰 H) (hC1 : R.HC1on 𝒰 H)
    {Lη : ℕ → (Fin q → ℝ) → N → X → N →L[ℝ] ℝ} (hmix : R.HNmixOn w 𝒰 H Lη) (hder : R.RegDer 𝒰 H Lη)
    (hkl : ∃ c C₀ : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u ∈ U n, ∀ η ∈ H, c * ‖u‖ ^ 2 - C₀ ≤ C.klM n u η)
    (hEig : EigBdd (fun n => Xp.Γ n Xp.η₀))
    {η₁ : N} (hη₁ : η₁ ∈ H₁) (hcontig : Contig (Pb Xp η₁) (Pb Xp Xp.η₀))
    {S : ∀ n, EuclideanSpace ℝ (Fin (m n)) → (Fin q → ℝ) × N} (hS : MaxSel Xp.L (Pb Xp Xp.η₀) U H₁ S) :
    ConvP (Pb Xp Xp.η₀) (fun n ω => ‖(S n ω).1 - (Xp.Γ n Xp.η₀)⁻¹ *ᵥ Xp.Z n Xp.η₀ ω‖) := by
  -- (d3)
  obtain ⟨r, L, H₁', Hc, s, M', c', hH, hc⟩ := lkSupMatWithin_l2 hW hη hdv h2 h𝒰c hball hconv hcpt hη₀ hsub hc₁
    hspec h4 h5 hw hreg hbdd hN1 hE hC1 hmix hder
  have hd3 := unifQuadApproxOn_of_lkSupMatCondWithin_comp hX _ (by simp) hH hc
  -- the rate
  have htail := lkTailHS_l2 hW hη h𝒰c hball hhull hcpt hconv hη₀ hsub hc₁ hspec h4 h5 hw hreg hbdd hN1 hE hC1
  have h0 : ∀ᶠ n in atTop, (0 : Fin q → ℝ) ∈ U n :=
    (hUball 0).mono fun n hn => hn (Metric.mem_closedBall_self le_rfl)
  have hrate := bddP_maxSel_of_kl_far hX hsub h0 hkl (fun c hc ε hε => farChaos_of_tailHSBody htail hc hε)
    hη₁ hcontig hS
  -- the score and the expansion
  have hZ : AsymptoticStats.BddP (Pb Xp Xp.η₀) (fun n ω => ‖Xp.Z n Xp.η₀ ω‖) := by
    obtain ⟨c, K, _, hev⟩ := hEig
    exact bddP_score_of_cov hX (hev.mono fun n hn x => (hn x).2)
  have hsymm : ∀ᶠ n in atTop, (Xp.Γ n Xp.η₀).IsSymm := Eventually.of_forall fun n => by
    rw [show Xp.Γ n Xp.η₀ = _ from hX.isGaussianExper.Γ_eq n]
    exact AsymptoticStats.gInfo_transpose _ n
  have hS' : MaxSel (fun n u η ω => Xp.L n u η ω + (fun _ _ _ => (0 : ℝ)) n u η) (Pb Xp Xp.η₀) U H₁ S := by
    simpa using hS
  exact d1_of_unifQuadApproxOn subset_rfl hUball (dAdm_zero _ _) hS' hd3 hZ hrate hEig hsymm

end Generic

/-! ### Nuisance fixed: the `η`-conditions on `{η₀}` are trivial -/

section Singleton

variable {m : ℕ → ℕ} {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {X : Type*} [MeasurableSpace X]
  (R : L2Rep q N m X) (𝒰 : ℕ → Set (Fin q → ℝ)) (η : N)

lemma L2Rep.hN1on_singleton : R.HN1on (fun _ => 0) 𝒰 {η} :=
  ⟨0, Eventually.of_forall fun _ _ _ _ => ⟨fun _ => 0, fun e he => by
    rw [mem_singleton_iff.1 he]; exact ⟨hasFDerivWithinAt_singleton _ _, by simp⟩⟩⟩

lemma L2Rep.hNmixOn_singleton : R.HNmixOn (fun _ => 0) 𝒰 {η} (fun _ _ _ _ => 0) :=
  Eventually.of_forall fun _ u _ e he _ => by
    rw [mem_singleton_iff.1 he]
    exact ⟨hasFDerivWithinAt_singleton _ _, 0, hasFDerivWithinAt_const _ _ _, fun a => by simp⟩

lemma L2Rep.hW_zero : R.HW (fun _ => 0) :=
  ⟨fun _ => ⟨le_rfl, zero_le_one⟩, tendsto_const_nhds, fun _ => 0, tendsto_const_nhds,
    Eventually.of_forall fun _ _ _ => ⟨by simp, by simp⟩⟩

end Singleton

/-! ### The noisy model of a family -/

open GaussianLean.Skeleton Metric MLEJets.NlMass Module GaussianLean.R1 GaussianLean.Taper MLEJets.Part1Lower

set_option autoImplicit false

noncomputable section

namespace P1ScoreFamily

variable {q r d : ℕ} (P : P1ScoreFamily q (P2Vec r) d) (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
  (Δ : ℕ → Fin (q + 1) → ℝ) (hΔ : ∀ n a, 0 < Δ n a) (σ0sq : ℝ) (hσ : 0 < σ0sq)

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The radius of the noisy representation with the noise atoms placed at `K_n^{1/d}` (instead of `0`): with radius
`0`, every one of the `K_n` noise atoms lies in `{ρ ≤ 1}`, and (F5) fails (`∫_{ρ≤1}chrW dν ≥ K_n - CN_n^d`). -/
def noisyρM (n : ℕ) : (E × Fin 2) ⊕ ℕ → ℝ := Sum.elim (fun p => ‖p.1‖) fun _ => ((K n : ℕ) : ℝ) ^ (1 / (d : ℝ))

/-- **The noisy `L²` representation with the noise atoms at radius `K_n^{1/d}`** (same space, basis, symbols,
derivatives and envelopes as `noisyRep`). -/
def noisyRepM : L2Rep (q + 1) (P2Vec r) K ((E × Fin 2) ⊕ ℕ) :=
  { P.noisyRep K x Δ hΔ σ0sq hσ with ρ := noisyρM (d := d) K }

/-- `LocalM` passes to `noisyRepM` (the radius only grows). -/
lemma noisyRepM_localM (h : (P.noisyRep K x Δ hΔ σ0sq hσ).LocalM) : (P.noisyRepM K x Δ hΔ σ0sq hσ).LocalM := by
  obtain ⟨h2, ⟨h41, h42, h43, h44⟩, hE⟩ := h
  refine ⟨h2, ⟨h41, h42, h43, fun a A ε hε => (h44 a A ε hε).mono fun n hn z hz => hn z ?_⟩, hE⟩
  cases z with
  | inl p => exact hz
  | inr j =>
    show (0 : ℝ) ≤ A
    exact (Real.rpow_nonneg (Nat.cast_nonneg _) _).trans hz

lemma noisyRepM_whitens :
    (P.noisyRepM K x Δ hΔ σ0sq hσ).WhitensCov (P.noisyCov K x Δ hΔ σ0sq hσ).covData.Sig
      (P.noisyBase K x Δ hΔ σ0sq hσ).W :=
  P2CovData.l2Rep_whitens _ (P.noisyBase K x Δ hΔ σ0sq hσ) (P.noisyDr Δ σ0sq) (P.noisyD2r Δ σ0sq)
    (fun n a z => P.nCs * (Δ n a * P.noisyEnv σ0sq n a z))

lemma noisyRepM_r_meas (n : ℕ) (u : Fin (q + 1) → ℝ) (η : P2Vec r) :
    Measurable ((P.noisyRepM K x Δ hΔ σ0sq hσ).r n u η) := by
  refine measurable_fun_sum ?_ measurable_const
  exact ((((Real.measurable_exp.comp (P.meas _ _)).div (Real.measurable_exp.comp (P.meas _ _))).sub_const
    1).comp measurable_fst)

/-- **The range of the noisy symbol on `noisyU × {η₀}`**: `1 + R_{u,η₀} ∈ [c,C]`, `c = min(e^{-K_r},e^{-1})`,
`C = max(e^{K_r},e)` (`ratio_bd` for the field part, `|Δₙₑuₑ| ≤ σ₀²` for the noise part). -/
lemma noisyRepM_range (n : ℕ) {u : Fin (q + 1) → ℝ} (hu : u ∈ P.noisyU Δ σ0sq n) (z : (E × Fin 2) ⊕ ℕ) :
    min (Real.exp (-P.Kr)) (Real.exp (-1)) ≤ 1 + (P.noisyRepM K x Δ hΔ σ0sq hσ).r n u P.η0 z ∧
      1 + (P.noisyRepM K x Δ hΔ σ0sq hσ).r n u P.η0 z ≤ max (Real.exp P.Kr) (Real.exp 1) := by
  cases z with
  | inl p =>
    have h := P.ratio_bd hu.1 P.η0_mem p.1
    show _ ≤ 1 + (Real.exp _ / Real.exp _ - 1) ∧ 1 + (Real.exp _ / Real.exp _ - 1) ≤ _
    rw [add_sub_cancel]
    exact ⟨(min_le_left _ _).trans h.1, h.2.trans (le_max_left _ _)⟩
  | inr j =>
    show _ ≤ 1 + (σ0sq * Real.exp (Δ n (Fin.last q) * u (Fin.last q) / σ0sq) / σ0sq - 1) ∧
      1 + (σ0sq * Real.exp (Δ n (Fin.last q) * u (Fin.last q) / σ0sq) / σ0sq - 1) ≤ _
    have e : σ0sq * Real.exp (Δ n (Fin.last q) * u (Fin.last q) / σ0sq) / σ0sq =
        Real.exp (Δ n (Fin.last q) * u (Fin.last q) / σ0sq) := by field_simp
    rw [add_sub_cancel, e]
    have h2 := abs_le.1 hu.2
    have hl : -1 ≤ Δ n (Fin.last q) * u (Fin.last q) / σ0sq := by rw [le_div_iff₀ hσ]; linarith
    have hr : Δ n (Fin.last q) * u (Fin.last q) / σ0sq ≤ 1 := by rw [div_le_iff₀ hσ]; linarith
    exact ⟨(min_le_right _ _).trans (Real.exp_le_exp.2 hl), (Real.exp_le_exp.2 hr).trans (le_max_right _ _)⟩

lemma noisyRepM_specOn :
    (P.noisyRepM K x Δ hΔ σ0sq hσ).SpecOn (P.noisyU Δ σ0sq) {P.η0}
      (min (Real.exp (-P.Kr)) (Real.exp (-1))) (max (Real.exp P.Kr) (Real.exp 1)) :=
  ((P.noisyRepM K x Δ hΔ σ0sq hσ).specOn_of_range
    ((min_le_right _ _).trans ((Real.exp_le_exp.2 (by norm_num)).trans (le_max_right _ _)))
    (fun n u η => (P.noisyRepM_r_meas K x Δ hΔ σ0sq hσ n u η).aestronglyMeasurable)
    (Eventually.of_forall fun n u hu η hη z => by
      rw [mem_singleton_iff.1 hη]; exact P.noisyRepM_range K x Δ hΔ σ0sq hσ n hu z)).1

lemma noisyRepM_bddOn : (P.noisyRepM K x Δ hΔ σ0sq hσ).BddOn (P.noisyU Δ σ0sq) {P.η0} :=
  Eventually.of_forall fun n u hu η hη => by
    rw [mem_singleton_iff.1 hη]
    refine ⟨max (Real.exp P.Kr) (Real.exp 1) + 1,
      (P.noisyRepM_r_meas K x Δ hΔ σ0sq hσ n u P.η0).aestronglyMeasurable, ae_of_all _ fun z => ?_⟩
    obtain ⟨h1, h2⟩ := P.noisyRepM_range K x Δ hΔ σ0sq hσ n hu z
    have h0 : 0 ≤ min (Real.exp (-P.Kr)) (Real.exp (-1)) := le_min (Real.exp_pos _).le (Real.exp_pos _).le
    rw [abs_le]; constructor <;> linarith

lemma noisyRepM_hE : (P.noisyRepM K x Δ hΔ σ0sq hσ).HE (P.noisyU Δ σ0sq) {P.η0} :=
  (P.noisyRepM K x Δ hΔ σ0sq hσ).hE_of_bounds (Δ := Δ) (mₑ := P.noisyEnv σ0sq) (Cb := P.nCb) (Cs := P.nCs)
    le_rfl (fun _ _ _ => rfl) (fun n a z => mul_nonneg (hΔ n a).le (P.noisyEnv_nonneg hσ n a z))
    (Eventually.of_forall fun n u hu η hη z => by
      rw [mem_singleton_iff.1 hη]
      exact ⟨P.noisy_r_hasFDerivAt K x Δ hΔ σ0sq hσ n u z,
        fun a => P.noisy_Dr_hasFDerivAt K x Δ hΔ σ0sq hσ n u z a,
        fun a => P.noisy_bd1 K x Δ hΔ σ0sq hσ n hu z a, fun a b => P.noisy_bd2 K x Δ hΔ σ0sq hσ n hu z a b⟩)

lemma noisyRepM_regEnv : (P.noisyRepM K x Δ hΔ σ0sq hσ).RegEnv (fun _ => 0) := by
  refine ⟨fun n => measurable_fun_sum measurable_fst.norm measurable_const, fun n => aestronglyMeasurable_const,
    fun n a => (((P.measurable_noisyEnv σ0sq n a).const_mul _).const_mul _).aestronglyMeasurable,
    Eventually.of_forall fun n a => ⟨P.nCs * (Δ n a * max 1 σ0sq⁻¹), fun z => ?_⟩⟩
  have hCs : 0 ≤ P.nCs := zero_le_one.trans (le_max_right _ _)
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (P.noisyEnv_le σ0sq n a z) (hΔ n a).le) hCs

/-- A continuous linear functional on `ℝ^k` is the sum of its values on the basis times the coordinates. -/
lemma clm_eq_sum_single {k : ℕ} (L : (Fin k → ℝ) →L[ℝ] ℝ) :
    L = ∑ a, L (Pi.single a 1) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k => ℝ) a :=
  GaussianLean.clm_ext_single fun a => by simp [Pi.single_apply]

lemma noisyRepM_Dr_meas (n : ℕ) (u : Fin (q + 1) → ℝ) (η : P2Vec r) :
    AEStronglyMeasurable ((P.noisyRepM K x Δ hΔ σ0sq hσ).Dr n u η)
      ((P.noisyRepM K x Δ hΔ σ0sq hσ).ν n) := by
  have e : (P.noisyRepM K x Δ hΔ σ0sq hσ).Dr n u η = fun z =>
      ∑ a, P.noisyDr Δ σ0sq n u η z (Pi.single a 1) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (q + 1) => ℝ) a :=
    funext fun z => clm_eq_sum_single _
  rw [e]
  exact (Finset.measurable_sum _ fun a _ =>
    (P.measurable_noisyDr Δ σ0sq n a u η).smul_const _).aestronglyMeasurable

lemma noisyRepM_regDer :
    (P.noisyRepM K x Δ hΔ σ0sq hσ).RegDer (P.noisyU Δ σ0sq) {P.η0} (fun _ _ _ _ => 0) :=
  Eventually.of_forall fun n u _ η _ => ⟨P.noisyRepM_Dr_meas K x Δ hΔ σ0sq hσ n u η, aestronglyMeasurable_const⟩

/-- **Joint `C¹` of the noisy symbol on `noisyU × {η₀}`**: the derivative field `(∂_uR_{u,η₀}) ∘ fst`. -/
lemma noisyRepM_hC1on : (P.noisyRepM K x Δ hΔ σ0sq hσ).HC1on (P.noisyU Δ σ0sq) {P.η0} := by
  refine Eventually.of_forall fun n => ?_
  set R := P.noisyRepM K x Δ hΔ σ0sq hσ
  set F := ContinuousLinearMap.fst ℝ (Fin (q + 1) → ℝ) (P2Vec r)
  have hCb : 0 ≤ P.nCb := (Real.exp_pos 1).le.trans P.exp1_le_nCb
  refine ⟨fun w z => (R.Dr n w.1 P.η0 z).comp F,
    (q + 1) * (P.nCb * ((∑ a, Δ n a) * max 1 σ0sq⁻¹)), fun z w hw => ?_, fun z => ?_, fun w hw => ?_,
    fun z w hw => ?_⟩
  · have h := (P.noisy_r_hasFDerivAt K x Δ hΔ σ0sq hσ n w.1 z).comp w (hasFDerivAt_fst (p := w))
    refine h.hasFDerivWithinAt.congr (fun v hv => ?_) ?_
    · show R.r n v.1 v.2 z = R.r n v.1 P.η0 z; rw [mem_singleton_iff.1 hv.2]
    · show R.r n w.1 w.2 z = R.r n w.1 P.η0 z; rw [mem_singleton_iff.1 hw.2]
  · have hc : Continuous fun u => R.Dr n u P.η0 z := by
      have e : (fun u => R.Dr n u P.η0 z) = fun u => ∑ a, R.Dr n u P.η0 z (Pi.single a 1) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (q + 1) => ℝ) a :=
        funext fun u => clm_eq_sum_single _
      rw [e]
      exact continuous_finsetSum _ fun a _ => (continuous_iff_continuousAt.2 fun u =>
        (P.noisy_Dr_hasFDerivAt K x Δ hΔ σ0sq hσ n u z a).continuousAt).smul continuous_const
    exact ((ContinuousLinearMap.compL ℝ ((Fin (q + 1) → ℝ) × P2Vec r) (Fin (q + 1) → ℝ) ℝ).flip
      F).continuous.comp_continuousOn (hc.comp continuous_fst).continuousOn
  · exact ((ContinuousLinearMap.compL ℝ ((Fin (q + 1) → ℝ) × P2Vec r) (Fin (q + 1) → ℝ) ℝ).flip
      F).continuous.comp_aestronglyMeasurable (P.noisyRepM_Dr_meas K x Δ hΔ σ0sq hσ n w.1 P.η0)
  · refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    have hF : ‖F‖ ≤ 1 := ContinuousLinearMap.norm_fst_le _ _ _
    have hsum : ∀ a, Δ n a ≤ ∑ b, Δ n b := fun a =>
      Finset.single_le_sum (f := fun b => Δ n b) (fun b _ => (hΔ n b).le) (Finset.mem_univ a)
    have hD : ‖R.Dr n w.1 P.η0 z‖ ≤ (q + 1 : ℕ) * (P.nCb * ((∑ a, Δ n a) * max 1 σ0sq⁻¹)) :=
      norm_clm_le_of_single fun a => (P.noisy_bd1 K x Δ hΔ σ0sq hσ n hw.1 z a).trans
        (mul_le_mul_of_nonneg_left (mul_le_mul (hsum a) (P.noisyEnv_le σ0sq n a z)
          (P.noisyEnv_nonneg hσ n a z) (Finset.sum_nonneg fun b _ => (hΔ n b).le)) hCb)
    have h0 : 0 ≤ (q + 1 : ℕ) * (P.nCb * ((∑ a, Δ n a) * max 1 σ0sq⁻¹)) := by
      have := Finset.sum_nonneg fun b (_ : b ∈ Finset.univ) => (hΔ n b).le
      positivity
    calc ‖R.Dr n w.1 P.η0 z‖ * ‖F‖ ≤ ((q + 1 : ℕ) : ℝ) * (P.nCb * ((∑ a, Δ n a) * max 1 σ0sq⁻¹)) * 1 :=
          mul_le_mul hD hF (norm_nonneg _) h0
      _ = _ := by push_cast; ring

include hσ in
lemma noisyU_convex (n : ℕ) : Convex ℝ (P.noisyU Δ σ0sq n) := by
  intro u hu v hv a b ha hb hab
  refine ⟨?_, ?_⟩
  · have h := P.locSet_convex (jetΔ Δ) P.U_convex n hu.1 hv.1 ha hb hab
    have e : jetRest q (a • u + b • v) = a • jetRest q u + b • jetRest q v := by
      rw [map_add, map_smul, map_smul]
    show p3Loc P.θ0 (jetΔ Δ n) (jetRest q (a • u + b • v)) ∈ P.U
    rw [e]; exact h
  · show |Δ n (Fin.last q) * (a • u + b • v) (Fin.last q)| ≤ σ0sq
    have e : Δ n (Fin.last q) * (a • u + b • v) (Fin.last q) =
        a * (Δ n (Fin.last q) * u (Fin.last q)) + b * (Δ n (Fin.last q) * v (Fin.last q)) := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [e]
    calc _ ≤ |a * (Δ n (Fin.last q) * u (Fin.last q))| + |b * (Δ n (Fin.last q) * v (Fin.last q))| :=
          abs_add_le _ _
      _ = a * |Δ n (Fin.last q) * u (Fin.last q)| + b * |Δ n (Fin.last q) * v (Fin.last q)| := by
          rw [abs_mul a, abs_mul b, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * σ0sq + b * σ0sq := add_le_add (mul_le_mul_of_nonneg_left hu.2 ha) (mul_le_mul_of_nonneg_left hv.2 hb)
      _ = σ0sq := by rw [← add_mul, hab, one_mul]

/-- **`thm:part2`(b), maximum likelihood with the nuisance fixed at `η₀`, on the noisy model** (any norming `Δ`
satisfying (V3), any design in a bounded set): every maximiser selection `ϑ̂` of the noisy log-likelihood over
`Uₙ × {η₀}` (jet terms and noise variance jointly) satisfies `Δₙ⁻¹(ϑ̂ - ϑ₀) = Γₙ⁻¹Zₙ + o_P(1)` under the truth.

Hypotheses:
* the family `P`, `U ∈ 𝓝ϑ₀`, locations in a bounded set, `Kₙ ≥ 1`, (V3) for `Δ` (as `noisy_localM`);
* the parameter sets: `Uₙ` contains every ball eventually and its cube hull lies in `noisyU` (the local parameter
  set `{u : ϑ₀ + Δₙu ∈ U, |Δₙₑuₑ| ≤ σ₀²}`), i.e. the parameter set is inside the neighbourhood where
  `ass:ellip`, `ass:score` hold, as in `ass:ident`;
* `hkl`: Supplement, Assumption `ass:identeps` ("Assumption `ass:ident` holds for the law of the noisy data, with
  `ϑ^ε` in place of `ϑ` and `σ_ε²` in a compact subset of `(0,∞)`"), at `η₀`: the Kullback–Leibler divergence of the
  law at `(ϑ^ε,η₀)` from that at `(ϑ^ε₀,η₀)` is at least `c|Δₙ⁻¹(ϑ^ε - ϑ^ε₀)|² - C` on the parameter set;
* `hEig`: field (F4), `EigBdd Γₙ(η₀)` (derived from the paper's conditions in `noisy_mle_fixed_paper`);
* `h5`: (F5) for the noisy representation with the noise atoms at radius `K_n^{1/d}` (`noisyRepM`). **Named**: it
  needs `k^ε_Tf ≤ C₀` (`christDens_le`/`eq:tr-noisyk`) transported to `chrW` of `noisyBasisN`, and `chrW ≤ 1` on the
  noise atoms (`Σ ⪰ σ₀²I`). -/
theorem noisy_mle_fixed [Nontrivial E] (hU : P.U ∈ 𝓝 P.θ0) {D : Set E} (hD : Bornology.IsBounded D)
    (hxD : ∀ n j, x n j ∈ D) (hK : ∀ᶠ n in atTop, 1 ≤ K n)
    (hΔ0 : ∀ a, Tendsto (fun n => Δ n a) atTop (𝓝 0))
    (hnJ : ∃ Cn : ℝ, ∀ᶠ n in atTop, ∀ j : Fin q, Δ n (Fin.castSucc j) ^ 2 * P.Jε K n j ≤ Cn)
    (hnE : ∃ Cn : ℝ, ∀ᶠ n in atTop, Δ n (Fin.last q) ^ 2 * (K n : ℝ) ≤ Cn)
    {U : ℕ → Set (Fin (q + 1) → ℝ)}
    (hUball : ∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : Fin (q + 1) → ℝ) T ⊆ U n)
    (hhull : ∀ᶠ n in atTop, cubeHull (U n) ⊆ P.noisyU Δ σ0sq n)
    (hkl : ∃ c C₀ : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u ∈ U n,
      c * ‖u‖ ^ 2 - C₀ ≤ (P.noisyCov K x Δ hΔ σ0sq hσ).covData.klM n u P.η0)
    (hEig : EigBdd fun n => (P.noisyCov K x Δ hΔ σ0sq hσ).covData.info n P.η0)
    {C₀ : ℝ} {d' : ℕ} (h5 : (P.noisyRepM K x Δ hΔ σ0sq hσ).HF5 C₀ d')
    {S : ∀ n, EuclideanSpace ℝ (Fin (K n)) → (Fin (q + 1) → ℝ) × P2Vec r}
    (hS : MaxSel (P.noisyCov K x Δ hΔ σ0sq hσ).covData.toExper.L
      (Pb (P.noisyCov K x Δ hΔ σ0sq hσ).covData.toExper P.η0) U {P.η0} S) :
    let X := (P.noisyCov K x Δ hΔ σ0sq hσ).covData.toExper
    ConvP (Pb X P.η0) (fun n ω => ‖(S n ω).1 - (X.Γ n P.η0)⁻¹ *ᵥ X.Z n P.η0 ω‖) := by
  intro X
  set C := P.noisyCov K x Δ hΔ σ0sq hσ
  set R := P.noisyRepM K x Δ hΔ σ0sq hσ
  show ConvP (Pb C.covData.toExper P.η0) _
  have hL := P.noisyRepM_localM K x Δ hΔ σ0sq hσ (P.noisy_localM K x Δ hΔ σ0sq hσ hU hD hxD hK hΔ0 hnJ hnE)
  have hball : ∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : Fin (q + 1) → ℝ) T ⊆ P.noisyU Δ σ0sq n := fun T =>
    (hUball T).and hhull |>.mono fun n hn => hn.1.trans ((subset_cubeHull _).trans hn.2)
  have hc₁ : 0 < min (Real.exp (-P.Kr)) (Real.exp (-1)) := lt_min (Real.exp_pos _) (Real.exp_pos _)
  exact mle_conv_of_l2 (Xp := C.covData.toExper) (C := C.covData) C.covData.isCovExper_toExper (R := R)
    (P.noisyRepM_whitens K x Δ hΔ σ0sq hσ) rfl C.covData_isDeriv hL.1 (P.noisyU_convex Δ σ0sq hσ) hball hUball
    hhull (convex_singleton _) isCompact_singleton rfl subset_rfl hc₁ (P.noisyRepM_specOn K x Δ hΔ σ0sq hσ)
    hL.2.1 h5 (R.hW_zero) (P.noisyRepM_regEnv K x Δ hΔ σ0sq hσ) (P.noisyRepM_bddOn K x Δ hΔ σ0sq hσ)
    (R.hN1on_singleton _ _) (P.noisyRepM_hE K x Δ hΔ σ0sq hσ) (P.noisyRepM_hC1on K x Δ hΔ σ0sq hσ)
    (R.hNmixOn_singleton _ _) (P.noisyRepM_regDer K x Δ hΔ σ0sq hσ)
    (by
      obtain ⟨c, C', hc, hev⟩ := hkl
      exact ⟨c, C', hc, hev.mono fun n hn u hu η hη => by rw [mem_singleton_iff.1 hη]; exact hn u hu⟩)
    hEig (mem_singleton _) (fun _ h => h) hS

lemma covData_rebase_info {η : P2Vec r} (hη : η ∈ P.H') (n : ℕ) (e : P2Vec r) :
    ((P.rebase hη).noisyCov K x Δ hΔ σ0sq hσ).covData.info n e = (P.noisyCov K x Δ hΔ σ0sq hσ).covData.info n e := by
  unfold CovData.info
  rw [P.covData_rebase_dSig K x Δ hΔ σ0sq hσ hη]
  rfl

section Paper

include hσ in
/-- **`thm:part2`(b), maximum likelihood with the nuisance fixed, at every `η ∈ H'`, from the paper's conditions**
(those of `noisy_lamMinimax_paper` at the truth, the `ass:nlnondeg` conditions at `(ϑ₀,η)` as in
`noisy_eigBdd_eta`; for `η = η₀` they are the conditions at the truth): with the natural norming
`Δₙ = diag(Iₙ)^{-1/2}` of the truth and data from `P_{ϑ₀,η}` (the re-based family `P.rebase hη`, whose noisy
covariance is that of `P` with reference point `η`), every maximiser selection of the likelihood over `Uₙ × {η}`
satisfies `Δₙ⁻¹(ϑ̂^ε - ϑ^ε₀) = Γₙ(η)⁻¹Zₙ(η) + o_P(1)` under `P_{ϑ₀,η}`.
Remaining hypotheses besides the paper's: the parameter sets (`hUball`, `hhull`), `ass:identeps` at `η` (`hkl`) and
(F5) of `noisyRepM` (`h5`, named; see `noisy_mle_fixed`). -/
theorem noisy_mle_fixed_eta_paper (hU : P.U ∈ 𝓝 P.θ0) (hd : 1 ≤ d) (hγd : ∀ j, 2 * P.γ j ≤ d)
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
    (hslowη : SlowVar fun ω : E => Real.exp (P.ℓ P.θ0 η ω))
    (hdiffη : ∀ b, Differentiable ℝ fun ω : E => P.Dℓ P.θ0 η ω (Pi.single b 1))
    (hgradη : ∃ Cg : ℝ, ∀ b (ω : E),
      ‖fderiv ℝ (fun ω : E => P.Dℓ P.θ0 η ω (Pi.single b 1)) ω‖ ≤ Cg * wP (P.γ b + 1) ω)
    (hblη : ∃ cb > 0, ∀ᶠ K' : ℝ in atTop, ∀ b, cb * ∫ ω in (closedAnnulus 1 K' : Set E), (1 + ‖ω‖) ^ (-(2 * P.γ b)) ≤
      ∫ ω in (closedAnnulus 1 K' : Set E), P.Dℓ P.θ0 η ω (Pi.single b 1) ^ 2)
    (hgrη : ∃ lam > 0, ∀ᶠ K' : ℝ in atTop, ∀ vj : Fin q → ℝ,
      lam * ∑ b, vj b ^ 2 * ∫ ω in (closedAnnulus 1 K' : Set E), P.Dℓ P.θ0 η ω (Pi.single b 1) ^ 2 ≤
        ∫ ω in (closedAnnulus 1 K' : Set E), (∑ b, vj b * P.Dℓ P.θ0 η ω (Pi.single b 1)) ^ 2)
    {U : ℕ → Set (Fin (q + 1) → ℝ)}
    (hUball : ∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : Fin (q + 1) → ℝ) T ⊆ U n)
    (hhull : ∀ᶠ n in atTop, cubeHull (U n) ⊆ P.noisyU (P.natΔ K x σ0sq) σ0sq n)
    (hkl : ∃ c C₀ : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u ∈ U n, c * ‖u‖ ^ 2 - C₀ ≤
      ((P.rebase hη).noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.klM n u η)
    {C₀ : ℝ} {d' : ℕ}
    (h5 : ((P.rebase hη).noisyRepM K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).HF5 C₀ d')
    {S : ∀ n, EuclideanSpace ℝ (Fin (K n)) → (Fin (q + 1) → ℝ) × P2Vec r}
    (hS : MaxSel ((P.rebase hη).noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.toExper.L
      (Pb ((P.rebase hη).noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.toExper η) U {η} S) :
    let X := ((P.rebase hη).noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.toExper
    ConvP (Pb X η) (fun n ω => ‖(S n ω).1 - (X.Γ n η)⁻¹ *ᵥ X.Z n η ω‖) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  obtain ⟨hΔ0, hnJ, hnE⟩ := P.natΔ_V3 K x σ0sq hσ (P2Atoms.triv (q + 1) r K) hD hxD hK hγd
    (P.noisy_hinfo K x σ0sq hσ hd hγd hslow hdiff hgrad hbl hgr hDi hx hK hfill)
  have hEig := P.noisy_eigBdd_eta K x σ0sq hσ hd hγd hslow hdiff hgrad hbl hgr hDi hx hK hfill hD hxD hη
    hslowη hdiffη hgradη hblη hgrη
  have hEig' : EigBdd fun n => ((P.rebase hη).noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq
      hσ).covData.info n (P.rebase hη).η0 := by
    simpa only [P.covData_rebase_info K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ hη, rebase_η0] using hEig
  exact (P.rebase hη).noisy_mle_fixed K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ hU hD hxD
    (hK.eventually_ge_atTop 1 |>.mono fun n hn => by exact_mod_cast hn) hΔ0 hnJ hnE hUball hhull hkl hEig' h5 hS

include hσ in
/-- **`thm:part2`(b), maximum likelihood with the nuisance fixed at `η₀`**: `noisy_mle_fixed_eta_paper` at
`η = η₀`, stated for the family itself (only the paper's conditions at the truth). -/
theorem noisy_mle_fixed_paper (hU : P.U ∈ 𝓝 P.θ0) (hd : 1 ≤ d) (hγd : ∀ j, 2 * P.γ j ≤ d)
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
    (hD : Bornology.IsBounded D) (hxD : ∀ n j, x n j ∈ D)
    {U : ℕ → Set (Fin (q + 1) → ℝ)}
    (hUball : ∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : Fin (q + 1) → ℝ) T ⊆ U n)
    (hhull : ∀ᶠ n in atTop, cubeHull (U n) ⊆ P.noisyU (P.natΔ K x σ0sq) σ0sq n)
    (hkl : ∃ c C₀ : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u ∈ U n, c * ‖u‖ ^ 2 - C₀ ≤
      (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.klM n u P.η0)
    {C₀ : ℝ} {d' : ℕ} (h5 : (P.noisyRepM K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).HF5 C₀ d')
    {S : ∀ n, EuclideanSpace ℝ (Fin (K n)) → (Fin (q + 1) → ℝ) × P2Vec r}
    (hS : MaxSel (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.toExper.L
      (Pb (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.toExper P.η0) U {P.η0} S) :
    let X := (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.toExper
    ConvP (Pb X P.η0) (fun n ω => ‖(S n ω).1 - (X.Γ n P.η0)⁻¹ *ᵥ X.Z n P.η0 ω‖) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  obtain ⟨hΔ0, hnJ, hnE⟩ := P.natΔ_V3 K x σ0sq hσ (P2Atoms.triv (q + 1) r K) hD hxD hK hγd
    (P.noisy_hinfo K x σ0sq hσ hd hγd hslow hdiff hgrad hbl hgr hDi hx hK hfill)
  have hEig := P.noisy_eigBdd_eta K x σ0sq hσ hd hγd hslow hdiff hgrad hbl hgr hDi hx hK hfill hD hxD P.η0_mem
    hslow hdiff hgrad hbl hgr
  exact P.noisy_mle_fixed K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ hU hD hxD
    (hK.eventually_ge_atTop 1 |>.mono fun n hn => by exact_mod_cast hn) hΔ0 hnJ hnE hUball hhull hkl hEig h5 hS

end Paper

end P1ScoreFamily

end

end MLEJets.Bridge
