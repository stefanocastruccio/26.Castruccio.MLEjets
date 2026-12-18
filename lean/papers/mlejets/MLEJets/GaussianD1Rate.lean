import MLEJets.GaussianD1Joint

/-!
# The rate `ûₙ = O_P(1)` (`LkRate`) for the covariance model, from matrix conditions

Derives the named hypothesis `LkRate` of `Bridge/ComposeLikThm.lean` (every selection of maximizers of `Lₙ + Dₙ` over
`Uₙ × H₁` has `ûₙ = O_P(1)` under `P₀`) for the Gaussian experiment of covariance data `C` (`IsCovExper X C`),
following Steps 1–2 of the proof of `thm:lk-main`(d) in `source/tool_lik.tex`.

## The argument

* **Decomposition `Lₙ = 𝒱 - 𝒦`** (`CovData.logLik_eq_chaos_sub_kl`, from `log_mvGaussianPDFReal_ratio`): with
  `B = Σ₀^{-1/2}`, `Eₙ(u,η) = BΣₙ(u,η)Bᵀ - I` (`CovData.Ef`), `Nₙ(u,η) = E(I+E)⁻¹` (`CovData.chaosMat`),
  `Lₙ(u,η)(y) = ½((By)ᵀN(By) - tr N) - 𝒦ₙ(u,η)` with `𝒦ₙ(u,η) = ½(log det(I+E) - tr N)` (`CovData.klM`, which is
  `KL(P₀ ‖ P_{u,η})`).
* **Step 1** (`LkKLMat`, matrix-level named hypothesis): `𝒦ₙ(u,η) ≥ c‖u‖² - C` on `Uₙ × H`; the paper derives it from
  (F1), (K), (F3) (`Lemma lk-quad`, `lk-bounds`), whose skeleton forms are opaque predicates.
* **Step 2, the sup bound on unit cubes** (`LkTailMat`, matrix-level named hypothesis, and `ChaosMoment`): the far
  region `Uₙ` is covered by unit cubes `cⱼ + [-½,½]^q` (centres `ctr n j`), `H₁` by `φ([-½,½]^κ)`, and on each cube the
  whitened chaos matrix `N(cⱼ + u, φ v)` has entrywise mixed partials `Np n j S` in `w = (u,v)`. The elementary
  mixed-derivative Sobolev bound (`AsymptoticStats.ofReal_abs_le_sum_lmarginal_cube`) is raised to the power `p ≥ 1`
  (`rpow_sum_le_const_mul_sum_rpow`, Jensen on the unit cube, `rpow_lmarginal_le`), giving
  `E sup_{cube} |𝒱|^p ≤ 2^{(q+|κ|)(p-1)} K ∑_S ∫ (2 tr Np_S²)^{p/2}` under the `p`-th moment bound for Gaussian chaos
  (`ChaosMoment p K`: `E|XᵀMX - tr(MS)|^p ≤ K (2tr(MSMS))^{p/2}`, hypercontractivity of the second chaos, a general
  Gaussian fact not in the library; it holds for `p = 1`, `K = 1`, `chaosMoment_one`). Markov's inequality on each
  cube and a union bound over the countably many cubes with `‖cⱼ‖ ≥ T` then give
  `P₀(∃ u ∈ Uₙ, ‖u‖ ≥ T + ½, ∃ η ∈ H₁, c'‖u‖² ≤ |𝒱ₙ(u,η)|) ≤ ε` (`far_chaos_le`), provided the summed tail
  `∑_{‖cⱼ‖ ≥ T} ∑_S ∫ (2 tr Np_S²)^{p/2} / ‖cⱼ‖^{2p}` is small uniformly in `n` (`LkTailMatCond.tail`; under the
  paper's bounds the cube moments grow like `(1+‖cⱼ‖)^p`, so this holds for lattice cubes once `p > q`).
* **Step 2, conclusion**: with Step 1, `Lₙ(u,η) ≤ -(c/2)‖u‖² + C` on the far region off these events
  (`far_logLik_le`); `Lₙ(0,η₁)` is bounded below in `P₀`-probability by (c3) and the Markov bound
  `P_{ϑ₀,η₁}(Lₙ(0,η₁) < -M) ≤ e^{-M}` (`pb_logLik_lt_le`, proved), and `|Dₙ| ≤ C`; comparing the maximizer with
  `(0,η₁)` gives `ûₙ = O_P(1)` (`bddP_of_maxSel_far`).

## Main results

* `rpow_lintegral_le_lintegral_rpow`, `rpow_lmarginal_le`, `lintegral_cubeBound_rpow_le`, `measure_exists_cube_le`:
  the `p`-th moment version of the cube sup bound.
* `ChaosMoment`, `chaosMoment_one`, `lintegral_enorm_whitenedChaos_rpow_le`.
* `CovData.logLik_eq_chaos_sub_kl`; `pb_logLik_lt_le`.
* `bddP_of_maxSel_far`: the abstract rate argument (any experiment).
* `LkKLMat`, `LkTailMatCond`, `LkTailMat`, `far_chaos_le`, `lkRate_of_cov`, `lkRate_of_paperHyps`.

Everything except the `Rate` section (`LkKLMat`, `LkTailMat`, `lkRate_of_cov`, `lkRate_of_paperHyps`) lives in
`MLEJets.GaussianD1Core` (no `Exper`-level imports).

All class 1 (no `sorry`, no `axiom`).
-/

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Matrix ProbabilityTheory GaussianLean.Skeleton.LK GaussianLean Set
open scoped ENNReal

variable {m : ℕ → ℕ} {q : ℕ} {N : Type*}
variable {X : Exper (fun n => EuclideanSpace ℝ (Fin (m n))) q N} {C : CovData m q N}

/-! ### `LkRate` from the matrix conditions -/

section Rate

variable [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ}

/-- **Step 1, matrix form** (named hypothesis; the paper derives it from (F1), (K), (F3) through `lem:lk-quad` and
`lem:lk-bounds`): under `AllHyp`, the Kullback–Leibler part `𝒦ₙ(u,η) = KL(P₀ ‖ P_{u,η})` (`CovData.klM`) grows
quadratically on `Uₙ × H`: `𝒦ₙ(u,η) ≥ c‖u‖² - C` for some `c > 0`, `C`, eventually. -/
def LkKLMat (X : Exper (fun n => EuclideanSpace ℝ (Fin (m n))) q N) (R : Rep q N d) (C : CovData m q N) : Prop :=
  ∀ (U 𝒰 : ℕ → Set (Fin q → ℝ)) (H H₁ : Set N), AllHyp X R U 𝒰 H H₁ →
    ∃ c C₀ : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u ∈ U n, ∀ η ∈ H, c * ‖u‖ ^ 2 - C₀ ≤ C.klM n u η

/-- **Step 2, matrix form** (named hypothesis): under `AllHyp`, a parametrization `φ : ℝ^r → N` with
`H₁ ⊆ φ([-½,½]^r)`, unit cubes covering `Uₙ` and mixed-partial matrix fields of the chaos matrix on them satisfying
`LkTailMatCond` with exponent `p` (the paper's `lem:lk-sup` input on unit cubes, with `s = p > q`). -/
def LkTailMat (X : Exper (fun n => EuclideanSpace ℝ (Fin (m n))) q N) (R : Rep q N d) (C : CovData m q N)
    (p : ℝ) : Prop :=
  ∀ (U 𝒰 : ℕ → Set (Fin q → ℝ)) (H H₁ : Set N), AllHyp X R U 𝒰 H H₁ →
    ∃ (r : ℕ) (φ : (Fin r → ℝ) → N) (ctr : ℕ → ℕ → Fin q → ℝ)
      (Np : ∀ n, ℕ → Finset (Fin q ⊕ Fin r) → (Fin q ⊕ Fin r → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ),
      LkTailMatCond C U H₁ φ p ctr Np

/-- **`LkRate` for the Gaussian experiment of `C`** (Steps 1–2 of the proof of (d)): from (c3) in the direction
`P₀ ◁ P_{ϑ₀,η}` at every `η` with `HypC` (`hcontig`), the Kullback–Leibler lower bound (`LkKLMat`), the chaos moment
bound (`ChaosMoment p K`, `p ≥ 1`) and the cube condition (`LkTailMat`). The lower bound in probability of
`Lₙ(0,η₁)` is `bddBelowP_of_contig` with the Markov bound `pb_logLik_lt_le`; the far-region bound combines
`logLik_eq_chaos_sub_kl`, `LkKLMat` and `far_chaos_le`; the conclusion is `bddP_of_maxSel_far`. -/
theorem lkRate_of_cov (hX : IsCovExper X C) {R : Rep q N d}
    (hcontig : ∀ η, HypC X R η → Contig (Pb X η) (Pb X X.η₀)) (hkl : LkKLMat X R C) {p K : ℝ} (hp : 1 ≤ p)
    (hχ : ChaosMoment p K) (htail : LkTailMat X R C p) : LkRate X R := by
  intro U 𝒰 H H₁ hAll D hD S hS
  have hP := hAll.1
  obtain ⟨η₁, hη₁⟩ : H₁.Nonempty := hP.2.2.2.2.2.2.2.2.2.2
  have hH₁H : H₁ ⊆ H := hP.2.2.2.2.2.2.2.2.1
  have hfeasL : BddBelowP (Pb X X.η₀) (fun n ω => X.L n 0 η₁ ω) :=
    bddBelowP_of_contig (hcontig η₁ (hAll.hypC (hH₁H hη₁))) (pb_logLik_lt_le hX η₁)
  obtain ⟨CD, hCD⟩ := hD.1
  have h0 : ∀ᶠ n in atTop, (0 : Fin q → ℝ) ∈ U n := by
    filter_upwards [hP.2.2.1 0] with n hn
    exact hn (Metric.mem_closedBall_self le_rfl)
  have hPb : ∀ n, Pb X X.η₀ n = multivariateGaussian 0 (C.Sig n 0 C.η₀) := fun n => by
    simp only [Pb, hX.P_eq, hX.η₀_eq]
  refine bddP_of_maxSel_far h0 hη₁ ?_ ?_ hS
  · intro ε hε
    obtain ⟨M, hM⟩ := hfeasL ε hε
    refine ⟨M + CD, ?_⟩
    filter_upwards [hM, h0] with n hn hn0
    refine le_trans (measure_mono fun ω hω => ?_) hn
    simp only [mem_ofPred_eq] at hω ⊢
    have := (abs_le.1 (hCD n 0 hn0 η₁ (hH₁H hη₁))).1
    linarith
  · intro M ε hε
    obtain ⟨c, C₀, hc, hkl'⟩ := hkl U 𝒰 H H₁ hAll
    obtain ⟨r, φ, ctr, Np, hcond⟩ := htail U 𝒰 H H₁ hAll
    obtain ⟨T, hT⟩ := far_chaos_le hcond hχ hp (half_pos hc) hε
    refine ⟨max T (Real.sqrt (2 * (M + CD + C₀) / c)), ?_⟩
    filter_upwards [hT, hkl'] with n hn hkn
    rw [hPb]
    refine le_trans (measure_mono fun y hy => ?_) hn
    obtain ⟨u, hu, hTu, η, hη, hMu⟩ := hy
    refine ⟨u, hu, (le_max_left _ _).trans_lt hTu, η, hη, ?_⟩
    have hsq := (le_max_right _ _).trans_lt hTu
    have hu0 : 0 < ‖u‖ := (Real.sqrt_nonneg _).trans_lt hsq
    have hsq' : 2 * (M + CD + C₀) / c < ‖u‖ ^ 2 := (Real.sqrt_lt' hu0).1 hsq
    have hsq'' : 2 * (M + CD + C₀) < c * ‖u‖ ^ 2 := by
      rw [div_lt_iff₀ hc] at hsq'; linarith
    have hL := C.logLik_eq_chaos_sub_kl n u η y
    rw [hX.L_eq] at hMu
    have hk := hkn u hu η (hH₁H hη)
    have hDb := (abs_le.1 (hCD n u hu η (hH₁H hη))).2
    refine le_trans ?_ (le_abs_self _)
    nlinarith

/-- **`LkRate` from the paper's hypotheses** and the two matrix-level inputs of Steps 1–2: (c3) is derived from
`PaperHyp0` and `RepMatches` (through `hcond_of_repMatches`, `nuisCondEigen_of_paperHyps`, `c3_of_cov_eigen`); the
chaos moment bound `ChaosMoment p (chaosConst p)` is proved (`chaosMoment_of`). -/
theorem lkRate_of_paperHyps (hX : IsCovExper X C) {F : FinRep q N m} {V : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ}
    (h0 : PaperHyp0 C F V) {R : Rep q N d} (hM : RepMatches X R C F) (hkl : LkKLMat X R C) {p : ℝ}
    (hp : 1 ≤ p) (htail : LkTailMat X R C p) : LkRate X R :=
  lkRate_of_cov hX (fun η hη => (c3_of_cov_eigen hX (nuisCondEigen_of_paperHyps h0
    (hcond_of_repMatches hM (h0.η₀_eq.trans hX.η₀_eq.symm) η hη))).2) hkl hp (chaosMoment_of hp) htail

end Rate

end MLEJets.Bridge
