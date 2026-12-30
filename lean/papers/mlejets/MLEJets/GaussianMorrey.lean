import MLEJets.GaussianMorreyCore
import MLEJets.GaussianMorreyB
import MLEJets.Bridge.ConditionsInputs

/-!
# Named matrix hypotheses of (b), (d) in first-derivative form (Morrey route), `Exper` level

First-derivative versions of the named hypotheses `LkSupMat` (Step 3 of (d)), `LkTailMat` (Step 2 of (d)) and
`LK.Exper.ScoreCubeGaussian` (score remainder, (b)), following the paper's `lem:lk-sup` (Morrey's inequality,
`AsymptoticStats.Morrey`): only the fields and their first partials in the parameters are required, with `s`-th moments
for one `s` larger than the number of parameters. The old consumers are proved from the new forms:

* `LkSupMatD1`, `lkD3_of_lkSupMatD1`: `LkD3 X R` (as `lkD3_of_lkSupMat`).
* `LkFarChaos` (the far-region chaos bound, the only use of `LkTailMat`), `lkFarChaos_of_lkTailMat`,
  `LkTailMatD1`, `lkFarChaos_of_lkTailMatD1`;
  `lkRate_of_cov_far`, `lkRate_of_paperHyps_far` (as `lkRate_of_cov`, `lkRate_of_paperHyps`),
  `lkD2_of_cov_far`, `lkD2_of_paperHyps_far` (as `lkD2_of_cov`, `lkD2_of_paperHyps`), and their `D1` corollaries
  `lkRate_of_paperHyps_D1`, `lkD2_of_paperHyps_D1`.
* `LK.Exper.ScoreCubeGaussianD1` (`MLEJets.GaussianMorreyB`); `lkB_of_cov_D1`, `lkB_of_paperHyps_D1` (as `lkB_of_cov`,
  `lkB_of_paperHyps`).
* `P2Model.ScoreCubeGaussianD1`, `P3Model.ScoreCubeGaussianD1`, `p2LkMain_b_onestep_of_gaussian_D1`,
  `p3LkMain_b_onestep_of_gaussian_D1`: split into `MLEJets.GaussianMorreyB`.

All class 1 (no `sorry`, no `axiom`).
-/

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Matrix ProbabilityTheory GaussianLean.Skeleton.LK GaussianLean Set
open scoped ENNReal

variable {m : ℕ → ℕ} {q : ℕ} {N : Type*}
variable {X : Exper (fun n => EuclideanSpace ℝ (Fin (m n))) q N} {C : CovData m q N}
variable [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ}

/-! ### (d3) -/

/-- **The residual condition of (d3) in first-derivative form, for every admissible `H₁`**: under `AllHyp`, there are
`r`, `φ : ℝ^r → N`, `T₀` with `H₁ ⊆ φ([-T₀,T₀]^r)`, an exponent `s > max 1 (q + r)` and fields with first partials
satisfying `LkSupMatCondD1` (the paper's `lem:lk-sup` input, Step 3 of the proof of (d)). Replaces `LkSupMat`. -/
def LkSupMatD1 (X : Exper (fun n => EuclideanSpace ℝ (Fin (m n))) q N) (R : Rep q N d) (C : CovData m q N) :
    Prop :=
  ∀ (U 𝒰 : ℕ → Set (Fin q → ℝ)) (H H₁ : Set N), AllHyp X R U 𝒰 H H₁ →
    ∃ (r : ℕ) (φ : (Fin r → ℝ) → N) (T₀ s : ℝ)
      (Np : ∀ n, (Fin q ⊕ Fin r → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ)
      (Np' : ∀ n, Fin q ⊕ Fin r → (Fin q ⊕ Fin r → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ)
      (cp : ℕ → (Fin q ⊕ Fin r → ℝ) → ℝ) (cp' : ℕ → Fin q ⊕ Fin r → (Fin q ⊕ Fin r → ℝ) → ℝ),
      LkSupMatCondD1 C H₁ φ T₀ s Np Np' cp cp'

/-- **`LkD3` from the first-derivative residual condition** (replaces `lkD3_of_lkSupMat`). -/
theorem lkD3_of_lkSupMatD1 (hX : IsCovExper X C) {R : Rep q N d} (h : LkSupMatD1 X R C) : LkD3 X R := by
  intro U 𝒰 H H₁ hAll
  obtain ⟨r, φ, T₀, s, Np, Np', cp, cp', hc⟩ := h U 𝒰 H H₁ hAll
  exact unifQuadApproxOn_of_lkSupMatCondD1 hX hc

/-! ### Step 2 of (d): the far-region chaos bound -/

/-- **The far-region chaos bound** (the only consequence of `LkTailMat` used by `lkRate_of_cov`, `lkD2_of_cov`):
under `AllHyp`, for every `c > 0`, `ε > 0` there is `T` with, eventually,
`P₀(∃ u ∈ Uₙ, ‖u‖ > T, ∃ η ∈ H₁, c‖u‖² ≤ |½((By)ᵀNₙ(u,η)(By) - tr Nₙ(u,η))|) ≤ ε`. -/
def LkFarChaos (X : Exper (fun n => EuclideanSpace ℝ (Fin (m n))) q N) (R : Rep q N d) (C : CovData m q N) :
    Prop :=
  ∀ (U 𝒰 : ℕ → Set (Fin q → ℝ)) (H H₁ : Set N), AllHyp X R U 𝒰 H H₁ → ∀ c : ℝ, 0 < c → ∀ ε : ℝ≥0∞, 0 < ε →
    ∃ T : ℝ, ∀ᶠ n in atTop, multivariateGaussian 0 (C.Sig n 0 C.η₀) {y | ∃ u ∈ U n, T < ‖u‖ ∧ ∃ η ∈ H₁,
      c * ‖u‖ ^ 2 ≤ |(1 / 2) * (quadForm ((C.wh n C.η₀)ᵀ * C.chaosMat n u η * C.wh n C.η₀) y -
        (C.chaosMat n u η).trace)|} ≤ ε

/-- The old (mixed-partial) condition gives the far-region bound (`far_chaos_le`). -/
theorem lkFarChaos_of_lkTailMat {R : Rep q N d} {p : ℝ} (hp : 1 ≤ p) (h : LkTailMat X R C p) :
    LkFarChaos X R C := by
  intro U 𝒰 H H₁ hAll c hc ε hε
  obtain ⟨r, φ, ctr, Np, hcond⟩ := h U 𝒰 H H₁ hAll
  exact far_chaos_le hcond (chaosMoment_of hp) hp hc hε

/-- **Step 2 matrix condition in first-derivative form, for every admissible `H₁`** (replaces `LkTailMat`): under
`AllHyp`, a parametrization `φ : ℝ^r → N` with `H₁ ⊆ φ([-½,½]^r)`, an exponent `s > max 1 (q + r)`, unit cubes
covering `Uₙ` and chaos-matrix fields with first partials satisfying `LkTailMatCondD1`. -/
def LkTailMatD1 (X : Exper (fun n => EuclideanSpace ℝ (Fin (m n))) q N) (R : Rep q N d) (C : CovData m q N) :
    Prop :=
  ∀ (U 𝒰 : ℕ → Set (Fin q → ℝ)) (H H₁ : Set N), AllHyp X R U 𝒰 H H₁ →
    ∃ (r : ℕ) (φ : (Fin r → ℝ) → N) (s : ℝ) (ctr : ℕ → ℕ → Fin q → ℝ)
      (Np : ∀ n, ℕ → (Fin q ⊕ Fin r → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ)
      (Np' : ∀ n, ℕ → Fin q ⊕ Fin r → (Fin q ⊕ Fin r → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ),
      LkTailMatCondD1 C U H₁ φ s ctr Np Np'

/-- The first-derivative condition gives the far-region bound (`far_chaos_le_D1`). -/
theorem lkFarChaos_of_lkTailMatD1 {R : Rep q N d} (h : LkTailMatD1 X R C) : LkFarChaos X R C := by
  intro U 𝒰 H H₁ hAll c hc ε hε
  obtain ⟨r, φ, s, ctr, Np, Np', hcond⟩ := h U 𝒰 H H₁ hAll
  exact far_chaos_le_D1 hcond hc hε

/-- **`LkRate` from the far-region bound** (`lkRate_of_cov` with `LkTailMat` + `ChaosMoment` replaced by
`LkFarChaos`). -/
theorem lkRate_of_cov_far (hX : IsCovExper X C) {R : Rep q N d}
    (hcontig : ∀ η, HypC X R η → Contig (Pb X η) (Pb X X.η₀)) (hkl : LkKLMat X R C)
    (hfar : LkFarChaos X R C) : LkRate X R := by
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
    obtain ⟨T, hT⟩ := hfar U 𝒰 H H₁ hAll (c / 2) (half_pos hc) ε hε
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

/-- **`LkRate` from the paper's hypotheses and the far-region bound** (`lkRate_of_paperHyps` with `LkTailMat`
replaced by `LkFarChaos`). -/
theorem lkRate_of_paperHyps_far (hX : IsCovExper X C) {F : FinRep q N m} {V : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ}
    (h0 : PaperHyp0 C F V) {R : Rep q N d} (hM : RepMatches X R C F) (hkl : LkKLMat X R C)
    (hfar : LkFarChaos X R C) : LkRate X R :=
  lkRate_of_cov_far hX (fun η hη => (c3_of_cov_eigen hX (nuisCondEigen_of_paperHyps h0
    (hcond_of_repMatches hM (h0.η₀_eq.trans hX.η₀_eq.symm) η hη))).2) hkl hfar

/-- **`LkRate` from the paper's hypotheses and `LkTailMatD1`** (replaces `lkRate_of_paperHyps`). -/
theorem lkRate_of_paperHyps_D1 (hX : IsCovExper X C) {F : FinRep q N m}
    {V : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ} (h0 : PaperHyp0 C F V) {R : Rep q N d} (hM : RepMatches X R C F)
    (hkl : LkKLMat X R C) (htail : LkTailMatD1 X R C) : LkRate X R :=
  lkRate_of_paperHyps_far hX h0 hM hkl (lkFarChaos_of_lkTailMatD1 htail)

/-- **`LkD2` from `LkKLMat` and the far-region bound** (`lkD2_of_cov` with `LkTailMat` replaced by `LkFarChaos`,
applied with `H₁ := H`). -/
theorem lkD2_of_cov_far (hX : IsCovExper X C) {R : Rep q N d} (hkl : LkKLMat X R C) (hfar : LkFarChaos X R C) :
    LkD2 X R := by
  intro U 𝒰 H H₁ hAll
  obtain ⟨c, C₀, hc, hkl'⟩ := hkl U 𝒰 H H₁ hAll
  refine ⟨c / 4, by positivity, fun ε hε => ?_⟩
  obtain ⟨T, hT⟩ := hfar U 𝒰 H H (AllHyp.self hAll) (c / 2) (half_pos hc) ε hε
  refine ⟨max (T + 1) (Real.sqrt (4 * C₀ / c)), ?_⟩
  filter_upwards [hT, hkl'] with n hn hkn
  have hPb : Pb X X.η₀ n = multivariateGaussian 0 (C.Sig n 0 C.η₀) := by
    simp only [Pb, hX.P_eq, hX.η₀_eq]
  rw [hPb]
  refine le_trans (measure_mono fun y hy => ?_) hn
  simp only [mem_ofPred_eq, not_forall, not_le] at hy ⊢
  obtain ⟨u, hu, hTu, η, hη, hL⟩ := hy
  refine ⟨u, hu, by linarith [le_max_left (T + 1) (Real.sqrt (4 * C₀ / c))], η, hη, ?_⟩
  have hsq : 4 * C₀ / c ≤ ‖u‖ ^ 2 := by
    by_cases hx : 0 ≤ 4 * C₀ / c
    · calc 4 * C₀ / c = Real.sqrt (4 * C₀ / c) ^ 2 := (Real.sq_sqrt hx).symm
        _ ≤ ‖u‖ ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) ((le_max_right _ _).trans hTu) 2
    · linarith [sq_nonneg ‖u‖]
  have hC₀ : 4 * C₀ ≤ c * ‖u‖ ^ 2 := by
    rw [div_le_iff₀ hc] at hsq; linarith
  have hdec := C.logLik_eq_chaos_sub_kl n u η y
  rw [hX.L_eq] at hL
  have hk := hkn u hu η hη
  refine le_trans ?_ (le_abs_self _)
  nlinarith

/-- **`LkD2` from the paper's hypotheses and the far-region bound** (`lkD2_of_paperHyps` with `LkTailMat` replaced
by `LkFarChaos`). -/
theorem lkD2_of_paperHyps_far (hX : IsCovExper X C) {F : FinRep q N m} {V : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ}
    (h0 : PaperHyp0 C F V) {R : Rep q N d} (hM : RepMatches X R C F) (hA : AllMatches X R C F)
    (hfar : LkFarChaos X R C) : LkD2 X R :=
  lkD2_of_cov_far hX (lkKLMat_of_paperHyps hX h0 hM hA) hfar

/-- **`LkD2` from the paper's hypotheses and `LkTailMatD1`** (replaces `lkD2_of_paperHyps`). -/
theorem lkD2_of_paperHyps_D1 (hX : IsCovExper X C) {F : FinRep q N m} {V : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ}
    (h0 : PaperHyp0 C F V) {R : Rep q N d} (hM : RepMatches X R C F) (hA : AllMatches X R C F)
    (htail : LkTailMatD1 X R C) : LkD2 X R :=
  lkD2_of_paperHyps_far hX h0 hM hA (lkFarChaos_of_lkTailMatD1 htail)

/-! ### (b): the score remainder -/

/-- **The field `b` from the first-derivative score hypothesis** (`lkB_of_cov` with
`(whitened X C).ScoreCubeGaussian` replaced by `(whitened X C).ScoreCubeGaussianD1`). -/
theorem lkB_of_cov_D1 (hX : IsCovExper X C) {R : Rep q N d} {s : ℝ}
    (hscore : ∀ ηs, HypC X R ηs → (whitened X C).ScoreCubeGaussianD1 (fun n a => C.Dw n C.η₀ a) ηs s)
    (hinfo : ∀ ηs, HypC X R ηs → X.InfoUnif ηs)
    (htransfer : ∀ η, HypC X R η → ∀ T : ∀ n, EuclideanSpace ℝ (Fin (m n)) → Fin q → ℝ,
      ExpandsUnder X T X.η₀ X.η₀ → ExpandsUnder X T η η) : LkB X R := by
  intro ηs η hs hη T hT Ihat hadm
  have hEig : EigBdd (fun n => X.Γ n X.η₀) := hs.1.2.2.1.1
  have hZ : AsymptoticStats.BddP (Pb X X.η₀) (fun n ω => ‖X.Z n X.η₀ ω‖) := by
    obtain ⟨c, K, _, hev⟩ := hEig
    exact bddP_score_of_cov hX (hev.mono fun n hn x => (hn x).2)
  have hsw := (hscore ηs hs).unifScoreApprox hX.isGaussianExper
  have hsX := unifScoreApprox_whitened_iff.1 hsw
  exact htransfer η hη _ (expandsUnder_oneStepEst_of_unif hEig hZ hsX (hinfo ηs hs) hT hadm)

/-- **The field `b` from the paper's hypotheses and the first-derivative score hypothesis** (replaces
`lkB_of_paperHyps`). -/
theorem lkB_of_paperHyps_D1 (hX : IsCovExper X C) {F : FinRep q N m} {V : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ}
    (h0 : PaperHyp0 C F V) {R : Rep q N d} (hM : RepMatches X R C F) (hC0 : HypC X R X.η₀) {s : ℝ}
    (hscore : ∀ ηs, HypC X R ηs → (whitened X C).ScoreCubeGaussianD1 (fun n a => C.Dw n C.η₀ a) ηs s)
    (hinfo : ∀ ηs, HypC X R ηs → X.InfoUnif ηs) : LkB X R :=
  have hcond : ∀ η, HypC X R η → NuisCondEigen C η := fun η hH => nuisCondEigen_of_paperHyps h0
    (hcond_of_repMatches hM (h0.η₀_eq.trans hX.η₀_eq.symm) η hH)
  lkB_of_cov_D1 hX hscore hinfo fun η hη T hT => c5_of_cov_eigen hX (hcond _ hC0) (hcond η hη) R hC0 hη T hT

end MLEJets.Bridge
