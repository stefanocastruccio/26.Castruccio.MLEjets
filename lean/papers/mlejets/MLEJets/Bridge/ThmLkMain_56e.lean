import MLEJets.Bridge.LkMainD_56e

/-!
# `thm:lk-main` (a)–(d), (f) on a general `L²` representation

`C.toExper`: `P_{u,η} = N(0,Σₙ(u,η))`, `Lₙ = log dP_{u,η}/dP₀`, `Zₙ`, `Γₙ` its score and information.
Symbols and envelopes are not bounded for fixed `n`. Results:
* `thm_lk_main_ab_56e`: (a) and the first display of (b), from the local hypotheses only (`LkLoc_56e`);
* `thm_lk_main_bc_56e`: (b), (c1)–(c5), from the local hypotheses and those of (c) at `η*`, `η` (`LkNuis_C_56e`);
* `thm_lk_main_df_56e`: (d1)–(d3), (f), from all the hypotheses (`LkAll_56e`).

Not included: (e) and the restricted-likelihood sentences of (f); the exponential moment in (c3) (only mutual
contiguity); the `O_P(1)` Lipschitz constant of `η ↦ Lₙ(η)` in (d3).

No `sorry`, no `axiom`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Matrix ProbabilityTheory GaussianLean.Skeleton.LK GaussianLean Set
open GaussianLean.L2Compression MLEJets.HSAnalysis MLEJets.NlBeta
open AsymptoticStats (UnifQuadApproxOn UnifScoreApprox)
open scoped ENNReal Matrix.Norms.L2Operator

variable {m : ℕ → ℕ} {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {X : Type*} [MeasurableSpace X]
variable {C : CovData m q N} {R : L2Rep q N m X} {V : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ}
variable {U 𝒰 : ℕ → Set (Fin q → ℝ)} {H H₁ : Set N}

/-- An auxiliary skeleton representation, used only to call the library's assembly lemmas: its predicates record
`P η` ((B)), `Q n u η` ((N)) and the divergence `𝒦ₙ(u,η₀)` ((K)); the others are trivial. -/
def repT_56e (C : CovData m q N) (P : N → Prop) (Q : ℕ → (Fin q → ℝ) → N → Prop) : Rep q N 0 where
  μ _ := 0
  M _ _ _ := 0
  w' _ := 0
  F1pt _ _ _ _ _ := True
  sigDR _ _ _ _ := 0
  Bessel _ := True
  Ept _ _ _ := True
  N1pt _ := Q
  N2pt _ := Q
  Bpt := P
  kl₁ n u := C.klM n u C.η₀
  kl₂ n u := C.klM n u C.η₀

theorem local_repT_56e {P : N → Prop} {Q : ℕ → (Fin q → ℝ) → N → Prop}
    (heig : EigBdd (fun n => C.info n C.η₀)) : Local C.toExper (repT_56e C P Q) := by
  refine ⟨fun T ε hε => Eventually.of_forall fun _ _ _ _ _ _ => hε.le, Eventually.of_forall fun _ => trivial,
    ⟨heig, fun _ _ _ => le_rfl, ⟨0, Eventually.of_forall fun _ _ => ?_⟩, fun _ => ?_,
      fun _ _ ε hε => Eventually.of_forall fun _ _ _ => hε.le⟩,
    fun _ => Eventually.of_forall fun _ _ _ _ _ => trivial⟩ <;> simp [repT_56e]

theorem hf5_repT_56e {P : N → Prop} {Q : ℕ → (Fin q → ℝ) → N → Prop} : HF5 (repT_56e C P Q) :=
  ⟨0, fun _ _ _ _ _ => ⟨fun _ _ => by simp [repT_56e], by simp [repT_56e]⟩⟩

theorem hypC_repT_56e {P : N → Prop} (heig : EigBdd (fun n => C.info n C.η₀)) {η : N} (hη : P η) :
    HypC C.toExper (repT_56e C P fun _ _ _ => True) η :=
  ⟨local_repT_56e heig, hf5_repT_56e, ⟨1, 1, one_pos, Eventually.of_forall fun _ => trivial⟩,
    ⟨0, Eventually.of_forall fun _ _ _ _ _ => trivial⟩, hη⟩

theorem c1_56e (h : LkLoc_56e C R V) {η : N} (hη : NuisCondEigen C η) (i j : Fin q) :
    Tendsto (fun n => C.info n η i j - C.info n C.η₀ i j) atTop (𝓝 0) :=
  c1_of_cov_eigen C.isCovExper_toExper h.gaussCond0 hη _
    (hypC_repT_56e (P := fun e => e = η) h.eig rfl) i j

/-- The uniform score expansion and the uniform information approximation at a base point `ηs` with a
representation (B). -/
theorem LkLoc_56e.unif_at (h : LkLoc_56e C R V) {ηs : N} (hB : LkBase_56e X C ηs) (hη : NuisCondEigen C ηs) :
    (whitened C.toExper C).ScoreCubeWithin (fun n a => C.Dw n C.η₀ a) ηs ((q : ℝ) + 2) ∧
      C.toExper.InfoUnif ηs := by
  obtain ⟨R', V', rfl, hW', hL', hR', hC2⟩ := hB
  have hc1 := c1_56e h hη
  refine ⟨(L2Rep.scoreUnifHS_L4 C.isCovExper_toExper h.deriv hW' hL' hR' hC2 hη hc1).toWithin, fun T ε hε => ?_⟩
  exact L2Rep.infoField_unif_L4 h.deriv hW' hL' hR' hc1 T ε hε

theorem LkLoc_56e.unifScore (h : LkLoc_56e C R V) {ηs : N} (hB : LkBase_56e X C ηs) (hη : NuisCondEigen C ηs) :
    UnifScoreApprox (Pb C.toExper C.η₀) (fun n u ω => C.toExper.sc n u ηs ω) (fun n => C.toExper.Z n C.η₀)
      (fun n => C.toExper.Γ n C.η₀) :=
  unifScoreApprox_whitened_iff.1 ((h.unif_at hB hη).1.unifScoreApprox C.isCovExper_toExper.isGaussianExper)

theorem LkLoc_56e.base_self (h : LkLoc_56e C R V) : LkBase_56e X C C.η₀ ∧ NuisCondEigen C C.η₀ := by
  have hW := L2Rep.whitensAt_of_whitensCov h.whitens
  have := L2Rep.nuisCondEigen_base_L4 h.deriv hW h.base h.localM h.reg
  rw [h.base] at this
  exact ⟨⟨R, V, h.base, hW, h.localM, h.reg, h.c2⟩, this⟩

/-- **`thm:lk-main`(a) and the first display of (b)**, from the local hypotheses: LAN for every bounded `uₙ`; `E Zₙ = 0`,
`Cov Zₙ = Γₙ`; the score CLT; the minimax and convolution bounds along converging subsequences; the uniform score
expansion and the uniform information approximation on every ball. -/
theorem thm_lk_main_ab_56e (h : LkLoc_56e C R V) :
    LANAt C.toExper C.η₀ ∧ ScoreMoments C.toExper ∧ ScoreCLT C.toExper ∧ LamAt C.toExper C.η₀ ∧
    UnifScoreApprox (Pb C.toExper C.η₀) (fun n u ω => C.toExper.sc n u C.η₀ ω) (fun n => C.toExper.Z n C.η₀)
      (fun n => C.toExper.Γ n C.η₀) ∧
    C.toExper.InfoUnif C.η₀ := by
  have ha := partA_of_cov C.isCovExper_toExper h.gaussCond0
  obtain ⟨hB, hη⟩ := h.base_self
  exact ⟨ha.1, ha.2.1, ha.2.2, lamAt_η₀_of_cov C.isCovExper_toExper h.gaussCond0, h.unifScore hB hη, (h.unif_at hB hη).2⟩

/-- **`thm:lk-main`(b), (c1)–(c5)**, from the local hypotheses and those of (c) at the points concerned: at every `η`
satisfying them, (c1), (c2), mutual contiguity (c3), and (c4) (LAN at `(ϑ₀,η)`, `Zₙ(η) - Zₙ → 0` under `P_{ϑ₀,η}`, and
(b)'s uniform expansion at `(ϑ₀,η)`, under both laws); the one-step estimator (b) for the pilot `T` and nuisance value
`η*`, under every `P_{ϑ₀,η}`; the transfer, regularity and attainment (c5). -/
theorem thm_lk_main_bc_56e (h : LkLoc_56e C R V) :
    let E := C.toExper
    (∀ η, LkNuis_C_56e C R η → (∀ i j, Tendsto (fun n => E.Γ n η i j - E.Γ n E.η₀ i j) atTop (𝓝 0)) ∧
      ConvP (Pb E E.η₀) (fun n ω => ‖E.Z n η ω - E.Z n E.η₀ ω‖) ∧ MutContig (Pb E E.η₀) (Pb E η) ∧
      LANAt E η ∧ ConvP (Pb E η) (fun n ω => ‖E.Z n η ω - E.Z n E.η₀ ω‖) ∧
      (∀ η' ∈ ({E.η₀, η} : Set N), UnifScoreApprox (Pb E η') (fun n u ω => E.sc n u η ω) (fun n => E.Z n E.η₀)
        (fun n => E.Γ n E.η₀)) ∧ E.InfoUnif η) ∧
    (∀ ηs, LkNuis_C_56e C R ηs → ∀ η, LkNuis_C_56e C R η →
      (∀ T : ∀ n, EuclideanSpace ℝ (Fin (m n)) → Fin q → ℝ, BddP (Pb E E.η₀) (fun n ω => ‖T n ω‖) →
        ∀ Ihat : ∀ n, EuclideanSpace ℝ (Fin (m n)) → Matrix (Fin q) (Fin q) ℝ,
        (∀ i j, ConvP (Pb E E.η₀) (fun n ω => Ihat n ω i j - E.I n (T n ω) ηs i j)) →
        ExpandsUnder E (oneStepEst E.sc Ihat T ηs) η η) ∧
      ∀ T : ∀ n, EuclideanSpace ℝ (Fin (m n)) → Fin q → ℝ,
        ExpandsUnder E T ηs ηs → ExpandsUnder E T η η ∧ AttainsAt E T η) := by
  intro E
  have hX := C.isCovExper_toExper
  have h0 := h.gaussCond0
  have hH : ∀ η, LkNuis_C_56e C R η → HypC E (repT_56e C (fun e => LkNuis_C_56e C R e ∨ e = C.η₀) fun _ _ _ => True) η :=
    fun η hη => hypC_repT_56e h.eig (Or.inl hη)
  have hH0 : HypC E (repT_56e C (fun e => LkNuis_C_56e C R e ∨ e = C.η₀) fun _ _ _ => True) C.η₀ :=
    hypC_repT_56e h.eig (Or.inr rfl)
  have hcond : ∀ η, (LkNuis_C_56e C R η ∨ η = C.η₀) → LkBase_56e X C η ∧ NuisCondEigen C η := by
    rintro η (hη | rfl)
    · exact ⟨hη.baseB, hη.condEigen h⟩
    · exact h.base_self
  have hb : LkB E (repT_56e C (fun e => LkNuis_C_56e C R e ∨ e = C.η₀) fun _ _ _ => True) :=
    lkB_of_cov_within hX (fun ηs hs => (h.unif_at (hcond ηs hs.2.2.2.2).1 (hcond ηs hs.2.2.2.2).2).1)
      (fun ηs hs => (h.unif_at (hcond ηs hs.2.2.2.2).1 (hcond ηs hs.2.2.2.2).2).2)
      (fun η hη T hT => c5_of_cov_eigen hX (hcond _ (Or.inr rfl)).2 (hcond η hη.2.2.2.2).2 _ hH0 hη T hT)
  refine ⟨fun η hη => ?_, fun ηs hs η hη => ⟨hb ηs η (hH _ hs) (hH _ hη), fun T hT => ?_⟩⟩
  · have hc := hη.condEigen h
    have h3 := c3_of_cov_eigen hX hc
    have h4 := c4_of_cov_eigen hX hc _ (hH η hη)
    have hu := h.unifScore hη.baseB hc
    refine ⟨c1_of_cov_eigen hX h0 hc _ (hH η hη), c2_of_cov_eigen hX hc _ (hH η hη), h3, h4.1, h4.2, ?_,
      (h.unif_at hη.baseB hc).2⟩
    rintro η' (rfl | he)
    · exact hu
    · rw [mem_singleton_iff] at he; subst he
      exact fun T ε hε => h3.1 _ (hu T ε hε)
  · have hT' := c5_of_cov_eigen hX (hs.condEigen h) (hη.condEigen h) _ (hH _ hs) (hH _ hη) T hT
    exact ⟨hT', c5_attains_of_cov_eigen hX h0 (hη.condEigen h) _ (hH _ hη) hT'⟩

/-- **The nuisance remainder vanishes pointwise** ((c1)–(c4) at `η`): `{Lₙ(u,η) - Lₙ(0,η)} - {Lₙ(u,η₀) - Lₙ(0,η₀)} → 0`
in `P₀`-probability. -/
theorem nuisPt_56e (h : LkLoc_56e C R V) (hC : ∀ η ∈ H, LkNuis_C_56e C R η) : R53n.CovNuisProbPt_53n C H := by
  intro u η hη
  set E := C.toExper with hE
  obtain ⟨c1, c2, c3, c4, -, -, -⟩ := (thm_lk_main_bc_56e h).1 η (hC η hη)
  have ha := (thm_lk_main_ab_56e h).1
  have x1 : AsymptoticStats.ConvP (Pb E E.η₀) _ :=
    AsymptoticStats.ConvP.of_contig (c4 (fun _ => u) ⟨‖u‖, fun _ => le_rfl⟩) c3.2
  have x0 : AsymptoticStats.ConvP (Pb E E.η₀) _ := ha (fun _ => u) ⟨‖u‖, fun _ => le_rfl⟩
  have hq : Tendsto (fun n => quad (E.Γ n E.η₀) u / 2 - quad (E.Γ n η) u / 2) atTop (𝓝 0) := by
    have e : (fun n => quad (E.Γ n E.η₀) u / 2 - quad (E.Γ n η) u / 2) =
        fun n => -(∑ i, ∑ j, u i * ((E.Γ n η i j - E.Γ n E.η₀ i j) * u j)) / 2 := by
      funext n
      simp only [quad, dotProduct, mulVec, Finset.mul_sum, sub_mul, mul_sub, Finset.sum_sub_distrib]
      ring
    rw [e]
    have : Tendsto (fun n => ∑ i, ∑ j, u i * ((E.Γ n η i j - E.Γ n E.η₀ i j) * u j)) atTop
        (𝓝 (∑ i, ∑ j, u i * ((0 : ℝ) * u j))) :=
      tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ((c1 i j).mul_const _).const_mul _
    simpa using (this.neg).div_const 2
  intro ε hε
  set K := (q : ℝ) * ‖u‖ + 1 with hK
  have hK0 : 0 < K := by positivity
  have h4 : 0 < ε / 4 := by positivity
  have hsum := ((x1 _ h4).add (x0 _ h4)).add (c2 (ε / 4 / K) (by positivity))
  simp only [add_zero] at hsum
  refine tendsto_zero_of_le' hsum ?_
  filter_upwards [Metric.tendsto_nhds.1 hq _ h4] with n hn
  rw [Real.dist_eq, sub_zero] at hn
  refine (measure_mono fun y hy => ?_).trans
    ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl))
  by_contra hcon
  simp only [mem_union, mem_ofPred_eq, not_or, not_le] at hcon
  obtain ⟨⟨a1, a0⟩, a2⟩ := hcon
  rw [abs_of_nonneg (norm_nonneg _), lt_div_iff₀ hK0] at a2
  have a3 : |u ⬝ᵥ (E.Z n η y - E.Z n E.η₀ y)| ≤ K * ‖E.Z n η y - E.Z n E.η₀ y‖ := by
    have b1 : |u ⬝ᵥ (E.Z n η y - E.Z n E.η₀ y)| ≤ ∑ _i : Fin q, ‖u‖ * ‖E.Z n η y - E.Z n E.η₀ y‖ := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [abs_mul]
      exact mul_le_mul (norm_le_pi_norm u i) (norm_le_pi_norm (E.Z n η y - E.Z n E.η₀ y) i) (abs_nonneg _) (norm_nonneg _)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at b1
    rw [hK]; nlinarith [norm_nonneg (E.Z n η y - E.Z n E.η₀ y)]
  have hy' : ε ≤ |nuisRem E n u η y| := hy
  have key : nuisRem E n u η y =
      (E.L n u η y - E.L n 0 η y - (u ⬝ᵥ E.Z n η y - quad (E.Γ n η) u / 2)) -
      (E.L n u E.η₀ y - E.L n 0 E.η₀ y - (u ⬝ᵥ E.Z n E.η₀ y - quad (E.Γ n E.η₀) u / 2)) +
      u ⬝ᵥ (E.Z n η y - E.Z n E.η₀ y) + (quad (E.Γ n E.η₀) u / 2 - quad (E.Γ n η) u / 2) := by
    rw [dotProduct_sub]; simp only [nuisRem]; ring
  rw [key] at hy'
  have t1 := abs_add_le ((E.L n u η y - E.L n 0 η y - (u ⬝ᵥ E.Z n η y - quad (E.Γ n η) u / 2)) -
      (E.L n u E.η₀ y - E.L n 0 E.η₀ y - (u ⬝ᵥ E.Z n E.η₀ y - quad (E.Γ n E.η₀) u / 2)) +
      u ⬝ᵥ (E.Z n η y - E.Z n E.η₀ y)) (quad (E.Γ n E.η₀) u / 2 - quad (E.Γ n η) u / 2)
  have t2 := abs_add_le ((E.L n u η y - E.L n 0 η y - (u ⬝ᵥ E.Z n η y - quad (E.Γ n η) u / 2)) -
      (E.L n u E.η₀ y - E.L n 0 E.η₀ y - (u ⬝ᵥ E.Z n E.η₀ y - quad (E.Γ n E.η₀) u / 2)))
      (u ⬝ᵥ (E.Z n η y - E.Z n E.η₀ y))
  have t3 := abs_sub (E.L n u η y - E.L n 0 η y - (u ⬝ᵥ E.Z n η y - quad (E.Γ n η) u / 2))
      (E.L n u E.η₀ y - E.L n 0 E.η₀ y - (u ⬝ᵥ E.Z n E.η₀ y - quad (E.Γ n E.η₀) u / 2))
  have a1' : |E.L n u η y - E.L n 0 η y - (u ⬝ᵥ E.Z n η y - quad (E.Γ n η) u / 2)| < ε / 4 := a1
  have a0' : |E.L n u E.η₀ y - E.L n 0 E.η₀ y - (u ⬝ᵥ E.Z n E.η₀ y - quad (E.Γ n E.η₀) u / 2)| < ε / 4 := a0
  have a2' : ‖E.Z n η y - E.Z n E.η₀ y‖ * K < ε / 4 := a2
  rw [mul_comm] at a2'
  linarith

section FD
variable [FiniteDimensional ℝ N]

/-- **(d3), the expansion on compacts uniformly over `H`.** -/
theorem LkAll_56e.d3 (h : LkAll_56e C R V U 𝒰 H H₁) :
    UnifQuadApproxOn (Pb C.toExper C.η₀) (fun n u η ω => C.toExper.L n u η ω - C.toExper.L n 0 η ω)
      (fun n => C.toExper.Z n C.η₀) (fun n => C.toExper.Γ n C.η₀) H := by
  have hP := h.sets
  obtain ⟨-, hη⟩ := h.loc.base_self
  have hη' : NuisCondEigen C R.η₀ := by rw [h.loc.base]; exact hη
  exact unifQuadApproxOn_of_base_rem
    (L2Rep.unifQuadApproxOn_base_L4 C.isCovExper_toExper h.loc.deriv (L2Rep.whitensAt_of_whitensCov h.loc.whitens)
      h.loc.base h.loc.localM h.loc.reg h.loc.c2 hη' (c1_56e h.loc hη'))
    (R53n.contrNuisRem_of_prob_equi_53n C hP.2.2.2.2.1 hP.2.2.2.2.2.2.1 subset_rfl hP.2.2.2.2.1.isClosed
      (nuisPt_56e h.loc fun η hη => h.nuis_at hη) h.chaosEqui h.kEqui)

variable [MeasurableSpace N] [BorelSpace N]

/-- **`thm:lk-main`(d1)–(d3) and (f) (full likelihood)**, from all the hypotheses, on `U`: (d1) for every admissible `Dₙ`
and every selection that maximises `Lₙ + Dₙ` over `Uₙ × H₁` with probability tending to one; (d2) the tails, for all
`η ∈ H`; (d3) the expansion uniformly on `{|u| ≤ T} × H`, and `sup_H|Lₙ(0,η)| = O_P(1)`; (f) the total-variation and
posterior-mean statements over `Uₙ × H₁`, and the last sentence of (f) (the hypotheses on the near region only). -/
theorem thm_lk_main_df_56e (h : LkAll_56e C R V U 𝒰 H H₁) :
    let E := C.toExper
    (∀ D : ℕ → (Fin q → ℝ) → N → ℝ, DAdm D U H → ∀ S : ∀ n, EuclideanSpace ℝ (Fin (m n)) → (Fin q → ℝ) × N,
      MaxSel (fun n u η ω => E.L n u η ω + D n u η) (Pb E E.η₀) U H₁ S →
      ConvP (Pb E E.η₀) (fun n ω => ‖(S n ω).1 - (E.Γ n E.η₀)⁻¹ *ᵥ E.Z n E.η₀ ω‖)) ∧
    (∃ c' > (0 : ℝ), ∀ ε > (0 : ℝ≥0∞), ∃ T₀ : ℝ, ∀ᶠ n in atTop,
      Pb E E.η₀ n {ω | ¬ ∀ u ∈ U n, T₀ ≤ ‖u‖ → ∀ η ∈ H, E.L n u η ω ≤ -c' * ‖u‖ ^ 2} ≤ ε) ∧
    (UnifQuadApproxOn (Pb E E.η₀) (fun n u η ω => E.L n u η ω - E.L n 0 η ω)
        (fun n => E.Z n E.η₀) (fun n => E.Γ n E.η₀) H ∧
      ∀ ε > (0 : ℝ≥0∞), ∃ M : ℝ, ∀ᶠ n in atTop, Pb E E.η₀ n {ω | ∃ η ∈ H, M < |E.L n 0 η ω|} ≤ ε) ∧
    BvMAt E U H₁ ∧
    (∀ (U' : ℕ → Set (Fin q → ℝ)) (t logdet : ℕ → ℝ), (∀ n, U n ⊆ U' n) →
      Tendsto (fun n => Pb E E.η₀ n {ω | ∃ u ∈ U' n \ U n, ∃ η ∈ H₁, -t n ≤ E.L n u η ω}) atTop (𝓝 0) →
      Tendsto (fun n => t n + logdet n) atTop atTop →
      (∀ n, MeasurableSet (U' n)) → (∀ n, MeasurableSet (U n)) →
      (∃ C : ℝ, ∀ᶠ n in atTop, volume (U' n) ≤ ENNReal.ofReal (C * Real.exp (-logdet n))) → BvMAtTV E U' H₁) := by
  intro E
  have hX := C.isCovExper_toExper
  set RT : Rep q N 0 := repT_56e C (fun e => e ∈ H) (fun n u e => u ∈ 𝒰 n ∧ e ∈ H) with hRT
  obtain ⟨c, CK, hc, hkl⟩ := h.klM_lower
  have hloc : Local E RT := local_repT_56e h.loc.eig
  have hAll : AllHyp E RT U 𝒰 H H₁ :=
    ⟨h.sets, ⟨1, 1, one_pos, Eventually.of_forall fun _ _ _ _ _ => trivial⟩,
      fun T ε hε => Eventually.of_forall fun _ _ _ _ _ _ => hε.le, hloc.2.1, hloc.2.2.1, hf5_repT_56e,
      Eventually.of_forall fun _ _ _ _ _ => trivial, ⟨0, Eventually.of_forall fun _ _ hu _ hη => ⟨hu, hη⟩⟩,
      ⟨0, Eventually.of_forall fun _ _ hu _ hη => ⟨hu, hη⟩⟩,
      ⟨c, CK, hc, hkl.mono fun n hn u hu => ⟨hn u hu _ h.sets.2.2.2.2.2.2.1, hn u hu _ h.sets.2.2.2.2.2.2.1⟩⟩,
      fun _ hη => hη⟩
  -- what `AllHyp` for `RT` on other sets gives
  have hsub : ∀ {U' 𝒰' : ℕ → Set (Fin q → ℝ)} {H' H₁' : Set N}, AllHyp E RT U' 𝒰' H' H₁' →
      H' ⊆ H ∧ ∀ᶠ n in atTop, cubeHull (U' n) ⊆ 𝒰 n := by
    intro U' 𝒰' H' H₁' hA
    have hB : H' ⊆ H := fun η hη => hA.2.2.2.2.2.2.2.2.2.2 η hη
    obtain ⟨_, hN⟩ := hA.2.2.2.2.2.2.2.1
    refine ⟨hB, ?_⟩
    filter_upwards [hN, hA.1.2.2.2.1] with n hn hn2 u hu
    exact (hn u (hn2 hu) C.η₀ hA.1.2.2.2.2.2.2.1).1
  have hd3 : LkD3 E RT := fun U' 𝒰' H' H₁' hA T ε hε =>
    tendsto_zero_of_le' (h.d3 T ε hε) (Eventually.of_forall fun n => measure_mono fun ω hω => by
      obtain ⟨u, hu, η, hη, hle⟩ := hω
      exact ⟨u, hu, η, (hsub hA).1 (hA.1.2.2.2.2.2.2.2.2.1 hη), hle⟩)
  have hklM : LkKLMat E RT C := by
    intro U' 𝒰' H' H₁' hA
    obtain ⟨hH', hU'⟩ := hsub hA
    obtain ⟨c2, C2, hc2, hK2⟩ := hA.2.2.2.2.2.2.2.2.2.1
    have hK2' : ∃ c CK : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u ∈ U' n,
        ENNReal.ofReal (c * ‖u‖ ^ 2 - CK) ≤ InformationTheory.klDiv (multivariateGaussian 0 (C.Sig n u C.η₀))
            (multivariateGaussian 0 (C.Sig n 0 C.η₀)) ∨
          ENNReal.ofReal (c * ‖u‖ ^ 2 - CK) ≤ InformationTheory.klDiv (multivariateGaussian 0 (C.Sig n 0 C.η₀))
            (multivariateGaussian 0 (C.Sig n u C.η₀)) := by
      refine ⟨c2, C2, hc2, hK2.mono fun n hn u hu => Or.inr ?_⟩
      refine ENNReal.ofReal_le_of_le_toReal ?_
      rw [C.toReal_klDiv_eq_klM n u]
      exact (hn u hu).1
    have hP := h.sets
    have h' : LkAll_56e C R V U' 𝒰 H H₁ :=
      { h with
        sets := ⟨hP.1, hP.2.1, hA.1.2.2.1, hU', hP.2.2.2.2⟩
        K := hK2' }
    obtain ⟨c3, C3, hc3, h3⟩ := h'.klM_lower
    exact ⟨c3, C3, hc3, h3.mono fun n hn u hu η hη => hn u hu η (hH' hη)⟩
  have htail : LkTailHS E RT C := fun U' 𝒰' H' H₁' hA =>
    h.tail (hsub hA).2 (hA.1.2.2.2.2.2.2.2.2.1.trans (hsub hA).1)
  have hfarC : LkFarChaos E RT C := lkFarChaos_of_lkTailHS htail
  have hd2 : LkD2 E RT := lkD2_of_cov_far hX hklM hfarC
  have hrate : LkRate E RT := lkRate_of_cov_far hX (fun η hη => (c3_of_cov_eigen hX
    ((h.nuis_at (η := η) hη.2.2.2.2).condEigen h.loc)).2) hklM hfarC
  have hnuis : LkNuisBdd E RT := lkNuisBdd_of_klZero_tailHS hX (fun U' 𝒰' H' H₁' hA => by
    obtain ⟨K, hK⟩ := h.klM_zero_le
    exact ⟨K, hK.mono fun n hn η hη => hn η ((hsub hA).1 hη)⟩) htail
  exact ⟨lkD1_of_cov hX hd3 hrate U 𝒰 H H₁ hAll, hd2 U 𝒰 H H₁ hAll, ⟨h.d3, hnuis U 𝒰 H H₁ hAll⟩,
    lkF_of_cov hX hd3 hd2 hnuis U 𝒰 H H₁ hAll, fun U' t logdet hs hfar ht hm hm' hv =>
      lkFFar_of_cov hX hd3 hd2 hnuis U' U 𝒰 H H₁ t logdet hAll hs hfar ht hm hm' hv⟩

end FD

end MLEJets.Bridge
