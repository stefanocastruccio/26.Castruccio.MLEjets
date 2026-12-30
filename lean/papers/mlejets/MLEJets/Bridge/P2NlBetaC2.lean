import MLEJets.Bridge.P2NearAllHyp

/-!
# Part 2, `prop:nlbeta`(c) with the near and far hypotheses at `C₀ = 2` only

Paper: `supp/part2.tex`, proofs of `prop:nlbeta`(c) (lines 594–629): the near region is verified for a fixed
`C₀ ≥ 2` ("Fix `C₀ ≥ 2`", l. 596, `κₙ = 4C₀/L`, l. 598) and the far region uses "(U1) for `C₀ = 2`" (l. 627), so the
proof of (c) only needs both regions at `C₀ = 2`. The skeleton's `P2_prop_nlbeta_c` quantifies its near hypothesis
over every `C₀ ≥ 2` with the model fixed, which is stronger than the paper when the envelopes of the model depend on
`C₀` (`e_n = (1+|ω|)^{4C₀/L}`). This file gives the variant with both hypotheses at `C₀ = 2`.

* `P2HypNlBetaNear2`, `P2HypCorFarNoise2`: the near and far hypotheses at `C₀ = 2`;
* `P2HypNlBetaNear.at2`, `P2HypCorFarNoise.at2`: they follow from the all-`C₀` forms;
* **`P2_prop_nlbeta_c_two`**: `prop:nlbeta`(c) from the `C₀ = 2` hypotheses (same proof as `P2_prop_nlbeta_c`);
* **`P2Design.hypNlBetaNear2_singleton`**, **`P2Design.nlbeta_c2_singleton`**: the `H = H₁ = {η₀}` reductions.
-/

namespace GaussianLean.Skeleton

open MeasureTheory Filter Topology

variable {q r : ℕ} {M : P2Model q r}

/-- **The near-region hypothesis of `prop:nlbeta` at `C₀ = 2`**: all the hypotheses of `thm:lk-main` on
`𝒰ₙ = P2near(4, calU)`, `Uₙ = P2near(2, U)`, for every closed nonempty `H₁ ⊆ H`. -/
def P2HypNlBetaNear2 (D : P2Design M) (nobs : ℕ → ℝ) (iβ : Fin q) (Lh : ℕ → ℝ) (U calU : ℕ → Set (P2Vec q))
    (H : Set (P2Vec r)) : Prop :=
  D.nlbeta → (D.fill ∨ D.locregBeta) → ∀ H1 ⊆ H, IsClosed H1 → H1.Nonempty →
    M.AllHyp nobs (P2near M iβ Lh (2 * 2) calU) (P2near M iβ Lh 2 U) H H1

/-- **`cor:far`(c) at `C₀ = 2`**. -/
def P2HypCorFarNoise2 (D : P2Design M) (iβ : Fin q) (Lh : ℕ → ℝ) (U : ℕ → Set (P2Vec q)) (H : Set (P2Vec r)) :
    Prop :=
  D.nlbeta → (D.fill ∨ D.locregBeta) → P2FarBound M (P2far M iβ Lh 2 U H)

lemma P2HypNlBetaNear.at2 {D : P2Design M} {nobs : ℕ → ℝ} {iβ : Fin q} {Lh : ℕ → ℝ} {U calU : ℕ → Set (P2Vec q)}
    {H : Set (P2Vec r)} (h : P2HypNlBetaNear D nobs iβ Lh U calU H) : P2HypNlBetaNear2 D nobs iβ Lh U calU H :=
  fun hb hdes => h hb hdes 2 le_rfl

lemma P2HypCorFarNoise.at2 {D : P2Design M} {iβ : Fin q} {Lh : ℕ → ℝ} {U : ℕ → Set (P2Vec q)}
    {H : Set (P2Vec r)} (h : P2HypCorFarNoise D iβ Lh U H) : P2HypCorFarNoise2 D iβ Lh U H :=
  fun hb hdes => h hb hdes 2 le_rfl

/-- **`prop:nlbeta`(c) from the near and far regions at `C₀ = 2`** (`supp/part2.tex` l. 627: "(U1) for `C₀ = 2`"):
every maximizer over `Θ×H₁×S` satisfies `Δₙ⁻¹(ϑ̂ - ϑ₀) = Γₙ⁻¹Zₙ(η₀) + o_P(1)`. Named hypotheses:
`P2HypCorFarNoise2`, `P2HypNlBetaNear2`, `P2HypLeCam1`, `P2LkMain`(c),(d1). -/
theorem P2_prop_nlbeta_c_two (D : P2Design M) (nobs : ℕ → ℝ) (tool : P2LkMain M nobs) (iβ : Fin q)
    (Lh : ℕ → ℝ) (U calU : ℕ → Set (P2Vec q)) (H H1 : Set (P2Vec r)) (ηc : P2Vec r)
    (hfar : P2HypCorFarNoise2 D iβ Lh U H) (hnear : P2HypNlBetaNear2 D nobs iβ Lh U calU H)
    (hlecam : P2HypLeCam1 M ηc) (hb : D.nlbeta) (hdes : D.fill ∨ D.locregBeta)
    (hH1 : H1 ⊆ H) (hcl : IsClosed H1) (hηc : ηc ∈ H1) :
    ∀ uh eh, M.IsMax M.L U H1 uh eh → M.Expand uh M.η0 := by
  intro uh eh hmax
  have hall := hnear hb hdes H1 hH1 hcl ⟨ηc, hηc⟩
  have hfb := hfar hb hdes
  have hcmp : P2LowerTight (M.QM M.η0) (fun n ω => M.L n 0 ηc ω) :=
    hlecam (tool.c ηc (M.hypC_of_allHyp hall (hH1 hηc))).2.2.1
  have hcov : ∀ n, ∀ u ∈ U n, u ∉ P2near M iβ Lh 2 U n → ∀ η ∈ H1, (u, η) ∈ P2far M iβ Lh 2 U H n := by
    intro n u hu hnu η hη
    refine ⟨hu, ?_, hH1 hη⟩
    by_contra hc
    exact hnu ⟨hu, lt_of_not_ge hc⟩
  have h0 : ∀ᶠ n in atTop, (0 : P2Vec q) ∈ U n := by
    filter_upwards [hall.1.U_ball 0] with n hn
    exact (hn (Metric.mem_closedBall_self le_rfl)).1
  have hin := M.max_in_near hcov h0 hηc (by intro K; exact hfb K) hcmp (M.isAsMax_of_max hmax)
  have hsubn : ∀ n, P2near M iβ Lh 2 U n ⊆ U n := fun n u hu => hu.1
  have hnearmax := M.isAsMax_near hsubn (M.isAsMax_of_max hmax) hin
  exact tool.d1 _ _ _ _ hall uh eh hnearmax

namespace P2Design

variable (D : P2Design M)

/-- **`P2HypNlBetaNear2` on `H = {η₀}`**: as `hypNlBetaNear_singleton`, with (F1), (E), (N) on `P2near(4, calU)`
and (K) on `P2near(2, U)` only. -/
theorem hypNlBetaNear2_singleton (nobs : ℕ → ℝ) (iβ : Fin q) {Lh : ℕ → ℝ} {U calU : ℕ → Set (P2Vec q)}
    (hloc : D.HypNlBetaLocal nobs {M.η0}) (hL : ∀ᶠ n in atTop, 0 < Lh n)
    (hΔL : Tendsto (fun n => M.Δ n iβ * Lh n) atTop (𝓝 0))
    (hconv : ∀ n, Convex ℝ (calU n)) (hcalU : ∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : P2Vec q) T ⊆ calU n)
    (hU : ∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : P2Vec q) T ⊆ U n)
    (hcub : ∀ᶠ n in atTop, P2cubeHull (U n) ⊆ calU n)
    (hrest : D.nlbeta → (D.fill ∨ D.locregBeta) →
      M.HypF1 (P2near M iβ Lh (2 * 2) calU) {M.η0} ∧ M.HypE (P2near M iβ Lh (2 * 2) calU) {M.η0} ∧
      M.HypN (P2near M iβ Lh (2 * 2) calU) {M.η0} ∧ M.HypK (P2near M iβ Lh 2 U)) :
    P2HypNlBetaNear2 D nobs iβ Lh U calU {M.η0} := by
  intro hb hdes H1 hH1 hcl hne
  obtain ⟨⟨hF2, hF3, hF4, -⟩, h5, hC⟩ := hloc hb hdes
  have hB := (hC M.η0 rfl).2.2.2.2
  obtain ⟨hF1, hE, hN, hK⟩ := hrest hb hdes
  have hH1' : H1 = {M.η0} := (Set.Nonempty.subset_singleton_iff hne).1 hH1
  subst hH1'
  exact ⟨M.hypP_near iβ hL hΔL (by norm_num : (0 : ℝ) < 2) hconv hcalU hU hcub, hF1, hF2, hF3, hF4, h5, hE, hN,
    hK, fun η hη => by rw [Set.mem_singleton_iff.1 hη]; exact hB⟩

/-- **`prop:nlbeta`(c) on `H = H₁ = {η₀}` from the regions at `C₀ = 2`** (Le Cam's lemma discharged). -/
theorem nlbeta_c2_singleton (nobs : ℕ → ℝ) (tool : P2LkMain M nobs) (iβ : Fin q) (Lh : ℕ → ℝ)
    (U calU : ℕ → Set (P2Vec q)) (hfar : P2HypCorFarNoise2 D iβ Lh U {M.η0})
    (hnear : P2HypNlBetaNear2 D nobs iβ Lh U calU {M.η0}) (hb : D.nlbeta) (hdes : D.fill ∨ D.locregBeta) :
    ∀ uh eh, M.IsMax M.L U {M.η0} uh eh → M.Expand uh M.η0 :=
  P2_prop_nlbeta_c_two D nobs tool iβ Lh U calU {M.η0} {M.η0} M.η0 hfar hnear (M.hypLeCam1_base) hb hdes
    subset_rfl isClosed_singleton rfl

end P2Design

end GaussianLean.Skeleton
