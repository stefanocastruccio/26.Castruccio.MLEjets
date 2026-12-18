import Mathlib
import MLEJets.Skeleton.LikThm
import MLEJets.Skeleton.Part1

/-!
# Skeleton of `supp/remlbvm.tex` and `supp/semipar.tex` (with main-text `cor:reml`, `thm:bvm`, `thm:semipar`)

Conditional verification (class 2) from the named hypotheses `LikThm`, `LikThmMeanCentred`, `LikThmMeanBvM` (`thm:lk-main`), `VerifyLemma`
(`pa-lem:verify`) and `KLComparable` (`lem:kl-main`(a)), and the scalar steps (class 1). Only the noise-free
(Part 1) branches are treated; the measurement-error and grid branches of `cor:reml`, `thm:bvm`, `thm:semipar` refer to
Theorems of Parts 2–3 (`thm:part2`, `thm:grid`) and are not formalized here.
-/

namespace GaussianLean.Skeleton.LK

open MeasureTheory Filter Topology Set Matrix

set_option linter.unusedSectionVars false
set_option linter.deprecated false

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {q : ℕ} {N : Type*}
  [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ}

/-! ## Unknown mean: `prop:reml` (= `cor:reml`, known smoothness, no noise) -/

/-- **`prop:reml`** (and `cor:reml` in the Part 1 branch), class 2: under the hypotheses of `thm:genmle`(b), the REML and
profile maximum likelihood estimators, with the nuisance fixed at `η* ∈ H` or maximized over `H`, satisfy
`Δ⁻¹(ϑ̂ - ϑ₀) = Γₙ⁻¹Zₙ(η₀) + o_P(1)` under every value `ξ` of the mean coefficients, `Zₙ` the known-mean score of the
noise `y - Mξ` (`X.noise`). Checked: `thm:lk-main`(e) needs all the hypotheses on `Uₙ = Δ⁻¹(Θ - ϑ₀)`, `H`, `H₁`, which `allHyp_of_verify` supplies for both choices of `H₁`. -/
theorem prop_reml (M : Model Ω q N d) {r₀ : ℕ} (X : MeanExt Ω q N r₀) (hLKM : LikThmMeanCentred M.E M.R X)
    (hV : VerifyLemma M) (hKL : KLComparable M)
    (hΓ : GammaLink M) (hΔ : ∀ n a, M.Δ n a = 1 / √(M.I n a a)) (hpsd : ∀ n, (M.I n).PosSemidef)
    (hJ : ∀ a, Tendsto (fun n => M.Jm n a) atTop atTop) (hel : M.Ellip) (hsc : M.ScoreA) (hinfo : InfoAss M)
    {H : Set N} (hid : IdentAss M H) (hH' : H ⊆ M.H') {ηs : N} (hηs : ηs ∈ H) :
    ∀ H₁ ∈ ({{ηs}, H} : Set (Set N)), ∀ ξ : Fin r₀ → ℝ, ∀ G ∈ ({X.LA, X.Lpr} : Set (∀ n, (Fin q → ℝ) → N → Ω n → ℝ)),
      ∀ S : ∀ n, Ω n → (Fin q → ℝ) × N, MaxSel G (fun n => X.Pξ n ξ) M.Uθ H₁ S →
      ConvP (fun n => X.Pξ n ξ)
        (fun n ω => ‖(S n ω).1 - (M.E.Γ n M.E.η₀)⁻¹ *ᵥ M.E.Z n M.E.η₀ (X.noise n ξ ω)‖) := by
  intro H₁ hH₁ ξ G hG S hS
  have hnorm := info_norming M hΓ hΔ hpsd hJ hinfo
  have hη₀ : M.E.η₀ ∈ H := hid.2.2.2.1
  have hsub : H₁ ⊆ H ∧ IsClosed H₁ ∧ H₁.Nonempty := by
    rcases hH₁ with h | h
    · rw [h]; exact ⟨singleton_subset_iff.2 hηs, isClosed_singleton, singleton_nonempty _⟩
    · rw [mem_singleton_iff.1 h]; exact ⟨subset_rfl, hid.2.1.isClosed, ⟨_, hη₀⟩⟩
  have hAll := allHyp_of_verify M hV hKL hid hH' hsub.1 hsub.2.1 hsub.2.2 hel hsc hnorm
  exact hLKM.e _ _ H H₁ hAll ξ G hG S hS

/-! ## Bernstein–von Mises: `prop:bvm` (= `thm:bvm`, known smoothness, no noise) and `rb-rem:beta` -/

/-- **`prop:bvm`** (and `thm:bvm` in the Part 1 branch), class 2: under the hypotheses of `thm:genmle`(b) the posterior
of `u` is asymptotically `N(Γₙ⁻¹Zₙ(η₀), Γₙ⁻¹)` in total variation, in probability, for the full likelihood and for the
restricted likelihood, with nuisance prior on `H₁ = {η*}` or `H`. Full likelihood here (concrete conclusion
`BvMAt`, with posterior mean; field `LikThm.f`); the restricted likelihood is `prop_bvm_reml`. -/
theorem prop_bvm [MeasurableSpace N] (M : Model Ω q N d) (hLK : LikThm M.E M.R M.O) (hV : VerifyLemma M) (hKL : KLComparable M)
    (hΓ : GammaLink M) (hΔ : ∀ n a, M.Δ n a = 1 / √(M.I n a a)) (hpsd : ∀ n, (M.I n).PosSemidef)
    (hJ : ∀ a, Tendsto (fun n => M.Jm n a) atTop atTop) (hel : M.Ellip) (hsc : M.ScoreA) (hinfo : InfoAss M)
    {H : Set N} (hid : IdentAss M H) (hH' : H ⊆ M.H') {ηs : N} (hηs : ηs ∈ H) :
    ∀ H₁ ∈ ({{ηs}, H} : Set (Set N)), BvMAt M.E M.Uθ H₁ := by
  intro H₁ hH₁
  have hnorm := info_norming M hΓ hΔ hpsd hJ hinfo
  have hη₀ : M.E.η₀ ∈ H := hid.2.2.2.1
  have hsub : H₁ ⊆ H ∧ IsClosed H₁ ∧ H₁.Nonempty := by
    rcases hH₁ with h | h
    · rw [h]; exact ⟨singleton_subset_iff.2 hηs, isClosed_singleton, singleton_nonempty _⟩
    · rw [mem_singleton_iff.1 h]; exact ⟨subset_rfl, hid.2.1.isClosed, ⟨_, hη₀⟩⟩
  exact hLK.f _ _ H H₁ (allHyp_of_verify M hV hKL hid hH' hsub.1 hsub.2.1 hsub.2.2 hel hsc hnorm)

/-- **`prop:bvm`, restricted likelihood** (the former `b = true`), class 2: under the hypotheses of `thm:genmle`(b),
for every value `ξ` of the mean coefficients, the posterior built from the REML log-likelihood `X.LA` under `Pξ` is
asymptotically `N(Γₙ⁻¹Zₙ(η₀), Γₙ⁻¹)` in total variation, with posterior mean `Γₙ⁻¹Zₙ + o_P(1)` (`BvMLik`; `Zₙ` the
known-mean score of the noise `y - Mξ`, `X.noise`), with nuisance prior on `H₁ = {η*}` or `H`; from the named hypothesis `LikThmMeanBvM`. -/
theorem prop_bvm_reml [MeasurableSpace N] (M : Model Ω q N d) {r₀ : ℕ} (X : MeanExt Ω q N r₀)
    (hLKB : LikThmMeanBvM M.E M.R X) (hV : VerifyLemma M) (hKL : KLComparable M)
    (hΓ : GammaLink M) (hΔ : ∀ n a, M.Δ n a = 1 / √(M.I n a a)) (hpsd : ∀ n, (M.I n).PosSemidef)
    (hJ : ∀ a, Tendsto (fun n => M.Jm n a) atTop atTop) (hel : M.Ellip) (hsc : M.ScoreA) (hinfo : InfoAss M)
    {H : Set N} (hid : IdentAss M H) (hH' : H ⊆ M.H') {ηs : N} (hηs : ηs ∈ H) :
    ∀ H₁ ∈ ({{ηs}, H} : Set (Set N)), ∀ ξ : Fin r₀ → ℝ,
      BvMLik (fun n => X.Pξ n ξ) X.LA (fun n ω => M.E.Z n M.E.η₀ (X.noise n ξ ω)) (fun n => M.E.Γ n M.E.η₀)
        M.Uθ H₁ := by
  intro H₁ hH₁ ξ
  have hnorm := info_norming M hΓ hΔ hpsd hJ hinfo
  have hη₀ : M.E.η₀ ∈ H := hid.2.2.2.1
  have hsub : H₁ ⊆ H ∧ IsClosed H₁ ∧ H₁.Nonempty := by
    rcases hH₁ with h | h
    · rw [h]; exact ⟨singleton_subset_iff.2 hηs, isClosed_singleton, singleton_nonempty _⟩
    · rw [mem_singleton_iff.1 h]; exact ⟨subset_rfl, hid.2.1.isClosed, ⟨_, hη₀⟩⟩
  exact hLKB.f _ _ H H₁ (allHyp_of_verify M hV hKL hid hH' hsub.1 hsub.2.1 hsub.2.2 hel hsc hnorm) ξ

/-- `rb-rem:beta`, the growth condition (class 1): if `tₙ - C log n → ∞` (e.g. `tₙ = c n(log n)^{-C'}`) and
`log det Δₙ ≥ -C log n` (every diagonal entry of the information is at most a power of `n`), then `tₙ + log det Δₙ → ∞`. -/
theorem bvm_far_growth {t logdet : ℕ → ℝ} {C : ℝ}
    (ht : Tendsto (fun n : ℕ => t n - C * Real.log n) atTop atTop)
    (hdet : ∀ᶠ n : ℕ in atTop, -(C * Real.log n) ≤ logdet n) : Tendsto (fun n => t n + logdet n) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ ht
  filter_upwards [hdet] with n hn
  linarith

/-- **`rb-rem:beta`** (Bernstein–von Mises with unknown smoothness, known mean), class 2: the last statement of
`thm:lk-main`(f) with the near region `Θ_near = Θ ∩ {|β - β₀| < C₀/L}`; its inputs are all the hypotheses on the near
region (verified in the proofs of `thm:globalmle`, `prop:qumle`, `prop:nlbeta`(c)), the far bound of `cor:far` with
`tₙ`, and the growth condition (`bvm_far_growth`); besides, `Uₙ`, `Uₙ^near` measurable with `vol(Uₙ) ≤ C/det Δₙ`
(implicit in the paper). Conclusion: the total-variation statement `BvMAtTV`. -/
theorem bvm_unknown_smoothness [MeasurableSpace N] {E : Exper Ω q N} {R : Rep q N d} {O : Opq Ω q N}
    (hLK : LikThm E R O)
    {U Unear 𝒰 : ℕ → Set (Fin q → ℝ)} {H H₁ : Set N} (hAll : AllHyp E R Unear 𝒰 H H₁) (hsub : ∀ n, Unear n ⊆ U n)
    {t logdet : ℕ → ℝ} {C : ℝ}
    (hfar : Tendsto (fun n => Pb E E.η₀ n {ω | ∃ u ∈ U n \ Unear n, ∃ η ∈ H₁, -t n ≤ E.L n u η ω}) atTop (𝓝 0))
    (ht : Tendsto (fun n : ℕ => t n - C * Real.log n) atTop atTop)
    (hdet : ∀ᶠ n : ℕ in atTop, -(C * Real.log n) ≤ logdet n)
    (hUm : ∀ n, MeasurableSet (U n)) (hUnm : ∀ n, MeasurableSet (Unear n))
    (hvol : ∃ C' : ℝ, ∀ᶠ n in atTop, volume (U n) ≤ ENNReal.ofReal (C' * Real.exp (-logdet n))) :
    BvMAtTV E U H₁ :=
  hLK.f_far U Unear 𝒰 H H₁ t logdet hAll hsub hfar (bvm_far_growth ht hdet) hUm hUnm hvol

/-! ## `prop:qureml`: REML and profile likelihood with unknown smoothness -/

/-- The far bound for the profile likelihood (class 1): if the restricted log-likelihood ratio is below `-κₙ/2` on the
far region with probability `→ 1` (`prop:far` + `lem:far-contrast`) and the profile one differs from it by `Dₙ` with
`|Dₙ| ≤ bₙ` (`bₙ = C r₀ log n`), `κₙ/2 - bₙ → ∞`, then `P(∃ far point with L^prof ≥ -M) → 0` for every `M`. -/
theorem far_of_perturbed {P : ∀ n, Measure (Ω n)} {LA Lpr : ∀ n, (Fin q → ℝ) → N → Ω n → ℝ}
    {D : ℕ → (Fin q → ℝ) → N → ℝ} {U Unear : ℕ → Set (Fin q → ℝ)} {H₁ : Set N} {κ b : ℕ → ℝ}
    (hLA : Tendsto (fun n => P n {ω | ∃ u ∈ U n \ Unear n, ∃ η ∈ H₁, -(κ n / 2) ≤ LA n u η ω}) atTop (𝓝 0))
    (hpr : ∀ n u η ω, Lpr n u η ω = LA n u η ω + D n u η) (hD : ∀ n u η, |D n u η| ≤ b n)
    (hκb : Tendsto (fun n => κ n / 2 - b n) atTop atTop) :
    ∀ M : ℝ, Tendsto (fun n => P n {ω | ∃ u ∈ U n \ Unear n, ∃ η ∈ H₁, -M ≤ Lpr n u η ω}) atTop (𝓝 0) := by
  intro M
  refine tendsto_zero_of_le' hLA ?_
  filter_upwards [hκb.eventually_ge_atTop M] with n hn
  apply measure_mono
  rintro ω ⟨u, hu, η, hη, hge⟩
  refine ⟨u, hu, η, hη, ?_⟩
  rw [hpr] at hge
  have := (abs_le.1 (hD n u η)).2
  linarith

/-- **`prop:qureml`** (unknown smoothness; generic form), class 2: let all the hypotheses hold on the near region, let
`G` be the restricted or profile log-likelihood ratio (relative to the truth) with `P(∃ far point with G ≥ -M) → 0` for
every `M` (`far_of_perturbed`, `cor:far`, `lem:far-contrast`), and `G` bounded below in probability at a near feasible
point (contiguity of the laws of the contrasts, `thm:lk-main`(c3), and `profile ≥ full` at the true mean). Then every
maximizer over `Uₙ × H₁` satisfies the expansion under every `ξ` (`thm:lk-main`(e) on the near region). -/
theorem prop_qureml {E : Exper Ω q N} {R : Rep q N d} {r₀ : ℕ} {X : MeanExt Ω q N r₀} (hLKM : LikThmMeanCentred E R X)
    {U Unear 𝒰 : ℕ → Set (Fin q → ℝ)} {H H₁ : Set N} (hAll : AllHyp E R Unear 𝒰 H H₁) (hsub : ∀ n, Unear n ⊆ U n)
    (ξ : Fin r₀ → ℝ) {G : ∀ n, (Fin q → ℝ) → N → Ω n → ℝ} (hG : G ∈ ({X.LA, X.Lpr} : Set _))
    (hfar : ∀ M : ℝ, Tendsto (fun n => X.Pξ n ξ {ω | ∃ u ∈ U n \ Unear n, ∃ η ∈ H₁, -M ≤ G n u η ω}) atTop (𝓝 0))
    (x₀ : (Fin q → ℝ) × N) (hx₀ : ∀ᶠ n in atTop, x₀.1 ∈ Unear n) (hx₀H : x₀.2 ∈ H₁)
    (hfeas : BddBelowP (fun n => X.Pξ n ξ) (fun n ω => G n x₀.1 x₀.2 ω))
    {S : ∀ n, Ω n → (Fin q → ℝ) × N} (hS : MaxSel G (fun n => X.Pξ n ξ) U H₁ S) :
    ConvP (fun n => X.Pξ n ξ) (fun n ω => ‖(S n ω).1 - (E.Γ n E.η₀)⁻¹ *ᵥ E.Z n E.η₀ (X.noise n ξ ω)‖) := by
  have hin := localize x₀ hx₀ hx₀H hsub hfar hfeas hS
  exact hLKM.e _ _ H H₁ hAll ξ G hG S (hS.restrict hsub hin)

/-! ## `sec:semipar`: only the jet needs to be modeled -/

/-- **`lem:semiaug`, ellipticity of the augmented family** (class 1): if `1 + h ≥ c` and `|h| ≤ C`, then
`1 + t h ≥ min{1,c}` for `t ∈ [0,1]` and `1 + t h ≥ min{1,c} - δC` for `t ∈ (-δ, 1+δ)`. -/
theorem semiaug_ellip {h c C δ t : ℝ} (hc : c ≤ 1 + h) (hC : |h| ≤ C) (hδ : 0 ≤ δ) :
    (t ∈ Icc (0 : ℝ) 1 → min 1 c ≤ 1 + t * h) ∧ (t ∈ Ioo (-δ) (1 + δ) → min 1 c - δ * C ≤ 1 + t * h) := by
  have key : ∀ s ∈ Icc (0 : ℝ) 1, min 1 c ≤ 1 + s * h := by
    rintro s ⟨hs0, hs1⟩
    have : 1 + s * h = (1 - s) * 1 + s * (1 + h) := by ring
    rw [this]
    have h1 : (1 - s) * min 1 c ≤ (1 - s) * 1 := mul_le_mul_of_nonneg_left (min_le_left _ _) (by linarith)
    have h2 : s * min 1 c ≤ s * (1 + h) := mul_le_mul_of_nonneg_left ((min_le_right _ _).trans hc) hs0
    linarith
  refine ⟨key t, fun ht => ?_⟩
  obtain ⟨ht0, ht1⟩ := ht
  have hh := abs_le.1 hC
  rcases le_or_gt t 0 with h0 | h0
  · have := key 0 ⟨le_rfl, zero_le_one⟩
    have : -δ * C ≤ t * h := by
      have : |t * h| ≤ δ * C := by
        rw [abs_mul]; exact mul_le_mul (by rw [abs_of_nonpos h0]; linarith) hC (abs_nonneg _) hδ
      linarith [(abs_le.1 this).1]
    have := key 0 ⟨le_rfl, zero_le_one⟩
    simp at this
    nlinarith
  · rcases le_or_gt t 1 with h1 | h1
    · have := key t ⟨h0.le, h1⟩
      have : 0 ≤ δ * C := mul_nonneg hδ ((abs_nonneg h).trans hC)
      linarith
    · have := key 1 ⟨zero_le_one, le_rfl⟩
      have : |(t - 1) * h| ≤ δ * C := by
        rw [abs_mul, abs_of_pos (by linarith)]
        exact mul_le_mul (by linarith) hC (abs_nonneg _) hδ
      have := (abs_le.1 this).1
      nlinarith

/-- The nuisance set of the augmented family, `H × [0,1]`: compact and convex, containing the truth `(η₀,1)`, the slice
`(η*,0)` and the closed nonempty slice `H × {0}` (class 1; the facts used in the verification of `sec:semipar`). -/
theorem semipar_sets {H : Set N} (hH : IsCompact H) (hHc : Convex ℝ H) {η₀ ηs : N} (hη₀ : η₀ ∈ H) (hηs : ηs ∈ H) :
    IsCompact (H ×ˢ Icc (0 : ℝ) 1) ∧ Convex ℝ (H ×ˢ Icc (0 : ℝ) 1) ∧ (η₀, (1 : ℝ)) ∈ H ×ˢ Icc (0 : ℝ) 1 ∧
    (ηs, (0 : ℝ)) ∈ H ×ˢ Icc (0 : ℝ) 1 ∧ H ×ˢ ({0} : Set ℝ) ⊆ H ×ˢ Icc (0 : ℝ) 1 ∧
    IsClosed (H ×ˢ ({0} : Set ℝ)) ∧ (H ×ˢ ({0} : Set ℝ)).Nonempty := by
  refine ⟨hH.prod isCompact_Icc, hHc.prod (convex_Icc 0 1), ⟨hη₀, by simp⟩, ⟨hηs, by simp⟩, ?_,
    hH.isClosed.prod isClosed_singleton, ⟨(η₀, 0), hη₀, rfl⟩⟩
  exact prod_mono subset_rfl (singleton_subset_iff.2 ⟨le_rfl, zero_le_one⟩)

/-- **`thm:semipar`** (Only the jet needs to be modeled; Part 1 branch, smoothness known), class 2. The augmented family
`f_{ϑ,η}(1 + t h⋆)` is an experiment `E` with nuisance `(η,t) ∈ N × ℝ` and truth `(η₀,1)`; its hypotheses (`lem:semiaug`
+ `pa-lem:verify` for it, with `ass:info`/`ass:ident` for `ϑ ↦ f_{ϑ,η₀}(1+h⋆)`) are the inputs `hrest` on `H × [0,1]`.
Conclusions, under the truth:
(a) `Γₙ` and the score of the working family at `(ϑ₀,η*)` (= augmented at `(η*,0)`) agree to first order with those of the
true model; LAN at the truth;
(c) every maximizer of the working likelihood with the nuisance fixed at `η*` or maximized over `H` (`H₁ = {(η*,0)}` or
`H × {0}`, which does **not** contain the true nuisance `(η₀,1)`) satisfies `û = Γₙ⁻¹Z⋆ + o_P(1)`; the one-step estimator
with the nuisance at `(η*,0)`; the posterior of the working family ((b) is the LAN bound, `LamAt`).
Checked: `H × [0,1]` is compact convex with nonempty relative interior (input `hint`) and contains the truth and the
slices (`semipar_sets`); (d1), (b) and (f) allow `H₁ ∌ η₀`. -/
theorem semipar [MeasurableSpace N] {E : Exper Ω q (N × ℝ)} {R : Rep q (N × ℝ) d} {O : Opq Ω q (N × ℝ)}
    (hLK : LikThm E R O)
    {H : Set N} {η₀ ηs : N} (hE₀ : E.η₀ = (η₀, 1)) (hH : IsCompact H) (hHc : Convex ℝ H) (hη₀ : η₀ ∈ H)
    (hηs : ηs ∈ H) (hint : (intrinsicInterior ℝ (H ×ˢ Icc (0 : ℝ) 1)).Nonempty)
    {U 𝒰 : ℕ → Set (Fin q → ℝ)}
    (hUsets : (∀ n, Convex ℝ (𝒰 n)) ∧ (∀ T, ∀ᶠ n in atTop, Metric.closedBall 0 T ⊆ 𝒰 n) ∧
      (∀ T, ∀ᶠ n in atTop, Metric.closedBall 0 T ⊆ U n) ∧ (∀ᶠ n in atTop, cubeHull (U n) ⊆ 𝒰 n))
    (hrest : HF1 R 𝒰 (H ×ˢ Icc 0 1) ∧ HF2 R (H ×ˢ Icc 0 1) ∧ HF3 R ∧ HF4 R (fun n => E.Γ n E.η₀) ∧ HF5 R ∧
      HE R 𝒰 (H ×ˢ Icc 0 1) ∧ HN1 R 𝒰 (H ×ˢ Icc 0 1) ∧ HN2 R 𝒰 (H ×ˢ Icc 0 1) ∧ HK R U ∧ HB R (H ×ˢ Icc 0 1)) :
    ((∀ i j, Tendsto (fun n => E.Γ n (ηs, 0) i j - E.Γ n E.η₀ i j) atTop (𝓝 0)) ∧
      ConvP (Pb E E.η₀) (fun n ω => ‖E.Z n (ηs, 0) ω - E.Z n E.η₀ ω‖) ∧ LANAt E E.η₀) ∧
    (∀ H₁ ∈ ({{(ηs, 0)}, H ×ˢ {0}} : Set (Set (N × ℝ))), ∀ S : ∀ n, Ω n → (Fin q → ℝ) × (N × ℝ),
      MaxSel E.L (Pb E E.η₀) U H₁ S →
      ConvP (Pb E E.η₀) (fun n ω => ‖(S n ω).1 - (E.Γ n E.η₀)⁻¹ *ᵥ E.Z n E.η₀ ω‖)) ∧
    (∀ T : ∀ n, Ω n → Fin q → ℝ, BddP (Pb E E.η₀) (fun n ω => ‖T n ω‖) →
      ∀ Ihat : ∀ n, Ω n → Matrix (Fin q) (Fin q) ℝ,
      (∀ i j, ConvP (Pb E E.η₀) (fun n ω => Ihat n ω i j - E.I n (T n ω) (ηs, 0) i j)) →
      ExpandsUnder E (oneStepEst E.sc Ihat T (ηs, 0)) E.η₀ E.η₀) ∧
    (∀ H₁ ∈ ({{(ηs, 0)}, H ×ˢ {0}} : Set (Set (N × ℝ))), BvMAt E U H₁) := by
  obtain ⟨hcpt, hcvx, htruth, hslice, hsub0, hcl0, hne0⟩ := semipar_sets hH hHc hη₀ hηs
  obtain ⟨h1, h2, h3, h4, h5, hE, hN1, hN2, hK, hB⟩ := hrest
  have hAll : ∀ H₁ : Set (N × ℝ), H₁ ⊆ H ×ˢ Icc 0 1 → IsClosed H₁ → H₁.Nonempty →
      AllHyp E R U 𝒰 (H ×ˢ Icc 0 1) H₁ := by
    intro H₁ hs hc hn
    refine ⟨⟨hUsets.1, hUsets.2.1, hUsets.2.2.1, hUsets.2.2.2, hcpt, hcvx, ?_, hint, hs, hc, hn⟩,
      h1, h2, h3, h4, h5, hE, hN1, hN2, hK, hB⟩
    rw [hE₀]; exact htruth
  have hH₁ : ∀ H₁ ∈ ({{(ηs, 0)}, H ×ˢ {0}} : Set (Set (N × ℝ))),
      H₁ ⊆ H ×ˢ Icc 0 1 ∧ IsClosed H₁ ∧ H₁.Nonempty := by
    intro H₁ h
    rcases h with h | h
    · rw [h]; exact ⟨singleton_subset_iff.2 hslice, isClosed_singleton, singleton_nonempty _⟩
    · rw [mem_singleton_iff.1 h]; exact ⟨hsub0, hcl0, hne0⟩
  have hAll0 := hAll _ (singleton_subset_iff.2 hslice) isClosed_singleton (singleton_nonempty _)
  have hcs : HypC E R (ηs, 0) := hAll0.hypC hslice
  have hct : HypC E R E.η₀ := hAll0.hypC (by rw [hE₀]; exact htruth)
  refine ⟨⟨hLK.c1 _ hcs, hLK.c2 _ hcs, (hLK.a hct.1).1⟩, fun H₁ h S hS => ?_, fun T hT Ihat hI => ?_, fun H₁ h => ?_⟩
  · obtain ⟨hs, hc, hn⟩ := hH₁ H₁ h
    exact hLK.d1 _ _ _ H₁ (hAll H₁ hs hc hn) (fun _ _ _ => 0) (dAdm_zero _ _) S (by simpa using hS)
  · exact hLK.b _ _ hcs hct T hT Ihat hI
  · obtain ⟨hs, hc, hn⟩ := hH₁ H₁ h
    exact hLK.f _ _ _ H₁ (hAll H₁ hs hc hn)

end GaussianLean.Skeleton.LK
