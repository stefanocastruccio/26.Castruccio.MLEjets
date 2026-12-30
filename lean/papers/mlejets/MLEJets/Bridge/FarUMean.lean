import MLEJets.Bridge.ConcreteMean
import MLEJets.Bridge.FarU

/-!
# `thm:far-U`(c) on the concrete Gaussian experiment with an unknown mean

`supp/tool_far.tex`, Theorem `thm:far-U`(c) (REML and profile likelihood with unknown smoothness), used by
`prop:qureml` (`supp/part1.tex`). `MLEJets.Bridge.far_U_c` had three named inputs beyond (U1): the far bound for the
restricted/profile criterion, the lower bound in probability at a near feasible point, and `hdadm`. Here, on the
concrete experiment `D.C.toExper` with the construction `F.toRep D.C 𝒰 H` (paper's hypotheses in finite form,
`FinHyps`), the last two are derived, and the far bound for the profile likelihood is reduced to that of the
restricted one:

* `abs_Dpr_le_of_eig` (deterministic): if the eigenvalues of `Σₙ(u,η)` and `Σₙ(0,η₀)` lie in `[a, b]`, then
  `|Dprₙ(u,η)| ≤ (r₀/2) log(b/a)` (`log_det_congr_inv_sub_mem` with the bracket `(a/b)Σ₀ ≤ Σ ≤ (b/a)Σ₀`). With
  `a = n^{-C}`, `b = n^C` this is the paper's `|Dₙ| ≤ C r₀ log n`.
* `pξ_far_LA_le`: transport of the far bound of the contrasts, `Pξ(∃ θ ∈ A, LA(θ) ≥ -t) ≤ farDensProb Σᴬ A t`, for
  every `ξ` (the law of `Aᵀy` is `N(0, AᵀΣ₀A)` whatever `ξ`). `farDensProb Σᴬ` is the density form of the conclusion of
  `lem:far-contrast` + `prop:far` (`GaussianLean.lem_far_contrast`).
* `bddBelowP_LA_feas`: REML log-likelihood ratio at `(0, η₁)`, `η₁ ∈ H₁`, bounded below in `Pξ`-probability
  (contiguity of the contrast laws = image of (c3), `Contig.map`; Markov `pb_logLik_lt_le`).
* `bddBelowP_Lpr_feas`: the same for the profile one, **via `Lpr = LA + Dpr` and `|Dpr(0,η₁)| ≤ C` from (F1)**
  (`dAdm_Dpr_toRep`). The paper's proof of `thm:far-U`(c) instead says "the profile log-likelihood ratio is at least
  the full one at the true mean"; that inequality is false (`MLEJets.ProfileFullCounter.profile_lt_full`), it misses
  the term `-½χ²_{r₀}`; the conclusion is unaffected, by the argument formalized here.
* `far_U_c_concrete`: `thm:far-U`(c) with only the far bound of the contrasts (`hD`) and the eigenvalue bracket on the
  far set (`heig`, `heig0`, `hκ`) as inputs, i.e. exactly the paper's hypotheses of (c) besides (U1)–(U2).

No `sorry`, no `axiom`.
-/

namespace MLEJets.MeanE

open MeasureTheory Filter Topology Matrix ProbabilityTheory GaussianLean.Skeleton.LK GaussianLean Set
open MLEJets.Bridge
open scoped ENNReal

set_option linter.unusedSectionVars false

variable {q : ℕ} {N : Type*}

namespace MeanData

variable [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ} {m : ℕ → ℕ} {r₀ : ℕ} (D : MeanData m q N r₀)

/-- **The profile correction far from the truth** (`thm:far-U`(c), "`|Dₙ| ≤ Cr₀ log n` by the eigenvalue bound"): if
`a|x|² ≤ xᵀΣₙ(u,η)x ≤ b|x|²` and the same for `Σₙ(0,η₀)`, then `|Dprₙ(u,η)| ≤ (r₀/2) log(b/a)`. -/
theorem abs_Dpr_le_of_eig (n : ℕ) (u : Fin q → ℝ) (η : N) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (h : ∀ x, a * (x ⬝ᵥ x) ≤ x ⬝ᵥ D.C.Sig n u η *ᵥ x ∧ x ⬝ᵥ D.C.Sig n u η *ᵥ x ≤ b * (x ⬝ᵥ x))
    (h0 : ∀ x, a * (x ⬝ᵥ x) ≤ x ⬝ᵥ D.C.Sig n 0 D.C.η₀ *ᵥ x ∧ x ⬝ᵥ D.C.Sig n 0 D.C.η₀ *ᵥ x ≤ b * (x ⬝ᵥ x)) :
    |D.Dpr n u η| ≤ (r₀ / 2) * Real.log (b / a) := by
  have hb : 0 < b := ha.trans_le hab
  have hba : 0 < b / a := div_pos hb ha
  have hab' : 0 < a / b := div_pos ha hb
  have hbr : ∀ x, a / b * (x ⬝ᵥ D.C.Sig n 0 D.C.η₀ *ᵥ x) ≤ x ⬝ᵥ D.C.Sig n u η *ᵥ x ∧
      x ⬝ᵥ D.C.Sig n u η *ᵥ x ≤ b / a * (x ⬝ᵥ D.C.Sig n 0 D.C.η₀ *ᵥ x) := by
    intro x
    have hxx : 0 ≤ x ⬝ᵥ x := by
      simpa [dotProduct, ← sq] using Finset.sum_nonneg fun i _ => sq_nonneg (x i)
    obtain ⟨h1, h2⟩ := h x
    obtain ⟨h3, h4⟩ := h0 x
    constructor
    · calc a / b * (x ⬝ᵥ D.C.Sig n 0 D.C.η₀ *ᵥ x) ≤ a / b * (b * (x ⬝ᵥ x)) :=
            mul_le_mul_of_nonneg_left h4 hab'.le
        _ = a * (x ⬝ᵥ x) := by field_simp
        _ ≤ _ := h1
    · calc x ⬝ᵥ D.C.Sig n u η *ᵥ x ≤ b * (x ⬝ᵥ x) := h2
        _ = b / a * (a * (x ⬝ᵥ x)) := by field_simp
        _ ≤ b / a * (x ⬝ᵥ D.C.Sig n 0 D.C.η₀ *ᵥ x) := mul_le_mul_of_nonneg_left h3 hba.le
  obtain ⟨hl, hu⟩ := AsymptoticStats.log_det_congr_inv_sub_mem (D.C.Sig_pd n u η) (D.C.Sig_pd n 0 D.C.η₀)
    hab' hba hbr (D.M_inj n)
  have e1 : Real.log (b / a)⁻¹ = -Real.log (b / a) := Real.log_inv _
  have e2 : Real.log (a / b)⁻¹ = Real.log (b / a) := by rw [inv_div]
  rw [e1] at hl
  rw [e2] at hu
  rw [Dpr, abs_le]
  constructor <;> nlinarith

/-- **Transport of the far bound of the contrasts**: for every mean coefficient `ξ`,
`Pξ(∃ θ ∈ A, LA(θ) ≥ -t) ≤ farDensProb Σᴬ A t`, `Σᴬ = AᵀΣA` (the law of `Aᵀy` under `Pξ` is `N(0, AᵀΣ₀A)`). -/
theorem pξ_far_LA_le (n : ℕ) (ξ : Fin r₀ → ℝ) (A : Set ((Fin q → ℝ) × N)) (t : ℝ) :
    D.Pξ n ξ {y | ∃ θ ∈ A, -t ≤ D.LA n θ.1 θ.2 y} ≤ farDensProb D.contrastCov n A t := by
  have hXA := D.contrastCov.isCovExper_toExper
  have hmeas : Measurable (D.contr n) := (D.contr n).continuous.measurable
  set S := {w | ∃ θ ∈ A, -t ≤ D.contrastCov.toExper.L n θ.1 θ.2 w} with hS
  have hset : {y | ∃ θ ∈ A, -t ≤ D.LA n θ.1 θ.2 y} = D.contr n ⁻¹' S := by
    ext y
    simp only [mem_ofPred_eq, mem_preimage, hS, hXA.L_eq]
    rfl
  have hP : Pb D.contrastCov.toExper D.contrastCov.toExper.η₀ n =
      multivariateGaussian 0 (D.contrastCov.Sig n 0 D.contrastCov.η₀) := by
    simp only [Pb]; rw [hXA.P_eq, hXA.η₀_eq]
  rw [hset]
  calc D.Pξ n ξ (D.contr n ⁻¹' S) ≤ (D.Pξ n ξ).map (D.contr n) S := Measure.le_map_apply hmeas.aemeasurable S
    _ = Pb D.contrastCov.toExper D.contrastCov.toExper.η₀ n S := by rw [D.law_contrast n ξ, hP]
    _ ≤ farDensProb D.contrastCov n A t := pb_far_le_farDensProb hXA n A t

section Concrete

variable [FiniteDimensional ℝ N] [MeasurableSpace N] [BorelSpace N] {F : FinRep q N m}
  {V : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ}

/-- **REML: lower bound in probability at a near feasible point** (`thm:far-U`(c): "the laws of the contrasts are
images of mutually contiguous laws"): for `η₁ ∈ H₁`, `LA(0, η₁)` is bounded below in `Pξ`-probability, every `ξ`. -/
theorem bddBelowP_LA_feas {U 𝒰 : ℕ → Set (Fin q → ℝ)} {H H₁ : Set N} (hP : HypP U 𝒰 H H₁ D.C.η₀)
    (h : FinHyps D.C F V U 𝒰 H) (ξ : Fin r₀ → ℝ) {η₁ : N} (hη₁ : η₁ ∈ H₁) :
    BddBelowP (fun n => D.Pξ n ξ) (fun n y => D.LA n 0 η₁ y) := by
  have hX := D.C.isCovExper_toExper
  have hAll := allHyp_toRep (H₁ := H₁) hP h
  have hM := repMatches_toRep h hP.2.1
  set X := D.C.toExper
  set CA := contrCov D.C D.A D.A_inj with hCA
  have hXA : IsCovExper CA.toExper CA := CA.isCovExper_toExper
  have hH₁H : H₁ ⊆ H := hP.2.2.2.2.2.2.2.2.1
  have hmeas : ∀ n, Measurable (D.contr n) := fun n => (D.contr n).continuous.measurable
  have hle : ∀ n (s : Set (EuclideanSpace ℝ (Fin (D.k n)))),
      D.Pξ n ξ (D.contr n ⁻¹' s) ≤ multivariateGaussian 0 (CA.Sig n 0 CA.η₀) s := fun n s => by
    have h := Measure.le_map_apply (hmeas n).aemeasurable (μ := D.Pξ n ξ) s
    rwa [D.law_contrast n ξ] at h
  have hC1 : HypC X (F.toRep D.C 𝒰 H) η₁ := hAll.hypC (hH₁H hη₁)
  have hcf : Contig (Pb X η₁) (Pb X X.η₀) := (c3_of_cov_eigen hX (nuisCondEigen_of_paperHyps h.h0
    (hcond_of_repMatches hM (h.h0.η₀_eq.trans hX.η₀_eq.symm) η₁ hC1))).2
  have hmapη : ∀ η n, (Pb X η n).map (D.contr n) = multivariateGaussian 0 (CA.Sig n 0 η) := fun η n => by
    simp only [Pb, hX.P_eq]
    rw [show D.contr n = AsymptoticStats.matCLM (D.A n)ᵀ from rfl,
      AsymptoticStats.map_multivariateGaussian_rect _ _ (D.C.Sig_pd n 0 η).posSemidef, map_zero,
      transpose_transpose]
    rfl
  have hcA : Contig (Pb CA.toExper η₁) (Pb CA.toExper CA.toExper.η₀) := by
    have h := Contig.map hcf hmeas
    have e1 : (fun n => (Pb X η₁ n).map (D.contr n)) = Pb CA.toExper η₁ := funext fun n => hmapη η₁ n
    have e2 : (fun n => (Pb X X.η₀ n).map (D.contr n)) = Pb CA.toExper CA.toExper.η₀ := funext fun n => by
      rw [hmapη, hX.η₀_eq]; rfl
    rwa [e1, e2] at h
  have hfeasA : BddBelowP (Pb CA.toExper CA.toExper.η₀) (fun n w => CA.toExper.L n 0 η₁ w) :=
    bddBelowP_of_contig hcA (pb_logLik_lt_le hXA η₁)
  intro ε hε
  obtain ⟨M, hM'⟩ := hfeasA ε hε
  refine ⟨M, ?_⟩
  filter_upwards [hM'] with n hn
  refine le_trans ?_ hn
  have hPA : Pb CA.toExper CA.toExper.η₀ n = multivariateGaussian 0 (CA.Sig n 0 CA.η₀) := by
    simp only [Pb]; rw [hXA.P_eq, hXA.η₀_eq]
  rw [hPA]
  refine le_trans (measure_mono fun y hy => ?_) (hle n {w | CA.toExper.L n 0 η₁ w < -M})
  simp only [mem_ofPred_eq, mem_preimage] at hy ⊢
  rw [hXA.L_eq]
  exact hy

/-- **Profile: lower bound in probability at a near feasible point.** `Lpr(0,η₁) = LA(0,η₁) + Dpr(0,η₁)` and
`|Dpr(0,η₁)| ≤ C` for large `n` by (F1) (`dAdm_Dpr_toRep`), so `bddBelowP_LA_feas` transfers. (This replaces the
paper's "the profile log-likelihood ratio is at least the full one at the true mean", which is false:
`MLEJets.ProfileFullCounter.profile_lt_full`.) -/
theorem bddBelowP_Lpr_feas {U 𝒰 : ℕ → Set (Fin q → ℝ)} {H H₁ : Set N} (hP : HypP U 𝒰 H H₁ D.C.η₀)
    (h : FinHyps D.C F V U 𝒰 H) (ξ : Fin r₀ → ℝ) {η₁ : N} (hη₁ : η₁ ∈ H₁) :
    BddBelowP (fun n => D.Pξ n ξ) (fun n y => D.Lpr n 0 η₁ y) := by
  have hAll := allHyp_toRep (H₁ := H₁) hP h
  obtain ⟨D', hD', hev⟩ := D.dAdm_Dpr_toRep h.h0 hAll
  obtain ⟨CD, hCD⟩ := hD'.1
  have hH₁H : H₁ ⊆ H := hP.2.2.2.2.2.2.2.2.1
  have h0U : ∀ᶠ n in atTop, (0 : Fin q → ℝ) ∈ U n := by
    filter_upwards [hP.2.2.1 0] with n hn
    exact hn (Metric.mem_closedBall_self le_rfl)
  intro ε hε
  obtain ⟨M, hM⟩ := D.bddBelowP_LA_feas hP h ξ hη₁ ε hε
  refine ⟨M + CD, ?_⟩
  filter_upwards [hM, h0U, hev] with n hn hn0 hn'
  refine le_trans (measure_mono fun y hy => ?_) hn
  simp only [mem_ofPred_eq] at hy ⊢
  rw [D.Lpr_eq] at hy
  have hb := (abs_le.1 (hCD n 0 hn0 η₁ (hH₁H hη₁))).1
  rw [hn'] at hb
  linarith

/-- **`thm:far-U`(c) on the concrete Gaussian experiment** (`prop:qureml`): data `y = Mₙξ + Y`,
`Y ~ N(0, Σₙ(0,η₀))`; (U1) on the near region `Uₙ^near` (sets (P) and `FinHyps`); `Aₙ ⊇ (Uₙ \ Uₙ^near) × H₁` the far
region with the far bound of the contrasts in density form (`hD`: the conclusion of `lem:far-contrast` with
`prop:far`, `cor:far`, at level `κₙ/2`); eigenvalues of `Σₙ(u,η)`, `(u,η) ∈ Aₙ`, and of `Σₙ(0,η₀)` in `[aₙ, bₙ]` with
`κₙ/2 - (r₀/2)log(bₙ/aₙ) → ∞` (`aₙ = n^{-C}`, `bₙ = n^C`, `κₙ = n(log n)^{-C'}` in the paper). Then for every `ξ`,
every REML (`G = LA`) and every profile (`G = Lpr`) maximizer over `Uₙ × H₁` has `û = Γₙ⁻¹Zₙ(y - Mξ) + o_P(1)`
under `Pξ`. No contiguity input and no `hdadm` remain. -/
theorem far_U_c_concrete {U Unear 𝒰 : ℕ → Set (Fin q → ℝ)} {H H₁ : Set N} (hP : HypP Unear 𝒰 H H₁ D.C.η₀)
    (h : FinHyps D.C F V Unear 𝒰 H) (hsub : ∀ n, Unear n ⊆ U n)
    {A : ℕ → Set ((Fin q → ℝ) × N)} (hA : ∀ n, (U n \ Unear n) ×ˢ H₁ ⊆ A n) {κ a b : ℕ → ℝ}
    (hD : Tendsto (fun n => farDensProb D.contrastCov n (A n) (κ n / 2)) atTop (𝓝 0))
    (ha : ∀ n, 0 < a n) (hab : ∀ n, a n ≤ b n)
    (heig : ∀ n, ∀ θ ∈ A n, ∀ x, a n * (x ⬝ᵥ x) ≤ x ⬝ᵥ D.C.Sig n θ.1 θ.2 *ᵥ x ∧
      x ⬝ᵥ D.C.Sig n θ.1 θ.2 *ᵥ x ≤ b n * (x ⬝ᵥ x))
    (heig0 : ∀ n x, a n * (x ⬝ᵥ x) ≤ x ⬝ᵥ D.C.Sig n 0 D.C.η₀ *ᵥ x ∧
      x ⬝ᵥ D.C.Sig n 0 D.C.η₀ *ᵥ x ≤ b n * (x ⬝ᵥ x))
    (hκ : Tendsto (fun n => κ n / 2 - (r₀ / 2) * Real.log (b n / a n)) atTop atTop)
    (ξ : Fin r₀ → ℝ) {G : ∀ n, (Fin q → ℝ) → N → EuclideanSpace ℝ (Fin (m n)) → ℝ}
    (hG : G ∈ ({D.LA, D.Lpr} : Set _))
    {S : ∀ n, EuclideanSpace ℝ (Fin (m n)) → (Fin q → ℝ) × N} (hS : MaxSel G (fun n => D.Pξ n ξ) U H₁ S) :
    ConvP (fun n => D.Pξ n ξ)
      (fun n y => ‖(S n y).1 - (D.C.toExper.Γ n D.C.η₀)⁻¹ *ᵥ D.C.toExper.Z n D.C.η₀ (y - D.meanVec n ξ)‖) := by
  have hAll := allHyp_toRep hP h
  obtain ⟨η₁, hη₁⟩ : H₁.Nonempty := hP.2.2.2.2.2.2.2.2.2.2
  have hlog : ∀ n, 0 ≤ (r₀ / 2 : ℝ) * Real.log (b n / a n) := fun n =>
    mul_nonneg (by positivity) (Real.log_nonneg ((one_le_div (ha n)).2 (hab n)))
  -- the REML far bound, for every level `M`
  have hfarA : ∀ M : ℝ, Tendsto (fun n => D.Pξ n ξ {y | ∃ u ∈ U n \ Unear n, ∃ η ∈ H₁, -M ≤ D.LA n u η y})
      atTop (𝓝 0) := by
    intro M
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hD
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [hκ.eventually_ge_atTop M] with n hn
    refine le_trans (measure_mono ?_) (D.pξ_far_LA_le n ξ (A n) (κ n / 2))
    rintro y ⟨u, hu, η, hη, hL⟩
    exact ⟨(u, η), hA n (Set.mk_mem_prod hu hη), by simp only; linarith [hlog n]⟩
  -- the profile far bound: `Lpr = LA + Dpr`, `|Dpr| ≤ (r₀/2)log(b/a)` on the far set
  have hfarP : ∀ M : ℝ, Tendsto (fun n => D.Pξ n ξ {y | ∃ u ∈ U n \ Unear n, ∃ η ∈ H₁, -M ≤ D.Lpr n u η y})
      atTop (𝓝 0) := by
    intro M
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hD
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [hκ.eventually_ge_atTop M] with n hn
    refine le_trans (measure_mono ?_) (D.pξ_far_LA_le n ξ (A n) (κ n / 2))
    rintro y ⟨u, hu, η, hη, hL⟩
    have hθ := hA n (Set.mk_mem_prod hu hη)
    have hDb := (abs_le.1 (D.abs_Dpr_le_of_eig n u η (ha n) (hab n) (heig n (u, η) hθ) (heig0 n))).2
    rw [D.Lpr_eq] at hL
    exact ⟨(u, η), hθ, by simp only; linarith⟩
  have hx₀ : ∀ᶠ n in atTop, ((0 : Fin q → ℝ), η₁).1 ∈ Unear n := by
    filter_upwards [hP.2.2.1 0] with n hn
    exact hn (Metric.mem_closedBall_self le_rfl)
  have hLKM := D.likThmMeanCentred_toRep hP h
  rcases hG with rfl | hG
  · exact prop_qureml (X := D.meanExt) hLKM hAll hsub ξ (Or.inl rfl) hfarA ((0 : Fin q → ℝ), η₁) hx₀ hη₁
      (D.bddBelowP_LA_feas hP h ξ hη₁) hS
  · rw [mem_singleton_iff] at hG
    subst hG
    exact prop_qureml (X := D.meanExt) hLKM hAll hsub ξ (Or.inr rfl) hfarP ((0 : Fin q → ℝ), η₁) hx₀ hη₁
      (D.bddBelowP_Lpr_feas hP h ξ hη₁) hS

end Concrete

end MeanData

end MLEJets.MeanE

/-! ## The literal profile inequality of the proof of `thm:far-U`(c) is false -/

namespace MLEJets.ProfileFullCounter

/-- Gaussian log-likelihood (up to the constant `-log 2π`) of `y ∈ ℝ²` with mean `(ξ, 0)` and covariance
`diag(s, 1)`: `M = e₁`, `r₀ = 1`. -/
noncomputable def ell (s ξ y₁ y₂ : ℝ) : ℝ := -(1 / 2) * Real.log s - (y₁ - ξ) ^ 2 / (2 * s) - y₂ ^ 2 / 2

/-- The profile log-likelihood `sup_ξ ℓ(s, ξ; y)` is `-(1/2)log s - y₂²/2` (attained at `ξ = y₁`). -/
theorem isGreatest_ell {s : ℝ} (hs : 0 < s) (y₁ y₂ : ℝ) :
    IsGreatest (Set.range fun ξ => ell s ξ y₁ y₂) (-(1 / 2) * Real.log s - y₂ ^ 2 / 2) := by
  refine ⟨⟨y₁, by simp [ell]⟩, ?_⟩
  rintro _ ⟨ξ, rfl⟩
  simp only [ell]
  have : 0 ≤ (y₁ - ξ) ^ 2 / (2 * s) := by positivity
  linarith

/-- The profile log-likelihood ratio of `Σ₁ = diag(4,1)` against the truth `Σ₀ = I`. -/
noncomputable def profileLR (y₁ y₂ : ℝ) : ℝ :=
  sSup (Set.range fun ξ => ell 4 ξ y₁ y₂) - sSup (Set.range fun ξ => ell 1 ξ y₁ y₂)

/-- The full log-likelihood ratio at the true mean `ξ = 0`. -/
noncomputable def fullLR (y₁ y₂ : ℝ) : ℝ := ell 4 0 y₁ y₂ - ell 1 0 y₁ y₂

/-- **Counterexample** to "the profile log-likelihood ratio is at least the full one at the true mean" (proof of
`thm:far-U`(c), `supp/tool_far.tex`): with `n = 2`, `M = e₁`, `Σ₀ = I`, `Σ₁ = diag(4,1)`, the difference is
`profile - full = -3y₁²/8`, negative whenever `y₁ ≠ 0` (an event of probability one). The general identity is
`profile - full = ½(Q₁ - Q₀)`, `Qⱼ` the `χ²_{r₀}`-type gain of profiling under `Σⱼ`. -/
theorem profile_sub_full (y₁ y₂ : ℝ) : profileLR y₁ y₂ - fullLR y₁ y₂ = -(3 / 8) * y₁ ^ 2 := by
  rw [profileLR, (isGreatest_ell (by norm_num : (0 : ℝ) < 4) y₁ y₂).csSup_eq,
    (isGreatest_ell one_pos y₁ y₂).csSup_eq, fullLR]
  simp only [ell, Real.log_one]
  ring

theorem profile_lt_full {y₁ : ℝ} (hy : y₁ ≠ 0) (y₂ : ℝ) : profileLR y₁ y₂ < fullLR y₁ y₂ := by
  have := profile_sub_full y₁ y₂
  have : 0 < y₁ ^ 2 := by positivity
  linarith

end MLEJets.ProfileFullCounter
