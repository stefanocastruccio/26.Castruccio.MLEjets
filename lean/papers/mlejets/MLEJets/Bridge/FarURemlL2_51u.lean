import MLEJets.Bridge.RemlConvL2_51t
import MLEJets.Bridge.FarUBlocks

/-!
# `thm:far-U`(c) (REML / profile likelihood, unknown smoothness) with the near region in `L²` form

`prop:qureml` (supp/part1.tex l.687-694) is `thm:far-U`(c): (U1) on the near region and the far bound of the
contrasts. `MeanData.far_U_c_concrete` / `far_U_c_blocks` take (U1) in finite form (`FinHyps`, through the skeleton
`LikThmMeanCentred`). The quasi-uniform chain of `prop:qumle` and the noisy model are in `L²` form
(compressed representations, no `FinRep`). Here:

* `MeanData.far_U_c_l2`: for unknown-mean Gaussian data, every REML and profile maximiser over `Uₙ × H₁` satisfies
  `ûₙ = Γₙ⁻¹Zₙ(η₀)(y - Mξ) + o_P(1)` under every `P_ξ`, from
  - (U1) on the near region `Uₙ^near` in the form of the hypotheses of `MeanData.reml_conv_of_l2` (an `L²`
    representation of the contrast data, KL bound of the contrast data, `lem:remlfin`, `EigBdd`, contiguity at one
    point `η₁ ∈ H₁`, eventual admissibility of `Dpr`);
  - the far bound of the contrasts in density form on `Aₙ ⊇ (Uₙ \ Uₙ^near) × H₁` (`lem:far-contrast` + `prop:far`
    at level `κₙ/2`), and the eigenvalue bracket `[aₙ,bₙ]` of (c) with `κₙ/2 - (r₀/2)log(bₙ/aₙ) → ∞`.
  The near feasible point is `(0,η₁)`: the REML ratio there is bounded below in probability by contiguity of the
  contrast laws (image of the full-data contiguity), the profile one through `Lpr = LA + Dpr`, `Dpr` admissible
  (not the paper's "profile ≥ full at the true mean", which is false: `MLEJets.ProfileFullCounter`).
* `MeanData.far_U_c_l2_blocks`: the same with the far bound derived from the block inputs of `cor:far`
  (`FarBlockData`, budget, `log 𝒩ₙ = o(κₙ)`, the setting rate of `κₙ`), as `far_U_c_blocks`.

No `sorry`, no `axiom`.
-/

namespace MLEJets.MeanE

open MeasureTheory Filter Topology Matrix ProbabilityTheory GaussianLean.Skeleton.LK GaussianLean Set
open MLEJets.Bridge MLEJets.DeriveSup MLEJets.HSAnalysis MLEJets.FarBlocks
open AsymptoticStats (UnifQuadApproxOn matCLM)
open scoped ENNReal

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace MeanData

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N]
  [MeasurableSpace N] [BorelSpace N] {m : ℕ → ℕ} {r₀ : ℕ} (D : MeanData m q N r₀) {Y : Type*} [MeasurableSpace Y]

/-- **REML ratio at a near feasible point, bounded below under every `P_ξ`**, from contiguity of the full-data laws
at `η₁` (`Contig.map` to the contrasts; Markov). -/
theorem bddBelowP_LA_of_contig (ξ : Fin r₀ → ℝ) {η₁ : N}
    (hcf : Contig (Pb D.C.toExper η₁) (Pb D.C.toExper D.C.toExper.η₀)) :
    BddBelowP (fun n => D.Pξ n ξ) (fun n y => D.LA n 0 η₁ y) := by
  set X := D.C.toExper with hXdef
  have hX : IsCovExper X D.C := D.C.isCovExper_toExper
  set CA := contrCov D.C D.A D.A_inj with hCA
  have hXA : IsCovExper CA.toExper CA := CA.isCovExper_toExper
  have hmeas : ∀ n, Measurable (D.contr n) := fun n => (D.contr n).continuous.measurable
  have hle : ∀ n (s : Set (EuclideanSpace ℝ (Fin (D.k n)))),
      D.Pξ n ξ (D.contr n ⁻¹' s) ≤ multivariateGaussian 0 (CA.Sig n 0 CA.η₀) s := fun n s => by
    have h := Measure.le_map_apply (hmeas n).aemeasurable (μ := D.Pξ n ξ) s
    rwa [D.law_contrast n ξ] at h
  have hmapη : ∀ η n, (Pb X η n).map (D.contr n) = multivariateGaussian 0 (CA.Sig n 0 η) := fun η n => by
    simp only [Pb, hX.P_eq]
    rw [show D.contr n = matCLM (D.A n)ᵀ from rfl,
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

/-- **`thm:far-U`(c) with (U1) in `L²` form** (see the module docstring). -/
theorem far_U_c_l2 {RA : L2Rep q N D.k Y} {VA : ∀ n, Matrix (Fin (D.k n)) (Fin (D.k n)) ℝ}
    (hW : RA.WhitensCov (contrCov D.C D.A D.A_inj).Sig VA) (hη : RA.η₀ = D.C.η₀)
    (hdv : (contrCov D.C D.A D.A_inj).IsDeriv) (h2 : RA.HF2 {RA.η₀})
    {U Unear 𝒰 : ℕ → Set (Fin q → ℝ)} {H H₁ : Set N} (h𝒰c : ∀ n, Convex ℝ (𝒰 n))
    (hball : ∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : Fin q → ℝ) T ⊆ 𝒰 n)
    (hUball : ∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : Fin q → ℝ) T ⊆ Unear n)
    (hhull : ∀ᶠ n in atTop, cubeHull (Unear n) ⊆ 𝒰 n) (hconv : Convex ℝ H) (hcpt : IsCompact H) (hη₀ : D.C.η₀ ∈ H)
    (hsubH : H₁ ⊆ H) {c₁ C₁ : ℝ} (hc₁ : 0 < c₁) (hspec : RA.SpecOn 𝒰 H c₁ C₁)
    (h4 : RA.HF4) {C₀ : ℝ} {d' : ℕ} {w : ℝ → ℝ} (h5 : RA.HF5 C₀ d') (hw : RA.HW w) (hreg : RA.RegEnv w)
    (hbdd : RA.BddOn 𝒰 H) (hN1 : RA.HN1on w 𝒰 H) (hE : RA.HE 𝒰 H) (hC1 : RA.HC1on 𝒰 H)
    {Lη : ℕ → (Fin q → ℝ) → N → Y → N →L[ℝ] ℝ} (hmix : RA.HNmixOn w 𝒰 H Lη) (hder : RA.RegDer 𝒰 H Lη)
    (hklA : ∃ c C₀ : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u ∈ Unear n, ∀ η ∈ H,
      c * ‖u‖ ^ 2 - C₀ ≤ (contrCov D.C D.A D.A_inj).klM n u η)
    (hop : MLEJets.RemlFin.RemlOpCond D.C) (hEig : EigBdd (fun n => D.C.toExper.Γ n D.C.toExper.η₀))
    {η₁ : N} (hη₁ : η₁ ∈ H₁) (hcf : Contig (Pb D.C.toExper η₁) (Pb D.C.toExper D.C.toExper.η₀))
    (hdadm : ∃ D' : ℕ → (Fin q → ℝ) → N → ℝ, DAdm D' Unear H ∧ ∀ᶠ n in atTop, D' n = D.Dpr n)
    (hsub : ∀ n, Unear n ⊆ U n)
    {A : ℕ → Set ((Fin q → ℝ) × N)} (hA : ∀ n, (U n \ Unear n) ×ˢ H₁ ⊆ A n) {κ a b : ℕ → ℝ}
    (hD : Tendsto (fun n => farDensProb D.contrastCov n (A n) (κ n / 2)) atTop (𝓝 0))
    (ha : ∀ n, 0 < a n) (hab : ∀ n, a n ≤ b n)
    (heig : ∀ n, ∀ θ ∈ A n, ∀ x, a n * (x ⬝ᵥ x) ≤ x ⬝ᵥ D.C.Sig n θ.1 θ.2 *ᵥ x ∧
      x ⬝ᵥ D.C.Sig n θ.1 θ.2 *ᵥ x ≤ b n * (x ⬝ᵥ x))
    (heig0 : ∀ n x, a n * (x ⬝ᵥ x) ≤ x ⬝ᵥ D.C.Sig n 0 D.C.η₀ *ᵥ x ∧
      x ⬝ᵥ D.C.Sig n 0 D.C.η₀ *ᵥ x ≤ b n * (x ⬝ᵥ x))
    (hκ : Tendsto (fun n => κ n / 2 - (r₀ / 2) * Real.log (b n / a n)) atTop atTop) :
    ∀ ξ : Fin r₀ → ℝ,
      ∀ G ∈ ({D.meanExt.LA, D.meanExt.Lpr} : Set (∀ n, (Fin q → ℝ) → N → EuclideanSpace ℝ (Fin (m n)) → ℝ)),
      ∀ S : ∀ n, EuclideanSpace ℝ (Fin (m n)) → (Fin q → ℝ) × N,
        MaxSel G (fun n => D.meanExt.Pξ n ξ) U H₁ S →
        ConvP (fun n => D.meanExt.Pξ n ξ)
          (fun n ω => ‖(S n ω).1 - (D.C.toExper.Γ n D.C.toExper.η₀)⁻¹ *ᵥ
            D.C.toExper.Z n D.C.toExper.η₀ (D.meanExt.noise n ξ ω)‖) := by
  intro ξ G hG S hS
  have hnear := D.reml_conv_of_l2 hW hη hdv h2 h𝒰c hball hUball hhull hconv hcpt hη₀ hsubH hc₁ hspec h4 h5 hw hreg
    hbdd hN1 hE hC1 hmix hder hklA hop hEig hη₁ hcf hdadm
  have hlog : ∀ n, 0 ≤ (r₀ / 2 : ℝ) * Real.log (b n / a n) := fun n =>
    mul_nonneg (by positivity) (Real.log_nonneg ((one_le_div (ha n)).2 (hab n)))
  have hfarA : ∀ M : ℝ, Tendsto (fun n => D.Pξ n ξ {y | ∃ u ∈ U n \ Unear n, ∃ η ∈ H₁, -M ≤ D.LA n u η y})
      atTop (𝓝 0) := by
    intro M
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hD
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [hκ.eventually_ge_atTop M] with n hn
    refine le_trans (measure_mono ?_) (D.pξ_far_LA_le n ξ (A n) (κ n / 2))
    rintro y ⟨u, hu, η, hη, hL⟩
    exact ⟨(u, η), hA n (Set.mk_mem_prod hu hη), by simp only; linarith [hlog n]⟩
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
    filter_upwards [hUball 0] with n hn
    exact hn (Metric.mem_closedBall_self le_rfl)
  have hfeasA := D.bddBelowP_LA_of_contig ξ hcf
  have hfeasP : BddBelowP (fun n => D.Pξ n ξ) (fun n y => D.Lpr n 0 η₁ y) := by
    obtain ⟨D', hD', hev⟩ := hdadm
    obtain ⟨CD, hCD⟩ := hD'.1
    intro ε hε
    obtain ⟨M, hM⟩ := hfeasA ε hε
    refine ⟨M + CD, ?_⟩
    filter_upwards [hM, hx₀, hev] with n hn hn0 hn'
    refine le_trans (measure_mono fun y hy => ?_) hn
    simp only [mem_ofPred_eq] at hy ⊢
    rw [D.Lpr_eq] at hy
    have hb := (abs_le.1 (hCD n 0 hn0 η₁ (hsubH hη₁))).1
    rw [hn'] at hb
    linarith
  replace hS : MaxSel G (fun n => D.Pξ n ξ) U H₁ S := hS
  have hin : Tendsto (fun n => D.Pξ n ξ {ω | (S n ω).1 ∉ Unear n}) atTop (𝓝 0) := by
    rcases hG with rfl | hG
    · exact localize ((0 : Fin q → ℝ), η₁) hx₀ hη₁ hsub hfarA hfeasA hS
    · rw [mem_singleton_iff] at hG
      subst hG
      exact localize ((0 : Fin q → ℝ), η₁) hx₀ hη₁ hsub hfarP hfeasP hS
  exact hnear ξ G hG S (hS.restrict hsub hin)

end MeanData

end MLEJets.MeanE
