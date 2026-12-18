import MLEJets.Bridge.ComposePart1
import MLEJets.DeriveMeanE
import MLEJets.Skeleton.RemlSemipar
import GaussianLean.Densities.GaussDensAffinity

/-!
# `thm:far-U` (Unknown smoothness: near and far regions combined), Gaussian experiment

`supp/tool_far.tex`, Theorem `thm:far-U`. Hypotheses: (U1) all the hypotheses of `sec:lk-hyp` on the near region
(`AllHyp X R Uₙ^near 𝒰ₙ H H₁`, with `Uₙ^near ⊆ Uₙ` the images of `Θ_near ⊆ Θ`); (U2) the far bound of `cor:far`.
Conclusions (a) far region, (b) maximum likelihood, (c) unknown mean (REML / profile), (d) posterior.

**The far bound.** `cor:far` (`GaussianLean.cor_far`, from `prop:far`) concludes, at each `n`,
`P_{p₀}(sup_{𝒫_far} Lₙ ≥ -t) ≤ 𝒩 e^{t/2 - cκ}` in the density form
`volume.withDensity(φ_{Σ₀}){x | e^{-t}φ_{Σ₀}(x) ≤ sup_{p ∈ 𝒫_far} φ_{Σ_p}(x)}` (`FarData.prob`). Here (U2) is that
density form, for the covariances of the experiment (`farDensProb`), with `t = κₙ/2` and `κₙ → ∞`
(`cor_far`'s second conclusion). The transport to the experiment is proved: `pb_far_le_farDensProb`
(`Lₙ = log φ_{Σ(u,η)}/φ_{Σ₀}`, `withDensity_gaussDens`), so no link is needed for it.

* `far_U_a`: (a), `P₀(∃ far (u,η), Lₙ(u,η) ≥ -κₙ/2) → 0` and every maximizer over `Uₙ × H₁` lies in the near region
  with probability `→ 1` (`localize`, feasible point `(0,η₁)` by (c3), Markov bound `pb_logLik_lt_le`);
* `far_U_b`: (b), `mle_near_far_paper`;
* `far_U_c`: (c), `prop_qureml` with `thm:lk-main`(e) for Gaussian data with unknown mean (`likThmMean_paper`);
* `far_U_d`: (d), `bvmAtTV_of_cov_far` with `t = κ/2`, (d3), (d2), `sup_H|Lₙ(0,·)| = O_P(1)` derived.

Remaining named hypotheses: in (c), the far bound for the restricted/profile criterion (`lem:far-contrast` with
`prop:far`, and `|Dₙ| ≤ Cr₀log n` for the profile, `far_of_perturbed`), the lower bound in probability at a near
feasible point (contiguity of the contrast laws), and `hdadm` of `likThmMean_paper`; in (d), the growth
`κₙ/2 + log det Δₙ → ∞` and the volume bound `vol(Uₙ) ≤ C/det Δₙ` (deterministic). The far bound (U2) itself is the
conclusion of `cor_far`, whose own inputs (brackets, separation, affinity) are as in the `cor:far` row.
Structural links: `IsCovExper`, `PaperHyp0`, `RepMatches`, `AllMatches`.

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Matrix ProbabilityTheory GaussianLean.Skeleton.LK GaussianLean Set
open scoped ENNReal
open GaussianLean.Density (mvGaussianPDFReal mvGaussianPDFReal_pos)
open MLEJets.DeriveSup (lkSupMatWithin_of_resUnif)
open MLEJets.DeriveRes (lkResUnif_of_paperHyps)

variable {m : ℕ → ℕ} {q : ℕ} {N : Type*}

section Transport

/-- The density form of the far bound of `prop:far` / `cor:far` (`FarData.prob`) for the covariances of `C`, at
level `t`, over a set `A` of parameter values `(u,η)`. -/
noncomputable def farDensProb (C : CovData m q N) (n : ℕ) (A : Set ((Fin q → ℝ) × N)) (t : ℝ) : ℝ≥0∞ :=
  volume.withDensity (fun x => ENNReal.ofReal (gaussDens (C.Sig n 0 C.η₀) x))
    {x | ENNReal.ofReal (Real.exp (-t)) * ENNReal.ofReal (gaussDens (C.Sig n 0 C.η₀) x) ≤
      ⨆ θ ∈ A, ENNReal.ofReal (gaussDens (C.Sig n θ.1 θ.2) x)}

variable {X : Exper (fun n => EuclideanSpace ℝ (Fin (m n))) q N} {C : CovData m q N}

/-- **Transport of the far bound** (class 1): `P₀(∃ (u,η) ∈ A, Lₙ(u,η) ≥ -t) ≤ farDensProb C n A t`. -/
theorem pb_far_le_farDensProb (hX : IsCovExper X C) (n : ℕ) (A : Set ((Fin q → ℝ) × N)) (t : ℝ) :
    Pb X X.η₀ n {ω | ∃ θ ∈ A, -t ≤ X.L n θ.1 θ.2 ω} ≤ farDensProb C n A t := by
  have hS₀ := C.Sig_pd n 0 C.η₀
  have hP : Pb X X.η₀ n = multivariateGaussian 0 (C.Sig n 0 C.η₀) := by
    simp only [Pb]; rw [hX.P_eq, hX.η₀_eq]
  rw [hP, farDensProb, withDensity_gaussDens hS₀]
  refine le_trans (measure_mono ?_) (Measure.le_map_apply (by fun_prop) _)
  rintro y ⟨θ, hθ, hL⟩
  simp only [mem_preimage, mem_ofPred_eq]
  rw [hX.L_eq] at hL
  have h0 := mvGaussianPDFReal_pos hS₀ y
  have h1 := mvGaussianPDFReal_pos (C.Sig_pd n θ.1 θ.2) y
  have hle : Real.exp (-t) * mvGaussianPDFReal (C.Sig n 0 C.η₀) y ≤ mvGaussianPDFReal (C.Sig n θ.1 θ.2) y := by
    have := Real.exp_le_exp.2 hL
    rw [CovData.logLik, Real.exp_log (div_pos h1 h0)] at this
    rwa [le_div_iff₀ h0] at this
  refine le_trans ?_ (le_iSup₂_of_le θ hθ le_rfl)
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
  refine ENNReal.ofReal_le_ofReal ?_
  simpa only [gaussDens_eq_mvGaussianPDFReal, WithLp.toLp_ofLp] using hle

/-- The far bound in the form used by `localize`, `mle_near_far`: if `farDensProb C n Aₙ (κₙ/2) → 0`,
`κₙ → ∞` and `(Uₙ \ Uₙ^near) × H₁ ⊆ Aₙ`, then `P₀(∃ far (u,η), Lₙ ≥ -M) → 0` for every `M`. -/
theorem hfar_of_farDensProb (hX : IsCovExper X C) {U Unear : ℕ → Set (Fin q → ℝ)} {H₁ : Set N}
    {A : ℕ → Set ((Fin q → ℝ) × N)} (hA : ∀ n, (U n \ Unear n) ×ˢ H₁ ⊆ A n) {κ : ℕ → ℝ}
    (hκ : Tendsto κ atTop atTop) (hD : Tendsto (fun n => farDensProb C n (A n) (κ n / 2)) atTop (𝓝 0)) (M : ℝ) :
    Tendsto (fun n => Pb X X.η₀ n {ω | ∃ u ∈ U n \ Unear n, ∃ η ∈ H₁, -M ≤ X.L n u η ω}) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hD (Eventually.of_forall fun _ => zero_le)
    ?_
  filter_upwards [hκ.eventually_ge_atTop (2 * M)] with n hn
  refine le_trans (measure_mono ?_) (pb_far_le_farDensProb hX n (A n) (κ n / 2))
  rintro ω ⟨u, hu, η, hη, hL⟩
  exact ⟨(u, η), hA n ⟨hu, hη⟩, by simp only; linarith⟩

end Transport

section FarU

variable [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N] [MeasurableSpace N] [BorelSpace N]
  {d : ℕ} {X : Exper (fun n => EuclideanSpace ℝ (Fin (m n))) q N} {C : CovData m q N}
  {F : FinRep q N m} {V : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ} {R : Rep q N d}

/-- **`thm:far-U`(a)** (far region). Under (U1) and the far bound (U2) (`farDensProb C n Aₙ (κₙ/2) → 0`, `κₙ → ∞`,
`Aₙ ⊇ (Uₙ \ Uₙ^near) × H₁` the far region): with probability `→ 1`, `Lₙ < -κₙ/2` on `Aₙ`, and every maximizer of the
likelihood over `Uₙ × H₁` lies in the near region. -/
theorem far_U_a (hX : IsCovExper X C) (h0 : PaperHyp0 C F V) (hM : RepMatches X R C F)
    {U Unear 𝒰 : ℕ → Set (Fin q → ℝ)} {H H₁ : Set N} (hAll : AllHyp X R Unear 𝒰 H H₁) (hsub : ∀ n, Unear n ⊆ U n)
    {A : ℕ → Set ((Fin q → ℝ) × N)} (hA : ∀ n, (U n \ Unear n) ×ˢ H₁ ⊆ A n) {κ : ℕ → ℝ}
    (hκ : Tendsto κ atTop atTop) (hD : Tendsto (fun n => farDensProb C n (A n) (κ n / 2)) atTop (𝓝 0))
    {η₁ : N} (hη₁ : η₁ ∈ H₁) :
    Tendsto (fun n => Pb X X.η₀ n {ω | ∃ θ ∈ A n, -(κ n / 2) ≤ X.L n θ.1 θ.2 ω}) atTop (𝓝 0) ∧
    ∀ S : ∀ n, EuclideanSpace ℝ (Fin (m n)) → (Fin q → ℝ) × N, MaxSel X.L (Pb X X.η₀) U H₁ S →
      Tendsto (fun n => Pb X X.η₀ n {ω | (S n ω).1 ∉ Unear n}) atTop (𝓝 0) := by
  refine ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hD (fun _ => zero_le)
    fun n => pb_far_le_farDensProb hX n (A n) (κ n / 2), fun S hS => ?_⟩
  have hcond := hcond_of_repMatches hM (h0.η₀_eq.trans hX.η₀_eq.symm)
  have hP := hAll.1
  have hcη₁ : HypC X R η₁ := hAll.hypC (hP.2.2.2.2.2.2.2.2.1 hη₁)
  have hcontig := (c3_of_cov_eigen hX (nuisCondEigen_of_paperHyps h0 (hcond η₁ hcη₁))).2
  have hfeas : BddBelowP (Pb X X.η₀) (fun n ω => X.L n (0, η₁).1 (0, η₁).2 ω) :=
    bddBelowP_of_contig hcontig (pb_logLik_lt_le hX η₁)
  have hx₀ : ∀ᶠ n in atTop, ((0 : Fin q → ℝ), η₁).1 ∈ Unear n := by
    filter_upwards [hP.2.2.1 0] with n hn
    exact hn (Metric.mem_closedBall_self le_rfl)
  exact localize (0, η₁) hx₀ hη₁ hsub (hfar_of_farDensProb hX hA hκ hD) hfeas hS

/-- **`thm:far-U`(b)** (maximum likelihood): every maximizer over `Uₙ × H₁` has `û = Γₙ⁻¹Zₙ + o_P(1)`
(`mle_near_far_paper` with the far bound of (U2)). -/
theorem far_U_b (hX : IsCovExper X C) (h0 : PaperHyp0 C F V) (hM : RepMatches X R C F) (hAm : AllMatches X R C F)
    {U Unear 𝒰 : ℕ → Set (Fin q → ℝ)} {H H₁ : Set N} (hAll : AllHyp X R Unear 𝒰 H H₁) (hsub : ∀ n, Unear n ⊆ U n)
    {A : ℕ → Set ((Fin q → ℝ) × N)} (hA : ∀ n, (U n \ Unear n) ×ˢ H₁ ⊆ A n) {κ : ℕ → ℝ}
    (hκ : Tendsto κ atTop atTop) (hD : Tendsto (fun n => farDensProb C n (A n) (κ n / 2)) atTop (𝓝 0))
    {η₁ : N} (hη₁ : η₁ ∈ H₁)
    {S : ∀ n, EuclideanSpace ℝ (Fin (m n)) → (Fin q → ℝ) × N} (hS : MaxSel X.L (Pb X X.η₀) U H₁ S) :
    ConvP (Pb X X.η₀) (fun n ω => ‖(S n ω).1 - (X.Γ n X.η₀)⁻¹ *ᵥ X.Z n X.η₀ ω‖) :=
  mle_near_far_paper hX h0 hM hAm hAll hsub (hfar_of_farDensProb hX hA hκ hD) hη₁ hS

/-- **`thm:far-U`(d)** (posterior, mean known): with `t = κ/2`, `κₙ/2 + log det Δₙ → ∞`, `Uₙ`, `Uₙ^near`
measurable and `vol(Uₙ) ≤ C/det Δₙ`, the total-variation Bernstein–von Mises statement holds for the posterior on
`Uₙ × H₁` (`BvMAtTV`). -/
theorem far_U_d (hX : IsCovExper X C) (h0 : PaperHyp0 C F V) (hM : RepMatches X R C F) (hAm : AllMatches X R C F)
    {U Unear 𝒰 : ℕ → Set (Fin q → ℝ)} {H H₁ : Set N} (hAll : AllHyp X R Unear 𝒰 H H₁)
    {A : ℕ → Set ((Fin q → ℝ) × N)} (hA : ∀ n, (U n \ Unear n) ×ˢ H₁ ⊆ A n) {κ logdet : ℕ → ℝ}
    (hD : Tendsto (fun n => farDensProb C n (A n) (κ n / 2)) atTop (𝓝 0))
    (ht : Tendsto (fun n => κ n / 2 + logdet n) atTop atTop)
    (hUm : ∀ n, MeasurableSet (U n)) (hUnm : ∀ n, MeasurableSet (Unear n))
    (hvol : ∃ C' : ℝ, ∀ᶠ n in atTop, volume (U n) ≤ ENNReal.ofReal (C' * Real.exp (-logdet n))) :
    BvMAtTV X U H₁ := by
  have hd3 := lkD3_of_lkSupMatWithin hX (lkSupMatWithin_of_resUnif hX h0 hAm (lkResUnif_of_paperHyps hX h0 hM hAm))
  have hrd := lkRate_lkD2_of_paperHyps_tailHS hX h0 hM hAm (lkTailHS_of_paperHyps hX h0 hM hAm)
  have hfar : Tendsto (fun n => Pb X X.η₀ n {ω | ∃ u ∈ U n \ Unear n, ∃ η ∈ H₁, -(κ n / 2) ≤ X.L n u η ω})
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hD (fun _ => zero_le) fun n => ?_
    refine le_trans (measure_mono ?_) (pb_far_le_farDensProb hX n (A n) (κ n / 2))
    rintro ω ⟨u, hu, η, hη, hL⟩
    exact ⟨(u, η), hA n ⟨hu, hη⟩, hL⟩
  exact bvmAtTV_of_cov_far hX hAll hfar ht hUm hUnm hvol hd3 hrd.2 (lkNuisBdd_of_paperHyps hX h0 hM hAm)

end FarU

section FarUMean

open MLEJets.MeanE

variable [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N] [MeasurableSpace N] [BorelSpace N]
  {d r₀ : ℕ} {X : Exper (fun n => EuclideanSpace ℝ (Fin (m n))) q N} {Dm : MeanData m q N r₀}
  {F : FinRep q N m} {V : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ} {R : Rep q N d}

/-- **`thm:far-U`(c)** (unknown mean): for the restricted (`G = LA`) or the profile (`G = Lpr`) log-likelihood ratio,
under every mean coefficient `ξ`, every maximizer over `Uₙ × H₁` has `û = Γₙ⁻¹Zₙ(y - Mξ) + o_P(1)`. Inputs beyond
(U1): the far bound for `G` (`lem:far-contrast` with `prop:far`; for the profile, `far_of_perturbed` with
`|Dₙ| ≤ Cr₀ log n`), `G` bounded below in probability at a near feasible point (contiguity of the contrast laws), and
the admissibility `hdadm` of the profile correction (`likThmMean_paper`). -/
theorem far_U_c (hX : IsCovExper X Dm.C) (h0 : PaperHyp0 Dm.C F V) (hM : RepMatches X R Dm.C F)
    (hAm : AllMatches X R Dm.C F)
    (hdadm : ∀ (U 𝒰 : ℕ → Set (Fin q → ℝ)) (H H₁ : Set N), AllHyp X R U 𝒰 H H₁ → DAdm Dm.Dpr U H)
    {U Unear 𝒰 : ℕ → Set (Fin q → ℝ)} {H H₁ : Set N} (hAll : AllHyp X R Unear 𝒰 H H₁) (hsub : ∀ n, Unear n ⊆ U n)
    (ξ : Fin r₀ → ℝ) {G : ∀ n, (Fin q → ℝ) → N → EuclideanSpace ℝ (Fin (m n)) → ℝ}
    (hG : G ∈ ({Dm.meanExt.LA, Dm.meanExt.Lpr} : Set _))
    (hfar : ∀ M : ℝ, Tendsto (fun n => Dm.meanExt.Pξ n ξ {ω | ∃ u ∈ U n \ Unear n, ∃ η ∈ H₁, -M ≤ G n u η ω})
      atTop (𝓝 0))
    (x₀ : (Fin q → ℝ) × N) (hx₀ : ∀ᶠ n in atTop, x₀.1 ∈ Unear n) (hx₀H : x₀.2 ∈ H₁)
    (hfeas : BddBelowP (fun n => Dm.meanExt.Pξ n ξ) (fun n ω => G n x₀.1 x₀.2 ω))
    {S : ∀ n, EuclideanSpace ℝ (Fin (m n)) → (Fin q → ℝ) × N}
    (hS : MaxSel G (fun n => Dm.meanExt.Pξ n ξ) U H₁ S) :
    ConvP (fun n => Dm.meanExt.Pξ n ξ)
      (fun n ω => ‖(S n ω).1 - (X.Γ n X.η₀)⁻¹ *ᵥ X.Z n X.η₀ (Dm.meanExt.noise n ξ ω)‖) :=
  prop_qureml (Dm.likThmMean_paper hX h0 hM hAm hdadm) hAll hsub ξ hG hfar x₀ hx₀ hx₀H hfeas hS

end FarUMean

end MLEJets.Bridge
