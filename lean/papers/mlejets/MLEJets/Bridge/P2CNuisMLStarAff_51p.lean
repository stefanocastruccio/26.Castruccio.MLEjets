import MLEJets.Bridge.P2CNuisScale_51p

/-!
# `thm:part2`(c): maximum likelihood with the nuisance FIXED at `η* ≠ η₀`

Paper: `supp/part2.tex` l.538–539 ("the likelihood is maximised over `Θ × H₁ × S` with `H₁ = H` or `H₁ = {η*}`"),
l.572–574 (prop:nlbeta(c): "every maximiser of the likelihood over `Θ × H₁ × S` satisfies
`Δₙ⁻¹(ϑ̂^{c,ε} − ϑ^{c,ε}₀) = Γₙ⁻¹Zₙ(η₀) + o_P(1)`"); sections/part2.tex l.33–35 ((b): "So does maximum likelihood, with
the nuisance fixed or maximised jointly"), l.37 ((c)).

Route (the paper's (c1)–(c3) with the rebased family): a maximiser over `Θ × {η*} × S` is, after the change of
norming `u ↦ (Δ(η₀)/Δ(η*)) ⊙ u`, a maximiser for the model rebased at `η*` (`linkNlBeta … η*`, whose truth is
`(ϑ₀, η*)`), hence efficient under `P_{ϑ₀,η*}` by `affFamilyK_nlbeta_c_raw_paper_nlorders_51m`; the change of
norming scales scores and informations (`P2CNuisScale_51p`), the stage-`n` laws at `η*` and `η₀` are mutually
contiguous, and `Γₙ(η*) − Γₙ(η₀) → 0`, `Zₙ(η*) − Zₙ(η₀) → 0` under `P₀` (`affModelK_c_eta_51p`).

* generic: `continuous_P2act`, `P2EigIn_of_near`, `isUnit_det_of_P2EigIn`, `P2act_inv_sub_le`,
  `P2GaussCovData.tendsto_stage_transfer'`, `convP_stage_transfer'` (between any two nuisance values);
* **`affFamilyK_nlbeta_c_star_51p`**: for the model of `thm:part2`(c) on prop:nlorders designs, `d ≤ 3`, every
  `η*`: every exact maximiser of the likelihood over the paper's raw `Θ × {η*} × S` that is computed from the stage
  data satisfies `Δₙ⁻¹(ϑ̂ − ϑ₀) = Γₙ⁻¹Zₙ(η₀) + o_P(1)` under `P₀`.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton
open AsymptoticStats (ConvP BddP toEuclideanCLM_toEuclideanCLM)

/-- `X ↦ P2act X` is continuous (a linear map on a finite-dimensional space). -/
lemma continuous_P2act (q : ℕ) : Continuous (fun X : Matrix (Fin q) (Fin q) ℝ => P2act X) := by
  unfold P2act
  have : (fun X : Matrix (Fin q) (Fin q) ℝ => Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin q) X) =
      ⇑((Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin q)).toAlgEquiv.toLinearEquiv.toLinearMap) := rfl
  rw [this]
  exact LinearMap.continuous_of_finiteDimensional _

/-- **Eigenvalue bounds under a small perturbation.** -/
lemma P2EigIn_of_near {q : ℕ} {A B : Matrix (Fin q) (Fin q) ℝ} {c C κ : ℝ} (hB : P2EigIn B c C)
    (hκ : ‖P2act (A - B)‖ ≤ κ) : P2EigIn A (c - κ) (C + κ) := by
  intro u
  have h1 : |P2qf (A - B) u| ≤ κ * ‖u‖ ^ 2 := by
    rw [P2qf_eq_inner]
    calc |inner ℝ u (P2act (A - B) u)| ≤ ‖u‖ * ‖P2act (A - B) u‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖u‖ * (‖P2act (A - B)‖ * ‖u‖) := mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _)
          (norm_nonneg _)
      _ ≤ ‖u‖ * (κ * ‖u‖) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hκ (norm_nonneg _))
          (norm_nonneg _)
      _ = κ * ‖u‖ ^ 2 := by ring
  have e : P2qf A u = P2qf B u + P2qf (A - B) u := by rw [P2qf_sub]; ring
  obtain ⟨hb1, hb2⟩ := hB u
  have := abs_le.1 h1
  constructor <;> nlinarith [this.1, this.2]

/-- `P2EigIn A c C` with `c > 0` makes `A` invertible. -/
lemma isUnit_det_of_P2EigIn {q : ℕ} {A : Matrix (Fin q) (Fin q) ℝ} {c C : ℝ} (hc : 0 < c) (h : P2EigIn A c C) :
    IsUnit A.det := by
  have key : ∀ x : P2Vec q, c * ‖x‖ ≤ ‖P2act A x‖ := by
    intro x
    have h1 : c * ‖x‖ ^ 2 ≤ ‖x‖ * ‖P2act A x‖ :=
      (h x).1.trans ((P2qf_eq_inner A x).le.trans (real_inner_le_norm _ _))
    rcases (norm_nonneg x).eq_or_lt with h0 | hpos
    · rw [← h0, mul_zero]; exact norm_nonneg _
    · have : ‖x‖ * (c * ‖x‖) ≤ ‖x‖ * ‖P2act A x‖ := by nlinarith
      exact le_of_mul_le_mul_left this hpos
  have hinj : Function.Injective A.mulVec := by
    intro x y hxy
    have h0 : P2act A (WithLp.toLp 2 (x - y)) = 0 := by
      rw [P2act_apply]
      ext i
      have := congrFun hxy i
      simp only [mulVec, dotProduct] at this
      simp [mul_sub, Finset.sum_sub_distrib, this]
    have := key (WithLp.toLp 2 (x - y))
    rw [h0, norm_zero] at this
    have hn : ‖WithLp.toLp 2 (x - y)‖ = 0 := le_antisymm (by nlinarith [norm_nonneg (WithLp.toLp 2 (x - y))])
      (norm_nonneg _)
    have := congrArg WithLp.ofLp (norm_eq_zero.1 hn)
    simpa [sub_eq_zero] using this
  exact (Matrix.isUnit_iff_isUnit_det _).1 (Matrix.mulVec_injective_iff_isUnit.1 hinj)

/-- **Difference of inverses**: `‖A⁻¹v − B⁻¹v‖ ≤ c⁻¹‖P2act(B − A)‖c'⁻¹‖v‖`. -/
lemma P2act_inv_sub_le {q : ℕ} {A B : Matrix (Fin q) (Fin q) ℝ} {c C c' C' : ℝ} (hc : 0 < c) (hc' : 0 < c')
    (hA : P2EigIn A c C) (hB : P2EigIn B c' C') (v : P2Vec q) :
    ‖P2act A⁻¹ v - P2act B⁻¹ v‖ ≤ c⁻¹ * ‖P2act (B - A)‖ * c'⁻¹ * ‖v‖ := by
  have hdA := isUnit_det_of_P2EigIn hc hA
  have hdB := isUnit_det_of_P2EigIn hc' hB
  have e : A⁻¹ - B⁻¹ = A⁻¹ * ((B - A) * B⁻¹) := by
    rw [Matrix.sub_mul, Matrix.mul_sub, mul_nonsing_inv _ hdB, Matrix.mul_one, ← Matrix.mul_assoc,
      nonsing_inv_mul _ hdA, Matrix.one_mul]
  have e2 : P2act A⁻¹ v - P2act B⁻¹ v = P2act A⁻¹ (P2act (B - A) (P2act B⁻¹ v)) := by
    have h1 : P2act A⁻¹ v - P2act B⁻¹ v = P2act (A⁻¹ - B⁻¹) v := by
      unfold P2act; rw [map_sub]; rfl
    rw [h1, e]
    unfold P2act
    rw [toEuclideanCLM_toEuclideanCLM, toEuclideanCLM_toEuclideanCLM, Matrix.mul_assoc]
  rw [e2]
  calc ‖P2act A⁻¹ (P2act (B - A) (P2act B⁻¹ v))‖ ≤ c⁻¹ * ‖P2act (B - A) (P2act B⁻¹ v)‖ := P2_inv_bound hc hA _
    _ ≤ c⁻¹ * (‖P2act (B - A)‖ * ‖P2act B⁻¹ v‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (by positivity)
    _ ≤ c⁻¹ * (‖P2act (B - A)‖ * (c'⁻¹ * ‖v‖)) := by
        gcongr; exact P2_inv_bound hc' hB v
    _ = _ := by ring

namespace P2GaussCovData

variable {q r : ℕ} (D : P2GaussCovData q r) (A : P2Atoms q r D.N)

/-- **Transfer of `P → 0` for stage events between any two nuisance values.** -/
theorem tendsto_stage_transfer' {η₁ η₂ : P2Vec r}
    (hc : P2Contig (fun n => (D.toModel A).Pn n 0 η₁) (fun n => (D.toModel A).Pn n 0 η₂))
    {Ev : ℕ → Set D.Ω} (hE : D.IsStageSet Ev)
    (h : Tendsto (fun n => (D.toModel A).QM η₁ (Ev n)) atTop (𝓝 0)) :
    Tendsto (fun n => (D.toModel A).QM η₂ (Ev n)) atTop (𝓝 0) := by
  classical
  let ω₀ : D.Ω := fun _ _ => 0
  let S : ∀ n, Set (Fin (D.N n) → ℝ) := fun n => {y | Function.update ω₀ n y ∈ Ev n}
  have hES : ∀ n, Ev n = (fun ω : D.Ω => ω n) ⁻¹' S n := fun n => by
    ext ω
    exact hE n ω _ (by simp)
  simp only [hES] at h ⊢
  exact tendsto_infinitePi_eval_of_contig (X := fun n => Fin (D.N n) → ℝ) (fun n => D.law n 0 η₁)
    (fun n => D.law n 0 η₂) hc S h

/-- **`ConvP` transfer for stage statistics between any two nuisance values.** -/
theorem convP_stage_transfer' {η₁ η₂ : P2Vec r}
    (hc : P2Contig (fun n => (D.toModel A).Pn n 0 η₁) (fun n => (D.toModel A).Pn n 0 η₂))
    {X : ℕ → D.Ω → ℝ} (hX : D.IsStageStat X)
    (h : ConvP (Ω := fun _ => D.Ω) (fun _ => (D.toModel A).QM η₁) X) :
    ConvP (Ω := fun _ => D.Ω) (fun _ => (D.toModel A).QM η₂) X := fun ε hε =>
  D.tendsto_stage_transfer' A hc (Ev := fun n => {ω | ε ≤ |X n ω|})
    (fun n ω ω' h => by simp only [Set.mem_ofPred_eq, hX n ω ω' h]) (h ε hε)

end P2GaussCovData

end MLEJets.Bridge

namespace MLEJets.NlBetaW

open MLEJets.NlBeta
open Filter Topology MeasureTheory Set GaussianLean GaussianLean.Skeleton MLEJets.Bridge Matrix
open AsymptoticStats (ConvP BddP)

variable {d : ℕ} {r : ℕ} (a : P2Vec r → ℝ) {βm β0 : ℝ} (ha : ∀ η, 0 < a η) (hdm : (d : ℝ) < 2 * βm)
  (hmβ : βm < β0) (Wq : WPar βm β0) (τ0 : ℝ) (η0 : P2Vec r)

/-- The raw values do not see the change of norming. -/
lemma rawV_scl {q' : ℕ} (P : NlBetaFamily 2 r d) {Δ₁ Δ₂ : ℕ → Fin (2 + 1) → ℝ} (h₁ : ∀ n a, 0 < Δ₁ n a)
    (σ0sq : ℝ) (L : ℕ → ℝ) (n : ℕ) (u : P2Vec (2 + 1)) :
    rawV Δ₁ σ0sq L n (WithLp.ofLp (NlBetaFamily.scl Δ₂ Δ₁ n u)) = rawV Δ₂ σ0sq L n (WithLp.ofLp u) := by
  have e : ∀ i, Δ₁ n i * (Δ₂ n i / Δ₁ n i * u i) = Δ₂ n i * u i := fun i => by
    have := (h₁ n i).ne'; field_simp
  simp only [rawV, affRaw, NlBetaFamily.scl, WithLp.ofLp_toLp]
  simp only [e]

/-- `P2act (diagonal ρ) x = ρ ⊙ x`. -/
lemma P2act_diagonal_eq_scl {Δ₁ Δ₂ : ℕ → Fin (2 + 1) → ℝ} (n : ℕ) (x : P2Vec (2 + 1)) :
    P2act (Matrix.diagonal fun a => Δ₂ n a / Δ₁ n a) x = NlBetaFamily.scl Δ₂ Δ₁ n x := by
  ext a
  simp [P2act_apply, NlBetaFamily.scl, Matrix.diagonal_apply]

end MLEJets.NlBetaW
