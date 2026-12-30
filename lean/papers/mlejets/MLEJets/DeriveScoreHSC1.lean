import MLEJets.DeriveScoreRem
import MLEJets.DeriveSupInfo
import MLEJets.DeriveTailHSChaos

/-!
# `ScoreFieldsC1` from a representation at the base point `η*` (paper, (B) at `η*` with (E))

The `C¹` input `ScoreFieldsC1 C η* Dσ S' A'` of `scoreUnifHS_of_C1` (`MLEJets.DeriveScoreRem`) is derived from a
whitened representation `F'` of the covariances at the base point `(ϑ₀, η*)` (`F'.η₀ = η*`,
`F'.WhitensAt C.Sig V'`, whitening at `η*` only, the local hypotheses `F'.LocalM`: what the links `RepMatches.bpt`,
`P2RepMatches.bpt`, `P3RepMatches.bpt` read from (B) at `η*`)
together with the continuity of the second derivatives `D2r` on balls (the `C²` of (E): "`r_{u,η}` is twice
continuously differentiable"; `Ept` records the derivatives and their bounds, not their continuity).

With `Σₙ(u,η*) = V'(I + Φ'ᵀdiag(r'_u)Φ')V'ᵀ` and `P = Σ₀^{-1/2}V'Φ'ᵀ`, the whitened covariance and derivative
matrices are explicit in the symbols: `S(u)_{cd} = (Σ₀^{-1/2}V'V'ᵀΣ₀^{-1/2})_{cd} + ∑ⱼ P_{cj}P_{dj} r'_u(j)` and
`Aₐ(u)_{cd} = ∑ⱼ P_{cj}P_{dj} ∂_{u_a}r'_u(j)`, so their derivatives are `∑ⱼ P_{cj}P_{dj} Dr'_u(j)` and
`∑ⱼ P_{cj}P_{dj} D2r'_{a,u}(j)`.

## Main results

* `DσOf`, `SOf`, `AOf`: the derivative fields from a representation.
* `FinRep.WhitensAt` (whitening at the base point only), `FinRep.WhitensCov.whitensAt`, `sig_eq_of_whitensAt`.
* `RepC2At`: a representation at `η*` (whitening at `η*`) with the local hypotheses and continuous `D2r` on balls.
* `scoreFieldsC1_of_rep`: `RepC2At C η* F' V' → ScoreFieldsC1 C η* (DσOf …) (SOf …) (AOf …)`.
* `scDσ`, `scS'`, `scA'`, `scoreFieldsC1_sel`: the fields selected (by choice) from `∃ F' V', RepC2At C η* F' V'`,
  so that they depend on `η*` only (the form taken by the `_paper` theorems).

All class 1 (no `sorry`, no `axiom`).
-/

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Matrix Set GaussianLean GaussianLean.Skeleton.LK
open AsymptoticStats (dirMat MatC1On)
open MLEJets.HSAnalysis AsymptoticStats

set_option linter.unusedSectionVars false

variable {m : ℕ → ℕ} {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N]

/-- The matrix `P = Σ₀^{-1/2} V' Φ'ᵀ`. -/
noncomputable def pMatR (C : CovData m q N) (F' : FinRep q N m) (V' : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ)
    (n : ℕ) : Matrix (Fin (m n)) (Fin (F'.K n)) ℝ :=
  C.wh n C.η₀ * V' n * (F'.Φ n)ᵀ

/-- The directional derivatives `Dσₐ(u) = V'Φ'ᵀdiag(∂_{u_a}r'_u)Φ'V'ᵀ` of `Σₙ(·,η*)`. -/
noncomputable def DσOf (F' : FinRep q N m) (V' : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ) (n : ℕ) (a : Fin q)
    (u : Fin q → ℝ) : Matrix (Fin (m n)) (Fin (m n)) ℝ :=
  V' n * symMat (F'.Φ n) (fun j => F'.Dr n u F'.η₀ j (Pi.single a 1)) * (V' n)ᵀ

/-- The derivative field of `S(u) = Σ₀^{-1/2}Σₙ(u,η*)Σ₀^{-1/2}`: `∑ⱼ P_{cj}P_{dj} Dr'_u(j)`. -/
noncomputable def SOf (C : CovData m q N) (F' : FinRep q N m) (V' : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ)
    (n : ℕ) (u : Fin q → ℝ) : Fin (m n) → Fin (m n) → (Fin q → ℝ) →L[ℝ] ℝ :=
  fun c d => ∑ j, (pMatR C F' V' n c j * pMatR C F' V' n d j) • F'.Dr n u F'.η₀ j

/-- The derivative field of `Aₐ(u) = Σ₀^{-1/2}Dσₐ(u)Σ₀^{-1/2}`: `∑ⱼ P_{cj}P_{dj} D2r'_{a,u}(j)`. -/
noncomputable def AOf (C : CovData m q N) (F' : FinRep q N m) (V' : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ)
    (n : ℕ) (a : Fin q) (u : Fin q → ℝ) : Fin (m n) → Fin (m n) → (Fin q → ℝ) →L[ℝ] ℝ :=
  fun c d => ∑ j, (pMatR C F' V' n c j * pMatR C F' V' n d j) • F'.D2r n a u F'.η₀ j

/-- `Σ` is whitened by `W` with representation `R` **at the base point `R.η₀` only**: `W` is invertible, `WWᵀ = Σ(0,η₀)`
and `W⁻¹Σ(u,η₀)W⁻ᵀ = I + Φᵀdiag(r_{u,η₀})Φ` for all `u` (the part of `FinRep.WhitensCov` used by the score analysis of
(b); this is what (B) at `η*` gives in Parts 2 and 3). -/
def FinRep.WhitensAt (F : FinRep q N m) (Sig : ∀ n, (Fin q → ℝ) → N → Matrix (Fin (m n)) (Fin (m n)) ℝ)
    (W : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ) : Prop :=
  ∀ n, IsUnit (W n).det ∧ W n * (W n)ᵀ = Sig n 0 F.η₀ ∧
    ∀ u, (W n)⁻¹ * Sig n u F.η₀ * ((W n)⁻¹)ᵀ = 1 + symMat (F.Φ n) (F.r n u F.η₀)

/-- A whitening at every nuisance value is one at the base point. -/
lemma FinRep.WhitensCov.whitensAt {F : FinRep q N m} {Sig : ∀ n, (Fin q → ℝ) → N → Matrix (Fin (m n)) (Fin (m n)) ℝ}
    {W : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ} (h : F.WhitensCov Sig W) : F.WhitensAt Sig W :=
  fun n => ⟨(h n).1, (h n).2.1, fun u => (h n).2.2 u F.η₀⟩

/-- `Σₙ(u,η₀) = Vₙ(I + Eₙ(u))Vₙᵀ` from a whitening at the base point. -/
lemma sig_eq_of_whitensAt {Sig : ∀ n, (Fin q → ℝ) → N → Matrix (Fin (m n)) (Fin (m n)) ℝ}
    {F : FinRep q N m} {V : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ} (hW : F.WhitensAt Sig V) (n : ℕ)
    (u : Fin q → ℝ) : Sig n u F.η₀ = V n * (1 + F.E n u) * (V n)ᵀ := by
  rw [FinRep.E, ← (hW n).2.2 u]
  simpa using (conj_cancel (B := 1) (hW n).1 (Sig n u F.η₀)).symm

/-- **A representation at `η*` with `C²` symbols** (the input read from (B) at `η*` and the `C²` of (E)):
`F'.η₀ = η*`, `F'` whitens `C.Sig` (`V'`), the local hypotheses `F'.LocalM` hold, and for every `T`, eventually,
the second derivatives `u ↦ D2r'_{a,u}(j)` are continuous on the ball `‖u‖ ≤ T`. -/
def RepC2At (C : CovData m q N) (ηs : N) (F' : FinRep q N m) (V' : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ) :
    Prop :=
  F'.η₀ = ηs ∧ F'.WhitensAt C.Sig V' ∧ F'.LocalM ∧
    ∀ T : ℝ, ∀ᶠ n in atTop, ∀ a j, ContinuousOn (fun u => F'.D2r n a u F'.η₀ j) (Metric.closedBall 0 T)

variable {C : CovData m q N} {F' : FinRep q N m} {V' : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ}

/-- `Σₙ(u,η*) = V'(I + Φ'ᵀdiag(r'_u)Φ')V'ᵀ`. -/
lemma sig_eq_rep (hW : F'.WhitensAt C.Sig V') (n : ℕ) (u : Fin q → ℝ) :
    C.Sig n u F'.η₀ = V' n * (1 + symMat (F'.Φ n) (F'.r n u F'.η₀)) * (V' n)ᵀ := by
  rw [← (hW n).2.2 u]
  simpa using (conj_cancel (B := 1) (hW n).1 (C.Sig n u F'.η₀)).symm

/-- Entries of `S(u)`. -/
lemma St_apply_rep (hW : F'.WhitensAt C.Sig V') (n : ℕ) (u : Fin q → ℝ) (c d : Fin (m n)) :
    C.St n u F'.η₀ c d = (C.wh n C.η₀ * V' n * (C.wh n C.η₀ * V' n)ᵀ) c d +
      ∑ j, (pMatR C F' V' n c j * pMatR C F' V' n d j) * F'.r n u F'.η₀ j := by
  have e : C.St n u F'.η₀ = C.wh n C.η₀ * V' n * (C.wh n C.η₀ * V' n)ᵀ +
      pMatR C F' V' n * diagonal (F'.r n u F'.η₀) * (pMatR C F' V' n)ᵀ := by
    rw [CovData.St, sig_eq_rep hW, pMatR, symMat]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one,
      Matrix.mul_assoc]
  rw [e, Matrix.add_apply, mul_diagonal_mul_transpose_apply]

/-- Entries of `Aₐ(u)`. -/
lemma A_apply_rep (n : ℕ) (a : Fin q) (u : Fin q → ℝ) (c d : Fin (m n)) :
    (C.wh n C.η₀ * DσOf F' V' n a u * (C.wh n C.η₀)ᵀ) c d =
      ∑ j, (pMatR C F' V' n c j * pMatR C F' V' n d j) * F'.Dr n u F'.η₀ j (Pi.single a 1) := by
  have e : C.wh n C.η₀ * DσOf F' V' n a u * (C.wh n C.η₀)ᵀ =
      pMatR C F' V' n * diagonal (fun j => F'.Dr n u F'.η₀ j (Pi.single a 1)) * (pMatR C F' V' n)ᵀ := by
    simp only [DσOf, pMatR, symMat, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  rw [e, mul_diagonal_mul_transpose_apply]

/-- `qcube q T ⊆ closedBall 0 |T|`. -/
lemma qcube_subset_ball (T : ℝ) : qcube q T ⊆ Metric.closedBall 0 |T| := by
  intro u hu
  rw [mem_closedBall_zero_iff]
  refine (pi_norm_le_iff_of_nonneg (abs_nonneg T)).2 fun i => ?_
  have := hu i (Set.mem_univ i)
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith [this.1, this.2, le_abs_self T, neg_abs_le T]

/-- Continuity of a `CLM`-valued field from continuity of its values on the basis vectors. -/
lemma continuousOn_clm_of_basis {s : Set (Fin q → ℝ)} {f : (Fin q → ℝ) → (Fin q → ℝ) →L[ℝ] ℝ}
    (h : ∀ a, ContinuousOn (fun u => f u (Pi.single a 1)) s) : ContinuousOn f s := by
  refine continuousOn_clm_apply.2 fun y => ?_
  have e : (fun u => f u y) = fun u => ∑ b, y b * f u (Pi.single b 1) := funext fun u => clm_apply_eq_sum _ _
  rw [e]
  exact continuousOn_finsetSum _ fun b _ => continuousOn_const.mul (h b)

/-- **`ScoreFieldsC1` from a representation at `η*` with `C²` symbols.** -/
theorem scoreFieldsC1_of_rep (hR : RepC2At C F'.η₀ F' V') :
    ScoreFieldsC1 C F'.η₀ (DσOf F' V') (SOf C F' V') (AOf C F' V') := by
  obtain ⟨-, hW, hL, hc⟩ := hR
  intro T
  filter_upwards [hL.2.2.2 |T|, hc |T|] with n hE hcn
  have hE' : ∀ u ∈ qcube q T, F'.Ept n u F'.η₀ := fun u hu =>
    hE u (qcube_subset_ball T hu) F'.η₀ rfl
  set P := pMatR C F' V' n
  refine ⟨fun u hu a => ?_, fun u hu c d => ?_, fun a u hu c d => ?_, fun c d => ?_, fun a c d => ?_,
    fun u _ c d => ?_, fun a u _ c d => ?_⟩
  · exact DeriveSup.hasDerivAt_sig_dir (V' n) (F'.Φ n) (fun v => C.Sig n v F'.η₀) (fun v => F'.r n v F'.η₀)
      (F'.Dr n u F'.η₀) u a (fun v => sig_eq_rep hW n v) fun j => (hE' u hu j).1
  · have hfun : (fun v => C.St n v F'.η₀ c d) = fun v => (C.wh n C.η₀ * V' n * (C.wh n C.η₀ * V' n)ᵀ) c d +
        ∑ j, (P c j * P d j) * F'.r n v F'.η₀ j := funext fun v => St_apply_rep hW n v c d
    rw [hfun]
    exact ((HasFDerivAt.fun_sum (u := Finset.univ) fun j _ =>
      ((hE' u hu j).1.const_mul (P c j * P d j))).const_add _).hasFDerivWithinAt
  · have hfun : (fun v => (C.wh n C.η₀ * DσOf F' V' n a v * (C.wh n C.η₀)ᵀ) c d) =
        fun v => ∑ j, (P c j * P d j) * F'.Dr n v F'.η₀ j (Pi.single a 1) :=
      funext fun v => A_apply_rep n a v c d
    rw [hfun]
    exact (HasFDerivAt.fun_sum (u := Finset.univ) fun j _ =>
      (((hE' u hu j).2.1 a).const_mul (P c j * P d j))).hasFDerivWithinAt
  · have h : ∀ j, ContinuousOn (fun u => (P c j * P d j) • F'.Dr n u F'.η₀ j) (qcube q T) := by
      intro j
      refine ContinuousOn.const_smul (continuousOn_clm_of_basis fun a => ?_) (P c j * P d j)
      exact fun u hu => ((hE' u hu j).2.1 a).continuousAt.continuousWithinAt
    have h2 := continuousOn_finsetSum (Finset.univ : Finset (Fin (F'.K n))) fun j _ => h j
    refine h2.congr fun u _ => ?_
    simp only [SOf, P]
  · have h : ∀ j, ContinuousOn (fun u => (P c j * P d j) • F'.D2r n a u F'.η₀ j) (qcube q T) := fun j =>
      ((hcn a j).mono (qcube_subset_ball T)).const_smul (P c j * P d j)
    have h2 := continuousOn_finsetSum (Finset.univ : Finset (Fin (F'.K n))) fun j _ => h j
    refine h2.congr fun u _ => ?_
    simp only [AOf, P]
  · simp only [SOf, mul_comm]
  · simp only [AOf, mul_comm]

/-- The derivative fields selected from `∃ F' V', RepC2At C η* F' V'` (`0` if there is none). -/
noncomputable def scDσ (C : CovData m q N) (ηs : N) :
    ∀ n, Fin q → (Fin q → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ := by
  classical
  exact if h : ∃ (F' : FinRep q N m) (V' : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ), RepC2At C ηs F' V' then
    DσOf h.choose h.choose_spec.choose else fun _ _ _ => 0

/-- See `scDσ`. -/
noncomputable def scS' (C : CovData m q N) (ηs : N) :
    ∀ n, (Fin q → ℝ) → Fin (m n) → Fin (m n) → (Fin q → ℝ) →L[ℝ] ℝ := by
  classical
  exact if h : ∃ (F' : FinRep q N m) (V' : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ), RepC2At C ηs F' V' then
    SOf C h.choose h.choose_spec.choose else fun _ _ _ _ => 0

/-- See `scDσ`. -/
noncomputable def scA' (C : CovData m q N) (ηs : N) :
    ∀ n, Fin q → (Fin q → ℝ) → Fin (m n) → Fin (m n) → (Fin q → ℝ) →L[ℝ] ℝ := by
  classical
  exact if h : ∃ (F' : FinRep q N m) (V' : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ), RepC2At C ηs F' V' then
    AOf C h.choose h.choose_spec.choose else fun _ _ _ _ _ => 0

/-- **`ScoreFieldsC1` for the selected fields** whenever a representation `RepC2At` at `η*` exists. -/
theorem scoreFieldsC1_sel {ηs : N}
    (h : ∃ (F' : FinRep q N m) (V' : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ), RepC2At C ηs F' V') :
    ScoreFieldsC1 C ηs (scDσ C ηs) (scS' C ηs) (scA' C ηs) := by
  classical
  have hs := h.choose_spec.choose_spec
  have e1 : scDσ C ηs = DσOf h.choose h.choose_spec.choose := by simp only [scDσ, h, dite_true]
  have e2 : scS' C ηs = SOf C h.choose h.choose_spec.choose := by simp only [scS', h, dite_true]
  have e3 : scA' C ηs = AOf C h.choose h.choose_spec.choose := by simp only [scA', h, dite_true]
  rw [e1, e2, e3]
  have hη : h.choose.η₀ = ηs := hs.1
  have := scoreFieldsC1_of_rep (C := C) (F' := h.choose) (V' := h.choose_spec.choose) (by rw [hη]; exact hs)
  rwa [hη] at this

/-- **(B) at every `η*` with `HypC`, with `C²` symbols**: a representation `RepC2At` at `η*` (what `RepMatches.bpt`
gives, plus the continuity of `D2r` on balls). -/
def BptC2 {d : ℕ} (X : Exper (fun n => EuclideanSpace ℝ (Fin (m n))) q N) (R : Rep q N d) (C : CovData m q N) :
    Prop :=
  ∀ ηs, HypC X R ηs → ∃ (F' : FinRep q N m) (V' : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ), RepC2At C ηs F' V'

/-- `RepC2At` from the output of `RepMatches.bpt` and the continuity of `D2r`. -/
lemma repC2At_of_rep {ηs : N} (hη : F'.η₀ = ηs) (hW : F'.WhitensCov C.Sig V') (hL : F'.LocalM)
    (hc : ∀ T : ℝ, ∀ᶠ n in atTop, ∀ a j, ContinuousOn (fun u => F'.D2r n a u F'.η₀ j) (Metric.closedBall 0 T)) :
    RepC2At C ηs F' V' :=
  ⟨hη, hW.whitensAt, hL, hc⟩

/-- **`ScoreUnifHS` from a `C²` representation at `η*` and the bounds `ScoreHSBounds` on the selected fields**
(`scoreUnifHS_of_C1` with `ScoreFieldsC1` derived). -/
theorem scoreUnifHS_of_repC2 {X : Exper (fun n => EuclideanSpace ℝ (Fin (m n))) q N} (hX : IsCovExper X C)
    {ηs : N} (h : ∃ (F' : FinRep q N m) (V' : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ), RepC2At C ηs F' V')
    (hb : ScoreHSBounds C ηs (scDσ C ηs) (scS' C ηs) (scA' C ηs)) :
    (whitened X C).ScoreUnifHS (fun n a => C.Dw n C.η₀ a) ηs :=
  scoreUnifHS_of_C1 hX (scoreFieldsC1_sel h) hb

end MLEJets.Bridge
