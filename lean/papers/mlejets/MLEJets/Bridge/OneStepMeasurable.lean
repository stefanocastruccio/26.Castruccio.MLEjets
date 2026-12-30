import MLEJets.Bridge.LamMinimax

/-!
# Measurability of the one-step estimator

`AttainsAt E T η` (`MLEJets.Skeleton.Tools`) assumes that the estimator `Tₙ` is `P_{0,η}`-a.e. measurable. For the
one-step estimator `oneStepEst E.sc Î T̃ η*` (`T̃ₙ + Îₙ⁻¹ scₙ(T̃ₙ, η*)`), this follows from the measurability of the pilot
`T̃ₙ` and of `Îₙ` once the score field is jointly measurable in `(u, y)`; for the Gaussian experiment of covariance data
`C` the latter holds as soon as `u ↦ Σₙ(u,η*)` is continuous (the score field is the `t`-derivative at `0` of the
log-likelihood ratio, which is then jointly continuous; `measurable_deriv_with_param`).

* `measurable_matrix_inv_comp`: `ω ↦ (Î ω)⁻¹` is measurable if the entries of `Î` are;
* `measurable_oneStepEst`: the one-step estimator is measurable if `T̃`, the entries of `Î` and `(u,y) ↦ scₙ(u,η*)(y)`
  are;
* `CovData.continuous_logLik`: `(u,y) ↦ Lₙ(u,η)(y)` is continuous if `u ↦ Σₙ(u,η)` is;
* `CovData.measurable_scoreField`: `(u,y) ↦ scₙ(u,η)(y)` is measurable if `u ↦ Σₙ(u,η)` is continuous;
* `measurable_oneStepEst_of_cov`: for an experiment that is the Gaussian experiment of `C`, the one-step estimator is
  measurable (hence `P_{0,η}`-a.e. measurable for every `η`) if `T̃`, `Î` are measurable and `u ↦ Σₙ(u,η*)` is
  continuous.

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Matrix GaussianLean.Skeleton.LK GaussianLean WithLp GaussianLean.Density

variable {q : ℕ} {N : Type*}

section Generic

variable {α : Type*} [MeasurableSpace α]

/-- The inverse of a matrix-valued map with measurable entries has measurable entries
(`M⁻¹ = (det M)⁻¹ • adj M`). -/
theorem measurable_matrix_inv_entry {A : α → Matrix (Fin q) (Fin q) ℝ} (hA : ∀ i j, Measurable fun ω => A ω i j)
    (i j : Fin q) : Measurable fun ω => (A ω)⁻¹ i j := by
  have hA' : Measurable fun ω => (A ω : Fin q → Fin q → ℝ) := Measurable.of_eval fun i =>
    Measurable.of_eval fun j => hA i j
  have hdet : Continuous fun B : Fin q → Fin q → ℝ => (Matrix.of B).det :=
    Continuous.matrix_det (by exact continuous_id)
  have hadj : Continuous fun B : Fin q → Fin q → ℝ => (Matrix.of B).adjugate i j :=
    (Continuous.matrix_adjugate (by exact continuous_id)).matrix_elem i j
  have h1 : Measurable fun ω => (A ω).det := hdet.measurable.comp hA'
  have h2 : Measurable fun ω => (A ω).adjugate i j := hadj.measurable.comp hA'
  have : (fun ω => (A ω)⁻¹ i j) = fun ω => ((A ω).det)⁻¹ * (A ω).adjugate i j := by
    funext ω
    rw [Matrix.inv_def, Ring.inverse_eq_inv']
    rfl
  rw [this]
  exact h1.inv.mul h2

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]

/-- **Measurability of the one-step estimator**: if the pilot `T̃ₙ`, the entries of `Îₙ` and the score field
`(u,y) ↦ scₙ(u,η*)(y)` are measurable, so is `T̃ₙ + Îₙ⁻¹ scₙ(T̃ₙ,η*)`. -/
theorem measurable_oneStepEst (sc : ∀ n, (Fin q → ℝ) → N → Ω n → (Fin q → ℝ))
    (Ihat : ∀ n, Ω n → Matrix (Fin q) (Fin q) ℝ) (T : ∀ n, Ω n → Fin q → ℝ) (ηs : N) (n : ℕ)
    (hsc : Measurable fun p : (Fin q → ℝ) × Ω n => sc n p.1 ηs p.2) (hT : Measurable (T n))
    (hI : ∀ i j, Measurable fun ω => Ihat n ω i j) :
    Measurable (oneStepEst sc Ihat T ηs n) := by
  have hs : Measurable fun ω => sc n (T n ω) ηs ω := hsc.comp (hT.prodMk measurable_id)
  refine hT.add (Measurable.of_eval fun i => ?_)
  simp only [mulVec, dotProduct]
  refine Finset.measurable_sum _ fun j _ => ?_
  exact (measurable_matrix_inv_entry hI i j).mul ((measurable_pi_apply j).comp hs)

end Generic

namespace CovData

variable {m : ℕ → ℕ} (C : CovData m q N)

/-- The centred Gaussian density `(S, y) ↦ φ_S(y)` is continuous at every positive definite `S`, along continuous
`u ↦ S u`. -/
theorem continuous_pdf {β : Type*} [TopologicalSpace β] {k : ℕ} {S : β → Matrix (Fin k) (Fin k) ℝ}
    (hS : Continuous S) (hpd : ∀ b, (S b).PosDef) :
    Continuous fun p : β × EuclideanSpace ℝ (Fin k) => mvGaussianPDFReal (S p.1) p.2 := by
  rw [continuous_iff_continuousAt]
  rintro ⟨b, y⟩
  have hS1 : ContinuousAt (fun p : β × EuclideanSpace ℝ (Fin k) => S p.1) (b, y) :=
    (hS.comp continuous_fst).continuousAt
  have hdet : ContinuousAt (fun p : β × EuclideanSpace ℝ (Fin k) => (S p.1).det) (b, y) :=
    (hS.comp continuous_fst).matrix_det.continuousAt
  have hinv : ContinuousAt (fun p : β × EuclideanSpace ℝ (Fin k) => (S p.1)⁻¹) (b, y) := by
    have h : ContinuousAt Ring.inverse (S b).det := by
      rw [Ring.inverse_eq_inv']
      exact continuousAt_inv₀ (hpd b).det_pos.ne'
    exact ContinuousAt.comp (f := fun p : β × EuclideanSpace ℝ (Fin k) => S p.1)
      (continuousAt_matrix_inv (S b) h) hS1
  have hy : ContinuousAt (fun p : β × EuclideanSpace ℝ (Fin k) => p.2.ofLp) (b, y) :=
    ((PiLp.continuous_ofLp 2 _).comp continuous_snd).continuousAt
  unfold mvGaussianPDFReal
  refine (continuousAt_const.mul (hdet.rpow_const (Or.inl (hpd b).det_pos.ne'))).mul ?_
  have hg : Continuous fun z : Matrix (Fin k) (Fin k) ℝ × (Fin k → ℝ) => z.2 ⬝ᵥ z.1 *ᵥ z.2 :=
    continuous_snd.dotProduct (continuous_fst.matrix_mulVec continuous_snd)
  have hq : ContinuousAt (fun p : β × EuclideanSpace ℝ (Fin k) => p.2.ofLp ⬝ᵥ (S p.1)⁻¹ *ᵥ p.2.ofLp) (b, y) :=
    ContinuousAt.comp (f := fun p : β × EuclideanSpace ℝ (Fin k) => ((S p.1)⁻¹, p.2.ofLp))
      hg.continuousAt (hinv.prodMk hy)
  exact Real.continuous_exp.continuousAt.comp (hq.neg.div_const 2)

/-- **The log-likelihood ratio is jointly continuous** in `(u, y)` if `u ↦ Σₙ(u,η)` is continuous. -/
theorem continuous_logLik {n : ℕ} {η : N} (hS : Continuous fun u => C.Sig n u η) :
    Continuous fun p : (Fin q → ℝ) × EuclideanSpace ℝ (Fin (m n)) => C.logLik n p.1 η p.2 := by
  have h1 := continuous_pdf hS (fun u => C.Sig_pd n u η)
  have h0 := continuous_pdf (S := fun _ : Fin q → ℝ => C.Sig n 0 C.η₀) continuous_const
    (fun _ => C.Sig_pd n 0 C.η₀)
  have hpos : ∀ (S : Matrix (Fin (m n)) (Fin (m n)) ℝ), S.PosDef → ∀ y, 0 < mvGaussianPDFReal S y :=
    fun S hS y => by
      unfold mvGaussianPDFReal
      exact mul_pos (mul_pos (by positivity) (Real.rpow_pos_of_pos hS.det_pos _)) (Real.exp_pos _)
  unfold logLik
  refine (h1.div h0 fun p => (hpos _ (C.Sig_pd n 0 C.η₀) p.2).ne').log fun p => ?_
  exact (div_pos (hpos _ (C.Sig_pd n p.1 η) p.2) (hpos _ (C.Sig_pd n 0 C.η₀) p.2)).ne'

/-- **The score field is jointly measurable** in `(u, y)` if `u ↦ Σₙ(u,η)` is continuous: each coordinate is the
derivative at `0` of `t ↦ Lₙ(u + t eₐ, η)(y)`, jointly continuous in `((u,y),t)` (`measurable_deriv_with_param`). -/
theorem measurable_scoreField {n : ℕ} {η : N} (hS : Continuous fun u => C.Sig n u η) :
    Measurable fun p : (Fin q → ℝ) × EuclideanSpace ℝ (Fin (m n)) => C.scoreField n p.1 η p.2 := by
  refine Measurable.of_eval fun a => ?_
  have hc : Continuous (Function.uncurry fun (p : (Fin q → ℝ) × EuclideanSpace ℝ (Fin (m n))) (t : ℝ) =>
      C.logLik n (p.1 + t • Pi.single a 1) η p.2) := by
    have hL := C.continuous_logLik hS
    have hm : Continuous fun z : ((Fin q → ℝ) × EuclideanSpace ℝ (Fin (m n))) × ℝ =>
        (z.1.1 + z.2 • (Pi.single a 1 : Fin q → ℝ), z.1.2) := by fun_prop
    exact (hL.comp hm).congr fun z => rfl
  have h := measurable_deriv_with_param hc
  have h2 := h.comp (measurable_id.prodMk (measurable_const (a := (0 : ℝ))))
  exact h2

end CovData

/-- **The one-step estimator of the Gaussian experiment of covariance data is measurable** (hence a.e. measurable under
every law, the hypothesis of `AttainsAt`), if the pilot and `Î` are measurable and `u ↦ Σₙ(u,η*)` is continuous. -/
theorem measurable_oneStepEst_of_cov {m : ℕ → ℕ} {X : Exper (fun n => EuclideanSpace ℝ (Fin (m n))) q N}
    {C : CovData m q N} (hX : IsCovExper X C) {ηs : N} (hS : ∀ n, Continuous fun u => C.Sig n u ηs)
    {Ihat : ∀ n, EuclideanSpace ℝ (Fin (m n)) → Matrix (Fin q) (Fin q) ℝ}
    {T : ∀ n, EuclideanSpace ℝ (Fin (m n)) → Fin q → ℝ} (hT : ∀ n, Measurable (T n))
    (hI : ∀ n i j, Measurable fun ω => Ihat n ω i j) (n : ℕ) :
    Measurable (oneStepEst X.sc Ihat T ηs n) := by
  refine measurable_oneStepEst X.sc Ihat T ηs n ?_ (hT n) (hI n)
  rw [hX.sc_eq]
  exact C.measurable_scoreField (hS n)

end MLEJets.Bridge
