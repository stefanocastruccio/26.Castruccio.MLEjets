import MLEJets.Bridge.ThmEfficiencyPaper_58f
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace RvF1
open MeasureTheory Filter Topology Matrix ProbabilityTheory GaussianLean.Skeleton.LK GaussianLean GaussianLean.Skeleton Set
open MLEJets MLEJets.Bridge MLEJets.MeanE MLEJets.Shared56b
open scoped ENNReal
variable {m : ℕ → ℕ} {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {X : Type*} [MeasurableSpace X]
variable {C : CovData m q N} {R : L2Rep q N m X} {V : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ}
variable [FiniteDimensional ℝ N] [MeasurableSpace N] [BorelSpace N]

/-- `efficient_of_expand_58f` from the local hypotheses: `H` is replaced by the set of `η` at which those of `thm:lk-main`(c) hold. -/
theorem efficient_of_expand_local (h : LkLoc_56e C R V) {ηe : N} (hηe : LkNuis_C_56e C R ηe)
    {T : ∀ n, EuclideanSpace ℝ (Fin (m n)) → Fin q → ℝ} (hTm : ∀ n, Measurable (T n)) (hT : ExpandsUnder C.toExper T ηe ηe)
    {η : N} (hη : LkNuis_C_56e C R η) : Efficient_58f C.toExper {e | LkNuis_C_56e C R e} T η := by
  obtain ⟨-, -, hc, h5, -⟩ := thm_lk_main_paper_57e h
  have hatt := ((h5 ηe hηe η hη).2 T hT).2
  have hP : ∀ n u, IsProbabilityMeasure (C.toExper.P n u η) := fun n u =>
    (CovData.isCovExper_toExper C).isProbabilityMeasure_all n u η
  have hP0 : ∀ n, IsProbabilityMeasure (Pb C.toExper η n) := fun n => hP n 0
  have hclt : ∀ (φ : ℕ → ℕ) (Γ : Matrix (Fin q) (Fin q) ℝ), StrictMono φ →
      Tendsto (fun k => C.toExper.Γ (φ k) η) atTop (𝓝 Γ) → Γ.PosDef →
      TendstoInDistribution (fun k ω => WithLp.toLp 2 (T (φ k) ω)) atTop id (fun k => Pb C.toExper η (φ k))
        (multivariateGaussian 0 Γ⁻¹) := fun φ Γ hφ hΓ hpd =>
    law_of_attains_57f (X := C.toExper) (hatt hP (fun n => (hTm n).aemeasurable) φ Γ hφ hΓ hpd)
  refine ⟨hP0, hclt, hatt, fun ηs hηs => ?_⟩
  exact secov_of_57f (X := C.toExper) (fun n => (CovData.info_posSemidef C n _).isHermitian) h.eig
    (hc η hη).1 ((hc ηs hηs).2.2.2.2.2.2.2.2.2) hclt

/-- **`thm:efficiency`(a), (b) from the LOCAL conditions only**: (R2)-(R4) at the truth (`LkLoc_56e`), and (R5), with (R1) at
`(ϑ₀,η)`, at the values of the nuisance concerned (`LkNuis_C_56e`). No (P), no (K), no (F1) away from `ϑ₀`. -/
theorem thm_efficiency_ab_local (h : LkLoc_56e C R V) :
    let E := C.toExper
    let B := fun η : N => LamMinimaxAt E η ∧ ConvSub_56b E η ∧
      ∀ (φ : ℕ → ℕ) (Γ : Matrix (Fin q) (Fin q) ℝ), StrictMono φ → Tendsto (fun k => E.Γ (φ k) η) atTop (𝓝 Γ) → Γ.PosDef →
        ∀ T : ∀ k, EuclideanSpace ℝ (Fin (m (φ k))) → Fin q → ℝ, (∀ k, AEMeasurable (T k) (E.P (φ k) 0 η)) → ∀ a : Fin q → ℝ,
          ENNReal.ofReal (a ⬝ᵥ Γ⁻¹ *ᵥ a) ≤ ⨆ I : Finset (EuclideanSpace ℝ (Fin q)),
            liminf (fun k => I.sup fun v => ∫⁻ ω, ENNReal.ofReal ((a ⬝ᵥ (T k ω - v.ofLp)) ^ 2) ∂(E.P (φ k) v.ofLp η)) atTop
    (∀ η, η = C.η₀ ∨ LkNuis_C_56e C R η → ∀ ψ : ℕ → ℕ, StrictMono ψ → ∃ (φ : ℕ → ℕ) (Γ : Matrix (Fin q) (Fin q) ℝ), StrictMono φ ∧
      Tendsto (fun k => E.Γ (ψ (φ k)) η) atTop (𝓝 Γ) ∧ Γ.PosDef) ∧
    -- (a)
    (B C.η₀ ∧ ∀ η, LkNuis_C_56e C R η → B η) ∧
    -- (b)
    ∀ ηs, LkNuis_C_56e C R ηs → ∀ T : ∀ n, EuclideanSpace ℝ (Fin (m n)) → Fin q → ℝ, BddP (Pb E E.η₀) (fun n ω => ‖T n ω‖) →
      ∀ Ihat : ∀ n, EuclideanSpace ℝ (Fin (m n)) → Matrix (Fin q) (Fin q) ℝ,
        (∀ i j, ConvP (Pb E E.η₀) (fun n ω => Ihat n ω i j - E.I n (T n ω) ηs i j)) →
        (∀ n, Measurable (oneStepEst E.sc Ihat T ηs n)) →
        ∀ η, LkNuis_C_56e C R η → Efficient_58f E {e | LkNuis_C_56e C R e} (oneStepEst E.sc Ihat T ηs) η := by
  intro E B
  obtain ⟨-, -, hc, h5, -⟩ := thm_lk_main_paper_57e h
  have hP : ∀ (η : N) n u, IsProbabilityMeasure (E.P n u η) := fun η n u =>
    (CovData.isCovExper_toExper C).isProbabilityMeasure_all n u η
  have hb := RvL2.lk_main_bounds h
  have hB : ∀ η, LamMinimaxAt E η ∧ ConvSub_56b E η → B η := fun η hη =>
    ⟨hη.1, hη.2, fun φ Γ hφ hΓ hpd T hTm a => hη.1.mse (hP η) hφ hΓ hpd T hTm a⟩
  refine ⟨fun η hη ψ hψ => ?_, ⟨hB _ hb.1, fun η hη => hB η (hb.2 η hη)⟩, fun ηs hηs T hT Ihat hI hm η hη =>
    efficient_of_expand_local h hη hm ((h5 ηs hηs η hη).1 T hT Ihat hI) hη⟩
  obtain ⟨c, K, hc0, hev⟩ := h.eig
  refine exists_subseq_posDef_of_eigBdd_near (Γ := fun k => E.Γ (ψ k) E.η₀) (Γ' := fun k => E.Γ (ψ k) η)
    (fun n => (CovData.info_posSemidef C _ _).isHermitian) ⟨c, K, hc0, hψ.tendsto_atTop.eventually hev⟩ fun i j => ?_
  rcases hη with rfl | hη
  · exact (tendsto_const_nhds (x := (0 : ℝ))).congr fun n => (sub_self _).symm
  · exact ((hc η hη).1 i j).comp hψ.tendsto_atTop
end RvF1
