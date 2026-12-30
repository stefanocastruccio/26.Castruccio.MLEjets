import MLEJets.Bridge.LamMinimax
import MLEJets.Bridge.Convolution_56b
import MLEJets.Bridge.LinCoordTV_55i
set_option autoImplicit false
namespace Rv56L
open MeasureTheory Filter Topology Matrix ProbabilityTheory WithLp MLEJets MLEJets.Bridge GaussianLean
open GaussianLean.Skeleton.LK MLEJets.Shared56b
open AsymptoticStats (IsRegularEst)
open AsymptoticStats (gRem)
open scoped ENNReal NNReal Matrix.Norms.L2Operator

variable {q : ℕ} {N : Type*}

theorem convSub_of_experMap {Ω β : ℕ → Type} [∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSpace (β n)]
    (X : Exper Ω q N) (g : ∀ n, Ω n ≃ᵐ β n) {η : N} (h : ConvSub_56b (experMap X g) η) : ConvSub_56b X η := by
  intro hP φ Γ hφ hΓ hpd T L _ hreg
  have hP' : ∀ n u, IsProbabilityMeasure ((experMap X g).P n u η) := fun n u => by
    show IsProbabilityMeasure ((X.P n u η).map (g n)); infer_instance
  refine h hP' φ Γ hφ hΓ hpd (fun k y => T k ((g (φ k)).symm y)) L ?_
  intro v
  have h1 := hreg v
  have hm : ∀ k, AEMeasurable (fun y => T k ((g (φ k)).symm y) - v) ((X.P (φ k) v.ofLp η).map (g (φ k))) := fun k => by
    rw [aemeasurable_map_equiv_iff]; simpa [Function.comp_def] using h1.forall_aemeasurable k
  refine ⟨hm, h1.aemeasurable_limit, h1.tendsto.congr fun k => Subtype.ext ?_⟩
  show (X.P (φ k) v.ofLp η).map _ = ((X.P (φ k) v.ofLp η).map (g (φ k))).map _
  rw [AEMeasurable.map_map_of_aemeasurable (hm k) (g (φ k)).measurable.aemeasurable]
  congr 1; funext ω; simp

variable [NormedAddCommGroup N] [NormedSpace ℝ N] {m : ℕ → ℕ}

theorem convSub_of_gaussian {X : Exper (fun n => EuclideanSpace ℝ (Fin (m n))) q N}
    {E : ∀ n, (Fin q → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ} {D : ∀ n, Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ}
    (hX : IsGaussianExper X E D)
    (h1 : ∀ u : ℕ → Fin q → ℝ, (∃ T, ∀ n, ‖u n‖ ≤ T) → Tendsto (fun n => ‖E n (u n)‖) atTop (𝓝 0))
    (h2 : ∀ u : ℕ → Fin q → ℝ, (∃ T, ∀ n, ‖u n‖ ≤ T) →
      Tendsto (fun n => (gRem E D n (u n) * gRem E D n (u n)).trace) atTop (𝓝 0))
    (hC : ∃ C, ∀ n a, (D n a * D n a).trace ≤ C)
    (hnorm : ∀ a, Tendsto (fun n => ‖D n a‖) atTop (𝓝 0)) (hpos : ∀ n u, (1 + E n u).PosDef) :
    ConvSub_56b X X.η₀ := by
  intro hP φ Γ hφ hΓ hpd T L _ hreg
  exact conv_core_56b (Ω := fun k => EuclideanSpace ℝ (Fin (m (φ k))))
    (P := fun k => X.P (φ k) 0 X.η₀) (Q := fun h k => X.P (φ k) h.ofLp X.η₀)
    (Z := fun k z => toLp 2 (X.Z (φ k) X.η₀ z)) (Λ := fun h k => X.L (φ k) h.ofLp X.η₀) (fun _ => rfl) hpd
    (fun h k => hX.absolutelyContinuous (hpos (φ k) h.ofLp))
    (fun h k => hX.rnDeriv_eq_exp (hpos (φ k) h.ofLp))
    (fun h => hX.convP_lan_comp h1 h2 hC hφ hΓ h)
    (hX.tendstoInDistribution_score_comp hC hnorm hφ hΓ) T L hreg

variable {X : Exper (fun n => EuclideanSpace ℝ (Fin (m n))) q N} {C : CovData m q N}

/-- same hypotheses as `lamMinimaxAt_of_cov` -/
theorem convSub_of_cov (hX : IsCovExper X C) {η : N}
    (hlan : LANCond (fun n u => C.Ew n η u) (fun n a => C.Dw n η a))
    (hlind : ∀ a, Tendsto (fun n => ‖C.Dw n η a‖) atTop (𝓝 0)) : ConvSub_56b X η := by
  have h := convSub_of_gaussian (hX.isGaussianExper_whitenedAt η) hlan.h1 hlan.h2 hlan.h3 hlind
    (fun n u => C.posDef_one_add_Ew n η u)
  exact convSub_of_experMap { X with η₀ := η } (fun n => C.gEquivAt n η) h

theorem convSub_η₀_of_cov (hX : IsCovExper X C) (h0 : GaussCond0 C) : ConvSub_56b X X.η₀ := by
  have hlan := h0.lan
  have hlind := h0.hnorm
  rw [← hX.η₀_eq] at hlan hlind
  exact convSub_of_cov hX hlan hlind

theorem convSub_of_nuisCondEigen (hX : IsCovExper X C) {η : N} (hη : NuisCondEigen C η) : ConvSub_56b X η :=
  convSub_of_cov hX hη.lan hη.hlind

theorem convSub_of_tvClose {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)] {N : Type*} {X X' : Exper Ω q N} {η : N}
    (hP : ∀ n u, IsProbabilityMeasure (X.P n u η)) (hacn : ∀ n u, X.P n u η ≪ X.P n 0 η)
    (hc : TVClose_55i X X' η) (hA : ConvSub_56b X η) : ConvSub_56b X' η := by
  intro hP' φ Γ hφ hΓ hpd T L _ hreg
  refine hA hP φ Γ hφ (hΓ.congr fun k => hc.Γ _) hpd T L fun h => ?_
  have hold := hreg h
  have hT0 : ∀ k, AEMeasurable (T k) (X.P (φ k) 0 η) := fun k => by
    have h1 := (hreg 0).forall_aemeasurable k
    simp only [sub_zero] at h1
    have h2 : AEMeasurable (T k) (X'.P (φ k) 0 η) := h1
    rwa [hc.zero] at h2
  have hme : ∀ k, AEMeasurable (fun ω => T k ω - h) (X.P (φ k) h.ofLp η) := fun k =>
    ((hT0 k).mono_ac (hacn _ _)).sub_const _
  refine ⟨hme, aemeasurable_id, ?_⟩
  have ht := hold.tendsto
  rw [ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto] at ht ⊢
  intro f
  have hf := ht f
  simp only [Measure.toProbabilityMeasure] at hf ⊢
  have e1 : ∀ k, ∫⁻ x, (f x : ℝ≥0∞) ∂((X'.P (φ k) h.ofLp η).map fun ω => T k ω - h) =
      ∫⁻ ω, (f (T k ω - h) : ℝ≥0∞) ∂(X'.P (φ k) h.ofLp η) := fun k =>
    lintegral_map' f.continuous.measurable.coe_nnreal_ennreal.aemeasurable (hold.forall_aemeasurable k)
  have e2 : ∀ k, ∫⁻ x, (f x : ℝ≥0∞) ∂((X.P (φ k) h.ofLp η).map fun ω => T k ω - h) =
      ∫⁻ ω, (f (T k ω - h) : ℝ≥0∞) ∂(X.P (φ k) h.ofLp η) := fun k =>
    lintegral_map' f.continuous.measurable.coe_nnreal_ennreal.aemeasurable (hme k)
  obtain ⟨M, hM⟩ : ∃ M : ℝ≥0, ∀ x, f x ≤ M := ⟨nndist f 0, BoundedContinuousFunction.NNReal.upper_bound f⟩
  set A := ∫⁻ x, (f x : ℝ≥0∞) ∂(L.map id)
  have hAt : A ≠ ⊤ := by
    refine ne_of_lt (lt_of_le_of_lt (lintegral_mono fun x => (by exact_mod_cast hM x : (f x : ℝ≥0∞) ≤ M)) ?_)
    rw [lintegral_const, Measure.map_id, measure_univ, mul_one]; exact ENNReal.coe_lt_top
  have hf' : Tendsto (fun k => ∫⁻ ω, (f (T k ω - h) : ℝ≥0∞) ∂(X'.P (φ k) h.ofLp η)) atTop (𝓝 A) :=
    hf.congr fun k => e1 k
  refine Tendsto.congr (fun k => (e2 k).symm) ?_
  change Tendsto _ atTop (𝓝 A)
  rw [ENNReal.tendsto_nhds hAt] at hf' ⊢
  intro ε hε
  have hε2 : 0 < ε / 2 := ENNReal.div_pos hε.ne' (by norm_num)
  filter_upwards [hf' (ε / 2) hε2, hφ.tendsto_atTop.eventually (hc.bdd h.ofLp M hε2)] with k h1 h2
  obtain ⟨h4, h3⟩ := h2 (fun ω => (f (T k ω - h) : ℝ≥0∞)) fun ω => by exact_mod_cast hM _
  constructor
  · refine tsub_le_iff_right.2 ?_
    calc A ≤ _ + ε / 2 := tsub_le_iff_right.1 h1.1
      _ ≤ (_ + ε / 2) + ε / 2 := add_le_add_left h3 _
      _ = _ := by rw [add_assoc, ENNReal.add_halves]
  · calc _ ≤ _ + ε / 2 := h4
      _ ≤ (A + ε / 2) + ε / 2 := add_le_add_left h1.2 _
      _ = _ := by rw [add_assoc, ENNReal.add_halves]
end Rv56L
