import MLEJets.Bridge.LemTvGridsumPaper_58b
import MLEJets.Bridge.PropSecondOrderPaper_58d
import MLEJets.GridTaper.FoldGridHyp

open MeasureTheory GaussianLean GaussianLean.TaperGrid GaussianLean.Taper GaussianLean.Skeleton MLEJets.Bridge MLEJets.SecondR58d
open MLEJets.TV57b MLEJets.Partials19b

namespace RvC
variable {d q : ℕ}

/-- Under Assumptions A-B, `f_{θ,h}` satisfies (i)-(iv) with constants not depending on `θ ∈ Θ'` or `h ∈ (0,1]`. -/
theorem cls_fold {Θ' : Set (P3Vec q)} {f : P3Vec q → (Fin d → ℝ) → ℝ} {γ : Fin q → ℝ} {c C β : ℝ}
    (H : AssAB_56a Θ' f γ c C β) (hne : Θ'.Nonempty) :
    ∃ Cf c0 CI Cg : ℝ, 0 < Cf ∧ 0 < c0 ∧ 0 ≤ CI ∧ 0 ≤ Cg ∧ ∀ θ ∈ Θ', ∀ h, 0 < h → h ≤ 1 →
      GridCls_58b β Cf c0 CI Cg h (foldE (d := d) h (f θ)) := by
  obtain ⟨θ0, hθ0⟩ := hne
  have hC := (H.C_pos hθ0).le
  have hc' : 0 < c * (√(d : ℝ) + 1) ^ (-(2 * β)) := mul_pos H.c_pos (Real.rpow_pos_of_pos (by positivity) _)
  have hG : ∀ θ ∈ Θ', _ := fun θ hθ => gridHyp_foldE hc' (fun η => (sup_58d H hθ η).1) (fun η => (sup_58d H hθ η).2) H.decay
    (H.c1 θ hθ).1.continuous.measurable
  have hP : ∀ θ ∈ Θ', _ := fun θ hθ => p3PcFactsHyp_foldE hc' (fun η => (sup_58d H hθ η).1) (fun η => (sup_58d H hθ η).2) H.decay
    (by positivity : 0 ≤ √(d : ℝ) * C) (H.c1 θ hθ).1.continuous.measurable
    (fun η => (((H.c1 θ hθ).1.differentiable one_ne_zero) η).hasFDerivAt) (fun η => by
      refine (norm_fderiv_le_sqrt_mul_gradNorm (((H.c1 θ hθ).1.differentiable one_ne_zero) η)).trans ?_
      rw [mul_assoc, mul_assoc]
      refine mul_le_mul_of_nonneg_left ((H.b2 θ hθ η).trans ?_) (Real.sqrt_nonneg _)
      rw [← mul_assoc]
      have := (pos_58d H hθ η).le
      have := wEnvE_le_wEnv (d := d) zero_le_one η
      gcongr)
  refine ⟨_, _, foldOneConst C (2 * β) d * ∫ x : Fin d → ℝ, (1 + ‖x‖) ^ (-(2 * β)), _, (hG θ0 hθ0).Cf_pos, (hG θ0 hθ0).c0_pos, ?_, (hP θ0 hθ0).grad.Cg_nonneg, fun θ hθ h hh hh1 => ?_⟩
  · refine le_trans ?_ ((hG θ0 hθ0).intC 1 one_pos le_rfl)
    exact integral_nonneg fun ω => (((hG θ0 hθ0).ratio 1 one_pos le_rfl).pos ω).le
  · have e : 2 * β / 2 = β := by ring
    have G := hG θ hθ
    rw [e] at G
    exact ⟨G.ratio h hh hh1, G.lower h hh hh1, G.intC h hh hh1, (hP θ hθ).grad.diff h hh, (hP θ hθ).grad.grad h hh⟩

lemma measurableSet_Ch' (h : ℝ) : volume (Ch h : Set (EuclideanSpace ℝ (Fin d))) < ⊤ := (isCompact_Ch h).measure_lt_top

/-- Adding a constant `0 ≤ a h`, `a_h |C_h| ≤ σ²` (nugget `a_h = σ²(h/2π)^d`) keeps (i)-(iv), `C_I` becomes `C_I + σ²`. -/
theorem cls_add {β Cf c0 CI Cg h a σ2 : ℝ} {G : EuclideanSpace ℝ (Fin d) → ℝ} (H : GridCls_58b β Cf c0 CI Cg h G)
    (ha : 0 ≤ a) (hs : a * volume.real (Ch h : Set (EuclideanSpace ℝ (Fin d))) ≤ σ2) :
    GridCls_58b β Cf c0 (CI + σ2) Cg h fun ω => G ω + a := by
  have h1 := H.ratio.one_le_Cf
  refine ⟨⟨fun ω => by linarith [H.ratio.pos ω], H.ratio.meas.add_const a, H.ratio.Mf_nonneg, fun ω η => ?_⟩,
    fun ω hω => by linarith [H.lower ω hω], ?_, H.diff.add_const a, fun ω => ?_⟩
  · have h2 : 1 ≤ Cf * (1 + ‖ω - η‖) ^ (2 * β) :=
      one_le_mul_of_one_le_of_one_le h1 (Real.one_le_rpow (by linarith [norm_nonneg (ω - η)]) H.ratio.Mf_nonneg)
    have h3 := H.ratio.ratio ω η
    nlinarith
  · rw [integral_add (integrableOn_F H.ratio h) (integrableOn_const (measurableSet_Ch' h).ne), setIntegral_const, smul_eq_mul]
    linarith [H.intC]
  · refine le_trans ?_ (H.grad ω)
    have hp := H.ratio.pos ω
    rw [((H.diff ω).hasFDerivAt.log hp.ne').fderiv, (((H.diff ω).hasFDerivAt.add_const a).log (by linarith)).fderiv,
      norm_smul, norm_smul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity), abs_of_pos (by positivity)]
    exact inv_anti₀ hp (by linarith)

end RvC
