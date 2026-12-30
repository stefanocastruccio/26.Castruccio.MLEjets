import MLEJets.Bridge.SlScore_58e
import MLEJets.Bridge.KerLim_58e
import MLEJets.Bridge.SlTail_58e

/-!
# The hypotheses of the limit argument for the grid model

* `fisher_dbl_58e`: `2I_{h,JJ} = ∬_{C_h²}s(ω)s(η)|Π_h(ω,η)|²`;
* `ker_cs_58e`: `|Π_h(ω,η)|² ≤ Π_h(ω,ω)Π_h(η,η)`;
* `loc_of_taper_58e`: the lower bound and the localisation at radius `|ω|^{1/2}` from a test vector and an upper bound.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace MLEJets.Bridge

open MeasureTheory Set Matrix Filter Topology GaussianLean GaussianLean.TaperGrid GaussianLean.Christoffel MLEJets.TraceR56g
open GaussianLean.Poisson GaussianLean.Skeleton MLEJets.SecondR58d
open scoped Real InnerProductSpace ComplexConjugate ENNReal

variable {d q n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **`I_{h,jj} = ½tr(Σ_θ⁻¹Σ[∂_jf]Σ_θ⁻¹Σ[∂_jf])`, as a double integral.** -/
theorem fisher_dbl_58e {Θ' : Set (P3Vec q)} {f : P3Vec q → (Fin d → ℝ) → ℝ} {γ : Fin q → ℝ} {c C β : ℝ}
    (H : AssAB_56a Θ' f γ c C β) (hΘ : IsOpen Θ') {θ : P3Vec q} (hθ : θ ∈ Θ') (j : Fin q) {h : ℝ} (hh : 0 < h) (hh1 : h ≤ 1)
    {m : Fin n → Fin d → ℤ} (hm : Function.Injective m) :
    Integrable (fun z : E × E => scoreS_58d h f θ j z.1 * scoreS_58d h f θ j z.2 * ‖kerPi_56g h m (f θ) z.1 z.2‖ ^ 2)
      ((volume.restrict (Ch h)).prod (volume.restrict (Ch h))) ∧
    2 * fisherJJ_58d h m f θ j = ∫ z, scoreS_58d h f θ j z.1 * scoreS_58d h f θ j z.2 * ‖kerPi_56g h m (f θ) z.1 z.2‖ ^ 2
      ∂((volume.restrict (Ch h)).prod (volume.restrict (Ch h))) := by
  have hg := gridSymb_58d H hθ hh
  have hpos := pos_58d H hθ
  obtain ⟨K, -, hK⟩ := score_le_58d H hθ j
  have hB := (hK h hh hh1).1
  have hF0 : ∀ ω : E, 0 < foldE h (f θ) ω := fun ω =>
    (hg.summable _).tsum_pos (fun q => (hpos _).le) 0 (hpos _)
  have hsm : Measurable (scoreS_58d h f θ j : E → ℝ) :=
    ((measurable_foldSum ((H.c1 θ hθ).2 j).continuous.measurable h).comp (WithLp.measurable_ofLp ..)).div
      ((measurable_foldSum (H.c1 θ hθ).1.continuous.measurable h).comp (WithLp.measurable_ofLp ..))
  have hgs : ∀ ω : E, foldE h (dJ_58d f θ j) ω = scoreS_58d h f θ j ω * foldE h (f θ) ω := fun ω =>
    (div_mul_cancel₀ _ (hF0 ω).ne').symm
  have hgJ := gridSymb_dJ_58d H hΘ hθ j hh
  have h1 := trace_eq_56g hh hg hpos hm hgJ hgJ hsm hsm hB hB hgs hgs
  obtain ⟨-, -, -, -, -, -, h7⟩ := lem_trace_paper_56g hh hm hg hpos
  have e : ∀ (k : Fin q) (t : ℝ), (WithLp.toLp 2 (WithLp.ofLp θ + t • Pi.single k (1 : ℝ)) : P3Vec q) =
      θ + t • EuclideanSpace.single k 1 := fun k t => by
    ext i; simp [Pi.single_apply]
  obtain ⟨T', hT1', hT2'⟩ := h7 q (fun x => f (WithLp.toLp 2 x)) (WithLp.ofLp θ) (fun k => dJ_58d f θ k) C rfl
    (fun k ω => by
      simp only [e]
      have h0 : θ + (0 : ℝ) • EuclideanSpace.single k (1 : ℝ) = θ := by simp
      have := line_deriv_58d H hΘ (θ := θ) k (t := 0) (by rw [h0]; exact hθ) ω
      rwa [h0] at this)
    (fun k => gridSymb_dJ_58d H hΘ hθ k hh)
    (fun k ω => ((score_le_58d H hθ k).choose_spec.2 h hh hh1).1 ω)
    (fun k => by simp only [e]; exact hasDerivAt_SigG_58d H hΘ hθ k h m) j j
  simp only [e, ← sq] at hT2'
  have hTT := hasTr_unique_56g h1 hT1'
  have h2 : ((SigG_56g h m (f θ))⁻¹ * SigG_56g h m (dJ_58d f θ j) * (SigG_56g h m (f θ))⁻¹ * SigG_56g h m (dJ_58d f θ j)).trace = T' := by
    exact_mod_cast hTT
  have h8 : fisherJJ_58d h m f θ j = 1 / 2 * T' := hT2'
  obtain ⟨h9, h10⟩ := trace_dbl_58e hh hg hpos (m := m) hgJ hsm hB hgs
  refine ⟨h9, ?_⟩
  rw [h8, ← h2, h10]; ring

section Ker

variable {h : ℝ} (hh : 0 < h) {m : Fin n → Fin d → ℤ} {f : (Fin d → ℝ) → ℝ} (hf : GridSymb_56g h f)
  (hpos : ∀ ω, 0 < f ω) (hm : Function.Injective m)
include hh hf hpos hm

/-- `|Π_h(ω,η)|² ≤ Π_h(ω,ω)Π_h(η,η)`. -/
theorem ker_cs_58e (ω η : E) : ‖kerPi_56g h m f ω η‖ ^ 2 ≤ diagPi_56g h m f ω * diagPi_56g h m f η := by
  set c : Fin n → ℂ := fun k => ∑ l, (((SigG_56g h m f)⁻¹ k l : ℝ) : ℂ) * conj (vFun_56g h m f l η)
  have hu : ∀ x, uV_58e h m f c x = kerPi_56g h m f x η := fun x => (ker_uV_58e η x).symm
  have hN : ∫ x in Ch h, ‖uV_58e h m f c x‖ ^ 2 = diagPi_56g h m f η := by
    rw [← ker_marg_58e hh hf hpos hm]
    exact integral_congr_ae (ae_of_all _ fun x => by beta_reduce; rw [hu, ← ker_conj_58e η x, RCLike.norm_conj])
  have h0 := ker_diag_nonneg_58e hh hf hpos hm η
  rcases h0.eq_or_lt with h1 | h1
  · rw [← h1] at hN
    have h2 := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun x => sq_nonneg _)
      ((uV_memLp_58e hh hf hpos (m := m) c).integrable_norm_pow two_ne_zero)).1 hN
    have h3 := ker_repro_58e hh hf hpos hm c ω
    have h4 : ∫ x in Ch h, kerPi_56g h m f ω x * uV_58e h m f c x = 0 := by
      refine (integral_congr_ae (h2.mono fun x hx => ?_)).trans (integral_zero _ _)
      have : uV_58e h m f c x = 0 := by simpa using hx
      beta_reduce; rw [this, mul_zero]
    rw [h4, hu] at h3
    rw [← h3, ← h1]; simp
  · have h2 := (ker_loc_58e hh hf hpos hm c h1 hN ω).1
    rw [hu, div_le_iff₀ h1] at h2; exact h2

omit hh hm in
/-- `|∑c_jv_j|² = f_h|∑c_je_j|²`. -/
lemma uV_sq_58e (c : Fin n → ℂ) (x : E) :
    ‖uV_58e h m f c x‖ ^ 2 = foldE h f x * ‖∑ j, c j * gwave h (m j) x‖ ^ 2 := by
  have h1 : uV_58e h m f c x = ((√(foldE h f x) : ℝ) : ℂ) * ∑ j, c j * gwave h (m j) x := by
    rw [uV_58e, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by unfold vFun_56g; ring
  rw [h1, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (show 0 ≤ foldE h f x from foldSum_nonneg' (fun ω => (hpos ω).le) _)]

/-- **Lower bound and localisation** from a test vector `∑c_je_j` at `ω`. -/
theorem loc_of_taper_58e {ω : E} {cD C₀ x1 x2 : ℝ} (hC₀ : diagPi_56g h m f ω ≤ C₀) (hC₀0 : 0 ≤ C₀) (hx2 : 0 ≤ x2)
    (hup : diagPi_56g h m f ω ≤ cD + x1) {R : ℝ}
    (hT : ∃ c : Fin n → ℂ, ∃ N : ℝ, 0 < N ∧ N = ∫ η in Ch h, foldE h f η * ‖∑ j, c j * gwave h (m j) η‖ ^ 2 ∧
        (cD - x2) * N ≤ foldE h f ω * ‖∑ j, c j * gwave h (m j) ω‖ ^ 2 ∧
        ∫ η in Ch h ∩ {η | R < distH h (η - ω)}, foldE h f η * ‖∑ j, c j * gwave h (m j) η‖ ^ 2 ≤ x2 * N) :
    cD - x2 ≤ diagPi_56g h m f ω ∧
      ∫ η in Ch h ∩ {η | R < distH h (η - ω)}, ‖kerPi_56g h m f ω η‖ ^ 2 ≤ 2 * (x1 + x2) + 2 * (C₀ * x2) := by
  obtain ⟨c, N, hN, hNe, hlo, hta⟩ := hT
  simp only [← uV_sq_58e hf hpos (m := m)] at hNe hlo hta
  obtain ⟨h1, h2⟩ := ker_loc_58e hh hf hpos hm c hN hNe.symm ω
  have h3 : cD - x2 ≤ ‖uV_58e h m f c ω‖ ^ 2 / N := by rw [le_div_iff₀ hN]; exact hlo
  have hTm : MeasurableSet {η : E | R < distH h (η - ω)} :=
    measurableSet_lt measurable_const ((continuous_distH_58e h).comp (continuous_id.sub continuous_const)).measurable
  refine ⟨h3.trans h1, (h2 _ hTm).trans ?_⟩
  have h4 : ‖uV_58e h m f c ω‖ ^ 2 / N ^ 2 * ∫ η in Ch h ∩ {η | R < distH h (η - ω)}, ‖uV_58e h m f c η‖ ^ 2 ≤ C₀ * x2 := by
    calc _ ≤ ‖uV_58e h m f c ω‖ ^ 2 / N ^ 2 * (x2 * N) := mul_le_mul_of_nonneg_left hta (by positivity)
      _ = ‖uV_58e h m f c ω‖ ^ 2 / N * x2 := by field_simp
      _ ≤ C₀ * x2 := mul_le_mul_of_nonneg_right (h1.trans hC₀) hx2
  linarith

omit hm in
/-- `Π_h` is jointly measurable. -/
lemma kerPi_meas_58e : Measurable fun z : E × E => kerPi_56g h m f z.1 z.2 := by
  unfold kerPi_56g
  have hF : Measurable (foldE (d := d) h f) := (measurable_foldSum hf.measurable h).comp (WithLp.measurable_ofLp ..)
  have hv : ∀ k, Measurable (vFun_56g h m f k) := fun k =>
    (Complex.measurable_ofReal.comp hF.sqrt).mul (continuous_gwave h (m k)).measurable
  exact Finset.measurable_sum _ fun k _ => Finset.measurable_sum _ fun l _ => measurable_const.mul
    (((hv k).comp measurable_fst).mul (Complex.continuous_conj.measurable.comp ((hv l).comp measurable_snd)))

end Ker

end MLEJets.Bridge
#print axioms MLEJets.Bridge.fisher_dbl_58e
#print axioms MLEJets.Bridge.ker_cs_58e
#print axioms MLEJets.Bridge.loc_of_taper_58e
#print axioms MLEJets.Bridge.kerPi_meas_58e
