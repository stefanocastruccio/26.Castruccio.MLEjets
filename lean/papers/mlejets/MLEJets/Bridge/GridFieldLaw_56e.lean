import MLEJets.Bridge.FieldIndep_56e
import MLEJets.Bridge.GridCentNuisFieldU_51j
import GaussianLean.KarhunenLoeve.SpectralEquiv
import MLEJets.Bridge.P3FieldEquivD18

/-!
# The law of the grid data and the laws of the field

* `specMeas_56e f`: the spectral measure `f(ω)dω` on `ℝ^d`;
* `sig_eq_spectralCov_56e`: for a folded covariance model, wherever `F n u η` is the folding of `f`, `Σₙ(u,η)` is the
  covariance matrix of the stationary field with spectral density `f` on the grid; `law_eq_field_56e`: so the data law
  at `(u,η)` is the law of that field on the grid;
* `fieldEquiv_of_log_56e`: two spectral densities with the same power-law bounds and `|log(f'/f)| ≤ K(1+|ω|)^{-γ'}`,
  `γ' > d/2`, give equivalent laws of the field on bounded sets (spectral Feldman-Hájek).

No `sorry`, no `axiom`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace MLEJets.Bridge

open Real MeasureTheory Filter Topology Matrix Metric GaussianLean GaussianLean.Skeleton GaussianLean.TaperGrid Set
open scoped InnerProductSpace ENNReal

variable {q r d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The spectral measure `f(ω)dω` on `ℝ^d`. -/
def specMeas_56e (f : (Fin d → ℝ) → ℝ) : Measure E :=
  volume.withDensity fun ω => ENNReal.ofReal (f (WithLp.ofLp ω))

/-- A nonnegative measurable density with `f ≤ K(1+|ω|)^{-s}`, `s > d`. -/
structure SpecDens_56e (f : (Fin d → ℝ) → ℝ) : Prop where
  nonneg : ∀ ξ, 0 ≤ f ξ
  meas : Measurable f
  decay : ∃ s : ℝ, (d : ℝ) < s ∧ ∃ K : ℝ, ∀ ξ, f ξ ≤ K * (1 + ‖ξ‖) ^ (-s)

namespace SpecDens_56e

variable {f : (Fin d → ℝ) → ℝ} (hf : SpecDens_56e f)
include hf

lemma integrable : Integrable f := by
  obtain ⟨s, hs, K, hK⟩ := hf.decay
  have hs' : ((Module.finrank ℝ (Fin d → ℝ) : ℕ) : ℝ) < s := by rw [Module.finrank_fin_fun]; exact hs
  refine ((integrable_one_add_norm (μ := (volume : Measure (Fin d → ℝ))) hs').const_mul K).mono'
    hf.meas.aestronglyMeasurable (Eventually.of_forall fun ξ => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (hf.nonneg ξ)]; exact hK ξ

lemma integrable_E : Integrable (fun ω : E => f (WithLp.ofLp ω)) :=
  (PiLp.volume_preserving_ofLp (ι := Fin d)).integrable_comp_emb
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurableEmbedding |>.2 hf.integrable

lemma isFiniteMeasure : IsFiniteMeasure (specMeas_56e f) := isFiniteMeasure_withDensity_ofReal hf.integrable_E.2

lemma spectralCov_eq (v : E) :
    spectralCov (specMeas_56e f) v = ∫ ξ : Fin d → ℝ, cos (∑ j, ξ j * WithLp.ofLp v j) * f ξ := by
  have hm : Measurable fun ω : E => f (WithLp.ofLp ω) := hf.meas.comp (PiLp.continuous_ofLp 2 _).measurable
  rw [spectralCov, specMeas_56e, integral_withDensity_eq_integral_toReal_smul₀
    hm.ennreal_ofReal.aemeasurable (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have e : ∀ ω : E, (ENNReal.ofReal (f (WithLp.ofLp ω))).toReal • cos ⟪ω, v⟫_ℝ =
      cos (∑ j, WithLp.ofLp ω j * WithLp.ofLp v j) * f (WithLp.ofLp ω) := by
    intro ω
    rw [ENNReal.toReal_ofReal (hf.nonneg _), smul_eq_mul, mul_comm, PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial]
    congr 2
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  simp_rw [e]
  exact (PiLp.volume_preserving_ofLp (ι := Fin d)).integral_comp
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurableEmbedding
    (fun ξ => cos (∑ j, ξ j * WithLp.ofLp v j) * f ξ)

end SpecDens_56e

/-- **The folded covariance is the covariance of the field on the grid**, at every `(u,η)` where the folded density is
the folding of `f`. -/
theorem sig_eq_spectralCov_56e (C : P3FoldCov q r d) {n : ℕ} (hh : 0 < C.h n) {u : P3Vec q} {η : P3Vec r}
    {f : (Fin d → ℝ) → ℝ} (hf : SpecDens_56e f)
    (hF : ∀ ω ∈ (Ch (C.h n) : Set E), C.F n u η ω = foldSum (C.h n) f (WithLp.ofLp ω))
    (hgrid : ∀ i, ∃ k : Fin d → ℤ, C.x n i = C.h n • GaussianLean.Poisson.zE k) (i j : Fin (C.N n)) :
    C.toCovData.Sig n u η i j = spectralCov (specMeas_56e f) (C.x n i - C.x n j) := by
  rw [hf.spectralCov_eq]
  set h := C.h n
  set v := C.x n i - C.x n j
  obtain ⟨s, hs, K, hKb⟩ := hf.decay
  have hint : IntegrableOn (foldSum h f) (ccell h) := by
    have h1 : IntegrableOn (fun ω : E => foldSum h f (WithLp.ofLp ω)) (Ch h : Set E) :=
      (C.F_int n u η).congr_fun hF (measurableSet_Ch h)
    rw [← (PiLp.volume_preserving_ofLp (ι := Fin d)).integrableOn_comp_preimage
      (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurableEmbedding]
    exact h1
  have hz : ∀ k, ∃ m : ℤ, WithLp.ofLp v k = h * m := fun k => by
    obtain ⟨ki, hki⟩ := hgrid i
    obtain ⟨kj, hkj⟩ := hgrid j
    refine ⟨ki k - kj k, ?_⟩
    simp only [v, hki, hkj, GaussianLean.Poisson.zE, WithLp.ofLp_sub, WithLp.ofLp_smul,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul, GaussianLean.Poisson.zvec_apply]
    push_cast; ring
  rw [integral_cos_mul_eq_foldSum hh hf.integrable hf.meas hf.nonneg
    (summable_fold_of_le hh hs hf.nonneg hKb) hint hz]
  show ∫ ω : E, cos ⟪ω, v⟫_ℝ * (Ch h : Set E).indicator (C.F n u η) ω = _
  have e : ∀ ω : E, cos ⟪ω, v⟫_ℝ * (Ch h : Set E).indicator (C.F n u η) ω =
      (ccell h).indicator (fun ξ => cos (∑ k, ξ k * WithLp.ofLp v k) * foldSum h f ξ) (WithLp.ofLp ω) := by
    intro ω
    have hc : cos ⟪ω, v⟫_ℝ = cos (∑ k, WithLp.ofLp ω k * WithLp.ofLp v k) := by
      rw [PiLp.inner_apply]
      simp only [RCLike.inner_apply, conj_trivial]
      exact congrArg cos (Finset.sum_congr rfl fun k _ => mul_comm _ _)
    by_cases hω : ω ∈ (Ch h : Set E)
    · have hω' : WithLp.ofLp ω ∈ ccell h := hω
      rw [indicator_of_mem hω, indicator_of_mem hω', hc, hF ω hω]
    · have hω' : WithLp.ofLp ω ∉ ccell h := hω
      rw [indicator_of_notMem hω, indicator_of_notMem hω', mul_zero]
  rw [← integral_indicator (measurableSet_ccell h)]
  refine (integral_congr_ae (Eventually.of_forall e)).trans ?_
  exact (PiLp.volume_preserving_ofLp (ι := Fin d)).integral_comp
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurableEmbedding _

/-- `P` is the law of `(Y(xᵢ))ᵢ`, `Y` the centred stationary Gaussian field with spectral density `f`. -/
def IsFieldDataLaw_56e {k : ℕ} (P : Measure (Fin k → ℝ)) (x : Fin k → E) (f : (Fin d → ℝ) → ℝ) : Prop :=
  ∃ _ : IsFiniteMeasure (specMeas_56e f), P = (gaussianField (specMeas_56e f)).map (fieldEval x)

theorem law_eq_field_56e (C : P3FoldCov q r d) {n : ℕ} (hh : 0 < C.h n) {u : P3Vec q} {η : P3Vec r}
    {f : (Fin d → ℝ) → ℝ} (hf : SpecDens_56e f)
    (hF : ∀ ω ∈ (Ch (C.h n) : Set E), C.F n u η ω = foldSum (C.h n) f (WithLp.ofLp ω))
    (hgrid : ∀ i, ∃ k : Fin d → ℤ, C.x n i = C.h n • GaussianLean.Poisson.zE k) :
    IsFieldDataLaw_56e (C.toCovData.law n u η) (C.x n) f := by
  have := hf.isFiniteMeasure
  exact ⟨this, (map_eval_gaussianField (specMeas_56e f) (C.x n) (C.toCovData.Sig_pd n u η).posSemidef
    (sig_eq_spectralCov_56e C hh hf hF hgrid)).symm⟩

/-- **Equivalence of the laws of the field on a bounded set** for spectral densities with the same power law and
`|log(f'/f)| ≤ K(1+|ω|)^{-γ'}`, `2γ' > d`. -/
theorem fieldEquiv_of_log_56e {f f' : (Fin d → ℝ) → ℝ} (hf : SpecDens_56e f) (hf' : SpecDens_56e f')
    {c C c' C' s γ' K : ℝ} (hc : 0 < c) (hc' : 0 < c') (hs : 0 ≤ s) (hγ : (d : ℝ) < 2 * γ') (hK : 0 ≤ K)
    (hlo : ∀ ω : E, c * (1 + ‖ω‖) ^ (-s) ≤ f (WithLp.ofLp ω)) (hhi : ∀ ω : E, f (WithLp.ofLp ω) ≤ C * (1 + ‖ω‖) ^ (-s))
    (hlo' : ∀ ω : E, c' * (1 + ‖ω‖) ^ (-s) ≤ f' (WithLp.ofLp ω))
    (hhi' : ∀ ω : E, f' (WithLp.ofLp ω) ≤ C' * (1 + ‖ω‖) ^ (-s))
    (hlog : ∀ ω : E, |Real.log (f' (WithLp.ofLp ω)) - Real.log (f (WithLp.ofLp ω))| ≤ K * (1 + ‖ω‖) ^ (-γ'))
    {Dd : Set E} (hDd : Bornology.IsBounded Dd) [IsFiniteMeasure (specMeas_56e f)] [IsFiniteMeasure (specMeas_56e f')] :
    AsymptoticStats.FieldEquiv (specMeas_56e f) Dd (gaussianField (specMeas_56e f')) := by
  have hp : ∀ (ω : E) (t : ℝ), 0 < (1 + ‖ω‖) ^ t := fun ω t => Real.rpow_pos_of_pos (by positivity) _
  have hfp : ∀ ω : E, 0 < f (WithLp.ofLp ω) := fun ω => (mul_pos hc (hp ω _)).trans_le (hlo ω)
  have hfp' : ∀ ω : E, 0 < f' (WithLp.ofLp ω) := fun ω => (mul_pos hc' (hp ω _)).trans_le (hlo' ω)
  have hγ0 : 0 ≤ γ' := by have := Nat.cast_nonneg (α := ℝ) d; linarith
  set B := Real.exp K * K
  have hrel : ∀ ω : E, |f' (WithLp.ofLp ω) / f (WithLp.ofLp ω) - 1| ≤ B * (1 + ‖ω‖) ^ (-γ') := by
    intro ω
    set a := Real.log (f' (WithLp.ofLp ω)) - Real.log (f (WithLp.ofLp ω))
    have e1 : f' (WithLp.ofLp ω) / f (WithLp.ofLp ω) = Real.exp a := by
      rw [Real.exp_sub, Real.exp_log (hfp ω), Real.exp_log (hfp' ω)]
    have h1 : (1 + ‖ω‖) ^ (-γ') ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg ω]) (by linarith)
    have ha : |a| ≤ K := (hlog ω).trans (mul_le_of_le_one_right hK h1)
    rw [e1]
    calc |Real.exp a - 1| ≤ Real.exp |a| * |a| := abs_exp_sub_one_le_51j a
      _ ≤ Real.exp K * (K * (1 + ‖ω‖) ^ (-γ')) :=
          mul_le_mul (Real.exp_le_exp.2 ha) (hlog ω) (abs_nonneg _) (Real.exp_pos _).le
      _ = B * (1 + ‖ω‖) ^ (-γ') := by ring
  have hint : Integrable (fun ω : E => B ^ 2 * (1 + ‖ω‖) ^ (-(2 * γ'))) := by
    refine (integrable_one_add_norm ?_).const_mul _
    rw [finrank_euclideanSpace_fin]; exact hγ
  have hL2 : ∫⁻ ω : E, ENNReal.ofReal ((f' (WithLp.ofLp ω) / f (WithLp.ofLp ω) - 1) ^ 2) < ⊤ := by
    refine lt_of_le_of_lt (lintegral_mono fun ω => ENNReal.ofReal_le_ofReal ?_) hint.lintegral_lt_top
    have hw : ((1 + ‖ω‖) ^ (-γ')) ^ 2 = (1 + ‖ω‖) ^ (-(2 * γ')) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; ring_nf
    calc _ = |f' (WithLp.ofLp ω) / f (WithLp.ofLp ω) - 1| ^ 2 := (sq_abs _).symm
      _ ≤ (B * (1 + ‖ω‖) ^ (-γ')) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hrel ω) 2
      _ = _ := by rw [mul_pow, hw]
  have hm : ∀ {g : (Fin d → ℝ) → ℝ}, SpecDens_56e g → Measurable fun ω : E => g (WithLp.ofLp ω) := fun hg =>
    hg.meas.comp (PiLp.continuous_ofLp 2 _).measurable
  have i1 := isFiniteMeasure_spectralMeasure (volume : Measure E) hf.integrable_E
  have i2 := isFiniteMeasure_spectralMeasure (volume : Measure E) hf'.integrable_E
  obtain ⟨h1, h2⟩ := fieldLaw_trim_equiv_of_powerLaw (V := E) (hm hf) hf.integrable_E (hm hf') hf'.integrable_E
    hc hc' hs hlo hhi hlo' hhi' hL2 hDd (U := Dd)
  exact ⟨trim_ac_congr (sigmaU_eq_fieldSigma Dd) _ _ h1, trim_ac_congr (sigmaU_eq_fieldSigma Dd) _ _ h2⟩

end MLEJets.Bridge
