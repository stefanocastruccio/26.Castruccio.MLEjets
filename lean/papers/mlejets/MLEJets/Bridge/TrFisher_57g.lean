import MLEJets.Bridge.TrSetting_57g
import GaussianLean.Traces.SpecCovDeriv
import AsymptoticStats.GaussianFisherTrace

/-!
# The Fisher information of a spectral family, `lem:tr-rep`(b)

Parameters `p ∈ ℝ^q` of the spectral density and the noise variance `σ_ε²`; index set `Option (Fin q)`: `some a` for `p_a`,
`none` for `σ_ε²`. `SpecFam_57g fam θ`: the hypotheses of `lem:tr-rep`(b) (`fam θ = f₀` the truth): near `θ` the densities are
measurable, even, `p ↦ f_p(ω)` is differentiable with `|∇_pf_p| ≤ F` integrable, and `∫s_a²f₀ < ∞`, `s_a = ∂_a log f_p` at `θ`.

`fisher_57g fam θ s t`: the Fisher information matrix `(E₀[∂_iℓ ∂_jℓ])_{ij}`, `ℓ` the log-density of `N(0,Σ_{p,σ_ε²})`,
derivatives at the truth. `fisher_eq_57g`: `I_{ij} = ½tr(Σ₀⁻¹M[S_i]Σ₀⁻¹M[S_j])` with `S_a = s_a ⊕ 0`, `S_ε = 0 ⊕ σ_ε^{-2}`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace MLEJets.TrR57g

open MeasureTheory ProbabilityTheory Matrix GaussianLean GaussianLean.Density MLEJets.TraceR56g Filter Topology
open scoped InnerProductSpace

variable {d n q : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- `s_a = ∂_a log f_p` at `p = θ` (derivative along `e_a`). -/
def score_57g (fam : (Fin q → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ) (θ : Fin q → ℝ) (a : Fin q)
    (ω : EuclideanSpace ℝ (Fin d)) : ℝ :=
  deriv (fun τ : ℝ => Real.log (fam (θ + τ • Pi.single a 1) ω)) 0

/-- The hypotheses of `lem:tr-rep`(b). -/
structure SpecFam_57g (fam : (Fin q → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ) (θ : Fin q → ℝ) : Prop where
  dens : Dens_57g (fam θ)
  near : ∃ ε > 0, ∃ F : EuclideanSpace ℝ (Fin d) → ℝ, Integrable F ∧
    ∀ p ∈ Metric.ball θ ε, Measurable (fam p) ∧ (∀ ω, fam p (-ω) = fam p ω) ∧
      ∀ ω, DifferentiableAt ℝ (fun p => fam p ω) p ∧ ‖fderiv ℝ (fun p => fam p ω) p‖ ≤ F ω
  sq : ∀ a, Integrable fun ω => score_57g fam θ a ω ^ 2 * fam θ ω

/-- The covariance matrix at density `f_p` and noise variance `v`. -/
def covP_57g (fam : (Fin q → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ) (t : Fin n → EuclideanSpace ℝ (Fin d))
    (p : Fin q → ℝ) (v : ℝ) : Matrix (Fin n) (Fin n) ℝ := specCov volume t (fam p) + v • 1

/-- The covariance along the `i`-th coordinate through the truth `(θ, σ_ε² = s²)`. -/
def covCurve_57g (fam : (Fin q → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ) (θ : Fin q → ℝ) (s : ℝ)
    (t : Fin n → EuclideanSpace ℝ (Fin d)) : Option (Fin q) → ℝ → Matrix (Fin n) (Fin n) ℝ
  | some a, τ => covP_57g fam t (θ + τ • Pi.single a 1) (s ^ 2)
  | none, τ => covP_57g fam t θ (s ^ 2 + τ)

/-- **The Fisher information matrix at the truth.** -/
def fisher_57g (fam : (Fin q → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ) (θ : Fin q → ℝ) (s : ℝ)
    (t : Fin n → EuclideanSpace ℝ (Fin d)) : Matrix (Option (Fin q)) (Option (Fin q)) ℝ :=
  Matrix.of fun i j => ∫ y, deriv (fun τ => Real.log (mvGaussianPDFReal (covCurve_57g fam θ s t i τ) y)) 0 *
    deriv (fun τ => Real.log (mvGaussianPDFReal (covCurve_57g fam θ s t j τ) y)) 0
      ∂multivariateGaussian 0 (Sig0_57g (fam θ) s t)

/-- `S_a = s_a ⊕ 0`, `S_ε = 0 ⊕ σ_ε^{-2}`: first component. -/
def symS1_57g (fam : (Fin q → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ) (θ : Fin q → ℝ) : Option (Fin q) →
    EuclideanSpace ℝ (Fin d) → ℝ
  | some a => score_57g fam θ a
  | none => fun _ => 0

/-- Second component (a constant). -/
def symS2_57g (s : ℝ) : Option (Fin q) → ℝ
  | some _ => 0
  | none => (s ^ 2)⁻¹

variable {fam : (Fin q → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ} {θ : Fin q → ℝ} {s : ℝ}
  {t : Fin n → EuclideanSpace ℝ (Fin d)}

lemma line_57g (a : Fin q) (τ : ℝ) : HasDerivAt (fun τ : ℝ => θ + τ • Pi.single a (1 : ℝ)) (Pi.single a 1) τ := by
  simpa using ((hasDerivAt_id τ).smul_const (Pi.single a (1 : ℝ) : Fin q → ℝ)).const_add θ

/-- `∂_af_p = s_af₀` at the truth. -/
lemma hasDerivAt_fam_57g (h : SpecFam_57g fam θ) (a : Fin q) (ω : E) :
    HasDerivAt (fun τ : ℝ => fam (θ + τ • Pi.single a 1) ω) (score_57g fam θ a ω * fam θ ω) 0 := by
  obtain ⟨ε, hε, F, _, hb⟩ := h.near
  have hd := ((hb θ (Metric.mem_ball_self hε)).2.2 ω).1
  have h1 : HasDerivAt (fun τ : ℝ => fam (θ + τ • Pi.single a 1) ω)
      (fderiv ℝ (fun p => fam p ω) θ (Pi.single a 1)) 0 := by
    have hd' : HasFDerivAt (fun p => fam p ω) (fderiv ℝ (fun p => fam p ω) θ) (θ + (0 : ℝ) • Pi.single a 1) := by
      simpa using hd.hasFDerivAt
    exact hd'.comp_hasDerivAt (0 : ℝ) (line_57g a 0)
  have hp := (h.dens.pos ω).ne'
  have h2 : score_57g fam θ a ω = fderiv ℝ (fun p => fam p ω) θ (Pi.single a 1) / fam θ ω := by
    have := (h1.log (by simpa using hp)).deriv
    simpa [score_57g] using this
  rw [h2, div_mul_cancel₀ _ hp]; exact h1

lemma score_lim_57g (h : SpecFam_57g fam θ) (a : Fin q) (ω : E) :
    Tendsto (fun k : ℕ => (fam (θ + ((k : ℝ) + 1)⁻¹ • Pi.single a 1) ω - fam θ ω) / ((k : ℝ) + 1)⁻¹) atTop
      (𝓝 (score_57g fam θ a ω * fam θ ω)) := by
  have h1 := (hasDerivAt_iff_tendsto_slope.1 (hasDerivAt_fam_57g h a ω))
  have hk : Tendsto (fun k : ℕ => ((k : ℝ) + 1)⁻¹) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun k => ?_⟩
    · simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    · exact (inv_pos.2 (by positivity : (0 : ℝ) < (k : ℝ) + 1)).ne'
  refine (h1.comp hk).congr fun k => ?_
  simp [slope_def_field]

lemma near_seq_57g {ε : ℝ} (hε : 0 < ε) (a : Fin q) :
    ∃ K : ℕ, ∀ k : ℕ, θ + (((k + K : ℕ) : ℝ) + 1)⁻¹ • Pi.single a (1 : ℝ) ∈ Metric.ball θ ε := by
  obtain ⟨K, hK⟩ := exists_nat_one_div_lt hε
  refine ⟨K, fun k => ?_⟩
  rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, Pi.norm_single, norm_one,
    mul_one, abs_of_pos (by positivity)]
  refine lt_of_le_of_lt ?_ hK
  rw [one_div]
  refine inv_anti₀ (by positivity) ?_
  push_cast; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]

/-- `s_a` is a symbol. -/
lemma symb_score_57g (h : SpecFam_57g fam θ) (a : Fin q) : Symb_57g (fam θ) (score_57g fam θ a) := by
  obtain ⟨ε, hε, F, _, hb⟩ := h.near
  obtain ⟨K, hK⟩ := near_seq_57g (θ := θ) hε a
  have hlim : ∀ ω, Tendsto (fun k : ℕ => (fam (θ + (((k + K : ℕ) : ℝ) + 1)⁻¹ • Pi.single a 1) ω - fam θ ω) /
      (((k + K : ℕ) : ℝ) + 1)⁻¹) atTop (𝓝 (score_57g fam θ a ω * fam θ ω)) := fun ω =>
    (score_lim_57g h a ω).comp (tendsto_add_atTop_nat K)
  have hdiv : score_57g fam θ a = fun ω => (score_57g fam θ a ω * fam θ ω) / fam θ ω := by
    funext ω; rw [mul_div_cancel_right₀ _ (h.dens.pos ω).ne']
  refine ⟨?_, fun ω => ?_, h.sq a⟩
  · rw [hdiv]
    refine Measurable.div ?_ h.dens.measurable
    exact measurable_of_tendsto_metrizable
      (fun k => (((hb _ (hK k)).1.sub h.dens.measurable).div_const _)) (tendsto_pi_nhds.2 hlim)
  · have h1 : score_57g fam θ a (-ω) * fam θ (-ω) = score_57g fam θ a ω * fam θ ω := by
      refine tendsto_nhds_unique (hlim (-ω)) ((hlim ω).congr fun k => ?_)
      rw [(hb _ (hK k)).2.1, h.dens.even]
    rw [h.dens.even] at h1
    exact mul_right_cancel₀ (h.dens.pos ω).ne' h1

lemma symS_symb_57g (h : SpecFam_57g fam θ) (i : Option (Fin q)) : Symb_57g (fam θ) (symS1_57g fam θ i) := by
  cases i with
  | some a => exact symb_score_57g h a
  | none => exact symb_const_57g h.dens 0

/-- **`∂_iΣ = M[S_i]`** (dominated convergence). -/
lemma hasDerivAt_covCurve_57g (h : SpecFam_57g fam θ) (i : Option (Fin q)) (hi : i = none → s ≠ 0) :
    HasDerivAt (covCurve_57g fam θ s t i) (Mmat_57g (fam θ) s t (symS1_57g fam θ i) (symS2_57g s i)) 0 := by
  cases i with
  | none =>
    have hs := hi rfl
    have e : Mmat_57g (fam θ) s t (symS1_57g fam θ (none : Option (Fin q))) (symS2_57g s (none : Option (Fin q))) = 1 := by
      have h0 : specCov volume t (fun ω => symS1_57g fam θ (none : Option (Fin q)) ω * fam θ ω) = 0 := by
        ext j k; simp [specCov, symS1_57g]
      rw [Mmat_57g, h0, zero_add, symS2_57g, inv_mul_cancel₀ (pow_ne_zero 2 hs), one_smul]
    rw [e]
    refine hasDerivAt_of_hasDerivAt_entry fun j k => ?_
    have h1 : HasDerivAt (fun τ : ℝ => specCov volume t (fam θ) j k + (s ^ 2 + τ) * (1 : Matrix (Fin n) (Fin n) ℝ) j k)
        (1 * (1 : Matrix (Fin n) (Fin n) ℝ) j k) 0 :=
      (((hasDerivAt_id (0 : ℝ)).const_add (s ^ 2)).mul_const _).const_add _
    rw [one_mul] at h1
    exact h1
  | some a =>
    obtain ⟨ε, hε, F, hF, hb⟩ := h.near
    have hsm := symb_score_57g h a
    have hball : ∀ τ ∈ Metric.ball (0 : ℝ) ε, θ + τ • Pi.single a (1 : ℝ) ∈ Metric.ball θ ε := by
      intro τ hτ
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Pi.norm_single, norm_one, mul_one]
      simpa using hτ
    have hlip : ∀ ω, ∀ τ ∈ Metric.ball (0 : ℝ) ε,
        |fam (θ + τ • Pi.single a 1) ω - fam (θ + (0 : ℝ) • Pi.single a 1) ω| ≤ F ω * |τ| := by
      intro ω τ hτ
      have := (convex_ball θ ε).norm_image_sub_le_of_norm_hasFDerivWithin_le (𝕜 := ℝ) (f := fun p => fam p ω)
        (f' := fun p => fderiv ℝ (fun p => fam p ω) p) (C := F ω)
        (fun p hp => ((hb p hp).2.2 ω).1.hasFDerivAt.hasFDerivWithinAt) (fun p hp => ((hb p hp).2.2 ω).2)
        (Metric.mem_ball_self hε) (hball τ hτ)
      simpa [norm_smul, Pi.norm_single] using this
    have h1 := hasDerivAt_specCov (μ := volume) t (w := fun τ : ℝ => fam (θ + τ • Pi.single a 1))
      (w' := fun ω => score_57g fam θ a ω * fam θ ω) (b := F) hε
      (fun τ hτ => (hb _ (hball τ hτ)).1.aestronglyMeasurable) (by simpa using h.dens.integrable)
      (hsm.measurable.mul h.dens.measurable).aestronglyMeasurable hF (Eventually.of_forall hlip)
      (Eventually.of_forall fun ω => hasDerivAt_fam_57g h a ω)
    have e : Mmat_57g (fam θ) s t (symS1_57g fam θ (some a)) (symS2_57g s (some a)) =
        specCov volume t fun ω => score_57g fam θ a ω * fam θ ω := by simp [Mmat_57g, symS1_57g, symS2_57g]
    rw [e]
    refine hasDerivAt_of_hasDerivAt_entry fun j k => ?_
    have h2 := (hasDerivAt_entry_of_hasDerivAt h1 j k).add_const (((s ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)) j k)
    exact h2

/-- **`I_{ij} = ½tr(Σ₀⁻¹M[S_i]Σ₀⁻¹M[S_j])`.** -/
theorem fisher_eq_57g (h : SpecFam_57g fam θ) (ht : GoodPts_57g s t) (i j : Option (Fin q)) (hi : i = none → s ≠ 0)
    (hj : j = none → s ≠ 0) : fisher_57g fam θ s t i j =
      (1 / 2) * ((Sig0_57g (fam θ) s t)⁻¹ * Mmat_57g (fam θ) s t (symS1_57g fam θ i) (symS2_57g s i) *
        (Sig0_57g (fam θ) s t)⁻¹ * Mmat_57g (fam θ) s t (symS1_57g fam θ j) (symS2_57g s j)).trace := by
  have h0 : ∀ i : Option (Fin q), covCurve_57g fam θ s t i 0 = Sig0_57g (fam θ) s t := by
    intro i; cases i <;> simp [covCurve_57g, covP_57g, Sig0_57g]
  exact AsymptoticStats.gaussian_fisher_trace (Sig0_posDef_57g h.dens ht) (h0 i) (h0 j)
    (hasDerivAt_covCurve_57g h i hi) (hasDerivAt_covCurve_57g h j hj) (Mmat_transpose_57g _ _) (Mmat_transpose_57g _ _)

end MLEJets.TrR57g
