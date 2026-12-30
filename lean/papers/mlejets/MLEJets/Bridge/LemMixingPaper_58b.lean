import AsymptoticStats.FieldMixing

/-!
# `lem:mixing` (supp/tool_lik.tex) for the whole second Wiener chaos of `H_D`

`P₀ = gaussianField μ` (stationary centred Gaussian field, finite spectral measure `μ`; `μ = f₀dω` in the paper), `Y(t)(ω) = ω t`,
`H_D = gaussianSpace μ D` (closed span of `{Y(t) : t ∈ D}` in `L²(P₀)`), `𝓕_D = fieldSigma D`.

* `chaos2_58b S`: **the second Wiener chaos** of a Gaussian space `S ⊂ L²(P)`: the closed linear span in `L²(P)` of
  `{ξ²-1 : ξ ∈ S, ‖ξ‖ = 1}` (`ξ²-1 = H₂(ξ)`; the usual definition, as in Nourdin–Peccati 2012); infinite sums are allowed.
  `wick_mem_58b`: it contains `ξη - E[ξη]` for all `ξ, η ∈ S`;
* `span_rep_58b`: a finite linear combination of such `ξ²-1` is a.s. `∑_kλ_k(ζ_k²-1)` with `ζ ⊂ S` orthonormal;
* **`lem_mixing_paper_58b`**: the lemma.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace MLEJets.Mixing58b

open MeasureTheory ProbabilityTheory Filter Topology Complex GaussianLean AsymptoticStats
open scoped InnerProductSpace

section General

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The variables `ξ²-1`, `ξ ∈ S`, `‖ξ‖ = 1`, as elements of `L²(P)`. -/
def hermite2_58b (S : Submodule ℝ (Lp ℝ 2 P)) : Set (Lp ℝ 2 P) :=
  {Z | ∃ ξ ∈ S, ‖ξ‖ = 1 ∧ Z =ᵐ[P] fun ω => ξ ω ^ 2 - 1}

/-- **The second Wiener chaos of `S`**: the closed linear span of `{ξ²-1 : ξ ∈ S, ‖ξ‖ = 1}` in `L²(P)`. -/
def chaos2_58b (S : Submodule ℝ (Lp ℝ 2 P)) : Submodule ℝ (Lp ℝ 2 P) := (Submodule.span ℝ (hermite2_58b S)).topologicalClosure

lemma norm_sq_eq_58b (Z : Lp ℝ 2 P) : ‖Z‖ ^ 2 = ∫ ω, Z ω ^ 2 ∂P := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  simp [sq]

lemma int_sq_58b (Z : Lp ℝ 2 P) : Integrable (fun ω => Z ω ^ 2) P := (Lp.memLp Z).integrable_sq

/-- `ξ²-‖ξ‖² ∈ L²` for a centred Gaussian `ξ`, and it lies in the span. -/
lemma sq_mem_58b (S : Submodule ℝ (Lp ℝ 2 P)) (hS : ∀ X ∈ S, IsCenteredGaussianL2 X) {ξ : Lp ℝ 2 P} (hξ : ξ ∈ S) :
    ∃ Z ∈ Submodule.span ℝ (hermite2_58b S), Z =ᵐ[P] fun ω => ξ ω ^ 2 - ‖ξ‖ ^ 2 := by
  rcases eq_or_ne ξ 0 with h0 | h0
  · refine ⟨0, Submodule.zero_mem _, ?_⟩
    subst h0
    filter_upwards [Lp.coeFn_zero ℝ 2 P] with ω hω; simp
  · have hn : ‖ξ‖ ≠ 0 := norm_ne_zero_iff.2 h0
    set e : Lp ℝ 2 P := ‖ξ‖⁻¹ • ξ
    have he : e ∈ S := S.smul_mem _ hξ
    have hen : ‖e‖ = 1 := by simp only [e]; rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
    have hlaw : P.map e = gaussianReal 0 1 := by have := hS e he; rwa [IsCenteredGaussianL2, hen, one_pow, Real.toNNReal_one] at this
    have hm : MemLp (fun ω => e ω ^ 2 - 1) 2 P := by
      have h1 : MemLp (fun x : ℝ => x ^ 2 - 1) 2 (gaussianReal 0 1) := by
        have h2 : MemLp (fun x : ℝ => x ^ 2) 2 (gaussianReal 0 1) := by
          have h3 := (memLp_id_gaussianReal (μ := 0) (v := 1) 4)
          rw [memLp_two_iff_integrable_sq (by fun_prop)]
          have h4 := h3.integrable_norm_pow (by norm_num : (4 : ℕ) ≠ 0)
          refine h4.congr (Eventually.of_forall fun x => ?_)
          simp only [id, Real.norm_eq_abs]; rw [show |x| ^ 4 = (|x| ^ 2) ^ 2 by ring, sq_abs]
        exact h2.sub (memLp_const 1)
      rw [← hlaw] at h1
      exact h1.comp_of_map (aemeasurable_Lp e)
    refine ⟨(‖ξ‖ ^ 2) • hm.toLp _, Submodule.smul_mem _ _ (Submodule.subset_span ⟨e, he, hen, hm.coeFn_toLp⟩), ?_⟩
    filter_upwards [Lp.coeFn_smul (‖ξ‖ ^ 2) (hm.toLp _), hm.coeFn_toLp, Lp.coeFn_smul ‖ξ‖⁻¹ ξ] with ω h1 h2 h3
    rw [h1, Pi.smul_apply, h2, h3, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    field_simp

/-- `ξη - E[ξη]` lies in the second chaos (`ξ, η ∈ S`). -/
theorem wick_mem_58b (S : Submodule ℝ (Lp ℝ 2 P)) (hS : ∀ X ∈ S, IsCenteredGaussianL2 X) {ξ η Z : Lp ℝ 2 P} (hξ : ξ ∈ S)
    (hη : η ∈ S) (hZ : Z =ᵐ[P] fun ω => ξ ω * η ω - ∫ x, ξ x * η x ∂P) : Z ∈ chaos2_58b S := by
  obtain ⟨Z1, h1, e1⟩ := sq_mem_58b S hS (S.add_mem hξ hη)
  obtain ⟨Z2, h2, e2⟩ := sq_mem_58b S hS (S.sub_mem hξ hη)
  have h3 : Z = (1 / 4 : ℝ) • (Z1 - Z2) := by
    refine Lp.ext ?_
    filter_upwards [hZ, e1, e2, Lp.coeFn_smul (1 / 4 : ℝ) (Z1 - Z2), Lp.coeFn_sub Z1 Z2, Lp.coeFn_add ξ η, Lp.coeFn_sub ξ η] with
      ω a1 a2 a3 a4 a5 a6 a7
    have hi : ∫ x, ξ x * η x ∂P = ⟪ξ, η⟫_ℝ := by
      rw [L2.inner_def]; exact integral_congr_ae (Eventually.of_forall fun x => by simp [mul_comm])
    rw [a1, a4, Pi.smul_apply, a5, Pi.sub_apply, a2, a3, a6, a7, Pi.add_apply, Pi.sub_apply, hi, norm_add_sq_real,
      norm_sub_sq_real, smul_eq_mul]; ring
  rw [h3]
  exact Submodule.le_topologicalClosure _ (Submodule.smul_mem _ _ (Submodule.sub_mem _ h1 h2))

/-- **Finite combinations of `ξ²-1` are finite diagonal chaos sums.** -/
theorem span_rep_58b (S : Submodule ℝ (Lp ℝ 2 P)) {Z : Lp ℝ 2 P} (hZ : Z ∈ Submodule.span ℝ (hermite2_58b S)) :
    ∃ (m : ℕ) (lam : Fin m → ℝ) (ζ : Fin m → Lp ℝ 2 P), (∀ k, ζ k ∈ S) ∧ Orthonormal ℝ ζ ∧ Z =ᵐ[P] chaosTwoSum lam ζ := by
  obtain ⟨r, a, g, rfl⟩ := Submodule.mem_span_set'.1 hZ
  choose ξ hξS hξn hξ using fun j => (g j).2
  set W : Submodule ℝ (Lp ℝ 2 P) := Submodule.span ℝ (Set.range ξ)
  have hW : FiniteDimensional ℝ W := FiniteDimensional.span_of_finite ℝ (Set.finite_range ξ)
  have hWS : W ≤ S := Submodule.span_le.2 (by rintro _ ⟨j, rfl⟩; exact hξS j)
  set b := stdOrthonormalBasis ℝ W
  set N := Module.finrank ℝ W
  set Y : Fin N → Lp ℝ 2 P := fun i => (b i : Lp ℝ 2 P)
  have hY : Orthonormal ℝ Y := b.orthonormal.comp_linearIsometry W.subtypeₗᵢ
  set ξW : Fin r → W := fun j => ⟨ξ j, Submodule.subset_span ⟨j, rfl⟩⟩
  set c : Fin r → Fin N → ℝ := fun j i => ⟪b i, ξW j⟫_ℝ
  have hexp : ∀ j, ξ j = ∑ i, c j i • Y i := fun j => by
    have h1 := congrArg (fun w : W => (w : Lp ℝ 2 P)) (b.sum_repr' (ξW j))
    simpa [c, Y] using h1.symm
  have hc : ∀ j, ∑ i, c j i ^ 2 = 1 := fun j => by
    have h1 := b.sum_sq_norm_inner_right (ξW j)
    have h2 : ‖ξW j‖ = 1 := hξn j
    rw [h2, one_pow] at h1
    rw [← h1]; exact Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs]
  set A : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i k => ∑ j, a j * (c j i * c j k)
  have hA : A.IsHermitian := by
    ext i k; simp only [A, Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial]
    exact Finset.sum_congr rfl fun j _ => by ring
  obtain ⟨ζ, hζS, hζ, -, hae⟩ := exists_chaosTwoSum_eq_quadForm S Y (fun i => hWS (b i).2) hY A hA
  refine ⟨N, fun k => hA.eigenvalues k, ζ, hζS, hζ, ?_⟩
  have h1 : ∀ᵐ ω ∂P, ∀ j, (g j : Lp ℝ 2 P) ω = ξ j ω ^ 2 - 1 := ae_all_iff.2 hξ
  have h2 : ∀ᵐ ω ∂P, ∀ j, ξ j ω = ∑ i, c j i * Y i ω := by
    refine ae_all_iff.2 fun j => ?_
    have h3 : ∀ᵐ ω ∂P, ∀ i, (c j i • Y i : Lp ℝ 2 P) ω = c j i * Y i ω := ae_all_iff.2 fun i => by
      filter_upwards [Lp.coeFn_smul (c j i) (Y i)] with ω h; rw [h, Pi.smul_apply, smul_eq_mul]
    have h4 : ⇑(ξ j) =ᵐ[P] ⇑(∑ i, c j i • Y i : Lp ℝ 2 P) := by rw [← hexp j]
    filter_upwards [h4, Lp.coeFn_fun_finsetSum Finset.univ (fun i => c j i • Y i), h3] with ω k1 k2 k3
    rw [k1, k2]; exact Finset.sum_congr rfl fun i _ => k3 i
  have h5 : ∀ᵐ ω ∂P, ∀ j, (a j • (g j : Lp ℝ 2 P) : Lp ℝ 2 P) ω = a j * (g j : Lp ℝ 2 P) ω := ae_all_iff.2 fun j => by
    filter_upwards [Lp.coeFn_smul (a j) (g j : Lp ℝ 2 P)] with ω h; rw [h, Pi.smul_apply, smul_eq_mul]
  filter_upwards [hae, h1, h2, h5, Lp.coeFn_fun_finsetSum Finset.univ (fun j => a j • (g j : Lp ℝ 2 P))] with ω k1 k2 k3 k4 k5
  rw [k1, k5]
  have htr : A.trace = ∑ j, a j := by
    simp only [Matrix.trace, Matrix.diag_apply, A, Matrix.of_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.mul_sum, show ∑ i, c j i * c j i = ∑ i, c j i ^ 2 from Finset.sum_congr rfl fun i _ => (sq _).symm, hc, mul_one]
  have hq : ∑ i, ∑ k, A i k * Y i ω * Y k ω = ∑ j, a j * ξ j ω ^ 2 := by
    have h6 : ∀ j, a j * ξ j ω ^ 2 = ∑ i, ∑ k, a j * (c j i * c j k) * Y i ω * Y k ω := fun j => by
      rw [k3 j, sq, Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
    simp only [h6, A, Matrix.of_apply, Finset.sum_mul]
    rw [Finset.sum_congr rfl fun i _ => Finset.sum_comm, Finset.sum_comm]
  rw [hq, htr, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => by rw [k4 j, k2 j]; ring

/-- `∫|Z| ≤ 2ε` if `‖Z‖ ≤ ε`. -/
lemma int_abs_le_58b (Z : Lp ℝ 2 P) {ε : ℝ} (hε : 0 < ε) (h : ‖Z‖ ≤ ε) : ∫ ω, |Z ω| ∂P ≤ 2 * ε := by
  have h1 : ∀ ω, |Z ω| ≤ ε + ε⁻¹ * Z ω ^ 2 := fun ω => by
    have h2 : 0 ≤ ε⁻¹ * (|Z ω| - ε) ^ 2 := by positivity
    have h3 : ε⁻¹ * (|Z ω| - ε) ^ 2 = ε⁻¹ * Z ω ^ 2 - 2 * |Z ω| + ε := by rw [← sq_abs (Z ω)]; field_simp; ring
    have := abs_nonneg (Z ω)
    linarith
  have hi : Integrable (fun ω => ε + ε⁻¹ * Z ω ^ 2) P := (integrable_const _).add ((int_sq_58b Z).const_mul _)
  refine (integral_mono (((Lp.memLp Z).integrable (by norm_num)).abs) hi h1).trans ?_
  rw [integral_add (integrable_const _) ((int_sq_58b Z).const_mul _), integral_const_mul, ← norm_sq_eq_58b]
  have h4 : ‖Z‖ ^ 2 ≤ ε ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  have h5 : ε⁻¹ * ‖Z‖ ^ 2 ≤ ε := by rw [inv_mul_le_iff₀ hε]; nlinarith
  simp; linarith

lemma chaosTwoSum_mean_58b {m : ℕ} (lam : Fin m → ℝ) (ζ : Fin m → Lp ℝ 2 P) (hζ : Orthonormal ℝ ζ) :
    ∫ ω, chaosTwoSum lam ζ ω ∂P = 0 := by
  unfold chaosTwoSum
  have h0 : ∀ k, Integrable (fun ω => lam k * (ζ k ω ^ 2 - 1)) P := fun k =>
    ((int_sq_58b (ζ k)).sub (integrable_const 1)).const_mul (lam k)
  rw [integral_finsetSum _ fun k _ => h0 k]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [integral_const_mul, integral_sub (int_sq_58b (ζ k)) (integrable_const 1), ← norm_sq_eq_58b, hζ.1 k]; simp

end General

section Mix

variable {Ω : Type*} {mV : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- **`lem:mixing`, general form**: `S ⊂ L²(P)` a Gaussian space, `𝓥` a σ-algebra in whose `L¹` the exponentials `e^{iξ}`, `ξ ∈ S`, have dense
span. -/
theorem mixing_58b (S : Submodule ℝ (Lp ℝ 2 P)) (hS : ∀ X ∈ S, IsCenteredGaussianL2 X)
    (hd : ExpSpanDenseL1 S mV) (X : ℕ → Lp ℝ 2 P) (hX : ∀ n, X n ∈ chaos2_58b S) {σ2 : NNReal}
    (hvar : Tendsto (fun n => Var[X n; P]) atTop (𝓝 (σ2 : ℝ)))
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P'] {W : Ω' → ℝ} (hW : HasLaw W (gaussianReal 0 σ2) P')
    (hconv : TendstoInDistribution (fun n => (X n : Ω → ℝ)) atTop W (fun _ => P) P') (t : ℝ) {V : Ω → ℂ}
    (hVm : AEStronglyMeasurable[mV] V P) (hmV : mV ≤ mΩ) {C : ℝ} (hVC : ∀ᵐ ω ∂P, ‖V ω‖ ≤ C) :
    Tendsto (fun n => ∫ ω, cexp (I * ((t * X n ω : ℝ) : ℂ)) * V ω ∂P) atTop
      (𝓝 (cexp (-((σ2 * t ^ 2 / 2 : ℝ) : ℂ)) * ∫ ω, V ω ∂P)) := by
  set ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hε : ∀ n, 0 < ε n := fun n => by positivity
  have hε0 : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  -- approximation by finite sums
  have happ : ∀ n, ∃ Z ∈ Submodule.span ℝ (hermite2_58b S), ‖Z - X n‖ ≤ ε n := fun n => by
    have h1 : X n ∈ closure ((Submodule.span ℝ (hermite2_58b S) : Submodule ℝ (Lp ℝ 2 P)) : Set (Lp ℝ 2 P)) := by
      have := hX n; rwa [chaos2_58b, ← SetLike.mem_coe, Submodule.topologicalClosure_coe] at this
    obtain ⟨Z, hZ, hd⟩ := Metric.mem_closure_iff.1 h1 (ε n) (hε n)
    exact ⟨Z, hZ, by rw [dist_comm, dist_eq_norm] at hd; exact hd.le⟩
  choose Z hZ hZX using happ
  choose m lam ζ hζS hζ hrep using fun n => span_rep_58b S (hZ n)
  have hD : ∀ n, ∫ ω, |Z n ω - X n ω| ∂P ≤ 2 * ε n := fun n => by
    refine le_trans (le_of_eq ?_) (int_abs_le_58b (Z n - X n) (hε n) (hZX n))
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (Z n) (X n)] with ω h; rw [h, Pi.sub_apply]
  have hi1 : ∀ Y : Lp ℝ 2 P, Integrable Y P := fun Y => (Lp.memLp Y).integrable (by norm_num)
  -- the means and the variances
  have hmZ : ∀ n, ∫ ω, Z n ω ∂P = 0 := fun n => by
    rw [integral_congr_ae (hrep n)]; exact chaosTwoSum_mean_58b _ _ (hζ n)
  have hmX : Tendsto (fun n => ∫ ω, X n ω ∂P) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => ?_) (by simpa using hε0.const_mul 2)
    have h1 : ∫ ω, X n ω ∂P = -∫ ω, (Z n ω - X n ω) ∂P := by rw [integral_sub (hi1 _) (hi1 _), hmZ]; ring
    rw [h1, norm_neg]
    exact (norm_integral_le_integral_norm _).trans (hD n)
  have hsq : Tendsto (fun n => ‖X n‖ ^ 2) atTop (𝓝 (σ2 : ℝ)) := by
    have h1 : ∀ n, ‖X n‖ ^ 2 = Var[X n; P] + (∫ ω, X n ω ∂P) ^ 2 := fun n => by
      rw [variance_eq_sub (Lp.memLp (X n)), norm_sq_eq_58b]; simp
    simp only [h1]
    simpa using hvar.add (hmX.pow 2)
  have hnX : Tendsto (fun n => ‖X n‖) atTop (𝓝 √(σ2 : ℝ)) := by
    refine ((Real.continuous_sqrt.tendsto _).comp hsq).congr fun n => ?_
    simp [Real.sqrt_sq (norm_nonneg _)]
  have hDn : Tendsto (fun n => Z n - X n) atTop (𝓝 0) := squeeze_zero_norm hZX hε0
  have hnZ : Tendsto (fun n => ‖Z n‖) atTop (𝓝 √(σ2 : ℝ)) := by
    have h1 : Tendsto (fun n => ‖Z n‖ - ‖X n‖) atTop (𝓝 0) :=
      squeeze_zero_norm (fun n => (abs_norm_sub_norm_le _ _).trans (hZX n)) hε0
    simpa using h1.add hnX
  have hvar' : Tendsto (fun n => ∫ ω, chaosTwoSum (lam n) (ζ n) ω ^ 2 ∂P) atTop (𝓝 (σ2 : ℝ)) := by
    have h1 := hnZ.pow 2
    rw [Real.sq_sqrt (NNReal.coe_nonneg σ2)] at h1
    refine h1.congr fun n => ?_
    rw [norm_sq_eq_58b]
    exact integral_congr_ae ((hrep n).mono fun ω h => by simp only [h])
  -- the law (Slutsky)
  have hmeas : TendstoInMeasure P (fun n => (⇑(Z n - X n) : Ω → ℝ)) atTop fun _ => (0 : ℝ) :=
    (tendstoInMeasure_of_tendsto_Lp hDn).congr_right (Lp.coeFn_zero ℝ 2 P)
  have hconv' : TendstoInDistribution (fun n => chaosTwoSum (lam n) (ζ n)) atTop W (fun _ => P) P' := by
    have h1 := hconv.add_of_tendstoInMeasure_const hmeas fun n => aemeasurable_Lp _
    refine h1.congr (fun n => ?_) (Eventually.of_forall fun ω => ?_)
    · filter_upwards [hrep n, Lp.coeFn_sub (Z n) (X n)] with ω k1 k2
      rw [← k1, Pi.add_apply, k2, Pi.sub_apply]; ring
    · simp
  -- a strictly measurable version of `V`
  have hVi : Integrable V P := Integrable.of_bound (hVm.mono hmV) C hVC
  have hVe : V =ᵐ[P] hVm.mk V := hVm.ae_eq_mk
  have hmain := tendsto_integral_exp_chaosTwoSum_mul_of_tendstoInDistribution S hS hd lam ζ hζS hζ hvar' hW hconv' t
    hVm.stronglyMeasurable_mk (hVi.congr hVe)
  rw [← integral_congr_ae hVe] at hmain
  have hmain' : Tendsto (fun n => ∫ ω, cexp (I * ((t * Z n ω : ℝ) : ℂ)) * V ω ∂P) atTop
      (𝓝 (cexp (-((σ2 * t ^ 2 / 2 : ℝ) : ℂ)) * ∫ ω, V ω ∂P)) := by
    refine hmain.congr fun n => integral_congr_ae ?_
    filter_upwards [hrep n, hVe] with ω k1 k2; rw [k1, k2]
  -- the error of the approximation
  have hbd : ∀ (Y : Lp ℝ 2 P), Integrable (fun ω => cexp (I * ((t * Y ω : ℝ) : ℂ)) * V ω) P := fun Y => by
    refine hVi.bdd_mul (c := 1) ?_ (Eventually.of_forall fun ω => ?_)
    · exact (by fun_prop : Continuous fun x : ℝ => cexp (I * ((t * x : ℝ) : ℂ))).comp_aestronglyMeasurable (Lp.aestronglyMeasurable Y)
    · rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  have herr : Tendsto (fun n => (∫ ω, cexp (I * ((t * X n ω : ℝ) : ℂ)) * V ω ∂P) -
      ∫ ω, cexp (I * ((t * Z n ω : ℝ) : ℂ)) * V ω ∂P) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun n => |t| * |C| * (2 * ε n)) (fun n => ?_) (by simpa using (hε0.const_mul 2).const_mul (|t| * |C|))
    rw [← integral_sub (hbd _) (hbd _)]
    have h1 : ∀ᵐ ω ∂P, ‖cexp (I * ((t * X n ω : ℝ) : ℂ)) * V ω - cexp (I * ((t * Z n ω : ℝ) : ℂ)) * V ω‖ ≤
        |t| * |C| * |Z n ω - X n ω| := by
      filter_upwards [hVC] with ω hω
      rw [← sub_mul, norm_mul]
      have h2 : ‖cexp (I * ((t * X n ω : ℝ) : ℂ)) - cexp (I * ((t * Z n ω : ℝ) : ℂ))‖ ≤ |t| * |Z n ω - X n ω| := by
        have e : cexp (I * ((t * X n ω : ℝ) : ℂ)) - cexp (I * ((t * Z n ω : ℝ) : ℂ)) =
            cexp (((t * Z n ω : ℝ) : ℂ) * I) * (cexp (I * ((t * X n ω - t * Z n ω : ℝ) : ℂ)) - 1) := by
          rw [mul_sub, mul_one, ← Complex.exp_add]; congr 2
          · push_cast; ring
          · rw [mul_comm]
        rw [e, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
        refine (Real.norm_exp_I_mul_ofReal_sub_one_le).trans (le_of_eq ?_)
        rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_sub_comm]
      calc _ ≤ |t| * |Z n ω - X n ω| * |C| :=
            mul_le_mul h2 (hω.trans (le_abs_self C)) (norm_nonneg _) (by positivity)
        _ = _ := by ring
    have h3 : Integrable (fun ω => |t| * |C| * |Z n ω - X n ω|) P := (((hi1 (Z n)).sub (hi1 (X n))).abs).const_mul _
    calc _ ≤ ∫ ω, |t| * |C| * |Z n ω - X n ω| ∂P := norm_integral_le_of_norm_le h3 h1
      _ = |t| * |C| * ∫ ω, |Z n ω - X n ω| ∂P := integral_const_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (hD n) (by positivity)
  simpa using herr.add hmain'

end Mix

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [DecidableEq E] (μ : Measure E) [IsFiniteMeasure μ]

/-- **`lem:mixing`** (supp/tool_lik.tex). Let `X_n` be in the second Wiener chaos of `H_D` (`chaos2_58b (gaussianSpace μ D)`), with
`Var X_n → σ²` and `X_n ⇒ N(0,σ²)`. Then `E₀[e^{itX_n}V] → e^{-σ²t²/2}E₀[V]` for every `t ∈ ℝ` and every bounded `𝓕_D`-measurable `V`
(complex; also `V` measurable for the `P₀`-completion of `𝓕_D`, `𝓕_D = σ(H_D)`: `AEStronglyMeasurable[fieldSigma D]`). `σ² = 0` is allowed. -/
theorem lem_mixing_paper_58b (D : Set E) (X : ℕ → Lp ℝ 2 (gaussianField μ)) (hX : ∀ n, X n ∈ chaos2_58b (gaussianSpace μ D))
    {σ2 : NNReal} (hvar : Tendsto (fun n => Var[X n; gaussianField μ]) atTop (𝓝 (σ2 : ℝ)))
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P'] {W : Ω' → ℝ} (hW : HasLaw W (gaussianReal 0 σ2) P')
    (hconv : TendstoInDistribution (fun n => (X n : (E → ℝ) → ℝ)) atTop W (fun _ => gaussianField μ) P')
    (t : ℝ) {V : (E → ℝ) → ℂ} (hVm : AEStronglyMeasurable[fieldSigma D] V (gaussianField μ)) {C : ℝ}
    (hVC : ∀ᵐ ω ∂(gaussianField μ), ‖V ω‖ ≤ C) :
    Tendsto (fun n => ∫ ω, cexp (I * ((t * X n ω : ℝ) : ℂ)) * V ω ∂(gaussianField μ)) atTop
      (𝓝 (cexp (-((σ2 * t ^ 2 / 2 : ℝ) : ℂ)) * ∫ ω, V ω ∂(gaussianField μ))) :=
  mixing_58b (gaussianSpace μ D) (isCenteredGaussianL2_of_mem_gaussianSpace_mix μ D) (fieldExpSpanDense μ D) X hX hvar hW hconv t hVm
    (fieldSigma_le D) hVC

end MLEJets.Mixing58b

#print axioms MLEJets.Mixing58b.lem_mixing_paper_58b
#print axioms MLEJets.Mixing58b.wick_mem_58b
