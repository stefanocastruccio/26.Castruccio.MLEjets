import MLEJets.Bridge.NoisyScaleKL_52v
import MLEJets.Bridge.LamMinimax
import MLEJets.Bridge.SemiparIvOneStepLin_53p

/-!
# from the log chart of the noise variance to the paper's linear coordinate

The library's local parameter has noise coordinate `u_ε` with `σ_ε² = σ₀²exp(Δ_εu_ε/σ₀²)`. The paper's local parameter is
`Δₙ⁻¹(ϑ^ε − ϑ₀^ε)`, so `σ_ε² = σ₀² + Δ_εv_ε`. At the same value `h` of the local parameter, the two laws of the data
differ only in the noise variance, by the relative factor `1 + O(Δ_ε²)`; hence `KL = O(KₙΔ_ε⁴) → 0`.

* `tv_of_kl_55i`: `|∫f dμ − ∫f dν| ≤ (1 + 1/t)KL(μ‖ν) + t` for every `f` with values in `[0,1]`, every `t > 0`.
* `kl_noise_55i`: `KL(N(0,A+s₁I) ‖ N(0,A+s₀I)) ≤ k((s₁−s₀)/s₀)²` if `|s₁ − s₀| ≤ s₀/2`.
* `linExper_55i`: the experiment in the paper's coordinate; `linExper_law_55i`: its laws are
  `N(0, Σ[f] + (σ₀² + Δ_εv_ε)I)`.
* **`TVClose_55i`**, **`tvClose_lin_55i`**: the two experiments are asymptotically the same at every fixed local parameter.
* **`LamMinimaxAt.of_tvClose_55i`**, **`AttainsAt.of_tvClose_55i`**: the minimax bound and attainment pass from one to the other.
  The loss may be unbounded (monotone convergence).
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Matrix ProbabilityTheory GaussianLean GaussianLean.Skeleton GaussianLean.Skeleton.LK
open InformationTheory WithLp
open AsymptoticStats (IsBowlShaped)
open scoped ENNReal NNReal

/-! ### Total variation from Kullback–Leibler -/

lemma klFun_ge_55i {x : ℝ} (hx : 0 ≤ x) : (√x - 1) ^ 2 ≤ klFun x := by
  rcases hx.eq_or_lt with h | h
  · subst h; simp [klFun]
  · have hs : 0 < √x := Real.sqrt_pos.2 h
    have e : x = √x ^ 2 := (Real.sq_sqrt hx).symm
    have hl := Real.one_sub_inv_le_log_of_pos hs
    have h1 : √x - 1 ≤ √x * Real.log √x := by
      have := mul_le_mul_of_nonneg_left hl hs.le
      rwa [mul_sub, mul_one, mul_inv_cancel₀ hs.ne'] at this
    have h2 : Real.log x = 2 * Real.log √x := by
      conv_lhs => rw [e]
      rw [Real.log_pow]; push_cast; ring
    have h3 : klFun x = √x ^ 2 * (2 * Real.log √x) + 1 - √x ^ 2 := by
      rw [klFun_apply, h2, Real.sq_sqrt hx]
    rw [h3]
    nlinarith [mul_le_mul_of_nonneg_left h1 hs.le]

lemma abs_sub_one_le_klFun_55i {x t : ℝ} (hx : 0 ≤ x) (ht : 0 < t) :
    |x - 1| ≤ (1 + t⁻¹) * klFun x + t := by
  have h1 := klFun_ge_55i hx
  set a := √x - 1 with ha
  have hs : 0 ≤ √x := Real.sqrt_nonneg x
  have e : x - 1 = a * (√x + 1) := by
    have := Real.sq_sqrt hx
    simp only [ha]; linear_combination -this
  have h2 : √x + 1 ≤ |a| + 2 := by
    have : √x - 1 ≤ |√x - 1| := le_abs_self _
    simp only [ha]; linarith
  have h3 : 2 * |a| ≤ t⁻¹ * a ^ 2 + t := by
    have h4 : 0 ≤ t⁻¹ * (|a| - t) ^ 2 := by positivity
    have h5 : t⁻¹ * (|a| - t) ^ 2 = t⁻¹ * a ^ 2 + t - 2 * |a| := by
      rw [sub_sq, sq_abs]; field_simp; ring
    linarith
  have hti : 0 < t⁻¹ := inv_pos.2 ht
  calc |x - 1| = |a| * (√x + 1) := by rw [e, abs_mul, abs_of_nonneg (by linarith : 0 ≤ √x + 1)]
    _ ≤ |a| * (|a| + 2) := mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
    _ = a ^ 2 + 2 * |a| := by rw [mul_add, ← sq, sq_abs]; ring
    _ ≤ (1 + t⁻¹) * a ^ 2 + t := by linarith
    _ ≤ _ := by gcongr

/-- **Pinsker-type bound, for every `[0,1]`-valued function** (no measurability). -/
theorem tv_of_kl_55i {Ω : Type*} [MeasurableSpace Ω] {μ ν : Measure Ω} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hacn : μ ≪ ν) {t : ℝ} (ht : 0 < t) {f : Ω → ℝ≥0∞} (hf : ∀ ω, f ω ≤ 1) :
    (∫⁻ ω, f ω ∂μ ≤ ∫⁻ ω, f ω ∂ν + (ENNReal.ofReal (1 + t⁻¹) * klDiv μ ν + ENNReal.ofReal t)) ∧
      ∫⁻ ω, f ω ∂ν ≤ ∫⁻ ω, f ω ∂μ + (ENNReal.ofReal (1 + t⁻¹) * klDiv μ ν + ENNReal.ofReal t) := by
  set R : Ω → ℝ≥0∞ := μ.rnDeriv ν
  have hRm : Measurable R := Measure.measurable_rnDeriv μ ν
  set D : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (1 + t⁻¹) * ENNReal.ofReal (klFun (R ω).toReal) + ENNReal.ofReal t
  have hkm : Measurable fun ω => ENNReal.ofReal (klFun (R ω).toReal) :=
    (measurable_klFun.comp hRm.ennreal_toReal).ennreal_ofReal
  have hD : ∫⁻ ω, D ω ∂ν = ENNReal.ofReal (1 + t⁻¹) * klDiv μ ν + ENNReal.ofReal t := by
    simp only [D]
    rw [lintegral_add_right _ measurable_const, lintegral_const_mul _ hkm, lintegral_const, measure_univ, mul_one,
      klDiv_eq_lintegral_klFun_of_ac hacn]
  have hti : 0 < t⁻¹ := inv_pos.2 ht
  have hpt : ∀ᵐ ω ∂ν, R ω ≤ 1 + D ω ∧ 1 ≤ R ω + D ω := by
    filter_upwards [Measure.rnDeriv_lt_top μ ν] with ω hω
    have h0 : 0 ≤ (R ω).toReal := ENNReal.toReal_nonneg
    have hk0 := klFun_nonneg h0
    have hb := abs_le.1 (abs_sub_one_le_klFun_55i h0 ht)
    have eD : D ω = ENNReal.ofReal ((1 + t⁻¹) * klFun (R ω).toReal + t) := by
      simp only [D]; rw [ENNReal.ofReal_add (by positivity) ht.le, ENNReal.ofReal_mul (by positivity)]
    have eR : R ω = ENNReal.ofReal (R ω).toReal := (ENNReal.ofReal_toReal hω.ne).symm
    have hDn : 0 ≤ (1 + t⁻¹) * klFun (R ω).toReal + t := by positivity
    constructor
    · rw [eD, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one hDn]
      conv_lhs => rw [eR]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    · calc (1 : ℝ≥0∞) = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
        _ ≤ ENNReal.ofReal ((R ω).toReal + ((1 + t⁻¹) * klFun (R ω).toReal + t)) :=
            ENNReal.ofReal_le_ofReal (by linarith)
        _ = R ω + D ω := by rw [ENNReal.ofReal_add h0 hDn, ← eR, ← eD]
  rw [← hD]
  constructor
  · obtain ⟨g, hg, hgf, he⟩ := exists_measurable_le_lintegral_eq μ f
    rw [he, ← lintegral_rnDeriv_mul hacn hg.aemeasurable]
    calc ∫⁻ ω, R ω * g ω ∂ν ≤ ∫⁻ ω, (g ω + D ω) ∂ν := lintegral_mono_ae (hpt.mono fun ω h => by
          calc R ω * g ω ≤ (1 + D ω) * g ω := mul_le_mul_left h.1 _
            _ = g ω + D ω * g ω := by rw [add_mul, one_mul]
            _ ≤ g ω + D ω := add_le_add_right (mul_le_of_le_one_right' ((hgf ω).trans (hf ω))) _)
      _ = ∫⁻ ω, g ω ∂ν + ∫⁻ ω, D ω ∂ν := lintegral_add_left hg _
      _ ≤ _ := add_le_add_left (lintegral_mono hgf) _
  · obtain ⟨g, hg, hgf, he⟩ := exists_measurable_le_lintegral_eq ν f
    rw [he]
    calc ∫⁻ ω, g ω ∂ν ≤ ∫⁻ ω, (R ω * g ω + D ω) ∂ν := lintegral_mono_ae (hpt.mono fun ω h => by
          calc g ω = 1 * g ω := (one_mul _).symm
            _ ≤ (R ω + D ω) * g ω := mul_le_mul_left h.2 _
            _ = R ω * g ω + D ω * g ω := add_mul _ _ _
            _ ≤ R ω * g ω + D ω := add_le_add_right (mul_le_of_le_one_right' ((hgf ω).trans (hf ω))) _)
      _ = ∫⁻ ω, R ω * g ω ∂ν + ∫⁻ ω, D ω ∂ν := lintegral_add_left (hRm.mul hg) _
      _ = ∫⁻ ω, g ω ∂μ + ∫⁻ ω, D ω ∂ν := by rw [lintegral_rnDeriv_mul hacn hg.aemeasurable]
      _ ≤ _ := add_le_add_left (lintegral_mono hgf) _

/-- **`KL(N(0,A+s₁I) ‖ N(0,A+s₀I)) ≤ k((s₁−s₀)/s₀)²`** for `A ⪰ 0`, `|s₁ − s₀| ≤ s₀/2`. -/
theorem kl_noise_55i {k : ℕ} {A : Matrix (Fin k) (Fin k) ℝ} (hA : A.PosSemidef) {s₀ s₁ : ℝ} (h0 : 0 < s₀)
    (h1 : |s₁ - s₀| ≤ s₀ / 2) :
    (klDiv (multivariateGaussian 0 (A + s₁ • 1)) (multivariateGaussian 0 (A + s₀ • 1))).toReal ≤
      k * ((s₁ - s₀) / s₀) ^ 2 := by
  obtain ⟨hl, hu⟩ := abs_le.1 h1
  have hs1 : 0 < s₁ := by linarith
  have hp0 := posDef_add_noise hA h0
  have hp1 := posDef_add_noise hA hs1
  have hbr : ∀ y : Fin k → ℝ, 1 / 2 * (y ⬝ᵥ ((A + s₀ • 1) *ᵥ y)) ≤ y ⬝ᵥ ((A + s₁ • 1) *ᵥ y) ∧
      y ⬝ᵥ ((A + s₁ • 1) *ᵥ y) ≤ 2 * (y ⬝ᵥ ((A + s₀ • 1) *ᵥ y)) := fun y => by
    have hq : ∀ s : ℝ, y ⬝ᵥ ((A + s • (1 : Matrix (Fin k) (Fin k) ℝ)) *ᵥ y) = y ⬝ᵥ (A *ᵥ y) + s * (y ⬝ᵥ y) :=
      fun s => by rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add, dotProduct_smul,
        smul_eq_mul]
    have hAy : 0 ≤ y ⬝ᵥ (A *ᵥ y) := by simpa using (posSemidef_iff_dotProduct_mulVec.1 hA).2 y
    have hyy : 0 ≤ y ⬝ᵥ y := Finset.sum_nonneg fun i _ => mul_self_nonneg _
    rw [hq, hq]
    constructor <;> nlinarith
  obtain ⟨B, lam, hB, hB0, hB1, hlam, hsum⟩ := exists_whiten_diag_bracket hp0 hp1 hbr
  have hc := (klDiv_multivariateGaussian_comparable _ _ B hp0 hp1 hB lam (by norm_num : (0 : ℝ) < 1 / 2) hlam hB0
    hB1).2.1
  have hdet : IsUnit (A + s₀ • (1 : Matrix (Fin k) (Fin k) ℝ)).det := isUnit_iff_ne_zero.2 hp0.det_pos.ne'
  have he : (A + s₀ • (1 : Matrix (Fin k) (Fin k) ℝ))⁻¹ * (A + s₁ • 1) - 1 =
      (s₁ - s₀) • (A + s₀ • (1 : Matrix (Fin k) (Fin k) ℝ))⁻¹ := by
    have : A + s₁ • (1 : Matrix (Fin k) (Fin k) ℝ) = (A + s₀ • 1) + (s₁ - s₀) • 1 := by rw [sub_smul]; abel
    rw [this, Matrix.mul_add, Matrix.nonsing_inv_mul _ hdet, Matrix.mul_smul, Matrix.mul_one, add_sub_cancel_left]
  have htr := trace_inv_sq_le (A + s₀ • (1 : Matrix (Fin k) (Fin k) ℝ)) hp0.isHermitian s₀ h0
    (by rwa [add_sub_cancel_right])
  rw [he, Matrix.smul_mul, Matrix.mul_smul, trace_smul, trace_smul, smul_eq_mul, smul_eq_mul] at hsum
  rw [hsum] at hc
  refine hc.trans ?_
  have := mul_le_mul_of_nonneg_left htr (sq_nonneg (s₁ - s₀))
  calc _ = (s₁ - s₀) ^ 2 * ((A + s₀ • (1 : Matrix (Fin k) (Fin k) ℝ))⁻¹ * (A + s₀ • 1)⁻¹).trace := by ring
    _ ≤ (s₁ - s₀) ^ 2 * (k / s₀ ^ 2) := this
    _ = _ := by rw [div_pow]; ring

/-! ### Transfer between experiments that are close at every fixed local parameter -/

section Transfer

variable {q : ℕ} {N : Type*} {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)]

/-- **The laws of `X` and `X'` at every fixed local parameter are asymptotically equal in total variation**, with the
same law at the truth and the same information. -/
structure TVClose_55i (X X' : Exper Ω q N) (η : N) : Prop where
  zero : ∀ n, X'.P n 0 η = X.P n 0 η
  Γ : ∀ n, X'.Γ n η = X.Γ n η
  ac : ∀ n u, ∃ u', X'.P n u η = X.P n u' η
  tv : ∀ h : Fin q → ℝ, ∀ ε : ℝ≥0∞, 0 < ε → ∀ᶠ n in atTop, ∀ f : Ω n → ℝ≥0∞, (∀ ω, f ω ≤ 1) →
    ∫⁻ ω, f ω ∂(X.P n h η) ≤ ∫⁻ ω, f ω ∂(X'.P n h η) + ε ∧
      ∫⁻ ω, f ω ∂(X'.P n h η) ≤ ∫⁻ ω, f ω ∂(X.P n h η) + ε

/-- The same for functions bounded by a finite constant `M`. -/
lemma TVClose_55i.bdd {X X' : Exper Ω q N} {η : N} (hc : TVClose_55i X X' η) (h : Fin q → ℝ) (M : ℝ≥0)
    {ε : ℝ≥0∞} (hε : 0 < ε) : ∀ᶠ n in atTop, ∀ f : Ω n → ℝ≥0∞, (∀ ω, f ω ≤ M) →
    ∫⁻ ω, f ω ∂(X.P n h η) ≤ ∫⁻ ω, f ω ∂(X'.P n h η) + ε ∧
      ∫⁻ ω, f ω ∂(X'.P n h η) ≤ ∫⁻ ω, f ω ∂(X.P n h η) + ε := by
  have hM0 : ((M + 1 : ℝ≥0) : ℝ≥0∞) ≠ 0 := by simp
  have hMt : ((M + 1 : ℝ≥0) : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
  filter_upwards [hc.tv h (ε / (M + 1 : ℝ≥0)) (ENNReal.div_pos hε.ne' hMt)] with n hn f hf
  have hg : ∀ ω, (((M + 1 : ℝ≥0) : ℝ≥0∞))⁻¹ * f ω ≤ 1 := fun ω => by
    rw [mul_comm, ← div_eq_mul_inv]
    refine ENNReal.div_le_of_le_mul ?_
    rw [one_mul]; exact (hf ω).trans (by exact_mod_cast le_self_add)
  have hmul : ∀ μ : Measure (Ω n), ∫⁻ ω, (((M + 1 : ℝ≥0) : ℝ≥0∞))⁻¹ * f ω ∂μ = ((M + 1 : ℝ≥0) : ℝ≥0∞)⁻¹ * ∫⁻ ω, f ω ∂μ :=
    fun μ => lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 hM0)
  have key := hn _ hg
  rw [hmul, hmul] at key
  have hback : ∀ a b : ℝ≥0∞, ((M + 1 : ℝ≥0) : ℝ≥0∞)⁻¹ * a ≤ ((M + 1 : ℝ≥0) : ℝ≥0∞)⁻¹ * b + ε / (M + 1 : ℝ≥0) →
      a ≤ b + ε := fun a b hab => by
    have := mul_le_mul_right hab ((M + 1 : ℝ≥0) : ℝ≥0∞)
    rwa [mul_add, ← mul_assoc, ← mul_assoc, ENNReal.mul_inv_cancel hM0 hMt, one_mul, one_mul,
      ENNReal.mul_div_cancel hM0 hMt] at this
  exact ⟨hback _ _ key.1, hback _ _ key.2⟩

lemma sup_le_sup_add_55i {ι : Type*} (I : Finset ι) (F G : ι → ℝ≥0∞) {ε : ℝ≥0∞} (h : ∀ i ∈ I, F i ≤ G i + ε) :
    I.sup F ≤ I.sup G + ε :=
  Finset.sup_le fun i hi => (h i hi).trans (add_le_add (Finset.le_sup hi) le_rfl)

/-- `min(ℓ, M)` is bowl-shaped. -/
lemma bowl_min_55i {ℓ : EuclideanSpace ℝ (Fin q) → ℝ≥0∞} (hℓ : IsBowlShaped ℓ) (M : ℝ≥0∞) :
    IsBowlShaped fun x => min (ℓ x) M where
  measurable := hℓ.measurable.min measurable_const
  neg x := by simp only [hℓ.neg]
  convex_le c := by
    by_cases h : M ≤ c
    · have : {x | min (ℓ x) M ≤ c} = Set.univ := Set.eq_univ_of_forall fun x => (min_le_right _ _).trans h
      rw [this]; exact convex_univ
    · have : {x | min (ℓ x) M ≤ c} = {x | ℓ x ≤ c} := by
        ext x; simp only [Set.mem_ofPred_eq, min_le_iff, h, or_false]
      rw [this]; exact hℓ.convex_le c

set_option maxHeartbeats 1000000 in
/-- **The minimax bound passes to a close experiment**, loss `ℓ(T − h)` at the SAME local parameter `h`, unbounded losses
included. -/
theorem LamMinimaxAt.of_tvClose_55i {X X' : Exper Ω q N} {η : N}
    (hP : ∀ n u, IsProbabilityMeasure (X.P n u η)) (hc : TVClose_55i X X' η) (hL : LamMinimaxAt X η) :
    LamMinimaxAt X' η := by
  intro _ φ Γ hφ hΓ hpd T hT ℓ hℓ hlsc
  have hΓ' : Tendsto (fun k => X.Γ (φ k) η) atTop (𝓝 Γ) := hΓ.congr fun k => hc.Γ _
  have hT' : ∀ k, AEMeasurable (T k) (X.P (φ k) 0 η) := fun k => by rw [← hc.zero]; exact hT k
  -- the bound for `min(ℓ, m)`
  have key : ∀ m : ℕ, ∫⁻ x, min (ℓ x) (m : ℝ≥0∞) ∂(multivariateGaussian 0 Γ⁻¹) ≤
      ⨆ I : Finset (EuclideanSpace ℝ (Fin q)),
        liminf (fun k => I.sup fun h => ∫⁻ ω, ℓ (toLp 2 (T k ω) - h) ∂(X'.P (φ k) h.ofLp η)) atTop := by
    intro m
    refine (hL hP φ Γ hφ hΓ' hpd T hT' _ (bowl_min_55i hℓ m) (hlsc.inf lowerSemicontinuous_const)).trans ?_
    refine iSup_mono fun I => ?_
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    have hε' : (0 : ℝ≥0∞) < ε := by exact_mod_cast hε
    have hev : ∀ᶠ k in atTop, I.sup (fun h => ∫⁻ ω, min (ℓ (toLp 2 (T k ω) - h)) (m : ℝ≥0∞) ∂(X.P (φ k) h.ofLp η)) ≤
        I.sup (fun h => ∫⁻ ω, ℓ (toLp 2 (T k ω) - h) ∂(X'.P (φ k) h.ofLp η)) + ε := by
      have hall : ∀ᶠ k in atTop, ∀ h ∈ I, ∀ f : Ω (φ k) → ℝ≥0∞, (∀ ω, f ω ≤ ((m : ℝ≥0) : ℝ≥0∞)) →
          ∫⁻ ω, f ω ∂(X.P (φ k) h.ofLp η) ≤ ∫⁻ ω, f ω ∂(X'.P (φ k) h.ofLp η) + ε := by
        refine (Filter.eventually_all_finset I).2 fun h _ => ?_
        filter_upwards [hφ.tendsto_atTop.eventually (hc.bdd h.ofLp m hε')] with k hk f hf
        exact (hk f hf).1
      filter_upwards [hall] with k hk
      refine sup_le_sup_add_55i I _ _ fun h hh => ?_
      have s0 : ∀ ω, min (ℓ (toLp 2 (T k ω) - h)) (m : ℝ≥0∞) ≤ ((m : ℝ≥0) : ℝ≥0∞) := fun ω => by
        rw [ENNReal.coe_natCast]; exact min_le_right _ _
      have s1 : ∫⁻ ω, min (ℓ (toLp 2 (T k ω) - h)) (m : ℝ≥0∞) ∂(X'.P (φ k) h.ofLp η) ≤
          ∫⁻ ω, ℓ (toLp 2 (T k ω) - h) ∂(X'.P (φ k) h.ofLp η) := lintegral_mono fun ω => min_le_left _ _
      exact (hk h hh _ s0).trans (add_le_add s1 le_rfl)
    refine (liminf_le_liminf hev).trans (le_of_eq ?_)
    exact liminf_add_const _ _ _ (by isBoundedDefault) (by isBoundedDefault)
  -- `m → ∞`
  have hmon : ∫⁻ x, ℓ x ∂(multivariateGaussian 0 Γ⁻¹) =
      ⨆ m : ℕ, ∫⁻ x, min (ℓ x) (m : ℝ≥0∞) ∂(multivariateGaussian 0 Γ⁻¹) := by
    rw [← lintegral_iSup (fun m => hℓ.measurable.min measurable_const)
      (fun a b hab x => min_le_min le_rfl (by exact_mod_cast hab))]
    refine lintegral_congr fun x => ?_
    rw [← inf_iSup_eq, ENNReal.iSup_natCast, inf_top_eq]
  rw [hmon]
  exact iSup_le key

set_option maxHeartbeats 1000000 in
/-- **Attainment under the local alternatives passes to a close experiment.** -/
theorem AttainsAt.of_tvClose_55i {X X' : Exper Ω q N} {η : N} {T : ∀ n, Ω n → Fin q → ℝ}
    (hP : ∀ n u, IsProbabilityMeasure (X.P n u η)) (hacn : ∀ n u, X.P n u η ≪ X.P n 0 η)
    (hc : TVClose_55i X X' η) (hA : AttainsAt X T η) : AttainsAt X' T η := by
  intro hP' hT φ Γ hφ hΓ hpd h
  have hT0 : ∀ n, AEMeasurable (T n) (X.P n 0 η) := fun n => by rw [← hc.zero]; exact hT n
  have hold := hA hP hT0 φ Γ hφ (hΓ.congr fun k => hc.Γ _) hpd h
  have hme : ∀ k, AEMeasurable (fun ω => toLp 2 (T (φ k) ω) - h) (X'.P (φ k) h.ofLp η) := fun k => by
    obtain ⟨u', hu'⟩ := hc.ac (φ k) h.ofLp
    rw [hu']
    exact ((PiLp.continuous_toLp (p := 2) (β := fun _ : Fin q => ℝ)).measurable.comp_aemeasurable
      ((hT0 (φ k)).mono_ac (hacn _ _))).sub_const _
  refine ⟨hme, aemeasurable_id, ?_⟩
  have ht := hold.tendsto
  rw [ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto] at ht ⊢
  intro f
  have hf := ht f
  simp only [Measure.toProbabilityMeasure] at hf ⊢
  have e1 : ∀ k, ∫⁻ x, (f x : ℝ≥0∞) ∂((X.P (φ k) h.ofLp η).map fun ω => toLp 2 (T (φ k) ω) - h) =
      ∫⁻ ω, (f (toLp 2 (T (φ k) ω) - h) : ℝ≥0∞) ∂(X.P (φ k) h.ofLp η) := fun k =>
    lintegral_map' f.continuous.measurable.coe_nnreal_ennreal.aemeasurable (hold.forall_aemeasurable k)
  have e2 : ∀ k, ∫⁻ x, (f x : ℝ≥0∞) ∂((X'.P (φ k) h.ofLp η).map fun ω => toLp 2 (T (φ k) ω) - h) =
      ∫⁻ ω, (f (toLp 2 (T (φ k) ω) - h) : ℝ≥0∞) ∂(X'.P (φ k) h.ofLp η) := fun k =>
    lintegral_map' f.continuous.measurable.coe_nnreal_ennreal.aemeasurable (hme k)
  obtain ⟨M, hM⟩ : ∃ M : ℝ≥0, ∀ x, f x ≤ M := ⟨nndist f 0, BoundedContinuousFunction.NNReal.upper_bound f⟩
  set A := ∫⁻ x, (f x : ℝ≥0∞) ∂((multivariateGaussian 0 Γ⁻¹).map id)
  have hAt : A ≠ ⊤ := by
    refine ne_of_lt (lt_of_le_of_lt (lintegral_mono fun x => (by exact_mod_cast hM x : (f x : ℝ≥0∞) ≤ M)) ?_)
    rw [lintegral_const, Measure.map_id, measure_univ, mul_one]; exact ENNReal.coe_lt_top
  have hf' : Tendsto (fun k => ∫⁻ ω, (f (toLp 2 (T (φ k) ω) - h) : ℝ≥0∞) ∂(X.P (φ k) h.ofLp η)) atTop (𝓝 A) :=
    hf.congr fun k => e1 k
  refine Tendsto.congr (fun k => (e2 k).symm) ?_
  change Tendsto _ atTop (𝓝 A)
  rw [ENNReal.tendsto_nhds hAt] at hf' ⊢
  intro ε hε
  have hε2 : 0 < ε / 2 := ENNReal.div_pos hε.ne' (by norm_num)
  filter_upwards [hf' (ε / 2) hε2, hφ.tendsto_atTop.eventually (hc.bdd h.ofLp M hε2)] with k h1 h2
  obtain ⟨h3, h4⟩ := h2 (fun ω => (f (toLp 2 (T (φ k) ω) - h) : ℝ≥0∞)) fun ω => by exact_mod_cast hM _
  constructor
  · refine tsub_le_iff_right.2 ?_
    calc A ≤ _ + ε / 2 := tsub_le_iff_right.1 h1.1
      _ ≤ (_ + ε / 2) + ε / 2 := add_le_add_left h3 _
      _ = _ := by rw [add_assoc, ENNReal.add_halves]
  · calc _ ≤ _ + ε / 2 := h4
      _ ≤ (A + ε / 2) + ε / 2 := add_le_add_left h1.2 _
      _ = _ := by rw [add_assoc, ENNReal.add_halves]

end Transfer

end MLEJets.Bridge
end
