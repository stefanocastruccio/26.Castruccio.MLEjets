import MLEJets.LowerPaper
import MLEJets.NlPbConcrete

/-!
# `gd-thm:lower` under the integral form of `gd-ass:boundary` (directional boundary scores)

Paper: `supp/part1.tex`, Theorem `gd-thm:lower`; main text, Corollary `cor:verify`(a) with several boundary
coordinates (`ass:L`(iii): `|ω|^{d/2}s_j(ω) − σ_j(ω/|ω|) → 0`, directional `σ_j`).

The existing lower chain (`lowerStepInputs_of_boundary`, …, `gd_thm_lower_paper`) assumes the radial limit
`|ω|^d s_J² → A` (`BoundaryScoreAss.limJ`). For a direction-dependent `σ_J` this fails, but the chain only uses
`limJ` through
* the log-shell lower bound `∫_{1≤|ω|≤K} s_J² ≥ (A|S^{d-1}| − ε)log K` (`BoundaryScoreAss.sJ_sq_lower`),
* the envelope `|s_J| ≤ Cw_{d/2}` (`BoundaryScoreAss.envJ`),
* the positivity of the envelope constant (`envSys_pow_const_pos`; here `envSys_pow_of_grad` gives `C₀ > 0`).

General:
* `BoundaryScoreAssI`: `BoundaryScoreAss` with `limJ` replaced by the two consequences above (fields `logJ`, `envJ`).
  `BoundaryScoreAss.toI`: the radial assumption is an instance.
* `lowerStepInputs_of_boundaryI`, `gd_thm_lower_of_boundaryI'`, `gd_thm_lower_P1I'`, `gd_thm_lower_P1_concreteI`,
  `gd_thm_lower_paperI`: the lower chain (same proofs) under `BoundaryScoreAssI`.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.Part1Lower

open Filter Topology MeasureTheory Set GaussianLean GaussianLean.R1
open scoped Matrix InnerProductSpace

/-- **`gd-ass:boundary` (score part), integral form.** As `BoundaryScoreAss`, with the radial limit
`|ω|^d s_J² → A` replaced by its two consequences used in `gd-thm:lower`: the envelope `|s_J| ≤ Cw_{d/2}` and the
log-shell lower bound `∫_{1≤|ω|≤K}s_J² ≥ (A|S^{d-1}| − ε)log K` eventually (`Vd d = |S^{d-1}|`). For a directional
boundary score (`|ω|^{d/2}s_J − σ(ω/|ω|) → 0`) this holds with `A|S^{d-1}| = ∫_S σ²`. -/
structure BoundaryScoreAssI (d q : ℕ) (J : Fin q) (s : Fin q → EuclideanSpace ℝ (Fin d) → ℝ) (γ : Fin q → ℝ)
    (A : ℝ) : Prop where
  diff : ∀ a, Differentiable ℝ (s a)
  bdd : ∃ C, ∀ a ω, |s a ω| ≤ C
  γJ : γ J = (d : ℝ) / 2
  γa : ∀ a, a ≠ J → 0 ≤ γ a ∧ γ a < (d : ℝ) / 2
  grad : ∃ C, ∀ a ω, ‖fderiv ℝ (s a) ω‖ ≤ C * wP (γ a + 1) ω
  envJ : ∃ C, 0 ≤ C ∧ ∀ ω, |s J ω| ≤ C * wP (γ J) ω
  logJ : ∀ ε > 0, ∀ᶠ K in atTop, (A * Vd d - ε) * Real.log K ≤
      ∫ ω in (closedAnnulus 1 K : Set (EuclideanSpace ℝ (Fin d))), s J ω ^ 2
  env : ∃ C, ∀ a, a ≠ J → ∀ ω, |s a ω| ≤ C * wP (γ a) ω
  blow : ∃ c > 0, ∀ᶠ K in atTop, ∀ a, a ≠ J → c * K ^ ((d : ℝ) / 2 - γ a) ≤ bPaper s a K
  gram : ∃ cG > 0, ∀ᶠ K in atTop, ∀ x : {i : Fin q // i ≠ J} → ℝ,
    cG * (x ⬝ᵥ x) ≤ ∫ ω in (closedAnnulus 1 K : Set (EuclideanSpace ℝ (Fin d))),
      (∑ i, x i * (s i ω / bPaper s i K)) ^ 2

/-- The radial assumption is an instance of the integral form. -/
theorem BoundaryScoreAss.toI {d q : ℕ} (hd : 0 < d) {J : Fin q} {s : Fin q → EuclideanSpace ℝ (Fin d) → ℝ}
    {γ : Fin q → ℝ} {A : ℝ} (hB : BoundaryScoreAss d q J s γ A) : BoundaryScoreAssI d q J s γ A where
  diff := hB.diff
  bdd := hB.bdd
  γJ := hB.γJ
  γa := hB.γa
  grad := hB.grad
  envJ := hB.envJ
  logJ := hB.sJ_sq_lower hd
  env := hB.env
  blow := hB.blow
  gram := hB.gram

lemma continuous_scoreI {d q : ℕ} {J : Fin q} {s : Fin q → EuclideanSpace ℝ (Fin d) → ℝ} {γ : Fin q → ℝ} {A : ℝ}
    (hB : BoundaryScoreAssI d q J s γ A) (a : Fin q) : Continuous (s a) := (hB.diff a).continuous

lemma BoundaryScoreAssI.γ_range {d q : ℕ} {J : Fin q} {s : Fin q → EuclideanSpace ℝ (Fin d) → ℝ} {γ : Fin q → ℝ}
    {A : ℝ} (hB : BoundaryScoreAssI d q J s γ A) (a : Fin q) : 0 ≤ γ a ∧ γ a ≤ (d : ℝ) / 2 := by
  by_cases ha : a = J
  · subst ha; rw [hB.γJ]; exact ⟨by positivity, le_rfl⟩
  · exact ⟨(hB.γa a ha).1, (hB.γa a ha).2.le⟩

/-- `|s_a| ≤ Cw_{γ_a}` for every coordinate. -/
theorem BoundaryScoreAssI.envAll {d q : ℕ} {J : Fin q} {s : Fin q → EuclideanSpace ℝ (Fin d) → ℝ}
    {γ : Fin q → ℝ} {A : ℝ} (hB : BoundaryScoreAssI d q J s γ A) : ∃ C, 0 ≤ C ∧ ∀ a ω, |s a ω| ≤ C * wP (γ a) ω := by
  obtain ⟨C1, hC1, h1⟩ := hB.envJ
  obtain ⟨C2, h2⟩ := hB.env
  refine ⟨max C1 C2, le_trans hC1 (le_max_left _ _), fun a ω => ?_⟩
  have hw : 0 ≤ wP (γ a) ω := by unfold wP; positivity
  by_cases ha : a = J
  · subst ha; exact (h1 ω).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hw)
  · exact (h2 a ha ω).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hw)

/-- `c_bb_{γ_a}(K)² ≤ b_a(K)²` for large `K` (`b_a ≥ cK^{d/2-γ_a}`, `∫_{1..K}w_{2γ_a} ≤ CK^{d-2γ_a}`). -/
theorem BoundaryScoreAssI.hbt {d q : ℕ} (hd : 0 < d) {J : Fin q} {s : Fin q → EuclideanSpace ℝ (Fin d) → ℝ}
    {γ : Fin q → ℝ} {A : ℝ} (hB : BoundaryScoreAssI d q J s γ A) :
    ∃ cb > 0, ∀ᶠ K in atTop, ∀ a, a ≠ J → cb * bSqP d (γ a) K ≤ bPaper s a K ^ 2 := by
  obtain ⟨c, hc, hbl⟩ := hB.blow
  set S : ℝ := 1 + ∑ a, 1 / ((d : ℝ) - 2 * γ a)
  have hterm : ∀ a, 0 ≤ 1 / ((d : ℝ) - 2 * γ a) := fun a => by
    by_cases ha : a = J
    · subst ha; rw [hB.γJ, show (d : ℝ) - 2 * ((d : ℝ) / 2) = 0 by ring]; simp
    · have := (hB.γa a ha).2; exact (one_div_pos.2 (by linarith)).le
  have hS : ∀ a, a ≠ J → 1 / ((d : ℝ) - 2 * γ a) ≤ S := fun a _ => by
    have := Finset.single_le_sum (f := fun a => 1 / ((d : ℝ) - 2 * γ a)) (fun a _ => hterm a) (Finset.mem_univ a)
    simp only [S]; linarith
  have hS1 : 1 ≤ S := by
    have := Finset.sum_nonneg (fun a (_ : a ∈ Finset.univ) => hterm a); simp only [S]; linarith
  have hV := Vd_pos hd
  refine ⟨c ^ 2 / (Vd d * 2 ^ d * S), by positivity, ?_⟩
  filter_upwards [hbl, eventually_ge_atTop 1] with K hK hK1 a ha
  obtain ⟨hγ0, hγd⟩ := hB.γa a ha
  have he : 0 < (d : ℝ) - 2 * γ a := by linarith
  have hb := integral_wpow_annulus_le_pow hd (by linarith : 0 ≤ 2 * γ a) (by linarith : 2 * γ a < d) hK1
  rw [← bSqP_eq] at hb
  have hKe : 0 < K ^ ((d : ℝ) - 2 * γ a) := Real.rpow_pos_of_pos (by linarith) _
  have hb2 : Vd d * 2 ^ d * K ^ ((d : ℝ) - 2 * γ a) / ((d : ℝ) - 2 * γ a) ≤
      Vd d * 2 ^ d * K ^ ((d : ℝ) - 2 * γ a) * S := by
    rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left (hS a ha) (by positivity)
  have hlow : c ^ 2 * K ^ ((d : ℝ) - 2 * γ a) ≤ bPaper s a K ^ 2 := by
    have h1 := hK a ha
    have h0 : 0 ≤ c * K ^ ((d : ℝ) / 2 - γ a) := by positivity
    have h2 := pow_le_pow_left₀ h0 h1 2
    refine le_trans (le_of_eq ?_) h2
    rw [mul_pow, sq (K ^ _), ← Real.rpow_add (by linarith)]
    congr 2; ring
  have hbS0 : 0 ≤ bSqP d (γ a) K := by
    rw [bSqP_eq]; exact setIntegral_nonneg (closedAnnulus_measurableSet _ _) fun x _ => by positivity
  calc c ^ 2 / (Vd d * 2 ^ d * S) * bSqP d (γ a) K
      ≤ c ^ 2 / (Vd d * 2 ^ d * S) * (Vd d * 2 ^ d * K ^ ((d : ℝ) - 2 * γ a) * S) :=
        mul_le_mul_of_nonneg_left (hb.trans hb2) (by positivity)
    _ = c ^ 2 * K ^ ((d : ℝ) - 2 * γ a) := by
        have hne : Vd d * 2 ^ d * S ≠ 0 := by positivity
        rw [show Vd d * 2 ^ d * K ^ ((d : ℝ) - 2 * γ a) * S = (Vd d * 2 ^ d * S) * K ^ ((d : ℝ) - 2 * γ a) by ring,
          ← mul_assoc, div_mul_cancel₀ _ hne]
    _ ≤ bPaper s a K ^ 2 := hlow

/-- `|∫_{1≤|ω|≤K} s_Js_i/b_i(K)| ≤ D` for large `K` (the paper's `|ε_j|(∫s_J²)^{1/2} ≤ C`). -/
theorem BoundaryScoreAssI.inner_bdd {d q : ℕ} (hd : 0 < d) {J : Fin q} {s : Fin q → EuclideanSpace ℝ (Fin d) → ℝ}
    {γ : Fin q → ℝ} {A : ℝ} (hB : BoundaryScoreAssI d q J s γ A) :
    ∃ D, ∀ᶠ K in atTop, ∀ i, i ≠ J →
      |∫ ω in (closedAnnulus 1 K : Set (EuclideanSpace ℝ (Fin d))), s J ω * (s i ω / bPaper s i K)| ≤ D := by
  obtain ⟨C, hC0, hC⟩ := hB.envAll
  obtain ⟨c, hc, hbl⟩ := hB.blow
  set S : ℝ := 1 + ∑ a, 1 / ((d : ℝ) / 2 - γ a)
  have hterm : ∀ a, 0 ≤ 1 / ((d : ℝ) / 2 - γ a) := fun a => by
    by_cases ha : a = J
    · subst ha; rw [hB.γJ]; simp
    · have := (hB.γa a ha).2; exact (one_div_pos.2 (by linarith)).le
  have hS : ∀ a, a ≠ J → 1 / ((d : ℝ) / 2 - γ a) ≤ S := fun a _ => by
    have := Finset.single_le_sum (f := fun a => 1 / ((d : ℝ) / 2 - γ a)) (fun a _ => hterm a) (Finset.mem_univ a)
    simp only [S]; linarith
  have hV := Vd_pos hd
  refine ⟨C ^ 2 * (Vd d * 2 ^ d * S) / c, ?_⟩
  filter_upwards [hbl, eventually_ge_atTop 1] with K hK hK1 i hi
  obtain ⟨hγ0, hγd⟩ := hB.γa i hi
  set e : ℝ := (d : ℝ) / 2 - γ i
  have he : 0 < e := by simp only [e]; linarith
  set p : ℝ := (d : ℝ) / 2 + γ i
  have hpe : (d : ℝ) - p = e := by simp only [p, e]; ring
  have hKe : 0 < K ^ e := Real.rpow_pos_of_pos (by linarith) _
  have hb : c * K ^ e ≤ bPaper s i K := hK i hi
  have hbpos : 0 < bPaper s i K := lt_of_lt_of_le (by positivity) hb
  have hI := integral_wpow_annulus_le_pow hd (p := p) (by simp only [p]; positivity) (by simp only [p]; linarith) hK1
  rw [hpe] at hI
  have hJi : Continuous fun ω => s J ω * (s i ω / bPaper s i K) :=
    (continuous_scoreI hB J).mul ((continuous_scoreI hB i).div_const _)
  have hint1 : IntegrableOn (fun ω => |s J ω * (s i ω / bPaper s i K)|)
      (closedAnnulus 1 K : Set (EuclideanSpace ℝ (Fin d))) :=
    hJi.abs.continuousOn.integrableOn_compact (closedAnnulus_isCompact _ _)
  have hint2 : IntegrableOn (fun ω : EuclideanSpace ℝ (Fin d) => C ^ 2 / bPaper s i K * (1 + ‖ω‖) ^ (-p))
      (closedAnnulus 1 K) := (integrableOn_wpow_closedAnnulus volume p 1 K).const_mul _
  have hpt : ∀ ω ∈ (closedAnnulus 1 K : Set (EuclideanSpace ℝ (Fin d))),
      |s J ω * (s i ω / bPaper s i K)| ≤ C ^ 2 / bPaper s i K * (1 + ‖ω‖) ^ (-p) := fun ω _ => by
    have h1 := hC J ω
    have h2 := hC i ω
    rw [hB.γJ] at h1
    have hw : wP ((d : ℝ) / 2) ω * wP (γ i) ω = (1 + ‖ω‖) ^ (-p) := by
      unfold wP; rw [← Real.rpow_add (by positivity)]; congr 1; simp only [p]; ring
    rw [abs_mul, abs_div, abs_of_pos hbpos]
    calc |s J ω| * (|s i ω| / bPaper s i K) ≤ (C * wP ((d : ℝ) / 2) ω) * (C * wP (γ i) ω / bPaper s i K) :=
          mul_le_mul h1 (div_le_div_of_nonneg_right h2 hbpos.le) (by positivity)
            (le_trans (abs_nonneg _) h1)
      _ = C ^ 2 / bPaper s i K * (wP ((d : ℝ) / 2) ω * wP (γ i) ω) := by ring
      _ = C ^ 2 / bPaper s i K * (1 + ‖ω‖) ^ (-p) := by rw [hw]
  calc |∫ ω in (closedAnnulus 1 K : Set (EuclideanSpace ℝ (Fin d))), s J ω * (s i ω / bPaper s i K)|
      ≤ ∫ ω in (closedAnnulus 1 K : Set (EuclideanSpace ℝ (Fin d))), |s J ω * (s i ω / bPaper s i K)| :=
        abs_integral_le_integral_abs
    _ ≤ ∫ ω in (closedAnnulus 1 K : Set (EuclideanSpace ℝ (Fin d))), C ^ 2 / bPaper s i K * (1 + ‖ω‖) ^ (-p) :=
        setIntegral_mono_on hint1 hint2 (closedAnnulus_measurableSet _ _) hpt
    _ = C ^ 2 / bPaper s i K * ∫ ω in (closedAnnulus 1 K : Set (EuclideanSpace ℝ (Fin d))), (1 + ‖ω‖) ^ (-p) :=
        integral_const_mul _ _
    _ ≤ C ^ 2 / bPaper s i K * (Vd d * 2 ^ d * K ^ e / e) := mul_le_mul_of_nonneg_left hI (by positivity)
    _ ≤ C ^ 2 / (c * K ^ e) * (Vd d * 2 ^ d * K ^ e / e) := by
        refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hb) ?_
        positivity
    _ = C ^ 2 * (Vd d * 2 ^ d * (1 / e)) / c := by field_simp
    _ ≤ C ^ 2 * (Vd d * 2 ^ d * S) / c := by
        refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)) hc.le
        exact mul_le_mul_of_nonneg_left (hS i hi) (by positivity)

set_option maxHeartbeats 1000000 in
/-- **An instance of `LowerStepInputs` on `H = L²(ℝ^d)` from Assumption `gd-ass:boundary`** (item 3 of D5):
`s_J ↦ 1_{1≤|ω|≤K_n}s_J`, `w_j ↦ 1_{1≤|ω|≤K_n}s_j/b_j(K_n)`, `b = (b_j(K_n))_j`, `L = log K_n`,
`I_v = ∫_{ρ≤|ω|≤K}s_v²`, `E_lat = ElatC`, `E_diag = EdiagC`, `V = {v_J = 1}`, `ℓ = 0`, `A' = A|S^{d-1}|`,
`c₁ = c_G/2`, `q_c = q`, `C_R = C'R²·2d|B₁|`, `T = C'max(2d|B₁|, c_b⁻¹)τ²`. Hypotheses: the score part of
`gd-ass:boundary` with `A > 0`; the design (`K = h^{-(1-a)}`, `a < 1`, `log(1/h) ≥ (1/d - o)log n`); `ρ ≥ 1`,
`ρ → ∞`, `log ρ = o(log n)`; `ε' → 0` (Lemma `gd-lem:close`); `I_n ⪰ 0`; and the trace link `TraceLinkHyp`. -/
theorem lowerStepInputs_of_boundaryI {d q : ℕ} (hd : 0 < d) (J : Fin q) {s : Fin q → EuclideanSpace ℝ (Fin d) → ℝ}
    {γ : Fin q → ℝ} {A : ℝ} (hB : BoundaryScoreAssI d q J s γ A) (hA : 0 < A) {C Cd C₀ : ℝ} (hC : 0 ≤ C)
    (hCd : 0 ≤ Cd) :
    ∃ c₁ > 0, ∃ C' ≥ 0, ∃ cb > 0, ∀ (I : ℕ → Matrix (Fin q) (Fin q) ℝ) (a a' Xj η R τ r : ℝ)
      (h K ρ ε' oh : ℕ → ℝ), a < 1 → a' < 1 → 0 ≤ Xj → 0 ≤ r →
      (∀ n, 0 < h n) → (∀ n, K n = h n ^ (-(1 - a))) → Tendsto oh atTop (𝓝 0) →
      (∀ᶠ n in atTop, (1 / (d : ℝ) - oh n) * Real.log n ≤ Real.log (1 / h n)) →
      (∀ n, 1 ≤ ρ n) → Tendsto ρ atTop atTop → Tendsto (fun n => Real.log (ρ n) / Real.log n) atTop (𝓝 0) →
      Tendsto ε' atTop (𝓝 0) → (∀ n v, 0 ≤ v ⬝ᵥ (I n *ᵥ v)) →
      TraceLinkHyp I J s γ C Cd C₀ r R τ a' Xj η K ρ ε' →
      LowerStepInputs I J (Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) {v | v J = 1} d a a' 0 Xj
        (A * Vd d) c₁ q (C' * R ^ 2 * (2 * d * (volume : Measure (EuclideanSpace ℝ (Fin d))).real (Metric.ball 0 1)))
        (C' * max (2 * Vd d) cb⁻¹ * τ ^ 2) η := by
  obtain ⟨cG, hcG, hgram⟩ := hB.gram
  obtain ⟨cb, hcb, hbtK⟩ := hB.hbt hd
  obtain ⟨Cs, _, hCs⟩ := hB.envAll
  obtain ⟨cbl, hcbl, hbl⟩ := hB.blow
  obtain ⟨C', hC', h3⟩ := lower_step3_power_logK hd J γ hB.γJ hB.γa (C₀ := C₀) hC hCd
  obtain ⟨D, hD⟩ := hB.inner_bdd hd
  refine ⟨cG / 2, by positivity, C', hC', cb, hcb, fun I a a' Xj η R τ r h K ρ ε' oh ha ha' hXj hr hh hKh hoh
    hdes hρ1 hρ hρlog hε' hPSD htr => ?_⟩
  obtain ⟨hKpos, hlogK, hLK, hK, hρK, hrρK⟩ := design_inputs (r := r) hd ha hh hKh hoh hdes hρ1 hρ hρlog
  set bt : ℕ → Fin q → ℝ := fun n b => bPaper s b (K n)
  have hbt : ∀ᶠ n in atTop, ∀ b, b ≠ J → cb * bSqP d (γ b) (K n) ≤ bt n b ^ 2 := hK.eventually hbtK
  obtain ⟨o3, ho3, h3n⟩ := h3 K ρ ε' r bt R τ cb hr hcb hK hρ1 hrρK hbt hε'
  obtain ⟨ob, hob, hbn⟩ := lower_band_power hd J γ hB.γJ hB.γa s (fun b ω _ => hCs b ω) K ρ bt cb hcb hK hρ1
    (hρ.eventually_ge_atTop 2) hρK hbt
  set F : ℕ → ℝ := fun n => ∫ ω in (closedAnnulus 1 (K n) : Set (EuclideanSpace ℝ (Fin d))), s J ω ^ 2
  obtain ⟨oA, hoA, hoA0, hAn⟩ := exists_o_of_forall_eventually (A' := A * Vd d) (L := fun n => Real.log (K n))
    (G := F) (hLK.eventually_gt_atTop 0) (fun ε hε => hK.eventually (hB.logJ ε hε))
  obtain ⟨oT, hoT, hTn⟩ := htr
  set sJ : ℕ → Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) := fun n => cutLp (K n) (s J)
  set w : ℕ → {i : Fin q // i ≠ J} → Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    fun n i => cutLp (K n) (fun ω => s i ω / bPaper s i (K n))
  have hcs := continuous_scoreI hB
  have hcw : ∀ n (i : {i : Fin q // i ≠ J}), Continuous fun ω => s i ω / bPaper s i (K n) :=
    fun n i => (hcs i).div_const _
  have hnormJ : ∀ n, ‖sJ n‖ ^ 2 = F n := fun n =>
    norm_sq_Lp_eq_setIntegral (closedAnnulus_measurableSet _ _) (cutLp_ae _ (hcs J))
  -- `‖s_J‖ → ∞`
  have hV := Vd_pos hd
  have hFlow : ∀ᶠ n in atTop, A * Vd d / 2 * Real.log (K n) ≤ F n := by
    filter_upwards [hK.eventually (hB.logJ (A * Vd d / 2) (by positivity))] with n hn
    exact le_trans (le_of_eq (by ring)) hn
  have hsJT : Tendsto (fun n => ‖sJ n‖) atTop atTop := by
    have h1 : Tendsto (fun n => Real.sqrt (A * Vd d / 2 * Real.log (K n))) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp (hLK.const_mul_atTop (by positivity))
    refine tendsto_atTop_mono' _ ?_ h1
    filter_upwards [hFlow] with n hn
    rw [← Real.sqrt_sq (norm_nonneg (sJ n)), hnormJ]
    exact Real.sqrt_le_sqrt hn
  set oe : ℕ → ℝ := fun n => |D| / ‖sJ n‖
  have hoe : Tendsto oe atTop (𝓝 0) := tendsto_const_nhds.div_atTop hsJT
  set o : ℕ → ℝ := fun n => |oA n| + |oe n| + |ob n| + |o3 n| + |oT n| + |oh n|
  have ho : Tendsto o atTop (𝓝 0) := by
    have := (((((hoA.abs.add hoe.abs).add hob.abs).add ho3.abs).add hoT.abs).add hoh.abs)
    simpa [o] using this
  have hlogn : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine ⟨o, fun n => Real.log (K n), sJ, w, bt,
    fun n v => ∫ ω in (closedAnnulus (ρ n) (K n) : Set (EuclideanSpace ℝ (Fin d))), (∑ b, v b * s b ω) ^ 2,
    fun n v => ElatC d C r (ρ n) (K n) 0 (powM C₀ (fun b => |v b|) γ) (powO C₀ (fun b => |v b|) γ),
    fun n v => EdiagC d Cd R τ (ε' n) (ρ n) (K n) (powM C₀ (fun b => |v b|) γ) (powO C₀ (fun b => |v b|) γ),
    ho, ?_⟩
  filter_upwards [hdes, hAn, hK.eventually hgram, hK.eventually hD, hK.eventually hbl, hK.eventually_ge_atTop 1,
    hsJT.eventually_gt_atTop 0, h3n, hbn, hTn, hrρK, hLK.eventually_ge_atTop 0, hlogn.eventually_ge_atTop 0,
    ho.eventually (ge_mem_nhds (by linarith : (0 : ℝ) < 1 - a'))]
    with n hdes_n hA_n hgram_n hD_n hbl_n hK1 hsJpos h3_n hb_n hT_n hrρK_n hL0 hlogn0 hosmall
  have a1 := abs_nonneg (oA n)
  have a2 := abs_nonneg (oe n)
  have a3 := abs_nonneg (ob n)
  have a4 := abs_nonneg (o3 n)
  have a5 := abs_nonneg (oT n)
  have a6 := abs_nonneg (oh n)
  have hoe_le : |oe n| ≤ o n := by simp only [o]; linarith
  have hob_le : |ob n| ≤ o n := by simp only [o]; linarith
  have ho3_le : |o3 n| ≤ o n := by simp only [o]; linarith
  have hoT_le : |oT n| ≤ o n := by simp only [o]; linarith
  have hoh_le : |oh n| ≤ o n := by simp only [o]; linarith
  have hoA_le : |oA n| ≤ o n := by simp only [o]; linarith
  have hbpos : ∀ i, i ≠ J → 0 < bt n i := fun i hi =>
    lt_of_lt_of_le (mul_pos hcbl (Real.rpow_pos_of_pos (by linarith) _)) (hbl_n i hi)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- design
    have h1 : (1 - a) * (1 / (d : ℝ) - o n) * Real.log n ≤ (1 - a) * ((1 / (d : ℝ) - oh n) * Real.log n) := by
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by linarith)) hlogn0
      linarith [le_abs_self (oh n)]
    have h2 := mul_le_mul_of_nonneg_left hdes_n (by linarith : (0 : ℝ) ≤ 1 - a)
    rw [hlogK n]; linarith
  · -- `‖s_J‖² ≥ (A' - o)log K`
    rw [hnormJ]
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hL0) hA_n
    linarith [le_abs_self (oA n)]
  · -- Gram
    intro x
    have e := norm_sq_cut_comb (K n) 0 (hcs J) (hcw n) x
    rw [zero_smul, zero_add] at e
    simp only [zero_mul, zero_add] at e
    rw [e]
    have := hgram_n x
    linarith
  · -- `|⟪s_J, w_j⟫| ≤ o‖s_J‖`
    intro i
    rw [inner_cut (K n) (hcs J) (hcw n i)]
    refine (hD_n i.1 i.2).trans ?_
    have h1 : |D| = oe n * ‖sJ n‖ := by simp only [oe]; field_simp
    calc D ≤ |D| := le_abs_self D
      _ = oe n * ‖sJ n‖ := h1
      _ ≤ o n * ‖sJ n‖ := mul_le_mul_of_nonneg_right ((le_abs_self _).trans hoe_le) (norm_nonneg _)
  · intro v hv
    set x := xco (J := J) (bt n) v
    have hX : 0 ≤ x ⬝ᵥ x := dot_self_nonneg' x
    have hLX : 0 ≤ Real.log (K n) + x ⬝ᵥ x := by linarith
    obtain ⟨hE1, hE2⟩ := h3_n v hv
    refine ⟨?_, ?_, ?_, ?_⟩
    · -- band
      have e := norm_sq_cut_comb (K n) 1 (hcs J) (hcw n) x
      rw [one_smul] at e
      have hint : ∀ ω, 1 * s J ω + ∑ i, x i * (s i ω / bPaper s i (K n)) = ∑ b, v b * s b ω := fun ω => by
        rw [Fintype.sum_eq_add_sum_subtype_ne _ J, hv, one_mul]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        have hne : bPaper s i.1 (K n) ≠ 0 := (hbpos i.1 i.2).ne'
        simp only [x, xco, bt]
        field_simp
      simp only [hint] at e
      change ‖sJ n + ∑ i, x i • w n i‖ ^ 2 - o n * (Real.log (K n) + x ⬝ᵥ x) ≤ _
      rw [e]
      have hcv : Continuous fun ω => (∑ b, v b * s b ω) ^ 2 :=
        (continuous_finsetSum _ fun b _ => continuous_const.mul (hcs b)).pow 2
      have hsplit := setIntegral_closedAnnulus_split_le (E := EuclideanSpace ℝ (Fin d)) volume
        (f := fun ω => (∑ b, v b * s b ω) ^ 2) (fun ω => sq_nonneg _)
        (hcv.continuousOn.integrableOn_compact (closedAnnulus_isCompact _ _)) (hρ1 n) hrρK_n.2
      have hb2 := hb_n v hv
      have hb3 : ob n * (Real.log (K n) + x ⬝ᵥ x) ≤ o n * (Real.log (K n) + x ⬝ᵥ x) :=
        mul_le_mul_of_nonneg_right ((le_abs_self _).trans hob_le) hLX
      linarith
    · -- `E_lat`
      exact hE1.trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans ho3_le) hLX)
    · -- `E_diag`
      refine hE2.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg q))
      have h1 : o3 n ≤ o n := (le_abs_self _).trans ho3_le
      have := mul_le_mul_of_nonneg_right h1 hL0
      have := mul_le_mul_of_nonneg_right h1 hX
      nlinarith
    · -- the trace link, with `o ≥ o_T`
      have hT := hT_n v hv
      set B := (1 - η) * ((∫ ω in (closedAnnulus (ρ n) (K n) : Set (EuclideanSpace ℝ (Fin d))),
          (∑ b, v b * s b ω) ^ 2) -
        ElatC d C r (ρ n) (K n) 0 (powM C₀ (fun b => |v b|) γ) (powO C₀ (fun b => |v b|) γ)) -
        η⁻¹ * EdiagC d Cd R τ (ε' n) (ρ n) (K n) (powM C₀ (fun b => |v b|) γ) (powO C₀ (fun b => |v b|) γ)
      have hcoef : 0 ≤ Xj * (1 - a' - o n) := mul_nonneg hXj (by linarith)
      by_cases hB0 : 0 ≤ B
      · refine le_trans (mul_le_mul_of_nonneg_right ?_ hB0) hT
        exact mul_le_mul_of_nonneg_left (by linarith [le_abs_self (oT n)]) hXj
      · exact le_trans (mul_nonpos_of_nonneg_of_nonpos hcoef (by linarith)) (hPSD n v)


/-- **Power envelope system** under `BoundaryScoreAssI`, with a positive constant (`envSys_pow_of_grad`). -/
theorem BoundaryScoreAssI.envSys_pow {d q : ℕ} {J : Fin q} {s : Fin q → EuclideanSpace ℝ (Fin d) → ℝ}
    {γ : Fin q → ℝ} {A : ℝ} (hB : BoundaryScoreAssI d q J s γ A) :
    ∃ C₀ Cs : ℝ, 0 < C₀ ∧ ∀ (K : Set (EuclideanSpace ℝ (Fin d))) (v : Fin q → ℝ),
      EnvSys K (fun ω => ∑ b, v b * s b ω) (powM C₀ (fun b => |v b|) γ) (powO C₀ (fun b => |v b|) γ) Cs := by
  obtain ⟨Ce, hCe0, hCe⟩ := hB.envAll
  obtain ⟨Cg, hCg⟩ := hB.grad
  exact envSys_pow_of_grad hB.diff hCe0 hCe hCg hB.γ_range

end MLEJets.Part1Lower

namespace MLEJets.Part1Lower

open Filter Topology MeasureTheory Matrix GaussianLean GaussianLean.R1 GaussianLean.L2CosSin
open scoped InnerProductSpace


/-- **`gd-thm:lower` from `ass:boundary` and the trace link, constants depending on `(m, j)`**: as
`gd_thm_lower_of_boundary`, but the constants `C_c(m,j)`, `C_d(m,j)`, `C₀(m,j)` of `lem:tv-sum` and
`τ_{m,j}(R) → 0` may depend on the degree `m` and the taper `χ_j`. -/
theorem gd_thm_lower_of_boundaryI' {d q : ℕ} (hd : 0 < d) (J : Fin q) {s : Fin q → EuclideanSpace ℝ (Fin d) → ℝ}
    {γ : Fin q → ℝ} {A : ℝ} (hB : BoundaryScoreAssI d q J s γ A) (hA : 0 < A) {Cc Cd C₀ : ℕ → ℕ → ℝ}
    (hC : ∀ m j, 0 ≤ Cc m j) (hCd : ∀ m j, 0 ≤ Cd m j) (I : ℕ → Matrix (Fin q) (Fin q) ℝ)
    (hPSD : ∀ n v, 0 ≤ v ⬝ᵥ (I n *ᵥ v)) {Xinf : ℝ}
    (hXinf : 0 < Xinf) {a X : ℕ → ℝ} {τ : ℕ → ℕ → ℝ → ℝ} (ha : Tendsto a atTop (𝓝 0)) (ha1 : ∀ m, a m < 1)
    (hX : Tendsto X atTop (𝓝 Xinf)) (hX0 : ∀ j, 0 ≤ X j) (hτ : ∀ m j, Tendsto (τ m j) atTop (𝓝 0))
    (hin : ∀ m j : ℕ, ∀ η : ℝ, 0 < η → η ≤ 1 → ∀ R : ℝ, 1 ≤ R → ∃ (r : ℝ) (h K ρ ε' oh : ℕ → ℝ), 0 ≤ r ∧
      (∀ n, 0 < h n) ∧ (∀ n, K n = h n ^ (-(1 - a m))) ∧ Tendsto oh atTop (𝓝 0) ∧
      (∀ᶠ n in atTop, (1 / (d : ℝ) - oh n) * Real.log n ≤ Real.log (1 / h n)) ∧ (∀ n, 1 ≤ ρ n) ∧
      Tendsto ρ atTop atTop ∧ Tendsto (fun n => Real.log (ρ n) / Real.log n) atTop (𝓝 0) ∧
      Tendsto ε' atTop (𝓝 0) ∧
      TraceLinkHyp I J s γ (Cc m j) (Cd m j) (C₀ m j) r R (τ m j R) 0 (X j) η K ρ ε') :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      (∀ w : Fin q → ℝ, w J = 1 → (1 - ε) * (Xinf * (A * Vd d) / d * Real.log n) ≤ w ⬝ᵥ (I n *ᵥ w)) ∧
      (1 - ε) * (Xinf * (A * Vd d) / d * Real.log n) ≤ GaussianLean.Skeleton.P2effInfo (I n) J := by
  have hVd := Vd_pos hd
  refine gd_thm_lower' I J (Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) (d := (d : ℝ))
    (A' := A * Vd d) (by exact_mod_cast hd) (mul_pos hA hVd) hXinf ha hX ?_
  intro m j η hη hη1
  obtain ⟨c₁, hc₁, C', hC', cb, hcb, hL⟩ :=
    lowerStepInputs_of_boundaryI (C₀ := C₀ m j) hd J hB hA (hC m j) (hCd m j)
  refine ⟨c₁, hc₁, q, Nat.cast_nonneg q, fun R => C' * max (2 * Vd d) cb⁻¹ * τ m j R ^ 2,
    fun R => C' * R ^ 2 * (2 * d * (volume : Measure (EuclideanSpace ℝ (Fin d))).real (Metric.ball 0 1)),
    fun R => mul_nonneg (mul_nonneg hC' ((by positivity : (0 : ℝ) ≤ 2 * Vd d).trans (le_max_left _ _)))
      (sq_nonneg _), by simpa using ((hτ m j).pow 2).const_mul (C' * max (2 * Vd d) cb⁻¹), ?_⟩
  intro R hR
  obtain ⟨r, h, K, ρ, ε', oh, hr, hh, hKh, hoh, hdes, hρ1, hρ, hρlog, hε', htr⟩ := hin m j η hη hη1 R hR
  exact hL I (a m) 0 (X j) η R (τ m j R) r h K ρ ε' oh (ha1 m) (by norm_num) (hX0 j) hr hh hKh hoh hdes hρ1 hρ
    hρlog hε' hPSD htr

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ}

/-- **`gd-thm:lower` for the concrete Gaussian information, constants depending on `(m, j)`** (as
`gd_thm_lower_P1`). -/
theorem gd_thm_lower_P1I' (hd : 0 < d) (J : Fin q) {s : Fin q → EuclideanSpace ℝ (Fin d) → ℝ}
    {γ : Fin q → ℝ} {A : ℝ} (hB : BoundaryScoreAssI d q J s γ A) (hA : 0 < A) {Cc Cd C₀ : ℕ → ℕ → ℝ}
    (hC : ∀ m j, 0 ≤ Cc m j) (hCd : ∀ m j, 0 ≤ Cd m j) (C : Bridge.P1CovData q N d)
    (hx : ∀ n, Function.Injective (C.x n)) (hpos : ∀ n u η ω, 0 < C.F n u η ω)
    {DrE : ℕ → (Fin q → ℝ) → N → EuclideanSpace ℝ (Fin d) → ((Fin q → ℝ) →L[ℝ] ℝ)}
    (hdrm : ∀ n η a, Measurable fun ω => DrE n 0 η ω (Pi.single a 1))
    (hdri : ∀ n η a, Integrable fun ω => DrE n 0 η ω (Pi.single a 1) * C.f0 ω) {Xinf : ℝ}
    (hXinf : 0 < Xinf) {a X : ℕ → ℝ} {τ : ℕ → ℕ → ℝ → ℝ} (ha : Tendsto a atTop (𝓝 0)) (ha1 : ∀ m, a m < 1)
    (hX : Tendsto X atTop (𝓝 Xinf)) (hX0 : ∀ j, 0 ≤ X j) (hτ : ∀ m j, Tendsto (τ m j) atTop (𝓝 0))
    (hin : ∀ m j : ℕ, ∀ η : ℝ, 0 < η → η ≤ 1 → ∀ R : ℝ, 1 ≤ R → ∃ (r : ℝ) (h K ρ ε' oh : ℕ → ℝ) (k : ℕ → ℕ)
      (e : ∀ n, Fin (k n) → Fin (C.K n)) (_ : ∀ n, Function.Injective (e n)) (Wh' : (C.sub k e).Whitening),
      0 ≤ r ∧ (∀ n, 0 < h n) ∧ (∀ n, K n = h n ^ (-(1 - a m))) ∧ Tendsto oh atTop (𝓝 0) ∧
      (∀ᶠ n in atTop, (1 / (d : ℝ) - oh n) * Real.log n ≤ Real.log (1 / h n)) ∧ (∀ n, 1 ≤ ρ n) ∧
      Tendsto ρ atTop atTop ∧ Tendsto (fun n => Real.log (ρ n) / Real.log n) atTop (𝓝 0) ∧
      Tendsto ε' atTop (𝓝 0) ∧
      SubHSLowerHyp C k e Wh' DrE J s γ (Cc m j) (Cd m j) (C₀ m j) r R (τ m j R) 0 (X j) η
        K ρ ε') :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      (∀ w : Fin q → ℝ, w J = 1 → (1 - ε) * (Xinf * (A * Vd d) / d * Real.log n) ≤
        w ⬝ᵥ ((C.toCovData hx hpos DrE).info n C.η0 *ᵥ w)) ∧
      (1 - ε) * (Xinf * (A * Vd d) / d * Real.log n) ≤
        GaussianLean.Skeleton.P2effInfo ((C.toCovData hx hpos DrE).info n C.η0) J := by
  refine gd_thm_lower_of_boundaryI' (C₀ := C₀) hd J hB hA hC hCd (fun n => (C.toCovData hx hpos DrE).info n C.η0)
    (fun n v => Bridge.P1CovData.quad_info_nonneg hx hpos hdri n v) hXinf ha ha1 hX hX0 hτ ?_
  intro m j η hη hη1 R hR
  obtain ⟨r, h, K, ρ, ε', oh, k, e, he, Wh', hr, hh, hKh, hoh, hdes, hρ1, hρ, hρlog, hε', hT⟩ :=
    hin m j η hη hη1 R hR
  exact ⟨r, h, K, ρ, ε', oh, hr, hh, hKh, hoh, hdes, hρ1, hρ, hρlog, hε',
    traceLinkHyp_of_sub C hx hpos hdrm hdri he Wh' J s γ _ _ _ _ _ _ _ _ _ _ _ _ hT⟩

end MLEJets.Part1Lower

namespace MLEJets.Part1Lower

open Filter Topology MeasureTheory Matrix GaussianLean GaussianLean.R1 GaussianLean.Taper
  GaussianLean.WeightedL2 MLEJets.TvClose
open scoped InnerProductSpace

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

set_option maxHeartbeats 1000000 in
/-- **`gd-thm:lower` on the concrete information, end to end.** Hypotheses: `gd-ass:boundary` (score part
`BoundaryScoreAss` with `A > 0`, density part `BoundaryDensityAss`), `f₀` even and the score symbols even (real
field), the symbols of `DrE` at `η₀` equal to `s`, `ass:design` (`AssDesign D`, eventually nonempty designs), and a
taper sequence `χ_j ∈ C_c^∞(D°)`, `χ_j ≢ 0`, `|χ_j| ≤ 1`, with `0 ≤ X_j ≤ ∫χ_j²/(2(2π)^d)`, `X_j → X_∞ > 0`. -/
theorem gd_thm_lower_P1_concreteI (hd : 0 < d) (J : Fin q) {s : Fin q → E → ℝ} {γ : Fin q → ℝ} {A : ℝ}
    (hB : BoundaryScoreAssI d q J s γ A) (hA : 0 < A) (hseven : ∀ b ω, s b (-ω) = s b ω)
    (C : Bridge.P1CovData q N d) {β : ℝ} (hDen : BoundaryDensityAss d C.f0 β)
    (heven : ∀ ω, C.f0 (-ω) = C.f0 ω)
    (hx : ∀ n, Function.Injective (C.x n)) (hpos : ∀ n u η ω, 0 < C.F n u η ω)
    {DrE : ℕ → (Fin q → ℝ) → N → E → ((Fin q → ℝ) →L[ℝ] ℝ)}
    (hdrm : ∀ n η a, Measurable fun ω => DrE n 0 η ω (Pi.single a 1))
    (hdri : ∀ n η a, Integrable fun ω => DrE n 0 η ω (Pi.single a 1) * C.f0 ω)
    (hDs : ∀ n b ω, DrE n 0 C.η0 ω (Pi.single b 1) = s b ω)
    {D : Set E} (hdes : AssDesign D C.x) (hKn : ∀ᶠ n in atTop, 0 < C.K n)
    {Xinf : ℝ} (hXinf : 0 < Xinf) {X : ℕ → ℝ} (hX : Tendsto X atTop (𝓝 Xinf)) (hX0 : ∀ j, 0 ≤ X j)
    (χ : ℕ → E → ℝ) (hχ : ∀ j, IsTaper (χ j)) (hne : ∀ j, ∃ x, χ j x ≠ 0) (h1 : ∀ j x, |χ j x| ≤ 1)
    (hχD : ∀ j, tsupport (χ j) ⊆ interior D)
    (hXχ : ∀ j, X j ≤ (∫ x, χ j x ^ 2) / (2 * (2 * Real.pi) ^ d)) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      (∀ w : Fin q → ℝ, w J = 1 → (1 - ε) * (Xinf * (A * Vd d) / d * Real.log n) ≤
        w ⬝ᵥ ((C.toCovData hx hpos DrE).info n C.η0 *ᵥ w)) ∧
      (1 - ε) * (Xinf * (A * Vd d) / d * Real.log n) ≤
        GaussianLean.Skeleton.P2effInfo ((C.toCovData hx hpos DrE).info n C.η0) J := by
  have hd1 : 1 ≤ d := hd
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  obtain ⟨C₀, Cs, hC₀p, henv⟩ := hB.envSys_pow
  obtain ⟨Cf, hf⟩ := hDen.densityRatio C.f0_meas
  obtain ⟨cf, Cf', hcf, hbd⟩ := hDen.bounds
  have hCf' : 0 < Cf' := by
    have h0 := hbd 0
    have : (0 : ℝ) < (1 + ‖(0 : E)‖) ^ (-(2 * β)) := by positivity
    nlinarith [h0.1, h0.2]
  obtain ⟨Ce, hCe, hsenv⟩ := hB.envAll
  have hsm : ∀ b, Measurable (s b) := fun b => (hB.diff b).continuous.measurable
  have hγ : ∀ b, 0 ≤ γ b := fun b => (hB.γ_range b).1
  have hγd : ∀ b, 2 * γ b ≤ d := fun b => by have := (hB.γ_range b).2; linarith
  have hβ := hDen.two_beta
  -- LPR degrees and the exponents `a_m`
  set mL : ℕ → ℕ := fun m => m + d + ⌈β⌉₊ with hmL
  set a : ℕ → ℝ := fun m => closeExp d (mL m) with ha
  have hmd : ∀ m, d ≤ mL m := fun m => by simp only [mL]; omega
  have hβm : ∀ m, 2 * β < 2 * (mL m : ℝ) + 2 + d := fun m => by
    have := Nat.le_ceil β
    simp only [mL]; push_cast; linarith [(by positivity : (0 : ℝ) ≤ m)]
  have ha0 : Tendsto a atTop (𝓝 0) := by
    have hden : Tendsto (fun m : ℕ => (mL m : ℝ) + 1 + d) atTop atTop := by
      refine tendsto_atTop_mono (fun m => ?_) tendsto_natCast_atTop_atTop
      simp only [mL]; push_cast; linarith [(by positivity : (0 : ℝ) ≤ ⌈β⌉₊)]
    simpa [a, closeExp] using (tendsto_const_nhds (x := 2 * (d : ℝ))).div_atTop hden
  have ha1 : ∀ m, a m < 1 := fun m => by
    simp only [a, closeExp]
    rw [div_lt_one (by positivity)]
    have : (d : ℝ) ≤ mL m := by exact_mod_cast hmd m
    linarith
  obtain ⟨hρ1, hρ, hρlog⟩ := rhoLog_props
  choose Cb Cc hCb hCc hsub using fun j => subHSLowerHyp_of_constr2C C DrE J s γ C₀ hsm hf hDen.slowVar (hχ j)
    (hne j) (Classical.choose (TaperChristoffel.exists_cube_of_isBounded (hχ j).compact.isCompact.isBounded))
    (Classical.choose_spec (Classical.choose_spec
      (TaperChristoffel.exists_cube_of_isBounded (hχ j).compact.isCompact.isBounded))).1
    ((subset_tsupport _).trans (Classical.choose_spec (Classical.choose_spec
      (TaperChristoffel.exists_cube_of_isBounded (hχ j).compact.isCompact.isBounded))).2)
    (h1 j) (aτ := 2 * β + (d : ℝ) / 2) le_rfl Cs
  refine gd_thm_lower_P1I' (Cc := fun _ j => Cc j) (Cd := fun _ j => Cb j) (C₀ := fun _ _ => C₀)
    (τ := fun _ j R => tauR (angFT (cplx (χ j))) (2 * β + (d : ℝ) / 2) R) hd J hB hA (fun _ j => hCc j)
    (fun _ j => hCb j) C hx hpos hdrm hdri hXinf ha0 ha1 hX hX0 (fun _ j => tauR_taper_tendsto (hχ j) _) ?_
  intro m j η hη hη1 R hR
  set cub := TaperChristoffel.exists_cube_of_isBounded (hχ j).compact.isCompact.isBounded
  -- the compact `K₂ ⊆ D°` around the support of `χ_j`
  obtain ⟨δ, hδ, hδD⟩ := (hχ j).compact.isCompact.exists_cthickening_subset_open isOpen_interior (hχD j)
  set K₂ := Metric.cthickening δ (tsupport (χ j))
  have hK₂c : IsCompact K₂ :=
    Metric.isCompact_of_isClosed_isBounded Metric.isClosed_cthickening
      (hχ j).compact.isCompact.isBounded.cthickening
  have hK₂i : tsupport (χ j) ⊆ interior K₂ := fun x hx =>
    interior_maximal (Metric.thickening_subset_cthickening δ _) Metric.isOpen_thickening
      (Metric.self_subset_thickening hδ _ hx)
  obtain ⟨oh, hoh, hfb⟩ := hdes K₂ hK₂c hδD
  set h : ℕ → ℝ := fun n => max (fillDist K₂ (C.x n)) (((n : ℝ) + 1) ^ (-(2 : ℝ))) with hh_def
  have hh : ∀ n, 0 < h n := fun n => lt_max_of_lt_right (by positivity)
  have hhb : ∀ᶠ n in atTop, h n ≤ (n : ℝ) ^ (-(1 / (d : ℝ)) + oh n) := by
    filter_upwards [hfb, hoh.eventually (eventually_ge_nhds (by norm_num : (-1 : ℝ) < 0)),
      eventually_ge_atTop 1] with n hn hon hn1
    refine max_le hn ?_
    have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    have e1 : (-(2 : ℝ)) ≤ -(1 / (d : ℝ)) + oh n := by
      have : 1 / (d : ℝ) ≤ 1 := by rw [div_le_one hd0]; exact_mod_cast hd1
      linarith
    calc ((n : ℝ) + 1) ^ (-(2 : ℝ)) ≤ (n : ℝ) ^ (-(2 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by norm_num)
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hn1' e1
  have hlog := log_inv_ge_of_fill hh hhb
  have hh0 := tendsto_zero_of_log_bound hd hh hoh hlog
  have hfill : ∀ᶠ n in atTop, ∀ y ∈ K₂, ∃ i, dist (C.x n i) y ≤ h n := by
    filter_upwards [hKn] with n hn y hy
    obtain ⟨i, hi⟩ := exists_dist_le_fillDist hK₂c.isBounded hn (C.x n) y hy
    exact ⟨i, hi.trans (le_max_left _ _)⟩
  obtain ⟨k, e, he, Wh', ε', εU, hε', hεU0, hεU, hC2⟩ := constr2HypC_concrete C hd1 hcf hCf' hβ
    (fun ω => (hbd ω).1) (fun ω => (hbd ω).2) heven (hχ j) (hne j) (h1 j) _
    (Classical.choose_spec (Classical.choose_spec cub)).1
    ((subset_tsupport _).trans (Classical.choose_spec (Classical.choose_spec cub)).2) hK₂i (mL m) (hmd m)
    (hβm m) s γ hγ hγd hCe hsenv hsm hseven hC₀p hx h hh hh0 hfill DrE J (fun n => max 1 (Real.log n)) hdri hDs
  have hXj : X j ≤ (∫ x, χ j x ^ 2) / ((2 * Real.pi) ^ d * 1 ^ 2) / 2 := by
    rw [one_pow, mul_one, div_div, mul_comm]; exact hXχ j
  exact ⟨√d * (2 * Real.pi / Classical.choose (Classical.choose_spec cub)), h, _, _, ε', oh, k, e, he, Wh',
    by have := (Classical.choose_spec (Classical.choose_spec cub)).1; positivity, hh, fun _ => rfl, hoh, hlog,
    hρ1, hρ, hρlog, hε',
    hsub j k e Wh' R η (X j) _ _ ε' εU (by linarith) hη hη1 (hX0 j) hXj hρ hεU0 hεU
      (Eventually.of_forall fun n v _ => henv _ v) hC2⟩


set_option maxHeartbeats 1000000 in
/-- **`gd-thm:lower`, paper form.** Under `ass:design` (`AssDesign D`, eventually nonempty designs) and
`gd-ass:boundary` (`BoundaryScoreAss` with `A ≥ 0`, `BoundaryDensityAss`), `f₀` and the score symbols even (real
field), `DrE(0,η₀) = s`, and `D` bounded with `|∂D| = 0`, `|D̄| > 0`: for every `ε > 0`, eventually
`I^eff_n ≥ (1 − ε)κ log n`, `κ = |D̄|A|S^{d-1}|/{2d(2π)^d}` — that is, `liminf I^eff_n/log n ≥ κ`. No taper
inputs. -/
theorem gd_thm_lower_paperI (hd : 0 < d) (J : Fin q) {s : Fin q → E → ℝ} {γ : Fin q → ℝ} {A : ℝ}
    (hB : BoundaryScoreAssI d q J s γ A) (hA : 0 ≤ A) (hseven : ∀ b ω, s b (-ω) = s b ω)
    (C : Bridge.P1CovData q N d) {β : ℝ} (hDen : BoundaryDensityAss d C.f0 β)
    (heven : ∀ ω, C.f0 (-ω) = C.f0 ω)
    (hx : ∀ n, Function.Injective (C.x n)) (hpos : ∀ n u η ω, 0 < C.F n u η ω)
    {DrE : ℕ → (Fin q → ℝ) → N → E → ((Fin q → ℝ) →L[ℝ] ℝ)}
    (hdrm : ∀ n η a, Measurable fun ω => DrE n 0 η ω (Pi.single a 1))
    (hdri : ∀ n η a, Integrable fun ω => DrE n 0 η ω (Pi.single a 1) * C.f0 ω)
    (hDs : ∀ n b ω, DrE n 0 C.η0 ω (Pi.single b 1) = s b ω)
    {D : Set E} (hD : Bornology.IsBounded D) (hfr : volume (frontier D) = 0)
    (hvol : 0 < (volume (closure D)).toReal) (hdes : AssDesign D C.x) (hKn : ∀ᶠ n in atTop, 0 < C.K n) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      (1 - ε) * ((volume (closure D)).toReal * A * Vd d / (2 * d * (2 * Real.pi) ^ d) * Real.log n) ≤
        GaussianLean.Skeleton.P2effInfo ((C.toCovData hx hpos DrE).info n C.η0) J := by
  intro ε hε
  rcases hA.lt_or_eq with hA | hA
  · obtain ⟨χ, X, hχ, hne, h1, hts, hX0, hXχ, hX⟩ := exists_tapers hD hfr hvol
    have hlow := gd_thm_lower_P1_concreteI hd J hB hA hseven C hDen heven hx hpos hdrm hdri hDs hdes hKn
      (by positivity) hX hX0 χ hχ hne h1 hts hXχ ε hε
    refine hlow.mono fun n hn => le_trans (le_of_eq ?_) hn.2
    have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
    field_simp
  · subst hA
    exact Eventually.of_forall fun n => by
      simpa using effInfo_nonneg C hx hpos hdri J n

end MLEJets.Part1Lower
