import MLEJets.LowerTraceLink

/-!
# `gd-thm:lower` with the paper's order of limits

The paper's order of limits in `gd-thm:lower` is `n → ∞`, then `R → ∞`, `η → 0`, `m → ∞`, and finally `χ ↑ 1_D`.
The taper `χ_j` is the outermost limit, so the constants of `lem:tv-sum` (the `E_diag`, `E_lat` constants) and
`τ_R = τ(𝓕χ_j, a_τ, R)` may depend on `j` (and on `m`). `gd_thm_lower_gen` (`Part1Lower`) needs them uniform in `j`.

* `gd_thm_lower_gen'`: Steps 4–5 when, for each `m`, `j`, `η`, there are `c₁ > 0`, `q_c ≥ 0`, `T(R) ≥ 0` with
  `T(R) → 0` (`T = C_ττ_R²`) and `C_R` such that `LowerStepInputs` holds for all `R ≥ 1`. This is weaker than the
  hypothesis of `gd_thm_lower_gen`, which is recovered (`gd_thm_lower_gen_of_uniform`).
* `gd_thm_lower'`: the `v_J = 1` form with the efficient information.
* `gd_thm_lower_of_boundary'`, `gd_thm_lower_P1'`, `gd_thm_lower_P1_design'`: the wiring of `LowerTraceLink` with
  the constants `C_c, C_d, C₀` and `τ` of the trace link depending on `(m, j)`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.Part1Lower

open Filter Topology MeasureTheory Matrix GaussianLean GaussianLean.R1 GaussianLean.L2CosSin
open scoped InnerProductSpace

set_option maxHeartbeats 1000000 in
/-- **Steps 4–5 of `gd-thm:lower` in the paper's order of limits.** For each `m` (`a_m → 0`, `a'_m → 0`), taper
index `j` (`X_j → X∞`) and `η ∈ (0,1]`, there are `c₁ > 0`, `q_c ≥ 0`, `T ≥ 0` with `T(R) → 0` as `R → ∞`, and
`C_R`, such that `LowerStepInputs` holds for all `R ≥ 1`. Then for every `ε > 0`, eventually
`vᵀI_nv ≥ (1-ε)(X∞A'/d)log n` on `V`. The constants may depend on `(m, j, η)`. -/
theorem gd_thm_lower_gen' {q : ℕ} (I : ℕ → Matrix (Fin q) (Fin q) ℝ) (J : Fin q) (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (V : Set (Fin q → ℝ)) {d A' Xinf : ℝ} (hd : 0 < d)
    (hA' : 0 < A') (hXinf : 0 < Xinf) {a a' ℓ X : ℕ → ℝ}
    (ha : Tendsto a atTop (𝓝 0)) (ha' : Tendsto a' atTop (𝓝 0)) (hX : Tendsto X atTop (𝓝 Xinf))
    (hsteps : ∀ m j : ℕ, ∀ η : ℝ, 0 < η → η ≤ 1 → ∃ c₁ > 0, ∃ qc ≥ (0 : ℝ), ∃ T CR : ℝ → ℝ,
      (∀ R, 0 ≤ T R) ∧ Tendsto T atTop (𝓝 0) ∧ ∀ R : ℝ, 1 ≤ R →
        LowerStepInputs I J H V d (a m) (a' m) (ℓ m) (X j) A' c₁ qc (CR R) (T R) η) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ v ∈ V, (1 - ε) * (Xinf * A' / d * Real.log n) ≤ v ⬝ᵥ (I n *ᵥ v) := by
  intro ε hε
  set δ := min ε 1 / 16 with hδdef
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 / 16 := by have := min_le_right ε 1; simp only [hδdef]; linarith
  have hδε : 1 - ε ≤ 1 - 10 * δ := by have := min_le_left ε 1; simp only [hδdef]; linarith
  obtain ⟨m, hm, hm'⟩ : ∃ m, a m ≤ δ ∧ a' m ≤ δ / 2 :=
    ((ha.eventually (ge_mem_nhds hδ0)).and (ha'.eventually (ge_mem_nhds (by positivity)))).exists
  obtain ⟨j, hj⟩ : ∃ j, (1 - δ) * Xinf ≤ X j :=
    (hX.eventually (le_mem_nhds (show (1 - δ) * Xinf < Xinf by nlinarith))).exists
  obtain ⟨c₁, hc₁, qc, hqc, T, CR, hT0, hT, hst⟩ := hsteps m j δ hδ0 (by linarith)
  obtain ⟨R, hR1, hR⟩ : ∃ R : ℝ, 1 ≤ R ∧ qc * T R / δ ≤ min (δ * A') (c₁ / 4) := by
    have ht : Tendsto (fun R => qc * T R / δ) atTop (𝓝 0) := by
      simpa using (hT.const_mul qc).div_const δ
    exact ((eventually_ge_atTop 1).and (ht.eventually (ge_mem_nhds (by positivity)))).exists
  obtain ⟨o, L, sJ, w, b, Iv, Elat, Ediag, ho, hev⟩ := hst R hR1
  set κ : ℝ := 1 + Fintype.card {i : Fin q // i ≠ J} / c₁
  set δ' : ℕ → ℝ := fun n => |o n| * κ
  have hδ' : Tendsto δ' atTop (𝓝 0) := by
    have := (ho.abs).mul_const κ; simpa [δ'] using this
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  set K0 : ℝ := |qc / δ * CR R| * d / (δ * A' * ((1 - δ) * (1 - δ)))
  have ev1 : ∀ᶠ n in atTop, δ' n ≤ min (min δ (c₁ / 8)) (min (δ * A' / (2 + qc / δ)) (c₁ * δ / (4 * (qc + 1)))) :=
    hδ'.eventually (ge_mem_nhds (by positivity))
  have ev2 : ∀ᶠ n in atTop, |o n| ≤ min (min 1 (δ / 2)) (min (δ * A') (δ / (2 * d))) := by
    have h := ho.abs; rw [abs_zero] at h; exact h.eventually (ge_mem_nhds (by positivity))
  have ev3 : ∀ᶠ n : ℕ in atTop, K0 ≤ Real.log n := hlog.eventually_ge_atTop K0
  have ev4 : ∀ᶠ n : ℕ in atTop, 0 ≤ Real.log n := hlog.eventually_ge_atTop 0
  have ev5 : ∀ᶠ n : ℕ in atTop, ℓ m ≤ (1 - δ) * δ / (2 * d) * Real.log n := by
    have hc : 0 < (1 - δ) * δ / (2 * d) := by
      have : 0 < 1 - δ := by linarith
      positivity
    exact ((hlog.const_mul_atTop hc).eventually_ge_atTop (ℓ m))
  filter_upwards [hev, ev1, ev2, ev3, ev4, ev5] with n hn h1 h2 h3 h4 h5 v hv
  obtain ⟨hLn, hSn, hGn, hεn, hvn⟩ := hn
  obtain ⟨hIv, hlat, hdiag, hQ⟩ := hvn v hv
  have := lower_per_n (sJ n) (w n) (xco (J := J) (b n) v) (δ' := δ' n) hc₁ hqc hδ0 hδ1 hA' hd hXinf (hT0 R) hR
    hj hm hm'
    (h2.trans ((min_le_left _ _).trans (min_le_left _ _)))
    (h2.trans ((min_le_left _ _).trans (min_le_right _ _)))
    (h2.trans ((min_le_right _ _).trans (min_le_left _ _)))
    (h2.trans ((min_le_right _ _).trans (min_le_right _ _))) h5 rfl
    (h1.trans ((min_le_left _ _).trans (min_le_left _ _)))
    (h1.trans ((min_le_left _ _).trans (min_le_right _ _)))
    (h1.trans ((min_le_right _ _).trans (min_le_left _ _)))
    (h1.trans ((min_le_right _ _).trans (min_le_right _ _))) h3 h4 hLn hSn hGn hεn hIv hlat hdiag hQ
  exact le_trans (mul_le_mul_of_nonneg_right hδε (by positivity)) this

/-- The hypothesis of `gd_thm_lower_gen` (constants uniform in `m`, `j`) implies that of `gd_thm_lower_gen'`. -/
theorem gd_thm_lower_gen_of_uniform {q : ℕ} (I : ℕ → Matrix (Fin q) (Fin q) ℝ) (J : Fin q) (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (V : Set (Fin q → ℝ)) {d A' c₁ qc Cτ : ℝ}
    (hc₁ : 0 < c₁) (hqc : 0 ≤ qc) (hCτ : 0 ≤ Cτ) {a a' ℓ X : ℕ → ℝ} {τ CR : ℝ → ℝ}
    (hτ : Tendsto τ atTop (𝓝 0))
    (hsteps : ∀ m j : ℕ, ∀ η : ℝ, 0 < η → η ≤ 1 → ∀ R : ℝ, 1 ≤ R →
      LowerStepInputs I J H V d (a m) (a' m) (ℓ m) (X j) A' c₁ qc (CR R) (Cτ * τ R ^ 2) η) :
    ∀ m j : ℕ, ∀ η : ℝ, 0 < η → η ≤ 1 → ∃ c₁ > 0, ∃ qc ≥ (0 : ℝ), ∃ T CR : ℝ → ℝ,
      (∀ R, 0 ≤ T R) ∧ Tendsto T atTop (𝓝 0) ∧ ∀ R : ℝ, 1 ≤ R →
        LowerStepInputs I J H V d (a m) (a' m) (ℓ m) (X j) A' c₁ qc (CR R) (T R) η :=
  fun m j η hη hη1 => ⟨c₁, hc₁, qc, hqc, fun R => Cτ * τ R ^ 2, CR, fun R => by positivity,
    by simpa using (hτ.pow 2).const_mul Cτ, fun R hR => hsteps m j η hη hη1 R hR⟩

/-- **`gd-thm:lower`, paper's order of limits**: the `v_J = 1` form and the efficient information. -/
theorem gd_thm_lower' {q : ℕ} (I : ℕ → Matrix (Fin q) (Fin q) ℝ) (J : Fin q) (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {d A' Xinf : ℝ} (hd : 0 < d) (hA' : 0 < A')
    (hXinf : 0 < Xinf) {a X : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0)) (hX : Tendsto X atTop (𝓝 Xinf))
    (hsteps : ∀ m j : ℕ, ∀ η : ℝ, 0 < η → η ≤ 1 → ∃ c₁ > 0, ∃ qc ≥ (0 : ℝ), ∃ T CR : ℝ → ℝ,
      (∀ R, 0 ≤ T R) ∧ Tendsto T atTop (𝓝 0) ∧ ∀ R : ℝ, 1 ≤ R →
        LowerStepInputs I J H {v | v J = 1} d (a m) 0 0 (X j) A' c₁ qc (CR R) (T R) η) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      (∀ w : Fin q → ℝ, w J = 1 → (1 - ε) * (Xinf * A' / d * Real.log n) ≤ w ⬝ᵥ (I n *ᵥ w)) ∧
      (1 - ε) * (Xinf * A' / d * Real.log n) ≤ GaussianLean.Skeleton.P2effInfo (I n) J := by
  intro ε hε
  have h := gd_thm_lower_gen' I J H {v | v J = 1} (a' := fun _ => 0) (ℓ := fun _ => 0) hd hA' hXinf
    ha tendsto_const_nhds hX hsteps ε hε
  filter_upwards [h] with n hn
  refine ⟨fun w hw => hn w hw, ?_⟩
  have : Nonempty {w : Fin q → ℝ // w J = 1} := ⟨⟨Pi.single J 1, by simp⟩⟩
  exact le_ciInf fun w => hn w.1 w.2

/-- **`gd-thm:lower` from `ass:boundary` and the trace link, constants depending on `(m, j)`**: as
`gd_thm_lower_of_boundary`, but the constants `C_c(m,j)`, `C_d(m,j)`, `C₀(m,j)` of `lem:tv-sum` and
`τ_{m,j}(R) → 0` may depend on the degree `m` and the taper `χ_j`. -/
theorem gd_thm_lower_of_boundary' {d q : ℕ} (hd : 0 < d) (J : Fin q) {s : Fin q → EuclideanSpace ℝ (Fin d) → ℝ}
    {γ : Fin q → ℝ} {A : ℝ} (hB : BoundaryScoreAss d q J s γ A) (hA : 0 < A) {Cc Cd C₀ : ℕ → ℕ → ℝ}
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
    lowerStepInputs_of_boundary (C₀ := C₀ m j) hd J hB hA (hC m j) (hCd m j)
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
theorem gd_thm_lower_P1' (hd : 0 < d) (J : Fin q) {s : Fin q → EuclideanSpace ℝ (Fin d) → ℝ}
    {γ : Fin q → ℝ} {A : ℝ} (hB : BoundaryScoreAss d q J s γ A) (hA : 0 < A) {Cc Cd C₀ : ℕ → ℕ → ℝ}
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
  refine gd_thm_lower_of_boundary' (C₀ := C₀) hd J hB hA hC hCd (fun n => (C.toCovData hx hpos DrE).info n C.η0)
    (fun n v => Bridge.P1CovData.quad_info_nonneg hx hpos hdri n v) hXinf ha ha1 hX hX0 hτ ?_
  intro m j η hη hη1 R hR
  obtain ⟨r, h, K, ρ, ε', oh, k, e, he, Wh', hr, hh, hKh, hoh, hdes, hρ1, hρ, hρlog, hε', hT⟩ :=
    hin m j η hη hη1 R hR
  exact ⟨r, h, K, ρ, ε', oh, hr, hh, hKh, hoh, hdes, hρ1, hρ, hρlog, hε',
    traceLinkHyp_of_sub C hx hpos hdrm hdri he Wh' J s γ _ _ _ _ _ _ _ _ _ _ _ _ hT⟩

/-- **`gd-thm:lower` for the concrete information under `ass:design`, constants depending on `(m, j)`** (as
`gd_thm_lower_P1_design`). -/
theorem gd_thm_lower_P1_design' (hd : 0 < d) (J : Fin q) {s : Fin q → EuclideanSpace ℝ (Fin d) → ℝ}
    {γ : Fin q → ℝ} {A : ℝ} (hB : BoundaryScoreAss d q J s γ A) (hA : 0 < A) {Cc Cd C₀ : ℕ → ℕ → ℝ}
    (hC : ∀ m j, 0 ≤ Cc m j) (hCd : ∀ m j, 0 ≤ Cd m j) (C : Bridge.P1CovData q N d)
    (hx : ∀ n, Function.Injective (C.x n)) (hpos : ∀ n u η ω, 0 < C.F n u η ω)
    {DrE : ℕ → (Fin q → ℝ) → N → EuclideanSpace ℝ (Fin d) → ((Fin q → ℝ) →L[ℝ] ℝ)}
    (hdrm : ∀ n η a, Measurable fun ω => DrE n 0 η ω (Pi.single a 1))
    (hdri : ∀ n η a, Integrable fun ω => DrE n 0 η ω (Pi.single a 1) * C.f0 ω)
    {D K₂ : Set (EuclideanSpace ℝ (Fin d))} (hdes : AssDesign D C.x) (hK₂ : IsCompact K₂)
    (hK₂D : K₂ ⊆ interior D) (hh : ∀ n, 0 < fillDist K₂ (C.x n)) {Xinf : ℝ}
    (hXinf : 0 < Xinf) {a X : ℕ → ℝ} {τ : ℕ → ℕ → ℝ → ℝ} (ha : Tendsto a atTop (𝓝 0)) (ha1 : ∀ m, a m < 1)
    (hX : Tendsto X atTop (𝓝 Xinf)) (hX0 : ∀ j, 0 ≤ X j) (hτ : ∀ m j, Tendsto (τ m j) atTop (𝓝 0))
    (hin : ∀ m j : ℕ, ∀ η : ℝ, 0 < η → η ≤ 1 → ∀ R : ℝ, 1 ≤ R → ∃ (r : ℝ) (ρ ε' : ℕ → ℝ) (k : ℕ → ℕ)
      (e : ∀ n, Fin (k n) → Fin (C.K n)) (_ : ∀ n, Function.Injective (e n)) (Wh' : (C.sub k e).Whitening),
      0 ≤ r ∧ (∀ n, 1 ≤ ρ n) ∧ Tendsto ρ atTop atTop ∧ Tendsto (fun n => Real.log (ρ n) / Real.log n) atTop (𝓝 0) ∧
      Tendsto ε' atTop (𝓝 0) ∧
      SubHSLowerHyp C k e Wh' DrE J s γ (Cc m j) (Cd m j) (C₀ m j) r R (τ m j R) 0 (X j) η
        (fun n => fillDist K₂ (C.x n) ^ (-(1 - a m))) ρ ε') :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      (∀ w : Fin q → ℝ, w J = 1 → (1 - ε) * (Xinf * (A * Vd d) / d * Real.log n) ≤
        w ⬝ᵥ ((C.toCovData hx hpos DrE).info n C.η0 *ᵥ w)) ∧
      (1 - ε) * (Xinf * (A * Vd d) / d * Real.log n) ≤
        GaussianLean.Skeleton.P2effInfo ((C.toCovData hx hpos DrE).info n C.η0) J := by
  obtain ⟨oh, hoh, hf⟩ := hdes K₂ hK₂ hK₂D
  refine gd_thm_lower_P1' (C₀ := C₀) hd J hB hA hC hCd C hx hpos hdrm hdri hXinf ha ha1 hX hX0 hτ ?_
  intro m j η hη hη1 R hR
  obtain ⟨r, ρ, ε', k, e, he, Wh', hr, hρ1, hρ, hρlog, hε', hT⟩ := hin m j η hη hη1 R hR
  exact ⟨r, fun n => fillDist K₂ (C.x n), _, ρ, ε', oh, k, e, he, Wh', hr, hh, fun _ => rfl, hoh,
    log_inv_ge_of_fill hh hf, hρ1, hρ, hρlog, hε', hT⟩

end MLEJets.Part1Lower
