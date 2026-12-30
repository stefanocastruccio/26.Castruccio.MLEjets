import MLEJets.IntermediateAny
import MLEJets.MaternDesignsF2

/-!
# Main-text `thm:designs` with the general intermediate-order clause

* **`designs_ii_intermediate_paper`**: `designs_ii_intermediate_any` with only the paper's assumptions: `hseven`,
  `hDs`, `hdrm`, `hdri` are removed exactly as in `designs_paper_F2` (from `hFeven`, `hsD`, `hDrE` and
  `info_freeze`). For every coordinate `b` with `γ_b < d/2`, `log (I_n)_{bb}/log n → 1 - 2γ_b/d`; no coordinate of
  the boundary order and no Gram proviso is needed.
* **`designs_paper_F3`**: `designs_paper_F2` with its intermediate clause (stated for `b ≠ J`) replaced by the general
  one (every `b` with `γ_b < d/2`).
* **`designs_matern_F3`**: the Matérn witness, including the intermediate clause for the coordinate `τ = 1`
  (`γ = 0`): `log (I_n)_{11}/log n → 1`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.Part1Lower

open Filter Topology MeasureTheory Set GaussianLean GaussianLean.R1 GaussianLean.Taper Metric

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

set_option maxHeartbeats 1000000 in
/-- **`thm:designs`(ii), intermediate orders, from the paper's assumptions only**: `ass:ellip` (`hE`, `hFeven`),
`ass:score`(a) + `ass:regjet` at the truth (`hS`, `hsD`), `ass:design` (`hdes`), the encoding `hDrE`
(`DrE = ∂_u(f_u/f₀ - 1)` at `0`) and the design data. For every `b` with `γ_b < d/2`:
`log (I_n)_{bb}/log n → 1 - 2γ_b/d`. -/
theorem designs_ii_intermediate_paper (hd : 0 < d) {s : Fin q → E → ℝ} {γ Acoef : Fin q → ℝ}
    (C : Bridge.P1CovData q N d) {β : ℝ} (hE : AssEllipP d C.f0 β) (hS : AssScoreRegjet d q C.f0 s γ Acoef)
    (hx : ∀ n, Function.Injective (C.x n)) (hpos : ∀ n u η ω, 0 < C.F n u η ω)
    (hFeven : ∀ n u ω, C.F n u C.η0 (-ω) = C.F n u C.η0 ω)
    (hsD : ∀ n b ω, HasDerivAt (fun t : ℝ => Real.log (C.F n (t • Pi.single b 1) C.η0 ω)) (s b ω) (0 : ℝ))
    {DrE : ℕ → (Fin q → ℝ) → N → E → ((Fin q → ℝ) →L[ℝ] ℝ)}
    (hDrE : ∀ n ω, HasFDerivAt (fun u => C.F n u C.η0 ω / C.f0 ω - 1) (DrE n 0 C.η0 ω) 0)
    {D : Set E} (hD : Bornology.IsBounded D) (hfr : volume (frontier D) = 0)
    (hvol : 0 < (volume (closure D)).toReal) (hKn : ∀ n, C.K n = n) (hxD : ∀ n j, C.x n j ∈ D)
    (hdes : AssDesign D C.x) (b : Fin q) (hb : γ b < (d : ℝ) / 2) :
    Tendsto (fun n : ℕ => Real.log ((C.toCovData hx hpos DrE).info n C.η0 b b) / Real.log n) atTop
      (𝓝 (1 - 2 * γ b / d)) := by
  have hDs : ∀ n b ω, DrE n 0 C.η0 ω (Pi.single b 1) = s b ω := fun n b ω =>
    fderiv_single_eq_of_log C hpos (hDrE n ω) (hsD n b ω)
  have hseven : ∀ b ω, s b (-ω) = s b ω := score_even_of_even C hsD hFeven
  obtain ⟨DrE', hDrE'⟩ : ∃ DrE' : ℕ → (Fin q → ℝ) → N → E → ((Fin q → ℝ) →L[ℝ] ℝ),
      DrE' = fun n u _ ω => DrE n u C.η0 ω := ⟨_, rfl⟩
  have hinfo : ∀ n, (C.toCovData hx hpos DrE').info n C.η0 = (C.toCovData hx hpos DrE).info n C.η0 := by
    subst hDrE'; exact info_freeze C hx hpos DrE
  have hDsη : ∀ n (η : N) b ω, DrE' n 0 η ω (Pi.single b 1) = s b ω := by
    subst hDrE'; exact fun n _ b ω => hDs n b ω
  have hsm : ∀ a, Measurable (s a) := fun a => (hS.diff a).continuous.measurable
  obtain ⟨Ce, hCe⟩ := hS.env
  have hdrm : ∀ n η a, Measurable fun ω => DrE' n 0 η ω (Pi.single a 1) := fun n η a => by
    have : (fun ω => DrE' n 0 η ω (Pi.single a 1)) = s a := funext fun ω => hDsη n η a ω
    rw [this]; exact hsm a
  have hdri : ∀ n η a, Integrable fun ω => DrE' n 0 η ω (Pi.single a 1) * C.f0 ω := fun n η a => by
    have : (fun ω => DrE' n 0 η ω (Pi.single a 1) * C.f0 ω) = fun ω => s a ω * C.f0 ω :=
      funext fun ω => by rw [← hDsη n η a ω]
    rw [this]
    refine (C.f0_int.const_mul (max Ce 0)).mono' ((hsm a).mul C.f0_meas).aestronglyMeasurable
      (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (C.f0_pos ω)]
    refine mul_le_mul_of_nonneg_right ((hCe a ω).trans ?_) (C.f0_pos ω).le
    calc Ce * wP (γ a) ω ≤ max Ce 0 * wP (γ a) ω :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by unfold wP; positivity)
      _ ≤ max Ce 0 * 1 := mul_le_mul_of_nonneg_left (wP_le_one (hS.γ_nonneg a) ω) (le_max_right _ _)
      _ = max Ce 0 := mul_one _
  have h := designs_ii_intermediate_any hd C hE hS hseven hx hpos hdrm hdri (fun n => hDsη n C.η0) hD hfr hvol hKn hxD hdes b hb
  refine h.congr fun n => ?_
  rw [hinfo n]

set_option maxHeartbeats 1000000 in
/-- **Main-text `thm:designs` (i)–(iii) from the paper's assumptions only, general intermediate clause.**
Same hypotheses and conclusions as `designs_paper_F2`, except that the intermediate-order clause of (ii) holds for
every coordinate `b` with `γ_b < d/2` (it does not use `J`, `hγJ`, `hlow`, `hgram`, `hFd`, `hU`, `τ`). -/
theorem designs_paper_F3 (hd : 0 < d) (J : Fin q) {s : Fin q → E → ℝ} {γ Acoef : Fin q → ℝ}
    (C : Bridge.P1CovData q N d) {β : ℝ} (hE : AssEllipP d C.f0 β) (hS : AssScoreRegjet d q C.f0 s γ Acoef)
    (hγJ : γ J = (d : ℝ) / 2) (hlow : ∀ a, a ≠ J → γ a < (d : ℝ) / 2)
    (hgram : ∃ cG > 0, ∀ᶠ K in atTop, ∀ x : {i : Fin q // i ≠ J} → ℝ,
      cG * (x ⬝ᵥ x) ≤ ∫ ω in (closedAnnulus 1 K : Set E), (∑ i, x i * (s i ω / bPaper s i K)) ^ 2)
    (hx : ∀ n, Function.Injective (C.x n)) (hpos : ∀ n u η ω, 0 < C.F n u η ω)
    (hFeven : ∀ n u ω, C.F n u C.η0 (-ω) = C.F n u C.η0 ω)
    (hsD : ∀ n b ω, HasDerivAt (fun t : ℝ => Real.log (C.F n (t • Pi.single b 1) C.η0 ω)) (s b ω) (0 : ℝ))
    {DrE : ℕ → (Fin q → ℝ) → N → E → ((Fin q → ℝ) →L[ℝ] ℝ)}
    (hDrE : ∀ n ω, HasFDerivAt (fun u => C.F n u C.η0 ω / C.f0 ω - 1) (DrE n 0 C.η0 ω) 0)
    {D : Set E} (hD : Bornology.IsBounded D) (hfr : volume (frontier D) = 0)
    (hvol : 0 < (volume (closure D)).toReal) (hKn : ∀ n, C.K n = n) (hxD : ∀ n j, C.x n j ∈ D)
    (τ : Fin q) (hτ : ∀ ω, s τ ω = 1)
    -- (iii)
    {Fd S2 : ℕ → ℝ → E → ℝ} {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hFd : ∀ n x, |x| ≤ δ₀ → ∀ ω, HasDerivAt (fun t => C.F n (t • Pi.single J 1) C.η0 ω) (Fd n x ω) x)
    (hU : AssUnifCurve C J Fd S2 δ₀) :
    -- (i)
    (∀ n, (C.toCovData hx hpos DrE).info n C.η0 τ τ = (n : ℝ) / 2) ∧
    -- (ii), below the boundary order: every design
    (∀ b, b ≠ J → ∃ Cu : ℝ, ∀ n : ℕ, 1 ≤ n →
      (C.toCovData hx hpos DrE).info n C.η0 b b ≤ Cu * (n : ℝ) ^ (1 - 2 * γ b / d)) ∧
    -- (ii), every coordinate below the boundary order: designs without large gaps (general form)
    (AssDesign D C.x → ∀ b, γ b < (d : ℝ) / 2 →
      Tendsto (fun n : ℕ => Real.log ((C.toCovData hx hpos DrE).info n C.η0 b b) / Real.log n) atTop
        (𝓝 (1 - 2 * γ b / d))) ∧
    -- (ii), boundary order
    (AssDesign D C.x →
      Tendsto (fun n : ℕ => (C.toCovData hx hpos DrE).info n C.η0 J J / Real.log n) atTop
        (𝓝 ((volume (closure D)).toReal / (2 * (2 * Real.pi) ^ d) * (Acoef J * Vd d) / d)) ∧
      Tendsto (fun n : ℕ => GaussianLean.Skeleton.P2effInfo ((C.toCovData hx hpos DrE).info n C.η0) J /
        Real.log n) atTop (𝓝 ((volume (closure D)).toReal / (2 * (2 * Real.pi) ^ d) * (Acoef J * Vd d) / d))) ∧
    -- (iii), on the submodel `θ₀ + xe_J`
    (∀ (θhat : ∀ n, EuclideanSpace ℝ (Fin (C.K n)) → ℝ), (∀ n, Measurable (θhat n)) → ∀ θ0 : ℝ, ∀ c : ℝ,
      c < 1 / ((volume (closure D)).toReal * Acoef J * Vd d / (2 * d * (2 * Real.pi) ^ d)) →
      ∀ᶠ M in atTop, ∀ᶠ n : ℕ in atTop,
        ∃ x ∈ Icc (-(M / √(Real.log n))) (M / √(Real.log n)),
          ENNReal.ofReal c < ENNReal.ofReal (Real.log n) *
            ∫⁻ y, ENNReal.ofReal ((θhat n y - θ0 - x) ^ 2) ∂(ProbabilityTheory.multivariateGaussian 0
              (C.Sig n (x • Pi.single J 1) C.η0))) ∧
    -- (iii), the full model ("whether or not the other terms are known")
    (∀ (θhat : ∀ n, EuclideanSpace ℝ (Fin (C.K n)) → ℝ), (∀ n, Measurable (θhat n)) → ∀ θ0 : ℝ, ∀ c : ℝ,
      c < 1 / ((volume (closure D)).toReal * Acoef J * Vd d / (2 * d * (2 * Real.pi) ^ d)) →
      ∀ᶠ M in atTop, ∀ᶠ n : ℕ in atTop,
        ∃ u : Fin q → ℝ, ‖u‖ ≤ M / √(Real.log n) ∧
          ENNReal.ofReal c < ENNReal.ofReal (Real.log n) *
            ∫⁻ y, ENNReal.ofReal ((θhat n y - (θ0 + u J)) ^ 2) ∂(ProbabilityTheory.multivariateGaussian 0
              (C.Sig n u C.η0))) := by
  obtain ⟨hi, hup, -, hbd, hiii, hfull⟩ := designs_paper_F2 hd J C hE hS hγJ hlow hgram hx hpos hFeven hsD hDrE
    hD hfr hvol hKn hxD τ hτ hδ₀ hFd hU
  exact ⟨hi, hup, fun hdes b hb => designs_ii_intermediate_paper hd C hE hS hx hpos hFeven hsD hDrE hD hfr hvol
    hKn hxD hdes b hb, hbd, hiii, hfull⟩

local notation "E4" => EuclideanSpace ℝ (Fin 4)

set_option maxHeartbeats 1000000 in
/-- **`designs_paper_F3` on the Matérn witness**: (i) `(I_n)_{ττ} = n/2`; (ii) `(I_n)_{JJ}/log n → β²/(64π²)`,
`I^eff/log n → β²/(64π²)`; (iii) for the full model, every `c < 64π²/β²`. -/
theorem designs_matern_F3 {α β : ℝ} (hα : 0 < α) (hβ : 2 < β) :
    let C := maternP1 hα hβ id (cubePt 4)
    let I := C.toCovData (fun n => cubePt_injective (by norm_num) n) (fun _ u _ ω => maternFam_pos hα β u ω)
      (maternDrE α β)
    (∀ n, I.info n C.η0 1 1 = (n : ℝ) / 2) ∧
    Tendsto (fun n : ℕ => Real.log (I.info n C.η0 1 1) / Real.log n) atTop (𝓝 1) ∧
    Tendsto (fun n : ℕ => I.info n C.η0 0 0 / Real.log n) atTop (𝓝 (β ^ 2 / (64 * Real.pi ^ 2))) ∧
    Tendsto (fun n : ℕ => GaussianLean.Skeleton.P2effInfo (I.info n C.η0) 0 / Real.log n) atTop
      (𝓝 (β ^ 2 / (64 * Real.pi ^ 2))) ∧
    (∀ (θhat : ∀ n, EuclideanSpace ℝ (Fin (C.K n)) → ℝ), (∀ n, Measurable (θhat n)) → ∀ θ0 : ℝ, ∀ c : ℝ,
      c < 64 * Real.pi ^ 2 / β ^ 2 →
      ∀ᶠ M in atTop, ∀ᶠ n : ℕ in atTop,
        ∃ u : Fin 2 → ℝ, ‖u‖ ≤ M / √(Real.log n) ∧
          ENNReal.ofReal c < ENNReal.ofReal (Real.log n) *
            ∫⁻ y, ENNReal.ofReal ((θhat n y - (θ0 + u 0)) ^ 2) ∂(ProbabilityTheory.multivariateGaussian 0
              (C.Sig n u C.η0))) := by
  intro C I
  have hβ0 : 0 < β := by linarith
  have hx : ∀ n, Function.Injective (C.x n) := fun n => cubePt_injective (by norm_num) n
  have hpos : ∀ n u η ω, 0 < C.F n u η ω := fun _ u _ ω => maternFam_pos hα β u ω
  have hDrE : ∀ n ω, HasFDerivAt (fun u => C.F n u C.η0 ω / C.f0 ω - 1) (maternDrE α β n 0 C.η0 ω) 0 :=
    fun n ω => (maternG_diff hα β ω 0).hasFDerivAt
  have hsD : ∀ n b ω, HasDerivAt (fun t : ℝ => Real.log (C.F n (t • Pi.single b 1) C.η0 ω))
      (maternScore α β b ω) (0 : ℝ) := fun n b ω => by
    rw [← maternDrE_zero hα β n C.η0 b ω]
    exact log_hasDerivAt_of_fderiv C hpos (hDrE n ω)
  have hFeven : ∀ n u ω, C.F n u C.η0 (-ω) = C.F n u C.η0 ω := fun n u ω => by
    show maternFam α β u (-ω) = maternFam α β u ω
    simp only [maternFam, maternDens_even]
  have hFd : ∀ n x, |x| ≤ 1 → ∀ ω, HasDerivAt (fun t => C.F n (t • Pi.single 0 1) C.η0 ω) (maternFd α β x ω) x :=
    fun n x _ ω => (maternFd_hasDerivAt hα β ω x).congr_of_eventuallyEq
      (Eventually.of_forall fun t => maternCurve hα hβ n t ω)
  have hgram := (maternBoundaryScore hα hβ0).gram
  have hD := designs_paper_F3 (d := 4) (by norm_num) 0 C (maternAssEllip hα hβ) (maternAssScoreRegjet hα hβ0)
    (by norm_num) (fun a => by fin_cases a <;> intro hne <;> first | exact absurd rfl hne | norm_num) hgram
    hx hpos hFeven hsD hDrE unitCube_bounded (unitCube_convex.addHaar_frontier volume)
    (by rw [unitCube_volume]; norm_num) (fun n => rfl) (fun n j => cubePt_mem j) 1 (maternScore_one α β)
    one_pos hFd (maternAssUnifCurve hα hβ)
  obtain ⟨hi, -, hint, hbd, -, hfull⟩ := hD
  have hdes := assDesign_cube (d := 4) (by norm_num)
  have hA0 : (![β ^ 2, 1] : Fin 2 → ℝ) 0 = β ^ 2 := rfl
  have hκ : (volume (closure (unitCube 4))).toReal / (2 * (2 * Real.pi) ^ 4) * ((![β ^ 2, 1] : Fin 2 → ℝ) 0 *
      Vd 4) / ((4 : ℕ) : ℝ) = β ^ 2 / (64 * Real.pi ^ 2) := by
    rw [hA0, unitCube_volume, Vd_four]; push_cast; field_simp; ring
  have hκ' : 1 / ((volume (closure (unitCube 4))).toReal * (![β ^ 2, 1] : Fin 2 → ℝ) 0 * Vd 4 /
      (2 * ((4 : ℕ) : ℝ) * (2 * Real.pi) ^ 4)) = 64 * Real.pi ^ 2 / β ^ 2 := by
    rw [hA0, unitCube_volume, Vd_four]; push_cast; field_simp; ring
  obtain ⟨hb1, hb2⟩ := hbd hdes
  rw [hκ] at hb1 hb2
  have h1 := hint hdes 1 (by norm_num)
  have hg1 : (1 : ℝ) - 2 * (![2, 0] : Fin 2 → ℝ) 1 / ((4 : ℕ) : ℝ) = 1 := by norm_num
  rw [hg1] at h1
  exact ⟨hi, h1, hb1, hb2, fun θhat hT θ0 c hc => hfull θhat hT θ0 c (by rw [hκ']; exact hc)⟩

end MLEJets.Part1Lower
