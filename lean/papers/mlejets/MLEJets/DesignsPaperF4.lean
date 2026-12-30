import MLEJets.DesignsPaperF3

/-!
# Main-text `thm:designs` with every clause of (ii) in the paper's generality

* `paper_frozen`: the paper's encodings (`hsD`, `hDrE`) give derivative symbols `DrE'` frozen at `η₀` with the same
  information at `η₀`, `DrE' e_b = s_b`, measurable, `· f₀` integrable.
* `auxData1`, `auxDrE1`, `aux1_info`: the one-coordinate auxiliary data (`F'_u = F_0`, `DrE' = DrE(e_J)·proj₀`),
  `(I'_n)_{00} = (I_n)_{JJ}`. Its Gram condition is vacuous (no other coordinate).
* **`designs_boundary_any`**: a coordinate `J` of the boundary order, any design of `n` distinct points in a bounded
  `D`: for every `ε > 0` eventually `(I_n)_{JJ} ≤ (κ_J + ε) log n`; under `ass:design`, `(I_n)_{JJ}/log n → κ_J`.
  No other coordinate is constrained (no `hlow`, no Gram condition).
* **`designs_upper_any`**: every `b` with `γ_b < d/2`, any design: `(I_n)_{bb} ≤ C_u n^{1-2γ_b/d}`; no boundary
  coordinate, no Gram condition (auxiliary two-coordinate data of `IntermediateAny`).
* **`designs_paper_F4`**, **`designs_matern_F4`**.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.Part1Lower

open Filter Topology MeasureTheory Set GaussianLean GaussianLean.R1 GaussianLean.Taper Metric

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The paper's encodings give derivative symbols frozen at `η₀`, with the same information at `η₀`. -/
theorem paper_frozen {s : Fin q → E → ℝ} {γ Acoef : Fin q → ℝ}
    (C : Bridge.P1CovData q N d) (hS : AssScoreRegjet d q C.f0 s γ Acoef)
    (hx : ∀ n, Function.Injective (C.x n)) (hpos : ∀ n u η ω, 0 < C.F n u η ω)
    (hsD : ∀ n b ω, HasDerivAt (fun t : ℝ => Real.log (C.F n (t • Pi.single b 1) C.η0 ω)) (s b ω) (0 : ℝ))
    {DrE : ℕ → (Fin q → ℝ) → N → E → ((Fin q → ℝ) →L[ℝ] ℝ)}
    (hDrE : ∀ n ω, HasFDerivAt (fun u => C.F n u C.η0 ω / C.f0 ω - 1) (DrE n 0 C.η0 ω) 0) :
    ∃ DrE' : ℕ → (Fin q → ℝ) → N → E → ((Fin q → ℝ) →L[ℝ] ℝ),
      (∀ n, (C.toCovData hx hpos DrE').info n C.η0 = (C.toCovData hx hpos DrE).info n C.η0) ∧
      (∀ n (η : N) b ω, DrE' n 0 η ω (Pi.single b 1) = s b ω) ∧
      (∀ n η a, Measurable fun ω => DrE' n 0 η ω (Pi.single a 1)) ∧
      (∀ n η a, Integrable fun ω => DrE' n 0 η ω (Pi.single a 1) * C.f0 ω) := by
  have hDs : ∀ n b ω, DrE n 0 C.η0 ω (Pi.single b 1) = s b ω := fun n b ω =>
    fderiv_single_eq_of_log C hpos (hDrE n ω) (hsD n b ω)
  have hDsη : ∀ n (η : N) b ω, (fun n u (_ : N) ω => DrE n u C.η0 ω) n 0 η ω (Pi.single b 1) = s b ω :=
    fun n _ b ω => hDs n b ω
  have hsm : ∀ a, Measurable (s a) := fun a => (hS.diff a).continuous.measurable
  obtain ⟨Ce, hCe⟩ := hS.env
  refine ⟨fun n u _ ω => DrE n u C.η0 ω, fun n => info_freeze C hx hpos DrE n, hDsη, fun n η a => ?_,
    fun n η a => ?_⟩
  · have : (fun ω => (fun n u (_ : N) ω => DrE n u C.η0 ω) n 0 η ω (Pi.single a 1)) = s a :=
      funext fun ω => hDsη n η a ω
    rw [this]; exact hsm a
  · have : (fun ω => (fun n u (_ : N) ω => DrE n u C.η0 ω) n 0 η ω (Pi.single a 1) * C.f0 ω) =
        fun ω => s a ω * C.f0 ω := funext fun ω => by rw [← hDsη n η a ω]
    rw [this]
    refine (C.f0_int.const_mul (max Ce 0)).mono' ((hsm a).mul C.f0_meas).aestronglyMeasurable
      (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (C.f0_pos ω)]
    refine mul_le_mul_of_nonneg_right ((hCe a ω).trans ?_) (C.f0_pos ω).le
    calc Ce * wP (γ a) ω ≤ max Ce 0 * wP (γ a) ω :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by unfold wP; positivity)
      _ ≤ max Ce 0 * 1 := mul_le_mul_of_nonneg_left (wP_le_one (hS.γ_nonneg a) ω) (le_max_right _ _)
      _ = max Ce 0 := mul_one _

/-! ## The one-coordinate auxiliary data -/

/-- The auxiliary one-coordinate data: same design, `F'_u = F_0`. -/
def auxData1 (C : Bridge.P1CovData q N d) : Bridge.P1CovData 1 N d where
  K := C.K
  x := C.x
  η0 := C.η0
  F n _ η := C.F n 0 η
  f0 := C.f0
  F_zero n := C.F_zero n
  f0_pos := C.f0_pos
  f0_meas := C.f0_meas
  F_int n _ η := C.F_int n 0 η
  F_meas n _ η := C.F_meas n 0 η

/-- The auxiliary derivative symbols `DrE' = DrE(e_J)·proj₀`. -/
def auxDrE1 (DrE : ℕ → (Fin q → ℝ) → N → E → ((Fin q → ℝ) →L[ℝ] ℝ)) (J : Fin q) :
    ℕ → (Fin 1 → ℝ) → N → E → ((Fin 1 → ℝ) →L[ℝ] ℝ) :=
  fun n _ η ω => DrE n 0 η ω (Pi.single J 1) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0

lemma auxDrE1_apply (DrE : ℕ → (Fin q → ℝ) → N → E → ((Fin q → ℝ) →L[ℝ] ℝ)) (J : Fin q)
    (n : ℕ) (u : Fin 1 → ℝ) (η : N) (ω : E) (v : Fin 1 → ℝ) :
    auxDrE1 DrE J n u η ω v = DrE n 0 η ω (Pi.single J 1) * v 0 := rfl

lemma auxDrE1_single (DrE : ℕ → (Fin q → ℝ) → N → E → ((Fin q → ℝ) →L[ℝ] ℝ)) (J : Fin q)
    (n : ℕ) (u : Fin 1 → ℝ) (η : N) (ω : E) (a : Fin 1) :
    auxDrE1 DrE J n u η ω (Pi.single a 1) = DrE n 0 η ω (Pi.single J 1) := by
  rw [auxDrE1_apply, Subsingleton.elim a 0, Pi.single_eq_same, mul_one]

/-- `(I'_n)_{00} = (I_n)_{JJ}`. -/
lemma aux1_info (C : Bridge.P1CovData q N d) (hx : ∀ n, Function.Injective (C.x n))
    (hpos : ∀ n u η ω, 0 < C.F n u η ω) (hpos' : ∀ n u η ω, 0 < (auxData1 C).F n u η ω)
    (DrE : ℕ → (Fin q → ℝ) → N → E → ((Fin q → ℝ) →L[ℝ] ℝ)) (J : Fin q) (n : ℕ) :
    ((auxData1 C).toCovData hx hpos' (auxDrE1 DrE J)).info n C.η0 0 0 =
      (C.toCovData hx hpos DrE).info n C.η0 J J := by
  have hd : (auxData1 C).dSigE (auxDrE1 DrE J) n C.η0 0 = C.dSigE DrE n C.η0 J := by
    unfold Bridge.P1CovData.dSigE
    congr 1
    funext ω
    rw [auxDrE1_single]
    rfl
  show ((((auxData1 C).Sig n 0 C.η0)⁻¹ * (auxData1 C).dSigE (auxDrE1 DrE J) n C.η0 0 *
    ((auxData1 C).Sig n 0 C.η0)⁻¹ * (auxData1 C).dSigE (auxDrE1 DrE J) n C.η0 0).trace / 2) =
    ((C.Sig n 0 C.η0)⁻¹ * C.dSigE DrE n C.η0 J * (C.Sig n 0 C.η0)⁻¹ * C.dSigE DrE n C.η0 J).trace / 2
  rw [hd]
  rfl

set_option maxHeartbeats 1000000 in
/-- **`thm:designs`(ii) at the boundary order, a single coordinate**: under `ass:ellip`, `ass:score`(a) and
`ass:regjet` at the truth, even score symbols, a coordinate `J` with `γ_J = d/2` (the other coordinates are not
constrained), and any design of `n` distinct points in a bounded `D` with `|D̄| > 0`:
for every `ε > 0` eventually `(I_n)_{JJ} ≤ (κ_J + ε) log n`, `κ_J = |D̄|A_J|S^{d-1}|/{2d(2π)^d}`; under
`ass:design` and `|∂D| = 0`, `(I_n)_{JJ}/log n → κ_J`. -/
theorem designs_boundary_any (hd : 0 < d) {s : Fin q → E → ℝ} {γ Acoef : Fin q → ℝ}
    (C : Bridge.P1CovData q N d) {β : ℝ} (hE : AssEllipP d C.f0 β) (hS : AssScoreRegjet d q C.f0 s γ Acoef)
    (hseven : ∀ b ω, s b (-ω) = s b ω)
    (hx : ∀ n, Function.Injective (C.x n)) (hpos : ∀ n u η ω, 0 < C.F n u η ω)
    {DrE : ℕ → (Fin q → ℝ) → N → E → ((Fin q → ℝ) →L[ℝ] ℝ)}
    (hdrm : ∀ n η a, Measurable fun ω => DrE n 0 η ω (Pi.single a 1))
    (hdri : ∀ n η a, Integrable fun ω => DrE n 0 η ω (Pi.single a 1) * C.f0 ω)
    (hDs : ∀ n b ω, DrE n 0 C.η0 ω (Pi.single b 1) = s b ω)
    {D : Set E} (hD : Bornology.IsBounded D) (hfr : volume (frontier D) = 0)
    (hvol : 0 < (volume (closure D)).toReal) (hKn : ∀ n, C.K n = n) (hxD : ∀ n j, C.x n j ∈ D)
    (J : Fin q) (hγJ : γ J = (d : ℝ) / 2) :
    (∀ ε > 0, ∀ᶠ n : ℕ in atTop, (C.toCovData hx hpos DrE).info n C.η0 J J ≤
      ((volume (closure D)).toReal * Acoef J * Vd d / (2 * d * (2 * Real.pi) ^ d) + ε) * Real.log n) ∧
    (AssDesign D C.x →
      Tendsto (fun n : ℕ => (C.toCovData hx hpos DrE).info n C.η0 J J / Real.log n) atTop
        (𝓝 ((volume (closure D)).toReal / (2 * (2 * Real.pi) ^ d) * (Acoef J * Vd d) / d))) := by
  set s' : Fin 1 → E → ℝ := fun _ => s J with hs'
  set γ' : Fin 1 → ℝ := fun _ => γ J with hγ'
  set A' : Fin 1 → ℝ := fun _ => Acoef J with hA'
  obtain ⟨Ce, hCe⟩ := hS.env
  obtain ⟨Cgr, hCgr⟩ := hS.grad
  have hS' : AssScoreRegjet d 1 C.f0 s' γ' A' :=
    { γ_nonneg := fun _ => hS.γ_nonneg J
      env := ⟨Ce, fun _ ω => hCe J ω⟩
      diff := fun _ => hS.diff J
      grad := ⟨Cgr, fun _ ω => hCgr J ω⟩
      f_diff := hS.f_diff
      logGrad := hS.logGrad
      A_pos := fun _ => hS.A_pos J
      asymp := fun _ => hS.asymp J }
  have hlow : ∀ a : Fin 1, a ≠ 0 → γ' a < (d : ℝ) / 2 := fun a ha => absurd (Subsingleton.elim a 0) ha
  haveI : IsEmpty {i : Fin 1 // i ≠ 0} := ⟨fun i => i.2 (Subsingleton.elim _ _)⟩
  have hgram : ∃ cG > 0, ∀ᶠ K in atTop, ∀ x : {i : Fin 1 // i ≠ 0} → ℝ,
      cG * (x ⬝ᵥ x) ≤ ∫ ω in (closedAnnulus 1 K : Set E), (∑ i, x i * (s' i ω / bPaper s' i K)) ^ 2 :=
    ⟨1, one_pos, Eventually.of_forall fun K x => by simp [dotProduct]⟩
  have hB := boundaryScoreAss_of_paper hd 0 hS' hγJ hlow hgram
  obtain ⟨Cg, hCg⟩ := hS.logGrad
  have hDen := boundaryDensityAss_of_paper hE hS.f_diff hCg
  obtain ⟨Cf, hf⟩ := hDen.densityRatio C.f0_meas
  have hseven' : ∀ a ω, s' a (-ω) = s' a ω := fun _ ω => hseven J ω
  have hpos' : ∀ n u η ω, 0 < (auxData1 C).F n u η ω := fun n _ η ω => hpos n 0 η ω
  have hdrm' : ∀ n η a, Measurable fun ω => auxDrE1 DrE J n 0 η ω (Pi.single a 1) := fun n η a => by
    simp only [auxDrE1_single]; exact hdrm n η J
  have hdri' : ∀ n η a, Integrable fun ω => auxDrE1 DrE J n 0 η ω (Pi.single a 1) * (auxData1 C).f0 ω :=
    fun n η a => by simp only [auxDrE1_single]; exact hdri n η J
  have hDs' : ∀ n a ω, auxDrE1 DrE J n 0 C.η0 ω (Pi.single a 1) = s' a ω := fun n a ω => by
    rw [auxDrE1_single, hDs]
  have hinfo := aux1_info C hx hpos hpos' DrE J
  refine ⟨fun ε hε => ?_, fun hdes => ?_⟩
  · have h := info_JJ_upper hd 0 hB (hS.A_pos J).le (auxData1 C) hx hpos' hdri' (fun n => hDs' n 0) hf hDen.slowVar hE.even
      hD hvol hKn hxD ε hε
    exact h.mono fun n hn => by rw [← hinfo n]; exact hn
  · have h := (designs_ii_boundary_concrete hd 0 hB (hS'.A_pos 0) hseven' (auxData1 C) hDen hE.even hx hpos'
      hdrm' hdri' hDs' hD hfr hvol hKn hxD hdes).1
    exact h.congr fun n => congrArg (· / Real.log n) (hinfo n)

set_option maxHeartbeats 2000000 in
/-- **`thm:designs`(ii), upper bound below the boundary order, without a boundary coordinate**: under `ass:ellip`,
`ass:score`(a) and `ass:regjet` at the truth, for every `b` with `γ_b < d/2` and any design of `n` distinct points in a
bounded `D` with `|D̄| > 0`: `(I_n)_{bb} ≤ C_u n^{1-2γ_b/d}`. -/
theorem designs_upper_any (hd : 0 < d) {s : Fin q → E → ℝ} {γ Acoef : Fin q → ℝ}
    (C : Bridge.P1CovData q N d) {β : ℝ} (hE : AssEllipP d C.f0 β) (hS : AssScoreRegjet d q C.f0 s γ Acoef)
    (hx : ∀ n, Function.Injective (C.x n)) (hpos : ∀ n u η ω, 0 < C.F n u η ω)
    {DrE : ℕ → (Fin q → ℝ) → N → E → ((Fin q → ℝ) →L[ℝ] ℝ)}
    (hdri : ∀ n η a, Integrable fun ω => DrE n 0 η ω (Pi.single a 1) * C.f0 ω)
    (hDs : ∀ n b ω, DrE n 0 C.η0 ω (Pi.single b 1) = s b ω)
    {D : Set E} (hD : Bornology.IsBounded D)
    (hvol : 0 < (volume (closure D)).toReal) (hKn : ∀ n, C.K n = n) (hxD : ∀ n j, C.x n j ∈ D)
    (b : Fin q) (hb : γ b < (d : ℝ) / 2) :
    ∃ Cu : ℝ, ∀ n : ℕ, 1 ≤ n →
      (C.toCovData hx hpos DrE).info n C.η0 b b ≤ Cu * (n : ℝ) ^ (1 - 2 * γ b / d) := by
  set s' : Fin 2 → E → ℝ := ![sB d, s b] with hs'
  set γ' : Fin 2 → ℝ := ![(d : ℝ) / 2, γ b] with hγ'
  set A' : Fin 2 → ℝ := ![1, Acoef b] with hA'
  obtain ⟨Ce, hCe⟩ := hS.env
  obtain ⟨Cgr, hCgr⟩ := hS.grad
  obtain ⟨Cg2, hCg2⟩ := sB_grad (d := d)
  have hd2 : (0 : ℝ) ≤ (d : ℝ) / 2 := by positivity
  have hwP : ∀ g ω, 0 ≤ wP g (ω : E) := fun g ω => by unfold wP; positivity
  have hS' : AssScoreRegjet d 2 C.f0 s' γ' A' :=
    { γ_nonneg := fun a => by
        fin_cases a
        · exact hd2
        · exact hS.γ_nonneg b
      env := ⟨max (2 ^ ((d : ℝ) / 4)) Ce, fun a ω => by
        fin_cases a
        · show |sB d ω| ≤ max (2 ^ ((d : ℝ) / 4)) Ce * wP ((d : ℝ) / 2) ω
          rw [abs_of_pos (sB_pos ω)]
          exact (sB_env ω).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hwP _ _))
        · show |s b ω| ≤ max (2 ^ ((d : ℝ) / 4)) Ce * wP (γ b) ω
          exact (hCe b ω).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (hwP _ _))⟩
      diff := fun a => by
        fin_cases a
        · exact sB_diff
        · exact hS.diff b
      grad := ⟨max Cg2 Cgr, fun a ω => by
        fin_cases a
        · show ‖fderiv ℝ (sB d) ω‖ ≤ max Cg2 Cgr * (wP ((d : ℝ) / 2) ω * wP 1 ω)
          exact (hCg2 ω).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
            (mul_nonneg (hwP _ _) (hwP _ _)))
        · show ‖fderiv ℝ (s b) ω‖ ≤ max Cg2 Cgr * (wP (γ b) ω * wP 1 ω)
          exact (hCgr b ω).trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
            (mul_nonneg (hwP _ _) (hwP _ _)))⟩
      f_diff := hS.f_diff
      logGrad := hS.logGrad
      A_pos := fun a => by
        fin_cases a
        · exact one_pos
        · exact hS.A_pos b
      asymp := fun a => by
        fin_cases a
        · exact sB_asymp hd
        · exact hS.asymp b }
  have hγ1 : γ' 1 = γ b := rfl
  have hlow : ∀ a, a ≠ 0 → γ' a < (d : ℝ) / 2 := fun a ha => by
    fin_cases a
    · exact absurd rfl ha
    · exact hb
  obtain ⟨c, hc, hev⟩ := bPaper_blow_of_asymp hd hS'.γ_nonneg hS'.A_pos (fun a => (hS'.diff a).continuous)
    hS'.asymp
  have hgram := gram_one (s' := s') (hS.diff b).continuous (Cb := max Ce 0) (fun ω => by
      show |s b ω| ≤ max Ce 0
      refine (hCe b ω).trans ?_
      calc Ce * wP (γ b) ω ≤ max Ce 0 * wP (γ b) ω := mul_le_mul_of_nonneg_right (le_max_left _ _) (hwP _ _)
        _ ≤ max Ce 0 * 1 := mul_le_mul_of_nonneg_left (wP_le_one (hS.γ_nonneg b) ω) (le_max_right _ _)
        _ = max Ce 0 := mul_one _)
    hc (p := (d : ℝ) / 2 - γ b) (by linarith) (hev.mono fun K hK => by rw [← hγ1]; exact hK 1)
  have hB := boundaryScoreAss_of_paper hd 0 hS' rfl hlow hgram
  obtain ⟨Cg, hCg⟩ := hS.logGrad
  have hDen := boundaryDensityAss_of_paper hE hS.f_diff hCg
  have hpos' : ∀ n u η ω, 0 < (auxData C).F n u η ω := fun n _ η ω => hpos n 0 η ω
  have hsBm : Measurable (sB d) := sB_diff.continuous.measurable
  have hsBf : Integrable fun ω => sB d ω * C.f0 ω := by
    refine C.f0_int.mono' (hsBm.mul C.f0_meas).aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (sB_pos ω), abs_of_pos (C.f0_pos ω)]
    exact mul_le_of_le_one_left (C.f0_pos ω).le (sB_le_one ω)
  have hdri' : ∀ n η a, Integrable fun ω => auxDrE DrE b (sB d) n 0 η ω (Pi.single a 1) * (auxData C).f0 ω :=
    fun n η a => by
      have e : (fun ω => auxDrE DrE b (sB d) n 0 η ω (Pi.single a 1) * (auxData C).f0 ω) = fun ω =>
          (Pi.single a 1 : Fin 2 → ℝ) 0 * (sB d ω * C.f0 ω) +
            (Pi.single a 1 : Fin 2 → ℝ) 1 * (DrE n 0 η ω (Pi.single b 1) * C.f0 ω) := funext fun ω => by
        rw [auxDrE_apply]; show _ * C.f0 ω = _; ring
      rw [e]
      exact (hsBf.const_mul _).add ((hdri n η b).const_mul _)
  have hDs' : ∀ n a ω, auxDrE DrE b (sB d) n 0 C.η0 ω (Pi.single a 1) = s' a ω := fun n a ω => by
    rw [auxDrE_apply]
    fin_cases a
    · show sB d ω * (Pi.single (0 : Fin 2) (1 : ℝ) : Fin 2 → ℝ) 0 +
        DrE n 0 C.η0 ω (Pi.single b 1) * (Pi.single (0 : Fin 2) (1 : ℝ) : Fin 2 → ℝ) 1 = sB d ω
      rw [Pi.single_eq_same, Pi.single_eq_of_ne (by decide), mul_zero, add_zero, mul_one]
    · show sB d ω * (Pi.single (1 : Fin 2) (1 : ℝ) : Fin 2 → ℝ) 0 +
        DrE n 0 C.η0 ω (Pi.single b 1) * (Pi.single (1 : Fin 2) (1 : ℝ) : Fin 2 → ℝ) 1 = s b ω
      rw [Pi.single_eq_same, Pi.single_eq_of_ne (by decide), mul_zero, zero_add, mul_one, hDs]
  obtain ⟨Cf, hf⟩ := hDen.densityRatio C.f0_meas
  obtain ⟨Cu, h⟩ := designs_ii_upper_concrete hd 0 hB (auxData C) hx hpos' hdri' hDs' hf hDen.slowVar hE.even
    hD hvol hKn hxD 1 (by decide)
  refine ⟨Cu, fun n hn => ?_⟩
  rw [← aux_info C hx hpos hpos' DrE b (sB d) n]
  exact h n hn

/-! ## The main-text theorem -/

set_option maxHeartbeats 2000000 in
/-- **Main-text `thm:designs` (i)–(iii), every clause in the paper's generality.**
Global hypotheses: the conditions of Section `setting` (`hE`, `hFeven`: `ass:ellip`; `hS`, `hsD`: `ass:score`(a) +
`ass:regjet` at the truth; `hFd`, `hU`: `ass:score`(a) on the neighbourhood + uniformity clause, for (iii)), "any
design of `n` points in `D`" (`hD`, `hfr`, `hvol`, `hx`, `hKn`, `hxD`), the encodings `hDrE`, `τ`/`hτ`, and a term
`θ_J` of the boundary order (`hγJ`) for (iii). The clauses:
* (i) `(I_n)_{ττ} = n/2`;
* (ii) every `b` with `γ_b < d/2`, any design: `(I_n)_{bb} ≤ C_u n^{1-2γ_b/d}`;
* (ii) every `j` with `γ_j = d/2`, any design: `(I_n)_{jj} ≤ (κ_j + ε) log n` eventually, every `ε > 0`;
* (ii) under `ass:design`: `log (I_n)_{bb}/log n → 1 - 2γ_b/d` (`γ_b < d/2`), `(I_n)_{jj}/log n → κ_j` (`γ_j = d/2`);
* (ii) with the other terms estimated, provided they are of lower order (`hlow`) and cannot be confused with `θ_J`
  asymptotically (`hgram`), under `ass:design`: `I^eff_n(θ_J)/log n → κ_J`;
* (iii) the minimax bound `1/(κ_J log n)`, on the submodel and on the full model.
`hlow` and `hgram` are premises of the `I^eff` clause only. -/
theorem designs_paper_F4 (hd : 0 < d) (J : Fin q) {s : Fin q → E → ℝ} {γ Acoef : Fin q → ℝ}
    (C : Bridge.P1CovData q N d) {β : ℝ} (hE : AssEllipP d C.f0 β) (hS : AssScoreRegjet d q C.f0 s γ Acoef)
    (hγJ : γ J = (d : ℝ) / 2)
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
    -- (ii), below the boundary order, any design
    (∀ b, γ b < (d : ℝ) / 2 → ∃ Cu : ℝ, ∀ n : ℕ, 1 ≤ n →
      (C.toCovData hx hpos DrE).info n C.η0 b b ≤ Cu * (n : ℝ) ^ (1 - 2 * γ b / d)) ∧
    -- (ii), at the boundary order, any design
    (∀ j, γ j = (d : ℝ) / 2 → ∀ ε > 0, ∀ᶠ n : ℕ in atTop, (C.toCovData hx hpos DrE).info n C.η0 j j ≤
      ((volume (closure D)).toReal * Acoef j * Vd d / (2 * d * (2 * Real.pi) ^ d) + ε) * Real.log n) ∧
    -- (ii), below the boundary order, designs without large gaps
    (AssDesign D C.x → ∀ b, γ b < (d : ℝ) / 2 →
      Tendsto (fun n : ℕ => Real.log ((C.toCovData hx hpos DrE).info n C.η0 b b) / Real.log n) atTop
        (𝓝 (1 - 2 * γ b / d))) ∧
    -- (ii), at the boundary order, designs without large gaps
    (AssDesign D C.x → ∀ j, γ j = (d : ℝ) / 2 →
      Tendsto (fun n : ℕ => (C.toCovData hx hpos DrE).info n C.η0 j j / Real.log n) atTop
        (𝓝 ((volume (closure D)).toReal / (2 * (2 * Real.pi) ^ d) * (Acoef j * Vd d) / d))) ∧
    -- (ii), at the boundary order with the other terms estimated
    ((∀ a, a ≠ J → γ a < (d : ℝ) / 2) →
      (∃ cG > 0, ∀ᶠ K in atTop, ∀ x : {i : Fin q // i ≠ J} → ℝ,
        cG * (x ⬝ᵥ x) ≤ ∫ ω in (closedAnnulus 1 K : Set E), (∑ i, x i * (s i ω / bPaper s i K)) ^ 2) →
      AssDesign D C.x →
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
  have hseven : ∀ b ω, s b (-ω) = s b ω := score_even_of_even C hsD hFeven
  obtain ⟨DrE', hinfo, hDsη, hdrm, hdri⟩ := paper_frozen C hS hx hpos hsD hDrE
  have hDs' : ∀ n b ω, DrE' n 0 C.η0 ω (Pi.single b 1) = s b ω := fun n => hDsη n C.η0
  have hFds : ∀ n ω, Fd n 0 ω / C.f0 ω = s J ω := fun n ω => by
    have h1 := hasDerivAt_curve_of_log C hpos (hsD n J ω)
    have h2 := hFd n 0 (by rw [abs_zero]; exact hδ₀.le) ω
    rw [h2.unique h1, mul_div_cancel_left₀ _ (C.f0_pos ω).ne']
  have hA := hS.A_pos J
  -- (i)
  have hi : ∀ n, (C.toCovData hx hpos DrE).info n C.η0 τ τ = (n : ℝ) / 2 := fun n => by
    have h := designs_i_concrete C hx hpos hdri τ (fun n ω => (hDs' n τ ω).trans (hτ ω)) n
    rw [hinfo n, hKn n] at h
    exact h
  -- (iii)
  have hlim : ∀ η > 0, ∃ R : ℝ, ∀ n (ω : E), R ≤ ‖ω‖ → ‖ω‖ ^ d * (Fd n 0 ω / C.f0 ω) ^ 2 ≤ Acoef J + η :=
    fun η hη => by
      obtain ⟨R, hR⟩ := hS.asymp J η hη
      refine ⟨R, fun n ω hω => ?_⟩
      have h := hR ω hω
      rw [hγJ, show 2 * ((d : ℝ) / 2) = (d : ℕ) by ring, Real.rpow_natCast] at h
      rw [hFds]; linarith [(abs_le.1 h).2]
  obtain ⟨⟨Cf, Mf, hUf⟩, hUslow, hUbdd, hUA⟩ := submodel_of_paper_local C J hpos hE hδ₀ hFd hU hA hlim
  obtain ⟨hFdm, hFdc, hdom⟩ := curveReg_of_paper C J hpos hδ₀ hFd hU
  have hiii := fun θhat (hT : ∀ n, Measurable (θhat n)) θ0 c hc => designs_iii_local hd J hA C hx hpos hD hvol
    hKn hxD hδ₀ hFd hFdm hFdc hdom hUf hU.even hUslow hUbdd hUA (θhat := θhat) hT θ0 (c := c) hc
  refine ⟨hi, fun b hb => ?_, fun j hj ε hε => ?_, fun hdes b hb => ?_, fun hdes j hj => ?_,
    fun hlow hgram hdes => ?_, hiii, fun θhat hT θ0 c hc => ?_⟩
  · obtain ⟨Cu, h⟩ := designs_upper_any hd C hE hS hx hpos hdri hDs' hD hvol hKn hxD b hb
    exact ⟨Cu, fun n hn => by rw [← hinfo n]; exact h n hn⟩
  · have h := (designs_boundary_any hd C hE hS hseven hx hpos hdrm hdri hDs' hD hfr hvol hKn hxD j hj).1 ε hε
    exact h.mono fun n hn => by rw [← hinfo n]; exact hn
  · exact designs_ii_intermediate_paper hd C hE hS hx hpos hFeven hsD hDrE hD hfr hvol hKn hxD hdes b hb
  · have h := (designs_boundary_any hd C hE hS hseven hx hpos hdrm hdri hDs' hD hfr hvol hKn hxD j hj).2 hdes
    exact h.congr fun n => congrArg (fun M => M j j / Real.log n) (hinfo n)
  · have hB := boundaryScoreAss_of_paper hd J hS hγJ hlow hgram
    obtain ⟨Cg, hCg⟩ := hS.logGrad
    have hDen := boundaryDensityAss_of_paper hE hS.f_diff hCg
    have h := (designs_ii_boundary_concrete hd J hB hA hseven C hDen hE.even hx hpos hdrm hdri hDs' hD hfr hvol
      hKn hxD hdes).2
    exact h.congr fun n => congrArg (fun M => GaussianLean.Skeleton.P2effInfo M J / Real.log n) (hinfo n)
  filter_upwards [hiii θhat hT θ0 c hc] with M hM
  filter_upwards [hM] with n hn
  obtain ⟨x, hxI, hlt⟩ := hn
  refine ⟨x • Pi.single J 1, by rw [norm_smul_single]; exact abs_le.2 hxI, ?_⟩
  have hJ : (x • (Pi.single J 1 : Fin q → ℝ)) J = x := by simp
  simp_rw [hJ, ← sub_sub]
  exact hlt

local notation "E4" => EuclideanSpace ℝ (Fin 4)

set_option maxHeartbeats 1000000 in
/-- **`designs_paper_F4` on the Matérn witness** (`d = 4`, cube design, `θ_0 = α²` at the boundary order, `τ = 1`):
(i) `(I_n)_{11} = n/2`; (ii) on this design (no `ass:design` used) `(I_n)_{00} ≤ (β²/(64π²) + ε) log n` eventually;
`log (I_n)_{11}/log n → 1`; `(I_n)_{00}/log n → β²/(64π²)`; `I^eff/log n → β²/(64π²)`; (iii) for the full model,
every `c < 64π²/β²`. -/
theorem designs_matern_F4 {α β : ℝ} (hα : 0 < α) (hβ : 2 < β) :
    let C := maternP1 hα hβ id (cubePt 4)
    let I := C.toCovData (fun n => cubePt_injective (by norm_num) n) (fun _ u _ ω => maternFam_pos hα β u ω)
      (maternDrE α β)
    (∀ n, I.info n C.η0 1 1 = (n : ℝ) / 2) ∧
    (∀ ε > 0, ∀ᶠ n : ℕ in atTop, I.info n C.η0 0 0 ≤ (β ^ 2 / (64 * Real.pi ^ 2) + ε) * Real.log n) ∧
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
  have hlow : ∀ a : Fin 2, a ≠ 0 → (![2, 0] : Fin 2 → ℝ) a < ((4 : ℕ) : ℝ) / 2 := fun a => by
    fin_cases a <;> intro hne <;> first | exact absurd rfl hne | norm_num
  have hD := designs_paper_F4 (d := 4) (by norm_num) 0 C (maternAssEllip hα hβ) (maternAssScoreRegjet hα hβ0)
    (by norm_num) hx hpos hFeven hsD hDrE unitCube_bounded (unitCube_convex.addHaar_frontier volume)
    (by rw [unitCube_volume]; norm_num) (fun n => rfl) (fun n j => cubePt_mem j) 1 (maternScore_one α β)
    one_pos hFd (maternAssUnifCurve hα hβ)
  obtain ⟨hi, -, hbup, hint, hbd, heff, -, hfull⟩ := hD
  have hdes := assDesign_cube (d := 4) (by norm_num)
  have hA0 : (![β ^ 2, 1] : Fin 2 → ℝ) 0 = β ^ 2 := rfl
  have hκ : (volume (closure (unitCube 4))).toReal / (2 * (2 * Real.pi) ^ 4) * ((![β ^ 2, 1] : Fin 2 → ℝ) 0 *
      Vd 4) / ((4 : ℕ) : ℝ) = β ^ 2 / (64 * Real.pi ^ 2) := by
    rw [hA0, unitCube_volume, Vd_four]; push_cast; field_simp; ring
  have hκu : (volume (closure (unitCube 4))).toReal * (![β ^ 2, 1] : Fin 2 → ℝ) 0 * Vd 4 /
      (2 * ((4 : ℕ) : ℝ) * (2 * Real.pi) ^ 4) = β ^ 2 / (64 * Real.pi ^ 2) := by
    rw [hA0, unitCube_volume, Vd_four]; push_cast; field_simp; ring
  have hκ' : 1 / ((volume (closure (unitCube 4))).toReal * (![β ^ 2, 1] : Fin 2 → ℝ) 0 * Vd 4 /
      (2 * ((4 : ℕ) : ℝ) * (2 * Real.pi) ^ 4)) = 64 * Real.pi ^ 2 / β ^ 2 := by
    rw [hκu]; field_simp
  have hγ0 : (![2, 0] : Fin 2 → ℝ) 0 = ((4 : ℕ) : ℝ) / 2 := by norm_num
  have hup := hbup 0 hγ0
  rw [hκu] at hup
  have hb1 := hbd hdes 0 hγ0
  rw [hκ] at hb1
  have hb2 := heff hlow hgram hdes
  rw [hκ] at hb2
  have h1 := hint hdes 1 (by norm_num)
  have hg1 : (1 : ℝ) - 2 * (![2, 0] : Fin 2 → ℝ) 1 / ((4 : ℕ) : ℝ) = 1 := by norm_num
  rw [hg1] at h1
  exact ⟨hi, hup, h1, hb1, hb2, fun θhat hT θ0 c hc => hfull θhat hT θ0 c (by rw [hκ']; exact hc)⟩

end MLEJets.Part1Lower
