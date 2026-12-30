import MLEJets.Bridge.IntermediateNl_53k
import MLEJets.Bridge.GdCorRatesPaper_56b

/-!
# `gd-cor:intermediate`, the whole corollary under the supplement's hypotheses

Paper: `supp/part1.tex` l.111-114. **`gd_cor_intermediate_paper_56b`**: `f = f_θ` with
`c(1+|ω|)^{-2β} ≤ f ≤ C(1+|ω|)^{-2β}`, `2β > d` (first part of `gd-ass:boundary`), `ass:tr-density`(ii) (`hδ`, `hslow`) and
(iii) (`hnear`: `f_{θ'}` measurable, even, differentiable in `θ'` near `θ`, dominated); the score symbol
`s_j = ∂_{θ_j} log f_θ` differentiable in `ω` with `|s_j| ≤ C(1+|ω|)^{-γ_j}`, `|∇s_j| ≤ C(1+|ω|)^{-γ_j-1}` and
`b_j(K) = (∫_{|ω|≤K}s_j²)^{1/2} ≥ cK^{d/2-γ_j}` for large `K`, `γ_j ∈ [0, d/2)`; `D` bounded with nonempty interior and
`|∂D| = 0`; `T_n` any `n` distinct points of `D` satisfying `ass:design`. Conclusion:
`log(I_{T_n})_{jj}/log n → 1-2γ_j/d`, `(I_T)_{jj} = ½tr(Σ⁻¹∂_jΣΣ⁻¹∂_jΣ)` (`designInfo`, the Fisher information of `θ_j` by
`curve_56b`). The integrability clause `∫s_v²f < ∞` of (iii) is not needed (`s_j` is bounded).

No `sorry`, no `axiom`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace MLEJets.Part1Lower

open Filter Topology MeasureTheory Matrix Set Metric GaussianLean GaussianLean.R1 GaussianLean.Taper

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

set_option maxHeartbeats 4000000 in
/-- `designs_ii_intermediate_nl_53k` with `gd-ass:boundary` for `f₀` (two-sided bound and `ass:tr-density`(ii)) in place of
`ass:ellip` and `|∇ log f| ≤ C/(1+|ω|)`, and `b_b(K) ≥ cK^{d/2-γ_b}` itself. -/
theorem intermediate_core_56b (hd : 0 < d) {s : Fin q → E → ℝ} {γ : Fin q → ℝ}
    (C : Bridge.P1CovData q N d) {β : ℝ} (hDen : BoundaryDensityAss d C.f0 β) (hevenf : ∀ ω, C.f0 (-ω) = C.f0 ω)
    (b : Fin q) (hγb0 : 0 ≤ γ b) (hb : γ b < (d : ℝ) / 2)
    {Ce : ℝ} (henv : ∀ ω, |s b ω| ≤ Ce * wP (γ b) ω) (hdiff : Differentiable ℝ (s b))
    {Cgr : ℝ} (hgrad : ∀ ω, ‖fderiv ℝ (s b) ω‖ ≤ Cgr * wP (γ b + 1) ω)
    (hblow : ∃ c > 0, ∀ᶠ K : ℝ in atTop, c * K ^ ((d : ℝ) / 2 - γ b) ≤
      Real.sqrt (∫ ω in closedBall (0 : E) K, s b ω ^ 2))
    (hseven : ∀ ω, s b (-ω) = s b ω)
    (hx : ∀ n, Function.Injective (C.x n)) (hpos : ∀ n u η ω, 0 < C.F n u η ω)
    {DrE : ℕ → (Fin q → ℝ) → N → E → ((Fin q → ℝ) →L[ℝ] ℝ)}
    (hdrm : ∀ n η, Measurable fun ω => DrE n 0 η ω (Pi.single b 1))
    (hdri : ∀ n η, Integrable fun ω => DrE n 0 η ω (Pi.single b 1) * C.f0 ω)
    (hDs : ∀ n ω, DrE n 0 C.η0 ω (Pi.single b 1) = s b ω)
    {D : Set E} (hD : Bornology.IsBounded D) (hfr : volume (frontier D) = 0)
    (hvol : 0 < (volume (closure D)).toReal) (hKn : ∀ n, C.K n = n) (hxD : ∀ n j, C.x n j ∈ D)
    (hdes : AssDesign D C.x) :
    Tendsto (fun n : ℕ => Real.log ((C.toCovData hx hpos DrE).info n C.η0 b b) / Real.log n) atTop
      (𝓝 (1 - 2 * γ b / d)) := by
  set s' : Fin 2 → E → ℝ := ![sB d, s b] with hs'
  set γ' : Fin 2 → ℝ := ![(d : ℝ) / 2, γ b] with hγ'
  obtain ⟨Cg2, hCg2⟩ := sB_grad (d := d)
  have hd2 : (0 : ℝ) ≤ (d : ℝ) / 2 := by positivity
  have hwP : ∀ g ω, 0 ≤ wP g (ω : E) := fun g ω => by unfold wP; positivity
  have hs1 : s' 1 = s b := rfl
  have hs0 : s' 0 = sB d := rfl
  obtain ⟨c, hc, hev⟩ := hblow
  have hCb : ∀ ω, |s' 1 ω| ≤ max Ce 0 := fun ω => by
    show |s b ω| ≤ max Ce 0
    refine (henv ω).trans ?_
    calc Ce * wP (γ b) ω ≤ max Ce 0 * wP (γ b) ω := mul_le_mul_of_nonneg_right (le_max_left _ _) (hwP _ _)
      _ ≤ max Ce 0 * 1 := mul_le_mul_of_nonneg_left (wP_le_one hγb0 ω) (le_max_right _ _)
      _ = max Ce 0 := mul_one _
  have hgram := gram_one (s' := s') hdiff.continuous hCb hc (p := (d : ℝ) / 2 - γ b) (by linarith) hev
  have hB : BoundaryScoreAss d 2 0 s' γ' 1 :=
    { diff := fun a => by
        fin_cases a
        · exact sB_diff
        · exact hdiff
      bdd := ⟨max 1 (max Ce 0), fun a ω => by
        fin_cases a
        · show |sB d ω| ≤ _
          rw [abs_of_pos (sB_pos ω)]
          exact (sB_le_one ω).trans (le_max_left _ _)
        · exact (hCb ω).trans (le_max_right _ _)⟩
      γJ := rfl
      γa := fun a ha => by
        fin_cases a
        · exact absurd rfl ha
        · exact ⟨hγb0, hb⟩
      grad := ⟨max Cg2 Cgr, fun a ω => by
        fin_cases a
        · show ‖fderiv ℝ (sB d) ω‖ ≤ max Cg2 Cgr * wP ((d : ℝ) / 2 + 1) ω
          rw [← wP_mul_wP_one]
          exact (hCg2 ω).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
            (mul_nonneg (hwP _ _) (hwP _ _)))
        · show ‖fderiv ℝ (s b) ω‖ ≤ max Cg2 Cgr * wP (γ b + 1) ω
          exact (hgrad ω).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (hwP _ _))⟩
      limJ := fun η hη => by
        obtain ⟨R, hR⟩ := sB_asymp hd η hη
        refine ⟨R, fun ω hω => ?_⟩
        have h := hR ω hω
        rwa [show 2 * ((d : ℝ) / 2) = (d : ℕ) by ring, Real.rpow_natCast] at h
      env := ⟨Ce, fun a ha ω => by
        fin_cases a
        · exact absurd rfl ha
        · exact henv ω⟩
      blow := ⟨c, hc, hev.mono fun K hK a ha => by
        fin_cases a
        · exact absurd rfl ha
        · exact hK⟩
      gram := hgram }
  have hseven' : ∀ a ω, s' a (-ω) = s' a ω := fun a ω => by
    fin_cases a
    · exact sB_even ω
    · exact hseven ω
  have hpos' : ∀ n u η ω, 0 < (auxData C).F n u η ω := fun n _ η ω => hpos n 0 η ω
  have hsBm : Measurable (sB d) := sB_diff.continuous.measurable
  have hdrm' : ∀ n η a, Measurable fun ω => auxDrE DrE b (sB d) n 0 η ω (Pi.single a 1) := fun n η a => by
    simp only [auxDrE_apply]
    exact (hsBm.mul_const _).add ((hdrm n η).mul_const _)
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
      exact (hsBf.const_mul _).add ((hdri n η).const_mul _)
  have hDs' : ∀ n a ω, auxDrE DrE b (sB d) n 0 C.η0 ω (Pi.single a 1) = s' a ω := fun n a ω => by
    rw [auxDrE_apply]
    fin_cases a
    · show sB d ω * (Pi.single (0 : Fin 2) (1 : ℝ) : Fin 2 → ℝ) 0 +
        DrE n 0 C.η0 ω (Pi.single b 1) * (Pi.single (0 : Fin 2) (1 : ℝ) : Fin 2 → ℝ) 1 = sB d ω
      rw [Pi.single_eq_same, Pi.single_eq_of_ne (by decide), mul_zero, add_zero, mul_one]
    · show sB d ω * (Pi.single (1 : Fin 2) (1 : ℝ) : Fin 2 → ℝ) 0 +
        DrE n 0 C.η0 ω (Pi.single b 1) * (Pi.single (1 : Fin 2) (1 : ℝ) : Fin 2 → ℝ) 1 = s b ω
      rw [Pi.single_eq_same, Pi.single_eq_of_ne (by decide), mul_zero, zero_add, mul_one, hDs]
  have h := designs_ii_intermediate_concrete hd 0 hB one_pos hseven' (auxData C) hDen hevenf hx hpos'
    hdrm' hdri' hDs' hD hfr hvol hKn hxD hdes 1 (by decide)
  refine h.congr fun n => ?_
  exact congrArg (fun t => Real.log t / Real.log n) (aux_info C hx hpos hpos' DrE b (sB d) n)

end MLEJets.Part1Lower

namespace MLEJets.Bridge

open Filter Topology MeasureTheory Set Metric GaussianLean MLEJets.Partials19c MLEJets.Part1Lower

variable {p d : ℕ} {f : EuclideanSpace ℝ (Fin p) → Freq d → ℝ}

/-- **`gd-cor:intermediate`**; hypotheses in the module docstring. -/
theorem gd_cor_intermediate_paper_56b (hd : 0 < d) {D : Set (Freq d)} (hDb : Bornology.IsBounded D)
    (hDi : (interior D).Nonempty) (hDf : volume (frontier D) = 0) {θ : EuclideanSpace ℝ (Fin p)}
    -- first part of `gd-ass:boundary`
    {β c C : ℝ} (hβ : (d : ℝ) < 2 * β) (hc : 0 < c)
    (hbd : ∀ ω, c * (1 + ‖ω‖) ^ (-(2 * β)) ≤ f θ ω ∧ f θ ω ≤ C * (1 + ‖ω‖) ^ (-(2 * β)))
    -- `ass:tr-density`(ii), (iii)
    {δ : ℝ → ℝ → ℝ} (hδ : ∀ R > 0, Tendsto (δ R) atTop (𝓝 1))
    (hslow : ∀ R > 0, ∀ ρ, ∀ ω ζ : Freq d, ρ ≤ ‖ω‖ → ‖ζ‖ ≤ R → f θ ω / f θ (ω + ζ) ≤ δ R ρ)
    (hnear : ∃ F : Freq d → ℝ, Integrable F ∧ ∀ᶠ θ' in 𝓝 θ, Measurable (f θ') ∧ (∀ ω, f θ' (-ω) = f θ' ω) ∧
      ∀ ω, DifferentiableAt ℝ (fun t => f t ω) θ' ∧ ‖fderiv ℝ (fun t => f t ω) θ'‖ ≤ F ω)
    -- the coordinate `θ_j`
    (j : Fin p) {γ Cs c' : ℝ} (hγ0 : 0 ≤ γ) (hγ : γ < (d : ℝ) / 2)
    (hsd : Differentiable ℝ (scoreDir_56b f (EuclideanSpace.single j 1) θ))
    (hs : ∀ ω, |scoreDir_56b f (EuclideanSpace.single j 1) θ ω| ≤ Cs * (1 + ‖ω‖) ^ (-γ))
    (hsg : ∀ ω, ‖fderiv ℝ (scoreDir_56b f (EuclideanSpace.single j 1) θ) ω‖ ≤ Cs * (1 + ‖ω‖) ^ (-γ - 1))
    (hc' : 0 < c') (hb : ∀ᶠ K : ℝ in atTop, c' * K ^ ((d : ℝ) / 2 - γ) ≤
      √(∫ ω in closedBall (0 : Freq d) K, scoreDir_56b f (EuclideanSpace.single j 1) θ ω ^ 2))
    -- `ass:design`
    {x : ∀ n : ℕ, Fin n → Freq d} (hx : ∀ n, Function.Injective (x n)) (hxD : ∀ n i, x n i ∈ D)
    (hdes : AssDesign D x) :
    Tendsto (fun n : ℕ => Real.log (designInfo (x n) (f θ) (scoreDir_56b f (EuclideanSpace.single j 1) θ)) /
      Real.log n) atTop (𝓝 (1 - 2 * γ / d)) := by
  have : Nontrivial (Freq d) := by
    have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    infer_instance
  obtain ⟨hcl, hvol⟩ := vol_closure_56b hDb hDi hDf
  set s := scoreDir_56b f (EuclideanSpace.single j 1) θ with hsdef
  obtain ⟨F, -, hev⟩ := hnear
  have hm : Measurable (f θ) := hev.self_of_nhds.1
  have heven : ∀ ω, f θ (-ω) = f θ ω := hev.self_of_nhds.2.1
  have hpos : ∀ ω, 0 < f θ ω := fun ω =>
    lt_of_lt_of_le (mul_pos hc (Real.rpow_pos_of_pos (by positivity) _)) (hbd ω).1
  have hint : Integrable (f θ) := by
    have h1 : Integrable fun ω : Freq d => C * (1 + ‖ω‖) ^ (-(2 * β)) :=
      (integrable_one_add_norm (by rw [finrank_euclideanSpace_fin]; exact hβ)).const_mul C
    exact h1.mono' hm.aestronglyMeasurable (Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_pos (hpos ω)]; exact (hbd ω).2)
  have hseven : ∀ ω, s (-ω) = s ω := fun ω => by
    have h1 : (fun θ' => Real.log (f θ' (-ω))) =ᶠ[𝓝 θ] fun θ' => Real.log (f θ' ω) :=
      hev.mono fun θ' h => by simp only [h.2.1 ω]
    simp only [hsdef, scoreDir_56b, h1.fderiv_eq]
  have hDen : BoundaryDensityAss d (f θ) β :=
    { two_beta := hβ
      bounds := ⟨c, C, hc, hbd⟩
      slow := fun R hR ε hε => by
        obtain ⟨ρ, hρ⟩ := ((hδ R hR).eventually (gt_mem_nhds (show (1 : ℝ) < 1 + ε by linarith))).exists
        exact ⟨ρ, fun ω ζ hω hζ => (hslow R hR ρ ω ζ hω hζ).trans hρ.le⟩ }
  let Cd : Bridge.P1CovData 1 ℝ d :=
    { K := fun n => n
      x := x
      η0 := 0
      F := fun _ _ _ => f θ
      f0 := f θ
      F_zero := fun _ => rfl
      f0_pos := hpos
      f0_meas := hm
      F_int := fun _ _ _ => hint
      F_meas := fun _ _ _ => hm }
  let DrE : ℕ → (Fin 1 → ℝ) → ℝ → Freq d → ((Fin 1 → ℝ) →L[ℝ] ℝ) := fun _ _ _ ω =>
    s ω • ContinuousLinearMap.proj 0
  have hDr : ∀ ω, (s ω • (ContinuousLinearMap.proj 0 : (Fin 1 → ℝ) →L[ℝ] ℝ)) (Pi.single 0 1) = s ω := fun ω => by
    show s ω * (Pi.single (0 : Fin 1) (1 : ℝ) : Fin 1 → ℝ) 0 = s ω
    rw [Pi.single_eq_same, mul_one]
  have hsm : Measurable s := hsd.continuous.measurable
  have hsf : Integrable fun ω => s ω * f θ ω := by
    refine (hint.const_mul |Cs|).mono' (hsm.mul hm).aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hpos ω)]
    refine mul_le_mul_of_nonneg_right ((hs ω).trans ?_) (hpos ω).le
    have h1 : (1 + ‖ω‖) ^ (-γ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg ω]) (by linarith)
    have h0 : 0 ≤ (1 + ‖ω‖) ^ (-γ) := by positivity
    calc Cs * (1 + ‖ω‖) ^ (-γ) ≤ |Cs| * (1 + ‖ω‖) ^ (-γ) := mul_le_mul_of_nonneg_right (le_abs_self _) h0
      _ ≤ |Cs| * 1 := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
      _ = |Cs| := mul_one _
  have h := intermediate_core_56b hd (s := fun _ : Fin 1 => s) (γ := fun _ => γ) Cd (β := β) hDen heven 0 hγ0 hγ
    (Ce := Cs) (fun ω => hs ω) hsd (Cgr := Cs) (fun ω => by
      have := hsg ω
      show _ ≤ Cs * GaussianLean.R1.wP (γ + 1) ω
      unfold GaussianLean.R1.wP
      rwa [neg_add, ← sub_eq_add_neg]) ⟨c', hc', hb⟩ hseven hx (fun _ _ _ ω => hpos ω) (DrE := DrE)
    (fun n η => by simp only [DrE, hDr]; exact hsm) (fun n η => by simp only [DrE, hDr]; exact hsf)
    (fun n ω => hDr ω) hDb hDf hvol (fun n => rfl) hxD hdes
  refine h.congr fun n => ?_
  congr 2
  have hdS : Cd.dSigE DrE n Cd.η0 0 = specCov volume (x n) (fun ω => s ω * f θ ω) := by
    unfold Bridge.P1CovData.dSigE
    simp only [DrE, hDr]
    rfl
  show ((Cd.Sig n 0 Cd.η0)⁻¹ * Cd.dSigE DrE n Cd.η0 0 * (Cd.Sig n 0 Cd.η0)⁻¹ * Cd.dSigE DrE n Cd.η0 0).trace / 2 = _
  rw [hdS]
  show _ = (1 / 2 : ℝ) * _
  rw [div_eq_inv_mul, one_div]
  rfl

end MLEJets.Bridge
#print axioms MLEJets.Bridge.gd_cor_intermediate_paper_56b
