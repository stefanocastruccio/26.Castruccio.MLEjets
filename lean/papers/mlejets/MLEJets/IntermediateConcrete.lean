import MLEJets.IntermediateLower
import MLEJets.LowerConcrete
import MLEJets.DesignsConcrete
import MLEJets.Skeleton.Part1

/-!
# Main-text `thm:designs`(ii), intermediate orders: `log (I_n)_{bb} / log n → 1 - 2γ_b/d` on the concrete model

`gd-cor:intermediate` on the concrete Part 1 model, under `gd-ass:boundary`, `ass:design`, `D` bounded with
`|∂D| = 0`, `|D̄| > 0`:

* `intermediate_lower_P1'`: `intermediate_lower_of_boundary'` with the sub-design trace link (`SubHSLowerHyp`);
* `intermediate_lower_P1_concrete`: the lower half with Construction 2 discharged (wiring of
  `gd_thm_lower_P1_concrete`, conclusion of `intermediate_lower_of_boundary'`);
* **`designs_ii_intermediate_concrete`**: `log (I_n)_{bb}/log n → 1 - 2γ_b/d` for every `b ≠ J` (upper half
  `designs_ii_upper_concrete`, squeeze `Skeleton.LK.gd_cor_intermediate`).
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.Part1Lower

open Filter Topology MeasureTheory Matrix GaussianLean GaussianLean.R1 GaussianLean.Taper
open scoped InnerProductSpace

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- `intermediate_lower_of_boundary'` for the concrete information with the sub-design trace link. -/
theorem intermediate_lower_P1' (hd : 0 < d) (J : Fin q) {s : Fin q → EuclideanSpace ℝ (Fin d) → ℝ}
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
        K ρ ε')
    (b : Fin q) (hb : b ≠ J) :
    ∀ ε > 0, ∃ c > 0, ∀ᶠ n : ℕ in atTop,
      c * (n : ℝ) ^ ((1 - 2 * γ b / d) - ε) ≤ (C.toCovData hx hpos DrE).info n C.η0 b b := by
  refine intermediate_lower_of_boundary' (C₀ := C₀) hd J hB hA hC hCd
    (fun n => (C.toCovData hx hpos DrE).info n C.η0)
    (fun n v => Bridge.P1CovData.quad_info_nonneg hx hpos hdri n v) hXinf ha ha1 hX hX0 hτ ?_ b hb
  intro m j η hη hη1 R hR
  obtain ⟨r, h, K, ρ, ε', oh, k, e, he, Wh', hr, hh, hKh, hoh, hdes, hρ1, hρ, hρlog, hε', hT⟩ :=
    hin m j η hη hη1 R hR
  exact ⟨r, h, K, ρ, ε', oh, hr, hh, hKh, hoh, hdes, hρ1, hρ, hρlog, hε',
    traceLinkHyp_of_sub C hx hpos hdrm hdri he Wh' J s γ _ _ _ _ _ _ _ _ _ _ _ _ hT⟩

set_option maxHeartbeats 1000000 in
/-- **Lower half of `gd-cor:intermediate` on the concrete information** (hypotheses of `gd_thm_lower_P1_concrete`):
for every coordinate `b ≠ J` of order `γ_b < d/2` and `ε > 0` there is `c > 0` with
`c n^{1-2γ_b/d-ε} ≤ (I_n)_{bb}` eventually. Construction 2 is the one of `gd-thm:lower` (`constr2HypC_concrete`). -/
theorem intermediate_lower_P1_concrete (hd : 0 < d) (J : Fin q) {s : Fin q → E → ℝ} {γ : Fin q → ℝ} {A : ℝ}
    (hB : BoundaryScoreAss d q J s γ A) (hA : 0 < A) (hseven : ∀ b ω, s b (-ω) = s b ω)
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
    (hXχ : ∀ j, X j ≤ (∫ x, χ j x ^ 2) / (2 * (2 * Real.pi) ^ d))
    (b : Fin q) (hb : b ≠ J) :
    ∀ ε > 0, ∃ c > 0, ∀ᶠ n : ℕ in atTop,
      c * (n : ℝ) ^ ((1 - 2 * γ b / d) - ε) ≤ (C.toCovData hx hpos DrE).info n C.η0 b b := by
  have hd1 : 1 ≤ d := hd
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  obtain ⟨C₀, Cs, hC₀, henv⟩ := hB.envSys_pow
  have hC₀p : 0 < C₀ := envSys_pow_const_pos hd hB hA hC₀ henv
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
  refine intermediate_lower_P1' (Cc := fun _ j => Cc j) (Cd := fun _ j => Cb j) (C₀ := fun _ _ => C₀)
    (τ := fun _ j R => tauR (angFT (cplx (χ j))) (2 * β + (d : ℝ) / 2) R) hd J hB hA (fun _ j => hCc j)
    (fun _ j => hCb j) C hx hpos hdrm hdri hXinf ha0 ha1 hX hX0 (fun _ j => tauR_taper_tendsto (hχ j) _) ?_ b hb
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
/-- **`thm:designs`(ii), intermediate orders** (`gd-cor:intermediate`) on the concrete model: under
`gd-ass:boundary` (`A > 0`), `f₀` even, the score symbols even, `D` bounded with `|∂D| = 0`, `|D̄| > 0`, `n`
distinct design points in `D` with `ass:design`, for every coordinate `b ≠ J` (order `0 ≤ γ_b < d/2`),
`log (I_n)_{bb} / log n → 1 - 2γ_b/d`: designs without large gaps reach the bound `n^{1-2γ_b/d}` up to `n^{o(1)}`. -/
theorem designs_ii_intermediate_concrete (hd : 0 < d) (J : Fin q) {s : Fin q → E → ℝ} {γ : Fin q → ℝ} {A : ℝ}
    (hB : BoundaryScoreAss d q J s γ A) (hA : 0 < A) (hseven : ∀ b ω, s b (-ω) = s b ω)
    (C : Bridge.P1CovData q N d) {β : ℝ} (hDen : BoundaryDensityAss d C.f0 β)
    (heven : ∀ ω, C.f0 (-ω) = C.f0 ω)
    (hx : ∀ n, Function.Injective (C.x n)) (hpos : ∀ n u η ω, 0 < C.F n u η ω)
    {DrE : ℕ → (Fin q → ℝ) → N → E → ((Fin q → ℝ) →L[ℝ] ℝ)}
    (hdrm : ∀ n η a, Measurable fun ω => DrE n 0 η ω (Pi.single a 1))
    (hdri : ∀ n η a, Integrable fun ω => DrE n 0 η ω (Pi.single a 1) * C.f0 ω)
    (hDs : ∀ n b ω, DrE n 0 C.η0 ω (Pi.single b 1) = s b ω)
    {D : Set E} (hD : Bornology.IsBounded D) (hfr : volume (frontier D) = 0)
    (hvol : 0 < (volume (closure D)).toReal) (hKn : ∀ n, C.K n = n) (hxD : ∀ n j, C.x n j ∈ D)
    (hdes : AssDesign D C.x) (b : Fin q) (hb : b ≠ J) :
    Tendsto (fun n : ℕ => Real.log ((C.toCovData hx hpos DrE).info n C.η0 b b) / Real.log n) atTop
      (𝓝 (1 - 2 * γ b / d)) := by
  obtain ⟨Cf, hf⟩ := hDen.densityRatio C.f0_meas
  set V := (volume (closure D)).toReal with hV
  set c : ℝ := 2 * (2 * Real.pi) ^ d with hc
  have hc0 : 0 < c := by positivity
  set Xinf := V / c with hXinf
  have hXinf0 : 0 < Xinf := by positivity
  have hεj : ∀ j : ℕ, 0 < V / ((j : ℝ) + 2) := fun j => by positivity
  choose χ hχ hts hbd hint using fun j : ℕ => TaperChristoffel.exists_taper_interior hD hfr (hεj j)
  have hlow0 : ∀ j : ℕ, 0 < V - V / ((j : ℝ) + 2) := fun j => by
    have : V / ((j : ℝ) + 2) < V := div_lt_self hvol (by linarith [(by positivity : (0 : ℝ) ≤ j)])
    linarith
  have hne : ∀ j, ∃ x, χ j x ≠ 0 := fun j => by
    by_contra hcon
    push Not at hcon
    have := hint j
    simp [hcon] at this
    linarith [hlow0 j]
  have h1 : ∀ j x, |χ j x| ≤ 1 := fun j x => abs_le.2 ⟨by linarith [(hbd j x).1], (hbd j x).2⟩
  set X : ℕ → ℝ := fun j => min Xinf ((∫ x, χ j x ^ 2) / c) with hXdef
  have hX0 : ∀ j, 0 ≤ X j := fun j =>
    le_min hXinf0.le (div_nonneg (integral_nonneg fun x => sq_nonneg _) hc0.le)
  have hXχ : ∀ j, X j ≤ (∫ x, χ j x ^ 2) / (2 * (2 * Real.pi) ^ d) := fun j => min_le_right _ _
  have hX : Tendsto X atTop (𝓝 Xinf) := by
    have hg : Tendsto (fun j : ℕ => (V - V / ((j : ℝ) + 2)) / c) atTop (𝓝 Xinf) := by
      have h2 : Tendsto (fun j : ℕ => V / ((j : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
      simpa [Xinf] using ((tendsto_const_nhds (x := V)).sub h2).div_const c
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hg tendsto_const_nhds (fun j => ?_) (fun j => min_le_left _ _)
    refine le_min ?_ (div_le_div_of_nonneg_right (hint j) hc0.le)
    exact div_le_div_of_nonneg_right (by linarith [hεj j]) hc0.le
  have hKn' : ∀ᶠ n in atTop, 0 < C.K n := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [hKn n]; omega
  have hlow := intermediate_lower_P1_concrete hd J hB hA hseven C hDen heven hx hpos hdrm hdri hDs hdes hKn'
    hXinf0 hX hX0 χ hχ hne h1 hts hXχ b hb
  obtain ⟨Cu, hCu⟩ := designs_ii_upper_concrete hd J hB C hx hpos hdri hDs hf hDen.slowVar heven hD hvol hKn
    hxD b hb
  refine GaussianLean.Skeleton.LK.gd_cor_intermediate (C := max Cu 1) (lt_of_lt_of_le one_pos (le_max_right _ _))
    ?_ hlow
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact (hCu n hn).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))

end MLEJets.Part1Lower
