import MLEJets.Bridge.PropDensityPaper_56f

/-!
# `prop:density` (designs with a density), complete statement

Paper: `supp/part2.tex`, Proposition `prop:density`, with `ass:nlequi` (`AssNlequi_56f`), `ass:nlnondeg` at the truth (`NlNondegAt_53x`),
`|∇log f| ≤ C(1+|ω|)⁻¹` (`LogGrad_56f`), `Ĩ^ρ_n` (`whittleRho_56f`), `Ĩ^{(ϱ)}_n` (`whittleLevel_56f`), `Ī̃_n` (`noisyBar_56f`).

* **`prop_density_paper_56f`**: (a), (b), (c) (both sentences), (d) (both examples), in one theorem.
* `exists_degree_56f`: an admissible degree `m` exists for every `s > d`.
* `prop_density_jitter_56f`, `prop_density_random_56f`: (c) on the two examples of (d), without mention of `m`.
* `prop_density_witness_56f`: the hypotheses are satisfiable (Matérn family with noise, `d ≤ 3`; jittered grids on `(0,1)^d`).
* `prop_density_bundle_56f`.

No `sorry`, no new axiom.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedVariables false

open MeasureTheory Filter Topology Matrix Set Metric GaussianLean ProbabilityTheory

namespace MLEJets.DensityR56f

open MLEJets.Bridge MLEJets.Part1Lower GaussianLean.Skeleton MLEJets.DensCounterR56f MLEJets.StratInfoR53i AsymptoticStats.RandomDesign

variable {q r d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **`prop:density`** (`supp/part2.tex`). `P` the paper's family (smoothness known, `f = f_{ϑ₀}`), `σ_ε² > 0`, `ass:nlnondeg` at the truth with orders
`γ_a ≤ d/2`, `|∇log f| ≤ C(1+|ω|)⁻¹`; `D` bounded, `|D| > 0`, `|∂D| = 0`. The design has `K_n → ∞` locations `x n` in `D`, repeats allowed (the paper's `n` is `K_n`);
`N_n = K_n^{1/s}`, `s = 2β`. -/
theorem prop_density_paper_56f (P : P1ScoreLocal' q (P2Vec r) d) {σ0sq : ℝ} (hσ : 0 < σ0sq) (hd : 1 ≤ d) (hγd : ∀ a, 2 * P.γ a ≤ d)
    (hnd : P.NlNondegAt_53x) (hlg : P.LogGrad_56f) {D : Set E} (hD : Bornology.IsBounded D) (hvol : 0 < (volume D).toReal)
    (hfr : volume (frontier D) = 0) :
    -- (a)
    (∀ (Kn : ℕ → ℕ) (x : ∀ n : ℕ, Fin (Kn n) → E), Tendsto Kn atTop atTop → (∀ n j, x n j ∈ D) → ∀ rr : ℕ → ℝ, (∀ᶠ n in atTop, 0 < rr n) →
      Tendsto (fun n : ℕ => (Kn n : ℝ) ^ P.s⁻¹ * rr n) atTop (𝓝 0) → ∀ ϱ : ℝ, 0 < ϱ → BallCount_56f x rr ϱ →
      ∀ θ > (0 : ℝ), ∀ᶠ n in atTop, ∀ v : Fin q → ℝ,
        v ⬝ᵥ (P.jetInfo_53x Kn x σ0sq n *ᵥ v) ≤ (1 + θ) * (v ⬝ᵥ (P.whittleLevel_56f σ0sq D ϱ (Kn n) *ᵥ v))) ∧
    -- (b), (c)
    (∀ (ρ : E → ℝ) (m : ℕ) (rr : ℕ → ℝ) (Kn : ℕ → ℕ) (x : ∀ n : ℕ, Fin (Kn n) → E), Tendsto Kn atTop atTop → AssNlequi_56f P.s D ρ m rr x →
      (∀ θ > (0 : ℝ), ∀ᶠ n in atTop, ∀ v : Fin q → ℝ,
        (1 - θ) * (v ⬝ᵥ (P.whittleRho_56f σ0sq D ρ (Kn n) *ᵥ v)) ≤ v ⬝ᵥ (P.jetInfo_53x Kn x σ0sq n *ᵥ v)) ∧
      (∀ θ > (0 : ℝ), ∀ᶠ n in atTop, ∀ v : Fin q → ℝ,
        (1 - θ) * (v ⬝ᵥ (P.whittleRho_56f σ0sq D ρ (Kn n) *ᵥ v)) ≤ v ⬝ᵥ (P.jetInfo_53x Kn x σ0sq n *ᵥ v) ∧
        v ⬝ᵥ (P.jetInfo_53x Kn x σ0sq n *ᵥ v) ≤ (1 + θ) * (v ⬝ᵥ (P.whittleLevel_56f σ0sq D (sSup (ρ '' closure D)) (Kn n) *ᵥ v))) ∧
      ((∀ y ∈ closure D, ρ y = 1 / (volume D).toReal) →
        Tendsto (fun n => diagonal (fun a => (Real.sqrt (P.rawInfo_53x Kn x σ0sq n a a))⁻¹) *
          (P.rawInfo_53x Kn x σ0sq n - P.noisyBar_56f σ0sq D ρ (Kn n)) *
          diagonal (fun a => (Real.sqrt (P.rawInfo_53x Kn x σ0sq n a a))⁻¹)) atTop (𝓝 0))) ∧
    -- (d), for every degree admissible in `ass:nlregular`
    (∀ m : ℕ, max d 1 ≤ m → P.s < 2 * (m : ℝ) + 2 + d → 2 * (d : ℝ) / ((m : ℝ) + 1 + d) < 1 - d / P.s →
      (∀ (h : ℕ → ℝ) (Kn : ℕ → ℕ) (x : ∀ n : ℕ, Fin (Kn n) → E), (∀ᶠ n in atTop, 0 < h n) → Tendsto h atTop (𝓝 0) → (∀ n j, x n j ∈ D) →
        (∀ᶠ n in atTop, IsJittered_56f D (h n) (x n)) →
        Tendsto Kn atTop atTop ∧ AssNlequi_56f P.s D (fun _ => 1 / (volume D).toReal) m (fun n => h n * Real.log (1 / h n)) x) ∧
      (∀ {Ω : Type} [MeasurableSpace Ω] (ℙr : Measure Ω) [IsProbabilityMeasure ℙr] (ρ : E → ℝ), MeasurableSet D → ContinuousOn ρ (closure D) →
        (∃ cρ : ℝ, 0 < cρ ∧ ∀ y ∈ closure D, cρ ≤ ρ y) → ∫ y in D, ρ y = 1 → ∀ X : ℕ → ℕ → Ω → E, (∀ n, iIndepFun (X n) ℙr) →
        (∀ n i, Measurable (X n i)) → (∀ n i, ℙr.map (X n i) = (volume.restrict D).withDensity fun y => ENNReal.ofReal (ρ y)) →
        ∀ᵐ ω ∂ℙr, AssNlequi_56f P.s D ρ m (rrand_56f d) (Kn := fun n => n) (fun n (j : Fin n) => X n j ω))) := by
  refine ⟨fun Kn x hKn hx rr hr hNr ϱ hϱ hc => P.density_upper_56f hσ hd hγd hnd hD hvol hfr hKn x hx hr hNr hϱ hc,
    fun ρ m rr Kn x hKn h => ⟨P.density_lower_56f σ0sq hσ hd hγd hnd hlg hD hvol hfr hKn h,
      P.density_two_sided_56f σ0sq hσ hd hγd hnd hlg hD hvol hfr hKn h, P.density_uniform_56f σ0sq hσ hd hγd hnd hlg hD hvol hfr hKn h⟩,
    fun m h1 h2 h3 => ⟨fun h Kn x hh hh0 hx hj => jitter_nlequi_56f hd h1 h2 h3 hD hvol hfr hh hh0 x hx hj, ?_⟩⟩
  intro Ω _ ℙr _ ρ hDm hρc hρ hρ1 X hind hm hlaw
  obtain ⟨cρ, hcρ, hρ'⟩ := hρ
  exact random_nlequi_56f hd h1 h2 h3 hDm hD hρc hcρ hρ' hρ1 hind hm hlaw

/-- An admissible degree exists for every `s > d`. -/
lemma exists_degree_56f (hd : 1 ≤ d) {s : ℝ} (hs : (d : ℝ) < s) :
    ∃ m : ℕ, max d 1 ≤ m ∧ s < 2 * (m : ℝ) + 2 + d ∧ 2 * (d : ℝ) / ((m : ℝ) + 1 + d) < 1 - d / s := by
  have hs0 : 0 < s := lt_of_le_of_lt (Nat.cast_nonneg d) hs
  have h1 : 0 < 1 - d / s := by rw [sub_pos, div_lt_one hs0]; exact hs
  obtain ⟨m, hm⟩ := exists_nat_ge (max (max (d : ℝ) 1) (max s (2 * d / (1 - d / s))))
  have hm1 : max (d : ℝ) 1 ≤ m := (le_max_left _ _).trans hm
  have hm2 : s ≤ m := (le_max_left _ _).trans ((le_max_right _ _).trans hm)
  have hm3 : 2 * (d : ℝ) / (1 - d / s) ≤ m := (le_max_right _ _).trans ((le_max_right _ _).trans hm)
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  refine ⟨m, ?_, by linarith, ?_⟩
  · have : ((max d 1 : ℕ) : ℝ) ≤ m := by push_cast; exact hm1
    exact_mod_cast this
  · rw [div_lt_iff₀ (by positivity)]
    rw [div_le_iff₀ h1] at hm3
    nlinarith

/-- **(c) on jittered grids** (`prop:density`(c),(d)): with one location in each cell `h_n(j+[0,1)^d) ⊂ D`, `h_n → 0`, for every `θ > 0`
`(1-θ)Ĩ_n ≤ I_n ≤ (1+θ)Ĩ_n` on the jet block, `Ĩ_n = Ĩ^{(1/|D|)}_n`, and `Δ_n(I_n-Ī̃_n)Δ_n → 0`. -/
theorem prop_density_jitter_56f (P : P1ScoreLocal' q (P2Vec r) d) {σ0sq : ℝ} (hσ : 0 < σ0sq) (hd : 1 ≤ d) (hγd : ∀ a, 2 * P.γ a ≤ d)
    (hnd : P.NlNondegAt_53x) (hlg : P.LogGrad_56f) {D : Set E} (hD : Bornology.IsBounded D) (hvol : 0 < (volume D).toReal)
    (hfr : volume (frontier D) = 0) {h : ℕ → ℝ} {Kn : ℕ → ℕ} {x : ∀ n : ℕ, Fin (Kn n) → E} (hh : ∀ᶠ n in atTop, 0 < h n)
    (hh0 : Tendsto h atTop (𝓝 0)) (hx : ∀ n j, x n j ∈ D) (hj : ∀ᶠ n in atTop, IsJittered_56f D (h n) (x n)) :
    (∀ θ > (0 : ℝ), ∀ᶠ n in atTop, ∀ v : Fin q → ℝ,
      (1 - θ) * (v ⬝ᵥ (P.whittleLevel_56f σ0sq D (1 / (volume D).toReal) (Kn n) *ᵥ v)) ≤ v ⬝ᵥ (P.jetInfo_53x Kn x σ0sq n *ᵥ v) ∧
      v ⬝ᵥ (P.jetInfo_53x Kn x σ0sq n *ᵥ v) ≤ (1 + θ) * (v ⬝ᵥ (P.whittleLevel_56f σ0sq D (1 / (volume D).toReal) (Kn n) *ᵥ v))) ∧
    Tendsto (fun n => diagonal (fun a => (Real.sqrt (P.rawInfo_53x Kn x σ0sq n a a))⁻¹) *
      (P.rawInfo_53x Kn x σ0sq n - P.noisyBar_56f σ0sq D (fun _ => 1 / (volume D).toReal) (Kn n)) *
      diagonal (fun a => (Real.sqrt (P.rawInfo_53x Kn x σ0sq n a a))⁻¹)) atTop (𝓝 0) := by
  obtain ⟨m, h1, h2, h3⟩ := exists_degree_56f hd P.s_gt
  obtain ⟨hKn, hA⟩ := jitter_nlequi_56f hd h1 h2 h3 hD hvol hfr hh hh0 x hx hj
  refine ⟨?_, P.density_uniform_56f σ0sq hσ hd hγd hnd hlg hD hvol hfr hKn hA fun _ _ => rfl⟩
  have h4 := P.density_two_sided_56f σ0sq hσ hd hγd hnd hlg hD hvol hfr hKn hA
  have hne : (closure D).Nonempty := by
    rw [closure_nonempty_iff, ← Set.ne_empty_iff_nonempty]; rintro rfl; simp at hvol
  rw [hne.image_const, csSup_singleton] at h4
  simp only [P.whittleRho_const_cl_56f σ0sq D (ρ := fun _ => 1 / (volume D).toReal) (ϱ := 1 / (volume D).toReal) fun _ _ => rfl] at h4
  exact h4

/-- **(c) for independent points** with a continuous density `ρ ≥ c_ρ > 0` on `D̄`, almost surely. -/
theorem prop_density_random_56f (P : P1ScoreLocal' q (P2Vec r) d) {σ0sq : ℝ} (hσ : 0 < σ0sq) (hd : 1 ≤ d) (hγd : ∀ a, 2 * P.γ a ≤ d)
    (hnd : P.NlNondegAt_53x) (hlg : P.LogGrad_56f) {D : Set E} (hD : Bornology.IsBounded D) (hDm : MeasurableSet D) (hvol : 0 < (volume D).toReal)
    (hfr : volume (frontier D) = 0) {Ω : Type*} [MeasurableSpace Ω] {ℙr : Measure Ω} [IsProbabilityMeasure ℙr] {ρ : E → ℝ}
    (hρc : ContinuousOn ρ (closure D)) {cρ : ℝ} (hcρ : 0 < cρ) (hρ : ∀ y ∈ closure D, cρ ≤ ρ y) (hρ1 : ∫ y in D, ρ y = 1)
    {X : ℕ → ℕ → Ω → E} (hind : ∀ n, iIndepFun (X n) ℙr) (hm : ∀ n i, Measurable (X n i))
    (hlaw : ∀ n i, ℙr.map (X n i) = (volume.restrict D).withDensity fun y => ENNReal.ofReal (ρ y)) :
    ∀ᵐ ω ∂ℙr, ∀ θ > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ v : Fin q → ℝ,
      (1 - θ) * (v ⬝ᵥ (P.whittleRho_56f σ0sq D ρ n *ᵥ v)) ≤ v ⬝ᵥ (P.jetInfo_53x (fun n => n) (fun n (j : Fin n) => X n j ω) σ0sq n *ᵥ v) ∧
      v ⬝ᵥ (P.jetInfo_53x (fun n => n) (fun n (j : Fin n) => X n j ω) σ0sq n *ᵥ v) ≤
        (1 + θ) * (v ⬝ᵥ (P.whittleLevel_56f σ0sq D (sSup (ρ '' closure D)) n *ᵥ v)) := by
  obtain ⟨m, h1, h2, h3⟩ := exists_degree_56f hd P.s_gt
  filter_upwards [random_nlequi_56f hd h1 h2 h3 hDm hD hρc hcρ hρ hρ1 hind hm hlaw] with ω hω
  exact P.density_two_sided_56f σ0sq hσ hd hγd hnd hlg hD hvol hfr (Kn := fun n => n) tendsto_id hω

/-! ### Non-vacuity -/

/-- `|∇log f| ≤ C(1+|ω|)⁻¹` for the Matérn family. -/
lemma matern_logGrad_56f (s : ℝ) (hs : (d : ℝ) < s) (hd4 : (d : ℝ) < 4) : (NoisyScaleR52v.maternNoisyLocal_52v s hs hd4).LogGrad_56f := by
  have hs0 : 0 < s := lt_of_le_of_lt (Nat.cast_nonneg d) hs
  have hℓ : ((NoisyScaleR52v.maternNoisyLocal_52v s hs hd4).ℓ (NoisyScaleR52v.maternNoisyLocal_52v s hs hd4).θ0
      (NoisyScaleR52v.maternNoisyLocal_52v s hs hd4).η0 : E → ℝ) = fun ω : E => 0 - s / 2 * Real.log (1 + ‖ω‖ ^ 2) := by
    funext ω
    show NoisyScaleR52v.mℓ_52v s 0 0 ω = _
    simp [NoisyScaleR52v.mℓ_52v]
  have hF : ∀ ω : E, HasFDerivAt (fun ω : E => 0 - s / 2 * Real.log (1 + ‖ω‖ ^ 2))
      (-((s / 2) • ((1 + ‖ω‖ ^ 2)⁻¹ • ((2 : ℕ) • innerSL ℝ ω)))) ω := by
    intro ω
    have h1 : HasFDerivAt (fun ω : E => 1 + ‖ω‖ ^ 2) ((2 : ℕ) • innerSL ℝ ω) ω := (hasStrictFDerivAt_norm_sq ω).hasFDerivAt.const_add 1
    exact ((h1.log (by positivity)).const_mul (s / 2)).const_sub 0
  unfold P1ScoreLocal'.LogGrad_56f
  rw [hℓ]
  refine ⟨fun ω => (hF ω).differentiableAt, 2 * s, fun ω => ?_⟩
  rw [(hF ω).fderiv, norm_neg, norm_smul, norm_smul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  have h2 : ‖(2 : ℕ) • innerSL ℝ ω‖ ≤ 2 * ‖ω‖ := by
    refine (norm_nsmul_le).trans (le_of_eq ?_)
    rw [innerSL_apply_norm]; norm_num
  have h3 : (1 + ‖ω‖ ^ 2)⁻¹ * (2 * ‖ω‖) ≤ 4 * (1 + ‖ω‖)⁻¹ := by
    rw [inv_mul_eq_div, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg (‖ω‖ - 1), norm_nonneg ω]
  calc s / 2 * ((1 + ‖ω‖ ^ 2)⁻¹ * ‖(2 : ℕ) • innerSL ℝ ω‖) ≤ s / 2 * ((1 + ‖ω‖ ^ 2)⁻¹ * (2 * ‖ω‖)) := by gcongr
    _ ≤ s / 2 * (4 * (1 + ‖ω‖)⁻¹) := by gcongr
    _ = _ := by ring

/-- Jittered grids exist (the regular grid of the corners). -/
lemma exists_jittered_56f {D : Set E} (hD : Bornology.IsBounded D) {h : ℝ} (hh : 0 < h) :
    ∃ (N : ℕ) (x : Fin N → E), (∀ j, x j ∈ D) ∧ IsJittered_56f D h x := by
  classical
  have hfin := stratCells_finite_53i hD hh
  set S := hfin.toFinset
  set e := S.equivFin
  have hmem : ∀ i : Fin S.card, ((e.symm i).1 : Fin d → ℤ) ∈ stratCells_53i D h := fun i => hfin.mem_toFinset.1 (e.symm i).2
  refine ⟨S.card, fun i => corner_53i h (e.symm i).1, fun i => hmem i (corner_mem_cube_53i hh _), fun i => ⟨_, hmem i, corner_mem_cube_53i hh _⟩, ?_⟩
  intro j hj
  refine ⟨e ⟨j, hfin.mem_toFinset.2 hj⟩, by simp only [Equiv.symm_apply_apply]; exact corner_mem_cube_53i hh j, fun i hi => ?_⟩
  have h1 := cube_unique_56f hh (corner_mem_cube_53i hh (e.symm i).1) hi
  rw [← e.apply_symm_apply i]
  exact congrArg e (Subtype.ext h1)

/-- **Non-vacuity**: the Matérn family with noise (`d ≤ 3`, any `s = 2β > d`) with jittered grids on `(0,1)^d` satisfies all hypotheses of
`prop_density_paper_56f`, `ass:nlequi` included. -/
theorem prop_density_witness_56f (s : ℝ) (hs : (d : ℝ) < s) (hd4 : (d : ℝ) < 4) (hd : 1 ≤ d) {σ0sq : ℝ} (hσ : 0 < σ0sq) :
    (∀ a, 2 * (NoisyScaleR52v.maternNoisyLocal_52v (d := d) s hs hd4).γ a ≤ d) ∧ (NoisyScaleR52v.maternNoisyLocal_52v (d := d) s hs hd4).NlNondegAt_53x ∧
    (NoisyScaleR52v.maternNoisyLocal_52v (d := d) s hs hd4).LogGrad_56f ∧ volume (frontier (unitBox_56f d)) = 0 ∧
    ∃ (m : ℕ) (rr : ℕ → ℝ) (Kn : ℕ → ℕ) (x : ∀ n : ℕ, Fin (Kn n) → E), Tendsto Kn atTop atTop ∧
      AssNlequi_56f (NoisyScaleR52v.maternNoisyLocal_52v (d := d) s hs hd4).s (unitBox_56f d) (fun _ => 1 / (volume (unitBox_56f d)).toReal) m rr x ∧
      Tendsto (fun n => diagonal (fun a => (Real.sqrt ((NoisyScaleR52v.maternNoisyLocal_52v s hs hd4).rawInfo_53x Kn x σ0sq n a a))⁻¹) *
        ((NoisyScaleR52v.maternNoisyLocal_52v s hs hd4).rawInfo_53x Kn x σ0sq n -
          (NoisyScaleR52v.maternNoisyLocal_52v s hs hd4).noisyBar_56f σ0sq (unitBox_56f d) (fun _ => 1 / (volume (unitBox_56f d)).toReal) (Kn n)) *
        diagonal (fun a => (Real.sqrt ((NoisyScaleR52v.maternNoisyLocal_52v s hs hd4).rawInfo_53x Kn x σ0sq n a a))⁻¹)) atTop (𝓝 0) := by
  set P := NoisyScaleR52v.maternNoisyLocal_52v (d := d) s hs hd4
  have hnd : P.NlNondegAt_53x := maternNoisyLocal_nlNondeg_53x s hs hd4
  have hlg : P.LogGrad_56f := matern_logGrad_56f s hs hd4
  have hγ : ∀ a, 2 * P.γ a ≤ d := fun a => by show 2 * (0 : ℝ) ≤ d; simp
  have hfr : volume (frontier (unitBox_56f d)) = 0 := (convex_oBox_56f _ _).addHaar_frontier _
  have hvol : 0 < (volume (unitBox_56f d)).toReal := by rw [volume_unitBox_56f]; exact one_pos
  have hD := bounded_unitBox_56f (d := d)
  have hh : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n => by positivity
  choose Kn x hx hj using fun n : ℕ => exists_jittered_56f hD (hh n)
  obtain ⟨m, h1, h2, h3⟩ := exists_degree_56f hd P.s_gt
  obtain ⟨hKn, hA⟩ := jitter_nlequi_56f hd h1 h2 h3 hD hvol hfr (Eventually.of_forall hh) tendsto_one_div_add_atTop_nhds_zero_nat x hx
    (Eventually.of_forall hj)
  exact ⟨hγ, hnd, hlg, hfr, m, _, Kn, x, hKn, hA, P.density_uniform_56f σ0sq hσ hd hγ hnd hlg hD hvol hfr hKn hA fun _ _ => rfl⟩

/-- ** bundle, `prop:density`** (clause → declaration): (a)–(d) → `prop_density_paper_56f`; (c) on the examples →
`prop_density_jitter_56f`, `prop_density_random_56f`; `lem:pd-gram` → `lem_pd_gram_56f`; `lem:pd-weights` → `pd_weights_eps_56f`,
`noise_form_56f` (`eq:pd-AA`, `g = g'`); non-vacuity → `prop_density_witness_56f`. -/
theorem prop_density_bundle_56f :
    (type_of% @prop_density_paper_56f) ∧ (type_of% @prop_density_jitter_56f) ∧ (type_of% @prop_density_random_56f.{0}) ∧
    (type_of% @lem_pd_gram_56f.{0}) ∧ (type_of% @pd_weights_eps_56f) ∧ (type_of% @noise_form_56f) ∧ (type_of% @prop_density_witness_56f) :=
  ⟨@prop_density_paper_56f, @prop_density_jitter_56f, @prop_density_random_56f, @lem_pd_gram_56f, @pd_weights_eps_56f, @noise_form_56f,
    @prop_density_witness_56f⟩

end MLEJets.DensityR56f
