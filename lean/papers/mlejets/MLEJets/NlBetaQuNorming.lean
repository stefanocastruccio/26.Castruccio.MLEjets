import MLEJets.Bridge.P1CorVerifyDUnknown
import MLEJets.Bridge.P1ScoreModel

/-!
# `prop:qumle`, near region, first step: `pa-lem:verify`(i)–(iii) and (P) for the smoothness unknown

Paper: `supp/part1.tex` l.661-667 (proof of `prop:qumle`, *Near region*): "Proposition `prop:quorders` gives (i)–(iii) of
Lemma `pa-lem:verify` for `Δ = diag(Iₙ)^{-1/2}`; […] `𝒰ₙ` […] contains the unit cubes meeting `Uₙ` as
`Δ_{ββ}L → 0`: this is (P)"; with the (V3) clauses for the logarithmic envelope (`supp/part2.tex`, proof of
`prop:nlbeta`(b)): `Δ_{ββ}⁴∫m_β⁴dμ_T → 0` and `Δ_{ββ}sup_{|ω|≤n^A}m_β → 0`.

On the noiseless model with the smoothness as a coordinate (`NlBetaFamily`, centred coordinates), under the
hypotheses of `cor_verify_d_paper_unknown`, with `Δ_{n,a} = I_{n,aa}^{-1/2}`:
* **`nlbetaN_norming`**:
  1. the eigenvalues of `Γₙ = ΔₙIₙΔₙ` lie in `[c, q]` eventually (`pa-lem:verify`(i));
  2. `Δ_{n,a} → 0` for every coordinate (ii);
  3. `Δ_{n,a}²∫_{|ω|<n^{1/d}}m_a² ≤ C` (iii);
  4. `Δ_{n,β}⁴∫m_β⁴dμ_T → 0` (the moment clause of (V3));
  5. `Δ_{n,β}(1 + A log n) → 0` for every `A` (so `Δ_{n,β}Lₙ → 0` and `Δ_{n,β}sup_{|ω|≤n^A}m_β → 0`: (P) and the
     sup clause of (V3)).

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBeta

open Filter Topology MeasureTheory Matrix Metric Set GaussianLean GaussianLean.Skeleton GaussianLean.R1
  GaussianLean.Taper MLEJets.Part1Lower GaussianLean.Skeleton.LK

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

namespace NlBetaFamily

variable {q r : ℕ} (P : NlBetaFamily q r d)

lemma Iβ_posSemidef (L : ℕ → ℝ) (Kd : ℕ → ℕ) (x : ∀ n, Fin (Kd n) → E) (hx : ∀ n, Function.Injective (x n))
    (n : ℕ) : (P.Iβ L Kd x hx n).PosSemidef :=
  Bridge.CovData.info_posSemidef _ n _

/-- `∫_{|ω|<n^{1/d}}m_a² → ∞` for every coordinate. -/
lemma menvβ_tendsto (hd : 0 < d) (Kd : ℕ → ℕ) (γ : Fin q → ℝ) (hγ : ∀ b, 0 ≤ γ b ∧ 2 * γ b ≤ d)
    (hK : Tendsto (fun n => (Kd n : ℝ)) atTop atTop) (a : Fin q) :
    Tendsto (fun n => P.menvβ Kd γ n a) atTop atTop := by
  classical
  have : Nontrivial E := by
    have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    infer_instance
  set V1 := volume.real (ball (0 : E) 1)
  have hV1 : 0 < V1 := by
    simp only [V1, Measure.real]
    exact ENNReal.toReal_pos (measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne
  have hR : Tendsto (fun n => (Kd n : ℝ) ^ ((d : ℝ)⁻¹)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity)).comp hK
  by_cases haτ : a = P.iτ
  · have h : ∀ n, P.menvβ Kd γ n a = Kd n * V1 := fun n => by
      unfold menvβ mfun; simp only [haτ, ite_true, one_pow]; exact integral_ball_one hd
    simp_rw [h]
    exact hK.atTop_mul_const hV1
  by_cases haβ : a = P.iβ
  · refine tendsto_atTop_mono' atTop ?_ (hK.atTop_mul_const hV1)
    filter_upwards [hK.eventually_ge_atTop 1] with n hn
    subst haβ
    have hn' : 1 ≤ Kd n := by exact_mod_cast hn
    rw [← integral_ball_one hd]
    unfold menvβ mfun
    simp only [ite_eq_right P.τβ.symm, ite_true]
    refine setIntegral_mono_on (continuous_const.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
      |>.mono_set ball_subset_closedBall) ?_ measurableSet_ball fun ω _ => ?_
    · exact ((Wendland.continuous_mBeta (d := d) (by linarith : (0 : ℝ) < (Kd n : ℝ)) d).pow 2).continuousOn.integrableOn_compact
        (isCompact_closedBall (0 : E) _) |>.mono_set ball_subset_closedBall
    · have := one_le_mBeta (d := d) (Kd n : ℝ) d ω; nlinarith
  · have hb := (bSqP_tendsto_atTop hd (hγ a).1 (hγ a).2).comp (hR.atTop_div_const (by norm_num : (0 : ℝ) < 2))
    refine tendsto_atTop_mono' atTop ?_ hb
    filter_upwards [hR.eventually_gt_atTop 0] with n hn
    simp only [Function.comp]
    unfold menvβ mfun
    simp only [ite_eq_right haτ, ite_eq_right haβ]
    unfold bSqP
    refine setIntegral_mono_set (((continuous_wP _).pow 2).continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : E) _) |>.mono_set ball_subset_closedBall)
      (ae_restrict_of_forall_mem measurableSet_ball fun ω _ => sq_nonneg _) (Eventually.of_forall fun ω hω => ?_)
    rw [mem_ball_zero_iff]
    have := hω.2
    linarith

set_option maxHeartbeats 2000000 in
/-- **`pa-lem:verify`(i)–(iii), (P) and the (V3) clauses for `β`** (see the module docstring). -/
theorem nlbetaN_norming (hd : 1 ≤ d) (L : ℕ → ℝ) (Kd : ℕ → ℕ) (x : ∀ n, Fin (Kd n) → E)
    (hx : ∀ n, Function.Injective (x n))
    (Lω : E → (E →L[ℝ] ℝ)) {CL : ℝ} (hCL : 0 ≤ CL)
    (hLd : ∀ ω : E, ω ≠ 0 → HasFDerivAt (fun ω => P.ℓ P.ϑ0 P.η0 ω) (Lω ω) ω)
    (hLb : ∀ ω : E, ω ≠ 0 → ‖Lω ω‖ ≤ CL * wP 1 ω)
    (γ : Fin q → ℝ) (hγ : ∀ b, 0 ≤ γ b ∧ 2 * γ b ≤ d) {Ce Cg : ℝ}
    (hsdiff : ∀ b, Differentiable ℝ (P.sc b))
    (hsenv : ∀ b, b ≠ P.iτ → b ≠ P.iβ → ∀ ω, |P.sc b ω| ≤ Ce * wP (γ b) ω)
    (hsgrad : ∀ b, b ≠ P.iτ → b ≠ P.iβ → ∀ ω, ‖fderiv ℝ (P.sc b) ω‖ ≤ Cg * wP (γ b + 1) ω)
    (hβgrad : ∀ ω, ‖fderiv ℝ (P.sc P.iβ) ω‖ ≤ Cg * (1 + ‖ω‖)⁻¹)
    (hgr : ∃ lam > (0 : ℝ), ∀ᶠ K' : ℝ in atTop, ∀ w : Fin q → ℝ,
      lam * ∑ b, w b ^ 2 * ∫ ω in (closedAnnulus 1 K' : Set E), P.sigK K' b ω ^ 2 ≤
        ∫ ω in (closedAnnulus 1 K' : Set E), (∑ b, w b * P.sigK K' b ω) ^ 2)
    (hbl : ∃ cb > (0 : ℝ), ∀ᶠ K' : ℝ in atTop, ∀ b, b ≠ P.iτ → b ≠ P.iβ →
      cb * bSqP d (γ b) K' ≤ ∫ ω in (closedAnnulus 1 K' : Set E), P.sc b ω ^ 2)
    {D : Set E} (hDb : Bornology.IsBounded D) (hxD : ∀ n j, x n j ∈ D)
    {K₂ : Set E} (hK₂ : (interior K₂).Nonempty) (hK : Tendsto (fun n => (Kd n : ℝ)) atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ K₂, ∃ i, dist (x n i) y ≤ Ch * (Kd n : ℝ) ^ (-(1 / (d : ℝ))))
    {cs : ℝ} (hcs : 0 < cs)
    (hsep : ∀ n j k, j ≠ k → cs * (Kd n : ℝ) ^ (-(1 / (d : ℝ))) ≤ dist (x n j) (x n k))
    {BL : ℝ} (hL : ∀ n, |L n - Real.log (Kd n) / d| ≤ BL) :
    EigBdd (fun n => diagonal (fun a => 1 / √(P.Iβ L Kd x hx n a a)) * P.Iβ L Kd x hx n *
      diagonal (fun a => 1 / √(P.Iβ L Kd x hx n a a))) ∧
    (∀ a, Tendsto (fun n => 1 / √(P.Iβ L Kd x hx n a a)) atTop (𝓝 0)) ∧
    (∃ C : ℝ, ∀ᶠ n in atTop, ∀ a, (1 / √(P.Iβ L Kd x hx n a a)) ^ 2 * P.menvβ Kd γ n a ≤ C) ∧
    Tendsto (fun n => (1 / √(P.Iβ L Kd x hx n P.iβ P.iβ)) ^ 4 *
      (∫⁻ ω, ENNReal.ofReal (MLEJets.Part1Partials.mBeta (Kd n : ℝ) d ω ^ 4)
        ∂(volume.withDensity (GaussianLean.Christoffel.christDens P.f0 (Finset.univ.image (x n))))).toReal)
      atTop (𝓝 0) ∧
    ∀ A : ℝ, Tendsto (fun n => 1 / √(P.Iβ L Kd x hx n P.iβ P.iβ) * (1 + A * Real.log (Kd n))) atTop (𝓝 0) := by
  classical
  have hd0 : 0 < d := hd
  obtain ⟨-, ⟨c, hc, Hinfo⟩, ⟨Cm, HCm⟩⟩ := P.cor_verify_d_paper_unknown hd L Kd x hx Lω hCL hLd hLb γ hγ hsdiff
    hsenv hsgrad hβgrad hgr hbl hDb hxD hK₂ hK hfill hcs hsep hL
  set I := P.Iβ L Kd x hx
  have hJ : ∀ a, Tendsto (fun n => P.menvβ Kd γ n a) atTop atTop := fun a => P.menvβ_tendsto hd0 Kd γ hγ hK a
  have hJpos : ∀ᶠ n in atTop, ∀ a, 0 < P.menvβ Kd γ n a := by
    rw [eventually_all]; intro a; exact (hJ a).eventually_gt_atTop 0
  have hIpos : ∀ᶠ n in atTop, ∀ a, 0 < I n a a := by
    filter_upwards [Hinfo, hJpos] with n h1 h2 a
    exact lt_of_lt_of_le (mul_pos hc (h2 a)) (h1.1 a)
  -- `Δ_{ββ}² ≤ (cKₙ|B₁|)⁻¹`
  have : Nontrivial E := by
    have : Nonempty (Fin d) := ⟨⟨0, hd0⟩⟩
    infer_instance
  set V1 := volume.real (ball (0 : E) 1)
  have hV1 : 0 < V1 := by
    simp only [V1, Measure.real]
    exact ENNReal.toReal_pos (measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne
  have hmβ : ∀ n, 1 ≤ Kd n → (Kd n : ℝ) * V1 ≤ P.menvβ Kd γ n P.iβ := fun n hn => by
    have hn' : (1 : ℝ) ≤ Kd n := by exact_mod_cast hn
    rw [← integral_ball_one hd0]
    unfold menvβ mfun
    simp only [ite_eq_right P.τβ.symm, ite_true]
    refine setIntegral_mono_on (continuous_const.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
      |>.mono_set ball_subset_closedBall) ?_ measurableSet_ball fun ω _ => ?_
    · exact ((Wendland.continuous_mBeta (d := d) (by linarith : (0 : ℝ) < (Kd n : ℝ)) d).pow 2).continuousOn.integrableOn_compact
        (isCompact_closedBall (0 : E) _) |>.mono_set ball_subset_closedBall
    · have := one_le_mBeta (d := d) (Kd n : ℝ) d ω; nlinarith
  have hΔβ : ∀ᶠ n in atTop, (1 / √(I n P.iβ P.iβ)) ^ 2 ≤ 1 / (c * V1 * Kd n) := by
    filter_upwards [Hinfo, hIpos, hK.eventually_ge_atTop 1] with n h1 h2 hn
    have hn' : 1 ≤ Kd n := by exact_mod_cast hn
    rw [div_pow, one_pow, Real.sq_sqrt (h2 _).le]
    apply one_div_le_one_div_of_le (by positivity)
    have := mul_le_mul_of_nonneg_left (hmβ n hn') hc.le
    have := h1.1 P.iβ
    nlinarith
  refine ⟨⟨c, q, hc, ?_⟩, fun a => ?_, ⟨1 / c, ?_⟩, ?_, fun A => ?_⟩
  · filter_upwards [Hinfo, hIpos] with n h1 h2 u
    refine ⟨h1.2 u, ?_⟩
    apply quad_le_of_psd_unit_diag
    · have := (P.Iβ_posSemidef L Kd x hx n).mul_mul_conjTranspose_same (diagonal (fun a => 1 / √(I n a a)))
      simpa [diagonal_conjTranspose] using this
    · intro a
      rw [mul_diagonal, diagonal_mul]
      have := h2 a
      have hs : √(I n a a) ≠ 0 := (Real.sqrt_pos.2 this).ne'
      field_simp
      rw [Real.sq_sqrt this.le]
  · have hlim : Tendsto (fun n => 1 / √(c * P.menvβ Kd γ n a)) atTop (𝓝 0) := by
      have : Tendsto (fun n => √(c * P.menvβ Kd γ n a)) atTop atTop :=
        Real.tendsto_sqrt_atTop.comp ((hJ a).const_mul_atTop hc)
      refine (this.inv_tendsto_atTop).congr (fun n => ?_)
      simp [one_div]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
    · exact Eventually.of_forall fun n => by positivity
    · filter_upwards [Hinfo, hJpos] with n h1 h2
      have := h2 a
      apply one_div_le_one_div_of_le (by positivity)
      exact Real.sqrt_le_sqrt (h1.1 a)
  · filter_upwards [Hinfo, hIpos, hJpos] with n h1 h2 h3 a
    rw [div_pow, Real.sq_sqrt (h2 a).le, one_pow, div_mul_eq_mul_div, one_mul,
      div_le_div_iff₀ (h2 a) hc]
    linarith [h1.1 a]
  · -- `Δ_{ββ}⁴∫m_β⁴dμ_T ≤ (cV₁Kₙ)⁻²CₘKₙ → 0`
    have hlim : Tendsto (fun n => (1 / (c * V1 * Kd n)) ^ 2 * (Cm * Kd n)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n => (Kd n : ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hK
      have := h1.const_mul (Cm / (c * V1) ^ 2)
      rw [mul_zero] at this
      refine this.congr' ?_
      filter_upwards [hK.eventually_gt_atTop 0] with n hn
      field_simp
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hlim.abs.trans (by simp)) ?_ ?_
    · exact Eventually.of_forall fun n => mul_nonneg (by positivity) ENNReal.toReal_nonneg
    · filter_upwards [hΔβ, hK.eventually_ge_atTop 1] with n h1 hn
      have hn' : 1 ≤ Kd n := by exact_mod_cast hn
      have hm := (HCm n hn').1
      have hm' : (∫⁻ ω, ENNReal.ofReal (MLEJets.Part1Partials.mBeta (Kd n : ℝ) d ω ^ 4)
          ∂(volume.withDensity (GaussianLean.Christoffel.christDens P.f0 (Finset.univ.image (x n))))).toReal ≤
          |Cm * Kd n| := by
        refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top hm).trans ?_
        rw [ENNReal.toReal_ofReal']
        exact max_le (le_abs_self _) (abs_nonneg _)
      have h4 : (1 / √(I n P.iβ P.iβ)) ^ 4 = ((1 / √(I n P.iβ P.iβ)) ^ 2) ^ 2 := by ring
      rw [h4, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 / (c * V1 * Kd n)) ^ 2)]
      have hX : 0 ≤ ((1 / √(I n P.iβ P.iβ)) ^ 2) := by positivity
      calc ((1 / √(I n P.iβ P.iβ)) ^ 2) ^ 2 * _ ≤ (1 / (c * V1 * Kd n)) ^ 2 * |Cm * Kd n| :=
            mul_le_mul (pow_le_pow_left₀ hX h1 2) hm' ENNReal.toReal_nonneg (by positivity)
        _ = _ := by rw [abs_mul]
  · -- `Δ_{ββ}(1 + A log n) → 0`
    have hlog : Tendsto (fun n => (1 + A * Real.log (Kd n)) / √(Kd n)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun y : ℝ => (1 + A * Real.log y) / √y) atTop (𝓝 0) := by
        have ha : Tendsto (fun y : ℝ => 1 / √y) atTop (𝓝 0) := by
          have := (Real.tendsto_sqrt_atTop).inv_tendsto_atTop
          refine this.congr fun y => ?_
          simp [one_div]
        have hb : Tendsto (fun y : ℝ => Real.log y / √y) atTop (𝓝 0) := by
          have := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero
          refine this.congr' ?_
          filter_upwards [eventually_gt_atTop 0] with y hy
          rw [Real.sqrt_eq_rpow]
        have := ha.add (hb.const_mul A)
        simp only [add_zero, mul_zero] at this
        refine this.congr' ?_
        filter_upwards [eventually_gt_atTop 0] with y hy
        ring
      exact h1.comp hK
    have hlim := hlog.abs.const_mul (1 / √(c * V1))
    rw [abs_zero, mul_zero] at hlim
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [hΔβ, hIpos, hK.eventually_ge_atTop 1] with n h1 h2 hn
    have hn0 : (0 : ℝ) < Kd n := by linarith
    have hΔ : 1 / √(I n P.iβ P.iβ) ≤ 1 / √(c * V1) * (1 / √(Kd n)) := by
      have h3 : 1 / √(I n P.iβ P.iβ) = √((1 / √(I n P.iβ P.iβ)) ^ 2) := by
        rw [Real.sqrt_sq (by positivity)]
      rw [h3]
      calc √((1 / √(I n P.iβ P.iβ)) ^ 2) ≤ √(1 / (c * V1 * Kd n)) := Real.sqrt_le_sqrt h1
        _ = 1 / √(c * V1) * (1 / √(Kd n)) := by
          rw [Real.sqrt_div' _ (by positivity : (0 : ℝ) ≤ c * V1 * Kd n), Real.sqrt_mul (by positivity),
            Real.sqrt_one]
          field_simp
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / √(I n P.iβ P.iβ)),
      abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
    calc 1 / √(I n P.iβ P.iβ) * |1 + A * Real.log (Kd n)| ≤ 1 / √(c * V1) * (1 / √(Kd n)) *
          |1 + A * Real.log (Kd n)| := mul_le_mul_of_nonneg_right hΔ (abs_nonneg _)
      _ = _ := by ring

end NlBetaFamily

end MLEJets.NlBeta
