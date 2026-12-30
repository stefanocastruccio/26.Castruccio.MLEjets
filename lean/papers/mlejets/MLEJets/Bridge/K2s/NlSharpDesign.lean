import MLEJets.NlSharpDesign
import MLEJets.Bridge.K2s.Constr2Noise

/-! Generated (version 51m): the theorems of `NlSharpDesign.lean` used by the
sharp boundary-order clause of `thm:part2`(a)(iii) (`noisy_jet_sharp_design`, `noisy_effInfo_sharp_design`),
restated WITHOUT distinct locations (names `…_S51`): the injectivity hypothesis is replaced by `(hx : True)`; it was
only used for the whitening of the separated LPR sub-design of `constr2HypCN_concrete`, whose injectivity follows from
the separation. Proofs as in the originals. -/
noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false
namespace MLEJets.Bridge.P1ScoreFamily
open Filter Topology MeasureTheory Matrix Metric Set GaussianLean GaussianLean.Skeleton GaussianLean.R1
  GaussianLean.Taper MLEJets.Part1Lower
variable {q r d : ℕ} (P : P1ScoreFamily q (P2Vec r) d) (K : ℕ → ℕ)
  (x : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (σ0sq : ℝ)
local notation "E" => EuclideanSpace ℝ (Fin d)

set_option maxHeartbeats 4000000 in
/-- **`prop:nlboundary`, `σ_ε²` known, lower bound with the sharp constant on `ass:design` designs** (jet block of
the noisy information; `v_J = 1` form and efficient information). -/
theorem noisy_jet_lower_design_S51 (hσ : 0 < σ0sq) (hd : 1 ≤ d) (J : Fin q) {A : ℝ}
    (hB : BoundaryScoreAss d q J (fun b ω => P.Dℓ P.θ0 P.η0 ω (Pi.single b 1)) P.γ A) (hA : 0 < A)
    (hslow : SlowVar fun ω : E => Real.exp (P.ℓ P.θ0 P.η0 ω))
    (hx : True) {D : Set E} (hdes : AssDesign D x) (hKn : ∀ᶠ n in atTop, 0 < K n)
    {Xinf : ℝ} (hXinf : 0 < Xinf) {X : ℕ → ℝ} (hX : Tendsto X atTop (𝓝 Xinf)) (hX0 : ∀ j, 0 ≤ X j)
    (χ : ℕ → E → ℝ) (hχ : ∀ j, IsTaper (χ j)) (hne : ∀ j, ∃ x, χ j x ≠ 0) (h1 : ∀ j x, |χ j x| ≤ 1)
    (hχD : ∀ j, tsupport (χ j) ⊆ interior D)
    (hXχ : ∀ j, X j ≤ (∫ x, χ j x ^ 2) / (2 * (2 * Real.pi) ^ d)) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      (∀ w : Fin q → ℝ, w J = 1 → (1 - ε) * (Xinf * (A * Vd d) / P.s * Real.log n) ≤
        w ⬝ᵥ (P.jetInfo K x σ0sq n *ᵥ w)) ∧
      (1 - ε) * (Xinf * (A * Vd d) / P.s * Real.log n) ≤ P2effInfo (P.jetInfo K x σ0sq n) J := by
  classical
  have hd0 : 0 < d := hd
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd0
  set β : ℝ := P.s / 2 with hβdef
  have h2β : 2 * β = P.s := by ring
  have hβ : (d : ℝ) < 2 * β := by rw [h2β]; exact P.s_gt
  have hβ0 : 0 < β := by linarith
  have hs0 : 0 < P.s := by linarith
  -- the scores and the density
  set s : Fin q → E → ℝ := fun b ω => P.Dℓ P.θ0 P.η0 ω (Pi.single b 1) with hs
  obtain ⟨C₀, Cs, hC₀, henv⟩ := hB.envSys_pow
  have hC₀p : 0 < C₀ := envSys_pow_const_pos hd0 hB hA hC₀ henv
  have hflo : ∀ ω : E, P.c0 * (1 + ‖ω‖) ^ (-(2 * β)) ≤ (P.cov K x fun _ _ => 1).f0 ω := fun ω => by
    rw [h2β]; exact P.lo ω
  have hfup : ∀ ω : E, (P.cov K x fun _ _ => 1).f0 ω ≤ P.C0 * (1 + ‖ω‖) ^ (-(2 * β)) := fun ω => by
    rw [h2β]; exact P.hi ω
  have hC0 : 0 < P.C0 := by
    have h := (P.lo 0).trans (P.hi 0)
    have : (0 : ℝ) < (1 + ‖(0 : E)‖) ^ (-P.s) := by positivity
    nlinarith [P.c0_pos]
  have hf : DensityRatio (fun ω : E => Real.exp (P.ℓ P.θ0 P.η0 ω)) (P.C0 / P.c0) (2 * β) :=
    densityRatio_of_power P.c0_pos hβ0.le (Real.measurable_exp.comp (P.meas _ _)) hflo hfup
  have heven : ∀ ω : E, (P.cov K x fun _ _ => 1).f0 (-ω) = (P.cov K x fun _ _ => 1).f0 ω := fun ω => by
    show Real.exp _ = Real.exp _; rw [P.even]
  have hsenv : ∀ b (ω : E), |s b ω| ≤ P.Cℓ * wP (P.γ b) ω := fun b ω => P.Dℓ_le_wP b ω
  have hsm : ∀ b, Measurable (s b) := fun b => P.measD _ _ _
  have hseven : ∀ b (ω : E), s b (-ω) = s b ω := fun b ω => by simp only [hs]; rw [P.Dℓ_even]
  have hDs : ∀ n b (ω : E), P.DrE (fun _ _ => 1) n 0 (P.cov K x fun _ _ => 1).η0 ω (Pi.single b 1) = s b ω :=
    fun n b ω => by
      show P.DrE (fun _ _ => 1) n 0 P.η0 ω (Pi.single b 1) = _
      rw [DrE_one_zero, div_self (Real.exp_pos _).ne', one_mul]
  have hdri : ∀ n η a, Integrable fun ω : E =>
      P.DrE (fun _ _ => 1) n 0 η ω (Pi.single a 1) * (P.cov K x fun _ _ => 1).f0 ω :=
    fun n η a => P.DrE_one_integrable n η a
  have hγd : ∀ b, 2 * P.γ b ≤ d := fun b => by have := (hB.γ_range b).2; linarith
  have hPSD : ∀ n v, 0 ≤ v ⬝ᵥ (P.jetInfo K x σ0sq n *ᵥ v) := P.jetInfo_psd K x σ0sq hσ
  -- the LPR degree and the exponent `a = 1 − d/(2β)`
  obtain ⟨mL, hmd, hβm, ham⟩ := exists_lpr_degree (d := d) hβ
  set a : ℝ := 1 - (d : ℝ) / (2 * β) with ha_def
  have hda : (d : ℝ) / (2 * β) < 1 := by rw [div_lt_one (by linarith)]; exact hβ
  have ha1 : a < 1 := by have : 0 < (d : ℝ) / (2 * β) := by positivity
                         simp only [a]; linarith
  have ha0 : 0 ≤ a := by simp only [a]; linarith
  have hda' : (d : ℝ) / (1 - a) = P.s := by
    rw [← h2β]; simp only [a]; rw [sub_sub_cancel]; field_simp
  -- `ρ_n = M_n = max(1, log n)`
  obtain ⟨hρ1, hρ, hρlog⟩ := rhoLog_props
  set ρ : ℕ → ℝ := fun n => max 1 (Real.log n) with hρdef
  have hA' : 0 < A * Vd d := mul_pos hA (Vd_pos hd0)
  refine gd_thm_lower_loss (P.jetInfo K x σ0sq) J (Lp ℝ 2 (volume : Measure E)) (d := P.s) (A' := A * Vd d)
    hs0 hA' hXinf (a := fun _ => 0) (a' := fun m => 1 / ((m : ℝ) + 2)) tendsto_const_nhds
    (tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)) hX ?_
  intro m j η hη hη1
  -- the taper `χ_j`, its cube and `K₂ ⊆ D°`
  obtain ⟨a0, L, hL, hcube⟩ := TaperChristoffel.exists_cube_of_isBounded (hχ j).compact.isCompact.isBounded
  have hsupp : Function.support (χ j) ⊆ cube a0 L := (subset_tsupport _).trans hcube
  obtain ⟨δ, hδ, hδD⟩ := (hχ j).compact.isCompact.exists_cthickening_subset_open isOpen_interior (hχD j)
  set K₂ := Metric.cthickening δ (tsupport (χ j))
  have hK₂c : IsCompact K₂ :=
    Metric.isCompact_of_isClosed_isBounded Metric.isClosed_cthickening
      (hχ j).compact.isCompact.isBounded.cthickening
  have hK₂i : tsupport (χ j) ⊆ interior K₂ := fun y hy =>
    interior_maximal (Metric.thickening_subset_cthickening δ _) Metric.isOpen_thickening
      (Metric.self_subset_thickening hδ _ hy)
  obtain ⟨oh, hoh, hfb⟩ := hdes K₂ hK₂c hδD
  set h : ℕ → ℝ := fun n => max (fillDist K₂ (x n)) (((n : ℝ) + 1) ^ (-(2 : ℝ))) with hh_def
  have hh : ∀ n, 0 < h n := fun n => lt_max_of_lt_right (by positivity)
  have hhb : ∀ᶠ n in atTop, h n ≤ (n : ℝ) ^ (-(1 / (d : ℝ)) + oh n) := by
    filter_upwards [hfb, hoh.eventually (eventually_ge_nhds (by norm_num : (-1 : ℝ) < 0)),
      eventually_ge_atTop 1] with n hn hon hn1
    refine max_le hn ?_
    have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    have e1 : (-(2 : ℝ)) ≤ -(1 / (d : ℝ)) + oh n := by
      have : 1 / (d : ℝ) ≤ 1 := by rw [div_le_one hdR]; exact_mod_cast hd
      linarith
    calc ((n : ℝ) + 1) ^ (-(2 : ℝ)) ≤ (n : ℝ) ^ (-(2 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by norm_num)
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hn1' e1
  have hlog := log_inv_ge_of_fill hh hhb
  have hh0 := tendsto_zero_of_log_bound hd0 hh hoh hlog
  have hfill : ∀ᶠ n in atTop, ∀ y ∈ K₂, ∃ i, dist ((P.cov K x fun _ _ => 1).x n i) y ≤ h n := by
    filter_upwards [hKn] with n hn y hy
    obtain ⟨i, hi⟩ := exists_dist_le_fillDist hK₂c.isBounded hn (x n) y hy
    exact ⟨i, hi.trans (le_max_left _ _)⟩
  -- the noise frequency `K'_n = M_n⁻¹h_n^{-d/(2β)} = h'_n^{-(1-a)}`, `h'_n = M_n^{2β/d}h_n`
  have hM0 : ∀ n, 0 < ρ n := fun n => lt_of_lt_of_le one_pos (hρ1 n)
  set h' : ℕ → ℝ := fun n => ρ n ^ (2 * β / d) * h n with hh'_def
  have hh' : ∀ n, 0 < h' n := fun n => mul_pos (Real.rpow_pos_of_pos (hM0 n) _) (hh n)
  set Kp : ℕ → ℝ := fun n => (ρ n)⁻¹ * h n ^ (-((d : ℝ) / (2 * β))) with hKp_def
  have hKpEq : ∀ n, Kp n = h' n ^ (-(1 - a)) := fun n =>
    (noiseFreq_design hd0 hβ0 (hM0 n) hh hoh hlog).2.1 n
  obtain ⟨oh', hoh', hdes'⟩ := design_Mn hd0 hβ0 hh hoh hlog
  have hr0 : 0 ≤ √d * (2 * Real.pi / L) := by positivity
  obtain ⟨-, -, -, hKpT, -, -⟩ := design_inputs (r := √d * (2 * Real.pi / L)) hd0 ha1 hh' hKpEq hoh' hdes' hρ1 hρ
    hρlog
  have hKp_le : ∀ᶠ n in atTop, Kp n ≤ h n ^ (-(1 - closeExp d mL)) := by
    filter_upwards [hh0.eventually (eventually_le_nhds one_pos)] with n hn1
    have hx1 : h n ^ (-((d : ℝ) / (2 * β))) ≤ h n ^ (-(1 - closeExp d mL)) :=
      Real.rpow_le_rpow_of_exponent_ge (hh n) hn1 (by linarith)
    have hp : 0 ≤ h n ^ (-((d : ℝ) / (2 * β))) := (Real.rpow_pos_of_pos (hh n) _).le
    have : (ρ n)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (hρ1 n)
    calc Kp n ≤ 1 * h n ^ (-((d : ℝ) / (2 * β))) := mul_le_mul_of_nonneg_right this hp
      _ ≤ _ := by rw [one_mul]; exact hx1
  -- the noisy Construction 2
  obtain ⟨k, e, he, Wh', ε', εU, CN, hε', hεU0, hεU, hCN, hC2⟩ :=
    constr2HypCN_concrete_S51 (P.cov K x fun _ _ => 1) hd P.c0_pos hC0 hβ hflo hfup heven (hχ j) (hne j) (h1 j) a0 hL
      hsupp hK₂i mL hmd hβm s P.γ P.γ_nonneg hγd P.Cℓ_nonneg hsenv hsm hseven hC₀p hx h hh hh0 hfill
      (P.DrE fun _ _ => 1) ρ hdri hDs Kp hKp_le (hKpT.eventually_ge_atTop 0)
  -- `ε_N → 0`
  set εN : ℕ → ℝ := fun n => Real.sqrt (CN * h n ^ d * (1 + Kp n) ^ (2 * β)) with hεN_def
  have hεN0 : Tendsto εN atTop (𝓝 0) := by
    have hb : Tendsto (fun n => Real.sqrt (CN * (2 ^ (2 * β) * ρ n ^ (-(2 * β))))) atTop (𝓝 0) := by
      have h0 : Tendsto (fun n => ρ n ^ (-(2 * β))) atTop (𝓝 0) :=
        (tendsto_rpow_neg_atTop (by positivity)).comp hρ
      have := ((h0.const_mul (2 ^ (2 * β))).const_mul CN).sqrt
      simpa using this
    refine squeeze_zero' (Eventually.of_forall fun n => Real.sqrt_nonneg _) ?_ hb
    filter_upwards [hKpT.eventually_ge_atTop 1] with n hn
    refine Real.sqrt_le_sqrt ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (noiseFreq_epsN hβ0 (hM0 n) (hh n) hn) hCN
  -- the trace link at the loss `1/(m+2)`
  obtain ⟨Cb, Cc, c₁N, hCb, hCc, hc₁N, hTL⟩ := P.noisy_traceLinkHyp K x σ0sq hσ P.γ C₀ hf hslow (hχ j) (hne j) a0
    hL hsupp (B := 1) (h1 j) (aτ := 2 * β + (d : ℝ) / 2) le_rfl Cs (fun S v => henv S v)
  obtain ⟨c₁, hc₁, C', hC', cb, hcb, hLSI⟩ := lowerStepInputs_of_boundary hd0 J hB hA (C₀ := C₀) hCc hCb
  set τ : ℝ → ℝ := fun R => tauR (angFT (cplx (χ j))) (2 * β + (d : ℝ) / 2) R with hτ_def
  have hm2 : (0 : ℝ) < (m : ℝ) + 2 := by positivity
  set Q : ℝ := c₁N * Real.sqrt σ0sq + 2 * σ0sq + 1
  have hQ : 1 ≤ Q := by have := Real.sqrt_nonneg σ0sq; simp only [Q]; nlinarith
  set εb : ℝ := 1 / (((m : ℝ) + 2) * Q)
  have hεb0 : 0 < εb := by positivity
  have hεb1 : εb ≤ 1 := by
    rw [div_le_one (by positivity)]; nlinarith
  have hloss : c₁N * (Real.sqrt σ0sq * εb) + 2 * (Real.sqrt σ0sq * εb) ^ 2 ≤ 1 / ((m : ℝ) + 2) := by
    have hs2 : Real.sqrt σ0sq ^ 2 = σ0sq := Real.sq_sqrt hσ.le
    have hεsq : εb ^ 2 ≤ εb := by nlinarith
    have e : c₁N * (Real.sqrt σ0sq * εb) + 2 * (Real.sqrt σ0sq * εb) ^ 2 =
        c₁N * Real.sqrt σ0sq * εb + 2 * σ0sq * εb ^ 2 := by rw [mul_pow, hs2]; ring
    have h1' : c₁N * Real.sqrt σ0sq * εb + 2 * σ0sq * εb ^ 2 ≤ Q * εb := by
      have : 2 * σ0sq * εb ^ 2 ≤ 2 * σ0sq * εb := mul_le_mul_of_nonneg_left hεsq (by positivity)
      simp only [Q]; nlinarith
    have h2' : Q * εb = 1 / ((m : ℝ) + 2) := by simp only [εb]; field_simp
    linarith
  have hm1 : 1 / ((m : ℝ) + 2) < 1 := by rw [div_lt_one hm2]; linarith
  have hεNb : ∀ᶠ n in atTop, εN n ≤ εb := hεN0.eventually (eventually_le_nhds hεb0)
  have hXj : X j ≤ (∫ y, χ j y ^ 2) / ((2 * Real.pi) ^ d * 1 ^ 2) / 2 := by
    rw [one_pow, mul_one, div_div, mul_comm]; exact hXχ j
  refine ⟨c₁, hc₁, (q : ℝ), Nat.cast_nonneg q, fun R => C' * max (2 * Vd d) cb⁻¹ * τ R ^ 2,
    fun R => C' * R ^ 2 * (2 * d * (volume : Measure E).real (ball 0 1)), fun R => ?_, ?_, fun R hR => ?_⟩
  · have : 0 ≤ max (2 * Vd d) cb⁻¹ := le_max_of_le_right (inv_nonneg.2 hcb.le)
    positivity
  · have h0 : Tendsto (fun R => τ R ^ 2) atTop (𝓝 0) := by
      simpa using (tauR_taper_tendsto (hχ j) (2 * β + (d : ℝ) / 2)).pow 2
    simpa [mul_assoc] using h0.const_mul (C' * max (2 * Vd d) cb⁻¹)
  · have hTL' := hTL k e he Wh' Kp ρ ε' εU εN hC2 hεU0 hεU (fun n => Real.sqrt_nonneg _) hρ εb hεNb
      (lt_of_le_of_lt hloss hm1) R η (X j) (by linarith) hη hη1 (hX0 j) hXj J
    have hTL2 := traceLinkHyp_mono hPSD (hX0 j) hloss hm1 hTL'
    have H := hLSI (P.jetInfo K x σ0sq) a (1 / ((m : ℝ) + 2)) (X j) η R (τ R) (√d * (2 * Real.pi / L)) h' Kp ρ ε'
      oh' ha1 hm1 (hX0 j) hr0 hh' hKpEq hoh' hdes' hρ1 hρ hρlog hε' hPSD hTL2
    have H2 := lowerStepInputs_rescale hdR ha0 ha1 hm1 (hX0 j) (Nat.cast_nonneg q) hPSD H
    rw [hda'] at H2
    exact H2

end MLEJets.Bridge.P1ScoreFamily
end

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false
namespace MLEJets.Bridge.P1ScoreFamily
open Filter Topology MeasureTheory Matrix Metric Set GaussianLean GaussianLean.Skeleton GaussianLean.R1
  GaussianLean.Taper MLEJets.Part1Lower
variable {q r d : ℕ} (P : P1ScoreFamily q (P2Vec r) d) (K : ℕ → ℕ)
  (x : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (σ0sq : ℝ)
local notation "E" => EuclideanSpace ℝ (Fin d)

set_option maxHeartbeats 2000000 in
/-- **`prop:nlboundary`, `σ_ε²` known, on `ass:design` designs**: for `D` bounded with `|∂D| = 0`, `|D̄| > 0`, and
`n` distinct points in `D` satisfying `ass:design`, `I_{n,JJ}/log n → κ_Jd/(2β)` and
`I^{eff,jet}_{n,J}/log n → κ_Jd/(2β)` (`κ_J = |D̄|A|S^{d-1}|/(2d(2π)^d)`, `|S^{d-1}| = V_d`, `2β = s`). -/
theorem noisy_jet_sharp_design_S51 (hσ : 0 < σ0sq) (hd : 1 ≤ d) (J : Fin q) {A : ℝ}
    (hB : BoundaryScoreAss d q J (fun b ω => P.Dℓ P.θ0 P.η0 ω (Pi.single b 1)) P.γ A) (hA : 0 < A)
    (hslow : SlowVar fun ω : E => Real.exp (P.ℓ P.θ0 P.η0 ω))
    (hx : True) {D : Set E} (hD : Bornology.IsBounded D) (hfr : volume (frontier D) = 0)
    (hvol : 0 < (volume (closure D)).toReal) (hKn : ∀ n, K n = n) (hxD : ∀ n j, x n j ∈ D)
    (hdes : AssDesign D x) :
    Tendsto (fun n : ℕ => P.rawInfo K x σ0sq n J.castSucc J.castSucc / Real.log n) atTop
        (𝓝 ((volume (closure D)).toReal * A * Vd d / (2 * d * (2 * Real.pi) ^ d) * (d / P.s))) ∧
      Tendsto (fun n : ℕ => P2effInfo (P.jetInfo K x σ0sq n) J / Real.log n) atTop
        (𝓝 ((volume (closure D)).toReal * A * Vd d / (2 * d * (2 * Real.pi) ^ d) * (d / P.s))) := by
  have hd0 : 0 < d := hd
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd0
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  have hs0 : 0 < P.s := by have := P.s_gt; linarith
  set V := (volume (closure D)).toReal with hV
  set c : ℝ := 2 * (2 * Real.pi) ^ d with hc
  have hc0 : 0 < c := by positivity
  set Xinf := V / c with hXinf
  have hXinf0 : 0 < Xinf := by positivity
  -- the tapers (as `gd_cor_universal_P1_concrete`)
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
  have hKn' : ∀ᶠ n in atTop, 0 < K n := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [hKn n]; omega
  have hlow := P.noisy_jet_lower_design_S51 K x σ0sq hσ hd J hB hA hslow hx hdes hKn' hXinf0 hX hX0 χ hχ hne h1 hts hXχ
  -- the upper bound (`noisy_info_JJ_upper`, from the two-sided limit)
  have hlim : ∀ η > 0, ∃ R : ℝ, ∀ ω : E, R ≤ ‖ω‖ → ‖ω‖ ^ d * P.Dℓ P.θ0 P.η0 ω (Pi.single J 1) ^ 2 ≤ A + η :=
    fun η hη => by
      obtain ⟨R, hR⟩ := hB.limJ η hη
      exact ⟨R, fun ω hω => by have := (abs_le.1 (hR ω hω)).2; linarith⟩
  have hup := P.noisy_info_JJ_upper K x σ0sq hσ J hA.le hlim hslow hD hvol hxD
  set κ := V * A * Vd d / (2 * d * (2 * Real.pi) ^ d) * (d / P.s) with hκ
  have hκe : Xinf * (A * Vd d) / P.s = κ := by
    simp only [hκ, hXinf, hc]; field_simp
  have hκ0 : 0 < κ := by rw [← hκe]; have := Vd_pos hd0; positivity
  have hL : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hupε : ∀ ε > 0, ∀ᶠ n : ℕ in atTop, P.rawInfo K x σ0sq n J.castSucc J.castSucc ≤ (κ + ε) * Real.log n :=
    fun ε hε => by
      obtain ⟨N, hN⟩ := hup ε hε
      filter_upwards [eventually_ge_atTop N] with n hn
      have := hN n (by rw [hKn]; exact hn)
      rwa [hKn] at this
  have hloε : ∀ ε > 0, ∀ᶠ n : ℕ in atTop, (1 - ε) * (κ * Real.log n) ≤ P2effInfo (P.jetInfo K x σ0sq n) J :=
    fun ε hε => (hlow ε hε).mono fun n hn => by rw [← hκe]; exact hn.2
  refine ⟨tendsto_ratio_of_bounds hκ0 hL hloε (fun n => P.jet_effInfo_le_diag K x σ0sq hσ J n) hupε,
    tendsto_ratio_of_bounds hκ0 hL hloε (fun n => le_rfl) fun ε hε => ?_⟩
  filter_upwards [hupε ε hε] with n hn
  exact (P.jet_effInfo_le_diag K x σ0sq hσ J n).trans hn

end MLEJets.Bridge.P1ScoreFamily
end
