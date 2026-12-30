import MLEJets.NlMassPaper
import MLEJets.RatesPaper
import MLEJets.LowerShells
import MLEJets.Bridge.P2NoisyMinimax

/-!
# `thm:part2`(a)(i) at the boundary order: `I_{n,JJ} ≤ κ_J (d/(2β)) log n (1 + o(1))` on every design

Paper: `sections/part2.tex`, `thm:part2`(a)(i) ("at most `κ_J (d/(2β)) log n {1+o(1)}` about a term of the boundary
order"), and its proof in `supp/part2.tex` (Section `sec:nuggetgeneral`): `I_{n,aa} ≤ ½∫s_a²k^ε_Tf` (`gd-lem:bessel`(c)),
`k^ε_Tf ≤ (1+ε)|D|(2π)^{-d}` for `|ω| ≥ ρ` and `k^ε_Tf ≤ C₀` (`eq:tr-noisyk`), and the mass `μ^ε_T(ℝ^d) ≤ CN_n^d`
(`lem:nlmass`), `N_n = n^{1/(2β)}`.

* `noisy_design_rate_eq` (general, any design of `m` points in a bounded `D`, repeated locations allowed): with
  `s² ≤ A|ω|^{-d}` beyond `ρ₀`, every `K' > |D̄|(2π)^{-d}A|B₁|·d/(2β)` has `N` with
  `∫ s² dμ^ε_T ≤ K' log m` for `m ≥ N`. Route: the bathtub bound `design_rate_eq` (`gd-cor:rates`(c), measure form)
  applied to `k = k^ε_Tf ≤ k_{T'}f` (`gramDensEps_le_christDens`) of mass `≤ C m^{d/(2β)}` (`lem_nlmass_paper`), the
  frequencies below `ρ₀` absorbed by `k^ε_Tf ≤ C₀` (`christDens_le`).
* **`noisy_info_JJ_upper`** (on the family's noisy model, every design in `D`): if `limsup |ω|^d s_J² ≤ A`, then for
  every `ε > 0`, eventually in `K_n`, `I_{n,JJ} ≤ (κ_J d/(2β) + ε) log K_n` with
  `κ_J = |D̄|A|S^{d-1}|/(2d(2π)^d)` (`|S^{d-1}| = d|B₁| = Vd d`) and `2β = s`.
* **`noisy_mse_boundary_paper`**: the (a)(i) MSE statement in the local minimax form on quasi-uniform designs: the
  worst-case local MSE bound of `noisy_mse_paper` for `θ_J`, together with `Δₙ,J² = I_{n,JJ}⁻¹ ≥
  {(κ_J d/(2β) + ε) log K_n}⁻¹` eventually.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlMass

open MeasureTheory Set Module Metric Filter GaussianLean GaussianLean.Christoffel MLEJets.Partials19c
open scoped ENNReal Real Classical

variable {d : ℕ} [Nontrivial (Freq d)]

/-- **The boundary-order rate for the noisy spectral measure, every design** (`gd-cor:rates`(c) with noise):
`∫ s² dμ^ε_T ≤ K' log m` for every `K' > |D̄|(2π)^{-d}A|B₁|·d/(2β)`, all large `m` and all `m` locations in `D`. -/
theorem noisy_design_rate_eq {D : Set (Freq d)} (hD : Bornology.IsBounded D)
    (hvol : 0 < (volume (closure D)).toReal) {CF M : ℝ} (hCF : 0 ≤ CF) {β Cf σ2 : ℝ} (hσ : 0 < σ2)
    (hβ : (finrank ℝ (Freq d) : ℝ) < 2 * β) {f : Freq d → ℝ} (hpos : ∀ x, 0 < f x) (heven : ∀ ω, f (-ω) = f ω)
    (hfm : Measurable f) (hfi : Integrable f) (hratio : ∀ ω ζ, f ω ≤ CF * (1 + ‖ζ‖) ^ M * f (ω - ζ))
    (hslow : ∀ R η : ℝ, 0 < η → ∃ ρ : ℝ, ∀ ω, ρ ≤ ‖ω‖ → ∀ ζ, ‖ζ‖ ≤ R → f ω ≤ (1 + η) * f (ω - ζ))
    (hdecay : ∀ ω, f ω ≤ Cf * (1 + ‖ω‖) ^ (-(2 * β)))
    {s : Freq d → ℝ} (hsm : Measurable s) {A ρ₀ : ℝ} (hA : 0 ≤ A) (hρ₀ : 1 ≤ ρ₀)
    (hs : ∀ ω : Freq d, ρ₀ ≤ ‖ω‖ → s ω ^ 2 ≤ A * ‖ω‖ ^ (-(finrank ℝ (Freq d) : ℝ)))
    (hlow : ∫⁻ ω in {ω : Freq d | ‖ω‖ < ρ₀}, ENNReal.ofReal (s ω ^ 2) ≠ ∞) (K' : ℝ)
    (hK' : (volume (closure D)).toReal / (2 * π) ^ finrank ℝ (Freq d) * A * volume.real (ball (0 : Freq d) 1) *
      ((finrank ℝ (Freq d) : ℝ) / (2 * β)) < K') :
    ∃ N : ℕ, ∀ {m : ℕ} (x : Fin m → Freq d), N ≤ m → (∀ j, x j ∈ D) →
      ∫⁻ ω, ENNReal.ofReal (s ω ^ 2) ∂(volume.withDensity fun ω => ENNReal.ofReal (gramDensEps volume x f σ2 ω)) ≤
        ENNReal.ofReal (K' * Real.log m) := by
  set dd := finrank ℝ (Freq d)
  have hdd : (0 : ℝ) < dd := Nat.cast_pos.2 finrank_pos
  set δ : ℝ := (dd : ℝ) / (2 * β) with hδ
  have hβ0 : 0 < β := by linarith
  have hδ0 : 0 < δ := by positivity
  set c0 := (volume (closure D)).toReal / (2 * π) ^ dd * A * volume.real (ball (0 : Freq d) 1)
  have hc0 : 0 ≤ c0 := by have := ball_real_pos (V := Freq d); positivity
  set K'' := (c0 + K' / δ) / 2
  have hc0K : c0 < K' / δ := by rw [lt_div_iff₀ hδ0]; linarith
  have hK1 : c0 < K'' := by simp only [K'']; linarith
  have hK2 : K'' * δ < K' := by
    have : K'' < K' / δ := by simp only [K'']; linarith
    rwa [lt_div_iff₀ hδ0] at this
  have hs' : ∀ ω : Freq d, ρ₀ ≤ ‖ω‖ → s ω ^ 2 ≤ A * ‖ω‖ ^ (-2 * ((dd : ℝ) / 2)) := by
    intro ω hω; rw [show -2 * ((dd : ℝ) / 2) = -(dd : ℝ) by ring]; exact hs ω hω
  obtain ⟨N₁, hN₁⟩ := design_rate_eq hD hvol CF M hCF f hpos hfm hratio hslow hA (measurable_sqAbove hsm ρ₀)
    (fun ω hω => by
      have := sqAbove_le hA hs' ω hω
      rwa [show -2 * ((dd : ℝ) / 2) = -(dd : ℝ) by ring] at this)
    (sqAbove_low hρ₀) K'' hK1
  obtain ⟨Cm, hCm, hmass⟩ := lem_nlmass_paper hD CF M hCF (Cf := Cf) hσ hβ
  obtain ⟨C₀, hC₀, hch⟩ := christDens_le hD CF M hCF
  set vB := volume.real (ball (0 : Freq d) 1)
  set Bm := max (Cm * nlmassK dd vB β 0 * vB) 1
  have hBm1 : 1 ≤ Bm := le_max_right _ _
  have hBm0 : 0 < Bm := by linarith
  set S := {ω : Freq d | ‖ω‖ < ρ₀}
  have hS : MeasurableSet S := measurableSet_lt measurable_norm measurable_const
  set L := ∫⁻ ω in S, ENNReal.ofReal (s ω ^ 2)
  have hlog : Tendsto (fun m : ℕ => Real.log m) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hev1 : ∀ᶠ m : ℕ in atTop, N₁ ≤ Bm * (m : ℝ) ^ δ :=
    (((tendsto_rpow_atTop hδ0).comp tendsto_natCast_atTop_atTop).const_mul_atTop hBm0).eventually_ge_atTop N₁
  have hev2 : ∀ᶠ m : ℕ in atTop, K'' * Real.log Bm + C₀ * L.toReal ≤ (K' - K'' * δ) * Real.log m :=
    (hlog.const_mul_atTop (by linarith)).eventually_ge_atTop _
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hev1.and (hev2.and (eventually_ge_atTop 1)))
  refine ⟨N, fun {m} x hm hxD => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hN m hm
  set T := Finset.univ.image x
  have hT : ∀ t ∈ T, t ∈ D := fun t ht => by
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 ht; exact hxD j
  set k := fun ω => ENNReal.ofReal (gramDensEps volume x f σ2 ω)
  have hkm : Measurable k := ENNReal.measurable_ofReal.comp (measurable_gramDensEps x hfm σ2)
  have hkc : ∀ ω, k ω ≤ christDens f T ω := fun ω =>
    gramDensEps_le_christDens x hfi (fun ω => (hpos ω).le) heven hσ ω
  have hk0 : ∀ ω, k ω ≤ ENNReal.ofReal C₀ := fun ω => (hkc ω).trans (hch f hpos hfm hratio T hT ω)
  -- the mass
  obtain ⟨hm1, hm2, -⟩ := hmass f hpos heven hfm hfi hratio hdecay x hxD h3
  have hmpow : (((m : ℕ) : ℝ) ^ (2 * β)⁻¹) ^ dd = (m : ℝ) ^ δ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
    congr 1; simp only [δ]; field_simp
  have hmass' : ∫⁻ ω, k ω ≤ ENNReal.ofReal (Bm * (m : ℝ) ^ δ) := by
    rw [hm1]
    refine ENNReal.ofReal_le_ofReal (hm2.trans ?_)
    rw [hmpow]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  have hhigh := hN₁ (Bm * (m : ℝ) ^ δ) h1 T hT k hkm hkc hmass'
  -- the low frequencies
  set G := fun ω => ENNReal.ofReal (s ω ^ 2)
  have hGm : Measurable G := ENNReal.measurable_ofReal.comp (hsm.pow_const 2)
  have hcompl : Sᶜ = {ω : Freq d | ρ₀ ≤ ‖ω‖} := by ext ω; simp [S]
  have hsplit : G = S.indicator G + sqAbove ρ₀ s := by
    funext ω; simp only [Pi.add_apply, sqAbove, ← hcompl]; exact (Set.indicator_self_add_compl_apply S G ω).symm
  have hlowb : ∫⁻ ω, S.indicator G ω ∂(volume.withDensity k) ≤ ENNReal.ofReal C₀ * L := by
    refine (lintegral_withDensity_le_lintegral_mul volume hkm _).trans ?_
    calc ∫⁻ ω, (k * S.indicator G) ω ≤ ∫⁻ ω, ENNReal.ofReal C₀ * S.indicator G ω :=
          lintegral_mono fun ω => by simp only [Pi.mul_apply]; gcongr; exact hk0 ω
      _ = ENNReal.ofReal C₀ * L := by rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_indicator hS]
  have hsum : ∫⁻ ω, G ω ∂(volume.withDensity k) =
      ∫⁻ ω, S.indicator G ω ∂(volume.withDensity k) + ∫⁻ ω, sqAbove ρ₀ s ω ∂(volume.withDensity k) := by
    conv_lhs => rw [hsplit]
    exact lintegral_add_left (hGm.indicator hS) _
  have hlogpos : 0 ≤ Real.log (Bm * (m : ℝ) ^ δ) :=
    Real.log_nonneg (one_le_mul_of_one_le_of_one_le hBm1
      (Real.one_le_rpow (by exact_mod_cast h3) hδ0.le))
  have hK''0 : 0 ≤ K'' := hc0.trans hK1.le
  have hlogeq : Real.log (Bm * (m : ℝ) ^ δ) = Real.log Bm + δ * Real.log m := by
    rw [Real.log_mul hBm0.ne' (by positivity), Real.log_rpow (by exact_mod_cast h3)]
  calc ∫⁻ ω, G ω ∂(volume.withDensity k)
      ≤ ENNReal.ofReal C₀ * L + ENNReal.ofReal (K'' * Real.log (Bm * (m : ℝ) ^ δ)) := by
        rw [hsum]; exact add_le_add hlowb hhigh
    _ = ENNReal.ofReal (C₀ * L.toReal + K'' * Real.log (Bm * (m : ℝ) ^ δ)) := by
        rw [ENNReal.ofReal_add (by positivity) (mul_nonneg hK''0 hlogpos), ENNReal.ofReal_mul hC₀,
          ENNReal.ofReal_toReal hlow]
    _ ≤ ENNReal.ofReal (K' * Real.log m) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [hlogeq]
        nlinarith

end MLEJets.NlMass

namespace MLEJets.Bridge.P1ScoreFamily

open Filter Topology MeasureTheory Matrix Metric Set Module GaussianLean GaussianLean.Skeleton GaussianLean.R1
  GaussianLean.Taper MLEJets.Part1Lower
open scoped ENNReal

variable {q r d : ℕ} (P : P1ScoreFamily q (P2Vec r) d) (K : ℕ → ℕ)
  (x : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (σ0sq : ℝ)

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- With the unit norming, the noisy symbol of a jet coordinate is the score `∂_{θ_J}ℓ` at the truth. -/
lemma noisyNlMassHyp_symbol_one (hσ : 0 < σ0sq) {D : Set E} (hD : Bornology.IsBounded D) (hxD : ∀ n j, x n j ∈ D)
    (n : ℕ) (J : Fin q) (ω : E) :
    (P.noisyNlMassHyp K x (fun _ _ => 1) (fun _ _ => one_pos) σ0sq hσ hD hxD).symbol n (Fin.castSucc J) ω =
      P.Dℓ P.θ0 P.η0 ω (Pi.single J 1) := by
  show (1 : ℝ)⁻¹ * P.noisyDF (fun _ _ => 1) n P.η0 (Fin.castSucc J) ω / Real.exp (P.ℓ P.θ0 P.η0 ω) = _
  simp only [noisyDF, Fin.castSucc_ne_last, dite_false, Fin.castPred_castSucc, inv_one, one_mul]
  rw [show jetΔ (fun _ _ => (1 : ℝ)) = fun (_ : ℕ) (_ : Fin q) => (1 : ℝ) from rfl, DrE_one_zero]
  have := Real.exp_pos (P.ℓ P.θ0 P.η0 ω)
  field_simp

/-- **`thm:part2`(a)(i) at the boundary order, every design** (on the family's noisy model; `2β = s`): if
`limsup_{|ω|→∞} |ω|^d s_J(ω)² ≤ A` for the score `s_J = ∂_{θ_J}ℓ` at the truth and `log f` varies slowly, then for
every `ε > 0` there is `N` with `I_{n,JJ} ≤ (κ_J d/(2β) + ε) log K_n` whenever `K_n ≥ N`, for **every** design of
`K_n` locations in `D` (repeats allowed), `κ_J = |D̄|A|S^{d-1}|/(2d(2π)^d)`. -/
theorem noisy_info_JJ_upper (hσ : 0 < σ0sq) [Nontrivial E] (J : Fin q) {A : ℝ} (hA : 0 ≤ A)
    (hlim : ∀ η > 0, ∃ R : ℝ, ∀ ω : E, R ≤ ‖ω‖ → ‖ω‖ ^ d * P.Dℓ P.θ0 P.η0 ω (Pi.single J 1) ^ 2 ≤ A + η)
    (hslow : SlowVar fun ω : E => Real.exp (P.ℓ P.θ0 P.η0 ω))
    {D : Set E} (hD : Bornology.IsBounded D) (hvol : 0 < (volume (closure D)).toReal) (hxD : ∀ n j, x n j ∈ D) :
    ∀ ε > 0, ∃ N : ℕ, ∀ n, N ≤ K n → P.rawInfo K x σ0sq n (Fin.castSucc J) (Fin.castSucc J) ≤
      ((volume (closure D)).toReal * A * Vd d / (2 * d * (2 * Real.pi) ^ d) * (d / P.s) + ε) *
        Real.log (K n) := by
  intro ε hε
  have hfr : finrank ℝ E = d := finrank_euclideanSpace_fin
  have hd : 0 < d := by have := (finrank_pos (R := ℝ) (M := E)); rwa [hfr] at this
  have hdR : (0 : ℝ) < d := Nat.cast_pos.2 hd
  have hsP : 0 < P.s := by have := P.s_gt; linarith
  set vB := volume.real (ball (0 : E) 1)
  have hvB : 0 < vB := GaussianLean.Christoffel.ball_real_pos
  set δ : ℝ := (d : ℝ) / P.s
  have hδ : 0 < δ := by positivity
  set κδ := (volume (closure D)).toReal * A * Vd d / (2 * d * (2 * Real.pi) ^ d) * δ
  set c1 := (volume (closure D)).toReal / (2 * Real.pi) ^ d * vB * δ
  have hc1 : 0 ≤ c1 := by positivity
  set η := ε / (c1 + 1)
  have hη : 0 < η := by positivity
  have hηc : c1 * η < 2 * ε := by
    have : c1 * η ≤ ε := by
      simp only [η]; rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
    linarith
  have hκ : (volume (closure D)).toReal / (2 * Real.pi) ^ d * (A + η) * vB * ((d : ℝ) / (2 * (P.s / 2))) =
      2 * κδ + c1 * η := by
    simp only [κδ, c1, δ, Vd, vB]
    rw [show 2 * (P.s / 2) = P.s by ring]
    field_simp
  obtain ⟨R, hR⟩ := hlim η hη
  set ρ₀ := max R 1
  have hs : ∀ ω : E, ρ₀ ≤ ‖ω‖ →
      P.Dℓ P.θ0 P.η0 ω (Pi.single J 1) ^ 2 ≤ (A + η) * ‖ω‖ ^ (-(finrank ℝ E : ℝ)) := by
    intro ω hω
    rw [hfr]
    have h1 : 0 < ‖ω‖ := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hω)
    have h2 := hR ω ((le_max_left _ _).trans hω)
    have hp : 0 < ‖ω‖ ^ d := pow_pos h1 d
    rw [Real.rpow_neg h1.le, Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ hp]
    linarith
  have hsym : ∀ n ω, (P.noisyNlMassHyp K x (fun _ _ => 1) (fun _ _ => one_pos) σ0sq hσ hD hxD).symbol n
      (Fin.castSucc J) ω = P.Dℓ P.θ0 P.η0 ω (Pi.single J 1) := fun n ω =>
    P.noisyNlMassHyp_symbol_one K x σ0sq hσ hD hxD n J ω
  have hsm : Measurable fun ω : E => P.Dℓ P.θ0 P.η0 ω (Pi.single J 1) := by
    have h := (P.noisyNlMassHyp K x (fun _ _ => 1) (fun _ _ => one_pos) σ0sq hσ hD hxD).symbol_meas 0
      (Fin.castSucc J)
    have e : (P.noisyNlMassHyp K x (fun _ _ => 1) (fun _ _ => one_pos) σ0sq hσ hD hxD).symbol 0 (Fin.castSucc J) =
        fun ω : E => P.Dℓ P.θ0 P.η0 ω (Pi.single J 1) := funext fun ω => hsym 0 ω
    rwa [e] at h
  have hCℓ : ∀ ω : E, P.Dℓ P.θ0 P.η0 ω (Pi.single J 1) ^ 2 ≤ P.Cℓ ^ 2 := by
    intro ω
    have h1 := P.Dℓ_le_wP J ω
    have hw : wP (P.γ J) ω ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg ω]) (by linarith [P.γ_nonneg J])
    have hw0 : 0 ≤ wP (P.γ J) ω := by unfold wP; positivity
    have hC0 := P.Cℓ_nonneg
    have : |P.Dℓ P.θ0 P.η0 ω (Pi.single J 1)| ≤ P.Cℓ :=
      h1.trans (by nlinarith)
    nlinarith [abs_nonneg (P.Dℓ P.θ0 P.η0 ω (Pi.single J 1)), sq_abs (P.Dℓ P.θ0 P.η0 ω (Pi.single J 1))]
  have hlow : ∫⁻ ω in {ω : E | ‖ω‖ < ρ₀}, ENNReal.ofReal (P.Dℓ P.θ0 P.η0 ω (Pi.single J 1) ^ 2) ≠ ∞ := by
    have hS : {ω : E | ‖ω‖ < ρ₀} = ball 0 ρ₀ := by ext ω; simp
    refine ne_of_lt (lt_of_le_of_lt (setLIntegral_mono' (measurableSet_lt measurable_norm measurable_const)
      (fun ω _ => ENNReal.ofReal_le_ofReal (hCℓ ω))) ?_)
    rw [setLIntegral_const, hS]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top
  set f0 : E → ℝ := fun ω => Real.exp (P.ℓ P.θ0 P.η0 ω)
  have hfi : Integrable f0 := P.integrable_exp P.θ0 P.η0
  have hfm : Measurable f0 := Real.measurable_exp.comp (P.meas _ _)
  have hslow' : ∀ R' η' : ℝ, 0 < η' → ∃ ρ : ℝ, ∀ ω : E, ρ ≤ ‖ω‖ → ∀ ζ : E, ‖ζ‖ ≤ R' →
      f0 ω ≤ (1 + η') * f0 (ω - ζ) := by
    intro R' η' hη'
    obtain ⟨ρ, hρ⟩ := hslow R' η' hη'
    exact ⟨ρ, fun ω hω ζ hζ => by
      have := hρ ω (-ζ) hω (by rwa [norm_neg]); rwa [← sub_eq_add_neg] at this⟩
  have hK' : (volume (closure D)).toReal / (2 * Real.pi) ^ finrank ℝ E * (A + η) * vB *
      ((finrank ℝ E : ℝ) / (2 * (P.s / 2))) < 2 * (κδ + ε) := by
    rw [hfr, hκ]; linarith
  have hdim : (finrank ℝ E : ℝ) < 2 * (P.s / 2) := by rw [hfr]; linarith [P.s_gt]
  obtain ⟨N, hN⟩ := MLEJets.NlMass.noisy_design_rate_eq hD hvol (div_nonneg P.C0_pos.le P.c0_pos.le)
    (Cf := P.C0) hσ hdim (fun ω => Real.exp_pos _) (fun ω => by show Real.exp _ = Real.exp _; rw [P.even]) hfm hfi
    P.ratio0 hslow' (fun ω => by rw [show -(2 * (P.s / 2)) = -P.s by ring]; exact P.hi ω) hsm
    (by linarith) (le_max_right R 1) hs hlow (2 * (κδ + ε)) hK'
  refine ⟨max N 1, fun n hn => ?_⟩
  have hn1 : 1 ≤ K n := (le_max_right _ _).trans hn
  have hI := P2CovData.info_jet_le_integral (P2Atoms.triv (q + 1) r K)
    (P.noisyNlMassHyp K x (fun _ _ => 1) (fun _ _ => one_pos) σ0sq hσ hD hxD) n (Fin.castSucc_ne_last J)
  rw [P.noisy_info_eq K x σ0sq hσ (fun _ _ => 1) (fun _ _ => one_pos) (P2Atoms.triv (q + 1) r K) n] at hI
  refine hI.trans ?_
  set k := fun ω => gramDensEps volume (x n) f0 σ0sq ω
  have hk0 : ∀ ω, 0 ≤ k ω := gramDensEps_nonneg (μ := volume) (x n) (fun ω => (Real.exp_pos _).le) hfi hσ
  have hkm : Measurable k := measurable_gramDensEps (x n) hfm σ0sq
  have hb := hN (x n) ((le_max_left _ _).trans hn) (hxD n)
  have hlogn : 0 ≤ Real.log (K n) := Real.log_nonneg (by exact_mod_cast hn1)
  have hKpos : 0 ≤ 2 * (κδ + ε) := by
    have : 0 ≤ κδ := by
      simp only [κδ, Vd]; have := ENNReal.toReal_nonneg (a := volume (closure D)); positivity
    linarith
  have heq : (fun ω => (P.noisyNlMassHyp K x (fun _ _ => 1) (fun _ _ => one_pos) σ0sq hσ hD hxD).symbol n
      (Fin.castSucc J) ω ^ 2 * gramDensEps volume (x n) f0 σ0sq ω) =
      fun ω => P.Dℓ P.θ0 P.η0 ω (Pi.single J 1) ^ 2 * k ω := by
    funext ω; rw [hsym]
  change (∫ ω, (P.noisyNlMassHyp K x (fun _ _ => 1) (fun _ _ => one_pos) σ0sq hσ hD hxD).symbol n
      (Fin.castSucc J) ω ^ 2 * gramDensEps volume (x n) f0 σ0sq ω) / 2 ≤ _
  rw [heq, integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun ω => mul_nonneg (sq_nonneg _) (hk0 ω))
    ((hsm.pow_const 2).mul hkm).aestronglyMeasurable]
  have hkm' : Measurable fun ω => ENNReal.ofReal (k ω) := ENNReal.measurable_ofReal.comp hkm
  have hGm' : Measurable fun ω => ENNReal.ofReal (P.Dℓ P.θ0 P.η0 ω (Pi.single J 1) ^ 2) :=
    ENNReal.measurable_ofReal.comp (hsm.pow_const 2)
  have hlw : ∫⁻ ω, ENNReal.ofReal (P.Dℓ P.θ0 P.η0 ω (Pi.single J 1) ^ 2 * k ω) =
      ∫⁻ ω, ENNReal.ofReal (P.Dℓ P.θ0 P.η0 ω (Pi.single J 1) ^ 2)
        ∂(volume.withDensity fun ω => ENNReal.ofReal (k ω)) := by
    rw [lintegral_withDensity_eq_lintegral_mul volume hkm' hGm']
    refine lintegral_congr fun ω => ?_
    simp only [Pi.mul_apply]
    rw [ENNReal.ofReal_mul (sq_nonneg _), mul_comm]
  rw [hlw]
  have ht := ENNReal.toReal_le_of_le_ofReal (mul_nonneg hKpos hlogn) hb
  have e2 : (2 * (κδ + ε) * Real.log (K n)) / 2 = (κδ + ε) * Real.log (K n) := by ring
  calc _ ≤ (2 * (κδ + ε) * Real.log (K n)) / 2 := by gcongr
    _ = _ := e2

/-- **`thm:part2`(a)(i), the MSE statement at the boundary order, in local minimax form, on quasi-uniform designs**
(hypotheses of `noisy_lan_paper`, plus `limsup |ω|^d s_J² ≤ A` and `|D̄| > 0`). With the norming
`Δₙ = diag(Iₙ)^{-1/2}`: (1) every estimator `T_k` of the local parameter `Δₙ⁻¹(ϑ - ϑ₀)` has worst-case local MSE in
the coordinate `θ_J` asymptotically at least `1` (`noisy_mse_paper`), i.e. the MSE of `θ̂_J` is at least `Δₙ,J²`;
(2) for every `ε > 0`, eventually `Δₙ,J² = I_{n,JJ}⁻¹ ≥ {(κ_J d/(2β) + ε) log K_n}⁻¹` (`noisy_info_JJ_upper`).
Together: the MSE of `θ̂_J` is at least `2β/(dκ_J log n)(1 + o(1))`, uniformly near the truth. -/
theorem noisy_mse_boundary_paper (hσ : 0 < σ0sq) (hU : P.U ∈ 𝓝 P.θ0) (hd : 1 ≤ d) (hγd : ∀ j, 2 * P.γ j ≤ d)
    (hslow : SlowVar fun ω : E => Real.exp (P.ℓ P.θ0 P.η0 ω))
    (hdiff : ∀ b, Differentiable ℝ fun ω : E => P.Dℓ P.θ0 P.η0 ω (Pi.single b 1))
    (hgrad : ∃ Cg : ℝ, ∀ b (ω : E),
      ‖fderiv ℝ (fun ω : E => P.Dℓ P.θ0 P.η0 ω (Pi.single b 1)) ω‖ ≤ Cg * wP (P.γ b + 1) ω)
    (hbl : ∃ cb > 0, ∀ᶠ K' : ℝ in atTop, ∀ b, cb * ∫ ω in (closedAnnulus 1 K' : Set E), (1 + ‖ω‖) ^ (-(2 * P.γ b)) ≤
      ∫ ω in (closedAnnulus 1 K' : Set E), P.Dℓ P.θ0 P.η0 ω (Pi.single b 1) ^ 2)
    (hgr : ∃ lam > 0, ∀ᶠ K' : ℝ in atTop, ∀ vj : Fin q → ℝ,
      lam * ∑ b, vj b ^ 2 * ∫ ω in (closedAnnulus 1 K' : Set E), P.Dℓ P.θ0 P.η0 ω (Pi.single b 1) ^ 2 ≤
        ∫ ω in (closedAnnulus 1 K' : Set E), (∑ b, vj b * P.Dℓ P.θ0 P.η0 ω (Pi.single b 1)) ^ 2)
    {D : Set E} (hDi : (interior D).Nonempty) (hx : ∀ n, Function.Injective (x n))
    (hK : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D, ∃ i, dist (x n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))))
    (hD : Bornology.IsBounded D) (hxD : ∀ n j, x n j ∈ D)
    (J : Fin q) {A : ℝ} (hA : 0 ≤ A)
    (hlim : ∀ η > 0, ∃ R : ℝ, ∀ ω : E, R ≤ ‖ω‖ → ‖ω‖ ^ d * P.Dℓ P.θ0 P.η0 ω (Pi.single J 1) ^ 2 ≤ A + η)
    (hvol : 0 < (volume (closure D)).toReal) :
    let C := P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ
    (∀ (φ : ℕ → ℕ) (Γ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ), StrictMono φ →
      Tendsto (fun k => C.covData.info (φ k) C.covData.η₀) atTop (𝓝 Γ) → Γ.PosDef →
      ∀ T : ∀ k, EuclideanSpace ℝ (Fin (K (φ k))) → Fin (q + 1) → ℝ,
        (∀ k, AEMeasurable (T k) (C.covData.toExper.P (φ k) 0 C.covData.η₀)) →
        (1 : ℝ≥0∞) ≤ ⨆ I : Finset (EuclideanSpace ℝ (Fin (q + 1))),
          liminf (fun k => I.sup fun h => ∫⁻ ω, ENNReal.ofReal ((T k ω (Fin.castSucc J) - h.ofLp (Fin.castSucc J)) ^ 2)
            ∂(C.covData.toExper.P (φ k) h.ofLp C.covData.η₀)) atTop) ∧
    ∀ ε > 0, ∀ᶠ n in atTop,
      (((volume (closure D)).toReal * A * Vd d / (2 * d * (2 * Real.pi) ^ d) * (d / P.s) + ε) *
        Real.log (K n))⁻¹ ≤ C.Δ n (Fin.castSucc J) ^ 2 := by
  intro C
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  refine ⟨fun φ Γ hφ hΓ hpd T hT => P.noisy_mse_paper K x σ0sq hσ hU hd hγd hslow hdiff hgrad hbl hgr hDi hx hK
    hfill hD hxD φ Γ hφ hΓ hpd T hT (Fin.castSucc J), fun ε hε => ?_⟩
  obtain ⟨-, -, hnat⟩ := P.noisy_lamMinimax_paper K x σ0sq hσ hU hd hγd hslow hdiff hgrad hbl hgr hDi hx hK
    hfill hD hxD
  obtain ⟨N, hN⟩ := P.noisy_info_JJ_upper K x σ0sq hσ J hA hlim hslow hD hvol hxD ε hε
  have hKN : ∀ᶠ n in atTop, N ≤ K n := by
    filter_upwards [hK.eventually_ge_atTop (N : ℝ)] with n hn
    exact_mod_cast hn
  filter_upwards [hnat, hKN] with n h hn
  have hΔa : C.Δ n (Fin.castSucc J) =
      (Real.sqrt (P.rawInfo K x σ0sq n (Fin.castSucc J) (Fin.castSucc J)))⁻¹ := h _
  have hpos : 0 < C.Δ n (Fin.castSucc J) := C.Δ_pos n _
  have hI : 0 < P.rawInfo K x σ0sq n (Fin.castSucc J) (Fin.castSucc J) := by
    by_contra hle
    rw [Real.sqrt_eq_zero'.2 (not_lt.1 hle), _root_.inv_zero] at hΔa
    linarith
  rw [hΔa, inv_pow, Real.sq_sqrt hI.le]
  exact inv_anti₀ hI (hN n hn)

end MLEJets.Bridge.P1ScoreFamily
