import MLEJets.NlBetaInfoEps
import MLEJets.Bridge.P2L2LocalAtoms

/-!
# `prop:nlbeta`(b): `HypNlBetaLocal` for the Matérn family, from the `L²` local forms

Paper: `supp/part2.tex`, proof of `prop:nlbeta`(b) (verification of `sec:lk-hyp` in centred coordinates). The smoothness
score has a log envelope, so the bounded route (`localM_of_bounds`, `lan_of_l2Rep_localM`) does not apply; the
log-envelope route is `L2Rep.localM_of_logBounds` ((V3) `Δ⁴∫m⁴Π → 0` and the local sup in place of `Δ sup m → 0`),
`P2CovData.lan_of_l2Rep_L4` and `P2GaussCovData.hypNlBetaLocal_of_l2`.

* `NlBetaFamily.natΔ_noise`: with the natural norming, `Δₙₑ²Kₙ ≤ 4σ₀⁴` eventually and `Δₙₑ → 0` (the noise clause of
  (F4), from `nlbeta_noise_lower`);
* **`nlbeta_hypNlBetaLocal_maternFamily_nat`**: the named hypothesis `HypNlBetaLocal` of `P2_prop_nlbeta_ab` for the
  Matérn noisy model with the natural norming, whose local atoms are read on an `L²` representation `R` based at
  `η₀`, from `R.LocalM`, (F5) of `R` and the non-local atoms of (c) on `H`. The eigenvalues of `Γₙ` come from
  `ass:infoeps` (`nlbeta_hypNlBetaInfo_maternFamily_nat`), the noise clause from `natΔ_noise`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBeta

open MeasureTheory Filter Topology Set Metric Matrix GaussianLean Module GaussianLean.Skeleton MLEJets.Bridge

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

namespace NlBetaFamily

variable {q r : ℕ} (P : NlBetaFamily q r d)
variable (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (σ0sq : ℝ)

/-- **The noise clause of (F4) for the natural norming**: `Δₙₑ²Kₙ ≤ 4σ₀⁴` eventually and `Δₙₑ → 0`
(`I_{n,ee} ≥ Kₙ/(4σ₀⁴)`, `nlbeta_noise_lower`, and `Δₙₑ²I_{n,ee} = 1`). -/
theorem natΔ_noise (hσ : 0 < σ0sq) (hd : 1 ≤ d) {Dset : Set E} (hD : Bornology.IsBounded Dset) (hxD : ∀ n j, xd n j ∈ Dset)
    (A : P2Atoms (q + 1) r K) (hK : Tendsto K atTop atTop) :
    (∀ᶠ n in atTop, P.natΔ L K xd σ0sq n (Fin.last q) ^ 2 * (K n : ℝ) ≤ 4 * σ0sq ^ 2) ∧
      Tendsto (fun n => P.natΔ L K xd σ0sq n (Fin.last q)) atTop (𝓝 0) := by
  have hlow := P.nlbeta_noise_lower L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ hd hD hxD A hK
  have hev : ∀ᶠ n in atTop, P.natΔ L K xd σ0sq n (Fin.last q) ^ 2 * (K n : ℝ) ≤ 4 * σ0sq ^ 2 := by
    filter_upwards [hlow, hK.eventually_ge_atTop 1] with n hn hk
    rw [P.noisy_info_eq_raw L K xd _ _ σ0sq hσ A n] at hn
    change 1 / (4 * σ0sq ^ 2) * (K n : ℝ) ≤ _ at hn
    have hK1 : (1 : ℝ) ≤ K n := by exact_mod_cast hk
    have hpos : 0 < P.rawInfo L K xd σ0sq n (Fin.last q) (Fin.last q) :=
      lt_of_lt_of_le (by positivity) hn
    have h1 := P.natΔ_sq_mul L K xd σ0sq hpos
    have hΔ2 : 0 ≤ P.natΔ L K xd σ0sq n (Fin.last q) ^ 2 := sq_nonneg _
    have := mul_le_mul_of_nonneg_left hn hΔ2
    rw [h1] at this
    have h4 : (0 : ℝ) < 4 * σ0sq ^ 2 := by positivity
    have e : P.natΔ L K xd σ0sq n (Fin.last q) ^ 2 * (1 / (4 * σ0sq ^ 2) * (K n : ℝ)) =
        P.natΔ L K xd σ0sq n (Fin.last q) ^ 2 * (K n : ℝ) / (4 * σ0sq ^ 2) := by ring
    rw [e, div_le_iff₀ h4, one_mul] at this
    exact this
  refine ⟨hev, ?_⟩
  -- `Δₙₑ ≤ √(4σ₀⁴/Kₙ) → 0`
  have hKr : Tendsto (fun n => (K n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hK
  have hb : Tendsto (fun n => Real.sqrt (4 * σ0sq ^ 2 / (K n : ℝ))) atTop (𝓝 0) := by
    have := (hKr.const_div_atTop (4 * σ0sq ^ 2)).sqrt
    simpa using this
  refine squeeze_zero' (Eventually.of_forall fun n => (P.natΔ_pos L K xd σ0sq n _).le) ?_ hb
  filter_upwards [hev, hK.eventually_ge_atTop 1] with n hn hk
  have hK0 : (0 : ℝ) < K n := by exact_mod_cast (show 0 < K n by omega)
  rw [← Real.sqrt_sq (P.natΔ_pos L K xd σ0sq n (Fin.last q)).le]
  exact Real.sqrt_le_sqrt (by rw [le_div_iff₀ hK0]; exact hn)

end NlBetaFamily

section Matern

variable {r : ℕ} (a : P2Vec r → ℝ) (βm β0 : ℝ) (ha : ∀ η, 0 < a η) (hdm : (d : ℝ) < 2 * βm) (hmβ : βm < β0)
  (τ0 : ℝ) (η0 : P2Vec r)

open GaussianLean.Taper in
/-- **`HypNlBetaLocal` for the Matérn family** (`prop:nlbeta`(b), the named hypothesis of `P2_prop_nlbeta_ab`), with
the natural norming, `nobs = Kₙ`, on the model whose local atoms are read on an `L²` representation `R` based at
`η₀`. Inputs: the hypotheses of `nlbeta_hypNlBetaInfo_maternFamily_nat` (fill-distance design, `Kₙ ≥ c_Kn`, envelopes
`O(N_n^d)`), `R.LocalM` (log envelopes allowed: `L2Rep.localM_of_logBounds`), (F5) of `R`, and on `H` the non-local
atoms of (c) of `A`. -/
theorem nlbeta_hypNlBetaLocal_maternFamily_nat (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → E)
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (hL : ∀ n, L n = Lsc β0 (K n))
    {D : Set E} (hD : Bornology.IsBounded D) (hDi : (interior D).Nonempty) (hxD : ∀ n j, xd n j ∈ D)
    (hx : ∀ n, Function.Injective (xd n)) (A : P2Atoms (2 + 1) r K) (hK : Tendsto K atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D, ∃ i, dist (xd n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))))
    {cK : ℝ} (hcK : 0 < cK) (hKn : ∀ᶠ n : ℕ in atTop, cK * (n : ℝ) ≤ (K n : ℝ))
    {X : Type*} [MeasurableSpace X] (R : L2Rep (2 + 1) (P2Vec r) K X) (dl : ℕ) {C₀ : ℝ}
    (hη : R.η₀ = η0) (hLoc : R.LocalM) (h5 : R.HF5 C₀ dl)
    (H : Set (P2Vec r))
    (hH : ∀ η ∈ H, (∃ c1 C1 : ℝ, 0 < c1 ∧ ∀ᶠ n in atTop, c1 ≤ A.specLo n 0 η ∧ A.specHi n 0 η ≤ C1) ∧
      (∀ᶠ n in atTop, ∀ η' ∈ segment ℝ η0 η, A.nuis1 n 0 η') ∧ A.baseB η)
    (Ds : P2Design (((maternNlBeta a βm β0 ha hdm hmβ τ0 η0).noisyCov L K xd
      ((maternNlBeta a βm β0 ha hdm hmβ τ0 η0).natΔ L K xd σ0sq)
      ((maternNlBeta a βm β0 ha hdm hmβ τ0 η0).natΔ_pos L K xd σ0sq) σ0sq hσ).toModel (A.withL2Local R dl)))
    {Cm : ℝ} (hCm : 0 < Cm)
    (hmenv : ∀ᶠ n in atTop, ∀ j : Fin 2, Ds.menv n (Fin.castSucc j) ≤ Cm * noiseFreq β0 (K n) ^ d) :
    Ds.HypNlBetaLocal (fun n => (K n : ℝ)) H := by
  intro hb hdes
  obtain ⟨-, c, Cc, hc, hev⟩ := nlbeta_hypNlBetaInfo_maternFamily_nat a βm β0 ha hdm hmβ τ0 η0 hd L K xd σ0sq hσ hL
    hD hDi hxD hx (A.withL2Local R dl) hK hfill hcK hKn Ds hCm hmenv hb hdes
  have hnz := (maternNlBeta a βm β0 ha hdm hmβ τ0 η0).natΔ_noise L K xd σ0sq hσ hd hD hxD A hK
  exact P2GaussCovData.hypNlBetaLocal_of_l2 (D := ((maternNlBeta a βm β0 ha hdm hmβ τ0 η0).noisyCov L K xd
    ((maternNlBeta a βm β0 ha hdm hmβ τ0 η0).natΔ L K xd σ0sq)
    ((maternNlBeta a βm β0 ha hdm hmβ τ0 η0).natΔ_pos L K xd σ0sq) σ0sq hσ).toGauss) A hη hLoc h5 (fun n => (K n : ℝ)) hc
    (hev.mono fun n hn => hn.2.2) (Cn := 4 * σ0sq ^ 2) (fun e he => by
      have he' : e = Fin.last 2 := (Option.some.inj he).symm
      subst he'
      exact hnz) H hH Ds hb hdes

end Matern

end MLEJets.NlBeta
