import MLEJets.W.NlBetaAffLan
import MLEJets.Bridge.K2r.NlBetaMaternAff
import MLEJets.Bridge.K2r.W_NlBetaAffI24

/-! Generated (version 51m): the theorems of `W/NlBetaAffLan.lean` used by
`thm:part2`(c), restated (names `…_K2r`) with two sets, `D` (bounded, holds the locations) and `D₂` (nonempty interior,
carries the fill-distance condition), and WITHOUT distinct locations: the injectivity hypothesis is replaced by
`(hx : True)` (it was only used for the whitening of the separated LPR sub-design in `constr2_mixed_concrete(_pow)`,
whose injectivity follows from the separation). Proofs as in the originals. -/
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false
namespace MLEJets.NlBetaW
open MLEJets.NlBeta
open MeasureTheory Filter Topology Set GaussianLean GaussianLean.Skeleton MLEJets.Bridge GaussianLean.L2Compression
variable {d : ℕ} {r : ℕ} (a : P2Vec r → ℝ) {βm β0 : ℝ} (ha : ∀ η, 0 < a η) (hdm : (d : ℝ) < 2 * βm)
  (hmβ : βm < β0) (Wq : WPar βm β0) (τ0 : ℝ) (η0 : P2Vec r)

/-- **`LocalM` of the concrete representation, natural norming, no integral inputs.** -/
theorem affRep_localM_nat_K2r (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ)
    (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (hL : ∀ n, L n = Lsc β0 (K n))
    {D D₂ : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hDi : (interior D₂).Nonempty)
    (hxD : ∀ n j, xd n j ∈ D)
    (hx : True) (A : P2Atoms (2 + 1) r K) (hK : Tendsto K atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D₂, ∃ i, dist (xd n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ)))) :
    ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).noisyRepM L K xd
      ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq)
      ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ_pos L K xd σ0sq) σ0sq hσ
      (affDrE a η0 L ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) σ0sq)
      (affD2rE a η0 L ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) σ0sq)
      (fun n b z => (linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq n b *
        affEnv a η0 L σ0sq (affEps ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq)
          ((2 * β0 - d) / 16)) n b z)).LocalM := by
  set P := linkNlBeta a Wq.data ha hdm hmβ τ0 η0
  obtain ⟨-, hlog⟩ := linkNlBeta_natΔ_orders_K2r a Wq.data ha hdm hmβ τ0 η0 hd L K xd σ0sq hσ hL hD hDi hxD
    hx A hK hfill
  have hnz := P.natΔ_noise L K xd σ0sq hσ hd hD hxD A hK
  have hβ0 : 0 < β0 := by
    have : (0 : ℝ) < d := by exact_mod_cast hd
    linarith
  have hNT : Tendsto (fun n => noiseFreq β0 (K n)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity)).comp (tendsto_natCast_atTop_atTop.comp hK)
  have hlogT : ∀ᶠ n in atTop, 1 ≤ Real.log (noiseFreq β0 (K n)) :=
    (Real.tendsto_log_atTop.comp hNT).eventually_ge_atTop 1
  have hΔj : ∀ j : Fin 2, Tendsto (fun n => P.natΔ L K xd σ0sq n (Fin.castSucc j)) atTop (𝓝 0) := by
    intro j
    refine squeeze_zero' (Eventually.of_forall fun n => (P.natΔ_pos L K xd σ0sq n _).le) ?_ (hlog j)
    filter_upwards [hlogT] with n hn
    have := P.natΔ_pos L K xd σ0sq n (Fin.castSucc j)
    nlinarith
  have hΔL : Tendsto (fun n => P.natΔ L K xd σ0sq n 1 * L n) atTop (𝓝 0) := by
    have h := hlog 1
    simp_rw [hL, Lsc]
    exact h
  obtain ⟨hI2, hI4⟩ := affFamily_nat_hI2_hI4_K2r a ha hdm hmβ Wq τ0 η0 hd L K xd σ0sq hσ hL hD hDi hxD hx A hK hfill
  have hdlt : (d : ℝ) < 2 * β0 := by have := P.dim_lt; simpa [P, linkNlBeta] using this
  exact affRep_localM_of_orders a ha hdm hmβ Wq τ0 η0 L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq)
    σ0sq hσ hD hxD (εb := (2 * β0 - d) / 16) (by linarith) hΔj hΔL (Cn := 4 * σ0sq ^ 2) hnz
    (fun C₀ hC₀ n b k hk => affFieldEnv_pow_integrable a ha hdm hmβ Wq τ0 η0 L K σ0sq hσ _
      (fun n => le_min (Real.sqrt_nonneg _) (by linarith)) (fun n => min_le_right _ _) C₀ hC₀ n b k hk) hI2 hI4

end MLEJets.NlBetaW
end

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false
namespace MLEJets.NlBetaW
open MLEJets.NlBeta
open MeasureTheory Filter Topology Set GaussianLean GaussianLean.Skeleton MLEJets.Bridge GaussianLean.L2Compression
variable {d : ℕ} {r : ℕ} (a : P2Vec r → ℝ) {βm β0 : ℝ} (ha : ∀ η, 0 < a η) (hdm : (d : ℝ) < 2 * βm)
  (hmβ : βm < β0) (Wq : WPar βm β0) (τ0 : ℝ) (η0 : P2Vec r)

/-- **`LocalM` of `C.l2Rep`** (radius `|ω| ⊕ 0`, the representation of `lan_of_l2Rep_L4`), natural norming. -/
theorem affL2Rep_localM_nat_K2r (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ)
    (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (hL : ∀ n, L n = Lsc β0 (K n))
    {D D₂ : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hDi : (interior D₂).Nonempty)
    (hxD : ∀ n j, xd n j ∈ D)
    (hx : True) (A : P2Atoms (2 + 1) r K) (hK : Tendsto K atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D₂, ∃ i, dist (xd n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ)))) :
    (((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).noisyCov L K xd
      ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq)
      ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ_pos L K xd σ0sq) σ0sq hσ).l2Rep
      ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).noisyBase L K xd
        ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq)
        ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ_pos L K xd σ0sq) σ0sq hσ)
      (affDrE a η0 L ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) σ0sq)
      (affD2rE a η0 L ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) σ0sq)
      (fun n b z => (linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq n b *
        affEnv a η0 L σ0sq (affEps ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq)
          ((2 * β0 - d) / 16)) n b z)).LocalM := by
  set P := linkNlBeta a Wq.data ha hdm hmβ τ0 η0
  obtain ⟨hF2, ⟨h0, h2, h4, hsup⟩, hE⟩ :=
    affRep_localM_nat_K2r a ha hdm hmβ Wq τ0 η0 hd L K xd σ0sq hσ hL hD hDi hxD hx A hK hfill
  have hnz := (P.natΔ_noise L K xd σ0sq hσ hd hD hxD A hK).2
  refine ⟨hF2, ⟨h0, h2, h4, fun b A' ε hε => ?_⟩, hE⟩
  have hlim : Tendsto (fun n => P.natΔ L K xd σ0sq n (Fin.last 2) * (Real.exp 1 / σ0sq)) atTop (𝓝 0) := by
    simpa using hnz.mul_const (Real.exp 1 / σ0sq)
  filter_upwards [hsup b A' ε hε, hlim.eventually (gt_mem_nhds hε)] with n hn hn2 z hz
  cases z with
  | inl p => exact hn (Sum.inl p) hz
  | inr j =>
    show P.natΔ L K xd σ0sq n b * affNoiseEnv σ0sq b ≤ ε
    unfold affNoiseEnv
    split_ifs with hb
    · subst hb; exact hn2.le
    · simp [hε.le]

end MLEJets.NlBetaW
end

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false
namespace MLEJets.NlBetaW
open MLEJets.NlBeta
open MeasureTheory Filter Topology Set GaussianLean GaussianLean.Skeleton MLEJets.Bridge GaussianLean.L2Compression
variable {d : ℕ} {r : ℕ} (a : P2Vec r → ℝ) {βm β0 : ℝ} (ha : ∀ η, 0 < a η) (hdm : (d : ℝ) < 2 * βm)
  (hmβ : βm < β0) (Wq : WPar βm β0) (τ0 : ℝ) (η0 : P2Vec r)

/-- **LAN at `η₀` for the affine-link Matérn model with noise, natural norming** (`thm:part2`(b) LAN part with
unknown smoothness): `lan_of_l2Rep_L4` with `Dr0` (`aff_Dr0`), `∂f ∈ L¹` (`aff_dF_meas_int`), `LocalM`
(`affL2Rep_localM_nat`) and `RegL4` (`affL2Rep_regL4`). No `L²` input. -/
theorem affFamily_lan_nat_K2r (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ)
    (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (hL : ∀ n, L n = Lsc β0 (K n))
    {D D₂ : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hDi : (interior D₂).Nonempty)
    (hxD : ∀ n j, xd n j ∈ D)
    (hx : True) (A : P2Atoms (2 + 1) r K) (hK : Tendsto K atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D₂, ∃ i, dist (xd n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ)))) :
    (((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).noisyCov L K xd
      ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq)
      ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ_pos L K xd σ0sq) σ0sq hσ).toModel A).LAN
      (((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).noisyCov L K xd
        ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq)
        ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ_pos L K xd σ0sq) σ0sq hσ).toModel A).η0 := by
  set P := linkNlBeta a Wq.data ha hdm hmβ τ0 η0
  have hdlt : (d : ℝ) < 2 * β0 := by have := P.dim_lt; simpa [P, linkNlBeta] using this
  obtain ⟨hdmF, hdiF⟩ := aff_dF_meas_int a ha hdm hmβ Wq τ0 η0 L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq)
    σ0sq hσ
  exact P2CovData.lan_of_l2Rep_L4 A (P.noisyBase L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ)
    _ _ _ (aff_Dr0 a ha hdm hmβ Wq τ0 η0 L K xd _ _ σ0sq hσ) hdmF hdiF
    (affL2Rep_localM_nat_K2r a ha hdm hmβ Wq τ0 η0 hd L K xd σ0sq hσ hL hD hDi hxD hx A hK hfill)
    (affL2Rep_regL4 a ha hdm hmβ Wq τ0 η0 L K xd _ _ σ0sq hσ hD hxD (by linarith) le_rfl)

end MLEJets.NlBetaW
end
