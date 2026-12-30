import MLEJets.NlBetaAffI24
import MLEJets.Bridge.P2L2LanLog

/-!
# `prop:nlbeta`(b): LAN for the affine-link Matérn family with noise, from `RegL4` (`lan_of_l2Rep_L4`)

Paper: `supp/part2.tex`, proof of `prop:nlbeta`(b) and `thm:part2`(b) (LAN part, unknown smoothness).
For the natural norming:

* **`affRep_localM_nat`**: `LocalM` of the concrete representation `noisyRepM … affDrE affD2rE (Δ·affEnv)`,
  no integral inputs (`affRep_localM_of_orders`, `affFieldEnv_pow_integrable`, `affFamily_nat_hI2_hI4`);
* **`affL2Rep_localM_nat`**: the same for `C.l2Rep` (radius `|ω| ⊕ 0`, the form of `lan_of_l2Rep_L4`); the
  noise envelopes `Δₑe/σ₀² → 0`;
* **`affL2Rep_regL4`**: `RegL4` (measurability; `M²Π, M⁴Π ∈ L¹` for every `n`, `noisyRepM_integrable_pow`);
* **`aff_Dr0`**: `affDrE` at `(0,η₀)` is the noisy symbol derivative `dSymb` (`b(β₀)=β₀`, `b'(β₀)=1`:
  `∂_τℓ = 1`, `∂_βℓ = −λ`, centred direction `Δ₁(e_β + 2Le_τ)`);
* **`affFamily_lan_nat`**: LAN at `η₀` for the affine-link noisy model, any atoms;
* **`affFamily_nlbeta_ab_nat`**: `ass:infoeps` and LAN (the conclusions of `P2_prop_nlbeta_ab` that do not involve
  `H`), with no `L²` input and no `P2LkMain`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBeta

open MeasureTheory Filter Topology Set GaussianLean GaussianLean.Skeleton MLEJets.Bridge GaussianLean.L2Compression

variable {d : ℕ} {r : ℕ} (a : P2Vec r → ℝ) {βm β0 : ℝ} (ha : ∀ η, 0 < a η) (hdm : (d : ℝ) < 2 * βm)
  (hmβ : βm < β0) (τ0 : ℝ) (η0 : P2Vec r)

/-- **`affDrE` at the base point is the noisy symbol derivative** (`Dr0` of `lan_of_l2Rep_L4`). -/
theorem aff_Dr0 (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (Δ : ℕ → Fin (2 + 1) → ℝ) (hΔ : ∀ n a, 0 < Δ n a) (σ0sq : ℝ) (hσ : 0 < σ0sq) :
    ∀ n (b : Fin (2 + 1)) z, affDrE a η0 L Δ σ0sq n 0
      ((linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).noisyCov L K xd Δ hΔ σ0sq hσ).η0 z (Pi.single b 1) =
      P2CovData.dSymb ((linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).noisyBase L K xd Δ hΔ σ0sq hσ) n b z := by
  intro n b z
  cases z with
  | inl p =>
    simp only [affDrE, Sum.elim_inl, P2CovData.dSymb]
    rw [linDr_apply, linGD_apply]
    simp only [linG]
    fin_cases b
    · simp [NlBetaFamily.noisyCov, NlBetaFamily.noisyDF, NlBetaFamily.noisyBase, NlBetaFamily.cdir, linkNlBeta,
        linkDEll_apply, uncentreCLM_apply, MLEJets.Bridge.P1ScoreFamily.jetΔ, NlBetaFamily.f0]
    · simp [NlBetaFamily.noisyCov, NlBetaFamily.noisyDF, NlBetaFamily.noisyBase, NlBetaFamily.cdir, linkNlBeta,
        linkDEll_apply, uncentreCLM_apply, MLEJets.Bridge.P1ScoreFamily.jetΔ, NlBetaFamily.f0, lamA,
        (affLinkData hmβ).D_self]
      ring
    · simp [NlBetaFamily.noisyCov, NlBetaFamily.noisyDF, NlBetaFamily.noisyBase]
  | inr j =>
    simp only [affDrE, Sum.elim_inr, P2CovData.dSymb]
    fin_cases b <;> simp [NlBetaFamily.noisyCov]

/-- `∂_{u_a}f` at the truth is measurable and integrable (`hdm`, `hdi` of `lan_of_l2Rep_L4`). -/
theorem aff_dF_meas_int (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (Δ : ℕ → Fin (2 + 1) → ℝ) (hΔ : ∀ n a, 0 < Δ n a) (σ0sq : ℝ) (hσ : 0 < σ0sq) :
    (∀ n b, Measurable (((linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).noisyCov L K xd Δ hΔ σ0sq hσ).dF n
      ((linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).noisyCov L K xd Δ hΔ σ0sq hσ).η0 b)) ∧
    (∀ n b, Integrable (((linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).noisyCov L K xd Δ hΔ σ0sq hσ).dF n
      ((linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).noisyCov L K xd Δ hΔ σ0sq hσ).η0 b)) := by
  set P := linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0
  refine ⟨fun n b => ?_, fun n b => ?_⟩
  · show Measurable (P.noisyDF L Δ n P.η0 b)
    unfold NlBetaFamily.noisyDF
    split_ifs
    · exact measurable_const
    · exact (P.measurable_Dℓ _ _ _).mul (Real.measurable_exp.comp (P.meas _ _))
  · show Integrable (P.noisyDF L Δ n P.η0 b)
    unfold NlBetaFamily.noisyDF
    split_ifs
    · exact integrable_zero _ _ _
    · exact P.integrable_Dℓ_mul_f0 _

/-- **`LocalM` of the concrete representation, natural norming, no integral inputs.** -/
theorem affRep_localM_nat (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ)
    (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (hL : ∀ n, L n = Lsc β0 (K n))
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hDi : (interior D).Nonempty)
    (hxD : ∀ n j, xd n j ∈ D)
    (hx : ∀ n, Function.Injective (xd n)) (A : P2Atoms (2 + 1) r K) (hK : Tendsto K atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D, ∃ i, dist (xd n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ)))) :
    ((linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).noisyRepM L K xd
      ((linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).natΔ L K xd σ0sq)
      ((linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).natΔ_pos L K xd σ0sq) σ0sq hσ
      (affDrE a η0 L ((linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) σ0sq)
      (affD2rE a η0 L ((linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) σ0sq)
      (fun n b z => (linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).natΔ L K xd σ0sq n b *
        affEnv a η0 L σ0sq (affEps ((linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).natΔ L K xd σ0sq)
          ((2 * β0 - d) / 16)) n b z)).LocalM := by
  set P := linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0
  obtain ⟨-, hlog⟩ := linkNlBeta_natΔ_orders a (affLinkData hmβ) ha hdm hmβ τ0 η0 hd L K xd σ0sq hσ hL hD hDi hxD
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
  obtain ⟨hI2, hI4⟩ := affFamily_nat_hI2_hI4 a ha hdm hmβ τ0 η0 hd L K xd σ0sq hσ hL hD hDi hxD hx A hK hfill
  have hdlt : (d : ℝ) < 2 * β0 := by have := P.dim_lt; simpa [P, linkNlBeta] using this
  exact affRep_localM_of_orders a ha hdm hmβ τ0 η0 L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq)
    σ0sq hσ hD hxD (εb := (2 * β0 - d) / 16) (by linarith) hΔj hΔL (Cn := 4 * σ0sq ^ 2) hnz
    (fun C₀ hC₀ n b k hk => affFieldEnv_pow_integrable a ha hdm hmβ τ0 η0 L K σ0sq hσ _
      (fun n => le_min (Real.sqrt_nonneg _) (by linarith)) (fun n => min_le_right _ _) C₀ hC₀ n b k hk) hI2 hI4

/-- **`LocalM` of `C.l2Rep`** (radius `|ω| ⊕ 0`, the representation of `lan_of_l2Rep_L4`), natural norming. -/
theorem affL2Rep_localM_nat (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ)
    (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (hL : ∀ n, L n = Lsc β0 (K n))
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hDi : (interior D).Nonempty)
    (hxD : ∀ n j, xd n j ∈ D)
    (hx : ∀ n, Function.Injective (xd n)) (A : P2Atoms (2 + 1) r K) (hK : Tendsto K atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D, ∃ i, dist (xd n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ)))) :
    (((linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).noisyCov L K xd
      ((linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).natΔ L K xd σ0sq)
      ((linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).natΔ_pos L K xd σ0sq) σ0sq hσ).l2Rep
      ((linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).noisyBase L K xd
        ((linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).natΔ L K xd σ0sq)
        ((linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).natΔ_pos L K xd σ0sq) σ0sq hσ)
      (affDrE a η0 L ((linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) σ0sq)
      (affD2rE a η0 L ((linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) σ0sq)
      (fun n b z => (linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).natΔ L K xd σ0sq n b *
        affEnv a η0 L σ0sq (affEps ((linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).natΔ L K xd σ0sq)
          ((2 * β0 - d) / 16)) n b z)).LocalM := by
  set P := linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0
  obtain ⟨hF2, ⟨h0, h2, h4, hsup⟩, hE⟩ :=
    affRep_localM_nat a ha hdm hmβ τ0 η0 hd L K xd σ0sq hσ hL hD hDi hxD hx A hK hfill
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

/-- **`RegL4` of `C.l2Rep`** for the affine-link representation (any norming, `0 ≤ εb ≤ (2β₀−d)/16`):
measurability, and `M²Π`, `M⁴Π ∈ L¹` for every `n`. -/
theorem affL2Rep_regL4 (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (Δ : ℕ → Fin (2 + 1) → ℝ) (hΔ : ∀ n a, 0 < Δ n a) (σ0sq : ℝ) (hσ : 0 < σ0sq)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hxD : ∀ n j, xd n j ∈ D)
    {εb : ℝ} (hεb0 : 0 ≤ εb) (hεb : εb ≤ (2 * β0 - d) / 16) :
    (((linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).noisyCov L K xd Δ hΔ σ0sq hσ).l2Rep
      ((linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).noisyBase L K xd Δ hΔ σ0sq hσ)
      (affDrE a η0 L Δ σ0sq) (affD2rE a η0 L Δ σ0sq)
      (fun n b z => Δ n b * affEnv a η0 L σ0sq (affEps Δ εb) n b z)).RegL4 := by
  set P := linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0
  have hε0 : ∀ n, 0 ≤ affEps Δ εb n := fun n => le_min (Real.sqrt_nonneg _) hεb0
  have hεle : ∀ n, affEps Δ εb n ≤ (2 * β0 - d) / 16 := fun n => (min_le_right _ _).trans hεb
  obtain ⟨C₀, hC₀, hpow⟩ := P.noisyRepM_integrable_pow L K xd Δ hΔ σ0sq hσ (affDrE a η0 L Δ σ0sq)
    (affD2rE a η0 L Δ σ0sq) (fun n b z => Δ n b * affEnv a η0 L σ0sq (affEps Δ εb) n b z) hD hxD
  have hnoise0 : ∀ b, 0 ≤ affNoiseEnv σ0sq b := fun b => by
    unfold affNoiseEnv; split_ifs
    · exact div_nonneg (Real.exp_pos _).le hσ.le
    · exact le_rfl
  have hint : ∀ n b (k : ℕ), k ≤ 4 → Integrable (fun z => (Δ n b * affEnv a η0 L σ0sq (affEps Δ εb) n b z) ^ k *
      chrW ((P.noisyRepM L K xd Δ hΔ σ0sq hσ (affDrE a η0 L Δ σ0sq) (affD2rE a η0 L Δ σ0sq)
        (fun n b z => Δ n b * affEnv a η0 L σ0sq (affEps Δ εb) n b z)).φ n) z)
      ((P.noisyRepM L K xd Δ hΔ σ0sq hσ (affDrE a η0 L Δ σ0sq) (affD2rE a η0 L Δ σ0sq)
        (fun n b z => Δ n b * affEnv a η0 L σ0sq (affEps Δ εb) n b z)).ν n) := fun n b k hk =>
    hpow n k (Δ n b) (affFieldEnv a η0 L (affEps Δ εb) n b) (affNoiseEnv σ0sq b)
      (measurable_affFieldEnv a η0 L _ n b) (affFieldEnv_nonneg a η0 L _ hε0 n b) (hnoise0 b)
      (affFieldEnv_pow_integrable a ha hdm hmβ τ0 η0 L K σ0sq hσ _ hε0 hεle C₀ hC₀ n b k hk)
  refine ⟨fun n u => ?_, fun n b => ?_, fun n b => ?_, Eventually.of_forall fun n b => ⟨hint n b 2 (by norm_num),
    hint n b 4 le_rfl⟩⟩
  · exact (Measurable.sumElim ((((Real.measurable_exp.comp (P.meas _ _)).comp measurable_fst).div
      (P.f0_meas.comp measurable_fst)).sub_const 1) measurable_const).aestronglyMeasurable
  · exact (measurable_affDr a η0 L Δ σ0sq n 0 P.η0 b).aestronglyMeasurable
  · exact ((measurable_affEnv a η0 L σ0sq _ n b).const_mul _).aestronglyMeasurable

/-- **LAN at `η₀` for the affine-link Matérn model with noise, natural norming** (`thm:part2`(b) LAN part with
unknown smoothness): `lan_of_l2Rep_L4` with `Dr0` (`aff_Dr0`), `∂f ∈ L¹` (`aff_dF_meas_int`), `LocalM`
(`affL2Rep_localM_nat`) and `RegL4` (`affL2Rep_regL4`). No `L²` input. -/
theorem affFamily_lan_nat (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ)
    (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (hL : ∀ n, L n = Lsc β0 (K n))
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hDi : (interior D).Nonempty)
    (hxD : ∀ n j, xd n j ∈ D)
    (hx : ∀ n, Function.Injective (xd n)) (A : P2Atoms (2 + 1) r K) (hK : Tendsto K atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D, ∃ i, dist (xd n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ)))) :
    (((linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).noisyCov L K xd
      ((linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).natΔ L K xd σ0sq)
      ((linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).natΔ_pos L K xd σ0sq) σ0sq hσ).toModel A).LAN
      (((linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).noisyCov L K xd
        ((linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).natΔ L K xd σ0sq)
        ((linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).natΔ_pos L K xd σ0sq) σ0sq hσ).toModel A).η0 := by
  set P := linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0
  have hdlt : (d : ℝ) < 2 * β0 := by have := P.dim_lt; simpa [P, linkNlBeta] using this
  obtain ⟨hdmF, hdiF⟩ := aff_dF_meas_int a ha hdm hmβ τ0 η0 L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq)
    σ0sq hσ
  exact P2CovData.lan_of_l2Rep_L4 A (P.noisyBase L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ)
    _ _ _ (aff_Dr0 a ha hdm hmβ τ0 η0 L K xd _ _ σ0sq hσ) hdmF hdiF
    (affL2Rep_localM_nat a ha hdm hmβ τ0 η0 hd L K xd σ0sq hσ hL hD hDi hxD hx A hK hfill)
    (affL2Rep_regL4 a ha hdm hmβ τ0 η0 L K xd _ _ σ0sq hσ hD hxD (by linarith) le_rfl)

/-- **`prop:nlbeta`(a),(b) for the affine-link Matérn family with noise, natural norming**: `ass:infoeps` in centred
coordinates and LAN at `η₀` — the conclusions of `P2_prop_nlbeta_ab` that do not involve the set `H` — with no
`L²` input and without `P2LkMain`. -/
theorem affFamily_nlbeta_ab_nat (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ)
    (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (hL : ∀ n, L n = Lsc β0 (K n))
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hDi : (interior D).Nonempty)
    (hxD : ∀ n j, xd n j ∈ D)
    (hx : ∀ n, Function.Injective (xd n)) (A : P2Atoms (2 + 1) r K) (hK : Tendsto K atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D, ∃ i, dist (xd n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))))
    {cK : ℝ} (hcK : 0 < cK) (hKn : ∀ᶠ n : ℕ in atTop, cK * (n : ℝ) ≤ (K n : ℝ))
    (Ds : P2Design (((linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).noisyCov L K xd
      ((linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).natΔ L K xd σ0sq)
      ((linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).natΔ_pos L K xd σ0sq) σ0sq hσ).toModel A))
    {Cm : ℝ} (hCm : 0 < Cm)
    (hmenv : ∀ᶠ n in atTop, ∀ j : Fin 2, Ds.menv n (Fin.castSucc j) ≤ Cm * noiseFreq β0 (K n) ^ d)
    (hb : Ds.nlbeta) (hdes : Ds.fill ∨ Ds.locregBeta) :
    Ds.InfoEps (Fin.last 2) ∧
    (((linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).noisyCov L K xd
      ((linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).natΔ L K xd σ0sq)
      ((linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).natΔ_pos L K xd σ0sq) σ0sq hσ).toModel A).LAN
      (((linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).noisyCov L K xd
        ((linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).natΔ L K xd σ0sq)
        ((linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).natΔ_pos L K xd σ0sq) σ0sq hσ).toModel A).η0 :=
  ⟨nlbeta_hypNlBetaInfo_linkFamily_nat a (affLinkData hmβ) ha hdm hmβ τ0 η0 hd L K xd σ0sq hσ hL hD hDi hxD hx A hK
      hfill hcK hKn Ds hCm hmenv hb hdes,
    affFamily_lan_nat a ha hdm hmβ τ0 η0 hd L K xd σ0sq hσ hL hD hDi hxD hx A hK hfill⟩

end MLEJets.NlBeta
