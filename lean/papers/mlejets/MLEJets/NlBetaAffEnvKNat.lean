import MLEJets.NlBetaAffEnvK
import MLEJets.NlBetaAffPartC

/-!
# `prop:nlbeta`(b) for the affine-link model with the enlarged envelope (natural norming)

Paper: `supp/part2.tex`, proof of `prop:nlbeta`(b) and of the near region in (c) (l. 594–613), `C₀ = 2`. The model
`affModelK s` is `affModelNat` with the local atoms read on `noisyRepM … (e^s·Δ·affEnv(κ))`, `κₙ = affKap`
(`= 8/L` eventually). The spectral, nuisance and base atoms are those of `affAtomsNat` (unchanged), so (F1) of
`NlBetaAffNearF1`, (N) (`affFamily_nuis`) and the non-local input `hH` (`affFamily_hH_nat`) carry over.

* `affKap_mul_log_le`: `κₙ log(1+N) ≤ 17` (`N ≥ 2`, `√Δ₁ log(1+N) ≤ 1`);
* **`affKap_nat_hI2_hI4`**: `hI2`, `hI4` for `κₙ` (copy of `affFamily_nat_hI2_hI4` through `affFieldEnv_momentsB`);
* **`affRepK_localM_nat`**: `LocalM` of the enlarged representation, natural norming, no integral inputs;
* **`affL2RepK_regL4`**: `RegL4` of `C.l2Rep` with the enlarged envelope (copy of `affL2Rep_regL4`);
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBeta

open MeasureTheory Filter Topology Set GaussianLean GaussianLean.Skeleton MLEJets.Bridge GaussianLean.L2Compression

variable {d : ℕ} {r : ℕ} (a : P2Vec r → ℝ) {βm β0 : ℝ} (ha : ∀ η, 0 < a η) (hdm : (d : ℝ) < 2 * βm)
  (hmβ : βm < β0) (τ0 : ℝ) (η0 : P2Vec r)

/-- `κₙ log(1+N) ≤ 17` when `N ≥ 2`, `Lₙ = log N` and `Δₙ₁^{1/2} log(1+N) ≤ 1`. -/
lemma affKap_mul_log_le (Δ : ℕ → Fin (2 + 1) → ℝ) (L : ℕ → ℝ) (εb : ℝ) (n : ℕ) (N : ℝ) (hN : 2 ≤ N)
    (hL : L n = Real.log N) (hsq : Real.sqrt (Δ n 1) * Real.log (1 + N) ≤ 1) :
    affKap Δ L εb n * Real.log (1 + N) ≤ 17 := by
  have hl : 0 ≤ Real.log (1 + N) := Real.log_nonneg (by linarith)
  have hLp : 0 < L n := by rw [hL]; exact Real.log_pos (by linarith)
  have h12 : Real.log (1 + N) ≤ 2 * L n := by
    have e : Real.log (N ^ 2) = 2 * Real.log N := by rw [Real.log_pow]; norm_num
    rw [hL, ← e]
    exact Real.log_le_log (by linarith) (by nlinarith)
  have h8 : 0 ≤ 8 / L n := by positivity
  have hk : affKap Δ L εb n ≤ Real.sqrt (Δ n 1) + 8 / L n :=
    (min_le_left _ _).trans (max_le (le_add_of_nonneg_right h8) (le_add_of_nonneg_left (Real.sqrt_nonneg _)))
  have h16 : 8 / L n * Real.log (1 + N) ≤ 16 := by
    calc 8 / L n * Real.log (1 + N) ≤ 8 / L n * (2 * L n) := mul_le_mul_of_nonneg_left h12 h8
      _ = 16 := by field_simp; ring
  calc affKap Δ L εb n * Real.log (1 + N) ≤ (Real.sqrt (Δ n 1) + 8 / L n) * Real.log (1 + N) :=
        mul_le_mul_of_nonneg_right hk hl
    _ = Real.sqrt (Δ n 1) * Real.log (1 + N) + 8 / L n * Real.log (1 + N) := by ring
    _ ≤ 17 := by linarith

/-- **`hI2` and `hI4` for the enlarged exponent `κₙ = affKap`, natural norming** (`prop:nlbeta`(b),(c)): `Δ_b²∫m_b²w ≤ C` and
`Δ_b⁴∫m_b⁴w → 0`, from `affFieldEnv_moments`, `Δ_b² ≍ N^{-d}` and `κₙ log(1+N) ≤ 17` eventually (`affFieldEnv_momentsB`). -/
theorem affKap_nat_hI2_hI4 (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ)
    (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (hL : ∀ n, L n = Lsc β0 (K n))
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hDi : (interior D).Nonempty)
    (hxD : ∀ n j, xd n j ∈ D)
    (hx : ∀ n, Function.Injective (xd n)) (A : P2Atoms (2 + 1) r K) (hK : Tendsto K atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D, ∃ i, dist (xd n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ)))) :
    (∀ C₀ : ℝ, 0 ≤ C₀ → ∃ C : ℝ, ∀ᶠ n in atTop, ∀ b : Fin (2 + 1),
      (linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).natΔ L K xd σ0sq n b ^ 2 * ∫ ω,
      affFieldEnv a η0 L (affKap ((linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) L ((2 * β0 - d) / 16))
        n b ω ^ 2 * min C₀ ((K n : ℝ) * (linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).f0 ω / σ0sq) ≤ C) ∧
    (∀ C₀ : ℝ, 0 ≤ C₀ → ∀ b : Fin (2 + 1), Tendsto (fun n =>
      (linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).natΔ L K xd σ0sq n b ^ 4 * ∫ ω,
      affFieldEnv a η0 L (affKap ((linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) L ((2 * β0 - d) / 16))
        n b ω ^ 4 * min C₀ ((K n : ℝ) * (linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).f0 ω / σ0sq))
        atTop (𝓝 0)) := by
  set P := linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0
  set Δ := P.natΔ L K xd σ0sq
  set εb := (2 * β0 - (d : ℝ)) / 16
  set εn := affKap Δ L εb
  have hdlt : (d : ℝ) < 2 * β0 := by have := P.dim_lt; simpa [P, linkNlBeta] using this
  have hβ0 : 0 < β0 := by have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith
  have hεb0 : 0 ≤ εb := by simp only [εb]; linarith
  have hΔpos : ∀ n b, 0 < Δ n b := P.natΔ_pos L K xd σ0sq
  have hε0 : ∀ n, 0 ≤ εn n := fun n => affKap_nonneg Δ L hεb0 n
  have hεb : ∀ n, εn n ≤ (2 * β0 - d) / 16 := fun n => affKap_le Δ L εb n
  obtain ⟨⟨c₁, C₁, hc₁, hev⟩, -⟩ := linkNlBeta_natΔ_orders a (affLinkData hmβ) ha hdm hmβ τ0 η0 hd L K xd σ0sq hσ
    hL hD hDi hxD hx A hK hfill
  set N : ℕ → ℝ := fun n => noiseFreq β0 (K n)
  have hNt : Tendsto N atTop atTop :=
    (tendsto_rpow_atTop (by positivity : (0 : ℝ) < 1 / (2 * β0))).comp (tendsto_natCast_atTop_atTop.comp hK)
  have hN1 : ∀ᶠ n in atTop, 1 ≤ N n := hNt.eventually_ge_atTop 1
  have hLN : ∀ n, L n = Real.log (N n) := fun n => hL n
  have hKN : ∀ n, (K n : ℝ) = N n ^ (2 * β0) := fun n => by
    simp only [N, noiseFreq]
    rw [← Real.rpow_mul (Nat.cast_nonneg _), one_div_mul_cancel (by positivity), Real.rpow_one]
  have hΔ1 : ∀ᶠ n in atTop, Δ n 1 ^ 2 * N n ^ d ≤ C₁ := hev.mono fun n hn => (hn 1).2
  have hεN : ∀ᶠ n in atTop, εn n * Real.log (1 + N n) ≤ 17 := by
    have hsq := eventually_mul_log_le_one hd hNt (ε := fun n => Real.sqrt (Δ n 1))
      (fun n => Real.sqrt_nonneg _) (fun n => (Real.sq_sqrt (hΔpos n 1).le).le) hΔ1
    filter_upwards [hsq, hNt.eventually_ge_atTop 2] with n hn hN2
    exact affKap_mul_log_le Δ L εb n (N n) hN2 (hLN n) hn
  have hjet : ∀ᶠ n in atTop, ∀ j : Fin 2, Δ n (Fin.castSucc j) ^ 2 * N n ^ d ≤ C₁ :=
    hev.mono fun n hn j => (hn j).2
  have hC₁ : ∀ᶠ n in atTop, 0 ≤ C₁ := hev.mono fun n hn => le_trans (by positivity) ((hn 0).1.trans (hn 0).2)
  constructor
  · intro C₀ hC₀
    obtain ⟨C, hC, hmom⟩ := affFieldEnv_momentsB a ha hdm hmβ τ0 η0 17 hd L K σ0sq hσ εn hε0 hεb C₀ hC₀
    refine ⟨max C₁ 0 * C, ?_⟩
    filter_upwards [hN1, hεN, hjet] with n hn1 hnε hnj b
    rcases Fin.eq_castSucc_or_eq_last b with ⟨j, rfl⟩ | rfl
    · have hb := (hmom n (N n) hn1 (hLN n) (hKN n) hnε (Fin.castSucc j)).1
      calc Δ n (Fin.castSucc j) ^ 2 * _ ≤ Δ n (Fin.castSucc j) ^ 2 * (C * N n ^ d) :=
            mul_le_mul_of_nonneg_left hb (sq_nonneg _)
        _ = C * (Δ n (Fin.castSucc j) ^ 2 * N n ^ d) := by ring
        _ ≤ C * max C₁ 0 := mul_le_mul_of_nonneg_left ((hnj j).trans (le_max_left _ _)) hC
        _ = max C₁ 0 * C := mul_comm _ _
    · simp only [affFieldEnv_last]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, integral_zero, mul_zero]
      exact mul_nonneg (le_max_right _ _) hC
  · intro C₀ hC₀ b
    rcases Fin.eq_castSucc_or_eq_last b with ⟨j, rfl⟩ | rfl
    · obtain ⟨C, hC, hmom⟩ := affFieldEnv_momentsB a ha hdm hmβ τ0 η0 17 hd L K σ0sq hσ εn hε0 hεb C₀ hC₀
      have hlim : Tendsto (fun n => (C * max C₁ 0 ^ 2) * ((2 + Real.log (N n)) ^ 2 / N n)) atTop (𝓝 0) := by
        simpa using (tendsto_two_add_log_sq_div.comp hNt).const_mul (C * max C₁ 0 ^ 2)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
      · exact Eventually.of_forall fun n => mul_nonneg (by positivity) (integral_nonneg fun ω =>
          mul_nonneg (pow_nonneg (affFieldEnv_nonneg a η0 L εn hε0 n _ ω) 4)
            (le_min hC₀ (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le) hσ.le)))
      · filter_upwards [hN1, hεN, hjet] with n hn1 hnε hnj
        have hb := (hmom n (N n) hn1 (hLN n) (hKN n) hnε (Fin.castSucc j)).2
        have hN0 : 0 < N n := by linarith
        set p := Δ n (Fin.castSucc j) ^ 2 * N n ^ d
        have hp0 : 0 ≤ p := by positivity
        have hpC : p ≤ max C₁ 0 := (hnj j).trans (le_max_left _ _)
        have hNNd : N n ≤ N n ^ d := by
          calc N n = N n ^ 1 := (pow_one _).symm
            _ ≤ N n ^ d := pow_le_pow_right₀ hn1 hd
        have hkey : Δ n (Fin.castSucc j) ^ 4 * N n ^ d * N n ≤ max C₁ 0 ^ 2 := by
          calc Δ n (Fin.castSucc j) ^ 4 * N n ^ d * N n ≤ Δ n (Fin.castSucc j) ^ 4 * N n ^ d * N n ^ d :=
                mul_le_mul_of_nonneg_left hNNd (by positivity)
            _ = p ^ 2 := by simp only [p]; ring
            _ ≤ max C₁ 0 ^ 2 := pow_le_pow_left₀ hp0 hpC 2
        have hΛ : 0 ≤ (2 + Real.log (N n)) ^ 2 := sq_nonneg _
        calc Δ n (Fin.castSucc j) ^ 4 * _ ≤ Δ n (Fin.castSucc j) ^ 4 * (C * (2 + Real.log (N n)) ^ 2 * N n ^ d) :=
              mul_le_mul_of_nonneg_left hb (by positivity)
          _ ≤ (C * max C₁ 0 ^ 2) * ((2 + Real.log (N n)) ^ 2 / N n) := by
              rw [mul_div_assoc', le_div_iff₀ hN0]
              calc Δ n (Fin.castSucc j) ^ 4 * (C * (2 + Real.log (N n)) ^ 2 * N n ^ d) * N n =
                    (C * (2 + Real.log (N n)) ^ 2) * (Δ n (Fin.castSucc j) ^ 4 * N n ^ d * N n) := by ring
                _ ≤ (C * (2 + Real.log (N n)) ^ 2) * max C₁ 0 ^ 2 :=
                    mul_le_mul_of_nonneg_left hkey (by positivity)
                _ = C * max C₁ 0 ^ 2 * (2 + Real.log (N n)) ^ 2 := by ring
    · simp only [affFieldEnv_last]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, integral_zero, mul_zero]
      exact tendsto_const_nhds


/-- **`LocalM` of the enlarged representation** `noisyRepM … (e^s·Δ·affEnv(κ))`, natural norming, no integral
inputs (`affRep_localMK` with `hI2`, `hI4` from `affKap_nat_hI2_hI4`). -/
theorem affRepK_localM_nat (s : ℝ) (hs : 0 ≤ s) (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ)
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
      (fun n b z => Real.exp s * ((linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).natΔ L K xd σ0sq n b *
        affEnv a η0 L σ0sq (affKap ((linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) L
          ((2 * β0 - d) / 16)) n b z))).LocalM := by
  set P := linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0
  set Δ := P.natΔ L K xd σ0sq
  set εb := (2 * β0 - (d : ℝ)) / 16
  have hΔ := P.natΔ_pos L K xd σ0sq
  obtain ⟨-, hlog⟩ := linkNlBeta_natΔ_orders a (affLinkData hmβ) ha hdm hmβ τ0 η0 hd L K xd σ0sq hσ hL hD hDi hxD
    hx A hK hfill
  have hnz := P.natΔ_noise L K xd σ0sq hσ hd hD hxD A hK
  have hdlt : (d : ℝ) < 2 * β0 := by have := P.dim_lt; simpa [P, linkNlBeta] using this
  have hβ0 : 0 < β0 := by
    have : (0 : ℝ) < d := by exact_mod_cast hd
    linarith
  have hεb : 0 < εb := by simp only [εb]; linarith
  have hNT : Tendsto (fun n => noiseFreq β0 (K n)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity)).comp (tendsto_natCast_atTop_atTop.comp hK)
  have hlogT : ∀ᶠ n in atTop, 1 ≤ Real.log (noiseFreq β0 (K n)) :=
    (Real.tendsto_log_atTop.comp hNT).eventually_ge_atTop 1
  have hΔj : ∀ j : Fin 2, Tendsto (fun n => Δ n (Fin.castSucc j)) atTop (𝓝 0) := by
    intro j
    refine squeeze_zero' (Eventually.of_forall fun n => (hΔ n _).le) ?_ (hlog j)
    filter_upwards [hlogT] with n hn
    have := hΔ n (Fin.castSucc j)
    nlinarith
  have hΔL : Tendsto (fun n => Δ n 1 * L n) atTop (𝓝 0) := by
    have h := hlog 1
    simp_rw [hL, Lsc]
    exact h
  have hΔ0 : Tendsto (fun n => Δ n 0) atTop (𝓝 0) := hΔj 0
  have hΔ1 : Tendsto (fun n => Δ n 1) atTop (𝓝 0) := hΔj 1
  have hsq : Tendsto (fun n => Real.sqrt (Δ n 1)) atTop (𝓝 0) := by simpa using hΔ1.sqrt
  have hLt : Tendsto L atTop atTop := by
    have h := Real.tendsto_log_atTop.comp hNT
    refine h.congr fun n => ?_
    simp only [Function.comp, hL n, Lsc]
  have h8 : Tendsto (fun n => 8 / L n) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using hLt.inv_tendsto_atTop.const_mul 8
  have hmax : Tendsto (fun n => max (Real.sqrt (Δ n 1)) (8 / L n)) atTop (𝓝 0) := by
    simpa using hsq.max h8
  have hh : 0 < (β0 - βm) / 2 := by linarith
  have hε0 : ∀ n, 0 ≤ affKap Δ L εb n := fun n => affKap_nonneg Δ L hεb.le n
  obtain ⟨hI2, hI4⟩ := affKap_nat_hI2_hI4 a ha hdm hmβ τ0 η0 hd L K xd σ0sq hσ hL hD hDi hxD hx A hK hfill
  refine affRep_localMK a ha hdm hmβ τ0 η0 s hs L K xd Δ hΔ σ0sq hσ (affKap Δ L εb) hε0
    ((hmax.eventually (gt_mem_nhds hh)).mono fun n hn => (min_le_left _ _).trans_lt hn) hD hxD ?_
    (fun C₀ hC₀ n b k hk => affFieldEnv_pow_integrable a ha hdm hmβ τ0 η0 L K σ0sq hσ _ hε0
      (fun n => affKap_le Δ L εb n) C₀ hC₀ n b k hk) hI2 hI4 (Cn := 4 * σ0sq ^ 2) hnz ?_
  · -- balls
    intro T
    set T' := max T 0
    have e0 := eventually_le_one_of_tendsto (by simpa using hΔ0.mul_const T')
    have e1 := eventually_le_one_of_tendsto (f := fun n => 2 * |Δ n 1 * L n| * T')
      (by simpa using ((hΔL.abs).const_mul 2).mul_const T')
    have e2 := eventually_le_one_of_tendsto (by simpa using hsq.mul_const T')
    have e3 := eventually_le_one_of_tendsto (by simpa using (hnz.2.div_const σ0sq).mul_const T')
    have e4 : ∀ᶠ n in atTop, Δ n 1 * T' < εb :=
      (by simpa using hΔ1.mul_const T' : Tendsto (fun n => Δ n 1 * T') atTop (𝓝 0)).eventually (gt_mem_nhds hεb)
    filter_upwards [e0, e1, e2, e3, e4] with n h0 h1 h2 h3 h4 u hu
    have hu' : ∀ i, |u i| ≤ T' := fun i => by
      have := (norm_le_pi_norm u i).trans (mem_closedBall_zero_iff.1 hu)
      rw [Real.norm_eq_abs] at this
      exact this.trans (le_max_left _ _)
    have hT' : 0 ≤ T' := le_max_right _ _
    have hb0 : |Δ n 0 * u 0| ≤ 1 := by
      rw [abs_mul, abs_of_pos (hΔ n 0)]
      exact (mul_le_mul_of_nonneg_left (hu' 0) (hΔ n 0).le).trans h0
    have hb1 : |2 * L n * Δ n 1 * u 1| ≤ 1 := by
      have e : |2 * L n * Δ n 1 * u 1| = 2 * |Δ n 1 * L n| * |u 1| := by
        simp only [abs_mul, abs_two]; ring
      rw [e]
      exact (mul_le_mul_of_nonneg_left (hu' 1) (by positivity)).trans h1
    refine ⟨by linarith, ?_, ?_⟩
    · have hE : |Δ n 1 * u 1| ≤ affEps Δ εb n := by
        show |Δ n 1 * u 1| ≤ min (Real.sqrt (Δ n 1)) εb
        rw [abs_mul, abs_of_pos (hΔ n 1)]
        have hs' := Real.sqrt_nonneg (Δ n 1)
        have e : Δ n 1 = Real.sqrt (Δ n 1) * Real.sqrt (Δ n 1) := (Real.mul_self_sqrt (hΔ n 1).le).symm
        have hT : Δ n 1 * |u 1| ≤ Δ n 1 * T' := mul_le_mul_of_nonneg_left (hu' 1) (hΔ n 1).le
        refine le_min ?_ (hT.trans h4.le)
        calc Δ n 1 * |u 1| ≤ Δ n 1 * T' := hT
          _ = Real.sqrt (Δ n 1) * (Real.sqrt (Δ n 1) * T') := by rw [← mul_assoc, ← e]
          _ ≤ Real.sqrt (Δ n 1) * 1 := mul_le_mul_of_nonneg_left h2 hs'
          _ = Real.sqrt (Δ n 1) := mul_one _
      exact hE.trans (affEps_le_affKap Δ L εb n)
    · rw [abs_mul, abs_of_pos (div_pos (hΔ n 2) hσ)]
      have := (mul_le_mul_of_nonneg_left (hu' 2) (div_pos (hΔ n 2) hσ).le).trans h3
      linarith
  · -- local sup
    intro b A ε hε
    set Λ := |Real.log (a η0)| + |Real.log (a η0 + A ^ 2)|
    set Cl := Real.exp 2 * Real.exp (εb * Λ)
    have hΛ : 0 ≤ Λ := by positivity
    have hCl : 0 < Cl := by positivity
    have hlim0 : Tendsto (fun n => Δ n 0 * Cl) atTop (𝓝 0) := by simpa using hΔ0.mul_const Cl
    have hlim1 : Tendsto (fun n => Cl * (2 * |Δ n 1 * L n| + Δ n 1 * Λ)) atTop (𝓝 0) := by
      simpa using (((hΔL.abs).const_mul 2).add (hΔ1.mul_const Λ)).const_mul Cl
    filter_upwards [(hlim0.eventually (gt_mem_nhds hε)), (hlim1.eventually (gt_mem_nhds hε))] with n h0 h1 ω hω
    have hl := abs_lamA_le a η0 (ha η0) hω
    have hE : affE a η0 (affKap Δ L εb) n ω ≤ Cl := by
      unfold affE
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le
      exact mul_le_mul (affKap_le Δ L εb n) hl (abs_nonneg _) hεb.le
    fin_cases b
    · show Δ n 0 * affFieldEnv a η0 L (affKap Δ L εb) n 0 ω ≤ ε
      simp only [affFieldEnv, ite_true]
      exact (mul_le_mul_of_nonneg_left hE (hΔ n 0).le).trans h0.le
    · show Δ n 1 * affFieldEnv a η0 L (affKap Δ L εb) n 1 ω ≤ ε
      simp only [affFieldEnv, show (1 : Fin (2 + 1)) ≠ 0 by decide, ite_false, ite_true]
      have hE0 : 0 ≤ affE a η0 (affKap Δ L εb) n ω :=
        zero_le_one.trans (one_le_affE a η0 _ hε0 n ω)
      have hab : Δ n 1 * |2 * L n - lamA a η0 ω| ≤ 2 * |Δ n 1 * L n| + Δ n 1 * Λ := by
        have := abs_sub (2 * L n) (lamA a η0 ω)
        rw [abs_mul (Δ n 1) (L n), abs_of_pos (hΔ n 1)]
        have e : |2 * L n| = 2 * |L n| := by rw [abs_mul]; norm_num
        rw [e] at this
        nlinarith [hΔ n 1]
      calc Δ n 1 * (affE a η0 (affKap Δ L εb) n ω * |2 * L n - lamA a η0 ω|)
          = affE a η0 (affKap Δ L εb) n ω * (Δ n 1 * |2 * L n - lamA a η0 ω|) := by ring
        _ ≤ Cl * (2 * |Δ n 1 * L n| + Δ n 1 * Λ) :=
            mul_le_mul hE hab (mul_nonneg (hΔ n 1).le (abs_nonneg _)) hCl.le
        _ ≤ ε := h1.le
    · show Δ n 2 * affFieldEnv a η0 L (affKap Δ L εb) n 2 ω ≤ ε
      simp [affFieldEnv, hε.le]

/-- **`RegL4` of `C.l2Rep` for the enlarged envelope** `e^s·Δ·affEnv(κ)` (any norming, any `0 ≤ κₙ ≤ (2β₀−d)/16`;
copy of `affL2Rep_regL4`). -/
theorem affL2RepK_regL4 (s : ℝ) (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (Δ : ℕ → Fin (2 + 1) → ℝ) (hΔ : ∀ n a, 0 < Δ n a) (σ0sq : ℝ) (hσ : 0 < σ0sq)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hxD : ∀ n j, xd n j ∈ D)
    (εn : ℕ → ℝ) (hε0 : ∀ n, 0 ≤ εn n) (hεle : ∀ n, εn n ≤ (2 * β0 - d) / 16) :
    (((linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).noisyCov L K xd Δ hΔ σ0sq hσ).l2Rep
      ((linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).noisyBase L K xd Δ hΔ σ0sq hσ)
      (affDrE a η0 L Δ σ0sq) (affD2rE a η0 L Δ σ0sq)
      (fun n b z => Real.exp s * (Δ n b * affEnv a η0 L σ0sq εn n b z))).RegL4 := by
  set P := linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0
  obtain ⟨C₀, hC₀, hpow⟩ := P.noisyRepM_integrable_pow L K xd Δ hΔ σ0sq hσ (affDrE a η0 L Δ σ0sq)
    (affD2rE a η0 L Δ σ0sq) (fun n b z => Real.exp s * (Δ n b * affEnv a η0 L σ0sq εn n b z)) hD hxD
  have hnoise0 : ∀ b, 0 ≤ affNoiseEnv σ0sq b := fun b => by
    unfold affNoiseEnv; split_ifs
    · exact div_nonneg (Real.exp_pos _).le hσ.le
    · exact le_rfl
  have hform : ∀ n b (z : (EuclideanSpace ℝ (Fin d) × Fin 2) ⊕ ℕ),
      Real.exp s * (Δ n b * affEnv a η0 L σ0sq εn n b z) = (Real.exp s * Δ n b) *
        Sum.elim (fun p : EuclideanSpace ℝ (Fin d) × Fin 2 => affFieldEnv a η0 L εn n b p.1)
          (fun _ => affNoiseEnv σ0sq b) z := fun n b z => by
    rw [mul_assoc]; rfl
  have hint : ∀ n b (k : ℕ), k ≤ 4 → Integrable (fun z => (Real.exp s * (Δ n b * affEnv a η0 L σ0sq εn n b z)) ^ k *
      chrW ((P.noisyRepM L K xd Δ hΔ σ0sq hσ (affDrE a η0 L Δ σ0sq) (affD2rE a η0 L Δ σ0sq)
        (fun n b z => Real.exp s * (Δ n b * affEnv a η0 L σ0sq εn n b z))).φ n) z)
      ((P.noisyRepM L K xd Δ hΔ σ0sq hσ (affDrE a η0 L Δ σ0sq) (affD2rE a η0 L Δ σ0sq)
        (fun n b z => Real.exp s * (Δ n b * affEnv a η0 L σ0sq εn n b z))).ν n) := fun n b k hk => by
    simp_rw [hform]
    exact hpow n k (Real.exp s * Δ n b) (affFieldEnv a η0 L εn n b) (affNoiseEnv σ0sq b)
      (measurable_affFieldEnv a η0 L εn n b) (affFieldEnv_nonneg a η0 L εn hε0 n b) (hnoise0 b)
      (affFieldEnv_pow_integrable a ha hdm hmβ τ0 η0 L K σ0sq hσ εn hε0 hεle C₀ hC₀ n b k hk)
  refine ⟨fun n u => ?_, fun n b => ?_, fun n b => ?_, Eventually.of_forall fun n b => ⟨hint n b 2 (by norm_num),
    hint n b 4 le_rfl⟩⟩
  · exact (Measurable.sumElim ((((Real.measurable_exp.comp (P.meas _ _)).comp measurable_fst).div
      (P.f0_meas.comp measurable_fst)).sub_const 1) measurable_const).aestronglyMeasurable
  · exact (measurable_affDr a η0 L Δ σ0sq n 0 P.η0 b).aestronglyMeasurable
  · exact (((measurable_affEnv a η0 L σ0sq εn n b).const_mul _).const_mul _).aestronglyMeasurable

end MLEJets.NlBeta
