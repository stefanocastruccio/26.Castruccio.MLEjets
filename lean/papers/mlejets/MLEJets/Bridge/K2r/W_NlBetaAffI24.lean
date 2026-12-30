import MLEJets.W.NlBetaAffI24
import MLEJets.Bridge.K2r.NlBetaMaternAff
import MLEJets.Bridge.K2r.W_NlBetaAffInt

/-! Generated (version 51m): the theorems of `W/NlBetaAffI24.lean` used by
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
open MeasureTheory Filter Topology Set GaussianLean GaussianLean.Skeleton MLEJets.Bridge
variable {d : ℕ} {r : ℕ} (a : P2Vec r → ℝ) {βm β0 : ℝ} (ha : ∀ η, 0 < a η) (hdm : (d : ℝ) < 2 * βm)
  (hmβ : βm < β0) (Wq : WPar βm β0) (τ0 : ℝ) (η0 : P2Vec r)

/-- **`hI2` and `hI4` for the affine-link family, natural norming** (`prop:nlbeta`(b)): `Δ_b²∫m_b²w ≤ C` and
`Δ_b⁴∫m_b⁴w → 0`, from `affFieldEnv_moments`, `Δ_b² ≍ N^{-d}` and `εₙ log(1+N) ≤ 1` eventually. -/
theorem affFamily_nat_hI2_hI4_K2r (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ)
    (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (hL : ∀ n, L n = Lsc β0 (K n))
    {D D₂ : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hDi : (interior D₂).Nonempty)
    (hxD : ∀ n j, xd n j ∈ D)
    (hx : True) (A : P2Atoms (2 + 1) r K) (hK : Tendsto K atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D₂, ∃ i, dist (xd n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ)))) :
    (∀ C₀ : ℝ, 0 ≤ C₀ → ∃ C : ℝ, ∀ᶠ n in atTop, ∀ b : Fin (2 + 1),
      (linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq n b ^ 2 * ∫ ω,
      affFieldEnv a η0 L (affEps ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) ((2 * β0 - d) / 16))
        n b ω ^ 2 * min C₀ ((K n : ℝ) * (linkNlBeta a Wq.data ha hdm hmβ τ0 η0).f0 ω / σ0sq) ≤ C) ∧
    (∀ C₀ : ℝ, 0 ≤ C₀ → ∀ b : Fin (2 + 1), Tendsto (fun n =>
      (linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq n b ^ 4 * ∫ ω,
      affFieldEnv a η0 L (affEps ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) ((2 * β0 - d) / 16))
        n b ω ^ 4 * min C₀ ((K n : ℝ) * (linkNlBeta a Wq.data ha hdm hmβ τ0 η0).f0 ω / σ0sq))
        atTop (𝓝 0)) := by
  set P := linkNlBeta a Wq.data ha hdm hmβ τ0 η0
  set Δ := P.natΔ L K xd σ0sq
  set εb := (2 * β0 - (d : ℝ)) / 16
  set εn := affEps Δ εb
  have hdlt : (d : ℝ) < 2 * β0 := by have := P.dim_lt; simpa [P, linkNlBeta] using this
  have hβ0 : 0 < β0 := by have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith
  have hεb0 : 0 ≤ εb := by simp only [εb]; linarith
  have hΔpos : ∀ n b, 0 < Δ n b := P.natΔ_pos L K xd σ0sq
  have hε0 : ∀ n, 0 ≤ εn n := fun n => le_min (Real.sqrt_nonneg _) hεb0
  have hεb : ∀ n, εn n ≤ (2 * β0 - d) / 16 := fun n => min_le_right _ _
  have hεΔ : ∀ n, εn n ^ 2 ≤ Δ n 1 := fun n => by
    have h := pow_le_pow_left₀ (hε0 n) (min_le_left (Real.sqrt (Δ n 1)) εb) 2
    rwa [Real.sq_sqrt (hΔpos n 1).le] at h
  obtain ⟨⟨c₁, C₁, hc₁, hev⟩, -⟩ := linkNlBeta_natΔ_orders_K2r a Wq.data ha hdm hmβ τ0 η0 hd L K xd σ0sq hσ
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
  have hεN := eventually_mul_log_le_one hd hNt hε0 hεΔ hΔ1
  have hjet : ∀ᶠ n in atTop, ∀ j : Fin 2, Δ n (Fin.castSucc j) ^ 2 * N n ^ d ≤ C₁ :=
    hev.mono fun n hn j => (hn j).2
  have hC₁ : ∀ᶠ n in atTop, 0 ≤ C₁ := hev.mono fun n hn => le_trans (by positivity) ((hn 0).1.trans (hn 0).2)
  constructor
  · intro C₀ hC₀
    obtain ⟨C, hC, hmom⟩ := affFieldEnv_moments a ha hdm hmβ Wq τ0 η0 hd L K σ0sq hσ εn hε0 hεb C₀ hC₀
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
    · obtain ⟨C, hC, hmom⟩ := affFieldEnv_moments a ha hdm hmβ Wq τ0 η0 hd L K σ0sq hσ εn hε0 hεb C₀ hC₀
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

end MLEJets.NlBetaW
end

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false
namespace MLEJets.NlBetaW
open MLEJets.NlBeta
open MeasureTheory Filter Topology Set GaussianLean GaussianLean.Skeleton MLEJets.Bridge
variable {d : ℕ} {r : ℕ} (a : P2Vec r → ℝ) {βm β0 : ℝ} (ha : ∀ η, 0 < a η) (hdm : (d : ℝ) < 2 * βm)
  (hmβ : βm < β0) (Wq : WPar βm β0) (τ0 : ℝ) (η0 : P2Vec r)
open GaussianLean.Taper in

open GaussianLean.Taper in
/-- **`HypNlBetaLocal` for the affine-link Matérn family, natural norming, concrete representation**
(`prop:nlbeta`(b)): `nlbeta_hypNlBetaLocal_affFamily_nat'` with `hI2`, `hI4` discharged
(`affFamily_nat_hI2_hI4`). The only remaining input is `hH` (the non-local atoms on `H`). -/
theorem nlbeta_hypNlBetaLocal_affFamily_natI_K2r (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ)
    (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (hL : ∀ n, L n = Lsc β0 (K n))
    {D D₂ : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hDi : (interior D₂).Nonempty)
    (hxD : ∀ n j, xd n j ∈ D)
    (hx : True) (A : P2Atoms (2 + 1) r K) (hK : Tendsto K atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D₂, ∃ i, dist (xd n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))))
    {cK : ℝ} (hcK : 0 < cK) (hKn : ∀ᶠ n : ℕ in atTop, cK * (n : ℝ) ≤ (K n : ℝ))
    (H : Set (P2Vec r))
    (hH : ∀ η ∈ H, (∃ c1 C1 : ℝ, 0 < c1 ∧ ∀ᶠ n in atTop, c1 ≤ A.specLo n 0 η ∧ A.specHi n 0 η ≤ C1) ∧
      (∀ᶠ n in atTop, ∀ η' ∈ segment ℝ η0 η, A.nuis1 n 0 η') ∧ A.baseB η)
    (Ds : P2Design (((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).noisyCov L K xd
      ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq)
      ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ_pos L K xd σ0sq) σ0sq hσ).toModel
        (A.withL2Local ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).noisyRepM L K xd
          ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq)
          ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ_pos L K xd σ0sq) σ0sq hσ
          (affDrE a η0 L ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) σ0sq)
          (affD2rE a η0 L ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) σ0sq)
          (fun n b z => (linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq n b *
            affEnv a η0 L σ0sq (affEps ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq)
              ((2 * β0 - d) / 16)) n b z)) d)))
    {Cm : ℝ} (hCm : 0 < Cm)
    (hmenv : ∀ᶠ n in atTop, ∀ j : Fin 2, Ds.menv n (Fin.castSucc j) ≤ Cm * noiseFreq β0 (K n) ^ d) :
    Ds.HypNlBetaLocal (fun n => (K n : ℝ)) H := by
  obtain ⟨hI2, hI4⟩ := affFamily_nat_hI2_hI4_K2r a ha hdm hmβ Wq τ0 η0 hd L K xd σ0sq hσ hL hD hDi hxD hx A hK hfill
  exact nlbeta_hypNlBetaLocal_affFamily_nat'_K2r a ha hdm hmβ Wq τ0 η0 hd L K xd σ0sq hσ hL hD hDi hxD hx A hK hfill
    hcK hKn hI2 hI4 H hH Ds hCm hmenv

end MLEJets.NlBetaW
end
