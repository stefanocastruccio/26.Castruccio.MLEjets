import MLEJets.NlBetaAffNat

/-!
# `prop:nlbeta`(b): integrability of the affine-link field envelope powers

For `εₙ ≤ ε̄ = (2β₀ − d)/16` and `k ≤ 4`, `m_b^k·min(C₀, K_nf₀/σ₀²) ∈ L¹(ℝ^d)`: `e^{εₙ|λ|} ≲ (1+|ω|)^{2ε̄}`,
`|2Lₙ − λ| ≲ 1 + log(1+|ω|)`, `f₀ ≤ C(1+|ω|)^{-2β₀}`, and `2kε̄ − 2β₀ ≤ −(β₀ + d/2) < −d` (`integrable_logPow_mul`).
This is the `hint` input of `affRep_localM`/`nlbeta_hypNlBetaLocal_affFamily_nat`.

* **`affFieldEnv_pow_integrable`**;
* **`nlbeta_hypNlBetaLocal_affFamily_nat'`**: `HypNlBetaLocal` with `hint` discharged.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBeta

open MeasureTheory Filter Topology Set GaussianLean GaussianLean.Skeleton MLEJets.Bridge

variable {d : ℕ} {r : ℕ} (a : P2Vec r → ℝ) {βm β0 : ℝ} (ha : ∀ η, 0 < a η) (hdm : (d : ℝ) < 2 * βm)
  (hmβ : βm < β0) (τ0 : ℝ) (η0 : P2Vec r)

/-- **Integrability of the field envelope powers** (`k ≤ 4`, `0 ≤ εₙ ≤ (2β₀ − d)/16`). -/
theorem affFieldEnv_pow_integrable (L : ℕ → ℝ) (K : ℕ → ℕ) (σ0sq : ℝ) (hσ : 0 < σ0sq) (εn : ℕ → ℝ)
    (hε0 : ∀ n, 0 ≤ εn n) (hεb : ∀ n, εn n ≤ (2 * β0 - d) / 16) (C₀ : ℝ) (hC₀ : 0 ≤ C₀) (n : ℕ)
    (b : Fin (2 + 1)) (k : ℕ) (hk : k ≤ 4) :
    Integrable (fun ω : EuclideanSpace ℝ (Fin d) => affFieldEnv a η0 L εn n b ω ^ k * min C₀ ((K n : ℝ) *
      (linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).f0 ω / σ0sq)) := by
  set P := linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0
  set εb := (2 * β0 - d) / 16
  have hεb0 : 0 ≤ εb := by have := P.dim_lt; simp only [P, linkNlBeta] at this; simp only [εb]; linarith
  set Cβ := |Real.log (min (a η0) 1 / 2)| + |Real.log (max (a η0) 1)|
  have hCβ : 0 ≤ Cβ := by positivity
  set G := Real.exp 2 * Real.exp (εb * Cβ) * (2 * |L n| + Cβ + 2)
  have hG : 0 ≤ G := by positivity
  set s' := β0 + d / 2
  have hs' : (d : ℝ) < s' := by have := P.dim_lt; simp only [P, linkNlBeta] at this; simp only [s']; linarith
  set A := (K n : ℝ) * P.C0 / σ0sq
  have hA : 0 ≤ A := by have := P.C0_pos; positivity
  have hmeas : Measurable fun ω : EuclideanSpace ℝ (Fin d) => affFieldEnv a η0 L εn n b ω ^ k * min C₀ ((K n : ℝ) *
      P.f0 ω / σ0sq) :=
    ((measurable_affFieldEnv a η0 L εn n b).pow_const k).mul
      (measurable_const.min ((measurable_const.mul P.f0_meas).div_const _))
  refine (((integrable_logPow_mul (d := d) k hs').const_mul (G ^ k * A))).mono' hmeas.aestronglyMeasurable
    (Eventually.of_forall fun ω => ?_)
  set x := ‖ω‖
  have hx : 0 ≤ x := norm_nonneg _
  have hl0 : 0 ≤ Real.log (1 + x) := Real.log_nonneg (by linarith)
  have h1x : 0 < 1 + x := by linarith
  -- `|λ| ≤ Cβ + 2log(1+x)`
  have hlam : |lamA a η0 ω| ≤ Cβ + 2 * Real.log (1 + x) := by
    have h := abs_log_sq_sub_le (ha η0) x hx
    have := abs_sub_abs_le_abs_sub (lamA a η0 ω) (2 * Real.log (1 + x))
    rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * Real.log (1 + x))] at this
    unfold lamA at this ⊢
    linarith
  -- `E ≤ e²e^{ε̄Cβ}(1+x)^{2ε̄}`
  have hE : affE a η0 εn n ω ≤ Real.exp 2 * Real.exp (εb * Cβ) * (1 + x) ^ (2 * εb) := by
    unfold affE
    rw [Real.rpow_def_of_pos h1x, mul_assoc (Real.exp 2), ← Real.exp_add (εb * Cβ)]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le
    calc εn n * |lamA a η0 ω| ≤ εb * (Cβ + 2 * Real.log (1 + x)) :=
          mul_le_mul (hεb n) hlam (abs_nonneg _) hεb0
      _ = εb * Cβ + Real.log (1 + x) * (2 * εb) := by ring
  have hE1 := one_le_affE a η0 εn hε0 n ω
  -- the field envelope
  have hF : affFieldEnv a η0 L εn n b ω ≤ G * ((1 + x) ^ (2 * εb) * (1 + Real.log (1 + x))) := by
    have hB : 1 ≤ (2 * |L n| + Cβ + 2) * (1 + Real.log (1 + x)) := by nlinarith [abs_nonneg (L n)]
    have hB2 : |2 * L n - lamA a η0 ω| ≤ (2 * |L n| + Cβ + 2) * (1 + Real.log (1 + x)) := by
      have := abs_sub (2 * L n) (lamA a η0 ω)
      rw [abs_mul, abs_two] at this
      nlinarith [abs_nonneg (L n)]
    have hE0 : 0 ≤ affE a η0 εn n ω := zero_le_one.trans hE1
    have key : affFieldEnv a η0 L εn n b ω ≤ affE a η0 εn n ω * ((2 * |L n| + Cβ + 2) * (1 + Real.log (1 + x))) := by
      unfold affFieldEnv
      split_ifs
      · nlinarith
      · exact mul_le_mul_of_nonneg_left hB2 hE0
      · positivity
    refine key.trans (le_of_eq_of_le rfl ?_)
    calc affE a η0 εn n ω * ((2 * |L n| + Cβ + 2) * (1 + Real.log (1 + x)))
        ≤ (Real.exp 2 * Real.exp (εb * Cβ) * (1 + x) ^ (2 * εb)) *
            ((2 * |L n| + Cβ + 2) * (1 + Real.log (1 + x))) :=
          mul_le_mul_of_nonneg_right hE (by positivity)
      _ = G * ((1 + x) ^ (2 * εb) * (1 + Real.log (1 + x))) := by simp only [G]; ring
  -- the weight
  have hW : min C₀ ((K n : ℝ) * P.f0 ω / σ0sq) ≤ A * (1 + x) ^ (-(2 * β0)) := by
    refine (min_le_right _ _).trans ?_
    have := P.hi ω
    simp only [NlBetaFamily.f0] at *
    have hβ : P.β0 = β0 := rfl
    rw [hβ] at this
    calc (K n : ℝ) * Real.exp (P.ℓ P.ϑ0 P.η0 ω) / σ0sq ≤ (K n : ℝ) * (P.C0 * (1 + x) ^ (-(2 * β0))) / σ0sq :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left this (Nat.cast_nonneg _)) hσ.le
      _ = A * (1 + x) ^ (-(2 * β0)) := by simp only [A]; ring
  have hW0 : 0 ≤ min C₀ ((K n : ℝ) * P.f0 ω / σ0sq) :=
    le_min hC₀ (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le) hσ.le)
  have hF0 : 0 ≤ affFieldEnv a η0 L εn n b ω := affFieldEnv_nonneg a η0 L εn hε0 n b ω
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg hF0 k) hW0)]
  -- `(1+x)^{2kε̄}(1+x)^{-2β₀} ≤ (1+x)^{-s'}`
  have hpow : ((1 + x) ^ (2 * εb)) ^ k * (1 + x) ^ (-(2 * β0)) ≤ (1 + x) ^ (-s') := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h1x.le, ← Real.rpow_add h1x]
    refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
    have hk' : (k : ℝ) ≤ 4 := by exact_mod_cast hk
    have : 2 * εb * k ≤ 8 * εb := by nlinarith
    simp only [s', εb] at this ⊢
    linarith
  calc affFieldEnv a η0 L εn n b ω ^ k * min C₀ ((K n : ℝ) * P.f0 ω / σ0sq)
      ≤ (G * ((1 + x) ^ (2 * εb) * (1 + Real.log (1 + x)))) ^ k * (A * (1 + x) ^ (-(2 * β0))) :=
        mul_le_mul (pow_le_pow_left₀ hF0 hF k) hW hW0 (by positivity)
    _ = (G ^ k * A) * ((1 + Real.log (1 + x)) ^ k * (((1 + x) ^ (2 * εb)) ^ k * (1 + x) ^ (-(2 * β0)))) := by
        simp only [mul_pow]; ring
    _ ≤ (G ^ k * A) * ((1 + Real.log (1 + x)) ^ k * (1 + x) ^ (-s')) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow (by positivity)) (by positivity)

open GaussianLean.Taper in
/-- **`HypNlBetaLocal` for the affine-link Matérn family, natural norming, concrete representation**
(`prop:nlbeta`(b)): the local atoms are read on `noisyRepM … affDrE affD2rE (Δ·affEnv)` with `Δ = natΔ`,
`εₙ = Δₙ₁^{1/2}`; `LocalM` comes from `affRep_localM_of_orders` (orders from `natΔ_orders`, noise from
`natΔ_noise`). Integrability discharged (`affFieldEnv_pow_integrable`); remaining inputs: the `L²` bound `hI2`, (V3) `hI4`
and the non-local atoms `hH`. -/
theorem nlbeta_hypNlBetaLocal_affFamily_nat' (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ)
    (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (hL : ∀ n, L n = Lsc β0 (K n))
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hDi : (interior D).Nonempty)
    (hxD : ∀ n j, xd n j ∈ D)
    (hx : ∀ n, Function.Injective (xd n)) (A : P2Atoms (2 + 1) r K) (hK : Tendsto K atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D, ∃ i, dist (xd n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))))
    {cK : ℝ} (hcK : 0 < cK) (hKn : ∀ᶠ n : ℕ in atTop, cK * (n : ℝ) ≤ (K n : ℝ))
    (hI2 : ∀ C₀ : ℝ, 0 ≤ C₀ → ∃ C : ℝ, ∀ᶠ n in atTop, ∀ b : Fin (2 + 1),
      (linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).natΔ L K xd σ0sq n b ^ 2 * ∫ ω,
      affFieldEnv a η0 L (affEps ((linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) ((2 * β0 - d) / 16))
        n b ω ^ 2 * min C₀ ((K n : ℝ) * (linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).f0 ω / σ0sq) ≤ C)
    (hI4 : ∀ C₀ : ℝ, 0 ≤ C₀ → ∀ b : Fin (2 + 1), Tendsto (fun n =>
      (linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).natΔ L K xd σ0sq n b ^ 4 * ∫ ω,
      affFieldEnv a η0 L (affEps ((linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) ((2 * β0 - d) / 16))
        n b ω ^ 4 * min C₀ ((K n : ℝ) * (linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).f0 ω / σ0sq))
        atTop (𝓝 0))
    (H : Set (P2Vec r))
    (hH : ∀ η ∈ H, (∃ c1 C1 : ℝ, 0 < c1 ∧ ∀ᶠ n in atTop, c1 ≤ A.specLo n 0 η ∧ A.specHi n 0 η ≤ C1) ∧
      (∀ᶠ n in atTop, ∀ η' ∈ segment ℝ η0 η, A.nuis1 n 0 η') ∧ A.baseB η)
    (Ds : P2Design (((linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).noisyCov L K xd
      ((linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).natΔ L K xd σ0sq)
      ((linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).natΔ_pos L K xd σ0sq) σ0sq hσ).toModel
        (A.withL2Local ((linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).noisyRepM L K xd
          ((linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).natΔ L K xd σ0sq)
          ((linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).natΔ_pos L K xd σ0sq) σ0sq hσ
          (affDrE a η0 L ((linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) σ0sq)
          (affD2rE a η0 L ((linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) σ0sq)
          (fun n b z => (linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).natΔ L K xd σ0sq n b *
            affEnv a η0 L σ0sq (affEps ((linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).natΔ L K xd σ0sq)
              ((2 * β0 - d) / 16)) n b z)) d)))
    {Cm : ℝ} (hCm : 0 < Cm)
    (hmenv : ∀ᶠ n in atTop, ∀ j : Fin 2, Ds.menv n (Fin.castSucc j) ≤ Cm * noiseFreq β0 (K n) ^ d) :
    Ds.HypNlBetaLocal (fun n => (K n : ℝ)) H :=
  nlbeta_hypNlBetaLocal_affFamily_nat a ha hdm hmβ τ0 η0 hd L K xd σ0sq hσ hL hD hDi hxD hx A hK hfill hcK hKn
    (fun C₀ hC₀ n b k hk => affFieldEnv_pow_integrable a ha hdm hmβ τ0 η0 L K σ0sq hσ _
      (fun n => le_min (Real.sqrt_nonneg _) (by linarith)) (fun n => min_le_right _ _) C₀ hC₀ n b k hk)
    hI2 hI4 H hH Ds hCm hmenv

end MLEJets.NlBeta
