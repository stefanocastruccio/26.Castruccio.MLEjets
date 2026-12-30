import MLEJets.NlBetaAffInt
import MLEJets.NlBetaAffMoment

/-!
# `prop:nlbeta`(b): the `L²` bound and (V3) for the affine-link Matérn family

Paper: `supp/part2.tex`, proof of `prop:nlbeta`(b). With `N = N_n = K^{1/(2β₀)}`, `L = log N`, `εₙ = affEps`:
`m_b ≤ C(1+|ω|)^{2εₙ}·m_β` (`m_β = 1 + |log{(1+|ω|)/N}|`, `centredScore_env`), and since `εₙ log(1+N) ≤ 1`
eventually, `(1+|ω|)^{2kεₙ}min(C₀, Kf₀/σ₀²) ≤ e⁸ min(C₀', C_A N^{2β₁}(1+|ω|)^{-2β₁})` with `2β₁ = β₀ + d/2 > d`
(split at `|ω| = N`). Then `logEnv_moments_density` gives `∫m_b²w ≤ CN^d`, `∫m_b⁴w ≤ C(2+log N)²N^d`, and
`Δ_b² ≍ N^{-d}` (`linkNlBeta_natΔ_orders`) gives `hI2` and `hI4`.

* **`affFieldEnv_le_lamE`**, **`affPow_weight_le`**: the two pointwise bounds;
* **`affFieldEnv_moments`**: the two moment bounds;
* **`nlbeta_hypNlBetaLocal_affFamily_natI`**: `HypNlBetaLocal` for the affine family, natural norming; the only
  remaining input is `hH` (the non-local atoms).
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBeta

open MeasureTheory Filter Topology Set GaussianLean GaussianLean.Skeleton MLEJets.Bridge

variable {d : ℕ} {r : ℕ} (a : P2Vec r → ℝ) {βm β0 : ℝ} (ha : ∀ η, 0 < a η) (hdm : (d : ℝ) < 2 * βm)
  (hmβ : βm < β0) (τ0 : ℝ) (η0 : P2Vec r)

/-- The constant `Cβ` with `|λ − 2log(1+|ω|)| ≤ Cβ`. -/
def affCβ : ℝ := |Real.log (min (a η0) 1 / 2)| + |Real.log (max (a η0) 1)|

/-- The constant of the pointwise envelope bound. -/
def affCst (εb : ℝ) : ℝ := Real.exp 2 * Real.exp (εb * affCβ a η0) * max (affCβ a η0) 2

lemma affCβ_nonneg : 0 ≤ affCβ a η0 := by unfold affCβ; positivity

lemma affCst_nonneg (εb : ℝ) : 0 ≤ affCst a η0 εb := by
  unfold affCst; have := affCβ_nonneg a η0; positivity

include ha in
/-- **The field envelope is a logarithmic envelope up to `(1+|ω|)^{2εₙ}`**: `m_b ≤ Cst·(1+|ω|)^{2εₙ}·m_β`. -/
theorem affFieldEnv_le_lamE (L : ℕ → ℝ) (εn : ℕ → ℝ) (εb : ℝ) (hε0 : ∀ n, 0 ≤ εn n) (hεb : ∀ n, εn n ≤ εb)
    (n : ℕ) (N : ℝ) (hN : 0 < N) (hL : L n = Real.log N) (b : Fin (2 + 1)) (ω : EuclideanSpace ℝ (Fin d)) :
    affFieldEnv a η0 L εn n b ω ≤ affCst a η0 εb * (1 + ‖ω‖) ^ (2 * εn n) * lamE N⁻¹ ω := by
  set x := ‖ω‖
  have hx : 0 ≤ x := norm_nonneg _
  have h1x : 0 < 1 + x := by linarith
  set Cβ := affCβ a η0
  have hCβ : 0 ≤ Cβ := affCβ_nonneg a η0
  have hlam : |lamA a η0 ω| ≤ Cβ + 2 * Real.log (1 + x) := by
    have h := abs_log_sq_sub_le (ha η0) x hx
    have := abs_sub_abs_le_abs_sub (lamA a η0 ω) (2 * Real.log (1 + x))
    rw [abs_of_nonneg (mul_nonneg zero_le_two (Real.log_nonneg (by linarith)) : (0 : ℝ) ≤ 2 * Real.log (1 + x))]
      at this
    unfold lamA at this ⊢
    simp only [Cβ, affCβ]
    linarith
  have hεb0 : 0 ≤ εb := (hε0 n).trans (hεb n)
  have hE : affE a η0 εn n ω ≤ Real.exp 2 * Real.exp (εb * Cβ) * (1 + x) ^ (2 * εn n) := by
    unfold affE
    rw [Real.rpow_def_of_pos h1x, mul_assoc (Real.exp 2), ← Real.exp_add (εb * Cβ)]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le
    have h1 : εn n * |lamA a η0 ω| ≤ εn n * (Cβ + 2 * Real.log (1 + x)) := mul_le_mul_of_nonneg_left hlam (hε0 n)
    have h2 : εn n * Cβ ≤ εb * Cβ := mul_le_mul_of_nonneg_right (hεb n) hCβ
    nlinarith
  have hE0 : 0 ≤ affE a η0 εn n ω := zero_le_one.trans (one_le_affE a η0 εn hε0 n ω)
  have hl1 := one_le_lamE N⁻¹ ω
  have hm2 : (2 : ℝ) ≤ max Cβ 2 := le_max_right _ _
  have hP : 0 ≤ Real.exp 2 * Real.exp (εb * Cβ) * (1 + x) ^ (2 * εn n) := by positivity
  have hcst : affCst a η0 εb * (1 + x) ^ (2 * εn n) * lamE N⁻¹ ω =
      (Real.exp 2 * Real.exp (εb * Cβ) * (1 + x) ^ (2 * εn n)) * (max Cβ 2 * lamE N⁻¹ ω) := by
    simp only [affCst, Cβ]; ring
  rw [hcst]
  unfold affFieldEnv
  split_ifs
  · calc affE a η0 εn n ω ≤ Real.exp 2 * Real.exp (εb * Cβ) * (1 + x) ^ (2 * εn n) := hE
      _ = (Real.exp 2 * Real.exp (εb * Cβ) * (1 + x) ^ (2 * εn n)) * 1 := (mul_one _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (by nlinarith) hP
  · have hs : ∀ ω : EuclideanSpace ℝ (Fin d), |-lamA a η0 ω + 2 * Real.log (1 + ‖ω‖)| ≤ Cβ := fun ω => by
      have h := abs_log_sq_sub_le (ha η0) ‖ω‖ (norm_nonneg _)
      rw [← abs_neg]; unfold lamA; simp only [Cβ, affCβ]
      convert h using 2; ring
    have hc := centredScore_env (s := fun ω => -lamA a η0 ω) hN hs ω
    have : |2 * L n - lamA a η0 ω| ≤ max Cβ 2 * lamE N⁻¹ ω := by
      rw [hL]; convert hc using 2; ring
    exact mul_le_mul hE this (abs_nonneg _) hP
  · positivity

/-- **The weight bound**: with `εₙ ≤ (2β₀−d)/16`, `εₙ log(1+N) ≤ 1`, `K = N^{2β₀}`, `N ≥ 1`, `k ≤ 4`:
`(1+|ω|)^{2kεₙ}min(C₀, Kf₀/σ₀²) ≤ e⁸ min(max(C₀, c), max(C₀2^{s'}, c)N^{s'}(1+|ω|)^{-s'})`, `c = C₀(f)/σ₀²`,
`s' = β₀ + d/2`. -/
theorem affPow_weight_le (K : ℕ → ℕ) (σ0sq : ℝ) (hσ : 0 < σ0sq) (εn : ℕ → ℝ) (hε0 : ∀ n, 0 ≤ εn n)
    (hεb : ∀ n, εn n ≤ (2 * β0 - d) / 16) (C₀ : ℝ) (hC₀ : 0 ≤ C₀) (n : ℕ) (N : ℝ) (hN : 1 ≤ N)
    (hK : (K n : ℝ) = N ^ (2 * β0)) (hεN : εn n * Real.log (1 + N) ≤ 1) (k : ℕ) (hk : k ≤ 4)
    (ω : EuclideanSpace ℝ (Fin d)) :
    ((1 + ‖ω‖) ^ (2 * εn n)) ^ k * min C₀ ((K n : ℝ) * (linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).f0 ω / σ0sq)
      ≤ Real.exp 8 * min (max C₀ ((linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).C0 / σ0sq))
        (max (C₀ * 2 ^ (β0 + d / 2)) ((linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).C0 / σ0sq) *
          N ^ (β0 + d / 2) * (1 + ‖ω‖) ^ (-(β0 + d / 2))) := by
  set P := linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0
  set c := P.C0 / σ0sq
  have hc : 0 ≤ c := by have := P.C0_pos; positivity
  set s' := β0 + (d : ℝ) / 2
  set δ := β0 - (d : ℝ) / 2
  have hdlt : (d : ℝ) < 2 * β0 := by have := P.dim_lt; simpa [P, linkNlBeta] using this
  have hδ : 0 ≤ δ := by simp only [δ]; linarith
  have hs' : 0 ≤ s' := by have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; simp only [s']; linarith
  have h2β : 2 * β0 = s' + δ := by simp only [s', δ]; ring
  set x := ‖ω‖
  have hx : 0 ≤ x := norm_nonneg _
  set t := 1 + x
  have ht1 : 1 ≤ t := by simp only [t]; linarith
  have ht0 : 0 < t := by linarith
  have hN0 : 0 < N := by linarith
  set T := 1 + N
  have hT0 : 0 < T := by simp only [T]; linarith
  set e := 2 * εn n * k
  have hk' : (k : ℝ) ≤ 4 := by exact_mod_cast hk
  have he0 : 0 ≤ e := mul_nonneg (mul_nonneg (by norm_num) (hε0 n)) (Nat.cast_nonneg _)
  have heδ : e ≤ δ := by
    have := hεb n; have := hε0 n
    have : 2 * εn n * k ≤ 8 * εn n := by nlinarith
    simp only [e, δ]; linarith
  have hq : ((1 + ‖ω‖) ^ (2 * εn n)) ^ k = t ^ e := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht0.le]
  rw [hq]
  have hTe : T ^ e ≤ Real.exp 8 := by
    rw [Real.rpow_def_of_pos hT0]
    refine Real.exp_le_exp.2 ?_
    have hl : 0 ≤ Real.log T := Real.log_nonneg (by simp only [T]; linarith)
    have : Real.log T * e ≤ 8 * (εn n * Real.log T) := by
      have := hε0 n
      have : 2 * εn n * k * Real.log T ≤ 8 * εn n * Real.log T := by
        refine mul_le_mul_of_nonneg_right ?_ hl; nlinarith
      simp only [e]; linarith
    linarith
  have hw0 : 0 ≤ min C₀ ((K n : ℝ) * P.f0 ω / σ0sq) :=
    le_min hC₀ (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le) hσ.le)
  have hwC : min C₀ ((K n : ℝ) * P.f0 ω / σ0sq) ≤ C₀ := min_le_left _ _
  have hwA : min C₀ ((K n : ℝ) * P.f0 ω / σ0sq) ≤ c * N ^ (2 * β0) * t ^ (-(2 * β0)) := by
    refine (min_le_right _ _).trans ?_
    have hf : P.f0 ω ≤ P.C0 * t ^ (-(2 * β0)) := P.hi ω
    rw [hK]
    calc N ^ (2 * β0) * P.f0 ω / σ0sq ≤ N ^ (2 * β0) * (P.C0 * t ^ (-(2 * β0))) / σ0sq :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hf (by positivity)) hσ.le
      _ = c * N ^ (2 * β0) * t ^ (-(2 * β0)) := by simp only [c]; ring
  have hA0 : 0 ≤ max (C₀ * 2 ^ s') c := le_max_of_le_right hc
  rcases le_or_gt x N with hxN | hxN
  · -- low frequencies
    have htT : t ≤ T := by simp only [t, T]; linarith
    have hte : t ^ e ≤ Real.exp 8 := (Real.rpow_le_rpow ht0.le htT he0).trans hTe
    have hC1 : C₀ ≤ max C₀ c := le_max_left _ _
    have hC2 : C₀ ≤ max (C₀ * 2 ^ s') c * N ^ s' * t ^ (-s') := by
      have ht2 : t ≤ 2 * N := by simp only [t]; linarith
      have hts : t ^ s' ≤ 2 ^ s' * N ^ s' := by
        rw [← Real.mul_rpow (by norm_num) hN0.le]; exact Real.rpow_le_rpow ht0.le ht2 hs'
      have hinv : t ^ (-s') * t ^ s' = 1 := by
        rw [← Real.rpow_add ht0]; simp
      have htp : 0 < t ^ (-s') := Real.rpow_pos_of_pos ht0 _
      calc C₀ = C₀ * (t ^ (-s') * t ^ s') := by rw [hinv, mul_one]
        _ ≤ C₀ * (t ^ (-s') * (2 ^ s' * N ^ s')) := by gcongr
        _ = (C₀ * 2 ^ s') * N ^ s' * t ^ (-s') := by ring
        _ ≤ max (C₀ * 2 ^ s') c * N ^ s' * t ^ (-s') := by
            gcongr; exact le_max_left _ _
    calc t ^ e * min C₀ ((K n : ℝ) * P.f0 ω / σ0sq) ≤ Real.exp 8 * C₀ :=
          mul_le_mul hte hwC hw0 (Real.exp_pos _).le
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_min hC1 hC2) (Real.exp_pos _).le
  · -- high frequencies
    have hTt : T ≤ t := by simp only [t, T]; linarith
    have hNT : N ≤ T := by simp only [T]; linarith
    have hsplit : t ^ e * t ^ (-(2 * β0)) = t ^ (-s') * t ^ (e - δ) := by
      rw [← Real.rpow_add ht0, ← Real.rpow_add ht0, h2β]; congr 1; ring
    have h1 : t ^ (e - δ) ≤ T ^ (e - δ) := Real.rpow_le_rpow_of_nonpos hT0 hTt (by linarith)
    have h2 : T ^ (e - δ) ≤ Real.exp 8 * N ^ (-δ) := by
      rw [sub_eq_add_neg, Real.rpow_add hT0]
      exact mul_le_mul hTe (Real.rpow_le_rpow_of_nonpos hN0 hNT (by linarith)) (by positivity) (by positivity)
    have hNs : N ^ (2 * β0) * N ^ (-δ) = N ^ s' := by
      rw [← Real.rpow_add hN0, h2β]; congr 1; ring
    have hmain : t ^ e * min C₀ ((K n : ℝ) * P.f0 ω / σ0sq) ≤ Real.exp 8 * (c * N ^ s' * t ^ (-s')) := by
      calc t ^ e * min C₀ ((K n : ℝ) * P.f0 ω / σ0sq) ≤ t ^ e * (c * N ^ (2 * β0) * t ^ (-(2 * β0))) :=
            mul_le_mul_of_nonneg_left hwA (by positivity)
        _ = c * N ^ (2 * β0) * (t ^ (-s') * t ^ (e - δ)) := by rw [← hsplit]; ring
        _ ≤ c * N ^ (2 * β0) * (t ^ (-s') * (Real.exp 8 * N ^ (-δ))) := by
            gcongr; exact h1.trans h2
        _ = Real.exp 8 * (c * (N ^ (2 * β0) * N ^ (-δ)) * t ^ (-s')) := by ring
        _ = Real.exp 8 * (c * N ^ s' * t ^ (-s')) := by rw [hNs]
    refine hmain.trans (mul_le_mul_of_nonneg_left (le_min ?_ ?_) (Real.exp_pos _).le)
    · have hle : N ^ s' * t ^ (-s') ≤ 1 := by
        have h3 : t ^ (-s') ≤ N ^ (-s') := Real.rpow_le_rpow_of_nonpos hN0 (by linarith) (by linarith)
        calc N ^ s' * t ^ (-s') ≤ N ^ s' * N ^ (-s') := by gcongr
          _ = 1 := by rw [← Real.rpow_add hN0]; simp
      calc c * N ^ s' * t ^ (-s') = c * (N ^ s' * t ^ (-s')) := by ring
        _ ≤ c * 1 := by gcongr
        _ ≤ max C₀ c := by rw [mul_one]; exact le_max_right _ _
    · gcongr; exact le_max_right _ _

/-- **The two moment bounds** for the affine-link field envelopes: `∫m_b²w ≤ CN^d`, `∫m_b⁴w ≤ C(2+log N)²N^d`
whenever `N ≥ 1`, `L = log N`, `K = N^{2β₀}`, `εₙ log(1+N) ≤ 1`. -/
theorem affFieldEnv_moments (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ) (σ0sq : ℝ) (hσ : 0 < σ0sq) (εn : ℕ → ℝ)
    (hε0 : ∀ n, 0 ≤ εn n) (hεb : ∀ n, εn n ≤ (2 * β0 - d) / 16) (C₀ : ℝ) (hC₀ : 0 ≤ C₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (N : ℝ), 1 ≤ N → L n = Real.log N → (K n : ℝ) = N ^ (2 * β0) →
      εn n * Real.log (1 + N) ≤ 1 → ∀ b : Fin (2 + 1),
      ∫ ω, affFieldEnv a η0 L εn n b ω ^ 2 *
        min C₀ ((K n : ℝ) * (linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).f0 ω / σ0sq) ≤ C * N ^ d ∧
      ∫ ω, affFieldEnv a η0 L εn n b ω ^ 4 *
        min C₀ ((K n : ℝ) * (linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).f0 ω / σ0sq) ≤
          C * (2 + Real.log N) ^ 2 * N ^ d := by
  set P := linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0
  set c := P.C0 / σ0sq
  have hc : 0 ≤ c := by have := P.C0_pos; positivity
  set s' := β0 + (d : ℝ) / 2
  have hdlt : (d : ℝ) < 2 * β0 := by have := P.dim_lt; simpa [P, linkNlBeta] using this
  have hs2 : 2 * (s' / 2) = s' := by ring
  have hfin : (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) = d := by simp
  have hβ : (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) < 2 * (s' / 2) := by
    rw [hfin, hs2]; simp only [s']; linarith
  have hd' : 1 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := by simpa using hd
  obtain ⟨Cm, hCm, hmom⟩ := logEnv_moments_density (volume : Measure (EuclideanSpace ℝ (Fin d))) hd' hβ
    (le_max_of_le_left hC₀ : 0 ≤ max C₀ c) (le_max_of_le_right hc : 0 ≤ max (C₀ * 2 ^ s') c)
  set Cs := affCst a η0 ((2 * β0 - d) / 16)
  have hCs : 0 ≤ Cs := affCst_nonneg a η0 _
  refine ⟨(Cs ^ 2 + Cs ^ 4) * Real.exp 8 * Cm, by positivity, fun n N hN hL hK hεN b => ?_⟩
  have hN0 : 0 < N := by linarith
  set W : EuclideanSpace ℝ (Fin d) → ℝ := fun ω => min (max C₀ c) (max (C₀ * 2 ^ s') c * N ^ s' * (1 + ‖ω‖) ^ (-s'))
  have hWm : Measurable W := by
    show Measurable fun ω : EuclideanSpace ℝ (Fin d) =>
      min (max C₀ c) (max (C₀ * 2 ^ s') c * N ^ s' * (1 + ‖ω‖) ^ (-s'))
    fun_prop
  have hW0 : ∀ ω, 0 ≤ W ω := fun ω => le_min (le_max_of_le_left hC₀) (by
    have : 0 ≤ max (C₀ * 2 ^ s') c := le_max_of_le_right hc; positivity)
  have hWC : ∀ ω, W ω ≤ max C₀ c := fun ω => min_le_left _ _
  have hWA : ∀ ω, W ω ≤ max (C₀ * 2 ^ s') c * N ^ (2 * (s' / 2)) * (1 + ‖ω‖) ^ (-(2 * (s' / 2))) := fun ω => by
    rw [hs2]; exact min_le_right _ _
  obtain ⟨h2, h4⟩ := hmom N W hN hWm hW0 hWC hWA
  rw [hfin, Real.rpow_natCast] at h2 h4
  set w : EuclideanSpace ℝ (Fin d) → ℝ := fun ω => min C₀ ((K n : ℝ) * P.f0 ω / σ0sq)
  have hw0 : ∀ ω, 0 ≤ w ω := fun ω =>
    le_min hC₀ (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le) hσ.le)
  -- the pointwise bound for `k ≤ 4`
  have hpt : ∀ k : ℕ, k ≤ 4 → ∀ ω, affFieldEnv a η0 L εn n b ω ^ k * w ω ≤
      (Cs ^ k * Real.exp 8) * (lamE N⁻¹ ω ^ k * W ω) := fun k hk ω => by
    have hF0 := affFieldEnv_nonneg a η0 L εn hε0 n b ω
    have hF := affFieldEnv_le_lamE a ha η0 L εn ((2 * β0 - d) / 16) hε0 hεb n N hN0 hL b ω
    have hwt := affPow_weight_le a ha hdm hmβ τ0 η0 K σ0sq hσ εn hε0 hεb C₀ hC₀ n N hN hK hεN k hk ω
    calc affFieldEnv a η0 L εn n b ω ^ k * w ω
        ≤ (Cs * (1 + ‖ω‖) ^ (2 * εn n) * lamE N⁻¹ ω) ^ k * w ω :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hF0 hF k) (hw0 ω)
      _ = Cs ^ k * lamE N⁻¹ ω ^ k * (((1 + ‖ω‖) ^ (2 * εn n)) ^ k * w ω) := by ring
      _ ≤ Cs ^ k * lamE N⁻¹ ω ^ k * (Real.exp 8 * W ω) := by
          have := one_le_lamE N⁻¹ ω
          exact mul_le_mul_of_nonneg_left hwt (by positivity)
      _ = (Cs ^ k * Real.exp 8) * (lamE N⁻¹ ω ^ k * W ω) := by ring
  have hmeasF : ∀ k : ℕ, AEStronglyMeasurable (fun ω => affFieldEnv a η0 L εn n b ω ^ k * w ω) volume := fun k =>
    (((measurable_affFieldEnv a η0 L εn n b).pow_const k).mul
      (measurable_const.min ((measurable_const.mul P.f0_meas).div_const _))).aestronglyMeasurable
  -- from the lower integral to the integral
  have hint : ∀ k : ℕ, k ≤ 4 → ∀ B : ℝ, 0 ≤ B →
      ∫⁻ ω, ENNReal.ofReal (lamE N⁻¹ ω ^ k * W ω) ≤ ENNReal.ofReal B →
      ∫ ω, affFieldEnv a η0 L εn n b ω ^ k * w ω ≤ (Cs ^ k * Real.exp 8) * B := fun k hk B hB hle => by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun ω =>
      mul_nonneg (pow_nonneg (affFieldEnv_nonneg a η0 L εn hε0 n b ω) k) (hw0 ω)) (hmeasF k)]
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
    calc ∫⁻ ω, ENNReal.ofReal (affFieldEnv a η0 L εn n b ω ^ k * w ω)
        ≤ ∫⁻ ω, ENNReal.ofReal (Cs ^ k * Real.exp 8) * ENNReal.ofReal (lamE N⁻¹ ω ^ k * W ω) :=
          lintegral_mono fun ω => by
            rw [← ENNReal.ofReal_mul (by positivity)]; exact ENNReal.ofReal_le_ofReal (hpt k hk ω)
      _ = ENNReal.ofReal (Cs ^ k * Real.exp 8) * ∫⁻ ω, ENNReal.ofReal (lamE N⁻¹ ω ^ k * W ω) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (Cs ^ k * Real.exp 8) * ENNReal.ofReal B := by gcongr
      _ = ENNReal.ofReal ((Cs ^ k * Real.exp 8) * B) := (ENNReal.ofReal_mul (by positivity)).symm
  have hNd : 0 ≤ N ^ d := by positivity
  have hΛ : 0 ≤ (2 + Real.log N) ^ 2 := sq_nonneg _
  have e8 : 0 ≤ Real.exp 8 := (Real.exp_pos _).le
  constructor
  · refine (hint 2 (by norm_num) _ (by positivity) h2).trans ?_
    have : Cs ^ 2 ≤ Cs ^ 2 + Cs ^ 4 := by have : 0 ≤ Cs ^ 4 := by positivity
                                          linarith
    calc Cs ^ 2 * Real.exp 8 * (Cm * N ^ d) = (Cs ^ 2 * Real.exp 8 * Cm) * N ^ d := by ring
      _ ≤ ((Cs ^ 2 + Cs ^ 4) * Real.exp 8 * Cm) * N ^ d := by gcongr
  · refine (hint 4 le_rfl _ (by positivity) h4).trans ?_
    have : Cs ^ 4 ≤ Cs ^ 2 + Cs ^ 4 := by have : 0 ≤ Cs ^ 2 := by positivity
                                          linarith
    calc Cs ^ 4 * Real.exp 8 * (Cm * (2 + Real.log N) ^ 2 * N ^ d) =
          (Cs ^ 4 * Real.exp 8 * Cm) * (2 + Real.log N) ^ 2 * N ^ d := by ring
      _ ≤ ((Cs ^ 2 + Cs ^ 4) * Real.exp 8 * Cm) * (2 + Real.log N) ^ 2 * N ^ d := by gcongr

lemma affFieldEnv_last (L : ℕ → ℝ) (εn : ℕ → ℝ) (n : ℕ) (ω : EuclideanSpace ℝ (Fin d)) :
    affFieldEnv a η0 L εn n (Fin.last 2) ω = 0 := by
  unfold affFieldEnv; simp [Fin.ext_iff]

/-- **`hI2` and `hI4` for the affine-link family, natural norming** (`prop:nlbeta`(b)): `Δ_b²∫m_b²w ≤ C` and
`Δ_b⁴∫m_b⁴w → 0`, from `affFieldEnv_moments`, `Δ_b² ≍ N^{-d}` and `εₙ log(1+N) ≤ 1` eventually. -/
theorem affFamily_nat_hI2_hI4 (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ)
    (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (hL : ∀ n, L n = Lsc β0 (K n))
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hDi : (interior D).Nonempty)
    (hxD : ∀ n j, xd n j ∈ D)
    (hx : ∀ n, Function.Injective (xd n)) (A : P2Atoms (2 + 1) r K) (hK : Tendsto K atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D, ∃ i, dist (xd n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ)))) :
    (∀ C₀ : ℝ, 0 ≤ C₀ → ∃ C : ℝ, ∀ᶠ n in atTop, ∀ b : Fin (2 + 1),
      (linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).natΔ L K xd σ0sq n b ^ 2 * ∫ ω,
      affFieldEnv a η0 L (affEps ((linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) ((2 * β0 - d) / 16))
        n b ω ^ 2 * min C₀ ((K n : ℝ) * (linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).f0 ω / σ0sq) ≤ C) ∧
    (∀ C₀ : ℝ, 0 ≤ C₀ → ∀ b : Fin (2 + 1), Tendsto (fun n =>
      (linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).natΔ L K xd σ0sq n b ^ 4 * ∫ ω,
      affFieldEnv a η0 L (affEps ((linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) ((2 * β0 - d) / 16))
        n b ω ^ 4 * min C₀ ((K n : ℝ) * (linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).f0 ω / σ0sq))
        atTop (𝓝 0)) := by
  set P := linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0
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
  have hεN := eventually_mul_log_le_one hd hNt hε0 hεΔ hΔ1
  have hjet : ∀ᶠ n in atTop, ∀ j : Fin 2, Δ n (Fin.castSucc j) ^ 2 * N n ^ d ≤ C₁ :=
    hev.mono fun n hn j => (hn j).2
  have hC₁ : ∀ᶠ n in atTop, 0 ≤ C₁ := hev.mono fun n hn => le_trans (by positivity) ((hn 0).1.trans (hn 0).2)
  constructor
  · intro C₀ hC₀
    obtain ⟨C, hC, hmom⟩ := affFieldEnv_moments a ha hdm hmβ τ0 η0 hd L K σ0sq hσ εn hε0 hεb C₀ hC₀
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
    · obtain ⟨C, hC, hmom⟩ := affFieldEnv_moments a ha hdm hmβ τ0 η0 hd L K σ0sq hσ εn hε0 hεb C₀ hC₀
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

open GaussianLean.Taper in
/-- **`HypNlBetaLocal` for the affine-link Matérn family, natural norming, concrete representation**
(`prop:nlbeta`(b)): `nlbeta_hypNlBetaLocal_affFamily_nat'` with `hI2`, `hI4` discharged
(`affFamily_nat_hI2_hI4`). The only remaining input is `hH` (the non-local atoms on `H`). -/
theorem nlbeta_hypNlBetaLocal_affFamily_natI (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ)
    (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (hL : ∀ n, L n = Lsc β0 (K n))
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hDi : (interior D).Nonempty)
    (hxD : ∀ n j, xd n j ∈ D)
    (hx : ∀ n, Function.Injective (xd n)) (A : P2Atoms (2 + 1) r K) (hK : Tendsto K atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D, ∃ i, dist (xd n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))))
    {cK : ℝ} (hcK : 0 < cK) (hKn : ∀ᶠ n : ℕ in atTop, cK * (n : ℝ) ≤ (K n : ℝ))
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
    Ds.HypNlBetaLocal (fun n => (K n : ℝ)) H := by
  obtain ⟨hI2, hI4⟩ := affFamily_nat_hI2_hI4 a ha hdm hmβ τ0 η0 hd L K xd σ0sq hσ hL hD hDi hxD hx A hK hfill
  exact nlbeta_hypNlBetaLocal_affFamily_nat' a ha hdm hmβ τ0 η0 hd L K xd σ0sq hσ hL hD hDi hxD hx A hK hfill
    hcK hKn hI2 hI4 H hH Ds hCm hmenv

end MLEJets.NlBeta
