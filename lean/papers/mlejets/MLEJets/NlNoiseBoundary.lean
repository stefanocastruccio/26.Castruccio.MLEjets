import MLEJets.Skeleton.Part2
import MLEJets.Bridge.IdentifyP2
import GaussianLean.Traces.NoiseInformation
/-!
# `prop:nlnoise` and `prop:nlboundary`: noise variance, decoupling, boundary coefficients

Paper: `supp/part2.tex`, Proposition `prop:nlnoise` ("Noise variance and decoupling, every design") with its
proof, and Proposition `prop:nlboundary` ("Boundary coefficients on designs without large gaps") with the
paragraphs *`σ_ε²` known* and *`σ_ε²` unknown* of the joint proof with `prop:nlorders`.

The model is the paper's Gaussian model at `η₀` (`P2IsCovAt M Sig dSig`), with `Σ^ε = Sig n 0 = Σ_f + σ_ε²I`,
`Σ_f ⪰ 0`, and the noise coordinate `e` with `∂_εΣ = I` (`dSig n e = 1`).

* `P2_nlnoise_finite` (every `n`, every design, class 1): `I_{n,εε} = ½tr{(Σ^ε)^{-2}}`,
  `0 ≤ n/(2σ⁴) - I_{n,εε} ≤ σ^{-4}tr{Σ_f(Σ^ε)^{-1}}`, and `|I_{n,aε}| ≤ (2σ²)^{-1}(tr{(Σ^ε)⁻¹Σ_a⁺} + tr{(Σ^ε)⁻¹Σ_a⁻})`
  for any splitting `Σ_a = Σ_a⁺ - Σ_a⁻` into positive semidefinite parts (the matrix form of
  `tr(ΠS⁺Π S_ε) ≤ ‖S_ε‖_op tr(ΠS⁺Π)`); from `GaussianLean.noise_trace_gap`, `GaussianLean.abs_trace_inv_mul_inv_sub_le`.
* `P2_prop_nlnoise`: the statement of `prop:nlnoise` from the named input `P2NlNoiseInputs` (`lem:nlmass` and
  `lem:gdhs`(a)): `I_{n,εε}/(n/(2σ⁴)) → 1` with `|ratio - 1| ≤ 2C N_n^d/n`; `|I_{n,aε}| ≤ C∫_{|ω|≤N_n}w_{γ_a}`;
  and, if `I_{n,aa} ≥ c∫_{|ω|≤N_n}w_{γ_a}²`, the normalized entry is `O[{(∫w_γ)²/(n∫w_γ²)}^{1/2}]`, `→ 0`.
  `P2_nlnoise_rate_lt`, `P2_nlnoise_rate_eq`: the rates `O{(N_n^d/n)^{1/2}}` (`γ_a < d/2`) and
  `O[{N_n^d/(n log N_n)}^{1/2}]` (`γ_a = d/2`) from the orders of the two integrals.
* `P2_nlboundary_known` (*`σ_ε²` known*): the order of limits (`n → ∞`, then `R → ∞`, `η → 0`, `M → ∞`, `χ ↑ 1_D`)
  in the displayed lower bound of the proof (named input: the display, `lem:tv-sum`(d) for Construction 2 with
  the efficient-information step of `gd-thm:lower`; and `log K' ≥ (1/(2β) - o(1))log n - log M`).
* `P2_nlbdry_cross`: `(vᵀI_{·ε})² ≤ δₙ·vᵀIₙv·I_{n,εε}` with `δₙ → 0` uniformly in the jet span, from
  `prop:nlnoise`, `vᵀIₙv ≥ cB(v)` and the orders (Cauchy–Schwarz step of the proof).
* `P2_prop_nlboundary`: `I_{n,JJ}` and the efficient information about `θ_J` (other jet coordinates and `σ_ε²`
  unknown, `P2effInfo`) are both `K₀ log N_n{1+o(1)}`, `K₀ = |D|A|S^{d-1}|/{2(2π)^d}` (Schur step `P2_schur`,
  `GaussianLean.quad_split_coord`; upper bound by `P2_limsup_order`).
* `P2_prop_nlboundary_covAt`: the same for the model, all inputs assembled.
-/

namespace GaussianLean.Skeleton
noncomputable section
open Filter Topology Matrix

variable {q r : ℕ}

/-! ## `prop:nlnoise` -/

section Noise

variable {M : P2Model q r} {Sig : ∀ n, P2Vec q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
  {dSig : ∀ n, Fin q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}

/-- **`prop:nlnoise`, finite-`n` part (every design; class 1).** With `Σ^ε = Σ_f + sI` (`s = σ_ε² > 0`,
`Σ_f ⪰ 0`) and `∂_εΣ = I`: `I_{n,εε} = ½tr{(Σ^ε)^{-2}}`, `0 ≤ n/(2s²) - I_{n,εε} ≤ s^{-2}tr{Σ_f(Σ^ε)^{-1}}`; and for
`Σ_a = A⁺ - A⁻` with `A^± ⪰ 0`, `|I_{n,aε}| ≤ (2s)^{-1}(tr{(Σ^ε)⁻¹A⁺} + tr{(Σ^ε)⁻¹A⁻})`. -/
theorem P2_nlnoise_finite (hcov : MLEJets.Bridge.P2IsCovAt M Sig dSig) (e : Fin q)
    (F : ∀ n, Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ) {s : ℝ} (hs : 0 < s)
    (hSig : ∀ n, Sig n 0 = F n + s • 1) (hF : ∀ n, (F n).PosSemidef) (hde : ∀ n, dSig n e = 1) (n : ℕ) :
    (M.Info n 0 M.η0 e e = ((Sig n 0)⁻¹ * (Sig n 0)⁻¹).trace / 2 ∧
      0 ≤ (M.N n : ℝ) / (2 * s ^ 2) - M.Info n 0 M.η0 e e ∧
      (M.N n : ℝ) / (2 * s ^ 2) - M.Info n 0 M.η0 e e ≤ (F n * (Sig n 0)⁻¹).trace / s ^ 2) ∧
    ∀ a (Ap Am : Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ), Ap.PosSemidef → Am.PosSemidef → dSig n a = Ap - Am →
      |M.Info n 0 M.η0 a e| ≤ (2 * s)⁻¹ * (((Sig n 0)⁻¹ * Ap).trace + ((Sig n 0)⁻¹ * Am).trace) := by
  have hI : ∀ a b, M.Info n 0 M.η0 a b = ((Sig n 0)⁻¹ * dSig n a * (Sig n 0)⁻¹ * dSig n b).trace / 2 := by
    intro a b; rw [hcov.Info_eq n]; rfl
  have hee : M.Info n 0 M.η0 e e = ((Sig n 0)⁻¹ * (Sig n 0)⁻¹).trace / 2 := by
    rw [hI, hde, Matrix.mul_one, Matrix.mul_one]
  have hle : (Sig n 0 - s • 1).PosSemidef := by rw [hSig, add_sub_cancel_right]; exact hF n
  obtain ⟨g0, g1⟩ := GaussianLean.noise_trace_gap (hF n) hs
  rw [← hSig] at g0 g1
  refine ⟨⟨hee, ?_, ?_⟩, fun a Ap Am hAp hAm hda => ?_⟩
  · rw [hee]
    have : (M.N n : ℝ) / (2 * s ^ 2) - ((Sig n 0)⁻¹ * (Sig n 0)⁻¹).trace / 2 =
        ((M.N n : ℝ) / s ^ 2 - ((Sig n 0)⁻¹ * (Sig n 0)⁻¹).trace) / 2 := by ring
    rw [this]; linarith
  · rw [hee]
    have : (M.N n : ℝ) / (2 * s ^ 2) - ((Sig n 0)⁻¹ * (Sig n 0)⁻¹).trace / 2 =
        ((M.N n : ℝ) / s ^ 2 - ((Sig n 0)⁻¹ * (Sig n 0)⁻¹).trace) / 2 := by ring
    rw [this]
    have e2 : 2 / s ^ 2 * (F n * (Sig n 0)⁻¹).trace / 2 = (F n * (Sig n 0)⁻¹).trace / s ^ 2 := by ring
    linarith
  · rw [hI, hde, Matrix.mul_one, hda]
    have h := GaussianLean.abs_trace_inv_mul_inv_sub_le hs (hcov.Sig_pd n 0) hle hAp hAm
    rw [abs_div, abs_two]
    have e2 : (2 * s)⁻¹ = s⁻¹ / 2 := by rw [mul_inv]; ring
    rw [e2, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right h (by norm_num)

/-- **Named input of `prop:nlnoise`** (`lem:nlmass` with `lem:gdhs`(a); `Nd n = N_n^d`,
`menv1 n a = ∫_{|ω|≤N_n}(1+|ω|)^{-γ_a}dω`):
* `mass` — `tr{Σ_f(Σ^ε)^{-1}} = μ^ε_T(ℝ^d) ≤ CN_n^d` (`lem:nlmass`);
* `split` — for each jet coordinate `a ≠ e`, `Σ_a = Σ[s_a⁺f] - Σ[s_a⁻f]` with both parts positive semidefinite (covariance
  matrices of the nonnegative densities `s_a^±f`) and `tr{(Σ^ε)⁻¹Σ[s_a^±f]} = ∫s_a^±dμ^ε_T` (`lem:gdhs`(a)), so that their
  sum is at most `C∫_{|ω|≤N_n}(1+|ω|)^{-γ_a}` (`lem:nlmass`, `|s_a| ≤ Cw_{γ_a}`). -/
structure P2NlNoiseInputs (M : P2Model q r) (Sig : ∀ n, P2Vec q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ)
    (dSig : ∀ n, Fin q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ) (e : Fin q)
    (F : ∀ n, Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ) (Nd : ℕ → ℝ) (menv1 : ℕ → Fin q → ℝ) (C : ℝ) : Prop where
  mass : ∀ᶠ n in atTop, (F n * (Sig n 0)⁻¹).trace ≤ C * Nd n
  split : ∀ a, a ≠ e → ∀ᶠ n in atTop, ∃ Ap Am : Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ,
    Ap.PosSemidef ∧ Am.PosSemidef ∧ dSig n a = Ap - Am ∧
    ((Sig n 0)⁻¹ * Ap).trace + ((Sig n 0)⁻¹ * Am).trace ≤ C * menv1 n a

/-- **`prop:nlnoise`** (every design), from the named input `P2NlNoiseInputs` (`lem:nlmass`, `lem:gdhs`(a)):
(i) `|I_{n,εε}/(n/(2σ⁴)) - 1| ≤ 2C N_n^d/n` eventually, so `I_{n,εε} = n/(2σ⁴){1+O(N_n^d/n)}` and, if
`N_n^d/n → 0`, `I_{n,εε}/(n/(2σ⁴)) → 1`;
(ii) `|I_{n,aε}| ≤ (C/(2σ²))∫_{|ω|≤N_n}(1+|ω|)^{-γ_a}` for every jet coordinate `a`;
(iii) if `I_{n,aa} ≥ c∫_{|ω|≤N_n}(1+|ω|)^{-2γ_a} = c·menv2` (`menv2 > 0`) and `N_n^d/n → 0`, then eventually
`|I_{n,aε}/(I_{n,aa}I_{n,εε})^{1/2}| ≤ K{(∫w_γ)²/(n∫w_γ²)}^{1/2}` with `K = |C|/c^{1/2}`, and the ratio tends to
zero when `(∫w_γ)²/(n∫w_γ²) → 0`. -/
theorem P2_prop_nlnoise (hcov : MLEJets.Bridge.P2IsCovAt M Sig dSig) (e : Fin q)
    (F : ∀ n, Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ) {s : ℝ} (hs : 0 < s)
    (hSig : ∀ n, Sig n 0 = F n + s • 1) (hF : ∀ n, (F n).PosSemidef) (hde : ∀ n, dSig n e = 1)
    (Nd : ℕ → ℝ) (menv1 : ℕ → Fin q → ℝ) {C : ℝ} (hin : P2NlNoiseInputs M Sig dSig e F Nd menv1 C)
    (hNpos : ∀ᶠ n in atTop, 0 < M.N n) (hm1 : ∀ n a, 0 ≤ menv1 n a) :
    (∀ᶠ n in atTop, |M.Info n 0 M.η0 e e / ((M.N n : ℝ) / (2 * s ^ 2)) - 1| ≤ 2 * C * (Nd n / M.N n)) ∧
    (Tendsto (fun n => Nd n / M.N n) atTop (𝓝 0) →
      Tendsto (fun n => M.Info n 0 M.η0 e e / ((M.N n : ℝ) / (2 * s ^ 2))) atTop (𝓝 1)) ∧
    (∀ a, a ≠ e → ∀ᶠ n in atTop, |M.Info n 0 M.η0 a e| ≤ C / (2 * s) * menv1 n a) ∧
    (∀ a, a ≠ e → ∀ (menv2 : ℕ → ℝ) (c : ℝ), 0 < c → (∀ᶠ n in atTop, 0 < menv2 n) →
      (∀ᶠ n in atTop, c * menv2 n ≤ M.Info n 0 M.η0 a a) → Tendsto (fun n => Nd n / M.N n) atTop (𝓝 0) →
      (∀ᶠ n in atTop, |M.Info n 0 M.η0 a e / Real.sqrt (M.Info n 0 M.η0 a a * M.Info n 0 M.η0 e e)| ≤
        |C| / Real.sqrt c * Real.sqrt (menv1 n a ^ 2 / (menv2 n * M.N n))) ∧
      (Tendsto (fun n => menv1 n a ^ 2 / (menv2 n * M.N n)) atTop (𝓝 0) →
        Tendsto (fun n => M.Info n 0 M.η0 a e / Real.sqrt (M.Info n 0 M.η0 a a * M.Info n 0 M.η0 e e))
          atTop (𝓝 0))) := by
  have hfin := P2_nlnoise_finite hcov e F hs hSig hF hde
  -- (i)
  have h1 : ∀ᶠ n in atTop, |M.Info n 0 M.η0 e e / ((M.N n : ℝ) / (2 * s ^ 2)) - 1| ≤ 2 * C * (Nd n / M.N n) := by
    filter_upwards [hin.mass, hNpos] with n hm hn
    obtain ⟨⟨-, g0, g1⟩, -⟩ := hfin n
    have hN : (0 : ℝ) < M.N n := by exact_mod_cast hn
    set I := M.Info n 0 M.η0 e e
    have e1 : I / ((M.N n : ℝ) / (2 * s ^ 2)) - 1 = -(((M.N n : ℝ) / (2 * s ^ 2) - I) * (2 * s ^ 2) / M.N n) := by
      field_simp; ring
    rw [e1, abs_neg, abs_of_nonneg (by positivity), div_le_iff₀ hN]
    have : ((M.N n : ℝ) / (2 * s ^ 2) - I) * (2 * s ^ 2) ≤ (F n * (Sig n 0)⁻¹).trace / s ^ 2 * (2 * s ^ 2) :=
      mul_le_mul_of_nonneg_right g1 (by positivity)
    have e2 : (F n * (Sig n 0)⁻¹).trace / s ^ 2 * (2 * s ^ 2) = 2 * (F n * (Sig n 0)⁻¹).trace := by field_simp
    have e3 : 2 * C * (Nd n / M.N n) * M.N n = 2 * (C * Nd n) := by field_simp
    linarith
  have h2 : Tendsto (fun n => Nd n / M.N n) atTop (𝓝 0) →
      Tendsto (fun n => M.Info n 0 M.η0 e e / ((M.N n : ℝ) / (2 * s ^ 2))) atTop (𝓝 1) := by
    intro hNd
    have hlim : Tendsto (fun n => 2 * C * (Nd n / M.N n)) atTop (𝓝 0) := by simpa using hNd.const_mul (2 * C)
    have := squeeze_zero_norm' (h1.mono fun n hn => by rw [Real.norm_eq_abs]; exact hn) hlim
    simpa using this.add_const 1
  -- (ii)
  have h3 : ∀ a, a ≠ e → ∀ᶠ n in atTop, |M.Info n 0 M.η0 a e| ≤ C / (2 * s) * menv1 n a := by
    intro a ha
    filter_upwards [hin.split a ha] with n ⟨Ap, Am, hAp, hAm, hda, hb⟩
    refine ((hfin n).2 a Ap Am hAp hAm hda).trans ?_
    rw [div_eq_mul_inv, mul_comm C, mul_assoc]
    exact mul_le_mul_of_nonneg_left hb (by positivity)
  refine ⟨h1, h2, h3, fun a ha menv2 c hc hm2 hlow hNd => ?_⟩
  -- (iii): `I_{n,εε} ≥ n/(4s²)` eventually
  have hee : ∀ᶠ n in atTop, (M.N n : ℝ) / (4 * s ^ 2) ≤ M.Info n 0 M.η0 e e := by
    have := (h2 hNd).eventually (lt_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num))
    filter_upwards [this, hNpos] with n hn hp
    have hN : (0 : ℝ) < (M.N n : ℝ) / (2 * s ^ 2) := by
      have : (0 : ℝ) < M.N n := by exact_mod_cast hp
      positivity
    rw [lt_div_iff₀ hN] at hn
    have : (M.N n : ℝ) / (4 * s ^ 2) = 1 / 2 * ((M.N n : ℝ) / (2 * s ^ 2)) := by field_simp; ring
    linarith
  set b : ℕ → ℝ := fun n => c * menv2 n * ((M.N n : ℝ) / (4 * s ^ 2))
  have hb : ∀ᶠ n in atTop, 0 < b n ∧ b n ≤ M.Info n 0 M.η0 a a * M.Info n 0 M.η0 e e := by
    filter_upwards [hm2, hlow, hee, hNpos] with n h0 hl he hp
    have : (0 : ℝ) < M.N n := by exact_mod_cast hp
    exact ⟨by simp only [b]; positivity, mul_le_mul hl he (by positivity) (le_trans (by positivity) hl)⟩
  set A : ℕ → ℝ := fun n => |C| / (2 * s) * menv1 n a
  have hxa : ∀ᶠ n in atTop, |M.Info n 0 M.η0 a e| ≤ A n := by
    filter_upwards [h3 a ha] with n hn
    refine hn.trans (mul_le_mul_of_nonneg_right ?_ ?_)
    · exact div_le_div_of_nonneg_right (le_abs_self C) (by positivity)
    · exact hm1 n a
  have hAb : ∀ᶠ n in atTop, A n ^ 2 / b n = (|C| / Real.sqrt c) ^ 2 *
      (menv1 n a ^ 2 / (menv2 n * M.N n)) := by
    filter_upwards [hm2, hNpos] with n h0 hp
    have : (0 : ℝ) < M.N n := by exact_mod_cast hp
    simp only [A, b]
    rw [div_pow, Real.sq_sqrt (by positivity), mul_pow, div_pow, sq_abs]
    field_simp; ring
  refine ⟨?_, fun hrate => P2_ratio_zero hxa hb ?_⟩
  · filter_upwards [hxa, hb, hAb] with n hx hbn hab
    refine (GaussianLean.abs_div_sqrt_le_of_le hx hbn.1 hbn.2).trans (le_of_eq ?_)
    rw [hab, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  · have := hrate.const_mul ((|C| / Real.sqrt c) ^ 2)
    rw [mul_zero] at this
    exact this.congr' (hAb.mono fun n hn => hn.symm)

/-- **Rates of `prop:nlnoise`, `γ_a < d/2`**: from `∫_{|ω|≤N}w_γ ≤ C₁N^{d-γ}` and `∫_{|ω|≤N}w_γ² ≥ c₂N^{d-2γ}`,
`(∫w_γ)²/(n∫w_γ²) ≤ (C₁²/c₂)N^d/n` (`P2_exponents`), so the ratio is `O{(N_n^d/n)^{1/2}}`. -/
theorem P2_nlnoise_rate_lt {N n d γ m1 m2 C₁ c₂ : ℝ} (hN : 0 < N) (hn : 0 < n) (hc₂ : 0 < c₂)
    (hm1 : 0 ≤ m1) (h1 : m1 ≤ C₁ * N ^ (d - γ)) (h2 : c₂ * N ^ (d - 2 * γ) ≤ m2) :
    m1 ^ 2 / (m2 * n) ≤ C₁ ^ 2 / c₂ * (N ^ d / n) := by
  have hp : 0 < N ^ (d - 2 * γ) := Real.rpow_pos_of_pos hN _
  have hm2 : 0 < m2 := lt_of_lt_of_le (by positivity) h2
  have e := P2_exponents N n d γ hN hn
  calc m1 ^ 2 / (m2 * n) ≤ (C₁ * N ^ (d - γ)) ^ 2 / (c₂ * N ^ (d - 2 * γ) * n) := by
        apply div_le_div₀ (by positivity) (pow_le_pow_left₀ hm1 h1 2) (by positivity)
          (mul_le_mul_of_nonneg_right h2 hn.le)
    _ = C₁ ^ 2 / c₂ * ((N ^ (d - γ)) ^ 2 / (N ^ (d - 2 * γ) * n)) := by field_simp
    _ = C₁ ^ 2 / c₂ * (N ^ d / n) := by rw [e]

/-- **Rates of `prop:nlnoise`, `γ_a = d/2`**: from `∫_{|ω|≤N}w_γ ≤ C₁N^{d/2}` and `∫_{|ω|≤N}w_γ² ≥ c₂log N`,
`(∫w_γ)²/(n∫w_γ²) ≤ (C₁²/c₂)N^d/(n log N)`, so the ratio is `O[{N_n^d/(n log N_n)}^{1/2}]`. -/
theorem P2_nlnoise_rate_eq {N n d m1 m2 C₁ c₂ : ℝ} (hN : 1 < N) (hn : 0 < n) (hc₂ : 0 < c₂)
    (hm1 : 0 ≤ m1) (h1 : m1 ≤ C₁ * N ^ (d / 2)) (h2 : c₂ * Real.log N ≤ m2) :
    m1 ^ 2 / (m2 * n) ≤ C₁ ^ 2 / c₂ * (N ^ d / (n * Real.log N)) := by
  have hl : 0 < Real.log N := Real.log_pos hN
  have hN0 : 0 < N := by linarith
  have e : (N ^ (d / 2)) ^ 2 = N ^ d := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]; norm_num
  calc m1 ^ 2 / (m2 * n) ≤ (C₁ * N ^ (d / 2)) ^ 2 / (c₂ * Real.log N * n) := by
        apply div_le_div₀ (by positivity) (pow_le_pow_left₀ hm1 h1 2) (by positivity)
          (mul_le_mul_of_nonneg_right h2 hn.le)
    _ = C₁ ^ 2 / c₂ * (N ^ d / (n * Real.log N)) := by
        rw [mul_pow, e]; field_simp

end Noise

/-! ## `prop:nlboundary` -/

/-- Directions `v` in the jet span with `v_J = 1` (`v_ε = 0`). -/
def P2jetDir {q : ℕ} (J e : Fin q) : Set (Fin q → ℝ) := {v | v J = 1 ∧ v e = 0}

/-- **Efficient information about `θ_J`** with all other coordinates unknown: `inf_{w_J = 1} wᵀIw`. -/
def P2effInfo {q : ℕ} (I : Matrix (Fin q) (Fin q) ℝ) (J : Fin q) : ℝ :=
  ⨅ w : {w : Fin q → ℝ // w J = 1}, w.1 ⬝ᵥ (I *ᵥ w.1)

/-- **`prop:nlboundary`, `σ_ε²` known: the order of limits.** Named input `hpb`, the displayed bound of the proof
(`lem:tv-sum`(d) for Construction 2 with `K' = M^{-1}h^{-d/(2β)}`, `ε_U → 0`, `ε_W ≤ CM^{-β}`, and the step *Efficient
information* of `gd-thm:lower` with the Gram condition): for `M ≥ 1`, `η ∈ (0,1]`, `R ≥ 1` and the `j`-th taper `χ_j`
(`X j = ∫χ_j²/{2(2π)^d sup χ_j²}`), uniformly in `v ∈ V`,
`vᵀIₙv ≥ X_j{1 - C_mM^{-β} - o(1)}{(1-η)A' - C_τη^{-1}τ_R² - o(1)}·log K'`; input `hlK`:
`log K' ≥ (1/(2β) - o(1))log n - log M` (`ass:design`); `τ_R → 0`; `X_j → X∞` (`χ_j ↑ 1_D`, `|∂D| = 0`, so
`X∞ = |D|/{2(2π)^d}`). Then for every `ε > 0`, eventually `vᵀIₙv ≥ (1-ε)X∞A'log N_n` on `V`, `N_n = n^{1/(2β)}`. -/
theorem P2_nlboundary_known {Qf : ℕ → (Fin q → ℝ) → ℝ} {V : Set (Fin q → ℝ)} {X : ℕ → ℝ} {τ : ℝ → ℝ}
    {lK : ℝ → ℕ → ℝ} {Xinf A' β Cm Cτ : ℝ} (hX0 : 0 < Xinf) (hA' : 0 < A') (hβ : 0 < β) (hCm : 0 ≤ Cm)
    (hX : Tendsto X atTop (𝓝 Xinf)) (hτ : Tendsto τ atTop (𝓝 0))
    (hpb : ∀ Mc : ℝ, 1 ≤ Mc → ∀ η : ℝ, 0 < η → η ≤ 1 → ∀ R : ℝ, 1 ≤ R → ∀ j : ℕ, ∃ o : ℕ → ℝ,
      Tendsto o atTop (𝓝 0) ∧ ∀ᶠ n in atTop, ∀ v ∈ V,
        X j * (1 - Cm * Mc ^ (-β) - o n) * ((1 - η) * A' - Cτ / η * τ R ^ 2 - o n) * lK Mc n ≤ Qf n v)
    (hlK : ∀ Mc : ℝ, 1 ≤ Mc → ∃ o : ℕ → ℝ, Tendsto o atTop (𝓝 0) ∧
      ∀ᶠ n : ℕ in atTop, (1 / (2 * β) - o n) * Real.log n - Real.log Mc ≤ lK Mc n) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ v ∈ V,
      (1 - ε) * (Xinf * A' * Real.log ((n : ℝ) ^ (1 / (2 * β)))) ≤ Qf n v := by
  intro ε hε
  set δ := min ε 1 / 8 with hδdef
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 / 8 := by have := min_le_right ε 1; simp only [hδdef]; linarith
  have hδε : 1 - ε ≤ 1 - 8 * δ := by have := min_le_left ε 1; simp only [hδdef]; linarith
  -- choose `M`, `R`, `j`
  obtain ⟨Mc, hM1, hMc⟩ : ∃ Mc : ℝ, 1 ≤ Mc ∧ Cm * Mc ^ (-β) ≤ δ := by
    have ht : Tendsto (fun Mc : ℝ => Cm * Mc ^ (-β)) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop hβ).const_mul Cm
    exact ((eventually_ge_atTop 1).and (ht.eventually (ge_mem_nhds hδ0))).exists
  obtain ⟨R, hR1, hR⟩ : ∃ R : ℝ, 1 ≤ R ∧ Cτ / δ * τ R ^ 2 ≤ δ * A' := by
    have ht : Tendsto (fun R => Cτ / δ * τ R ^ 2) atTop (𝓝 0) := by
      simpa using (hτ.pow 2).const_mul (Cτ / δ)
    exact ((eventually_ge_atTop 1).and (ht.eventually (ge_mem_nhds (by positivity)))).exists
  obtain ⟨j, hj⟩ : ∃ j, (1 - δ) * Xinf ≤ X j :=
    (hX.eventually (le_mem_nhds (show (1 - δ) * Xinf < Xinf by nlinarith))).exists
  obtain ⟨o, ho, hbound⟩ := hpb Mc hM1 δ hδ0 (by linarith) R hR1 j
  obtain ⟨o', ho', hlKn⟩ := hlK Mc hM1
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have e1 : ∀ᶠ n in atTop, |o n| ≤ min δ (δ * A') := by
    have h := ho.abs
    rw [abs_zero] at h
    exact h.eventually (ge_mem_nhds (by positivity))
  have e2 : ∀ᶠ n in atTop, o' n ≤ δ / (2 * β) := ho'.eventually (ge_mem_nhds (by positivity))
  have e3 : ∀ᶠ n : ℕ in atTop, Real.log Mc ≤ δ / (2 * β) * Real.log n :=
    (hlog.const_mul_atTop (by positivity)).eventually_ge_atTop _
  filter_upwards [hbound, hlKn, e1, e2, e3, eventually_ge_atTop 1] with n hb hl h1 h2 h3 hn1 v hv
  have hn : (0 : ℝ) < n := by exact_mod_cast hn1
  have hlogn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn1)
  rw [Real.log_rpow hn]
  set L := 1 / (2 * β) * Real.log n
  have hL : 0 ≤ L := by positivity
  have ho1 : |o n| ≤ δ := h1.trans (min_le_left _ _)
  have ho2 : |o n| ≤ δ * A' := h1.trans (min_le_right _ _)
  have f1 : 1 - 2 * δ ≤ 1 - Cm * Mc ^ (-β) - o n := by linarith [le_abs_self (o n)]
  have f2 : (1 - 3 * δ) * A' ≤ (1 - δ) * A' - Cτ / δ * τ R ^ 2 - o n := by linarith [le_abs_self (o n)]
  have f3 : (1 - 2 * δ) * L ≤ lK Mc n := by
    refine le_trans ?_ hl
    have : o' n * Real.log n ≤ δ / (2 * β) * Real.log n := mul_le_mul_of_nonneg_right h2 hlogn
    have k1 : (1 - 2 * δ) * L = 1 / (2 * β) * Real.log n - 2 * (δ / (2 * β) * Real.log n) := by
      simp only [L]; ring
    have k2 : (1 / (2 * β) - o' n) * Real.log n = 1 / (2 * β) * Real.log n - o' n * Real.log n := by ring
    rw [k1, k2]; linarith
  have p1 : 0 ≤ 1 - 2 * δ := by linarith
  have p2 : 0 ≤ (1 - 3 * δ) * A' := mul_nonneg (by linarith) hA'.le
  have p0 : 0 ≤ (1 - δ) * Xinf := mul_nonneg (by linarith) hX0.le
  have hprod : (1 - δ) * Xinf * (1 - 2 * δ) * ((1 - 3 * δ) * A') * ((1 - 2 * δ) * L) ≤
      X j * (1 - Cm * Mc ^ (-β) - o n) * ((1 - δ) * A' - Cτ / δ * τ R ^ 2 - o n) * lK Mc n := by
    apply mul_le_mul _ f3 (mul_nonneg p1 hL) (mul_nonneg (mul_nonneg (p0.trans hj) (p1.trans f1)) (p2.trans f2))
    apply mul_le_mul _ f2 p2 (mul_nonneg (p0.trans hj) (p1.trans f1))
    exact mul_le_mul hj f1 p1 (p0.trans hj)
  have hpoly : 1 - 8 * δ ≤ (1 - δ) * (1 - 2 * δ) * (1 - 3 * δ) * (1 - 2 * δ) := by
    nlinarith [mul_nonneg hδ0.le hδ0.le, mul_nonneg (mul_nonneg hδ0.le hδ0.le) hδ0.le,
      mul_nonneg (mul_nonneg hδ0.le hδ0.le) (show 0 ≤ 1 - 8 * δ by linarith)]
  have hK : 0 ≤ Xinf * A' * L := by positivity
  calc (1 - ε) * (Xinf * A' * L) ≤ (1 - 8 * δ) * (Xinf * A' * L) := mul_le_mul_of_nonneg_right hδε hK
    _ ≤ (1 - δ) * (1 - 2 * δ) * (1 - 3 * δ) * (1 - 2 * δ) * (Xinf * A' * L) :=
        mul_le_mul_of_nonneg_right hpoly hK
    _ = (1 - δ) * Xinf * (1 - 2 * δ) * ((1 - 3 * δ) * A') * ((1 - 2 * δ) * L) := by ring
    _ ≤ _ := hprod
    _ ≤ Qf n v := hb v hv

/-- **The cross term of `prop:nlboundary`** (*`σ_ε²` unknown*, Cauchy–Schwarz step): from `|I_{n,aε}| ≤ αₙ(a)`
(`prop:nlnoise`), `vᵀIₙv ≥ c∑_{a≠ε}v_a²bₙ(a)` on the jet span (`bₙ(a) = b_a(K')² > 0`; the argument of
`prop:nlorders` with `M = 1`), `I_{n,εε} ≥ c'n`, and `∑_{a≠ε}αₙ(a)²/(bₙ(a)·n) → 0` (the orders
`αₙ(a) ≤ CN_n^{d-γ_a}`, `bₙ(a) ≥ cN_n^{d-2γ_a}n^{-o(1)}`, `N_n^d = n^{d/(2β)}`): there is `δₙ → 0` with
`(vᵀI_{n,·ε})² ≤ δₙ·vᵀIₙv·I_{n,εε}` for all `v` with `v_ε = 0`. -/
theorem P2_nlbdry_cross {I : ℕ → Matrix (Fin q) (Fin q) ℝ} (e : Fin q) (α bb : ℕ → Fin q → ℝ) (nn : ℕ → ℝ)
    {c c' : ℝ} (hc : 0 < c) (hc' : 0 < c')
    (hα : ∀ᶠ n in atTop, ∀ a, a ≠ e → |I n a e| ≤ α n a) (hbb : ∀ᶠ n in atTop, ∀ a, a ≠ e → 0 < bb n a)
    (hlow : ∀ᶠ n in atTop, ∀ v : Fin q → ℝ, v e = 0 →
      c * ∑ a ∈ Finset.univ.erase e, v a ^ 2 * bb n a ≤ v ⬝ᵥ (I n *ᵥ v))
    (hee : ∀ᶠ n in atTop, 0 < nn n ∧ c' * nn n ≤ I n e e)
    (hrate : Tendsto (fun n => (∑ a ∈ Finset.univ.erase e, α n a ^ 2 / bb n a) / nn n) atTop (𝓝 0)) :
    ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧ ∀ᶠ n in atTop, ∀ v : Fin q → ℝ, v e = 0 →
      (v ⬝ᵥ (I n *ᵥ Pi.single e 1)) ^ 2 ≤ δ n * (v ⬝ᵥ (I n *ᵥ v)) * I n e e := by
  refine ⟨fun n => (∑ a ∈ Finset.univ.erase e, α n a ^ 2 / bb n a) / nn n / (c * c'), ?_, ?_⟩
  · simpa using hrate.div_const (c * c')
  filter_upwards [hα, hbb, hlow, hee] with n hαn hbn hlown ⟨hnn, heen⟩ v hv
  set S := ∑ a ∈ Finset.univ.erase e, α n a ^ 2 / bb n a
  set B := ∑ a ∈ Finset.univ.erase e, v a ^ 2 * bb n a
  set Q := v ⬝ᵥ (I n *ᵥ v)
  have hS : 0 ≤ S := Finset.sum_nonneg fun a ha => by
    have := hbn a (Finset.ne_of_mem_erase ha); positivity
  have hB : 0 ≤ B := Finset.sum_nonneg fun a ha => by
    have := hbn a (Finset.ne_of_mem_erase ha); positivity
  have hQ : c * B ≤ Q := hlown v hv
  have hdot : v ⬝ᵥ (I n *ᵥ Pi.single e 1) = ∑ a ∈ Finset.univ.erase e, v a * I n a e := by
    rw [mulVec_single_one, dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ e), hv, zero_mul, zero_add]
    rfl
  -- Cauchy–Schwarz
  have hcs : (v ⬝ᵥ (I n *ᵥ Pi.single e 1)) ^ 2 ≤ B * S := by
    rw [hdot]
    have h1 : |∑ a ∈ Finset.univ.erase e, v a * I n a e| ≤
        ∑ a ∈ Finset.univ.erase e, (|v a| * Real.sqrt (bb n a)) * (α n a / Real.sqrt (bb n a)) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a ha => ?_)
      have hb := hbn a (Finset.ne_of_mem_erase ha)
      have hs : 0 < Real.sqrt (bb n a) := Real.sqrt_pos.mpr hb
      rw [abs_mul]
      have : |v a| * Real.sqrt (bb n a) * (α n a / Real.sqrt (bb n a)) = |v a| * α n a := by
        field_simp
      rw [this]
      exact mul_le_mul_of_nonneg_left (hαn a (Finset.ne_of_mem_erase ha)) (abs_nonneg _)
    have h2 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ.erase e) (fun a => |v a| * Real.sqrt (bb n a))
      (fun a => α n a / Real.sqrt (bb n a))
    have e1 : ∑ a ∈ Finset.univ.erase e, (|v a| * Real.sqrt (bb n a)) ^ 2 = B :=
      Finset.sum_congr rfl fun a ha => by
        rw [mul_pow, sq_abs, Real.sq_sqrt (hbn a (Finset.ne_of_mem_erase ha)).le]
    have e2 : ∑ a ∈ Finset.univ.erase e, (α n a / Real.sqrt (bb n a)) ^ 2 = S :=
      Finset.sum_congr rfl fun a ha => by
        rw [div_pow, Real.sq_sqrt (hbn a (Finset.ne_of_mem_erase ha)).le]
    rw [e1, e2] at h2
    calc (∑ a ∈ Finset.univ.erase e, v a * I n a e) ^ 2 = |∑ a ∈ Finset.univ.erase e, v a * I n a e| ^ 2 :=
          (sq_abs _).symm
      _ ≤ (∑ a ∈ Finset.univ.erase e, (|v a| * Real.sqrt (bb n a)) * (α n a / Real.sqrt (bb n a))) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) h1 2
      _ ≤ B * S := h2
  have hQ0 : 0 ≤ Q := le_trans (mul_nonneg hc.le hB) hQ
  calc (v ⬝ᵥ (I n *ᵥ Pi.single e 1)) ^ 2 ≤ B * S := hcs
    _ ≤ (Q / c) * S := mul_le_mul_of_nonneg_right (by rw [le_div_iff₀ hc]; linarith) hS
    _ ≤ (Q / c) * S * (I n e e / (c' * nn n)) := by
        apply le_mul_of_one_le_right (by positivity)
        rw [le_div_iff₀ (by positivity)]; linarith
    _ = S / nn n / (c * c') * Q * I n e e := by field_simp

/-- **`prop:nlboundary`.** Let `Iₙ` be symmetric, `J ≠ ε` the boundary coordinate, `K₀ = |D|A|S^{d-1}|/{2(2π)^d} > 0`,
`N_n = n^{1/(2β)}`. Inputs: the lower bound with `σ_ε²` known on the jet span (`P2_nlboundary_known`); the upper bound
`I_{n,JJ} ≤ (1+ε)K₀log N_n + C_ε` (`gd-lem:bessel`(c), `eq:tr-noisyk`); the cross bound `(vᵀI_{·ε})² ≤ δₙvᵀIv·I_{εε}`,
`δₙ → 0` (`P2_nlbdry_cross`); `I_{n,εε} > 0`. Then for every `ε > 0`, eventually both `I_{n,JJ}` and the efficient
information `P2effInfo Iₙ J` lie in `[(1-ε)K₀log N_n, (1+ε)K₀log N_n]`. -/
theorem P2_prop_nlboundary {I : ℕ → Matrix (Fin q) (Fin q) ℝ} (hsym : ∀ n, (I n)ᵀ = I n) {J e : Fin q}
    (hJe : J ≠ e) {K₀ β : ℝ} (hK₀ : 0 < K₀) (hβ : 0 < β)
    (hknown : ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ v ∈ P2jetDir J e,
      (1 - ε) * (K₀ * Real.log ((n : ℝ) ^ (1 / (2 * β)))) ≤ v ⬝ᵥ (I n *ᵥ v))
    (hup : ∀ ε > 0, ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
      I n J J ≤ (1 + ε) * K₀ * Real.log ((n : ℝ) ^ (1 / (2 * β))) + C)
    {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0))
    (hcross : ∀ᶠ n in atTop, ∀ v : Fin q → ℝ, v e = 0 →
      (v ⬝ᵥ (I n *ᵥ Pi.single e 1)) ^ 2 ≤ δ n * (v ⬝ᵥ (I n *ᵥ v)) * I n e e)
    (hee : ∀ᶠ n in atTop, 0 < I n e e) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      ((1 - ε) * (K₀ * Real.log ((n : ℝ) ^ (1 / (2 * β)))) ≤ I n J J ∧
        I n J J ≤ (1 + ε) * (K₀ * Real.log ((n : ℝ) ^ (1 / (2 * β))))) ∧
      ((1 - ε) * (K₀ * Real.log ((n : ℝ) ^ (1 / (2 * β)))) ≤ P2effInfo (I n) J ∧
        P2effInfo (I n) J ≤ (1 + ε) * (K₀ * Real.log ((n : ℝ) ^ (1 / (2 * β))))) := by
  intro ε hε
  set Lg : ℕ → ℝ := fun n => Real.log ((n : ℝ) ^ (1 / (2 * β)))
  have hLg : Tendsto Lg atTop atTop := by
    have h := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop
      (show 0 < 1 / (2 * β) by positivity)
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    simp only [Lg, Function.comp]
    rw [Real.log_rpow (by exact_mod_cast hn)]
  -- upper bound on `I_{JJ}` (`P2_limsup_order`)
  have hupper := P2_limsup_order hK₀.le hLg hup (ε * K₀) (by positivity)
  -- the single direction `e_J`
  have heJ : (Pi.single J 1 : Fin q → ℝ) ∈ P2jetDir J e := by
    refine ⟨by simp, by simp [Ne.symm hJe]⟩
  have hqJ : ∀ n, (Pi.single J 1 : Fin q → ℝ) ⬝ᵥ (I n *ᵥ Pi.single J 1) = I n J J := fun n => by
    simp [mulVec_single_one, single_one_dotProduct]
  set ε' := min ε 1 / 2
  have hε' : 0 < ε' := by positivity
  have hε'1 : ε' ≤ 1 / 2 := by have := min_le_right ε 1; simp only [ε']; linarith
  have hδe : ∀ᶠ n in atTop, δ n ≤ ε' := hδ.eventually (ge_mem_nhds hε')
  filter_upwards [hknown ε' hε', hupper, hcross, hee, hδe, hLg.eventually_ge_atTop 0] with
    n hkn hun hcr hen hδn hL0
  have hK : 0 ≤ K₀ * Lg n := mul_nonneg hK₀.le hL0
  have hupJ : I n J J ≤ (1 + ε) * (K₀ * Lg n) := by
    have : (K₀ + ε * K₀) * Lg n = (1 + ε) * (K₀ * Lg n) := by ring
    linarith
  have hεε : (1 - ε) * (K₀ * Lg n) ≤ (1 - ε') * (1 - ε') * (K₀ * Lg n) := by
    apply mul_le_mul_of_nonneg_right _ hK
    have h1 := min_le_left ε 1
    have h2 : 2 * ε' = min ε 1 := by simp only [ε']; ring
    nlinarith [sq_nonneg ε']
  have hlowJ : (1 - ε) * (K₀ * Lg n) ≤ I n J J := by
    have := hkn _ heJ
    rw [hqJ] at this
    have h2 : (1 - ε') * (1 - ε') * (K₀ * Lg n) ≤ (1 - ε') * (K₀ * Lg n) := by
      have : 0 ≤ (1 - ε') * (K₀ * Lg n) := mul_nonneg (by linarith) hK
      nlinarith
    linarith
  -- lower bound for every `w` with `w_J = 1`
  have hlowW : ∀ w : {w : Fin q → ℝ // w J = 1}, (1 - ε) * (K₀ * Lg n) ≤ w.1 ⬝ᵥ (I n *ᵥ w.1) := by
    rintro ⟨w, hw⟩
    set v := Function.update w e 0
    have hv : v ∈ P2jetDir J e := ⟨by simp [v, Function.update_of_ne hJe, hw], by simp [v]⟩
    have hsplit := GaussianLean.quad_split_coord (hsym n) w e
    have hQv := hkn v hv
    have hQ0 : 0 ≤ v ⬝ᵥ (I n *ᵥ v) := le_trans (mul_nonneg (by linarith) hK) hQv
    have hsch := P2_schur (v ⬝ᵥ (I n *ᵥ v)) (v ⬝ᵥ (I n *ᵥ Pi.single e 1)) (I n e e) (w e) hen
    have hc := hcr v (by simp [v])
    have hsub : (v ⬝ᵥ (I n *ᵥ Pi.single e 1)) ^ 2 / I n e e ≤ ε' * (v ⬝ᵥ (I n *ᵥ v)) := by
      rw [div_le_iff₀ hen]
      calc _ ≤ δ n * (v ⬝ᵥ (I n *ᵥ v)) * I n e e := hc
        _ ≤ ε' * (v ⬝ᵥ (I n *ᵥ v)) * I n e e :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hδn hQ0) hen.le
    have : (1 - ε') * (1 - ε') * (K₀ * Lg n) ≤ (1 - ε') * (v ⬝ᵥ (I n *ᵥ v)) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hQv (by linarith)
    rw [hsplit]
    nlinarith
  have hbdd : BddBelow (Set.range fun w : {w : Fin q → ℝ // w J = 1} => w.1 ⬝ᵥ (I n *ᵥ w.1)) :=
    ⟨(1 - ε) * (K₀ * Lg n), by rintro _ ⟨w, rfl⟩; exact hlowW w⟩
  have heff_le : P2effInfo (I n) J ≤ I n J J := by
    have := ciInf_le hbdd ⟨Pi.single J 1, by simp⟩
    simpa [P2effInfo, hqJ] using this
  have : Nonempty {w : Fin q → ℝ // w J = 1} := ⟨⟨Pi.single J 1, by simp⟩⟩
  refine ⟨⟨hlowJ, hupJ⟩, le_ciInf hlowW, heff_le.trans hupJ⟩

/-- **`prop:nlboundary` for the paper's Gaussian model** (`P2IsCovAt`, `Σ^ε = Σ_f + σ²I`, `∂_εΣ = I`), all steps
assembled: `prop:nlnoise` (`P2_prop_nlnoise`, input `P2NlNoiseInputs`), the cross step `P2_nlbdry_cross`, the order of
limits `P2_nlboundary_known` (inputs: the display `hpb`, `hlK`, `τ_R → 0`, `X_j → X∞`), and `P2_prop_nlboundary`
(input: the upper bound `hup`). Remaining inputs besides these: `vᵀIₙv ≥ c∑_{a≠ε}v_a²b_a(K')²` on the jet span (`hlow`,
the argument of `prop:nlorders` with `M = 1`, which uses only `ass:nlnondeg`), `b_a(K')² > 0`, `N_n^d/n → 0`, and the
orders `∑_{a≠ε}(∫_{|ω|≤N_n}w_{γ_a})²/(b_a(K')²n) → 0` (`hrate`). Conclusion: `I_{n,JJ}` and the efficient information
about `θ_J` are both `X∞A'·log N_n{1+o(1)}` (`X∞A' = |D|A|S^{d-1}|/{2(2π)^d}`). -/
theorem P2_prop_nlboundary_covAt {M : P2Model q r} {Sig : ∀ n, P2Vec q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
    {dSig : ∀ n, Fin q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ} (hcov : MLEJets.Bridge.P2IsCovAt M Sig dSig)
    {J e : Fin q} (hJe : J ≠ e) (F : ∀ n, Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ) {s : ℝ} (hs : 0 < s)
    (hSig : ∀ n, Sig n 0 = F n + s • 1) (hF : ∀ n, (F n).PosSemidef) (hde : ∀ n, dSig n e = 1)
    (Nd : ℕ → ℝ) (menv1 : ℕ → Fin q → ℝ) {C : ℝ} (hin : P2NlNoiseInputs M Sig dSig e F Nd menv1 C)
    (hNpos : ∀ᶠ n in atTop, 0 < M.N n) (hm1 : ∀ n a, 0 ≤ menv1 n a)
    (hNd : Tendsto (fun n => Nd n / M.N n) atTop (𝓝 0))
    (bb : ℕ → Fin q → ℝ) {c : ℝ} (hc : 0 < c) (hbb : ∀ᶠ n in atTop, ∀ a, a ≠ e → 0 < bb n a)
    (hlow : ∀ᶠ n in atTop, ∀ v : Fin q → ℝ, v e = 0 →
      c * ∑ a ∈ Finset.univ.erase e, v a ^ 2 * bb n a ≤ v ⬝ᵥ (M.Info n 0 M.η0 *ᵥ v))
    (hrate : Tendsto (fun n => (∑ a ∈ Finset.univ.erase e, (C / (2 * s) * menv1 n a) ^ 2 / bb n a) / (M.N n : ℝ))
      atTop (𝓝 0))
    {X : ℕ → ℝ} {τ : ℝ → ℝ} {lK : ℝ → ℕ → ℝ} {Xinf A' β Cm Cτ : ℝ} (hX0 : 0 < Xinf) (hA' : 0 < A')
    (hβ : 0 < β) (hCm : 0 ≤ Cm) (hX : Tendsto X atTop (𝓝 Xinf)) (hτ : Tendsto τ atTop (𝓝 0))
    (hpb : ∀ Mc : ℝ, 1 ≤ Mc → ∀ η : ℝ, 0 < η → η ≤ 1 → ∀ R : ℝ, 1 ≤ R → ∀ j : ℕ, ∃ o : ℕ → ℝ,
      Tendsto o atTop (𝓝 0) ∧ ∀ᶠ n in atTop, ∀ v ∈ P2jetDir J e,
        X j * (1 - Cm * Mc ^ (-β) - o n) * ((1 - η) * A' - Cτ / η * τ R ^ 2 - o n) * lK Mc n ≤
          v ⬝ᵥ (M.Info n 0 M.η0 *ᵥ v))
    (hlK : ∀ Mc : ℝ, 1 ≤ Mc → ∃ o : ℕ → ℝ, Tendsto o atTop (𝓝 0) ∧
      ∀ᶠ n : ℕ in atTop, (1 / (2 * β) - o n) * Real.log n - Real.log Mc ≤ lK Mc n)
    (hup : ∀ ε > 0, ∃ C' : ℝ, ∀ᶠ n : ℕ in atTop,
      M.Info n 0 M.η0 J J ≤ (1 + ε) * (Xinf * A') * Real.log ((n : ℝ) ^ (1 / (2 * β))) + C') :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      ((1 - ε) * (Xinf * A' * Real.log ((n : ℝ) ^ (1 / (2 * β)))) ≤ M.Info n 0 M.η0 J J ∧
        M.Info n 0 M.η0 J J ≤ (1 + ε) * (Xinf * A' * Real.log ((n : ℝ) ^ (1 / (2 * β))))) ∧
      ((1 - ε) * (Xinf * A' * Real.log ((n : ℝ) ^ (1 / (2 * β)))) ≤ P2effInfo (M.Info n 0 M.η0) J ∧
        P2effInfo (M.Info n 0 M.η0) J ≤ (1 + ε) * (Xinf * A' * Real.log ((n : ℝ) ^ (1 / (2 * β))))) := by
  set I : ℕ → Matrix (Fin q) (Fin q) ℝ := fun n => M.Info n 0 M.η0
  have hsym : ∀ n, (I n)ᵀ = I n := fun n => by
    ext a b
    simp only [I, transpose_apply, hcov.Info_eq n, of_apply]
    congr 1
    rw [Matrix.mul_assoc _ _ (dSig n a), Matrix.mul_assoc _ _ (dSig n b), trace_mul_comm]
  obtain ⟨-, h2, h3, -⟩ := P2_prop_nlnoise hcov e F hs hSig hF hde Nd menv1 hin hNpos hm1
  -- `I_{n,εε} ≥ n/(4σ⁴)`
  have hee : ∀ᶠ n in atTop, 0 < (M.N n : ℝ) ∧ 1 / (4 * s ^ 2) * M.N n ≤ I n e e := by
    have := (h2 hNd).eventually (lt_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num))
    filter_upwards [this, hNpos] with n hn hp
    have hp' : (0 : ℝ) < M.N n := by exact_mod_cast hp
    have hN : (0 : ℝ) < (M.N n : ℝ) / (2 * s ^ 2) := by positivity
    rw [lt_div_iff₀ hN] at hn
    have : 1 / (4 * s ^ 2) * (M.N n : ℝ) = 1 / 2 * ((M.N n : ℝ) / (2 * s ^ 2)) := by field_simp; ring
    exact ⟨hp', by simp only [I]; linarith⟩
  have hα : ∀ᶠ n in atTop, ∀ a, a ≠ e → |I n a e| ≤ C / (2 * s) * menv1 n a := by
    refine Filter.eventually_all.2 fun a => ?_
    by_cases h : a = e
    · exact Eventually.of_forall fun _ h' => absurd h h'
    · exact (h3 a h).mono fun n hn _ => hn
  obtain ⟨δ, hδ, hcross⟩ := P2_nlbdry_cross (I := I) e (fun n a => C / (2 * s) * menv1 n a) bb
    (fun n => (M.N n : ℝ)) hc (show (0 : ℝ) < 1 / (4 * s ^ 2) by positivity) hα hbb hlow hee hrate
  have hknown := P2_nlboundary_known (Qf := fun n v => v ⬝ᵥ (I n *ᵥ v)) hX0 hA' hβ hCm hX hτ hpb hlK
  refine P2_prop_nlboundary hsym hJe (mul_pos hX0 hA') hβ (fun ε hε => ?_) hup hδ hcross
    (hee.mono fun n hn => lt_of_lt_of_le (by have := hn.1; positivity) hn.2)
  filter_upwards [hknown ε hε] with n hn v hv
  have := hn v hv
  linarith [show (1 - ε) * (Xinf * A' * Real.log ((n : ℝ) ^ (1 / (2 * β)))) =
    (1 - ε) * (Xinf * A' * Real.log ((n : ℝ) ^ (1 / (2 * β)))) from rfl]

end

end GaussianLean.Skeleton
