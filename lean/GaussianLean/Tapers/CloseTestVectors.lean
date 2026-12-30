import GaussianLean.Tapers.CloseRatio
import GaussianLean.Tapers.CubeExponentials
import GaussianLean.Tapers.SpectralRates

/-!
# `gd-lem:close`(b): combinations of test vectors

`g = χP`, `P = ∑_{n∈S} a_n e^{-i⟨(2π/L)n,·⟩}` (`tvComb`): `‖g‖₂² ≤ L^d∑|a_n|²` (`tvComb_L2_le`, from
`taper_laurent`), `‖g‖₁² ≤ ‖χ‖₂² L^d ∑|a_n|²` (`tvComb_L1_sq_le`), `𝓕g = ∑ a_n χ̌(· - (2π/L)n)` (`angFT_tvComb`),
the `𝓕g` tail by Cauchy–Schwarz (`tail_sum_shift_le`), assembled in `close_b` and, in the paper's
parametrization, `close_b_ratio`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace GaussianLean.Taper

open MeasureTheory Complex
open scoped ENNReal RealInnerProductSpace

section Tail

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- **`𝓕g` tail for a combination of shifted transforms** (Cauchy–Schwarz over the sum): if
`|Q(ω)| ≤ ∑_{n∈S} |a_n| |G(ω - k_n)|`, `|G(ζ)| ≤ C_G(1+|ζ|)^{-N}`, `|k_n| ≤ Ω/2`, `0 ≤ W ≤ 1`, `0 ≤ f ≤ C_f`, then
`∫_{|ω|≥Ω} W f |Q|² ≤ (∑|a_n|²) #S C_f C_G² 4^N (1+Ω)^{-N} ∫(1+|ω|)^{-N}`. -/
theorem tail_sum_shift_le {ι : Type*} (S : Finset ι) (a : ι → ℂ) (kk : ι → V) {Q G : V → ℂ}
    (hG : Measurable G) {CG N : ℝ} (hN : 0 ≤ N) (hGb : ∀ ζ, ‖G ζ‖ ≤ CG * (1 + ‖ζ‖) ^ (-N))
    (hQ : ∀ ω, ‖Q ω‖ ≤ ∑ n ∈ S, ‖a n‖ * ‖G (ω - kk n)‖) {Ω : ℝ} (hk : ∀ n ∈ S, ‖kk n‖ ≤ Ω / 2)
    {W f : V → ℝ} (hWm : Measurable W) (hfm : Measurable f) {Cf : ℝ} (hW0 : ∀ ω, 0 ≤ W ω)
    (hW1 : ∀ ω, W ω ≤ 1) (hf0 : ∀ ω, 0 ≤ f ω) (hf : ∀ ω, f ω ≤ Cf) :
    ∫⁻ ω in {ω : V | Ω ≤ ‖ω‖}, ENNReal.ofReal (W ω * f ω) * ‖Q ω‖ₑ ^ 2 ≤
      ENNReal.ofReal ((∑ n ∈ S, ‖a n‖ ^ 2) * S.card * (Cf * CG ^ 2 * ((2 : ℝ) ^ N) ^ 2 * (1 + Ω) ^ (-N))) *
        ∫⁻ ω : V, ENNReal.ofReal ((1 + ‖ω‖) ^ (-N)) := by
  set A := ∑ n ∈ S, ‖a n‖ ^ 2
  have hA : 0 ≤ A := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hpt : ∀ ω, ENNReal.ofReal (W ω * f ω) * ‖Q ω‖ₑ ^ 2 ≤
      ENNReal.ofReal A * ∑ n ∈ S, ENNReal.ofReal (W ω * f ω) * ‖G (ω - kk n)‖ₑ ^ 2 := by
    intro ω
    have hcs : ‖Q ω‖ ^ 2 ≤ A * ∑ n ∈ S, ‖G (ω - kk n)‖ ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg _) (hQ ω) 2).trans
        (Finset.sum_mul_sq_le_sq_mul_sq S (fun n => ‖a n‖) (fun n => ‖G (ω - kk n)‖))
    rw [← Finset.mul_sum, ← mul_assoc, mul_comm (ENNReal.ofReal A), mul_assoc]
    gcongr
    simp only [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity), ← ENNReal.ofReal_mul hA]
    exact ENNReal.ofReal_le_ofReal hcs
  refine (setLIntegral_mono' (measurableSet_le measurable_const measurable_norm) fun ω _ => hpt ω).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_finsetSum _ (fun n _ => by fun_prop)]
  have hone := fun n (hn : n ∈ S) => tail_shift_le hN hGb (hk n hn) hW0 hW1 hf0 hf (W := W)
  calc ENNReal.ofReal A * ∑ n ∈ S, ∫⁻ ω in {ω : V | Ω ≤ ‖ω‖}, ENNReal.ofReal (W ω * f ω) * ‖G (ω - kk n)‖ₑ ^ 2
      ≤ ENNReal.ofReal A * ∑ n ∈ S, ENNReal.ofReal (Cf * CG ^ 2 * ((2 : ℝ) ^ N) ^ 2 * (1 + Ω) ^ (-N)) *
          ∫⁻ ω : V, ENNReal.ofReal ((1 + ‖ω‖) ^ (-N)) := by gcongr with n hn; exact hone n hn
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, ← mul_assoc]
      congr 1
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hA, ← ENNReal.ofReal_mul (mul_nonneg hA (Nat.cast_nonneg _))]

end Tail

section Cube

variable {d : ℕ}

/-- The combination `g = χ P`, `P = ∑_{n∈S} a_n e^{-i⟨(2π/L)n,·⟩}` (`gd-lem:close`(b), with `a_n = c_n/‖q_n‖`). -/
def tvComb (χ : EuclideanSpace ℝ (Fin d) → ℝ) (L : ℝ) (S : Finset (Fin d → ℤ)) (a : (Fin d → ℤ) → ℂ) :
    EuclideanSpace ℝ (Fin d) → ℂ :=
  fun x => (χ x : ℂ) * ∑ n ∈ S, a n * emi (lat L n) x

theorem hasCompactSupport_of_support_cube (a0 : Fin d → ℝ) (L : ℝ) {χ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hsupp : Function.support χ ⊆ cube a0 L) : HasCompactSupport χ :=
  HasCompactSupport.intro (isCompact_cube a0 L) fun x hx => by
    by_contra h; exact hx (hsupp h)

/-- **`‖χP‖₂² ≤ L^d ∑|a_n|²`** (orthogonality on the cube, from `taper_laurent`), for `|χ| ≤ 1`. -/
theorem tvComb_L2_le (a0 : Fin d → ℝ) {L : ℝ} (hL : 0 < L) {χ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hc : Continuous χ) (h1 : ∀ x, |χ x| ≤ 1) (hsupp : Function.support χ ⊆ cube a0 L)
    (S : Finset (Fin d → ℤ)) (a : (Fin d → ℤ) → ℂ) :
    ∫ x, ‖tvComb χ L S a x‖ ^ 2 ≤ L ^ d * ∑ n ∈ S, ‖a n‖ ^ 2 := by
  have h := (taper_laurent a0 hL hc h1 hsupp S a).2.2
  rw [one_pow, one_mul] at h
  refine le_of_eq_of_le ?_ h
  congr 1; ext x
  simp only [tvComb, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]

/-- **`‖χP‖₁² ≤ ‖χ‖₂² L^d ∑|a_n|²`** (Cauchy–Schwarz against `1_Q |P|`). -/
theorem tvComb_L1_sq_le (a0 : Fin d → ℝ) {L : ℝ} (hL : 0 < L) {χ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hc : Continuous χ) (hsupp : Function.support χ ⊆ cube a0 L)
    (S : Finset (Fin d → ℤ)) (a : (Fin d → ℤ) → ℂ) :
    (∫ x, ‖tvComb χ L S a x‖) ^ 2 ≤ (∫ x, χ x ^ 2) * (L ^ d * ∑ n ∈ S, ‖a n‖ ^ 2) := by
  set P : EuclideanSpace ℝ (Fin d) → ℝ := fun x => ‖∑ n ∈ S, a n * emi (lat L n) x‖
  have hPc : Continuous P :=
    (continuous_finsetSum _ (fun n _ => continuous_const.mul (continuous_emi _))).norm
  set v := (cube a0 L).indicator P
  have hmc := measurableSet_cube a0 L
  have hcs := hasCompactSupport_of_support_cube a0 L hsupp
  have hu2 : Integrable (fun x => |χ x| ^ 2) := by
    simp only [sq_abs]
    exact (show Continuous (fun x => χ x ^ 2) by fun_prop).integrable_of_hasCompactSupport
      (hcs.comp_left (g := fun t : ℝ => t ^ 2) (by norm_num))
  have hv2eq : (fun x => v x ^ 2) = (cube a0 L).indicator (fun x => P x ^ 2) := by
    ext x; by_cases hx : x ∈ cube a0 L <;> simp [v, hx]
  have hv2 : Integrable (fun x => v x ^ 2) := by
    rw [hv2eq, integrable_indicator_iff hmc]
    exact (hPc.pow 2).continuousOn.integrableOn_compact (isCompact_cube a0 L)
  have hcs' := integral_mul_le_sqrt (μ := volume) (u := fun x => |χ x|) (v := v)
    (fun x => abs_nonneg _) (fun x => Set.indicator_nonneg (fun _ _ => norm_nonneg _) x)
    hc.abs.aestronglyMeasurable ((hPc.aestronglyMeasurable).indicator hmc) hu2 hv2
  have heq : (fun x => ‖tvComb χ L S a x‖) = fun x => |χ x| * v x := by
    ext x
    by_cases hx : x ∈ cube a0 L
    · simp [tvComb, v, hx, P, Complex.norm_real]
    · have : χ x = 0 := by by_contra h; exact hx (hsupp h)
      simp [tvComb, v, hx, this]
  have hv2val : ∫ x, v x ^ 2 = L ^ d * ∑ n ∈ S, ‖a n‖ ^ 2 := by
    rw [hv2eq, integral_indicator hmc]; exact cube_pythagoras a0 hL S a
  have hu2val : ∫ x, |χ x| ^ 2 = ∫ x, χ x ^ 2 := by simp only [sq_abs]
  rw [heq]
  have h0 : 0 ≤ ∫ x, |χ x| * v x :=
    integral_nonneg fun x => mul_nonneg (abs_nonneg _) (Set.indicator_nonneg (fun _ _ => norm_nonneg _) x)
  calc (∫ x, |χ x| * v x) ^ 2 ≤ (Real.sqrt (∫ x, |χ x| ^ 2) * Real.sqrt (∫ x, v x ^ 2)) ^ 2 :=
        pow_le_pow_left₀ h0 hcs' 2
    _ = _ := by
      rw [mul_pow, Real.sq_sqrt (integral_nonneg fun _ => by positivity),
        Real.sq_sqrt (integral_nonneg fun _ => by positivity), hu2val, hv2val]

/-- **Linearity**: `𝓕(χP)(ω) = ∑_{n∈S} a_n χ̌(ω - (2π/L)n)`. -/
theorem angFT_tvComb {χ : EuclideanSpace ℝ (Fin d) → ℝ} (hc : Continuous χ) (hcs : HasCompactSupport χ)
    (L : ℝ) (S : Finset (Fin d → ℤ)) (a : (Fin d → ℤ) → ℂ) (ω : EuclideanSpace ℝ (Fin d)) :
    angFT (tvComb χ L S a) ω = ∑ n ∈ S, a n * angFT (cplx χ) (ω - lat L n) := by
  have hcc : HasCompactSupport (cplx χ) := hcs.comp_left Complex.ofReal_zero
  have hterm : ∀ n, (fun x : EuclideanSpace ℝ (Fin d) => Complex.exp (((⟪x, ω⟫ : ℝ) : ℂ) * I) *
      (a n * modul (lat L n) (cplx χ) x)) =
      fun x => a n * (Complex.exp (((⟪x, ω⟫ : ℝ) : ℂ) * I) * modul (lat L n) (cplx χ) x) := by
    intro n; ext x; ring
  have hint : ∀ n ∈ S, Integrable (fun x : EuclideanSpace ℝ (Fin d) =>
      Complex.exp (((⟪x, ω⟫ : ℝ) : ℂ) * I) * (a n * modul (lat L n) (cplx χ) x)) := by
    intro n _
    rw [hterm n]
    refine Integrable.const_mul ?_ _
    have hcont : Continuous fun x : EuclideanSpace ℝ (Fin d) =>
        Complex.exp (((⟪x, ω⟫ : ℝ) : ℂ) * I) * modul (lat L n) (cplx χ) x := by
      unfold modul cplx; fun_prop
    refine hcont.integrable_of_hasCompactSupport ?_
    have : HasCompactSupport (modul (lat L n) (cplx χ)) := hcc.mul_left
    exact this.mul_left
  have hsum : tvComb χ L S a = fun x => ∑ n ∈ S, a n * modul (lat L n) (cplx χ) x := by
    ext x; simp only [tvComb, modul, cplx, emi, Finset.mul_sum, neg_mul]
    refine Finset.sum_congr rfl fun n _ => by ring
  rw [hsum]; unfold angFT
  simp only [Finset.mul_sum]
  rw [integral_finsetSum S hint]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [hterm n, integral_const_mul]
  have := angFT_modul (cplx χ) (lat L n) ω
  unfold angFT at this
  rw [this]

theorem norm_angFT_tvComb_le {χ : EuclideanSpace ℝ (Fin d) → ℝ} (hc : Continuous χ)
    (hcs : HasCompactSupport χ) (L : ℝ) (S : Finset (Fin d → ℤ)) (a : (Fin d → ℤ) → ℂ)
    (ω : EuclideanSpace ℝ (Fin d)) :
    ‖angFT (tvComb χ L S a) ω‖ ≤ ∑ n ∈ S, ‖a n‖ * ‖angFT (cplx χ) (ω - lat L n)‖ := by
  rw [angFT_tvComb hc hcs]
  exact (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun n _ => norm_mul _ _))

end Cube

section CloseB

theorem ofReal_add_two_mul_le {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    ENNReal.ofReal a + 2 * ENNReal.ofReal b + 2 * ENNReal.ofReal c ≤ ENNReal.ofReal (a + 2 * b + 2 * c) := by
  rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add ha (by positivity),
    ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]

variable {d : ℕ}

universe u

/-- **`gd-lem:close`(b)** (`W = 1`): for `g = χP`, `P = ∑_{n∈S} a_n e^{-i⟨(2π/L)n,·⟩}`, `|χ| ≤ 1` supported in a
cube `Q` of side `L` and in `K₁`, `|χ̌(ζ)| ≤ C_G(1+|ζ|)^{-N}` (`N > d`), `|(2π/L)n| ≤ Ω/2` on `S`,
`0 ≤ f ≤ C_f(1+|ω|)^{-2β}`, `d < 2β < 2m+2+d`, `0 < Ω ≤ 1/h`:
`∫ f |𝓜g - 𝓕g|² ≤ (∑|a_n|²) {C_f C_L² ‖χ‖₂² L^d I h^{2m+2} Ω^{2m+2+d-2β} + 2·3^d S C_f C₀ C_W L^d Ω^{-2β}
 + 2 #S C_f C_G² 4^N J(N) (1+Ω)^{-N}}`. With `a_n = c_n/‖q_n‖` and `𝓜, 𝓕` linear, `𝓜g - 𝓕g = ∑ c_n(p_n - q_n)/‖q_n‖`;
the three terms are the paper's (orthogonality on `Q_L` via `taper_laurent`, `‖g‖₁ ≤ ‖χ‖₂ L^{d/2}(∑|a_n|²)^{1/2}` by
Cauchy–Schwarz, the `𝓕g` tail by Cauchy–Schwarz over `S`). -/
theorem close_b : ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ {ι : Type u} [Fintype ι] (t : ι → EuclideanSpace ℝ (Fin d))
    (u : ι → EuclideanSpace ℝ (Fin d) → ℝ) (K₁ : Set (EuclideanSpace ℝ (Fin d))) (h CW κ : ℝ) (m : ℕ),
    IsLPRWeights t u K₁ h CW κ m → 1 ≤ d →
    ∀ (a0 : Fin d → ℝ) {L : ℝ}, 0 < L → ∀ {χ : EuclideanSpace ℝ (Fin d) → ℝ}, Continuous χ →
    (∀ x, |χ x| ≤ 1) → Function.support χ ⊆ cube a0 L → (∀ x, x ∉ K₁ → χ x = 0) →
    Measurable (angFT (cplx χ)) →
    ∀ {Ω β Cf CG N : ℝ}, 0 < Ω → Ω * h ≤ 1 → (d : ℝ) < 2 * β → 2 * β < 2 * (m : ℝ) + 2 + d → (d : ℝ) < N →
    (∀ ζ, ‖angFT (cplx χ) ζ‖ ≤ CG * (1 + ‖ζ‖) ^ (-N)) →
    ∀ (S : Finset (Fin d → ℤ)) (a : (Fin d → ℤ) → ℂ), (∀ n ∈ S, ‖lat L n‖ ≤ Ω / 2) →
    ∀ {f : EuclideanSpace ℝ (Fin d) → ℝ}, Measurable f → (∀ ω, 0 ≤ f ω) →
    (∀ ω, f ω ≤ Cf * (1 + ‖ω‖) ^ (-(2 * β))) →
      ∫⁻ ω, ENNReal.ofReal (f ω) * ‖lprM t u (tvComb χ L S a) ω - angFT (tvComb χ L S a) ω‖ₑ ^ 2 ≤
        ENNReal.ofReal ((∑ n ∈ S, ‖a n‖ ^ 2) *
          (Cf * max (CW + 1) (CW ^ (m + 2) * ((m : ℝ) + 3)) ^ 2 * (∫ x, χ x ^ 2) * L ^ d *
              ballRpowConst (EuclideanSpace ℝ (Fin d)) (2 * (m : ℝ) + 2 - 2 * β) *
              h ^ (2 * m + 2) * Ω ^ (2 * (m : ℝ) + 2 + d - 2 * β) +
            2 * 3 ^ d * dyadicSum d β * Cf * C₀ * CW * L ^ d * Ω ^ (-(2 * β)) +
            2 * S.card * Cf * CG ^ 2 * ((2 : ℝ) ^ N) ^ 2 * decayConst (EuclideanSpace ℝ (Fin d)) N *
              (1 + Ω) ^ (-N))) := by
  obtain ⟨C₀, hC₀, hhigh⟩ := gd_lem_high_b_i.{u} (V := EuclideanSpace ℝ (Fin d))
  refine ⟨C₀, hC₀, fun t u K₁ h CW κ m hW hd a0 L hL χ hc h1 hsupp hK₁ hχm Ω β Cf CG N hΩ hΩh hβ hβm hN
    hGb S a hk f hfm hf0 hf => ?_⟩
  have hfr : (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) = d := by simp
  have hfr' : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := by simp
  set g := tvComb χ L S a with hgdef
  have hcs := hasCompactSupport_of_support_cube a0 L hsupp
  have hgc : Continuous g := by
    simp only [hgdef, tvComb]
    exact (Complex.continuous_ofReal.comp hc).mul
      (continuous_finsetSum _ fun n _ => continuous_const.mul (continuous_emi _))
  have hgcs : HasCompactSupport g := HasCompactSupport.intro (isCompact_cube a0 L) fun x hx => by
    have : χ x = 0 := by by_contra hne; exact hx (hsupp hne)
    simp [hgdef, tvComb, this]
  have hg2 : MemLp g 2 := hgc.memLp_of_hasCompactSupport hgcs
  have hg : Integrable g := hgc.integrable_of_hasCompactSupport hgcs
  have hgs : ∀ x, x ∉ K₁ → g x = 0 := fun x hx => by simp [hgdef, tvComb, hK₁ x hx]
  have hCf : 0 ≤ Cf := by
    have h2 : 0 < (1 + ‖(0 : EuclideanSpace ℝ (Fin d))‖) ^ (-(2 * β)) := Real.rpow_pos_of_pos (by positivity) _
    by_contra hcon; nlinarith [hf 0, hf0 0]
  have hfC : ∀ ω, f ω ≤ Cf := fun ω => (hf ω).trans
    (mul_le_of_le_one_right hCf (Real.rpow_le_one_of_one_le_of_nonpos (by simp) (by linarith)))
  have hmain := close_three_terms (W := fun _ => (1 : ℝ)) (Wst := 1) (Ω := Ω) hW hg hgs
    (by rw [hfr']; exact hd) hΩ (by linarith : (0 : ℝ) ≤ β) (by rw [hfr]; exact hβm) hfm measurable_const
    hf0 hf (fun _ => zero_le_one) (fun _ _ => le_rfl)
  have hP := hhigh t u K₁ h CW κ m hW g hg2 hgs hΩ hΩh hCf le_rfl (by rw [hfr]; exact hβ) hf0 hf
  have hT := tail_sum_shift_le S a (lat L) (Q := angFT g) (G := angFT (cplx χ)) hχm (by linarith) hGb
    (norm_angFT_tvComb_le hc hcs L S a) hk (W := fun _ => (1 : ℝ)) measurable_const hfm
    (fun _ => zero_le_one) (fun _ => le_rfl) hf0 hfC
  simp only [one_mul, mul_zero, neg_zero, Real.rpow_zero] at hmain hP hT
  rw [hfr] at hmain
  rw [hfr'] at hP
  rw [lintegral_one_add_norm_eq (by rw [hfr]; exact hN)] at hT
  refine hmain.trans ((add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hP zero_le))
    (mul_le_mul_of_nonneg_left hT zero_le)).trans ?_)
  -- nonnegativity
  set A := ∑ n ∈ S, ‖a n‖ ^ 2 with hA
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hS := dyadicSum_nonneg d β
  have hI := ballRpowConst_nonneg (V := EuclideanSpace ℝ (Fin d)) (2 * (m : ℝ) + 2 - 2 * β)
  have hJ := decayConst_nonneg (V := EuclideanSpace ℝ (Fin d)) N
  have hCW := hW.CW_nonneg
  have hh := hW.h_nonneg
  have hCL : 0 ≤ max (CW + 1) (CW ^ (m + 2) * ((m : ℝ) + 3)) :=
    (by linarith : (0 : ℝ) ≤ CW + 1).trans (le_max_left _ _)
  have hg1 : 0 ≤ ∫ x, ‖g x‖ := integral_nonneg fun _ => norm_nonneg _
  have hg2' : 0 ≤ ∫ x, ‖g x‖ ^ 2 := integral_nonneg fun _ => by positivity
  have hχ2 : 0 ≤ ∫ x, χ x ^ 2 := integral_nonneg fun _ => by positivity
  have hL1 := tvComb_L1_sq_le a0 hL hc hsupp S a
  have hL2 := tvComb_L2_le a0 hL hc h1 hsupp S a
  have hLd : 0 ≤ L ^ d := by positivity
  have h3 : (0 : ℝ) ≤ 3 ^ d := by positivity
  have hΩe : 0 ≤ Ω ^ (2 * (m : ℝ) + 2 + d - 2 * β) := Real.rpow_nonneg hΩ.le _
  have hΩb : 0 ≤ Ω ^ (-(2 * β)) := Real.rpow_nonneg hΩ.le _
  have hΩN : 0 ≤ (1 + Ω) ^ (-N) := Real.rpow_nonneg (by linarith) _
  have ha : 0 ≤ Cf * (max (CW + 1) (CW ^ (m + 2) * ((m : ℝ) + 3)) * ∫ x, ‖g x‖) ^ 2 * h ^ (2 * m + 2) *
      (Ω ^ (2 * (m : ℝ) + 2 + d - 2 * β) * ballRpowConst (EuclideanSpace ℝ (Fin d)) (2 * (m : ℝ) + 2 - 2 * β)) :=
    mul_nonneg (mul_nonneg (mul_nonneg hCf (sq_nonneg _)) (pow_nonneg hh _)) (mul_nonneg hΩe hI)
  have hb : 0 ≤ 3 ^ d * dyadicSum d β * Cf * Ω ^ (-(2 * β)) * (C₀ * CW * ∫ x, ‖g x‖ ^ 2) :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg h3 hS) hCf) hΩb) (mul_nonneg (mul_nonneg hC₀ hCW) hg2')
  have hc : 0 ≤ A * S.card * (Cf * CG ^ 2 * ((2 : ℝ) ^ N) ^ 2 * (1 + Ω) ^ (-N)) :=
    mul_nonneg (mul_nonneg hA0 (Nat.cast_nonneg _))
      (mul_nonneg (mul_nonneg (mul_nonneg hCf (sq_nonneg _)) (sq_nonneg _)) hΩN)
  have h2b := mul_nonneg (zero_le_two (α := ℝ)) hb
  have h2c := mul_nonneg (zero_le_two (α := ℝ)) (mul_nonneg hc hJ)
  rw [← ENNReal.ofReal_mul hc]
  refine (ofReal_add_two_mul_le ha hb (mul_nonneg hc hJ)).trans (ENNReal.ofReal_le_ofReal ?_)
  have k1 := mul_le_mul_of_nonneg_left hL1 (mul_nonneg (mul_nonneg (mul_nonneg hCf (sq_nonneg
    (max (CW + 1) (CW ^ (m + 2) * ((m : ℝ) + 3))))) (pow_nonneg hh (2 * m + 2))) (mul_nonneg hΩe hI))
  have k2 := mul_le_mul_of_nonneg_left hL2
    (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg h3 hS) hCf) hΩb) (mul_nonneg hC₀ hCW))
  have e1 : Cf * (max (CW + 1) (CW ^ (m + 2) * ((m : ℝ) + 3)) * ∫ x, ‖g x‖) ^ 2 * h ^ (2 * m + 2) *
      (Ω ^ (2 * (m : ℝ) + 2 + d - 2 * β) * ballRpowConst (EuclideanSpace ℝ (Fin d)) (2 * (m : ℝ) + 2 - 2 * β)) =
      Cf * max (CW + 1) (CW ^ (m + 2) * ((m : ℝ) + 3)) ^ 2 * h ^ (2 * m + 2) *
      (Ω ^ (2 * (m : ℝ) + 2 + d - 2 * β) * ballRpowConst (EuclideanSpace ℝ (Fin d)) (2 * (m : ℝ) + 2 - 2 * β)) *
        (∫ x, ‖g x‖) ^ 2 := by ring
  have e2 : 3 ^ d * dyadicSum d β * Cf * Ω ^ (-(2 * β)) * (C₀ * CW * ∫ x, ‖g x‖ ^ 2) =
      3 ^ d * dyadicSum d β * Cf * Ω ^ (-(2 * β)) * (C₀ * CW) * ∫ x, ‖g x‖ ^ 2 := by ring
  rw [e1, e2]
  nlinarith [k1, k2]

/-- **`gd-lem:close`(b) in the paper's parametrization**: `Ω = λK`, `λ ≥ 2`, `K ≥ 1`, `|(2π/L)n| ≤ K` on `S`,
`#S ≤ C_S K^d`, `N ≥ d+2β`, and `∑|a_n|² ≤ M K^{2β}` (for `a_n = c_n/‖q_n‖` with `‖q_n‖² ≥ c K^{-2β}`,
`M = |c|²/c`, `gd-lem:taperc`(1)). Then `∫ f |𝓜g - 𝓕g|² ≤ M {A₁ (hK)^{2m+2} λ^{2m+2+d} K^{2d} + (A₂ + C_S A₃) λ^{-2β}}`,
i.e. `‖∑ c_n (p_n - q_n)/‖q_n‖‖² ≤ ε²|c|²` with the paper's `ε²`. -/
theorem close_b_ratio : ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ {ι : Type u} [Fintype ι] (t : ι → EuclideanSpace ℝ (Fin d))
    (u : ι → EuclideanSpace ℝ (Fin d) → ℝ) (K₁ : Set (EuclideanSpace ℝ (Fin d))) (h CW κ : ℝ) (m : ℕ),
    IsLPRWeights t u K₁ h CW κ m → 1 ≤ d →
    ∀ (a0 : Fin d → ℝ) {L : ℝ}, 0 < L → ∀ {χ : EuclideanSpace ℝ (Fin d) → ℝ}, Continuous χ →
    (∀ x, |χ x| ≤ 1) → Function.support χ ⊆ cube a0 L → (∀ x, x ∉ K₁ → χ x = 0) →
    Measurable (angFT (cplx χ)) →
    ∀ {K lam β Cf CG N CS M : ℝ}, 1 ≤ K → 2 ≤ lam → lam * K * h ≤ 1 → (d : ℝ) < 2 * β →
    2 * β < 2 * (m : ℝ) + 2 + d → (d : ℝ) + 2 * β ≤ N →
    (∀ ζ, ‖angFT (cplx χ) ζ‖ ≤ CG * (1 + ‖ζ‖) ^ (-N)) →
    ∀ (S : Finset (Fin d → ℤ)) (a : (Fin d → ℤ) → ℂ), (∀ n ∈ S, ‖lat L n‖ ≤ K) →
    (S.card : ℝ) ≤ CS * K ^ (d : ℝ) → ∑ n ∈ S, ‖a n‖ ^ 2 ≤ M * K ^ (2 * β) →
    ∀ {f : EuclideanSpace ℝ (Fin d) → ℝ}, Measurable f → (∀ ω, 0 ≤ f ω) →
    (∀ ω, f ω ≤ Cf * (1 + ‖ω‖) ^ (-(2 * β))) →
      ∫⁻ ω, ENNReal.ofReal (f ω) * ‖lprM t u (tvComb χ L S a) ω - angFT (tvComb χ L S a) ω‖ₑ ^ 2 ≤
        ENNReal.ofReal (M *
          (Cf * max (CW + 1) (CW ^ (m + 2) * ((m : ℝ) + 3)) ^ 2 * (∫ x, χ x ^ 2) * L ^ d *
              ballRpowConst (EuclideanSpace ℝ (Fin d)) (2 * (m : ℝ) + 2 - 2 * β) *
              ((h * K) ^ (2 * m + 2) * lam ^ (2 * (m : ℝ) + 2 + d) * K ^ (2 * (d : ℝ))) +
            (2 * 3 ^ d * dyadicSum d β * Cf * C₀ * CW * L ^ d +
              CS * (2 * Cf * CG ^ 2 * ((2 : ℝ) ^ N) ^ 2 * decayConst (EuclideanSpace ℝ (Fin d)) N)) *
              lam ^ (-(2 * β)))) := by
  obtain ⟨C₀, hC₀, hb⟩ := close_b.{u} (d := d)
  refine ⟨C₀, hC₀, fun t u K₁ h CW κ m hW hd a0 L hL χ hc h1 hsupp hK₁ hχm K lam β Cf CG N CS M hK hlam hΩh
    hβ hβm hN hGb S a hk hcard hA f hfm hf0 hf => ?_⟩
  have hd0 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
  have hK0 : 0 < K := by linarith
  have hlam0 : 0 < lam := by linarith
  have hΩ : 0 < lam * K := by positivity
  have hk2 : ∀ n ∈ S, ‖lat L n‖ ≤ lam * K / 2 := fun n hn => by nlinarith [hk n hn]
  refine (hb t u K₁ h CW κ m hW hd a0 hL hc h1 hsupp hK₁ hχm hΩ hΩh hβ hβm (by linarith) hGb S a hk2
    hfm hf0 hf).trans (ENNReal.ofReal_le_ofReal ?_)
  have hCf : 0 ≤ Cf := by
    have h2 : 0 < (1 + ‖(0 : EuclideanSpace ℝ (Fin d))‖) ^ (-(2 * β)) := Real.rpow_pos_of_pos (by positivity) _
    by_contra hcon; nlinarith [hf 0, hf0 0]
  have hS := dyadicSum_nonneg d β
  have hI := ballRpowConst_nonneg (V := EuclideanSpace ℝ (Fin d)) (2 * (m : ℝ) + 2 - 2 * β)
  have hJ := decayConst_nonneg (V := EuclideanSpace ℝ (Fin d)) N
  have hCW := hW.CW_nonneg
  have hh := hW.h_nonneg
  have hχ2 : 0 ≤ ∫ x, χ x ^ 2 := integral_nonneg fun _ => by positivity
  have hLd : 0 ≤ L ^ d := by positivity
  have h3 : (0 : ℝ) ≤ 3 ^ d := by positivity
  have hA0 : 0 ≤ ∑ n ∈ S, ‖a n‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hβ0 : 0 ≤ β := by linarith
  set A := ∑ n ∈ S, ‖a n‖ ^ 2
  set T := (h * K) ^ (2 * m + 2) * lam ^ (2 * (m : ℝ) + 2 + d) * K ^ (2 * (d : ℝ)) with hT
  have hT0 : 0 ≤ T := by positivity
  set P1 := Cf * max (CW + 1) (CW ^ (m + 2) * ((m : ℝ) + 3)) ^ 2 * (∫ x, χ x ^ 2) * L ^ d *
    ballRpowConst (EuclideanSpace ℝ (Fin d)) (2 * (m : ℝ) + 2 - 2 * β)
  have hP1 : 0 ≤ P1 :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hCf (sq_nonneg _)) hχ2) hLd) hI
  set P2 := 2 * 3 ^ d * dyadicSum d β * Cf * C₀ * CW * L ^ d
  have hP2 : 0 ≤ P2 := by
    have : (0 : ℝ) ≤ 2 * 3 ^ d := by positivity
    apply_rules [mul_nonneg]
  set P3 := 2 * Cf * CG ^ 2 * ((2 : ℝ) ^ N) ^ 2 * decayConst (EuclideanSpace ℝ (Fin d)) N
  have hP3 : 0 ≤ P3 := by
    have : (0 : ℝ) ≤ 2 * Cf := by linarith
    exact mul_nonneg (mul_nonneg (mul_nonneg this (sq_nonneg _)) (sq_nonneg _)) hJ
  have hM : 0 ≤ M := by
    by_contra hcon
    have : M * K ^ (2 * β) < 0 := mul_neg_of_neg_of_pos (by linarith) (by positivity)
    linarith
  have hKβ : K ^ (2 * β) * K ^ (-(2 * β)) = 1 := by rw [← Real.rpow_add hK0]; simp
  -- term 1
  have e1 : A * (h ^ (2 * m + 2) * (lam * K) ^ (2 * (m : ℝ) + 2 + d - 2 * β)) ≤ M * T := by
    have hlow := close_low_exponent (D := (d : ℝ)) m hh hK (by linarith : (1 : ℝ) ≤ lam) hβ0
    have hKd : K ^ (-((d : ℝ) + 2 * β)) ≤ K ^ (-(2 * β)) := Real.rpow_le_rpow_of_exponent_le hK (by linarith)
    calc A * (h ^ (2 * m + 2) * (lam * K) ^ (2 * (m : ℝ) + 2 + d - 2 * β))
        ≤ (M * K ^ (2 * β)) * (T * K ^ (-(2 * β))) :=
          mul_le_mul hA (hlow.trans (mul_le_mul_of_nonneg_left hKd hT0)) (by positivity) (by positivity)
      _ = M * T * (K ^ (2 * β) * K ^ (-(2 * β))) := by ring
      _ = M * T := by rw [hKβ, mul_one]
  -- term 2
  have e2 : A * (lam * K) ^ (-(2 * β)) ≤ M * lam ^ (-(2 * β)) := by
    rw [Real.mul_rpow hlam0.le hK0.le]
    calc A * (lam ^ (-(2 * β)) * K ^ (-(2 * β))) ≤ (M * K ^ (2 * β)) * (lam ^ (-(2 * β)) * K ^ (-(2 * β))) :=
          mul_le_mul_of_nonneg_right hA (by positivity)
      _ = M * lam ^ (-(2 * β)) * (K ^ (2 * β) * K ^ (-(2 * β))) := by ring
      _ = _ := by rw [hKβ, mul_one]
  -- term 3
  have e3 : A * S.card * (1 + lam * K) ^ (-N) ≤ M * CS * lam ^ (-(2 * β)) := by
    have hq : (1 + lam * K) ^ (-N) ≤ lam ^ (-(2 * β)) * K ^ (-((d : ℝ) + 2 * β)) := by
      calc (1 + lam * K) ^ (-N) ≤ (lam * K) ^ (-N) := Real.rpow_le_rpow_of_nonpos hΩ (by linarith) (by linarith)
        _ = lam ^ (-N) * K ^ (-N) := Real.mul_rpow hlam0.le hK0.le
        _ ≤ _ := mul_le_mul (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
            (Real.rpow_le_rpow_of_exponent_le hK (by linarith)) (by positivity) (by positivity)
    have hsplit : K ^ (2 * β) * K ^ (d : ℝ) * K ^ (-((d : ℝ) + 2 * β)) = 1 := by
      rw [← Real.rpow_add hK0, ← Real.rpow_add hK0]; ring_nf; simp
    have hCS : 0 ≤ CS * K ^ (d : ℝ) := (Nat.cast_nonneg _).trans hcard
    calc A * S.card * (1 + lam * K) ^ (-N)
        ≤ (M * K ^ (2 * β)) * (CS * K ^ (d : ℝ)) * (lam ^ (-(2 * β)) * K ^ (-((d : ℝ) + 2 * β))) :=
          mul_le_mul (mul_le_mul hA hcard (Nat.cast_nonneg _) (by positivity)) hq (by positivity)
            (mul_nonneg (by positivity) hCS)
      _ = M * CS * lam ^ (-(2 * β)) * (K ^ (2 * β) * K ^ (d : ℝ) * K ^ (-((d : ℝ) + 2 * β))) := by ring
      _ = _ := by rw [hsplit, mul_one]
  have i1 := mul_le_mul_of_nonneg_left e1 hP1
  have i2 := mul_le_mul_of_nonneg_left e2 hP2
  have i3 := mul_le_mul_of_nonneg_left e3 hP3
  have f1 : A * (P1 * h ^ (2 * m + 2) * (lam * K) ^ (2 * (m : ℝ) + 2 + d - 2 * β)) =
      P1 * (A * (h ^ (2 * m + 2) * (lam * K) ^ (2 * (m : ℝ) + 2 + d - 2 * β))) := by ring
  nlinarith [i1, i2, i3]

end CloseB

end GaussianLean.Taper
