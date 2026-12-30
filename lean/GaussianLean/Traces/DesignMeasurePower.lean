import GaussianLean.Traces.DesignMeasureChristoffel
import GaussianLean.Tapers.CloseRatio

/-!
# `lem:gdhs`(d): power bounds and the noisy spectral measure

For a spectral measure `μ_T = D λ` with density `D ≤ C₀` and mass `μ_T(ℝ^d) ≤ n` (`gd-lem:bessel`(a)), and
`|g| ≤ B w_γ`, `w_γ = (1+|ω|)^{-γ}`:

* `gdhs_d_abs_power`: `∫ |g| dμ_T ≤ c B I(-γ) n^{1-γ/d}` for `0 ≤ γ < d` (`c = max(C₀, 1/|B₁|)`,
  `I(e) = ∫_{|ω|<1}|ω|^e`, `ballRpowConst`), from `gdhs_d_ball` and the scaling `setLIntegral_norm_rpow_ball_eq`;
* `gdhs_d_sq_gt`: `∫ g² dμ_T ≤ C₀ B² ∫ w_{2γ}` for `γ > d/2`;
* `gdhs_d_sq_log`: `∫ g² dμ_T ≤ c B² K (1 + log n / d)` for `γ = d/2`, `n ≥ 1`, from the integral order
  `∫_{|ω|<R} w_{d/2}² ≤ K(1+log R)` (`R ≥ 1`), taken as a hypothesis;
* `gdhs_d_noise`: with noise, if `D^ε ≤ C min{1, n(1+|ω|)^{-2β}}` (`eq:tr-noisyk`): `∫ a dμ^ε ≤ C ∫ a min{1, n w_{2β}}`,
  and, with `n = N^{2β}`, from the integral orders `∫_{|ω|>N} w_{2β+2γ} ≤ K N^{d-2β-2γ}` and
  `N^{d-2γ} ≤ K' ∫_{|ω|≤N} w_γ²` (hypotheses): `∫ w_γ² dμ^ε ≤ C(1 + K K') ∫_{|ω|≤N} w_γ²`;
* `gdhs_d_christ`: the power bounds for `μ_T = k_T f₀ λ` with `D ≤ C₀` discharged by `gd-lem:christ`(1).
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

open MeasureTheory Metric Set Module
open scoped ENNReal

namespace GaussianLean

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- The radial profile `r ↦ (1 + max r 0)^{-γ}`, antitone for `γ ≥ 0`. -/
def wProf (γ : ℝ) (r : ℝ) : ℝ≥0∞ := ENNReal.ofReal ((1 + max r 0) ^ (-γ))

lemma wProf_antitone {γ : ℝ} (hγ : 0 ≤ γ) : Antitone (wProf γ) := by
  intro r s hrs
  refine ENNReal.ofReal_le_ofReal ?_
  have h0 : 0 < 1 + max r 0 := by have := le_max_right r 0; linarith
  exact Real.rpow_le_rpow_of_nonpos h0 (by have := max_le_max_right 0 hrs; linarith) (by linarith)

lemma wProf_norm (γ : ℝ) (x : V) : wProf γ ‖x‖ = ENNReal.ofReal ((1 + ‖x‖) ^ (-γ)) := by
  simp [wProf]

lemma ae_ne_zero_volume [Nontrivial V] : ∀ᵐ x : V, x ≠ 0 :=
  compl_mem_ae_iff.mpr (measure_singleton 0)

/-- `∫_{|ω|<R} w_γ ≤ R^{d-γ} I(-γ)` for `0 ≤ γ < d`, `R > 0`. -/
theorem setLIntegral_wgamma_ball_le [Nontrivial V] {γ : ℝ} (hγ : 0 ≤ γ) (hγd : γ < finrank ℝ V) {R : ℝ}
    (hR : 0 < R) :
    ∫⁻ x in ball (0 : V) R, ENNReal.ofReal ((1 + ‖x‖) ^ (-γ)) ≤
      ENNReal.ofReal (R ^ (finrank ℝ V - γ) * Taper.ballRpowConst V (-γ)) := by
  have hd : 1 ≤ finrank ℝ V := Module.finrank_pos
  have hb : ball (0 : V) R = {ω : V | ‖ω‖ < R} := by ext; simp
  rw [hb]
  calc ∫⁻ x in {ω : V | ‖ω‖ < R}, ENNReal.ofReal ((1 + ‖x‖) ^ (-γ))
      ≤ ∫⁻ x in {ω : V | ‖ω‖ < R}, ENNReal.ofReal (‖x‖ ^ (-γ)) := by
        refine lintegral_mono_ae ((ae_restrict_of_ae ae_ne_zero_volume).mono fun x hx => ?_)
        refine ENNReal.ofReal_le_ofReal ?_
        exact Real.rpow_le_rpow_of_nonpos (norm_pos_iff.2 hx) (by linarith) (by linarith)
    _ = _ := by
        rw [Taper.setLIntegral_norm_rpow_ball_eq hd (by linarith) hR]
        congr 2; ring_nf

/-- **`lem:gdhs`(d), `∫|g| dμ_T`**: if `D ≤ C₀`, `∫ D ≤ n` (`n > 0`) and `|g| ≤ B w_γ`, `0 ≤ γ < d`, then
`∫ |g| dμ_T ≤ max(C₀, 1/|B₁|) B I(-γ) n^{1-γ/d}`. -/
theorem gdhs_d_abs_power [Nontrivial V] (D : V → ℝ≥0∞) (hD : Measurable D) (C₀ : ℝ≥0∞) (hC₀ : C₀ ≠ ∞)
    {n : ℝ} (hn : 0 < n) (hDC : ∀ x, D x ≤ C₀) (hmass : ∫⁻ x, D x ≤ ENNReal.ofReal n)
    {γ B : ℝ} (hγ : 0 ≤ γ) (hγd : γ < finrank ℝ V) (hB : 0 ≤ B) (g : V → ℝ)
    (hg : ∀ x, |g x| ≤ B * (1 + ‖x‖) ^ (-γ)) :
    ∫⁻ x, ENNReal.ofReal |g x| ∂(volume.withDensity D) ≤
      max C₀ (volume (ball (0 : V) 1))⁻¹ *
        ENNReal.ofReal (B * (n ^ (1 - γ / finrank ℝ V) * Taper.ballRpowConst V (-γ))) := by
  set d := finrank ℝ V
  have hdpos : (0 : ℝ) < d := by exact_mod_cast Module.finrank_pos
  have hball := gdhs_d_ball volume D hD (wProf_antitone hγ) C₀ hC₀ hn hDC hmass
  have hR : 0 < n ^ ((d : ℝ)⁻¹) := Real.rpow_pos_of_pos hn _
  have hpow : (n ^ ((d : ℝ)⁻¹)) ^ ((d : ℝ) - γ) = n ^ (1 - γ / d) := by
    rw [← Real.rpow_mul hn.le]; congr 1; field_simp
  calc ∫⁻ x, ENNReal.ofReal |g x| ∂(volume.withDensity D)
      ≤ ∫⁻ x, ENNReal.ofReal B * wProf γ ‖x‖ ∂(volume.withDensity D) := by
        refine lintegral_mono fun x => ?_
        rw [wProf_norm, ← ENNReal.ofReal_mul hB]; exact ENNReal.ofReal_le_ofReal (hg x)
    _ = ENNReal.ofReal B * ∫⁻ x, wProf γ ‖x‖ ∂(volume.withDensity D) :=
        lintegral_const_mul _ ((wProf_antitone hγ).measurable.comp measurable_norm)
    _ ≤ ENNReal.ofReal B * (max C₀ (volume (ball (0 : V) 1))⁻¹ *
          ∫⁻ x in ball (0 : V) (n ^ ((d : ℝ)⁻¹)), wProf γ ‖x‖) := by gcongr
    _ ≤ ENNReal.ofReal B * (max C₀ (volume (ball (0 : V) 1))⁻¹ *
          ENNReal.ofReal ((n ^ ((d : ℝ)⁻¹)) ^ ((d : ℝ) - γ) * Taper.ballRpowConst V (-γ))) := by
        gcongr
        simp only [wProf_norm]
        exact setLIntegral_wgamma_ball_le hγ hγd hR
    _ = _ := by
        rw [hpow, mul_left_comm, ← ENNReal.ofReal_mul hB]

/-- **`lem:gdhs`(d), `∫ g² dμ_T` for `γ > d/2`**: `∫ g² dμ_T ≤ C₀ B² ∫ w_{2γ}` (finite). -/
theorem gdhs_d_sq_gt (D : V → ℝ≥0∞) (hD : Measurable D) (C₀ : ℝ≥0∞) (hDC : ∀ x, D x ≤ C₀)
    {γ B : ℝ} (hγd : (finrank ℝ V : ℝ) < 2 * γ) (g : V → ℝ)
    (hg : ∀ x, |g x| ≤ B * (1 + ‖x‖) ^ (-γ)) :
    ∫⁻ x, ENNReal.ofReal (g x ^ 2) ∂(volume.withDensity D) ≤
      C₀ * ENNReal.ofReal (B ^ 2 * ∫ x : V, (1 + ‖x‖) ^ (-(2 * γ))) := by
  have hint : Integrable (fun x : V => (1 + ‖x‖) ^ (-(2 * γ))) := integrable_one_add_norm (by simpa using hγd)
  calc ∫⁻ x, ENNReal.ofReal (g x ^ 2) ∂(volume.withDensity D)
      ≤ ∫⁻ x, ENNReal.ofReal (B ^ 2 * (1 + ‖x‖) ^ (-(2 * γ))) ∂(volume.withDensity D) := by
        refine lintegral_mono fun x => ENNReal.ofReal_le_ofReal ?_
        have h1 : 0 ≤ (1 + ‖x‖) ^ (-γ) := by positivity
        have h2 := hg x
        have h3 : ((1 + ‖x‖) ^ (-γ)) ^ 2 = (1 + ‖x‖) ^ (-(2 * γ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; congr 1; push_cast; ring
        calc g x ^ 2 = |g x| ^ 2 := (sq_abs _).symm
          _ ≤ (B * (1 + ‖x‖) ^ (-γ)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h2 2
          _ = _ := by rw [mul_pow, h3]
    _ ≤ C₀ * ∫⁻ x, ENNReal.ofReal (B ^ 2 * (1 + ‖x‖) ^ (-(2 * γ))) := by
        simpa using tr_sigma_a_measure volume D _ hD (by fun_prop) C₀ hDC univ MeasurableSet.univ
    _ = _ := by
        rw [← ofReal_integral_eq_lintegral_ofReal (hint.const_mul _)
          (Filter.Eventually.of_forall fun x => by positivity), integral_const_mul]

/-- **`lem:gdhs`(d), `∫ g² dμ_T` for `γ = d/2`**: with the integral order `∫_{|ω|<R} w_{d/2}² ≤ K(1+log R)`
for `R ≥ 1` (hypothesis `hlog`) and `n ≥ 1`: `∫ g² dμ_T ≤ max(C₀, 1/|B₁|) B² K (1 + log n / d)`. -/
theorem gdhs_d_sq_log [Nontrivial V] (D : V → ℝ≥0∞) (hD : Measurable D) (C₀ : ℝ≥0∞) (hC₀ : C₀ ≠ ∞)
    {n : ℝ} (hn : 1 ≤ n) (hDC : ∀ x, D x ≤ C₀) (hmass : ∫⁻ x, D x ≤ ENNReal.ofReal n)
    {B K : ℝ} (g : V → ℝ) (hg : ∀ x, |g x| ≤ B * (1 + ‖x‖) ^ (-((finrank ℝ V : ℝ) / 2)))
    (hlog : ∀ R : ℝ, 1 ≤ R → ∫⁻ x in ball (0 : V) R, ENNReal.ofReal ((1 + ‖x‖) ^ (-(finrank ℝ V : ℝ))) ≤
      ENNReal.ofReal (K * (1 + Real.log R))) :
    ∫⁻ x, ENNReal.ofReal (g x ^ 2) ∂(volume.withDensity D) ≤
      max C₀ (volume (ball (0 : V) 1))⁻¹ *
        ENNReal.ofReal (B ^ 2 * (K * (1 + Real.log n / finrank ℝ V))) := by
  set d := finrank ℝ V
  have hdpos : (0 : ℝ) < d := by exact_mod_cast Module.finrank_pos
  have hn0 : 0 < n := by linarith
  have hball := gdhs_d_ball volume D hD (wProf_antitone hdpos.le) C₀ hC₀ hn0 hDC hmass
  have hR : 1 ≤ n ^ ((d : ℝ)⁻¹) := Real.one_le_rpow hn (by positivity)
  have hlogR : Real.log (n ^ ((d : ℝ)⁻¹)) = Real.log n / d := by
    rw [Real.log_rpow hn0]; field_simp
  calc ∫⁻ x, ENNReal.ofReal (g x ^ 2) ∂(volume.withDensity D)
      ≤ ∫⁻ x, ENNReal.ofReal (B ^ 2) * wProf d ‖x‖ ∂(volume.withDensity D) := by
        refine lintegral_mono fun x => ?_
        rw [wProf_norm, ← ENNReal.ofReal_mul (sq_nonneg B)]
        refine ENNReal.ofReal_le_ofReal ?_
        have h3 : ((1 + ‖x‖) ^ (-((d : ℝ) / 2))) ^ 2 = (1 + ‖x‖) ^ (-(d : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; congr 1; push_cast; ring
        calc g x ^ 2 = |g x| ^ 2 := (sq_abs _).symm
          _ ≤ (B * (1 + ‖x‖) ^ (-((d : ℝ) / 2))) ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg _) (hg x) 2
          _ = _ := by rw [mul_pow, h3]
    _ = ENNReal.ofReal (B ^ 2) * ∫⁻ x, wProf d ‖x‖ ∂(volume.withDensity D) :=
        lintegral_const_mul _ ((wProf_antitone hdpos.le).measurable.comp measurable_norm)
    _ ≤ ENNReal.ofReal (B ^ 2) * (max C₀ (volume (ball (0 : V) 1))⁻¹ *
          ∫⁻ x in ball (0 : V) (n ^ ((d : ℝ)⁻¹)), wProf d ‖x‖) := by gcongr
    _ ≤ ENNReal.ofReal (B ^ 2) * (max C₀ (volume (ball (0 : V) 1))⁻¹ *
          ENNReal.ofReal (K * (1 + Real.log (n ^ ((d : ℝ)⁻¹))))) := by
        gcongr
        simp only [wProf_norm]
        exact hlog _ hR
    _ = _ := by
        rw [hlogR, mul_left_comm, ← ENNReal.ofReal_mul (sq_nonneg B)]

/-- **`lem:gdhs`(d), noise part**: if the density of `μ^ε_T` satisfies `D^ε ≤ C min{1, n w_{2β}}` (`eq:tr-noisyk`),
then (i) `∫ a dμ^ε ≤ C ∫ a min{1, n w_{2β}}` for every `a ≥ 0`; (ii) with `n = N^{2β}` (`N > 0`), the tail order
`∫_{|ω|>N} w_{2β+2γ} ≤ K N^{d-2β-2γ}` and `N^{d-2γ} ≤ K' ∫_{|ω|≤N} w_γ²` (hypotheses):
`∫ w_γ² dμ^ε ≤ C(1 + K K') ∫_{|ω|≤N} w_γ²`. -/
theorem gdhs_d_noise (Dε : V → ℝ≥0∞) (hD : Measurable Dε) {C n β : ℝ} (hC : 0 ≤ C)
    (hDε : ∀ x, Dε x ≤ ENNReal.ofReal (C * min 1 (n * (1 + ‖x‖) ^ (-(2 * β))))) :
    (∀ a : V → ℝ≥0∞, Measurable a →
      ∫⁻ x, a x ∂(volume.withDensity Dε) ≤
        ∫⁻ x, ENNReal.ofReal (C * min 1 (n * (1 + ‖x‖) ^ (-(2 * β)))) * a x) ∧
    (∀ {N γ K K' : ℝ}, 0 < N → n = N ^ (2 * β) → 0 ≤ K → 0 ≤ K' →
      ∫⁻ x in {x : V | N < ‖x‖}, ENNReal.ofReal ((1 + ‖x‖) ^ (-(2 * β + 2 * γ))) ≤
        ENNReal.ofReal (K * N ^ ((finrank ℝ V : ℝ) - 2 * β - 2 * γ)) →
      ENNReal.ofReal (N ^ ((finrank ℝ V : ℝ) - 2 * γ)) ≤
        ENNReal.ofReal K' * ∫⁻ x in closedBall (0 : V) N, ENNReal.ofReal ((1 + ‖x‖) ^ (-(2 * γ))) →
      ∫⁻ x, ENNReal.ofReal ((1 + ‖x‖) ^ (-(2 * γ))) ∂(volume.withDensity Dε) ≤
        ENNReal.ofReal C * (1 + ENNReal.ofReal K * ENNReal.ofReal K') *
          ∫⁻ x in closedBall (0 : V) N, ENNReal.ofReal ((1 + ‖x‖) ^ (-(2 * γ)))) := by
  have hmain : ∀ a : V → ℝ≥0∞, Measurable a →
      ∫⁻ x, a x ∂(volume.withDensity Dε) ≤
        ∫⁻ x, ENNReal.ofReal (C * min 1 (n * (1 + ‖x‖) ^ (-(2 * β)))) * a x := by
    intro a ha
    rw [lintegral_withDensity_eq_lintegral_mul _ hD ha]
    exact lintegral_mono fun x => by simp only [Pi.mul_apply]; gcongr; exact hDε x
  refine ⟨hmain, fun {N γ K K'} hN hnN hK hK' htail hlow => ?_⟩
  set w : V → ℝ≥0∞ := fun x => ENNReal.ofReal ((1 + ‖x‖) ^ (-(2 * γ)))
  have hwm : Measurable w := by fun_prop
  set Iin := ∫⁻ x in closedBall (0 : V) N, w x
  have hsplit := lintegral_add_compl (fun x => ENNReal.ofReal (C * min 1 (n * (1 + ‖x‖) ^ (-(2 * β)))) * w x)
    (μ := volume) (measurableSet_closedBall (x := (0 : V)) (ε := N))
  have hcompl : (closedBall (0 : V) N)ᶜ = {x : V | N < ‖x‖} := by ext; simp
  have hin : ∫⁻ x in closedBall (0 : V) N, ENNReal.ofReal (C * min 1 (n * (1 + ‖x‖) ^ (-(2 * β)))) * w x ≤
      ENNReal.ofReal C * Iin := by
    rw [← lintegral_const_mul _ hwm]
    refine lintegral_mono fun x => ?_
    gcongr
    exact mul_le_of_le_one_right hC (min_le_left _ _)
  have hout : ∫⁻ x in {x : V | N < ‖x‖}, ENNReal.ofReal (C * min 1 (n * (1 + ‖x‖) ^ (-(2 * β)))) * w x ≤
      ENNReal.ofReal C * (ENNReal.ofReal K * ENNReal.ofReal K' * Iin) := by
    calc _ ≤ ∫⁻ x in {x : V | N < ‖x‖}, ENNReal.ofReal C * (ENNReal.ofReal n *
            ENNReal.ofReal ((1 + ‖x‖) ^ (-(2 * β + 2 * γ)))) := by
          refine lintegral_mono fun x => ?_
          have h1 : 0 < 1 + ‖x‖ := by positivity
          have hn0 : 0 ≤ n := by rw [hnN]; positivity
          show ENNReal.ofReal (C * min 1 (n * (1 + ‖x‖) ^ (-(2 * β)))) * ENNReal.ofReal ((1 + ‖x‖) ^ (-(2 * γ))) ≤ _
          rw [← ENNReal.ofReal_mul' (by positivity), ← ENNReal.ofReal_mul hn0, ← ENNReal.ofReal_mul hC]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [show (1 + ‖x‖) ^ (-(2 * β + 2 * γ)) = (1 + ‖x‖) ^ (-(2 * β)) * (1 + ‖x‖) ^ (-(2 * γ)) by
            rw [← Real.rpow_add h1]; ring_nf]
          have := min_le_right 1 (n * (1 + ‖x‖) ^ (-(2 * β)))
          have hw0 : 0 ≤ (1 + ‖x‖) ^ (-(2 * γ)) := by positivity
          calc C * min 1 (n * (1 + ‖x‖) ^ (-(2 * β))) * (1 + ‖x‖) ^ (-(2 * γ))
              ≤ C * (n * (1 + ‖x‖) ^ (-(2 * β))) * (1 + ‖x‖) ^ (-(2 * γ)) := by gcongr
            _ = _ := by ring
      _ = ENNReal.ofReal C * (ENNReal.ofReal n * ∫⁻ x in {x : V | N < ‖x‖},
            ENNReal.ofReal ((1 + ‖x‖) ^ (-(2 * β + 2 * γ)))) := by
          rw [lintegral_const_mul _ (by fun_prop), lintegral_const_mul _ (by fun_prop)]
      _ ≤ ENNReal.ofReal C * (ENNReal.ofReal n * ENNReal.ofReal (K * N ^ ((finrank ℝ V : ℝ) - 2 * β - 2 * γ))) := by
          gcongr
      _ = ENNReal.ofReal C * (ENNReal.ofReal K * ENNReal.ofReal (N ^ ((finrank ℝ V : ℝ) - 2 * γ))) := by
          congr 1
          rw [← ENNReal.ofReal_mul (by rw [hnN]; positivity), ← ENNReal.ofReal_mul hK]
          congr 1
          rw [hnN, mul_left_comm, ← Real.rpow_add hN]; ring_nf
      _ ≤ ENNReal.ofReal C * (ENNReal.ofReal K * (ENNReal.ofReal K' * Iin)) := by gcongr
      _ = _ := by ring
  calc ∫⁻ x, w x ∂(volume.withDensity Dε)
      ≤ ∫⁻ x, ENNReal.ofReal (C * min 1 (n * (1 + ‖x‖) ^ (-(2 * β)))) * w x := hmain w hwm
    _ = _ := hsplit.symm
    _ ≤ ENNReal.ofReal C * Iin + ENNReal.ofReal C * (ENNReal.ofReal K * ENNReal.ofReal K' * Iin) := by
        rw [hcompl]; gcongr
    _ = _ := by ring

end GaussianLean

namespace GaussianLean.Christoffel

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- **`lem:gdhs`(d) for `μ_T = k_T f₀ λ`**: the density bound `D ≤ C₀` is discharged by `gd-lem:christ`(1)
(`christDens_le`); the mass bound `μ_T(ℝ^d) ≤ n` (`gd-lem:bessel`(a)) is the remaining hypothesis. For
`|g| ≤ B w_γ`: `∫|g| dμ_T ≤ C B n^{1-γ/d}` (`0 ≤ γ < d`), `∫ g² dμ_T ≤ C B²` (`γ > d/2`), with `C` depending only on
`D`, `C_F`, `M`, `γ`. -/
theorem gdhs_d_christ [Nontrivial V] {D : Set V} (hD : Bornology.IsBounded D) (CF M : ℝ) (hCF : 0 ≤ CF) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ F : V → ℝ, (∀ x, 0 < F x) → Measurable F →
      (∀ ω ζ, F ω ≤ CF * (1 + ‖ζ‖) ^ M * F (ω - ζ)) →
      ∀ (T : Finset V), (∀ t ∈ T, t ∈ D) → ∀ {n : ℝ}, 0 < n → ∫⁻ x, christDens F T x ≤ ENNReal.ofReal n →
      ∀ {γ B : ℝ} (g : V → ℝ), 0 ≤ B → (∀ x, |g x| ≤ B * (1 + ‖x‖) ^ (-γ)) →
        (0 ≤ γ → γ < finrank ℝ V →
          ∫⁻ x, ENNReal.ofReal |g x| ∂(volume.withDensity (christDens F T)) ≤
            max (ENNReal.ofReal C₀) (volume (Metric.ball (0 : V) 1))⁻¹ *
              ENNReal.ofReal (B * (n ^ (1 - γ / finrank ℝ V) * Taper.ballRpowConst V (-γ)))) ∧
        ((finrank ℝ V : ℝ) < 2 * γ →
          ∫⁻ x, ENNReal.ofReal (g x ^ 2) ∂(volume.withDensity (christDens F T)) ≤
            ENNReal.ofReal C₀ * ENNReal.ofReal (B ^ 2 * ∫ x : V, (1 + ‖x‖) ^ (-(2 * γ)))) := by
  obtain ⟨C₀, hC₀, h⟩ := christDens_le hD CF M hCF
  refine ⟨C₀, hC₀, fun F hF hFm hr T hT n hn hmass γ B g hB hg => ⟨fun hγ hγd => ?_, fun hγd => ?_⟩⟩
  · exact GaussianLean.gdhs_d_abs_power _ (measurable_christDens hFm T) _ ENNReal.ofReal_ne_top hn
      (h F hF hFm hr T hT) hmass hγ hγd hB g hg
  · exact GaussianLean.gdhs_d_sq_gt _ (measurable_christDens hFm T) _ (h F hF hFm hr T hT) hγd g hg

end GaussianLean.Christoffel
