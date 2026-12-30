import MLEJets.NlBetaCross
import MLEJets.Bridge.NlBetaMixedBook_53d

/-!
# upper bounds and the noise decoupling for a jet coordinate with a power envelope

Paper: `supp/part2.tex`, proof of `prop:nlbeta`(a) ("the other coordinates are as in Theorem part2(a)(i)") and
`prop:nlnoise` (last sentence), read with the coordinate's own weight `b_γ(N)² = ∫_{|ω|≤N}(1+|ω|)^{-2γ}`
(`powW_53d`).

For a jet coordinate whose centred symbol has the power envelope `|s^c_a| ≤ B(1+|ω|)^{-γ}`:

* **`pow_moment_53g`**: for a density `k ≤ C₀`, `k ≤ A(1+|ω|)^{-2β₀}`, `A ≤ C_AN^{2β₀}`,
  `∫(1+|ω|)^{-2γ}k ≤ C b_γ(N)²` (low frequencies: `C₀b_γ(N)²`; high frequencies: `C N^{d-2γ} ≤ C' b_γ(N)²` by
  `powW_lower_53d`).
* **`info_cross_pow_53g`**: on the noisy model, `I_{n,aa} ≤ B²C b_γ(N_n)²` and
  `|I_{n,ae}| ≤ (2σ²)^{-1}BC(b_γ(N_n)²N_n^d)^{1/2}` (the second from `∫|s_a|dμ^ε_T`, the pointwise
  `w ≤ (tw² + t^{-1})/2` and `μ^ε_T(ℝ^d) ≤ CN_n^d`).
* **`hcross_pow_53g`**: for every `δ > 0`, eventually `|I_{n,ae} + I_{n,ea}| ≤ 2δ(b_γ(N_n)² n)^{1/2}` (weighted
  decoupling; `N_n^d = n^{d/(2β₀)} = o(n)`).
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBeta

open MeasureTheory Filter Topology Set Metric GaussianLean Module Matrix
open MLEJets.Bridge GaussianLean.Skeleton
open scoped ENNReal

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

lemma powW_zero_53g (N : ℝ) (hN : 0 ≤ N) :
    powW_53d d 0 N = N ^ d * (volume : Measure E).real (ball (0 : E) 1) := by
  unfold powW_53d
  simp only [mul_zero, neg_zero, Real.rpow_zero]
  rw [setIntegral_const, smul_eq_mul, mul_one, vol_closedBall_53d hN]

/-- `N^{d−2γ} ≤ 2^{2γ}|B_1|^{-1} b_γ(N)²` for `N ≥ 1`. -/
lemma rpow_le_powW_53g (hd : 1 ≤ d) {γ : ℝ} (hγ : 0 ≤ γ) {N : ℝ} (hN : 1 ≤ N) :
    N ^ ((d : ℝ) - 2 * γ) ≤ 2 ^ (2 * γ) / (volume : Measure E).real (ball (0 : E) 1) * powW_53d d γ N := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hV : 0 < (volume : Measure E).real (ball (0 : E) 1) :=
    ENNReal.toReal_pos (measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne
  set V := (volume : Measure E).real (ball (0 : E) 1)
  have hN0 : 0 < N := by linarith
  have hlow := powW_lower_53d (d := d) hγ hN0.le
  have h1 : (2 * N) ^ (-(2 * γ)) ≤ (1 + N) ^ (-(2 * γ)) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
  have e1 : N ^ ((d : ℝ) - 2 * γ) = 2 ^ (2 * γ) * ((2 * N) ^ (-(2 * γ)) * N ^ d) := by
    rw [Real.mul_rpow (by norm_num) hN0.le, Real.rpow_sub hN0, Real.rpow_natCast, Real.rpow_neg hN0.le,
      Real.rpow_neg (by norm_num)]
    have : (2 : ℝ) ^ (2 * γ) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
    field_simp
  rw [e1, div_mul_eq_mul_div, le_div_iff₀ hV, mul_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc (2 * N) ^ (-(2 * γ)) * (N ^ d * V) ≤ (1 + N) ^ (-(2 * γ)) * (N ^ d * V) := by gcongr
    _ ≤ _ := hlow

/-- **The power moment**: `∫(1+|ω|)^{-2γ}k ≤ C b_γ(N)²` for a density with `k ≤ C₀` and
`k ≤ A(1+|ω|)^{-2β₀}`, `A ≤ C_AN^{2β₀}`, `N ≥ 1`. -/
theorem pow_moment_53g (hd : 1 ≤ d) {β₀ C₀ CA γ : ℝ} (hβ : (d : ℝ) < 2 * β₀) (hC₀ : 0 ≤ C₀) (hCA : 0 ≤ CA)
    (hγ : 0 ≤ γ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : E → ℝ) (N A : ℝ), 1 ≤ N → A ≤ CA * N ^ (2 * β₀) →
      (∀ ω, k ω ≤ C₀) → (∀ ω, k ω ≤ A * (1 + ‖ω‖) ^ (-(2 * β₀))) →
      ∫⁻ ω, ENNReal.ofReal ((1 + ‖ω‖) ^ (-(2 * γ)) * k ω) ≤ ENNReal.ofReal (C * powW_53d d γ N) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hV : 0 < (volume : Measure E).real (ball (0 : E) 1) :=
    ENNReal.toReal_pos (measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne
  set V := (volume : Measure E).real (ball (0 : E) 1)
  have hfr : (Module.finrank ℝ E : ℝ) = d := by rw [finrank_euclideanSpace_fin]
  set s := 2 * γ + 2 * β₀
  have hs : (d : ℝ) < s := by simp only [s]; linarith
  set Ct := (d : ℝ) * V / (s - d)
  have hCt : 0 ≤ Ct := div_nonneg (by positivity) (by linarith)
  refine ⟨C₀ + CA * Ct * (2 ^ (2 * γ) / V), by positivity, fun k N A hN hA hkC hkA => ?_⟩
  have hN0 : 0 < N := by linarith
  have hW := powW_nonneg_53d (d := d) γ N
  set w : E → ℝ := fun ω => (1 + ‖ω‖) ^ (-(2 * γ))
  have hw0 : ∀ ω, 0 ≤ w ω := fun ω => by positivity
  have hwm : Measurable w := (continuous_wpow_53d _).measurable
  rw [← lintegral_add_compl _ (measurableSet_closedBall (x := (0 : E)) (ε := N))]
  -- low frequencies
  have hlow : ∫⁻ ω in closedBall (0 : E) N, ENNReal.ofReal (w ω * k ω) ≤
      ENNReal.ofReal (C₀ * powW_53d d γ N) := by
    calc ∫⁻ ω in closedBall (0 : E) N, ENNReal.ofReal (w ω * k ω)
        ≤ ∫⁻ ω in closedBall (0 : E) N, ENNReal.ofReal (C₀ * w ω) :=
          lintegral_mono fun ω => ENNReal.ofReal_le_ofReal (by
            rw [mul_comm C₀]; exact mul_le_mul_of_nonneg_left (hkC ω) (hw0 ω))
      _ = ENNReal.ofReal (∫ ω in closedBall (0 : E) N, C₀ * w ω) :=
          (ofReal_integral_eq_lintegral_ofReal ((integrableOn_wpow_53d _ (isCompact_closedBall 0 N)).const_mul C₀)
            (Eventually.of_forall fun ω => mul_nonneg hC₀ (hw0 ω))).symm
      _ = ENNReal.ofReal (C₀ * powW_53d d γ N) := by rw [integral_const_mul]; rfl
  -- high frequencies
  have hset : (closedBall (0 : E) N)ᶜ = {x : E | N < ‖x‖} := by ext x; simp
  have hhigh : ∫⁻ ω in (closedBall (0 : E) N)ᶜ, ENNReal.ofReal (w ω * k ω) ≤
      ENNReal.ofReal (CA * Ct * N ^ ((d : ℝ) - 2 * γ)) := by
    rw [hset]
    have hA0 : max A 0 ≤ CA * N ^ (2 * β₀) := max_le hA (by positivity)
    calc ∫⁻ ω in {x : E | N < ‖x‖}, ENNReal.ofReal (w ω * k ω)
        ≤ ∫⁻ ω in {x : E | N < ‖x‖}, ENNReal.ofReal (max A 0) * ENNReal.ofReal ((1 + ‖ω‖) ^ (-s)) := by
          refine lintegral_mono fun ω => ?_
          rw [← ENNReal.ofReal_mul (le_max_right _ _)]
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 : (1 + ‖ω‖) ^ (-s) = w ω * (1 + ‖ω‖) ^ (-(2 * β₀)) := by
            simp only [w, s]; rw [← Real.rpow_add (by positivity)]; ring_nf
          rw [h1]
          calc w ω * k ω ≤ w ω * (A * (1 + ‖ω‖) ^ (-(2 * β₀))) := mul_le_mul_of_nonneg_left (hkA ω) (hw0 ω)
            _ ≤ w ω * (max A 0 * (1 + ‖ω‖) ^ (-(2 * β₀))) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) (hw0 ω)
            _ = _ := by ring
      _ = ENNReal.ofReal (max A 0) * ∫⁻ ω in {x : E | N < ‖x‖}, ENNReal.ofReal ((1 + ‖ω‖) ^ (-s)) :=
          lintegral_const_mul _ (ENNReal.measurable_ofReal.comp (continuous_wpow_53d _).measurable)
      _ ≤ ENNReal.ofReal (max A 0) * ENNReal.ofReal ((d : ℝ) * V * (N ^ ((d : ℝ) - s) / (s - d))) := by
          gcongr
          have := lintegral_tail_rpow_le (μ := (volume : Measure E)) (s := s) (by rw [hfr]; exact hs) hN0
          rw [hfr] at this
          exact this
      _ = ENNReal.ofReal (max A 0 * ((d : ℝ) * V * (N ^ ((d : ℝ) - s) / (s - d)))) :=
          (ENNReal.ofReal_mul (le_max_right _ _)).symm
      _ ≤ ENNReal.ofReal (CA * Ct * N ^ ((d : ℝ) - 2 * γ)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hpos : 0 ≤ (d : ℝ) * V * (N ^ ((d : ℝ) - s) / (s - d)) :=
            mul_nonneg (by positivity) (div_nonneg (by positivity) (by linarith))
          calc max A 0 * ((d : ℝ) * V * (N ^ ((d : ℝ) - s) / (s - d)))
              ≤ CA * N ^ (2 * β₀) * ((d : ℝ) * V * (N ^ ((d : ℝ) - s) / (s - d))) :=
                mul_le_mul_of_nonneg_right hA0 hpos
            _ = CA * Ct * (N ^ (2 * β₀) * N ^ ((d : ℝ) - s)) := by simp only [Ct]; ring
            _ = CA * Ct * N ^ ((d : ℝ) - 2 * γ) := by
                rw [← Real.rpow_add hN0]; congr 2; simp only [s]; ring
  have hrp := rpow_le_powW_53g (d := d) hd hγ hN
  calc (∫⁻ ω in closedBall (0 : E) N, ENNReal.ofReal (w ω * k ω)) +
        ∫⁻ ω in (closedBall (0 : E) N)ᶜ, ENNReal.ofReal (w ω * k ω)
      ≤ ENNReal.ofReal (C₀ * powW_53d d γ N) + ENNReal.ofReal (CA * Ct * N ^ ((d : ℝ) - 2 * γ)) :=
        add_le_add hlow hhigh
    _ = ENNReal.ofReal (C₀ * powW_53d d γ N + CA * Ct * N ^ ((d : ℝ) - 2 * γ)) :=
        (ENNReal.ofReal_add (by positivity) (by positivity)).symm
    _ ≤ ENNReal.ofReal ((C₀ + CA * Ct * (2 ^ (2 * γ) / V)) * powW_53d d γ N) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have : CA * Ct * N ^ ((d : ℝ) - 2 * γ) ≤ CA * Ct * (2 ^ (2 * γ) / V * powW_53d d γ N) :=
          mul_le_mul_of_nonneg_left hrp (by positivity)
        nlinarith

namespace NlBetaFamily

variable {q r : ℕ} (P : NlBetaFamily q r d) (L : ℕ → ℝ) (K : ℕ → ℕ)
  (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (Δ : ℕ → Fin (q + 1) → ℝ) (hΔ : ∀ n a, 0 < Δ n a)
  (σ0sq : ℝ) (hσ : 0 < σ0sq)

/-- **Upper bound and noise cross term for a power envelope** (every design in a bounded set): if
`|s^c_a| ≤ B(1+|ω|)^{-γ}`, then `I_{n,aa} ≤ B²C b_γ(N_n)²` and `|I_{n,ae}| ≤ (2σ²)^{-1}BC(b_γ(N_n)²N_n^d)^{1/2}`. -/
theorem info_cross_pow_53g (hd : 1 ≤ d) (hL : ∀ n, L n = Lsc P.β0 (K n)) {D : Set E} (hD : Bornology.IsBounded D)
    (hxD : ∀ n j, xd n j ∈ D) (A : P2Atoms (q + 1) r K) {γ : ℝ} (hγ : 0 ≤ γ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : Fin q) (B : ℝ), 0 ≤ B → ∀ n, 1 ≤ K n →
      (∀ ω, |P.Dℓ P.ϑ0 P.η0 ω (uncentreCLM (iτ := P.iτ) (iβ := P.iβ) (L n) (Pi.single a 1))| ≤
        B * (1 + ‖ω‖) ^ (-γ)) →
      ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).Info n 0 ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).η0
        (Fin.castSucc a) (Fin.castSucc a) ≤ B ^ 2 * C * powW_53d d γ (noiseFreq P.β0 (K n)) ∧
      |((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).Info n 0 ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).η0
        (Fin.castSucc a) (Fin.last q)| ≤
        (2 * σ0sq)⁻¹ * (B * (C * Real.sqrt (powW_53d d γ (noiseFreq P.β0 (K n)) * noiseFreq P.β0 (K n) ^ d))) := by
  have hfr : (finrank ℝ E : ℝ) = d := by rw [finrank_euclideanSpace_fin]
  have hβd : (d : ℝ) < 2 * P.β0 := P.dim_lt
  have hβ0 : 0 < P.β0 := by have : (0 : ℝ) < d := by exact_mod_cast hd
                            linarith [P.dim_lt]
  have hc := P.c0_pos
  have hC := P.C0_pos
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hV : 0 < (volume : Measure E).real (ball (0 : E) 1) :=
    ENNReal.toReal_pos (measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne
  set V := (volume : Measure E).real (ball (0 : E) 1)
  obtain ⟨C₀, hC₀, hch⟩ := Christoffel.christDens_le hD (P.C0 / P.c0) (2 * P.β0) (by positivity)
  obtain ⟨C1, hC1, hm1⟩ := pow_moment_53g (d := d) hd hβd hC₀ (CA := P.C0 / σ0sq) (by positivity) hγ
  obtain ⟨C2, hC2, hm2⟩ := pow_moment_53g (d := d) hd hβd hC₀ (CA := P.C0 / σ0sq) (by positivity) le_rfl
  refine ⟨C1 + C2 * V, by positivity, fun a B hB n hn hsym => ?_⟩
  set C := P.noisyCov L K xd Δ hΔ σ0sq hσ
  set N := noiseFreq P.β0 (K n)
  set s : E → ℝ := fun ω => P.Dℓ P.ϑ0 P.η0 ω (uncentreCLM (iτ := P.iτ) (iβ := P.iβ) (L n) (Pi.single a 1))
  have hsm : Measurable s := P.measurable_Dℓ _ _ _
  have hfi : Integrable P.f0 := P.integrable_exp _ _
  have hf0 : ∀ ω, 0 < P.f0 ω := fun ω => Real.exp_pos _
  have hfe : ∀ ω, P.f0 (-ω) = P.f0 ω := fun ω => by simp only [f0]; rw [P.even]
  have hKn : (1 : ℝ) ≤ K n := by exact_mod_cast hn
  have hN1 : 1 ≤ N := Real.one_le_rpow hKn (by positivity)
  have hN0 : 0 < N := by linarith
  have hNpow : N ^ (2 * P.β0) = K n := by
    simp only [N, noiseFreq]
    rw [← Real.rpow_mul (by positivity)]
    rw [show 1 / (2 * P.β0) * (2 * P.β0) = 1 by field_simp, Real.rpow_one]
  have hW0 : 0 < powW_53d d γ N := powW_pos_53d hγ hN0 hd
  -- the density of `μ^ε_T`
  set k : E → ℝ := fun ω => gramDensEps volume (xd n) P.f0 σ0sq ω
  have hk0 : ∀ ω, 0 ≤ k ω := gramDensEps_nonneg (μ := volume) (xd n) (fun ω => (hf0 ω).le) hfi hσ
  have hkm : Measurable k := measurable_gramDensEps (xd n) P.f0_meas σ0sq
  have hkm' : Measurable fun ω => ENNReal.ofReal (k ω) := ENNReal.measurable_ofReal.comp hkm
  have hkC : ∀ ω, k ω ≤ C₀ := fun ω => (ENNReal.ofReal_le_ofReal_iff hC₀).1
    ((gramDensEps_le_christDens (xd n) hfi (fun ω => (hf0 ω).le) hfe hσ ω).trans
      (hch P.f0 hf0 P.f0_meas P.ratio0 _ (fun t ht => by
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 ht; exact hxD n j) ω))
  set Aₙ := (K n : ℝ) * P.C0 / σ0sq
  have hkA : ∀ ω, k ω ≤ Aₙ * (1 + ‖ω‖) ^ (-(2 * P.β0)) := fun ω => by
    refine (gramDensEps_le_noise (μ := volume) (xd n) (fun ω => (hf0 ω).le) hfi hσ ω).trans ?_
    have := P.hi ω
    simp only [Aₙ, f0] at this ⊢
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hσ, mul_assoc]
    exact mul_le_mul_of_nonneg_left this (by positivity)
  have hAN : Aₙ ≤ P.C0 / σ0sq * N ^ (2 * P.β0) := by rw [hNpow]; simp only [Aₙ]; ring_nf; rfl
  have hM1 := hm1 k N Aₙ hN1 hAN hkC hkA
  have hM2 := hm2 k N Aₙ hN1 hAN hkC hkA
  rw [powW_zero_53g N hN0.le] at hM2
  simp only [mul_zero, neg_zero, Real.rpow_zero, one_mul] at hM2
  -- pointwise bounds on the symbol
  have hw : ∀ ω : E, ((1 + ‖ω‖) ^ (-γ)) ^ 2 = (1 + ‖ω‖) ^ (-(2 * γ)) := fun ω => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; congr 1; push_cast; ring
  have hw1 : ∀ ω : E, (1 + ‖ω‖) ^ (-γ) ≤ 1 := fun ω =>
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg ω]) (by linarith)
  have hs2pt : ∀ ω, s ω ^ 2 ≤ B ^ 2 * (1 + ‖ω‖) ^ (-(2 * γ)) := fun ω => by
    rw [← hw ω, ← mul_pow, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hsym ω) 2
  have hsB : ∀ ω, |s ω| ≤ B := fun ω => (hsym ω).trans (mul_le_of_le_one_right hB (hw1 ω))
  constructor
  · -- `I_{n,aa} ≤ ½∫ s²k ≤ ½B²C₁b_γ(N)²`
    have hs2 : Integrable (fun ω => s ω ^ 2 * P.f0 ω) := by
      refine (hfi.const_mul (B ^ 2)).mono' ((hsm.pow_const 2).mul P.f0_meas).aestronglyMeasurable
        (Eventually.of_forall fun ω => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (hf0 ω).le)]
      have : s ω ^ 2 ≤ B ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hsB ω) 2
      exact mul_le_mul_of_nonneg_right this (hf0 ω).le
    have hI := P2CovData.info_le_integral_L2 (C := C) A n (P.noisy_F_zero L K xd Δ hΔ σ0sq hσ n) hf0 P.f0_meas
      (Fin.castSucc_ne_last a) hsm (fun ω => P.noisy_dF_div L K xd Δ hΔ σ0sq hσ n a ω) hs2
    refine hI.trans ?_
    have hint_eq : ∫ ω, s ω ^ 2 * k ω = (∫⁻ ω, ENNReal.ofReal (s ω ^ 2 * k ω)).toReal := by
      rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun ω => mul_nonneg (sq_nonneg _) (hk0 ω))
        ((hsm.pow_const 2).mul hkm).aestronglyMeasurable]
    have hlint : ∫⁻ ω, ENNReal.ofReal (s ω ^ 2 * k ω) ≤ ENNReal.ofReal (B ^ 2 * (C1 * powW_53d d γ N)) := by
      calc ∫⁻ ω, ENNReal.ofReal (s ω ^ 2 * k ω)
          ≤ ∫⁻ ω, ENNReal.ofReal (B ^ 2) * ENNReal.ofReal ((1 + ‖ω‖) ^ (-(2 * γ)) * k ω) :=
            lintegral_mono fun ω => by
              rw [← ENNReal.ofReal_mul (sq_nonneg _)]
              refine ENNReal.ofReal_le_ofReal ?_
              rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (hs2pt ω) (hk0 ω)
        _ = ENNReal.ofReal (B ^ 2) * ∫⁻ ω, ENNReal.ofReal ((1 + ‖ω‖) ^ (-(2 * γ)) * k ω) :=
            lintegral_const_mul _ (ENNReal.measurable_ofReal.comp
              ((continuous_wpow_53d _).measurable.mul hkm))
        _ ≤ ENNReal.ofReal (B ^ 2) * ENNReal.ofReal (C1 * powW_53d d γ N) := by gcongr
        _ = _ := (ENNReal.ofReal_mul (sq_nonneg _)).symm
    change (∫ ω, s ω ^ 2 * k ω) / 2 ≤ _
    rw [hint_eq]
    have ht := ENNReal.toReal_le_of_le_ofReal (by positivity) hlint
    have hW := hW0.le
    calc _ ≤ B ^ 2 * (C1 * powW_53d d γ N) / 2 := by gcongr
      _ ≤ B ^ 2 * (C1 + C2 * V) * powW_53d d γ N := by
          have : 0 ≤ B ^ 2 * (C2 * V) * powW_53d d γ N := by positivity
          have : 0 ≤ B ^ 2 * C1 * powW_53d d γ N := by positivity
          nlinarith
  · -- the cross term: `|I_{ae}| ≤ (2σ²)^{-1}∫|s| dμ^ε_T`
    have ha : Fin.castSucc a ≠ C.e := Fin.castSucc_ne_last a
    have hsf : Integrable (fun ω => s ω * P.f0 ω) := P.integrable_Dℓ_mul_f0 _
    have hg : ∀ ω, (C.Δ n (Fin.castSucc a))⁻¹ * C.dF n C.η0 (Fin.castSucc a) ω = s ω * P.f0 ω :=
      fun ω => P.noisy_dF_div L K xd Δ hΔ σ0sq hσ n a ω
    have hdFi : Integrable (C.dF n C.η0 (Fin.castSucc a)) := by
      have hΔ' := (C.Δ_pos n (Fin.castSucc a)).ne'
      have e : C.dF n C.η0 (Fin.castSucc a) = fun ω => C.Δ n (Fin.castSucc a) * (s ω * P.f0 ω) := by
        funext ω
        rw [← hg ω, ← mul_assoc, mul_inv_cancel₀ hΔ', one_mul]
      rw [e]; exact hsf.const_mul _
    obtain ⟨hsplit, hP, hM⟩ := C.dSig_split n C.η0 ha hdFi
    have hcr := (C.nlnoise_finite A n).2 (Fin.castSucc a) _ _ hP hM hsplit
    beta_reduce at hcr
    have hgi : Integrable (fun ω => (C.Δ n (Fin.castSucc a))⁻¹ * C.dF n C.η0 (Fin.castSucc a) ω) :=
      hdFi.const_mul _
    have htr := trace_inv_mul_specCov_posneg_eq (μ := volume) (C.x n) hf0 hfi P.f0_meas hσ hgi hsm hg
    have hSig : C.Sig n 0 C.η0 = specCov volume (C.x n) P.f0 + σ0sq • (1 : Matrix (Fin (C.K n)) (Fin (C.K n)) ℝ) := by
      rw [C.Sig_zero]
      show specCov volume (C.x n) (C.F n 0 C.η0) + σ0sq • 1 = _
      rw [P.noisy_F_zero L K xd Δ hΔ σ0sq hσ n]
    have hPe : specCov volume (C.x n) (fun ω => (C.Δ n (Fin.castSucc a))⁻¹ * max (C.dF n C.η0 (Fin.castSucc a) ω) 0) =
        specCov volume (C.x n) (fun ω => max ((C.Δ n (Fin.castSucc a))⁻¹ * C.dF n C.η0 (Fin.castSucc a) ω) 0) := by
      congr 1; funext ω
      rw [mul_max_of_nonneg _ _ (inv_nonneg.2 (C.Δ_pos n _).le), mul_zero]
    have hMe : specCov volume (C.x n) (fun ω => (C.Δ n (Fin.castSucc a))⁻¹ * max (-C.dF n C.η0 (Fin.castSucc a) ω) 0) =
        specCov volume (C.x n) (fun ω => max (-((C.Δ n (Fin.castSucc a))⁻¹ * C.dF n C.η0 (Fin.castSucc a) ω)) 0) := by
      congr 1; funext ω
      rw [mul_max_of_nonneg _ _ (inv_nonneg.2 (C.Δ_pos n _).le), mul_zero, mul_neg]
    rw [hSig, hPe, hMe, htr] at hcr
    have hs' : C.σ0sq = σ0sq := rfl
    rw [hs'] at hcr
    refine hcr.trans (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (by positivity)))
    -- `∫|s| dμ^ε_T ≤ B∫w k ≤ B(C₁ + C₂V)(b_γ(N)²N^d)^{1/2}` with `w ≤ (tw² + t^{-1})/2`
    set μT := (volume : Measure E).withDensity fun ω => ENNReal.ofReal (k ω)
    set W := powW_53d d γ N
    set X := N ^ d
    have hX0 : 0 < X := by positivity
    set t := Real.sqrt (X / W)
    have ht0 : 0 < t := Real.sqrt_pos.2 (div_pos hX0 hW0)
    have htW : t * W = Real.sqrt (W * X) := by
      have e : W * X = X / W * W ^ 2 := by field_simp
      rw [e, Real.sqrt_mul (div_nonneg hX0.le hW0.le), Real.sqrt_sq hW0.le]
    have htX : t⁻¹ * X = Real.sqrt (W * X) := by
      have h1 : t * t = X / W := Real.mul_self_sqrt (div_nonneg hX0.le hW0.le)
      have h2 : t⁻¹ * X = t * W := by
        field_simp
        rw [sq, h1]; field_simp
      rw [h2, htW]
    have hamgm : ∀ u : ℝ, u ≤ t / 2 * u ^ 2 + 1 / (2 * t) := fun u => by
      have h0 : 0 ≤ (t * u - 1) ^ 2 / (2 * t) := by positivity
      have e : t / 2 * u ^ 2 + 1 / (2 * t) - u = (t * u - 1) ^ 2 / (2 * t) := by field_simp; ring
      linarith
    have hpt : ∀ ω, |s ω| * k ω ≤ B * t / 2 * ((1 + ‖ω‖) ^ (-(2 * γ)) * k ω) + B / (2 * t) * k ω := fun ω => by
      rw [← hw ω]
      calc |s ω| * k ω ≤ (B * (1 + ‖ω‖) ^ (-γ)) * k ω := mul_le_mul_of_nonneg_right (hsym ω) (hk0 ω)
        _ ≤ B * (t / 2 * ((1 + ‖ω‖) ^ (-γ)) ^ 2 + 1 / (2 * t)) * k ω :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hamgm _) hB) (hk0 ω)
        _ = _ := by ring
    have hmw : Measurable fun ω : E => (1 + ‖ω‖) ^ (-(2 * γ)) * k ω :=
      (continuous_wpow_53d _).measurable.mul hkm
    have hlint : ∫⁻ ω, ENNReal.ofReal |s ω| ∂μT ≤
        ENNReal.ofReal (B * ((C1 + C2 * V) * Real.sqrt (W * X))) := by
      rw [lintegral_withDensity_eq_lintegral_mul _ hkm' hsm.abs.ennreal_ofReal]
      calc ∫⁻ ω, ((fun ω => ENNReal.ofReal (k ω)) * fun ω => ENNReal.ofReal |s ω|) ω
          = ∫⁻ ω, ENNReal.ofReal (|s ω| * k ω) := lintegral_congr fun ω => by
            simp only [Pi.mul_apply]; rw [ENNReal.ofReal_mul (abs_nonneg _), mul_comm]
        _ ≤ ∫⁻ ω, (ENNReal.ofReal (B * t / 2) * ENNReal.ofReal ((1 + ‖ω‖) ^ (-(2 * γ)) * k ω) +
              ENNReal.ofReal (B / (2 * t)) * ENNReal.ofReal (k ω)) := lintegral_mono fun ω => by
            rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_add (by have := hk0 ω; positivity) (by have := hk0 ω; positivity)]
            exact ENNReal.ofReal_le_ofReal (hpt ω)
        _ = ENNReal.ofReal (B * t / 2) * (∫⁻ ω, ENNReal.ofReal ((1 + ‖ω‖) ^ (-(2 * γ)) * k ω)) +
              ENNReal.ofReal (B / (2 * t)) * ∫⁻ ω, ENNReal.ofReal (k ω) := by
            have hf1 : Measurable fun ω : E =>
                ENNReal.ofReal (B * t / 2) * ENNReal.ofReal ((1 + ‖ω‖) ^ (-(2 * γ)) * k ω) :=
              measurable_const.mul hmw.ennreal_ofReal
            rw [lintegral_add_left hf1, lintegral_const_mul _ hmw.ennreal_ofReal, lintegral_const_mul _ hkm']
        _ ≤ ENNReal.ofReal (B * t / 2) * ENNReal.ofReal (C1 * W) +
              ENNReal.ofReal (B / (2 * t)) * ENNReal.ofReal (C2 * (X * V)) := by
            gcongr
        _ = ENNReal.ofReal (B * t / 2 * (C1 * W) + B / (2 * t) * (C2 * (X * V))) := by
            rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_add (by positivity) (by positivity)]
        _ ≤ ENNReal.ofReal (B * ((C1 + C2 * V) * Real.sqrt (W * X))) := by
            refine ENNReal.ofReal_le_ofReal ?_
            have e1 : B * t / 2 * (C1 * W) = B * C1 / 2 * (t * W) := by ring
            have e2 : B / (2 * t) * (C2 * (X * V)) = B * C2 * V / 2 * (t⁻¹ * X) := by field_simp
            rw [e1, e2, htW, htX]
            have hq : 0 ≤ Real.sqrt (W * X) := Real.sqrt_nonneg _
            have : 0 ≤ B * C1 * Real.sqrt (W * X) := by positivity
            have : 0 ≤ B * C2 * V * Real.sqrt (W * X) := by positivity
            nlinarith
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hlint

/-- **The weighted decoupling `hcross` for a power coordinate**: if `|s^c_a| ≤ B(1+|ω|)^{-γ}`, then for every
`δ > 0`, eventually `|I_{n,ae} + I_{n,ea}| ≤ 2δ(b_γ(N_n)² n)^{1/2}`. -/
theorem hcross_pow_53g (hd : 1 ≤ d) (hL : ∀ n, L n = Lsc P.β0 (K n)) {D : Set E} (hD : Bornology.IsBounded D)
    (hxD : ∀ n j, xd n j ∈ D) (A : P2Atoms (q + 1) r K) (hK : Tendsto K atTop atTop) {γ : ℝ} (hγ : 0 ≤ γ)
    (a : Fin q) {B : ℝ} (hB : 0 ≤ B)
    (hsym : ∀ n, 1 ≤ K n → ∀ ω, |P.Dℓ P.ϑ0 P.η0 ω (uncentreCLM (iτ := P.iτ) (iβ := P.iβ) (L n) (Pi.single a 1))| ≤
      B * (1 + ‖ω‖) ^ (-γ)) :
    ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop,
      |((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).Info n 0 ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).η0
          (Fin.castSucc a) (Fin.last q) +
        ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).Info n 0 ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).η0
          (Fin.last q) (Fin.castSucc a)| ≤
        2 * δ * Real.sqrt (powW_53d d γ (noiseFreq P.β0 (K n)) *
          (((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).N n : ℝ)) := by
  intro δ hδ
  obtain ⟨C, hC0, hcr⟩ := P.info_cross_pow_53g L K xd Δ hΔ σ0sq hσ hd hL hD hxD A hγ
  set c0 := (2 * σ0sq)⁻¹ * (B * C)
  have hc0 : 0 ≤ c0 := by positivity
  have hβ0 : 0 < P.β0 := by have : (0 : ℝ) < d := by exact_mod_cast hd
                            linarith [P.dim_lt]
  set e := (d : ℝ) / (2 * P.β0)
  have he1 : e < 1 := by simp only [e]; rw [div_lt_one (by linarith)]; exact P.dim_lt
  have hXK : Tendsto (fun n => ((K n : ℕ) : ℝ) ^ (-(1 - e))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by linarith)).comp (tendsto_natCast_atTop_atTop.comp hK)
  have hsm : ∀ᶠ n in atTop, c0 ^ 2 * ((K n : ℕ) : ℝ) ^ (-(1 - e)) ≤ δ ^ 2 := by
    have := hXK.const_mul (c0 ^ 2)
    rw [mul_zero] at this
    exact this.eventually (ge_mem_nhds (by positivity))
  filter_upwards [hsm, hK.eventually_ge_atTop 1] with n hsn hn
  have hKn : (1 : ℝ) ≤ (K n : ℝ) := by exact_mod_cast hn
  have hK0 : (0 : ℝ) < K n := by linarith
  set X := noiseFreq P.β0 (K n) ^ d
  set W := powW_53d d γ (noiseFreq P.β0 (K n))
  have hW0 : 0 ≤ W := powW_nonneg_53d γ _
  have hX0 : 0 ≤ X := pow_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) _
  have hXe : X = (K n : ℝ) ^ e := by
    simp only [X, noiseFreq, e]
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _)]; congr 1; ring
  have h1 := (hcr a B hB n hn (hsym n hn)).2
  have h1' : |((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).Info n 0
      ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).η0 (Fin.castSucc a) (Fin.last q)| ≤ c0 * Real.sqrt (W * X) := by
    refine h1.trans (le_of_eq ?_); simp only [c0]; ring
  have hs := info_symm (P.noisyCov L K xd Δ hΔ σ0sq hσ) A n (Fin.last q) (Fin.castSucc a)
  have hsum : |((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).Info n 0
      ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).η0 (Fin.castSucc a) (Fin.last q) +
      ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).Info n 0
      ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).η0 (Fin.last q) (Fin.castSucc a)| ≤
        2 * (c0 * Real.sqrt (W * X)) := by
    rw [abs_le] at h1' ⊢
    constructor <;> linarith [h1'.1, h1'.2, hs]
  have hNK : (((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).N n : ℝ) = K n := rfl
  have hkey : c0 ^ 2 * X ≤ δ ^ 2 * K n := by
    have e2 : c0 ^ 2 * X = c0 ^ 2 * ((K n : ℝ) ^ (-(1 - e))) * K n := by
      rw [hXe, mul_assoc, ← Real.rpow_add_one hK0.ne']; congr 2; ring
    rw [e2]; exact mul_le_mul_of_nonneg_right hsn hK0.le
  have hfin : c0 * Real.sqrt (W * X) ≤ δ * Real.sqrt (W * K n) := by
    rw [show δ * Real.sqrt (W * K n) = Real.sqrt ((δ ^ 2) * (W * K n)) by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hδ.le]]
    rw [show c0 * Real.sqrt (W * X) = Real.sqrt (c0 ^ 2 * (W * X)) by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hc0]]
    refine Real.sqrt_le_sqrt ?_
    calc c0 ^ 2 * (W * X) = W * (c0 ^ 2 * X) := by ring
      _ ≤ W * (δ ^ 2 * K n) := mul_le_mul_of_nonneg_left hkey hW0
      _ = _ := by ring
  rw [hNK]
  linarith

end NlBetaFamily

end MLEJets.NlBeta
