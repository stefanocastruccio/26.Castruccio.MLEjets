import MLEJets.Bridge.NlBetaNoisyCA_52u
import MLEJets.NlBetaCentreTilt

/-!
# `prop:nlbeta`(b), (V3) for the general family from `ass:infoeps` (the orders of the envelope integrals)

Paper: `supp/part2.tex` l.604–608, (V3): "`Δ²_{n,aa}∫m_a²dμ^ε_T ≤ C` by the upper bounds in (a);
`Δ⁴_{n,ββ}∫m_β⁴dμ^ε_T ≤ CΔ⁴_{n,ββ}∫m_β⁴min{1,n(1+|ω|)^{-2β₀}} ≤ CN_n^{-d}(log n)⁴ → 0`; the other envelopes are
bounded with `Δ_{n,aa} → 0`", with the truncation envelope `e_n = (1+|ω|)^{κₙ}` of the proof (l.600).

Here the envelopes are those of the representation `repG_52m`: `envFₐ = mₐ(1+|ω|)^{2bₙ}`, `bₙ = max(4/Lₙ,0)`,
`Lₙ = log N_n`, and the design weight is `kₙ = min(C₀, Kₙf₀/σ₀²)`.

* `lamE_bounds_52u`: `mₐ ≤ Λ_N = 1 + |log((1+|ω|)/N)|` and `(1+|ω|)^t ≤ N^t e^{tΛ_N}`;
* **`envF_moments_52u`**: for every `C₀ ≥ 0` there is `C` with, eventually and for every jet coordinate,
  `envFₐ^kkₙ ∈ L¹` (`k = 2, 4`), `∫envFₐ²kₙ ≤ CN^d`, `∫envFₐ⁴kₙ ≤ CLₙ²N^d` (`logEnv_sq_exp_moment`).

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBeta

open MeasureTheory Filter Topology Set Metric GaussianLean GaussianLean.Skeleton MLEJets.Bridge Module
open scoped ENNReal

variable {d : ℕ}

namespace NlBetaFamily

variable {q r : ℕ} (P : NlBetaFamily q r d)
  (L : ℕ → ℝ) (K : ℕ → ℕ) (σ0sq : ℝ) (hσ : 0 < σ0sq)

/-- `mₐ ≤ Λ_N` (power envelopes `w ≤ 1`, `Lₙ = log N`). -/
lemma menvC_le_lamE_52u (γ : Fin q → ℝ) (hγ0 : ∀ j, 0 ≤ γ j) {n : ℕ} {N : ℝ} (hN : 0 < N)
    (hL : L n = Real.log N) (a : Fin q) (ω : EuclideanSpace ℝ (Fin d)) :
    P.menvC (fun j => GaussianLean.R1.wP (γ j)) L n a ω ≤ lamE N⁻¹ ω := by
  have h1 := one_le_lamE N⁻¹ ω
  unfold menvC
  split_ifs
  · exact h1
  · have hω : (0 : ℝ) < 1 + ‖ω‖ := by positivity
    unfold lamE
    rw [Real.log_mul (inv_pos.2 hN).ne' hω.ne', Real.log_inv, hL]
    have : Real.log (1 + ‖ω‖) - Real.log N = -Real.log N + Real.log (1 + ‖ω‖) := by ring
    rw [this]
  · exact (wP_le_one (hγ0 a) ω).trans h1

/-- `(1+|ω|)^t ≤ N^te^{tΛ_N}` for `t ≥ 0`. -/
lemma pow_le_exp_lamE_52u {N t : ℝ} (hN : 0 < N) (ht : 0 ≤ t) (ω : EuclideanSpace ℝ (Fin d)) :
    (1 + ‖ω‖) ^ t ≤ N ^ t * Real.exp (t * lamE N⁻¹ ω) := by
  have hω : (0 : ℝ) < 1 + ‖ω‖ := by positivity
  rw [Real.rpow_def_of_pos hω, Real.rpow_def_of_pos hN, ← Real.exp_add, Real.exp_le_exp]
  have : Real.log (1 + ‖ω‖) ≤ Real.log N + lamE N⁻¹ ω := by
    unfold lamE
    rw [Real.log_mul (inv_pos.2 hN).ne' hω.ne', Real.log_inv]
    linarith [le_abs_self (-Real.log N + Real.log (1 + ‖ω‖))]
  nlinarith

/-- `x² ≤ 2e^{tx}/t²` for `x ≥ 0`, `t > 0`. -/
lemma sq_le_exp_div_52u {x t : ℝ} (hx : 0 ≤ x) (ht : 0 < t) : x ^ 2 ≤ 2 * Real.exp (t * x) / t ^ 2 := by
  have h := Real.quadratic_le_exp_of_nonneg (mul_nonneg ht.le hx)
  rw [le_div_iff₀ (by positivity)]
  nlinarith [mul_nonneg ht.le hx]

/-- `N_n^{2β₀} = K_n`. -/
lemma noiseFreq_pow_52u (hβ : 0 < P.β0) (n : ℕ) : noiseFreq P.β0 (K n) ^ (2 * P.β0) = (K n : ℝ) := by
  unfold noiseFreq
  rw [← Real.rpow_mul (Nat.cast_nonneg _)]
  have : 1 / (2 * P.β0) * (2 * P.β0) = 1 := by field_simp
  rw [this, Real.rpow_one]

include hσ in
/-- The design weight `kₙ = min(C₀, Kₙf₀/σ₀²)`: `0 ≤ kₙ ≤ C₀`, `kₙ ≤ (C₀(f)/σ₀²)N^{2β₀}(1+|ω|)^{-2β₀}`. -/
lemma kmin_bounds_52u (hβ : 0 < P.β0) {C₀ : ℝ} (hC₀ : 0 ≤ C₀) (n : ℕ) (ω : EuclideanSpace ℝ (Fin d)) :
    0 ≤ min C₀ ((K n : ℝ) * P.f0 ω / σ0sq) ∧ min C₀ ((K n : ℝ) * P.f0 ω / σ0sq) ≤ C₀ ∧
    min C₀ ((K n : ℝ) * P.f0 ω / σ0sq) ≤
      P.C0 / σ0sq * noiseFreq P.β0 (K n) ^ (2 * P.β0) * (1 + ‖ω‖) ^ (-(2 * P.β0)) := by
  have hf := Real.exp_pos (P.ℓ P.ϑ0 P.η0 ω)
  refine ⟨le_min hC₀ (div_nonneg (mul_nonneg (Nat.cast_nonneg _) hf.le) hσ.le), min_le_left _ _,
    (min_le_right _ _).trans ?_⟩
  rw [P.noiseFreq_pow_52u K hβ n]
  have := P.hi ω
  have e : P.C0 / σ0sq * (K n : ℝ) * (1 + ‖ω‖) ^ (-(2 * P.β0)) =
      (K n : ℝ) * (P.C0 * (1 + ‖ω‖) ^ (-(2 * P.β0))) / σ0sq := by ring
  rw [e]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left this (Nat.cast_nonneg _)) hσ.le

/-- A nonnegative measurable function dominated by `c·g` with `∫⁻g ≤ B` is integrable with `∫f ≤ cB`. -/
lemma integrable_of_lintegral_bound_52u {f g : EuclideanSpace ℝ (Fin d) → ℝ} {c B : ℝ} (hc : 0 ≤ c) (hB : 0 ≤ B)
    (hfm : Measurable f) (hf0 : ∀ ω, 0 ≤ f ω) (hfg : ∀ ω, f ω ≤ c * g ω)
    (hg : ∫⁻ ω, ENNReal.ofReal (g ω) ≤ ENNReal.ofReal B) :
    Integrable f ∧ ∫ ω, f ω ≤ c * B := by
  have hl : ∫⁻ ω, ENNReal.ofReal (f ω) ≤ ENNReal.ofReal (c * B) := by
    calc ∫⁻ ω, ENNReal.ofReal (f ω) ≤ ∫⁻ ω, ENNReal.ofReal c * ENNReal.ofReal (g ω) :=
          lintegral_mono fun ω => by rw [← ENNReal.ofReal_mul hc]; exact ENNReal.ofReal_le_ofReal (hfg ω)
      _ = ENNReal.ofReal c * ∫⁻ ω, ENNReal.ofReal (g ω) := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal c * ENNReal.ofReal B := by gcongr
      _ = ENNReal.ofReal (c * B) := (ENNReal.ofReal_mul hc).symm
  have hi : Integrable f := ⟨hfm.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ hf0)).2 (hl.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hi, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hf0) hfm.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg hc hB) hl

include hσ in
set_option maxHeartbeats 2000000 in
/-- **The (V3) moments of the envelopes `envFₐ` for every jet coordinate** (see the module doc). -/
theorem envF_moments_52u (hd : 1 ≤ d) (γ : Fin q → ℝ) (hγ0 : ∀ j, 0 ≤ γ j)
    (hLn : ∀ n, L n = Lsc P.β0 (K n)) (hK : Tendsto K atTop atTop) {C₀ : ℝ} (hC₀ : 0 ≤ C₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ a : Fin q,
      Integrable (fun ω => P.envF_52m (fun j => GaussianLean.R1.wP (γ j)) L (fun n => max (2 * 2 / L n) 0) n
        (Fin.castSucc a) ω ^ 2 * min C₀ ((K n : ℝ) * P.f0 ω / σ0sq)) ∧
      ∫ ω, P.envF_52m (fun j => GaussianLean.R1.wP (γ j)) L (fun n => max (2 * 2 / L n) 0) n
        (Fin.castSucc a) ω ^ 2 * min C₀ ((K n : ℝ) * P.f0 ω / σ0sq) ≤ C * noiseFreq P.β0 (K n) ^ (d : ℝ) ∧
      Integrable (fun ω => P.envF_52m (fun j => GaussianLean.R1.wP (γ j)) L (fun n => max (2 * 2 / L n) 0) n
        (Fin.castSucc a) ω ^ 4 * min C₀ ((K n : ℝ) * P.f0 ω / σ0sq)) ∧
      ∫ ω, P.envF_52m (fun j => GaussianLean.R1.wP (γ j)) L (fun n => max (2 * 2 / L n) 0) n
        (Fin.castSucc a) ω ^ 4 * min C₀ ((K n : ℝ) * P.f0 ω / σ0sq) ≤
          C * L n ^ 2 * noiseFreq P.β0 (K n) ^ (d : ℝ) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hβ : 0 < P.β0 := by linarith [P.dim_lt]
  have hfr : (finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) = d := by rw [finrank_euclideanSpace_fin]
  have hd' : 1 ≤ finrank ℝ (EuclideanSpace ℝ (Fin d)) := by rw [finrank_euclideanSpace_fin]; exact hd
  have hβ' : (finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) < 2 * P.β0 := by rw [hfr]; exact P.dim_lt
  have hCA : 0 ≤ P.C0 / σ0sq := div_nonneg P.C0_pos.le hσ.le
  obtain ⟨C2, hC2⟩ := logEnv_sq_exp_moment (volume : Measure (EuclideanSpace ℝ (Fin d))) hd' hβ' hC₀ hCA
    (Λ := 16)
  obtain ⟨C4, hC4⟩ := logEnv_sq_exp_moment (volume : Measure (EuclideanSpace ℝ (Fin d))) hd' hβ' hC₀ hCA
    (Λ := 64)
  have hN := P.noiseFreq_tendsto_52u K hd hK
  have hLt : Tendsto L atTop atTop := by
    have : Tendsto (fun n => Real.log (noiseFreq P.β0 (K n))) atTop atTop := Real.tendsto_log_atTop.comp hN
    exact this.congr fun n => by rw [hLn n]; rfl
  have hgap : 0 < P.β0 - d / 2 := by linarith [P.dim_lt]
  have hLb : ∀ᶠ n in atTop, 64 / (P.β0 - d / 2) ≤ L n := hLt.eventually_ge_atTop _
  set C2' := max C2 0
  set C4' := max C4 0
  refine ⟨Real.exp 16 * C2' + Real.exp 32 * (2 / 64) * C4', by positivity, ?_⟩
  filter_upwards [hN.eventually_ge_atTop 1, hLt.eventually_gt_atTop 0, hLb] with n hN1 hL0 hLb' a
  set N := noiseFreq P.β0 (K n)
  have hN0 : 0 < N := by linarith
  have hLN : L n = Real.log N := by rw [hLn n]; rfl
  set b := max (2 * 2 / L n) 0
  have hb : b = 4 / L n := by simp only [b]; rw [max_eq_left (by positivity)]; ring
  have hb0 : 0 < b := by rw [hb]; positivity
  have hbL : b * Real.log N = 4 := by rw [hb, ← hLN]; field_simp
  have h16b : 16 * b ≤ P.β0 - d / 2 := by
    rw [hb]; rw [div_le_iff₀ hgap] at hLb'
    rw [show 16 * (4 / L n) = 64 / L n by ring, div_le_iff₀ hL0]; linarith
  set k : EuclideanSpace ℝ (Fin d) → ℝ := fun ω => min C₀ ((K n : ℝ) * P.f0 ω / σ0sq)
  have hkb := fun ω => P.kmin_bounds_52u K σ0sq hσ hβ hC₀ n ω
  have hkm : Measurable k := measurable_const.min ((measurable_const.mul P.f0_meas).div_const _)
  set e : EuclideanSpace ℝ (Fin d) → ℝ := fun ω =>
    P.envF_52m (fun j => GaussianLean.R1.wP (γ j)) L (fun n => max (2 * 2 / L n) 0) n (Fin.castSucc a) ω
  have he : ∀ ω, e ω = P.menvC (fun j => GaussianLean.R1.wP (γ j)) L n a ω * (1 + ‖ω‖) ^ (2 * b) :=
    fun ω => P.envF_castSucc_52u L _ _ n a ω
  have hem : Measurable e := by
    have : e = fun ω => P.menvC (fun j => GaussianLean.R1.wP (γ j)) L n a ω * (1 + ‖ω‖) ^ (2 * b) := funext he
    rw [this]
    exact (P.continuous_menvC_52u L γ n a).measurable.mul
      ((measurable_const.add measurable_norm).pow_const _)
  have hm0 : ∀ ω, 0 ≤ P.menvC (fun j => GaussianLean.R1.wP (γ j)) L n a ω :=
    fun ω => P.menvC_nonneg _ (fun j ω => wP_nonneg _ ω) L n a ω
  have hmΛ : ∀ ω, P.menvC (fun j => GaussianLean.R1.wP (γ j)) L n a ω ≤ lamE N⁻¹ ω :=
    fun ω => P.menvC_le_lamE_52u L γ hγ0 hN0 hLN a ω
  have hpow : ∀ (t : ℝ) (ω : EuclideanSpace ℝ (Fin d)), 0 ≤ t →
      ((1 + ‖ω‖) ^ (2 * b)) ^ t ≤ Real.exp (2 * b * t * Real.log N) * Real.exp (2 * b * t * lamE N⁻¹ ω) := by
    intro t ω ht
    rw [← Real.rpow_mul (by positivity)]
    refine (pow_le_exp_lamE_52u hN0 (by positivity) ω).trans (le_of_eq ?_)
    rw [Real.rpow_def_of_pos hN0]; ring_nf
  have hΛ1 : ∀ ω : EuclideanSpace ℝ (Fin d), 1 ≤ lamE N⁻¹ ω := fun ω => one_le_lamE _ _
  -- the second moment
  have h2 : ∀ ω, e ω ^ 2 * k ω ≤ Real.exp 16 * (lamE N⁻¹ ω ^ 2 * Real.exp (4 * b * lamE N⁻¹ ω) * k ω) := by
    intro ω
    rw [he]
    have hp := hpow 2 ω (by norm_num)
    rw [Real.rpow_two] at hp
    have e16 : Real.exp (2 * b * 2 * Real.log N) = Real.exp 16 := by congr 1; linarith [hbL]
    have e4 : 2 * b * 2 * lamE N⁻¹ ω = 4 * b * lamE N⁻¹ ω := by ring
    rw [e16, e4] at hp
    have hm2 : P.menvC (fun j => GaussianLean.R1.wP (γ j)) L n a ω ^ 2 ≤ lamE N⁻¹ ω ^ 2 :=
      pow_le_pow_left₀ (hm0 ω) (hmΛ ω) 2
    have hk0 := (hkb ω).1
    calc (P.menvC (fun j => GaussianLean.R1.wP (γ j)) L n a ω * (1 + ‖ω‖) ^ (2 * b)) ^ 2 * k ω
        = P.menvC (fun j => GaussianLean.R1.wP (γ j)) L n a ω ^ 2 * ((1 + ‖ω‖) ^ (2 * b)) ^ 2 * k ω := by ring
      _ ≤ lamE N⁻¹ ω ^ 2 * (Real.exp 16 * Real.exp (4 * b * lamE N⁻¹ ω)) * k ω := by gcongr
      _ = _ := by ring
  have hl2 := hC2 k N (P.C0 / σ0sq * N ^ (2 * P.β0)) (4 * b) hkm (fun ω => (hkb ω).1) hN1 le_rfl (by positivity)
    (by linarith) (by nlinarith) (fun ω => (hkb ω).2.1) (fun ω => (hkb ω).2.2)
  rw [hfr] at hl2
  have hN2 : 0 ≤ C2' * N ^ (d : ℝ) := by positivity
  have hl2' : ∫⁻ ω, ENNReal.ofReal (lamE N⁻¹ ω ^ 2 * Real.exp (4 * b * lamE N⁻¹ ω) * k ω) ≤
      ENNReal.ofReal (C2' * N ^ (d : ℝ)) :=
    hl2.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
  obtain ⟨hi2, hI2⟩ := integrable_of_lintegral_bound_52u (Real.exp_pos 16).le hN2 ((hem.pow_const 2).mul hkm)
    (fun ω => mul_nonneg (sq_nonneg _) (hkb ω).1) h2 hl2'
  -- the fourth moment
  have h4 : ∀ ω, e ω ^ 4 * k ω ≤ (Real.exp 32 * (2 / 64) * L n ^ 2) *
      (lamE N⁻¹ ω ^ 2 * Real.exp (16 * b * lamE N⁻¹ ω) * k ω) := by
    intro ω
    rw [he]
    have hp := hpow 4 ω (by norm_num)
    have e32 : Real.exp (2 * b * 4 * Real.log N) = Real.exp 32 := by congr 1; linarith [hbL]
    have e8 : 2 * b * 4 * lamE N⁻¹ ω = 8 * b * lamE N⁻¹ ω := by ring
    rw [e32, e8] at hp
    have hp4 : ((1 + ‖ω‖) ^ (2 * b)) ^ (4 : ℕ) ≤ Real.exp 32 * Real.exp (8 * b * lamE N⁻¹ ω) := by
      rw [← Real.rpow_natCast]; exact_mod_cast hp
    have hm4 : P.menvC (fun j => GaussianLean.R1.wP (γ j)) L n a ω ^ 4 ≤ lamE N⁻¹ ω ^ 4 :=
      pow_le_pow_left₀ (hm0 ω) (hmΛ ω) 4
    have hsq := sq_le_exp_div_52u (x := lamE N⁻¹ ω) (t := 8 * b) (by linarith [hΛ1 ω]) (by positivity)
    have hk0 := (hkb ω).1
    have hΛ4 : lamE N⁻¹ ω ^ 4 * Real.exp (8 * b * lamE N⁻¹ ω) ≤
        (2 / 64 * L n ^ 2) * (lamE N⁻¹ ω ^ 2 * Real.exp (16 * b * lamE N⁻¹ ω)) := by
      have e1 : 2 * Real.exp (8 * b * lamE N⁻¹ ω) / (8 * b) ^ 2 = 2 / 64 * L n ^ 2 * Real.exp (8 * b * lamE N⁻¹ ω) /
          16 := by
        rw [hb]; field_simp; ring
      have e2 : Real.exp (16 * b * lamE N⁻¹ ω) = Real.exp (8 * b * lamE N⁻¹ ω) * Real.exp (8 * b * lamE N⁻¹ ω) := by
        rw [← Real.exp_add]; ring_nf
      have hE := Real.exp_pos (8 * b * lamE N⁻¹ ω)
      have hsq' : lamE N⁻¹ ω ^ 2 ≤ 2 / 64 * L n ^ 2 * Real.exp (8 * b * lamE N⁻¹ ω) := by
        rw [e1] at hsq
        have : 2 / 64 * L n ^ 2 * Real.exp (8 * b * lamE N⁻¹ ω) / 16 ≤
            2 / 64 * L n ^ 2 * Real.exp (8 * b * lamE N⁻¹ ω) := by
          have : 0 ≤ 2 / 64 * L n ^ 2 * Real.exp (8 * b * lamE N⁻¹ ω) := by positivity
          linarith
        linarith
      rw [e2]
      have hl2 : 0 ≤ lamE N⁻¹ ω ^ 2 := sq_nonneg _
      calc lamE N⁻¹ ω ^ 4 * Real.exp (8 * b * lamE N⁻¹ ω)
          = lamE N⁻¹ ω ^ 2 * (lamE N⁻¹ ω ^ 2 * Real.exp (8 * b * lamE N⁻¹ ω)) := by ring
        _ ≤ lamE N⁻¹ ω ^ 2 * (2 / 64 * L n ^ 2 * Real.exp (8 * b * lamE N⁻¹ ω) *
            Real.exp (8 * b * lamE N⁻¹ ω)) := by
            gcongr
        _ = _ := by ring
    calc (P.menvC (fun j => GaussianLean.R1.wP (γ j)) L n a ω * (1 + ‖ω‖) ^ (2 * b)) ^ 4 * k ω
        = P.menvC (fun j => GaussianLean.R1.wP (γ j)) L n a ω ^ 4 * ((1 + ‖ω‖) ^ (2 * b)) ^ (4 : ℕ) * k ω := by
          ring
      _ ≤ lamE N⁻¹ ω ^ 4 * (Real.exp 32 * Real.exp (8 * b * lamE N⁻¹ ω)) * k ω := by gcongr
      _ = Real.exp 32 * (lamE N⁻¹ ω ^ 4 * Real.exp (8 * b * lamE N⁻¹ ω)) * k ω := by ring
      _ ≤ Real.exp 32 * ((2 / 64 * L n ^ 2) * (lamE N⁻¹ ω ^ 2 * Real.exp (16 * b * lamE N⁻¹ ω))) * k ω := by
          gcongr
      _ = _ := by ring
  have hl4 := hC4 k N (P.C0 / σ0sq * N ^ (2 * P.β0)) (16 * b) hkm (fun ω => (hkb ω).1) hN1 le_rfl (by positivity)
    (by rw [hfr]; exact h16b) (by nlinarith) (fun ω => (hkb ω).2.1) (fun ω => (hkb ω).2.2)
  rw [hfr] at hl4
  have hN4 : 0 ≤ C4' * N ^ (d : ℝ) := by positivity
  have hl4' : ∫⁻ ω, ENNReal.ofReal (lamE N⁻¹ ω ^ 2 * Real.exp (16 * b * lamE N⁻¹ ω) * k ω) ≤
      ENNReal.ofReal (C4' * N ^ (d : ℝ)) :=
    hl4.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
  obtain ⟨hi4, hI4⟩ := integrable_of_lintegral_bound_52u (by positivity) hN4 ((hem.pow_const 4).mul hkm)
    (fun ω => mul_nonneg (by positivity) (hkb ω).1) h4 hl4'
  have hNd : 0 ≤ N ^ (d : ℝ) := by positivity
  refine ⟨hi2, hI2.trans ?_, hi4, hI4.trans ?_⟩
  · have : Real.exp 16 * (C2' * N ^ (d : ℝ)) ≤ (Real.exp 16 * C2' + Real.exp 32 * (2 / 64) * C4') * N ^ (d : ℝ) := by
      have : 0 ≤ Real.exp 32 * (2 / 64) * C4' * N ^ (d : ℝ) := by positivity
      nlinarith
    exact this
  · have hL2 : 0 ≤ L n ^ 2 := sq_nonneg _
    have : Real.exp 32 * (2 / 64) * L n ^ 2 * (C4' * N ^ (d : ℝ)) ≤
        (Real.exp 16 * C2' + Real.exp 32 * (2 / 64) * C4') * L n ^ 2 * N ^ (d : ℝ) := by
      have : 0 ≤ Real.exp 16 * C2' * L n ^ 2 * N ^ (d : ℝ) := by positivity
      nlinarith
    exact this

/-- **Lower bound of `J_{n,a} = ∫_{|ω|≤N}mₐ²`**: `J ≥ 2^{-2γ'}V N^{d−2γ'}`, `V = |B(0,1)|`, `γ' = 0` for `τ, β`,
`γ_a` otherwise. -/
lemma J_lower_52u (hd : 1 ≤ d) (γ : Fin q → ℝ) (n : ℕ) (a : Fin q) {N : ℝ} (hN1 : 1 ≤ N)
    (hγ' : 0 ≤ (if a = P.iτ ∨ a = P.iβ then 0 else γ a)) :
    (2 : ℝ) ^ (-(2 * (if a = P.iτ ∨ a = P.iβ then 0 else γ a))) *
        (volume : Measure (EuclideanSpace ℝ (Fin d))).real (ball 0 1) *
        N ^ ((d : ℝ) - 2 * (if a = P.iτ ∨ a = P.iβ then 0 else γ a)) ≤
      ∫ ω in closedBall (0 : EuclideanSpace ℝ (Fin d)) N,
        P.menvC (fun j => GaussianLean.R1.wP (γ j)) L n a ω ^ 2 := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  set g := (if a = P.iτ ∨ a = P.iβ then 0 else γ a)
  have hN0 : 0 < N := by linarith
  refine le_trans ?_ (P.integral_menvC_sq_ge_52u L γ n a N)
  have hc : Continuous fun ω : EuclideanSpace ℝ (Fin d) => (1 + ‖ω‖) ^ (-(2 * g)) :=
    (continuous_const.add continuous_norm).rpow_const fun ω => Or.inl (by positivity : (0:ℝ) < 1 + ‖ω‖).ne'
  have hint : IntegrableOn (fun ω : EuclideanSpace ℝ (Fin d) => (1 + ‖ω‖) ^ (-(2 * g))) (ball 0 N) :=
    (hc.continuousOn.integrableOn_compact (isCompact_closedBall 0 N)).mono_set ball_subset_closedBall
  have hge := setIntegral_ge_of_const_le (c := (1 + N) ^ (-(2 * g))) (μ := volume) measurableSet_ball
    measure_ball_lt_top.ne (fun ω hω => by
      have h1 : 1 + ‖ω‖ ≤ 1 + N := by
        have := mem_ball_zero_iff.1 hω; linarith
      exact Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by linarith)) hint
  refine le_trans ?_ hge
  have hb : (volume : Measure (EuclideanSpace ℝ (Fin d))).real (ball 0 N) =
      N ^ (d : ℝ) * (volume : Measure (EuclideanSpace ℝ (Fin d))).real (ball 0 1) := by
    simp only [measureReal_def]
    rw [Measure.addHaar_ball_of_pos _ _ hN0, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
      finrank_euclideanSpace_fin, Real.rpow_natCast]
  rw [hb, smul_eq_mul]
  have hV : 0 ≤ (volume : Measure (EuclideanSpace ℝ (Fin d))).real (ball 0 1) := measureReal_nonneg
  have h2N : (2 * N) ^ (-(2 * g)) ≤ (1 + N) ^ (-(2 * g)) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
  have e : (2 : ℝ) ^ (-(2 * g)) * N ^ ((d : ℝ) - 2 * g) = (2 * N) ^ (-(2 * g)) * N ^ (d : ℝ) := by
    rw [Real.mul_rpow (by norm_num) hN0.le, sub_eq_add_neg, Real.rpow_add hN0]; ring
  calc (2 : ℝ) ^ (-(2 * g)) * (volume : Measure (EuclideanSpace ℝ (Fin d))).real (ball 0 1) *
        N ^ ((d : ℝ) - 2 * g)
      = (2 * N) ^ (-(2 * g)) * N ^ (d : ℝ) * (volume : Measure (EuclideanSpace ℝ (Fin d))).real (ball 0 1) := by
        rw [← e]; ring
    _ ≤ (1 + N) ^ (-(2 * g)) * N ^ (d : ℝ) * (volume : Measure (EuclideanSpace ℝ (Fin d))).real (ball 0 1) := by
        gcongr
    _ = _ := by ring

include hσ in
set_option maxHeartbeats 2000000 in
/-- **The (V3) moments of the power envelopes** (`a ≠ τ, β`): `∫envFₐ^kkₙ ≤ C∫_{|ω|≤N}mₐ²`, `k = 2,3,4`
(split at `|ω| = N`: on the ball `(1+|ω|)^{2kbₙ} ≤ 2⁸e^{32}`, outside the tail `(C₀(f)/σ₀²)N^{2β₀}(1+|ω|)^{-s}`,
`s = 2γₐ + 2β₀ − 2kbₙ > d`, gives `CN^{d−2γₐ} ≤ C'J_{n,a}`). -/
theorem envF_pow_moments_52u (hd : 1 ≤ d) (γ : Fin q → ℝ) (hγ : ∀ j, 0 ≤ γ j ∧ 2 * γ j ≤ d)
    (hLn : ∀ n, L n = Lsc P.β0 (K n)) (hK : Tendsto K atTop atTop) {C₀ : ℝ} (hC₀ : 0 ≤ C₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ a : Fin q, a ≠ P.iτ → a ≠ P.iβ → ∀ k : ℕ, 2 ≤ k → k ≤ 4 →
      Integrable (fun ω => P.envF_52m (fun j => GaussianLean.R1.wP (γ j)) L (fun n => max (2 * 2 / L n) 0) n
        (Fin.castSucc a) ω ^ k * min C₀ ((K n : ℝ) * P.f0 ω / σ0sq)) →
      ∫ ω, P.envF_52m (fun j => GaussianLean.R1.wP (γ j)) L (fun n => max (2 * 2 / L n) 0) n
        (Fin.castSucc a) ω ^ k * min C₀ ((K n : ℝ) * P.f0 ω / σ0sq) ≤
        C * ∫ ω in closedBall (0 : EuclideanSpace ℝ (Fin d)) (noiseFreq P.β0 (K n)),
          P.menvC (fun j => GaussianLean.R1.wP (γ j)) L n a ω ^ 2 := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hβ : 0 < P.β0 := by linarith [P.dim_lt]
  have hgap : 0 < 2 * P.β0 - d := by linarith [P.dim_lt]
  set V := (volume : Measure (EuclideanSpace ℝ (Fin d))).real (ball 0 1)
  have hV : 0 < V := by
    simp only [V, measureReal_def]
    exact ENNReal.toReal_pos (measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne
  set C1 : ℝ := (2 : ℝ) ^ 8 * Real.exp 32 * C₀
  set C2 : ℝ := P.C0 / σ0sq * Real.exp 32 * (d * (2 / (2 * P.β0 - d))) * (2 : ℝ) ^ (d : ℝ)
  have hC1 : 0 ≤ C1 := by positivity
  have hC2 : 0 ≤ C2 := by have := P.C0_pos; positivity
  refine ⟨C1 + C2, by positivity, ?_⟩
  have hN := P.noiseFreq_tendsto_52u K hd hK
  have hLt : Tendsto L atTop atTop := by
    have : Tendsto (fun n => Real.log (noiseFreq P.β0 (K n))) atTop atTop := Real.tendsto_log_atTop.comp hN
    exact this.congr fun n => by rw [hLn n]; rfl
  filter_upwards [hN.eventually_ge_atTop 1, hLt.eventually_ge_atTop (max 4 (128 / (2 * P.β0 - d)))]
    with n hN1 hLb a haτ haβ k hk2 hk4 hi
  set N := noiseFreq P.β0 (K n)
  have hN0 : 0 < N := by linarith
  have hL4 : 4 ≤ L n := (le_max_left _ _).trans hLb
  have hL0 : 0 < L n := by linarith
  have hLN : L n = Real.log N := by rw [hLn n]; rfl
  set b := max (2 * 2 / L n) 0
  have hb : b = 4 / L n := by simp only [b]; rw [max_eq_left (by positivity)]; ring
  have hb0 : 0 < b := by rw [hb]; positivity
  have hb1 : b ≤ 1 := by rw [hb, div_le_one hL0]; exact hL4
  have hbL : b * Real.log N = 4 := by rw [hb, ← hLN]; field_simp
  have h8b : 8 * b ≤ (2 * P.β0 - d) / 4 := by
    have h1 : 128 / (2 * P.β0 - d) ≤ L n := (le_max_right _ _).trans hLb
    rw [div_le_iff₀ hgap] at h1
    rw [hb, show 8 * (4 / L n) = 32 / L n by ring, div_le_iff₀ hL0]; nlinarith
  have hk : (2 : ℝ) ≤ k ∧ (k : ℝ) ≤ 4 := ⟨by exact_mod_cast hk2, by exact_mod_cast hk4⟩
  set kk : EuclideanSpace ℝ (Fin d) → ℝ := fun ω => min C₀ ((K n : ℝ) * P.f0 ω / σ0sq)
  have hkb := fun ω => P.kmin_bounds_52u K σ0sq hσ hβ hC₀ n ω
  have hkm : Measurable kk := measurable_const.min ((measurable_const.mul P.f0_meas).div_const _)
  set m : EuclideanSpace ℝ (Fin d) → ℝ := fun ω => P.menvC (fun j => GaussianLean.R1.wP (γ j)) L n a ω
  have hmw : ∀ ω, m ω = GaussianLean.R1.wP (γ a) ω := fun ω => by
    simp only [m, menvC, haτ, haβ, ite_false]
  have hm0 : ∀ ω, 0 ≤ m ω := fun ω => by rw [hmw]; exact wP_nonneg _ ω
  have hm1 : ∀ ω, m ω ≤ 1 := fun ω => by rw [hmw]; exact wP_le_one (hγ a).1 ω
  have hm2 : ∀ ω, m ω ^ 2 = (1 + ‖ω‖) ^ (-(2 * γ a)) := fun ω => by
    rw [hmw]; unfold GaussianLean.R1.wP
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; push_cast; ring_nf
  set F : EuclideanSpace ℝ (Fin d) → ℝ := fun ω => P.envF_52m (fun j => GaussianLean.R1.wP (γ j)) L
    (fun n => max (2 * 2 / L n) 0) n (Fin.castSucc a) ω ^ k * kk ω
  have hF : ∀ ω, F ω = m ω ^ k * (1 + ‖ω‖) ^ (2 * b * k) * kk ω := fun ω => by
    simp only [F, m]
    rw [P.envF_castSucc_52u L _ _ n a ω, mul_pow, ← Real.rpow_natCast ((1 + ‖ω‖) ^ (2 * b)),
      ← Real.rpow_mul (by positivity)]
  have hF0 : ∀ ω, 0 ≤ F ω := fun ω => by
    rw [hF]; exact mul_nonneg (mul_nonneg (pow_nonneg (hm0 ω) _) (by positivity)) (hkb ω).1
  have hmk : ∀ ω, m ω ^ k ≤ m ω ^ 2 := fun ω => pow_le_pow_of_le_one (hm0 ω) (hm1 ω) hk2
  have hFm : Measurable F := by
    have : F = fun ω => m ω ^ k * (1 + ‖ω‖) ^ (2 * b * k) * kk ω := funext hF
    rw [this]
    exact (((P.continuous_menvC_52u L γ n a).measurable.pow_const k).mul
      ((measurable_const.add measurable_norm).pow_const _)).mul hkm
  -- the ball
  have hball : ∫ ω in closedBall (0 : EuclideanSpace ℝ (Fin d)) N, F ω ≤
      C1 * ∫ ω in closedBall (0 : EuclideanSpace ℝ (Fin d)) N, m ω ^ 2 := by
    rw [← integral_const_mul]
    have hcont : Continuous fun ω => C1 * m ω ^ 2 :=
      continuous_const.mul ((P.continuous_menvC_52u L γ n a).pow 2)
    refine setIntegral_mono_on hi.integrableOn (hcont.continuousOn.integrableOn_compact
      (isCompact_closedBall 0 N)) measurableSet_closedBall fun ω hω => ?_
    rw [hF]
    have hωN : ‖ω‖ ≤ N := mem_closedBall_zero_iff.1 hω
    have h1 : (1 + ‖ω‖) ^ (2 * b * k) ≤ (2 : ℝ) ^ 8 * Real.exp 32 := by
      calc (1 + ‖ω‖) ^ (2 * b * k) ≤ (2 * N) ^ (2 * b * k) :=
            Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
        _ ≤ (2 * N) ^ (8 * b) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by nlinarith)
        _ = (2 : ℝ) ^ (8 * b) * Real.exp 32 := by
            rw [Real.mul_rpow (by norm_num) hN0.le, Real.rpow_def_of_pos hN0]
            congr 2; linarith [hbL]
        _ ≤ (2 : ℝ) ^ 8 * Real.exp 32 := by
            gcongr
            calc (2 : ℝ) ^ (8 * b) ≤ (2 : ℝ) ^ (8 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
              _ = (2 : ℝ) ^ 8 := by norm_num
    have hkC := (hkb ω).2.1
    calc m ω ^ k * (1 + ‖ω‖) ^ (2 * b * k) * kk ω ≤ m ω ^ 2 * ((2 : ℝ) ^ 8 * Real.exp 32) * C₀ :=
          mul_le_mul (mul_le_mul (hmk ω) h1 (by positivity) (sq_nonneg _)) hkC (hkb ω).1
            (mul_nonneg (sq_nonneg _) (by positivity))
      _ = C1 * m ω ^ 2 := by simp only [C1]; ring
  -- the tail
  set sx : ℝ := 2 * γ a + 2 * P.β0 - 2 * b * k
  have hbk : 2 * b * k ≤ 8 * b := by nlinarith [hk.2]
  have hs : (d : ℝ) < sx := by
    simp only [sx]; linarith [(hγ a).1]
  set A := P.C0 / σ0sq * N ^ (2 * P.β0)
  have hA : 0 ≤ A := by have := P.C0_pos; positivity
  have htail := setIntegral_tail_le hd hs hN0 hA hFm hF0 (fun ω hω => by
    have hω0 : 0 < ‖ω‖ := lt_of_lt_of_le hN0 hω.le
    rw [hF]
    have hk' := (hkb ω).2.2
    calc m ω ^ k * (1 + ‖ω‖) ^ (2 * b * k) * kk ω
        ≤ (1 + ‖ω‖) ^ (-(2 * γ a)) * (1 + ‖ω‖) ^ (2 * b * k) * (A * (1 + ‖ω‖) ^ (-(2 * P.β0))) := by
          rw [← hm2]
          exact mul_le_mul (mul_le_mul_of_nonneg_right (hmk ω) (by positivity)) hk' (hkb ω).1
            (mul_nonneg (sq_nonneg _) (by positivity))
      _ = A * (1 + ‖ω‖) ^ (-sx) := by
          rw [show -sx = -(2 * γ a) + 2 * b * k + -(2 * P.β0) by simp only [sx]; ring,
            Real.rpow_add (by positivity), Real.rpow_add (by positivity)]; ring
      _ ≤ A * ‖ω‖ ^ (-sx) := by
          have hsx : -sx ≤ 0 := by linarith
          exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hω0 (by linarith [norm_nonneg ω]) hsx) hA)
  -- `A N^{d−s} = (C₀(f)/σ₀²)N^{d−2γ}N^{2bk} ≤ (C₀(f)/σ₀²)e^{32}N^{d−2γ}`
  have hJ := P.J_lower_52u L hd γ n a hN1 (by simp only [haτ, haβ, or_self, ite_false]; exact (hγ a).1)
  simp only [haτ, haβ, or_self, ite_false] at hJ
  have hpowN : N ^ (2 * b * k) ≤ Real.exp 32 := by
    rw [Real.rpow_def_of_pos hN0, Real.exp_le_exp]
    have hl : 0 ≤ Real.log N := Real.log_nonneg hN1
    nlinarith
  have e1 : N ^ (2 * P.β0) * N ^ ((d : ℝ) - sx) = N ^ ((d : ℝ) - 2 * γ a) * N ^ (2 * b * k) := by
    rw [← Real.rpow_add hN0, ← Real.rpow_add hN0]; congr 1; simp only [sx]; ring
  have hAN : A * N ^ ((d : ℝ) - sx) = P.C0 / σ0sq * N ^ ((d : ℝ) - 2 * γ a) * N ^ (2 * b * k) := by
    simp only [A]; rw [mul_assoc, e1]; ring
  have hsd : 1 / (sx - d) ≤ 2 / (2 * P.β0 - d) := by
    rw [div_le_div_iff₀ (by linarith) hgap]
    simp only [sx]; linarith [(hγ a).1]
  have h2γ : (2 : ℝ) ^ (2 * γ a) ≤ (2 : ℝ) ^ (d : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (hγ a).2
  have hNJ : N ^ ((d : ℝ) - 2 * γ a) ≤ (2 : ℝ) ^ (d : ℝ) / V *
      ∫ ω in closedBall (0 : EuclideanSpace ℝ (Fin d)) N, m ω ^ 2 := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hV]
    have e2 : (2 : ℝ) ^ (-(2 * γ a)) * (2 : ℝ) ^ (2 * γ a) = 1 := by
      rw [← Real.rpow_add (by norm_num)]; simp
    have hJ' : N ^ ((d : ℝ) - 2 * γ a) * V ≤ (2 : ℝ) ^ (2 * γ a) *
        ∫ ω in closedBall (0 : EuclideanSpace ℝ (Fin d)) N, m ω ^ 2 := by
      have := mul_le_mul_of_nonneg_left hJ (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (2 * γ a))
      calc N ^ ((d : ℝ) - 2 * γ a) * V = (2 : ℝ) ^ (2 * γ a) * ((2 : ℝ) ^ (-(2 * γ a)) * V *
            N ^ ((d : ℝ) - 2 * γ a)) := by rw [← mul_assoc, ← mul_assoc, mul_comm ((2:ℝ) ^ (2 * γ a)), e2]; ring
        _ ≤ _ := this
    have hJ0 : 0 ≤ ∫ ω in closedBall (0 : EuclideanSpace ℝ (Fin d)) N, m ω ^ 2 :=
      setIntegral_nonneg measurableSet_closedBall fun ω _ => sq_nonneg _
    nlinarith
  have hJ0 : 0 ≤ ∫ ω in closedBall (0 : EuclideanSpace ℝ (Fin d)) N, m ω ^ 2 :=
    setIntegral_nonneg measurableSet_closedBall fun ω _ => sq_nonneg _
  have htail' : ∫ ω in (closedBall (0 : EuclideanSpace ℝ (Fin d)) N)ᶜ, F ω ≤
      C2 * ∫ ω in closedBall (0 : EuclideanSpace ℝ (Fin d)) N, m ω ^ 2 := by
    refine htail.trans ?_
    have hNs : 0 ≤ N ^ ((d : ℝ) - sx) := by positivity
    have e : A * (d * V * (N ^ ((d : ℝ) - sx) / (sx - d))) =
        (A * N ^ ((d : ℝ) - sx)) * (d * V) * (1 / (sx - d)) := by ring
    rw [e, hAN]
    have hC0 : 0 ≤ P.C0 / σ0sq := by have := P.C0_pos; positivity
    calc P.C0 / σ0sq * N ^ ((d : ℝ) - 2 * γ a) * N ^ (2 * b * k) * (d * V) * (1 / (sx - d))
        ≤ P.C0 / σ0sq * ((2 : ℝ) ^ (d : ℝ) / V * ∫ ω in closedBall (0 : EuclideanSpace ℝ (Fin d)) N, m ω ^ 2) *
            Real.exp 32 * (d * V) * (2 / (2 * P.β0 - d)) := by
          gcongr
      _ = C2 * ∫ ω in closedBall (0 : EuclideanSpace ℝ (Fin d)) N, m ω ^ 2 := by
          simp only [C2]; field_simp
  have hsplit := integral_add_compl (measurableSet_closedBall (x := (0 : EuclideanSpace ℝ (Fin d))) (ε := N)) hi
  show ∫ ω, F ω ≤ (C1 + C2) * ∫ ω in closedBall (0 : EuclideanSpace ℝ (Fin d)) N, m ω ^ 2
  rw [← hsplit]
  linarith

variable (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))

include hσ in
set_option maxHeartbeats 4000000 in
/-- **(V3) from `ass:infoeps`** (`prop:nlbeta`(b), (V3), "by the upper bounds in (a)" and the orders of (a)): the
input `hω` of the `_ev_52u` theorems for the natural norming, from the jet clause of `ass:infoeps`. -/
theorem hω_of_infoEps_52u (hd : 1 ≤ d) (γ : Fin q → ℝ) (hγ : ∀ j, 0 ≤ γ j ∧ 2 * γ j ≤ d)
    (hLn : ∀ n, L n = Lsc P.β0 (K n)) (hK : Tendsto K atTop atTop)
    (hI : P.NlBetaInfoEps_52u L K xd σ0sq (fun j => GaussianLean.R1.wP (γ j))) :
    ∀ C₀ : ℝ, 0 ≤ C₀ →
      (∀ᶠ n in atTop, ∀ a, Integrable (fun ω => P.envF_52m (fun j => GaussianLean.R1.wP (γ j)) L
        (fun n => max (2 * 2 / L n) 0) n a ω ^ 2 * min C₀ ((K n : ℝ) * P.f0 ω / σ0sq)) ∧
        Integrable (fun ω => P.envF_52m (fun j => GaussianLean.R1.wP (γ j)) L
        (fun n => max (2 * 2 / L n) 0) n a ω ^ 4 * min C₀ ((K n : ℝ) * P.f0 ω / σ0sq))) ∧
      (∃ C' : ℝ, ∀ᶠ n in atTop, ∀ a, P.natΔ L K xd σ0sq n a ^ 2 * ∫ ω, P.envF_52m
        (fun j => GaussianLean.R1.wP (γ j)) L (fun n => max (2 * 2 / L n) 0) n a ω ^ 2 *
          min C₀ ((K n : ℝ) * P.f0 ω / σ0sq) ≤ C') ∧
      (∀ a, Tendsto (fun n => P.natΔ L K xd σ0sq n a ^ 4 * ∫ ω, P.envF_52m (fun j => GaussianLean.R1.wP (γ j)) L
        (fun n => max (2 * 2 / L n) 0) n a ω ^ 4 * min C₀ ((K n : ℝ) * P.f0 ω / σ0sq)) atTop (𝓝 0)) := by
  intro C₀ hC₀
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  set V := (volume : Measure (EuclideanSpace ℝ (Fin d))).real (ball 0 1)
  have hV : 0 < V := by
    simp only [V, measureReal_def]
    exact ENNReal.toReal_pos (measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne
  obtain ⟨C1, hC1, hM1⟩ := P.envF_moments_52u L K σ0sq hσ hd γ (fun j => (hγ j).1) hLn hK hC₀
  obtain ⟨C2, hC2, hM2⟩ := P.envF_pow_moments_52u L K σ0sq hσ hd γ hγ hLn hK hC₀
  obtain ⟨⟨c, hc, hJ⟩, -⟩ := hI
  have hN := P.noiseFreq_tendsto_52u K hd hK
  set env := fun n a ω => P.envF_52m (fun j => GaussianLean.R1.wP (γ j)) L (fun n => max (2 * 2 / L n) 0) n a ω
  set kk := fun n (ω : EuclideanSpace ℝ (Fin d)) => min C₀ ((K n : ℝ) * P.f0 ω / σ0sq)
  have hlast : ∀ n ω, env n (Fin.last q) ω = 0 := fun n ω => by simp [env, envF_52m]
  set J := fun n (a : Fin q) => ∫ ω in closedBall (0 : EuclideanSpace ℝ (Fin d)) (noiseFreq P.β0 (K n)),
    P.menvC (fun j => GaussianLean.R1.wP (γ j)) L n a ω ^ 2
  have hγ' : ∀ a : Fin q, 0 ≤ (if a = P.iτ ∨ a = P.iβ then 0 else γ a) := fun a => by
    split_ifs
    · exact le_rfl
    · exact (hγ a).1
  -- `J ≥ VN^d` for `τ, β`, `J > 0`
  have hJτβ : ∀ n a, 1 ≤ noiseFreq P.β0 (K n) → (a = P.iτ ∨ a = P.iβ) →
      V * noiseFreq P.β0 (K n) ^ (d : ℝ) ≤ J n a := fun n a hN1 ha => by
    have h := P.J_lower_52u L hd γ n a hN1 (hγ' a)
    simp only [ha, ite_true, mul_zero, neg_zero, Real.rpow_zero, one_mul, sub_zero] at h
    exact h
  have hJpos : ∀ n a, 1 ≤ noiseFreq P.β0 (K n) → 0 < J n a := fun n a hN1 => by
    have h := P.J_lower_52u L hd γ n a hN1 (hγ' a)
    exact lt_of_lt_of_le (by have : 0 < noiseFreq P.β0 (K n) := by linarith
                             positivity) h
  have hIpos : ∀ᶠ n in atTop, 1 ≤ noiseFreq P.β0 (K n) ∧ ∀ a : Fin q,
      0 < P.rawInfo L K xd σ0sq n (Fin.castSucc a) (Fin.castSucc a) := by
    filter_upwards [hJ, hN.eventually_ge_atTop 1] with n hn hN1
    exact ⟨hN1, fun a => lt_of_lt_of_le (mul_pos hc (hJpos n a hN1)) (hn a)⟩
  have hΔ2 : ∀ n (a : Fin q), 0 < P.rawInfo L K xd σ0sq n (Fin.castSucc a) (Fin.castSucc a) →
      P.natΔ L K xd σ0sq n (Fin.castSucc a) ^ 2 = 1 / P.rawInfo L K xd σ0sq n (Fin.castSucc a) (Fin.castSucc a) :=
    fun n a h => by
      have := P.natΔ_sq_mul L K xd σ0sq h
      field_simp; linarith
  have hint0 : ∀ n (k : ℕ), 0 < k → Integrable (fun ω => env n (Fin.last q) ω ^ k * kk n ω) := fun n k hk => by
    simp only [hlast, zero_pow hk.ne', zero_mul]; exact integrable_zero _ _ _
  have hI0 : ∀ n (k : ℕ), 0 < k → ∫ ω, env n (Fin.last q) ω ^ k * kk n ω = 0 := fun n k hk => by
    simp only [hlast, zero_pow hk.ne', zero_mul, integral_zero]
  refine ⟨?_, ⟨C1 / (c * V) + C2 / c, ?_⟩, fun a => ?_⟩
  · filter_upwards [hM1] with n hn a
    induction a using Fin.lastCases with
    | last => exact ⟨hint0 n 2 two_pos, hint0 n 4 (by norm_num)⟩
    | cast j => exact ⟨(hn j).1, (hn j).2.2.1⟩
  · filter_upwards [hM1, hM2, hJ, hIpos] with n h1 h2 hj ⟨hN1, hIp⟩ a
    have hpos : 0 ≤ C1 / (c * V) + C2 / c := by positivity
    induction a using Fin.lastCases with
    | last => rw [hI0 n 2 two_pos, mul_zero]; exact hpos
    | cast j =>
      rw [hΔ2 n j (hIp j)]
      have hIj := hj j
      have hIp' := hIp j
      by_cases hj' : j = P.iτ ∨ j = P.iβ
      · -- `∫ ≤ C₁N^d`, `I ≥ cVN^d`
        have hJ1 := hJτβ n j hN1 hj'
        have hint := (h1 j).2.1
        have hlow : c * (V * noiseFreq P.β0 (K n) ^ (d : ℝ)) ≤
            P.rawInfo L K xd σ0sq n (Fin.castSucc j) (Fin.castSucc j) :=
          (mul_le_mul_of_nonneg_left hJ1 hc.le).trans hIj
        have hNd : 0 < noiseFreq P.β0 (K n) ^ (d : ℝ) := by
          have : 0 < noiseFreq P.β0 (K n) := by linarith
          positivity
        rw [one_div, inv_mul_le_iff₀ hIp']
        calc ∫ ω, env n (Fin.castSucc j) ω ^ 2 * kk n ω ≤ C1 * noiseFreq P.β0 (K n) ^ (d : ℝ) := hint
          _ = C1 / (c * V) * (c * (V * noiseFreq P.β0 (K n) ^ (d : ℝ))) := by field_simp
          _ ≤ C1 / (c * V) * P.rawInfo L K xd σ0sq n (Fin.castSucc j) (Fin.castSucc j) :=
              mul_le_mul_of_nonneg_left hlow (by positivity)
          _ ≤ _ := by
              have : 0 ≤ C2 / c * P.rawInfo L K xd σ0sq n (Fin.castSucc j) (Fin.castSucc j) := by positivity
              nlinarith
      · simp only [not_or] at hj'
        have hint := h2 j hj'.1 hj'.2 2 le_rfl (by norm_num) (h1 j).1
        rw [one_div, inv_mul_le_iff₀ hIp']
        calc ∫ ω, env n (Fin.castSucc j) ω ^ 2 * kk n ω ≤ C2 * J n j := hint
          _ = C2 / c * (c * J n j) := by field_simp
          _ ≤ C2 / c * P.rawInfo L K xd σ0sq n (Fin.castSucc j) (Fin.castSucc j) :=
              mul_le_mul_of_nonneg_left hIj (by positivity)
          _ ≤ _ := by
              have : 0 ≤ C1 / (c * V) * P.rawInfo L K xd σ0sq n (Fin.castSucc j) (Fin.castSucc j) := by positivity
              nlinarith
  · induction a using Fin.lastCases with
    | last =>
      refine tendsto_const_nhds.congr' (Eventually.of_forall fun n => ?_)
      show (0 : ℝ) = P.natΔ L K xd σ0sq n (Fin.last q) ^ 4 * ∫ ω, env n (Fin.last q) ω ^ 4 * kk n ω
      rw [hI0 n 4 (by norm_num), mul_zero]
    | cast j =>
      have hnn : ∀ n, 0 ≤ P.natΔ L K xd σ0sq n (Fin.castSucc j) ^ 4 *
          ∫ ω, env n (Fin.castSucc j) ω ^ 4 * kk n ω := fun n =>
        mul_nonneg (by positivity) (integral_nonneg fun ω =>
          mul_nonneg (by positivity) (le_min hC₀ (div_nonneg (mul_nonneg (Nat.cast_nonneg _)
            (Real.exp_pos _).le) hσ.le)))
      have hΔ4 : ∀ n, 0 < P.rawInfo L K xd σ0sq n (Fin.castSucc j) (Fin.castSucc j) →
          P.natΔ L K xd σ0sq n (Fin.castSucc j) ^ 4 =
            1 / P.rawInfo L K xd σ0sq n (Fin.castSucc j) (Fin.castSucc j) ^ 2 := fun n h => by
        rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hΔ2 n j h]; ring
      by_cases hj' : j = P.iτ ∨ j = P.iβ
      · -- `≤ C₁L²N^d/(cVN^d)² → 0`
        have hlim : Tendsto (fun n => C1 / (c * V) ^ 2 *
            (Real.log (noiseFreq P.β0 (K n)) ^ 2 / noiseFreq P.β0 (K n) ^ (d : ℝ))) atTop (𝓝 0) := by
          have h := ((isLittleO_log_rpow_atTop (by positivity : (0 : ℝ) < (d : ℝ) / 2)).tendsto_div_nhds_zero.comp
            hN).pow 2
          rw [zero_pow two_ne_zero] at h
          have h' := h.const_mul (C1 / (c * V) ^ 2)
          rw [mul_zero] at h'
          refine h'.congr' ?_
          filter_upwards [hN.eventually_gt_atTop 0] with n hn0
          simp only [Function.comp, div_pow]
          rw [← Real.rpow_natCast (noiseFreq P.β0 (K n) ^ ((d : ℝ) / 2)), ← Real.rpow_mul hn0.le]
          norm_num
        refine squeeze_zero' (Eventually.of_forall hnn) ?_ hlim
        filter_upwards [hM1, hJ, hIpos] with n h1 hj ⟨hN1, hIp⟩
        have hIp' := hIp j
        have hJ1 := hJτβ n j hN1 hj'
        have hlow : c * V * noiseFreq P.β0 (K n) ^ (d : ℝ) ≤
            P.rawInfo L K xd σ0sq n (Fin.castSucc j) (Fin.castSucc j) := by
          have := (mul_le_mul_of_nonneg_left hJ1 hc.le).trans (hj j); linarith
        have hNd : 0 < noiseFreq P.β0 (K n) ^ (d : ℝ) := by
          have : 0 < noiseFreq P.β0 (K n) := by linarith
          positivity
        have hL : L n = Real.log (noiseFreq P.β0 (K n)) := by rw [hLn n]; rfl
        rw [hΔ4 n hIp']
        have hint := (h1 j).2.2.2
        rw [hL] at hint
        set I := P.rawInfo L K xd σ0sq n (Fin.castSucc j) (Fin.castSucc j)
        set X := noiseFreq P.β0 (K n) ^ (d : ℝ)
        set ℓ := Real.log (noiseFreq P.β0 (K n))
        have hcVX : 0 < c * V * X := by positivity
        have hI2 : (c * V * X) ^ 2 ≤ I ^ 2 := pow_le_pow_left₀ hcVX.le hlow 2
        have hint0 : 0 ≤ ∫ ω, env n (Fin.castSucc j) ω ^ 4 * kk n ω := integral_nonneg fun ω =>
          mul_nonneg (by positivity) (le_min hC₀ (div_nonneg (mul_nonneg (Nat.cast_nonneg _)
            (Real.exp_pos _).le) hσ.le))
        calc 1 / I ^ 2 * ∫ ω, env n (Fin.castSucc j) ω ^ 4 * kk n ω
            ≤ 1 / (c * V * X) ^ 2 * (C1 * ℓ ^ 2 * X) := by
              gcongr
          _ = C1 / (c * V) ^ 2 * (ℓ ^ 2 / X) := by field_simp
      · -- `≤ C₂J/(cJ)² = C₂/(c²J) → 0`
        simp only [not_or] at hj'
        have h2γ : 2 * (if j = P.iτ ∨ j = P.iβ then 0 else γ j) ≤ finrank ℝ (EuclideanSpace ℝ (Fin d)) := by
          rw [finrank_euclideanSpace_fin]; simp only [hj'.1, hj'.2, or_self, ite_false]; exact (hγ j).2
        have hJtop : Tendsto (fun n => J n j) atTop atTop := by
          have hball := (tendsto_integral_ball_wpow_atTop (volume : Measure (EuclideanSpace ℝ (Fin d)))
            (hγ' j) h2γ).comp hN
          exact tendsto_atTop_mono (fun n => P.integral_menvC_sq_ge_52u L γ n j _) hball
        have hlim : Tendsto (fun n => C2 / c ^ 2 * (J n j)⁻¹) atTop (𝓝 0) := by
          simpa using hJtop.inv_tendsto_atTop.const_mul (C2 / c ^ 2)
        refine squeeze_zero' (Eventually.of_forall hnn) ?_ hlim
        filter_upwards [hM1, hM2, hJ, hIpos] with n h1 h2 hj ⟨hN1, hIp⟩
        have hIp' := hIp j
        have hJp := hJpos n j hN1
        rw [hΔ4 n hIp']
        have hint := h2 j hj'.1 hj'.2 4 (by norm_num) le_rfl (h1 j).2.2.1
        set I := P.rawInfo L K xd σ0sq n (Fin.castSucc j) (Fin.castSucc j)
        have hlow : c * J n j ≤ I := hj j
        have hcJ : 0 < c * J n j := mul_pos hc hJp
        have hI2 : (c * J n j) ^ 2 ≤ I ^ 2 := pow_le_pow_left₀ hcJ.le hlow 2
        have hint0 : 0 ≤ ∫ ω, env n (Fin.castSucc j) ω ^ 4 * kk n ω := integral_nonneg fun ω =>
          mul_nonneg (by positivity) (le_min hC₀ (div_nonneg (mul_nonneg (Nat.cast_nonneg _)
            (Real.exp_pos _).le) hσ.le))
        calc 1 / I ^ 2 * ∫ ω, env n (Fin.castSucc j) ω ^ 4 * kk n ω
            ≤ 1 / (c * J n j) ^ 2 * (C2 * J n j) := by gcongr
          _ = C2 / c ^ 2 * (J n j)⁻¹ := by field_simp

end NlBetaFamily

end MLEJets.NlBeta
