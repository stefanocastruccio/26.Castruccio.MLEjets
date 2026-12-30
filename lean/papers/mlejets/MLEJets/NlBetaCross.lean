import MLEJets.NlBetaUpper
import MLEJets.NlBetaLower
import MLEJets.Bridge.P2NlMass

/-!
# `prop:nlbeta`(a): the decoupling of the noise variance (`prop:nlnoise`, last sentence, logarithmic symbols)

Paper: `supp/part2.tex`, proof of `prop:nlbeta`(a): "Proposition `prop:nlnoise` (last sentence) decouples the noise
variance". `prop:nlnoise`(ii) bounds `|I_{n,aε}| ≤ (2σ²)^{-1}∫|s_a|dμ^ε_T`; here the centred symbols are only
logarithmically bounded, `|s^c_a| ≤ Bm_β` (`m_β = Λ_{N_n}`), and `∫|s_a|dμ^ε_T ≤ B∫m_β²dμ^ε_T ≤ BCN_n^d`
(`logEnv_sq_moment`, `m_β ≥ 1`).

* `info_symm`: `I_{n,ab} = I_{n,ba}` (trace cyclicity).
* **`cross_upper_env`**: `|I_{n,aε}| ≤ (2σ²)^{-1}BCN_n^d` for every jet coordinate with `|s^c_a| ≤ Bm_β`.
* **`nlbeta_hcross`**: if every centred jet symbol has a logarithmic envelope `|s^c_a| ≤ B_am_β` (true for `τ^c`
  and `β`, `centred_symb_τ`, `centredScore_env`), then for every `δ > 0`, eventually,
  `|I_{n,ae} + I_{n,ea}| ≤ 2δ(N_n^d n)^{1/2}` — the input `hcross` of `nlbeta_infoConcl_paper`.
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

/-- `I_{n,ab} = I_{n,ba}` on any noisy covariance model. -/
lemma info_symm {q r : ℕ} (C : P2CovData q r d) (A : P2Atoms q r C.K) (n : ℕ) (a b : Fin q) :
    (C.toModel A).Info n 0 (C.toModel A).η0 a b = (C.toModel A).Info n 0 (C.toModel A).η0 b a := by
  have h1 := congrFun (congrFun (C.Info_eq_of A n) a) b
  have h2 := congrFun (congrFun (C.Info_eq_of A n) b) a
  have key : ∀ X Y Z : Matrix (Fin (C.K n)) (Fin (C.K n)) ℝ, (X * Y * X * Z).trace = (X * Z * X * Y).trace :=
    fun X Y Z => by rw [Matrix.mul_assoc (X * Y), Matrix.mul_assoc (X * Z), Matrix.trace_mul_comm]
  rw [h1, h2, Matrix.of_apply, Matrix.of_apply, key]

namespace NlBetaFamily

variable {q r : ℕ} (P : NlBetaFamily q r d) (L : ℕ → ℝ) (K : ℕ → ℕ)
  (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (Δ : ℕ → Fin (q + 1) → ℝ) (hΔ : ∀ n a, 0 < Δ n a)
  (σ0sq : ℝ) (hσ : 0 < σ0sq)

/-- **`|I_{n,aε}| ≤ (2σ²)^{-1}BCN_n^d`** for a jet coordinate whose centred symbol has `|s^c_a| ≤ Bm_β`. -/
theorem cross_upper_env (hd : 1 ≤ d) (hL : ∀ n, L n = Lsc P.β0 (K n)) {D : Set E} (hD : Bornology.IsBounded D)
    (hxD : ∀ n j, xd n j ∈ D) (A : P2Atoms (q + 1) r K) :
    ∃ Cm : ℝ, 0 ≤ Cm ∧ ∀ (a : Fin q) (B : ℝ), 0 ≤ B → ∀ n, 1 ≤ K n →
      (∀ ω, |P.Dℓ P.ϑ0 P.η0 ω (uncentreCLM (iτ := P.iτ) (iβ := P.iβ) (L n) (Pi.single a 1))| ≤
        B * lamE (noiseFreq P.β0 (K n))⁻¹ ω) →
      |((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).Info n 0 ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).η0
        (Fin.castSucc a) (Fin.last q)| ≤ (2 * σ0sq)⁻¹ * (B * (Cm * noiseFreq P.β0 (K n) ^ (d : ℝ))) := by
  have hfr : (finrank ℝ E : ℝ) = d := by rw [finrank_euclideanSpace_fin]
  have hd' : 1 ≤ finrank ℝ E := by rw [finrank_euclideanSpace_fin]; exact hd
  have hβ : (finrank ℝ E : ℝ) < 2 * P.β0 := by rw [hfr]; exact P.dim_lt
  have hβ0 : 0 < P.β0 := by have : (0 : ℝ) < d := by exact_mod_cast hd
                            linarith [P.dim_lt]
  have hc := P.c0_pos
  have hC := P.C0_pos
  obtain ⟨C₀, hC₀, hch⟩ := Christoffel.christDens_le hD (P.C0 / P.c0) (2 * P.β0) (by positivity)
  obtain ⟨Cm, hCm⟩ := logEnv_sq_moment (volume : Measure E) hd' hβ hC₀ (CA := P.C0 / σ0sq) (by positivity)
  refine ⟨max Cm 0, le_max_right _ _, fun a B hB n hn hsym => ?_⟩
  set C := P.noisyCov L K xd Δ hΔ σ0sq hσ
  set N := noiseFreq P.β0 (K n)
  set s : E → ℝ := fun ω => P.Dℓ P.ϑ0 P.η0 ω (uncentreCLM (iτ := P.iτ) (iβ := P.iβ) (L n) (Pi.single a 1))
  have hsm : Measurable s := P.measurable_Dℓ _ _ _
  have hfi : Integrable P.f0 := P.integrable_exp _ _
  have hf0 : ∀ ω, 0 < P.f0 ω := fun ω => Real.exp_pos _
  have hfe : ∀ ω, P.f0 (-ω) = P.f0 ω := fun ω => by simp only [f0]; rw [P.even]
  have hKn : (1 : ℝ) ≤ K n := by exact_mod_cast hn
  have hN1 : 1 ≤ N := Real.one_le_rpow hKn (by positivity)
  have hNpow : N ^ (2 * P.β0) = K n := by
    simp only [N, noiseFreq]
    rw [← Real.rpow_mul (by positivity)]
    rw [show 1 / (2 * P.β0) * (2 * P.β0) = 1 by field_simp, Real.rpow_one]
  -- the cross entry as an integral of `|s|` against `μ^ε_T`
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
  -- `∫|s| dμ^ε_T ≤ B∫m_β² dμ^ε_T ≤ BCN^d`
  set k : E → ℝ := fun ω => gramDensEps volume (C.x n) P.f0 σ0sq ω
  have hkm : Measurable k := measurable_gramDensEps (C.x n) P.f0_meas σ0sq
  set μT := (volume : Measure E).withDensity fun ω => ENNReal.ofReal (k ω)
  have hkC : ∀ ω, ENNReal.ofReal (k ω) ≤ ENNReal.ofReal C₀ := fun ω =>
    (gramDensEps_le_christDens (C.x n) hfi (fun ω => (hf0 ω).le) hfe hσ ω).trans
      (hch P.f0 hf0 P.f0_meas P.ratio0 _ (fun t ht => by
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 ht; exact hxD n j) ω)
  set Aₙ := (K n : ℝ) * P.C0 / σ0sq
  have hkA : ∀ ω, k ω ≤ Aₙ * (1 + ‖ω‖) ^ (-(2 * P.β0)) := fun ω => by
    refine (gramDensEps_le_noise (μ := volume) (C.x n) (fun ω => (hf0 ω).le) hfi hσ ω).trans ?_
    have := P.hi ω
    simp only [Aₙ, f0] at this ⊢
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hσ, mul_assoc]
    exact mul_le_mul_of_nonneg_left this (by positivity)
  have hlo : ∀ S, MeasurableSet S → μT S ≤ ENNReal.ofReal C₀ * volume S := fun S hS => by
    rw [withDensity_apply _ hS]
    calc ∫⁻ ω in S, ENNReal.ofReal (k ω) ≤ ∫⁻ ω in S, ENNReal.ofReal C₀ := lintegral_mono fun ω => hkC ω
      _ = _ := setLIntegral_const _ _
  have hhi : ∀ S, MeasurableSet S → μT S ≤
      ∫⁻ ω in S, ENNReal.ofReal (Aₙ * (1 + ‖ω‖) ^ (-(2 * P.β0))) := fun S hS => by
    rw [withDensity_apply _ hS]
    exact lintegral_mono fun ω => ENNReal.ofReal_le_ofReal (hkA ω)
  have hAN : Aₙ ≤ P.C0 / σ0sq * N ^ (2 * P.β0) := by rw [hNpow]; simp only [Aₙ]; ring_nf; rfl
  have hmom := hCm μT N Aₙ hN1 hAN hlo hhi
  rw [hfr] at hmom
  have hpt : ∀ ω, ENNReal.ofReal |s ω| ≤ ENNReal.ofReal B * ENNReal.ofReal (lamE N⁻¹ ω ^ 2) := fun ω => by
    rw [← ENNReal.ofReal_mul hB]
    refine ENNReal.ofReal_le_ofReal ((hsym ω).trans ?_)
    have h1 := one_le_lamE N⁻¹ ω
    exact mul_le_mul_of_nonneg_left (by nlinarith) hB
  have hlint : ∫⁻ ω, ENNReal.ofReal |s ω| ∂μT ≤ ENNReal.ofReal (B * (max Cm 0 * N ^ (d : ℝ))) := by
    calc ∫⁻ ω, ENNReal.ofReal |s ω| ∂μT
        ≤ ∫⁻ ω, ENNReal.ofReal B * ENNReal.ofReal (lamE N⁻¹ ω ^ 2) ∂μT := lintegral_mono hpt
      _ = ENNReal.ofReal B * ∫⁻ ω, ENNReal.ofReal (lamE N⁻¹ ω ^ 2) ∂μT :=
          lintegral_const_mul _ (ENNReal.measurable_ofReal.comp
            (continuous_lamE_sq (inv_pos.2 (by linarith))).measurable)
      _ ≤ ENNReal.ofReal B * ENNReal.ofReal (max Cm 0 * N ^ (d : ℝ)) := by
          gcongr
          exact hmom.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _)
            (by positivity)))
      _ = _ := (ENNReal.ofReal_mul hB).symm
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hlint

/-- **The decoupling input `hcross`**: if every centred jet symbol has a logarithmic envelope `|s^c_a| ≤ B_am_β`,
then for every `δ > 0`, eventually, `|I_{n,ae} + I_{n,ea}| ≤ 2δ(N_n^d n)^{1/2}` for every jet coordinate. -/
theorem nlbeta_hcross (hd : 1 ≤ d) (hL : ∀ n, L n = Lsc P.β0 (K n)) {D : Set E} (hD : Bornology.IsBounded D)
    (hxD : ∀ n j, xd n j ∈ D) (A : P2Atoms (q + 1) r K) (hK : Tendsto K atTop atTop)
    (hB : ∀ a : Fin q, ∃ B : ℝ, 0 ≤ B ∧ ∀ n, 1 ≤ K n → ∀ ω : E,
      |P.Dℓ P.ϑ0 P.η0 ω (uncentreCLM (iτ := P.iτ) (iβ := P.iβ) (L n) (Pi.single a 1))| ≤
        B * lamE (noiseFreq P.β0 (K n))⁻¹ ω) :
    ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, ∀ a, a ≠ Fin.last q →
      |((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).Info n 0 ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).η0
          a (Fin.last q) +
        ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).Info n 0 ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).η0
          (Fin.last q) a| ≤
        2 * δ * Real.sqrt (noiseFreq P.β0 (K n) ^ d * (((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).N n : ℝ)) := by
  intro δ hδ
  choose Bf hBf0 hBf using hB
  obtain ⟨Cm, hCm0, hcr⟩ := P.cross_upper_env L K xd Δ hΔ σ0sq hσ hd hL hD hxD A
  set Bs := ∑ a, Bf a
  have hBs : 0 ≤ Bs := Finset.sum_nonneg fun a _ => hBf0 a
  set c0 := (2 * σ0sq)⁻¹ * (Bs * Cm)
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
  filter_upwards [hsm, hK.eventually_ge_atTop 1] with n hsn hn a ha
  obtain ⟨b, rfl⟩ := Fin.exists_castSucc_eq.2 ha
  have hKn : (1 : ℝ) ≤ (K n : ℝ) := by exact_mod_cast hn
  have hK0 : (0 : ℝ) < K n := by linarith
  set X := noiseFreq P.β0 (K n) ^ d
  have hX0 : 0 ≤ X := pow_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) _
  have hXe : X = (K n : ℝ) ^ e := by
    simp only [X, noiseFreq, e]
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _)]; congr 1; ring
  -- `|I_{be}| ≤ c₀X`
  have h1 := hcr b (Bf b) (hBf0 b) n hn (hBf b n hn)
  rw [Real.rpow_natCast] at h1
  have h1' : |((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).Info n 0
      ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).η0 (Fin.castSucc b) (Fin.last q)| ≤ c0 * X := by
    refine h1.trans ?_
    simp only [c0]
    have : Bf b ≤ Bs := Finset.single_le_sum (fun a _ => hBf0 a) (Finset.mem_univ b)
    have h2 : 0 ≤ (2 * σ0sq)⁻¹ := by positivity
    calc (2 * σ0sq)⁻¹ * (Bf b * (Cm * X)) ≤ (2 * σ0sq)⁻¹ * (Bs * (Cm * X)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right this (by positivity)) h2
      _ = _ := by ring
  have hs := info_symm (P.noisyCov L K xd Δ hΔ σ0sq hσ) A n (Fin.last q) (Fin.castSucc b)
  have hsum : |((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).Info n 0
      ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).η0 (Fin.castSucc b) (Fin.last q) +
      ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).Info n 0
      ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).η0 (Fin.last q) (Fin.castSucc b)| ≤ 2 * (c0 * X) := by
    rw [abs_le] at h1' ⊢
    constructor <;> linarith [h1'.1, h1'.2, hs]
  -- `c₀X ≤ δ(XK)^{1/2}` from `c₀²X ≤ δ²K`
  have hNK : (((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).N n : ℝ) = K n := rfl
  have hkey : c0 ^ 2 * X ≤ δ ^ 2 * K n := by
    have e2 : c0 ^ 2 * X = c0 ^ 2 * ((K n : ℝ) ^ (-(1 - e))) * K n := by
      rw [hXe, mul_assoc, ← Real.rpow_add_one hK0.ne']; congr 2; ring
    rw [e2]; exact mul_le_mul_of_nonneg_right hsn hK0.le
  have hfin : c0 * X ≤ δ * Real.sqrt (X * K n) := by
    rw [show δ * Real.sqrt (X * K n) = Real.sqrt ((δ ^ 2) * (X * K n)) by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hδ.le]]
    rw [show c0 * X = Real.sqrt ((c0 * X) ^ 2) by rw [Real.sqrt_sq (by positivity)]]
    refine Real.sqrt_le_sqrt ?_
    have : (c0 * X) ^ 2 = (c0 ^ 2 * X) * X := by ring
    rw [this]
    calc c0 ^ 2 * X * X ≤ δ ^ 2 * K n * X := mul_le_mul_of_nonneg_right hkey hX0
      _ = _ := by ring
  rw [hNK]
  linarith

/-- The centred symbols of `τ^c` and `β` have logarithmic envelopes (`centred_symb_τ`, `centredScore_env`). -/
lemma hB_tau_beta (hL : ∀ n, L n = Lsc P.β0 (K n)) (a : Fin q) (ha : a = P.iτ ∨ a = P.iβ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n, 1 ≤ K n → ∀ ω : E,
      |P.Dℓ P.ϑ0 P.η0 ω (uncentreCLM (iτ := P.iτ) (iβ := P.iβ) (L n) (Pi.single a 1))| ≤
        B * lamE (noiseFreq P.β0 (K n))⁻¹ ω := by
  rcases ha with rfl | rfl
  · refine ⟨1, zero_le_one, fun n hn ω => ?_⟩
    rw [P.centred_symb_τ, abs_one, one_mul]
    exact one_le_lamE _ ω
  · refine ⟨max P.Cβ 2, le_trans (by norm_num) (le_max_right _ _), fun n hn ω => ?_⟩
    have hN0 : 0 < noiseFreq P.β0 (K n) := Real.rpow_pos_of_pos (by exact_mod_cast hn) _
    rw [P.centred_symb_β, hL n, Lsc]
    exact centredScore_env hN0 P.score_β ω

end NlBetaFamily

end MLEJets.NlBeta
