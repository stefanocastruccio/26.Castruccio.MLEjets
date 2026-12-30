import MLEJets.Bridge.QuCommuteSym_55g
import MLEJets.Bridge.NlBetaInfoEpsPaper_55a
import GaussianLean.Lattice.RiemannCells

/-!
# the cross integrals of `prop:qucommute` for a general family with unknown smoothness

Paper: `supp/part1.tex` l.712–716. `μ = μ^ε_T` has the density `k_n = gramDensEps`, `N = N_n = K_n^{1/(2β₀)}`.

* `powW_upper_55g`: `∫_{|ω|≤N}(1+|ω|)^{-2γ} ≤ CN^{d−2γ}` for `2γ < d`.
* `NlBetaFamily.pow_int_55g`: `∫(1+|ω|)^{-2γ}dμ ≤ C∫_{|ω|≤N}(1+|ω|)^{-2γ}`; `.sq_int_55g`: `∫s_b²dμ ≤ C wt_b(N)`;
* **`NlBetaFamily.cross_int_55g`**: `∫|s_Js_b|dμ ≤ C wt_b(N)^{1/2}` for `γ_J = d/2` and every other jet coordinate `b`
  (`wt_b = N^d` for `τᶜ`, `β`; `γ_b < d/2` otherwise), centred scores. This is `O(Δ_{n,bb}^{-1})` of the paper.
* `NlBetaFamily.rawInfo_eq_trB_55g`: `I_{n,ab}` is `trB` of the centred scores.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBeta

open MeasureTheory Filter Topology Set Metric GaussianLean GaussianLean.Skeleton GaussianLean.R1 MLEJets.Bridge Module
open scoped ENNReal

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

lemma powW_upper_55g (hd : 1 ≤ d) {γ : ℝ} (hγ : 0 ≤ γ) (hγd : 2 * γ < d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℝ, 1 ≤ N → powW_53d d γ N ≤ C * N ^ ((d : ℝ) - 2 * γ) := by
  refine ⟨∫ u in closedBall (0 : E) 1, ‖u‖ ^ (-(2 * γ)), integral_nonneg fun u => by positivity, fun N hN => ?_⟩
  have hN0 : 0 < N := by linarith
  rw [mul_comm, ← setIntegral_rpow_neg_norm_closedBall hN0]
  unfold powW_53d
  refine integral_mono_of_nonneg (Eventually.of_forall fun ω => by positivity)
    (integrableOn_rpow_neg_norm hd hγd N) ?_
  have hne : ∀ᵐ ω : E ∂(volume.restrict (closedBall 0 N)), ω ≠ 0 := by
    haveI : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
    exact ae_restrict_of_ae (by simp [ae_iff])
  filter_upwards [hne] with ω hω
  have h0 : 0 < ‖ω‖ := norm_pos_iff.2 hω
  exact Real.rpow_le_rpow_of_nonpos h0 (by linarith) (by linarith)

/-- `1 + |log t| ≤ (1 + δ⁻¹)(t^δ + t^{-δ})`. -/
lemma one_add_abs_log_le_55g {δ : ℝ} (hδ : 0 < δ) {t : ℝ} (ht : 0 < t) :
    1 + |Real.log t| ≤ (1 + δ⁻¹) * (t ^ δ + t ^ (-δ)) := by
  have a0 : 0 < t ^ δ := Real.rpow_pos_of_pos ht _
  have b0 : 0 < t ^ (-δ) := Real.rpow_pos_of_pos ht _
  have h1 : δ * Real.log t ≤ t ^ δ := by
    rw [← Real.log_rpow ht]; exact (Real.log_le_sub_one_of_pos a0).trans (by linarith)
  have h2 : -(δ * Real.log t) ≤ t ^ (-δ) := by
    have := (Real.log_le_sub_one_of_pos b0).trans (by linarith : t ^ (-δ) - 1 ≤ t ^ (-δ))
    rw [Real.log_rpow ht] at this; linarith
  have h3 : 1 ≤ t ^ δ + t ^ (-δ) := by
    rcases le_total 1 t with h | h
    · linarith [Real.one_le_rpow h hδ.le]
    · linarith [Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht h (by linarith : -δ ≤ 0)]
  have h4 : |δ * Real.log t| ≤ t ^ δ + t ^ (-δ) := abs_le.2 ⟨by linarith, by linarith⟩
  rw [abs_mul, abs_of_pos hδ] at h4
  have h5 : |Real.log t| ≤ δ⁻¹ * (t ^ δ + t ^ (-δ)) := by
    rw [inv_mul_eq_div, le_div_iff₀ hδ]; linarith
  rw [add_mul, one_mul]; linarith

namespace NlBetaFamily

variable {q r : ℕ} (P : NlBetaFamily q r d) (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
  (σ0sq : ℝ) (hσ : 0 < σ0sq)
  {Θ Θ' : Set (Fin q → ℝ)} {H H' : Set (P2Vec r)} {βlo βhi : ℝ} {γ : Fin q → ℝ} {γ' c C : ℝ}
  {D2ℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ)}

/-- The centred score symbol `s^c_a` at the truth. -/
def cs_55g (n : ℕ) (a : Fin q) (ω : E) : ℝ :=
  P.Dℓ P.ϑ0 P.η0 ω (uncentreCLM (iτ := P.iτ) (iβ := P.iβ) (L n) (Pi.single a 1))

/-- The density of `μ^ε_T`. -/
def kd_55g (n : ℕ) : E → ℝ := gramDensEps volume (xd n) P.f0 σ0sq

lemma f0_pos_55g (ω : E) : 0 < P.f0 ω := Real.exp_pos _

lemma cs_meas_55g (n : ℕ) (a : Fin q) : Measurable (P.cs_55g L n a) := P.measurable_Dℓ _ _ _

include hσ in
lemma kd_nonneg_55g (n : ℕ) (ω : E) : 0 ≤ P.kd_55g K xd σ0sq n ω :=
  gramDensEps_nonneg (μ := volume) (xd n) (fun ω => (P.f0_pos_55g ω).le) (P.integrable_exp _ _) hσ ω

lemma kd_meas_55g (n : ℕ) : Measurable (P.kd_55g K xd σ0sq n) := measurable_gramDensEps (xd n) P.f0_meas σ0sq

/-- Jet entries of the information are `trB` of the centred scores. -/
lemma rawInfo_eq_trB_55g (n : ℕ) (a b : Fin q) :
    P.rawInfo L K xd σ0sq n (Fin.castSucc a) (Fin.castSucc b) =
      trB_55g (xd n) P.f0 σ0sq (P.cs_55g L n a) (P.cs_55g L n b) := by
  have h : ∀ c : Fin q, P.rawDS L K xd n (Fin.castSucc c) =
      specCov volume (xd n) (fun ω => P.cs_55g L n c ω * P.f0 ω) := fun c => by
    simp only [rawDS, rawDF, Fin.castSucc_ne_last, dite_false, ite_false, Fin.castPred_castSucc, zero_smul, add_zero]
    rfl
  simp only [rawInfo, Matrix.of_apply, h, trB_55g, rawS0]
  rfl

include hσ in
/-- The two bounds on the density of `μ^ε_T` (Christoffel and noise). -/
lemma kd_bounds_55g (hd : 1 ≤ d) {D : Set E} (hD : Bornology.IsBounded D) (hxD : ∀ n j, xd n j ∈ D) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ n, 1 ≤ K n → ∃ Aₙ : ℝ, Aₙ ≤ P.C0 / σ0sq * noiseFreq P.β0 (K n) ^ (2 * P.β0) ∧
      1 ≤ noiseFreq P.β0 (K n) ∧ (∀ ω, P.kd_55g K xd σ0sq n ω ≤ C₀) ∧
      ∀ ω, P.kd_55g K xd σ0sq n ω ≤ Aₙ * (1 + ‖ω‖) ^ (-(2 * P.β0)) := by
  have hβ0 : 0 < P.β0 := by have : (0 : ℝ) < d := by exact_mod_cast hd
                            linarith [P.dim_lt]
  have hc := P.c0_pos
  have hC := P.C0_pos
  have hfi : Integrable P.f0 := P.integrable_exp _ _
  have hf0 := P.f0_pos_55g
  have hfe : ∀ ω, P.f0 (-ω) = P.f0 ω := fun ω => by simp only [f0]; rw [P.even]
  obtain ⟨C₀, hC₀, hch⟩ := Christoffel.christDens_le hD (P.C0 / P.c0) (2 * P.β0) (by positivity)
  refine ⟨C₀, hC₀, fun n hn => ⟨(K n : ℝ) * P.C0 / σ0sq, ?_, ?_, fun ω => ?_, fun ω => ?_⟩⟩
  · have hNpow : noiseFreq P.β0 (K n) ^ (2 * P.β0) = K n := by
      simp only [noiseFreq]
      rw [← Real.rpow_mul (by positivity), show 1 / (2 * P.β0) * (2 * P.β0) = 1 by field_simp, Real.rpow_one]
    rw [hNpow]; apply le_of_eq; ring
  · exact Real.one_le_rpow (by exact_mod_cast hn) (by positivity)
  · exact (ENNReal.ofReal_le_ofReal_iff hC₀).1
      ((gramDensEps_le_christDens (xd n) hfi (fun ω => (hf0 ω).le) hfe hσ ω).trans
        (hch P.f0 hf0 P.f0_meas P.ratio0 _ (fun t ht => by
          obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 ht; exact hxD n j) ω))
  · refine (gramDensEps_le_noise (μ := volume) (xd n) (fun ω => (hf0 ω).le) hfi hσ ω).trans ?_
    have := P.hi ω
    simp only [f0] at this ⊢
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hσ, mul_assoc]
    exact mul_le_mul_of_nonneg_left this (by positivity)

include hσ in
/-- `∫(1+|ω|)^{-2γ}dμ^ε_T ≤ C b_γ(N_n)²`, with integrability. -/
lemma pow_int_55g (hd : 1 ≤ d) {D : Set E} (hD : Bornology.IsBounded D) (hxD : ∀ n j, xd n j ∈ D) {γ₁ : ℝ}
    (hγ : 0 ≤ γ₁) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n, 1 ≤ K n → Integrable (fun ω => (1 + ‖ω‖) ^ (-(2 * γ₁)) * P.kd_55g K xd σ0sq n ω) ∧
      ∫ ω, (1 + ‖ω‖) ^ (-(2 * γ₁)) * P.kd_55g K xd σ0sq n ω ≤ C * powW_53d d γ₁ (noiseFreq P.β0 (K n)) := by
  obtain ⟨C₀, hC₀, hb⟩ := P.kd_bounds_55g K xd σ0sq hσ hd hD hxD
  obtain ⟨C1, hC1, hm⟩ := pow_moment_53g (d := d) hd P.dim_lt hC₀ (CA := P.C0 / σ0sq)
    (div_nonneg P.C0_pos.le hσ.le) hγ
  refine ⟨C1, hC1, fun n hn => ?_⟩
  obtain ⟨Aₙ, hA, hN, h1, h2⟩ := hb n hn
  have h := hm (P.kd_55g K xd σ0sq n) _ Aₙ hN hA h1 h2
  have hk0 := P.kd_nonneg_55g K xd σ0sq hσ n
  have hme : Measurable fun ω : E => (1 + ‖ω‖) ^ (-(2 * γ₁)) * P.kd_55g K xd σ0sq n ω :=
    (continuous_wpow_53d _).measurable.mul (P.kd_meas_55g K xd σ0sq n)
  have hnn : ∀ ω : E, 0 ≤ (1 + ‖ω‖) ^ (-(2 * γ₁)) * P.kd_55g K xd σ0sq n ω := fun ω =>
    mul_nonneg (by positivity) (hk0 ω)
  constructor
  · refine ⟨hme.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hnn)]
    exact h.trans_lt ENNReal.ofReal_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hnn) hme.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg hC1 (powW_nonneg_53d _ _)) h

include hσ in
/-- `∫s_b²dμ^ε_T ≤ C wt_b(N_n)` for every jet coordinate (centred scores), and `s_b²f₀ ∈ L¹`. -/
lemma sq_int_55g (h : P.NlBetaAss_52m Θ Θ' H H' βlo βhi γ γ' D2ℓ c C) (hd : 1 ≤ d)
    (hL : ∀ n, L n = Lsc P.β0 (K n)) {D : Set E} (hD : Bornology.IsBounded D) (hxD : ∀ n j, xd n j ∈ D)
    (b : Fin q) :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ n, 1 ≤ K n → Integrable (fun ω => P.cs_55g L n b ω ^ 2 * P.f0 ω) ∧
      ∫ ω, P.cs_55g L n b ω ^ 2 * P.kd_55g K xd σ0sq n ω ≤
        C₁ * wtK_53d d P.powS_55a γ (noiseFreq P.β0 (K n)) b := by
  have hC := h.C_nonneg_52m
  have hfi : Integrable P.f0 := P.integrable_exp _ _
  have hf0 := P.f0_pos_55g
  by_cases hb : b ∈ P.powS_55a
  · -- a power envelope
    obtain ⟨C1, hC1, hm⟩ := P.pow_int_55g K xd σ0sq hσ hd hD hxD (h.γ_nonneg b)
    refine ⟨C ^ 2 * C1, by positivity, fun n hn => ?_⟩
    have hsy : ∀ ω, |P.cs_55g L n b ω| ≤ C * (1 + ‖ω‖) ^ (-γ b) := fun ω => by
      unfold cs_55g; rw [P.uncentre_pow_55a (P.mem_powS_55a.1 hb).2]; exact NlBetaAss_52m.pow_score_55a P h b hb ω
    have hs2 : ∀ ω, P.cs_55g L n b ω ^ 2 ≤ C ^ 2 * (1 + ‖ω‖) ^ (-(2 * γ b)) := fun ω => by
      have e : ((1 + ‖ω‖) ^ (-γ b)) ^ 2 = (1 + ‖ω‖) ^ (-(2 * γ b)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; congr 1; push_cast; ring
      rw [← e, ← mul_pow, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hsy ω) 2
    have hw1 : ∀ ω : E, (1 + ‖ω‖) ^ (-(2 * γ b)) ≤ 1 := fun ω =>
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg ω]) (by linarith [h.γ_nonneg b])
    refine ⟨(hfi.const_mul (C ^ 2)).mono' (((P.cs_meas_55g L n b).pow_const 2).mul P.f0_meas).aestronglyMeasurable
      (Eventually.of_forall fun ω => ?_), ?_⟩
    · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (hf0 ω).le)]
      exact mul_le_mul_of_nonneg_right ((hs2 ω).trans (mul_le_of_le_one_right (sq_nonneg _) (hw1 ω))) (hf0 ω).le
    · obtain ⟨hi, hle⟩ := hm n hn
      have hk0 := P.kd_nonneg_55g K xd σ0sq hσ n
      simp only [wtK_53d, if_pos hb]
      calc ∫ ω, P.cs_55g L n b ω ^ 2 * P.kd_55g K xd σ0sq n ω
          ≤ ∫ ω, C ^ 2 * ((1 + ‖ω‖) ^ (-(2 * γ b)) * P.kd_55g K xd σ0sq n ω) :=
            integral_mono_of_nonneg (Eventually.of_forall fun ω => mul_nonneg (sq_nonneg _) (hk0 ω))
              (hi.const_mul _) (Eventually.of_forall fun ω => by
                show _ ≤ C ^ 2 * _
                rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (hs2 ω) (hk0 ω))
        _ ≤ C ^ 2 * (C1 * powW_53d d (γ b) (noiseFreq P.β0 (K n))) := by
            rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hle (sq_nonneg _)
        _ = _ := by ring
  · -- `τᶜ` or `β`: a logarithmic envelope
    have hb' : b = P.iτ ∨ b = P.iβ := by
      by_contra hne; push Not at hne; exact hb (P.mem_powS_55a.2 hne)
    obtain ⟨B, hB, hsy⟩ := P.hB_tau_beta L K hL b hb'
    obtain ⟨C₀, hC₀, hbd⟩ := P.kd_bounds_55g K xd σ0sq hσ hd hD hxD
    have hfr : (finrank ℝ E : ℝ) = d := by rw [finrank_euclideanSpace_fin]
    obtain ⟨Cm, hCm⟩ := logEnv_sq_moment (volume : Measure E) (by rw [finrank_euclideanSpace_fin]; exact hd)
      (β₀ := P.β0) (by rw [hfr]; exact P.dim_lt) hC₀ (CA := P.C0 / σ0sq) (div_nonneg P.C0_pos.le hσ.le)
    refine ⟨B ^ 2 * max Cm 0, by positivity, fun n hn => ?_⟩
    obtain ⟨Aₙ, hA, hN1, hkC, hkA⟩ := hbd n hn
    have hsym := hsy n hn
    set N := noiseFreq P.β0 (K n)
    set k := P.kd_55g K xd σ0sq n
    have hk0 : ∀ ω, 0 ≤ k ω := P.kd_nonneg_55g K xd σ0sq hσ n
    have hkm : Measurable k := P.kd_meas_55g K xd σ0sq n
    have hsm := P.cs_meas_55g L n b
    set s := P.cs_55g L n b
    have hkm' : Measurable fun ω => ENNReal.ofReal (k ω) := ENNReal.measurable_ofReal.comp hkm
    have hsB : ∀ ω, |s ω| ≤ B * lamE N⁻¹ ω := hsym
    constructor
    · have hint := (integrable_logPow_mul (d := d) 2 P.dim_lt).const_mul ((B * (1 + |Real.log N|)) ^ 2 * P.C0)
      refine hint.mono' ((hsm.pow_const 2).mul P.f0_meas).aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
      have hl0 : 0 ≤ 1 + Real.log (1 + ‖ω‖) := by
        have := Real.log_nonneg (by linarith [norm_nonneg ω] : (1 : ℝ) ≤ 1 + ‖ω‖); linarith
      have h1 : |s ω| ≤ B * (1 + |Real.log N|) * (1 + Real.log (1 + ‖ω‖)) :=
        (hsB ω).trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (lamE_inv_le (d := d) N ω) hB)
      have h2 : s ω ^ 2 ≤ (B * (1 + |Real.log N|)) ^ 2 * (1 + Real.log (1 + ‖ω‖)) ^ 2 := by
        rw [← mul_pow, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (hf0 ω).le)]
      calc s ω ^ 2 * P.f0 ω ≤ (B * (1 + |Real.log N|)) ^ 2 * (1 + Real.log (1 + ‖ω‖)) ^ 2 *
            (P.C0 * (1 + ‖ω‖) ^ (-(2 * P.β0))) := mul_le_mul h2 (P.hi ω) (hf0 ω).le (by positivity)
        _ = _ := by ring
    · set μT := (volume : Measure E).withDensity fun ω => ENNReal.ofReal (k ω)
      have hlo : ∀ S, MeasurableSet S → μT S ≤ ENNReal.ofReal C₀ * volume S := fun S hS => by
        rw [withDensity_apply _ hS]
        calc ∫⁻ ω in S, ENNReal.ofReal (k ω) ≤ ∫⁻ ω in S, ENNReal.ofReal C₀ :=
              lintegral_mono fun ω => ENNReal.ofReal_le_ofReal (hkC ω)
          _ = _ := setLIntegral_const _ _
      have hhi : ∀ S, MeasurableSet S → μT S ≤
          ∫⁻ ω in S, ENNReal.ofReal (Aₙ * (1 + ‖ω‖) ^ (-(2 * P.β0))) := fun S hS => by
        rw [withDensity_apply _ hS]
        exact lintegral_mono fun ω => ENNReal.ofReal_le_ofReal (hkA ω)
      have hmom := hCm μT N Aₙ hN1 hA hlo hhi
      rw [hfr] at hmom
      have hpt : ∀ ω, ENNReal.ofReal (s ω ^ 2) ≤ ENNReal.ofReal (B ^ 2) * ENNReal.ofReal (lamE N⁻¹ ω ^ 2) := fun ω => by
        rw [← ENNReal.ofReal_mul (sq_nonneg _), ← mul_pow]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hsB ω) 2
      have hCm0 : 0 ≤ B ^ 2 * (max Cm 0 * N ^ (d : ℝ)) := by positivity
      have hlint : ∫⁻ ω, ENNReal.ofReal (s ω ^ 2) ∂μT ≤ ENNReal.ofReal (B ^ 2 * (max Cm 0 * N ^ (d : ℝ))) := by
        calc ∫⁻ ω, ENNReal.ofReal (s ω ^ 2) ∂μT
            ≤ ∫⁻ ω, ENNReal.ofReal (B ^ 2) * ENNReal.ofReal (lamE N⁻¹ ω ^ 2) ∂μT := lintegral_mono hpt
          _ = ENNReal.ofReal (B ^ 2) * ∫⁻ ω, ENNReal.ofReal (lamE N⁻¹ ω ^ 2) ∂μT :=
              lintegral_const_mul _ (ENNReal.measurable_ofReal.comp
                (continuous_lamE_sq (inv_pos.2 (by linarith))).measurable)
          _ ≤ ENNReal.ofReal (B ^ 2) * ENNReal.ofReal (max Cm 0 * N ^ (d : ℝ)) := by
              gcongr
              exact hmom.trans (ENNReal.ofReal_le_ofReal
                (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
          _ = _ := (ENNReal.ofReal_mul (sq_nonneg _)).symm
      have hint_eq : ∫ ω, s ω ^ 2 * k ω = (∫⁻ ω, ENNReal.ofReal (s ω ^ 2) ∂μT).toReal := by
        rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun ω => mul_nonneg (sq_nonneg _) (hk0 ω))
          ((hsm.pow_const 2).mul hkm).aestronglyMeasurable]
        congr 1
        rw [lintegral_withDensity_eq_lintegral_mul _ hkm' (hsm.pow_const 2).ennreal_ofReal]
        refine lintegral_congr fun ω => ?_
        simp only [Pi.mul_apply]
        rw [ENNReal.ofReal_mul (sq_nonneg _), mul_comm]
      rw [hint_eq]
      simp only [wtK_53d, if_neg hb]
      refine (ENNReal.toReal_le_of_le_ofReal hCm0 hlint).trans (le_of_eq ?_)
      rw [Real.rpow_natCast]; ring

include hσ in
set_option maxHeartbeats 1000000 in
/-- **`|∫s_Js_bdμ^ε_T| ≤ C wt_b(N_n)^{1/2}`**, `γ_J = d/2`, `b ≠ J` any other jet coordinate, centred scores. -/
theorem cross_int_55g (h : P.NlBetaAss_52m Θ Θ' H H' βlo βhi γ γ' D2ℓ c C) (hd : 1 ≤ d)
    (hL : ∀ n, L n = Lsc P.β0 (K n)) {D : Set E} (hD : Bornology.IsBounded D) (hxD : ∀ n j, xd n j ∈ D)
    {J : Fin q} (hJτ : J ≠ P.iτ) (hJβ : J ≠ P.iβ) (hγJ : 2 * γ J = d)
    (b : Fin q) (hγb : b ≠ P.iτ → b ≠ P.iβ → 2 * γ b < d) :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ n, 1 ≤ K n →
      |∫ ω, P.cs_55g L n J ω * P.cs_55g L n b ω * P.kd_55g K xd σ0sq n ω| ≤
        C₁ * Real.sqrt (wtK_53d d P.powS_55a γ (noiseFreq P.β0 (K n)) b) := by
  have hC := h.C_nonneg_52m
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hJS : J ∈ P.powS_55a := P.mem_powS_55a.2 ⟨hJτ, hJβ⟩
  have hsJ : ∀ n ω, |P.cs_55g L n J ω| ≤ C * (1 + ‖ω‖) ^ (-((d : ℝ) / 2)) := fun n ω => by
    unfold cs_55g; rw [P.uncentre_pow_55a hJβ, show (d : ℝ) / 2 = γ J by linarith]
    exact NlBetaAss_52m.pow_score_55a P h J hJS ω
  -- `|∫F| ≤ ∫G` for a dominated integrand
  have hdom : ∀ n (G : E → ℝ), Integrable (fun ω => G ω * P.kd_55g K xd σ0sq n ω) →
      (∀ ω, |P.cs_55g L n J ω * P.cs_55g L n b ω| ≤ G ω) →
      |∫ ω, P.cs_55g L n J ω * P.cs_55g L n b ω * P.kd_55g K xd σ0sq n ω| ≤
        ∫ ω, G ω * P.kd_55g K xd σ0sq n ω := fun n G hG hle => by
    rw [← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le hG (Eventually.of_forall fun ω => ?_)
    have hk0 := P.kd_nonneg_55g K xd σ0sq hσ n ω
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hk0]
    exact mul_le_mul_of_nonneg_right (hle ω) hk0
  obtain ⟨C₀, hC₀, hbd⟩ := P.kd_bounds_55g K xd σ0sq hσ hd hD hxD
  have hN1 : ∀ n, 1 ≤ K n → 1 ≤ noiseFreq P.β0 (K n) := fun n hn => by
    obtain ⟨-, -, h1, -⟩ := hbd n hn; exact h1
  by_cases hb : b ∈ P.powS_55a
  · obtain ⟨hbτ, hbβ⟩ := P.mem_powS_55a.1 hb
    have hγ0 := h.γ_nonneg b
    have hγd := hγb hbτ hbβ
    set g : ℝ := ((d : ℝ) / 2 + γ b) / 2 with hg
    have hg0 : 0 ≤ g := by positivity
    obtain ⟨C1, hC1, hm⟩ := P.pow_int_55g K xd σ0sq hσ hd hD hxD hg0
    obtain ⟨C2, hC2, hU⟩ := powW_upper_55g (d := d) hd hg0 (by simp only [hg]; linarith)
    set cl : ℝ := 2 ^ (2 * γ b) / (volume : Measure E).real (ball (0 : E) 1)
    have hcl : 0 ≤ cl := by positivity
    refine ⟨C ^ 2 * (C1 * (C2 * Real.sqrt cl)), by positivity, fun n hn => ?_⟩
    have hN := hN1 n hn
    set N := noiseFreq P.β0 (K n)
    have hN0 : 0 < N := by linarith
    obtain ⟨hi, hle⟩ := hm n hn
    have hsb : ∀ ω, |P.cs_55g L n b ω| ≤ C * (1 + ‖ω‖) ^ (-γ b) := fun ω => by
      unfold cs_55g; rw [P.uncentre_pow_55a hbβ]; exact NlBetaAss_52m.pow_score_55a P h b hb ω
    have h1 := hdom n (fun ω => C ^ 2 * (1 + ‖ω‖) ^ (-(2 * g)))
      (by simpa only [mul_assoc] using hi.const_mul (C ^ 2)) (fun ω => by
        have hp : (0 : ℝ) < 1 + ‖ω‖ := by positivity
        rw [abs_mul]
        calc _ ≤ (C * (1 + ‖ω‖) ^ (-((d : ℝ) / 2))) * (C * (1 + ‖ω‖) ^ (-γ b)) :=
              mul_le_mul (hsJ n ω) (hsb ω) (abs_nonneg _) (by positivity)
          _ = C ^ 2 * ((1 + ‖ω‖) ^ (-((d : ℝ) / 2)) * (1 + ‖ω‖) ^ (-γ b)) := by ring
          _ = _ := by rw [← Real.rpow_add hp]; congr 2; simp only [hg]; ring)
    have hsq : N ^ ((d : ℝ) - 2 * g) ≤ Real.sqrt cl * Real.sqrt (powW_53d d (γ b) N) := by
      rw [← Real.sqrt_mul hcl]
      refine Real.le_sqrt_of_sq_le ?_
      have := rpow_le_powW_53g (d := d) hd hγ0 hN
      refine le_trans (le_of_eq ?_) this
      rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]; congr 1; simp only [hg]; push_cast; ring
    refine h1.trans ?_
    simp only [wtK_53d, if_pos hb, mul_assoc]
    rw [integral_const_mul]
    refine mul_le_mul_of_nonneg_left (hle.trans (mul_le_mul_of_nonneg_left ((hU N hN).trans ?_) hC1)) (sq_nonneg _)
    exact mul_le_mul_of_nonneg_left hsq hC2
  · have hb' : b = P.iτ ∨ b = P.iβ := by
      by_contra hne; push Not at hne; exact hb (P.mem_powS_55a.2 hne)
    obtain ⟨B, hB, hsy⟩ := P.hB_tau_beta L K hL b hb'
    have g1 : (0 : ℝ) ≤ d / 8 := by positivity
    have g2 : (0 : ℝ) ≤ 3 * d / 8 := by positivity
    obtain ⟨C1, hC1, hm1⟩ := P.pow_int_55g K xd σ0sq hσ hd hD hxD g1
    obtain ⟨C2, hC2, hm2⟩ := P.pow_int_55g K xd σ0sq hσ hd hD hxD g2
    obtain ⟨U1, hU1, hV1⟩ := powW_upper_55g (d := d) hd g1 (by linarith)
    obtain ⟨U2, hU2, hV2⟩ := powW_upper_55g (d := d) hd g2 (by linarith)
    set A₁ : ℝ := C * B * (1 + ((d : ℝ) / 4)⁻¹)
    have hA₁ : 0 ≤ A₁ := by positivity
    refine ⟨A₁ * (C1 * U1 + C2 * U2), by positivity, fun n hn => ?_⟩
    have hN := hN1 n hn
    have hsym := hsy n hn
    set N := noiseFreq P.β0 (K n)
    have hN0 : 0 < N := by linarith
    obtain ⟨hi1, hle1⟩ := hm1 n hn
    obtain ⟨hi2, hle2⟩ := hm2 n hn
    set a₁ := N ^ (-((d : ℝ) / 4))
    set a₂ := N ^ ((d : ℝ) / 4)
    have ha₁ : 0 ≤ a₁ := by positivity
    have ha₂ : 0 ≤ a₂ := by positivity
    have hG : Integrable fun ω => (A₁ * (a₁ * (1 + ‖ω‖) ^ (-(2 * ((d : ℝ) / 8))) +
        a₂ * (1 + ‖ω‖) ^ (-(2 * (3 * (d : ℝ) / 8))))) * P.kd_55g K xd σ0sq n ω := by
      refine (((hi1.const_mul a₁).add (hi2.const_mul a₂)).const_mul A₁).congr (Eventually.of_forall fun ω => ?_)
      simp only [Pi.add_apply]; ring
    have h1 := hdom n _ hG (fun ω => by
      have hp : (0 : ℝ) < 1 + ‖ω‖ := by positivity
      have ht : 0 < N⁻¹ * (1 + ‖ω‖) := by positivity
      have hlam : lamE N⁻¹ ω ≤ (1 + ((d : ℝ) / 4)⁻¹) *
          (a₁ * (1 + ‖ω‖) ^ ((d : ℝ) / 4) + a₂ * (1 + ‖ω‖) ^ (-((d : ℝ) / 4))) := by
        refine (one_add_abs_log_le_55g (by positivity : (0 : ℝ) < (d : ℝ) / 4) ht).trans (le_of_eq ?_)
        rw [Real.mul_rpow (by positivity) hp.le, Real.mul_rpow (by positivity) hp.le, Real.inv_rpow hN0.le,
          Real.inv_rpow hN0.le, ← Real.rpow_neg hN0.le, ← Real.rpow_neg hN0.le, neg_neg]
      rw [abs_mul]
      calc _ ≤ (C * (1 + ‖ω‖) ^ (-((d : ℝ) / 2))) * (B * ((1 + ((d : ℝ) / 4)⁻¹) *
              (a₁ * (1 + ‖ω‖) ^ ((d : ℝ) / 4) + a₂ * (1 + ‖ω‖) ^ (-((d : ℝ) / 4))))) :=
            mul_le_mul (hsJ n ω) ((hsym ω).trans (mul_le_mul_of_nonneg_left hlam hB)) (abs_nonneg _) (by positivity)
        _ = A₁ * (a₁ * ((1 + ‖ω‖) ^ (-((d : ℝ) / 2)) * (1 + ‖ω‖) ^ ((d : ℝ) / 4)) +
              a₂ * ((1 + ‖ω‖) ^ (-((d : ℝ) / 2)) * (1 + ‖ω‖) ^ (-((d : ℝ) / 4)))) := by simp only [A₁]; ring
        _ = _ := by
            rw [← Real.rpow_add hp, ← Real.rpow_add hp]
            congr 4 <;> ring_nf)
    have e1 : a₁ * N ^ ((d : ℝ) - 2 * ((d : ℝ) / 8)) = N ^ ((d : ℝ) / 2) := by
      simp only [a₁]; rw [← Real.rpow_add hN0]; congr 1; ring
    have e2 : a₂ * N ^ ((d : ℝ) - 2 * (3 * (d : ℝ) / 8)) = N ^ ((d : ℝ) / 2) := by
      simp only [a₂]; rw [← Real.rpow_add hN0]; congr 1; ring
    have hsq : Real.sqrt (N ^ d) = N ^ ((d : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hN0.le]; congr 1; ring
    refine h1.trans ?_
    simp only [wtK_53d, if_neg hb]
    rw [hsq]
    have hsplit : ∫ ω, (A₁ * (a₁ * (1 + ‖ω‖) ^ (-(2 * ((d : ℝ) / 8))) +
        a₂ * (1 + ‖ω‖) ^ (-(2 * (3 * (d : ℝ) / 8))))) * P.kd_55g K xd σ0sq n ω =
        A₁ * (a₁ * ∫ ω, (1 + ‖ω‖) ^ (-(2 * ((d : ℝ) / 8))) * P.kd_55g K xd σ0sq n ω) +
        A₁ * (a₂ * ∫ ω, (1 + ‖ω‖) ^ (-(2 * (3 * (d : ℝ) / 8))) * P.kd_55g K xd σ0sq n ω) := by
      have j1 : Integrable fun ω => A₁ * (a₁ * ((1 + ‖ω‖) ^ (-(2 * ((d : ℝ) / 8))) * P.kd_55g K xd σ0sq n ω)) :=
        (hi1.const_mul a₁).const_mul A₁
      have j2 : Integrable fun ω => A₁ * (a₂ * ((1 + ‖ω‖) ^ (-(2 * (3 * (d : ℝ) / 8))) * P.kd_55g K xd σ0sq n ω)) :=
        (hi2.const_mul a₂).const_mul A₁
      rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
        ← integral_add j1 j2]
      refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
      ring
    rw [hsplit]
    have b1 : a₁ * ∫ ω, (1 + ‖ω‖) ^ (-(2 * ((d : ℝ) / 8))) * P.kd_55g K xd σ0sq n ω ≤
        C1 * U1 * N ^ ((d : ℝ) / 2) := by
      calc _ ≤ a₁ * (C1 * (U1 * N ^ ((d : ℝ) - 2 * ((d : ℝ) / 8)))) :=
            mul_le_mul_of_nonneg_left (hle1.trans (mul_le_mul_of_nonneg_left (hV1 N hN) hC1)) ha₁
        _ = C1 * U1 * (a₁ * N ^ ((d : ℝ) - 2 * ((d : ℝ) / 8))) := by ring
        _ = _ := by rw [e1]
    have b2 : a₂ * ∫ ω, (1 + ‖ω‖) ^ (-(2 * (3 * (d : ℝ) / 8))) * P.kd_55g K xd σ0sq n ω ≤
        C2 * U2 * N ^ ((d : ℝ) / 2) := by
      calc _ ≤ a₂ * (C2 * (U2 * N ^ ((d : ℝ) - 2 * (3 * (d : ℝ) / 8)))) :=
            mul_le_mul_of_nonneg_left (hle2.trans (mul_le_mul_of_nonneg_left (hV2 N hN) hC2)) ha₂
        _ = C2 * U2 * (a₂ * N ^ ((d : ℝ) - 2 * (3 * (d : ℝ) / 8))) := by ring
        _ = _ := by rw [e2]
    calc _ ≤ A₁ * (C1 * U1 * N ^ ((d : ℝ) / 2)) + A₁ * (C2 * U2 * N ^ ((d : ℝ) / 2)) :=
          add_le_add (mul_le_mul_of_nonneg_left b1 hA₁) (mul_le_mul_of_nonneg_left b2 hA₁)
      _ = _ := by ring

end NlBetaFamily

end MLEJets.NlBeta
end
