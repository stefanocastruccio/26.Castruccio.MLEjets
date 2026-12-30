import MLEJets.NlBetaAffID2Four
import MLEJets.NlBetaAffLinkWide
import MLEJets.W.NlBetaAffID2

/-!
# (ID2) of `prop:nlkl` for `affModelK` on the wider near region `P2near(1, L, 4, box)`

`affID2_at`, `affID2_near` (`MLEJets.NlBetaAffID2`) with the near constant `2` replaced by `4`
(`|v₁|Lₙ ≤ 4`, moment constant `Λ = 8M` in `logEnv_sq_exp_moment`). The cylinders of `TailHSBody` around lattice
centres in `P2near(1, L, 2, box)` lie in `P2near(1, L, 4, 2·box)` eventually, so (ID2) is needed there.

* `affID2_at4`, **`affID2_near4`**.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBetaW

open MLEJets.NlBeta

open MeasureTheory Filter Topology Set Metric GaussianLean GaussianLean.Skeleton MLEJets.Bridge Module
open AsymptoticStats (UnifQuadApproxOn)
open ProbabilityTheory (multivariateGaussian)
open scoped ENNReal Matrix

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

variable {r : ℕ} (a : P2Vec r → ℝ) {βm β0 : ℝ} (ha : ∀ η, 0 < a η) (hdm : (d : ℝ) < 2 * βm)
  (hmβ : βm < β0) (Wq : WPar βm β0) (τ0 : ℝ) (η0 : P2Vec r)

set_option maxHeartbeats 1600000 in
/-- **(ID2) at a fixed `n`, `|v₁|Lₙ ≤ 4`** (as `affID2_at`, with `Λ = 8M`). -/
theorem affID2_at4 (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → E) (σ0sq : ℝ) (hσ : 0 < σ0sq)
    (hL : ∀ n, L n = Lsc β0 (K n)) {D : Set E} (hD : Bornology.IsBounded D) (hxD : ∀ n j, xd n j ∈ D) :
    ∃ Cm : ℝ, 0 ≤ Cm ∧ ∀ (n : ℕ) (u : P2Vec (2 + 1)) (B0 : ℝ), 1 ≤ K n →
      |(linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq n 0 * u 0| ≤ B0 →
      |(linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq n 1 * u 1| * L n ≤ 4 →
      -(Wq.h) ≤ (linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq n 1 * u 1 →
      2 * max (linkNlBeta a Wq.data ha hdm hmβ τ0 η0).Cβ 2 *
          |(linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq n 1 * u 1| ≤ β0 - d / 2 →
      (((affCNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).Sig n 0 η0)⁻¹ *
        specCov volume ((affCNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).x n)
          (fun ω => (affCNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).F n u η0 ω -
            (affCNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).F n 0 η0 ω) *
        ((affCNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).Sig n 0 η0)⁻¹ *
        specCov volume ((affCNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).x n)
          (fun ω => (affCNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).F n u η0 ω -
            (affCNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).F n 0 η0 ω)).trace ≤
        Real.exp (2 * B0) * (2 * (((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq n 0 * u 0) ^ 2 +
          max (linkNlBeta a Wq.data ha hdm hmβ τ0 η0).Cβ 2 ^ 2 *
            ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq n 1 * u 1) ^ 2)) *
          (Cm * noiseFreq β0 (K n) ^ (d : ℝ)) := by
  set P := linkNlBeta a Wq.data ha hdm hmβ τ0 η0
  set C := affCNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ
  set M := max P.Cβ 2
  have hM : 0 ≤ M := le_max_of_le_right zero_le_two
  have hfr : (finrank ℝ E : ℝ) = d := by rw [finrank_euclideanSpace_fin]
  have hd' : 1 ≤ finrank ℝ E := by rw [finrank_euclideanSpace_fin]; exact hd
  have hPβ : P.β0 = β0 := rfl
  have hβ : (finrank ℝ E : ℝ) < 2 * β0 := by rw [hfr, ← hPβ]; exact P.dim_lt
  have hc := P.c0_pos
  have hCP := P.C0_pos
  obtain ⟨C₀, hC₀, hch⟩ := Christoffel.christDens_le hD (P.C0 / P.c0) (2 * P.β0) (by positivity)
  set C₀' := max C₀ P.C0
  set CA' := max (P.C0 / σ0sq) P.C0
  obtain ⟨Cm, hCm⟩ := logEnv_sq_exp_moment (volume : Measure E) hd' hβ (C₀ := C₀') (CA := CA') (Λ := 8 * M)
    (le_max_of_le_left hC₀) (le_max_of_le_right hCP.le)
  refine ⟨max Cm 0, le_max_right _ _, fun n u B0 hK hv0 hv1L hv1lo hδ => ?_⟩
  set Δ := P.natΔ L K xd σ0sq
  set N := noiseFreq β0 (K n)
  set v0 := Δ n 0 * u 0
  set v1 := Δ n 1 * u 1
  have hKn : (1 : ℝ) ≤ K n := by exact_mod_cast hK
  have hβ0 : 0 < β0 := by
    have h1 := P.dim_lt
    rw [hPβ] at h1
    have : (0 : ℝ) < d := by exact_mod_cast hd
    linarith
  have hN1 : 1 ≤ N := Real.one_le_rpow hKn (by positivity)
  have hN0 : 0 < N := by linarith
  have hNpow : N ^ (2 * β0) = K n := by
    simp only [N, noiseFreq]
    rw [← Real.rpow_mul (by positivity)]
    rw [show 1 / (2 * β0) * (2 * β0) = 1 by field_simp, Real.rpow_one]
  have hLn : L n = Real.log N := by rw [hL n]; rfl
  have hLn0 : 0 ≤ L n := by rw [hLn]; exact Real.log_nonneg hN1
  -- the symbol
  set s : E → ℝ := fun ω => v0 + v1 * (2 * L n - Real.log (a η0 + ‖ω‖ ^ 2))
  set g : E → ℝ := fun ω => Real.exp (s ω) - 1
  have hsm : Measurable s := by
    simp only [s]; fun_prop
  have hgm : Measurable g := (hsm.exp).sub_const 1
  have hf0 : ∀ ω, 0 < P.f0 ω := fun ω => Real.exp_pos _
  have hF0 : C.F n 0 C.η0 = P.f0 := P.noisy_F_zero L K xd _ _ σ0sq hσ n
  have hFu : ∀ ω, C.F n u C.η0 ω - C.F n 0 C.η0 ω = g ω * P.f0 ω := fun ω => by
    rw [hF0]
    have hr := affNlBeta_ratio a ha hdm hmβ Wq τ0 η0 L Δ n u ω hv1lo
    have hFe : C.F n u C.η0 ω = Real.exp (P.ℓ (P.cpt L Δ n u) η0 ω) := rfl
    rw [hFe]
    have hl : linG (Δ n 0) (Δ n 1 * (2 * L n - Real.log (a η0 + ‖ω‖ ^ 2))) (fun i => u i) = s ω := by
      simp only [linG, s, v0, v1]; ring
    rw [hl, div_eq_iff (hf0 ω).ne'] at hr
    simp only [g]
    rw [hr]; ring
  -- the envelope
  set m : E → ℝ := fun ω => lamE N⁻¹ ω
  set δ := 2 * M * |v1|
  have hm1 : ∀ ω, 1 ≤ m ω := fun ω => one_le_lamE _ ω
  have hsb : ∀ ω, |s ω| ≤ |v0| + M * |v1| * m ω := fun ω => by
    have henv := link_centred_β_env a ha hdm hmβ Wq τ0 η0 L K hL n hK ω
    simp only [s]
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [abs_mul]
    calc |v1| * |2 * L n - Real.log (a η0 + ‖ω‖ ^ 2)| ≤ |v1| * (M * m ω) :=
          mul_le_mul_of_nonneg_left henv (abs_nonneg _)
      _ = M * |v1| * m ω := by ring
  have hgpt : ∀ ω, g ω ^ 2 ≤ Real.exp (2 * B0) * (|v0| + M * |v1|) ^ 2 * (m ω ^ 2 * Real.exp (δ * m ω)) :=
    fun ω => by
      have := expm1_sq_le_env hM (hm1 ω) hv0 (hsb ω)
      simpa only [δ, mul_assoc] using this
  have hδ0 : 0 ≤ δ := by positivity
  have hδβ : δ ≤ β0 - (finrank ℝ E : ℝ) / 2 := by rw [hfr]; simpa only [δ] using hδ
  have hδΛ : δ * Real.log N ≤ 8 * M := by
    rw [← hLn]
    calc δ * L n = 2 * M * (|v1| * L n) := by simp only [δ]; ring
      _ ≤ 2 * M * 4 := mul_le_mul_of_nonneg_left hv1L (by positivity)
      _ = 8 * M := by ring
  have hlm : Measurable m := by
    have hc : Continuous (fun ω : E => lamE N⁻¹ ω ^ 2) := continuous_lamE_sq (inv_pos.2 hN0)
    have := hc.measurable
    have h2 : m = fun ω => Real.sqrt (lamE N⁻¹ ω ^ 2) := by
      funext ω; rw [Real.sqrt_sq (by linarith [one_le_lamE N⁻¹ ω])]
    rw [h2]; exact this.sqrt
  set Q := Real.exp (2 * B0) * (|v0| + M * |v1|) ^ 2
  have hQ : 0 ≤ Q := by positivity
  have hQ2 : Q ≤ Real.exp (2 * B0) * (2 * (v0 ^ 2 + M ^ 2 * v1 ^ 2)) := by
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    have : (M * |v1|) ^ 2 = M ^ 2 * v1 ^ 2 := by rw [mul_pow, sq_abs]
    nlinarith [sq_nonneg (|v0| - M * |v1|), sq_abs v0]
  have hpow : (1 + ‖(0 : E)‖) = 1 := by simp
  have hrp1 : ∀ ω : E, (1 + ‖ω‖) ^ (-(2 * β0)) ≤ 1 := fun ω =>
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg ω]) (by linarith)
  -- `g²f₀ ∈ L¹` (the moment lemma for the density `f₀`)
  have hfC : ∀ ω, P.f0 ω ≤ C₀' := fun ω =>
    ((P.hi ω).trans (mul_le_of_le_one_right hCP.le (hrp1 ω))).trans (le_max_right _ _)
  have hfA : ∀ ω, P.f0 ω ≤ P.C0 * (1 + ‖ω‖) ^ (-(2 * β0)) := fun ω => P.hi ω
  have hAf : P.C0 ≤ CA' * N ^ (2 * β0) := by
    rw [hNpow]
    calc P.C0 ≤ CA' := le_max_right _ _
      _ ≤ CA' * K n := le_mul_of_one_le_right (le_max_of_le_right hCP.le) hKn
  have hmf := hCm P.f0 N P.C0 δ P.f0_meas (fun ω => (hf0 ω).le) hN1 hAf hδ0 hδβ hδΛ hfC hfA
  set h : E → ℝ := fun ω => m ω ^ 2 * Real.exp (δ * m ω) * P.f0 ω
  have hhm : Measurable h := ((hlm.pow_const 2).mul ((hlm.const_mul δ).exp)).mul P.f0_meas
  have hh0 : ∀ ω, 0 ≤ h ω := fun ω => mul_nonneg (by positivity) (hf0 ω).le
  have hhi : Integrable h := by
    have hi := integrable_toReal_of_lintegral_ne_top (μ := volume)
      (f := fun ω => ENNReal.ofReal (h ω)) (ENNReal.measurable_ofReal.comp hhm).aemeasurable
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hmf)
    refine hi.congr (Eventually.of_forall fun ω => ?_)
    simp only [ENNReal.toReal_ofReal (hh0 ω)]
  have hg2 : Integrable (fun ω => g ω ^ 2 * P.f0 ω) := by
    refine (hhi.const_mul Q).mono' ((hgm.pow_const 2).mul P.f0_meas).aestronglyMeasurable
      (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (hf0 ω).le)]
    calc g ω ^ 2 * P.f0 ω ≤ Q * (m ω ^ 2 * Real.exp (δ * m ω)) * P.f0 ω :=
          mul_le_mul_of_nonneg_right (hgpt ω) (hf0 ω).le
      _ = Q * h ω := by simp only [h]; ring
  -- the trace step
  have htr := P2CovData.trace_field_sq_le (C := C) n u hF0 hf0 P.f0_meas hgm hFu hg2
  refine htr.trans ?_
  -- the noisy design density
  set k : E → ℝ := fun ω => gramDensEps volume (xd n) P.f0 σ0sq ω
  have hfi : Integrable P.f0 := P.integrable_exp _ _
  have hfe : ∀ ω, P.f0 (-ω) = P.f0 ω := fun ω => by simp only [NlBetaFamily.f0]; rw [P.even]
  have hk0 : ∀ ω, 0 ≤ k ω := gramDensEps_nonneg (μ := volume) (xd n) (fun ω => (hf0 ω).le) hfi hσ
  have hkm : Measurable k := measurable_gramDensEps (xd n) P.f0_meas σ0sq
  have hkC : ∀ ω, k ω ≤ C₀' := fun ω => by
    have h1 := (gramDensEps_le_christDens (xd n) hfi (fun ω => (hf0 ω).le) hfe hσ ω).trans
      (hch P.f0 hf0 P.f0_meas P.ratio0 _ (fun t ht => by
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 ht; exact hxD n j) ω)
    exact ((ENNReal.ofReal_le_ofReal_iff hC₀).1 h1).trans (le_max_left _ _)
  set Aₙ := (K n : ℝ) * P.C0 / σ0sq
  have hkA : ∀ ω, k ω ≤ Aₙ * (1 + ‖ω‖) ^ (-(2 * β0)) := fun ω => by
    refine (gramDensEps_le_noise (μ := volume) (xd n) (fun ω => (hf0 ω).le) hfi hσ ω).trans ?_
    have := P.hi ω
    simp only [Aₙ]
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hσ, mul_assoc]
    exact mul_le_mul_of_nonneg_left this (by positivity)
  have hAk : Aₙ ≤ CA' * N ^ (2 * β0) := by
    rw [hNpow]
    calc Aₙ = P.C0 / σ0sq * K n := by simp only [Aₙ]; ring
      _ ≤ CA' * K n := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  have hmk := hCm k N Aₙ δ hkm hk0 hN1 hAk hδ0 hδβ hδΛ hkC hkA
  rw [hfr] at hmk
  have hCx : C.x n = xd n := rfl
  have hCs : C.σ0sq = σ0sq := rfl
  rw [hCx, hCs]
  -- `∫ g²k ≤ Q·∫ m²e^{δm}k ≤ Q·Cm N^d`
  have hint : ∫ ω, g ω ^ 2 * k ω ≤ Q * (max Cm 0 * N ^ (d : ℝ)) := by
    have hlin : ∫⁻ ω, ENNReal.ofReal (g ω ^ 2 * k ω) ≤ ENNReal.ofReal (Q * (max Cm 0 * N ^ (d : ℝ))) := by
      calc ∫⁻ ω, ENNReal.ofReal (g ω ^ 2 * k ω)
          ≤ ∫⁻ ω, ENNReal.ofReal Q * ENNReal.ofReal (m ω ^ 2 * Real.exp (δ * m ω) * k ω) := by
            refine lintegral_mono fun ω => ?_
            rw [← ENNReal.ofReal_mul hQ]
            refine ENNReal.ofReal_le_ofReal ?_
            calc g ω ^ 2 * k ω ≤ Q * (m ω ^ 2 * Real.exp (δ * m ω)) * k ω :=
                  mul_le_mul_of_nonneg_right (hgpt ω) (hk0 ω)
              _ = _ := by ring
        _ = ENNReal.ofReal Q * ∫⁻ ω, ENNReal.ofReal (m ω ^ 2 * Real.exp (δ * m ω) * k ω) :=
            lintegral_const_mul _ (ENNReal.measurable_ofReal.comp
              (((hlm.pow_const 2).mul ((hlm.const_mul δ).exp)).mul hkm))
        _ ≤ ENNReal.ofReal Q * ENNReal.ofReal (Cm * N ^ (d : ℝ)) := by gcongr
        _ ≤ ENNReal.ofReal Q * ENNReal.ofReal (max Cm 0 * N ^ (d : ℝ)) := by
            gcongr; exact le_max_left _ _
        _ = _ := by rw [← ENNReal.ofReal_mul hQ]
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun ω => mul_nonneg (sq_nonneg _) (hk0 ω))
      ((hgm.pow_const 2).mul hkm).aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hlin
  refine hint.trans ?_
  exact mul_le_mul_of_nonneg_right hQ2 (by positivity)

set_option maxHeartbeats 1600000 in
/-- **(ID2) on the near region `P2near(1, L, 4, box)`** (as `affID2_near`, through `affID2_at4`) (the input `hID2` of `affFamilyK_nlbeta_c_box_ID2`): there is `C₂ ≥ 0` with
`tr(G⁻¹X_fG⁻¹X_f) ≤ C₂(u₀² + u₁² + 1)` eventually on `P2near(1, L, 4, box)`. -/
theorem affID2_near4 (s : ℝ) (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → E)
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (hL : ∀ n, L n = Lsc β0 (K n))
    {D : Set E} (hD : Bornology.IsBounded D) (hDi : (interior D).Nonempty) (hxD : ∀ n j, xd n j ∈ D)
    (hx : ∀ n, Function.Injective (xd n)) (A0 : P2Atoms (2 + 1) r K) (hK : Tendsto K atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D, ∃ i, dist (xd n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))))
    (w : ℝ → ℝ) (Cn : ℝ) {B : Fin (2 + 1) → ℝ} :
    ∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∀ᶠ n in atTop, ∀ u ∈ P2near (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn) 1 L 4
        (P2box ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) B) n,
      (((affCNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).Sig n 0 η0)⁻¹ *
        specCov volume ((affCNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).x n)
          (fun ω => (affCNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).F n u η0 ω -
            (affCNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).F n 0 η0 ω) *
        ((affCNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).Sig n 0 η0)⁻¹ *
        specCov volume ((affCNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).x n)
          (fun ω => (affCNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).F n u η0 ω -
            (affCNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).F n 0 η0 ω)).trace ≤ C₂ * (u 0 ^ 2 + u 1 ^ 2 + 1) := by
  set P := linkNlBeta a Wq.data ha hdm hmβ τ0 η0
  set M := max P.Cβ 2
  have hM : 0 ≤ M := le_max_of_le_right zero_le_two
  have hPβ : P.β0 = β0 := rfl
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hdl : (d : ℝ) < 2 * β0 := by rw [← hPβ]; exact P.dim_lt
  have hβ0 : 0 < β0 := by linarith
  obtain ⟨Cm, hCm0, hat⟩ := affID2_at4 a ha hdm hmβ Wq τ0 η0 hd L K xd σ0sq hσ hL hD hxD
  obtain ⟨⟨c₁, C₁, hc₁, hord⟩, -⟩ := linkNlBeta_natΔ_orders a Wq.data ha hdm hmβ τ0 η0 hd L K xd σ0sq
    hσ hL hD hDi hxD hx A0 hK hfill
  set C₁' := max C₁ 0
  refine ⟨Real.exp (2 * B 0) * 2 * (1 + M ^ 2) * Cm * C₁', by positivity, ?_⟩
  have hLT := tendsto_L_of_K hβ0 hL hK
  have hgap : 0 < Wq.h := by (have := Wq.pos; have := Wq.lt; linarith)
  have hgap2 : 0 < β0 - d / 2 := by linarith
  filter_upwards [hK.eventually_ge_atTop 1, hord, hLT.eventually_gt_atTop 0,
    hLT.eventually_ge_atTop (4 / (Wq.h)), hLT.eventually_ge_atTop (8 * M / (β0 - d / 2))]
    with n hK1 hordn hL0 hLg hLδ u hu
  set Δ := P.natΔ L K xd σ0sq
  have hbox : ∀ i, |Δ n i * u i| ≤ B i := hu.1
  have hnear : |Δ n 1 * u 1| < 4 / L n := hu.2
  set v1 := Δ n 1 * u 1
  have hv1L : |v1| * L n ≤ 4 := by
    have := (lt_div_iff₀ hL0).1 hnear; linarith
  have h2L : 4 / L n ≤ Wq.h := by
    rw [div_le_iff₀ hL0]; rw [div_le_iff₀ hgap] at hLg; linarith
  have hv1lo : -(Wq.h) ≤ v1 := by
    have := neg_abs_le v1; linarith
  have hδ : 2 * M * |v1| ≤ β0 - d / 2 := by
    have h4 : 8 * M / L n ≤ β0 - d / 2 := by
      rw [div_le_iff₀ hL0]; rw [div_le_iff₀ hgap2] at hLδ; linarith
    have : 2 * M * |v1| ≤ 2 * M * (4 / L n) := mul_le_mul_of_nonneg_left hnear.le (by positivity)
    calc 2 * M * |v1| ≤ 2 * M * (4 / L n) := this
      _ = 8 * M / L n := by ring
      _ ≤ _ := h4
  have h := hat n u (B 0) hK1 (hbox 0) hv1L hv1lo hδ
  refine h.trans ?_
  set N := noiseFreq β0 (K n)
  have hNd : N ^ (d : ℝ) = N ^ d := Real.rpow_natCast N d
  rw [hNd]
  have hN0 : 0 ≤ N ^ d := by
    have : 0 < N := Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < K n by omega)) _
    positivity
  have o0 : (Δ n 0 * u 0) ^ 2 * N ^ d ≤ C₁' * u 0 ^ 2 := by
    have := (hordn 0).2
    have e : (Δ n 0 * u 0) ^ 2 * N ^ d = (Δ n (Fin.castSucc 0) ^ 2 * N ^ d) * u 0 ^ 2 := by
      rw [show (Fin.castSucc (0 : Fin 2) : Fin (2 + 1)) = 0 from rfl]; ring
    rw [e]
    exact mul_le_mul_of_nonneg_right (this.trans (le_max_left _ _)) (sq_nonneg _)
  have o1 : (Δ n 1 * u 1) ^ 2 * N ^ d ≤ C₁' * u 1 ^ 2 := by
    have := (hordn 1).2
    have e : (Δ n 1 * u 1) ^ 2 * N ^ d = (Δ n (Fin.castSucc 1) ^ 2 * N ^ d) * u 1 ^ 2 := by
      rw [show (Fin.castSucc (1 : Fin 2) : Fin (2 + 1)) = 1 from rfl]; ring
    rw [e]
    exact mul_le_mul_of_nonneg_right (this.trans (le_max_left _ _)) (sq_nonneg _)
  have hC1 : 0 ≤ C₁' := le_max_right _ _
  have hE := (Real.exp_pos (2 * B 0)).le
  calc Real.exp (2 * B 0) * (2 * ((Δ n 0 * u 0) ^ 2 + M ^ 2 * (Δ n 1 * u 1) ^ 2)) * (Cm * N ^ d)
      = Real.exp (2 * B 0) * 2 * Cm * ((Δ n 0 * u 0) ^ 2 * N ^ d + M ^ 2 * ((Δ n 1 * u 1) ^ 2 * N ^ d)) := by ring
    _ ≤ Real.exp (2 * B 0) * 2 * Cm * (C₁' * u 0 ^ 2 + M ^ 2 * (C₁' * u 1 ^ 2)) := by
        gcongr
    _ ≤ Real.exp (2 * B 0) * 2 * (1 + M ^ 2) * Cm * C₁' * (u 0 ^ 2 + u 1 ^ 2 + 1) := by
        have hX : 0 ≤ Real.exp (2 * B 0) * 2 * Cm * C₁' := by positivity
        have : C₁' * u 0 ^ 2 + M ^ 2 * (C₁' * u 1 ^ 2) ≤ C₁' * ((1 + M ^ 2) * (u 0 ^ 2 + u 1 ^ 2 + 1)) := by
          have h0 := sq_nonneg (u 0); have h1 := sq_nonneg (u 1); have hm2 := sq_nonneg M
          have : u 0 ^ 2 + M ^ 2 * u 1 ^ 2 ≤ (1 + M ^ 2) * (u 0 ^ 2 + u 1 ^ 2 + 1) := by nlinarith
          nlinarith
        calc Real.exp (2 * B 0) * 2 * Cm * (C₁' * u 0 ^ 2 + M ^ 2 * (C₁' * u 1 ^ 2))
            ≤ Real.exp (2 * B 0) * 2 * Cm * (C₁' * ((1 + M ^ 2) * (u 0 ^ 2 + u 1 ^ 2 + 1))) :=
              mul_le_mul_of_nonneg_left this (by positivity)
          _ = _ := by ring

end MLEJets.NlBetaW
