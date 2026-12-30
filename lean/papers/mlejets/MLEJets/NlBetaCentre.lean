import Mathlib
import GaussianLean.Lattice.LogEnvelopeIntegrals
import GaussianLean.Lattice.RadialOrders
import MLEJets.Part1Partials

/-!
# `thm:part2`(c), centred coordinates and the logarithmic envelope of the smoothness score

Paper: `supp/part2.tex`, §`sec:nuggetbeta` (before `ass:nlbeta`):

> "Let `N_n = n^{1/(2β₀)}` and `L = log N_n`. The centred coordinates are `(τ^c, θ, β)`, `τ^c = τ − 2(β−β₀)L` […]
> The centred score of `β` is `s^c_β = ∂_β log f_{ϑ₀} + 2L`, with envelope `m_β = 1 + |log{(1+|ω|)/N_n}|`; for
> `K ≥ 1`, `s^{(K)}_β = ∂_β log f_{ϑ₀} + 2 log K`."

and the proof of `prop:nlbeta`(a):

> "`s_v = v'_τ + v_β s^{(K')}_β + Σ_a v_a s_a` with `v'_τ = v_τ + 2v_β log M` (as `s^c_β = s^{(K')}_β + 2 log M`), a
> linear change with bounded inverse." "`I_{n,ββ} ≤ C∫m_β² min{1, n(1+|ω|)^{-2β₀}} ≤ CN_n^d`."

Contents.
* `centre`, `uncentre` (`τ^c = τ − 2(β−β₀)L` and back) on `Fin q → ℝ`, with `τ`, `β` two distinct coordinates:
  mutual inverses (`uncentre_centre`, `centre_uncentre`), the change of centring scale (`centre_rescale`), and the
  derivative `uncentreCLM` (`hasFDerivAt_uncentre`).
* **`centred_score`**: the log-density in centred coordinates `ℓ ∘ uncentre_L` has `β`-score `∂_βℓ + 2L∂_τℓ`, hence
  `s^c_β = s_β + 2L` when `∂_τℓ = 1`; the other scores are unchanged (`centred_score_ne`).
* `centredScore_rescale`: `s_β + 2 log(MK) = (s_β + 2 log K) + 2 log M` (the linear change `v'_τ = v_τ + 2v_β log M`).
* **`centredScore_env`**: `|s_β + 2 log(1+|ω|)| ≤ C` (Assumption F(i) integrated) gives
  `|s_β + 2 log N| ≤ max(C,2)·m_β`, `m_β = lamE N⁻¹ = 1 + |log{(1+|ω|)/N}|`.
* **`logEnv_sq_moment`**: for a measure `μ_T` with `μ_T ≤ C₀λ` (`lem:gdhs`(b) / `gd-lem:christ`) and
  `μ_T ≤ A(1+|ω|)^{-2β₀}λ` with `A ≤ C_A N^{2β₀}` (the noise bound `k^ε ≤ nf₀/σ²`),
  `∫ m_β² dμ_T ≤ C N^d`; **`centred_score_sq_moment`**: hence `∫ (s^c_β)² dμ_T ≤ C N^d` (the upper bound of
  `prop:nlbeta`(a) for `I_{n,ββ}`, through `I_{n,aa} ≤ ½∫s_a²dμ^ε_T`, `info_jet_le_integral`).

Reuse: `lamE`, `intS_one`, `integrableOn_lamE_sq` (log-envelope integrals), `lintegral_tail_rpow_le`,
`quorders_moment` (the dyadic moment bound of `prop:quorders`, applied at scale `N` with `n := N^d`).

No `sorry`, no `axiom`.
-/

noncomputable section
set_option autoImplicit false

namespace MLEJets.NlBeta

open MeasureTheory Filter Topology Set Metric GaussianLean

/-! ### The noise frequency -/

/-- The noise frequency `N_n = n^{1/(2β₀)}`. -/
def noiseFreq (β₀ : ℝ) (n : ℕ) : ℝ := (n : ℝ) ^ (1 / (2 * β₀))

/-- `L_n = log N_n`. -/
def Lsc (β₀ : ℝ) (n : ℕ) : ℝ := Real.log (noiseFreq β₀ n)

lemma Lsc_eq {β₀ : ℝ} (n : ℕ) : Lsc β₀ n = Real.log n / (2 * β₀) := by
  unfold Lsc noiseFreq
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h
    simp only [Nat.cast_zero, Real.log_zero, zero_div]
    rcases eq_or_ne (1 / (2 * β₀)) 0 with hx | hx
    · rw [hx, Real.rpow_zero, Real.log_one]
    · rw [Real.zero_rpow hx, Real.log_zero]
  · rw [Real.log_rpow (by exact_mod_cast h)]; ring

/-! ### Centred coordinates -/

section Centre

variable {q : ℕ} (iτ iβ : Fin q) (β₀ : ℝ)

/-- **Centred coordinates** `τ^c = τ − 2(β−β₀)L`, the other coordinates unchanged. -/
def centre (L : ℝ) (u : Fin q → ℝ) : Fin q → ℝ := u - (2 * (u iβ - β₀) * L) • Pi.single iτ 1

/-- The raw coordinates of a centred point: `τ = τ^c + 2(β−β₀)L`. -/
def uncentre (L : ℝ) (u : Fin q → ℝ) : Fin q → ℝ := u + (2 * (u iβ - β₀) * L) • Pi.single iτ 1

variable {iτ iβ}

lemma centre_apply_β (h : iτ ≠ iβ) (L : ℝ) (u : Fin q → ℝ) : centre iτ iβ β₀ L u iβ = u iβ := by
  simp [centre, h.symm]

lemma uncentre_apply_β (h : iτ ≠ iβ) (L : ℝ) (u : Fin q → ℝ) : uncentre iτ iβ β₀ L u iβ = u iβ := by
  simp [uncentre, h.symm]

lemma centre_apply_τ (L : ℝ) (u : Fin q → ℝ) : centre iτ iβ β₀ L u iτ = u iτ - 2 * (u iβ - β₀) * L := by
  simp [centre]

lemma centre_apply_other {a : Fin q} (ha : a ≠ iτ) (L : ℝ) (u : Fin q → ℝ) : centre iτ iβ β₀ L u a = u a := by
  simp [centre, ha]

theorem uncentre_centre (h : iτ ≠ iβ) (L : ℝ) (u : Fin q → ℝ) :
    uncentre iτ iβ β₀ L (centre iτ iβ β₀ L u) = u := by
  rw [uncentre, centre_apply_β β₀ h]; simp [centre]

theorem centre_uncentre (h : iτ ≠ iβ) (L : ℝ) (u : Fin q → ℝ) :
    centre iτ iβ β₀ L (uncentre iτ iβ β₀ L u) = u := by
  rw [centre, uncentre_apply_β β₀ h]; simp [uncentre]

/-- **Change of centring scale**: coordinates centred at `L` and at `L'` differ by the shift
`τ ↦ τ − 2(β−β₀)(L − L')` (the "bounded linear change" between centring at `K'` and at `N_n`, `L − L' = log M`). -/
theorem centre_rescale (L L' : ℝ) (u : Fin q → ℝ) :
    centre iτ iβ β₀ L u = centre iτ iβ β₀ L' u - (2 * (u iβ - β₀) * (L - L')) • Pi.single iτ 1 := by
  ext a; simp only [centre, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- `|τ^c − τ^c_0| ≤ |τ − τ₀| + 2|β − β₀||L|` (at `β₀` the two coordinate systems agree). -/
lemma abs_centre_τ_sub_le (L : ℝ) (u u₀ : Fin q → ℝ) (hu₀ : u₀ iβ = β₀) :
    |centre iτ iβ β₀ L u iτ - centre iτ iβ β₀ L u₀ iτ| ≤ |u iτ - u₀ iτ| + 2 * |u iβ - β₀| * |L| := by
  rw [centre_apply_τ, centre_apply_τ, hu₀]
  have : u iτ - 2 * (u iβ - β₀) * L - (u₀ iτ - 2 * (β₀ - β₀) * L) = (u iτ - u₀ iτ) - 2 * (u iβ - β₀) * L := by ring
  rw [this]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul, abs_two]

/-- The derivative of `uncentre_L`: `v ↦ v + 2v_βL e_τ`. -/
def uncentreCLM (L : ℝ) : (Fin q → ℝ) →L[ℝ] (Fin q → ℝ) :=
  ContinuousLinearMap.id ℝ (Fin q → ℝ) +
    (2 * L) • (ContinuousLinearMap.smulRight (ContinuousLinearMap.proj iβ) (Pi.single iτ 1 : Fin q → ℝ))

lemma uncentreCLM_apply (L : ℝ) (v : Fin q → ℝ) :
    uncentreCLM (iτ := iτ) (iβ := iβ) L v = v + (2 * L * v iβ) • Pi.single iτ 1 := by
  simp [uncentreCLM, smul_smul, mul_comm]

theorem hasFDerivAt_uncentre (L : ℝ) (u : Fin q → ℝ) :
    HasFDerivAt (uncentre iτ iβ β₀ L) (uncentreCLM (iτ := iτ) (iβ := iβ) L) u := by
  have hlin : uncentre iτ iβ β₀ L = fun v => uncentreCLM (iτ := iτ) (iβ := iβ) L v -
      (2 * β₀ * L) • (Pi.single iτ 1 : Fin q → ℝ) := by
    funext v; rw [uncentreCLM_apply]; ext a; simp only [uncentre, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul]; ring
  rw [hlin]
  exact (uncentreCLM L).hasFDerivAt.sub_const _

/-- **The centred scores**: if `ℓ` has derivative `Dℓ` at `uncentre_L u`, then the centred log-density
`ℓ ∘ uncentre_L` has derivative `Dℓ ∘ uncentreCLM_L` at `u`, whose `β`-component is `∂_βℓ + 2L∂_τℓ`. -/
theorem centred_score (h : iτ ≠ iβ) {ℓ : (Fin q → ℝ) → ℝ} {Dℓ : (Fin q → ℝ) →L[ℝ] ℝ} (L : ℝ) (u : Fin q → ℝ)
    (hℓ : HasFDerivAt ℓ Dℓ (uncentre iτ iβ β₀ L u)) :
    HasFDerivAt (fun v => ℓ (uncentre iτ iβ β₀ L v)) (Dℓ.comp (uncentreCLM (iτ := iτ) (iβ := iβ) L)) u ∧
      Dℓ.comp (uncentreCLM (iτ := iτ) (iβ := iβ) L) (Pi.single iβ 1) =
        Dℓ (Pi.single iβ 1) + 2 * L * Dℓ (Pi.single iτ 1) := by
  refine ⟨hℓ.comp u (hasFDerivAt_uncentre β₀ L u), ?_⟩
  rw [ContinuousLinearMap.comp_apply, uncentreCLM_apply]
  simp [map_add, map_smul, Pi.single_apply]

/-- The other centred scores are the raw ones: `∂_a(ℓ ∘ uncentre_L) = ∂_aℓ` for `a ≠ β`. -/
theorem centred_score_ne {Dℓ : (Fin q → ℝ) →L[ℝ] ℝ} (L : ℝ) {a : Fin q} (ha : a ≠ iβ) :
    Dℓ.comp (uncentreCLM (iτ := iτ) (iβ := iβ) L) (Pi.single a 1) = Dℓ (Pi.single a 1) := by
  rw [ContinuousLinearMap.comp_apply, uncentreCLM_apply]
  simp [Pi.single_apply, ha.symm]

/-- With `∂_τ log f = 1` (the log-scale coordinate): `s^c_β = s_β + 2L`. -/
theorem centred_score_β (h : iτ ≠ iβ) {ℓ : (Fin q → ℝ) → ℝ} {Dℓ : (Fin q → ℝ) →L[ℝ] ℝ} (L : ℝ) (u : Fin q → ℝ)
    (hℓ : HasFDerivAt ℓ Dℓ (uncentre iτ iβ β₀ L u)) (hτ : Dℓ (Pi.single iτ 1) = 1) :
    Dℓ.comp (uncentreCLM (iτ := iτ) (iβ := iβ) L) (Pi.single iβ 1) = Dℓ (Pi.single iβ 1) + 2 * L := by
  rw [(centred_score β₀ h L u hℓ).2, hτ, mul_one]

end Centre

/-! ### The logarithmic envelope -/

section Envelope

variable {E : Type*} [NormedAddCommGroup E]

/-- Centring at `MK` instead of `K`: `s + 2log(MK) = (s + 2log K) + 2log M` (`M, K > 0`). -/
lemma centredScore_rescale (s : ℝ) {M K : ℝ} (hM : 0 < M) (hK : 0 < K) :
    s + 2 * Real.log (M * K) = (s + 2 * Real.log K) + 2 * Real.log M := by
  rw [Real.log_mul hM.ne' hK.ne']; ring

/-- `m_β = lamE N⁻¹ = 1 + |log{(1+|ω|)/N}|`. -/
lemma lamE_inv_eq {N : ℝ} (ω : E) : lamE N⁻¹ ω = 1 + |Real.log ((1 + ‖ω‖) / N)| := by
  unfold lamE; rw [inv_mul_eq_div]

/-- **The centred `β`-score has the logarithmic envelope**: if `|s(ω) + 2log(1+|ω|)| ≤ C`, then
`|s(ω) + 2log N| ≤ max(C,2)·(1 + |log{(1+|ω|)/N}|)`. -/
theorem centredScore_env {s : E → ℝ} {C N : ℝ} (hN : 0 < N)
    (hs : ∀ ω, |s ω + 2 * Real.log (1 + ‖ω‖)| ≤ C) (ω : E) :
    |s ω + 2 * Real.log N| ≤ max C 2 * lamE N⁻¹ ω := by
  have h1 : 0 < 1 + ‖ω‖ := by positivity
  have hsplit : s ω + 2 * Real.log N =
      (s ω + 2 * Real.log (1 + ‖ω‖)) - 2 * Real.log (N⁻¹ * (1 + ‖ω‖)) := by
    rw [Real.log_mul (inv_pos.2 hN).ne' h1.ne', Real.log_inv]; ring
  rw [hsplit]
  have hC : 0 ≤ C := (abs_nonneg _).trans (hs ω)
  have hl : 0 ≤ |Real.log (N⁻¹ * (1 + ‖ω‖))| := abs_nonneg _
  calc |(s ω + 2 * Real.log (1 + ‖ω‖)) - 2 * Real.log (N⁻¹ * (1 + ‖ω‖))|
      ≤ |s ω + 2 * Real.log (1 + ‖ω‖)| + |2 * Real.log (N⁻¹ * (1 + ‖ω‖))| := abs_sub _ _
    _ ≤ C + 2 * |Real.log (N⁻¹ * (1 + ‖ω‖))| := by rw [abs_mul, abs_two]; linarith [hs ω]
    _ ≤ max C 2 + max C 2 * |Real.log (N⁻¹ * (1 + ‖ω‖))| := by
        have := le_max_left C 2; have := le_max_right C 2; nlinarith
    _ = max C 2 * lamE N⁻¹ ω := by unfold lamE; ring

/-- `mBeta` of `prop:quorders` at `n := N^d` is the envelope at scale `N`. -/
lemma mBeta_pow_eq {d N : ℝ} (hd : 0 < d) (hN : 0 < N) (ω : E) : MLEJets.Part1Partials.mBeta (N ^ d) d ω = lamE N⁻¹ ω := by
  unfold MLEJets.Part1Partials.mBeta lamE
  rw [← Real.rpow_mul hN.le, mul_neg, mul_one_div_cancel hd.ne', Real.rpow_neg_one, mul_comm]

end Envelope

/-! ### The moment bound `∫ m_β² dμ_T ≤ CN^d` -/

section Moment

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

local notation "dE" => (Module.finrank ℝ E : ℝ)

/-- **`∫ m_β² dμ_T ≤ CN^d`.** `μ_T ≤ C₀μ` (bounded design density) and `μ_T ≤ A(1+|ω|)^{-2β₀}μ` with `A ≤ C_AN^{2β₀}`
(the noise bound), `2β₀ > d ≥ 1`; the constant does not depend on `N ≥ 1`, `μ_T`, `A`. -/
theorem logEnv_sq_moment (hd : 1 ≤ Module.finrank ℝ E) {β₀ C₀ CA : ℝ} (hβ : dE < 2 * β₀) (hC₀ : 0 ≤ C₀)
    (hCA : 0 ≤ CA) :
    ∃ C : ℝ, ∀ (μT : Measure E) (N A : ℝ), 1 ≤ N → A ≤ CA * N ^ (2 * β₀) →
      (∀ S, MeasurableSet S → μT S ≤ ENNReal.ofReal C₀ * μ S) →
      (∀ S, MeasurableSet S → μT S ≤ ∫⁻ ω in S, ENNReal.ofReal (A * (1 + ‖ω‖) ^ (-(2 * β₀))) ∂μ) →
      ∫⁻ ω, ENNReal.ofReal (lamE N⁻¹ ω ^ 2) ∂μT ≤ ENNReal.ofReal (C * N ^ dE) := by
  have hdE : (0 : ℝ) < dE := by exact_mod_cast hd
  haveI : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  set V := μ.real (ball (0 : E) 1)
  set Cm := CA * (dE * V / (2 * β₀ - dE))
  set Clow := C₀ * intSConst μ 1
  refine ⟨Clow + 3 ^ 2 * Cm * ∑' j : ℕ, ((j : ℝ) + 1) ^ 2 * ((2 : ℝ) ^ (dE - 2 * β₀)) ^ j,
    fun μT N A hN hA hlo hhi => ?_⟩
  have hN0 : 0 < N := by linarith
  have hNd : 1 ≤ N ^ dE := Real.one_le_rpow hN hdE.le
  have hroot : (N ^ dE) ^ (1 / dE) = N := by
    rw [← Real.rpow_mul hN0.le, mul_one_div_cancel hdE.ne', Real.rpow_one]
  have hV : 0 ≤ V := measureReal_nonneg
  have hCm : 0 ≤ Cm := mul_nonneg hCA (div_nonneg (mul_nonneg hdE.le hV) (by linarith))
  -- the low frequencies: `∫_{|ω|≤N} m_β² dμ_T ≤ C₀∫_{B(0,N)} m_β² dμ ≤ C₀ C N^d`
  have hint : ∫ ω in closedBall (0 : E) N, lamE N⁻¹ ω ^ 2 ∂μ ≤ intSConst μ 1 * N ^ dE := by
    have h := (intS_one μ hd one_pos (inv_pos.2 hN0) (inv_le_one_of_one_le₀ hN) (S := closedBall (0 : E) N)
      measurableSet_closedBall (by rw [one_div, inv_inv]) (by rw [one_div, inv_inv])).2
    rw [inv_pow, inv_inv] at h
    simpa [Real.rpow_natCast] using h
  have hlow : ∫⁻ ω in {ω : E | ‖ω‖ ≤ (N ^ dE) ^ (1 / dE)},
      ENNReal.ofReal (MLEJets.Part1Partials.mBeta (N ^ dE) dE ω ^ 2) ∂μT ≤ ENNReal.ofReal (Clow * N ^ dE) := by
    have hset : {ω : E | ‖ω‖ ≤ (N ^ dE) ^ (1 / dE)} = closedBall (0 : E) N := by
      rw [hroot]; ext ω; simp
    simp_rw [hset, mBeta_pow_eq hdE hN0]
    have hmeas : Measurable fun ω : E => ENNReal.ofReal (lamE N⁻¹ ω ^ 2) :=
      ENNReal.measurable_ofReal.comp (continuous_lamE_sq (inv_pos.2 hN0)).measurable
    have hle : μT.restrict (closedBall (0 : E) N) ≤ ENNReal.ofReal C₀ • μ.restrict (closedBall (0 : E) N) := by
      refine Measure.le_iff.2 fun S hS => ?_
      rw [Measure.restrict_apply hS, smul_apply, Measure.restrict_apply hS, smul_eq_mul]
      exact hlo _ (hS.inter measurableSet_closedBall)
    calc ∫⁻ ω in closedBall (0 : E) N, ENNReal.ofReal (lamE N⁻¹ ω ^ 2) ∂μT
        ≤ ∫⁻ ω, ENNReal.ofReal (lamE N⁻¹ ω ^ 2) ∂(ENNReal.ofReal C₀ • μ.restrict (closedBall (0 : E) N)) :=
          lintegral_mono' hle le_rfl
      _ = ENNReal.ofReal C₀ * ∫⁻ ω in closedBall (0 : E) N, ENNReal.ofReal (lamE N⁻¹ ω ^ 2) ∂μ :=
          lintegral_smul_measure _ _
      _ = ENNReal.ofReal C₀ * ENNReal.ofReal (∫ ω in closedBall (0 : E) N, lamE N⁻¹ ω ^ 2 ∂μ) := by
          rw [ofReal_integral_eq_lintegral_ofReal (integrableOn_lamE_sq μ (inv_pos.2 hN0) N)
            (Eventually.of_forall fun ω => sq_nonneg _)]
      _ ≤ ENNReal.ofReal C₀ * ENNReal.ofReal (intSConst μ 1 * N ^ dE) := by gcongr
      _ = ENNReal.ofReal (Clow * N ^ dE) := by
          rw [← ENNReal.ofReal_mul hC₀]; congr 1; simp only [Clow]; ring
  -- the high frequencies: `μ_T(|ω| > MN) ≤ C_m M^{d−2β₀}N^d`
  have hmass : ∀ M : ℝ, 1 ≤ M → μT {ω | M * (N ^ dE) ^ (1 / dE) < ‖ω‖} ≤
      ENNReal.ofReal (Cm * M ^ (dE - 2 * β₀) * N ^ dE) := by
    intro M hM
    rw [hroot]
    have hMN : 0 < M * N := by positivity
    refine (hhi _ (measurableSet_lt measurable_const measurable_norm)).trans ?_
    have hA0 : A ≤ max A 0 := le_max_left _ _
    calc ∫⁻ ω in {ω : E | M * N < ‖ω‖}, ENNReal.ofReal (A * (1 + ‖ω‖) ^ (-(2 * β₀))) ∂μ
        ≤ ∫⁻ ω in {ω : E | M * N < ‖ω‖}, ENNReal.ofReal (max A 0) * ENNReal.ofReal ((1 + ‖ω‖) ^ (-(2 * β₀))) ∂μ := by
          refine lintegral_mono fun ω => ?_
          rw [← ENNReal.ofReal_mul (le_max_right _ _)]
          exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hA0 (by positivity))
      _ = ENNReal.ofReal (max A 0) * ∫⁻ ω in {ω : E | M * N < ‖ω‖}, ENNReal.ofReal ((1 + ‖ω‖) ^ (-(2 * β₀))) ∂μ :=
          lintegral_const_mul _ (ENNReal.measurable_ofReal.comp
            ((measurable_const.add measurable_norm).pow_const _))
      _ ≤ ENNReal.ofReal (max A 0) * ENNReal.ofReal (dE * V * ((M * N) ^ (dE - 2 * β₀) / (2 * β₀ - dE))) := by
          gcongr; exact lintegral_tail_rpow_le μ hβ hMN
      _ = ENNReal.ofReal (max A 0 * (dE * V * ((M * N) ^ (dE - 2 * β₀) / (2 * β₀ - dE)))) :=
          (ENNReal.ofReal_mul (le_max_right _ _)).symm
      _ ≤ ENNReal.ofReal (Cm * M ^ (dE - 2 * β₀) * N ^ dE) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hmax : max A 0 ≤ CA * N ^ (2 * β₀) := max_le hA (by positivity)
          have hpos : 0 ≤ dE * V * ((M * N) ^ (dE - 2 * β₀) / (2 * β₀ - dE)) :=
            mul_nonneg (mul_nonneg hdE.le hV) (div_nonneg (by positivity) (by linarith))
          calc max A 0 * (dE * V * ((M * N) ^ (dE - 2 * β₀) / (2 * β₀ - dE)))
              ≤ CA * N ^ (2 * β₀) * (dE * V * ((M * N) ^ (dE - 2 * β₀) / (2 * β₀ - dE))) :=
                mul_le_mul_of_nonneg_right hmax hpos
            _ = Cm * M ^ (dE - 2 * β₀) * (N ^ (2 * β₀) * N ^ (dE - 2 * β₀)) := by
                rw [Real.mul_rpow (by linarith) hN0.le]; simp only [Cm]; ring
            _ = Cm * M ^ (dE - 2 * β₀) * N ^ dE := by
                rw [← Real.rpow_add hN0]; congr 2; ring
  have hmom := MLEJets.Part1Partials.quorders_moment (C := Cm) (Clow := Clow) μT 2 hNd hdE hβ hCm
    (mul_nonneg hC₀ (by
      unfold intSConst
      exact setIntegral_nonneg measurableSet_closedBall fun w _ => by positivity)) hmass hlow
  simp_rw [mBeta_pow_eq hdE hN0] at hmom
  exact hmom

/-- **`I_{n,ββ} ≤ CN_n^d`, integral form** (`prop:nlbeta`(a), upper bound): a centred `β`-score with
`|s(ω) + 2log(1+|ω|)| ≤ C_s` satisfies `∫(s + 2log N)² dμ_T ≤ max(C_s,2)²·CN^d` under the hypotheses of
`logEnv_sq_moment`. -/
theorem centred_score_sq_moment (hd : 1 ≤ Module.finrank ℝ E) {β₀ C₀ CA Cs : ℝ} (hβ : dE < 2 * β₀)
    (hC₀ : 0 ≤ C₀) (hCA : 0 ≤ CA) :
    ∃ C : ℝ, ∀ (s : E → ℝ), (∀ ω, |s ω + 2 * Real.log (1 + ‖ω‖)| ≤ Cs) →
      ∀ (μT : Measure E) (N A : ℝ), 1 ≤ N → A ≤ CA * N ^ (2 * β₀) →
      (∀ S, MeasurableSet S → μT S ≤ ENNReal.ofReal C₀ * μ S) →
      (∀ S, MeasurableSet S → μT S ≤ ∫⁻ ω in S, ENNReal.ofReal (A * (1 + ‖ω‖) ^ (-(2 * β₀))) ∂μ) →
      ∫⁻ ω, ENNReal.ofReal ((s ω + 2 * Real.log N) ^ 2) ∂μT ≤
        ENNReal.ofReal (max Cs 2 ^ 2 * C * N ^ dE) := by
  obtain ⟨C, hC⟩ := logEnv_sq_moment μ hd hβ hC₀ hCA
  refine ⟨C, fun s hs μT N A hN hA hlo hhi => ?_⟩
  have hN0 : 0 < N := by linarith
  have hm := hC μT N A hN hA hlo hhi
  have hpt : ∀ ω, ENNReal.ofReal ((s ω + 2 * Real.log N) ^ 2) ≤
      ENNReal.ofReal (max Cs 2 ^ 2) * ENNReal.ofReal (lamE N⁻¹ ω ^ 2) := fun ω => by
    rw [← ENNReal.ofReal_mul (sq_nonneg _), ← mul_pow]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (centredScore_env hN0 hs ω) 2
  calc ∫⁻ ω, ENNReal.ofReal ((s ω + 2 * Real.log N) ^ 2) ∂μT
      ≤ ∫⁻ ω, ENNReal.ofReal (max Cs 2 ^ 2) * ENNReal.ofReal (lamE N⁻¹ ω ^ 2) ∂μT := lintegral_mono hpt
    _ = ENNReal.ofReal (max Cs 2 ^ 2) * ∫⁻ ω, ENNReal.ofReal (lamE N⁻¹ ω ^ 2) ∂μT :=
        lintegral_const_mul _ (ENNReal.measurable_ofReal.comp
          (continuous_lamE_sq (inv_pos.2 hN0)).measurable)
    _ ≤ ENNReal.ofReal (max Cs 2 ^ 2) * ENNReal.ofReal (C * N ^ dE) := by gcongr
    _ = ENNReal.ofReal (max Cs 2 ^ 2 * C * N ^ dE) := by
        rw [← ENNReal.ofReal_mul (sq_nonneg _), mul_assoc]

end Moment

end MLEJets.NlBeta
