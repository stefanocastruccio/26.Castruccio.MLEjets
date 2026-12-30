import MLEJets.Bridge.P2NoisyCov
import MLEJets.NlMassPaper
import GaussianLean.Traces.NoisyDesignTrace

/-!
# `lem:nlmass` and `prop:nlnoise` on the concrete Part 2 model, with nothing named

Paper: `sections/part2.tex` (`thm:part2`(a)(ii)), supplement `lem:nlmass` (`supp/tool_trace.tex`), `prop:nlnoise`.

On the concrete noisy model `P2CovData` with the paper's conditions on the truth (`P2NlMassHyp`):
locations in a bounded set `D`, `f₀ = f_{ϑ₀,η₀}` positive, even, measurable, with the ratio bound of
`ass:tr-density`(i) and `f₀ ≤ C_f(1+|ω|)^{-2β}`, `2β > d`, and score symbols `s_a = Δₙₐ⁻¹∂_{u_a}f/f₀` with
`|s_a| ≤ C_s(1+|ω|)^{-γ_a}`, `γ_a ≥ 0` (jet coordinates `a ≠ e`):

* `P2CovData.nlMass_of_hyp`: the analytic input `NlMass` holds with `N_n^d = (K_n^{1/(2β)})^d` and
  `menv1 n a = ∫_{|ω|≤N_n}(1+|ω|)^{-γ_a}` (`lem_nlmass_paper` and the trace identity
  `trace_inv_mul_specCov_posneg_eq`);
* `P2CovData.Nd_div_K_tendsto`: `N_n^d/K_n → 0` when `K_n → ∞` (`2β > d`);
* **`P2CovData.nlnoise_paper`**: `prop:nlnoise` (`thm:part2`(a)(ii)) on the concrete model with no named input:
  `I_{n,εε}/(K_n/(2σ⁴)) → 1` and the cross bounds.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton Metric Module
open MLEJets.NlMass
open scoped ENNReal

namespace P2CovData

variable {q r d : ℕ} (C : P2CovData q r d)

/-- **The paper's conditions for `lem:nlmass` on the concrete model** (`ass:tr-density`(i), the decay of `f₀`, the
score-symbol envelopes `|s_a| ≤ C_s w_{γ_a}`). -/
structure P2NlMassHyp where
  D : Set (EuclideanSpace ℝ (Fin d))
  D_bdd : Bornology.IsBounded D
  x_mem : ∀ n s, C.x n s ∈ D
  f0 : EuclideanSpace ℝ (Fin d) → ℝ
  F_zero : ∀ n, C.F n 0 C.η0 = f0
  f0_pos : ∀ ω, 0 < f0 ω
  f0_even : ∀ ω, f0 (-ω) = f0 ω
  f0_meas : Measurable f0
  CF : ℝ
  M : ℝ
  CF_nonneg : 0 ≤ CF
  ratio : ∀ ω ζ, f0 ω ≤ CF * (1 + ‖ζ‖) ^ M * f0 (ω - ζ)
  β : ℝ
  Cf : ℝ
  decay : ∀ ω, f0 ω ≤ Cf * (1 + ‖ω‖) ^ (-(2 * β))
  dim_lt : (finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) < 2 * β
  γ : Fin q → ℝ
  γ_nonneg : ∀ a, 0 ≤ γ a
  Cs : ℝ
  Cs_nonneg : 0 ≤ Cs
  dF_meas' : ∀ n a, Measurable (C.dF n C.η0 a)
  symb : ∀ n a, a ≠ C.e → ∀ ω, |C.dF n C.η0 a ω| ≤ C.Δ n a * (Cs * (1 + ‖ω‖) ^ (-γ a)) * f0 ω

variable {C}

/-- `N_n^d = (K_n^{1/(2β)})^d`. -/
def P2NlMassHyp.Nd (H : C.P2NlMassHyp) (n : ℕ) : ℝ :=
  (((C.K n : ℕ) : ℝ) ^ (2 * H.β)⁻¹) ^ finrank ℝ (EuclideanSpace ℝ (Fin d))

/-- `menv1 n a = ∫_{|ω|≤N_n}(1+|ω|)^{-γ_a}`. -/
def P2NlMassHyp.menv1 (H : C.P2NlMassHyp) (n : ℕ) (a : Fin q) : ℝ :=
  (∫⁻ ω in closedBall (0 : EuclideanSpace ℝ (Fin d)) (((C.K n : ℕ) : ℝ) ^ (2 * H.β)⁻¹),
    ENNReal.ofReal ((1 + ‖ω‖) ^ (-H.γ a))).toReal

lemma P2NlMassHyp.menv1_nonneg (H : C.P2NlMassHyp) (n : ℕ) (a : Fin q) : 0 ≤ H.menv1 n a := ENNReal.toReal_nonneg

lemma P2NlMassHyp.ball_ne_top (H : C.P2NlMassHyp) (n : ℕ) (a : Fin q) :
    (∫⁻ ω in closedBall (0 : EuclideanSpace ℝ (Fin d)) (((C.K n : ℕ) : ℝ) ^ (2 * H.β)⁻¹),
      ENNReal.ofReal ((1 + ‖ω‖) ^ (-H.γ a))) ≠ ∞ := by
  refine ne_top_of_le_ne_top (measure_closedBall_lt_top (μ := volume) (x := (0 : EuclideanSpace ℝ (Fin d)))
    (r := ((C.K n : ℕ) : ℝ) ^ (2 * H.β)⁻¹)).ne ?_
  calc _ ≤ ∫⁻ _ in closedBall (0 : EuclideanSpace ℝ (Fin d)) (((C.K n : ℕ) : ℝ) ^ (2 * H.β)⁻¹), (1 : ℝ≥0∞) :=
        lintegral_mono fun ω => by
          rw [← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (Real.rpow_le_one_of_one_le_of_nonpos (by
            have := norm_nonneg ω; linarith) (by linarith [H.γ_nonneg a]))
    _ = _ := by rw [lintegral_one, Measure.restrict_apply_univ]

variable [Nontrivial (EuclideanSpace ℝ (Fin d))]

/-- **`lem:nlmass` on the concrete model**: the named input `NlMass` of `nlnoise` holds under the paper's
conditions, with `N_n^d = (K_n^{1/(2β)})^d` and `menv1 n a = ∫_{|ω|≤N_n}(1+|ω|)^{-γ_a}`. -/
theorem nlMass_of_hyp (H : C.P2NlMassHyp) (hK : ∀ᶠ n in atTop, 1 ≤ C.K n) :
    ∃ Cc : ℝ, 0 ≤ Cc ∧ C.NlMass H.Nd H.menv1 Cc := by
  have hfi : Integrable H.f0 := H.F_zero 0 ▸ C.F_int 0 0 C.η0
  obtain ⟨C0, hC0, hL⟩ := lem_nlmass_paper H.D_bdd H.CF H.M H.CF_nonneg (Cf := H.Cf) C.σ0sq_pos H.dim_lt
  set d' := finrank ℝ (EuclideanSpace ℝ (Fin d))
  set vB := volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1)
  have hvB : 0 ≤ vB := ENNReal.toReal_nonneg
  have hβ0 : 0 < H.β := by have : (0 : ℝ) ≤ d' := Nat.cast_nonneg _; linarith [H.dim_lt]
  have hK0 : ∀ γ : ℝ, 0 ≤ γ → 0 ≤ nlmassK d' vB H.β γ := fun γ hγ => by
    unfold nlmassK
    have : 0 < 2 * H.β + γ - d' := by linarith [H.dim_lt]
    have : 0 ≤ (2 : ℝ) ^ γ / vB := div_nonneg (by positivity) hvB
    positivity
  set Cc := C0 * (nlmassK d' vB H.β 0 * vB + ∑ a, H.Cs * nlmassK d' vB H.β (H.γ a)) with hCc
  have hterm : ∀ a, 0 ≤ H.Cs * nlmassK d' vB H.β (H.γ a) := fun a =>
    mul_nonneg H.Cs_nonneg (hK0 _ (H.γ_nonneg a))
  have hsum0 : 0 ≤ ∑ a, H.Cs * nlmassK d' vB H.β (H.γ a) := Finset.sum_nonneg fun a _ => hterm a
  have hK00 := mul_nonneg (hK0 0 le_rfl) hvB
  refine ⟨Cc, mul_nonneg hC0 (add_nonneg hK00 hsum0), ?_, ?_, ?_⟩
  · -- mass
    filter_upwards [hK] with n hn
    obtain ⟨-, h2, -⟩ := hL H.f0 H.f0_pos H.f0_even H.f0_meas hfi H.ratio H.decay (C.x n) (H.x_mem n) hn
    have hNd : 0 ≤ H.Nd n := by unfold P2NlMassHyp.Nd; positivity
    rw [Sig_zero, Sf, H.F_zero n]
    refine h2.trans ?_
    show C0 * nlmassK d' vB H.β 0 * vB * H.Nd n ≤ Cc * H.Nd n
    refine mul_le_mul_of_nonneg_right ?_ hNd
    rw [hCc, mul_assoc]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hsum0) hC0
  · -- integrability of `∂f`
    intro n a ha
    refine Integrable.mono' (hfi.const_mul (C.Δ n a * H.Cs)) (C.dF_meas n C.η0 a)
      (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs]
    refine (H.symb n a ha ω).trans ?_
    have hw : (1 + ‖ω‖) ^ (-H.γ a) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by
      have := norm_nonneg ω; linarith) (by linarith [H.γ_nonneg a])
    have hw0 : 0 ≤ (1 + ‖ω‖) ^ (-H.γ a) := by positivity
    have := C.Δ_pos n a
    have := H.f0_pos ω
    calc C.Δ n a * (H.Cs * (1 + ‖ω‖) ^ (-H.γ a)) * H.f0 ω ≤ C.Δ n a * (H.Cs * 1) * H.f0 ω := by
          gcongr; exact H.Cs_nonneg
      _ = C.Δ n a * H.Cs * H.f0 ω := by ring
  · -- the split traces
    intro a ha
    filter_upwards [hK] with n hn
    obtain ⟨-, -, h3⟩ := hL H.f0 H.f0_pos H.f0_even H.f0_meas hfi H.ratio H.decay (C.x n) (H.x_mem n) hn
    have hΔ := C.Δ_pos n a
    set s : EuclideanSpace ℝ (Fin d) → ℝ := fun ω => (C.Δ n a)⁻¹ * C.dF n C.η0 a ω / H.f0 ω with hs
    have hsm : Measurable s := ((H.dF_meas' n a).const_mul _).div H.f0_meas
    have hsb : ∀ ω, |s ω| ≤ H.Cs * (1 + ‖ω‖) ^ (-H.γ a) := fun ω => by
      have hf := H.f0_pos ω
      rw [hs, abs_div, abs_mul, abs_of_pos (inv_pos.2 hΔ), abs_of_pos hf, div_le_iff₀ hf,
        inv_mul_le_iff₀ hΔ, ← mul_assoc]
      exact H.symb n a ha ω
    have hint : Integrable (fun ω => (C.Δ n a)⁻¹ * C.dF n C.η0 a ω) := by
      refine Integrable.const_mul ?_ _
      refine Integrable.mono' (hfi.const_mul (C.Δ n a * H.Cs)) (C.dF_meas n C.η0 a)
        (Eventually.of_forall fun ω => ?_)
      rw [Real.norm_eq_abs]
      refine (H.symb n a ha ω).trans ?_
      have hw : (1 + ‖ω‖) ^ (-H.γ a) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by
        have := norm_nonneg ω; linarith) (by linarith [H.γ_nonneg a])
      have := H.f0_pos ω
      calc C.Δ n a * (H.Cs * (1 + ‖ω‖) ^ (-H.γ a)) * H.f0 ω ≤ C.Δ n a * (H.Cs * 1) * H.f0 ω := by
            gcongr; exact H.Cs_nonneg
        _ = C.Δ n a * H.Cs * H.f0 ω := by ring
    have htr := trace_inv_mul_specCov_posneg_eq (μ := volume) (C.x n) H.f0_pos hfi H.f0_meas C.σ0sq_pos hint hsm
      (fun ω => by rw [hs]; have := (H.f0_pos ω).ne'; field_simp)
    have hP : C.dSigP n a = specCov volume (C.x n) (fun ω => max ((C.Δ n a)⁻¹ * C.dF n C.η0 a ω) 0) := by
      unfold dSigP; congr 1; funext ω
      rw [mul_max_of_nonneg _ _ (inv_nonneg.2 hΔ.le), mul_zero]
    have hM : C.dSigM n a = specCov volume (C.x n) (fun ω => max (-((C.Δ n a)⁻¹ * C.dF n C.η0 a ω)) 0) := by
      unfold dSigM; congr 1; funext ω
      rw [mul_max_of_nonneg _ _ (inv_nonneg.2 hΔ.le), mul_zero, mul_neg]
    rw [Sig_zero, Sf, H.F_zero n, hP, hM, htr]
    have hb := h3 s hsm (H.γ_nonneg a) H.Cs_nonneg hsb
    have hfin := H.ball_ne_top n a
    have hle := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) hb
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg hC0 H.Cs_nonneg)
      (hK0 _ (H.γ_nonneg a)))] at hle
    refine hle.trans ?_
    show C0 * H.Cs * nlmassK d' vB H.β (H.γ a) * H.menv1 n a ≤ Cc * H.menv1 n a
    refine mul_le_mul_of_nonneg_right ?_ (H.menv1_nonneg n a)
    rw [hCc, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hC0
    exact (Finset.single_le_sum (fun b _ => hterm b) (Finset.mem_univ a)).trans (le_add_of_nonneg_left hK00)

/-- **`N_n^d/K_n → 0`** when `K_n → ∞` (`2β > d`). -/
theorem P2NlMassHyp.Nd_div_K_tendsto (H : C.P2NlMassHyp) (hK : Tendsto (fun n => ((C.K n : ℕ) : ℝ)) atTop atTop) :
    Tendsto (fun n => H.Nd n / C.K n) atTop (𝓝 0) := by
  set d' := finrank ℝ (EuclideanSpace ℝ (Fin d))
  have hβ0 : 0 < H.β := by have : (0 : ℝ) ≤ d' := Nat.cast_nonneg _; linarith [H.dim_lt]
  have hy : 0 < 1 - (2 * H.β)⁻¹ * d' := by
    have h2 : (2 * H.β)⁻¹ * d' < 1 := by
      rw [inv_mul_lt_iff₀ (by linarith), mul_one]; exact H.dim_lt
    linarith
  have h := (tendsto_rpow_neg_atTop hy).comp hK
  refine h.congr' ((hK.eventually_ge_atTop 1).mono fun n hn => ?_)
  have hx : (0 : ℝ) < C.K n := by linarith
  simp only [Function.comp_apply, P2NlMassHyp.Nd]
  rw [← Real.rpow_mul_natCast hx.le, neg_sub, Real.rpow_sub hx, Real.rpow_one]

/-- **`prop:nlnoise` (`thm:part2`(a)(ii)) on the concrete model with measurement error, with nothing named**:
under the paper's conditions (`P2NlMassHyp`) and `K_n → ∞`, there is `C` with
(i) `I_{n,εε}/(K_n/(2σ⁴)) → 1`: the noise variance is learned as if the errors were observed;
(ii) `|I_{n,aε}| ≤ (C/(2σ²))∫_{|ω|≤N_n}(1+|ω|)^{-γ_a}` eventually, for every jet coordinate `a`;
(iii) if `I_{n,aa} ≥ c·menv2 n` then the normalized cross entry is at most `C c^{-1/2}(menv1²/(menv2 K_n))^{1/2}`,
and it tends to `0` when `menv1²/(menv2K_n) → 0` (the noise variance and the jet decouple). -/
theorem nlnoise_paper (A : P2Atoms q r C.K) (H : C.P2NlMassHyp)
    (hK : Tendsto (fun n => ((C.K n : ℕ) : ℝ)) atTop atTop) :
    let M := C.toModel A
    let s := C.σ0sq
    let e := C.e
    ∃ Cc : ℝ, 0 ≤ Cc ∧
    Tendsto (fun n => M.Info n 0 M.η0 e e / ((M.N n : ℝ) / (2 * s ^ 2))) atTop (𝓝 1) ∧
    (∀ a, a ≠ e → ∀ᶠ n in atTop, |M.Info n 0 M.η0 a e| ≤ Cc / (2 * s) * H.menv1 n a) ∧
    (∀ a, a ≠ e → ∀ (menv2 : ℕ → ℝ) (c : ℝ), 0 < c → (∀ᶠ n in atTop, 0 < menv2 n) →
      (∀ᶠ n in atTop, c * menv2 n ≤ M.Info n 0 M.η0 a a) →
      (∀ᶠ n in atTop, |M.Info n 0 M.η0 a e / Real.sqrt (M.Info n 0 M.η0 a a * M.Info n 0 M.η0 e e)| ≤
        |Cc| / Real.sqrt c * Real.sqrt (H.menv1 n a ^ 2 / (menv2 n * M.N n))) ∧
      (Tendsto (fun n => H.menv1 n a ^ 2 / (menv2 n * M.N n)) atTop (𝓝 0) →
        Tendsto (fun n => M.Info n 0 M.η0 a e / Real.sqrt (M.Info n 0 M.η0 a a * M.Info n 0 M.η0 e e))
          atTop (𝓝 0))) := by
  intro M s e
  have hK1 : ∀ᶠ n in atTop, 1 ≤ C.K n :=
    (hK.eventually_ge_atTop 1).mono fun n hn => by exact_mod_cast hn
  obtain ⟨Cc, hCc, hN⟩ := nlMass_of_hyp H hK1
  have hpos : ∀ᶠ n in atTop, 0 < C.K n := hK1.mono fun n hn => hn
  obtain ⟨-, h2, h3, h4⟩ := C.nlnoise A hN hpos H.menv1_nonneg
  have hND := H.Nd_div_K_tendsto hK
  exact ⟨Cc, hCc, h2 hND, h3, fun a ha menv2 c hc hm2 hI => h4 a ha menv2 c hc hm2 hI hND⟩

end P2CovData

end MLEJets.Bridge
