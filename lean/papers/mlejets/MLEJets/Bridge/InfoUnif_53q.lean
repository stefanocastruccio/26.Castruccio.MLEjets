import Mathlib
import MLEJets.Bridge.CorQuadBFamily_53i
import MLEJets.Bridge.StratInfoReindex_53i

/-!
# `cor:quad`(b): the information bounds with a constant uniform over designs

Paper: `supp/part1.tex` l.867, `cor:quad`(b): "`(I_n)_{jj} ≤ Cn^{1-2γ_j/d}` for every design", with `C` depending on
the model and `D` only (`gd-cor:rates`(b)).

* `Iθ_diag_le_Jm_unif_53q`: the Bessel bound `I_{n,aa} ≤ CJ_{n,a}` (`P1ScoreFamily.Iθ_diag_le_Jm`) with `∃ C`
  **before** `∀ design`: the constant of the proof (`C_ℓ²·max(C₀, |B₁|⁻¹)/2 + 1`, `C₀` from `gdhs_d_paper`)
  depends only on `P`, `d` and `D`.
* `info_upper_unif_53q`: `∃ C, ∀ design ⊆ D, ∀ n, 1 ≤ K_n → (I_n)_{aa} ≤ C K_n^{1-2γ_a/d}` (`γ_a < d/2`).
* `designInfo_upper_unif_53q`: the same for a single finite design (`designInfo_53i`).

No `sorry`, no new axiom.
-/

set_option autoImplicit false

namespace MLEJets.Bridge.P1ScoreFamily.UnifR53q

open MeasureTheory Filter Topology Set Real Matrix GaussianLean GaussianLean.Skeleton.LK Metric
open MLEJets.Bridge

set_option linter.unusedSectionVars false

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

variable (P : P1ScoreFamily q N d)

/-- **The Bessel bound with a uniform constant** (`P1ScoreFamily.Iθ_diag_le_Jm` with `∃ C` before the design):
`I_{n,aa} ≤ CJ_{n,a}` for every design of `K_n ≥ 1` distinct points of the bounded set `D`, `C = C(P, d, D)`. -/
theorem Iθ_diag_le_Jm_unif_53q (hd : 0 < d) {D : Set E} (hD : Bornology.IsBounded D) :
    ∃ C : ℝ, 0 < C ∧ ∀ (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → E) (hx : ∀ n, Function.Injective (x n)),
      (∀ n j, x n j ∈ D) → ∀ n, 1 ≤ K n → ∀ a, P.Iθ K x hx n a a ≤ C * P.Jm K n a := by
  have : NeZero d := ⟨hd.ne'⟩
  set f : E → ℝ := fun ω => Real.exp (P.ℓ P.θ0 P.η0 ω) with hf
  have hCF : 0 ≤ P.C0 / P.c0 := div_nonneg P.C0_pos.le P.c0_pos.le
  obtain ⟨C₀, -, hmain⟩ := Gdhs.gdhs_d_paper (d := d) hD (P.C0 / P.c0) P.s hCF
  have hfm : Measurable f := Real.measurable_exp.comp (P.meas _ _)
  have hfi : Integrable f := P.integrable_exp _ _
  set Mx : ENNReal := max (ENNReal.ofReal C₀) (volume (ball (0 : Freq d) 1))⁻¹ with hMx
  have hMx : Mx ≠ ⊤ := (max_lt ENNReal.ofReal_lt_top
    (ENNReal.inv_lt_top.2 (measure_ball_pos _ _ one_pos))).ne
  refine ⟨P.Cℓ ^ 2 * Mx.toReal / 2 + 1, by positivity, fun K x hx hxD n hn a => ?_⟩
  obtain ⟨h1, -, -, -⟩ := hmain f (fun _ => exp_pos _) (fun ω => by simp only [hf]; rw [P.even]) hfm hfi
    (fun ω ζ => P.f0_ratio ω ζ) (x n) (hx n) (hxD n) hn
  set ψ : ℝ → ℝ := fun t => (1 + max t 0) ^ (-P.γ a) with hψ
  have hγ := P.γ_nonneg a
  have hψanti : Antitone ψ := fun s t hst => Real.rpow_le_rpow_of_nonpos (by positivity)
    (by have := max_le_max_right 0 hst; linarith) (by linarith)
  have hψ0 : ∀ t, 0 ≤ ψ t := fun t => by positivity
  have hanti : Antitone fun t => ENNReal.ofReal (ψ t ^ 2) := fun s t hst =>
    ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (hψ0 t) (hψanti hst) 2)
  have hb := h1 _ hanti
  rw [finrank_euclideanSpace_fin] at hb
  have hψm : ∀ ω : E, ψ ‖ω‖ = P.m a ω := fun ω => by
    simp only [ψ, m, wN, abs_norm, max_eq_left (norm_nonneg ω)]
  have hmm : Measurable fun ω : E => P.m a ω ^ 2 := by
    simp_rw [← hψm]; exact ((hψanti.measurable).comp measurable_norm).pow_const 2
  have hint : IntegrableOn (fun ω => P.m a ω ^ 2) (ball (0 : E) ((K n : ℝ) ^ ((d : ℝ)⁻¹))) volume := by
    refine Measure.integrableOn_of_bounded (M := 1) measure_ball_lt_top.ne hmm.aestronglyMeasurable
      (Eventually.of_forall fun ω => ?_)
    rw [← hψm, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_one₀ (hψ0 _) (Real.rpow_le_one_of_one_le_of_nonpos
      (by linarith [le_max_right ‖ω‖ 0]) (by linarith))
  have hJ0 : 0 ≤ P.Jm K n a := setIntegral_nonneg measurableSet_ball fun ω _ => sq_nonneg _
  have hJ : ∫⁻ ω in ball (0 : E) ((K n : ℝ) ^ ((d : ℝ)⁻¹)), ENNReal.ofReal (ψ ‖ω‖ ^ 2) =
      ENNReal.ofReal (P.Jm K n a) := by
    rw [Jm, ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun ω => sq_nonneg _)]
    simp_rw [hψm]
  rw [hJ] at hb
  -- the Bessel inequality `I_aa ≤ ½∫s_a²dμ_T`
  set g : E → ℝ := gramDens volume (x n) f with hg
  have hg0 : ∀ ω, 0 ≤ g ω := gramDens_nonneg (x n) (fun _ => (exp_pos _).le) hfi
  have hgm : Measurable g := measurable_gramDens (x n) hfm
  have hsc : ∀ ω, P.sc a ω ^ 2 ≤ P.Cℓ ^ 2 * ψ ‖ω‖ ^ 2 := fun ω => by
    have h := P.sc_abs_le a ω
    rw [← sq_abs, ← mul_pow]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    rw [hψm]; exact h
  have hssf : Integrable fun ω => P.sc a ω ^ 2 * f ω := by
    refine (hfi.const_mul (P.Cℓ ^ 2)).mono' (((P.sc_meas a).pow_const 2).mul hfm).aestronglyMeasurable
      (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (exp_pos _).le)]
    refine mul_le_mul_of_nonneg_right ((hsc ω).trans ?_) (exp_pos _).le
    refine mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (hψ0 _) (Real.rpow_le_one_of_one_le_of_nonpos
      (by linarith [le_max_right ‖ω‖ 0]) (by linarith)))
  have hI := info_le_half_integral_gramDens (μ := volume) (x n) (f := f) (s := P.sc a)
    (fun _ => (exp_pos _).le) hfi (P.integrable_sc_mul a) hssf
  have hIeq : P.Iθ K x hx n a a = (1 / 2 : ℝ) * ((specCov volume (x n) f)⁻¹ *
      specCov volume (x n) (fun ω => P.sc a ω * f ω) * (specCov volume (x n) f)⁻¹ *
      specCov volume (x n) (fun ω => P.sc a ω * f ω)).trace := by
    rw [P.Iθ_eq]; ring
  -- `∫s_a²dμ_T ≤ C_ℓ²M_x J`
  have hlint : ∫⁻ ω, ENNReal.ofReal (P.sc a ω ^ 2 * g ω) ≤
      ENNReal.ofReal (P.Cℓ ^ 2) * (Mx * ENNReal.ofReal (P.Jm K n a)) := by
    calc ∫⁻ ω, ENNReal.ofReal (P.sc a ω ^ 2 * g ω)
        ≤ ∫⁻ ω, ENNReal.ofReal (P.Cℓ ^ 2) * (ENNReal.ofReal (g ω) * ENNReal.ofReal (ψ ‖ω‖ ^ 2)) := by
          refine lintegral_mono fun ω => ?_
          rw [← ENNReal.ofReal_mul (hg0 ω), ← ENNReal.ofReal_mul (sq_nonneg _)]
          refine ENNReal.ofReal_le_ofReal ?_
          nlinarith [hsc ω, hg0 ω]
      _ = ENNReal.ofReal (P.Cℓ ^ 2) * ∫⁻ ω, ENNReal.ofReal (ψ ‖ω‖ ^ 2)
            ∂(volume.withDensity fun ω => ENNReal.ofReal (g ω)) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_withDensity_eq_lintegral_mul (μ := volume) (f := fun ω => ENNReal.ofReal (g ω))
              (ENNReal.measurable_ofReal.comp hgm) (g := fun ω => ENNReal.ofReal (ψ ‖ω‖ ^ 2))
              (ENNReal.measurable_ofReal.comp ((hψanti.measurable.comp measurable_norm).pow_const 2))]
          rfl
      _ ≤ _ := by gcongr
  have hint2 : ∫ ω, P.sc a ω ^ 2 * g ω ≤ P.Cℓ ^ 2 * Mx.toReal * P.Jm K n a := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun ω => mul_nonneg (sq_nonneg _) (hg0 ω))
      ((((P.sc_meas a).pow_const 2).mul hgm).aestronglyMeasurable)]
    refine (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top hMx ENNReal.ofReal_ne_top)) hlint).trans (le_of_eq ?_)
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _),
      ENNReal.toReal_ofReal hJ0]
    ring
  rw [hIeq]
  refine hI.trans ?_
  have hM0 : 0 ≤ Mx.toReal := ENNReal.toReal_nonneg
  nlinarith [hint2, hJ0, mul_nonneg (sq_nonneg P.Cℓ) hM0]


/-- **`(I_n)_{aa} ≤ C K_n^{1-2γ_a/d}` for every design, `C` uniform** (`γ_a < d/2`; `C = C(P, d, D)`). -/
theorem info_upper_unif_53q (hd : 0 < d) {D : Set E} (hDb : Bornology.IsBounded D) (a : Fin q)
    (hγ : P.γ a < d / 2) :
    ∃ C, ∀ (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → E) (hx : ∀ n, Function.Injective (x n)), (∀ n j, x n j ∈ D) →
      ∀ n, 1 ≤ K n → P.Iθ K x hx n a a ≤ C * (K n : ℝ) ^ (1 - 2 * P.γ a / d) := by
  obtain ⟨CI, hCI, hIle⟩ := Iθ_diag_le_Jm_unif_53q P hd hDb
  obtain ⟨CJ, hCJ⟩ := MLEJets.StratInfoR53i.Jm_le_53i P hd a (P.γ_nonneg a) hγ
  refine ⟨CI * max CJ 0, fun K x hx hxD n hn => ?_⟩
  have hK0 : (0 : ℝ) < (K n : ℝ) := by exact_mod_cast hn
  have h3 : P.Jm K n a ≤ max CJ 0 * (K n : ℝ) ^ (1 - 2 * P.γ a / d) :=
    (hCJ K n hn).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  calc P.Iθ K x hx n a a ≤ CI * P.Jm K n a := hIle K x hx hxD n hn a
    _ ≤ CI * (max CJ 0 * (K n : ℝ) ^ (1 - 2 * P.γ a / d)) := mul_le_mul_of_nonneg_left h3 hCI.le
    _ = _ := by ring

/-- The uniform bound for a single finite design `y` of `k ≥ 1` distinct points of `D`. -/
theorem designInfo_upper_unif_53q (hd : 0 < d) {D : Set E} (hDb : Bornology.IsBounded D) (a : Fin q)
    (hγ : P.γ a < d / 2) :
    ∃ C, ∀ (k : ℕ) (y : Fin k → E) (hy : Function.Injective y), (∀ j, y j ∈ D) → 1 ≤ k →
      MLEJets.StratInfoR53i.designInfo_53i P y hy a a ≤ C * (k : ℝ) ^ (1 - 2 * P.γ a / d) := by
  obtain ⟨C, hC⟩ := info_upper_unif_53q P hd hDb a hγ
  exact ⟨C, fun k y hy hyD hk => hC (fun _ => k) (fun _ => y) (fun _ => hy) (fun _ => hyD) 0 hk⟩

end MLEJets.Bridge.P1ScoreFamily.UnifR53q
