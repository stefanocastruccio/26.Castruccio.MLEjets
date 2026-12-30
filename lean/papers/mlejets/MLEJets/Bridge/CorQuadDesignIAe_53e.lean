import Mathlib
import MLEJets.Bridge.CorQuadDesignI_53e
import MLEJets.Bridge.DesignIRandom_53e

/-!
# `cor:quad`(a) on design (I) with the information of the parametric family, almost surely

`cor_quad_a_designI_53e` with the information input `hΓ` discharged: the efficient informations are those of the
paper's family (`P1ScoreFamily`, `cor:verify`(a) = `thm:gdlan`(a) for `τ` and one boundary coordinate) on the
**random** design `T_n = {t₁, …, t_n}`, which almost surely consists of distinct points of `D` and satisfies
`ass:design` (`DesignIRandom_53e`). The paper's `σ₁ = ẽ₁` is the hypothesis `hσe`.

* `gdlanGamma_one_53e`: for one boundary coordinate, `Γ = I₂`;
* `hGamma_of_conv_53e`: `ΔₙIₙΔₙ → Γ` in the `gdlanDelta` norming gives the hypotheses `hδ`, `hΓ`, `hδ0`, `hδ1` of
  `cor_quad_a_designI_53e` (with the positive version `gdlanDeltaPos`);
* **`cor_quad_a_designI_ae_53e`**: the limit of the quadrature estimator, and, for almost every design,
  `I^eff_n(τ)V_τ ∼ (2π)^d/(|D̄| eff χ |B₁|)·n/N^d` and `I^eff_n(θ₁)V₁ → 1/(a eff χ)` with
  `I^eff_n(a) = 1/(I_n⁻¹)_{aa}` and `I_n` the Fisher information of the family `P` on the design `T_n`.

No `sorry`, no new axiom.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Real Metric Matrix WithLp Asymptotics Set
open scoped Topology ComplexConjugate NNReal

namespace MLEJets.QuadCoupR53e

open GaussianLean GaussianLean.ContPathR52s GaussianLean.ContPathR52x MLEJets.ContPathBridgeR52y
open MLEJets.ContPathBridgeR52s MLEJets.ContPathBridgeR52x MLEJets.ContPathBridgeR53b MLEJets.PolarR53e

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- For one boundary coordinate, `Γ = diag(1, 𝒜₁₁/𝒜₁₁) = I₂` (indices through `finSuccEquiv`). -/
lemma gdlanGamma_one_53e {A : Matrix (Fin 1) (Fin 1) ℝ} (hA : 0 < A 0 0) (a b : Fin 2) :
    gdlanGamma A (finSuccEquiv 1 a) (finSuccEquiv 1 b) = (1 : Matrix (Fin 2) (Fin 2) ℝ) a b := by
  have h1 : finSuccEquiv 1 1 = some 0 := finSuccEquiv_succ (0 : Fin 1)
  fin_cases a <;> fin_cases b <;>
    simp [h1, gdlanGamma, Real.sqrt_mul_self hA.le, hA.ne']

/-- **The information inputs from `ΔₙIₙΔₙ → Γ`** (`cor:verify`(a)) in the paper's norming. -/
theorem hGamma_of_conv_53e {cD κ : ℝ} (hcD : 0 < cD) {A : Matrix (Fin 1) (Fin 1) ℝ} (hA : 0 < A 0 0)
    (hκ : cD * A 0 0 / 2 = κ) {I : ℕ → Matrix (Fin 2) (Fin 2) ℝ}
    (hconv : ∀ a b : Fin 2, Tendsto (fun n => gdlanDelta cD A n (finSuccEquiv 1 a) * I n a b *
      gdlanDelta cD A n (finSuccEquiv 1 b)) atTop (𝓝 (gdlanGamma A (finSuccEquiv 1 a) (finSuccEquiv 1 b)))) :
    let δ : ℕ → Fin 2 → ℝ := fun n a => gdlanDeltaPos cD A n (finSuccEquiv 1 a)
    (∀ n a, 0 < δ n a) ∧ Tendsto (fun n => diagonal (δ n) * I n * diagonal (δ n)) atTop (𝓝 1) ∧
      (∀ᶠ n : ℕ in atTop, δ n 0 ^ 2 = ((n : ℝ) / 2)⁻¹) ∧
      (∀ᶠ n : ℕ in atTop, δ n 1 ^ 2 = (κ * Real.log n)⁻¹) := by
  intro δ
  have hAd : ∀ j, 0 < A j j := fun j => by fin_cases j; exact hA
  have hev := gdlanDeltaPos_eventually cD A
  refine ⟨fun n a => gdlanDeltaPos_pos hcD hAd n _, ?_, ?_, ?_⟩
  · refine tendsto_pi_nhds.2 fun a => tendsto_pi_nhds.2 fun b => ?_
    have h := hconv a b
    rw [gdlanGamma_one_53e hA a b] at h
    refine h.congr' (hev.mono fun n hn => ?_)
    simp only [δ, diagonal_mul, mul_diagonal, hn]
  · filter_upwards [hev, eventually_ge_atTop 1] with n hn hn1
    have h0 : (0 : ℝ) ≤ 2 / n := by positivity
    simp only [δ, hn, finSuccEquiv_zero, gdlanDelta]
    rw [Real.sq_sqrt h0, inv_div]
  · filter_upwards [hev, eventually_ge_atTop 1] with n hn hn1
    have hl : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn1)
    have hx : 0 ≤ cD * A 0 0 / 2 * Real.log n := by positivity
    simp only [δ, hn, show (1 : Fin 2) = Fin.succ 0 from rfl, finSuccEquiv_succ, gdlanDelta]
    rw [div_pow, one_pow, Real.sq_sqrt hx, hκ, one_div]

/-- **`cor:quad`(a), design (I), with the Fisher information of the family, almost surely in the design.** -/
theorem cor_quad_a_designI_ae_53e {f χ : E → ℝ} {b e : Fin 2 → E → ℝ} {μ : Fin 2 → ℝ} {β : ℝ}
    {γ : Fin 2 → ℝ} {γR L K₀ : ℝ} [IsFiniteMeasure (specMeasure_52s f)]
    (HC : Microergodic.AssC b e β γ γR) (HAB : Microergodic.AssAB f b μ β γR) (hd : 0 < d)
    (hβd : (d : ℝ) < 2 * β) (hγ0 : γ 0 = 0) (hγ1 : γ 1 = d / 2)
    (hγR : (d : ℝ) / 2 < γR) (heven : ∀ ω, f (-ω) = f ω)
    (hχ : Taper.IsTaper χ) (hχ0 : ∃ t, χ t ≠ 0) {x₀ : Fin d → ℝ}
    (hbox : tsupport χ ⊆ {x : E | ∀ i, x₀ i ≤ x i ∧ x i ≤ x₀ i + L}) (hL : 0 < L) (hK : 0 < K₀)
    {Y' : E → (E → ℝ) → ℝ} (hYcont : ∀ ω, Continuous fun t => Y' t ω) (hm : ∀ t, Measurable (Y' t))
    (hmod : ∀ t, Y' t =ᵐ[gaussianField (specMeasure_52s f)] fun ω => ω t)
    -- the domain and the design (I)
    {D : Set E} (hDb : Bornology.IsBounded D) (hfr : volume (frontier D) = 0)
    (hvol : 0 < (volume (closure D)).toReal)
    {ρ : Measure E} [IsProbabilityMeasure ρ] {p : E → ℝ≥0} {p₀ : ℝ} (hD : DesignI volume ρ p χ p₀)
    (hρac : ρ ≪ volume) (hρD : ρ Dᶜ = 0) {c : ℝ} (hc : 0 < c)
    (hlow : ENNReal.ofReal c • volume.restrict D ≤ ρ)
    -- the parametric family in the coordinates `τ`, `θ₁` (`cor:verify`(a)), with `σ₁ = ẽ₁`
    {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] (P : MLEJets.Bridge.P1ScoreFamily 2 N d)
    (hu : ∀ ω, P.sc 0 ω = 1) (hγ0P : P.γ 0 = 0) (hγP : ∀ j : Fin 1, P.γ j.succ = (d : ℝ) / 2)
    (hdiff : ∀ j : Fin 1, Differentiable ℝ (P.sc j.succ)) {Cg : ℝ}
    (hgrad : ∀ (j : Fin 1) ω, ‖fderiv ℝ (P.sc j.succ) ω‖ ≤ Cg * GaussianLean.R1.wP ((d : ℝ) / 2 + 1) ω)
    {σ : Fin 1 → E → ℝ} {M : ℝ} (hσm : ∀ j, Measurable (σ j)) (hσb : ∀ j ω, |σ j ω| ≤ M)
    (hlim : ∀ η > 0, ∃ R : ℝ, ∀ (j : Fin 1) ω, R ≤ ‖ω‖ →
      |‖ω‖ ^ ((d : ℝ) / 2) * P.sc j.succ ω - Part1Lower.dirN (σ j) ω| ≤ η)
    (hA : (Part1Lower.gramDir σ).PosDef)
    (hslow : ∀ R > 0, ∀ ε > 0, ∃ ρ₀ : ℝ, ∀ ω ζ : E, ρ₀ ≤ ‖ω‖ → ‖ζ‖ ≤ R →
      Real.exp (P.ℓ P.θ0 P.η0 ω) / Real.exp (P.ℓ P.θ0 P.η0 (ω + ζ)) ≤ 1 + ε)
    (hσe : ∀ y ∈ sphere (0 : E) 1, σ 0 y = e 1 y / e 0 y)
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → EuclideanSpace ℝ (Fin 2)}
    (hZ : HasLaw Z (multivariateGaussian 0 ((μ 0 ^ 2 * kappaChi_53b L χ) • (GcContBd_52y e γ)⁻¹)) P')
    {a : ℝ} (ha0 : 0 < a) (ha : a < MLEJets.Quad.aIid β d)
    {V0 V1 : ℕ → ℝ} {eff : ℝ} (heff : 0 < eff)
    (hV0 : ∀ n : ℕ, V0 n = L ^ (d : ℝ) / ((volume (closure D)).toReal * eff) * 1 /
      contD_53b b χ L K₀ (cutoff_53b a ((n : ℝ) ^ (-(1 / (d : ℝ))))) 0)
    (hV1 : ∀ n : ℕ, V1 n = L ^ (d : ℝ) / ((volume (closure D)).toReal * eff) * 1 /
      contD_53b b χ L K₀ (cutoff_53b a ((n : ℝ) ^ (-(1 / (d : ℝ))))) 1) :
    (TendstoInDistribution (fun (n : ℕ) ω => MLEJets.Quad.sqrtDiag
        (contD_53b b χ L K₀ (cutoff_53b a ((n : ℝ) ^ (-(1 / (d : ℝ))))))
        (MLEJets.Quad.vartheta (quadMuHat_53e b χ L K₀ Y' (fun k => quadErrI_53e n p Y' χ (freqPt L k))
          (cutoff_53b a ((n : ℝ) ^ (-(1 / (d : ℝ))))) ω) - MLEJets.Quad.vartheta (toLp 2 μ))) atTop
      (fun ω => (μ 0)⁻¹ • Z ω)
      (fun _ => (gaussianField (specMeasure_52s f)).prod (Measure.infinitePi fun _ : ℕ => ρ)) P' ∧
      HasLaw (fun ω => (μ 0)⁻¹ • Z ω) (multivariateGaussian 0 (kappaChi_53b L χ • (GcContBd_52y e γ)⁻¹)) P') ∧
    ∀ᵐ Θ ∂(Measure.infinitePi fun _ : ℕ => ρ), ∃ hx : ∀ n, Function.Injective (firstN_53e n Θ),
      (fun n => 1 / (P.Iθ (fun n => n) (fun n => firstN_53e n Θ) hx n)⁻¹ 0 0 * V0 n) ~[atTop]
        (fun n : ℕ => (2 * π) ^ (d : ℝ) /
          ((volume (closure D)).toReal * eff * (volume : Measure E).real (ball 0 1)) *
          ((n : ℝ) / (((n : ℝ) ^ (-(1 / (d : ℝ)))) ^ (-a)) ^ (d : ℝ))) ∧
      Tendsto (fun n => 1 / (P.Iθ (fun n => n) (fun n => firstN_53e n Θ) hx n)⁻¹ 1 1 * V1 n) atTop
        (𝓝 (1 / (a * eff))) := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  set Dvol := (volume (closure D)).toReal
  set cD := 2 * (Dvol / (2 * d * (2 * π) ^ d)) with hcD
  have hcD0 : 0 < cD := by positivity
  set A := Part1Lower.gramDir σ
  have hA0 : 0 < A 0 0 := hA.diag_pos
  have hAe : A 0 0 = sphNormSq_53e e 1 := by
    simp only [A, Part1Lower.gramDir, Matrix.of_apply, sphNormSq_53e]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only
    rw [hσe y.1 y.2, sq]
  have hκ : cD * A 0 0 / 2 = Dvol * sphNormSq_53e e 1 / (2 * d * (2 * π) ^ (d : ℝ)) := by
    rw [hAe, rpow_natCast, hcD]; ring
  -- the a.s. good designs
  have hgood := (ae_injective_firstN_53e hd hρac).and ((ae_mem_firstN_53e hρD).and
    (ae_assDesign_53e hd hDb hc hlow))
  let O0 : GaussianLean.Skeleton.LK.Opq (fun n => EuclideanSpace ℝ (Fin n)) 2 N :=
    ⟨True, fun _ => True, fun _ _ => True⟩
  have key : ∀ Θ : ℕ → E, ∀ hx : ∀ n, Function.Injective (firstN_53e n Θ),
      (∀ n (j : Fin n), firstN_53e n Θ j ∈ D) → Part1Lower.AssDesign D (fun n => firstN_53e n Θ) →
      _ := fun Θ hx hxD hdes => by
    obtain ⟨-, hconv, -⟩ := P.cor_verify_a_multi hd hx hDb hfr hvol hxD hdes hu hγ0P hγP hdiff hgrad hσm hσb hlim
      hA hslow univ D O0 (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0)
    obtain ⟨hδ, hΓ, hδ0, hδ1⟩ := hGamma_of_conv_53e hcD0 hA0 hκ hconv
    exact cor_quad_a_designI_53e HC HAB hd hβd hγ0 hγ1 hγR heven hχ hχ0 hbox hL hK hYcont hm hmod hD hZ ha0 ha
      hvol heff hV0 hV1 hδ hΓ hδ0 hδ1
  obtain ⟨Θ₀, hΘ₀⟩ := hgood.exists
  refine ⟨(key Θ₀ hΘ₀.1 hΘ₀.2.1 hΘ₀.2.2).1, ?_⟩
  filter_upwards [hgood] with Θ hΘ
  exact ⟨hΘ.1, (key Θ hΘ.1 hΘ.2.1 hΘ.2.2).2⟩

end MLEJets.QuadCoupR53e
