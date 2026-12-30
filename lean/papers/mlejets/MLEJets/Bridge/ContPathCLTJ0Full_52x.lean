import Mathlib
import MLEJets.Bridge.ContPathConjJ0_52s
import GaussianLean.Fourier.ContPathComplete_52x
import GaussianLean.Fourier.ShiftSmallModel_52x
import MLEJets.Bridge.ContPathAssBridge_52s
import GaussianLean.SamplePaths.ContModification_52x
import GaussianLean.Fourier.KappaLat_52x
import GaussianLean.Fourier.LocalStationarityWindow

/-!
# Companion `thm:clt` (continuous path) with one basis function (`J = 0`), all of Step 2 proved

 reduced the companion Theorem `thm:clt` (`J = 0`) to Step 2, items 3 (completion) and 4 (conjugate
terms), and proved item 4 (`step2_conj_J0_cont_52s`). proves item 3 (`step2_complete_J0_52x`) from the
uniform local stationarity (`LocStatUnif_52x`, Lemma `lem:locstat`), with the explicit
`κ = kappaLat_52x χ̂ (2π/L) = ∑_{m ∈ ℤ^d} |ρ_χ(2πm/L)|²`.

* **`thm_clt_contPath_J0_locstat_52x`**: `thm:clt` with `J = 0`, hypothesis `lem:locstat` (uniform form);
* **`thm_clt_contPath_J0_grad_52x`**: the same with `lem:locstat` discharged by the library's `lem_locstat_local`
  under the paper's (B2) gradient bound `‖∇f(ω)‖ ≤ L'(1+|ω|)^{-1} f(ω)` for `|ω| > R₀`. No Step-2 hypothesis left.
* **`thm_clt_contPath_J0_52x`**: the same with `lem:locstat` discharged by the derivative-free route
  (`locStatUnif_of_model_52x`): **no hypothesis beyond the value form of Assumptions A–C, the taper and the
  continuous modification**.
* **`thm_clt_contPath_J0_paper_52x`**: the same from the formalized Assumptions `AssC`, `AssAB`.
* **`thm_clt_contPath_J0_paper_exists_52x`**: with `2β > d`, a continuous modification exists
  (`exists_contMod_specMeasure_52x`, Kolmogorov–Chentsov) and the theorem holds for its path.
* **`thm_clt_contPath_J0_kappaChi_52x`**: the final form: taper `χ ∈ C_c^∞` real, `χ ≢ 0`, supported in a cube of
  side `L`; the limit is `N(0, μ₀² κ_χ)` with the paper's `κ_χ = L^d∫χ⁴/(∫χ²)²` (`kappaLat_eq_52x`).

No `sorry`, no new axiom.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Real Metric WithLp
open scoped Topology

namespace MLEJets.ContPathBridgeR52x

open GaussianLean GaussianLean.ContPathR52s GaussianLean.ContPathR52x MLEJets.ContPathBridgeR52s

variable {d : ℕ}

/-- **Companion Theorem `thm:clt` (continuous path), `J = 0`**, from Lemma `lem:locstat` in uniform form:
`D_N^{1/2}(μ̂_N - μ₀) ⇒ N(0, μ₀² κ)` with `κ = ∑_{m ∈ ℤ^d} |ρ_χ(2πm/L)|²`. -/
theorem thm_clt_contPath_J0_locstat_52x {f χ : Freq d → ℝ} {b e : Fin 1 → Freq d → ℝ}
    {μ : Fin 1 → ℝ} {β : ℝ} {γ : Fin 1 → ℝ} {γR : ℝ} {L K₀ : ℝ}
    [IsFiniteMeasure (specMeasure_52s f)]
    (HD : ContBasisDecay_52s f b μ β γ γR) (HV : ContBasisValue_52s b e β γ γR)
    (hd : 0 < d) (hγR : (d : ℝ) < 2 * γR)
    (heven : ∀ ω, f (-ω) = f ω) (he_even : ∀ j y, e j (-y) = e j y)
    (hne : ∀ j, ∃ y ∈ sphere (0 : Freq d) 1, e j y ≠ 0)
    (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t => (χ t : ℂ))) (hcs : HasCompactSupport (fun t => (χ t : ℂ)))
    (hχ0 : ∃ η, paperFT (fun t => (χ t : ℂ)) η ≠ 0) (hL : 0 < L) (hK : 0 < K₀)
    (HLS : LocStatUnif_52x f (paperFT fun t => (χ t : ℂ)))
    {Y' : Freq d → (Freq d → ℝ) → ℝ} (hcont : ∀ ω, Continuous fun t => Y' t ω) (hm : ∀ t, Measurable (Y' t))
    (hmod : ∀ t, Y' t =ᵐ[gaussianField (specMeasure_52s f)] fun ω => ω t)
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Y : Ω' → EuclideanSpace ℝ (Fin 1)}
    (hY : HasLaw Y (multivariateGaussian 0
      ((μ 0 ^ 2 * kappaLat_52x (paperFT fun t => (χ t : ℂ)) (2 * π / L)) •
        (1 : Matrix (Fin 1) (Fin 1) ℝ))) P') :
    TendstoInDistribution
      (fun N ω => Matrix.toEuclideanCLM (𝕜 := ℝ) (sqrtD (KN_52s d L K₀ N) (contReg_52s b χ (2 * π / L)))
        (toLp 2 (contEst_52s (KN_52s d L K₀ N) (contReg_52s b χ (2 * π / L)) (contB0_52s (b 0) χ (2 * π / L))
          (fun k => pathCoeff_52s volume χ Y' (freqPt L k) ω)) - toLp 2 μ))
      atTop Y (fun _ => gaussianField (specMeasure_52s f)) P' := by
  have R : ContPathStep2J0_52s f χ L K₀ b (kappaLat_52x (paperFT fun t => (χ t : ℂ)) (2 * π / L)) :=
    { kappa_nonneg := tsum_nonneg fun m => rhoSq_nonneg_52x _ _
      step2_complete := step2_complete_J0_52x HD HV hd he_even hne hχ hcs hχ0 hL hK HLS
      step2_conj := step2_conj_J0_cont_52s HD HV hd he_even hne hχ hcs hχ0 hL hK }
  exact thm_clt_contPath_J0_52s HD HV hd hγR heven he_even hne hχ hcs hχ0 hL hK hcont hm hmod R hY

/-- **Companion Theorem `thm:clt` (continuous path), `J = 0`, under the paper's (B2) gradient bound**: no Step-2
hypothesis remains. -/
theorem thm_clt_contPath_J0_grad_52x {f χ : Freq d → ℝ} {b e : Fin 1 → Freq d → ℝ}
    {μ : Fin 1 → ℝ} {β : ℝ} {γ : Fin 1 → ℝ} {γR : ℝ} {L K₀ L' R₀ : ℝ}
    [IsFiniteMeasure (specMeasure_52s f)]
    (HD : ContBasisDecay_52s f b μ β γ γR) (HV : ContBasisValue_52s b e β γ γR)
    (hd : 0 < d) (hγR : (d : ℝ) < 2 * γR)
    (heven : ∀ ω, f (-ω) = f ω) (he_even : ∀ j y, e j (-y) = e j y)
    (hne : ∀ j, ∃ y ∈ sphere (0 : Freq d) 1, e j y ≠ 0)
    (hR₀ : 0 ≤ R₀) (hfd : ∀ ω : Freq d, R₀ < ‖ω‖ → DifferentiableAt ℝ f ω)
    (hgrad : ∀ ω : Freq d, R₀ < ‖ω‖ → ‖fderiv ℝ f ω‖ ≤ L' * (1 + ‖ω‖) ^ (-1 : ℝ) * f ω)
    (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t => (χ t : ℂ))) (hcs : HasCompactSupport (fun t => (χ t : ℂ)))
    (hχ0 : ∃ η, paperFT (fun t => (χ t : ℂ)) η ≠ 0) (hL : 0 < L) (hK : 0 < K₀)
    {Y' : Freq d → (Freq d → ℝ) → ℝ} (hcont : ∀ ω, Continuous fun t => Y' t ω) (hm : ∀ t, Measurable (Y' t))
    (hmod : ∀ t, Y' t =ᵐ[gaussianField (specMeasure_52s f)] fun ω => ω t)
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Y : Ω' → EuclideanSpace ℝ (Fin 1)}
    (hY : HasLaw Y (multivariateGaussian 0
      ((μ 0 ^ 2 * kappaLat_52x (paperFT fun t => (χ t : ℂ)) (2 * π / L)) •
        (1 : Matrix (Fin 1) (Fin 1) ℝ))) P') :
    TendstoInDistribution
      (fun N ω => Matrix.toEuclideanCLM (𝕜 := ℝ) (sqrtD (KN_52s d L K₀ N) (contReg_52s b χ (2 * π / L)))
        (toLp 2 (contEst_52s (KN_52s d L K₀ N) (contReg_52s b χ (2 * π / L)) (contB0_52s (b 0) χ (2 * π / L))
          (fun k => pathCoeff_52s volume χ Y' (freqPt L k) ω)) - toLp 2 μ))
      atTop Y (fun _ => gaussianField (specMeasure_52s f)) P' := by
  obtain ⟨cf, Cf, hcf, hfb⟩ := HD.f_bounds
  exact thm_clt_contPath_J0_locstat_52x HD HV hd hγR heven he_even hne hχ hcs hχ0 hL hK
    (locStatUnif_of_grad_52x hcf (fun ω => (hfb ω).1) (fun ω => (hfb ω).2) HD.f_meas hR₀ hfd hgrad hχ hcs hχ0)
    hcont hm hmod hY

/-- **Companion Theorem `thm:clt` (continuous path), `J = 0`**: `D_N^{1/2}(μ̂_N - μ₀) ⇒ N(0, μ₀² κ)`,
`κ = ∑_{m ∈ ℤ^d} |ρ_χ(2πm/L)|²`. Hypotheses: the value form of Assumptions A–C (`ContBasisDecay_52s`,
`ContBasisValue_52s`, with `d < 2γ_R`), `f` even, `e₀` even and not identically zero, a real taper `χ ∈ C_c^∞` with
`χ̂ ≢ 0`, and a continuous modification `Y'` of the field. No Step-2 or `lem:locstat` hypothesis remains. -/
theorem thm_clt_contPath_J0_52x {f χ : Freq d → ℝ} {b e : Fin 1 → Freq d → ℝ}
    {μ : Fin 1 → ℝ} {β : ℝ} {γ : Fin 1 → ℝ} {γR : ℝ} {L K₀ : ℝ}
    [IsFiniteMeasure (specMeasure_52s f)]
    (HD : ContBasisDecay_52s f b μ β γ γR) (HV : ContBasisValue_52s b e β γ γR)
    (hd : 0 < d) (hγR : (d : ℝ) < 2 * γR)
    (heven : ∀ ω, f (-ω) = f ω) (he_even : ∀ j y, e j (-y) = e j y)
    (hne : ∀ j, ∃ y ∈ sphere (0 : Freq d) 1, e j y ≠ 0)
    (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t => (χ t : ℂ))) (hcs : HasCompactSupport (fun t => (χ t : ℂ)))
    (hχ0 : ∃ η, paperFT (fun t => (χ t : ℂ)) η ≠ 0) (hL : 0 < L) (hK : 0 < K₀)
    {Y' : Freq d → (Freq d → ℝ) → ℝ} (hcont : ∀ ω, Continuous fun t => Y' t ω) (hm : ∀ t, Measurable (Y' t))
    (hmod : ∀ t, Y' t =ᵐ[gaussianField (specMeasure_52s f)] fun ω => ω t)
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Y : Ω' → EuclideanSpace ℝ (Fin 1)}
    (hY : HasLaw Y (multivariateGaussian 0
      ((μ 0 ^ 2 * kappaLat_52x (paperFT fun t => (χ t : ℂ)) (2 * π / L)) •
        (1 : Matrix (Fin 1) (Fin 1) ℝ))) P') :
    TendstoInDistribution
      (fun N ω => Matrix.toEuclideanCLM (𝕜 := ℝ) (sqrtD (KN_52s d L K₀ N) (contReg_52s b χ (2 * π / L)))
        (toLp 2 (contEst_52s (KN_52s d L K₀ N) (contReg_52s b χ (2 * π / L)) (contB0_52s (b 0) χ (2 * π / L))
          (fun k => pathCoeff_52s volume χ Y' (freqPt L k) ω)) - toLp 2 μ))
      atTop Y (fun _ => gaussianField (specMeasure_52s f)) P' := by
  have hA : RapidDecay (paperFT fun t => (χ t : ℂ)) := paperFT_rapidDecay hχ hcs
  have hAc : Continuous (paperFT fun t => (χ t : ℂ)) := (contDiff_paperFT hχ hcs).continuous
  exact thm_clt_contPath_J0_locstat_52x HD HV hd hγR heven he_even hne hχ hcs hχ0 hL hK
    (locStatUnif_of_model_52x HD HV hA hAc hχ0) hcont hm hmod hY

/-- **Companion Theorem `thm:clt` (continuous path), `J = 0`, from the formalized Assumptions A–C**
(`Microergodic.AssC`, `Microergodic.AssAB`, as for the grid theorem). -/
theorem thm_clt_contPath_J0_paper_52x {f χ : Freq d → ℝ} {b e : Fin 1 → Freq d → ℝ}
    {μ : Fin 1 → ℝ} {β : ℝ} {γ : Fin 1 → ℝ} {γR : ℝ} {L K₀ : ℝ}
    [IsFiniteMeasure (specMeasure_52s f)]
    (HC : Microergodic.AssC b e β γ γR) (HAB : Microergodic.AssAB f b μ β γR) (hd : 0 < d) (hβ : 0 ≤ β) (hγ0 : γ 0 = 0)
    (hγR : (d : ℝ) / 2 < γR) (heven : ∀ ω, f (-ω) = f ω)
    (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t => (χ t : ℂ))) (hcs : HasCompactSupport (fun t => (χ t : ℂ)))
    (hχ0 : ∃ η, paperFT (fun t => (χ t : ℂ)) η ≠ 0) (hL : 0 < L) (hK : 0 < K₀)
    {Y' : Freq d → (Freq d → ℝ) → ℝ} (hcont : ∀ ω, Continuous fun t => Y' t ω) (hm : ∀ t, Measurable (Y' t))
    (hmod : ∀ t, Y' t =ᵐ[gaussianField (specMeasure_52s f)] fun ω => ω t)
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Y : Ω' → EuclideanSpace ℝ (Fin 1)}
    (hY : HasLaw Y (multivariateGaussian 0
      ((μ 0 ^ 2 * kappaLat_52x (paperFT fun t => (χ t : ℂ)) (2 * π / L)) •
        (1 : Matrix (Fin 1) (Fin 1) ℝ))) P') :
    TendstoInDistribution
      (fun N ω => Matrix.toEuclideanCLM (𝕜 := ℝ) (sqrtD (KN_52s d L K₀ N) (contReg_52s b χ (2 * π / L)))
        (toLp 2 (contEst_52s (KN_52s d L K₀ N) (contReg_52s b χ (2 * π / L)) (contB0_52s (b 0) χ (2 * π / L))
          (fun k => pathCoeff_52s volume χ Y' (freqPt L k) ω)) - toLp 2 μ))
      atTop Y (fun _ => gaussianField (specMeasure_52s f)) P' := by
  have hmono : StrictMono γ := fun i j hij => absurd hij (by simp [Subsingleton.elim i j])
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  have hR : ∀ j, γ j < γR := fun j => by rw [Fin.fin_one_eq_zero j, hγ0]; linarith
  exact thm_clt_contPath_J0_52x (contBasisDecay_of_assAB_52s HAB HC hβ hγ0 hmono hR)
    (contBasisValue_of_assC_52s HC hβ hγ0 hmono hR) hd (by linarith) heven HC.e_even HC.e_ne hχ hcs hχ0
    hL hK hcont hm hmod hY

/-- **Companion Theorem `thm:clt` (continuous path), `J = 0`, with the path constructed**: for `2β > d` the field
has a continuous modification `Y'` (Kolmogorov–Chentsov), and the estimator computed from its path satisfies the
central limit theorem. -/
theorem thm_clt_contPath_J0_paper_exists_52x {f χ : Freq d → ℝ} {b e : Fin 1 → Freq d → ℝ}
    {μ : Fin 1 → ℝ} {β : ℝ} {γ : Fin 1 → ℝ} {γR : ℝ} {L K₀ : ℝ}
    [IsFiniteMeasure (specMeasure_52s f)]
    (HC : Microergodic.AssC b e β γ γR) (HAB : Microergodic.AssAB f b μ β γR) (hd : 0 < d)
    (hβd : (d : ℝ) < 2 * β) (hγ0 : γ 0 = 0)
    (hγR : (d : ℝ) / 2 < γR) (heven : ∀ ω, f (-ω) = f ω)
    (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t => (χ t : ℂ))) (hcs : HasCompactSupport (fun t => (χ t : ℂ)))
    (hχ0 : ∃ η, paperFT (fun t => (χ t : ℂ)) η ≠ 0) (hL : 0 < L) (hK : 0 < K₀)
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Y : Ω' → EuclideanSpace ℝ (Fin 1)}
    (hY : HasLaw Y (multivariateGaussian 0
      ((μ 0 ^ 2 * kappaLat_52x (paperFT fun t => (χ t : ℂ)) (2 * π / L)) •
        (1 : Matrix (Fin 1) (Fin 1) ℝ))) P') :
    ∃ Y' : Freq d → (Freq d → ℝ) → ℝ, (∀ ω, Continuous fun t => Y' t ω) ∧ (∀ t, Measurable (Y' t)) ∧
      (∀ t, Y' t =ᵐ[gaussianField (specMeasure_52s f)] fun ω => ω t) ∧
    TendstoInDistribution
      (fun N ω => Matrix.toEuclideanCLM (𝕜 := ℝ) (sqrtD (KN_52s d L K₀ N) (contReg_52s b χ (2 * π / L)))
        (toLp 2 (contEst_52s (KN_52s d L K₀ N) (contReg_52s b χ (2 * π / L)) (contB0_52s (b 0) χ (2 * π / L))
          (fun k => pathCoeff_52s volume χ Y' (freqPt L k) ω)) - toLp 2 μ))
      atTop Y (fun _ => gaussianField (specMeasure_52s f)) P' := by
  obtain ⟨c₁, c₂, hc₁, hfb⟩ := HAB.asymp
  have hf0 : ∀ ω, 0 ≤ f ω := fun ω => le_trans (by positivity) (hfb ω).1
  obtain ⟨Y', hcont, hm, hmod⟩ := exists_contMod_specMeasure_52x hd hβd (fun ω => (hfb ω).2) hf0 HAB.meas
  have hβ : 0 ≤ β := by have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith
  exact ⟨Y', hcont, hm, hmod, thm_clt_contPath_J0_paper_52x HC HAB hd hβ hγ0 hγR heven hχ hcs hχ0 hL hK
    hcont hm hmod hY⟩

/-- `χ ≢ 0` gives `χ̂ ≢ 0` (Parseval). -/
lemma paperFT_ne_zero_52x {χ : Freq d → ℝ} (hχ : Taper.IsTaper χ) (hχ0 : ∃ t, χ t ≠ 0) :
    ∃ η, paperFT (fun t => (χ t : ℂ)) η ≠ 0 := by
  have hχC : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t => (χ t : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp hχ.smooth
  have hsC : HasCompactSupport (fun t => (χ t : ℂ)) := hχ.compact.comp_left Complex.ofReal_zero
  have hcont : Continuous χ := hχ.smooth.continuous
  have hint : Integrable χ := hcont.integrable_of_hasCompactSupport hχ.compact
  have hAi : Integrable (paperFT fun t => (χ t : ℂ)) :=
    (paperFT_rapidDecay hχC hsC).integrable (contDiff_paperFT hχC hsC).continuous.aestronglyMeasurable
  by_contra hall
  push Not at hall
  obtain ⟨t0, ht0⟩ := hχ0
  have hpos : 0 < ∫ t, χ t ^ 2 :=
    Continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero (f := fun t => χ t ^ 2) (hcont.pow 2)
      (hχ.compact.comp_left (g := fun x : ℝ => x ^ 2) (by norm_num)) (fun t => sq_nonneg _) (pow_ne_zero 2 ht0)
  have h := sl_parseval_real hcont hint hAi
  have h0 : (2 * π) ^ Module.finrank ℝ (Freq d) * ∫ t, χ t ^ 2 = 0 := by
    rw [← h]; simp [hall]
  exact (mul_pos (by positivity) hpos).ne' h0

/-- **Companion Theorem `thm:clt` (continuous path), `J = 0`, final form**: under the formalized Assumptions A–C
(`AssC`, `AssAB`) with `2β > d`, `γ₀ = 0`, `γ_R > d/2`, `f` even, for every real taper `χ ∈ C_c^∞`, `χ ≢ 0`,
supported in a cube of side `L`: the field has a continuous modification `Y'`, and for the estimator computed from
its path `D_N^{1/2}(μ̂_N - μ₀) ⇒ N(0, μ₀² κ_χ)`, `κ_χ = L^d∫χ⁴/(∫χ²)²`. -/
theorem thm_clt_contPath_J0_kappaChi_52x {f χ : Freq d → ℝ} {b e : Fin 1 → Freq d → ℝ}
    {μ : Fin 1 → ℝ} {β : ℝ} {γ : Fin 1 → ℝ} {γR : ℝ} {L K₀ : ℝ}
    [IsFiniteMeasure (specMeasure_52s f)]
    (HC : Microergodic.AssC b e β γ γR) (HAB : Microergodic.AssAB f b μ β γR) (hd : 0 < d)
    (hβd : (d : ℝ) < 2 * β) (hγ0 : γ 0 = 0)
    (hγR : (d : ℝ) / 2 < γR) (heven : ∀ ω, f (-ω) = f ω)
    (hχ : Taper.IsTaper χ) (hχ0 : ∃ t, χ t ≠ 0) {a : Fin d → ℝ}
    (hbox : tsupport χ ⊆ {x : Freq d | ∀ i, a i ≤ x i ∧ x i ≤ a i + L}) (hL : 0 < L) (hK : 0 < K₀)
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Y : Ω' → EuclideanSpace ℝ (Fin 1)}
    (hY : HasLaw Y (multivariateGaussian 0
      ((μ 0 ^ 2 * (L ^ d * (∫ x, χ x ^ 4) / (∫ x, χ x ^ 2) ^ 2)) •
        (1 : Matrix (Fin 1) (Fin 1) ℝ))) P') :
    ∃ Y' : Freq d → (Freq d → ℝ) → ℝ, (∀ ω, Continuous fun t => Y' t ω) ∧ (∀ t, Measurable (Y' t)) ∧
      (∀ t, Y' t =ᵐ[gaussianField (specMeasure_52s f)] fun ω => ω t) ∧
    TendstoInDistribution
      (fun N ω => Matrix.toEuclideanCLM (𝕜 := ℝ) (sqrtD (KN_52s d L K₀ N) (contReg_52s b χ (2 * π / L)))
        (toLp 2 (contEst_52s (KN_52s d L K₀ N) (contReg_52s b χ (2 * π / L)) (contB0_52s (b 0) χ (2 * π / L))
          (fun k => pathCoeff_52s volume χ Y' (freqPt L k) ω)) - toLp 2 μ))
      atTop Y (fun _ => gaussianField (specMeasure_52s f)) P' := by
  have hχC : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t => (χ t : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp hχ.smooth
  have hsC : HasCompactSupport (fun t => (χ t : ℂ)) := hχ.compact.comp_left Complex.ofReal_zero
  rw [← kappaLat_eq_52x hχ hL hbox] at hY
  exact thm_clt_contPath_J0_paper_exists_52x HC HAB hd hβd hγ0 hγR heven hχC hsC (paperFT_ne_zero_52x hχ hχ0)
    hL hK hY

end MLEJets.ContPathBridgeR52x
