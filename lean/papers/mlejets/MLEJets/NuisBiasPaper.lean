import MLEJets.NuisBiasLower
import GaussianLean.Traces.GridChristoffelTrace
import GaussianLean.Lattice.FoldRatioBound
import GaussianLean.Densities.ScoreMean
import GaussianLean.Lattice.GridGeometry
import GaussianLean.Elementary.PiLpTransfer

/-!
# `prop:nuisbias`(a),(b) for the concrete grid model

Source: `supp/part3.tex`, `prop:nuisbias`, `lem:pc-facts`(i), `lem:pc-symb`(c).

The model at `ϑ₀` as a function of the nuisance, `e ↦ f_e = f_{ϑ₀,e}`, satisfies `ass:H`(i) on a convex `H'`
(`‖∂_e f_e(η)‖ ≤ C_N(1+|η|)^{-γ'}f_e(η)`, `2γ' > d`), and `f_* = f_{η*}` satisfies the hypotheses of
`lem:pc-facts` (two-sided bound, `s > d`, gradient bound, even, measurable). Grid design `T_h = D ∩ hℤ^d`
(`D` bounded, `|D̄| > 0`, `|∂D| = 0`), `Σ[w] = (∫_{C_h} cos⟨ω, t_j - t_k⟩ w)_{jk}`, `Σ* = Σ[f_{*,h}]`,
`Σ₀ = Σ[f_{0,h}]`, `r*_h = f_{0,h}/f_{*,h} - 1`.
* `nuis_pointwise`: `|f_b - f_a| ≤ C_N|b-a|e^{C_N|b-a|} w_{γ'} f_a` (mean value along the segment);
* `P3_pc_symb_c_value`: `lem:pc-symb`(c), value bound divided by `f_{*,h}`: `|r*_h| ≤ K m_{γ'}` on `C_h`;
* `P3_prop_nuisbias_paper`: (a) `E ∂ℓ = ½tr(Σ*⁻¹DΣ*⁻¹Σ[r*f_{*,h}])` exactly with `Σ₀ - Σ* = Σ[r*f_{*,h}]`;
  (b) for the free log-scale (`∂_τΣ = Σ`), `E Z_{h,τ} = ½Δ_{h,ττ}{c_D∫_{C_h}r*_h + Err_h}` with
  `|Err_h| ≤ ε∫_{C_h}m_{γ'} + K_ε` for `h ≤ h₀(ε)`, via the trace identity
  `tr(Σ*⁻¹Σ[r*f_{*,h}]) = ∫_{C_h} r*_hΠ*(ω,ω)` (`trace_specCov_eq_integral_gridChrist`).
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.NuisBiasPaper

open MeasureTheory Set Module Matrix GaussianLean GaussianLean.Poisson GaussianLean.TaperGrid
  GaussianLean.ShellEnvelope GaussianLean.FoldRatioBound GaussianLean.GridChristoffelTrace
  MLEJets.NuisBiasGrid MLEJets.NuisBiasLower
open ProbabilityTheory
open scoped Real ENNReal

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **`lem:pc-symb`(c), unfolded value bound**: under `ass:H`(i) on a convex `H'`, for `a, b ∈ H'`,
`|f_b(η) - f_a(η)| ≤ C_N|b-a|e^{C_N|b-a|} w_{γ'}(η) f_a(η)`. -/
theorem nuis_pointwise {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (f : V → (Fin d → ℝ) → ℝ)
    {H' : Set V} (hH' : Convex ℝ H') (fJ : V → (Fin d → ℝ) → V →L[ℝ] ℝ) {γ' CN : ℝ} (hγ : 0 ≤ γ')
    (hCN : 0 ≤ CN) (hposH : ∀ e ∈ H', ∀ η, 0 < f e η)
    (hJ : ∀ e ∈ H', ∀ η, HasFDerivAt (fun e' => f e' η) (fJ e η) e)
    (hbJ : ∀ e ∈ H', ∀ η, ‖fJ e η‖ ≤ CN * (1 + ‖(WithLp.toLp 2 η : E)‖) ^ (-γ') * f e η)
    {a b : V} (ha : a ∈ H') (hb : b ∈ H') (η : Fin d → ℝ) :
    |f b η - f a η| ≤ CN * ‖b - a‖ * Real.exp (CN * ‖b - a‖) * wEnv γ' η * f a η := by
  set w := (1 + ‖(WithLp.toLp 2 η : E)‖) ^ (-γ')
  have hw0 : 0 ≤ w := by positivity
  have hw1 : w ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg (WithLp.toLp 2 η : E)])
    (by linarith)
  have hwE : w ≤ wEnv γ' η := by
    unfold wEnv
    have : ‖η‖ ≤ ‖(WithLp.toLp 2 η : E)‖ := by
      simpa using MLEJets.Bridge.norm_ofLp_le_euclid (WithLp.toLp 2 η : E)
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
  have key := abs_sub_le_of_logDeriv (φ := fun e => f e η) (φ' := fun e => fJ e η) (B := CN * w) hH'
    (fun e he => hposH e he η) (fun e he => hJ e he η) (fun e he => by
      have := hbJ e he η; simpa [mul_assoc] using this) ha hb
  refine key.trans ?_
  have hn := norm_nonneg (b - a)
  have hfa := (hposH a ha η).le
  have h1 : CN * w * ‖b - a‖ ≤ CN * ‖b - a‖ * wEnv γ' η := by
    have := mul_le_mul_of_nonneg_left hwE (mul_nonneg hCN hn); nlinarith
  have h2 : Real.exp (CN * w * ‖b - a‖) ≤ Real.exp (CN * ‖b - a‖) := Real.exp_le_exp.2 (by
    have := mul_le_mul_of_nonneg_left hw1 (mul_nonneg hCN hn); nlinarith)
  calc CN * w * ‖b - a‖ * Real.exp (CN * w * ‖b - a‖) * f a η
      ≤ CN * ‖b - a‖ * wEnv γ' η * Real.exp (CN * ‖b - a‖) * f a η := by
        have : 0 ≤ CN * ‖b - a‖ * wEnv γ' η := by unfold wEnv; positivity
        gcongr
    _ = _ := by ring

/-- Two-sided bound transferred along the nuisance: `f_b ≤ (1+M)f_a` with `M = C_N|b-a|e^{C_N|b-a|}`. -/
lemma nuis_le_mul {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (f : V → (Fin d → ℝ) → ℝ)
    {H' : Set V} (hH' : Convex ℝ H') (fJ : V → (Fin d → ℝ) → V →L[ℝ] ℝ) {γ' CN : ℝ} (hγ : 0 ≤ γ')
    (hCN : 0 ≤ CN) (hposH : ∀ e ∈ H', ∀ η, 0 < f e η)
    (hJ : ∀ e ∈ H', ∀ η, HasFDerivAt (fun e' => f e' η) (fJ e η) e)
    (hbJ : ∀ e ∈ H', ∀ η, ‖fJ e η‖ ≤ CN * (1 + ‖(WithLp.toLp 2 η : E)‖) ^ (-γ') * f e η)
    {a b : V} (ha : a ∈ H') (hb : b ∈ H') (η : Fin d → ℝ) :
    f b η ≤ (1 + CN * ‖b - a‖ * Real.exp (CN * ‖b - a‖)) * f a η := by
  have k := nuis_pointwise f hH' fJ hγ hCN hposH hJ hbJ ha hb η
  have hw1 : wEnv γ' η ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg η]) (by linarith)
  have hM : 0 ≤ CN * ‖b - a‖ * Real.exp (CN * ‖b - a‖) := by positivity
  have hfa := (hposH a ha η).le
  have := mul_le_mul_of_nonneg_left hw1 (mul_nonneg hM hfa)
  have := (abs_le.1 k).2
  nlinarith

/-- `f_h` is integrable on `C_h` under the two-sided bound. -/
lemma integrableOn_foldE_of_bounds {f : (Fin d → ℝ) → ℝ} {c C s h : ℝ} (hc : 0 < c)
    (hlo : ∀ η, c * (1 + ‖η‖) ^ (-s) ≤ f η) (hhi : ∀ η, f η ≤ C * (1 + ‖η‖) ^ (-s)) (hs : (d : ℝ) < s)
    (hfm : Measurable f) (hh : 0 < h) (hh1 : h ≤ 1) : IntegrableOn (foldE h f) (Ch h : Set E) := by
  have hs0 : 0 ≤ s := le_trans (Nat.cast_nonneg d) hs.le
  refine Measure.integrableOn_of_bounded (M := foldOneConst C s d) (volume_Ch_ne_top h)
    ((measurable_foldSum hfm h).comp (PiLp.continuous_ofLp 2 _).measurable).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω => ?_)
  have hp := foldSum_pos hc hlo hhi hs hh (WithLp.ofLp ω)
  obtain ⟨-, hup⟩ := fold_one hc hlo hhi hs hh hh1 (WithLp.ofLp ω)
  have hC1 : 0 ≤ foldOneConst C s d := by
    have := hp.le.trans hup
    exact nonneg_of_mul_nonneg_left this (mEnv_pos h s _)
  rw [Real.norm_eq_abs]
  unfold foldE
  rw [abs_of_pos hp]
  exact hup.trans (mul_le_of_le_one_right hC1 (mEnv_le_one hs0 _))

/-- `Σ[w₁] - Σ[w₂] = Σ[w₁ - w₂]` for integrable weights. -/
lemma specCov_sub {n : ℕ} (x : Fin n → E) {w₁ w₂ : E → ℝ} (h1 : Integrable w₁) (h2 : Integrable w₂) :
    specCov volume x w₁ - specCov volume x w₂ = specCov volume x (fun ω => w₁ ω - w₂ ω) := by
  ext j k
  simp only [Matrix.sub_apply, specCov, Matrix.of_apply]
  rw [← integral_sub (integrable_mul_cos' (d := d) h1 _ |>.congr (Filter.Eventually.of_forall fun ω => mul_comm _ _))
    (integrable_mul_cos' (d := d) h2 _ |>.congr (Filter.Eventually.of_forall fun ω => mul_comm _ _))]
  congr 1; funext ω; ring

/-- **`lem:pc-symb`(c), value bound on the grid**: under `ass:H`(i) on a convex `H'` and the two-sided bound for
`f_* = f_{η*}`, there is `K` (independent of `h`) with `|f_{0,h}/f_{*,h} - 1| ≤ K m_{γ'}` on `C_h`, `0 < h ≤ 1`. -/
theorem P3_pc_symb_c_value {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (f : V → (Fin d → ℝ) → ℝ)
    {H' : Set V} (hH' : Convex ℝ H') (fJ : V → (Fin d → ℝ) → V →L[ℝ] ℝ) {γ' CN : ℝ} (hγ : 0 ≤ γ')
    (hCN : 0 ≤ CN) (hposH : ∀ e ∈ H', ∀ η, 0 < f e η)
    (hJ : ∀ e ∈ H', ∀ η, HasFDerivAt (fun e' => f e' η) (fJ e η) e)
    (hbJ : ∀ e ∈ H', ∀ η, ‖fJ e η‖ ≤ CN * (1 + ‖(WithLp.toLp 2 η : E)‖) ^ (-γ') * f e η)
    {η₀ ηs : V} (h0 : η₀ ∈ H') (hs' : ηs ∈ H') {c C s : ℝ} (hc : 0 < c)
    (hlo : ∀ η, c * (1 + ‖η‖) ^ (-s) ≤ f ηs η) (hhi : ∀ η, f ηs η ≤ C * (1 + ‖η‖) ^ (-s)) (hs : (d : ℝ) < s) :
    ∃ K, 0 ≤ K ∧ ∀ h, 0 < h → h ≤ 1 → ∀ ω ∈ (Ch h : Set E),
      |foldE h (f η₀) ω / foldE h (f ηs) ω - 1| ≤ K * menv γ' ω := by
  set M := CN * ‖η₀ - ηs‖ * Real.exp (CN * ‖η₀ - ηs‖)
  have hM : 0 ≤ M := by positivity
  have hC : 0 ≤ C := by
    have := (le_trans (by positivity) (hlo 0)).trans (hhi 0); simp at this; linarith
  have hK : 0 ≤ foldGenConst c C s 0 1 d * M * (1 + √d) ^ γ' := by
    unfold foldGenConst
    have : 0 ≤ ∑' q : Fin d → ℤ, ‖intVec q‖ ^ (-(s - 0)) := tsum_nonneg fun q => by positivity
    positivity
  refine ⟨_, hK, fun h hh hh1 ω hω => ?_⟩
  exact foldE_ratio_sub_one_le hc hlo hhi hs hγ hM hh hh1
    (fun η => nuis_pointwise f hH' fJ hγ hCN hposH hJ hbJ hs' h0 η) hω

/-- **`prop:nuisbias`(a),(b) for the concrete grid model** (paper form, from the paper's assumptions).
Data: `D` bounded with `|D̄| > 0`, `|∂D| = 0`; the full grid design `m_h` (`h m ∈ D ⟺ m ∈ range m_h`), points
`t_j = h m_{h,j}`; the model at `ϑ₀` as a function of the nuisance `e ↦ f e` with `ass:H`(i) on a convex `H'`
containing `η₀` (truth) and `η*` (the wrong nuisance); `f_* = f η*` with the hypotheses of `lem:pc-facts`
(two-sided bound with `s > d`, `‖∇f_*‖ ≤ A w₁ f_*`, measurable, even); `f η₀` measurable.
With `Σ[w] = specCov (t_·) (w1_{C_h})`, `Σ* = Σ[f_{*,h}]`, `Σ₀ = Σ[f_{0,h}]`, `r*_h = f_{0,h}/f_{*,h} - 1`,
`Π*(ω,ω) = PiDiag` and `c_D = |D̄|(2π)^{-d}`:
(a) `Σ₀ - Σ* = Σ[r*_hf_{*,h}]` and for every path `Σ(t)` through `Σ*` with derivative `D`,
`E_{N(0,Σ₀)} ∂_tℓ = ½tr(Σ*⁻¹DΣ*⁻¹Σ[r*_hf_{*,h}])` (the matrix form of `½tr(S*_vΠ*R*Π*)`);
(b) for the free log-scale (`∂_τΣ = Σ`) and any `Δ_{h,ττ}`: for every `ε > 0` there are `K`, `h₀ > 0` with, for
`0 < h ≤ h₀`, `Δ E ∂_τℓ = ½Δ{c_D∫_{C_h}r*_h + Err}`, `|Err| ≤ ε∫_{C_h}m_{γ'} + K`;
also `|r*_h| ≤ K' m_{γ'}` on `C_h` (`lem:pc-symb`(c)) and `r*_h` is measurable. -/
theorem P3_prop_nuisbias_paper {D : Set E} (hD : Bornology.IsBounded D) (hD0 : 0 < (volume (closure D)).toReal)
    (hfr : volume (frontier D) = 0) (nD : ℝ → ℕ) (mD : ∀ h, Fin (nD h) → (Fin d → ℤ))
    (hmi : ∀ h, Function.Injective (mD h))
    (hmD : ∀ h, 0 < h → ∀ k : Fin d → ℤ, h • zE k ∈ D ↔ k ∈ Set.range (mD h))
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (f : V → (Fin d → ℝ) → ℝ)
    {H' : Set V} (hH' : Convex ℝ H') (fJ : V → (Fin d → ℝ) → V →L[ℝ] ℝ) {γ' CN : ℝ} (hγ' : (d : ℝ) < 2 * γ')
    (hCN : 0 ≤ CN) (hposH : ∀ e ∈ H', ∀ η, 0 < f e η)
    (hJ : ∀ e ∈ H', ∀ η, HasFDerivAt (fun e' => f e' η) (fJ e η) e)
    (hbJ : ∀ e ∈ H', ∀ η, ‖fJ e η‖ ≤ CN * (1 + ‖(WithLp.toLp 2 η : E)‖) ^ (-γ') * f e η)
    {η₀ ηs : V} (h0 : η₀ ∈ H') (hs' : ηs ∈ H')
    {f' : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ} {A c C s : ℝ} (hc : 0 < c)
    (hlo : ∀ η, c * (1 + ‖η‖) ^ (-s) ≤ f ηs η) (hhi : ∀ η, f ηs η ≤ C * (1 + ‖η‖) ^ (-s)) (hs : (d : ℝ) < s)
    (hA : 0 ≤ A) (hfm : Measurable (f ηs)) (hf : ∀ η, HasFDerivAt (f ηs) (f' η) η)
    (hf' : ∀ η, ‖f' η‖ ≤ A * wEnv 1 η * f ηs η) (hev : ∀ η, f ηs (-η) = f ηs η)
    (hfm0 : Measurable (f η₀)) :
    let x : ∀ h, Fin (nD h) → E := fun h j => h • zE (mD h j)
    let Sig : ∀ h : ℝ, (E → ℝ) → Matrix (Fin (nD h)) (Fin (nD h)) ℝ := fun h w => specCov volume (x h) ((Ch h : Set E).indicator w)
    let rs : ℝ → E → ℝ := fun h ω => foldE h (f η₀) ω / foldE h (f ηs) ω - 1
    let T : ℝ → Finset E := fun h => @Finset.image _ _ (Classical.decEq E) (x h) Finset.univ
    (∀ h, Measurable (rs h)) ∧
    (∃ K, 0 ≤ K ∧ ∀ h, 0 < h → h ≤ 1 → ∀ ω ∈ (Ch h : Set E), |rs h ω| ≤ K * menv γ' ω) ∧
    (∀ h, 0 < h → h ≤ 1 →
      Sig h (foldE h (f η₀)) - Sig h (foldE h (f ηs)) = Sig h (fun ω => rs h ω * foldE h (f ηs) ω) ∧
      ∀ (Sg : ℝ → Matrix (Fin (nD h)) (Fin (nD h)) ℝ) (Dv : Matrix (Fin (nD h)) (Fin (nD h)) ℝ) (t₀ : ℝ),
        HasDerivAt Sg Dv t₀ → Sg t₀ = Sig h (foldE h (f ηs)) →
        ∫ y, deriv (fun t => Real.log (Density.mvGaussianPDFReal (Sg t) y)) t₀
            ∂(multivariateGaussian 0 (Sig h (foldE h (f η₀)))) =
          (1 / 2) * ((Sig h (foldE h (f ηs)))⁻¹ * Dv * (Sig h (foldE h (f ηs)))⁻¹ *
            Sig h (fun ω => rs h ω * foldE h (f ηs) ω)).trace) ∧
    (∀ Δ : ℝ → ℝ, ∀ ε > 0, ∃ K h₀ : ℝ, 0 < h₀ ∧ ∀ h, 0 < h → h ≤ h₀ →
      ∀ (Sg : ℝ → Matrix (Fin (nD h)) (Fin (nD h)) ℝ) (t₀ : ℝ),
        HasDerivAt Sg (Sig h (foldE h (f ηs))) t₀ → Sg t₀ = Sig h (foldE h (f ηs)) →
        ∃ Err : ℝ, Δ h * ∫ y, deriv (fun t => Real.log (Density.mvGaussianPDFReal (Sg t) y)) t₀
            ∂(multivariateGaussian 0 (Sig h (foldE h (f η₀)))) =
          (1 / 2) * Δ h * ((volume (closure D)).toReal / (2 * π) ^ finrank ℝ E *
            (∫ ω in (Ch h : Set E), rs h ω) + Err) ∧
          |Err| ≤ ε * (∫ ω in (Ch h : Set E), menv γ' ω) + K) := by
  intro x Sig rs T
  letI : DecidableEq E := Classical.decEq E
  have hγ : 0 ≤ γ' := by have := Nat.cast_nonneg (α := ℝ) d; linarith
  -- two-sided bound for `f η₀`
  set M := CN * ‖η₀ - ηs‖ * Real.exp (CN * ‖η₀ - ηs‖) with hMdef
  have hM : 0 ≤ M := by positivity
  have hup0 : ∀ η, f η₀ η ≤ (1 + M) * f ηs η := nuis_le_mul f hH' fJ hγ hCN hposH hJ hbJ hs' h0
  have hlo0' : ∀ η, f ηs η ≤ (1 + M) * f η₀ η := by
    intro η
    have := nuis_le_mul f hH' fJ hγ hCN hposH hJ hbJ h0 hs' η
    rwa [norm_sub_rev] at this
  have hlo0 : ∀ η, c / (1 + M) * (1 + ‖η‖) ^ (-s) ≤ f η₀ η := fun η => by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith [hlo η, hlo0' η]
  have hhi0 : ∀ η, f η₀ η ≤ C * (1 + M) * (1 + ‖η‖) ^ (-s) := fun η => by
    have := mul_le_mul_of_nonneg_left (hhi η) (show 0 ≤ 1 + M by positivity)
    nlinarith [hup0 η]
  have hc0 : 0 < c / (1 + M) := by positivity
  have hmeasF : ∀ g : (Fin d → ℝ) → ℝ, Measurable g → ∀ h, Measurable (foldE (d := d) h g) := fun g hg h =>
    (measurable_foldSum hg h).comp (PiLp.continuous_ofLp 2 _).measurable
  have hFpos : ∀ h, 0 < h → ∀ ω : E, 0 < foldE h (f ηs) ω := fun h hh ω =>
    foldSum_pos hc hlo hhi hs hh _
  have hF0pos : ∀ h, 0 < h → ∀ ω : E, 0 < foldE h (f η₀) ω := fun h hh ω =>
    foldSum_pos hc0 hlo0 hhi0 hs hh _
  have hrm : ∀ h, Measurable (rs h) := fun h =>
    ((hmeasF _ hfm0 h).div (hmeasF _ hfm h)).sub_const 1
  obtain ⟨Kr, hKr, hr⟩ := P3_pc_symb_c_value f hH' fJ hγ hCN hposH hJ hbJ h0 hs' hc hlo hhi hs
  -- the Gram/trace part at fixed `h`
  have hrF : ∀ h, 0 < h → (fun ω => rs h ω * foldE h (f ηs) ω) = fun ω => foldE h (f η₀) ω - foldE h (f ηs) ω :=
    fun h hh => funext fun ω => by
      simp only [rs]; field_simp [(hFpos h hh ω).ne']
  have hdiff : ∀ h, 0 < h → h ≤ 1 →
      Sig h (foldE h (f η₀)) - Sig h (foldE h (f ηs)) = Sig h (fun ω => rs h ω * foldE h (f ηs) ω) := by
    intro h hh hh1
    have i1 := (integrable_indicator_iff (measurableSet_Ch (d := d) h)).2
      (integrableOn_foldE_of_bounds hc0 hlo0 hhi0 hs hfm0 hh hh1)
    have i2 := (integrable_indicator_iff (measurableSet_Ch (d := d) h)).2
      (integrableOn_foldE_of_bounds hc hlo hhi hs hfm hh hh1)
    simp only [Sig]
    rw [specCov_sub (x h) i1 i2, hrF h hh]
    congr 1; funext ω
    by_cases hω : ω ∈ (Ch h : Set E)
    · simp [Set.indicator_of_mem hω]
    · simp [Set.indicator_of_notMem hω]
  have hSpos : ∀ h, 0 < h → h ≤ 1 → (Sig h (foldE h (f ηs))).PosDef := fun h hh hh1 =>
    specCov_grid_posDef hh (hFpos h hh) (integrableOn_foldE_of_bounds hc hlo hhi hs hfm hh hh1) (hmi h)
  have hS0pos : ∀ h, 0 < h → h ≤ 1 → (Sig h (foldE h (f η₀))).PosDef := fun h hh hh1 =>
    specCov_grid_posDef hh (hF0pos h hh) (integrableOn_foldE_of_bounds hc0 hlo0 hhi0 hs hfm0 hh hh1) (hmi h)
  have partA : ∀ h, 0 < h → h ≤ 1 →
      ∀ (Sg : ℝ → Matrix (Fin (nD h)) (Fin (nD h)) ℝ) (Dv : Matrix (Fin (nD h)) (Fin (nD h)) ℝ) (t₀ : ℝ),
        HasDerivAt Sg Dv t₀ → Sg t₀ = Sig h (foldE h (f ηs)) →
        ∫ y, deriv (fun t => Real.log (Density.mvGaussianPDFReal (Sg t) y)) t₀
            ∂(multivariateGaussian 0 (Sig h (foldE h (f η₀)))) =
          (1 / 2) * ((Sig h (foldE h (f ηs)))⁻¹ * Dv * (Sig h (foldE h (f ηs)))⁻¹ *
            Sig h (fun ω => rs h ω * foldE h (f ηs) ω)).trace := by
    intro h hh hh1 Sg Dv t₀ hd ht
    have hp : (Sg t₀).PosDef := ht ▸ hSpos h hh hh1
    rw [Density.integral_deriv_log_mvGaussianPDFReal hd hp (hS0pos h hh hh1).posSemidef, ht, hdiff h hh hh1]
  -- the trace identity
  have htrace : ∀ h, 0 < h → h ≤ 1 →
      ((Sig h (foldE h (f ηs)))⁻¹ * Sig h (fun ω => rs h ω * foldE h (f ηs) ω)).trace =
        ∫ ω in (Ch h : Set E), rs h ω * PiDiag (fun h => foldE h (f ηs)) T h ω := by
    intro h hh hh1
    have hint := integrableOn_foldE_of_bounds hc hlo hhi hs hfm hh hh1
    have hgF : IntegrableOn (fun ω => rs h ω * foldE h (f ηs) ω) (Ch h : Set E) := by
      rw [hrF h hh]
      exact (integrableOn_foldE_of_bounds hc0 hlo0 hhi0 hs hfm0 hh hh1).sub hint
    have := trace_specCov_eq_integral_gridChrist (F := fun h => foldE h (f ηs)) hh (hFpos h hh)
      (fun ω => foldE_neg_of_even hev ω) hint hgF (hmi h)
    simp only [Sig, x]
    rw [this]
    rfl
  refine ⟨hrm, ⟨Kr, hKr, hr⟩, fun h hh hh1 => ⟨hdiff h hh hh1, partA h hh hh1⟩, ?_⟩
  -- part (b)
  intro Δ ε hε
  have hT : ∀ h, ∀ t ∈ (fun h => if 0 < h then T h else ∅) h, t ∈ D ∧ ∃ k : Fin d → ℤ, t = latticePt d h k := by
    intro h t ht
    by_cases hh : 0 < h
    · simp only [hh, ite_true, T, Finset.mem_image, Finset.mem_univ, true_and] at ht
      obtain ⟨j, rfl⟩ := ht
      exact ⟨(hmD h hh _).2 ⟨j, rfl⟩, mD h j, (GaussianLean.latticePt_eq_smul_zE h _).symm⟩
    · simp [hh] at ht
  have hTfull : ∀ h, 0 < h → ∀ k : Fin d → ℤ, latticePt d h k ∈ D →
      latticePt d h k ∈ (fun h => if 0 < h then T h else ∅) h := by
    intro h hh k hk
    rw [GaussianLean.latticePt_eq_smul_zE] at hk ⊢
    obtain ⟨j, hj⟩ := (hmD h hh k).1 hk
    simp only [hh, ite_true, T, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨j, by rw [← hj]⟩
  set r' : ℝ → E → ℝ := fun h => if 0 < h ∧ h ≤ 1 then rs h else 0 with hr'def
  have hr'm : ∀ h, Measurable (r' h) := fun h => by
    simp only [hr'def]; split_ifs
    · exact hrm h
    · exact measurable_const
  have hr'b : ∀ h, ∀ ω ∈ (Ch h : Set E), |r' h ω| ≤ Kr * menv γ' ω := fun h ω hω => by
    simp only [hr'def]; split_ifs with hh
    · exact hr h hh.1 hh.2 ω hω
    · simp only [Pi.zero_apply, abs_zero]; exact mul_nonneg hKr (by unfold menv; positivity)
  obtain ⟨K, h₀, hh₀, hb⟩ := P3_prop_nuisbias_b_fold hD hD0 hfr hc hlo hhi hs hA hfm hf hf' _ hT hTfull hγ hKr r'
    hr'm hr'b ε hε
  refine ⟨K, min h₀ 1, lt_min hh₀ one_pos, fun h hh hhm Sg t₀ hd ht => ?_⟩
  have hh0 : h ≤ h₀ := hhm.trans (min_le_left _ _)
  have hh1 : h ≤ 1 := hhm.trans (min_le_right _ _)
  have hr'h : r' h = rs h := by simp only [hr'def, hh, hh1, and_self, ite_true]
  have hb' := hb h hh hh0
  rw [hr'h] at hb'
  have hPi : PiDiag (fun h => foldE h (f ηs)) (fun h => if 0 < h then T h else ∅) h =
      PiDiag (fun h => foldE h (f ηs)) T h := by
    funext ω; simp only [PiDiag, hh, ite_true]
  rw [hPi] at hb'
  refine ⟨(∫ ω in (Ch h : Set E), rs h ω * PiDiag (fun h => foldE h (f ηs)) T h ω) -
    (volume (closure D)).toReal / (2 * π) ^ finrank ℝ E * (∫ ω in (Ch h : Set E), rs h ω), ?_, hb'⟩
  have hS := hSpos h hh hh1
  have hinv : (Sig h (foldE h (f ηs)))⁻¹ * Sig h (foldE h (f ηs)) = 1 :=
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hS.det_pos.ne')
  rw [partA h hh hh1 Sg _ t₀ hd ht, hinv, Matrix.one_mul, htrace h hh hh1]
  ring

/-- The full grid design of `P3_prop_nuisbias_paper` exists for every bounded `D`: injective enumerations `m_h`
of `{m : hm ∈ D}`. -/
theorem exists_fullDesign {D : Set E} (hD : Bornology.IsBounded D) :
    ∃ (nD : ℝ → ℕ) (mD : ∀ h, Fin (nD h) → (Fin d → ℤ)), (∀ h, Function.Injective (mD h)) ∧
      ∀ h, 0 < h → ∀ k : Fin d → ℤ, h • zE k ∈ D ↔ k ∈ Set.range (mD h) := by
  classical
  let S : ℝ → Finset (Fin d → ℤ) := fun h =>
    if hh : 0 < h then (TaperChristoffel.finite_latticePt_mem hD hh).toFinset else ∅
  refine ⟨fun h => (S h).card, fun h j => ((S h).equivFin.symm j).1, fun h i j hij =>
    (S h).equivFin.symm.injective (Subtype.ext hij), fun h hh k => ?_⟩
  constructor
  · intro hk
    have hkS : k ∈ S h := by
      simp only [S, hh, dite_eq_left, Set.Finite.mem_toFinset, mem_ofPred_eq]
      rwa [GaussianLean.latticePt_eq_smul_zE]
    exact ⟨(S h).equivFin ⟨k, hkS⟩, by simp⟩
  · rintro ⟨j, rfl⟩
    have := ((S h).equivFin.symm j).2
    simp only [S, hh, dite_eq_left, Set.Finite.mem_toFinset, mem_ofPred_eq] at this
    rwa [GaussianLean.latticePt_eq_smul_zE] at this

end MLEJets.NuisBiasPaper
