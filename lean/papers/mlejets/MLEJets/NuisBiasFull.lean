import MLEJets.NuisBiasPaper
import GaussianLean.Traces.SpecCovTraceBounds
import GaussianLean.Traces.GramCompressionTrace
import GaussianLean.GaussianFields.Kernel
import GaussianLean.Traces.SpecCovLinear

/-!
# `prop:nuisbias` (a), (b), (c) for the concrete grid model

Source: `supp/part3.tex`, `prop:nuisbias` and its proof (`app:nuisance`).

Setting of `MLEJets.NuisBiasPaper.P3_prop_nuisbias_paper`: `T_h = D ∩ hℤ^d`, `Σ[w] = specCov(x)(w1_{C_h})`,
`Σ* = Σ[f_{*,h}]`, `Σ₀ = Σ[f_{0,h}]`, `r*_h = f_{0,h}/f_{*,h} - 1`, `Π*(ω,ω) = PiDiag`.

* `nuis_c_fixed`: at fixed `h`, for a symbol `s` with `|s| ≤ B` on `C_h` and any radius `ρ`,
  `|tr(Σ*⁻¹Σ[sf*]Σ*⁻¹Σ[r*f*])| ≤ BK C₀|B(0,ρ)| + (C₀∫_{C_h}s²)^{1/2}(C₀K²∫_{|ω|>ρ}m_{2γ'})^{1/2}`
  (the operator bounds `|tr(SΠRΠ)| ≤ ‖S‖tr(Π|R|Π)` on low frequencies and `≤ ‖ΠSΠ‖_HS‖ΠRΠ‖_HS` on high ones,
  via `abs_trace_specCov_le_sup`, `abs_trace_specCov_le_sqrt` and the trace identity).
* `P3_prop_nuisbias_c`: `prop:nuisbias`(c): `Δ_{h,jj} E ∂_jℓ_h(ϑ₀,η*) → 0`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.NuisBiasFull

open MeasureTheory Set Module Matrix GaussianLean GaussianLean.Poisson GaussianLean.TaperGrid
  GaussianLean.ShellEnvelope GaussianLean.FoldRatioBound GaussianLean.GridChristoffelTrace
  MLEJets.NuisBiasGrid MLEJets.NuisBiasLower MLEJets.NuisBiasPaper GaussianLean.Christoffel
open ProbabilityTheory Filter Topology
open scoped Real ENNReal InnerProductSpace

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

lemma ind_mul_eq {h : ℝ} {F g g' : E → ℝ} (hgg : ∀ ω ∈ (Ch h : Set E), g ω = g' ω) :
    (Ch h : Set E).indicator (fun ω => g ω * F ω) = fun ω => g' ω * (Ch h : Set E).indicator F ω := by
  funext ω
  by_cases hω : ω ∈ (Ch h : Set E)
  · simp [Set.indicator_of_mem hω, hgg ω hω]
  · simp [Set.indicator_of_notMem hω]

lemma menv_sq (γ : ℝ) (ω : E) : menv γ ω ^ 2 = menv (2 * γ) ω := by
  unfold menv
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  congr 1; push_cast; ring

/-- Tails of an integrable function: `∫_{|ω|>ρ} g → 0`. -/
lemma exists_tail_le {g : E → ℝ} (hg : Integrable g) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ : ℝ, ∫ ω, {ω : E | ρ < ‖ω‖}.indicator g ω ≤ ε := by
  have hlim : Tendsto (fun n : ℕ => ∫ ω, {ω : E | (n : ℝ) < ‖ω‖}.indicator g ω) atTop (𝓝 (∫ _ω : E, (0 : ℝ))) := by
    refine tendsto_integral_of_dominated_convergence (fun ω => ‖g ω‖) (fun n => ?_) hg.norm
      (fun n => Eventually.of_forall fun ω => ?_) (Eventually.of_forall fun ω => ?_)
    · exact (hg.indicator (measurableSet_lt measurable_const measurable_norm)).aestronglyMeasurable
    · by_cases h : ω ∈ {ω : E | (n : ℝ) < ‖ω‖}
      · rw [Set.indicator_of_mem h]
      · rw [Set.indicator_of_notMem h]; simp
    · obtain ⟨N, hN⟩ := exists_nat_ge ‖ω‖
      refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn => ?_
      have : ¬ ((n : ℝ) < ‖ω‖) := not_lt.2 (hN.trans (by exact_mod_cast hn))
      exact Set.indicator_of_notMem this _
  rw [integral_zero] at hlim
  obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds hε)).exists
  exact ⟨n, hn.le⟩

/-- **Fixed-`h` bound behind `prop:nuisbias`(c).** -/
theorem nuis_c_fixed [DecidableEq E] {h : ℝ} (hh : 0 < h) {n : ℕ} {m : Fin n → (Fin d → ℤ)}
    (hm : Function.Injective m) {F : ℝ → E → ℝ} (hpos : ∀ ω, 0 < F h ω) (hev : ∀ ω, F h (-ω) = F h ω)
    (hint : IntegrableOn (F h) (Ch h)) (hFm : Measurable (F h)) {C₀ : ℝ}
    (hP0 : ∀ ω, 0 ≤ (Christoffel.gridChrist F h (Finset.univ.image fun j => h • zE (m j)) (-ω)).toReal)
    (hPb : ∀ ω ∈ (Ch h : Set E),
      (Christoffel.gridChrist F h (Finset.univ.image fun j => h • zE (m j)) (-ω)).toReal ≤ C₀)
    {s r : E → ℝ} (hsm : Measurable s) (hrm : Measurable r) {B Kr γ : ℝ} (hB0 : 0 ≤ B) (hKr : 0 ≤ Kr)
    (hγ : 0 ≤ γ) (hγd : (d : ℝ) < 2 * γ) (hs : ∀ ω ∈ (Ch h : Set E), |s ω| ≤ B) (hr : ∀ ω ∈ (Ch h : Set E), |r ω| ≤ Kr * menv γ ω)
    (ρ : ℝ) :
    let Sig : (E → ℝ) → Matrix (Fin n) (Fin n) ℝ :=
      fun w => specCov volume (fun j => h • zE (m j)) ((Ch h : Set E).indicator w)
    |((Sig (F h))⁻¹ * Sig (fun ω => s ω * F h ω) * (Sig (F h))⁻¹ * Sig (fun ω => r ω * F h ω)).trace| ≤
      B * Kr * C₀ * volume.real (Metric.closedBall (0 : E) ρ) +
        Real.sqrt (C₀ * ∫ ω in (Ch h : Set E), s ω ^ 2) *
          Real.sqrt (C₀ * Kr ^ 2 * ∫ ω, {ω : E | ρ < ‖ω‖}.indicator (menv (2 * γ)) ω) := by
  intro Sig
  set x : Fin n → E := fun j => h • zE (m j)
  set Pi : E → ℝ := fun ω => (Christoffel.gridChrist F h (Finset.univ.image fun j => h • zE (m j)) (-ω)).toReal
  have hC := measurableSet_Ch (d := d) h
  have hCf := volume_Ch_ne_top (d := d) h
  set f₁ := (Ch h : Set E).indicator (F h) with hf₁
  have hf0 : ∀ ω, 0 ≤ f₁ ω := fun ω => Set.indicator_nonneg (fun ω _ => (hpos ω).le) ω
  have hf : Integrable f₁ := (integrable_indicator_iff hC).2 hint
  have hS : (Sig (F h)).PosDef := specCov_grid_posDef hh hpos hint hm
  have hC0 : 0 ≤ C₀ := by
    have h0 : (0 : E) ∈ (Ch h : Set E) := fun i => by
      simp only [PiLp.zero_apply, abs_zero]; positivity
    exact (hP0 0).trans (hPb 0 h0)
  have hm1 : ∀ ω : E, menv γ ω ≤ 1 := fun ω => menv_le_one hγ ω
  have hPim : Measurable Pi := ((measurable_gridChrist hFm _).comp measurable_neg).ennreal_toReal
  -- the pieces
  set sI := (Ch h : Set E).indicator s
  set L := Metric.closedBall (0 : E) ρ
  set U := {ω : E | ρ < ‖ω‖}
  have hL : MeasurableSet L := Metric.isClosed_closedBall.measurableSet
  have hU : MeasurableSet U := measurableSet_lt measurable_const measurable_norm
  set rL := (Ch h : Set E).indicator (L.indicator r)
  set rT := (Ch h : Set E).indicator (U.indicator r)
  have hsI : ∀ ω, |sI ω| ≤ B := fun ω => by
    by_cases hω : ω ∈ (Ch h : Set E)
    · simp only [sI, Set.indicator_of_mem hω]; exact hs ω hω
    · simp [sI, Set.indicator_of_notMem hω, hB0]
  have hrb : ∀ ω ∈ (Ch h : Set E), |r ω| ≤ Kr := fun ω hω =>
    (hr ω hω).trans (mul_le_of_le_one_right hKr (hm1 ω))
  have hrLb : ∀ ω, |rL ω| ≤ Kr := fun ω => by
    by_cases hω : ω ∈ (Ch h : Set E)
    · simp only [rL, Set.indicator_of_mem hω]
      by_cases h2 : ω ∈ L
      · rw [Set.indicator_of_mem h2]; exact hrb ω hω
      · simp [Set.indicator_of_notMem h2, hKr]
    · simp [rL, Set.indicator_of_notMem hω, hKr]
  have hrTb : ∀ ω, |rT ω| ≤ Kr := fun ω => by
    by_cases hω : ω ∈ (Ch h : Set E)
    · simp only [rT, Set.indicator_of_mem hω]
      by_cases h2 : ω ∈ U
      · rw [Set.indicator_of_mem h2]; exact hrb ω hω
      · simp [Set.indicator_of_notMem h2, hKr]
    · simp [rT, Set.indicator_of_notMem hω, hKr]
  have hsIm : Measurable sI := hsm.indicator hC
  have hrLm : Measurable rL := (hrm.indicator hL).indicator hC
  have hrTm : Measurable rT := (hrm.indicator hU).indicator hC
  -- integrability of `g f₁` for bounded measurable `g`
  have hbdd : ∀ g : E → ℝ, Measurable g → ∀ M, (∀ ω, |g ω| ≤ M) → Integrable (fun ω => g ω * f₁ ω) := by
    intro g hg M hM
    refine (hf.bdd_mul (c := M) hg.aestronglyMeasurable (Eventually.of_forall fun ω => ?_)).congr
      (Eventually.of_forall fun ω => rfl)
    rw [Real.norm_eq_abs]; exact hM ω
  have hbddOn : ∀ g : E → ℝ, Measurable g → ∀ M, (∀ ω, |g ω| ≤ M) →
      IntegrableOn (fun ω => g ω * F h ω) (Ch h) := by
    intro g hg M hM
    have := hbdd g hg M hM
    rw [← integrable_indicator_iff hC]
    refine this.congr (Eventually.of_forall fun ω => ?_)
    by_cases hω : ω ∈ (Ch h : Set E)
    · simp [f₁, Set.indicator_of_mem hω]
    · simp [f₁, Set.indicator_of_notMem hω]
  -- trace identity in the `f₁` form
  have htr : ∀ g : E → ℝ, Measurable g → ∀ M, (∀ ω, |g ω| ≤ M) →
      ((Sig (F h))⁻¹ * specCov volume x (fun ω => g ω * f₁ ω)).trace = ∫ ω in (Ch h : Set E), g ω * Pi ω := by
    intro g hg M hM
    have e := trace_specCov_eq_integral_gridChrist (F := F) hh hpos hev hint (hbddOn g hg M hM) hm
    rw [ind_mul_eq (g' := g) (fun _ _ => rfl)] at e
    exact e
  -- rewrite the two specCov arguments
  have eS : Sig (fun ω => s ω * F h ω) = specCov volume x (fun ω => sI ω * f₁ ω) := by
    simp only [Sig]; rw [ind_mul_eq (g' := sI) fun ω hω => by simp [sI, Set.indicator_of_mem hω]]
  have eR : Sig (fun ω => r ω * F h ω) =
      specCov volume x (fun ω => rL ω * f₁ ω) + specCov volume x (fun ω => rT ω * f₁ ω) := by
    simp only [Sig]
    rw [ind_mul_eq (g' := fun ω => rL ω - (-1) * rT ω) fun ω hω => ?_]
    · rw [show (fun ω => (rL ω - (-1) * rT ω) * f₁ ω) =
          fun ω => rL ω * f₁ ω - (-1) * (rT ω * f₁ ω) by funext ω; ring,
        specCov_sub' x (hbdd _ hrLm _ hrLb) ((hbdd _ hrTm _ hrTb).const_mul _), specCov_const_mul,
        neg_one_smul, sub_neg_eq_add]
    · simp only [rL, rT, Set.indicator_of_mem hω]
      by_cases h2 : ω ∈ L
      · have h3 : ω ∉ U := fun h3 => by
          simp only [U, Set.mem_ofPred_eq] at h3
          simp only [L, Metric.mem_closedBall, dist_zero_right] at h2; linarith
        simp [Set.indicator_of_mem h2, Set.indicator_of_notMem h3]
      · have h3 : ω ∈ U := by
          simp only [L, Metric.mem_closedBall, dist_zero_right, not_le] at h2; exact h2
        simp [Set.indicator_of_notMem h2, Set.indicator_of_mem h3]
  rw [eS, eR, Matrix.mul_add, trace_add]
  have hSg : Sig (F h) = specCov volume x f₁ := rfl
  rw [hSg] at hS ⊢
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · -- low frequencies
    have h1 := abs_trace_specCov_le_sup x hf0 hf hS hsI (hbdd _ hsIm _ hsI) (hbdd _ hrLm _ hrLb)
    rw [htr (fun ω => |rL ω|) hrLm.abs Kr (fun ω => by rw [abs_abs]; exact hrLb ω)] at h1
    refine h1.trans ?_
    rw [mul_assoc B, mul_assoc B]
    refine mul_le_mul_of_nonneg_left ?_ hB0
    have hpt : ∀ ω ∈ (Ch h : Set E), |rL ω| * Pi ω ≤ L.indicator (fun _ => Kr * C₀) ω := by
      intro ω hω
      by_cases h2 : ω ∈ L
      · rw [Set.indicator_of_mem h2]
        exact mul_le_mul (hrLb ω) (hPb ω hω) (hP0 ω) hKr
      · have : rL ω = 0 := by simp [rL, Set.indicator_of_mem hω, Set.indicator_of_notMem h2]
        rw [Set.indicator_of_notMem h2, this, abs_zero, zero_mul]
    have hIL : Integrable (L.indicator fun _ : E => Kr * C₀) :=
      (integrable_indicator_iff hL).2 (integrableOn_const (measure_closedBall_lt_top).ne)
    calc ∫ ω in (Ch h : Set E), |rL ω| * Pi ω ≤ ∫ ω in (Ch h : Set E), L.indicator (fun _ => Kr * C₀) ω := by
          refine setIntegral_mono_on ?_ hIL.integrableOn hC hpt
          refine integrableOn_of_bound_on hC hCf (hrLm.abs.mul hPim) (M := Kr * C₀) fun ω hω => ?_
          rw [abs_mul, abs_abs, abs_of_nonneg (hP0 ω)]
          exact mul_le_mul (hrLb ω) (hPb ω hω) (hP0 ω) hKr
      _ ≤ ∫ ω, L.indicator (fun _ => Kr * C₀) ω :=
          setIntegral_le_integral hIL (Eventually.of_forall fun ω =>
            Set.indicator_nonneg (fun _ _ => mul_nonneg hKr hC0) ω)
      _ = Kr * C₀ * volume.real L := by
          rw [integral_indicator hL, setIntegral_const, smul_eq_mul, mul_comm]
  · -- high frequencies
    have hs2 : ∀ ω, |sI ω ^ 2| ≤ B ^ 2 := fun ω => by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hsI ω) 2
    have hr2 : ∀ ω, |rT ω ^ 2| ≤ Kr ^ 2 := fun ω => by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hrTb ω) 2
    have h1 := abs_trace_specCov_le_sqrt x hf0 hf hS (hbdd _ hsIm _ hsI) (hbdd _ (hsIm.pow_const 2) _ hs2)
      (hbdd _ hrTm _ hrTb) (hbdd _ (hrTm.pow_const 2) _ hr2)
    rw [htr _ (hsIm.pow_const 2) _ hs2, htr _ (hrTm.pow_const 2) _ hr2] at h1
    refine h1.trans (mul_le_mul (Real.sqrt_le_sqrt ?_) (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _))
    · rw [← integral_const_mul]
      refine setIntegral_mono_on ?_ ?_ hC fun ω hω => ?_
      · refine integrableOn_of_bound_on hC hCf ((hsIm.pow_const 2).mul hPim) (M := B ^ 2 * C₀) fun ω hω => ?_
        rw [abs_mul, abs_of_nonneg (hP0 ω)]
        exact mul_le_mul (hs2 ω) (hPb ω hω) (hP0 ω) (sq_nonneg _)
      · refine integrableOn_of_bound_on hC hCf ((hsm.pow_const 2).const_mul C₀) (M := C₀ * B ^ 2)
          fun ω hω => ?_
        rw [abs_mul, abs_of_nonneg hC0, abs_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hs ω hω) 2) hC0
      · have : sI ω = s ω := by simp [sI, Set.indicator_of_mem hω]
        rw [this, mul_comm C₀]
        exact mul_le_mul_of_nonneg_left (hPb ω hω) (sq_nonneg _)
    · have hIU : Integrable (U.indicator (menv (d := d) (2 * γ))) :=
        (show Integrable (menv (d := d) (2 * γ)) from
          integrable_one_add_norm (by simpa using hγd)).indicator hU
      have hnn : ∀ ω, 0 ≤ C₀ * Kr ^ 2 * U.indicator (menv (d := d) (2 * γ)) ω := fun ω =>
        mul_nonneg (by positivity) (Set.indicator_nonneg (fun ω _ => menv_nonneg _ ω) ω)
      calc ∫ ω in (Ch h : Set E), rT ω ^ 2 * Pi ω
          ≤ ∫ ω in (Ch h : Set E), C₀ * Kr ^ 2 * U.indicator (menv (d := d) (2 * γ)) ω := by
            refine setIntegral_mono_on ?_ (hIU.const_mul _).integrableOn hC fun ω hω => ?_
            · refine integrableOn_of_bound_on hC hCf ((hrTm.pow_const 2).mul hPim) (M := Kr ^ 2 * C₀)
                fun ω hω => ?_
              rw [abs_mul, abs_of_nonneg (hP0 ω)]
              exact mul_le_mul (hr2 ω) (hPb ω hω) (hP0 ω) (sq_nonneg _)
            · by_cases h2 : ω ∈ U
              · have e : rT ω = r ω := by simp [rT, Set.indicator_of_mem hω, Set.indicator_of_mem h2]
                rw [e, Set.indicator_of_mem h2, ← menv_sq]
                have hr' : r ω ^ 2 ≤ Kr ^ 2 * menv γ ω ^ 2 := by
                  rw [← mul_pow, ← sq_abs]
                  exact pow_le_pow_left₀ (abs_nonneg _) (hr ω hω) 2
                calc r ω ^ 2 * Pi ω ≤ (Kr ^ 2 * menv γ ω ^ 2) * C₀ :=
                      mul_le_mul hr' (hPb ω hω) (hP0 ω) (by positivity)
                  _ = C₀ * Kr ^ 2 * menv γ ω ^ 2 := by ring
              · have e : rT ω = 0 := by simp [rT, Set.indicator_of_mem hω, Set.indicator_of_notMem h2]
                rw [e]; simpa using hnn ω
        _ ≤ ∫ ω, C₀ * Kr ^ 2 * U.indicator (menv (d := d) (2 * γ)) ω :=
            setIntegral_le_integral (hIU.const_mul _) (Eventually.of_forall hnn)
        _ = C₀ * Kr ^ 2 * ∫ ω, U.indicator (menv (d := d) (2 * γ)) ω := integral_const_mul _ _

/-- **`prop:nuisbias`(c)** on the concrete grid model: for a jet coordinate with score symbol `s_h` at
`(ϑ₀, η*)` (`∂_jΣ* = Σ[s_hf_{*,h}]`), `|s_h| ≤ B` on `C_h` (`lem:pc-symb`(a) from (B1), `m_j ≤ 1`), and norming
`Δ_h → 0` with `Δ_h²∫_{C_h}s_h² ≤ C_Δ` (`ass:C`: `Δ_{h,jj} = Ĩ_{h,jj}^{-1/2}`, `∫_{C_h}m_j² ≤ CĨ_{h,jj}`, which forces
`Ĩ_{h,jj} → ∞`): `E Z_{h,j}(η*) = Δ_h E ∂_jℓ_h(ϑ₀,η*) → 0` under `P₀`. -/
theorem P3_prop_nuisbias_c {D : Set E} (hD : Bornology.IsBounded D) (hD0 : 0 < (volume (closure D)).toReal)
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
    (hfm0 : Measurable (f η₀))
    (sj : ℝ → E → ℝ) (hsjm : ∀ h, Measurable (sj h)) {B : ℝ}
    (hsjB : ∀ h, 0 < h → h ≤ 1 → ∀ ω ∈ (Ch h : Set E), |sj h ω| ≤ B)
    (Δ : ℝ → ℝ) (hΔ : Tendsto Δ (𝓝[>] 0) (𝓝 0)) {CΔ : ℝ}
    (hΔs : ∀ h, 0 < h → h ≤ 1 → Δ h ^ 2 * ∫ ω in (Ch h : Set E), sj h ω ^ 2 ≤ CΔ) :
    let x : ∀ h, Fin (nD h) → E := fun h j => h • zE (mD h j)
    let Sig : ∀ h : ℝ, (E → ℝ) → Matrix (Fin (nD h)) (Fin (nD h)) ℝ := fun h w => specCov volume (x h) ((Ch h : Set E).indicator w)
    ∀ ε > 0, ∃ h₀ > 0, ∀ h, 0 < h → h ≤ h₀ →
      ∀ (Sg : ℝ → Matrix (Fin (nD h)) (Fin (nD h)) ℝ) (t₀ : ℝ),
        HasDerivAt Sg (Sig h (fun ω => sj h ω * foldE h (f ηs) ω)) t₀ → Sg t₀ = Sig h (foldE h (f ηs)) →
        |Δ h * ∫ y, deriv (fun t => Real.log (Density.mvGaussianPDFReal (Sg t) y)) t₀
            ∂(multivariateGaussian 0 (Sig h (foldE h (f η₀))))| ≤ ε := by
  intro x Sig ε hε
  letI : DecidableEq E := Classical.decEq E
  have hγ : 0 ≤ γ' := by have := Nat.cast_nonneg (α := ℝ) d; linarith
  obtain ⟨hrm, ⟨Kr, hKr, hr⟩, hpa, -⟩ := P3_prop_nuisbias_paper hD hD0 hfr nD mD hmi hmD f hH' fJ hγ' hCN hposH
    hJ hbJ h0 hs' hc hlo hhi hs hA hfm hf hf' hev hfm0
  obtain ⟨hCF, hpos, hmeas, hratio, hg⟩ := MLEJets.Bridge.p3PcFactsHyp_foldE hc hlo hhi hs hA hfm hf hf'
  obtain ⟨⟨C₀, hC₀, hb⟩, -⟩ := christoffel_grid_periodic hD hD0 _ hCF hpos hmeas
    (fun h _ q ω => foldE_add_dual h (f ηs) q ω) hratio hg
  set B' := max B 0
  set CΔ' := max CΔ 0
  -- the tail radius
  set τ := ε ^ 2 / ((C₀ * CΔ') * (C₀ * Kr ^ 2) + 1) with hτ
  have hτ0 : 0 < τ := by positivity
  have hIm : Integrable (menv (d := d) (2 * γ')) := integrable_one_add_norm (by simpa using hγ')
  obtain ⟨ρ, hρ⟩ := exists_tail_le hIm hτ0
  set Vρ := volume.real (Metric.closedBall (0 : E) ρ)
  set Lc := B' * Kr * C₀ * Vρ
  have hLc : 0 ≤ Lc := by positivity
  obtain ⟨δ, hδ, hδΔ⟩ := Metric.tendsto_nhdsWithin_nhds.1 hΔ (ε / (Lc + 1)) (by positivity)
  refine ⟨min (δ / 2) 1, by positivity, fun h hh hhm Sg t₀ hd ht => ?_⟩
  have hh1 : h ≤ 1 := hhm.trans (min_le_right _ _)
  have hhδ : h < δ := (hhm.trans (min_le_left _ _)).trans_lt (by linarith)
  have hΔh : |Δ h| < ε / (Lc + 1) := by
    have := hδΔ (Set.mem_Ioi.2 hh) (by rw [Real.dist_eq, sub_zero, abs_of_pos hh]; exact hhδ)
    rwa [Real.dist_eq, sub_zero] at this
  rw [(hpa h hh hh1).2 Sg _ t₀ hd ht]
  -- fixed-`h` bound
  have hT : ∀ t ∈ (Finset.univ.image fun j => h • zE (mD h j)), t ∈ D ∧ ∃ k : Fin d → ℤ, t = latticePt d h k := by
    intro t ht
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at ht
    obtain ⟨j, rfl⟩ := ht
    exact ⟨(hmD h hh _).2 ⟨j, rfl⟩, mD h j, (GaussianLean.latticePt_eq_smul_zE h _).symm⟩
  have hPb : ∀ ω ∈ (Ch h : Set E), (Christoffel.gridChrist (fun h => foldE h (f ηs)) h
      (Finset.univ.image fun j => h • zE (mD h j)) (-ω)).toReal ≤ C₀ := fun ω _ =>
    ENNReal.toReal_le_of_le_ofReal hC₀ (gridChrist_le (hpos h hh _).le fun a N hN hN' =>
      hb h hh hh1 _ hT a N hN hN' _)
  have key := nuis_c_fixed (F := fun h => foldE h (f ηs)) hh (hmi h) (hpos h hh) (fun ω => foldE_neg_of_even hev ω)
    (integrableOn_foldE_of_bounds hc hlo hhi hs hfm hh hh1) (hmeas h) (fun ω => ENNReal.toReal_nonneg) hPb
    (hsjm h) (hrm h) (le_max_right B 0) hKr hγ hγ' (fun ω hω => (hsjB h hh hh1 ω hω).trans (le_max_left _ _))
    (hr h hh hh1) ρ
  simp only at key
  set X := Real.sqrt (C₀ * ∫ ω in (Ch h : Set E), sj h ω ^ 2)
  set Y := Real.sqrt (C₀ * Kr ^ 2 * ∫ ω, {ω : E | ρ < ‖ω‖}.indicator (menv (2 * γ')) ω)
  have hX : |Δ h| * X ≤ Real.sqrt (C₀ * CΔ') := by
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (sq_nonneg _)]
    refine Real.sqrt_le_sqrt ?_
    have := hΔs h hh hh1
    calc Δ h ^ 2 * (C₀ * ∫ ω in (Ch h : Set E), sj h ω ^ 2) = C₀ * (Δ h ^ 2 * ∫ ω in (Ch h : Set E), sj h ω ^ 2) := by ring
      _ ≤ C₀ * CΔ' := mul_le_mul_of_nonneg_left (this.trans (le_max_left _ _)) hC₀
  have hY : Y ≤ Real.sqrt (C₀ * Kr ^ 2 * τ) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hρ (by positivity))
  have hXY : |Δ h| * (X * Y) ≤ ε := by
    calc |Δ h| * (X * Y) = (|Δ h| * X) * Y := by ring
      _ ≤ Real.sqrt (C₀ * CΔ') * Real.sqrt (C₀ * Kr ^ 2 * τ) :=
          mul_le_mul hX hY (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = Real.sqrt ((C₀ * CΔ') * (C₀ * Kr ^ 2 * τ)) := (Real.sqrt_mul (by positivity) _).symm
      _ ≤ Real.sqrt (ε ^ 2) := by
          refine Real.sqrt_le_sqrt ?_
          have hden : 0 < (C₀ * CΔ') * (C₀ * Kr ^ 2) + 1 := by positivity
          have e : (C₀ * CΔ') * (C₀ * Kr ^ 2 * τ) = ε ^ 2 * ((C₀ * CΔ') * (C₀ * Kr ^ 2)) /
              ((C₀ * CΔ') * (C₀ * Kr ^ 2) + 1) := by rw [hτ]; field_simp
          rw [e, div_le_iff₀ hden]
          nlinarith [sq_nonneg ε]
      _ = ε := Real.sqrt_sq hε.le
  have hL : |Δ h| * Lc ≤ ε := by
    calc |Δ h| * Lc ≤ ε / (Lc + 1) * Lc := mul_le_mul_of_nonneg_right hΔh.le hLc
      _ ≤ ε := by
          rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
  rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  calc |Δ h| * (1 / 2 * |_|) ≤ |Δ h| * (1 / 2 * (Lc + X * Y)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left key (by norm_num)) (abs_nonneg _)
    _ = (|Δ h| * Lc + |Δ h| * (X * Y)) / 2 := by ring
    _ ≤ ε := by linarith

/-! ### `prop:nuisbias`(a) in operator form -/

lemma integral_withDensity_ofReal_eq {f₁ : E → ℝ} (hf0 : ∀ ω, 0 ≤ f₁ ω) (hfm : Measurable f₁) (G : E → ℝ) :
    ∫ ω, G ω ∂(volume.withDensity fun ω => ENNReal.ofReal (f₁ ω)) = ∫ ω, f₁ ω * G ω := by
  have := integral_withDensity_eq_integral_smul (μ := volume) (f := fun ω => (f₁ ω).toNNReal)
    hfm.real_toNNReal G
  simp only [NNReal.smul_def, Real.coe_toNNReal _ (hf0 _), smul_eq_mul] at this
  exact this

/-- Entries of a multiplication operator in the spectral vectors: `⟪ρe_{x_j}, e_{x_k}⟫_{L²(μ)} = Σ[ρF]_{jk}`,
`dμ = F1_{C_h}dω`. -/
lemma inner_mulOp_spectralVec {h : ℝ} {F : E → ℝ} (hF0 : ∀ ω, 0 ≤ F ω) (hFm : Measurable F)
    (μ : Measure E) [IsFiniteMeasure μ] (hμ : μ = volume.withDensity fun ω => ENNReal.ofReal ((Ch h : Set E).indicator F ω))
    {ρ : E → ℝ} (hρ : AEStronglyMeasurable ρ μ) {M : ℝ} (hB : ∀ᵐ ω ∂μ, |ρ ω| ≤ M) {n : ℕ} (x : Fin n → E)
    (j k : Fin n) :
    ⟪mulOp μ hρ hB (spectralVec μ (x j)), spectralVec μ (x k)⟫_ℝ =
      specCov volume x (fun ω => ρ ω * (Ch h : Set E).indicator F ω) j k := by
  have hC := measurableSet_Ch (d := d) h
  rw [inner_mulOp_left]
  have e1 : ∫ ω, ρ ω * ⟪(spectralVec μ (x j) : E → ℂ) ω, (spectralVec μ (x k) : E → ℂ) ω⟫_ℝ ∂μ =
      ∫ ω, ρ ω * Real.cos ⟪ω, x j - x k⟫_ℝ ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [spectralVec_ae μ (x j), spectralVec_ae μ (x k)] with ω h1 h2
    rw [h1, h2, real_inner_spectralExp]
  rw [e1, hμ, integral_withDensity_ofReal_eq (fun ω => Set.indicator_nonneg (fun ω _ => hF0 ω) ω)
    (hFm.indicator hC)]
  simp only [specCov, Matrix.of_apply]
  congr 1; funext ω; ring

/-- **`prop:nuisbias`(a), operator form, at fixed `h`.** In `L²(μ)`, `dμ = f_{*,h}1_{C_h}dω` (a real Hilbert
space), with `e_j = e^{i⟨·,x_j⟩}`, `Π* = P_K` the orthogonal projection onto `K = span{e_j}`, `S*_v`, `R*` the
multiplication operators by `s_v1_{C_h}` and `r*1_{C_h}`: if `Σ₀ - Σ* = Σ[r*f*]` and the path has `∂Σ = Σ[s_vf*]`,
then `E_{N(0,Σ₀)}∂ℓ = ½tr(S*_vΠ*R*Π*)`, the trace being that of the finite-rank operator, `tr_K(P_KS*_vP_K·P_KR*P_K)`. -/
theorem nuis_a_operator {h : ℝ} (hh : 0 < h) {n : ℕ} {m : Fin n → (Fin d → ℤ)} (hm : Function.Injective m)
    {F : E → ℝ} (hpos : ∀ ω, 0 < F ω) (hFm : Measurable F) (hint : IntegrableOn F (Ch h))
    (μ : Measure E) [IsFiniteMeasure μ] (hμ : μ = volume.withDensity fun ω => ENNReal.ofReal ((Ch h : Set E).indicator F ω))
    (K : Submodule ℝ (Lp ℂ 2 μ)) [FiniteDimensional ℝ K]
    (hK : K = Submodule.span ℝ (Set.range fun j => spectralVec μ (h • zE (m j))))
    {sv r : E → ℝ} {Ms Mr : ℝ} (hsμ : AEStronglyMeasurable ((Ch h : Set E).indicator sv) μ)
    (hsB : ∀ᵐ ω ∂μ, |(Ch h : Set E).indicator sv ω| ≤ Ms)
    (hrμ : AEStronglyMeasurable ((Ch h : Set E).indicator r) μ)
    (hrB : ∀ᵐ ω ∂μ, |(Ch h : Set E).indicator r ω| ≤ Mr)
    {S₀ : Matrix (Fin n) (Fin n) ℝ} (hS₀ : S₀.PosSemidef)
    (hR : S₀ - specCov volume (fun j => h • zE (m j)) ((Ch h : Set E).indicator F) =
      specCov volume (fun j => h • zE (m j)) ((Ch h : Set E).indicator fun ω => r ω * F ω))
    (Sg : ℝ → Matrix (Fin n) (Fin n) ℝ) (t₀ : ℝ)
    (hd : HasDerivAt Sg (specCov volume (fun j => h • zE (m j)) ((Ch h : Set E).indicator fun ω => sv ω * F ω)) t₀)
    (ht : Sg t₀ = specCov volume (fun j => h • zE (m j)) ((Ch h : Set E).indicator F)) :
    ∫ y, deriv (fun t => Real.log (Density.mvGaussianPDFReal (Sg t) y)) t₀ ∂(multivariateGaussian 0 S₀) =
      (1 / 2) * LinearMap.trace ℝ K ((compression K (mulOp μ hsμ hsB) ∘L compression K (mulOp μ hrμ hrB) :
        K →L[ℝ] K) : K →ₗ[ℝ] K) := by
  set x : Fin n → E := fun j => h • zE (m j)
  set e : Fin n → Lp ℂ 2 μ := fun j => spectralVec μ (x j)
  have hF0 : ∀ ω, 0 ≤ F ω := fun ω => (hpos ω).le
  have hS := specCov_grid_posDef hh hpos hint hm
  have hgram : (Matrix.of fun s t => ⟪e s, e t⟫_ℝ) = specCov volume x ((Ch h : Set E).indicator F) := by
    ext j k
    simp only [e, Matrix.of_apply]
    rw [real_inner_spectralVec, spectralCov, hμ, integral_withDensity_ofReal_eq
      (fun ω => Set.indicator_nonneg (fun ω _ => hF0 ω) ω) (hFm.indicator (measurableSet_Ch (d := d) h))]
    simp only [specCov, Matrix.of_apply]
    congr 1; funext ω; ring
  have hM : ∀ (g : E → ℝ) (hg : AEStronglyMeasurable ((Ch h : Set E).indicator g) μ) (M : ℝ)
      (hgB : ∀ᵐ ω ∂μ, |(Ch h : Set E).indicator g ω| ≤ M),
      (Matrix.of fun s t => ⟪mulOp μ hg hgB (e s), e t⟫_ℝ) =
        specCov volume x ((Ch h : Set E).indicator fun ω => g ω * F ω) := by
    intro g hg M hgB
    ext j k
    rw [Matrix.of_apply, inner_mulOp_spectralVec hF0 hFm μ hμ hg hgB x j k,
      ind_mul_eq (g' := (Ch h : Set E).indicator g) fun ω hω => by simp [Set.indicator_of_mem hω]]
  have hli : LinearIndependent ℝ e := by
    refine Matrix.linearIndependent_of_posDef_gram (𝕜 := ℝ) ?_
    have : Matrix.gram ℝ e = Matrix.of fun s t => ⟪e s, e t⟫_ℝ := by ext s t; simp [Matrix.gram]
    rw [this, hgram]; exact hS
  rw [Density.integral_deriv_log_mvGaussianPDFReal hd (ht ▸ hS) hS₀, ht, hR,
    ← trace_gram_eq_trace_compression hli K hK, hgram, hM sv hsμ Ms hsB, hM r hrμ Mr hrB]

lemma integrableOn_mul_of_bound {h : ℝ} {F g : E → ℝ} (hF : IntegrableOn F (Ch h)) (hg : Measurable g) {M : ℝ}
    (hM : ∀ ω ∈ (Ch h : Set E), |g ω| ≤ M) : IntegrableOn (fun ω => g ω * F ω) (Ch h) := by
  refine (hF.bdd_mul (c := M) hg.aestronglyMeasurable ?_).congr (Eventually.of_forall fun ω => rfl)
  exact (ae_restrict_iff' (measurableSet_Ch h)).2 (Eventually.of_forall fun ω hω => by
    rw [Real.norm_eq_abs]; exact hM ω hω)

/-- **`prop:nuisbias` (a), (b), (c)** on the concrete grid model `T_h = D ∩ hℤ^d`, `Σ[w] = specCov(x_h)(w1_{C_h})`,
`r*_h = f_{0,h}/f_{*,h} - 1`, with jet score symbols `s_{j,h}` at `(ϑ₀,η*)` (`∂_jΣ* = Σ[s_{j,h}f_{*,h}]`) and
diagonal norming `Δ_{h,jj}`:
1. the conclusions of `P3_prop_nuisbias_paper`: `r*_h` measurable, `|r*_h| ≤ Km_{γ'}` on `C_h`, (a) in matrix form,
   (b) `ΔE∂_τℓ = ½Δ{c_D∫_{C_h}r*_h + Err}`, `|Err| ≤ ε∫_{C_h}m_{γ'} + K_ε`, `c_D = |D̄|/(2π)^d`;
2. (a) in operator form: for `v = Δ_hu`, `E uᵀZ_h(η*) = E ∂_vℓ = ½tr(S*_vΠ*R*Π*)` in `L²(f_{*,h}1_{C_h})`,
   `Π* = P_K`, `K = span{e^{i⟨·,x_j⟩}}`, `S*_v`, `R*` multiplication by `s_v = ∑_j v_js_{j,h}` and `r*_h`;
3. (c) `E Z_{h,j}(η*) = Δ_{h,jj}E∂_jℓ → 0` for every jet coordinate `j`. -/
theorem P3_prop_nuisbias_full {D : Set E} (hD : Bornology.IsBounded D) (hD0 : 0 < (volume (closure D)).toReal)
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
    (hfm0 : Measurable (f η₀))
    {p : ℕ} (sJ : Fin p → ℝ → E → ℝ) (hsJm : ∀ j h, Measurable (sJ j h)) {B : ℝ}
    (hsJB : ∀ j h, 0 < h → h ≤ 1 → ∀ ω ∈ (Ch h : Set E), |sJ j h ω| ≤ B)
    (Δ : ℝ → Fin p → ℝ) (hΔ : ∀ j, Tendsto (fun h => Δ h j) (𝓝[>] 0) (𝓝 0)) {CΔ : ℝ}
    (hΔs : ∀ j h, 0 < h → h ≤ 1 → Δ h j ^ 2 * ∫ ω in (Ch h : Set E), sJ j h ω ^ 2 ≤ CΔ) :
    let x : ∀ h, Fin (nD h) → E := fun h j => h • zE (mD h j)
    let Sig : ∀ h : ℝ, (E → ℝ) → Matrix (Fin (nD h)) (Fin (nD h)) ℝ := fun h w => specCov volume (x h) ((Ch h : Set E).indicator w)
    let rs : ℝ → E → ℝ := fun h ω => foldE h (f η₀) ω / foldE h (f ηs) ω - 1
    let T : ℝ → Finset E := fun h => @Finset.image _ _ (Classical.decEq E) (x h) Finset.univ
    ((∀ h, Measurable (rs h)) ∧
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
          |Err| ≤ ε * (∫ ω in (Ch h : Set E), menv γ' ω) + K)) ∧
    (∀ h, 0 < h → h ≤ 1 → ∀ u : Fin p → ℝ,
      ∀ (μ : Measure E) [IsFiniteMeasure μ],
        μ = volume.withDensity (fun ω => ENNReal.ofReal ((Ch h : Set E).indicator (foldE h (f ηs)) ω)) →
      ∀ (K : Submodule ℝ (Lp ℂ 2 μ)) [FiniteDimensional ℝ K],
        K = Submodule.span ℝ (Set.range fun j => spectralVec μ (x h j)) →
      ∀ {Ms Mr : ℝ}
        (hsμ : AEStronglyMeasurable ((Ch h : Set E).indicator (fun ω => ∑ j, Δ h j * u j * sJ j h ω)) μ)
        (hsB : ∀ᵐ ω ∂μ, |(Ch h : Set E).indicator (fun ω => ∑ j, Δ h j * u j * sJ j h ω) ω| ≤ Ms)
        (hrμ : AEStronglyMeasurable ((Ch h : Set E).indicator (rs h)) μ)
        (hrB : ∀ᵐ ω ∂μ, |(Ch h : Set E).indicator (rs h) ω| ≤ Mr)
        (Sg : ℝ → Matrix (Fin (nD h)) (Fin (nD h)) ℝ) (t₀ : ℝ),
        HasDerivAt Sg (∑ j, (Δ h j * u j) • Sig h (fun ω => sJ j h ω * foldE h (f ηs) ω)) t₀ →
        Sg t₀ = Sig h (foldE h (f ηs)) →
        ∫ y, deriv (fun t => Real.log (Density.mvGaussianPDFReal (Sg t) y)) t₀
            ∂(multivariateGaussian 0 (Sig h (foldE h (f η₀)))) =
          (1 / 2) * LinearMap.trace ℝ K ((compression K (mulOp μ hsμ hsB) ∘L compression K (mulOp μ hrμ hrB) :
            K →L[ℝ] K) : K →ₗ[ℝ] K)) ∧
    (∀ j, ∀ ε > 0, ∃ h₀ > 0, ∀ h, 0 < h → h ≤ h₀ →
      ∀ (Sg : ℝ → Matrix (Fin (nD h)) (Fin (nD h)) ℝ) (t₀ : ℝ),
        HasDerivAt Sg (Sig h (fun ω => sJ j h ω * foldE h (f ηs) ω)) t₀ → Sg t₀ = Sig h (foldE h (f ηs)) →
        |Δ h j * ∫ y, deriv (fun t => Real.log (Density.mvGaussianPDFReal (Sg t) y)) t₀
            ∂(multivariateGaussian 0 (Sig h (foldE h (f η₀))))| ≤ ε) := by
  intro x Sig rs T
  have hpaper := P3_prop_nuisbias_paper hD hD0 hfr nD mD hmi hmD f hH' fJ hγ' hCN hposH hJ hbJ h0 hs' hc hlo hhi hs
    hA hfm hf hf' hev hfm0
  have hpa := hpaper.2.2.1
  refine ⟨hpaper, ?_, fun j => P3_prop_nuisbias_c hD hD0 hfr nD mD hmi hmD f hH' fJ hγ' hCN hposH hJ hbJ h0 hs'
    hc hlo hhi hs hA hfm hf hf' hev hfm0 (sJ j) (hsJm j) (hsJB j) (fun h => Δ h j) (hΔ j) (hΔs j)⟩
  -- (a), operator form
  intro h hh hh1 u μ _ hμ K _ hK Ms Mr hsμ hsB hrμ hrB Sg t₀ hd ht
  have hγ : 0 ≤ γ' := by have := Nat.cast_nonneg (α := ℝ) d; linarith
  have hC := measurableSet_Ch (d := d) h
  -- positivity of `Σ₀`
  set M := CN * ‖η₀ - ηs‖ * Real.exp (CN * ‖η₀ - ηs‖)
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
  have hS0 : (Sig h (foldE h (f η₀))).PosDef :=
    specCov_grid_posDef hh (fun ω => foldSum_pos hc0 hlo0 hhi0 hs hh _)
      (integrableOn_foldE_of_bounds hc0 hlo0 hhi0 hs hfm0 hh hh1) (hmi h)
  have hint := integrableOn_foldE_of_bounds hc hlo hhi hs hfm hh hh1
  have hFm : Measurable (foldE (d := d) h (f ηs)) :=
    (measurable_foldSum hfm h).comp (PiLp.continuous_ofLp 2 _).measurable
  -- `∑_j v_j Σ[s_jf*] = Σ[s_vf*]`
  have hsum : ∑ j, (Δ h j * u j) • Sig h (fun ω => sJ j h ω * foldE h (f ηs) ω) =
      Sig h (fun ω => (∑ j, Δ h j * u j * sJ j h ω) * foldE h (f ηs) ω) := by
    simp only [Sig]
    rw [← specCov_finsetSum _ _ _ _ fun j _ => (integrable_indicator_iff hC).2
      (integrableOn_mul_of_bound hint (hsJm j h) (hsJB j h hh hh1))]
    congr 1; funext ω
    by_cases hω : ω ∈ (Ch h : Set E)
    · simp only [Set.indicator_of_mem hω, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by ring
    · simp [Set.indicator_of_notMem hω]
  rw [hsum] at hd
  exact nuis_a_operator hh (hmi h) (F := foldE h (f ηs)) (fun ω => foldSum_pos hc hlo hhi hs hh _) hFm hint μ hμ K hK
    hsμ hsB hrμ hrB hS0.posSemidef (hpa h hh hh1).1 Sg t₀ hd ht

end MLEJets.NuisBiasFull
