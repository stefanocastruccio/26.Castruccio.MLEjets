import MLEJets.Bridge.GridFoldFieldGen_51j
import MLEJets.Bridge.GridCentNuisBoxUR_51j
import MLEJets.Bridge.P3FieldEquivD18

/-!
# G4 groundwork: the centred nuisance model realised by the field; equivalence of the field laws on `H`

For the unclipped centred nuisance model `centNuisCovU` (any norming `Δ`):

* `centNuisU_fieldDensOf`: its zero slice is the fold of the spectral densities `g η = e^{L_{cnH η}(ϑ₀,·)}`
  (`P3FoldCov.FieldDensOf`, with `s = 2β₀ > d` from Assumption E at `cnH η ∈ H`);
* `centNuisU_isFieldModel`: the model on the field realization is a field model (`P3IsFieldModel`: the data are the
  values on the grid `hₙℤ^d` of the stationary field with spectral density `f_{ϑ₀,η}`, and `Lₙ(0,η)` is the log
  Radon–Nikodym derivative of the field laws on the grid);
* **`centNuisU_fieldEquiv`**: for every `η ∈ H` and bounded `D`, the laws of the field on `D` at `(ϑ₀,η)` and `(ϑ₀,η₀)`
  are equivalent (`FieldEquiv`; spectral Feldman–Hájek, `fieldLaw_trim_equiv_of_powerLaw`), from Assumption E at `η`,
  `η₀` (power law `(1+|ω|)^{-2β₀}`) and Assumption H(i) (`|f_{ϑ₀,η}/f_{ϑ₀,η₀} - 1| ≤ C w_{γ'}`, `γ' > d/2`) — the
  "laws of the field are equivalent" step of the proof of thm:jointbeta (supp/part3.tex l.797).

No `sorry`, no `axiom`.
-/

noncomputable section
set_option autoImplicit false

namespace MLEJets.Bridge

open Real MeasureTheory Filter Topology Matrix Metric GaussianLean GaussianLean.Skeleton GaussianLean.TaperGrid Set
open scoped InnerProductSpace ENNReal
open MLEJets.Partials19b

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {r p d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

section fieldU

variable {L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    {H H' : Set (P3Vec r)} {η0 : P3Vec r} {γ' CN : ℝ}
    {dηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {dηpd : P3Vec r → Jet p → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}

/-- The spectral densities of the field at `(ϑ₀, η)` (nuisance sent to `η₀` outside `H`). -/
def cnFieldDens (L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ) (x₀ : Jet p) (H : Set (P3Vec r)) (η0 : P3Vec r)
    (η : P3Vec r) (ξ : Fin d → ℝ) : ℝ :=
  Real.exp (L (cnH H η0 η) x₀ ξ)

variable (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd) (hKη : ∀ e ∈ H, centAssKi (L e) U γ) (hU : IsOpen U)
    (hx₀ : x₀ ∈ U)
    (N : ℕ → ℕ) (Δ : ℕ → Fin (p + 2) → ℝ) (noise : Option (Fin (p + 2))) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hΔ : ∀ n a, 0 < Δ n a) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n))

include hH in
/-- Power-law bounds of the field densities on `E`: `c(1+|ω|)^{-2β₀} ≤ f_{ϑ₀,η}(ω) ≤ C(1+|ω|)^{-2β₀}`. -/
lemma cnFieldDens_bounds (η : P3Vec r) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ ω : E,
      c * (1 + ‖ω‖) ^ (-(2 * x₀.2.2)) ≤ cnFieldDens L x₀ H η0 η (WithLp.ofLp ω) ∧
      cnFieldDens L x₀ H η0 η (WithLp.ofLp ω) ≤ C * (1 + ‖ω‖) ^ (-(2 * x₀.2.2)) := by
  obtain ⟨c, C, hc, hC, hb⟩ := (hH.E _ (cnH_mem hH.η0_mem η)).bounds
  refine ⟨c, C, hc, hC, fun ω => ?_⟩
  have e : Partials19b.eNorm (WithLp.ofLp ω) = ‖ω‖ := by
    rw [Partials19b.eNorm_eq_norm_toLp, WithLp.toLp_ofLp]
  have h1 := hb (WithLp.ofLp ω)
  rw [e, show -2 * x₀.2.2 = -(2 * x₀.2.2) by ring] at h1
  exact h1

/-- **The zero slice of `centNuisCovU` is the fold of `cnFieldDens`.** -/
theorem centNuisU_fieldDensOf :
    (centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).FieldDensOf (cnFieldDens L x₀ H η0) where
  hpos := hh
  g_nonneg _ _ := (Real.exp_pos _).le
  g_meas η := ((hH.E _ (cnH_mem hH.η0_mem η)).cont x₀ hx₀).measurable
  decay := by
    refine ⟨2 * x₀.2.2, by have := (hH.E η0 hH.η0_mem).decay; linarith, fun η => ?_⟩
    obtain ⟨c, C, hc, hC, hb⟩ := assE_sup (hH.E _ (cnH_mem hH.η0_mem η))
    exact ⟨C, fun ξ => (hb ξ).2⟩
  F0 n η ω _ := by
    show (centSliceU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm η).toFoldCov.F n 0 η ω = _
    unfold centSliceU
    rw [centModelU_F_zero]
    rfl
  grid n i := ⟨m n i, rfl⟩

include hH hx₀ in
lemma cnFieldDens_integrable (η : P3Vec r) :
    Measurable (fun ω : E => cnFieldDens L x₀ H η0 η (WithLp.ofLp ω)) ∧
      Integrable (fun ω : E => cnFieldDens L x₀ H η0 η (WithLp.ofLp ω)) := by
  obtain ⟨c, C, hc, hC, hb⟩ := cnFieldDens_bounds hH η
  have hs : (d : ℝ) < 2 * x₀.2.2 := by have := (hH.E η0 hH.η0_mem).decay; linarith
  have hm : Measurable fun ω : E => cnFieldDens L x₀ H η0 η (WithLp.ofLp ω) :=
    ((hH.E _ (cnH_mem hH.η0_mem η)).cont x₀ hx₀).measurable.comp (PiLp.continuous_ofLp 2 _).measurable
  refine ⟨hm, ?_⟩
  have hs' : ((Module.finrank ℝ E : ℕ) : ℝ) < 2 * x₀.2.2 := by rw [finrank_euclideanSpace_fin]; exact hs
  refine ((integrable_one_add_norm (μ := (volume : Measure E)) hs').const_mul C).mono'
    hm.aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (show (0 : ℝ) ≤ cnFieldDens L x₀ H η0 η (WithLp.ofLp ω) from
    (Real.exp_pos _).le)]
  exact (hb ω).2

include hH hx₀ in
/-- The field spectral measures are finite (to be used as the instance argument of the field statements). -/
lemma centNuisU_isFiniteMeasure (η : P3Vec r) :
    IsFiniteMeasure (P3FoldCov.fieldMeasOf (cnFieldDens L x₀ H η0) η : Measure E) :=
  isFiniteMeasure_withDensity_ofReal (cnFieldDens_integrable hH hx₀ η).2.2

/-- **The centred nuisance model on its field realization is a field model.** -/
theorem centNuisU_isFieldModel [hfin : ∀ η, IsFiniteMeasure (P3FoldCov.fieldMeasOf (cnFieldDens L x₀ H η0) η : Measure E)]
    (A : P3Atoms (p + 2) r N) :
    P3IsFieldModel (P3FoldCov.fieldMeasOf (cnFieldDens L x₀ H η0)
        (centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).η0)
      (P3FoldCov.fieldModelOf (centNuisU_fieldDensOf hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm) A) (fun ω => ω)
      (fun n => (centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).x n) := by
  exact P3FoldCov.isFieldModelOf (centNuisU_fieldDensOf hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm) A

/-- `|e^a - 1| ≤ e^{|a|}|a|`. -/
lemma abs_exp_sub_one_le_51j (a : ℝ) : |Real.exp a - 1| ≤ Real.exp |a| * |a| := by
  rcases le_or_gt 0 a with ha | ha
  · have h1 : 0 ≤ Real.exp a - 1 := by linarith [Real.add_one_le_exp a]
    have h2 : Real.exp a - 1 ≤ a * Real.exp a := by
      have := Real.add_one_le_exp (-a)
      have e : Real.exp (-a) * Real.exp a = 1 := by rw [← Real.exp_add]; simp
      nlinarith [Real.exp_pos a]
    rw [abs_of_nonneg h1, abs_of_nonneg ha]; linarith
  · have h1 : Real.exp a - 1 ≤ 0 := by
      have := Real.exp_lt_exp.2 ha; rw [Real.exp_zero] at this; linarith
    rw [abs_of_nonpos h1, abs_of_neg ha]
    have h2 := Real.add_one_le_exp a
    have h3 : 1 ≤ Real.exp (-a) := Real.one_le_exp (by linarith)
    nlinarith

include hH hx₀ in
/-- **Equivalence of the laws of the field on `D` at `(ϑ₀,η)` and `(ϑ₀,η₀)`, `η ∈ H`** (spectral Feldman–Hájek). -/
theorem centNuisU_fieldEquiv [hfin : ∀ η, IsFiniteMeasure (P3FoldCov.fieldMeasOf (cnFieldDens L x₀ H η0) η : Measure E)]
    {Dd : Set E} (hDd : Bornology.IsBounded Dd) :
    ∀ η ∈ H, AsymptoticStats.FieldEquiv (P3FoldCov.fieldMeasOf (cnFieldDens L x₀ H η0) η0) Dd
      (gaussianField (P3FoldCov.fieldMeasOf (cnFieldDens L x₀ H η0) η)) := by
  intro η hη
  set f : E → ℝ := fun ω => cnFieldDens L x₀ H η0 η0 (WithLp.ofLp ω) with hfdef
  set f' : E → ℝ := fun ω => cnFieldDens L x₀ H η0 η (WithLp.ofLp ω) with hf'def
  obtain ⟨hm0, hi0⟩ := cnFieldDens_integrable hH hx₀ η0
  obtain ⟨hm1, hi1⟩ := cnFieldDens_integrable hH hx₀ η
  obtain ⟨c, C, hc, hC, hb⟩ := cnFieldDens_bounds hH η0
  obtain ⟨c', C', hc', hC', hb'⟩ := cnFieldDens_bounds hH η
  have hs : 0 ≤ 2 * x₀.2.2 := by
    have := (hH.E η0 hH.η0_mem).decay; have : (0 : ℝ) ≤ (d : ℝ) / 2 := by positivity
    linarith
  -- the relative difference
  obtain ⟨K, hK0, hK⟩ := hH.exists_L_sub_le
  have hγ : 0 ≤ γ' := by
    have := hH.γ'_gt; have : (0 : ℝ) ≤ (d : ℝ) / 2 := by positivity
    linarith
  set B := Real.exp K * (CN * ‖η - η0‖) with hBdef
  have hrel : ∀ ω : E, |f' ω / f ω - 1| ≤ B * (1 + ‖ω‖) ^ (-γ') := by
    intro ω
    have e1 : f' ω / f ω = Real.exp (L η x₀ (WithLp.ofLp ω) - L η0 x₀ (WithLp.ofLp ω)) := by
      simp only [hfdef, hf'def, cnFieldDens, cnH_of_mem hη, cnH_of_mem hH.η0_mem]
      rw [Real.exp_sub]
    rw [e1]
    set a := L η x₀ (WithLp.ofLp ω) - L η0 x₀ (WithLp.ofLp ω)
    have ha : |a| ≤ K := hK η hη x₀ hx₀ _
    have hmv := hH.convex.norm_image_sub_le_of_norm_hasFDerivWithin_le (f := fun e' => L e' x₀ (WithLp.ofLp ω))
      (f' := fun e' => dηL e' x₀ (WithLp.ofLp ω)) (C := CN * Partials19b.wEnv γ' (WithLp.ofLp ω))
      (fun e' he' => (hH.hasDeriv_L x₀ hx₀ e' he' _).hasFDerivWithinAt)
      (fun e' he' => hH.bd_L x₀ hx₀ e' he' _) (hH.H_sub hH.η0_mem) (hH.H_sub hη)
    rw [Real.norm_eq_abs] at hmv
    have hw : Partials19b.wEnv γ' (WithLp.ofLp ω) = (1 + ‖ω‖) ^ (-γ') := by
      unfold Partials19b.wEnv; rw [Partials19b.eNorm_eq_norm_toLp, WithLp.toLp_ofLp]
    rw [hw] at hmv
    have hwp : 0 ≤ (1 + ‖ω‖) ^ (-γ') := Real.rpow_nonneg (by positivity) _
    calc |Real.exp a - 1| ≤ Real.exp |a| * |a| := abs_exp_sub_one_le_51j a
      _ ≤ Real.exp K * (CN * (1 + ‖ω‖) ^ (-γ') * ‖η - η0‖) :=
          mul_le_mul (Real.exp_le_exp.2 ha) hmv (abs_nonneg _) (Real.exp_pos _).le
      _ = B * (1 + ‖ω‖) ^ (-γ') := by rw [hBdef]; ring
  have hint : Integrable (fun ω : E => B ^ 2 * (1 + ‖ω‖) ^ (-(2 * γ'))) := by
    refine (integrable_one_add_norm ?_).const_mul _
    rw [finrank_euclideanSpace_fin]; linarith [hH.γ'_gt]
  have hL2 : ∫⁻ ω, ENNReal.ofReal ((f' ω / f ω - 1) ^ 2) < ⊤ := by
    refine lt_of_le_of_lt (lintegral_mono fun ω => ENNReal.ofReal_le_ofReal ?_) hint.lintegral_lt_top
    have h1 := hrel ω
    have hw : ((1 + ‖ω‖) ^ (-γ')) ^ 2 = (1 + ‖ω‖) ^ (-(2 * γ')) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; ring_nf
    calc (f' ω / f ω - 1) ^ 2 = |f' ω / f ω - 1| ^ 2 := (sq_abs _).symm
      _ ≤ (B * (1 + ‖ω‖) ^ (-γ')) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      _ = B ^ 2 * (1 + ‖ω‖) ^ (-(2 * γ')) := by rw [mul_pow, hw]
  haveI := isFiniteMeasure_spectralMeasure volume hi0
  haveI := isFiniteMeasure_spectralMeasure volume hi1
  obtain ⟨h1, h2⟩ := fieldLaw_trim_equiv_of_powerLaw (V := E) hm0 hi0 hm1 hi1 hc hc' hs
    (fun ω => (hb ω).1) (fun ω => (hb ω).2) (fun ω => (hb' ω).1) (fun ω => (hb' ω).2) hL2 hDd (U := Dd)
  exact ⟨trim_ac_congr (sigmaU_eq_fieldSigma Dd) _ _ h1, trim_ac_congr (sigmaU_eq_fieldSigma Dd) _ _ h2⟩

end fieldU

end MLEJets.Bridge
