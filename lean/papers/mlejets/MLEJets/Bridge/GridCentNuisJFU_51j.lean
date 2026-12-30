import MLEJets.Bridge.GridCentNuisEU_51j
import MLEJets.Bridge.GridCentNuisPaperU_51j

/-!
# (F1), (E), (F2) of `cnRepJU` on the unclipped centred nuisance model

Re-run on `centNuisCovU` of `cnRepJ_hypF1_K`, `cnRepJ_hypE_K` (`GridCentNuisE_K51d`) and `cnRepJ_hypF2`
(`GridCentNuisJF50j`). The near set is that of `A_h⁻¹U`: `S` eventually in
`{|Δ_ββu_β| < ε₀/2, |Δ_ββu_β| log(1/h) ≤ K₀}` (and `A_h(ϑ₀+Δu) ∈ U` for (E)); no distance condition.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option autoImplicit false

namespace MLEJets.Bridge

open Real Topology Filter MeasureTheory Matrix MLEJets.Partials19b GaussianLean GaussianLean.Skeleton
open GaussianLean.L2Compression GaussianLean.Poisson GaussianLean.TaperGrid GaussianLean.L2CosSin
open scoped Matrix.Norms.L2Operator

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {r d p : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

section jfU

variable {L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    {H H' : Set (P3Vec r)} {η0 : P3Vec r} {γ' CN C2 : ℝ}
    {dηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {dηpd : P3Vec r → Jet p → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}

variable (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd) (hKη : ∀ e ∈ H, centAssKi (L e) U γ) (hU : IsOpen U)
    (hx₀ : x₀ ∈ U)
    (N : ℕ → ℕ) (Δ : ℕ → Fin (p + 2) → ℝ) (noise : Option (Fin (p + 2))) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hΔ : ∀ n a, 0 < Δ n a) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n))

set_option maxHeartbeats 1600000 in
/-- **(F1) on `S × H` for `cnRepJU`**, `S` eventually in `{|Δ_ββu_β| < ε₀/2, |Δ_ββu_β| log(1/h) ≤ K₀}`. -/
theorem cnRepJ_hypF1_KU (Knear : ℝ) (hKnear : 0 ≤ Knear) (Cs : ℝ) (hN : ∀ n, 0 < N n) (A : P3Atoms (p + 2) r N)
    (dl : ℕ) (Sig : ∀ n, (Fin (p + 2) → ℝ) → P3Vec r → Matrix (Fin (N n)) (Fin (N n)) ℝ)
    (S : ℕ → Set (P3Vec (p + 2)))
    (hS : ∀ᶠ n in atTop, ∀ u ∈ S n,
      |Δ n (Fin.succ (Fin.last p)) * u.ofLp (Fin.succ (Fin.last p))| < cmEps d x₀ / 2 ∧
      |Δ n (Fin.succ (Fin.last p)) * u.ofLp (Fin.succ (Fin.last p))| * Real.log (1 / h n) ≤ Knear) :
    ((centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.toModel
      ((A.withL2Spec (cnRepJU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm Cs)).withL2Local
        (cnRepJU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm Cs) dl Sig)).HypF1 S H := by
  have he := cnH_mem hH.η0_mem η0
  obtain ⟨c, C, hc, hcC, hr⟩ := centModelU_l2Rep_range_K (hH.E _ he) (hH.F _ he) hU hx₀ (hH.logScale _ he)
    (hKη _ he) N η0 Δ noise h m hΔ hh hh1 hm Knear hKnear
  unfold cnRepJU
  exact centNuis_hypF1U hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm
    (DrJ := cnDrU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm) (D2rJ := cnD2rU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm)
    (MeJ := cnMe (γ := γ) Δ h Cs) (ρJ := l2RhoD h) hN hc
    (P := fun n u => |Δ n (Fin.succ (Fin.last p)) * u (Fin.succ (Fin.last p))| < cmEps d x₀ / 2 ∧
      |Δ n (Fin.succ (Fin.last p)) * u (Fin.succ (Fin.last p))| * Real.log (1 / h n) ≤ Knear)
    (fun n u hu x => hr n u hu.1 hu.2 (cnDrU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm)
      (cnD2rU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm) (cnMe (γ := γ) Δ h Cs) (l2RhoD h) η0 x) A dl Sig S hS hcC

/-- **(E) on `S × H` for `cnRepJU Cs`** (`Cs ≥ C_b`), `S` eventually in `cnNearU_K K₀`. Needs `AssHSU`. -/
theorem cnRepJ_hypE_KU (Knear : ℝ) (hKnear : 0 ≤ Knear) (hHU : AssHSU L x₀ U γ H H' η0 γ' CN dηL dηpd) :
    ∃ Cb : ℝ, 0 ≤ Cb ∧ ∀ Cs, Cb ≤ Cs → ∀ (A : P3Atoms (p + 2) r N) (dl : ℕ)
      (Sig : ∀ n, (Fin (p + 2) → ℝ) → P3Vec r → Matrix (Fin (N n)) (Fin (N n)) ℝ) (S : ℕ → Set (P3Vec (p + 2))),
      (∀ᶠ n in atTop, ∀ u ∈ S n,
        (centSliceU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm η0).pt n (WithLp.toLp 2 u.ofLp) ∈
          (centSliceU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm η0).Θ' n ∧
        |Δ n (Fin.succ (Fin.last p)) * u.ofLp (Fin.succ (Fin.last p))| < cmEps d x₀ / 2 ∧
        |Δ n (Fin.succ (Fin.last p)) * u.ofLp (Fin.succ (Fin.last p))| * Real.log (1 / h n) ≤ Knear) →
      ((centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.toModel
        ((A.withL2Spec (cnRepJU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm Cs)).withL2Local
          (cnRepJU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm Cs) dl Sig)).HypE S H := by
  obtain ⟨Cb, hCb, hE⟩ := cnRepJ_ept_KU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm Knear hKnear hHU
  refine ⟨Cb, hCb, fun Cs hCs A dl Sig S hS => ?_⟩
  filter_upwards [hS] with n hn u hu η hη
  exact hE Cs hCs n u.ofLp (hn u hu).1 (hn u hu).2.1 (hn u hu).2.2 η hη

/-- **(F2) on `H` for `cnRepJU`** (`lem:pc-nuis`(i)), from `cnDr_bound_KU` (`K₀ = 1`) and (e3b). -/
theorem cnRepJ_hypF2U (Cs : ℝ) (A : P3Atoms (p + 2) r N) (dl : ℕ)
    (Sig : ∀ n, (Fin (p + 2) → ℝ) → P3Vec r → Matrix (Fin (N n)) (Fin (N n)) ℝ) {Aex : ℝ}
    (hES : ∀ a, GridEnvSys (d := d) h (fun n => centEnv γ (h n) a) (fun n => Δ n a) Aex) :
    ((centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.toModel
      ((A.withL2Spec (cnRepJU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm Cs)).withL2Local
        (cnRepJU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm Cs) dl Sig)).HypF2 H := by
  set R := cnRepJU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm Cs
  intro T a ε hε
  obtain ⟨K, hK, hb⟩ := cnDr_bound_KU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm 1 zero_le_one (γ := γ)
  have hΔ0 : ∀ n a, 0 ≤ Δ n a := fun n a => (hΔ n a).le
  have hK1 : 0 < K + 1 := by linarith
  have he0 := cnH_mem hH.η0_mem η0
  have hball := centModelU_ball_sub (hH.E _ he0) (hH.F _ he0) hU hx₀ (hH.logScale _ he0) (hKη _ he0) N η0 Δ noise
    h m hΔ hh hh1 hm (centDelta_tendsto_zero hΔ0 hES) (centDelta_log_tendsto_zero hh hh1 hΔ0 hES) T
  filter_upwards [hball, (hES a).e3b (ε / (K + 1)) (div_pos hε hK1)] with n hbn hen u hu η hη
  have hu' : WithLp.ofLp u ∈ Metric.closedBall (0 : Fin (p + 2) → ℝ) T := by
    rw [mem_closedBall_zero_iff]
    refine (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans hu)).2 fun i => ?_
    exact (PiLp.norm_apply_le u i).trans hu
  obtain ⟨hu1, hu2, hu3⟩ := hbn hu'
  show ‖l2Mat (R.ν n) (R.φ n) (R.dr n a u.ofLp η)‖ ≤ ε
  refine norm_l2Mat_le (R.ortho n)
    ⟨(cnDr_measurableU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm n u.ofLp η a).aestronglyMeasurable,
      ae_of_all _ fun x => ?_⟩ hε.le
  have h1 := hb n u.ofLp hu1 hu2 hu3 η x a
  have h2 := hen (WithLp.ofLp x.1)
  have h3 : 0 ≤ Δ n a * centEnv γ (h n) a (WithLp.ofLp x.1) :=
    mul_nonneg (hΔ0 n a) (centEnv_nonneg _ a _)
  calc |R.dr n a u.ofLp η x| ≤ K * (Δ n a * centEnv γ (h n) a (WithLp.ofLp x.1)) := h1
    _ ≤ (K + 1) * (ε / (K + 1)) := mul_le_mul (by linarith) h2 h3 hK1.le
    _ = ε := by field_simp

end jfU

end MLEJets.Bridge
