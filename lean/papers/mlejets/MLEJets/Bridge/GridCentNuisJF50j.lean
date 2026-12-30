import MLEJets.Bridge.GridCentNuisE50j

/-!
# (F1), (F2) on `𝒰 × H` for the joint representation `cnRepJ`

`cnRepJ` (`GridCentNuisE50j`) has the same symbol `r_{u,η}` and first derivative `cnDr` as `cnRep`, so (F1)
(`centNuis_hypF1` with the near-region range of `centModel_l2Rep_range`) and (F2) (`cnDr_bound`) carry over:

* **`cnRepJ_hypF1`**: `HypF1 S H` for the centred nuisance model with the `L²`-spectral atoms of `cnRepJ`, for `S`
  eventually in the near region;
* **`cnRepJ_hypF2`**: `HypF2 H` for the same model.

Together with `cnRepJ_HE_near` / `cnRepJ_HE_ball` (E), these are the (F1), (F2), (E) parts of `HypGlobalVerif` in
the `AssH ∧ AssH2` branch for the atoms of `cnRepJ`; (N) and (B) at every `η ∈ H` remain open.

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

open Real Topology Filter MeasureTheory MLEJets.Partials19b GaussianLean GaussianLean.Skeleton
open GaussianLean.L2Compression
open scoped Matrix.Norms.L2Operator

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {r d p : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

section nuisJF

variable {L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    {H H' : Set (P3Vec r)} {η0 : P3Vec r} {γ' CN : ℝ}
    {dηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {dηpd : P3Vec r → Jet p → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}

variable (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd) (hU : IsOpen U) (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U)
    (N : ℕ → ℕ) (Δ : ℕ → Fin (p + 2) → ℝ) (noise : Option (Fin (p + 2))) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hΔ : ∀ n a, 0 < Δ n a) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n))

open Real Topology Filter MeasureTheory Matrix MLEJets.Partials19b GaussianLean GaussianLean.Skeleton
  GaussianLean.L2Compression GaussianLean.Poisson GaussianLean.TaperGrid GaussianLean.L2CosSin in
open scoped Matrix.Norms.L2Operator in
set_option maxHeartbeats 1600000 in
/-- **(F1) on `S × H` for the centred nuisance model with the `L²`-spectral atoms of `cnRepJ`**, `S` eventually in
the near region (paper's assumptions only). -/
theorem cnRepJ_hypF1_K (Knear : ℝ) (hKnear : 0 ≤ Knear) (Cs : ℝ) (hN : ∀ n, 0 < N n) (A : P3Atoms (p + 2) r N) (dl : ℕ)
    (Sig : ∀ n, (Fin (p + 2) → ℝ) → P3Vec r → Matrix (Fin (N n)) (Fin (N n)) ℝ) (S : ℕ → Set (P3Vec (p + 2)))
    (hS : ∀ᶠ n in atTop, ∀ u ∈ S n,
      |Δ n (Fin.succ (Fin.last p)) * u.ofLp (Fin.succ (Fin.last p))| * Real.log (1 / h n) ≤ Knear) :
    ((centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.toModel
      ((A.withL2Spec (cnRepJ hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm (γ := γ) Cs)).withL2Local
        (cnRepJ hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm (γ := γ) Cs) dl Sig)).HypF1 S H := by
  obtain ⟨c, C, hc, hcC, hr⟩ := centModel_l2Rep_range_K (hH.E _ (cnH_mem hH.η0_mem η0))
    (hH.F _ (cnH_mem hH.η0_mem η0)) hU hUc hx₀ (hH.logScale _ (cnH_mem hH.η0_mem η0)) N η0 Δ noise h m hΔ hh hh1 hm Knear hKnear
  unfold cnRepJ
  exact centNuis_hypF1 hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm
    (DrJ := cnDr hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm) (D2rJ := cnD2r hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm)
    (MeJ := cnMe (γ := γ) Δ h Cs) (ρJ := l2RhoD h) hN hc
    (P := fun n u => |Δ n (Fin.succ (Fin.last p)) * u (Fin.succ (Fin.last p))| * Real.log (1 / h n) ≤ Knear)
    (fun n u hu x => hr n u hu (cnDr hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm)
      (cnD2r hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm) (cnMe (γ := γ) Δ h Cs) (l2RhoD h) η0 x) A dl Sig S hS hcC

set_option maxHeartbeats 1600000 in
/-- **(F1) on `S × H` for the centred nuisance model with the `L²`-spectral atoms of `cnRepJ`**, `S` eventually in
the near region (paper's assumptions only). -/
theorem cnRepJ_hypF1 (Cs : ℝ) (hN : ∀ n, 0 < N n) (A : P3Atoms (p + 2) r N) (dl : ℕ)
    (Sig : ∀ n, (Fin (p + 2) → ℝ) → P3Vec r → Matrix (Fin (N n)) (Fin (N n)) ℝ) (S : ℕ → Set (P3Vec (p + 2)))
    (hS : ∀ᶠ n in atTop, ∀ u ∈ S n,
      |Δ n (Fin.succ (Fin.last p)) * u.ofLp (Fin.succ (Fin.last p))| * Real.log (1 / h n) ≤ 1) :
    ((centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.toModel
      ((A.withL2Spec (cnRepJ hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm (γ := γ) Cs)).withL2Local
        (cnRepJ hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm (γ := γ) Cs) dl Sig)).HypF1 S H := by
  apply cnRepJ_hypF1_K (Knear := 1) (hKnear := zero_le_one) <;> assumption

/-- **(F2) on `H` for the centred nuisance model with the `L²`-spectral atoms of `cnRepJ`** (`lem:pc-nuis`(i)):
`sup_{|u|≤T, η∈H} σ(∂_{u_a}R_{u,η}) → 0`, from `|∂_{u_a}r_{u,η}| ≤ KΔ_aaM^h_a` (`cnDr_bound`, uniform in `η`) and
`sup_ω Δ_aaM^h_a → 0` ((e3b) of the centred envelope system). Paper's assumptions only (Assumption H(i), E–F at
`η₀`, the envelope system of Assumption G). -/
theorem cnRepJ_hypF2 (Cs : ℝ) (A : P3Atoms (p + 2) r N) (dl : ℕ)
    (Sig : ∀ n, (Fin (p + 2) → ℝ) → P3Vec r → Matrix (Fin (N n)) (Fin (N n)) ℝ) {Aex : ℝ}
    (hES : ∀ a, GridEnvSys (d := d) h (fun n => centEnv γ (h n) a) (fun n => Δ n a) Aex) :
    ((centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.toModel
      ((A.withL2Spec (cnRepJ hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm (γ := γ) Cs)).withL2Local
        (cnRepJ hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm (γ := γ) Cs) dl Sig)).HypF2 H := by
  set R := cnRepJ hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm (γ := γ) Cs
  intro T a ε hε
  obtain ⟨K, hK, hb⟩ := cnDr_bound hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm (γ := γ)
  have hΔ0 : ∀ n a, 0 ≤ Δ n a := fun n a => (hΔ n a).le
  have hK1 : 0 < K + 1 := by linarith
  have he0 := cnH_mem hH.η0_mem η0
  have hball := centModel_ball_sub (hH.E _ he0) (hH.F _ he0) hU hUc hx₀ (hH.logScale _ he0) N η0 Δ noise h m hΔ hh
    hh1 hm (centDelta_tendsto_zero hΔ0 hES) (centDelta_log_tendsto_zero hh hh1 hΔ0 hES) T
  filter_upwards [hball, (hES a).e3b (ε / (K + 1)) (div_pos hε hK1)] with n hbn hen u hu η hη
  have hu' : WithLp.ofLp u ∈ Metric.closedBall (0 : Fin (p + 2) → ℝ) T := by
    rw [mem_closedBall_zero_iff]
    refine (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans hu)).2 fun i => ?_
    exact (PiLp.norm_apply_le u i).trans hu
  obtain ⟨hu1, hu2⟩ := hbn hu'
  show ‖l2Mat (R.ν n) (R.φ n) (R.dr n a u.ofLp η)‖ ≤ ε
  refine norm_l2Mat_le (R.ortho n)
    ⟨(cnDr_measurable hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm n u.ofLp η a).aestronglyMeasurable,
      ae_of_all _ fun x => ?_⟩ hε.le
  have h1 := hb n u.ofLp hu1 hu2 η x a
  have h2 := hen (WithLp.ofLp x.1)
  have h3 : 0 ≤ Δ n a * centEnv γ (h n) a (WithLp.ofLp x.1) :=
    mul_nonneg (hΔ0 n a) (centEnv_nonneg _ a _)
  calc |R.dr n a u.ofLp η x| ≤ K * (Δ n a * centEnv γ (h n) a (WithLp.ofLp x.1)) := h1
    _ ≤ (K + 1) * (ε / (K + 1)) := mul_le_mul (by linarith) h2 h3 hK1.le
    _ = ε := by field_simp

open Real Topology Filter MeasureTheory Matrix MLEJets.Partials19b GaussianLean GaussianLean.Skeleton
  GaussianLean.L2Compression GaussianLean.Poisson GaussianLean.TaperGrid GaussianLean.L2CosSin in
open scoped Matrix.Norms.L2Operator in
/-- **(E) on `S × H` for the centred nuisance model with the `L²` atoms of `cnRepJ Cs`** (`Cs ≥ C_b`), `S` eventually in
the near set `{ϑ₀ + Δₙu ∈ Θ'ₙ, |Δ_ββu_β|log(1/h) ≤ K₀}`. Needs the uniformity clause of ass:H(ii) (`AssHSU`). -/
theorem cnRepJ_hypE_K (Knear : ℝ) (hKnear : 0 ≤ Knear) (hHU : AssHSU L x₀ U γ H H' η0 γ' CN dηL dηpd) :
    ∃ Cb : ℝ, 0 ≤ Cb ∧ ∀ Cs, Cb ≤ Cs → ∀ (A : P3Atoms (p + 2) r N) (dl : ℕ)
      (Sig : ∀ n, (Fin (p + 2) → ℝ) → P3Vec r → Matrix (Fin (N n)) (Fin (N n)) ℝ) (S : ℕ → Set (P3Vec (p + 2))),
      (∀ᶠ n in atTop, ∀ u ∈ S n,
        (centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η0).pt n (WithLp.toLp 2 u.ofLp) ∈
          (centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η0).Θ' n ∧
        |Δ n (Fin.succ (Fin.last p)) * u.ofLp (Fin.succ (Fin.last p))| * Real.log (1 / h n) ≤ Knear) →
      ((centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.toModel
        ((A.withL2Spec (cnRepJ hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm (γ := γ) Cs)).withL2Local
          (cnRepJ hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm (γ := γ) Cs) dl Sig)).HypE S H := by
  obtain ⟨Cb, hCb, hE⟩ := cnRepJ_ept_K hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm Knear hKnear hHU
  refine ⟨Cb, hCb, fun Cs hCs A dl Sig S hS => ?_⟩
  filter_upwards [hS] with n hn u hu η hη
  exact hE Cs hCs n u.ofLp (hn u hu).1 (hn u hu).2 η hη

/-- **(E) on `S × H` for the centred nuisance model with the `L²` atoms of `cnRepJ Cs`** (`Cs ≥ C_b`), `S` eventually in
the near set `{ϑ₀ + Δₙu ∈ Θ'ₙ, |Δ_ββu_β|log(1/h) ≤ 1}`. Needs the uniformity clause of ass:H(ii) (`AssHSU`). -/
theorem cnRepJ_hypE (hHU : AssHSU L x₀ U γ H H' η0 γ' CN dηL dηpd) :
    ∃ Cb : ℝ, 0 ≤ Cb ∧ ∀ Cs, Cb ≤ Cs → ∀ (A : P3Atoms (p + 2) r N) (dl : ℕ)
      (Sig : ∀ n, (Fin (p + 2) → ℝ) → P3Vec r → Matrix (Fin (N n)) (Fin (N n)) ℝ) (S : ℕ → Set (P3Vec (p + 2))),
      (∀ᶠ n in atTop, ∀ u ∈ S n,
        (centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η0).pt n (WithLp.toLp 2 u.ofLp) ∈
          (centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η0).Θ' n ∧
        |Δ n (Fin.succ (Fin.last p)) * u.ofLp (Fin.succ (Fin.last p))| * Real.log (1 / h n) ≤ 1) →
      ((centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.toModel
        ((A.withL2Spec (cnRepJ hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm (γ := γ) Cs)).withL2Local
          (cnRepJ hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm (γ := γ) Cs) dl Sig)).HypE S H := by
  apply cnRepJ_hypE_K (Knear := 1) (hKnear := zero_le_one)
  assumption

end nuisJF

end MLEJets.Bridge
