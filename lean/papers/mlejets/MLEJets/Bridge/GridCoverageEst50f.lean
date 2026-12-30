import MLEJets.Bridge.GridCoverage50c

/-!
# Standard errors from the information at the jointly estimated nuisance

`P3Model.studentized_coverage` (`GridCoverage50c`) uses the information `Iₙ(Tₙ, η*)` at a fixed nuisance `η* ∈ H`.
Here the nuisance argument is an estimate `η̂ₙ` with values in `H` (e.g. the nuisance part of a joint maximiser over
`Uₙ × H`):

* `P3Model.InfoUnifOn H`: `InfoUnif` uniformly in `η ∈ H`.
* **`P3Model.infoUnifOn_of_equicont`**: `InfoUnif η` at every `η ∈ H`, `H` compact, and equicontinuity in `η` of the
  normalised information (uniformly in `n` large and `‖u‖ ≤ T`) give `InfoUnifOn H` (finite `δ`-net of `H`).
* `P3Model.infoUnifOn_finite`: for a finite `H`, `InfoUnifOn H` follows from `InfoUnif η` at every `η ∈ H`.
* **`P3Model.tendstoInProb_info_at_est`**, **`P3Model.studentized_coverage_est`**: the statements of
  `tendstoInProb_info_at` / `studentized_coverage` with `Iₙ(Tₙ, η̂ₙ)`, `η̂ₙ ∈ H`, under `InfoUnifOn H`.

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

open Real Set MeasureTheory Filter Topology Matrix ProbabilityTheory GaussianLean GaussianLean.Skeleton
open AsymptoticStats
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

variable {q r : ℕ}

namespace P3Model

variable {P : P3Model q r}

/-- `InfoUnif` uniformly over a nuisance set `H`. -/
def _root_.GaussianLean.Skeleton.P3Model.InfoUnifOn (P : P3Model q r) (H : Set (P3Vec r)) : Prop :=
  ∀ T ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ u : P3Vec q, ‖u‖ ≤ T → ∀ η ∈ H, ∀ i j,
    |(P3norm (P.Δ n) (P.Info n u η) - P.Γn n P.η0) i j| ≤ ε

/-- Equicontinuity in `η ∈ H` of the normalised information, uniformly in `n` large and `‖u‖ ≤ T`. -/
def _root_.GaussianLean.Skeleton.P3Model.InfoEquicontOn (P : P3Model q r) (H : Set (P3Vec r)) : Prop :=
  ∀ T ε : ℝ, 0 < ε → ∃ δ > 0, ∀ᶠ n in atTop, ∀ u : P3Vec q, ‖u‖ ≤ T → ∀ η ∈ H, ∀ η' ∈ H, dist η η' < δ →
    ∀ i j, |P3norm (P.Δ n) (P.Info n u η) i j - P3norm (P.Δ n) (P.Info n u η') i j| ≤ ε

lemma infoUnifOn_singleton {ηs : P3Vec r} (h : P.InfoUnif ηs) : P.InfoUnifOn {ηs} := by
  intro T ε hε
  filter_upwards [h T ε hε] with n hn u hu η hη i j
  rw [Set.mem_singleton_iff.1 hη]; exact hn u hu i j

/-- For a finite nuisance set, the uniform version follows from the pointwise one. -/
lemma infoUnifOn_finite {H : Set (P3Vec r)} (hH : H.Finite) (h : ∀ η ∈ H, P.InfoUnif η) : P.InfoUnifOn H := by
  intro T ε hε
  have := (hH.eventually_all (l := atTop) (p := fun η n => η ∈ H → ∀ u : P3Vec q, ‖u‖ ≤ T → ∀ i j,
    |(P3norm (P.Δ n) (P.Info n u η) - P.Γn n P.η0) i j| ≤ ε)).2 fun η hη =>
      (h η hη T ε hε).mono fun n hn _ => hn
  filter_upwards [this] with n hn u hu η hη i j
  exact hn η hη hη u hu i j

/-- **Uniformity over a compact nuisance set**: pointwise `InfoUnif` on `H` and equicontinuity in `η` give
`InfoUnifOn H`. -/
theorem infoUnifOn_of_equicont {H : Set (P3Vec r)} (hHc : IsCompact H) (h : ∀ η ∈ H, P.InfoUnif η)
    (heq : P.InfoEquicontOn H) : P.InfoUnifOn H := by
  intro T ε hε
  obtain ⟨δ, hδ, hev⟩ := heq T (ε / 2) (half_pos hε)
  obtain ⟨t, htH, htf, hcov⟩ := finite_cover_balls_of_compact hHc hδ
  have hfin := infoUnifOn_finite htf (fun η hη => h η (htH hη)) T (ε / 2) (half_pos hε)
  filter_upwards [hfin, hev] with n hn he u hu η hη i j
  obtain ⟨η', hη't, hd⟩ := Set.mem_iUnion₂.1 (hcov hη)
  have h1 := hn u hu η' hη't i j
  have h2 := he u hu η hη η' (htH hη't) (Metric.mem_ball.1 hd) i j
  simp only [Matrix.sub_apply] at h1 ⊢
  calc |P3norm (P.Δ n) (P.Info n u η) i j - P.Γn n P.η0 i j|
      ≤ |P3norm (P.Δ n) (P.Info n u η) i j - P3norm (P.Δ n) (P.Info n u η') i j| +
        |P3norm (P.Δ n) (P.Info n u η') i j - P.Γn n P.η0 i j| := abs_sub_le _ _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add h2 h1
    _ = ε := by ring

/-- **Consistency of the normalised information at the estimate `(Tₙ, η̂ₙ)`**: `InfoUnifOn H`, `Γₙ(η₀) → Γ`,
`Tₙ = O_P(1)` under `P_{ϑ₀,η}` and `η̂ₙ ∈ H` give `φ(ΔₙIₙ(Tₙ,η̂ₙ)Δₙ) → φ(Γ)` in `P_{ϑ₀,η}`-probability, for `φ`
continuous at `Γ`. -/
theorem tendstoInProb_info_at_est {H : Set (P3Vec r)} {η : P3Vec r} (hinfo : P.InfoUnifOn H)
    {Γ : Matrix (Fin q) (Fin q) ℝ}
    (hΓn : Tendsto (fun n => P.Γn n P.η0) atTop (𝓝 Γ)) {T : ℕ → P.Ω → P3Vec q}
    (hT : IsBigOP (Ω := fun _ => P.Ω) (fun _ => P.QM η) atTop T 1) {ηh : ℕ → P.Ω → P3Vec r}
    (hηh : ∀ n ω, ηh n ω ∈ H)
    {φ : Matrix (Fin q) (Fin q) ℝ → ℝ} (hφ : ContinuousAt φ Γ) :
    TendstoInProb (Ω := fun _ => P.Ω) (fun _ => P.QM η) atTop
      (fun n ω => φ (P3norm (P.Δ n) (P.Info n (T n ω) (ηh n ω)))) (φ Γ) := by
  intro ε hε
  have hφ' : ContinuousAt (fun G : Fin q → Fin q → ℝ => φ G) Γ := hφ
  obtain ⟨δ, hδ, hφδ⟩ := Metric.continuousAt_iff.mp hφ' ε hε
  rw [ENNReal.tendsto_nhds_zero]
  intro e he
  obtain ⟨K, hK⟩ := hT e he
  have hU := hinfo K (δ / 2) (half_pos hδ)
  have hΓe : ∀ᶠ n in atTop, ∀ i j, |P.Γn n P.η0 i j - Γ i j| < δ / 2 := by
    rw [Filter.eventually_all]; intro i; rw [Filter.eventually_all]; intro j
    have hij : Tendsto (fun n => P.Γn n P.η0 i j) atTop (𝓝 (Γ i j)) :=
      tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hΓn i) j
    exact (hij.eventually (Metric.ball_mem_nhds _ (half_pos hδ))).mono fun n hn => by
      simpa [Real.dist_eq] using hn
  filter_upwards [hK, hU, hΓe] with n hn hUn hΓn'
  refine le_trans (measure_mono fun ω hω => ?_) hn
  simp only [Set.mem_ofPred_eq] at hω ⊢
  by_contra hle
  push Not at hle
  have hle' : ‖T n ω‖ ≤ K := by simpa using hle
  have hd : @dist (Fin q → Fin q → ℝ) _ (P3norm (P.Δ n) (P.Info n (T n ω) (ηh n ω))) Γ < δ := by
    refine (dist_pi_lt_iff (X := fun _ : Fin q => Fin q → ℝ) hδ).2 fun i =>
      (dist_pi_lt_iff (X := fun _ : Fin q => ℝ) hδ).2 fun j => ?_
    rw [Real.dist_eq]
    have h1 := hUn (T n ω) hle' (ηh n ω) (hηh n ω) i j
    have h2 := hΓn' i j
    have : (P3norm (P.Δ n) (P.Info n (T n ω) (ηh n ω)) - P.Γn n P.η0) i j =
      P3norm (P.Δ n) (P.Info n (T n ω) (ηh n ω)) i j - P.Γn n P.η0 i j := rfl
    rw [this] at h1
    calc |P3norm (P.Δ n) (P.Info n (T n ω) (ηh n ω)) i j - Γ i j|
        ≤ |P3norm (P.Δ n) (P.Info n (T n ω) (ηh n ω)) i j - P.Γn n P.η0 i j| +
          |P.Γn n P.η0 i j - Γ i j| := abs_sub_le _ _ _
      _ < δ := by linarith
  have := hφδ hd
  rw [Real.dist_eq] at this
  exact absurd hω (not_le.mpr (by simpa using this))

/-- **`thm:efficiency`(b), standard errors and coverage, information at the estimated nuisance** (general
`P3Model`): `studentized_coverage` with `Iₙ(Tₙ, η̂ₙ)` (`η̂ₙ ∈ H`) in place of `Iₙ(Tₙ, η*)`, under `InfoUnifOn H`. -/
theorem studentized_coverage_est {H : Set (P3Vec r)} {η : P3Vec r} (hinfo : P.InfoUnifOn H)
    {Γ : Matrix (Fin q) (Fin q) ℝ}
    (hΓ : Γ.PosDef) (hΓn : Tendsto (fun n => P.Γn n P.η0) atTop (𝓝 Γ)) {T : ℕ → P.Ω → P3Vec q}
    (hT : TendstoInDistribution T atTop id (fun _ => P.QM η) (multivariateGaussian 0 Γ⁻¹))
    {ηh : ℕ → P.Ω → P3Vec r} (hηh : ∀ n ω, ηh n ω ∈ H) (a : Fin q) :
    (∀ i j, TendstoInProb (Ω := fun _ => P.Ω) (fun _ => P.QM η) atTop
      (fun n ω => P3norm (P.Δ n) (P.Info n (T n ω) (ηh n ω)) i j) (Γ i j)) ∧
    0 < Γ⁻¹ a a ∧
    TendstoInProb (Ω := fun _ => P.Ω) (fun _ => P.QM η) atTop (fun n ω => seLoc P (ηh n ω) a n (T n ω))
      (Real.sqrt (Γ⁻¹ a a)) ∧
    ((∀ n, AEMeasurable (fun ω => seLoc P (ηh n ω) a n (T n ω)) (P.QM η)) →
      TendstoInDistribution (fun n ω => T n ω a / seLoc P (ηh n ω) a n (T n ω)) atTop id (fun _ => P.QM η)
        (gaussianReal 0 1) ∧
      ∀ z : ℝ, Tendsto (fun n => P.QM η {ω | |T n ω a| ≤ z * seLoc P (ηh n ω) a n (T n ω)}) atTop
        (𝓝 (gaussianReal 0 1 (Icc (-z) z)))) := by
  have hdet : Γ.det ≠ 0 := hΓ.det_pos.ne'
  have hpos : 0 < Γ⁻¹ a a := hΓ.inv.diag_pos
  have hspos : 0 < Real.sqrt (Γ⁻¹ a a) := Real.sqrt_pos.2 hpos
  have hBig := AsymptoticStats.TendstoInDistribution.isBigOP_one hT
  have hentry : ∀ i j, TendstoInProb (Ω := fun _ => P.Ω) (fun _ => P.QM η) atTop
      (fun n ω => P3norm (P.Δ n) (P.Info n (T n ω) (ηh n ω)) i j) (Γ i j) := fun i j =>
    tendstoInProb_info_at_est (φ := fun G => G i j) hinfo hΓn hBig hηh
      ((continuous_apply j).comp (continuous_apply i)).continuousAt
  have hcs : ContinuousAt (fun G : Matrix (Fin q) (Fin q) ℝ => Real.sqrt (G⁻¹ a a)) Γ :=
    Real.continuous_sqrt.continuousAt.comp (continuousAt_inv_apply hdet a a)
  have hse : TendstoInProb (Ω := fun _ => P.Ω) (fun _ => P.QM η) atTop
      (fun n ω => seLoc P (ηh n ω) a n (T n ω)) (Real.sqrt (Γ⁻¹ a a)) := by
    have := tendstoInProb_info_at_est (φ := fun G => Real.sqrt (G⁻¹ a a)) hinfo hΓn hBig hηh hcs
    simpa only [seLoc] using this
  refine ⟨hentry, hpos, hse, fun hm => ?_⟩
  have hga : Continuous (fun x : P3Vec q => x a) := by fun_prop
  have hXa : TendstoInDistribution (fun n ω => T n ω a) atTop (fun x : P3Vec q => x a) (fun _ => P.QM η)
      (multivariateGaussian 0 Γ⁻¹) := AsymptoticStats.TendstoInDistribution.continuous_comp' hga hT
  have hw : TendstoInProb (Ω := fun _ => P.Ω) (fun _ => P.QM η) atTop
      (fun n ω => (seLoc P (ηh n ω) a n (T n ω))⁻¹) (Real.sqrt (Γ⁻¹ a a))⁻¹ := by
    have := tendstoInProb_info_at_est (φ := fun G => (Real.sqrt (G⁻¹ a a))⁻¹) hinfo hΓn hBig hηh
      (hcs.inv₀ hspos.ne')
    simpa only [seLoc] using this
  have hmul := AsymptoticStats.TendstoInDistribution.mul_tendstoInProb hXa hw (fun n => (hm n).inv)
  constructor
  · have h2 := tendstoInDistribution_id_of_map hmul
      (map_coord_scaled_multivariateGaussian hΓ.inv.posSemidef a hpos)
    have : (fun n ω => T n ω a / seLoc P (ηh n ω) a n (T n ω)) =
        (fun n ω => (seLoc P (ηh n ω) a n (T n ω))⁻¹ * T n ω a) := by
      funext n ω; rw [div_eq_inv_mul]
    rw [this]; exact h2
  · intro z
    have hpair := AsymptoticStats.TendstoInDistribution.prodMk_tendstoInProb hXa hse hm
    have hlaw : (multivariateGaussian (0 : P3Vec q) Γ⁻¹).map (fun x : P3Vec q => x a) =
        gaussianReal 0 ((Real.sqrt (Γ⁻¹ a a)) ^ 2).toNNReal := by
      rw [Real.sq_sqrt hpos.le]
      simpa using (measurePreserving_eval_multivariateGaussian (μ := (0 : EuclideanSpace ℝ (Fin q)))
        hΓ.inv.posSemidef (i := a)).map_eq
    exact coverage_of_pair (by fun_prop) hspos hlaw hpair z

/-- The conclusion of `studentized_coverage_est` (information at `(Tₙ, η̂ₙ)`, under `P_{ϑ₀,η}`, coordinate `a`). -/
def _root_.GaussianLean.Skeleton.P3Model.CoverageAt (P : P3Model q r) (Γ : Matrix (Fin q) (Fin q) ℝ)
    (η : P3Vec r) (T : ℕ → P.Ω → P3Vec q) (ηh : ℕ → P.Ω → P3Vec r) (a : Fin q) : Prop :=
  (∀ i j, TendstoInProb (Ω := fun _ => P.Ω) (fun _ => P.QM η) atTop
      (fun n ω => P3norm (P.Δ n) (P.Info n (T n ω) (ηh n ω)) i j) (Γ i j)) ∧
    0 < Γ⁻¹ a a ∧
    TendstoInProb (Ω := fun _ => P.Ω) (fun _ => P.QM η) atTop (fun n ω => seLoc P (ηh n ω) a n (T n ω))
      (Real.sqrt (Γ⁻¹ a a)) ∧
    ((∀ n, AEMeasurable (fun ω => seLoc P (ηh n ω) a n (T n ω)) (P.QM η)) →
      TendstoInDistribution (fun n ω => T n ω a / seLoc P (ηh n ω) a n (T n ω)) atTop id (fun _ => P.QM η)
        (gaussianReal 0 1) ∧
      ∀ z : ℝ, Tendsto (fun n => P.QM η {ω | |T n ω a| ≤ z * seLoc P (ηh n ω) a n (T n ω)}) atTop
        (𝓝 (gaussianReal 0 1 (Icc (-z) z))))

/-- `studentized_coverage_est` in the form `CoverageAt`. -/
theorem coverageAt_of_est {H : Set (P3Vec r)} {η : P3Vec r} (hinfo : P.InfoUnifOn H)
    {Γ : Matrix (Fin q) (Fin q) ℝ}
    (hΓ : Γ.PosDef) (hΓn : Tendsto (fun n => P.Γn n P.η0) atTop (𝓝 Γ)) {T : ℕ → P.Ω → P3Vec q}
    (hT : TendstoInDistribution T atTop id (fun _ => P.QM η) (multivariateGaussian 0 Γ⁻¹))
    {ηh : ℕ → P.Ω → P3Vec r} (hηh : ∀ n ω, ηh n ω ∈ H) (a : Fin q) : P.CoverageAt Γ η T ηh a :=
  studentized_coverage_est hinfo hΓ hΓn hT hηh a

end P3Model

end MLEJets.Bridge
