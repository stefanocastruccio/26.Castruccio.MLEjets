import MLEJets.Bridge.P3CentNuisGamma
import MLEJets.Bridge.P3OneStepNuisPaperH

/-!
# `thm:onestep` and `prop:uniform` with nuisance, unknown smoothness, the paper's assumptions

Paper: `supp/part3.tex`, `thm:onestep`, `prop:uniform` with Assumptions E–G for the model `ϑ ↦ f_{ϑ,η*}` and
Assumption H (`AssHS`), on the centred model with nuisance `centNuisCov`. Norming and limit are those of the model at
`η*`, as in the paper (`Δ_h = Δ_h(η*) = diag(J_h(η*))^{-1/2}`, `Γ = Γ(η*)`, Assumption G at `η*`); the (c)-conditions
of `centNuis_conds` hold for any norming with an envelope system, so no change of norming (`lem:pc-norm`) is needed.

* `centNuisS_ingredients`: `Γₙ(η₀) → Γ` (`thm:lanS` for the slice at `η*`, transported by `centNuis_Γn_eq`, then
  `Γₙ(η*) - Γₙ(η₀) → 0`), the uniform score expansion at `η*` and `InfoUnif η*` (`centNuis_unif_paper`), the Whittle
  information at `(θ_u,η*)` uniformly close to `Γₙ(η₀)` (`whittleS_cont` for the model at `η*`, `thm:infoS` at `η*`
  transported by `centNuis_Info_zero_eq`), and at every `η ∈ H` contiguity, `Zₙ(η)-Zₙ(η₀) → 0` and `Zₙ(η) ⇒ N(0,Γ)`;
* **`P3_thm_onestepS_nuis_paper`** (`thm:onestep`, unknown smoothness, with nuisance);
* **`P3_prop_uniformS_nuis_paper`** (`prop:uniform`, same case).

The pilot is a statistic of the grid data at stage `n` (`IsStageStat`), as in `P3_thm_onestep_nuis_paper` (38l).
Modelling convention of `thm:lanS` (likelihood, `Iₙ`, `J_h` read in `Θ'ₙ ⊂ A_h^{-1}(U)`) and guard `A_h(ϑ̃^c) ∉ U`
(`centCalU`) as in `P3_thm_onestepS_paper`.

All class 1 (no `sorry`, no `axiom`).
-/

namespace MLEJets.Bridge

open Real MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton GaussianLean.L2Compression
open GaussianLean.Poisson GaussianLean.TaperGrid MLEJets.Partials19b AsymptoticStats

set_option linter.unusedSectionVars false

variable {p r d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

section cnPaper

variable {L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    {H H' : Set (P3Vec r)} {η0 : P3Vec r} {γ' CN : ℝ}
    {dηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {dηpd : P3Vec r → Jet p → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}

/-- **The ingredients of `thm:onestep` / `prop:uniform`, unknown smoothness, with nuisance.** Assumption H (`hH`),
Assumptions E–F at `η*` (part of `hH`), Assumption G at `η*` (`hG`, `hG2`, `hΓ`), the setting (`d ≥ 1`, grid
`G_h = hℤ^d ∩ D`, `0 < h ≤ 1`, `h → 0`); norming `Δ_h(η*)` (`centDelta` of `L η*`). -/
theorem centNuisS_ingredients (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd) (hU : IsOpen U) (hUc : Convex ℝ U)
    (hx₀ : x₀ ∈ U) (hd : 1 ≤ d) (N : ℕ → ℕ) (noise : Option (Fin (p + 2))) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    {ηs : P3Vec r} (hηs : ηs ∈ H)
    (hG : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (h n) 0, centEnv γ (h n) a ω ^ 2 ≤
      C * ((volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
        ∫ ω in gridCube (d := d) (h n) 0, centSym (L ηs) x₀ (h n) a ω * centSym (L ηs) x₀ (h n) a ω))
    {Γ : Matrix (Fin (p + 2)) (Fin (p + 2)) ℝ}
    (hG2 : Tendsto (fun n => P3norm (fun a => centDelta Dd (L ηs) x₀ h n a)
      (p3JmatS h (fun n a => centSym (L ηs) x₀ (h n) a) ((volume (closure Dd)).toReal / (2 * π) ^ d) n)) atTop (𝓝 Γ))
    (hΓ : Γ.PosDef)
    (A : P3Atoms (p + 2) r (centNuisCov hH hU hUc hx₀ N (centDelta Dd (L ηs) x₀ h) noise h m
      (centDelta_pos (hH.F ηs hηs) hd hh hh1 hDd0 hG) hh hh1 hm).toCovData.N) :
    let cD := (volume (closure Dd)).toReal / (2 * π) ^ d
    let D := (centNuisCov hH hU hUc hx₀ N (centDelta Dd (L ηs) x₀ h) noise h m
      (centDelta_pos (hH.F ηs hηs) hd hh hh1 hDd0 hG) hh hh1 hm).toCovData
    let P := D.toModel A
    let Mw := centModel (hH.E ηs hηs) (hH.F ηs hηs) hU hUc hx₀ (hH.logScale ηs hηs) N ηs (centDelta Dd (L ηs) x₀ h)
      noise h m (centDelta_pos (hH.F ηs hηs) hd hh hh1 hDd0 hG) hh hh1 hm
    Tendsto (fun n => P.Γn n P.η0) atTop (𝓝 Γ) ∧
    UnifScoreApprox (Ω := fun _ => P.Ω) (fun _ => P.QM P.η0)
      (fun n v ω => WithLp.ofLp (P.score n (WithLp.toLp 2 v) ηs ω)) (fun n ω => WithLp.ofLp (P.Z n P.η0 ω))
      (fun n => P.Γn n P.η0) ∧
    P.InfoUnif ηs ∧
    (∀ T ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ u : P3Vec (p + 2), ‖u‖ ≤ T → ∀ i j,
      |(P3norm (P.Δ n) (Mw.JwS cD n u) - P.Γn n P.η0) i j| ≤ ε) ∧
    (∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : P3Vec (p + 2)) T ⊆
      centCalU (hH.E ηs hηs) (hH.F ηs hηs) hU hUc hx₀ (hH.logScale ηs hηs) N ηs (centDelta Dd (L ηs) x₀ h)
        noise h m (centDelta_pos (hH.F ηs hηs) hd hh hh1 hDd0 hG) hh hh1 hm n) ∧
    ∀ η ∈ H, P3MutContig (fun n => P.Pn n 0 η) (fun n => P.Pn n 0 P.η0) ∧
      TendstoInMeasure (P.QM η) (fun n ω => P.Z n η ω - P.Z n P.η0 ω) atTop 0 ∧
      Tendsto (fun n => P.Γn n η) atTop (𝓝 Γ) ∧
      TendstoInDistribution (fun n => P.Z n η) atTop id (fun _ => P.QM η)
        (ProbabilityTheory.multivariateGaussian 0 Γ) := by
  intro cD D P Mw
  have hE := hH.E ηs hηs
  have hF := hH.F ηs hηs
  have hLS := hH.logScale ηs hηs
  obtain ⟨CG, hCG⟩ := hG
  have hcD : 0 < cD := div_pos hDd0 (pow_pos (by positivity) _)
  have hΔpos := centDelta_pos hF hd hh hh1 hDd0 ⟨CG, hCG⟩
  have hES := centEnv_gridEnvSys_of_assF hF hd hh hh1 htend hΔpos hcD (fun n a => rfl) hCG
  have hgrid' : ∀ n j, h n • zE (m n j) ∈ Dd := fun n j => (hgrid n _).2 ⟨j, rfl⟩
  have hΔ0 := centDelta_tendsto_zero (fun n a => (hΔpos n a).le) hES
  have hΔlog := centDelta_log_tendsto_zero hh hh1 (fun n a => (hΔpos n a).le) hES
  -- (c)-conditions at every `e ∈ H` (norming `Δ_h(η*)`)
  obtain ⟨-, hcond⟩ := centNuis_conds hH hU hUc hx₀ N (centDelta Dd (L ηs) x₀ h) noise h m hΔpos hh hh1 hm hDd hDd0
    hgrid' hES A
  -- `Γₙ(η*) → Γ`: `thm:lanS` for the model at `η*`, transported
  obtain ⟨hΓs', -, -⟩ := P3_thm_lanS hE hF hU hUc hx₀ hLS hd N ηs noise h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid
    ⟨CG, hCG⟩ hG2 hΓ A
  have hΓs : Tendsto (fun n => P.Γn n ηs) atTop (𝓝 Γ) := hΓs'.congr fun n =>
    (centNuis_Γn_eq hH hU hUc hx₀ N _ noise h m hΔpos hh hh1 hm A hηs ηs A n).symm
  obtain ⟨-, hΓd, -⟩ := hcond ηs hηs
  have hΓ0 : Tendsto (fun n => P.Γn n P.η0) atTop (𝓝 Γ) := by
    have := hΓs.sub hΓd
    rw [sub_zero] at this
    exact this.congr fun n => sub_sub_cancel _ _
  -- score and information at `η*`
  obtain ⟨hsc, hinfo⟩ := centNuis_unif_paper hH hU hUc hx₀ N _ noise h m hΔpos hh hh1 hm hDd hDd0 hgrid' hES A hηs
  refine ⟨hΓ0, hsc, hinfo, ?_, fun T => centCalU_ball hE hF hU hUc hx₀ hLS N ηs _ noise h m hΔpos hh hh1 hm hΔ0
    hΔlog T, fun η hη => ?_⟩
  · -- Whittle information at `(θ_u,η*)`
    intro T ε hε
    obtain ⟨Cb, -, hLoc⟩ := centModel_localM hE hF hU hUc hx₀ hLS N ηs _ noise h m hΔpos hh hh1 hm hDd hDd0
      hgrid' hES
    have hW := P3FoldModelN.whittleS_cont (M := Mw) (Cs := max Cb 1) (cD := cD)
      (le_max_right _ _ |>.trans' zero_le_one) hcD.le (hLoc (fun _ _ => 0))
      (fun n a => (continuous_centEnv (hh n) a).measurable) (fun n a ω => centEnv_nonneg _ a ω)
      (fun n a => (centEnv_bdd (fun j => (hF.order j).1) (hh n) (hh1 n)).imp fun B hB ω => hB a ω) hES
      (fun n => centModel_dθ_meas hE hF hU hUc hx₀ hLS N ηs _ noise h m _ hh hh1 hm n)
    have hI := P3_thm_infoS' hE hF hU hUc hx₀ hLS hd N ηs noise h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid
      ⟨CG, hCG⟩ A
    -- `Δ(J_h(0,η*) - Iₙ(0,η*))Δ → 0` in the nuisance model
    have hJ0 : Tendsto (fun n => P3norm (P.Δ n) (Mw.JwS cD n 0) - P.Γn n ηs) atTop (𝓝 0) := by
      have h2 := hI.neg
      rw [neg_zero] at h2
      refine h2.congr fun n => ?_
      have e1 : P.Info n 0 ηs = _ :=
        centNuis_Info_zero_eq hH hU hUc hx₀ N _ noise h m hΔpos hh hh1 hm A hηs ηs _ hΔpos A n
      have e2 : Mw.JwS cD n 0 = _ := centModel_JwS_zero hE hF hU hUc hx₀ hLS N ηs _ noise h m hΔpos hh hh1 hm cD n
      rw [P3Model.Γn, e1, e2, P3norm_sub, neg_sub]
      rfl
    have hcv : ∀ (f : ℕ → Matrix (Fin (p + 2)) (Fin (p + 2)) ℝ), Tendsto f atTop (𝓝 0) →
        ∀ᶠ n in atTop, ∀ i j, |f n i j| ≤ ε / 3 := fun f hf =>
      eventually_all.2 fun i => eventually_all.2 fun j => by
        have hij : Tendsto (fun n => f n i j) atTop (𝓝 0) := by
          simpa using tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hf i) j
        exact (hij.eventually (Metric.closedBall_mem_nhds (0 : ℝ) (show (0 : ℝ) < ε / 3 by positivity))).mono
          fun n hn => by simpa [Real.dist_eq] using hn
    filter_upwards [hW T (ε / 3) (by positivity), hcv _ hJ0, hcv _ hΓd] with n h1 h2 h3 u hu i j
    have a1 := abs_le.1 (h1 u hu i j)
    have a2 := abs_le.1 (h2 i j)
    have a3 := abs_le.1 (h3 i j)
    have e1 : P3norm (Mw.Δ n) (Mw.JwS cD n u - Mw.JwS cD n 0) i j =
        P3norm (P.Δ n) (Mw.JwS cD n u) i j - P3norm (P.Δ n) (Mw.JwS cD n 0) i j := by
      rw [P3norm_sub, Matrix.sub_apply]; rfl
    rw [e1] at a1
    simp only [Matrix.sub_apply] at a1 a2 a3 ⊢
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · obtain ⟨-, hΓe, hMC, hZe, -, hLAN⟩ := hcond η hη
    have hΓη : Tendsto (fun n => P.Γn n η) atTop (𝓝 Γ) := by
      have := hΓe.add hΓ0
      rw [zero_add] at this
      exact this.congr fun n => sub_add_cancel _ _
    exact ⟨hMC, hZe, hΓη, P.clt_of_LAN hLAN hΓη⟩

/-- **`thm:onestep` (unknown smoothness, with nuisance), the paper's assumptions.** Assumption H (`hH`: `H' ⊇ H`
open convex, `H ∋ η₀` compact, `ass:H`(i) on `U × H'`, Assumptions E–F at every `η ∈ H` with common `U`, `γ_j`), and
Assumptions E–G for the model at `η* ∈ H` (E–F from `hH`; G: `hG`, `hG2`, `hΓ`), the setting (`d ≥ 1`, the grid
`G_h = hℤ^d ∩ D`, `D` measurable, bounded, `|D̄| > 0`, `|∂D| = 0`, `0 < h ≤ 1`, `h → 0`); norming and limit at `η*`
(`Δ_h = Δ_h(η*)`, `Γ = Γ(η*)`, as in the paper's remark after `thm:onestep`). For a pilot
`ũ = Δ_h⁻¹(ϑ̃^c - ϑ₀^c) = O_P(1)` under `P₀`, computed from the grid data (`IsStageStat`), and
`Î ∈ {I_h(ũ,η*), J_h(ũ,η*)}` (exact or Whittle information at `(ϑ̃,η*)`), the one-step estimator
`T = ũ + (ΔÎΔ)⁻¹Δ∇ℓ_h(ũ,η*)` (`T = ũ` if `A_h(ϑ̃^c) ∉ U` or `Î` is singular) satisfies, for every `η ∈ H`,
`T = Γₙ⁻¹Zₙ(η) + o_P(1)` under `P_{ϑ₀,η}` (`Γₙ → Γ`) and, when measurable, `T ⇒ N(0,Γ⁻¹)` under `P_{ϑ₀,η}`. -/
theorem P3_thm_onestepS_nuis_paper (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd) (hU : IsOpen U) (hUc : Convex ℝ U)
    (hx₀ : x₀ ∈ U) (hd : 1 ≤ d) (N : ℕ → ℕ) (noise : Option (Fin (p + 2))) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    {ηs : P3Vec r} (hηs : ηs ∈ H)
    (hG : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (h n) 0, centEnv γ (h n) a ω ^ 2 ≤
      C * ((volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
        ∫ ω in gridCube (d := d) (h n) 0, centSym (L ηs) x₀ (h n) a ω * centSym (L ηs) x₀ (h n) a ω))
    {Γ : Matrix (Fin (p + 2)) (Fin (p + 2)) ℝ}
    (hG2 : Tendsto (fun n => P3norm (fun a => centDelta Dd (L ηs) x₀ h n a)
      (p3JmatS h (fun n a => centSym (L ηs) x₀ (h n) a) ((volume (closure Dd)).toReal / (2 * π) ^ d) n)) atTop (𝓝 Γ))
    (hΓ : Γ.PosDef)
    (A : P3Atoms (p + 2) r (centNuisCov hH hU hUc hx₀ N (centDelta Dd (L ηs) x₀ h) noise h m
      (centDelta_pos (hH.F ηs hηs) hd hh hh1 hDd0 hG) hh hh1 hm).toCovData.N) :
    let cD := (volume (closure Dd)).toReal / (2 * π) ^ d
    let D := (centNuisCov hH hU hUc hx₀ N (centDelta Dd (L ηs) x₀ h) noise h m
      (centDelta_pos (hH.F ηs hηs) hd hh hh1 hDd0 hG) hh hh1 hm).toCovData
    let P := D.toModel A
    let Mw := centModel (hH.E ηs hηs) (hH.F ηs hηs) hU hUc hx₀ (hH.logScale ηs hηs) N ηs (centDelta Dd (L ηs) x₀ h)
      noise h m (centDelta_pos (hH.F ηs hηs) hd hh hh1 hDd0 hG) hh hh1 hm
    ∀ (ut : ℕ → P.Ω → P3Vec (p + 2)) (Ihat : ℕ → P.Ω → Matrix (Fin (p + 2)) (Fin (p + 2)) ℝ)
      (T : ℕ → P.Ω → P3Vec (p + 2)),
      P3OP (P.QM P.η0) ut → D.IsStageStat ut →
      (Ihat = (fun n ω => P.Info n (ut n ω) ηs) ∨ Ihat = (fun n ω => Mw.JwS cD n (ut n ω))) →
      P.IsOneStep ηs (centCalU (hH.E ηs hηs) (hH.F ηs hηs) hU hUc hx₀ (hH.logScale ηs hηs) N ηs
        (centDelta Dd (L ηs) x₀ h) noise h m (centDelta_pos (hH.F ηs hηs) hd hh hh1 hDd0 hG) hh hh1 hm) ut Ihat T →
      ∀ η ∈ H, P.Expand T η ∧ ((∀ n, AEMeasurable (T n) (P.QM η)) →
        TendstoInDistribution T atTop id (fun _ => P.QM η) (ProbabilityTheory.multivariateGaussian 0 Γ⁻¹)) := by
  intro cD D P Mw ut Ihat T hpilot hstat hIh hT η hη
  obtain ⟨hΓ0, hsc, hinfo, hJw, hballs, hcondH⟩ := centNuisS_ingredients hH hU hUc hx₀ hd N noise h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid hηs hG hG2 hΓ A
  obtain ⟨c, C, hc0, hEig⟩ := P3_eig_of_tendsto hΓ0 hΓ
  have hcm := D.isCovModel_toModel A
  have hGa := hcm.toP3IsCovAt.isGaussian.toModel
  have hadm : P.AdmissibleI ηs ut Ihat := by
    intro i j
    rcases hIh with rfl | rfl
    · simp only [sub_self, P3norm, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_apply]
      intro ε hε; simp [hε.ne']
    · refine P3_oP_of_OP_unif (P.QM P.η0) (fun n u => P3norm (P.Δ n) (Mw.JwS cD n u - P.Info n u ηs) i j)
        ut (fun T' ε hε => ?_) hpilot
      filter_upwards [hJw T' (ε / 2) (by positivity), hinfo T' (ε / 2) (by positivity)] with n h1 h2 u hu
      have e : P3norm (P.Δ n) (Mw.JwS cD n u - P.Info n u ηs) i j =
          (P3norm (P.Δ n) (Mw.JwS cD n u) - P.Γn n P.η0) i j - (P3norm (P.Δ n) (P.Info n u ηs) - P.Γn n P.η0) i j := by
        simp only [P3norm_apply, Matrix.sub_apply]; ring
      rw [e]
      have a1 := abs_le.1 (h1 u hu i j); have a2 := abs_le.1 (h2 u hu i j)
      exact abs_le.2 ⟨by linarith, by linarith⟩
  have hexp0 : P.Expand T P.η0 := P3Model.p3_expand_oneStep_of_unif hGa hc0 hEig hsc hinfo hballs hpilot hadm hT
  -- `T` is a statistic of the stage-`n` data
  have hTs : D.IsStageStat T := by
    intro n ω ω' hω
    have hu := hstat n ω ω' hω
    have hI : Ihat n ω = Ihat n ω' := by rcases hIh with rfl | rfl <;> simp only [hu]
    have hs := D.isStageStat_score A (fun _ => ut n ω') ηs n ω ω' hω
    rw [hT n ω, hT n ω', hu, hI]
    simp only at hs
    rw [hs]
  obtain ⟨hMC, hZ, -, hclt⟩ := hcondH η hη
  have hexp : P.Expand T η := D.expand_transfer_stat A hMC.2 hZ
    (hEig.mono fun n hn v => P3act_inv_le_of_eigIn hc0 hn v) hTs hexp0
  exact ⟨hexp, fun hm => P.asN_of_expand hexp hclt hΓ0 hΓ hm⟩

/-- **`prop:uniform` (unknown smoothness, with nuisance), the paper's assumptions** (those of
`P3_thm_onestepS_nuis_paper`): with `θ_u = (ϑ₀^c + Δ_hu, η*)`, for every `T`, under `P_{ϑ₀,η*}`,
`sup_{|u|≤T}|Δ∇ℓ_h(θ_u) - Z_h(η*) + Γu| → 0` in probability, and `sup_{|u|≤T}` of the entries of `ΔI_h(θ_u)Δ - Γ`
and of `ΔJ_h(θ_u)Δ - Γ` tends to `0`. -/
theorem P3_prop_uniformS_nuis_paper (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd) (hU : IsOpen U) (hUc : Convex ℝ U)
    (hx₀ : x₀ ∈ U) (hd : 1 ≤ d) (N : ℕ → ℕ) (noise : Option (Fin (p + 2))) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    {ηs : P3Vec r} (hηs : ηs ∈ H)
    (hG : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (h n) 0, centEnv γ (h n) a ω ^ 2 ≤
      C * ((volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
        ∫ ω in gridCube (d := d) (h n) 0, centSym (L ηs) x₀ (h n) a ω * centSym (L ηs) x₀ (h n) a ω))
    {Γ : Matrix (Fin (p + 2)) (Fin (p + 2)) ℝ}
    (hG2 : Tendsto (fun n => P3norm (fun a => centDelta Dd (L ηs) x₀ h n a)
      (p3JmatS h (fun n a => centSym (L ηs) x₀ (h n) a) ((volume (closure Dd)).toReal / (2 * π) ^ d) n)) atTop (𝓝 Γ))
    (hΓ : Γ.PosDef)
    (A : P3Atoms (p + 2) r (centNuisCov hH hU hUc hx₀ N (centDelta Dd (L ηs) x₀ h) noise h m
      (centDelta_pos (hH.F ηs hηs) hd hh hh1 hDd0 hG) hh hh1 hm).toCovData.N) :
    let cD := (volume (closure Dd)).toReal / (2 * π) ^ d
    let D := (centNuisCov hH hU hUc hx₀ N (centDelta Dd (L ηs) x₀ h) noise h m
      (centDelta_pos (hH.F ηs hηs) hd hh hh1 hDd0 hG) hh hh1 hm).toCovData
    let P := D.toModel A
    let Mw := centModel (hH.E ηs hηs) (hH.F ηs hηs) hU hUc hx₀ (hH.logScale ηs hηs) N ηs (centDelta Dd (L ηs) x₀ h)
      noise h m (centDelta_pos (hH.F ηs hηs) hd hh hh1 hDd0 hG) hh hh1 hm
    (∀ T ε : ℝ, 0 < ε → Tendsto (fun n => P.QM ηs {ω | ∃ u : P3Vec (p + 2), ‖u‖ ≤ T ∧
      ε ≤ ‖P.score n u ηs ω - P.Z n ηs ω + P3act Γ u‖}) atTop (𝓝 0)) ∧
    (∀ T ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ u : P3Vec (p + 2), ‖u‖ ≤ T → ∀ i j,
      |(P3norm (P.Δ n) (P.Info n u ηs) - Γ) i j| ≤ ε ∧ |(P3norm (P.Δ n) (Mw.JwS cD n u) - Γ) i j| ≤ ε) := by
  intro cD D P Mw
  obtain ⟨hΓn, hU', hinfo, hJw, -, hcondH⟩ := centNuisS_ingredients hH hU hUc hx₀ hd N noise h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid hηs hG hG2 hΓ A
  obtain ⟨hcont, hZ, -, -⟩ := hcondH ηs hηs
  refine ⟨fun T ε hε => ?_, fun T ε hε => ?_⟩
  · -- under `P₀`, with `Zₙ(η₀)`
    have h0 := P3Model.scoreUnif_Gamma (M := P) hU' hΓn T (ε / 2) (by positivity)
    -- transfer to `P_{ϑ₀,η*}` (stage events)
    have h1 := D.tendsto_stage_transfer A hcont.2
      (Ev := fun n => {ω | ∃ u : P3Vec (p + 2), ‖u‖ ≤ T ∧ ε / 2 ≤ ‖P.score n u ηs ω - P.Z n P.η0 ω + P3act Γ u‖})
      (fun n ω ω' hω => by
        have hs0 : P.score n 0 P.η0 ω = P.score n 0 P.η0 ω' := D.isStageStat_score A (fun _ => 0) P.η0 n ω ω' hω
        have hsu : ∀ u, P.score n u ηs ω = P.score n u ηs ω' := fun u =>
          D.isStageStat_score A (fun _ => u) ηs n ω ω' hω
        show (∃ u : P3Vec (p + 2), ‖u‖ ≤ T ∧ ε / 2 ≤ ‖P.score n u ηs ω - P.score n 0 P.η0 ω + P3act Γ u‖) ↔
          (∃ u : P3Vec (p + 2), ‖u‖ ≤ T ∧ ε / 2 ≤ ‖P.score n u ηs ω' - P.score n 0 P.η0 ω' + P3act Γ u‖)
        simp only [hsu, hs0]) h0
    -- `Zₙ(η*) - Zₙ(η₀) → 0` under `P_{ϑ₀,η*}`
    have h2 := tendstoInMeasure_iff_norm.1 hZ (ε / 2) (by positivity)
    have h3 := h1.add h2
    rw [add_zero] at h3
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3 (fun _ => zero_le) fun n => ?_
    refine (measure_mono ?_).trans (measure_union_le _ _)
    rintro ω ⟨u, hu, hεu⟩
    have htri : ‖P.score n u ηs ω - P.Z n ηs ω + P3act Γ u‖ ≤
        ‖P.score n u ηs ω - P.Z n P.η0 ω + P3act Γ u‖ + ‖P.Z n ηs ω - P.Z n P.η0 ω‖ := by
      have e : P.score n u ηs ω - P.Z n ηs ω + P3act Γ u =
          (P.score n u ηs ω - P.Z n P.η0 ω + P3act Γ u) - (P.Z n ηs ω - P.Z n P.η0 ω) := by abel
      rw [e]; exact norm_sub_le _ _
    by_cases h1 : ε / 2 ≤ ‖P.score n u ηs ω - P.Z n P.η0 ω + P3act Γ u‖
    · exact Or.inl ⟨u, hu, h1⟩
    · refine Or.inr ?_
      show ε / 2 ≤ ‖P.Z n ηs ω - P.Z n P.η0 ω - (0 : P.Ω → P3Vec (p + 2)) ω‖
      rw [Pi.zero_apply, sub_zero]
      push_neg at h1
      linarith
  · have hI := hinfo T (ε / 2) (by positivity)
    have hJ' := hJw T (ε / 2) (by positivity)
    have hT0 : Tendsto (fun n => P.Γn n P.η0 - Γ) atTop (𝓝 0) := by simpa using hΓn.sub_const Γ
    have hG' : ∀ᶠ n in atTop, ∀ i j, |(P.Γn n P.η0 - Γ) i j| ≤ ε / 2 :=
      eventually_all.2 fun i => eventually_all.2 fun j => by
        have hij : Tendsto (fun n => (P.Γn n P.η0 - Γ) i j) atTop (𝓝 0) := by
          exact ((continuous_apply j).comp (continuous_apply i)).continuousAt.tendsto.comp hT0
        exact (hij.eventually (Metric.closedBall_mem_nhds (0 : ℝ) (show (0 : ℝ) < ε / 2 by positivity))).mono
          fun n hn => by simpa [Real.dist_eq] using hn
    filter_upwards [hI, hJ', hG'] with n h1 h2 h3 u hu i j
    have a1 := abs_le.1 (h1 u hu i j); have a2 := abs_le.1 (h2 u hu i j); have a3 := abs_le.1 (h3 i j)
    simp only [Matrix.sub_apply] at a1 a2 a3 ⊢
    exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩

end cnPaper

end MLEJets.Bridge
