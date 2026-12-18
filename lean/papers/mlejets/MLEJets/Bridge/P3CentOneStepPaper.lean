import MLEJets.Bridge.P3CentOneStep
import MLEJets.Bridge.P3FoldNWhittle
import MLEJets.Bridge.P3OneStepL2Paper

/-!
# `thm:onestep` and `prop:uniform` (unknown smoothness, no nuisance) from the paper's hypotheses

Paper: `supp/part3.tex`, `thm:onestep`, `prop:uniform` with Assumptions E–G (`sec:unknown`), no nuisance; the step
is written in the centred coordinates and guarded by `U` of Assumption F (`ϑ̂ = ϑ̃` if `ϑ̃ ∉ U` or `Î` singular).

* `centModel_JwS_zero`: `J_h(ϑ₀^c)` (`JwS` at `u = 0`) is the Whittle information `J_h` of Assumption G
  (`p3JmatS` of the centred symbols `centSym`);
* `centModel_dθ_meas`: `ω ↦ ∂_af^c(v,ω)` is measurable on `Θ'` (Assumptions E–F);
* `centCalU`, `centCalU_ball`: the guard `𝒰ₙ = {u : A_h(ϑ₀^c + Δₙu) ∈ U}`, containing every ball eventually;
* `centOneStep_unif`: `sup_{|u|≤T}|ΔIₙ(θ_u)Δ - Γ|` and `sup_{|u|≤T}|ΔJ_h(θ_u)Δ - Γ|` tend to `0` (Whittle continuity
  `whittleS_cont` with the logarithmic envelope, `centOneStep_ingredients`, Assumption G);
* `P3_thm_onestepS_paper` (**`thm:onestep`**, unknown smoothness, no nuisance) and `P3_prop_uniformS_paper`
  (**`prop:uniform`**, same case).

Modelling convention (as in `thm:lanS`, `centModel`): the likelihood, its score and `Iₙ`, `J_h` at `θ_u` are read in
`Θ'ₙ = A_h^{-1}(U ∩ B(ϑ₀,1)) ∩ {|β-β₀| < ε₀/2}`; every ball lies in `{u : θ_u ∈ Θ'ₙ}` eventually.

All class 1 (no `sorry`, no `axiom`).
-/

namespace MLEJets.Bridge

open Real MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton GaussianLean.L2Compression
open GaussianLean.Poisson MLEJets.Partials19b

set_option linter.unusedSectionVars false

variable {p r d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

section centAPI

variable {L : Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    (hE : AssE L x₀ U) (hF : AssF L x₀ U γ) (hU : IsOpen U) (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U)
    (hLS : ∀ x ω, L x ω = x.1 + L (0, x.2) ω)
    (N : ℕ → ℕ) (η0 : P3Vec r) (Δ : ℕ → Fin (p + 2) → ℝ) (noise : Option (Fin (p + 2))) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hΔ : ∀ n a, 0 < Δ n a) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n))

/-- `J_h(ϑ₀^c)` is the Whittle information of Assumption G. -/
lemma centModel_JwS_zero (cD : ℝ) (n : ℕ) :
    (centModel hE hF hU hUc hx₀ hLS N η0 Δ noise h m hΔ hh hh1 hm).JwS cD n 0 =
      p3JmatS h (fun n a => centSym L x₀ (h n) a) cD n := by
  set M := centModel hE hF hU hUc hx₀ hLS N η0 Δ noise h m hΔ hh hh1 hm
  have hs : ∀ a, M.symS n 0 a = centSym L x₀ (h n) a := fun a => by
    funext ω
    unfold P3FoldModelN.symS
    rw [M.ptS_zero]
    show foldSum (h n) (fun ω => Real.exp (L (cent x₀.2.2 (h n) (ofJet x₀)) ω) *
      pd L (cent x₀.2.2 (h n) (ofJet x₀)) (centLin (h n) (EuclideanSpace.single a 1)) ω) ω /
      foldSum (h n) (fun ω => Real.exp (L (cent x₀.2.2 (h n) (ofJet x₀)) ω)) ω = _
    rw [cent_ofJet]; rfl
  ext a b
  simp only [P3FoldModelN.JwS, p3JmatS, Matrix.of_apply, hs]
  rfl

/-- `ω ↦ ∂_af^c(v,ω)` is measurable at every `v ∈ Θ'ₙ`. -/
lemma centModel_dθ_meas (n : ℕ) :
    ∀ v ∈ (centModel hE hF hU hUc hx₀ hLS N η0 Δ noise h m hΔ hh hh1 hm).Θ' n, ∀ a,
      Measurable ((centModel hE hF hU hUc hx₀ hLS N η0 Δ noise h m hΔ hh hh1 hm).dθ n v a) := fun v hv a =>
  (hE.cont _ hv.1.1).measurable.mul (measurable_pd_of_mem hE hF hU hv.1.1 _)

/-- The guard of the one-step estimator in local centred coordinates: `𝒰ₙ = {u : A_h(ϑ₀^c + Δₙu) ∈ U}`. -/
def centCalU (n : ℕ) : Set (P3Vec (p + 2)) :=
  {u | cent x₀.2.2 (h n) ((centModel hE hF hU hUc hx₀ hLS N η0 Δ noise h m hΔ hh hh1 hm).pt n u) ∈ U}

/-- `𝒰ₙ` contains every ball eventually (`Δₙ → 0`, `Δ_ββlog(1/h) → 0`). -/
lemma centCalU_ball (hΔ0 : ∀ a, Tendsto (fun n => Δ n a) atTop (𝓝 0))
    (hΔlog : Tendsto (fun n => Δ n (Fin.succ (Fin.last p)) * Real.log (1 / h n)) atTop (𝓝 0)) (T : ℝ) :
    ∀ᶠ n in atTop, Metric.closedBall (0 : P3Vec (p + 2)) T ⊆
      centCalU hE hF hU hUc hx₀ hLS N η0 Δ noise h m hΔ hh hh1 hm n := by
  filter_upwards [centModel_ball_sub hE hF hU hUc hx₀ hLS N η0 Δ noise h m hΔ hh hh1 hm hΔ0 hΔlog T] with n hn u hu
  have hu' : WithLp.ofLp u ∈ Metric.closedBall (0 : Fin (p + 2) → ℝ) T := by
    rw [mem_closedBall_zero_iff] at hu ⊢
    exact (norm_ofLp_le_euclid u).trans hu
  exact (hn hu').1.1.1

end centAPI

/-- **The uniform information approximations of `prop:uniform` (unknown smoothness, no nuisance)**: under the
hypotheses of `P3_thm_lanS` with `r = 0`, uniformly on `|u| ≤ T`, `ΔIₙ(θ_u)Δ → Γ` and `ΔJ_h(θ_u)Δ → Γ` entrywise. -/
theorem centOneStep_unif {L : Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    (hE : AssE L x₀ U) (hF : AssF L x₀ U γ) (hU : IsOpen U) (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U)
    (hLS : ∀ x ω, L x ω = x.1 + L (0, x.2) ω) (hd : 1 ≤ d)
    (N : ℕ → ℕ) (η0 : P3Vec 0) (noise : Option (Fin (p + 2))) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    (hG : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (h n) 0, centEnv γ (h n) a ω ^ 2 ≤
      C * ((volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
        ∫ ω in gridCube (d := d) (h n) 0, centSym L x₀ (h n) a ω * centSym L x₀ (h n) a ω))
    {Γ : Matrix (Fin (p + 2)) (Fin (p + 2)) ℝ}
    (hG2 : Tendsto (fun n => P3norm (fun a => centDelta Dd L x₀ h n a)
      (p3JmatS h (fun n a => centSym L x₀ (h n) a) ((volume (closure Dd)).toReal / (2 * π) ^ d) n)) atTop (𝓝 Γ))
    (hΓ : Γ.PosDef)
    (A : P3Atoms (p + 2) 0 (centModel hE hF hU hUc hx₀ hLS N η0 (centDelta Dd L x₀ h) noise h m
      (centDelta_pos hF hd hh hh1 hDd0 hG) hh hh1 hm).toFoldCov.toCovData.N) :
    let cD := (volume (closure Dd)).toReal / (2 * π) ^ d
    let M := centModel hE hF hU hUc hx₀ hLS N η0 (centDelta Dd L x₀ h) noise h m
      (centDelta_pos hF hd hh hh1 hDd0 hG) hh hh1 hm
    let P := M.toFoldCov.toCovData.toModel A
    ∀ T ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ u : P3Vec (p + 2), ‖u‖ ≤ T → ∀ i j,
      |(P3norm (P.Δ n) (P.Info n u P.η0) - Γ) i j| ≤ ε ∧ |(P3norm (P.Δ n) (M.JwS cD n u) - Γ) i j| ≤ ε := by
  intro cD M P T ε hε
  obtain ⟨hΓn, -, -, hinfo⟩ := centOneStep_ingredients hE hF hU hUc hx₀ hLS hd N η0 noise h m hh hh1 hm htend
    hDm hDd hDd0 hDf hgrid hG hG2 hΓ A
  obtain ⟨CG, hCG⟩ := hG
  have hcD : 0 < cD := div_pos hDd0 (pow_pos (by positivity) _)
  have hΔpos := centDelta_pos hF hd hh hh1 hDd0 ⟨CG, hCG⟩
  have hES := centEnv_gridEnvSys_of_assF hF hd hh hh1 htend hΔpos hcD (fun n a => rfl) hCG
  have hgrid' : ∀ n j, h n • zE (m n j) ∈ Dd := fun n j => (hgrid n _).2 ⟨j, rfl⟩
  obtain ⟨Cb, hCb, hLoc⟩ := centModel_localM_paper hE hF hU hUc hx₀ hLS N η0 noise h m hh hh1 hm hd htend hDd hDd0
    hgrid' ⟨CG, hCG⟩
  have hW := P3FoldModelN.whittleS_cont (M := M) (Cs := max Cb 1) (cD := cD) (le_max_right _ _ |>.trans' zero_le_one)
    hcD.le (hLoc (fun _ _ => 0)) (fun n a => (continuous_centEnv (hh n) a).measurable)
    (fun n a ω => centEnv_nonneg _ a ω)
    (fun n a => (centEnv_bdd (fun j => (hF.order j).1) (hh n) (hh1 n)).imp fun B hB ω => hB a ω) hES
    (fun n => centModel_dθ_meas hE hF hU hUc hx₀ hLS N η0 _ noise h m _ hh hh1 hm n)
  have hT1 := hW T (ε / 2) (by positivity)
  have hT2 := hinfo T (ε / 2) (by positivity)
  have hcv : ∀ (f : ℕ → Matrix (Fin (p + 2)) (Fin (p + 2)) ℝ), Tendsto f atTop (𝓝 Γ) →
      ∀ᶠ n in atTop, ∀ i j, |(f n - Γ) i j| ≤ ε / 2 := fun f hf =>
    eventually_all.2 fun i => eventually_all.2 fun j => by
      have hT0 : Tendsto (fun n => f n - Γ) atTop (𝓝 0) := by simpa using hf.sub_const Γ
      have hij : Tendsto (fun n => (f n - Γ) i j) atTop (𝓝 0) := by
        simpa using tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hT0 i) j
      exact (hij.eventually (Metric.closedBall_mem_nhds (0 : ℝ) (show (0 : ℝ) < ε / 2 by positivity))).mono
        fun n hn => by simpa [Real.dist_eq] using hn
  filter_upwards [hT1, hT2, hcv _ hΓn, hcv _ hG2] with n h1 h2 h3 h4 u hu i j
  have a1 := abs_le.1 (h1 u hu i j)
  have a2 := abs_le.1 (h2 u hu i j)
  have a3 := abs_le.1 (h3 i j)
  have a4 := abs_le.1 (h4 i j)
  have e0 : P3norm (P.Δ n) (M.JwS cD n 0) = P3norm (fun a => centDelta Dd L x₀ h n a)
      (p3JmatS h (fun n a => centSym L x₀ (h n) a) cD n) := by
    rw [centModel_JwS_zero]; rfl
  have e1 : P3norm (M.Δ n) (M.JwS cD n u - M.JwS cD n 0) i j =
      P3norm (P.Δ n) (M.JwS cD n u) i j - P3norm (P.Δ n) (M.JwS cD n 0) i j := by
    rw [P3norm_sub, Matrix.sub_apply]; rfl
  rw [e1, e0] at a1
  simp only [Matrix.sub_apply] at a1 a2 a3 a4 ⊢
  exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩

/-- **`thm:onestep` (unknown smoothness, no nuisance), from the paper's hypotheses.** Assumptions E (`hE`), F (`hF`,
on a convex open `U ∋ ϑ₀`), G (`hG`; `hG2`, `hΓ`), the log-scale structure `log f = τ + log g_{θ,β}` (`hLS`); setting:
`d ≥ 1`, the grid `G_h = hℤ^d ∩ D` (`D` measurable, bounded, `|D̄| > 0`, `|∂D| = 0`), `0 < h ≤ 1`, `h → 0`; no nuisance.
In the centred coordinates with the norming `Δ_h = diag(J_h)^{-1/2}`: for a pilot `ũ = Δ_h⁻¹(ϑ̃^c - ϑ₀^c) = O_P(1)` under
`P₀` and `Î ∈ {I_h(ũ), J_h(ũ)}` (exact or Whittle information at the pilot), the one-step estimator
`T = ũ + (ΔÎΔ)⁻¹Δ∇ℓ_h(ũ)`, with `T = ũ` if `A_h(ϑ̃^c) ∉ U` or `Î` is singular, satisfies `T = Γₙ⁻¹Z_h + o_P(1)`
(hence `= Γ⁻¹Z_h + o_P(1)`, `Γₙ → Γ`) and, when measurable, `T ⇒ N(0,Γ⁻¹)`. -/
theorem P3_thm_onestepS_paper {L : Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    (hE : AssE L x₀ U) (hF : AssF L x₀ U γ) (hU : IsOpen U) (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U)
    (hLS : ∀ x ω, L x ω = x.1 + L (0, x.2) ω) (hd : 1 ≤ d)
    (N : ℕ → ℕ) (η0 : P3Vec 0) (noise : Option (Fin (p + 2))) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    (hG : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (h n) 0, centEnv γ (h n) a ω ^ 2 ≤
      C * ((volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
        ∫ ω in gridCube (d := d) (h n) 0, centSym L x₀ (h n) a ω * centSym L x₀ (h n) a ω))
    {Γ : Matrix (Fin (p + 2)) (Fin (p + 2)) ℝ}
    (hG2 : Tendsto (fun n => P3norm (fun a => centDelta Dd L x₀ h n a)
      (p3JmatS h (fun n a => centSym L x₀ (h n) a) ((volume (closure Dd)).toReal / (2 * π) ^ d) n)) atTop (𝓝 Γ))
    (hΓ : Γ.PosDef)
    (A : P3Atoms (p + 2) 0 (centModel hE hF hU hUc hx₀ hLS N η0 (centDelta Dd L x₀ h) noise h m
      (centDelta_pos hF hd hh hh1 hDd0 hG) hh hh1 hm).toFoldCov.toCovData.N) :
    let cD := (volume (closure Dd)).toReal / (2 * π) ^ d
    let M := centModel hE hF hU hUc hx₀ hLS N η0 (centDelta Dd L x₀ h) noise h m
      (centDelta_pos hF hd hh hh1 hDd0 hG) hh hh1 hm
    let P := M.toFoldCov.toCovData.toModel A
    ∀ (ut : ℕ → P.Ω → P3Vec (p + 2)) (Ihat : ℕ → P.Ω → Matrix (Fin (p + 2)) (Fin (p + 2)) ℝ)
      (T : ℕ → P.Ω → P3Vec (p + 2)),
      P3OP (P.QM P.η0) ut →
      (Ihat = (fun n ω => P.Info n (ut n ω) P.η0) ∨ Ihat = (fun n ω => M.JwS cD n (ut n ω))) →
      P.IsOneStep P.η0 (centCalU hE hF hU hUc hx₀ hLS N η0 (centDelta Dd L x₀ h) noise h m
        (centDelta_pos hF hd hh hh1 hDd0 hG) hh hh1 hm) ut Ihat T →
      P.Expand T P.η0 ∧ ((∀ n, AEMeasurable (T n) (P.QM P.η0)) →
        TendstoInDistribution T atTop id (fun _ => P.QM P.η0) (ProbabilityTheory.multivariateGaussian 0 Γ⁻¹)) := by
  intro cD M P ut Ihat T hpilot hIh hT
  have hU2 := centOneStep_unif hE hF hU hUc hx₀ hLS hd N η0 noise h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid hG
    hG2 hΓ A
  obtain ⟨CG, hCG⟩ := hG
  have hcD : 0 < cD := div_pos hDd0 (pow_pos (by positivity) _)
  have hΔpos := centDelta_pos hF hd hh hh1 hDd0 ⟨CG, hCG⟩
  have hES := centEnv_gridEnvSys_of_assF hF hd hh hh1 htend hΔpos hcD (fun n a => rfl) hCG
  have hΔ0 := centDelta_tendsto_zero (fun n a => (hΔpos n a).le) hES
  have hΔlog := centDelta_log_tendsto_zero hh hh1 (fun n a => (hΔpos n a).le) hES
  have hadm : P.AdmissibleI P.η0 ut Ihat := by
    intro i j
    rcases hIh with rfl | rfl
    · simp only [sub_self, P3norm, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_apply]
      intro ε hε; simp [hε.ne']
    · refine P3_oP_of_OP_unif (P.QM P.η0) (fun n u => P3norm (P.Δ n) (M.JwS cD n u - P.Info n u P.η0) i j)
        ut (fun T' ε hε => ?_) hpilot
      filter_upwards [hU2 T' (ε / 2) (by positivity)] with n hn u hu
      obtain ⟨h1, h2⟩ := hn u hu i j
      rw [P3norm_sub]
      simp only [Matrix.sub_apply] at h1 h2 ⊢
      rw [abs_le] at h1 h2 ⊢
      constructor <;> linarith
  exact P3_thm_onestepS_adm hE hF hU hUc hx₀ hLS hd N η0 noise h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid
    ⟨CG, hCG⟩ hG2 hΓ A _ (fun T' => (centCalU_ball hE hF hU hUc hx₀ hLS N η0 _ noise h m _ hh hh1 hm hΔ0 hΔlog T'))
    ut Ihat T hpilot hadm hT

/-- **`prop:uniform` (unknown smoothness, no nuisance), from the paper's hypotheses** (those of
`P3_thm_onestepS_paper`): with `θ_u = ϑ₀^c + Δ_hu`, for every `T`, under `P₀`,
`sup_{|u|≤T}|Δ∇ℓ_h(θ_u) - Z_h + Γu| → 0` in probability, and `sup_{|u|≤T}` of the entries of `ΔI_h(θ_u)Δ - Γ` and of
`ΔJ_h(θ_u)Δ - Γ` tends to `0`. -/
theorem P3_prop_uniformS_paper {L : Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    (hE : AssE L x₀ U) (hF : AssF L x₀ U γ) (hU : IsOpen U) (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U)
    (hLS : ∀ x ω, L x ω = x.1 + L (0, x.2) ω) (hd : 1 ≤ d)
    (N : ℕ → ℕ) (η0 : P3Vec 0) (noise : Option (Fin (p + 2))) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    (hG : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (h n) 0, centEnv γ (h n) a ω ^ 2 ≤
      C * ((volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
        ∫ ω in gridCube (d := d) (h n) 0, centSym L x₀ (h n) a ω * centSym L x₀ (h n) a ω))
    {Γ : Matrix (Fin (p + 2)) (Fin (p + 2)) ℝ}
    (hG2 : Tendsto (fun n => P3norm (fun a => centDelta Dd L x₀ h n a)
      (p3JmatS h (fun n a => centSym L x₀ (h n) a) ((volume (closure Dd)).toReal / (2 * π) ^ d) n)) atTop (𝓝 Γ))
    (hΓ : Γ.PosDef)
    (A : P3Atoms (p + 2) 0 (centModel hE hF hU hUc hx₀ hLS N η0 (centDelta Dd L x₀ h) noise h m
      (centDelta_pos hF hd hh hh1 hDd0 hG) hh hh1 hm).toFoldCov.toCovData.N) :
    let cD := (volume (closure Dd)).toReal / (2 * π) ^ d
    let M := centModel hE hF hU hUc hx₀ hLS N η0 (centDelta Dd L x₀ h) noise h m
      (centDelta_pos hF hd hh hh1 hDd0 hG) hh hh1 hm
    let P := M.toFoldCov.toCovData.toModel A
    (∀ T ε : ℝ, 0 < ε → Tendsto (fun n => P.QM P.η0 {ω | ∃ u : P3Vec (p + 2), ‖u‖ ≤ T ∧
      ε ≤ ‖P.score n u P.η0 ω - P.Z n P.η0 ω + P3act Γ u‖}) atTop (𝓝 0)) ∧
    (∀ T ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ u : P3Vec (p + 2), ‖u‖ ≤ T → ∀ i j,
      |(P3norm (P.Δ n) (P.Info n u P.η0) - Γ) i j| ≤ ε ∧ |(P3norm (P.Δ n) (M.JwS cD n u) - Γ) i j| ≤ ε) := by
  intro cD M P
  obtain ⟨hΓn, -, hs, -⟩ := centOneStep_ingredients hE hF hU hUc hx₀ hLS hd N η0 noise h m hh hh1 hm htend
    hDm hDd hDd0 hDf hgrid hG hG2 hΓ A
  exact ⟨fun T ε hε => P3Model.scoreUnif_Gamma (M := P) hs hΓn T ε hε,
    centOneStep_unif hE hF hU hUc hx₀ hLS hd N η0 noise h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid hG hG2 hΓ A⟩

end MLEJets.Bridge
