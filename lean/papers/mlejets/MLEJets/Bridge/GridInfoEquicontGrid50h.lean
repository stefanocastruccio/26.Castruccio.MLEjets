import MLEJets.Bridge.GridInfoEquicontRep50h
import MLEJets.Bridge.GridCoverageEstGrid50f

/-!
# `thm:grid`, known smoothness: equicontinuity of the information in `η` derived; coverage at `(ϑ̂ₙ, η̂ₙ)` at
# paper level

* `P3FoldModelAB.eventually_loc_mem`: `θ_u = ϑ₀ + Δₙu ∈ U` eventually, uniformly on `{‖u‖_∞ ≤ T}`.
* **`P3FoldModelAB.infoEquicontOn_l2`**: for a fold model with (H)(i) for `g` (`P3AssNJHg`, `H` convex), (B), the
  local hypotheses of the `L²` route (`LocalM`) and `Δₙ → 0`: the Gaussian model built on the covariance data of
  the fold model (any atoms) has normalised information equicontinuous in `η ∈ H`, uniformly in large `n` and
  `‖u‖ ≤ T` (`InfoEquicontOn H`), via `infoEquicontOn_of_repN` with `l2RepN` (`(E)` from `l2RepN_HE_JH`, (N) from
  `l2RepN_HN1on_JHg`, `l2RepN_HNmixOn_JHg`, (F1) from `l2RepN_range_all`, (F4) from `LocalM`).
* **`P3FoldModelABH.infoEquicontOn_paper`**: the input `hIeq` of `grid_paper_F_known_ML_coverage_est` /
  `grid_paper_F_known_REML_prof_coverage_est` from their other hypotheses (paper's assumptions).
* **`P3FoldModelABH.grid_paper_F_known_ML_coverage_est_paper`**,
  **`P3FoldModelABH.grid_paper_F_known_REML_prof_coverage_est_paper`**: the two coverage theorems of 50f **without**
  the equicontinuity hypothesis (hypotheses: those of `grid_paper_F_known_ML_conv`, resp.
  `P3_thm_grid_reml_paper_H_conv`).

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

open Real Set MeasureTheory Filter Topology Matrix ProbabilityTheory GaussianLean GaussianLean.Skeleton
open GaussianLean.L2Compression GaussianLean.TaperGrid GaussianLean.Poisson AsymptoticStats

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {q r d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

namespace P3FoldModelAB

variable {M : P3FoldModelAB q r d}

/-- `θ_u ∈ U` eventually, uniformly on `{‖u‖_∞ ≤ T}`, for `U` open around `ϑ₀` and `Δₙ → 0`. -/
lemma eventually_loc_mem {U : Set (P3Vec q)} (hU : IsOpen U) (h0 : M.ϑ0 ∈ U)
    (hΔ : ∀ a (ε : ℝ), 0 < ε → ∀ᶠ n in atTop, M.Δ n a ≤ ε) (T : ℝ) :
    ∀ᶠ n in atTop, ∀ u ∈ Metric.closedBall (0 : Fin q → ℝ) T,
      WithLp.toLp 2 (p3Loc M.θc (M.Δ n) u) ∈ U := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU _ h0
  set δ := ε / ((q + 1) * (|T| + 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  have hev : ∀ᶠ n in atTop, ∀ a, M.Δ n a ≤ δ := eventually_all.2 fun a => hΔ a δ hδ0
  filter_upwards [hev] with n hn u hu
  rw [toLp_p3Loc]
  refine hball ?_
  rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, EuclideanSpace.norm_eq]
  have huT : ‖u‖ ≤ T := by simpa using hu
  have hb : ∀ b, |M.Δ n b * u b| ≤ ε / (q + 1) := fun b => by
    rw [abs_mul, abs_of_pos (M.Δ_pos n b)]
    have h1 : |u b| ≤ |T| + 1 := by
      have := norm_le_pi_norm u b; rw [Real.norm_eq_abs] at this; linarith [le_abs_self T]
    calc M.Δ n b * |u b| ≤ δ * (|T| + 1) :=
          mul_le_mul (hn b) h1 (abs_nonneg _) hδ0.le
      _ = ε / (q + 1) := by rw [hδ]; field_simp
  have hq1 : (0 : ℝ) < q + 1 := by positivity
  have hs : ∑ b, ‖(WithLp.toLp 2 (fun b => M.Δ n b * u b) : P3Vec q) b‖ ^ 2 ≤ q * (ε / (q + 1)) ^ 2 := by
    calc ∑ b, ‖(WithLp.toLp 2 (fun b => M.Δ n b * u b) : P3Vec q) b‖ ^ 2
        ≤ ∑ _b : Fin q, (ε / (q + 1)) ^ 2 := Finset.sum_le_sum fun b _ => by
          simp only [Real.norm_eq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hb b) 2
      _ = q * (ε / (q + 1)) ^ 2 := by simp
  have hlt : (q : ℝ) * (ε / (q + 1)) ^ 2 < ε ^ 2 := by
    rw [div_pow, ← mul_div_assoc, div_lt_iff₀ (by positivity)]
    have : (q : ℝ) < (q + 1) ^ 2 := by nlinarith
    nlinarith [sq_pos_of_pos hε]
  calc Real.sqrt _ ≤ Real.sqrt (q * (ε / (q + 1)) ^ 2) := Real.sqrt_le_sqrt hs
    _ < Real.sqrt (ε ^ 2) := Real.sqrt_lt_sqrt (by positivity) hlt
    _ = ε := Real.sqrt_sq hε.le

variable {U : Set (P3Vec q)} {H H' : Set (P3Vec r)} {γ' CN : ℝ}
  {g : P3Vec q × P3Vec r → (Fin d → ℝ) → ℝ} {gd : P3Vec q × P3Vec r → Fin q → (Fin d → ℝ) → ℝ}
  {dηfJ : P3Vec q × P3Vec r → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
  {dηdJ : P3Vec q × P3Vec r → Fin q → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}

/-- **Equicontinuity in `η ∈ H` of the normalised information of the fold model** (`L²` route; any atoms). -/
theorem infoEquicontOn_l2 (hJ : P3AssNJHg M U H H' γ' CN g gd dηfJ dηdJ) (hHv : Convex ℝ H) (hB : M.AssBC2)
    {Cs : ℝ} (hCs : max M.CbAB 1 ≤ Cs) (hCsN : M.KN CN ≤ Cs) (hL : (M.l2RepN Cs).LocalM)
    (hΔ : ∀ a (ε : ℝ), 0 < ε → ∀ᶠ n in atTop, M.Δ n a ≤ ε) (A : P3Atoms q r M.N) :
    (M.toFoldCov.toCovData.toModel A).InfoEquicontOn H := by
  have hcm := M.toFoldCov.toCovData.isCovModel_toModel A
  have h𝒰 : ∀ T : ℝ, ∀ᶠ n in atTop, ∀ u ∈ Metric.closedBall (0 : Fin q → ℝ) T, ∀ η ∈ H,
      M.NRegionH U H n u η := fun T =>
    (eventually_loc_mem hJ.U_open hJ.ϑ0_mem hΔ T).mono fun n hn u hu η hη =>
      nRegionH_of_mem_G hJ (hn u hu) hη
  have hγ0 : 0 ≤ γ' := γ'_nonnegG hJ
  obtain ⟨c, C, hc, -, hcr⟩ := l2RepN_range_all (M := M) Cs
  exact infoEquicontOn_of_repN hcm.infoMatches (R := M.l2RepN Cs) (V := M.sqrtW) (l2RepN_whitens Cs) hHv
    (fun n v η => l2RepN_r_meas Cs n v η) (l2RepN_abs_r_le Cs) ⟨c, hc, fun n u η x => (hcr n u η x).1⟩
    (l2RepN_reg Cs) hL.2.1 (fun T => l2RepN_HE_JH hB hCs (h𝒰 T)) (w := wN γ')
    (fun t => by unfold wN; positivity)
    (fun t => by
      unfold wN
      exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [abs_nonneg t]) (by linarith))
    (fun T => l2RepN_HN1on_JHg hJ Cs (h𝒰 T)) (fun T => l2RepN_HNmixOn_JHg hJ hCsN (h𝒰 T))

end P3FoldModelAB

namespace P3FoldModelABH

variable {M : P3FoldModelABH q r d} {H' : Set (P3Vec r)} {γ' CN : ℝ}
  {dηfJ : P3Vec q × P3Vec r → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
  {dηdJ : P3Vec q × P3Vec r → Fin q → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}

open P3FoldModelAB in
/-- **The equicontinuity input `hIeq` of the 50f coverage theorems, derived** from the paper's assumptions (B),
(B2) at `(ϑ₀,η₀)`, (H)(i) (`P3AssHi`), the grid design and Assumption C, `H` convex; for any atoms. -/
theorem infoEquicontOn_paper (hB : M.AssBC2H) (hd : 1 ≤ d)
    {Dd : Set E} (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hgrid : ∀ n (k : Fin d → ℤ), M.h n • zE k ∈ Dd ↔ ∃ j, M.m n j = k)
    {f' : P3Vec q × P3Vec r → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ}
    {d' : P3Vec q × P3Vec r → Fin q → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ} {Aω : ℝ} (hB2 : M.P3AssB2OnH f' d' Aω)
    (hh0 : Tendsto M.h atTop (𝓝 0)) (hγd : ∀ a, 2 * M.γ a ≤ d)
    (hC1 : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (M.h n) 0, mEnv (M.h n) (M.γ a) ω ^ 2 ≤
      C * M.toAB.Jmat ((volume (closure Dd)).toReal / (2 * π) ^ d) n a a)
    (hJ : M.P3AssHi H' γ' CN dηfJ dηdJ) (hHv : Convex ℝ M.H)
    (A : P3Atoms q r M.N) :
    ((M.toAB.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)).toFoldCov.toCovData.toModel A).InfoEquicontOn
      M.H := by
  set cD := (volume (closure Dd)).toReal / (2 * π) ^ d
  set M' := M.toAB.withJNorm cD
  have hcD : 0 < cD := div_pos hDd0 (pow_pos (by positivity) _)
  have hgrid' : ∀ n j, M.h n • zE (M.m n j) ∈ Dd := fun n j => (hgrid n _).2 ⟨j, rfl⟩
  have hES := gridEnvSys_paper (M := M') hd hh0 hγd (withJNorm_Δ hcD hC1) hC1
  have hΔs := P3FoldModelAB.Δ_small (M := M') hES
  have hm0 : (M.ϑ0, M.η0) ∈ M.U ×ˢ M.H := ⟨M.ϑ0_mem, M.η0_mem⟩
  have e0 : M.toAB.fθ (M.ϑ0, M.η0) = M.fθ (M.ϑ0, M.η0) := M.toAB_fθ (p := (M.ϑ0, M.η0)) M.η0_mem
  have hfω : ∀ η, HasFDerivAt (M'.fθ (M'.ϑ0, M'.η0)) (f' (M.ϑ0, M.η0) η) η := by
    intro η; show HasFDerivAt (M.toAB.fθ (M.ϑ0, M.η0)) _ η; rw [e0]; exact hB2.hf _ hm0 η
  have hfω' : ∀ η, ‖f' (M.ϑ0, M.η0) η‖ ≤ Aω * (1 + ‖(WithLp.toLp 2 η : E)‖)⁻¹ * M'.fθ (M'.ϑ0, M'.η0) η := by
    intro η; show _ ≤ Aω * (1 + ‖(WithLp.toLp 2 η : E)‖)⁻¹ * M.toAB.fθ (M.ϑ0, M.η0) η
    rw [e0]; exact hB2.hf' _ hm0 η
  have hB' : M'.AssBC2 := toAB_assBC2 hB
  have hJ' : P3AssNJHg M' M.U M.H H' γ' CN M.fθ M.dθ dηfJ dηdJ := { hJ.toG with }
  set Cs := max (max M'.CbAB 1) (M'.KN CN)
  have hCs : max M'.CbAB 1 ≤ Cs := le_max_left _ _
  have hCsN : M'.KN CN ≤ Cs := le_max_right _ _
  have hLM : (M'.l2RepN Cs).LocalM :=
    l2RepN_localM (M'.l2RepEnvC_localM hB' hDd hDd0 hgrid' hB2.Aω_nonneg hfω hfω' hCs hES) hΔs
  exact P3FoldModelAB.infoEquicontOn_l2 hJ' hHv hB' hCs hCsN hLM hΔs A

end P3FoldModelABH


namespace P3FoldModelABH

variable {M : P3FoldModelABH q r d} {H' : Set (P3Vec r)} {γ' CN : ℝ}
  {dηfJ : P3Vec q × P3Vec r → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
  {dηdJ : P3Vec q × P3Vec r → Fin q → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}

/-- **`thm:grid`, known smoothness: coverage from the information at the joint ML estimate `(ϑ̂ₙ, η̂ₙ)`, at paper
level**: the conclusions of `grid_paper_F_known_ML_coverage_est` under the hypotheses of
`grid_paper_F_known_ML_conv` only (any compact convex `H`); the equicontinuity input is derived
(`infoEquicontOn_paper`). -/
theorem grid_paper_F_known_ML_coverage_est_paper (hq : 0 < q) (hN : ∀ n, 0 < M.N n) (A : P3Atoms q r M.N)
    (hB : M.AssBC2H) (hd : 1 ≤ d)
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0)
    (hgrid : ∀ n (k : Fin d → ℤ), M.h n • zE k ∈ Dd ↔ ∃ j, M.m n j = k)
    {f' : P3Vec q × P3Vec r → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ}
    {d' : P3Vec q × P3Vec r → Fin q → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ} {Aω : ℝ} (hB2 : M.P3AssB2OnH f' d' Aω)
    (heven : M.EvenH)
    {lo hi : Fin q → ℝ} (hlo : ∀ b, lo b < M.ϑ0.ofLp b) (hhi : ∀ b, M.ϑ0.ofLp b < hi b)
    (hΘ : ∀ ϑ, P3FoldModelAB.InBox lo hi ϑ → ϑ ∈ M.U)
    (hh0 : Tendsto M.h atTop (𝓝 0)) (hγd : ∀ a, 2 * M.γ a ≤ d)
    (hC1 : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (M.h n) 0, mEnv (M.h n) (M.γ a) ω ^ 2 ≤
      C * M.toAB.Jmat ((volume (closure Dd)).toReal / (2 * π) ^ d) n a a)
    (hnoise : M.noise = none) (nobs : ℕ → ℝ) {Γ : Matrix (Fin q) (Fin q) ℝ}
    (hC2 : Tendsto (fun n => P3norm ((M.toAB.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)).Δ n)
      (M.toAB.Jmat ((volume (closure Dd)).toReal / (2 * π) ^ d) n)) atTop (𝓝 Γ)) (hΓ : Γ.PosDef)
    (hAssD : ∃ c C : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u : P3Vec q,
      P3FoldModelAB.InBox lo hi ((M.toAB.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)).pt n u M.η0).1 →
      c * ‖u‖ ^ 2 - C ≤ ∫ ω in (Ch (M.h n) : Set E),
        (foldE (M.h n) (M.fθ ((M.toAB.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)).pt n u M.η0)) ω /
          foldE (M.h n) (M.fθ (M.ϑ0, M.η0)) ω - 1) ^ 2)
    (hJ : M.P3AssHi H' γ' CN dηfJ dηdJ) (hHv : Convex ℝ M.H) :
    type_of% (grid_paper_F_known_ML_coverage_est (CN := CN) hq hN A hB hd hDm hDd hDd0 hDf hgrid hB2 heven hlo hhi
      hΘ hh0 hγd hC1 hnoise nobs hC2 hΓ hAssD hJ hHv
      (infoEquicontOn_paper hB hd hDd hDd0 hgrid hB2 hh0 hγd hC1 hJ hHv _)) :=
  grid_paper_F_known_ML_coverage_est hq hN A hB hd hDm hDd hDd0 hDf hgrid hB2 heven hlo hhi
      hΘ hh0 hγd hC1 hnoise nobs hC2 hΓ hAssD hJ hHv
      (infoEquicontOn_paper hB hd hDd hDd0 hgrid hB2 hh0 hγd hC1 hJ hHv _)

/-- **`thm:grid`, known smoothness: coverage from the information at the joint REML / profile-ML estimate, at
paper level**: the conclusions of `grid_paper_F_known_REML_prof_coverage_est` under the hypotheses of
`P3_thm_grid_reml_paper_H_conv` only; the equicontinuity input is derived (`infoEquicontOn_paper`). -/
theorem grid_paper_F_known_REML_prof_coverage_est_paper (hq : 0 < q) (hN : ∀ n, 0 < M.N n) (A : P3Atoms q r M.N)
    (hB : M.AssBC2H) (hd : 1 ≤ d)
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0)
    (hgrid : ∀ n (k : Fin d → ℤ), M.h n • zE k ∈ Dd ↔ ∃ j, M.m n j = k)
    {f' : P3Vec q × P3Vec r → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ}
    {d' : P3Vec q × P3Vec r → Fin q → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ} {Aω : ℝ} (hB2 : M.P3AssB2OnH f' d' Aω)
    (heven : M.EvenH)
    {lo hi : Fin q → ℝ} (hlo : ∀ b, lo b < M.ϑ0.ofLp b) (hhi : ∀ b, M.ϑ0.ofLp b < hi b)
    (hΘ : ∀ ϑ, P3FoldModelAB.InBox lo hi ϑ → ϑ ∈ M.U)
    (hh0 : Tendsto M.h atTop (𝓝 0)) (hγd : ∀ a, 2 * M.γ a ≤ d)
    (hC1 : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (M.h n) 0, mEnv (M.h n) (M.γ a) ω ^ 2 ≤
      C * M.toAB.Jmat ((volume (closure Dd)).toReal / (2 * π) ^ d) n a a)
    (hnoise : M.noise = none) (nobs : ℕ → ℝ) {Γ : Matrix (Fin q) (Fin q) ℝ}
    (hC2 : Tendsto (fun n => P3norm ((M.toAB.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)).Δ n)
      (M.toAB.Jmat ((volume (closure Dd)).toReal / (2 * π) ^ d) n)) atTop (𝓝 Γ)) (hΓ : Γ.PosDef)
    (hAssD : ∃ c C : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u : P3Vec q,
      P3FoldModelAB.InBox lo hi ((M.toAB.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)).pt n u M.η0).1 →
      c * ‖u‖ ^ 2 - C ≤ ∫ ω in (Ch (M.h n) : Set E),
        (foldE (M.h n) (M.fθ ((M.toAB.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)).pt n u M.η0)) ω /
          foldE (M.h n) (M.fθ (M.ϑ0, M.η0)) ω - 1) ^ 2)
    (hJ : M.P3AssHi H' γ' CN dηfJ dηdJ) (hHv : Convex ℝ M.H)
    {r₀ : ℕ} {k : ℕ → ℕ} (X : ∀ n, Matrix (Fin (M.N n)) (Fin r₀) ℝ) (hX : ∀ n, Function.Injective (X n).mulVec)
    (Ac : ∀ n, Matrix (Fin (M.N n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = M.N n) :
    type_of% (grid_paper_F_known_REML_prof_coverage_est (CN := CN) hq hN A hB hd hDm hDd hDd0 hDf hgrid hB2 heven
      hlo hhi hΘ hh0 hγd hC1 hnoise nobs hC2 hΓ hAssD hJ hHv
      (infoEquicontOn_paper hB hd hDd hDd0 hgrid hB2 hh0 hγd hC1 hJ hHv _) X hX Ac hspan hk) :=
  grid_paper_F_known_REML_prof_coverage_est hq hN A hB hd hDm hDd hDd0 hDf hgrid hB2 heven
      hlo hhi hΘ hh0 hγd hC1 hnoise nobs hC2 hΓ hAssD hJ hHv
      (infoEquicontOn_paper hB hd hDd hDd0 hgrid hB2 hh0 hγd hC1 hJ hHv _) X hX Ac hspan hk

end P3FoldModelABH

end MLEJets.Bridge
