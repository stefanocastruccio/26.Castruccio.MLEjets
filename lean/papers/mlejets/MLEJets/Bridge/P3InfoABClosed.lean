import MLEJets.Bridge.P3InfoAB

/-!
# `thm:info` / `thm:infoS` on the folded grid model, no identification hypotheses

`P3_thm_info_AB` takes the grid data `G : P3GridData` as an independent object, tied to the model by
identification hypotheses. Here the grid data is built from the model (`P3FoldModelAB.gridData`), so `G.h = h`,
`G.f = f_{ϑ₀,η₀}`, `G.g = ∂f_{ϑ₀,η₀}`, `G.γ`, `G.s`, `G.gω` hold by construction; `c_D = |D|/(2π)^d`; the
norming is `Δ_h = diag(J_h)^{-1/2}` (`P3FoldModelAB.withJNorm`, which replaces the model's `Δ` by this
definition; positivity of `J_{h,aa}` follows from the first part of Assumption C). The first part of Assumption C
is stated on the model, `∫_{C_h} m_{γ_a}² ≤ C J_{h,aa}`.
-/

namespace MLEJets.Bridge

open Real MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton
open GaussianLean.TaperGrid GaussianLean.Poisson GaussianLean.Christoffel

set_option linter.unusedSectionVars false

variable {q r d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

namespace P3FoldModelAB

variable (M : P3FoldModelAB q r d)

/-- The score symbol at `θ₀`, `s_a = (∂_af_{θ₀})_h / f_{θ₀,h}`. -/
noncomputable def sym0 (n : ℕ) (a : Fin q) : (Fin d → ℝ) → ℝ :=
  p3Sym M.h (M.fθ (M.ϑ0, M.η0)) (fun a => M.dθ (M.ϑ0, M.η0) a) n a

/-- The Whittle information `J_h = c_D/2 ∫_{C_h} s sᵀ` at `θ₀`. -/
noncomputable def Jmat (cD : ℝ) (n : ℕ) : Matrix (Fin q) (Fin q) ℝ :=
  Matrix.of fun a b => cD / 2 * ∫ ω in gridCube (d := d) (M.h n) 0, M.sym0 n a ω * M.sym0 n b ω

/-- `Δ_{h,aa} = J_{h,aa}^{-1/2}` (set to `1` where `J_{h,aa} ≤ 0`, which Assumption C excludes). -/
noncomputable def normD (cD : ℝ) (n : ℕ) (a : Fin q) : ℝ :=
  if 0 < M.Jmat cD n a a then (M.Jmat cD n a a) ^ (-(1 : ℝ) / 2) else 1

lemma normD_pos (cD : ℝ) (n : ℕ) (a : Fin q) : 0 < M.normD cD n a := by
  unfold normD; split_ifs with h
  · exact rpow_pos_of_pos h _
  · exact one_pos

/-- The model with the norming `Δ_h = diag(J_h)^{-1/2}` of the paper. -/
noncomputable def withJNorm (cD : ℝ) : P3FoldModelAB q r d :=
  { M with Δ := M.normD cD, Δ_pos := M.normD_pos cD }

lemma ptS_zero (n : ℕ) (η : P3Vec r) : M.ptS n 0 η = M.ptS 0 0 η := by
  unfold ptS; rw [M.pt_zero, M.pt_zero]

lemma ptS_zero_eta0 (n : ℕ) : M.ptS n 0 M.η0 = (M.ϑ0, M.η0) := by
  have hηs : M.ηs M.η0 = M.η0 := by unfold P3FoldModelAB.ηs; rw [ite_eq_left M.mem0]
  unfold ptS; rw [M.pt_zero, hηs, ite_eq_left M.mem0]

/-- **The grid data of the model**: `G_h = hℤ^d ∩ D`, densities `f_{ϑ₀+Δₙu,η}`, `c_D` given. The atoms not used
by `thm:info` (`AssABunif`, `AssH`, `AssH2`, `bandK`, `AssKiii`) are set to `True`. -/
noncomputable def gridData (Aₜ : P3Atoms q r M.toFoldCov.toCovData.N) (hd : 1 ≤ d) (cD : ℝ) (hcD : 0 < cD)
    (g' : Fin q → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ) :
    P3GridData (M.toFoldCov.toCovData.toModel Aₜ) d where
  h := M.h
  dens n u η := M.fθ (M.ptS n u η)
  ddens n u η := M.dθ (M.ptS n u η)
  gω _ := g'
  γ := M.γ
  s := M.s
  A := ∑ a, M.γ a
  cD := cD
  hd := hd
  hγ := M.hAB.γ_nonneg
  hγA a := Finset.single_le_sum (fun b _ => M.hAB.γ_nonneg b) (Finset.mem_univ a)
  hh := M.hh
  hh1 := M.hh1
  cD_pos := hcD
  dens_zero n η := by simp only [M.ptS_zero n η]
  ddens_zero n η a := by simp only [M.ptS_zero n η]
  AssABunif := True
  AssH _ := True
  AssH2 := True
  bandK := True
  AssKiii := True

end P3FoldModelAB

open P3FoldModelAB in
/-- **`thm:info` (and `thm:infoS`, with `M.fθ` the noisy density) on the folded grid model.** Assumptions A–B
(the model `M`, with (B2) at `θ₀` and evenness), the design `G_h = hℤ^d ∩ D`, `h → 0`, `γ_a ≤ d/2`, and the first
part of Assumption C give `Δ_h(I_h - J_h)Δ_h → 0`, with `Δ_h = diag(J_h)^{-1/2}` and `c_D = |D|/(2π)^d`. -/
theorem P3_thm_info_AB_closed (M : P3FoldModelAB q r d) (hd : 1 ≤ d)
    -- the domain and the design `G_h = hℤ^d ∩ D`
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0)
    (hgrid : ∀ n (k : Fin d → ℤ), M.h n • zE k ∈ Dd ↔ ∃ j, M.m n j = k)
    (Aₜ : P3Atoms q r M.N)
    -- Assumption B, `ω`-gradient at the base point
    {f' : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ} {Aω : ℝ} (hAω : 0 ≤ Aω)
    (hfω : ∀ η, HasFDerivAt (M.fθ (M.ϑ0, M.η0)) (f' η) η)
    (hfω' : ∀ η, ‖f' η‖ ≤ Aω * (1 + ‖(WithLp.toLp 2 η : E)‖)⁻¹ * M.fθ (M.ϑ0, M.η0) η)
    -- evenness of the spectral density and its derivatives at the base point
    (hfe : ∀ η, M.fθ (M.ϑ0, M.η0) (-η) = M.fθ (M.ϑ0, M.η0) η)
    (hde : ∀ a η, M.dθ (M.ϑ0, M.η0) a (-η) = M.dθ (M.ϑ0, M.η0) a η)
    -- Assumption B (B2), `ω`-gradient of `∂_af` at the base point
    {g' : Fin q → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ}
    (hgω : ∀ a η, η ≠ 0 → HasFDerivAt (M.dθ (M.ϑ0, M.η0) a) (g' a η) η)
    (hgω' : ∀ a η, η ≠ 0 → ‖g' a η‖ ≤ Aω * (1 + ‖(WithLp.toLp 2 η : E)‖) ^ (-M.γ a) *
      (1 + ‖(WithLp.toLp 2 η : E)‖)⁻¹ * M.fθ (M.ϑ0, M.η0) η)
    -- the grid regime `h → 0` and `γ_a ≤ d/2` (Assumption B)
    (hh0 : Tendsto M.h atTop (𝓝 0)) (hγd : ∀ a, 2 * M.γ a ≤ d)
    -- first part of Assumption C: `∫_{C_h} m_{γ_a}² ≤ C J_{h,aa}`
    (hC1 : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (M.h n) 0, mEnv (M.h n) (M.γ a) ω ^ 2 ≤
      C * M.Jmat ((volume (closure Dd)).toReal / (2 * π) ^ d) n a a) :
    let cD := (volume (closure Dd)).toReal / (2 * π) ^ d
    let M' := M.withJNorm cD
    Tendsto (fun n => P3norm ((M'.toFoldCov.toCovData.toModel Aₜ).Δ n)
      ((M'.toFoldCov.toCovData.toModel Aₜ).Info n 0 (M'.toFoldCov.toCovData.toModel Aₜ).η0 -
        M.Jmat cD n)) atTop (𝓝 0) := by
  intro cD M'
  have hcD : 0 < cD := div_pos hDd0 (pow_pos (by positivity) _)
  set G := M'.gridData Aₜ hd cD hcD g' with hGdef
  have hGf : G.f = M'.fθ (M'.ϑ0, M'.η0) := by
    show M'.fθ (M'.ptS 0 0 M'.η0) = _; rw [M'.ptS_zero_eta0]
  have hGg : G.g = fun a => M'.dθ (M'.ϑ0, M'.η0) a := by
    show M'.dθ (M'.ptS 0 0 M'.η0) = _; rw [M'.ptS_zero_eta0]
  -- `J_{h,aa} > 0` from the first part of Assumption C
  obtain ⟨C, hC⟩ := hC1
  have hJpos : ∀ n a, 0 < M.Jmat cD n a a := by
    intro n a
    have hI : 0 < ∫ ω in gridCube (d := d) (M.h n) 0, mEnv (M.h n) (M.γ a) ω ^ 2 := by
      rw [setIntegral_pos_iff_support_of_nonneg_ae (Filter.Eventually.of_forall fun ω => sq_nonneg _)
        (integrableOn_gridCube ((continuous_mEnv _ _).pow 2) _ _)]
      have hsupp : Function.support (fun ω => mEnv (d := d) (M.h n) (M.γ a) ω ^ 2) = Set.univ :=
        Set.eq_univ_of_forall fun ω => (pow_pos (mEnv_pos _ _ ω) 2).ne'
      rw [hsupp, Set.univ_inter, pos_iff_ne_zero]
      intro h0
      have hr : (0 : ℝ) ≤ (1 - 0) * π / M.h n := div_nonneg (by simp [pi_pos.le]) (M.hh n).le
      have hv := volume_gridCube (d := d) hr
      rw [h0, ENNReal.toReal_zero] at hv
      have : 0 < (2 * ((1 - 0) * π / M.h n)) ^ d :=
        pow_pos (mul_pos two_pos (div_pos (by simp [pi_pos]) (M.hh n))) _
      linarith
    have hJ0 : 0 ≤ M.Jmat cD n a a := by
      show 0 ≤ cD / 2 * _
      exact mul_nonneg (by positivity) (setIntegral_nonneg (gridCube_measurable _ _)
        fun ω _ => mul_self_nonneg _)
    rcases hJ0.lt_or_eq with h | h
    · exact h
    · have := hC n a; rw [← h, mul_zero] at this; linarith
  have hJ' : M'.Jmat cD = M.Jmat cD := rfl
  have hΔ : ∀ n a, M'.toFoldCov.toCovData.Δ n a = (G.cD / 2 * ∫ ω in gridCube (d := d) (G.h n) 0,
      p3Sym G.h G.f G.g n a ω * p3Sym G.h G.f G.g n a ω) ^ (-(1 : ℝ) / 2) := by
    intro n a
    rw [hGf, hGg]
    show M.normD cD n a = (M.Jmat cD n a a) ^ (-(1 : ℝ) / 2)
    unfold normD; rw [ite_eq_left (hJpos n a)]
  have hC1' : G.toGrid.AssC1 := by
    refine ⟨C, fun n a => ?_⟩
    have h1 := hC n a
    rw [show (G.cD / 2 * ∫ ω in gridCube (d := d) (G.h n) 0, G.sym n 0 _ a ω * G.sym n 0 _ a ω)
      = M.Jmat cD n a a from ?_]
    · exact h1
    · rw [G.sym_zero, hGf, hGg]; rfl
  have hJw : ∀ n, G.toGrid.Jw n 0 (M'.toFoldCov.toCovData.toModel Aₜ).η0 = M.Jmat cD n := by
    intro n; ext a b; rw [G.Jw_zero, hGf, hGg]; rfl
  have key := P3_thm_info_AB M' Aₜ G hΔ rfl hGf hGg hAω hfω hfω' hfe hde hgω hgω' rfl hDm hDd hDd0 hDf hgrid
    rfl (by simp only [G, P3FoldModelAB.gridData]; exact Finset.sum_nonneg fun b _ => M.hAB.γ_nonneg b)
    hh0 hγd rfl rfl hC1'
  simpa only [hJw] using key

end MLEJets.Bridge
