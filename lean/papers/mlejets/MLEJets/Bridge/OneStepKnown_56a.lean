import MLEJets.Bridge.OneStepUnknown_56a
import MLEJets.Bridge.P3OneStepNuisStarPaper

/-!
# `thm:onestep`, known smoothness: the one-step estimator with regularity

`supp/part3.tex`, `thm:onestep`, smoothness known, in the language of `OneStepTrue_56a.lean`: the true covariances
`S n u e = Σ_h(ϑ₀+Δ_hu,e)`, the guard `ϑ̃ ∈ Θ'`, the exact or Whittle information at `(ϑ̃,η*)`.

* `NuisCondEigen` at every `η ∈ H` for the paper's model (`grid_nuisCondEigen_H_56a`);
* **`P3FoldModelABH.onestep_known_56a`**: expansion under every `P_{ϑ₀,η}`, and `T - u ⇒ N(0,Γ⁻¹)` under every local
  alternative (regular and efficient).

No `sorry`, no `axiom`.
-/

noncomputable section

set_option autoImplicit false

namespace MLEJets.Bridge

open Real Set MeasureTheory Filter Topology Matrix ProbabilityTheory GaussianLean GaussianLean.Skeleton
open GaussianLean.Poisson AsymptoticStats GaussianLean.TaperGrid GaussianLean.L2Compression

set_option linter.unusedSectionVars false

variable {q r d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

namespace P3FoldModelABH

/-- `NuisCondEigen` at every `η ∈ H` for the paper's grid model (`grid_nuisCondEigen_52e` through `toAB`). -/
theorem grid_nuisCondEigen_H_56a (M : P3FoldModelABH q r d) (hq : 0 < q) (hN : ∀ n, 0 < M.N n)
    (A : P3Atoms q r M.N) (hB : M.AssBC2H) (hd : 1 ≤ d)
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0)
    (hgrid : ∀ n (k : Fin d → ℤ), M.h n • zE k ∈ Dd ↔ ∃ j, M.m n j = k)
    {f' : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ} {Aω : ℝ} (hAω : 0 ≤ Aω)
    (hfω : ∀ η, HasFDerivAt (M.fθ (M.ϑ0, M.η0)) (f' η) η)
    (hfω' : ∀ η, ‖f' η‖ ≤ Aω * (1 + ‖(WithLp.toLp 2 η : E)‖)⁻¹ * M.fθ (M.ϑ0, M.η0) η)
    (hfe : ∀ η, M.fθ (M.ϑ0, M.η0) (-η) = M.fθ (M.ϑ0, M.η0) η)
    (hde : ∀ a η, M.dθ (M.ϑ0, M.η0) a (-η) = M.dθ (M.ϑ0, M.η0) a η)
    {g' : Fin q → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ}
    (hgω : ∀ a η, η ≠ 0 → HasFDerivAt (M.dθ (M.ϑ0, M.η0) a) (g' a η) η)
    (hgω' : ∀ a η, η ≠ 0 → ‖g' a η‖ ≤ Aω * (1 + ‖(WithLp.toLp 2 η : E)‖) ^ (-M.γ a) *
      (1 + ‖(WithLp.toLp 2 η : E)‖)⁻¹ * M.fθ (M.ϑ0, M.η0) η)
    (hh0 : Tendsto M.h atTop (𝓝 0)) (hγd : ∀ a, 2 * M.γ a ≤ d)
    (hC1 : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (M.h n) 0, mEnv (M.h n) (M.γ a) ω ^ 2 ≤
      C * M.toAB.Jmat ((volume (closure Dd)).toReal / (2 * π) ^ d) n a a)
    (hnoise : M.noise = none) (nobs : ℕ → ℝ) {Γ : Matrix (Fin q) (Fin q) ℝ}
    (hC2 : Tendsto (fun n => P3norm ((M.toAB.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)).Δ n)
      (M.toAB.Jmat ((volume (closure Dd)).toReal / (2 * π) ^ d) n)) atTop (𝓝 Γ)) (hΓ : Γ.PosDef)
    {H' : Set (P3Vec r)} {γ' CN : ℝ} {dηfJ : P3Vec q × P3Vec r → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {dηdJ : P3Vec q × P3Vec r → Fin q → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ} (hJ : M.P3AssHi H' γ' CN dηfJ dηdJ)
    {fH : P3Vec r → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ}
    (hfH : ∀ e ∈ M.H, ∀ ω, HasFDerivAt (M.fθ (M.ϑ0, e)) (fH e ω) ω)
    (hfH' : ∀ e ∈ M.H, ∀ ω, ‖fH e ω‖ ≤ Aω * (1 + ‖(WithLp.toLp 2 ω : E)‖)⁻¹ * M.fθ (M.ϑ0, e) ω)
    {η : P3Vec r} (hη : η ∈ M.H) :
    NuisCondEigen (M.toAB.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)).toFoldCov.toCovData.covData η := by
  have e0 : M.toAB.fθ (M.ϑ0, M.η0) = M.fθ (M.ϑ0, M.η0) := M.toAB_fθ (p := (M.ϑ0, M.η0)) M.η0_mem
  have d0 : M.toAB.dθ (M.ϑ0, M.η0) = M.dθ (M.ϑ0, M.η0) := M.toAB_dθ (p := (M.ϑ0, M.η0)) M.η0_mem
  have eH : ∀ e ∈ M.H, M.toAB.fθ (M.ϑ0, e) = M.fθ (M.ϑ0, e) := fun e he => M.toAB_fθ (p := (M.ϑ0, e)) he
  have hfω0 : ∀ η, HasFDerivAt (M.toAB.fθ (M.ϑ0, M.η0)) (f' η) η := by rw [e0]; exact hfω
  have hfω0' : ∀ η, ‖f' η‖ ≤ Aω * (1 + ‖(WithLp.toLp 2 η : E)‖)⁻¹ * M.toAB.fθ (M.ϑ0, M.η0) η := by
    rw [e0]; exact hfω'
  have hfe0 : ∀ η, M.toAB.fθ (M.ϑ0, M.η0) (-η) = M.toAB.fθ (M.ϑ0, M.η0) η := by rw [e0]; exact hfe
  have hde0 : ∀ a η, M.toAB.dθ (M.ϑ0, M.η0) a (-η) = M.toAB.dθ (M.ϑ0, M.η0) a η := by rw [d0]; exact hde
  have hgω0 : ∀ a η, η ≠ 0 → HasFDerivAt (M.toAB.dθ (M.ϑ0, M.η0) a) (g' a η) η := by rw [d0]; exact hgω
  have hgω0' : ∀ a η, η ≠ 0 → ‖g' a η‖ ≤ Aω * (1 + ‖(WithLp.toLp 2 η : E)‖) ^ (-M.toAB.γ a) *
      (1 + ‖(WithLp.toLp 2 η : E)‖)⁻¹ * M.toAB.fθ (M.ϑ0, M.η0) η := by rw [e0]; exact hgω'
  have hfH0 : ∀ e ∈ M.H, ∀ ω, HasFDerivAt (M.toAB.fθ (M.toAB.ϑ0, e)) (fH e ω) ω := fun e he => by
    show ∀ ω, HasFDerivAt (M.toAB.fθ (M.ϑ0, e)) (fH e ω) ω
    rw [eH e he]; exact hfH e he
  have hfH0' : ∀ e ∈ M.H, ∀ ω, ‖fH e ω‖ ≤ Aω * (1 + ‖(WithLp.toLp 2 ω : E)‖)⁻¹ * M.toAB.fθ (M.toAB.ϑ0, e) ω :=
    fun e he => by
      show ∀ ω, ‖fH e ω‖ ≤ Aω * (1 + ‖(WithLp.toLp 2 ω : E)‖)⁻¹ * M.toAB.fθ (M.ϑ0, e) ω
      rw [eH e he]; exact hfH' e he
  exact P3FoldModelAB.grid_nuisCondEigen_52e M.toAB hq hN A (toAB_assBC2 hB) hd hDm hDd hDd0 hDf hgrid hAω hfω0
    hfω0' hfe0 hde0 hgω0 hgω0' hh0 hγd hC1 hnoise nobs hC2 hΓ hJ.toG hfH0 hfH0' hη

/-- `ϑ₀ + Δ_hu`. -/
def locPt_56a (M : P3FoldModelABH q r d) (Δ : ℕ → Fin q → ℝ) (n : ℕ) (u : P3Vec q) : P3Vec q :=
  M.ϑ0 + WithLp.toLp 2 fun b => Δ n b * u b

/-- The Whittle score symbols `s_{ϑ,a} = (∂_af_{ϑ,e})_h/f_{ϑ,e,h}` at stage `n`. -/
def whSym_56a (M : P3FoldModelABH q r d) (ϑ : P3Vec q) (e : P3Vec r) (n : ℕ) (a : Fin q) (ω : Fin d → ℝ) : ℝ :=
  foldSum (M.h n) (M.dθ (ϑ, e) a) ω / foldSum (M.h n) (M.fθ (ϑ, e)) ω

/-- In `Θ' × H` the parameter read by the model is the true one. -/
theorem toAB_ptS_56a (M : P3FoldModelABH q r d) (cD : ℝ) (n : ℕ) {u : P3Vec q}
    (hu : M.locPt_56a (M.toAB.withJNorm cD).Δ n u ∈ M.U) (e : P3Vec r) :
    (M.toAB.withJNorm cD).ptS n u e = (M.locPt_56a (M.toAB.withJNorm cD).Δ n u, e) := by
  set M' := M.toAB.withJNorm cD
  have hηs : M'.ηs e = e := by
    unfold P3FoldModelAB.ηs
    rw [ite_eq_left (show (M'.ϑ0, e) ∈ M'.Θ' from M.ϑ0_mem)]
  unfold P3FoldModelAB.ptS
  rw [hηs, ite_eq_left (show M'.pt n u e ∈ M'.Θ' from hu)]
  rfl

/-- In `Θ' × H` the model's covariance is the true covariance. -/
theorem toAB_Sig_true_56a (M : P3FoldModelABH q r d) (heven : M.EvenH) (cD : ℝ) (n : ℕ) {u : P3Vec q}
    (hu : M.locPt_56a (M.toAB.withJNorm cD).Δ n u ∈ M.U) {e : P3Vec r} (he : e ∈ M.H) :
    gridSig_56a M.h M.m (M.fθ (M.locPt_56a (M.toAB.withJNorm cD).Δ n u, e)) n =
      (M.toAB.withJNorm cD).toFoldCov.toCovData.Sig n u e := by
  have hptS := M.toAB_ptS_56a cD n hu e
  set M' := M.toAB.withJNorm cD
  have hp : (M.locPt_56a M'.Δ n u, e) ∈ M.U ×ˢ M.H := ⟨hu, he⟩
  have hb := supBounds_of_euclid (d := d) M.hAB.c_pos.le ((Nat.cast_nonneg d).trans M.hAB.s_gt.le) (M.hAB.lo _ hp)
    (M.hAB.hi _ hp)
  have hfd : FoldDens (M.h n) (M.fθ (M.locPt_56a M'.Δ n u, e)) :=
    foldDens_of_upper_56a (fun ω => le_trans (by have := M.hAB.c_pos; positivity) (hb.1 ω)) hb.2 M.hAB.s_gt
      (M.fθ_meas _ hp) (heven _ hp) (M.hh n) (M.hh1 n)
  refine (specCov_grid_fold (M.hh n) (M.m n) hfd).trans ?_
  show _ = specCov volume (fun j => M.h n • zE (M.m n j)) ((Ch (M.h n) : Set E).indicator
    (foldE (M.h n) (M.toAB.fθ (M'.ptS n u e))))
  rw [hptS, M.toAB_fθ he]

/-- In `Θ' × H` the model's Whittle information is that of the true densities. -/
theorem toAB_JwU_true_56a (M : P3FoldModelABH q r d) (cD : ℝ) (n : ℕ) {u : P3Vec q}
    (hu : M.locPt_56a (M.toAB.withJNorm cD).Δ n u ∈ M.U) {e : P3Vec r} (he : e ∈ M.H) :
    (M.toAB.withJNorm cD).JwU cD n u e =
      p3JmatS M.h (M.whSym_56a (M.locPt_56a (M.toAB.withJNorm cD).Δ n u) e) cD n := by
  have hptS := M.toAB_ptS_56a cD n hu e
  set M' := M.toAB.withJNorm cD
  have hs : ∀ a, p3SymU M'.h M'.fuS M'.duS e n u.ofLp a = M.whSym_56a (M.locPt_56a M'.Δ n u) e n a := fun a => by
    funext ω
    show foldSum (M.h n) (M.toAB.dθ (M'.ptS n (WithLp.toLp 2 u.ofLp) e) a) ω /
      foldSum (M.h n) (M.toAB.fθ (M'.ptS n (WithLp.toLp 2 u.ofLp) e)) ω = _
    rw [WithLp.toLp_ofLp, hptS, M.toAB_fθ he, M.toAB_dθ he]
    rfl
  ext a b
  simp only [P3FoldModelAB.JwU, p3JmatS, Matrix.of_apply, hs]
  rfl

theorem p3OP_iff_bddP_56a {Ω F : Type*} [MeasurableSpace Ω] [SeminormedAddCommGroup F] (P : Measure Ω) (X : ℕ → Ω → F) :
    P3OP P X ↔ BddP (Ω := fun _ => Ω) (fun _ => P) (fun n ω => ‖X n ω‖) := by
  unfold P3OP BddP
  simp only [abs_norm]
  constructor
  · intro h ε hε
    rcases eq_or_ne ε ⊤ with rfl | ht
    · exact ⟨0, Eventually.of_forall fun n => le_top⟩
    · obtain ⟨K, hK⟩ := h ε.toReal (ENNReal.toReal_pos hε.ne' ht)
      exact ⟨K, by rwa [ENNReal.ofReal_toReal ht] at hK⟩
  · intro h ε hε
    exact h _ (ENNReal.ofReal_pos.2 hε)

set_option maxHeartbeats 1600000 in
/-- **`thm:onestep`, smoothness known (with a nuisance; `H = {η₀}` for none).** Assumptions A–B on `Θ' × H`
(`P3FoldModelABH`, `AssBC2H`, densities even; (B2) at `(ϑ₀,e)`, `e ∈ H`: `hfH`, `hfH'`, and for `∂_af` at `(ϑ₀,η*)`:
`hgω`, `hgω'`), Assumption C at `η* ∈ H` (`hC1`, `hC2`, `Γ ≻ 0`), `ass:H`(i) on `Θ' × H'` (`P3AssHi`), the grid
`G_h = D ∩ hℤ^d`, `h → 0`; `Δ_h = diag(Ĩ_h(η*))^{-1/2}`, `Γ = Γ(η*)`. `S n u e` is the true covariance of the data at
`(ϑ₀+Δ_hu, e)`. For a pilot `ũ = Δ_h⁻¹(ϑ̃-ϑ₀) = O_P(1)` under `P₀` (a function of the grid data) and
`Î ∈ {I_h(ϑ̃,η*), Ĩ_h(ϑ̃,η*)}` (`W = Δ_hÎΔ_h`), the one-step estimator `T = ũ + (Δ_hÎΔ_h)⁻¹Δ_h∇ℓ_h(ϑ̃,η*)`
(`T = ũ` if `ϑ̃ ∉ Θ'` or `Î` is singular; on `Θ'` the densities are integrable, so `ℓ_h`, `Î` are defined) satisfies for
every `η ∈ H`:
1. `T = Γ⁻¹Z_h(η) + o_P(1)` under `P_{ϑ₀,η}`;
2. (`T` measurable) `T - u ⇒ N(0,Γ⁻¹)` under `P_{ϑ₀+Δ_hu,η}` for every `u`: `T ⇒ N(0,Γ⁻¹)` (`u = 0`), and `T` is
   regular and efficient at `(ϑ₀,η)`. -/
theorem onestep_known_56a (M : P3FoldModelABH q r d) {ηs : P3Vec r} (hηs : ηs ∈ M.H) (hq : 0 < q)
    (hN : ∀ n, 0 < M.N n) (hB : M.AssBC2H) (heven : M.EvenH) (hd : 1 ≤ d)
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0)
    (hgrid : ∀ n (k : Fin d → ℤ), M.h n • zE k ∈ Dd ↔ ∃ j, M.m n j = k)
    {Aω : ℝ} (hAω : 0 ≤ Aω)
    {g' : Fin q → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ}
    (hgω : ∀ a η, η ≠ 0 → HasFDerivAt (M.dθ (M.ϑ0, ηs) a) (g' a η) η)
    (hgω' : ∀ a η, η ≠ 0 → ‖g' a η‖ ≤ Aω * (1 + ‖(WithLp.toLp 2 η : E)‖) ^ (-M.γ a) *
      (1 + ‖(WithLp.toLp 2 η : E)‖)⁻¹ * M.fθ (M.ϑ0, ηs) η)
    {fH : P3Vec r → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ}
    (hfH : ∀ e ∈ M.H, ∀ ω, HasFDerivAt (M.fθ (M.ϑ0, e)) (fH e ω) ω)
    (hfH' : ∀ e ∈ M.H, ∀ ω, ‖fH e ω‖ ≤ Aω * (1 + ‖(WithLp.toLp 2 ω : E)‖)⁻¹ * M.fθ (M.ϑ0, e) ω)
    (hh0 : Tendsto M.h atTop (𝓝 0)) (hγd : ∀ a, 2 * M.γ a ≤ d)
    (hC1 : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (M.h n) 0, mEnv (M.h n) (M.γ a) ω ^ 2 ≤
      C * (M.rebaseH ηs hηs).toAB.Jmat ((volume (closure Dd)).toReal / (2 * π) ^ d) n a a)
    {Γ : Matrix (Fin q) (Fin q) ℝ}
    (hC2 : Tendsto (fun n => P3norm (((M.rebaseH ηs hηs).toAB.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)).Δ n)
      ((M.rebaseH ηs hηs).toAB.Jmat ((volume (closure Dd)).toReal / (2 * π) ^ d) n)) atTop (𝓝 Γ)) (hΓ : Γ.PosDef)
    {H' : Set (P3Vec r)} {γ' CN : ℝ} {dηfJ : P3Vec q × P3Vec r → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {dηdJ : P3Vec q × P3Vec r → Fin q → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ} (hJ : M.P3AssHi H' γ' CN dηfJ dηdJ) :
    let cD := (volume (closure Dd)).toReal / (2 * π) ^ d
    let Δ := ((M.rebaseH ηs hηs).toAB.withJNorm cD).Δ
    let S : ∀ n, P3Vec q → P3Vec r → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ := fun n u e =>
      gridSig_56a M.h M.m (M.fθ (M.locPt_56a Δ n u, e)) n
    let G : ℕ → Set (P3Vec q) := fun n => {u | M.locPt_56a Δ n u ∈ M.U}
    ∀ W : ℕ → P3Vec q → Matrix (Fin q) (Fin q) ℝ,
      (W = (fun n u => tInfo_56a S n u ηs) ∨
        W = (fun n u => P3norm (Δ n) (p3JmatS M.h (M.whSym_56a (M.locPt_56a Δ n u) ηs) cD n))) →
    ∀ ut : ∀ n, EuclideanSpace ℝ (Fin (M.N n)) → P3Vec q,
      BddP (fun n => tLaw_56a S n 0 M.η0) (fun n y => ‖ut n y‖) →
      ∀ η ∈ M.H, ConvP (fun n => tLaw_56a S n 0 η)
          (fun n y => ‖tOneStep_56a S G W ηs ut n y - P3act Γ⁻¹ (tScore_56a S n 0 η y)‖) ∧
        ((∀ n, Measurable (tOneStep_56a S G W ηs ut n)) → ∀ u : P3Vec q,
          TendstoInDistribution (fun n y => tOneStep_56a S G W ηs ut n y - u) atTop id (fun n => tLaw_56a S n u η)
            (multivariateGaussian 0 Γ⁻¹)) := by
  intro cD Δ S G W hWc ut hut
  have hcD : 0 < cD := div_pos hDd0 (pow_pos (by positivity) _)
  -- the model normed at `η*`, without a noise coordinate
  set Ms : P3FoldModelABH q r d := { M.rebaseH ηs hηs with noise := none } with hMs
  have hJ1 := P3AssHi_rebaseH hJ hηs
  have hJs : Ms.P3AssHi H' γ' CN dηfJ dηdJ :=
    ⟨hJ1.isOpen, hJ1.convex, hJ1.γ'_gt, hJ1.CN_nonneg, hJ1.U_convex, hJ1.H_compact, hJ1.H_sub, hJ1.pos, hJ1.C2,
      hJ1.hasDeriv_a, hJ1.hasDeriv_fJ, hJ1.hasDeriv_dJ, hJ1.bd_fJ, hJ1.bd_dJ⟩
  have hBs : Ms.AssBC2H := hB
  have hes : Ms.EvenH := heven
  have hfe : ∀ η, Ms.fθ (Ms.ϑ0, Ms.η0) (-η) = Ms.fθ (Ms.ϑ0, Ms.η0) η := heven _ ⟨M.ϑ0_mem, hηs⟩
  have hde : ∀ a η, Ms.dθ (Ms.ϑ0, Ms.η0) a (-η) = Ms.dθ (Ms.ϑ0, Ms.η0) a η := fun a η => by
    have h1 := P3FoldModelAB.dθ_even (M := Ms.toAB) (toAB_even hes) Ms.toAB.mem0 a η
    have h2 : Ms.toAB.dθ (Ms.ϑ0, Ms.η0) = Ms.dθ (Ms.ϑ0, Ms.η0) := Ms.toAB_dθ (p := (Ms.ϑ0, Ms.η0)) Ms.η0_mem
    rw [← h2]; exact h1
  let A0 : P3Atoms q r Ms.N := trivAtoms q r Ms.N
  set M' := Ms.toAB.withJNorm cD with hM'
  set D := M'.toFoldCov.toCovData with hD
  set A : P3Atoms q r D.N := (A0.withL2Spec (M'.l2RepN (max M'.CbAB 1))).withL2Local
      (M'.l2RepN (max M'.CbAB 1)) d D.SigU with hA
  obtain ⟨hsc, hinfo, hJw, hΓ0, -, hcondH⟩ := onestep_ingredients_nuis_H Ms hq hN A0 hBs hd hDm hDd hDd0 hDf hgrid hAω
    (hfH ηs hηs) (hfH' ηs hηs) hfe hde hgω hgω' hh0 hγd hC1 rfl (fun _ => 0) hC2 hΓ hJs hfH hfH' hηs
  have hE : ∀ η ∈ M.H, NuisCondEigen D.covData η := fun η hη =>
    grid_nuisCondEigen_H_56a Ms hq hN A0 hBs hd hDm hDd hDd0 hDf hgrid hAω
      (hfH ηs hηs) (hfH' ηs hηs) hfe hde hgω hgω' hh0 hγd hC1 rfl (fun _ => 0) hC2 hΓ hJs hfH hfH' hη
  have hΓη : ∀ η ∈ M.H, Tendsto (fun n => (D.toModel A).Γn n η) atTop (𝓝 Γ) := fun η hη =>
    (P3_thm_nuislan_paper_H Ms hq hN A0 hBs hd hDm hDd hDd0 hDf hgrid hAω
      (hfH ηs hηs) (hfH' ηs hηs) hfe hde hgω hgω' hh0 hγd hC1 rfl (fun _ => 0) hC2 hΓ hJs hfH hfH' hη).2.2.1
  have hES := P3FoldModelAB.gridEnvSys_paper (M := M') hd hh0 hγd (P3FoldModelAB.withJNorm_Δ hcD hC1) hC1
  have hball := fun R => P3FoldModelAB.ball_sub_Uc (M := M') (P3FoldModelAB.Δ_small (M := M') hES) R
  have hGball : ∀ R : ℝ, ∀ᶠ n in atTop, ∀ u : P3Vec q, ‖u‖ ≤ R → u ∈ G n := fun R => by
    filter_upwards [hball R] with n hn u hu
    have h1 := hn (mem_closedBall_zero_iff.2 ((norm_ofLp_le_euclid u).trans hu))
    have h2 : WithLp.toLp 2 (p3Loc M'.θc (M'.Δ n) u.ofLp) ∈ M.U := h1
    rw [M'.toLp_p3Loc] at h2
    exact h2
  have hopen : ∀ n, IsOpen (G n) := fun n =>
    M.U_open.preimage (show Continuous (M.locPt_56a Δ n) by unfold locPt_56a; fun_prop)
  have hSD : ∀ n, ∀ u ∈ G n, ∀ e ∈ M.H, S n u e = D.Sig n u e := fun n u hu e he =>
    Ms.toAB_Sig_true_56a hes cD n (u := u) hu he
  have hloc : ∀ R : ℝ, ∀ᶠ n in atTop, ∀ u : P3Vec q, ‖u‖ ≤ R → u ∈ G n ∧
      ∀ e ∈ M.H, ∀ᶠ u' in 𝓝 u, S n u' e = D.Sig n u' e := fun R =>
    (hGball R).mono fun n hn u hu => ⟨hn u hu, fun e he =>
      mem_of_superset ((hopen n).mem_nhds (hn u hu)) fun u' hu' => hSD n u' hu' e he⟩
  have hW : ∀ R ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ u : P3Vec q, ‖u‖ ≤ R → ∀ i j, |(W n u - Γ) i j| ≤ ε := by
    intro R ε hε
    rcases hWc with rfl | rfl
    · exact D.tInfo_unif_56a A hΓ0 hinfo S (fun R => (hloc R).mono fun n hn u hu => (hn u hu).2 ηs hηs) R ε hε
    · filter_upwards [unif_sub_56a hΓ0 hJw R ε hε, hGball R] with n h1 h2 u hu i j
      have e1 := Ms.toAB_JwU_true_56a cD n (u := u) (h2 u hu) (e := ηs) hηs
      have h3 := h1 u hu i j
      rw [e1] at h3
      exact h3
  -- the pilot, from `P_{ϑ₀,η₀}` to `P_{ϑ₀,η*}`
  have hSeq : ∀ e ∈ M.H, ∀ᶠ n in atTop, S n 0 e = D.Sig n 0 e := fun e he =>
    (hGball 0).mono fun n hn => hSD n 0 (hn 0 (by simp)) e he
  have hlaw : ∀ e ∈ M.H, BddP (fun n => tLaw_56a S n 0 e) (fun n y => ‖ut n y‖) ↔
      BddP (fun n => multivariateGaussian 0 (D.Sig n 0 e)) (fun n y => ‖ut n y‖) := fun e he => by
    unfold BddP
    refine forall_congr' fun ε => forall_congr' fun _ => exists_congr fun K => ?_
    refine eventually_congr ((hSeq e he).mono fun n hn => ?_)
    have h0 : tLaw_56a S n 0 e = multivariateGaussian 0 (D.Sig n 0 e) := congrArg (multivariateGaussian 0) hn
    exact Iff.of_eq (congrArg (fun μ : Measure (EuclideanSpace ℝ (Fin (M.N n))) => μ {y | K < |‖ut n y‖|} ≤ ε) h0)
  have h1 := (D.bddP_stage_56a A (η := M.η0) (fun n y => ‖ut n y‖)).2 ((hlaw _ M.η0_mem).1 hut)
  have h2 := (p3OP_iff_bddP_56a ((D.toModel A).QM M.η0) (fun n (ω : D.Ω) => ut n (WithLp.toLp 2 (ω n)))).2 h1
  have h3 := D.op_stage_transfer A (hcondH M.η0 M.η0_mem).1.1 (fun n ω ω' h => by simp only [h]) h2
  have h4 := (D.bddP_stage_56a A (η := ηs) (fun n y => ‖ut n y‖)).1 ((p3OP_iff_bddP_56a _ _).1 h3)
  have hut' := (hlaw _ hηs).2 h4
  exact D.oneStep_true_56a A (H := M.H) hηs hηs hΓ hsc hinfo (fun η hη =>
    ⟨hE η hη, (hcondH η hη).1.2, (hcondH η hη).2.1, hΓη η hη, (hcondH η hη).2.2⟩) S hloc hW hut'

end P3FoldModelABH

end MLEJets.Bridge
