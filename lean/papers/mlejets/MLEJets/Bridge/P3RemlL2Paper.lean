import MLEJets.Bridge.L2RemlContr
import GaussianLean.Matrices.L2CosSinSymb

/-!
# Part 3: the REML part of `thm:mle` (known smoothness) on the `L²` route, and `thm:mle` assembled

The paper (`thm:mle`): "The same holds for the REML estimator based on the contrasts `A_hᵀY`, where the columns of
`A_h` span the orthogonal complement in `ℝ^{G_h}` of the span of a fixed number `r₀` of linearly independent
regressors." Its proof applies `thm:lk-main`(e) with `M` the `n × r₀` matrix of regressors.

* `contrasts_injective`, `contrasts_kill_regressors`: for regressors `Xₙ` (`Nₙ × r₀`, linearly independent columns) and
  `Aₙ` (`Nₙ × kₙ`, `kₙ + r₀ = Nₙ`) whose columns span `{v : Xₙᵀv = 0}`, `Aₙ` has full column rank and `AₙᵀXₙ = 0`.
* `P3Atoms.withReml`: the REML criterion is the Gaussian log-likelihood ratio of the contrasts `Aₙᵀyₙ`;
  `withReml_shift`: it is unchanged when a mean `Xₙξ` is added to the data.
* `P3FoldCov.l2Rep_intSymb`: the side condition `IntSymb` (integrable `r_{u,η}φₐφ_b`) for the concrete `L²(C_h)`
  representation; `P3FoldModelAB.l2RepN_remlSide`: `L2RemlSide` for `l2RepN`.
* `P3FoldModelAB.P3_thm_mle_REML_of_NJH`, `P3_thm_mle_REML_paper`: every maximiser of the REML criterion over
  `Uₙ = Δₙ⁻¹(Θ-θ₀)` satisfies `Δₙ⁻¹(θ̂-θ₀) = Γₙ⁻¹Zₙ + o_P(1)` and, if measurable, `⇒ N(0,Γ⁻¹)`, from the same hypotheses
  as `P3_thm_mle_ML_paper` plus the regressor/contrast data as the paper states them.
* `P3_thm_mle_paper_L2`: both parts of `thm:mle` for one model.

All class 1 (no `sorry`, no `axiom`).
-/

namespace MLEJets.Bridge

open Real Set MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton GaussianLean.L2Compression
open GaussianLean.L2CosSin GaussianLean.TaperGrid GaussianLean.Poisson
open AsymptoticStats (matCLM)

set_option linter.unusedSectionVars false

variable {q r d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-! ### Regressors and contrasts -/

section Contrasts

variable {Nn k r₀ : ℕ}

/-- **Contrasts have full column rank**: if the columns of `A` (`Nn × k`) span the orthogonal complement
`{v : Xᵀv = 0}` of the span of `r₀` linearly independent regressors `X` (`Nn × r₀`) and `k + r₀ = Nn`, then
`A` is injective. -/
theorem contrasts_injective (X : Matrix (Fin Nn) (Fin r₀) ℝ) (hX : Function.Injective X.mulVec)
    (A : Matrix (Fin Nn) (Fin k) ℝ) (hspan : LinearMap.range A.mulVecLin = LinearMap.ker Xᵀ.mulVecLin)
    (hk : k + r₀ = Nn) : Function.Injective A.mulVec := by
  have hXr : X.rank = r₀ := by
    rw [← finrank_range_mulVecLin, LinearMap.finrank_range_of_inj (f := X.mulVecLin) hX, Module.finrank_fin_fun]
  have h1 := LinearMap.finrank_range_add_finrank_ker Xᵀ.mulVecLin
  rw [finrank_range_mulVecLin, rank_transpose, hXr, Module.finrank_fin_fun] at h1
  have h2 := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  rw [hspan, Module.finrank_fin_fun] at h2
  have h0 : Module.finrank ℝ (LinearMap.ker A.mulVecLin) = 0 := by omega
  have hker : LinearMap.ker A.mulVecLin = ⊥ := Submodule.finrank_eq_zero.1 h0
  exact LinearMap.ker_eq_bot.1 hker

/-- **The contrasts annihilate the regressors**: `AᵀX = 0`. -/
theorem contrasts_kill_regressors (X : Matrix (Fin Nn) (Fin r₀) ℝ) (A : Matrix (Fin Nn) (Fin k) ℝ)
    (hspan : LinearMap.range A.mulVecLin = LinearMap.ker Xᵀ.mulVecLin) : Aᵀ * X = 0 := by
  have h : Xᵀ * A = 0 := by
    ext i j
    have hj : A *ᵥ Pi.single j 1 ∈ LinearMap.ker Xᵀ.mulVecLin := hspan ▸ ⟨Pi.single j 1, rfl⟩
    have hj' : Xᵀ *ᵥ (A *ᵥ Pi.single j 1) = 0 := hj
    have := congrFun hj' i
    rw [mulVec_mulVec, mulVec_single_one] at this
    simpa [Matrix.col] using this
  rw [← transpose_transpose (Aᵀ * X), transpose_mul, transpose_transpose, h, transpose_zero]

end Contrasts

/-! ### The REML atoms -/

/-- **The REML criterion** (the definition of REML for contrasts `Aₙ`): the Gaussian log-likelihood ratio of the
contrasts `Aₙᵀyₙ`, `log(φ_{AᵀΣₙ(u,η)A}(Aᵀy)/φ_{AᵀΣₙ(0,η₀)A}(Aᵀy))`. -/
noncomputable def P3Atoms.withReml {Nn : ℕ → ℕ} (A : P3Atoms q r Nn) (C : CovData Nn q (P3Vec r)) {k : ℕ → ℕ}
    (Ac : ∀ n, Matrix (Fin (Nn n)) (Fin (k n)) ℝ) (hAc : ∀ n, Function.Injective (Ac n).mulVec) : P3Atoms q r Nn :=
  { A with Lreml := fun n u η y => (contrCov C Ac hAc).logLik n u.ofLp η (matCLM (Ac n)ᵀ (WithLp.toLp 2 y)) }

/-- **The REML criterion does not see the mean**: adding `Xₙξ` to the data leaves it unchanged (`AᵀX = 0`). -/
theorem P3Atoms.withReml_shift {Nn : ℕ → ℕ} (A : P3Atoms q r Nn) (C : CovData Nn q (P3Vec r)) {k : ℕ → ℕ} {r₀ : ℕ}
    (Ac : ∀ n, Matrix (Fin (Nn n)) (Fin (k n)) ℝ) (hAc : ∀ n, Function.Injective (Ac n).mulVec)
    (X : ∀ n, Matrix (Fin (Nn n)) (Fin r₀) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin)
    (n : ℕ) (u : P3Vec q) (η : P3Vec r) (y : Fin (Nn n) → ℝ) (ξ : Fin r₀ → ℝ) :
    (A.withReml C Ac hAc).Lreml n u η (y + X n *ᵥ ξ) = (A.withReml C Ac hAc).Lreml n u η y := by
  have hk := contrasts_kill_regressors (X n) (Ac n) (hspan n)
  have e : matCLM (Ac n)ᵀ (WithLp.toLp 2 (y + X n *ᵥ ξ)) = matCLM (Ac n)ᵀ (WithLp.toLp 2 y) := by
    ext i
    simp [AsymptoticStats.matCLM_ofLp, mulVec_add, mulVec_mulVec, hk]
  simp only [P3Atoms.withReml, e]

/-! ### The side conditions for the concrete representation -/

namespace P3FoldCov

/-- **`IntSymb` for the concrete `L²(C_h)` representation**: `r_{u,η}φₐφ_b` is integrable, since
`r_{u,η}f_{0,h} = F_{u,η} - F_{0,η₀}` is integrable on `C_h` (`integrable_symb_csBasis`). -/
theorem l2Rep_intSymb {C : P3FoldCov q r d} {W : ∀ n, Matrix (Fin (C.N n)) (Fin (C.N n)) ℝ}
    {hpos : ∀ n ω, 0 < C.F n 0 C.η0 ω} {hmeas : ∀ n, Measurable (C.F n 0 C.η0)}
    {hW : ∀ n, IsUnit (W n).det} {hWW : ∀ n, W n * (W n)ᵀ = C.Sig n 0 C.η0}
    {Dr : ℕ → (Fin q → ℝ) → P3Vec r → E × Fin 2 → ((Fin q → ℝ) →L[ℝ] ℝ)}
    {D2r : ℕ → Fin q → (Fin q → ℝ) → P3Vec r → E × Fin 2 → ((Fin q → ℝ) →L[ℝ] ℝ)}
    {Me : ℕ → Fin q → E × Fin 2 → ℝ} {ρ : ℕ → E × Fin 2 → ℝ} (n : ℕ) (u : Fin q → ℝ) (η : P3Vec r) :
    (C.l2Rep W hpos hmeas hW hWW Dr D2r Me ρ).IntSymb n ((C.l2Rep W hpos hmeas hW hWW Dr D2r Me ρ).r n u η) :=
  fun a b => by
    have hgm : AEStronglyMeasurable (fun ω => C.F n (WithLp.toLp 2 u) η ω / C.F n 0 C.η0 ω - 1)
        (volume.restrict (Ch (C.h n) : Set E)) :=
      ((C.F_int n _ η).1.aemeasurable.div (hmeas n).aemeasurable).aestronglyMeasurable.sub
        aestronglyMeasurable_const
    have hgw : Integrable (fun ω => (C.F n (WithLp.toLp 2 u) η ω / C.F n 0 C.η0 ω - 1) * C.F n 0 C.η0 ω)
        (volume.restrict (Ch (C.h n) : Set E)) := by
      have e : (fun ω => (C.F n (WithLp.toLp 2 u) η ω / C.F n 0 C.η0 ω - 1) * C.F n 0 C.η0 ω) =
          fun ω => C.F n (WithLp.toLp 2 u) η ω - C.F n 0 C.η0 ω := by
        funext ω; field_simp [(hpos n ω).ne']
      rw [e]; exact (C.F_int n _ η).sub (C.F_int n 0 C.η0)
    exact integrable_symb_csBasis (fun ω => (hpos n ω).le) (hmeas n) hgm hgw _ _ a b

end P3FoldCov

namespace P3FoldModelAB

variable {M : P3FoldModelAB q r d}

/-- **`L2RemlSide` for `l2RepN`**: integrable symbols (`l2Rep_intSymb`), the Christoffel bound
(`l2RepStd_chrW_bounded`), `Reg`, measurable envelopes, measurable `∂_{u_a}r` at `η₀` (`l2PcLocalSymb_of_assB`) and
`LocalM`. -/
theorem l2RepN_remlSide (hB : M.AssBC2) {Dd : Set E} (hDd : Bornology.IsBounded Dd)
    (hDd0 : 0 < (volume (closure Dd)).toReal) (hgrid : ∀ n j, M.h n • zE (M.m n j) ∈ Dd)
    {f' : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ} {Aω : ℝ} (hAω : 0 ≤ Aω)
    (hfω : ∀ η, HasFDerivAt (M.fθ (M.ϑ0, M.η0)) (f' η) η)
    (hfω' : ∀ η, ‖f' η‖ ≤ Aω * (1 + ‖(WithLp.toLp 2 η : E)‖)⁻¹ * M.fθ (M.ϑ0, M.η0) η)
    (hΔ : ∀ a (ε : ℝ), 0 < ε → ∀ᶠ n in atTop, M.Δ n a ≤ ε) {Cs : ℝ} (hL : (M.l2RepN Cs).LocalM) :
    L2RemlSide (M.l2RepN Cs) where
  intR n u η := P3FoldCov.l2Rep_intSymb (hpos := M.F_zero_pos) (hmeas := M.F_zero_meas) (hW := M.sqrtW_unit)
    (hWW := M.sqrtW_mul) n u η
  chr := by
    obtain ⟨C₀, -, hchr⟩ := M.l2RepStd_chrW_bounded hDd hDd0 hgrid hAω hfω hfω'
    exact ⟨C₀, Eventually.of_forall fun n x => hchr _ _ _ _ n x⟩
  reg := l2RepN_reg Cs
  Mm := l2RepN_M_meas Cs
  dm := (M.l2PcLocalSymb_of_assB hB hΔ Cs).2.1
  loc := hL

/-- **`thm:mle`, REML part (known smoothness), `L²` route, given the joint regularity `P3AssNJH`.** Hypotheses of
`P3_thm_mle_ML_of_NJH`, plus regressors `Xₙ` (`Nₙ × r₀`, `r₀` fixed, linearly independent columns) and contrasts
`Aₙ` (`Nₙ × kₙ`, `kₙ + r₀ = Nₙ`) whose columns span the orthogonal complement `{v : Xₙᵀv = 0}` of the regressors.
For the model whose REML criterion is the contrast log-likelihood ratio (`P3Atoms.withReml`), every exact maximiser
`uh` of the REML criterion over `Uₙ = Δₙ⁻¹(Θ-θ₀)` satisfies `uh = Γₙ⁻¹Zₙ + o_P(1)` and, when measurable,
`uh ⇒ N(0,Γ⁻¹)`; the criterion is unchanged by a mean `Xₙξ` added to the data. -/
theorem P3_thm_mle_REML_of_NJH (hq : 0 < q) (hN : ∀ n, 0 < M.N n) (A : P3Atoms q r M.N) (hB : M.AssBC2)
    (hd : 1 ≤ d) (hconv : Convex ℝ M.Θ')
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0)
    (hgrid : ∀ n (k : Fin d → ℤ), M.h n • zE k ∈ Dd ↔ ∃ j, M.m n j = k)
    {f' : P3Vec q × P3Vec r → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ}
    {d' : P3Vec q × P3Vec r → Fin q → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ} {Aω : ℝ} (hB2 : M.P3AssB2On f' d' Aω)
    (heven : ∀ p ∈ M.Θ', ∀ η, M.fθ p (-η) = M.fθ p η)
    {lo hi : Fin q → ℝ} (hlo : ∀ b, lo b < M.ϑ0.ofLp b) (hhi : ∀ b, M.ϑ0.ofLp b < hi b)
    (hΘ : ∀ ϑ, InBox lo hi ϑ → (ϑ, M.η0) ∈ M.Θ')
    (hh0 : Tendsto M.h atTop (𝓝 0)) (hγd : ∀ a, 2 * M.γ a ≤ d)
    (hC1 : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (M.h n) 0, mEnv (M.h n) (M.γ a) ω ^ 2 ≤
      C * M.Jmat ((volume (closure Dd)).toReal / (2 * π) ^ d) n a a)
    (hnoise : M.noise = none) (nobs : ℕ → ℝ) {Γ : Matrix (Fin q) (Fin q) ℝ}
    (hC2 : Tendsto (fun n => P3norm ((M.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)).Δ n)
      (M.Jmat ((volume (closure Dd)).toReal / (2 * π) ^ d) n)) atTop (𝓝 Γ)) (hΓ : Γ.PosDef)
    (hAssD : ∃ c C : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u : P3Vec q,
      InBox lo hi ((M.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)).pt n u M.η0).1 →
      c * ‖u‖ ^ 2 - C ≤ ∫ ω in (Ch (M.h n) : Set E),
        (foldE (M.h n) (M.fθ ((M.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)).pt n u M.η0)) ω /
          foldE (M.h n) (M.fθ (M.ϑ0, M.η0)) ω - 1) ^ 2)
    {H' : Set (P3Vec r)} {γ' CN : ℝ} {dηfJ : P3Vec q × P3Vec r → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {dηdJ : P3Vec q × P3Vec r → Fin q → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    (hJ : P3AssNJH M M.Uθ {M.η0} H' γ' CN dηfJ dηdJ) (hCsN : M.KN CN ≤ max M.CbAB 1)
    {r₀ : ℕ} {k : ℕ → ℕ} (X : ∀ n, Matrix (Fin (M.N n)) (Fin r₀) ℝ) (hX : ∀ n, Function.Injective (X n).mulVec)
    (Ac : ∀ n, Matrix (Fin (M.N n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = M.N n) :
    let M' := M.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)
    let A' := A.withReml M'.toFoldCov.toCovData.toCovData Ac
      (fun n => contrasts_injective (X n) (hX n) (Ac n) (hspan n) (hk n))
    let P := M'.toFoldCov.toCovData.toModel (M'.l2AtomsH M'.Uθ H' (max M'.CbAB 1) A')
    (∀ n u η (y : Fin (M.N n) → ℝ) (ξ : Fin r₀ → ℝ), A'.Lreml n u η (y + X n *ᵥ ξ) = A'.Lreml n u η y) ∧
    ∀ (uh : ℕ → P.Ω → P3Vec q) (eh : ℕ → P.Ω → P3Vec r), P.IsMax P.Lreml (M'.boxU lo hi) {P.η0} uh eh →
      P.Expand uh P.η0 ∧ ((∀ n, AEMeasurable (uh n) (P.QM P.η0)) →
        TendstoInDistribution uh atTop id (fun _ => P.QM P.η0) (ProbabilityTheory.multivariateGaussian 0 Γ⁻¹)) := by
  intro M' A' P
  have hAinj : ∀ n, Function.Injective (Ac n).mulVec := fun n =>
    contrasts_injective (X n) (hX n) (Ac n) (hspan n) (hk n)
  refine ⟨fun n u η y ξ => P3Atoms.withReml_shift A _ Ac hAinj X hspan n u η y ξ, ?_⟩
  have hcD : 0 < (volume (closure Dd)).toReal / (2 * π) ^ d := div_pos hDd0 (pow_pos (by positivity) _)
  have hgrid' : ∀ n j, M.h n • zE (M.m n j) ∈ Dd := fun n j => (hgrid n _).2 ⟨j, rfl⟩
  have hES := gridEnvSys_paper (M := M') hd hh0 hγd (withJNorm_Δ hcD hC1) hC1
  have hΔs := Δ_small (M := M') hES
  have hfω := fun η => hB2.hf _ M.mem0 η
  have hfω' := fun η => hB2.hf' _ M.mem0 η
  -- `thm:info` + `lem:pc-local`: `Γₙ → Γ`, (F2)–(F5), (B) at `η₀`, the CLT for `Zₙ`
  obtain ⟨hΓn, -, -, hL, h5, hb, -, hclt⟩ := P3_thm_lan_paper_AB M hq hN (M'.nuisAtomsH M'.Uθ H' A') hB hd hDm
    hDd hDd0 hDf hgrid hB2.Aω_nonneg hfω hfω' (heven _ M.mem0) (fun a η => dθ_even heven M.mem0 a η)
    (fun a η _ => hB2.hd _ M.mem0 a η) (fun a η _ => hB2.hd' _ M.mem0 a η) hh0 hγd hC1 hnoise nobs hC2 hΓ
  -- (P)
  have hP : P.HypP M'.calUΘ (M'.boxU lo hi) {P.η0} {P.η0} := hypP_box (M := M') P rfl hconv hlo hhi hΘ hΔs
  -- (F1)
  have hF1 : P.HypF1 M'.calUΘ {P.η0} := hypF1_l2Spec (M := M') hN (M'.nuisAtomsH M'.Uθ H' A') _ d _ _
  have hmem : ∀ n (u : P3Vec q), u ∈ M'.calUΘ n →
      (WithLp.toLp 2 (p3Loc M'.θc (M'.Δ n) u.ofLp), M'.η0) ∈ M'.Θ' := fun n u hu => by
    rw [← M'.pt_toLp, WithLp.toLp_ofLp]; exact hu
  -- (E) on `𝒰ₙ`
  have hE : P.HypE M'.calUΘ {P.η0} := Eventually.of_forall fun n u hu η hη => by
    rw [Set.mem_singleton_iff.1 hη]
    exact l2RepN_ept (M := M') hB le_rfl M'.mem0 (hmem n u hu)
  -- (N) on `𝒰ₙ`
  have hJ' : P3AssNJH M' M'.Uθ {M'.η0} H' γ' CN dηfJ dηdJ := { hJ with }
  have hNh : P.HypN M'.calUΘ {P.η0} := Eventually.of_forall fun n u hu η hη => by
    rw [Set.mem_singleton_iff.1 hη]
    have h := nRegionH_of_mem hJ' (n := n) (u := u.ofLp) (hmem n u hu) hJ'.η0_memH
    exact ⟨h, h⟩
  -- (K) on `Uₙ`
  have hK : P.HypK (M'.boxU lo hi) :=
    P3_lem_pc_K_box (M := M') (M'.l2AtomsH M'.Uθ H' (max M'.CbAB 1) A') { hB2 with } heven hΘ
      (fun b => ⟨(hlo b).le, (hhi b).le⟩) hDm hDd (volume_ne_zero_of_closure hDd0 hDf) hDf
      (fun n k hk => (hgrid n k).1 hk) hd hh0 hγd (withJNorm_Δ hcD hC1) hC1 hAssD
  have hAll : P.AllHyp nobs M'.calUΘ (M'.boxU lo hi) {P.η0} {P.η0} :=
    ⟨hP, hF1, hL.1, hL.2.1, hL.2.2.1, h5, hE, hNh, hK, fun η hη => by rw [Set.mem_singleton_iff.1 hη]; exact hb⟩
  -- the `L²` links of the full data and the REML side conditions
  have hLM : (M'.l2RepN (max M'.CbAB 1)).LocalM :=
    l2RepN_localM (M'.l2RepEnvC_localM hB hDd hDd0 hgrid' hB2.Aω_nonneg hfω hfω' le_rfl hES) hΔs
  have hc := M'.toFoldCov.toCovData.isCovModel_toModel (M'.l2AtomsH M'.Uθ H' (max M'.CbAB 1) A')
  have hS := l2RepN_remlSide (M := M') hB hDd hDd0 hgrid' hB2.Aω_nonneg hfω hfω' hΔs hLM
  intro uh eh hmax
  have hexp := P3_reml_expand_l2 hc.covLik
    (l2RepN_repMatchesL2H (M := M') hLM (A'.withL2Spec (M'.l2RepN (max M'.CbAB 1))) M'.Uθ H' nobs)
    (l2RepN_allMatchesL2H hJ' (max M'.CbAB 1) A')
    (l2RepN_regMatchesL2H (M := M') hJ' hB le_rfl hCsN (A'.withL2Spec (M'.l2RepN (max M'.CbAB 1))))
    hS Ac hAinj hk (fun _ _ _ _ => rfl) hAll uh eh hmax
  exact ⟨hexp, fun hm => P.asN_of_expand hexp hclt hΓn hΓ hm⟩

/-- **`thm:mle`, REML part (known smoothness), `L²` route, from the paper's hypotheses** (`r = 0`, `P3AssNJH`
discharged by `P3AssNJH_noNuis`): the hypotheses of `P3_thm_mle_ML_paper`, plus `r₀` linearly independent regressors
`Xₙ` and contrasts `Aₙ` (`kₙ + r₀ = Nₙ` columns) spanning `{v : Xₙᵀv = 0}`. The REML criterion is unchanged by a
mean `Xₙξ`; every maximiser `Δₙ⁻¹(θ̂-θ₀)` of the REML criterion over `Θ` is `Γₙ⁻¹Zₙ + o_P(1)` and, if measurable,
converges in law to `N(0,Γ⁻¹)`. -/
theorem P3_thm_mle_REML_paper (M : P3FoldModelAB q 0 d) (hq : 0 < q) (hN : ∀ n, 0 < M.N n) (A : P3Atoms q 0 M.N)
    (hB : M.AssBC2) (hd : 1 ≤ d) (hconv : Convex ℝ M.Θ')
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0)
    (hgrid : ∀ n (k : Fin d → ℤ), M.h n • zE k ∈ Dd ↔ ∃ j, M.m n j = k)
    {f' : P3Vec q × P3Vec 0 → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ}
    {d' : P3Vec q × P3Vec 0 → Fin q → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ} {Aω : ℝ} (hB2 : M.P3AssB2On f' d' Aω)
    (heven : ∀ p ∈ M.Θ', ∀ η, M.fθ p (-η) = M.fθ p η)
    {lo hi : Fin q → ℝ} (hlo : ∀ b, lo b < M.ϑ0.ofLp b) (hhi : ∀ b, M.ϑ0.ofLp b < hi b)
    (hΘ : ∀ ϑ, InBox lo hi ϑ → (ϑ, M.η0) ∈ M.Θ')
    (hh0 : Tendsto M.h atTop (𝓝 0)) (hγd : ∀ a, 2 * M.γ a ≤ d)
    (hC1 : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (M.h n) 0, mEnv (M.h n) (M.γ a) ω ^ 2 ≤
      C * M.Jmat ((volume (closure Dd)).toReal / (2 * π) ^ d) n a a)
    (hnoise : M.noise = none) (nobs : ℕ → ℝ) {Γ : Matrix (Fin q) (Fin q) ℝ}
    (hC2 : Tendsto (fun n => P3norm ((M.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)).Δ n)
      (M.Jmat ((volume (closure Dd)).toReal / (2 * π) ^ d) n)) atTop (𝓝 Γ)) (hΓ : Γ.PosDef)
    (hAssD : ∃ c C : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u : P3Vec q,
      InBox lo hi ((M.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)).pt n u M.η0).1 →
      c * ‖u‖ ^ 2 - C ≤ ∫ ω in (Ch (M.h n) : Set E),
        (foldE (M.h n) (M.fθ ((M.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)).pt n u M.η0)) ω /
          foldE (M.h n) (M.fθ (M.ϑ0, M.η0)) ω - 1) ^ 2)
    {r₀ : ℕ} {k : ℕ → ℕ} (X : ∀ n, Matrix (Fin (M.N n)) (Fin r₀) ℝ) (hX : ∀ n, Function.Injective (X n).mulVec)
    (Ac : ∀ n, Matrix (Fin (M.N n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = M.N n) :
    let M' := M.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)
    let A' := A.withReml M'.toFoldCov.toCovData.toCovData Ac
      (fun n => contrasts_injective (X n) (hX n) (Ac n) (hspan n) (hk n))
    let P := M'.toFoldCov.toCovData.toModel (M'.l2AtomsH M'.Uθ Set.univ (max M'.CbAB 1) A')
    (∀ n u η (y : Fin (M.N n) → ℝ) (ξ : Fin r₀ → ℝ), A'.Lreml n u η (y + X n *ᵥ ξ) = A'.Lreml n u η y) ∧
    ∀ (uh : ℕ → P.Ω → P3Vec q) (eh : ℕ → P.Ω → P3Vec 0), P.IsMax P.Lreml (M'.boxU lo hi) {P.η0} uh eh →
      P.Expand uh P.η0 ∧ ((∀ n, AEMeasurable (uh n) (P.QM P.η0)) →
        TendstoInDistribution uh atTop id (fun _ => P.QM P.η0) (ProbabilityTheory.multivariateGaussian 0 Γ⁻¹)) :=
  P3_thm_mle_REML_of_NJH hq hN A hB hd hconv hDm hDd hDd0 hDf hgrid hB2 heven hlo hhi hΘ hh0 hγd hC1 hnoise
    nobs hC2 hΓ hAssD (P3AssNJH_noNuis M hB hconv hd)
    (by unfold KN; rw [zero_mul]; exact zero_le_one.trans (le_max_right _ _)) X hX Ac hspan hk

/-- **`thm:mle` (known smoothness), `L²` route, from the paper's hypotheses**: for the model without nuisance and
with the REML criterion of the contrasts `Aₙ` (columns spanning the orthogonal complement of `r₀` linearly independent
regressors `Xₙ`), under Assumptions A–D (as in `P3_thm_mle_ML_paper`):
(ML) every maximiser `ûₙ = Δₙ⁻¹(θ̂-θ₀)` of the likelihood over `Θ` is `Γₙ⁻¹Zₙ + o_P(1)` and, if measurable, `⇒ N(0,Γ⁻¹)`;
(REML) the REML criterion is unchanged by a mean `Xₙξ`, and every maximiser of it over `Θ` has the same expansion
and, if measurable, the same limit `N(0,Γ⁻¹)`. -/
theorem P3_thm_mle_paper_L2 (M : P3FoldModelAB q 0 d) (hq : 0 < q) (hN : ∀ n, 0 < M.N n) (A : P3Atoms q 0 M.N)
    (hB : M.AssBC2) (hd : 1 ≤ d) (hconv : Convex ℝ M.Θ')
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0)
    (hgrid : ∀ n (k : Fin d → ℤ), M.h n • zE k ∈ Dd ↔ ∃ j, M.m n j = k)
    {f' : P3Vec q × P3Vec 0 → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ}
    {d' : P3Vec q × P3Vec 0 → Fin q → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ} {Aω : ℝ} (hB2 : M.P3AssB2On f' d' Aω)
    (heven : ∀ p ∈ M.Θ', ∀ η, M.fθ p (-η) = M.fθ p η)
    {lo hi : Fin q → ℝ} (hlo : ∀ b, lo b < M.ϑ0.ofLp b) (hhi : ∀ b, M.ϑ0.ofLp b < hi b)
    (hΘ : ∀ ϑ, InBox lo hi ϑ → (ϑ, M.η0) ∈ M.Θ')
    (hh0 : Tendsto M.h atTop (𝓝 0)) (hγd : ∀ a, 2 * M.γ a ≤ d)
    (hC1 : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (M.h n) 0, mEnv (M.h n) (M.γ a) ω ^ 2 ≤
      C * M.Jmat ((volume (closure Dd)).toReal / (2 * π) ^ d) n a a)
    (hnoise : M.noise = none) (nobs : ℕ → ℝ) {Γ : Matrix (Fin q) (Fin q) ℝ}
    (hC2 : Tendsto (fun n => P3norm ((M.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)).Δ n)
      (M.Jmat ((volume (closure Dd)).toReal / (2 * π) ^ d) n)) atTop (𝓝 Γ)) (hΓ : Γ.PosDef)
    (hAssD : ∃ c C : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u : P3Vec q,
      InBox lo hi ((M.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)).pt n u M.η0).1 →
      c * ‖u‖ ^ 2 - C ≤ ∫ ω in (Ch (M.h n) : Set E),
        (foldE (M.h n) (M.fθ ((M.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)).pt n u M.η0)) ω /
          foldE (M.h n) (M.fθ (M.ϑ0, M.η0)) ω - 1) ^ 2)
    {r₀ : ℕ} {k : ℕ → ℕ} (X : ∀ n, Matrix (Fin (M.N n)) (Fin r₀) ℝ) (hX : ∀ n, Function.Injective (X n).mulVec)
    (Ac : ∀ n, Matrix (Fin (M.N n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = M.N n) :
    let M' := M.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)
    let A' := A.withReml M'.toFoldCov.toCovData.toCovData Ac
      (fun n => contrasts_injective (X n) (hX n) (Ac n) (hspan n) (hk n))
    let P := M'.toFoldCov.toCovData.toModel (M'.l2AtomsH M'.Uθ Set.univ (max M'.CbAB 1) A')
    (∀ (uh : ℕ → P.Ω → P3Vec q) (eh : ℕ → P.Ω → P3Vec 0), P.IsMax P.L (M'.boxU lo hi) {P.η0} uh eh →
      P.Expand uh P.η0 ∧ ((∀ n, AEMeasurable (uh n) (P.QM P.η0)) →
        TendstoInDistribution uh atTop id (fun _ => P.QM P.η0) (ProbabilityTheory.multivariateGaussian 0 Γ⁻¹))) ∧
    (∀ n u η (y : Fin (M.N n) → ℝ) (ξ : Fin r₀ → ℝ), A'.Lreml n u η (y + X n *ᵥ ξ) = A'.Lreml n u η y) ∧
    ∀ (uh : ℕ → P.Ω → P3Vec q) (eh : ℕ → P.Ω → P3Vec 0), P.IsMax P.Lreml (M'.boxU lo hi) {P.η0} uh eh →
      P.Expand uh P.η0 ∧ ((∀ n, AEMeasurable (uh n) (P.QM P.η0)) →
        TendstoInDistribution uh atTop id (fun _ => P.QM P.η0) (ProbabilityTheory.multivariateGaussian 0 Γ⁻¹)) :=
  ⟨P3_thm_mle_ML_paper M hq hN _ hB hd hconv hDm hDd hDd0 hDf hgrid hB2 heven hlo hhi hΘ hh0 hγd hC1 hnoise nobs
    hC2 hΓ hAssD,
   P3_thm_mle_REML_paper M hq hN A hB hd hconv hDm hDd hDd0 hDf hgrid hB2 heven hlo hhi hΘ hh0 hγd hC1 hnoise nobs
    hC2 hΓ hAssD X hX Ac hspan hk⟩

end P3FoldModelAB

end MLEJets.Bridge
