import MLEJets.Bridge.RemlNoisyLin_53x
import MLEJets.Bridge.PropNl_53x
import MLEJets.Bridge.CorReml51t

/-!
# `prop:reml` bundle (review C, defect R4) and non-vacuity of the noise branch

Paper: supp/remlbvm.tex l.32–36 (`prop:reml`): with known smoothness, under `thm:main1`(b) + `ass:ident`, or
`thm:part2`(b) + `ass:identeps`, the REML and the profile ML estimators of `ϑ` (`σ_ε²` included, linearly, with noise),
with any nuisance fixed or maximised jointly, satisfy `Δₙ⁻¹(ϑ̂ − ϑ₀) = Γₙ⁻¹Zₙ(η₀) + o_P(1)` under every `ξ`.

* `maternNoisy_reml_53x`: `noisy_reml_lin_paper_53x` for the Matérn family with noise, every hypothesis
  discharged on every prop:nlorders design (`ScoreC2`, `ass:infoeps` via `maternNoisyLocal_infoEps_53x`,
  `ass:identeps` in the paper's direction and coordinates via `maternNoisy_Pe_hkl_52v`): the noise branch is not
  vacuous.
* **`prop_reml_paper_53x`**: the bundle (clause → declaration map in its docstring).

No `sorry`, no `axiom`.
-/

set_option autoImplicit false

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton Metric Set
open MLEJets.MeanE ProbabilityTheory NoisyScaleR52v

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

variable {d : ℕ} (s : ℝ) (hs : (d : ℝ) < s) (hd4 : (d : ℝ) < 4)

/-- **`prop:reml` with measurement error for the Matérn family, every hypothesis discharged** (non-vacuity of
`noisy_reml_lin_paper_53x`): on every prop:nlorders design (in particular the cube grid), for every compact convex
`Θ ⊆ B(0,1)` with `τ₀ = 0` interior, `R > 0`, compact `S ⊂ (0,∞)` with `σ₀²` interior, and every regressors /
contrasts. -/
theorem maternNoisy_reml_53x {R : ℝ} (hR : 0 < R) {Θ : Set (Fin 1 → ℝ)} (hΘc : IsCompact Θ) (hΘcv : Convex ℝ Θ)
    (hΘU : Θ ⊆ (maternNoisyLocal_52v s hs hd4).U) (hΘ : Θ ∈ 𝓝 (maternNoisyLocal_52v s hs hd4).θ0)
    {K : ℕ → ℕ} {x : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)} {σ0sq : ℝ} (hσ : 0 < σ0sq) (hd : 1 ≤ d)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hQ : P1ScoreFamily.QuasiUnifK2 D K x)
    (hK : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop)
    {Sσ : Set ℝ} (hSc : IsCompact Sσ) (hSpos : Sσ ⊆ Ioi 0) (hS0 : Sσ ∈ 𝓝 σ0sq)
    {r₀ : ℕ} {k : ℕ → ℕ} (X : ∀ n, Matrix (Fin (K n)) (Fin r₀) ℝ) (hX : ∀ n, Function.Injective (X n).mulVec)
    (Ac : ∀ n, Matrix (Fin (K n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = K n) :
    type_of% (noisy_reml_lin_paper_53x (maternNoisyLocal_52v s hs hd4) hR hΘc hΘcv hΘU hΘ K x σ0sq hσ
      (maternNoisyLocal_scoreC2_52v s hs hd4) hd (fun j => by show 2 * (0 : ℝ) ≤ d; simp) hK
      (maternNoisyLocal_infoEps_53x s hs hd4 hd hσ hD K x hQ hK).1 hD hQ.1 hSc hSpos hS0
      (maternNoisy_Pe_hkl_52v s hs hd4 hR hΘc hΘcv hΘU hΘ hσ hd hD hQ hK hSc hSpos) X hX Ac hspan hk) :=
  noisy_reml_lin_paper_53x (maternNoisyLocal_52v s hs hd4) hR hΘc hΘcv hΘU hΘ K x σ0sq hσ
    (maternNoisyLocal_scoreC2_52v s hs hd4) hd (fun j => by show 2 * (0 : ℝ) ≤ d; simp) hK
    (maternNoisyLocal_infoEps_53x s hs hd4 hd hσ hD K x hQ hK).1 hD hQ.1 hSc hSpos hS0
    (maternNoisy_Pe_hkl_52v s hs hd4 hR hΘc hΘcv hΘU hΘ hσ hd hD hQ hK hSc hSpos) X hX Ac hspan hk

end

/-- ** bundle, `prop:reml`** (supp/remlbvm.tex l.32–36). Clause → declaration:
* no noise (`thm:main1`(b) + `ass:ident`), the paper's family `P1ScoreLocal'` with `ScoreC2`, REML and profile ML,
  nuisance fixed at `η* ∈ H` or maximised over `H`, every `ξ`: expansion `cor_reml_paper_F2`, limit law
  `cor_reml_law_paper_51t`;
* with noise (`thm:part2`(b) + `ass:identeps`), the paper's family `P1ScoreLocal'` with `ScoreC2` (R1), `ass:identeps`
  in the paper's direction `KL(P_ϑ ‖ P₀)` and linear coordinates (R2), the estimator in the paper's coordinates
  `Δₙ⁻¹(ϑ̂ − ϑ₀)`, `σ̂_ε²` linear (R3), `S` any compact subset of `(0,∞)` with `σ₀²` interior, REML and profile ML,
  nuisance fixed at any `η* ∈ H` (`η₀` with `H = {η₀}`) or maximised over `H`, every `ξ`, expansion and limit law:
  `noisy_reml_lin_paper_53x` (log-to-linear transfer `convP_lin_reml_53x`, `noisyLinH_noise_53p`; `ass:infoeps` jet
  part stated for the paper's family, `P1ScoreLocal'.JetInfoLower_53x`, implied by `InfoEps_53x`);
* non-vacuity: `maternNoisy_reml_53x` (all noise-branch hypotheses discharged for the Matérn family on every
  prop:nlorders design; with `noisy_hyps_witness_matern_52v`, `cube_quasiUnifK2_52v`). -/
theorem prop_reml_paper_53x :
    (type_of% @cor_reml_paper_F2) ∧ (type_of% @cor_reml_law_paper_51t) ∧
    (type_of% @noisy_reml_lin_paper_53x) ∧ (type_of% @convP_lin_reml_53x) ∧
    (type_of% @noisyLinH_noise_53p) ∧ (type_of% @maternNoisy_reml_53x) ∧
    (type_of% @noisy_hyps_witness_matern_52v) :=
  ⟨@cor_reml_paper_F2, @cor_reml_law_paper_51t, @noisy_reml_lin_paper_53x, @convP_lin_reml_53x,
    @noisyLinH_noise_53p, @maternNoisy_reml_53x, @noisy_hyps_witness_matern_52v⟩

end MLEJets.Bridge
