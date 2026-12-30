import MLEJets.GaussianPartA
import AsymptoticStats.GaussianCoordinates

/-!
# Part (c) of the likelihood theorem for Gaussian experiments

Bridge between the Gaussian results of `AsymptoticStats` and the fields `LikThm.c1`, `LikThm.c2`, `LikThm.c4` of the
skeleton `MLEJets.Skeleton.Tools` (the fields `a` and `c3` are in `MLEJets.GaussianPartA`).

## General lemmas (namespace `AsymptoticStats`, now in `AsymptoticStats.GaussianCoordinates`)

* `AsymptoticStats.ConvP.comp_of_map`: `ConvP (Pₙ ∘ gₙ⁻¹) X → ConvP P (X ∘ g)` for a.e.-measurable `gₙ` (outer
  measure inequality `P(g⁻¹ s) ≤ (P ∘ g⁻¹)(s)`; no measurability of `X`);
* `AsymptoticStats.convP_map_iff`: the equivalence, when each `Xₙ` is measurable;
* `AsymptoticStats.convP_map_measurableEquiv_iff`: the equivalence for arbitrary `Xₙ` when each `gₙ` is a measurable
  equivalence;
* `AsymptoticStats.euclideanMEquiv`: an invertible matrix as a measurable equivalence of `EuclideanSpace`;
* `AsymptoticStats.quadForm_toEuclideanCLM`: `quadForm A (B y) = quadForm (Bᵀ A B) y`;
* `AsymptoticStats.tendsto_gInfo_sub`: `gInfo D' - gInfo D → 0` entrywise if `tr((D'ₐ - Dₐ)²) → 0` and `tr(Dₐ²) ≤ C`;
* `AsymptoticStats.convP_norm_half_quadForm_sub`: `‖(½(zᵀMₙₐz - cₙₐ))ₐ‖ = o_P(1)` under `N(0,I)` if `tr(Mₙₐ²) → 0`
  and `cₙₐ - tr Mₙₐ → 0`.

## Gaussian experiments at a general base point

* `IsGaussianExperAt X η W E D`: at `(ϑ₀,η)`, with an invertible matrix `Wₙ`, `P_{u,η} = Wₙ N(0, I + E n u)`,
  `L = gLogLik E ∘ Wₙ⁻¹`, `Z = gScore D ∘ Wₙ⁻¹`, `Γ = gInfo D`;
* `IsGaussianExper.isGaussianExperAt`: a whitened Gaussian experiment is Gaussian at `η₀` with `W = 1`;
* `IsGaussianExperAt.lanAt`: `LANAt X η` under (H1)–(H3) for `E`, `D`;
* `IsGaussianExperAt.pb_eq`: `Pb X η n = N(0, Wₙ Wₙᵀ)`;
* `IsGaussianExperAt.mutContig`: `MutContig (Pb X X.η₀) (Pb X η)` if `‖WₙWₙᵀ - 1‖ ≤ ½` and `tr((WₙWₙᵀ - 1)²) ≤ C`
  eventually;
* `IsGaussianExperAt.score_sub_eq`: `Zₙ(η) - Zₙ(η₀) = ½(zᵀ(W⁻ᵀD'W⁻¹ - D)z - (tr D' - tr D))` coordinatewise.

## The fields of `LikThm` (premise `HypC X R η` unused)

* `likThm_c1_of_gaussian`: `Γₙ(η) - Γₙ(η₀) → 0` entrywise, if `Γₙ(η) = gInfo D'` with `tr((D'ₐ - Dₐ)²) → 0`;
* `likThm_c2_of_gaussian`: `‖Zₙ(η) - Zₙ(η₀)‖ = o_P(1)` under `P₀`, if `Zₙ(η) - Zₙ(η₀) = ½(zᵀMₙₐz - cₙₐ)` with
  `tr(Mₙₐ²) → 0`, `cₙₐ - tr Mₙₐ → 0`;
* `likThm_c1_of_gaussianAt`, `likThm_c2_of_gaussianAt`: the same with the information and score at `η` given by
  `IsGaussianExperAt X η W E' D'` (so `Mₙₐ = W⁻ᵀD'ₐW⁻¹ - Dₐ`, `cₙₐ = tr D'ₐ - tr Dₐ`);
* `c4_of_gaussianAt_of_contig`: `LANAt X η ∧ ‖Zₙ(η) - Zₙ(η₀)‖ = o_P(1)` under `P_{ϑ₀,η}` from (H1)–(H3) at `η`, the
  `o_P(1)` under `P₀` and contiguity;
* `likThm_c4_of_gaussian`: `LANAt X η ∧ ‖Zₙ(η) - Zₙ(η₀)‖ = o_P(1)` under `P_{ϑ₀,η}`, with all conditions explicit
  matrix conditions on `W`, `E'`, `D'`, `D`.
-/

open MeasureTheory Filter Topology Matrix ProbabilityTheory GaussianLean
open scoped Matrix.Norms.L2Operator


namespace GaussianLean.Skeleton.LK

open AsymptoticStats

variable {m : ℕ → ℕ} {q : ℕ} {N : Type*}

/-- An experiment on `ℝ^{m n}` is **Gaussian at the base point `(ϑ₀, η)`** with whitening matrices `W`, perturbations
`E` and derivative matrices `D`: `Wₙ` is invertible, `P_{u,η} = Wₙ(N(0, I + E n u))` (image of the law under
`y ↦ Wₙ y`), `L_{u,η} = gLogLik E n u ∘ Wₙ⁻¹`, `Zₙ(η) = gScore D n ∘ Wₙ⁻¹`, `Γₙ(η) = gInfo D n`, `E n 0 = 0`, and
`E n u`, `D n a` symmetric.

Convention: `L_{u,η} = gLogLik E n u ∘ Wₙ⁻¹` forces `L_{0,η} = 0`, i.e. the log-likelihood is taken relative to `P_{0,η}`,
whereas the skeleton's `X.L n u η` is `log dP_{u,η}/dP₀` (relative to the truth). To apply this structure to the skeleton,
rebase: use `X.L n u η - X.L n 0 η`. `LANAt` only involves `L(u) - L(0)`, so it is unchanged by rebasing. -/
structure IsGaussianExperAt (X : Exper (fun n => EuclideanSpace ℝ (Fin (m n))) q N) (η : N)
    (W : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ)
    (E : ∀ n, (Fin q → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ)
    (D : ∀ n, Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ) : Prop where
  /-- the whitening matrices are invertible -/
  W_det : ∀ n, IsUnit (W n).det
  /-- the law at `u` is `Wₙ(N(0, I + E n u))` -/
  P_eq : ∀ n u, X.P n u η = (multivariateGaussian 0 (1 + E n u)).map (toEuclideanCLM (𝕜 := ℝ) (W n))
  /-- the log-likelihood ratio is `gLogLik E ∘ Wₙ⁻¹` -/
  L_eq : ∀ n u, X.L n u η = fun y => gLogLik E n u (toEuclideanCLM (𝕜 := ℝ) (W n)⁻¹ y)
  /-- the score is `gScore D ∘ Wₙ⁻¹` -/
  Z_eq : ∀ n, X.Z n η = fun y => gScore D n (toEuclideanCLM (𝕜 := ℝ) (W n)⁻¹ y)
  /-- the information is `gInfo D` -/
  Γ_eq : ∀ n, X.Γ n η = gInfo D n
  /-- no perturbation at `u = 0` -/
  E_zero : ∀ n, E n 0 = 0
  /-- the perturbations are symmetric -/
  E_symm : ∀ n u, (E n u)ᵀ = E n u
  /-- the derivative matrices are symmetric -/
  D_symm : ∀ n a, (D n a)ᵀ = D n a

/-- A whitened Gaussian experiment (`IsGaussianExper`) is Gaussian at `η₀` with `Wₙ = 1`. -/
theorem IsGaussianExper.isGaussianExperAt {X : Exper (fun n => EuclideanSpace ℝ (Fin (m n))) q N}
    {E : ∀ n, (Fin q → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ} {D : ∀ n, Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ}
    (hX : IsGaussianExper X E D) : IsGaussianExperAt X X.η₀ (fun _ => 1) E D where
  W_det n := by simp
  P_eq n u := by
    rw [hX.P_eq, map_one]
    exact Measure.map_id.symm
  L_eq n u := by
    rw [hX.L_eq, inv_one, map_one]; rfl
  Z_eq n := by
    rw [hX.Z_eq, inv_one, map_one]; rfl
  Γ_eq := hX.Γ_eq
  E_zero := hX.E_zero
  E_symm := hX.E_symm
  D_symm := hX.D_symm

namespace IsGaussianExperAt

variable {X : Exper (fun n => EuclideanSpace ℝ (Fin (m n))) q N} {η : N} {W : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ}
  {E : ∀ n, (Fin q → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ} {D : ∀ n, Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ}

/-- The base law at `η` is the image of `N(0, I)` under `Wₙ` (as a measurable equivalence). -/
lemma pb_eq_map (hX : IsGaussianExperAt X η W E D) :
    Pb X η = fun n => (multivariateGaussian 0 1).map (euclideanMEquiv (W n) (hX.W_det n)) := by
  funext n
  simp [Pb, hX.P_eq, hX.E_zero]

/-- The base law at `η` is `N(0, Wₙ Wₙᵀ)`. -/
lemma pb_eq (hX : IsGaussianExperAt X η W E D) :
    Pb X η = fun n => multivariateGaussian 0 (W n * (W n)ᵀ) := by
  funext n
  simp only [Pb, hX.P_eq, hX.E_zero, add_zero]
  rw [map_multivariateGaussian _ _ PosSemidef.one, Matrix.mul_one]

/-- **LAN at a general base point** for a Gaussian experiment, under (H1) `‖E n uₙ‖ → 0`, (H2) `tr(Rₙ²) → 0` for
bounded `uₙ`, (H3) `tr(D_a²) ≤ C` (change of coordinates `y = Wₙ z` and `convP_gLogLik_sub`). -/
theorem lanAt (hX : IsGaussianExperAt X η W E D)
    (h1 : ∀ u : ℕ → Fin q → ℝ, (∃ T, ∀ n, ‖u n‖ ≤ T) → Tendsto (fun n => ‖E n (u n)‖) atTop (𝓝 0))
    (h2 : ∀ u : ℕ → Fin q → ℝ, (∃ T, ∀ n, ‖u n‖ ≤ T) →
      Tendsto (fun n => (gRem E D n (u n) * gRem E D n (u n)).trace) atTop (𝓝 0))
    (hC : ∃ C, ∀ n a, (D n a * D n a).trace ≤ C) : LANAt X η := by
  intro u hu
  rw [hX.pb_eq_map]
  refine (convP_map_measurableEquiv_iff (P := fun _ => multivariateGaussian 0 1)
    (fun n => euclideanMEquiv (W n) (hX.W_det n))).2 ?_
  have key := convP_gLogLik_sub hX.D_symm hX.E_symm hu (h1 u hu) (h2 u hu) hC
  refine key.of_abs_le fun n z => le_of_eq ?_
  have hz : toEuclideanCLM (𝕜 := ℝ) (W n)⁻¹ (toEuclideanCLM (𝕜 := ℝ) (W n) z) = z :=
    (euclideanMEquiv (W n) (hX.W_det n)).symm_apply_apply z
  simp only [coe_euclideanMEquiv, hX.L_eq, hX.Z_eq, hX.Γ_eq, hz, gLogLik_zero hX.E_zero, sub_zero, quad]

/-- **Mutual contiguity** of `P_{ϑ₀,η}` with the whitened base law `N(0, I)`: if `Fₙ = WₙWₙᵀ - 1` satisfies
`‖Fₙ‖ ≤ ½` and `tr(Fₙ²) ≤ C` eventually, and the base law at `η₀` is `N(0, I)`, then `MutContig (Pb X X.η₀) (Pb X η)`. -/
theorem mutContig (hX : IsGaussianExperAt X η W E D) (h0 : Pb X X.η₀ = fun _ => multivariateGaussian 0 1)
    (hnorm : ∀ᶠ n in atTop, ‖W n * (W n)ᵀ - 1‖ ≤ 1 / 2) {C : ℝ}
    (htr : ∀ᶠ n in atTop, ((W n * (W n)ᵀ - 1) * (W n * (W n)ᵀ - 1)).trace ≤ C) :
    MutContig (Pb X X.η₀) (Pb X η) := by
  have hF : ∀ n, (W n * (W n)ᵀ - 1).IsHermitian := fun n =>
    isHermitian_of_transpose_eq (by simp [Matrix.transpose_sub, Matrix.transpose_mul])
  have h := mutContig_multivariateGaussian_one_add (fun n => W n * (W n)ᵀ - 1) hF hnorm htr
  have e : ∀ n, 1 + (W n * (W n)ᵀ - 1) = W n * (W n)ᵀ := fun n => add_sub_cancel _ _
  simp only [e] at h
  rw [h0, hX.pb_eq]
  exact h

/-- **Difference of scores.** If `X` is whitened Gaussian at `η₀` (score `gScore D`) and Gaussian at `η` with
whitening `W` and derivative matrices `D'`, then coordinatewise
`Zₙ(η)(z)ₐ - Zₙ(η₀)(z)ₐ = ½(zᵀ(W⁻ᵀD'ₐW⁻¹ - Dₐ)z - (tr D'ₐ - tr Dₐ))`. -/
lemma score_sub_eq {E₀ : ∀ n, (Fin q → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ}
    {D₀ : ∀ n, Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ} (h0 : IsGaussianExper X E₀ D₀)
    (hX : IsGaussianExperAt X η W E D) (n : ℕ) (z : EuclideanSpace ℝ (Fin (m n))) (a : Fin q) :
    X.Z n η z a - X.Z n X.η₀ z a =
      (quadForm (((W n)⁻¹)ᵀ * D n a * (W n)⁻¹ - D₀ n a) z - ((D n a).trace - (D₀ n a).trace)) / 2 := by
  rw [hX.Z_eq, h0.Z_eq]
  simp only [gScore, quadForm_toEuclideanCLM, quadForm_sub']
  ring

end IsGaussianExperAt

/-! ### The fields `c1`, `c2`, `c4` of `LikThm` -/

section Fields

variable [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ}

/-- **`LikThm.c1` for Gaussian experiments** (continuity of the information): if `X` is whitened Gaussian at `η₀` with
derivative matrices `D` (`tr(Dₐ²) ≤ C`), the information at `η` is `gInfo D'` with `D'` symmetric and
`tr((D'ₐ - Dₐ)²) → 0`, then for any representation `R`,
`HypC X R η → ∀ i j, Γₙ(η)ᵢⱼ - Γₙ(η₀)ᵢⱼ → 0` (the premise is unused). -/
theorem likThm_c1_of_gaussian {X : Exper (fun n => EuclideanSpace ℝ (Fin (m n))) q N}
    {E : ∀ n, (Fin q → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ} {D : ∀ n, Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ}
    (hX : IsGaussianExper X E D) (η : N) (D' : ∀ n, Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ)
    (hΓ : ∀ n, X.Γ n η = gInfo D' n) (hD' : ∀ n a, (D' n a)ᵀ = D' n a)
    (hΔ : ∀ a, Tendsto (fun n => ((D' n a - D n a) * (D' n a - D n a)).trace) atTop (𝓝 0))
    (hC : ∃ C, ∀ n a, (D n a * D n a).trace ≤ C) (R : Rep q N d) :
    HypC X R η → ∀ i j, Tendsto (fun n => X.Γ n η i j - X.Γ n X.η₀ i j) atTop (𝓝 0) := by
  intro _ i j
  simp only [hΓ, hX.Γ_eq]
  exact tendsto_gInfo_sub hX.D_symm hD' hΔ hC i j

/-- **`LikThm.c2` for Gaussian experiments** (continuity of the score under `P₀`): if `X` is whitened Gaussian at `η₀`
and, coordinatewise, `Zₙ(η)(z)ₐ - Zₙ(η₀)(z)ₐ = ½(zᵀMₙₐz - cₙₐ)` with `Mₙₐ` symmetric, `tr(Mₙₐ²) → 0` and
`cₙₐ - tr Mₙₐ → 0`, then for any representation `R`, `HypC X R η → ‖Zₙ(η) - Zₙ(η₀)‖ = o_P(1)` under `Pb X X.η₀`
(the premise is unused). -/
theorem likThm_c2_of_gaussian {X : Exper (fun n => EuclideanSpace ℝ (Fin (m n))) q N}
    {E : ∀ n, (Fin q → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ} {D : ∀ n, Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ}
    (hX : IsGaussianExper X E D) (η : N) (M : ∀ n, Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ) (c : ℕ → Fin q → ℝ)
    (hZ : ∀ n z a, X.Z n η z a - X.Z n X.η₀ z a = (quadForm (M n a) z - c n a) / 2)
    (hM : ∀ n a, (M n a)ᵀ = M n a) (htr : ∀ a, Tendsto (fun n => (M n a * M n a).trace) atTop (𝓝 0))
    (hc : ∀ a, Tendsto (fun n => c n a - (M n a).trace) atTop (𝓝 0)) (R : Rep q N d) :
    HypC X R η → ConvP (Pb X X.η₀) (fun n ω => ‖X.Z n η ω - X.Z n X.η₀ ω‖) := by
  intro _
  rw [hX.pb_eq]
  have h := convP_norm_half_quadForm_sub hM htr hc
  refine AsymptoticStats.ConvP.of_abs_le h fun n z => le_of_eq ?_
  congr 2
  funext a
  rw [Pi.sub_apply, hZ]

omit [NormedAddCommGroup N] [NormedSpace ℝ N] in
/-- **`LikThm.c4` for Gaussian experiments**, abstract form: if `X` is Gaussian at `η` (whitening `W`, perturbations
`E'`, derivative matrices `D'`) with (H1)–(H3) for `E'`, `D'`, and `‖Zₙ(η) - Zₙ(η₀)‖ = o_P(1)` under `P₀` and
`P_{ϑ₀,η} ◁ P₀`, then `LANAt X η ∧ ‖Zₙ(η) - Zₙ(η₀)‖ = o_P(1)` under `P_{ϑ₀,η}`. -/
theorem c4_of_gaussianAt_of_contig {X : Exper (fun n => EuclideanSpace ℝ (Fin (m n))) q N} {η : N}
    {W : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ}
    {E' : ∀ n, (Fin q → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ} {D' : ∀ n, Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ}
    (hY : IsGaussianExperAt X η W E' D')
    (h1 : ∀ u : ℕ → Fin q → ℝ, (∃ T, ∀ n, ‖u n‖ ≤ T) → Tendsto (fun n => ‖E' n (u n)‖) atTop (𝓝 0))
    (h2 : ∀ u : ℕ → Fin q → ℝ, (∃ T, ∀ n, ‖u n‖ ≤ T) →
      Tendsto (fun n => (gRem E' D' n (u n) * gRem E' D' n (u n)).trace) atTop (𝓝 0))
    (hC : ∃ C, ∀ n a, (D' n a * D' n a).trace ≤ C)
    (hZ : ConvP (Pb X X.η₀) (fun n ω => ‖X.Z n η ω - X.Z n X.η₀ ω‖)) (hc : Contig (Pb X X.η₀) (Pb X η)) :
    LANAt X η ∧ ConvP (Pb X η) (fun n ω => ‖X.Z n η ω - X.Z n X.η₀ ω‖) :=
  ⟨hY.lanAt h1 h2 hC, hZ.of_contig hc⟩

/-- **`LikThm.c4` for Gaussian experiments**: if `X` is whitened Gaussian at `η₀` (`IsGaussianExper X E D`) and Gaussian
at `η` (`IsGaussianExperAt X η W E' D'`) with
* (H1)–(H3) for `E'`, `D'`;
* the c3 condition on `Fₙ = WₙWₙᵀ - 1`: `‖Fₙ‖ ≤ ½`, `tr(Fₙ²) ≤ C` eventually;
* the score condition on `Mₙₐ = W⁻ᵀD'ₐW⁻¹ - Dₐ`: `tr(Mₙₐ²) → 0` and `tr D'ₐ - tr(W⁻ᵀD'ₐW⁻¹) → 0`;

then for any representation `R`, `HypC X R η → LANAt X η ∧ ‖Zₙ(η) - Zₙ(η₀)‖ = o_P(1)` under `Pb X η` (the premise is
unused). -/
theorem likThm_c4_of_gaussian {X : Exper (fun n => EuclideanSpace ℝ (Fin (m n))) q N}
    {E : ∀ n, (Fin q → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ} {D : ∀ n, Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ}
    (hX : IsGaussianExper X E D) {η : N} {W : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ}
    {E' : ∀ n, (Fin q → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ} {D' : ∀ n, Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ}
    (hY : IsGaussianExperAt X η W E' D')
    (h1 : ∀ u : ℕ → Fin q → ℝ, (∃ T, ∀ n, ‖u n‖ ≤ T) → Tendsto (fun n => ‖E' n (u n)‖) atTop (𝓝 0))
    (h2 : ∀ u : ℕ → Fin q → ℝ, (∃ T, ∀ n, ‖u n‖ ≤ T) →
      Tendsto (fun n => (gRem E' D' n (u n) * gRem E' D' n (u n)).trace) atTop (𝓝 0))
    (hC : ∃ C, ∀ n a, (D' n a * D' n a).trace ≤ C)
    (hnorm : ∀ᶠ n in atTop, ‖W n * (W n)ᵀ - 1‖ ≤ 1 / 2) {C' : ℝ}
    (htrF : ∀ᶠ n in atTop, ((W n * (W n)ᵀ - 1) * (W n * (W n)ᵀ - 1)).trace ≤ C')
    (htrM : ∀ a, Tendsto (fun n => ((((W n)⁻¹)ᵀ * D' n a * (W n)⁻¹ - D n a) *
      (((W n)⁻¹)ᵀ * D' n a * (W n)⁻¹ - D n a)).trace) atTop (𝓝 0))
    (hshift : ∀ a, Tendsto (fun n => (D' n a).trace - (((W n)⁻¹)ᵀ * D' n a * (W n)⁻¹).trace) atTop (𝓝 0))
    (R : Rep q N d) :
    HypC X R η → LANAt X η ∧ ConvP (Pb X η) (fun n ω => ‖X.Z n η ω - X.Z n X.η₀ ω‖) := by
  intro hH
  have hMs : ∀ n a, (((W n)⁻¹)ᵀ * D' n a * (W n)⁻¹ - D n a)ᵀ = ((W n)⁻¹)ᵀ * D' n a * (W n)⁻¹ - D n a :=
    fun n a => by
      rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        hY.D_symm, hX.D_symm, Matrix.mul_assoc]
  have hc : ∀ a, Tendsto (fun n => ((D' n a).trace - (D n a).trace) -
      (((W n)⁻¹)ᵀ * D' n a * (W n)⁻¹ - D n a).trace) atTop (𝓝 0) := fun a =>
    (hshift a).congr fun n => by rw [trace_sub]; ring
  have hZ := likThm_c2_of_gaussian hX η (fun n a => ((W n)⁻¹)ᵀ * D' n a * (W n)⁻¹ - D n a)
    (fun n a => (D' n a).trace - (D n a).trace) (hY.score_sub_eq hX) hMs htrM hc R hH
  exact c4_of_gaussianAt_of_contig hY h1 h2 hC hZ (hY.mutContig hX.pb_eq hnorm htrF).1

/-- **`LikThm.c1` for a Gaussian experiment at `η`**: with `IsGaussianExperAt X η W E' D'`, the condition is
`tr((D'ₐ - Dₐ)²) → 0` (with `tr(Dₐ²) ≤ C`). -/
theorem likThm_c1_of_gaussianAt {X : Exper (fun n => EuclideanSpace ℝ (Fin (m n))) q N}
    {E : ∀ n, (Fin q → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ} {D : ∀ n, Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ}
    (hX : IsGaussianExper X E D) {η : N} {W : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ}
    {E' : ∀ n, (Fin q → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ} {D' : ∀ n, Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ}
    (hY : IsGaussianExperAt X η W E' D')
    (hΔ : ∀ a, Tendsto (fun n => ((D' n a - D n a) * (D' n a - D n a)).trace) atTop (𝓝 0))
    (hC : ∃ C, ∀ n a, (D n a * D n a).trace ≤ C) (R : Rep q N d) :
    HypC X R η → ∀ i j, Tendsto (fun n => X.Γ n η i j - X.Γ n X.η₀ i j) atTop (𝓝 0) :=
  likThm_c1_of_gaussian hX η D' hY.Γ_eq hY.D_symm hΔ hC R

/-- **`LikThm.c2` for a Gaussian experiment at `η`**: with `IsGaussianExperAt X η W E' D'` and `Mₙₐ = W⁻ᵀD'ₐW⁻¹ - Dₐ`,
the conditions are `tr(Mₙₐ²) → 0` and `tr D'ₐ - tr(W⁻ᵀD'ₐW⁻¹) → 0`. -/
theorem likThm_c2_of_gaussianAt {X : Exper (fun n => EuclideanSpace ℝ (Fin (m n))) q N}
    {E : ∀ n, (Fin q → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ} {D : ∀ n, Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ}
    (hX : IsGaussianExper X E D) {η : N} {W : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ}
    {E' : ∀ n, (Fin q → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ} {D' : ∀ n, Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ}
    (hY : IsGaussianExperAt X η W E' D')
    (htrM : ∀ a, Tendsto (fun n => ((((W n)⁻¹)ᵀ * D' n a * (W n)⁻¹ - D n a) *
      (((W n)⁻¹)ᵀ * D' n a * (W n)⁻¹ - D n a)).trace) atTop (𝓝 0))
    (hshift : ∀ a, Tendsto (fun n => (D' n a).trace - (((W n)⁻¹)ᵀ * D' n a * (W n)⁻¹).trace) atTop (𝓝 0))
    (R : Rep q N d) :
    HypC X R η → ConvP (Pb X X.η₀) (fun n ω => ‖X.Z n η ω - X.Z n X.η₀ ω‖) := by
  have hMs : ∀ n a, (((W n)⁻¹)ᵀ * D' n a * (W n)⁻¹ - D n a)ᵀ = ((W n)⁻¹)ᵀ * D' n a * (W n)⁻¹ - D n a :=
    fun n a => by
      rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        hY.D_symm, hX.D_symm, Matrix.mul_assoc]
  have hc : ∀ a, Tendsto (fun n => ((D' n a).trace - (D n a).trace) -
      (((W n)⁻¹)ᵀ * D' n a * (W n)⁻¹ - D n a).trace) atTop (𝓝 0) := fun a =>
    (hshift a).congr fun n => by rw [trace_sub]; ring
  exact likThm_c2_of_gaussian hX η (fun n a => ((W n)⁻¹)ᵀ * D' n a * (W n)⁻¹ - D n a)
    (fun n a => (D' n a).trace - (D n a).trace) (hY.score_sub_eq hX) hMs htrM hc R

end Fields

end GaussianLean.Skeleton.LK
