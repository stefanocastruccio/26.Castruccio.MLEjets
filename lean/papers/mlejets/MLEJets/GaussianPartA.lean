import MLEJets.Skeleton.Tools
import AsymptoticStats.GaussianLAN
import AsymptoticStats.Contiguity

/-!
# Part (a) of the likelihood theorem for Gaussian experiments

Bridge between the whitened Gaussian experiment of `AsymptoticStats.GaussianLAN` and the skeleton interface
`MLEJets.Skeleton.Tools` (`Exper`, `LANAt`, `ScoreMoments`, `ScoreCLT`, `LikThm`).

An experiment `X : Exper (fun n => EuclideanSpace ℝ (Fin (m n))) q N` is *Gaussian* (`IsGaussianExper X E D`) if at the
true nuisance `η₀` the law at `u` is `N(0, I + E n u)` with `E n 0 = 0`, the log-likelihood is `gLogLik E n u`, the score
is `gScore D n` and the information is `gInfo D n`, with `E n u`, `D n a` symmetric.

## Main results

* `IsGaussianExper.lanAt`: under (H1) `‖E n uₙ‖ → 0`, (H2) `tr(Rₙ²) → 0` for bounded `uₙ`, (H3) `tr(D_a²) ≤ C`,
  `LANAt X X.η₀`;
* `IsGaussianExper.scoreMoments`: `ScoreMoments X` (no further hypotheses);
* `IsGaussianExper.scoreCLT`: `ScoreCLT X` under (H3) and `‖D n a‖ → 0`;
* `IsGaussianExper.partA`, `likThm_a_of_gaussian`: the conclusion `LANAt X X.η₀ ∧ ScoreMoments X ∧ ScoreCLT X` of the
  field `LikThm.a`, under (H1)–(H3) and `‖D n a‖ → 0` (for `likThm_a_of_gaussian`: also under the unused premise
  `Local X R`, for any representation `R`).

* `likThm_c3_of_gaussian`: the conclusion `MutContig (Pb X η₀) (Pb X η)` of the field `LikThm.c3`, when the base law at
  `η` is `N(0, I + Fₙ)` in the whitened coordinates of `η₀` with `‖Fₙ‖ ≤ ½` and `tr(Fₙ²)` bounded eventually.

The skeleton's `ConvP` is verbatim `AsymptoticStats.ConvP`, so results transfer definitionally.
Matrix norms are spectral norms (`Matrix.Norms.L2Operator`).
-/

namespace GaussianLean.Skeleton.LK

open MeasureTheory Filter Topology Matrix ProbabilityTheory AsymptoticStats
open scoped Matrix.Norms.L2Operator

variable {m : ℕ → ℕ} {q : ℕ} {N : Type*}

/-- The skeleton's `ConvP` is the same as `AsymptoticStats.ConvP`. -/
lemma convP_iff_asymptoticStats {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
    (X : ∀ n, Ω n → ℝ) : ConvP P X ↔ AsymptoticStats.ConvP P X := Iff.rfl

/-- An experiment on `ℝ^{m n}` is a **whitened Gaussian experiment** with perturbations `E` and derivative matrices `D`
(at the true nuisance `η₀`): `P_{u,η₀} = N(0, I + E n u)`, `E n 0 = 0`, `L = gLogLik E`, `Z = gScore D`, `Γ = gInfo D`,
and `E n u`, `D n a` symmetric. -/
structure IsGaussianExper (X : Exper (fun n => EuclideanSpace ℝ (Fin (m n))) q N)
    (E : ∀ n, (Fin q → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ)
    (D : ∀ n, Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ) : Prop where
  /-- the law at `u` is `N(0, I + E n u)` -/
  P_eq : ∀ n u, X.P n u X.η₀ = multivariateGaussian 0 (1 + E n u)
  /-- the log-likelihood ratio is `gLogLik E` -/
  L_eq : ∀ n u, X.L n u X.η₀ = gLogLik E n u
  /-- the score is `gScore D` -/
  Z_eq : ∀ n, X.Z n X.η₀ = gScore D n
  /-- the information is `gInfo D` -/
  Γ_eq : ∀ n, X.Γ n X.η₀ = gInfo D n
  /-- no perturbation at `u = 0` -/
  E_zero : ∀ n, E n 0 = 0
  /-- the perturbations are symmetric -/
  E_symm : ∀ n u, (E n u)ᵀ = E n u
  /-- the derivative matrices are symmetric -/
  D_symm : ∀ n a, (D n a)ᵀ = D n a

namespace IsGaussianExper

variable {X : Exper (fun n => EuclideanSpace ℝ (Fin (m n))) q N}
  {E : ∀ n, (Fin q → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ} {D : ∀ n, Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ}

/-- The base law of a Gaussian experiment is `N(0, I)`. -/
lemma pb_eq (hX : IsGaussianExper X E D) : Pb X X.η₀ = fun _ => multivariateGaussian 0 1 := by
  funext n
  simp [Pb, hX.P_eq, hX.E_zero]

/-- **LAN** for a Gaussian experiment under (H1)–(H3). -/
theorem lanAt (hX : IsGaussianExper X E D)
    (h1 : ∀ u : ℕ → Fin q → ℝ, (∃ T, ∀ n, ‖u n‖ ≤ T) → Tendsto (fun n => ‖E n (u n)‖) atTop (𝓝 0))
    (h2 : ∀ u : ℕ → Fin q → ℝ, (∃ T, ∀ n, ‖u n‖ ≤ T) →
      Tendsto (fun n => (gRem E D n (u n) * gRem E D n (u n)).trace) atTop (𝓝 0))
    (hC : ∃ C, ∀ n a, (D n a * D n a).trace ≤ C) : LANAt X X.η₀ := by
  intro u hu
  rw [hX.pb_eq]
  simp only [hX.L_eq, hX.Z_eq, hX.Γ_eq, gLogLik_zero hX.E_zero, sub_zero, quad]
  exact convP_gLogLik_sub hX.D_symm hX.E_symm hu (h1 u hu) (h2 u hu) hC

/-- **Exact score moments** for a Gaussian experiment. -/
theorem scoreMoments (hX : IsGaussianExper X E D) : ScoreMoments X := by
  intro n a b
  rw [hX.pb_eq, hX.Z_eq, hX.Γ_eq]
  exact ⟨integral_gScore D hX.D_symm n a, integral_gScore_mul D hX.D_symm n a b⟩

/-- **Score CLT** (characteristic-function form, bounded `tₙ`) for a Gaussian experiment, under (H3) and
`‖D n a‖ → 0`. -/
theorem scoreCLT (hX : IsGaussianExper X E D) (hC : ∃ C, ∀ n a, (D n a * D n a).trace ≤ C)
    (hnorm : ∀ a, Tendsto (fun n => ‖D n a‖) atTop (𝓝 0)) : ScoreCLT X := by
  intro t ht
  rw [hX.pb_eq]
  simp only [hX.Z_eq, hX.Γ_eq, quad]
  exact tendsto_norm_integral_exp_gScore D hX.D_symm hnorm hC ht

/-- **Part (a)** for a Gaussian experiment under (H1)–(H3) and `‖D n a‖ → 0`:
`LANAt X X.η₀ ∧ ScoreMoments X ∧ ScoreCLT X`. -/
theorem partA (hX : IsGaussianExper X E D)
    (h1 : ∀ u : ℕ → Fin q → ℝ, (∃ T, ∀ n, ‖u n‖ ≤ T) → Tendsto (fun n => ‖E n (u n)‖) atTop (𝓝 0))
    (h2 : ∀ u : ℕ → Fin q → ℝ, (∃ T, ∀ n, ‖u n‖ ≤ T) →
      Tendsto (fun n => (gRem E D n (u n) * gRem E D n (u n)).trace) atTop (𝓝 0))
    (hC : ∃ C, ∀ n a, (D n a * D n a).trace ≤ C)
    (hnorm : ∀ a, Tendsto (fun n => ‖D n a‖) atTop (𝓝 0)) :
    LANAt X X.η₀ ∧ ScoreMoments X ∧ ScoreCLT X :=
  ⟨hX.lanAt h1 h2 hC, hX.scoreMoments, hX.scoreCLT hC hnorm⟩

end IsGaussianExper

/-- **`LikThm.a` holds for Gaussian experiments**: if `X` is a whitened Gaussian experiment satisfying (H1)–(H3) and
`‖D n a‖ → 0`, then for any representation `R`, `Local X R → LANAt X X.η₀ ∧ ScoreMoments X ∧ ScoreCLT X` (the premise
`Local X R` is not used). -/
theorem likThm_a_of_gaussian {d : ℕ} {X : Exper (fun n => EuclideanSpace ℝ (Fin (m n))) q N}
    {E : ∀ n, (Fin q → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ} {D : ∀ n, Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ}
    (hX : IsGaussianExper X E D)
    (h1 : ∀ u : ℕ → Fin q → ℝ, (∃ T, ∀ n, ‖u n‖ ≤ T) → Tendsto (fun n => ‖E n (u n)‖) atTop (𝓝 0))
    (h2 : ∀ u : ℕ → Fin q → ℝ, (∃ T, ∀ n, ‖u n‖ ≤ T) →
      Tendsto (fun n => (gRem E D n (u n) * gRem E D n (u n)).trace) atTop (𝓝 0))
    (hC : ∃ C, ∀ n a, (D n a * D n a).trace ≤ C)
    (hnorm : ∀ a, Tendsto (fun n => ‖D n a‖) atTop (𝓝 0)) (R : Rep q N d) :
    Local X R → LANAt X X.η₀ ∧ ScoreMoments X ∧ ScoreCLT X :=
  fun _ => hX.partA h1 h2 hC hnorm

/-- **`LikThm.c3` for Gaussian experiments** (mutual contiguity of `P_{ϑ₀,η}` and `P₀`): if, in the whitened coordinates of
`η₀`, the base law at `η` is `N(0, I + Fₙ)` with `Fₙ` symmetric, `‖Fₙ‖_op ≤ ½` and `tr(Fₙ²) ≤ C` eventually, then
`MutContig (Pb X X.η₀) (Pb X η)`. (Via the KL criterion `AsymptoticStats.mutContig_multivariateGaussian_one_add`.) The
skeleton's `Contig` is verbatim `AsymptoticStats.Contig`. -/
theorem likThm_c3_of_gaussian {X : Exper (fun n => EuclideanSpace ℝ (Fin (m n))) q N}
    {E : ∀ n, (Fin q → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ} {D : ∀ n, Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ}
    (hX : IsGaussianExper X E D) (η : N) (F : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ)
    (hP : ∀ n, X.P n 0 η = multivariateGaussian 0 (1 + F n)) (hF : ∀ n, (F n).IsHermitian)
    (hnorm : ∀ᶠ n in atTop, ‖F n‖ ≤ 1 / 2) {C : ℝ} (htr : ∀ᶠ n in atTop, (F n * F n).trace ≤ C) :
    MutContig (Pb X X.η₀) (Pb X η) := by
  have h := mutContig_multivariateGaussian_one_add F hF hnorm htr
  rw [hX.pb_eq]
  have hη : Pb X η = fun n => multivariateGaussian 0 (1 + F n) := by funext n; simp [Pb, hP]
  rw [hη]
  exact h

end GaussianLean.Skeleton.LK
