import MLEJets.GaussianPartC5
import AsymptoticStats.ContiguityEigen
import AsymptoticStats.TraceFrobenius

/-!
# Part (c) for Gaussian experiments under a spectral condition, and a `W`-invariant `c1`

`MLEJets.GaussianPartC` proves the contiguity `IsGaussianExperAt.mutContig` (and hence `likThm_c4_of_gaussian`,
`likThm_c5_of_gaussian`) under `‖WₙWₙᵀ - I‖ ≤ ½` (spectral norm). The paper's hypotheses only give a two-sided spectral
bound on `Sₙ = WₙWₙᵀ` together with a bounded Hilbert–Schmidt norm of `Sₙ - I`; this file replaces the operator-norm
smallness by that spectral condition, written as a quadratic-form bound
`c₁ xᵀx ≤ xᵀ(WₙWₙᵀ)x (= ‖Wₙᵀx‖²) ≤ C₁ xᵀx` for all `x` (i.e. every eigenvalue of `WₙWₙᵀ` lies in `[c₁, C₁]`).

## What `IsGaussianExperAt X η W E' D'` imposes

With `S = WWᵀ` (dropping `n`): the law at `(u, η)` is `N(0, W(I + E'(u))Wᵀ)`, so the base law is `Pb X η = N(0, S)`; the
score is `Zₙ(η)(y)ₐ = ½(yᵀW⁻ᵀD'ₐW⁻¹y - tr D'ₐ)` and the information is `Γₙ(η)ₐᵦ = ½tr(D'ₐD'ᵦ)`. The structure does
**not** tie `D'` to `E'` (that link is made by the LAN hypotheses (H1)–(H2) of `IsGaussianExperAt.lanAt`, which say that
`D'ₐ` is the derivative of `E'` at `0`), and it does not determine `W` from the law: only `S = WWᵀ` is determined by
`Pb X η`, and `W` may be replaced by `WO` with `O` orthogonal (then `E' ↦ OᵀE'O`, `D' ↦ OᵀD'O`). The quantities
`S = WWᵀ` and `Bₐ = WD'ₐWᵀ` (the derivative of the covariance `W(I + E'(u))Wᵀ` in the direction `uₐ`, in the
coordinates of the observation) are invariant under `W ↦ WO`, and
`tr(D'ₐD'ᵦ) = tr(S⁻¹BₐS⁻¹Bᵦ) = tr((S⁻¹Bₐ)(S⁻¹Bᵦ))`, `S⁻¹Bₐ = W⁻ᵀD'ₐWᵀ` being similar to `D'ₐ`.

## Main results

* `AsymptoticStats.abs_trace_mul_le_sqrt_trace_transpose_mul`: `|tr(XY)| ≤ √tr(XᵀX) √tr(YᵀY)` (Frobenius
  Cauchy–Schwarz, no symmetry);
* `AsymptoticStats.tendsto_trace_mul_sub_of_frobenius`: `tr((Aₐ - Dₐ)ᵀ(Aₐ - Dₐ)) → 0` and `tr(DₐᵀDₐ) ≤ C` give
  `tr(AₐAᵦ) - tr(DₐDᵦ) → 0` (for non-symmetric `Aₐ`);
* `IsGaussianExperAt.mutContig_of_eigen`: `MutContig (Pb X X.η₀) (Pb X η)` if eventually
  `c₁ xᵀx ≤ xᵀWWᵀx ≤ C₁ xᵀx` (`c₁ > 0`) and `tr((WWᵀ - I)²) ≤ C'`;
* `likThm_c4_of_gaussian_eigen`: `likThm_c4_of_gaussian` with the hypothesis `‖WWᵀ - I‖ ≤ ½` replaced by the spectral
  condition;
* `likThm_c5_of_gaussian_eigen`: `likThm_c5_of_gaussian` with the same replacement at both nuisance values;
* `trace_mul_eq_of_whitening`: `tr(D'ₐD'ᵦ) = tr((S⁻¹Bₐ)(S⁻¹Bᵦ))` for `S = WWᵀ`, `Bₐ = WD'ₐWᵀ`;
* `likThm_c1_of_gaussian_inv_trace`: `c1` from `tr((S⁻¹Bₐ)(S⁻¹Bᵦ)) - tr(DₐDᵦ) → 0` (exact invariant reformulation);
* `likThm_c1_of_gaussian_inv` (**`W`-invariant `c1`**): `c1` from `tr((S⁻¹Bₐ - Dₐ)ᵀ(S⁻¹Bₐ - Dₐ)) → 0` and
  `tr(Dₐ²) ≤ C`, where `S = WWᵀ`, `Bₐ = WD'ₐWᵀ` (invariant under `W ↦ WO`). In the paper's setting `S = I + E`,
  `S⁻¹B - D = S⁻¹(B - D) - S⁻¹ED`, so the condition follows from `‖B - D‖_HS → 0`, `‖E‖_HS ≤ C`, `‖D‖_op → 0` and the
  spectral lower bound on `S`.
-/

open MeasureTheory Filter Topology Matrix ProbabilityTheory GaussianLean
open scoped Matrix.Norms.L2Operator


namespace GaussianLean.Skeleton.LK

open AsymptoticStats

variable {m : ℕ → ℕ} {q : ℕ} {N : Type*}

/-! ### Contiguity under the spectral condition -/

namespace IsGaussianExperAt

variable {X : Exper (fun n => EuclideanSpace ℝ (Fin (m n))) q N} {η : N} {W : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ}
  {E : ∀ n, (Fin q → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ} {D : ∀ n, Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ}

/-- **Mutual contiguity under a spectral condition.** If the base law at `η₀` is `N(0, I)` and, eventually, the
spectrum of `Sₙ = WₙWₙᵀ` lies in `[c₁, C₁]` (`c₁ > 0`), in the form `c₁ xᵀx ≤ xᵀSₙx ≤ C₁ xᵀx` for all `x`, and
`tr((Sₙ - I)²) ≤ C'`, then `MutContig (Pb X X.η₀) (Pb X η)` (`mutContig_multivariateGaussian_of_quad`). -/
theorem mutContig_of_eigen (hX : IsGaussianExperAt X η W E D) (h0 : Pb X X.η₀ = fun _ => multivariateGaussian 0 1)
    {c₁ C₁ : ℝ} (hc₁ : 0 < c₁)
    (hspec : ∀ᶠ n in atTop, ∀ x : Fin (m n) → ℝ,
      c₁ * (x ⬝ᵥ x) ≤ x ⬝ᵥ ((W n * (W n)ᵀ) *ᵥ x) ∧ x ⬝ᵥ ((W n * (W n)ᵀ) *ᵥ x) ≤ C₁ * (x ⬝ᵥ x))
    {C' : ℝ} (htr : ∀ᶠ n in atTop, ((W n * (W n)ᵀ - 1) * (W n * (W n)ᵀ - 1)).trace ≤ C') :
    MutContig (Pb X X.η₀) (Pb X η) := by
  have hS : ∀ n, (W n * (W n)ᵀ)ᵀ = W n * (W n)ᵀ := fun n => by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  have h := mutContig_multivariateGaussian_of_quad (fun n => W n * (W n)ᵀ) hS hc₁ hspec htr
  rw [h0, hX.pb_eq]
  exact h

end IsGaussianExperAt

/-! ### The fields `c4`, `c5` under the spectral condition -/

section Fields

variable [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ}

/-- **`LikThm.c4` for Gaussian experiments under the spectral condition**: if `X` is whitened Gaussian at `η₀`
(`IsGaussianExper X E D`) and Gaussian at `η` (`IsGaussianExperAt X η W E' D'`) with
* (H1)–(H3) for `E'`, `D'`;
* the spectral c3 condition on `Sₙ = WₙWₙᵀ`: eventually `c₁ xᵀx ≤ xᵀSₙx ≤ C₁ xᵀx` for all `x` (`c₁ > 0`) and
  `tr((Sₙ - I)²) ≤ C'`;
* the score condition on `Mₙₐ = W⁻ᵀD'ₐW⁻¹ - Dₐ`: `tr(Mₙₐ²) → 0` and `tr D'ₐ - tr(W⁻ᵀD'ₐW⁻¹) → 0`;

then for any representation `R`, `HypC X R η → LANAt X η ∧ ‖Zₙ(η) - Zₙ(η₀)‖ = o_P(1)` under `Pb X η` (the premise is
unused). -/
theorem likThm_c4_of_gaussian_eigen {X : Exper (fun n => EuclideanSpace ℝ (Fin (m n))) q N}
    {E : ∀ n, (Fin q → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ} {D : ∀ n, Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ}
    (hX : IsGaussianExper X E D) {η : N} {W : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ}
    {E' : ∀ n, (Fin q → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ} {D' : ∀ n, Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ}
    (hY : IsGaussianExperAt X η W E' D')
    (h1 : ∀ u : ℕ → Fin q → ℝ, (∃ T, ∀ n, ‖u n‖ ≤ T) → Tendsto (fun n => ‖E' n (u n)‖) atTop (𝓝 0))
    (h2 : ∀ u : ℕ → Fin q → ℝ, (∃ T, ∀ n, ‖u n‖ ≤ T) →
      Tendsto (fun n => (gRem E' D' n (u n) * gRem E' D' n (u n)).trace) atTop (𝓝 0))
    (hC : ∃ C, ∀ n a, (D' n a * D' n a).trace ≤ C)
    {c₁ C₁ : ℝ} (hc₁ : 0 < c₁)
    (hspec : ∀ᶠ n in atTop, ∀ x : Fin (m n) → ℝ,
      c₁ * (x ⬝ᵥ x) ≤ x ⬝ᵥ ((W n * (W n)ᵀ) *ᵥ x) ∧ x ⬝ᵥ ((W n * (W n)ᵀ) *ᵥ x) ≤ C₁ * (x ⬝ᵥ x))
    {C' : ℝ} (htrF : ∀ᶠ n in atTop, ((W n * (W n)ᵀ - 1) * (W n * (W n)ᵀ - 1)).trace ≤ C')
    (htrM : ∀ a, Tendsto (fun n => ((((W n)⁻¹)ᵀ * D' n a * (W n)⁻¹ - D n a) *
      (((W n)⁻¹)ᵀ * D' n a * (W n)⁻¹ - D n a)).trace) atTop (𝓝 0))
    (hshift : ∀ a, Tendsto (fun n => (D' n a).trace - (((W n)⁻¹)ᵀ * D' n a * (W n)⁻¹).trace) atTop (𝓝 0))
    (R : Rep q N d) :
    HypC X R η → LANAt X η ∧ ConvP (Pb X η) (fun n ω => ‖X.Z n η ω - X.Z n X.η₀ ω‖) := by
  intro hH
  have hZ := likThm_c2_of_gaussianAt hX hY htrM hshift R hH
  exact c4_of_gaussianAt_of_contig hY h1 h2 hC hZ (hY.mutContig_of_eigen hX.pb_eq hc₁ hspec htrF).1

/-- **`LikThm.c5` for Gaussian experiments under the spectral condition (first conjunct)**: as
`likThm_c5_of_gaussian`, with the contiguity conditions `‖WWᵀ - I‖ ≤ ½` at `ηs` and at `η` replaced by the spectral
conditions of `IsGaussianExperAt.mutContig_of_eigen` (eventually `c xᵀx ≤ xᵀWWᵀx ≤ C xᵀx`, `c > 0`, and
`tr((WWᵀ - I)²)` bounded), together with the score conditions of `likThm_c2_of_gaussianAt` at both points. Then for any
representation `R`, `HypC X R ηs → HypC X R η → ∀ T, ExpandsUnder X T ηs ηs → ExpandsUnder X T η η` (the bound on
`Γₙ(η₀)⁻¹` comes from (F4) in `HypC X R ηs`). -/
theorem likThm_c5_of_gaussian_eigen {X : Exper (fun n => EuclideanSpace ℝ (Fin (m n))) q N}
    {E : ∀ n, (Fin q → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ} {D : ∀ n, Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ}
    (hX : IsGaussianExper X E D)
    {ηs : N} {Ws : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ}
    {Es : ∀ n, (Fin q → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ} {Ds : ∀ n, Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ}
    (hYs : IsGaussianExperAt X ηs Ws Es Ds) {cs Cs : ℝ} (hcs : 0 < cs)
    (hspecs : ∀ᶠ n in atTop, ∀ x : Fin (m n) → ℝ,
      cs * (x ⬝ᵥ x) ≤ x ⬝ᵥ ((Ws n * (Ws n)ᵀ) *ᵥ x) ∧ x ⬝ᵥ ((Ws n * (Ws n)ᵀ) *ᵥ x) ≤ Cs * (x ⬝ᵥ x))
    {Cs' : ℝ} (htrFs : ∀ᶠ n in atTop, ((Ws n * (Ws n)ᵀ - 1) * (Ws n * (Ws n)ᵀ - 1)).trace ≤ Cs')
    (htrMs : ∀ a, Tendsto (fun n => ((((Ws n)⁻¹)ᵀ * Ds n a * (Ws n)⁻¹ - D n a) *
      (((Ws n)⁻¹)ᵀ * Ds n a * (Ws n)⁻¹ - D n a)).trace) atTop (𝓝 0))
    (hshifts : ∀ a, Tendsto (fun n => (Ds n a).trace - (((Ws n)⁻¹)ᵀ * Ds n a * (Ws n)⁻¹).trace) atTop (𝓝 0))
    {η : N} {W : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ}
    {E' : ∀ n, (Fin q → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ} {D' : ∀ n, Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ}
    (hY : IsGaussianExperAt X η W E' D') {c₁ C₁ : ℝ} (hc₁ : 0 < c₁)
    (hspec : ∀ᶠ n in atTop, ∀ x : Fin (m n) → ℝ,
      c₁ * (x ⬝ᵥ x) ≤ x ⬝ᵥ ((W n * (W n)ᵀ) *ᵥ x) ∧ x ⬝ᵥ ((W n * (W n)ᵀ) *ᵥ x) ≤ C₁ * (x ⬝ᵥ x))
    {C' : ℝ} (htrF : ∀ᶠ n in atTop, ((W n * (W n)ᵀ - 1) * (W n * (W n)ᵀ - 1)).trace ≤ C')
    (htrM : ∀ a, Tendsto (fun n => ((((W n)⁻¹)ᵀ * D' n a * (W n)⁻¹ - D n a) *
      (((W n)⁻¹)ᵀ * D' n a * (W n)⁻¹ - D n a)).trace) atTop (𝓝 0))
    (hshift : ∀ a, Tendsto (fun n => (D' n a).trace - (((W n)⁻¹)ᵀ * D' n a * (W n)⁻¹).trace) atTop (𝓝 0))
    (R : Rep q N d) :
    HypC X R ηs → HypC X R η → ∀ T : ∀ n, EuclideanSpace ℝ (Fin (m n)) → Fin q → ℝ,
      ExpandsUnder X T ηs ηs → ExpandsUnder X T η η := by
  intro hHs hH T
  have hΓ : EigBdd (fun n => X.Γ n X.η₀) := hHs.1.2.2.1.1
  have hcs' := hYs.mutContig_of_eigen hX.pb_eq hcs hspecs htrFs
  have hc := hY.mutContig_of_eigen hX.pb_eq hc₁ hspec htrF
  have hZs := likThm_c2_of_gaussianAt hX hYs htrMs hshifts R hHs
  have hZ := likThm_c2_of_gaussianAt hX hY htrM hshift R hH
  exact expandsUnder_transfer_of_c4 (AsymptoticStats.ConvP.of_contig hZs hcs'.1)
    (AsymptoticStats.ConvP.of_contig hZ hc.1) hcs'.2 hc.1 hΓ T

/-! ### A `W`-invariant form of `c1` -/

omit [NormedAddCommGroup N] [NormedSpace ℝ N] in
/-- **Information in invariant form.** If `W` is invertible, `S = WWᵀ` and `Bₐ = WD'ₐWᵀ`, then
`tr(D'ₐD'ᵦ) = tr((S⁻¹Bₐ)(S⁻¹Bᵦ))` (`S⁻¹Bₐ = W⁻ᵀD'ₐWᵀ` is similar to `D'ₐ`). Both `S` and `Bₐ` are unchanged under
`W ↦ WO`, `D' ↦ OᵀD'O` for orthogonal `O`. -/
lemma trace_mul_eq_of_whitening {k : ℕ} {W Da Db Ba Bb S : Matrix (Fin k) (Fin k) ℝ} (hW : IsUnit W.det)
    (hS : W * Wᵀ = S) (ha : W * Da * Wᵀ = Ba) (hb : W * Db * Wᵀ = Bb) :
    (Da * Db).trace = (S⁻¹ * Ba * (S⁻¹ * Bb)).trace := by
  -- `S⁻¹ Ba = W⁻ᵀ Da Wᵀ`
  have hSi : S⁻¹ = (W⁻¹)ᵀ * W⁻¹ := by
    rw [← hS, Matrix.mul_inv_rev, transpose_nonsing_inv]
  have key : ∀ {Dx Bx : Matrix (Fin k) (Fin k) ℝ}, W * Dx * Wᵀ = Bx → S⁻¹ * Bx = (W⁻¹)ᵀ * Dx * Wᵀ := by
    intro Dx Bx h
    rw [← h, hSi]
    calc (W⁻¹)ᵀ * W⁻¹ * (W * Dx * Wᵀ) = (W⁻¹)ᵀ * (W⁻¹ * W) * Dx * Wᵀ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [nonsing_inv_mul _ hW, Matrix.mul_one]
  have hWW : Wᵀ * (W⁻¹)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, nonsing_inv_mul _ hW, Matrix.transpose_one]
  have e : (W⁻¹)ᵀ * Da * Wᵀ * ((W⁻¹)ᵀ * Db * Wᵀ) = (W⁻¹)ᵀ * (Da * Db * Wᵀ) := by
    calc _ = (W⁻¹)ᵀ * Da * (Wᵀ * (W⁻¹)ᵀ) * Db * Wᵀ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hWW, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [key ha, key hb, e, Matrix.trace_mul_comm ((W⁻¹)ᵀ)]
  simp only [Matrix.mul_assoc]
  rw [hWW, Matrix.mul_one]

/-- **`LikThm.c1`, invariant trace form**: if `X` is whitened Gaussian at `η₀` (`IsGaussianExper X E D`) and Gaussian
at `η` (`IsGaussianExperAt X η W E' D'`), `Sₙ = WₙWₙᵀ`, `Bₙₐ = WₙD'ₙₐWₙᵀ`, and
`tr((S⁻¹Bₐ)(S⁻¹Bᵦ)) - tr(DₐDᵦ) → 0` for all `a`, `b`, then for any representation `R`,
`HypC X R η → ∀ i j, Γₙ(η)ᵢⱼ - Γₙ(η₀)ᵢⱼ → 0` (the premise is unused; the hypothesis is an exact reformulation of the
conclusion in terms of the `W`-invariant quantities `S`, `B`). -/
theorem likThm_c1_of_gaussian_inv_trace {X : Exper (fun n => EuclideanSpace ℝ (Fin (m n))) q N}
    {E : ∀ n, (Fin q → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ} {D : ∀ n, Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ}
    (hX : IsGaussianExper X E D) {η : N} {W : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ}
    {E' : ∀ n, (Fin q → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ} {D' : ∀ n, Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ}
    (hY : IsGaussianExperAt X η W E' D') (S : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ)
    (B : ∀ n, Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ) (hS : ∀ n, W n * (W n)ᵀ = S n)
    (hB : ∀ n a, W n * D' n a * (W n)ᵀ = B n a)
    (htr : ∀ a b, Tendsto (fun n => ((S n)⁻¹ * B n a * ((S n)⁻¹ * B n b)).trace - (D n a * D n b).trace)
      atTop (𝓝 0))
    (R : Rep q N d) :
    HypC X R η → ∀ i j, Tendsto (fun n => X.Γ n η i j - X.Γ n X.η₀ i j) atTop (𝓝 0) := by
  intro _ i j
  have h := (htr i j).div_const 2
  rw [zero_div] at h
  refine h.congr fun n => ?_
  rw [hY.Γ_eq, hX.Γ_eq, gInfo_apply, gInfo_apply,
    trace_mul_eq_of_whitening (hY.W_det n) (hS n) (hB n i) (hB n j)]
  ring

/-- **`W`-invariant `LikThm.c1`**: if `X` is whitened Gaussian at `η₀` (`IsGaussianExper X E D`, `tr(Dₐ²) ≤ C`) and
Gaussian at `η` (`IsGaussianExperAt X η W E' D'`), and with the `W`-invariant quantities `Sₙ = WₙWₙᵀ` (covariance of
`Pb X η`) and `Bₙₐ = WₙD'ₙₐWₙᵀ` (covariance derivative),
`tr((S⁻¹Bₐ - Dₐ)ᵀ(S⁻¹Bₐ - Dₐ)) → 0` for every `a` (Frobenius distance; `S⁻¹Bₐ` need not be symmetric), then for any
representation `R`, `HypC X R η → ∀ i j, Γₙ(η)ᵢⱼ - Γₙ(η₀)ᵢⱼ → 0` (the premise is unused). -/
theorem likThm_c1_of_gaussian_inv {X : Exper (fun n => EuclideanSpace ℝ (Fin (m n))) q N}
    {E : ∀ n, (Fin q → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ} {D : ∀ n, Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ}
    (hX : IsGaussianExper X E D) {η : N} {W : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ}
    {E' : ∀ n, (Fin q → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ} {D' : ∀ n, Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ}
    (hY : IsGaussianExperAt X η W E' D') (S : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ)
    (B : ∀ n, Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ) (hS : ∀ n, W n * (W n)ᵀ = S n)
    (hB : ∀ n a, W n * D' n a * (W n)ᵀ = B n a)
    (hΔ : ∀ a, Tendsto (fun n => (((S n)⁻¹ * B n a - D n a)ᵀ * ((S n)⁻¹ * B n a - D n a)).trace) atTop (𝓝 0))
    (hC : ∃ C, ∀ n a, (D n a * D n a).trace ≤ C) (R : Rep q N d) :
    HypC X R η → ∀ i j, Tendsto (fun n => X.Γ n η i j - X.Γ n X.η₀ i j) atTop (𝓝 0) := by
  have hC' : ∃ C, ∀ n a, ((D n a)ᵀ * D n a).trace ≤ C := by
    obtain ⟨C, hC⟩ := hC
    exact ⟨C, fun n a => by rw [hX.D_symm]; exact hC n a⟩
  exact likThm_c1_of_gaussian_inv_trace hX hY S B hS hB
    (fun a b => tendsto_trace_mul_sub_of_frobenius (A := fun n a => (S n)⁻¹ * B n a) hΔ hC' a b) R

end Fields

end GaussianLean.Skeleton.LK
