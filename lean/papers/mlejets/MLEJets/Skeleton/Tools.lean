import Mathlib
import GaussianLean.Elementary.LogCosh
import AsymptoticStats.Efficiency

/-!
# Skeleton of the tools (supplement `tool_*.tex`): conditional verification (class 2)

This file sets up a small abstract framework for the likelihood theory of the supplement
(`sec:toollik`, `sec:toolfar`, `sec:toolkl`, `sec:tooltrace`, `sec:tooltest`) and proves, from explicitly named
hypotheses, the statements whose proofs are logical or arithmetical combinations of deeper facts.

## Design

* **Probability limits** (`ConvP`, `BddP`, `BddBelowP`, `Contig`, `MutContig`) are *faithful* definitions on sequences of
  measure spaces `Ω n` (outer probabilities, as in the paper: "probabilities of events involving maximizers are outer
  probabilities"). Elementary facts about them are proved (class 1).
* **The experiment** `Exper` is the sequence of laws `P_{u,η}` in local coordinates `u = Δ⁻¹(ϑ - ϑ₀)`, with the
  log-likelihood ratio `L n u η = log dP_{u,η}/dP₀`, the normalized score `Z n η` and the normalized information
  `Γ n η` (all as in `sec:lk-setting`).
* **The representation-level hypotheses** (F1)–(F5), (E), (N), (K), (B) of `sec:lk-hyp` are built from a structure `Rep`
  of *pointwise* predicates and quantities (the operator-theoretic content at one `(n,u,η)`, which needs the Hilbert space
  `L²(f₀)` and the projection `Π`, is opaque); all quantifiers over `n`, `u`, `η`, the sets `𝒰ₙ`, `Uₙ`, `H`, `H₁`, and the
  uniformity of the constants are explicit and faithful, as are (F4)'s envelope integrals and (F5), stated with the
  measure `μ` itself. This is what lets Lean check that each application supplies each hypothesis *on the right set*.
* **The deep conclusions** of `thm:lk-main` and `thm:lk-field` are named hypotheses: fields of the `Prop`-structures
  `LikThm`, `LikThmMeanBvM` (`MLEJets.Skeleton.LikThm`), `LikThmMeanCentred`, `FieldThm`, each a precise implication "hypotheses on these sets ⇒
  conclusion". Conclusions that cannot be stated faithfully without much more theory (convergence of experiments, the
  field on `D`) are opaque predicates of `Opq`, used only as black boxes; the one-step estimator is the concrete
  `oneStepEst`.
* **Bernstein–von Mises** (`thm:lk-main`(f)) is concrete; it and the structures `LikThm`, `LikThmMeanBvM` that use it
  (and `cor_lk_near`) are in `MLEJets.Skeleton.LikThm`, which imports this file and `AsymptoticStats.BvM`.
* **The Hájek–Le Cam conclusions** (`thm:lk-main`(a) minimax/convolution, (c5) attainment) are concrete: `LamAt E η`
  is `AsymptoticStats.LocalMinimaxConv` and `AttainsAt E T η` is `AsymptoticStats.AttainsBound`
  (`AsymptoticStats.Efficiency`) for the local experiments at `(ϑ₀,η)` along every subsequence on which `Γₙ(η)`
  converges to a positive definite limit.

Nothing here uses `sorry` or `axiom`.
-/

namespace GaussianLean.Skeleton.LK

open MeasureTheory Filter Topology Set Matrix

set_option linter.unusedSectionVars false
set_option linter.deprecated false

/-! ## Probability limits on sequences of spaces (faithful definitions, class 1 lemmas) -/

section ProbLimits

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]

/-- `Xₙ = o_P(1)` under `Pₙ` (outer probability): `Pₙ(|Xₙ| ≥ ε) → 0` for every `ε > 0`. -/
def ConvP (P : ∀ n, Measure (Ω n)) (X : ∀ n, Ω n → ℝ) : Prop :=
  ∀ ε > (0 : ℝ), Tendsto (fun n => P n {ω | ε ≤ |X n ω|}) atTop (𝓝 0)

/-- `Xₙ = O_P(1)` under `Pₙ`. -/
def BddP (P : ∀ n, Measure (Ω n)) (X : ∀ n, Ω n → ℝ) : Prop :=
  ∀ ε > (0 : ENNReal), ∃ M : ℝ, ∀ᶠ n in atTop, P n {ω | M < |X n ω|} ≤ ε

/-- `Xₙ` is bounded below in probability under `Pₙ`. -/
def BddBelowP (P : ∀ n, Measure (Ω n)) (X : ∀ n, Ω n → ℝ) : Prop :=
  ∀ ε > (0 : ENNReal), ∃ M : ℝ, ∀ᶠ n in atTop, P n {ω | X n ω < -M} ≤ ε

/-- `Q ◁ P`: `Qₙ` is contiguous with respect to `Pₙ` (for all sets, i.e. outer measures). -/
def Contig (P Q : ∀ n, Measure (Ω n)) : Prop :=
  ∀ A : ∀ n, Set (Ω n), Tendsto (fun n => P n (A n)) atTop (𝓝 0) → Tendsto (fun n => Q n (A n)) atTop (𝓝 0)

/-- Mutual contiguity. -/
def MutContig (P Q : ∀ n, Measure (Ω n)) : Prop := Contig P Q ∧ Contig Q P

lemma tendsto_zero_of_le' {a b : ℕ → ENNReal} (hb : Tendsto b atTop (𝓝 0)) (h : ∀ᶠ n in atTop, a n ≤ b n) :
    Tendsto a atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb (Eventually.of_forall fun _ => bot_le) h

lemma ConvP.of_contig {P Q : ∀ n, Measure (Ω n)} {X : ∀ n, Ω n → ℝ} (h : ConvP P X) (hc : Contig P Q) :
    ConvP Q X := fun ε hε => hc _ (h ε hε)

lemma Contig.trans {P Q R : ∀ n, Measure (Ω n)} (h1 : Contig P Q) (h2 : Contig Q R) : Contig P R :=
  fun A hA => h2 A (h1 A hA)

lemma MutContig.symm {P Q : ∀ n, Measure (Ω n)} (h : MutContig P Q) : MutContig Q P := ⟨h.2, h.1⟩

lemma MutContig.trans {P Q R : ∀ n, Measure (Ω n)} (h1 : MutContig P Q) (h2 : MutContig Q R) :
    MutContig P R := ⟨h1.1.trans h2.1, h2.2.trans h1.2⟩

/-- `|Y| ≤ |X| + |W|` with `X, W = o_P(1)` gives `Y = o_P(1)` (union bound, outer measure). -/
lemma ConvP.of_le {P : ∀ n, Measure (Ω n)} {X Y W : ∀ n, Ω n → ℝ} (hX : ConvP P X) (hW : ConvP P W)
    (h : ∀ n ω, |Y n ω| ≤ |X n ω| + |W n ω|) : ConvP P Y := by
  intro ε hε
  have h2 : (0 : ℝ) < ε / 2 := by linarith
  have hs : Tendsto (fun n => P n {ω | ε / 2 ≤ |X n ω|} + P n {ω | ε / 2 ≤ |W n ω|}) atTop (𝓝 0) := by
    simpa using (hX _ h2).add (hW _ h2)
  refine tendsto_zero_of_le' hs (Eventually.of_forall fun n => ?_)
  refine (measure_mono ?_).trans (measure_union_le _ _)
  intro ω hω
  simp only [mem_setOf_eq, mem_union] at hω ⊢
  by_contra hc
  push Not at hc
  have := h n ω
  linarith [hc.1, hc.2]

/-- If `Y = X` outside events of vanishing probability and `X = o_P(1)`, then `Y = o_P(1)`. -/
lemma ConvP.of_eq_off {P : ∀ n, Measure (Ω n)} {X Y : ∀ n, Ω n → ℝ} (hX : ConvP P X) (A : ∀ n, Set (Ω n))
    (hA : Tendsto (fun n => P n (A n)) atTop (𝓝 0)) (h : ∀ n ω, ω ∉ A n → Y n ω = X n ω) : ConvP P Y := by
  intro ε hε
  have hs : Tendsto (fun n => P n {ω | ε ≤ |X n ω|} + P n (A n)) atTop (𝓝 0) := by
    simpa using (hX _ hε).add hA
  refine tendsto_zero_of_le' hs (Eventually.of_forall fun n => ?_)
  refine (measure_mono ?_).trans (measure_union_le _ _)
  intro ω hω
  by_cases hωA : ω ∈ A n
  · exact Or.inr hωA
  · left; simp only [mem_setOf_eq] at hω ⊢; rwa [← h n ω hωA]

end ProbLimits

/-! ## A scalar inequality used in the far region -/

/-- `|min{x²,1} - min{y²,1}| ≤ 2|x - y|` (used in `prop:far` and after `cor:far`). Class 1. -/
lemma abs_min_sq_one_sub_le (x y : ℝ) : |min (x ^ 2) 1 - min (y ^ 2) 1| ≤ 2 * |x - y| := by
  rcases le_total (x ^ 2) 1 with hx | hx <;> rcases le_total (y ^ 2) 1 with hy | hy
  · rw [min_eq_left hx, min_eq_left hy]
    have hx' : |x| ≤ 1 := by nlinarith [sq_abs x, abs_nonneg x]
    have hy' : |y| ≤ 1 := by nlinarith [sq_abs y, abs_nonneg y]
    rw [show x ^ 2 - y ^ 2 = (x - y) * (x + y) by ring, abs_mul]
    have : |x + y| ≤ 2 := (abs_add_le x y).trans (by linarith)
    nlinarith [abs_nonneg (x - y)]
  · rw [min_eq_left hx, min_eq_right hy]
    have hx' : |x| ≤ 1 := by nlinarith [sq_abs x, abs_nonneg x]
    have hy' : 1 ≤ |y| := by nlinarith [sq_abs y, abs_nonneg y]
    rw [abs_of_nonpos (by linarith)]
    have h1 : 1 - x ^ 2 ≤ 2 * (1 - |x|) := by nlinarith [sq_abs x, abs_nonneg x]
    have h2 : |y| - |x| ≤ |x - y| := by
      have := abs_sub_abs_le_abs_sub y x; rw [abs_sub_comm] at this; linarith
    linarith
  · rw [min_eq_right hx, min_eq_left hy]
    have hy' : |y| ≤ 1 := by nlinarith [sq_abs y, abs_nonneg y]
    have hx' : 1 ≤ |x| := by nlinarith [sq_abs x, abs_nonneg x]
    rw [abs_of_nonneg (by linarith)]
    have h1 : 1 - y ^ 2 ≤ 2 * (1 - |y|) := by nlinarith [sq_abs y, abs_nonneg y]
    have h2 : |x| - |y| ≤ |x - y| := abs_sub_abs_le_abs_sub x y
    linarith
  · rw [min_eq_right hx, min_eq_right hy]; simp

/-! ## The abstract experiment and the hypotheses of `sec:lk-hyp` -/

section Framework

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {q : ℕ} {N : Type*}
  [NormedAddCommGroup N] [NormedSpace ℝ N]

/-- The sequence of experiments of `sec:lk-setting`, in local coordinates `u = Δ⁻¹(ϑ - ϑ₀)` for a fixed diagonal
norming `Δ = Δₙ`: `P n u η = P_{u,η}`, `L n u η = log(dP_{u,η}/dP₀)` (a version), `Z n η = Zₙ(η)` the normalized score at
`(ϑ₀,η)`, `Γ n η = Γₙ(η) = Δ Iₙ(η) Δ`, and, away from the base point, the normalized score field
`sc n u η = Δ∇_ϑℓₙ(ϑ₀ + Δu, η)` and the normalized information field `I n u η = Δ Iₙ(ϑ₀ + Δu, η) Δ` (used by the
one-step estimator, `thm:lk-main`(b)). The truth is `(u,η) = (0,η₀)`. -/
structure Exper (Ω : ℕ → Type*) [∀ n, MeasurableSpace (Ω n)] (q : ℕ) (N : Type*) where
  P : ∀ n, (Fin q → ℝ) → N → Measure (Ω n)
  η₀ : N
  L : ∀ n, (Fin q → ℝ) → N → Ω n → ℝ
  Z : ∀ n, N → Ω n → (Fin q → ℝ)
  Γ : ℕ → N → Matrix (Fin q) (Fin q) ℝ
  /-- normalized score field `scₙ(u,η) = Δ∇_ϑℓₙ(ϑ₀ + Δu, η)` -/
  sc : ∀ n, (Fin q → ℝ) → N → Ω n → (Fin q → ℝ)
  /-- normalized information field `Iₙ(u,η) = Δ Iₙ(ϑ₀ + Δu, η) Δ` -/
  I : ℕ → (Fin q → ℝ) → N → Matrix (Fin q) (Fin q) ℝ

/-- Representation-level data at the base point `p₀` (Section `sec:tr-rep`, `sec:lk-setting`). The operator-theoretic
statements at a single `(n,u,η)` are opaque pointwise predicates whose exact meaning is in each docstring; `μ`, the
envelopes `M` and the nuisance envelope `w'` are actual objects. -/
structure Rep (q : ℕ) (N : Type*) (d : ℕ) where
  /-- the spectral measure `μ = μₙ` of the design (F3) -/
  μ : ℕ → Measure (EuclideanSpace ℝ (Fin d))
  /-- normalized envelopes `M_a` of (F4)/(E) -/
  M : ℕ → Fin q → EuclideanSpace ℝ (Fin d) → ℝ
  /-- nuisance envelope `w' = w_{γ'}` of (N) -/
  w' : EuclideanSpace ℝ (Fin d) → ℝ
  /-- (F1) at a point: the spectrum of `I + E_{u,η}` on `Vₙ` lies in `[c,C]` and `σ(R_{u,η}) ≤ C`. -/
  F1pt : ℝ → ℝ → ℕ → (Fin q → ℝ) → N → Prop
  /-- `σ(∂_{u_a} R_{u,η}) = ‖(∂_{u_a}R_{u,η})Π‖_op`, the restricted norm of (F2). -/
  sigDR : ℕ → Fin q → (Fin q → ℝ) → N → ℝ
  /-- (F3) at `n`: `‖GΠ‖_HS ≤ ‖G‖_μ` and `tr(Π|G|Π) ≤ ∫|g|dμ` for every symbol `G`. -/
  Bessel : ℕ → Prop
  /-- (E) at a point: `r_{u,η}` is `C²` in `(u,η)`, `|∂_{u_a} r| ≤ M_a`, `|∂_{u_a}∂_{u_b} r| ≤ M_a M_b`. -/
  Ept : ℕ → (Fin q → ℝ) → N → Prop
  /-- first-order bounds of (N) at a point with constant `C`: `|∂_η r| ≤ C w'`, `|∂_{u_a}∂_η r| ≤ M_a w'`. -/
  N1pt : ℝ → ℕ → (Fin q → ℝ) → N → Prop
  /-- second-order bound of (N) at a point: `|∂²_η r| ≤ C w'`. -/
  N2pt : ℝ → ℕ → (Fin q → ℝ) → N → Prop
  /-- (B) at `η`: (F2)–(F4) except the eigenvalue condition, and (E), hold for the representation at the base point
  `(ϑ₀,η)` with `H = {η}`, `𝒰ₙ = {|u| ≤ T}` (every `T`), the same constants and the same `Δ`. -/
  Bpt : N → Prop
  /-- `KL(P_{u,η₀} ‖ P₀)` and `KL(P₀ ‖ P_{u,η₀})` (finite: Gaussian laws), for (K). -/
  kl₁ : ℕ → (Fin q → ℝ) → ℝ
  kl₂ : ℕ → (Fin q → ℝ) → ℝ

variable {d : ℕ}

/-- Quadratic form `uᵀ Γ u`. -/
def quad (Γ : Matrix (Fin q) (Fin q) ℝ) (u : Fin q → ℝ) : ℝ := u ⬝ᵥ (Γ *ᵥ u)

/-- Eigenvalues of `Γₙ` in `[c,C]` for large `n` (as quadratic-form bounds; `Γₙ` symmetric). -/
def EigBdd (Γ : ℕ → Matrix (Fin q) (Fin q) ℝ) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ x : Fin q → ℝ, c * (x ⬝ᵥ x) ≤ quad (Γ n) x ∧ quad (Γ n) x ≤ C * (x ⬝ᵥ x)

/-- `U⁺`: the union of the closed unit cubes `k + [0,1]^q`, `k ∈ ℤ^q`, that meet `U` (hypothesis (P)). -/
def cubeHull (U : Set (Fin q → ℝ)) : Set (Fin q → ℝ) :=
  {x | ∃ k : Fin q → ℤ, (∀ i, (k i : ℝ) ≤ x i ∧ x i ≤ k i + 1) ∧ ∃ y ∈ U, ∀ i, (k i : ℝ) ≤ y i ∧ y i ≤ k i + 1}

/-- Every set lies in its cube hull: `U ⊆ U⁺` (the cube `⌊y⌋ + [0,1]^q` contains `y`). -/
lemma subset_cubeHull (U : Set (Fin q → ℝ)) : U ⊆ cubeHull U := fun y hy =>
  ⟨fun i => ⌊y i⌋, fun _ => ⟨Int.floor_le _, (Int.lt_floor_add_one _).le⟩, y, hy,
    fun _ => ⟨Int.floor_le _, (Int.lt_floor_add_one _).le⟩⟩

/-- (P) *Sets*: `𝒰ₙ` convex containing `{|u| ≤ T}`; `Uₙ ⊇ {|u| ≤ T}`; `Uₙ⁺ ⊆ 𝒰ₙ`; `H` compact convex with `η₀ ∈ H` and
nonempty interior in its affine hull; `H₁ ⊆ H` closed nonempty. ("For `|u| ≤ T`" = every `T`, all large `n`.) -/
def HypP (U 𝒰 : ℕ → Set (Fin q → ℝ)) (H H₁ : Set N) (η₀ : N) : Prop :=
  (∀ n, Convex ℝ (𝒰 n)) ∧ (∀ T, ∀ᶠ n in atTop, Metric.closedBall 0 T ⊆ 𝒰 n) ∧
  (∀ T, ∀ᶠ n in atTop, Metric.closedBall 0 T ⊆ U n) ∧ (∀ᶠ n in atTop, cubeHull (U n) ⊆ 𝒰 n) ∧
  IsCompact H ∧ Convex ℝ H ∧ η₀ ∈ H ∧ (intrinsicInterior ℝ H).Nonempty ∧ H₁ ⊆ H ∧ IsClosed H₁ ∧ H₁.Nonempty

/-- (F1) on `𝒰ₙ × H`, constants uniform in `n`. -/
def HF1 (R : Rep q N d) (𝒰 : ℕ → Set (Fin q → ℝ)) (H : Set N) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u ∈ 𝒰 n, ∀ η ∈ H, R.F1pt c C n u η

/-- (F2): `sup{σ(∂_{u_a}R_{u,η}) : |u| ≤ T, η ∈ H} → 0` for every `T`, `a`. -/
def HF2 (R : Rep q N d) (H : Set N) : Prop :=
  ∀ T ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ u : Fin q → ℝ, ‖u‖ ≤ T → ∀ η ∈ H, ∀ a, R.sigDR n a u η ≤ ε

/-- (F3) for all large `n`. -/
def HF3 (R : Rep q N d) : Prop := ∀ᶠ n in atTop, R.Bessel n

/-- (F4) (noise-free form): eigenvalues of `Γₙ` in `[c,C]`; envelopes `M_a ≥ 0` with `∫M_a² dμ ≤ C`, `∫M_a⁴ dμ → 0`,
`sup_{|ω| ≤ A} M_a → 0` for every `A`. Faithful. -/
def HF4 (R : Rep q N d) (Γ₀ : ℕ → Matrix (Fin q) (Fin q) ℝ) : Prop :=
  EigBdd Γ₀ ∧ (∀ n a ω, 0 ≤ R.M n a ω) ∧
  (∃ C : ℝ, ∀ᶠ n in atTop, ∀ a, ∫⁻ ω, ENNReal.ofReal (R.M n a ω ^ 2) ∂(R.μ n) ≤ ENNReal.ofReal C) ∧
  (∀ a, Tendsto (fun n => ∫⁻ ω, ENNReal.ofReal (R.M n a ω ^ 4) ∂(R.μ n)) atTop (𝓝 0)) ∧
  (∀ a (A ε : ℝ), 0 < ε → ∀ᶠ n in atTop, ∀ ω, ‖ω‖ ≤ A → R.M n a ω ≤ ε)

/-- (F5) *Low frequencies*, faithful: for `A ≥ 1` and measurable `g`, `∫_{|ω|≤A}|g| dμ ≤ C₀ A^d sup_{|ω|≤A}|g|` and
`∫_{|ω|>A} g² dμ ≤ C₀ ∫_{|ω|>A} g² dω`. -/
def HF5 (R : Rep q N d) : Prop :=
  ∃ C₀ : ℝ, ∀ n, ∀ A : ℝ, 1 ≤ A → ∀ g : EuclideanSpace ℝ (Fin d) → ℝ, Measurable g →
    (∀ B : ℝ, (∀ ω, ‖ω‖ ≤ A → |g ω| ≤ B) →
      ∫⁻ ω in Metric.closedBall 0 A, ENNReal.ofReal |g ω| ∂(R.μ n) ≤ ENNReal.ofReal (C₀ * A ^ d * B)) ∧
    ∫⁻ ω in (Metric.closedBall 0 A)ᶜ, ENNReal.ofReal (g ω ^ 2) ∂(R.μ n) ≤
      ENNReal.ofReal C₀ * ∫⁻ ω in (Metric.closedBall 0 A)ᶜ, ENNReal.ofReal (g ω ^ 2)

/-- (E) on `𝒰ₙ × H`. -/
def HE (R : Rep q N d) (𝒰 : ℕ → Set (Fin q → ℝ)) (H : Set N) : Prop :=
  ∀ᶠ n in atTop, ∀ u ∈ 𝒰 n, ∀ η ∈ H, R.Ept n u η

/-- First-order bounds of (N) on `𝒰ₙ × H`, constant uniform. -/
def HN1 (R : Rep q N d) (𝒰 : ℕ → Set (Fin q → ℝ)) (H : Set N) : Prop :=
  ∃ C : ℝ, ∀ᶠ n in atTop, ∀ u ∈ 𝒰 n, ∀ η ∈ H, R.N1pt C n u η

/-- Second-order bound of (N) on `𝒰ₙ × H`. -/
def HN2 (R : Rep q N d) (𝒰 : ℕ → Set (Fin q → ℝ)) (H : Set N) : Prop :=
  ∃ C : ℝ, ∀ᶠ n in atTop, ∀ u ∈ 𝒰 n, ∀ η ∈ H, R.N2pt C n u η

/-- (K) on `Uₙ`, both directions: `KL ≥ c|u|² - C`. -/
def HK (R : Rep q N d) (U : ℕ → Set (Fin q → ℝ)) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u ∈ U n, c * ‖u‖ ^ 2 - C ≤ R.kl₁ n u ∧ c * ‖u‖ ^ 2 - C ≤ R.kl₂ n u

/-- (B) at every `η ∈ H`. -/
def HB (R : Rep q N d) (H : Set N) : Prop := ∀ η ∈ H, R.Bpt η

/-- The *local hypotheses*: (F2)–(F4) and (E) with `H = {η₀}` and `𝒰ₙ = {|u| ≤ T}` (every `T`). -/
def Local (E : Exper Ω q N) (R : Rep q N d) : Prop :=
  HF2 R {E.η₀} ∧ HF3 R ∧ HF4 R (fun n => E.Γ n E.η₀) ∧ ∀ T : ℝ, HE R (fun _ => Metric.closedBall 0 T) {E.η₀}

/-- The hypotheses of `thm:lk-main`(c) at `η`: the local hypotheses and (F5); the spectrum of `I + E_{0,η}` in
`[c₁,C₁]`; the first-order bounds of (N) on `{0} × [η₀,η]`; and (B) at `η`. -/
def HypC (E : Exper Ω q N) (R : Rep q N d) (η : N) : Prop :=
  Local E R ∧ HF5 R ∧ (∃ c C : ℝ, 0 < c ∧ ∀ᶠ n in atTop, R.F1pt c C n 0 η) ∧
  HN1 R (fun _ => {0}) (segment ℝ E.η₀ η) ∧ R.Bpt η

/-- *All the hypotheses*: (P), (F1)–(F5), (E), (N), (K) and (B) at every `η ∈ H`. -/
def AllHyp (E : Exper Ω q N) (R : Rep q N d) (U 𝒰 : ℕ → Set (Fin q → ℝ)) (H H₁ : Set N) : Prop :=
  HypP U 𝒰 H H₁ E.η₀ ∧ HF1 R 𝒰 H ∧ HF2 R H ∧ HF3 R ∧ HF4 R (fun n => E.Γ n E.η₀) ∧ HF5 R ∧ HE R 𝒰 H ∧
  HN1 R 𝒰 H ∧ HN2 R 𝒰 H ∧ HK R U ∧ HB R H

/-- **Assembly lemma** (class 2 → logic only): hypotheses (F1)–(F5), (E), first-order (N) and (B) on `𝒰ₙ × H_∘`, with
`H_∘` convex, `η₀, η ∈ H_∘` and `𝒰ₙ` eventually containing every ball, give the hypotheses of `thm:lk-main`(c) at `η`.
This is how `pa-lem:verify` feeds `thm:lk-main`(b),(c) in the proofs of `thm:genlan`, `thm:genmle`(a). -/
theorem hypC_of_parts {E : Exper Ω q N} {R : Rep q N d} {𝒰 : ℕ → Set (Fin q → ℝ)} {Hc : Set N} {η : N}
    (h1 : HF1 R 𝒰 Hc) (h2 : HF2 R Hc) (h3 : HF3 R) (h4 : HF4 R (fun n => E.Γ n E.η₀)) (h5 : HF5 R)
    (hE : HE R 𝒰 Hc) (hN : HN1 R 𝒰 Hc) (hB : HB R Hc)
    (hball : ∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : Fin q → ℝ) T ⊆ 𝒰 n)
    (hconv : Convex ℝ Hc) (h0 : E.η₀ ∈ Hc) (hη : η ∈ Hc) : HypC E R η := by
  refine ⟨⟨?_, h3, h4, ?_⟩, h5, ?_, ?_, hB η hη⟩
  · intro T ε hε
    filter_upwards [h2 T ε hε] with n hn u hu η' hη' a
    rw [mem_singleton_iff] at hη'; subst hη'
    exact hn u hu _ h0 a
  · intro T
    filter_upwards [hE, hball T] with n hn hb u hu η' hη'
    rw [mem_singleton_iff] at hη'; subst hη'
    exact hn u (hb hu) _ h0
  · obtain ⟨c, C, hc, hev⟩ := h1
    refine ⟨c, C, hc, ?_⟩
    filter_upwards [hev, hball 0] with n hn hb
    exact hn 0 (hb (Metric.mem_closedBall_self le_rfl)) η hη
  · obtain ⟨C, hev⟩ := hN
    refine ⟨C, ?_⟩
    filter_upwards [hev, hball 0] with n hn hb u hu η' hη'
    rw [mem_singleton_iff] at hu; subst hu
    exact hn 0 (hb (Metric.mem_closedBall_self le_rfl)) η' (hconv.segment_subset h0 hη hη')

/-- The claim after the list of hypotheses in `sec:lk-hyp`: *all the hypotheses imply the hypotheses of
Theorem `thm:lk-main`(c) at every `η ∈ H`, since `H` is convex and `0 ∈ 𝒰ₙ`.* Verified (logic only). -/
theorem AllHyp.hypC {E : Exper Ω q N} {R : Rep q N d} {U 𝒰 : ℕ → Set (Fin q → ℝ)} {H H₁ : Set N}
    (h : AllHyp E R U 𝒰 H H₁) {η : N} (hη : η ∈ H) : HypC E R η := by
  obtain ⟨hP, h1, h2, h3, h4, h5, hE, hN1, _, _, hB⟩ := h
  exact hypC_of_parts h1 h2 h3 h4 h5 hE hN1 hB hP.2.1 hP.2.2.2.2.2.1 hP.2.2.2.2.2.2.1 hη

/-! ### Conclusions -/

/-- The base law `P_{ϑ₀,η}` as a sequence. -/
def Pb (E : Exper Ω q N) (η : N) : ∀ n, Measure (Ω n) := fun n => E.P n 0 η

/-- LAN expansion at the base point `(ϑ₀,η)`: for every bounded `uₙ`, under `P_{ϑ₀,η}`,
`log(dP_{uₙ,η}/dP_{ϑ₀,η}) = uₙᵀZₙ(η) - ½uₙᵀΓₙ(η)uₙ + o_P(1)`. -/
def LANAt (E : Exper Ω q N) (η : N) : Prop :=
  ∀ u : ℕ → (Fin q → ℝ), (∃ T, ∀ n, ‖u n‖ ≤ T) →
    ConvP (Pb E η) (fun n ω => (E.L n (u n) η ω - E.L n 0 η ω) - (u n ⬝ᵥ E.Z n η ω - quad (E.Γ n η) (u n) / 2))

/-- `E Zₙ = 0`, `Cov Zₙ = Γₙ` under `P₀` (exact moments, integrable). -/
def ScoreMoments (E : Exper Ω q N) : Prop :=
  ∀ n a b, ∫ ω, E.Z n E.η₀ ω a ∂(Pb E E.η₀ n) = 0 ∧
    ∫ ω, E.Z n E.η₀ ω a * E.Z n E.η₀ ω b ∂(Pb E E.η₀ n) = E.Γ n E.η₀ a b

/-- `Γₙ^{-1/2}Zₙ ⇒ N(0,I)`, in characteristic-function form (equivalent when the eigenvalues of `Γₙ` lie in `[c,C]`):
for every bounded `tₙ`, `E₀ exp(i tₙᵀZₙ) - exp(-½ tₙᵀΓₙtₙ) → 0`. -/
def ScoreCLT (E : Exper Ω q N) : Prop :=
  ∀ t : ℕ → (Fin q → ℝ), (∃ T, ∀ n, ‖t n‖ ≤ T) →
    Tendsto (fun n => ‖(∫ ω, Complex.exp (Complex.I * ((t n ⬝ᵥ E.Z n E.η₀ ω : ℝ) : ℂ)) ∂(Pb E E.η₀ n))
      - Complex.exp (-(quad (E.Γ n E.η₀) (t n) / 2 : ℝ))‖) atTop (𝓝 0)

/-- The expansion `Δ⁻¹(Tₙ - ϑ₀) = Γₙ⁻¹Zₙ(η_Z) + o_P(1)` under `P_{ϑ₀,η_P}`, `Tₙ` given in local coordinates. -/
def ExpandsUnder (E : Exper Ω q N) (T : ∀ n, Ω n → Fin q → ℝ) (ηZ ηP : N) : Prop :=
  ConvP (Pb E ηP) (fun n ω => ‖T n ω - (E.Γ n E.η₀)⁻¹ *ᵥ E.Z n ηZ ω‖)

/-- `x` maximizes `G` over `U × H₁`. -/
def IsMaxOn (G : (Fin q → ℝ) → N → ℝ) (U : Set (Fin q → ℝ)) (H₁ : Set N) (x : (Fin q → ℝ) × N) : Prop :=
  x.1 ∈ U ∧ x.2 ∈ H₁ ∧ ∀ u ∈ U, ∀ η ∈ H₁, G u η ≤ G x.1 x.2

/-- `S` is a selection of maximizers of `Gₙ` over `Uₙ × H₁` with outer probability tending to one under `Pₙ`
("every maximizer", outer probabilities). -/
def MaxSel (G : ∀ n, (Fin q → ℝ) → N → Ω n → ℝ) (P : ∀ n, Measure (Ω n)) (U : ℕ → Set (Fin q → ℝ)) (H₁ : Set N)
    (S : ∀ n, Ω n → (Fin q → ℝ) × N) : Prop :=
  Tendsto (fun n => P n {ω | ¬ IsMaxOn (fun u η => G n u η ω) (U n) H₁ (S n ω)}) atTop (𝓝 0)

/-- Admissible deterministic perturbations `Dₙ` of `thm:lk-main`(d): `sup|Dₙ| ≤ C` on `Uₙ × H` and
`sup_{|u|≤T, η∈H}|∇_u Dₙ| → 0`, the latter in its integrated (Lipschitz-on-balls) form. -/
def DAdm (D : ℕ → (Fin q → ℝ) → N → ℝ) (U : ℕ → Set (Fin q → ℝ)) (H : Set N) : Prop :=
  (∃ C, ∀ n, ∀ u ∈ U n, ∀ η ∈ H, |D n u η| ≤ C) ∧
  ∀ T ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ u v : Fin q → ℝ, ‖u‖ ≤ T → ‖v‖ ≤ T → ∀ η ∈ H, |D n u η - D n v η| ≤ ε * ‖u - v‖

/-- **The one-step estimator** (local coordinates, `thm:lk-main`(b)): from a normalized score field `scₙ(u,η)`, an
information estimate `Îₙ` (normalized, `≈ ΔÎΔ`), a pilot `T̃` and the nuisance held at `η*`,
`T̃ₙ + Îₙ⁻¹ scₙ(T̃ₙ, η*)` (Mathlib's total inverse: `T̃ₙ` itself when `Îₙ` is singular). -/
noncomputable def oneStepEst {Ω : ℕ → Type*} (sc : ∀ n, (Fin q → ℝ) → N → Ω n → (Fin q → ℝ))
    (Ihat : ∀ n, Ω n → Matrix (Fin q) (Fin q) ℝ) (T : ∀ n, Ω n → Fin q → ℝ) (ηs : N) :
    ∀ n, Ω n → Fin q → ℝ :=
  fun n ω => T n ω + (Ihat n ω)⁻¹ *ᵥ sc n (T n ω) ηs ω

/-- Opaque conclusions (black boxes) of the likelihood theory. (The former fields `lam` and `attains`, the Hájek–Le Cam
conclusions, are replaced by the concrete `LamAt` and `AttainsAt`; the former opaque one-step estimator `oneStep` by the
concrete `oneStepEst`; the former opaque Bernstein–von Mises `bvm` by the concrete `BvMAt`, `BvMAtTV` and, for the
restricted likelihood, `BvMLik` of `MeanExt.LA` in `LikThmMeanBvM`.) -/
structure Opq (Ω : ℕ → Type*) [∀ n, MeasurableSpace (Ω n)] (q : ℕ) (N : Type*) where
  /-- `thm:lk-field`(ii): asymptotic independence of `Zₙ` and the field on `D`, joint convergence. -/
  indep : Prop
  /-- `thm:lk-field`(iii): along subsequences with `Γₙ → Γ` the experiments converge to `N(u,Γ⁻¹) ⊗ P_{ϑ₀,η}|_{F_D}`. -/
  expConv : Set N → Prop
  /-- `thm:lk-field`(iv): `dist(η̂ₙ, M) → 0` in probability, `M` the maximizers over `H₁` of the field likelihood. -/
  etaConv : Set N → (∀ n, Ω n → (Fin q → ℝ) × N) → Prop

/-- **Local asymptotic minimax / convolution theorem at `(ϑ₀,η)` along subsequences** (`thm:lk-main`(a), Hájek–Le
Cam), concretely: provided the laws `P_{u,η}` are probability measures, along every strictly monotone `φ` with
`Γ_{φ k}(η) → Γ ≻ 0`, `AsymptoticStats.LocalMinimaxConv` holds for the local experiments along `φ`: base laws
`P_{0,η}`, local alternatives `P_{h,η}` (`h ∈ ℝ^q`, Euclidean), central sequence `Zₙ(η)` (as a Euclidean vector),
bound `N(0, Γ⁻¹)`. That is, every regular estimator sequence `Tₙ` of the local parameter (limit law `L` under every
`P_{h,η}` of `Tₙ - h`) for which `(Tₙ, Zₙ(η))` converges jointly under `P_{0,η}` has `L = N(0,Γ⁻¹) ∗ M`, and
`∫ ℓ dN(0,Γ⁻¹) ≤ ∫ ℓ dL` for every bowl-shaped loss `ℓ`. -/
def LamAt (E : Exper Ω q N) (η : N) : Prop :=
  ∀ (_hP : ∀ n u, IsProbabilityMeasure (E.P n u η)) (φ : ℕ → ℕ) (Γ : Matrix (Fin q) (Fin q) ℝ), StrictMono φ →
    Tendsto (fun k => E.Γ (φ k) η) atTop (𝓝 Γ) → Γ.PosDef →
    AsymptoticStats.LocalMinimaxConv (Ω := fun k => Ω (φ k))
      (fun k => E.P (φ k) 0 η) (fun h k => E.P (φ k) h.ofLp η)
      (fun k ω => WithLp.toLp 2 (E.Z (φ k) η ω)) Γ

/-- **`T` is regular and attains the bound at `(ϑ₀,η)` along subsequences** (`thm:lk-main`(c5)), concretely: provided
the laws `P_{u,η}` are probability measures and `Tₙ` (local coordinates) is `P_{0,η}`-a.e. measurable, along every
strictly monotone `φ` with `Γ_{φ k}(η) → Γ ≻ 0`, `AsymptoticStats.AttainsBound` holds: `Tₙ - h ⇒ N(0, Γ⁻¹)` under
every local alternative `P_{h,η}` along `φ`. -/
def AttainsAt (E : Exper Ω q N) (T : ∀ n, Ω n → Fin q → ℝ) (η : N) : Prop :=
  ∀ (_hP : ∀ n u, IsProbabilityMeasure (E.P n u η)), (∀ n, AEMeasurable (T n) (E.P n 0 η)) →
    ∀ (φ : ℕ → ℕ) (Γ : Matrix (Fin q) (Fin q) ℝ), StrictMono φ →
    Tendsto (fun k => E.Γ (φ k) η) atTop (𝓝 Γ) → Γ.PosDef →
    AsymptoticStats.AttainsBound (Ω := fun k => Ω (φ k))
      (fun h k => E.P (φ k) h.ofLp η) (fun k ω => WithLp.toLp 2 (T (φ k) ω)) Γ

/-- Data for an unknown mean `Mξ + Y` (`thm:lk-main`(e)): the REML log-likelihood ratio `LA`, the profile one `Lpr`
(both relative to the truth, local coordinates), the law `Pξ n ξ` of the data when the mean coefficient is `ξ`, and
the **noise map** `noise n ξ : y ↦ y - Mξ` (the noise `Y` of the data `y` when the mean coefficient is `ξ`; for
Gaussian data `MLEJets.MeanE.MeanData.meanExt`). The paper's `Zₙ` in (e), (f) is the known-mean score of the noise,
`Zₙ(noise n ξ y)` ("not a statistic, but with the same law for every `ξ`"), not of the data. -/
structure MeanExt (Ω : ℕ → Type*) [∀ n, MeasurableSpace (Ω n)] (q : ℕ) (N : Type*) (r₀ : ℕ) where
  LA : ∀ n, (Fin q → ℝ) → N → Ω n → ℝ
  Lpr : ∀ n, (Fin q → ℝ) → N → Ω n → ℝ
  Pξ : ∀ n, (Fin r₀ → ℝ) → Measure (Ω n)
  noise : ∀ n, (Fin r₀ → ℝ) → Ω n → Ω n

/-- **Named hypothesis `thm:lk-main`(e)** (REML and profile likelihood): under all the hypotheses every maximizer over
`Uₙ × H₁` of the restricted or the profile likelihood satisfies `û = Γₙ⁻¹Zₙ + o_P(1)` under every `ξ`, where
`Zₙ = E.Z n E.η₀ (X.noise n ξ y)` is the known-mean score of the **noise** `y - Mξ` (`source/tool_lik.tex`: "not a
statistic, but with the same law for every `ξ`"). Proved for Gaussian data in `MLEJets.MeanE.MeanData.likThmMean_paper`.
(The former `LikThmMean`, centred at the score of the data `y`, was false for `ξ ≠ 0` and has been removed.) -/
structure LikThmMeanCentred (E : Exper Ω q N) (R : Rep q N d) {r₀ : ℕ} (X : MeanExt Ω q N r₀) : Prop where
  e : ∀ (U 𝒰 : ℕ → Set (Fin q → ℝ)) (H H₁ : Set N), AllHyp E R U 𝒰 H H₁ → ∀ ξ : Fin r₀ → ℝ,
    ∀ G ∈ ({X.LA, X.Lpr} : Set (∀ n, (Fin q → ℝ) → N → Ω n → ℝ)), ∀ S : ∀ n, Ω n → (Fin q → ℝ) × N,
      MaxSel G (fun n => X.Pξ n ξ) U H₁ S →
      ConvP (fun n => X.Pξ n ξ) (fun n ω => ‖(S n ω).1 - (E.Γ n E.η₀)⁻¹ *ᵥ E.Z n E.η₀ (X.noise n ξ ω)‖)

/-- **Named hypothesis `thm:lk-field`** (The field on `D`), parts (ii)–(iv). `dense`: every point of `D` is a limit of
points of `Tₙ`; `equiv H`: the laws of the field on `D` at `(ϑ₀,η)`, `η ∈ H`, and at `(ϑ₀,η₀)` are equivalent. Assumed:
it needs the multivariate fourth-moment theorem (Peccati–Tudor), Wiener chaos and Le Cam's third lemma. -/
structure FieldThm (E : Exper Ω q N) (R : Rep q N d) (O : Opq Ω q N) (dense : Prop) (equiv : Set N → Prop) : Prop where
  ii : dense → Local E R → O.indep
  iii : ∀ H : Set N, dense → equiv H → (∀ η ∈ H, HypC E R η) → O.expConv H
  iv : ∀ (U 𝒰 : ℕ → Set (Fin q → ℝ)) (H H₁ : Set N), dense → equiv H → AllHyp E R U 𝒰 H H₁ →
    ∀ S : ∀ n, Ω n → (Fin q → ℝ) × N, MaxSel E.L (Pb E E.η₀) U H₁ S → O.etaConv H₁ S

/-! ### `cor:lk-near` and localization (class 2, proved from (d1)) -/

/-- A maximizer over `U × H₁` that lies in `U' ⊆ U` is a maximizer over `U' × H₁`. -/
lemma IsMaxOn.mono {G : (Fin q → ℝ) → N → ℝ} {U U' : Set (Fin q → ℝ)} {H₁ : Set N} {x : (Fin q → ℝ) × N}
    (h : IsMaxOn G U H₁ x) (hsub : U' ⊆ U) (hx : x.1 ∈ U') : IsMaxOn G U' H₁ x :=
  ⟨hx, h.2.1, fun u hu η hη => h.2.2 u (hsub hu) η hη⟩

/-- If `S` is a maximizer selection over `U × H₁` and lies in `U' ⊆ U` with probability → 1, it is a maximizer
selection over `U' × H₁`. -/
lemma MaxSel.restrict {G : ∀ n, (Fin q → ℝ) → N → Ω n → ℝ} {P : ∀ n, Measure (Ω n)} {U U' : ℕ → Set (Fin q → ℝ)}
    {H₁ : Set N} {S : ∀ n, Ω n → (Fin q → ℝ) × N} (hS : MaxSel G P U H₁ S) (hsub : ∀ n, U' n ⊆ U n)
    (hin : Tendsto (fun n => P n {ω | (S n ω).1 ∉ U' n}) atTop (𝓝 0)) : MaxSel G P U' H₁ S := by
  have hs := hS.add hin
  rw [add_zero] at hs
  refine tendsto_zero_of_le' hs (Eventually.of_forall fun n => ?_)
  refine (measure_mono ?_).trans (measure_union_le _ _)
  intro ω hω
  simp only [mem_setOf_eq, mem_union] at hω ⊢
  by_contra hc
  push Not at hc
  exact hω (hc.1.mono (hsub n) hc.2)

/-- **Localization** (class 1, the argument used in `prop:qumle`, `prop:qureml` and the unknown-smoothness part of
`thm:semipar`): if the objective `G` is above `-M` somewhere in the far set `Uₙ \ Uₙ^near` with probability `→ 0` for
every `M`, and `G` at a feasible near point is bounded below in probability, then every maximizer over `Uₙ × H₁` lies in
`Uₙ^near` with probability tending to one. -/
theorem localize {G : ∀ n, (Fin q → ℝ) → N → Ω n → ℝ} {P : ∀ n, Measure (Ω n)} {U Unear : ℕ → Set (Fin q → ℝ)}
    {H₁ : Set N} (x₀ : (Fin q → ℝ) × N) (hx₀ : ∀ᶠ n in atTop, x₀.1 ∈ Unear n) (hx₀H : x₀.2 ∈ H₁)
    (hsub : ∀ n, Unear n ⊆ U n)
    (hfar : ∀ M : ℝ, Tendsto (fun n => P n {ω | ∃ u ∈ U n \ Unear n, ∃ η ∈ H₁, -M ≤ G n u η ω}) atTop (𝓝 0))
    (hfeas : BddBelowP P (fun n ω => G n x₀.1 x₀.2 ω)) {S : ∀ n, Ω n → (Fin q → ℝ) × N}
    (hS : MaxSel G P U H₁ S) : Tendsto (fun n => P n {ω | (S n ω).1 ∉ Unear n}) atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  have hε3 : 0 < ε / 3 := ENNReal.div_pos hε.ne' (by norm_num)
  obtain ⟨M, hM⟩ := hfeas _ hε3
  filter_upwards [ENNReal.tendsto_nhds_zero.1 hS _ hε3, ENNReal.tendsto_nhds_zero.1 (hfar M) _ hε3, hM, hx₀]
    with n h1 h2 h3 h4
  calc P n {ω | (S n ω).1 ∉ Unear n}
      ≤ P n ({ω | ¬ IsMaxOn (fun u η => G n u η ω) (U n) H₁ (S n ω)} ∪
          {ω | ∃ u ∈ U n \ Unear n, ∃ η ∈ H₁, -M ≤ G n u η ω} ∪ {ω | G n x₀.1 x₀.2 ω < -M}) := by
        apply measure_mono
        intro ω hω
        simp only [mem_setOf_eq, mem_union] at hω ⊢
        by_cases hmax : IsMaxOn (fun u η => G n u η ω) (U n) H₁ (S n ω)
        · by_cases hlow : G n x₀.1 x₀.2 ω < -M
          · exact Or.inr hlow
          · left; right
            refine ⟨(S n ω).1, ⟨hmax.1, hω⟩, (S n ω).2, hmax.2.1, ?_⟩
            have := hmax.2.2 x₀.1 (hsub n h4) x₀.2 hx₀H
            push Not at hlow
            linarith
        · exact Or.inl (Or.inl hmax)
    _ ≤ P n {ω | ¬ IsMaxOn (fun u η => G n u η ω) (U n) H₁ (S n ω)} +
          P n {ω | ∃ u ∈ U n \ Unear n, ∃ η ∈ H₁, -M ≤ G n u η ω} + P n {ω | G n x₀.1 x₀.2 ω < -M} :=
        (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)
    _ ≤ ε / 3 + ε / 3 + ε / 3 := add_le_add (add_le_add h1 h2) h3
    _ = ε := ENNReal.add_thirds ε

/-- A level function for a strictly increasing sequence of indices: `lev (nk k) = k` and `lev → ∞`. -/
lemma exists_level {nk : ℕ → ℕ} (hmono : StrictMono nk) :
    ∃ lev : ℕ → ℕ, Tendsto lev atTop atTop ∧ ∀ k, lev (nk k) = k := by
  refine ⟨fun n => ((Finset.range (n + 1)).filter (fun k => nk (k + 1) ≤ n)).card, ?_, ?_⟩
  · have hlev : ∀ k, ((Finset.range (nk k + 1)).filter (fun j => nk (j + 1) ≤ nk k)).card = k := by
      intro k
      have : (Finset.range (nk k + 1)).filter (fun j => nk (j + 1) ≤ nk k) = Finset.range k := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_range]
        constructor
        · rintro ⟨-, h⟩; exact Nat.lt_of_succ_le (hmono.le_iff_le.1 h)
        · intro hj; exact ⟨by have : k ≤ nk k := hmono.id_le k; omega, hmono.le_iff_le.2 hj⟩
      rw [this, Finset.card_range]
    refine tendsto_atTop_atTop_of_monotone ?_ fun b => ⟨nk b, (hlev b).ge⟩
    intro a b hab
    apply Finset.card_le_card
    intro j
    simp only [Finset.mem_filter, Finset.mem_range]
    rintro ⟨h1, h2⟩; exact ⟨by omega, h2.trans hab⟩
  · intro k
    have : (Finset.range (nk k + 1)).filter (fun j => nk (j + 1) ≤ nk k) = Finset.range k := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨-, h⟩; exact Nat.lt_of_succ_le (hmono.le_iff_le.1 h)
      · intro hj; exact ⟨by have : k ≤ nk k := hmono.id_le k; omega, hmono.le_iff_le.2 hj⟩
    simp only [this, Finset.card_range]

/-- Contiguity gives the lower bound in probability at a feasible point used in `localize`: if `P₀ ◁ P_{ϑ₀,η*}`
(from `thm:lk-main`(c3)) and `Lₙ(0,η*) = log(dP_{ϑ₀,η*}/dP₀)` satisfies `P_{ϑ₀,η*}(Lₙ < -M) ≤ e^{-M}` (Markov), then
`Lₙ(0,η*)` is bounded below in `P₀`-probability. The Markov bound is a hypothesis (it is `∫ e^{-L} dP_{η*} ≤ 1`). -/
lemma bddBelowP_of_contig {P Q : ∀ n, Measure (Ω n)} {X : ∀ n, Ω n → ℝ} (hc : Contig Q P)
    (hmk : ∀ n (M : ℝ), Q n {ω | X n ω < -M} ≤ ENNReal.ofReal (Real.exp (-M))) : BddBelowP P X := by
  intro ε hε
  by_contra hne
  push Not at hne
  -- along `M = k`, the sets `{X < -k}` would have `P`-mass frequently `> ε` while their `Q`-mass is `≤ e^{-k}`
  have key : ∀ k : ℕ, ∃ᶠ n in atTop, ε < P n {ω | X n ω < -(k : ℝ)} := by
    intro k; simpa using hne k
  -- choose an increasing sequence of indices
  have hsel : ∀ k : ℕ, ∀ m : ℕ, ∃ n ≥ m, ε < P n {ω | X n ω < -(k : ℝ)} := fun k m =>
    (Filter.frequently_atTop.1 (key k)) m
  choose g hg using hsel
  let nk : ℕ → ℕ := fun k => Nat.rec (g 0 0) (fun j acc => g (j + 1) (acc + 1)) k
  have hmono : StrictMono nk := by
    refine strictMono_nat_of_lt_succ fun k => ?_
    show nk k < g (k + 1) (nk k + 1)
    exact Nat.lt_of_succ_le (hg (k + 1) (nk k + 1)).1
  have hnk : ∀ k, ε < P (nk k) {ω | X (nk k) ω < -(k : ℝ)} := by
    intro k; cases k with
    | zero => exact (hg 0 0).2
    | succ j => exact (hg (j + 1) (nk j + 1)).2
  obtain ⟨lev, hlev_top, hlev⟩ := exists_level hmono
  let A : ∀ n, Set (Ω n) := fun n => {ω | X n ω < -(lev n : ℝ)}
  have hQ : Tendsto (fun n => Q n (A n)) atTop (𝓝 0) := by
    have hexp : Tendsto (fun n => ENNReal.ofReal (Real.exp (-(lev n : ℝ)))) atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      exact ENNReal.tendsto_ofReal (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_natCast_atTop_atTop.comp hlev_top))
    exact tendsto_zero_of_le' hexp (Eventually.of_forall fun n => hmk n _)
  have hP := hc A hQ
  have hsub : Tendsto (fun k => P (nk k) (A (nk k))) atTop (𝓝 0) := hP.comp hmono.tendsto_atTop
  have hfreq : ∀ k, ε < P (nk k) (A (nk k)) := by
    intro k; simp only [A, hlev k]; exact hnk k
  have := (ENNReal.tendsto_nhds_zero.1 hsub) (ε / 2) (ENNReal.div_pos hε.ne' (by norm_num))
  obtain ⟨k, hk⟩ := this.exists
  have hlt := hfreq k
  have hε' : ε / 2 < ε := ENNReal.half_lt_self hε.ne' (ne_top_of_lt hlt)
  exact absurd (hk.trans_lt hε') (not_lt.2 hlt.le)

end Framework

/-! ## Identifiability: (K) in both directions from one direction (step of `pa-lem:verify`, uses `lem:kl-main`(a)) -/

/-- If one divergence is at least `c|u|² - C` and both are comparable with `tr(E²)` (`lem:kl-main`(a): `c' tr ≤ KL ≤ C' tr`
under (F1)), the other divergence is at least `(c'/C')(c|u|² - C)`. Class 1. -/
lemma kl_other_direction {kl₁ kl₂ tr c C c' C' x : ℝ} (hc' : 0 < c') (hC' : 0 < C')
    (h₁ : c * x - C ≤ kl₁) (hup : kl₁ ≤ C' * tr) (hlo : c' * tr ≤ kl₂) :
    c' / C' * (c * x - C) ≤ kl₂ := by
  have htr : (c * x - C) / C' ≤ tr := by rw [div_le_iff₀ hC']; linarith
  calc c' / C' * (c * x - C) = c' * ((c * x - C) / C') := by ring
    _ ≤ c' * tr := mul_le_mul_of_nonneg_left htr hc'.le
    _ ≤ kl₂ := hlo

/-! ## `lem:lk-bounds`(i): the pointwise core (class 1) -/

/-- `lem:lk-bounds`(i), pointwise: if `|ϱ| ≤ ½(∑ₐ|uₐ|Mₐ)²` (Taylor's formula with (E)), then
`ϱ² ≤ ¼ q (∑uₐ²)² ∑Mₐ⁴`, which integrates to `‖ϱ_u‖²_μ ≤ ¼ q|u|⁴∑∫Mₐ⁴dμ`. -/
theorem lk_bounds_i_pointwise {q : ℕ} (u M : Fin q → ℝ) (ρ : ℝ)
    (hρ : |ρ| ≤ (1 / 2) * (∑ a, |u a| * M a) ^ 2) :
    ρ ^ 2 ≤ (1 / 4) * q * (∑ a, u a ^ 2) ^ 2 * ∑ a, M a ^ 4 := by
  have h1 : (∑ a, |u a| * M a) ^ 2 ≤ (∑ a, u a ^ 2) * ∑ a, M a ^ 2 := by
    have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun a => |u a|) M
    simpa [sq_abs] using this
  have h2 : (∑ a, M a ^ 2) ^ 2 ≤ q * ∑ a, M a ^ 4 := by
    have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun a => M a ^ 2)
    simpa [← pow_mul] using this
  have hu : 0 ≤ ∑ a, u a ^ 2 := Finset.sum_nonneg fun a _ => sq_nonneg _
  have hM : 0 ≤ ∑ a, M a ^ 2 := Finset.sum_nonneg fun a _ => sq_nonneg _
  have h3 : |ρ| ≤ (1 / 2) * ((∑ a, u a ^ 2) * ∑ a, M a ^ 2) := hρ.trans (by nlinarith)
  have h4 : ρ ^ 2 ≤ (1 / 4) * ((∑ a, u a ^ 2) ^ 2 * (∑ a, M a ^ 2) ^ 2) := by
    have := pow_le_pow_left₀ (abs_nonneg ρ) h3 2
    rw [sq_abs] at this; nlinarith
  calc ρ ^ 2 ≤ (1 / 4) * ((∑ a, u a ^ 2) ^ 2 * (∑ a, M a ^ 2) ^ 2) := h4
    _ ≤ (1 / 4) * ((∑ a, u a ^ 2) ^ 2 * (q * ∑ a, M a ^ 4)) := by gcongr
    _ = (1 / 4) * q * (∑ a, u a ^ 2) ^ 2 * ∑ a, M a ^ 4 := by ring

/-! ## `sec:tooltest`: scalar steps (class 1) -/

/-- `lem:tv-generic`(a), first claim: if `r + w = 1`, `r > 0`, `w ≥ 0`, `w/r ≤ ε²` (`w = |w_k|²`), then
`r ≥ (1+ε²)⁻¹` and `1 - r ≤ ε²`. -/
theorem tv_generic_a_scalar {r w ε : ℝ} (hr : 0 < r) (hw : 0 ≤ w) (hsum : r + w = 1) (hwr : w ≤ ε ^ 2 * r) :
    (1 + ε ^ 2)⁻¹ ≤ r ∧ 1 - r ≤ ε ^ 2 := by
  have hr1 : r ≤ 1 := by linarith
  refine ⟨?_, by nlinarith [sq_nonneg ε]⟩
  rw [inv_le_iff_one_le_mul₀ (by positivity)]
  nlinarith

/-- `lem:tv-close`, scalar step: `2ε/(1-ε) ≤ 3ε` for `0 ≤ ε ≤ 1/4` (so `‖δ_k‖ ≤ 3ε`). -/
theorem tv_close_scalar {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1 / 4) : 2 * ε / (1 - ε) ≤ 3 * ε := by
  rw [div_le_iff₀ (by linarith)]; nlinarith

/-! ## `sec:toolfar`: affinity with noise, the far-region bound, contrasts -/

/-- `ζ(½) < 1` (used in `lem:nlaffinity`). -/
lemma zeta_half_lt_one : zeta (1 / 2) < 1 := by
  unfold zeta
  rw [Real.log_lt_iff_lt_exp (Real.cosh_pos _)]
  have h := Real.cosh_le_exp_half_sq (1 / 2 / 2)
  have : Real.exp ((1 / 2 / 2) ^ 2 / 2) < Real.exp 1 := Real.exp_lt_exp.2 (by norm_num)
  linarith

/-- `lem:nlaffinity`, the eigenvalue bound on `𝒦₋`: for `0 ≤ ε ≤ 1/20`, `((1+ε)e⁻¹ + ε)/(1-ε) ≤ e^{-1/2}`; and the
normalization `3ε ≤ 1/3` needed for `lem:far-affinity`. Class 1. -/
theorem nlaffinity_numerics {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1 / 20) :
    ((1 + ε) * Real.exp (-1) + ε) / (1 - ε) ≤ Real.exp (-(1 / 2)) ∧ 3 * ε ≤ 1 / 3 := by
  refine ⟨?_, by linarith⟩
  rw [div_le_iff₀ (by linarith)]
  -- e^{-1} = (e^{-1/2})², and e^{-1/2} ∈ [0.6, 0.61]
  set s := Real.exp (-(1 / 2)) with hs
  have hsq : Real.exp (-1) = s ^ 2 := by rw [hs, ← Real.exp_nat_mul]; norm_num
  have hm : Real.exp (1 / 2) * s = 1 := by rw [hs, ← Real.exp_add]; norm_num
  have hs_lo : 0.6 ≤ s := by
    have he : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
    have := Real.exp_one_lt_d9
    have hp := Real.exp_pos (1 / 2)
    nlinarith
  have hs_hi : s ≤ 0.61 := by
    -- e^{1/2} ≥ 1.64 since e^{1/2} ≥ 1 + 1/2 + 1/8 + 1/48
    have h := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 1 / 2 by norm_num) 4
    simp [Finset.sum_range_succ, Nat.factorial] at h
    nlinarith
  rw [hsq]
  nlinarith

/-- **`lem:nlaffinity`, combination step** (class 1). Inputs, with `ε̄ = ε_n + ε'_n`:
* `hmax`: `-log 𝒜 ≥ Φ₊` and `≥ Φ₋` (affinity does not decrease on subvectors);
* `hΦp`: `Φ₊ ≥ ¼∑ᵢ ζ̄(aᵢ) - (9/16)m₊(3ε̄)²` — `lem:far-affinity` (library: `GaussianLean.affinity_bound`) with `ε = 3ε̄`,
  where `∑ᵢ ζ̄(aᵢ) = 2∑_{𝒦₊} ζ̄(x_k)` (each `x_k` twice);
* `hζ`: `ζ̄(x) ≥ c_ζ min{x²,1}` summed over `𝒦₊`;
* `hΦm`: `Φ₋ ≥ ½ζ(½)m₋` (all `log μᵢ ≤ -½` on `𝒦₋`), and `∑_{𝒦₋} min{x²,1} ≤ #𝒦₋ = m₋/2`.
Conclusion: `-log 𝒜 ≥ c_A ∑_𝒦 min{x_k²,1} - C_A m ε̄²` with `c_A = ½min{½c_ζ, ζ(½)}`, `C_A = 9/2`, `m = m₊ + m₋`. -/
theorem nlaffinity_combine {negLogA Φp Φm sumZp sumMinP sumMinM mp mm ε cζ zh : ℝ}
    (hmp : 0 ≤ mp) (hcζ : 0 ≤ cζ) (hzh : 0 ≤ zh)
    (hmax1 : Φp ≤ negLogA) (hmax2 : Φm ≤ negLogA)
    (hΦp : (1 / 4) * (2 * sumZp) - (9 / 16) * mp * (3 * ε) ^ 2 ≤ Φp)
    (hζ : cζ * sumMinP ≤ sumZp) (hminP : 0 ≤ sumMinP)
    (hΦm : (1 / 2) * zh * mm ≤ Φm) (hminM : sumMinM ≤ mm / 2) (hminM0 : 0 ≤ sumMinM) :
    (1 / 2) * min ((1 / 2) * cζ) zh * (sumMinP + sumMinM) - (9 / 2) * (mp + mm) * ε ^ 2 ≤ negLogA := by
  have hmin1 : min ((1 / 2) * cζ) zh ≤ (1 / 2) * cζ := min_le_left _ _
  have hmin2 : min ((1 / 2) * cζ) zh ≤ zh := min_le_right _ _
  have hmin0 : 0 ≤ min ((1 / 2) * cζ) zh := le_min (by positivity) hzh
  have hA : negLogA ≥ (1 / 2) * (Φp + Φm) := by linarith
  have hP : (1 / 2) * min ((1 / 2) * cζ) zh * sumMinP ≤ (1 / 4) * sumZp := by
    have := mul_le_mul_of_nonneg_right hmin1 hminP; nlinarith
  have hM : (1 / 2) * min ((1 / 2) * cζ) zh * sumMinM ≤ (1 / 4) * zh * mm := by
    have h1 := mul_le_mul_of_nonneg_right hmin2 hminM0
    have h2 : zh * sumMinM ≤ zh * (mm / 2) := mul_le_mul_of_nonneg_left hminM hzh
    nlinarith
  have hε : 0 ≤ ε ^ 2 := sq_nonneg ε
  have hmm : 0 ≤ (9 / 2) * mm * ε ^ 2 := by
    have : 0 ≤ mm := by linarith
    positivity
  nlinarith

/-- **`prop:far`, main inequality `eq:far-main`** (class 2). Named inputs, for a finite family `𝒬` of cubes:
* `hcover`: the far event `{sup_{far} Lₙ ≥ -t}` is contained in the union of the cube events `{sup_Q Lₙ ≥ -t}`;
* `hcube`: Markov's inequality for `(q⁺/p₀)^{1/2}` with the bracket `det` bound (FR1):
  `P(sup_Q Lₙ ≥ -t) ≤ e^{t/2 + nδ/4} 𝒜_Q`, `𝒜_Q = e^{-negLogA Q}` (data processing for the affinity);
* `haff`: `lem:nlaffinity` at the upper bracket: `negLogA Q ≥ c_A ∑_k min{x_k(f⁺_Q)²,1} - C_A m ε̄²`;
* `hbr`: (FR1) `|x_k(f⁺_Q) - x_k(p_Q)| ≤ δ'`; `hsep`: (FR3) `∑_k min{x_k(p_Q)²,1} ≥ c₀ m/L²`; `hm`: `m = 2#𝒦`.
Conclusion: `P(sup_far Lₙ ≥ -t) ≤ #𝒬 · exp{t/2 + nδ/4 + c_A m δ' + C_A m ε̄² - c_A c₀ m/L²}`. -/
theorem far_main {Ω' : Type*} [MeasurableSpace Ω'] (P : Measure Ω') {Q ι : Type*} (cubes : Finset Q) (K : Finset ι)
    (Efar : Set Ω') (Ecube : Q → Set Ω') (negLogA : Q → ℝ) (xplus xcen : Q → ι → ℝ)
    (t nδ δ' m ε cA CA c₀ L : ℝ) (hcA : 0 ≤ cA)
    (hcover : Efar ⊆ ⋃ Qc ∈ cubes, Ecube Qc)
    (hcube : ∀ Qc ∈ cubes, P (Ecube Qc) ≤ ENNReal.ofReal (Real.exp (t / 2 + nδ / 4) * Real.exp (-negLogA Qc)))
    (haff : ∀ Qc ∈ cubes, cA * ∑ k ∈ K, min (xplus Qc k ^ 2) 1 - CA * m * ε ^ 2 ≤ negLogA Qc)
    (hbr : ∀ Qc ∈ cubes, ∀ k ∈ K, |xplus Qc k - xcen Qc k| ≤ δ')
    (hsep : ∀ Qc ∈ cubes, c₀ * m / L ^ 2 ≤ ∑ k ∈ K, min (xcen Qc k ^ 2) 1)
    (hm : m = 2 * K.card) :
    P Efar ≤ cubes.card * ENNReal.ofReal
      (Real.exp (t / 2 + nδ / 4 + cA * m * δ' + CA * m * ε ^ 2 - cA * c₀ * m / L ^ 2)) := by
  calc P Efar ≤ P (⋃ Qc ∈ cubes, Ecube Qc) := measure_mono hcover
    _ ≤ ∑ Qc ∈ cubes, P (Ecube Qc) := measure_biUnion_finset_le _ _
    _ ≤ ∑ Qc ∈ cubes, ENNReal.ofReal
          (Real.exp (t / 2 + nδ / 4 + cA * m * δ' + CA * m * ε ^ 2 - cA * c₀ * m / L ^ 2)) := by
        apply Finset.sum_le_sum
        intro Qc hQ
        refine (hcube Qc hQ).trans (ENNReal.ofReal_le_ofReal ?_)
        rw [← Real.exp_add]
        apply Real.exp_le_exp.2
        -- ∑ min(x⁺) ≥ ∑ min(x_cen) - 2∑|x⁺ - x_cen| ≥ ∑ min(x_cen) - m δ'
        have hlip : ∑ k ∈ K, min (xcen Qc k ^ 2) 1 - m * δ' ≤ ∑ k ∈ K, min (xplus Qc k ^ 2) 1 := by
          have h1 : ∀ k ∈ K, min (xcen Qc k ^ 2) 1 - 2 * δ' ≤ min (xplus Qc k ^ 2) 1 := by
            intro k hk
            have := abs_min_sq_one_sub_le (xplus Qc k) (xcen Qc k)
            have h2 := hbr Qc hQ k hk
            have := (abs_le.1 this).1
            linarith
          have := Finset.sum_le_sum h1
          rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at this
          rw [hm]; linarith
        have := haff Qc hQ
        have h3 := hsep Qc hQ
        have h4 : cA * (∑ k ∈ K, min (xcen Qc k ^ 2) 1 - m * δ') ≤ cA * ∑ k ∈ K, min (xplus Qc k ^ 2) 1 :=
          mul_le_mul_of_nonneg_left hlip hcA
        have h5 : cA * (c₀ * m / L ^ 2) ≤ cA * ∑ k ∈ K, min (xcen Qc k ^ 2) 1 := mul_le_mul_of_nonneg_left h3 hcA
        have : cA * c₀ * m / L ^ 2 = cA * (c₀ * m / L ^ 2) := by ring
        linarith
    _ = cubes.card * ENNReal.ofReal
          (Real.exp (t / 2 + nδ / 4 + cA * m * δ' + CA * m * ε ^ 2 - cA * c₀ * m / L ^ 2)) := by
        rw [Finset.sum_const, nsmul_eq_mul]

/-- **`prop:far`, consequences** (class 1): if the bound `P(sup_far Lₙ ≥ -t) ≤ 𝒩ₙ exp{t/2 + Bₙ - κₙ}` holds for every
`t ≥ 0` with budget `Bₙ ≤ κₙ/2`, and `κₙ → ∞`, `log 𝒩ₙ = o(κₙ)`, then `P(sup_far Lₙ ≥ -M) → 0` for every `M`.
Here `Efar n M = {sup_far Lₙ ≥ -M}`, monotone in `M`. -/
theorem far_consequence {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
    (Efar : ∀ n, ℝ → Set (Ω n)) (hmono : ∀ n M M', M ≤ M' → Efar n M ⊆ Efar n M')
    (Ncub B κ : ℕ → ℝ) (hN : ∀ n, 1 ≤ Ncub n)
    (hbound : ∀ n, ∀ t ≥ (0 : ℝ), P n (Efar n t) ≤ ENNReal.ofReal (Ncub n * Real.exp (t / 2 + B n - κ n)))
    (hbudget : ∀ᶠ n in atTop, B n ≤ κ n / 2) (hκ : Tendsto κ atTop atTop)
    (hlogN : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, Real.log (Ncub n) ≤ ε * κ n) :
    ∀ M : ℝ, Tendsto (fun n => P n (Efar n M)) atTop (𝓝 0) := by
  intro M
  -- with `t = κ/2`: `P ≤ 𝒩 e^{-κ/4} ≤ e^{-κ/8}`
  have hlim : Tendsto (fun n => ENNReal.ofReal (Real.exp (-(κ n / 8)))) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    apply ENNReal.tendsto_ofReal
    exact Real.tendsto_exp_neg_atTop_nhds_zero.comp (hκ.atTop_div_const (by norm_num))
  refine tendsto_zero_of_le' hlim ?_
  filter_upwards [hbudget, hκ.eventually_ge_atTop (2 * |M| + 1), hlogN (1 / 8) (by norm_num)] with n hB hk hl
  have hκpos : 0 ≤ κ n / 2 := by have := abs_nonneg M; linarith
  have hM : M ≤ κ n / 2 := by have := le_abs_self M; linarith
  refine (measure_mono (hmono n M _ hM)).trans ((hbound n _ hκpos).trans (ENNReal.ofReal_le_ofReal ?_))
  have hNpos : 0 < Ncub n := lt_of_lt_of_le one_pos (hN n)
  have hNexp : Ncub n = Real.exp (Real.log (Ncub n)) := (Real.exp_log hNpos).symm
  rw [hNexp, ← Real.exp_add]
  apply Real.exp_le_exp.2
  linarith

/-! ## `prop:gdconc` exponent (class 1 arithmetic of McDiarmid's inequality) -/

/-- McDiarmid with bounded differences `c = (3/2)B²` for each of `n` points: `2t²/(n c²) = 8t²/(9nB⁴)`. -/
theorem gdconc_exponent (t n B : ℝ) (hn : 0 < n) (hB : B ≠ 0) :
    2 * t ^ 2 / (n * ((3 / 2) * B ^ 2) ^ 2) = 8 * t ^ 2 / (9 * n * B ^ 4) := by
  field_simp; ring

end GaussianLean.Skeleton.LK
