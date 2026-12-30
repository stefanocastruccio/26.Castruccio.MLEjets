import MLEJets.Bridge.P1CorVerifyDQumleF3

/-!
# The second claim of `prop:qumle` from the block inputs of `cor:far`

Paper: `supp/part1.tex` l.657-659 (`prop:qumle`): "with probability tending to one, the log-likelihood ratio is at
most `−cn(log n)^{-C}` at every parameter with `|β − β₀| ≥ C₀/L`".

* `far_claim_of_blocks` (general, any Gaussian covariance experiment): from a `FarBlockData` on `Aₙ` at each `n`, the
  budget of `prop:far`, `κₙ → ∞`, `log 𝒩ₙ = o(κₙ)` and a rate `rₙ ≤ κₙ/2` eventually,
  `P₀(∃ (u, η) ∈ Aₙ, Lₙ(u, η) ≥ −rₙ) → 0`.
* **`qumle_far_claim`**: on the concrete noiseless experiment of `prop:qumle`, with `κₙ ≥ cKₙ(log Kₙ)^{-C}`: with
  probability `→ 1`, `Lₙ(u, η) < −(c/2)Kₙ(log Kₙ)^{-C}` on the far set `Aₙ`. Conditional on the far-region blocks
  (not constructed here for quasi-uniform designs).

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Matrix GaussianLean.Skeleton.LK GaussianLean Set
open scoped ENNReal

/-- **Far claim from the block inputs of `cor:far`** (see the module docstring). -/
theorem far_claim_of_blocks {m : ℕ → ℕ} {q : ℕ} {N : Type*} {ι κ' : Type*} [DecidableEq κ'] {c₀ : ℝ}
    {X : Exper (fun n => EuclideanSpace ℝ (Fin (m n))) q N} {C : CovData m q N} (hX : IsCovExper X C)
    {A : ℕ → Set ((Fin q → ℝ) × N)}
    (B : ∀ n, MLEJets.FarBlocks.FarBlockData ((Fin q → ℝ) × N) ι κ' c₀ (C.Sig n 0 C.η₀)
      (fun θ => C.Sig n θ.1 θ.2) (A n))
    (hbud : ∀ᶠ n in atTop, (B n).budget) (hκ : Tendsto (fun n => (B n).kap) atTop atTop)
    (hlog : Tendsto (fun n => Real.log ((B n).s.card) / (B n).kap) atTop (𝓝 0)) {rt : ℕ → ℝ}
    (hr : ∀ᶠ n in atTop, rt n ≤ (B n).kap / 2) :
    Tendsto (fun n => Pb X X.η₀ n {ω | ∃ θ ∈ A n, -rt n ≤ X.L n θ.1 θ.2 ω}) atTop (𝓝 0) := by
  have hD := MLEJets.FarBlocks.farDensProb_tendsto_of_blocks C B hbud hκ hlog
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hD (Eventually.of_forall fun _ => zero_le)
    ?_
  filter_upwards [hr] with n hn
  refine le_trans (measure_mono ?_) (pb_far_le_farDensProb hX n (A n) ((B n).kap / 2))
  rintro ω ⟨θ, hθ, hL⟩
  exact ⟨θ, hθ, by linarith⟩

end MLEJets.Bridge

namespace MLEJets.NlBeta

open Filter Topology MeasureTheory Matrix Set GaussianLean GaussianLean.Skeleton MLEJets.Bridge
open GaussianLean.Skeleton.LK

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

namespace NlBetaFamily

variable {q r : ℕ} (P : NlBetaFamily q r d)

/-- **The second claim of `prop:qumle`** (conditional on the far-region blocks): on the concrete noiseless experiment,
with `κₙ ≥ cKₙ(log Kₙ)^{-C}`, with probability `→ 1` the log-likelihood ratio is `< −(c/2)Kₙ(log Kₙ)^{-C}` at every
parameter of the far set `Aₙ`. -/
theorem qumle_far_claim [MeasurableSpace (P2Vec r)] (L : ℕ → ℝ) (Kd : ℕ → ℕ) (x : ∀ n, Fin (Kd n) → E)
    (hx : ∀ n, Function.Injective (x n)) (Δ : ℕ → Fin q → ℝ) {Af : ℕ → Set ((Fin q → ℝ) × P2Vec r)}
    {ι κ' : Type*} [DecidableEq κ'] {c₀ : ℝ}
    (B : ∀ n, MLEJets.FarBlocks.FarBlockData ((Fin q → ℝ) × P2Vec r) ι κ' c₀
      (((P.p1CovC L Kd x Δ).toCovData hx (P.p1CovC_pos L Kd x Δ) (P.DrC L Δ)).Sig n 0
        ((P.p1CovC L Kd x Δ).toCovData hx (P.p1CovC_pos L Kd x Δ) (P.DrC L Δ)).η₀)
      (fun θ => ((P.p1CovC L Kd x Δ).toCovData hx (P.p1CovC_pos L Kd x Δ) (P.DrC L Δ)).Sig n θ.1 θ.2) (Af n))
    (hbud : ∀ᶠ n in atTop, (B n).budget) (hκ : Tendsto (fun n => (B n).kap) atTop atTop)
    (hlog : Tendsto (fun n => Real.log ((B n).s.card) / (B n).kap) atTop (𝓝 0)) {c CL : ℝ}
    (hrate : ∀ᶠ n in atTop, c * Kd n * Real.log (Kd n) ^ (-CL) ≤ (B n).kap) :
    Tendsto (fun n => Pb ((P.p1CovC L Kd x Δ).toCovData hx (P.p1CovC_pos L Kd x Δ) (P.DrC L Δ)).toExper
      ((P.p1CovC L Kd x Δ).toCovData hx (P.p1CovC_pos L Kd x Δ) (P.DrC L Δ)).toExper.η₀ n
      {ω | ∃ θ ∈ Af n, -(c / 2 * Kd n * Real.log (Kd n) ^ (-CL)) ≤
        ((P.p1CovC L Kd x Δ).toCovData hx (P.p1CovC_pos L Kd x Δ) (P.DrC L Δ)).toExper.L n θ.1 θ.2 ω})
      atTop (𝓝 0) := by
  have hX := ((P.p1CovC L Kd x Δ).toCovData hx (P.p1CovC_pos L Kd x Δ) (P.DrC L Δ)).isCovExper_toExper
  exact far_claim_of_blocks hX B hbud hκ hlog (hrate.mono fun n hn => by linarith)

end NlBetaFamily

end MLEJets.NlBeta
