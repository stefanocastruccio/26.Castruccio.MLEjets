import MLEJets.Bridge.GridCentNuisFarLink_K51d

/-!
# G2 (`hKunifEta`) from the paper's hypothesis of `thm:grid`

The last non-paper input of the joint theorems (thm:jointbeta) was G2: one `ω`-gradient constant of Assumption K(i)
for all `η ∈ H`,
`hKunifEta : ∃ Cg, ∀ e ∈ H, ∀ x ∈ U, ∀ ω, |∇_ω log f_{x,e}(ω)| ≤ Cg w₁(ω)`.

**Where it comes from in the paper.** `thm:grid` (main text, `sections/part1.tex` l.49–58), maximum likelihood with
unknown smoothness, is proved under **Assumption `ass:globalbeta`** (supp/outlines.tex l.28–29; supp/part3.tex
l.18–24, and l.956–962, where it is checked that `ass:globalbeta` gives the hypotheses of thm:jointbeta):

> "On a neighbourhood of `Θ × H` …, each `f_{ϑ,η}` satisfies Assumption ellip with its own smoothness, and
> Assumption scorebounds holds there, including the bounds on gradients in `ω` and `|∇_ω log f| ≤ C w₁` at every
> point."

The last clause is `hKunifEta`, verbatim, with the neighbourhood read as `Θ' × H` (`Θ' = U`; l.956–957: "`Θ`,
`Θ'` … are as there", and l.959–960: Assumption H "on `Θ' × H'`" is Assumption scorebounds "there"), so on a set
contained in the paper's neighbourhood; requiring it only on `U × H` is weaker than the paper's clause.
The same uniform clause is in the other global assumptions of the paper: `ass:global` (l.14, "hold uniformly on a
neighbourhood of `Θ × H`, including … `|∇_ω log f| ≤ C w₁` at every point of it"), `ass:nlbeta`(i) (supp/part2.tex
l.545–546, "`|∇_ω log f_{ϑ,η}(ω)| ≤ C(1+|ω|)^{-1}` for all `(ϑ,η) ∈ Θ' × H'`"), and the bracket class of
supp/tool_far.tex l.110–112 ("Throughout, on `𝒫'` … `|∇_ω log f_p| ≤ C w₁`"), which thm:jointbeta's proof
(supp/part3.tex l.811–812) applies on `𝒫' = Θ' × H''`.

**Paper wording point (thm:jointbeta, supp/part3.tex l.775).** thm:jointbeta as stated assumes only that *each*
`f_{ϑ,η}` satisfies K(i), i.e. K(i) for every model `ϑ ↦ f_{ϑ,η}` with its own constants. Together with Assumption H
(uniform constants, `|∂_η log f| ≤ Cw_{γ'}`, `|∂²_η log f| ≤ Cw_{γ'}`) and compactness of `H` this does NOT give one
constant. Counterexample (`d = 1`, `γ' = 1 > d/2`, `H = [0,1] ∋ η₀ = 0`, `H' = (-2,2)`): add to a Matérn
log-density the term `(β-β₀)² g(t,ω)`, `g(t,ω) = t² e^{-(tω)²} sin(ω⁴)/√(1+ω²)`. At `β = β₀` and at `t = 0` it
vanishes (so E, F, G at `ϑ₀`, K(ii)–(iii) at `η₀` are untouched, and F(iii) at `ϑ₀` is uniform in `t`); `|g| ≤ t²`,
so the two-sided bounds and F(i)–(ii) hold with constants independent of `t`; `|∂_t g| ≤ 8w₁`, `|∂²_t g| ≤ 40w₁`,
so Assumption H(i) and `|∂²_η log f| ≤ Cw_{γ'}` hold; for each fixed `t`, `|∂_ω g(t,·)| ≤ C_t w₁` (Gaussian decay),
so K(i) holds at every `η`. But at `ω⁴ = 2πn`, `t = 1/ω`: `∂_ω g = 4e^{-1}ω/√(1+ω²) ≥ 2/3`, while `w₁(ω) → 0`: no
`ω`-gradient constant is uniform over `t ∈ [0,1]`. The scalar facts are proved in
`GridKunifEtaCounter_51l.lean` (`KunifCounter.kunifEta_counterexample`), and the model itself in
`GridKunifEtaCounterModel_51l.lean` (`KunifCounter.cm_counterexample`: `AssHSU`, `AssH2S`, K(i) for every `η ∈ H`,
Matérn at `η₀`, and NOT `hKunifEta`). Hence uniformity over `η` is a genuine
extra hypothesis for thm:jointbeta as stated; the paper's proof uses it (l.811–812, through the bracket class of
tool_far l.110–112, whose `|∇_ω log g| ≤ C w₁` must hold with one constant for the sparse-statistics Lemma far-sparse,
tool_far l.159–171), and the paper's hypothesis for `thm:grid` (`ass:globalbeta`) contains it.

* `AssGlobalBetaGradLog L U H`: the clause "`|∇_ω log f| ≤ C w₁` at every point" of `ass:globalbeta` on `U × H`;
* `AssGlobalBetaGradS L U H γ`: the full gradient clause of `ass:globalbeta` ("including the bounds on gradients in
  `ω`": those of Assumption F(iii)/K(i) at every point, one constant);
* **`hKunifEta_of_paper`**: G2 from `AssGlobalBetaGradLog`; `assGlobalBetaGradLog_of_S`;
  `centAssKi_grad_unif_of_paper`: the gradient part of K(i), uniformly over `U × H`, from the full clause.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option autoImplicit false

namespace MLEJets.Bridge

open Real GaussianLean.Skeleton MLEJets.Partials19b

variable {r p d : ℕ}

/-- **`ass:globalbeta`, the clause "`|∇_ω log f| ≤ C w₁` at every point"** (supp/part3.tex l.20–21), on `U × H`
(`U = Θ'`, a subset of the paper's neighbourhood of `Θ × H`): one constant for all `(ϑ, η) ∈ U × H`. -/
def AssGlobalBetaGradLog (L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ) (U : Set (Jet p)) (H : Set (P3Vec r)) : Prop :=
  ∃ C : ℝ, ∀ e ∈ H, ∀ x ∈ U, ∀ ω, gradNorm (L e x) ω ≤ C * wEnv 1 ω

/-- **`ass:globalbeta`, the full gradient clause** ("Assumption scorebounds holds there, including the bounds on
gradients in `ω` and `|∇_ω log f| ≤ C w₁` at every point"): the `ω`-gradients of `log f` and of its first jet
derivatives are smaller than their envelopes by the factor `w₁`, at every `(ϑ, η) ∈ U × H`, one constant. -/
def AssGlobalBetaGradS (L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ) (U : Set (Jet p)) (H : Set (P3Vec r))
    (γ : Fin p → ℝ) : Prop :=
  ∃ C : ℝ, ∀ e ∈ H, ∀ x ∈ U, ∀ ω, gradNorm (L e x) ω ≤ C * wEnv 1 ω ∧
    (∀ j, gradNorm (pd (L e) x (eTh j)) ω ≤ C * (wEnv (γ j) ω * wEnv 1 ω)) ∧
    gradNorm (fun ω => pd (L e) x eBe ω + Real.log (1 + nsq ω)) ω ≤ C * wEnv 1 ω

lemma assGlobalBetaGradLog_of_S {L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ} {U : Set (Jet p)} {H : Set (P3Vec r)}
    {γ : Fin p → ℝ} (hGB : AssGlobalBetaGradS L U H γ) : AssGlobalBetaGradLog L U H := by
  obtain ⟨C, hC⟩ := hGB
  exact ⟨C, fun e he x hx ω => (hC e he x hx ω).1⟩

/-- **G2 from the paper (`ass:globalbeta`)**: the `ω`-gradient constant of K(i), uniform over `η ∈ H`. -/
theorem hKunifEta_of_paper {L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ} {U : Set (Jet p)} {H : Set (P3Vec r)}
    (hGB : AssGlobalBetaGradLog L U H) :
    ∃ Cg : ℝ, ∀ e ∈ H, ∀ x ∈ U, ∀ ω, Partials19b.gradNorm (L e x) ω ≤ Cg * Partials19b.wEnv 1 ω := hGB

/-- The gradient part of K(i) (the last conjunct of `centAssKi`), with one constant for every `η ∈ H`, from the
full gradient clause of `ass:globalbeta`. -/
theorem centAssKi_grad_unif_of_paper {L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ} {U : Set (Jet p)}
    {H : Set (P3Vec r)} {γ : Fin p → ℝ} (hGB : AssGlobalBetaGradS L U H γ) :
    ∃ C : ℝ, ∀ e ∈ H, ∀ x ∈ U, ∀ ω, Partials19b.gradNorm (L e x) ω ≤ C * Partials19b.wEnv 1 ω ∧
      (∀ j, Partials19b.gradNorm (Partials19b.pd (L e) x (Partials19b.eTh j)) ω ≤
        C * (Partials19b.wEnv (γ j) ω * Partials19b.wEnv 1 ω)) ∧
      Partials19b.gradNorm (fun ω => Partials19b.pd (L e) x Partials19b.eBe ω +
        Real.log (1 + Partials19b.nsq ω)) ω ≤ C * Partials19b.wEnv 1 ω := hGB

end MLEJets.Bridge
