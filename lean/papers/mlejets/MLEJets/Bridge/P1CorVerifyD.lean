import MLEJets.Bridge.P1ScoreModel
import MLEJets.Bridge.P1ScoreMleTheta
import MLEJets.Bridge.P1L2VerifyLink
import MLEJets.Partials19b

/-!
# `cor:verify`(d) on the concrete Part 1 model: the structural inputs derived

Paper: `supp/part1.tex`, Corollary `cor:verify`(d) (quasi-uniform designs), Propositions `prop:quorders` and
`prop:quident`.

`Partials19b.cor_verify_d` is stated on an abstract `Model` with the hypotheses `GammaLink`, `Δₙ = diag(Iₙ)^{-1/2}`,
`J_{n,a} > 0`, the matrix lower bound `vᵀIₙv ≥ c∑_a v_a²J_{n,a}`, the Bessel bound `I_{n,aa} ≤ CJ_{n,a}` and the
three `prop:quident` inputs. Here, on the concrete model `P1ScoreFamily.model` (design `x`, `Kₙ → ∞` points,
`2γ_a ≤ d`):

* `GammaLink` is `info_scale`, `Δₙ = diag(Iₙ)^{-1/2}` holds by definition, and `J_{n,a} > 0` eventually follows from
  `J_{n,a} → ∞` (`Jm_tendsto`);
* the matrix lower bound is `quorders_lower` applied to the inputs `QuPbInputs` of Construction 3 for the concrete
  information `Iθ` with `menv = Jm` (`J_{n,a} = ∫_{|ω|<K_n^{1/d}} m_a²`, the paper's orders).

* **`cor_verify_d_model`**: `ass:info` and (K) of `ass:ident` on the concrete model, from `QuPbInputs`
  (Construction 3), the Bessel bound and the `prop:quident` inputs.
* **`quident_klLower_model`**: step 1 of `prop:quident` (`lem:kl-main`(a)) with the Gaussian atoms: both divergences
  are `≥ c'tr(Eₙ(u)²)` on `Uₙ` for `Θ ⊆ U` (spectrum of `I + Eₙ(u)` in `[e^{-K_r}, e^{K_r}]` from `ratio_bd`,
  then `klComparable_model`).
* **`cor_verify_d_gauss`**: `cor_verify_d_model` with the Gaussian atoms and step 1 derived.

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Set Real Matrix GaussianLean GaussianLean.Skeleton.LK

set_option linter.unusedSectionVars false

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ}
  [Nontrivial (EuclideanSpace ℝ (Fin d))] (P : P1ScoreFamily q N d) {K : ℕ → ℕ}
  {x : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)} (hx : ∀ n, Function.Injective (x n))
  {Θ : Set (Fin q → ℝ)} {Dset : Set (EuclideanSpace ℝ (Fin d))}
  {O : Opq (fun n => EuclideanSpace ℝ (Fin (K n))) q N} {trE2 kl₁ kl₂ : ℕ → (Fin q → ℝ) → ℝ}

local notation "𝓜" => P1ScoreFamily.model P K x hx Θ Dset O trE2 kl₁ kl₂

/-- **`cor:verify`(d) on the concrete Part 1 model.** For the model of a Part 1 family on a design of `Kₙ → ∞`
distinct points, with `2γ_a ≤ d`: from the inputs `QuPbInputs` of Construction 3 for the information `Iₙ` with
the orders `J_{n,a} = ∫_{|ω|<K_n^{1/d}} m_a²` (`prop:quorders`, lower bound), the Bessel bound
`I_{n,aa} ≤ CJ_{n,a}`, and the three inputs of `prop:quident`, Assumption `ass:info` holds and (K) of
`ass:ident` holds on `Uₙ = Δₙ⁻¹(Θ - ϑ₀)`. `GammaLink`, `Δₙ = diag(Iₙ)^{-1/2}` and `J_{n,a} > 0` are derived. -/
theorem cor_verify_d_model (hKt : Tendsto K atTop atTop) (hγd : ∀ a, 2 * P.γ a ≤ d)
    {Q Sfull : ℝ → ℕ → (Fin q → ℝ) → ℝ} {SR : ℝ → ℝ → ℕ → (Fin q → ℝ) → ℝ} {τ : ℝ → ℝ} {ε₀ : ℝ}
    (hpb : Part1Partials.QuPbInputs (P.Iθ K x hx) (P.Jm K) Q Sfull SR τ ε₀)
    {C : ℝ} (hC : 0 < C) (hbes : ∀ᶠ n in atTop, ∀ a, P.Iθ K x hx n a a ≤ C * P.Jm K n a)
    (trE Q' : ℕ → (Fin q → ℝ) → ℝ)
    (hA : ∃ c' : ℝ, 0 < c' ∧ ∀ᶠ n in atTop, ∀ u ∈ (𝓜).Uθ n, c' * trE n u ≤ (𝓜).R.kl₁ n u ∧
      c' * trE n u ≤ (𝓜).R.kl₂ n u)
    (hB : ∃ c₁ C₁ : ℝ, 0 < c₁ ∧ ∀ᶠ n in atTop, ∀ u ∈ (𝓜).Uθ n, c₁ * Q' n u - C₁ ≤ trE n u)
    (hQ : ∃ c₂ : ℝ, 0 < c₂ ∧ ∀ᶠ n in atTop, ∀ u ∈ (𝓜).Uθ n, c₂ * ‖u‖ ^ 2 ≤ Q' n u) :
    InfoAss (𝓜) ∧ HK (𝓜).R (𝓜).Uθ := by
  have hΓ : GammaLink (𝓜) := fun n => P.info_scale K x hx (P.Δn K x hx) n P.η0
  have hΔ : ∀ n a, (𝓜).Δ n a = 1 / √((𝓜).I n a a) := fun _ _ => rfl
  have hJpos : ∀ᶠ n in atTop, ∀ a, 0 < (𝓜).Jm n a :=
    eventually_all.2 fun a => (P.Jm_tendsto hKt hγd a).eventually_gt_atTop 0
  obtain ⟨c, hc, hlow⟩ := Part1Partials.quorders_lower hpb
  exact Partials19b.cor_verify_d (𝓜) hΓ hΔ hc hC hJpos hlow hbes trivial trE Q' hA hB hQ

/-- **Step 1 of `prop:quident` (`lem:kl-main`(a)) on the concrete model with the Gaussian atoms**: for
`Θ ⊆ U`, both divergences `kl₁ = KL(P_u ‖ P₀)` and `kl₂ = KL(P₀ ‖ P_u)` are at least `c'tr(Eₙ(u)²)` on
`Uₙ = Δₙ⁻¹(Θ - ϑ₀)`, uniformly. The spectrum of `I + Eₙ(u)` lies in `[e^{-K_r}, e^{K_r}]` (`ratio_bd`, the field
`F1_of_range` of `p1VerifyLink_toRep`), and `KLComparable` is `klComparable_model`. -/
theorem quident_klLower_model (hΘU : Θ ⊆ P.U) :
    ∃ c' : ℝ, 0 < c' ∧ ∀ᶠ n in atTop, ∀ u ∈ (P.model K x hx Θ Dset O (P.trG K x hx) (P.klG K x hx)
      (P.klM' K x hx)).Uθ n,
      c' * P.trG K x hx n u ≤ P.klG K x hx n u ∧ c' * P.trG K x hx n u ≤ P.klM' K x hx n u := by
  set M := P.model K x hx Θ Dset O (P.trG K x hx) (P.klG K x hx) (P.klM' K x hx)
  have L := p1VerifyLink_toRep (M := M) (C := P.cov K x (P.Δn K x hx))
    (Wh := (P.cov K x (P.Δn K x hx)).sqrtWhitening hx) rfl (P.hdr _) (P.hC2 K x _)
  obtain ⟨c', C', hc', -, h⟩ := P.klComparable_model K x hx Θ Dset O (Real.exp (-P.Kr)) (Real.exp P.Kr)
    (Real.exp_pos _)
  refine ⟨c', hc', Eventually.of_forall fun n u hu => ?_⟩
  have hθ : p3Loc P.θ0 (P.Δn K x hx n) u ∈ P.U := hΘU hu
  have hF1 : M.R.F1pt (Real.exp (-P.Kr)) (Real.exp P.Kr) n u M.E.η₀ := by
    refine L.F1_of_range n u M.E.η₀ _ _ fun ω => ?_
    have e : 1 + (P.cov K x (P.Δn K x hx)).rE n u M.E.η₀ ω =
        Real.exp (P.ℓ (p3Loc P.θ0 (P.Δn K x hx n) u) P.η0 ω) / Real.exp (P.ℓ P.θ0 P.η0 ω) := by
      show 1 + (Real.exp (P.ℓ (p3Loc P.θ0 (P.Δn K x hx n) u) P.η0 ω) / Real.exp (P.ℓ P.θ0 P.η0 ω) - 1) = _
      ring
    rw [e]; exact P.ratio_bd hθ P.η0_mem ω
  obtain ⟨h1, -, h3, -⟩ := h n u hF1
  exact ⟨h1, h3⟩

/-- **`cor:verify`(d) on the concrete model with the Gaussian atoms.** As `cor_verify_d_model`, with
`kl₁ = KL(P_u ‖ P₀)`, `kl₂ = KL(P₀ ‖ P_u)`, `trE = tr(Eₙ(u)²)`: step 1 of `prop:quident` (`lem:kl-main`(a)) is
derived (`quident_klLower_model`, `Θ ⊆ U`). Remaining inputs: `QuPbInputs` (Construction 3), the Bessel bound, step
(b) of `prop:quident` (`tr(E²) ≥ c₁Q - C₁`, Construction 3) and the orders `Q ≥ c₂|u|²`. -/
theorem cor_verify_d_gauss (hKt : Tendsto K atTop atTop) (hγd : ∀ a, 2 * P.γ a ≤ d) (hΘU : Θ ⊆ P.U)
    {Q Sfull : ℝ → ℕ → (Fin q → ℝ) → ℝ} {SR : ℝ → ℝ → ℕ → (Fin q → ℝ) → ℝ} {τ : ℝ → ℝ} {ε₀ : ℝ}
    (hpb : Part1Partials.QuPbInputs (P.Iθ K x hx) (P.Jm K) Q Sfull SR τ ε₀)
    {C : ℝ} (hC : 0 < C) (hbes : ∀ᶠ n in atTop, ∀ a, P.Iθ K x hx n a a ≤ C * P.Jm K n a)
    (Q' : ℕ → (Fin q → ℝ) → ℝ)
    (hB : ∃ c₁ C₁ : ℝ, 0 < c₁ ∧ ∀ᶠ n in atTop, ∀ u ∈ P.locSet (P.Δn K x hx) Θ n,
      c₁ * Q' n u - C₁ ≤ P.trG K x hx n u)
    (hQ : ∃ c₂ : ℝ, 0 < c₂ ∧ ∀ᶠ n in atTop, ∀ u ∈ P.locSet (P.Δn K x hx) Θ n, c₂ * ‖u‖ ^ 2 ≤ Q' n u) :
    InfoAss (P.model K x hx Θ Dset O (P.trG K x hx) (P.klG K x hx) (P.klM' K x hx)) ∧
      HK (P.model K x hx Θ Dset O (P.trG K x hx) (P.klG K x hx) (P.klM' K x hx)).R
        (P.model K x hx Θ Dset O (P.trG K x hx) (P.klG K x hx) (P.klM' K x hx)).Uθ :=
  cor_verify_d_model P hx hKt hγd hpb hC hbes (P.trG K x hx) Q' (quident_klLower_model P hx hΘU) hB hQ

end MLEJets.Bridge
