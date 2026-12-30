import MLEJets.Bridge.NuisModel_56b

/-!
# Change to the paper's norming on the Part 1 model

`IθAt_56b P K x hx n η`: the Fisher information `Iₙ(η)` about `ϑ` at `(ϑ₀,η)` of the data on the design.
`renorm_56b`: if `gₙ ≥ 0` (the paper's norming `Δₙ`) satisfies `ΔₙIₙ(η₀)Δₙ → Γ` with `Γ` of unit diagonal, then
`ρₙ = Δₙ/diag(Iₙ)^{-1/2} → 1`, the model's `Γₙ → Γ`, the model point `ρₙ⊙u` is `ϑ₀ + Δₙu`, and
`ρₙΓₙ(η)ρₙ = ΔₙIₙ(η)Δₙ`.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace MLEJets.Bridge.P1ScoreFamily

open MeasureTheory Filter Topology Matrix GaussianLean.Skeleton.LK GaussianLean Set

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ}
variable (P : P1ScoreFamily q N d) (K : ℕ → ℕ)
  (x : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (hx : ∀ n, Function.Injective (x n))

/-- **The Fisher information `Iₙ(η)` about `ϑ` at `(ϑ₀,η)`** (`Iₙ(η₀) = Iθ`, definitionally). -/
def IθAt_56b (n : ℕ) (η : N) : Matrix (Fin q) (Fin q) ℝ :=
  ((P.cov K x one).toCovData hx (fun _ _ _ _ => Real.exp_pos _) (P.DrE one)).info n η

/-- **The model's quantities in the paper's norming `g`**; see the module docstring. -/
theorem renorm_56b {g : ℕ → Fin q → ℝ} (hg0 : ∀ n a, 0 ≤ g n a) {Γ : Matrix (Fin q) (Fin q) ℝ}
    (hdiag : ∀ a, Γ a a = 1)
    (hconv : ∀ a b, Tendsto (fun n => g n a * P.Iθ K x hx n a b * g n b) atTop (𝓝 (Γ a b))) :
    (∀ a, Tendsto (fun n => g n a / P.Δn K x hx n a) atTop (𝓝 1)) ∧
    Tendsto (fun n => (P.expE K x hx).Γ n P.η0) atTop (𝓝 Γ) ∧
    (∀ᶠ n in atTop, ∀ u : Fin q → ℝ,
      p3Loc P.θ0 (P.Δn K x hx n) (fun a => g n a / P.Δn K x hx n a * u a) = P.θ0 + fun a => g n a * u a) ∧
    ∀ᶠ n in atTop, ∀ (η : N) (a b : Fin q), g n a / P.Δn K x hx n a * (P.expE K x hx).Γ n η a b *
      (g n b / P.Δn K x hx n b) = g n a * P.IθAt_56b K x hx n η a b * g n b := by
  have hIpsd : ∀ n a, 0 ≤ P.Iθ K x hx n a a := fun n a => (CovData.info_posSemidef _ n _).diag_nonneg
  have hpos : ∀ᶠ n in atTop, ∀ a, 0 < g n a ∧ 0 < P.Iθ K x hx n a a := by
    refine eventually_all.2 fun a => ?_
    have h := hconv a a
    rw [hdiag] at h
    filter_upwards [h.eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with n hn
    refine ⟨(hg0 n a).lt_of_ne' fun h' => ?_, (hIpsd n a).lt_of_ne' fun h' => ?_⟩
    · rw [h'] at hn; simp at hn
    · rw [h'] at hn; simp at hn
  have hΔpos : ∀ᶠ n in atTop, ∀ a, 0 < P.Δn K x hx n a := hpos.mono fun n hn a =>
    one_div_pos.2 (Real.sqrt_pos.2 (hn a).2)
  have hρ : ∀ a, Tendsto (fun n => g n a / P.Δn K x hx n a) atTop (𝓝 1) := by
    intro a
    have h1 := hconv a a
    rw [hdiag] at h1
    have h2 := (Real.continuous_sqrt.tendsto 1).comp h1
    rw [Real.sqrt_one] at h2
    refine h2.congr' (hpos.mono fun n hn => ?_)
    show √(g n a * P.Iθ K x hx n a a * g n a) = g n a / (1 / √(P.Iθ K x hx n a a))
    rw [show g n a * P.Iθ K x hx n a a * g n a = g n a ^ 2 * P.Iθ K x hx n a a by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (hg0 n a), div_div_eq_mul_div, div_one]
  have hlink : ∀ n η a b, (P.expE K x hx).Γ n η a b =
      P.Δn K x hx n a * P.IθAt_56b K x hx n η a b * P.Δn K x hx n b := fun n η a b => by
    have h : (P.expE K x hx).Γ n η = diagonal (P.Δn K x hx n) * P.IθAt_56b K x hx n η * diagonal (P.Δn K x hx n) :=
      P.info_scale K x hx (P.Δn K x hx) n η
    rw [h, Matrix.mul_diagonal, Matrix.diagonal_mul]
  refine ⟨hρ, ?_, hΔpos.mono fun n hn u => ?_, hΔpos.mono fun n hn η a b => ?_⟩
  · refine tendsto_pi_nhds.2 fun a => tendsto_pi_nhds.2 fun b => ?_
    have h1 := (((hρ a).inv₀ one_ne_zero).mul (hconv a b)).mul ((hρ b).inv₀ one_ne_zero)
    rw [inv_one, one_mul, mul_one] at h1
    refine h1.congr' ((hpos.and hΔpos).mono fun n hn => ?_)
    have ha := (hn.1 a).1.ne'
    have hb := (hn.1 b).1.ne'
    have ha' := (hn.2 a).ne'
    have hb' := (hn.2 b).ne'
    show _ = (P.expE K x hx).Γ n P.η0 a b
    rw [hlink]
    show _ = P.Δn K x hx n a * P.Iθ K x hx n a b * P.Δn K x hx n b
    field_simp
  · funext a
    have h := (hn a).ne'
    simp only [p3Loc, Pi.add_apply]
    congr 1
    field_simp
  · have ha := (hn a).ne'
    have hb := (hn b).ne'
    rw [hlink]
    field_simp

end MLEJets.Bridge.P1ScoreFamily
