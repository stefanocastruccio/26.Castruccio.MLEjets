import MLEJets.Bridge.PropGdpattern_56n
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace MLEJets.Bridge
open Real MeasureTheory Filter Topology Matrix Set Metric GaussianLean GaussianLean.Skeleton
  GaussianLean.Skeleton.LK MLEJets.Periodic MLEJets.Part1Lower GaussianLean.R1
variable {q p : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
namespace P1ScoreLocal'
variable (P : P1ScoreLocal' q N d)
section Main
variable [Nontrivial (EuclideanSpace ℝ (Fin d))] {R : ℝ} (hR : 0 < R) {Θ : Set (Fin q → ℝ)} (hΘc : IsCompact Θ)
  (hΘcv : Convex ℝ Θ) (hΘU : Θ ⊆ P.U) (hΘ : Θ ∈ 𝓝 P.θ0)

local notation "Pe" => P1ScoreLocal.RetData.extend
  (P1ScoreLocal.retΘ (P1ScoreLocal'.toLocal P) hΘc hΘcv hΘU (mem_of_mem_nhds hΘ)) R hR

set_option maxHeartbeats 1600000 in
/-- **`prop:gdpattern`**: `prop_gdpattern_paper_56n` without the bound `h ≤ 1` in the statement for `I_h`. -/
theorem prop_gdpattern_paper_full_56n (hd : 0 < d) (Pat : PerPattern d p) (hD : Pat.Distinct) (hp : |Pat.B.det| = p)
    {Dd : Set E} (hDb : Bornology.IsBounded Dd) (hfr : volume (frontier Dd) = 0) (hDi : (interior Dd).Nonempty)
    {cf : ℝ} (hcf : 0 < cf)
    (hf : Tendsto (fun ω : E => Real.exp (P.ℓ P.θ0 P.η0 ω) * ‖ω‖ ^ P.s) (Bornology.cobounded E) (𝓝 cf))
    {σ : Fin q → E → ℝ} {j k : Fin q}
    (hσ : ∀ a ∈ ({j, k} : Set (Fin q)), Tendsto (fun ω : E => ‖ω‖ ^ P.γ a * P.Dℓ P.θ0 P.η0 ω (Pi.single a 1) -
      σ a (‖ω‖⁻¹ • ω)) (Bornology.cobounded E) (𝓝 0))
    (hjk : P.γ j + P.γ k < d)
    {K : ℕ → ℕ} {x : ∀ n, Fin (K n) → E} (hx : ∀ n, Function.Injective (x n))
    {h : ℕ → ℝ} (hh : ∀ n, 0 < h n) (hh0 : Tendsto h atTop (𝓝 0)) (r : ∀ n, Fin (K n) → Fin p)
    (lam : ∀ n, Fin (K n) → Fin d → ℤ) (hxe : ∀ n i, x n i = WithLp.toLp 2 (Pat.tpt (h n) (r n i) (lam n i)))
    (hxD : ∀ n i, x n i ∈ Dd)
    (hfull : ∀ n r₀ l, (WithLp.toLp 2 (Pat.tpt (h n) r₀ l) : E) ∈ interior Dd → ∃ i, r n i = r₀ ∧ lam n i = l) :
    let vD : ℝ := (volume (closure Dd)).toReal
    let Ip : ℕ → Fin q → Fin q → ℝ := fun n a b => Pat.Iper vD (h n) P.f0L P.g0L a b
    let κ : ℝ := kappa_56n Pat vD P.s (P.γ j) (P.γ k) (σ j) (σ k)
    Tendsto (fun n => (K n : ℝ) * h n ^ d) atTop (𝓝 vD) ∧
    ((∀ w, (trInf_56n Pat P.s (P.γ j) (P.γ k) (σ j) (σ k) w).im = 0) ∧
      IntegrableOn (fun w => (trInf_56n Pat P.s (P.γ j) (P.γ k) (σ j) (σ k) w).re) (Pat.cell 1)) ∧
    Tendsto (fun n => (K n : ℝ) ^ (-(1 - (P.γ j + P.γ k) / d)) * Ip n j k) atTop (𝓝 κ) ∧
    (2 * P.γ j < d → 2 * P.γ k < d → (∀ a, 2 * P.γ a ≤ d) →
      ∀ CB : ℝ, 0 ≤ CB →
      (∀ y : E, DifferentiableAt ℝ (fun y => Real.exp (P.ℓ P.θ0 P.η0 y)) y) →
      (∀ y : E, ‖fderiv ℝ (fun y => Real.exp (P.ℓ P.θ0 P.η0 y)) y‖ ≤
        CB * (1 + ‖y‖)⁻¹ * Real.exp (P.ℓ P.θ0 P.η0 y)) →
      (∀ a, ∀ y : E, DifferentiableAt ℝ
        (fun y => P.Dℓ P.θ0 P.η0 y (Pi.single a 1) * Real.exp (P.ℓ P.θ0 P.η0 y)) y) →
      (∀ a, ∀ y : E, ‖fderiv ℝ (fun y => P.Dℓ P.θ0 P.η0 y (Pi.single a 1) * Real.exp (P.ℓ P.θ0 P.η0 y)) y‖ ≤
        CB * wN (P.γ a) ‖y‖ * (1 + ‖y‖)⁻¹ * Real.exp (P.ℓ P.θ0 P.η0 y)) →
      (∃ cA, 0 < cA ∧ ∀ᶠ n in atTop, ∀ a,
        cA * ∫ ω in Pat.cell (h n), wN (P.γ a) ‖(WithLp.toLp 2 ω : E)‖ ^ 2 ≤ Ip n a a) →
      ∀ Γ : Matrix (Fin q) (Fin q) ℝ, Γ.PosDef →
      (∀ a b, Tendsto (fun n => Ip n a a ^ (-(1 : ℝ) / 2) * Ip n a b * Ip n b b ^ (-(1 : ℝ) / 2)) atTop
        (𝓝 (Γ a b))) →
      Tendsto (fun n => (K n : ℝ) ^ (-(1 - (P.γ j + P.γ k) / d)) * (Pe).Iθ K x hx n j k) atTop (𝓝 κ)) := by
  intro vD Ip κ
  obtain ⟨a1, a2, a3, -⟩ := prop_gdpattern_paper_56n P hR hΘc hΘcv hΘU hΘ hd Pat hD hp hDb hfr hDi hcf hf hσ hjk hx hh hh0 r lam hxe hxD hfull
  refine ⟨a1, a2, a3, fun hj hk hγ CB hCB h1 h2 h3 h4 hC Γ hΓ hW => ?_⟩
  obtain ⟨n₁, hn₁⟩ := eventually_atTop.1 (hh0.eventually (ge_mem_nhds one_pos))
  have key := (prop_gdpattern_paper_56n P hR hΘc hΘcv hΘU hΘ hd Pat hD hp hDb hfr hDi hcf hf hσ hjk
    (K := fun n => K (n + n₁)) (x := fun n => x (n + n₁)) (fun n => hx (n + n₁)) (h := fun n => h (n + n₁))
    (fun n => hh _) (hh0.comp (tendsto_add_atTop_nat n₁)) (fun n => r (n + n₁)) (fun n => lam (n + n₁))
    (fun n => hxe _) (fun n => hxD _) (fun n => hfull _)).2.2.2 hj hk (fun n => hn₁ _ (Nat.le_add_left _ _)) hγ CB hCB
    h1 h2 h3 h4 (by
      obtain ⟨cA, hcA, hE⟩ := hC
      exact ⟨cA, hcA, (tendsto_add_atTop_nat n₁).eventually hE⟩) Γ hΓ
    (fun a b => (hW a b).comp (tendsto_add_atTop_nat n₁))
  exact (tendsto_add_atTop_iff_nat (f := fun n => (K n : ℝ) ^ (-(1 - (P.γ j + P.γ k) / d)) * (Pe).Iθ K x hx n j k) n₁).1 key
end Main
end P1ScoreLocal'
open scoped ComplexOrder in
/-- the limit constant is a genuine one: G_inf(w) is positive definite for w ≠ 0 in the cell -/
theorem Ginf_posDef_56n {d p : ℕ} (Pat : PerPattern d p) (hD : Pat.Distinct) {s : ℝ} (hs : (d:ℝ) < s)
    {w : Fin d → ℝ} (hw : w ∈ Pat.cell 1) (h0 : w ≠ 0) : (Ginf_56n Pat s w).PosDef := by
  rw [Ginf_eq_56n]
  exact Pat.G_posDef hD one_ne_zero (Pat.summable_als_rpow_56n hs hw h0)
    fun k => Real.rpow_pos_of_pos (nE_pos (Pat.als_ne_zero_56n hw h0 k)) _
open scoped ComplexOrder in
/-- normalisation check: sigma = 1, gamma = 0 gives trace p -/
theorem trInf_scale_56n {d p : ℕ} (Pat : PerPattern d p) (hD : Pat.Distinct) {s : ℝ} (hs : (d:ℝ) < s)
    {w : Fin d → ℝ} (hw : w ∈ Pat.cell 1) (h0 : w ≠ 0) :
    trInf_56n Pat s 0 0 (fun _ => 1) (fun _ => 1) w = p := by
  have h := Ginf_posDef_56n Pat hD hs hw h0
  have e : Minf_56n Pat s 0 (fun _ => 1) w = Ginf_56n Pat s w := by
    ext r r'; simp [Minf_56n, Ginf_56n]
  have hu : IsUnit (Ginf_56n Pat s w).det := (Matrix.isUnit_iff_isUnit_det _).1 h.isUnit
  simp only [trInf_56n, e]
  rw [Matrix.nonsing_inv_mul _ hu, Matrix.one_mul, Matrix.nonsing_inv_mul _ hu]; simp

end MLEJets.Bridge
