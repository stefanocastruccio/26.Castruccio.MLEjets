import MLEJets.Bridge.SemiparLanIA_55n

/-! (see `VERIFICATION.md`) -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace MLEJets.Bridge
open MeasureTheory Filter Topology Set Real Matrix GaussianLean GaussianLean.Skeleton.LK Metric
theorem abs_ratio_lan_55n {q : ℕ} {N : Type*} {K : ℕ → ℕ} (D : (ℕ → Fin q → ℝ) → CovData K q N) (o Δ : ℕ → Fin q → ℝ)
    (e η1 : N) (h0 : ∀ Δ, (D Δ).η₀ = e)
    (hI : ∀ Δ n η, (D Δ).info n η = diagonal (Δ n) * (D o).info n η * diagonal (Δ n))
    (hs : ∀ Δ n ω a, (D Δ).score n e ω a = Δ n a * (D o).score n e ω a)
    (hS : ∀ (Δ Δ' : ℕ → Fin q → ℝ) n u v, (∀ a, Δ' n a * u a = Δ n a * v a) → (D Δ').Sig n u e = (D Δ).Sig n v e)
    (hΔ : ∀ n a, Δ n a = 1 / √((D o).info n e a a)) {c : ℝ} (hc : 0 < c)
    (hlow : ∀ᶠ n in atTop, ∀ v, c * (v ⬝ᵥ v) ≤ quad ((D Δ).info n e) v)
    (hΓ : ∀ i j, Tendsto (fun n => (D Δ).info n η1 i j - (D Δ).info n e i j) atTop (𝓝 0))
    (hL : LANAt (D Δ).toExper e) (hZ : ScoreCLT (D Δ).toExper) :
    (∀ a, Tendsto (fun n => (1 / √((D o).info n η1 a a)) / Δ n a) atTop (𝓝 1)) ∧
    LANAt (D fun n a => 1 / √((D o).info n η1 a a)).toExper e ∧
    ScoreCLT (D fun n a => 1 / √((D o).info n η1 a a)).toExper := by
  have hd : ∀ n η a, (D Δ).info n η a a = Δ n a ^ 2 * (D o).info n η a a := by
    intro n η a
    have := congrFun (congrFun (hI Δ n η) a) a
    rw [mul_diagonal, diagonal_mul] at this
    exact this.trans (by ring)
  obtain ⟨h1, h2⟩ := ratio_real_55n Δ (fun n a => (D o).info n e a a) (fun n a => (D o).info n η1 a a) hc hΔ
    (by
      filter_upwards [hlow] with n h a
      have h1 := h (Pi.single a 1)
      have h2 : quad ((D Δ).info n e) (Pi.single a 1) = (D Δ).info n e a a := by simp [quad]
      rw [h2, hd n e a] at h1
      simpa using h1)
    (fun a => (hΓ a a).congr fun n => by rw [hd n η1 a, hd n e a])
  refine ⟨h1, lan_rescale_gen_55n (D Δ) _ e (h0 _) (h0 _) Δ _ h2 (fun n u v h => hS _ _ n u v h) ?_ ?_ hL hZ⟩
  · intro n u v h ω
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hs, hs Δ]
    linear_combination ((D o).score n e ω a) * h a
  · intro n u v h
    rw [hI, hI Δ]
    simp only [quad, dotProduct, mulVec, diagonal_mul, mul_diagonal, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have a1 := h i
    have a2 := h j
    linear_combination ((D o).info n e i j) * (1 / √((D o).info n η1 j j) * u j) * a1 + ((D o).info n e i j) * (Δ n i * v i) * a2
end MLEJets.Bridge
