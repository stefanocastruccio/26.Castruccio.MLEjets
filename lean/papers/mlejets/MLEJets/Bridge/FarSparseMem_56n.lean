import MLEJets.Bridge.FarSparse_56c
import MLEJets.Bridge.FarBrackets_56c
open Real MeasureTheory Matrix GaussianLean GaussianLean.Taper Metric Filter Topology
namespace MLEJets.Far56c
/-- the densities `f_p` and the upper brackets lie in one class `𝒢_h` (constants uniform) -/
theorem RevM_mem {d q : ℕ} [NeZero d] (iβ : Fin q) {βlo βhi c C : ℝ} (hc : 0 < c) (hC : 0 < C) (hβ : (d : ℝ) / 2 < βlo) :
    ∃ ρ₀ > (0 : ℝ), ∃ c₁ > (0 : ℝ), ∃ C₁ > (0 : ℝ), ∀ (noise : Option (Fin q)) (P' : Set (Fin q → ℝ))
      (f : (Fin q → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ), FarSetting iβ noise P' f βlo βhi c C →
      (∀ p ∈ P', ClassGh d βlo βhi c C (f p)) ∧
      ∀ (pQ : Fin q → ℝ) (ρ : ℝ), 0 < ρ → ρ ≤ ρ₀ → cube pQ ρ ⊆ P' →
        ClassGh d βlo βhi c₁ C₁ (br f pQ (C4 q C * ρ)) := by
  obtain ⟨ρ₁, h1, c₁, hc₁, C₁, hC₁, H⟩ := far_brackets_i_paper_56c (d := d) (βhi := βhi) iβ hc hC hβ
  have h4 := C4_pos iβ hC
  have hb : bMin d βlo < βlo := by unfold bMin; linarith
  refine ⟨min ρ₁ ((βlo - bMin d βlo) / C4 q C), lt_min h1 (div_pos (by linarith) h4), c₁, hc₁, C₁, hC₁,
    fun noise P' f S => ⟨fun p hp => ⟨p iβ, hb.le.trans (S.range p hp).1, (S.range p hp).2, S.even p hp, S.cont p hp,
      S.lower p hp, S.upper p hp, S.c1 p hp, S.grad p hp⟩, fun pQ ρ hρ hρ0 hQ => ?_⟩⟩
  have h2 := hρ0.trans (min_le_right _ _)
  rw [le_div_iff₀ h4] at h2
  have hpQ := S.range pQ (hQ (mem_closedBall_self (by positivity)))
  obtain ⟨e1, e2, e3, e4⟩ := (H noise P' f S pQ ρ hρ (hρ0.trans (min_le_left _ _)) hQ).2.2 1 (Or.inl rfl)
  simp only [one_mul] at e1 e2 e3 e4
  have h5 : 0 < C4 q C * ρ := by positivity
  exact ⟨pQ iβ - C4 q C * ρ / 2, by nlinarith [hpQ.1], by linarith [hpQ.2], e1, e2, fun ω => (e3 ω).1, fun ω => (e3 ω).2,
    fun ω h => (e4 ω h).1, fun ω h => (e4 ω h).2⟩
end MLEJets.Far56c
