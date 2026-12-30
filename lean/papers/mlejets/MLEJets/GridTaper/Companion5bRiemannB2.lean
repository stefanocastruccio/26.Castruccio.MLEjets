import MLEJets.GridTaper.Companion5bRiemannB
/-!
# Companion Theorem 5(b): scaled Gram entries of the extended regressors involving `λ^h_N`

With `R = cπ/h` (`app:gridbeta`, Riemann sums with the log weight; via the library's `cross_tendsto_ev`):
* `gram_scaled_cross`: `R^{-(d-γ_i)} ∑_k a^h_i(k)λ^h_N(k) → (L/2π)^d ∫_{B₁} F_i F_β / 2` for every `i`;
* `gram_scaled_ll`: `R^{-d} D^e_{N,ββ} → (L/2π)^d ∫_{B₁} F_β² / 2`.
-/

open MeasureTheory ProbabilityTheory Filter GaussianLean Metric Matrix
open scoped Real Topology

noncomputable section

namespace Microergodic.C5b

variable {d J : ℕ} {D : GridDesign d J} {bβ eβ ℓ : ℝ → Fin (J + 1) → Freq d → ℝ} {f : Freq d → ℝ}
  {μ : Fin (J + 1) → ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR lo hi : ℝ}

/-- The regressor `a^h_i` in the form required by `cross_tendsto_ev` (as in `gram_scaled_tendsto`). -/
lemma a_eta_form (Mo : GridModelPaper (withBasis D (bβ β)) f μ (eβ β) β γ γR) (i : Fin (J + 1)) :
    ∃ η : (Fin d → ℤ) → ℝ, Tendsto η cofinite (𝓝 0) ∧
      ∀ᶠ N in atTop, ∀ m ∈ GaussianLean.freqSet d D.L D.K₀ (D.c * π / D.h N),
        |aE D bβ N μ β m i.castSucc - (D.c * π / D.h N)⁻¹ ^ γ i *
            GridModelPaper.prof (withBasis D (bβ β)) (eβ β) β γ i ((D.c * π / D.h N)⁻¹ • freqPt D.L m)| ≤
          |η m| * ‖freqPt D.L m‖ ^ (-γ i) * (D.c * π / D.h N)⁻¹ ^ (γ i - γ i) := by
  obtain ⟨η, hη, ha⟩ := Mo.a_smooth_eta i
  refine ⟨η, hη, Eventually.of_forall fun N m hm => ?_⟩
  have hmK : m ∈ (withBasis D (bβ β)).K N := by rw [Mo.K_eq]; exact hm
  have e : (D.c * π / D.h N)⁻¹ ^ γ i *
      GridModelPaper.prof (withBasis D (bβ β)) (eβ β) β γ i ((D.c * π / D.h N)⁻¹ • freqPt D.L m) =
      ‖freqPt D.L m‖ ^ (-γ i) * gDir (eβ β) β γ i (D.h N • freqPt D.L m) := Mo.prof_scale N i m hmK
  rw [aE_castSucc, e, sub_self, Real.rpow_zero, mul_one]
  exact ha N m hmK

theorem gram_scaled_cross (R : RegC2 bβ eβ f lo hi)
    (Mo : GridModelPaper (withBasis D (bβ β)) f μ (eβ β) β γ γR) (A : AssD bβ eβ ℓ lo hi β γ γR)
    (i : Fin (J + 1)) :
    Tendsto (fun N => (D.c * π / D.h N)⁻¹ ^ ((d : ℝ) - (γ i + 0)) *
        gramOn (D.K N) (aE D bβ N μ β) i.castSucc (Fin.last _)) atTop
      (𝓝 ((D.L / (2 * π)) ^ d *
        (∫ u in closedBall (0 : Freq d) 1, GridModelPaper.prof (withBasis D (bβ β)) (eβ β) β γ i u * profB D eβ ℓ μ β u) / 2)) := by
  obtain ⟨Ai, hAi, hci, hbi, hei⟩ := Mo.prof_props i
  obtain ⟨Ab, hAb, hcb, hbb, heb⟩ := profB_props Mo A
  obtain ⟨ηi, hηi, hgi⟩ := a_eta_form Mo i
  obtain ⟨ηb, hηb, hgb⟩ := lamErr_eta R Mo A
  have hr : 0 < D.c * π := mul_pos Mo.design.c_pos Real.pi_pos
  have hd : (0 : ℝ) < d := by exact_mod_cast Mo.d_pos
  have hlt : γ i + (d : ℝ) / 4 < d := by linarith [Mo.gamma_le i]
  have h := cross_tendsto_ev Mo.d_pos Mo.design.L_pos Mo.design.K0_pos
    (fun N => div_pos hr (Mo.design.h_pos N)) Mo.R_tendsto hAi hAb (Mo.gamma_nonneg i) (by positivity) hlt
    hci hcb hbi hbb hei heb hηi hηb hgi hgb
  refine h.congr fun N => ?_
  rw [gramOn_apply', show D.K N = _ from Mo.K_eq N]
  rfl

theorem gram_scaled_ll (R : RegC2 bβ eβ f lo hi)
    (Mo : GridModelPaper (withBasis D (bβ β)) f μ (eβ β) β γ γR) (A : AssD bβ eβ ℓ lo hi β γ γR) :
    Tendsto (fun N => (D.c * π / D.h N)⁻¹ ^ ((d : ℝ) - (0 + 0)) *
        gramDiag (D.K N) (aE D bβ N μ β) (Fin.last _)) atTop
      (𝓝 ((D.L / (2 * π)) ^ d * (∫ u in closedBall (0 : Freq d) 1, profB D eβ ℓ μ β u * profB D eβ ℓ μ β u) / 2)) := by
  obtain ⟨Ab, hAb, hcb, hbb, heb⟩ := profB_props Mo A
  obtain ⟨ηb, hηb, hgb⟩ := lamErr_eta R Mo A
  have hr : 0 < D.c * π := mul_pos Mo.design.c_pos Real.pi_pos
  have hd : (0 : ℝ) < d := by exact_mod_cast Mo.d_pos
  have hlt : (d : ℝ) / 4 + (d : ℝ) / 4 < d := by linarith
  have h := cross_tendsto_ev Mo.d_pos Mo.design.L_pos Mo.design.K0_pos
    (fun N => div_pos hr (Mo.design.h_pos N)) Mo.R_tendsto hAb hAb (by positivity) (by positivity) hlt
    hcb hcb hbb hbb heb heb hηb hηb hgb hgb
  refine h.congr fun N => ?_
  rw [show D.K N = _ from Mo.K_eq N]
  simp only [gramDiag, sq]
  rfl

end Microergodic.C5b
