import MLEJets.GridTaper.Companion5bHSsFluct
/-!
# Companion Theorem 5(b), HSs step (d): log-precise gridded bounds for `r ≤ 3`

Extends `Companion5bSharpB` (`env_split`, `gridB_upper_log`, `gridB_iter_upper_log`, there `r ≤ 2`) to `r ≤ 3`
(the third `β`-derivative of `B^h_j`, needed for the second-order Taylor step of part (A)); `AssD.symbol_log`
already covers `r ≤ 3`. The price is `3ε` instead of `2ε` in the exponent margin.
-/

open MeasureTheory ProbabilityTheory Filter GaussianLean Metric Matrix AsymptoticStats Set
open scoped Real Topology

noncomputable section

namespace Microergodic.C5b

/-- **Envelope splitting, `r ≤ 3`**: for `u, y ≥ 1`, `0 ≤ ρ ≤ ρ₀`, `ε > 0`,
`u^{2ρ}(1+log u)^r ≤ (1+1/ε)³·y^{2ρ}(1+log y)^r·(1+(u/y)^{2ρ₀+3ε})`. -/
lemma env_split3 {u y ρ ρ₀ ε : ℝ} {r : ℕ} (hu : 1 ≤ u) (hy : 1 ≤ y) (hρ : 0 ≤ ρ) (hρ₀ : ρ ≤ ρ₀)
    (hε : 0 < ε) (hr : r ≤ 3) :
    u ^ (2 * ρ) * (1 + Real.log u) ^ r ≤
      (1 + 1 / ε) ^ 3 * (y ^ (2 * ρ) * (1 + Real.log y) ^ r) * (1 + (u / y) ^ (2 * ρ₀ + 3 * ε)) := by
  have hy0 : 0 < y := by linarith
  have hu0 : 0 < u := by linarith
  have hK1 : 1 ≤ (1 + 1 / ε) ^ 3 := one_le_pow₀ (by have : 0 ≤ 1 / ε := by positivity
                                                    linarith)
  have hLy : 1 ≤ 1 + Real.log y := by have := Real.log_nonneg hy; linarith
  have hLu : 0 ≤ 1 + Real.log u := by have := Real.log_nonneg hu; linarith
  have hP : 0 ≤ y ^ (2 * ρ) * (1 + Real.log y) ^ r := by positivity
  have ht0 : 0 ≤ (u / y) ^ (2 * ρ₀ + 3 * ε) := by positivity
  rcases le_or_gt u y with h | h
  · have h1 : u ^ (2 * ρ) ≤ y ^ (2 * ρ) := Real.rpow_le_rpow hu0.le h (by linarith)
    have h2 : (1 + Real.log u) ^ r ≤ (1 + Real.log y) ^ r :=
      pow_le_pow_left₀ hLu (by linarith [Real.log_le_log hu0 h]) r
    calc u ^ (2 * ρ) * (1 + Real.log u) ^ r ≤ y ^ (2 * ρ) * (1 + Real.log y) ^ r :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = 1 * (y ^ (2 * ρ) * (1 + Real.log y) ^ r) * 1 := by ring
      _ ≤ _ := by gcongr; linarith
  · set t := u / y
    have ht : 1 ≤ t := by rw [le_div_iff₀ hy0]; linarith
    have hut : u = y * t := by simp only [t]; field_simp
    have hL0 : 0 ≤ Real.log t := Real.log_nonneg ht
    have hLy0 : 0 ≤ Real.log y := Real.log_nonneg hy
    have e1 : u ^ (2 * ρ) = y ^ (2 * ρ) * t ^ (2 * ρ) := by
      rw [hut, Real.mul_rpow hy0.le (by linarith)]
    have h1 : t ^ (2 * ρ) ≤ t ^ (2 * ρ₀) := Real.rpow_le_rpow_of_exponent_le ht (by linarith)
    have hlog : 1 + Real.log u ≤ (1 + Real.log y) * ((1 + 1 / ε) * t ^ ε) := by
      have e : Real.log u = Real.log y + Real.log t := by
        rw [hut, Real.log_mul hy0.ne' (by linarith)]
      have h3 := one_add_log_le_rpow' ht hε
      calc 1 + Real.log u ≤ (1 + Real.log y) * (1 + Real.log t) := by rw [e]; nlinarith
        _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by linarith)
    have hε1 : 1 ≤ 1 + 1 / ε := by have : 0 ≤ 1 / ε := by positivity
                                   linarith
    have hb1 : 1 ≤ (1 + 1 / ε) * t ^ ε := one_le_mul_of_one_le_of_one_le hε1 (Real.one_le_rpow ht hε.le)
    have h4 : (1 + Real.log u) ^ r ≤ (1 + Real.log y) ^ r * ((1 + 1 / ε) * t ^ ε) ^ 3 := by
      calc (1 + Real.log u) ^ r ≤ ((1 + Real.log y) * ((1 + 1 / ε) * t ^ ε)) ^ r := pow_le_pow_left₀ hLu hlog r
        _ = (1 + Real.log y) ^ r * ((1 + 1 / ε) * t ^ ε) ^ r := mul_pow _ _ _
        _ ≤ _ := by gcongr
    have e2 : ((1 + 1 / ε) * t ^ ε) ^ 3 = (1 + 1 / ε) ^ 3 * t ^ (3 * ε) := by
      rw [mul_pow, ← Real.rpow_natCast (t ^ ε), ← Real.rpow_mul (by linarith)]; push_cast; ring_nf
    have e3 : t ^ (2 * ρ₀) * t ^ (3 * ε) = t ^ (2 * ρ₀ + 3 * ε) := (Real.rpow_add (by linarith) _ _).symm
    calc u ^ (2 * ρ) * (1 + Real.log u) ^ r
        ≤ y ^ (2 * ρ) * t ^ (2 * ρ₀) * ((1 + Real.log y) ^ r * ((1 + 1 / ε) * t ^ ε) ^ 3) := by
          rw [e1]; gcongr
      _ = (1 + 1 / ε) ^ 3 * (y ^ (2 * ρ) * (1 + Real.log y) ^ r) * (t ^ (2 * ρ₀) * t ^ (3 * ε)) := by
          rw [e2]; ring
      _ ≤ _ := by rw [e3]; gcongr; linarith

end Microergodic.C5b

namespace Microergodic.GridModelPaper

open Microergodic.C5b

variable {d J : ℕ} {D : GridDesign d J} {f : Freq d → ℝ} {μ : Fin (J + 1) → ℝ} {e : Fin (J + 1) → Freq d → ℝ}
  {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR : ℝ}

/-- **Window upper bound for log-weighted envelopes**, uniformly in `0 ≤ ρ ≤ ρ₀` and `r ≤ 3`:
`|g| ≤ A u^{-s}·u^{2ρ}(1+log u)^r` (`u = 1+|ω|`) gives `|B^h_g(k)| ≤ A C X^{-s}·X^{2ρ}(1+log X)^r`. -/
theorem gridB_upper_log3 (M : GridModelPaper D f μ e β γ γR) {s ρ₀ ε : ℝ} (hρ₀ : 0 ≤ ρ₀) (hε : 0 < ε)
    (hsd : (d : ℝ) < s - (2 * ρ₀ + 3 * ε)) :
    ∃ C ≥ 0, ∀ N, D.h N ≤ min 1 ((2 - D.c) * π) → ∀ (g : Freq d → ℝ) (A ρ : ℝ) (r : ℕ), 0 ≤ ρ → ρ ≤ ρ₀ →
      r ≤ 3 → 0 ≤ A → Integrable g →
      (∀ ω, |g ω| ≤ A * (1 + ‖ω‖) ^ (-s) * ((1 + ‖ω‖) ^ (2 * ρ) * (1 + Real.log (1 + ‖ω‖)) ^ r)) →
      ∀ k : Freq d, ‖k‖ ≤ D.c * π / D.h N →
        |gridB g D.χ (D.h N) (D.t N) k| ≤
          A * C * (1 + ‖k‖) ^ (-s) * ((1 + ‖k‖) ^ (2 * ρ) * (1 + Real.log (1 + ‖k‖)) ^ r) := by
  set θ := 2 * ρ₀ + 3 * ε
  have hθ : 0 ≤ θ := by positivity
  have hs1 : (d : ℝ) < s := by linarith
  obtain ⟨C1, hC1, h1⟩ := M.gridB_upper hs1
  obtain ⟨C2, hC2, h2⟩ := M.gridB_upper hsd
  set K := (1 + 1 / ε) ^ 3
  have hK : 0 ≤ K := by positivity
  refine ⟨K * (C1 + C2), by positivity, ?_⟩
  intro N hN g A ρ r hρ hρρ hr hA hg hgA k hk
  set y := 1 + ‖k‖
  have hy : 1 ≤ y := by simp only [y]; linarith [norm_nonneg k]
  have hy0 : 0 < y := by linarith
  set P := y ^ (2 * ρ) * (1 + Real.log y) ^ r
  have hP : 0 ≤ P := by
    have := Real.log_nonneg hy
    positivity
  set E1 : Freq d → ℝ := fun ω => A * K * P * (1 + ‖ω‖) ^ (-s)
  set E2 : Freq d → ℝ := fun ω => A * K * P * y ^ (-θ) * (1 + ‖ω‖) ^ (-(s - θ))
  have hE1 : Integrable E1 := (integrable_bracket hs1).const_mul _
  have hE2 : Integrable E2 := (integrable_bracket hsd).const_mul _
  have hpt : ∀ ω, |g ω| ≤ E1 ω + E2 ω := by
    intro ω
    set u := 1 + ‖ω‖
    have hu : 1 ≤ u := by simp only [u]; linarith [norm_nonneg ω]
    have hu0 : 0 < u := by linarith
    have hsp := env_split3 hu hy hρ hρρ hε hr (r := r)
    have e : u ^ (-s) * (u / y) ^ θ = y ^ (-θ) * u ^ (-(s - θ)) := by
      rw [Real.div_rpow hu0.le hy0.le, Real.rpow_neg hy0.le θ, Real.rpow_neg hu0.le, Real.rpow_neg hu0.le,
        Real.rpow_sub hu0]
      field_simp
    calc |g ω| ≤ A * u ^ (-s) * (u ^ (2 * ρ) * (1 + Real.log u) ^ r) := hgA ω
      _ ≤ A * u ^ (-s) * (K * P * (1 + (u / y) ^ θ)) := by gcongr
      _ = A * K * P * u ^ (-s) + A * K * P * (u ^ (-s) * (u / y) ^ θ) := by ring
      _ = E1 ω + E2 ω := by rw [e]; simp only [E1, E2, u]; ring
  have hgw : |gridB g D.χ (D.h N) (D.t N) k| ≤
      gridB E1 D.χ (D.h N) (D.t N) k + gridB E2 D.χ (D.h N) (D.t N) k := by
    rw [M.gridB_eq N hg, M.gridB_eq N hE1, M.gridB_eq N hE2,
      ← integral_add (integrable_mul_wQ_modW hE1 _ _ _) (integrable_mul_wQ_modW hE2 _ _ _)]
    refine (abs_integral_le_integral_abs).trans (integral_mono ?_ ?_ fun ω => ?_)
    · exact (integrable_mul_wQ_modW hg _ _ _).abs
    · exact (integrable_mul_wQ_modW hE1 _ _ _).add (integrable_mul_wQ_modW hE2 _ _ _)
    · simp only
      rw [abs_mul, abs_of_nonneg (wQ_nonneg _ _ _), ← add_mul]
      exact mul_le_mul_of_nonneg_right (hpt ω) (wQ_nonneg _ _ _)
  have hb1 := h1 N hN E1 (A * K * P) hE1
    (fun ω => by rw [abs_of_nonneg (by simp only [E1]; positivity)]) k hk
  have hb2 := h2 N hN E2 (A * K * P * y ^ (-θ)) hE2
    (fun ω => by rw [abs_of_nonneg (by simp only [E2]; positivity)]) k hk
  have e2 : A * K * P * y ^ (-θ) * C2 * y ^ (-(s - θ)) = A * K * P * C2 * y ^ (-s) := by
    have : y ^ (-θ) * y ^ (-(s - θ)) = y ^ (-s) := by rw [← Real.rpow_add hy0]; ring_nf
    calc _ = A * K * P * C2 * (y ^ (-θ) * y ^ (-(s - θ))) := by ring
      _ = _ := by rw [this]
  calc |gridB g D.χ (D.h N) (D.t N) k|
      ≤ |gridB E1 D.χ (D.h N) (D.t N) k| + |gridB E2 D.χ (D.h N) (D.t N) k| :=
        hgw.trans (add_le_add (le_abs_self _) (le_abs_self _))
    _ ≤ A * K * P * C1 * y ^ (-s) + A * K * P * C2 * y ^ (-s) := add_le_add hb1 (hb2.trans_eq e2)
    _ = _ := by simp only [P]; ring

end Microergodic.GridModelPaper

namespace Microergodic.C5b

variable {d J : ℕ} {D : GridDesign d J} {bβ eβ ℓ : ℝ → Fin (J + 1) → Freq d → ℝ} {f : Freq d → ℝ}
  {μ : Fin (J + 1) → ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR lo hi : ℝ}

/-- **Log-precise uniform upper bound for the gridded `∂^r_β b_j(·;x)`**, `r ≤ 3`, `|x-β| ≤ ρ₀`:
`|B^h(∂^r_β b_j(·;x))(k)| ≤ C X^{-(2β+γ_j)}·X^{2|x-β|}(1+log X)^r`, `X = 1+|k|`. -/
theorem gridB_iter_upper_log3 (Mo : GridModelPaper (withBasis D (bβ β)) f μ (eβ β) β γ γR)
    (A : AssD bβ eβ ℓ lo hi β γ γR) {ρ₀ ε : ℝ} (hρ₀ : 0 ≤ ρ₀) (hε : 0 < ε) (hlo : lo < β - ρ₀)
    (hhi : β + ρ₀ < hi) (hd : (d : ℝ) < 2 * (β - ρ₀) - 3 * ε) (j : Fin (J + 1)) :
    ∃ C, 0 ≤ C ∧ ∀ N, D.h N ≤ min 1 ((2 - D.c) * π) → ∀ x ∈ Icc (β - ρ₀) (β + ρ₀), ∀ r ≤ 3, ∀ k ∈ D.K N,
      |gridB (fun ω => iteratedDeriv r (fun b => bβ b j ω) x) D.χ (D.h N) (D.t N) (freqPt D.L k)| ≤
        C * (1 + ‖freqPt D.L k‖) ^ (-(2 * β + γ j)) *
          ((1 + ‖freqPt D.L k‖) ^ (2 * |x - β|) * (1 + Real.log (1 + ‖freqPt D.L k‖)) ^ r) := by
  have hγ : ∀ j, 0 ≤ γ j := Mo.gamma_nonneg
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hβ0 : 0 ≤ β - ρ₀ := by linarith
  obtain ⟨K, hK0, hK⟩ := A.symbol_log hγ hρ₀ hβ0 hlo hhi j
  have hγj := hγ j
  obtain ⟨C, hC0, hC⟩ := Mo.gridB_upper_log3 (s := 2 * β + γ j) hρ₀ hε (by linarith)
  obtain ⟨C₀, hC₀0, hC₀⟩ := A.symbol_unif hγ hlo hhi hε (by linarith) j
  have hsd : (d : ℝ) < 2 * (β - ρ₀) + γ j - ε := by linarith
  refine ⟨K * C, mul_nonneg hK0 hC0, fun N hN x hx r hr k hk => ?_⟩
  have hxI : x ∈ Ioo lo hi := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hint : Integrable fun ω => iteratedDeriv r (fun b => bβ b j ω) x :=
    ((integrable_bracket hsd).const_mul C₀).mono'
      (A.iterDeriv_measurable j r (by omega) x hxI).aestronglyMeasurable
      (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hC₀ x hx r (by omega) ω)
  have hxβ : |x - β| ≤ ρ₀ := abs_sub_le_iff.2 ⟨by linarith [hx.2], by linarith [hx.1]⟩
  exact hC N hN _ K |x - β| r (abs_nonneg _) hxβ hr hK0 hint (fun ω => hK x hx r (by omega) ω)
    (freqPt D.L k) (Mo.norm_freq_le hk)

end Microergodic.C5b
