import MLEJets.GridTaper.Companion5bScoreDecomp
/-!
# Companion Theorem 5(b), HSs: log-precise gridded bounds uniform near `β`

(supplement `app:unknownbeta`, Proposition `onestep`, steps (b)-(d): "`|k|^{±2|β'-β|} ≤ N^{2|δβ|} → 1`".)
The crude bounds of `Companion5bG1` lose a fixed power `|k|^θ`; here the loss is exactly `X^{2|x-β|}(1+log X)^r`,
`X = 1+|k|`, with constants uniform in `|x-β| ≤ ρ₀`:

* `env_split`: `u^{2ρ}(1+log u)^r ≤ (1+1/ε)²·y^{2ρ}(1+log y)^r·(1+(u/y)^{2ρ₀+2ε})` (`u, y ≥ 1`, `ρ ≤ ρ₀`, `r ≤ 2`);
* `GridModelPaper.gridB_upper_log`: window upper bound for log-weighted envelopes
  `|g| ≤ A u^{-s}u^{2ρ}(1+log u)^r ⇒ |B^h_g(k)| ≤ ACX^{-s}X^{2ρ}(1+log X)^r` (two fixed-exponent envelopes);
* `AssD.symbol_log`: `|∂^r_β b_j(ω;x)| ≤ K u^{-(2β+γ_j)}u^{2|x-β|}(1+log u)^r`;
* **`gridB_iter_upper_log`**: `|∂^r B_j(k;x)| ≤ C X^{-(2β+γ_j)}X^{2|x-β|}(1+log X)^r`, `r ≤ 2`;
* `window_lower_unif`, **`Bh0_lower_log`**: `B_0(k;x) ≥ c X^{-2β}X^{-2|x-β|}`;
* **`rpow_pilot_le_two`**: eventually `X^{2ρ} ≤ 2` for `0 ≤ ρ ≤ |r_N|`, `k ∈ 𝒦_N` (`r_N log N → 0`).
-/

open MeasureTheory ProbabilityTheory Filter GaussianLean Metric Matrix AsymptoticStats Set
open scoped Real Topology

noncomputable section

namespace Microergodic.C5b

/-- `1 + log t ≤ (1+1/ε)t^ε` for `t ≥ 1`. -/
lemma one_add_log_le_rpow' {t ε : ℝ} (ht : 1 ≤ t) (hε : 0 < ε) : 1 + Real.log t ≤ (1 + 1 / ε) * t ^ ε := by
  have h1 := Real.log_le_rpow_div (by linarith : (0 : ℝ) ≤ t) hε
  have h2 : 1 ≤ t ^ ε := Real.one_le_rpow ht hε.le
  have e : (1 + 1 / ε) * t ^ ε = t ^ ε + t ^ ε / ε := by field_simp
  rw [e]; linarith

/-- **Envelope splitting**: for `u, y ≥ 1`, `0 ≤ ρ ≤ ρ₀`, `ε > 0`, `r ≤ 2`,
`u^{2ρ}(1+log u)^r ≤ (1+1/ε)²·y^{2ρ}(1+log y)^r·(1+(u/y)^{2ρ₀+2ε})`. -/
lemma env_split {u y ρ ρ₀ ε : ℝ} {r : ℕ} (hu : 1 ≤ u) (hy : 1 ≤ y) (hρ : 0 ≤ ρ) (hρ₀ : ρ ≤ ρ₀)
    (hε : 0 < ε) (hr : r ≤ 2) :
    u ^ (2 * ρ) * (1 + Real.log u) ^ r ≤
      (1 + 1 / ε) ^ 2 * (y ^ (2 * ρ) * (1 + Real.log y) ^ r) * (1 + (u / y) ^ (2 * ρ₀ + 2 * ε)) := by
  have hy0 : 0 < y := by linarith
  have hu0 : 0 < u := by linarith
  have hK1 : 1 ≤ (1 + 1 / ε) ^ 2 := one_le_pow₀ (by have : 0 ≤ 1 / ε := by positivity
                                                    linarith)
  have hLy : 1 ≤ 1 + Real.log y := by have := Real.log_nonneg hy; linarith
  have hLu : 0 ≤ 1 + Real.log u := by have := Real.log_nonneg hu; linarith
  have hP : 0 ≤ y ^ (2 * ρ) * (1 + Real.log y) ^ r := by positivity
  have ht0 : 0 ≤ (u / y) ^ (2 * ρ₀ + 2 * ε) := by positivity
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
    have h4 : (1 + Real.log u) ^ r ≤ (1 + Real.log y) ^ r * ((1 + 1 / ε) * t ^ ε) ^ 2 := by
      calc (1 + Real.log u) ^ r ≤ ((1 + Real.log y) * ((1 + 1 / ε) * t ^ ε)) ^ r := pow_le_pow_left₀ hLu hlog r
        _ = (1 + Real.log y) ^ r * ((1 + 1 / ε) * t ^ ε) ^ r := mul_pow _ _ _
        _ ≤ _ := by gcongr
    have e2 : ((1 + 1 / ε) * t ^ ε) ^ 2 = (1 + 1 / ε) ^ 2 * t ^ (2 * ε) := by
      rw [mul_pow, ← Real.rpow_natCast (t ^ ε), ← Real.rpow_mul (by linarith)]; push_cast; ring_nf
    have e3 : t ^ (2 * ρ₀) * t ^ (2 * ε) = t ^ (2 * ρ₀ + 2 * ε) := (Real.rpow_add (by linarith) _ _).symm
    calc u ^ (2 * ρ) * (1 + Real.log u) ^ r
        ≤ y ^ (2 * ρ) * t ^ (2 * ρ₀) * ((1 + Real.log y) ^ r * ((1 + 1 / ε) * t ^ ε) ^ 2) := by
          rw [e1]; gcongr
      _ = (1 + 1 / ε) ^ 2 * (y ^ (2 * ρ) * (1 + Real.log y) ^ r) * (t ^ (2 * ρ₀) * t ^ (2 * ε)) := by
          rw [e2]; ring
      _ ≤ _ := by rw [e3]; gcongr; linarith

end Microergodic.C5b

namespace Microergodic.GridModelPaper

open Microergodic.C5b

variable {d J : ℕ} {D : GridDesign d J} {f : Freq d → ℝ} {μ : Fin (J + 1) → ℝ} {e : Fin (J + 1) → Freq d → ℝ}
  {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR : ℝ}

/-- **Window upper bound for log-weighted envelopes**, uniformly in `0 ≤ ρ ≤ ρ₀` and `r ≤ 2`:
`|g| ≤ A u^{-s}·u^{2ρ}(1+log u)^r` (`u = 1+|ω|`) gives `|B^h_g(k)| ≤ A C X^{-s}·X^{2ρ}(1+log X)^r`. -/
theorem gridB_upper_log (M : GridModelPaper D f μ e β γ γR) {s ρ₀ ε : ℝ} (hρ₀ : 0 ≤ ρ₀) (hε : 0 < ε)
    (hsd : (d : ℝ) < s - (2 * ρ₀ + 2 * ε)) :
    ∃ C ≥ 0, ∀ N, D.h N ≤ min 1 ((2 - D.c) * π) → ∀ (g : Freq d → ℝ) (A ρ : ℝ) (r : ℕ), 0 ≤ ρ → ρ ≤ ρ₀ →
      r ≤ 2 → 0 ≤ A → Integrable g →
      (∀ ω, |g ω| ≤ A * (1 + ‖ω‖) ^ (-s) * ((1 + ‖ω‖) ^ (2 * ρ) * (1 + Real.log (1 + ‖ω‖)) ^ r)) →
      ∀ k : Freq d, ‖k‖ ≤ D.c * π / D.h N →
        |gridB g D.χ (D.h N) (D.t N) k| ≤
          A * C * (1 + ‖k‖) ^ (-s) * ((1 + ‖k‖) ^ (2 * ρ) * (1 + Real.log (1 + ‖k‖)) ^ r) := by
  set θ := 2 * ρ₀ + 2 * ε
  have hθ : 0 ≤ θ := by positivity
  have hs1 : (d : ℝ) < s := by linarith
  obtain ⟨C1, hC1, h1⟩ := M.gridB_upper hs1
  obtain ⟨C2, hC2, h2⟩ := M.gridB_upper hsd
  set K := (1 + 1 / ε) ^ 2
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
    have hsp := env_split hu hy hρ hρρ hε hr (r := r)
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

/-- **Log-precise symbol bound** near `β`: `|∂^r_β b_j(ω;x)| ≤ K u^{-(2β+γ_j)}u^{2|x-β|}(1+log u)^r`,
`u = 1+|ω|`, `|x-β| ≤ ρ₀`, `r ≤ 3`. -/
theorem AssD.symbol_log (A : AssD bβ eβ ℓ lo hi β γ γR) (hγ : ∀ j, 0 ≤ γ j) {ρ₀ : ℝ} (hρ₀ : 0 ≤ ρ₀)
    (hβ : 0 ≤ β - ρ₀) (hlo : lo < β - ρ₀) (hhi : β + ρ₀ < hi) (j : Fin (J + 1)) :
    ∃ K, 0 ≤ K ∧ ∀ x ∈ Icc (β - ρ₀) (β + ρ₀), ∀ r ≤ 3, ∀ ω : Freq d,
      |iteratedDeriv r (fun b => bβ b j ω) x| ≤
        K * (1 + ‖ω‖) ^ (-(2 * β + γ j)) * ((1 + ‖ω‖) ^ (2 * |x - β|) * (1 + Real.log (1 + ‖ω‖)) ^ r) := by
  have hK : Icc (β - ρ₀) (β + ρ₀) ⊆ Ioo lo hi := fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  obtain ⟨C₀, hC₀⟩ := A.deriv_bdd _ hK isCompact_Icc
  obtain ⟨C₁, hC₁⟩ := A.deriv_symbol _ hK isCompact_Icc
  set a₁ := 2 * (β + ρ₀) + γ j
  refine ⟨(|C₀| + |C₁|) * 2 ^ a₁, by positivity, fun x hx r hr ω => ?_⟩
  set u := 1 + ‖ω‖
  have hu : 1 ≤ u := by simp only [u]; linarith [norm_nonneg ω]
  have hu0 : 0 < u := by linarith
  have hγj := hγ j
  have hxβ : |x - β| ≤ ρ₀ := abs_sub_le_iff.2 ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hR1 : 1 ≤ u ^ (2 * |x - β|) := Real.one_le_rpow hu (by positivity)
  have hLu : 1 ≤ 1 + Real.log u := by have := Real.log_nonneg hu; linarith
  have hR2 : 1 ≤ (1 + Real.log u) ^ r := one_le_pow₀ hLu
  have hQ : u ^ (-(2 * x + γ j)) ≤ u ^ (-(2 * β + γ j)) * u ^ (2 * |x - β|) := by
    rw [← Real.rpow_add hu0]
    refine Real.rpow_le_rpow_of_exponent_le hu ?_
    have := neg_abs_le (x - β); linarith
  have hP0 : 0 ≤ u ^ (-(2 * β + γ j)) := by positivity
  have hab : 0 ≤ |C₀| + |C₁| := by positivity
  have h2 : (1 : ℝ) ≤ 2 ^ a₁ := Real.one_le_rpow (by norm_num) (by simp only [a₁]; linarith)
  have hmain : ∀ Z : ℝ, Z ≤ (|C₀| + |C₁|) * 2 ^ a₁ * u ^ (-(2 * β + γ j)) →
      Z ≤ (|C₀| + |C₁|) * 2 ^ a₁ * u ^ (-(2 * β + γ j)) * (u ^ (2 * |x - β|) * (1 + Real.log u) ^ r) := by
    intro Z hZ
    refine hZ.trans (le_mul_of_one_le_right (by positivity) ?_)
    exact one_le_mul_of_one_le_of_one_le hR1 hR2
  by_cases h : ‖ω‖ ≤ 1
  · refine hmain _ ?_
    have hu2 : u ≤ 2 := by simp only [u]; linarith
    have h2a : (2 : ℝ) ^ (-a₁) ≤ u ^ (-(2 * β + γ j)) :=
      calc (2 : ℝ) ^ (-a₁) ≤ 2 ^ (-(2 * β + γ j)) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by simp only [a₁]; linarith)
        _ ≤ u ^ (-(2 * β + γ j)) := Real.rpow_le_rpow_of_nonpos hu0 hu2 (by linarith)
    have e : 2 ^ a₁ * 2 ^ (-a₁) = (1 : ℝ) := by
      rw [← Real.rpow_add (by norm_num)]; simp
    calc |iteratedDeriv r (fun b => bβ b j ω) x| ≤ |C₀| + |C₁| :=
          (hC₀ x hx r hr j ω).trans ((le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _)))
      _ = (|C₀| + |C₁|) * (2 ^ a₁ * 2 ^ (-a₁)) := by rw [e, mul_one]
      _ ≤ (|C₀| + |C₁|) * (2 ^ a₁ * u ^ (-(2 * β + γ j))) := by gcongr
      _ = _ := by ring
  · have hω : 1 ≤ ‖ω‖ := by linarith
    have hω0 : 0 < ‖ω‖ := by linarith
    have h1 := hC₁ x hx r hr 0 (by norm_num) j ω hω
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h1
    simp only [CharP.cast_eq_zero, sub_zero] at h1
    have hx0 : 0 ≤ 2 * x + γ j := by linarith [hx.1]
    have hbr := GridModelPaper.rpow_le_two_rpow_bracket hω hx0
    have h2x : (2 : ℝ) ^ (2 * x + γ j) ≤ 2 ^ a₁ :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by simp only [a₁]; linarith [hx.2])
    have hlog : (1 + Real.log ‖ω‖) ^ r ≤ (1 + Real.log u) ^ r := by
      have := Real.log_nonneg hω
      exact pow_le_pow_left₀ (by linarith)
        (by linarith [Real.log_le_log hω0 (show ‖ω‖ ≤ u by simp only [u]; linarith)]) r
    have hL0 : 0 ≤ (1 + Real.log ‖ω‖) ^ r := by have := Real.log_nonneg hω; positivity
    calc |iteratedDeriv r (fun b => bβ b j ω) x|
        ≤ |C₁| * ‖ω‖ ^ (-(2 * x + γ j)) * (1 + Real.log ‖ω‖) ^ r :=
          h1.trans (by gcongr; exact le_abs_self _)
      _ ≤ |C₁| * (2 ^ a₁ * (u ^ (-(2 * β + γ j)) * u ^ (2 * |x - β|))) * (1 + Real.log u) ^ r := by
          gcongr
          exact hbr.trans (mul_le_mul h2x hQ (by positivity) (by positivity))
      _ = |C₁| * 2 ^ a₁ * u ^ (-(2 * β + γ j)) * (u ^ (2 * |x - β|) * (1 + Real.log u) ^ r) := by ring
      _ ≤ _ := by
          have : |C₁| ≤ |C₀| + |C₁| := le_add_of_nonneg_left (abs_nonneg _)
          gcongr

/-- **Log-precise uniform upper bound for the gridded `∂^r_β b_j(·;x)`**, `r ≤ 2`, `|x-β| ≤ ρ₀`:
`|B^h(∂^r_β b_j(·;x))(k)| ≤ C X^{-(2β+γ_j)}·X^{2|x-β|}(1+log X)^r`, `X = 1+|k|`. -/
theorem gridB_iter_upper_log (Mo : GridModelPaper (withBasis D (bβ β)) f μ (eβ β) β γ γR)
    (A : AssD bβ eβ ℓ lo hi β γ γR) {ρ₀ ε : ℝ} (hρ₀ : 0 ≤ ρ₀) (hε : 0 < ε) (hlo : lo < β - ρ₀)
    (hhi : β + ρ₀ < hi) (hd : (d : ℝ) < 2 * (β - ρ₀) - 2 * ε) (j : Fin (J + 1)) :
    ∃ C, 0 ≤ C ∧ ∀ N, D.h N ≤ min 1 ((2 - D.c) * π) → ∀ x ∈ Icc (β - ρ₀) (β + ρ₀), ∀ r ≤ 2, ∀ k ∈ D.K N,
      |gridB (fun ω => iteratedDeriv r (fun b => bβ b j ω) x) D.χ (D.h N) (D.t N) (freqPt D.L k)| ≤
        C * (1 + ‖freqPt D.L k‖) ^ (-(2 * β + γ j)) *
          ((1 + ‖freqPt D.L k‖) ^ (2 * |x - β|) * (1 + Real.log (1 + ‖freqPt D.L k‖)) ^ r) := by
  have hγ : ∀ j, 0 ≤ γ j := Mo.gamma_nonneg
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hβ0 : 0 ≤ β - ρ₀ := by linarith
  obtain ⟨K, hK0, hK⟩ := A.symbol_log hγ hρ₀ hβ0 hlo hhi j
  have hγj := hγ j
  obtain ⟨C, hC0, hC⟩ := Mo.gridB_upper_log (s := 2 * β + γ j) hρ₀ hε (by linarith)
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

/-- **Lower window bound, uniform in the exponent** `s ∈ [s₀, s₁]`, `s₀ > d` (the constant is that of
`windowMass_lower` at `s₁`): `b ≥ c₁(1+|ω|)^{-s}` gives `∫ b Q_k ≥ c₁ c (1+|k|)^{-s}`. -/
theorem window_lower_unif {χ : Freq d → ℝ} (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ) (hs : HasCompactSupport χ)
    (hne : ∃ x, χ x ≠ 0) {s₀ s₁ : ℝ} (hs₀ : (d : ℝ) < s₀) (hs01 : s₀ ≤ s₁) :
    ∃ c > 0, ∃ h₀ > 0, ∀ {n : ℕ} (a : Fin n → ℝ) (t : Fin n → Freq d) (h : ℝ), 0 < h → h ≤ h₀ →
      (∀ ξ, trigSum a t ξ = latticeFT χ h ξ) → ∀ s ∈ Icc s₀ s₁,
      ∀ (b : Freq d → ℝ) (c₁ : ℝ), 0 ≤ c₁ → Integrable b → (∀ ω, c₁ * (1 + ‖ω‖) ^ (-s) ≤ b ω) →
      ∀ k : Freq d, c₁ * c * (1 + ‖k‖) ^ (-s) ≤ ∫ ω, b ω * wQ (modW a t k) t ω := by
  obtain ⟨cw, hcw, h₀, hh₀, hW⟩ := windowMass_lower hχ hs hne (hs₀.trans_le hs01)
  refine ⟨cw / 2, by positivity, h₀, hh₀, ?_⟩
  intro n a t h hh hhh hTeq s hsI b c₁ hc₁ hb hbl k
  have hsd : (d : ℝ) < s := hs₀.trans_le hsI.1
  set F : Freq d → ℝ := fun η => (1 + ‖η‖) ^ (-s) * ‖trigSum a t η‖ ^ 2
  have hFi : Integrable F := by
    have := integrable_mul_sq_trigSum (integrable_bracket hsd) a t 0
    simpa [F] using this
  have hF1 : Integrable fun η => (1 + ‖η‖) ^ (-s₁) * ‖trigSum a t η‖ ^ 2 := by
    have := integrable_mul_sq_trigSum (integrable_bracket (hs₀.trans_le hs01)) a t 0
    simpa using this
  have hFk : Integrable fun ω => c₁ * (1 + ‖k‖) ^ (-s) / 2 * F (ω - k) :=
    (hFi.comp_sub_right k).const_mul _
  have hpt : ∀ ω, c₁ * (1 + ‖k‖) ^ (-s) / 2 * F (ω - k) ≤ b ω * wQ (modW a t k) t ω := by
    intro ω
    have hP : (1 + ‖k‖) ^ (-s) * (1 + ‖ω - k‖) ^ (-s) ≤ (1 + ‖ω‖) ^ (-s) := by
      rw [← Real.mul_rpow (by positivity) (by positivity)]
      refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by linarith [(Nat.cast_nonneg d : (0:ℝ) ≤ d)])
      have := norm_le_norm_add_norm_sub' ω k
      nlinarith [norm_nonneg k, norm_nonneg (ω - k)]
    have hQ := half_le_wQ_modW a t k ω
    have hb0 : 0 ≤ c₁ * (1 + ‖ω‖) ^ (-s) := mul_nonneg hc₁ (Real.rpow_nonneg (by positivity) _)
    calc c₁ * (1 + ‖k‖) ^ (-s) / 2 * F (ω - k)
        = c₁ * ((1 + ‖k‖) ^ (-s) * (1 + ‖ω - k‖) ^ (-s)) * (‖trigSum a t (ω - k)‖ ^ 2 / 2) := by
          simp only [F]; ring
      _ ≤ c₁ * (1 + ‖ω‖) ^ (-s) * (‖trigSum a t (ω - k)‖ ^ 2 / 2) := by gcongr
      _ ≤ b ω * wQ (modW a t k) t ω := mul_le_mul (hbl ω) hQ (by positivity) (hb0.trans (hbl ω))
  have hmono := integral_mono hFk (integrable_mul_wQ_modW hb a t k) hpt
  rw [integral_const_mul, integral_sub_right_eq_self (fun η => F η) k] at hmono
  have hFW : cw ≤ ∫ η, F η := by
    have h1 := hW h hh hhh
    refine h1.trans (integral_mono (by simpa [hTeq] using hF1) hFi fun η => ?_)
    simp only [F, hTeq]
    gcongr
    · exact le_add_of_nonneg_right (norm_nonneg _)
    · exact hsI.2
  have hk0 : 0 ≤ c₁ * (1 + ‖k‖) ^ (-s) := mul_nonneg hc₁ (Real.rpow_nonneg (by positivity) _)
  calc c₁ * (cw / 2) * (1 + ‖k‖) ^ (-s) = c₁ * (1 + ‖k‖) ^ (-s) / 2 * cw := by ring
    _ ≤ c₁ * (1 + ‖k‖) ^ (-s) / 2 * ∫ η, F η := by gcongr
    _ ≤ _ := hmono

/-- **Log-precise uniform lower bound for `B^h_0(k;x)`**: `B^h_0(k;x) ≥ c X^{-2β}X^{-2|x-β|}` for `|x-β| ≤ ρ₀`. -/
theorem Bh0_lower_log (Mo : GridModelPaper (withBasis D (bβ β)) f μ (eβ β) β γ γR)
    (A : AssD bβ eβ ℓ lo hi β γ γR) {ρ₀ : ℝ} (hρ₀ : 0 ≤ ρ₀) (hlo : lo < β - ρ₀) (hhi : β + ρ₀ < hi)
    (hdρ : (d : ℝ) < 2 * (β - ρ₀)) :
    ∃ c > 0, ∃ h₀ > 0, ∀ N, D.h N ≤ h₀ → ∀ x ∈ Icc (β - ρ₀) (β + ρ₀), ∀ k : Fin d → ℤ,
      c * (1 + ‖freqPt D.L k‖) ^ (-(2 * β)) * (1 + ‖freqPt D.L k‖) ^ (-(2 * |x - β|)) ≤ Bh D bβ N x 0 k := by
  have hK : Icc (β - ρ₀) (β + ρ₀) ⊆ Ioo lo hi := fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  obtain ⟨M, c₁, c₂, C, hc₁, hU⟩ := A.assC_unif _ hK isCompact_Icc
  have hd2 : (d : ℝ) < 2 * β := by linarith
  obtain ⟨cw, hcw, h₀, hh₀, hW⟩ := window_lower_unif Mo.design.chi_smooth Mo.design.chi_compact Mo.chi_ne hd2
    (show 2 * β ≤ 2 * β + 2 * ρ₀ by linarith)
  refine ⟨c₁ * cw, mul_pos hc₁ hcw, h₀, hh₀, fun N hN x hx k => ?_⟩
  have hxI : x ∈ Ioo lo hi := hK hx
  have hd2x : (d : ℝ) < 2 * x := by linarith [hx.1]
  have hxβ : |x - β| ≤ ρ₀ := abs_sub_le_iff.2 ⟨by linarith [hx.2], by linarith [hx.1]⟩
  set s := 2 * β + 2 * |x - β|
  have hsI : s ∈ Icc (2 * β) (2 * β + 2 * ρ₀) := ⟨by simp only [s]; linarith [abs_nonneg (x - β)],
    by simp only [s]; linarith⟩
  have hlow : ∀ ω, c₁ * (1 + ‖ω‖) ^ (-s) ≤ bβ x 0 ω := fun ω => by
    refine le_trans ?_ ((hU x hx).2.1 ω).1
    refine mul_le_mul_of_nonneg_left ?_ hc₁.le
    refine Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg ω]) ?_
    have := le_abs_self (x - β); simp only [s]; linarith
  have hint : Integrable (bβ x 0) := by
    obtain ⟨ε, hε, -, bound, hbi, hb⟩ := A.iterDeriv_dom Mo.gamma_nonneg hxI hd2x 0 (by norm_num) 0
    exact hbi.mono' ((A.assC x hxI).meas 0).aestronglyMeasurable
      (Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs]; simpa [iteratedDeriv_zero] using hb ω x (mem_ball_self hε))
  have e : Bh D bβ N x 0 k = ∫ ω, bβ x 0 ω *
      wQ (modW (GridModelPaper.tw (withBasis D (bβ β)) N) (D.t N) (freqPt D.L k)) (D.t N) ω :=
    Mo.gridB_eq N hint (freqPt D.L k)
  have hX0 : 0 < 1 + ‖freqPt D.L k‖ := by positivity
  have es : (1 + ‖freqPt D.L k‖) ^ (-(2 * β)) * (1 + ‖freqPt D.L k‖) ^ (-(2 * |x - β|)) =
      (1 + ‖freqPt D.L k‖) ^ (-s) := by
    rw [← Real.rpow_add hX0]; simp only [s]; ring_nf
  rw [e, mul_assoc, es]
  exact hW _ (D.t N) (D.h N) (Mo.design.h_pos N) hN (Mo.trigSum_eq N) s hsI (bβ x 0) c₁ hc₁.le hint hlow _

/-- **`X^{2|δβ|} → 1` on `𝒦_N` at the pilot rate**: eventually `(1+|k|)^{2ρ} ≤ 2` for all `0 ≤ ρ ≤ |r_N|` and
`k ∈ 𝒦_N` (`|r_N| log(1+cπ/h) → 0`, from `r_N²(1+cπ/h)^{d/4} → 0`). -/
theorem rpow_pilot_le_two (Mo : GridModelPaper (withBasis D (bβ β)) f μ (eβ β) β γ γR) :
    ∀ᶠ N in atTop, ∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ |pilotRateH D N| → ∀ k ∈ D.K N,
      (1 + ‖freqPt D.L k‖) ^ (2 * ρ) ≤ 2 := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast Mo.d_pos
  set ε := (d : ℝ) / 8
  have hε : 0 < ε := by positivity
  set δ := Real.log 2 * ε / 2
  have hδ : 0 < δ := by have := Real.log_pos (by norm_num : (1 : ℝ) < 2); positivity
  have hr := pilotRateH_sq_mul_tendsto Mo (a := (d : ℝ) / 4) (by positivity) (by linarith)
  filter_upwards [hr.eventually (Iic_mem_nhds (by positivity : (0 : ℝ) < δ ^ 2))] with N hN ρ hρ hρr k hk
  set Y := 1 + D.c * π / D.h N
  have hX1 : 1 ≤ 1 + ‖freqPt D.L k‖ := by linarith [norm_nonneg (freqPt D.L k)]
  have hXY : 1 + ‖freqPt D.L k‖ ≤ Y := add_le_add_right (Mo.norm_freq_le hk) 1
  have hY1 : 1 ≤ Y := hX1.trans hXY
  have hY0 : 0 < Y := by linarith
  set r := pilotRateH D N
  have hsq : (|r| * Y ^ ε) ^ 2 ≤ δ ^ 2 := by
    have e : (|r| * Y ^ ε) ^ 2 = r ^ 2 * Y ^ ((d : ℝ) / 4) := by
      rw [mul_pow, sq_abs, ← Real.rpow_natCast (Y ^ ε), ← Real.rpow_mul hY0.le]; congr 2; simp only [ε]; push_cast; ring
    rw [e]; exact hN
  have hrY : |r| * Y ^ ε ≤ δ := le_of_pow_le_pow_left₀ two_ne_zero hδ.le hsq
  have hlogY : Real.log Y ≤ Y ^ ε / ε := Real.log_le_rpow_div hY0.le hε
  have hlX0 : 0 ≤ Real.log (1 + ‖freqPt D.L k‖) := Real.log_nonneg hX1
  have hlXY : Real.log (1 + ‖freqPt D.L k‖) ≤ Real.log Y := Real.log_le_log (by linarith) hXY
  have hkey : Real.log (1 + ‖freqPt D.L k‖) * (2 * ρ) ≤ Real.log 2 := by
    calc Real.log (1 + ‖freqPt D.L k‖) * (2 * ρ) ≤ Real.log Y * (2 * |r|) := by
          have := Real.log_nonneg hY1
          exact mul_le_mul hlXY (by linarith) (by linarith) this
      _ ≤ Y ^ ε / ε * (2 * |r|) := mul_le_mul_of_nonneg_right hlogY (by positivity)
      _ = 2 * (|r| * Y ^ ε) / ε := by ring
      _ ≤ 2 * δ / ε := by gcongr
      _ = Real.log 2 := by simp only [δ]; field_simp
  rw [Real.rpow_def_of_pos (by linarith)]
  calc Real.exp (Real.log (1 + ‖freqPt D.L k‖) * (2 * ρ)) ≤ Real.exp (Real.log 2) := Real.exp_le_exp.2 hkey
    _ = 2 := Real.exp_log (by norm_num)

end Microergodic.C5b
