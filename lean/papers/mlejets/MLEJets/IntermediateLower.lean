import MLEJets.LowerStepB
import MLEJets.LowerUniform

/-!
# Lower half of `gd-cor:intermediate` (Construction 2 for `v = e_a`, power growth)

Paper: `supp/part1.tex`, proof of Corollary `gd-cor:intermediate`: "apply `pa-eq:trace` with `v = e_j` … With `η = 1/2`
and `R` large, `(I_{T_n})_{jj} ≥ cb_j(K)² ≥ cK^{d-2γ_j}`, and `log K ≥ (1-a)(1/d - o(1))log n`. Let `m → ∞`."

The trace link of `gd-thm:lower` is stated for directions with `v_J = 1`; `aa_lower_of_stepB` passes to `v = e_a`
through `v = e_J + te_a`, `t → ∞`. Here:

* `rpow_le_K_pow`: `n^{(1-a)(d-2γ)(1/d-o_n)} ≤ K_n^{d-2γ}` for `K = h^{-(1-a)}`, `log(1/h) ≥ (1/d-o)log n`;
* **`intermediate_lower_of_boundary'`**: under `gd-ass:boundary` (score part) and the same per-`(m, j, η, R)` design
  and trace-link inputs as `gd_thm_lower_of_boundary'`, for every `a ≠ J` and `ε > 0` there is `c > 0` with
  `(I_n)_{aa} ≥ c n^{1-2γ_a/d-ε}` eventually;
* `intermediate_lower_P1'`: the same for the concrete information with the sub-design trace link `SubHSLowerHyp`
  (as `gd_thm_lower_P1'`).
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.Part1Lower

open Filter Topology MeasureTheory Matrix GaussianLean GaussianLean.R1 GaussianLean.L2CosSin
open scoped InnerProductSpace

/-- `n^{(1-a)(d-2γ)(1/d-o_n)} ≤ K_n^{d-2γ}` for `K = h^{-(1-a)}` with `log(1/h) ≥ (1/d - o)log n`. -/
lemma rpow_le_K_pow {d g a : ℝ} (hg : 0 ≤ g) (ha : a < 1) {h K oh : ℕ → ℝ} (hKpos : ∀ n, 0 < K n)
    (hlogK : ∀ n, Real.log (K n) = (1 - a) * Real.log (1 / h n))
    (hdes : ∀ᶠ n in atTop, (1 / d - oh n) * Real.log n ≤ Real.log (1 / h n)) :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ ((1 - a) * g * (1 / d - oh n)) ≤ K n ^ g := by
  filter_upwards [hdes, eventually_ge_atTop 1] with n hn hn1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  rw [← Real.log_le_log_iff (Real.rpow_pos_of_pos hn0 _) (Real.rpow_pos_of_pos (hKpos n) _),
    Real.log_rpow hn0, Real.log_rpow (hKpos n), hlogK n]
  have h1 : 0 ≤ (1 - a) * g := mul_nonneg (by linarith) hg
  have := mul_le_mul_of_nonneg_left hn h1
  nlinarith

set_option maxHeartbeats 2000000 in
/-- **Lower half of `gd-cor:intermediate`** (abstract information `I`): under the score part of `gd-ass:boundary`
(`A > 0`) and, for every `(m, j, η, R)`, the design inputs and the trace link (as in `gd_thm_lower_of_boundary'`),
for every coordinate `a ≠ J` and `ε > 0` there is `c > 0` with `c n^{1-2γ_a/d-ε} ≤ (I_n)_{aa}` eventually. -/
theorem intermediate_lower_of_boundary' {d q : ℕ} (hd : 0 < d) (J : Fin q)
    {s : Fin q → EuclideanSpace ℝ (Fin d) → ℝ}
    {γ : Fin q → ℝ} {A : ℝ} (hB : BoundaryScoreAss d q J s γ A) (hA : 0 < A) {Cc Cd C₀ : ℕ → ℕ → ℝ}
    (hC : ∀ m j, 0 ≤ Cc m j) (hCd : ∀ m j, 0 ≤ Cd m j) (I : ℕ → Matrix (Fin q) (Fin q) ℝ)
    (hPSD : ∀ n v, 0 ≤ v ⬝ᵥ (I n *ᵥ v)) {Xinf : ℝ}
    (hXinf : 0 < Xinf) {a X : ℕ → ℝ} {τ : ℕ → ℕ → ℝ → ℝ} (ha : Tendsto a atTop (𝓝 0)) (ha1 : ∀ m, a m < 1)
    (hX : Tendsto X atTop (𝓝 Xinf)) (hX0 : ∀ j, 0 ≤ X j) (hτ : ∀ m j, Tendsto (τ m j) atTop (𝓝 0))
    (hin : ∀ m j : ℕ, ∀ η : ℝ, 0 < η → η ≤ 1 → ∀ R : ℝ, 1 ≤ R → ∃ (r : ℝ) (h K ρ ε' oh : ℕ → ℝ), 0 ≤ r ∧
      (∀ n, 0 < h n) ∧ (∀ n, K n = h n ^ (-(1 - a m))) ∧ Tendsto oh atTop (𝓝 0) ∧
      (∀ᶠ n in atTop, (1 / (d : ℝ) - oh n) * Real.log n ≤ Real.log (1 / h n)) ∧ (∀ n, 1 ≤ ρ n) ∧
      Tendsto ρ atTop atTop ∧ Tendsto (fun n => Real.log (ρ n) / Real.log n) atTop (𝓝 0) ∧
      Tendsto ε' atTop (𝓝 0) ∧
      TraceLinkHyp I J s γ (Cc m j) (Cd m j) (C₀ m j) r R (τ m j R) 0 (X j) η K ρ ε')
    (b : Fin q) (hb : b ≠ J) :
    ∀ ε > 0, ∃ c > 0, ∀ᶠ n : ℕ in atTop, c * (n : ℝ) ^ ((1 - 2 * γ b / d) - ε) ≤ I n b b := by
  intro ε hε
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.2 hd
  obtain ⟨hγ0, hγd⟩ := hB.γa b hb
  set g : ℝ := d - 2 * γ b with hg
  have hg0 : 0 ≤ g := by linarith
  -- the degree `m`
  obtain ⟨m, hm⟩ : ∃ m, |a m| ≤ ε / 2 := (ha.abs.eventually (ge_mem_nhds (by positivity : (0 : ℝ) < ε / 2))).exists
    |>.imp fun m hm => by simpa using hm
  -- the taper index `j`
  obtain ⟨j, hj⟩ : ∃ j, 0 < X j := (hX.eventually (lt_mem_nhds hXinf)).exists
  obtain ⟨c₁, hc₁, C', hC', cb, hcb, hL⟩ :=
    lowerStepInputsB_of_boundary (C₀ := C₀ m j) hd J hB hA (hC m j) (hCd m j)
  set Tf : ℝ → ℝ := fun R => C' * max (2 * Vd d) cb⁻¹ * τ m j R ^ 2
  have hTf : Tendsto Tf atTop (𝓝 0) := by
    simpa [Tf] using ((hτ m j).pow 2).const_mul (C' * max (2 * Vd d) cb⁻¹)
  obtain ⟨R, hR1, hR⟩ : ∃ R : ℝ, 1 ≤ R ∧ 8 * q * Tf R ≤ c₁ := by
    have ht : Tendsto (fun R => 8 * (q : ℝ) * Tf R) atTop (𝓝 0) := by simpa using hTf.const_mul (8 * (q : ℝ))
    exact ((eventually_ge_atTop 1).and (ht.eventually (ge_mem_nhds hc₁))).exists
  have hTf0 : 0 ≤ Tf R := mul_nonneg (mul_nonneg hC' ((by have := Vd_pos hd; positivity : (0 : ℝ) ≤ 2 * Vd d).trans
    (le_max_left _ _))) (sq_nonneg _)
  obtain ⟨r, h, K, ρ, ε', oh, hr, hh, hKh, hoh, hdes, hρ1, hρ, hρlog, hε', htr⟩ :=
    hin m j (1 / 2) (by norm_num) (by norm_num) R hR1
  have hLB := hL I (a m) 0 (X j) (1 / 2) R (τ m j R) r h K ρ ε' oh (ha1 m) (by norm_num) (hX0 j) hr hh hKh hoh
    hdes hρ1 hρ hρlog hε' hPSD htr
  have hlow := aa_lower_of_stepB hb hLB hd0 (ha1 m) (by norm_num) (hX0 j) hc₁ (Nat.cast_nonneg q) hTf0 hR hPSD
  obtain ⟨hKpos, hlogK, -, hK, -, -⟩ := design_inputs (r := r) hd (ha1 m) hh hKh hoh hdes hρ1 hρ hρlog
  obtain ⟨cbl, hcbl, hbl⟩ := hB.blow
  have hgrow := rpow_le_K_pow (d := d) hg0 (ha1 m) hKpos hlogK hdes
  -- the exponent
  have hexp : ∀ᶠ n : ℕ in atTop, (1 - 2 * γ b / d) - ε ≤ (1 - a m) * g * (1 / d - oh n) := by
    have hk : 0 ≤ |1 - a m| * g := mul_nonneg (abs_nonneg _) hg0
    have ho : Tendsto (fun n => |1 - a m| * g * |oh n|) atTop (𝓝 0) := by
      simpa using hoh.abs.const_mul (|1 - a m| * g)
    filter_upwards [ho.eventually (ge_mem_nhds (by positivity : (0 : ℝ) < ε / 2))] with n hn
    have e : (1 - a m) * g * (1 / d - oh n) = (1 - 2 * γ b / d) - a m * (g / d) - (1 - a m) * g * oh n := by
      simp only [hg]; field_simp
    rw [e]
    have h1 : a m * (g / d) ≤ ε / 2 := by
      have hgd : g / d ≤ 1 := by rw [div_le_one hd0]; linarith
      have hgd0 : 0 ≤ g / d := div_nonneg hg0 hd0.le
      have := le_abs_self (a m)
      nlinarith [abs_nonneg (a m)]
    have h2 : (1 - a m) * g * oh n ≤ |1 - a m| * g * |oh n| := by
      calc (1 - a m) * g * oh n ≤ |(1 - a m) * g * oh n| := le_abs_self _
        _ = |1 - a m| * g * |oh n| := by rw [abs_mul, abs_mul, abs_of_nonneg hg0]
    linarith
  refine ⟨X j * (1 - 0) / 2 * (c₁ / 2) * cbl ^ 2, by positivity, ?_⟩
  filter_upwards [hlow, hK.eventually hbl, hgrow, hexp, eventually_ge_atTop 1] with n hn hbn hgn hen hn1
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hb1 := hbn b hb
  have hbpos : 0 ≤ cbl * K n ^ ((d : ℝ) / 2 - γ b) := by have := hKpos n; positivity
  have hsq : cbl ^ 2 * K n ^ g ≤ bPaper s b (K n) ^ 2 := by
    have e : (cbl * K n ^ ((d : ℝ) / 2 - γ b)) ^ 2 = cbl ^ 2 * K n ^ g := by
      rw [mul_pow, ← Real.rpow_natCast (K n ^ _), ← Real.rpow_mul (hKpos n).le]
      congr 2; simp only [hg]; push_cast; ring
    rw [← e]; exact pow_le_pow_left₀ hbpos hb1 2
  have hnp : (n : ℝ) ^ ((1 - 2 * γ b / d) - ε) ≤ (n : ℝ) ^ ((1 - a m) * g * (1 / d - oh n)) :=
    Real.rpow_le_rpow_of_exponent_le hn1' hen
  have hc0 : 0 ≤ X j * (1 - 0) / 2 * (c₁ / 2) := by have := hX0 j; positivity
  calc X j * (1 - 0) / 2 * (c₁ / 2) * cbl ^ 2 * (n : ℝ) ^ ((1 - 2 * γ b / d) - ε)
      ≤ X j * (1 - 0) / 2 * (c₁ / 2) * cbl ^ 2 * K n ^ g := by
        refine mul_le_mul_of_nonneg_left (hnp.trans hgn) (by positivity)
    _ = X j * (1 - 0) / 2 * (c₁ / 2) * (cbl ^ 2 * K n ^ g) := by ring
    _ ≤ X j * (1 - 0) / 2 * (c₁ / 2) * bPaper s b (K n) ^ 2 := mul_le_mul_of_nonneg_left hsq hc0
    _ ≤ I n b b := hn

end MLEJets.Part1Lower
