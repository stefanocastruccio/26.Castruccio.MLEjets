import MLEJets.Bridge.LkVerifyTrunc
import GaussianLean.Traces.TruncationCells

/-!
# `thm:lk-verify`, truncated case: the tails from `lem:tr-sigma`(b)

`lk_verify_truncated` takes the tails over `{ρ > Atr}` of `1`, `|1+r|`, `r²`, `(∂_{u_a}r)²`, `M_a²`, `M_a⁴` against
the finite weight `μ` of `FinRep` as hypotheses. Here they are derived from the continuous `lem:tr-sigma`(b)
(`GaussianLean.tr_sigma_truncation`, through `GaussianLean.tr_sigma_truncation_cells`) when `FinRep` is a **cell
discretisation** of the design measure (`FinRep.CellDisc`):

* `CellDisc R μE f₀ ϰ`: pairwise disjoint measurable cells `S n j ⊆ E` (the frequency space, Haar measure `μE`) with
  `0 ≤ ρ n j ≤ |ω|` on `S n j`, `0 ≤ μ n j` and `μ n j ≤ ϰ_n ∫_{S n j} f₀ dω` (the weight of a frequency is at most
  the `ϰ_n f₀ dω`-mass of its cell; equality for `μ_T = k f₀ dω`, `k ≤ ϰ_n`);
* `CellDisc.tail_le`: `∑_{ρ > n^{C₂}} v μ ≤ n^{-C₃}` for `0 ≤ v ≤ (B n^{C₄}(1+ρ)^κ)²`, `C₂ = truncC2 …`;
* `lk_verify_truncated_cells`: `lk_verify_truncated` with `Atr n = n^{C₂}` and the six tail hypotheses replaced by
  `CellDisc`, the bounds `f₀ ≤ C_f(1+|ω|)^{-2β}`, `0 ≤ ϰ_n ≤ n^{C₁}`, `2κ + d + δ ≤ 2β` of `lem:tr-sigma`(b), and
  the growth `|1+r|, r², (∂_{u_a}r)², M_a², M_a⁴ ≤ (B n^{C₄}(1+ρ)^κ)²` (`B ≥ 1`) on `𝒰ₙ × H`;
* `trunc_weight_le`: (N), truncated case: `(1+|ω|)^{κ_n} w_{γ'} ≤ w_{γ''}` for large `n` (`κ_n → 0`, `γ'' < γ'`).

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

open Filter Topology Set Matrix MeasureTheory
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace FinRep

variable {q : ℕ} {N : Type*} {m : ℕ → ℕ} (R : FinRep q N m)
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E]

/-- **Cell discretisation** of the design measure `ϰ_n f₀ dω` by `R` (see the module docstring). -/
structure CellDisc (μE : Measure E) (f₀ : E → ℝ) (ϰ : ℕ → ℝ) where
  S : ∀ n, Fin (R.K n) → Set E
  meas : ∀ n j, MeasurableSet (S n j)
  disj : ∀ n, Pairwise (Function.onFun Disjoint (S n))
  ρ_nonneg : ∀ n j, 0 ≤ R.ρ n j
  ρ_le : ∀ n j, ∀ x ∈ S n j, R.ρ n j ≤ ‖x‖
  μ_nonneg : ∀ n j, 0 ≤ R.μ n j
  μ_le : ∀ n j, ENNReal.ofReal (R.μ n j) ≤ ENNReal.ofReal (ϰ n) * ∫⁻ x in S n j, ENNReal.ofReal (f₀ x) ∂μE

variable {R} {μE : Measure E} [μE.IsAddHaarMeasure] {f₀ : E → ℝ} {ϰ : ℕ → ℝ}

/-- **Finite tails from `lem:tr-sigma`(b)**: `∑_{ρ > n^{C₂}} v μ ≤ n^{-C₃}`. -/
theorem CellDisc.tail_le (D : R.CellDisc μE f₀ ϰ) {β κ δ B Cf C₁ C₃ C₄ : ℝ} (hδ : 0 < δ)
    (hκβ : 2 * κ + Module.finrank ℝ E + δ ≤ 2 * β) (hB : 0 ≤ B) (hCf : 0 ≤ Cf) (hC₁ : 0 ≤ C₁) (hC₃ : 0 ≤ C₃)
    (hC₄ : 0 ≤ C₄) (hκ : 0 ≤ κ) (hf0 : ∀ x, 0 ≤ f₀ x) (hf : ∀ x, f₀ x ≤ Cf * (1 + ‖x‖) ^ (-(2 * β)))
    {n : ℕ} (hn : 2 ≤ n) (hϰ0 : 0 ≤ ϰ n) (hϰ : ϰ n ≤ (n : ℝ) ^ C₁) (v : Fin (R.K n) → ℝ) (hv0 : ∀ j, 0 ≤ v j)
    (hv : ∀ j, v j ≤ (B * (n : ℝ) ^ C₄ * (1 + R.ρ n j) ^ κ) ^ 2) :
    ∑ j ∈ Finset.univ.filter (fun j => (n : ℝ) ^ GaussianLean.truncC2 C₁ C₃ C₄ δ
        (B ^ 2 * Cf * GaussianLean.tailConst μE δ) < R.ρ n j), v j * R.μ n j ≤ (n : ℝ) ^ (-C₃) :=
  GaussianLean.tr_sigma_truncation_cells μE Finset.univ hδ hκβ hB hCf hC₁ hC₃ hC₄ (by exact_mod_cast hn) hϰ0 hϰ hκ
    f₀ hf0 hf (D.S n) (D.meas n) (D.disj n) (R.μ n) (R.ρ n) v (D.ρ_nonneg n) (D.ρ_le n) (D.μ_nonneg n)
    (D.μ_le n) hv0 hv

/-- **`thm:lk-verify`, truncated case, with the tails from `lem:tr-sigma`(b)** (class 1). As `lk_verify_truncated`,
with `Atr n = n^{C₂}`, `C₂ = truncC2 C₁ C₃ C₄ δ (B²C_f tailConst)`, `C₃ > 0`, and the tail hypotheses `ht0`–`htM4`
replaced by: `R` is a cell discretisation of `ϰ_n f₀ dω` (`CellDisc`), the bounds of `lem:tr-sigma`(b)
(`f₀ ≤ C_f(1+|ω|)^{-2β}`, `0 ≤ ϰ_n ≤ n^{C₁}`, `2κ + d + δ ≤ 2β`), and the polynomial growth
`|1+r|, r², (∂_{u_a}r)² ≤ (B n^{C₄}(1+ρ)^κ)²` on `𝒰ₙ × H`, `M_a², M_a⁴ ≤ (B n^{C₄}(1+ρ)^κ)²` (`B ≥ 1`). -/
theorem lk_verify_truncated_cells {𝒰 : ℕ → Set (Fin q → ℝ)} {H : Set N}
    (hball : ∀ T : ℝ, ∀ᶠ n in atTop, Metric.closedBall (0 : Fin q → ℝ) T ⊆ 𝒰 n)
    (hF3 : R.HF3) (lam : ∀ n, Fin (R.K n) → ℝ) {C₀ Cv : ℝ} (hC₀ : 0 ≤ C₀) (d : ℕ)
    (hV1 : ∀ᶠ n in atTop, (∀ j, 0 ≤ lam n j) ∧ (∀ j, 0 ≤ R.μ n j) ∧ (∀ j, R.μ n j ≤ C₀ * lam n j) ∧
      ∀ A : ℝ, 1 ≤ A → ∑ j ∈ Finset.univ.filter (fun j => R.ρ n j ≤ A), lam n j ≤ Cv * A ^ d)
    (D : R.CellDisc μE f₀ ϰ) {β κ δ B Cf C₁ C₃ C₄ : ℝ} (hδ : 0 < δ)
    (hκβ : 2 * κ + Module.finrank ℝ E + δ ≤ 2 * β) (hB : 1 ≤ B) (hCf : 0 ≤ Cf) (hC₁ : 0 ≤ C₁) (hC₃ : 0 < C₃)
    (hC₄ : 0 ≤ C₄) (hκ : 0 ≤ κ) (hf0 : ∀ x, 0 ≤ f₀ x) (hf : ∀ x, f₀ x ≤ Cf * (1 + ‖x‖) ^ (-(2 * β)))
    (hϰ : ∀ n : ℕ, 2 ≤ n → 0 ≤ ϰ n ∧ ϰ n ≤ (n : ℝ) ^ C₁)
    {Atr : ℕ → ℝ} (hAtr : ∀ n, Atr n = (n : ℝ) ^ GaussianLean.truncC2 C₁ C₃ C₄ δ
        (B ^ 2 * Cf * GaussianLean.tailConst μE δ))
    {c C : ℝ} (hc : 0 < c) (hcC : c ≤ C)
    (hrange : ∀ᶠ n in atTop, ∀ u ∈ 𝒰 n, ∀ η ∈ H, ∀ j, R.ρ n j ≤ Atr n →
      c ≤ 1 + R.r n u η j ∧ 1 + R.r n u η j ≤ C)
    {Δ : ℕ → Fin q → ℝ} {mₑ e : ∀ n, Fin q → Fin (R.K n) → ℝ} {Cb Cs Ce : ℝ} (hCb : 0 ≤ Cb)
    (hCs : max Cb 1 ≤ Cs) (hCe : 0 ≤ Ce)
    (hM : ∀ n a j, R.M n a j = Cs * (Δ n a * mₑ n a j) * e n a j) (hΔm : ∀ n a j, 0 ≤ Δ n a * mₑ n a j)
    (he1 : ∀ n a j, 1 ≤ e n a j) (he : ∀ᶠ n in atTop, ∀ a j, R.ρ n j ≤ Atr n → e n a j ≤ Ce)
    (hV2 : ∀ᶠ n in atTop, ∀ u ∈ 𝒰 n, ∀ η ∈ H, ∀ j,
      HasFDerivAt (fun v => R.r n v η j) (R.Dr n u η j) u ∧
      (∀ a, HasFDerivAt (fun v => R.Dr n v η j (Pi.single a 1)) (R.D2r n a u η j) u) ∧
      (∀ a, |R.Dr n u η j (Pi.single a 1)| ≤ Cb * (Δ n a * mₑ n a j) * e n a j) ∧
      (∀ a b, |R.D2r n a u η j (Pi.single b 1)| ≤
        Cb * ((Δ n a * mₑ n a j) * (Δ n b * mₑ n b j)) * min (e n a j) (e n b j)))
    (hL2 : ∃ C' : ℝ, ∀ᶠ n in atTop, ∀ a, ∑ j, (Δ n a * mₑ n a j) ^ 2 * R.μ n j ≤ C')
    (hL4 : ∀ a, Tendsto (fun n => ∑ j, (Δ n a * mₑ n a j) ^ 4 * R.μ n j) atTop (𝓝 0))
    (hsup : ∀ a (ε : ℝ), 0 < ε → ∀ᶠ n in atTop, ∀ j, R.ρ n j ≤ Atr n → Δ n a * mₑ n a j ≤ ε)
    (hgr : ∀ᶠ n in atTop, ∀ u ∈ 𝒰 n, ∀ η ∈ H, ∀ j,
      |1 + R.r n u η j| ≤ (B * (n : ℝ) ^ C₄ * (1 + R.ρ n j) ^ κ) ^ 2 ∧
      R.r n u η j ^ 2 ≤ (B * (n : ℝ) ^ C₄ * (1 + R.ρ n j) ^ κ) ^ 2 ∧
      ∀ a, R.dr n a u η j ^ 2 ≤ (B * (n : ℝ) ^ C₄ * (1 + R.ρ n j) ^ κ) ^ 2)
    (hgrM : ∀ᶠ n in atTop, ∀ a j, R.M n a j ^ 2 ≤ (B * (n : ℝ) ^ C₄ * (1 + R.ρ n j) ^ κ) ^ 2 ∧
      R.M n a j ^ 4 ≤ (B * (n : ℝ) ^ C₄ * (1 + R.ρ n j) ^ κ) ^ 2) :
    (R.SpecOn 𝒰 H (c / 2) (2 * C) ∧
      ∀ᶠ n in atTop, ∀ u ∈ 𝒰 n, ∀ η ∈ H, sig (R.Φ n) (R.r n u η) ≤ max (C - 1) (1 - c) + 1) ∧
    R.HF2 H ∧ R.HF3 ∧ R.HF4 ∧ R.HF5 lam (C₀ * max Cv 1) d ∧ R.HE 𝒰 H := by
  set C₂ := GaussianLean.truncC2 C₁ C₃ C₄ δ (B ^ 2 * Cf * GaussianLean.tailConst μE δ)
  have hC₂ : 0 < C₂ := by
    simp only [C₂, GaussianLean.truncC2]
    have := le_max_left 0 (Real.log (B ^ 2 * Cf * GaussianLean.tailConst μE δ) / Real.log 2)
    positivity
  have hA : Tendsto Atr atTop atTop := by
    rw [show Atr = fun n : ℕ => (n : ℝ) ^ C₂ from funext hAtr]
    exact (tendsto_rpow_atTop hC₂).comp tendsto_natCast_atTop_atTop
  have hpow : Tendsto (fun n : ℕ => (n : ℝ) ^ (-C₃)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hC₃).comp tendsto_natCast_atTop_atTop
  -- the generic tail bound, with the filter written in terms of `Atr`
  have tail : ∀ n : ℕ, 2 ≤ n → ∀ v : Fin (R.K n) → ℝ, (∀ j, 0 ≤ v j) →
      (∀ j, v j ≤ (B * (n : ℝ) ^ C₄ * (1 + R.ρ n j) ^ κ) ^ 2) →
      ∑ j ∈ Finset.univ.filter (fun j => Atr n < R.ρ n j), v j * R.μ n j ≤ (n : ℝ) ^ (-C₃) := by
    intro n hn v hv0 hv
    rw [hAtr n]
    exact D.tail_le hδ hκβ (by linarith) hCf hC₁ hC₃.le hC₄ hκ hf0 hf hn (hϰ n hn).1 (hϰ n hn).2 v hv0 hv
  have hsmall : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, 2 ≤ n ∧ (n : ℝ) ^ (-C₃) ≤ ε := fun ε hε =>
    (eventually_ge_atTop 2).and (hpow.eventually (Iic_mem_nhds hε))
  have hG1 : ∀ n : ℕ, 2 ≤ n → ∀ j, 1 ≤ (B * (n : ℝ) ^ C₄ * (1 + R.ρ n j) ^ κ) ^ 2 := by
    intro n hn j
    have h1 : (1 : ℝ) ≤ (n : ℝ) ^ C₄ := Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ n)) hC₄
    have h2 : (1 : ℝ) ≤ (1 + R.ρ n j) ^ κ := Real.one_le_rpow (by linarith [D.ρ_nonneg n j]) hκ
    have h3 : (1 : ℝ) ≤ B * (n : ℝ) ^ C₄ * (1 + R.ρ n j) ^ κ := by
      have := mul_le_mul hB h1 zero_le_one (by linarith)
      have := mul_le_mul this h2 zero_le_one (by positivity)
      simpa using this
    exact one_le_pow₀ h3
  have ht0 : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      ∑ j ∈ Finset.univ.filter (fun j => Atr n < R.ρ n j), R.μ n j ≤ ε := fun ε hε => by
    filter_upwards [hsmall ε hε] with n hn
    have := tail n hn.1 (fun _ => 1) (fun _ => zero_le_one) (hG1 n hn.1)
    simp only [one_mul] at this
    exact this.trans hn.2
  have ht1 : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ u ∈ 𝒰 n, ∀ η ∈ H,
      ∑ j ∈ Finset.univ.filter (fun j => Atr n < R.ρ n j), |1 + R.r n u η j| * R.μ n j ≤ ε := fun ε hε => by
    filter_upwards [hsmall ε hε, hgr] with n hn hg u hu η hη
    exact (tail n hn.1 _ (fun _ => abs_nonneg _) (fun j => (hg u hu η hη j).1)).trans hn.2
  have ht2 : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ u ∈ 𝒰 n, ∀ η ∈ H,
      ∑ j ∈ Finset.univ.filter (fun j => Atr n < R.ρ n j), R.r n u η j ^ 2 * R.μ n j ≤ ε := fun ε hε => by
    filter_upwards [hsmall ε hε, hgr] with n hn hg u hu η hη
    exact (tail n hn.1 _ (fun _ => sq_nonneg _) (fun j => (hg u hu η hη j).2.1)).trans hn.2
  have htd : ∀ a (ε : ℝ), 0 < ε → ∀ᶠ n in atTop, ∀ u ∈ 𝒰 n, ∀ η ∈ H,
      ∑ j ∈ Finset.univ.filter (fun j => Atr n < R.ρ n j), R.dr n a u η j ^ 2 * R.μ n j ≤ ε := fun a ε hε => by
    filter_upwards [hsmall ε hε, hgr] with n hn hg u hu η hη
    exact (tail n hn.1 _ (fun _ => sq_nonneg _) (fun j => (hg u hu η hη j).2.2 a)).trans hn.2
  have htM2 : ∃ C' : ℝ, ∀ᶠ n in atTop, ∀ a,
      ∑ j ∈ Finset.univ.filter (fun j => Atr n < R.ρ n j), R.M n a j ^ 2 * R.μ n j ≤ C' := by
    refine ⟨1, ?_⟩
    filter_upwards [hsmall 1 one_pos, hgrM] with n hn hg a
    exact (tail n hn.1 _ (fun _ => sq_nonneg _) (fun j => (hg a j).1)).trans hn.2
  have htM4 : ∀ a, Tendsto (fun n =>
      ∑ j ∈ Finset.univ.filter (fun j => Atr n < R.ρ n j), R.M n a j ^ 4 * R.μ n j) atTop (𝓝 0) := by
    intro a
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hpow
      (Eventually.of_forall fun n => Finset.sum_nonneg fun j _ =>
        mul_nonneg (by positivity) (D.μ_nonneg n j)) ?_
    filter_upwards [eventually_ge_atTop 2, hgrM] with n hn hg
    exact tail n hn _ (fun _ => by positivity) (fun j => (hg a j).2)
  exact R.lk_verify_truncated hball hF3 lam hC₀ d hV1 hA hc hcC hrange hCb hCs hCe hM hΔm he1 he hV2 hL2 hL4
    hsup ht0 ht1 ht2 htd htM2 htM4

/-- **(N), truncated case** (`thm:lk-verify`, proof): with `e_n = (1+|ω|)^{κ_n}`, `κ_n → 0` and `γ'' < γ'`,
`(1+|ω|)^{κ_n} w_{γ'} ≤ w_{γ''}` (`w_γ = (1+|ω|)^{-γ}`) for all large `n`, at every frequency radius `|ω| ≥ 0`. -/
theorem trunc_weight_le {κ : ℕ → ℝ} (hκ : Tendsto κ atTop (𝓝 0)) {γ' γ'' : ℝ} (hγ : γ'' < γ') :
    ∀ᶠ n in atTop, ∀ x : ℝ, 0 ≤ x → (1 + x) ^ κ n * (1 + x) ^ (-γ') ≤ (1 + x) ^ (-γ'') := by
  filter_upwards [hκ.eventually (Iic_mem_nhds (sub_pos.2 hγ))] with n hn x hx
  have h0 : 0 < 1 + x := by linarith
  rw [← Real.rpow_add h0]
  exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith [show κ n ≤ γ' - γ'' from hn])

end FinRep

end MLEJets.Bridge
