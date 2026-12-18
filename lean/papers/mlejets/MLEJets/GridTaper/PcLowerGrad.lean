import MLEJets.GridTaper.PcLowerCells
import GaussianLean.Fourier.Smoothing

/-!
# `lem:pc-lower` with the gradient hypothesis (the mean-value step)

The paper states `lem:pc-lower` for `s` that is `C¹` on `{ω ∈ C_h : |ω| ≥ 1}` with `|∇s| ≤ C₂m̄_vm₁` there, and derives
in its proof the oscillation bounds `osc_R(s)(k) ≤ C_Rō(k)` (`C_R = CC₂R(1+R)^{A+1}`) and `osc_{r_L}(s)(k) ≤ C_rō(k)`
for `k ∈ C_h^δ`, `|k| ≥ ρ ≥ max{2R, 2r_L}`, `R ≥ 1`, `R ≤ δπ/h` (the segment `[k, k+ξ]` stays in `C_h` at distance
`≥ |k|/2 ≥ 1` from `0`). Here:

* `abs_sub_le_of_hasFDerivWithin_segment` (library, `GaussianLean/Fourier/Smoothing.lean`, with
  `norm_sub_le_of_mem_segment`): the mean value step on a segment contained in the set where `s` has a derivative
  (within the set) bounded by `B`;
* `osc_le_of_grad`: `|s(k+ξ) - s(k)| ≤ C₂C_g(1+r)^{A+1} r · m̄_v(k)m₁(k)` for `|ξ| ≤ r`, from `|∇s| ≤ C₂m̄_vm₁`
  along the segment, (e1) (`envBar_growth`) and `mEnv_shift`;
* `pc_lower_cells_grad`: **`lem:pc-lower` on the lattice cells with the paper's gradient hypothesis** in place of the
  two oscillation hypotheses of `pc_lower_cells` (the `ō`-comparability on cells is derived in `pc_lower` itself).
  The derivative is asked within the set `{ω ∈ C_h : |ω| ≥ 1}` (the weakest reading of "`C¹` there").
  The test vectors enter through `TraceLowerBound` (round 28a); Construction 1 realizes it in
  `pc_lower_construction1` (`MLEJets/GridTaper/PcLowerConstruction.lean`).
-/

noncomputable section
set_option linter.unusedSectionVars false

namespace MLEJets.PcLower
open MeasureTheory Set Filter Topology GaussianLean GaussianLean.TaperGrid GaussianLean.Taper Matrix
open scoped Real
set_option autoImplicit false

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **Oscillation from the gradient bound** (the mean-value step of the proof of `lem:pc-lower`): if `|∇s| ≤ C₂m̄m₁`
on `U ⊇ [k, k+ξ]`, `m̄` grows as `m̄(ω+ζ) ≤ C_g(1+|ζ|)^A m̄(ω)` and `|ξ| ≤ r`, then
`|s(k+ξ) - s(k)| ≤ C₂C_g(1+r)^{A+1}r · m̄(k)m₁(k)`. -/
lemma osc_le_of_grad {s : E → ℝ} {s' : E → E →L[ℝ] ℝ} {U : Set E} {eb : E → ℝ} {h C2 Cg A r : ℝ} (hC2 : 0 ≤ C2)
    (hCg : 0 ≤ Cg) (hA : 0 ≤ A) (heb0 : ∀ ω, 0 ≤ eb ω)
    (hgrow : ∀ ω ζ, eb (ω + ζ) ≤ Cg * (1 + ‖ζ‖) ^ A * eb ω)
    (hd : ∀ y ∈ U, HasFDerivWithinAt s (s' y) U y)
    (hb : ∀ y ∈ U, ‖s' y‖ ≤ C2 * eb y * mEnv h 1 (WithLp.ofLp y))
    {k ξ : E} (hξ : ‖ξ‖ ≤ r) (hseg : segment ℝ k (k + ξ) ⊆ U) :
    |s (k + ξ) - s k| ≤ C2 * Cg * (1 + r) ^ A * (1 + r) * r * (eb k * mEnv h 1 (WithLp.ofLp k)) := by
  have hr : 0 ≤ r := (norm_nonneg _).trans hξ
  set B := C2 * Cg * (1 + r) ^ A * (1 + r) * (eb k * mEnv h 1 (WithLp.ofLp k))
  have hB : ∀ y ∈ segment ℝ k (k + ξ), ‖s' y‖ ≤ B := by
    intro y hy
    have hyk := (GaussianLean.norm_sub_le_of_mem_segment hy).trans hξ
    have h1 : eb y ≤ Cg * (1 + r) ^ A * eb k := by
      have := hgrow k (y - k)
      rw [add_sub_cancel] at this
      refine this.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) (by linarith) hA) hCg) (heb0 k))
    have h2 : mEnv h 1 (WithLp.ofLp y) ≤ (1 + r) * mEnv h 1 (WithLp.ofLp k) := by
      have := (mEnv_shift (h := h) zero_le_one (WithLp.ofLp k) (WithLp.ofLp (y - k))).2
      rw [← WithLp.ofLp_add, add_sub_cancel, Real.rpow_one] at this
      refine this.trans (mul_le_mul_of_nonneg_right ?_ (mEnv_nonneg _ _ _))
      have := norm_ofLp_le (y - k)
      linarith
    calc ‖s' y‖ ≤ C2 * eb y * mEnv h 1 (WithLp.ofLp y) := hb y (hseg hy)
      _ ≤ C2 * (Cg * (1 + r) ^ A * eb k) * ((1 + r) * mEnv h 1 (WithLp.ofLp k)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1 hC2) h2 (mEnv_nonneg _ _ _)
            (mul_nonneg hC2 (by have := heb0 k; positivity))
      _ = B := by simp only [B]; ring
  have hB0 : 0 ≤ B := by have := heb0 k; have := mEnv_nonneg h 1 (WithLp.ofLp k); positivity
  calc |s (k + ξ) - s k| ≤ B * ‖ξ‖ := abs_sub_le_of_hasFDerivWithin_segment hseg hd hB
    _ ≤ B * r := mul_le_mul_of_nonneg_left hξ hB0
    _ = _ := by simp only [B]; ring

/-- The segment from a point `k` of `C_h^δ` with `|k| ≥ ρ` by `|ξ| ≤ r`, `r ≤ δπ/h`, `2r ≤ ρ`, `2 ≤ ρ` stays in
`{ω ∈ C_h : |ω| ≥ 1}`. -/
lemma segment_subset_Ch_ge_one {h δ ρ r : ℝ} {k ξ : E} (hk : ∀ i, |k i| ≤ (1 - δ) * π / h) (hkρ : ρ ≤ ‖k‖)
    (hξ : ‖ξ‖ ≤ r) (hrδ : r ≤ δ * π / h) (h2r : 2 * r ≤ ρ) (h2 : 2 ≤ ρ) :
    segment ℝ k (k + ξ) ⊆ {ω | ω ∈ Ch h ∧ 1 ≤ ‖ω‖} := by
  intro y hy
  have hyk := (GaussianLean.norm_sub_le_of_mem_segment hy).trans hξ
  refine ⟨fun i => ?_, ?_⟩
  · have h1 : |y i - k i| ≤ ‖y - k‖ := by
      have := PiLp.norm_apply_le (y - k) i
      simpa [Real.norm_eq_abs] using this
    have e : y i = k i + (y i - k i) := by ring
    rw [e]
    calc |k i + (y i - k i)| ≤ |k i| + |y i - k i| := abs_add_le _ _
      _ ≤ (1 - δ) * π / h + δ * π / h := by linarith [hk i]
      _ = π / h := by ring
  · have := norm_sub_norm_le k (k - y)
    rw [sub_sub_cancel, norm_sub_rev] at this
    show 1 ≤ ‖y‖
    linarith

/-- **`lem:pc-lower` on the lattice cells, with the paper's gradient hypothesis.** As `pc_lower_cells`, with the two
oscillation hypotheses replaced by: `s` has a derivative `s'` within `{ω ∈ C_h : |ω| ≥ 1}` at each of its points, with
`‖s'‖ ≤ C₂m̄_vm₁` there; `R ≥ 1` and `ρ ≥ max{2R, 2r_L}` (`r_L = √d a`), as in the paper. -/
theorem pc_lower_cells_grad {F : ℝ → E → ℝ} {β Cf c0 CI : ℝ} (hF : GridHyp F β Cf c0 CI)
    {χ : E → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0) {A : ℝ} (hA : 0 ≤ A)
    {q : ℕ} {hs : ℕ → ℝ} (hpos : ∀ n, 0 < hs n) (hlim : Tendsto hs atTop (𝓝 0))
    {Me : Fin q → ℕ → (Fin d → ℝ) → ℝ} {Δ : Fin q → ℕ → ℝ}
    (henv : ∀ a, GridEnvSys hs (Me a) (Δ a) A) (hM0 : ∀ a n x, 0 ≤ Me a n x)
    (hMc : ∀ a n, Continuous (Me a n)) (hΔ0 : ∀ a n, 0 ≤ Δ a n) {C2 : ℝ} (hC2 : 0 ≤ C2) :
    ∃ Cδ, 0 ≤ Cδ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 4 →
      ∀ a : ℝ, 0 < a → ∃ Cτ, 0 ≤ Cτ ∧ ∀ Mx : ℝ, 0 ≤ Mx → ∃ CM, 0 ≤ CM ∧
      ∀ (R η : ℝ), 1 ≤ R → 0 < η → η ≤ 1 →
      ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ n in atTop,
      ∀ (ρ : ℝ), 2 * R ≤ ρ → 2 * (√d * a) ≤ ρ →
        ∀ (σ : ↥(boxIdx d a ρ ((1 - δ) * π / hs n)) → ℝ) (κ Tr : ℝ), 0 ≤ κ →
        ∀ (v : Fin q → ℝ) (s : E → ℝ) (s' : E → E →L[ℝ] ℝ) (Sinf : ℝ), Measurable s →
          (∀ ω, |s ω| ≤ C2 * envBar (fun a => Me a n) (fun a => Δ a n) v ω) → (∀ ω, |s ω| ≤ Sinf) →
          (∀ y ∈ {ω : E | ω ∈ Ch (hs n) ∧ 1 ≤ ‖ω‖}, HasFDerivWithinAt s (s' y) {ω : E | ω ∈ Ch (hs n) ∧ 1 ≤ ‖ω‖} y) →
          (∀ y ∈ {ω : E | ω ∈ Ch (hs n) ∧ 1 ≤ ‖ω‖},
            ‖s' y‖ ≤ C2 * envBar (fun a => Me a n) (fun a => Δ a n) v y * mEnv (hs n) 1 (WithLp.ofLp y)) →
          (∀ k : ↥(boxIdx d a ρ ((1 - δ) * π / hs n)),
            σ k = sQ (F (hs n)) s (hs n) χ (lcPt d a k.1) / Nk (F (hs n)) (hs n) χ (lcPt d a k.1)) →
          GaussianLean.R1.TraceLowerBound κ (a ^ d) η Tr σ →
          κ *
            ((1 - η) * (∫ ω in Ch (hs n), s ω ^ 2) -
              (Cδ * δ + Cτ * η⁻¹ * tauT χ (A + 2 * β) R ^ 2 + ε n) * ∑ a, v a ^ 2 -
              (1 + C2 ^ 2) * (∫ ω in Ch (hs n) ∩ Metric.ball (0 : E) (ρ + √d * a),
                (s ω ^ 2 + envBar (fun a => Me a n) (fun a => Δ a n) v ω ^ 2)) -
              η⁻¹ * (3 * (a ^ d * (boxIdx d a ρ ((1 - δ) * π / hs n)).card * (CM * Sinf * hs n ^ Mx) ^ 2))) ≤ Tr := by
  have hp := Real.pi_pos
  -- the growth constant of `m̄_v`
  choose Ce1 hCe1 using fun b => (henv b).e1
  set Cg := ∑ b, |Ce1 b|
  have hCg : 0 ≤ Cg := Finset.sum_nonneg fun b _ => abs_nonneg _
  have hCe1le : ∀ b, Ce1 b ≤ Cg := fun b =>
    (le_abs_self _).trans (Finset.single_le_sum (f := fun c => |Ce1 c|) (fun c _ => abs_nonneg _)
      (Finset.mem_univ b))
  obtain ⟨Cδ, hCδ, H⟩ := pc_lower_cells hF hχ hne hA hpos hlim henv hM0 hMc hΔ0 hC2
  refine ⟨Cδ, hCδ, fun δ hδ hδ4 a ha => ?_⟩
  obtain ⟨Cτ, hCτ, H2⟩ := H δ hδ hδ4 a ha
  refine ⟨Cτ, hCτ, fun Mx hMx => ?_⟩
  obtain ⟨CM, hCM, H3⟩ := H2 Mx hMx
  refine ⟨CM, hCM, fun R η hR hη hη1 => ?_⟩
  have hsq := Real.sqrt_nonneg (d : ℝ)
  set rL := √d * a with hrL_def
  have hrL0 : 0 ≤ rL := by positivity
  set CR := C2 * Cg * (1 + R) ^ A * (1 + R) * R
  set Cr := C2 * Cg * (1 + rL) ^ A * (1 + rL) * rL
  obtain ⟨ε, hε, H4⟩ := H3 R CR Cr η (by linarith) (by positivity) (by positivity) hη hη1
  refine ⟨ε, hε, ?_⟩
  set c := δ * π / (R + rL + 1)
  have hc : 0 < c := by positivity
  filter_upwards [H4, hlim.eventually (ge_mem_nhds hc)] with n hn hnc
  intro ρ hρR hρr σ κ Tr hκ0 v s s' Sinf hs_meas hsm hsinf hd hb hσ hTr
  have hh := hpos n
  have hrδ : ∀ r, 0 ≤ r → r ≤ R + rL → r ≤ δ * π / hs n := by
    intro r hr0 hr
    rw [le_div_iff₀ hh]
    have : (R + rL + 1) * hs n ≤ (R + rL + 1) * c := mul_le_mul_of_nonneg_left hnc (by positivity)
    have e : (R + rL + 1) * c = δ * π := by simp only [c]; field_simp
    nlinarith
  set eb := envBar (fun a => Me a n) (fun a => Δ a n) v
  have heb0 : ∀ ω, 0 ≤ eb ω := envBar_nonneg (fun b => hM0 b n) (fun b => hΔ0 b n) v
  have hgrow : ∀ ω ζ, eb (ω + ζ) ≤ Cg * (1 + ‖ζ‖) ^ A * eb ω :=
    envBar_growth hA (fun b => hΔ0 b n) (fun b x y => (hCe1 b n x y).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hCe1le b) (by positivity)) (hM0 b n x))) (fun b => hM0 b n) hCg v
  have hosc : ∀ r, 0 ≤ r → r ≤ R + rL → 2 * r ≤ ρ → ∀ k : ↥(boxIdx d a ρ ((1 - δ) * π / hs n)), ∀ ξ : E,
      ‖ξ‖ ≤ r → |s (lcPt d a k.1 + ξ) - s (lcPt d a k.1)| ≤
        C2 * Cg * (1 + r) ^ A * (1 + r) * r * (eb (lcPt d a k.1) * mEnv (hs n) 1 (WithLp.ofLp (lcPt d a k.1))) := by
    intro r hr0 hr h2r k ξ hξ
    obtain ⟨hk, hkρ⟩ := (mem_boxIdx ha k.1).1 k.2
    exact osc_le_of_grad hC2 hCg hA heb0 hgrow hd hb hξ
      (segment_subset_Ch_ge_one hk hkρ hξ (hrδ r hr0 hr) h2r (by linarith))
  exact hn ρ σ κ Tr hκ0 v s Sinf hs_meas hsm hsinf
    (hosc R (by linarith) (by linarith) hρR) (hosc rL hrL0 (by linarith) hρr) hσ hTr

end MLEJets.PcLower
