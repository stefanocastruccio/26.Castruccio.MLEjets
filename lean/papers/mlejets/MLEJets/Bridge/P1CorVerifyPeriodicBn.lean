import MLEJets.Bridge.P1CorVerifyPeriodicEv
import MLEJets.Bridge.P1QuidentB

/-!
# `cor:verify`(b), periodic designs, part 77: the paper's `B_n` and the paper's identifiability hypothesis

Paper: `supp/part1.tex` l.445-447 (`thm:gdperiodic`: "if moreover `∫_{C_{h,Λ}} tr{(G_{h,ϑ₀}⁻¹G_{h,ϑ} − I)²} ≥
c|Δ_h⁻¹(ϑ−ϑ₀)|² − C` on `Θ`"), and l.494 (`B_n = ∫_{C_{h,Λ}} tr{(G_{h,ϑ₀}⁻¹G_{h,ϑ} − I)²}`).

* `fThR`: `f_{ϑ,η₀}` in coordinates `ℝ^d`; `fThR_θ0 : fThR θ₀ = f0R`;
* **`BnPerθ`**: the paper's `∫_{C_{h,Λ}} tr{(G_{h,ϑ₀}⁻¹G_{h,ϑ} − I)²}` (real part of the trace);
* **`BnPer`**: `B_n(u) = BnPerθ (ϑ₀ + Δₙu)`, the `B_n` of the proof of `thm:gdperiodic` (l.494);
* `PerPatternBn.G_sub`, `rThR`, `fThR_sub_f0R` (`f_ϑ − f₀ = r_ϑf₀`), `fThR_le` (`f_ϑ ≤ B(1+|ω|)^{-s}` on `U`);
* **`BnPerθ_eq_trI`**, **`BnPerθ_eq_trI_U`**: `B_n(ϑ) = ∫_{C_{h,Λ}} tr(G_h[f₀]⁻¹G_h[r_ϑf₀]G_h[f₀]⁻¹G_h[r_ϑf₀])`
  (`tr𝓑_ϑ² = tr{(G_{h,ϑ₀}⁻¹G_{h,ϑ}−I)²}`, l.494), i.e. `B_n` is the `trI`-integral the taper chain bounds;
* `wP_succ_le_of_half`, **`rTh_osc_unif`**: oscillation of `r_ϑ` relative to its envelope `Σ_a|ϑ_a−ϑ₀_a|w_{γ_a}`,
  uniformly in `ϑ ∈ Θ` (from the `ω`-gradient bounds at every `ϑ ∈ Θ`, the hypotheses of `rTh_bounds`);
* **`excluded_freq_rTh`**: `∫_S tr{(G_{h,ϑ₀}⁻¹G_h[r_ϑf₀])²} ≤ p∫_S(C_em̄_{ϑ−ϑ₀})²` on parts of the cell (l.480-483
  with `r_ϑ` in place of `s_v`);
* `rTh_env` (`|r_ϑ| ≤ e^{C_ℓqR_U}C_ℓΣ_a|ϑ_a−ϑ₀_a|w_{γ_a}` on `U`, structure fields only), **`rTh_f0_osc_unif`**
  (oscillation of `r_ϑf₀` relative to `m̄_{ϑ−ϑ₀}f₀`, uniformly in `ϑ ∈ Θ`: the `hslow` input of `trace_blockX_main_dom`
  for `g = r_ϑf₀`);
* `measurable_rThR_f0R`, `trI_rTh_bounds`, **`hLow_of_outer`**: `hLow` follows from the same lower bound with `B_n`
  replaced by the integral over `C_{h,Λ}∖B(0,ρ)` (l.497, "the contribution of `B(0,ρ)` is at most `C_ρ`");
* `hID_of_paper`: the paper's identifiability hypothesis (on `Θ`, with `Δ_h = diag(Ĩ^per_h)^{-1/2}`) gives the
  hypothesis `hID` of `cor_verify_b_periodic_full_paper_ev` for `Bn = BnPer`;
* **`cor_verify_b_periodic_full_paper_Bn`**: `cor_verify_b_periodic_full_paper_ev` with `Bn` the paper's `B_n` and the
  identifiability hypothesis literally as in the paper (l.445-446). `hLow` (the lower bound of the information part
  applied to `r_ϑ`, l.494-498, a proof step of the paper, not an assumption) is still a hypothesis, now stated for the
  concrete `B_n`;
* **`cor_verify_b_periodic_full_paper_out`**: the same with `hLow` replaced by `hOut` (the lower bound restricted to
  `C_{h,Λ}∖B(0,ρ)`), still a proof step of the paper, not an assumption.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.Bridge.P1ScoreFamily

open Real MeasureTheory Filter Topology Matrix Set GaussianLean MLEJets.Periodic Metric
open GaussianLean.Skeleton GaussianLean.Skeleton.LK
open scoped ComplexOrder
open GaussianLean.R1 MLEJets.Part1Lower

variable {d : ℕ} {q p : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] (P : P1ScoreFamily q N d)

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- `f_{ϑ,η₀}` in coordinates `ℝ^d`. -/
def fThR (θ : Fin q → ℝ) (v : Fin d → ℝ) : ℝ := Real.exp (P.ℓ θ P.η0 (WithLp.toLp 2 v))

lemma fThR_θ0 : P.fThR P.θ0 = P.f0R := rfl

/-- **The paper's `B_n` at a parameter** (`supp/part1.tex` l.445, l.494):
`∫_{C_{h,Λ}} tr{(G_{h,ϑ₀}⁻¹G_{h,ϑ} − I)²} dω`. -/
def BnPerθ (Pat : PerPattern d p) (h : ℝ) (θ : Fin q → ℝ) : ℝ :=
  ∫ ω in Pat.cell h, (((Pat.G h P.f0R ω)⁻¹ * Pat.G h (P.fThR θ) ω - 1) *
    ((Pat.G h P.f0R ω)⁻¹ * Pat.G h (P.fThR θ) ω - 1)).trace.re

/-- **`B_n(u)`**, `ϑ = ϑ₀ + Δₙu` (the local parametrisation of the model). -/
def BnPer (Pat : PerPattern d p) (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → E) (hx : ∀ n, Function.Injective (x n))
    (h : ℕ → ℝ) (n : ℕ) (u : Fin q → ℝ) : ℝ :=
  P.BnPerθ Pat (h n) (p3Loc P.θ0 (P.Δn K x hx n) u)


/-! ### `B_n` as the trace integral of the symbol `r_ϑ` -/

namespace PerPatternBn

variable {d p : ℕ} (Pat : PerPattern d p)

/-- **`G_h` is additive in the density**: `G_h[f − g] = G_h[f] − G_h[g]` (summable aliases). -/
lemma G_sub (h : ℝ) {f g : (Fin d → ℝ) → ℝ} (ω : Fin d → ℝ) (hf : Summable fun k => f (Pat.als h ω k))
    (hg : Summable fun k => g (Pat.als h ω k)) :
    Pat.G h (fun v => f v - g v) ω = Pat.G h f ω - Pat.G h g ω := by
  ext r s
  simp only [PerPattern.G, Matrix.of_apply, Matrix.sub_apply]
  rw [← Summable.tsum_sub (Pat.summable_G_term hf r s) (Pat.summable_G_term hg r s)]
  refine tsum_congr fun k => ?_
  push_cast
  ring

end PerPatternBn

/-- `r_ϑ` in coordinates `ℝ^d`. -/
def rThR (θ : Fin q → ℝ) (v : Fin d → ℝ) : ℝ := P.rTh θ (WithLp.toLp 2 v)

lemma fThR_sub_f0R (θ : Fin q → ℝ) (v : Fin d → ℝ) : P.fThR θ v - P.f0R v = P.rThR θ v * P.f0R v := by
  simp only [fThR, rThR, rTh, f0R]
  have := Real.exp_pos (P.ℓ P.θ0 P.η0 (WithLp.toLp 2 v))
  field_simp

/-- **`B_n` is the Whittle-type trace integral of the symbol `r_ϑ`** (`supp/part1.tex` l.494: `𝓑_ϑ =
G_{h,ϑ₀}^{-1/2}(G_{h,ϑ}−G_{h,ϑ₀})G_{h,ϑ₀}^{-1/2}`, `tr𝓑_ϑ² = tr{(G_{h,ϑ₀}⁻¹G_{h,ϑ}−I)²}`):
`B_n(ϑ) = ∫_{C_{h,Λ}} tr(G_h[f₀]⁻¹G_h[r_ϑf₀]G_h[f₀]⁻¹G_h[r_ϑf₀])`, for summable aliases of `f_ϑ`. -/
theorem BnPerθ_eq_trI (Pat : PerPattern d p) (hD : Pat.Distinct) {h : ℝ} (hh : 0 < h) (θ : Fin q → ℝ)
    (hsθ : ∀ ω, Summable fun k => P.fThR θ (Pat.als h ω k)) :
    P.BnPerθ Pat h θ = ∫ ω in Pat.cell h,
      Pat.trI h P.f0R (fun v => P.rThR θ v * P.f0R v) (fun v => P.rThR θ v * P.f0R v) ω := by
  unfold BnPerθ
  refine setIntegral_congr_fun (Pat.cell_measurable h) fun ω _ => ?_
  have hs0 : Summable fun k => P.f0R (Pat.als h ω k) := Pat.summable_als hh P.s_gt P.f0R_le ω
  have hpd : (Pat.G h P.f0R ω).PosDef := Pat.G_posDef hD hh.ne' hs0 fun k => P.f0R_pos _
  have hu : IsUnit (Pat.G h P.f0R ω).det := isUnit_iff_ne_zero.2 hpd.det_pos.ne'
  have hr : Pat.G h (fun v => P.rThR θ v * P.f0R v) ω = Pat.G h (P.fThR θ) ω - Pat.G h P.f0R ω := by
    rw [← PerPatternBn.G_sub Pat h ω (hsθ ω) hs0]
    congr 1; funext v; rw [P.fThR_sub_f0R]
  have hA : (Pat.G h P.f0R ω)⁻¹ * Pat.G h (P.fThR θ) ω - 1 =
      (Pat.G h P.f0R ω)⁻¹ * Pat.G h (fun v => P.rThR θ v * P.f0R v) ω := by
    rw [hr, Matrix.mul_sub, Matrix.nonsing_inv_mul _ hu]
  rw [hA]
  simp only [PerPattern.trI, Matrix.mul_assoc]


/-- **Power decay of `f_ϑ` on `U`**: `|f_ϑ(v)| ≤ B(1+|v|)^{-s}` (from `|ℓ_ϑ − ℓ_{ϑ₀}| ≤ C_ℓΣ_a|ϑ_a−ϑ₀_a|`). -/
lemma fThR_le {θ : Fin q → ℝ} (hθ : θ ∈ P.U) :
    ∃ B, ∀ v, |P.fThR θ v| ≤ B * (1 + ‖v‖) ^ (-P.s) := by
  set δ : Fin q → ℝ := θ - P.θ0
  have hθe : P.θ0 + δ = θ := by simp [δ]
  refine ⟨Real.exp (P.Cℓ * ∑ a, |δ a|) * P.C0, fun v => ?_⟩
  have h1 := P.ell_loc_sub_le (δ := δ) (by rw [hθe]; exact hθ) (WithLp.toLp 2 v)
  rw [hθe] at h1
  have h2 : P.Cℓ * ∑ a, |δ a| * wN (P.γ a) ‖(WithLp.toLp 2 v : E)‖ ≤ P.Cℓ * ∑ a, |δ a| :=
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => by
      have := wN_le_one' (P.γ a) (P.γ_nonneg a) (WithLp.toLp 2 v : E)
      have := abs_nonneg (δ a)
      nlinarith) P.Cℓ_nonneg
  have hf : P.fThR θ v = P.f0R v * Real.exp (P.ℓ θ P.η0 (WithLp.toLp 2 v) - P.ℓ P.θ0 P.η0 (WithLp.toLp 2 v)) := by
    simp only [fThR, f0R, Real.exp_sub]
    field_simp
  rw [hf, abs_mul, abs_of_pos (Real.exp_pos _)]
  have h3 : Real.exp (P.ℓ θ P.η0 (WithLp.toLp 2 v) - P.ℓ P.θ0 P.η0 (WithLp.toLp 2 v)) ≤
      Real.exp (P.Cℓ * ∑ a, |δ a|) := Real.exp_le_exp.2 ((le_abs_self _).trans (h1.trans h2))
  calc |P.f0R v| * Real.exp (P.ℓ θ P.η0 (WithLp.toLp 2 v) - P.ℓ P.θ0 P.η0 (WithLp.toLp 2 v))
      ≤ P.C0 * (1 + ‖v‖) ^ (-P.s) * Real.exp (P.Cℓ * ∑ a, |δ a|) :=
        mul_le_mul (P.f0R_le v) h3 (Real.exp_pos _).le (le_trans (abs_nonneg _) (P.f0R_le v))
    _ = _ := by ring

/-- **`B_n(ϑ)` as the trace integral of `r_ϑ`, on `U`.** -/
theorem BnPerθ_eq_trI_U (Pat : PerPattern d p) (hD : Pat.Distinct) {h : ℝ} (hh : 0 < h) {θ : Fin q → ℝ}
    (hθ : θ ∈ P.U) :
    P.BnPerθ Pat h θ = ∫ ω in Pat.cell h,
      Pat.trI h P.f0R (fun v => P.rThR θ v * P.f0R v) (fun v => P.rThR θ v * P.f0R v) ω := by
  obtain ⟨B, hB⟩ := P.fThR_le hθ
  exact P.BnPerθ_eq_trI Pat hD hh θ fun ω => Pat.summable_als hh P.s_gt hB ω


/-! ### Uniform oscillation of `r_ϑ` relative to its envelope -/

/-- `(1+|y|)^{-(γ+1)} ≤ 2^{γ+1}(1+|ξ|)^{-γ}(1+|ξ|)⁻¹` when `1+|ξ| ≤ 2(1+|y|)`. -/
lemma wP_succ_le_of_half {γ : ℝ} (hγ : 0 ≤ γ) {y ξ : E} (hy : 1 + ‖ξ‖ ≤ 2 * (1 + ‖y‖)) :
    wP (γ + 1) y ≤ 2 ^ (γ + 1) * (wP γ ξ * (1 + ‖ξ‖)⁻¹) := by
  have hξ : 0 < 1 + ‖ξ‖ := by positivity
  have h1 : (1 + ‖y‖) ^ (-(γ + 1)) ≤ ((1 + ‖ξ‖) / 2) ^ (-(γ + 1)) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
  have h2 : ((1 + ‖ξ‖) / 2) ^ (-(γ + 1)) = 2 ^ (γ + 1) * ((1 + ‖ξ‖) ^ (-γ) * (1 + ‖ξ‖)⁻¹) := by
    rw [Real.div_rpow hξ.le (by norm_num), Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),
      show -(γ + 1) = -γ + -1 by ring, Real.rpow_add hξ, Real.rpow_neg_one, div_inv_eq_mul]
    ring
  unfold wP
  rw [← h2]; exact h1

/-- **Uniform oscillation of `r_ϑ = f_ϑ/f₀ − 1`** (the input `osc_R → 0` of the lower bound applied to `r_ϑ`,
`supp/part1.tex` l.494-496), from the `ω`-gradient bounds at every parameter of `Θ` (the hypotheses of `rTh_bounds`,
consequences of ass:B (B1)-(B2) on `Θ'`, `supp/part3.tex` l.36-41): for every `R` and `ε > 0` there is `ρ` with
`|r_ϑ(ξ+ζ) − r_ϑ(ξ)| ≤ εΣ_a|ϑ_a−ϑ₀_a|w_{γ_a}(ξ)` for all `ϑ ∈ Θ`, `|ξ| ≥ ρ`, `|ζ| ≤ R`. -/
theorem rTh_osc_unif {Θ : Set (Fin q → ℝ)} (hΘU : Θ ⊆ P.U) (hθ0 : P.θ0 ∈ Θ)
    (Lω : (Fin q → ℝ) → E → (E →L[ℝ] ℝ)) {A : ℝ}
    (hLd : ∀ θ ∈ Θ, ∀ ω : E, ω ≠ 0 → HasFDerivAt (P.ℓ θ P.η0) (Lω θ ω) ω)
    (hLdiff : ∀ θ ∈ Θ, ∀ ω : E, ω ≠ 0 →
      ‖Lω θ ω - Lω P.θ0 ω‖ ≤ A * ∑ a, |θ a - P.θ0 a| * (wP (P.γ a) ω * wP 1 ω)) :
    ∀ R ε : ℝ, 0 < ε → ∃ ρ : ℝ, ∀ θ ∈ Θ, ∀ ξ : E, ρ ≤ ‖ξ‖ → ∀ ζ : E, ‖ζ‖ ≤ R →
      |P.rTh θ (ξ + ζ) - P.rTh θ ξ| ≤ ε * ∑ a, |θ a - P.θ0 a| * wP (P.γ a) ξ := by
  obtain ⟨Ce, Cg, hb⟩ := P.rTh_bounds hΘU hθ0 Lω hLd hLdiff
  intro R ε hε
  set G : ℝ := ∑ a, (2 : ℝ) ^ (P.γ a + 1)
  have hG : 0 ≤ G := Finset.sum_nonneg fun a _ => by positivity
  refine ⟨max (2 * |R| + 1) ((|Cg| + 1) * (|R| + 1) * (G + 1) / ε), fun θ hθ ξ hξ ζ hζ => ?_⟩
  obtain ⟨-, hder, hbd⟩ := hb θ hθ
  have hR : 0 ≤ R := (norm_nonneg ζ).trans hζ
  have hξ1 : 2 * |R| + 1 ≤ ‖ξ‖ := (le_max_left _ _).trans hξ
  have hξ2 : (|Cg| + 1) * (|R| + 1) * (G + 1) / ε ≤ ‖ξ‖ := (le_max_right _ _).trans hξ
  rw [abs_of_nonneg hR] at hξ1
  set S : ℝ := ∑ a, |θ a - P.θ0 a| * wP (P.γ a) ξ
  have hS : 0 ≤ S := Finset.sum_nonneg fun a _ => mul_nonneg (abs_nonneg _) (wP_nonneg _ _)
  set seg := segment ℝ ξ (ξ + ζ)
  have hsub : seg ⊆ Metric.closedBall ξ R :=
    (convex_closedBall ξ R).segment_subset (Metric.mem_closedBall_self hR)
      (by rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]; exact hζ)
  have hy : ∀ y ∈ seg, ‖ξ‖ - R ≤ ‖y‖ := fun y hy' => by
    have := hsub hy'
    rw [Metric.mem_closedBall, dist_eq_norm] at this
    have := norm_sub_norm_le ξ y
    rw [← norm_neg (ξ - y), neg_sub] at this
    linarith
  set Bd : ℝ := |Cg| * ∑ a, |θ a - P.θ0 a| * (2 ^ (P.γ a + 1) * (wP (P.γ a) ξ * (1 + ‖ξ‖)⁻¹))
  have hderiv : ∀ y ∈ seg, HasFDerivWithinAt (P.rTh θ)
      (Real.exp (P.ℓ θ P.η0 y - P.ℓ P.θ0 P.η0 y) • (Lω θ y - Lω P.θ0 y)) seg y := fun y hy' => by
    have : y ≠ 0 := by
      intro h0; have := hy y hy'; rw [h0, norm_zero] at this; linarith
    exact (hder y this).hasFDerivWithinAt
  have hbound : ∀ y ∈ seg, ‖Real.exp (P.ℓ θ P.η0 y - P.ℓ P.θ0 P.η0 y) • (Lω θ y - Lω P.θ0 y)‖ ≤ Bd := by
    intro y hy'
    have hy0 : y ≠ 0 := by
      intro h0; have := hy y hy'; rw [h0, norm_zero] at this; linarith
    refine (hbd y hy0).trans ?_
    have hT : 0 ≤ ∑ a, |θ a - P.θ0 a| * wP (P.γ a + 1) y :=
      Finset.sum_nonneg fun a _ => mul_nonneg (abs_nonneg _) (wP_nonneg _ _)
    refine (mul_le_mul_of_nonneg_right (le_abs_self Cg) hT).trans
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => ?_) (abs_nonneg _))
    refine mul_le_mul_of_nonneg_left (wP_succ_le_of_half (P.γ_nonneg a) ?_) (abs_nonneg _)
    have := hy y hy'; linarith
  have hmvt := (convex_segment ξ (ξ + ζ)).norm_image_sub_le_of_norm_hasFDerivWithin_le hderiv hbound
    (left_mem_segment ℝ ξ (ξ + ζ)) (right_mem_segment ℝ ξ (ξ + ζ))
  rw [add_sub_cancel_left, Real.norm_eq_abs] at hmvt
  refine hmvt.trans ?_
  have hξp : 0 < 1 + ‖ξ‖ := by positivity
  have hBd : Bd ≤ |Cg| * (G * (1 + ‖ξ‖)⁻¹) * S := by
    simp only [Bd, S, Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    have h2 : (2 : ℝ) ^ (P.γ a + 1) ≤ G :=
      Finset.single_le_sum (f := fun a => (2 : ℝ) ^ (P.γ a + 1)) (fun b _ => by positivity) (Finset.mem_univ a)
    have := wP_nonneg (P.γ a) ξ
    have := abs_nonneg (θ a - P.θ0 a)
    have hi : 0 ≤ (1 + ‖ξ‖)⁻¹ := by positivity
    have := abs_nonneg Cg
    have hw : 0 ≤ |θ a - P.θ0 a| * (wP (P.γ a) ξ * (1 + ‖ξ‖)⁻¹) := by positivity
    calc |Cg| * (|θ a - P.θ0 a| * (2 ^ (P.γ a + 1) * (wP (P.γ a) ξ * (1 + ‖ξ‖)⁻¹)))
        = |Cg| * 2 ^ (P.γ a + 1) * (|θ a - P.θ0 a| * (wP (P.γ a) ξ * (1 + ‖ξ‖)⁻¹)) := by ring
      _ ≤ |Cg| * G * (|θ a - P.θ0 a| * (wP (P.γ a) ξ * (1 + ‖ξ‖)⁻¹)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (abs_nonneg _)) hw
      _ = _ := by ring
  have hkey : |Cg| * (G * (1 + ‖ξ‖)⁻¹) * ‖ζ‖ ≤ ε := by
    rw [← div_eq_mul_inv]
    have h3 : (|Cg| + 1) * (|R| + 1) * (G + 1) ≤ ε * (1 + ‖ξ‖) := by
      rw [div_le_iff₀ hε] at hξ2; nlinarith
    have h4 : |Cg| * G * ‖ζ‖ ≤ (|Cg| + 1) * (|R| + 1) * (G + 1) := by
      have hζR : ‖ζ‖ ≤ |R| + 1 := by rw [abs_of_nonneg hR]; linarith
      have hC0 := abs_nonneg Cg
      calc |Cg| * G * ‖ζ‖ ≤ (|Cg| + 1) * (G + 1) * (|R| + 1) := by
            apply mul_le_mul (mul_le_mul (by linarith) (by linarith) hG (by linarith)) hζR
              (norm_nonneg _) (by positivity)
        _ = _ := by ring
    rw [show |Cg| * (G / (1 + ‖ξ‖)) * ‖ζ‖ = |Cg| * G * ‖ζ‖ / (1 + ‖ξ‖) by ring, div_le_iff₀ hξp]
    linarith
  calc Bd * ‖ζ‖ ≤ |Cg| * (G * (1 + ‖ξ‖)⁻¹) * S * ‖ζ‖ := mul_le_mul_of_nonneg_right hBd (norm_nonneg _)
    _ = (|Cg| * (G * (1 + ‖ξ‖)⁻¹) * ‖ζ‖) * S := by ring
    _ ≤ ε * S := mul_le_mul_of_nonneg_right hkey hS


/-! ### Excluded frequencies for `r_ϑ` -/

/-- **The excluded-frequency bound for `r_ϑ`** (`supp/part1.tex` l.480-483 with `r_ϑ` in place of `s_v`, as used at
l.494-497): if `|r_ϑ| ≤ C_eΣ_a|ϑ_a−ϑ₀_a|w_{γ_a}` (`rTh_bounds`), then on any measurable part `S` of the Voronoi cell
`∫_S tr{(G_{h,ϑ₀}⁻¹G_h[r_ϑf₀])²} ≤ p∫_S (C_e m̄_{ϑ−ϑ₀})²`. -/
theorem excluded_freq_rTh (Pat : PerPattern d p) (hD : Pat.Distinct) {h : ℝ} (hh : 0 < h) {θ : Fin q → ℝ}
    (hθ : θ ∈ P.U) {Ce : ℝ} (hCe : 0 ≤ Ce)
    (hre : ∀ ω : E, |P.rTh θ ω| ≤ Ce * ∑ a, |θ a - P.θ0 a| * wP (P.γ a) ω)
    {S : Set (Fin d → ℝ)} (hS : S ⊆ Pat.cell h) (hSm : MeasurableSet S) :
    ∫ ω in S, Pat.trI h P.f0R (fun v => P.rThR θ v * P.f0R v) (fun v => P.rThR θ v * P.f0R v) ω ≤
      p * ∫ ω in S, (Ce * P.mbar (θ - P.θ0) ω) ^ 2 := by
  rw [← integral_const_mul]
  have hint : IntegrableOn (fun ω => (p : ℝ) * (Ce * P.mbar (θ - P.θ0) ω) ^ 2) S :=
    ((continuous_const.mul ((continuous_const.mul (P.continuous_mbar _)).pow 2)).continuousOn.integrableOn_compact
      (Metric.isCompact_of_isClosed_isBounded (Pat.cell_closed h) (Pat.cell_bounded hh))).mono_set hS
  obtain ⟨B, hB⟩ := P.fThR_le hθ
  have hrs : ∀ ω, Summable fun k => P.rThR θ (Pat.als h ω k) * P.f0R (Pat.als h ω k) := fun ω => by
    have h1 := Pat.summable_als hh P.s_gt hB ω
    have h2 := Pat.summable_als hh P.s_gt P.f0R_le ω
    refine (h1.sub h2).congr fun k => ?_
    simp only [P.fThR_sub_f0R]
  refine integral_mono_of_nonneg (ae_restrict_of_forall_mem hSm fun ω hω => ?_) hint
    (ae_restrict_of_forall_mem hSm fun ω hω => ?_)
  · exact Pat.trace_G_sq_nonneg (Pat.G_posDef hD hh.ne' (Pat.summable_als hh P.s_gt P.f0R_le ω)
      fun _ => P.f0R_pos _)
  · refine Pat.trace_G_sq_le' hD hh.ne' (fun _ω => P.f0R_pos _ω) (Pat.summable_als hh P.s_gt P.f0R_le ω)
      (hrs ω) fun k => ?_
    rw [abs_mul, abs_of_pos (P.f0R_pos _)]
    refine mul_le_mul_of_nonneg_right ((hre _).trans (mul_le_mul_of_nonneg_left ?_ hCe)) (P.f0R_pos _).le
    simp only [mbar, Pi.sub_apply]
    refine Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have : wP (P.γ a) (WithLp.toLp 2 (Pat.als h ω k) : E) = wN (P.γ a) ‖(WithLp.toLp 2 (Pat.als h ω k) : E)‖ := by
      simp only [wP, wN, abs_norm]
    rw [this]
    exact wN_anti (P.γ_nonneg a) (norm_nonneg _) (Pat.norm_le_als (hS hω) k)



/-- **Envelope of `r_ϑ` on `U`** (structure fields only, no gradient bounds): `|r_ϑ| ≤ C_eΣ_a|ϑ_a−ϑ₀_a|w_{γ_a}`,
`C_e = e^{C_ℓqR_U}C_ℓ` (mean value theorem in `ϑ` and ass:B (B1), as in `rTh_bounds`). -/
lemma rTh_env : ∀ θ ∈ P.U, ∀ ω : E, |P.rTh θ ω| ≤
    Real.exp (P.Cℓ * (q * P.RU)) * P.Cℓ * ∑ a, |θ a - P.θ0 a| * wP (P.γ a) ω := by
  intro θ hθU ω
  set Kx : ℝ := P.Cℓ * (q * P.RU)
  set δ : Fin q → ℝ := θ - P.θ0
  have hθe : P.θ0 + δ = θ := by simp [δ]
  have hδ : ∀ a, |δ a| ≤ P.RU := fun a => (norm_le_pi_norm δ a).trans (P.U_bd θ hθU)
  have hw : ∀ a (ω : E), wN (P.γ a) ‖ω‖ = wP (P.γ a) ω := fun a ω => by simp only [wP, wN, abs_norm]
  have hw1 : ∀ a (ω : E), wP (P.γ a) ω ≤ 1 := fun a ω =>
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg ω]) (by linarith [P.γ_nonneg a])
  have hx : |P.ℓ θ P.η0 ω - P.ℓ P.θ0 P.η0 ω| ≤ P.Cℓ * ∑ a, |θ a - P.θ0 a| * wP (P.γ a) ω := by
    have := P.ell_loc_sub_le (δ := δ) (by rw [hθe]; exact hθU) ω
    rw [hθe] at this
    simpa only [δ, Pi.sub_apply, hw] using this
  have hxK : |P.ℓ θ P.η0 ω - P.ℓ P.θ0 P.η0 ω| ≤ Kx := by
    refine hx.trans (mul_le_mul_of_nonneg_left ?_ P.Cℓ_nonneg)
    calc ∑ a, |θ a - P.θ0 a| * wP (P.γ a) ω ≤ ∑ _a : Fin q, P.RU := Finset.sum_le_sum fun a _ => by
          have := hδ a; have := hw1 a ω; have := wP_nonneg (P.γ a) ω
          simp only [δ, Pi.sub_apply] at *
          nlinarith [abs_nonneg (θ a - P.θ0 a)]
      _ = q * P.RU := by simp
  have hr : P.rTh θ ω = Real.exp (P.ℓ θ P.η0 ω - P.ℓ P.θ0 P.η0 ω) - 1 := by simp only [rTh, Real.exp_sub]
  rw [hr]
  refine (abs_exp_sub_one_le' _).trans ?_
  calc Real.exp |P.ℓ θ P.η0 ω - P.ℓ P.θ0 P.η0 ω| * |P.ℓ θ P.η0 ω - P.ℓ P.θ0 P.η0 ω|
      ≤ Real.exp Kx * (P.Cℓ * ∑ a, |θ a - P.θ0 a| * wP (P.γ a) ω) :=
        mul_le_mul (Real.exp_le_exp.2 hxK) hx (abs_nonneg _) (Real.exp_pos _).le
    _ = _ := by ring


/-- **Uniform oscillation of the score-type symbol `r_ϑf₀` relative to `m̄_{ϑ−ϑ₀}f₀`** (the hypothesis `hslow` of
`trace_blockX_main_dom` for `g = r_ϑf₀`, `φ = m̄_{ϑ−ϑ₀}f₀`, with `ρ` uniform in `ϑ ∈ Θ`): from `rTh_osc_unif`,
`rTh_env` and the slow variation of `f₀` (hypothesis `hslow` of `taperCols_info_ge_cells_env_Y`, derived from (B2) at
`ϑ₀`). -/
theorem rTh_f0_osc_unif {Θ : Set (Fin q → ℝ)} (hΘU : Θ ⊆ P.U) (hθ0 : P.θ0 ∈ Θ)
    (Lω : (Fin q → ℝ) → E → (E →L[ℝ] ℝ)) {A : ℝ}
    (hLd : ∀ θ ∈ Θ, ∀ ω : E, ω ≠ 0 → HasFDerivAt (P.ℓ θ P.η0) (Lω θ ω) ω)
    (hLdiff : ∀ θ ∈ Θ, ∀ ω : E, ω ≠ 0 →
      ‖Lω θ ω - Lω P.θ0 ω‖ ≤ A * ∑ a, |θ a - P.θ0 a| * (wP (P.γ a) ω * wP 1 ω))
    (hslow : ∀ R η : ℝ, 0 < η → ∃ ρ : ℝ, ∀ ξ : E, ρ ≤ ‖ξ‖ → ∀ ζ, ‖ζ‖ ≤ R →
      P.f0R (WithLp.ofLp ξ) ≤ (1 + η) * P.f0R (WithLp.ofLp (ξ - ζ))) :
    ∀ R ε : ℝ, 0 < ε → ∃ ρ : ℝ, ∀ θ ∈ Θ, ∀ ξ : E, ρ ≤ ‖ξ‖ → ∀ ζ : E, ‖ζ‖ ≤ R →
      |P.rTh θ (ξ + ζ) * P.f0R (WithLp.ofLp (ξ + ζ)) - P.rTh θ ξ * P.f0R (WithLp.ofLp ξ)| ≤
        ε * ((∑ a, |θ a - P.θ0 a| * wP (P.γ a) ξ) * P.f0R (WithLp.ofLp ξ)) := by
  intro R ε hε
  set Ce : ℝ := Real.exp (P.Cℓ * (q * P.RU)) * P.Cℓ
  have hCe : 0 ≤ Ce := mul_nonneg (Real.exp_pos _).le P.Cℓ_nonneg
  set η : ℝ := min 1 (ε / (4 * (Ce + 1)))
  have hη : 0 < η := lt_min one_pos (by positivity)
  have hη1 : η ≤ 1 := min_le_left _ _
  have hηe : η * (Ce + 1) ≤ ε / 4 := by
    have := min_le_right 1 (ε / (4 * (Ce + 1)))
    calc η * (Ce + 1) ≤ ε / (4 * (Ce + 1)) * (Ce + 1) := mul_le_mul_of_nonneg_right this (by positivity)
      _ = ε / 4 := by field_simp
  obtain ⟨ρ1, hρ1⟩ := P.rTh_osc_unif hΘU hθ0 Lω hLd hLdiff R (ε / 4) (by positivity)
  obtain ⟨ρ2, hρ2⟩ := hslow (|R|) η hη
  refine ⟨max ρ1 (ρ2 + |R|), fun θ hθ ξ hξ ζ hζ => ?_⟩
  have hR : ‖ζ‖ ≤ |R| := hζ.trans (le_abs_self R)
  have hξ1 : ρ1 ≤ ‖ξ‖ := (le_max_left _ _).trans hξ
  have hξ2 : ρ2 + |R| ≤ ‖ξ‖ := (le_max_right _ _).trans hξ
  set S : ℝ := ∑ a, |θ a - P.θ0 a| * wP (P.γ a) ξ
  have hS : 0 ≤ S := Finset.sum_nonneg fun a _ => mul_nonneg (abs_nonneg _) (wP_nonneg _ _)
  set f1 := P.f0R (WithLp.ofLp (ξ + ζ))
  set f0 := P.f0R (WithLp.ofLp ξ)
  have hf1 : 0 < f1 := P.f0R_pos _
  have hf0 : 0 < f0 := P.f0R_pos _
  -- `f₀(ξ+ζ) ≤ (1+η)f₀(ξ)` and `f₀(ξ) ≤ (1+η)f₀(ξ+ζ)`
  have hup : f1 ≤ (1 + η) * f0 := by
    have hn : ρ2 ≤ ‖ξ + ζ‖ := by
      have := norm_sub_norm_le ξ (-ζ); rw [sub_neg_eq_add, norm_neg] at this; linarith
    have := hρ2 (ξ + ζ) hn ζ hR
    simpa only [add_sub_cancel_right] using this
  have hdn : f0 ≤ (1 + η) * f1 := by
    have := hρ2 ξ (by linarith [abs_nonneg R]) (-ζ) (by rwa [norm_neg])
    simpa only [sub_neg_eq_add] using this
  have hdiff : |f1 - f0| ≤ 2 * η * f0 := by
    rw [abs_le]; constructor <;> nlinarith
  have hosc := hρ1 θ hθ ξ hξ1 ζ hζ
  have henv := P.rTh_env θ (hΘU hθ) ξ
  have e : P.rTh θ (ξ + ζ) * f1 - P.rTh θ ξ * f0 =
      (P.rTh θ (ξ + ζ) - P.rTh θ ξ) * f1 + P.rTh θ ξ * (f1 - f0) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos hf1]
  have h1 : |P.rTh θ (ξ + ζ) - P.rTh θ ξ| * f1 ≤ ε / 4 * S * ((1 + η) * f0) :=
    mul_le_mul hosc hup hf1.le (by positivity)
  have h2 : |P.rTh θ ξ| * |f1 - f0| ≤ Ce * S * (2 * η * f0) :=
    mul_le_mul henv hdiff (abs_nonneg _) (by positivity)
  have h3 : ε / 4 * S * ((1 + η) * f0) ≤ ε / 2 * (S * f0) := by
    have h12 : (1 + η) ≤ 2 := by linarith
    have hSf : 0 ≤ S * f0 := mul_nonneg hS hf0.le
    calc ε / 4 * S * ((1 + η) * f0) = (ε / 4 * (1 + η)) * (S * f0) := by ring
      _ ≤ (ε / 4 * 2) * (S * f0) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h12 (by positivity)) hSf
      _ = ε / 2 * (S * f0) := by ring
  have h4 : Ce * S * (2 * η * f0) ≤ ε / 2 * (S * f0) := by
    have hSf : 0 ≤ S * f0 := mul_nonneg hS hf0.le
    have hCη : Ce * η ≤ ε / 4 := by nlinarith
    calc Ce * S * (2 * η * f0) = (2 * (Ce * η)) * (S * f0) := by ring
      _ ≤ (2 * (ε / 4)) * (S * f0) := mul_le_mul_of_nonneg_right (by linarith) hSf
      _ = ε / 2 * (S * f0) := by ring
  linarith

/-! ### Reduction of `hLow` to the frequencies outside a fixed ball -/

lemma measurable_rThR_f0R (θ : Fin q → ℝ) : Measurable fun v => P.rThR θ v * P.f0R v := by
  have hm : Measurable fun v : Fin d → ℝ => (WithLp.toLp 2 v : E) := (PiLp.continuous_toLp 2 _).measurable
  have h1 : Measurable fun v : Fin d → ℝ => P.ℓ θ P.η0 (WithLp.toLp 2 v) := (P.meas θ P.η0).comp hm
  have h0 : Measurable fun v : Fin d → ℝ => P.ℓ P.θ0 P.η0 (WithLp.toLp 2 v) := (P.meas P.θ0 P.η0).comp hm
  simp only [rThR, rTh, f0R]
  exact ((h1.exp.div h0.exp).sub_const 1).mul h0.exp

/-- Pointwise: `0 ≤ tr{(G_{h,ϑ₀}⁻¹G_h[r_ϑf₀])²} ≤ p(C_eΣ_a|ϑ_a−ϑ₀_a|)²` for an envelope `|r_ϑ| ≤ C_eΣ_a|ϑ_a−ϑ₀_a|w_{γ_a}`. -/
lemma trI_rTh_bounds (Pat : PerPattern d p) (hD : Pat.Distinct) {h : ℝ} (hh : 0 < h) {θ : Fin q → ℝ}
    (hθ : θ ∈ P.U) {Ce : ℝ} (hCe : 0 ≤ Ce)
    (hre : ∀ ω : E, |P.rTh θ ω| ≤ Ce * ∑ a, |θ a - P.θ0 a| * wP (P.γ a) ω) (ω : Fin d → ℝ) :
    0 ≤ Pat.trI h P.f0R (fun v => P.rThR θ v * P.f0R v) (fun v => P.rThR θ v * P.f0R v) ω ∧
      Pat.trI h P.f0R (fun v => P.rThR θ v * P.f0R v) (fun v => P.rThR θ v * P.f0R v) ω ≤
        p * (Ce * ∑ a, |θ a - P.θ0 a|) ^ 2 := by
  obtain ⟨B, hB⟩ := P.fThR_le hθ
  have hs0 := Pat.summable_als hh P.s_gt P.f0R_le ω
  have hrs : Summable fun k => P.rThR θ (Pat.als h ω k) * P.f0R (Pat.als h ω k) := by
    refine ((Pat.summable_als hh P.s_gt hB ω).sub hs0).congr fun k => ?_
    simp only [P.fThR_sub_f0R]
  refine ⟨Pat.trace_G_sq_nonneg (Pat.G_posDef hD hh.ne' hs0 fun _ => P.f0R_pos _), ?_⟩
  refine Pat.trace_G_sq_le' hD hh.ne' (fun _ω => P.f0R_pos _ω) hs0 hrs fun k => ?_
  rw [abs_mul, abs_of_pos (P.f0R_pos _)]
  refine mul_le_mul_of_nonneg_right ((hre _).trans (mul_le_mul_of_nonneg_left ?_ hCe)) (P.f0R_pos _).le
  refine Finset.sum_le_sum fun a _ => ?_
  have h1 : wP (P.γ a) (WithLp.toLp 2 (Pat.als h ω k) : E) ≤ 1 := by
    unfold wP
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg (WithLp.toLp 2 (Pat.als h ω k) : E)])
      (by linarith [P.γ_nonneg a])
  have := abs_nonneg (θ a - P.θ0 a)
  nlinarith

/-- **`hLow` from the bound on the frequencies outside a fixed ball** (`supp/part1.tex` l.497: "the contribution of
`B(0,ρ)` is at most `C_ρ` since `r_ϑ` is bounded"): if, for every `η > 0`, the lower bound
`tr(ΠR_ϑΠR_ϑ) ≥ c'{½∫_{C_{h,Λ}∖B(0,ρ)} tr𝓑_ϑ² − η|Δ_h⁻¹(ϑ−ϑ₀)|² − C'}` holds eventually and uniformly on `Uθₙ` for
some `ρ`, then `hLow` (for the paper's `B_n`) holds. The envelope `|r_ϑ| ≤ C_eΣ_a|ϑ_a−ϑ₀_a|w_{γ_a}` on `Θ` is the
first conclusion of `rTh_bounds`. -/
theorem hLow_of_outer (Pat : PerPattern d p) (hD : Pat.Distinct) {Dd : Set E} (K : ℕ → ℕ)
    (x : ∀ n, Fin (K n) → E) (hx : ∀ n, Function.Injective (x n)) (h : ℕ → ℝ) (hh : ∀ n, 0 < h n)
    {Θ : Set (Fin q → ℝ)} (hΘU : Θ ⊆ P.U) (Dset : Set E) (O : Opq (fun n => EuclideanSpace ℝ (Fin (K n))) q N)
    {Ce : ℝ} (hCe : 0 ≤ Ce)
    (hre : ∀ θ ∈ Θ, ∀ ω : E, |P.rTh θ ω| ≤ Ce * ∑ a, |θ a - P.θ0 a| * wP (P.γ a) ω)
    (hOut : ∀ η : ℝ, 0 < η → ∃ c' C' ρ : ℝ, 0 < c' ∧ ∀ᶠ n in atTop,
      ∀ u ∈ (P.model K x hx Θ Dset O (P.trG K x hx) (P.klG K x hx) (P.klM' K x hx)).Uθ n,
        c' * ((∫ ω in Pat.cell (h n) \ Metric.ball (0 : Fin d → ℝ) ρ,
              Pat.trI (h n) P.f0R (fun v => P.rThR (p3Loc P.θ0 (P.Δn K x hx n) u) v * P.f0R v)
                (fun v => P.rThR (p3Loc P.θ0 (P.Δn K x hx n) u) v * P.f0R v) ω) / 2 -
            η * ‖fun a => P.Δn K x hx n a /
              Pat.Iper (volume (closure Dd)).toReal (h n) P.f0R P.g0R a a ^ (-(1 : ℝ) / 2) * u a‖ ^ 2 - C') ≤
          P.trG K x hx n u) :
    ∀ η : ℝ, 0 < η → ∃ c' C' : ℝ, 0 < c' ∧ ∀ᶠ n in atTop,
      ∀ u ∈ (P.model K x hx Θ Dset O (P.trG K x hx) (P.klG K x hx) (P.klM' K x hx)).Uθ n,
        c' * (P.BnPer Pat K x hx h n u / 2 - η * ‖fun a => P.Δn K x hx n a /
          Pat.Iper (volume (closure Dd)).toReal (h n) P.f0R P.g0R a a ^ (-(1 : ℝ) / 2) * u a‖ ^ 2 - C') ≤
          P.trG K x hx n u := by
  intro η hη
  obtain ⟨c', C', ρ, hc', hev⟩ := hOut η hη
  set Kb : ℝ := p * (Ce * (q * P.RU)) ^ 2 * (volume (Metric.ball (0 : Fin d → ℝ) ρ)).toReal
  refine ⟨c', C' + Kb / 2, hc', hev.mono fun n hn u hu => ?_⟩
  refine le_trans ?_ (hn u hu)
  refine mul_le_mul_of_nonneg_left ?_ hc'.le
  set θ := p3Loc P.θ0 (P.Δn K x hx n) u
  have hθΘ : θ ∈ Θ := hu
  have hθ : θ ∈ P.U := hΘU hθΘ
  set F := fun ω => Pat.trI (h n) P.f0R (fun v => P.rThR θ v * P.f0R v) (fun v => P.rThR θ v * P.f0R v) ω
  have hb := fun ω => P.trI_rTh_bounds Pat hD (hh n) hθ hCe (hre θ hθΘ) ω
  have hRU : 0 ≤ P.RU := by simpa using P.U_bd P.θ0 P.θ0_mem
  have hsum : Ce * ∑ a, |θ a - P.θ0 a| ≤ Ce * (q * P.RU) := by
    refine mul_le_mul_of_nonneg_left ?_ hCe
    calc ∑ a, |θ a - P.θ0 a| ≤ ∑ _a : Fin q, P.RU := Finset.sum_le_sum fun a _ =>
          (norm_le_pi_norm (θ - P.θ0) a).trans (P.U_bd θ hθ)
      _ = q * P.RU := by simp
  have hKθ : p * (Ce * ∑ a, |θ a - P.θ0 a|) ^ 2 ≤ p * (Ce * (q * P.RU)) ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg hCe (Finset.sum_nonneg fun a _ => abs_nonneg _))
      hsum 2) (Nat.cast_nonneg _)
  have hcellfin : volume (Pat.cell (h n)) ≠ ⊤ := (Pat.cell_bounded (hh n)).measure_lt_top.ne
  have hFm : Measurable F := Pat.measurable_trI (h n) P.measurable_f0R (P.measurable_rThR_f0R θ)
    (P.measurable_rThR_f0R θ)
  have hint : IntegrableOn F (Pat.cell (h n)) :=
    Measure.integrableOn_of_bounded hcellfin hFm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hb ω).1]; exact (hb ω).2)
  have hbm : MeasurableSet (Metric.ball (0 : Fin d → ℝ) ρ) := Metric.isOpen_ball.measurableSet
  have hsplit := integral_inter_add_sdiff (μ := volume) (s := Pat.cell (h n)) (f := F) hbm hint
  have hBn : P.BnPer Pat K x hx h n u = ∫ ω in Pat.cell (h n), F ω := P.BnPerθ_eq_trI_U Pat hD (hh n) hθ
  have hball : ∫ ω in Pat.cell (h n) ∩ Metric.ball (0 : Fin d → ℝ) ρ, F ω ≤ Kb := by
    have hvol : volume (Pat.cell (h n) ∩ Metric.ball (0 : Fin d → ℝ) ρ) ≠ ⊤ :=
      ne_top_of_le_ne_top hcellfin (measure_mono Set.inter_subset_left)
    calc ∫ ω in Pat.cell (h n) ∩ Metric.ball (0 : Fin d → ℝ) ρ, F ω
        ≤ ∫ ω in Pat.cell (h n) ∩ Metric.ball (0 : Fin d → ℝ) ρ, p * (Ce * (q * P.RU)) ^ 2 :=
          setIntegral_mono_on (hint.mono_set Set.inter_subset_left)
            (integrableOn_const hvol) ((Pat.cell_measurable _).inter Metric.isOpen_ball.measurableSet)
            fun ω _ => (hb ω).2.trans hKθ
      _ = (volume (Pat.cell (h n) ∩ Metric.ball (0 : Fin d → ℝ) ρ)).toReal * (p * (Ce * (q * P.RU)) ^ 2) := by
          rw [setIntegral_const, smul_eq_mul]; rfl
      _ ≤ (volume (Metric.ball (0 : Fin d → ℝ) ρ)).toReal * (p * (Ce * (q * P.RU)) ^ 2) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact ENNReal.toReal_mono measure_ball_lt_top.ne (measure_mono Set.inter_subset_right)
      _ = Kb := by simp only [Kb]; ring
  have : P.BnPer Pat K x hx h n u ≤
      (∫ ω in Pat.cell (h n) \ Metric.ball (0 : Fin d → ℝ) ρ, F ω) + Kb := by
    rw [hBn, ← hsplit]; linarith
  linarith

/-- **The paper's identifiability hypothesis gives `hID` for `B_n`**: if
`B_n(ϑ) ≥ c|Δ_h⁻¹(ϑ−ϑ₀)|² − C` on `Θ` for small `h` (`Δ_h = diag(Ĩ^per_h)^{-1/2}`), then the same holds on the local
set `Uθₙ = Δₙ⁻¹(Θ − ϑ₀)` in the local coordinates `u` (`ϑ − ϑ₀ = Δₙu`). -/
lemma hID_of_paper (Pat : PerPattern d p) {Dd : Set E} (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → E)
    (hx : ∀ n, Function.Injective (x n)) (h : ℕ → ℝ) {Θ : Set (Fin q → ℝ)} (Dset : Set E)
    (O : Opq (fun n => EuclideanSpace ℝ (Fin (K n))) q N)
    (hIDp : ∃ c C : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ θ ∈ Θ,
      c * ‖fun a => (θ a - P.θ0 a) /
          Pat.Iper (volume (closure Dd)).toReal (h n) P.f0R P.g0R a a ^ (-(1 : ℝ) / 2)‖ ^ 2 - C ≤
        P.BnPerθ Pat (h n) θ) :
    ∃ c C : ℝ, 0 < c ∧ ∀ᶠ n in atTop,
      ∀ u ∈ (P.model K x hx Θ Dset O (P.trG K x hx) (P.klG K x hx) (P.klM' K x hx)).Uθ n,
        c * ‖fun a => P.Δn K x hx n a /
          Pat.Iper (volume (closure Dd)).toReal (h n) P.f0R P.g0R a a ^ (-(1 : ℝ) / 2) * u a‖ ^ 2 - C ≤
          P.BnPer Pat K x hx h n u := by
  obtain ⟨c, C, hc, hev⟩ := hIDp
  refine ⟨c, C, hc, hev.mono fun n hn u hu => ?_⟩
  have hu' : p3Loc P.θ0 (P.Δn K x hx n) u ∈ Θ := hu
  have h1 := hn _ hu'
  have heq : (fun a => (p3Loc P.θ0 (P.Δn K x hx n) u a - P.θ0 a) /
      Pat.Iper (volume (closure Dd)).toReal (h n) P.f0R P.g0R a a ^ (-(1 : ℝ) / 2)) =
      fun a => P.Δn K x hx n a /
        Pat.Iper (volume (closure Dd)).toReal (h n) P.f0R P.g0R a a ^ (-(1 : ℝ) / 2) * u a := by
    funext a
    simp only [p3Loc, Pi.add_apply]
    ring
  rw [heq] at h1
  exact h1

/-- **`cor:verify`(b), information and identifiability, with the paper's `B_n` and the paper's identifiability
hypothesis**: all assumptions as in `cor_verify_b_periodic_full_paper_ev` ((B2) literal, `D` bounded with nonempty
interior and `|∂D| = 0`, Assumption C for small `h`, `2γ_a ≤ d`, full periodic design, `Γ^per ≻ 0`), the
identifiability hypothesis exactly as in `thm:gdperiodic` (`supp/part1.tex` l.445-446: on `Θ`, for small `h`,
`∫_{C_{h,Λ}}tr{(G_{h,ϑ₀}⁻¹G_{h,ϑ}−I)²} ≥ c|Δ_h⁻¹(ϑ−ϑ₀)|² − C`, `Δ_h = diag(Ĩ^per_h)^{-1/2}`), and `hLow` (l.494-498,
a proof step of the paper, NOT a paper assumption) stated for the concrete `B_n = BnPer`. -/
theorem cor_verify_b_periodic_full_paper_Bn [Nontrivial E] (hd : 0 < d) (Pat : PerPattern d p)
    (hD : Pat.Distinct) {Dd : Set E} (hDb : Bornology.IsBounded Dd) (hfr : volume (frontier Dd) = 0)
    (hDi : (interior Dd).Nonempty) {CB : ℝ} (hCB : 0 ≤ CB)
    (hdf : ∀ x : E, DifferentiableAt ℝ (fun y => Real.exp (P.ℓ P.θ0 P.η0 y)) x)
    (hbf : ∀ x : E, ‖fderiv ℝ (fun y => Real.exp (P.ℓ P.θ0 P.η0 y)) x‖ ≤
      CB * (1 + ‖x‖)⁻¹ * Real.exp (P.ℓ P.θ0 P.η0 x))
    (hdg : ∀ a, ∀ x : E, DifferentiableAt ℝ (fun y => P.sc a y * Real.exp (P.ℓ P.θ0 P.η0 y)) x)
    (hbg : ∀ a, ∀ x : E, ‖fderiv ℝ (fun y => P.sc a y * Real.exp (P.ℓ P.θ0 P.η0 y)) x‖ ≤
      CB * wN (P.γ a) ‖x‖ * (1 + ‖x‖)⁻¹ * Real.exp (P.ℓ P.θ0 P.η0 x))
    (hγd : ∀ a, 2 * P.γ a ≤ d)
    (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → E) (hx : ∀ n, Function.Injective (x n)) (h : ℕ → ℝ)
    (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1) (hh0 : Tendsto h atTop (𝓝 0)) (r : ∀ n, Fin (K n) → Fin p)
    (lam : ∀ n, Fin (K n) → Fin d → ℤ) (hxe : ∀ n j, x n j = WithLp.toLp 2 (Pat.tpt (h n) (r n j) (lam n j)))
    (hxD : ∀ n j, x n j ∈ Dd)
    (hfull : ∀ n r₀ l, (WithLp.toLp 2 (Pat.tpt (h n) r₀ l) : E) ∈ interior Dd → ∃ j, r n j = r₀ ∧ lam n j = l)
    (hC : ∃ cA, 0 < cA ∧ ∀ᶠ n in atTop, ∀ a, cA * ∫ ω in Pat.cell (h n), wN (P.γ a) ‖(WithLp.toLp 2 ω : E)‖ ^ 2 ≤
      Pat.Iper (volume (closure Dd)).toReal (h n) P.f0R P.g0R a a)
    {Γ : Matrix (Fin q) (Fin q) ℝ} (hΓ : Γ.PosDef)
    (hW : ∀ a b, Tendsto (fun n => Pat.Iper (volume (closure Dd)).toReal (h n) P.f0R P.g0R a a ^ (-(1 : ℝ) / 2) *
      Pat.Iper (volume (closure Dd)).toReal (h n) P.f0R P.g0R a b *
      Pat.Iper (volume (closure Dd)).toReal (h n) P.f0R P.g0R b b ^ (-(1 : ℝ) / 2)) atTop (𝓝 (Γ a b)))
    {Θ : Set (Fin q → ℝ)} (hΘU : Θ ⊆ P.U) (Dset : Set E) (O : Opq (fun n => EuclideanSpace ℝ (Fin (K n))) q N)
    (hIDp : ∃ c C : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ θ ∈ Θ,
      c * ‖fun a => (θ a - P.θ0 a) /
          Pat.Iper (volume (closure Dd)).toReal (h n) P.f0R P.g0R a a ^ (-(1 : ℝ) / 2)‖ ^ 2 - C ≤
        P.BnPerθ Pat (h n) θ)
    (hLow : ∀ η : ℝ, 0 < η → ∃ c' C' : ℝ, 0 < c' ∧ ∀ᶠ n in atTop,
      ∀ u ∈ (P.model K x hx Θ Dset O (P.trG K x hx) (P.klG K x hx) (P.klM' K x hx)).Uθ n,
        c' * (P.BnPer Pat K x hx h n u / 2 - η * ‖fun a => P.Δn K x hx n a /
          Pat.Iper (volume (closure Dd)).toReal (h n) P.f0R P.g0R a a ^ (-(1 : ℝ) / 2) * u a‖ ^ 2 - C') ≤
          P.trG K x hx n u) :
    (∀ a b, Tendsto (fun n => Pat.Iper (volume (closure Dd)).toReal (h n) P.f0R P.g0R a a ^ (-(1 : ℝ) / 2) *
      P.Iθ K x hx n a b * Pat.Iper (volume (closure Dd)).toReal (h n) P.f0R P.g0R b b ^ (-(1 : ℝ) / 2))
      atTop (𝓝 (Γ a b))) ∧
    InfoAss (P.model K x hx Θ Dset O (P.trG K x hx) (P.klG K x hx) (P.klM' K x hx)) ∧
    HK (P.model K x hx Θ Dset O (P.trG K x hx) (P.klG K x hx) (P.klM' K x hx)).R
      (P.model K x hx Θ Dset O (P.trG K x hx) (P.klG K x hx) (P.klM' K x hx)).Uθ :=
  P.cor_verify_b_periodic_full_paper_ev hd Pat hD hDb hfr hDi hCB hdf hbf hdg hbg hγd K x hx h hh hh1 hh0 r lam
    hxe hxD hfull hC hΓ hW hΘU Dset O (P.BnPer Pat K x hx h)
    (P.hID_of_paper Pat (Dd := Dd) K x hx h Dset O hIDp) hLow

/-- **`cor:verify`(b) with `hLow` reduced to the frequencies outside a fixed ball**: as
`cor_verify_b_periodic_full_paper_Bn`, with `hLow` replaced by `hOut` (the lower bound of the information argument
applied to `r_ϑ`, restricted to `C_{h,Λ}∖B(0,ρ)`; the ball part is bounded by `hLow_of_outer`, `rTh_env`). `hOut` is
the remaining proof step of the paper (l.494-497: the taper chain for `r_ϑ`, uniformly in `ϑ`), NOT a paper
assumption. -/
theorem cor_verify_b_periodic_full_paper_out [Nontrivial E] (hd : 0 < d) (Pat : PerPattern d p)
    (hD : Pat.Distinct) {Dd : Set E} (hDb : Bornology.IsBounded Dd) (hfr : volume (frontier Dd) = 0)
    (hDi : (interior Dd).Nonempty) {CB : ℝ} (hCB : 0 ≤ CB)
    (hdf : ∀ x : E, DifferentiableAt ℝ (fun y => Real.exp (P.ℓ P.θ0 P.η0 y)) x)
    (hbf : ∀ x : E, ‖fderiv ℝ (fun y => Real.exp (P.ℓ P.θ0 P.η0 y)) x‖ ≤
      CB * (1 + ‖x‖)⁻¹ * Real.exp (P.ℓ P.θ0 P.η0 x))
    (hdg : ∀ a, ∀ x : E, DifferentiableAt ℝ (fun y => P.sc a y * Real.exp (P.ℓ P.θ0 P.η0 y)) x)
    (hbg : ∀ a, ∀ x : E, ‖fderiv ℝ (fun y => P.sc a y * Real.exp (P.ℓ P.θ0 P.η0 y)) x‖ ≤
      CB * wN (P.γ a) ‖x‖ * (1 + ‖x‖)⁻¹ * Real.exp (P.ℓ P.θ0 P.η0 x))
    (hγd : ∀ a, 2 * P.γ a ≤ d)
    (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → E) (hx : ∀ n, Function.Injective (x n)) (h : ℕ → ℝ)
    (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1) (hh0 : Tendsto h atTop (𝓝 0)) (r : ∀ n, Fin (K n) → Fin p)
    (lam : ∀ n, Fin (K n) → Fin d → ℤ) (hxe : ∀ n j, x n j = WithLp.toLp 2 (Pat.tpt (h n) (r n j) (lam n j)))
    (hxD : ∀ n j, x n j ∈ Dd)
    (hfull : ∀ n r₀ l, (WithLp.toLp 2 (Pat.tpt (h n) r₀ l) : E) ∈ interior Dd → ∃ j, r n j = r₀ ∧ lam n j = l)
    (hC : ∃ cA, 0 < cA ∧ ∀ᶠ n in atTop, ∀ a, cA * ∫ ω in Pat.cell (h n), wN (P.γ a) ‖(WithLp.toLp 2 ω : E)‖ ^ 2 ≤
      Pat.Iper (volume (closure Dd)).toReal (h n) P.f0R P.g0R a a)
    {Γ : Matrix (Fin q) (Fin q) ℝ} (hΓ : Γ.PosDef)
    (hW : ∀ a b, Tendsto (fun n => Pat.Iper (volume (closure Dd)).toReal (h n) P.f0R P.g0R a a ^ (-(1 : ℝ) / 2) *
      Pat.Iper (volume (closure Dd)).toReal (h n) P.f0R P.g0R a b *
      Pat.Iper (volume (closure Dd)).toReal (h n) P.f0R P.g0R b b ^ (-(1 : ℝ) / 2)) atTop (𝓝 (Γ a b)))
    {Θ : Set (Fin q → ℝ)} (hΘU : Θ ⊆ P.U) (Dset : Set E) (O : Opq (fun n => EuclideanSpace ℝ (Fin (K n))) q N)
    (hIDp : ∃ c C : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ θ ∈ Θ,
      c * ‖fun a => (θ a - P.θ0 a) /
          Pat.Iper (volume (closure Dd)).toReal (h n) P.f0R P.g0R a a ^ (-(1 : ℝ) / 2)‖ ^ 2 - C ≤
        P.BnPerθ Pat (h n) θ)
    (hOut : ∀ η : ℝ, 0 < η → ∃ c' C' ρ : ℝ, 0 < c' ∧ ∀ᶠ n in atTop,
      ∀ u ∈ (P.model K x hx Θ Dset O (P.trG K x hx) (P.klG K x hx) (P.klM' K x hx)).Uθ n,
        c' * ((∫ ω in Pat.cell (h n) \ Metric.ball (0 : Fin d → ℝ) ρ,
              Pat.trI (h n) P.f0R (fun v => P.rThR (p3Loc P.θ0 (P.Δn K x hx n) u) v * P.f0R v)
                (fun v => P.rThR (p3Loc P.θ0 (P.Δn K x hx n) u) v * P.f0R v) ω) / 2 -
            η * ‖fun a => P.Δn K x hx n a /
              Pat.Iper (volume (closure Dd)).toReal (h n) P.f0R P.g0R a a ^ (-(1 : ℝ) / 2) * u a‖ ^ 2 - C') ≤
          P.trG K x hx n u) :
    (∀ a b, Tendsto (fun n => Pat.Iper (volume (closure Dd)).toReal (h n) P.f0R P.g0R a a ^ (-(1 : ℝ) / 2) *
      P.Iθ K x hx n a b * Pat.Iper (volume (closure Dd)).toReal (h n) P.f0R P.g0R b b ^ (-(1 : ℝ) / 2))
      atTop (𝓝 (Γ a b))) ∧
    InfoAss (P.model K x hx Θ Dset O (P.trG K x hx) (P.klG K x hx) (P.klM' K x hx)) ∧
    HK (P.model K x hx Θ Dset O (P.trG K x hx) (P.klG K x hx) (P.klM' K x hx)).R
      (P.model K x hx Θ Dset O (P.trG K x hx) (P.klG K x hx) (P.klM' K x hx)).Uθ :=
  P.cor_verify_b_periodic_full_paper_Bn hd Pat hD hDb hfr hDi hCB hdf hbf hdg hbg hγd K x hx h hh hh1 hh0 r lam
    hxe hxD hfull hC hΓ hW hΘU Dset O hIDp
    (P.hLow_of_outer Pat hD (Dd := Dd) K x hx h hh hΘU Dset O
      (mul_nonneg (Real.exp_pos _).le P.Cℓ_nonneg) (fun θ hθ => P.rTh_env θ (hΘU hθ)) hOut)

end MLEJets.Bridge.P1ScoreFamily
