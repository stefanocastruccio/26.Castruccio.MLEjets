import MLEJets.Bridge.P1CorVerifyPeriodicRatesVar

/-!
# `cor:verify`(b), periodic designs, part 60: the eigenvalue floor of `G'_h[f₀]` on the Voronoi cell

Paper: `supp/part1.tex`, proof of `thm:gdperiodic`, *lower bound* (l.470-472, "orthonormalising `{u_{k,r}}_r` with
`G'_h(k)^{-1/2}`"): the taper bound needs a lower bound `c` on the eigenvalues of the blocks `G'_h[f₀](k_m)`. Since
`y^*G'_h[f](ω)y = Σ_qf(ω_q)|u_q(y)|²` with `u_q(y) = Σ_sy_se^{-2πiq·x_s}` independent of `h` and `ω`, and the `u_q`
separate points (`Distinct`), finitely many aliases already give a floor (compactness of the sphere); with
`f₀ ≥ c₀(1+|ω|)^{-s}` and `C_{h,Λ} ⊆ B(0,R/h)`, `G'_h[f₀](ω) ≥ κh^s` on the cell. This feeds `c_n = κh_n^s` into
`tendsto_const_integral_diag_var` (which then needs `N − r > d + s`).

Reused: the finite frame `exists_uq_frame` and `quad_Gp_ge` (part 33).

Paper-specific (`P1ScoreFamily`):
* **`Gp_floor_fam`**: `∃ κ > 0`, `κh^s|y|² ≤ Re y^*G'_h[f₀](ω)y` for `0 < h ≤ 1`, `ω ∈ C_{h,Λ}`;
* **`tendsto_floor_ratio`**: `h_n^{N−r}|K_n|If/(κh_n^s) → 0` when `|K_n|h_n^d ≤ C_K` and `N − r > d + s`
  (the hypothesis of `tendsto_ratio_sharpGS_var`; with `|K_n| = 1` that of `tendsto_ratio_sharpG1_var`).

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.Bridge.P1ScoreFamily

open Real MeasureTheory Matrix Filter Topology GaussianLean MLEJets.Periodic

variable {d : ℕ} {q p : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] (P : P1ScoreFamily q N d)

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **`G'_h[f₀] ≥ κh^s` on the Voronoi cell** (`0 < h ≤ 1`). -/
theorem Gp_floor_fam (Pat : PerPattern d p) (hD : Pat.Distinct) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ h, 0 < h → h ≤ 1 → ∀ ω ∈ Pat.cell h, ∀ y : Fin p → ℂ,
      κ * h ^ P.s * (star y ⬝ᵥ y).re ≤ (star y ⬝ᵥ (Pat.Gp h P.f0R ω *ᵥ y)).re := by
  obtain ⟨F, m, hm, hF⟩ := Pat.exists_uq_frame hD
  obtain ⟨R, hR, hcell⟩ := Pat.exists_cell_radius
  set D := ∑ k ∈ F, ‖(WithLp.toLp 2 (Pat.dual k) : E)‖
  have hD0 : 0 ≤ D := Finset.sum_nonneg fun k _ => norm_nonneg _
  set a := 1 + R + 2 * π * D
  have ha : 0 < a := by positivity
  refine ⟨P.c0 * a ^ (-P.s) * m, by have := P.c0_pos; positivity, fun h hh hh1 ω hω y => ?_⟩
  have hs0 : 0 ≤ P.s := le_trans (Nat.cast_nonneg d) P.s_gt.le
  set μ := P.c0 * (h ^ P.s * a ^ (-P.s))
  have hμ0 : 0 ≤ μ := by have := P.c0_pos; positivity
  have hμ : ∀ k ∈ F, μ ≤ P.f0R (Pat.als h ω k) := by
    intro k hk
    have hlo := P.lo (WithLp.toLp 2 (Pat.als h ω k))
    have e0 : P.f0R (Pat.als h ω k) = Real.exp (P.ℓ P.θ0 P.η0 (WithLp.toLp 2 (Pat.als h ω k))) := rfl
    rw [e0]
    refine le_trans ?_ hlo
    refine mul_le_mul_of_nonneg_left ?_ P.c0_pos.le
    -- `1 + |ω_q| ≤ a/h`
    have hn : ‖(WithLp.toLp 2 (Pat.als h ω k) : E)‖ ≤ R / h + 2 * π / h * D := by
      rw [Pat.toLp_als]
      refine (norm_add_le _ _).trans (add_le_add (hcell h hh ω hω) ?_)
      have e : Pat.dualE h k = (2 * π / h) • (WithLp.toLp 2 (Pat.dual k) : E) := by
        simp only [PerPattern.dualE, WithLp.toLp_smul]
      rw [e, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
      exact mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (f := fun k => ‖(WithLp.toLp 2 (Pat.dual k) : E)‖) (fun _ _ => norm_nonneg _) hk)
        (by positivity)
    have h1h : 1 ≤ 1 / h := by rw [le_div_iff₀ hh]; linarith
    have hle : 1 + ‖(WithLp.toLp 2 (Pat.als h ω k) : E)‖ ≤ a / h := by
      have : a / h = 1 / h + R / h + 2 * π / h * D := by simp only [a]; ring
      rw [this]; linarith
    have hpos : 0 < 1 + ‖(WithLp.toLp 2 (Pat.als h ω k) : E)‖ := by positivity
    have h2 := Real.rpow_le_rpow_of_nonpos hpos hle (neg_nonpos.2 hs0)
    have e2 : (a / h) ^ (-P.s) = h ^ P.s * a ^ (-P.s) := by
      rw [Real.div_rpow ha.le hh.le, Real.rpow_neg hh.le, div_inv_eq_mul, mul_comm]
    rw [e2] at h2
    exact h2
  have H := Pat.quad_Gp_ge hh.ne' (Pat.summable_als hh P.s_gt P.f0R_le ω)
    (fun k => (P.f0R_pos _).le) F hμ0 hμ hF y
  calc P.c0 * a ^ (-P.s) * m * h ^ P.s * (star y ⬝ᵥ y).re = μ * m * (star y ⬝ᵥ y).re := by
        simp only [μ]; ring
    _ ≤ _ := H

/-- **The floor beats the alias tail**: `|K_n|h_n^d ≤ C_K`, `N − r > d + s`, `h_n → 0` ⇒
`h_n^{N−r}(|K_n|·If/(κh_n^s)) → 0` (the hypothesis of `tendsto_ratio_sharpGS_var` with `c_n = κh_n^s`). -/
theorem tendsto_floor_ratio {h : ℕ → ℝ} (hh : ∀ n, 0 < h n) (hh0 : Tendsto h atTop (𝓝 0)) {r Nd : ℝ}
    (hNr : (d : ℝ) + P.s < Nd - r) {Kc : ℕ → ℕ} {CK : ℝ} (hK : ∀ n, (Kc n : ℝ) * h n ^ d ≤ CK)
    {κ : ℝ} (hκ : 0 < κ) (If : ℝ) :
    Tendsto (fun n => h n ^ (Nd - r) * (Kc n * (If / (κ * h n ^ P.s)))) atTop (𝓝 0) := by
  have hlim : Tendsto (fun n => |If| / κ * CK * h n ^ (Nd - r - d - P.s)) atTop (𝓝 0) := by
    have := (PerPattern.tendsto_rpow_of_tendsto_zero hh0 (by linarith : 0 < Nd - r - d - P.s)).const_mul (|If| / κ * CK)
    simpa using this
  refine squeeze_zero_norm (fun n => ?_) hlim
  have hn := hh n
  have e : h n ^ (Nd - r) = h n ^ (Nd - r - d - P.s) * h n ^ d * h n ^ P.s := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hn, ← Real.rpow_add hn]; ring_nf
  have hs : 0 < h n ^ P.s := by positivity
  rw [Real.norm_eq_abs, e]
  have hK0 : 0 ≤ (Kc n : ℝ) := Nat.cast_nonneg _
  have eq : h n ^ (Nd - r - d - P.s) * h n ^ d * h n ^ P.s * (Kc n * (If / (κ * h n ^ P.s))) =
      If / κ * (Kc n * h n ^ d) * h n ^ (Nd - r - d - P.s) := by field_simp
  rw [eq, abs_mul, abs_mul, abs_div, abs_of_pos hκ, abs_of_nonneg (by positivity : (0 : ℝ) ≤ Kc n * h n ^ d),
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ h n ^ (Nd - r - d - P.s))]
  have : |If| / κ * (Kc n * h n ^ d) ≤ |If| / κ * CK := mul_le_mul_of_nonneg_left (hK n) (by positivity)
  exact mul_le_mul_of_nonneg_right this (by positivity)

end MLEJets.Bridge.P1ScoreFamily
