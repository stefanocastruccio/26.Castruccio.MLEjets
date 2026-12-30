import MLEJets.Bridge.P1CorVerifyPeriodicTaperMain

/-!
# `cor:verify`(b), periodic designs, part 22: the diagonal Gram blocks of the tapered vectors for the family

Paper: `supp/part1.tex`, proof of `thm:gdperiodic`, *lower bound* (l.466-472), for `f = f₀` of `P1ScoreFamily`
under the slow variation `ass:f`(ii) (the same `hslow` as `upper_half`): for `k` in the cell with
`ρ + R ≤ |k| ≤ c₀/h`, `R ≤ c₀/h` (`c₀ = π/(2‖Bᵀ‖_F^{1/2})`), and every `y ∈ ℂ^p`,
`Re(v_y^*Σ[f₀]v_y) ≤ A^{-2}Q(k)((1+η)∫|𝓕χ|² + (C₀/c₀)∫_{|ξ|>R}|𝓕χ|²(1+|ξ|)^s) + err` and
`A^{-2}Q(k)∫_{|ξ|≤R}|𝓕χ|² - (1+η)err ≤ (1+η)Re(v_y^*Σ[f₀]v_y)`, with `Q(k) = y'^*G'_h(k)y'`, `y' = D(k)^*y`,
`A = h^d|det B|`, `err = O(h^{N-r})` (`taperQuad_approx`). This is "the Gram matrix of `{u_{k,r}}_r` is asymptotically
proportional to `G'_h(k)`", with constant `A^{-2}∫|𝓕χ|²`.

Pattern-level: `ball_subset_cell'` (`B(k,R) ⊆ C_{h,Λ}` for `|k|, R ≤ c₀/h`).

Paper-specific (`P1ScoreFamily`):
* `quad_Gp_nonneg`: `Re(y^*G'_h[f₀]y) ≥ 0`;
* **`quad_Gp_slow_fam`**: from `ass:f`(ii), for `k` in the cell with `|k| ≥ ρ + R`, `|ω-k| ≤ R`,
  `G'_h(ω) ≤ (1+η)G'_h(k)` and `G'_h(k) ≤ (1+η)G'_h(ω)` as Hermitian forms;
* **`taperQuad_fam`**: the two-sided bound above.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.Periodic.PerPattern

open MeasureTheory Set Matrix
open scoped Real

variable {d p : ℕ} (P : PerPattern d p)

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- `B(k,R) ⊆ C_{h,Λ}` for `|k| ≤ c₀/h`, `R ≤ c₀/h`, `c₀ = π/(2‖Bᵀ‖_F^{1/2})`. -/
lemma ball_subset_cell' {h R : ℝ} (hh : 0 < h) {k : Fin d → ℝ}
    (hk : ‖(WithLp.toLp 2 k : E)‖ ≤ π / (2 * √(frob P.Bᵀ)) / h) (hR : R ≤ π / (2 * √(frob P.Bᵀ)) / h)
    (ω : Fin d → ℝ) (hω : ‖(WithLp.toLp 2 (ω - k) : E)‖ ≤ R) : ω ∈ P.cell h := by
  refine P.ball_subset_cell hh ?_
  have hF := frob_pos P.Bᵀ
  have hsF := Real.sqrt_pos.2 hF
  have h1 : ‖(WithLp.toLp 2 ω : E)‖ ≤ π / (h * √(frob P.Bᵀ)) := by
    have e : (WithLp.toLp 2 ω : E) = WithLp.toLp 2 (ω - k) + WithLp.toLp 2 k := by
      rw [← WithLp.toLp_add, sub_add_cancel]
    have := norm_add_le (WithLp.toLp 2 (ω - k) : E) (WithLp.toLp 2 k)
    rw [← e] at this
    have e2 : π / (h * √(frob P.Bᵀ)) = 2 * (π / (2 * √(frob P.Bᵀ)) / h) := by field_simp
    linarith
  rw [← norm_toLp_sq]
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  calc ‖(WithLp.toLp 2 ω : E)‖ ^ 2 ≤ (π / (h * √(frob P.Bᵀ))) ^ 2 := h2
    _ = (π / h) ^ 2 / frob P.Bᵀ := by rw [div_pow, mul_pow, Real.sq_sqrt hF.le]; field_simp

end MLEJets.Periodic.PerPattern

namespace MLEJets.Bridge.P1ScoreFamily

open Real MeasureTheory Filter Matrix Set GaussianLean MLEJets.Periodic GaussianLean.Taper GaussianLean.Poisson

variable {d : ℕ} {q p : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] (P : P1ScoreFamily q N d)

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- `Re(y^*G'_h[f₀](ω)y) ≥ 0`. -/
lemma quad_Gp_nonneg (Pat : PerPattern d p) {h : ℝ} (hh : 0 < h) (ω : Fin d → ℝ) (y : Fin p → ℂ) :
    0 ≤ (star y ⬝ᵥ (Pat.Gp h P.f0R ω *ᵥ y)).re := by
  rw [Pat.quad_Gp hh.ne' (Pat.summable_als hh P.s_gt P.f0R_le ω), Complex.ofReal_re]
  exact tsum_nonneg fun k => mul_nonneg (P.f0R_pos _).le (Complex.normSq_nonneg _)

/-- **Slow variation of `G'_h[f₀]`** (l.471, from `ass:f`(ii)): for every `R` and `η > 0` there is `ρ` with
`G'_h(ω) ≤ (1+η)G'_h(k)` and `G'_h(k) ≤ (1+η)G'_h(ω)` as Hermitian forms, for `k` in the cell, `|k| ≥ ρ + R`,
`|ω-k| ≤ R`. -/
theorem quad_Gp_slow_fam (Pat : PerPattern d p)
    (hslow : ∀ R η : ℝ, 0 < η → ∃ ρ : ℝ, ∀ ξ : E, ρ ≤ ‖ξ‖ → ∀ ζ, ‖ζ‖ ≤ R →
      P.f0R (WithLp.ofLp ξ) ≤ (1 + η) * P.f0R (WithLp.ofLp (ξ - ζ))) (R η : ℝ) (hη : 0 < η) :
    ∃ ρ : ℝ, ∀ h, 0 < h → ∀ k ω : Fin d → ℝ, k ∈ Pat.cell h → ρ + R ≤ ‖(WithLp.toLp 2 k : E)‖ →
      ‖(WithLp.toLp 2 (ω - k) : E)‖ ≤ R → ∀ y : Fin p → ℂ,
      (star y ⬝ᵥ (Pat.Gp h P.f0R ω *ᵥ y)).re ≤ (1 + η) * (star y ⬝ᵥ (Pat.Gp h P.f0R k *ᵥ y)).re ∧
      (star y ⬝ᵥ (Pat.Gp h P.f0R k *ᵥ y)).re ≤ (1 + η) * (star y ⬝ᵥ (Pat.Gp h P.f0R ω *ᵥ y)).re := by
  obtain ⟨ρ, hρ⟩ := hslow R η hη
  refine ⟨ρ, fun h hh k ω hk hkρ hωk y => ?_⟩
  have hR0 : 0 ≤ R := (norm_nonneg _).trans hωk
  have hsω := Pat.summable_als hh P.s_gt P.f0R_le ω
  have hsk := Pat.summable_als hh P.s_gt P.f0R_le k
  have e : ∀ l, (WithLp.toLp 2 (Pat.als h ω l) : E) = WithLp.toLp 2 (Pat.als h k l) + WithLp.toLp 2 (ω - k) := by
    intro l
    rw [← WithLp.toLp_add]; congr 1; simp only [PerPattern.als]; abel
  have hkq : ∀ l, ‖(WithLp.toLp 2 k : E)‖ ≤ ‖(WithLp.toLp 2 (Pat.als h k l) : E)‖ := fun l => Pat.norm_als_ge hk l
  constructor
  · refine Pat.quad_Gp_le hh.ne' hsω hsk (fun l => ?_) y
    have hn : ρ ≤ ‖(WithLp.toLp 2 (Pat.als h ω l) : E)‖ := by
      rw [e]
      have := norm_sub_norm_le (WithLp.toLp 2 (Pat.als h k l) : E) (-(WithLp.toLp 2 (ω - k) : E))
      rw [sub_neg_eq_add, norm_neg] at this
      linarith [hkq l]
    have := hρ _ hn (WithLp.toLp 2 (ω - k)) hωk
    have e' : (WithLp.toLp 2 (Pat.als h ω l) : E) - WithLp.toLp 2 (ω - k) = WithLp.toLp 2 (Pat.als h k l) := by
      rw [e, add_sub_cancel_right]
    rwa [e', WithLp.ofLp_toLp, WithLp.ofLp_toLp] at this
  · refine Pat.quad_Gp_le hh.ne' hsk hsω (fun l => ?_) y
    have hn : ρ ≤ ‖(WithLp.toLp 2 (Pat.als h k l) : E)‖ := by linarith [hkq l]
    have hz : ‖(-(WithLp.toLp 2 (ω - k) : E))‖ ≤ R := by rw [norm_neg]; exact hωk
    have := hρ _ hn _ hz
    rwa [sub_neg_eq_add, ← e, WithLp.ofLp_toLp, WithLp.ofLp_toLp] at this

/-- **The diagonal Gram blocks of the tapered vectors for the family** (l.466-472): under `ass:f`(ii), for every
`R ≥ 0`, `η > 0` there is `ρ` such that for `0 < h ≤ 1`, `R ≤ c₀/h`, a design covering each sublattice on the support
of `χ` once, `k` in the cell with `ρ + R ≤ |k| ≤ c₀/h` and every `y ∈ ℂ^p`:
`Re(v_y^*Σ[f₀]v_y) ≤ A^{-2}Q(k)((1+η)∫|𝓕χ|² + (C₀/c₀)∫_{|ξ|>R}|𝓕χ|²(1+|ξ|)^s) + err` and
`A^{-2}Q(k)∫_{|ξ|≤R}|𝓕χ|² - (1+η)err ≤ (1+η)Re(v_y^*Σ[f₀]v_y)`, `Q(k) = Re(y'^*G'_h(k)y')`, `y' = D(k)^*y`. -/
theorem taperQuad_fam (Pat : PerPattern d p)
    (hslow : ∀ R η : ℝ, 0 < η → ∃ ρ : ℝ, ∀ ξ : E, ρ ≤ ‖ξ‖ → ∀ ζ, ‖ζ‖ ≤ R →
      P.f0R (WithLp.ofLp ξ) ≤ (1 + η) * P.f0R (WithLp.ofLp (ξ - ζ)))
    {χ : E → ℂ} (hc : Continuous χ) {Nd r Cχ : ℝ} (hr : (d : ℝ) < r) (hrN : r ≤ Nd) (hN : (d : ℝ) < Nd)
    (hg : Decay χ Nd) (hFc : Continuous (angFT χ)) (hCχ : 0 ≤ Cχ)
    (hF : ∀ ξ, ‖angFT χ ξ‖ ≤ Cχ * (1 + ‖ξ‖) ^ (-Nd)) (hs2 : (d : ℝ) < 2 * Nd - P.s)
    (R η : ℝ) (hη : 0 < η) :
    ∃ ρ : ℝ, ∀ h, 0 < h → h ≤ 1 → R ≤ π / (2 * √(frob Pat.Bᵀ)) / h →
      ∀ {n : ℕ} (rr : Fin n → Fin p) (lam : Fin n → Fin d → ℤ),
      (∀ r₀ l, χ (WithLp.toLp 2 (Pat.tpt h r₀ l)) ≠ 0 → ∃ j, rr j = r₀ ∧ lam j = l) →
      (∀ i j, rr i = rr j → lam i = lam j → i = j) →
      ∀ k : Fin d → ℝ, k ∈ Pat.cell h → ρ + R ≤ ‖(WithLp.toLp 2 k : E)‖ →
      ‖(WithLp.toLp 2 k : E)‖ ≤ π / (2 * √(frob Pat.Bᵀ)) / h → ∀ y : Fin p → ℂ,
      (∑ j, ∑ j', (starRingEnd ℂ) (Pat.taperVecY h χ k rr lam y j) * Pat.taperVecY h χ k rr lam y j' *
        (GaussianLean.specCov volume (fun j => (WithLp.toLp 2 (Pat.tpt h (rr j) (lam j)) : E))
          (fun ω => P.f0R (WithLp.ofLp ω)) j j' : ℂ)).re ≤
      (h ^ d * |Pat.B.det|)⁻¹ ^ 2 * ((star ((Pat.Dph h k)ᴴ *ᵥ y) ⬝ᵥ
          (Pat.Gp h P.f0R k *ᵥ ((Pat.Dph h k)ᴴ *ᵥ y))).re *
        ((1 + η) * (∫ ξ, ‖angFT χ (WithLp.toLp 2 ξ)‖ ^ 2) + P.C0 / P.c0 *
          ∫ ξ, {ξ : Fin d → ℝ | R < ‖(WithLp.toLp 2 ξ : E)‖}.indicator
            (fun ξ => ‖angFT χ (WithLp.toLp 2 ξ)‖ ^ 2 * (1 + ‖(WithLp.toLp 2 ξ : E)‖) ^ P.s) ξ)) +
      (PerPattern.nrm1 y * ((h ^ d * |Pat.B.det|)⁻¹ * (Cχ * (π / (2 * √(frob Pat.Bᵀ)) / h) ^ (-(Nd - r)) *
          (√(frob Pat.Bᵀ) ^ r * GaussianLean.foldOneConst 1 r d))) *
        (PerPattern.nrm1 y * ((h ^ d * |Pat.B.det|)⁻¹ * Cχ) + PerPattern.nrm1 y * ((h ^ d * |Pat.B.det|)⁻¹ *
          (Cχ * (π / (2 * √(frob Pat.Bᵀ)) / h) ^ (-(Nd - r)) *
            (√(frob Pat.Bᵀ) ^ r * GaussianLean.foldOneConst 1 r d)))) +
        PerPattern.nrm1 y * ((h ^ d * |Pat.B.det|)⁻¹ * Cχ) * (PerPattern.nrm1 y * ((h ^ d * |Pat.B.det|)⁻¹ *
          (Cχ * (π / (2 * √(frob Pat.Bᵀ)) / h) ^ (-(Nd - r)) *
            (√(frob Pat.Bᵀ) ^ r * GaussianLean.foldOneConst 1 r d))))) *
        ∫ ω, |P.f0R ω| ∧
      (h ^ d * |Pat.B.det|)⁻¹ ^ 2 * ((star ((Pat.Dph h k)ᴴ *ᵥ y) ⬝ᵥ
          (Pat.Gp h P.f0R k *ᵥ ((Pat.Dph h k)ᴴ *ᵥ y))).re *
        ∫ ξ, {ξ : Fin d → ℝ | ‖(WithLp.toLp 2 ξ : E)‖ ≤ R}.indicator
          (fun ξ => ‖angFT χ (WithLp.toLp 2 ξ)‖ ^ 2) ξ) -
      (1 + η) * ((PerPattern.nrm1 y * ((h ^ d * |Pat.B.det|)⁻¹ * (Cχ * (π / (2 * √(frob Pat.Bᵀ)) / h) ^ (-(Nd - r)) *
          (√(frob Pat.Bᵀ) ^ r * GaussianLean.foldOneConst 1 r d))) *
        (PerPattern.nrm1 y * ((h ^ d * |Pat.B.det|)⁻¹ * Cχ) + PerPattern.nrm1 y * ((h ^ d * |Pat.B.det|)⁻¹ *
          (Cχ * (π / (2 * √(frob Pat.Bᵀ)) / h) ^ (-(Nd - r)) *
            (√(frob Pat.Bᵀ) ^ r * GaussianLean.foldOneConst 1 r d)))) +
        PerPattern.nrm1 y * ((h ^ d * |Pat.B.det|)⁻¹ * Cχ) * (PerPattern.nrm1 y * ((h ^ d * |Pat.B.det|)⁻¹ *
          (Cχ * (π / (2 * √(frob Pat.Bᵀ)) / h) ^ (-(Nd - r)) *
            (√(frob Pat.Bᵀ) ^ r * GaussianLean.foldOneConst 1 r d))))) *
        ∫ ω, |P.f0R ω|) ≤ (1 + η) *
      (∑ j, ∑ j', (starRingEnd ℂ) (Pat.taperVecY h χ k rr lam y j) * Pat.taperVecY h χ k rr lam y j' *
        (GaussianLean.specCov volume (fun j => (WithLp.toLp 2 (Pat.tpt h (rr j) (lam j)) : E))
          (fun ω => P.f0R (WithLp.ofLp ω)) j j' : ℂ)).re := by
  obtain ⟨ρ, hρ⟩ := P.quad_Gp_slow_fam Pat hslow R η hη
  refine ⟨ρ, ?_⟩
  intro h hh hh1 hR n rr lam hcov hinj k hk hkρ hkc y
  have hfi : Integrable P.f0R := P.integrable_R P.measurable_f0R P.f0R_le
  have hs : ∀ ω, Summable fun l => |P.f0R (Pat.als h ω l)| := fun ω =>
    Pat.summable_als (g := fun ξ => |P.f0R ξ|) hh P.s_gt (fun ξ => by rw [abs_abs]; exact P.f0R_le ξ) ω
  have hCF : 0 ≤ P.C0 / P.c0 := div_nonneg P.C0_nonneg P.c0_pos.le
  have hη0 : (0 : ℝ) ≤ 1 + η := by linarith
  have hpoly := fun ω => P.quad_Gp_poly Pat hh ω k ((Pat.Dph h k)ᴴ *ᵥ y)
  refine ⟨Pat.taperQuad_upper hh hh1 hr hrN rr lam P.measurable_f0R hfi P.f0R_even hs hc hN hg hFc hCχ hF
    hcov hinj hkc y (fun ω => P.quad_Gp_nonneg Pat hh ω _) hs2 hη0 hCF
    (fun ω hω => (hρ h hh k ω hk hkρ hω _).1) hpoly, ?_⟩
  exact Pat.taperQuad_lower hh hh1 hr hrN rr lam P.measurable_f0R hfi P.f0R_even hs hc hN hg hFc hCχ hF
    hcov hinj hkc y (fun ω => P.quad_Gp_nonneg Pat hh ω _) hs2 hη0 hCF
    (Pat.ball_subset_cell' hh hkc hR) (fun ω hω => (hρ h hh k ω hk hkρ hω _).2) hpoly

end MLEJets.Bridge.P1ScoreFamily
