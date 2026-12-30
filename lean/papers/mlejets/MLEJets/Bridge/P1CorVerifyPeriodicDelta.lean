import MLEJets.Bridge.P1CorVerifyPeriodicEx2

/-!
# `cor:verify`(b), periodic designs, part 75: `Δ_h → 0` from Assumption C

Paper: `supp/part3.tex` l.60-62: "Since `∫_{C_h}m_j² ≍ h^{2γ_j−d}` for `γ_j < d/2` and `≍ log(1/h)` for `γ_j = d/2`, the
first part of Assumption C forces `Ĩ_{h,jj} → ∞`". For `Ĩ^per_h`: the Voronoi cell contains the ball of radius
`π/(h‖Bᵀ‖_F^{1/2})` (`integral_ball_le_cell`), and `∫_{B(0,R)}(1+|ω|)^{-2γ} → ∞` for `2γ ≤ d`
(`tendsto_integral_ball_wpow_atTop`), so `Ĩ^per_{h,aa} ≥ c∫_{C_{h,Λ}}m_a² → ∞` and `Δ_{h,aa} → 0`.

* **`Iper_tendsto_atTop`**, **`hΔ_of_assC`**: `Δ_h → 0` derived (no longer a hypothesis);
* **`cor_verify_b_periodic_paper`**: `cor:verify`(b), information part, with `ass:B`(B2) as in the paper and without the
  hypothesis `Δ_h → 0` (replaced by `2γ_a ≤ d`, the range of jet orders, `sec:coords`);
* **`cor_verify_b_ex2_paper`**: the same for the `p = 2` example.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.Bridge.P1ScoreFamily

open Real MeasureTheory Filter Topology Matrix Set GaussianLean MLEJets.Periodic Metric

variable {d : ℕ} {q p : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] (P : P1ScoreFamily q N d)

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **`Ĩ^per_{h_n,aa} → ∞`** under Assumption C (`Ĩ^per_{h,aa} ≥ c∫_{C_{h,Λ}}m_a²`), `2γ_a ≤ d`, `h_n → 0⁺`. -/
theorem Iper_tendsto_atTop (hd : 0 < d) (Pat : PerPattern d p) {vD : ℝ} {h : ℕ → ℝ} (hh : ∀ n, 0 < h n)
    (hh0 : Tendsto h atTop (𝓝 0)) (a : Fin q) (hγd : 2 * P.γ a ≤ d) {cA : ℝ} (hcA : 0 < cA)
    (hC : ∀ n, cA * ∫ ω in Pat.cell (h n), wN (P.γ a) ‖(WithLp.toLp 2 ω : E)‖ ^ 2 ≤
      Pat.Iper vD (h n) P.f0R P.g0R a a) :
    Tendsto (fun n => Pat.Iper vD (h n) P.f0R P.g0R a a) atTop atTop := by
  haveI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hF0 : 0 < √(frob Pat.Bᵀ) := Real.sqrt_pos.2 (frob_pos Pat.Bᵀ)
  set c := π / √(frob Pat.Bᵀ) with hc
  have hc0 : 0 < c := by rw [hc]; positivity
  have hh0' : Tendsto h atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨hh0, Eventually.of_forall hh⟩
  have hR : Tendsto (fun n => c * (h n)⁻¹) atTop atTop :=
    (tendsto_inv_nhdsGT_zero.comp hh0').const_mul_atTop hc0
  have hg := GaussianLean.tendsto_integral_ball_wpow_atTop (volume : Measure E) (P.γ_nonneg a)
    (by rw [finrank_euclideanSpace_fin]; exact hγd)
  have hball := (hg.comp hR).const_mul_atTop hcA
  refine tendsto_atTop_mono (fun n => ?_) hball
  simp only [Function.comp_apply]
  refine le_trans ?_ (hC n)
  refine mul_le_mul_of_nonneg_left ?_ hcA.le
  have hr : (c * (h n)⁻¹) ^ 2 ≤ (π / h n) ^ 2 / frob Pat.Bᵀ := by
    rw [hc]
    have hF := frob_pos Pat.Bᵀ
    have hs : √(frob Pat.Bᵀ) ^ 2 = frob Pat.Bᵀ := Real.sq_sqrt hF.le
    have hhn := hh n
    apply le_of_eq
    field_simp
    rw [hs]
  have H := Pat.integral_ball_le_cell (hh n) (P.γ_nonneg a) hr
  refine le_trans (le_of_eq ?_) H
  refine setIntegral_congr_fun measurableSet_ball fun ω _ => ?_
  simp only [wN, abs_norm]
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  ring_nf

/-- **`Δ_{h,aa} = (Ĩ^per_{h,aa})^{-1/2} → 0`** from Assumption C and `2γ_a ≤ d`. -/
theorem hΔ_of_assC (hd : 0 < d) (Pat : PerPattern d p) {vD : ℝ} {h : ℕ → ℝ} (hh : ∀ n, 0 < h n)
    (hh0 : Tendsto h atTop (𝓝 0)) (hγd : ∀ a, 2 * P.γ a ≤ d)
    (hC : ∃ cA, 0 < cA ∧ ∀ n a, cA * ∫ ω in Pat.cell (h n), wN (P.γ a) ‖(WithLp.toLp 2 ω : E)‖ ^ 2 ≤
      Pat.Iper vD (h n) P.f0R P.g0R a a) :
    ∀ a, Tendsto (fun n => Pat.Iper vD (h n) P.f0R P.g0R a a ^ (-(1 : ℝ) / 2)) atTop (𝓝 0) := by
  intro a
  obtain ⟨cA, hcA, hCn⟩ := hC
  have H := P.Iper_tendsto_atTop hd Pat hh hh0 a (hγd a) hcA (fun n => hCn n a)
  have e : (-(1 : ℝ) / 2) = -(1 / 2) := by ring
  rw [e]
  exact (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp H

open GaussianLean.Skeleton GaussianLean.Skeleton.LK in
/-- **`cor:verify`(b), information part, from the paper's assumptions only** (`supp/part1.tex` l.251-252,
`thm:gdperiodic`): full periodic design, `ass:B`(B2) as stated in the paper, Assumption C for `Ĩ^per_h` with
`Δ_hĨ^per_hΔ_h → Γ^per ≻ 0`, jet orders `2γ_a ≤ d`; `Δ_h → 0` is derived (`hΔ_of_assC`). -/
theorem cor_verify_b_periodic_paper (hd : 0 < d) (Pat : PerPattern d p) (hD : Pat.Distinct) {Dd : Set E}
    (hDb : Bornology.IsBounded Dd) (hfr : volume (frontier Dd) = 0) (hD0 : 0 < (volume (closure Dd)).toReal)
    {CB : ℝ} (hCB : 0 ≤ CB)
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
    (hC : ∃ cA, 0 < cA ∧ ∀ n a, cA * ∫ ω in Pat.cell (h n), wN (P.γ a) ‖(WithLp.toLp 2 ω : E)‖ ^ 2 ≤
      Pat.Iper (volume (closure Dd)).toReal (h n) P.f0R P.g0R a a)
    {Γ : Matrix (Fin q) (Fin q) ℝ} (hΓ : Γ.PosDef)
    (hW : ∀ a b, Tendsto (fun n => Pat.Iper (volume (closure Dd)).toReal (h n) P.f0R P.g0R a a ^ (-(1 : ℝ) / 2) *
      Pat.Iper (volume (closure Dd)).toReal (h n) P.f0R P.g0R a b *
      Pat.Iper (volume (closure Dd)).toReal (h n) P.f0R P.g0R b b ^ (-(1 : ℝ) / 2)) atTop (𝓝 (Γ a b)))
    (Θ : Set (Fin q → ℝ)) (Dset : Set E) (O : Opq (fun n => EuclideanSpace ℝ (Fin (K n))) q N)
    (trE2 kl₁ kl₂ : ℕ → (Fin q → ℝ) → ℝ) :
    (∀ a b, Tendsto (fun n => Pat.Iper (volume (closure Dd)).toReal (h n) P.f0R P.g0R a a ^ (-(1 : ℝ) / 2) *
      P.Iθ K x hx n a b * Pat.Iper (volume (closure Dd)).toReal (h n) P.f0R P.g0R b b ^ (-(1 : ℝ) / 2))
      atTop (𝓝 (Γ a b))) ∧
    InfoAss (P.model K x hx Θ Dset O trE2 kl₁ kl₂) :=
  P.cor_verify_b_periodic_B2 hd Pat hD hDb hfr hD0 hCB hdf hbf hdg hbg K x hx h hh hh1 hh0 r lam hxe hxD hfull hC
    (P.hΔ_of_assC hd Pat hh hh0 hγd hC) hΓ hW Θ Dset O trE2 kl₁ kl₂

end MLEJets.Bridge.P1ScoreFamily

namespace MLEJets.Bridge.P1ScoreFamily

open Real MeasureTheory Filter Topology Matrix Set GaussianLean MLEJets.Periodic
open GaussianLean.Skeleton GaussianLean.Skeleton.LK

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] (P : P1ScoreFamily q N 1)

local notation "E1" => EuclideanSpace ℝ (Fin 1)

/-- **`cor:verify`(b) for the `p = 2` example, from the paper's assumptions only**: `cor_verify_b_ex2` with `Δ_h → 0`
derived from Assumption C and `2γ_a ≤ 1`. -/
theorem cor_verify_b_ex2_paper {CB : ℝ} (hCB : 0 ≤ CB)
    (hdf : ∀ x : E1, DifferentiableAt ℝ (fun y => Real.exp (P.ℓ P.θ0 P.η0 y)) x)
    (hbf : ∀ x : E1, ‖fderiv ℝ (fun y => Real.exp (P.ℓ P.θ0 P.η0 y)) x‖ ≤
      CB * (1 + ‖x‖)⁻¹ * Real.exp (P.ℓ P.θ0 P.η0 x))
    (hdg : ∀ a, ∀ x : E1, DifferentiableAt ℝ (fun y => P.sc a y * Real.exp (P.ℓ P.θ0 P.η0 y)) x)
    (hbg : ∀ a, ∀ x : E1, ‖fderiv ℝ (fun y => P.sc a y * Real.exp (P.ℓ P.θ0 P.η0 y)) x‖ ≤
      CB * wN (P.γ a) ‖x‖ * (1 + ‖x‖)⁻¹ * Real.exp (P.ℓ P.θ0 P.η0 x))
    (hγd : ∀ a, 2 * P.γ a ≤ 1)
    (hC : ∃ cA, 0 < cA ∧ ∀ n a, cA * ∫ ω in ex2.cell (exh n), wN (P.γ a) ‖(WithLp.toLp 2 ω : E1)‖ ^ 2 ≤
      ex2.Iper (volume (closure exD)).toReal (exh n) P.f0R P.g0R a a)
    {Γ : Matrix (Fin q) (Fin q) ℝ} (hΓ : Γ.PosDef)
    (hW : ∀ a b, Tendsto (fun n => ex2.Iper (volume (closure exD)).toReal (exh n) P.f0R P.g0R a a ^ (-(1 : ℝ) / 2) *
      ex2.Iper (volume (closure exD)).toReal (exh n) P.f0R P.g0R a b *
      ex2.Iper (volume (closure exD)).toReal (exh n) P.f0R P.g0R b b ^ (-(1 : ℝ) / 2)) atTop (𝓝 (Γ a b)))
    (Θ : Set (Fin q → ℝ)) (Dset : Set E1)
    (O : Opq (fun n => EuclideanSpace ℝ (Fin ((fun n : ℕ => n) n))) q N)
    (trE2 kl₁ kl₂ : ℕ → (Fin q → ℝ) → ℝ) :
    (∀ a b, Tendsto (fun n => ex2.Iper (volume (closure exD)).toReal (exh n) P.f0R P.g0R a a ^ (-(1 : ℝ) / 2) *
      P.Iθ (fun n => n) exx (ex2_design_facts.2.2.2.1) n a b *
      ex2.Iper (volume (closure exD)).toReal (exh n) P.f0R P.g0R b b ^ (-(1 : ℝ) / 2))
      atTop (𝓝 (Γ a b))) ∧
    InfoAss (P.model (fun n => n) exx (ex2_design_facts.2.2.2.1) Θ Dset O trE2 kl₁ kl₂) :=
  P.cor_verify_b_ex2 hCB hdf hbf hdg hbg hC
    (P.hΔ_of_assC one_pos ex2 exh_pos exh_tendsto (fun a => by exact_mod_cast hγd a) hC) hΓ hW Θ Dset O trE2 kl₁ kl₂

end MLEJets.Bridge.P1ScoreFamily
