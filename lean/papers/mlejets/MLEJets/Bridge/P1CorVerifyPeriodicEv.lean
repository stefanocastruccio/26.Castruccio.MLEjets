import MLEJets.Bridge.P1CorVerifyPeriodicDelta

/-!
# `cor:verify`(b), periodic designs, part 76: Assumption C only for small `h`, `D` as in the paper

Paper: `supp/part1.tex` l.444 (`thm:gdperiodic`): "let Assumption C hold with `Ĩ^per_h` in place of `Ĩ_h`";
Assumption C (`supp/part3.tex` l.55: `∫_{C_h}m_j² ≤ CĨ_{h,jj}`) is an asymptotic condition. Here it is assumed only
`∀ᶠ n in atTop` (for small `h`), which is weaker than the form for every `n` used by the earlier final theorems.
The domain is as in `supp/notation.tex` l.3: `D` bounded, with nonempty interior and `|∂D| = 0`
(`|D̄| > 0` is derived: `vol_closure_pos_of_interior`).

* `Iper_tendsto_atTop_ev`, `hΔ_of_assC_ev`: `Δ_h → 0` from the eventual Assumption C;
* `hlo_diag_fam_qbil_ev`, `gdPeriodicInfoConcl_fam_ev`, `gdPeriodicInfoConcl_fam_B2_ev`;
* `cor_verify_b_info_ev`, `cor_verify_b_info_per_ev`, `ratio_norming_ge_ev`, `cor_verify_b_ident_ev`,
  `cor_verify_b_ident_per_ev`: the reductions with positivity of `diag Ĩ^per_h` only eventually;
* **`cor_verify_b_periodic_ev`**, **`cor_verify_b_periodic_B2_ev`**, **`cor_verify_b_periodic_paper_ev`**,
  **`cor_verify_b_periodic_full_ev`**, **`cor_verify_b_periodic_full_paper_ev`**;
* `cor_verify_b_ex2_paper_ev`: the `p = 2` example.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.Bridge.P1ScoreFamily

open Real MeasureTheory Filter Topology Matrix Set GaussianLean MLEJets.Periodic Metric
open GaussianLean.Skeleton GaussianLean.Skeleton.LK

variable {d : ℕ} {q p : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] (P : P1ScoreFamily q N d)

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- `D` bounded with nonempty interior gives `0 < |D̄| < ∞` (paper: `supp/notation.tex` l.3). -/
lemma vol_closure_pos_of_interior {Dd : Set E} (hDb : Bornology.IsBounded Dd) (hDi : (interior Dd).Nonempty) :
    0 < (volume (closure Dd)).toReal := by
  have h1 : volume (interior Dd) ≤ volume (closure Dd) :=
    measure_mono (interior_subset.trans subset_closure)
  have h2 : 0 < volume (interior Dd) := isOpen_interior.measure_pos volume hDi
  have h3 : volume (closure Dd) < ⊤ := hDb.closure.measure_lt_top
  exact ENNReal.toReal_pos (lt_of_lt_of_le h2 h1).ne' h3.ne

/-- **`Ĩ^per_{h_n,aa} → ∞`** under Assumption C for small `h`. -/
theorem Iper_tendsto_atTop_ev (hd : 0 < d) (Pat : PerPattern d p) {vD : ℝ} {h : ℕ → ℝ} (hh : ∀ n, 0 < h n)
    (hh0 : Tendsto h atTop (𝓝 0)) (a : Fin q) (hγd : 2 * P.γ a ≤ d) {cA : ℝ} (hcA : 0 < cA)
    (hC : ∀ᶠ n in atTop, cA * ∫ ω in Pat.cell (h n), wN (P.γ a) ‖(WithLp.toLp 2 ω : E)‖ ^ 2 ≤
      Pat.Iper vD (h n) P.f0R P.g0R a a) :
    Tendsto (fun n => Pat.Iper vD (h n) P.f0R P.g0R a a) atTop atTop := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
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
  refine tendsto_atTop_mono' atTop (hC.mono fun n hn => ?_) hball
  simp only [Function.comp_apply]
  refine le_trans ?_ hn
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

/-- **`Δ_{h,aa} → 0`** from Assumption C for small `h` and `2γ_a ≤ d`. -/
theorem hΔ_of_assC_ev (hd : 0 < d) (Pat : PerPattern d p) {vD : ℝ} {h : ℕ → ℝ} (hh : ∀ n, 0 < h n)
    (hh0 : Tendsto h atTop (𝓝 0)) (hγd : ∀ a, 2 * P.γ a ≤ d)
    (hC : ∃ cA, 0 < cA ∧ ∀ᶠ n in atTop, ∀ a, cA * ∫ ω in Pat.cell (h n), wN (P.γ a) ‖(WithLp.toLp 2 ω : E)‖ ^ 2 ≤
      Pat.Iper vD (h n) P.f0R P.g0R a a) :
    ∀ a, Tendsto (fun n => Pat.Iper vD (h n) P.f0R P.g0R a a ^ (-(1 : ℝ) / 2)) atTop (𝓝 0) := by
  intro a
  obtain ⟨cA, hcA, hCn⟩ := hC
  have H := P.Iper_tendsto_atTop_ev hd Pat hh hh0 a (hγd a) hcA (hCn.mono fun n hn => hn a)
  have e : (-(1 : ℝ) / 2) = -(1 / 2) := by ring
  rw [e]
  exact (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp H

/-- `hlo_diag_fam_qbil` with Assumption C for small `h`. -/
theorem hlo_diag_fam_qbil_ev (Pat : PerPattern d p) (hD : Pat.Distinct) {Dd : Set E}
    (hDb : Bornology.IsBounded Dd) (hfr : volume (frontier Dd) = 0) (hD0 : 0 < (volume (closure Dd)).toReal)
    (hslow : ∀ R η : ℝ, 0 < η → ∃ ρ : ℝ, ∀ ξ : E, ρ ≤ ‖ξ‖ → ∀ ζ, ‖ζ‖ ≤ R →
      P.f0R (WithLp.ofLp ξ) ≤ (1 + η) * P.f0R (WithLp.ofLp (ξ - ζ)))
    (hsoscR : ∀ a, ∀ R ε : ℝ, 0 < ε → ∃ ρ : ℝ, ∀ ξ : E, ρ ≤ ‖ξ‖ → ∀ ζ : E, ‖ζ‖ ≤ R →
      |P.sc a (ξ + ζ) - P.sc a ξ| ≤ ε * wN (P.γ a) ‖ξ‖)
    (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → E) (hx : ∀ n, Function.Injective (x n)) (h : ℕ → ℝ)
    (hh : ∀ n, 0 < h n) (hh0 : Tendsto h atTop (𝓝 0)) (r : ∀ n, Fin (K n) → Fin p)
    (lam : ∀ n, Fin (K n) → Fin d → ℤ) (hxe : ∀ n j, x n j = WithLp.toLp 2 (Pat.tpt (h n) (r n j) (lam n j)))
    (hfull : ∀ n r₀ l, (WithLp.toLp 2 (Pat.tpt (h n) r₀ l) : E) ∈ interior Dd → ∃ j, r n j = r₀ ∧ lam n j = l)
    (hC : ∃ cA, 0 < cA ∧ ∀ᶠ n in atTop, ∀ a, cA * ∫ ω in Pat.cell (h n), wN (P.γ a) ‖(WithLp.toLp 2 ω : E)‖ ^ 2 ≤
      Pat.Iper (volume (closure Dd)).toReal (h n) P.f0R P.g0R a a)
    (hΔ : ∀ a, Tendsto (fun n => Pat.Iper (volume (closure Dd)).toReal (h n) P.f0R P.g0R a a ^ (-(1 : ℝ) / 2))
      atTop (𝓝 0)) :
    ∀ c : Fin q, ∀ ε > 0, ∀ᶠ n in atTop,
      (1 - ε) * qbil (Matrix.of fun a b => Pat.Iper (volume (closure Dd)).toReal (h n) P.f0R P.g0R a b)
        (fun a => Pat.Iper (volume (closure Dd)).toReal (h n) P.f0R P.g0R a a ^ (-(1 : ℝ) / 2) *
          (Pi.single c (1 : ℝ) : Fin q → ℝ) a)
        (fun a => Pat.Iper (volume (closure Dd)).toReal (h n) P.f0R P.g0R a a ^ (-(1 : ℝ) / 2) *
          (Pi.single c (1 : ℝ) : Fin q → ℝ) a)
        - ε ≤
      qbil (P.Iθ K x hx n)
        (fun a => Pat.Iper (volume (closure Dd)).toReal (h n) P.f0R P.g0R a a ^ (-(1 : ℝ) / 2) *
          (Pi.single c (1 : ℝ) : Fin q → ℝ) a)
        (fun a => Pat.Iper (volume (closure Dd)).toReal (h n) P.f0R P.g0R a a ^ (-(1 : ℝ) / 2) *
          (Pi.single c (1 : ℝ) : Fin q → ℝ) a) := by
  intro c ε hε
  obtain ⟨cA, hcA, hCn⟩ := hC
  have hC' : ∃ cA, 0 < cA ∧ ∀ᶠ n in atTop,
      cA * ∫ ω in Pat.cell (h n), wN (P.γ c) ‖(WithLp.toLp 2 ω : E)‖ ^ 2 ≤
        Pat.Iper (volume (closure Dd)).toReal (h n) P.f0R P.g0R c c :=
    ⟨cA, hcA, hCn.mono fun n hn => hn c⟩
  filter_upwards [P.hlo_diag_fam Pat hD hDb hfr hD0 hslow hsoscR K x hx h hh hh0 r lam hxe hfull c hC' (hΔ c) ε hε,
    hCn] with n hn hCc
  rw [qbil_diag_scale, qbil_diag_scale, Matrix.of_apply]
  set It := Pat.Iper (volume (closure Dd)).toReal (h n) P.f0R P.g0R c c
  have hIt : 0 < It := lt_of_lt_of_le (mul_pos hcA (Pat.integral_cell_pos (hh n) (P.γ_nonneg c))) (hCc c)
  have h1 := rpow_neg_half_sq_mul hIt
  have hw : 0 ≤ (It ^ (-(1 : ℝ) / 2)) ^ 2 := sq_nonneg _
  have h2 := mul_le_mul_of_nonneg_left hn hw
  have e : (It ^ (-(1 : ℝ) / 2)) ^ 2 * ((1 - ε) * It) = 1 - ε := by
    rw [mul_left_comm, h1, mul_one]
  rw [h1]
  linarith

/-- `gdPeriodicInfoConcl_fam` with Assumption C for small `h`. -/
theorem gdPeriodicInfoConcl_fam_ev (Pat : PerPattern d p) (hD : Pat.Distinct) {Dd : Set E}
    (hDb : Bornology.IsBounded Dd) (hfr : volume (frontier Dd) = 0) (hD0 : 0 < (volume (closure Dd)).toReal)
    (hslow : ∀ R η : ℝ, 0 < η → ∃ ρ : ℝ, ∀ ξ : E, ρ ≤ ‖ξ‖ → ∀ ζ, ‖ζ‖ ≤ R →
      P.f0R (WithLp.ofLp ξ) ≤ (1 + η) * P.f0R (WithLp.ofLp (ξ - ζ)))
    (hsoscR : ∀ a, ∀ R ε : ℝ, 0 < ε → ∃ ρ : ℝ, ∀ ξ : E, ρ ≤ ‖ξ‖ → ∀ ζ : E, ‖ζ‖ ≤ R →
      |P.sc a (ξ + ζ) - P.sc a ξ| ≤ ε * wN (P.γ a) ‖ξ‖)
    (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → E) (hx : ∀ n, Function.Injective (x n)) (h : ℕ → ℝ)
    (hh : ∀ n, 0 < h n) (hh0 : Tendsto h atTop (𝓝 0)) (r : ∀ n, Fin (K n) → Fin p)
    (lam : ∀ n, Fin (K n) → Fin d → ℤ) (hxe : ∀ n j, x n j = WithLp.toLp 2 (Pat.tpt (h n) (r n j) (lam n j)))
    (hxD : ∀ n j, x n j ∈ Dd)
    (hfull : ∀ n r₀ l, (WithLp.toLp 2 (Pat.tpt (h n) r₀ l) : E) ∈ interior Dd → ∃ j, r n j = r₀ ∧ lam n j = l)
    (hC : ∃ cA, 0 < cA ∧ ∀ᶠ n in atTop, ∀ a, cA * ∫ ω in Pat.cell (h n), wN (P.γ a) ‖(WithLp.toLp 2 ω : E)‖ ^ 2 ≤
      Pat.Iper (volume (closure Dd)).toReal (h n) P.f0R P.g0R a a)
    (hΔ : ∀ a, Tendsto (fun n => Pat.Iper (volume (closure Dd)).toReal (h n) P.f0R P.g0R a a ^ (-(1 : ℝ) / 2))
      atTop (𝓝 0))
    {Γ : Matrix (Fin q) (Fin q) ℝ}
    (hW : ∀ a b, Tendsto (fun n => Pat.Iper (volume (closure Dd)).toReal (h n) P.f0R P.g0R a a ^ (-(1 : ℝ) / 2) *
      Pat.Iper (volume (closure Dd)).toReal (h n) P.f0R P.g0R a b *
      Pat.Iper (volume (closure Dd)).toReal (h n) P.f0R P.g0R b b ^ (-(1 : ℝ) / 2)) atTop (𝓝 (Γ a b))) :
    GdPeriodicInfoConcl (P.Iθ K x hx)
      (fun n => Matrix.of fun a b => Pat.Iper (volume (closure Dd)).toReal (h n) P.f0R P.g0R a b) :=
  P.gdPeriodicInfoConcl_of_diag_lower_fam Pat hD hDb hD0 hslow K x hx h hh hh0 r lam hxe hxD hΔ hW
    (P.hlo_diag_fam_qbil_ev Pat hD hDb hfr hD0 hslow hsoscR K x hx h hh hh0 r lam hxe hfull hC hΔ)

/-- `gdPeriodicInfoConcl_fam_B2` with Assumption C for small `h`. -/
theorem gdPeriodicInfoConcl_fam_B2_ev (Pat : PerPattern d p) (hD : Pat.Distinct) {Dd : Set E}
    (hDb : Bornology.IsBounded Dd) (hfr : volume (frontier Dd) = 0) (hD0 : 0 < (volume (closure Dd)).toReal)
    {CB : ℝ} (hCB : 0 ≤ CB) (hdℓ : ∀ x, DifferentiableAt ℝ (P.ℓ P.θ0 P.η0) x)
    (hbℓ : ∀ x, ‖fderiv ℝ (P.ℓ P.θ0 P.η0) x‖ ≤ CB / (1 + ‖x‖))
    (hds : ∀ a x, DifferentiableAt ℝ (P.sc a) x)
    (hbs : ∀ a x, ‖fderiv ℝ (P.sc a) x‖ ≤ CB * wN (P.γ a) ‖x‖ / (1 + ‖x‖))
    (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → E) (hx : ∀ n, Function.Injective (x n)) (h : ℕ → ℝ)
    (hh : ∀ n, 0 < h n) (hh0 : Tendsto h atTop (𝓝 0)) (r : ∀ n, Fin (K n) → Fin p)
    (lam : ∀ n, Fin (K n) → Fin d → ℤ) (hxe : ∀ n j, x n j = WithLp.toLp 2 (Pat.tpt (h n) (r n j) (lam n j)))
    (hxD : ∀ n j, x n j ∈ Dd)
    (hfull : ∀ n r₀ l, (WithLp.toLp 2 (Pat.tpt (h n) r₀ l) : E) ∈ interior Dd → ∃ j, r n j = r₀ ∧ lam n j = l)
    (hC : ∃ cA, 0 < cA ∧ ∀ᶠ n in atTop, ∀ a, cA * ∫ ω in Pat.cell (h n), wN (P.γ a) ‖(WithLp.toLp 2 ω : E)‖ ^ 2 ≤
      Pat.Iper (volume (closure Dd)).toReal (h n) P.f0R P.g0R a a)
    (hΔ : ∀ a, Tendsto (fun n => Pat.Iper (volume (closure Dd)).toReal (h n) P.f0R P.g0R a a ^ (-(1 : ℝ) / 2))
      atTop (𝓝 0))
    {Γ : Matrix (Fin q) (Fin q) ℝ}
    (hW : ∀ a b, Tendsto (fun n => Pat.Iper (volume (closure Dd)).toReal (h n) P.f0R P.g0R a a ^ (-(1 : ℝ) / 2) *
      Pat.Iper (volume (closure Dd)).toReal (h n) P.f0R P.g0R a b *
      Pat.Iper (volume (closure Dd)).toReal (h n) P.f0R P.g0R b b ^ (-(1 : ℝ) / 2)) atTop (𝓝 (Γ a b))) :
    GdPeriodicInfoConcl (P.Iθ K x hx)
      (fun n => Matrix.of fun a b => Pat.Iper (volume (closure Dd)).toReal (h n) P.f0R P.g0R a b) :=
  P.gdPeriodicInfoConcl_fam_ev Pat hD hDb hfr hD0 (P.hslow_of_fderiv_le hCB hdℓ hbℓ)
    (P.hsoscRel_of_fderiv_le hCB hds hbs) K x hx h hh hh0 r lam hxe hxD hfull hC hΔ hW

/-- **`cor_verify_b_info` with `diag Ĩ_h > 0` and `J_{n,a} ≤ CĨ_{h,aa}` only eventually.** The norming is
`Δ'_{n,a} = Ĩ_{n,aa}^{-1/2}` where `Ĩ_{n,aa} > 0` and `1` otherwise (only its eventual values matter). -/
theorem cor_verify_b_info_ev (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → E) (hx : ∀ n, Function.Injective (x n))
    (It : ℕ → Matrix (Fin q) (Fin q) ℝ) (hpos : ∀ᶠ n in atTop, ∀ a, 0 < It n a a)
    (hper : GdPeriodicInfoConcl (P.Iθ K x hx) It)
    {Γ : Matrix (Fin q) (Fin q) ℝ} (hΓ : Γ.PosDef)
    (hW : ∀ a b, Tendsto (fun n => It n a a ^ (-(1 : ℝ) / 2) * It n a b * It n b b ^ (-(1 : ℝ) / 2)) atTop
      (𝓝 (Γ a b)))
    (hJ : ∃ C, ∀ᶠ n in atTop, ∀ a, P.Jm K n a ≤ C * It n a a)
    (Θ : Set (Fin q → ℝ)) (Dset : Set E) (O : Opq (fun n => EuclideanSpace ℝ (Fin (K n))) q N)
    (trE2 kl₁ kl₂ : ℕ → (Fin q → ℝ) → ℝ) :
    (∀ a b, Tendsto (fun n => It n a a ^ (-(1 : ℝ) / 2) * P.Iθ K x hx n a b * It n b b ^ (-(1 : ℝ) / 2)) atTop
      (𝓝 (Γ a b))) ∧
    InfoAss (P.model K x hx Θ Dset O trE2 kl₁ kl₂) := by
  obtain ⟨C1, hC1⟩ := hJ
  set Δ' : ℕ → Fin q → ℝ := fun n a => if 0 < It n a a then It n a a ^ (-(1 : ℝ) / 2) else 1 with hΔ'def
  have hΔ'pos : ∀ n a, 0 < Δ' n a := fun n a => by
    simp only [hΔ'def]
    split_ifs with hp
    · exact rpow_pos_of_pos hp _
    · exact one_pos
  have hconv0 : ∀ a b, Tendsto (fun n => It n a a ^ (-(1 : ℝ) / 2) * P.Iθ K x hx n a b *
      It n b b ^ (-(1 : ℝ) / 2)) atTop (𝓝 (Γ a b)) := by
    intro a b
    have := (hper a b).add (hW a b)
    rw [zero_add] at this
    refine this.congr' (Eventually.of_forall fun n => ?_)
    ring
  have hconv : ∀ a b, Tendsto (fun n => Δ' n a * P.Iθ K x hx n a b * Δ' n b) atTop (𝓝 (Γ a b)) := by
    intro a b
    refine (hconv0 a b).congr' (hpos.mono fun n hn => ?_)
    simp only [hΔ'def, hn a, hn b, ↓reduceIte]
  have hdiag : ∀ a, Γ a a = 1 := by
    intro a
    refine tendsto_nhds_unique (hW a a) (tendsto_const_nhds.congr' (hpos.mono fun n hn => ?_))
    exact (rpow_half_mul_self_mul (hn a)).symm
  have hJ' : ∀ᶠ n in atTop, ∀ a, Δ' n a ^ 2 * P.Jm K n a ≤ |C1| + 1 := by
    filter_upwards [hpos, hC1] with n hp hc a
    have hJ := hp a
    simp only [hΔ'def, hJ, ↓reduceIte]
    rw [rpow_half_sq' hJ]
    calc (It n a a)⁻¹ * P.Jm K n a ≤ (It n a a)⁻¹ * (|C1| * It n a a) :=
          mul_le_mul_of_nonneg_left ((hc a).trans (mul_le_mul_of_nonneg_right (le_abs_self _) hJ.le))
            (inv_nonneg.2 hJ.le)
      _ = |C1| := by field_simp
      _ ≤ |C1| + 1 := by linarith
  exact ⟨hconv0, Partials19b.cor_verify_info (P.model K x hx Θ Dset O trE2 kl₁ kl₂)
    (fun n => P.info_scale K x hx (P.Δn K x hx) n P.η0) (fun _ _ => rfl) hΔ'pos hconv hdiag hΓ
    (C := |C1| + 1) (by positivity) hJ' trivial⟩

/-- **`cor_verify_b_info_per` with Assumption C for small `h`.** -/
theorem cor_verify_b_info_per_ev (hd : 0 < d) (Pat : PerPattern d p) (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → E)
    (hx : ∀ n, Function.Injective (x n)) (h : ℕ → ℝ) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1) {R : ℝ}
    (hR : 0 ≤ R) (hin : ∀ n j, ∃ r k, WithLp.ofLp (x n j) = h n • (Pat.x r + Pat.B *ᵥ intVec k))
    (hb : ∀ n j, ‖x n j‖ ≤ R) (vD : ℝ)
    (hC : ∃ c, 0 < c ∧ ∀ᶠ n in atTop, ∀ a, c * ∫ v in Pat.cell (h n), wN (P.γ a) ‖(WithLp.toLp 2 v : E)‖ ^ 2 ≤
      Pat.Iper vD (h n) P.f0R P.g0R a a)
    (hper : GdPeriodicInfoConcl (P.Iθ K x hx) (fun n => Matrix.of fun a b => Pat.Iper vD (h n) P.f0R P.g0R a b))
    {Γ : Matrix (Fin q) (Fin q) ℝ} (hΓ : Γ.PosDef)
    (hW : ∀ a b, Tendsto (fun n => Pat.Iper vD (h n) P.f0R P.g0R a a ^ (-(1 : ℝ) / 2) *
      Pat.Iper vD (h n) P.f0R P.g0R a b * Pat.Iper vD (h n) P.f0R P.g0R b b ^ (-(1 : ℝ) / 2)) atTop (𝓝 (Γ a b)))
    (Θ : Set (Fin q → ℝ)) (Dset : Set E) (O : Opq (fun n => EuclideanSpace ℝ (Fin (K n))) q N)
    (trE2 kl₁ kl₂ : ℕ → (Fin q → ℝ) → ℝ) :
    (∀ a b, Tendsto (fun n => Pat.Iper vD (h n) P.f0R P.g0R a a ^ (-(1 : ℝ) / 2) * P.Iθ K x hx n a b *
      Pat.Iper vD (h n) P.f0R P.g0R b b ^ (-(1 : ℝ) / 2)) atTop (𝓝 (Γ a b))) ∧
    InfoAss (P.model K x hx Θ Dset O trE2 kl₁ kl₂) := by
  obtain ⟨c, hc, hCn⟩ := hC
  obtain ⟨C, hC0, hJm⟩ := P.Jm_le_cell hd Pat K x hx h hh hh1 hR hin hb
  have hpos : ∀ᶠ n in atTop, ∀ a, 0 < (Matrix.of fun a b => Pat.Iper vD (h n) P.f0R P.g0R a b) a a := by
    filter_upwards [hCn] with n hn a
    simp only [Matrix.of_apply]
    exact lt_of_lt_of_le (mul_pos hc (Pat.integral_cell_pos (hh n) (P.γ_nonneg a))) (hn a)
  have hJ : ∃ C', ∀ᶠ n in atTop, ∀ a,
      P.Jm K n a ≤ C' * (Matrix.of fun a b => Pat.Iper vD (h n) P.f0R P.g0R a b) a a := by
    refine ⟨C / c, ?_⟩
    filter_upwards [hCn] with n hn a
    simp only [Matrix.of_apply]
    refine (hJm n a).trans ?_
    have := mul_le_mul_of_nonneg_left (hn a) (div_nonneg hC0 hc.le)
    calc C * _ = C / c * (c * ∫ v in Pat.cell (h n), wN (P.γ a) ‖(WithLp.toLp 2 v : E)‖ ^ 2) := by
          field_simp
      _ ≤ _ := this
  exact P.cor_verify_b_info_ev K x hx _ hpos hper hΓ (by simpa only [Matrix.of_apply] using hW) hJ Θ Dset O
    trE2 kl₁ kl₂

/-- `ratio_norming_ge` with `diag Ĩ_h > 0` only eventually. -/
lemma ratio_norming_ge_ev (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → E) (hx : ∀ n, Function.Injective (x n))
    (It : ℕ → Matrix (Fin q) (Fin q) ℝ) (hpos : ∀ᶠ n in atTop, ∀ a, 0 < It n a a)
    (hc : ∀ a, Tendsto (fun n => It n a a ^ (-(1 : ℝ) / 2) * P.Iθ K x hx n a a * It n a a ^ (-(1 : ℝ) / 2))
      atTop (𝓝 1)) :
    ∀ᶠ n in atTop, ∀ a, It n a a ^ (-(1 : ℝ) / 2) / 2 ≤ P.Δn K x hx n a := by
  refine eventually_all.2 fun a => ?_
  filter_upwards [(hc a).eventually (Ioo_mem_nhds (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) < 4)),
    hpos] with n hn hp
  obtain ⟨h0, h4⟩ := hn
  set D' := It n a a ^ (-(1 : ℝ) / 2) with hD'
  have hD0 : 0 < D' := rpow_pos_of_pos (hp a) _
  set I := P.Iθ K x hx n a a
  have hI : 0 < I := by
    by_contra hneg; push Not at hneg
    have : D' * I * D' ≤ 0 := by
      have := mul_nonpos_of_nonneg_of_nonpos hD0.le hneg
      nlinarith
    linarith
  have hsq : √(D' * I * D') = D' * √I := by
    rw [show D' * I * D' = D' ^ 2 * I by ring, Real.sqrt_mul (by positivity), Real.sqrt_sq hD0.le]
  have hs2 : √(D' * I * D') < 2 := by
    rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt h0.le h4
  have hsI : 0 < √I := Real.sqrt_pos.2 hI
  show D' / 2 ≤ 1 / √I
  rw [hsq] at hs2
  rw [div_le_div_iff₀ (by norm_num) hsI]
  nlinarith

/-- `cor_verify_b_ident` with `diag Ĩ_h > 0` only eventually. -/
theorem cor_verify_b_ident_ev [Nontrivial E] (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → E)
    (hx : ∀ n, Function.Injective (x n))
    {Θ : Set (Fin q → ℝ)} (hΘU : Θ ⊆ P.U) (Dset : Set E) (O : Opq (fun n => EuclideanSpace ℝ (Fin (K n))) q N)
    (It : ℕ → Matrix (Fin q) (Fin q) ℝ) (hpos : ∀ᶠ n in atTop, ∀ a, 0 < It n a a)
    (hper : GdPeriodicInfoConcl (P.Iθ K x hx) It)
    {Γ : Matrix (Fin q) (Fin q) ℝ}
    (hW : ∀ a b, Tendsto (fun n => It n a a ^ (-(1 : ℝ) / 2) * It n a b * It n b b ^ (-(1 : ℝ) / 2)) atTop
      (𝓝 (Γ a b)))
    (hID : ∃ c₁ C₁ : ℝ, 0 < c₁ ∧ ∀ᶠ n in atTop,
      ∀ u ∈ (P.model K x hx Θ Dset O (P.trG K x hx) (P.klG K x hx) (P.klM' K x hx)).Uθ n,
        c₁ * ‖fun a => P.Δn K x hx n a / It n a a ^ (-(1 : ℝ) / 2) * u a‖ ^ 2 - C₁ ≤ P.trG K x hx n u) :
    HK (P.model K x hx Θ Dset O (P.trG K x hx) (P.klG K x hx) (P.klM' K x hx)).R
      (P.model K x hx Θ Dset O (P.trG K x hx) (P.klG K x hx) (P.klM' K x hx)).Uθ := by
  have hdiag : ∀ a, Tendsto (fun n => It n a a ^ (-(1 : ℝ) / 2) * P.Iθ K x hx n a a * It n a a ^ (-(1 : ℝ) / 2))
      atTop (𝓝 1) := by
    intro a
    have h1 : Γ a a = 1 :=
      tendsto_nhds_unique (hW a a) (tendsto_const_nhds.congr' (hpos.mono fun n hn =>
        (rpow_half_mul_self_mul (hn a)).symm))
    have := (hper a a).add (hW a a)
    rw [zero_add, h1] at this
    refine this.congr' (Eventually.of_forall fun n => ?_)
    ring
  have hr := P.ratio_norming_ge_ev K x hx It hpos hdiag
  obtain ⟨c', hc', hkl⟩ := quident_klLower_model P hx (Dset := Dset) (O := O) hΘU
  obtain ⟨c₁, C₁, hc₁, hB⟩ := hID
  refine ⟨c' * c₁ / 4, c' * C₁, by positivity, ?_⟩
  filter_upwards [hkl, hB, hr, hpos] with n hk hb hrn hp u hu
  set v : Fin q → ℝ := fun a => P.Δn K x hx n a / It n a a ^ (-(1 : ℝ) / 2) * u a
  have hv : ‖u‖ ≤ 2 * ‖v‖ := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun a => ?_
    have hD0 : 0 < It n a a ^ (-(1 : ℝ) / 2) := rpow_pos_of_pos (hp a) _
    have hra : 1 / 2 ≤ P.Δn K x hx n a / It n a a ^ (-(1 : ℝ) / 2) := by
      rw [le_div_iff₀ hD0]; linarith [hrn a]
    have hva : ‖v a‖ ≤ ‖v‖ := norm_le_pi_norm v a
    simp only [v, Real.norm_eq_abs, abs_mul] at hva ⊢
    rw [abs_of_pos (by linarith : (0 : ℝ) < P.Δn K x hx n a / It n a a ^ (-(1 : ℝ) / 2))] at hva
    nlinarith [abs_nonneg (u a)]
  have hv2 : ‖u‖ ^ 2 ≤ 4 * ‖v‖ ^ 2 := by nlinarith [norm_nonneg u, norm_nonneg v]
  obtain ⟨hk1, hk2⟩ := hk u hu
  have hbu := hb u hu
  have key : c' * c₁ / 4 * ‖u‖ ^ 2 - c' * C₁ ≤ c' * P.trG K x hx n u := by
    have h1 := mul_le_mul_of_nonneg_left hbu hc'.le
    have h2 := mul_le_mul_of_nonneg_left hv2 (mul_pos hc' hc₁).le
    linear_combination h1 + (1 / 4 : ℝ) * h2
  exact ⟨key.trans hk1, key.trans hk2⟩

/-- `cor_verify_b_ident_per` with `diag Ĩ_h > 0` only eventually. -/
theorem cor_verify_b_ident_per_ev [Nontrivial E] (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → E)
    (hx : ∀ n, Function.Injective (x n)) {Θ : Set (Fin q → ℝ)} (hΘU : Θ ⊆ P.U) (Dset : Set E)
    (O : Opq (fun n => EuclideanSpace ℝ (Fin (K n))) q N)
    (It : ℕ → Matrix (Fin q) (Fin q) ℝ) (hpos : ∀ᶠ n in atTop, ∀ a, 0 < It n a a)
    (hper : GdPeriodicInfoConcl (P.Iθ K x hx) It)
    {Γ : Matrix (Fin q) (Fin q) ℝ}
    (hW : ∀ a b, Tendsto (fun n => It n a a ^ (-(1 : ℝ) / 2) * It n a b * It n b b ^ (-(1 : ℝ) / 2)) atTop
      (𝓝 (Γ a b)))
    (Bn : ℕ → (Fin q → ℝ) → ℝ)
    (hD : ∃ c C : ℝ, 0 < c ∧ ∀ᶠ n in atTop,
      ∀ u ∈ (P.model K x hx Θ Dset O (P.trG K x hx) (P.klG K x hx) (P.klM' K x hx)).Uθ n,
        c * ‖fun a => P.Δn K x hx n a / It n a a ^ (-(1 : ℝ) / 2) * u a‖ ^ 2 - C ≤ Bn n u)
    (hLow : ∀ η : ℝ, 0 < η → ∃ c' C' : ℝ, 0 < c' ∧ ∀ᶠ n in atTop,
      ∀ u ∈ (P.model K x hx Θ Dset O (P.trG K x hx) (P.klG K x hx) (P.klM' K x hx)).Uθ n,
        c' * (Bn n u / 2 - η * ‖fun a => P.Δn K x hx n a / It n a a ^ (-(1 : ℝ) / 2) * u a‖ ^ 2 - C') ≤
          P.trG K x hx n u) :
    HK (P.model K x hx Θ Dset O (P.trG K x hx) (P.klG K x hx) (P.klM' K x hx)).R
      (P.model K x hx Θ Dset O (P.trG K x hx) (P.klG K x hx) (P.klM' K x hx)).Uθ := by
  obtain ⟨c, C, hc, hDn⟩ := hD
  obtain ⟨c', C', hc', hL⟩ := hLow (c / 4) (by positivity)
  refine P.cor_verify_b_ident_ev K x hx hΘU Dset O It hpos hper hW
    ⟨c' * c / 4, c' * (C / 2 + C'), by positivity, ?_⟩
  filter_upwards [hDn, hL] with n h1 h2 u hu
  have a1 := h1 u hu
  have a2 := h2 u hu
  set V := ‖fun a => P.Δn K x hx n a / It n a a ^ (-(1 : ℝ) / 2) * u a‖ ^ 2
  have : c' * (c * V - C) / 2 ≤ c' * Bn n u / 2 := by
    have := mul_le_mul_of_nonneg_left a1 hc'.le; linarith
  nlinarith

/-- **`cor:verify`(b), information part, Assumption C only for small `h`** (gradient form of (B2)). -/
theorem cor_verify_b_periodic_ev (hd : 0 < d) (Pat : PerPattern d p) (hD : Pat.Distinct) {Dd : Set E}
    (hDb : Bornology.IsBounded Dd) (hfr : volume (frontier Dd) = 0) (hD0 : 0 < (volume (closure Dd)).toReal)
    {CB : ℝ} (hCB : 0 ≤ CB) (hdℓ : ∀ x, DifferentiableAt ℝ (P.ℓ P.θ0 P.η0) x)
    (hbℓ : ∀ x, ‖fderiv ℝ (P.ℓ P.θ0 P.η0) x‖ ≤ CB / (1 + ‖x‖))
    (hds : ∀ a x, DifferentiableAt ℝ (P.sc a) x)
    (hbs : ∀ a x, ‖fderiv ℝ (P.sc a) x‖ ≤ CB * wN (P.γ a) ‖x‖ / (1 + ‖x‖))
    (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → E) (hx : ∀ n, Function.Injective (x n)) (h : ℕ → ℝ)
    (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1) (hh0 : Tendsto h atTop (𝓝 0)) (r : ∀ n, Fin (K n) → Fin p)
    (lam : ∀ n, Fin (K n) → Fin d → ℤ) (hxe : ∀ n j, x n j = WithLp.toLp 2 (Pat.tpt (h n) (r n j) (lam n j)))
    (hxD : ∀ n j, x n j ∈ Dd)
    (hfull : ∀ n r₀ l, (WithLp.toLp 2 (Pat.tpt (h n) r₀ l) : E) ∈ interior Dd → ∃ j, r n j = r₀ ∧ lam n j = l)
    (hC : ∃ cA, 0 < cA ∧ ∀ᶠ n in atTop, ∀ a, cA * ∫ ω in Pat.cell (h n), wN (P.γ a) ‖(WithLp.toLp 2 ω : E)‖ ^ 2 ≤
      Pat.Iper (volume (closure Dd)).toReal (h n) P.f0R P.g0R a a)
    (hΔ : ∀ a, Tendsto (fun n => Pat.Iper (volume (closure Dd)).toReal (h n) P.f0R P.g0R a a ^ (-(1 : ℝ) / 2))
      atTop (𝓝 0))
    {Γ : Matrix (Fin q) (Fin q) ℝ} (hΓ : Γ.PosDef)
    (hW : ∀ a b, Tendsto (fun n => Pat.Iper (volume (closure Dd)).toReal (h n) P.f0R P.g0R a a ^ (-(1 : ℝ) / 2) *
      Pat.Iper (volume (closure Dd)).toReal (h n) P.f0R P.g0R a b *
      Pat.Iper (volume (closure Dd)).toReal (h n) P.f0R P.g0R b b ^ (-(1 : ℝ) / 2)) atTop (𝓝 (Γ a b)))
    (Θ : Set (Fin q → ℝ)) (Dset : Set E) (O : Opq (fun n => EuclideanSpace ℝ (Fin (K n))) q N)
    (trE2 kl₁ kl₂ : ℕ → (Fin q → ℝ) → ℝ) :
    (∀ a b, Tendsto (fun n => Pat.Iper (volume (closure Dd)).toReal (h n) P.f0R P.g0R a a ^ (-(1 : ℝ) / 2) *
      P.Iθ K x hx n a b * Pat.Iper (volume (closure Dd)).toReal (h n) P.f0R P.g0R b b ^ (-(1 : ℝ) / 2))
      atTop (𝓝 (Γ a b))) ∧
    InfoAss (P.model K x hx Θ Dset O trE2 kl₁ kl₂) := by
  have hper := P.gdPeriodicInfoConcl_fam_B2_ev Pat hD hDb hfr hD0 hCB hdℓ hbℓ hds hbs K x hx h hh hh0 r lam hxe
    hxD hfull hC hΔ hW
  obtain ⟨R, hR⟩ := hDb.exists_norm_le
  have hin : ∀ n j, ∃ r' k, WithLp.ofLp (x n j) = h n • (Pat.x r' + Pat.B *ᵥ intVec k) :=
    fun n j => ⟨r n j, lam n j, by rw [hxe n j]; rfl⟩
  exact P.cor_verify_b_info_per_ev hd Pat K x hx h hh hh1 (le_max_right R 0) hin
    (fun n j => (hR _ (hxD n j)).trans (le_max_left R 0)) _ hC hper hΓ hW Θ Dset O trE2 kl₁ kl₂

/-- **`cor:verify`(b), information part, with (B2) literally as in the paper and Assumption C for small `h`.** -/
theorem cor_verify_b_periodic_B2_ev (hd : 0 < d) (Pat : PerPattern d p) (hD : Pat.Distinct) {Dd : Set E}
    (hDb : Bornology.IsBounded Dd) (hfr : volume (frontier Dd) = 0) (hD0 : 0 < (volume (closure Dd)).toReal)
    {CB : ℝ} (hCB : 0 ≤ CB)
    (hdf : ∀ x : E, DifferentiableAt ℝ (fun y => Real.exp (P.ℓ P.θ0 P.η0 y)) x)
    (hbf : ∀ x : E, ‖fderiv ℝ (fun y => Real.exp (P.ℓ P.θ0 P.η0 y)) x‖ ≤
      CB * (1 + ‖x‖)⁻¹ * Real.exp (P.ℓ P.θ0 P.η0 x))
    (hdg : ∀ a, ∀ x : E, DifferentiableAt ℝ (fun y => P.sc a y * Real.exp (P.ℓ P.θ0 P.η0 y)) x)
    (hbg : ∀ a, ∀ x : E, ‖fderiv ℝ (fun y => P.sc a y * Real.exp (P.ℓ P.θ0 P.η0 y)) x‖ ≤
      CB * wN (P.γ a) ‖x‖ * (1 + ‖x‖)⁻¹ * Real.exp (P.ℓ P.θ0 P.η0 x))
    (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → E) (hx : ∀ n, Function.Injective (x n)) (h : ℕ → ℝ)
    (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1) (hh0 : Tendsto h atTop (𝓝 0)) (r : ∀ n, Fin (K n) → Fin p)
    (lam : ∀ n, Fin (K n) → Fin d → ℤ) (hxe : ∀ n j, x n j = WithLp.toLp 2 (Pat.tpt (h n) (r n j) (lam n j)))
    (hxD : ∀ n j, x n j ∈ Dd)
    (hfull : ∀ n r₀ l, (WithLp.toLp 2 (Pat.tpt (h n) r₀ l) : E) ∈ interior Dd → ∃ j, r n j = r₀ ∧ lam n j = l)
    (hC : ∃ cA, 0 < cA ∧ ∀ᶠ n in atTop, ∀ a, cA * ∫ ω in Pat.cell (h n), wN (P.γ a) ‖(WithLp.toLp 2 ω : E)‖ ^ 2 ≤
      Pat.Iper (volume (closure Dd)).toReal (h n) P.f0R P.g0R a a)
    (hΔ : ∀ a, Tendsto (fun n => Pat.Iper (volume (closure Dd)).toReal (h n) P.f0R P.g0R a a ^ (-(1 : ℝ) / 2))
      atTop (𝓝 0))
    {Γ : Matrix (Fin q) (Fin q) ℝ} (hΓ : Γ.PosDef)
    (hW : ∀ a b, Tendsto (fun n => Pat.Iper (volume (closure Dd)).toReal (h n) P.f0R P.g0R a a ^ (-(1 : ℝ) / 2) *
      Pat.Iper (volume (closure Dd)).toReal (h n) P.f0R P.g0R a b *
      Pat.Iper (volume (closure Dd)).toReal (h n) P.f0R P.g0R b b ^ (-(1 : ℝ) / 2)) atTop (𝓝 (Γ a b)))
    (Θ : Set (Fin q → ℝ)) (Dset : Set E) (O : Opq (fun n => EuclideanSpace ℝ (Fin (K n))) q N)
    (trE2 kl₁ kl₂ : ℕ → (Fin q → ℝ) → ℝ) :
    (∀ a b, Tendsto (fun n => Pat.Iper (volume (closure Dd)).toReal (h n) P.f0R P.g0R a a ^ (-(1 : ℝ) / 2) *
      P.Iθ K x hx n a b * Pat.Iper (volume (closure Dd)).toReal (h n) P.f0R P.g0R b b ^ (-(1 : ℝ) / 2))
      atTop (𝓝 (Γ a b))) ∧
    InfoAss (P.model K x hx Θ Dset O trE2 kl₁ kl₂) := by
  obtain ⟨hdℓ, hbℓ, hds, hbs⟩ := P.B2_score_grad hCB hdf hbf hdg hbg
  have hCB' : 0 ≤ CB + P.Cℓ * CB := add_nonneg hCB (mul_nonneg P.Cℓ_nonneg hCB)
  have hbℓ' : ∀ x, ‖fderiv ℝ (P.ℓ P.θ0 P.η0) x‖ ≤ (CB + P.Cℓ * CB) / (1 + ‖x‖) := fun x =>
    (hbℓ x).trans (div_le_div_of_nonneg_right (by linarith [mul_nonneg P.Cℓ_nonneg hCB])
      (by have := norm_nonneg x; linarith))
  exact P.cor_verify_b_periodic_ev hd Pat hD hDb hfr hD0 hCB' hdℓ hbℓ' hds hbs K x hx h hh hh1 hh0 r lam hxe hxD
    hfull hC hΔ hΓ hW Θ Dset O trE2 kl₁ kl₂

/-- **`cor:verify`(b), information part, from the paper's assumptions only, Assumption C in the paper's form**
(`supp/part1.tex` l.444, for small `h`): full periodic design, `ass:B`(B2) as stated in the paper, `D` bounded with
nonempty interior and `|∂D| = 0` (`supp/notation.tex` l.3), Assumption C for `Ĩ^per_h` for small `h` with
`Δ_hĨ^per_hΔ_h → Γ^per ≻ 0`, jet orders `2γ_a ≤ d`; `Δ_h → 0` and `|D̄| > 0` are derived. -/
theorem cor_verify_b_periodic_paper_ev (hd : 0 < d) (Pat : PerPattern d p) (hD : Pat.Distinct) {Dd : Set E}
    (hDb : Bornology.IsBounded Dd) (hfr : volume (frontier Dd) = 0) (hDi : (interior Dd).Nonempty)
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
    (hC : ∃ cA, 0 < cA ∧ ∀ᶠ n in atTop, ∀ a, cA * ∫ ω in Pat.cell (h n), wN (P.γ a) ‖(WithLp.toLp 2 ω : E)‖ ^ 2 ≤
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
  P.cor_verify_b_periodic_B2_ev hd Pat hD hDb hfr (vol_closure_pos_of_interior hDb hDi) hCB hdf hbf hdg hbg K x hx
    h hh hh1 hh0 r lam hxe hxD hfull hC (P.hΔ_of_assC_ev hd Pat hh hh0 hγd hC) hΓ hW Θ Dset O trE2 kl₁ kl₂

/-- **`cor:verify`(b), information and identifiability, Assumption C for small `h`** (gradient form of (B2)).
`hLow` is the proof step of `supp/part1.tex` l.494-498, not a paper assumption (see `cor_verify_b_periodic_full`). -/
theorem cor_verify_b_periodic_full_ev [Nontrivial E] (hd : 0 < d) (Pat : PerPattern d p) (hD : Pat.Distinct)
    {Dd : Set E} (hDb : Bornology.IsBounded Dd) (hfr : volume (frontier Dd) = 0)
    (hD0 : 0 < (volume (closure Dd)).toReal)
    {CB : ℝ} (hCB : 0 ≤ CB) (hdℓ : ∀ x, DifferentiableAt ℝ (P.ℓ P.θ0 P.η0) x)
    (hbℓ : ∀ x, ‖fderiv ℝ (P.ℓ P.θ0 P.η0) x‖ ≤ CB / (1 + ‖x‖))
    (hds : ∀ a x, DifferentiableAt ℝ (P.sc a) x)
    (hbs : ∀ a x, ‖fderiv ℝ (P.sc a) x‖ ≤ CB * wN (P.γ a) ‖x‖ / (1 + ‖x‖))
    (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → E) (hx : ∀ n, Function.Injective (x n)) (h : ℕ → ℝ)
    (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1) (hh0 : Tendsto h atTop (𝓝 0)) (r : ∀ n, Fin (K n) → Fin p)
    (lam : ∀ n, Fin (K n) → Fin d → ℤ) (hxe : ∀ n j, x n j = WithLp.toLp 2 (Pat.tpt (h n) (r n j) (lam n j)))
    (hxD : ∀ n j, x n j ∈ Dd)
    (hfull : ∀ n r₀ l, (WithLp.toLp 2 (Pat.tpt (h n) r₀ l) : E) ∈ interior Dd → ∃ j, r n j = r₀ ∧ lam n j = l)
    (hC : ∃ cA, 0 < cA ∧ ∀ᶠ n in atTop, ∀ a, cA * ∫ ω in Pat.cell (h n), wN (P.γ a) ‖(WithLp.toLp 2 ω : E)‖ ^ 2 ≤
      Pat.Iper (volume (closure Dd)).toReal (h n) P.f0R P.g0R a a)
    (hΔ : ∀ a, Tendsto (fun n => Pat.Iper (volume (closure Dd)).toReal (h n) P.f0R P.g0R a a ^ (-(1 : ℝ) / 2))
      atTop (𝓝 0))
    {Γ : Matrix (Fin q) (Fin q) ℝ} (hΓ : Γ.PosDef)
    (hW : ∀ a b, Tendsto (fun n => Pat.Iper (volume (closure Dd)).toReal (h n) P.f0R P.g0R a a ^ (-(1 : ℝ) / 2) *
      Pat.Iper (volume (closure Dd)).toReal (h n) P.f0R P.g0R a b *
      Pat.Iper (volume (closure Dd)).toReal (h n) P.f0R P.g0R b b ^ (-(1 : ℝ) / 2)) atTop (𝓝 (Γ a b)))
    {Θ : Set (Fin q → ℝ)} (hΘU : Θ ⊆ P.U) (Dset : Set E) (O : Opq (fun n => EuclideanSpace ℝ (Fin (K n))) q N)
    (Bn : ℕ → (Fin q → ℝ) → ℝ)
    (hID : ∃ c C : ℝ, 0 < c ∧ ∀ᶠ n in atTop,
      ∀ u ∈ (P.model K x hx Θ Dset O (P.trG K x hx) (P.klG K x hx) (P.klM' K x hx)).Uθ n,
        c * ‖fun a => P.Δn K x hx n a /
          Pat.Iper (volume (closure Dd)).toReal (h n) P.f0R P.g0R a a ^ (-(1 : ℝ) / 2) * u a‖ ^ 2 - C ≤ Bn n u)
    (hLow : ∀ η : ℝ, 0 < η → ∃ c' C' : ℝ, 0 < c' ∧ ∀ᶠ n in atTop,
      ∀ u ∈ (P.model K x hx Θ Dset O (P.trG K x hx) (P.klG K x hx) (P.klM' K x hx)).Uθ n,
        c' * (Bn n u / 2 - η * ‖fun a => P.Δn K x hx n a /
          Pat.Iper (volume (closure Dd)).toReal (h n) P.f0R P.g0R a a ^ (-(1 : ℝ) / 2) * u a‖ ^ 2 - C') ≤
          P.trG K x hx n u) :
    (∀ a b, Tendsto (fun n => Pat.Iper (volume (closure Dd)).toReal (h n) P.f0R P.g0R a a ^ (-(1 : ℝ) / 2) *
      P.Iθ K x hx n a b * Pat.Iper (volume (closure Dd)).toReal (h n) P.f0R P.g0R b b ^ (-(1 : ℝ) / 2))
      atTop (𝓝 (Γ a b))) ∧
    InfoAss (P.model K x hx Θ Dset O (P.trG K x hx) (P.klG K x hx) (P.klM' K x hx)) ∧
    HK (P.model K x hx Θ Dset O (P.trG K x hx) (P.klG K x hx) (P.klM' K x hx)).R
      (P.model K x hx Θ Dset O (P.trG K x hx) (P.klG K x hx) (P.klM' K x hx)).Uθ := by
  have hper := P.gdPeriodicInfoConcl_fam_B2_ev Pat hD hDb hfr hD0 hCB hdℓ hbℓ hds hbs K x hx h hh hh0 r lam hxe
    hxD hfull hC hΔ hW
  obtain ⟨H1, H2⟩ := P.cor_verify_b_periodic_ev hd Pat hD hDb hfr hD0 hCB hdℓ hbℓ hds hbs K x hx h hh hh1 hh0 r
    lam hxe hxD hfull hC hΔ hΓ hW Θ Dset O (P.trG K x hx) (P.klG K x hx) (P.klM' K x hx)
  obtain ⟨cA, hcA, hCn⟩ := hC
  have hpos : ∀ᶠ n in atTop, ∀ a,
      0 < (Matrix.of fun a b => Pat.Iper (volume (closure Dd)).toReal (h n) P.f0R P.g0R a b) a a := by
    filter_upwards [hCn] with n hn a
    simp only [Matrix.of_apply]
    exact lt_of_lt_of_le (mul_pos hcA (Pat.integral_cell_pos (hh n) (P.γ_nonneg a))) (hn a)
  refine ⟨H1, H2, ?_⟩
  exact P.cor_verify_b_ident_per_ev K x hx hΘU Dset O _ hpos hper (by simpa only [Matrix.of_apply] using hW) Bn
    (by simpa only [Matrix.of_apply] using hID) (by simpa only [Matrix.of_apply] using hLow)

/-- **`cor:verify`(b), information and identifiability, paper form of the assumptions except `hLow`**: (B2) literal,
`D` bounded with nonempty interior and `|∂D| = 0`, Assumption C for small `h`, `2γ_a ≤ d` (`Δ_h → 0` derived).
`hLow` (l.494-498) is a proof step of the paper, still a hypothesis here. -/
theorem cor_verify_b_periodic_full_paper_ev [Nontrivial E] (hd : 0 < d) (Pat : PerPattern d p)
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
    (Bn : ℕ → (Fin q → ℝ) → ℝ)
    (hID : ∃ c C : ℝ, 0 < c ∧ ∀ᶠ n in atTop,
      ∀ u ∈ (P.model K x hx Θ Dset O (P.trG K x hx) (P.klG K x hx) (P.klM' K x hx)).Uθ n,
        c * ‖fun a => P.Δn K x hx n a /
          Pat.Iper (volume (closure Dd)).toReal (h n) P.f0R P.g0R a a ^ (-(1 : ℝ) / 2) * u a‖ ^ 2 - C ≤ Bn n u)
    (hLow : ∀ η : ℝ, 0 < η → ∃ c' C' : ℝ, 0 < c' ∧ ∀ᶠ n in atTop,
      ∀ u ∈ (P.model K x hx Θ Dset O (P.trG K x hx) (P.klG K x hx) (P.klM' K x hx)).Uθ n,
        c' * (Bn n u / 2 - η * ‖fun a => P.Δn K x hx n a /
          Pat.Iper (volume (closure Dd)).toReal (h n) P.f0R P.g0R a a ^ (-(1 : ℝ) / 2) * u a‖ ^ 2 - C') ≤
          P.trG K x hx n u) :
    (∀ a b, Tendsto (fun n => Pat.Iper (volume (closure Dd)).toReal (h n) P.f0R P.g0R a a ^ (-(1 : ℝ) / 2) *
      P.Iθ K x hx n a b * Pat.Iper (volume (closure Dd)).toReal (h n) P.f0R P.g0R b b ^ (-(1 : ℝ) / 2))
      atTop (𝓝 (Γ a b))) ∧
    InfoAss (P.model K x hx Θ Dset O (P.trG K x hx) (P.klG K x hx) (P.klM' K x hx)) ∧
    HK (P.model K x hx Θ Dset O (P.trG K x hx) (P.klG K x hx) (P.klM' K x hx)).R
      (P.model K x hx Θ Dset O (P.trG K x hx) (P.klG K x hx) (P.klM' K x hx)).Uθ := by
  obtain ⟨hdℓ, hbℓ, hds, hbs⟩ := P.B2_score_grad hCB hdf hbf hdg hbg
  have hCB' : 0 ≤ CB + P.Cℓ * CB := add_nonneg hCB (mul_nonneg P.Cℓ_nonneg hCB)
  have hbℓ' : ∀ x, ‖fderiv ℝ (P.ℓ P.θ0 P.η0) x‖ ≤ (CB + P.Cℓ * CB) / (1 + ‖x‖) := fun x =>
    (hbℓ x).trans (div_le_div_of_nonneg_right (by linarith [mul_nonneg P.Cℓ_nonneg hCB])
      (by have := norm_nonneg x; linarith))
  exact P.cor_verify_b_periodic_full_ev hd Pat hD hDb hfr (vol_closure_pos_of_interior hDb hDi) hCB' hdℓ hbℓ'
    hds hbs K x hx h hh hh1 hh0 r lam hxe hxD hfull hC (P.hΔ_of_assC_ev hd Pat hh hh0 hγd hC) hΓ hW hΘU Dset O Bn
    hID hLow

end MLEJets.Bridge.P1ScoreFamily

namespace MLEJets.Bridge.P1ScoreFamily

open Real MeasureTheory Filter Topology Matrix Set GaussianLean MLEJets.Periodic
open GaussianLean.Skeleton GaussianLean.Skeleton.LK

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] (P : P1ScoreFamily q N 1)

local notation "E1" => EuclideanSpace ℝ (Fin 1)

/-- **`cor:verify`(b) for the `p = 2` example, Assumption C only for small `h`** (`Δ_h → 0` derived). -/
theorem cor_verify_b_ex2_paper_ev {CB : ℝ} (hCB : 0 ≤ CB)
    (hdf : ∀ x : E1, DifferentiableAt ℝ (fun y => Real.exp (P.ℓ P.θ0 P.η0 y)) x)
    (hbf : ∀ x : E1, ‖fderiv ℝ (fun y => Real.exp (P.ℓ P.θ0 P.η0 y)) x‖ ≤
      CB * (1 + ‖x‖)⁻¹ * Real.exp (P.ℓ P.θ0 P.η0 x))
    (hdg : ∀ a, ∀ x : E1, DifferentiableAt ℝ (fun y => P.sc a y * Real.exp (P.ℓ P.θ0 P.η0 y)) x)
    (hbg : ∀ a, ∀ x : E1, ‖fderiv ℝ (fun y => P.sc a y * Real.exp (P.ℓ P.θ0 P.η0 y)) x‖ ≤
      CB * wN (P.γ a) ‖x‖ * (1 + ‖x‖)⁻¹ * Real.exp (P.ℓ P.θ0 P.η0 x))
    (hγd : ∀ a, 2 * P.γ a ≤ 1)
    (hC : ∃ cA, 0 < cA ∧ ∀ᶠ n in atTop, ∀ a, cA * ∫ ω in ex2.cell (exh n), wN (P.γ a) ‖(WithLp.toLp 2 ω : E1)‖ ^ 2 ≤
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
    InfoAss (P.model (fun n => n) exx (ex2_design_facts.2.2.2.1) Θ Dset O trE2 kl₁ kl₂) := by
  obtain ⟨hDb, hfr, hD0, hx, hxe, hxD, hfull⟩ := ex2_design_facts
  exact P.cor_verify_b_periodic_B2_ev one_pos ex2 ex2_distinct hDb hfr hD0 hCB hdf hbf hdg hbg (fun n => n) exx
    ex2_design_facts.2.2.2.1 exh exh_pos exh_le_one exh_tendsto exr exlam hxe hxD hfull hC
    (P.hΔ_of_assC_ev one_pos ex2 exh_pos exh_tendsto (fun a => by exact_mod_cast hγd a) hC) hΓ hW Θ Dset O
    trE2 kl₁ kl₂

end MLEJets.Bridge.P1ScoreFamily
