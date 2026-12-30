import MLEJets.Bridge.P1CorVerifyPeriodicHloDiag

/-!
# `cor:verify`(b), periodic designs, part 72: `GdPeriodicInfoConcl` and the information part of `cor:verify`(b)

Paper: `supp/part1.tex`, `thm:gdperiodic` (l.443-448) and its proof of the information part (l.450-486);
`cor:verify`(b) (l.251-252), proof in `sec:gdperiodic`.

* `rpow_neg_half_sq_mul`: `(x^{-1/2})²x = 1` (`x > 0`);
* **`hlo_diag_fam_qbil`**: the hypothesis `hlo` of `gdPeriodicInfoConcl_of_diag_lower_fam`, from `hlo_diag_fam`;
* **`gdPeriodicInfoConcl_fam`**: `Δ_h(I_h − Ĩ^per_h)Δ_h → 0` (`thm:gdperiodic`, information part) for the full periodic
  design `T_h = {h(x_r + λ)} ∩ D`, under Assumption C for `Ĩ^per_h` and `ass:B` ((B1) `hslow`, (B2) `hsoscR`);
* **`gdPeriodicInfoConcl_fam_B2`**: the same with (B2) in gradient form (`|∇ℓ| ≤ C/(1+|ω|)`, i.e.
  `|∇f₀| ≤ C(1+|ω|)^{-1}f₀`, and `|∇s_a| ≤ Cw_a(|ω|)/(1+|ω|)`), via `hslow_of_fderiv_le`, `hsoscRel_of_fderiv_le`;
* **`cor_verify_b_periodic`**: `cor:verify`(b), information part: `Δ_hI_hΔ_h → Γ^per` and `ass:info`, for the full
  periodic design, from the paper's assumptions (with `cor_verify_b_info_per`).

The hypotheses taken from the paper: full periodic design (`hxe`, `hxD`, `hfull`: `supp/part1.tex` l.434), Assumption C
for `Ĩ^per` (`hC`, l.444: `Ĩ^per_{h,jj} ≥ c∫_{C_{h,Λ}}m_j²`), `Δ_hĨ^per_hΔ_h → Γ^per ≻ 0` (`hW`, `hΓ`, l.445),
`Δ_h → 0` (`hΔ`; `supp/part3.tex` l.60-62), `ass:B` (B1)-(B2) (`supp/part3.tex` l.40; the (B2) bound on the score is
stated for `∇s_a`, which (B2) implies through `∇s_a = ∇∂_af/f − s_a∇f/f` and `|s_a| ≤ C_ℓw_a`: this last step is not
formalised here), `D` bounded with `|∂D| = 0` and `|D̄| > 0`, `0 < h_n ≤ 1`, `h_n → 0`.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.Periodic

lemma rpow_neg_half_sq_mul {x : ℝ} (hx : 0 < x) : (x ^ (-(1 : ℝ) / 2)) ^ 2 * x = 1 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]
  norm_num
  rw [Real.rpow_neg_one]; exact inv_mul_cancel₀ hx.ne'

end MLEJets.Periodic

namespace MLEJets.Bridge.P1ScoreFamily

open Real MeasureTheory Filter Topology Matrix Set GaussianLean MLEJets.Periodic

variable {d : ℕ} {q p : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] (P : P1ScoreFamily q N d)

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **The lower half on the diagonal in the form of `gdPeriodicInfoConcl_of_diag_lower_fam`.** -/
theorem hlo_diag_fam_qbil (Pat : PerPattern d p) (hD : Pat.Distinct) {Dd : Set E}
    (hDb : Bornology.IsBounded Dd) (hfr : volume (frontier Dd) = 0) (hD0 : 0 < (volume (closure Dd)).toReal)
    (hslow : ∀ R η : ℝ, 0 < η → ∃ ρ : ℝ, ∀ ξ : E, ρ ≤ ‖ξ‖ → ∀ ζ, ‖ζ‖ ≤ R →
      P.f0R (WithLp.ofLp ξ) ≤ (1 + η) * P.f0R (WithLp.ofLp (ξ - ζ)))
    (hsoscR : ∀ a, ∀ R ε : ℝ, 0 < ε → ∃ ρ : ℝ, ∀ ξ : E, ρ ≤ ‖ξ‖ → ∀ ζ : E, ‖ζ‖ ≤ R →
      |P.sc a (ξ + ζ) - P.sc a ξ| ≤ ε * wN (P.γ a) ‖ξ‖)
    (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → E) (hx : ∀ n, Function.Injective (x n)) (h : ℕ → ℝ)
    (hh : ∀ n, 0 < h n) (hh0 : Tendsto h atTop (𝓝 0)) (r : ∀ n, Fin (K n) → Fin p)
    (lam : ∀ n, Fin (K n) → Fin d → ℤ) (hxe : ∀ n j, x n j = WithLp.toLp 2 (Pat.tpt (h n) (r n j) (lam n j)))
    (hfull : ∀ n r₀ l, (WithLp.toLp 2 (Pat.tpt (h n) r₀ l) : E) ∈ interior Dd → ∃ j, r n j = r₀ ∧ lam n j = l)
    (hC : ∃ cA, 0 < cA ∧ ∀ n a, cA * ∫ ω in Pat.cell (h n), wN (P.γ a) ‖(WithLp.toLp 2 ω : E)‖ ^ 2 ≤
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
    ⟨cA, hcA, Eventually.of_forall fun n => hCn n c⟩
  filter_upwards [P.hlo_diag_fam Pat hD hDb hfr hD0 hslow hsoscR K x hx h hh hh0 r lam hxe hfull c hC' (hΔ c) ε hε]
    with n hn
  rw [qbil_diag_scale, qbil_diag_scale, Matrix.of_apply]
  set It := Pat.Iper (volume (closure Dd)).toReal (h n) P.f0R P.g0R c c
  have hIt : 0 < It := lt_of_lt_of_le (mul_pos hcA (Pat.integral_cell_pos (hh n) (P.γ_nonneg c))) (hCn n c)
  have h1 := rpow_neg_half_sq_mul hIt
  have hw : 0 ≤ (It ^ (-(1 : ℝ) / 2)) ^ 2 := sq_nonneg _
  have h2 := mul_le_mul_of_nonneg_left hn hw
  have e : (It ^ (-(1 : ℝ) / 2)) ^ 2 * ((1 - ε) * It) = 1 - ε := by
    rw [mul_left_comm, h1, mul_one]
  rw [h1]
  linarith

/-- **`thm:gdperiodic`, information part**: `Δ_h(I_h − Ĩ^per_h)Δ_h → 0` for the full periodic design, under
Assumption C for `Ĩ^per_h` and `ass:B`. -/
theorem gdPeriodicInfoConcl_fam (Pat : PerPattern d p) (hD : Pat.Distinct) {Dd : Set E}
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
    (hC : ∃ cA, 0 < cA ∧ ∀ n a, cA * ∫ ω in Pat.cell (h n), wN (P.γ a) ‖(WithLp.toLp 2 ω : E)‖ ^ 2 ≤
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
    (P.hlo_diag_fam_qbil Pat hD hDb hfr hD0 hslow hsoscR K x hx h hh hh0 r lam hxe hfull hC hΔ)

/-- **`thm:gdperiodic`, information part, with `ass:B`(B2) in gradient form**: `|∇ℓ| ≤ C/(1+|ω|)` (the bound
`|∇f₀| ≤ C(1+|ω|)^{-1}f₀`, `f₀ = e^ℓ`) and `|∇s_a| ≤ Cw_a(|ω|)/(1+|ω|)` replace `hslow`, `hsoscR`. -/
theorem gdPeriodicInfoConcl_fam_B2 (Pat : PerPattern d p) (hD : Pat.Distinct) {Dd : Set E}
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
    (hC : ∃ cA, 0 < cA ∧ ∀ n a, cA * ∫ ω in Pat.cell (h n), wN (P.γ a) ‖(WithLp.toLp 2 ω : E)‖ ^ 2 ≤
      Pat.Iper (volume (closure Dd)).toReal (h n) P.f0R P.g0R a a)
    (hΔ : ∀ a, Tendsto (fun n => Pat.Iper (volume (closure Dd)).toReal (h n) P.f0R P.g0R a a ^ (-(1 : ℝ) / 2))
      atTop (𝓝 0))
    {Γ : Matrix (Fin q) (Fin q) ℝ}
    (hW : ∀ a b, Tendsto (fun n => Pat.Iper (volume (closure Dd)).toReal (h n) P.f0R P.g0R a a ^ (-(1 : ℝ) / 2) *
      Pat.Iper (volume (closure Dd)).toReal (h n) P.f0R P.g0R a b *
      Pat.Iper (volume (closure Dd)).toReal (h n) P.f0R P.g0R b b ^ (-(1 : ℝ) / 2)) atTop (𝓝 (Γ a b))) :
    GdPeriodicInfoConcl (P.Iθ K x hx)
      (fun n => Matrix.of fun a b => Pat.Iper (volume (closure Dd)).toReal (h n) P.f0R P.g0R a b) :=
  P.gdPeriodicInfoConcl_fam Pat hD hDb hfr hD0 (P.hslow_of_fderiv_le hCB hdℓ hbℓ)
    (P.hsoscRel_of_fderiv_le hCB hds hbs) K x hx h hh hh0 r lam hxe hxD hfull hC hΔ hW

open GaussianLean.Skeleton GaussianLean.Skeleton.LK in
/-- **`cor:verify`(b), information part, at paper level** (`supp/part1.tex` l.251-252, `thm:gdperiodic`): for the
full periodic design `T_h = {h(x_r + λ)} ∩ D` of a periodic pattern (`0 < h_n ≤ 1`, `h_n → 0`), under `ass:B`
((B1)-(B2) in gradient form), Assumption C for `Ĩ^per_h` with `Δ_hĨ^per_hΔ_h → Γ^per ≻ 0` and `Δ_h → 0`:
`Δ_hI_hΔ_h → Γ^per` and `ass:info` holds. -/
theorem cor_verify_b_periodic (hd : 0 < d) (Pat : PerPattern d p) (hD : Pat.Distinct) {Dd : Set E}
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
    (hC : ∃ cA, 0 < cA ∧ ∀ n a, cA * ∫ ω in Pat.cell (h n), wN (P.γ a) ‖(WithLp.toLp 2 ω : E)‖ ^ 2 ≤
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
  have hper := P.gdPeriodicInfoConcl_fam_B2 Pat hD hDb hfr hD0 hCB hdℓ hbℓ hds hbs K x hx h hh hh0 r lam hxe hxD
    hfull hC hΔ hW
  obtain ⟨R, hR⟩ := hDb.exists_norm_le
  have hin : ∀ n j, ∃ r' k, WithLp.ofLp (x n j) = h n • (Pat.x r' + Pat.B *ᵥ intVec k) :=
    fun n j => ⟨r n j, lam n j, by rw [hxe n j]; rfl⟩
  exact P.cor_verify_b_info_per hd Pat K x hx h hh hh1 (le_max_right R 0) hin
    (fun n j => (hR _ (hxD n j)).trans (le_max_left R 0)) _ hC hper hΓ hW Θ Dset O trE2 kl₁ kl₂

open GaussianLean.Skeleton GaussianLean.Skeleton.LK in
/-- **`cor:verify`(b) at paper level, information and identifiability** (`supp/part1.tex` l.251-252, l.494-499):
`cor_verify_b_periodic` (information part, from the paper's assumptions) together with `cor_verify_b_ident_per`.
For `ass:ident` the hypotheses are the identifiability condition of `thm:gdperiodic` (`hD`, the analogue of
Assumption D, a hypothesis of the paper) and **`hLow`, the lower half of the information argument applied to
`r_ϑ = f_ϑ/f_{ϑ₀} − 1` (l.494-498), which is a proof step of the paper not formalised here** (it needs the taper
bound of `hlo_diag_fam` uniformly over `ϑ ∈ U_n`). -/
theorem cor_verify_b_periodic_full [Nontrivial E] (hd : 0 < d) (Pat : PerPattern d p) (hD : Pat.Distinct)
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
    (hC : ∃ cA, 0 < cA ∧ ∀ n a, cA * ∫ ω in Pat.cell (h n), wN (P.γ a) ‖(WithLp.toLp 2 ω : E)‖ ^ 2 ≤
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
  have hper := P.gdPeriodicInfoConcl_fam_B2 Pat hD hDb hfr hD0 hCB hdℓ hbℓ hds hbs K x hx h hh hh0 r lam hxe hxD
    hfull hC hΔ hW
  obtain ⟨H1, H2⟩ := P.cor_verify_b_periodic hd Pat hD hDb hfr hD0 hCB hdℓ hbℓ hds hbs K x hx h hh hh1 hh0 r lam
    hxe hxD hfull hC hΔ hΓ hW Θ Dset O (P.trG K x hx) (P.klG K x hx) (P.klM' K x hx)
  obtain ⟨cA, hcA, hCn⟩ := hC
  have hpos : ∀ n a, 0 < (Matrix.of fun a b => Pat.Iper (volume (closure Dd)).toReal (h n) P.f0R P.g0R a b) a a :=
    fun n a => by
      simp only [Matrix.of_apply]
      exact lt_of_lt_of_le (mul_pos hcA (Pat.integral_cell_pos (hh n) (P.γ_nonneg a))) (hCn n a)
  refine ⟨H1, H2, ?_⟩
  exact P.cor_verify_b_ident_per K x hx hΘU Dset O _ hpos hper (by simpa only [Matrix.of_apply] using hW) Bn
    (by simpa only [Matrix.of_apply] using hID) (by simpa only [Matrix.of_apply] using hLow)

end MLEJets.Bridge.P1ScoreFamily
