import MLEJets.NlBetaAffFarFR1

/-!
# A two-parameter affine-near-`β₀` link: identity on `[β₀ − h, ∞)` for any `h < β₀ − β₋`

Paper: `supp/part2.tex`, `thm:part2`(c): the far-region `β`-range is any compact `[β₋, β₊]` with `β₋ > d/2`.

`affLinkData hmβ` (`NlBetaMaternAff`) is the identity on `[β₀ − h, ∞)` with `h = (β₀ − β_m)/2` only: the
exponential tail has gap `h` to its floor `β_m`. So with `d < 2β_m` the box radius is `B₁ ≤ h < (β₀ − d/2)/2`.
Here the tail gap `g = β₀ − h − β_m` is decoupled from `h`:

  `b(β) = β` for `β ≥ c := β₀ − h`,  `b(β) = β_m + g·exp((β − c)/g)` for `β < c`,

`C¹` at `c`, `b > β_m`. For any `B₁ < β₀ − d/2` there are `β_m > d/2` and `h ≥ B₁` with `β_m < β₀ − h`.

* `affLinkW`, `affLinkWD`, `hasDerivAt_affLinkW` (general);
* **`affLinkDataW`**: the link data, `affLinkDataW_b_of_le` (identity on `[β₀ − h, ∞)`);
* `affLinkW_half`: at `h = (β₀ − β_m)/2` it is `affLink` (so `affLinkData` is the special case);
* **`affLinkW_exists`**: `B₁ < β₀ − d/2` gives admissible `(β_m, h)` with `B₁ ≤ h`;
* **`linkNlBeta_ratio_id`**: the exp-linear ratio on the half-space `Δ₁u₁ ≥ −h`, for ANY link that is the identity
  on `[β₀ − h, ∞)` (variant of `affNlBeta_ratio`);
* **`linkK_farCov_Sig_expFam`**: the raw-coordinate far covariance for any such link (variant of
  `affK_farCov_Sig_expFam`, half-space `Δ₁u₁ ≥ −h`).
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBeta

open MeasureTheory Filter Topology Set GaussianLean GaussianLean.Skeleton MLEJets.Bridge MLEJets.FarBlocks

/-- **Two-parameter affine-near link**: identity on `[c, ∞)`, `βm + (c−βm)exp((β−c)/(c−βm))` below. -/
def affLinkW (c βm β : ℝ) : ℝ :=
  if c ≤ β then β else βm + (c - βm) * Real.exp ((β - c) / (c - βm))

/-- Its derivative. -/
def affLinkWD (c βm β : ℝ) : ℝ := if c ≤ β then 1 else Real.exp ((β - c) / (c - βm))

lemma affLinkW_of_le {c βm β : ℝ} (hb : c ≤ β) : affLinkW c βm β = β := by simp [affLinkW, hb]

lemma affLinkWD_of_le {c βm β : ℝ} (hb : c ≤ β) : affLinkWD c βm β = 1 := by simp [affLinkWD, hb]

lemma hasDerivAt_affLinkW_tail {c βm : ℝ} (hg : 0 < c - βm) (β : ℝ) :
    HasDerivAt (fun x => βm + (c - βm) * Real.exp ((x - c) / (c - βm))) (Real.exp ((β - c) / (c - βm))) β := by
  have h1 : HasDerivAt (fun x : ℝ => (x - c) / (c - βm)) (1 / (c - βm)) β := by
    simpa using ((hasDerivAt_id β).sub_const c).div_const (c - βm)
  have h2 := (h1.exp.const_mul (c - βm)).const_add βm
  convert h2 using 1
  field_simp

lemma hasDerivAt_affLinkW {c βm : ℝ} (hg : βm < c) (β : ℝ) :
    HasDerivAt (affLinkW c βm) (affLinkWD c βm β) β := by
  have hg' : 0 < c - βm := by linarith
  rcases lt_trichotomy β c with hlt | heq | hgt
  · have hev : affLinkW c βm =ᶠ[𝓝 β] fun x => βm + (c - βm) * Real.exp ((x - c) / (c - βm)) := by
      filter_upwards [Iio_mem_nhds hlt] with x hx
      simp [affLinkW, not_le.2 (show x < c from hx)]
    rw [show affLinkWD c βm β = Real.exp ((β - c) / (c - βm)) by simp [affLinkWD, not_le.2 hlt]]
    exact (hasDerivAt_affLinkW_tail hg' β).congr_of_eventuallyEq hev
  · subst heq
    rw [affLinkWD_of_le le_rfl]
    have hR : HasDerivWithinAt (affLinkW β βm) 1 (Ici β) β :=
      (hasDerivAt_id β).hasDerivWithinAt.congr (fun y hy => affLinkW_of_le hy) (affLinkW_of_le le_rfl)
    have hL : HasDerivWithinAt (affLinkW β βm) 1 (Iic β) β := by
      have ht := (hasDerivAt_affLinkW_tail hg' β).hasDerivWithinAt (s := Iic β)
      rw [sub_self, zero_div, Real.exp_zero] at ht
      refine ht.congr (fun y hy => ?_) ?_
      · rcases eq_or_lt_of_le (show y ≤ β from hy) with he | hl
        · rw [he, affLinkW_of_le le_rfl, sub_self, zero_div, Real.exp_zero]; ring
        · simp [affLinkW, not_le.2 hl]
      · rw [affLinkW_of_le le_rfl, sub_self, zero_div, Real.exp_zero]; ring
    have := hL.union hR
    rwa [Iic_union_Ici, hasDerivWithinAt_univ] at this
  · have hev : affLinkW c βm =ᶠ[𝓝 β] fun x => x := by
      filter_upwards [Ioi_mem_nhds hgt] with x hx
      exact affLinkW_of_le (le_of_lt hx)
    rw [affLinkWD_of_le hgt.le]
    exact (hasDerivAt_id β).congr_of_eventuallyEq hev

/-- **The two-parameter affine-near-`β₀` link data**: identity on `[β₀ − h, ∞)`, floor `β_m < β₀ − h`. -/
def affLinkDataW {βm β0 h : ℝ} (hh : 0 ≤ h) (hmh : βm < β0 - h) : SmLinkData βm β0 where
  b := affLinkW (β0 - h) βm
  bD := affLinkWD (β0 - h) βm
  deriv := hasDerivAt_affLinkW hmh
  self := affLinkW_of_le (by linarith)
  D_self := affLinkWD_of_le (by linarith)
  lt β := by
    unfold affLinkW
    split_ifs with hb
    · linarith
    · have := Real.exp_pos ((β - (β0 - h)) / (β0 - h - βm))
      have : 0 < β0 - h - βm := by linarith
      nlinarith
  mono := by
    refine monotone_of_deriv_nonneg ?_ ?_
    · exact fun x => (hasDerivAt_affLinkW hmh x).differentiableAt
    · intro x
      rw [(hasDerivAt_affLinkW hmh x).deriv]
      unfold affLinkWD; split_ifs <;> positivity
  D_pos β := by unfold affLinkWD; split_ifs <;> positivity
  D_mono := by
    intro x y hxy
    unfold affLinkWD
    have hg : 0 < β0 - h - βm := by linarith
    split_ifs with hx hy hy
    · exact le_rfl
    · exact absurd (hx.trans hxy) hy
    · rw [← Real.exp_zero]
      exact Real.exp_le_exp.2 (div_nonpos_of_nonpos_of_nonneg (by linarith) hg.le)
    · exact Real.exp_le_exp.2 (div_le_div_of_nonneg_right (by linarith) hg.le)

lemma affLinkDataW_b_of_le {βm β0 h : ℝ} (hh : 0 ≤ h) (hmh : βm < β0 - h) {β : ℝ} (hb : β0 - h ≤ β) :
    (affLinkDataW hh hmh).b β = β := affLinkW_of_le hb


/-- **Parameters of the two-parameter link** bundled as data (so they are found by unification): the identity
radius `h > 0` and `β_m < β₀ − h`. -/
structure WPar (βm β0 : ℝ) where
  h : ℝ
  pos : 0 < h
  lt : βm < β0 - h

/-- The link data of `WPar`. -/
def WPar.data {βm β0 : ℝ} (W : WPar βm β0) : SmLinkData βm β0 := affLinkDataW W.pos.le W.lt

lemma WPar.data_b_of_le {βm β0 : ℝ} (W : WPar βm β0) {β : ℝ} (hb : β0 - W.h ≤ β) : W.data.b β = β :=
  affLinkW_of_le hb

/-- `WPar` for any `B₁ < β₀ − d/2`: `h = B₁`, `β_m = (d/2 + β₀ − B₁)/2 > d/2`. -/
def WPar.ofB1 (d β0 B1 : ℝ) (hB1 : 0 < B1) (h : d < 2 * (β0 - B1)) : WPar ((d / 2 + (β0 - B1)) / 2) β0 :=
  ⟨B1, hB1, by linarith⟩

/-- At `h = (β₀ − β_m)/2` the two-parameter link is `affLink`: `affLinkData` is the special case. -/
lemma affLinkW_half {βm β0 : ℝ} (hmβ : βm < β0) :
    affLinkW (β0 - (β0 - βm) / 2) βm = affLink ((β0 - βm) / 2) β0 := by
  funext β
  unfold affLinkW affLink
  split_ifs with h1
  · rfl
  · have e : β0 - (β0 - βm) / 2 - βm = (β0 - βm) / 2 := by ring
    rw [e]; ring

/-- **Admissible parameters for any `B₁ < β₀ − d/2`**: there are `β_m` with `d < 2β_m` and `h = B₁` with
`β_m < β₀ − h`. So the identity region of `affLinkDataW` covers `[β₀ − B₁, ∞)`. -/
lemma affLinkW_exists {d β0 B1 : ℝ} (hB1 : 0 ≤ B1) (h : d < 2 * (β0 - B1)) :
    ∃ βm : ℝ, d < 2 * βm ∧ βm < β0 - B1 ∧ βm < β0 :=
  ⟨(d / 2 + (β0 - B1)) / 2, by linarith, by linarith, by linarith⟩

variable {d : ℕ} {r : ℕ} (a : P2Vec r → ℝ) {βm β0 : ℝ} (B : SmLinkData βm β0) (ha : ∀ η, 0 < a η)
  (hdm : (d : ℝ) < 2 * βm) (hmβ : βm < β0) (τ0 : ℝ) (η0 : P2Vec r)

/-- **The exp-linear ratio for any link that is the identity on `[β₀ − h, ∞)`** (variant of `affNlBeta_ratio`). -/
theorem linkNlBeta_ratio_id {h : ℝ} (hid : ∀ β, β0 - h ≤ β → B.b β = β) (L : ℕ → ℝ) (Δ : ℕ → Fin (2 + 1) → ℝ)
    (n : ℕ) (u : P2Vec (2 + 1)) (ω : EuclideanSpace ℝ (Fin d)) (hu : -h ≤ Δ n 1 * u 1) :
    Real.exp ((linkNlBeta a B ha hdm hmβ τ0 η0).ℓ ((linkNlBeta a B ha hdm hmβ τ0 η0).cpt L Δ n u) η0 ω) /
        (linkNlBeta a B ha hdm hmβ τ0 η0).f0 ω =
      Real.exp (linG (Δ n 0) (Δ n 1 * (2 * L n - Real.log (a η0 + ‖ω‖ ^ 2))) (fun i => u i)) := by
  rw [linkNlBeta_ratio]
  rw [hid _ (by linarith)]
  congr 1
  simp only [linG]
  ring

/-- **The raw-coordinate far covariance for any link that is the identity on `[β₀ − h, ∞)`** (variant of
`affK_farCov_Sig_expFam`, half-space `Δ₁u₁ ≥ −h`). -/
theorem linkK_farCov_Sig_expFam {h : ℝ} (hid : ∀ β, β0 - h ≤ β → B.b β = β) (L : ℕ → ℝ) (K : ℕ → ℕ)
    (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (n : ℕ) (u : Fin (2 + 1) → ℝ)
    (hu : -h ≤ (linkNlBeta a B ha hdm hmβ τ0 η0).natΔ L K xd σ0sq n 1 * u 1) :
    @Eq (Matrix (Fin (K n)) (Fin (K n)) ℝ)
      (((linkNlBeta a B ha hdm hmβ τ0 η0).noisyCov L K xd ((linkNlBeta a B ha hdm hmβ τ0 η0).natΔ L K xd σ0sq)
        ((linkNlBeta a B ha hdm hmβ τ0 η0).natΔ_pos L K xd σ0sq) σ0sq hσ).toGauss.farCov.Sig n u η0)
      (specCov volume (xd n) (expFam (linkNlBeta a B ha hdm hmβ τ0 η0).f0 (affPsi a η0 L n)
        (affRaw ((linkNlBeta a B ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) σ0sq n u)) +
      (affRaw ((linkNlBeta a B ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) σ0sq n u 2) • 1) := by
  set P := linkNlBeta a B ha hdm hmβ τ0 η0
  set Δ := P.natΔ L K xd σ0sq
  have hf0 : ∀ ω, 0 < P.f0 ω := fun ω => Real.exp_pos _
  show specCov volume (xd n) (fun ω => Real.exp (P.ℓ (P.cpt L Δ n (WithLp.toLp 2 u)) η0 ω)) +
      (σ0sq * Real.exp (Δ n (Fin.last 2) * u (Fin.last 2) / σ0sq)) • 1 = _
  congr 2
  · funext ω
    have h := linkNlBeta_ratio_id a B ha hdm hmβ τ0 η0 hid L Δ n (WithLp.toLp 2 u) ω hu
    rw [div_eq_iff (hf0 ω).ne'] at h
    rw [h, expFam, Fin.sum_univ_three]
    simp only [affRaw, affPsi, linG, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    rw [mul_comm (P.f0 ω)]
    congr 2
    ring

/-- The `affLinkDataW` instance of `linkK_farCov_Sig_expFam`: half-space `Δ₁u₁ ≥ −h` for any `h < β₀ − β_m`. -/
theorem affWK_farCov_Sig_expFam {h : ℝ} (hh : 0 ≤ h) (hmh : βm < β0 - h) (L : ℕ → ℝ) (K : ℕ → ℕ)
    (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (n : ℕ) (u : Fin (2 + 1) → ℝ)
    (hu : -h ≤ (linkNlBeta a (affLinkDataW hh hmh) ha hdm hmβ τ0 η0).natΔ L K xd σ0sq n 1 * u 1) :
    @Eq (Matrix (Fin (K n)) (Fin (K n)) ℝ)
      (((linkNlBeta a (affLinkDataW hh hmh) ha hdm hmβ τ0 η0).noisyCov L K xd
        ((linkNlBeta a (affLinkDataW hh hmh) ha hdm hmβ τ0 η0).natΔ L K xd σ0sq)
        ((linkNlBeta a (affLinkDataW hh hmh) ha hdm hmβ τ0 η0).natΔ_pos L K xd σ0sq) σ0sq hσ).toGauss.farCov.Sig
          n u η0)
      (specCov volume (xd n) (expFam (linkNlBeta a (affLinkDataW hh hmh) ha hdm hmβ τ0 η0).f0 (affPsi a η0 L n)
        (affRaw ((linkNlBeta a (affLinkDataW hh hmh) ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) σ0sq n u)) +
      (affRaw ((linkNlBeta a (affLinkDataW hh hmh) ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) σ0sq n u 2) • 1) :=
  linkK_farCov_Sig_expFam a (affLinkDataW hh hmh) ha hdm hmβ τ0 η0
    (fun β hb => affLinkDataW_b_of_le hh hmh hb) L K xd σ0sq hσ n u hu

end MLEJets.NlBeta
