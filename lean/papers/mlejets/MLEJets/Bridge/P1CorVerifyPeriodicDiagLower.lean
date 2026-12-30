import MLEJets.Bridge.P1CorVerifyPeriodicCellEnv

/-!
# `cor:verify`(b), periodic designs, part 63: the lower half is needed only on the diagonal

Paper: `supp/part1.tex`, proof of `thm:gdperiodic` (end of the information part, "which gives
`liminf Δ_h(I_h − Ĩ^per_h)Δ_h ≥ 0` as quadratic forms"). With the upper half (`upper_limsup`: `Q_I(Δu) ≤ (1+ε)Q_Ĩ(Δu)
+ ε` eventually, for every `u`), the normalised difference `M_n = Δ_n(I_n − Ĩ_n)Δ_n` is asymptotically negative
semidefinite; a symmetric matrix that is asymptotically `≤ 0` and has diagonal tending to `0` tends to `0` (polarise with
`e_a ± e_b`). So the lower half is only needed for `u = e_a`, i.e. for the *fixed* score `g = ∂_af₀` (`v = Δ_{n,a}e_a`
is a fixed direction, and the trace is homogeneous of degree 2 in `g`). This removes the need for bounds uniform in the
direction of `v = Δ_nu` (which varies with `n`), and the taper bound (with constants depending on `g`) applies to each
of the `q` fixed functions `g = ∂_af₀`.

* `qbil_neg_right`, `qbil_neg_neg`;
* **`gdPeriodicInfoConcl_of_diag_lower`**: abstract version (upper half for all `u`, lower half on the diagonal,
  `Q_Ĩ(Δu)` eventually bounded);
* **`gdPeriodicInfoConcl_of_diag_lower_fam`** (`P1ScoreFamily`): `gdPeriodicInfoConcl_of_lower` with `hlo` only for
  `u = e_a`.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.Periodic

open Filter Topology Matrix

variable {q : ℕ}

lemma qbil_neg_right (M : Matrix (Fin q) (Fin q) ℝ) (u v : Fin q → ℝ) : qbil M u (-v) = -qbil M u v := by
  unfold qbil; simp only [Pi.neg_apply, mul_neg, neg_mul, Finset.sum_neg_distrib]

lemma qbil_neg_neg (M : Matrix (Fin q) (Fin q) ℝ) (v : Fin q → ℝ) : qbil M (-v) (-v) = qbil M v v := by
  unfold qbil; simp only [Pi.neg_apply, neg_mul_neg]

/-- **The lower half on the diagonal suffices.** With `Δ_{n,a} = Ĩ_{n,aa}^{-1/2}`, `I_n`, `Ĩ_n` symmetric: if for every
`u` and `ε > 0` eventually `Q_I(Δ_nu) ≤ (1+ε)Q_Ĩ(Δ_nu) + ε`, for every `a` and `ε > 0` eventually
`(1−ε)Q_Ĩ(Δ_ne_a) − ε ≤ Q_I(Δ_ne_a)`, and `Q_Ĩ(Δ_nu)` is eventually bounded, then `Δ_n(I_n − Ĩ_n)Δ_n → 0`. -/
theorem gdPeriodicInfoConcl_of_diag_lower (I It : ℕ → Matrix (Fin q) (Fin q) ℝ)
    (hI : ∀ n, (I n)ᵀ = I n) (hIt : ∀ n, (It n)ᵀ = It n)
    (hup : ∀ u : Fin q → ℝ, ∀ ε > 0, ∀ᶠ n in atTop,
      qbil (I n) (fun a => It n a a ^ (-(1 : ℝ) / 2) * u a) (fun a => It n a a ^ (-(1 : ℝ) / 2) * u a) ≤
      (1 + ε) * qbil (It n) (fun a => It n a a ^ (-(1 : ℝ) / 2) * u a) (fun a => It n a a ^ (-(1 : ℝ) / 2) * u a) + ε)
    (hlo : ∀ c : Fin q, ∀ ε > 0, ∀ᶠ n in atTop,
      (1 - ε) * qbil (It n) (fun a => It n a a ^ (-(1 : ℝ) / 2) * (Pi.single c (1 : ℝ) : Fin q → ℝ) a)
          (fun a => It n a a ^ (-(1 : ℝ) / 2) * (Pi.single c (1 : ℝ) : Fin q → ℝ) a) - ε ≤
      qbil (I n) (fun a => It n a a ^ (-(1 : ℝ) / 2) * (Pi.single c (1 : ℝ) : Fin q → ℝ) a)
        (fun a => It n a a ^ (-(1 : ℝ) / 2) * (Pi.single c (1 : ℝ) : Fin q → ℝ) a))
    (hbd : ∀ u : Fin q → ℝ, ∃ Bd, ∀ᶠ n in atTop,
      |qbil (It n) (fun a => It n a a ^ (-(1 : ℝ) / 2) * u a) (fun a => It n a a ^ (-(1 : ℝ) / 2) * u a)| ≤ Bd) :
    GdPeriodicInfoConcl I It := by
  set M : ℕ → Matrix (Fin q) (Fin q) ℝ := fun n => Matrix.of fun a b =>
    It n a a ^ (-(1 : ℝ) / 2) * (I n a b - It n a b) * It n b b ^ (-(1 : ℝ) / 2) with hMdef
  have hMs : ∀ n, (M n)ᵀ = M n := by
    intro n; ext a b
    have h1 := congrFun (congrFun (hI n) a) b
    have h2 := congrFun (congrFun (hIt n) a) b
    simp only [Matrix.transpose_apply] at h1 h2
    simp only [hMdef, Matrix.transpose_apply, Matrix.of_apply, h1, h2]; ring
  have hid : ∀ n u, qbil (M n) u u =
      qbil (I n) (fun a => It n a a ^ (-(1 : ℝ) / 2) * u a) (fun a => It n a a ^ (-(1 : ℝ) / 2) * u a) -
      qbil (It n) (fun a => It n a a ^ (-(1 : ℝ) / 2) * u a) (fun a => It n a a ^ (-(1 : ℝ) / 2) * u a) := by
    intro n u
    simp only [qbil, hMdef, Matrix.of_apply, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    ring
  -- the diagonal tends to `0`
  have hdiag : ∀ c, Tendsto (fun n => qbil (M n) (Pi.single c 1) (Pi.single c 1)) atTop (𝓝 0) := by
    intro c
    have key := sub_tendsto_zero_of_sandwich (hup (Pi.single c 1)) (hlo c) (hbd (Pi.single c 1))
    exact key.congr fun n => (hid n _).symm
  -- asymptotically `≤ 0`
  have hupM : ∀ u, ∀ ε > 0, ∀ᶠ n in atTop, qbil (M n) u u ≤ ε := by
    intro u ε hε
    obtain ⟨Bd, hB⟩ := hbd u
    set B' := max Bd 0 + 1
    have hB' : 0 < B' := by positivity
    filter_upwards [hup u (ε / B') (by positivity), hB] with n h1 h2
    rw [hid]
    have h3 : |qbil (It n) (fun a => It n a a ^ (-(1 : ℝ) / 2) * u a) (fun a => It n a a ^ (-(1 : ℝ) / 2) * u a)|
        ≤ B' - 1 := by simp only [B', add_sub_cancel_right]; exact h2.trans (le_max_left _ _)
    have h4 := (abs_le.1 h3).2
    have e : ε / B' * B' = ε := div_mul_cancel₀ _ hB'.ne'
    have h5 : ε / B' * qbil (It n) (fun a => It n a a ^ (-(1 : ℝ) / 2) * u a)
        (fun a => It n a a ^ (-(1 : ℝ) / 2) * u a) ≤ ε / B' * (B' - 1) :=
      mul_le_mul_of_nonneg_left h4 (by positivity)
    nlinarith
  intro a b
  have hent : ∀ n, M n a b = It n a a ^ (-(1 : ℝ) / 2) * (I n a b - It n a b) * It n b b ^ (-(1 : ℝ) / 2) :=
    fun n => rfl
  simp_rw [← hent]
  rw [Metric.tendsto_nhds]
  intro δ hδ
  set ea : Fin q → ℝ := Pi.single a 1
  set eb : Fin q → ℝ := Pi.single b 1
  have hpa := (hdiag a).eventually (Metric.ball_mem_nhds 0 (by positivity : 0 < δ / 2))
  have hpb := (hdiag b).eventually (Metric.ball_mem_nhds 0 (by positivity : 0 < δ / 2))
  filter_upwards [hupM (ea + eb) (δ / 2) (by positivity), hupM (ea + -eb) (δ / 2) (by positivity), hpa, hpb]
    with n h1 h2 h3 h4
  have e1 := qbil_add_add (M n) (hMs n) ea eb
  have e2 := qbil_add_add (M n) (hMs n) ea (-eb)
  rw [qbil_neg_neg, qbil_neg_right] at e2
  have hab : qbil (M n) ea eb = M n a b := qbil_single (M n) a b
  simp only [Real.dist_eq, sub_zero] at h3 h4
  rw [Real.dist_eq, sub_zero, abs_lt]
  have h3' := abs_lt.1 h3
  have h4' := abs_lt.1 h4
  constructor <;> nlinarith

end MLEJets.Periodic

namespace MLEJets.Bridge.P1ScoreFamily

open Real MeasureTheory Filter Topology Matrix Set GaussianLean MLEJets.Periodic

variable {d : ℕ} {q p : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] (P : P1ScoreFamily q N d)

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **`GdPeriodicInfoConcl Iθ Ĩ^per` from the lower half on the diagonal.** As `gdPeriodicInfoConcl_of_lower`, with the
lower half `hlo` required only for `u = e_c` (the fixed score `g = ∂_cf₀`). -/
theorem gdPeriodicInfoConcl_of_diag_lower_fam (Pat : PerPattern d p) (hD : Pat.Distinct) {Dd : Set E}
    (hDb : Bornology.IsBounded Dd) (hD0 : 0 < (volume (closure Dd)).toReal)
    (hslow : ∀ R η : ℝ, 0 < η → ∃ ρ : ℝ, ∀ ξ : E, ρ ≤ ‖ξ‖ → ∀ ζ, ‖ζ‖ ≤ R →
      P.f0R (WithLp.ofLp ξ) ≤ (1 + η) * P.f0R (WithLp.ofLp (ξ - ζ)))
    (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → E) (hx : ∀ n, Function.Injective (x n)) (h : ℕ → ℝ)
    (hh : ∀ n, 0 < h n) (hh0 : Tendsto h atTop (𝓝 0)) (r : ∀ n, Fin (K n) → Fin p)
    (lam : ∀ n, Fin (K n) → Fin d → ℤ) (hxe : ∀ n j, x n j = WithLp.toLp 2 (Pat.tpt (h n) (r n j) (lam n j)))
    (hxD : ∀ n j, x n j ∈ Dd)
    (hΔ : ∀ a, Tendsto (fun n => Pat.Iper (volume (closure Dd)).toReal (h n) P.f0R P.g0R a a ^ (-(1 : ℝ) / 2))
      atTop (𝓝 0))
    {Γ : Matrix (Fin q) (Fin q) ℝ}
    (hW : ∀ a b, Tendsto (fun n => Pat.Iper (volume (closure Dd)).toReal (h n) P.f0R P.g0R a a ^ (-(1 : ℝ) / 2) *
      Pat.Iper (volume (closure Dd)).toReal (h n) P.f0R P.g0R a b *
      Pat.Iper (volume (closure Dd)).toReal (h n) P.f0R P.g0R b b ^ (-(1 : ℝ) / 2)) atTop (𝓝 (Γ a b)))
    (hlo : ∀ c : Fin q, ∀ ε > 0, ∀ᶠ n in atTop,
      (1 - ε) * qbil (Matrix.of fun a b => Pat.Iper (volume (closure Dd)).toReal (h n) P.f0R P.g0R a b)
        (fun a => Pat.Iper (volume (closure Dd)).toReal (h n) P.f0R P.g0R a a ^ (-(1 : ℝ) / 2) * (Pi.single c (1 : ℝ) : Fin q → ℝ) a)
        (fun a => Pat.Iper (volume (closure Dd)).toReal (h n) P.f0R P.g0R a a ^ (-(1 : ℝ) / 2) * (Pi.single c (1 : ℝ) : Fin q → ℝ) a)
        - ε ≤
      qbil (P.Iθ K x hx n)
        (fun a => Pat.Iper (volume (closure Dd)).toReal (h n) P.f0R P.g0R a a ^ (-(1 : ℝ) / 2) * (Pi.single c (1 : ℝ) : Fin q → ℝ) a)
        (fun a => Pat.Iper (volume (closure Dd)).toReal (h n) P.f0R P.g0R a a ^ (-(1 : ℝ) / 2) * (Pi.single c (1 : ℝ) : Fin q → ℝ) a)) :
    GdPeriodicInfoConcl (P.Iθ K x hx)
      (fun n => Matrix.of fun a b => Pat.Iper (volume (closure Dd)).toReal (h n) P.f0R P.g0R a b) := by
  refine gdPeriodicInfoConcl_of_diag_lower (P.Iθ K x hx)
    (fun n => Matrix.of fun a b => Pat.Iper (volume (closure Dd)).toReal (h n) P.f0R P.g0R a b)
    (P.Iθ_symm K x hx) (fun n => Pat.Iper_symm _ _ _ _) ?_ (by simpa only [Matrix.of_apply] using hlo)
    (qbil_norm_bdd _ (fun n a => Pat.Iper (volume (closure Dd)).toReal (h n) P.f0R P.g0R a a ^ (-(1 : ℝ) / 2)) Γ
      (by simpa only [Matrix.of_apply] using hW) |> fun H u => by simpa only [Matrix.of_apply] using H u)
  intro u ε hε
  have H := P.upper_limsup Pat hD hDb hD0 hslow K x hx h hh hh0 r lam hxe hxD
    (fun n a => Pat.Iper (volume (closure Dd)).toReal (h n) P.f0R P.g0R a a ^ (-(1 : ℝ) / 2)) hΔ u ε hε
  simpa only [qbil, Matrix.of_apply] using H

end MLEJets.Bridge.P1ScoreFamily
