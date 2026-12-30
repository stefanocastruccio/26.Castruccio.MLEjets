import MLEJets.NlBetaMaternAff
import MLEJets.NlBetaMaternPhi
import MLEJets.NlBetaNondegBand
import MLEJets.NlBetaAffNearF1
import MLEJets.Bridge.ExpSymbBand

/-!
# `htr` of `thm:part2`(c) for `affModelK`: the band integral of the nonlinear field symbol `e^{S_u} − 1`

Paper: `supp/part2.tex`, proof of `prop:nlkl`, (ID1) by (c), with `prop:nlbeta`(a)'s band: the field symbol of
`Σₙ(u) − Σₙ(0)` relative to `f₀` is `g_u = e^{S_u} − 1`, `S_u = Δ₀u₀ + Δ₁u₁(2Lₙ − λ)`, `λ = log(a(η₀)+|ω|²)`.
On the band `ρₙ ≤ |ω| ≤ K'ₙ` where `|S_u| ≤ B`, `∫(e^{S_u} − 1)² ≥ e^{−2B}∫S_u²`, and `∫S_u²` is bounded below by
the Gram bound for `(1, λ)` (`ass:nlbeta`(ii), `hnd_of_nondeg` with `phiK_nondeg_matern`, `phiK_low_matern`).

* `linkNlBeta_symb_eq`: `s_v = v₀ + 2v₁Lₙ − v₁log(a(η₀)+|ω|²)` for the link family;
* `affLinG_eq_symb`: the field log-ratio `linG Δ₀ (Δ₁(2Lₙ − λ)) u` of `affR_inl` is `s_v` at `v = (Δ₀u₀, Δ₁u₁)`;
* `linkNlBeta_symb_abs_le`: `|s_v| ≤ |v₀| + |v₁|(2|Lₙ| + |λ|)` (the bound `B` on the band);
* `linkNlBeta_yK_sq_ge`: `v₀² + v₁² ≤ (2Λ²+2)(y_τ² + Σ_v²)` when `|2(Lₙ − log K')| ≤ Λ` (back to jet coordinates);
* **`linkNlBeta_hnd`**: `hnd` of `nlbeta_jet_lower` for the link family (`∫_{ρ≤|ω|≤K'}s_v² ≥ c₀(y_τ² + |v₁|²)K'^d`);
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBeta

open MeasureTheory Filter Topology Set Metric GaussianLean MLEJets.Bridge GaussianLean.Skeleton

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

variable {r : ℕ} (a : P2Vec r → ℝ) {βm β0 : ℝ} (ha : ∀ η, 0 < a η) (hdm : (d : ℝ) < 2 * βm)
  (hmβ : βm < β0) (τ0 : ℝ) (η0 : P2Vec r)

/-- **The linear symbol of the link family**: `s_v = v₀ + 2v₁Lₙ − v₁log(a(η₀)+|ω|²)`. -/
lemma linkNlBeta_symb_eq (L : ℕ → ℝ) (n : ℕ) (vj : Fin 2 → ℝ) (ω : E) :
    (linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).symb L n vj ω =
      vj 0 + 2 * vj 1 * L n - vj 1 * Real.log (a η0 + ‖ω‖ ^ 2) := by
  set P := linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0
  rw [P.symb_eq_split]
  have hτ : P.iτ = 0 := rfl
  have hβ : P.iβ = 1 := rfl
  have herase : (Finset.univ : Finset (Fin 2)).erase P.iτ = {1} := by rw [hτ]; decide
  rw [herase, Finset.sum_singleton]
  have hs := linkNlBeta_score_β a (affLinkData hmβ) ha hdm hmβ τ0 η0 ω
  rw [hβ] at hs
  rw [hs, hτ, hβ]
  ring

/-- The field log-ratio of `affR_inl` is the linear symbol at `v = (Δ₀u₀, Δ₁u₁)`. -/
lemma affLinG_eq_symb (L : ℕ → ℝ) (n : ℕ) (Δ0 Δ1 : ℝ) (u : P2Vec (2 + 1)) (ω : E) :
    linG Δ0 (Δ1 * (2 * L n - lamA a η0 ω)) (fun i => u i) =
      (linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).symb L n ![Δ0 * u 0, Δ1 * u 1] ω := by
  rw [linkNlBeta_symb_eq]
  simp only [linG, lamA, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- `|s_v| ≤ |v₀| + |v₁|(2|Lₙ| + |log(a(η₀)+|ω|²)|)` (the bound fed to `linkNlBeta_band_expm1`). -/
lemma linkNlBeta_symb_abs_le (L : ℕ → ℝ) (n : ℕ) (vj : Fin 2 → ℝ) (ω : E) :
    |(linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).symb L n vj ω| ≤
      |vj 0| + |vj 1| * (2 * |L n| + |Real.log (a η0 + ‖ω‖ ^ 2)|) := by
  rw [linkNlBeta_symb_eq]
  have e : vj 0 + 2 * vj 1 * L n - vj 1 * Real.log (a η0 + ‖ω‖ ^ 2) =
      vj 0 + vj 1 * (2 * L n - Real.log (a η0 + ‖ω‖ ^ 2)) := by ring
  rw [e]
  refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add ?_ le_rfl)) (abs_nonneg _)
  rw [abs_mul, abs_two]

/-- **The Gram coordinates control the jet coordinates**: with `|2(Lₙ − log K')| ≤ Λ`,
`v₀² + v₁² ≤ (2Λ² + 2)(y_τ² + Σ_v²)`, `y_τ = v₀ + 2v₁(Lₙ − log K')`, `Σ_v = |v₁|`. -/
lemma linkNlBeta_yK_sq_ge (Ln Kf Λ : ℝ) (hΛ : |2 * (Ln - Real.log Kf)| ≤ Λ) (vj : Fin 2 → ℝ) :
    vj 0 ^ 2 + vj 1 ^ 2 ≤ (2 * Λ ^ 2 + 2) *
      (((linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).yK Ln Kf vj
          (linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).iτ) ^ 2 +
        (∑ b ∈ Finset.univ.erase (linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).iτ, |vj b|) ^ 2) := by
  set P := linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0
  have hτ : P.iτ = 0 := rfl
  have hβ : P.iβ = 1 := rfl
  have herase : (Finset.univ : Finset (Fin 2)).erase P.iτ = {1} := by rw [hτ]; decide
  have hy : P.yK Ln Kf vj P.iτ = vj 0 + 2 * (Ln - Real.log Kf) * vj 1 := by
    simp only [NlBetaFamily.yK, ite_true, hτ, hβ]; ring
  rw [herase, Finset.sum_singleton, sq_abs, hy]
  set l := 2 * (Ln - Real.log Kf)
  have hl : l ^ 2 ≤ Λ ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hΛ 2
  have h0 : 0 ≤ Λ := (abs_nonneg _).trans hΛ
  nlinarith [sq_nonneg (vj 0 + l * vj 1 + l * vj 1), sq_nonneg (vj 1), sq_nonneg (vj 0 + l * vj 1),
    mul_le_mul_of_nonneg_right hl (sq_nonneg (vj 1)), sq_nonneg (vj 0 + 2 * l * vj 1)]

/-- **`hnd` for the link family** (`ass:nlbeta`(ii) with the band, `hnd_of_nondeg`). -/
theorem linkNlBeta_hnd (hd : 1 ≤ d) (L : ℕ → ℝ) (Kp ρ : ℕ → ℝ) (hKpT : Tendsto Kp atTop atTop)
    (hρ1 : ∀ᶠ n in atTop, 1 ≤ ρ n) (hρK : ∀ᶠ n in atTop, ρ n ≤ Kp n)
    (hρr : Tendsto (fun n => ρ n ^ d * (1 + Real.log (Kp n) + Real.log (1 + ρ n)) ^ 2 / Kp n ^ d) atTop (𝓝 0)) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ᶠ n in atTop, ∀ v : Fin (2 + 1) → ℝ, v (Fin.last 2) = 0 →
      c₀ * (((linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).yK (L n) (Kp n) (fun b => v (Fin.castSucc b))
          (linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).iτ) ^ 2 +
          (∑ b ∈ Finset.univ.erase (linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).iτ,
            |v (Fin.castSucc b)|) ^ 2) * Kp n ^ d ≤
        ∫ ω in (closedAnnulus (ρ n) (Kp n) : Set E),
          (linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).symb L n (fun b => v (Fin.castSucc b)) ω ^ 2 := by
  set P := linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0
  have h2 := linkNlBeta_jet a (affLinkData hmβ) ha hdm hmβ τ0 η0
  have hsβ := linkNlBeta_score_β a (affLinkData hmβ) ha hdm hmβ τ0 η0
  obtain ⟨cφ, hcφ, hφlow⟩ := P.phiK_low_matern hd h2 (ha η0) hsβ
  exact P.hnd_of_nondeg L hd (P.phiK_nondeg_matern hd h2 (ha η0) hsβ) hcφ hφlow Kp ρ hKpT hρ1 hρK hρr

/-- **The band integral of `e^{s_v} − 1`** (piece 2): if `|s_v| ≤ B` on the band `ρₙ ≤ |ω| ≤ K'ₙ`, then
`e^{−2B}c₀(y_τ² + Σ_v²)K'^d ≤ ∫_{ρ≤|ω|≤K'}(e^{s_v} − 1)²`, `c₀` that of `linkNlBeta_hnd`. -/
theorem linkNlBeta_band_expm1 (hd : 1 ≤ d) (L : ℕ → ℝ) (Kp ρ : ℕ → ℝ) (hKpT : Tendsto Kp atTop atTop)
    (hρ1 : ∀ᶠ n in atTop, 1 ≤ ρ n) (hρK : ∀ᶠ n in atTop, ρ n ≤ Kp n)
    (hρr : Tendsto (fun n => ρ n ^ d * (1 + Real.log (Kp n) + Real.log (1 + ρ n)) ^ 2 / Kp n ^ d) atTop (𝓝 0)) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ᶠ n in atTop, ∀ v : Fin (2 + 1) → ℝ, v (Fin.last 2) = 0 → ∀ B : ℝ,
      (∀ ω ∈ (closedAnnulus (ρ n) (Kp n) : Set E),
        |(linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).symb L n (fun b => v (Fin.castSucc b)) ω| ≤ B) →
      Real.exp (-(2 * B)) * (c₀ * (((linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).yK (L n) (Kp n)
          (fun b => v (Fin.castSucc b)) (linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).iτ) ^ 2 +
          (∑ b ∈ Finset.univ.erase (linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).iτ,
            |v (Fin.castSucc b)|) ^ 2) * Kp n ^ d) ≤
        ∫ ω in (closedAnnulus (ρ n) (Kp n) : Set E),
          (Real.exp ((linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).symb L n
            (fun b => v (Fin.castSucc b)) ω) - 1) ^ 2 := by
  set P := linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0
  obtain ⟨c₀, hc₀, hnd⟩ := linkNlBeta_hnd a ha hdm hmβ τ0 η0 hd L Kp ρ hKpT hρ1 hρK hρr
  refine ⟨c₀, hc₀, ?_⟩
  filter_upwards [hnd] with n hn v hv B hB
  set S := P.symb L n (fun b => v (Fin.castSucc b))
  have hSm : Measurable S := P.symb_meas L n _
  have hA : MeasurableSet (closedAnnulus (ρ n) (Kp n) : Set E) := closedAnnulus_measurableSet _ _
  have hfin : volume (closedAnnulus (ρ n) (Kp n) : Set E) < ⊤ :=
    (measure_mono (fun ω (hω : ω ∈ (closedAnnulus (ρ n) (Kp n) : Set E)) =>
      (mem_closedBall_zero_iff.2 hω.2 : ω ∈ closedBall (0 : E) (Kp n)))).trans_lt measure_closedBall_lt_top
  have hint : IntegrableOn (fun ω => S ω ^ 2) (closedAnnulus (ρ n) (Kp n) : Set E) := by
    refine Measure.integrableOn_of_bounded (M := B ^ 2) hfin.ne (hSm.pow_const 2).aestronglyMeasurable ?_
    refine (ae_restrict_iff' hA).2 (Eventually.of_forall fun ω hω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hB ω hω) 2
  have h1 := setIntegral_expm1_sq_ge hA hSm hint hB
  exact (mul_le_mul_of_nonneg_left (hn v hv) (Real.exp_pos _).le).trans h1

end MLEJets.NlBeta
