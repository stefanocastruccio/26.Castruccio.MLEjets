import MLEJets.NlBetaAffFarFR1
import MLEJets.NlBetaAffLinkWide
import MLEJets.W.NlBetaAffFarBlocksEv
import MLEJets.Bridge.FarFR1ExpFam
import MLEJets.MaternWitness

/-!
# `affModelK`'s covariances as a log-linear family with noise in raw coordinates (input of (FR1))

Paper: `supp/tool_far.tex`, (FR1) of `cor:far`(c), for the affine-link family of `thm:part2`(c): in the raw coordinates
`p = (Δ₀u₀, Δ₁u₁, σ_ε²(u))` (`affRaw`), on the half-space `Δ₁u₁ ≥ -(β₀-β_m)/2` where the link is affine,
`Σₙ(u, η₀) = Σ[f_p] + p₂I` with `f_p = f₀exp(p₀ + p₁(2Lₙ - log(a(η₀)+|ω|²)))` (`expFam` with `affPsi`). This puts
`affModelK` in the form of `farFR1_expFam` (the log-score bound `|ψ_a(ω)| ≤ M(1 + log(1+|ω|))` with
`M = 2|Lₙ| + |log a(η₀)| + 3` being `affPsi_bound`).

* `affRaw`, `affPsi`; **`affK_farCov_Sig_expFam`**; `affPsi_bound`.
* `maternDens_le_pow` (uniform power bound), `affExpFam_eq` (`f_p = e^{τ₀+p₀+2Lₙp₁}(a+|ω|²)^{-(β₀+p₁)}`),
  `affExpFam_integrable`, **`affExpFam_le`** (the power bound of (FR1) on a bounded raw set).
* **`affK_farFR1`**: (FR1) (`FarFR1`: cover, brackets, `δ = C'ρ log n`, `𝒩 ≤ (4R/ρ+2)³`) for `affModelK` at one `n`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBetaW

open MLEJets.NlBeta

open MeasureTheory Filter Topology Set GaussianLean GaussianLean.Skeleton MLEJets.Bridge MLEJets.FarBlocks

variable {d : ℕ} {r : ℕ} (a : P2Vec r → ℝ) {βm β0 : ℝ} (ha : ∀ η, 0 < a η) (hdm : (d : ℝ) < 2 * βm)
  (hmβ : βm < β0) (Wq : WPar βm β0) (τ0 : ℝ) (η0 : P2Vec r)

/-- The raw coordinates `(Δ₀u₀, Δ₁u₁, σ₀²e^{Δ₂u₂/σ₀²})` (`τ - τ₀`, `β - β₀`, `σ_ε²`). -/
def affRaw (Δ : ℕ → Fin (2 + 1) → ℝ) (σ0sq : ℝ) (n : ℕ) (u : Fin (2 + 1) → ℝ) : Fin 3 → ℝ :=
  ![Δ n 0 * u 0, Δ n 1 * u 1, σ0sq * Real.exp (Δ n 2 * u 2 / σ0sq)]

/-- The sufficient statistics `ψ = (1, 2Lₙ - log(a(η₀)+|ω|²), 0)`. -/
def affPsi (L : ℕ → ℝ) (n : ℕ) : Fin 3 → EuclideanSpace ℝ (Fin d) → ℝ :=
  ![fun _ => 1, fun ω => 2 * L n - Real.log (a η0 + ‖ω‖ ^ 2), fun _ => 0]

/-- **`affModelK`'s covariance in raw coordinates**: `Σₙ(u,η₀) = Σ[f₀e^{p₀ + p₁ψ₁}] + p₂I`, `p = affRaw u`, on
`Δ₁u₁ ≥ -(β₀-β_m)/2`. -/
theorem affK_farCov_Sig_expFam (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (n : ℕ) (u : Fin (2 + 1) → ℝ)
    (hu : -(Wq.h) ≤ (linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq n 1 * u 1) :
    @Eq (Matrix (Fin (K n)) (Fin (K n)) ℝ) ((affCNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).toGauss.farCov.Sig n u η0)
      (specCov volume (xd n) (expFam (linkNlBeta a Wq.data ha hdm hmβ τ0 η0).f0 (affPsi a η0 L n)
        (affRaw ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) σ0sq n u)) +
      (affRaw ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) σ0sq n u 2) • 1) := by
  set P := linkNlBeta a Wq.data ha hdm hmβ τ0 η0
  set Δ := P.natΔ L K xd σ0sq
  have hf0 : ∀ ω, 0 < P.f0 ω := fun ω => Real.exp_pos _
  show specCov volume (xd n) (fun ω => Real.exp (P.ℓ (P.cpt L Δ n (WithLp.toLp 2 u)) η0 ω)) +
      (σ0sq * Real.exp (Δ n (Fin.last 2) * u (Fin.last 2) / σ0sq)) • 1 = _
  congr 2
  · funext ω
    have h := affNlBeta_ratio a ha hdm hmβ Wq τ0 η0 L Δ n (WithLp.toLp 2 u) ω hu
    rw [div_eq_iff (hf0 ω).ne'] at h
    rw [h, expFam, Fin.sum_univ_three]
    simp only [affRaw, affPsi, linG, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    rw [mul_comm (P.f0 ω)]
    congr 2
    ring

/-- **The log-score bound of the affine-link family**: `|ψ_a(ω)| ≤ M(1 + log(1+|ω|))` with
`M = 2|Lₙ| + |log a(η₀)| + 3` (from `|log(a+|ω|²)| ≤ |log a| + 2log(1+|ω|) + log 2`). -/
theorem affPsi_bound (ha0 : 0 < a η0) (L : ℕ → ℝ) (n : ℕ) (ω : EuclideanSpace ℝ (Fin d)) (j : Fin 3) :
    |affPsi a η0 L n j ω| ≤ (2 * |L n| + |Real.log (a η0)| + 3) * (1 + Real.log (1 + ‖ω‖)) := by
  set X := 1 + Real.log (1 + ‖ω‖)
  have hl0 : 0 ≤ Real.log (1 + ‖ω‖) := Real.log_nonneg (by linarith [norm_nonneg ω])
  have hX1 : 1 ≤ X := by simp only [X]; linarith
  have hM : 3 ≤ 2 * |L n| + |Real.log (a η0)| + 3 := by
    have := abs_nonneg (L n); have := abs_nonneg (Real.log (a η0)); linarith
  have hlog : |Real.log (a η0 + ‖ω‖ ^ 2)| ≤ |Real.log (a η0)| + 2 * Real.log (1 + ‖ω‖) + Real.log 2 := by
    have hpos : 0 < a η0 + ‖ω‖ ^ 2 := by positivity
    rw [abs_le]
    constructor
    · -- lower: log(a + |ω|²) ≥ log a ≥ -|log a|
      have := Real.log_le_log ha0 (by nlinarith [sq_nonneg ‖ω‖] : a η0 ≤ a η0 + ‖ω‖ ^ 2)
      have := neg_abs_le (Real.log (a η0))
      have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
      linarith
    · -- upper: a + |ω|² ≤ 2 max(a,1)(1+|ω|)²
      have hmax : a η0 + ‖ω‖ ^ 2 ≤ 2 * max (a η0) 1 * (1 + ‖ω‖) ^ 2 := by
        have h1 := le_max_left (a η0) 1
        have h2 := le_max_right (a η0) 1
        nlinarith [norm_nonneg ω, sq_nonneg ‖ω‖]
      have hm0 : 0 < max (a η0) 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
      have := Real.log_le_log hpos hmax
      rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) hm0.ne',
        Real.log_pow] at this
      have hlm : Real.log (max (a η0) 1) ≤ |Real.log (a η0)| := by
        rcases le_total (a η0) 1 with h | h
        · rw [max_eq_right h, Real.log_one]; exact abs_nonneg _
        · rw [max_eq_left h]; exact le_abs_self _
      push_cast at this
      linarith
  have hlog2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
  fin_cases j
  · change |(1 : ℝ)| ≤ _
    rw [abs_one]
    nlinarith
  · change |2 * L n - Real.log (a η0 + ‖ω‖ ^ 2)| ≤ _
    have h1 : |2 * L n - Real.log (a η0 + ‖ω‖ ^ 2)| ≤ 2 * |L n| + |Real.log (a η0 + ‖ω‖ ^ 2)| := by
      have := abs_sub (2 * L n) (Real.log (a η0 + ‖ω‖ ^ 2))
      rw [abs_mul, abs_two] at this; exact this
    have hLX : 2 * |L n| ≤ 2 * |L n| * X := le_mul_of_one_le_right (by positivity) hX1
    have haX : |Real.log (a η0)| ≤ |Real.log (a η0)| * X := le_mul_of_one_le_right (abs_nonneg _) hX1
    nlinarith
  · change |(0 : ℝ)| ≤ _
    rw [abs_zero]
    positivity

/-- **Uniform power bound of the Matérn density**: `(α + |ω|²)^{-ν} ≤ (2/min(α,1))^ν (1+|ω|)^{-2ν}`, `α > 0`, `ν ≥ 0`. -/
theorem maternDens_le_pow {α ν : ℝ} (hα : 0 < α) (hν : 0 ≤ ν) (ω : EuclideanSpace ℝ (Fin d)) :
    Part1Lower.maternDens α ν ω ≤ (2 / min α 1) ^ ν * (1 + ‖ω‖) ^ (-(2 * ν)) := by
  set m := min α 1
  have hm : 0 < m := lt_min hα one_pos
  set r := ‖ω‖
  have hr : 0 ≤ r := norm_nonneg _
  have hy : m / 2 * (1 + r) ^ 2 ≤ α + r ^ 2 := by
    have h1 : m ≤ α := min_le_left _ _
    have h2 : m ≤ 1 := min_le_right _ _
    nlinarith [sq_nonneg (r - 1), mul_le_mul_of_nonneg_right h2 (sq_nonneg r)]
  have hx : 0 < m / 2 * (1 + r) ^ 2 := by positivity
  unfold Part1Lower.maternDens
  calc (α + r ^ 2) ^ (-ν) ≤ (m / 2 * (1 + r) ^ 2) ^ (-ν) :=
        Real.rpow_le_rpow_of_nonpos hx hy (by linarith)
    _ = (2 / m) ^ ν * (1 + r) ^ (-(2 * ν)) := by
        rw [Real.mul_rpow (by positivity) (by positivity), Real.rpow_neg (by positivity),
          ← Real.inv_rpow (by positivity), inv_div, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        congr 2
        push_cast; ring

/-- **The affine-link density in raw coordinates**: `f₀e^{p₀ + p₁(2Lₙ - log(a+|ω|²))} = e^{τ₀+p₀+2Lₙp₁}(a+|ω|²)^{-(β₀+p₁)}`. -/
theorem affExpFam_eq (L : ℕ → ℝ) (n : ℕ) (p : Fin 3 → ℝ) (ω : EuclideanSpace ℝ (Fin d)) :
    expFam (linkNlBeta a Wq.data ha hdm hmβ τ0 η0).f0 (affPsi a η0 L n) p ω =
      Real.exp (τ0 + p 0 + 2 * L n * p 1) * Part1Lower.maternDens (a η0) (β0 + p 1) ω := by
  have hy : 0 < a η0 + ‖ω‖ ^ 2 := by have := ha η0; positivity
  rw [expFam, linkNlBeta_f0, Fin.sum_univ_three]
  change Real.exp τ0 * (a η0 + ‖ω‖ ^ 2) ^ (-β0) *
      Real.exp (p 0 * 1 + p 1 * (2 * L n - Real.log (a η0 + ‖ω‖ ^ 2)) + p 2 * 0) = _
  unfold Part1Lower.maternDens
  rw [Real.rpow_def_of_pos hy, Real.rpow_def_of_pos hy, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

/-- Integrability of the affine-link density in raw coordinates when `d < 2(β₀ + p₁)`. -/
theorem affExpFam_integrable (L : ℕ → ℝ) (n : ℕ) {p : Fin 3 → ℝ} (hp : (d : ℝ) < 2 * (β0 + p 1)) :
    Integrable (expFam (linkNlBeta a Wq.data ha hdm hmβ τ0 η0).f0 (affPsi a η0 L n) p) := by
  have := (Part1Lower.maternDens_integrable (d := d) (ha η0) hp).const_mul (Real.exp (τ0 + p 0 + 2 * L n * p 1))
  refine this.congr (Filter.Eventually.of_forall fun ω => ?_)
  exact (affExpFam_eq a ha hdm hmβ Wq τ0 η0 L n p ω).symm

/-- **The power bound on a bounded raw set**: if `|p_j| ≤ R` (`j = 0, 1`), `R ≤ β₀`, then
`f_p(ω) ≤ e^{τ₀ + R + 2|Lₙ|R}(2/min(a(η₀),1))^{β₀+R}(1+|ω|)^{-2(β₀-R)}`. -/
theorem affExpFam_le (L : ℕ → ℝ) (n : ℕ) {R : ℝ} (hRβ : R ≤ β0) {p : Fin 3 → ℝ} (hp0 : |p 0| ≤ R)
    (hp1 : |p 1| ≤ R) (ω : EuclideanSpace ℝ (Fin d)) :
    expFam (linkNlBeta a Wq.data ha hdm hmβ τ0 η0).f0 (affPsi a η0 L n) p ω ≤
      Real.exp (τ0 + R + 2 * |L n| * R) * (2 / min (a η0) 1) ^ (β0 + R) * (1 + ‖ω‖) ^ (-(2 * (β0 - R))) := by
  rw [affExpFam_eq a ha hdm hmβ Wq τ0 η0 L n p ω]
  have hR0 : 0 ≤ R := (abs_nonneg _).trans hp0
  have hν : 0 ≤ β0 + p 1 := by have := (abs_le.1 hp1).1; linarith
  have hm1 : 1 ≤ 2 / min (a η0) 1 := by
    rw [le_div_iff₀ (lt_min (ha η0) one_pos)]; linarith [min_le_right (a η0) 1]
  have h1 := maternDens_le_pow (d := d) (ha η0) hν ω
  have he : Real.exp (τ0 + p 0 + 2 * L n * p 1) ≤ Real.exp (τ0 + R + 2 * |L n| * R) := by
    refine Real.exp_le_exp.2 ?_
    have a1 := (abs_le.1 hp0).2
    have a2 : 2 * L n * p 1 ≤ 2 * |L n| * R := by
      have := abs_mul (L n) (p 1)
      have h3 : L n * p 1 ≤ |L n| * |p 1| := this ▸ le_abs_self _
      nlinarith [abs_nonneg (L n)]
    linarith
  have h2 : (2 / min (a η0) 1) ^ (β0 + p 1) ≤ (2 / min (a η0) 1) ^ (β0 + R) :=
    Real.rpow_le_rpow_of_exponent_le hm1 (by linarith [(abs_le.1 hp1).2])
  have h3 : (1 + ‖ω‖) ^ (-(2 * (β0 + p 1))) ≤ (1 + ‖ω‖) ^ (-(2 * (β0 - R))) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg ω]) (by linarith [(abs_le.1 hp1).1])
  calc Real.exp (τ0 + p 0 + 2 * L n * p 1) * Part1Lower.maternDens (a η0) (β0 + p 1) ω
      ≤ Real.exp (τ0 + R + 2 * |L n| * R) *
          ((2 / min (a η0) 1) ^ (β0 + p 1) * (1 + ‖ω‖) ^ (-(2 * (β0 + p 1)))) :=
        mul_le_mul he h1 (by unfold Part1Lower.maternDens; have := ha η0; positivity) (by positivity)
    _ ≤ Real.exp (τ0 + R + 2 * |L n| * R) *
          ((2 / min (a η0) 1) ^ (β0 + R) * (1 + ‖ω‖) ^ (-(2 * (β0 - R)))) := by gcongr
    _ = _ := by ring

/-- **(FR1) of `cor:far`(c) for `affModelK` at one `n`** (`farFR1_expFam` with the affine-link inputs): for a nonempty
far set `Θ_far` on `H = {η₀}` whose raw coordinates satisfy `|Δ₀u₀|, |Δ₁u₁| ≤ R ≤ (β₀-β_m)/2`, `σ_lo ≤ σ_ε²(u) ≤ R_σ`,
there is a `FarFR1` (cubes of side `ρ` in the raw coordinates, `δ = C'ρ log n`, at most `(4max(R,R_σ)/ρ + 2)³` cubes),
given the constants of `nlbrackets_matrix` with `M = 2|Lₙ| + |log a(η₀)| + 3`,
`C₀ = e^{τ₀+R+2|Lₙ|R}(2/min(a(η₀),1))^{β₀+R}`, `s₀ = 2(β₀ - R)`. -/
theorem affK_farFR1 (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (n : ℕ) (Θfar : Set ((Fin (2 + 1) → ℝ) × P2Vec r)) (hne : Θfar.Nonempty)
    {R Rσ : ℝ} (hR0 : 0 ≤ R) (hRβ : R ≤ Wq.h)
    (hΘ : ∀ θ ∈ Θfar, θ.2 = η0 ∧
      |affRaw ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) σ0sq n θ.1 0| ≤ R ∧
      |affRaw ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) σ0sq n θ.1 1| ≤ R ∧
      |affRaw ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) σ0sq n θ.1 2| ≤ Rσ)
    {ρ s : ℝ} (hρ : 0 < ρ)
    (hρ1 : (3 : ℕ) * (2 * |L n| + |Real.log (a η0)| + 3) / 2 * ρ ≤ 1)
    (hρs : (3 : ℕ) * (2 * |L n| + |Real.log (a η0)| + 3) / 2 * ρ ≤ 2 * (β0 - R) - s) (hs : (d : ℝ) < s)
    {n' C₂ C' Cρ σlo : ℝ} (hn : 3 ≤ (K n : ℝ)) (hnn : n' = K n) (hC₂ : 0 ≤ C₂) (hσlo : 0 < σlo)
    (hσl : ∀ θ ∈ Θfar,
      σlo ≤ affRaw ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) σ0sq n θ.1 2)
    (hρσ : ρ ≤ σlo / 2) (hρn : n' ^ (-Cρ) ≤ ρ)
    (hC' : 8 * ((3 : ℕ) * (2 * |L n| + |Real.log (a η0)| + 3) / 2) * (C₂ + 1) ≤ C') (hC'σ : 8 ≤ C' * σlo)
    (hexp : 2 + Cρ ≤ C₂ * (s - d))
    (hnK : 4 * (Real.exp (τ0 + R + 2 * |L n| * R) * (2 / min (a η0) 1) ^ (β0 + R) * Real.exp 1 * d *
      volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) / (s - d)) / (C' * σlo) ≤ n') :
    ∃ A : FarFR1 ((Fin (2 + 1) → ℝ) × P2Vec r) (Fin 3 → ℤ)
        (fun θ => (affCNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).toGauss.farCov.Sig n θ.1 θ.2) Θfar,
      A.δ = C' * ρ * Real.log n' ∧ (A.s.card : ℝ) ≤ (4 * max R Rσ / ρ + 2) ^ 3 := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  set P := linkNlBeta a Wq.data ha hdm hmβ τ0 η0
  set Δ := P.natΔ L K xd σ0sq
  set M : ℝ := 2 * |L n| + |Real.log (a η0)| + 3
  have hM : 0 ≤ M := by positivity
  have hβm0 : 0 < βm := by
    have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    linarith
  set U : Set (Fin 3 → ℝ) := {p | -(Wq.h) ≤ p 1}
  have hU : Convex ℝ U := by
    intro x hx y hy t u ht hu htu
    simp only [U, Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx hy ⊢
    nlinarith
  set φ : (Fin (2 + 1) → ℝ) × P2Vec r → Fin 3 → ℝ := fun θ => affRaw Δ σ0sq n θ.1
  set S := φ '' Θfar
  have hSU : S ⊆ U := by
    rintro _ ⟨θ, hθ, rfl⟩
    have h1 : |affRaw Δ σ0sq n θ.1 1| ≤ R := (hΘ θ hθ).2.2.1
    have := (abs_le.1 h1).1
    show -(Wq.h) ≤ affRaw Δ σ0sq n θ.1 1
    linarith
  have hfi : ∀ p ∈ U, Integrable (expFam P.f0 (affPsi a η0 L n) p) := fun p hp => by
    have : -(Wq.h) ≤ p 1 := hp
    exact affExpFam_integrable a ha hdm hmβ Wq τ0 η0 L n (by (have := Wq.pos; have := Wq.lt; linarith))
  have hfS : ∀ p ∈ S, ∀ ω, expFam P.f0 (affPsi a η0 L n) p ω ≤
      (Real.exp (τ0 + R + 2 * |L n| * R) * (2 / min (a η0) 1) ^ (β0 + R)) * (1 + ‖ω‖) ^ (-(2 * (β0 - R))) := by
    rintro _ ⟨θ, hθ, rfl⟩ ω
    exact affExpFam_le a ha hdm hmβ Wq τ0 η0 L n (by (have := Wq.pos; have := Wq.lt; linarith)) (hΘ θ hθ).2.1 (hΘ θ hθ).2.2.1 ω
  have hSR : ∀ p ∈ S, ∀ i, |p i| ≤ max R Rσ := by
    rintro _ ⟨θ, hθ, rfl⟩ i
    fin_cases i
    · exact (hΘ θ hθ).2.1.trans (le_max_left _ _)
    · exact (hΘ θ hθ).2.2.1.trans (le_max_left _ _)
    · exact (hΘ θ hθ).2.2.2.trans (le_max_right _ _)
  have hnv : ∀ p ∈ U, ∀ p' ∈ U, ‖p - p'‖ ≤ ρ / 2 → |p 2 - p' 2| ≤ ρ := fun p _ p' _ h => by
    have := norm_le_pi_norm (p - p') 2
    rw [Pi.sub_apply, Real.norm_eq_abs] at this
    linarith
  have hσS : ∀ p ∈ S, σlo ≤ p 2 := by
    rintro _ ⟨θ, hθ, rfl⟩
    exact hσl θ hθ
  have hSig : ∀ θ ∈ Θfar, @Eq (Matrix (Fin (K n)) (Fin (K n)) ℝ)
      ((affCNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).toGauss.farCov.Sig n θ.1 θ.2)
      (specCov volume (xd n) (expFam P.f0 (affPsi a η0 L n) (φ θ)) + (φ θ 2) • 1) := by
    intro θ hθ
    have hu : -(Wq.h) ≤ Δ n 1 * θ.1 1 := by
      have h1 : |Δ n 1 * θ.1 1| ≤ R := (hΘ θ hθ).2.2.1
      have := (abs_le.1 h1).1
      linarith
    rw [(hΘ θ hθ).1]
    exact affK_farCov_Sig_expFam a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ n θ.1 hu
  have hfr : (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) = d := by rw [finrank_euclideanSpace_fin]
  obtain ⟨A, hAδ, hAcard, -⟩ := farFR1_expFam volume (xd n) (q := 3) (fun ω => Real.exp_pos _) hM
    (fun ω j => affPsi_bound a η0 (ha η0) L n ω j) hfi hU (nv := fun p => p 2) hρ hnv hSU
    (hne.image φ) (le_trans hR0 (le_max_left _ _)) hSR
    (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (div_nonneg zero_le_two (le_min (ha η0).le zero_le_one)) _))
    hfS hρ1 hρs (by rw [hfr]; exact hs) hn hnn hC₂ hσlo hσS hρσ hρn hC' hC'σ (by rw [hfr]; exact hexp)
    (by rw [hfr]; exact hnK) φ Θfar (fun θ hθ => ⟨θ, hθ, rfl⟩)
    (fun θ => (affCNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).toGauss.farCov.Sig n θ.1 θ.2) hSig
  exact ⟨A, hAδ, hAcard⟩

end MLEJets.NlBetaW
