import MLEJets.NlBetaAffFarFR1Asym
import MLEJets.NlBetaAffLinkWide
import MLEJets.W.NlBetaAffFarFR1

/-!
# (FR1) for `affModelK` on an asymmetric raw box (no constraint on the amplitude coordinate)

Paper: `supp/tool_far.tex`, `lem:nlbrackets` in the proof of `cor:far`(c), for the affine-link family of
`thm:part2`(c). Paper-specific. `affK_farFR1` uses one bound `R ≤ (β₀-β_m)/2` for both raw coordinates
`p₀` (amplitude) and `p₁` (smoothness shift). Only the *lower* bound on `p₁` is intrinsic (integrability of `f_p` and
the decay `(1+|ω|)^{-2(β₀-R₁)}`, `d < 2(β₀-R₁)`): here `|p₀| ≤ R₀` and `p₁ ≤ R₁ᵘ` are arbitrary.

* `affExpFam_le_asym`: `f_p ≤ e^{τ₀+R₀+2|Lₙ|max(R₁,R₁ᵘ)}(2/min(a,1))^{β₀+R₁ᵘ}(1+|ω|)^{-2(β₀-R₁)}` for
  `|p₀| ≤ R₀`, `-R₁ ≤ p₁ ≤ R₁ᵘ`, `R₁ ≤ β₀`.
* **`affK_farFR1_asym`**: `affK_farFR1` on `|p₀| ≤ R₀`, `-R₁ ≤ p₁ ≤ R₁ᵘ`, `R₁ ≤ (β₀-β_m)/2`, `|p₂| ≤ R_σ`
  (cube count `(4max(R₀,R₁,R₁ᵘ,R_σ)/ρ + 2)³`).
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

/-- **The power bound on an asymmetric raw box**: `|p₀| ≤ R₀`, `-R₁ ≤ p₁ ≤ R₁ᵘ`, `R₁ ≤ β₀`. -/
theorem affExpFam_le_asym (L : ℕ → ℝ) (n : ℕ) {R₀ R₁ R₁u : ℝ} (hRβ : R₁ ≤ β0) {p : Fin 3 → ℝ}
    (hp0 : |p 0| ≤ R₀) (hp1l : -R₁ ≤ p 1) (hp1u : p 1 ≤ R₁u) (ω : EuclideanSpace ℝ (Fin d)) :
    expFam (linkNlBeta a Wq.data ha hdm hmβ τ0 η0).f0 (affPsi a η0 L n) p ω ≤
      Real.exp (τ0 + R₀ + 2 * |L n| * max R₁ R₁u) * (2 / min (a η0) 1) ^ (β0 + R₁u) *
        (1 + ‖ω‖) ^ (-(2 * (β0 - R₁))) := by
  rw [affExpFam_eq a ha hdm hmβ Wq τ0 η0 L n p ω]
  have hν : 0 ≤ β0 + p 1 := by linarith
  have hm1 : 1 ≤ 2 / min (a η0) 1 := by
    rw [le_div_iff₀ (lt_min (ha η0) one_pos)]; linarith [min_le_right (a η0) 1]
  have h1 := maternDens_le_pow (d := d) (ha η0) hν ω
  have hp1 : |p 1| ≤ max R₁ R₁u := abs_le.2 ⟨by linarith [le_max_left R₁ R₁u], hp1u.trans (le_max_right _ _)⟩
  have he : Real.exp (τ0 + p 0 + 2 * L n * p 1) ≤ Real.exp (τ0 + R₀ + 2 * |L n| * max R₁ R₁u) := by
    refine Real.exp_le_exp.2 ?_
    have a1 := (abs_le.1 hp0).2
    have a2 : 2 * L n * p 1 ≤ 2 * |L n| * max R₁ R₁u := by
      have := abs_mul (L n) (p 1)
      have h3 : L n * p 1 ≤ |L n| * |p 1| := this ▸ le_abs_self _
      nlinarith [abs_nonneg (L n)]
    linarith
  have h2 : (2 / min (a η0) 1) ^ (β0 + p 1) ≤ (2 / min (a η0) 1) ^ (β0 + R₁u) :=
    Real.rpow_le_rpow_of_exponent_le hm1 (by linarith)
  have h3 : (1 + ‖ω‖) ^ (-(2 * (β0 + p 1))) ≤ (1 + ‖ω‖) ^ (-(2 * (β0 - R₁))) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg ω]) (by linarith)
  calc Real.exp (τ0 + p 0 + 2 * L n * p 1) * Part1Lower.maternDens (a η0) (β0 + p 1) ω
      ≤ Real.exp (τ0 + R₀ + 2 * |L n| * max R₁ R₁u) *
          ((2 / min (a η0) 1) ^ (β0 + p 1) * (1 + ‖ω‖) ^ (-(2 * (β0 + p 1)))) :=
        mul_le_mul he h1 (by unfold Part1Lower.maternDens; have := ha η0; positivity) (by positivity)
    _ ≤ Real.exp (τ0 + R₀ + 2 * |L n| * max R₁ R₁u) *
          ((2 / min (a η0) 1) ^ (β0 + R₁u) * (1 + ‖ω‖) ^ (-(2 * (β0 - R₁)))) := by gcongr
    _ = _ := by ring

/-- **(FR1) of `cor:far`(c) for `affModelK` at one `n`, asymmetric raw box**: `affK_farFR1` for a far set with
`|Δ₀u₀| ≤ R₀`, `-R₁ ≤ Δ₁u₁ ≤ R₁ᵘ`, `R₁ ≤ (β₀-β_m)/2`, `σ_lo ≤ σ_ε²(u) ≤ R_σ`; `C₀ = e^{τ₀+R₀+2|Lₙ|max(R₁,R₁ᵘ)}
(2/min(a(η₀),1))^{β₀+R₁ᵘ}`, `s₀ = 2(β₀ - R₁)`. -/
theorem affK_farFR1_asym (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (n : ℕ) (Θfar : Set ((Fin (2 + 1) → ℝ) × P2Vec r)) (hne : Θfar.Nonempty)
    {R₀ R₁ R₁u Rσ : ℝ} (hR0 : 0 ≤ R₀) (hR1 : 0 ≤ R₁) (hRβ : R₁ ≤ Wq.h)
    (hΘ : ∀ θ ∈ Θfar, θ.2 = η0 ∧
      |affRaw ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) σ0sq n θ.1 0| ≤ R₀ ∧
      (-R₁ ≤ affRaw ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) σ0sq n θ.1 1 ∧
        affRaw ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) σ0sq n θ.1 1 ≤ R₁u) ∧
      |affRaw ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) σ0sq n θ.1 2| ≤ Rσ)
    {ρ s : ℝ} (hρ : 0 < ρ)
    (hρ1 : (3 : ℕ) * (2 * |L n| + |Real.log (a η0)| + 3) / 2 * ρ ≤ 1)
    (hρs : (3 : ℕ) * (2 * |L n| + |Real.log (a η0)| + 3) / 2 * ρ ≤ 2 * (β0 - R₁) - s) (hs : (d : ℝ) < s)
    {n' C₂ C' Cρ σlo : ℝ} (hn : 3 ≤ (K n : ℝ)) (hnn : n' = K n) (hC₂ : 0 ≤ C₂) (hσlo : 0 < σlo)
    (hσl : ∀ θ ∈ Θfar,
      σlo ≤ affRaw ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) σ0sq n θ.1 2)
    (hρσ : ρ ≤ σlo / 2) (hρn : n' ^ (-Cρ) ≤ ρ)
    (hC' : 8 * ((3 : ℕ) * (2 * |L n| + |Real.log (a η0)| + 3) / 2) * (C₂ + 1) ≤ C') (hC'σ : 8 ≤ C' * σlo)
    (hexp : 2 + Cρ ≤ C₂ * (s - d))
    (hnK : 4 * (Real.exp (τ0 + R₀ + 2 * |L n| * max R₁ R₁u) * (2 / min (a η0) 1) ^ (β0 + R₁u) * Real.exp 1 * d *
      volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) / (s - d)) / (C' * σlo) ≤ n') :
    ∃ A : FarFR1 ((Fin (2 + 1) → ℝ) × P2Vec r) (Fin 3 → ℤ)
        (fun θ => (affCNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).toGauss.farCov.Sig n θ.1 θ.2) Θfar,
      A.δ = C' * ρ * Real.log n' ∧ (A.s.card : ℝ) ≤ (4 * max (max R₀ (max R₁ R₁u)) Rσ / ρ + 2) ^ 3 := by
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
    have := (hΘ θ hθ).2.2.1.1
    show -(Wq.h) ≤ affRaw Δ σ0sq n θ.1 1
    linarith
  have hfi : ∀ p ∈ U, Integrable (expFam P.f0 (affPsi a η0 L n) p) := fun p hp => by
    have : -(Wq.h) ≤ p 1 := hp
    exact affExpFam_integrable a ha hdm hmβ Wq τ0 η0 L n (by (have := Wq.pos; have := Wq.lt; linarith))
  have hfS : ∀ p ∈ S, ∀ ω, expFam P.f0 (affPsi a η0 L n) p ω ≤
      (Real.exp (τ0 + R₀ + 2 * |L n| * max R₁ R₁u) * (2 / min (a η0) 1) ^ (β0 + R₁u)) *
        (1 + ‖ω‖) ^ (-(2 * (β0 - R₁))) := by
    rintro _ ⟨θ, hθ, rfl⟩ ω
    exact affExpFam_le_asym a ha hdm hmβ Wq τ0 η0 L n (by (have := Wq.pos; have := Wq.lt; linarith)) (hΘ θ hθ).2.1 (hΘ θ hθ).2.2.1.1
      (hΘ θ hθ).2.2.1.2 ω
  have hSR : ∀ p ∈ S, ∀ i, |p i| ≤ max (max R₀ (max R₁ R₁u)) Rσ := by
    rintro _ ⟨θ, hθ, rfl⟩ i
    fin_cases i
    · exact (hΘ θ hθ).2.1.trans ((le_max_left _ _).trans (le_max_left _ _))
    · have h1 := (hΘ θ hθ).2.2.1
      have : |affRaw Δ σ0sq n θ.1 1| ≤ max R₁ R₁u :=
        abs_le.2 ⟨by linarith [le_max_left R₁ R₁u, h1.1], h1.2.trans (le_max_right _ _)⟩
      exact this.trans ((le_max_right _ _).trans (le_max_left _ _))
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
      have := (hΘ θ hθ).2.2.1.1
      show -(Wq.h) ≤ affRaw Δ σ0sq n θ.1 1
      linarith
    rw [(hΘ θ hθ).1]
    exact affK_farCov_Sig_expFam a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ n θ.1 hu
  have hfr : (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) = d := by rw [finrank_euclideanSpace_fin]
  obtain ⟨A, hAδ, hAcard, -⟩ := farFR1_expFam volume (xd n) (q := 3) (fun ω => Real.exp_pos _) hM
    (fun ω j => affPsi_bound a η0 (ha η0) L n ω j) hfi hU (nv := fun p => p 2) hρ hnv hSU
    (hne.image φ) (le_trans hR0 ((le_max_left _ _).trans (le_max_left _ _))) hSR
    (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (div_nonneg zero_le_two (le_min (ha η0).le zero_le_one)) _))
    hfS hρ1 hρs (by rw [hfr]; exact hs) hn hnn hC₂ hσlo hσS hρσ hρn hC' hC'σ (by rw [hfr]; exact hexp)
    (by rw [hfr]; exact hnK) φ Θfar (fun θ hθ => ⟨θ, hθ, rfl⟩)
    (fun θ => (affCNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).toGauss.farCov.Sig n θ.1 θ.2) hSig
  exact ⟨A, hAδ, hAcard⟩

end MLEJets.NlBetaW
