import MLEJets.NlBetaAffFarFR1
import MLEJets.Bridge.FarFR1Rows
import MLEJets.FarSepLogAffine

/-!
# `affModelK` at one `n`: `FarBlockData` from (FR1) + (FR3) proved, (FR2) as the normalized bounds of the statistic

Paper: `supp/tool_far.tex`, proof of `cor:far`(c) for the affine-link family of `thm:part2`(c), at one sample size.

* `affK_farFR1_ctr`: `affK_farFR1` with the cube centres `c_Q ∈ φ(Θ_far)` (raw coordinates of far points) and the
  explicit upper bracket `Σ⁺_Q = Σ[f_{c_Q}e^{C₄ρX}] + (c_{Q,2} + ρ)I`, `C₄ = 3M/2`.
* **`affK_blockData`**: a `FarBlockData` for the covariances of `affModelK` on `Θ_far` from
  (FR1) (`affK_farFR1_ctr`), (FR3) (`log_affine_sep` with `x_k(Q) = log(f_{c_Q}/f₀)(sm) = α - β log(a+|sm|²)`,
  `β = c_{Q,1}`, `b_β ≤ |β| ≤ R`), `δ'` (`deltaPrime_fplus`) and, as the only (FR2) input, the normalized bounds
  of the statistic (rows `w`) for the truth, the signal part of every `Σ⁺` with centre in `φ(Θ_far)` and its noise
  part, on every subset of `𝒦 = bandIdx d s K H` (nominal values `D₀ = c_N f₀(sm)`, `D_g = c_N f⁺(sm)`).
* `affC4`, `affFplus` (`f⁺_p = f_pe^{C₄ρX}`), **`AffFR2`** (the (FR2) input), `affLogRatio` (`log(f_p/f₀)` is
  log-affine), `affK_Sig_zero` (`Σₙ(0,η₀) = Σ[f₀] + σ₀²I`).
* **`affFR2_of_parts`**: `AffFR2` from the three `lem:nlsparse`(a)-shaped parts: signal bound at `f₀`, the noise
  matrix `‖Δ(D₀)WWᵀΔ(D₀)‖ ≤ ν`, signal bound at every `f⁺_p`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBeta

open MeasureTheory Filter Topology Set GaussianLean GaussianLean.Skeleton MLEJets.Bridge MLEJets.FarBlocks
open scoped Matrix Matrix.Norms.L2Operator

variable {d : ℕ} {r : ℕ} (a : P2Vec r → ℝ) {βm β0 : ℝ} (ha : ∀ η, 0 < a η) (hdm : (d : ℝ) < 2 * βm)
  (hmβ : βm < β0) (τ0 : ℝ) (η0 : P2Vec r)

/-- **`affK_farFR1` with the centres and the upper bracket.** -/
theorem affK_farFR1_ctr (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (n : ℕ) (Θfar : Set ((Fin (2 + 1) → ℝ) × P2Vec r)) (hne : Θfar.Nonempty)
    {R Rσ : ℝ} (hR0 : 0 ≤ R) (hRβ : R ≤ (β0 - βm) / 2)
    (hΘ : ∀ θ ∈ Θfar, θ.2 = η0 ∧
      |affRaw ((linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) σ0sq n θ.1 0| ≤ R ∧
      |affRaw ((linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) σ0sq n θ.1 1| ≤ R ∧
      |affRaw ((linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) σ0sq n θ.1 2| ≤ Rσ)
    {ρ s : ℝ} (hρ : 0 < ρ)
    (hρ1 : (3 : ℕ) * (2 * |L n| + |Real.log (a η0)| + 3) / 2 * ρ ≤ 1)
    (hρs : (3 : ℕ) * (2 * |L n| + |Real.log (a η0)| + 3) / 2 * ρ ≤ 2 * (β0 - R) - s) (hs : (d : ℝ) < s)
    {n' C₂ C' Cρ σlo : ℝ} (hn : 3 ≤ (K n : ℝ)) (hnn : n' = K n) (hC₂ : 0 ≤ C₂) (hσlo : 0 < σlo)
    (hσl : ∀ θ ∈ Θfar,
      σlo ≤ affRaw ((linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) σ0sq n θ.1 2)
    (hρσ : ρ ≤ σlo / 2) (hρn : n' ^ (-Cρ) ≤ ρ)
    (hC' : 8 * ((3 : ℕ) * (2 * |L n| + |Real.log (a η0)| + 3) / 2) * (C₂ + 1) ≤ C') (hC'σ : 8 ≤ C' * σlo)
    (hexp : 2 + Cρ ≤ C₂ * (s - d))
    (hnK : 4 * (Real.exp (τ0 + R + 2 * |L n| * R) * (2 / min (a η0) 1) ^ (β0 + R) * Real.exp 1 * d *
      volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) / (s - d)) / (C' * σlo) ≤ n') :
    ∃ A : FarFR1 ((Fin (2 + 1) → ℝ) × P2Vec r) (Fin 3 → ℤ)
        (fun θ => (affCNat a ha hdm hmβ τ0 η0 L K xd σ0sq hσ).toGauss.farCov.Sig n θ.1 θ.2) Θfar,
      A.δ = C' * ρ * Real.log n' ∧ (A.s.card : ℝ) ≤ (4 * max R Rσ / ρ + 2) ^ 3 ∧
      ∃ c : (Fin 3 → ℤ) → (Fin 3 → ℝ),
        (∀ k, c k ∈ (fun θ : (Fin (2 + 1) → ℝ) × P2Vec r =>
          affRaw ((linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) σ0sq n θ.1) '' Θfar) ∧
        (∀ k, @Eq (Matrix (Fin (K n)) (Fin (K n)) ℝ) (A.Sp k) (specCov volume (xd n) (fun ω =>
          expFam (linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).f0 (affPsi a η0 L n) (c k) ω *
            Real.exp ((3 : ℕ) * (2 * |L n| + |Real.log (a η0)| + 3) / 2 * ρ * (1 + Real.log (1 + ‖ω‖)))) +
          (c k 2 + ρ) • 1)) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  set P := linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0
  set Δ := P.natΔ L K xd σ0sq
  set M : ℝ := 2 * |L n| + |Real.log (a η0)| + 3
  have hM : 0 ≤ M := by positivity
  have hβm0 : 0 < βm := by
    have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    linarith
  set U : Set (Fin 3 → ℝ) := {p | -((β0 - βm) / 2) ≤ p 1}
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
    show -((β0 - βm) / 2) ≤ affRaw Δ σ0sq n θ.1 1
    linarith
  have hfi : ∀ p ∈ U, Integrable (expFam P.f0 (affPsi a η0 L n) p) := fun p hp => by
    have : -((β0 - βm) / 2) ≤ p 1 := hp
    exact affExpFam_integrable a ha hdm hmβ τ0 η0 L n (by linarith)
  have hfS : ∀ p ∈ S, ∀ ω, expFam P.f0 (affPsi a η0 L n) p ω ≤
      (Real.exp (τ0 + R + 2 * |L n| * R) * (2 / min (a η0) 1) ^ (β0 + R)) * (1 + ‖ω‖) ^ (-(2 * (β0 - R))) := by
    rintro _ ⟨θ, hθ, rfl⟩ ω
    exact affExpFam_le a ha hdm hmβ τ0 η0 L n (by linarith) (hΘ θ hθ).2.1 (hΘ θ hθ).2.2.1 ω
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
      ((affCNat a ha hdm hmβ τ0 η0 L K xd σ0sq hσ).toGauss.farCov.Sig n θ.1 θ.2)
      (specCov volume (xd n) (expFam P.f0 (affPsi a η0 L n) (φ θ)) + (φ θ 2) • 1) := by
    intro θ hθ
    have hu : -((β0 - βm) / 2) ≤ Δ n 1 * θ.1 1 := by
      have h1 : |Δ n 1 * θ.1 1| ≤ R := (hΘ θ hθ).2.2.1
      have := (abs_le.1 h1).1
      linarith
    rw [(hΘ θ hθ).1]
    exact affK_farCov_Sig_expFam a ha hdm hmβ τ0 η0 L K xd σ0sq hσ n θ.1 hu
  have hfr : (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) = d := by rw [finrank_euclideanSpace_fin]
  obtain ⟨A, hAδ, hAcard, c, hcS, -, hSp⟩ := farFR1_expFam volume (xd n) (q := 3) (fun ω => Real.exp_pos _) hM
    (fun ω j => affPsi_bound a η0 (ha η0) L n ω j) hfi hU (nv := fun p => p 2) hρ hnv hSU
    (hne.image φ) (le_trans hR0 (le_max_left _ _)) hSR
    (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (div_nonneg zero_le_two (le_min (ha η0).le zero_le_one)) _))
    hfS hρ1 hρs (by rw [hfr]; exact hs) hn hnn hC₂ hσlo hσS hρσ hρn hC' hC'σ (by rw [hfr]; exact hexp)
    (by rw [hfr]; exact hnK) φ Θfar (fun θ hθ => ⟨θ, hθ, rfl⟩)
    (fun θ => (affCNat a ha hdm hmβ τ0 η0 L K xd σ0sq hσ).toGauss.farCov.Sig n θ.1 θ.2) hSig
  exact ⟨A, hAδ, hAcard, c, hcS, hSp⟩

/-- `C₄ = 3M/2`, `M = 2|Lₙ| + |log a(η₀)| + 3` (the constant of the brackets of (FR1)). -/
def affC4 (L : ℕ → ℝ) (n : ℕ) : ℝ := (3 : ℕ) * (2 * |L n| + |Real.log (a η0)| + 3) / 2

/-- The upper bracket density `f⁺_p = f_p e^{C₄ρX}`, `X(ω) = 1 + log(1+|ω|)`. -/
def affFplus (L : ℕ → ℝ) (n : ℕ) (ρ : ℝ) (p : Fin 3 → ℝ) (ω : EuclideanSpace ℝ (Fin d)) : ℝ :=
  expFam (linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).f0 (affPsi a η0 L n) p ω *
    Real.exp (affC4 a η0 L n * ρ * (1 + Real.log (1 + ‖ω‖)))

/-- **(FR2) for `affModelK` at one `n`, as normalized bounds of the statistic `X_k = ∑_i w_{k,i}Y_i`**, `k ∈ 𝒦 =
`bandIdx d s K H`, on every `S ⊆ 𝒦`: under the truth `Σₙ(0,η₀)` (nominal `D₀(k) = c_N f₀(sk)`, bound `ε + ε'`), under the
signal part `Σ[f⁺_p]` of the upper bracket of every centre `p ∈ P` (nominal `D_g(k) = c_N f⁺_p(sk)`, bound `ε`) and its
noise part `(p₂ + ρ)I` (normalized by `D₀`, bound `ε'`). In the paper: `lem:nlsparse`(a) at `f₀` and at `f⁺_p`
(`rowsOn_pVec_normalized`) and `nlsparse_noise`. -/
def AffFR2 (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (σ0sq : ℝ) (hσ : 0 < σ0sq)
    (n : ℕ) (P : Set (Fin 3 → ℝ)) (ρ sp Kf : ℝ) (H : Set (EuclideanSpace ℝ (Fin d)))
    (w : (Fin d → ℤ) → Fin (K n) → ℂ) (cN ε ε' : ℝ) : Prop :=
  ∀ p ∈ P, ∀ S ⊆ bandIdx d sp Kf H,
    ‖nrmDiag (nomOn (fun k => cN * (linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).f0 (lcPt d sp k)) S) *
        (rowsOn w S * @id (Matrix (Fin (K n)) (Fin (K n)) ℝ)
          ((affCNat a ha hdm hmβ τ0 η0 L K xd σ0sq hσ).toGauss.farCov.Sig n 0 η0) * (rowsOn w S)ᵀ) *
        nrmDiag (nomOn (fun k => cN * (linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).f0 (lcPt d sp k)) S) - 1‖
      ≤ ε + ε' ∧
    ‖nrmDiag (nomOn (fun k => cN * affFplus a ha hdm hmβ τ0 η0 L n ρ p (lcPt d sp k)) S) *
        (rowsOn w S * specCov volume (xd n) (affFplus a ha hdm hmβ τ0 η0 L n ρ p) * (rowsOn w S)ᵀ) *
        nrmDiag (nomOn (fun k => cN * affFplus a ha hdm hmβ τ0 η0 L n ρ p (lcPt d sp k)) S) - 1‖ ≤ ε ∧
    ‖nrmDiag (nomOn (fun k => cN * (linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).f0 (lcPt d sp k)) S) *
        (rowsOn w S * ((p 2 + ρ) • (1 : Matrix (Fin (K n)) (Fin (K n)) ℝ)) * (rowsOn w S)ᵀ) *
        nrmDiag (nomOn (fun k => cN * (linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).f0 (lcPt d sp k)) S)‖ ≤ ε'

/-- `log(f_p/f₀)(ω) = (p₀ + 2Lₙp₁) - p₁ log(a(η₀)+|ω|²)`. -/
theorem affLogRatio (L : ℕ → ℝ) (n : ℕ) (p : Fin 3 → ℝ) (ω : EuclideanSpace ℝ (Fin d)) :
    Real.log (expFam (linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).f0 (affPsi a η0 L n) p ω /
        (linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).f0 ω) =
      (p 0 + 2 * L n * p 1) - p 1 * Real.log (a η0 + ‖ω‖ ^ 2) := by
  have hf : 0 < (linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).f0 ω := Real.exp_pos _
  rw [expFam, mul_div_cancel_left₀ _ hf.ne', Real.log_exp, Fin.sum_univ_three]
  simp only [affPsi, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  ring

set_option maxHeartbeats 1600000 in
/-- **`FarBlockData` for `affModelK` at one `n`**: (FR1) (`affK_farFR1_ctr`), (FR3) (`log_affine_sep`, constants
`C₀ˢ, cˢ, c', Cˢ` fixed first) and `δ'` (`deltaPrime_fplus`) proved; the only remaining input is (FR2) (`AffFR2`) on
the centres `φ(Θ_far)`. Output: `δ = C'ρ log n'`, `δ' = 3C₄ρ log n'`, `𝒦 = bandIdx d s K H`, `𝒩 ≤ (4max(R,R_σ)/ρ+2)³`
and `cˢK^d/s^d ≤ 2#𝒦`. -/
theorem affK_blockData (hd : 1 ≤ d) :
    ∃ C₀s cs c' Cs : ℝ, 0 < C₀s ∧ 0 < cs ∧ 0 < c' ∧ 0 ≤ Cs ∧
    ∀ (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (n : ℕ) (Θfar : Set ((Fin (2 + 1) → ℝ) × P2Vec r)) (hne : Θfar.Nonempty)
    {R Rσ : ℝ} (hR0 : 0 ≤ R) (hRβ : R ≤ (β0 - βm) / 2)
    (hΘ : ∀ θ ∈ Θfar, θ.2 = η0 ∧
      |affRaw ((linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) σ0sq n θ.1 0| ≤ R ∧
      |affRaw ((linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) σ0sq n θ.1 1| ≤ R ∧
      |affRaw ((linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) σ0sq n θ.1 2| ≤ Rσ)
    {ρ s : ℝ} (hρ : 0 < ρ)
    (hρ1 : affC4 a η0 L n * ρ ≤ 1)
    (hρs : affC4 a η0 L n * ρ ≤ 2 * (β0 - R) - s) (hs : (d : ℝ) < s)
    {n' C₂ C' Cρ σlo : ℝ} (hn : 3 ≤ (K n : ℝ)) (hnn : n' = K n) (hC₂ : 0 ≤ C₂) (hσlo : 0 < σlo)
    (hσl : ∀ θ ∈ Θfar,
      σlo ≤ affRaw ((linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) σ0sq n θ.1 2)
    (hρσ : ρ ≤ σlo / 2) (hρn : n' ^ (-Cρ) ≤ ρ)
    (hC' : 8 * affC4 a η0 L n * (C₂ + 1) ≤ C') (hC'σ : 8 ≤ C' * σlo)
    (hexp : 2 + Cρ ≤ C₂ * (s - d))
    (hnK : 4 * (Real.exp (τ0 + R + 2 * |L n| * R) * (2 / min (a η0) 1) ^ (β0 + R) * Real.exp 1 * d *
      volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) / (s - d)) / (C' * σlo) ≤ n')
    (H : Set (EuclideanSpace ℝ (Fin d))) (u : EuclideanSpace ℝ (Fin d)) (hH : HalfSpaceLike H u)
    (Kf sp : ℝ) (hKf1 : 1 ≤ Kf) (hsp : 0 < sp) (hspK : sp ≤ Kf / C₀s) (hspd : √d * sp ≤ Kf / 4)
    (haK : a η0 ≤ 4 * Kf ^ 2 / 9) (hKfn : Kf ≤ n')
    {bβ : ℝ} (hbβ0 : 0 ≤ bβ)
    (hbβ : ∀ θ ∈ Θfar,
      bβ ≤ |affRaw ((linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) σ0sq n θ.1 1|)
    {c₀ Lb : ℝ}
    (hc₀ : c₀ / Lb ^ 2 ≤ c' * (bandCv d * min ((bβ * Real.log (3 / 2) / 2) ^ 2) 1 -
      Cs * (sp / Kf + 8 * R / Kf * sp)))
    (w : (Fin d → ℤ) → Fin (K n) → ℂ) {cN ε ε' : ℝ} (hcN : 0 < cN) (h0 : 0 ≤ ε) (h0' : 0 ≤ ε')
    (hε : ε + ε' ≤ 1 / 20)
    (hFR2 : AffFR2 a ha hdm hmβ τ0 η0 L K xd σ0sq hσ n
      ((fun θ : (Fin (2 + 1) → ℝ) × P2Vec r =>
        affRaw ((linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) σ0sq n θ.1) '' Θfar)
      ρ sp Kf H w cN ε ε'),
    ∃ B : FarBlockData ((Fin (2 + 1) → ℝ) × P2Vec r) (Fin 3 → ℤ) (Fin d → ℤ) c₀
        ((affCNat a ha hdm hmβ τ0 η0 L K xd σ0sq hσ).toGauss.farCov.Sig n 0 η0)
        (fun θ => (affCNat a ha hdm hmβ τ0 η0 L K xd σ0sq hσ).toGauss.farCov.Sig n θ.1 θ.2) Θfar,
      B.δ = C' * ρ * Real.log n' ∧ B.δ' = 3 * affC4 a η0 L n * ρ * Real.log n' ∧ B.ε = ε ∧ B.ε' = ε' ∧
      B.L = Lb ∧ B.K = bandIdx d sp Kf H ∧ (B.s.card : ℝ) ≤ (4 * max R Rσ / ρ + 2) ^ 3 ∧
      cs * Kf ^ d / sp ^ d ≤ 2 * (B.K.card : ℝ) := by
  have hd0 : 0 < d := hd
  obtain ⟨C₀s, cs, Cb, c', Cs, hC₀s, hcs, hCb, hc', hCs, HS⟩ := log_affine_sep (d := d) hd0
  refine ⟨C₀s, cs, c', Cs, hC₀s, hcs, hc', hCs, fun L K xd σ0sq hσ n Θfar hne R Rσ hR0 hRβ hΘ ρ s hρ hρ1 hρs hs
    n' C₂ C' Cρ σlo hn hnn hC₂ hσlo hσl hρσ hρn hC' hC'σ hexp hnK H u hH Kf sp hKf1 hsp hspK hspd haK hKfn bβ hbβ0
    hbβ c₀ Lb hc₀ w cN ε ε' hcN h0 h0' hε hFR2 => ?_⟩
  set P := linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0
  set Δ := P.natΔ L K xd σ0sq
  set φ : (Fin (2 + 1) → ℝ) × P2Vec r → Fin 3 → ℝ := fun θ => affRaw Δ σ0sq n θ.1
  obtain ⟨A, hAδ, hAcard, c, hcS, hSp⟩ := affK_farFR1_ctr a ha hdm hmβ τ0 η0 hd L K xd σ0sq hσ n Θfar hne hR0 hRβ
    hΘ hρ hρ1 hρs hs hn hnn hC₂ hσlo hσl hρσ hρn hC' hC'σ hexp hnK
  obtain ⟨hcnt, -, hsepL⟩ := HS H u hH Kf sp hKf1 hsp hspK hspd
  have hf0 : ∀ ω, 0 < P.f0 ω := fun ω => Real.exp_pos _
  have hfp : ∀ p ω, 0 < affFplus a ha hdm hmβ τ0 η0 L n ρ p ω := fun p ω =>
    mul_pos (expFam_pos hf0 _ p ω) (Real.exp_pos _)
  set Kb := bandIdx d sp Kf H
  set D₀ : (Fin d → ℤ) → ℝ := fun k => cN * P.f0 (lcPt d sp k)
  set Dg : (Fin 3 → ℤ) → (Fin d → ℤ) → ℝ := fun Q k => cN * affFplus a ha hdm hmβ τ0 η0 L n ρ (c Q) (lcPt d sp k)
  set Ssig : (Fin 3 → ℤ) → Matrix (Fin (K n)) (Fin (K n)) ℝ := fun Q =>
    specCov volume (xd n) (affFplus a ha hdm hmβ τ0 η0 L n ρ (c Q))
  set Sn : (Fin 3 → ℤ) → Matrix (Fin (K n)) (Fin (K n)) ℝ := fun Q => (c Q 2 + ρ) • 1
  set xc : (Fin 3 → ℤ) → (Fin d → ℤ) → ℝ := fun Q k =>
    Real.log (expFam P.f0 (affPsi a η0 L n) (c Q) (lcPt d sp k) / P.f0 (lcPt d sp k))
  -- properties of the centres
  have hcprop : ∀ Q, σlo ≤ c Q 2 ∧ bβ ≤ |c Q 1| ∧ |c Q 1| ≤ R := fun Q => by
    obtain ⟨θ, hθ, hθc⟩ := hcS Q
    rw [← hθc]
    exact ⟨hσl θ hθ, hbβ θ hθ, (hΘ θ hθ).2.2.1⟩
  have hS₀ : ((affCNat a ha hdm hmβ τ0 η0 L K xd σ0sq hσ).toGauss.farCov.Sig n 0 η0).IsHermitian :=
    ((affCNat a ha hdm hmβ τ0 η0 L K xd σ0sq hσ).toGauss.farCov.Sig_pd n 0 η0).isHermitian
  have hSsig : ∀ Q, (Ssig Q).IsHermitian := fun Q => by
    simp only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Ssig]
    exact specCov_symm _ _
  have hSn : ∀ Q, (Sn Q).PosSemidef := fun Q => by
    have : 0 ≤ c Q 2 + ρ := by linarith [(hcprop Q).1]
    exact Matrix.PosSemidef.one.smul this
  have hsplit : ∀ Q, Ssig Q + Sn Q = A.Sp Q := fun Q => (hSp Q).symm
  have hN : ∀ Q, ∀ S ⊆ Kb,
      ‖nrmDiag (nomOn D₀ S) * (rowsOn w S * @id (Matrix (Fin (K n)) (Fin (K n)) ℝ)
        ((affCNat a ha hdm hmβ τ0 η0 L K xd σ0sq hσ).toGauss.farCov.Sig n 0 η0) * (rowsOn w S)ᵀ) * nrmDiag (nomOn D₀ S) - 1‖ ≤ ε + ε' ∧
      ‖nrmDiag (nomOn (Dg Q) S) * (rowsOn w S * Ssig Q * (rowsOn w S)ᵀ) * nrmDiag (nomOn (Dg Q) S) - 1‖ ≤ ε ∧
      ‖nrmDiag (nomOn D₀ S) * (rowsOn w S * Sn Q * (rowsOn w S)ᵀ) * nrmDiag (nomOn D₀ S)‖ ≤ ε' :=
    fun Q S hS => hFR2 (c Q) (hcS Q) S hS
  have hδ' : ∀ Q ∈ A.s, ∀ k ∈ Kb, |Real.log (Dg Q k / D₀ k) - xc Q k| ≤ 3 * affC4 a η0 L n * ρ * Real.log n' := by
    intro Q _ k hk
    have hmem := (mem_bandIdx hsp k).1 hk
    have hkn : ‖lcPt d sp k‖ ≤ n' := hmem.1.2.trans hKfn
    have hC4 : 0 ≤ affC4 a η0 L n * ρ := mul_nonneg (by unfold affC4; positivity) hρ.le
    exact deltaPrime_fplus hcN hC4 (by rw [hnn]; exact hn) (hf0 _) (expFam_pos hf0 _ (c Q) _) hkn
  have hsep : ∀ Q ∈ A.s, c₀ * (2 * Kb.card) / Lb ^ 2 ≤ ∑ k ∈ Kb, min (xc Q k ^ 2) 1 := by
    intro Q _
    obtain ⟨hσQ, hbQ, hRQ⟩ := hcprop Q
    have hx : ∀ k, xc Q k = (c Q 0 + 2 * L n * c Q 1) - c Q 1 * Real.log (a η0 + ‖lcPt d sp k‖ ^ 2) :=
      fun k => affLogRatio a ha hdm hmβ τ0 η0 L n (c Q) (lcPt d sp k)
    simp only [hx]
    refine le_trans ?_ (hsepL (c Q 0 + 2 * L n * c Q 1) (c Q 1) (a η0) (ha η0).le haK)
    have hm0 : 0 ≤ 2 * (Kb.card : ℝ) := by positivity
    have hmin : min ((bβ * Real.log (3 / 2) / 2) ^ 2) 1 ≤ min ((c Q 1 * Real.log (3 / 2) / 2) ^ 2) 1 := by
      refine min_le_min_right _ ?_
      have hl : 0 ≤ Real.log (3 / 2) / 2 := by have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 3 / 2); positivity
      rw [mul_div_assoc, mul_div_assoc, mul_pow, mul_pow]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      rw [← sq_abs (c Q 1)]
      exact pow_le_pow_left₀ hbβ0 hbQ 2
    have hrem : Cs * (sp / Kf + 8 * |c Q 1| / Kf * sp) ≤ Cs * (sp / Kf + 8 * R / Kf * sp) := by
      refine mul_le_mul_of_nonneg_left ?_ hCs
      have hK0 : 0 < Kf := by linarith
      gcongr
    have hcv : 0 ≤ bandCv d := (bandCv_pos hd0).le
    have hX : c₀ / Lb ^ 2 ≤ c' * (bandCv d * min ((c Q 1 * Real.log (3 / 2) / 2) ^ 2) 1 -
        Cs * (sp / Kf + 8 * |c Q 1| / Kf * sp)) := by
      refine hc₀.trans (mul_le_mul_of_nonneg_left ?_ hc'.le)
      have := mul_le_mul_of_nonneg_left hmin hcv
      linarith
    calc c₀ * (2 * Kb.card) / Lb ^ 2 = 2 * (Kb.card : ℝ) * (c₀ / Lb ^ 2) := by ring
      _ ≤ 2 * (Kb.card : ℝ) * (c' * (bandCv d * min ((c Q 1 * Real.log (3 / 2) / 2) ^ 2) 1 -
          Cs * (sp / Kf + 8 * |c Q 1| / Kf * sp))) := mul_le_mul_of_nonneg_left hX hm0
      _ = _ := by ring
  obtain ⟨B, hBs, hBδ, hBδ', hBε, hBε', hBL, hBK⟩ := farBlockData_of_rows (c₀ := c₀) A Ssig Sn hsplit hS₀ hSsig hSn
    w Kb (D₀ := D₀) (Dg := Dg) (fun k => mul_pos hcN (hf0 _)) (fun Q k => mul_pos hcN (hfp _ _)) h0 h0' hε hN xc
    hδ' hsep
  refine ⟨B, hBδ.trans hAδ, hBδ', hBε, hBε', hBL, hBK, ?_, ?_⟩
  · rw [hBs]; exact hAcard
  · rw [hBK]; exact hcnt

/-- **The truth in raw form**: `Σₙ(0, η₀) = Σ[f₀] + σ₀²I`. -/
theorem affK_Sig_zero (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (n : ℕ) :
    @Eq (Matrix (Fin (K n)) (Fin (K n)) ℝ) ((affCNat a ha hdm hmβ τ0 η0 L K xd σ0sq hσ).toGauss.farCov.Sig n 0 η0)
      (specCov volume (xd n) (linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).f0 + σ0sq • 1) := by
  have hβ : 0 ≤ (β0 - βm) / 2 := by linarith
  rw [affK_farCov_Sig_expFam a ha hdm hmβ τ0 η0 L K xd σ0sq hσ n 0 (by simp; linarith)]
  congr 2
  · funext ω
    simp [expFam, affRaw, affPsi, Fin.sum_univ_three]
  · simp [affRaw]

/-- **(FR2) from its three parts** (the shape of `lem:nlsparse`(a)): the signal bound at the truth `f₀` (`ε₀`), the
noise matrix `‖Δ(D₀)WWᵀΔ(D₀)‖ ≤ ν` (`nlsparse_noise`) and the signal bound at every `f⁺_p` (`ε`), with
`ε₀ + σ₀²ν ≤ ε + ε'` and `(p₂ + ρ)ν ≤ R_nν ≤ ε'` (`normalized_add_noise`). -/
theorem affFR2_of_parts (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (n : ℕ) (Pset : Set (Fin 3 → ℝ)) (ρ sp Kf : ℝ) (H : Set (EuclideanSpace ℝ (Fin d)))
    (wr : (Fin d → ℤ) → Fin (K n) → ℂ) (cN : ℝ) {ε₀ ν ε ε' Rn : ℝ}
    (hP : ∀ p ∈ Pset, 0 ≤ p 2 + ρ ∧ p 2 + ρ ≤ Rn) (hν : 0 ≤ ν)
    (h1 : ∀ S ⊆ bandIdx d sp Kf H,
      ‖nrmDiag (nomOn (fun k => cN * (linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).f0 (lcPt d sp k)) S) *
        (rowsOn wr S * specCov volume (xd n) (linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).f0 *
          (rowsOn wr S)ᵀ) *
        nrmDiag (nomOn (fun k => cN * (linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).f0 (lcPt d sp k)) S) - 1‖
        ≤ ε₀)
    (h2 : ∀ S ⊆ bandIdx d sp Kf H,
      ‖nrmDiag (nomOn (fun k => cN * (linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).f0 (lcPt d sp k)) S) *
        (rowsOn wr S * (rowsOn wr S)ᵀ) *
        nrmDiag (nomOn (fun k => cN * (linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).f0 (lcPt d sp k)) S)‖ ≤ ν)
    (h3 : ∀ p ∈ Pset, ∀ S ⊆ bandIdx d sp Kf H,
      ‖nrmDiag (nomOn (fun k => cN * affFplus a ha hdm hmβ τ0 η0 L n ρ p (lcPt d sp k)) S) *
        (rowsOn wr S * specCov volume (xd n) (affFplus a ha hdm hmβ τ0 η0 L n ρ p) * (rowsOn wr S)ᵀ) *
        nrmDiag (nomOn (fun k => cN * affFplus a ha hdm hmβ τ0 η0 L n ρ p (lcPt d sp k)) S) - 1‖ ≤ ε)
    (hε₀ : ε₀ + σ0sq * ν ≤ ε + ε') (hε' : Rn * ν ≤ ε') :
    AffFR2 a ha hdm hmβ τ0 η0 L K xd σ0sq hσ n Pset ρ sp Kf H wr cN ε ε' := by
  intro p hp S hS
  refine ⟨?_, h3 p hp S hS, ?_⟩
  · have e := affK_Sig_zero a ha hdm hmβ τ0 η0 L K xd σ0sq hσ n
    simp only [id]
    rw [e]
    refine (normalized_add_noise _ _ σ0sq _).trans ?_
    rw [abs_of_pos hσ]
    have := mul_le_mul_of_nonneg_left (h2 S hS) hσ.le
    linarith [h1 S hS]
  · have e : rowsOn wr S * ((p 2 + ρ) • (1 : Matrix (Fin (K n)) (Fin (K n)) ℝ)) * (rowsOn wr S)ᵀ =
        (p 2 + ρ) • (rowsOn wr S * (rowsOn wr S)ᵀ) := by
      rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
    rw [e, Matrix.mul_smul, Matrix.smul_mul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hP p hp).1]
    calc (p 2 + ρ) * _ ≤ Rn * ν := mul_le_mul (hP p hp).2 (h2 S hS) (norm_nonneg _)
          ((hP p hp).1.trans (hP p hp).2)
      _ ≤ ε' := hε'

end MLEJets.NlBeta
