import MLEJets.W.NlBetaAffEnvLow
import MLEJets.Bridge.K2r.W_NlBetaAffTrAsymp

/-! Generated (version 51m): the theorems of `W/NlBetaAffEnvLow.lean` used by
`thm:part2`(c), restated (names `…_K2r`) with two sets, `D` (bounded, holds the locations) and `D₂` (nonempty interior,
carries the fill-distance condition), and WITHOUT distinct locations: the injectivity hypothesis is replaced by
`(hx : True)` (it was only used for the whitening of the separated LPR sub-design in `constr2_mixed_concrete(_pow)`,
whose injectivity follows from the separation). Proofs as in the originals. -/
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false
namespace MLEJets.NlBetaW
open MLEJets.NlBeta
open MeasureTheory Filter Topology Set GaussianLean GaussianLean.Skeleton MLEJets.Bridge MLEJets.QuClose
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
variable {r : ℕ} (a : P2Vec r → ℝ) {βm β0 : ℝ} (ha : ∀ η, 0 < a η) (hdm : (d : ℝ) < 2 * βm)
  (hmβ : βm < β0) (Wq : WPar βm β0) (τ0 : ℝ) (η0 : P2Vec r)
open MLEJets.Part1Lower GaussianLean.R1 GaussianLean.Taper in

open MLEJets.Part1Lower GaussianLean.R1 GaussianLean.Taper in
/-- **The field lower bound of (ID1) for `affModelK` with the concrete envelope** (see the module docstring). -/
theorem aff_trE_lower_asymp_env_K2r (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ)
    (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (σ0sq : ℝ) (hσ : 0 < σ0sq) {D : Set E} (hDi : (interior D).Nonempty) (hx : True)
    (m : ℕ) (hmd : d ≤ m) (hβm : 2 * β0 < 2 * (m : ℝ) + 2)
    (h : ℕ → ℝ) (hh : ∀ n, 0 < h n) (hh0 : Tendsto h atTop (𝓝 0))
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D, ∃ i, dist (xd n i) y ≤ h n)
    (Kp : ℕ → ℝ) (hKp : ∀ᶠ n in atTop, Kp n ≤ h n ^ (-(1 - closeExp d m))) (hKp0 : ∀ᶠ n in atTop, 0 ≤ Kp n)
    {CK : ℝ} (hKpN : ∀ᶠ n in atTop, h n ^ d * (1 + Kp n) ^ (2 * β0) ≤ CK)
    (ρ : ℕ → ℝ) (hρT : Tendsto ρ atTop atTop) {α : ℝ} (hα : 0 ≤ α) (hβα : (d : ℝ) < 2 * (β0 - α))
    (Nf : ℕ → ℝ) (hNf : ∀ n, 0 < Nf n) (hLN : ∀ n, L n = Real.log (Nf n)) (Λ : ℝ)
    (θ : ℕ → ℝ) (hθ : Tendsto θ atTop (𝓝 0)) (hθ0 : ∀ n, 0 < θ n) :
    let P := linkNlBeta a Wq.data ha hdm hmβ τ0 η0
    let C := affCNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ
    let Δ := P.natΔ L K xd σ0sq
    ∃ (χ : E → ℝ) (Lc κ Cb Cc : ℝ) (ε' : ℕ → ℝ), IsTaper χ ∧ 0 < Lc ∧ 0 < κ ∧ 0 ≤ Cb ∧ 0 ≤ Cc ∧
      Tendsto ε' atTop (𝓝 0) ∧ ∀ R : ℝ, 0 ≤ R → ∀ η : ℝ, 0 < η → η ≤ 1 → ∀ᶠ n in atTop,
      ∀ u : Fin (2 + 1) → ℝ, -(Wq.h) ≤ Δ n 1 * u 1 → 2 * |Δ n 1 * u 1| ≤ α → |Δ n 1 * u 1| ≤ 1 →
      2 * maternCa (a η0) * |Δ n 1 * u 1| ≤ 1 → 4 * (2 * maternCa (a η0) * |Δ n 1 * u 1|) ≤ d →
      |Δ n 1 * u 1| * Real.log ((a η0 + Kp n ^ 2) / a η0) ≤ Λ →
      κ * ((1 - η) * ((∫ ω in closedAnnulus (ρ n) (Kp n), affG (d := d) (a η0) (Δ n 0 * u 0) (Δ n 1 * u 1) (L n) ω ^ 2) -
              ElatC d Cc (√d * (2 * Real.pi / Lc)) (ρ n) (Kp n) (Real.exp (Δ n 0 * u 0) - 1)
                (fun ω => affEnvM (a η0) (Nf n) (Δ n 0 * u 0) (Δ n 1 * u 1) ω +
                  |C.nv n (WithLp.toLp 2 u) - σ0sq| / θ n)
                (affEnvO (a η0) (Nf n) (Δ n 0 * u 0) (Δ n 1 * u 1))) -
            η⁻¹ * EdiagC d Cb R (tauR (angFT (cplx χ)) (2 * β0 + (d : ℝ) / 2) R) (ε' n) (ρ n) (Kp n)
              (fun ω => affEnvM (a η0) (Nf n) (Δ n 0 * u 0) (Δ n 1 * u 1) ω +
                  |C.nv n (WithLp.toLp 2 u) - σ0sq| / θ n)
              (affEnvO (a η0) (Nf n) (Δ n 0 * u 0) (Δ n 1 * u 1))) ≤
        ((affL2RepNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).E n u *
          (affL2RepNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).E n u).trace := by
  intro P C Δ
  have hca : 0 < ratioCa (a η0) := zero_lt_one.trans_le (one_le_ratioCa (ha η0))
  have hcm : 0 < Real.exp (-Λ) / ratioCa (a η0) := div_pos (Real.exp_pos _) hca
  have hCs : 1 ≤ Real.exp 2 * max 2 1 := by
    have h1 : 1 ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
    have h2 : (1 : ℝ) ≤ max 2 1 := le_max_right _ _
    nlinarith
  obtain ⟨χ, Lc, κ, Cb, Cc, ε', hχ, hLc, hκ, hCb, hCc, hε', H⟩ :=
    aff_trE_lower_asymp_K2r a ha hdm hmβ Wq τ0 η0 hd L K xd σ0sq hσ hDi hx m hmd hβm h hh hh0 hfill Kp hKp hKp0 hKpN
      ρ hρT hα hβα (Real.exp 2 * max 2 1) hcm θ hθ (fun n => (hθ0 n).le)
  refine ⟨χ, Lc, κ, Cb, Cc, ε', hχ, hLc, hκ, hCb, hCc, hε', fun R hR η hη0 hη1 => ?_⟩
  filter_upwards [H R hR η hη0 hη1] with n hn u hv1lo hv1α hv11 h2 h8 hΛ
  set v0 := Δ n 0 * u 0
  set v1 := Δ n 1 * u 1
  set t := C.nv n (WithLp.toLp 2 u) - σ0sq
  have hδ : 0 ≤ |t| / θ n := div_nonneg (abs_nonneg _) (hθ0 n).le
  have hcg : ∀ ω : E, (Real.exp v0 - 1) + affEnvG (a η0) (Nf n) v0 v1 ω = affG (a η0) v0 v1 (L n) ω := fun ω => by
    unfold affEnvG affG
    rw [hLN n, v1_maternLa (ha η0) (hNf n), Real.exp_add]; ring
  have hint : (∫ ω in closedAnnulus (ρ n) (Kp n), ((Real.exp v0 - 1) + affEnvG (d := d) (a η0) (Nf n) v0 v1 ω) ^ 2) =
      ∫ ω in closedAnnulus (ρ n) (Kp n), affG (d := d) (a η0) v0 v1 (L n) ω ^ 2 := by
    simp_rw [hcg]
  have key := hn u hv1lo hv1α hv11 (Real.exp v0 - 1) (affEnvG (a η0) (Nf n) v0 v1)
    (fun ω => affEnvM (a η0) (Nf n) v0 v1 ω + |t| / θ n) (affEnvO (a η0) (Nf n) v0 v1)
    (affEnvG_meas _ _ _ _) ((affEnvM_meas _ _ _ _).add_const _) (affEnvO_meas _ _ _ _)
    (fun S => (link_expm1_envSys hd (ha η0) (hNf n) v0 v1 h2 h8 S).add_const hCs hδ) hcg
    (fun ω hω => by
      have := affEnvM_ge (ha η0) (hNf n) v0 v1 Λ (Kp n) hΛ ω hω
      rw [hLN n]
      exact this.trans (le_add_of_nonneg_right hδ))
    (fun ω hω => by
      have hm0 : 0 ≤ affEnvM (a η0) (Nf n) v0 v1 ω :=
        (link_expm1_envSys hd (ha η0) (hNf n) v0 v1 h2 h8 univ).m_nonneg ω
      rw [mul_add, mul_div_cancel₀ _ (hθ0 n).ne']
      nlinarith [hθ0 n])
  rw [hint] at key
  exact key

end MLEJets.NlBetaW
end
