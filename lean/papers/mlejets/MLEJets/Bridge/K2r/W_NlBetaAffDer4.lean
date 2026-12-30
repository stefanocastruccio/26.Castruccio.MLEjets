import MLEJets.W.NlBetaAffDer4
import MLEJets.Bridge.K2r.NlBetaMaternAff

/-! Generated (version 51m): the theorems of `W/NlBetaAffDer4.lean` used by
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
open MeasureTheory Filter Topology Set Metric GaussianLean GaussianLean.Skeleton MLEJets.Bridge Module
open scoped ENNReal Matrix InnerProductSpace
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
variable {r : ℕ} (a : P2Vec r → ℝ) {βm β0 : ℝ} (ha : ∀ η, 0 < a η) (hdm : (d : ℝ) < 2 * βm)
  (hmβ : βm < β0) (Wq : WPar βm β0) (τ0 : ℝ) (η0 : P2Vec r)

set_option maxHeartbeats 1600000 in
/-- **The field part of `∂ᵥΣₙ(u)` on `P2near(1, L, 4, box)`, uniformly** (as `affID2_near4`, through
`affDer_at4`): there is `C₂ ≥ 0` with `tr(G⁻¹X_vG⁻¹X_v) ≤ C₂(v₀² + v₁²)` eventually, for every `u` in
`P2near(1, L, 4, box)` and every direction `v`, where `X_v = Σ[e^{s}(Δ₀v₀ + Δ₁v₁ℓ)f₀]`, `s = Δ₀u₀ + Δ₁u₁ℓ`. -/
theorem affDer_near4_K2r (s : ℝ) (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → E)
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (hL : ∀ n, L n = Lsc β0 (K n))
    {D D₂ : Set E} (hD : Bornology.IsBounded D) (hDi : (interior D₂).Nonempty) (hxD : ∀ n j, xd n j ∈ D)
    (hx : True) (A0 : P2Atoms (2 + 1) r K) (hK : Tendsto K atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D₂, ∃ i, dist (xd n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))))
    (w : ℝ → ℝ) (Cn : ℝ) {B : Fin (2 + 1) → ℝ} :
    ∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∀ᶠ n in atTop, ∀ u ∈ P2near (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn) 1 L 4
        (P2box ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) B) n,
      ∀ v : Fin (2 + 1) → ℝ,
      (((affCNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).Sig n 0 η0)⁻¹ *
        specCov volume ((affCNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).x n)
          (fun ω => Real.exp ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq n 0 * u 0 + (linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq n 1 * u 1 * (2 * L n - Real.log (a η0 + ‖ω‖ ^ 2))) *
            ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq n 0 * v 0 + (linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq n 1 * v 1 * (2 * L n - Real.log (a η0 + ‖ω‖ ^ 2))) *
            (linkNlBeta a Wq.data ha hdm hmβ τ0 η0).f0 ω) *
        ((affCNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).Sig n 0 η0)⁻¹ *
        specCov volume ((affCNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).x n)
          (fun ω => Real.exp ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq n 0 * u 0 + (linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq n 1 * u 1 * (2 * L n - Real.log (a η0 + ‖ω‖ ^ 2))) *
            ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq n 0 * v 0 + (linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq n 1 * v 1 * (2 * L n - Real.log (a η0 + ‖ω‖ ^ 2))) *
            (linkNlBeta a Wq.data ha hdm hmβ τ0 η0).f0 ω)).trace ≤ C₂ * (v 0 ^ 2 + v 1 ^ 2) := by
  set P := linkNlBeta a Wq.data ha hdm hmβ τ0 η0
  set M := max P.Cβ 2
  have hM : 0 ≤ M := le_max_of_le_right zero_le_two
  have hPβ : P.β0 = β0 := rfl
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hdl : (d : ℝ) < 2 * β0 := by rw [← hPβ]; exact P.dim_lt
  have hβ0 : 0 < β0 := by linarith
  obtain ⟨Cm, hCm0, hat⟩ := affDer_at4 a ha hdm hmβ Wq τ0 η0 hd L K xd σ0sq hσ hL hD hxD
  obtain ⟨⟨c₁, C₁, hc₁, hord⟩, -⟩ := linkNlBeta_natΔ_orders_K2r a Wq.data ha hdm hmβ τ0 η0 hd L K xd σ0sq
    hσ hL hD hDi hxD hx A0 hK hfill
  set C₁' := max C₁ 0
  refine ⟨Real.exp (2 * B 0) * 2 * (1 + M ^ 2) * Cm * C₁', by positivity, ?_⟩
  have hLT := tendsto_L_of_K hβ0 hL hK
  have hgap : 0 < Wq.h := by (have := Wq.pos; have := Wq.lt; linarith)
  have hgap2 : 0 < β0 - d / 2 := by linarith
  filter_upwards [hK.eventually_ge_atTop 1, hord, hLT.eventually_gt_atTop 0,
    hLT.eventually_ge_atTop (4 / (Wq.h)), hLT.eventually_ge_atTop (8 * M / (β0 - d / 2))]
    with n hK1 hordn hL0 hLg hLδ u hu v
  set Δ := P.natΔ L K xd σ0sq
  have hbox : ∀ i, |Δ n i * u i| ≤ B i := hu.1
  have hnear : |Δ n 1 * u 1| < 4 / L n := hu.2
  set v1 := Δ n 1 * u 1
  have hv1L : |v1| * L n ≤ 4 := by
    have := (lt_div_iff₀ hL0).1 hnear; linarith
  have hδ : 2 * M * |v1| ≤ β0 - d / 2 := by
    have h4 : 8 * M / L n ≤ β0 - d / 2 := by
      rw [div_le_iff₀ hL0]; rw [div_le_iff₀ hgap2] at hLδ; linarith
    have : 2 * M * |v1| ≤ 2 * M * (4 / L n) := mul_le_mul_of_nonneg_left hnear.le (by positivity)
    calc 2 * M * |v1| ≤ 2 * M * (4 / L n) := this
      _ = 8 * M / L n := by ring
      _ ≤ _ := h4
  have h := hat n (Δ n 0 * u 0) v1 (Δ n 0 * v 0) (Δ n 1 * v 1) (B 0) hK1 (hbox 0) hv1L hδ
  refine h.trans ?_
  set N := noiseFreq β0 (K n)
  have hNd : N ^ (d : ℝ) = N ^ d := Real.rpow_natCast N d
  rw [hNd]
  have hN0 : 0 ≤ N ^ d := by
    have : 0 < N := Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < K n by omega)) _
    positivity
  have o0 : (Δ n 0 * v 0) ^ 2 * N ^ d ≤ C₁' * v 0 ^ 2 := by
    have := (hordn 0).2
    have e : (Δ n 0 * v 0) ^ 2 * N ^ d = (Δ n (Fin.castSucc 0) ^ 2 * N ^ d) * v 0 ^ 2 := by
      rw [show (Fin.castSucc (0 : Fin 2) : Fin (2 + 1)) = 0 from rfl]; ring
    rw [e]
    exact mul_le_mul_of_nonneg_right (this.trans (le_max_left _ _)) (sq_nonneg _)
  have o1 : (Δ n 1 * v 1) ^ 2 * N ^ d ≤ C₁' * v 1 ^ 2 := by
    have := (hordn 1).2
    have e : (Δ n 1 * v 1) ^ 2 * N ^ d = (Δ n (Fin.castSucc 1) ^ 2 * N ^ d) * v 1 ^ 2 := by
      rw [show (Fin.castSucc (1 : Fin 2) : Fin (2 + 1)) = 1 from rfl]; ring
    rw [e]
    exact mul_le_mul_of_nonneg_right (this.trans (le_max_left _ _)) (sq_nonneg _)
  have hC1 : 0 ≤ C₁' := le_max_right _ _
  have hE := (Real.exp_pos (2 * B 0)).le
  calc Real.exp (2 * B 0) * (2 * ((Δ n 0 * v 0) ^ 2 + M ^ 2 * (Δ n 1 * v 1) ^ 2)) * (Cm * N ^ d)
      = Real.exp (2 * B 0) * 2 * Cm * ((Δ n 0 * v 0) ^ 2 * N ^ d + M ^ 2 * ((Δ n 1 * v 1) ^ 2 * N ^ d)) := by ring
    _ ≤ Real.exp (2 * B 0) * 2 * Cm * (C₁' * v 0 ^ 2 + M ^ 2 * (C₁' * v 1 ^ 2)) := by
        gcongr
    _ ≤ Real.exp (2 * B 0) * 2 * (1 + M ^ 2) * Cm * C₁' * (v 0 ^ 2 + v 1 ^ 2) := by
        have hX : 0 ≤ Real.exp (2 * B 0) * 2 * Cm * C₁' := by positivity
        have : C₁' * v 0 ^ 2 + M ^ 2 * (C₁' * v 1 ^ 2) ≤ C₁' * ((1 + M ^ 2) * (v 0 ^ 2 + v 1 ^ 2)) := by
          have h0 := sq_nonneg (v 0); have h1 := sq_nonneg (v 1); have hm2 := sq_nonneg M
          have : v 0 ^ 2 + M ^ 2 * v 1 ^ 2 ≤ (1 + M ^ 2) * (v 0 ^ 2 + v 1 ^ 2) := by nlinarith
          nlinarith
        calc Real.exp (2 * B 0) * 2 * Cm * (C₁' * v 0 ^ 2 + M ^ 2 * (C₁' * v 1 ^ 2))
            ≤ Real.exp (2 * B 0) * 2 * Cm * (C₁' * ((1 + M ^ 2) * (v 0 ^ 2 + v 1 ^ 2))) :=
              mul_le_mul_of_nonneg_left this (by positivity)
          _ = _ := by ring

end MLEJets.NlBetaW
end

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false
namespace MLEJets.NlBetaW
open MLEJets.NlBeta
open MeasureTheory Filter Topology Set Metric GaussianLean GaussianLean.Skeleton MLEJets.Bridge Module
open scoped ENNReal Matrix InnerProductSpace
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
variable {r : ℕ} (a : P2Vec r → ℝ) {βm β0 : ℝ} (ha : ∀ η, 0 < a η) (hdm : (d : ℝ) < 2 * βm)
  (hmβ : βm < β0) (Wq : WPar βm β0) (τ0 : ℝ) (η0 : P2Vec r)

set_option maxHeartbeats 1600000 in
/-- **`∂ᵥΣₙ(u)` on `P2near(1, L, 4, box)`, uniformly** (field part `affDer_near4`, noise part
`∂ᵥt = Δₑvₑe^{Δₑuₑ/σ₀²}` with `Δₑ²tr(G⁻²) = 2`, combined by `trace_inv_sq_add_le` with `δ = 1`): there is `C₃ ≥ 0`
with `tr(G⁻¹A_vG⁻¹A_v) ≤ C₃‖v‖²` eventually, for every `u` in `P2near(1, L, 4, box)` and every `v`, where
`A_v = Σ[e^{s}(Δ₀v₀ + Δ₁v₁ℓ)f₀] + Δₑvₑe^{Δₑuₑ/σ₀²}·I`. -/
theorem affDerSig_near4_K2r (s : ℝ) (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → E)
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (hL : ∀ n, L n = Lsc β0 (K n))
    {D D₂ : Set E} (hD : Bornology.IsBounded D) (hDi : (interior D₂).Nonempty) (hxD : ∀ n j, xd n j ∈ D)
    (hx : True) (A0 : P2Atoms (2 + 1) r K) (hK : Tendsto K atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D₂, ∃ i, dist (xd n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))))
    (w : ℝ → ℝ) (Cn : ℝ) {B : Fin (2 + 1) → ℝ} :
    ∃ C₃ : ℝ, 0 ≤ C₃ ∧ ∀ᶠ n in atTop, ∀ u ∈ P2near (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn) 1 L 4
        (P2box ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) B) n,
      ∀ v : Fin (2 + 1) → ℝ,
      (((affCNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).Sig n 0 η0)⁻¹ * (specCov volume ((affCNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).x n)
          (fun ω => Real.exp ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq n 0 * u 0 + (linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq n 1 * u 1 * (2 * L n - Real.log (a η0 + ‖ω‖ ^ 2))) *
            ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq n 0 * v 0 + (linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq n 1 * v 1 * (2 * L n - Real.log (a η0 + ‖ω‖ ^ 2))) *
            (linkNlBeta a Wq.data ha hdm hmβ τ0 η0).f0 ω) +
          ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq n 2 * v 2 * Real.exp ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq n 2 * u 2 / σ0sq)) • (1 : Matrix _ _ ℝ)) *
        ((affCNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).Sig n 0 η0)⁻¹ * (specCov volume ((affCNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).x n)
          (fun ω => Real.exp ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq n 0 * u 0 + (linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq n 1 * u 1 * (2 * L n - Real.log (a η0 + ‖ω‖ ^ 2))) *
            ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq n 0 * v 0 + (linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq n 1 * v 1 * (2 * L n - Real.log (a η0 + ‖ω‖ ^ 2))) *
            (linkNlBeta a Wq.data ha hdm hmβ τ0 η0).f0 ω) +
          ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq n 2 * v 2 * Real.exp ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq n 2 * u 2 / σ0sq)) • (1 : Matrix _ _ ℝ))).trace ≤ C₃ * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) := by
  set P := linkNlBeta a Wq.data ha hdm hmβ τ0 η0
  set C := affCNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ
  set T2 := B 2 / σ0sq
  obtain ⟨C₂, hC₂, h⟩ := affDer_near4_K2r a ha hdm hmβ Wq τ0 η0 s hd L K xd σ0sq hσ hL hD hDi hxD hx A0 hK hfill w Cn
    (B := B)
  refine ⟨2 * C₂ + 4 * Real.exp (2 * T2), by positivity, ?_⟩
  filter_upwards [h, hK.eventually_gt_atTop 0] with n hn hKn u hu v
  have hG : (C.Sig n 0 η0).PosDef := C.Sig_pd n 0 C.η0
  set X := specCov volume (C.x n) (fun ω => Real.exp (P.natΔ L K xd σ0sq n 0 * u 0 +
      P.natΔ L K xd σ0sq n 1 * u 1 * (2 * L n - Real.log (a η0 + ‖ω‖ ^ 2))) *
    (P.natΔ L K xd σ0sq n 0 * v 0 + P.natΔ L K xd σ0sq n 1 * v 1 * (2 * L n - Real.log (a η0 + ‖ω‖ ^ 2))) *
    P.f0 ω) with hXdef
  have hXs : Xᵀ = X := specCov_symm (μ := volume) (C.x n) _
  set t := P.natΔ L K xd σ0sq n 2 * v 2 * Real.exp (P.natΔ L K xd σ0sq n 2 * u 2 / σ0sq)
  have hB : (t • (1 : Matrix (Fin (C.K n)) (Fin (C.K n)) ℝ))ᵀ = t • 1 := by
    rw [Matrix.transpose_smul, Matrix.transpose_one]
  have hadd := trace_inv_sq_add_le hG hXs hB one_pos
  have e2 : ((C.Sig n 0 η0)⁻¹ * (t • (1 : Matrix (Fin (C.K n)) (Fin (C.K n)) ℝ)) * (C.Sig n 0 η0)⁻¹ *
      (t • 1)).trace = t ^ 2 * ((C.Sig n 0 η0)⁻¹ * (C.Sig n 0 η0)⁻¹).trace := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul]; ring
  rw [e2] at hadd
  have hY := hn u hu v
  have hΔ := P.natΔ_last_sq_mul_trace_inv_sq L K xd σ0sq hσ n hKn
  set Δe := P.natΔ L K xd σ0sq n 2
  have hΔe : Δe = P.natΔ L K xd σ0sq n (Fin.last 2) := rfl
  rw [← hΔe] at hΔ
  set τr := ((C.Sig n 0 η0)⁻¹ * (C.Sig n 0 η0)⁻¹).trace
  have hΔ' : Δe ^ 2 * τr = 2 := hΔ
  have hτ0 : 0 ≤ τr := by
    by_contra hneg
    push Not at hneg
    nlinarith [sq_nonneg Δe]
  have hs : Δe * u 2 / σ0sq ≤ T2 := by
    have h2 : |Δe * u 2| ≤ B 2 := hu.1 2
    exact div_le_div_of_nonneg_right ((le_abs_self _).trans h2) hσ.le
  have hex : Real.exp (Δe * u 2 / σ0sq) ^ 2 ≤ Real.exp (2 * T2) := by
    rw [← Real.exp_natCast_mul]; exact Real.exp_le_exp.2 (by push_cast; linarith)
  have hN : t ^ 2 * τr ≤ 2 * Real.exp (2 * T2) * v 2 ^ 2 := by
    calc t ^ 2 * τr = Real.exp (Δe * u 2 / σ0sq) ^ 2 * v 2 ^ 2 * (Δe ^ 2 * τr) := by simp only [t]; ring
      _ = 2 * (Real.exp (Δe * u 2 / σ0sq) ^ 2 * v 2 ^ 2) := by rw [hΔ']; ring
      _ ≤ 2 * (Real.exp (2 * T2) * v 2 ^ 2) := by gcongr
      _ = _ := by ring
  have hE0 : 0 ≤ Real.exp (2 * T2) := (Real.exp_pos _).le
  have hY' : (1 + 1) * ((C.Sig n 0 η0)⁻¹ * X * (C.Sig n 0 η0)⁻¹ * X).trace ≤ 2 * (C₂ * (v 0 ^ 2 + v 1 ^ 2)) := by
    norm_num; exact hY
  have hN' : (1 + (1 : ℝ)⁻¹) * (t ^ 2 * τr) ≤ 2 * (2 * Real.exp (2 * T2) * v 2 ^ 2) := by
    norm_num; linarith
  calc _ ≤ _ := hadd
    _ ≤ 2 * (C₂ * (v 0 ^ 2 + v 1 ^ 2)) + 2 * (2 * Real.exp (2 * T2) * v 2 ^ 2) := add_le_add hY' hN'
    _ ≤ (2 * C₂ + 4 * Real.exp (2 * T2)) * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) := by
        nlinarith [mul_nonneg hC₂ (sq_nonneg (v 2)), mul_nonneg hE0 (sq_nonneg (v 0)),
          mul_nonneg hE0 (sq_nonneg (v 1))]

end MLEJets.NlBetaW
end
