import MLEJets.Bridge.NlBetaNoisyChaos_52m
import MLEJets.Bridge.NlBetaNoisyK_52m
import MLEJets.Bridge.P2NoisyNoiseBlock
import MLEJets.NlBetaAffNoiseRem
import MLEJets.NlBetaAffNoiseK
import MLEJets.Bridge.ExpSymbBand

/-!
# `prop:nlbeta`(c), general family: the identification trace bound from the field bound, (ID2) and the noise block

Paper: `supp/tool_kl.tex`, `prop:kl-ID`(a): (ID1) `tr(E_p²) ≥ κ{B_n − ½c₁Q_n − C₁} − C₂N'ₙr_n²` with `N'ₙ = o(n)`, the
remainder absorbed by the noise block (`lem:kl-main`(d)); (ID2) `∫r²dμ ≤ C(Q_n+1)`; used in the proof of the near
region of `prop:nlbeta`(c) (`supp/part2.tex` l.612–620: "Hence the divergence is at least `c|u|² − C` on `Uₙ`").

For a GENERAL `NlBetaFamily` with the natural norming (the model `modelG_52m`), this file is the
general-family version of `affL2RepNat_htr_of_field_rem` (affine Matérn link only):

* `inv_mul_sub_one_trace_52u`: `tr((G⁻¹S − 1)²) = tr(G⁻¹(S−G)G⁻¹(S−G))`;
* **`repG_trE_eq_52u`**: `tr(Eₙ(u)²) = tr(Σₙ(0)⁻¹XΣₙ(0)⁻¹X)`, `X = Σₙ(u) − Σₙ(0)`, for `repG_52m`;
* **`nlbeta_htr_of_field_rem_52u`**: on any sets `Uₙ` with `|Δₙₑuₑ/σ₀²| ≤ κ`, the field bound with a noise
  remainder `tr(Eₙ(u)²) ≥ c₁∑ₐu_a² − C₁ − εₙKₙ(σ_ε²(u) − σ₀²)²` (`a` over the jet coordinates, `εₙ → 0`) and (ID2)
  `tr(G⁻¹X_fG⁻¹X_f) ≤ C₂(∑ₐu_a² + 1)` (`X_f = Σ[f_u − f₀]`) give the identification bound `tr(Eₙ(u)²) ≥ c|u|² − C`
  (the noise coordinate through `trace_noise_lower` and `natΔ_last_sq_mul_ge`).

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBeta

open MeasureTheory Filter Topology Set Metric GaussianLean GaussianLean.Skeleton MLEJets.Bridge
open GaussianLean.L2Compression
open MLEJets.Bridge.P1ScoreFamily (jetΔ nc)
open scoped Matrix
open Matrix

variable {d : ℕ}

/-- `tr((G⁻¹S − 1)²) = tr(G⁻¹(S−G)G⁻¹(S−G))` for invertible `G`. -/
lemma inv_mul_sub_one_trace_52u {m : ℕ} (G S : Matrix (Fin m) (Fin m) ℝ) (hG : IsUnit G.det) :
    ((G⁻¹ * S - 1) * (G⁻¹ * S - 1)).trace = (G⁻¹ * (S - G) * G⁻¹ * (S - G)).trace := by
  have e : G⁻¹ * S - 1 = G⁻¹ * (S - G) := by rw [Matrix.mul_sub, Matrix.nonsing_inv_mul _ hG]
  rw [e]
  simp only [Matrix.mul_assoc]

namespace NlBetaFamily

variable {q r : ℕ} (P : NlBetaFamily q r d)
  (D2ℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ))
  (w : Fin q → EuclideanSpace ℝ (Fin d) → ℝ)
  (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (Δ : ℕ → Fin (q + 1) → ℝ)
  (hΔ : ∀ n a, 0 < Δ n a) (σ0sq : ℝ) (hσ : 0 < σ0sq) (κ Cs : ℝ)

/-- **`tr(Eₙ(u)²) = tr(Σₙ(0)⁻¹XΣₙ(0)⁻¹X)`** for the general-family representation `repG_52m`. -/
theorem repG_trE_eq_52u (n : ℕ) (u : P2Vec (q + 1)) :
    ((P.repG_52m D2ℓ w L K xd Δ hΔ σ0sq hσ κ Cs).E n u.ofLp *
        (P.repG_52m D2ℓ w L K xd Δ hΔ σ0sq hσ κ Cs).E n u.ofLp).trace =
      (((P.noisyCov L K xd Δ hΔ σ0sq hσ).Sig n 0 P.η0)⁻¹ *
        ((P.noisyCov L K xd Δ hΔ σ0sq hσ).Sig n u P.η0 - (P.noisyCov L K xd Δ hΔ σ0sq hσ).Sig n 0 P.η0) *
        ((P.noisyCov L K xd Δ hΔ σ0sq hσ).Sig n 0 P.η0)⁻¹ *
        ((P.noisyCov L K xd Δ hΔ σ0sq hσ).Sig n u P.η0 - (P.noisyCov L K xd Δ hΔ σ0sq hσ).Sig n 0 P.η0)).trace := by
  set C := P.noisyCov L K xd Δ hΔ σ0sq hσ
  have hW := P.noisyRepM_whitens L K xd Δ hΔ σ0sq hσ (P.noisyDrB_52m L Δ σ0sq) (P.noisyD2rB_52m D2ℓ L Δ σ0sq)
    (fun n a z => Cs * (Δ n a * P.noisyEnvB_52m w L (fun n => max (2 * 2 / L n) 0) σ0sq κ n a z))
  have h := (P.repG_52m D2ℓ w L K xd Δ hΔ σ0sq hσ κ Cs).trace_sig_sq_eq hW n u.ofLp
  simp only [WithLp.toLp_ofLp, WithLp.toLp_zero] at h
  exact h.symm.trans (inv_mul_sub_one_trace_52u _ _ (isUnit_iff_ne_zero.2 (C.Sig_pd n 0 C.η0).det_pos.ne'))

set_option maxHeartbeats 1000000 in
/-- **The identification bound from the field bound with a noise remainder and (ID2)** (general family, natural
norming; `prop:kl-ID`(a) with `lem:kl-main`(d)); see the module doc. -/
theorem nlbeta_htr_of_field_rem_52u (U : ℕ → Set (P2Vec (q + 1)))
    (hU : ∀ n, ∀ u ∈ U n, |nc (P.natΔ L K xd σ0sq) σ0sq n * u (Fin.last q)| ≤ κ)
    {c₁ C₁ C₂ : ℝ} (hc₁ : 0 < c₁) (hC₂ : 0 ≤ C₂) (hK : ∀ᶠ n in atTop, 0 < K n)
    (ε : ℕ → ℝ) (hε : Tendsto ε atTop (𝓝 0)) (hε0 : ∀ n, 0 ≤ ε n)
    (hfield : ∀ᶠ n in atTop, ∀ u ∈ U n, c₁ * (∑ a : Fin q, u (Fin.castSucc a) ^ 2) - C₁ -
        ε n * ((K n : ℝ) * ((P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).nv n u -
          σ0sq) ^ 2) ≤
      ((P.repG_52m D2ℓ w L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ κ Cs).E n u.ofLp *
        (P.repG_52m D2ℓ w L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ κ Cs).E n u.ofLp).trace)
    (hID2 : ∀ᶠ n in atTop, ∀ u ∈ U n,
      (((P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).Sig n 0 P.η0)⁻¹ *
        specCov volume ((P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).x n)
          (fun ω => (P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).F n u P.η0 ω -
            (P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).F n 0 P.η0 ω) *
        ((P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).Sig n 0 P.η0)⁻¹ *
        specCov volume ((P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).x n)
          (fun ω => (P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).F n u P.η0 ω -
            (P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).F n 0 P.η0 ω)).trace ≤
        C₂ * (∑ a : Fin q, u (Fin.castSucc a) ^ 2 + 1)) :
    ∃ c C : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u ∈ U n, c * ‖u‖ ^ 2 - C ≤
      ((P.repG_52m D2ℓ w L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ κ Cs).E n u.ofLp *
        (P.repG_52m D2ℓ w L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ κ Cs).E n u.ofLp).trace := by
  set C := P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ
  obtain ⟨c, Cc, ε₀, hc, hε₀, hcomb⟩ := field_noise_combine_rem (C₁ := C₁) hc₁ hC₂
  set D := (∫ ω, P.f0 ω) + σ0sq
  have hD : 0 < D := by
    have : 0 ≤ ∫ ω, P.f0 ω := integral_nonneg fun ω => by
      have h := C.F_nonneg 0 0 C.η0 ω
      rwa [P.noisy_F_zero L K xd _ _ σ0sq hσ 0] at h
    simp only [D]; linarith
  set κ' := Real.exp (-(2 * κ)) * (2 * σ0sq ^ 2) / D ^ 2
  have hκ' : 0 < κ' := by positivity
  refine ⟨c * min 1 κ', Cc, by positivity, ?_⟩
  filter_upwards [hK, hfield, hID2, (hε.const_mul (D ^ 2)).eventually (ge_mem_nhds (by simpa using hε₀))]
    with n hKn hFn' hIn hεn u hu
  have hFn := hFn' u hu
  have hT := P.repG_trE_eq_52u D2ℓ w L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ κ Cs n u
  have hN := C.trace_noise_lower n u
  have hF0 : C.F n 0 C.η0 = P.f0 := P.noisy_F_zero L K xd _ _ σ0sq hσ n
  have hDe : (∫ ω, C.F n 0 C.η0 ω) + C.σ0sq = D := by simp only [D]; rw [hF0]; rfl
  rw [hDe] at hN
  have hη : C.η0 = P.η0 := rfl
  rw [hη] at hN
  rw [hT] at hFn ⊢
  set Tr := ((C.Sig n 0 P.η0)⁻¹ * (C.Sig n u P.η0 - C.Sig n 0 P.η0) * (C.Sig n 0 P.η0)⁻¹ *
    (C.Sig n u P.η0 - C.Sig n 0 P.η0)).trace
  set t := C.nv n u - C.σ0sq
  set N := t ^ 2 * ((C.K n : ℝ) / D ^ 2)
  set Q := ∑ a : Fin q, u (Fin.castSucc a) ^ 2
  have hY := hIn u hu
  have hN2 : N / 2 = 1 / 2 * t ^ 2 * ((C.K n : ℝ) / D ^ 2) := by simp only [N]; ring
  have hN0 : 0 ≤ N := by simp only [N]; positivity
  have hFn2 : c₁ * Q - C₁ - D ^ 2 * ε n * N ≤ Tr := by
    have e : D ^ 2 * ε n * N = ε n * ((K n : ℝ) * t ^ 2) := by
      simp only [N]; field_simp; rfl
    rw [e]; exact hFn
  have hcb := hcomb Tr Q N _ (D ^ 2 * ε n) hN0 (mul_nonneg (sq_nonneg _) (hε0 n)) hεn hFn2
    (by rw [hN2]; exact hN) hY
  -- the noise order: `N ≥ κ'u_e²`
  have hΔ := P.natΔ_last_sq_mul_ge L K xd σ0sq hσ n hKn
  set Δe := P.natΔ L K xd σ0sq n (Fin.last q)
  have ht : t = σ0sq * (Real.exp (Δe * u (Fin.last q) / σ0sq) - 1) := by
    show σ0sq * Real.exp (Δe * u (Fin.last q) / σ0sq) - σ0sq = _
    ring
  have hs : |Δe * u (Fin.last q) / σ0sq| ≤ κ := by
    have := hU n u hu
    simp only [nc] at this
    rwa [div_mul_eq_mul_div] at this
  have ht2 : Real.exp (-(2 * κ)) * (Δe * u (Fin.last q)) ^ 2 ≤ t ^ 2 := by
    have h0 := sq_le_exp_sq_expm1 hs
    have e : (Δe * u (Fin.last q)) ^ 2 = σ0sq ^ 2 * (Δe * u (Fin.last q) / σ0sq) ^ 2 := by field_simp
    rw [e, ht, mul_pow]
    nlinarith [mul_le_mul_of_nonneg_left h0 (sq_nonneg σ0sq)]
  have hKC : ((C.K n : ℕ) : ℝ) = K n := rfl
  have hNk : κ' * u (Fin.last q) ^ 2 ≤ N := by
    have h1 : Real.exp (-(2 * κ)) * (2 * σ0sq ^ 2) * u (Fin.last q) ^ 2 ≤ t ^ 2 * (K n : ℝ) :=
      calc Real.exp (-(2 * κ)) * (2 * σ0sq ^ 2) * u (Fin.last q) ^ 2
          ≤ Real.exp (-(2 * κ)) * (Δe ^ 2 * (K n : ℝ)) * u (Fin.last q) ^ 2 := by gcongr
        _ = Real.exp (-(2 * κ)) * (Δe * u (Fin.last q)) ^ 2 * (K n : ℝ) := by ring
        _ ≤ t ^ 2 * (K n : ℝ) := by gcongr
    have e1 : κ' * u (Fin.last q) ^ 2 =
        Real.exp (-(2 * κ)) * (2 * σ0sq ^ 2) * u (Fin.last q) ^ 2 / D ^ 2 := by
      simp only [κ']; ring
    have e2 : N = t ^ 2 * (K n : ℝ) / D ^ 2 := by simp only [N, hKC]; ring
    rw [e1, e2]
    exact div_le_div_of_nonneg_right h1 (by positivity)
  have hnorm : ‖u‖ ^ 2 = Q + u (Fin.last q) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
    simp [Real.norm_eq_abs, sq_abs, Q]
  rw [hnorm]
  have hQ0 : 0 ≤ Q := Finset.sum_nonneg fun a _ => sq_nonneg _
  have hmκ : min 1 κ' ≤ κ' := min_le_right _ _
  have hm0 : 0 < min 1 κ' := lt_min one_pos hκ'
  have h01 : min 1 κ' * Q ≤ Q := mul_le_of_le_one_left hQ0 (min_le_left _ _)
  have h2 : min 1 κ' * u (Fin.last q) ^ 2 ≤ N := (mul_le_mul_of_nonneg_right hmκ (sq_nonneg _)).trans hNk
  have : c * min 1 κ' * (Q + u (Fin.last q) ^ 2) ≤ c * (Q + N) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith) hc.le
  linarith

end NlBetaFamily

end MLEJets.NlBeta
