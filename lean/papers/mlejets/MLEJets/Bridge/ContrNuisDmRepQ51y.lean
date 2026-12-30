import MLEJets.Bridge.ContrNuisRem51y
import MLEJets.NlBetaQuNuisDm51o

/-!
# the chaos half of the pointwise contrast nuisance remainder for `repQ`

`contrNuisDm_trace_tendsto_repQ`: under the hypotheses of `nuisDm_trace_tendsto_repQ` (same rates, `AllHyp` of the
full data and `repQ`), for any injective contrast matrices `Aₙ`, `tr (Dᴬₙ(u,η))² → 0` for the contrast data
`contrCov C A` at every `u` and `η ∈ H₁`. Same proof; the last step uses `contr_nuisDm_trace_le` (the compressed
Hilbert–Schmidt bound, constant `c/2`) instead of `hs2_nuisDm'_le`.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBeta

open Filter Topology MeasureTheory Matrix Metric Set GaussianLean GaussianLean.Skeleton MLEJets.Bridge
open GaussianLean.Skeleton.LK GaussianLean.L2Compression GaussianLean.L2CosSin
open scoped ENNReal Matrix.Norms.L2Operator

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

namespace NlBetaFamily

variable {q r : ℕ} (P : NlBetaFamily q r d)

theorem contrNuisDm_trace_tendsto_repQ (hd : 0 < d) (L : ℕ → ℝ) (Kd : ℕ → ℕ) (x : ∀ n, Fin (Kd n) → E)
    (Δ : ℕ → Fin q → ℝ) (hx : ∀ n, Function.Injective (x n)) (Wh : (P.p1CovC L Kd x Δ).Whitening)
    (D2ℓ : (Fin q → ℝ) → P2Vec r → E → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ)) (γ : Fin q → ℝ) (b : ℕ → ℝ)
    (RΘ CF BH : ℝ) {Θc : Set (Fin q → ℝ)} {H H' : Set (P2Vec r)} (kl₁ kl₂ : ℕ → (Fin q → ℝ) → ℝ)
    (hN : P.QuNearF Θc H (fun j => GaussianLean.R1.wP (γ j)) RΘ CF BH)
    {γ' Cη : ℝ} {Dη : (Fin q → ℝ) → P2Vec r → E → (P2Vec r →L[ℝ] ℝ)}
    {D2η : (Fin q → ℝ) → P2Vec r → E → (P2Vec r →L[ℝ] P2Vec r →L[ℝ] ℝ)}
    {Dθη : (Fin q → ℝ) → P2Vec r → E → ((Fin q → ℝ) →L[ℝ] P2Vec r →L[ℝ] ℝ)}
    (hSB : P.QuNuisSB Θc H H' (fun j => GaussianLean.R1.wP (γ j)) γ' Cη Dη D2η Dθη) {K Dm : ℝ} (hK : 0 ≤ K)
    (hdec : ∀ θ ∈ Θc, ∀ η ∈ H, ∀ ω, |P.ℓ θ η ω - P.ℓ θ P.η0 ω| ≤ K * GaussianLean.R1.wP γ' ω)
    (hDm : ∀ η ∈ H, ‖η - P.η0‖ ≤ Dm)
    (hdens : ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ n ω, (P.p1CovC L Kd x Δ).DT n ω ≤ ENNReal.ofReal C₀)
    (hΔ : ∀ a, Tendsto (fun n => Δ n a) atTop (𝓝 0)) (hΔL : Tendsto (fun n => Δ n P.iβ * L n) atTop (𝓝 0))
    {cs : ℝ} (hcs : 0 < cs) (hK1 : ∀ n, 1 ≤ Kd n)
    (hsep : ∀ n j k, j ≠ k → cs * (Kd n : ℝ) ^ (-(1 / (d : ℝ))) ≤ dist (x n j) (x n k))
    {pbar bbar : ℝ} (hbbar : 0 ≤ bbar) (hpb : 2 * bbar ≤ pbar) (hs : (d : ℝ) < 2 * P.β0 - pbar)
    (hbn : ∀ᶠ n in atTop, b n ≤ bbar) (Atr : ℕ → ℝ) (hA1 : ∀ᶠ n in atTop, 1 ≤ Atr n)
    (hrate : Tendsto (fun n => (Kd n : ℝ) ^ (2 * P.β0 / d) * Atr n ^ ((d : ℝ) - (2 * P.β0 - pbar))) atTop (𝓝 0))
    (hΔA : Tendsto (fun n => Δ n P.iβ * Real.log (1 + Atr n)) atTop (𝓝 0)) (hb0 : Tendsto b atTop (𝓝 0))
    {k : ℕ → ℕ} (A : ∀ n, Matrix (Fin (Kd n)) (Fin (k n)) ℝ) (hA : ∀ n, Function.Injective (A n).mulVec) :
    ∀ (U 𝒰 : ℕ → Set (Fin q → ℝ)) (Ha H₁ : Set (P2Vec r)),
      AllHyp ((P.p1CovC L Kd x Δ).toCovData hx (P.p1CovC_pos L Kd x Δ) (P.DrC L Δ)).toExper
        (P.repQ L Kd x Δ Wh D2ℓ (fun j => GaussianLean.R1.wP (γ j)) b RΘ CF BH Θc H kl₁ kl₂) U 𝒰 Ha H₁ →
      ∀ (u : Fin q → ℝ), ∀ η ∈ H₁,
        Tendsto (fun n => (nuisDm (contrCov ((P.p1CovC L Kd x Δ).toCovData hx (P.p1CovC_pos L Kd x Δ)
          (P.DrC L Δ)) A hA) n u η * nuisDm (contrCov ((P.p1CovC L Kd x Δ).toCovData hx (P.p1CovC_pos L Kd x Δ)
          (P.DrC L Δ)) A hA) n u η).trace) atTop (𝓝 0) := by
  intro U 𝒰 Ha H₁ hA u η hη
  obtain ⟨hP, hF1, -, -, -, -, -, hN1, -, -, hB⟩ := hA
  obtain ⟨-, h𝒰b, -, -, -, -, hη0a, -, hH₁, -, -⟩ := hP
  obtain ⟨c₁, C₁, hc₁, hF1ev⟩ := hF1
  obtain ⟨CN, hN1'⟩ := hN1
  have hηa : η ∈ Ha := hH₁ hη
  have hηH : η ∈ H := hB η hηa
  have hη0a' : P.η0 ∈ Ha := hη0a
  have hγ' := hSB.γ'_gt
  have hdR : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hγ0 : 0 ≤ γ' := by linarith
  have hu𝒰 : ∀ᶠ n in atTop, u ∈ 𝒰 n :=
    (h𝒰b ‖u‖).mono fun n hn => hn (mem_closedBall_zero_iff.2 le_rfl)
  have h0𝒰 : ∀ᶠ n in atTop, (0 : Fin q → ℝ) ∈ 𝒰 n :=
    (h𝒰b 0).mono fun n hn => hn (mem_closedBall_self le_rfl)
  have hucal : ∀ᶠ n in atTop, u ∈ P.calU L Δ Θc b n := by
    filter_upwards [hu𝒰, hN1'] with n hn hN'; exact (hN' u hn η hηa).1
  have h0cal : ∀ᶠ n in atTop, (0 : Fin q → ℝ) ∈ P.calU L Δ Θc b n := by
    filter_upwards [h0𝒰, hN1'] with n hn hN'; exact (hN' 0 hn η hηa).1
  have hσ := P.cptN_sub_tendsto L Δ hΔ hΔL u
  have hβeq : ∀ n, |P.cptN L Δ n u P.iβ - P.ϑ0 P.iβ| = |Δ n P.iβ| * |u P.iβ| := fun n => by
    rw [P.cptN_beta, add_sub_cancel_left, abs_mul]
  have hβ0 : Tendsto (fun n => |P.cptN L Δ n u P.iβ - P.ϑ0 P.iβ|) atTop (𝓝 0) := by
    simp only [hβeq]; simpa using (hΔ P.iβ).abs.mul_const |u P.iβ|
  have hβ : Tendsto (fun n => |P.cptN L Δ n u P.iβ - P.ϑ0 P.iβ| * Real.log (1 + Atr n)) atTop (𝓝 0) := by
    have h := hΔA.abs.mul_const |u P.iβ|
    rw [abs_zero, zero_mul] at h
    refine h.congr' ?_
    filter_upwards [hA1] with n hA
    have hl : 0 ≤ Real.log (1 + Atr n) := Real.log_nonneg (by linarith)
    rw [hβeq, abs_mul, abs_of_nonneg hl]; ring
  have hE1 := P.norm_Emat_incr_tendsto hd L Kd x Δ Wh hN hcs hx hK1 hsep b hbbar hpb hs hbn Atr hA1 hrate
    hucal hσ hβ hηH
  have hE2 := P.norm_Emat_incr_tendsto hd L Kd x Δ Wh hN hcs hx hK1 hsep b hbbar hpb hs hbn Atr hA1 hrate
    hucal hσ hβ hN.η0mem
  have hz : ∀ n, P1CovData.Emat Wh n 0 P.η0 = 0 := fun n => P1CovData.Emat_zero_base Wh n
  simp only [hz, sub_zero] at hE2
  have hM := P.hs2_mixed_tendsto L Kd x Δ Wh hN hSB hK hdec hDm hdens (hucal.mono fun n hn => hn.1) hσ hβ0 hηH
  -- the Hilbert–Schmidt bounds of the nuisance increments
  obtain ⟨C₀, hC₀, hD⟩ := hdens
  have hgD : ∀ n (ω : E), (P.p1CovC L Kd x Δ).gD n ω ≤ C₀ := fun n ω =>
    (ENNReal.ofReal_le_ofReal_iff hC₀).1 (hD n ω)
  have hb' : ∀ᶠ n in atTop, b n ≤ (γ' - d / 2) / 4 :=
    (hb0.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < (γ' - d / 2) / 4))).mono fun n hn => hn.le
  set Cd := C₀ * ((Real.exp ((1 + CF) * RΘ + BH) * (Real.exp K * K)) ^ 2 * ∫ ω : E, (1 + ‖ω‖) ^ (-(γ' + d / 2)))
  have hHS : ∀ᶠ n in atTop, hs2 (P1CovData.Emat Wh n u η - P1CovData.Emat Wh n u P.η0) ≤ Cd ∧
      hs2 (P1CovData.Emat Wh n 0 η) ≤ Cd := by
    filter_upwards [hucal, h0cal, hb'] with n hun h0n hbn'
    obtain ⟨i1, b1⟩ := P.int_rdiff_sq_le L Kd x Δ hN Wh hK hγ0 hdec (s := γ' + d / 2) (bbar := (γ' - d / 2) / 4)
      (by linarith) (by linarith) hC₀ hgD b hbn' hun hηH
    obtain ⟨i2, b2⟩ := P.int_rdiff_sq_le L Kd x Δ hN Wh hK hγ0 hdec (s := γ' + d / 2) (bbar := (γ' - d / 2) / 4)
      (by linarith) (by linarith) hC₀ hgD b hbn' h0n hηH
    have m1 : Measurable fun ω => (P.p1CovC L Kd x Δ).rE n u η ω - (P.p1CovC L Kd x Δ).rE n u P.η0 ω :=
      ((P.p1CovC L Kd x Δ).measurable_rE n u η).sub ((P.p1CovC L Kd x Δ).measurable_rE n u P.η0)
    have m2 : Measurable fun ω => (P.p1CovC L Kd x Δ).rE n 0 η ω - (P.p1CovC L Kd x Δ).rE n 0 P.η0 ω :=
      ((P.p1CovC L Kd x Δ).measurable_rE n 0 η).sub ((P.p1CovC L Kd x Δ).measurable_rE n 0 P.η0)
    refine ⟨?_, ?_⟩
    · rw [P1CovData.Emat_sub_eq]
      exact (P1CovData.hs2_l2Mat_fst_le Wh n m1 i1).trans b1
    · have e : P1CovData.Emat Wh n 0 η = P1CovData.Emat Wh n 0 η - P1CovData.Emat Wh n 0 P.η0 := by
        rw [hz, sub_zero]
      rw [e, P1CovData.Emat_sub_eq]
      exact (P1CovData.hs2_l2Mat_fst_le Wh n m2 i2).trans b2
  -- the bound
  set c := c₁ / 2
  have hlim : Tendsto (fun n => 4 * (c⁻¹ ^ 4 * ‖P1CovData.Emat Wh n u P.η0‖ ^ 2 * Cd) +
      4 * (c⁻¹ ^ 2 * hs2 (P1CovData.Emat Wh n u η - P1CovData.Emat Wh n u P.η0 - P1CovData.Emat Wh n 0 η)) +
      2 * (c⁻¹ ^ 4 * ‖P1CovData.Emat Wh n u η - P1CovData.Emat Wh n 0 η‖ ^ 2 * Cd)) atTop (𝓝 0) := by
    have t1 := (((hE2.pow 2).const_mul (c⁻¹ ^ 4)).mul_const Cd).const_mul 4
    have t2 := (hM.const_mul (c⁻¹ ^ 2)).const_mul 4
    have t3 := (((hE1.pow 2).const_mul (c⁻¹ ^ 4)).mul_const Cd).const_mul 2
    simpa using (t1.add t2).add t3
  set R := (P.p1CovC L Kd x Δ).l2Rep Wh (P.DrC L Δ) (fun _ _ _ _ _ => 0) (fun _ _ _ => 0)
  have hW : R.WhitensCov ((P.p1CovC L Kd x Δ).toCovData hx (P.p1CovC_pos L Kd x Δ) (P.DrC L Δ)).Sig Wh.W := P1CovData.l2Rep_whitens _ _ _
  have hηR : R.η₀ = ((P.p1CovC L Kd x Δ).toCovData hx (P.p1CovC_pos L Kd x Δ) (P.DrC L Δ)).η₀ := rfl
  have hint : ∀ n u η, R.IntSymb n (R.r n u η) := fun n u η => P1CovData.l2Rep_intSymb n u η
  refine squeeze_zero' ?_ ?_ hlim
  · refine Eventually.of_forall fun n => ?_
    rw [(contrCov ((P.p1CovC L Kd x Δ).toCovData hx (P.p1CovC_pos L Kd x Δ) (P.DrC L Δ)) A hA).trace_nuisDm_eq_l2 (R.whitens_contr _ A hA hW hηR hint) hηR n u η]
    exact hs2_nonneg _
  filter_upwards [hF1ev, hu𝒰, h0𝒰, hHS] with n hFn hun h0n hHSn
  have hsa : ∀ i, c₁ ≤ 1 + (P1CovData.Emat_isHermitian Wh n u η).eigenvalues i := fun i => (hFn u hun η hηa i).1
  have hsb : ∀ i, c₁ ≤ 1 + (P1CovData.Emat_isHermitian Wh n 0 η).eigenvalues i := fun i => (hFn 0 h0n η hηa i).1
  have hsc : ∀ i, c₁ ≤ 1 + (P1CovData.Emat_isHermitian Wh n u P.η0).eigenvalues i :=
    fun i => (hFn u hun P.η0 hη0a' i).1
  have hb : (nuisDm (contrCov ((P.p1CovC L Kd x Δ).toCovData hx (P.p1CovC_pos L Kd x Δ) (P.DrC L Δ)) A hA) n u η * nuisDm (contrCov ((P.p1CovC L Kd x Δ).toCovData hx (P.p1CovC_pos L Kd x Δ) (P.DrC L Δ)) A hA) n u η).trace ≤
      4 * (c⁻¹ ^ 4 * ‖P1CovData.Emat Wh n u P.η0‖ ^ 2 *
        hs2 (P1CovData.Emat Wh n u η - P1CovData.Emat Wh n u P.η0)) +
      4 * (c⁻¹ ^ 2 * hs2 (P1CovData.Emat Wh n u η - P1CovData.Emat Wh n u P.η0 - P1CovData.Emat Wh n 0 η)) +
      2 * (c⁻¹ ^ 4 * ‖P1CovData.Emat Wh n u η - P1CovData.Emat Wh n 0 η‖ ^ 2 * hs2 (P1CovData.Emat Wh n 0 η)) :=
    contr_nuisDm_trace_le ((P.p1CovC L Kd x Δ).toCovData hx (P.p1CovC_pos L Kd x Δ) (P.DrC L Δ)) A hA hW hηR hint n u η hc₁ hsa hsb hsc
  refine hb.trans ?_
  obtain ⟨h1, h2⟩ := hHSn
  have hc4 : 0 ≤ c⁻¹ ^ 4 := by positivity
  have e1 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hc4 (sq_nonneg ‖P1CovData.Emat Wh n u P.η0‖))
  have e3 := mul_le_mul_of_nonneg_left h2
    (mul_nonneg hc4 (sq_nonneg ‖P1CovData.Emat Wh n u η - P1CovData.Emat Wh n 0 η‖))
  linarith

end NlBetaFamily

end MLEJets.NlBeta
