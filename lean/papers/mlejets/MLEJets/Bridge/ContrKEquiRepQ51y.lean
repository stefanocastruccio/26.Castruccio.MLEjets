import MLEJets.Bridge.ContrNuisKRepQ51y
import MLEJets.NlBetaQuKEqui51o

/-!
# equicontinuity of the contrast `𝒦ᴬₙ` for `repQ`

`contrKEqui_repQ`: under the hypotheses of `lkKEqui_repQ_core` (`AllHyp` of the full data and `repQ`), for any
injective contrast matrices `Aₙ`, the contrast `𝒦ᴬₙ = klPart(QE(u,η)Qᵀ)` is uniformly equicontinuous on
`{‖u‖ ≤ T} × H` (the nuisance set of `AllHyp`). Same proof, the matrix step being `abs_klPart_sub_coiso_le`.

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

theorem contrKEqui_repQ [MeasurableSpace (P2Vec r)] (hd : 0 < d) (L : ℕ → ℝ) (Kd : ℕ → ℕ)
    (x : ∀ n, Fin (Kd n) → E)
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
    (hb0 : Tendsto b atTop (𝓝 0))
    {k : ℕ → ℕ} (A : ∀ n, Matrix (Fin (Kd n)) (Fin (k n)) ℝ) (hA : ∀ n, Function.Injective (A n).mulVec) :
    ∀ (U 𝒰 : ℕ → Set (Fin q → ℝ)) (Ha H₁ : Set (P2Vec r)),
      AllHyp ((P.p1CovC L Kd x Δ).toCovData hx (P.p1CovC_pos L Kd x Δ) (P.DrC L Δ)).toExper
        (P.repQ L Kd x Δ Wh D2ℓ (fun j => GaussianLean.R1.wP (γ j)) b RΘ CF BH Θc H kl₁ kl₂) U 𝒰 Ha H₁ →
      ∀ (T t : ℝ), 0 < t →
        ∃ δ > (0 : ℝ), ∀ᶠ n in atTop, ∀ w ∈ Metric.closedBall (0 : Fin q → ℝ) T ×ˢ Ha,
          ∀ w' ∈ Metric.closedBall (0 : Fin q → ℝ) T ×ˢ Ha, dist w w' < δ →
            |(contrCov ((P.p1CovC L Kd x Δ).toCovData hx (P.p1CovC_pos L Kd x Δ) (P.DrC L Δ)) A hA).klM n w.1 w.2 - (contrCov ((P.p1CovC L Kd x Δ).toCovData hx (P.p1CovC_pos L Kd x Δ) (P.DrC L Δ)) A hA).klM n w'.1 w'.2| < t := by
  intro U 𝒰 Ha H₁ hA T t ht
  obtain ⟨hP, hF1, h2, -, h4, -, hE, hN1, -, -, hB⟩ := hA
  obtain ⟨h𝒰c, h𝒰b, -, -, -, -, hη0a, -, -, -, -⟩ := hP
  obtain ⟨c₁, C₁, hc₁, hF1ev⟩ := hF1
  obtain ⟨CN, hN1'⟩ := hN1
  have hη0a' : P.η0 ∈ Ha := hη0a
  have hγ' := hSB.γ'_gt
  have hdR : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hγ0 : 0 ≤ γ' := by linarith
  have hDm0 : 0 ≤ Dm := by have := hDm P.η0 hN.η0mem; rw [sub_self, norm_zero] at this; exact this
  -- `C_η ≥ 0`
  have h0cal : ∀ᶠ n in atTop, (0 : Fin q → ℝ) ∈ P.calU L Δ Θc b n := by
    filter_upwards [h𝒰b 0, hN1'] with n hn hN'
    exact (hN' 0 (hn (mem_closedBall_self le_rfl)) P.η0 hη0a').1
  have hϑ0 : P.ϑ0 ∈ Θc := by
    obtain ⟨n, hn⟩ := h0cal.exists
    have := hn.1
    rwa [P.cptN_zero] at this
  have hCη : 0 ≤ Cη := by
    have h := (norm_nonneg _).trans (hSB.dη_bd P.ϑ0 hϑ0 P.η0 (hSB.sub' hN.η0mem) 0)
    have : 0 < GaussianLean.R1.wP γ' (0 : E) := by unfold GaussianLean.R1.wP; positivity
    exact nonneg_of_mul_nonneg_left h this
  -- the decaying Lipschitz bound in `η`
  have hlipη : ∀ θ ∈ Θc, ∀ η ∈ H, ∀ η' ∈ H, ∀ ω,
      |P.ℓ θ η ω - P.ℓ θ η' ω| ≤ (Cη * ‖η - η'‖) * GaussianLean.R1.wP γ' ω := by
    intro θ hθ η hη η' hη' ω
    have hmvt := hSB.conv'.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := fun η'' => P.ℓ θ η'' ω) (f' := fun η'' => Dη θ η'' ω) (C := Cη * GaussianLean.R1.wP γ' ω)
      (fun η'' hη'' => (hSB.dη θ hθ η'' hη'' ω).hasFDerivWithinAt) (fun η'' hη'' => hSB.dη_bd θ hθ η'' hη'' ω)
      (hSB.sub' hη') (hSB.sub' hη)
    rw [Real.norm_eq_abs] at hmvt
    calc _ ≤ Cη * GaussianLean.R1.wP γ' ω * ‖η - η'‖ := hmvt
      _ = _ := by ring
  obtain ⟨C₀, hC₀, hD⟩ := hdens
  have hgD : ∀ n (ω : E), (P.p1CovC L Kd x Δ).gD n ω ≤ C₀ := fun n ω =>
    (ENNReal.ofReal_le_ofReal_iff hC₀).1 (hD n ω)
  have hb' : ∀ᶠ n in atTop, b n ≤ (γ' - d / 2) / 4 :=
    (hb0.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < (γ' - d / 2) / 4))).mono fun n hn => hn.le
  set B0 := Real.exp ((1 + CF) * RΘ + BH) with hB0
  set Is := ∫ ω : E, (1 + ‖ω‖) ^ (-(γ' + d / 2)) with hIs
  have hIs0 : 0 ≤ Is := integral_nonneg fun ω => Real.rpow_nonneg (by positivity) _
  set Cd := C₀ * ((B0 * (Real.exp K * K)) ^ 2 * Is) with hCd
  set Ce := C₀ * ((B0 * Real.exp (Cη * (2 * Dm))) ^ 2 * Cη ^ 2 * Is) with hCe
  -- the `L²` representation
  set R := (P.p1CovC L Kd x Δ).l2Rep Wh (P.DrC L Δ) (P.D2rN D2ℓ L Δ)
    (P.MeC (fun j => GaussianLean.R1.wP (γ j)) L Δ b (CsN RΘ CF BH)) with hRdef
  have hw : ∀ j, Measurable (fun ω : E => GaussianLean.R1.wP (γ j) ω) := fun j => by
    unfold GaussianLean.R1.wP; exact (measurable_const.add measurable_norm).pow_const _
  have hMm : ∀ n a, Measurable (P.MeC (fun j => GaussianLean.R1.wP (γ j)) L Δ b (CsN RΘ CF BH) n a) :=
    fun n a => P.measurable_MeC _ hw L Δ b _ n a
  have h2' : HF2 (P.repQ L Kd x Δ Wh D2ℓ (fun j => GaussianLean.R1.wP (γ j)) b RΘ CF BH Θc H kl₁ kl₂) {P.η0} :=
    fun T' ε hε => (h2 T' ε hε).mono fun n hn v hv ξ hξ a => hn v hv ξ (by rw [mem_singleton_iff.1 hξ]; exact hη0a') a
  have hLM := P1CovData.l2_localM_of_tr Wh hMm h𝒰b hη0a' h2' h4 hE
  have hR := P1CovData.l2_regL4_of_tr Wh hMm (fun n a => P.DrC_meas L Δ n P.η0 a) h4
  obtain ⟨Qm, hQm0, hQm⟩ := L2Rep.int_sumM_sq_le_of (R := R) hLM.2.1 hR.2.2.1
    (hR.2.2.2.mono fun n hn a => (hn a).1)
  have hEl : R.HE 𝒰 Ha := P1CovData.l2_HE_of_tr Wh hE
  have hT0 : ∀ u : Fin q → ℝ, u ∈ closedBall (0 : Fin q → ℝ) T → ‖u‖ ≤ T := fun u hu => mem_closedBall_zero_iff.1 hu
  -- the constants
  set c := c₁
  set S := 2 * |Cd| + 2 * (T ^ 2 * Qm) with hSdef
  set Cl := 2 * Qm + 2 * |Ce| with hCldef
  set κ := 2 * (2 / (c / 2)) ^ 2 * Real.sqrt S * Real.sqrt Cl with hκdef
  have hκ0 : 0 ≤ κ := by positivity
  refine ⟨t / (κ + 1), div_pos ht (by linarith), ?_⟩
  filter_upwards [hF1ev, h𝒰b T, hN1', hb', hLM.2.2 T, hEl, hQm] with n hFn hbT hN' hbn' hEn hEln hQn
  intro w hw w' hw' hdw
  have hu𝒰 : w.1 ∈ 𝒰 n := hbT hw.1
  have hu'𝒰 : w'.1 ∈ 𝒰 n := hbT hw'.1
  have hcal : ∀ u ∈ closedBall (0 : Fin q → ℝ) T, ∀ η ∈ Ha, u ∈ P.calU L Δ Θc b n := fun u hu η hη =>
    (hN' u (hbT hu) η hη).1
  have hwH : w.2 ∈ H := hB _ hw.2
  have hw'H : w'.2 ∈ H := hB _ hw'.2
  -- `𝒦ᴬ = klPart(QEQᵀ)`
  set R0 := (P.p1CovC L Kd x Δ).l2Rep Wh 0 0 0 with hR0def
  have hW : R0.WhitensCov ((P.p1CovC L Kd x Δ).toCovData hx (P.p1CovC_pos L Kd x Δ) (P.DrC L Δ)).Sig Wh.W := P1CovData.l2Rep_whitens _ _ _
  have hηR : R0.η₀ = ((P.p1CovC L Kd x Δ).toCovData hx (P.p1CovC_pos L Kd x Δ) (P.DrC L Δ)).η₀ := rfl
  have hint : ∀ n u η, R0.IntSymb n (R0.r n u η) := fun n u η => P1CovData.l2Rep_intSymb n u η
  have hQ := contrQ_mul_transpose_l2 ((P.p1CovC L Kd x Δ).toCovData hx (P.p1CovC_pos L Kd x Δ) (P.DrC L Δ)) A hA hW hηR
  set Qn := contrQ ((P.p1CovC L Kd x Δ).toCovData hx (P.p1CovC_pos L Kd x Δ) (P.DrC L Δ)) A hA Wh.W n with hQndef
  have hk : ∀ v ξ, (contrCov ((P.p1CovC L Kd x Δ).toCovData hx (P.p1CovC_pos L Kd x Δ) (P.DrC L Δ)) A hA).klM n v ξ = klPart (Qn * P1CovData.Emat Wh n v ξ * Qnᵀ) :=
    fun v ξ => contr_klM_eq ((P.p1CovC L Kd x Δ).toCovData hx (P.p1CovC_pos L Kd x Δ) (P.DrC L Δ)) A hA hW hηR hint n v ξ
  rw [hk, hk]
  -- `‖E(u,η₀)‖²_HS ≤ T²Q_M`
  have hEc : ∀ u ∈ closedBall (0 : Fin q → ℝ) T, hs2 (P1CovData.Emat Wh n u P.η0) ≤ T ^ 2 * Qm := by
    intro u hu
    have hseg : ∀ s ∈ Icc (0 : ℝ) 1, R.Ept n (s • u) R.η₀ := fun s hs =>
      hEn (s • u) (by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hs.1]
        exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans (hT0 u hu)) R.η₀ (mem_singleton _)
    have hpt : ∀ p, R.r n u R.η₀ p ^ 2 * chrW (R.φ n) p ≤
        ‖u‖ ^ 2 * ((∑ a, R.M n a p) ^ 2 * chrW (R.φ n) p) := fun p => by
      have h1 := R.abs_r_le n u hseg p
      have hc := chrW_nonneg (R.φ n) p
      have h2 : R.r n u R.η₀ p ^ 2 ≤ (‖u‖ * ∑ a, R.M n a p) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      calc _ ≤ (‖u‖ * ∑ a, R.M n a p) ^ 2 * chrW (R.φ n) p := mul_le_mul_of_nonneg_right h2 hc
        _ = _ := by ring
    have hchr : Integrable (chrW (R.φ n)) (R.ν n) := by
      have := integrable_finsetSum Finset.univ fun i _ => ((R.ortho n).memLp i).integrable_sq
      exact this.congr (Eventually.of_forall fun x => by simp [chrW])
    have hi : Integrable (fun p => R.r n u R.η₀ p ^ 2 * chrW (R.φ n) p) (R.ν n) := by
      refine (hQn.1.const_mul (‖u‖ ^ 2)).mono' (((hR.1 n u).pow 2).mul hchr.aestronglyMeasurable)
        (ae_of_all _ fun p => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (chrW_nonneg _ _))]
      exact hpt p
    have h3 := R.hs2_l2Mat_le_of_sq (hR.1 n u) hi
    have hu2 : ‖u‖ ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hT0 u hu) 2
    calc hs2 (P1CovData.Emat Wh n u P.η0) = hs2 (l2Mat (R.ν n) (R.φ n) (R.r n u R.η₀)) := rfl
      _ ≤ _ := h3
      _ ≤ ∫ p, ‖u‖ ^ 2 * ((∑ a, R.M n a p) ^ 2 * chrW (R.φ n) p) ∂R.ν n :=
          integral_mono hi (hQn.1.const_mul _) hpt
      _ = ‖u‖ ^ 2 * ∫ p, (∑ a, R.M n a p) ^ 2 * chrW (R.φ n) p ∂R.ν n := integral_const_mul _ _
      _ ≤ ‖u‖ ^ 2 * Qm := mul_le_mul_of_nonneg_left hQn.2 (sq_nonneg _)
      _ ≤ T ^ 2 * Qm := mul_le_mul_of_nonneg_right hu2 hQm0
  -- `‖E(u,η)‖²_HS ≤ S`
  have hES : ∀ u ∈ closedBall (0 : Fin q → ℝ) T, ∀ η ∈ Ha, hs2 (P1CovData.Emat Wh n u η) ≤ S := by
    intro u hu η hη
    obtain ⟨i1, b1⟩ := P.int_rdiff_sq_le L Kd x Δ hN Wh hK hγ0 hdec (s := γ' + d / 2) (bbar := (γ' - d / 2) / 4)
      (by linarith) (by linarith) hC₀ hgD b hbn' (hcal u hu η hη) (hB η hη)
    have m1 : Measurable fun ω => (P.p1CovC L Kd x Δ).rE n u η ω - (P.p1CovC L Kd x Δ).rE n u P.η0 ω :=
      ((P.p1CovC L Kd x Δ).measurable_rE n u η).sub ((P.p1CovC L Kd x Δ).measurable_rE n u P.η0)
    have a1 : hs2 (P1CovData.Emat Wh n u η - P1CovData.Emat Wh n u P.η0) ≤ Cd := by
      rw [P1CovData.Emat_sub_eq]
      exact (P1CovData.hs2_l2Mat_fst_le Wh n m1 i1).trans b1
    have a2 := hs2_add_le (P1CovData.Emat Wh n u η - P1CovData.Emat Wh n u P.η0) (P1CovData.Emat Wh n u P.η0)
    rw [sub_add_cancel] at a2
    have := hEc u hu
    have := le_abs_self Cd
    simp only [S]; linarith
  -- the `u`-increment
  have hEu : hs2 (P1CovData.Emat Wh n w.1 w.2 - P1CovData.Emat Wh n w'.1 w.2) ≤ ‖w.1 - w'.1‖ ^ 2 * Qm := by
    set u := w.1
    set u' := w'.1
    set η := w.2
    have hpt0 : ∀ p, |R.r n u η p - R.r n u' η p| ≤ (∑ a, R.M n a p) * ‖u - u'‖ := fun p => by
      have hmvt := (h𝒰c n).norm_image_sub_le_of_norm_hasFDerivWithin_le
        (f := fun v => R.r n v η p) (f' := fun v => R.Dr n v η p) (C := ∑ a, R.M n a p)
        (fun v hv => ((hEln v hv η hw.2) p).1.hasFDerivWithinAt) (fun v hv => R.norm_Dr_le (hEln v hv η hw.2) p)
        hu'𝒰 hu𝒰
      rwa [Real.norm_eq_abs] at hmvt
    have hpt : ∀ p, (R.r n u η p - R.r n u' η p) ^ 2 * chrW (R.φ n) p ≤
        ‖u - u'‖ ^ 2 * ((∑ a, R.M n a p) ^ 2 * chrW (R.φ n) p) := fun p => by
      have hc := chrW_nonneg (R.φ n) p
      have h2 : (R.r n u η p - R.r n u' η p) ^ 2 ≤ ((∑ a, R.M n a p) * ‖u - u'‖) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hpt0 p) 2
      calc _ ≤ ((∑ a, R.M n a p) * ‖u - u'‖) ^ 2 * chrW (R.φ n) p := mul_le_mul_of_nonneg_right h2 hc
        _ = _ := by ring
    have hchr : Integrable (chrW (R.φ n)) (R.ν n) := by
      have := integrable_finsetSum Finset.univ fun i _ => ((R.ortho n).memLp i).integrable_sq
      exact this.congr (Eventually.of_forall fun x => by simp [chrW])
    have hrm : AEStronglyMeasurable (fun p => R.r n u η p - R.r n u' η p) (R.ν n) :=
      ((((P.p1CovC L Kd x Δ).measurable_rE n u η).sub ((P.p1CovC L Kd x Δ).measurable_rE n u' η)).comp
        measurable_fst).aestronglyMeasurable
    have hi : Integrable (fun p => (R.r n u η p - R.r n u' η p) ^ 2 * chrW (R.φ n) p) (R.ν n) := by
      refine (hQn.1.const_mul (‖u - u'‖ ^ 2)).mono' ((hrm.pow 2).mul hchr.aestronglyMeasurable)
        (ae_of_all _ fun p => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (chrW_nonneg _ _))]
      exact hpt p
    have h3 := R.hs2_l2Mat_le_of_sq hrm hi
    rw [P1CovData.Emat_sub_eq]
    calc _ = hs2 (l2Mat (R.ν n) (R.φ n) (fun p => R.r n u η p - R.r n u' η p)) := rfl
      _ ≤ _ := h3
      _ ≤ ∫ p, ‖u - u'‖ ^ 2 * ((∑ a, R.M n a p) ^ 2 * chrW (R.φ n) p) ∂R.ν n :=
          integral_mono hi (hQn.1.const_mul _) hpt
      _ = ‖u - u'‖ ^ 2 * ∫ p, (∑ a, R.M n a p) ^ 2 * chrW (R.φ n) p ∂R.ν n := integral_const_mul _ _
      _ ≤ ‖u - u'‖ ^ 2 * Qm := mul_le_mul_of_nonneg_left hQn.2 (sq_nonneg _)
  -- the `η`-increment
  have hEη : hs2 (P1CovData.Emat Wh n w'.1 w.2 - P1CovData.Emat Wh n w'.1 w'.2) ≤ ‖w.2 - w'.2‖ ^ 2 * Ce := by
    have hd2 : ‖w.2 - w'.2‖ ≤ 2 * Dm := by
      have := norm_sub_le (w.2 - P.η0) (w'.2 - P.η0)
      rw [sub_sub_sub_cancel_right] at this
      linarith [hDm _ hwH, hDm _ hw'H]
    have hKη : 0 ≤ Cη * ‖w.2 - w'.2‖ := mul_nonneg hCη (norm_nonneg _)
    obtain ⟨i1, b1⟩ := P.int_rdiff_sq_le' L Kd x Δ hN Wh hKη hγ0
      (fun θ hθ ω => hlipη θ hθ _ hwH _ hw'H ω) (s := γ' + d / 2) (bbar := (γ' - d / 2) / 4)
      (by linarith) (by linarith) hC₀ hgD b hbn' (hcal _ hw'.1 _ hw'.2) hw'H
    have m1 : Measurable fun ω => (P.p1CovC L Kd x Δ).rE n w'.1 w.2 ω - (P.p1CovC L Kd x Δ).rE n w'.1 w'.2 ω :=
      ((P.p1CovC L Kd x Δ).measurable_rE n _ _).sub ((P.p1CovC L Kd x Δ).measurable_rE n _ _)
    rw [P1CovData.Emat_sub_eq]
    refine (P1CovData.hs2_l2Mat_fst_le Wh n m1 i1).trans (b1.trans ?_)
    have hexp : Real.exp (Cη * ‖w.2 - w'.2‖) ≤ Real.exp (Cη * (2 * Dm)) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hd2 hCη)
    have hsq : (B0 * (Real.exp (Cη * ‖w.2 - w'.2‖) * (Cη * ‖w.2 - w'.2‖))) ^ 2 ≤
        (B0 * Real.exp (Cη * (2 * Dm))) ^ 2 * Cη ^ 2 * ‖w.2 - w'.2‖ ^ 2 := by
      have e : (B0 * (Real.exp (Cη * ‖w.2 - w'.2‖) * (Cη * ‖w.2 - w'.2‖))) ^ 2 =
          (B0 * Real.exp (Cη * ‖w.2 - w'.2‖)) ^ 2 * Cη ^ 2 * ‖w.2 - w'.2‖ ^ 2 := by ring
      rw [e]
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) (sq_nonneg _)
      exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hexp (by positivity)) 2
    calc C₀ * ((B0 * (Real.exp (Cη * ‖w.2 - w'.2‖) * (Cη * ‖w.2 - w'.2‖))) ^ 2 * Is)
        ≤ C₀ * (((B0 * Real.exp (Cη * (2 * Dm))) ^ 2 * Cη ^ 2 * ‖w.2 - w'.2‖ ^ 2) * Is) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsq hIs0) hC₀
      _ = ‖w.2 - w'.2‖ ^ 2 * Ce := by simp only [Ce]; ring
  -- combine
  have hdist1 : ‖w.1 - w'.1‖ ≤ dist w w' := by rw [← dist_eq_norm, Prod.dist_eq]; exact le_max_left _ _
  have hdist2 : ‖w.2 - w'.2‖ ≤ dist w w' := by rw [← dist_eq_norm, Prod.dist_eq]; exact le_max_right _ _
  have hdiff : hs2 (P1CovData.Emat Wh n w.1 w.2 - P1CovData.Emat Wh n w'.1 w'.2) ≤ Cl * dist w w' ^ 2 := by
    have e : P1CovData.Emat Wh n w.1 w.2 - P1CovData.Emat Wh n w'.1 w'.2 =
        (P1CovData.Emat Wh n w.1 w.2 - P1CovData.Emat Wh n w'.1 w.2) +
          (P1CovData.Emat Wh n w'.1 w.2 - P1CovData.Emat Wh n w'.1 w'.2) := by abel
    rw [e]
    refine (hs2_add_le _ _).trans ?_
    have d1 : ‖w.1 - w'.1‖ ^ 2 ≤ dist w w' ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hdist1 2
    have d2 : ‖w.2 - w'.2‖ ^ 2 ≤ dist w w' ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hdist2 2
    have e1 := mul_le_mul_of_nonneg_right d1 hQm0
    have e2 := mul_le_mul_of_nonneg_right d2 (abs_nonneg Ce)
    have e3 : ‖w.2 - w'.2‖ ^ 2 * Ce ≤ ‖w.2 - w'.2‖ ^ 2 * |Ce| :=
      mul_le_mul_of_nonneg_left (le_abs_self _) (sq_nonneg _)
    simp only [Cl]; nlinarith [hEu, hEη]
  have hsa : ∀ i, c ≤ 1 + (P1CovData.Emat_isHermitian Wh n w.1 w.2).eigenvalues i := fun i =>
    (hFn w.1 hu𝒰 w.2 hw.2 i).1
  have hsb : ∀ i, c ≤ 1 + (P1CovData.Emat_isHermitian Wh n w'.1 w'.2).eigenvalues i := fun i =>
    (hFn w'.1 hu'𝒰 w'.2 hw'.2 i).1
  have hm := abs_klPart_sub_coiso_le (hQ n) (P1CovData.Emat_isHermitian Wh n w'.1 w'.2)
    (P1CovData.Emat_isHermitian Wh n w.1 w.2)
    hc₁ hsb hsa (hES _ hw'.1 _ hw'.2) (hES _ hw.1 _ hw.2)
  have hsq : Real.sqrt (hs2 (P1CovData.Emat Wh n w.1 w.2 - P1CovData.Emat Wh n w'.1 w'.2)) ≤
      Real.sqrt Cl * dist w w' := by
    calc _ ≤ Real.sqrt (Cl * dist w w' ^ 2) := Real.sqrt_le_sqrt hdiff
      _ = Real.sqrt Cl * dist w w' := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq dist_nonneg]
  have hlt : κ * dist w w' < t := by
    rw [lt_div_iff₀ (by linarith)] at hdw
    have := mul_le_mul_of_nonneg_left (le_of_lt hdw) hκ0
    nlinarith [dist_nonneg (x := w) (y := w')]
  calc |klPart (Qn * P1CovData.Emat Wh n w.1 w.2 * Qnᵀ) - klPart (Qn * P1CovData.Emat Wh n w'.1 w'.2 * Qnᵀ)|
      ≤ 2 * (2 / (c / 2)) ^ 2 * Real.sqrt S * Real.sqrt (hs2 (P1CovData.Emat Wh n w.1 w.2 -
          P1CovData.Emat Wh n w'.1 w'.2)) := hm
    _ ≤ 2 * (2 / (c / 2)) ^ 2 * Real.sqrt S * (Real.sqrt Cl * dist w w') :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = κ * dist w w' := by simp only [κ]; ring
    _ < t := hlt

end NlBetaFamily

end MLEJets.NlBeta
