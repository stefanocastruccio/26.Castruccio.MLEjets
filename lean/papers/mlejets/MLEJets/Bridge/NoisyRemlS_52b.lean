import MLEJets.Bridge.NoisyScaleS_52b

/-!
# `cor:reml` with measurement error on `noisyUκ` (generic norming)

Copies of `noisy_reml_fixed` (51t), `noisy_reml_star` and `noisy_reml_joint_eta0` (51u) with the parameter sets inside
`noisyUκ κ` (noise radius `κ ≥ 0` arbitrary) instead of `noisyU = noisyUκ σ₀²`, through the scaled representation
`noisyRepS κ` (`MLEJets.Bridge.NoisyScaleS_52b`). The hypotheses are otherwise those of the 51t/51u theorems.

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton Metric Set
open GaussianLean.L2Noisy GaussianLean.L2Compression GaussianLean.L2CosSin GaussianLean.Skeleton.LK
open MLEJets.NlMass GaussianLean.R1 GaussianLean.Taper MLEJets.Part1Lower Module MLEJets.MeanE

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace P1ScoreFamily

variable {q r d : ℕ} (P : P1ScoreFamily q (P2Vec r) d) (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
  (Δ : ℕ → Fin (q + 1) → ℝ) (hΔ : ∀ n a, 0 < Δ n a) (σ0sq : ℝ) (hσ : 0 < σ0sq) (κ : ℝ)

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **The compressed scaled representation of the contrast data** `(noisyRepS κ).contr Q`. -/
noncomputable abbrev noisyRepAS {r₀ : ℕ} {k : ℕ → ℕ} (X : ∀ n, Matrix (Fin (K n)) (Fin r₀) ℝ)
    (hX : ∀ n, Function.Injective (X n).mulVec) (Ac : ∀ n, Matrix (Fin (K n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = K n) :
    L2Rep (q + 1) (P2Vec r) k ((E × Fin 2) ⊕ ℕ) :=
  (P.noisyRepS K x Δ hΔ σ0sq hσ κ).contr
    (contrQ (P.noisyCov K x Δ hΔ σ0sq hσ).covData Ac
      (fun n => contrasts_injective (X n) (hX n) (Ac n) (hspan n) (hk n)) (P.noisyBase K x Δ hΔ σ0sq hσ).W)
    (contrQ_mul_transpose_l2 (P.noisyCov K x Δ hΔ σ0sq hσ).covData Ac
      (fun n => contrasts_injective (X n) (hX n) (Ac n) (hspan n) (hk n)) (P.noisyRepM_whitens K x Δ hΔ σ0sq hσ) rfl)

/-- **`cor:reml` with measurement error, nuisance fixed at the truth, parameter sets inside `noisyUκ κ`**: as
`noisy_reml_fixed`, with `noisyU` replaced by `noisyUκ κ` for any `κ ≥ 0`. -/
theorem noisy_reml_fixed_κ [Nontrivial E] (hκ : 0 ≤ κ) (hU : P.U ∈ 𝓝 P.θ0) (hd : 1 ≤ d) {D : Set E} (hD : Bornology.IsBounded D)
    (hxD : ∀ n j, x n j ∈ D) (hK : ∀ᶠ n in atTop, 1 ≤ K n)
    (hΔ0 : ∀ a, Tendsto (fun n => Δ n a) atTop (𝓝 0))
    (hnJ : ∃ Cn : ℝ, ∀ᶠ n in atTop, ∀ j : Fin q, Δ n (Fin.castSucc j) ^ 2 * P.Jε K n j ≤ Cn)
    (hnE : ∃ Cn : ℝ, ∀ᶠ n in atTop, Δ n (Fin.last q) ^ 2 * (K n : ℝ) ≤ Cn)
    {U : ℕ → Set (Fin (q + 1) → ℝ)}
    (hUball : ∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : Fin (q + 1) → ℝ) T ⊆ U n)
    (hhull : ∀ᶠ n in atTop, cubeHull (U n) ⊆ P.noisyUκ Δ κ n)
    (hkl : ∃ c C₀ : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u ∈ U n,
      c * ‖u‖ ^ 2 - C₀ ≤ (P.noisyCov K x Δ hΔ σ0sq hσ).covData.klM n u P.η0)
    (hEig : EigBdd fun n => (P.noisyCov K x Δ hΔ σ0sq hσ).covData.info n P.η0)
    {r₀ : ℕ} {k : ℕ → ℕ} (X : ∀ n, Matrix (Fin (K n)) (Fin r₀) ℝ) (hX : ∀ n, Function.Injective (X n).mulVec)
    (Ac : ∀ n, Matrix (Fin (K n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = K n) :
    let Dm := meanDataOfSpan (P.noisyCov K x Δ hΔ σ0sq hσ).covData X hX Ac hspan hk
    ∀ ξ : Fin r₀ → ℝ,
      ∀ G ∈ ({Dm.meanExt.LA, Dm.meanExt.Lpr} :
        Set (∀ n, (Fin (q + 1) → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin (K n)) → ℝ)),
      ∀ S : ∀ n, EuclideanSpace ℝ (Fin (K n)) → (Fin (q + 1) → ℝ) × P2Vec r,
        MaxSel G (fun n => Dm.meanExt.Pξ n ξ) U {P.η0} S →
        ConvP (fun n => Dm.meanExt.Pξ n ξ)
          (fun n ω => ‖(S n ω).1 - (Dm.C.toExper.Γ n Dm.C.toExper.η₀)⁻¹ *ᵥ
            Dm.C.toExper.Z n Dm.C.toExper.η₀ (Dm.meanExt.noise n ξ ω)‖) := by
  intro Dm
  have hL := P.noisyRepS_localM K x Δ hΔ σ0sq hσ κ hκ (P.noisy_localM K x Δ hΔ σ0sq hσ hU hD hxD hK hΔ0 hnJ hnE)
  have hball : ∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : Fin (q + 1) → ℝ) T ⊆ P.noisyUκ Δ κ n := fun T =>
    (hUball T).and hhull |>.mono fun n hn => hn.1.trans ((subset_cubeHull _).trans hn.2)
  have hUsub : ∀ᶠ n in atTop, U n ⊆ P.noisyUκ Δ κ n := hhull.mono fun n hn => (subset_cubeHull _).trans hn
  have hc₁ : 0 < P.cκ σ0sq κ := P.cκ_pos σ0sq κ
  have hint : ∀ n u η, (P.noisyRepS K x Δ hΔ σ0sq hσ κ).IntSymb n ((P.noisyRepS K x Δ hΔ σ0sq hσ κ).r n u η) :=
    fun n u η => P2CovData.l2Rep_intSymb (C := P.noisyCov K x Δ hΔ σ0sq hσ) (P.noisyBase K x Δ hΔ σ0sq hσ) (P.noisyDr Δ σ0sq) (P.noisyD2r Δ σ0sq)
      (fun n a z => P.nCs * (Δ n a * P.noisyEnv σ0sq n a z)) n u η
  have hWf := P.noisyRepS_whitens K x Δ hΔ σ0sq hσ κ
  -- `Reg` of the full representation (as in `P2NoisyEta`)
  have hdm : ∀ n a, Measurable ((P.noisyCov K x Δ hΔ σ0sq hσ).dF n (P.noisyCov K x Δ hΔ σ0sq hσ).η0 a) :=
    fun n a => by
    show Measurable (P.noisyDF Δ n P.η0 a)
    unfold noisyDF
    split_ifs with h
    · exact measurable_const
    · exact (P.hdr (jetΔ Δ) n _ 0 P.η0).mul (Real.measurable_exp.comp (P.meas _ _))
  have hFm : ∀ n u, Measurable ((P.noisyCov K x Δ hΔ σ0sq hσ).F n u (P.noisyCov K x Δ hΔ σ0sq hσ).η0) :=
    fun n u => Real.measurable_exp.comp (P.meas _ _)
  have hR0 : (P.noisyRepM K x Δ hΔ σ0sq hσ).Reg := P2CovData.l2Rep_Reg (P.noisyBase K x Δ hΔ σ0sq hσ) (P.noisyDr Δ σ0sq) (P.noisyD2r Δ σ0sq) _
    (P.noisy_Dr0 K x Δ hΔ σ0sq hσ) hFm hdm
    (fun n a => ((P.measurable_noisyEnv σ0sq n a).const_mul _).const_mul _)
    (fun n a => ⟨P.nCs * (Δ n a * max 1 σ0sq⁻¹), fun z => by
      have hCs : 0 ≤ P.nCs := zero_le_one.trans (le_max_right _ _)
      show |P.nCs * (Δ n a * P.noisyEnv σ0sq n a z)| ≤ _
      rw [abs_of_nonneg (mul_nonneg hCs (mul_nonneg (hΔ n a).le (P.noisyEnv_nonneg hσ n a z)))]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (P.noisyEnv_le σ0sq n a z) (hΔ n a).le) hCs⟩)
  have hR : (P.noisyRepS K x Δ hΔ σ0sq hσ κ).Reg := L2Rep.reg_scaleM (Real.exp_pos _).le hR0
  have hAinj : ∀ n, Function.Injective (Ac n).mulVec := fun n => contrasts_injective (X n) (hX n) (Ac n) (hspan n) (hk n)
  have hWA : (P.noisyRepAS K x Δ hΔ σ0sq hσ κ X hX Ac hspan hk).WhitensCov
      (contrCov (P.noisyCov K x Δ hΔ σ0sq hσ).covData Ac hAinj).Sig
      (contrW (P.noisyCov K x Δ hΔ σ0sq hσ).covData Ac hAinj) :=
    L2Rep.whitens_contr (P.noisyCov K x Δ hΔ σ0sq hσ).covData Ac hAinj hWf rfl hint
  have hdv : (contrCov (P.noisyCov K x Δ hΔ σ0sq hσ).covData Ac hAinj).IsDeriv :=
    contrCov_isDeriv _ Ac hAinj (P.noisyCov K x Δ hΔ σ0sq hσ).covData_isDeriv
  have h2A : (P.noisyRepAS K x Δ hΔ σ0sq hσ κ X hX Ac hspan hk).HF2
      {(P.noisyRepAS K x Δ hΔ σ0sq hσ κ X hX Ac hspan hk).η₀} :=
    (P.noisyRepS K x Δ hΔ σ0sq hσ κ).hF2_contr hL.1 hL.2.2 (hR.2.2.mono fun n hn a => (hn a).1)
      (fun n a u => (P.measurable_noisyDr Δ σ0sq n a u _).aestronglyMeasurable)
  have h4A : (P.noisyRepAS K x Δ hΔ σ0sq hσ κ X hX Ac hspan hk).HF4 :=
    (P.noisyRepS K x Δ hΔ σ0sq hσ κ).hF4_contr hL.2.1 hR
  -- (F5): the Christoffel weight is bounded (as in `noisyRepM_hF5`)
  obtain ⟨C₀, h5⟩ := P.noisyRepM_hF5 K x Δ hΔ σ0sq hσ hd hD hxD
  replace h5 : (P.noisyRepS K x Δ hΔ σ0sq hσ κ).HF5 C₀ d := h5
  have hchr : ∃ Cv : ℝ, ∀ᶠ n in atTop, ∀ z, chrW ((P.noisyRepS K x Δ hΔ σ0sq hσ κ).φ n) z ≤ Cv := by
    classical
    obtain ⟨Cc, hCc, hch⟩ := GaussianLean.Christoffel.christDens_le hD (P.C0 / P.c0) P.s
      (div_nonneg P.C0_pos.le P.c0_pos.le)
    have hf0 : ∀ ω, 0 < (P.noisyBase K x Δ hΔ σ0sq hσ).f0 ω := (P.noisyBase K x Δ hΔ σ0sq hσ).f0_pos
    have hWW := fun n => (P.noisyBase K x Δ hΔ σ0sq hσ).eq' n
    refine ⟨max Cc 1, Eventually.of_forall fun n z => ?_⟩
    show chrW (noisyBasisN (P.noisyBase K x Δ hΔ σ0sq hσ).f0 (x n) ((P.noisyBase K x Δ hΔ σ0sq hσ).W n)⁻¹ σ0sq) z ≤ _
    cases z with
    | inl p =>
      refine (chrW_noisyBasisN_inl_le (fun ω => (hf0 ω).le) (x n) _ (hWW n) p).trans ?_
      refine le_max_of_le_left ((ENNReal.ofReal_le_ofReal_iff hCc).1 ?_)
      refine (gramDensEps_le_christDens (x n) (P.noisyBase K x Δ hΔ σ0sq hσ).f0_int (fun ω => (hf0 ω).le)
        (fun ω => show Real.exp _ = Real.exp _ by rw [P.even]) hσ p.1).trans ?_
      refine hch _ hf0 (P.noisyBase K x Δ hΔ σ0sq hσ).f0_meas (fun ω ζ => P.ratio0 ω ζ) _ (fun t ht => ?_) p.1
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 ht; exact hxD n j
    | inr j =>
      exact (chrW_noisyBasisN_inr_le (fun ω => (hf0 ω).le) (P.noisyBase K x Δ hΔ σ0sq hσ).f0_int (x n) _ hσ
        (hWW n) j).trans (le_max_right _ _)
  obtain ⟨Cv, hchr⟩ := hchr
  have h5A : (P.noisyRepAS K x Δ hΔ σ0sq hσ κ X hX Ac hspan hk).HF5 C₀ d :=
    (P.noisyRepS K x Δ hΔ σ0sq hσ κ).hF5_contr h5 (fun n => measurable_radius _) hchr
  -- (F1) for the full and the contrast data
  have hspecF := P.noisyRepS_specOn K x Δ hΔ σ0sq hσ κ hκ (singleton_subset_iff.2 P.η0_mem)
  have hspecA := (P.noisyRepS K x Δ hΔ σ0sq hσ κ).specOn_contr
    (Q := contrQ (P.noisyCov K x Δ hΔ σ0sq hσ).covData Ac hAinj (P.noisyBase K x Δ hΔ σ0sq hσ).W)
    (hQ := contrQ_mul_transpose_l2 (P.noisyCov K x Δ hΔ σ0sq hσ).covData Ac hAinj hWf rfl) hint hspecF
  -- the KL lower bound of the contrast data at `η₀` (`klPart_compress_ge`)
  have hklA : ∃ c C₀ : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u ∈ U n, ∀ η ∈ ({P.η0} : Set (P2Vec r)),
      c * ‖u‖ ^ 2 - C₀ ≤ (contrCov (P.noisyCov K x Δ hΔ σ0sq hσ).covData Ac hAinj).klM n u η := by
    obtain ⟨ck, Ck, hck, hKev⟩ := hkl
    refine ⟨ck, Ck + r₀ * ((min (P.cκ σ0sq κ) 1)⁻¹ +
      max (P.Cκ σ0sq κ) 1), hck, ?_⟩
    filter_upwards [hKev, hspecF, hUsub] with n hKn hspn hUn u hu η hη
    rw [mem_singleton_iff.1 hη]
    have hfull := hKn u hu
    have hS0 := l2Mat_isHermitian (ν := (P.noisyRepS K x Δ hΔ σ0sq hσ κ).ν n) ((P.noisyRepS K x Δ hΔ σ0sq hσ κ).φ n)
      ((P.noisyRepS K x Δ hΔ σ0sq hσ κ).r n u (P.noisyRepS K x Δ hΔ σ0sq hσ κ).η₀)
    have hcmp := klPart_compress_ge (hk n) hS0 (contrQ_mul_transpose_l2 (P.noisyCov K x Δ hΔ σ0sq hσ).covData Ac
      hAinj hWf rfl n) hc₁ fun i => ⟨(hspn _ (hUn hu) _ rfl i).1, (hspn _ (hUn hu) _ rfl i).2⟩
    have e1 : (P.noisyCov K x Δ hΔ σ0sq hσ).covData.klM n u P.η0 =
        klPart (l2Mat ((P.noisyRepS K x Δ hΔ σ0sq hσ κ).ν n) ((P.noisyRepS K x Δ hΔ σ0sq hσ κ).φ n)
          ((P.noisyRepS K x Δ hΔ σ0sq hσ κ).r n u (P.noisyRepS K x Δ hΔ σ0sq hσ κ).η₀)) :=
      (P.noisyCov K x Δ hΔ σ0sq hσ).covData.klM_eq_klPart_l2Mat hWf rfl n u _
    have e2 : (contrCov (P.noisyCov K x Δ hΔ σ0sq hσ).covData Ac hAinj).klM n u P.η0 =
        klPart (contrQ (P.noisyCov K x Δ hΔ σ0sq hσ).covData Ac hAinj (P.noisyBase K x Δ hΔ σ0sq hσ).W n *
          (l2Mat ((P.noisyRepS K x Δ hΔ σ0sq hσ κ).ν n) ((P.noisyRepS K x Δ hΔ σ0sq hσ κ).φ n)
            ((P.noisyRepS K x Δ hΔ σ0sq hσ κ).r n u (P.noisyRepS K x Δ hΔ σ0sq hσ κ).η₀) :
            Matrix (Fin ((P.noisyCov K x Δ hΔ σ0sq hσ).K n)) (Fin ((P.noisyCov K x Δ hΔ σ0sq hσ).K n)) ℝ) *
          (contrQ (P.noisyCov K x Δ hΔ σ0sq hσ).covData Ac hAinj (P.noisyBase K x Δ hΔ σ0sq hσ).W n)ᵀ) := by
      rw [(contrCov (P.noisyCov K x Δ hΔ σ0sq hσ).covData Ac hAinj).klM_eq_klPart_l2Mat hWA rfl]
      exact congrArg klPart ((P.noisyRepS K x Δ hΔ σ0sq hσ κ).contr_l2Mat (hint n u _))
    rw [e2]
    rw [e1] at hfull
    refine le_trans ?_ hcmp
    exact (le_of_eq (by ring)).trans (sub_le_sub_right hfull _)
  -- `lem:remlfin` and the profile correction
  have hMm : ∀ n a, AEStronglyMeasurable ((P.noisyRepS K x Δ hΔ σ0sq hσ κ).M n a)
      ((P.noisyRepS K x Δ hΔ σ0sq hσ κ).ν n) := fun n a =>
    ((((P.measurable_noisyEnv σ0sq n a).const_mul _).const_mul _).const_mul _).aestronglyMeasurable
  have hop := remlOpCond_of_l2 hWf rfl (P.noisyCov K x Δ hΔ σ0sq hσ).covData_isDeriv hL hR hMm
  have hM := P.noisyRepS_M_small K x Δ hΔ σ0sq hσ κ hΔ0
  have hdadm := Dm.dAdm_Dpr_ev_l2 hWf rfl hc₁ hspecF (P.noisyRepS_hE K x Δ hΔ σ0sq hσ κ hκ (singleton_subset_iff.2 P.η0_mem))
    (P.noisyRepS_bddOn K x Δ hΔ σ0sq hσ κ (singleton_subset_iff.2 P.η0_mem)) hM hball hUsub
  exact Dm.reml_conv_of_l2 hWA rfl hdv h2A (P.noisyUκ_convex Δ κ) hball hUball hhull (convex_singleton _)
    isCompact_singleton rfl subset_rfl hc₁ hspecA h4A h5A
    (P.noisyRepAS K x Δ hΔ σ0sq hσ κ X hX Ac hspan hk).hW_zero (P.noisyRepS_regEnv K x Δ hΔ σ0sq hσ κ)
    (P.noisyRepS_bddOn K x Δ hΔ σ0sq hσ κ (singleton_subset_iff.2 P.η0_mem)) ((P.noisyRepAS K x Δ hΔ σ0sq hσ κ X hX Ac hspan hk).hN1on_singleton _ _)
    (P.noisyRepS_hE K x Δ hΔ σ0sq hσ κ hκ (singleton_subset_iff.2 P.η0_mem)) (P.noisyRepS_hC1on K x Δ hΔ σ0sq hσ κ hκ)
    ((P.noisyRepAS K x Δ hΔ σ0sq hσ κ X hX Ac hspan hk).hNmixOn_singleton _ _)
    (P.noisyRepS_regDer K x Δ hΔ σ0sq hσ κ) hklA hop hEig (mem_singleton _) (AsymptoticStats.Contig.refl _) hdadm

/-- **`cor:reml` with measurement error, nuisance fixed at `η* ∈ H`, parameter sets inside `noisyUκ κ`**: as
`noisy_reml_star`, with `noisyU` replaced by `noisyUκ κ` for any `κ ≥ 0`. -/
theorem noisy_reml_star_κ [Nontrivial E] (hκ : 0 ≤ κ) {H : Set (P2Vec r)} (hJ : P.JointC2) (hHc : IsCompact H)
    (hHv : Convex ℝ H) (hη₀ : P.η0 ∈ H) (hH : H ⊆ P.H') {ηs : P2Vec r} (hηs : ηs ∈ H) (hU : P.U ∈ 𝓝 P.θ0) (hd : 1 ≤ d) {D : Set E} (hD : Bornology.IsBounded D)
    (hxD : ∀ n j, x n j ∈ D) (hK : ∀ᶠ n in atTop, 1 ≤ K n)
    (hΔ0 : ∀ a, Tendsto (fun n => Δ n a) atTop (𝓝 0))
    (hnJ : ∃ Cn : ℝ, ∀ᶠ n in atTop, ∀ j : Fin q, Δ n (Fin.castSucc j) ^ 2 * P.Jε K n j ≤ Cn)
    (hnE : ∃ Cn : ℝ, ∀ᶠ n in atTop, Δ n (Fin.last q) ^ 2 * (K n : ℝ) ≤ Cn)
    {U : ℕ → Set (Fin (q + 1) → ℝ)}
    (hUball : ∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : Fin (q + 1) → ℝ) T ⊆ U n)
    (hhull : ∀ᶠ n in atTop, cubeHull (U n) ⊆ P.noisyUκ Δ κ n)
    (hkl : ∃ c C₀ : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u ∈ U n,
      c * ‖u‖ ^ 2 - C₀ ≤ (P.noisyCov K x Δ hΔ σ0sq hσ).covData.klM n u P.η0)
    (hEig : EigBdd fun n => (P.noisyCov K x Δ hΔ σ0sq hσ).covData.info n P.η0)
    {r₀ : ℕ} {k : ℕ → ℕ} (X : ∀ n, Matrix (Fin (K n)) (Fin r₀) ℝ) (hX : ∀ n, Function.Injective (X n).mulVec)
    (Ac : ∀ n, Matrix (Fin (K n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = K n) :
    let Dm := meanDataOfSpan (P.noisyCov K x Δ hΔ σ0sq hσ).covData X hX Ac hspan hk
    ∀ ξ : Fin r₀ → ℝ,
      ∀ G ∈ ({Dm.meanExt.LA, Dm.meanExt.Lpr} :
        Set (∀ n, (Fin (q + 1) → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin (K n)) → ℝ)),
      ∀ S : ∀ n, EuclideanSpace ℝ (Fin (K n)) → (Fin (q + 1) → ℝ) × P2Vec r,
        MaxSel G (fun n => Dm.meanExt.Pξ n ξ) U {ηs} S →
        ConvP (fun n => Dm.meanExt.Pξ n ξ)
          (fun n ω => ‖(S n ω).1 - (Dm.C.toExper.Γ n Dm.C.toExper.η₀)⁻¹ *ᵥ
            Dm.C.toExper.Z n Dm.C.toExper.η₀ (Dm.meanExt.noise n ξ ω)‖) := by
  intro Dm
  have hL := P.noisyRepS_localM K x Δ hΔ σ0sq hσ κ hκ (P.noisy_localM K x Δ hΔ σ0sq hσ hU hD hxD hK hΔ0 hnJ hnE)
  have hball : ∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : Fin (q + 1) → ℝ) T ⊆ P.noisyUκ Δ κ n := fun T =>
    (hUball T).and hhull |>.mono fun n hn => hn.1.trans ((subset_cubeHull _).trans hn.2)
  have hUsub : ∀ᶠ n in atTop, U n ⊆ P.noisyUκ Δ κ n := hhull.mono fun n hn => (subset_cubeHull _).trans hn
  have hc₁ : 0 < P.cκ σ0sq κ := P.cκ_pos σ0sq κ
  have hint : ∀ n u η, (P.noisyRepS K x Δ hΔ σ0sq hσ κ).IntSymb n ((P.noisyRepS K x Δ hΔ σ0sq hσ κ).r n u η) :=
    fun n u η => P2CovData.l2Rep_intSymb (C := P.noisyCov K x Δ hΔ σ0sq hσ) (P.noisyBase K x Δ hΔ σ0sq hσ) (P.noisyDr Δ σ0sq) (P.noisyD2r Δ σ0sq)
      (fun n a z => P.nCs * (Δ n a * P.noisyEnv σ0sq n a z)) n u η
  have hWf := P.noisyRepS_whitens K x Δ hΔ σ0sq hσ κ
  -- `Reg` of the full representation (as in `P2NoisyEta`)
  have hdm : ∀ n a, Measurable ((P.noisyCov K x Δ hΔ σ0sq hσ).dF n (P.noisyCov K x Δ hΔ σ0sq hσ).η0 a) :=
    fun n a => by
    show Measurable (P.noisyDF Δ n P.η0 a)
    unfold noisyDF
    split_ifs with h
    · exact measurable_const
    · exact (P.hdr (jetΔ Δ) n _ 0 P.η0).mul (Real.measurable_exp.comp (P.meas _ _))
  have hFm : ∀ n u, Measurable ((P.noisyCov K x Δ hΔ σ0sq hσ).F n u (P.noisyCov K x Δ hΔ σ0sq hσ).η0) :=
    fun n u => Real.measurable_exp.comp (P.meas _ _)
  have hR0 : (P.noisyRepM K x Δ hΔ σ0sq hσ).Reg := P2CovData.l2Rep_Reg (P.noisyBase K x Δ hΔ σ0sq hσ) (P.noisyDr Δ σ0sq) (P.noisyD2r Δ σ0sq) _
    (P.noisy_Dr0 K x Δ hΔ σ0sq hσ) hFm hdm
    (fun n a => ((P.measurable_noisyEnv σ0sq n a).const_mul _).const_mul _)
    (fun n a => ⟨P.nCs * (Δ n a * max 1 σ0sq⁻¹), fun z => by
      have hCs : 0 ≤ P.nCs := zero_le_one.trans (le_max_right _ _)
      show |P.nCs * (Δ n a * P.noisyEnv σ0sq n a z)| ≤ _
      rw [abs_of_nonneg (mul_nonneg hCs (mul_nonneg (hΔ n a).le (P.noisyEnv_nonneg hσ n a z)))]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (P.noisyEnv_le σ0sq n a z) (hΔ n a).le) hCs⟩)
  have hR : (P.noisyRepS K x Δ hΔ σ0sq hσ κ).Reg := L2Rep.reg_scaleM (Real.exp_pos _).le hR0
  have hAinj : ∀ n, Function.Injective (Ac n).mulVec := fun n => contrasts_injective (X n) (hX n) (Ac n) (hspan n) (hk n)
  have hWA : (P.noisyRepAS K x Δ hΔ σ0sq hσ κ X hX Ac hspan hk).WhitensCov
      (contrCov (P.noisyCov K x Δ hΔ σ0sq hσ).covData Ac hAinj).Sig
      (contrW (P.noisyCov K x Δ hΔ σ0sq hσ).covData Ac hAinj) :=
    L2Rep.whitens_contr (P.noisyCov K x Δ hΔ σ0sq hσ).covData Ac hAinj hWf rfl hint
  have hdv : (contrCov (P.noisyCov K x Δ hΔ σ0sq hσ).covData Ac hAinj).IsDeriv :=
    contrCov_isDeriv _ Ac hAinj (P.noisyCov K x Δ hΔ σ0sq hσ).covData_isDeriv
  have h2A : (P.noisyRepAS K x Δ hΔ σ0sq hσ κ X hX Ac hspan hk).HF2
      {(P.noisyRepAS K x Δ hΔ σ0sq hσ κ X hX Ac hspan hk).η₀} :=
    (P.noisyRepS K x Δ hΔ σ0sq hσ κ).hF2_contr hL.1 hL.2.2 (hR.2.2.mono fun n hn a => (hn a).1)
      (fun n a u => (P.measurable_noisyDr Δ σ0sq n a u _).aestronglyMeasurable)
  have h4A : (P.noisyRepAS K x Δ hΔ σ0sq hσ κ X hX Ac hspan hk).HF4 :=
    (P.noisyRepS K x Δ hΔ σ0sq hσ κ).hF4_contr hL.2.1 hR
  -- (F5): the Christoffel weight is bounded (as in `noisyRepM_hF5`)
  obtain ⟨C₀, h5⟩ := P.noisyRepM_hF5 K x Δ hΔ σ0sq hσ hd hD hxD
  replace h5 : (P.noisyRepS K x Δ hΔ σ0sq hσ κ).HF5 C₀ d := h5
  have hchr : ∃ Cv : ℝ, ∀ᶠ n in atTop, ∀ z, chrW ((P.noisyRepS K x Δ hΔ σ0sq hσ κ).φ n) z ≤ Cv := by
    classical
    obtain ⟨Cc, hCc, hch⟩ := GaussianLean.Christoffel.christDens_le hD (P.C0 / P.c0) P.s
      (div_nonneg P.C0_pos.le P.c0_pos.le)
    have hf0 : ∀ ω, 0 < (P.noisyBase K x Δ hΔ σ0sq hσ).f0 ω := (P.noisyBase K x Δ hΔ σ0sq hσ).f0_pos
    have hWW := fun n => (P.noisyBase K x Δ hΔ σ0sq hσ).eq' n
    refine ⟨max Cc 1, Eventually.of_forall fun n z => ?_⟩
    show chrW (noisyBasisN (P.noisyBase K x Δ hΔ σ0sq hσ).f0 (x n) ((P.noisyBase K x Δ hΔ σ0sq hσ).W n)⁻¹ σ0sq) z ≤ _
    cases z with
    | inl p =>
      refine (chrW_noisyBasisN_inl_le (fun ω => (hf0 ω).le) (x n) _ (hWW n) p).trans ?_
      refine le_max_of_le_left ((ENNReal.ofReal_le_ofReal_iff hCc).1 ?_)
      refine (gramDensEps_le_christDens (x n) (P.noisyBase K x Δ hΔ σ0sq hσ).f0_int (fun ω => (hf0 ω).le)
        (fun ω => show Real.exp _ = Real.exp _ by rw [P.even]) hσ p.1).trans ?_
      refine hch _ hf0 (P.noisyBase K x Δ hΔ σ0sq hσ).f0_meas (fun ω ζ => P.ratio0 ω ζ) _ (fun t ht => ?_) p.1
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 ht; exact hxD n j
    | inr j =>
      exact (chrW_noisyBasisN_inr_le (fun ω => (hf0 ω).le) (P.noisyBase K x Δ hΔ σ0sq hσ).f0_int (x n) _ hσ
        (hWW n) j).trans (le_max_right _ _)
  obtain ⟨Cv, hchr⟩ := hchr
  have h5A : (P.noisyRepAS K x Δ hΔ σ0sq hσ κ X hX Ac hspan hk).HF5 C₀ d :=
    (P.noisyRepS K x Δ hΔ σ0sq hσ κ).hF5_contr h5 (fun n => measurable_radius _) hchr
  -- (F1) for the full and the contrast data
  have hspecF := P.noisyRepS_specOn K x Δ hΔ σ0sq hσ κ hκ hH
  have hspecA := (P.noisyRepS K x Δ hΔ σ0sq hσ κ).specOn_contr
    (Q := contrQ (P.noisyCov K x Δ hΔ σ0sq hσ).covData Ac hAinj (P.noisyBase K x Δ hΔ σ0sq hσ).W)
    (hQ := contrQ_mul_transpose_l2 (P.noisyCov K x Δ hΔ σ0sq hσ).covData Ac hAinj hWf rfl) hint hspecF
  -- the KL lower bound of the full data on `Uₙ × H` from `ass:identeps` at `η₀` (`klM_lower_of_l2`)
  obtain ⟨Dh, hDh⟩ := (hHc.isBounded.sub (Bornology.isBounded_singleton (x := P.η0))).subset_closedBall 0
  have hDη : ∀ e ∈ H, ‖e - (P.noisyRepS K x Δ hΔ σ0sq hσ κ).η₀‖ ≤ Dh := fun e he => by
    have h1 := hDh (Set.sub_mem_sub he (Set.mem_singleton P.η0))
    show ‖e - P.η0‖ ≤ Dh
    simpa using h1
  have hkl := klM_lower_of_l2 hWf rfl hUsub hHv hη₀ hDη hc₁ hspecF hkl h5 (P.noisyRepS_hW K x Δ hΔ σ0sq hσ κ hd)
    (P.noisyRepS_regEnvN K x Δ hΔ σ0sq hσ κ) (P.noisyRepS_bddOn K x Δ hΔ σ0sq hσ κ hH)
    (P.noisyRepS_hN1on K x Δ hΔ σ0sq hσ κ hH)
  -- contiguity of the full-data laws at `η*` (`thm:lk-main`(c3))
  have h0𝒰 : ∀ᶠ n in atTop, (0 : Fin (q + 1) → ℝ) ∈ P.noisyUκ Δ κ n :=
    (hball 0).mono fun n hn => hn (mem_closedBall_self le_rfl)
  have hmc := mutContig_of_l2_specOn (CovData.isCovExper_toExper _) hWf rfl h0𝒰 hHv hη₀ hDη hc₁ hspecF h5
    (P.noisyRepS_hW K x Δ hΔ σ0sq hσ κ hd) (P.noisyRepS_regEnvN K x Δ hΔ σ0sq hσ κ)
    (P.noisyRepS_bddOn K x Δ hΔ σ0sq hσ κ hH) (P.noisyRepS_hN1on K x Δ hΔ σ0sq hσ κ hH) hηs
  -- the KL lower bound of the contrast data (`klPart_compress_ge`)
  have hklA : ∃ c C₀ : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u ∈ U n, ∀ η ∈ H,
      c * ‖u‖ ^ 2 - C₀ ≤ (contrCov (P.noisyCov K x Δ hΔ σ0sq hσ).covData Ac hAinj).klM n u η := by
    obtain ⟨ck, Ck, hck, hKev⟩ := hkl
    refine ⟨ck, Ck + r₀ * ((min (P.cκ σ0sq κ) 1)⁻¹ +
      max (P.Cκ σ0sq κ) 1), hck, ?_⟩
    filter_upwards [hKev, hspecF, hUsub] with n hKn hspn hUn u hu η hη
    have hfull := hKn u hu η hη
    have hS0 := l2Mat_isHermitian (ν := (P.noisyRepS K x Δ hΔ σ0sq hσ κ).ν n) ((P.noisyRepS K x Δ hΔ σ0sq hσ κ).φ n)
      ((P.noisyRepS K x Δ hΔ σ0sq hσ κ).r n u η)
    have hcmp := klPart_compress_ge (hk n) hS0 (contrQ_mul_transpose_l2 (P.noisyCov K x Δ hΔ σ0sq hσ).covData Ac
      hAinj hWf rfl n) hc₁ fun i => ⟨(hspn _ (hUn hu) _ hη i).1, (hspn _ (hUn hu) _ hη i).2⟩
    have e1 : (P.noisyCov K x Δ hΔ σ0sq hσ).covData.klM n u η =
        klPart (l2Mat ((P.noisyRepS K x Δ hΔ σ0sq hσ κ).ν n) ((P.noisyRepS K x Δ hΔ σ0sq hσ κ).φ n)
          ((P.noisyRepS K x Δ hΔ σ0sq hσ κ).r n u η)) :=
      (P.noisyCov K x Δ hΔ σ0sq hσ).covData.klM_eq_klPart_l2Mat hWf rfl n u _
    have e2 : (contrCov (P.noisyCov K x Δ hΔ σ0sq hσ).covData Ac hAinj).klM n u η =
        klPart (contrQ (P.noisyCov K x Δ hΔ σ0sq hσ).covData Ac hAinj (P.noisyBase K x Δ hΔ σ0sq hσ).W n *
          (l2Mat ((P.noisyRepS K x Δ hΔ σ0sq hσ κ).ν n) ((P.noisyRepS K x Δ hΔ σ0sq hσ κ).φ n)
            ((P.noisyRepS K x Δ hΔ σ0sq hσ κ).r n u η) :
            Matrix (Fin ((P.noisyCov K x Δ hΔ σ0sq hσ).K n)) (Fin ((P.noisyCov K x Δ hΔ σ0sq hσ).K n)) ℝ) *
          (contrQ (P.noisyCov K x Δ hΔ σ0sq hσ).covData Ac hAinj (P.noisyBase K x Δ hΔ σ0sq hσ).W n)ᵀ) := by
      rw [(contrCov (P.noisyCov K x Δ hΔ σ0sq hσ).covData Ac hAinj).klM_eq_klPart_l2Mat hWA rfl]
      exact congrArg klPart ((P.noisyRepS K x Δ hΔ σ0sq hσ κ).contr_l2Mat (hint n u _))
    rw [e2]
    have hfull' := hfull.trans_eq e1
    refine le_trans ?_ hcmp
    exact (le_of_eq (by ring)).trans (sub_le_sub_right hfull' _)
  -- `lem:remlfin` and the profile correction
  have hMm : ∀ n a, AEStronglyMeasurable ((P.noisyRepS K x Δ hΔ σ0sq hσ κ).M n a)
      ((P.noisyRepS K x Δ hΔ σ0sq hσ κ).ν n) := fun n a =>
    ((((P.measurable_noisyEnv σ0sq n a).const_mul _).const_mul _).const_mul _).aestronglyMeasurable
  have hop := remlOpCond_of_l2 hWf rfl (P.noisyCov K x Δ hΔ σ0sq hσ).covData_isDeriv hL hR hMm
  have hM := P.noisyRepS_M_small K x Δ hΔ σ0sq hσ κ hΔ0
  have hdadm := Dm.dAdm_Dpr_ev_l2 hWf rfl hc₁ hspecF (P.noisyRepS_hE K x Δ hΔ σ0sq hσ κ hκ hH)
    (P.noisyRepS_bddOn K x Δ hΔ σ0sq hσ κ hH) hM hball hUsub
  exact Dm.reml_conv_of_l2 hWA rfl hdv h2A (P.noisyUκ_convex Δ κ) hball hUball hhull hHv hHc hη₀ (singleton_subset_iff.2 hηs)
    hc₁ hspecA h4A h5A (P.noisyRepS_hW K x Δ hΔ σ0sq hσ κ hd) (P.noisyRepS_regEnvN K x Δ hΔ σ0sq hσ κ)
    (P.noisyRepS_bddOn K x Δ hΔ σ0sq hσ κ hH) (P.noisyRepS_hN1on K x Δ hΔ σ0sq hσ κ hH)
    (P.noisyRepS_hE K x Δ hΔ σ0sq hσ κ hκ hH) (P.noisyRepS_hC1on_H K x Δ hΔ σ0sq hσ κ hκ hJ hH)
    (P.noisyRepS_hNmixOn K x Δ hΔ σ0sq hσ κ hκ hJ hH) (P.noisyRepS_regDer_H K x Δ hΔ σ0sq hσ κ hH) hklA hop hEig (mem_singleton _)
    (fun A hA => hmc.2 A hA) hdadm

/-- **`cor:reml` with measurement error, nuisance maximised jointly over `H`, `ass:identeps` at `η₀` only, parameter
sets inside `noisyUκ κ`**: as `noisy_reml_joint_eta0`, with `noisyU` replaced by `noisyUκ κ` for any `κ ≥ 0`. -/
theorem noisy_reml_joint_eta0_κ [Nontrivial E] (hκ : 0 ≤ κ) {H : Set (P2Vec r)} (hJ : P.JointC2) (hHc : IsCompact H)
    (hHv : Convex ℝ H) (hη₀ : P.η0 ∈ H) (hH : H ⊆ P.H') (hU : P.U ∈ 𝓝 P.θ0) (hd : 1 ≤ d) {D : Set E} (hD : Bornology.IsBounded D)
    (hxD : ∀ n j, x n j ∈ D) (hK : ∀ᶠ n in atTop, 1 ≤ K n)
    (hΔ0 : ∀ a, Tendsto (fun n => Δ n a) atTop (𝓝 0))
    (hnJ : ∃ Cn : ℝ, ∀ᶠ n in atTop, ∀ j : Fin q, Δ n (Fin.castSucc j) ^ 2 * P.Jε K n j ≤ Cn)
    (hnE : ∃ Cn : ℝ, ∀ᶠ n in atTop, Δ n (Fin.last q) ^ 2 * (K n : ℝ) ≤ Cn)
    {U : ℕ → Set (Fin (q + 1) → ℝ)}
    (hUball : ∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : Fin (q + 1) → ℝ) T ⊆ U n)
    (hhull : ∀ᶠ n in atTop, cubeHull (U n) ⊆ P.noisyUκ Δ κ n)
    (hkl : ∃ c C₀ : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u ∈ U n,
      c * ‖u‖ ^ 2 - C₀ ≤ (P.noisyCov K x Δ hΔ σ0sq hσ).covData.klM n u P.η0)
    (hEig : EigBdd fun n => (P.noisyCov K x Δ hΔ σ0sq hσ).covData.info n P.η0)
    {r₀ : ℕ} {k : ℕ → ℕ} (X : ∀ n, Matrix (Fin (K n)) (Fin r₀) ℝ) (hX : ∀ n, Function.Injective (X n).mulVec)
    (Ac : ∀ n, Matrix (Fin (K n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = K n) :
    let Dm := meanDataOfSpan (P.noisyCov K x Δ hΔ σ0sq hσ).covData X hX Ac hspan hk
    ∀ ξ : Fin r₀ → ℝ,
      ∀ G ∈ ({Dm.meanExt.LA, Dm.meanExt.Lpr} :
        Set (∀ n, (Fin (q + 1) → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin (K n)) → ℝ)),
      ∀ S : ∀ n, EuclideanSpace ℝ (Fin (K n)) → (Fin (q + 1) → ℝ) × P2Vec r,
        MaxSel G (fun n => Dm.meanExt.Pξ n ξ) U H S →
        ConvP (fun n => Dm.meanExt.Pξ n ξ)
          (fun n ω => ‖(S n ω).1 - (Dm.C.toExper.Γ n Dm.C.toExper.η₀)⁻¹ *ᵥ
            Dm.C.toExper.Z n Dm.C.toExper.η₀ (Dm.meanExt.noise n ξ ω)‖) := by
  intro Dm
  have hL := P.noisyRepS_localM K x Δ hΔ σ0sq hσ κ hκ (P.noisy_localM K x Δ hΔ σ0sq hσ hU hD hxD hK hΔ0 hnJ hnE)
  have hball : ∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : Fin (q + 1) → ℝ) T ⊆ P.noisyUκ Δ κ n := fun T =>
    (hUball T).and hhull |>.mono fun n hn => hn.1.trans ((subset_cubeHull _).trans hn.2)
  have hUsub : ∀ᶠ n in atTop, U n ⊆ P.noisyUκ Δ κ n := hhull.mono fun n hn => (subset_cubeHull _).trans hn
  have hc₁ : 0 < P.cκ σ0sq κ := P.cκ_pos σ0sq κ
  have hint : ∀ n u η, (P.noisyRepS K x Δ hΔ σ0sq hσ κ).IntSymb n ((P.noisyRepS K x Δ hΔ σ0sq hσ κ).r n u η) :=
    fun n u η => P2CovData.l2Rep_intSymb (C := P.noisyCov K x Δ hΔ σ0sq hσ) (P.noisyBase K x Δ hΔ σ0sq hσ) (P.noisyDr Δ σ0sq) (P.noisyD2r Δ σ0sq)
      (fun n a z => P.nCs * (Δ n a * P.noisyEnv σ0sq n a z)) n u η
  have hWf := P.noisyRepS_whitens K x Δ hΔ σ0sq hσ κ
  -- `Reg` of the full representation (as in `P2NoisyEta`)
  have hdm : ∀ n a, Measurable ((P.noisyCov K x Δ hΔ σ0sq hσ).dF n (P.noisyCov K x Δ hΔ σ0sq hσ).η0 a) :=
    fun n a => by
    show Measurable (P.noisyDF Δ n P.η0 a)
    unfold noisyDF
    split_ifs with h
    · exact measurable_const
    · exact (P.hdr (jetΔ Δ) n _ 0 P.η0).mul (Real.measurable_exp.comp (P.meas _ _))
  have hFm : ∀ n u, Measurable ((P.noisyCov K x Δ hΔ σ0sq hσ).F n u (P.noisyCov K x Δ hΔ σ0sq hσ).η0) :=
    fun n u => Real.measurable_exp.comp (P.meas _ _)
  have hR0 : (P.noisyRepM K x Δ hΔ σ0sq hσ).Reg := P2CovData.l2Rep_Reg (P.noisyBase K x Δ hΔ σ0sq hσ) (P.noisyDr Δ σ0sq) (P.noisyD2r Δ σ0sq) _
    (P.noisy_Dr0 K x Δ hΔ σ0sq hσ) hFm hdm
    (fun n a => ((P.measurable_noisyEnv σ0sq n a).const_mul _).const_mul _)
    (fun n a => ⟨P.nCs * (Δ n a * max 1 σ0sq⁻¹), fun z => by
      have hCs : 0 ≤ P.nCs := zero_le_one.trans (le_max_right _ _)
      show |P.nCs * (Δ n a * P.noisyEnv σ0sq n a z)| ≤ _
      rw [abs_of_nonneg (mul_nonneg hCs (mul_nonneg (hΔ n a).le (P.noisyEnv_nonneg hσ n a z)))]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (P.noisyEnv_le σ0sq n a z) (hΔ n a).le) hCs⟩)
  have hR : (P.noisyRepS K x Δ hΔ σ0sq hσ κ).Reg := L2Rep.reg_scaleM (Real.exp_pos _).le hR0
  have hAinj : ∀ n, Function.Injective (Ac n).mulVec := fun n => contrasts_injective (X n) (hX n) (Ac n) (hspan n) (hk n)
  have hWA : (P.noisyRepAS K x Δ hΔ σ0sq hσ κ X hX Ac hspan hk).WhitensCov
      (contrCov (P.noisyCov K x Δ hΔ σ0sq hσ).covData Ac hAinj).Sig
      (contrW (P.noisyCov K x Δ hΔ σ0sq hσ).covData Ac hAinj) :=
    L2Rep.whitens_contr (P.noisyCov K x Δ hΔ σ0sq hσ).covData Ac hAinj hWf rfl hint
  have hdv : (contrCov (P.noisyCov K x Δ hΔ σ0sq hσ).covData Ac hAinj).IsDeriv :=
    contrCov_isDeriv _ Ac hAinj (P.noisyCov K x Δ hΔ σ0sq hσ).covData_isDeriv
  have h2A : (P.noisyRepAS K x Δ hΔ σ0sq hσ κ X hX Ac hspan hk).HF2
      {(P.noisyRepAS K x Δ hΔ σ0sq hσ κ X hX Ac hspan hk).η₀} :=
    (P.noisyRepS K x Δ hΔ σ0sq hσ κ).hF2_contr hL.1 hL.2.2 (hR.2.2.mono fun n hn a => (hn a).1)
      (fun n a u => (P.measurable_noisyDr Δ σ0sq n a u _).aestronglyMeasurable)
  have h4A : (P.noisyRepAS K x Δ hΔ σ0sq hσ κ X hX Ac hspan hk).HF4 :=
    (P.noisyRepS K x Δ hΔ σ0sq hσ κ).hF4_contr hL.2.1 hR
  -- (F5): the Christoffel weight is bounded (as in `noisyRepM_hF5`)
  obtain ⟨C₀, h5⟩ := P.noisyRepM_hF5 K x Δ hΔ σ0sq hσ hd hD hxD
  replace h5 : (P.noisyRepS K x Δ hΔ σ0sq hσ κ).HF5 C₀ d := h5
  have hchr : ∃ Cv : ℝ, ∀ᶠ n in atTop, ∀ z, chrW ((P.noisyRepS K x Δ hΔ σ0sq hσ κ).φ n) z ≤ Cv := by
    classical
    obtain ⟨Cc, hCc, hch⟩ := GaussianLean.Christoffel.christDens_le hD (P.C0 / P.c0) P.s
      (div_nonneg P.C0_pos.le P.c0_pos.le)
    have hf0 : ∀ ω, 0 < (P.noisyBase K x Δ hΔ σ0sq hσ).f0 ω := (P.noisyBase K x Δ hΔ σ0sq hσ).f0_pos
    have hWW := fun n => (P.noisyBase K x Δ hΔ σ0sq hσ).eq' n
    refine ⟨max Cc 1, Eventually.of_forall fun n z => ?_⟩
    show chrW (noisyBasisN (P.noisyBase K x Δ hΔ σ0sq hσ).f0 (x n) ((P.noisyBase K x Δ hΔ σ0sq hσ).W n)⁻¹ σ0sq) z ≤ _
    cases z with
    | inl p =>
      refine (chrW_noisyBasisN_inl_le (fun ω => (hf0 ω).le) (x n) _ (hWW n) p).trans ?_
      refine le_max_of_le_left ((ENNReal.ofReal_le_ofReal_iff hCc).1 ?_)
      refine (gramDensEps_le_christDens (x n) (P.noisyBase K x Δ hΔ σ0sq hσ).f0_int (fun ω => (hf0 ω).le)
        (fun ω => show Real.exp _ = Real.exp _ by rw [P.even]) hσ p.1).trans ?_
      refine hch _ hf0 (P.noisyBase K x Δ hΔ σ0sq hσ).f0_meas (fun ω ζ => P.ratio0 ω ζ) _ (fun t ht => ?_) p.1
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 ht; exact hxD n j
    | inr j =>
      exact (chrW_noisyBasisN_inr_le (fun ω => (hf0 ω).le) (P.noisyBase K x Δ hΔ σ0sq hσ).f0_int (x n) _ hσ
        (hWW n) j).trans (le_max_right _ _)
  obtain ⟨Cv, hchr⟩ := hchr
  have h5A : (P.noisyRepAS K x Δ hΔ σ0sq hσ κ X hX Ac hspan hk).HF5 C₀ d :=
    (P.noisyRepS K x Δ hΔ σ0sq hσ κ).hF5_contr h5 (fun n => measurable_radius _) hchr
  -- (F1) for the full and the contrast data
  have hspecF := P.noisyRepS_specOn K x Δ hΔ σ0sq hσ κ hκ hH
  have hspecA := (P.noisyRepS K x Δ hΔ σ0sq hσ κ).specOn_contr
    (Q := contrQ (P.noisyCov K x Δ hΔ σ0sq hσ).covData Ac hAinj (P.noisyBase K x Δ hΔ σ0sq hσ).W)
    (hQ := contrQ_mul_transpose_l2 (P.noisyCov K x Δ hΔ σ0sq hσ).covData Ac hAinj hWf rfl) hint hspecF
  -- the KL lower bound of the full data on `Uₙ × H` from `ass:identeps` at `η₀` (`klM_lower_of_l2`)
  obtain ⟨Dh, hDh⟩ := (hHc.isBounded.sub (Bornology.isBounded_singleton (x := P.η0))).subset_closedBall 0
  have hDη : ∀ e ∈ H, ‖e - (P.noisyRepS K x Δ hΔ σ0sq hσ κ).η₀‖ ≤ Dh := fun e he => by
    have h1 := hDh (Set.sub_mem_sub he (Set.mem_singleton P.η0))
    show ‖e - P.η0‖ ≤ Dh
    simpa using h1
  have hkl := klM_lower_of_l2 hWf rfl hUsub hHv hη₀ hDη hc₁ hspecF hkl h5 (P.noisyRepS_hW K x Δ hΔ σ0sq hσ κ hd)
    (P.noisyRepS_regEnvN K x Δ hΔ σ0sq hσ κ) (P.noisyRepS_bddOn K x Δ hΔ σ0sq hσ κ hH)
    (P.noisyRepS_hN1on K x Δ hΔ σ0sq hσ κ hH)
  -- the KL lower bound of the contrast data (`klPart_compress_ge`)
  have hklA : ∃ c C₀ : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u ∈ U n, ∀ η ∈ H,
      c * ‖u‖ ^ 2 - C₀ ≤ (contrCov (P.noisyCov K x Δ hΔ σ0sq hσ).covData Ac hAinj).klM n u η := by
    obtain ⟨ck, Ck, hck, hKev⟩ := hkl
    refine ⟨ck, Ck + r₀ * ((min (P.cκ σ0sq κ) 1)⁻¹ +
      max (P.Cκ σ0sq κ) 1), hck, ?_⟩
    filter_upwards [hKev, hspecF, hUsub] with n hKn hspn hUn u hu η hη
    have hfull := hKn u hu η hη
    have hS0 := l2Mat_isHermitian (ν := (P.noisyRepS K x Δ hΔ σ0sq hσ κ).ν n) ((P.noisyRepS K x Δ hΔ σ0sq hσ κ).φ n)
      ((P.noisyRepS K x Δ hΔ σ0sq hσ κ).r n u η)
    have hcmp := klPart_compress_ge (hk n) hS0 (contrQ_mul_transpose_l2 (P.noisyCov K x Δ hΔ σ0sq hσ).covData Ac
      hAinj hWf rfl n) hc₁ fun i => ⟨(hspn _ (hUn hu) _ hη i).1, (hspn _ (hUn hu) _ hη i).2⟩
    have e1 : (P.noisyCov K x Δ hΔ σ0sq hσ).covData.klM n u η =
        klPart (l2Mat ((P.noisyRepS K x Δ hΔ σ0sq hσ κ).ν n) ((P.noisyRepS K x Δ hΔ σ0sq hσ κ).φ n)
          ((P.noisyRepS K x Δ hΔ σ0sq hσ κ).r n u η)) :=
      (P.noisyCov K x Δ hΔ σ0sq hσ).covData.klM_eq_klPart_l2Mat hWf rfl n u _
    have e2 : (contrCov (P.noisyCov K x Δ hΔ σ0sq hσ).covData Ac hAinj).klM n u η =
        klPart (contrQ (P.noisyCov K x Δ hΔ σ0sq hσ).covData Ac hAinj (P.noisyBase K x Δ hΔ σ0sq hσ).W n *
          (l2Mat ((P.noisyRepS K x Δ hΔ σ0sq hσ κ).ν n) ((P.noisyRepS K x Δ hΔ σ0sq hσ κ).φ n)
            ((P.noisyRepS K x Δ hΔ σ0sq hσ κ).r n u η) :
            Matrix (Fin ((P.noisyCov K x Δ hΔ σ0sq hσ).K n)) (Fin ((P.noisyCov K x Δ hΔ σ0sq hσ).K n)) ℝ) *
          (contrQ (P.noisyCov K x Δ hΔ σ0sq hσ).covData Ac hAinj (P.noisyBase K x Δ hΔ σ0sq hσ).W n)ᵀ) := by
      rw [(contrCov (P.noisyCov K x Δ hΔ σ0sq hσ).covData Ac hAinj).klM_eq_klPart_l2Mat hWA rfl]
      exact congrArg klPart ((P.noisyRepS K x Δ hΔ σ0sq hσ κ).contr_l2Mat (hint n u _))
    rw [e2]
    have hfull' := hfull.trans_eq e1
    refine le_trans ?_ hcmp
    exact (le_of_eq (by ring)).trans (sub_le_sub_right hfull' _)
  -- `lem:remlfin` and the profile correction
  have hMm : ∀ n a, AEStronglyMeasurable ((P.noisyRepS K x Δ hΔ σ0sq hσ κ).M n a)
      ((P.noisyRepS K x Δ hΔ σ0sq hσ κ).ν n) := fun n a =>
    ((((P.measurable_noisyEnv σ0sq n a).const_mul _).const_mul _).const_mul _).aestronglyMeasurable
  have hop := remlOpCond_of_l2 hWf rfl (P.noisyCov K x Δ hΔ σ0sq hσ).covData_isDeriv hL hR hMm
  have hM := P.noisyRepS_M_small K x Δ hΔ σ0sq hσ κ hΔ0
  have hdadm := Dm.dAdm_Dpr_ev_l2 hWf rfl hc₁ hspecF (P.noisyRepS_hE K x Δ hΔ σ0sq hσ κ hκ hH)
    (P.noisyRepS_bddOn K x Δ hΔ σ0sq hσ κ hH) hM hball hUsub
  exact Dm.reml_conv_of_l2 hWA rfl hdv h2A (P.noisyUκ_convex Δ κ) hball hUball hhull hHv hHc hη₀ subset_rfl
    hc₁ hspecA h4A h5A (P.noisyRepS_hW K x Δ hΔ σ0sq hσ κ hd) (P.noisyRepS_regEnvN K x Δ hΔ σ0sq hσ κ)
    (P.noisyRepS_bddOn K x Δ hΔ σ0sq hσ κ hH) (P.noisyRepS_hN1on K x Δ hΔ σ0sq hσ κ hH)
    (P.noisyRepS_hE K x Δ hΔ σ0sq hσ κ hκ hH) (P.noisyRepS_hC1on_H K x Δ hΔ σ0sq hσ κ hκ hJ hH)
    (P.noisyRepS_hNmixOn K x Δ hΔ σ0sq hσ κ hκ hJ hH) (P.noisyRepS_regDer_H K x Δ hΔ σ0sq hσ κ hH) hklA hop hEig hη₀
    (AsymptoticStats.Contig.refl _) hdadm

end P1ScoreFamily

end

end MLEJets.Bridge
