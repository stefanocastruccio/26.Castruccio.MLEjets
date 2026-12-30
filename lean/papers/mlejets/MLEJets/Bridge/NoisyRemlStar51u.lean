import MLEJets.Bridge.NoisyReml51t
import MLEJets.NlBetaQuC3
import MLEJets.Bridge.L2KLLower

/-!
# `cor:reml` with measurement error, nuisance fixed at `η* ≠ η₀`

`MeanData.reml_conv_of_l2` needs contiguity of the full-data laws at the point `η*` at which the nuisance is
fixed. For the noisy model this is `thm:lk-main`(c3) (sec:nuggetlan: "(c1)--(c4) give ... contiguity ... at every
`η ∈ H`", supp/part2.tex l.84-86), and it follows from the spectral and Hilbert–Schmidt bounds only:

* `mutContig_of_l2_specOn` (general): for covariance data with an `L²` representation `R`, (F1) on `𝒰ₙ × H`
  (`R.SpecOn`, `0 ∈ 𝒰ₙ` eventually) and (F5), `HW`, `RegEnv`, `BddOn`, (N) first order on `𝒰ₙ × H` (`H` convex,
  bounded, `η₀ ∈ H`) give `P₀ ◁▷ P_{ϑ₀,η}` for every `η ∈ H` (the spectral and HS-trace fields of `NuisCondEigen`, as
  in `c3_of_cov_eigen`; the HS bound is `L2Rep.trace_sq_sub_le` at `u = 0`).
* `P1ScoreFamily.noisy_reml_star` (generic norming with (V3)): REML and profile maximisers over `Uₙ × {η*}`,
  `η* ∈ H`, every `ξ`; `ass:identeps` only at `η₀` (as the paper: (K) is used at `η₀` only), the bound on `Uₙ × H` of
  the contrast data being derived by `klM_lower_of_l2`; the joint `C²` condition `hJ` as in `noisy_reml_joint`.
* Paper level, on every design whose information is as large as the model allows (hypotheses of
  `noisy_reml_fixed_paper_IE` plus `hJ`, `H ⊆ H'` compact convex with `η₀, η* ∈ H`):
  `noisy_reml_fixed_star_paper_51u` (expansion), `noisy_reml_law_star_paper_51u` (limit law `N(0,Γ⁻¹)` under every
  `P_ξ`, measurable estimators).

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton Metric Set
open GaussianLean.L2Noisy GaussianLean.L2Compression GaussianLean.L2CosSin GaussianLean.Skeleton.LK

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

section Contig

variable {m : ℕ → ℕ} {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {Y : Type*} [MeasurableSpace Y]

/-- **`thm:lk-main`(c3) from (F1), (F5), (N) on `𝒰ₙ × H`** (see the module docstring). -/
theorem mutContig_of_l2_specOn {Xp : Exper (fun n => EuclideanSpace ℝ (Fin (m n))) q N} {C : CovData m q N}
    (hX : IsCovExper Xp C) {R : L2Rep q N m Y} {V : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ}
    (hW : R.WhitensCov C.Sig V) (hη : R.η₀ = C.η₀) {𝒰 : ℕ → Set (Fin q → ℝ)} {H : Set N}
    (h0𝒰 : ∀ᶠ n in atTop, (0 : Fin q → ℝ) ∈ 𝒰 n) (hH : Convex ℝ H) (h0 : R.η₀ ∈ H) {D : ℝ}
    (hD : ∀ η ∈ H, ‖η - R.η₀‖ ≤ D) {c₁ C₁ : ℝ} (hc₁ : 0 < c₁) (hF1 : R.SpecOn 𝒰 H c₁ C₁)
    {C₀ : ℝ} {d : ℕ} {w : ℝ → ℝ} (h5 : R.HF5 C₀ d) (hw : R.HW w) (hreg : R.RegEnv w) (hb : R.BddOn 𝒰 H)
    (hN : R.HN1on w 𝒰 H) {η : N} (hηH : η ∈ H) :
    MutContig (Pb Xp Xp.η₀) (Pb Xp η) := by
  obtain ⟨Cd, hCd⟩ := R.trace_sq_sub_le hH h0 hD h5 hw hreg hb hN
  have hWW : ∀ n, C.W n η * (C.W n η)ᵀ = 1 + cj (C.wh n C.η₀ * V n) (R.Eη n 0 η) := fun n => by
    rw [C.W_mul_transpose, ← (C.Ef_eq_cj_l2 hW hη n 0 η).2, CovData.Ef]; abel
  have hspec : ∀ᶠ n in atTop, ∀ x : Fin (m n) → ℝ,
      c₁ * (x ⬝ᵥ x) ≤ x ⬝ᵥ ((C.W n η * (C.W n η)ᵀ) *ᵥ x) ∧
        x ⬝ᵥ ((C.W n η * (C.W n η)ᵀ) *ᵥ x) ≤ C₁ * (x ⬝ᵥ x) := by
    filter_upwards [hF1, h0𝒰] with n hn h0n x
    have hQ := (C.Ef_eq_cj_l2 hW hη n 0 η).1
    have hS := l2Mat_isHermitian (ν := R.ν n) (R.φ n) (R.r n 0 η)
    have heig := fun i => hn 0 h0n η hηH i
    have e : C.W n η * (C.W n η)ᵀ = cj (C.wh n C.η₀ * V n) (1 + R.Eη n 0 η) := by
      rw [hWW n, cj_add, cj_one hQ]
    rw [e, dotProduct_cj_mulVec, ← dotProduct_transpose_mulVec_self hQ x]
    exact quad_of_eigen hS heig _
  have htr : ∀ᶠ n in atTop, ((C.W n η * (C.W n η)ᵀ - 1) * (C.W n η * (C.W n η)ᵀ - 1)).trace ≤ Cd := by
    filter_upwards [hCd, h0𝒰] with n hn h0n
    have hQ := (C.Ef_eq_cj_l2 hW hη n 0 η).1
    rw [hWW n, add_sub_cancel_left, trace_mul_self_cj hQ]
    have h1 := hn 0 h0n η hηH
    have e0 : R.Eη n 0 R.η₀ = 0 := R.E_zero n
    rwa [e0, sub_zero] at h1
  exact mutContig_of_experMap Xp C.gEquiv
    ((hX.isGaussianExperAt η).mutContig_of_eigen hX.isGaussianExper.pb_eq hc₁ hspec htr)

end Contig

open MLEJets.NlMass GaussianLean.R1 GaussianLean.Taper MLEJets.Part1Lower Module MLEJets.MeanE

noncomputable section

namespace P1ScoreFamily

variable {q r d : ℕ} (P : P1ScoreFamily q (P2Vec r) d) (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
  (Δ : ℕ → Fin (q + 1) → ℝ) (hΔ : ∀ n a, 0 < Δ n a) (σ0sq : ℝ) (hσ : 0 < σ0sq)

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **`cor:reml` with measurement error, nuisance fixed at `η* ∈ H`** (`H ⊆ H'` compact convex, `η₀ ∈ H`).
Hypotheses: those of `noisy_reml_fixed` (`ass:identeps` at `η₀` only), `hJ` (`ass:score`(a) jointly `C²`, as
`noisy_reml_joint`) and `η* ∈ H`. Contiguity at `η*` is `mutContig_of_l2_specOn`; the KL bound of the contrast data on
`Uₙ × H` is `klM_lower_of_l2`. -/
theorem noisy_reml_star [Nontrivial E] {H : Set (P2Vec r)} (hJ : P.JointC2) (hHc : IsCompact H)
    (hHv : Convex ℝ H) (hη₀ : P.η0 ∈ H) (hH : H ⊆ P.H') {ηs : P2Vec r} (hηs : ηs ∈ H) (hU : P.U ∈ 𝓝 P.θ0) (hd : 1 ≤ d) {D : Set E} (hD : Bornology.IsBounded D)
    (hxD : ∀ n j, x n j ∈ D) (hK : ∀ᶠ n in atTop, 1 ≤ K n)
    (hΔ0 : ∀ a, Tendsto (fun n => Δ n a) atTop (𝓝 0))
    (hnJ : ∃ Cn : ℝ, ∀ᶠ n in atTop, ∀ j : Fin q, Δ n (Fin.castSucc j) ^ 2 * P.Jε K n j ≤ Cn)
    (hnE : ∃ Cn : ℝ, ∀ᶠ n in atTop, Δ n (Fin.last q) ^ 2 * (K n : ℝ) ≤ Cn)
    {U : ℕ → Set (Fin (q + 1) → ℝ)}
    (hUball : ∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : Fin (q + 1) → ℝ) T ⊆ U n)
    (hhull : ∀ᶠ n in atTop, cubeHull (U n) ⊆ P.noisyU Δ σ0sq n)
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
  have hL := P.noisyRepM_localM K x Δ hΔ σ0sq hσ (P.noisy_localM K x Δ hΔ σ0sq hσ hU hD hxD hK hΔ0 hnJ hnE)
  have hball : ∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : Fin (q + 1) → ℝ) T ⊆ P.noisyU Δ σ0sq n := fun T =>
    (hUball T).and hhull |>.mono fun n hn => hn.1.trans ((subset_cubeHull _).trans hn.2)
  have hUsub : ∀ᶠ n in atTop, U n ⊆ P.noisyU Δ σ0sq n := hhull.mono fun n hn => (subset_cubeHull _).trans hn
  have hc₁ : 0 < min (Real.exp (-P.Kr)) (Real.exp (-1)) := lt_min (Real.exp_pos _) (Real.exp_pos _)
  have hint : ∀ n u η, (P.noisyRepM K x Δ hΔ σ0sq hσ).IntSymb n ((P.noisyRepM K x Δ hΔ σ0sq hσ).r n u η) :=
    fun n u η => P2CovData.l2Rep_intSymb (C := P.noisyCov K x Δ hΔ σ0sq hσ) (P.noisyBase K x Δ hΔ σ0sq hσ) (P.noisyDr Δ σ0sq) (P.noisyD2r Δ σ0sq)
      (fun n a z => P.nCs * (Δ n a * P.noisyEnv σ0sq n a z)) n u η
  have hWf := P.noisyRepM_whitens K x Δ hΔ σ0sq hσ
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
  have hR : (P.noisyRepM K x Δ hΔ σ0sq hσ).Reg := P2CovData.l2Rep_Reg (P.noisyBase K x Δ hΔ σ0sq hσ) (P.noisyDr Δ σ0sq) (P.noisyD2r Δ σ0sq) _
    (P.noisy_Dr0 K x Δ hΔ σ0sq hσ) hFm hdm
    (fun n a => ((P.measurable_noisyEnv σ0sq n a).const_mul _).const_mul _)
    (fun n a => ⟨P.nCs * (Δ n a * max 1 σ0sq⁻¹), fun z => by
      have hCs : 0 ≤ P.nCs := zero_le_one.trans (le_max_right _ _)
      show |P.nCs * (Δ n a * P.noisyEnv σ0sq n a z)| ≤ _
      rw [abs_of_nonneg (mul_nonneg hCs (mul_nonneg (hΔ n a).le (P.noisyEnv_nonneg hσ n a z)))]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (P.noisyEnv_le σ0sq n a z) (hΔ n a).le) hCs⟩)
  have hAinj : ∀ n, Function.Injective (Ac n).mulVec := fun n => contrasts_injective (X n) (hX n) (Ac n) (hspan n) (hk n)
  have hWA : (P.noisyRepA K x Δ hΔ σ0sq hσ X hX Ac hspan hk).WhitensCov
      (contrCov (P.noisyCov K x Δ hΔ σ0sq hσ).covData Ac hAinj).Sig
      (contrW (P.noisyCov K x Δ hΔ σ0sq hσ).covData Ac hAinj) :=
    L2Rep.whitens_contr (P.noisyCov K x Δ hΔ σ0sq hσ).covData Ac hAinj hWf rfl hint
  have hdv : (contrCov (P.noisyCov K x Δ hΔ σ0sq hσ).covData Ac hAinj).IsDeriv :=
    contrCov_isDeriv _ Ac hAinj (P.noisyCov K x Δ hΔ σ0sq hσ).covData_isDeriv
  have h2A : (P.noisyRepA K x Δ hΔ σ0sq hσ X hX Ac hspan hk).HF2
      {(P.noisyRepA K x Δ hΔ σ0sq hσ X hX Ac hspan hk).η₀} :=
    (P.noisyRepM K x Δ hΔ σ0sq hσ).hF2_contr hL.1 hL.2.2 (hR.2.2.mono fun n hn a => (hn a).1)
      (fun n a u => (P.measurable_noisyDr Δ σ0sq n a u _).aestronglyMeasurable)
  have h4A : (P.noisyRepA K x Δ hΔ σ0sq hσ X hX Ac hspan hk).HF4 :=
    (P.noisyRepM K x Δ hΔ σ0sq hσ).hF4_contr hL.2.1 hR
  -- (F5): the Christoffel weight is bounded (as in `noisyRepM_hF5`)
  obtain ⟨C₀, h5⟩ := P.noisyRepM_hF5 K x Δ hΔ σ0sq hσ hd hD hxD
  have hchr : ∃ Cv : ℝ, ∀ᶠ n in atTop, ∀ z, chrW ((P.noisyRepM K x Δ hΔ σ0sq hσ).φ n) z ≤ Cv := by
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
  have h5A : (P.noisyRepA K x Δ hΔ σ0sq hσ X hX Ac hspan hk).HF5 C₀ d :=
    (P.noisyRepM K x Δ hΔ σ0sq hσ).hF5_contr h5 (fun n => measurable_radius _) hchr
  -- (F1) for the full and the contrast data
  have hspecF := P.noisyRepM_specOn_H K x Δ hΔ σ0sq hσ hH
  have hspecA := (P.noisyRepM K x Δ hΔ σ0sq hσ).specOn_contr
    (Q := contrQ (P.noisyCov K x Δ hΔ σ0sq hσ).covData Ac hAinj (P.noisyBase K x Δ hΔ σ0sq hσ).W)
    (hQ := contrQ_mul_transpose_l2 (P.noisyCov K x Δ hΔ σ0sq hσ).covData Ac hAinj hWf rfl) hint hspecF
  -- the KL lower bound of the full data on `Uₙ × H` from `ass:identeps` at `η₀` (`klM_lower_of_l2`)
  obtain ⟨Dh, hDh⟩ := (hHc.isBounded.sub (Bornology.isBounded_singleton (x := P.η0))).subset_closedBall 0
  have hDη : ∀ e ∈ H, ‖e - (P.noisyRepM K x Δ hΔ σ0sq hσ).η₀‖ ≤ Dh := fun e he => by
    have h1 := hDh (Set.sub_mem_sub he (Set.mem_singleton P.η0))
    show ‖e - P.η0‖ ≤ Dh
    simpa using h1
  have hkl := klM_lower_of_l2 hWf rfl hUsub hHv hη₀ hDη hc₁ hspecF hkl h5 (P.noisyRepM_hW K x Δ hΔ σ0sq hσ hd)
    (P.noisyRepM_regEnvN K x Δ hΔ σ0sq hσ) (P.noisyRepM_bddOn_H K x Δ hΔ σ0sq hσ hH)
    (P.noisyRepM_hN1on K x Δ hΔ σ0sq hσ hH)
  -- contiguity of the full-data laws at `η*` (`thm:lk-main`(c3))
  have h0𝒰 : ∀ᶠ n in atTop, (0 : Fin (q + 1) → ℝ) ∈ P.noisyU Δ σ0sq n :=
    (hball 0).mono fun n hn => hn (mem_closedBall_self le_rfl)
  have hmc := mutContig_of_l2_specOn (CovData.isCovExper_toExper _) hWf rfl h0𝒰 hHv hη₀ hDη hc₁ hspecF h5
    (P.noisyRepM_hW K x Δ hΔ σ0sq hσ hd) (P.noisyRepM_regEnvN K x Δ hΔ σ0sq hσ)
    (P.noisyRepM_bddOn_H K x Δ hΔ σ0sq hσ hH) (P.noisyRepM_hN1on K x Δ hΔ σ0sq hσ hH) hηs
  -- the KL lower bound of the contrast data (`klPart_compress_ge`)
  have hklA : ∃ c C₀ : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u ∈ U n, ∀ η ∈ H,
      c * ‖u‖ ^ 2 - C₀ ≤ (contrCov (P.noisyCov K x Δ hΔ σ0sq hσ).covData Ac hAinj).klM n u η := by
    obtain ⟨ck, Ck, hck, hKev⟩ := hkl
    refine ⟨ck, Ck + r₀ * ((min (min (Real.exp (-P.Kr)) (Real.exp (-1))) 1)⁻¹ +
      max (max (Real.exp P.Kr) (Real.exp 1)) 1), hck, ?_⟩
    filter_upwards [hKev, hspecF, hUsub] with n hKn hspn hUn u hu η hη
    have hfull := hKn u hu η hη
    have hS0 := l2Mat_isHermitian (ν := (P.noisyRepM K x Δ hΔ σ0sq hσ).ν n) ((P.noisyRepM K x Δ hΔ σ0sq hσ).φ n)
      ((P.noisyRepM K x Δ hΔ σ0sq hσ).r n u η)
    have hcmp := klPart_compress_ge (hk n) hS0 (contrQ_mul_transpose_l2 (P.noisyCov K x Δ hΔ σ0sq hσ).covData Ac
      hAinj hWf rfl n) hc₁ fun i => ⟨(hspn _ (hUn hu) _ hη i).1, (hspn _ (hUn hu) _ hη i).2⟩
    have e1 : (P.noisyCov K x Δ hΔ σ0sq hσ).covData.klM n u η =
        klPart (l2Mat ((P.noisyRepM K x Δ hΔ σ0sq hσ).ν n) ((P.noisyRepM K x Δ hΔ σ0sq hσ).φ n)
          ((P.noisyRepM K x Δ hΔ σ0sq hσ).r n u η)) :=
      (P.noisyCov K x Δ hΔ σ0sq hσ).covData.klM_eq_klPart_l2Mat hWf rfl n u _
    have e2 : (contrCov (P.noisyCov K x Δ hΔ σ0sq hσ).covData Ac hAinj).klM n u η =
        klPart (contrQ (P.noisyCov K x Δ hΔ σ0sq hσ).covData Ac hAinj (P.noisyBase K x Δ hΔ σ0sq hσ).W n *
          (l2Mat ((P.noisyRepM K x Δ hΔ σ0sq hσ).ν n) ((P.noisyRepM K x Δ hΔ σ0sq hσ).φ n)
            ((P.noisyRepM K x Δ hΔ σ0sq hσ).r n u η) :
            Matrix (Fin ((P.noisyCov K x Δ hΔ σ0sq hσ).K n)) (Fin ((P.noisyCov K x Δ hΔ σ0sq hσ).K n)) ℝ) *
          (contrQ (P.noisyCov K x Δ hΔ σ0sq hσ).covData Ac hAinj (P.noisyBase K x Δ hΔ σ0sq hσ).W n)ᵀ) := by
      rw [(contrCov (P.noisyCov K x Δ hΔ σ0sq hσ).covData Ac hAinj).klM_eq_klPart_l2Mat hWA rfl]
      exact congrArg klPart ((P.noisyRepM K x Δ hΔ σ0sq hσ).contr_l2Mat (hint n u _))
    rw [e2]
    have hfull' := hfull.trans_eq e1
    refine le_trans ?_ hcmp
    exact (le_of_eq (by ring)).trans (sub_le_sub_right hfull' _)
  -- `lem:remlfin` and the profile correction
  have hMm : ∀ n a, AEStronglyMeasurable ((P.noisyRepM K x Δ hΔ σ0sq hσ).M n a)
      ((P.noisyRepM K x Δ hΔ σ0sq hσ).ν n) := fun n a =>
    (((P.measurable_noisyEnv σ0sq n a).const_mul _).const_mul _).aestronglyMeasurable
  have hop := remlOpCond_of_l2 hWf rfl (P.noisyCov K x Δ hΔ σ0sq hσ).covData_isDeriv hL hR hMm
  have hM : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ a z, (P.noisyRepM K x Δ hΔ σ0sq hσ).M n a z ≤ ε := by
    intro ε hε
    have hCs : 0 ≤ P.nCs := zero_le_one.trans (le_max_right _ _)
    have hB : 0 < P.nCs * max 1 σ0sq⁻¹ + 1 := by positivity
    have hev : ∀ a, ∀ᶠ n in atTop, Δ n a < ε / (P.nCs * max 1 σ0sq⁻¹ + 1) := fun a =>
      (hΔ0 a).eventually (gt_mem_nhds (div_pos hε hB))
    filter_upwards [Filter.eventually_all.2 hev] with n hn a z
    show P.nCs * (Δ n a * P.noisyEnv σ0sq n a z) ≤ ε
    have h1 : P.noisyEnv σ0sq n a z ≤ max 1 σ0sq⁻¹ := P.noisyEnv_le σ0sq n a z
    have h2 : 0 ≤ P.noisyEnv σ0sq n a z := P.noisyEnv_nonneg hσ n a z
    have h3 : Δ n a * P.noisyEnv σ0sq n a z ≤ Δ n a * max 1 σ0sq⁻¹ :=
      mul_le_mul_of_nonneg_left h1 (hΔ n a).le
    have h4 : P.nCs * (Δ n a * max 1 σ0sq⁻¹) ≤ (P.nCs * max 1 σ0sq⁻¹ + 1) * Δ n a := by
      nlinarith [(hΔ n a).le, le_max_left (1 : ℝ) σ0sq⁻¹]
    have h5 : (P.nCs * max 1 σ0sq⁻¹ + 1) * Δ n a ≤ ε := by
      have := hn a
      rw [lt_div_iff₀ hB] at this
      linarith
    calc P.nCs * (Δ n a * P.noisyEnv σ0sq n a z) ≤ P.nCs * (Δ n a * max 1 σ0sq⁻¹) :=
          mul_le_mul_of_nonneg_left h3 hCs
      _ ≤ ε := h4.trans h5
  have hdadm := Dm.dAdm_Dpr_ev_l2 hWf rfl hc₁ hspecF (P.noisyRepM_hE_H K x Δ hΔ σ0sq hσ hH)
    (P.noisyRepM_bddOn_H K x Δ hΔ σ0sq hσ hH) hM hball hUsub
  exact Dm.reml_conv_of_l2 hWA rfl hdv h2A (P.noisyU_convex Δ σ0sq hσ) hball hUball hhull hHv hHc hη₀ (singleton_subset_iff.2 hηs)
    hc₁ hspecA h4A h5A (P.noisyRepM_hW K x Δ hΔ σ0sq hσ hd) (P.noisyRepM_regEnvN K x Δ hΔ σ0sq hσ)
    (P.noisyRepM_bddOn_H K x Δ hΔ σ0sq hσ hH) (P.noisyRepM_hN1on K x Δ hΔ σ0sq hσ hH)
    (P.noisyRepM_hE_H K x Δ hΔ σ0sq hσ hH) (P.noisyRepM_hC1on_H K x Δ hΔ σ0sq hσ hJ hH)
    (P.noisyRepM_hNmixOn K x Δ hΔ σ0sq hσ hJ hH) (P.noisyRepM_regDer_H K x Δ hΔ σ0sq hσ hH) hklA hop hEig (mem_singleton _)
    (fun A hA => hmc.2 A hA) hdadm


/-- **`cor:reml` with measurement error, nuisance maximised jointly over `H`, `ass:identeps` at `η₀` only**: as
`noisy_reml_joint`, with the KL lower bound on `Uₙ × H` replaced by the paper's `ass:identeps` at `η₀` (the bound on
`Uₙ × H` is derived by `klM_lower_of_l2`). -/
theorem noisy_reml_joint_eta0 [Nontrivial E] {H : Set (P2Vec r)} (hJ : P.JointC2) (hHc : IsCompact H)
    (hHv : Convex ℝ H) (hη₀ : P.η0 ∈ H) (hH : H ⊆ P.H') (hU : P.U ∈ 𝓝 P.θ0) (hd : 1 ≤ d) {D : Set E} (hD : Bornology.IsBounded D)
    (hxD : ∀ n j, x n j ∈ D) (hK : ∀ᶠ n in atTop, 1 ≤ K n)
    (hΔ0 : ∀ a, Tendsto (fun n => Δ n a) atTop (𝓝 0))
    (hnJ : ∃ Cn : ℝ, ∀ᶠ n in atTop, ∀ j : Fin q, Δ n (Fin.castSucc j) ^ 2 * P.Jε K n j ≤ Cn)
    (hnE : ∃ Cn : ℝ, ∀ᶠ n in atTop, Δ n (Fin.last q) ^ 2 * (K n : ℝ) ≤ Cn)
    {U : ℕ → Set (Fin (q + 1) → ℝ)}
    (hUball : ∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : Fin (q + 1) → ℝ) T ⊆ U n)
    (hhull : ∀ᶠ n in atTop, cubeHull (U n) ⊆ P.noisyU Δ σ0sq n)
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
  have hL := P.noisyRepM_localM K x Δ hΔ σ0sq hσ (P.noisy_localM K x Δ hΔ σ0sq hσ hU hD hxD hK hΔ0 hnJ hnE)
  have hball : ∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : Fin (q + 1) → ℝ) T ⊆ P.noisyU Δ σ0sq n := fun T =>
    (hUball T).and hhull |>.mono fun n hn => hn.1.trans ((subset_cubeHull _).trans hn.2)
  have hUsub : ∀ᶠ n in atTop, U n ⊆ P.noisyU Δ σ0sq n := hhull.mono fun n hn => (subset_cubeHull _).trans hn
  have hc₁ : 0 < min (Real.exp (-P.Kr)) (Real.exp (-1)) := lt_min (Real.exp_pos _) (Real.exp_pos _)
  have hint : ∀ n u η, (P.noisyRepM K x Δ hΔ σ0sq hσ).IntSymb n ((P.noisyRepM K x Δ hΔ σ0sq hσ).r n u η) :=
    fun n u η => P2CovData.l2Rep_intSymb (C := P.noisyCov K x Δ hΔ σ0sq hσ) (P.noisyBase K x Δ hΔ σ0sq hσ) (P.noisyDr Δ σ0sq) (P.noisyD2r Δ σ0sq)
      (fun n a z => P.nCs * (Δ n a * P.noisyEnv σ0sq n a z)) n u η
  have hWf := P.noisyRepM_whitens K x Δ hΔ σ0sq hσ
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
  have hR : (P.noisyRepM K x Δ hΔ σ0sq hσ).Reg := P2CovData.l2Rep_Reg (P.noisyBase K x Δ hΔ σ0sq hσ) (P.noisyDr Δ σ0sq) (P.noisyD2r Δ σ0sq) _
    (P.noisy_Dr0 K x Δ hΔ σ0sq hσ) hFm hdm
    (fun n a => ((P.measurable_noisyEnv σ0sq n a).const_mul _).const_mul _)
    (fun n a => ⟨P.nCs * (Δ n a * max 1 σ0sq⁻¹), fun z => by
      have hCs : 0 ≤ P.nCs := zero_le_one.trans (le_max_right _ _)
      show |P.nCs * (Δ n a * P.noisyEnv σ0sq n a z)| ≤ _
      rw [abs_of_nonneg (mul_nonneg hCs (mul_nonneg (hΔ n a).le (P.noisyEnv_nonneg hσ n a z)))]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (P.noisyEnv_le σ0sq n a z) (hΔ n a).le) hCs⟩)
  have hAinj : ∀ n, Function.Injective (Ac n).mulVec := fun n => contrasts_injective (X n) (hX n) (Ac n) (hspan n) (hk n)
  have hWA : (P.noisyRepA K x Δ hΔ σ0sq hσ X hX Ac hspan hk).WhitensCov
      (contrCov (P.noisyCov K x Δ hΔ σ0sq hσ).covData Ac hAinj).Sig
      (contrW (P.noisyCov K x Δ hΔ σ0sq hσ).covData Ac hAinj) :=
    L2Rep.whitens_contr (P.noisyCov K x Δ hΔ σ0sq hσ).covData Ac hAinj hWf rfl hint
  have hdv : (contrCov (P.noisyCov K x Δ hΔ σ0sq hσ).covData Ac hAinj).IsDeriv :=
    contrCov_isDeriv _ Ac hAinj (P.noisyCov K x Δ hΔ σ0sq hσ).covData_isDeriv
  have h2A : (P.noisyRepA K x Δ hΔ σ0sq hσ X hX Ac hspan hk).HF2
      {(P.noisyRepA K x Δ hΔ σ0sq hσ X hX Ac hspan hk).η₀} :=
    (P.noisyRepM K x Δ hΔ σ0sq hσ).hF2_contr hL.1 hL.2.2 (hR.2.2.mono fun n hn a => (hn a).1)
      (fun n a u => (P.measurable_noisyDr Δ σ0sq n a u _).aestronglyMeasurable)
  have h4A : (P.noisyRepA K x Δ hΔ σ0sq hσ X hX Ac hspan hk).HF4 :=
    (P.noisyRepM K x Δ hΔ σ0sq hσ).hF4_contr hL.2.1 hR
  -- (F5): the Christoffel weight is bounded (as in `noisyRepM_hF5`)
  obtain ⟨C₀, h5⟩ := P.noisyRepM_hF5 K x Δ hΔ σ0sq hσ hd hD hxD
  have hchr : ∃ Cv : ℝ, ∀ᶠ n in atTop, ∀ z, chrW ((P.noisyRepM K x Δ hΔ σ0sq hσ).φ n) z ≤ Cv := by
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
  have h5A : (P.noisyRepA K x Δ hΔ σ0sq hσ X hX Ac hspan hk).HF5 C₀ d :=
    (P.noisyRepM K x Δ hΔ σ0sq hσ).hF5_contr h5 (fun n => measurable_radius _) hchr
  -- (F1) for the full and the contrast data
  have hspecF := P.noisyRepM_specOn_H K x Δ hΔ σ0sq hσ hH
  have hspecA := (P.noisyRepM K x Δ hΔ σ0sq hσ).specOn_contr
    (Q := contrQ (P.noisyCov K x Δ hΔ σ0sq hσ).covData Ac hAinj (P.noisyBase K x Δ hΔ σ0sq hσ).W)
    (hQ := contrQ_mul_transpose_l2 (P.noisyCov K x Δ hΔ σ0sq hσ).covData Ac hAinj hWf rfl) hint hspecF
  -- the KL lower bound of the full data on `Uₙ × H` from `ass:identeps` at `η₀` (`klM_lower_of_l2`)
  obtain ⟨Dh, hDh⟩ := (hHc.isBounded.sub (Bornology.isBounded_singleton (x := P.η0))).subset_closedBall 0
  have hDη : ∀ e ∈ H, ‖e - (P.noisyRepM K x Δ hΔ σ0sq hσ).η₀‖ ≤ Dh := fun e he => by
    have h1 := hDh (Set.sub_mem_sub he (Set.mem_singleton P.η0))
    show ‖e - P.η0‖ ≤ Dh
    simpa using h1
  have hkl := klM_lower_of_l2 hWf rfl hUsub hHv hη₀ hDη hc₁ hspecF hkl h5 (P.noisyRepM_hW K x Δ hΔ σ0sq hσ hd)
    (P.noisyRepM_regEnvN K x Δ hΔ σ0sq hσ) (P.noisyRepM_bddOn_H K x Δ hΔ σ0sq hσ hH)
    (P.noisyRepM_hN1on K x Δ hΔ σ0sq hσ hH)
  -- the KL lower bound of the contrast data (`klPart_compress_ge`)
  have hklA : ∃ c C₀ : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u ∈ U n, ∀ η ∈ H,
      c * ‖u‖ ^ 2 - C₀ ≤ (contrCov (P.noisyCov K x Δ hΔ σ0sq hσ).covData Ac hAinj).klM n u η := by
    obtain ⟨ck, Ck, hck, hKev⟩ := hkl
    refine ⟨ck, Ck + r₀ * ((min (min (Real.exp (-P.Kr)) (Real.exp (-1))) 1)⁻¹ +
      max (max (Real.exp P.Kr) (Real.exp 1)) 1), hck, ?_⟩
    filter_upwards [hKev, hspecF, hUsub] with n hKn hspn hUn u hu η hη
    have hfull := hKn u hu η hη
    have hS0 := l2Mat_isHermitian (ν := (P.noisyRepM K x Δ hΔ σ0sq hσ).ν n) ((P.noisyRepM K x Δ hΔ σ0sq hσ).φ n)
      ((P.noisyRepM K x Δ hΔ σ0sq hσ).r n u η)
    have hcmp := klPart_compress_ge (hk n) hS0 (contrQ_mul_transpose_l2 (P.noisyCov K x Δ hΔ σ0sq hσ).covData Ac
      hAinj hWf rfl n) hc₁ fun i => ⟨(hspn _ (hUn hu) _ hη i).1, (hspn _ (hUn hu) _ hη i).2⟩
    have e1 : (P.noisyCov K x Δ hΔ σ0sq hσ).covData.klM n u η =
        klPart (l2Mat ((P.noisyRepM K x Δ hΔ σ0sq hσ).ν n) ((P.noisyRepM K x Δ hΔ σ0sq hσ).φ n)
          ((P.noisyRepM K x Δ hΔ σ0sq hσ).r n u η)) :=
      (P.noisyCov K x Δ hΔ σ0sq hσ).covData.klM_eq_klPart_l2Mat hWf rfl n u _
    have e2 : (contrCov (P.noisyCov K x Δ hΔ σ0sq hσ).covData Ac hAinj).klM n u η =
        klPart (contrQ (P.noisyCov K x Δ hΔ σ0sq hσ).covData Ac hAinj (P.noisyBase K x Δ hΔ σ0sq hσ).W n *
          (l2Mat ((P.noisyRepM K x Δ hΔ σ0sq hσ).ν n) ((P.noisyRepM K x Δ hΔ σ0sq hσ).φ n)
            ((P.noisyRepM K x Δ hΔ σ0sq hσ).r n u η) :
            Matrix (Fin ((P.noisyCov K x Δ hΔ σ0sq hσ).K n)) (Fin ((P.noisyCov K x Δ hΔ σ0sq hσ).K n)) ℝ) *
          (contrQ (P.noisyCov K x Δ hΔ σ0sq hσ).covData Ac hAinj (P.noisyBase K x Δ hΔ σ0sq hσ).W n)ᵀ) := by
      rw [(contrCov (P.noisyCov K x Δ hΔ σ0sq hσ).covData Ac hAinj).klM_eq_klPart_l2Mat hWA rfl]
      exact congrArg klPart ((P.noisyRepM K x Δ hΔ σ0sq hσ).contr_l2Mat (hint n u _))
    rw [e2]
    have hfull' := hfull.trans_eq e1
    refine le_trans ?_ hcmp
    exact (le_of_eq (by ring)).trans (sub_le_sub_right hfull' _)
  -- `lem:remlfin` and the profile correction
  have hMm : ∀ n a, AEStronglyMeasurable ((P.noisyRepM K x Δ hΔ σ0sq hσ).M n a)
      ((P.noisyRepM K x Δ hΔ σ0sq hσ).ν n) := fun n a =>
    (((P.measurable_noisyEnv σ0sq n a).const_mul _).const_mul _).aestronglyMeasurable
  have hop := remlOpCond_of_l2 hWf rfl (P.noisyCov K x Δ hΔ σ0sq hσ).covData_isDeriv hL hR hMm
  have hM : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ a z, (P.noisyRepM K x Δ hΔ σ0sq hσ).M n a z ≤ ε := by
    intro ε hε
    have hCs : 0 ≤ P.nCs := zero_le_one.trans (le_max_right _ _)
    have hB : 0 < P.nCs * max 1 σ0sq⁻¹ + 1 := by positivity
    have hev : ∀ a, ∀ᶠ n in atTop, Δ n a < ε / (P.nCs * max 1 σ0sq⁻¹ + 1) := fun a =>
      (hΔ0 a).eventually (gt_mem_nhds (div_pos hε hB))
    filter_upwards [Filter.eventually_all.2 hev] with n hn a z
    show P.nCs * (Δ n a * P.noisyEnv σ0sq n a z) ≤ ε
    have h1 : P.noisyEnv σ0sq n a z ≤ max 1 σ0sq⁻¹ := P.noisyEnv_le σ0sq n a z
    have h2 : 0 ≤ P.noisyEnv σ0sq n a z := P.noisyEnv_nonneg hσ n a z
    have h3 : Δ n a * P.noisyEnv σ0sq n a z ≤ Δ n a * max 1 σ0sq⁻¹ :=
      mul_le_mul_of_nonneg_left h1 (hΔ n a).le
    have h4 : P.nCs * (Δ n a * max 1 σ0sq⁻¹) ≤ (P.nCs * max 1 σ0sq⁻¹ + 1) * Δ n a := by
      nlinarith [(hΔ n a).le, le_max_left (1 : ℝ) σ0sq⁻¹]
    have h5 : (P.nCs * max 1 σ0sq⁻¹ + 1) * Δ n a ≤ ε := by
      have := hn a
      rw [lt_div_iff₀ hB] at this
      linarith
    calc P.nCs * (Δ n a * P.noisyEnv σ0sq n a z) ≤ P.nCs * (Δ n a * max 1 σ0sq⁻¹) :=
          mul_le_mul_of_nonneg_left h3 hCs
      _ ≤ ε := h4.trans h5
  have hdadm := Dm.dAdm_Dpr_ev_l2 hWf rfl hc₁ hspecF (P.noisyRepM_hE_H K x Δ hΔ σ0sq hσ hH)
    (P.noisyRepM_bddOn_H K x Δ hΔ σ0sq hσ hH) hM hball hUsub
  exact Dm.reml_conv_of_l2 hWA rfl hdv h2A (P.noisyU_convex Δ σ0sq hσ) hball hUball hhull hHv hHc hη₀ subset_rfl
    hc₁ hspecA h4A h5A (P.noisyRepM_hW K x Δ hΔ σ0sq hσ hd) (P.noisyRepM_regEnvN K x Δ hΔ σ0sq hσ)
    (P.noisyRepM_bddOn_H K x Δ hΔ σ0sq hσ hH) (P.noisyRepM_hN1on K x Δ hΔ σ0sq hσ hH)
    (P.noisyRepM_hE_H K x Δ hΔ σ0sq hσ hH) (P.noisyRepM_hC1on_H K x Δ hΔ σ0sq hσ hJ hH)
    (P.noisyRepM_hNmixOn K x Δ hΔ σ0sq hσ hJ hH) (P.noisyRepM_regDer_H K x Δ hΔ σ0sq hσ hH) hklA hop hEig hη₀
    (AsymptoticStats.Contig.refl _) hdadm


section PaperStar

open Metric

include hσ in
/-- **`cor:reml` with measurement error (`thm:part2`(b), `ass:identeps`), nuisance fixed at `η* ≠ η₀` (`H₁ = {η*}`), from the
paper's conditions, on every design whose information is as large as the model allows** (`JetInfoLower`) (`H ⊆ H'` compact convex with `η₀ ∈ H`; `hJ`: `ass:score`(a), `log f` jointly `C²`): the hypotheses of `noisy_mle_fixed_paper'` (natural norming `Δₙ = diag(Iₙ)^{-1/2}` of the truth, the
parameter set `Θ × σ₀²[e^{-1/2},e^{1/2}]` in local coordinates, `ass:identeps` at `η₀` only) and regressors/contrasts:
every REML and every profile maximiser over `noisyLocSet Θ × {η*}`, `η* ∈ H`, satisfies
`Δₙ⁻¹(ϑ̂^ε - ϑ^ε₀) = Γₙ⁻¹Zₙ(y - Xξ) + o_P(1)` under every `P_ξ`. -/
theorem noisy_reml_fixed_star_paper_51u {H : Set (P2Vec r)} (hJ : P.JointC2) (hHc : IsCompact H)
    (hHv : Convex ℝ H) (hη₀ : P.η0 ∈ H) (hH : H ⊆ P.H') {ηs : P2Vec r} (hηs : ηs ∈ H) (hU : P.U ∈ 𝓝 P.θ0) (hd : 1 ≤ d) (hγd : ∀ j, 2 * P.γ j ≤ d)
    {D : Set E} (hK : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop) (hjet : P.JetInfoLower K x σ0sq)
    (hjetη : ∀ η (hη : η ∈ P.H'), (P.rebase hη).JetInfoLower K x σ0sq)
    (hD : Bornology.IsBounded D) (hxD : ∀ n j, x n j ∈ D)
    {Θ : Set (Fin q → ℝ)} (hΘ : Θ ∈ 𝓝 P.θ0)
    (hΘU : ∃ ε > 0, ∀ θ ∈ Θ, ∀ θ' : Fin q → ℝ, ‖θ' - θ‖ < ε → θ' ∈ P.U)
    (hkl : ∃ c C₀ : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u ∈ P.noisyLocSet (P.natΔ K x σ0sq) σ0sq Θ n, c * ‖u‖ ^ 2 - C₀ ≤
      (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.klM n u P.η0)
    {r₀ : ℕ} {k : ℕ → ℕ} (X : ∀ n, Matrix (Fin (K n)) (Fin r₀) ℝ) (hX : ∀ n, Function.Injective (X n).mulVec)
    (Ac : ∀ n, Matrix (Fin (K n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = K n) :
    let Dm := meanDataOfSpan (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData X hX Ac hspan hk
    ∀ ξ : Fin r₀ → ℝ,
      ∀ G ∈ ({Dm.meanExt.LA, Dm.meanExt.Lpr} :
        Set (∀ n, (Fin (q + 1) → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin (K n)) → ℝ)),
      ∀ S : ∀ n, EuclideanSpace ℝ (Fin (K n)) → (Fin (q + 1) → ℝ) × P2Vec r,
        MaxSel G (fun n => Dm.meanExt.Pξ n ξ) (P.noisyLocSet (P.natΔ K x σ0sq) σ0sq Θ) {ηs} S →
        ConvP (fun n => Dm.meanExt.Pξ n ξ)
          (fun n ω => ‖(S n ω).1 - (Dm.C.toExper.Γ n Dm.C.toExper.η₀)⁻¹ *ᵥ
            Dm.C.toExper.Z n Dm.C.toExper.η₀ (Dm.meanExt.noise n ξ ω)‖) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  obtain ⟨hΔ0, hnJ, hnE⟩ := P.natΔ_V3 K x σ0sq hσ (P2Atoms.triv (q + 1) r K) hD hxD hK hγd
    (P.hinfo_of_jetInfoLower K x σ0sq hjet)
  have hEig := P.noisy_eigBdd_eta_IE K x σ0sq hσ hd hγd hK hjet hjetη hD hxD P.η0_mem
  exact P.noisy_reml_star K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ hJ hHc hHv hη₀ hH hηs hU hd hD hxD
    (hK.eventually_ge_atTop 1 |>.mono fun n hn => by exact_mod_cast hn) hΔ0 hnJ hnE
    (P.balls_noisyLocSet (P.natΔ K x σ0sq) σ0sq hσ hΔ0 hΘ) (P.cubeHull_noisyLocSet (P.natΔ K x σ0sq) σ0sq hσ hΔ0 hΘU)
    hkl hEig X hX Ac hspan hk

include hσ in
/-- **`cor:reml` with measurement error, limit law "whatever `ξ`"** (nuisance fixed at `η* ∈ H`): with the
hypotheses of `noisy_reml_fixed_star_paper_51u`, every REML / profile maximiser with a measurable `ϑ^ε`-component satisfies
`Δₙ⁻¹(ϑ̂^ε - ϑ^ε₀) ⇒ N(0,Γ⁻¹)` under every `P_ξ = N(Xξ, Σₙ(ϑ₀,η₀))`, along every subsequence with `Γ_{φk} → Γ` (`Γ ≻ 0` derived). -/
theorem noisy_reml_law_star_paper_51u {H : Set (P2Vec r)} (hJ : P.JointC2) (hHc : IsCompact H)
    (hHv : Convex ℝ H) (hη₀ : P.η0 ∈ H) (hH : H ⊆ P.H') {ηs : P2Vec r} (hηs : ηs ∈ H) (hU : P.U ∈ 𝓝 P.θ0) (hd : 1 ≤ d) (hγd : ∀ j, 2 * P.γ j ≤ d)
    {D : Set E} (hK : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop) (hjet : P.JetInfoLower K x σ0sq)
    (hjetη : ∀ η (hη : η ∈ P.H'), (P.rebase hη).JetInfoLower K x σ0sq)
    (hD : Bornology.IsBounded D) (hxD : ∀ n j, x n j ∈ D)
    {Θ : Set (Fin q → ℝ)} (hΘ : Θ ∈ 𝓝 P.θ0)
    (hΘU : ∃ ε > 0, ∀ θ ∈ Θ, ∀ θ' : Fin q → ℝ, ‖θ' - θ‖ < ε → θ' ∈ P.U)
    (hkl : ∃ c C₀ : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u ∈ P.noisyLocSet (P.natΔ K x σ0sq) σ0sq Θ n, c * ‖u‖ ^ 2 - C₀ ≤
      (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.klM n u P.η0)
    {r₀ : ℕ} {k : ℕ → ℕ} (X : ∀ n, Matrix (Fin (K n)) (Fin r₀) ℝ) (hX : ∀ n, Function.Injective (X n).mulVec)
    (Ac : ∀ n, Matrix (Fin (K n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = K n) :
    let Dm := meanDataOfSpan (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData X hX Ac hspan hk
    ∀ ξ : Fin r₀ → ℝ,
      ∀ G ∈ ({Dm.meanExt.LA, Dm.meanExt.Lpr} :
        Set (∀ n, (Fin (q + 1) → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin (K n)) → ℝ)),
      ∀ S : ∀ n, EuclideanSpace ℝ (Fin ((P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).K n)) →
          (Fin (q + 1) → ℝ) × P2Vec r,
        MaxSel G (fun n => Dm.meanExt.Pξ n ξ) (P.noisyLocSet (P.natΔ K x σ0sq) σ0sq Θ) {ηs} S →
        (∀ n, Measurable fun ω => (S n ω).1) →
        ∀ (φ : ℕ → ℕ) (Γ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ), StrictMono φ →
          Tendsto (fun k => Dm.C.toExper.Γ (φ k) Dm.C.toExper.η₀) atTop (𝓝 Γ) →
          TendstoInDistribution (fun k ω => WithLp.toLp 2 ((S (φ k) ω).1)) atTop id
            (fun k => Dm.Pξ (φ k) ξ) (ProbabilityTheory.multivariateGaussian 0 Γ⁻¹) := by
  intro Dm ξ G hG S hS hSm
  have hexp := noisy_reml_fixed_star_paper_51u P K x σ0sq hσ hJ hHc hHv hη₀ hH hηs hU hd hγd hK hjet hjetη hD hxD
    hΘ hΘU hkl X hX Ac hspan hk ξ G hG S hS
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  obtain ⟨hΔ0, hnJ, hnE⟩ := P.natΔ_V3 K x σ0sq hσ (P2Atoms.triv (q + 1) r K) hD hxD hK hγd
    (P.hinfo_of_jetInfoLower K x σ0sq hjet)
  have hEig := P.noisy_eigBdd_eta_IE K x σ0sq hσ hd hγd hK hjet hjetη hD hxD P.η0_mem
  exact MeanData.law_of_expand_51t Dm (fun T hT => P.noisy_attainsAt_eta K x (P.natΔ K x σ0sq)
    (P.natΔ_pos K x σ0sq) σ0sq hσ hU hD hxD (hK.eventually_ge_atTop 1 |>.mono fun n hn => by exact_mod_cast hn)
    hΔ0 hnJ hnE P.η0_mem hT) hEig ξ hexp hSm

include hσ in
/-- **`cor:reml` with measurement error (`thm:part2`(b), `ass:identeps`), nuisance maximised jointly over `H`, `ass:identeps` at `η₀` only, from the
paper's conditions, on every design whose information is as large as the model allows** (`JetInfoLower`) (`H ⊆ H'` compact convex with `η₀ ∈ H`; `hJ`: `ass:score`(a), `log f` jointly `C²`): the hypotheses of `noisy_mle_fixed_paper'` (natural norming `Δₙ = diag(Iₙ)^{-1/2}` of the truth, the
parameter set `Θ × σ₀²[e^{-1/2},e^{1/2}]` in local coordinates, `ass:identeps` at `η₀` only) and regressors/contrasts:
every REML and every profile maximiser over `noisyLocSet Θ × H` satisfies
`Δₙ⁻¹(ϑ̂^ε - ϑ^ε₀) = Γₙ⁻¹Zₙ(y - Xξ) + o_P(1)` under every `P_ξ`. -/
theorem noisy_reml_joint_eta0_paper_51u {H : Set (P2Vec r)} (hJ : P.JointC2) (hHc : IsCompact H)
    (hHv : Convex ℝ H) (hη₀ : P.η0 ∈ H) (hH : H ⊆ P.H') (hU : P.U ∈ 𝓝 P.θ0) (hd : 1 ≤ d) (hγd : ∀ j, 2 * P.γ j ≤ d)
    {D : Set E} (hK : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop) (hjet : P.JetInfoLower K x σ0sq)
    (hjetη : ∀ η (hη : η ∈ P.H'), (P.rebase hη).JetInfoLower K x σ0sq)
    (hD : Bornology.IsBounded D) (hxD : ∀ n j, x n j ∈ D)
    {Θ : Set (Fin q → ℝ)} (hΘ : Θ ∈ 𝓝 P.θ0)
    (hΘU : ∃ ε > 0, ∀ θ ∈ Θ, ∀ θ' : Fin q → ℝ, ‖θ' - θ‖ < ε → θ' ∈ P.U)
    (hkl : ∃ c C₀ : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u ∈ P.noisyLocSet (P.natΔ K x σ0sq) σ0sq Θ n, c * ‖u‖ ^ 2 - C₀ ≤
      (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.klM n u P.η0)
    {r₀ : ℕ} {k : ℕ → ℕ} (X : ∀ n, Matrix (Fin (K n)) (Fin r₀) ℝ) (hX : ∀ n, Function.Injective (X n).mulVec)
    (Ac : ∀ n, Matrix (Fin (K n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = K n) :
    let Dm := meanDataOfSpan (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData X hX Ac hspan hk
    ∀ ξ : Fin r₀ → ℝ,
      ∀ G ∈ ({Dm.meanExt.LA, Dm.meanExt.Lpr} :
        Set (∀ n, (Fin (q + 1) → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin (K n)) → ℝ)),
      ∀ S : ∀ n, EuclideanSpace ℝ (Fin (K n)) → (Fin (q + 1) → ℝ) × P2Vec r,
        MaxSel G (fun n => Dm.meanExt.Pξ n ξ) (P.noisyLocSet (P.natΔ K x σ0sq) σ0sq Θ) H S →
        ConvP (fun n => Dm.meanExt.Pξ n ξ)
          (fun n ω => ‖(S n ω).1 - (Dm.C.toExper.Γ n Dm.C.toExper.η₀)⁻¹ *ᵥ
            Dm.C.toExper.Z n Dm.C.toExper.η₀ (Dm.meanExt.noise n ξ ω)‖) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  obtain ⟨hΔ0, hnJ, hnE⟩ := P.natΔ_V3 K x σ0sq hσ (P2Atoms.triv (q + 1) r K) hD hxD hK hγd
    (P.hinfo_of_jetInfoLower K x σ0sq hjet)
  have hEig := P.noisy_eigBdd_eta_IE K x σ0sq hσ hd hγd hK hjet hjetη hD hxD P.η0_mem
  exact P.noisy_reml_joint_eta0 K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ hJ hHc hHv hη₀ hH hU hd hD hxD
    (hK.eventually_ge_atTop 1 |>.mono fun n hn => by exact_mod_cast hn) hΔ0 hnJ hnE
    (P.balls_noisyLocSet (P.natΔ K x σ0sq) σ0sq hσ hΔ0 hΘ) (P.cubeHull_noisyLocSet (P.natΔ K x σ0sq) σ0sq hσ hΔ0 hΘU)
    hkl hEig X hX Ac hspan hk

include hσ in
/-- **`cor:reml` with measurement error, limit law "whatever `ξ`"** (nuisance maximised jointly over `H`, `ass:identeps` at `η₀`): with the
hypotheses of `noisy_reml_joint_eta0_paper_51u`, every REML / profile maximiser with a measurable `ϑ^ε`-component satisfies
`Δₙ⁻¹(ϑ̂^ε - ϑ^ε₀) ⇒ N(0,Γ⁻¹)` under every `P_ξ = N(Xξ, Σₙ(ϑ₀,η₀))`, along every subsequence with `Γ_{φk} → Γ` (`Γ ≻ 0` derived). -/
theorem noisy_reml_law_joint_eta0_paper_51u {H : Set (P2Vec r)} (hJ : P.JointC2) (hHc : IsCompact H)
    (hHv : Convex ℝ H) (hη₀ : P.η0 ∈ H) (hH : H ⊆ P.H') (hU : P.U ∈ 𝓝 P.θ0) (hd : 1 ≤ d) (hγd : ∀ j, 2 * P.γ j ≤ d)
    {D : Set E} (hK : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop) (hjet : P.JetInfoLower K x σ0sq)
    (hjetη : ∀ η (hη : η ∈ P.H'), (P.rebase hη).JetInfoLower K x σ0sq)
    (hD : Bornology.IsBounded D) (hxD : ∀ n j, x n j ∈ D)
    {Θ : Set (Fin q → ℝ)} (hΘ : Θ ∈ 𝓝 P.θ0)
    (hΘU : ∃ ε > 0, ∀ θ ∈ Θ, ∀ θ' : Fin q → ℝ, ‖θ' - θ‖ < ε → θ' ∈ P.U)
    (hkl : ∃ c C₀ : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u ∈ P.noisyLocSet (P.natΔ K x σ0sq) σ0sq Θ n, c * ‖u‖ ^ 2 - C₀ ≤
      (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.klM n u P.η0)
    {r₀ : ℕ} {k : ℕ → ℕ} (X : ∀ n, Matrix (Fin (K n)) (Fin r₀) ℝ) (hX : ∀ n, Function.Injective (X n).mulVec)
    (Ac : ∀ n, Matrix (Fin (K n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = K n) :
    let Dm := meanDataOfSpan (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData X hX Ac hspan hk
    ∀ ξ : Fin r₀ → ℝ,
      ∀ G ∈ ({Dm.meanExt.LA, Dm.meanExt.Lpr} :
        Set (∀ n, (Fin (q + 1) → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin (K n)) → ℝ)),
      ∀ S : ∀ n, EuclideanSpace ℝ (Fin ((P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).K n)) →
          (Fin (q + 1) → ℝ) × P2Vec r,
        MaxSel G (fun n => Dm.meanExt.Pξ n ξ) (P.noisyLocSet (P.natΔ K x σ0sq) σ0sq Θ) H S →
        (∀ n, Measurable fun ω => (S n ω).1) →
        ∀ (φ : ℕ → ℕ) (Γ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ), StrictMono φ →
          Tendsto (fun k => Dm.C.toExper.Γ (φ k) Dm.C.toExper.η₀) atTop (𝓝 Γ) →
          TendstoInDistribution (fun k ω => WithLp.toLp 2 ((S (φ k) ω).1)) atTop id
            (fun k => Dm.Pξ (φ k) ξ) (ProbabilityTheory.multivariateGaussian 0 Γ⁻¹) := by
  intro Dm ξ G hG S hS hSm
  have hexp := noisy_reml_joint_eta0_paper_51u P K x σ0sq hσ hJ hHc hHv hη₀ hH hU hd hγd hK hjet hjetη hD hxD
    hΘ hΘU hkl X hX Ac hspan hk ξ G hG S hS
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  obtain ⟨hΔ0, hnJ, hnE⟩ := P.natΔ_V3 K x σ0sq hσ (P2Atoms.triv (q + 1) r K) hD hxD hK hγd
    (P.hinfo_of_jetInfoLower K x σ0sq hjet)
  have hEig := P.noisy_eigBdd_eta_IE K x σ0sq hσ hd hγd hK hjet hjetη hD hxD P.η0_mem
  exact MeanData.law_of_expand_51t Dm (fun T hT => P.noisy_attainsAt_eta K x (P.natΔ K x σ0sq)
    (P.natΔ_pos K x σ0sq) σ0sq hσ hU hD hxD (hK.eventually_ge_atTop 1 |>.mono fun n hn => by exact_mod_cast hn)
    hΔ0 hnJ hnE P.η0_mem hT) hEig ξ hexp hSm

end PaperStar

end P1ScoreFamily

end

end MLEJets.Bridge
