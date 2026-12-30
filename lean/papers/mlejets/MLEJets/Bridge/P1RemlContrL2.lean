import MLEJets.Bridge.P1MleDerived
import MLEJets.Bridge.P1RemlL2
import MLEJets.Bridge.L2RemlContr
import GaussianLean.Matrices.L2CosSinSymb

/-!
# Part 1, `L²` route: the contrast-data inputs of `cor:reml` derived by compression

For the Part 1 model of a jointly `C²` family and contrasts `Aₙ` (full column rank, codimension `r₀`), the three
maximum-likelihood inputs for the contrast data `Cᴬ = AᵀΣA` (`MeanData.ContrSigC1`, `ContrKL`, `ContrTailHS`) are
derived on the **compressed `L²` representation** `Rᴬ = (P.rep).contr Q` (`Q = (AᵀΣ₀A)^{-1/2}AᵀW`, `QQᵀ = I`),
which whitens `Cᴬ` by `(AᵀΣ₀A)^{1/2}` (`L2Rep.whitens_contr`):

* `P1CovData.l2Rep_intSymb`: `r_{u,η}φₐφ_b` integrable (side condition of the compression);
* (F1) `specOn_contr`, (F2) at `η₀` `hF2_contr`, (F4) `hF4_contr`, (F5) `hF5_contr` (with `Π ≤ C₀` from the density
  bound, `chrW_le_of_dens`); (N), (E), `HW`, joint `C¹`, `RegDer`, `RegEnv`, bounded symbols: literally those of
  `P.rep` (they do not involve `φ`);
* `contrSigC1_model`: `sigC1Within_of_l2`, `der_small_l2`, `res_of_der` on `Rᴬ` (as `sigC1Hyp_model`);
* `contrTailHS_model`: `lkTailHS_l2` on `Rᴬ` (as `lkTailHS_model`);
* `contrKL_model`: (K) at `η₀` for `Cᴬ` from (K) for the full data (in `AllHyp`) by `klPart_compress_ge`, then
  `klM_lower_of_l2` on `Rᴬ` (as in `p3Reml_inputs_l2`).

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Set Real GaussianLean GaussianLean.Skeleton.LK GaussianLean.L2Compression Matrix
open MLEJets.DeriveSup MLEJets.DeriveRes MLEJets.HSAnalysis MLEJets.MeanE
open AsymptoticStats (MatC1On)
open GaussianLean.L2CosSin (integrable_symb_csBasis)
open scoped ENNReal

set_option linter.unusedSectionVars false

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ}

/-- **`IntSymb` for the Part 1 `L²(f₀dω)` representation**: `r_{u,η}φₐφ_b` is integrable, since
`r_{u,η}f₀ = F_{u,η} - f₀` is integrable (`integrable_symb_csBasis`). -/
theorem P1CovData.l2Rep_intSymb {C : P1CovData q N d} {Wh : C.Whitening}
    {DrE : ℕ → (Fin q → ℝ) → N → EuclideanSpace ℝ (Fin d) → ((Fin q → ℝ) →L[ℝ] ℝ)}
    {D2rE : ℕ → Fin q → (Fin q → ℝ) → N → EuclideanSpace ℝ (Fin d) → ((Fin q → ℝ) →L[ℝ] ℝ)}
    {Me : ℕ → Fin q → EuclideanSpace ℝ (Fin d) → ℝ} (n : ℕ) (u : Fin q → ℝ) (η : N) :
    (C.l2Rep Wh DrE D2rE Me).IntSymb n ((C.l2Rep Wh DrE D2rE Me).r n u η) := fun a b => by
  have hgm : AEStronglyMeasurable (fun ω => C.F n u η ω / C.f0 ω - 1) volume :=
    ((C.F_meas n u η).div C.f0_meas).aestronglyMeasurable.sub aestronglyMeasurable_const
  have hgw : Integrable (fun ω => (C.F n u η ω / C.f0 ω - 1) * C.f0 ω) volume := by
    have e : (fun ω => (C.F n u η ω / C.f0 ω - 1) * C.f0 ω) = fun ω => C.F n u η ω - C.f0 ω := by
      funext ω; field_simp [(C.f0_pos ω).ne']
    rw [e]; exact (C.F_int n u η).sub C.f0_int
  exact integrable_symb_csBasis (fun ω => (C.f0_pos ω).le) C.f0_meas hgm hgw _ _ a b

namespace P1ScoreFamily

section Model

variable [Nontrivial (EuclideanSpace ℝ (Fin d))] [FiniteDimensional ℝ N] (P : P1ScoreFamily q N d) {K : ℕ → ℕ}
  {x : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)} (hx : ∀ n, Function.Injective (x n))
  {Θ : Set (Fin q → ℝ)} {Dset : Set (EuclideanSpace ℝ (Fin d))}
  {O : Opq (fun n => EuclideanSpace ℝ (Fin (K n))) q N} {trE2 kl₁ kl₂ : ℕ → (Fin q → ℝ) → ℝ}
  {k : ℕ → ℕ} (A : ∀ n, Matrix (Fin (K n)) (Fin (k n)) ℝ) (hA : ∀ n, Function.Injective (A n).mulVec)

local notation "𝓜" => P1ScoreFamily.model P K x hx Θ Dset O trE2 kl₁ kl₂
/-- The full-data covariance data of the family's model. -/
noncomputable abbrev covF : CovData K q N :=
  (P.cov K x (P.Δn K x hx)).toCovData hx (fun _ _ _ _ => Real.exp_pos _) (P.DrE (P.Δn K x hx))

/-- The square-root whitening. -/
noncomputable abbrev whF : (P.cov K x (P.Δn K x hx)).Whitening := (P.cov K x (P.Δn K x hx)).sqrtWhitening hx

/-- The full-data `L²` representation (envelopes `C_*Δₐm_a`). -/
noncomputable abbrev repF := P.rep K x (P.Δn K x hx) (P.whF hx)

lemma rep_whitens : (P.repF hx).WhitensCov (P.covF hx).Sig (P.whF hx).W :=
  (P.cov K x (P.Δn K x hx)).l2Rep_whitens _ _ _

lemma contrQ_rep (n : ℕ) : contrQ (P.covF hx) A hA (P.whF hx).W n * (contrQ (P.covF hx) A hA (P.whF hx).W n)ᵀ = 1 :=
  contrQ_mul_transpose_l2 (P.covF hx) A hA (P.rep_whitens hx) rfl n

/-- The compressed representation of the contrast data. -/
noncomputable abbrev repA := (P.repF hx).contr (contrQ (P.covF hx) A hA (P.whF hx).W) (P.contrQ_rep hx A hA)

lemma repA_whitens : (P.repA hx A hA).WhitensCov (contrCov (P.covF hx) A hA).Sig (contrW (P.covF hx) A hA) :=
  L2Rep.whitens_contr (P.covF hx) A hA (P.rep_whitens hx) rfl fun n u η => P1CovData.l2Rep_intSymb n u η

lemma repA_HF5 (hD : Bornology.IsBounded Dset) (hxD : ∀ n j, x n j ∈ Dset) :
    ∃ C₀, (P.repA hx A hA).HF5 C₀ d := by
  obtain ⟨C₀, h5⟩ := l2Rep_HF5 (Wh := P.whF hx) (DrE := P.DrE (P.Δn K x hx)) (D2rE := P.D2rE (P.Δn K x hx))
    (P.hdens K x _ hD hx hxD) (envP1 (P.Δn K x hx) P.m P.Cs)
  obtain ⟨Cd, hCd0, hCd⟩ := P.hdens K x (P.Δn K x hx) hD hx hxD
  exact ⟨C₀, (P.repF hx).hF5_contr h5 (fun n => measurable_fst.norm)
    (Eventually.of_forall fun n p => P1CovData.chrW_le_of_dens (Wh := P.whF hx) hCd0 hCd n p)⟩

lemma rep_Reg : (P.repF hx).Reg :=
  l2Rep_Reg (Wh := P.whF hx) (D2rE := P.D2rE (P.Δn K x hx)) (Cs := P.Cs) (P.hdr _) P.measurable_m P.m_bd _

lemma repA_HF2 (hLoc : (P.repF hx).LocalM) : (P.repA hx A hA).HF2 {(P.repA hx A hA).η₀} :=
  (P.repF hx).hF2_contr hLoc.1 hLoc.2.2 ((P.rep_Reg hx).2.2.mono fun n hn a => (hn a).1)
    (fun n a u => ((P.hdr _ n a u P.η0).comp measurable_fst).aestronglyMeasurable)

lemma repA_HF4 (hLoc : (P.repF hx).LocalM) : (P.repA hx A hA).HF4 :=
  (P.repF hx).hF4_contr hLoc.2.1 (P.rep_Reg hx)

/-- **`ContrSigC1` for the Part 1 model of a jointly `C²` family** (see the module docstring). -/
theorem contrSigC1_model (hJ : P.JointC2) (hD : Bornology.IsBounded Dset) (hxD : ∀ n j, x n j ∈ Dset)
    (hK : ∀ n, 1 ≤ K n) (hU : P.U ∈ 𝓝 P.θ0) (hKt : Tendsto K atTop atTop) (hγd : ∀ a, 2 * P.γ a ≤ d)
    (hinfo : InfoAss (𝓜)) : MeanData.ContrSigC1 (𝓜).E (𝓜).R (contrCov (P.covF hx) A hA) := by
  obtain ⟨hLoc, -⟩ := P.rep_localM hx hD hxD hK hU hKt hγd hinfo
  intro U 𝒰 H H₁ hAll r L hL
  obtain ⟨hP, hF1, -, -, -, -, hE, hN, -, -, hB⟩ := hAll
  obtain ⟨h𝒰c, hball, -, -, hcpt, hconv, hη₀, -, -, -, -⟩ := hP
  obtain ⟨c₁, C₁, hc₁, hF1ev⟩ := hF1
  obtain ⟨Cn, hNev⟩ := hN
  have hHH' : H ⊆ P.H' := fun η hη => hB η hη
  have h𝒰' : ∀ᶠ n in atTop, ∀ u ∈ 𝒰 n, u ∈ P.locSet (P.Δn K x hx) P.U n :=
    hNev.mono fun n hn u hu => (hn u hu _ hη₀).1
  set Wh := (P.cov K x (P.Δn K x hx)).sqrtWhitening hx
  have hW := P.repA_whitens hx A hA
  have hdv : (contrCov (P.covF hx) A hA).IsDeriv := contrCov_isDeriv _ A hA
    (P1CovData.isDeriv_toCovData hx _ _ (fun n u η ω => (P.hC2 K x _ n u η ω).1)
      (fun n η a => P.hdr _ n a 0 η) (P.hdom K x _))
  have hspec0 : (P.repF hx).SpecOn 𝒰 H c₁ C₁ := hF1ev
  have hspec : (P.repA hx A hA).SpecOn 𝒰 H c₁ C₁ :=
    (P.repF hx).specOn_contr (fun n u η => P1CovData.l2Rep_intSymb n u η) hspec0
  have hE' : (P.repA hx A hA).HE 𝒰 H := hE.mono fun n hn u hu η hη y => hn u hu η hη y.1
  obtain ⟨C₀, h5⟩ := P.repA_HF5 hx A hA hD hxD
  have hw : (P.repA hx A hA).HW (wN P.γ') := (l2Rep_HW (C := P.cov K x (P.Δn K x hx)) (Wh := P.whF hx) (DrE := P.DrE (P.Δn K x hx)) (D2rE := P.D2rE (P.Δn K x hx)) P.γ'_gt (envP1 (P.Δn K x hx) P.m P.Cs) : (P.repF hx).HW (wN P.γ'))
  have hC1 : (P.repA hx A hA).HC1on 𝒰 H := P.rep_HC1on K x _ Wh h𝒰' hHH' hJ
  have hbdd : (P.repA hx A hA).BddOn 𝒰 H := P.rep_BddOn K x _ Wh h𝒰' hHH'
  obtain ⟨S', S0', hS⟩ := sigC1Within_of_l2 hW hball hC1 hbdd L hL.convex
  have hder' := der_small_l2 hW rfl hdv (P.repA_HF2 hx A hA hLoc) h𝒰c hball hconv hcpt hη₀ hc₁ hspec
    (P.repA_HF4 hx A hA hLoc) h5 hw
    (P.rep_RegEnv K x _ Wh) hbdd (P.rep_HN1on K x _ Wh h𝒰' hHH') hE'
    (P.rep_HNmixOn K x _ Wh h𝒰' hHH' hJ (P.Δn_nonneg hx)) (P.rep_RegDer K x _ Wh h𝒰' hHH') hL hS
  have hreg' : ∀ T : ℝ, ∀ᶠ n in atTop, MatC1On (kT T (parSet L (contrCov (P.covF hx) A hA).η₀ H))
      (fun w => ((contrCov (P.covF hx) A hA).comp (fun p => L p + (contrCov (P.covF hx) A hA).η₀) 0).resMat n w.1 w.2)
      (resM' ((contrCov (P.covF hx) A hA).comp (fun p => L p + (contrCov (P.covF hx) A hA).η₀) 0) S' S0' n)
      (fun w => ((contrCov (P.covF hx) A hA).comp (fun p => L p + (contrCov (P.covF hx) A hA).η₀) 0).resConst n w.1 w.2)
      (resC' ((contrCov (P.covF hx) A hA).comp (fun p => L p + (contrCov (P.covF hx) A hA).η₀) 0) S' S0' n) := fun T =>
    (hS T).mono fun n hn => Res.matC1On_resMat hn.1 hn.2.1 hn.2.2.1 hn.2.2.2.1 hn.2.2.2.2.1 hn.2.2.2.2.2
  exact ⟨S', S0', hS, ⟨res_of_der _ (stdBasis q r) hL.convex hreg' hder', hder'⟩⟩

/-- **`ContrTailHS` for the Part 1 model of a jointly `C²` family** (`lkTailHS_l2` on the compression). -/
theorem contrTailHS_model (hJ : P.JointC2) (hD : Bornology.IsBounded Dset) (hxD : ∀ n j, x n j ∈ Dset)
    (hK : ∀ n, 1 ≤ K n) (hU : P.U ∈ 𝓝 P.θ0) (hKt : Tendsto K atTop atTop) (hγd : ∀ a, 2 * P.γ a ≤ d)
    (hinfo : InfoAss (𝓜)) [MeasurableSpace N] [BorelSpace N] : MeanData.ContrTailHS (𝓜).E (𝓜).R (contrCov (P.covF hx) A hA) := by
  obtain ⟨hLoc, -⟩ := P.rep_localM hx hD hxD hK hU hKt hγd hinfo
  intro U 𝒰 H H₁ hAll
  obtain ⟨hP, hF1, -, -, -, -, hE, hN, -, -, hB⟩ := hAll
  obtain ⟨h𝒰c, hball, -, hcube, hcpt, hconv, hη₀, -, hsub, -, -⟩ := hP
  obtain ⟨c₁, C₁, hc₁, hF1ev⟩ := hF1
  obtain ⟨Cn, hNev⟩ := hN
  have hHH' : H ⊆ P.H' := fun η hη => hB η hη
  have h𝒰' : ∀ᶠ n in atTop, ∀ u ∈ 𝒰 n, u ∈ P.locSet (P.Δn K x hx) P.U n :=
    hNev.mono fun n hn u hu => (hn u hu _ hη₀).1
  set Wh := (P.cov K x (P.Δn K x hx)).sqrtWhitening hx
  have hspec0 : (P.repF hx).SpecOn 𝒰 H c₁ C₁ := hF1ev
  have hspec : (P.repA hx A hA).SpecOn 𝒰 H c₁ C₁ :=
    (P.repF hx).specOn_contr (fun n u η => P1CovData.l2Rep_intSymb n u η) hspec0
  have hE' : (P.repA hx A hA).HE 𝒰 H := hE.mono fun n hn u hu η hη y => hn u hu η hη y.1
  obtain ⟨C₀, h5⟩ := P.repA_HF5 hx A hA hD hxD
  have hw : (P.repA hx A hA).HW (wN P.γ') := (l2Rep_HW (C := P.cov K x (P.Δn K x hx)) (Wh := P.whF hx) (DrE := P.DrE (P.Δn K x hx)) (D2rE := P.D2rE (P.Δn K x hx)) P.γ'_gt (envP1 (P.Δn K x hx) P.m P.Cs) : (P.repF hx).HW (wN P.γ'))
  exact lkTailHS_l2 (P.repA_whitens hx A hA) rfl h𝒰c hball hcube hcpt hconv hη₀ hsub hc₁ hspec
    (P.repA_HF4 hx A hA hLoc) h5 hw
    (P.rep_RegEnv K x _ Wh) (P.rep_BddOn K x _ Wh h𝒰' hHH') (P.rep_HN1on K x _ Wh h𝒰' hHH') hE'
    (P.rep_HC1on K x _ Wh h𝒰' hHH' hJ)

/-- **`ContrKL` for the Part 1 model of a family** (`kl₂ = 𝒦ₙ(·,η₀)`): (K) at `η₀` for `Cᴬ` from (K) of `AllHyp` by
`klPart_compress_ge` (`𝒦ᴬ ≥ 𝒦 - r₀((min c₁ 1)⁻¹ + max C₁ 1)`), then `klM_lower_of_l2` on the compression. -/
theorem contrKL_model (hD : Bornology.IsBounded Dset) (hxD : ∀ n j, x n j ∈ Dset) {r₀ : ℕ}
    (hk : ∀ n, k n + r₀ = K n) :
    MeanData.ContrKL (P.model K x hx Θ Dset O trE2 kl₁ (P.klM' K x hx)).E
      (P.model K x hx Θ Dset O trE2 kl₁ (P.klM' K x hx)).R (contrCov (P.covF hx) A hA) := by
  intro U 𝒰 H H₁ hA'
  obtain ⟨hP, hF1, -, -, -, -, -, hNs, -, hK, hB⟩ := hA'
  obtain ⟨-, -, -, hcube, -, hHc, h0H, -, -, -, -⟩ := hP
  have hHH' : H ⊆ P.H' := fun η hη => hB η hη
  obtain ⟨Cn, hNev⟩ := hNs
  have h𝒰' : ∀ᶠ n in atTop, ∀ u ∈ 𝒰 n, u ∈ P.locSet (P.Δn K x hx) P.U n :=
    hNev.mono fun n hn u hu => (hn u hu _ h0H).1
  obtain ⟨c₁, C₁, hc₁, hF1ev⟩ := hF1
  obtain ⟨ck, Ck, hck, hKev⟩ := hK
  have hspec0 : (P.repF hx).SpecOn 𝒰 H c₁ C₁ := hF1ev
  have hspec : (P.repA hx A hA).SpecOn 𝒰 H c₁ C₁ :=
    (P.repF hx).specOn_contr (fun n u η => P1CovData.l2Rep_intSymb n u η) hspec0
  have hU : ∀ᶠ n in atTop, U n ⊆ 𝒰 n := hcube.mono fun n hn => (subset_cubeHull _).trans hn
  have hW := P.repA_whitens hx A hA
  have hK' : ∃ c CK : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u ∈ U n,
      c * ‖u‖ ^ 2 - CK ≤ (contrCov (P.covF hx) A hA).klM n u (contrCov (P.covF hx) A hA).η₀ := by
    refine ⟨ck, Ck + r₀ * ((min c₁ 1)⁻¹ + max C₁ 1), hck, ?_⟩
    filter_upwards [hKev, hspec0, hU] with n hKn hspn hUn u hu
    have hfull : ck * ‖u‖ ^ 2 - Ck ≤ (P.covF hx).klM n u (P.covF hx).η₀ := (hKn u hu).2
    have hS0 := l2Mat_isHermitian (ν := (P.repF hx).ν n) ((P.repF hx).φ n) ((P.repF hx).r n u (P.repF hx).η₀)
    have hcmp := klPart_compress_ge (hk n) hS0 (P.contrQ_rep hx A hA n) hc₁ fun i =>
      ⟨(hspn _ (hUn hu) _ h0H i).1, (hspn _ (hUn hu) _ h0H i).2⟩
    have e1 : (P.covF hx).klM n u (P.covF hx).η₀ =
        klPart (l2Mat ((P.repF hx).ν n) ((P.repF hx).φ n) ((P.repF hx).r n u (P.repF hx).η₀)) :=
      (P.covF hx).klM_eq_klPart_l2Mat (P.rep_whitens hx) rfl n u _
    have e2 : (contrCov (P.covF hx) A hA).klM n u (contrCov (P.covF hx) A hA).η₀ =
        klPart (contrQ (P.covF hx) A hA (P.whF hx).W n *
          (l2Mat ((P.repF hx).ν n) ((P.repF hx).φ n) ((P.repF hx).r n u (P.repF hx).η₀) :
            Matrix (Fin (K n)) (Fin (K n)) ℝ) *
          (contrQ (P.covF hx) A hA (P.whF hx).W n)ᵀ) := by
      rw [(contrCov (P.covF hx) A hA).klM_eq_klPart_l2Mat hW rfl]
      exact congrArg klPart ((P.repF hx).contr_l2Mat (P1CovData.l2Rep_intSymb n u _))
    rw [e2]
    rw [e1] at hfull
    refine le_trans ?_ hcmp
    exact (le_of_eq (by ring)).trans (sub_le_sub_right hfull _)
  obtain ⟨C₀, h5⟩ := P.repA_HF5 hx A hA hD hxD
  have hw : (P.repA hx A hA).HW (wN P.γ') := (l2Rep_HW (C := P.cov K x (P.Δn K x hx)) (Wh := P.whF hx) (DrE := P.DrE (P.Δn K x hx)) (D2rE := P.D2rE (P.Δn K x hx)) P.γ'_gt (envP1 (P.Δn K x hx) P.m P.Cs) : (P.repF hx).HW (wN P.γ'))
  exact klM_lower_of_l2 hW rfl hU hHc h0H (fun η hη => P.H'_bd η (hHH' hη)) hc₁ hspec hK' h5 hw
    (P.rep_RegEnv K x _ (P.whF hx)) (P.rep_BddOn K x _ (P.whF hx) h𝒰' hHH')
    (P.rep_HN1on K x _ (P.whF hx) h𝒰' hHH')

end Model

end P1ScoreFamily

end MLEJets.Bridge
