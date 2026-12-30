import MLEJets.Bridge.P1BvmL2
import MLEJets.Bridge.MeanContrInputs
import MLEJets.Skeleton.RemlSemipar
import MLEJets.Bridge.L2RemlContr

/-!
# Part 1, `L²` route: REML and profile maximum likelihood with an unknown mean (`cor:reml`, fixed design)

`supp_core/remlbvm.tex`, Corollary `cor:reml` / Proposition `prop:reml` (known smoothness, no noise): "Under the
hypotheses of Theorem `thm:main1`(b) with Assumption `ass:ident`, the REML estimator, based on the contrasts that
annihilate `M`, and the profile maximum likelihood estimator, which maximises over `ξ` as well, satisfy
`Δₙ⁻¹(ϑ̂-ϑ₀) = Γₙ⁻¹Zₙ(η₀) + o_P(1)`, with the nuisance fixed or maximised jointly, under every value of `ξ`."

On the concrete Part 1 model (the model of a `P1ScoreFamily` on a design, with the Gaussian atoms; the model of
`genmle_paper_F3` for `P1ScoreLocal'` and the paper's `Θ`), with the regressors and contrasts as `MeanData`
(`AᵀM = 0`, `A`, `M` of full column rank, `kₙ + r₀ = nₙ`):

* `P1ScoreFamily.remlOpCond_model`: `RemlOpCond` (the matrix condition of `lem:remlfin`: `Γᴬ - Γ → 0`,
  `Zᴬ - Z = o_P(1)`) **derived** from (F2) at `η₀` in `L²` form (`remlOpCond_of_l2`: whitening, `IsDeriv`,
  `LocalM`, `Reg` of `C.l2Rep`, all from the family);
* `P1ScoreFamily.contig_model`: contiguity `P_{ϑ₀,η₁} ◁ P₀` at a point of `H₁` (the image of (c3)) **derived**
  (`NuisCondEigen` from the `L²` hypotheses, `c3_of_cov_eigen`);
* `P1ScoreFamily.cor_reml_model`, `cor_reml_paper_F`: the conclusion of `cor:reml` for `H₁ = {η*}` and `H₁ = H`,
  every `ξ`, both criteria, via `MeanData.likThmMean_of_contrInputs` and the skeleton's `prop_reml`, with
  `pa-lem:verify`, `KLComparable` and the norming derived.

Kept as named inputs (beyond `ass:info`, `ass:ident`): the maximum-likelihood inputs `SigC1Hyp`, `LkKLMat`,
`LkTailHS` **for the contrast data** `Cᴬ = AᵀΣA` (`ContrSigC1`, `ContrKL`, `ContrTailHS`: the same statements as for
the full data, open there too except `LkKLMat`, which is derived for the full data by `lkKLMat_model`), and, for the
profile likelihood only, the eventual admissibility of the profile correction `Dpr` (`DAdm`; derived in finite form
by `MeanData.dAdm_Dpr_ev`, not yet in `L²` form).

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Set Real GaussianLean GaussianLean.Skeleton.LK GaussianLean.L2Compression Matrix
open ProbabilityTheory MLEJets.MeanE
open scoped ENNReal

set_option linter.unusedSectionVars false

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ}

namespace P1ScoreFamily

variable [Nontrivial (EuclideanSpace ℝ (Fin d))] (P : P1ScoreFamily q N d) {K : ℕ → ℕ}
  {x : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)} (hx : ∀ n, Function.Injective (x n))
  {Θ : Set (Fin q → ℝ)} {Dset : Set (EuclideanSpace ℝ (Fin d))}
  {O : Opq (fun n => EuclideanSpace ℝ (Fin (K n))) q N} {trE2 kl₁ kl₂ : ℕ → (Fin q → ℝ) → ℝ}

local notation "𝓜" => P1ScoreFamily.model P K x hx Θ Dset O trE2 kl₁ kl₂

/-- **`RemlOpCond` for the Part 1 data** (`lem:remlfin`'s matrix condition), from (F2) at `η₀` in `L²` form
(`remlOpCond_of_l2`): whitening `C.l2Rep_whitens`, `IsDeriv` (`isDeriv_toCovData`, local domination `hdom`),
`LocalM` (`l2Rep_LocalM` from the symbol inputs on `𝒰ₙ × {η₀}`), `Reg` (`l2Rep_Reg`), measurable envelopes. -/
theorem remlOpCond_model (hD : Bornology.IsBounded Dset) (hxD : ∀ n j, x n j ∈ Dset) (hK : ∀ n, 1 ≤ K n)
    (hΘ : Θ ∈ 𝓝 P.θ0) (hΘU : ∃ ε > 0, ∀ θ ∈ Θ, ∀ θ' : Fin q → ℝ, ‖θ' - θ‖ < ε → θ' ∈ P.U)
    (hnorm : Norming (𝓜)) : MLEJets.RemlFin.RemlOpCond ((P.cov K x (P.Δn K x hx)).toCovData hx (fun _ _ _ _ => Real.exp_pos _) (P.DrE (P.Δn K x hx))) := by
  have hΔ0 : ∀ n a, 0 ≤ (𝓜).Δ n a := fun n a => by
    show 0 ≤ 1 / √(P.Iθ K x hx n a a); positivity
  have hUn : P.U ∈ 𝓝 P.θ0 := by
    obtain ⟨ε, hε, hU⟩ := hΘU
    exact Metric.mem_nhds_iff.2 ⟨ε, hε, fun θ' h =>
      hU P.θ0 (mem_of_mem_nhds hΘ) θ' (by rwa [Metric.mem_ball, dist_eq_norm] at h)⟩
  have hη0H : {P.η0} ⊆ P.H' := singleton_subset_iff.2 P.η0_mem
  have I := P.symbInputs (𝓜) K x (Cs := P.Cs) (𝒰 := P.locSet (P.Δn K x hx) P.U) hΔ0 (le_max_left _ _)
    (le_max_right _ _) (fun _ _ hu => hu) hη0H (P.balls_locSet hnorm.2.1 hUn) (P.L2_model hx hD hxD hK hnorm.2.2.1)
    (P1ScoreFamily.nuis_base_mono (M := 𝓜) rfl (fun _ => subset_rfl) hη0H)
  have hL := l2Rep_LocalM (Wh := (P.cov K x (P.Δn K x hx)).sqrtWhitening hx) I (mem_singleton _) (P.hdr _)
    (P.hC2 K x _) P.measurable_m hnorm.2.1
  have hR := l2Rep_Reg (Wh := (P.cov K x (P.Δn K x hx)).sqrtWhitening hx) (D2rE := P.D2rE (P.Δn K x hx))
    (Cs := P.Cs) (P.hdr (P.Δn K x hx)) P.measurable_m I.m_bd (P.Δn K x hx)
  have hd : ((P.cov K x (P.Δn K x hx)).toCovData hx (fun _ _ _ _ => Real.exp_pos _) (P.DrE (P.Δn K x hx))).IsDeriv := (P.cov K x (P.Δn K x hx)).isDeriv_toCovData hx _ (P.DrE (P.Δn K x hx))
    (fun n u η ω => (P.hC2 K x _ n u η ω).1) (fun n η a => P.hdr _ n a 0 η) (P.hdom K x _)
  exact remlOpCond_of_l2 ((P.cov K x (P.Δn K x hx)).l2Rep_whitens (Wh := (P.cov K x (P.Δn K x hx)).sqrtWhitening hx)
    (P.DrE (P.Δn K x hx)) (P.D2rE (P.Δn K x hx)) (envP1 (P.Δn K x hx) P.m P.Cs)) rfl hd hL hR
    (fun n a => (((measurable_const.mul (measurable_const.mul (P.measurable_m a))).comp
      measurable_fst)).aestronglyMeasurable)

/-- **Contiguity at a point of `H₁`** (the image of (c3)) for the Part 1 model, under `AllHyp`: `NuisCondEigen` at
`η₁ ∈ H₁ ⊆ H ⊆ H'` from the `L²` hypotheses (`HypCM` on `H` by `l2Rep_hypCM`, (B) at `η₁` by `baseB_of_symb`,
`paperHyp0L2_of_l2Rep`, `paperHypNuisL2_of_l2Rep`, `nuisCondEigen_of_repMatL2`), then `c3_of_cov_eigen`. -/
theorem contig_model (hD : Bornology.IsBounded Dset) (hxD : ∀ n j, x n j ∈ Dset) (hK : ∀ n, 1 ≤ K n)
    (hΘ : Θ ∈ 𝓝 P.θ0) (hΘU : ∃ ε > 0, ∀ θ ∈ Θ, ∀ θ' : Fin q → ℝ, ‖θ' - θ‖ < ε → θ' ∈ P.U)
    (hnorm : Norming (𝓜)) :
    ∀ (U 𝒰 : ℕ → Set (Fin q → ℝ)) (H H₁ : Set N), AllHyp (𝓜).E (𝓜).R U 𝒰 H H₁ →
      ∃ η₁ ∈ H₁, AsymptoticStats.Contig (Pb (𝓜).E η₁) (Pb (𝓜).E (𝓜).E.η₀) := by
  intro U 𝒰 H H₁ hAll
  obtain ⟨hP, -, -, -, -, -, -, -, -, -, hB⟩ := hAll
  obtain ⟨-, h𝒰b, -, -, -, -, h0H, -, hH₁H, -, ⟨η₁, hη₁⟩⟩ := hP
  have hHH : H ⊆ P.H' := fun η hη => hB η hη
  have hΔ0 : ∀ n a, 0 ≤ (𝓜).Δ n a := fun n a => by
    show 0 ≤ 1 / √(P.Iθ K x hx n a a); positivity
  have hU0 : P.U ∈ 𝓝 P.θ0 := by
    obtain ⟨ε, hε, hU⟩ := hΘU
    exact Metric.mem_nhds_iff.2 ⟨ε, hε, fun θ' h =>
      hU P.θ0 (mem_of_mem_nhds hΘ) θ' (by rwa [Metric.mem_ball, dist_eq_norm] at h)⟩
  have hUn : ∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : Fin q → ℝ) T ⊆ P.locSet (P.Δn K x hx) P.U n :=
    P.balls_locSet hnorm.2.1 hU0
  have I := P.symbInputs (𝓜) K x (Cs := P.Cs) (𝒰 := P.locSet (P.Δn K x hx) P.U) hΔ0 (le_max_left _ _)
    (le_max_right _ _) (fun _ _ hu => hu) hHH hUn (P.L2_model hx hD hxD hK hnorm.2.2.1)
    (P1ScoreFamily.nuis_base_mono (M := 𝓜) rfl (fun _ => subset_rfl) hHH)
  obtain ⟨C₀, hC⟩ := l2Rep_hypCM (Wh := (P.cov K x (P.Δn K x hx)).sqrtWhitening hx) I h0H (P.hdr _)
    (P.hC2 K x _) P.measurable_m hnorm.2.1 (P.hdens K x _ hD hx hxD) (l2Rep_HW P.γ'_gt _)
    (fun η hη => P.hN1seg K x _ hΔ0 (le_max_right _ _) (hHH hη))
  have hdrm : ∀ n η a, Measurable fun ω => P.DrE (P.Δn K x hx) n 0 η ω (Pi.single a 1) :=
    fun n η a => P.hdr _ n a 0 η
  have hdri := P1CovData.integrable_dSig_of_dom (C := P.cov K x (P.Δn K x hx)) (P.DrE (P.Δn K x hx)) hdrm (P.hdom K x _)
  have hc0 := hC _ h0H
  have h0 := P1CovData.paperHyp0L2_of_l2Rep (hx := hx) (hpos := fun _ _ _ _ => Real.exp_pos _)
    ((P.cov K x (P.Δn K x hx)).sqrtWhitening hx) hdrm hdri hc0.1 hc0.2.1 hC
  have hcond := P1CovData.paperHypNuisL2_of_l2Rep (hx := hx) (hpos := fun _ _ _ _ => Real.exp_pos _)
    (Me := envP1 (P.Δn K x hx) P.m P.Cs) ((P.cov K x (P.Δn K x hx)).sqrtWhitening hx) hdrm hdri (hH₁H hη₁)
    (baseB_of_symb hx (fun _ _ _ _ => Real.exp_pos _) I (hH₁H hη₁) (P.hFη K x _ η₁) (P.hdr _) (P.hC2 K x _)
      P.measurable_m hnorm.2.1)
  exact ⟨η₁, hη₁, (c3_of_cov_eigen (CovData.isCovExper_toExper _) (nuisCondEigen_of_repMatL2 h0 hcond)).2⟩

local notation "𝓜g" => P1ScoreFamily.model P K x hx Θ Dset O (P1ScoreFamily.trG P K x hx)
  (P1ScoreFamily.klG P K x hx) (P1ScoreFamily.klM' P K x hx)

/-- **`cor:reml` / `prop:reml` (known smoothness, no noise) for the model of a family with the Gaussian atoms**:
for regressors and contrasts `D` (`MeanData` over the Part 1 data), every nuisance set `H` of `ass:ident`, `H₁ = {η*}`
or `H₁ = H`, every `ξ`, and `G` the REML (`D.LA`) or profile (`D.Lpr`) criterion, every maximiser `S` of `G` over
`Uₙ × H₁` under `Pξ` satisfies `Δₙ⁻¹(ϑ̂-ϑ₀) = Γₙ⁻¹Zₙ(η₀)(y - Mξ) + o_P(1)`. Derived: `pa-lem:verify`, `KLComparable`,
the norming, `lem:remlfin` (`remlOpCond_model`), contiguity (`contig_model`). Named inputs: the maximum-likelihood
inputs for the contrast data and (profile only) the admissibility of `Dpr`. -/
theorem cor_reml_model [FiniteDimensional ℝ N] {r₀ : ℕ} (D : MeanData K q N r₀) (hDC : D.C = ((P.cov K x (P.Δn K x hx)).toCovData hx (fun _ _ _ _ => Real.exp_pos _) (P.DrE (P.Δn K x hx))))
    (hD : Bornology.IsBounded Dset) (hxD : ∀ n j, x n j ∈ Dset) (hK : ∀ n, 1 ≤ K n)
    (hΘ : Θ ∈ 𝓝 P.θ0) (hΘU : ∃ ε > 0, ∀ θ ∈ Θ, ∀ θ' : Fin q → ℝ, ‖θ' - θ‖ < ε → θ' ∈ P.U)
    (hKt : Tendsto K atTop atTop) (hγd : ∀ a, 2 * P.γ a ≤ d) (hinfo : InfoAss (𝓜g))
    (hsigA : MeanData.ContrSigC1 (𝓜g).E (𝓜g).R (contrCov D.C D.A D.A_inj))
    (hklA : MeanData.ContrKL (𝓜g).E (𝓜g).R (contrCov D.C D.A D.A_inj))
    (htailA : MeanData.ContrTailHS (𝓜g).E (𝓜g).R (contrCov D.C D.A D.A_inj))
    (hdadm : ∀ (U 𝒰 : ℕ → Set (Fin q → ℝ)) (H H₁ : Set N), AllHyp (𝓜g).E (𝓜g).R U 𝒰 H H₁ →
      ∃ D' : ℕ → (Fin q → ℝ) → N → ℝ, DAdm D' U H ∧ ∀ᶠ n in atTop, D' n = D.Dpr n)
    {H : Set N} (hid : IdentAss (𝓜g) H) (hH : H ⊆ P.H') {ηs : N} (hηs : ηs ∈ H) :
    ∀ H₁ ∈ ({{ηs}, H} : Set (Set N)), ∀ ξ : Fin r₀ → ℝ,
      ∀ G ∈ ({D.meanExt.LA, D.meanExt.Lpr} : Set (∀ n, (Fin q → ℝ) → N → EuclideanSpace ℝ (Fin (K n)) → ℝ)),
      ∀ S : ∀ n, EuclideanSpace ℝ (Fin (K n)) → (Fin q → ℝ) × N,
        MaxSel G (fun n => D.meanExt.Pξ n ξ) (𝓜g).Uθ H₁ S →
        AsymptoticStats.ConvP (fun n => D.meanExt.Pξ n ξ)
          (fun n ω => ‖(S n ω).1 - ((𝓜g).E.Γ n (𝓜g).E.η₀)⁻¹ *ᵥ (𝓜g).E.Z n (𝓜g).E.η₀ (D.meanExt.noise n ξ ω)‖) := by
  have hJ : ∀ a, Tendsto (fun n => (𝓜g).Jm n a) atTop atTop := P.Jm_tendsto hKt hγd
  have hΓ : GammaLink (𝓜g) := fun n => P.info_scale K x hx (P.Δn K x hx) n P.η0
  have hΔ : ∀ n a, (𝓜g).Δ n a = 1 / √((𝓜g).I n a a) := fun _ _ => rfl
  have hpsd : ∀ n, ((𝓜g).I n).PosSemidef := fun n => CovData.info_posSemidef _ n _
  have hnorm := info_norming (𝓜g) hΓ hΔ hpsd hJ hinfo
  have hV := P.verifyLemma_model hx (O := O) (trE2 := P.trG K x hx) (kl₁ := P.klG K x hx)
    (kl₂ := P.klM' K x hx) hD hxD hK hΘ hΘU
  have hKL := P.klComparable_model K x hx Θ Dset O
  have hX : IsCovExper (𝓜g).E D.C := by rw [hDC]; exact CovData.isCovExper_toExper _
  have hop : MLEJets.RemlFin.RemlOpCond D.C := by
    rw [hDC]; exact P.remlOpCond_model hx hD hxD hK hΘ hΘU hnorm
  have hLKM := D.likThmMean_of_contrInputs hX hop hsigA hklA htailA
    (P.contig_model hx hD hxD hK hΘ hΘU hnorm) hdadm
  exact prop_reml (𝓜g) D.meanExt hLKM hV hKL hΓ hΔ hpsd hJ P.ellipP P.scoreP hinfo hid hH hηs

end P1ScoreFamily

/-! ### `cor:reml` for `P1ScoreLocal'` with the paper's `Θ` -/

section RemlF

variable [Nontrivial (EuclideanSpace ℝ (Fin d))] (P : P1ScoreLocal' q N d) {R : ℝ} (hR : 0 < R) {K : ℕ → ℕ}
  {x : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)} (hx : ∀ n, Function.Injective (x n))
  {Dset : Set (EuclideanSpace ℝ (Fin d))} {Θ : Set (Fin q → ℝ)} (hΘc : IsCompact Θ) (hΘcv : Convex ℝ Θ)
  (hΘU : Θ ⊆ P.U) (hΘ : Θ ∈ 𝓝 P.θ0)

local notation "Pe" => P1ScoreLocal.RetData.extend
  (P1ScoreLocal.retΘ (P1ScoreLocal'.toLocal P) hΘc hΘcv hΘU (mem_of_mem_nhds hΘ)) R hR

local notation "𝓜" => P1ScoreFamily.model (Pe) K x hx Θ Dset (P1ScoreFamily.fieldO (Pe) K x hx Dset)
  (P1ScoreFamily.trG (Pe) K x hx) (P1ScoreFamily.klG (Pe) K x hx) (P1ScoreFamily.klM' (Pe) K x hx)

/-- **`cor:reml` / `prop:reml` (fixed design, known smoothness, no noise) for `P : P1ScoreLocal'` with the paper's
`Θ`**, on the model of `genmle_paper_F3`: REML and profile maximisers, nuisance fixed at `η* ∈ H` or maximised over
`H`, under every `ξ`: `Δₙ⁻¹(ϑ̂-ϑ₀) = Γₙ⁻¹Zₙ(η₀)(y - Mξ) + o_P(1)`. Named inputs as in
`P1ScoreFamily.cor_reml_model` (the maximum-likelihood inputs for the contrast data; `Dpr` admissible). -/
theorem cor_reml_paper_F (hD : Bornology.IsBounded Dset) (hxD : ∀ n j, x n j ∈ Dset) (hK : ∀ n, 1 ≤ K n)
    (hKt : Tendsto K atTop atTop) (hγd : ∀ a, 2 * P.γ a ≤ d) [FiniteDimensional ℝ N] (hinfo : InfoAss (𝓜))
    {r₀ : ℕ} (D : MeanData K q N r₀)
    (hDC : D.C = ((Pe).cov K x (𝓜).Δ).toCovData hx (fun _ _ _ _ => Real.exp_pos _) ((Pe).DrE (𝓜).Δ))
    (hsigA : MeanData.ContrSigC1 (𝓜).E (𝓜).R (contrCov D.C D.A D.A_inj))
    (hklA : MeanData.ContrKL (𝓜).E (𝓜).R (contrCov D.C D.A D.A_inj))
    (htailA : MeanData.ContrTailHS (𝓜).E (𝓜).R (contrCov D.C D.A D.A_inj))
    (hdadm : ∀ (U 𝒰 : ℕ → Set (Fin q → ℝ)) (H H₁ : Set N), AllHyp (𝓜).E (𝓜).R U 𝒰 H H₁ →
      ∃ D' : ℕ → (Fin q → ℝ) → N → ℝ, DAdm D' U H ∧ ∀ᶠ n in atTop, D' n = D.Dpr n)
    {H : Set N} (hid : IdentAss (𝓜) H) (hH : H ⊆ P.H') (hHR : H ⊆ Metric.ball P.η0 R)
    {ηs : N} (hηs : ηs ∈ H) :
    ∀ H₁ ∈ ({{ηs}, H} : Set (Set N)), ∀ ξ : Fin r₀ → ℝ,
      ∀ G ∈ ({D.meanExt.LA, D.meanExt.Lpr} : Set (∀ n, (Fin q → ℝ) → N → EuclideanSpace ℝ (Fin (K n)) → ℝ)),
      ∀ S : ∀ n, EuclideanSpace ℝ (Fin (K n)) → (Fin q → ℝ) × N,
        MaxSel G (fun n => D.meanExt.Pξ n ξ) (𝓜).Uθ H₁ S →
        AsymptoticStats.ConvP (fun n => D.meanExt.Pξ n ξ)
          (fun n ω => ‖(S n ω).1 - ((𝓜).E.Γ n (𝓜).E.η₀)⁻¹ *ᵥ (𝓜).E.Z n (𝓜).E.η₀ (D.meanExt.noise n ξ ω)‖) :=
  P1ScoreFamily.cor_reml_model (Pe) hx D hDC hD hxD hK hΘ
    (P.toLocal.retΘ_margin hΘc hΘcv hΘU (mem_of_mem_nhds hΘ)) hKt hγd hinfo hsigA hklA htailA hdadm hid
    (fun η hη => ⟨hH hη, hHR hη⟩) hηs

end RemlF

end MLEJets.Bridge
