import MLEJets.Bridge.P1RemlContrL2
import MLEJets.Bridge.MeanDprL2
import MLEJets.Bridge.P1BvmF2

/-!
# Part 1, `cor:reml` (fixed design, known smoothness, no noise) from the paper's assumptions only

* `P1ScoreFamily.dadm_model`: the eventual admissibility of the profile correction `Dpr` under `AllHyp`, on the
  `L²` route (`MeanData.dAdm_Dpr_ev_l2`: (F1), (E), bounded symbols, balls, `Uₙ ⊆ 𝒰ₙ` from `AllHyp`; envelopes
  `C_*Δₐm_a ≤ |C_*||Δₐ| → 0` from the norming);
* `P1ScoreFamily.cor_reml_model2`: `cor_reml_model` with all four named inputs discharged (`contrSigC1_model`,
  `contrKL_model`, `contrTailHS_model`, `dadm_model`) for a jointly `C²` family;
* `cor_reml_paper_F2`: **`cor:reml` / `prop:reml` for `P : P1ScoreLocal'` with the paper's `Θ`**, hypotheses those
  of `thm_bvm_paper_F2` plus the regressors/contrasts `D` (`MeanData` over the model's covariance data).

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Set Real GaussianLean GaussianLean.Skeleton.LK GaussianLean.L2Compression Matrix
open ProbabilityTheory MLEJets.MeanE

set_option linter.unusedSectionVars false

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ}

namespace P1ScoreFamily

variable [Nontrivial (EuclideanSpace ℝ (Fin d))] [FiniteDimensional ℝ N] (P : P1ScoreFamily q N d) {K : ℕ → ℕ}
  {x : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)} (hx : ∀ n, Function.Injective (x n))
  {Θ : Set (Fin q → ℝ)} {Dset : Set (EuclideanSpace ℝ (Fin d))}
  {O : Opq (fun n => EuclideanSpace ℝ (Fin (K n))) q N} {trE2 kl₁ kl₂ : ℕ → (Fin q → ℝ) → ℝ}

local notation "𝓜" => P1ScoreFamily.model P K x hx Θ Dset O trE2 kl₁ kl₂

/-- **`Dpr` eventually admissible under `AllHyp`** for the Part 1 model (`dAdm_Dpr_ev_l2` on `P.rep`). -/
theorem dadm_model {r₀ : ℕ} (D : MeanData K q N r₀) (hDC : D.C = P.covF hx) (hnorm : Norming (𝓜)) :
    ∀ (U 𝒰 : ℕ → Set (Fin q → ℝ)) (H H₁ : Set N), AllHyp (𝓜).E (𝓜).R U 𝒰 H H₁ →
      ∃ D' : ℕ → (Fin q → ℝ) → N → ℝ, DAdm D' U H ∧ ∀ᶠ n in atTop, D' n = D.Dpr n := by
  intro U 𝒰 H H₁ hAll
  obtain ⟨hP, hF1, -, -, -, -, hE, hN, -, -, hB⟩ := hAll
  obtain ⟨-, hball, -, hcube, -, -, hη₀, -, -, -, -⟩ := hP
  obtain ⟨c₁, C₁, hc₁, hF1ev⟩ := hF1
  obtain ⟨Cn, hNev⟩ := hN
  have hHH' : H ⊆ P.H' := fun η hη => hB η hη
  have h𝒰' : ∀ᶠ n in atTop, ∀ u ∈ 𝒰 n, u ∈ P.locSet (P.Δn K x hx) P.U n :=
    hNev.mono fun n hn u hu => (hn u hu _ hη₀).1
  have hW : (P.repF hx).WhitensCov D.C.Sig (P.whF hx).W := by rw [hDC]; exact P.rep_whitens hx
  have hη : (P.repF hx).η₀ = D.C.η₀ := by rw [hDC]; rfl
  have hspec : (P.repF hx).SpecOn 𝒰 H c₁ C₁ := hF1ev
  have hE' : (P.repF hx).HE 𝒰 H := hE.mono fun n hn u hu η hη y => hn u hu η hη y.1
  have hU : ∀ᶠ n in atTop, U n ⊆ 𝒰 n := hcube.mono fun n hn => (subset_cubeHull _).trans hn
  have hM : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ a y, (P.repF hx).M n a y ≤ ε := by
    intro ε hε
    have hΔ : ∀ a, Tendsto (fun n => P.Δn K x hx n a) atTop (𝓝 0) := hnorm.2.1
    have hev : ∀ a, ∀ᶠ n in atTop, (|P.Cs| + 1) * |P.Δn K x hx n a| < ε := fun a => by
      have := ((hΔ a).abs.const_mul (|P.Cs| + 1))
      rw [abs_zero, mul_zero] at this
      exact this.eventually (gt_mem_nhds hε)
    filter_upwards [Filter.eventually_all.2 hev] with n hn a y
    have h1 := abs_envP1_le P.m_bd (P.Δn K x hx) n a y.1 (Cs := P.Cs)
    show envP1 (P.Δn K x hx) P.m P.Cs n a y.1 ≤ ε
    have h2 : |P.Cs| * |P.Δn K x hx n a| ≤ (|P.Cs| + 1) * |P.Δn K x hx n a| :=
      mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    linarith [le_abs_self (envP1 (P.Δn K x hx) P.m P.Cs n a y.1), hn a]
  exact D.dAdm_Dpr_ev_l2 hW hη hc₁ hspec hE' (P.rep_BddOn K x _ (P.whF hx) h𝒰' hHH') hM hball hU

local notation "𝓜g" => P1ScoreFamily.model P K x hx Θ Dset O (P1ScoreFamily.trG P K x hx)
  (P1ScoreFamily.klG P K x hx) (P1ScoreFamily.klM' P K x hx)

/-- **`cor:reml` for the model of a jointly `C²` family, no named inputs** (`cor_reml_model` with `ContrSigC1`,
`ContrKL`, `ContrTailHS` derived by compression and `Dpr` admissible by `dadm_model`). -/
theorem cor_reml_model2 [MeasurableSpace N] [BorelSpace N] (hJ : P.JointC2) {r₀ : ℕ} (D : MeanData K q N r₀)
    (hDC : D.C = P.covF hx) (hD : Bornology.IsBounded Dset) (hxD : ∀ n j, x n j ∈ Dset) (hK : ∀ n, 1 ≤ K n)
    (hΘ : Θ ∈ 𝓝 P.θ0) (hΘU : ∃ ε > 0, ∀ θ ∈ Θ, ∀ θ' : Fin q → ℝ, ‖θ' - θ‖ < ε → θ' ∈ P.U)
    (hKt : Tendsto K atTop atTop) (hγd : ∀ a, 2 * P.γ a ≤ d) (hinfo : InfoAss (𝓜g))
    {H : Set N} (hid : IdentAss (𝓜g) H) (hH : H ⊆ P.H') {ηs : N} (hηs : ηs ∈ H) :
    ∀ H₁ ∈ ({{ηs}, H} : Set (Set N)), ∀ ξ : Fin r₀ → ℝ,
      ∀ G ∈ ({D.meanExt.LA, D.meanExt.Lpr} : Set (∀ n, (Fin q → ℝ) → N → EuclideanSpace ℝ (Fin (K n)) → ℝ)),
      ∀ S : ∀ n, EuclideanSpace ℝ (Fin (K n)) → (Fin q → ℝ) × N,
        MaxSel G (fun n => D.meanExt.Pξ n ξ) (𝓜g).Uθ H₁ S →
        AsymptoticStats.ConvP (fun n => D.meanExt.Pξ n ξ)
          (fun n ω => ‖(S n ω).1 - ((𝓜g).E.Γ n (𝓜g).E.η₀)⁻¹ *ᵥ (𝓜g).E.Z n (𝓜g).E.η₀ (D.meanExt.noise n ξ ω)‖) := by
  have hJm : ∀ a, Tendsto (fun n => (𝓜g).Jm n a) atTop atTop := P.Jm_tendsto hKt hγd
  have hΓ : GammaLink (𝓜g) := fun n => P.info_scale K x hx (P.Δn K x hx) n P.η0
  have hΔ : ∀ n a, (𝓜g).Δ n a = 1 / √((𝓜g).I n a a) := fun _ _ => rfl
  have hpsd : ∀ n, ((𝓜g).I n).PosSemidef := fun n => CovData.info_posSemidef _ n _
  have hnorm := info_norming (𝓜g) hΓ hΔ hpsd hJm hinfo
  have hUn : P.U ∈ 𝓝 P.θ0 := hJ.1.mem_nhds P.θ0_mem
  have hsig : MeanData.ContrSigC1 (𝓜g).E (𝓜g).R (contrCov D.C D.A D.A_inj) := by
    rw [hDC]; exact P.contrSigC1_model hx D.A D.A_inj hJ hD hxD hK hUn hKt hγd hinfo
  have hkl : MeanData.ContrKL (𝓜g).E (𝓜g).R (contrCov D.C D.A D.A_inj) := by
    rw [hDC]; exact P.contrKL_model hx D.A D.A_inj hD hxD D.card
  have htail : MeanData.ContrTailHS (𝓜g).E (𝓜g).R (contrCov D.C D.A D.A_inj) := by
    rw [hDC]; exact P.contrTailHS_model hx D.A D.A_inj hJ hD hxD hK hUn hKt hγd hinfo
  exact P.cor_reml_model hx D hDC hD hxD hK hΘ hΘU hKt hγd hinfo hsig hkl htail
    (P.dadm_model hx D hDC hnorm) hid hH hηs

end P1ScoreFamily

/-! ### `cor:reml` for `P1ScoreLocal'` with the paper's `Θ` -/

section RemlF2

variable [Nontrivial (EuclideanSpace ℝ (Fin d))] (P : P1ScoreLocal' q N d) {R : ℝ} (hR : 0 < R) {K : ℕ → ℕ}
  {x : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)} (hx : ∀ n, Function.Injective (x n))
  {Dset : Set (EuclideanSpace ℝ (Fin d))} {Θ : Set (Fin q → ℝ)} (hΘc : IsCompact Θ) (hΘcv : Convex ℝ Θ)
  (hΘU : Θ ⊆ P.U) (hΘ : Θ ∈ 𝓝 P.θ0)

local notation "Pe" => P1ScoreLocal.RetData.extend
  (P1ScoreLocal.retΘ (P1ScoreLocal'.toLocal P) hΘc hΘcv hΘU (mem_of_mem_nhds hΘ)) R hR

local notation "𝓜" => P1ScoreFamily.model (Pe) K x hx Θ Dset (P1ScoreFamily.fieldO (Pe) K x hx Dset)
  (P1ScoreFamily.trG (Pe) K x hx) (P1ScoreFamily.klG (Pe) K x hx) (P1ScoreFamily.klM' (Pe) K x hx)

/-- **`cor:reml` / `prop:reml` (fixed design, known smoothness, no noise) from the paper's assumptions only**: for
`P : P1ScoreLocal'` with the `C²` clause, design in a bounded set (`Kₙ ≥ 1`, `Kₙ → ∞`), `2γ_a ≤ d`, `ass:info`,
`ass:ident` for `Θ × H` (`H ⊆ H' ∩ B(η₀,R)`), and regressors/contrasts `D` (`AᵀM = 0`, `A`, `M` of full column rank,
`kₙ + r₀ = Kₙ`) over the model's covariance data: the REML and the profile maximisers, nuisance fixed at `η* ∈ H` or
maximised over `H`, satisfy `Δₙ⁻¹(ϑ̂-ϑ₀) = Γₙ⁻¹Zₙ(η₀)(y - Mξ) + o_P(1)` under every `ξ`. No named inputs. -/
theorem cor_reml_paper_F2 (hC2 : P.ScoreC2) (hD : Bornology.IsBounded Dset) (hxD : ∀ n j, x n j ∈ Dset)
    (hK : ∀ n, 1 ≤ K n) (hKt : Tendsto K atTop atTop) (hγd : ∀ a, 2 * P.γ a ≤ d) [FiniteDimensional ℝ N]
    [MeasurableSpace N] [BorelSpace N] (hinfo : InfoAss (𝓜))
    {r₀ : ℕ} (D : MeanData K q N r₀)
    (hDC : D.C = ((Pe).cov K x (𝓜).Δ).toCovData hx (fun _ _ _ _ => Real.exp_pos _) ((Pe).DrE (𝓜).Δ))
    {H : Set N} (hid : IdentAss (𝓜) H) (hH : H ⊆ P.H') (hHR : H ⊆ Metric.ball P.η0 R)
    {ηs : N} (hηs : ηs ∈ H) :
    ∀ H₁ ∈ ({{ηs}, H} : Set (Set N)), ∀ ξ : Fin r₀ → ℝ,
      ∀ G ∈ ({D.meanExt.LA, D.meanExt.Lpr} : Set (∀ n, (Fin q → ℝ) → N → EuclideanSpace ℝ (Fin (K n)) → ℝ)),
      ∀ S : ∀ n, EuclideanSpace ℝ (Fin (K n)) → (Fin q → ℝ) × N,
        MaxSel G (fun n => D.meanExt.Pξ n ξ) (𝓜).Uθ H₁ S →
        AsymptoticStats.ConvP (fun n => D.meanExt.Pξ n ξ)
          (fun n ω => ‖(S n ω).1 - ((𝓜).E.Γ n (𝓜).E.η₀)⁻¹ *ᵥ (𝓜).E.Z n (𝓜).E.η₀ (D.meanExt.noise n ξ ω)‖) := by
  have hJ := P.jointC2_extend hC2 (P1ScoreLocal.retΘ (P1ScoreLocal'.toLocal P) hΘc hΘcv hΘU (mem_of_mem_nhds hΘ))
    hR
  exact P1ScoreFamily.cor_reml_model2 (Pe) hx hJ D hDC hD hxD hK hΘ
    (P.toLocal.retΘ_margin hΘc hΘcv hΘU (mem_of_mem_nhds hΘ)) hKt hγd hinfo hid
    (fun η hη => ⟨hH hη, hHR hη⟩) hηs

end RemlF2

end MLEJets.Bridge
