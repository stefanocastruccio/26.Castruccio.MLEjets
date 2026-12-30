import MLEJets.Bridge.ThmGdmleJoint_53y
import MLEJets.Bridge.GdmleAttains_55e
import MLEJets.Bridge.IndepTransfer_55e

/-!
# `thm:gdmle`, faithful paper form

Paper: `supp/part1.tex` (`thm:gdmle`): "Let Assumptions `ass:design` and `ass:L` hold. (a) Every maximiser `ϑ̂` of the
likelihood of `(Y(t))_{t∈Tₙ}` over `Θ` satisfies `Δₙ⁻¹(ϑ̂ - ϑ₀) = Γ⁻¹Zₙ + o_P(1) ⇒ N(0,Γ⁻¹)`. (b) [with a nuisance,
`H ⊂ H'` compact convex with nonempty interior] the conclusions of `thm:jointmle` hold for the data, and so does (a) with
the nuisance held at any `η* ∈ H`, under every `P_{ϑ₀,η}`"; and `thm:jointmle` (`part3.tex`): "let `H₁ = H` or any closed
nonempty `H₁ ⊆ H` (possibly not containing `η₀`), `(ϑ̂,η̂)` any maximiser over `Θ × H₁`".
`Δₙ = gdlanDelta`, `Γ = gdlanGamma` are the paper's; `ϑ̂ = p3Loc ϑ₀ Δ û`; `(Δₙ/Δ) ⊙ Zₙ(η) = Δₙ∇ℓₙ(ϑ₀,η)` is the paper's
score. "Every maximiser" is every map `S`, not assumed measurable, that maximises with outer probability tending to one
(`MaxSel`), as in `thm:lk-main` ("probabilities of events involving maximisers are outer probabilities").

| clause | theorem |
|---|---|
| (a): expansion for every maximiser over `Θ` (no nuisance: the model at `η₀`), `N(0,Γ⁻¹)` for a measurable one | `thm_gdmle_a_paper_55e` |
| (b), `thm:jointmle`(a), every closed nonempty `H₁ ⊆ H`: expansion, `N(0,Γ⁻¹)`, independence of the limit from the field on `D` | `thm_gdmle_b1_paper_55e` |
| (b), `thm:jointmle`(b): `sup_H|Lₙ - L| → 0`, `L(η̂) ≥ sup_{H₁}L - o_P(1)`, `M` nonempty compact, `dist(η̂,M) → 0`, unique maximiser | `thm_gdmle_b1_paper_55e` |
| (b), last clause: (a) for `H₁ = {η*}` (any closed nonempty `H₁`), under every `P_{ϑ₀,η}`, `η ∈ H` | `thm_gdmle_b2_paper_55e` |

* M-1: in `_b1_` and `_b2_` the expansion and the limit law are proved for every closed nonempty `H₁ ⊆ H`.
* M-2: the expansion has no measurability premise; `Measurable û` is a premise of the limit law and of the independence of
  the limit only (the laws of `û` need it).
* Minor: one version `Lc` of the field log-likelihood serves all `H₁`; `sup_H|Lₙ - L| → 0` is outside `∀ H₁`, `∀ S`;
  the independence is stated for `Δₙ⁻¹(ϑ̂ - ϑ₀)`: `E[e^{is uᵀΔₙ⁻¹(ϑ̂-ϑ₀)}V] - e^{-s²uᵀΓ⁻¹u/2}E V → 0` for bounded `V`
  measurable for the field on `D`; (a) has no nuisance set, and does not assume `D ⊆ closure(D°)`.

Hypotheses: those of `cor_verify_a_paper` (`ass:design`, `ass:L`), and for `_b1_` `D ⊆ closure(D°)` (a standing
assumption, `notation.tex`) and `H` with nonempty interior.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Set Real GaussianLean GaussianLean.Skeleton.LK GaussianLean.L2Compression Matrix
open ProbabilityTheory GaussianLean.Density
open AsymptoticStats (FieldEquiv fieldLogLik dataLogLik)
open scoped ENNReal InnerProductSpace

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ}

local notation "Ed" => EuclideanSpace ℝ (Fin d)

namespace P1ScoreFamily

variable [Nontrivial (EuclideanSpace ℝ (Fin d))] (P : P1ScoreFamily q N d) {K : ℕ → ℕ}
  {x : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)} (hx : ∀ n, Function.Injective (x n))

section FieldJoint

variable [FiniteDimensional ℝ N] [MeasurableSpace N] [BorelSpace N] {Θ : Set (Fin q → ℝ)}
  {Dset : Set (EuclideanSpace ℝ (Fin d))} {O : Opq (fun n => EuclideanSpace ℝ (Fin (K n))) q N}

local notation "𝓜g" => P1ScoreFamily.model P K x hx Θ Dset O (P1ScoreFamily.trG P K x hx)
  (P1ScoreFamily.klG P K x hx) (P1ScoreFamily.klM' P K x hx)

/-- **`thm:jointmle`(b) on the Part 1 model**, with one version `Lc` of the field log-likelihood for all `H₁`, and
`sup_H|Lₙ - L| → 0` stated once (as `fieldJoint_model_53y`, with the quantifiers in the paper's order). -/
theorem fieldJoint_model_55e (hJ : P.JointC2) (hD : Bornology.IsBounded Dset) (hxD : ∀ n j, x n j ∈ Dset)
    (hK : ∀ n, 1 ≤ K n) (hΘ : Θ ∈ 𝓝 P.θ0) (hΘU : ∃ ε > 0, ∀ θ ∈ Θ, ∀ θ' : Fin q → ℝ, ‖θ' - θ‖ < ε → θ' ∈ P.U)
    (hKt : Tendsto K atTop atTop) (hγd : ∀ a, 2 * P.γ a ≤ d) (hinfo : InfoAss (𝓜g))
    {U 𝒰 : ℕ → Set (Fin q → ℝ)} {H : Set N} (hAllH : AllHyp (𝓜g).E (𝓜g).R U 𝒰 H H) (hd : (𝓜g).Dense)
    (he : (𝓜g).Equiv H) (hHi : (interior H).Nonempty ∨ H.Subsingleton) :
    ∃ Lc : N → (Ed → ℝ) → ℝ, (∀ η, Lc η =ᵐ[gaussianField P.μ0] fieldLogLik P.μ0 Dset (P.Qf η)) ∧
      MLEJets.FieldRegular Lc H ∧
      (∀ ε > (0 : ℝ), Tendsto (fun n => gaussianField P.μ0
        {y | ∃ η ∈ H, ε ≤ |(𝓜g).E.L n 0 η (fieldData x n y) - Lc η y|}) atTop (𝓝 0)) ∧
      ∀ H₁ : Set N, AllHyp (𝓜g).E (𝓜g).R U 𝒰 H H₁ →
      ∀ S : ∀ n, EuclideanSpace ℝ (Fin (K n)) → (Fin q → ℝ) × N, MaxSel (𝓜g).E.L (Pb (𝓜g).E (𝓜g).E.η₀) U H₁ S →
        (∀ δ > (0 : ℝ), Tendsto (fun n => gaussianField P.μ0
          {y | Lc (S n (fieldData x n y)).2 y + δ ≤ sSup ((fun η => Lc η y) '' H₁)}) atTop (𝓝 0)) ∧
        (∀ ε > (0 : ℝ), Tendsto (fun n => gaussianField P.μ0
          {y | ε ≤ Metric.infDist (S n (fieldData x n y)).2 (AsymptoticStats.argmaxSet Lc H₁ y)}) atTop (𝓝 0)) := by
  have hUn : P.U ∈ 𝓝 P.θ0 := by
    obtain ⟨ε, hε, hU⟩ := hΘU
    exact Metric.mem_nhds_iff.2 ⟨ε, hε, fun θ' h =>
      hU P.θ0 (mem_of_mem_nhds hΘ) θ' (by rwa [Metric.mem_ball, dist_eq_norm] at h)⟩
  have hHc : IsCompact H := hAllH.1.2.2.2.2.1
  have hEq : AsymptoticStats.AsymEquicontInProb (Pb (𝓜g).E (𝓜g).E.η₀) (fun n η ω => (𝓜g).E.L n 0 η ω) H := by
    rcases hHi with hHi | hHs
    · exact P.asymEquicont_L_model hx hJ hD hxD hAllH hHi
    · intro ε hε γ _
      refine ⟨1, one_pos, Eventually.of_forall fun n => le_of_eq_of_le ?_ bot_le⟩
      refine measure_mono_null (fun ω hω => ?_) measure_empty
      obtain ⟨η, hη, η', hη', -, hle⟩ := hω
      rw [hHs hη hη', sub_self, abs_zero] at hle
      exact absurd hle (not_le.2 hε)
  have hy : ∀ n, Measurable (fieldData x n) := measurable_fieldData x
  have hlaw : ∀ n, (gaussianField P.μ0).map (fieldData x n) = Pb (𝓜g).E (𝓜g).E.η₀ n := P.law0 K x hx
  have hEqF : AsymptoticStats.AsymEquicontInProb (Ω := fun _ => Ed → ℝ) (fun _ => gaussianField P.μ0)
      (fun n η y => (𝓜g).E.L n 0 η (fieldData x n y)) H := by
    intro ε hε γ hγ
    obtain ⟨δ, hδ, hK'⟩ := hEq ε hε γ hγ
    exact ⟨δ, hδ, hK'.mono fun n hn => (measure_preimage_le_of_map hy hlaw n
      {ω | ∃ η ∈ H, ∃ η' ∈ H, dist η η' < δ ∧ ε ≤ |(𝓜g).E.L n 0 η ω - (𝓜g).E.L n 0 η' ω|}).trans hn⟩
  have hfd := P1ScoreFamily.dense_of hK hxD hd
  have hpt : ∀ η ∈ H, TendstoInMeasure (gaussianField P.μ0) (fun n y => (𝓜g).E.L n 0 η (fieldData x n y)) atTop
      (fieldLogLik P.μ0 Dset (P.Qf η)) := by
    intro η hη
    have := P.Qf_prob η
    exact (AsymptoticStats.field_lk_i P.μ0 Dset (fun n => fieldDesign (x n)) hfd.subset hfd.2 (P.Qf η)
      (he η hη)).congr_left fun n => (P.L_eq_field hx n η).symm
  have hmeas : ∀ η ∈ H, Measurable (fieldLogLik P.μ0 Dset (P.Qf η)) :=
    fun η _ => AsymptoticStats.measurable_fieldLogLik _ _ _
  obtain ⟨Lc, hae, hm, hc'⟩ := hEqF.exists_continuous_version hpt hmeas
  refine ⟨Lc, hae, ⟨hm, hc'⟩, ?_, fun H₁ hAll S hS => ?_⟩
  · refine AsymptoticStats.unifConvP_of_pointwise (Ω := fun _ => Ed → ℝ) (P := fun _ => gaussianField P.μ0)
      (X := fun n η y => (𝓜g).E.L n 0 η (fieldData x n y)) (Y := fun _ => Lc) hHc (fun η hη ε hε => ?_) hEqF
      (AsymptoticStats.asymEquicontInProb_const hHc hm hc')
    refine ((tendstoInMeasure_iff_dist.1 (hpt η hη)) ε hε).congr fun n => measure_congr ?_
    filter_upwards [hae η] with y h1
    show (ε ≤ dist ((𝓜g).E.L n 0 η (fieldData x n y)) (fieldLogLik P.μ0 Dset (P.Qf η) y)) ↔
      (ε ≤ |(𝓜g).E.L n 0 η (fieldData x n y) - Lc η y|)
    rw [Real.dist_eq, h1]
  set M' := P.model K x hx Θ Dset (P.fieldOc K x hx Dset Lc) (P.trG K x hx) (P.klG K x hx) (P.klM' K x hx)
  have hL : P1FieldLink P.μ0 M' Dset x P.Qf Lc := P.fieldLink hx hK hxD hae
  have hinfo' : InfoAss M' := hinfo
  have hΓ : GammaLink M' := fun n => P.info_scale K x hx (P.Δn K x hx) n P.η0
  have hnorm : Norming M' := info_norming M' hΓ (fun _ _ => rfl) (fun n => CovData.info_posSemidef _ n _)
    (P.Jm_tendsto hKt hγd) hinfo'
  have hd3 : LkD3 M'.E M'.R := P.lkD3_model hx hJ hD hxD hK hUn hKt hγd hinfo'
  have hrate : LkRate M'.E M'.R := P.lkRate_model hx hJ hD hxD hK hUn hKt hγd hinfo'
    (P.contig_model hx hD hxD hK hΘ hΘU hnorm)
  exact (p1FieldJoint_at_53y (M := M') hL hd3 hrate hd he hAll hEq ⟨hm, hc'⟩ S hS).2

end FieldJoint

end P1ScoreFamily

end MLEJets.Bridge

namespace MLEJets.Bridge.P1ScoreLocal'

open MeasureTheory Filter Topology Set Real Matrix GaussianLean GaussianLean.Skeleton.LK Metric ProbabilityTheory
open MLEJets.GdmleR53y MLEJets.Bridge.GdklR53y MLEJets.MlRenormR53y

variable {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {d q : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

set_option maxHeartbeats 4000000 in
/-- Common part of `thm:gdmle`(a), (b) on the model of `cor_verify_a_paper`: limits of the normings and informations,
the hypotheses of the likelihood theorem for every closed nonempty `H₁ ⊆ H`, the score bound, and the expansion and
limit law of every maximiser over `Θ × H₁` under every `P_{ϑ₀,η}`, `η ∈ H`, in the paper's norming. -/
theorem gdmle_core_55e (P : P1ScoreLocal' (q + 1) N d) [Nontrivial (EuclideanSpace ℝ (Fin d))]
    {R : ℝ} (hR : 0 < R) (hd : 0 < d)
    {x : ∀ n, Fin n → E} (hx : ∀ n, Function.Injective (x n)) {Dset : Set E}
    {lo hi : Fin (q + 1) → ℝ} (hbox : ∀ a, lo a < P.θ0 a ∧ P.θ0 a < hi a) (hΘU : Icc lo hi ⊆ P.U)
    (hC2 : P.ScoreC2)
    (hD : Bornology.IsBounded Dset) (hfr : volume (frontier Dset) = 0) (hvol : 0 < (volume (closure Dset)).toReal)
    (hxD : ∀ n j, x n j ∈ Dset) (hdes : Part1Lower.AssDesign Dset x)
    (hu : ∀ ω, P.Dℓ P.θ0 P.η0 ω (Pi.single 0 1) = 1) (hγ0 : P.γ 0 = 0)
    (hγ : ∀ j : Fin q, P.γ j.succ = (d : ℝ) / 2)
    (hdiff : ∀ j : Fin q, Differentiable ℝ fun ω => P.Dℓ P.θ0 P.η0 ω (Pi.single j.succ 1)) {Cg : ℝ}
    (hgrad : ∀ (j : Fin q) ω, ‖fderiv ℝ (fun ω => P.Dℓ P.θ0 P.η0 ω (Pi.single j.succ 1)) ω‖ ≤
      Cg * GaussianLean.R1.wP ((d : ℝ) / 2 + 1) ω)
    {Cω ρ1 : ℝ} (hCω : 0 ≤ Cω) (hℓd : ∀ ω, ρ1 ≤ ‖ω‖ → DifferentiableAt ℝ (P.ℓ P.θ0 P.η0) ω)
    (hℓb : ∀ ω, ρ1 ≤ ‖ω‖ → ‖fderiv ℝ (P.ℓ P.θ0 P.η0) ω‖ ≤ Cω / (1 + ‖ω‖))
    {σ : Fin q → E → ℝ} {M : ℝ} (hσm : ∀ j, Measurable (σ j)) (hσb : ∀ j ω, |σ j ω| ≤ M)
    (hlim : ∀ η > 0, ∃ R : ℝ, ∀ (j : Fin q) ω, R ≤ ‖ω‖ →
      |‖ω‖ ^ ((d : ℝ) / 2) * P.Dℓ P.θ0 P.η0 ω (Pi.single j.succ 1) - Part1Lower.dirN (σ j) ω| ≤ η)
    (hA : (Part1Lower.gramDir σ).PosDef)
    (G : (Fin q → ℝ) → E → ℝ) (hfac : ∀ ϑ ∈ Icc lo hi, ∀ ω, P.ℓ ϑ P.η0 ω = ϑ 0 + G (Fin.tail ϑ) ω)
    [FiniteDimensional ℝ N] [MeasurableSpace N] [BorelSpace N]
    {H : Set N} (hH : H ⊆ P.H') (hHR : H ⊆ Metric.ball P.η0 R) (hHc : IsCompact H) (hHv : Convex ℝ H)
    (hη₀ : P.η0 ∈ H) (hint : (intrinsicInterior ℝ H).Nonempty) :
    let Pe := (P1ScoreLocal.retΘ P.toLocal isCompact_Icc (convex_Icc lo hi) hΘU
      (mem_of_mem_nhds (box_nhds hbox))).extend R hR
    let M := P1ScoreFamily.model Pe (fun n => n + 1) (fun n => x (n + 1)) (fun n => hx (n + 1)) (Icc lo hi) Dset
      (P1ScoreFamily.fieldO Pe (fun n => n + 1) (fun n => x (n + 1)) (fun n => hx (n + 1)) Dset)
      (P1ScoreFamily.trG Pe (fun n => n + 1) (fun n => x (n + 1)) (fun n => hx (n + 1)))
      (P1ScoreFamily.klG Pe (fun n => n + 1) (fun n => x (n + 1)) (fun n => hx (n + 1)))
      (P1ScoreFamily.klM' Pe (fun n => n + 1) (fun n => x (n + 1)) (fun n => hx (n + 1)))
    let cD := 2 * ((volume (closure Dset)).toReal / (2 * d * (2 * π) ^ d))
    let Γ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ :=
      (gdlanGamma (Part1Lower.gramDir σ)).submatrix (finSuccEquiv q) (finSuccEquiv q)
    let g : ℕ → Fin (q + 1) → ℝ := fun n a => gdlanDelta cD (Part1Lower.gramDir σ) (n + 1) (finSuccEquiv q a)
    Γ.PosDef ∧ (∀ a, Tendsto (fun n => M.Δ n a / g n a) atTop (𝓝 1)) ∧
    (∀ η ∈ H, Tendsto (fun n => M.E.Γ n η) atTop (𝓝 Γ)) ∧ InfoAss M ∧ Norming M ∧
    (Dset ⊆ closure (interior Dset) → M.Dense) ∧
    AsymptoticStats.BddP (Pb M.E M.E.η₀) (fun n ω => ‖M.E.Z n M.E.η₀ ω‖) ∧
    ∀ H₁ : Set N, H₁ ⊆ H → IsClosed H₁ → H₁.Nonempty → AllHyp M.E M.R M.Uθ M.𝒰θ H H₁ ∧
      ∀ S : ∀ n, EuclideanSpace ℝ (Fin (n + 1)) → (Fin (q + 1) → ℝ) × N,
      MaxSel M.E.L (Pb M.E M.E.η₀) M.Uθ H₁ S →
      ∀ η ∈ H,
      letI : ∀ n, IsProbabilityMeasure (Pb M.E η n) := fun n =>
        (CovData.isCovExper_toExper _).isProbabilityMeasure_all n 0 η
      -- the expansion, for every maximiser (outer probability)
      AsymptoticStats.ConvP (Pb M.E η) (fun n ω =>
        ‖(fun a => (p3Loc P.θ0 (M.Δ n) (S n ω).1 a - P.θ0 a) / g n a) -
          Γ⁻¹ *ᵥ (fun a => (g n a / M.Δ n a) * M.E.Z n η ω a)‖) ∧
      -- the limit law, for a measurable one
      ((∀ n, Measurable fun ω => (S n ω).1) →
        TendstoInDistribution (fun n ω => WithLp.toLp 2 (fun a => (p3Loc P.θ0 (M.Δ n) (S n ω).1 a - P.θ0 a) / g n a))
          atTop id (Pb M.E η) (multivariateGaussian 0 Γ⁻¹)) := by
  intro Pe M cD Γ g
  obtain ⟨hττ, hconv, hinfo, hid, hML, hField⟩ := P.cor_verify_a_paper hR hd hx hbox hΘU hC2 hD hfr hvol hxD hdes
    hu hγ0 hγ hdiff hgrad hCω hℓd hℓb hσm hσb hlim hA G hfac hH hHR hHc hHv hη₀ hint hη₀
  set f := finSuccEquiv q
  set A := Part1Lower.gramDir σ
  have hΓpd : Γ.PosDef := (gdlanGamma_posDef A hA (Part1Lower.gramDir_symm σ)).submatrix f.injective
  have hΓdiag : ∀ a, Γ a a = 1 := fun a => gdlanGamma_diag_53y hA (f a)
  -- the model's information and norming along `n ↦ n + 1`
  have hconv' : ∀ a b, Tendsto (fun n => g n a * M.I n a b * g n b) atTop (𝓝 (Γ a b)) :=
    fun a b => (hconv a b).comp (tendsto_add_atTop_nat 1)
  have hgpos : ∀ a, ∀ᶠ n in atTop, 0 < g n a ∧ 0 < M.I n a a := by
    intro a
    have h := hconv' a a
    rw [hΓdiag] at h
    filter_upwards [h.eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with n hn
    have hg0 : 0 ≤ g n a := gdlanDelta_nonneg_53y cD A (n + 1) (f a)
    have hg : 0 < g n a := by
      rcases hg0.lt_or_eq with h' | h'
      · exact h'
      · rw [← h'] at hn; simp at hn
    refine ⟨hg, ?_⟩
    by_contra hI; replace hI := not_lt.1 hI
    have : g n a * M.I n a a * g n a ≤ 0 := by
      have := mul_nonpos_of_nonneg_of_nonpos hg.le hI; nlinarith
    linarith
  have hΔeq : ∀ n a, M.Δ n a = 1 / √(M.I n a a) := fun n a => rfl
  -- `ρₙ = Δ/Δₙ → 1`
  have hρ : ∀ a, Tendsto (fun n => M.Δ n a / g n a) atTop (𝓝 1) := by
    intro a
    have h := hconv' a a
    rw [hΓdiag] at h
    have h2 : Tendsto (fun n => 1 / √(g n a * M.I n a a * g n a)) atTop (𝓝 (1 / √1)) :=
      tendsto_const_nhds.div ((Real.continuous_sqrt.tendsto 1).comp h) (by simp)
    rw [Real.sqrt_one, div_one] at h2
    refine h2.congr' ((hgpos a).mono fun n hn => ?_)
    obtain ⟨hg, hI⟩ := hn
    show _ = M.Δ n a / g n a
    rw [hΔeq, show g n a * M.I n a a * g n a = g n a ^ 2 * M.I n a a by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hg.le]
    field_simp
  -- `Γₙ = diag(Δ) Iₙ diag(Δ) → Γ`
  have hΓlink : ∀ n, M.E.Γ n M.E.η₀ = diagonal (M.Δ n) * M.I n * diagonal (M.Δ n) :=
    fun n => Pe.info_scale (fun n => n + 1) (fun n => x (n + 1)) (fun n => hx (n + 1))
      (Pe.Δn (fun n => n + 1) (fun n => x (n + 1)) (fun n => hx (n + 1))) n Pe.η0
  have hΓn : Tendsto (fun n => M.E.Γ n M.E.η₀) atTop (𝓝 Γ) := by
    refine tendsto_pi_nhds.2 fun a => tendsto_pi_nhds.2 fun b => ?_
    have h := ((hρ a).mul (hconv' a b)).mul (hρ b)
    rw [one_mul, mul_one] at h
    refine h.congr' (((hgpos a).and (hgpos b)).mono fun n hn => ?_)
    obtain ⟨⟨hga, -⟩, ⟨hgb, -⟩⟩ := hn
    show _ = (M.E.Γ n M.E.η₀) a b
    rw [hΓlink, Matrix.mul_diagonal, Matrix.diagonal_mul]
    field_simp
  have hdet : IsUnit Γ.det := isUnit_iff_ne_zero.2 hΓpd.det_pos.ne'
  -- (c1) on `H`: `Γₙ(η) - Γₙ(η₀) → 0`
  have hΘc : IsCompact (Icc lo hi) := isCompact_Icc
  have hΘcv : Convex ℝ (Icc lo hi) := convex_Icc lo hi
  have hΘ : Icc lo hi ∈ 𝓝 P.θ0 := box_nhds hbox
  set K : ℕ → ℕ := fun n => n + 1
  set x' : ∀ n, Fin (K n) → E := fun n => x (n + 1)
  have hx' : ∀ n, Function.Injective (x' n) := fun n => hx (n + 1)
  have hxD' : ∀ n j, x' n j ∈ Dset := fun n j => hxD (n + 1) j
  have hΘU' := P.toLocal.retΘ_margin hΘc hΘcv hΘU (mem_of_mem_nhds hΘ)
  have hKt : Tendsto K atTop atTop := tendsto_add_atTop_nat 1
  have hK : ∀ n, 1 ≤ K n := fun n => Nat.le_add_left 1 n
  have hγd : ∀ a : Fin (q + 1), 2 * Pe.γ a ≤ d := fun a => by
    refine Fin.cases ?_ (fun j => ?_) a
    · show 2 * P.γ 0 ≤ d
      rw [hγ0, mul_zero]; exact Nat.cast_nonneg d
    · show 2 * P.γ j.succ ≤ d
      rw [hγ j]; have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith
  have hH' : H ⊆ Pe.H' := fun η hη => ⟨hH hη, hHR hη⟩
  have hinfo' : InfoAss (P1ScoreFamily.model Pe K x' hx' (Icc lo hi) Dset (P1ScoreFamily.fieldOt Pe K x' hx' Dset)
      (P1ScoreFamily.trG Pe K x' hx') (P1ScoreFamily.klG Pe K x' hx') (P1ScoreFamily.klM' Pe K x' hx')) := hinfo
  have hF := Pe.fieldThm_t hx' hD hxD' hK hΘ hΘU' hKt hγd hinfo'
  have hlan := genlan_P1Score_model Pe hx' hD hxD' hK hΘ hΘU' hF hKt hγd hinfo' (H₂ := H) (Hc := H)
    ⟨hHc, hHv, subset_rfl, hH'⟩ hη₀
  have hΓall : ∀ η ∈ H, Tendsto (fun n => M.E.Γ n η) atTop (𝓝 Γ) := by
    intro η hη
    have hc1 : ∀ i j, Tendsto (fun n => M.E.Γ n η i j - M.E.Γ n M.E.η₀ i j) atTop (𝓝 0) := (hlan.2.1 η hη).1
    have hΓη : Tendsto (fun n => M.E.Γ n η) atTop (𝓝 Γ) := by
      refine tendsto_pi_nhds.2 fun a => tendsto_pi_nhds.2 fun b => ?_
      have h := (hc1 a b).add (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hΓn a) b)
      rw [zero_add] at h
      exact h.congr fun n => by ring
    exact hΓη
  have hJ := P.jointC2_extend hC2 (P1ScoreLocal.retΘ (P1ScoreLocal'.toLocal P) hΘc hΘcv hΘU (mem_of_mem_nhds hΘ)) hR
  have hUn : Pe.U ∈ 𝓝 Pe.θ0 := hJ.1.mem_nhds Pe.θ0_mem
  have hΓL : GammaLink M := fun n => Pe.info_scale K x' hx' (Pe.Δn K x' hx') n Pe.η0
  have hnorm : Norming M := info_norming M hΓL (fun _ _ => rfl) (fun n => CovData.info_posSemidef _ n _)
    (Pe.Jm_tendsto hKt hγd) hinfo
  have hV := Pe.verifyLemma_model hx' (O := Pe.fieldO K x' hx' Dset) (trE2 := Pe.trG K x' hx')
    (kl₁ := Pe.klG K x' hx') (kl₂ := Pe.klM' K x' hx') hD hxD' hK hΘ hΘU'
  have hKL := P1ScoreFamily.klComparable_model Pe K x' hx' (Icc lo hi) Dset (Pe.fieldO K x' hx' Dset)
  have hX := CovData.isCovExper_toExper ((Pe.cov K x' (Pe.Δn K x' hx')).toCovData hx' (fun _ _ _ _ => Real.exp_pos _)
    (Pe.DrE (Pe.Δn K x' hx')))
  have hd3 : LkD3 M.E M.R := Pe.lkD3_model hx' hJ hD hxD' hK hUn hKt hγd hinfo
  have hrate : LkRate M.E M.R := Pe.lkRate_model hx' hJ hD hxD' hK hUn hKt hγd hinfo
    (Pe.contig_model hx' hD hxD' hK hΘ hΘU' hnorm)
  have hd1 : LkD1 M.E M.R := lkD1_of_cov hX hd3 hrate
  have hAll : ∀ H₁ : Set N, H₁ ⊆ H → IsClosed H₁ → H₁.Nonempty → AllHyp M.E M.R M.Uθ M.𝒰θ H H₁ :=
    fun H₁ h1 h2 h3 => allHyp_of_verify M hV hKL hid hH' h1 h2 h3 Pe.ellipP Pe.scoreP hnorm
  have hAllH := hAll H subset_rfl hHc.isClosed ⟨_, hη₀⟩
  have hZ : AsymptoticStats.BddP (Pb M.E M.E.η₀) (fun n ω => ‖M.E.Z n M.E.η₀ ω‖) := by
    obtain ⟨c, K', -, hev⟩ := hnorm.1
    exact bddP_score_of_cov hX (hev.mono fun n hn x => (hn x).2)
  refine ⟨hΓpd, hρ, hΓall, hinfo, hnorm, fun hDint => dense_of_assDesign_53y hd hdes hDint, hZ,
    fun H₁ hH₁H hH₁c hH₁n => ⟨hAll H₁ hH₁H hH₁c hH₁n, fun S hS η hη => ?_⟩⟩
  have hS0 : MaxSel (fun n u η ω => M.E.L n u η ω + (fun (_ : ℕ) (_ : Fin (q + 1) → ℝ) (_ : N) => (0 : ℝ)) n u η)
      (Pb M.E M.E.η₀) M.Uθ H₁ S := by simpa only [add_zero] using hS
  have hexp0 : ExpandsUnder M.E (fun n ω => (S n ω).1) M.E.η₀ M.E.η₀ :=
    hd1 _ _ H H₁ (hAll H₁ hH₁H hH₁c hH₁n) _
      ⟨⟨0, fun _ _ _ _ _ => by simp⟩, fun T ε hε => Eventually.of_forall fun n u v _ _ η _ => by
        simp only [sub_self, abs_zero]; positivity⟩ S hS0
  obtain ⟨hE1, hE2⟩ := Pe.expandAttain_model_55e hx' (Θ := Icc lo hi) (Dset := Dset)
    (O := Pe.fieldO K x' hx' Dset) (trE2 := Pe.trG K x' hx') (kl₁ := Pe.klG K x' hx') (kl₂ := Pe.klM' K x' hx')
    hD hxD' hK hΘ hΘU' hKt hγd hinfo hHc hHv hη₀ hH' (fun η hη => hAllH.hypC hη) hη
  obtain ⟨h1, h2⟩ := MLEJets.MlRenormR55e.ml_renorm_all_55e M.E η
    (fun n v => (CovData.isCovExper_toExper _).isProbabilityMeasure_all n v _)
    hΓpd hρ hΓn (hΓall η hη) (fun n => measurable_score_55e hX n η) hE2 (fun n ω => (S n ω).1) (hE1 _ hexp0)
  have hcoord : ∀ n ω, (fun a => (p3Loc P.θ0 (M.Δ n) (S n ω).1 a - P.θ0 a) / g n a) =
      fun a => M.Δ n a / g n a * (S n ω).1 a := by
    intro n ω; funext a
    simp only [p3Loc, Pi.add_apply]
    rw [add_sub_cancel_left, mul_div_right_comm]
  refine ⟨h1.congr_abs (Eventually.of_forall fun n => ae_of_all _ fun ω => ?_), fun hSm => ?_⟩
  · rw [hcoord]
    simp only [inv_div]
  · have e : (fun n ω => WithLp.toLp 2 (fun a => (p3Loc P.θ0 (M.Δ n) (S n ω).1 a - P.θ0 a) / g n a)) =
        fun n ω => WithLp.toLp 2 (fun a => M.Δ n a / g n a * (S n ω).1 a) := by
      funext n ω; rw [hcoord]
    rw [e]
    exact h2 hSm

set_option maxHeartbeats 4000000 in
/-- **`thm:gdmle`(a), paper form** (see the module docstring): every maximiser `ϑ̂ = ϑ₀ + Δû` of the likelihood of
`(Y(t))_{t∈Tₙ}` over `Θ = [lo, hi]` (the model at `η₀`; no nuisance) satisfies
`Δₙ⁻¹(ϑ̂ - ϑ₀) = Γ⁻¹Zₙ + o_P(1)` with no measurability premise, and `⇒ N(0,Γ⁻¹)` when it is measurable. -/
theorem thm_gdmle_a_paper_55e (P : P1ScoreLocal' (q + 1) N d) [Nontrivial (EuclideanSpace ℝ (Fin d))]
    {R : ℝ} (hR : 0 < R) (hd : 0 < d)
    {x : ∀ n, Fin n → E} (hx : ∀ n, Function.Injective (x n)) {Dset : Set E}
    {lo hi : Fin (q + 1) → ℝ} (hbox : ∀ a, lo a < P.θ0 a ∧ P.θ0 a < hi a) (hΘU : Icc lo hi ⊆ P.U)
    (hC2 : P.ScoreC2)
    (hD : Bornology.IsBounded Dset) (hfr : volume (frontier Dset) = 0) (hvol : 0 < (volume (closure Dset)).toReal)
    (hxD : ∀ n j, x n j ∈ Dset) (hdes : Part1Lower.AssDesign Dset x)
    (hu : ∀ ω, P.Dℓ P.θ0 P.η0 ω (Pi.single 0 1) = 1) (hγ0 : P.γ 0 = 0)
    (hγ : ∀ j : Fin q, P.γ j.succ = (d : ℝ) / 2)
    (hdiff : ∀ j : Fin q, Differentiable ℝ fun ω => P.Dℓ P.θ0 P.η0 ω (Pi.single j.succ 1)) {Cg : ℝ}
    (hgrad : ∀ (j : Fin q) ω, ‖fderiv ℝ (fun ω => P.Dℓ P.θ0 P.η0 ω (Pi.single j.succ 1)) ω‖ ≤
      Cg * GaussianLean.R1.wP ((d : ℝ) / 2 + 1) ω)
    {Cω ρ1 : ℝ} (hCω : 0 ≤ Cω) (hℓd : ∀ ω, ρ1 ≤ ‖ω‖ → DifferentiableAt ℝ (P.ℓ P.θ0 P.η0) ω)
    (hℓb : ∀ ω, ρ1 ≤ ‖ω‖ → ‖fderiv ℝ (P.ℓ P.θ0 P.η0) ω‖ ≤ Cω / (1 + ‖ω‖))
    {σ : Fin q → E → ℝ} {M : ℝ} (hσm : ∀ j, Measurable (σ j)) (hσb : ∀ j ω, |σ j ω| ≤ M)
    (hlim : ∀ η > 0, ∃ R : ℝ, ∀ (j : Fin q) ω, R ≤ ‖ω‖ →
      |‖ω‖ ^ ((d : ℝ) / 2) * P.Dℓ P.θ0 P.η0 ω (Pi.single j.succ 1) - Part1Lower.dirN (σ j) ω| ≤ η)
    (hA : (Part1Lower.gramDir σ).PosDef)
    (G : (Fin q → ℝ) → E → ℝ) (hfac : ∀ ϑ ∈ Icc lo hi, ∀ ω, P.ℓ ϑ P.η0 ω = ϑ 0 + G (Fin.tail ϑ) ω)
    [FiniteDimensional ℝ N] [MeasurableSpace N] [BorelSpace N] :
    let Pe := (P1ScoreLocal.retΘ P.toLocal isCompact_Icc (convex_Icc lo hi) hΘU
      (mem_of_mem_nhds (box_nhds hbox))).extend R hR
    let M := P1ScoreFamily.model Pe (fun n => n + 1) (fun n => x (n + 1)) (fun n => hx (n + 1)) (Icc lo hi) Dset
      (P1ScoreFamily.fieldO Pe (fun n => n + 1) (fun n => x (n + 1)) (fun n => hx (n + 1)) Dset)
      (P1ScoreFamily.trG Pe (fun n => n + 1) (fun n => x (n + 1)) (fun n => hx (n + 1)))
      (P1ScoreFamily.klG Pe (fun n => n + 1) (fun n => x (n + 1)) (fun n => hx (n + 1)))
      (P1ScoreFamily.klM' Pe (fun n => n + 1) (fun n => x (n + 1)) (fun n => hx (n + 1)))
    let cD := 2 * ((volume (closure Dset)).toReal / (2 * d * (2 * π) ^ d))
    let Γ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ :=
      (gdlanGamma (Part1Lower.gramDir σ)).submatrix (finSuccEquiv q) (finSuccEquiv q)
    let g : ℕ → Fin (q + 1) → ℝ := fun n a => gdlanDelta cD (Part1Lower.gramDir σ) (n + 1) (finSuccEquiv q a)
    Γ.PosDef ∧
    ∀ uh : ∀ n, EuclideanSpace ℝ (Fin (n + 1)) → Fin (q + 1) → ℝ,
    -- `û` maximises the likelihood over (the local image `M.Uθ` of) `Θ`, with outer probability tending to one
    Tendsto (fun n => Pb M.E M.E.η₀ n {ω | ¬ (uh n ω ∈ M.Uθ n ∧
      ∀ u ∈ M.Uθ n, M.E.L n u M.E.η₀ ω ≤ M.E.L n (uh n ω) M.E.η₀ ω)}) atTop (𝓝 0) →
    letI : ∀ n, IsProbabilityMeasure (Pb M.E M.E.η₀ n) := fun n =>
      (CovData.isCovExper_toExper _).isProbabilityMeasure_all n 0 M.E.η₀
    -- the expansion, for every maximiser (outer probability)
    AsymptoticStats.ConvP (Pb M.E M.E.η₀) (fun n ω =>
      ‖(fun a => (p3Loc P.θ0 (M.Δ n) (uh n ω) a - P.θ0 a) / g n a) -
        Γ⁻¹ *ᵥ (fun a => (g n a / M.Δ n a) * M.E.Z n M.E.η₀ ω a)‖) ∧
    -- the limit law, for a measurable one
    ((∀ n, Measurable (uh n)) →
      TendstoInDistribution (fun n ω => WithLp.toLp 2 (fun a => (p3Loc P.θ0 (M.Δ n) (uh n ω) a - P.θ0 a) / g n a))
        atTop id (Pb M.E M.E.η₀) (multivariateGaussian 0 Γ⁻¹)) := by
  intro Pe M cD Γ g
  obtain ⟨hΓpd, -, -, -, -, -, -, hcore⟩ := P.gdmle_core_55e hR hd hx hbox hΘU hC2 hD hfr hvol hxD hdes
    hu hγ0 hγ hdiff hgrad hCω hℓd hℓb hσm hσb hlim hA G hfac
    (H := {P.η0}) (singleton_subset_iff.2 P.η0_mem) (singleton_subset_iff.2 (mem_ball_self hR)) isCompact_singleton
    (convex_singleton _) rfl (by rw [intrinsicInterior_singleton]; exact singleton_nonempty _)
  refine ⟨hΓpd, fun uh huh => ?_⟩
  refine (hcore {P.η0} subset_rfl isClosed_singleton (singleton_nonempty _)).2 (fun n ω => (uh n ω, P.η0)) ?_ P.η0 rfl
  refine huh.congr fun n => ?_
  congr 1
  ext ω
  simp only [mem_ofPred_eq, GaussianLean.Skeleton.LK.IsMaxOn, mem_singleton_iff, forall_eq, true_and]
  exact Iff.rfl

set_option maxHeartbeats 4000000 in
/-- **`thm:gdmle`(b), second clause, paper form**: "(a) with the nuisance held at any `η* ∈ H`, under every
`P_{ϑ₀,η}`" is the case `H₁ = {η*}`; proved for every closed nonempty `H₁ ⊆ H`. The expansion holds for every maximiser
(outer probability); measurability is a premise of the limit law only. -/
theorem thm_gdmle_b2_paper_55e (P : P1ScoreLocal' (q + 1) N d) [Nontrivial (EuclideanSpace ℝ (Fin d))]
    {R : ℝ} (hR : 0 < R) (hd : 0 < d)
    {x : ∀ n, Fin n → E} (hx : ∀ n, Function.Injective (x n)) {Dset : Set E}
    {lo hi : Fin (q + 1) → ℝ} (hbox : ∀ a, lo a < P.θ0 a ∧ P.θ0 a < hi a) (hΘU : Icc lo hi ⊆ P.U)
    (hC2 : P.ScoreC2)
    (hD : Bornology.IsBounded Dset) (hfr : volume (frontier Dset) = 0) (hvol : 0 < (volume (closure Dset)).toReal)
    (hxD : ∀ n j, x n j ∈ Dset) (hdes : Part1Lower.AssDesign Dset x)
    (hu : ∀ ω, P.Dℓ P.θ0 P.η0 ω (Pi.single 0 1) = 1) (hγ0 : P.γ 0 = 0)
    (hγ : ∀ j : Fin q, P.γ j.succ = (d : ℝ) / 2)
    (hdiff : ∀ j : Fin q, Differentiable ℝ fun ω => P.Dℓ P.θ0 P.η0 ω (Pi.single j.succ 1)) {Cg : ℝ}
    (hgrad : ∀ (j : Fin q) ω, ‖fderiv ℝ (fun ω => P.Dℓ P.θ0 P.η0 ω (Pi.single j.succ 1)) ω‖ ≤
      Cg * GaussianLean.R1.wP ((d : ℝ) / 2 + 1) ω)
    {Cω ρ1 : ℝ} (hCω : 0 ≤ Cω) (hℓd : ∀ ω, ρ1 ≤ ‖ω‖ → DifferentiableAt ℝ (P.ℓ P.θ0 P.η0) ω)
    (hℓb : ∀ ω, ρ1 ≤ ‖ω‖ → ‖fderiv ℝ (P.ℓ P.θ0 P.η0) ω‖ ≤ Cω / (1 + ‖ω‖))
    {σ : Fin q → E → ℝ} {M : ℝ} (hσm : ∀ j, Measurable (σ j)) (hσb : ∀ j ω, |σ j ω| ≤ M)
    (hlim : ∀ η > 0, ∃ R : ℝ, ∀ (j : Fin q) ω, R ≤ ‖ω‖ →
      |‖ω‖ ^ ((d : ℝ) / 2) * P.Dℓ P.θ0 P.η0 ω (Pi.single j.succ 1) - Part1Lower.dirN (σ j) ω| ≤ η)
    (hA : (Part1Lower.gramDir σ).PosDef)
    (G : (Fin q → ℝ) → E → ℝ) (hfac : ∀ ϑ ∈ Icc lo hi, ∀ ω, P.ℓ ϑ P.η0 ω = ϑ 0 + G (Fin.tail ϑ) ω)
    [FiniteDimensional ℝ N] [MeasurableSpace N] [BorelSpace N]
    {H : Set N} (hH : H ⊆ P.H') (hHR : H ⊆ Metric.ball P.η0 R) (hHc : IsCompact H) (hHv : Convex ℝ H)
    (hη₀ : P.η0 ∈ H) (hint : (intrinsicInterior ℝ H).Nonempty) :
    let Pe := (P1ScoreLocal.retΘ P.toLocal isCompact_Icc (convex_Icc lo hi) hΘU
      (mem_of_mem_nhds (box_nhds hbox))).extend R hR
    let M := P1ScoreFamily.model Pe (fun n => n + 1) (fun n => x (n + 1)) (fun n => hx (n + 1)) (Icc lo hi) Dset
      (P1ScoreFamily.fieldO Pe (fun n => n + 1) (fun n => x (n + 1)) (fun n => hx (n + 1)) Dset)
      (P1ScoreFamily.trG Pe (fun n => n + 1) (fun n => x (n + 1)) (fun n => hx (n + 1)))
      (P1ScoreFamily.klG Pe (fun n => n + 1) (fun n => x (n + 1)) (fun n => hx (n + 1)))
      (P1ScoreFamily.klM' Pe (fun n => n + 1) (fun n => x (n + 1)) (fun n => hx (n + 1)))
    let cD := 2 * ((volume (closure Dset)).toReal / (2 * d * (2 * π) ^ d))
    let Γ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ :=
      (gdlanGamma (Part1Lower.gramDir σ)).submatrix (finSuccEquiv q) (finSuccEquiv q)
    let g : ℕ → Fin (q + 1) → ℝ := fun n a => gdlanDelta cD (Part1Lower.gramDir σ) (n + 1) (finSuccEquiv q a)
    ∀ H₁ : Set N, H₁ ⊆ H → IsClosed H₁ → H₁.Nonempty →
      ∀ S : ∀ n, EuclideanSpace ℝ (Fin (n + 1)) → (Fin (q + 1) → ℝ) × N,
      MaxSel M.E.L (Pb M.E M.E.η₀) M.Uθ H₁ S →
      ∀ η ∈ H,
      letI : ∀ n, IsProbabilityMeasure (Pb M.E η n) := fun n =>
        (CovData.isCovExper_toExper _).isProbabilityMeasure_all n 0 η
      -- the expansion, for every maximiser (outer probability)
      AsymptoticStats.ConvP (Pb M.E η) (fun n ω =>
        ‖(fun a => (p3Loc P.θ0 (M.Δ n) (S n ω).1 a - P.θ0 a) / g n a) -
          Γ⁻¹ *ᵥ (fun a => (g n a / M.Δ n a) * M.E.Z n η ω a)‖) ∧
      -- the limit law, for a measurable one
      ((∀ n, Measurable fun ω => (S n ω).1) →
        TendstoInDistribution (fun n ω => WithLp.toLp 2 (fun a => (p3Loc P.θ0 (M.Δ n) (S n ω).1 a - P.θ0 a) / g n a))
          atTop id (Pb M.E η) (multivariateGaussian 0 Γ⁻¹)) := by
  intro Pe M cD Γ g H₁ h1 h2 h3
  obtain ⟨-, -, -, -, -, -, -, hcore⟩ := P.gdmle_core_55e hR hd hx hbox hΘU hC2 hD hfr hvol hxD hdes
    hu hγ0 hγ hdiff hgrad hCω hℓd hℓb hσm hσb hlim hA G hfac
    hH hHR hHc hHv hη₀ hint
  exact (hcore H₁ h1 h2 h3).2

set_option maxHeartbeats 4000000 in
/-- **`thm:gdmle`(b), first clause, paper form: the conclusions of `thm:jointmle`** for the data on the designs; see the
module docstring. `H` compact convex with nonempty interior, `D ⊆ closure(D°)`; one version `Lc` of the field
log-likelihood for all `H₁`; every closed nonempty `H₁ ⊆ H` (possibly without `η₀`), every maximiser over `Θ × H₁`. -/
theorem thm_gdmle_b1_paper_55e (P : P1ScoreLocal' (q + 1) N d) [Nontrivial (EuclideanSpace ℝ (Fin d))]
    {R : ℝ} (hR : 0 < R) (hd : 0 < d)
    {x : ∀ n, Fin n → E} (hx : ∀ n, Function.Injective (x n)) {Dset : Set E}
    {lo hi : Fin (q + 1) → ℝ} (hbox : ∀ a, lo a < P.θ0 a ∧ P.θ0 a < hi a) (hΘU : Icc lo hi ⊆ P.U)
    (hC2 : P.ScoreC2)
    (hD : Bornology.IsBounded Dset) (hfr : volume (frontier Dset) = 0) (hvol : 0 < (volume (closure Dset)).toReal)
    (hxD : ∀ n j, x n j ∈ Dset) (hdes : Part1Lower.AssDesign Dset x) (hDint : Dset ⊆ closure (interior Dset))
    (hu : ∀ ω, P.Dℓ P.θ0 P.η0 ω (Pi.single 0 1) = 1) (hγ0 : P.γ 0 = 0)
    (hγ : ∀ j : Fin q, P.γ j.succ = (d : ℝ) / 2)
    (hdiff : ∀ j : Fin q, Differentiable ℝ fun ω => P.Dℓ P.θ0 P.η0 ω (Pi.single j.succ 1)) {Cg : ℝ}
    (hgrad : ∀ (j : Fin q) ω, ‖fderiv ℝ (fun ω => P.Dℓ P.θ0 P.η0 ω (Pi.single j.succ 1)) ω‖ ≤
      Cg * GaussianLean.R1.wP ((d : ℝ) / 2 + 1) ω)
    {Cω ρ1 : ℝ} (hCω : 0 ≤ Cω) (hℓd : ∀ ω, ρ1 ≤ ‖ω‖ → DifferentiableAt ℝ (P.ℓ P.θ0 P.η0) ω)
    (hℓb : ∀ ω, ρ1 ≤ ‖ω‖ → ‖fderiv ℝ (P.ℓ P.θ0 P.η0) ω‖ ≤ Cω / (1 + ‖ω‖))
    {σ : Fin q → E → ℝ} {M : ℝ} (hσm : ∀ j, Measurable (σ j)) (hσb : ∀ j ω, |σ j ω| ≤ M)
    (hlim : ∀ η > 0, ∃ R : ℝ, ∀ (j : Fin q) ω, R ≤ ‖ω‖ →
      |‖ω‖ ^ ((d : ℝ) / 2) * P.Dℓ P.θ0 P.η0 ω (Pi.single j.succ 1) - Part1Lower.dirN (σ j) ω| ≤ η)
    (hA : (Part1Lower.gramDir σ).PosDef)
    (G : (Fin q → ℝ) → E → ℝ) (hfac : ∀ ϑ ∈ Icc lo hi, ∀ ω, P.ℓ ϑ P.η0 ω = ϑ 0 + G (Fin.tail ϑ) ω)
    [FiniteDimensional ℝ N] [MeasurableSpace N] [BorelSpace N]
    {H : Set N} (hH : H ⊆ P.H') (hHR : H ⊆ Metric.ball P.η0 R) (hHc : IsCompact H) (hHv : Convex ℝ H)
    (hη₀ : P.η0 ∈ H) (hHi : (interior H).Nonempty) :
    let Pe := (P1ScoreLocal.retΘ P.toLocal isCompact_Icc (convex_Icc lo hi) hΘU
      (mem_of_mem_nhds (box_nhds hbox))).extend R hR
    let M := P1ScoreFamily.model Pe (fun n => n + 1) (fun n => x (n + 1)) (fun n => hx (n + 1)) (Icc lo hi) Dset
      (P1ScoreFamily.fieldO Pe (fun n => n + 1) (fun n => x (n + 1)) (fun n => hx (n + 1)) Dset)
      (P1ScoreFamily.trG Pe (fun n => n + 1) (fun n => x (n + 1)) (fun n => hx (n + 1)))
      (P1ScoreFamily.klG Pe (fun n => n + 1) (fun n => x (n + 1)) (fun n => hx (n + 1)))
      (P1ScoreFamily.klM' Pe (fun n => n + 1) (fun n => x (n + 1)) (fun n => hx (n + 1)))
    let cD := 2 * ((volume (closure Dset)).toReal / (2 * d * (2 * π) ^ d))
    let Γ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ :=
      (gdlanGamma (Part1Lower.gramDir σ)).submatrix (finSuccEquiv q) (finSuccEquiv q)
    let g : ℕ → Fin (q + 1) → ℝ := fun n a => gdlanDelta cD (Part1Lower.gramDir σ) (n + 1) (finSuccEquiv q a)
    letI : ∀ n, IsProbabilityMeasure (Pb M.E M.E.η₀ n) := fun n =>
      (CovData.isCovExper_toExper _).isProbabilityMeasure_all n 0 M.E.η₀
    -- (a): the score is asymptotically independent of the field on `D`
    P1FieldIndep Pe.μ0 M.E (fun n => x (n + 1)) Dset ∧
    ∃ Lc : N → (EuclideanSpace ℝ (Fin d) → ℝ) → ℝ,
      (∀ η, Lc η =ᵐ[gaussianField Pe.μ0] AsymptoticStats.fieldLogLik Pe.μ0 Dset (Pe.Qf η)) ∧
      MLEJets.FieldRegular Lc H ∧
      -- (b): `sup_H |Lₙ - L| → 0`
      (∀ ε > (0 : ℝ), Tendsto (fun n => gaussianField Pe.μ0
        {y | ∃ η ∈ H, ε ≤ |M.E.L n 0 η (fieldData (fun n => x (n + 1)) n y) - Lc η y|}) atTop (𝓝 0)) ∧
      ∀ H₁ : Set N, H₁ ⊆ H → IsClosed H₁ → H₁.Nonempty →
        -- (b): `M = argmax_{H₁} L` nonempty and compact
        (∀ y, (AsymptoticStats.argmaxSet Lc H₁ y).Nonempty ∧ IsCompact (AsymptoticStats.argmaxSet Lc H₁ y)) ∧
        ∀ S : ∀ n, EuclideanSpace ℝ (Fin (n + 1)) → (Fin (q + 1) → ℝ) × N,
        MaxSel M.E.L (Pb M.E M.E.η₀) M.Uθ H₁ S →
        -- (a): the expansion, for every maximiser (outer probability)
        AsymptoticStats.ConvP (Pb M.E M.E.η₀) (fun n ω =>
          ‖(fun a => (p3Loc P.θ0 (M.Δ n) (S n ω).1 a - P.θ0 a) / g n a) -
            Γ⁻¹ *ᵥ (fun a => (g n a / M.Δ n a) * M.E.Z n M.E.η₀ ω a)‖) ∧
        -- (a): the limit law, for a measurable one
        ((∀ n, Measurable fun ω => (S n ω).1) →
          TendstoInDistribution (fun n ω => WithLp.toLp 2 (fun a => (p3Loc P.θ0 (M.Δ n) (S n ω).1 a - P.θ0 a) / g n a))
            atTop id (Pb M.E M.E.η₀) (multivariateGaussian 0 Γ⁻¹) ∧
          -- (a): the limit is independent of the field on `D`
          (∀ (u : Fin (q + 1) → ℝ) (s : ℝ) (V : (EuclideanSpace ℝ (Fin d) → ℝ) → ℂ) (C : ℝ),
            StronglyMeasurable[GaussianLean.fieldSigma Dset] V → (∀ y, ‖V y‖ ≤ C) →
            Tendsto (fun n => (∫ y, Complex.exp (Complex.I * ((s * ∑ a, u a *
                ((p3Loc P.θ0 (M.Δ n) (S n (fieldData (fun n => x (n + 1)) n y)).1 a - P.θ0 a) / g n a) : ℝ) : ℂ)) * V y
                ∂(gaussianField Pe.μ0)) -
              Complex.exp (-((s ^ 2 * (u ⬝ᵥ Γ⁻¹ *ᵥ u) / 2 : ℝ) : ℂ)) * ∫ y, V y ∂(gaussianField Pe.μ0)) atTop (𝓝 0))) ∧
        -- (b): `L(η̂) ≥ sup_{H₁} L - o_P(1)`
        (∀ δ > (0 : ℝ), Tendsto (fun n => gaussianField Pe.μ0
          {y | Lc (S n (fieldData (fun n => x (n + 1)) n y)).2 y + δ ≤ sSup ((fun η => Lc η y) '' H₁)})
          atTop (𝓝 0)) ∧
        -- (b): `dist(η̂, M) → 0`
        (∀ ε > (0 : ℝ), Tendsto (fun n => gaussianField Pe.μ0
          {y | ε ≤ Metric.infDist (S n (fieldData (fun n => x (n + 1)) n y)).2
            (AsymptoticStats.argmaxSet Lc H₁ y)}) atTop (𝓝 0)) ∧
        -- (b): a.s. unique maximiser `η̂_∞` ⇒ `η̂ → η̂_∞`
        (∀ einf : (EuclideanSpace ℝ (Fin d) → ℝ) → N,
          (∀ᵐ y ∂(gaussianField Pe.μ0), AsymptoticStats.argmaxSet Lc H₁ y = {einf y}) →
          TendstoInMeasure (gaussianField Pe.μ0) (fun n y => (S n (fieldData (fun n => x (n + 1)) n y)).2)
            atTop einf) := by
  intro Pe M cD Γ g
  have hint : (intrinsicInterior ℝ H).Nonempty := by
    obtain ⟨y, hy⟩ := hHi
    exact ⟨y, interior_subset_intrinsicInterior hy⟩
  obtain ⟨hΓpd, hρ, hΓall, hinfo, hnorm, hDense, hZ, hcore⟩ := P.gdmle_core_55e hR hd hx hbox hΘU hC2 hD hfr hvol hxD hdes
    hu hγ0 hγ hdiff hgrad hCω hℓd hℓb hσm hσb hlim hA G hfac
    hH hHR hHc hHv hη₀ hint
  replace hDense := hDense hDint
  have hΘc : IsCompact (Icc lo hi) := isCompact_Icc
  have hΘcv : Convex ℝ (Icc lo hi) := convex_Icc lo hi
  have hΘ : Icc lo hi ∈ 𝓝 P.θ0 := box_nhds hbox
  set K : ℕ → ℕ := fun n => n + 1
  set x' : ∀ n, Fin (K n) → E := fun n => x (n + 1)
  have hx' : ∀ n, Function.Injective (x' n) := fun n => hx (n + 1)
  have hxD' : ∀ n j, x' n j ∈ Dset := fun n j => hxD (n + 1) j
  have hΘU' := P.toLocal.retΘ_margin hΘc hΘcv hΘU (mem_of_mem_nhds hΘ)
  have hKt : Tendsto K atTop atTop := tendsto_add_atTop_nat 1
  have hK : ∀ n, 1 ≤ K n := fun n => Nat.le_add_left 1 n
  have hγd : ∀ a : Fin (q + 1), 2 * Pe.γ a ≤ d := fun a => by
    refine Fin.cases ?_ (fun j => ?_) a
    · show 2 * P.γ 0 ≤ d
      rw [hγ0, mul_zero]; exact Nat.cast_nonneg d
    · show 2 * P.γ j.succ ≤ d
      rw [hγ j]; have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith
  have hH' : H ⊆ Pe.H' := fun η hη => ⟨hH hη, hHR hη⟩
  have hinfo' : InfoAss (P1ScoreFamily.model Pe K x' hx' (Icc lo hi) Dset (P1ScoreFamily.fieldOt Pe K x' hx' Dset)
      (P1ScoreFamily.trG Pe K x' hx') (P1ScoreFamily.klG Pe K x' hx') (P1ScoreFamily.klM' Pe K x' hx')) := hinfo
  have hF := Pe.fieldThm_t hx' hD hxD' hK hΘ hΘU' hKt hγd hinfo'
  have hlan := genlan_P1Score_model Pe hx' hD hxD' hK hΘ hΘU' hF hKt hγd hinfo' (H₂ := H) (Hc := H)
    ⟨hHc, hHv, subset_rfl, hH'⟩ hη₀
  have hJ := P.jointC2_extend hC2 (P1ScoreLocal.retΘ (P1ScoreLocal'.toLocal P) hΘc hΘcv hΘU (mem_of_mem_nhds hΘ)) hR
  have hindep := (hlan.2.2 hDense).1
  have hAllH := (hcore H subset_rfl hHc.isClosed ⟨_, hη₀⟩).1
  obtain ⟨Lc, hver, hreg, hsup, hconcl⟩ := Pe.fieldJoint_model_55e hx' hJ hD hxD' hK hΘ hΘU' hKt hγd hinfo hAllH hDense
    (fun η hη => Pe.fieldEquiv hD (hH' hη)) (Or.inl hHi)
  refine ⟨hindep, Lc, hver, hreg, hsup, fun H₁ hH₁H hH₁c hH₁n => ⟨fun y => ?_, fun S hS => ?_⟩⟩
  · have hH₁k : IsCompact H₁ := hHc.of_isClosed_subset hH₁c hH₁H
    have hcts : ContinuousOn (fun η => Lc η y) H₁ := (hreg.2 y).mono hH₁H
    exact ⟨AsymptoticStats.argmaxSet_nonempty hH₁k hH₁n hcts, AsymptoticStats.isCompact_argmaxSet hH₁k hH₁c hcts⟩
  · obtain ⟨hAll, hml⟩ := hcore H₁ hH₁H hH₁c hH₁n
    obtain ⟨e1, e2⟩ := hml S hS P.η0 hη₀
    obtain ⟨h2, h3⟩ := hconcl H₁ hAll S hS
    refine ⟨e1, fun hSm => ⟨e2 hSm, fun u s V C hV hC => ?_⟩, h2, h3, fun einf hae =>
      AsymptoticStats.tendstoInMeasure_of_argmaxSet_eq_singleton (L := Lc) (H₁ := H₁) hae h3⟩
    have hy : ∀ n, Measurable (fieldData x' n) := measurable_fieldData x'
    have hlaw : ∀ n, (gaussianField Pe.μ0).map (fieldData x' n) = Pb M.E M.E.η₀ n := Pe.law0 K x' hx'
    have hX := CovData.isCovExper_toExper ((Pe.cov K x' (Pe.Δn K x' hx')).toCovData hx'
      (fun _ _ _ _ => Real.exp_pos _) (Pe.DrE (Pe.Δn K x' hx')))
    refine MLEJets.IndepR55e.indep_transfer_55e (μ := gaussianField Pe.μ0)
      (W := fun n y a => (p3Loc P.θ0 (M.Δ n) (S n (fieldData x' n y)).1 a - P.θ0 a) / g n a)
      (Z := fun n y => M.E.Z n M.E.η₀ (fieldData x' n y)) (fun n => ?_)
      (fun n => (measurable_score_55e hX n M.E.η₀).comp (hy n)) hΓpd (hΓall P.η0 hη₀)
      (ρ := fun n a => M.Δ n a / g n a) hρ (fun a => ?_) ?_
      (hV.mono (GaussianLean.fieldSigma_le Dset)).aestronglyMeasurable hC (fun v s => hindep v s V C hV hC) u s
    · refine measurable_pi_iff.2 fun a => ?_
      have hm := (measurable_pi_iff.1 (hSm n) a).comp (hy n)
      simp only [p3Loc, Pi.add_apply]
      exact ((hm.const_mul _).const_add _ |>.sub_const _).div_const _
    · intro γ hγ
      obtain ⟨B, hB⟩ := hZ γ hγ
      refine ⟨B, hB.mono fun n hn => le_trans (measure_mono fun y hy' => ?_)
        ((measure_preimage_le_of_map hy hlaw n {ω | B < |‖M.E.Z n M.E.η₀ ω‖|}).trans hn)⟩
      show B < |‖M.E.Z n M.E.η₀ (fieldData x' n y)‖|
      refine lt_of_lt_of_le hy' ?_
      rw [abs_norm]
      exact (Real.norm_eq_abs _).ge.trans (norm_le_pi_norm (M.E.Z n M.E.η₀ (fieldData x' n y)) a)
    · intro ε hε
      have h := tendsto_preimage_of_map hy hlaw (e1 ε hε)
      refine h.congr fun n => ?_
      simp only [inv_div]
      rfl

end MLEJets.Bridge.P1ScoreLocal'
