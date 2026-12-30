import MLEJets.Bridge.P1CorVerifyDInfo51r
import MLEJets.Bridge.P1OneStepMeas
import MLEJets.Bridge.P1FieldIvModel

/-!
# `cor:verify`: the LAN/minimax and one-step halves of `thm:main1`(b) on the corollary's model

Paper: `supp/part1.tex` l.244 (`cor:verify`: "… and Theorem `M-thm:main1`(b) applies"); `sections/part1.tex`
Theorem 2(b) (`thm:main1`(b): LAN, the local asymptotic minimax bound `Γ⁻¹`, ML and the one-step estimator attain it).

Review 51o, recommended issue 2: the `cor_verify_*_paper` theorems concluded `ass:info`, `ass:ident` and the ML clauses
of `thm:main1`(b), but not LAN/minimax and the one-step clause for the same model. Here:

* **`P1ScoreLocal'.main1b_lan_onestep_51r`**: on the model of `cor_verify_d_paper`/`cor_verify_a_paper` (the `retΘ`
  extension `Pe` of `P : P1ScoreLocal'`, the concrete Gaussian atoms, the field objects `fieldO`), for any design of
  `Kₙ ≥ 1`, `Kₙ → ∞` distinct points of a bounded `D`, `2γ_a ≤ d`, `ass:info` and `H` of `ass:ident`
  (`H ⊆ H' ∩ B(η₀,R)` compact convex, `η₀ ∈ H`):
  - (LAN) `LANAt`, `ScoreMoments`, `ScoreCLT`, `LamAt` at the truth (`genlan_P1Score_model` + `fieldThm_t`; the
    experiment of the `fieldOt` model is the same `E`);
  - (c1)–(c3) for every `η ∈ H`: `Γₙ(η) - Γₙ(η₀) → 0`, `Zₙ(η) - Zₙ(η₀) = o_P(1)`, mutual contiguity;
  - `LamMinimaxAt` at every `η ∈ H` (`genlam_P1Score_model`);
  - one-step (`genmle_a_P1Score_model`): for `η* ∈ H` with `θ ↦ ∂²log f_{θ,η*}(ω)` continuous on `U` (a
    consequence of the paper's `C²` clause of `ass:score`(a): `D2c_of_scoreC2`), every measurable pilot with `Δ⁻¹(ϑ̃-ϑ₀) = O_P(1)` and measurable `Î` with
    `Δ(Î - Iₙ(ϑ̃,η*))Δ → 0`, the one-step estimator is measurable, expands and attains the bound under every
    `P_{ϑ₀,η}`, `η ∈ H`.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.Bridge

open Filter Topology MeasureTheory Matrix Metric Set GaussianLean GaussianLean.Skeleton GaussianLean.R1
  GaussianLean.Skeleton.LK MLEJets.Part1Lower GaussianLean.Taper

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

namespace P1ScoreLocal'

variable (P : P1ScoreLocal' q N d)

/-- **The `C²` clause gives the continuity of `∂²log f` in `ϑ`** (`hD2c` of the one-step clause): if `log f` is
jointly `C²` on `U × H'` (`ScoreC2`), then `θ ↦ ∂_θ∂_a log f_{θ,η}(ω)` is continuous on `U` for every `η ∈ H'`. -/
theorem D2c_of_scoreC2 (hC2 : P.ScoreC2) {η : N} (hη : η ∈ P.H') :
    ∀ a ω, ContinuousOn (fun θ => P.D2ℓ a θ η ω) P.U := by
  intro a ω
  set g : (Fin q → ℝ) → ℝ := fun θ => P.ℓ θ η ω
  have hg : ContDiffOn ℝ 2 g P.U := by
    have hm : ContDiff ℝ 2 fun θ : Fin q → ℝ => (θ, η) := contDiff_id.prodMk contDiff_const
    exact (hC2 ω).comp hm.contDiffOn fun θ hθ => ⟨hθ, hη⟩
  have hg1 : ContDiffOn ℝ 1 (fun θ => fderiv ℝ g θ) P.U :=
    ((contDiffOn_succ_iff_fderiv_of_isOpen (n := 1) P.U_open).1 hg).2.2
  have hh : ContDiffOn ℝ 1 (fun θ => P.Dℓ θ η ω (Pi.single a 1)) P.U := by
    refine ((ContinuousLinearMap.apply ℝ ℝ (Pi.single a (1 : ℝ) : Fin q → ℝ)).contDiff.comp_contDiffOn hg1).congr
      fun θ hθ => ?_
    show P.Dℓ θ η ω (Pi.single a 1) = fderiv ℝ g θ (Pi.single a 1)
    rw [(P.d1 θ hθ η hη ω).fderiv]
  refine (hh.continuousOn_fderiv_of_isOpen P.U_open le_rfl).congr fun θ hθ => ?_
  exact ((P.d2 a θ hθ η hη ω).fderiv).symm

section Main

variable [Nontrivial (EuclideanSpace ℝ (Fin d))] {R : ℝ} (hR : 0 < R) {Θ : Set (Fin q → ℝ)} (hΘc : IsCompact Θ)
  (hΘcv : Convex ℝ Θ) (hΘU : Θ ⊆ P.U) (hΘ : Θ ∈ 𝓝 P.θ0)

local notation "Pe" => P1ScoreLocal.RetData.extend
  (P1ScoreLocal.retΘ (P1ScoreLocal'.toLocal P) hΘc hΘcv hΘU (mem_of_mem_nhds hΘ)) R hR

/-- **LAN/minimax and one-step halves of `thm:main1`(b) on the corollary's model**; see the module docstring. -/
theorem main1b_lan_onestep_51r {K : ℕ → ℕ} {x : ∀ n, Fin (K n) → E} (hx : ∀ n, Function.Injective (x n))
    (hK1 : ∀ n, 1 ≤ K n) (hKt : Tendsto K atTop atTop) {D : Set E} (hDb : Bornology.IsBounded D)
    (hxD : ∀ n j, x n j ∈ D) (hγd : ∀ a, 2 * P.γ a ≤ d)
    (hinfo : InfoAss (P1ScoreFamily.model (Pe) K x hx Θ D (P1ScoreFamily.fieldO (Pe) K x hx D)
      (P1ScoreFamily.trG (Pe) K x hx) (P1ScoreFamily.klG (Pe) K x hx) (P1ScoreFamily.klM' (Pe) K x hx)))
    {H : Set N} (hH : H ⊆ P.H') (hHR : H ⊆ Metric.ball P.η0 R) (hHc : IsCompact H) (hHv : Convex ℝ H)
    (hη₀ : P.η0 ∈ H) {ηs : N} (hηs : ηs ∈ H) (hD2c : ∀ a ω, ContinuousOn (fun θ => P.D2ℓ a θ ηs ω) P.U) :
    let M := P1ScoreFamily.model (Pe) K x hx Θ D (P1ScoreFamily.fieldO (Pe) K x hx D)
      (P1ScoreFamily.trG (Pe) K x hx) (P1ScoreFamily.klG (Pe) K x hx) (P1ScoreFamily.klM' (Pe) K x hx)
    (LANAt M.E M.E.η₀ ∧ ScoreMoments M.E ∧ ScoreCLT M.E ∧ LamAt M.E M.E.η₀) ∧
    (∀ η ∈ H, (∀ i j, Tendsto (fun n => M.E.Γ n η i j - M.E.Γ n M.E.η₀ i j) atTop (𝓝 0)) ∧
      ConvP (Pb M.E M.E.η₀) (fun n ω => ‖M.E.Z n η ω - M.E.Z n M.E.η₀ ω‖) ∧
      MutContig (Pb M.E M.E.η₀) (Pb M.E η)) ∧
    (∀ η ∈ H, LamMinimaxAt M.E η) ∧
    (∀ (T : ∀ n, EuclideanSpace ℝ (Fin (K n)) → Fin q → ℝ)
      (Ihat : ∀ n, EuclideanSpace ℝ (Fin (K n)) → Matrix (Fin q) (Fin q) ℝ),
      (∀ n, Measurable (T n)) → (∀ n i j, Measurable fun ω => Ihat n ω i j) →
      BddP (Pb M.E M.E.η₀) (fun n ω => ‖T n ω‖) →
      (∀ i j, ConvP (Pb M.E M.E.η₀) (fun n ω => Ihat n ω i j - M.E.I n (T n ω) ηs i j)) →
      (∀ n, Measurable (oneStepEst M.E.sc Ihat T ηs n)) ∧
      ∀ η ∈ H, ExpandsUnder M.E (oneStepEst M.E.sc Ihat T ηs) η η ∧
        AttainsAt M.E (oneStepEst M.E.sc Ihat T ηs) η) := by
  intro M
  set Dr := P1ScoreLocal.retΘ (P1ScoreLocal'.toLocal P) hΘc hΘcv hΘU (mem_of_mem_nhds hΘ) with hDr
  have hΘU' := (P1ScoreLocal'.toLocal P).retΘ_margin hΘc hΘcv hΘU (mem_of_mem_nhds hΘ)
  have hγd' : ∀ a, 2 * (Pe).γ a ≤ d := hγd
  have hHc' : IsCompact H ∧ Convex ℝ H ∧ H ⊆ H ∧ H ⊆ (Pe).H' :=
    ⟨hHc, hHv, subset_rfl, fun η hη => ⟨hH hη, hHR hη⟩⟩
  have hinfo' : InfoAss (P1ScoreFamily.model (Pe) K x hx Θ D (P1ScoreFamily.fieldOt (Pe) K x hx D)
      (P1ScoreFamily.trG (Pe) K x hx) (P1ScoreFamily.klG (Pe) K x hx) (P1ScoreFamily.klM' (Pe) K x hx)) := hinfo
  have hF := (Pe).fieldThm_t hx hDb hxD hK1 hΘ hΘU' hKt hγd' hinfo'
  have hA := genlan_P1Score_model (Pe) hx hDb hxD hK1 hΘ hΘU' hF hKt hγd' hinfo' hHc' hη₀
  have hlam := genlam_P1Score_model (Pe) hx (O := P1ScoreFamily.fieldO (Pe) K x hx D)
    hDb hxD hK1 hΘ hΘU' hKt hγd' hinfo hHc' hη₀
  have hηR : ηs ∈ (P1ScoreLocal'.toLocal P).HR R := ⟨hH hηs, hHR hηs⟩
  have hD2c' : ∀ a ω, ContinuousOn (fun θ => (Pe).D2ℓ a θ ηs ω) Dr.W := fun a ω =>
    ((hD2c a ω).mono fun θ hθ => Dr.W_sub hθ).congr fun θ hθ => Dr.D2ℓe_eq R hR hθ hηR a ω
  refine ⟨hA.1, hA.2.1, hlam, fun T Ihat hTm hIm hT hadm => ⟨(Pe).measurable_oneStepEst_model hx hTm hIm, ?_⟩⟩
  exact genmle_a_P1Score_model (Pe) hx (O := P1ScoreFamily.fieldO (Pe) K x hx D)
    hDb hxD hK1 hΘ hΘU' hKt hγd' hinfo hHc' hη₀ hηs (Dr.W_open.mem_nhds Dr.θ0_mem) hD2c' hT hadm

local notation "wR" => GaussianLean.R1.wP

set_option maxHeartbeats 1600000 in
/-- **`cor:verify`(d), known smoothness: "`thm:main1`(b) applies", the LAN/minimax and one-step halves**, on the
model of `cor_verify_d_paper`, from the hypotheses of `ass:info` for (d) (`cor_verify_d_info_paper_51r`: `ass:ellip`,
`ass:scorebounds`, `ass:nlnondeg`, first part of `ass:quasi`), `Kₙ ≥ 1`, `H` of `ass:ident` and the `C²` clause of
`ass:score`(a) (`hC2`, used only for the one-step clause, through `D2c_of_scoreC2`). `ass:nlglobal` is not needed for these clauses. -/
theorem cor_verify_d_main1b_51r (hd : 1 ≤ d)
    {K : ℕ → ℕ} {x : ∀ n, Fin (K n) → E} (hx : ∀ n, Function.Injective (x n)) (hK1 : ∀ n, 1 ≤ K n)
    (hKt : Tendsto K atTop atTop) {D : Set E} (hDb : Bornology.IsBounded D) (hxD : ∀ n j, x n j ∈ D)
    {K₂ : Set E} (hK₂ : (interior K₂).Nonempty) {Cf : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ K₂, ∃ i, dist (x n i) y ≤ Cf * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))))
    (hγd : ∀ a, 2 * P.γ a ≤ d)
    (hslow : SlowVar fun ω : E => Real.exp (P.ℓ P.θ0 P.η0 ω))
    (hdiff : ∀ b, Differentiable ℝ fun ω : E => P.Dℓ P.θ0 P.η0 ω (Pi.single b 1))
    (hgrad : ∃ Cg : ℝ, ∀ b (ω : E), ‖fderiv ℝ (fun ω : E => P.Dℓ P.θ0 P.η0 ω (Pi.single b 1)) ω‖ ≤
      Cg * wR (P.γ b + 1) ω)
    (hbl : ∃ cb > 0, ∀ᶠ K' : ℝ in atTop, ∀ b,
      cb * ∫ ω in (closedAnnulus 1 K' : Set E), (1 + ‖ω‖) ^ (-(2 * P.γ b)) ≤
      ∫ ω in (closedAnnulus 1 K' : Set E), P.Dℓ P.θ0 P.η0 ω (Pi.single b 1) ^ 2)
    (hgr : ∃ lam > 0, ∀ᶠ K' : ℝ in atTop, ∀ v : Fin q → ℝ,
      lam * ∑ b, v b ^ 2 * ∫ ω in (closedAnnulus 1 K' : Set E), P.Dℓ P.θ0 P.η0 ω (Pi.single b 1) ^ 2 ≤
        ∫ ω in (closedAnnulus 1 K' : Set E), (∑ b, v b * P.Dℓ P.θ0 P.η0 ω (Pi.single b 1)) ^ 2)
    {H : Set N} (hH : H ⊆ P.H') (hHR : H ⊆ Metric.ball P.η0 R) (hHc : IsCompact H) (hHv : Convex ℝ H)
    (hη₀ : P.η0 ∈ H) {ηs : N} (hηs : ηs ∈ H) (hC2 : P.ScoreC2) :
    let M := P1ScoreFamily.model (Pe) K x hx Θ D (P1ScoreFamily.fieldO (Pe) K x hx D)
      (P1ScoreFamily.trG (Pe) K x hx) (P1ScoreFamily.klG (Pe) K x hx) (P1ScoreFamily.klM' (Pe) K x hx)
    (LANAt M.E M.E.η₀ ∧ ScoreMoments M.E ∧ ScoreCLT M.E ∧ LamAt M.E M.E.η₀) ∧
    (∀ η ∈ H, (∀ i j, Tendsto (fun n => M.E.Γ n η i j - M.E.Γ n M.E.η₀ i j) atTop (𝓝 0)) ∧
      ConvP (Pb M.E M.E.η₀) (fun n ω => ‖M.E.Z n η ω - M.E.Z n M.E.η₀ ω‖) ∧
      MutContig (Pb M.E M.E.η₀) (Pb M.E η)) ∧
    (∀ η ∈ H, LamMinimaxAt M.E η) ∧
    (∀ (T : ∀ n, EuclideanSpace ℝ (Fin (K n)) → Fin q → ℝ)
      (Ihat : ∀ n, EuclideanSpace ℝ (Fin (K n)) → Matrix (Fin q) (Fin q) ℝ),
      (∀ n, Measurable (T n)) → (∀ n i j, Measurable fun ω => Ihat n ω i j) →
      BddP (Pb M.E M.E.η₀) (fun n ω => ‖T n ω‖) →
      (∀ i j, ConvP (Pb M.E M.E.η₀) (fun n ω => Ihat n ω i j - M.E.I n (T n ω) ηs i j)) →
      (∀ n, Measurable (oneStepEst M.E.sc Ihat T ηs n)) ∧
      ∀ η ∈ H, ExpandsUnder M.E (oneStepEst M.E.sc Ihat T ηs) η η ∧
        AttainsAt M.E (oneStepEst M.E.sc Ihat T ηs) η) :=
  P.main1b_lan_onestep_51r hR hΘc hΘcv hΘU hΘ hx hK1 hKt hDb hxD hγd
    (P.cor_verify_d_info_paper_51r hR hΘc hΘcv hΘU hΘ hd hx hKt hDb hxD hK₂ hfill hγd hslow hdiff hgrad hbl hgr
      D _ _ _ _) hH hHR hHc hHv hη₀ hηs (P.D2c_of_scoreC2 hC2 (hH hηs))

end Main

section CaseA

set_option maxHeartbeats 4000000 in
/-- **`cor:verify`(a): "`thm:main1`(b) applies", the LAN/minimax and one-step halves**, on the model of
`cor_verify_a_paper` (the `retΘ` extension of `P : P1ScoreLocal' (q+1)` for the box `Θ = [lo,hi]`, designs
`T_{n+1}`), under exactly the hypotheses of `cor_verify_a_paper` (which give `ass:info` there; the one-step clause
uses its `C²` clause `hC2` through `D2c_of_scoreC2`). -/
theorem cor_verify_a_main1b_51r (P : P1ScoreLocal' (q + 1) N d) [Nontrivial (EuclideanSpace ℝ (Fin d))]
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
    {σ : Fin q → E → ℝ} {Mσ : ℝ} (hσm : ∀ j, Measurable (σ j)) (hσb : ∀ j ω, |σ j ω| ≤ Mσ)
    (hlim : ∀ η > 0, ∃ R : ℝ, ∀ (j : Fin q) ω, R ≤ ‖ω‖ →
      |‖ω‖ ^ ((d : ℝ) / 2) * P.Dℓ P.θ0 P.η0 ω (Pi.single j.succ 1) - Part1Lower.dirN (σ j) ω| ≤ η)
    (hA : (Part1Lower.gramDir σ).PosDef)
    (G : (Fin q → ℝ) → E → ℝ) (hfac : ∀ ϑ ∈ Icc lo hi, ∀ ω, P.ℓ ϑ P.η0 ω = ϑ 0 + G (Fin.tail ϑ) ω)
    [FiniteDimensional ℝ N] [MeasurableSpace N] [BorelSpace N]
    {H : Set N} (hH : H ⊆ P.H') (hHR : H ⊆ Metric.ball P.η0 R) (hHc : IsCompact H) (hHv : Convex ℝ H)
    (hη₀ : P.η0 ∈ H) (hint : (intrinsicInterior ℝ H).Nonempty) {ηs : N} (hηs : ηs ∈ H) :
    let Pe := (P1ScoreLocal.retΘ P.toLocal isCompact_Icc (convex_Icc lo hi) hΘU
      (mem_of_mem_nhds (box_nhds hbox))).extend R hR
    let M := P1ScoreFamily.model Pe (fun n => n + 1) (fun n => x (n + 1)) (fun n => hx (n + 1)) (Icc lo hi) Dset
      (P1ScoreFamily.fieldO Pe (fun n => n + 1) (fun n => x (n + 1)) (fun n => hx (n + 1)) Dset)
      (P1ScoreFamily.trG Pe (fun n => n + 1) (fun n => x (n + 1)) (fun n => hx (n + 1)))
      (P1ScoreFamily.klG Pe (fun n => n + 1) (fun n => x (n + 1)) (fun n => hx (n + 1)))
      (P1ScoreFamily.klM' Pe (fun n => n + 1) (fun n => x (n + 1)) (fun n => hx (n + 1)))
    (LANAt M.E M.E.η₀ ∧ ScoreMoments M.E ∧ ScoreCLT M.E ∧ LamAt M.E M.E.η₀) ∧
    (∀ η ∈ H, (∀ i j, Tendsto (fun n => M.E.Γ n η i j - M.E.Γ n M.E.η₀ i j) atTop (𝓝 0)) ∧
      ConvP (Pb M.E M.E.η₀) (fun n ω => ‖M.E.Z n η ω - M.E.Z n M.E.η₀ ω‖) ∧
      MutContig (Pb M.E M.E.η₀) (Pb M.E η)) ∧
    (∀ η ∈ H, LamMinimaxAt M.E η) ∧
    (∀ (T : ∀ n, EuclideanSpace ℝ (Fin (n + 1)) → Fin (q + 1) → ℝ)
      (Ihat : ∀ n, EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ),
      (∀ n, Measurable (T n)) → (∀ n i j, Measurable fun ω => Ihat n ω i j) →
      BddP (Pb M.E M.E.η₀) (fun n ω => ‖T n ω‖) →
      (∀ i j, ConvP (Pb M.E M.E.η₀) (fun n ω => Ihat n ω i j - M.E.I n (T n ω) ηs i j)) →
      (∀ n, Measurable (oneStepEst M.E.sc Ihat T ηs n)) ∧
      ∀ η ∈ H, ExpandsUnder M.E (oneStepEst M.E.sc Ihat T ηs) η η ∧
        AttainsAt M.E (oneStepEst M.E.sc Ihat T ηs) η) := by
  intro Pe M
  have hinfo : InfoAss M := (P.cor_verify_a_paper hR hd hx hbox hΘU hC2 hD hfr hvol hxD hdes hu hγ0 hγ hdiff
    hgrad hCω hℓd hℓb hσm hσb hlim hA G hfac hH hHR hHc hHv hη₀ hint hηs).2.2.1
  have hγd : ∀ a : Fin (q + 1), 2 * P.γ a ≤ d := fun a => by
    refine Fin.cases ?_ (fun j => ?_) a
    · rw [hγ0, mul_zero]; exact Nat.cast_nonneg d
    · rw [hγ j]; linarith
  exact P.main1b_lan_onestep_51r hR isCompact_Icc (convex_Icc lo hi) hΘU (box_nhds hbox)
    (K := fun n => n + 1) (x := fun n => x (n + 1)) (fun n => hx (n + 1)) (fun n => Nat.le_add_left 1 n)
    (tendsto_add_atTop_nat 1) hD (fun n j => hxD (n + 1) j) hγd hinfo hH hHR hHc hHv hη₀ hηs (P.D2c_of_scoreC2 hC2 (hH hηs))

end CaseA

end P1ScoreLocal'

end MLEJets.Bridge
