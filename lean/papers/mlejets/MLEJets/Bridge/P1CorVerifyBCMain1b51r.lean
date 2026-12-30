import MLEJets.Bridge.P1CorVerifyMain1b51r
import MLEJets.Bridge.P1CorVerifyBPaper
import MLEJets.Bridge.P1CorVerifyCPaperB2

/-!
# `cor:verify`(b), (c): the LAN/minimax and one-step halves of `thm:main1`(b) on the corollary's model

Review 51o, recommended issue 2, for the periodic (b) and grid (c) cases: `cor_verify_b_main1b_51r`,
`cor_verify_c_main1b_51r` take the hypotheses of `cor_verify_b_paper_B2`, `cor_verify_c_paper_B2` (which give
`ass:info`), and nothing else, and conclude LAN,
`ScoreMoments`, `ScoreCLT`, `LamAt`, (c1)–(c3) on `H`, `LamMinimaxAt` on `H` and the one-step clause
(`P1ScoreLocal'.main1b_lan_onestep_51r`).

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.Bridge

open Real MeasureTheory Filter Topology Matrix Set Metric GaussianLean GaussianLean.Skeleton
  GaussianLean.Skeleton.LK MLEJets.Periodic MLEJets.Part1Lower GaussianLean.R1
open GaussianLean.TaperGrid GaussianLean.Taper GaussianLean.Poisson MLEJets.PcLower Module

variable {q p : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

namespace P1ScoreLocal'

variable (P : P1ScoreLocal' q N d)

section Main

variable [Nontrivial (EuclideanSpace ℝ (Fin d))] {R : ℝ} (hR : 0 < R) {Θ : Set (Fin q → ℝ)} (hΘc : IsCompact Θ)
  (hΘcv : Convex ℝ Θ) (hΘU : Θ ⊆ P.U) (hΘ : Θ ∈ 𝓝 P.θ0)

local notation "Pe" => P1ScoreLocal.RetData.extend
  (P1ScoreLocal.retΘ (P1ScoreLocal'.toLocal P) hΘc hΘcv hΘU (mem_of_mem_nhds hΘ)) R hR

set_option maxHeartbeats 4000000 in
/-- **`cor:verify`(b): "`thm:main1`(b) applies", LAN/minimax and one-step halves**, on the model of
`cor_verify_b_paper_B2`, under exactly its hypotheses (the one-step clause uses its `C²` clause `hC2`,
`D2c_of_scoreC2`).
`Kₙ → ∞` is derived (`periodic_card_tendsto`). -/
theorem cor_verify_b_main1b_51r (hd : 0 < d) (Pat : PerPattern d p) (hD : Pat.Distinct) {Dd : Set E}
    (hDb : Bornology.IsBounded Dd) (hfr : volume (frontier Dd) = 0) (hDi : (interior Dd).Nonempty)
    (hC2 : P.ScoreC2)
    (hγd : ∀ a, 2 * P.γ a ≤ d)
    {K : ℕ → ℕ} {x : ∀ n, Fin (K n) → E} (hx : ∀ n, Function.Injective (x n)) (hK1 : ∀ n, 1 ≤ K n)
    (h : ℕ → ℝ)
    (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1) (hh0 : Tendsto h atTop (𝓝 0)) (r : ∀ n, Fin (K n) → Fin p)
    (lam : ∀ n, Fin (K n) → Fin d → ℤ) (hxe : ∀ n j, x n j = WithLp.toLp 2 (Pat.tpt (h n) (r n j) (lam n j)))
    (hxD : ∀ n j, x n j ∈ Dd)
    (hfull : ∀ n r₀ l, (WithLp.toLp 2 (Pat.tpt (h n) r₀ l) : E) ∈ interior Dd → ∃ j, r n j = r₀ ∧ lam n j = l)
    (hC : ∃ cA, 0 < cA ∧ ∀ᶠ n in atTop, ∀ a, cA * ∫ ω in Pat.cell (h n), wN (P.γ a) ‖(WithLp.toLp 2 ω : E)‖ ^ 2 ≤
      Pat.Iper (volume (closure Dd)).toReal (h n) P.f0L P.g0L a a)
    {Γ : Matrix (Fin q) (Fin q) ℝ} (hΓ : Γ.PosDef)
    (hW : ∀ a b, Tendsto (fun n => Pat.Iper (volume (closure Dd)).toReal (h n) P.f0L P.g0L a a ^ (-(1 : ℝ) / 2) *
      Pat.Iper (volume (closure Dd)).toReal (h n) P.f0L P.g0L a b *
      Pat.Iper (volume (closure Dd)).toReal (h n) P.f0L P.g0L b b ^ (-(1 : ℝ) / 2)) atTop (𝓝 (Γ a b)))
    (hIDp : ∃ c C : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ θ ∈ Θ,
      c * ‖fun a => (θ a - P.θ0 a) /
          Pat.Iper (volume (closure Dd)).toReal (h n) P.f0L P.g0L a a ^ (-(1 : ℝ) / 2)‖ ^ 2 - C ≤
        P.BnPerL Pat (h n) θ)
    (Lω : (Fin q → ℝ) → E → (E →L[ℝ] ℝ)) {AL : ℝ} (hAL : 0 ≤ AL)
    (hLd : ∀ θ ∈ Θ, ∀ ω : E, HasFDerivAt (P.ℓ θ P.η0) (Lω θ ω) ω)
    (hLb : ∀ θ ∈ Θ, ∀ ω : E, ‖Lω θ ω‖ ≤ AL * (1 + ‖ω‖)⁻¹)
    (Gω : (Fin q → ℝ) → Fin q → E → (E →L[ℝ] ℝ))
    (hGd : ∀ θ ∈ Θ, ∀ a, ∀ ω : E,
      HasFDerivAt (fun ω' : E => P.Dℓ θ P.η0 ω' (Pi.single a 1) * Real.exp (P.ℓ θ P.η0 ω')) (Gω θ a ω) ω)
    (hGb : ∀ θ ∈ Θ, ∀ a, ∀ ω : E,
      ‖Gω θ a ω‖ ≤ AL * wN (P.γ a) ‖ω‖ * (1 + ‖ω‖)⁻¹ * Real.exp (P.ℓ θ P.η0 ω))
    [FiniteDimensional ℝ N] [MeasurableSpace N] [BorelSpace N] {H : Set N}
    (hH : H ⊆ P.H') (hHR : H ⊆ Metric.ball P.η0 R) (hHc : IsCompact H) (hHv : Convex ℝ H) (hη₀ : P.η0 ∈ H)
    (hint : (intrinsicInterior ℝ H).Nonempty) {ηs : N} (hηs : ηs ∈ H) :
    let M := P1ScoreFamily.model (Pe) K x hx Θ Dd (P1ScoreFamily.fieldO (Pe) K x hx Dd)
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
  have hinfo : InfoAss M := (P.cor_verify_b_paper_B2 hR hΘc hΘcv hΘU hΘ hd Pat hD hDb hfr hDi hC2 hγd hx hK1 h hh hh1 hh0 r lam hxe hxD hfull hC hΓ hW hIDp Lω hAL hLd hLb Gω hGd hGb hH hHR hHc hHv hη₀ hint hηs).2.2.2.1
  have hKt : Tendsto K atTop atTop := periodic_card_tendsto hd Pat hDi hK1 h hh hh0 r lam hfull
  exact P.main1b_lan_onestep_51r hR hΘc hΘcv hΘU hΘ hx hK1 hKt hDb hxD hγd hinfo hH hHR hHc hHv hη₀ hηs
    (P.D2c_of_scoreC2 hC2 (hH hηs))

set_option maxHeartbeats 4000000 in
/-- **`cor:verify`(c): "`thm:main1`(b) applies", LAN/minimax and one-step halves**, on the model of
`cor_verify_c_paper_B2`, under exactly its hypotheses (the one-step clause uses its `C²` clause `hC2`,
`D2c_of_scoreC2`).
`Nₙ → ∞` (`grid_card_tendsto`) and `x n j ∈ D` (from `hgrid`) are derived. -/
theorem cor_verify_c_main1b_51r (hd : 1 ≤ d)
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd)
    (hDd0 : 0 < (volume (closure Dd)).toReal) (hDf : volume (frontier Dd) = 0)
    (Nn : ℕ → ℕ) (h : ℕ → ℝ) (m : ∀ n, Fin (Nn n) → Fin d → ℤ) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    {x : ∀ n, Fin (Nn n) → E} (hx : ∀ n, Function.Injective (x n)) (hxm : ∀ n, x n = fun j => h n • zE (m n j))
    (hN1 : ∀ n, 1 ≤ Nn n)
    (hC2 : P.ScoreC2)
    {f' : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ} {Aω : ℝ} (hAω : 0 ≤ Aω)
    (hfω : ∀ η, HasFDerivAt P.f0L (f' η) η)
    (hfω' : ∀ η, ‖f' η‖ ≤ Aω * (1 + ‖(WithLp.toLp 2 η : E)‖)⁻¹ * P.f0L η)
    (hh0 : Tendsto h atTop (𝓝 0)) (hγd : ∀ a, 2 * P.γ a ≤ d)
    {cD : ℝ} (hcD : cD = (volume (closure Dd)).toReal / (2 * π) ^ d)
    (hC1 : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (h n) 0, mEnv (h n) (P.γ a) ω ^ 2 ≤ C * P.whJL cD h n a a)
    {Γ : Matrix (Fin q) (Fin q) ℝ} (hΓ : Γ.PosDef)
    (hW : ∀ a b, Tendsto (fun n => P.whJL cD h n a a ^ (-(1 : ℝ) / 2) * P.whJL cD h n a b *
      P.whJL cD h n b b ^ (-(1 : ℝ) / 2)) atTop (𝓝 (Γ a b)))
    [FiniteDimensional ℝ N] [MeasurableSpace N] [BorelSpace N] {H : Set N}
    (hH : H ⊆ P.H') (hHR : H ⊆ Metric.ball P.η0 R) (hHc : IsCompact H) (hHv : Convex ℝ H) (hη₀ : P.η0 ∈ H)
    (hint : (intrinsicInterior ℝ H).Nonempty) {ηs : N} (hηs : ηs ∈ H)
    (Lω : (Fin q → ℝ) → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ) {AL : ℝ} (hAL : 0 ≤ AL)
    (hLd : ∀ θ ∈ Θ, ∀ w : Fin d → ℝ, w ≠ 0 →
      HasFDerivAt (fun w' : Fin d → ℝ => P.ℓ θ P.η0 (WithLp.toLp 2 w')) (Lω θ w) w)
    (hLb : ∀ θ ∈ Θ, ∀ w : Fin d → ℝ, w ≠ 0 → ‖Lω θ w‖ ≤ AL * (1 + ‖(WithLp.toLp 2 w : E)‖)⁻¹)
    (Gω : (Fin q → ℝ) → Fin q → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ)
    (hGd : ∀ θ ∈ Θ, ∀ a, ∀ w : Fin d → ℝ, w ≠ 0 →
      HasFDerivAt (fun w' : Fin d → ℝ => P.Dℓ θ P.η0 (WithLp.toLp 2 w') (Pi.single a 1) *
        Real.exp (P.ℓ θ P.η0 (WithLp.toLp 2 w'))) (Gω θ a w) w)
    (hGb : ∀ θ ∈ Θ, ∀ a, ∀ w : Fin d → ℝ, w ≠ 0 →
      ‖Gω θ a w‖ ≤ AL * wN (P.γ a) ‖(WithLp.toLp 2 w : E)‖ * (1 + ‖(WithLp.toLp 2 w : E)‖)⁻¹ *
        Real.exp (P.ℓ θ P.η0 (WithLp.toLp 2 w)))
    (hglob : ∃ c C : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ θ ∈ Θ,
      c * ∑ a, P.whJL cD h n a a * (θ a - P.θ0 a) ^ 2 - C ≤
        ∫ ω in (Ch (h n) : Set E), (foldE (h n) (P.fθL θ) ω / foldE (h n) P.f0L ω - 1) ^ 2) :
    let M := P1ScoreFamily.model (Pe) Nn x hx Θ Dd (P1ScoreFamily.fieldO (Pe) Nn x hx Dd)
      (P1ScoreFamily.trG (Pe) Nn x hx) (P1ScoreFamily.klG (Pe) Nn x hx) (P1ScoreFamily.klM' (Pe) Nn x hx)
    (LANAt M.E M.E.η₀ ∧ ScoreMoments M.E ∧ ScoreCLT M.E ∧ LamAt M.E M.E.η₀) ∧
    (∀ η ∈ H, (∀ i j, Tendsto (fun n => M.E.Γ n η i j - M.E.Γ n M.E.η₀ i j) atTop (𝓝 0)) ∧
      ConvP (Pb M.E M.E.η₀) (fun n ω => ‖M.E.Z n η ω - M.E.Z n M.E.η₀ ω‖) ∧
      MutContig (Pb M.E M.E.η₀) (Pb M.E η)) ∧
    (∀ η ∈ H, LamMinimaxAt M.E η) ∧
    (∀ (T : ∀ n, EuclideanSpace ℝ (Fin (Nn n)) → Fin q → ℝ)
      (Ihat : ∀ n, EuclideanSpace ℝ (Fin (Nn n)) → Matrix (Fin q) (Fin q) ℝ),
      (∀ n, Measurable (T n)) → (∀ n i j, Measurable fun ω => Ihat n ω i j) →
      BddP (Pb M.E M.E.η₀) (fun n ω => ‖T n ω‖) →
      (∀ i j, ConvP (Pb M.E M.E.η₀) (fun n ω => Ihat n ω i j - M.E.I n (T n ω) ηs i j)) →
      (∀ n, Measurable (oneStepEst M.E.sc Ihat T ηs n)) ∧
      ∀ η ∈ H, ExpandsUnder M.E (oneStepEst M.E.sc Ihat T ηs) η η ∧
        AttainsAt M.E (oneStepEst M.E.sc Ihat T ηs) η) := by
  intro M
  have hinfo : InfoAss M := (P.cor_verify_c_paper_B2 hR hΘc hΘcv hΘU hΘ hd hDm hDd hDd0 hDf Nn h m hh hh1 hm hgrid hx hxm hN1 hC2 hAω hfω hfω' hh0 hγd hcD hC1 hΓ hW hH hHR hHc hHv hη₀ hint hηs Lω hAL hLd hLb Gω hGd hGb hglob).2.2.2.1
  have hNt : Tendsto Nn atTop atTop := grid_card_tendsto hd hDd0 hDf hh hgrid hh0
  have hxD : ∀ n j, x n j ∈ Dd := fun n j => by rw [hxm n]; exact (hgrid n (m n j)).2 ⟨j, rfl⟩
  exact P.main1b_lan_onestep_51r hR hΘc hΘcv hΘU hΘ hx hN1 hNt hDd hxD hγd hinfo hH hHR hHc hHv hη₀ hηs
    (P.D2c_of_scoreC2 hC2 (hH hηs))

end Main

end P1ScoreLocal'

end MLEJets.Bridge
