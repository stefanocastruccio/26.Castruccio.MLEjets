import MLEJets.Bridge.P1CorVerifyBCMain1b51r

/-!
# `cor:verify`(c): `ass:info` and `thm:main1`(b) LAN/minimax/one-step on grids without `ass:global`

Paper: `supp/part1.tex` l.253 (`cor:verify`(c): "*Grids*, under the conditions of Theorem `M-thm:main2` (for
Assumption `ass:ident`, together with Assumption `ass:global`)"). `ass:global` is attached to the `ass:ident` claim
only. Review 51r, recommendation R1: the summary theorems `cor_verify_c_paper*`, `cor_verify_c_main1b_51r` assume
`ass:global` (`hglob` and the `ω`-gradient clauses on `Θ`) for every conclusion.

* **`P1ScoreLocal'.cor_verify_c_info_paper_51s`**: on the model of `cor_verify_c_paper_B2`, under the conditions of
  `thm:main2` alone (Assumptions A-C: the grid geometry, `C²`, (B2) at the truth for `f₀` and `∂_af₀ = s_af₀`,
  `γ_a ≤ d/2`, both parts of C) and `H` of `ass:ident` (only to state the `η ∈ H` clauses of `thm:main1`(b)):
  `Δ_h(Iₙ - Ĩ_h)Δ_h → 0`, `Δ_hIₙΔ_h → Γ`, `ΔₙIₙΔₙ → Γ`, `ass:info`, and the LAN/minimax/one-step block of
  `thm:main1`(b) (`main1b_lan_onestep_51r`). No `ass:global`, no `ω`-gradient bound off the truth.
* **`P1ScoreLocal'.cor_verify_c_paper_51s`**: the above, and, under `ass:global` in addition (the `ω`-gradient
  clauses on `Θ` and the inequality `hglob`, as in `cor_verify_c_paper_B2`), `ass:ident`, the ML clauses of
  `thm:main1`(b) and the field limit of `η̂`.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.Bridge

open Real MeasureTheory Filter Topology Matrix Set Metric GaussianLean GaussianLean.Skeleton
  GaussianLean.Skeleton.LK MLEJets.Part1Lower GaussianLean.R1
open GaussianLean.TaperGrid GaussianLean.Taper GaussianLean.Poisson MLEJets.PcLower Module

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

namespace P1ScoreLocal'

variable (P : P1ScoreLocal' q N d)

section Main

variable [Nontrivial (EuclideanSpace ℝ (Fin d))] {R : ℝ} (hR : 0 < R) {Θ : Set (Fin q → ℝ)} (hΘc : IsCompact Θ)
  (hΘcv : Convex ℝ Θ) (hΘU : Θ ⊆ P.U) (hΘ : Θ ∈ 𝓝 P.θ0)

local notation "Pe" => P1ScoreLocal.RetData.extend
  (P1ScoreLocal.retΘ (P1ScoreLocal'.toLocal P) hΘc hΘcv hΘU (mem_of_mem_nhds hΘ)) R hR

set_option maxHeartbeats 4000000 in
/-- **`cor:verify`(c), grids: `ass:info`, the Whittle limit and the LAN/minimax/one-step halves of `thm:main1`(b),
without `ass:global`.** Hypotheses: the conditions of `thm:main2` (A-C) read on the corollary's model, exactly as
in `cor_verify_c_paper`: grid `G_h = hℤ^d ∩ D` (`D` bounded measurable, `|D̄| > 0`, `|∂D| = 0`, `0 < h ≤ 1`,
`h → 0`); `hC2` (`C²`, Assumption B; used only for the one-step clause); (B2) at the truth `hfω, hfω'` for `f₀`
and `hgω, hgω'` for `∂_af₀`; `hγd`; `hC1` (first part of C); `hΓ, hW` (Whittle limit, second part of C). `H` (compact
convex, `η₀ ∈ H ⊆ H' ∩ B(η₀,R)`, `η* ∈ H`) only parametrises the `η ∈ H` clauses of `thm:main1`(b).
Conclusions on the model `M` of `cor_verify_c_paper_B2`: `thm:grid`(a) `Δ_h(Iₙ - Ĩ_h)Δ_h → 0`; `Δ_hIₙΔ_h → Γ`;
`ΔₙIₙΔₙ → Γ` (`Δₙ = diag(Iₙ)^{-1/2}`); `InfoAss M`; LAN, `ScoreMoments`, `ScoreCLT`, `LamAt` at the truth;
(c1)-(c3) and `LamMinimaxAt` on `H`; the one-step clause. -/
theorem cor_verify_c_info_paper_51s (hd : 1 ≤ d)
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
    {g' : Fin q → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ}
    (hgω : ∀ a η, η ≠ 0 → HasFDerivAt (P.g0L a) (g' a η) η)
    (hgω' : ∀ a η, η ≠ 0 → ‖g' a η‖ ≤ Aω * (1 + ‖(WithLp.toLp 2 η : E)‖) ^ (-P.γ a) *
      (1 + ‖(WithLp.toLp 2 η : E)‖)⁻¹ * P.f0L η)
    (hh0 : Tendsto h atTop (𝓝 0)) (hγd : ∀ a, 2 * P.γ a ≤ d)
    {cD : ℝ} (hcD : cD = (volume (closure Dd)).toReal / (2 * π) ^ d)
    (hC1 : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (h n) 0, mEnv (h n) (P.γ a) ω ^ 2 ≤ C * P.whJL cD h n a a)
    {Γ : Matrix (Fin q) (Fin q) ℝ} (hΓ : Γ.PosDef)
    (hW : ∀ a b, Tendsto (fun n => P.whJL cD h n a a ^ (-(1 : ℝ) / 2) * P.whJL cD h n a b *
      P.whJL cD h n b b ^ (-(1 : ℝ) / 2)) atTop (𝓝 (Γ a b)))
    {H : Set N} (hH : H ⊆ P.H') (hHR : H ⊆ Metric.ball P.η0 R) (hHc : IsCompact H) (hHv : Convex ℝ H)
    (hη₀ : P.η0 ∈ H) {ηs : N} (hηs : ηs ∈ H) :
    let M := P1ScoreFamily.model (Pe) Nn x hx Θ Dd (P1ScoreFamily.fieldO (Pe) Nn x hx Dd)
      (P1ScoreFamily.trG (Pe) Nn x hx) (P1ScoreFamily.klG (Pe) Nn x hx) (P1ScoreFamily.klM' (Pe) Nn x hx)
    let Δh : ℕ → Fin q → ℝ := fun n a => P.whJL cD h n a a ^ (-(1 : ℝ) / 2)
    (∀ a b, Tendsto (fun n => Δh n a * ((Pe).Iθ Nn x hx n a b - P.whJL cD h n a b) * Δh n b) atTop (𝓝 0)) ∧
    (∀ a b, Tendsto (fun n => Δh n a * (Pe).Iθ Nn x hx n a b * Δh n b) atTop (𝓝 (Γ a b))) ∧
    (∀ a b, Tendsto (fun n => (Pe).Δn Nn x hx n a * (Pe).Iθ Nn x hx n a b * (Pe).Δn Nn x hx n b) atTop
      (𝓝 (Γ a b))) ∧
    InfoAss M ∧
    ((LANAt M.E M.E.η₀ ∧ ScoreMoments M.E ∧ ScoreCLT M.E ∧ LamAt M.E M.E.η₀) ∧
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
        AttainsAt M.E (oneStepEst M.E.sc Ihat T ηs) η)) := by
  intro M Δh
  have hNt : Tendsto Nn atTop atTop := grid_card_tendsto hd hDd0 hDf hh hgrid hh0
  set Dr := P1ScoreLocal.retΘ P.toLocal hΘc hΘcv hΘU (mem_of_mem_nhds hΘ)
  have hf : (Pe).f0R = P.f0L := P.ret_f0R Dr hR
  have hg : (Pe).g0R = P.g0L := P.ret_g0R Dr hR
  have hJ : ∀ n a b, (Pe).whJ cD h n a b = P.whJL cD h n a b := fun n a b => by
    unfold P1ScoreFamily.whJ whJL; rw [hf, hg]
  have hcD0 : 0 < cD := by rw [hcD]; exact div_pos hDd0 (pow_pos (by positivity) _)
  have hJpos : ∀ n a, 0 < P.whJL cD h n a a := P.whJL_pos hcD0 hh hC1
  have hΔpos : ∀ n a, 0 < Δh n a := fun n a => rpow_pos_of_pos (hJpos n a) _
  -- `ass:info` and `Δ_hIₙΔ_h → Γ` from `thm:main2` alone (`cor_verify_c_info` on `Pe`)
  have hci := (Pe).cor_verify_c_info hd hDm hDd hDd0 hDf Nn h m hh hh1 hm hgrid hx hxm hAω
      (by rw [hf]; exact hfω) (by rw [hf]; exact hfω') (by rw [hg]; exact hgω) (by rw [hf]; exact hgω')
      hh0 hγd hcD (by simp only [hJ]; exact hC1) hΓ (by simp only [hJ]; exact hW) Θ Dd
      (P1ScoreFamily.fieldO (Pe) Nn x hx Dd) (P1ScoreFamily.trG (Pe) Nn x hx) (P1ScoreFamily.klG (Pe) Nn x hx)
      (P1ScoreFamily.klM' (Pe) Nn x hx)
  have hconv : ∀ a b, Tendsto (fun n => Δh n a * (Pe).Iθ Nn x hx n a b * Δh n b) atTop (𝓝 (Γ a b)) := by
    intro a b; simpa only [hJ] using hci.1 a b
  have hgridA : ∀ a b, Tendsto (fun n => Δh n a * ((Pe).Iθ Nn x hx n a b - P.whJL cD h n a b) * Δh n b) atTop
      (𝓝 0) := by
    intro a b
    have := (hconv a b).sub (hW a b)
    rw [sub_self] at this
    refine this.congr' (Eventually.of_forall fun n => ?_)
    simp only [Δh]; ring
  have hdiag : ∀ a, Γ a a = 1 := by
    intro a
    refine tendsto_nhds_unique (hW a a) (tendsto_const_nhds.congr' (Eventually.of_forall fun n => ?_))
    exact (P1ScoreFamily.rpow_half_mul_self_mul (hJpos n a)).symm
  obtain ⟨-, hconv'⟩ := rescale_diag hΔpos hconv hdiag
  have hinfo : InfoAss M := hci.2
  have hxD : ∀ n j, x n j ∈ Dd := fun n j => by rw [hxm n]; exact (hgrid n (m n j)).2 ⟨j, rfl⟩
  have hmain := P.main1b_lan_onestep_51r hR hΘc hΘcv hΘU hΘ hx hN1 hNt hDd hxD hγd hinfo hH hHR hHc hHv hη₀ hηs
    (P.D2c_of_scoreC2 hC2 (hH hηs))
  exact ⟨hgridA, hconv, hconv', hinfo, hmain⟩

set_option maxHeartbeats 4000000 in
/-- **`cor:verify`(c), grids, with the paper's split of hypotheses.** Under the conditions of `thm:main2` (the
hypotheses of `cor_verify_c_info_paper_51s`) and `H` of `ass:ident` (`hint`): the conclusions of
`cor_verify_c_info_paper_51s` (Whittle limit, `ΔₙIₙΔₙ → Γ`, `ass:info`, LAN/minimax/one-step), **and**, if in
addition `ass:global` holds (the `ω`-gradient clauses on `Θ`: `hLd, hLb` `|∇_ω log f_ϑ| ≤ Cw_1`, `hGd, hGb`
(B2) for `∂_af_ϑ`; and the inequality `hglob`, as in `cor_verify_c_paper_B2`), then `ass:ident` (`IdentAss M H`),
the ML clauses of `thm:main1`(b) over `{η*}` and `H`, and the field limit of `η̂`. -/
theorem cor_verify_c_paper_51s (hd : 1 ≤ d)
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
    {g' : Fin q → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ}
    (hgω : ∀ a η, η ≠ 0 → HasFDerivAt (P.g0L a) (g' a η) η)
    (hgω' : ∀ a η, η ≠ 0 → ‖g' a η‖ ≤ Aω * (1 + ‖(WithLp.toLp 2 η : E)‖) ^ (-P.γ a) *
      (1 + ‖(WithLp.toLp 2 η : E)‖)⁻¹ * P.f0L η)
    (hh0 : Tendsto h atTop (𝓝 0)) (hγd : ∀ a, 2 * P.γ a ≤ d)
    {cD : ℝ} (hcD : cD = (volume (closure Dd)).toReal / (2 * π) ^ d)
    (hC1 : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (h n) 0, mEnv (h n) (P.γ a) ω ^ 2 ≤ C * P.whJL cD h n a a)
    {Γ : Matrix (Fin q) (Fin q) ℝ} (hΓ : Γ.PosDef)
    (hW : ∀ a b, Tendsto (fun n => P.whJL cD h n a a ^ (-(1 : ℝ) / 2) * P.whJL cD h n a b *
      P.whJL cD h n b b ^ (-(1 : ℝ) / 2)) atTop (𝓝 (Γ a b)))
    [FiniteDimensional ℝ N] [MeasurableSpace N] [BorelSpace N] {H : Set N}
    (hH : H ⊆ P.H') (hHR : H ⊆ Metric.ball P.η0 R) (hHc : IsCompact H) (hHv : Convex ℝ H) (hη₀ : P.η0 ∈ H)
    (hint : (intrinsicInterior ℝ H).Nonempty) {ηs : N} (hηs : ηs ∈ H) :
    let M := P1ScoreFamily.model (Pe) Nn x hx Θ Dd (P1ScoreFamily.fieldO (Pe) Nn x hx Dd)
      (P1ScoreFamily.trG (Pe) Nn x hx) (P1ScoreFamily.klG (Pe) Nn x hx) (P1ScoreFamily.klM' (Pe) Nn x hx)
    let Δh : ℕ → Fin q → ℝ := fun n a => P.whJL cD h n a a ^ (-(1 : ℝ) / 2)
    ((∀ a b, Tendsto (fun n => Δh n a * ((Pe).Iθ Nn x hx n a b - P.whJL cD h n a b) * Δh n b) atTop (𝓝 0)) ∧
    (∀ a b, Tendsto (fun n => Δh n a * (Pe).Iθ Nn x hx n a b * Δh n b) atTop (𝓝 (Γ a b))) ∧
    (∀ a b, Tendsto (fun n => (Pe).Δn Nn x hx n a * (Pe).Iθ Nn x hx n a b * (Pe).Δn Nn x hx n b) atTop
      (𝓝 (Γ a b))) ∧
    InfoAss M ∧
    ((LANAt M.E M.E.η₀ ∧ ScoreMoments M.E ∧ ScoreCLT M.E ∧ LamAt M.E M.E.η₀) ∧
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
        AttainsAt M.E (oneStepEst M.E.sc Ihat T ηs) η))) ∧
    (∀ (Lω : (Fin q → ℝ) → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ) (AL : ℝ), 0 ≤ AL →
      (∀ θ ∈ Θ, ∀ w : Fin d → ℝ, w ≠ 0 →
        HasFDerivAt (fun w' : Fin d → ℝ => P.ℓ θ P.η0 (WithLp.toLp 2 w')) (Lω θ w) w) →
      (∀ θ ∈ Θ, ∀ w : Fin d → ℝ, w ≠ 0 → ‖Lω θ w‖ ≤ AL * (1 + ‖(WithLp.toLp 2 w : E)‖)⁻¹) →
      ∀ (Gω : (Fin q → ℝ) → Fin q → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ),
      (∀ θ ∈ Θ, ∀ a, ∀ w : Fin d → ℝ, w ≠ 0 →
        HasFDerivAt (fun w' : Fin d → ℝ => P.Dℓ θ P.η0 (WithLp.toLp 2 w') (Pi.single a 1) *
          Real.exp (P.ℓ θ P.η0 (WithLp.toLp 2 w'))) (Gω θ a w) w) →
      (∀ θ ∈ Θ, ∀ a, ∀ w : Fin d → ℝ, w ≠ 0 →
        ‖Gω θ a w‖ ≤ AL * wN (P.γ a) ‖(WithLp.toLp 2 w : E)‖ * (1 + ‖(WithLp.toLp 2 w : E)‖)⁻¹ *
          Real.exp (P.ℓ θ P.η0 (WithLp.toLp 2 w))) →
      (∃ c C : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ θ ∈ Θ,
        c * ∑ a, P.whJL cD h n a a * (θ a - P.θ0 a) ^ 2 - C ≤
          ∫ ω in (Ch (h n) : Set E), (foldE (h n) (P.fθL θ) ω / foldE (h n) P.f0L ω - 1) ^ 2) →
      IdentAss M H ∧
      (∀ H₁ ∈ ({{ηs}, H} : Set (Set N)), ∀ S : ∀ n, EuclideanSpace ℝ (Fin (Nn n)) → (Fin q → ℝ) × N,
        MaxSel M.E.L (Pb M.E M.E.η₀) M.Uθ H₁ S →
        ConvP (Pb M.E M.E.η₀) (fun n ω => ‖(S n ω).1 - (M.E.Γ n M.E.η₀)⁻¹ *ᵥ M.E.Z n M.E.η₀ ω‖) ∧
        ∀ η ∈ H, ExpandsUnder M.E (fun n ω => (S n ω).1) η η ∧ AttainsAt M.E (fun n ω => (S n ω).1) η) ∧
      (M.Dense → (interior H).Nonempty ∨ H.Subsingleton →
        ∃ Lc : N → (EuclideanSpace ℝ (Fin d) → ℝ) → ℝ,
          (∀ η, Lc η =ᵐ[gaussianField (Pe).μ0] AsymptoticStats.fieldLogLik (Pe).μ0 Dd ((Pe).Qf η)) ∧
            MLEJets.FieldRegular Lc H ∧
          ∀ S : ∀ n, EuclideanSpace ℝ (Fin (Nn n)) → (Fin q → ℝ) × N,
            MaxSel M.E.L (Pb M.E M.E.η₀) M.Uθ H S → P1FieldEtaConv (q := q) (Pe).μ0 x Lc H S)) := by
  intro M Δh
  refine ⟨P.cor_verify_c_info_paper_51s hR hΘc hΘcv hΘU hΘ hd hDm hDd hDd0 hDf Nn h m hh hh1 hm hgrid hx hxm hN1
    hC2 hAω hfω hfω' hgω hgω' hh0 hγd hcD hC1 hΓ hW hH hHR hHc hHv hη₀ hηs, ?_⟩
  intro Lω AL hAL hLd hLb Gω hGd hGb hglob
  obtain ⟨-, -, -, -, hid, hml, hfield⟩ := P.cor_verify_c_paper_B2 hR hΘc hΘcv hΘU hΘ hd hDm hDd hDd0 hDf Nn h m
    hh hh1 hm hgrid hx hxm hN1 hC2 hAω hfω hfω' hh0 hγd hcD hC1 hΓ hW hH hHR hHc hHv hη₀ hint hηs Lω hAL hLd hLb
    Gω hGd hGb hglob
  exact ⟨hid, hml, hfield⟩

end Main

end P1ScoreLocal'

end MLEJets.Bridge
