import MLEJets.Bridge.SemiparPaperF
import MLEJets.Bridge.P1BvmSubL2
import MLEJets.Bridge.SemiparWitness

/-!
# `thm:semipar`(c), Bernstein–von Mises clause, fixed-design branch, `L²` route

`supp/semipar.tex`, `thm:semipar`(c): "the posterior … with the nuisance prior on `H × {0}` (or a point mass at
`(η*,0)`) is asymptotically `N(Γₙ⁻¹Zₙ, Γₙ⁻¹)`". On the augmented family (`SemiparAug`, `SemiparPaperF`) the nuisance
set is `H × [0,1]` with truth `(η₀,1)`; the working model's prior lives on `H₁ = H × {0}` or `{(η*,0)}`, which does not
contain the truth, so the general-`H₁` BvM `thm_bvm_sub_paper_F2` (`P1BvmSubL2`) is used.

* `semipar_bvm_F`: the BvM clause (`BvMAt` for `H₁ ∈ {{(η*,0)}, H × {0}}`) from the hypotheses of `semipar_paper_F`
  (without the one-step inputs).
* **`semipar_paper_F_full`**: `semipar_paper_F` (a)–(c) together with the BvM clause: all of `thm:semipar`(a)–(c),
  branch (i).
* `semipar_witness_bvm`: the BvM clause on the witness of `semipar_witness` (all hypotheses derived there).

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Set Real Matrix GaussianLean GaussianLean.Skeleton.LK Metric

set_option linter.unusedSectionVars false

section SemiparF

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ}
variable [Nontrivial (EuclideanSpace ℝ (Fin d))] (P : P1ScoreLocal' q N d) (hs : HStar d P.γ') {R : ℝ}
  (hR : 0 < R) {K : ℕ → ℕ}
  {x : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)} (hx : ∀ n, Function.Injective (x n))
  {Dset : Set (EuclideanSpace ℝ (Fin d))} {Θ : Set (Fin q → ℝ)} (hΘc : IsCompact Θ) (hΘcv : Convex ℝ Θ)
  (hΘU : Θ ⊆ P.U) (hΘ : Θ ∈ 𝓝 P.θ0)

local notation "PA" => P1ScoreLocal'.aug P hs

local notation "DR" => P1ScoreLocal.retΘ (P1ScoreLocal'.toLocal (PA)) hΘc hΘcv hΘU (mem_of_mem_nhds hΘ)

local notation "Pe" => P1ScoreLocal.RetData.extend (DR) R hR

local notation "𝓜" => P1ScoreFamily.model (Pe) K x hx Θ Dset (P1ScoreFamily.fieldO (Pe) K x hx Dset)
  (P1ScoreFamily.trG (Pe) K x hx) (P1ScoreFamily.klG (Pe) K x hx) (P1ScoreFamily.klM' (Pe) K x hx)

local notation "𝓜t" => P1ScoreFamily.model (Pe) K x hx Θ Dset (P1ScoreFamily.fieldOt (Pe) K x hx Dset)
  (P1ScoreFamily.trG (Pe) K x hx) (P1ScoreFamily.klG (Pe) K x hx) (P1ScoreFamily.klM' (Pe) K x hx)

/-- **`thm:semipar`(c), BvM clause, branch (i)**: for the nuisance prior a point mass at `(η*,0)` or any probability
on `H × {0}` (the working model), `BvMAt` at the truth (posterior of `Δₙ⁻¹(ϑ-ϑ₀)` asymptotically
`N(Γₙ⁻¹Zₙ(η₀,1), Γₙ⁻¹)` in total variation in `P⋆`-probability, for every prior density bounded, continuous and
positive at `ϑ₀`). Hypotheses: those of `semipar_paper_F` without the one-step inputs. -/
theorem semipar_bvm_F (hC2 : P.ScoreC2) (hD : Bornology.IsBounded Dset) (hxD : ∀ n j, x n j ∈ Dset)
    (hK : ∀ n, 1 ≤ K n) (hKt : Tendsto K atTop atTop) (hγd : ∀ a, 2 * P.γ a ≤ d) [FiniteDimensional ℝ N]
    [MeasurableSpace N] [BorelSpace N] {H : Set N} (hHc : IsCompact H) (hHv : Convex ℝ H) (hη₀ : P.η0 ∈ H)
    (hH : H ⊆ P.H') (hHR : H ⊆ ball P.η0 R) (hR1 : 1 < R) {ηs : N} (hηs : ηs ∈ H)
    (hinfo : InfoAss (𝓜))
    (hkl : ∃ c C : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u ∈ (𝓜).Uθ n, c * ‖u‖ ^ 2 - C ≤ (𝓜).R.kl₁ n u) :
    ∀ H₁ ∈ ({{(ηs, 0)}, H ×ˢ {0}} : Set (Set (N × ℝ))), BvMAt (𝓜).E (𝓜).Uθ H₁ := by
  have hHA := semipar_HA_sub P hs hH hHR hR1
  have hsl : ((ηs, 0) : N × ℝ) ∈ H ×ˢ Icc (0 : ℝ) 1 := ⟨hηs, ⟨le_rfl, zero_le_one⟩⟩
  have hid := semipar_identAss P hs hR hx hΘc hΘcv hΘU hΘ hHc hHv hη₀ hH hHR hR1 hkl
  have hb := thm_bvm_sub_paper_F2 (PA) hR hx hΘc hΘcv hΘU hΘ (P.aug_scoreC2 hs hC2) hD hxD hK hKt hγd hinfo
    hid (fun p hp => (hHA hp).1) (fun p hp => (hHA hp).2)
  intro H₁ hH₁
  rcases hH₁ with h | h
  · rw [h]; exact hb _ (singleton_subset_iff.2 hsl) isClosed_singleton (singleton_nonempty _)
  · rw [mem_singleton_iff.1 h]
    exact hb _ (prod_mono subset_rfl (singleton_subset_iff.2 ⟨le_rfl, zero_le_one⟩))
      (hHc.isClosed.prod isClosed_singleton) ⟨(ηs, 0), hηs, rfl⟩

/-- **`thm:semipar` (a)–(c), branch (i), complete**: the conclusions of `semipar_paper_F` and the BvM clause of (c)
(`semipar_bvm_F`), from the same hypotheses. -/
theorem semipar_paper_F_full (hC2 : P.ScoreC2) (hD : Bornology.IsBounded Dset) (hxD : ∀ n j, x n j ∈ Dset)
    (hK : ∀ n, 1 ≤ K n) (hKt : Tendsto K atTop atTop) (hγd : ∀ a, 2 * P.γ a ≤ d) [FiniteDimensional ℝ N]
    [MeasurableSpace N] [BorelSpace N] {H : Set N} (hHc : IsCompact H) (hHv : Convex ℝ H) (hη₀ : P.η0 ∈ H)
    (hH : H ⊆ P.H') (hHR : H ⊆ ball P.η0 R) (hR1 : 1 < R) {ηs : N} (hηs : ηs ∈ H)
    (hinfo : InfoAss (𝓜))
    (hkl : ∃ c C : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u ∈ (𝓜).Uθ n, c * ‖u‖ ^ 2 - C ≤ (𝓜).R.kl₁ n u)
    (hD2c : ∀ a ω, ContinuousOn (fun θ => P.D2ℓ a θ ηs ω) P.U)
    {T : ∀ n, EuclideanSpace ℝ (Fin (K n)) → Fin q → ℝ} (hTm : ∀ n, Measurable (T n))
    (hT : BddP (Pb (𝓜).E (𝓜).E.η₀) (fun n ω => ‖T n ω‖))
    {Ihat : ∀ n, EuclideanSpace ℝ (Fin (K n)) → Matrix (Fin q) (Fin q) ℝ}
    (hIm : ∀ n i j, Measurable fun ω => Ihat n ω i j)
    (hadm : ∀ i j, ConvP (Pb (𝓜).E (𝓜).E.η₀) (fun n ω => Ihat n ω i j - (𝓜).E.I n (T n ω) (ηs, 0) i j)) :
    (-- (a)
    (LANAt (𝓜).E (𝓜).E.η₀ ∧
      (∀ i j, Tendsto (fun n => (𝓜).E.Γ n (ηs, 0) i j - (𝓜).E.Γ n (𝓜).E.η₀ i j) atTop (𝓝 0)) ∧
      ConvP (Pb (𝓜).E (𝓜).E.η₀) (fun n ω => ‖(𝓜).E.Z n (ηs, 0) ω - (𝓜).E.Z n (𝓜).E.η₀ ω‖) ∧
      MutContig (Pb (𝓜).E (𝓜).E.η₀) (Pb (𝓜).E (ηs, 0))) ∧
    -- (b)
    (LamMinimaxAt (𝓜).E (𝓜).E.η₀ ∧
      (∃ (φ : ℕ → ℕ) (Γ : Matrix (Fin q) (Fin q) ℝ), StrictMono φ ∧
        Tendsto (fun k => (𝓜).E.Γ (φ k) (𝓜).E.η₀) atTop (𝓝 Γ) ∧ Γ.PosDef) ∧
      ∀ (φ : ℕ → ℕ) (Γ : Matrix (Fin q) (Fin q) ℝ), StrictMono φ →
        (Tendsto (fun k => (𝓜).E.Γ (φ k) (ηs, 0)) atTop (𝓝 Γ) ↔
          Tendsto (fun k => (𝓜).E.Γ (φ k) (𝓜).E.η₀) atTop (𝓝 Γ))) ∧
    -- (c)
    (∀ H₁ ∈ ({{(ηs, 0)}, H ×ˢ {0}} : Set (Set (N × ℝ))),
      ∀ S : ∀ n, EuclideanSpace ℝ (Fin (K n)) → (Fin q → ℝ) × (N × ℝ),
      MaxSel (𝓜).E.L (Pb (𝓜).E (𝓜).E.η₀) (𝓜).Uθ H₁ S →
      ConvP (Pb (𝓜).E (𝓜).E.η₀) (fun n ω => ‖(S n ω).1 - ((𝓜).E.Γ n (𝓜).E.η₀)⁻¹ *ᵥ (𝓜).E.Z n (𝓜).E.η₀ ω‖) ∧
      ExpandsUnder (𝓜).E (fun n ω => (S n ω).1) (𝓜).E.η₀ (𝓜).E.η₀ ∧
      AttainsAt (𝓜).E (fun n ω => (S n ω).1) (𝓜).E.η₀) ∧
    ((∀ n, Measurable (oneStepEst (𝓜).E.sc Ihat T (ηs, 0) n)) ∧
      ExpandsUnder (𝓜).E (oneStepEst (𝓜).E.sc Ihat T (ηs, 0)) (𝓜).E.η₀ (𝓜).E.η₀ ∧
      AttainsAt (𝓜).E (oneStepEst (𝓜).E.sc Ihat T (ηs, 0)) (𝓜).E.η₀)) ∧
    -- (c) BvM
    (∀ H₁ ∈ ({{(ηs, 0)}, H ×ˢ {0}} : Set (Set (N × ℝ))), BvMAt (𝓜).E (𝓜).Uθ H₁) :=
  ⟨semipar_paper_F P hs hR hx hΘc hΘcv hΘU hΘ hC2 hD hxD hK hKt hγd hHc hHv hη₀ hH hHR hR1 hηs hinfo hkl hD2c hTm hT
    hIm hadm,
   semipar_bvm_F P hs hR hx hΘc hΘcv hΘU hΘ hC2 hD hxD hK hKt hγd hHc hHv hη₀ hH hHR hR1 hηs hinfo hkl⟩

end SemiparF

section WitnessBvm

variable (s γ' : ℝ) (hs : (1 : ℝ) < s) (hγ' : (1 : ℝ) < 2 * γ')

/-- **The BvM clause of `thm:semipar`(c) on the witness** (`semipar_witness`: `h* = w_{γ'}/2`, grid in `[-1,1]`,
`Θ = H = [-1/2,1/2]`, `η* = 0`): with the nuisance prior a point mass at `(0,0)` or any probability on `H × {0}`. -/
theorem semipar_witness_bvm :
    let M := wSM s γ' hs hγ'
    ∀ H₁ ∈ ({{((0 : ℝ), (0 : ℝ))}, wH ×ˢ {0}} : Set (Set (ℝ × ℝ))), BvMAt M.E M.Uθ H₁ := by
  intro M
  obtain ⟨⟨-, hC2, hγd, hinfo, hkl, hH, hHR⟩, -⟩ := semipar_witness s γ' hs hγ'
  have hD : Bornology.IsBounded (closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1) := isBounded_closedBall
  have hK : ∀ n : ℕ, 1 ≤ n + 1 := fun n => Nat.le_add_left 1 n
  have hKt : Tendsto (fun n : ℕ => n + 1) atTop atTop := tendsto_add_atTop_nat 1
  exact semipar_bvm_F (wP s γ' hs hγ') (wHs s γ' hs hγ') two_pos gridDesign1_injective wΘ_compact wΘ_convex
    (wΘ_U s γ' hs hγ') (wΘ_nhds s γ' hs hγ') (Dset := closedBall 0 1) hC2 hD gridDesign1_mem hK hKt hγd
    (isCompact_closedBall _ _) (convex_closedBall _ _) wH_zero hH hHR (by norm_num) wH_zero hinfo hkl

end WitnessBvm

end MLEJets.Bridge
