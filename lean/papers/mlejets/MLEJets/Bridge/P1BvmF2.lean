import MLEJets.Bridge.P1BvmL2
import MLEJets.Bridge.P1MleDerived

/-!
# Part 1, `thm:bvm` (full likelihood, fixed design) from the paper's assumptions only

`thm_bvm_paper_F2`: `thm_bvm_paper_F` with the two maximum-likelihood inputs `SigC1Hyp`, `LkTailHS` discharged by
`sigC1Hyp_model`, `lkTailHS_model` on the extension (the paper's `C²` clause `P.ScoreC2`, inherited by
`jointC2_extend`).

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Set Real GaussianLean GaussianLean.Skeleton.LK

set_option linter.unusedSectionVars false

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ}

section BvmF2

variable [Nontrivial (EuclideanSpace ℝ (Fin d))] (P : P1ScoreLocal' q N d) {R : ℝ} (hR : 0 < R) {K : ℕ → ℕ}
  {x : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)} (hx : ∀ n, Function.Injective (x n))
  {Dset : Set (EuclideanSpace ℝ (Fin d))} {Θ : Set (Fin q → ℝ)} (hΘc : IsCompact Θ) (hΘcv : Convex ℝ Θ)
  (hΘU : Θ ⊆ P.U) (hΘ : Θ ∈ 𝓝 P.θ0)

local notation "Pe" => P1ScoreLocal.RetData.extend
  (P1ScoreLocal.retΘ (P1ScoreLocal'.toLocal P) hΘc hΘcv hΘU (mem_of_mem_nhds hΘ)) R hR

local notation "𝓜" => P1ScoreFamily.model (Pe) K x hx Θ Dset (P1ScoreFamily.fieldO (Pe) K x hx Dset)
  (P1ScoreFamily.trG (Pe) K x hx) (P1ScoreFamily.klG (Pe) K x hx) (P1ScoreFamily.klM' (Pe) K x hx)

/-- **`thm:bvm` / `prop:bvm` (full likelihood, fixed design, no noise) from the paper's assumptions only**:
`P : P1ScoreLocal'` with the `C²` clause `hC2` (`ass:ellip`, `ass:score`(a)), design in a bounded set with
`Kₙ ≥ 1`, `Kₙ → ∞`, `2γ_a ≤ d`, `ass:info`, `ass:ident` for `Θ × H` (`H ⊆ H' ∩ B(η₀,R)`); for the nuisance prior a
point mass at `η* ∈ H` or any probability on `H`, `BvMAt` (posterior of `Δₙ⁻¹(ϑ-ϑ₀)` asymptotically
`N(Γₙ⁻¹Zₙ(η₀), Γₙ⁻¹)` in total variation in `P₀`-probability, for every prior density bounded, continuous and
positive at `ϑ₀`). No named inputs. -/
theorem thm_bvm_paper_F2 (hC2 : P.ScoreC2) (hD : Bornology.IsBounded Dset) (hxD : ∀ n j, x n j ∈ Dset)
    (hK : ∀ n, 1 ≤ K n) (hKt : Tendsto K atTop atTop) (hγd : ∀ a, 2 * P.γ a ≤ d) [FiniteDimensional ℝ N]
    [MeasurableSpace N] [BorelSpace N] (hinfo : InfoAss (𝓜))
    {H : Set N} (hid : IdentAss (𝓜) H) (hH : H ⊆ P.H') (hHR : H ⊆ Metric.ball P.η0 R)
    {ηs : N} (hηs : ηs ∈ H) :
    ∀ H₁ ∈ ({{ηs}, H} : Set (Set N)), BvMAt (𝓜).E (𝓜).Uθ H₁ := by
  have hJ := P.jointC2_extend hC2 (P1ScoreLocal.retΘ (P1ScoreLocal'.toLocal P) hΘc hΘcv hΘU (mem_of_mem_nhds hΘ))
    hR
  have hU : (Pe).U ∈ 𝓝 (Pe).θ0 := hJ.1.mem_nhds (Pe).θ0_mem
  exact thm_bvm_paper_F P hR hx hΘc hΘcv hΘU hΘ hD hxD hK hKt hγd hinfo
    ((Pe).sigC1Hyp_model hx hJ hD hxD hK hU hKt hγd hinfo)
    ((Pe).lkTailHS_model hx hJ hD hxD hK hU hKt hγd hinfo) hid hH hHR hηs

end BvmF2

end MLEJets.Bridge
