import MLEJets.Bridge.GridCompanion5bMaternEv
import MLEJets.GridTaper.Companion5bThm5bHB
/-!
# Main-text `thm:grid`(c)(b), Matérn: discharging companion Theorem 5(b) via HB

`β' ↦ B^h_j(k; β')` is a finite combination of the parametric integrals `β' ↦ ∫ b_j(ω; β') cos⟨ω, x⟩ dω`; these are
measurable as soon as `(β', ω) ↦ b_j(ω; β')` is jointly measurable (`StronglyMeasurable.integral_prod_right`; no
integrability needed). Hence HB holds for every jointly measurable basis family, in particular for the Matérn basis
`mB a₀` (`b₀(ω; β') = (a₀ + |ω|²)^{-β'}`), and `thm5b'_of_HB` gives companion Theorem 5(b) for every design.

* **`C5b.measurable_Bh_of_joint`**: HB from joint measurability of the basis (general).
* **`measurable_Bh_mB`**, **`thm5b'_mB`**: HB and `Thm5b'` for the Matérn basis, any design.
* **`grid_paper_F_unknown_companion5b_matern_mB_paper`**: the (c)(b) clause for Matérn (`1 ≤ d ≤ 3`) with only
  the paper's conditions (no `h5`).
-/

open MeasureTheory ProbabilityTheory Filter GaussianLean Metric Matrix
open scoped Real Topology

noncomputable section

namespace Microergodic.C5b

variable {d J : ℕ}

/-- **HB from joint measurability of the basis family** (general). -/
theorem measurable_Bh_of_joint (D : GridDesign d J) {bβ : ℝ → Fin (J + 1) → Freq d → ℝ}
    (hb : ∀ j, Measurable fun p : ℝ × Freq d => bβ p.1 j p.2) :
    ∀ N j m, Measurable fun β' => Bh D bβ N β' j m := by
  intro N j m
  have hI : ∀ x : Freq d, Measurable fun β' => ∫ ω, bβ β' j ω * Real.cos (inner ℝ ω x) := by
    intro x
    have hj : Measurable (Function.uncurry fun β' ω => bβ β' j ω * Real.cos (inner ℝ ω x)) :=
      (hb j).mul (Real.measurable_cos.comp
        ((continuous_id.inner continuous_const).measurable.comp measurable_snd))
    exact (hj.stronglyMeasurable.integral_prod_right (ν := (volume : Measure (Freq d)))).measurable
  unfold Bh gridB coefCov gridCov specCov
  refine Complex.measurable_re.comp ?_
  refine Finset.measurable_sum _ fun t _ => Finset.measurable_sum _ fun u _ => ?_
  exact measurable_const.mul (Complex.measurable_ofReal.comp (hI _))

end Microergodic.C5b

open Real MeasureTheory Filter Topology GaussianLean GaussianLean.TaperGrid GaussianLean.Poisson ProbabilityTheory
open AsymptoticStats MLEJets.Bridge Microergodic GaussianLean.Skeleton

namespace MLEJets.Bridge

namespace MaternC5b

open Set GaussianLean.L2Compression MLEJets.Partials19b
open MLEJets.Bridge.MaternNuisD3 MLEJets.Bridge.MaternGrid GaussianLean.MaternKernel GaussianLean.Poisson

variable {d : ℕ}

local notation "EE" => EuclideanSpace ℝ (Fin d)

/-- **HB for the Matérn basis** `b₀(ω; β') = (a + |ω|²)^{-β'}`, any design. -/
theorem measurable_Bh_mB (a : ℝ) (D : Microergodic.GridDesign d 0) :
    ∀ N j m, Measurable fun β' => Microergodic.C5b.Bh D (mB (d := d) a) N β' j m :=
  Microergodic.C5b.measurable_Bh_of_joint D fun _ =>
    (measurable_const.add ((continuous_norm.measurable.comp measurable_snd).pow_const 2)).pow
      measurable_fst.neg

/-- **Companion Theorem 5(b) for the Matérn basis**, any design and parameters. -/
theorem thm5b'_mB (a : ℝ) (D : Microergodic.GridDesign d 0) {eβ ℓ : ℝ → Fin (0 + 1) → Freq d → ℝ}
    {f : Freq d → ℝ} {μ : Fin (0 + 1) → ℝ} {β : ℝ} {γ : Fin (0 + 1) → ℝ} {γR lo hi : ℝ} :
    Microergodic.C5b.Thm5b' D (mB a) eβ ℓ f μ β γ γR lo hi :=
  Microergodic.C5b.thm5b'_of_HB (measurable_Bh_mB a D)

variable {τ₀ β₀ : ℝ} {c η0 ηs : P3Vec 1} {ρ ρ' : ℝ}

/-- **Main-text `thm:grid`(c)(b), Matérn (`1 ≤ d ≤ 3`), companion 5(b) pilot, only the paper's conditions**:
`grid_paper_F_unknown_companion5b_matern_mB_paperD` with `h5` discharged by `thm5b'_mB`. There is a smooth taper
`χ ≢ 0` with compact support in `int D` (in a cube of side `Lc`) for which the (c)(b) clause holds. Remaining inputs:
the atoms `A` (data) and the tuning range of `η` and `hi > β₀` (free choices of the procedure). -/
theorem grid_paper_F_unknown_companion5b_matern_mB_paper (hd : 1 ≤ d) (hd3 : d ≤ 3) (hβ : (d : ℝ) < 2 * β₀)
    (hρ : ρ < ρ') (hc : ρ' < c.ofLp 0) (hη0 : η0 ∈ Metric.closedBall c ρ) (hηs : ηs ∈ Metric.closedBall c ρ)
    (N : ℕ → ℕ) (noise : Option (Fin (0 + 2))) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set EE} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    (hcl : Dd ⊆ closure (interior Dd))
    (A : P3Atoms (0 + 2) 1 (centNuisCov (nassHS (τ₀ := τ₀) hd3 hβ hρ hc hη0) (nU_isOpen β₀) (nU_convex β₀)
      (nX0_mem τ₀ β₀) N (centDelta Dd (nL ηs) (nX0 τ₀ β₀) h) noise h m
      (centDelta_pos ((nassHS (τ₀ := τ₀) hd3 hβ hρ hc hη0).F ηs hηs) hd hh hh1 hDd0
        (nhG_seq hd (pos_of_mem_H hρ hc hηs) hβ hDd0 hh hh1 htend)) hh hh1 hm).toCovData.N)
    {hi : ℝ} (hhi : β₀ < hi) {η : ℝ} (hη1 : (d : ℝ) / (8 * β₀) < η)
    (hη2 : η < min (1 / 2) (1 - d / (4 * min (C5b.gam1 (fun _ : Fin (0 + 1) => (0 : ℝ)) 2) 2))) :
    ∃ (χ : Freq d → ℝ) (Lc : ℝ) (hL : 0 < Lc) (hχs : ContDiff ℝ (⊤ : ℕ∞) χ) (hχc : HasCompactSupport χ)
      (hcube : ∃ a : Freq d, tsupport χ ⊆ {x | ∀ i, a i ≤ x i ∧ x i ≤ a i + Lc})
      (hχD : tsupport χ ⊆ interior Dd) (x₀ : Freq d) (hx₀ : χ x₀ ≠ 0),
      type_of% (grid_paper_F_unknown_companion5b_matern_mB_ev hd hd3 hβ hρ hc hη0 hηs N noise h m hh hh1 hm htend
        hDm hDd hDd0 hDf hgrid A hL one_pos (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) hχs hχc
        hcube (hχD.trans interior_subset) hx₀ (fun N₀ => thm5b'_mB _ _) hhi hη1 hη2) := by
  obtain ⟨χ, Lc, hLc, hχs, hχc, hcube, hχD, x₀, hx₀, H⟩ :=
    grid_paper_F_unknown_companion5b_matern_mB_paperD (τ₀ := τ₀) hd hd3 hβ hρ hc hη0 hηs N noise h m hh hh1 hm
      htend hDm hDd hDd0 hDf hgrid hcl A hhi hη1 hη2
  exact ⟨χ, Lc, hLc, hχs, hχc, hcube, hχD, x₀, hx₀, H fun N₀ => thm5b'_mB _ _⟩

end MaternC5b

end MLEJets.Bridge
