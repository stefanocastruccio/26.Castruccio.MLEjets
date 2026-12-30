import MLEJets.GridTaper.Companion5bFluctB
/-!
# Companion Theorem 5(b), HSs step (d): assembling (HF) from parts (A) and (B)

* `isLittleOP_pi_of_coord` (general): coordinatewise `o_P(1)` gives `o_P(1)` in `Fin p → ℝ`;
* **`flucT_littleOP_of_parts`**: `flucT(β̃) = o_P(1)` from part (A) coordinatewise
  (`flucA_coord_littleOP`) and part (B) (`flucB_littleOP`), via `flucT_eq`;
* **`thm5b'_of_HB_parts`**: `Thm5b'` from HB and parts (A), (B) (through `thm5b'_of_HB_fluct`).
-/

open MeasureTheory ProbabilityTheory Filter GaussianLean Metric Matrix AsymptoticStats Set
open scoped Real Topology

noncomputable section

namespace Microergodic.C5b

/-- Coordinatewise `o_P(1)` gives `o_P(1)` for `Fin p → ℝ` (sup norm). -/
theorem isLittleOP_pi_of_coord {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)} {P : (N : ℕ) → Measure (Ω N)}
    {p : ℕ} {V : ∀ N, Ω N → Fin p → ℝ} (h : ∀ i, IsLittleOP P atTop (fun N ω => V N ω i) 1) :
    IsLittleOP P atTop V 1 := by
  have hs := isLittleOP_finset_sum (P := P) Finset.univ (X := fun i N ω => |V N ω i|) (fun i _ =>
    (h i).congr_norm (Eventually.of_forall fun N ω => by rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_abs]))
  refine hs.of_norm_le 1 (Eventually.of_forall fun N ω => ?_)
  rw [one_mul, Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun i _ => abs_nonneg _)]
  refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun i _ => abs_nonneg _)).2 fun i => ?_
  rw [Real.norm_eq_abs]
  exact Finset.single_le_sum (f := fun i => |V N ω i|) (fun i _ => abs_nonneg _) (Finset.mem_univ i)

variable {d J : ℕ} {D : GridDesign d J} {bβ eβ ℓ : ℝ → Fin (J + 1) → Freq d → ℝ} {f : Freq d → ℝ}
  {μ : Fin (J + 1) → ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR lo hi : ℝ}

/-- **(HF) from parts (A) and (B)** (via the exact split `flucT_eq`). -/
theorem flucT_littleOP_of_parts {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)}
    {P : (N : ℕ) → Measure (Ω N)} (ξ : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin (D.n N)))
    (βt : (N : ℕ) → (Fin (D.n N) → ℝ) → ℝ)
    (hA : ∀ l, IsLittleOP P atTop (fun N ω => (invSqrtD (D.K N) (aE D bβ N μ β) *ᵥ
      ∑ m ∈ D.K N, eK D bβ μ β N (ξ N ω).ofLp m • wK D bβ μ β N (βt N (ξ N ω).ofLp) m) l) 1)
    (hB : IsLittleOP P atTop (fun N ω =>
      (Real.sqrt (gramDiag (D.K N) (aE D bβ N μ β) (Fin.last (J + 1))))⁻¹ *
        ∑ m ∈ D.K N, eK D bβ μ β N (ξ N ω).ofLp m * nuK D bβ β N (βt N (ξ N ω).ofLp) m *
          muPart D bβ μ N (βt N (ξ N ω).ofLp) (ξ N ω).ofLp m) 1) :
    IsLittleOP P atTop (fun N ω => flucT D bβ μ β N (βt N (ξ N ω).ofLp) (ξ N ω).ofLp) 1 := by
  refine isLittleOP_pi_of_coord fun l => ?_
  have hAa := (hA l).congr_norm (Y := fun N ω => |(invSqrtD (D.K N) (aE D bβ N μ β) *ᵥ
      ∑ m ∈ D.K N, eK D bβ μ β N (ξ N ω).ofLp m • wK D bβ μ β N (βt N (ξ N ω).ofLp) m) l|)
    (Eventually.of_forall fun N ω => by rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_abs])
  have hBa := hB.congr_norm (Y := fun N ω => |(Real.sqrt (gramDiag (D.K N) (aE D bβ N μ β) (Fin.last (J + 1))))⁻¹ *
        ∑ m ∈ D.K N, eK D bβ μ β N (ξ N ω).ofLp m * nuK D bβ β N (βt N (ξ N ω).ofLp) m *
          muPart D bβ μ N (βt N (ξ N ω).ofLp) (ξ N ω).ofLp m|)
    (Eventually.of_forall fun N ω => by rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_abs])
  refine (hAa.add hBa).of_norm_le 1 (Eventually.of_forall fun N ω => ?_)
  rw [flucT_eq, one_mul, Pi.add_apply]
  simp only [Real.norm_eq_abs]
  refine (abs_add_le _ _).trans (le_trans (add_le_add le_rfl ?_) (le_abs_self _))
  rw [Pi.single_apply]
  split_ifs
  · exact le_rfl
  · exact abs_nonneg _

/-- **`Thm5b'` from HB and parts (A), (B) of step (d)** (the inputs of `flucA_coord_littleOP` /
`flucB_littleOP`). -/
theorem thm5b'_of_HB_parts
    (HB : ∀ N j m, Measurable fun β' => Bh D bβ N β' j m)
    (HA : RegC2 bβ eβ f lo hi → GridModelPaper (withBasis D (bβ β)) f μ (eβ β) β γ γR →
      AssD bβ eβ ℓ lo hi β γ γR →
      ∀ (Ω : ℕ → Type) (mΩ : ∀ N, MeasurableSpace (Ω N)) (P : (N : ℕ) → Measure (Ω N))
        [∀ N, IsProbabilityMeasure (P N)]
        (ξ : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin (D.n N))),
        (∀ N, HasLaw (ξ N) (multivariateGaussian 0 (D.S f N)) (P N)) →
        ∀ βt : (N : ℕ) → (Fin (D.n N) → ℝ) → ℝ, (∀ N, Measurable (βt N)) →
        IsLittleOP P atTop (fun N ω => βt N (ξ N ω).ofLp - β) (pilotRateH D) →
        ∀ l, IsLittleOP P atTop (fun N ω => (invSqrtD (D.K N) (aE D bβ N μ β) *ᵥ
          ∑ m ∈ D.K N, eK D bβ μ β N (ξ N ω).ofLp m • wK D bβ μ β N (βt N (ξ N ω).ofLp) m) l) 1)
    (HBp : RegC2 bβ eβ f lo hi → GridModelPaper (withBasis D (bβ β)) f μ (eβ β) β γ γR →
      AssD bβ eβ ℓ lo hi β γ γR →
      ∀ (Ω : ℕ → Type) (mΩ : ∀ N, MeasurableSpace (Ω N)) (P : (N : ℕ) → Measure (Ω N))
        [∀ N, IsProbabilityMeasure (P N)]
        (ξ : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin (D.n N))),
        (∀ N, HasLaw (ξ N) (multivariateGaussian 0 (D.S f N)) (P N)) →
        ∀ βt : (N : ℕ) → (Fin (D.n N) → ℝ) → ℝ, (∀ N, Measurable (βt N)) →
        IsLittleOP P atTop (fun N ω => βt N (ξ N ω).ofLp - β) (pilotRateH D) →
        IsLittleOP P atTop (fun N ω =>
          (Real.sqrt (gramDiag (D.K N) (aE D bβ N μ β) (Fin.last (J + 1))))⁻¹ *
            ∑ m ∈ D.K N, eK D bβ μ β N (ξ N ω).ofLp m * nuK D bβ β N (βt N (ξ N ω).ofLp) m *
              muPart D bβ μ N (βt N (ξ N ω).ofLp) (ξ N ω).ofLp m) 1) :
    Thm5b' D bβ eβ ℓ f μ β γ γR lo hi :=
  thm5b'_of_HB_fluct HB fun R Mo A Ω mΩ P _ ξ hξ βt hβm hβ =>
    flucT_littleOP_of_parts ξ βt (HA R Mo A Ω mΩ P ξ hξ βt hβm hβ) (HBp R Mo A Ω mΩ P ξ hξ βt hβm hβ)

end Microergodic.C5b
