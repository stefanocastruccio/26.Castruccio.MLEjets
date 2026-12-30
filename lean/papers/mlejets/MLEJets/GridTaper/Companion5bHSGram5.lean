import MLEJets.GridTaper.Companion5bHSGram4
import MLEJets.GridTaper.Companion5bDerivB2
/-!
# Companion Theorem 5(b), HS (Gram part), the derivatives in input (ii) of `hsGramDet_unif_of_deriv`

For `β₀ ∈ 𝓑` with `d < 2β₀` and `B^h_0(k;β₀) ≠ 0`, the coordinates of `β' ↦ Q(c)∇m_k(μ, β')` are differentiable at
`β₀`, with explicit derivatives:
* `hasDerivAt_Qc_gradm_cast`: coordinate `i ≤ J`: `∂(B_i/B_0) = (∂B_i·B_0 - B_i·∂B_0)/B_0²`;
* `hasDerivAt_Qc_gradm_last`: the `β`-coordinate `λ(β') + c·B_0/B_0`:
  `∑_j μ_j (∂²B_j·B_0 - ∂B_j·∂B_0)/B_0² + c(∂B_0·B_0 - B_0·∂B_0)/B_0²`, with `∂²B_j = B^h(∂²_βb_j)`.
What remains for input (ii)–(iii) is the size bound `M_{N,k,l}` of these derivatives (`|k|^{-γ_i}log|k|` resp.
`log²|k|` after normalization) uniformly on `|β' - β| ≤ h^{d/4}log^{-3/2}`.
-/

open MeasureTheory ProbabilityTheory Filter GaussianLean Metric Matrix AsymptoticStats Set
open scoped Real Topology

noncomputable section

namespace Microergodic.C5b

variable {d J : ℕ} {D : GridDesign d J} {bβ eβ ℓ : ℝ → Fin (J + 1) → Freq d → ℝ}
  {μ : Fin (J + 1) → ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR lo hi : ℝ}

lemma Qc_gradm_cast (c : ℝ) (N : ℕ) (β' : ℝ) (k : Fin d → ℤ) (i : Fin (J + 1)) :
    (Qc c *ᵥ gradm D bβ N μ β' k) i.castSucc = Bh D bβ N β' i k / Bh D bβ N β' 0 k := by
  rw [Qc_mulVec_apply]
  simp [Fin.castSucc_ne_last i, gradm, snoc, Fin.snoc_castSucc]

lemma Qc_gradm_last (c : ℝ) (N : ℕ) (β' : ℝ) (k : Fin d → ℤ) :
    (Qc c *ᵥ gradm D bβ N μ β' k) (Fin.last (J + 1)) =
      ∑ j, μ j * dBh D bβ N β' j k / Bh D bβ N β' 0 k + c * (Bh D bβ N β' 0 k / Bh D bβ N β' 0 k) := by
  rw [Qc_mulVec_apply, ite_eq_left rfl]
  have h0 : (0 : Fin (J + 2)) = Fin.castSucc 0 := rfl
  simp only [gradm, snoc, h0, Fin.snoc_castSucc, Fin.snoc_last]

/-- The derivative of coordinate `i ≤ J` of `β' ↦ Q(c)∇m_k(μ, β')`. -/
theorem hasDerivAt_Qc_gradm_cast (A : AssD bβ eβ ℓ lo hi β γ γR) (hγ : ∀ j, 0 ≤ γ j) {β₀ : ℝ}
    (hβ₀ : β₀ ∈ Set.Ioo lo hi) (hd2 : (d : ℝ) < 2 * β₀) (c : ℝ) (N : ℕ) (k : Fin d → ℤ)
    (hB0 : Bh D bβ N β₀ 0 k ≠ 0) (i : Fin (J + 1)) :
    HasDerivAt (fun β' => (Qc c *ᵥ gradm D bβ N μ β' k) i.castSucc)
      ((dBh D bβ N β₀ i k * Bh D bβ N β₀ 0 k - Bh D bβ N β₀ i k * dBh D bβ N β₀ 0 k) /
        Bh D bβ N β₀ 0 k ^ 2) β₀ := by
  have e : (fun β' => (Qc c *ᵥ gradm D bβ N μ β' k) i.castSucc) =
      fun β' => Bh D bβ N β' i k / Bh D bβ N β' 0 k := funext fun β' => Qc_gradm_cast c N β' k i
  rw [e]
  exact (A.hasDerivAt_Bh hγ hβ₀ hd2 i D N k).div (A.hasDerivAt_Bh hγ hβ₀ hd2 0 D N k) hB0

/-- The derivative of the `β`-coordinate of `β' ↦ Q(c)∇m_k(μ, β')`. -/
theorem hasDerivAt_Qc_gradm_last (A : AssD bβ eβ ℓ lo hi β γ γR) (hγ : ∀ j, 0 ≤ γ j) {β₀ : ℝ}
    (hβ₀ : β₀ ∈ Set.Ioo lo hi) (hd2 : (d : ℝ) < 2 * β₀) (c : ℝ) (N : ℕ) (k : Fin d → ℤ)
    (hB0 : Bh D bβ N β₀ 0 k ≠ 0) :
    HasDerivAt (fun β' => (Qc c *ᵥ gradm D bβ N μ β' k) (Fin.last (J + 1)))
      (∑ j, μ j * ((gridB (fun ω => iteratedDeriv 2 (fun b => bβ b j ω) β₀) D.χ (D.h N) (D.t N)
            (freqPt D.L k) * Bh D bβ N β₀ 0 k - dBh D bβ N β₀ j k * dBh D bβ N β₀ 0 k) / Bh D bβ N β₀ 0 k ^ 2) +
        c * ((dBh D bβ N β₀ 0 k * Bh D bβ N β₀ 0 k - Bh D bβ N β₀ 0 k * dBh D bβ N β₀ 0 k) /
          Bh D bβ N β₀ 0 k ^ 2)) β₀ := by
  have e : (fun β' => (Qc c *ᵥ gradm D bβ N μ β' k) (Fin.last (J + 1))) =
      fun β' => ∑ j, μ j * (dBh D bβ N β' j k / Bh D bβ N β' 0 k) +
        c * (Bh D bβ N β' 0 k / Bh D bβ N β' 0 k) := by
    funext β'
    rw [Qc_gradm_last]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [e]
  have hB := A.hasDerivAt_Bh hγ hβ₀ hd2 0 D N k
  have h1 : HasDerivAt (fun β' => ∑ j, μ j * (dBh D bβ N β' j k / Bh D bβ N β' 0 k))
      (∑ j, μ j * ((gridB (fun ω => iteratedDeriv 2 (fun b => bβ b j ω) β₀) D.χ (D.h N) (D.t N)
            (freqPt D.L k) * Bh D bβ N β₀ 0 k - dBh D bβ N β₀ j k * dBh D bβ N β₀ 0 k) /
              Bh D bβ N β₀ 0 k ^ 2)) β₀ :=
    HasDerivAt.fun_sum fun j _ => ((A.hasDerivAt_dBh hγ hβ₀ hd2 j D N k).div hB hB0).const_mul (μ j)
  exact h1.add ((hB.div hB hB0).const_mul c)

/-- **`B^h_0(k;β') > 0` for every `β' ∈ 𝓑` with `d < 2β'`** (the design facts from the model at the true `β`,
positivity and integrability of `b_0(·;β')` from Assumption 4). -/
theorem Bh0_pos_of_mem {f : Freq d → ℝ} (Mo : GridModelPaper (withBasis D (bβ β)) f μ (eβ β) β γ γR)
    (A : AssD bβ eβ ℓ lo hi β γ γR) (hγ : ∀ j, 0 ≤ γ j) {β' : ℝ} (hβ' : β' ∈ Set.Ioo lo hi)
    (hd2 : (d : ℝ) < 2 * β') (N : ℕ) (k : Fin d → ℤ) : 0 < Bh D bβ N β' 0 k := by
  have P := Mo.positivity
  obtain ⟨ε, hε, -, bound, hbi, hb⟩ := A.iterDeriv_dom hγ hβ' hd2 0 (by norm_num) 0
  have hint : Integrable (bβ β' 0) :=
    hbi.mono' ((A.assC β' hβ').meas 0).aestronglyMeasurable
      (Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs]; simpa [iteratedDeriv_zero] using hb ω β' (mem_ball_self hε))
  have hsub : ({β'} : Set ℝ) ⊆ Set.Ioo lo hi := Set.singleton_subset_iff.2 hβ'
  obtain ⟨M, c₁, c₂, C, hc₁, hU⟩ := A.assC_unif {β'} hsub isCompact_singleton
  have hpos : ∀ ω, 0 < bβ β' 0 ω := fun ω =>
    lt_of_lt_of_le (by positivity) ((hU β' rfl).2.1 ω).1
  exact gridB_pos hint hpos (P.h_ne N) ((withBasis D (bβ β)).t_injective (P.h_ne N) (P.pts_inj N))
    (P.chi_hit N) _

end Microergodic.C5b
