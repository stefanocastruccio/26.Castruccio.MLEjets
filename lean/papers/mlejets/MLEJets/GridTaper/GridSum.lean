import MLEJets.GridTaper.TaperLemma
import GaussianLean.Lattice.CellSums

/-!
# Tapered exponentials V: lattice sums on grids (`lem:tv-gridsum`(a)) (route 4)

* `cell_sum_le`: for pairwise disjoint measurable cells `Q_k ⊂ A` of measure `ν` and values with
  `val_k ≤ C g(ω)` on `Q_k` (`g ≥ 0` integrable on `A`), `ν ∑_k val_k ≤ C ∫_A g`: "`ν∑_k ō(k)²` is at most `C` times the
  integral over the union of the cells, as `ō` is comparable within a cell".
* `tv_gridsum_a`: **`lem:tv-gridsum`(a)**: from `lem:taper`(4) (`taper_four`), with `osc_R(s)(k) ≤ C_R ō(k)`,
  `ν ∑_{k∈K} (σ_k - s(k))² ≤ 3 (C_R² C_*² ∫_{C_h} ō² + C² τ'^2_{R,A} C_*² ∫_{C_h} m̄² + ν #K C_M² ‖s‖_∞² h^{2M})`;
  with the paper's count `#K ≤ C h^{-d}` the last term is `C_M h^{2M-d} ‖s‖_∞²`.

`cell_sum_le` and `tv_gridsum_a` are in `GaussianLean.Lattice.CellSums` (general); this file keeps the grid statement.
-/

noncomputable section
set_option linter.unusedSectionVars false
namespace GaussianLean.TaperGrid
open MeasureTheory Complex Set GaussianLean.Taper GaussianLean.Poisson
open scoped Real RealInnerProductSpace
set_option autoImplicit false

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **`lem:tv-gridsum`(a)** on the grid: `σ_k = ⟨Su_k,u_k⟩`. Fix `A ≥ 0`, `C_* ≥ 1`. There is `C` such that for every
`M ≥ 0` there are `C_M`, `h₀ > 0` with: for `h ≤ h₀`, a finite family of points `pt k ∈ C_h^δ` with disjoint
measurable cells `Q_k ⊂ C_h` of measure `ν`, `s`, `m̄`, `ō` as in the lemma (`osc_R(s)(pt k) ≤ C_R ō(pt k)`, `m̄`,`ō`
comparable on cells),
`ν ∑_k (σ_k - s(k))² ≤ 3 (C_R² C_*² ∫_{C_h} ō² + C² τ'^2_{R,A} C_*² ∫_{C_h} m̄² + ν #K C_M² ‖s‖_∞² h^{2M})`. -/
theorem tv_gridsum_a_grid {F : ℝ → E → ℝ} {β Cf c0 CI δ : ℝ} (hF : GridHyp F β Cf c0 CI)
    {χ : E → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    {A Cs : ℝ} (hA : 0 ≤ A) (hCs : 1 ≤ Cs) :
    ∃ C, 0 ≤ C ∧ ∀ M : ℝ, 0 ≤ M → ∃ CM, 0 ≤ CM ∧ ∃ h0 > 0, ∀ h : ℝ, 0 < h → h ≤ h0 →
      ∀ {ι : Type} (K : Finset ι) (Q : ι → Set E) (pt : ι → E) (ν : ℝ),
      (∀ k ∈ K, MeasurableSet (Q k)) → Set.PairwiseDisjoint (↑K) Q → (∀ k ∈ K, Q k ⊆ Ch h) → 0 ≤ ν →
      (∀ k ∈ K, volume.real (Q k) = ν) → (∀ k ∈ K, volume (Q k) < ⊤) → (∀ k ∈ K, pt k ∈ Chd h δ) →
      ∀ (s mb ob : E → ℝ) (Sinf R CR : ℝ), Measurable s → (∀ ω, |s ω| ≤ mb ω) →
        (∀ ω ξ, mb (ω + ξ) ≤ Cs * (1 + ‖ξ‖) ^ A * mb ω) → (∀ ω, |s ω| ≤ Sinf) → 0 ≤ R → 0 ≤ CR →
        (∀ ω, 0 ≤ ob ω) → IntegrableOn (fun ω => ob ω ^ 2) (Ch h) → IntegrableOn (fun ω => mb ω ^ 2) (Ch h) →
        (∀ k ∈ K, ∀ ξ : E, ‖ξ‖ ≤ R → |s (pt k + ξ) - s (pt k)| ≤ CR * ob (pt k)) →
        (∀ k ∈ K, ∀ ω ∈ Q k, ob (pt k) ≤ Cs * ob ω) → (∀ k ∈ K, ∀ ω ∈ Q k, mb (pt k) ≤ Cs * mb ω) →
        ν * ∑ k ∈ K, (sQ (F h) s h χ (pt k) / Nk (F h) h χ (pt k) - s (pt k)) ^ 2 ≤
          3 * (CR ^ 2 * Cs ^ 2 * (∫ ω in Ch h, ob ω ^ 2) +
            (C * tauT χ (A + 2 * β) R) ^ 2 * Cs ^ 2 * (∫ ω in Ch h, mb ω ^ 2) +
            ν * K.card * (CM * Sinf * h ^ M) ^ 2) := by
  obtain ⟨C, hC, h4⟩ := taper_four hF hχ hne hδ hδ1 hA hCs
  refine ⟨C, hC, fun M hM => ?_⟩
  obtain ⟨CM, hCM, h0, hh0, h4'⟩ := h4 M hM
  refine ⟨CM, hCM, h0, hh0, fun h hh hh0' ι K Q pt ν hm hdisj hsub hν0 hν hfin hpt s mb ob Sinf R CR
    hs hsm hmb hsinf hR hCR hob0 hobi hmbi hosc hobc hmbc => ?_⟩
  have hmb0 : ∀ ω, 0 ≤ mb ω := fun ω => (abs_nonneg _).trans (hsm ω)
  have hτ := tauT_nonneg χ (A + 2 * β) R
  refine tv_gridsum_a (CR := CR) (Cτ := C * tauT χ (A + 2 * β) R) (Cs := Cs) (CM := CM) (Sinf := Sinf)
    (hM := h ^ M) volume K Q hm hdisj hsub hν0 hν hfin pt
    (fun k => sQ (F h) s h χ (pt k) / Nk (F h) h χ (pt k)) s ob mb hob0 hmb0 hobi hmbi hCR
    (by positivity) (by linarith) (fun k hk => ?_) hobc hmbc
  have := h4' h hh hh0' (pt k) (hpt k hk) s mb Sinf R (CR * ob (pt k)) hs hsm hmb hsinf hR (hosc k hk)
  calc _ ≤ CR * ob (pt k) + C * tauT χ (A + 2 * β) R * mb (pt k) + CM * Sinf * h ^ M := this
    _ = _ := by ring

end GaussianLean.TaperGrid
