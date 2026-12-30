import AsymptoticStats.UniformLAN
import AsymptoticStats.UniformScore
import AsymptoticStats.ArgmaxQuadratic

/-!
# (d3) from the uniform score expansion along rays

`thm:lk-main`(d3) at a single nuisance value is the uniform quadratic approximation of the log-likelihood ratio on
balls. When `t ↦ Gₙ(tu)` has derivative `sₙ(tu)·u` (the score along the ray), the remainder
`Rₙ(u) = Gₙ(u) − (uᵀZₙ − ½uᵀΓₙu)` has `Rₙ(0) = 0` and `d/dt Rₙ(tu) = (sₙ(tu) − (Zₙ − Γₙ(tu)))·u`, so by the mean
value inequality `sup_{‖u‖≤T}|Rₙ(u)| ≤ qT · sup_{‖v‖≤T}‖sₙ(v) − (Zₙ − Γₙv)‖`. The uniform score expansion
`UnifScoreApprox` therefore gives `UnifQuadApproxOn` (for a log-likelihood that does not depend on the nuisance
argument, e.g. `H₁ = {η₀}`). No envelope or moment bound is used.

* `abs_dotProduct_le_card_mul`: `|w·u| ≤ q‖w‖‖u‖` (sup norms);
* **`unifQuadApproxOn_of_unifScoreApprox`**.

No `sorry`, no `axiom`.
-/

namespace AsymptoticStats

open MeasureTheory Filter Topology Matrix

variable {q : ℕ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]

/-- `|w·u| ≤ q‖w‖‖u‖` for the sup norms on `Fin q → ℝ`. -/
lemma abs_dotProduct_le_card_mul (w u : Fin q → ℝ) : |w ⬝ᵥ u| ≤ q * ‖w‖ * ‖u‖ := by
  unfold dotProduct
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have : ∀ i ∈ (Finset.univ : Finset (Fin q)), |w i * u i| ≤ ‖w‖ * ‖u‖ := fun i _ => by
    rw [abs_mul]
    exact mul_le_mul (by simpa [Real.norm_eq_abs] using norm_le_pi_norm w i)
      (by simpa [Real.norm_eq_abs] using norm_le_pi_norm u i) (abs_nonneg _) (norm_nonneg _)
  refine (Finset.sum_le_sum this).trans (le_of_eq ?_)
  simp [mul_assoc]

/-- **(d3) from the uniform score expansion along rays.** If eventually `Gₙ(0) = 0` and, for every `T`, eventually
`t ↦ Gₙ(tu)(ω)` has derivative `sₙ(tu)(ω)·u` at every `t ∈ [0,1]` for all `ω` and `‖u‖ ≤ T`, then `UnifScoreApprox P s Z Γ` gives the uniform quadratic approximation of
`Gₙ` on balls (uniformly in a nuisance argument on which `G` does not depend). -/
theorem unifQuadApproxOn_of_unifScoreApprox {N : Type*} {P : ∀ n, Measure (Ω n)}
    {G : ∀ n, (Fin q → ℝ) → Ω n → ℝ} {s : ∀ n, (Fin q → ℝ) → Ω n → (Fin q → ℝ)}
    {Z : ∀ n, Ω n → (Fin q → ℝ)} {Γ : ℕ → Matrix (Fin q) (Fin q) ℝ}
    (hG0 : ∀ᶠ n in atTop, ∀ ω, G n 0 ω = 0)
    (hray : ∀ T : ℝ, ∀ᶠ n in atTop, ∀ ω u, ‖u‖ ≤ T → ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ => G n (t • u) ω) (s n (t • u) ω ⬝ᵥ u) t)
    (hs : UnifScoreApprox P s Z Γ) (H₁ : Set N) :
    UnifQuadApproxOn P (fun n u (_ : N) ω => G n u ω) Z Γ H₁ := by
  intro T ε hε
  set δ : ℝ := ε / ((q : ℝ) * |T| + 1) with hδdef
  have hden : 0 < (q : ℝ) * |T| + 1 := by positivity
  have hδ : 0 < δ := div_pos hε hden
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hs T δ hδ)
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hG0, hray T] with n hG0n hrayn
  refine measure_mono fun ω hω => ?_
  obtain ⟨u, hu, η, -, hεu⟩ := hω
  by_contra hne
  simp only [Set.mem_ofPred_eq, not_exists, not_and, not_le] at hne
  -- the remainder along the ray
  set φ : ℝ → ℝ := fun t => G n (t • u) ω - quadCrit (Γ n) (Z n ω) (t • u) with hφ
  set φ' : ℝ → ℝ := fun t => (s n (t • u) ω - (Z n ω - Γ n *ᵥ (t • u))) ⬝ᵥ u with hφ'
  have hder : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ (φ' t) t := fun t ht => by
    have hq : HasDerivAt (fun t : ℝ => quadCrit (Γ n) (Z n ω) (t • u))
        (u ⬝ᵥ Z n ω - t * (u ⬝ᵥ Γ n *ᵥ u)) t := by
      have e : (fun t : ℝ => quadCrit (Γ n) (Z n ω) (t • u)) =
          fun t => t * (u ⬝ᵥ Z n ω) - (1 / 2) * (t ^ 2 * (u ⬝ᵥ Γ n *ᵥ u)) := by
        funext t
        simp only [quadCrit, smul_dotProduct, mulVec_smul, dotProduct_smul, smul_eq_mul]
        ring
      rw [e]
      have h1 := (hasDerivAt_id t).mul_const (u ⬝ᵥ Z n ω)
      have h2 := ((hasDerivAt_pow 2 t).mul_const (u ⬝ᵥ Γ n *ᵥ u)).const_mul (1 / 2 : ℝ)
      refine (h1.sub h2).congr_deriv ?_
      rw [show (2 : ℕ) - 1 = 1 from rfl, pow_one]
      push_cast
      ring
    convert (hrayn ω u hu t ht).sub hq using 1
    simp only [hφ', sub_dotProduct, mulVec_smul, smul_dotProduct, smul_eq_mul]
    rw [dotProduct_comm (Z n ω) u, dotProduct_comm (Γ n *ᵥ u) u]
  have hbd : ∀ t ∈ Set.Ico (0 : ℝ) 1, ‖φ' t‖ ≤ (q : ℝ) * δ * |T| := fun t ht => by
    have htu : ‖t • u‖ ≤ T := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht.2.le).trans hu
    have hw := (hne (t • u) htu).le
    rw [Real.norm_eq_abs]
    refine (abs_dotProduct_le_card_mul _ _).trans ?_
    have hT : ‖u‖ ≤ |T| := hu.trans (le_abs_self T)
    have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    calc (q : ℝ) * ‖s n (t • u) ω - (Z n ω - Γ n *ᵥ (t • u))‖ * ‖u‖ ≤ q * δ * ‖u‖ := by
          gcongr
      _ ≤ q * δ * |T| := by gcongr
  have hmv := norm_image_sub_le_of_norm_deriv_le_segment' (f := φ) (f' := φ')
    (fun t ht => (hder t ht).hasDerivWithinAt) hbd 1 (Set.right_mem_Icc.2 zero_le_one)
  have hφ0 : φ 0 = 0 := by simp [hφ, hG0n, quadCrit]
  have hφ1 : φ 1 = G n u ω - quadCrit (Γ n) (Z n ω) u := by simp [hφ]
  rw [hφ0, hφ1, sub_zero, sub_zero, mul_one, Real.norm_eq_abs] at hmv
  have hlt : (q : ℝ) * δ * |T| < ε := by
    have : (q : ℝ) * δ * |T| = δ * ((q : ℝ) * |T|) := by ring
    rw [this]
    calc δ * ((q : ℝ) * |T|) < δ * ((q : ℝ) * |T| + 1) := by nlinarith
      _ = ε := by rw [hδdef]; field_simp
  linarith

end AsymptoticStats
