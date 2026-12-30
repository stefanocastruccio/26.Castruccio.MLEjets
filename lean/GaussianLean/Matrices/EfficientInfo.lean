import GaussianLean.Traces.HSTestVectors

/-!
# Efficient information: the Schur complement in variational form

Moved from `MLEJets.Qucommute` (general part). Namespace `GaussianLean.R1` kept. For the block information matrix
`[[a, γᵀ], [γ, B]]`, `effQuad a γ B x = a - 2γᵀx + xᵀBx` is the information in the direction `e_J - x` and
`effInfo = inf_x effQuad` the efficient information about the first coordinate:
* `effQuad_ge`, `effInfo_bounds`: `a - |γ|²/c ≤ effInfo ≤ a` when `B ≥ cI`;
* `effInfo_bounds_normalized`: the same after the rescaling `Δ = diag(δ_J, δ)`.
-/

namespace GaussianLean.R1

open Matrix

set_option linter.unusedSectionVars false

/-! ## Efficient information (Schur complement in variational form) -/

section Efficient

variable {κ : Type*} [Fintype κ]

/-- Information in the direction `e_J - x` for the block information matrix `[[a, γᵀ], [γ, B]]`
(`a = I_JJ`, `γ_b = I_Jb`, `B` the block of the other coordinates): `a - 2 γ·x + xᵀ B x`. -/
def effQuad (a : ℝ) (γ : κ → ℝ) (B : Matrix κ κ ℝ) (x : κ → ℝ) : ℝ := a - 2 * (γ ⬝ᵥ x) + x ⬝ᵥ (B *ᵥ x)

/-- **Efficient information** about `θ_J` with the other coordinates unknown: `inf_x I[e_J - x]` (for positive definite
`B` this is the Schur complement `a - γᵀ B⁻¹ γ`, the inverse of `(I⁻¹)_JJ`). -/
noncomputable def effInfo (a : ℝ) (γ : κ → ℝ) (B : Matrix κ κ ℝ) : ℝ := ⨅ x, effQuad a γ B x

/-- Scalar step: if `t² ≤ g s`, `s ≥ 0`, `c > 0`, then `-2t + c s ≥ -g/c`. -/
lemma quad_lower {t g s c : ℝ} (hc : 0 < c) (hs : 0 ≤ s) (hg : 0 ≤ g) (ht : t ^ 2 ≤ g * s) :
    -(g / c) ≤ -2 * t + c * s := by
  rw [neg_le, le_div_iff₀ hc]
  rcases hs.lt_or_eq with hs | hs
  · have : 0 ≤ s * (c ^ 2 * s - 2 * c * t + g) := by nlinarith [sq_nonneg (c * s - t)]
    have := (mul_nonneg_iff_of_pos_left hs).mp this
    nlinarith
  · subst hs
    have : t = 0 := by nlinarith [sq_nonneg t]
    subst this; nlinarith

/-- If `xᵀBx ≥ c|x|²` (`c > 0`), every direction gives `I[e_J - x] ≥ a - |γ|²/c`. -/
theorem effQuad_ge (a : ℝ) (γ : κ → ℝ) (B : Matrix κ κ ℝ) (c : ℝ) (hc : 0 < c)
    (hB : ∀ x, c * (x ⬝ᵥ x) ≤ x ⬝ᵥ (B *ᵥ x)) (x : κ → ℝ) :
    a - (γ ⬝ᵥ γ) / c ≤ effQuad a γ B x := by
  have hs : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hg : 0 ≤ γ ⬝ᵥ γ := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have := quad_lower hc hs hg (dot_sq_le γ x)
  have := hB x
  unfold effQuad; linarith

/-- **Schur complement bounds.** `a - |γ|²/c ≤ effInfo ≤ a` when `B ≥ cI`. -/
theorem effInfo_bounds (a : ℝ) (γ : κ → ℝ) (B : Matrix κ κ ℝ) (c : ℝ) (hc : 0 < c)
    (hB : ∀ x, c * (x ⬝ᵥ x) ≤ x ⬝ᵥ (B *ᵥ x)) :
    a - (γ ⬝ᵥ γ) / c ≤ effInfo a γ B ∧ effInfo a γ B ≤ a := by
  have hbdd : BddBelow (Set.range (effQuad a γ B)) :=
    ⟨a - (γ ⬝ᵥ γ) / c, by rintro _ ⟨x, rfl⟩; exact effQuad_ge a γ B c hc hB x⟩
  refine ⟨le_ciInf fun x => effQuad_ge a γ B c hc hB x, ?_⟩
  refine (ciInf_le hbdd 0).trans (le_of_eq ?_)
  simp [effQuad]

/-- **Rescaling.** With `Δ = diag(δ_J, δ)` (`δ_J² a = 1`, all `δ_b > 0`), if the normalized block
`Γ_{bb'} = δ_b δ_{b'} B_{bb'}` satisfies `yᵀΓy ≥ c|y|²`, then `effInfo ≥ a (1 - |Γ_{J·}|²/c)` with
`Γ_{Jb} = δ_J δ_b γ_b`; and `effInfo ≤ a`. -/
theorem effInfo_bounds_normalized (a δJ : ℝ) (γ δ : κ → ℝ) (B : Matrix κ κ ℝ) (c : ℝ) (hc : 0 < c)
    (hδJ : 0 < δJ) (hδ : ∀ b, 0 < δ b) (ha : δJ ^ 2 * a = 1)
    (hB : ∀ y : κ → ℝ, c * (y ⬝ᵥ y) ≤ ∑ b, ∑ b', δ b * δ b' * B b b' * y b * y b') :
    a * (1 - ((fun b => δJ * δ b * γ b) ⬝ᵥ (fun b => δJ * δ b * γ b)) / c) ≤ effInfo a γ B ∧
      effInfo a γ B ≤ a := by
  -- `B` itself is bounded below (with a constant depending on `δ`), so the infimum exists
  set Γγ : κ → ℝ := fun b => δJ * δ b * γ b
  have key : ∀ x, a * (1 - (Γγ ⬝ᵥ Γγ) / c) ≤ effQuad a γ B x := by
    intro x
    set z : κ → ℝ := fun b => x b / δ b
    have hxB : x ⬝ᵥ (B *ᵥ x) = ∑ b, ∑ b', δ b * δ b' * B b b' * z b * z b' := by
      simp only [dotProduct, mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun b' _ => ?_
      have := (hδ b).ne'; have := (hδ b').ne'
      simp only [z]; field_simp
    have hγx : γ ⬝ᵥ x = δJ⁻¹ * (Γγ ⬝ᵥ z) := by
      simp only [dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      have := (hδ b).ne'
      simp only [Γγ, z]; field_simp
    have hzz : 0 ≤ z ⬝ᵥ z := Finset.sum_nonneg fun i _ => mul_self_nonneg _
    have hg : 0 ≤ Γγ ⬝ᵥ Γγ := Finset.sum_nonneg fun i _ => mul_self_nonneg _
    -- `-2 δJ⁻¹ t + c s ≥ -δJ⁻² g / c` from `quad_lower` applied to `t' = δJ⁻¹ t`
    have hq := quad_lower (t := δJ⁻¹ * (Γγ ⬝ᵥ z)) (g := δJ⁻¹ ^ 2 * (Γγ ⬝ᵥ Γγ)) hc hzz (by positivity)
      (by rw [mul_pow, mul_assoc]; exact mul_le_mul_of_nonneg_left (dot_sq_le Γγ z) (by positivity))
    have ha' : a = δJ⁻¹ ^ 2 := by field_simp; linarith
    unfold effQuad
    rw [hxB, hγx]
    have := hB z
    have e : a * (1 - (Γγ ⬝ᵥ Γγ) / c) = a - δJ⁻¹ ^ 2 * (Γγ ⬝ᵥ Γγ) / c := by rw [ha']; ring
    rw [e]
    have : -(δJ⁻¹ ^ 2 * (Γγ ⬝ᵥ Γγ) / c) ≤ -2 * (δJ⁻¹ * (Γγ ⬝ᵥ z)) + c * (z ⬝ᵥ z) := hq
    linarith
  have hbdd : BddBelow (Set.range (effQuad a γ B)) := ⟨_, by rintro _ ⟨x, rfl⟩; exact key x⟩
  refine ⟨le_ciInf key, (ciInf_le hbdd 0).trans (le_of_eq ?_)⟩
  simp [effQuad]

end Efficient


end GaussianLean.R1
