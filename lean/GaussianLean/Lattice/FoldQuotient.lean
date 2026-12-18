import GaussianLean.Lattice.FoldingEuclid

/-!
# Quotient rule with relative bounds, and the folded score symbols `s = g_h / f_h` (`lem:fold`(3))

* `hasFDerivAt_div_relBound`: if `|u| ≤ a v`, `‖u'‖ ≤ a b v`, `‖v'‖ ≤ b' v`, `v > 0`, then `u/v` has derivative
  `v⁻¹u' - (u/v²)v'` of norm `≤ a(b + b')`.
* `foldSym_bounds`: for `f ≍ (1+|η|_∞)^{-s}` (`s > d`) with `‖∇f‖ ≤ A_f w₁ f` and `|g| ≤ A w_γ f`,
  `‖∇g‖ ≤ A w_γ w₁ f` (off the origin): `|g_h/f_h| ≤ A m_γ` everywhere, and on `C_h \ {0}` the quotient is
  differentiable with gradient `≤ A(2+A_f) w_γ w₁` (`lem:fold`(3), quotient rule).
-/

noncomputable section
namespace GaussianLean

open Real

variable {d : ℕ}

/-- **Quotient rule with relative bounds.** -/
theorem hasFDerivAt_div_relBound {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {u v : F → ℝ}
    {u' v' : F →L[ℝ] ℝ} {x : F} {a b b' : ℝ} (hu : HasFDerivAt u u' x) (hv : HasFDerivAt v v' x)
    (hv0 : 0 < v x) (hua : |u x| ≤ a * v x) (hu' : ‖u'‖ ≤ a * b * v x) (hv' : ‖v'‖ ≤ b' * v x) :
    HasFDerivAt (fun y => u y / v y) ((v x)⁻¹ • u' - (u x / v x ^ 2) • v') x ∧
      ‖(v x)⁻¹ • u' - (u x / v x ^ 2) • v'‖ ≤ a * (b + b') := by
  have hinv : HasFDerivAt (fun y => (v y)⁻¹) ((-(v x ^ 2)⁻¹) • v') x :=
    (hasDerivAt_inv hv0.ne').comp_hasFDerivAt x hv
  have hm := hu.mul hinv
  refine ⟨?_, ?_⟩
  · convert hm using 1
    · ext y; simp [div_eq_mul_inv]
    · ext y; simp [div_eq_mul_inv]; ring
  · have ha : 0 ≤ a := by
      by_contra hn; push Not at hn; nlinarith [abs_nonneg (u x)]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_inv, abs_of_pos hv0, abs_div,
      abs_of_pos (pow_pos hv0 2)]
    have h1 : (v x)⁻¹ * ‖u'‖ ≤ a * b := by
      rw [inv_mul_le_iff₀ hv0]; linarith
    have h2 : |u x| / v x ^ 2 * ‖v'‖ ≤ a * b' := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (pow_pos hv0 2)]
      have hb' : 0 ≤ b' * v x := (norm_nonneg _).trans hv'
      calc |u x| * ‖v'‖ ≤ (a * v x) * (b' * v x) :=
            mul_le_mul hua hv' (norm_nonneg _) (by positivity)
        _ = a * b' * v x ^ 2 := by ring
    linarith

lemma wEnv_zero (η : Fin d → ℝ) : wEnv 0 η = 1 := by unfold wEnv; simp

/-- **`lem:fold`(3) for the folded symbols** `s = g_h / f_h`. -/
theorem foldSym_bounds {f g : (Fin d → ℝ) → ℝ} {f' g' : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ}
    {A Af γ c C s h : ℝ} (hc : 0 < c) (hlo : ∀ η, c * (1 + ‖η‖) ^ (-s) ≤ f η)
    (hhi : ∀ η, f η ≤ C * (1 + ‖η‖) ^ (-s)) (hs : (d : ℝ) < s) (hγ : 0 ≤ γ) (hh : 0 < h) (hA : 0 ≤ A)
    (hAf : 0 ≤ Af) (hf : ∀ η, η ≠ 0 → HasFDerivAt f (f' η) η)
    (hf' : ∀ η, η ≠ 0 → ‖f' η‖ ≤ Af * wEnv 1 η * f η)
    (hg : ∀ η, η ≠ 0 → HasFDerivAt g (g' η) η) (hgf : ∀ η, |g η| ≤ A * wEnv γ η * f η)
    (hg'f : ∀ η, η ≠ 0 → ‖g' η‖ ≤ A * wEnv γ η * wEnv 1 η * f η) :
    (∀ ω, |foldSum h g ω / foldSum h f ω| ≤ A * mEnv h γ ω) ∧
    ∀ ω : Fin d → ℝ, ‖ω‖ ≤ π / h → ω ≠ 0 → ∃ D : (Fin d → ℝ) →L[ℝ] ℝ,
      HasFDerivAt (fun y => foldSum h g y / foldSum h f y) D ω ∧
        ‖D‖ ≤ A * (2 + Af) * wEnv γ ω * wEnv 1 ω := by
  have hf0 : ∀ η, 0 ≤ f η := fun η => le_trans (by positivity) (hlo η)
  have hC : 0 ≤ C := by have := (hf0 0).trans (hhi 0); simp at this; linarith
  have hpos : ∀ ω, 0 < foldSum h f ω := fun ω => foldSum_pos hc hlo hhi hs hh ω
  refine ⟨fun ω => ?_, fun ω hω hω0 => ?_⟩
  · have := fold_two_value_all hs hγ hh hA hC hf0 hhi hgf ω
    rw [abs_div, abs_of_pos (hpos ω), div_le_iff₀ (hpos ω)]; exact this
  · obtain ⟨hgd, hgb, hg'b⟩ := fold_two hs hγ hh hA hC hf0 hhi hg hgf hg'f hω hω0
    obtain ⟨hfd, -, hf'b⟩ := fold_two (g := f) (A := 1 + Af) (γ := 0) hs le_rfl hh (by positivity) hC hf0 hhi hf
      (fun η => by rw [wEnv_zero, abs_of_nonneg (hf0 η)]; nlinarith [hf0 η])
      (fun η hη => by
        rw [wEnv_zero, mul_one]
        refine (hf' η hη).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith)
          (wEnv_nonneg 1 η)) (hf0 η))) hω hω0
    rw [wEnv_zero, mul_one] at hf'b
    have hq := hasFDerivAt_div_relBound (a := A * wEnv γ ω) (b := wEnv 1 ω) (b' := (1 + Af) * wEnv 1 ω)
      hgd hfd (hpos ω) hgb hg'b hf'b
    exact ⟨_, hq.1, hq.2.trans (le_of_eq (by ring))⟩

end GaussianLean
