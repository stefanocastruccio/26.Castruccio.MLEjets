import MLEJets.NlBetaLower

/-!
# `prop:nlbeta`(a): `NlBetaInfoConcl` from a lower bound in `B(v)` and the diagonal upper bounds

Paper: `supp/part2.tex`, proof of `prop:nlbeta`(a), last sentences:

> "`vᵀIₙv ≥ cB(v) ≥ c{(v_τ²+v_β²)N_n^d + Σ_a v_a²∫_{|ω|≤N_n}m_a²}` […] and Assumption `ass:infoeps` follows as
> for Proposition `prop:nlorders`."

* **`nlBetaInfoConcl_of_bounds`**: suppose `c Σₐvₐ²wₙₐ ≤ vᵀIₙv` (lower bound with weights `w ≥ 0`), `Iₙ,ₐₐ ≤ Cwₙₐ`
  (diagonal upper bounds) and `wₙ,τ = wₙ,β = N_n^d`. Then `NlBetaInfoConcl` holds.
* **`nlbeta_infoConcl`**: on the noisy model with the smoothness as a coordinate, the diagonal upper bounds for `τ^c`
  and `β` are `info_τ_upper` and `info_β_upper`. So `NlBetaInfoConcl` (with `N_n = K_n^{1/(2β₀)}`) follows from the
  lower bound `vᵀIₙv ≥ cB(v)` and the diagonal upper bounds of the other coordinates.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBeta

open Filter Topology Matrix MLEJets.Bridge GaussianLean.Skeleton

lemma quad_single {ι : Type*} [Fintype ι] [DecidableEq ι] (I : Matrix ι ι ℝ) (a : ι) :
    (Pi.single a 1 : ι → ℝ) ⬝ᵥ (I *ᵥ Pi.single a 1) = I a a := by
  rw [mulVec_single, single_dotProduct]; simp

lemma sum_single_sq {ι : Type*} [Fintype ι] [DecidableEq ι] (w : ι → ℝ) (a : ι) :
    ∑ b, (Pi.single a 1 : ι → ℝ) b ^ 2 * w b = w a := by
  rw [Fintype.sum_eq_single a (fun b hb => by simp [Pi.single_apply, hb])]; simp

/-- **`NlBetaInfoConcl` from a weighted lower bound and diagonal upper bounds.** -/
theorem nlBetaInfoConcl_of_bounds {ι : Type*} [Fintype ι] [DecidableEq ι] (I : ℕ → Matrix ι ι ℝ) (iτ iβ : ι)
    (N : ℕ → ℝ) (d : ℕ) (w : ℕ → ι → ℝ) {c C : ℝ} (hc : 0 < c)
    (hw : ∀ᶠ n in atTop, w n iτ = N n ^ d ∧ w n iβ = N n ^ d) (hw0 : ∀ᶠ n in atTop, ∀ a, 0 ≤ w n a)
    (hlow : ∀ᶠ n in atTop, ∀ v : ι → ℝ, c * ∑ a, v a ^ 2 * w n a ≤ v ⬝ᵥ (I n *ᵥ v))
    (hup : ∀ᶠ n in atTop, ∀ a, I n a a ≤ C * w n a) :
    NlBetaInfoConcl I iτ iβ N d := by
  set C' := max C 1
  have hC' : 0 < C' := lt_of_lt_of_le one_pos (le_max_right _ _)
  refine ⟨c / C', C', div_pos hc hC', ?_⟩
  filter_upwards [hw, hw0, hlow, hup] with n ⟨hτ, hβ⟩ h0 hl hu
  have hle : c / C' ≤ c := div_le_self hc.le (le_max_right _ _)
  have hlo : ∀ a, c / C' * w n a ≤ I n a a := fun a => by
    have := hl (Pi.single a 1)
    rw [sum_single_sq, quad_single] at this
    exact (mul_le_mul_of_nonneg_right hle (h0 a)).trans this
  have hup' : ∀ a, I n a a ≤ C' * w n a := fun a =>
    (hu a).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (h0 a))
  refine ⟨hτ ▸ hlo iτ, hτ ▸ hup' iτ, hβ ▸ hlo iβ, hβ ▸ hup' iβ, fun v => ?_⟩
  calc c / C' * ∑ a, v a ^ 2 * I n a a ≤ c / C' * ∑ a, v a ^ 2 * (C' * w n a) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ =>
          mul_le_mul_of_nonneg_left (hup' a) (sq_nonneg _)) (div_pos hc hC').le
    _ = c * ∑ a, v a ^ 2 * w n a := by
        rw [div_mul_eq_mul_div, Finset.mul_sum, Finset.mul_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun a _ => ?_
        field_simp
    _ ≤ _ := hl v

namespace NlBetaFamily

variable {d q r : ℕ} (P : NlBetaFamily q r d) (L : ℕ → ℝ) (K : ℕ → ℕ)
  (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (Δ : ℕ → Fin (q + 1) → ℝ) (hΔ : ∀ n a, 0 < Δ n a)
  (σ0sq : ℝ) (hσ : 0 < σ0sq)

/-- **`prop:nlbeta`(a) on the noisy model with the smoothness as a coordinate, from its lower bound**: the
information in centred coordinates (centring `Lₙ = log N_n`, `N_n = K_n^{1/(2β₀)}`, designs in a bounded set,
`K_n → ∞`) satisfies `NlBetaInfoConcl`. The hypotheses are the lower bound `c Σₐvₐ²wₙₐ ≤ vᵀIₙv` with
`wₙ,τ = wₙ,β = N_n^d` (the paper's `vᵀIₙv ≥ cB(v)`) and the diagonal upper bounds `Iₙ,ₐₐ ≤ Cwₙₐ` for the coordinates
other than `τ^c` and `β`. The bounds for `τ^c` and `β` are `info_τ_upper` and `info_β_upper`. -/
theorem nlbeta_infoConcl (hd : 1 ≤ d) (hL : ∀ n, L n = Lsc P.β0 (K n)) {D : Set (EuclideanSpace ℝ (Fin d))}
    (hD : Bornology.IsBounded D) (hxD : ∀ n j, xd n j ∈ D) (A : P2Atoms (q + 1) r K)
    (hK : Tendsto K atTop atTop) (w : ℕ → Fin (q + 1) → ℝ) {c C : ℝ} (hc : 0 < c)
    (hwτ : ∀ n, w n (Fin.castSucc P.iτ) = noiseFreq P.β0 (K n) ^ d)
    (hwβ : ∀ n, w n (Fin.castSucc P.iβ) = noiseFreq P.β0 (K n) ^ d) (hw0 : ∀ n a, 0 ≤ w n a)
    (hlow : ∀ᶠ n in atTop, ∀ v : Fin (q + 1) → ℝ, c * ∑ a, v a ^ 2 * w n a ≤
      v ⬝ᵥ (((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).Info n 0
        ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).η0 *ᵥ v))
    (hup : ∀ᶠ n in atTop, ∀ a, a ≠ Fin.castSucc P.iτ → a ≠ Fin.castSucc P.iβ →
      ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).Info n 0 ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).η0 a a ≤
        C * w n a) :
    NlBetaInfoConcl (fun n => ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).Info n 0
        ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).η0) (Fin.castSucc P.iτ) (Fin.castSucc P.iβ)
      (fun n => noiseFreq P.β0 (K n)) d := by
  obtain ⟨Cτ, hCτ⟩ := P.info_τ_upper L K xd Δ hΔ σ0sq hσ hd hL hD hxD A
  obtain ⟨Cβ, hCβ⟩ := P.info_β_upper L K xd Δ hΔ σ0sq hσ hd hL hD hxD A
  have hK1 : ∀ᶠ n in atTop, 1 ≤ K n := hK.eventually_ge_atTop 1
  refine nlBetaInfoConcl_of_bounds _ _ _ _ d w (C := max C (max Cτ Cβ)) hc
    (Eventually.of_forall fun n => ⟨hwτ n, hwβ n⟩) (Eventually.of_forall hw0) hlow ?_
  filter_upwards [hup, hK1] with n hu hn a
  have hτβ : Fin.castSucc P.iτ ≠ Fin.castSucc P.iβ := fun h => P.τβ (Fin.castSucc_injective _ h)
  by_cases ha : a = Fin.castSucc P.iτ
  · subst ha
    have := hCτ n hn
    rw [Real.rpow_natCast, ← hwτ n] at this
    exact this.trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (hw0 n _))
  by_cases hb : a = Fin.castSucc P.iβ
  · subst hb
    have := hCβ n hn
    rw [Real.rpow_natCast, ← hwβ n] at this
    exact this.trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (hw0 n _))
  exact (hu a ha hb).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hw0 n a))

end NlBetaFamily

end MLEJets.NlBeta
