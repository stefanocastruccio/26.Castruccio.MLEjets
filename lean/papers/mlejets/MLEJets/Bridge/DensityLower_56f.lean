import MLEJets.Bridge.PdCubesLower_56f

/-!
# `prop:density`(b), the lower bound with the local density

* **`density_lower_56f`**: under `ass:nlequi`, `ass:nlnondeg` at the truth (`2γ_a ≤ d`), `|∇log f| ≤ C(1+|ω|)⁻¹`, `|∂D| = 0`: for every
  `θ > 0`, eventually, `vᵀI_nv ≥ (1-θ)vᵀĨ^ρ_nv` for all `v` in the span of the jet coordinates.

No `sorry`, no new axiom.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedVariables false

namespace MLEJets.Bridge.P1ScoreLocal'

open MeasureTheory Filter Topology Matrix Set Metric GaussianLean GaussianLean.Skeleton GaussianLean.Skeleton.LK
  GaussianLean.R1 GaussianLean.Taper MLEJets.NlMass MLEJets.Part1Lower MLEJets.DensCounterR56f MLEJets.DensityR56f

variable {q r d : ℕ} (P : P1ScoreLocal' q (P2Vec r) d) (σ0sq : ℝ)

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The factor lost at level `η`; it tends to `1` as `η → 0`. -/
def _root_.MLEJets.DensityR56f.Fη_56f (η : ℝ) : ℝ :=
  ((1 - η) / (1 + η) ^ 2) ^ 2 * ((1 - η) ^ 2 / (1 + η) ^ 2 - η) / ((1 + η) ^ 3 / (1 - η))

lemma _root_.MLEJets.DensityR56f.Fη_choice_56f {θ : ℝ} (hθ : 0 < θ) : ∃ η : ℝ, 0 < η ∧ η < 1 ∧ 1 - θ ≤ Fη_56f η := by
  have hc : ContinuousAt Fη_56f 0 := by
    unfold Fη_56f
    have a1 : ContinuousAt (fun η : ℝ => 1 - η) 0 := (continuous_const.sub continuous_id).continuousAt
    have a2 : ContinuousAt (fun η : ℝ => 1 + η) 0 := (continuous_const.add continuous_id).continuousAt
    have b1 : ((1 : ℝ) + 0) ^ 2 ≠ 0 := by norm_num
    have b2 : (1 : ℝ) - 0 ≠ 0 := by norm_num
    have h1 : ContinuousAt (fun η : ℝ => (1 - η) / (1 + η) ^ 2) 0 := a1.div₀ (a2.pow 2) b1
    have h2 : ContinuousAt (fun η : ℝ => (1 - η) ^ 2 / (1 + η) ^ 2) 0 := (a1.pow 2).div₀ (a2.pow 2) b1
    have h3 : ContinuousAt (fun η : ℝ => (1 + η) ^ 3 / (1 - η)) 0 := (a2.pow 3).div₀ a1 b2
    exact ((h1.pow 2).mul (h2.sub continuousAt_id)).div₀ h3 (by norm_num)
  have h0 : Fη_56f 0 = 1 := by unfold Fη_56f; norm_num
  have h4 : ∀ᶠ η in 𝓝 (0 : ℝ), 1 - θ ≤ Fη_56f η := hc.eventually (le_mem_nhds (by rw [h0]; linarith))
  obtain ⟨η, ⟨h5, h6⟩, h7⟩ := (((h4.and (eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num))).filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : ∀ᶠ η in 𝓝[>] (0 : ℝ), 0 < η)).exists
  exact ⟨η, h7, h6, h5⟩

/-- **`prop:density`(b)** (`supp/part2.tex`): `D` bounded with `|D| > 0`, `|∂D| = 0`; designs of `K_n → ∞` locations in `D` (repeats allowed; the
paper's `n` is `K_n`) with `ass:nlequi`; `ass:nlnondeg` at the truth (orders `γ_a ≤ d/2`) and `|∇log f| ≤ C(1+|ω|)⁻¹`; `σ_ε² > 0`: for every
`θ > 0`, `vᵀI_nv ≥ (1-θ)vᵀĨ^ρ_nv` for all large `n`, for all `v` in the span of the jet coordinates. -/
theorem density_lower_56f (hσ : 0 < σ0sq) (hd : 1 ≤ d) (hγd : ∀ a, 2 * P.γ a ≤ d) (hnd : P.NlNondegAt_53x) (hlg : P.LogGrad_56f) {D : Set E}
    (hD : Bornology.IsBounded D) (hvol : 0 < (volume D).toReal) (hfr : volume (frontier D) = 0)
    {ρ : E → ℝ} {m : ℕ} {rr : ℕ → ℝ} {Kn : ℕ → ℕ} {x : ∀ n : ℕ, Fin (Kn n) → E}
    (hKn : Tendsto Kn atTop atTop) (h : AssNlequi_56f P.s D ρ m rr x) :
    ∀ θ > (0 : ℝ), ∀ᶠ n in atTop, ∀ v : Fin q → ℝ,
      (1 - θ) * (v ⬝ᵥ (P.whittleRho_56f σ0sq D ρ (Kn n) *ᵥ v)) ≤ v ⬝ᵥ (P.jetInfo_53x Kn x σ0sq n *ᵥ v) := by
  classical
  intro θ hθ
  obtain ⟨η, hη, hη1, hFη⟩ := Fη_choice_56f hθ
  obtain ⟨cρ, hcρ, hρ⟩ := h.rho_pos
  have hDne : (closure D).Nonempty := by
    rw [closure_nonempty_iff, ← Set.ne_empty_iff_nonempty]
    rintro rfl; simp at hvol
  set ϱ := sSup (ρ '' closure D) with hϱd
  have hρp : ∀ y ∈ closure D, ρ y ≤ ϱ := fun y hy =>
    le_csSup (hD.isCompact_closure.image_of_continuousOn h.rho_cont).bddAbove (mem_image_of_mem _ hy)
  have hϱ : 0 < ϱ := by obtain ⟨y, hy⟩ := hDne; exact hcρ.trans_le ((hρ y hy).trans (hρp y hy))
  set cD := (volume D).toReal * (cρ / ϱ) ^ 2 with hcD
  have hcD0 : 0 < cD := by positivity
  have h1η : 0 < 1 - η := by linarith
  obtain ⟨L, hL, I, ρm, χ, hI, hv, hm, hχ⟩ := pd_cubes_56f hD hfr h.rho_cont hcρ hρ hη (δ := η * cD) (by positivity)
  set ζ := η * cD / (L ^ d * ((I.card : ℝ) + 1) * (2 + η⁻¹)) with hζd
  have hζ : 0 < ζ := by positivity
  filter_upwards [P.cubes_lower_56f σ0sq hσ hd hγd hnd hlg hD hKn h hcρ hϱ hρp hη hη1 hL hI hm hχ ζ hζ, hKn.eventually_ge_atTop 1] with n hn hn1 v
  have hlow := hn v
  obtain ⟨hr1, hr2⟩ := P.rho_reduce_56f σ0sq hσ hd hn1 hD h.rho_cont hcρ hρ hρp hϱ hη (δ := η * cD) (by positivity) hL hI hv hm v
  rw [(P.quad_rho_56f σ0sq hσ hd hn1 hD h.rho_cont hcρ hρ hρp hϱ v).2]
  set R := ∫ x in D, P.Jl_56f σ0sq (ρ x) (Kn n) v
  set J := P.Jl_56f σ0sq ϱ (Kn n) v with hJ
  set Q := v ⬝ᵥ (P.jetInfo_53x Kn x σ0sq n *ᵥ v)
  set Sg := ∑ k ∈ I, P.Jl_56f σ0sq (ρm k) (Kn n) v
  have hJ0 : 0 ≤ J := P.Jl_nonneg_56f σ0sq _ _ v
  have hR0 : 0 ≤ R := le_trans (by positivity) hr2
  have hLd : 0 < L ^ d := by positivity
  have hp : 0 < (2 * Real.pi) ^ d := by positivity
  set lamb := ((1 - η) / (1 + η) ^ 2) ^ 2 with hlam
  have hlam0 : 0 < lamb := by positivity
  set Γ' := (1 + η) ^ 3 / (1 - η) with hΓ'
  have hΓ'0 : 0 < Γ' := by positivity
  have hsum : ∑ k ∈ I, ((1 - η) * (P.Jl_56f σ0sq (ρm k) (Kn n) v - 2 * (ζ * J)) - η⁻¹ * (ζ * J)) =
      (1 - η) * Sg - I.card * ((2 * (1 - η) + η⁻¹) * (ζ * J)) := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]; ring
  rw [hsum] at hlow
  have h1 : (1 - η) * R / (1 + η) ^ 2 ≤ L ^ d * Sg := by
    rw [div_le_iff₀ (by positivity)]
    have : η * cD * J ≤ η * R := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hr2 hη.le
    linarith
  have h2 : L ^ d * (I.card * ((2 * (1 - η) + η⁻¹) * (ζ * J))) ≤ η * R := by
    have h3 : (I.card : ℝ) * (2 * (1 - η) + η⁻¹) ≤ (I.card + 1) * (2 + η⁻¹) := by
      have : (0 : ℝ) < η⁻¹ := inv_pos.2 hη
      have : (0 : ℝ) ≤ I.card := Nat.cast_nonneg _
      exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
    calc L ^ d * (I.card * ((2 * (1 - η) + η⁻¹) * (ζ * J))) = L ^ d * (I.card * (2 * (1 - η) + η⁻¹)) * (ζ * J) := by ring
      _ ≤ L ^ d * ((I.card + 1) * (2 + η⁻¹)) * (ζ * J) := by gcongr
      _ = η * (cD * J) := by simp only [ζ]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hr2 hη.le
  have h3 : lamb * (((1 - η) ^ 2 / (1 + η) ^ 2 - η) * R) ≤ (2 * Real.pi) ^ d * (Γ' * (2 * Q)) := by
    have h4 := mul_le_mul_of_nonneg_left hlow hLd.le
    have e1 : L ^ d * ((2 * Real.pi / L) ^ d * (Γ' * (2 * Q))) = (2 * Real.pi) ^ d * (Γ' * (2 * Q)) := by
      rw [div_pow]; field_simp
    rw [e1] at h4
    refine le_trans ?_ h4
    have e2 : L ^ d * (lamb * ((1 - η) * Sg - I.card * ((2 * (1 - η) + η⁻¹) * (ζ * J)))) =
        lamb * ((1 - η) * (L ^ d * Sg) - L ^ d * (I.card * ((2 * (1 - η) + η⁻¹) * (ζ * J)))) := by ring
    rw [e2]
    refine mul_le_mul_of_nonneg_left ?_ hlam0.le
    have h5 := mul_le_mul_of_nonneg_left h1 h1η.le
    have e3 : ((1 - η) ^ 2 / (1 + η) ^ 2 - η) * R = (1 - η) * ((1 - η) * R / (1 + η) ^ 2) - η * R := by ring
    rw [e3]; linarith
  have h6 : Fη_56f η * (1 / (2 * (2 * Real.pi) ^ d) * R) ≤ Q := by
    have e4 : Fη_56f η * (1 / (2 * (2 * Real.pi) ^ d) * R) = lamb * (((1 - η) ^ 2 / (1 + η) ^ 2 - η) * R) / (Γ' * (2 * (2 * Real.pi) ^ d)) := by
      unfold Fη_56f; rw [← hlam, ← hΓ']; field_simp
    rw [e4, div_le_iff₀ (by positivity)]
    linarith
  exact (mul_le_mul_of_nonneg_right hFη (by positivity)).trans h6

end MLEJets.Bridge.P1ScoreLocal'
