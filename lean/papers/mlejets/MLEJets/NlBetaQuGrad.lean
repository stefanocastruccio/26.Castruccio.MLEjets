import MLEJets.NlBetaQuEnvR

/-!
# `QuNearG` from Assumption F(iii) at every point and joint `C²` regularity

Paper: `supp/part2.tex` l.544-546, `ass:nlbeta`(i): "Assumption F holds on `Θ'`, part (iii) at every point with
constants not depending on it". `QuNearG` (the ω-gradient of the centred log ratio, used for the envelope system of
`r^≤`) follows from it by `∇_ω(ℓ_θ − ℓ₀) = ∫₀¹ ∂_θ∇_ωℓ_{ϑ_t}[θ − ϑ₀]dt` and the symmetry of the mixed second
derivatives, which needs joint `C²` regularity of `(θ, ω) ↦ ℓ_{θ,η₀}(ω)` (not stated in the paper).

* `QuNearF3`: joint `C²` regularity at `(θ, ω)`, `θ ∈ Θ_c`, `ω ≠ 0`, and Assumption F(iii) at every `θ ∈ Θ_c`:
  `‖∇_ω s_β(θ)‖ ≤ C_G(1+|ω|)⁻¹`, `‖∇_ω s_j(θ)‖ ≤ C_Gw_{γ_j+1}` (`s_a(θ) = ∂_aℓ_θ`).
* **`quNearG_of_F3`**: on a convex `Θ_c ∋ ϑ₀`, `QuNearF3` gives `QuNearG` with `C_G + 2` and
  `L_g(θ, ω) = fderiv Φ_θ ω`.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.NlBeta

open MeasureTheory Filter Topology Set Metric GaussianLean Module ContinuousLinearMap
open GaussianLean.R1 MLEJets.Part1Lower

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- `‖∇_ω log(1+|ω|)‖ ≤ (1+|ω|)⁻¹` at `ω ≠ 0`, with the derivative. -/
lemma hasFDerivAt_log_one_add_norm {ω : E} (hω : ω ≠ 0) :
    HasFDerivAt (fun x : E => Real.log (1 + ‖x‖)) ((1 + ‖ω‖)⁻¹ • fderiv ℝ (fun x : E => ‖x‖) ω) ω ∧
      ‖(1 + ‖ω‖)⁻¹ • fderiv ℝ (fun x : E => ‖x‖) ω‖ ≤ (1 + ‖ω‖)⁻¹ := by
  have hn : DifferentiableAt ℝ (fun x : E => ‖x‖) ω := differentiableAt_id.norm ℝ hω
  haveI : Nontrivial E := ⟨⟨ω, 0, hω⟩⟩
  have h1 : HasFDerivAt (fun x : E => 1 + ‖x‖) (fderiv ℝ (fun x : E => ‖x‖) ω) ω :=
    hn.hasFDerivAt.const_add 1
  have h2 := h1.log (by positivity)
  refine ⟨?_, ?_⟩
  · convert h2 using 1
  · rw [norm_smul, norm_fderiv_norm hn, mul_one, Real.norm_eq_abs, abs_of_pos (by positivity)]

namespace NlBetaFamily

variable {q r : ℕ} (P : NlBetaFamily q r d)

/-- The joint log density `(θ, ω) ↦ ℓ_{θ,η₀}(ω)`. -/
def Fj : (Fin q → ℝ) × E → ℝ := fun p => P.ℓ p.1 P.η0 p.2

/-- **Assumption F(iii) at every point of `Θ_c`, with joint `C²` regularity** (see the module docstring). -/
structure QuNearF3 (Θc : Set (Fin q → ℝ)) (γ : Fin q → ℝ) (CG : ℝ) : Prop where
  nonneg : 0 ≤ CG
  smooth : ∀ θ ∈ Θc, ∀ ω : E, ω ≠ 0 → ContDiffAt ℝ 2 P.Fj (θ, ω)
  gradβ : ∀ θ ∈ Θc, ∀ ω : E, ω ≠ 0 →
    ‖fderiv ℝ (fun ω' => P.Dℓ θ P.η0 ω' (Pi.single P.iβ 1)) ω‖ ≤ CG * (1 + ‖ω‖)⁻¹
  gradj : ∀ θ ∈ Θc, ∀ j, j ≠ P.iτ → j ≠ P.iβ → ∀ ω : E, ω ≠ 0 →
    ‖fderiv ℝ (fun ω' => P.Dℓ θ P.η0 ω' (Pi.single j 1)) ω‖ ≤ CG * wP (γ j + 1) ω

lemma Dℓ_eq_comp_inl {θ : Fin q → ℝ} {ω : E} (h : DifferentiableAt ℝ P.Fj (θ, ω)) :
    P.Dℓ θ P.η0 ω = (fderiv ℝ P.Fj (θ, ω)).comp (inl ℝ (Fin q → ℝ) E) := by
  have h1 := h.hasFDerivAt.comp θ (hasFDerivAt_prodMk_left (𝕜 := ℝ) θ ω)
  exact (P.d1 θ P.η0 ω).unique h1

set_option maxHeartbeats 2000000 in
/-- **`QuNearG` from Assumption F(iii) at every point** (see the module docstring). -/
theorem quNearG_of_F3 {Θc : Set (Fin q → ℝ)} (hΘ : Convex ℝ Θc) (h0 : P.ϑ0 ∈ Θc) (γ : Fin q → ℝ) {CG : ℝ}
    (hF : P.QuNearF3 Θc γ CG) :
    P.QuNearG Θc γ (CG + 2) (fun θ ω => fderiv ℝ (fun ω => P.ℓ θ P.η0 ω - P.ℓ P.ϑ0 P.η0 ω +
      2 * (θ P.iβ - P.ϑ0 P.iβ) * Real.log (1 + ‖ω‖)) ω) := by
  classical
  have hCG := hF.nonneg
  -- differentiability of `F` and of `fderiv F`
  have hdF : ∀ θ ∈ Θc, ∀ ω : E, ω ≠ 0 → DifferentiableAt ℝ P.Fj (θ, ω) := fun θ hθ ω hω =>
    (hF.smooth θ hθ ω hω).differentiableAt (by norm_num)
  have hddF : ∀ θ ∈ Θc, ∀ ω : E, ω ≠ 0 → DifferentiableAt ℝ (fderiv ℝ P.Fj) (θ, ω) := fun θ hθ ω hω =>
    ((hF.smooth θ hθ ω hω).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hsymm : ∀ θ ∈ Θc, ∀ ω : E, ω ≠ 0 → ∀ v w, fderiv ℝ (fderiv ℝ P.Fj) (θ, ω) v w =
      fderiv ℝ (fderiv ℝ P.Fj) (θ, ω) w v := fun θ hθ ω hω =>
    (hF.smooth θ hθ ω hω).isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField])
  -- the ω-section
  have hsec : ∀ θ ∈ Θc, ∀ ω : E, ω ≠ 0 →
      HasFDerivAt (fun ω' => P.ℓ θ P.η0 ω') ((fderiv ℝ P.Fj (θ, ω)).comp (inr ℝ (Fin q → ℝ) E)) ω :=
    fun θ hθ ω hω => (hdF θ hθ ω hω).hasFDerivAt.comp ω (hasFDerivAt_prodMk_right (𝕜 := ℝ) θ ω)
  -- the ω-gradient of a score through `D²F`
  have hscore : ∀ θ ∈ Θc, ∀ ω : E, ω ≠ 0 → ∀ (e : Fin q → ℝ) (w : E),
      fderiv ℝ (fun ω' => P.Dℓ θ P.η0 ω' e) ω w =
        fderiv ℝ (fderiv ℝ P.Fj) (θ, ω) (inr ℝ (Fin q → ℝ) E w) (inl ℝ (Fin q → ℝ) E e) := by
    intro θ hθ ω hω e w
    have hev : (fun ω' => P.Dℓ θ P.η0 ω' e) =ᶠ[𝓝 ω]
        fun ω' => fderiv ℝ P.Fj (θ, ω') (inl ℝ (Fin q → ℝ) E e) := by
      filter_upwards [isOpen_ne.mem_nhds hω] with ω' hω'
      rw [P.Dℓ_eq_comp_inl (hdF θ hθ ω' hω')]; rfl
    rw [hev.fderiv_eq]
    have hc : HasFDerivAt (fun ω' => fderiv ℝ P.Fj (θ, ω'))
        ((fderiv ℝ (fderiv ℝ P.Fj) (θ, ω)).comp (inr ℝ (Fin q → ℝ) E)) ω :=
      (hddF θ hθ ω hω).hasFDerivAt.comp ω (hasFDerivAt_prodMk_right (𝕜 := ℝ) θ ω)
    have := hc.clm_apply (hasFDerivAt_const (inl ℝ (Fin q → ℝ) E e) ω)
    rw [this.fderiv]
    simp
  have hτ0 : ∀ θ ∈ Θc, ∀ ω : E, ω ≠ 0 → fderiv ℝ (fun ω' => P.Dℓ θ P.η0 ω' (Pi.single P.iτ 1)) ω = 0 :=
    fun θ hθ ω hω => by
      have : (fun ω' => P.Dℓ θ P.η0 ω' (Pi.single P.iτ 1)) = fun _ => (1 : ℝ) := funext fun ω' => P.score_τ _ _ _
      rw [this]; exact fderiv_const_apply _
  refine ⟨by linarith, fun θ hθ ω hω => ?_, fun θ hθ ω hω => ?_⟩
  · -- differentiability of `Φ_θ`
    have h1 := (hsec θ hθ ω hω).sub (hsec P.ϑ0 h0 ω hω)
    have h2 := ((hasFDerivAt_log_one_add_norm hω).1.const_mul (2 * (θ P.iβ - P.ϑ0 P.iβ)))
    exact (h1.add h2).differentiableAt.hasFDerivAt
  · -- the bound
    set δ : Fin q → ℝ := θ - P.ϑ0
    have h1 := (hsec θ hθ ω hω).sub (hsec P.ϑ0 h0 ω hω)
    have h2 := ((hasFDerivAt_log_one_add_norm hω).1.const_mul (2 * (θ P.iβ - P.ϑ0 P.iβ)))
    have hΦ : HasFDerivAt (fun ω => P.ℓ θ P.η0 ω - P.ℓ P.ϑ0 P.η0 ω +
        2 * (θ P.iβ - P.ϑ0 P.iβ) * Real.log (1 + ‖ω‖)) _ ω := h1.add h2
    rw [hΦ.fderiv]
    -- the difference of the ω-gradients, by the mean value theorem along the segment
    set B : ℝ := CG * (|δ P.iβ| * (1 + ‖ω‖)⁻¹ +
      ∑ j, (if j = P.iτ ∨ j = P.iβ then 0 else |δ j|) * wP (γ j + 1) ω)
    have hB0 : 0 ≤ B := by
      refine mul_nonneg hCG (add_nonneg (by positivity) (Finset.sum_nonneg fun j _ => mul_nonneg ?_ (wP_nonneg _ _)))
      split_ifs <;> positivity
    have hdiff : ‖(fderiv ℝ P.Fj (θ, ω)).comp (inr ℝ (Fin q → ℝ) E) -
        (fderiv ℝ P.Fj (P.ϑ0, ω)).comp (inr ℝ (Fin q → ℝ) E)‖ ≤ B := by
      refine opNorm_le_bound _ hB0 fun w => ?_
      have hpath : ∀ t ∈ Icc (0 : ℝ) 1, P.ϑ0 + t • δ ∈ Θc := fun t ht => by
        have := hΘ.add_smul_sub_mem h0 hθ ht
        simpa [δ] using this
      set φ : ℝ → ℝ := fun t => fderiv ℝ P.Fj (P.ϑ0 + t • δ, ω) (inr ℝ (Fin q → ℝ) E w)
      set φ' : ℝ → ℝ := fun t => fderiv ℝ (fderiv ℝ P.Fj) (P.ϑ0 + t • δ, ω) (inl ℝ (Fin q → ℝ) E δ)
        (inr ℝ (Fin q → ℝ) E w)
      have hderiv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt φ (φ' t) (Icc 0 1) t := by
        intro t ht
        have hp : HasDerivAt (fun s : ℝ => (P.ϑ0 + s • δ, ω)) (inl ℝ (Fin q → ℝ) E δ) t := by
          have := ((hasDerivAt_id t).smul_const δ).const_add P.ϑ0
          have h2 := this.prodMk (hasDerivAt_const t ω)
          simpa using h2
        have hc := (hddF _ (hpath t ht) ω hω).hasFDerivAt.comp_hasDerivAt t hp
        have := (ContinuousLinearMap.apply ℝ ℝ (inr ℝ (Fin q → ℝ) E w)).hasFDerivAt.comp_hasDerivAt t hc
        exact this.hasDerivWithinAt
      have hbound : ∀ t ∈ Ico (0 : ℝ) 1, ‖φ' t‖ ≤ B * ‖w‖ := by
        intro t ht
        have htΘ := hpath t (Ico_subset_Icc_self ht)
        have hs := hsymm _ htΘ ω hω (inl ℝ (Fin q → ℝ) E δ) (inr ℝ (Fin q → ℝ) E w)
        simp only [φ']
        rw [hs]
        -- linearity in `δ`
        have hlin : inl ℝ (Fin q → ℝ) E δ = ∑ a, δ a • inl ℝ (Fin q → ℝ) E (Pi.single a 1) := by
          refine Prod.ext ?_ ?_
          · funext i
            simp [Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
          · simp [Prod.snd_sum]
        rw [hlin, map_sum]
        simp only [map_smul, smul_eq_mul]
        rw [Real.norm_eq_abs]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have hterm : ∀ a, |δ a * fderiv ℝ (fderiv ℝ P.Fj) (P.ϑ0 + t • δ, ω) (inr ℝ (Fin q → ℝ) E w)
            (inl ℝ (Fin q → ℝ) E (Pi.single a 1))| ≤
            CG * ((if a = P.iβ then |δ P.iβ| * (1 + ‖ω‖)⁻¹ else 0) +
              (if a = P.iτ ∨ a = P.iβ then 0 else |δ a|) * wP (γ a + 1) ω) * ‖w‖ := fun a => by
          rw [abs_mul, ← hscore _ htΘ ω hω]
          have hle := le_opNorm (fderiv ℝ (fun ω' => P.Dℓ (P.ϑ0 + t • δ) P.η0 ω' (Pi.single a 1)) ω) w
          rw [Real.norm_eq_abs] at hle
          by_cases h1 : a = P.iτ
          · subst h1
            have hz : fderiv ℝ (fun ω' => P.Dℓ (P.ϑ0 + t • δ) P.η0 ω' (Pi.single P.iτ 1)) ω w = 0 := by
              rw [hτ0 _ htΘ ω hω]; rfl
            rw [hz]
            simp [P.τβ]
          · by_cases h2 : a = P.iβ
            · subst h2
              have hg := hF.gradβ _ htΘ ω hω
              simp only [eq_self_iff_true, ite_true, or_true, zero_mul, add_zero]
              calc |δ P.iβ| * |fderiv ℝ (fun ω' => P.Dℓ (P.ϑ0 + t • δ) P.η0 ω' (Pi.single P.iβ 1)) ω w| ≤
                  |δ P.iβ| * (CG * (1 + ‖ω‖)⁻¹ * ‖w‖) :=
                    mul_le_mul_of_nonneg_left (hle.trans (mul_le_mul_of_nonneg_right hg (norm_nonneg _)))
                      (abs_nonneg _)
                _ = _ := by ring
            · have hg := hF.gradj _ htΘ a h1 h2 ω hω
              have hn : ¬(a = P.iτ ∨ a = P.iβ) := by push Not; exact ⟨h1, h2⟩
              simp only [ite_eq_right h2, ite_eq_right hn, zero_add]
              calc |δ a| * |fderiv ℝ (fun ω' => P.Dℓ (P.ϑ0 + t • δ) P.η0 ω' (Pi.single a 1)) ω w| ≤
                  |δ a| * (CG * wP (γ a + 1) ω * ‖w‖) :=
                    mul_le_mul_of_nonneg_left (hle.trans (mul_le_mul_of_nonneg_right hg (norm_nonneg _)))
                      (abs_nonneg _)
                _ = _ := by ring
        refine (Finset.sum_le_sum fun a _ => hterm a).trans (le_of_eq ?_)
        rw [← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ P.iβ,
          ite_eq_left (Finset.mem_univ _)]
      have hmv := norm_image_sub_le_of_norm_deriv_le_segment' hderiv hbound 1 (right_mem_Icc.2 zero_le_one)
      simp only [φ, one_smul, zero_smul, add_zero, sub_zero, mul_one] at hmv
      have e : P.ϑ0 + δ = θ := by simp [δ]
      rw [e] at hmv
      simpa using hmv
    -- assemble
    have hlog := (hasFDerivAt_log_one_add_norm hω).2
    have h3 : ‖(2 * (θ P.iβ - P.ϑ0 P.iβ)) • ((1 + ‖ω‖)⁻¹ • fderiv ℝ (fun x : E => ‖x‖) ω)‖ ≤
        2 * |δ P.iβ| * (1 + ‖ω‖)⁻¹ := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_two]
      have : θ P.iβ - P.ϑ0 P.iβ = δ P.iβ := rfl
      rw [this]
      exact mul_le_mul_of_nonneg_left hlog (by positivity)
    have hS0 : 0 ≤ ∑ j, (if j = P.iτ ∨ j = P.iβ then 0 else |θ j - P.ϑ0 j|) * wP (γ j + 1) ω :=
      Finset.sum_nonneg fun j _ => mul_nonneg (by split_ifs <;> positivity) (wP_nonneg _ _)
    calc ‖(fderiv ℝ P.Fj (θ, ω)).comp (inr ℝ (Fin q → ℝ) E) - (fderiv ℝ P.Fj (P.ϑ0, ω)).comp
          (inr ℝ (Fin q → ℝ) E) + (2 * (θ P.iβ - P.ϑ0 P.iβ)) • ((1 + ‖ω‖)⁻¹ • fderiv ℝ (fun x : E => ‖x‖) ω)‖ ≤
        B + 2 * |δ P.iβ| * (1 + ‖ω‖)⁻¹ := (norm_add_le _ _).trans (add_le_add hdiff h3)
      _ ≤ _ := by
          simp only [B, δ, Pi.sub_apply]
          have : 0 ≤ |θ P.iβ - P.ϑ0 P.iβ| * (1 + ‖ω‖)⁻¹ := by positivity
          nlinarith

end NlBetaFamily

end MLEJets.NlBeta
