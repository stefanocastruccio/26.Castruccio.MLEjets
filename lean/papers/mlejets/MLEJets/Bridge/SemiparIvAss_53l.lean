import MLEJets.Bridge.NlBetaAugSep_52o
import MLEJets.Bridge.NlBetaFarPaper_53h

/-!
# `thm:semipar` branch (iv): the package `NlBetaAss_52m` and `QuNearF3w` for the augmented family

Paper: `supp/semipar.tex`, `lem:semiaug` and "Unknown smoothness" in the proof of `thm:semipar`: the augmented
family `f_{ϑ,η}(1+th_⋆)` (`NlBetaFamily.aug_52o`, reference nuisance `(η₀,t₀)`, `t₀ ∈ [0,1]`) satisfies
`ass:nlbeta` whenever the working family does: (i) by `lem:semiaug` (`1 + th_⋆ ∈ [c,C]`,
`|∇_ω log(1+th_⋆)| ≤ Cw_{γ'}w₁`), (ii) and (iv) because the score symbols and spectral ratios at the reference
nuisance are those of the working family, (iii) because the band integrand moves by `O(K^{-γ'}) = o((log K)^{-2})`.

* `aug_gramSys_53l`, `aug_QK_53l`: the (ii)/(iv) objects of the augmented family at `(η₀,t₀)` are the working ones;
* **`NlBetaAss_52m.aug_53l`**: `NlBetaAss_52m` for `P.aug_52o hs hγ t₀ ht₀` on `Θ, Θ', H × [0,1], H' × (−δ,1+δ)`, with
  constants `c·m₀/2` and `C(1+2C_⋆) + 4C_g/m₀`, from `NlBetaAss_52m` for `P` and the paper's
  `|∇_ω h_⋆| ≤ C_g w_{γ'}w₁` (the only extra input);
* **`QuNearF3w.aug_53l`**: `ass:F`(iii) on `Θ'` transfers verbatim (the jet scores do not depend on `t`).

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBeta

open MeasureTheory Filter Topology Set Metric GaussianLean GaussianLean.Skeleton MLEJets.Bridge
open MLEJets.Bridge.SemiparGrid52e (augJ augP augL augSet augP_J augL_J augJ_mem_augSet)

variable {d : ℕ}

lemma HStar.m0_le_one_53l {γ' : ℝ} (hs : HStar d γ') : hs.m0 ≤ 1 := min_le_left _ _

namespace NlBetaFamily

variable {q r : ℕ} (P : NlBetaFamily q r d) {γ' : ℝ} (hs : HStar d γ') (hγ : 0 ≤ γ') (t0 : ℝ)
  (ht0 : t0 ∈ Icc (0 : ℝ) 1)

lemma aug_gramSys_53l : (P.aug_52o hs hγ t0 ht0).gramSys_52m = P.gramSys_52m := by
  funext K a ω
  have e := P.aug_Dℓ_ref_52o hs hγ t0 ht0
  simp only [gramSys_52m, sβK_52m, aug_iτ_52o, aug_iβ_52o]
  rw [e]
  rfl

lemma aug_QK_53l (γ : Fin q → ℝ) : (P.aug_52o hs hγ t0 ht0).QK_52m γ = P.QK_52m γ := rfl

variable {Θ Θ' : Set (Fin q → ℝ)} {H H' : Set (P2Vec r)} {βlo βhi : ℝ} {γ : Fin q → ℝ}
  {D2ℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ)} {c C : ℝ}

/-- **`ass:nlbeta` (with `ass:F`) for the augmented family** (`lem:semiaug` and the "Unknown smoothness" paragraph
of the proof of `thm:semipar`): from the package of the working family and the paper's gradient bound
`|∇_ω h_⋆| ≤ C_g w_{γ'} w₁`, for every reference `t₀ ∈ [0,1]`; nuisance sets `H × [0,1] ⊆ H' × (−δ,1+δ)`. -/
theorem NlBetaAss_52m.aug_53l (h : P.NlBetaAss_52m Θ Θ' H H' βlo βhi γ γ' D2ℓ c C) {Cg : ℝ} (hCg : 0 ≤ Cg)
    (hg : ∀ ω : EuclideanSpace ℝ (Fin d), ∃ G : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ, HasFDerivAt hs.h G ω ∧
      ‖G‖ ≤ Cg * (GaussianLean.R1.wP γ' ω * (1 + ‖ω‖)⁻¹)) :
    (P.aug_52o hs hγ t0 ht0).NlBetaAss_52m Θ Θ' (augSet H (Icc (0 : ℝ) 1))
      (augSet H' (Ioo (-hs.δ) (1 + hs.δ))) βlo βhi γ γ' (augD2ℓ_52o D2ℓ) (c * (hs.m0 / 2))
      (C * (1 + 2 * hs.C) + 4 * Cg / hs.m0) := by
  have hC0 : 0 ≤ C := h.C_nonneg_52m
  have hCs := hs.C_nonneg
  have hm := hs.m0_pos
  have hm1 := HStar.m0_le_one_53l hs
  have hc := h.c_pos
  obtain ⟨Cη, RH, hnuis⟩ := h.nuis
  have hHH' : H ⊆ H' := hnuis.sub
  have hγ'0 : 0 < γ' := by have := hnuis.gt; have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith
  set C' : ℝ := C * (1 + 2 * hs.C) + 4 * Cg / hs.m0 with hC'
  have h4 : 0 ≤ 4 * Cg / hs.m0 := by positivity
  have hCC' : C ≤ C' := by
    have : C ≤ C * (1 + 2 * hs.C) := by nlinarith
    linarith
  have hC1C' : C * (1 + 2 * hs.C) ≤ C' := by linarith
  have hCgC' : C + 4 * Cg / hs.m0 ≤ C' := by
    have : C ≤ C * (1 + 2 * hs.C) := by nlinarith
    linarith
  obtain ⟨hHc, hHcv, hη0, -, -, hHsub⟩ := P.aug_Hset_52o hs hγ t0 ht0 h.Hcpt h.Hconv h.η0mem hHH'
  have hwP : ∀ (g : ℝ) (ω : EuclideanSpace ℝ (Fin d)), 0 ≤ GaussianLean.R1.wP g ω := fun g ω => by
    unfold GaussianLean.R1.wP; positivity
  refine
    { box := h.box
      mem_int := h.mem_int
      sub := h.sub
      isOpen' := h.isOpen'
      convex' := h.convex'
      bdd' := h.bdd'
      βrange := h.βrange
      βlo_gt := h.βlo_gt
      Hcpt := hHc
      Hconv := hHcv
      η0mem := hη0
      c_pos := mul_pos hc (by positivity)
      twoSided := ?_
      γ_nonneg := h.γ_nonneg
      γ_le := h.γ_le
      Fβ := ?_
      Fj := ?_
      D2 := P.aug_D2_52o hs hγ t0 ht0 h.D2
      F2jk := ?_
      F2jβ := ?_
      F2ββ := ?_
      D2cont := fun e he ω a => h.D2cont (augP e) he.1 ω a
      nuis := ⟨_, _, P.aug_nuisScoreBound_52o hs hγ t0 ht0 hnuis⟩
      nuisMixed := ?_
      gradω := ?_
      nondeg_b := ?_
      gram := ?_
      sep := ?_
      nearID := ?_ }
  · intro θ hθ e he ω
    obtain ⟨h1, h2⟩ := P.aug_twoSided_52o hs hγ t0 ht0 hc.le h.twoSided θ hθ e he ω
    have hw : 0 ≤ (1 + ‖ω‖) ^ (-(2 * θ (P.aug_52o hs hγ t0 ht0).iβ)) := by positivity
    refine ⟨le_of_eq_of_le (by ring) h1, h2.trans ?_⟩
    exact mul_le_mul_of_nonneg_right hC1C' hw
  · intro θ hθ e he ω
    exact (P.aug_Fβ_52o hs hγ t0 ht0 h.Fβ θ hθ e he ω).trans hCC'
  · intro θ hθ e he j hj1 hj2 ω
    exact (P.aug_Fj_52o hs hγ t0 ht0 h.Fj θ hθ e he j hj1 hj2 ω).trans
      (mul_le_mul_of_nonneg_right hCC' (hwP _ _))
  · intro θ hθ e he ω j k h1 h2 h3 h4
    exact (P.aug_F2jk_52o hs hγ t0 ht0 h.F2jk θ hθ e he ω j k h1 h2 h3 h4).trans
      (mul_le_mul_of_nonneg_right hCC' (mul_nonneg (hwP _ _) (hwP _ _)))
  · intro θ hθ e he ω j h1 h2
    obtain ⟨a1, a2⟩ := P.aug_F2jβ_52o hs hγ t0 ht0 h.F2jβ θ hθ e he ω j h1 h2
    exact ⟨a1.trans (mul_le_mul_of_nonneg_right hCC' (hwP _ _)),
      a2.trans (mul_le_mul_of_nonneg_right hCC' (hwP _ _))⟩
  · intro θ hθ e he ω
    exact (P.aug_F2ββ_52o hs hγ t0 ht0 h.F2ββ θ hθ e he ω).trans hCC'
  · intro e he ω a
    obtain ⟨G, hG, hGb⟩ := P.aug_nuisMixed_52o hs hγ t0 ht0 h.nuisMixed e he ω a
    exact ⟨G, hG, hGb.trans (mul_le_mul_of_nonneg_right hCC' (hwP _ _))⟩
  · intro θ hθ e he ω
    obtain ⟨G, hG, hGb⟩ := P.aug_gradω_52o hs hγ t0 ht0 hCg h.gradω hg θ hθ e he ω
    exact ⟨G, hG, hGb.trans (mul_le_mul_of_nonneg_right hCgC' (by positivity))⟩
  · filter_upwards [h.nondeg_b] with K hK j hj1 hj2
    have e := P.aug_Dℓ_ref_52o hs hγ t0 ht0
    rw [e]
    refine le_trans ?_ (hK j hj1 hj2)
    refine mul_le_mul_of_nonneg_right ?_ (integral_nonneg fun ω => sq_nonneg _)
    nlinarith
  · filter_upwards [h.gram] with K hK v
    rw [P.aug_gramSys_53l hs hγ t0 ht0]
    refine le_trans ?_ (hK v)
    refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun a _ =>
      mul_nonneg (sq_nonneg _) (integral_nonneg fun ω => sq_nonneg _))
    nlinarith
  · filter_upwards [P.aug_sep_52o hs hγ t0 ht0 hc hγ'0 h.sep] with K hK θ hθ e he hβ a
    refine le_trans ?_ (hK θ hθ e he hβ a)
    refine mul_le_mul_of_nonneg_right ?_ (le_min (sq_nonneg _) zero_le_one)
    nlinarith
  · intro C0
    obtain ⟨c', C1, hc', hC1, hK⟩ := h.nearID C0
    refine ⟨c', C1, hc', hC1, ?_⟩
    filter_upwards [hK] with K hK θ hθ hβ
    rw [P.aug_QK_53l hs hγ t0 ht0]
    have e : ∀ ω, (P.aug_52o hs hγ t0 ht0).ℓ θ (P.aug_52o hs hγ t0 ht0).η0 ω -
        (P.aug_52o hs hγ t0 ht0).ℓ (P.aug_52o hs hγ t0 ht0).ϑ0 (P.aug_52o hs hγ t0 ht0).η0 ω =
        P.ℓ θ P.η0 ω - P.ℓ P.ϑ0 P.η0 ω := P.aug_ℓ_ref_sub_52o hs hγ t0 ht0 θ
    simp only [e]
    exact hK θ hθ hβ

/-- **`ass:F`(iii) on `Θ'` for the augmented family** (`QuNearF3w`): the jet scores at the reference nuisance are
the working ones. -/
theorem QuNearF3w.aug_53l {Θc : Set (Fin q → ℝ)} {CG : ℝ} (h : P.QuNearF3w Θc γ CG) :
    (P.aug_52o hs hγ t0 ht0).QuNearF3w Θc γ CG := by
  have e : ∀ θ, (P.aug_52o hs hγ t0 ht0).Dℓ θ (P.aug_52o hs hγ t0 ht0).η0 = P.Dℓ θ P.η0 := fun θ => by
    show P.Dℓ θ (augP (augJ P.η0 t0)) = _
    rw [augP_J]
  refine ⟨h.nonneg, fun θ hθ a ω hω => ?_, fun θ hθ ω hω => ?_, fun θ hθ j hj1 hj2 ω hω => ?_⟩
  · rw [e]; exact h.diffs θ hθ a ω hω
  · rw [e]; exact h.gradβ θ hθ ω hω
  · rw [e]; exact h.gradj θ hθ j hj1 hj2 ω hω

end NlBetaFamily

end MLEJets.NlBeta
