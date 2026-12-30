import MLEJets.Bridge.SemiparGridAug_52e
import MLEJets.Bridge.P3InfoABClosed

/-!
# `thm:semipar`, grid branches: `lem:semiaug` for (B2), the `C²`-in-`ϑ` clause, evenness, and the base point

For the augmented grid model `hH.aug M` (`f_{ϑ,η}(1 + t h_⋆)`, `SemiparGridAug_52e.lean`):

* `HStar.aug_assBC2H`: the `C²`-in-`ϑ` clause of Assumption B (`AssBC2H`) transfers (`d_a f_aug = (d_a f)(1+th_⋆)`).
* `HStar.aug_B2`: (B2) transfers, with `Aω' = Aω + (1+A)C_⋆/min(1,c_⋆)` (`supp/semipar.tex`, proof of `lem:semiaug`:
  `∇_ω ∂_a[f(1+th_⋆)] = (∇_ω ∂_a f)(1+th_⋆) + t ∂_a f ∇_ω h_⋆`).
* `HStar.aug_even`: evenness transfers.
* `HStar.aug_H_convex`, `HStar.aug_H_interior`: `H × [0,1]` is convex with nonempty interior when `H` is.
* Base point `(ϑ₀, (η₀,0))`: the augmented model coincides with the working model there, so its score symbols,
  Whittle information `J_h`, norming `Δ_h = diag(J_h)^{-1/2}` and Assumption D integrand are those of the working
  model at `(ϑ₀,η₀)` (`aug_sym0`, `aug_Jmat`, `aug_withJNorm_Δ`, `aug_pt_eta0`). This is how Assumptions C and D for
  the augmented family at the reference nuisance `(η₀,0)` are those of the working family at `η₀`.

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

namespace SemiparGrid52e

open Real Set Filter Topology MeasureTheory GaussianLean.Skeleton

set_option linter.unusedSectionVars false

variable {q r d : ℕ}

namespace HStar

variable {hs : (Fin d → ℝ) → ℝ} {hs' : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ} {γ' ch Ch : ℝ}
  (hH : HStar hs hs' γ' ch Ch) (M : P3FoldModelABH q r d)

/-- **The `C²`-in-`ϑ` clause of Assumption B transfers to the augmented model.** -/
theorem aug_assBC2H (hB : M.AssBC2H) : (hH.aug M).AssBC2H where
  open_slice e := (M.U_open.preimage (PiLp.continuous_toLp 2 _)).inter (isOpen_const (p := e ∈ (hH.aug M).H))
  d1 p hp ω := by
    have h := (hB.d1 (p.1, augP p.2) ⟨hp.1, hp.2.1⟩ ω).mul_const (1 + augL p.2 * hs ω)
    convert h using 1
    · rfl
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    show (M.dθ (pη (WithLp.toLp 2 p.1, p.2)) a ω * (1 + augL p.2 * hs ω)) • _ = _
    rw [smul_smul, mul_comm]; rfl
  d2 p hp a ω := by
    have h := (hB.d2 (p.1, augP p.2) ⟨hp.1, hp.2.1⟩ a ω).mul_const (1 + augL p.2 * hs ω)
    convert h using 1
    · rfl
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    show (M.d2θ (pη (WithLp.toLp 2 p.1, p.2)) a b ω * (1 + augL p.2 * hs ω)) • _ = _
    rw [smul_smul, mul_comm]; rfl
  cont2 e a b ω := by
    have h := (hB.cont2 (augP e) a b ω).mul (continuousOn_const (c := 1 + augL e * hs ω))
    exact h.mono fun t ht => ⟨ht.1, ht.2.1⟩

/-- **Evenness transfers** (`h_⋆` even). -/
theorem aug_even (he : M.EvenH) : (hH.aug M).EvenH := fun p hp ω => by
  show M.fθ (pη p) (-ω) * (1 + augL p.2 * hs (-ω)) = M.fθ (pη p) ω * (1 + augL p.2 * hs ω)
  rw [he _ (pη_mem hp) ω, hH.even ω]

/-- The ω-derivative of the augmented density. -/
noncomputable def augF' (g : (Fin d → ℝ) → ℝ) (g' : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ)
    (M : P3FoldModelABH q r d) (f' : P3Vec q × P3Vec r → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ)
    (p : P3Vec q × P3Vec (r + 1)) (ω : Fin d → ℝ) : (Fin d → ℝ) →L[ℝ] ℝ :=
  M.fθ (pη p) ω • (augL p.2 • g' ω) + (1 + augL p.2 * g ω) • f' (pη p) ω

/-- The ω-derivative of the augmented score symbol. -/
noncomputable def augD' (g : (Fin d → ℝ) → ℝ) (g' : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ)
    (M : P3FoldModelABH q r d) (d' : P3Vec q × P3Vec r → Fin q → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ)
    (p : P3Vec q × P3Vec (r + 1)) (a : Fin q) (ω : Fin d → ℝ) : (Fin d → ℝ) →L[ℝ] ℝ :=
  M.dθ (pη p) a ω • (augL p.2 • g' ω) + (1 + augL p.2 * g ω) • d' (pη p) a ω

lemma norm_augL_le_one {p : P3Vec q × P3Vec (r + 1)} {T : Set ℝ} (hT : T ⊆ Icc (-1) 1) (ht : augL p.2 ∈ T) :
    |augL p.2| ≤ 1 := abs_le.2 (hT ht)

/-- **(B2) transfers to the augmented model**, with `Aω' = Aω + (1+A)C_⋆/min(1,c_⋆)`. -/
theorem aug_B2 {f' : P3Vec q × P3Vec r → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ}
    {d' : P3Vec q × P3Vec r → Fin q → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ} {Aω : ℝ} (hB2 : M.P3AssB2OnH f' d' Aω) :
    (hH.aug M).P3AssB2OnH (augF' hs hs' M f') (augD' hs hs' M d') (Aω + (1 + M.A) * Ch / min 1 ch) where
  Aω_nonneg := by
    have := hB2.Aω_nonneg; have := M.hAB.A_nonneg; have := hH.Ch_nonneg; have := hH.min_pos
    positivity
  hf p hp η := by
    have hg : HasFDerivAt (fun ω => 1 + augL p.2 * hs ω) (augL p.2 • hs' η) η :=
      ((hH.deriv η).const_mul (augL p.2)).const_add 1
    exact (hB2.hf _ (pη_mem hp) η).mul hg
  hd p hp a η := by
    have hg : HasFDerivAt (fun ω => 1 + augL p.2 * hs ω) (augL p.2 • hs' η) η :=
      ((hH.deriv η).const_mul (augL p.2)).const_add 1
    exact (hB2.hd _ (pη_mem hp) a η).mul hg
  hf' p hp η := by
    have ht : augL p.2 ∈ Icc (0 : ℝ) 1 := hp.2.2
    have hL : |augL p.2| ≤ 1 := by rw [abs_of_nonneg ht.1]; exact ht.2
    have hφ := hH.fac_lo_Icc ht η
    have hm := hH.min_pos
    set W := 1 + ‖(WithLp.toLp 2 η : EuclideanSpace ℝ (Fin d))‖ with hW
    have hW0 : 0 < W := by positivity
    have hwg : W ^ (-γ') ≤ 1 := wt_le_one hH.γ'_nonneg η
    set F := M.fθ (pη p) η
    have hF : 0 ≤ F := le_trans (by have := M.hAB.c_pos; positivity) (M.hAB.lo _ (pη_mem hp) η)
    set φ := 1 + augL p.2 * hs η
    have hφ0 : 0 < φ := lt_of_lt_of_le hm hφ
    have h1 : ‖φ • f' (pη p) η‖ ≤ φ * (Aω * W⁻¹ * F) := by
      rw [norm_smul, Real.norm_of_nonneg hφ0.le]
      exact mul_le_mul_of_nonneg_left (hB2.hf' _ (pη_mem hp) η) hφ0.le
    have h2 : ‖F • (augL p.2 • hs' η)‖ ≤ F * Ch * W⁻¹ := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg hF, Real.norm_eq_abs]
      have := hH.deriv_bd η
      have hCh := hH.Ch_nonneg
      calc F * (|augL p.2| * ‖hs' η‖) ≤ F * (1 * (Ch * W ^ (-γ') * W⁻¹)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hL this (norm_nonneg _) zero_le_one) hF
        _ ≤ F * (1 * (Ch * 1 * W⁻¹)) := by gcongr
        _ = F * Ch * W⁻¹ := by ring
    have hk : 1 ≤ (1 + M.A) * φ / min 1 ch := by
      rw [le_div_iff₀ hm]; nlinarith [M.hAB.A_nonneg]
    have hX : 0 ≤ F * Ch * W⁻¹ := by have := hH.Ch_nonneg; positivity
    calc ‖F • (augL p.2 • hs' η) + φ • f' (pη p) η‖ ≤ F * Ch * W⁻¹ + φ * (Aω * W⁻¹ * F) :=
          (norm_add_le _ _).trans (add_le_add h2 h1)
      _ ≤ F * Ch * W⁻¹ * ((1 + M.A) * φ / min 1 ch) + φ * (Aω * W⁻¹ * F) := by
          exact add_le_add_left (le_mul_of_one_le_right hX hk) _
      _ = (Aω + (1 + M.A) * Ch / min 1 ch) * W⁻¹ * (F * φ) := by ring
  hd' p hp a η := by
    have ht : augL p.2 ∈ Icc (0 : ℝ) 1 := hp.2.2
    have hL : |augL p.2| ≤ 1 := by rw [abs_of_nonneg ht.1]; exact ht.2
    have hφ := hH.fac_lo_Icc ht η
    have hm := hH.min_pos
    set W := 1 + ‖(WithLp.toLp 2 η : EuclideanSpace ℝ (Fin d))‖ with hW
    have hW0 : 0 < W := by positivity
    have hwg : W ^ (-γ') ≤ 1 := wt_le_one hH.γ'_nonneg η
    set F := M.fθ (pη p) η
    have hF : 0 ≤ F := le_trans (by have := M.hAB.c_pos; positivity) (M.hAB.lo _ (pη_mem hp) η)
    set φ := 1 + augL p.2 * hs η
    have hφ0 : 0 < φ := lt_of_lt_of_le hm hφ
    set wa := W ^ (-M.γ a)
    have hwa : 0 ≤ wa := by positivity
    have h1 : ‖φ • d' (pη p) a η‖ ≤ φ * (Aω * wa * W⁻¹ * F) := by
      rw [norm_smul, Real.norm_of_nonneg hφ0.le]
      exact mul_le_mul_of_nonneg_left (hB2.hd' _ (pη_mem hp) a η) hφ0.le
    have hdb : |M.dθ (pη p) a η| ≤ M.A * wa * F := M.hAB.d1 _ (pη_mem hp) a η
    have h2 : ‖M.dθ (pη p) a η • (augL p.2 • hs' η)‖ ≤ M.A * (Ch * wa * W⁻¹ * F) := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      have := hH.deriv_bd η
      have hCh := hH.Ch_nonneg
      have hA := M.hAB.A_nonneg
      calc |M.dθ (pη p) a η| * (|augL p.2| * ‖hs' η‖) ≤ (M.A * wa * F) * (1 * (Ch * W ^ (-γ') * W⁻¹)) :=
            mul_le_mul hdb (mul_le_mul hL this (norm_nonneg _) zero_le_one)
              (mul_nonneg (abs_nonneg _) (norm_nonneg _)) (by positivity)
        _ ≤ (M.A * wa * F) * (1 * (Ch * 1 * W⁻¹)) := by gcongr
        _ = M.A * (Ch * wa * W⁻¹ * F) := by ring
    have hk : M.A ≤ (1 + M.A) * φ / min 1 ch := by
      rw [le_div_iff₀ hm]; nlinarith [M.hAB.A_nonneg]
    have hX : 0 ≤ Ch * wa * W⁻¹ * F := by have := hH.Ch_nonneg; positivity
    calc ‖M.dθ (pη p) a η • (augL p.2 • hs' η) + φ • d' (pη p) a η‖
        ≤ M.A * (Ch * wa * W⁻¹ * F) + φ * (Aω * wa * W⁻¹ * F) :=
          (norm_add_le _ _).trans (add_le_add h2 h1)
      _ ≤ (1 + M.A) * φ / min 1 ch * (Ch * wa * W⁻¹ * F) + φ * (Aω * wa * W⁻¹ * F) := by
          gcongr
      _ = (Aω + (1 + M.A) * Ch / min 1 ch) * wa * W⁻¹ * (F * φ) := by ring

/-- `H × [0,1]` is convex when `H` is. -/
lemma aug_H_convex (hHv : Convex ℝ M.H) : Convex ℝ (hH.aug M).H := augSet_convex hHv (convex_Icc 0 1)

/-- `H × [0,1]` has nonempty interior when `H` has. -/
lemma aug_H_interior (hHi : (interior M.H).Nonempty) : (interior (hH.aug M).H).Nonempty :=
  augSet_interior_nonempty hHi (by rw [interior_Icc]; exact ⟨1 / 2, by norm_num, by norm_num⟩)

/-! ### The base point `(ϑ₀, (η₀,0))` -/

lemma aug_toAB_fθ0 : (hH.aug M).toAB.fθ ((hH.aug M).ϑ0, (hH.aug M).η0) = M.toAB.fθ (M.ϑ0, M.η0) := by
  rw [(hH.aug M).toAB_fθ (p := ((hH.aug M).ϑ0, (hH.aug M).η0)) (hH.aug M).η0_mem,
    M.toAB_fθ (p := (M.ϑ0, M.η0)) M.η0_mem]
  exact hH.aug_fθ_slice M M.ϑ0 M.η0

lemma aug_toAB_dθ0 : (hH.aug M).toAB.dθ ((hH.aug M).ϑ0, (hH.aug M).η0) = M.toAB.dθ (M.ϑ0, M.η0) := by
  rw [(hH.aug M).toAB_dθ (p := ((hH.aug M).ϑ0, (hH.aug M).η0)) (hH.aug M).η0_mem,
    M.toAB_dθ (p := (M.ϑ0, M.η0)) M.η0_mem]
  exact hH.aug_dθ_slice M M.ϑ0 M.η0

/-- The score symbols at the base point are those of the working model at `(ϑ₀,η₀)`. -/
lemma aug_sym0 : (hH.aug M).toAB.sym0 = M.toAB.sym0 := by
  funext n a
  unfold P3FoldModelAB.sym0
  rw [show (hH.aug M).toAB.ϑ0 = (hH.aug M).ϑ0 from rfl, show (hH.aug M).toAB.η0 = (hH.aug M).η0 from rfl,
    hH.aug_toAB_fθ0 M, hH.aug_toAB_dθ0 M]
  rfl

/-- The Whittle information at the base point is that of the working model. -/
lemma aug_Jmat (cD : ℝ) : (hH.aug M).toAB.Jmat cD = M.toAB.Jmat cD := by
  funext n
  unfold P3FoldModelAB.Jmat
  rw [hH.aug_sym0 M]
  rfl

/-- The norming `Δ_h = diag(J_h)^{-1/2}` is that of the working model. -/
lemma aug_withJNorm_Δ (cD : ℝ) : ((hH.aug M).toAB.withJNorm cD).Δ = (M.toAB.withJNorm cD).Δ := by
  show (hH.aug M).toAB.normD cD = M.toAB.normD cD
  funext n a
  unfold P3FoldModelAB.normD
  rw [hH.aug_Jmat M]

/-- The local parameter at the base nuisance: same jet coordinates. -/
lemma aug_pt_fst (cD : ℝ) (n : ℕ) (u : P3Vec q) (e : P3Vec (r + 1)) (η : P3Vec r) :
    (((hH.aug M).toAB.withJNorm cD).pt n u e).1 = ((M.toAB.withJNorm cD).pt n u η).1 := by
  unfold P3FoldModelAB.pt
  rw [hH.aug_withJNorm_Δ M]
  rfl

lemma aug_pt_eta0 (cD : ℝ) (n : ℕ) (u : P3Vec q) :
    ((hH.aug M).toAB.withJNorm cD).pt n u (hH.aug M).η0 =
      (((M.toAB.withJNorm cD).pt n u M.η0).1, augJ M.η0 0) := by
  ext1
  · exact hH.aug_pt_fst M cD n u _ M.η0
  · rfl

/-- The augmented density at `(ϑ, (η₀,0))` is the working density at `(ϑ, η₀)`. -/
lemma aug_fθ_eta0 (ϑ : P3Vec q) : (hH.aug M).fθ (ϑ, (hH.aug M).η0) = M.fθ (ϑ, M.η0) :=
  hH.aug_fθ_slice M ϑ M.η0

end HStar

end SemiparGrid52e

end MLEJets.Bridge
