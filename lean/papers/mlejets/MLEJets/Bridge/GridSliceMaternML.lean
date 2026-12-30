import MLEJets.Bridge.GridSlicePilot
import MLEJets.Bridge.GridPaperFUnifiedML

/-!
# The ML clause of the unified Matérn instance (`d ≤ 3`, known `ν` = the slice `β = β₀`)

Through the reparametrisation `a ↦ √a` (`sliceParams`), the hypotheses that `grid_paper_F_unified_ML` keeps for the
ML clause are discharged for the Matérn slice of `nassHSU`, from the `MaternParams` lemmas:

* `slM_dθ_eq`, `slM_Jmat`, `slM_normD`, `slM_pt_fst`: the slice and the Matérn model have the same scores at the
  truth, the same Whittle information and the same norming `Δ_h = J_h^{-1/2}`;
* `slM_B2`: (B2) on `U_s × H` (from `MaternParams.hasFDeriv_ω`, `norm_fω_le`; `a' = √(c₀-ρ)/2`);
* `slM_hAssD`: Assumption D at `η₀` (from `MaternParams.hAssD`);
* `slM_box`: a box `[lo, hi] ⊆ (τ₀ - 1, τ₀ + 1)` lies in `U_s`;
* **`grid_paper_F_unified_matern_ML`**: `grid_paper_F_unified_ML` for the Matérn family (`1 ≤ d ≤ 3`, `0 < ρ`):
  kept only the design, the atoms and the box.

All class 1 (no `sorry`, no `axiom`).
-/

namespace MLEJets.Bridge

open Real Set MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton GaussianLean.L2Compression
open GaussianLean.Poisson GaussianLean.TaperGrid MLEJets.Partials19b AsymptoticStats ProbabilityTheory
open MLEJets.Bridge.MaternGrid GaussianLean.MaternKernel

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace MaternNuisD3

variable {d : ℕ} {τ₀ β₀ : ℝ} {c η0 : P3Vec 1} {ρ ρ' : ℝ}

local notation "E" => EuclideanSpace ℝ (Fin d)

section slice

variable (hd3 : d ≤ 3) (hβ : (d : ℝ) < 2 * β₀) (hρ : ρ < ρ') (hc : ρ' < c.ofLp 0)
  (hη0 : η0 ∈ Metric.closedBall c ρ) (N : ℕ → ℕ) (h : ℕ → ℝ) (m : ∀ n, Fin (N n) → (Fin d → ℤ))
  (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1) (hm : ∀ n, Function.Injective (m n))

lemma slM_dθ_eq {e : P3Vec 1} (he : 0 < e.ofLp 0) (v : P3Vec (0 + 1)) (a : Fin (0 + 1)) (ω : Fin d → ℝ) :
    (slM (τ₀ := τ₀) hd3 hβ hρ hc hη0 N h m hh hh1 hm).dθ (v, e) a ω = maternF (β₀ - d / 2) (v, sqrtPt e) ω := by
  have ha : a = 0 := Subsingleton.elim (α := Fin 1) _ _
  subst ha
  show sliceF (nL (d := d)) β₀ (v, e) ω * pd (nL e) (slJet β₀ v) (slDir 0) ω = _
  rw [pd_nL, sliceF_eq_maternF he]
  simp [slDir, eTau]

lemma slM_fθ_eq {e : P3Vec 1} (he : 0 < e.ofLp 0) (v : P3Vec (0 + 1)) :
    (slM (τ₀ := τ₀) hd3 hβ hρ hc hη0 N h m hh hh1 hm).fθ (v, e) = maternF (β₀ - d / 2) (v, sqrtPt e) :=
  funext fun ω => sliceF_eq_maternF he v ω

lemma slM_Jmat (cD : ℝ) (n : ℕ) :
    (slM (τ₀ := τ₀) hd3 hβ hρ hc hη0 N h m hh hh1 hm).toAB.Jmat cD n =
      (slP (τ₀ := τ₀) hβ hρ hc hη0 N h m hh hh1 hm).model.toAB.Jmat cD n := by
  set Ms := slM (τ₀ := τ₀) hd3 hβ hρ hc hη0 N h m hh hh1 hm
  set P := slP (τ₀ := τ₀) hβ hρ hc hη0 N h m hh hh1 hm
  have hf : Ms.toAB.fθ (Ms.toAB.ϑ0, Ms.toAB.η0) = P.model.toAB.fθ (P.model.toAB.ϑ0, P.model.toAB.η0) :=
    slM_fθ_base (τ₀ := τ₀) hd3 hβ hρ hc hη0 N h m hh hh1 hm
  have hd : (fun a => Ms.toAB.dθ (Ms.toAB.ϑ0, Ms.toAB.η0) a) =
      fun a => P.model.toAB.dθ (P.model.toAB.ϑ0, P.model.toAB.η0) a := by
    funext a ω
    show Ms.dθ (Ms.pH _) a ω = P.model.dθ (P.model.pH _) a ω
    rw [P3FoldModelABH.pH_of_mem _ Ms.η0_mem, P3FoldModelABH.pH_of_mem _ P.model.η0_mem]
    exact slM_dθ_eq (τ₀ := τ₀) hd3 hβ hρ hc hη0 N h m hh hh1 hm (pos_of_mem_H hρ hc hη0) _ a ω
  unfold P3FoldModelAB.Jmat P3FoldModelAB.sym0
  rw [hf, hd]
  rfl

lemma slM_normD (cD : ℝ) (n : ℕ) (a : Fin 1) :
    (slM (τ₀ := τ₀) hd3 hβ hρ hc hη0 N h m hh hh1 hm).toAB.normD cD n a =
      (slP (τ₀ := τ₀) hβ hρ hc hη0 N h m hh hh1 hm).model.toAB.normD cD n a := by
  unfold P3FoldModelAB.normD
  rw [slM_Jmat]

lemma slM_pt_fst (cD : ℝ) (n : ℕ) (u : P3Vec 1) :
    (((slM (τ₀ := τ₀) hd3 hβ hρ hc hη0 N h m hh hh1 hm).toAB.withJNorm cD).pt n u η0).1 =
      (((slP (τ₀ := τ₀) hβ hρ hc hη0 N h m hh hh1 hm).model.toAB.withJNorm cD).pt n u
        (slP (τ₀ := τ₀) hβ hρ hc hη0 N h m hh hh1 hm).model.η0).1 := by
  show slOf (nX0 τ₀ β₀) + WithLp.toLp 2 (fun b => (slM (τ₀ := τ₀) hd3 hβ hρ hc hη0 N h m hh hh1 hm).toAB.normD cD n b
      * WithLp.ofLp u b) =
    slOf (nX0 τ₀ β₀) + WithLp.toLp 2 (fun b => (slP (τ₀ := τ₀) hβ hρ hc hη0 N h m hh hh1 hm).model.toAB.normD cD n b
      * WithLp.ofLp u b)
  simp only [slM_normD]

/-- `a' = √(c₀ - ρ)/2` for the slice parameters. -/
lemma slP_a' : (slP (τ₀ := τ₀) hβ hρ hc hη0 N h m hh hh1 hm).a' = sLo c ρ / 2 := by
  show (WithLp.toLp 2 (fun _ => sHi c ρ) : P3Vec 1).ofLp 0 - (sHi c ρ - 1 / 2 * sLo c ρ) = _
  simp; ring

/-- **(B2) of the Matérn slice on `U_s × H`.** -/
theorem slM_B2 :
    (slM (τ₀ := τ₀) hd3 hβ hρ hc hη0 N h m hh hh1 hm).P3AssB2OnH
      (fun p => (slP (τ₀ := τ₀) hβ hρ hc hη0 N h m hh hh1 hm).fω (p.1, sqrtPt p.2))
      (fun p _ => (slP (τ₀ := τ₀) hβ hρ hc hη0 N h m hh hh1 hm).fω (p.1, sqrtPt p.2))
      (slP (τ₀ := τ₀) hβ hρ hc hη0 N h m hh hh1 hm).Aω := by
  set Ms := slM (τ₀ := τ₀) hd3 hβ hρ hc hη0 N h m hh hh1 hm
  set P := slP (τ₀ := τ₀) hβ hρ hc hη0 N h m hh hh1 hm
  have hpos : ∀ p ∈ Ms.U ×ˢ Ms.H, 0 < p.2.ofLp 0 := fun p hp => pos_of_mem_H hρ hc hp.2
  have hsq : ∀ p ∈ Ms.U ×ˢ Ms.H, (sqrtPt p.2).ofLp 0 = √(p.2.ofLp 0) := fun p _ => by simp [sqrtPt]
  have hne : ∀ p ∈ Ms.U ×ˢ Ms.H, (sqrtPt p.2).ofLp 0 ≠ 0 := fun p hp => by
    rw [hsq p hp]; exact (Real.sqrt_pos.2 (hpos p hp)).ne'
  have ha' : ∀ p ∈ Ms.U ×ˢ Ms.H, P.a' ≤ |(sqrtPt p.2).ofLp 0| := fun p hp => by
    rw [hsq p hp, abs_of_nonneg (Real.sqrt_nonneg _), slP_a']
    have := sLo_le_sqrt (c := c) (ρ := ρ) hp.2; have := sLo_pos hρ hc; linarith
  have hfθ : ∀ p ∈ Ms.U ×ˢ Ms.H, Ms.fθ p = maternF P.ν (p.1, sqrtPt p.2) := fun p hp =>
    slM_fθ_eq (τ₀ := τ₀) hd3 hβ hρ hc hη0 N h m hh hh1 hm (hpos p hp) p.1
  have hdθ : ∀ p ∈ Ms.U ×ˢ Ms.H, ∀ a, Ms.dθ p a = maternF P.ν (p.1, sqrtPt p.2) := fun p hp a =>
    funext fun ω => slM_dθ_eq (τ₀ := τ₀) hd3 hβ hρ hc hη0 N h m hh hh1 hm (hpos p hp) p.1 a ω
  refine ⟨P.Aω_nonneg, fun p hp ω => ?_, fun p hp ω => ?_, fun p hp a ω => ?_, fun p hp a ω => ?_⟩
  · rw [hfθ p hp]; exact P.hasFDeriv_ω _ (hne p hp) ω
  · rw [hfθ p hp]; exact P.norm_fω_le _ (ha' p hp) ω
  · rw [hdθ p hp a]; exact P.hasFDeriv_ω _ (hne p hp) ω
  · have ha : a = 0 := Subsingleton.elim (α := Fin 1) _ _
    subst ha
    show _ ≤ _ * (1 + _) ^ (-(slγ γ0 (0 : Fin (0 + 1)))) * _ * _
    rw [show slγ γ0 (0 : Fin (0 + 1)) = 0 from rfl, neg_zero, rpow_zero, mul_one, hfθ p hp]
    exact P.norm_fω_le _ (ha' p hp) ω

/-- **Assumption D at `η₀` for the Matérn slice.** -/
theorem slM_hAssD {cD : ℝ} (hcD : 0 < cD) {lo hi : Fin 1 → ℝ} :
    ∃ c C : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u : P3Vec (0 + 1),
      P3FoldModelAB.InBox lo hi
        (((slM (τ₀ := τ₀) hd3 hβ hρ hc hη0 N h m hh hh1 hm).toAB.withJNorm cD).pt n u η0).1 →
      c * ‖u‖ ^ 2 - C ≤ ∫ ω in (Ch (h n) : Set E),
        (foldE (h n) (sliceF nL (nX0 τ₀ β₀).2.2
          (((slM (τ₀ := τ₀) hd3 hβ hρ hc hη0 N h m hh hh1 hm).toAB.withJNorm cD).pt n u η0)) ω /
          foldE (h n) (sliceF nL (nX0 τ₀ β₀).2.2 (slOf (nX0 τ₀ β₀), η0)) ω - 1) ^ 2 := by
  set P := slP (τ₀ := τ₀) hβ hρ hc hη0 N h m hh hh1 hm
  obtain ⟨c', C, hc', hev⟩ := P.hAssD (lo := lo) (hi := hi) hcD
  refine ⟨c', C, hc', hev.mono fun n hn u hb => ?_⟩
  have hp1 := slM_pt_fst (τ₀ := τ₀) hd3 hβ hρ hc hη0 N h m hh hh1 hm cD n u
  have hpos := pos_of_mem_H hρ hc hη0
  have hF1 : sliceF nL (nX0 τ₀ β₀).2.2
      (((slM (τ₀ := τ₀) hd3 hβ hρ hc hη0 N h m hh hh1 hm).toAB.withJNorm cD).pt n u η0) =
      P.model.fθ ((P.model.toAB.withJNorm cD).pt n u P.model.η0) := by
    funext ω
    show sliceF (nL (d := d)) β₀ ((((slM (τ₀ := τ₀) hd3 hβ hρ hc hη0 N h m hh hh1 hm).toAB.withJNorm cD).pt n u
      η0).1, η0) ω = maternF P.ν (((P.model.toAB.withJNorm cD).pt n u P.model.η0).1, sqrtPt η0) ω
    rw [hp1]; exact sliceF_eq_maternF hpos _ ω
  have hF0 : sliceF nL (nX0 τ₀ β₀).2.2 (slOf (nX0 τ₀ β₀), η0) = P.model.fθ (P.model.ϑ0, P.model.η0) :=
    funext fun ω => sliceF_eq_maternF hpos _ ω
  rw [hF1, hF0]
  exact hn u (hp1 ▸ hb)

/-- A box `[lo, hi] ⊆ (τ₀ - 1, τ₀ + 1)` lies in the slice's parameter set. -/
lemma slM_box {lo hi : Fin 1 → ℝ} (hL : τ₀ - 1 < lo 0) (hR : hi 0 < τ₀ + 1) :
    ∀ ϑ, P3FoldModelAB.InBox lo hi ϑ → ϑ ∈ sliceU (nU β₀) (nX0 τ₀ β₀) := fun ϑ hb => by
  have h1 := (hb 0).1; have h2 := (hb 0).2
  refine ⟨⟨trivial, trivial, ?_, ?_⟩, ?_⟩
  · show β₀ - 1 < β₀; linarith
  · show β₀ < β₀ + 1; linarith
  · rw [Metric.mem_ball, Prod.dist_eq, Prod.dist_eq]
    have e0 : dist (slJet (nX0 τ₀ β₀).2.2 ϑ).2.1 (nX0 τ₀ β₀).2.1 = 0 := by
      rw [dist_eq_zero]; exact Subsingleton.elim _ _
    rw [e0]
    simp only [slJet, nX0, dist_self, Real.dist_eq]
    have : |ϑ 0 - τ₀| < 1 := by
      rw [abs_lt]; constructor <;> [linarith [show ϑ 0 = ϑ.ofLp 0 from rfl]; linarith [show ϑ 0 = ϑ.ofLp 0 from rfl]]
    simpa using this

end slice

/-- **Main-text `thm:grid` with "Theorem `thm:main1` applies", the Matérn instance** (`1 ≤ d ≤ 3`; jet `(τ, β)`,
range `a = α²` a nuisance in `H = B̄(c,ρ)`, `0 < ρ < ρ' < c₀`): `grid_paper_F_unified_ML` with `AssHSU` = `nassHSU`,
Assumption G at `η₀` (`nhG_seq`, `nhG2`, `Γ = gram2 d β₀`), and the ML hypotheses discharged through `a ↦ √a`:
(B2) on `U_s × H` (`slM_B2`), Assumption D (`slM_hAssD`), the box (`slM_box`), `H` convex with interior.
Conclusion: known `ν` (the slice): (a), minimax, (b), ML with the range fixed at any `a* ∈ H` and ML jointly over
`[lo,hi] × H`, all efficient under every `a ∈ H`; unknown `ν`: (a), minimax, (b). Kept: the design, the atoms, the
box `τ₀ - 1 < lo < τ₀ < hi < τ₀ + 1`. -/
theorem grid_paper_F_unified_matern_ML (hd : 1 ≤ d) (hd3 : d ≤ 3) (hβ : (d : ℝ) < 2 * β₀) (hρ0 : 0 < ρ)
    (hρ : ρ < ρ') (hc : ρ' < c.ofLp 0) (hη0 : η0 ∈ Metric.closedBall c ρ)
    (N : ℕ → ℕ) (hN : ∀ n, 0 < N n) (noise : Option (Fin (0 + 2))) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    (A : P3Atoms (0 + 2) 1 (centNuisCov (nassHSU (τ₀ := τ₀) hd3 hβ hρ hc hη0).toAssHS (nU_isOpen β₀)
      (nU_convex β₀) (nX0_mem τ₀ β₀) N (centDelta Dd (nL η0) (nX0 τ₀ β₀) h) noise h m
      (centDelta_pos ((nassHSU (τ₀ := τ₀) hd3 hβ hρ hc hη0).F η0 (nassHSU (τ₀ := τ₀) hd3 hβ hρ hc hη0).η0_mem)
        hd hh hh1 hDd0 (nhG_seq hd (pos_of_mem_H hρ hc hη0) hβ hDd0 hh hh1 htend)) hh hh1 hm).toCovData.N)
    (As : P3Atoms (0 + 1) 1 N) (nobs : ℕ → ℝ)
    {lo hi : Fin (0 + 1) → ℝ} (hL : τ₀ - 1 < lo 0) (hlo : lo 0 < τ₀) (hhi : τ₀ < hi 0) (hR : hi 0 < τ₀ + 1) :
    type_of% (grid_paper_F_unified_ML (nassHSU (τ₀ := τ₀) hd3 hβ hρ hc hη0) (nU_isOpen β₀) (nU_convex β₀)
      (nX0_mem τ₀ β₀) hd N hN noise h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid
      (nhG_seq hd (pos_of_mem_H hρ hc hη0) hβ hDd0 hh hh1 htend) (nhG2 hd (pos_of_mem_H hρ hc hη0) hβ hDd0 hh htend)
      (gram2_posDef hd hβ) A As nobs (slM_B2 (τ₀ := τ₀) hd3 hβ hρ hc hη0 N h m hh hh1 hm)
      (lo := lo) (hi := hi) (fun b => by rw [Subsingleton.elim (α := Fin 1) b 0, slOf_nX0_coord]; exact hlo)
      (fun b => by rw [Subsingleton.elim (α := Fin 1) b 0, slOf_nX0_coord]; exact hhi) (slM_box hL hR)
      (slM_hAssD (τ₀ := τ₀) hd3 hβ hρ hc hη0 N h m hh hh1 hm (div_pos hDd0 (by have := pi_pos; positivity)))
      (convex_closedBall c ρ)
      ⟨c, by rw [interior_closedBall _ hρ0.ne']; exact Metric.mem_ball_self hρ0⟩) :=
  grid_paper_F_unified_ML (nassHSU (τ₀ := τ₀) hd3 hβ hρ hc hη0) (nU_isOpen β₀) (nU_convex β₀)
      (nX0_mem τ₀ β₀) hd N hN noise h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid
      (nhG_seq hd (pos_of_mem_H hρ hc hη0) hβ hDd0 hh hh1 htend) (nhG2 hd (pos_of_mem_H hρ hc hη0) hβ hDd0 hh htend)
      (gram2_posDef hd hβ) A As nobs (slM_B2 (τ₀ := τ₀) hd3 hβ hρ hc hη0 N h m hh hh1 hm)
      (lo := lo) (hi := hi) (fun b => by rw [Subsingleton.elim (α := Fin 1) b 0, slOf_nX0_coord]; exact hlo)
      (fun b => by rw [Subsingleton.elim (α := Fin 1) b 0, slOf_nX0_coord]; exact hhi) (slM_box hL hR)
      (slM_hAssD (τ₀ := τ₀) hd3 hβ hρ hc hη0 N h m hh hh1 hm (div_pos hDd0 (by have := pi_pos; positivity)))
      (convex_closedBall c ρ)
      ⟨c, by rw [interior_closedBall _ hρ0.ne']; exact Metric.mem_ball_self hρ0⟩

end MaternNuisD3

end MLEJets.Bridge
