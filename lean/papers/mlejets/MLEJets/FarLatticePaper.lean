import MLEJets.FarLattice
import GaussianLean.Lattice.BandHalfSpace

/-!
# `lem:far-lattice` in the paper's form

`far_lattice_paper`: for `d ≥ 1` there are constants `C₀, c, C, c', C'` (depending only on `d`) such that for every
half-space `H` of the paper (`HalfSpaceLike`: the open half-space `{⟨u,ω⟩ > 0}` through `0`, `halfSpaceLike_open`, or
the lexicographically positive half-space, `halfSpaceLike_lex`), `K ≥ 1`, `0 < s ≤ K/C₀`, and
`𝒦 = sℤ^d ∩ B ∩ H` (`bandIdx`), `B = {K/2 ≤ |ω| ≤ K}`:
* `m = 2#𝒦 ∈ [c s^{-d}K^d, C s^{-d}K^d]`;
* for `x` real and even, differentiable on the `√d s`-neighbourhood of `B` with `|∇x| ≤ G` there,
  `∑_{k∈𝒦} min{x(k)², 1} ≥ c' m {K^{-d}∫_B min{x², 1} - C'(s/K + Gs)}`.

The named geometric hypotheses of `far_lattice` (`HypLatticeCover`, the half-space identity, the counting bounds) are
discharged by `GaussianLean/Lattice/BandHalfSpace.lean`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace GaussianLean

open MeasureTheory Set Metric
open scoped Classical

variable {d : ℕ}

/-- **`lem:far-lattice`** (paper form). -/
theorem far_lattice_paper (hd : 0 < d) :
    ∃ C₀ c C c' C' : ℝ, 0 < C₀ ∧ 0 < c ∧ 0 < C ∧ 0 < c' ∧ 0 ≤ C' ∧
      ∀ (H : Set (EuclideanSpace ℝ (Fin d))) (u : EuclideanSpace ℝ (Fin d)), HalfSpaceLike H u →
      ∀ (K s : ℝ), 1 ≤ K → 0 < s → s ≤ K / C₀ →
      c * K ^ d / s ^ d ≤ 2 * ((bandIdx d s K H).card : ℝ) ∧
      2 * ((bandIdx d s K H).card : ℝ) ≤ C * K ^ d / s ^ d ∧
      ∀ (G : ℝ) (x : EuclideanSpace ℝ (Fin d) → ℝ)
        (x' : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ), 0 ≤ G → (∀ ω, x (-ω) = x ω) →
        (∀ ω ∈ cthickening (√d * s) (closedAnnulus (K / 2) K : Set (EuclideanSpace ℝ (Fin d))),
          HasFDerivAt x (x' ω) ω ∧ ‖x' ω‖ ≤ G) →
        c' * (2 * ((bandIdx d s K H).card : ℝ)) *
            ((∫ ω in closedAnnulus (K / 2) K, min (x ω ^ 2) 1) / K ^ d - C' * (s / K + G * s)) ≤
          ∑ m ∈ bandIdx d s K H, min (x (lcPt d s m) ^ 2) 1 := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  set V := volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1)
  have hV : 0 < V := by
    have h1 := measure_ball_pos (volume : Measure (EuclideanSpace ℝ (Fin d))) (0 : EuclideanSpace ℝ (Fin d))
      one_pos
    exact ENNReal.toReal_pos h1.ne' measure_ball_lt_top.ne
  have hsd : 0 < √(d : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hd)
  set Cb := (2 * V * d + 1) * √(d : ℝ) * 2 ^ (d - 1)
  have hCb : 0 < Cb := by positivity
  set C₀ := max (max (8 * Cb / V) (√(d : ℝ))) 1
  set c := V / 4
  set C := 2 ^ (d + 1) * V
  have hc : 0 < c := by positivity
  have hC : 0 < C := by positivity
  set C' := max (2 * C * Cb / c) (2 * C * √(d : ℝ))
  refine ⟨C₀, c, C, 1 / (2 * C), C', by positivity, hc, hC, by positivity,
    le_trans (by positivity) (le_max_left _ _), fun H u hH K s hK hs hsK => ?_⟩
  have hK0 : 0 < K := by linarith
  have hC₀1 : 1 ≤ C₀ := le_max_right _ _
  have hC₀ : 0 < C₀ := by linarith
  have hsC : s * C₀ ≤ K := by rwa [le_div_iff₀ hC₀] at hsK
  have hs1 : s * (8 * Cb / V) ≤ K := le_trans (mul_le_mul_of_nonneg_left
    ((le_max_left _ _).trans (le_max_left _ _)) hs.le) hsC
  have hs2 : s * √(d : ℝ) ≤ K := le_trans (mul_le_mul_of_nonneg_left
    ((le_max_right _ _).trans (le_max_left _ _)) hs.le) hsC
  set n := ((bandIdx d s K H).card : ℝ)
  set P := K ^ (d - 1)
  have hP : 0 < P := by positivity
  have hKP : K ^ d = K * P := by
    rw [← pow_succ', Nat.sub_add_cancel hd]
  have hsdpos : 0 < s ^ d := by positivity
  -- counting
  have hR := volume_bandRest_le hd (K := K) (r := s * √d / 2) hH.unit (by positivity) (by linarith)
  have hRb : volume.real (bandRest d K (s * √d / 2) u) ≤ Cb * s * P := by
    refine hR.trans (le_of_eq ?_)
    simp only [Cb, P, mul_pow]; ring
  have hlo := bandIdx_card_ge hd hs hK0.le hH
  have hhalfK : K ^ d / 2 ≤ K ^ d - (K / 2) ^ d := by
    have : (K / 2) ^ d = K ^ d / 2 ^ d := div_pow _ _ _
    rw [this]
    have h2 : (2 : ℝ) ≤ 2 ^ d := by
      calc (2 : ℝ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ d := pow_le_pow_right₀ (by norm_num) hd
    have : K ^ d / 2 ^ d ≤ K ^ d / 2 := div_le_div_of_nonneg_left (by positivity) (by norm_num) h2
    linarith
  have hCbs : Cb * s * P ≤ V * K ^ d / 8 := by
    have : s * Cb ≤ K * V / 8 := by
      have := hs1; rw [mul_div_assoc', div_le_iff₀ hV] at this; linarith
    rw [hKP]; nlinarith
  have hnlo : V * K ^ d / 8 ≤ s ^ d * n := by
    have := mul_le_mul_of_nonneg_left hhalfK hV.le
    nlinarith
  have hnhi : s ^ d * n ≤ (2 * K) ^ d * V := bandIdx_card_le hs (by linarith) H
  have hmlo : c * K ^ d / s ^ d ≤ 2 * n := by
    rw [div_le_iff₀ hsdpos]; simp only [c]; nlinarith
  have hmhi : 2 * n ≤ C * K ^ d / s ^ d := by
    rw [le_div_iff₀ hsdpos]; simp only [C]; rw [mul_pow] at hnhi; rw [pow_succ]; nlinarith
  refine ⟨hmlo, hmhi, fun G x x' hG hev hx => ?_⟩
  -- the modified function `x̃ = x` on the neighbourhood, `0` outside
  set Bd := (closedAnnulus (K / 2) K : Set (EuclideanSpace ℝ (Fin d)))
  set Nb := cthickening (√d * s) Bd
  have hNb : MeasurableSet Nb := isClosed_cthickening.measurableSet
  set xt := Nb.piecewise x 0
  have hxt : Measurable xt := ContinuousOn.measurable_piecewise
    (fun ω hω => (hx ω hω).1.continuousAt.continuousWithinAt) continuousOn_const hNb
  have hxtN : ∀ ω ∈ Nb, xt ω = x ω := fun ω hω => Set.piecewise_eq_of_mem _ _ _ hω
  have hBN : Bd ⊆ Nb := self_subset_cthickening _
  have hcellN : ∀ m ∈ bandIdx d s K H, latticeCell d s m ⊆ Nb := by
    intro m hm ω hω
    have hk := ((mem_bandIdx hs m).1 hm).1
    refine mem_cthickening_of_dist_le ω (lcPt d s m) _ _ hk ?_
    rw [dist_eq_norm]
    have := norm_sub_lcPt_le hs hω
    nlinarith
  have hkN : ∀ m ∈ bandIdx d s K H, lcPt d s m ∈ Nb := fun m hm => hBN ((mem_bandIdx hs m).1 hm).1
  -- the hypotheses of `far_lattice`
  have hcover : HypLatticeCover volume (bandIdx d s K H) (latticeCell d s) (Bd ∩ H) (bandRest d K (s * √d / 2) u)
      (Cb * s * (K ^ (d : ℝ) / K)) := by
    refine ⟨bandRest_measurableSet _ _ _, band_half_cover hs hH, ?_, ?_⟩
    · rw [Real.rpow_natCast, hKP, mul_div_cancel_left₀ _ hK0.ne']; exact hRb
    · exact lt_of_le_of_lt (measure_mono inter_subset_left) (closedAnnulus_isCompact _ _).measure_lt_top
  set φ := fun ω => min (xt ω ^ 2) 1
  have hφi : IntegrableOn φ Bd := by
    refine Measure.integrableOn_of_bounded (M := 1) (closedAnnulus_isCompact _ _).measure_lt_top.ne
      ((hxt.pow_const 2).min measurable_const).aestronglyMeasurable (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (le_min (sq_nonneg _) zero_le_one)]; exact min_le_right _ _
  have hhalf : ∫ ω in Bd ∩ H, φ ω = (1 / 2) * ∫ ω in Bd, φ ω := by
    refine setIntegral_inter_half hH (closedAnnulus_measurableSet _ _) (fun ω => by simp [Bd, closedAnnulus]) hφi
      fun ω hω => ?_
    have hω' : -ω ∈ Bd := by simpa [Bd, closedAnnulus] using hω
    simp only [φ, hxtN ω (hBN hω), hxtN (-ω) (hBN hω'), hev]
  have key := far_lattice volume (bandIdx d s K H) (latticeCell d s) (lcPt d s)
    (fun m _ => latticeCell_measurableSet s m) ((latticeCell_disjoint hs).set_pairwise _)
    (fun m _ => latticeCell_convex s m) (dd := (d : ℝ)) hs hK0 hG hc hC hCb.le
    (fun m _ => by rw [latticeCell_real_volume hs, Real.rpow_natCast])
    (fun m _ => latticeCell_volume_lt_top hs m) (fun m _ => lcPt_mem_latticeCell hs m)
    (fun m _ ω hω => by have := norm_sub_lcPt_le hs hω; linarith) hxt (x' := x')
    (fun m hm ω hω => ((hx ω (hcellN m hm hω)).1.hasFDerivWithinAt).congr
      (fun y hy => hxtN y (hcellN m hm hy)) (hxtN ω (hcellN m hm hω)))
    (fun m hm ω hω => (hx ω (hcellN m hm hω)).2) hcover hhalf
    (by rw [Real.rpow_natCast, Real.rpow_natCast]; exact hmlo)
    (by rw [Real.rpow_natCast, Real.rpow_natCast]; exact hmhi)
  rw [Real.rpow_natCast] at key
  have hsum : ∑ m ∈ bandIdx d s K H, min (xt (lcPt d s m) ^ 2) 1 = ∑ m ∈ bandIdx d s K H, min (x (lcPt d s m) ^ 2) 1 :=
    Finset.sum_congr rfl fun m hm => by rw [hxtN _ (hkN m hm)]
  have hint : ∫ ω in Bd, min (xt ω ^ 2) 1 = ∫ ω in Bd, min (x ω ^ 2) 1 :=
    setIntegral_congr_fun (closedAnnulus_measurableSet _ _) fun ω hω => by simp only [hxtN ω (hBN hω)]
  rw [hsum, hint] at key
  exact key

end GaussianLean
