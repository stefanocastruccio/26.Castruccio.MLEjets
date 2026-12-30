import MLEJets.FarLatticePaper

/-!
# `lem:far-lattice` with a Lipschitz (instead of `C¹`) hypothesis

The proof of `lem:far-lattice` only uses `|x(ω) - x(k)| ≤ G|ω - k|` on the cell of `k`. Here:
* `far_lattice_lip`: `far_lattice` with this cell-Lipschitz bound in place of the derivative bound;
* `far_lattice_paper_lip`: `far_lattice_paper` with `x` measurable, even, and `|x(k + ζ) - x(k)| ≤ G|ζ|` for `k ∈ B`,
  `|ζ| ≤ √d s/2` (the derivative bound of the paper implies it on the `√d s`-neighbourhood of `B`). This is the form
  delivered by `LipAt` for folded densities (no differentiability of `g_h` is needed).
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace GaussianLean

open MeasureTheory Set Metric
open scoped Classical

/-- **`lem:far-lattice`, cell-Lipschitz form** (relative to the same geometric hypotheses as `far_lattice`). -/
theorem far_lattice_lip {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) (K : Finset ι) (Q : ι → Set E) (ctr : ι → E)
    (hQm : ∀ k ∈ K, MeasurableSet (Q k)) (hdisj : Set.PairwiseDisjoint (↑K) Q)
    {s Kb G Cb c C dd : ℝ} (hs : 0 < s) (hKb : 0 < Kb) (hG0 : 0 ≤ G) (hc : 0 < c) (hC : 0 < C) (hCb : 0 ≤ Cb)
    (hv : ∀ k ∈ K, μ.real (Q k) = s ^ dd) (hfin : ∀ k ∈ K, μ (Q k) < ⊤)
    (hdiam : ∀ k ∈ K, ∀ ω ∈ Q k, ‖ω - ctr k‖ ≤ Real.sqrt dd * s / 2)
    {x : E → ℝ} (hxm : Measurable x) (hlip : ∀ k ∈ K, ∀ ω ∈ Q k, |x ω - x (ctr k)| ≤ G * ‖ω - ctr k‖)
    {Bd BH R : Set E}
    (hcover : HypLatticeCover μ K Q BH R (Cb * s * (Kb ^ dd / Kb)))
    (hhalf : ∫ ω in BH, min (x ω ^ 2) 1 ∂μ = (1 / 2) * ∫ ω in Bd, min (x ω ^ 2) 1 ∂μ)
    (hmlo : c * Kb ^ dd / s ^ dd ≤ 2 * K.card) (hmhi : (2 * K.card : ℝ) ≤ C * Kb ^ dd / s ^ dd) :
    ∑ k ∈ K, min (x (ctr k) ^ 2) 1 ≥ 1 / (2 * C) * (2 * K.card) *
      ((∫ ω in Bd, min (x ω ^ 2) 1 ∂μ) / Kb ^ dd -
        max (2 * C * Cb / c) (2 * C * Real.sqrt dd) * (s / Kb + G * s)) := by
  obtain ⟨hRm, hcov, hR, hRfin⟩ := hcover
  set φ : E → ℝ := fun ω => min (x ω ^ 2) 1
  have hφm : Measurable φ := (hxm.pow_const 2).min measurable_const
  have hφ0 : ∀ ω, 0 ≤ φ ω := fun ω => le_min (sq_nonneg _) zero_le_one
  have hφ1 : ∀ ω, φ ω ≤ 1 := fun ω => min_le_right _ _
  have hε : ∀ k ∈ K, ∀ ω ∈ Q k, φ ω ≤ φ (ctr k) + 2 * (G * (Real.sqrt dd * s / 2)) := by
    intro k hk ω hω
    have h1 := abs_min_sq_one_sub_le (x ω) (x (ctr k))
    have h2 : |x ω - x (ctr k)| ≤ G * (Real.sqrt dd * s / 2) :=
      (hlip k hk ω hω).trans (mul_le_mul_of_nonneg_left (hdiam k hk ω hω) hG0)
    rw [abs_le] at h1; simp only [φ]; linarith
  have hR' := riemann_sum_lower μ K Q hQm hdisj hv hfin hRm hcov hR hRfin hφm hφ0 hφ1 ctr hε
  rw [hhalf] at hR'
  have hI0 : 0 ≤ ∫ ω in Bd, φ ω ∂μ := integral_nonneg fun ω => hφ0 ω
  have hsd : 0 < s ^ dd := Real.rpow_pos_of_pos hs dd
  have hKd : 0 < Kb ^ dd := Real.rpow_pos_of_pos hKb dd
  refine far_lattice_algebra hs hKb hG0 hc hC hCb hI0 (by positivity) hsd hKd hmlo hmhi ?_
  have e : s ^ dd * (2 * (G * (Real.sqrt dd * s / 2))) * K.card ≤
      2 * Real.sqrt dd * G * s * s ^ dd * ((2 * K.card) / 2) := by
    have : 0 ≤ s ^ dd * G * Real.sqrt dd * s * K.card := by positivity
    nlinarith
  simp only [φ] at hR' e ⊢
  linarith

variable {d : ℕ}

/-- **`lem:far-lattice`** (paper form, Lipschitz version): the constants are those of `far_lattice_paper`. -/
theorem far_lattice_paper_lip (hd : 0 < d) :
    ∃ C₀ c C c' C' : ℝ, 0 < C₀ ∧ 0 < c ∧ 0 < C ∧ 0 < c' ∧ 0 ≤ C' ∧
      ∀ (H : Set (EuclideanSpace ℝ (Fin d))) (u : EuclideanSpace ℝ (Fin d)), HalfSpaceLike H u →
      ∀ (K s : ℝ), 1 ≤ K → 0 < s → s ≤ K / C₀ →
      c * K ^ d / s ^ d ≤ 2 * ((bandIdx d s K H).card : ℝ) ∧
      2 * ((bandIdx d s K H).card : ℝ) ≤ C * K ^ d / s ^ d ∧
      ∀ (G : ℝ) (x : EuclideanSpace ℝ (Fin d) → ℝ), 0 ≤ G → (∀ ω, x (-ω) = x ω) → Measurable x →
        (∀ k ∈ (closedAnnulus (K / 2) K : Set (EuclideanSpace ℝ (Fin d))), ∀ ζ : EuclideanSpace ℝ (Fin d),
          ‖ζ‖ ≤ √d * s / 2 → |x (k + ζ) - x k| ≤ G * ‖ζ‖) →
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
  refine ⟨hmlo, hmhi, fun G x hG hev hxm hlip => ?_⟩
  set Bd := (closedAnnulus (K / 2) K : Set (EuclideanSpace ℝ (Fin d)))
  have hcover : HypLatticeCover volume (bandIdx d s K H) (latticeCell d s) (Bd ∩ H) (bandRest d K (s * √d / 2) u)
      (Cb * s * (K ^ (d : ℝ) / K)) := by
    refine ⟨bandRest_measurableSet _ _ _, band_half_cover hs hH, ?_, ?_⟩
    · rw [Real.rpow_natCast, hKP, mul_div_cancel_left₀ _ hK0.ne']; exact hRb
    · exact lt_of_le_of_lt (measure_mono inter_subset_left) (closedAnnulus_isCompact _ _).measure_lt_top
  set φ := fun ω => min (x ω ^ 2) 1
  have hφi : IntegrableOn φ Bd := by
    refine Measure.integrableOn_of_bounded (M := 1) (closedAnnulus_isCompact _ _).measure_lt_top.ne
      ((hxm.pow_const 2).min measurable_const).aestronglyMeasurable (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (le_min (sq_nonneg _) zero_le_one)]; exact min_le_right _ _
  have hhalf : ∫ ω in Bd ∩ H, φ ω = (1 / 2) * ∫ ω in Bd, φ ω := by
    refine setIntegral_inter_half hH (closedAnnulus_measurableSet _ _) (fun ω => by simp [Bd, closedAnnulus]) hφi
      fun ω hω => ?_
    simp only [φ, hev]
  have hdiam : ∀ m ∈ bandIdx d s K H, ∀ ω ∈ latticeCell d s m, ‖ω - lcPt d s m‖ ≤ Real.sqrt (d : ℝ) * s / 2 :=
    fun m _ ω hω => by have := norm_sub_lcPt_le hs hω; linarith
  have key := far_lattice_lip volume (bandIdx d s K H) (latticeCell d s) (lcPt d s)
    (fun m _ => latticeCell_measurableSet s m) ((latticeCell_disjoint hs).set_pairwise _)
    (dd := (d : ℝ)) hs hK0 hG hc hC hCb.le
    (fun m _ => by rw [latticeCell_real_volume hs, Real.rpow_natCast])
    (fun m _ => latticeCell_volume_lt_top hs m) hdiam hxm
    (fun m hm ω hω => by
      have hk := ((mem_bandIdx hs m).1 hm).1
      have := hlip _ hk (ω - lcPt d s m) (hdiam m hm ω hω)
      simpa using this) hcover hhalf
    (by rw [Real.rpow_natCast, Real.rpow_natCast]; exact hmlo)
    (by rw [Real.rpow_natCast, Real.rpow_natCast]; exact hmhi)
  rw [Real.rpow_natCast] at key
  exact key

end GaussianLean
