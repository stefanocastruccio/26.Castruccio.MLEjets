import MLEJets.GridTaper.Companion5bStatement
import GaussianLean.Lattice.AliasedPowerSums
/-!
# Companion Theorem 5(b): `L_c` is bounded and continuous, and `G_{e,c}` is positive definite

(companion paper: `main_aos_flat.tex`, Section 3.4 (`Ψ^L_0`, `L_c`, `G_{e,c}`); `supplement_aos_flat.tex`, Section
`app:gridbeta`, proof of Theorem 5(b), last bullet: "`G_{e,c}` is positive definite".)

* `aliasSumL_eq`: on `{0 < |u| ≤ π}`, `Ψ^L_0 = Ψ_{ℓ_0e_0} - 2Ψ^{log}_0 + 2 log|u| Ψ_0` (all three sums converge).
* `Lc_bdd`, `continuousOn_Lc`: `L_c` is bounded and continuous on `{0 < |u| ≤ cπ}`.
* `PhiB_bound`: `|Φ_β(u)| ≤ C|u|^{-d/4}` there.
* `PhiE_indep`: the family `(Φ_0, …, Φ_J, Φ_β)` is linearly independent modulo null functions (the `t ↓ 0`
  argument: the `Φ_j`, `j ≥ 1`, blow up like `|u|^{-γ_j}`, faster than `log`; then `Φ_β ∼ -2 log|u|` beats the bounded
  `Φ_0`).
* **`gridGec_posDef`**: conclusion (1) of `Thm5b`.
-/

open MeasureTheory Filter GaussianLean Metric Set
open scoped Real Topology

noncomputable section

namespace Microergodic.C5b

variable {d J : ℕ}

/-! ### The aliased log sum -/

/-- The `p`-th term of `Ψ^L_0`. -/
lemma aliasSumL_term (e ℓ : Freq d → ℝ) (β : ℝ) {u : Freq d} (hu0 : u ≠ 0) (hu : ‖u‖ ≤ π)
    (p : {p : Fin d → ℤ // p ≠ 0}) :
    (ℓ (yP u p) - 2 * Real.log (‖u + latticePt d (2 * π) p‖ / ‖u‖)) * e (yP u p) *
        ‖u + latticePt d (2 * π) p‖ ^ (-(2 * β)) =
      GaussianLean.aliasTerm (fun y => ℓ y * e y) (2 * β) p u -
        2 * GaussianLean.aliasLogTerm e (2 * β) p u + 2 * Real.log ‖u‖ * GaussianLean.aliasTerm e (2 * β) p u := by
  have hv := GaussianLean.norm_add_latticePt_pos hu p.2
  have hu' : 0 < ‖u‖ := norm_pos_iff.2 hu0
  simp only [GaussianLean.aliasLogTerm, GaussianLean.aliasTerm, yP]
  rw [Real.log_div hv.ne' hu'.ne']
  ring

/-- `Ψ^L_0 = Ψ_{ℓ_0e_0} - 2Ψ^{log}_0 + 2 log|u| Ψ_0` on `{0 < |u| ≤ π}`. -/
theorem aliasSumL_eq {e ℓ : Freq d → ℝ} (he : ContinuousOn e (sphere 0 1)) (hℓ : ContinuousOn ℓ (sphere 0 1))
    {β : ℝ} (hβ : (d : ℝ) < 2 * β) {u : Freq d} (hu0 : u ≠ 0) (hu : ‖u‖ ≤ π) :
    aliasSumL e ℓ β u = GaussianLean.aliasSum (fun y => ℓ y * e y) (2 * β) u -
      2 * GaussianLean.aliasLog e (2 * β) u + 2 * Real.log ‖u‖ * GaussianLean.aliasSum e (2 * β) u := by
  have h1 : Summable fun p => GaussianLean.aliasTerm (fun y => ℓ y * e y) (2 * β) p u :=
    GaussianLean.summable_aliasTerm (hℓ.mul he) hβ hu
  have h2 := GaussianLean.summable_aliasLogTerm he hβ hu
  have h3 := GaussianLean.summable_aliasTerm he hβ hu
  unfold aliasSumL
  rw [tsum_congr (aliasSumL_term e ℓ β hu0 hu), Summable.tsum_add (h1.sub (h2.mul_left 2)) (h3.mul_left _),
    Summable.tsum_sub h1 (h2.mul_left 2), tsum_mul_left, tsum_mul_left]
  rfl

lemma aliasSum_eq_gl (e : Freq d → ℝ) (s : ℝ) : Microergodic.aliasSum e s = GaussianLean.aliasSum e s := rfl

/-- `x^{2β}|log x| ≤ C` on `(0, R]`. -/
lemma rpow_mul_abs_log_le {β R : ℝ} (hβ : 0 < β) (_hR : 0 ≤ R) :
    ∃ C, ∀ x : ℝ, 0 < x → x ≤ R → x ^ (2 * β) * |Real.log x| ≤ C := by
  refine ⟨(R ^ (3 * β) + R ^ β) / β, fun x hx hxR => ?_⟩
  have hlog1 : Real.log x ≤ x ^ β / β := Real.log_le_rpow_div hx.le hβ
  have hlog2 : -Real.log x ≤ x ^ (-β) / β := by
    have := Real.log_le_rpow_div (inv_pos.2 hx).le hβ
    rwa [Real.log_inv, Real.inv_rpow hx.le, ← Real.rpow_neg hx.le] at this
  have habs : |Real.log x| ≤ x ^ β / β + x ^ (-β) / β := by
    have h1 : 0 ≤ x ^ β / β := by positivity
    have h2 : 0 ≤ x ^ (-β) / β := by positivity
    rcases abs_cases (Real.log x) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> linarith
  have e1 : x ^ (2 * β) * (x ^ β / β + x ^ (-β) / β) = (x ^ (3 * β) + x ^ β) / β := by
    rw [mul_add, mul_div_assoc', mul_div_assoc', ← Real.rpow_add hx, ← Real.rpow_add hx, add_div]
    ring_nf
  calc x ^ (2 * β) * |Real.log x| ≤ x ^ (2 * β) * (x ^ β / β + x ^ (-β) / β) :=
        mul_le_mul_of_nonneg_left habs (by positivity)
    _ = (x ^ (3 * β) + x ^ β) / β := e1
    _ ≤ (R ^ (3 * β) + R ^ β) / β := by
        gcongr

lemma continuousOn_dirComp {f : Freq d → ℝ} (hf : ContinuousOn f (sphere 0 1)) (r : ℝ) :
    ContinuousOn (fun u : Freq d => f (‖u‖⁻¹ • u)) (puncBall d r) := by
  have hn : ContinuousOn (fun u : Freq d => ‖u‖⁻¹) (puncBall d r) :=
    continuous_norm.continuousOn.inv₀ fun u hu => norm_ne_zero_iff.2 hu.2
  exact ContinuousOn.comp (g := f) hf (hn.smul continuousOn_id) fun u hu => normalize_mem_sphere hu.2

namespace GcHyp'

variable {e : Fin (J + 1) → Freq d → ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ} {c : ℝ} (H : GcHyp e β γ c)
  {ℓ : Freq d → ℝ} (hℓ : ContinuousOn ℓ (sphere 0 1))
include H hℓ

/-- `L_c` is bounded on `{0 < |u| ≤ cπ}`. -/
theorem Lc_bdd : ∃ C, ∀ u ∈ puncBall d (c * π), |Lc (e 0) ℓ β u| ≤ C := by
  obtain ⟨m, hm, hden⟩ := H.exists_den_lb
  have hπ := H.r_le_pi
  have hr := H.r_pos
  obtain ⟨Kℓ, hKℓ⟩ := (isCompact_sphere (0 : Freq d) 1).exists_bound_of_continuousOn hℓ
  obtain ⟨Ke, hKe⟩ := (isCompact_sphere (0 : Freq d) 1).exists_bound_of_continuousOn (H.e_cont 0)
  obtain ⟨K1, hK1⟩ := (isCompact_closedBall (0 : Freq d) (c * π)).exists_bound_of_continuousOn
    (Microergodic.continuousOn_aliasSum (e := fun y => ℓ y * e 0 y) (hℓ.mul (H.e_cont 0)) H.two_beta hπ)
  obtain ⟨K2, hK2⟩ := (isCompact_closedBall (0 : Freq d) (c * π)).exists_bound_of_continuousOn
    (GaussianLean.continuousOn_aliasLog (H.e_cont 0) H.two_beta hπ)
  obtain ⟨K3, hK3⟩ := (isCompact_closedBall (0 : Freq d) (c * π)).exists_bound_of_continuousOn
    (Microergodic.continuousOn_aliasSum (H.e_cont 0) H.two_beta hπ)
  obtain ⟨Cl, hCl⟩ := rpow_mul_abs_log_le H.beta_pos hr.le
  refine ⟨(Kℓ * Ke + (c * π) ^ (2 * β) * (K1 + 2 * K2) + 2 * Cl * K3) / m, fun u hu => ?_⟩
  obtain ⟨hu0, hur⟩ := mem_of_punc hu
  have hu' : 0 < ‖u‖ := norm_pos_iff.2 hu0
  have hD := hden u hu
  have hDpos := lt_of_lt_of_le hm hD
  have hsph := normalize_mem_sphere hu0
  have hball : u ∈ closedBall (0 : Freq d) (c * π) := mem_closedBall_zero_iff.2 hur
  have a1 := hKℓ _ hsph
  have a2 := hKe _ hsph
  have a3 := hK1 u hball
  have a4 := hK2 u hball
  have a5 := hK3 u hball
  have a6 := hCl ‖u‖ hu' hur
  rw [Real.norm_eq_abs] at a1 a2 a3 a4 a5
  have hp : ‖u‖ ^ (2 * β) ≤ (c * π) ^ (2 * β) :=
    Real.rpow_le_rpow (norm_nonneg _) hur (by linarith [H.beta_pos])
  have hp0 : 0 ≤ ‖u‖ ^ (2 * β) := Real.rpow_nonneg (norm_nonneg _) _
  unfold Lc
  rw [aliasSumL_eq (H.e_cont 0) hℓ H.two_beta hu0 (hur.trans hπ), abs_div, abs_of_pos hDpos,
    div_le_div_iff₀ hDpos hm, ← aliasSum_eq_gl, ← aliasSum_eq_gl]
  have hnum : |ℓ (‖u‖⁻¹ • u) * e 0 (‖u‖⁻¹ • u) + ‖u‖ ^ (2 * β) *
      (Microergodic.aliasSum (fun y => ℓ y * e 0 y) (2 * β) u - 2 * GaussianLean.aliasLog (e 0) (2 * β) u +
        2 * Real.log ‖u‖ * Microergodic.aliasSum (e 0) (2 * β) u)| ≤
      Kℓ * Ke + (c * π) ^ (2 * β) * (K1 + 2 * K2) + 2 * Cl * K3 := by
    have b1 : |ℓ (‖u‖⁻¹ • u) * e 0 (‖u‖⁻¹ • u)| ≤ Kℓ * Ke := by
      rw [abs_mul]; exact mul_le_mul a1 a2 (abs_nonneg _) ((abs_nonneg _).trans a1)
    have b2 : |‖u‖ ^ (2 * β) * (Microergodic.aliasSum (fun y => ℓ y * e 0 y) (2 * β) u -
        2 * GaussianLean.aliasLog (e 0) (2 * β) u)| ≤ (c * π) ^ (2 * β) * (K1 + 2 * K2) := by
      rw [abs_mul, abs_of_nonneg hp0]
      refine mul_le_mul hp ?_ (abs_nonneg _) (Real.rpow_nonneg hr.le _)
      calc _ ≤ |Microergodic.aliasSum (fun y => ℓ y * e 0 y) (2 * β) u| +
            |2 * GaussianLean.aliasLog (e 0) (2 * β) u| := abs_sub _ _
        _ ≤ K1 + 2 * K2 := by rw [abs_mul, abs_two]; linarith
    have b3 : |‖u‖ ^ (2 * β) * (2 * Real.log ‖u‖ * Microergodic.aliasSum (e 0) (2 * β) u)| ≤ 2 * Cl * K3 := by
      rw [show ‖u‖ ^ (2 * β) * (2 * Real.log ‖u‖ * Microergodic.aliasSum (e 0) (2 * β) u) =
        2 * (‖u‖ ^ (2 * β) * Real.log ‖u‖) * Microergodic.aliasSum (e 0) (2 * β) u by ring,
        abs_mul, abs_mul, abs_two, abs_mul, abs_of_nonneg hp0]
      have hCl0 : 0 ≤ Cl := le_trans (by positivity) a6
      exact mul_le_mul (by linarith) a5 (abs_nonneg _) (by linarith)
    calc _ = |ℓ (‖u‖⁻¹ • u) * e 0 (‖u‖⁻¹ • u) + ‖u‖ ^ (2 * β) *
          (Microergodic.aliasSum (fun y => ℓ y * e 0 y) (2 * β) u - 2 * GaussianLean.aliasLog (e 0) (2 * β) u) +
          ‖u‖ ^ (2 * β) * (2 * Real.log ‖u‖ * Microergodic.aliasSum (e 0) (2 * β) u)| := by ring_nf
      _ ≤ _ := (abs_add_three _ _ _).trans (by linarith)
  calc _ ≤ (Kℓ * Ke + (c * π) ^ (2 * β) * (K1 + 2 * K2) + 2 * Cl * K3) * m :=
        mul_le_mul_of_nonneg_right hnum hm.le
    _ ≤ _ := mul_le_mul_of_nonneg_left hD (le_trans (abs_nonneg _) hnum)


/-- `L_c` is continuous on `{0 < |u| ≤ cπ}`. -/
theorem continuousOn_Lc : ContinuousOn (Lc (e 0) ℓ β) (puncBall d (c * π)) := by
  obtain ⟨m, hm, hden⟩ := H.exists_den_lb
  have hπ := H.r_le_pi
  have hsub : puncBall d (c * π) ⊆ closedBall 0 (c * π) := sdiff_subset
  have hlog : ContinuousOn (fun u : Freq d => Real.log ‖u‖) (puncBall d (c * π)) :=
    continuous_norm.continuousOn.log fun u hu => norm_ne_zero_iff.2 hu.2
  have hA : ContinuousOn (fun u => GaussianLean.aliasSum (fun y => ℓ y * e 0 y) (2 * β) u -
      2 * GaussianLean.aliasLog (e 0) (2 * β) u + 2 * Real.log ‖u‖ * GaussianLean.aliasSum (e 0) (2 * β) u)
      (puncBall d (c * π)) := by
    refine ((((Microergodic.continuousOn_aliasSum (e := fun y => ℓ y * e 0 y) (hℓ.mul (H.e_cont 0))
      H.two_beta hπ).mono hsub).sub (continuousOn_const.mul
      ((GaussianLean.continuousOn_aliasLog (H.e_cont 0) H.two_beta hπ).mono hsub))).add
      ((continuousOn_const.mul hlog).mul
        ((Microergodic.continuousOn_aliasSum (H.e_cont 0) H.two_beta hπ).mono hsub))).congr fun u _ => rfl
  have hL : ContinuousOn (aliasSumL (e 0) ℓ β) (puncBall d (c * π)) := hA.congr fun u hu =>
    aliasSumL_eq (H.e_cont 0) hℓ H.two_beta hu.2 ((mem_of_punc hu).2.trans hπ)
  have hnum := ((continuousOn_dirComp hℓ (c * π)).mul (continuousOn_dirComp (H.e_cont 0) (c * π))).add
    ((continuousOn_normRpow c (2 * β)).mul hL)
  have hd := (continuousOn_dirComp (H.e_cont 0) (c * π)).add ((continuousOn_normRpow c (2 * β)).mul
    ((Microergodic.continuousOn_aliasSum (H.e_cont 0) H.two_beta hπ).mono hsub))
  exact (hnum.div hd fun u hu => (lt_of_lt_of_le hm (hden u hu)).ne').congr fun u _ => rfl

theorem continuousOn_PhiB : ContinuousOn (PhiB (e 0) ℓ β c) (puncBall d (c * π)) := by
  have hr := H.r_pos
  have h1 : ContinuousOn (fun u : Freq d => Real.log (‖u‖ / (c * π))) (puncBall d (c * π)) :=
    (continuous_norm.continuousOn.div_const _).log fun u hu =>
      div_ne_zero (norm_ne_zero_iff.2 hu.2) hr.ne'
  exact ((continuousOn_const.mul h1).sub (GcHyp'.continuousOn_Lc H hℓ)).neg.congr fun u _ => rfl

/-- `|Φ_β(u)| ≤ C|u|^{-d/4}` on `{0 < |u| ≤ cπ}`. -/
theorem PhiB_bound : ∃ C ≥ 0, ∀ u ∈ puncBall d (c * π),
    |PhiB (e 0) ℓ β c u| ≤ C * ‖u‖ ^ (-((d : ℝ) / 4)) := by
  obtain ⟨CL, hCL⟩ := GcHyp'.Lc_bdd H hℓ
  have hr := H.r_pos
  set ε : ℝ := (d : ℝ) / 4
  have hε : 0 < ε := by have := H.d_pos; positivity
  have hCL0 : 0 ≤ max CL 0 := le_max_right _ _
  refine ⟨(2 / ε + max CL 0) * (c * π) ^ ε, by positivity, fun u hu => ?_⟩
  obtain ⟨hu0, hur⟩ := mem_of_punc hu
  have hu' : 0 < ‖u‖ := norm_pos_iff.2 hu0
  set x := ‖u‖ / (c * π)
  have hx : 0 < x := div_pos hu' hr
  have hx1 : x ≤ 1 := (div_le_one hr).2 hur
  have ht : x ^ (-ε) = (c * π) ^ ε * ‖u‖ ^ (-ε) := by
    rw [Real.div_rpow hu'.le hr.le, Real.rpow_neg hr.le, div_eq_mul_inv, inv_inv, mul_comm]
  have ht1 : 1 ≤ x ^ (-ε) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hx hx1 (by linarith)
  have hlog : |Real.log x| ≤ x ^ (-ε) / ε := by
    have := Real.log_le_rpow_div (inv_pos.2 hx).le hε
    rw [Real.log_inv, Real.inv_rpow hx.le, ← Real.rpow_neg hx.le] at this
    rw [abs_of_nonpos (Real.log_nonpos hx.le hx1)]; exact this
  have hL := (hCL u hu).trans (le_max_left CL 0)
  unfold PhiB
  rw [abs_neg]
  calc |2 * Real.log x - Lc (e 0) ℓ β u| ≤ 2 * |Real.log x| + |Lc (e 0) ℓ β u| := by
        refine (abs_sub _ _).trans ?_; rw [abs_mul, abs_two]
    _ ≤ 2 * (x ^ (-ε) / ε) + max CL 0 * x ^ (-ε) := by
        have := mul_le_mul_of_nonneg_left ht1 hCL0
        linarith
    _ = (2 / ε + max CL 0) * x ^ (-ε) := by ring
    _ = (2 / ε + max CL 0) * (c * π) ^ ε * ‖u‖ ^ (-ε) := by rw [ht]; ring

/-- Each non-boundary member of the extended family is continuous on the punctured ball and bounded by
`C|u|^{-a}` with `a < d/2`. -/
theorem PhiE_bound (i : Fin (J + 2)) (hi : ¬ bdry (d := d) γ i) :
    ContinuousOn (PhiE e ℓ β γ c i) (puncBall d (c * π)) ∧
      ∃ C ≥ 0, ∃ a < (d : ℝ) / 2, ∀ u ∈ puncBall d (c * π), |PhiE e ℓ β γ c i u| ≤ C * ‖u‖ ^ (-a) := by
  induction i using Fin.lastCases with
  | last =>
    rw [PhiE_last]
    obtain ⟨C, hC0, hC⟩ := GcHyp'.PhiB_bound H hℓ
    refine ⟨GcHyp'.continuousOn_PhiB H hℓ, C, hC0, (d : ℝ) / 4, ?_, hC⟩
    have := H.d_pos; have : (0 : ℝ) < d := by exact_mod_cast this
    linarith
  | cast j =>
    rw [PhiE_castSucc]
    rw [bdry_castSucc] at hi
    obtain ⟨C, hC0, hC⟩ := H.gDir_bdd j
    refine ⟨H.continuousOn_Phi j, C, hC0, γ j, lt_of_le_of_ne (H.gamma_le j) hi, fun u hu => ?_⟩
    simp only [PhiG]
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), mul_comm C]
    exact mul_le_mul_of_nonneg_left (hC u hu) (Real.rpow_nonneg (norm_nonneg _) _)

end GcHyp'

/-- A function continuous on `{0 < |u| ≤ r}` with `|F(u)| ≤ C|u|^{-a}`, `a < d`, is integrable on `{|u| ≤ r}`. -/
theorem integrableOn_of_rpow_bound (hd : 0 < d) {r : ℝ} {F : Freq d → ℝ}
    (hF : ContinuousOn F (puncBall d (r * π))) {C a : ℝ} (hC : 0 ≤ C) (ha : a < d)
    (hb : ∀ u ∈ puncBall d (r * π), |F u| ≤ C * ‖u‖ ^ (-a)) :
    IntegrableOn F (closedBall 0 (r * π)) := by
  set V := puncBall d (r * π)
  set G := V.indicator F
  have hmeas : AEStronglyMeasurable G volume :=
    (aestronglyMeasurable_indicator_iff (measurableSet_punc r)).2 (hF.aestronglyMeasurable (measurableSet_punc r))
  have hbound : ∀ x : Freq d, ‖G x‖ ≤ C * ‖x‖ ^ (-a) := by
    intro x
    by_cases hx : x ∈ V
    · simp only [G, indicator_of_mem hx, Real.norm_eq_abs]; exact hb x hx
    · simp only [G, indicator_of_notMem hx, norm_zero]
      exact mul_nonneg hC (Real.rpow_nonneg (norm_nonneg _) _)
  have hfin : Module.finrank ℝ (Freq d) = d := finrank_euclideanSpace_fin
  have hint : IntegrableOn G (ball 0 (r * π + 1)) volume :=
    integrableOn_ball_of_norm_le_rpow (by rw [hfin]; exact hd) (by rw [hfin]; exact ha)
      (Eventually.of_forall hbound) hmeas
  have hint' : IntegrableOn G (closedBall 0 (r * π)) volume :=
    hint.mono_set (closedBall_subset_ball (by linarith))
  refine hint'.congr_fun_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_closedBall,
    ae_restrict_of_ae (ae_ne_zero_freq hd)] with x hx hx0
  simp only [G, indicator_of_mem (show x ∈ V from ⟨hx, hx0⟩)]

namespace GcHyp'

variable {e : Fin (J + 1) → Freq d → ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ} {c : ℝ} (H : GcHyp e β γ c)
  {ℓ : Freq d → ℝ} (hℓ : ContinuousOn ℓ (sphere 0 1))
include H hℓ

/-- `Φ_iΦ_j ∈ L¹(|u| ≤ cπ)` for non-boundary `i, j` of the extended family. -/
theorem integrableOn_PhiE_mul (i j : Fin (J + 2)) (hi : ¬ bdry (d := d) γ i) (hj : ¬ bdry (d := d) γ j) :
    IntegrableOn (fun u => PhiE e ℓ β γ c i u * PhiE e ℓ β γ c j u) (closedBall 0 (c * π)) := by
  obtain ⟨hci, Ci, hCi0, ai, hai, hbi⟩ := GcHyp'.PhiE_bound H hℓ i hi
  obtain ⟨hcj, Cj, hCj0, aj, haj, hbj⟩ := GcHyp'.PhiE_bound H hℓ j hj
  refine integrableOn_of_rpow_bound H.d_pos (hci.mul hcj) (mul_nonneg hCi0 hCj0) (a := ai + aj)
    (by linarith) fun u hu => ?_
  have hu' : 0 < ‖u‖ := norm_pos_iff.2 hu.2
  rw [abs_mul, neg_add, Real.rpow_add hu']
  calc |PhiE e ℓ β γ c i u| * |PhiE e ℓ β γ c j u| ≤ (Ci * ‖u‖ ^ (-ai)) * (Cj * ‖u‖ ^ (-aj)) :=
        mul_le_mul (hbi u hu) (hbj u hu) (abs_nonneg _) (by positivity)
    _ = Ci * Cj * (‖u‖ ^ (-ai) * ‖u‖ ^ (-aj)) := by ring


/-- On a ray, `Φ_β(sy) = -2 log s + K(s)` with `|K(s)| ≤ C` for `0 < s ≤ cπ`. -/
theorem PhiB_ray {y : Freq d} (hy : y ∈ sphere (0 : Freq d) 1) : ∃ C, ∀ s : ℝ, 0 < s → s ≤ c * π →
    |PhiB (e 0) ℓ β c (s • y) + 2 * Real.log s| ≤ C := by
  obtain ⟨CL, hCL⟩ := GcHyp'.Lc_bdd H hℓ
  have hr := H.r_pos
  refine ⟨2 * |Real.log (c * π)| + CL, fun s hs hsr => ?_⟩
  have hy1 : ‖y‖ = 1 := mem_sphere_zero_iff_norm.1 hy
  have hn : ‖s • y‖ = s := by rw [norm_smul, hy1, mul_one, Real.norm_of_nonneg hs.le]
  have hmem : s • y ∈ puncBall d (c * π) := by
    refine ⟨mem_closedBall_zero_iff.2 (by rw [hn]; exact hsr), fun h0 => ?_⟩
    have : ‖s • y‖ = 0 := by rw [show s • y = 0 from h0]; simp
    rw [hn] at this; exact hs.ne' this
  have hL := hCL _ hmem
  unfold PhiB
  rw [hn, Real.log_div hs.ne' hr.ne']
  calc |-(2 * (Real.log s - Real.log (c * π)) - Lc (e 0) ℓ β (s • y)) + 2 * Real.log s|
      = |2 * Real.log (c * π) + Lc (e 0) ℓ β (s • y)| := by ring_nf
    _ ≤ |2 * Real.log (c * π)| + |Lc (e 0) ℓ β (s • y)| := abs_add_le _ _
    _ ≤ 2 * |Real.log (c * π)| + CL := by rw [abs_mul, abs_two]; linarith

/-- **Linear independence of `(Φ_0, …, Φ_J, Φ_β)`** modulo null functions on `{|u| ≤ cπ}` (`γ_0 = 0`). -/
theorem PhiE_indep (hγ0 : γ 0 = 0) (a : Fin (J + 2) → ℝ)
    (h : ∀ᵐ u ∂(volume.restrict (closedBall (0 : Freq d) (c * π))), ∑ i, a i * PhiE e ℓ β γ c i u = 0) :
    a = 0 := by
  have hr := H.r_pos
  set U : Set (Freq d) := ball 0 (c * π) \ {0}
  have hUo : IsOpen U := isOpen_ball.sdiff isClosed_singleton
  have hUV : U ⊆ puncBall d (c * π) := fun u hu => ⟨ball_subset_closedBall hu.1, hu.2⟩
  have hPhiCont : ∀ i, ContinuousOn (PhiE e ℓ β γ c i) (puncBall d (c * π)) := by
    intro i
    induction i using Fin.lastCases with
    | last => rw [PhiE_last]; exact GcHyp'.continuousOn_PhiB H hℓ
    | cast j => rw [PhiE_castSucc]; exact H.continuousOn_Phi j
  have hF : ContinuousOn (fun u => ∑ i, a i * PhiE e ℓ β γ c i u) U :=
    continuousOn_finsetSum _ fun i _ => (continuousOn_const.mul (hPhiCont i)).mono hUV
  have hae : (fun u => ∑ i, a i * PhiE e ℓ β γ c i u) =ᵐ[volume.restrict U] fun _ => 0 :=
    ae_restrict_of_ae_restrict_of_subset (fun u hu => ball_subset_closedBall hu.1) h
  have hEq := Measure.eqOn_open_of_ae_eq hae hUo hF continuousOn_const
  -- the relation along a ray
  have hray : ∀ y ∈ sphere (0 : Freq d) 1, ∀ s ∈ Ioo 0 (c * π),
      ∑ i : Fin (J + 1), a i.castSucc * (s ^ (-γ i) * gDir e β γ i (s • y)) +
        a (Fin.last _) * PhiB (e 0) ℓ β c (s • y) = 0 := by
    intro y hy s hs
    have hy1 : ‖y‖ = 1 := mem_sphere_zero_iff_norm.1 hy
    have hn : ‖s • y‖ = s := by rw [norm_smul, hy1, mul_one, Real.norm_of_nonneg hs.1.le]
    have hsU : s • y ∈ U := by
      refine ⟨by rw [mem_ball_zero_iff, hn]; exact hs.2, fun h0 => ?_⟩
      have : ‖s • y‖ = 0 := by rw [show s • y = 0 from h0]; simp
      rw [hn] at this; exact hs.1.ne' this
    have h0 : ∑ i, a i * PhiE e ℓ β γ c i (s • y) = 0 := hEq hsU
    rw [Fin.sum_univ_castSucc] at h0
    simpa only [PhiE_castSucc, PhiE_last, PhiG, hn] using h0
  -- step 1: the coefficients of `Φ_j`, `j ≥ 1`, vanish
  have step1 : ∀ i : Fin (J + 1), i ≠ 0 → a i.castSucc = 0 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨i0, hi00, hai0⟩ := hcon
    have hS : (Finset.univ.filter fun i : Fin (J + 1) => a i.castSucc ≠ 0).Nonempty := ⟨i0, by simp [hai0]⟩
    set j := (Finset.univ.filter fun i : Fin (J + 1) => a i.castSucc ≠ 0).max' hS
    have hj : a j.castSucc ≠ 0 := by
      have := Finset.max'_mem _ hS
      simpa using this
    have hle : ∀ i, a i.castSucc ≠ 0 → i ≤ j := fun i hi => Finset.le_max' _ i (by simp [hi])
    have hj0 : 0 < γ j := by
      have : (0 : Fin (J + 1)) < j := lt_of_lt_of_le (Fin.pos_iff_ne_zero.2 hi00) (hle i0 hai0)
      rw [← hγ0]; exact H.gamma_mono this
    obtain ⟨y, hy, hey⟩ := H.e_ne j
    obtain ⟨CK, hCK⟩ := PhiB_ray H hℓ hy
    set φ : ℝ → ℝ := fun s => ∑ i : Fin (J + 1), a i.castSucc * (s ^ (γ j - γ i) * gDir e β γ i (s • y)) +
      a (Fin.last _) * (s ^ γ j * PhiB (e 0) ℓ β c (s • y))
    have hφ0 : φ =ᶠ[𝓝[>] 0] fun _ => 0 := by
      filter_upwards [Ioo_mem_nhdsGT hr] with s hs
      have h0 := hray y hy s hs
      calc φ s = s ^ γ j * (∑ i : Fin (J + 1), a i.castSucc * (s ^ (-γ i) * gDir e β γ i (s • y)) +
            a (Fin.last _) * PhiB (e 0) ℓ β c (s • y)) := by
            simp only [φ, mul_add, Finset.mul_sum]
            congr 1
            · refine Finset.sum_congr rfl fun i _ => ?_
              rw [sub_eq_add_neg, Real.rpow_add hs.1]; ring
            · ring
        _ = 0 := by rw [h0, mul_zero]
    have hlim1 : Tendsto (fun s => ∑ i : Fin (J + 1), a i.castSucc * (s ^ (γ j - γ i) * gDir e β γ i (s • y)))
        (𝓝[>] 0) (𝓝 (∑ i : Fin (J + 1), if i = j then a j.castSucc * (e j y / e 0 y) else 0)) := by
      refine tendsto_finsetSum _ fun i _ => ?_
      by_cases hij : i = j
      · rw [ite_eq_left hij, hij]
        have e1 : (fun s : ℝ => a j.castSucc * (s ^ (γ j - γ j) * gDir e β γ j (s • y))) =
            fun s => a j.castSucc * gDir e β γ j (s • y) := by
          funext s; rw [sub_self, Real.rpow_zero, one_mul]
        rw [e1]; exact (H.tendsto_gDir j hy).const_mul _
      · rw [ite_eq_right hij]
        by_cases hai : a i.castSucc = 0
        · simp only [hai, zero_mul]; exact tendsto_const_nhds
        · have hlt : i < j := lt_of_le_of_ne (hle i hai) hij
          have hγ : 0 < γ j - γ i := sub_pos.2 (H.gamma_mono hlt)
          have := ((tendsto_rpow_zero hγ).mul (H.tendsto_gDir i hy)).const_mul (a i.castSucc)
          simpa using this
    have hlim2 : Tendsto (fun s : ℝ => s ^ γ j * PhiB (e 0) ℓ β c (s • y)) (𝓝[>] 0) (𝓝 0) := by
      have hA : Tendsto (fun s : ℝ => s ^ γ j * (PhiB (e 0) ℓ β c (s • y) + 2 * Real.log s)) (𝓝[>] 0) (𝓝 0) := by
        refine (tendsto_rpow_zero hj0).zero_mul_isBoundedUnder_le ⟨CK, ?_⟩
        rw [eventually_map]
        filter_upwards [Ioo_mem_nhdsGT hr] with s hs
        simpa [Real.norm_eq_abs] using hCK s hs.1 hs.2.le
      have hB : Tendsto (fun s : ℝ => -2 * (Real.log s * s ^ γ j)) (𝓝[>] 0) (𝓝 0) := by
        simpa using (tendsto_log_mul_rpow_nhdsGT_zero hj0).const_mul (-2)
      have hAB := hA.add hB
      rw [add_zero] at hAB
      refine hAB.congr fun s => ?_
      ring
    have hlim := (hlim1.add (hlim2.const_mul (a (Fin.last _))))
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, mul_zero, add_zero] at hlim
    have hlim0 := tendsto_nhds_unique hlim (tendsto_const_nhds.congr' hφ0.symm)
    have he0 := H.e0_pos y hy
    rcases mul_eq_zero.1 hlim0 with h1 | h1
    · exact hj h1
    · exact hey ((div_eq_zero_iff.1 h1).resolve_right he0.ne')
  -- step 2: the coefficient of `Φ_β` vanishes
  have step2 : a (Fin.last _) = 0 := by
    obtain ⟨y, hy, -⟩ := H.e_ne 0
    obtain ⟨CK, hCK⟩ := PhiB_ray H hℓ hy
    obtain ⟨C0, hC00, hC0⟩ := H.gDir_bdd 0
    by_contra hb
    have hbpos : 0 < |a (Fin.last _)| := abs_pos.2 hb
    set B := |a (0 : Fin (J + 1)).castSucc| * C0 + |a (Fin.last _)| * CK
    have hev := (Real.tendsto_log_nhdsGT_zero.eventually (eventually_lt_atBot (-(B / (2 * |a (Fin.last _)|)) - 1)))
    have hIoo : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Ioo 0 (c * π) := Ioo_mem_nhdsGT hr
    obtain ⟨s, hs, hlog⟩ := (hIoo.and hev).exists
    have h0 := hray y hy s hs
    rw [Finset.sum_eq_single (0 : Fin (J + 1)) (fun i _ hi => by rw [step1 i hi, zero_mul])
      (fun h => absurd (Finset.mem_univ _) h), hγ0, neg_zero, Real.rpow_zero, one_mul] at h0
    have hy1 : ‖y‖ = 1 := mem_sphere_zero_iff_norm.1 hy
    have hn : ‖s • y‖ = s := by rw [norm_smul, hy1, mul_one, Real.norm_of_nonneg hs.1.le]
    have hmem : s • y ∈ puncBall d (c * π) := by
      refine ⟨mem_closedBall_zero_iff.2 (by rw [hn]; exact hs.2.le), fun h0 => ?_⟩
      have : ‖s • y‖ = 0 := by rw [show s • y = 0 from h0]; simp
      rw [hn] at this; exact hs.1.ne' this
    have hg := hC0 _ hmem
    have hK := hCK s hs.1 hs.2.le
    -- `2 a_β log s = a_0 g_0 + a_β (Φ_β + 2 log s)`
    have hid : 2 * a (Fin.last _) * Real.log s = a (0 : Fin (J + 1)).castSucc * gDir e β γ 0 (s • y) +
        a (Fin.last _) * (PhiB (e 0) ℓ β c (s • y) + 2 * Real.log s) := by linarith
    have hbound : |2 * a (Fin.last _) * Real.log s| ≤ B := by
      rw [hid]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      have := mul_le_mul_of_nonneg_left hg (abs_nonneg (a (0 : Fin (J + 1)).castSucc))
      have := mul_le_mul_of_nonneg_left hK (abs_nonneg (a (Fin.last (J + 1))))
      linarith
    have hB0 : 0 ≤ B := le_trans (abs_nonneg _) hbound
    have hlog' : B / (2 * |a (Fin.last _)|) + 1 < |Real.log s| := by
      rw [abs_of_neg (a := Real.log s) (by linarith [div_nonneg hB0 (by positivity : (0:ℝ) ≤ 2 * |a (Fin.last (J + 1))|)])]
      linarith
    rw [abs_mul, abs_mul, abs_two] at hbound
    have h2 : B < 2 * |a (Fin.last _)| * |Real.log s| := by
      have hq : B = 2 * |a (Fin.last _)| * (B / (2 * |a (Fin.last _)|)) := by field_simp
      nlinarith
    linarith
  -- step 3: the remaining coefficients, from the independence of the `Φ_j`
  have step3 := H.Phi_indep (fun i => a i.castSucc) (by
    filter_upwards [h] with u hu
    rw [Fin.sum_univ_castSucc, step2, zero_mul, add_zero] at hu
    simpa only [PhiE_castSucc] using hu)
  funext i
  induction i using Fin.lastCases with
  | last => exact step2
  | cast j => exact congr_fun step3 j

/-- **`G_{e,c}` is positive definite** (conclusion (1) of Theorem 5(b)). -/
theorem gridGec_posDef (hγ0 : γ 0 = 0) : (gridGec e ℓ β γ c).PosDef := by
  classical
  have key := corrMatrix_posDef (μ := volume.restrict (closedBall (0 : Freq d) (c * π))) (PhiE e ℓ β γ c)
    (bdry (d := d) γ) (fun i j hi hj => integrableOn_PhiE_mul H hℓ i j hi hj)
    (fun a _ ha => PhiE_indep H hℓ hγ0 a ha)
  convert key using 1
  ext i j
  simp only [gridGec, Matrix.of_apply]

end GcHyp'

end Microergodic.C5b

namespace Microergodic.C5b

variable {d J : ℕ}

/-- `ℓ_0(·; β)` is continuous on the sphere (from `ℓ_0 ∈ C²(S^{d-1})`). -/
lemma AssD.ell_continuousOn {bβ eβ ℓ : ℝ → Fin (J + 1) → Freq d → ℝ} {lo hi β : ℝ} {γ : Fin (J + 1) → ℝ}
    {γR : ℝ} (A : AssD bβ eβ ℓ lo hi β γ γR) (j : Fin (J + 1)) : ContinuousOn (ℓ β j) (sphere 0 1) := by
  have h := ((A.ell_C2 β ⟨A.mem.1, A.mem.2⟩ j).continuousOn).mono
    (fun y (hy : y ∈ sphere (0 : Freq d) 1) => show y ≠ 0 from ne_zero_of_mem_unit_sphere ⟨y, hy⟩)
  refine h.congr fun y hy => ?_
  have hy1 : ‖y‖ = 1 := mem_sphere_zero_iff_norm.1 hy
  simp [dirExt, hy1]

/-- **Conclusion (1) of Theorem 5(b)**: under the hypotheses of `Thm5b`, `G_{e,c}` is positive definite. -/
theorem thm5b_posDef {D : GridDesign d J} {bβ eβ ℓ : ℝ → Fin (J + 1) → Freq d → ℝ} {f : Freq d → ℝ}
    {μ : Fin (J + 1) → ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR lo hi : ℝ}
    (M : GridModelPaper (withBasis D (bβ β)) f μ (eβ β) β γ γR) (A : AssD bβ eβ ℓ lo hi β γ γR) :
    (gridGec (eβ β) (ℓ β 0) β γ D.c).PosDef :=
  GcHyp'.gridGec_posDef M.gcHyp (A.ell_continuousOn 0) M.gamma_zero

end Microergodic.C5b
