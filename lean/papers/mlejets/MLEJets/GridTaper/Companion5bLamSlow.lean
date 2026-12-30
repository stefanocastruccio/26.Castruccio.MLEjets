import MLEJets.GridTaper.Companion5bSymmE
/-!
# Companion Theorem 5(b): slow variation of `λ^h_N` (`LamSlow`)

* `PhiB_bound_eps`: `|Φ_β(u)| ≤ C_a|u|^{-a}` on `{0 < |u| ≤ cπ}` for every `a > 0` (log growth);
* `profB_bound_eps`, **`profB_conical`**: the profile `F_β` varies slowly on cones near `0`:
  `|F_β(v) - F_β(w)| ≤ ε|v|^{-d/4}` for `|v - w| ≤ δ|v|`, `0 < |v| ≤ 1` (small `|v|`: `|F_β| = O(|v|^{-d/8})`;
  `|v| ≥ τ`: uniform continuity on a compact annulus);
* **`lamSlow_of`**: `LamSlow` from the hypotheses of `Thm5b'` (`lamErr_eta` and `profB_conical`);
* **`thm5b'_of_HB_HS`**: `Thm5b'` from HB and HS only.
-/

open MeasureTheory ProbabilityTheory Filter GaussianLean Metric Matrix AsymptoticStats
open scoped Real Topology NNReal

noncomputable section

namespace Microergodic.C5b

variable {d J : ℕ}

namespace GcHyp'

variable {e : Fin (J + 1) → Freq d → ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ} {c : ℝ} (H : GcHyp e β γ c)
  {ℓ : Freq d → ℝ} (hℓ : ContinuousOn ℓ (sphere 0 1))
include H hℓ

/-- `|Φ_β(u)| ≤ C|u|^{-a}` on `{0 < |u| ≤ cπ}`, for every `a > 0`. -/
theorem PhiB_bound_eps {ε : ℝ} (hε : 0 < ε) : ∃ C ≥ 0, ∀ u ∈ puncBall d (c * π),
    |PhiB (e 0) ℓ β c u| ≤ C * ‖u‖ ^ (-ε) := by
  obtain ⟨CL, hCL⟩ := GcHyp'.Lc_bdd H hℓ
  have hr := H.r_pos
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

end GcHyp'

variable {D : GridDesign d J} {bβ eβ ℓ : ℝ → Fin (J + 1) → Freq d → ℝ} {f : Freq d → ℝ}
  {μ : Fin (J + 1) → ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR lo hi : ℝ}

/-- `|F_β(v)| ≤ A_a|v|^{-a}` on `{0 < |v| ≤ 2}`, for every `a > 0`. -/
lemma profB_bound_eps (Mo : GridModelPaper (withBasis D (bβ β)) f μ (eβ β) β γ γR)
    (A : AssD bβ eβ ℓ lo hi β γ γR) {a : ℝ} (ha : 0 < a) : ∃ Aa ≥ 0,
      ∀ v ∈ closedBall (0 : Freq d) 2 \ {0}, |profB D eβ ℓ μ β v| ≤ Aa * ‖v‖ ^ (-a) := by
  have H : GcHyp (eβ β) β γ D.c := Mo.gcHyp
  have hℓ := A.ell_continuousOn 0
  have hr := H.r_pos
  obtain ⟨CΦ, hCΦ0, hΦ⟩ := GcHyp'.PhiB_bound_eps H hℓ ha
  obtain ⟨-, hb⟩ := profS_props hr hCΦ0 ha.le (GcHyp'.continuousOn_PhiB H hℓ) hΦ
  refine ⟨|μ 0| * (CΦ * (D.c * π) ^ (-a) * 2 ^ a), by positivity, fun v hv => ?_⟩
  rw [profB, abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hb v hv) (abs_nonneg _)

set_option maxHeartbeats 1000000 in
/-- **Conical slow variation of the profile `F_β`**: `|F_β(v) - F_β(w)| ≤ ε|v|^{-d/4}` for `|v - w| ≤ δ|v|`,
`0 < |v| ≤ 1`. -/
theorem profB_conical (Mo : GridModelPaper (withBasis D (bβ β)) f μ (eβ β) β γ γR)
    (A : AssD bβ eβ ℓ lo hi β γ γR) {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, δ ≤ 1 / 2 ∧
      ∀ v w : Freq d, v ≠ 0 → ‖v‖ ≤ 1 → ‖v - w‖ ≤ δ * ‖v‖ →
        |profB D eβ ℓ μ β v - profB D eβ ℓ μ β w| ≤ ε * ‖v‖ ^ (-((d : ℝ) / 4)) := by
  have hdN := Mo.d_pos
  have hd : (0 : ℝ) < d := by exact_mod_cast hdN
  set a : ℝ := (d : ℝ) / 8
  have ha : 0 < a := by positivity
  obtain ⟨Aa, hAa0, hAa⟩ := profB_bound_eps Mo A ha
  obtain ⟨-, -, hFc, -, -⟩ := profB_props Mo A
  -- the small radius `τ`
  set K0 : ℝ := Aa * (1 + 2 ^ a)
  have hK0 : 0 ≤ K0 := by positivity
  set τ : ℝ := min 1 ((ε / (K0 + 1)) ^ a⁻¹)
  have hεK : 0 < ε / (K0 + 1) := by positivity
  have hτ : 0 < τ := lt_min one_pos (Real.rpow_pos_of_pos hεK _)
  have hτ1 : τ ≤ 1 := min_le_left _ _
  have hτε : K0 * τ ^ a ≤ ε := by
    have h1 : τ ^ a ≤ ε / (K0 + 1) := by
      calc τ ^ a ≤ ((ε / (K0 + 1)) ^ a⁻¹) ^ a :=
            Real.rpow_le_rpow hτ.le (min_le_right _ _) ha.le
        _ = ε / (K0 + 1) := Real.rpow_inv_rpow hεK.le ha.ne'
    calc K0 * τ ^ a ≤ K0 * (ε / (K0 + 1)) := mul_le_mul_of_nonneg_left h1 hK0
      _ ≤ (K0 + 1) * (ε / (K0 + 1)) := mul_le_mul_of_nonneg_right (by linarith) hεK.le
      _ = ε := by field_simp
  -- uniform continuity on the annulus `τ/2 ≤ |u| ≤ 2`
  set S : Set (Freq d) := closedBall 0 2 \ ball 0 (τ / 2)
  have hSc : IsCompact S := (isCompact_closedBall _ _).diff isOpen_ball
  have hSsub : S ⊆ closedBall (0 : Freq d) 2 \ {0} := fun u hu => by
    refine ⟨hu.1, fun h0 => hu.2 ?_⟩
    simp only [Set.mem_singleton_iff] at h0
    rw [h0]; exact mem_ball_self (by positivity)
  obtain ⟨δ1, hδ1, hu⟩ := Metric.uniformContinuousOn_iff.1
    (hSc.uniformContinuousOn_of_continuous (hFc.mono hSsub)) ε hε
  refine ⟨min (1 / 2) (δ1 / 2), lt_min (by norm_num) (by positivity), min_le_left _ _, fun v w hv0 hv1 hvw => ?_⟩
  have hv : 0 < ‖v‖ := norm_pos_iff.2 hv0
  set δ := min (1 / 2) (δ1 / 2)
  have hδ : δ ≤ 1 / 2 := min_le_left _ _
  have hδ' : δ ≤ δ1 / 2 := min_le_right _ _
  have hvw' : ‖v - w‖ ≤ ‖v‖ / 2 := hvw.trans (by nlinarith)
  have hw : ‖v‖ / 2 ≤ ‖w‖ := by
    have := norm_sub_norm_le v w
    linarith
  have hw2 : ‖w‖ ≤ 2 := by
    have := norm_le_insert' w v
    have h' : ‖w - v‖ = ‖v - w‖ := norm_sub_rev _ _
    have := norm_sub_norm_le w v
    linarith
  have hw0 : w ≠ 0 := fun h => by rw [h, norm_zero] at hw; linarith
  have hd4 : (1 : ℝ) ≤ ‖v‖ ^ (-((d : ℝ) / 4)) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hv hv1 (by linarith)
  by_cases hsm : ‖v‖ ≤ τ
  · have hFv := hAa v ⟨mem_closedBall_zero_iff.2 (by linarith), by simpa using hv0⟩
    have hFw := hAa w ⟨mem_closedBall_zero_iff.2 hw2, by simpa using hw0⟩
    have hwv : ‖w‖ ^ (-a) ≤ ‖v‖ ^ (-a) * 2 ^ a := by
      calc ‖w‖ ^ (-a) ≤ (‖v‖ / 2) ^ (-a) := Real.rpow_le_rpow_of_nonpos (by positivity) hw (by linarith)
        _ = ‖v‖ ^ (-a) * 2 ^ a := by
            rw [Real.div_rpow hv.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul]
    have hsplit : ‖v‖ ^ (-a) = ‖v‖ ^ a * ‖v‖ ^ (-((d : ℝ) / 4)) := by
      rw [← Real.rpow_add hv]; congr 1; simp only [a]; ring
    have hva : ‖v‖ ^ a ≤ τ ^ a := Real.rpow_le_rpow hv.le hsm ha.le
    have hpos : 0 ≤ ‖v‖ ^ (-((d : ℝ) / 4)) := by positivity
    calc |profB D eβ ℓ μ β v - profB D eβ ℓ μ β w| ≤ |profB D eβ ℓ μ β v| + |profB D eβ ℓ μ β w| := abs_sub _ _
      _ ≤ Aa * ‖v‖ ^ (-a) + Aa * (‖v‖ ^ (-a) * 2 ^ a) :=
          add_le_add hFv (hFw.trans (mul_le_mul_of_nonneg_left hwv hAa0))
      _ = K0 * ‖v‖ ^ a * ‖v‖ ^ (-((d : ℝ) / 4)) := by rw [hsplit]; simp only [K0]; ring
      _ ≤ K0 * τ ^ a * ‖v‖ ^ (-((d : ℝ) / 4)) := by gcongr
      _ ≤ ε * ‖v‖ ^ (-((d : ℝ) / 4)) := mul_le_mul_of_nonneg_right hτε hpos
  · push Not at hsm
    have hvS : v ∈ S := ⟨mem_closedBall_zero_iff.2 (by linarith), by
      rw [mem_ball_zero_iff]; push Not; linarith⟩
    have hwS : w ∈ S := ⟨mem_closedBall_zero_iff.2 hw2, by
      rw [mem_ball_zero_iff]; push Not; linarith⟩
    have hdist : dist v w < δ1 := by
      rw [dist_eq_norm]
      calc ‖v - w‖ ≤ δ * ‖v‖ := hvw
        _ ≤ δ1 / 2 * 1 := mul_le_mul hδ' hv1 hv.le (by positivity)
        _ < δ1 := by linarith
    have := hu v hvS w hwS hdist
    rw [Real.dist_eq] at this
    nlinarith

set_option maxHeartbeats 1000000 in
/-- `λ^h_N(m) = F_β(m/R_N) + O(|η_m| (R_N/|m|)^{d/4})`, `η → 0` along the cofinite filter. -/
theorem lam_split (R : RegC2 bβ eβ f lo hi)
    (Mo : GridModelPaper (withBasis D (bβ β)) f μ (eβ β) β γ γR) (A : AssD bβ eβ ℓ lo hi β γ γR) :
    ∃ η : (Fin d → ℤ) → ℝ, Tendsto η cofinite (𝓝 0) ∧ ∀ᶠ N in atTop, ∀ m ∈ D.K N,
      |aE D bβ N μ β m (Fin.last _) - profB D eβ ℓ μ β ((D.c * π / D.h N)⁻¹ • freqPt D.L m)| ≤
        |η m| * (‖freqPt D.L m‖ ^ (-((d : ℝ) / 4)) * (D.c * π / D.h N) ^ ((d : ℝ) / 4)) := by
  obtain ⟨η, hη, hev⟩ := lamErr_eta R Mo A
  have hh : ∀ N, 0 < D.h N := Mo.design.h_pos
  have hc : 0 < D.c := Mo.design.c_pos
  refine ⟨η, hη, ?_⟩
  filter_upwards [hev] with N hN m hm
  set Rn := D.c * π / D.h N with hRn
  have hR : 0 < Rn := div_pos (mul_pos hc Real.pi_pos) (hh N)
  have hKe : D.K N = GaussianLean.freqSet d D.L D.K₀ Rn := Mo.K_eq N
  have h1 := hN m (hKe ▸ hm)
  have e0 : Rn⁻¹ ^ (0 : ℝ) = 1 := Real.rpow_zero _
  have e1 : Rn⁻¹ ^ ((0 : ℝ) - (d : ℝ) / 4) = Rn ^ ((d : ℝ) / 4) := by
    rw [zero_sub, Real.inv_rpow hR.le, ← Real.rpow_neg hR.le, neg_neg]
  rw [e0, one_mul, e1, mul_assoc] at h1
  exact h1

set_option maxHeartbeats 2000000 in
/-- **`LamSlow` from the hypotheses of `Thm5b'`.** -/
theorem lamSlow_of (R : RegC2 bβ eβ f lo hi)
    (Mo : GridModelPaper (withBasis D (bβ β)) f μ (eβ β) β γ γR) (A : AssD bβ eβ ℓ lo hi β γ γR) :
    LamSlow D bβ μ β := by
  classical
  intro ε hε r
  have hdN := Mo.d_pos
  have hd : (0 : ℝ) < d := by exact_mod_cast hdN
  have hh : ∀ N, 0 < D.h N := Mo.design.h_pos
  have hc : 0 < D.c := Mo.design.c_pos
  set ε3 := ε / 3
  have hε3 : 0 < ε3 := by positivity
  set c4 : ℝ := 2 ^ ((d : ℝ) / 4)
  have hc4 : 1 ≤ c4 := Real.one_le_rpow (by norm_num) (by positivity)
  obtain ⟨δ, hδ, hδ2, hF⟩ := profB_conical Mo A hε3
  obtain ⟨η, hη, hev⟩ := lam_split R Mo A
  have hfin : {m : Fin d → ℤ | ¬ (|η m| ≤ ε3 / c4)}.Finite := by
    have h' : ∀ᶠ m in cofinite, |η m| ≤ ε3 / c4 :=
      (hη.eventually (Metric.closedBall_mem_nhds (0 : ℝ) (by positivity : (0 : ℝ) < ε3 / c4))).mono
        fun m hm => by simpa [Real.dist_eq] using hm
    exact Filter.eventually_cofinite.1 h'
  set ρ0 : ℝ := ∑ m ∈ hfin.toFinset, ‖freqPt D.L m‖ + 1
  have hρ0 : ∀ m : Fin d → ℤ, ρ0 ≤ ‖freqPt D.L m‖ → |η m| ≤ ε3 / c4 := by
    intro m hm
    by_contra hneg
    have hmem : m ∈ hfin.toFinset := by simpa using hneg
    have := Finset.single_le_sum (f := fun m => ‖freqPt D.L m‖) (fun _ _ => norm_nonneg _) hmem
    simp only [ρ0] at hm
    linarith
  set r' := max r 0
  have hr' : 0 ≤ r' := le_max_right _ _
  refine ⟨ρ0 + 2 * r' + r' / δ + 1, ?_⟩
  filter_upwards [hev] with N hN k hk l hl hkρ hlk
  set Rn := D.c * π / D.h N with hRn
  have hR : 0 < Rn := div_pos (mul_pos hc Real.pi_pos) (hh N)
  have hk0 : 0 < ‖freqPt D.L k‖ := Mo.norm_freq_pos hk
  have hkR : ‖freqPt D.L k‖ ≤ Rn := Mo.norm_freq_le hk
  have hrδ : 0 ≤ r' / δ := div_nonneg hr' hδ.le
  have hρ0pos : 0 ≤ ∑ m ∈ hfin.toFinset, ‖freqPt D.L m‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hlk' : ‖freqPt D.L k - freqPt D.L l‖ ≤ r' := by
    have e : freqPt D.L l - freqPt D.L k = freqPt D.L (l - k) := latticePt_sub _ _ _
    rw [norm_sub_rev, e]; exact hlk.trans (le_max_left _ _)
  have hl2 : ‖freqPt D.L k‖ / 2 ≤ ‖freqPt D.L l‖ := by
    have := norm_sub_norm_le (freqPt D.L k) (freqPt D.L l)
    linarith
  have hlρ : ρ0 ≤ ‖freqPt D.L l‖ := by
    have := norm_sub_norm_le (freqPt D.L k) (freqPt D.L l)
    linarith
  have hl0 : 0 < ‖freqPt D.L l‖ := by linarith
  -- the scaled points
  set v := Rn⁻¹ • freqPt D.L k
  set w := Rn⁻¹ • freqPt D.L l
  have hnv : ‖v‖ = ‖freqPt D.L k‖ / Rn := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hR.le), inv_mul_eq_div]
  have hv0 : v ≠ 0 := fun h => by
    have : ‖v‖ = 0 := by rw [h, norm_zero]
    rw [hnv] at this; exact (div_pos hk0 hR).ne' this
  have hv1 : ‖v‖ ≤ 1 := by rw [hnv, div_le_one hR]; exact hkR
  have hvw : ‖v - w‖ ≤ δ * ‖v‖ := by
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hR.le), hnv, inv_mul_eq_div,
      mul_div_assoc']
    refine div_le_div_of_nonneg_right ?_ hR.le
    have : r' ≤ δ * ‖freqPt D.L k‖ := by
      have h1 : r' / δ ≤ ‖freqPt D.L k‖ := by linarith
      rwa [div_le_iff₀ hδ, mul_comm] at h1
    linarith
  set x := ‖freqPt D.L k‖ ^ (-((d : ℝ) / 4)) * Rn ^ ((d : ℝ) / 4) with hx
  have hx0 : 0 ≤ x := by positivity
  have hvx : ‖v‖ ^ (-((d : ℝ) / 4)) = x := by
    rw [hnv, Real.div_rpow hk0.le hR.le, Real.rpow_neg hR.le, div_inv_eq_mul]
  have hFvw := hF v w hv0 hv1 hvw
  rw [hvx] at hFvw
  -- the remainders
  have hek := hN k hk
  have hel := hN l hl
  have hηk := hρ0 k (by linarith)
  have hηl := hρ0 l hlρ
  have hxl : ‖freqPt D.L l‖ ^ (-((d : ℝ) / 4)) * Rn ^ ((d : ℝ) / 4) ≤ c4 * x := by
    have h1 : ‖freqPt D.L l‖ ^ (-((d : ℝ) / 4)) ≤ (‖freqPt D.L k‖ / 2) ^ (-((d : ℝ) / 4)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hl2 (by linarith)
    have e : (‖freqPt D.L k‖ / 2) ^ (-((d : ℝ) / 4)) = c4 * ‖freqPt D.L k‖ ^ (-((d : ℝ) / 4)) := by
      rw [Real.div_rpow hk0.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul,
        mul_comm]
    rw [hx, ← mul_assoc, ← e]
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  have hεc : ε3 / c4 * c4 = ε3 := div_mul_cancel₀ _ (by linarith)
  have hk' : |aE D bβ N μ β k (Fin.last _) - profB D eβ ℓ μ β v| ≤ ε3 * x := by
    refine hek.trans ?_
    rw [← hx]
    calc |η k| * x ≤ ε3 / c4 * x := mul_le_mul_of_nonneg_right hηk hx0
      _ ≤ ε3 * x := mul_le_mul_of_nonneg_right (div_le_self hε3.le hc4) hx0
  have hl' : |aE D bβ N μ β l (Fin.last _) - profB D eβ ℓ μ β w| ≤ ε3 * x := by
    refine hel.trans ?_
    calc |η l| * (‖freqPt D.L l‖ ^ (-((d : ℝ) / 4)) * Rn ^ ((d : ℝ) / 4)) ≤ ε3 / c4 * (c4 * x) :=
          mul_le_mul hηl hxl (by positivity) (by positivity)
      _ = ε3 * x := by rw [← mul_assoc, hεc]
  have habs : |aE D bβ N μ β k (Fin.last _) - aE D bβ N μ β l (Fin.last _)| ≤ ε * x := by
    have e : aE D bβ N μ β k (Fin.last _) - aE D bβ N μ β l (Fin.last _) =
        (aE D bβ N μ β k (Fin.last _) - profB D eβ ℓ μ β v) + (profB D eβ ℓ μ β v - profB D eβ ℓ μ β w) -
          (aE D bβ N μ β l (Fin.last _) - profB D eβ ℓ μ β w) := by ring
    rw [e]
    have e3 : ε3 * x + ε3 * x + ε3 * x = ε * x := by simp only [ε3]; ring
    have h1 := abs_le.1 hk'
    have h2 := abs_le.1 hl'
    have h3 := abs_le.1 hFvw
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
  have hsq : x ^ 2 = ‖freqPt D.L k‖ ^ (-(2 * ((d : ℝ) / 4))) * Rn ^ ((d : ℝ) / 2) := by
    rw [hx, mul_pow, ← Real.rpow_natCast, ← Real.rpow_natCast (Rn ^ ((d : ℝ) / 4)),
      ← Real.rpow_mul hk0.le, ← Real.rpow_mul hR.le]
    congr 2 <;> push_cast <;> ring
  calc (aE D bβ N μ β k (Fin.last _) - aE D bβ N μ β l (Fin.last _)) ^ 2
      = |aE D bβ N μ β k (Fin.last _) - aE D bβ N μ β l (Fin.last _)| ^ 2 := (sq_abs _).symm
    _ ≤ (ε * x) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
    _ = ε ^ 2 * (‖freqPt D.L k‖ ^ (-(2 * ((d : ℝ) / 4))) * (D.c * π / D.h N) ^ ((d : ℝ) / 2)) := by
        rw [mul_pow, hsq]

/-- `LamStep2'` (the three remaining Step-2 limits for `u^e_t`) from the hypotheses of `Thm5b'`. -/
theorem lamStep2'_of (R : RegC2 bβ eβ f lo hi)
    (Mo : GridModelPaper (withBasis D (bβ β)) f μ (eβ β) β γ γR) (A : AssD bβ eβ ℓ lo hi β γ γR) :
    LamStep2' D bβ μ β f :=
  LamSymm'.toStep2' R Mo A ⟨step2_symmE R Mo A (lamSlow_of R Mo A)⟩

/-- **`Thm5b'` from HB (measurability of `β' ↦ B^h_j(k;β')`) and HS (the random Gram/score limits of steps
(b)–(d)) only**: all deterministic inputs on `λ^h_N` are proved. -/
theorem thm5b'_of_HB_HS
    (HB : ∀ N j m, Measurable fun β' => Bh D bβ N β' j m)
    (HS : RegC2 bβ eβ f lo hi → GridModelPaper (withBasis D (bβ β)) f μ (eβ β) β γ γR →
      AssD bβ eβ ℓ lo hi β γ γR →
      ∀ (Ω : ℕ → Type) (mΩ : ∀ N, MeasurableSpace (Ω N)) (P : (N : ℕ) → Measure (Ω N))
        [∀ N, IsProbabilityMeasure (P N)]
        (ξ : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin (D.n N))),
        (∀ N, HasLaw (ξ N) (multivariateGaussian 0 (D.S f N)) (P N)) →
        ∀ βt : (N : ℕ) → (Fin (D.n N) → ℝ) → ℝ, (∀ N, Measurable (βt N)) →
        IsLittleOP P atTop (fun N ω => βt N (ξ N ω).ofLp - β) (pilotRateH D) →
        TendstoInProb P atTop (fun N ω => toPi (HcT D bβ μ β N (βt N (ξ N ω).ofLp) (ξ N ω).ofLp))
          (toPi (gridGec (eβ β) (ℓ β 0) β γ D.c)) ∧
        IsLittleOP P atTop (fun N ω => scT D bβ μ β N (βt N (ξ N ω).ofLp) (ξ N ω).ofLp -
          sE D bβ μ β N (ξ N ω).ofLp) 1) :
    Thm5b' D bβ eβ ℓ f μ β γ γR lo hi :=
  thm5b'_of_lamSlow (fun R Mo A => lamSlow_of R Mo A) HB HS

end Microergodic.C5b
