import MLEJets.Bridge.GridInfoEquicont50h
import MLEJets.Bridge.L2ResPoint

/-!
# `InfoEquicontOn` from the (E), (F4), (N) hypotheses of an `L²` representation

Refines `infoEquicontOn_of_rep` (`GridInfoEquicont50h`): the (F1), HS and Lipschitz inputs are derived from the
standard hypotheses of the `L²` route on `{‖u‖ ≤ T} × H` (`H` convex):

* `L2Rep.norm_Lη_sub_le_at`, `L2Rep.abs_mixed_sub_le_at`, **`L2Rep.abs_dr_sub_eta_le`**: from the mixed bound of (N)
  (`HNmixOn`), `|∂_{u_a}r_{u,η}(x) - ∂_{u_a}r_{u,η'}(x)| ≤ (∑_b M_b(x)) w(ρ(x)) ‖η - η'‖` (pointwise mean-value
  arguments, at a general base point `u`).
* **`infoEquicontOn_of_repN`**: `M.InfoEquicontOn H` from `P3InfoMatches`, `WhitensCov`, measurable bounded symbols
  with `1 + r ≥ c > 0`, `Reg`, (F4), (E) on `{‖u‖ ≤ T} × H`, (N) first order (`HN1on`) and mixed (`HNmixOn`) on
  `{‖u‖ ≤ T} × H` with a weight `0 ≤ w ≤ 1`.

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Set Matrix GaussianLean GaussianLean.L2Compression GaussianLean.Skeleton
open AsymptoticStats MLEJets.DeriveRes
open scoped Matrix.Norms.L2Operator

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace L2Rep

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {m : ℕ → ℕ} {X : Type*}
  [MeasurableSpace X] {R : L2Rep q N m X}

/-- Mean value in `u` for the `η`-derivative field, base point `u₀`. -/
lemma norm_Lη_sub_le_at {w : ℝ → ℝ} {Lη : ℕ → (Fin q → ℝ) → N → X → N →L[ℝ] ℝ} {U : Set (Fin q → ℝ)}
    (hU : Convex ℝ U) {n : ℕ} {η : N} {x : X}
    (hmix : ∀ v ∈ U, ∃ Lm : (Fin q → ℝ) →L[ℝ] N →L[ℝ] ℝ,
      HasFDerivWithinAt (fun v => Lη n v η x) Lm U v ∧ ∀ a, ‖Lm (Pi.single a 1)‖ ≤ R.M n a x * w (R.ρ n x))
    {u u₀ : Fin q → ℝ} (hu : u ∈ U) (h0 : u₀ ∈ U) :
    ‖Lη n u η x - Lη n u₀ η x‖ ≤ ‖u - u₀‖ * ((∑ a, R.M n a x) * w (R.ρ n x)) := by
  classical
  choose Lm hLm using hmix
  have h := hU.norm_image_sub_le_of_norm_hasFDerivWithin_le (f := fun v => Lη n v η x)
    (f' := fun v => if hv : v ∈ U then Lm v hv else 0) (C := (∑ a, R.M n a x) * w (R.ρ n x))
    (fun v hv => by simpa [hv] using (hLm v hv).1)
    (fun v hv => by
      simp only [hv, dite_true]
      refine (opNorm_le_sum_single _).trans ?_
      rw [Finset.sum_mul]; exact Finset.sum_le_sum fun a _ => (hLm v hv).2 a) h0 hu
  simpa [mul_comm] using h

/-- The mixed second difference, base point `u₀`. -/
lemma abs_mixed_sub_le_at {w : ℝ → ℝ} {Lη : ℕ → (Fin q → ℝ) → N → X → N →L[ℝ] ℝ} {U : Set (Fin q → ℝ)}
    {H : Set N} (hU : Convex ℝ U) (hH : Convex ℝ H) {n : ℕ} {x : X}
    (hmix : ∀ v ∈ U, ∀ e ∈ H, HasFDerivWithinAt (fun e => R.r n v e x) (Lη n v e x) H e ∧
      ∃ Lm : (Fin q → ℝ) →L[ℝ] N →L[ℝ] ℝ, HasFDerivWithinAt (fun v => Lη n v e x) Lm U v ∧
        ∀ a, ‖Lm (Pi.single a 1)‖ ≤ R.M n a x * w (R.ρ n x))
    {u u₀ : Fin q → ℝ} (hu : u ∈ U) (h0 : u₀ ∈ U) {η η' : N} (hη : η ∈ H) (hη' : η' ∈ H) :
    |R.r n u η x - R.r n u η' x - R.r n u₀ η x + R.r n u₀ η' x| ≤
      ‖u - u₀‖ * ((∑ a, R.M n a x) * w (R.ρ n x)) * ‖η - η'‖ := by
  have h := hH.norm_image_sub_le_of_norm_hasFDerivWithin_le (f := fun e => R.r n u e x - R.r n u₀ e x)
    (f' := fun e => Lη n u e x - Lη n u₀ e x) (C := ‖u - u₀‖ * ((∑ a, R.M n a x) * w (R.ρ n x)))
    (fun e he => ((hmix u hu e he).1).sub ((hmix u₀ h0 e he).1))
    (fun e he => norm_Lη_sub_le_at hU (fun v hv => (hmix v hv e he).2) hu h0) hη' hη
  rw [Real.norm_eq_abs] at h
  calc _ = |R.r n u η x - R.r n u₀ η x - (R.r n u η' x - R.r n u₀ η' x)| := by ring_nf
    _ ≤ _ := h

/-- **The `η`-increment of `∂_{u_a}r`** from the mixed bound of (N): `|∂ₐr_{u,η} - ∂ₐr_{u,η'}| ≤ (∑M)w‖η-η'‖`. -/
lemma abs_dr_sub_eta_le {w : ℝ → ℝ} {Lη : ℕ → (Fin q → ℝ) → N → X → N →L[ℝ] ℝ} {U : Set (Fin q → ℝ)}
    {H : Set N} (hU : Convex ℝ U) {u : Fin q → ℝ} (hUu : U ∈ 𝓝 u) (hH : Convex ℝ H) {n : ℕ} {x : X}
    (hmix : ∀ v ∈ U, ∀ e ∈ H, HasFDerivWithinAt (fun e => R.r n v e x) (Lη n v e x) H e ∧
      ∃ Lm : (Fin q → ℝ) →L[ℝ] N →L[ℝ] ℝ, HasFDerivWithinAt (fun v => Lη n v e x) Lm U v ∧
        ∀ a, ‖Lm (Pi.single a 1)‖ ≤ R.M n a x * w (R.ρ n x))
    {η η' : N} (hη : η ∈ H) (hη' : η' ∈ H) (hE : R.Ept n u η) (hE' : R.Ept n u η')
    (hM : ∀ a, 0 ≤ R.M n a x) (hw : 0 ≤ w (R.ρ n x)) (a : Fin q) :
    |R.dr n a u η x - R.dr n a u η' x| ≤ (∑ b, R.M n b x) * w (R.ρ n x) * ‖η - η'‖ := by
  have hu : u ∈ U := mem_of_mem_nhds hUu
  have hG : HasFDerivAt (fun v => R.r n v η x - R.r n v η' x) (R.Dr n u η x - R.Dr n u η' x) u :=
    (hE x).1.sub (hE' x).1
  have hC : 0 ≤ (∑ b, R.M n b x) * w (R.ρ n x) * ‖η - η'‖ :=
    mul_nonneg (mul_nonneg (Finset.sum_nonneg fun b _ => hM b) hw) (norm_nonneg _)
  have hlip := hG.le_of_lip' hC (by
    filter_upwards [hUu] with v hv
    have := abs_mixed_sub_le_at hU hH hmix hv hu hη hη'
    rw [Real.norm_eq_abs]
    calc |R.r n v η x - R.r n v η' x - (R.r n u η x - R.r n u η' x)|
        = |R.r n v η x - R.r n v η' x - R.r n u η x + R.r n u η' x| := by ring_nf
      _ ≤ _ := this
      _ = _ := by ring)
  have h1 := (R.Dr n u η x - R.Dr n u η' x).le_of_opNorm_le hlip (Pi.single a 1)
  have hn1 : ‖(Pi.single a (1 : ℝ) : Fin q → ℝ)‖ ≤ 1 :=
    (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by
      by_cases h : i = a <;> simp [h]
  rw [Real.norm_eq_abs] at h1
  change |R.Dr n u η x (Pi.single a 1) - R.Dr n u η' x (Pi.single a 1)| ≤ _ at h1
  simp only [L2Rep.dr]
  exact h1.trans (mul_le_of_le_one_right hC hn1)

end L2Rep

variable {q r : ℕ} {X : Type*} [MeasurableSpace X]

/-- **`InfoEquicontOn` from the standard hypotheses of the `L²` route on `{‖u‖ ≤ T} × H`.** -/
theorem infoEquicontOn_of_repN {M : P3Model q r} {C : CovData M.N q (P3Vec r)} (hIM : P3InfoMatches M C)
    {R : L2Rep q (P3Vec r) M.N X} {V : ∀ n, Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ} (hW : R.WhitensCov C.Sig V)
    {H : Set (P3Vec r)} (hH : Convex ℝ H)
    (hrm : ∀ n v η, AEStronglyMeasurable (R.r n v η) (R.ν n))
    (hbdd : ∃ B, ∀ n u η x, |R.r n u η x| ≤ B)
    (hrange : ∃ c > 0, ∀ n u η x, c ≤ 1 + R.r n u η x)
    (hR : R.Reg) (hF4 : R.HF4)
    (hE : ∀ T : ℝ, R.HE (fun _ => Metric.closedBall 0 T) H)
    {w : ℝ → ℝ} (hw0 : ∀ t, 0 ≤ w t) (hw1 : ∀ t, w t ≤ 1)
    (hN1 : ∀ T : ℝ, R.HN1on w (fun _ => Metric.closedBall 0 T) H)
    {Lη : ℕ → (Fin q → ℝ) → P3Vec r → X → P3Vec r →L[ℝ] ℝ}
    (hmix : ∀ T : ℝ, R.HNmixOn w (fun _ => Metric.closedBall 0 T) H Lη) :
    M.InfoEquicontOn H := by
  obtain ⟨Bb, hBb⟩ := hbdd
  obtain ⟨c, hc, hcr⟩ := hrange
  obtain ⟨C4, hC4⟩ := hF4.2.1
  have hM0 := hF4.1
  have hball : ∀ T : ℝ, ∀ u : Fin q → ℝ, ‖u‖ ≤ T → Metric.ball u 1 ⊆ Metric.closedBall 0 (T + 1) :=
    fun T u hu v hv => by
      rw [Metric.mem_closedBall, dist_zero_right]
      rw [Metric.mem_ball, dist_eq_norm] at hv
      have := norm_le_norm_add_norm_sub' v u
      linarith
  have hnhds : ∀ T : ℝ, ∀ u : Fin q → ℝ, ‖u‖ ≤ T → Metric.closedBall (0 : Fin q → ℝ) (T + 1) ∈ 𝓝 u :=
    fun T u hu => Filter.mem_of_superset (Metric.ball_mem_nhds u one_pos) (hball T u hu)
  have hmemT : ∀ T : ℝ, ∀ u : Fin q → ℝ, ‖u‖ ≤ T → u ∈ Metric.closedBall (0 : Fin q → ℝ) (T + 1) :=
    fun T u hu => hball T u hu (Metric.mem_ball_self one_pos)
  have hbs : ∀ n u η, BddSymb (R.ν n) (R.r n u η) Bb := fun n u η =>
    ⟨hrm n u η, ae_of_all _ fun x => hBb n u η x⟩
  -- the envelope data, eventually
  have hEnv : ∀ᶠ n in atTop, ∃ B : Fin q → ℝ, (∀ a x, R.M n a x ≤ B a) ∧
      ∀ a, Integrable (fun x => R.M n a x ^ 2 * chrW (R.φ n) x) (R.ν n) := by
    filter_upwards [hR.2.2] with n hn
    exact ⟨fun a => (hn a).1.choose, fun a x => (hn a).1.choose_spec x, fun a => (hn a).2.1⟩
  -- `∂ₐr` is a bounded measurable symbol at points of (E)
  have hdrB : ∀ n u η (B : Fin q → ℝ), (∀ a x, R.M n a x ≤ B a) → R.Ept n u η → ∀ a,
      BddSymb (R.ν n) (R.dr n a u η) (B a) := fun n u η B hB hEp a =>
    ⟨L2Rep.aesm_Dr_applyη (hrm n · η) hEp _, ae_of_all _ fun x => ((hEp x).2.2.1 a).trans (hB a x)⟩
  refine infoEquicontOn_of_rep hIM hW (fun T => ?_) (fun T => ?_) (fun T => ?_) (fun T => ?_)
  · -- local data
    filter_upwards [hE (T + 1), hEnv] with n hEn hen u hu η hη
    obtain ⟨B, hB, -⟩ := hen
    exact ⟨fun v => hrm n v η, ⟨Bb, hbs n u η⟩, fun v hv => hEn v (hball T u hu hv) η hη, B, hB⟩
  · -- (F1)
    refine ⟨c, hc, Eventually.of_forall fun n u hu η hη i => ?_⟩
    exact (R.eigen_of_range (hbs n u η) (C := 1 + Bb) (ae_of_all _ fun x =>
      ⟨hcr n u η x, by linarith [le_abs_self (R.r n u η x), hBb n u η x]⟩) i).1
  · -- HS bound
    refine ⟨Real.sqrt C4, ?_⟩
    filter_upwards [hE T, hEnv, hC4] with n hEn hen hCn u hu η hη a
    obtain ⟨B, hB, hint⟩ := hen
    have hEp := hEn u (Metric.mem_closedBall.2 (by simpa using hu)) η hη
    refine Real.sqrt_le_sqrt ((L2Rep.hs2_l2Mat_le (R := R) (hdrB n u η B hB hEp a)).trans
      ((integral_mono_of_nonneg (ae_of_all _ fun x => mul_nonneg (sq_nonneg _) (chrW_nonneg _ x)) (hint a)
        (ae_of_all _ fun x => ?_)).trans (hCn a)))
    have : R.dr n a u η x ^ 2 ≤ R.M n a x ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ((hEp x).2.2.1 a) 2
    exact mul_le_mul_of_nonneg_right this (chrW_nonneg _ x)
  · -- Lipschitz bounds
    obtain ⟨Cn, hCn⟩ := hN1 T
    refine ⟨max |Cn| (q * Real.sqrt (max C4 0)), ?_⟩
    filter_upwards [hCn, hE T, hEnv, hC4, hmix (T + 1)] with n hNn hEn hen hCn4 hmn u hu η hη η' hη'
    obtain ⟨B, hB, hint⟩ := hen
    have hu' : u ∈ Metric.closedBall (0 : Fin q → ℝ) T := Metric.mem_closedBall.2 (by simpa using hu)
    have hne := norm_nonneg (η - η')
    constructor
    · -- `E`
      have hd : ∀ x, |R.r n u η x - R.r n u η' x| ≤ |Cn| * ‖η - η'‖ := fun x => by
        obtain ⟨L, hL⟩ := hNn u hu' x
        have := GaussianLean.R1.mvt_nuis (fun e => R.r n u e x) L H hH (fun e he => (hL e he).1)
          (|Cn|) (fun e he => (hL e he).2.trans (by
            have := hw0 (R.ρ n x); have := hw1 (R.ρ n x)
            calc Cn * w (R.ρ n x) ≤ |Cn| * w (R.ρ n x) :=
                  mul_le_mul_of_nonneg_right (le_abs_self _) (hw0 _)
              _ ≤ |Cn| * 1 := mul_le_mul_of_nonneg_left (hw1 _) (abs_nonneg _)
              _ = |Cn| := mul_one _)) hη' hη
        exact this
      have e : R.Eη n u η - R.Eη n u η' = l2Mat (R.ν n) (R.φ n) (fun x => R.r n u η x - R.r n u η' x) :=
        (l2Mat_sub (R.ortho n) (hbs n u η) (hbs n u η')).symm
      rw [e]
      refine (norm_l2Mat_le (R.ortho n) ⟨(hrm n u η).sub (hrm n u η'), ae_of_all _ hd⟩
        (by positivity)).trans ?_
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) hne
    · -- `Bₐ`
      intro a
      have hEp := hEn u hu' η hη
      have hEp' := hEn u hu' η' hη'
      have hb1 := hdrB n u η B hB hEp a
      have hb2 := hdrB n u η' B hB hEp' a
      have e : R.Bη n a u η - R.Bη n a u η' =
          l2Mat (R.ν n) (R.φ n) (fun x => R.dr n a u η x - R.dr n a u η' x) :=
        (l2Mat_sub (R.ortho n) hb1 hb2).symm
      have hpt : ∀ x, |R.dr n a u η x - R.dr n a u η' x| ≤ (∑ b, R.M n b x) * ‖η - η'‖ := fun x => by
        have hmx : ∀ v ∈ Metric.closedBall (0 : Fin q → ℝ) (T + 1), ∀ e ∈ H,
            HasFDerivWithinAt (fun e => R.r n v e x) (Lη n v e x) H e ∧
            ∃ Lm : (Fin q → ℝ) →L[ℝ] P3Vec r →L[ℝ] ℝ,
              HasFDerivWithinAt (fun v => Lη n v e x) Lm (Metric.closedBall 0 (T + 1)) v ∧
              ∀ a, ‖Lm (Pi.single a 1)‖ ≤ R.M n a x * w (R.ρ n x) := fun v hv e he => hmn v hv e he x
        have h := L2Rep.abs_dr_sub_eta_le (convex_closedBall 0 (T + 1)) (hnhds T u hu) hH hmx hη hη' hEp hEp'
          (fun b => hM0 n b x) (hw0 _) a
        have hs : 0 ≤ ∑ b, R.M n b x := Finset.sum_nonneg fun b _ => hM0 n b x
        refine h.trans ?_
        calc (∑ b, R.M n b x) * w (R.ρ n x) * ‖η - η'‖ ≤ (∑ b, R.M n b x) * 1 * ‖η - η'‖ := by
              gcongr; exact hw1 _
          _ = _ := by ring
      have hbd : BddSymb (R.ν n) (fun x => R.dr n a u η x - R.dr n a u η' x) (B a + B a) :=
        ⟨hb1.meas.sub hb2.meas, ae_of_all _ fun x => by
          have h1 := ((hEp x).2.2.1 a).trans (hB a x)
          have h2 := ((hEp' x).2.2.1 a).trans (hB a x)
          exact (abs_sub _ _).trans (add_le_add h1 h2)⟩
      rw [e]
      have hint2 : Integrable (fun x => ‖η - η'‖ ^ 2 * (q * ∑ b, R.M n b x ^ 2 * chrW (R.φ n) x)) (R.ν n) :=
        ((integrable_finsetSum Finset.univ fun b _ => hint b).const_mul (q : ℝ)).const_mul (‖η - η'‖ ^ 2)
      have hI : ∫ x, (R.dr n a u η x - R.dr n a u η' x) ^ 2 * chrW (R.φ n) x ∂R.ν n ≤
          ‖η - η'‖ ^ 2 * (q * (q * max C4 0)) := by
        refine (integral_mono_of_nonneg (ae_of_all _ fun x => mul_nonneg (sq_nonneg _) (chrW_nonneg _ x))
          hint2 (ae_of_all _ fun x => ?_)).trans ?_
        · have hs : 0 ≤ ∑ b, R.M n b x := Finset.sum_nonneg fun b _ => hM0 n b x
          have h1 : (R.dr n a u η x - R.dr n a u η' x) ^ 2 ≤ ((∑ b, R.M n b x) * ‖η - η'‖) ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hpt x) 2
          have h2 : (∑ b, R.M n b x) ^ 2 ≤ q * ∑ b, R.M n b x ^ 2 := by
            simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun b => R.M n b x)
          have hch := chrW_nonneg (R.φ n) x
          calc (R.dr n a u η x - R.dr n a u η' x) ^ 2 * chrW (R.φ n) x
              ≤ ((∑ b, R.M n b x) * ‖η - η'‖) ^ 2 * chrW (R.φ n) x := mul_le_mul_of_nonneg_right h1 hch
            _ = ‖η - η'‖ ^ 2 * ((∑ b, R.M n b x) ^ 2 * chrW (R.φ n) x) := by ring
            _ ≤ ‖η - η'‖ ^ 2 * ((q * ∑ b, R.M n b x ^ 2) * chrW (R.φ n) x) := by gcongr
            _ = ‖η - η'‖ ^ 2 * (q * ∑ b, R.M n b x ^ 2 * chrW (R.φ n) x) := by
                simp only [Finset.mul_sum, Finset.sum_mul]
                exact Finset.sum_congr rfl fun b _ => by ring
        · rw [integral_const_mul, integral_const_mul, integral_finsetSum _ fun b _ => hint b]
          gcongr
          calc ∑ b, ∫ x, R.M n b x ^ 2 * chrW (R.φ n) x ∂R.ν n ≤ ∑ _b : Fin q, max C4 0 :=
                Finset.sum_le_sum fun b _ => (hCn4 b).trans (le_max_left _ _)
            _ = q * max C4 0 := by simp
      have hfin : hs2 (l2Mat (R.ν n) (R.φ n) (fun x => R.dr n a u η x - R.dr n a u η' x)) ≤
          (q * Real.sqrt (max C4 0) * ‖η - η'‖) ^ 2 := by
        refine (L2Rep.hs2_l2Mat_le (R := R) hbd).trans (hI.trans (le_of_eq ?_))
        rw [mul_pow, mul_pow, Real.sq_sqrt (le_max_right _ _)]; ring
      have hq0 : 0 ≤ (q : ℝ) * Real.sqrt (max C4 0) * ‖η - η'‖ := by positivity
      calc Real.sqrt (hs2 _) ≤ q * Real.sqrt (max C4 0) * ‖η - η'‖ := by
            rw [← Real.sqrt_sq hq0]; exact Real.sqrt_le_sqrt hfin
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hne

end MLEJets.Bridge
