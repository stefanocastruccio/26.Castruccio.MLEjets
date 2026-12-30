import MLEJets.GridTaper.ClosedformShellCont

/-!
# The Whittle log constant from a scaling-window approximation of the score symbol

Continuous analogue of `CompanionBoundarySharpGram.gramDiag_div_log_tendsto` (the lattice sum). The paper's proof
of `cor:closedform` (a) (`supp/part3.tex`) computes `∫_{C_h}s_J²` from three facts: `s_J = a_J/μ₀{1+o(1)}` in the
scaling window (`|ω| → ∞`, `h|ω| → 0`), `|ω|^d s_J²` bounded, and the cell versus the band costing `O(1)`.

* `abs_integral_sub_shellI_le` (one stage): split `C = {|x| ≤ r} ∪ {r < |x| ≤ R₂} ∪ (C ∩ {|x| > R₂})`.
* **`tendsto_integral_sq_div_log`**: for regions `B(a/h) ⊆ C_h ⊆ B(b/h)` and symbols `s_h` with
  (i) `s_h² ≤ K` and `s_h² ≤ K|x|^{-d}` (`|x| ≥ 1`) on `C_h`, and
  (ii) for every `ε > 0` there are `r ≥ 1`, `ρ > 0` with `|s_h² − |x|^{-d}w(x̂)| ≤ ε|x|^{-d}` on
  `C_h ∩ {r ≤ |x| ≤ ρ/h}` eventually,
  `∫_{C_h}s_h² / log(1/h) → shellI w 1 2 / log 2`.

General (any `d`, any nonnegative bounded angular weight). No `sorry`, no `axiom`.
-/

open Real MeasureTheory Set Filter Topology Metric

namespace MLEJets.ShellCont

variable {d : ℕ}

/-- The constant weight `1`. -/
def wOne : EuclideanSpace ℝ (Fin d) → ℝ := fun _ => 1

lemma homK_wOne (x : EuclideanSpace ℝ (Fin d)) : homK wOne x = ‖x‖ ^ (-(d : ℝ)) := by
  simp [homK, wOne]

lemma integrableOn_homK_wOne {a b : ℝ} (ha : 0 < a) : IntegrableOn (homK wOne) (ann (d := d) a b) :=
  integrableOn_homK (M := 1) aestronglyMeasurable_const (fun _ => by simp [wOne]) ha

lemma wOne_nonneg (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ wOne x := zero_le_one

variable {w : EuclideanSpace ℝ (Fin d) → ℝ}

/-- **One stage**: `|∫_C f² − shellI w r R₂| ≤ K|B_r| + K·shellI 1 R₂ R₃ + ε·shellI 1 r R₂`. -/
theorem abs_integral_sub_shellI_le (hint : ∀ a b, 0 < a → IntegrableOn (homK w) (ann (d := d) a b))
    {C : Set (EuclideanSpace ℝ (Fin d))} (hCm : MeasurableSet C) {r R₂ R₃ K ε : ℝ} (hr : 1 ≤ r) (hrR : r ≤ R₂)
    (hin : closedBall 0 R₂ ⊆ C) (hout : C ⊆ closedBall 0 R₃) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hfm : AEStronglyMeasurable f (volume.restrict C)) (hK : ∀ x ∈ C, f x ^ 2 ≤ K)
    (hKd : ∀ x ∈ C, 1 ≤ ‖x‖ → f x ^ 2 ≤ K * ‖x‖ ^ (-(d : ℝ)))
    (happ : ∀ x ∈ C, r ≤ ‖x‖ → ‖x‖ ≤ R₂ → |f x ^ 2 - homK w x| ≤ ε * ‖x‖ ^ (-(d : ℝ))) :
    |(∫ x in C, f x ^ 2) - shellI w r R₂| ≤
      K * volume.real (closedBall (0 : EuclideanSpace ℝ (Fin d)) r) + K * shellI (wOne (d := d)) R₂ R₃ +
        ε * shellI (wOne (d := d)) r R₂ := by
  have hr0 : 0 < r := by linarith
  have hR0 : 0 < R₂ := by linarith
  set X1 : Set (EuclideanSpace ℝ (Fin d)) := closedBall 0 r
  set X2 : Set (EuclideanSpace ℝ (Fin d)) := ann r R₂
  set X3 : Set (EuclideanSpace ℝ (Fin d)) := C ∩ {x | R₂ < ‖x‖}
  have hX1m : MeasurableSet X1 := measurableSet_closedBall
  have hX2m : MeasurableSet X2 := measurableSet_ann r R₂
  have hX3m : MeasurableSet X3 := hCm.inter (measurableSet_lt measurable_const measurable_norm)
  have hsplit : C = X1 ∪ (X2 ∪ X3) := by
    ext x
    simp only [X1, X2, X3, ann, mem_union, mem_closedBall, dist_zero_right, mem_inter_iff, mem_ofPred_eq]
    constructor
    · intro hx
      by_cases h1 : ‖x‖ ≤ r
      · exact Or.inl h1
      by_cases h2 : ‖x‖ ≤ R₂
      · exact Or.inr (Or.inl ⟨lt_of_not_ge h1, h2⟩)
      · exact Or.inr (Or.inr ⟨hx, lt_of_not_ge h2⟩)
    · rintro (h | ⟨-, h⟩ | ⟨hx, -⟩)
      · exact hin (by simpa using h.trans hrR)
      · exact hin (by simpa using h)
      · exact hx
  have hCfin : volume C < ⊤ := lt_of_le_of_lt (measure_mono hout) measure_closedBall_lt_top
  have hfi : IntegrableOn (fun x => f x ^ 2) C :=
    IntegrableOn.of_bound hCfin (hfm.pow 2) K
      ((ae_restrict_iff' hCm).2 (Eventually.of_forall fun x hx => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hK x hx))
  have hsub1 : X1 ⊆ C := fun x hx => hin (closedBall_subset_closedBall hrR hx)
  have hsub2 : X2 ⊆ C := fun x hx => hin (by simpa using hx.2)
  have hsub3 : X3 ⊆ C := inter_subset_left
  have hd12 : Disjoint X1 (X2 ∪ X3) := by
    rw [Set.disjoint_left]
    rintro x hx (hx2 | hx3)
    · have := hx2.1; simp only [X1, mem_closedBall, dist_zero_right] at hx; linarith
    · have := hx3.2; simp only [X1, mem_closedBall, dist_zero_right, mem_ofPred_eq] at hx this; linarith
  have hd23 : Disjoint X2 X3 := by
    rw [Set.disjoint_left]
    rintro x hx2 hx3
    have := hx3.2; have := hx2.2; simp only [mem_ofPred_eq] at *; linarith
  have hI : (∫ x in C, f x ^ 2) = (∫ x in X1, f x ^ 2) + ((∫ x in X2, f x ^ 2) + ∫ x in X3, f x ^ 2) := by
    conv_lhs => rw [hsplit]
    rw [setIntegral_union hd12 (hX2m.union hX3m) (hfi.mono_set hsub1)
      (hfi.mono_set (union_subset hsub2 hsub3)),
      setIntegral_union hd23 hX3m (hfi.mono_set hsub2) (hfi.mono_set hsub3)]
  -- piece 1
  have h1 : |∫ x in X1, f x ^ 2| ≤ K * volume.real X1 := by
    have := norm_setIntegral_le_of_norm_le_const (μ := volume) (f := fun x => f x ^ 2) (s := X1)
      measure_closedBall_lt_top (C := K) (fun x hx => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hK x (hsub1 hx))
    simpa [Real.norm_eq_abs] using this
  -- piece 3
  have hX3ann : X3 ⊆ ann R₂ R₃ := fun x hx => ⟨hx.2, by simpa using hout hx.1⟩
  have hgi3 : IntegrableOn (fun x => K * homK wOne x) (ann (d := d) R₂ R₃) :=
    (integrableOn_homK_wOne hR0).const_mul K
  have hK0 : 0 ≤ K := le_trans (sq_nonneg _) (hK 0 (hin (by simp; linarith)))
  have h3a : 0 ≤ ∫ x in X3, f x ^ 2 := setIntegral_nonneg hX3m fun x _ => sq_nonneg _
  have h3b : (∫ x in X3, f x ^ 2) ≤ K * shellI (wOne (d := d)) R₂ R₃ := by
    calc (∫ x in X3, f x ^ 2) ≤ ∫ x in X3, K * homK wOne x :=
          setIntegral_mono_on (hfi.mono_set hsub3) (hgi3.mono_set hX3ann) hX3m fun x hx => by
            rw [homK_wOne]
            exact hKd x hx.1 (by have := hx.2; simp only [mem_ofPred_eq] at this; linarith)
      _ ≤ ∫ x in ann R₂ R₃, K * homK wOne x :=
          setIntegral_mono_set hgi3 ((ae_restrict_iff' (measurableSet_ann _ _)).2
            (Eventually.of_forall fun x _ => mul_nonneg hK0 (homK_nonneg wOne_nonneg x)))
            (Eventually.of_forall hX3ann)
      _ = K * shellI (wOne (d := d)) R₂ R₃ := by rw [integral_const_mul]; rfl
  -- piece 2
  have h2 : |(∫ x in X2, f x ^ 2) - shellI w r R₂| ≤ ε * shellI (wOne (d := d)) r R₂ := by
    have hwi : IntegrableOn (homK w) X2 := hint r R₂ hr0
    rw [show shellI w r R₂ = ∫ x in X2, homK w x from rfl, ← integral_sub (hfi.mono_set hsub2) hwi,
      ← Real.norm_eq_abs]
    calc ‖∫ x in X2, (f x ^ 2 - homK w x)‖ ≤ ∫ x in X2, ε * homK wOne x :=
          norm_integral_le_of_norm_le ((integrableOn_homK_wOne hr0).const_mul ε)
            ((ae_restrict_iff' hX2m).2 (Eventually.of_forall fun x hx => by
              rw [Real.norm_eq_abs, homK_wOne]; exact happ x (hsub2 hx) hx.1.le hx.2))
      _ = ε * shellI (wOne (d := d)) r R₂ := by rw [integral_const_mul]; rfl
  rw [hI]
  have e1 := abs_le.1 h1
  have e2 := abs_le.1 h2
  rw [abs_le]
  constructor <;> linarith

/-- **The Whittle log constant**: `∫_{C_h}s_h² / log(1/h) → shellI w 1 2 / log 2`. -/
theorem tendsto_integral_sq_div_log (hint : ∀ a b, 0 < a → IntegrableOn (homK w) (ann (d := d) a b))
    (hw0 : ∀ x, 0 ≤ w x) {h : ℕ → ℝ} (hpos : ∀ N, 0 < h N) (hh0 : Tendsto h atTop (𝓝 0))
    {C : ℕ → Set (EuclideanSpace ℝ (Fin d))} (hCm : ∀ N, MeasurableSet (C N)) {a b : ℝ} (ha : 0 < a)
    (hin : ∀ N, closedBall 0 (a / h N) ⊆ C N) (hout : ∀ N, C N ⊆ closedBall 0 (b / h N))
    {s : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} (hsm : ∀ N, AEStronglyMeasurable (s N) (volume.restrict (C N)))
    (hbd : ∃ K, ∀ᶠ N in atTop, ∀ x ∈ C N, s N x ^ 2 ≤ K ∧ (1 ≤ ‖x‖ → s N x ^ 2 ≤ K * ‖x‖ ^ (-(d : ℝ))))
    (happ : ∀ ε > 0, ∃ r ≥ 1, ∃ ρ > 0, ∀ᶠ N in atTop, ∀ x ∈ C N, r ≤ ‖x‖ → ‖x‖ ≤ ρ / h N →
      |s N x ^ 2 - homK w x| ≤ ε * ‖x‖ ^ (-(d : ℝ))) :
    Tendsto (fun N => (∫ x in C N, s N x ^ 2) / Real.log (1 / h N)) atTop
      (𝓝 (shellI w 1 2 / Real.log 2)) := by
  obtain ⟨K, hK⟩ := hbd
  set A := shellI w 1 2
  set A₁ := shellI (wOne (d := d)) 1 2
  have hA₁ : 0 ≤ A₁ := shellI_nonneg wOne_nonneg 1 2
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hint1 : ∀ a b, 0 < a → IntegrableOn (homK wOne) (ann (d := d) a b) :=
    fun a b ha => integrableOn_homK_wOne ha
  have hlogt : Tendsto (fun N => Real.log (1 / h N)) atTop atTop := by
    have : Tendsto (fun N => 1 / h N) atTop atTop := by
      simp_rw [one_div]
      exact tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨hh0, Eventually.of_forall hpos⟩)
    exact tendsto_log_atTop.comp this
  rw [Metric.tendsto_atTop]
  intro δ hδ
  set ε := δ * Real.log 2 / (4 * (A₁ + 1)) with hεdef
  have hε : 0 < ε := by positivity
  obtain ⟨r, hr1, ρ, hρ, hap⟩ := happ ε hε
  set ρ' := min ρ a
  have hρ' : 0 < ρ' := lt_min hρ ha
  have hr0 : 0 < r := by linarith
  set mx := max b ρ'
  set c := Real.log (ρ' / r)
  set M := A * |c| / Real.log 2 + A + |K| * volume.real (closedBall (0 : EuclideanSpace ℝ (Fin d)) r) +
    |K| * (A₁ * Real.log (mx / ρ') / Real.log 2 + A₁) + ε * (A₁ * |c| / Real.log 2 + A₁) with hMdef
  have hMt : Tendsto (fun N => M / Real.log (1 / h N)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlogt
  have hsmall : ∀ᶠ N in atTop, h N < ρ' / r := hh0.eventually (Iio_mem_nhds (div_pos hρ' hr0))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (hK.and (hap.and (hsmall.and
    ((hlogt.eventually_gt_atTop 0).and (hMt.eventually (gt_mem_nhds (half_pos hδ)))))))
  refine ⟨N₀, fun N hN => ?_⟩
  obtain ⟨hKN, hapN, hhN, hLpos, hMN⟩ := hN₀ N hN
  have hhp := hpos N
  set Lh := Real.log (1 / h N)
  have hrR : r ≤ ρ' / h N := by
    rw [le_div_iff₀ hhp]; have := (lt_div_iff₀ hr0).1 hhN; linarith
  have hin' : closedBall 0 (ρ' / h N) ⊆ C N := fun x hx =>
    hin N (closedBall_subset_closedBall (div_le_div_of_nonneg_right (min_le_right ρ a) hhp.le) hx)
  have hout' : C N ⊆ closedBall 0 (mx / h N) := fun x hx =>
    closedBall_subset_closedBall (div_le_div_of_nonneg_right (le_max_left b ρ') hhp.le) (hout N hx)
  have hK0 : 0 ≤ K := le_trans (sq_nonneg _) ((hKN 0 (hin N (by simp; positivity))).1)
  have P1 := abs_integral_sub_shellI_le hint (hCm N) hr1 hrR hin' hout' (hsm N) (fun x hx => (hKN x hx).1)
    (fun x hx => (hKN x hx).2) (fun x hx h1 h2 => hapN x hx h1 (h2.trans
      (div_le_div_of_nonneg_right (min_le_left ρ a) hhp.le)))
  have hS13 : shellI (wOne (d := d)) (ρ' / h N) (mx / h N) = shellI (wOne (d := d)) ρ' mx := by
    rw [div_eq_inv_mul, div_eq_inv_mul]; exact shellI_scale wOne (inv_pos.2 hhp) ρ' mx
  have P2 := abs_le.1 (abs_shellI_sub_log_le hint1 wOne_nonneg hρ' (le_max_right b ρ'))
  have P3 := abs_le.1 (abs_shellI_sub_log_le hint1 wOne_nonneg hr0 hrR)
  have P4 := abs_le.1 (abs_shellI_sub_log_le hint hw0 hr0 hrR)
  have hlogR : Real.log (ρ' / h N / r) = c + Lh := by
    rw [show ρ' / h N / r = (ρ' / r) * (1 / h N) by field_simp,
      Real.log_mul (div_pos hρ' hr0).ne' (by positivity)]
  rw [hlogR] at P3 P4
  rw [hS13] at P1
  have hKabs : |K| = K := abs_of_nonneg hK0
  have P1' := abs_le.1 P1
  have eA : shellI w 1 2 = A := rfl
  have eA1 : shellI (wOne (d := d)) 1 2 = A₁ := rfl
  have emx : max b ρ' = mx := rfl
  rw [eA1, emx] at P2
  rw [eA1] at P3
  rw [eA] at P4
  have Q2 : K * shellI (wOne (d := d)) ρ' mx ≤ K * (A₁ * Real.log (mx / ρ') / Real.log 2 + A₁) :=
    mul_le_mul_of_nonneg_left (by linarith [P2.2]) hK0
  have Q3 : ε * shellI (wOne (d := d)) r (ρ' / h N) ≤ ε * (A₁ * (c + Lh) / Real.log 2 + A₁) :=
    mul_le_mul_of_nonneg_left (by linarith [P3.2]) hε.le
  have hc1 := le_abs_self c
  have hc2 := neg_abs_le c
  have hA0 : 0 ≤ A := shellI_nonneg hw0 1 2
  have q1 : A * (c + Lh) / Real.log 2 = A * c / Real.log 2 + A * Lh / Real.log 2 := by ring
  have q2 : A * |c| / Real.log 2 - A * c / Real.log 2 = A * (|c| - c) / Real.log 2 := by ring
  have q3 : A * |c| / Real.log 2 + A * c / Real.log 2 = A * (|c| + c) / Real.log 2 := by ring
  have q4 : 0 ≤ A * (|c| - c) / Real.log 2 := by apply div_nonneg _ hl2.le; nlinarith
  have q5 : 0 ≤ A * (|c| + c) / Real.log 2 := by apply div_nonneg _ hl2.le; nlinarith
  have q6 : ε * (A₁ * (c + Lh) / Real.log 2 + A₁) ≤ ε * (A₁ * |c| / Real.log 2 + A₁) + ε * A₁ * Lh / Real.log 2 := by
    have : A₁ * c / Real.log 2 ≤ A₁ * |c| / Real.log 2 := by gcongr
    have e : ε * (A₁ * (c + Lh) / Real.log 2 + A₁) = ε * (A₁ * c / Real.log 2 + A₁) + ε * A₁ * Lh / Real.log 2 := by ring
    rw [e]; gcongr
  have hmain : |(∫ x in C N, s N x ^ 2) - A * Lh / Real.log 2| ≤ M + ε * A₁ * Lh / Real.log 2 := by
    rw [hMdef, hKabs, abs_le]
    clear_value A A₁ ε ρ' mx c M Lh
    constructor <;> linarith
  have hεA : ε * A₁ / Real.log 2 ≤ δ / 4 := by
    rw [show ε * A₁ / Real.log 2 = δ / 4 * (A₁ / (A₁ + 1)) by rw [hεdef]; field_simp]
    calc δ / 4 * (A₁ / (A₁ + 1)) ≤ δ / 4 * 1 := by
          gcongr; rw [div_le_one (by positivity)]; linarith
      _ = δ / 4 := mul_one _
  rw [Real.dist_eq, show (∫ x in C N, s N x ^ 2) / Lh - A / Real.log 2 =
    ((∫ x in C N, s N x ^ 2) - A * Lh / Real.log 2) / Lh by field_simp, abs_div, abs_of_pos hLpos,
    div_lt_iff₀ hLpos]
  have hM' := (div_lt_iff₀ hLpos).1 hMN
  have e : ε * A₁ * Lh / Real.log 2 = (ε * A₁ / Real.log 2) * Lh := by ring
  have := mul_le_mul_of_nonneg_right hεA hLpos.le
  have := mul_pos hδ hLpos
  clear_value A A₁ ε ρ' mx c M Lh
  linarith

end MLEJets.ShellCont
