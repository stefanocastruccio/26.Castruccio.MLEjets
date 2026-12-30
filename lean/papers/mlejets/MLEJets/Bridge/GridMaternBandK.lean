import MLEJets.Bridge.GridMaternGlobalBox
import MLEJets.BandMatern
import GaussianLean.Elementary.BandTransfer
import GaussianLean.Lattice.LogIntegrals
/-!
# `ass:K`(ii) (separation on the band) for the Matérn `(τ, β)` jet (`ex:globalmatern`)

Paper: `supp/part3.tex`, `ass:K`(ii), `lem:bandmatern`, `ex:globalmatern` ("For (ii), with `w = hω` and
`Ψ_b(w) = ∑_q|w+2πq|^{-2b}`, `log(f_{ϑ,h}/f_{ϑ₀,h})(w/h) = (τ-τ₀) - 2(β-β₀)log(1/h) + φ_β(w) + O(h²)` uniformly on
`π/4 ≤ |w| ≤ π/2`; by `lem:bandmatern` ... the `O(h²)` remainder changes the left-hand side of (ii) by `O(h²)`, which is
negligible against `(β-β₀)² ≥ 1/log²(1/h)`").

* `rPS ε b w = ∑_q (ε + |w+2πq|²)^{-b}` (the regularised power sum, `ε = a h²`);
* `foldE_nL`: `f_{ϑ,h}(w/h) = e^τ h^{2β} rPS(ah², β, w)` (exact);
* `rPS_le`, `le_rPS`: `(1 + 16ε/π²)^{-b} Ψ_b ≤ rPS(ε, b) ≤ Ψ_b` on the band annulus `A`;
* `setIntegral_closedAnnulus_scale`: `h^d∫_{B_h} G = ∫_A G(w/h)`;
* **`ncentBandK`**: `centBandK (nL e) ϑ₀ Θ h` for every `Θ ⊆ U_b` (`d < 2(β₀-ε)`), every `h → 0`, `h > 0`.

No `sorry`, no `axiom`.
-/

noncomputable section

open Real MeasureTheory Filter Topology Set GaussianLean GaussianLean.Skeleton
open MLEJets.Partials19b

namespace MLEJets.Bridge.MaternNuisD3

open MLEJets.Bridge

set_option linter.unusedSectionVars false

variable {d : ℕ}

/-- The regularised lattice power sum `∑_q (ε + |w + 2πq|²)^{-b}`. -/
def rPS (ε b : ℝ) (w : Freq d) : ℝ := ∑' q : Fin d → ℤ, (ε + ‖w + latticePt d (2 * π) q‖ ^ 2) ^ (-b)

lemma summable_of_tail {f : (Fin d → ℤ) → ℝ} (hf : Summable fun p : {p : Fin d → ℤ // p ≠ 0} => f p) :
    Summable f := by
  classical
  have hind : ({(0 : Fin d → ℤ)}ᶜ : Set (Fin d → ℤ)).indicator f = Function.update f 0 0 := by
    funext x; by_cases hx : x = 0 <;> simp [hx, Set.indicator, Function.update]
  have h1 : Summable (Function.update f 0 0) := by
    rw [← hind]; exact (summable_subtype_iff_indicator (s := ({(0 : Fin d → ℤ)}ᶜ : Set _))).1 hf
  have := h1.update 0 (f 0)
  simpa using this

lemma summable_latPowSum {b : ℝ} (hb : (d : ℝ) < 2 * b) {w : Freq d} (hw : ‖w‖ ≤ π) :
    Summable fun q : Fin d → ℤ => ‖w + latticePt d (2 * π) q‖ ^ (-(2 * b)) :=
  summable_of_tail (summable_tail hb hw)

lemma nsq_fold (h : ℝ) (hh : 0 < h) (w : Freq d) (q : Fin d → ℤ) :
    nsq (WithLp.ofLp (h⁻¹ • w) + (2 * π / h) • intVec q) = ‖w + latticePt d (2 * π) q‖ ^ 2 / h ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, nsq, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, PiLp.add_apply, PiLp.smul_apply, latticePt_apply,
    intVec, Real.norm_eq_abs, sq_abs, WithLp.ofLp_smul]
  field_simp

lemma rpow_term (a h b N : ℝ) (ha : 0 < a) (hh : 0 < h) (hN : 0 ≤ N) :
    (a + N / h ^ 2) ^ (-b) = h ^ (2 * b) * (a * h ^ 2 + N) ^ (-b) := by
  have hh2 : 0 < h ^ 2 := by positivity
  have e : a * h ^ 2 + N = (a + N / h ^ 2) * h ^ 2 := by field_simp
  rw [e, Real.mul_rpow (by positivity) hh2.le]
  have : h ^ (2 * b) * (h ^ 2) ^ (-b) = 1 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hh.le, ← Real.rpow_add hh]; norm_num
  calc (a + N / h ^ 2) ^ (-b) = (a + N / h ^ 2) ^ (-b) * (h ^ (2 * b) * (h ^ 2) ^ (-b)) := by rw [this, mul_one]
    _ = _ := by ring

/-- **The folded Matérn density at `w/h`**: `f_{ϑ,h}(w/h) = e^τ h^{2β} ∑_q(ah² + |w+2πq|²)^{-β}`. -/
lemma foldE_nL {e : P3Vec 1} (ha : 0 < e.ofLp 0) {h : ℝ} (hh : 0 < h) (x : Jet 0) (w : Freq d) :
    foldE h (fun ξ => Real.exp (nL (d := d) e x ξ)) (h⁻¹ • w) =
      Real.exp x.1 * h ^ (2 * x.2.2) * rPS (e.ofLp 0 * h ^ 2) x.2.2 w := by
  unfold foldE foldSum rPS
  rw [← tsum_mul_left]
  refine tsum_congr fun q => ?_
  have hN := nsq_fold h hh w q
  have hpos : 0 < e.ofLp 0 + nsq (WithLp.ofLp (h⁻¹ • w) + (2 * π / h) • intVec q) := by
    have := nsq_nonneg (WithLp.ofLp (h⁻¹ • w) + (2 * π / h) • intVec q); linarith
  have hexp : Real.exp (nL (d := d) e x (WithLp.ofLp (h⁻¹ • w) + (2 * π / h) • intVec q)) =
      Real.exp x.1 * (e.ofLp 0 + nsq (WithLp.ofLp (h⁻¹ • w) + (2 * π / h) • intVec q)) ^ (-x.2.2) := by
    rw [Real.rpow_def_of_pos hpos, ← Real.exp_add]; congr 1; simp only [nL]; ring
  show Real.exp (nL (d := d) e x (WithLp.ofLp (h⁻¹ • w) + (2 * π / h) • intVec q)) = _
  rw [hexp, hN, rpow_term _ _ _ _ ha hh (by positivity)]
  ring

lemma band_norm_ge {w : Freq d} (hw : w ∈ bandAnnulus d) (q : Fin d → ℤ) :
    π / 4 ≤ ‖w + latticePt d (2 * π) q‖ := by
  by_cases hq : q = 0
  · subst hq; simpa using hw.1
  · have := one_le_norm_add (bandAnnulus_norm hw).1 hq
    have : π / 4 ≤ 1 := by linarith [Real.pi_lt_four]
    linarith

lemma rPS_term_le {ε b r : ℝ} (hε : 0 ≤ ε) (hb : 0 ≤ b) (hr : π / 4 ≤ r) :
    (1 + 16 * ε / π ^ 2) ^ (-b) * r ^ (-(2 * b)) ≤ (ε + r ^ 2) ^ (-b) ∧ (ε + r ^ 2) ^ (-b) ≤ r ^ (-(2 * b)) := by
  have hr0 : 0 < r := lt_of_lt_of_le (by positivity) hr
  have e : r ^ (-(2 * b)) = (r ^ 2) ^ (-b) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr0.le]; norm_num
  rw [e]
  have hr2 : 0 < r ^ 2 := by positivity
  constructor
  · rw [← Real.mul_rpow (by positivity) hr2.le]
    refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by linarith)
    have h1 : π ^ 2 / 16 ≤ r ^ 2 := by nlinarith [Real.pi_pos]
    have h2 : 16 * ε / π ^ 2 * r ^ 2 ≥ ε := by
      rw [ge_iff_le, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; nlinarith
    nlinarith
  · exact Real.rpow_le_rpow_of_nonpos hr2 (by linarith) (by linarith)

/-- `(1 + 16ε/π²)^{-b}Ψ_b ≤ rPS(ε, b) ≤ Ψ_b` on the band annulus. -/
lemma rPS_bounds {ε b : ℝ} (hε : 0 ≤ ε) (hb : (d : ℝ) < 2 * b) {w : Freq d} (hw : w ∈ bandAnnulus d) :
    (1 + 16 * ε / π ^ 2) ^ (-b) * latPowSum b w ≤ rPS ε b w ∧ rPS ε b w ≤ latPowSum b w := by
  have hb0 : 0 ≤ b := nonneg_of_dim_lt hb
  have hS := summable_latPowSum hb (bandAnnulus_norm hw).1
  have ht := fun q => rPS_term_le hε hb0 (band_norm_ge hw q)
  have hS' : Summable fun q : Fin d → ℤ => (ε + ‖w + latticePt d (2 * π) q‖ ^ 2) ^ (-b) :=
    Summable.of_nonneg_of_le (fun q => by positivity) (fun q => (ht q).2) hS
  unfold rPS latPowSum
  refine ⟨?_, hS'.tsum_le_tsum (fun q => (ht q).2) hS⟩
  rw [← tsum_mul_left]
  exact (hS.mul_left _).tsum_le_tsum (fun q => (ht q).1) hS'

lemma abs_log_rPS_sub {ε b : ℝ} (hε : 0 ≤ ε) (hb : (d : ℝ) < 2 * b) {w : Freq d} (hw : w ∈ bandAnnulus d) :
    0 < rPS ε b w ∧ |Real.log (rPS ε b w) - Real.log (latPowSum b w)| ≤ b * (16 * ε / π ^ 2) := by
  obtain ⟨h1, h2⟩ := rPS_bounds hε hb hw
  have hb0 : 0 ≤ b := nonneg_of_dim_lt hb
  have hP : 0 < latPowSum b w := latPowSum_pos hb (bandAnnulus_norm hw).1 (bandAnnulus_norm hw).2
  have ht : 0 < 1 + 16 * ε / π ^ 2 := by positivity
  have hR : 0 < rPS ε b w := lt_of_lt_of_le (by positivity) h1
  refine ⟨hR, ?_⟩
  have l1 : Real.log (rPS ε b w) ≤ Real.log (latPowSum b w) := Real.log_le_log hR h2
  have l2 : Real.log ((1 + 16 * ε / π ^ 2) ^ (-b) * latPowSum b w) ≤ Real.log (rPS ε b w) :=
    Real.log_le_log (by positivity) h1
  rw [Real.log_mul (by positivity) hP.ne', Real.log_rpow ht] at l2
  have l3 : Real.log (1 + 16 * ε / π ^ 2) ≤ 16 * ε / π ^ 2 := by
    have := Real.log_le_sub_one_of_pos ht; linarith
  rw [abs_le]; constructor <;> nlinarith

/-- `h^d ∫_{B_h} G = ∫_A G(w/h)`, `B_h = {π/(4h) ≤ |ω| ≤ π/(2h)}`, `A = {π/4 ≤ |w| ≤ π/2}`. -/
lemma setIntegral_closedAnnulus_scale {h : ℝ} (hh : 0 < h) (G : Freq d → ℝ) :
    h ^ d * ∫ ω in (closedAnnulus (π / (4 * h)) (π / (2 * h)) : Set (Freq d)), G ω =
      ∫ w in bandAnnulus d, G (h⁻¹ • w) := by
  have hmem : ∀ w : Freq d, h⁻¹ • w ∈ (closedAnnulus (π / (4 * h)) (π / (2 * h)) : Set (Freq d)) ↔
      w ∈ bandAnnulus d := by
    intro w
    simp only [closedAnnulus, bandAnnulus, mem_ofPred_eq, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.2 hh)]
    rw [show π / (4 * h) = h⁻¹ * (π / 4) by field_simp, show π / (2 * h) = h⁻¹ * (π / 2) by field_simp,
      mul_le_mul_iff_of_pos_left (inv_pos.2 hh), mul_le_mul_iff_of_pos_left (inv_pos.2 hh)]
  rw [← integral_indicator (closedAnnulus_measurableSet _ _),
    ← integral_indicator isClosed_bandAnnulus.measurableSet]
  have : (bandAnnulus d).indicator (fun w => G (h⁻¹ • w)) =
      fun w => (closedAnnulus (π / (4 * h)) (π / (2 * h)) : Set (Freq d)).indicator G (h⁻¹ • w) := by
    funext w
    by_cases hw : w ∈ bandAnnulus d
    · rw [indicator_of_mem hw, indicator_of_mem ((hmem w).2 hw)]
    · rw [indicator_of_notMem hw, indicator_of_notMem (fun h' => hw ((hmem w).1 h'))]
  rw [this, Measure.integral_comp_inv_smul_of_nonneg volume _ hh.le, finrank_euclideanSpace_fin, smul_eq_mul]

lemma measurable_latPowSum (b : ℝ) : Measurable (latPowSum (d := d) b) :=
  Measurable.tsum fun q => ((continuous_norm.comp (continuous_id.add continuous_const)).measurable).pow_const _

/-- **`ass:K`(ii) for the Matérn `(τ, β)` jet** (`ex:globalmatern` with `lem:bandmatern`): on every `Θ ⊆ U_b`,
`d < 2(β₀-ε)`, for every `h → 0`, `h > 0`. -/
theorem ncentBandK (hd : 1 ≤ d) {e : P3Vec 1} (ha : 0 < e.ofLp 0) {τ₀ β₀ T ε : ℝ} (hε : 0 < ε)
    (hεβ : (d : ℝ) < 2 * (β₀ - ε)) {h : ℕ → ℝ} (hh : ∀ n, 0 < h n) (htend : Tendsto h atTop (𝓝 0))
    {Θ : Set (Jet 0)} (hΘU : Θ ⊆ nUb τ₀ β₀ T ε) :
    centBandK (nL (d := d) e) (nX0 τ₀ β₀) Θ h := by
  classical
  set a := e.ofLp 0 with hadef
  set βm := β₀ - ε
  set βp := β₀ + ε
  have hβm : (d : ℝ) / 2 < βm := by linarith
  obtain ⟨c, hc, hband⟩ := lem_bandmatern hd hβm (⟨by linarith, by linarith⟩ : β₀ ∈ Icc βm βp)
  set A := bandAnnulus d
  have hAm : MeasurableSet A := isClosed_bandAnnulus.measurableSet
  set V := volume.real A
  have hV : 0 ≤ V := measureReal_nonneg
  -- the error constant: `|x - y| ≤ K h²`
  have hβp0 : 0 ≤ βp := by have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith
  set K := 2 * βp * (16 * a / π ^ 2)
  have hK : 0 ≤ K := by positivity
  set M := 2 * K * V + 1
  have hM : 0 < M := by positivity
  refine ⟨c / 2, by positivity, ?_⟩
  -- smallness: `M h² ≤ c/2` and `M h² log²(1/h) ≤ c/2`, and `h < 1`
  have hpos : Tendsto h atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨htend, Eventually.of_forall fun n => hh n⟩
  have t1 : Tendsto (fun n => h n ^ (2 : ℝ) * Real.log (h n) ^ 2) atTop (𝓝 0) :=
    (GaussianLean.tendsto_rpow_mul_log_sq (by norm_num : (0 : ℝ) < 2)).comp hpos
  have t2 : Tendsto (fun n => h n ^ 2) atTop (𝓝 0) := by simpa using htend.pow 2
  have e1 := t1.eventually (gt_mem_nhds (show (0 : ℝ) < c / 2 / M by positivity))
  have e2 := t2.eventually (gt_mem_nhds (show (0 : ℝ) < c / 2 / M by positivity))
  have e3 := htend.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  filter_upwards [e1, e2, e3] with n hn1 hn2 hn3 x hx hsep
  simp only [nX0] at hsep
  set hn := h n
  have hh0 : 0 < hn := hh n
  have hL : 0 < Real.log (1 / hn) := Real.log_pos (by rw [one_div]; exact one_lt_inv_iff₀.2 ⟨hh0, hn3⟩)
  obtain ⟨-, -, hb1, hb2⟩ := hΘU hx
  set β := x.2.2
  have hβ : (d : ℝ) < 2 * β := by linarith
  have hβ0 : (d : ℝ) < 2 * β₀ := by linarith
  have hβI : β ∈ Icc βm βp := ⟨hb1.le, hb2.le⟩
  set s := min ((β - β₀) ^ 2) 1
  -- the scaled band integral
  have hscale : (⨅ a' : ℝ, hn ^ d * ∫ ω in (closedAnnulus (π / (4 * hn)) (π / (2 * hn)) : Set (Freq d)),
      min ((TaperGrid.logRatioFold hn (fun ξ => Real.exp (nL (d := d) e x ξ))
        (fun ξ => Real.exp (nL (d := d) e (nX0 τ₀ β₀) ξ)) ω - a') ^ 2) 1) =
      ⨅ a' : ℝ, ∫ w in A, min ((TaperGrid.logRatioFold hn (fun ξ => Real.exp (nL (d := d) e x ξ))
        (fun ξ => Real.exp (nL (d := d) e (nX0 τ₀ β₀) ξ)) (hn⁻¹ • w) - a') ^ 2) 1 :=
    iInf_congr fun a' => setIntegral_closedAnnulus_scale hh0 _
  rw [hscale]
  -- `x` (the true log ratio) and `y` (the lattice power-sum version), cut off outside `A`
  set κ := (x.1 - τ₀) + (2 * β - 2 * β₀) * Real.log hn
  set X : Freq d → ℝ := A.piecewise (fun w => TaperGrid.logRatioFold hn (fun ξ => Real.exp (nL (d := d) e x ξ))
      (fun ξ => Real.exp (nL (d := d) e (nX0 τ₀ β₀) ξ)) (hn⁻¹ • w)) (fun _ => 0)
  set Y : Freq d → ℝ := A.piecewise (fun w => κ + Real.log (latPowSum β w / latPowSum β₀ w)) (fun _ => 0)
  have hXm : Measurable X := by
    refine Measurable.piecewise hAm ?_ measurable_const
    unfold TaperGrid.logRatioFold
    refine Measurable.log (Measurable.div ?_ ?_) <;>
      exact ((measurable_foldSum (Real.measurable_exp.comp (by unfold nL nsq; fun_prop)) hn).comp (PiLp.continuous_ofLp 2 _).measurable).comp (measurable_const_smul _)
  have hYm : Measurable Y :=
    Measurable.piecewise hAm (measurable_const.add ((measurable_latPowSum β).div (measurable_latPowSum β₀)).log)
      measurable_const
  have hε0 : 0 ≤ a * hn ^ 2 := by positivity
  have hXY : ∀ w, |X w - Y w| ≤ K * hn ^ 2 := by
    intro w
    by_cases hw : w ∈ A
    · simp only [X, Y, Set.piecewise_eq_of_mem _ _ _ hw]
      obtain ⟨hR1, hl1⟩ := abs_log_rPS_sub hε0 hβ hw
      obtain ⟨hR0, hl0⟩ := abs_log_rPS_sub hε0 hβ0 hw
      have hP1 := latPowSum_pos hβ (bandAnnulus_norm hw).1 (bandAnnulus_norm hw).2
      have hP0 := latPowSum_pos hβ0 (bandAnnulus_norm hw).1 (bandAnnulus_norm hw).2
      unfold TaperGrid.logRatioFold
      rw [foldE_nL ha hh0, foldE_nL ha hh0]
      simp only [nX0]
      have hp1 : 0 < hn ^ (2 * β) := Real.rpow_pos_of_pos hh0 _
      have hp0 : 0 < hn ^ (2 * β₀) := Real.rpow_pos_of_pos hh0 _
      rw [Real.log_div (by positivity) (by positivity), Real.log_div hP1.ne' hP0.ne',
        Real.log_mul (by positivity) hR1.ne', Real.log_mul (by positivity) hR0.ne',
        Real.log_mul (Real.exp_pos _).ne' hp1.ne', Real.log_mul (Real.exp_pos _).ne' hp0.ne',
        Real.log_exp, Real.log_exp, Real.log_rpow hh0, Real.log_rpow hh0]
      have e : x.1 + 2 * β * Real.log hn + Real.log (rPS (a * hn ^ 2) β w) -
          (τ₀ + 2 * β₀ * Real.log hn + Real.log (rPS (a * hn ^ 2) β₀ w)) -
          (κ + (Real.log (latPowSum β w) - Real.log (latPowSum β₀ w))) =
          (Real.log (rPS (a * hn ^ 2) β w) - Real.log (latPowSum β w)) -
          (Real.log (rPS (a * hn ^ 2) β₀ w) - Real.log (latPowSum β₀ w)) := by simp only [κ]; ring
      rw [e]
      have hb1' : β ≤ βp := hb2.le
      have hb0' : β₀ ≤ βp := by linarith
      have hq : 0 ≤ 16 * (a * hn ^ 2) / π ^ 2 := by positivity
      have : 16 * (a * hn ^ 2) / π ^ 2 = 16 * a / π ^ 2 * hn ^ 2 := by ring
      calc _ ≤ |Real.log (rPS (a * hn ^ 2) β w) - Real.log (latPowSum β w)| +
            |Real.log (rPS (a * hn ^ 2) β₀ w) - Real.log (latPowSum β₀ w)| := abs_sub _ _
        _ ≤ β * (16 * (a * hn ^ 2) / π ^ 2) + β₀ * (16 * (a * hn ^ 2) / π ^ 2) := add_le_add hl1 hl0
        _ ≤ βp * (16 * (a * hn ^ 2) / π ^ 2) + βp * (16 * (a * hn ^ 2) / π ^ 2) :=
            add_le_add (mul_le_mul_of_nonneg_right hb1' hq) (mul_le_mul_of_nonneg_right hb0' hq)
        _ = K * hn ^ 2 := by rw [this]; simp only [K]; ring
    · simp only [X, Y, Set.piecewise_eq_of_notMem _ _ _ hw, sub_zero, abs_zero]; positivity
  have : IsFiniteMeasure (volume.restrict A) :=
    isFiniteMeasure_restrict.2 isCompact_bandAnnulus.measure_lt_top.ne
  have hbY : c * s ≤ ⨅ a' : ℝ, ∫ w, min ((Y w - a') ^ 2) 1 ∂(volume.restrict A) := by
    have hbdd : BddBelow (Set.range fun a' : ℝ => ∫ w in A,
        min ((Real.log (latPowSum β w / latPowSum β₀ w) - a') ^ 2) 1) :=
      ⟨0, by rintro _ ⟨a', rfl⟩; exact integral_nonneg fun w => le_min (sq_nonneg _) zero_le_one⟩
    refine le_ciInf fun a' => ?_
    have h1 := (hband β hβI).trans (ciInf_le hbdd (a' - κ))
    refine h1.trans (le_of_eq ?_)
    refine setIntegral_congr_fun hAm fun w hw => ?_
    simp only [Y, Set.piecewise_eq_of_mem _ _ _ hw]; ring_nf
  -- smallness
  have hsL : 1 / Real.log (1 / hn) ^ 2 ≤ (β - β₀) ^ 2 := by
    have h0 : 0 ≤ 1 / Real.log (1 / hn) := by positivity
    have := pow_le_pow_left₀ h0 hsep 2
    rw [sq_abs] at this; simpa [div_pow] using this
  have hlog : Real.log hn ^ 2 = Real.log (1 / hn) ^ 2 := by rw [one_div, Real.log_inv, neg_sq]
  have hrp : hn ^ (2 : ℝ) = hn ^ 2 := by norm_cast
  rw [hrp, hlog] at hn1
  have hsmall : 2 * (K * hn ^ 2) * (volume.restrict A).real Set.univ ≤ c / 2 * s := by
    rw [measureReal_restrict_apply_univ]
    have hA1 : M * hn ^ 2 ≤ c / 2 := by rw [lt_div_iff₀ hM] at hn2; linarith
    have hA2 : M * (hn ^ 2 * Real.log (1 / hn) ^ 2) ≤ c / 2 := by rw [lt_div_iff₀ hM] at hn1; linarith
    have hmain : 2 * (K * hn ^ 2) * V ≤ M * hn ^ 2 := by
      have : 0 ≤ hn ^ 2 := by positivity
      simp only [M]; nlinarith
    have hs : M * hn ^ 2 ≤ c / 2 * s := by
      simp only [s]
      rcases le_total ((β - β₀) ^ 2) 1 with h' | h'
      · rw [min_eq_left h']
        have hL2 : 0 < Real.log (1 / hn) ^ 2 := by positivity
        have : M * hn ^ 2 ≤ c / 2 * (1 / Real.log (1 / hn) ^ 2) := by
          rw [mul_one_div, le_div_iff₀ hL2]; linarith
        exact this.trans (mul_le_mul_of_nonneg_left hsL (by positivity))
      · rw [min_eq_right h', mul_one]; exact hA1
    linarith
  have hres := band_transfer hXm hYm hXY hbY hsmall
  refine hres.trans (le_of_eq (iInf_congr fun a' => setIntegral_congr_fun hAm fun w hw => ?_))
  simp only [X, Set.piecewise_eq_of_mem _ _ _ hw]

end MLEJets.Bridge.MaternNuisD3

namespace MLEJets.Bridge.MaternNuisD3

open MLEJets.Bridge GaussianLean.Poisson

variable {d : ℕ}

local notation "EE" => EuclideanSpace ℝ (Fin d)

set_option maxHeartbeats 1600000 in
/-- **`thm:grid`, unknown smoothness, global ML on the box, Matérn `(τ, β)` jet**, with `ass:K`(ii) discharged
(`ncentBandK`): `grid_paper_globalmle_unknown_box_matern` with `hband` removed. Kept: `ass:K`(iii) (`hKiii`). -/
theorem grid_paper_globalmle_unknown_box_matern_K (hd : 1 ≤ d) {e : P3Vec 1} (ha : 0 < e.ofLp 0)
    {τ₀ β₀ T ε : ℝ} (hT : 0 < T) (hε : 0 < ε) (hε1 : ε ≤ 1) (hεβ : (d : ℝ) < 2 * (β₀ - ε))
    {r : ℕ} (N : ℕ → ℕ) (hN : ∀ n, 0 < N n) (η0 : P3Vec r) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set EE} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0)
    (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    {Θ : Set (Jet 0)} (hΘc : IsCompact Θ) (hΘv : Convex ℝ Θ) (hΘn : Θ ∈ 𝓝 (nX0 τ₀ β₀))
    (hΘU : Θ ⊆ nUb τ₀ β₀ T ε)
    (hKiii : centKiii (nL (d := d) e) (nX0 τ₀ β₀) Θ h (centDelta Dd (nL (d := d) e) (nX0 τ₀ β₀) h))
    (nobs : ℕ → ℝ) :
    type_of% (grid_paper_globalmle_unknown_box_matern hd ha hT hε hε1 hεβ N hN η0 h m hh hh1 hm htend hDm hDd
      hDd0 hDf hgrid hΘc hΘv hΘn hΘU (ncentBandK hd ha hε hεβ hh htend hΘU) hKiii nobs) :=
  grid_paper_globalmle_unknown_box_matern hd ha hT hε hε1 hεβ N hN η0 h m hh hh1 hm htend hDm hDd
    hDd0 hDf hgrid hΘc hΘv hΘn hΘU (ncentBandK hd ha hε hεβ hh htend hΘU) hKiii nobs

end MLEJets.Bridge.MaternNuisD3
