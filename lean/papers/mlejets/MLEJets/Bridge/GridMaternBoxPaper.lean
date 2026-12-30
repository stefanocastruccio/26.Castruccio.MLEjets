import MLEJets.Bridge.GridMaternThmGridAllKK
/-!
# `thm:grid` clause 4 (unknown smoothness, global ML) for Matérn on the paper's box

Paper: `source/part3.tex` `ass:K` (l. 689: "`Θ` is a compact box containing `ϑ₀` in its interior, `Θ'` an open convex
neighborhood of `Θ`, and the smoothness coordinate ranges over `[β₋, β₊]` with `β₋ > d/2` on `Θ'`") and
`ex:globalmatern` (l. 712–744). proved `ass:K`(i)–(iii) only on `U_b = (τ₀-T, τ₀+T) × (β₀-ε, β₀+ε)` with
`ε ≤ 1` and `d < 2(β₀-ε)`. Here `Θ' = nBox τl τu βl βu = (τl, τu) × (βl, βu)` with `d < 2βl`, `τl < τ₀ < τu`,
`βl < β₀ < βu`, any widths:

* `nassE_on`, `nassF_on` (Matérn): Assumptions E, F for `nL e` on an arbitrary set `U` (they never used `U = nU`);
* `ncentAssKi_box`: `ass:K`(i) on `nBox` (constants from `τl, τu, βl, βu`);
* `ncentBandK_box`: `ass:K`(ii) on `Θ ⊆ nBox` (`lem_bandmatern` on `[βl, βu]`);
* `ncentKiii_box`: `ass:K`(iii) on `Θ ⊆ nBox`, reduced to `ncentKiii` on `Θ ∩ U_b` (`ε = β₀ - βl`): for
  `|β-β₀| ≤ C₀/log(1/h)` the point lies in `U_b` for small `h`;
* `grid_paper_globalmle_unknown_box_matern_paperbox`, `matern_thm_grid_all_KKbox`: thm:grid with clause 4 on the box.

Remaining non-paper restriction in clause 4: the range is fixed at the truth (no nuisance).
-/

open Real MeasureTheory Filter Topology GaussianLean GaussianLean.TaperGrid GaussianLean.Poisson ProbabilityTheory
open AsymptoticStats MLEJets.Bridge Microergodic GaussianLean.Skeleton

noncomputable section

namespace MLEJets.Bridge.MaternNuisD3

open Set MLEJets.Partials19b MLEJets.Bridge

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {d : ℕ}

local notation "EE" => EuclideanSpace ℝ (Fin d)

/-- The paper's box `Θ' = (τl, τu) × (βl, βu)` (`ass:K`, `d < 2βl`). -/
def nBox (τl τu βl βu : ℝ) : Set (Jet 0) :=
  Set.Ioo τl τu ×ˢ (Set.univ ×ˢ Set.Ioo βl βu)

lemma nBox_isOpen (τl τu βl βu : ℝ) : IsOpen (nBox τl τu βl βu) :=
  isOpen_Ioo.prod (isOpen_univ.prod isOpen_Ioo)

lemma nBox_convex (τl τu βl βu : ℝ) : Convex ℝ (nBox τl τu βl βu) :=
  (convex_Ioo _ _).prod (convex_univ.prod (convex_Ioo _ _))

lemma nX0_mem_nBox {τ₀ β₀ τl τu βl βu : ℝ} (h1 : τl < τ₀) (h2 : τ₀ < τu) (h3 : βl < β₀) (h4 : β₀ < βu) :
    nX0 τ₀ β₀ ∈ nBox τl τu βl βu :=
  ⟨⟨h1, h2⟩, trivial, h3, h4⟩

lemma nBox_b {τl τu βl βu : ℝ} {x : Jet 0} (hx : x ∈ nBox τl τu βl βu) : |x.2.2| ≤ |βl| + |βu| := by
  obtain ⟨-, -, h1, h2⟩ := hx
  rw [abs_le]; constructor <;> [linarith [neg_abs_le βl, abs_nonneg βu]; linarith [le_abs_self βu, abs_nonneg βl]]

/-- Assumption E for the Matérn jet on any `U` (`nassE` never used `U = nU`). -/
theorem nassE_on {e : P3Vec 1} (ha : 0 < e.ofLp 0) {τ₀ β₀ : ℝ} (hβ : (d : ℝ) < 2 * β₀) (U : Set (Jet 0)) :
    AssE (nL (d := d) e) (nX0 τ₀ β₀) U := by
  have E := nassE (d := d) (τ₀ := τ₀) ha hβ
  refine ⟨E.decay, fun x _ ω => by simp [nL, nsq_neg], fun x _ => ?_, E.bounds⟩
  have hpos : ∀ ω : Fin d → ℝ, e.ofLp 0 + nsq ω ≠ 0 := fun ω => by linarith [nsq_nonneg ω]
  unfold nL
  exact Real.continuous_exp.comp (continuous_const.sub (continuous_const.mul
    (Continuous.log (continuous_const.add (contDiff_nsq (n := 0)).continuous) hpos)))

/-- Assumption F for the Matérn jet on any `U`: `∂ log f` does not depend on `ϑ`, `∂² log f = 0`. -/
theorem nassF_on {e : P3Vec 1} (ha : 0 < e.ofLp 0) (τ₀ β₀ : ℝ) (U : Set (Jet 0)) :
    AssF (nL (d := d) e) (nX0 τ₀ β₀) U γ0 := by
  have F := nassF (d := d) ha τ₀ β₀
  obtain ⟨C1, h1⟩ := F.first
  refine ⟨F.order, fun ω => (contDiff_nL e ω).contDiffOn, ⟨C1, fun x _ ω => ⟨fun j => j.elim0, ?_⟩⟩,
    ⟨0, fun x _ ω => ⟨fun j => j.elim0, fun j => j.elim0, by rw [pd2_nL, abs_zero]⟩⟩, F.regular, F.grad⟩
  have := (h1 (nX0 τ₀ β₀) (nX0_mem τ₀ β₀) ω).2
  rw [pd_nL] at this ⊢; exact this

/-- **`ass:K`(i) for the Matérn `(τ, β)` jet on the paper box `nBox τl τu βl βu`** (`d < 2βl`). -/
theorem ncentAssKi_box {e : P3Vec 1} (ha : 0 < e.ofLp 0) {τl τu βl βu : ℝ}
    (hβl : (d : ℝ) < 2 * βl) :
    centAssKi (nL (d := d) e) (nBox τl τu βl βu) γ0 := by
  set a := e.ofLp 0 with hadef
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  set K₀ := 2 * (1 + 1 / a) with hK₀def
  have hK₀ : 1 ≤ K₀ := by have : 0 < 1 / a := by positivity
                          simp only [K₀]; linarith
  refine ⟨⟨βl, by linarith, fun x hx => hx.2.2.1.le⟩, ?_, ?_, ?_⟩
  · refine ⟨Real.exp τl * (a + 1) ^ (-βu), Real.exp τu * K₀ ^ βu, by positivity,
      fun x hx ω => ?_⟩
    obtain ⟨⟨hτ1, hτ2⟩, -, hβ1, hβ2⟩ := hx
    set β := x.2.2
    have hβ0 : 0 < β := by linarith
    have hs := eNorm_nonneg ω
    have hr : nsq ω = Partials19b.eNorm ω ^ 2 := (eNorm_sq ω).symm
    have hv : 0 < a + nsq ω := by linarith [nsq_nonneg ω]
    have hp : 0 < (1 + Partials19b.eNorm ω) ^ 2 := by positivity
    have hexp : Real.exp (nL (d := d) e x ω) = Real.exp x.1 * (a + nsq ω) ^ (-β) := by
      rw [Real.rpow_def_of_pos hv, ← Real.exp_add]; congr 1; simp only [nL, β, hadef]; ring
    have hpow : (1 + Partials19b.eNorm ω) ^ (-2 * β) = ((1 + Partials19b.eNorm ω) ^ 2) ^ (-β) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; push_cast; ring_nf
    rw [hexp, hpow]
    have up : a + nsq ω ≤ (a + 1) * (1 + Partials19b.eNorm ω) ^ 2 := by rw [hr]; nlinarith
    have lo : (1 + Partials19b.eNorm ω) ^ 2 ≤ K₀ * (a + nsq ω) := by rw [hr]; exact one_add_sq_le ha hs
    have he1 : Real.exp τl ≤ Real.exp x.1 := Real.exp_le_exp.2 hτ1.le
    have he2 : Real.exp x.1 ≤ Real.exp τu := Real.exp_le_exp.2 hτ2.le
    constructor
    · have h1 : (a + 1) ^ (-βu) ≤ (a + 1) ^ (-β) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      have h2 : (a + 1) ^ (-β) * ((1 + Partials19b.eNorm ω) ^ 2) ^ (-β) ≤ (a + nsq ω) ^ (-β) := by
        rw [← Real.mul_rpow (by linarith) hp.le]
        exact Real.rpow_le_rpow_of_nonpos hv up (by linarith)
      have hq : 0 ≤ ((1 + Partials19b.eNorm ω) ^ 2) ^ (-β) := by positivity
      calc Real.exp τl * (a + 1) ^ (-βu) * ((1 + Partials19b.eNorm ω) ^ 2) ^ (-β)
          ≤ Real.exp x.1 * ((a + 1) ^ (-β) * ((1 + Partials19b.eNorm ω) ^ 2) ^ (-β)) := by
            rw [mul_assoc]
            exact mul_le_mul he1 (mul_le_mul_of_nonneg_right h1 hq) (by positivity) (by positivity)
        _ ≤ Real.exp x.1 * (a + nsq ω) ^ (-β) := mul_le_mul_of_nonneg_left h2 (by positivity)
    · have h1 : K₀ ^ β ≤ K₀ ^ βu := Real.rpow_le_rpow_of_exponent_le hK₀ (by linarith)
      have h2 : (a + nsq ω) ^ (-β) ≤ K₀ ^ β * ((1 + Partials19b.eNorm ω) ^ 2) ^ (-β) := by
        have hK0 : 0 < K₀ := by linarith
        have : (a + nsq ω) ^ (-β) ≤ ((1 + Partials19b.eNorm ω) ^ 2 / K₀) ^ (-β) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) (by rw [div_le_iff₀ hK0]; linarith) (by linarith)
        refine this.trans (le_of_eq ?_)
        rw [Real.div_rpow hp.le hK0.le, Real.rpow_neg hK0.le, div_eq_mul_inv, inv_inv, mul_comm]
      have hq : 0 ≤ ((1 + Partials19b.eNorm ω) ^ 2) ^ (-β) := by positivity
      calc Real.exp x.1 * (a + nsq ω) ^ (-β) ≤ Real.exp x.1 * (K₀ ^ β * ((1 + Partials19b.eNorm ω) ^ 2) ^ (-β)) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ ≤ Real.exp τu * K₀ ^ βu * ((1 + Partials19b.eNorm ω) ^ 2) ^ (-β) := by
            rw [mul_assoc]
            exact mul_le_mul he2 (mul_le_mul_of_nonneg_right h1 hq) (by positivity) (by positivity)
  · intro x _
    have hpos : ∀ ω : Fin d → ℝ, a + nsq ω ≠ 0 := fun ω => by linarith [nsq_nonneg ω]
    have hlog : ContDiff ℝ 1 fun ω : Fin d → ℝ => Real.log (a + nsq ω) :=
      (contDiff_const.add contDiff_nsq).log hpos
    have e1 : pd (nL e) x eTau = fun _ : Fin d → ℝ => (1 : ℝ) := funext fun ω => by rw [pd_nL]; simp [eTau]
    have e2 : pd (nL e) x eBe = fun ω : Fin d → ℝ => -Real.log (a + nsq ω) := funext fun ω => by
      rw [pd_nL]; simp [eBe, a]
    refine ⟨contDiff_const.sub (contDiff_const.mul hlog), ?_, fun j => j.elim0, ?_⟩
    · rw [e1]; exact contDiff_const
    · rw [e2]; exact hlog.neg
  · obtain ⟨C₁, hC₁⟩ := (nassF (d := d) ha 0 0).grad
    refine ⟨2 * (|βl| + |βu|) * K₀ + |C₁|, fun x hx ω => ⟨?_, fun j => j.elim0, ?_⟩⟩
    · have hn := nsq_nonneg ω
      have hp : 0 < a + nsq ω := by linarith
      have hw1 := Partials19b.wEnv_nonneg 1 ω
      have hs := eNorm_nonneg ω
      have e1 : Partials19b.eNorm ω * (a + nsq ω)⁻¹ ≤ K₀ * Partials19b.wEnv 1 ω := mul_inv_le_wEnv_one ha ω
      have hb : |x.2.2| ≤ |βl| + |βu| := nBox_b hx
      have hD : HasDerivAt (fun r => x.1 - x.2.2 * Real.log (a + r)) (-(x.2.2 * (1 / (a + nsq ω)))) (nsq ω) := by
        have := (((hasDerivAt_id (nsq ω)).const_add a).log hp.ne').const_mul x.2.2 |>.const_sub x.1
        simpa using this
      have hfun : nL (d := d) e x = fun ω => (fun r => x.1 - x.2.2 * Real.log (a + r)) (nsq ω) := rfl
      rw [hfun, gradNorm_radial hD.differentiableAt, hD.deriv]
      rw [abs_neg, abs_mul, one_div, abs_of_pos (inv_pos.2 hp)]
      have h0 : 0 ≤ Partials19b.eNorm ω * (a + nsq ω)⁻¹ := by positivity
      have h1 : 2 * (|x.2.2| * (a + nsq ω)⁻¹) * Partials19b.eNorm ω ≤ 2 * (|βl| + |βu|) * (K₀ * Partials19b.wEnv 1 ω) := by
        have : 2 * (|x.2.2| * (a + nsq ω)⁻¹) * Partials19b.eNorm ω =
          2 * |x.2.2| * (Partials19b.eNorm ω * (a + nsq ω)⁻¹) := by ring
        rw [this]
        exact mul_le_mul (by linarith) e1 h0 (by positivity)
      have : 0 ≤ |C₁| * Partials19b.wEnv 1 ω := mul_nonneg (abs_nonneg _) hw1
      nlinarith
    · have hfun : (fun ω : Fin d → ℝ => pd (nL e) x eBe ω + Real.log (1 + nsq ω)) =
          fun ω => pd (nL e) (nX0 0 0) eBe ω + Real.log (1 + nsq ω) := by
        funext ω; rw [pd_nL, pd_nL]
      rw [hfun]
      have h := (hC₁ ω).2.2
      have hw1 := Partials19b.wEnv_nonneg 1 ω
      have : C₁ * Partials19b.wEnv 1 ω ≤ |C₁| * Partials19b.wEnv 1 ω :=
        mul_le_mul_of_nonneg_right (le_abs_self _) hw1
      have : 0 ≤ 2 * (|βl| + |βu|) * K₀ * Partials19b.wEnv 1 ω := mul_nonneg (by positivity) hw1
      nlinarith


/-- **`ass:K`(ii) for the Matérn `(τ, β)` jet on the paper box** (`ex:globalmatern` with `lem:bandmatern`): on every
`Θ ⊆ nBox τl τu βl βu`, `d < 2βl`, `βl < β₀ < βu`, for every `h → 0`, `h > 0`. -/
theorem ncentBandK_box (hd : 1 ≤ d) {e : P3Vec 1} (ha : 0 < e.ofLp 0) {τ₀ β₀ τl τu βl βu : ℝ}
    (hβl : (d : ℝ) < 2 * βl) (hlo : βl < β₀) (hhi : β₀ < βu) {h : ℕ → ℝ} (hh : ∀ n, 0 < h n) (htend : Tendsto h atTop (𝓝 0))
    {Θ : Set (Jet 0)} (hΘU : Θ ⊆ nBox τl τu βl βu) :
    centBandK (nL (d := d) e) (nX0 τ₀ β₀) Θ h := by
  classical
  set a := e.ofLp 0 with hadef
  set βm := βl
  set βp := βu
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


/-- **`ass:K`(iii) for the Matérn `(τ, β)` jet on the paper box**: on every `Θ ⊆ nBox τl τu βl βu` (`d < 2βl`,
`τl < τ₀ < τu`, `βl < β₀ < βu`), with the norming `Δ_h = diag(J_h)^{-1/2}`. Reduced to `ncentKiii` on
`Θ ∩ U_b`, `U_b = nUb τ₀ β₀ T (β₀ - βl)`: the points with `|β-β₀| ≤ C₀/log(1/h)` lie in `U_b` once
`log(1/h) > C₀/(β₀-βl)`. -/
theorem ncentKiii_box (hd : 1 ≤ d) {e : P3Vec 1} (ha : 0 < e.ofLp 0) {τ₀ β₀ τl τu βl βu : ℝ}
    (hτl : τl < τ₀) (hτu : τ₀ < τu) (hβl : (d : ℝ) < 2 * βl) (hlo : βl < β₀)
    {Dd : Set EE} (hDd0 : 0 < (volume (closure Dd)).toReal)
    {h : ℕ → ℝ} (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1) (htend : Tendsto h atTop (𝓝 0))
    {Θ : Set (Jet 0)} (hΘU : Θ ⊆ nBox τl τu βl βu) :
    centKiii (nL (d := d) e) (nX0 τ₀ β₀) Θ h (centDelta Dd (nL (d := d) e) (nX0 τ₀ β₀) h) := by
  intro C0 hC0
  set T := (τ₀ - τl) + (τu - τ₀) with hT
  have hε : 0 < β₀ - βl := by linarith
  have hεβ : (d : ℝ) < 2 * (β₀ - (β₀ - βl)) := by linarith
  obtain ⟨c, C1, hc, hev⟩ := ncentKiii hd ha (T := T) hε hεβ hDd0 hh hh1 htend
    (Θ := Θ ∩ nUb τ₀ β₀ T (β₀ - βl)) Set.inter_subset_right C0 hC0
  refine ⟨c, C1, hc, ?_⟩
  filter_upwards [hev, (tendsto_log_inv_atTop hh htend).eventually_gt_atTop (C0 / (β₀ - βl))] with n hn hLn
  intro v hv hδ
  refine hn v ⟨hv, ?_⟩ hδ
  obtain ⟨⟨h1, h2⟩, -, -, -⟩ := hΘU hv
  have hL0 : 0 < Real.log (1 / h n) := lt_of_le_of_lt (by positivity) hLn
  have hδ' : C0 / Real.log (1 / h n) < β₀ - βl := by
    rw [div_lt_iff₀ hL0]; rw [div_lt_iff₀ hε] at hLn; linarith
  have hb := abs_lt.1 (hδ.trans_lt hδ')
  simp only [nX0] at hb
  refine ⟨⟨by linarith, by linarith⟩, trivial, ?_, ?_⟩
  · show β₀ - (β₀ - βl) < (jetOf v).2.2; linarith
  · show (jetOf v).2.2 < β₀ + (β₀ - βl); linarith

/-- Any compact `Θ` on which `d < 2β` lies in a paper box `nBox τl τu βl βu` with `d < 2βl` around `ϑ₀ ∈ Θ`. -/
lemma exists_nBox_of_compact {Θ : Set (Jet 0)} (hΘc : IsCompact Θ) {τ₀ β₀ : ℝ} (h0 : nX0 τ₀ β₀ ∈ Θ)
    (hβΘ : ∀ x ∈ Θ, (d : ℝ) < 2 * x.2.2) :
    ∃ τl τu βl βu : ℝ, τl < τ₀ ∧ τ₀ < τu ∧ (d : ℝ) < 2 * βl ∧ βl < β₀ ∧ β₀ < βu ∧ Θ ⊆ nBox τl τu βl βu := by
  have hne : Θ.Nonempty := ⟨_, h0⟩
  obtain ⟨x1, hx1, hmin⟩ := hΘc.exists_isMinOn hne (continuous_snd.snd.continuousOn)
  obtain ⟨x2, hx2, hmax⟩ := hΘc.exists_isMaxOn hne (continuous_snd.snd.continuousOn)
  obtain ⟨y1, hy1, hmin'⟩ := hΘc.exists_isMinOn hne (continuous_fst.continuousOn)
  obtain ⟨y2, hy2, hmax'⟩ := hΘc.exists_isMaxOn hne (continuous_fst.continuousOn)
  have hm := hβΘ x1 hx1
  set βl := (x1.2.2 + (d : ℝ) / 2) / 2
  refine ⟨y1.1 - 1, y2.1 + 1, βl, x2.2.2 + 1, ?_, ?_, ?_, ?_, ?_, fun x hx => ⟨⟨?_, ?_⟩, trivial, ?_, ?_⟩⟩
  · have := hmin' h0; simp only [Set.mem_ofPred_eq, nX0] at this; linarith
  · have := hmax' h0; simp only [Set.mem_ofPred_eq, nX0] at this; linarith
  · simp only [βl]; linarith
  · have := hmin h0; simp only [Set.mem_ofPred_eq, nX0] at this; simp only [βl]; linarith
  · have := hmax h0; simp only [Set.mem_ofPred_eq, nX0] at this; linarith
  · have := hmin' hx; simp only [Set.mem_ofPred_eq] at this; linarith
  · have := hmax' hx; simp only [Set.mem_ofPred_eq] at this; linarith
  · have := hmin hx; simp only [Set.mem_ofPred_eq] at this; simp only [βl]; linarith
  · have := hmax hx; simp only [Set.mem_ofPred_eq] at this; linarith

set_option maxHeartbeats 1600000 in
/-- **`thm:grid`, unknown smoothness, global ML, Matérn `(τ, β)` jet, on the paper's box** (`ass:K`, range fixed at
its true value): `grid_paper_globalmle_unknown_box` with `Θ' = nBox τl τu βl βu` (`d < 2βl`, `τl < τ₀ < τu`,
`βl < β₀ < βu`, any widths), Assumptions E, F, G and `ass:K`(i)–(iii) all discharged. Every maximiser of the
likelihood over the compact convex neighbourhood `Θ ⊆ Θ'` of `ϑ₀` is efficient. -/
theorem grid_paper_globalmle_unknown_box_matern_paperbox (hd : 1 ≤ d) {e : P3Vec 1} (ha : 0 < e.ofLp 0)
    {τ₀ β₀ τl τu βl βu : ℝ} (hτl : τl < τ₀) (hτu : τ₀ < τu) (hβl : (d : ℝ) < 2 * βl) (hlo : βl < β₀)
    (hhi : β₀ < βu)
    {r : ℕ} (N : ℕ → ℕ) (hN : ∀ n, 0 < N n) (η0 : P3Vec r) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set EE} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0)
    (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    {Θ : Set (Jet 0)} (hΘc : IsCompact Θ) (hΘv : Convex ℝ Θ) (hΘn : Θ ∈ 𝓝 (nX0 τ₀ β₀))
    (hΘU : Θ ⊆ nBox τl τu βl βu) (nobs : ℕ → ℝ) :
    type_of% (grid_paper_globalmle_unknown_box (L := nL (d := d) e) (x₀ := nX0 τ₀ β₀) (U := nBox τl τu βl βu)
      (nassE_on ha (by linarith : (d : ℝ) < 2 * β₀) _) (nassF_on ha τ₀ β₀ _)
      (nBox_isOpen τl τu βl βu) (nBox_convex τl τu βl βu) (nX0_mem_nBox hτl hτu hlo hhi) (nL_logScale e)
      (ncentAssKi_box ha hβl) hd N hN η0 h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid
      (nhG_seq hd ha (by linarith : (d : ℝ) < 2 * β₀) hDd0 hh hh1 htend)
      (nhG2 hd ha (by linarith : (d : ℝ) < 2 * β₀) hDd0 hh htend) (gram2_posDef hd (by linarith))
      hΘc hΘv hΘn hΘU (ncentBandK_box hd ha hβl hlo hhi hh htend hΘU)
      (ncentKiii_box hd ha hτl hτu hβl hlo hDd0 hh hh1 htend hΘU) nobs) :=
  grid_paper_globalmle_unknown_box (L := nL (d := d) e) (x₀ := nX0 τ₀ β₀) (U := nBox τl τu βl βu)
      (nassE_on ha (by linarith : (d : ℝ) < 2 * β₀) _) (nassF_on ha τ₀ β₀ _)
      (nBox_isOpen τl τu βl βu) (nBox_convex τl τu βl βu) (nX0_mem_nBox hτl hτu hlo hhi) (nL_logScale e)
      (ncentAssKi_box ha hβl) hd N hN η0 h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid
      (nhG_seq hd ha (by linarith : (d : ℝ) < 2 * β₀) hDd0 hh hh1 htend)
      (nhG2 hd ha (by linarith : (d : ℝ) < 2 * β₀) hDd0 hh htend) (gram2_posDef hd (by linarith))
      hΘc hΘv hΘn hΘU (ncentBandK_box hd ha hβl hlo hhi hh htend hΘU)
      (ncentKiii_box hd ha hτl hτu hβl hlo hDd0 hh hh1 htend hΘU) nobs

end MLEJets.Bridge.MaternNuisD3

namespace MLEJets.Bridge

open Set GaussianLean.L2Compression MLEJets.Partials19b
open MLEJets.Bridge.MaternNuisD3 MLEJets.Bridge.MaternGrid GaussianLean.MaternKernel MLEJets.Bridge.MaternC5b

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {d : ℕ}

local notation "EE" => EuclideanSpace ℝ (Fin d)

variable {τ₀ β₀ : ℝ} {c η0 ηs : P3Vec 1} {ρ ρ' : ℝ}

set_option maxHeartbeats 1600000 in
/-- **Main-text `thm:grid`, Matérn `1 ≤ d ≤ 3`, all clauses**, clause 4 on the paper's box
`Θ' = (τl, τu) × (βl, βu)`, `d < 2βl` (`ass:K`, `source/part3.tex` l. 689), with `ass:K`(i)–(iii) discharged
(`ncentAssKi_box`, `ncentBandK_box`, `ncentKiii_box`). Clause 4 keeps the range fixed at the truth. -/
theorem matern_thm_grid_all_KKbox (hd : 1 ≤ d) (hd3 : d ≤ 3) (hβ : (d : ℝ) < 2 * β₀) (hρ0 : 0 < ρ)
    (hρ : ρ < ρ') (hc : ρ' < c.ofLp 0) (hη0 : η0 ∈ Metric.closedBall c ρ) (hηs : ηs ∈ Metric.closedBall c ρ)
    (N : ℕ → ℕ) (hN : ∀ n, 0 < N n) (noise : Option (Fin (0 + 2))) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set EE} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    (hcl : Dd ⊆ closure (interior Dd))
    -- atoms (data)
    (A : P3Atoms (0 + 2) 1 (centNuisCov (nassHSU (τ₀ := τ₀) hd3 hβ hρ hc hη0).toAssHS (nU_isOpen β₀)
      (nU_convex β₀) (nX0_mem τ₀ β₀) N (centDelta Dd (nL η0) (nX0 τ₀ β₀) h) noise h m
      (centDelta_pos ((nassHSU (τ₀ := τ₀) hd3 hβ hρ hc hη0).F η0 (nassHSU (τ₀ := τ₀) hd3 hβ hρ hc hη0).η0_mem)
        hd hh hh1 hDd0 (nhG_seq hd (pos_of_mem_H hρ hc hη0) hβ hDd0 hh hh1 htend)) hh hh1 hm).toCovData.N)
    (As : P3Atoms (0 + 1) 1 N) (nobs : ℕ → ℝ)
    (A5 : P3Atoms (0 + 2) 1 (centNuisCov (nassHS (τ₀ := τ₀) hd3 hβ hρ hc hη0) (nU_isOpen β₀) (nU_convex β₀)
      (nX0_mem τ₀ β₀) N (centDelta Dd (nL ηs) (nX0 τ₀ β₀) h) noise h m
      (centDelta_pos ((nassHS (τ₀ := τ₀) hd3 hβ hρ hc hη0).F ηs hηs) hd hh hh1 hDd0
        (nhG_seq hd (pos_of_mem_H hρ hc hηs) hβ hDd0 hh hh1 htend)) hh hh1 hm).toCovData.N)
    -- the known-`ν` ML box (procedure)
    {lo hi : Fin (0 + 1) → ℝ} (hL : τ₀ - 1 < lo 0) (hlo : lo 0 < τ₀) (hhi : τ₀ < hi 0) (hR : hi 0 < τ₀ + 1)
    -- the companion 5(b) pilot tuning (procedure)
    {hiβ : ℝ} (hhiβ : β₀ < hiβ) {η : ℝ} (hη1 : (d : ℝ) / (8 * β₀) < η)
    (hη2 : η < min (1 / 2) (1 - d / (4 * min (C5b.gam1 (fun _ : Fin (0 + 1) => (0 : ℝ)) 2) 2)))
    -- the unknown-`ν` global ML box
    {τl τu βl βu : ℝ} (hτl : τl < τ₀) (hτu : τ₀ < τu) (hβl : (d : ℝ) < 2 * βl) (hβlo : βl < β₀) (hβhi : β₀ < βu)
    {Θ : Set (Jet 0)} (hΘc : IsCompact Θ) (hΘv : Convex ℝ Θ) (hΘn : Θ ∈ 𝓝 (nX0 τ₀ β₀))
    (hΘU : Θ ⊆ nBox τl τu βl βu) :
    type_of% (grid_paper_F_unified_matern_ML hd hd3 hβ hρ0 hρ hc hη0 N hN noise h m hh hh1 hm htend hDm hDd hDd0
      hDf hgrid A As nobs hL hlo hhi hR) ∧
    type_of% (grid_paper_F_unified_matern_companion_paperD hd hd3 hβ hρ hc hη0 N hN noise h m hh hh1 hm htend
      hDm hDd hDd0 hDf hgrid A As nobs hcl) ∧
    type_of% (grid_paper_F_unknown_companion5b_matern_mB_paper hd hd3 hβ hρ hc hη0 hηs N noise h m hh hh1 hm
      htend hDm hDd hDd0 hDf hgrid hcl A5 hhiβ hη1 hη2) ∧
    type_of% (grid_paper_globalmle_unknown_box_matern_paperbox hd (pos_of_mem_H hρ hc hη0) hτl hτu hβl hβlo hβhi N hN η0 h m hh
      hh1 hm htend hDm hDd hDd0 hDf hgrid hΘc hΘv hΘn hΘU nobs) :=
  ⟨grid_paper_F_unified_matern_ML hd hd3 hβ hρ0 hρ hc hη0 N hN noise h m hh hh1 hm htend hDm hDd hDd0
      hDf hgrid A As nobs hL hlo hhi hR,
    grid_paper_F_unified_matern_companion_paperD hd hd3 hβ hρ hc hη0 N hN noise h m hh hh1 hm htend
      hDm hDd hDd0 hDf hgrid A As nobs hcl,
    grid_paper_F_unknown_companion5b_matern_mB_paper hd hd3 hβ hρ hc hη0 hηs N noise h m hh hh1 hm
      htend hDm hDd hDd0 hDf hgrid hcl A5 hhiβ hη1 hη2,
    grid_paper_globalmle_unknown_box_matern_paperbox hd (pos_of_mem_H hρ hc hη0) hτl hτu hβl hβlo hβhi N hN η0 h m hh
      hh1 hm htend hDm hDd hDd0 hDf hgrid hΘc hΘv hΘn hΘU nobs⟩

end MLEJets.Bridge
