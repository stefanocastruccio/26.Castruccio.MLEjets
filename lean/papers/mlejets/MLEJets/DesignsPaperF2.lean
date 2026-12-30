import MLEJets.DesignsLocal

/-!
# Main-text `thm:designs` from the paper's assumptions only

Removes from `designs_paper_F` the hypotheses that are not the paper's:

* the van Trees regularity of the curve `x ↦ f_{θ₀+xe_J}` at every `x ∈ ℝ` (`hFd` global, `hFdm`, `hFdc`, `hdom`,
  `hlip`): now `hFd` only for `|x| ≤ δ₀` (`ass:score`(a): `log f` is `C²` on a neighbourhood of `θ₀`); measurability,
  continuity in `x`, domination and the Lipschitz bound are derived from `ass:score`(a)/`ass:regjet` on the
  neighbourhood (`curveReg_of_paper`) and `designs_iii_local`;
* `hseven` (score symbols even): derived from the evenness of every spectral density (`ass:ellip`);
* `hDs`, `hFds` (the encodings `DrE`, `Fd/f₀` of `∂_θ log f` at `θ₀` agree with `s`): derived from the definitions
  `s_b = ∂_{θ_b} log f` (`ass:regjet`), `DrE = ∂_u(f_u/f₀ - 1)` and `Fd = ∂_x f_{θ₀+xe_J}`;
* `hdrm`, `hdri` (measurability/integrability of `DrE` at every nuisance value): the information at `η₀` only reads
  `DrE` at `η₀`, so `DrE` is replaced by its value at `η₀` (`ass:regjet`: no nuisance coordinates).

**`designs_paper_F2`**: hypotheses `ass:ellip` (`hE`, `hFeven`), `ass:score`(a) + `ass:regjet` (`hS`, `hsD`, `hFd`,
`hU`), the proviso of (ii) (`hlow`, `hgram`), `ass:design` (in the conclusions), the encoding `hDrE`, and the design
data. **`designs_matern_F2`**: the Matérn witness.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.Part1Lower

open Filter Topology MeasureTheory Set GaussianLean GaussianLean.R1 GaussianLean.Taper Metric

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- `submodel_of_paper` with the derivative `Fd` of the curve assumed only for `|x| ≤ δ₀`. -/
theorem submodel_of_paper_local (C : Bridge.P1CovData q N d) (J : Fin q) (hpos : ∀ n u η ω, 0 < C.F n u η ω)
    {β : ℝ} (hE : AssEllipP d C.f0 β) {Fd S2 : ℕ → ℝ → E → ℝ}
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hFd : ∀ n x, |x| ≤ δ₀ → ∀ ω, HasDerivAt (fun t => C.F n (t • Pi.single J 1) C.η0 ω) (Fd n x ω) x) (hU : AssUnifCurve C J Fd S2 δ₀) {A : ℝ} (hA : 0 < A)
    (hlim : ∀ η > 0, ∃ R : ℝ, ∀ n (ω : E), R ≤ ‖ω‖ → ‖ω‖ ^ d * (Fd n 0 ω / C.f0 ω) ^ 2 ≤ A + η) :
    (∃ Cf Mf : ℝ, ∀ n x, |x| ≤ δ₀ → DensityRatio (fCurve C J n x) Cf Mf) ∧
    (∀ R : ℝ, ∀ η > 0, ∃ ρ : ℝ, ∀ n x, |x| ≤ δ₀ → ∀ ω ζ : E, ρ ≤ ‖ω‖ → ‖ζ‖ ≤ R →
      fCurve C J n x ω ≤ (1 + η) * fCurve C J n x (ω + ζ)) ∧
    (∃ B : ℝ, ∀ n x, |x| ≤ δ₀ → ∀ ω, |Fd n x ω / fCurve C J n x ω| ≤ B) ∧
    (∀ η > 0, ∃ δ > 0, ∃ ρ : ℝ, ∀ n x, |x| ≤ δ → ∀ ω : E, ρ ≤ ‖ω‖ →
      (Fd n x ω / fCurve C J n x ω) ^ 2 ≤ (A + η) * ‖ω‖ ^ (-(d : ℝ))) := by
  obtain ⟨Cs, hCs⟩ := hU.score
  set Cs' := max Cs 0
  have hd2 : (0 : ℝ) ≤ (d : ℝ) / 2 := by positivity
  have hsb : ∀ n x, |x| ≤ δ₀ → ∀ ω, |Fd n x ω / fCurve C J n x ω| ≤ Cs' := fun n x hx ω => by
    refine (hCs n x hx ω).trans ?_
    calc Cs * wP ((d : ℝ) / 2) ω ≤ Cs' * wP ((d : ℝ) / 2) ω :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by unfold wP; positivity)
      _ ≤ Cs' * 1 := mul_le_mul_of_nonneg_left (wP_le_one hd2 ω) (le_max_right _ _)
      _ = Cs' := mul_one _
  have hmem : ∀ x, |x| ≤ δ₀ → x ∈ Icc (-δ₀) δ₀ := fun x hx => abs_le.1 hx
  have hIcc : ∀ x ∈ Icc (-δ₀) δ₀, |x| ≤ δ₀ := fun x hx => abs_le.2 hx
  refine ⟨?_, ?_, ⟨Cs', hsb⟩, ?_⟩
  · -- `f_x ≍ f₀` uniformly, then Peetre
    obtain ⟨c, Cu, hc, hb⟩ := hE.bounds
    set K := Cs' * δ₀
    have hlog : ∀ n x, |x| ≤ δ₀ → ∀ ω,
        |Real.log (fCurve C J n x ω) - Real.log (C.f0 ω)| ≤ K := fun n x hx ω => by
      have hmv := (convex_Icc (-δ₀) δ₀).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun t => Real.log (fCurve C J n t ω)) (f' := fun t => Fd n t ω / fCurve C J n t ω)
        (fun t ht => ((hFd n t (hIcc t ht) ω).log (hpos _ _ _ _).ne').hasDerivWithinAt)
        (fun t ht => by rw [Real.norm_eq_abs]; exact hsb n t (hIcc t ht) ω)
        (hmem 0 (by simp [hδ₀.le])) (hmem x hx)
      simp only [fCurve_zero, Real.norm_eq_abs, sub_zero] at hmv
      exact hmv.trans (mul_le_mul_of_nonneg_left hx (le_max_right _ _))
    have hrep : ∀ n x ω, fCurve C J n x ω =
        C.f0 ω * Real.exp (Real.log (fCurve C J n x ω) - Real.log (C.f0 ω)) := fun n x ω => by
      rw [Real.exp_sub, Real.exp_log (hpos _ _ _ _), Real.exp_log (hE.pos ω), mul_div_cancel₀ _ (hE.pos ω).ne']
    have hβ : 0 ≤ 2 * β := by have := hE.beta; have : (0 : ℝ) ≤ d := by positivity
                              linarith
    refine ⟨Cu * Real.exp K / (c * Real.exp (-K)), 2 * β, fun n x hx => ⟨fun ω => hpos _ _ _ _,
      C.F_meas _ _ _, hβ, fun ω η => ?_⟩⟩
    refine peetre_upper (by positivity) hβ (fun ω => ?_) (fun ω => ?_) ω η
    · rw [hrep n x ω]
      have h1 := (abs_le.1 (hlog n x hx ω)).1
      have h2 : Real.exp (-K) ≤ Real.exp (Real.log (fCurve C J n x ω) - Real.log (C.f0 ω)) :=
        Real.exp_le_exp.2 h1
      calc c * Real.exp (-K) * (1 + ‖ω‖) ^ (-(2 * β)) = c * (1 + ‖ω‖) ^ (-(2 * β)) * Real.exp (-K) := by ring
        _ ≤ C.f0 ω * Real.exp (Real.log (fCurve C J n x ω) - Real.log (C.f0 ω)) :=
            mul_le_mul (hb ω).1 h2 (by positivity) (hE.pos ω).le
    · rw [hrep n x ω]
      have h1 := (abs_le.1 (hlog n x hx ω)).2
      have h2 : Real.exp (Real.log (fCurve C J n x ω) - Real.log (C.f0 ω)) ≤ Real.exp K :=
        Real.exp_le_exp.2 h1
      calc C.f0 ω * Real.exp (Real.log (fCurve C J n x ω) - Real.log (C.f0 ω))
          ≤ Cu * (1 + ‖ω‖) ^ (-(2 * β)) * Real.exp K := mul_le_mul (hb ω).2 h2 (by positivity)
            ((hE.pos ω).le.trans (hb ω).2)
        _ = Cu * Real.exp K * (1 + ‖ω‖) ^ (-(2 * β)) := by ring
  · intro R η hη
    obtain ⟨Cg, hCg⟩ := hU.logGrad
    obtain ⟨ρ, hρ⟩ := slow_of_logGrad_unif (d := d) Cg (R := max R 1) (by positivity) hη
    exact ⟨ρ, fun n x hx ω ζ hω hζ => hρ (fCurve C J n x) (hpos _ _ _) (hU.ωdiff n x hx) (hCg n x hx) ω ζ hω
      (hζ.trans (le_max_left _ _))⟩
  · intro η hη
    obtain ⟨C2, hC2⟩ := hU.score2
    set C2' := max C2 0 + 1
    have hC2' : 0 < C2' := by positivity
    obtain ⟨R₁, hR₁⟩ := hlim (η / 2) (by positivity)
    set a := Real.sqrt (A + η / 2)
    set b := Real.sqrt (A + η)
    have hab : a < b := Real.sqrt_lt_sqrt (by positivity) (by linarith)
    refine ⟨min δ₀ ((b - a) / C2'), lt_min hδ₀ (div_pos (by linarith) hC2'), max R₁ 1,
      fun n x hx ω hω => ?_⟩
    have hxδ₀ : |x| ≤ δ₀ := hx.trans (min_le_left _ _)
    have hxg : C2' * |x| ≤ b - a := by
      have := hx.trans (min_le_right _ _)
      rw [le_div_iff₀ hC2'] at this; linarith
    set r := ‖ω‖
    have hr1 : 1 ≤ r := (le_max_right _ _).trans hω
    have hr0 : 0 < r := by linarith
    set t := r ^ ((d : ℝ) / 2)
    have ht0 : 0 < t := Real.rpow_pos_of_pos hr0 _
    have ht2 : t ^ 2 = r ^ d := by
      rw [← Real.rpow_natCast t, ← Real.rpow_mul hr0.le, ← Real.rpow_natCast r]; congr 1; push_cast; ring
    -- Lipschitz in `x` of the score
    set w := wP ((d : ℝ) / 2) ω
    have hw0 : 0 ≤ w := by unfold w wP; positivity
    have hw1 : w ≤ 1 := wP_le_one hd2 ω
    have hwt : w * t ≤ 1 := by
      have h := wP_le_rpow_neg hd2 hr0 (ω := ω)
      have : r ^ (-((d : ℝ) / 2)) * t = 1 := by
        rw [← Real.rpow_add hr0]; simp
      nlinarith
    have hlip : |Fd n x ω / fCurve C J n x ω - Fd n 0 ω / C.f0 ω| ≤ C2' * w * |x| := by
      have hmv := (convex_Icc (-δ₀) δ₀).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun t => Fd n t ω / fCurve C J n t ω) (f' := fun t => S2 n t ω) (C := C2' * w)
        (fun t ht => (hU.hasDeriv2 n t (hIcc t ht) ω).hasDerivWithinAt)
        (fun t ht => by
          rw [Real.norm_eq_abs]
          refine (hC2 n t (hIcc t ht) ω).trans ?_
          exact mul_le_mul_of_nonneg_right (by linarith [le_max_left C2 0]) hw0)
        (hmem 0 (by simp [hδ₀.le])) (hmem x hxδ₀)
      simp only [fCurve_zero, Real.norm_eq_abs, sub_zero] at hmv
      exact hmv
    set s0 := Fd n 0 ω / C.f0 ω
    set sx := Fd n x ω / fCurve C J n x ω
    have h0 : (t * s0) ^ 2 ≤ a ^ 2 := by
      rw [Real.sq_sqrt (by positivity), mul_pow, ht2]
      exact hR₁ n ω ((le_max_left _ _).trans hω)
    have h0' : |t * s0| ≤ a := abs_le_of_sq_le_sq' h0 (Real.sqrt_nonneg _) |>.elim
      (fun h1 h2 => abs_le.2 ⟨h1, h2⟩)
    have hdiff : |t * sx - t * s0| ≤ b - a := by
      rw [← mul_sub, abs_mul, abs_of_pos ht0]
      calc t * |sx - s0| ≤ t * (C2' * w * |x|) := mul_le_mul_of_nonneg_left hlip ht0.le
        _ = C2' * |x| * (w * t) := by ring
        _ ≤ C2' * |x| * 1 := mul_le_mul_of_nonneg_left hwt (by positivity)
        _ ≤ b - a := by linarith
    have hbx : |t * sx| ≤ b := by
      have := abs_sub_abs_le_abs_sub (t * sx) (t * s0)
      linarith
    have hsq : (t * sx) ^ 2 ≤ A + η := by
      have := sq_le_sq' (abs_le.1 hbx).1 (abs_le.1 hbx).2
      rwa [Real.sq_sqrt (by positivity)] at this
    rw [Real.rpow_neg hr0.le, Real.rpow_natCast, ← ht2, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    calc sx ^ 2 * t ^ 2 = (t * sx) ^ 2 := by ring
      _ ≤ A + η := hsq


/-- `f_x ≤ e^{C_sδ₀}f₀` on `|x| ≤ δ₀` when `|∂_x log f_x| ≤ C_s` there. -/
lemma fCurve_le_exp (C : Bridge.P1CovData q N d) (J : Fin q) (hpos : ∀ n u η ω, 0 < C.F n u η ω)
    {Fd : ℕ → ℝ → E → ℝ} {δ₀ : ℝ} (hδ₀ : 0 ≤ δ₀)
    (hFd : ∀ n x, |x| ≤ δ₀ → ∀ ω, HasDerivAt (fun t => C.F n (t • Pi.single J 1) C.η0 ω) (Fd n x ω) x)
    {Cs : ℝ} (hsb : ∀ n x, |x| ≤ δ₀ → ∀ ω, |Fd n x ω / fCurve C J n x ω| ≤ Cs) :
    ∀ n x, |x| ≤ δ₀ → ∀ ω, fCurve C J n x ω ≤ Real.exp (Cs * δ₀) * C.f0 ω := by
  intro n x hx ω
  have h0 : |(0 : ℝ)| ≤ δ₀ := by rw [abs_zero]; exact hδ₀
  have hmv := (convex_Icc (-δ₀) δ₀).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun t => Real.log (fCurve C J n t ω)) (f' := fun t => Fd n t ω / fCurve C J n t ω)
    (fun t ht => ((hFd n t (abs_le.2 ht) ω).log (hpos _ _ _ _).ne').hasDerivWithinAt)
    (fun t ht => by rw [Real.norm_eq_abs]; exact hsb n t (abs_le.2 ht) ω) (abs_le.1 h0) (abs_le.1 hx)
  simp only [fCurve_zero, Real.norm_eq_abs, sub_zero] at hmv
  have hCs : 0 ≤ Cs := (abs_nonneg _).trans (hsb n 0 h0 ω)
  have h1 : Real.log (fCurve C J n x ω) ≤ Real.log (C.f0 ω) + Cs * δ₀ := by
    have := (abs_le.1 hmv).2
    nlinarith [mul_le_mul_of_nonneg_left hx hCs]
  calc fCurve C J n x ω = Real.exp (Real.log (fCurve C J n x ω)) := (Real.exp_log (hpos _ _ _ _)).symm
    _ ≤ Real.exp (Real.log (C.f0 ω) + Cs * δ₀) := Real.exp_le_exp.2 h1
    _ = Real.exp (Cs * δ₀) * C.f0 ω := by rw [Real.exp_add, Real.exp_log (C.f0_pos ω), mul_comm]

/-- A pointwise derivative of the curve is a measurable function of `ω` (limit of difference quotients). -/
lemma measurable_curveDeriv (C : Bridge.P1CovData q N d) (J : Fin q) {g : E → ℝ} {n : ℕ} {x : ℝ}
    (h : ∀ ω, HasDerivAt (fun t => C.F n (t • Pi.single J 1) C.η0 ω) (g ω) x) : Measurable g := by
  have hu : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat, Eventually.of_forall fun k =>
      Set.mem_compl_singleton_iff.2 (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1)).ne'⟩
  refine measurable_of_tendsto_metrizable (f := fun k ω => (1 / ((k : ℝ) + 1))⁻¹ •
    (C.F n ((x + 1 / ((k : ℝ) + 1)) • Pi.single J 1) C.η0 ω - C.F n (x • Pi.single J 1) C.η0 ω))
    (fun k => by
      exact ((C.F_meas n ((x + 1 / ((k : ℝ) + 1)) • Pi.single J 1) C.η0).sub
        (C.F_meas n (x • Pi.single J 1) C.η0)).const_smul ((1 / ((k : ℝ) + 1))⁻¹))
    (tendsto_pi_nhds.2 fun ω => (hasDerivAt_iff_tendsto_slope_zero.1 (h ω)).comp hu)

/-- **The van Trees regularity of the curve on `|x| ≤ δ₀` from `ass:score`(a)/`ass:regjet`**: `Fd x` measurable,
`x ↦ Fd x ω` continuous on `[-δ₀, δ₀]`, and `|Fd x| ≤ C e^{Cδ₀} f₀` (integrable) there. -/
theorem curveReg_of_paper (C : Bridge.P1CovData q N d) (J : Fin q) (hpos : ∀ n u η ω, 0 < C.F n u η ω)
    {Fd S2 : ℕ → ℝ → E → ℝ} {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hFd : ∀ n x, |x| ≤ δ₀ → ∀ ω, HasDerivAt (fun t => C.F n (t • Pi.single J 1) C.η0 ω) (Fd n x ω) x)
    (hU : AssUnifCurve C J Fd S2 δ₀) :
    (∀ n x, |x| ≤ δ₀ → Measurable (Fd n x)) ∧
    (∀ n ω, ContinuousOn (fun x => Fd n x ω) (Icc (-δ₀) δ₀)) ∧
    (∀ n, ∃ B : E → ℝ, Integrable B ∧ ∀ x, |x| ≤ δ₀ → ∀ ω, |Fd n x ω| ≤ B ω) := by
  refine ⟨fun n x hx => measurable_curveDeriv C J (hFd n x hx), fun n ω => ?_, fun n => ?_⟩
  · have h1 : ContinuousOn (fun x => Fd n x ω / fCurve C J n x ω) (Icc (-δ₀) δ₀) := fun x hx =>
      (hU.hasDeriv2 n x (abs_le.2 hx) ω).continuousAt.continuousWithinAt
    have h2 : ContinuousOn (fun x => fCurve C J n x ω) (Icc (-δ₀) δ₀) := fun x hx =>
      (hFd n x (abs_le.2 hx) ω).continuousAt.continuousWithinAt
    exact (h1.mul h2).congr fun x _ => (div_mul_cancel₀ _ (hpos _ _ _ _).ne').symm
  · obtain ⟨Cs, hCs⟩ := hU.score
    set Cs' := max Cs 0
    have hd2 : (0 : ℝ) ≤ (d : ℝ) / 2 := by positivity
    have hsb : ∀ n x, |x| ≤ δ₀ → ∀ ω, |Fd n x ω / fCurve C J n x ω| ≤ Cs' := fun n x hx ω => by
      refine (hCs n x hx ω).trans ?_
      calc Cs * wP ((d : ℝ) / 2) ω ≤ Cs' * wP ((d : ℝ) / 2) ω :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (by unfold wP; positivity)
        _ ≤ Cs' * 1 := mul_le_mul_of_nonneg_left (wP_le_one hd2 ω) (le_max_right _ _)
        _ = Cs' := mul_one _
    have hle := fCurve_le_exp C J hpos hδ₀.le hFd hsb
    refine ⟨fun ω => Cs' * (Real.exp (Cs' * δ₀) * C.f0 ω), (C.f0_int.const_mul _).const_mul _,
      fun x hx ω => ?_⟩
    have hf := hpos n (x • Pi.single J 1) C.η0 ω
    have e : Fd n x ω = Fd n x ω / fCurve C J n x ω * fCurve C J n x ω := (div_mul_cancel₀ _ hf.ne').symm
    rw [e, abs_mul, abs_of_pos hf]
    exact mul_le_mul (hsb n x hx ω) (hle n x hx ω) hf.le (le_max_right _ _)

/-- `∂_t log F(te_b) = v` at `0` ⟹ `∂_t F(te_b) = f₀v` at `0`. -/
lemma hasDerivAt_curve_of_log (C : Bridge.P1CovData q N d) (hpos : ∀ n u η ω, 0 < C.F n u η ω) {b : Fin q}
    {n : ℕ} {ω : E} {v : ℝ} (h : HasDerivAt (fun t : ℝ => Real.log (C.F n (t • Pi.single b 1) C.η0 ω)) v (0 : ℝ)) :
    HasDerivAt (fun t : ℝ => C.F n (t • Pi.single b 1) C.η0 ω) (C.f0 ω * v) (0 : ℝ) := by
  have h2 := h.exp
  have e : (fun t : ℝ => Real.exp (Real.log (C.F n (t • Pi.single b 1) C.η0 ω))) =
      fun t => C.F n (t • Pi.single b 1) C.η0 ω := funext fun t => Real.exp_log (hpos _ _ _ _)
  rw [e] at h2
  rwa [Real.exp_log (hpos _ _ _ _), zero_smul, C.F_zero] at h2

lemma hasDerivAt_line_of_fderiv (C : Bridge.P1CovData q N d) {b : Fin q} {n : ℕ} {ω : E}
    {L : (Fin q → ℝ) →L[ℝ] ℝ} (hL : HasFDerivAt (fun u => C.F n u C.η0 ω / C.f0 ω - 1) L 0) :
    HasDerivAt (fun t : ℝ => C.F n (t • Pi.single b 1) C.η0 ω / C.f0 ω - 1) (L (Pi.single b 1)) (0 : ℝ) := by
  have hl : HasDerivAt (fun t : ℝ => t • (Pi.single b 1 : Fin q → ℝ)) (Pi.single b 1) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const (Pi.single b 1 : Fin q → ℝ)
  exact hL.comp_hasDerivAt_of_eq 0 hl (by rw [zero_smul])

/-- **The two encodings of the score agree**: if `L = ∂_u(f_u/f₀ - 1)` at `0` and `v = ∂_{θ_b} log f` at `θ₀`,
then `L e_b = v`. -/
lemma fderiv_single_eq_of_log (C : Bridge.P1CovData q N d) (hpos : ∀ n u η ω, 0 < C.F n u η ω) {b : Fin q}
    {n : ℕ} {ω : E} {v : ℝ} {L : (Fin q → ℝ) →L[ℝ] ℝ}
    (hL : HasFDerivAt (fun u => C.F n u C.η0 ω / C.f0 ω - 1) L 0)
    (h : HasDerivAt (fun t : ℝ => Real.log (C.F n (t • Pi.single b 1) C.η0 ω)) v (0 : ℝ)) : L (Pi.single b 1) = v := by
  have h2 := ((hasDerivAt_curve_of_log C hpos h).div_const (C.f0 ω)).sub_const 1
  rw [mul_div_cancel_left₀ _ (C.f0_pos ω).ne'] at h2
  exact (hasDerivAt_line_of_fderiv C hL).unique h2

/-- Conversely, `L = ∂_u(f_u/f₀ - 1)` at `0` gives `∂_{θ_b} log f = L e_b` at `θ₀`. -/
lemma log_hasDerivAt_of_fderiv (C : Bridge.P1CovData q N d) (hpos : ∀ n u η ω, 0 < C.F n u η ω) {b : Fin q}
    {n : ℕ} {ω : E} {L : (Fin q → ℝ) →L[ℝ] ℝ}
    (hL : HasFDerivAt (fun u => C.F n u C.η0 ω / C.f0 ω - 1) L 0) :
    HasDerivAt (fun t : ℝ => Real.log (C.F n (t • Pi.single b 1) C.η0 ω)) (L (Pi.single b 1)) (0 : ℝ) := by
  have h1 := ((hasDerivAt_line_of_fderiv C (b := b) hL).add_const 1).const_mul (C.f0 ω)
  have h2 : HasDerivAt (fun t : ℝ => C.F n (t • Pi.single b 1) C.η0 ω) (C.f0 ω * L (Pi.single b 1)) (0 : ℝ) :=
    h1.congr_of_eventuallyEq (Eventually.of_forall fun t => by
      simp only [sub_add_cancel]; field_simp [(C.f0_pos ω).ne'])
  have h3 := h2.log (hpos _ _ _ _).ne'
  rwa [zero_smul, C.F_zero, mul_div_cancel_left₀ _ (C.f0_pos ω).ne'] at h3

/-- **Score symbols are even** when every spectral density is even (`ass:ellip`). -/
lemma score_even_of_even (C : Bridge.P1CovData q N d) {s : Fin q → E → ℝ}
    (hsD : ∀ n b ω, HasDerivAt (fun t : ℝ => Real.log (C.F n (t • Pi.single b 1) C.η0 ω)) (s b ω) (0 : ℝ))
    (hFeven : ∀ n u ω, C.F n u C.η0 (-ω) = C.F n u C.η0 ω) (b : Fin q) (ω : E) : s b (-ω) = s b ω := by
  have h := hsD 0 b (-ω)
  simp only [hFeven] at h
  exact h.unique (hsD 0 b ω)

/-- The information at `η₀` only reads the derivative symbols at `η₀`. -/
lemma info_freeze (C : Bridge.P1CovData q N d) (hx : ∀ n, Function.Injective (C.x n))
    (hpos : ∀ n u η ω, 0 < C.F n u η ω) (DrE : ℕ → (Fin q → ℝ) → N → E → ((Fin q → ℝ) →L[ℝ] ℝ)) (n : ℕ) :
    (C.toCovData hx hpos (fun n u _ ω => DrE n u C.η0 ω)).info n C.η0 = (C.toCovData hx hpos DrE).info n C.η0 :=
  rfl

set_option maxHeartbeats 2000000 in
/-- **Main-text `thm:designs` (i)–(iii) from the paper's assumptions only.**
* `ass:ellip`: `hE` (truth: power-law bounds, even, continuous) and `hFeven` (every spectral density even);
* `ass:score`(a) at the truth + `ass:regjet`: `hS` (envelopes, slow variation, `s_a² ~ A_a|ω|^{-2γ_a}`), with
  `hsD`: `s_b = ∂_{θ_b} log f` at `θ₀`; `hγJ`, `hlow`: the orders (`θ_J` at the boundary order, the others below);
* `ass:score`(a) on the neighbourhood + the uniformity clause of `ass:regjet` (for (iii)): `hFd` (`x ↦ f_{θ₀+xe_J}`
  differentiable for `|x| ≤ δ₀`), `hU`;
* the proviso of (ii) at the boundary order ("cannot be confused with it asymptotically"): `hgram`;
* `ass:design`: the hypothesis `AssDesign D C.x` of the design clauses; `D` bounded, `|∂D| = 0`, `|D̄| > 0`,
  `n` distinct points of `D`;
* encoding: `hDrE` (`DrE = ∂_u(f_u/f₀ - 1)` at `0`), `τ` the leading term (`s_τ ≡ 1`). -/
theorem designs_paper_F2 (hd : 0 < d) (J : Fin q) {s : Fin q → E → ℝ} {γ Acoef : Fin q → ℝ}
    (C : Bridge.P1CovData q N d) {β : ℝ} (hE : AssEllipP d C.f0 β) (hS : AssScoreRegjet d q C.f0 s γ Acoef)
    (hγJ : γ J = (d : ℝ) / 2) (hlow : ∀ a, a ≠ J → γ a < (d : ℝ) / 2)
    (hgram : ∃ cG > 0, ∀ᶠ K in atTop, ∀ x : {i : Fin q // i ≠ J} → ℝ,
      cG * (x ⬝ᵥ x) ≤ ∫ ω in (closedAnnulus 1 K : Set E), (∑ i, x i * (s i ω / bPaper s i K)) ^ 2)
    (hx : ∀ n, Function.Injective (C.x n)) (hpos : ∀ n u η ω, 0 < C.F n u η ω)
    (hFeven : ∀ n u ω, C.F n u C.η0 (-ω) = C.F n u C.η0 ω)
    (hsD : ∀ n b ω, HasDerivAt (fun t : ℝ => Real.log (C.F n (t • Pi.single b 1) C.η0 ω)) (s b ω) (0 : ℝ))
    {DrE : ℕ → (Fin q → ℝ) → N → E → ((Fin q → ℝ) →L[ℝ] ℝ)}
    (hDrE : ∀ n ω, HasFDerivAt (fun u => C.F n u C.η0 ω / C.f0 ω - 1) (DrE n 0 C.η0 ω) 0)
    {D : Set E} (hD : Bornology.IsBounded D) (hfr : volume (frontier D) = 0)
    (hvol : 0 < (volume (closure D)).toReal) (hKn : ∀ n, C.K n = n) (hxD : ∀ n j, C.x n j ∈ D)
    (τ : Fin q) (hτ : ∀ ω, s τ ω = 1)
    -- (iii)
    {Fd S2 : ℕ → ℝ → E → ℝ} {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hFd : ∀ n x, |x| ≤ δ₀ → ∀ ω, HasDerivAt (fun t => C.F n (t • Pi.single J 1) C.η0 ω) (Fd n x ω) x)
    (hU : AssUnifCurve C J Fd S2 δ₀) :
    -- (i)
    (∀ n, (C.toCovData hx hpos DrE).info n C.η0 τ τ = (n : ℝ) / 2) ∧
    -- (ii), below the boundary order: every design
    (∀ b, b ≠ J → ∃ Cu : ℝ, ∀ n : ℕ, 1 ≤ n →
      (C.toCovData hx hpos DrE).info n C.η0 b b ≤ Cu * (n : ℝ) ^ (1 - 2 * γ b / d)) ∧
    -- (ii), below the boundary order: designs without large gaps
    (AssDesign D C.x → ∀ b, b ≠ J →
      Tendsto (fun n : ℕ => Real.log ((C.toCovData hx hpos DrE).info n C.η0 b b) / Real.log n) atTop
        (𝓝 (1 - 2 * γ b / d))) ∧
    -- (ii), boundary order
    (AssDesign D C.x →
      Tendsto (fun n : ℕ => (C.toCovData hx hpos DrE).info n C.η0 J J / Real.log n) atTop
        (𝓝 ((volume (closure D)).toReal / (2 * (2 * Real.pi) ^ d) * (Acoef J * Vd d) / d)) ∧
      Tendsto (fun n : ℕ => GaussianLean.Skeleton.P2effInfo ((C.toCovData hx hpos DrE).info n C.η0) J /
        Real.log n) atTop (𝓝 ((volume (closure D)).toReal / (2 * (2 * Real.pi) ^ d) * (Acoef J * Vd d) / d))) ∧
    -- (iii), on the submodel `θ₀ + xe_J`
    (∀ (θhat : ∀ n, EuclideanSpace ℝ (Fin (C.K n)) → ℝ), (∀ n, Measurable (θhat n)) → ∀ θ0 : ℝ, ∀ c : ℝ,
      c < 1 / ((volume (closure D)).toReal * Acoef J * Vd d / (2 * d * (2 * Real.pi) ^ d)) →
      ∀ᶠ M in atTop, ∀ᶠ n : ℕ in atTop,
        ∃ x ∈ Icc (-(M / √(Real.log n))) (M / √(Real.log n)),
          ENNReal.ofReal c < ENNReal.ofReal (Real.log n) *
            ∫⁻ y, ENNReal.ofReal ((θhat n y - θ0 - x) ^ 2) ∂(ProbabilityTheory.multivariateGaussian 0
              (C.Sig n (x • Pi.single J 1) C.η0))) ∧
    -- (iii), the full model ("whether or not the other terms are known")
    (∀ (θhat : ∀ n, EuclideanSpace ℝ (Fin (C.K n)) → ℝ), (∀ n, Measurable (θhat n)) → ∀ θ0 : ℝ, ∀ c : ℝ,
      c < 1 / ((volume (closure D)).toReal * Acoef J * Vd d / (2 * d * (2 * Real.pi) ^ d)) →
      ∀ᶠ M in atTop, ∀ᶠ n : ℕ in atTop,
        ∃ u : Fin q → ℝ, ‖u‖ ≤ M / √(Real.log n) ∧
          ENNReal.ofReal c < ENNReal.ofReal (Real.log n) *
            ∫⁻ y, ENNReal.ofReal ((θhat n y - (θ0 + u J)) ^ 2) ∂(ProbabilityTheory.multivariateGaussian 0
              (C.Sig n u C.η0))) := by
  -- the encodings, from the definitions
  have hDs : ∀ n b ω, DrE n 0 C.η0 ω (Pi.single b 1) = s b ω := fun n b ω =>
    fderiv_single_eq_of_log C hpos (hDrE n ω) (hsD n b ω)
  have hseven : ∀ b ω, s b (-ω) = s b ω := score_even_of_even C hsD hFeven
  have hFds : ∀ n ω, Fd n 0 ω / C.f0 ω = s J ω := fun n ω => by
    have h1 := hasDerivAt_curve_of_log C hpos (hsD n J ω)
    have h2 := hFd n 0 (by rw [abs_zero]; exact hδ₀.le) ω
    rw [h2.unique h1, mul_div_cancel_left₀ _ (C.f0_pos ω).ne']
  -- `DrE` frozen at `η₀` (the information at `η₀` only reads it there)
  obtain ⟨DrE', hDrE'⟩ : ∃ DrE' : ℕ → (Fin q → ℝ) → N → E → ((Fin q → ℝ) →L[ℝ] ℝ),
      DrE' = fun n u _ ω => DrE n u C.η0 ω := ⟨_, rfl⟩
  have hinfo : ∀ n, (C.toCovData hx hpos DrE').info n C.η0 = (C.toCovData hx hpos DrE).info n C.η0 := by
    subst hDrE'; exact info_freeze C hx hpos DrE
  have hDsη : ∀ n (η : N) b ω, DrE' n 0 η ω (Pi.single b 1) = s b ω := by
    subst hDrE'; exact fun n _ b ω => hDs n b ω
  have hDs' : ∀ n b ω, DrE' n 0 C.η0 ω (Pi.single b 1) = s b ω := fun n => hDsη n C.η0
  have hsm : ∀ a, Measurable (s a) := fun a => (hS.diff a).continuous.measurable
  obtain ⟨Ce, hCe⟩ := hS.env
  have hdrm : ∀ n η a, Measurable fun ω => DrE' n 0 η ω (Pi.single a 1) := fun n η a => by
    have : (fun ω => DrE' n 0 η ω (Pi.single a 1)) = s a := funext fun ω => hDsη n η a ω
    rw [this]; exact hsm a
  have hdri : ∀ n η a, Integrable fun ω => DrE' n 0 η ω (Pi.single a 1) * C.f0 ω := fun n η a => by
    have : (fun ω => DrE' n 0 η ω (Pi.single a 1) * C.f0 ω) = fun ω => s a ω * C.f0 ω :=
      funext fun ω => by rw [← hDsη n η a ω]
    rw [this]
    refine (C.f0_int.const_mul (max Ce 0)).mono' ((hsm a).mul C.f0_meas).aestronglyMeasurable
      (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (C.f0_pos ω)]
    refine mul_le_mul_of_nonneg_right ((hCe a ω).trans ?_) (C.f0_pos ω).le
    calc Ce * wP (γ a) ω ≤ max Ce 0 * wP (γ a) ω :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by unfold wP; positivity)
      _ ≤ max Ce 0 * 1 := mul_le_mul_of_nonneg_left (wP_le_one (hS.γ_nonneg a) ω) (le_max_right _ _)
      _ = max Ce 0 := mul_one _
  -- (i), (ii)
  have hB := boundaryScoreAss_of_paper hd J hS hγJ hlow hgram
  obtain ⟨Cg, hCg⟩ := hS.logGrad
  have hDen := boundaryDensityAss_of_paper hE hS.f_diff hCg
  have hA := hS.A_pos J
  obtain ⟨Cf0, hf⟩ := hDen.densityRatio C.f0_meas
  have hi : ∀ n, (C.toCovData hx hpos DrE').info n C.η0 τ τ = (n : ℝ) / 2 := fun n => by
    have h := designs_i_concrete C hx hpos hdri τ (fun n ω => (hDs' n τ ω).trans (hτ ω)) n
    rw [h, hKn n]
  have hup := fun b hb => designs_ii_upper_concrete hd J hB C hx hpos hdri hDs' hf hDen.slowVar hE.even hD
    hvol hKn hxD b hb
  have hint := fun hdes b hb => designs_ii_intermediate_concrete hd J hB hA hseven C hDen hE.even hx hpos hdrm
    hdri hDs' hD hfr hvol hKn hxD hdes b hb
  have hbd := fun hdes => designs_ii_boundary_concrete hd J hB hA hseven C hDen hE.even hx hpos hdrm hdri hDs'
    hD hfr hvol hKn hxD hdes
  -- (iii)
  have hlim : ∀ η > 0, ∃ R : ℝ, ∀ n (ω : E), R ≤ ‖ω‖ → ‖ω‖ ^ d * (Fd n 0 ω / C.f0 ω) ^ 2 ≤ Acoef J + η :=
    fun η hη => by
      obtain ⟨R, hR⟩ := hB.limJ η hη
      exact ⟨R, fun n ω hω => by rw [hFds]; linarith [(abs_le.1 (hR ω hω)).2]⟩
  obtain ⟨⟨Cf, Mf, hUf⟩, hUslow, hUbdd, hUA⟩ := submodel_of_paper_local C J hpos hE hδ₀ hFd hU hA hlim
  obtain ⟨hFdm, hFdc, hdom⟩ := curveReg_of_paper C J hpos hδ₀ hFd hU
  have hiii := fun θhat (hT : ∀ n, Measurable (θhat n)) θ0 c hc => designs_iii_local hd J hA C hx hpos hD hvol
    hKn hxD hδ₀ hFd hFdm hFdc hdom hUf hU.even hUslow hUbdd hUA (θhat := θhat) hT θ0 (c := c) hc
  refine ⟨fun n => by rw [← hinfo]; exact hi n, fun b hb => ?_, fun hdes b hb => ?_, fun hdes => ?_, hiii,
    fun θhat hT θ0 c hc => ?_⟩
  · obtain ⟨Cu, h⟩ := hup b hb
    exact ⟨Cu, fun n hn => by rw [← hinfo]; exact h n hn⟩
  · simp only [← hinfo]; exact hint hdes b hb
  · simp only [← hinfo]; exact hbd hdes
  filter_upwards [hiii θhat hT θ0 c hc] with M hM
  filter_upwards [hM] with n hn
  obtain ⟨x, hxI, hlt⟩ := hn
  refine ⟨x • Pi.single J 1, by rw [norm_smul_single]; exact abs_le.2 hxI, ?_⟩
  have hJ : (x • (Pi.single J 1 : Fin q → ℝ)) J = x := by simp
  simp_rw [hJ, ← sub_sub]
  exact hlt

end MLEJets.Part1Lower
