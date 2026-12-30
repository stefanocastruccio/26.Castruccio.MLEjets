import MLEJets.Bridge.CorMaternD4ML_51q

/-!
# `cor:matern`(b),(c), `ν` unknown, `d ≥ 4`: Assumptions E, F, `ass:K`(i),(ii) on any paper box

`ex:globalmatern` (supp/part3.tex l.759): "`ϑ = (τ, a, β)` with `a = α²` in a compact subset of `(0,∞)`". The
instances of `CorMaternD4ML_51q` use `mU4 ⊆ matU`, i.e. `a ∈ (a₀/2, 2a₀)`, `β < β₀ + 1`. Here every box
`mBox4 = (τl,τu) × (al,au) × (βl,βu)` with `0 < al < a₀ < au`, `d/2 < βl < β₀ < βu`, `τl < τ₀ < τu`:

* `mBox4`, open, convex, contains `ϑ₀`;
* **`matern_assE_box`**, **`matern_assF_box`** (E, F on the box; F(iii) is at `ϑ₀` only and reused);
* **`matCentAssKi_box`** (K(i)), **`matCentBandK_box`** (K(ii));
* **`matern_d4_globalmle_box_51q`**, **`matern_d5_globalmle_box_51q`**: global ML over any compact convex
  `Θ ⊆ mBox4` around `ϑ₀`, given K(iii) (`hKiii`, the remaining input R1).

No `sorry`, no `axiom`.
-/

noncomputable section
set_option autoImplicit false

namespace MLEJets.Bridge.MaternD4U

open Real MeasureTheory Filter Topology Matrix ProbabilityTheory GaussianLean GaussianLean.Skeleton
open GaussianLean.Poisson MLEJets.Partials19b AsymptoticStats GaussianLean.TaperGrid
open Set MLEJets.Bridge MLEJets.Bridge.MaternInfoS MLEJets.Bridge.MaternNuisD3

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {d : ℕ}

local notation "EE" => EuclideanSpace ℝ (Fin d)

/-- The paper's box for the `(τ, a, β)` jet. -/
def mBox4 (τl τu al au βl βu : ℝ) : Set (Jet 1) :=
  {x | τl < x.1 ∧ x.1 < τu ∧ al < x.2.1 0 ∧ x.2.1 0 < au ∧ βl < x.2.2 ∧ x.2.2 < βu}

lemma mBox4_isOpen (τl τu al au βl βu : ℝ) : IsOpen (mBox4 τl τu al au βl βu) := by
  have c1 : Continuous fun x : Jet 1 => x.1 := continuous_fst
  have c2 : Continuous fun x : Jet 1 => x.2.1 0 := (continuous_apply 0).comp continuous_snd.fst
  have c3 : Continuous fun x : Jet 1 => x.2.2 := continuous_snd.snd
  exact (isOpen_lt continuous_const c1).inter ((isOpen_lt c1 continuous_const).inter
    ((isOpen_lt continuous_const c2).inter ((isOpen_lt c2 continuous_const).inter
      ((isOpen_lt continuous_const c3).inter (isOpen_lt c3 continuous_const)))))

lemma mBox4_convex (τl τu al au βl βu : ℝ) : Convex ℝ (mBox4 τl τu al au βl βu) := by
  intro x hx y hy a b ha hb hab
  obtain ⟨x1, x2, x3, x4, x5, x6⟩ := hx
  obtain ⟨y1, y2, y3, y4, y5, y6⟩ := hy
  have key : ∀ {l u s t : ℝ}, l < s → l < t → s < u → t < u → l < a * s + b * t ∧ a * s + b * t < u := by
    intro l u s t h1 h2 h3 h4
    have el : a * l + b * l = l := by rw [← add_mul, hab, one_mul]
    have eu : a * u + b * u = u := by rw [← add_mul, hab, one_mul]
    have q1 := mul_le_mul_of_nonneg_left h1.le ha
    have q2 := mul_le_mul_of_nonneg_left h2.le hb
    have q3 := mul_le_mul_of_nonneg_left h3.le ha
    have q4 := mul_le_mul_of_nonneg_left h4.le hb
    rcases ha.lt_or_eq with ha' | ha'
    · have r1 := mul_lt_mul_of_pos_left h1 ha'
      have r3 := mul_lt_mul_of_pos_left h3 ha'
      constructor <;> linarith
    · have hb1 : b = 1 := by linarith
      subst hb1
      rw [← ha']; constructor <;> simp <;> assumption
  obtain ⟨k1, k2⟩ := key x1 y1 x2 y2
  obtain ⟨k3, k4⟩ := key x3 y3 x4 y4
  obtain ⟨k5, k6⟩ := key x5 y5 x6 y6
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp <;> assumption

lemma mBox4_mem {τ₀ a₀ β₀ τl τu al au βl βu : ℝ} (h1 : τl < τ₀) (h2 : τ₀ < τu) (h3 : al < a₀) (h4 : a₀ < au)
    (h5 : βl < β₀) (h6 : β₀ < βu) : matX0 τ₀ a₀ β₀ ∈ mBox4 τl τu al au βl βu :=
  ⟨h1, h2, h3, h4, h5, h6⟩

/-- **Assumption E on the box.** -/
theorem matern_assE_box {τ₀ a₀ β₀ τl τu al au βl βu : ℝ} (ha : 0 < a₀) (hal : 0 < al) (hβ : (d : ℝ) < 2 * β₀) :
    AssE (matL (d := d)) (matX0 τ₀ a₀ β₀) (mBox4 τl τu al au βl βu) := by
  have hE := matern_assE (d := d) (τ₀ := τ₀) ha hβ
  refine ⟨hE.decay, fun x _ ω => by simp [matL, nsq_neg], fun x hx => ?_, hE.bounds⟩
  have := hx.2.2.1
  have hpos : ∀ ω : Fin d → ℝ, x.2.1 0 + nsq ω ≠ 0 := fun ω => by linarith [nsq_nonneg ω]
  unfold matL
  exact Real.continuous_exp.comp (continuous_const.sub (continuous_const.mul
    (Continuous.log (continuous_const.add (contDiff_nsq (n := 0)).continuous) hpos)))

lemma abs_log_sub_le_box {al au a r : ℝ} (hal : 0 < al) (h1 : al < a) (h2 : a < au) (hr : 0 ≤ r) :
    |-Real.log (a + r) + Real.log (1 + r)| ≤ (1 + au) / al + au := by
  have hv : 0 < a + r := by linarith
  have hu : 0 < 1 + r := by linarith
  have hau : 0 < au := by linarith
  have e1 : Real.log (1 + r) - Real.log (a + r) ≤ (1 + au) / al := by
    rw [← Real.log_div hu.ne' hv.ne']
    refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
    rw [div_sub_one hv.ne', div_le_div_iff₀ hv hal]
    nlinarith
  have e2 : Real.log (a + r) - Real.log (1 + r) ≤ au := by
    rw [← Real.log_div hv.ne' hu.ne']
    refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
    rw [div_sub_one hu.ne', div_le_iff₀ hu]
    nlinarith
  have : 0 ≤ (1 + au) / al := by positivity
  rw [abs_le]; constructor <;> linarith

/-- **Assumption F on the box** (`γ_a = 2`, `d ≥ 4`). -/
theorem matern_assF_box {τ₀ a₀ β₀ τl τu al au βl βu : ℝ} (hd : 4 ≤ d) (ha : 0 < a₀) (hal : 0 < al) :
    AssF (matL (d := d)) (matX0 τ₀ a₀ β₀) (mBox4 τl τu al au βl βu) (fun _ => 2) := by
  have hF := matern_assF (d := d) (τ₀ := τ₀) (β₀ := β₀) hd ha
  set K := 2 * (1 + 1 / al) with hKdef
  have hK : 0 < K := by positivity
  set B := |βl| + |βu|
  have hB : 0 ≤ B := by positivity
  have hb : ∀ x ∈ mBox4 τl τu al au βl βu, |x.2.2| ≤ B := fun x hx => by
    obtain ⟨-, -, -, -, h5, h6⟩ := hx
    simp only [B]; rw [abs_le]; constructor <;> cases abs_cases βl <;> cases abs_cases βu <;> linarith
  have hinv : ∀ x ∈ mBox4 τl τu al au βl βu, ∀ ω : Fin d → ℝ,
      0 < x.2.1 0 + nsq ω ∧ (x.2.1 0 + nsq ω)⁻¹ ≤ K * Partials19b.wEnv 2 ω := by
    intro x hx ω
    have h1 := hx.2.2.1
    have hn := nsq_nonneg ω
    refine ⟨by linarith, ?_⟩
    exact (inv_anti₀ (by linarith) (by linarith)).trans (inv_le_wEnv_two hal ω)
  refine ⟨hF.order, ?_, ?_, ?_, hF.regular, hF.grad⟩
  · intro ω
    have hpos : ∀ x ∈ mBox4 τl τu al au βl βu, x.2.1 0 + nsq ω ≠ 0 := fun x hx => (hinv x hx ω).1.ne'
    unfold matL
    have h1 : ContDiff ℝ 2 (fun x : Jet 1 => x.2.1 0 + nsq ω) := by fun_prop
    exact contDiff_fst.contDiffOn.sub (contDiff_snd.snd.contDiffOn.mul (h1.contDiffOn.log hpos))
  · refine ⟨B * K + ((1 + au) / al + au), fun x hx ω => ⟨fun j => ?_, ?_⟩⟩
    · obtain rfl : j = 0 := Subsingleton.elim _ _
      obtain ⟨hp, hle⟩ := hinv x hx ω
      rw [pd_matL_th, abs_mul, abs_neg, abs_of_pos (inv_pos.2 hp)]
      have hw := Partials19b.wEnv_nonneg 2 ω
      have hw1 : Partials19b.wEnv 2 ω ≤ 1 := by
        unfold Partials19b.wEnv; exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Partials19b.eNorm_nonneg ω]) (by norm_num)
      have : 0 ≤ ((1 + au) / al + au) * Partials19b.wEnv 2 ω := by
        have : 0 < au := by linarith [hx.2.2.1, hx.2.2.2.1]
        positivity
      calc |x.2.2| * (x.2.1 0 + nsq ω)⁻¹ ≤ B * (K * Partials19b.wEnv 2 ω) :=
            mul_le_mul (hb x hx) hle (inv_nonneg.2 hp.le) hB
        _ ≤ _ := by nlinarith
    · rw [pd_matL_be]
      have := abs_log_sub_le_box hal hx.2.2.1 hx.2.2.2.1 (nsq_nonneg ω)
      have : 0 ≤ B * K := by positivity
      linarith
  · refine ⟨B * K ^ 2 + K, fun x hx ω => ⟨fun j k => ?_, fun j => ?_, ?_⟩⟩
    · obtain rfl : j = 0 := Subsingleton.elim _ _; obtain rfl : k = 0 := Subsingleton.elim _ _
      obtain ⟨hp, hle⟩ := hinv x hx ω
      rw [pd2_matL_thth, abs_mul, abs_of_pos (by positivity : 0 < ((x.2.1 0 + nsq ω) ^ 2)⁻¹), ← inv_pow]
      have hw := Partials19b.wEnv_nonneg 2 ω
      have h2 : ((x.2.1 0 + nsq ω)⁻¹) ^ 2 ≤ (K * Partials19b.wEnv 2 ω) ^ 2 :=
        pow_le_pow_left₀ (inv_nonneg.2 hp.le) hle 2
      have hww : 0 ≤ K * (Partials19b.wEnv 2 ω * Partials19b.wEnv 2 ω) := by positivity
      calc |x.2.2| * ((x.2.1 0 + nsq ω)⁻¹) ^ 2 ≤ B * (K * Partials19b.wEnv 2 ω) ^ 2 :=
            mul_le_mul (hb x hx) h2 (by positivity) hB
        _ ≤ _ := by nlinarith
    · obtain rfl : j = 0 := Subsingleton.elim _ _
      obtain ⟨hp, hle⟩ := hinv x hx ω
      have hw := Partials19b.wEnv_nonneg 2 ω
      have : 0 ≤ B * K ^ 2 * Partials19b.wEnv 2 ω := by positivity
      rw [pd2_matL_thbe, pd2_matL_beth, abs_neg, abs_of_pos (inv_pos.2 hp)]
      constructor <;> nlinarith
    · rw [pd2_matL_bebe, abs_zero]; positivity

/-- **`ass:K`(i) for the Matérn `(τ,a,β)` jet on any box `mBox4`**. -/
theorem matCentAssKi_box {τl τu al au βl βu : ℝ} (hal : 0 < al) (halu : al ≤ au) (hβl : (d : ℝ) < 2 * βl) :
    centAssKi (matL (d := d)) (mBox4 τl τu al au βl βu) (fun _ => (2 : ℝ)) := by
  have ham : 0 < al := hal
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hβl0 : 0 < βl := by linarith
  set am := al
  set K₀ := 2 * (1 + 1 / am) with hK₀def
  have hK₀ : 0 < K₀ := by positivity
  set K₁ := 2 * (1 + 1 / (1 : ℝ))
  have hx_a : ∀ x ∈ mBox4 τl τu al au βl βu, am < x.2.1 0 ∧ x.2.1 0 < au := fun x hx => ⟨hx.2.2.1, hx.2.2.2.1⟩
  have hx_b : ∀ x ∈ mBox4 τl τu al au βl βu, βl < x.2.2 ∧ x.2.2 < βu :=
    fun x hx => ⟨hx.2.2.2.2.1, hx.2.2.2.2.2⟩
  have hxB : ∀ x ∈ mBox4 τl τu al au βl βu, (x.1, (0 : Fin 0 → ℝ), x.2.2) ∈ nBox τl τu βl βu :=
    fun x hx => ⟨⟨hx.1, hx.2.1⟩, mem_univ _, (hx_b x hx).1, (hx_b x hx).2⟩
  refine ⟨⟨βl, by linarith, fun x hx => (hx_b x hx).1.le⟩, ?_, ?_, ?_⟩
  · obtain ⟨c, C, hc, hcC⟩ := nL_ellip_unif (d := d) (τl := τl) (τu := τu) (βl := βl) (βu := βu) ham
      halu hβl0
    refine ⟨c, C, hc, fun x hx ω => ?_⟩
    rw [matL_eq_nL]
    exact hcC _ (hx_a x hx).1.le (hx_a x hx).2.le _ (hxB x hx) ω
  · intro x hx
    have hapos : 0 < x.2.1 0 := ham.trans (hx_a x hx).1
    have hpos : ∀ ω : Fin d → ℝ, x.2.1 0 + nsq ω ≠ 0 := fun ω => by linarith [nsq_nonneg ω]
    have hlog : ContDiff ℝ 1 fun ω : Fin d → ℝ => Real.log (x.2.1 0 + nsq ω) :=
      (contDiff_const.add contDiff_nsq).log hpos
    refine ⟨contDiff_const.sub (contDiff_const.mul hlog), ?_, fun j => ?_, ?_⟩
    · have : pd (matL (d := d)) x eTau = fun _ => 1 := funext fun ω => pd_matL_tau x ω
      rw [this]; exact contDiff_const
    · have hj : j = 0 := Subsingleton.elim _ _
      subst hj
      have : pd (matL (d := d)) x (eTh 0) = fun ω => -x.2.2 * (x.2.1 0 + nsq ω)⁻¹ :=
        funext fun ω => pd_matL_th x ω
      rw [this]; exact contDiff_const.mul ((contDiff_const.add contDiff_nsq).inv hpos)
    · have : pd (matL (d := d)) x eBe = fun ω => -Real.log (x.2.1 0 + nsq ω) := funext fun ω => pd_matL_be x ω
      rw [this]; exact hlog.neg
  · set B := |βl| + |βu|
    refine ⟨2 * B * K₀ * (1 + K₀) + 2 * K₀ + 2 * K₁, fun x hx ω => ?_⟩
    have hapos : 0 < x.2.1 0 := ham.trans (hx_a x hx).1
    set a := x.2.1 0 with hadef
    have hn := nsq_nonneg ω
    have hp : 0 < a + nsq ω := by linarith
    have hpm : 0 < am + nsq ω := by linarith
    have hw1 := Partials19b.wEnv_nonneg 1 ω
    have hw2 := Partials19b.wEnv_nonneg 2 ω
    have hs := eNorm_nonneg ω
    have hinv : (a + nsq ω)⁻¹ ≤ (am + nsq ω)⁻¹ := inv_anti₀ hpm (by linarith [(hx_a x hx).1])
    have e1 : Partials19b.eNorm ω * (a + nsq ω)⁻¹ ≤ K₀ * Partials19b.wEnv 1 ω :=
      (mul_le_mul_of_nonneg_left hinv hs).trans (mul_inv_le_wEnv_one ham ω)
    have e2 : (a + nsq ω)⁻¹ ≤ K₀ * Partials19b.wEnv 2 ω := hinv.trans (inv_le_wEnv_two ham ω)
    have e3 : Partials19b.eNorm ω * (1 + nsq ω)⁻¹ ≤ K₁ * Partials19b.wEnv 1 ω := mul_inv_le_wEnv_one one_pos ω
    have hb : |x.2.2| ≤ B := by
      have := hx_b x hx
      simp only [B]; rw [abs_le]; constructor <;> cases abs_cases βl <;> cases abs_cases βu <;> linarith
    have hB0 : 0 ≤ B := (abs_nonneg _).trans hb
    have hC0 : 0 ≤ 2 * B * K₀ * (1 + K₀) := by positivity
    have hinv0 : 0 ≤ (a + nsq ω)⁻¹ := (inv_pos.2 hp).le
    refine ⟨?_, fun j => ?_, ?_⟩
    · -- `|∇_ω log f| ≤ C w₁`
      have hD : HasDerivAt (fun r => x.1 - x.2.2 * Real.log (a + r)) (-(x.2.2 * (1 / (a + nsq ω)))) (nsq ω) := by
        have := (((hasDerivAt_id (nsq ω)).const_add a).log hp.ne').const_mul x.2.2 |>.const_sub x.1
        simpa using this
      have hfun : matL (d := d) x = fun ω => (fun r => x.1 - x.2.2 * Real.log (a + r)) (nsq ω) := rfl
      rw [hfun, gradNorm_radial hD.differentiableAt, hD.deriv]
      rw [abs_neg, abs_mul, one_div, abs_of_pos (inv_pos.2 hp)]
      have h1 : 2 * (|x.2.2| * (a + nsq ω)⁻¹) * Partials19b.eNorm ω ≤ 2 * B * (K₀ * Partials19b.wEnv 1 ω) := by
        have : 2 * (|x.2.2| * (a + nsq ω)⁻¹) * Partials19b.eNorm ω = 2 * |x.2.2| * (Partials19b.eNorm ω * (a + nsq ω)⁻¹) := by ring
        rw [this]; exact mul_le_mul (by linarith) e1 (by positivity) (by positivity)
      have : 2 * B * (K₀ * Partials19b.wEnv 1 ω) ≤ (2 * B * K₀ * (1 + K₀) + 2 * K₀ + 2 * K₁) * Partials19b.wEnv 1 ω := by
        have : 0 ≤ (2 * B * K₀ * K₀ + 2 * K₀ + 2 * K₁) * Partials19b.wEnv 1 ω := by positivity
        nlinarith
      exact h1.trans this
    · -- `|∇_ω ∂_a log f| ≤ C w₂ w₁`
      have hj : j = 0 := Subsingleton.elim _ _
      subst hj
      have h0 : HasDerivAt (fun r => a + r) 1 (nsq ω) := (hasDerivAt_id' (nsq ω)).const_add a
      have hD : HasDerivAt (fun r => -x.2.2 * (a + r)⁻¹) (-x.2.2 * (-1 / (a + nsq ω) ^ 2)) (nsq ω) :=
        (h0.inv hp.ne').const_mul (-x.2.2)
      have hfun : pd (matL (d := d)) x (eTh 0) = fun ω => (fun r => -x.2.2 * (a + r)⁻¹) (nsq ω) :=
        funext fun ω => pd_matL_th x ω
      rw [hfun, gradNorm_radial hD.differentiableAt, hD.deriv]
      have heq : 2 * |-x.2.2 * (-1 / (a + nsq ω) ^ 2)| * Partials19b.eNorm ω =
          2 * |x.2.2| * ((a + nsq ω)⁻¹ * (Partials19b.eNorm ω * (a + nsq ω)⁻¹)) := by
        rw [show -x.2.2 * (-1 / (a + nsq ω) ^ 2) = x.2.2 * ((a + nsq ω)⁻¹ * (a + nsq ω)⁻¹) by
          rw [div_eq_mul_inv, pow_two, mul_inv]; ring, abs_mul, abs_of_pos (by positivity : (0:ℝ) < (a + nsq ω)⁻¹ * (a + nsq ω)⁻¹)]
        ring
      rw [heq]
      have h2 : (a + nsq ω)⁻¹ * (Partials19b.eNorm ω * (a + nsq ω)⁻¹) ≤ (K₀ * Partials19b.wEnv 2 ω) * (K₀ * Partials19b.wEnv 1 ω) :=
        mul_le_mul e2 e1 (by positivity) (by positivity)
      have h3 : 2 * |x.2.2| * ((a + nsq ω)⁻¹ * (Partials19b.eNorm ω * (a + nsq ω)⁻¹)) ≤
          2 * B * ((K₀ * Partials19b.wEnv 2 ω) * (K₀ * Partials19b.wEnv 1 ω)) :=
        mul_le_mul (by linarith) h2 (by positivity) (by positivity)
      have h4 : 2 * B * ((K₀ * Partials19b.wEnv 2 ω) * (K₀ * Partials19b.wEnv 1 ω)) ≤
          (2 * B * K₀ * (1 + K₀) + 2 * K₀ + 2 * K₁) * (Partials19b.wEnv 2 ω * Partials19b.wEnv 1 ω) := by
        have : 0 ≤ (2 * B * K₀ + 2 * K₀ + 2 * K₁) * (Partials19b.wEnv 2 ω * Partials19b.wEnv 1 ω) := by positivity
        nlinarith
      exact h3.trans h4
    · -- `|∇_ω (∂_β log f + log(1+|ω|²))| ≤ C w₁`
      have hp1 : 0 < 1 + nsq ω := by linarith
      have hD : HasDerivAt (fun r => -Real.log (a + r) + Real.log (1 + r))
          (-(1 / (a + nsq ω)) + 1 / (1 + nsq ω)) (nsq ω) := by
        have h1 := ((hasDerivAt_id' (nsq ω)).const_add a).log hp.ne'
        have h2 := ((hasDerivAt_id' (nsq ω)).const_add 1).log hp1.ne'
        exact h1.neg.add h2
      have hfun : (fun ω => pd (matL (d := d)) x eBe ω + Real.log (1 + nsq ω)) =
          fun ω => (fun r => -Real.log (a + r) + Real.log (1 + r)) (nsq ω) :=
        funext fun ω => by rw [pd_matL_be]
      rw [hfun, gradNorm_radial hD.differentiableAt, hD.deriv]
      have habs : |-(1 / (a + nsq ω)) + 1 / (1 + nsq ω)| ≤ (a + nsq ω)⁻¹ + (1 + nsq ω)⁻¹ := by
        refine (abs_add_le _ _).trans (le_of_eq ?_)
        rw [abs_neg, one_div, one_div, abs_of_pos (inv_pos.2 hp), abs_of_pos (inv_pos.2 hp1)]
      have h1 : 2 * |-(1 / (a + nsq ω)) + 1 / (1 + nsq ω)| * Partials19b.eNorm ω ≤
          2 * (Partials19b.eNorm ω * (a + nsq ω)⁻¹) + 2 * (Partials19b.eNorm ω * (1 + nsq ω)⁻¹) := by
        have := mul_le_mul_of_nonneg_right habs hs
        nlinarith
      have : 0 ≤ 2 * B * K₀ * (1 + K₀) * Partials19b.wEnv 1 ω := by positivity
      nlinarith

/-- **`ass:K`(ii) for the Matérn `(τ, a, β)` jet** on every `Θ ⊆ mBox4`. -/
theorem matCentBandK_box (hd : 1 ≤ d) {τ₀ a₀ β₀ τl τu al au βl βu : ℝ} (ha : 0 < a₀) (ha₀u : a₀ ≤ au)
    (hβl : (d : ℝ) < 2 * βl) (hlo : βl < β₀) (hhi : β₀ < βu) {h : ℕ → ℝ} (hh : ∀ n, 0 < h n)
    (htend : Tendsto h atTop (𝓝 0)) (hal : 0 < al)
    {Θ : Set (Jet 1)} (hΘ : Θ ⊆ mBox4 τl τu al au βl βu) :
    centBandK (matL (d := d)) (matX0 τ₀ a₀ β₀) Θ h := by
  set j : Jet 1 → Jet 0 := fun x => (x.1, (0 : Fin 0 → ℝ), x.2.2)
  have hjB : j '' Θ ⊆ nBox τl τu βl βu := by
    rintro _ ⟨x, hx, rfl⟩
    have hx' := hΘ hx
    exact ⟨⟨hx'.1, hx'.2.1⟩, mem_univ _, hx'.2.2.2.2.1, hx'.2.2.2.2.2⟩
  have he₀ : 0 < (WithLp.toLp 2 (fun _ : Fin 1 => a₀) : P3Vec 1).ofLp 0 := by simpa using ha
  have hA : (WithLp.toLp 2 (fun _ : Fin 1 => a₀) : P3Vec 1).ofLp 0 ≤ au := by simpa using ha₀u
  obtain ⟨c, hc, hev⟩ := ncentBandK_box_nuis (d := d) hd he₀ hA (τ₀ := τ₀) hβl hlo hhi hh htend hjB
  refine ⟨c, hc, hev.mono fun n hn x hx hβ => ?_⟩
  have hxa := hΘ hx
  have := hn (j x) ⟨x, hx, rfl⟩ (WithLp.toLp 2 (fun _ : Fin 1 => x.2.1 0)) (by simp; linarith [hxa.2.2.1])
    (by simp; linarith [hxa.2.2.2.1]) hβ
  exact this

set_option maxHeartbeats 6400000 in
/-- **`cor:matern`(b), `d = 4`, `ν` unknown: maximum likelihood over any compact convex `Θ` in the paper box `mBox4`** (`Γ = gamma4 ρ₀`), given `ass:K`(iii). -/
theorem matern_d4_globalmle_box_51q {τ₀ a₀ β₀ τl τu al au βl βu : ℝ} (ha : 0 < a₀) (hal : 0 < al) (hβ : ((4 : ℕ) : ℝ) < 2 * β₀)
    (hβl : ((4 : ℕ) : ℝ) < 2 * βl) (hτl : τl < τ₀) (hτu : τ₀ < τu) (hal0 : al < a₀) (hau0 : a₀ < au)
    (hβlo : βl < β₀) (hβhi : β₀ < βu)
    (N : ℕ → ℕ) (hN : ∀ n, 0 < N n) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin 4 → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set (EuclideanSpace ℝ (Fin 4))} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin 4 → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    {Θ : Set (Jet 1)} (hΘc : IsCompact Θ) (hΘv : Convex ℝ Θ) (hΘn : Θ ∈ 𝓝 (matX0 τ₀ a₀ β₀))
    (hΘU : Θ ⊆ mBox4 τl τu al au βl βu)
    (hKiii : centKiii (matL (d := 4)) (matX0 τ₀ a₀ β₀) Θ h (centDelta Dd (matL (d := 4)) (matX0 τ₀ a₀ β₀) h))
    (nobs : ℕ → ℝ) :
    type_of% (grid_paper_globalmle_unknown_box (matern_assE_box (τ₀ := τ₀) (τl := τl) (τu := τu) (au := au) (βl := βl) (βu := βu) ha hal hβ)
      (matern_assF_box (τ₀ := τ₀) (τl := τl) (τu := τu) (au := au) (βl := βl) (βu := βu) (le_refl 4) ha hal)
      (mBox4_isOpen τl τu al au βl βu) (mBox4_convex τl τu al au βl βu) (mBox4_mem hτl hτu hal0 hau0 hβlo hβhi)
      matL_logScale (matCentAssKi_box (τl := τl) (τu := τu) (βu := βu) hal (by linarith) hβl) (by omega) N hN
      (0 : P3Vec 0) h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid
      (matern_hG_seq_all (τ₀ := τ₀) (le_refl 4) ha hβ hDd0 hh hh1 htend)
      (matern_hG2 (τ₀ := τ₀) (le_refl 4) ha hβ (fun hs hpos hT a b => (gammaS_b_d4_full (τ₀ := τ₀) hDd0 (by exact_mod_cast hβ) ha).2.2.2.2.2.1.limit hs hpos hT a b) hh htend) (gammaS_b_d4_full (τ₀ := τ₀) hDd0 (by exact_mod_cast hβ) ha).2.2.2.2.2.1.posDef hΘc hΘv hΘn hΘU
      (matCentBandK_box (by omega) ha hau0.le hβl hβlo hβhi hh htend hal hΘU) hKiii nobs) :=
  grid_paper_globalmle_unknown_box (matern_assE_box (τ₀ := τ₀) (τl := τl) (τu := τu) (au := au) (βl := βl) (βu := βu) ha hal hβ)
      (matern_assF_box (τ₀ := τ₀) (τl := τl) (τu := τu) (au := au) (βl := βl) (βu := βu) (le_refl 4) ha hal)
      (mBox4_isOpen τl τu al au βl βu) (mBox4_convex τl τu al au βl βu) (mBox4_mem hτl hτu hal0 hau0 hβlo hβhi)
      matL_logScale (matCentAssKi_box (τl := τl) (τu := τu) (βu := βu) hal (by linarith) hβl) (by omega) N hN
      (0 : P3Vec 0) h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid
      (matern_hG_seq_all (τ₀ := τ₀) (le_refl 4) ha hβ hDd0 hh hh1 htend)
      (matern_hG2 (τ₀ := τ₀) (le_refl 4) ha hβ (fun hs hpos hT a b => (gammaS_b_d4_full (τ₀ := τ₀) hDd0 (by exact_mod_cast hβ) ha).2.2.2.2.2.1.limit hs hpos hT a b) hh htend) (gammaS_b_d4_full (τ₀ := τ₀) hDd0 (by exact_mod_cast hβ) ha).2.2.2.2.2.1.posDef hΘc hΘv hΘn hΘU
      (matCentBandK_box (by omega) ha hau0.le hβl hβlo hβhi hh htend hal hΘU) hKiii nobs

set_option maxHeartbeats 6400000 in
/-- **`cor:matern`(c), `d ≥ 5`, `ν` unknown: maximum likelihood on the paper box** (`Γ = gramLim d β₀`), given `ass:K`(iii). -/
theorem matern_d5_globalmle_box_51q (hd5 : 5 ≤ d) {τ₀ a₀ β₀ τl τu al au βl βu : ℝ} (ha : 0 < a₀) (hal : 0 < al) (hβ : ((d : ℕ) : ℝ) < 2 * β₀)
    (hβl : ((d : ℕ) : ℝ) < 2 * βl) (hτl : τl < τ₀) (hτu : τ₀ < τu) (hal0 : al < a₀) (hau0 : a₀ < au)
    (hβlo : βl < β₀) (hβhi : β₀ < βu)
    (N : ℕ → ℕ) (hN : ∀ n, 0 < N n) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set (EE)} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    {Θ : Set (Jet 1)} (hΘc : IsCompact Θ) (hΘv : Convex ℝ Θ) (hΘn : Θ ∈ 𝓝 (matX0 τ₀ a₀ β₀))
    (hΘU : Θ ⊆ mBox4 τl τu al au βl βu)
    (hKiii : centKiii (matL (d := d)) (matX0 τ₀ a₀ β₀) Θ h (centDelta Dd (matL (d := d)) (matX0 τ₀ a₀ β₀) h))
    (nobs : ℕ → ℝ) :
    type_of% (grid_paper_globalmle_unknown_box (matern_assE_box (τ₀ := τ₀) (τl := τl) (τu := τu) (au := au) (βl := βl) (βu := βu) ha hal hβ)
      (matern_assF_box (τ₀ := τ₀) (τl := τl) (τu := τu) (au := au) (βl := βl) (βu := βu) (by omega : 4 ≤ d) ha hal)
      (mBox4_isOpen τl τu al au βl βu) (mBox4_convex τl τu al au βl βu) (mBox4_mem hτl hτu hal0 hau0 hβlo hβhi)
      matL_logScale (matCentAssKi_box (τl := τl) (τu := τu) (βu := βu) hal (by linarith) hβl) (by omega) N hN
      (0 : P3Vec 0) h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid
      (matern_hG_seq_all (τ₀ := τ₀) (by omega : 4 ≤ d) ha hβ hDd0 hh hh1 htend)
      (matern_hG2 (τ₀ := τ₀) (by omega : 4 ≤ d) ha hβ (fun hs hpos hT a b => (gammaS_b_d5_full (τ₀ := τ₀) hd5 hDd0 hβ ha).2.2.2.2.2.limit hs hpos hT a b) hh htend) (gammaS_b_d5_full (τ₀ := τ₀) hd5 hDd0 hβ ha).2.2.2.2.2.posDef hΘc hΘv hΘn hΘU
      (matCentBandK_box (by omega) ha hau0.le hβl hβlo hβhi hh htend hal hΘU) hKiii nobs) :=
  grid_paper_globalmle_unknown_box (matern_assE_box (τ₀ := τ₀) (τl := τl) (τu := τu) (au := au) (βl := βl) (βu := βu) ha hal hβ)
      (matern_assF_box (τ₀ := τ₀) (τl := τl) (τu := τu) (au := au) (βl := βl) (βu := βu) (by omega : 4 ≤ d) ha hal)
      (mBox4_isOpen τl τu al au βl βu) (mBox4_convex τl τu al au βl βu) (mBox4_mem hτl hτu hal0 hau0 hβlo hβhi)
      matL_logScale (matCentAssKi_box (τl := τl) (τu := τu) (βu := βu) hal (by linarith) hβl) (by omega) N hN
      (0 : P3Vec 0) h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid
      (matern_hG_seq_all (τ₀ := τ₀) (by omega : 4 ≤ d) ha hβ hDd0 hh hh1 htend)
      (matern_hG2 (τ₀ := τ₀) (by omega : 4 ≤ d) ha hβ (fun hs hpos hT a b => (gammaS_b_d5_full (τ₀ := τ₀) hd5 hDd0 hβ ha).2.2.2.2.2.limit hs hpos hT a b) hh htend) (gammaS_b_d5_full (τ₀ := τ₀) hd5 hDd0 hβ ha).2.2.2.2.2.posDef hΘc hΘv hΘn hΘU
      (matCentBandK_box (by omega) ha hau0.le hβl hβlo hβhi hh htend hal hΘU) hKiii nobs

set_option maxHeartbeats 6400000 in
/-- **`cor:matern`(b), `d = 4`, `ν` unknown: REML over any compact convex `Θ` in the paper box `mBox4`** (`Γ = gamma4 ρ₀`), given `ass:K`(iii). -/
theorem matern_d4_globalmle_reml_box_51q {τ₀ a₀ β₀ τl τu al au βl βu : ℝ} (ha : 0 < a₀) (hal : 0 < al) (hβ : ((4 : ℕ) : ℝ) < 2 * β₀)
    (hβl : ((4 : ℕ) : ℝ) < 2 * βl) (hτl : τl < τ₀) (hτu : τ₀ < τu) (hal0 : al < a₀) (hau0 : a₀ < au)
    (hβlo : βl < β₀) (hβhi : β₀ < βu)
    (N : ℕ → ℕ) (hN : ∀ n, 0 < N n) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin 4 → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set (EuclideanSpace ℝ (Fin 4))} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin 4 → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    {Θ : Set (Jet 1)} (hΘc : IsCompact Θ) (hΘv : Convex ℝ Θ) (hΘn : Θ ∈ 𝓝 (matX0 τ₀ a₀ β₀))
    (hΘU : Θ ⊆ mBox4 τl τu al au βl βu)
    (hKiii : centKiii (matL (d := 4)) (matX0 τ₀ a₀ β₀) Θ h (centDelta Dd (matL (d := 4)) (matX0 τ₀ a₀ β₀) h))
    (nobs : ℕ → ℝ)
    {r₀ : ℕ} {k : ℕ → ℕ} (X : ∀ n, Matrix (Fin (N n)) (Fin r₀) ℝ) (hX : ∀ n, Function.Injective (X n).mulVec)
    (Ac : ∀ n, Matrix (Fin (N n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = N n) :
    type_of% (grid_paper_globalmle_unknown_box_reml (matern_assE_box (τ₀ := τ₀) (τl := τl) (τu := τu) (au := au) (βl := βl) (βu := βu) ha hal hβ)
      (matern_assF_box (τ₀ := τ₀) (τl := τl) (τu := τu) (au := au) (βl := βl) (βu := βu) (le_refl 4) ha hal)
      (mBox4_isOpen τl τu al au βl βu) (mBox4_convex τl τu al au βl βu) (mBox4_mem hτl hτu hal0 hau0 hβlo hβhi)
      matL_logScale (matCentAssKi_box (τl := τl) (τu := τu) (βu := βu) hal (by linarith) hβl) (by omega) N hN
      (0 : P3Vec 0) h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid
      (matern_hG_seq_all (τ₀ := τ₀) (le_refl 4) ha hβ hDd0 hh hh1 htend)
      (matern_hG2 (τ₀ := τ₀) (le_refl 4) ha hβ (fun hs hpos hT a b => (gammaS_b_d4_full (τ₀ := τ₀) hDd0 (by exact_mod_cast hβ) ha).2.2.2.2.2.1.limit hs hpos hT a b) hh htend) (gammaS_b_d4_full (τ₀ := τ₀) hDd0 (by exact_mod_cast hβ) ha).2.2.2.2.2.1.posDef hΘc hΘv hΘn hΘU
      (matCentBandK_box (by omega) ha hau0.le hβl hβlo hβhi hh htend hal hΘU) hKiii nobs X hX Ac hspan hk) :=
  grid_paper_globalmle_unknown_box_reml (matern_assE_box (τ₀ := τ₀) (τl := τl) (τu := τu) (au := au) (βl := βl) (βu := βu) ha hal hβ)
      (matern_assF_box (τ₀ := τ₀) (τl := τl) (τu := τu) (au := au) (βl := βl) (βu := βu) (le_refl 4) ha hal)
      (mBox4_isOpen τl τu al au βl βu) (mBox4_convex τl τu al au βl βu) (mBox4_mem hτl hτu hal0 hau0 hβlo hβhi)
      matL_logScale (matCentAssKi_box (τl := τl) (τu := τu) (βu := βu) hal (by linarith) hβl) (by omega) N hN
      (0 : P3Vec 0) h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid
      (matern_hG_seq_all (τ₀ := τ₀) (le_refl 4) ha hβ hDd0 hh hh1 htend)
      (matern_hG2 (τ₀ := τ₀) (le_refl 4) ha hβ (fun hs hpos hT a b => (gammaS_b_d4_full (τ₀ := τ₀) hDd0 (by exact_mod_cast hβ) ha).2.2.2.2.2.1.limit hs hpos hT a b) hh htend) (gammaS_b_d4_full (τ₀ := τ₀) hDd0 (by exact_mod_cast hβ) ha).2.2.2.2.2.1.posDef hΘc hΘv hΘn hΘU
      (matCentBandK_box (by omega) ha hau0.le hβl hβlo hβhi hh htend hal hΘU) hKiii nobs X hX Ac hspan hk

set_option maxHeartbeats 6400000 in
/-- **`cor:matern`(c), `d ≥ 5`, `ν` unknown: REML on the paper box** (`Γ = gramLim d β₀`), given `ass:K`(iii). -/
theorem matern_d5_globalmle_reml_box_51q (hd5 : 5 ≤ d) {τ₀ a₀ β₀ τl τu al au βl βu : ℝ} (ha : 0 < a₀) (hal : 0 < al) (hβ : ((d : ℕ) : ℝ) < 2 * β₀)
    (hβl : ((d : ℕ) : ℝ) < 2 * βl) (hτl : τl < τ₀) (hτu : τ₀ < τu) (hal0 : al < a₀) (hau0 : a₀ < au)
    (hβlo : βl < β₀) (hβhi : β₀ < βu)
    (N : ℕ → ℕ) (hN : ∀ n, 0 < N n) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set (EE)} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    {Θ : Set (Jet 1)} (hΘc : IsCompact Θ) (hΘv : Convex ℝ Θ) (hΘn : Θ ∈ 𝓝 (matX0 τ₀ a₀ β₀))
    (hΘU : Θ ⊆ mBox4 τl τu al au βl βu)
    (hKiii : centKiii (matL (d := d)) (matX0 τ₀ a₀ β₀) Θ h (centDelta Dd (matL (d := d)) (matX0 τ₀ a₀ β₀) h))
    (nobs : ℕ → ℝ)
    {r₀ : ℕ} {k : ℕ → ℕ} (X : ∀ n, Matrix (Fin (N n)) (Fin r₀) ℝ) (hX : ∀ n, Function.Injective (X n).mulVec)
    (Ac : ∀ n, Matrix (Fin (N n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = N n) :
    type_of% (grid_paper_globalmle_unknown_box_reml (matern_assE_box (τ₀ := τ₀) (τl := τl) (τu := τu) (au := au) (βl := βl) (βu := βu) ha hal hβ)
      (matern_assF_box (τ₀ := τ₀) (τl := τl) (τu := τu) (au := au) (βl := βl) (βu := βu) (by omega : 4 ≤ d) ha hal)
      (mBox4_isOpen τl τu al au βl βu) (mBox4_convex τl τu al au βl βu) (mBox4_mem hτl hτu hal0 hau0 hβlo hβhi)
      matL_logScale (matCentAssKi_box (τl := τl) (τu := τu) (βu := βu) hal (by linarith) hβl) (by omega) N hN
      (0 : P3Vec 0) h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid
      (matern_hG_seq_all (τ₀ := τ₀) (by omega : 4 ≤ d) ha hβ hDd0 hh hh1 htend)
      (matern_hG2 (τ₀ := τ₀) (by omega : 4 ≤ d) ha hβ (fun hs hpos hT a b => (gammaS_b_d5_full (τ₀ := τ₀) hd5 hDd0 hβ ha).2.2.2.2.2.limit hs hpos hT a b) hh htend) (gammaS_b_d5_full (τ₀ := τ₀) hd5 hDd0 hβ ha).2.2.2.2.2.posDef hΘc hΘv hΘn hΘU
      (matCentBandK_box (by omega) ha hau0.le hβl hβlo hβhi hh htend hal hΘU) hKiii nobs X hX Ac hspan hk) :=
  grid_paper_globalmle_unknown_box_reml (matern_assE_box (τ₀ := τ₀) (τl := τl) (τu := τu) (au := au) (βl := βl) (βu := βu) ha hal hβ)
      (matern_assF_box (τ₀ := τ₀) (τl := τl) (τu := τu) (au := au) (βl := βl) (βu := βu) (by omega : 4 ≤ d) ha hal)
      (mBox4_isOpen τl τu al au βl βu) (mBox4_convex τl τu al au βl βu) (mBox4_mem hτl hτu hal0 hau0 hβlo hβhi)
      matL_logScale (matCentAssKi_box (τl := τl) (τu := τu) (βu := βu) hal (by linarith) hβl) (by omega) N hN
      (0 : P3Vec 0) h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid
      (matern_hG_seq_all (τ₀ := τ₀) (by omega : 4 ≤ d) ha hβ hDd0 hh hh1 htend)
      (matern_hG2 (τ₀ := τ₀) (by omega : 4 ≤ d) ha hβ (fun hs hpos hT a b => (gammaS_b_d5_full (τ₀ := τ₀) hd5 hDd0 hβ ha).2.2.2.2.2.limit hs hpos hT a b) hh htend) (gammaS_b_d5_full (τ₀ := τ₀) hd5 hDd0 hβ ha).2.2.2.2.2.posDef hΘc hΘv hΘn hΘU
      (matCentBandK_box (by omega) ha hau0.le hβl hβlo hβhi hh htend hal hΘU) hKiii nobs X hX Ac hspan hk

set_option maxHeartbeats 6400000 in
/-- **`cor:matern`(b), `d = 4`, `ν` unknown: profile ML over any compact convex `Θ` in the paper box `mBox4`** (`Γ = gamma4 ρ₀`), given `ass:K`(iii). -/
theorem matern_d4_globalmle_prof_box_51q {τ₀ a₀ β₀ τl τu al au βl βu : ℝ} (ha : 0 < a₀) (hal : 0 < al) (hβ : ((4 : ℕ) : ℝ) < 2 * β₀)
    (hβl : ((4 : ℕ) : ℝ) < 2 * βl) (hτl : τl < τ₀) (hτu : τ₀ < τu) (hal0 : al < a₀) (hau0 : a₀ < au)
    (hβlo : βl < β₀) (hβhi : β₀ < βu)
    (N : ℕ → ℕ) (hN : ∀ n, 0 < N n) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin 4 → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set (EuclideanSpace ℝ (Fin 4))} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin 4 → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    {Θ : Set (Jet 1)} (hΘc : IsCompact Θ) (hΘv : Convex ℝ Θ) (hΘn : Θ ∈ 𝓝 (matX0 τ₀ a₀ β₀))
    (hΘU : Θ ⊆ mBox4 τl τu al au βl βu)
    (hKiii : centKiii (matL (d := 4)) (matX0 τ₀ a₀ β₀) Θ h (centDelta Dd (matL (d := 4)) (matX0 τ₀ a₀ β₀) h))
    (nobs : ℕ → ℝ)
    {r₀ : ℕ} {k : ℕ → ℕ} (X : ∀ n, Matrix (Fin (N n)) (Fin r₀) ℝ) (hX : ∀ n, Function.Injective (X n).mulVec)
    (Ac : ∀ n, Matrix (Fin (N n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = N n) :
    type_of% (grid_paper_globalmle_unknown_box_prof (matern_assE_box (τ₀ := τ₀) (τl := τl) (τu := τu) (au := au) (βl := βl) (βu := βu) ha hal hβ)
      (matern_assF_box (τ₀ := τ₀) (τl := τl) (τu := τu) (au := au) (βl := βl) (βu := βu) (le_refl 4) ha hal)
      (mBox4_isOpen τl τu al au βl βu) (mBox4_convex τl τu al au βl βu) (mBox4_mem hτl hτu hal0 hau0 hβlo hβhi)
      matL_logScale (matCentAssKi_box (τl := τl) (τu := τu) (βu := βu) hal (by linarith) hβl) (by omega) N hN
      (0 : P3Vec 0) h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid
      (matern_hG_seq_all (τ₀ := τ₀) (le_refl 4) ha hβ hDd0 hh hh1 htend)
      (matern_hG2 (τ₀ := τ₀) (le_refl 4) ha hβ (fun hs hpos hT a b => (gammaS_b_d4_full (τ₀ := τ₀) hDd0 (by exact_mod_cast hβ) ha).2.2.2.2.2.1.limit hs hpos hT a b) hh htend) (gammaS_b_d4_full (τ₀ := τ₀) hDd0 (by exact_mod_cast hβ) ha).2.2.2.2.2.1.posDef hΘc hΘv hΘn hΘU
      (matCentBandK_box (by omega) ha hau0.le hβl hβlo hβhi hh htend hal hΘU) hKiii nobs X hX Ac hspan hk) :=
  grid_paper_globalmle_unknown_box_prof (matern_assE_box (τ₀ := τ₀) (τl := τl) (τu := τu) (au := au) (βl := βl) (βu := βu) ha hal hβ)
      (matern_assF_box (τ₀ := τ₀) (τl := τl) (τu := τu) (au := au) (βl := βl) (βu := βu) (le_refl 4) ha hal)
      (mBox4_isOpen τl τu al au βl βu) (mBox4_convex τl τu al au βl βu) (mBox4_mem hτl hτu hal0 hau0 hβlo hβhi)
      matL_logScale (matCentAssKi_box (τl := τl) (τu := τu) (βu := βu) hal (by linarith) hβl) (by omega) N hN
      (0 : P3Vec 0) h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid
      (matern_hG_seq_all (τ₀ := τ₀) (le_refl 4) ha hβ hDd0 hh hh1 htend)
      (matern_hG2 (τ₀ := τ₀) (le_refl 4) ha hβ (fun hs hpos hT a b => (gammaS_b_d4_full (τ₀ := τ₀) hDd0 (by exact_mod_cast hβ) ha).2.2.2.2.2.1.limit hs hpos hT a b) hh htend) (gammaS_b_d4_full (τ₀ := τ₀) hDd0 (by exact_mod_cast hβ) ha).2.2.2.2.2.1.posDef hΘc hΘv hΘn hΘU
      (matCentBandK_box (by omega) ha hau0.le hβl hβlo hβhi hh htend hal hΘU) hKiii nobs X hX Ac hspan hk

set_option maxHeartbeats 6400000 in
/-- **`cor:matern`(c), `d ≥ 5`, `ν` unknown: profile ML on the paper box** (`Γ = gramLim d β₀`), given `ass:K`(iii). -/
theorem matern_d5_globalmle_prof_box_51q (hd5 : 5 ≤ d) {τ₀ a₀ β₀ τl τu al au βl βu : ℝ} (ha : 0 < a₀) (hal : 0 < al) (hβ : ((d : ℕ) : ℝ) < 2 * β₀)
    (hβl : ((d : ℕ) : ℝ) < 2 * βl) (hτl : τl < τ₀) (hτu : τ₀ < τu) (hal0 : al < a₀) (hau0 : a₀ < au)
    (hβlo : βl < β₀) (hβhi : β₀ < βu)
    (N : ℕ → ℕ) (hN : ∀ n, 0 < N n) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set (EE)} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    {Θ : Set (Jet 1)} (hΘc : IsCompact Θ) (hΘv : Convex ℝ Θ) (hΘn : Θ ∈ 𝓝 (matX0 τ₀ a₀ β₀))
    (hΘU : Θ ⊆ mBox4 τl τu al au βl βu)
    (hKiii : centKiii (matL (d := d)) (matX0 τ₀ a₀ β₀) Θ h (centDelta Dd (matL (d := d)) (matX0 τ₀ a₀ β₀) h))
    (nobs : ℕ → ℝ)
    {r₀ : ℕ} {k : ℕ → ℕ} (X : ∀ n, Matrix (Fin (N n)) (Fin r₀) ℝ) (hX : ∀ n, Function.Injective (X n).mulVec)
    (Ac : ∀ n, Matrix (Fin (N n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = N n) :
    type_of% (grid_paper_globalmle_unknown_box_prof (matern_assE_box (τ₀ := τ₀) (τl := τl) (τu := τu) (au := au) (βl := βl) (βu := βu) ha hal hβ)
      (matern_assF_box (τ₀ := τ₀) (τl := τl) (τu := τu) (au := au) (βl := βl) (βu := βu) (by omega : 4 ≤ d) ha hal)
      (mBox4_isOpen τl τu al au βl βu) (mBox4_convex τl τu al au βl βu) (mBox4_mem hτl hτu hal0 hau0 hβlo hβhi)
      matL_logScale (matCentAssKi_box (τl := τl) (τu := τu) (βu := βu) hal (by linarith) hβl) (by omega) N hN
      (0 : P3Vec 0) h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid
      (matern_hG_seq_all (τ₀ := τ₀) (by omega : 4 ≤ d) ha hβ hDd0 hh hh1 htend)
      (matern_hG2 (τ₀ := τ₀) (by omega : 4 ≤ d) ha hβ (fun hs hpos hT a b => (gammaS_b_d5_full (τ₀ := τ₀) hd5 hDd0 hβ ha).2.2.2.2.2.limit hs hpos hT a b) hh htend) (gammaS_b_d5_full (τ₀ := τ₀) hd5 hDd0 hβ ha).2.2.2.2.2.posDef hΘc hΘv hΘn hΘU
      (matCentBandK_box (by omega) ha hau0.le hβl hβlo hβhi hh htend hal hΘU) hKiii nobs X hX Ac hspan hk) :=
  grid_paper_globalmle_unknown_box_prof (matern_assE_box (τ₀ := τ₀) (τl := τl) (τu := τu) (au := au) (βl := βl) (βu := βu) ha hal hβ)
      (matern_assF_box (τ₀ := τ₀) (τl := τl) (τu := τu) (au := au) (βl := βl) (βu := βu) (by omega : 4 ≤ d) ha hal)
      (mBox4_isOpen τl τu al au βl βu) (mBox4_convex τl τu al au βl βu) (mBox4_mem hτl hτu hal0 hau0 hβlo hβhi)
      matL_logScale (matCentAssKi_box (τl := τl) (τu := τu) (βu := βu) hal (by linarith) hβl) (by omega) N hN
      (0 : P3Vec 0) h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid
      (matern_hG_seq_all (τ₀ := τ₀) (by omega : 4 ≤ d) ha hβ hDd0 hh hh1 htend)
      (matern_hG2 (τ₀ := τ₀) (by omega : 4 ≤ d) ha hβ (fun hs hpos hT a b => (gammaS_b_d5_full (τ₀ := τ₀) hd5 hDd0 hβ ha).2.2.2.2.2.limit hs hpos hT a b) hh htend) (gammaS_b_d5_full (τ₀ := τ₀) hd5 hDd0 hβ ha).2.2.2.2.2.posDef hΘc hΘv hΘn hΘU
      (matCentBandK_box (by omega) ha hau0.le hβl hβlo hβhi hh htend hal hΘU) hKiii nobs X hX Ac hspan hk

end MLEJets.Bridge.MaternD4U
