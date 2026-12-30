import MLEJets.Bridge.MeanDprL2
import MLEJets.Bridge.L2InfoUnifL4
import GaussianLean.Matrices.L2CompressionUnbdd

/-!
# admissibility of the profile correction `Dpr` with unbounded envelopes

`MeanData.dAdm_Dpr_ev_l2` needs bounded symbols and envelopes that are uniformly small (`sup M ≤ ε`), false with
logarithmic envelopes. Here the Lipschitz bound of the quadratic forms is obtained from (F2) on `H` (operator norms
of the derivative matrices `Π(∂_{u_a}r)Π` small on balls) by differentiating `t ↦ ∫ r_{w(t),η}(∑yᵢφᵢ)²` under the
integral (dominated by `‖u-v‖(∑ₐMₐ)|y|²Π`, integrable by `EnvInt`):

* `L2Rep.quad_Eη_sub_le_L4`: `|yᵀ(E_{u,η} - E_{v,η})y| ≤ qε|y|²‖u-v‖` on `‖·‖ ≤ T`;
* `MeanData.dAdm_Dpr_ev_L4`: `Dpr` eventually admissible from (F1), (E), (F2) on `𝒰ₙ × H`, `EnvInt`, measurability and
  `|r_{0,η}|Π ∈ L¹`.

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge.L2Rep

open MeasureTheory Filter Topology Matrix Set GaussianLean GaussianLean.L2Compression GaussianLean.Skeleton.LK
  MLEJets.Bridge
open scoped Matrix.Norms.L2Operator

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {m : ℕ → ℕ}
variable {X : Type*} [MeasurableSpace X] {R : L2Rep q N m X}

/-- `|Dr(h)| ≤ ‖h‖∑ₐMₐ` under (E). -/
lemma abs_Dr_apply_le {n : ℕ} {w : Fin q → ℝ} {η : N} (hE : R.Ept n w η) (x : X) (h : Fin q → ℝ) :
    |R.Dr n w η x h| ≤ ‖h‖ * ∑ a, R.M n a x := by
  rw [clm_apply_eq_sum (R.Dr n w η x) h]
  calc |∑ a, h a * R.Dr n w η x (Pi.single a 1)| ≤ ∑ a, |h a| * |R.Dr n w η x (Pi.single a 1)| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
        exact Finset.sum_congr rfl fun a _ => abs_mul _ _
    _ ≤ ∑ a, ‖h‖ * R.M n a x := Finset.sum_le_sum fun a _ =>
        mul_le_mul (by simpa using norm_le_pi_norm h a) ((hE x).2.2.1 a) (abs_nonneg _) (norm_nonneg _)
    _ = ‖h‖ * ∑ a, R.M n a x := by rw [Finset.mul_sum]

set_option maxHeartbeats 1000000 in
/-- **`|yᵀ(E_{u,η} - E_{v,η})y| ≤ qε|y|²‖u-v‖`, unbounded envelopes** (see the module docstring). -/
theorem quad_Eη_sub_le_L4 {n : ℕ} {T ε : ℝ} {η : N} (hT : 0 ≤ T) (hε : 0 ≤ ε)
    (hE : ∀ w ∈ Metric.closedBall (0 : Fin q → ℝ) (T + 1), R.Ept n w η)
    (hrm : ∀ w, AEStronglyMeasurable (R.r n w η) (R.ν n))
    (hdm : ∀ w a, AEStronglyMeasurable (R.dr n a w η) (R.ν n))
    (hI : R.EnvInt n)
    (hr0 : Integrable (fun x => |R.r n 0 η x| * chrW (R.φ n) x) (R.ν n))
    (hF2 : ∀ w : Fin q → ℝ, ‖w‖ ≤ T → ∀ a, ‖l2Mat (R.ν n) (R.φ n) (R.dr n a w η)‖ ≤ ε)
    {u v : Fin q → ℝ} (hu : ‖u‖ ≤ T) (hv : ‖v‖ ≤ T) (y : Fin (m n) → ℝ) :
    |y ⬝ᵥ R.Eη n u η *ᵥ y - y ⬝ᵥ R.Eη n v η *ᵥ y| ≤ q * ε * (y ⬝ᵥ y) * ‖u - v‖ := by
  have hφ := R.ortho n
  have hS := R.int_sumM n hI
  have h0b : (0 : Fin q → ℝ) ∈ Metric.closedBall (0 : Fin q → ℝ) (T + 1) :=
    Metric.mem_closedBall_self (by linarith)
  have hM0 : ∀ a x, 0 ≤ R.M n a x := fun a x => (abs_nonneg _).trans ((hE 0 h0b x).2.2.1 a)
  have hS0 : ∀ x, 0 ≤ ∑ a, R.M n a x := fun x => Finset.sum_nonneg fun a _ => hM0 a x
  have hc0 : ∀ x, 0 ≤ chrW (R.φ n) x := chrW_nonneg _
  have hyy0 : 0 ≤ y ⬝ᵥ y := by
    simp only [dotProduct]; exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  -- integrability of `|r_{w,η}|Π` on the ball
  have hrw : ∀ w ∈ Metric.closedBall (0 : Fin q → ℝ) (T + 1),
      Integrable (fun x => |R.r n w η x| * chrW (R.φ n) x) (R.ν n) := by
    intro w hw
    have hpt : ∀ x, |R.r n w η x| ≤ |R.r n 0 η x| + (T + 1) * ∑ a, R.M n a x := by
      intro x
      have hb : ∀ z ∈ Metric.closedBall (0 : Fin q → ℝ) (T + 1), ‖R.Dr n z η x‖ ≤ ∑ a, R.M n a x :=
        fun z hz => ContinuousLinearMap.opNorm_le_bound _ (hS0 x) fun h => by
          rw [Real.norm_eq_abs, mul_comm]; exact abs_Dr_apply_le (hE z hz) x h
      have hmv := (convex_closedBall (0 : Fin q → ℝ) (T + 1)).norm_image_sub_le_of_norm_hasFDerivWithin_le
        (f := fun z => R.r n z η x) (fun z hz => ((hE z hz x).1).hasFDerivWithinAt) hb h0b hw
      rw [Real.norm_eq_abs, sub_zero] at hmv
      have hw' : ‖w‖ ≤ T + 1 := mem_closedBall_zero_iff.1 hw
      have h1 := abs_sub_abs_le_abs_sub (R.r n w η x) (R.r n 0 η x)
      have h2 : (∑ a, R.M n a x) * ‖w‖ ≤ (T + 1) * ∑ a, R.M n a x := by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_right hw' (hS0 x)
      linarith
    refine (hr0.add (hS.const_mul (T + 1))).mono'
      ((continuous_abs.comp_aestronglyMeasurable (hrm w)).mul (integrable_chrW hφ).aestronglyMeasurable)
      (ae_of_all _ fun x => ?_)
    rw [Pi.add_apply, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (hc0 x)),
      abs_of_nonneg (hS0 x)]
    have := mul_le_mul_of_nonneg_right (hpt x) (hc0 x)
    linarith
  -- the weight `g = (∑ yᵢφᵢ)²`
  set g : X → ℝ := fun x => lin (R.φ n) y x ^ 2 with hgdef
  have hgm : AEStronglyMeasurable g (R.ν n) := (aestronglyMeasurable_lin hφ y).pow 2
  have hg0 : ∀ x, 0 ≤ g x := fun x => sq_nonneg _
  have hgle : ∀ x, g x ≤ (y ⬝ᵥ y) * chrW (R.φ n) x := fun x => lin_sq_le' _ y x
  have hq : ∀ {h : X → ℝ}, AEStronglyMeasurable h (R.ν n) →
      Integrable (fun x => |h x| * chrW (R.φ n) x) (R.ν n) →
      y ⬝ᵥ (l2Mat (R.ν n) (R.φ n) h *ᵥ y) = ∫ x, h x * g x ∂R.ν n :=
    fun hm hi => quad_l2Mat_of_integrable hφ hm hi y
  have hint_g : ∀ {h : X → ℝ}, AEStronglyMeasurable h (R.ν n) →
      Integrable (fun x => |h x| * chrW (R.φ n) x) (R.ν n) → Integrable (fun x => h x * g x) (R.ν n) := by
    intro h hm hi
    refine (hi.const_mul (y ⬝ᵥ y)).mono' (hm.mul hgm) (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hg0 x)]
    have := mul_le_mul_of_nonneg_left (hgle x) (abs_nonneg (h x))
    linarith
  -- the segment
  set w : ℝ → Fin q → ℝ := fun t => v + t • (u - v) with hwdef
  have hwT : ∀ t ∈ Icc (0 : ℝ) 1, ‖w t‖ ≤ T := fun t ht => by
    have e : w t = (1 - t) • v + t • u := by
      simp only [hwdef, smul_sub, sub_smul, one_smul]; abel
    rw [e]
    calc ‖(1 - t) • v + t • u‖ ≤ ‖(1 - t) • v‖ + ‖t • u‖ := norm_add_le _ _
      _ = (1 - t) * ‖v‖ + t * ‖u‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith [ht.2]), Real.norm_of_nonneg ht.1]
      _ ≤ (1 - t) * T + t * T := add_le_add (mul_le_mul_of_nonneg_left hv (by linarith [ht.2]))
          (mul_le_mul_of_nonneg_left hu ht.1)
      _ = T := by ring
  set ρ : ℝ := 1 / (‖u - v‖ + 1) with hρ
  have hρ0 : 0 < ρ := by positivity
  have hwball : ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Metric.ball t ρ, w t' ∈ Metric.closedBall (0 : Fin q → ℝ) (T + 1) := by
    intro t ht t' ht'
    rw [mem_closedBall_zero_iff]
    have hd : |t' - t| < ρ := by rw [← Real.dist_eq]; exact ht'
    have e : w t' = w t + (t' - t) • (u - v) := by simp only [hwdef, sub_smul]; abel
    rw [e]
    have hρ1 : |t' - t| * ‖u - v‖ ≤ 1 := by
      have h1 : |t' - t| * ‖u - v‖ ≤ ρ * ‖u - v‖ := mul_le_mul_of_nonneg_right hd.le (norm_nonneg _)
      have h2 : ρ * ‖u - v‖ ≤ 1 := by
        rw [hρ, div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]; linarith
      linarith
    calc ‖w t + (t' - t) • (u - v)‖ ≤ ‖w t‖ + ‖(t' - t) • (u - v)‖ := norm_add_le _ _
      _ = ‖w t‖ + |t' - t| * ‖u - v‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ T + 1 := by linarith [hwT t ht]
  -- derivative of `F t = ∫ r_{w(t)} g`
  have hdrm : ∀ z, AEStronglyMeasurable (fun x => R.Dr n z η x (u - v)) (R.ν n) := fun z => by
    have e : (fun x => R.Dr n z η x (u - v)) = fun x => ∑ a, (u - v) a * R.dr n a z η x :=
      funext fun x => clm_apply_eq_sum (R.Dr n z η x) (u - v)
    rw [e]
    exact Finset.aestronglyMeasurable_fun_sum _ fun a _ => (hdm z a).const_mul _
  have hderiv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun t => ∫ x, R.r n (w t) η x * g x ∂R.ν n)
      (∫ x, R.Dr n (w t) η x (u - v) * g x ∂R.ν n) t := by
    intro t ht
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds t hρ0)
      (F := fun t x => R.r n (w t) η x * g x) (F' := fun t x => R.Dr n (w t) η x (u - v) * g x)
      (Eventually.of_forall fun t' => (hrm _).mul hgm)
      (hint_g (hrm _) (hrw _ (hwball t ht t (Metric.mem_ball_self hρ0))))
      ((hdrm _).mul hgm)
      (bound := fun x => ‖u - v‖ * ((y ⬝ᵥ y) * (|∑ b, R.M n b x| * chrW (R.φ n) x)))
      (ae_of_all _ fun x t' ht' => ?_) ((hS.const_mul (y ⬝ᵥ y)).const_mul ‖u - v‖)
      (ae_of_all _ fun x t' ht' => ?_)).2
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hg0 x), abs_of_nonneg (hS0 x)]
      have h1 := abs_Dr_apply_le (hE _ (hwball t ht t' ht')) x (u - v)
      calc |R.Dr n (w t') η x (u - v)| * g x ≤ (‖u - v‖ * ∑ a, R.M n a x) * ((y ⬝ᵥ y) * chrW (R.φ n) x) :=
            mul_le_mul h1 (hgle x) (hg0 x) (mul_nonneg (norm_nonneg _) (hS0 x))
        _ = _ := by ring
    · have hw' : HasDerivAt w (u - v) t' := by
        have := ((hasDerivAt_id t').smul_const (u - v)).const_add v
        rw [one_smul] at this
        exact this
      exact ((hE _ (hwball t ht t' ht') x).1.comp_hasDerivAt t' hw').mul_const (g x)
  -- bound on the derivative
  have hdrint : ∀ z ∈ Metric.closedBall (0 : Fin q → ℝ) (T + 1), ∀ a,
      Integrable (fun x => |R.dr n a z η x| * chrW (R.φ n) x) (R.ν n) := fun z hz a =>
    hS.mono' ((continuous_abs.comp_aestronglyMeasurable (hdm z a)).mul
      (integrable_chrW hφ).aestronglyMeasurable) (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (hc0 x)), abs_of_nonneg (hS0 x)]
        refine mul_le_mul_of_nonneg_right ?_ (hc0 x)
        exact ((hE z hz x).2.2.1 a).trans
          (Finset.single_le_sum (f := fun b => R.M n b x) (fun b _ => hM0 b x) (Finset.mem_univ a)))
  have hbd : ∀ t ∈ Ico (0 : ℝ) 1, ‖∫ x, R.Dr n (w t) η x (u - v) * g x ∂R.ν n‖ ≤ q * ε * (y ⬝ᵥ y) * ‖u - v‖ := by
    intro t ht
    have ht' : t ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self ht
    have hz := hwball t ht' t (Metric.mem_ball_self hρ0)
    have e1 : (fun x => R.Dr n (w t) η x (u - v) * g x) = fun x => ∑ a, (u - v) a * (R.dr n a (w t) η x * g x) :=
      funext fun x => by
        rw [clm_apply_eq_sum (R.Dr n (w t) η x) (u - v), Finset.sum_mul]
        exact Finset.sum_congr rfl fun a _ => by simp only [L2Rep.dr]; ring
    rw [e1, integral_finsetSum _ fun a _ => (hint_g (hdm _ a) (hdrint _ hz a)).const_mul _]
    simp only [integral_const_mul]
    rw [Real.norm_eq_abs]
    calc |∑ a, (u - v) a * ∫ x, R.dr n a (w t) η x * g x ∂R.ν n|
        ≤ ∑ a : Fin q, |(u - v) a| * (ε * (y ⬝ᵥ y)) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
          rw [abs_mul]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          rw [← hq (hdm _ a) (hdrint _ hz a)]
          exact (abs_dotProduct_mulVec_le_opNorm _ y).trans
            (mul_le_mul_of_nonneg_right (hF2 _ (hwT t ht') a) hyy0)
      _ ≤ ∑ _a : Fin q, ‖u - v‖ * (ε * (y ⬝ᵥ y)) := Finset.sum_le_sum fun a _ =>
          mul_le_mul_of_nonneg_right (by simpa using norm_le_pi_norm (u - v) a) (mul_nonneg hε hyy0)
      _ = q * ε * (y ⬝ᵥ y) * ‖u - v‖ := by simp [Finset.sum_const]; ring
  -- mean value inequality on `[0,1]`
  have hmv := norm_image_sub_le_of_norm_deriv_le_segment'
    (f := fun t => ∫ x, R.r n (w t) η x * g x ∂R.ν n)
    (fun t ht => (hderiv t ht).hasDerivWithinAt) hbd 1 (right_mem_Icc.2 zero_le_one)
  have ew1 : w 1 = u := by simp [hwdef]
  have ew0 : w 0 = v := by simp [hwdef]
  simp only [ew1, ew0, sub_zero, mul_one] at hmv
  have hu1 : u ∈ Metric.closedBall (0 : Fin q → ℝ) (T + 1) := mem_closedBall_zero_iff.2 (by linarith)
  have hv1 : v ∈ Metric.closedBall (0 : Fin q → ℝ) (T + 1) := mem_closedBall_zero_iff.2 (by linarith)
  show |y ⬝ᵥ (l2Mat (R.ν n) (R.φ n) (R.r n u η) *ᵥ y) - y ⬝ᵥ (l2Mat (R.ν n) (R.φ n) (R.r n v η) *ᵥ y)| ≤ _
  rw [hq (hrm u) (hrw u hu1), hq (hrm v) (hrw v hv1), ← Real.norm_eq_abs]
  exact hmv

end MLEJets.Bridge.L2Rep

namespace MLEJets.MeanE

open MeasureTheory Filter Topology Matrix GaussianLean.Skeleton.LK GaussianLean Set MLEJets.Bridge
  GaussianLean.L2Compression

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {m : ℕ → ℕ}

namespace MeanData

variable {r₀ : ℕ} (D : MeanData m q N r₀)

/-- **`Dpr` eventually admissible, unbounded envelopes** (see the module docstring). -/
theorem dAdm_Dpr_ev_L4 {X : Type*} [MeasurableSpace X] {R : L2Rep q N m X}
    {V : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ} (hW : R.WhitensCov D.C.Sig V) (hη : R.η₀ = D.C.η₀)
    {U 𝒰 : ℕ → Set (Fin q → ℝ)} {H : Set N} {c₁ C₁ : ℝ} (hc₁ : 0 < c₁) (hS : R.SpecOn 𝒰 H c₁ C₁)
    (hE : R.HE 𝒰 H) (hF2 : R.HF2 H)
    (hrm : ∀ n u η, AEStronglyMeasurable (R.r n u η) (R.ν n))
    (hdm : ∀ n a u η, AEStronglyMeasurable (R.dr n a u η) (R.ν n)) (hI : ∀ᶠ n in atTop, R.EnvInt n)
    (hr0 : ∀ᶠ n in atTop, ∀ η ∈ H, Integrable (fun x => |R.r n 0 η x| * chrW (R.φ n) x) (R.ν n))
    (hball : ∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : Fin q → ℝ) T ⊆ 𝒰 n) (hU : ∀ᶠ n in atTop, U n ⊆ 𝒰 n) :
    ∃ D' : ℕ → (Fin q → ℝ) → N → ℝ, DAdm D' U H ∧ ∀ᶠ n in atTop, D' n = D.Dpr n := by
  refine D.dAdm_Dpr_ev_gen (V := V) (E := fun n u η => R.Eη n u η)
    (fun n u η => l2Mat_isHermitian _ _) (fun n u η => sig_eq_of_whitens_l2 D.C hW n u η)
    (fun n => by
      show l2Mat (R.ν n) (R.φ n) (R.r n 0 D.C.η₀) = 0
      have : R.r n 0 D.C.η₀ = 0 := funext fun x => hη ▸ R.r_zero n x
      rw [this]; ext i l; simp [l2Mat]) hc₁ hS ?_ hball hU
  intro T ε hT hε
  filter_upwards [hF2 T ε hε, hE, hI, hr0, hball (T + 1)] with n h2 hEn hIn hr0n hbn u v hu hv η hη y
  exact L2Rep.quad_Eη_sub_le_L4 hT hε.le (fun w hw => hEn w (hbn hw) η hη) (fun w => hrm n w η)
    (fun w a => hdm n a w η) hIn (hr0n η hη) (fun w hw a => h2 w hw η hη a) hu hv y

end MeanData

end MLEJets.MeanE
