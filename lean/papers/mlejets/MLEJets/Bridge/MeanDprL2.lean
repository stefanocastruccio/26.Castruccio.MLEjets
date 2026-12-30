import MLEJets.Bridge.ConcreteMean
import MLEJets.Bridge.L2ResSymb
import MLEJets.Bridge.L2KLLower
import MLEJets.Bridge.L2RemlContr

/-!
# Admissibility of the profile correction `Dpr` on the `L²` route

`MeanData.dAdm_Dpr_ev` (`ConcreteMean`) derives the eventual admissibility of the profile correction
`Dprₙ(u,η) = ½(log det MᵀΣ_{u,η}⁻¹M - log det MᵀΣ₀⁻¹M)` (`sec:lk-proofe`) from a finite representation. Here:

* `MeanData.dAdm_Dpr_ev_gen`: the same argument for **any** whitened form `Σₙ(u,η) = Vₙ(I + Eₙ(u,η))Vₙᵀ`
  (`E` symmetric, `E(0,η₀) = 0`) with (F1) (spectrum of `I + E` in `[c₁,C₁]` on `𝒰ₙ × H`) and a Lipschitz bound in
  `u` on balls for the quadratic forms of `E` with small constant (the role of (E) + (F2));
* `L2Rep.quad_l2Mat_sub_le`: that Lipschitz bound for `E = ΠR_{u,η}Π` (`L²` form) from (E) on the ball (pointwise
  mean value inequality) and bounded symbols: `|yᵀ(E_u - E_v)y| ≤ qδ|y|²‖u-v‖` when `|∂_{u_a}r| ≤ δ`;
* `MeanData.dAdm_Dpr_ev_l2`: **the `L²` form of `dAdm_Dpr_ev`**, from (F1), (E), bounded symbols on `𝒰ₙ × H`, the
  balls in `𝒰ₙ`, `Uₙ ⊆ 𝒰ₙ` and envelopes uniformly small (`sup_x M_{n,a}(x) → 0`).

No `sorry`, no `axiom`.
-/

namespace MLEJets.MeanE

open MeasureTheory Filter Topology Matrix ProbabilityTheory GaussianLean.Skeleton.LK GaussianLean Set
open MLEJets.Bridge GaussianLean.L2Compression
open AsymptoticStats (abs_le_of_log_bracket)

set_option linter.unusedSectionVars false

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {m : ℕ → ℕ}

namespace MeanData

variable {r₀ : ℕ} (D : MeanData m q N r₀)

/-- **`Dpr` eventually admissible, for any whitened form** (the argument of `dAdm_Dpr_ev` with the finite
representation replaced by `Σ = V(I+E)Vᵀ` and the quadratic-form Lipschitz bound `hLip`). -/
theorem dAdm_Dpr_ev_gen {V : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ}
    {E : ∀ n, (Fin q → ℝ) → N → Matrix (Fin (m n)) (Fin (m n)) ℝ} (hEh : ∀ n u η, (E n u η).IsHermitian)
    (hSig : ∀ n u η, D.C.Sig n u η = V n * (1 + E n u η) * (V n)ᵀ) (hE0 : ∀ n, E n 0 D.C.η₀ = 0)
    {U 𝒰 : ℕ → Set (Fin q → ℝ)} {H : Set N} {c₁ C₁ : ℝ} (hc₁ : 0 < c₁)
    (hS : ∀ᶠ n in atTop, ∀ u ∈ 𝒰 n, ∀ η ∈ H, ∀ i,
      c₁ ≤ 1 + (hEh n u η).eigenvalues i ∧ 1 + (hEh n u η).eigenvalues i ≤ C₁)
    (hLip : ∀ T ε : ℝ, 0 ≤ T → 0 < ε → ∀ᶠ n in atTop, ∀ u v : Fin q → ℝ, ‖u‖ ≤ T → ‖v‖ ≤ T → ∀ η ∈ H,
      ∀ y : Fin (m n) → ℝ, |y ⬝ᵥ E n u η *ᵥ y - y ⬝ᵥ E n v η *ᵥ y| ≤ q * ε * (y ⬝ᵥ y) * ‖u - v‖)
    (hball : ∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : Fin q → ℝ) T ⊆ 𝒰 n) (hU : ∀ᶠ n in atTop, U n ⊆ 𝒰 n) :
    ∃ D' : ℕ → (Fin q → ℝ) → N → ℝ, DAdm D' U H ∧ ∀ᶠ n in atTop, D' n = D.Dpr n := by
  have hqw : ∀ n u η (x : Fin (m n) → ℝ),
      x ⬝ᵥ D.C.Sig n u η *ᵥ x = ((V n)ᵀ *ᵥ x) ⬝ᵥ (1 + E n u η) *ᵥ ((V n)ᵀ *ᵥ x) := fun n u η x => by
    have h2 := AsymptoticStats.dotProduct_congr_rect (V n)ᵀ (1 + E n u η) x
    rw [transpose_transpose] at h2
    rw [hSig, h2]
  have hq1 : ∀ n, (∀ u ∈ 𝒰 n, ∀ η ∈ H, ∀ i,
      c₁ ≤ 1 + (hEh n u η).eigenvalues i ∧ 1 + (hEh n u η).eigenvalues i ≤ C₁) →
      ∀ u ∈ 𝒰 n, ∀ η ∈ H, ∀ y : Fin (m n) → ℝ,
        c₁ * (y ⬝ᵥ y) ≤ y ⬝ᵥ (1 + E n u η) *ᵥ y ∧ y ⬝ᵥ (1 + E n u η) *ᵥ y ≤ C₁ * (y ⬝ᵥ y) :=
    fun n hn u hu η hη y => AsymptoticStats.quad_one_add_mem_of_eigenvalues _ (hn u hu η hη) y
  have hq0 : ∀ n (x : Fin (m n) → ℝ), x ⬝ᵥ D.C.Sig n 0 D.C.η₀ *ᵥ x = ((V n)ᵀ *ᵥ x) ⬝ᵥ ((V n)ᵀ *ᵥ x) := by
    intro n x
    rw [hqw, hE0, add_zero, one_mulVec]
  have hadd : ∀ n u η (y : Fin (m n) → ℝ), y ⬝ᵥ (1 + E n u η) *ᵥ y = y ⬝ᵥ y + y ⬝ᵥ E n u η *ᵥ y :=
    fun n u η y => by rw [add_mulVec, one_mulVec, dotProduct_add]
  set b := max C₁ c₁
  have hb : 0 < b := lt_of_lt_of_le hc₁ (le_max_right _ _)
  set Cb := (r₀ : ℝ) * (|Real.log c₁| + |Real.log b|) / 2
  have hbound : ∀ n, (∀ u ∈ 𝒰 n, ∀ η ∈ H, ∀ i,
      c₁ ≤ 1 + (hEh n u η).eigenvalues i ∧ 1 + (hEh n u η).eigenvalues i ≤ C₁) →
      ∀ u ∈ 𝒰 n, ∀ η ∈ H, |D.Dpr n u η| ≤ Cb := by
    intro n hn u hu η hη
    have hbr : ∀ x : Fin (m n) → ℝ, c₁ * (x ⬝ᵥ D.C.Sig n 0 D.C.η₀ *ᵥ x) ≤ x ⬝ᵥ D.C.Sig n u η *ᵥ x ∧
        x ⬝ᵥ D.C.Sig n u η *ᵥ x ≤ b * (x ⬝ᵥ D.C.Sig n 0 D.C.η₀ *ᵥ x) := fun x => by
      rw [hq0, hqw n u η x]
      obtain ⟨l, r⟩ := hq1 n hn u hu η hη ((V n)ᵀ *ᵥ x)
      exact ⟨l, r.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (GaussianLean.dotProduct_self_nonneg' _))⟩
    obtain ⟨l, r⟩ := AsymptoticStats.log_det_congr_inv_sub_mem (D.C.Sig_pd n u η) (D.C.Sig_pd n 0 D.C.η₀) hc₁ hb
      hbr (D.M_inj n)
    rw [Real.log_inv] at l r
    have hr : (0 : ℝ) ≤ r₀ := Nat.cast_nonneg _
    have e1 := mul_le_mul_of_nonneg_left (neg_le_neg (le_abs_self (Real.log b))) hr
    have e2 := mul_le_mul_of_nonneg_left (neg_le_abs (Real.log c₁)) hr
    have e3 := mul_nonneg hr (abs_nonneg (Real.log c₁))
    have e4 := mul_nonneg hr (abs_nonneg (Real.log b))
    have hCb : Cb = (r₀ : ℝ) * (|Real.log c₁| + |Real.log b|) / 2 := rfl
    unfold Dpr
    rw [abs_le]
    constructor <;> nlinarith
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (hS.and hU)
  classical
  refine ⟨fun n => if N₀ ≤ n then D.Dpr n else fun _ _ => 0, ⟨⟨Cb, fun n u hu η hη => ?_⟩, ?_⟩, ?_⟩
  · by_cases hn : N₀ ≤ n
    · simp only [hn, ↓reduceIte]
      exact hbound n (hN₀ n hn).1 u ((hN₀ n hn).2 hu) η hη
    · simp only [hn, ↓reduceIte, abs_zero]
      positivity
  · intro T ε₀ hε₀
    set T' := max T 0
    have hT' : 0 ≤ T' := le_max_right _ _
    set ε := min (c₁ / (4 * (q * T' + 1))) (ε₀ * c₁ / (r₀ * q + 1))
    have hε : 0 < ε := lt_min (by positivity) (by positivity)
    have hε1 : ε ≤ c₁ / (4 * (q * T' + 1)) := min_le_left _ _
    have hε2 : ε ≤ ε₀ * c₁ / (r₀ * q + 1) := min_le_right _ _
    filter_upwards [eventually_ge_atTop N₀, hLip T' ε hT' hε, hball T', hS] with n hn hLn hbn hSn
    intro u v hu hv η hη
    simp only [hn, ↓reduceIte]
    have hu' : ‖u‖ ≤ T' := hu.trans (le_max_left _ _)
    have hv' : ‖v‖ ≤ T' := hv.trans (le_max_left _ _)
    have hvU : v ∈ 𝒰 n := hbn (mem_closedBall_zero_iff.2 hv')
    set t := q * ε * ‖u - v‖ / c₁
    have hduv : ‖u - v‖ ≤ 2 * T' := (norm_sub_le _ _).trans (by linarith)
    have ht0 : 0 ≤ t := by positivity
    have hqε : (q : ℝ) * ε * (2 * T') ≤ c₁ / 2 := by
      have h4 : (q : ℝ) * T' * ε ≤ (q * T' + 1) * ε := by nlinarith
      have h5 : (q * T' + 1) * ε ≤ c₁ / 4 := by
        rw [le_div_iff₀ (by positivity)] at hε1; nlinarith
      nlinarith
    have ht2 : t ≤ 1 / 2 := by
      rw [div_le_iff₀ hc₁]
      have : (q : ℝ) * ε * ‖u - v‖ ≤ q * ε * (2 * T') := by gcongr
      linarith
    have hbr : ∀ x : Fin (m n) → ℝ, (1 - t) * (x ⬝ᵥ D.C.Sig n v η *ᵥ x) ≤ x ⬝ᵥ D.C.Sig n u η *ᵥ x ∧
        x ⬝ᵥ D.C.Sig n u η *ᵥ x ≤ (1 + t) * (x ⬝ᵥ D.C.Sig n v η *ᵥ x) := fun x => by
      rw [hqw n u η x, hqw n v η x]
      set y := (V n)ᵀ *ᵥ x
      have hl := hLn u v hu' hv' η hη y
      have hP := (hq1 n hSn v hvU η hη y).1
      rw [hadd, hadd] at *
      have hyy := GaussianLean.dotProduct_self_nonneg' y
      have key : (q : ℝ) * ε * (y ⬝ᵥ y) * ‖u - v‖ ≤ t * (y ⬝ᵥ y + y ⬝ᵥ E n v η *ᵥ y) := by
        have : (q : ℝ) * ε * (y ⬝ᵥ y) * ‖u - v‖ = t * (c₁ * (y ⬝ᵥ y)) := by
          simp only [t]; field_simp
        rw [this]; exact mul_le_mul_of_nonneg_left hP ht0
      rw [abs_le] at hl
      constructor <;> nlinarith
    obtain ⟨l, r⟩ := AsymptoticStats.log_det_congr_inv_sub_mem (D.C.Sig_pd n u η) (D.C.Sig_pd n v η)
      (by linarith) (by linarith) hbr (D.M_inj n)
    have hΔ := abs_le_of_log_bracket (Nat.cast_nonneg r₀) ht0 ht2 l r
    have e : D.Dpr n u η - D.Dpr n v η = (1 / 2) *
        (Real.log ((D.Mx n)ᵀ * (D.C.Sig n u η)⁻¹ * D.Mx n).det -
          Real.log ((D.Mx n)ᵀ * (D.C.Sig n v η)⁻¹ * D.Mx n).det) := by
      unfold Dpr; ring
    rw [e, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hfin : (r₀ : ℝ) * t ≤ ε₀ * ‖u - v‖ := by
      have h6 : (r₀ : ℝ) * q * ε ≤ ε₀ * c₁ := by
        rw [le_div_iff₀ (by positivity)] at hε2
        nlinarith [Nat.cast_nonneg (α := ℝ) r₀, Nat.cast_nonneg (α := ℝ) q]
      simp only [t]
      rw [mul_div_assoc', div_le_iff₀ hc₁]
      have := mul_le_mul_of_nonneg_right h6 (norm_nonneg (u - v))
      nlinarith
    nlinarith
  · filter_upwards [eventually_ge_atTop N₀] with n hn
    simp only [hn, ↓reduceIte]

end MeanData

end MLEJets.MeanE

/-! ### The quadratic-form Lipschitz bound, `L²` form -/

namespace MLEJets.Bridge.L2Rep

open MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.L2Compression GaussianLean.Skeleton.LK MLEJets.Bridge

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {m : ℕ → ℕ}
variable {X : Type*} [MeasurableSpace X] (R : L2Rep q N m X)

/-- **`|yᵀ(E_{u,η} - E_{v,η})y| ≤ qδ|y|²‖u-v‖`** on the ball `‖·‖ ≤ T`, when `r_{·,η}(x)` has `u`-derivative `Dr` on
the ball with `|∂_{u_a}r| ≤ δ` pointwise and `r_{u,η}`, `r_{v,η}` are bounded symbols (pointwise mean value
inequality and `yᵀ(ΠGΠ)y = ∫ g(∑yᵢφᵢ)²`, `∫(∑yᵢφᵢ)² = |y|²`). -/
theorem quad_Eη_sub_le {n : ℕ} {T δ : ℝ} {η : N} (hδ : 0 ≤ δ)
    (hE : ∀ w ∈ Metric.closedBall (0 : Fin q → ℝ) T, ∀ x, HasFDerivAt (fun v => R.r n v η x) (R.Dr n w η x) w)
    (hD : ∀ w ∈ Metric.closedBall (0 : Fin q → ℝ) T, ∀ x a, |R.Dr n w η x (Pi.single a 1)| ≤ δ)
    {u v : Fin q → ℝ} (hu : ‖u‖ ≤ T) (hv : ‖v‖ ≤ T) {Bu Bv : ℝ} (hbu : BddSymb (R.ν n) (R.r n u η) Bu)
    (hbv : BddSymb (R.ν n) (R.r n v η) Bv) (y : Fin (m n) → ℝ) :
    |y ⬝ᵥ R.Eη n u η *ᵥ y - y ⬝ᵥ R.Eη n v η *ᵥ y| ≤ q * δ * (y ⬝ᵥ y) * ‖u - v‖ := by
  have hφ := R.ortho n
  have hint : ∀ {g : X → ℝ} {B : ℝ}, BddSymb (R.ν n) g B →
      Integrable (fun x => g x * lin (R.φ n) y x ^ 2) (R.ν n) := fun hg => by
    have := (memLp_symb_mul hφ hg (memLp_lin hφ y)).integrable_mul (memLp_lin hφ y)
    refine this.congr (ae_of_all _ fun x => ?_)
    simp only [Pi.mul_apply]; ring
  -- pointwise mean value bound
  have hpt : ∀ x, |R.r n u η x - R.r n v η x| ≤ q * δ * ‖u - v‖ := by
    intro x
    have hb : ∀ w ∈ Metric.closedBall (0 : Fin q → ℝ) T, ‖R.Dr n w η x‖ ≤ q * δ := by
      intro w hw
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h => ?_
      rw [clm_apply_eq_sum (R.Dr n w η x) h, Real.norm_eq_abs]
      calc |∑ a, h a * R.Dr n w η x (Pi.single a 1)| ≤ ∑ a, |h a| * |R.Dr n w η x (Pi.single a 1)| := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
            exact Finset.sum_congr rfl fun a _ => abs_mul _ _
        _ ≤ ∑ _a : Fin q, ‖h‖ * δ := Finset.sum_le_sum fun a _ =>
            mul_le_mul (by simpa using norm_le_pi_norm h a) (hD w hw x a) (abs_nonneg _) (norm_nonneg _)
        _ = q * δ * ‖h‖ := by simp [Finset.sum_const]; ring
    have hmv := (convex_closedBall (0 : Fin q → ℝ) T).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := fun w => R.r n w η x) (fun w hw => (hE w hw x).hasFDerivWithinAt) hb
      (mem_closedBall_zero_iff.2 hv) (mem_closedBall_zero_iff.2 hu)
    rwa [Real.norm_eq_abs] at hmv
  have hq : ∀ {g : X → ℝ} {B : ℝ}, BddSymb (R.ν n) g B →
      y ⬝ᵥ l2Mat (R.ν n) (R.φ n) g *ᵥ y = ∫ x, g x * lin (R.φ n) y x ^ 2 ∂R.ν n :=
    fun hg => quad_l2Mat hφ hg y
  show |y ⬝ᵥ l2Mat (R.ν n) (R.φ n) (R.r n u η) *ᵥ y - y ⬝ᵥ l2Mat (R.ν n) (R.φ n) (R.r n v η) *ᵥ y| ≤ _
  rw [hq hbu, hq hbv, ← integral_sub (hint hbu) (hint hbv), ← Real.norm_eq_abs]
  have hl2 : Integrable (fun x => lin (R.φ n) y x ^ 2) (R.ν n) := (memLp_lin hφ y).integrable_sq
  have hyy : ∫ x, lin (R.φ n) y x ^ 2 ∂R.ν n = y ⬝ᵥ y := by
    rw [integral_lin_sq hφ, dotProduct]; exact Finset.sum_congr rfl fun i _ => sq _
  calc ‖∫ x, (R.r n u η x * lin (R.φ n) y x ^ 2 - R.r n v η x * lin (R.φ n) y x ^ 2) ∂R.ν n‖
      ≤ ∫ x, (q * δ * ‖u - v‖) * lin (R.φ n) y x ^ 2 ∂R.ν n := by
        refine norm_integral_le_of_norm_le (hl2.const_mul _) (ae_of_all _ fun x => ?_)
        rw [← sub_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (lin (R.φ n) y x))]
        exact mul_le_mul_of_nonneg_right (hpt x) (sq_nonneg _)
    _ = q * δ * (y ⬝ᵥ y) * ‖u - v‖ := by rw [integral_const_mul, hyy]; ring

end MLEJets.Bridge.L2Rep

namespace MLEJets.MeanE

open MeasureTheory Filter Topology Matrix GaussianLean.Skeleton.LK GaussianLean Set MLEJets.Bridge
  GaussianLean.L2Compression

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {m : ℕ → ℕ}

namespace MeanData

variable {r₀ : ℕ} (D : MeanData m q N r₀)

/-- **`Dpr` eventually admissible, `L²` form** (`dAdm_Dpr_ev` without a finite representation): if `R` whitens
`Σ` by `V` and `R.η₀ = η₀`, with (F1) on `𝒰ₙ × H`, (E) and bounded symbols on `𝒰ₙ × H`, the balls `{‖u‖ ≤ T}`
eventually in `𝒰ₙ`, `Uₙ ⊆ 𝒰ₙ` for large `n` and envelopes uniformly small (`sup_x M_{n,a}(x) ≤ ε` eventually, for
every `ε > 0`), then some admissible `D'` on `Uₙ × H` equals `Dpr` for large `n`. -/
theorem dAdm_Dpr_ev_l2 {X : Type*} [MeasurableSpace X] {R : L2Rep q N m X}
    {V : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ} (hW : R.WhitensCov D.C.Sig V) (hη : R.η₀ = D.C.η₀)
    {U 𝒰 : ℕ → Set (Fin q → ℝ)} {H : Set N} {c₁ C₁ : ℝ} (hc₁ : 0 < c₁) (hS : R.SpecOn 𝒰 H c₁ C₁)
    (hE : R.HE 𝒰 H) (hbdd : R.BddOn 𝒰 H)
    (hM : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ a x, R.M n a x ≤ ε)
    (hball : ∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : Fin q → ℝ) T ⊆ 𝒰 n) (hU : ∀ᶠ n in atTop, U n ⊆ 𝒰 n) :
    ∃ D' : ℕ → (Fin q → ℝ) → N → ℝ, DAdm D' U H ∧ ∀ᶠ n in atTop, D' n = D.Dpr n := by
  refine D.dAdm_Dpr_ev_gen (V := V) (E := fun n u η => R.Eη n u η)
    (fun n u η => l2Mat_isHermitian _ _) (fun n u η => sig_eq_of_whitens_l2 D.C hW n u η)
    (fun n => by
      show l2Mat (R.ν n) (R.φ n) (R.r n 0 D.C.η₀) = 0
      have : R.r n 0 D.C.η₀ = 0 := funext fun x => hη ▸ R.r_zero n x
      rw [this]; ext i l; simp [l2Mat]) hc₁ hS ?_ hball hU
  intro T ε hT hε
  filter_upwards [hM ε hε, hE, hbdd, hball T] with n hMn hEn hbn hbal u v hu hv η hη y
  obtain ⟨Bu, hBu⟩ := hbn u (hbal (mem_closedBall_zero_iff.2 hu)) η hη
  obtain ⟨Bv, hBv⟩ := hbn v (hbal (mem_closedBall_zero_iff.2 hv)) η hη
  exact R.quad_Eη_sub_le hε.le (fun w hw x => (hEn w (hbal hw) η hη x).1)
    (fun w hw x a => ((hEn w (hbal hw) η hη x).2.2.1 a).trans (hMn a x)) hu hv hBu hBv y

end MeanData

end MLEJets.MeanE
