import MLEJets.Bridge.P2CNuisDerEta_52j

/-!
# `thm:part2`(c), joint ML over a compact nuisance set: the joint `(u,η)`-derivative of a Matérn spectral entry

Paper: `supp/tool_lik.tex` l.300–320 (Steps 2–3 of the proof of `thm:lk-main`(d) use the `C¹` data of the chaos field
on `𝒰ₙ × H`, i.e. the joint derivative of `Σₙ(u,η)`), `supp/part2.tex` l.623–627 (nuisance bounds).

* **`R52j.hasFDerivAt_integral_cexp_52j`** (generic): for `F(w,ω) = c(ω)·exp(T(w) − B(w)·log(A(w)+|ω|²))` with `T`, `B`
  differentiable, `A` differentiable on a neighbourhood `S` of `w₀` with `A ∈ [a₋,a₊]`, `a₋ > 0`, `‖A'‖ ≤ K_a`,
  `B ∈ [b₋,b₊]`, `2b₋ > d`, `T ≤ T_m` there, and `|c| ≤ 1` continuous, the integral `∫F(w,ω)dω` is differentiable at
  `w₀` with derivative `∫∂_wF(w₀,ω)dω` (dominated by `K(1+log(1+|ω|))(1+|ω|)^{-2b₋}`).

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.Bridge.R52j

open MeasureTheory Filter Topology Set Metric MLEJets.NlBeta

variable {d : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The pointwise `w`-derivative of `c(ω)·exp(T(w) − B(w)·log(A(w)+|ω|²))`. -/
def cexpD_52j (c : EuclideanSpace ℝ (Fin d) → ℝ) (T Bt A : V → ℝ) (T' Bt' : V →L[ℝ] ℝ) (A' : V → V →L[ℝ] ℝ)
    (w : V) (ω : EuclideanSpace ℝ (Fin d)) : V →L[ℝ] ℝ :=
  c ω • (Real.exp (T w - Bt w * Real.log (A w + ‖ω‖ ^ 2)) •
    (T' - (Bt w • ((A w + ‖ω‖ ^ 2)⁻¹ • A' w) + Real.log (A w + ‖ω‖ ^ 2) • Bt')))

lemma hasFDerivAt_cexp_52j (c : EuclideanSpace ℝ (Fin d) → ℝ) {T Bt A : V → ℝ} {T' Bt' : V →L[ℝ] ℝ}
    {A' : V → V →L[ℝ] ℝ} {w : V} (hT : HasFDerivAt T T' w) (hB : HasFDerivAt Bt Bt' w)
    (hA : HasFDerivAt A (A' w) w) (hApos : 0 < A w) (ω : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun w => c ω * Real.exp (T w - Bt w * Real.log (A w + ‖ω‖ ^ 2)))
      (cexpD_52j c T Bt A T' Bt' A' w ω) w := by
  have hpos : A w + ‖ω‖ ^ 2 ≠ 0 := by positivity
  have hl := (hA.add_const (‖ω‖ ^ 2)).log hpos
  have h := ((hT.sub (hB.mul hl)).exp).const_mul (c ω)
  exact h

/-- `|log(A+x²)| ≤ (|log m₋| + |log max(a₊,1)| + 2)(1 + log(1+x))`, `m₋ = min(a₋,1)/2`, for `A ∈ [a₋,a₊]`. -/
lemma abs_log_sq_le_unif_52j {A alo ahi x : ℝ} (halo : 0 < alo) (hA : alo ≤ A ∧ A ≤ ahi) (hx : 0 ≤ x) :
    |Real.log (A + x ^ 2)| ≤
      (|Real.log (min alo 1 / 2)| + |Real.log (max ahi 1)| + 2) * (1 + Real.log (1 + x)) := by
  have hA0 : 0 < A := halo.trans_le hA.1
  have hm : 0 < min alo 1 / 2 := by have := lt_min halo one_pos; positivity
  have hY : 0 < A + x ^ 2 := by positivity
  have hx1 : 0 < 1 + x := by linarith
  obtain ⟨hlo, hhi⟩ := sq_two_sided hA0 x hx
  have hlo' : min alo 1 / 2 * (1 + x) ^ 2 ≤ A + x ^ 2 := by
    have : min alo 1 ≤ min A 1 := min_le_min hA.1 le_rfl
    nlinarith [sq_nonneg (1 + x)]
  have hhi' : A + x ^ 2 ≤ max ahi 1 * (1 + x) ^ 2 := by
    have : max A 1 ≤ max ahi 1 := max_le_max hA.2 le_rfl
    nlinarith [sq_nonneg (1 + x)]
  have hl1 : Real.log (min alo 1 / 2) + 2 * Real.log (1 + x) ≤ Real.log (A + x ^ 2) := by
    have := Real.log_le_log (by positivity) hlo'
    rwa [Real.log_mul hm.ne' (by positivity), Real.log_pow] at this
  have hl2 : Real.log (A + x ^ 2) ≤ Real.log (max ahi 1) + 2 * Real.log (1 + x) := by
    have hM : 0 < max ahi 1 := lt_max_of_lt_right one_pos
    have := Real.log_le_log hY hhi'
    rwa [Real.log_mul hM.ne' (by positivity), Real.log_pow] at this
  have hL0 : 0 ≤ Real.log (1 + x) := Real.log_nonneg (by linarith)
  have hC0 : 0 ≤ |Real.log (min alo 1 / 2)| + |Real.log (max ahi 1)| := by positivity
  rw [abs_le]
  constructor
  · have := neg_abs_le (Real.log (min alo 1 / 2))
    nlinarith [abs_nonneg (Real.log (max ahi 1))]
  · have := le_abs_self (Real.log (max ahi 1))
    nlinarith [abs_nonneg (Real.log (min alo 1 / 2))]

/-- `exp(T − B·log(A+x²)) ≤ e^{T_m}m₋^{-b₊}(1+x)^{-2b₋}` for `T ≤ T_m`, `A ≥ a₋`, `B ∈ [b₋,b₊]`, `b₋ ≥ 0`. -/
lemma exp_sub_mul_log_le_52j {T B A Tm alo blo bhi x : ℝ} (halo : 0 < alo) (hA : alo ≤ A) (hT : T ≤ Tm)
    (hblo : 0 ≤ blo) (hB : blo ≤ B ∧ B ≤ bhi) (hx : 0 ≤ x) :
    Real.exp (T - B * Real.log (A + x ^ 2)) ≤
      Real.exp Tm * (min alo 1 / 2) ^ (-bhi) * (1 + x) ^ (-(2 * blo)) := by
  have hA0 : 0 < A := halo.trans_le hA
  set m := min alo 1 / 2 with hmdef
  have hm : 0 < m := by have := lt_min halo one_pos; positivity
  have hm1 : m ≤ 1 := by
    have : min alo 1 ≤ 1 := min_le_right _ _
    simp only [hmdef]; linarith
  have hY : 0 < A + x ^ 2 := by positivity
  have hx1 : 0 < 1 + x := by linarith
  have hlo : m * (1 + x) ^ 2 ≤ A + x ^ 2 := by
    have h1 := (sq_two_sided hA0 x hx).1
    have : min alo 1 ≤ min A 1 := min_le_min hA le_rfl
    simp only [hmdef]
    nlinarith [sq_nonneg (1 + x)]
  have e : Real.exp (T - B * Real.log (A + x ^ 2)) = Real.exp T * (A + x ^ 2) ^ (-B) := by
    rw [sub_eq_add_neg, Real.exp_add, Real.rpow_def_of_pos hY]
    congr 2; ring
  rw [e]
  have h1 : (A + x ^ 2) ^ (-B) ≤ (m * (1 + x) ^ 2) ^ (-B) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) hlo (by linarith [hB.1])
  have h2 : (m * (1 + x) ^ 2) ^ (-B) = m ^ (-B) * (1 + x) ^ (-(2 * B)) := by
    rw [Real.mul_rpow hm.le (by positivity), show -(2 * B) = 2 * (-B) by ring,
      Real.rpow_mul hx1.le, Real.rpow_two]
  have h3 : m ^ (-B) ≤ m ^ (-bhi) := Real.rpow_le_rpow_of_exponent_ge hm hm1 (by linarith [hB.2])
  have h4 : (1 + x) ^ (-(2 * B)) ≤ (1 + x) ^ (-(2 * blo)) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith [hB.1])
  calc Real.exp T * (A + x ^ 2) ^ (-B) ≤ Real.exp Tm * (m ^ (-bhi) * (1 + x) ^ (-(2 * blo))) := by
        refine mul_le_mul (Real.exp_le_exp.2 hT) (h1.trans (h2.le.trans ?_)) (by positivity) (by positivity)
        exact mul_le_mul h3 h4 (by positivity) (by positivity)
    _ = _ := by ring

/-- **Differentiation of a Matérn-type spectral integral in a joint parameter** (dominated convergence,
`hasFDerivAt_integral_of_dominated_of_fderiv_le`). -/
theorem hasFDerivAt_integral_cexp_52j {c : EuclideanSpace ℝ (Fin d) → ℝ} (hc : Continuous c)
    (hc1 : ∀ ω, |c ω| ≤ 1) {T Bt A : V → ℝ} {T' Bt' : V →L[ℝ] ℝ} {A' : V → V →L[ℝ] ℝ} {w0 : V} {S : Set V}
    (hS : S ∈ 𝓝 w0) (hT : ∀ w, HasFDerivAt T T' w) (hB : ∀ w, HasFDerivAt Bt Bt' w)
    (hA : ∀ w ∈ S, HasFDerivAt A (A' w) w) {alo ahi blo bhi Tm Ka : ℝ} (halo : 0 < alo)
    (hAb : ∀ w ∈ S, alo ≤ A w ∧ A w ≤ ahi) (hBb : ∀ w ∈ S, blo ≤ Bt w ∧ Bt w ≤ bhi) (hblo : (d : ℝ) < 2 * blo)
    (hTb : ∀ w ∈ S, T w ≤ Tm) (hKa : ∀ w ∈ S, ‖A' w‖ ≤ Ka) :
    HasFDerivAt (fun w => ∫ ω, c ω * Real.exp (T w - Bt w * Real.log (A w + ‖ω‖ ^ 2)))
      (∫ ω, cexpD_52j c T Bt A T' Bt' A' w0 ω) w0 := by
  have hw0 : w0 ∈ S := mem_of_mem_nhds hS
  have hblo0 : 0 ≤ blo := by have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith
  set m := min alo 1 / 2 with hmdef
  have hm : 0 < m := by have := lt_min halo one_pos; positivity
  set Cl := |Real.log m| + |Real.log (max ahi 1)| + 2 with hCl
  have hCl0 : 0 ≤ Cl := by positivity
  have hbhi : 0 ≤ bhi := hblo0.trans ((hBb w0 hw0).1.trans (hBb w0 hw0).2)
  have hKa0 : 0 ≤ Ka := (norm_nonneg _).trans (hKa w0 hw0)
  set E0 := Real.exp Tm * m ^ (-bhi) with hE0
  have hE00 : 0 ≤ E0 := by positivity
  set Kb := E0 * (‖T'‖ + bhi * (m⁻¹ * Ka) + Cl * ‖Bt'‖) with hKb
  have hKb0 : 0 ≤ Kb := by positivity
  have hdfin : (d : ℝ) < 2 * blo := hblo
  have hbi : Integrable (fun ω : EuclideanSpace ℝ (Fin d) =>
      (1 + Real.log (1 + ‖ω‖)) ^ 1 * (1 + ‖ω‖) ^ (-(2 * blo))) := integrable_logPow_mul 1 hdfin
  -- pointwise facts
  have hApos : ∀ w ∈ S, 0 < A w := fun w hw => halo.trans_le (hAb w hw).1
  have hexp : ∀ w ∈ S, ∀ ω : EuclideanSpace ℝ (Fin d),
      Real.exp (T w - Bt w * Real.log (A w + ‖ω‖ ^ 2)) ≤ E0 * (1 + ‖ω‖) ^ (-(2 * blo)) := fun w hw ω =>
    exp_sub_mul_log_le_52j halo (hAb w hw).1 (hTb w hw) hblo0 (hBb w hw) (norm_nonneg ω)
  have hinvle : ∀ w ∈ S, ∀ ω : EuclideanSpace ℝ (Fin d), (A w + ‖ω‖ ^ 2)⁻¹ ≤ m⁻¹ := fun w hw ω => by
    have h1 := (sq_two_sided (hApos w hw) ‖ω‖ (norm_nonneg ω)).1
    have : min alo 1 ≤ min (A w) 1 := min_le_min (hAb w hw).1 le_rfl
    have h2 : m ≤ A w + ‖ω‖ ^ 2 := by
      simp only [hmdef]; nlinarith [sq_nonneg (1 + ‖ω‖), norm_nonneg ω]
    exact inv_anti₀ hm h2
  have hbound : ∀ w ∈ S, ∀ ω : EuclideanSpace ℝ (Fin d), ‖cexpD_52j c T Bt A T' Bt' A' w ω‖ ≤
      Kb * ((1 + Real.log (1 + ‖ω‖)) ^ 1 * (1 + ‖ω‖) ^ (-(2 * blo))) := fun w hw ω => by
    set x := ‖ω‖
    have hx : 0 ≤ x := norm_nonneg ω
    have hL0 : 0 ≤ Real.log (1 + x) := Real.log_nonneg (by linarith)
    have hlog := abs_log_sq_le_unif_52j halo (hAb w hw) hx
    rw [← hmdef, ← hCl] at hlog
    have hBw : |Bt w| ≤ bhi := by
      rw [abs_le]; constructor <;> linarith [(hBb w hw).1, (hBb w hw).2]
    have hinv := hinvle w hw ω
    have hinv0 : 0 ≤ (A w + x ^ 2)⁻¹ := by have := hApos w hw; positivity
    have hin : ‖T' - (Bt w • ((A w + x ^ 2)⁻¹ • A' w) + Real.log (A w + x ^ 2) • Bt')‖ ≤
        (‖T'‖ + bhi * (m⁻¹ * Ka) + Cl * ‖Bt'‖) * (1 + Real.log (1 + x)) := by
      have hs1 := norm_sub_le T' (Bt w • ((A w + x ^ 2)⁻¹ • A' w) + Real.log (A w + x ^ 2) • Bt')
      have hs2 := norm_add_le (Bt w • ((A w + x ^ 2)⁻¹ • A' w)) (Real.log (A w + x ^ 2) • Bt')
      rw [norm_smul, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg hinv0] at hs2
      have e1 : |Bt w| * ((A w + x ^ 2)⁻¹ * ‖A' w‖) ≤ bhi * (m⁻¹ * Ka) :=
        mul_le_mul hBw (mul_le_mul hinv (hKa w hw) (norm_nonneg _) (inv_nonneg.2 hm.le)) (by positivity) hbhi
      have e2 : |Real.log (A w + x ^ 2)| * ‖Bt'‖ ≤ Cl * (1 + Real.log (1 + x)) * ‖Bt'‖ :=
        mul_le_mul_of_nonneg_right hlog (norm_nonneg _)
      have hX : 0 ≤ ‖T'‖ + bhi * (m⁻¹ * Ka) := by positivity
      nlinarith [norm_nonneg Bt', norm_nonneg T', hs1, hs2]
    simp only [cexpD_52j]
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have he := hexp w hw ω
    calc |c ω| * (Real.exp (T w - Bt w * Real.log (A w + x ^ 2)) *
          ‖T' - (Bt w • ((A w + x ^ 2)⁻¹ • A' w) + Real.log (A w + x ^ 2) • Bt')‖)
        ≤ 1 * ((E0 * (1 + x) ^ (-(2 * blo))) *
          ((‖T'‖ + bhi * (m⁻¹ * Ka) + Cl * ‖Bt'‖) * (1 + Real.log (1 + x)))) :=
          mul_le_mul (hc1 ω) (mul_le_mul he hin (norm_nonneg _) (by positivity)) (by positivity) zero_le_one
      _ = Kb * ((1 + Real.log (1 + x)) ^ 1 * (1 + x) ^ (-(2 * blo))) := by rw [hKb]; ring
  -- continuity in `ω` (measurability)
  have hcontF : ∀ w ∈ S, Continuous fun ω : EuclideanSpace ℝ (Fin d) =>
      c ω * Real.exp (T w - Bt w * Real.log (A w + ‖ω‖ ^ 2)) := fun w hw => by
    have hp : ∀ ω : EuclideanSpace ℝ (Fin d), A w + ‖ω‖ ^ 2 ≠ 0 := fun ω => by
      have := hApos w hw; positivity
    exact hc.mul (Real.continuous_exp.comp (continuous_const.sub (continuous_const.mul
      ((continuous_const.add (continuous_norm.pow 2)).log hp))))
  have hcontF' : Continuous fun ω : EuclideanSpace ℝ (Fin d) => cexpD_52j c T Bt A T' Bt' A' w0 ω := by
    have hp : ∀ ω : EuclideanSpace ℝ (Fin d), A w0 + ‖ω‖ ^ 2 ≠ 0 := fun ω => by
      have := hApos w0 hw0; positivity
    have hY : Continuous fun ω : EuclideanSpace ℝ (Fin d) => A w0 + ‖ω‖ ^ 2 :=
      continuous_const.add (continuous_norm.pow 2)
    have hlg : Continuous fun ω : EuclideanSpace ℝ (Fin d) => Real.log (A w0 + ‖ω‖ ^ 2) := hY.log hp
    simp only [cexpD_52j]
    refine hc.smul ((Real.continuous_exp.comp (continuous_const.sub (continuous_const.mul hlg))).smul ?_)
    have hi : Continuous fun ω : EuclideanSpace ℝ (Fin d) => (A w0 + ‖ω‖ ^ 2)⁻¹ := hY.inv₀ hp
    have hi2 : Continuous fun ω : EuclideanSpace ℝ (Fin d) => (A w0 + ‖ω‖ ^ 2)⁻¹ • A' w0 :=
      hi.smul continuous_const
    have h1 : Continuous fun ω : EuclideanSpace ℝ (Fin d) => Bt w0 • ((A w0 + ‖ω‖ ^ 2)⁻¹ • A' w0) :=
      hi2.const_smul (Bt w0)
    have h2 : Continuous fun ω : EuclideanSpace ℝ (Fin d) => Real.log (A w0 + ‖ω‖ ^ 2) • Bt' :=
      hlg.smul (continuous_const (y := Bt'))
    exact (continuous_const (y := T')).sub (h1.add h2)
  -- integrability of `F w₀`
  have hFint : Integrable fun ω : EuclideanSpace ℝ (Fin d) =>
      c ω * Real.exp (T w0 - Bt w0 * Real.log (A w0 + ‖ω‖ ^ 2)) := by
    have hwi : Integrable fun ω : EuclideanSpace ℝ (Fin d) => (1 + ‖ω‖) ^ (-(2 * blo)) :=
      integrable_one_add_norm (by rw [finrank_euclideanSpace_fin]; exact hdfin)
    refine (hwi.const_mul E0).mono' (hcontF w0 hw0).aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc |c ω| * Real.exp (T w0 - Bt w0 * Real.log (A w0 + ‖ω‖ ^ 2)) ≤
        1 * (E0 * (1 + ‖ω‖) ^ (-(2 * blo))) :=
          mul_le_mul (hc1 ω) (hexp w0 hw0 ω) (Real.exp_pos _).le zero_le_one
      _ = E0 * (1 + ‖ω‖) ^ (-(2 * blo)) := one_mul _
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (bound := fun ω =>
      Kb * ((1 + Real.log (1 + ‖ω‖)) ^ 1 * (1 + ‖ω‖) ^ (-(2 * blo)))) hS ?_ hFint
    hcontF'.aestronglyMeasurable (ae_of_all _ fun ω w hw => hbound w hw ω) (hbi.const_mul Kb)
    (ae_of_all _ fun ω w hw => hasFDerivAt_cexp_52j c (hT w) (hB w) (hA w hw) (hApos w hw) ω)
  filter_upwards [hS] with w hw
  exact (hcontF w hw).aestronglyMeasurable

end MLEJets.Bridge.R52j

namespace MLEJets.NlBetaW

open MLEJets.NlBeta MLEJets.Bridge.R52j
open MeasureTheory Filter Topology Set Metric GaussianLean GaussianLean.Skeleton MLEJets.Bridge
open scoped InnerProductSpace

variable {d : ℕ} {r : ℕ} (a : P2Vec r → ℝ) {βm β0 : ℝ} (ha : ∀ η, 0 < a η) (hdm : (d : ℝ) < 2 * βm)
  (hmβ : βm < β0) (Wq : WPar βm β0) (τ0 : ℝ) (η0 : P2Vec r)

/-- The `τ`-coordinate of the centred point as a function of `w = (u, η)`: `τ₀ + Δ₀u₀ + 2Lₙ Δ₁u₁`. -/
def affT_52j (L : ℕ → ℝ) (Δ : ℕ → Fin (2 + 1) → ℝ) (n : ℕ) (w : (Fin (2 + 1) → ℝ) × P2Vec r) : ℝ :=
  τ0 + Δ n 0 * w.1 0 + 2 * L n * (Δ n 1 * w.1 1)

/-- The smoothness coordinate of the centred point: `β₀ + Δ₁u₁`. -/
def affB_52j (Δ : ℕ → Fin (2 + 1) → ℝ) (n : ℕ) (w : (Fin (2 + 1) → ℝ) × P2Vec r) : ℝ :=
  β0 + Δ n 1 * w.1 1

/-- `D(affT)`. -/
def affT'_52j (L : ℕ → ℝ) (Δ : ℕ → Fin (2 + 1) → ℝ) (n : ℕ) : ((Fin (2 + 1) → ℝ) × P2Vec r) →L[ℝ] ℝ :=
  Δ n 0 • (ContinuousLinearMap.proj 0).comp (ContinuousLinearMap.fst ℝ (Fin (2 + 1) → ℝ) (P2Vec r)) +
    (2 * L n * Δ n 1) • (ContinuousLinearMap.proj 1).comp (ContinuousLinearMap.fst ℝ (Fin (2 + 1) → ℝ) (P2Vec r))

/-- `D(affB)`. -/
def affB'_52j (Δ : ℕ → Fin (2 + 1) → ℝ) (n : ℕ) : ((Fin (2 + 1) → ℝ) × P2Vec r) →L[ℝ] ℝ :=
  Δ n 1 • (ContinuousLinearMap.proj 1).comp (ContinuousLinearMap.fst ℝ (Fin (2 + 1) → ℝ) (P2Vec r))

lemma affT_hasFDerivAt_52j (L : ℕ → ℝ) (Δ : ℕ → Fin (2 + 1) → ℝ) (n : ℕ) (w : (Fin (2 + 1) → ℝ) × P2Vec r) :
    HasFDerivAt (affT_52j τ0 L Δ n) (affT'_52j L Δ n) w := by
  have e : affT_52j (r := r) τ0 L Δ n = fun w => τ0 + affT'_52j L Δ n w := by
    funext w; simp [affT_52j, affT'_52j]; ring
  rw [e]
  exact (affT'_52j L Δ n).hasFDerivAt.const_add τ0

lemma affB_hasFDerivAt_52j (Δ : ℕ → Fin (2 + 1) → ℝ) (n : ℕ) (w : (Fin (2 + 1) → ℝ) × P2Vec r) :
    HasFDerivAt (affB_52j (β0 := β0) Δ n) (affB'_52j Δ n) w := by
  have e : affB_52j (r := r) (β0 := β0) Δ n = fun w => β0 + affB'_52j Δ n w := by
    funext w; simp [affB_52j, affB'_52j]
  rw [e]
  exact (affB'_52j Δ n).hasFDerivAt.const_add β0

set_option maxHeartbeats 4000000 in
/-- **The joint `(u,η)`-derivative of an entry of `Σₙ(u,η)` for the (c) model** (the `C¹` datum of the chaos field on
`𝒰ₙ × H`, `supp/tool_lik.tex` l.300–320). At `(u₀, η')` with `Δ₁u₀₁ > −h` (the affine part of the smoothness link;
on the near region `|Δ₁u₁| < 2/Lₙ`) and `a` differentiable with continuous derivative on an open `O ∋ η'`:
`w = (u,η) ↦ Σₙ(u,η)ᵢₗ` has derivative `∫ ∂_w[cos⟨ω,xᵢ−xₗ⟩e^{T(w) − B(w)log(a(η)+|ω|²)}](u₀,η')dω` plus the noise
term `σ₀²e^{Δₑu₀ₑ/σ₀²}(Δₑ/σ₀²)·1ᵢₗ·du₂`. -/
theorem affSig_hasFDerivAt_uη_52j (s : ℝ) (L : ℕ → ℝ) (K : ℕ → ℕ)
    (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (σ0sq : ℝ) (hσ : 0 < σ0sq) (A0 : P2Atoms (2 + 1) r K)
    (w : ℝ → ℝ) (Cn : ℝ) (n : ℕ) (i l : Fin (K n)) {u0 : Fin (2 + 1) → ℝ} {η' : P2Vec r} {O : Set (P2Vec r)}
    (hO : IsOpen O) (hη' : η' ∈ O) {Da : P2Vec r → P2Vec r →L[ℝ] ℝ} (hDa : ∀ η ∈ O, HasFDerivAt a (Da η) η)
    (hDac : ContinuousOn Da O)
    (hu0 : -Wq.h < (linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq n 1 * u0 1) :
    let Δ := (linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq
    HasFDerivAt (fun z : (Fin (2 + 1) → ℝ) × P2Vec r =>
        (affCovK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).Sig n z.1 z.2 i l)
      ((∫ ω, cexpD_52j (fun ω => Real.cos ⟪ω, xd n i - xd n l⟫_ℝ) (affT_52j τ0 L Δ n) (affB_52j (β0 := β0) Δ n)
          (fun w => a w.2) (affT'_52j L Δ n) (affB'_52j Δ n)
          (fun w => (Da w.2).comp (ContinuousLinearMap.snd ℝ (Fin (2 + 1) → ℝ) (P2Vec r))) (u0, η') ω) +
        (σ0sq * Real.exp (Δ n 2 * u0 2 / σ0sq) * (Δ n 2 / σ0sq) * (1 : Matrix (Fin (K n)) (Fin (K n)) ℝ) i l) •
          (ContinuousLinearMap.proj 2).comp (ContinuousLinearMap.fst ℝ (Fin (2 + 1) → ℝ) (P2Vec r)))
      (u0, η') := by
  intro Δ
  set P := linkNlBeta a Wq.data ha hdm hmβ τ0 η0
  set C := affCNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ
  set w0 : (Fin (2 + 1) → ℝ) × P2Vec r := (u0, η')
  have hβm0 : 0 < βm := by have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith
  have hh0 : 0 < Wq.h := Wq.pos
  -- constants
  set γ := (Δ n 1 * u0 1 + Wq.h) / 2 with hγ
  have hγ0 : 0 < γ := by rw [hγ]; linarith
  set A1 := a η' with hA1
  have hA10 : 0 < A1 := ha η'
  have haCt : ContinuousAt a η' := (hDa η' hη').continuousAt
  obtain ⟨δ1, hδ1, hδ1a⟩ := Metric.continuousAt_iff.1 haCt (A1 / 2) (by linarith)
  obtain ⟨δ2, hδ2, hδ2a⟩ := Metric.continuousOn_iff.1 hDac η' hη' 1 one_pos
  set δ := min δ1 δ2 with hδ
  have hδ0 : 0 < δ := lt_min hδ1 hδ2
  set Tm := affT_52j τ0 L Δ n w0 + 1
  set S : Set ((Fin (2 + 1) → ℝ) × P2Vec r) := {w | w.2 ∈ ball η' δ ∩ O ∧
    -Wq.h + γ < Δ n 1 * w.1 1 ∧ Δ n 1 * w.1 1 < Δ n 1 * u0 1 + 1 ∧ affT_52j τ0 L Δ n w < Tm} with hSdef
  have hTc : Continuous (affT_52j (r := r) τ0 L Δ n) := by
    unfold affT_52j; fun_prop
  have hSo : IsOpen S := by
    have h1 : IsOpen {z : (Fin (2 + 1) → ℝ) × P2Vec r | -Wq.h + γ < Δ n 1 * z.1 1} :=
      isOpen_lt continuous_const (by fun_prop)
    have h2 : IsOpen {z : (Fin (2 + 1) → ℝ) × P2Vec r | Δ n 1 * z.1 1 < Δ n 1 * u0 1 + 1} :=
      isOpen_lt (by fun_prop) continuous_const
    have h3 : IsOpen {z : (Fin (2 + 1) → ℝ) × P2Vec r | affT_52j τ0 L Δ n z < Tm} :=
      isOpen_lt hTc continuous_const
    exact ((isOpen_ball.inter hO).preimage continuous_snd).inter (h1.inter (h2.inter h3))
  have hw0S : w0 ∈ S := by
    refine ⟨⟨mem_ball_self hδ0, hη'⟩, ?_, ?_, ?_⟩
    · show -Wq.h + γ < Δ n 1 * u0 1
      rw [hγ]; linarith
    · show Δ n 1 * u0 1 < Δ n 1 * u0 1 + 1
      linarith
    · show affT_52j τ0 L Δ n w0 < affT_52j τ0 L Δ n w0 + 1
      linarith
  have hS : S ∈ 𝓝 w0 := hSo.mem_nhds hw0S
  -- bounds on `S`
  have hAb : ∀ w ∈ S, A1 / 2 ≤ a w.2 ∧ a w.2 ≤ 3 * A1 / 2 := fun w hw => by
    have h := hδ1a (lt_of_lt_of_le (mem_ball.1 hw.1.1) (min_le_left _ _))
    rw [Real.dist_eq, abs_lt] at h
    constructor <;> linarith [h.1, h.2]
  have hKa : ∀ w ∈ S, ‖(Da w.2).comp (ContinuousLinearMap.snd ℝ (Fin (2 + 1) → ℝ) (P2Vec r))‖ ≤ ‖Da η'‖ + 1 :=
    fun w hw => by
    have h := hδ2a w.2 hw.1.2 (lt_of_lt_of_le (mem_ball.1 hw.1.1) (min_le_right _ _))
    rw [dist_eq_norm] at h
    calc ‖(Da w.2).comp (ContinuousLinearMap.snd ℝ (Fin (2 + 1) → ℝ) (P2Vec r))‖
        ≤ ‖Da w.2‖ * ‖ContinuousLinearMap.snd ℝ (Fin (2 + 1) → ℝ) (P2Vec r)‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖Da w.2‖ * 1 := mul_le_mul_of_nonneg_left (ContinuousLinearMap.norm_snd_le ℝ _ _) (norm_nonneg _)
      _ ≤ ‖Da η'‖ + 1 := by
          rw [mul_one]
          have := norm_sub_norm_le (Da w.2) (Da η')
          linarith
  have hBb : ∀ w ∈ S, β0 - Wq.h + γ ≤ affB_52j (β0 := β0) Δ n w ∧
      affB_52j (β0 := β0) Δ n w ≤ β0 + (Δ n 1 * u0 1 + 1) := fun w hw => by
    simp only [affB_52j]
    constructor <;> linarith [hw.2.1, hw.2.2.1]
  have hblo : (d : ℝ) < 2 * (β0 - Wq.h + γ) := by
    have := Wq.lt
    linarith
  have hTb : ∀ w ∈ S, affT_52j τ0 L Δ n w ≤ Tm := fun w hw => hw.2.2.2.le
  have hDaS : ∀ w ∈ S, HasFDerivAt (fun w : (Fin (2 + 1) → ℝ) × P2Vec r => a w.2)
      ((Da w.2).comp (ContinuousLinearMap.snd ℝ (Fin (2 + 1) → ℝ) (P2Vec r))) w := fun w hw =>
    (hDa w.2 hw.1.2).comp w (hasFDerivAt_snd)
  have hc : Continuous fun ω : EuclideanSpace ℝ (Fin d) => Real.cos ⟪ω, xd n i - xd n l⟫_ℝ := by fun_prop
  have hc1 : ∀ ω : EuclideanSpace ℝ (Fin d), |Real.cos ⟪ω, xd n i - xd n l⟫_ℝ| ≤ 1 := fun ω =>
    Real.abs_cos_le_one _
  have hI := hasFDerivAt_integral_cexp_52j hc hc1 hS (affT_hasFDerivAt_52j τ0 L Δ n)
    (affB_hasFDerivAt_52j (β0 := β0) Δ n) hDaS (by linarith : (0 : ℝ) < A1 / 2) hAb hBb hblo hTb hKa
  -- the noise part
  set e1 : ℝ := (1 : Matrix (Fin (K n)) (Fin (K n)) ℝ) i l
  set L2 : ((Fin (2 + 1) → ℝ) × P2Vec r) →L[ℝ] ℝ :=
    (Δ n 2 / σ0sq) • (ContinuousLinearMap.proj 2).comp (ContinuousLinearMap.fst ℝ (Fin (2 + 1) → ℝ) (P2Vec r))
  have hL2 : ∀ w : (Fin (2 + 1) → ℝ) × P2Vec r, L2 w = Δ n 2 * w.1 2 / σ0sq := fun w => by
    simp only [L2]
    change Δ n 2 / σ0sq * w.1 2 = _
    ring
  have hN := ((L2.hasFDerivAt (x := w0)).exp.const_mul σ0sq).mul_const e1
  have hT := hI.add hN
  -- the entry agrees with the integral form on `S`
  have hEq : (fun z : (Fin (2 + 1) → ℝ) × P2Vec r =>
        (affCovK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).Sig n z.1 z.2 i l) =ᶠ[𝓝 w0]
      (fun w => (∫ ω, Real.cos ⟪ω, xd n i - xd n l⟫_ℝ * Real.exp (affT_52j τ0 L Δ n w -
          affB_52j (β0 := β0) Δ n w * Real.log (a w.2 + ‖ω‖ ^ 2))) + σ0sq * Real.exp (L2 w) * e1) := by
    filter_upwards [hS] with w hw
    have hlo : β0 - Wq.h ≤ P.cpt L Δ n (WithLp.toLp 2 w.1) 1 := by
      rw [linkNlBeta_cpt_one a ha hdm hmβ Wq τ0 η0 L Δ n]
      linarith [hw.2.1]
    have hb := Wq.data_b_of_le hlo
    show (∫ ω, Real.cos ⟪ω, xd n i - xd n l⟫_ℝ * C.F n (WithLp.toLp 2 w.1) w.2 ω) +
      σ0sq * Real.exp (Δ n 2 * w.1 2 / σ0sq) * e1 = _
    rw [hL2]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    have hFe : C.F n (WithLp.toLp 2 w.1) w.2 ω =
        Real.exp (P.ℓ (P.cpt L Δ n (WithLp.toLp 2 w.1)) w.2 ω) := rfl
    have h0 : P.cpt L Δ n (WithLp.toLp 2 w.1) 0 = affT_52j τ0 L Δ n w := by
      simp [NlBetaFamily.cpt, cmap, uncentreCLM_apply, linkNlBeta, P1ScoreFamily.jetΔ, affT_52j, P]; ring
    have h1 : P.cpt L Δ n (WithLp.toLp 2 w.1) 1 = affB_52j (β0 := β0) Δ n w := by
      rw [linkNlBeta_cpt_one a ha hdm hmβ Wq τ0 η0 L Δ n]; rfl
    simp only [hFe]
    show Real.cos ⟪ω, xd n i - xd n l⟫_ℝ * Real.exp (P.cpt L Δ n (WithLp.toLp 2 w.1) 0 -
      Wq.data.b (P.cpt L Δ n (WithLp.toLp 2 w.1) 1) * Real.log (a w.2 + ‖ω‖ ^ 2)) = _
    rw [hb, h0, h1]
  refine (hT.congr_of_eventuallyEq hEq).congr_fderiv ?_
  congr 1
  refine ContinuousLinearMap.ext fun v => ?_
  change e1 * (σ0sq * (Real.exp (L2 w0) * L2 v)) =
    (σ0sq * Real.exp (Δ n 2 * u0 2 / σ0sq) * (Δ n 2 / σ0sq) * e1) * v.1 2
  rw [hL2, hL2]
  ring

end MLEJets.NlBetaW
