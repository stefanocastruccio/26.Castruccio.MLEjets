import MLEJets.LkBounds
import MLEJets.Bridge.L2ConditionsA
import GaussianLean.Matrices.L2CompressionUnbdd

/-!
# `lem:lk-bounds` (i)-(iv), with the noise block

`𝓗 = L²(ν)`, `ν` on `X₀ ⊕ ℕ`: the summand `X₀` is the frequency space (`L²(f₀)`), the summand `ℕ` the noise block
(`ℓ²(Tₙ)`); `V ⊂ 𝓗` is the span of an orthonormal family `φ` (`R : L2Rep`). A symbol `G = g ⊕ c` is a function on
`X₀ ⊕ ℕ` constant on `ℕ`. `μ` is the measure of (F3) on the frequencies, `λ` the measure `dω`, `mₙ` the sample size:
* `muSq_57e`: `‖G‖²_μ = ∫g²dμ + c²n`;   `sigSq_57e`: `σ(G)² = sup{‖Gw‖² : w ∈ V, ‖w‖ = 1}`.

`NoiseBlock_57e`: the noise part of `r_{u,η}` is `dₙu_ε` (`dₙ = Δ_εε/σ²_{ε,0}`), affine, without nuisance, and `r_p` does not
depend on `σ_ε²` (`M_ε = 0` on the frequencies); `ε = none` is the case without noise.

**`lem_lk_bounds_57e`**: clauses (i)-(iv), all with constants independent of `n`, `u`, `η`.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Set Matrix GaussianLean.L2Compression GaussianLean.R1 AsymptoticStats
open scoped ENNReal

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {m : ℕ → ℕ} {X₀ : Type*} [MeasurableSpace X₀]

/-- `u_ε` (`0` without noise). -/
def epsC_57e (eps : Option (Fin q)) (u : Fin q → ℝ) : ℝ := eps.elim 0 u

/-- `‖g ⊕ c‖²_μ = ∫g²dμ + c²n`. -/
def muSq_57e (μ : Measure X₀) (n : ℕ) (G : X₀ ⊕ ℕ → ℝ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (G (Sum.inl x) ^ 2) ∂μ + ENNReal.ofReal (G (Sum.inr 0) ^ 2 * n)

/-- `σ(G)² = sup{‖Gw‖² : w ∈ V, ‖w‖ = 1}`, `V = span φ`. -/
def sigSq_57e {k : ℕ} (ν : Measure (X₀ ⊕ ℕ)) (φ : Fin k → X₀ ⊕ ℕ → ℝ) (G : X₀ ⊕ ℕ → ℝ) : ℝ≥0∞ :=
  ⨆ (c : Fin k → ℝ) (_ : c ⬝ᵥ c = 1), ∫⁻ x, ENNReal.ofReal ((G x * lin φ c x) ^ 2) ∂ν

/-- The structure of the symbols with the noise block (`sec:lk-setting`). -/
structure NoiseBlock_57e (R : L2Rep q N m (X₀ ⊕ ℕ)) (eps : Option (Fin q)) (dn : ℕ → ℝ) : Prop where
  r_noise : ∀ n u η j, R.r n u η (Sum.inr j) = dn n * epsC_57e eps u
  Dr_noise : ∀ n u η j v, R.Dr n u η (Sum.inr j) v = dn n * epsC_57e eps v
  M_eps : ∀ n a, eps = some a → ∀ x, R.M n a (Sum.inl x) = 0
  M_nonneg : ∀ n a x, 0 ≤ R.M n a (Sum.inl x)
  r_meas : ∀ n u η, Measurable (R.r n u η)
  dr_meas : ∀ n a u η, Measurable (R.dr n a u η)
  M_meas : ∀ n a, Measurable (R.M n a)
  sfin : ∀ n, SFinite (R.ν n)

/-- (E) at `(n,u,η)`: `r_{u,η}` is twice differentiable in `u`, `|∂_{u_a}r| ≤ M_a`, `|∂_{u_a}∂_{u_b}r| ≤ M_aM_b` on the
frequencies. -/
def EB_57e (R : L2Rep q N m (X₀ ⊕ ℕ)) (n : ℕ) (u : Fin q → ℝ) (η : N) : Prop :=
  (∀ x, HasFDerivAt (fun v => R.r n v η x) (R.Dr n u η x) u ∧
    ∀ a, HasFDerivAt (fun v => R.Dr n v η x (Pi.single a 1)) (R.D2r n a u η x) u) ∧
  ∀ x : X₀, (∀ a, |R.dr n a u η (Sum.inl x)| ≤ R.M n a (Sum.inl x)) ∧
    ∀ a b, |R.D2r n a u η (Sum.inl x) (Pi.single b 1)| ≤ R.M n a (Sum.inl x) * R.M n b (Sum.inl x)

/-- (F4) for the envelopes, with the noise normalisation (`dₙ²n ≤ C`, `dₙ → 0`). -/
structure F4B_57e (R : L2Rep q N m (X₀ ⊕ ℕ)) (μ : ℕ → Measure X₀) (dn : ℕ → ℝ) : Prop where
  two : ∃ C : ℝ, 0 ≤ C ∧ (∀ᶠ n in atTop, ∀ a, ∫⁻ x, ENNReal.ofReal (R.M n a (Sum.inl x) ^ 2) ∂μ n ≤ ENNReal.ofReal C) ∧
    ∀ᶠ n in atTop, dn n ^ 2 * m n ≤ C
  four : ∀ a, Tendsto (fun n => ∫⁻ x, ENNReal.ofReal (R.M n a (Sum.inl x) ^ 4) ∂μ n) atTop (𝓝 0)
  low : ∀ a (A ε : ℝ), 0 < ε → ∀ᶠ n in atTop, ∀ x, R.ρ n (Sum.inl x) ≤ A → R.M n a (Sum.inl x) ≤ ε
  noise : Tendsto dn atTop (𝓝 0)

/-- (F2) on `Hs`, with `σ`. -/
def F2B_57e (R : L2Rep q N m (X₀ ⊕ ℕ)) (Hs : Set N) : Prop :=
  ∀ T ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ u : Fin q → ℝ, ‖u‖ ≤ T → ∀ η ∈ Hs, ∀ a,
    sigSq_57e (R.ν n) (R.φ n) (R.dr n a u η) ≤ ENNReal.ofReal ε

/-- (F5) and the nuisance envelope `w' = w(ρ)`: `0 ≤ w' ≤ 1`, `w'` small at high frequencies, `∫_{ρ>1}w'²dλ ≤ C`
(for `w' = w_{γ'}`, `2γ' > d`). -/
structure F5B_57e (R : L2Rep q N m (X₀ ⊕ ℕ)) (μ lam : ℕ → Measure X₀) (w : ℝ → ℝ) (C₀ : ℝ) (d : ℕ) : Prop where
  C₀_nonneg : 0 ≤ C₀
  f5 : ∀ n, F5 (μ n) (lam n) (fun x => R.ρ n (Sum.inl x)) C₀ d
  ρ_meas : ∀ n, Measurable fun x : X₀ => R.ρ n (Sum.inl x)
  w_meas : Measurable w
  w01 : ∀ t, 0 ≤ w t ∧ w t ≤ 1
  w_lim : Tendsto w atTop (𝓝 0)
  tail : ∃ Cw : ℝ, 0 ≤ Cw ∧ ∀ n, ∫⁻ x in {x | 1 < R.ρ n (Sum.inl x)},
    ENNReal.ofReal (w (R.ρ n (Sum.inl x)) ^ 2) ∂lam n ≤ ENNReal.ofReal Cw

/-- The first-order bounds of (N) at `(n,u,η)`, derivatives within the set `S` of nuisance values: `|∂_ηr| ≤ C w'`,
`|∂_η∂_{u_a}r| ≤ M_a w'`. -/
def N1B_57e (R : L2Rep q N m (X₀ ⊕ ℕ)) (w : ℝ → ℝ) (G : ℕ → (Fin q → ℝ) → N → X₀ → (N →L[ℝ] ℝ))
    (Gm : ℕ → Fin q → (Fin q → ℝ) → N → X₀ → (N →L[ℝ] ℝ)) (Cn : ℝ) (S : Set N) (n : ℕ) (u : Fin q → ℝ) (η : N) : Prop :=
  ∀ x : X₀, HasFDerivWithinAt (fun e => R.r n u e (Sum.inl x)) (G n u η x) S η ∧ ‖G n u η x‖ ≤ Cn * w (R.ρ n (Sum.inl x)) ∧
    ∀ a, HasFDerivWithinAt (fun e => R.dr n a u e (Sum.inl x)) (Gm n a u η x) S η ∧
      ‖Gm n a u η x‖ ≤ R.M n a (Sum.inl x) * w (R.ρ n (Sum.inl x))

variable {R : L2Rep q N m (X₀ ⊕ ℕ)} {μ lam : ℕ → Measure X₀} {eps : Option (Fin q)} {dn : ℕ → ℝ}

lemma epsC_sum_57e (eps : Option (Fin q)) (u : Fin q → ℝ) :
    epsC_57e eps u = ∑ a, u a * epsC_57e eps (Pi.single a (1 : ℝ)) := by
  cases eps with
  | none => simp [epsC_57e]
  | some e => simp [epsC_57e, Pi.single_apply]

lemma epsC_sq_le_57e (eps : Option (Fin q)) (u : Fin q → ℝ) : epsC_57e eps u ^ 2 ≤ u ⬝ᵥ u := by
  have h0 : 0 ≤ u ⬝ᵥ u := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  cases eps with
  | none => simpa [epsC_57e] using h0
  | some e =>
    show u e ^ 2 ≤ u ⬝ᵥ u
    rw [sq]
    exact Finset.single_le_sum (f := fun i => u i * u i) (fun i _ => mul_self_nonneg _) (Finset.mem_univ e)

lemma dot_le_57e (u : Fin q → ℝ) {T : ℝ} (hu : ‖u‖ ≤ T) : u ⬝ᵥ u ≤ q * T ^ 2 := by
  calc u ⬝ᵥ u ≤ ∑ _i : Fin q, T ^ 2 := Finset.sum_le_sum fun i _ => by
        have h1 : |u i| ≤ T := (norm_le_pi_norm u i).trans hu
        rw [← abs_mul_abs_self, ← sq]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    _ = _ := by simp

/-- **(i), remainder.** `r_u = ∑u_a∂_{u_a}r_0 + ϱ_u`, `ϱ_u` has no noise part, `‖ϱ_u‖²_μ ≤ ¼q|u|⁴∑∫M_a⁴dμ`. -/
theorem lkb_i_rem_57e (hB : NoiseBlock_57e R eps dn) (n : ℕ) (u : Fin q → ℝ)
    (hE : ∀ t ∈ Icc (0 : ℝ) 1, EB_57e R n (t • u) R.η₀) :
    (∀ j, R.r n u R.η₀ (Sum.inr j) - ∑ a, u a * R.dr n a 0 R.η₀ (Sum.inr j) = 0) ∧
    muSq_57e (μ n) (m n) (fun x => R.r n u R.η₀ x - ∑ a, u a * R.dr n a 0 R.η₀ x) ≤
      ENNReal.ofReal (1 / 4 * q * (u ⬝ᵥ u) ^ 2) * ∑ a, ∫⁻ x, ENNReal.ofReal (R.M n a (Sum.inl x) ^ 4) ∂μ n := by
  have h1 : ∀ j, R.r n u R.η₀ (Sum.inr j) - ∑ a, u a * R.dr n a 0 R.η₀ (Sum.inr j) = 0 := fun j => by
    rw [hB.r_noise, epsC_sum_57e eps u, Finset.mul_sum, sub_eq_zero]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [L2Rep.dr, hB.Dr_noise]; ring
  refine ⟨h1, ?_⟩
  have hm : ∀ a, Measurable fun x : X₀ => R.M n a (Sum.inl x) := fun a => (hB.M_meas n a).comp measurable_inl
  have hpt : ∀ x : X₀, (R.r n u R.η₀ (Sum.inl x) - ∑ a, u a * R.dr n a 0 R.η₀ (Sum.inl x)) ^ 2 ≤
      1 / 4 * q * (u ⬝ᵥ u) ^ 2 * ∑ a, R.M n a (Sum.inl x) ^ 4 := fun x => by
    set X := (Sum.inl x : X₀ ⊕ ℕ) with hX
    have ht := taylor_two_le (fun v => R.r n v R.η₀ X) (fun v => R.Dr n v R.η₀ X) (fun a v => R.D2r n a v R.η₀ X) u
      (fun t ht => ((hE t ht).1 X).1) (fun t ht a => ((hE t ht).1 X).2 a) ((∑ a, |u a| * R.M n a X) ^ 2) (fun t ht => ?_)
    · have e : R.Dr n 0 R.η₀ X u = ∑ a, u a * R.dr n a 0 R.η₀ X := clm_apply_eq_sum _ _
      have h3 : |R.r n u R.η₀ X - ∑ a, u a * R.dr n a 0 R.η₀ X| ≤ (∑ a, |u a| * R.M n a X) ^ 2 / 2 := by
        simpa [R.r_zero, e] using ht
      have h4 : (∑ a, |u a| * R.M n a X) ^ 2 ≤ (u ⬝ᵥ u) * ∑ a, R.M n a X ^ 2 := by
        have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun a => |u a|) (fun a => R.M n a X)
        simpa [sq_abs, dotProduct, ← sq] using this
      have h5 : (∑ a, R.M n a X ^ 2) ^ 2 ≤ q * ∑ a, R.M n a X ^ 4 := by
        have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin q))) (f := fun a => R.M n a X ^ 2)
        simpa [← pow_mul] using this
      rw [← sq_abs]
      calc _ ≤ ((u ⬝ᵥ u) * (∑ a, R.M n a X ^ 2) / 2) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) (h3.trans (by linarith)) 2
        _ = 1 / 4 * (u ⬝ᵥ u) ^ 2 * (∑ a, R.M n a X ^ 2) ^ 2 := by ring
        _ ≤ 1 / 4 * (u ⬝ᵥ u) ^ 2 * (q * ∑ a, R.M n a X ^ 4) := mul_le_mul_of_nonneg_left h5 (by positivity)
        _ = _ := by ring
    · have hb := ((hE t ht).2 x).2
      calc |∑ a, u a * R.D2r n a (t • u) R.η₀ X u|
          ≤ ∑ a, |u a| * ∑ b, |u b| * (R.M n a X * R.M n b X) := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
            rw [abs_mul, clm_apply_eq_sum]
            refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun b _ => ?_)) (abs_nonneg _)
            rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hb a b) (abs_nonneg _)
        _ = (∑ a, |u a| * R.M n a X) ^ 2 := by
            rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => ?_; ring
  unfold muSq_57e
  beta_reduce
  rw [h1 0]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, ENNReal.ofReal_zero, add_zero]
  have hm4 : ∀ a, Measurable fun x : X₀ => ENNReal.ofReal (R.M n a (Sum.inl x) ^ 4) := fun a =>
    ENNReal.measurable_ofReal.comp ((hm a).pow_const 4)
  calc _ ≤ ∫⁻ x, ENNReal.ofReal (1 / 4 * q * (u ⬝ᵥ u) ^ 2) * ∑ a, ENNReal.ofReal (R.M n a (Sum.inl x) ^ 4) ∂μ n := by
        refine lintegral_mono fun x => ?_
        rw [← ENNReal.ofReal_sum_of_nonneg fun a _ => by positivity, ← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal (hpt x)
    _ = _ := by
        rw [lintegral_const_mul _ (Finset.measurable_fun_sum _ fun a _ => hm4 a),
          lintegral_finsetSum _ fun a _ => hm4 a]

/-- **(i), `σ(R_u) ≤ ∫₀¹∑|u_a|σ(∂_{u_a}R_{tu})dt`**, in squared form: `σ(R_u)² ≤ q|u|² sup_{t,a}σ(∂_{u_a}R_{tu})²`. -/
theorem lkb_i_sigma_57e (hB : NoiseBlock_57e R eps dn) (n : ℕ) (u : Fin q → ℝ)
    (hE : ∀ t ∈ Icc (0 : ℝ) 1, EB_57e R n (t • u) R.η₀) {s : ℝ≥0∞}
    (hs : ∀ t ∈ Icc (0 : ℝ) 1, ∀ a, sigSq_57e (R.ν n) (R.φ n) (R.dr n a (t • u) R.η₀) ≤ s) :
    sigSq_57e (R.ν n) (R.φ n) (R.r n u R.η₀) ≤ ENNReal.ofReal (q * (u ⬝ᵥ u)) * s := by
  have := hB.sfin n
  refine iSup₂_le fun c hc => ?_
  set w := lin (R.φ n) c
  have hwm : AEMeasurable w (R.ν n) := (aestronglyMeasurable_lin (R.ortho n) c).aemeasurable
  let pr : ℝ → ℝ := fun t => max 0 (min t 1)
  have hprc : Continuous pr := by fun_prop
  have hpr : ∀ t, pr t ∈ Icc (0 : ℝ) 1 := fun t => ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
  have hpr1 : ∀ t ∈ Icc (0 : ℝ) 1, pr t = t := fun t ht => by simp only [pr]; rw [min_eq_left ht.2, max_eq_right ht.1]
  let g : Fin q → ℝ → X₀ ⊕ ℕ → ℝ := fun a t x => R.dr n a (pr t • u) R.η₀ x
  have hgc : ∀ a x, Continuous fun t => g a t x := fun a x => by
    refine continuous_iff_continuousAt.2 fun t => ?_
    have h1 : ContinuousAt (fun v => R.Dr n v R.η₀ x (Pi.single a 1)) (pr t • u) :=
      (((hE _ (hpr t)).1 x).2 a).continuousAt
    exact ContinuousAt.comp (f := fun t => pr t • u) h1 (hprc.smul continuous_const).continuousAt
  have hgm : ∀ a, Measurable (Function.uncurry (g a)) := fun a =>
    measurable_uncurry_of_continuous_of_measurable (hgc a) fun t => hB.dr_meas n a _ _
  let F : ℝ → X₀ ⊕ ℕ → ℝ := fun t x => ∑ a, u a * g a t x
  have hFc : ∀ x, Continuous fun t => F t x := fun x => continuous_finsetSum _ fun a _ => (hgc a x).const_mul _
  have hint : ∀ x, R.r n u R.η₀ x = ∫ t in (0 : ℝ)..1, F t x := fun x => by
    have hd : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t : ℝ => R.r n (t • u) R.η₀ x) (F t x) t := fun t ht => by
      rw [uIcc_of_le zero_le_one] at ht
      have h1 : HasDerivAt (fun t : ℝ => t • u) u t := by simpa using (hasDerivAt_id t).smul_const u
      have h2 := ((hE t ht).1 x).1.comp_hasDerivAt t h1
      rw [clm_apply_eq_sum] at h2
      simp only [F, g, hpr1 t ht]
      exact h2
    have h3 := intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((hFc x).intervalIntegrable 0 1)
    rw [h3]; simp [R.r_zero]
  have hsq : ∀ x, R.r n u R.η₀ x ^ 2 ≤ ∫ t in (0 : ℝ)..1, F t x ^ 2 := fun x => by
    set I := R.r n u R.η₀ x
    have hF1 : IntervalIntegrable (fun t => F t x) volume 0 1 := (hFc x).intervalIntegrable 0 1
    have hF2 : IntervalIntegrable (fun t => F t x ^ 2) volume 0 1 := ((hFc x).pow 2).intervalIntegrable 0 1
    have h0 : 0 ≤ ∫ t in (0 : ℝ)..1, (F t x - I) ^ 2 := intervalIntegral.integral_nonneg zero_le_one fun _ _ => sq_nonneg _
    have e : (fun t => (F t x - I) ^ 2) = fun t => (F t x ^ 2 - 2 * I * F t x) + I ^ 2 := by funext t; ring
    rw [e, intervalIntegral.integral_add (hF2.sub (hF1.const_mul _)) (intervalIntegrable_const),
      intervalIntegral.integral_sub hF2 (hF1.const_mul _), intervalIntegral.integral_const_mul, ← hint x,
      intervalIntegral.integral_const] at h0
    simp only [sub_zero, one_smul] at h0
    nlinarith
  have hFq : ∀ t x, F t x ^ 2 ≤ q * ∑ a, u a ^ 2 * g a t x ^ 2 := fun t x => by
    have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin q))) (f := fun a => u a * g a t x)
    simpa [mul_pow] using this
  have hpt : ∀ x, ENNReal.ofReal ((R.r n u R.η₀ x * w x) ^ 2) ≤
      ∫⁻ t in Icc (0 : ℝ) 1, ∑ a, ENNReal.ofReal (q * u a ^ 2) * ENNReal.ofReal ((g a t x * w x) ^ 2) := fun x => by
    have h1 : ENNReal.ofReal ((R.r n u R.η₀ x * w x) ^ 2) ≤
        ENNReal.ofReal (∫ t in Icc (0 : ℝ) 1, F t x ^ 2 * w x ^ 2) := by
      refine ENNReal.ofReal_le_ofReal ?_
      rw [integral_mul_const, mul_pow, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
      exact mul_le_mul_of_nonneg_right (hsq x) (sq_nonneg _)
    refine h1.trans ?_
    have hi : Integrable (fun t => F t x ^ 2 * w x ^ 2) (volume.restrict (Icc (0 : ℝ) 1)) :=
      (((hFc x).pow 2).mul continuous_const).continuousOn.integrableOn_Icc
    rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun t => mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    refine lintegral_mono fun t => ?_
    have e1 : ∀ a, ENNReal.ofReal (q * u a ^ 2) * ENNReal.ofReal ((g a t x * w x) ^ 2) =
        ENNReal.ofReal (q * u a ^ 2 * (g a t x * w x) ^ 2) := fun a => (ENNReal.ofReal_mul (by positivity)).symm
    simp_rw [e1]
    rw [← ENNReal.ofReal_sum_of_nonneg fun a _ => by positivity]
    refine ENNReal.ofReal_le_ofReal ?_
    calc F t x ^ 2 * w x ^ 2 ≤ (q * ∑ a, u a ^ 2 * g a t x ^ 2) * w x ^ 2 :=
          mul_le_mul_of_nonneg_right (hFq t x) (sq_nonneg _)
      _ = _ := by rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun a _ => by ring
  have hmeas : ∀ a, AEMeasurable (fun z : (X₀ ⊕ ℕ) × ℝ => ENNReal.ofReal ((g a z.2 z.1 * w z.1) ^ 2))
      ((R.ν n).prod (volume.restrict (Icc (0 : ℝ) 1))) := fun a => by
    have h1 : AEMeasurable (fun z : (X₀ ⊕ ℕ) × ℝ => g a z.2 z.1) ((R.ν n).prod (volume.restrict (Icc (0 : ℝ) 1))) :=
      ((hgm a).comp measurable_swap).aemeasurable
    have h2 : AEMeasurable (fun z : (X₀ ⊕ ℕ) × ℝ => w z.1) ((R.ν n).prod (volume.restrict (Icc (0 : ℝ) 1))) :=
      hwm.comp_fst
    exact ENNReal.measurable_ofReal.comp_aemeasurable ((h1.mul h2).pow_const 2)
  calc ∫⁻ x, ENNReal.ofReal ((R.r n u R.η₀ x * w x) ^ 2) ∂R.ν n
      ≤ ∫⁻ x, (∫⁻ t in Icc (0 : ℝ) 1, ∑ a, ENNReal.ofReal (q * u a ^ 2) * ENNReal.ofReal ((g a t x * w x) ^ 2)) ∂R.ν n :=
        lintegral_mono hpt
    _ = ∫⁻ t in Icc (0 : ℝ) 1, (∫⁻ x, ∑ a, ENNReal.ofReal (q * u a ^ 2) * ENNReal.ofReal ((g a t x * w x) ^ 2) ∂R.ν n) := by
        refine lintegral_lintegral_swap ?_
        have : AEMeasurable (fun z : (X₀ ⊕ ℕ) × ℝ => ∑ a, ENNReal.ofReal (q * u a ^ 2) *
            ENNReal.ofReal ((g a z.2 z.1 * w z.1) ^ 2)) ((R.ν n).prod (volume.restrict (Icc (0 : ℝ) 1))) :=
          Finset.aemeasurable_fun_sum _ fun a _ => (hmeas a).const_mul _
        exact this
    _ ≤ ∫⁻ _t in Icc (0 : ℝ) 1, ENNReal.ofReal (q * (u ⬝ᵥ u)) * s := by
        refine lintegral_mono fun t => ?_
        have hgx : ∀ a, AEMeasurable (fun x => ENNReal.ofReal ((g a t x * w x) ^ 2)) (R.ν n) := fun a =>
          ENNReal.measurable_ofReal.comp_aemeasurable (((hB.dr_meas n a _ _).aemeasurable.mul hwm).pow_const 2)
        have h1 : ∀ a, ∫⁻ x, ENNReal.ofReal (q * u a ^ 2) * ENNReal.ofReal ((g a t x * w x) ^ 2) ∂R.ν n ≤
            ENNReal.ofReal (q * u a ^ 2) * s := fun a => by
          rw [lintegral_const_mul'' _ (hgx a)]
          gcongr
          exact (le_iSup₂ (f := fun (c : Fin (m n) → ℝ) (_ : c ⬝ᵥ c = 1) =>
            ∫⁻ x, ENNReal.ofReal ((R.dr n a (pr t • u) R.η₀ x * lin (R.φ n) c x) ^ 2) ∂R.ν n) c hc).trans (hs _ (hpr t) a)
        beta_reduce
        rw [lintegral_finsetSum' _ fun a _ => (hgx a).const_mul _]
        refine (Finset.sum_le_sum fun a _ => h1 a).trans (le_of_eq ?_)
        rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg fun a _ => by positivity, ← Finset.mul_sum]
        congr 3
        simp only [dotProduct, sq]
    _ = _ := by simp

/-- **`lem:lk-bounds`.** `R` a representation with the noise block, `μ` the measure of (F3), `λ` = `dω`.
* (i), under the local hypotheses ((F2), (F4), (E) at `η₀` on every ball): decomposition, no noise part, the bound of
  `‖ϱ_u‖²_μ` and its uniform convergence to `0`; `σ(R_u) → 0` uniformly;
* (ii), under (F4), wherever (E) holds: `‖∂_{u_a}R‖_μ² ≤ C`; `‖∂_{u_a}∂_{u_b}R‖_μ⁴ ≤ ∫M_a⁴∫M_b⁴ → 0`; the second derivatives
  involving `ε` vanish;
* (iii), under (P) (`𝒰ₙ` convex, containing `0`; `H` convex, bounded, `∋ η₀`), (F4), (F5), (E), (N) on `𝒰ₙ × H`;
* (iv), under (F4), (F5) and the first-order bounds of (N) on `{u} × [η₀,η]`, resp. `{0} × [η₀,η]`, `|η - η₀| ≤ D`.
All constants are independent of `n`, `u`, `η`. -/
theorem lem_lk_bounds_57e (hB : NoiseBlock_57e R eps dn) (h4 : F4B_57e R μ dn) :
    -- (i)
    ((F2B_57e R {R.η₀} ∧ ∀ T : ℝ, ∀ᶠ n in atTop, ∀ u : Fin q → ℝ, ‖u‖ ≤ T → EB_57e R n u R.η₀) →
      ∀ T : ℝ, (∀ᶠ n in atTop, ∀ u : Fin q → ℝ, ‖u‖ ≤ T →
          (∀ j, R.r n u R.η₀ (Sum.inr j) - ∑ a, u a * R.dr n a 0 R.η₀ (Sum.inr j) = 0) ∧
          muSq_57e (μ n) (m n) (fun x => R.r n u R.η₀ x - ∑ a, u a * R.dr n a 0 R.η₀ x) ≤
            ENNReal.ofReal (1 / 4 * q * (u ⬝ᵥ u) ^ 2) * ∑ a, ∫⁻ x, ENNReal.ofReal (R.M n a (Sum.inl x) ^ 4) ∂μ n) ∧
        ∀ ε > (0 : ℝ≥0∞), ∀ᶠ n in atTop, ∀ u : Fin q → ℝ, ‖u‖ ≤ T →
          muSq_57e (μ n) (m n) (fun x => R.r n u R.η₀ x - ∑ a, u a * R.dr n a 0 R.η₀ x) ≤ ε ∧
          sigSq_57e (R.ν n) (R.φ n) (R.r n u R.η₀) ≤ ε) ∧
    -- (ii)
    ((∃ C : ℝ, ∀ᶠ n in atTop, ∀ u η, EB_57e R n u η → ∀ a, muSq_57e (μ n) (m n) (R.dr n a u η) ≤ ENNReal.ofReal C) ∧
      (∀ n u η, EB_57e R n u η → ∀ a b,
        muSq_57e (μ n) (m n) (fun x => R.D2r n a u η x (Pi.single b 1)) ^ 2 ≤
          (∫⁻ x, ENNReal.ofReal (R.M n a (Sum.inl x) ^ 4) ∂μ n) * ∫⁻ x, ENNReal.ofReal (R.M n b (Sum.inl x) ^ 4) ∂μ n) ∧
      (∀ ε > (0 : ℝ≥0∞), ∀ᶠ n in atTop, ∀ u η, EB_57e R n u η → ∀ a b,
        muSq_57e (μ n) (m n) (fun x => R.D2r n a u η x (Pi.single b 1)) ≤ ε) ∧
      (∀ n u η, EB_57e R n u η → ∀ a b, (eps = some a ∨ eps = some b) → ∀ x, R.D2r n a u η x (Pi.single b 1) = 0)) ∧
    ∀ (w : ℝ → ℝ) (C₀ : ℝ) (d : ℕ), F5B_57e R μ lam w C₀ d →
      ∀ (G : ℕ → (Fin q → ℝ) → N → X₀ → (N →L[ℝ] ℝ)) (Gm : ℕ → Fin q → (Fin q → ℝ) → N → X₀ → (N →L[ℝ] ℝ)) (Cn : ℝ),
      0 ≤ Cn →
    -- (iii)
    ((∀ (𝒰 : ℕ → Set (Fin q → ℝ)) (H : Set N) (Gh : ℕ → (Fin q → ℝ) → N → X₀ → (N →L[ℝ] (N →L[ℝ] ℝ))),
        (∀ n, Convex ℝ (𝒰 n)) → (∀ᶠ n in atTop, (0 : Fin q → ℝ) ∈ 𝒰 n) → Convex ℝ H → Bornology.IsBounded H → R.η₀ ∈ H →
        (∀ᶠ n in atTop, ∀ u ∈ 𝒰 n, ∀ η ∈ H, EB_57e R n u η ∧ N1B_57e R w G Gm Cn H n u η ∧
          ∀ x : X₀, HasFDerivWithinAt (fun e => G n u e x) (Gh n u η x) H η ∧
            ‖Gh n u η x‖ ≤ Cn * w (R.ρ n (Sum.inl x))) →
        ∃ C : ℝ, ∀ᶠ n in atTop, ∀ u ∈ 𝒰 n, ∀ η ∈ H,
          muSq_57e (μ n) (m n) (R.r n u η) ≤ ENNReal.ofReal (C * (1 + u ⬝ᵥ u)) ∧
          ∫⁻ x, ENNReal.ofReal (‖G n u η x‖ ^ 2) ∂μ n ≤ ENNReal.ofReal C ∧
          (∀ a, ∫⁻ x, ENNReal.ofReal (‖Gm n a u η x‖ ^ 2) ∂μ n ≤ ENNReal.ofReal C) ∧
          ∫⁻ x, ENNReal.ofReal (‖Gh n u η x‖ ^ 2) ∂μ n ≤ ENNReal.ofReal C) ∧
    -- (iv)
      ∀ D : ℝ, 0 ≤ D →
        (∃ C : ℝ, ∀ n u η, ‖η - R.η₀‖ ≤ D → (∀ e ∈ segment ℝ R.η₀ η, N1B_57e R w G Gm Cn (segment ℝ R.η₀ η) n u e) →
          muSq_57e (μ n) (m n) (fun x => R.r n u η x - R.r n u R.η₀ x) ≤
              ENNReal.ofReal ((Cn * D) ^ 2) * ∫⁻ x, ENNReal.ofReal (w (R.ρ n (Sum.inl x)) ^ 2) ∂μ n ∧
            ENNReal.ofReal ((Cn * D) ^ 2) * ∫⁻ x, ENNReal.ofReal (w (R.ρ n (Sum.inl x)) ^ 2) ∂μ n ≤ ENNReal.ofReal C) ∧
        (∀ ε > (0 : ℝ≥0∞), ∀ᶠ n in atTop, ∀ η, ‖η - R.η₀‖ ≤ D →
          (∀ e ∈ segment ℝ R.η₀ η, N1B_57e R w G Gm Cn (segment ℝ R.η₀ η) n 0 e) → ∀ a,
            muSq_57e (μ n) (m n) (fun x => R.dr n a 0 η x - R.dr n a 0 R.η₀ x) ≤ ε) ∧
        ∃ C : ℝ, ∀ n η, ‖η - R.η₀‖ ≤ D → (∀ e ∈ segment ℝ R.η₀ η, N1B_57e R w G Gm Cn (segment ℝ R.η₀ η) n 0 e) →
          ∀ A : ℝ, 1 ≤ A →
            ∫⁻ x in {x | A < R.ρ n (Sum.inl x)}, ENNReal.ofReal (R.r n 0 η (Sum.inl x) ^ 2) ∂μ n ≤
              ENNReal.ofReal C * ∫⁻ x in {x | A < R.ρ n (Sum.inl x)}, ENNReal.ofReal (w (R.ρ n (Sum.inl x)) ^ 2) ∂lam n ∧
            ∫⁻ x in {x | R.ρ n (Sum.inl x) ≤ A}, ENNReal.ofReal |R.r n 0 η (Sum.inl x)| ∂μ n ≤
              ENNReal.ofReal (C * A ^ d)) := by
  have hMm : ∀ n a, Measurable fun x : X₀ => R.M n a (Sum.inl x) := fun n a => (hB.M_meas n a).comp measurable_inl
  obtain ⟨C₂, hC₂, h2, hdn⟩ := h4.two
  have h4sum : Tendsto (fun n => ∑ a, ∫⁻ x, ENNReal.ofReal (R.M n a (Sum.inl x) ^ 4) ∂μ n) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ fun a _ => h4.four a
  have hD2n : ∀ n u η, EB_57e R n u η → ∀ a j, R.D2r n a u η (Sum.inr j) = 0 := fun n u η hE a j => by
    have h := (hE.1 (Sum.inr j)).2 a
    have e : (fun v => R.Dr n v η (Sum.inr j) (Pi.single a 1)) = fun _ => dn n * epsC_57e eps (Pi.single a 1) :=
      funext fun v => hB.Dr_noise n v η j _
    rw [e] at h
    exact h.unique (hasFDerivAt_const _ _)
  have hsec : ∀ n u η, EB_57e R n u η → ∀ a b,
      muSq_57e (μ n) (m n) (fun x => R.D2r n a u η x (Pi.single b 1)) =
        ∫⁻ x, ENNReal.ofReal (R.D2r n a u η (Sum.inl x) (Pi.single b 1) ^ 2) ∂μ n := fun n u η hE a b => by
    unfold muSq_57e; beta_reduce; rw [hD2n n u η hE a 0]; simp
  have hii2 : ∀ n u η, EB_57e R n u η → ∀ a b,
      muSq_57e (μ n) (m n) (fun x => R.D2r n a u η x (Pi.single b 1)) ^ 2 ≤
        (∫⁻ x, ENNReal.ofReal (R.M n a (Sum.inl x) ^ 4) ∂μ n) * ∫⁻ x, ENNReal.ofReal (R.M n b (Sum.inl x) ^ 4) ∂μ n :=
    fun n u η hE a b => by
      rw [hsec n u η hE a b]
      exact lk_ii_second (μ n) _ _ _ (hMm n a) (hMm n b) (hB.M_nonneg n a) (hB.M_nonneg n b) fun x => (hE.2 x).2 a b
  refine ⟨fun ⟨hF2, hEb⟩ T => ⟨?_, fun ε hε => ?_⟩, ⟨⟨C₂, ?_⟩, hii2, fun ε hε => ?_, fun n u η hE a b hab x => ?_⟩, ?_⟩
  · filter_upwards [hEb T] with n hn u hu
    exact lkb_i_rem_57e hB n u fun t ht => hn _ ((norm_smul_le _ _).trans (by
      rw [Real.norm_eq_abs, abs_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hu))
  · set K : ℝ := 1 / 4 * q * (q * T ^ 2) ^ 2 with hK
    have h1 : Tendsto (fun n => ENNReal.ofReal K * ∑ a, ∫⁻ x, ENNReal.ofReal (R.M n a (Sum.inl x) ^ 4) ∂μ n) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul h4sum (Or.inr ENNReal.ofReal_ne_top)
    set K2 : ℝ := q * (q * T ^ 2) + 1 with hK2def
    have hK2 : 0 < K2 := by positivity
    set ε₁ : ℝ := (min ε 1).toReal / K2 with hε₁def
    have hmin : 0 < min ε 1 := lt_min hε one_pos
    have hmint : min ε 1 ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
    have hε₁ : 0 < ε₁ := div_pos (ENNReal.toReal_pos hmin.ne' hmint) hK2
    filter_upwards [hEb T, ENNReal.tendsto_nhds_zero.1 h1 ε hε, hF2 T ε₁ hε₁] with n hn h2n h3n u hu
    have htu : ∀ t ∈ Icc (0 : ℝ) 1, ‖t • u‖ ≤ T := fun t ht => (norm_smul_le _ _).trans (by
      rw [Real.norm_eq_abs, abs_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hu)
    have hd := dot_le_57e u hu
    have hd0 : 0 ≤ u ⬝ᵥ u := Finset.sum_nonneg fun i _ => mul_self_nonneg _
    refine ⟨((lkb_i_rem_57e (μ := μ) hB n u fun t ht => hn _ (htu t ht)).2.trans ?_).trans h2n, ?_⟩
    · refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd0 hd 2) (by positivity)
    · refine (lkb_i_sigma_57e hB n u (fun t ht => hn _ (htu t ht)) (s := ENNReal.ofReal ε₁)
        fun t ht a => h3n _ (htu t ht) _ rfl a).trans ?_
      rw [← ENNReal.ofReal_mul (by positivity)]
      calc _ ≤ ENNReal.ofReal (min ε 1).toReal := ENNReal.ofReal_le_ofReal (by
            have h5 : q * (u ⬝ᵥ u) ≤ K2 := by
              have := mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (α := ℝ) q); linarith
            calc _ ≤ K2 * ε₁ := mul_le_mul_of_nonneg_right h5 hε₁.le
              _ = _ := mul_div_cancel₀ _ hK2.ne')
        _ = min ε 1 := ENNReal.ofReal_toReal hmint
        _ ≤ ε := min_le_left _ _
  · filter_upwards [h2, hdn] with n hn1 hn2 u η hE a
    unfold muSq_57e
    have hnoise : R.dr n a u η (Sum.inr 0) = dn n * epsC_57e eps (Pi.single a 1) := hB.Dr_noise n u η 0 _
    rw [hnoise]
    by_cases ha : eps = some a
    · have h0 : ∀ x : X₀, R.dr n a u η (Sum.inl x) = 0 := fun x => by
        have := (hE.2 x).1 a; rw [hB.M_eps n a ha x] at this; exact abs_nonpos_iff.1 this
      simp only [h0]
      have h1 : epsC_57e eps (Pi.single a (1 : ℝ) : Fin q → ℝ) = 1 := by rw [ha]; simp [epsC_57e]
      rw [h1, mul_one]
      simpa using ENNReal.ofReal_le_ofReal hn2
    · have h1 : epsC_57e eps (Pi.single a (1 : ℝ) : Fin q → ℝ) = 0 := by
        cases hh : eps with
        | none => rfl
        | some e =>
          have : e ≠ a := fun h => ha (by rw [hh, h])
          simp [epsC_57e, this]
      rw [h1]
      have := (lint_sq_le_of_abs_le (μ n) (fun x : X₀ => R.dr n a u η (Sum.inl x)) (fun x => R.M n a (Sum.inl x))
        fun x => (hE.2 x).1 a).trans (hn1 a)
      simpa using this
  · have h1 : ∀ a b, ∀ᶠ n in atTop, (∫⁻ x, ENNReal.ofReal (R.M n a (Sum.inl x) ^ 4) ∂μ n) *
        ∫⁻ x, ENNReal.ofReal (R.M n b (Sum.inl x) ^ 4) ∂μ n ≤ ε ^ 2 := fun a b => by
      have ht : Tendsto (fun n => (∫⁻ x, ENNReal.ofReal (R.M n a (Sum.inl x) ^ 4) ∂μ n) *
          ∫⁻ x, ENNReal.ofReal (R.M n b (Sum.inl x) ^ 4) ∂μ n) atTop (𝓝 0) := by
        simpa using ENNReal.Tendsto.mul (h4.four a) (Or.inr ENNReal.zero_ne_top) (h4.four b) (Or.inr ENNReal.zero_ne_top)
      exact ENNReal.tendsto_nhds_zero.1 ht _ (ENNReal.pow_pos hε 2)
    filter_upwards [eventually_all.2 fun a => eventually_all.2 fun b => h1 a b] with n hn u η hE a b
    exact (ENNReal.pow_le_pow_left_iff two_ne_zero).1 ((hii2 n u η hE a b).trans (hn a b))
  · cases x with
    | inr j => rw [hD2n n u η hE a j]; rfl
    | inl x =>
      have h := (hE.2 x).2 a b
      have h0 : R.M n a (Sum.inl x) * R.M n b (Sum.inl x) = 0 := by
        rcases hab with h1 | h1
        · rw [hB.M_eps n a h1 x, zero_mul]
        · rw [hB.M_eps n b h1 x, mul_zero]
      rw [h0] at h; exact abs_nonpos_iff.1 h
  intro w C₀ d h5 G Gm Cn hCn
  obtain ⟨Cw, hCw0, hCw⟩ := h5.tail
  have hC₀ := h5.C₀_nonneg
  have hwn : ∀ n, Measurable fun x : X₀ => w (R.ρ n (Sum.inl x)) := fun n => h5.w_meas.comp (h5.ρ_meas n)
  have hw1 : ∀ n (x : X₀), w (R.ρ n (Sum.inl x)) ^ 2 ≤ 1 := fun n x => pow_le_one₀ (h5.w01 _).1 (h5.w01 _).2
  set W : ℝ := C₀ * (1 + Cw) with hW
  have hW0 : 0 ≤ W := by positivity
  have hWb : ∀ n, ∫⁻ x, ENNReal.ofReal (w (R.ρ n (Sum.inl x)) ^ 2) ∂μ n ≤ ENNReal.ofReal W := fun n => by
    refine (lint_w_le (μ n) (lam n) _ (h5.ρ_meas n) C₀ d (h5.f5 n) _ (hwn n) (hw1 n)).trans ?_
    rw [hW, ENNReal.ofReal_mul hC₀, ENNReal.ofReal_add zero_le_one hCw0, ENNReal.ofReal_one]
    gcongr; exact hCw n
  have hscale : ∀ n (K : ℝ) (g : X₀ → ℝ), (∀ x, |g x| ≤ K * w (R.ρ n (Sum.inl x))) →
      ∫⁻ x, ENNReal.ofReal (g x ^ 2) ∂μ n ≤
        ENNReal.ofReal (K ^ 2) * ∫⁻ x, ENNReal.ofReal (w (R.ρ n (Sum.inl x)) ^ 2) ∂μ n := fun n K g hg => by
    refine (lint_sq_le_of_abs_le (μ n) g _ hg).trans (le_of_eq ?_)
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_congr fun x => by rw [← ENNReal.ofReal_mul (sq_nonneg _), mul_pow]
  have hscaleW : ∀ n (K : ℝ) (g : X₀ → ℝ), (∀ x, |g x| ≤ K * w (R.ρ n (Sum.inl x))) →
      ∫⁻ x, ENNReal.ofReal (g x ^ 2) ∂μ n ≤ ENNReal.ofReal (K ^ 2 * W) := fun n K g hg => by
    refine (hscale n K g hg).trans ?_
    rw [ENNReal.ofReal_mul (sq_nonneg _)]
    gcongr; exact hWb n
  have hseg : ∀ n u η D, ‖η - R.η₀‖ ≤ D → (∀ e ∈ segment ℝ R.η₀ η, N1B_57e R w G Gm Cn (segment ℝ R.η₀ η) n u e) →
      ∀ x : X₀, |R.r n u η (Sum.inl x) - R.r n u R.η₀ (Sum.inl x)| ≤ Cn * D * w (R.ρ n (Sum.inl x)) ∧
        ∀ a, |R.dr n a u η (Sum.inl x) - R.dr n a u R.η₀ (Sum.inl x)| ≤
          D * (R.M n a (Sum.inl x) * w (R.ρ n (Sum.inl x))) := fun n u η D hD hN x => by
    have hcv := convex_segment (𝕜 := ℝ) R.η₀ η
    have hl := left_mem_segment ℝ R.η₀ η
    have hr := right_mem_segment ℝ R.η₀ η
    refine ⟨?_, fun a => ?_⟩
    · have := mvt_nuis (fun e => R.r n u e (Sum.inl x)) (fun e => G n u e x) _ hcv (fun e he => (hN e he x).1) _
        (fun e he => (hN e he x).2.1) hl hr
      refine this.trans ?_
      calc _ ≤ Cn * w (R.ρ n (Sum.inl x)) * D := mul_le_mul_of_nonneg_left hD (mul_nonneg hCn (h5.w01 _).1)
        _ = _ := by ring
    · have := mvt_nuis (fun e => R.dr n a u e (Sum.inl x)) (fun e => Gm n a u e x) _ hcv
        (fun e he => ((hN e he x).2.2 a).1) _ (fun e he => ((hN e he x).2.2 a).2) hl hr
      refine this.trans ?_
      calc _ ≤ R.M n a (Sum.inl x) * w (R.ρ n (Sum.inl x)) * D :=
            mul_le_mul_of_nonneg_left hD (mul_nonneg (hB.M_nonneg n a x) (h5.w01 _).1)
        _ = _ := by ring
  refine ⟨fun 𝒰 H Gh hUc hU0 hHc hHb h0H hN => ?_, fun D hD => ⟨⟨(Cn * D) ^ 2 * W, fun n u η hη hN => ?_⟩, fun ε hε => ?_, ?_⟩⟩
  · -- (iii)
    obtain ⟨Db, hDb⟩ := isBounded_iff_forall_norm_le.1 hHb
    set D := Db + ‖R.η₀‖ with hDdef
    have hDη : ∀ η ∈ H, ‖η - R.η₀‖ ≤ D := fun η hη => (norm_sub_le _ _).trans (by linarith [hDb η hη])
    have hD0 : 0 ≤ D := (norm_nonneg _).trans (hDη _ h0H)
    set C3 := 2 * q * C₂ + 2 * (Cn * D) ^ 2 * W + C₂ with hC3
    have hC30 : 0 ≤ C3 := by positivity
    have hCW : 0 ≤ Cn ^ 2 * W := by positivity
    refine ⟨2 * C3 + Cn ^ 2 * W + C₂, ?_⟩
    filter_upwards [hN, h2, hdn, hU0] with n hNn h2n hdnn h0U u hu η hη
    obtain ⟨hE, hN1, hN2⟩ := hNn u hu η hη
    refine ⟨?_, ?_, fun a => ?_, ?_⟩
    · have hNs : ∀ e ∈ segment ℝ R.η₀ η, N1B_57e R w G Gm Cn (segment ℝ R.η₀ η) n u e := fun e he => by
        have hsub := hHc.segment_subset h0H hη
        intro x
        obtain ⟨a1, a2, a3⟩ := (hNn u hu e (hsub he)).2.1 x
        exact ⟨a1.mono hsub, a2, fun a => ⟨(a3 a).1.mono hsub, (a3 a).2⟩⟩
      have hr : ∀ x : X₀, |R.r n u η (Sum.inl x)| ≤
          ∑ a, |u a| * R.M n a (Sum.inl x) + Cn * D * w (R.ρ n (Sum.inl x)) := fun x => by
        have h1 := mvt_jet (fun v => R.r n v R.η₀ (Sum.inl x)) (fun v => R.Dr n v R.η₀ (Sum.inl x)) (𝒰 n) u
          (fun t ht => (hUc n).smul_mem_of_zero_mem h0U hu ht) (fun v hv => ((hNn v hv _ h0H).1.1 (Sum.inl x)).1)
          (fun a => R.M n a (Sum.inl x)) (fun v hv a => ((hNn v hv _ h0H).1.2 x).1 a)
        simp only [R.r_zero, sub_zero] at h1
        have h3 := (hseg n u η D (hDη η hη) hNs x).1
        have := abs_add_le (R.r n u R.η₀ (Sum.inl x)) (R.r n u η (Sum.inl x) - R.r n u R.η₀ (Sum.inl x))
        rw [add_sub_cancel] at this
        linarith
      have h3 := lk_iii (μ n) (fun a x => R.M n a (Sum.inl x)) (hMm n) (fun x => w (R.ρ n (Sum.inl x))) (hwn n)
        (fun x => R.r n u η (Sum.inl x)) u (Cn * D) hr C₂ W hC₂ hW0 h2n (hWb n) (dn n) 1 (m n) (epsC_57e eps u) one_pos hdnn
      unfold muSq_57e
      rw [hB.r_noise]
      simp only [div_one, one_pow] at h3
      refine h3.trans (ENNReal.ofReal_le_ofReal ?_)
      have h4' := epsC_sq_le_57e eps u
      have h5' : ∑ a, u a ^ 2 = u ⬝ᵥ u := by simp [dotProduct, sq]
      have h6 : 0 ≤ u ⬝ᵥ u := Finset.sum_nonneg fun i _ => mul_self_nonneg _
      rw [h5', ← hC3]
      have h7 : C3 * (1 + u ⬝ᵥ u + epsC_57e eps u ^ 2) ≤ C3 * (2 * (1 + u ⬝ᵥ u)) :=
        mul_le_mul_of_nonneg_left (by linarith) hC30
      have h8 : 0 ≤ (Cn ^ 2 * W + C₂) * (1 + u ⬝ᵥ u) := by positivity
      linarith [h7, h8, show (2 * C3 + Cn ^ 2 * W + C₂) * (1 + u ⬝ᵥ u) =
        C3 * (2 * (1 + u ⬝ᵥ u)) + (Cn ^ 2 * W + C₂) * (1 + u ⬝ᵥ u) by ring]
    · refine (hscaleW n Cn (fun x => ‖G n u η x‖) fun x => by rw [abs_norm]; exact (hN1 x).2.1).trans
        (ENNReal.ofReal_le_ofReal (by linarith))
    · refine le_trans ?_ ((h2n a).trans (ENNReal.ofReal_le_ofReal (by linarith)))
      refine lint_sq_le_of_abs_le (μ n) (fun x => ‖Gm n a u η x‖) _ fun x => ?_
      rw [abs_norm]
      exact ((hN1 x).2.2 a).2.trans (mul_le_of_le_one_right (hB.M_nonneg n a x) (h5.w01 _).2)
    · refine (hscaleW n Cn (fun x => ‖Gh n u η x‖) fun x =>
        (abs_of_nonneg (norm_nonneg (Gh n u η x))).le.trans (hN2 x).2).trans
        (ENNReal.ofReal_le_ofReal (by linarith))
  · -- (iv), first claim
    have h1 := fun x => (hseg n u η D hη hN x).1
    refine ⟨?_, ?_⟩
    · unfold muSq_57e
      beta_reduce
      rw [hB.r_noise, hB.r_noise, sub_self]
      simpa using hscale n (Cn * D) _ h1
    · rw [ENNReal.ofReal_mul (sq_nonneg _)]
      gcongr; exact hWb n
  · -- (iv), second claim
    set ε' : ℝ := (min ε 1).toReal with hε'def
    have hmin : 0 < min ε 1 := lt_min hε one_pos
    have hmint : min ε 1 ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
    have hε' : 0 < ε' := ENNReal.toReal_pos hmin.ne' hmint
    set τ : ℝ := ε' / (2 * (D ^ 2 * C₂ + 1)) with hτdef
    have hτ : 0 < τ := by positivity
    obtain ⟨A₀, hA₀⟩ := eventually_atTop.1 ((h5.w_lim.eventually (gt_mem_nhds (Real.sqrt_pos.2 hτ))))
    set A := max A₀ 1
    have hA1 : 1 ≤ A := le_max_right _ _
    have hAd : 0 ≤ C₀ * A ^ d := by positivity
    set β : ℝ := Real.sqrt (ε' / (2 * (D ^ 2 * (C₀ * A ^ d) + 1))) with hβdef
    have hβ : 0 < β := Real.sqrt_pos.2 (by positivity)
    have hβ2 : β ^ 2 = ε' / (2 * (D ^ 2 * (C₀ * A ^ d) + 1)) := Real.sq_sqrt (by positivity)
    filter_upwards [h2, eventually_all.2 fun a => h4.low a A β hβ] with n h2n hlow η hη hN a
    have hb := lk_iv_b (μ n) (lam n) (fun x => R.ρ n (Sum.inl x)) (h5.ρ_meas n) C₀ d (h5.f5 n)
      (fun x => w (R.ρ n (Sum.inl x))) (fun x => R.M n a (Sum.inl x))
      (fun x => R.dr n a 0 η (Sum.inl x) - R.dr n a 0 R.η₀ (Sum.inl x)) (hwn n) (hMm n a) (hw1 n) D
      (fun x => (hseg n 0 η D hη hN x).2 a) A hA1 (ENNReal.ofReal (β ^ 2)) (ENNReal.ofReal τ)
      (fun x hx => ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (hB.M_nonneg n a x) (hlow a x hx) 2))
      (fun x hx => ENNReal.ofReal_le_ofReal (by
        have h1 := hA₀ _ ((le_max_left A₀ 1).trans hx.le)
        have h3 := pow_le_pow_left₀ (h5.w01 _).1 h1.le 2
        rwa [Real.sq_sqrt hτ.le] at h3))
    have hnz : R.dr n a 0 η (Sum.inr 0) - R.dr n a 0 R.η₀ (Sum.inr 0) = 0 := by
      rw [L2Rep.dr, L2Rep.dr, hB.Dr_noise, hB.Dr_noise, sub_self]
    unfold muSq_57e
    beta_reduce
    rw [hnz]
    calc _ ≤ ENNReal.ofReal (D ^ 2) * (ENNReal.ofReal (C₀ * A ^ d) * ENNReal.ofReal (β ^ 2) +
          ENNReal.ofReal τ * ENNReal.ofReal C₂) := by
          simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, ENNReal.ofReal_zero, add_zero]
          refine hb.trans ?_
          gcongr; exact h2n a
      _ = ENNReal.ofReal (D ^ 2 * (C₀ * A ^ d * β ^ 2 + τ * C₂)) := by
          rw [← ENNReal.ofReal_mul hAd, ← ENNReal.ofReal_mul hτ.le, ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_mul (sq_nonneg _)]
      _ ≤ ENNReal.ofReal ε' := by
          refine ENNReal.ofReal_le_ofReal ?_
          have e1 : D ^ 2 * (C₀ * A ^ d) * β ^ 2 ≤ ε' / 2 := by
            rw [hβ2, mul_div_assoc', div_le_iff₀ (by positivity)]
            nlinarith [mul_nonneg (sq_nonneg D) hAd]
          have e2 : D ^ 2 * C₂ * τ ≤ ε' / 2 := by
            rw [hτdef, mul_div_assoc', div_le_iff₀ (by positivity)]
            nlinarith [mul_nonneg (sq_nonneg D) hC₂]
          linarith [show D ^ 2 * (C₀ * A ^ d * β ^ 2 + τ * C₂) = D ^ 2 * (C₀ * A ^ d) * β ^ 2 + D ^ 2 * C₂ * τ by ring]
      _ = min ε 1 := ENNReal.ofReal_toReal hmint
      _ ≤ ε := min_le_left _ _
  · -- (iv), last two claims
    set K := Cn * D with hKdef
    have hK0 : 0 ≤ K := by positivity
    refine ⟨C₀ * K ^ 2 + C₀ * K, fun n η hη hN A hA => ?_⟩
    have h1 : ∀ x : X₀, |R.r n 0 η (Sum.inl x)| ≤ K * w (R.ρ n (Sum.inl x)) := fun x => by
      have := (hseg n 0 η D hη hN x).1
      rwa [R.r_zero, sub_zero] at this
    have hrm : Measurable fun x : X₀ => R.r n 0 η (Sum.inl x) := (hB.r_meas n 0 η).comp measurable_inl
    refine ⟨(lk_iv_c (μ n) (lam n) _ C₀ d (h5.f5 n) _ _ hrm K h1 A hA).trans ?_, ?_⟩
    · rw [← mul_assoc, ← ENNReal.ofReal_mul hC₀]
      refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
      linarith [mul_nonneg hC₀ hK0]
    · refine (lk_iv_d (μ n) (lam n) _ C₀ d (h5.f5 n) _ (fun x => (h5.w01 _).2) _ hrm K hK0 h1 A hA).trans ?_
      have hAd : 0 ≤ A ^ d := by positivity
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      nlinarith [mul_nonneg (mul_nonneg hC₀ (sq_nonneg K)) hAd]

end MLEJets.Bridge
#print axioms MLEJets.Bridge.lem_lk_bounds_57e
