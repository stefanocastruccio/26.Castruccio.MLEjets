import MLEJets.Bridge.L2LkVerify
import GaussianLean.Matrices.L2CompressionLin

/-!
# Bridge 1, part (a), `L²(C_h)` form: (H1)–(H3) from the hypotheses of `sec:lk-hyp` (FinRep fix, step 2)

Mirror of `FinRep.conditions_a_of_hyps` (`MLEJets.Bridge.ConditionsA`) for the paper's representation
`V ⊂ L²(νₙ)` (`L2Rep`): sums `∑ⱼ gⱼμⱼ` become integrals `∫ g·Π dν` against the Christoffel weight
`Π(x,x) = chrW (φ n) x`. Finite sums need no regularity; integrals do, and the side conditions are collected in
`L2Rep.Reg`: the symbols `r_{u,η₀}` and `∂ₐr_{0,η₀}` are measurable, and for all large `n` the envelopes `Mₐ` are
bounded with `Mₐ²Π`, `Mₐ⁴Π` integrable (in the bounded case `Mₐ = C_*Δ_aa m_a` with `Δ_aa sup m_a → 0`, these are the
side inputs of `L2Rep.lk_verify_bounded`).

* `L2Rep.hasFDerivAt_Eη_apply`: `u ↦ Eₙ(u,η)ᵢₗ = ∫ r_{u,η}φᵢφₗ dν` is differentiable, with derivative
  `∫ φᵢφₗ ∂_u r dν`, from (E) on a neighbourhood (dominated by `(∑ₐMₐ)|φᵢφₗ|`);
* `L2Rep.lk_bounds_i_symbol`: `lem:lk-bounds`(i) pointwise, `|ϱ_u| ≤ ½(∑ₐ|uₐ|Mₐ)²`;
* `L2Rep.gRem_eq`, `trace_gRem_le` (S2 with `¼‖u‖⁴q³∑ₐ∫Mₐ⁴Π dν`), `trace_D_sq_le_C`, `S1_trace`, `tendsto_norm_D`,
  `S2`, `H1`, `H2`;
* `L2Rep.conditions_a_of_hyps`: (H1), (H2), (H3), `‖Dₐ‖ → 0`, same conclusion as `FinRep.conditions_a_of_hyps`.
-/

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Set Matrix AsymptoticStats GaussianLean.L2Compression
open scoped Matrix.Norms.L2Operator

set_option linter.unusedSectionVars false

namespace L2Rep

variable {q : ℕ} {N : Type*} {m : ℕ → ℕ} {X : Type*} [MeasurableSpace X] (R : L2Rep q N m X)

/-- Regularity side conditions of the `L²` form (vacuous in `FinRep`): measurable symbols at `η₀`; for all large `n`,
bounded envelopes with `Mₐ²Π`, `Mₐ⁴Π` integrable. -/
def Reg : Prop :=
  (∀ n u, AEStronglyMeasurable (R.r n u R.η₀) (R.ν n)) ∧
  (∀ n a, AEStronglyMeasurable (R.dr n a 0 R.η₀) (R.ν n)) ∧
  ∀ᶠ n in atTop, ∀ a, (∃ B, ∀ x, R.M n a x ≤ B) ∧
    Integrable (fun x => R.M n a x ^ 2 * chrW (R.φ n) x) (R.ν n) ∧
    Integrable (fun x => R.M n a x ^ 4 * chrW (R.φ n) x) (R.ν n)

/-! ### The `u`-derivative of `Eₙ(u,η)` -/

/-- Under (E) at `(n,u,η)`, `‖∂_u r_{u,η}(x)‖ ≤ ∑ₐ Mₐ(x)` (sup norm on `u`). -/
lemma norm_Dr_le {n : ℕ} {u : Fin q → ℝ} {η : N} (hE : R.Ept n u η) (x : X) :
    ‖R.Dr n u η x‖ ≤ ∑ a, R.M n a x := by
  have hM : ∀ a, 0 ≤ R.M n a x := fun a => (abs_nonneg _).trans ((hE x).2.2.1 a)
  refine ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun a _ => hM a) fun v => ?_
  rw [Real.norm_eq_abs, clm_apply_eq_sum, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [abs_mul, mul_comm]
  exact mul_le_mul ((hE x).2.2.1 a) (norm_le_pi_norm v a) (abs_nonneg _) (hM a)

/-- **The `u`-derivative of `Eₙ(u,η)`** (entrywise): if (E) holds at `(n,u,η)` for `u` in a neighbourhood `s` of
`u₀`, the symbols are measurable on `s`, `r_{u₀,η}` is bounded, `∂_u r_{u₀,η}` is measurable and the envelopes are
bounded, then `u ↦ ∫ r_{u,η}φᵢφₗ dν` has derivative `∫ φᵢφₗ ∂_u r_{u₀,η} dν` at `u₀`. -/
theorem hasFDerivAt_Eη_apply {n : ℕ} {η : N} {u₀ : Fin q → ℝ} {s : Set (Fin q → ℝ)} (hs : s ∈ 𝓝 u₀)
    (hE : ∀ u ∈ s, R.Ept n u η) (hrm : ∀ u ∈ s, AEStronglyMeasurable (R.r n u η) (R.ν n)) {B : ℝ}
    (hr0 : BddSymb (R.ν n) (R.r n u₀ η) B) (hDm : AEStronglyMeasurable (R.Dr n u₀ η) (R.ν n)) {BM : ℝ}
    (hMb : ∀ a, BddSymb (R.ν n) (R.M n a) BM) (i l : Fin (m n)) :
    HasFDerivAt (fun u => R.Eη n u η i l) (∫ x, (R.φ n i x * R.φ n l x) • R.Dr n u₀ η x ∂R.ν n) u₀ := by
  have hsum : BddSymb (R.ν n) (fun x => ∑ a, R.M n a x) (q * BM) := by
    refine ⟨Finset.aestronglyMeasurable_fun_sum _ fun a _ => (hMb a).meas, ?_⟩
    filter_upwards [ae_all_iff.2 fun a => (hMb a).bound] with x hx
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun a _ => hx a).trans ?_)
    simp
  exact hasFDerivAt_l2Mat_apply (R.ortho n) (F := fun u => R.r n u η) hs hrm hr0 hDm hsum
    (fun x u hu => R.norm_Dr_le (hE u hu) x) (fun x u hu => (hE u hu x).1) i l

/-! ### `lem:lk-bounds`(i) and (S2) -/

/-- **`lem:lk-bounds`(i), pointwise**: (E) on the segment `[0,u]` gives `|ϱ_u| ≤ ½(∑ₐ|uₐ|Mₐ)²` at every `x`. -/
theorem lk_bounds_i_symbol (n : ℕ) (u : Fin q → ℝ) (hE : ∀ t ∈ Icc (0 : ℝ) 1, R.Ept n (t • u) R.η₀) (x : X) :
    |R.r n u R.η₀ x - ∑ a, u a * R.dr n a 0 R.η₀ x| ≤ (∑ a, |u a| * R.M n a x) ^ 2 / 2 := by
  have h := taylor_two_le (fun v => R.r n v R.η₀ x) (fun v => R.Dr n v R.η₀ x) (fun a v => R.D2r n a v R.η₀ x) u
    (fun t ht => (hE t ht x).1) (fun t ht a => (hE t ht x).2.1 a) ((∑ a, |u a| * R.M n a x) ^ 2) (fun t ht => ?_)
  · have e : R.Dr n 0 R.η₀ x u = ∑ a, u a * R.dr n a 0 R.η₀ x := clm_apply_eq_sum _ _
    simpa [R.r_zero, e] using h
  · have hb := (hE t ht x).2.2.2
    calc |∑ a, u a * R.D2r n a (t • u) R.η₀ x u|
        ≤ ∑ a, |u a| * ∑ b, |u b| * (R.M n a x * R.M n b x) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
          rw [abs_mul, clm_apply_eq_sum]
          refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun b _ => ?_)) (abs_nonneg _)
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hb a b) (abs_nonneg _)
      _ = (∑ a, |u a| * R.M n a x) ^ 2 := by
          rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => ?_; ring

/-- `∂ₐr_{0,η₀}` is a bounded symbol when (E) holds at `(n,0,η₀)` and `Mₐ ≤ B`. -/
lemma bdd_dr0 {n : ℕ} (hE0 : R.Ept n 0 R.η₀) {a : Fin q} (hm : AEStronglyMeasurable (R.dr n a 0 R.η₀) (R.ν n))
    {B : ℝ} (hB : ∀ x, R.M n a x ≤ B) : BddSymb (R.ν n) (R.dr n a 0 R.η₀) B :=
  ⟨hm, ae_of_all _ fun x => ((hE0 x).2.2.1 a).trans (hB x)⟩

/-- **(S2), quantitative, `L²` form**: where (E) holds on `[0,u]`, the symbols are measurable and the envelopes are
bounded (`Mₐ ≤ Bₐ`) with `Mₐ⁴Π` integrable, `tr(Rₙ(u)²) ≤ ¼‖u‖⁴q³∑ₐ∫Mₐ⁴Π dν`. -/
theorem trace_gRem_le (n : ℕ) (u : Fin q → ℝ) (hE : ∀ t ∈ Icc (0 : ℝ) 1, R.Ept n (t • u) R.η₀)
    (hrm : AEStronglyMeasurable (R.r n u R.η₀) (R.ν n)) (hdm : ∀ a, AEStronglyMeasurable (R.dr n a 0 R.η₀) (R.ν n))
    (Bm : Fin q → ℝ) (hBm : ∀ a x, R.M n a x ≤ Bm a)
    (h4 : ∀ a, Integrable (fun x => R.M n a x ^ 4 * chrW (R.φ n) x) (R.ν n)) :
    (gRem R.E R.D n u * gRem R.E R.D n u).trace ≤
      ‖u‖ ^ 4 * (q : ℝ) ^ 3 / 4 * ∑ a, ∫ x, R.M n a x ^ 4 * chrW (R.φ n) x ∂R.ν n := by
  have hE0 : R.Ept n 0 R.η₀ := by simpa using hE 0 (by simp)
  have hM : ∀ a x, 0 ≤ R.M n a x := fun a x => (abs_nonneg _).trans ((hE0 x).2.2.1 a)
  have hd : ∀ a, BddSymb (R.ν n) (R.dr n a 0 R.η₀) (Bm a) := fun a => R.bdd_dr0 hE0 (hdm a) (hBm a)
  set ϱ : X → ℝ := fun x => R.r n u R.η₀ x - ∑ a, u a * R.dr n a 0 R.η₀ x with hϱ
  have hsumM : ∀ x, ∑ a, |u a| * R.M n a x ≤ ‖u‖ * ∑ a, R.M n a x := fun x => by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun a _ => ?_
    exact mul_le_mul_of_nonneg_right (norm_le_pi_norm u a) (hM a x)
  have hsumB : ∀ x, ‖u‖ * ∑ a, R.M n a x ≤ ‖u‖ * ∑ a, Bm a := fun x =>
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => hBm a x) (norm_nonneg u)
  have h0 : ∀ x, 0 ≤ ∑ a, |u a| * R.M n a x := fun x =>
    Finset.sum_nonneg fun a _ => mul_nonneg (abs_nonneg _) (hM a x)
  have hϱb : ∀ x, |ϱ x| ≤ (‖u‖ * ∑ a, Bm a) ^ 2 / 2 := fun x =>
    (R.lk_bounds_i_symbol n u hE x).trans (by gcongr; exact h0 x; exact (hsumM x).trans (hsumB x))
  have hlinb : ∀ x, |∑ a, u a * R.dr n a 0 R.η₀ x| ≤ ‖u‖ * ∑ a, Bm a := fun x => by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun a _ => ?_
    rw [abs_mul]
    exact mul_le_mul (norm_le_pi_norm u a) (((hE0 x).2.2.1 a).trans (hBm a x)) (abs_nonneg _) (norm_nonneg u)
  have hlinm : AEStronglyMeasurable (fun x => ∑ a, u a * R.dr n a 0 R.η₀ x) (R.ν n) :=
    Finset.aestronglyMeasurable_fun_sum _ fun a _ => (hdm a).const_mul (u a)
  have hϱB : BddSymb (R.ν n) ϱ ((‖u‖ * ∑ a, Bm a) ^ 2 / 2) := ⟨hrm.sub hlinm, ae_of_all _ hϱb⟩
  have hrB : BddSymb (R.ν n) (R.r n u R.η₀) ((‖u‖ * ∑ a, Bm a) ^ 2 / 2 + ‖u‖ * ∑ a, Bm a) := by
    refine ⟨hrm, ae_of_all _ fun x => ?_⟩
    have : R.r n u R.η₀ x = ϱ x + ∑ a, u a * R.dr n a 0 R.η₀ x := by simp [hϱ]
    rw [this]; exact (abs_add_le _ _).trans (add_le_add (hϱb x) (hlinb x))
  have hgR : gRem R.E R.D n u = l2Mat (R.ν n) (R.φ n) ϱ := by
    rw [l2Mat_sub_lincomb (R.ortho n) hrB u (fun a => R.dr n a 0 R.η₀) Bm hd]; rfl
  rw [hgR]
  refine (trace_sq_l2Mat_le (R.ortho n) hϱB).trans ?_
  have hint : Integrable (fun x => ‖u‖ ^ 4 * (q : ℝ) ^ 3 / 4 * ∑ a, R.M n a x ^ 4 * chrW (R.φ n) x) (R.ν n) :=
    (integrable_finsetSum _ fun a _ => h4 a).const_mul _
  have e : ∫ x, ‖u‖ ^ 4 * (q : ℝ) ^ 3 / 4 * ∑ a, R.M n a x ^ 4 * chrW (R.φ n) x ∂R.ν n =
      ‖u‖ ^ 4 * (q : ℝ) ^ 3 / 4 * ∑ a, ∫ x, R.M n a x ^ 4 * chrW (R.φ n) x ∂R.ν n := by
    rw [integral_const_mul, integral_finsetSum _ fun a _ => h4 a]
  rw [← e]
  refine integral_mono_of_nonneg (ae_of_all _ fun x => mul_nonneg (sq_nonneg _) (chrW_nonneg _ x)) hint
    (ae_of_all _ fun x => ?_)
  have hPi := chrW_nonneg (R.φ n) x
  have h4' := FinRep.sum_pow_four_le (fun a => R.M n a x)
  have hϱ2 : ϱ x ^ 2 ≤ ‖u‖ ^ 4 * (∑ a, R.M n a x) ^ 4 / 4 := by
    have : |ϱ x| ≤ (‖u‖ * ∑ a, R.M n a x) ^ 2 / 2 :=
      (R.lk_bounds_i_symbol n u hE x).trans (by gcongr; exact h0 x; exact hsumM x)
    have hsq := pow_le_pow_left₀ (abs_nonneg _) this 2
    rw [sq_abs] at hsq; nlinarith [hsq]
  calc ϱ x ^ 2 * chrW (R.φ n) x ≤ (‖u‖ ^ 4 * (∑ a, R.M n a x) ^ 4 / 4) * chrW (R.φ n) x :=
        mul_le_mul_of_nonneg_right hϱ2 hPi
    _ ≤ (‖u‖ ^ 4 * ((q : ℝ) ^ 3 * ∑ a, R.M n a x ^ 4) / 4) * chrW (R.φ n) x := by gcongr
    _ = _ := by
        show _ = ‖u‖ ^ 4 * (q : ℝ) ^ 3 / 4 * ∑ a, R.M n a x ^ 4 * chrW (R.φ n) x
        rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_div, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_; ring

/-! ### (S1), (S2), (H1)–(H3) -/

/-- **(S1), trace part**: `tr(Dₙₐ²) ≤ ∫(∂ₐr)²Π dν ≤ ∫Mₐ²Π dν ≤ C` for all large `n`. -/
theorem trace_D_sq_le_C (hR : R.Reg) (hF4 : R.HF4) (hE0 : R.HE (fun _ => Metric.closedBall 0 0) {R.η₀}) :
    ∃ C, ∀ᶠ n in atTop, ∀ a, (R.D n a * R.D n a).trace ≤ C := by
  obtain ⟨C, hC⟩ := hF4.2.1
  refine ⟨C, ?_⟩
  filter_upwards [hR.2.2, hE0, hC] with n hn hE hC a
  have hE' := hE 0 (Metric.mem_closedBall_self le_rfl) R.η₀ rfl
  obtain ⟨⟨B, hB⟩, h2, -⟩ := hn a
  refine (R.trace_D_sq_le (R.bdd_dr0 hE' (hR.2.1 n a) hB)).trans ((integral_mono_of_nonneg
    (ae_of_all _ fun x => mul_nonneg (sq_nonneg _) (chrW_nonneg _ x)) h2 (ae_of_all _ fun x => ?_)).trans (hC a))
  have : R.dr n a 0 R.η₀ x ^ 2 ≤ R.M n a x ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ((hE' x).2.2.1 a) 2
  exact mul_le_mul_of_nonneg_right this (chrW_nonneg _ x)

/-- **(S1) trace part in the builder's form** (`∀ n`). -/
theorem S1_trace (hR : R.Reg) (hF4 : R.HF4) (hE0 : R.HE (fun _ => Metric.closedBall 0 0) {R.η₀}) :
    ∃ C, ∀ n a, (R.D n a * R.D n a).trace ≤ C :=
  FinRep.exists_forall_le_of_eventually _ (R.trace_D_sq_le_C hR hF4 hE0)

/-- **(S1), operator-norm part** (from (F2) at `u = 0`). -/
theorem norm_D_le' (hF2 : R.HF2 {R.η₀}) (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n in atTop, ∀ a, ‖R.D n a‖ ≤ ε := by
  filter_upwards [hF2 0 ε hε] with n hn a
  exact hn 0 (by simp) R.η₀ rfl a

/-- `‖Dₙₐ‖ → 0` for every `a`. -/
theorem tendsto_norm_D (hF2 : R.HF2 {R.η₀}) (a : Fin q) : Tendsto (fun n => ‖R.D n a‖) atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun b hb => Eventually.of_forall fun n => lt_of_lt_of_le hb (norm_nonneg _),
    fun b hb => ?_⟩
  filter_upwards [R.norm_D_le' hF2 (b / 2) (by linarith)] with n hn
  linarith [hn a]

/-- The (S2) rate `ρₙ(T) = ¼T⁴q³∑ₐ∫Mₐ⁴Π dν`. -/
noncomputable def rateS2 (T : ℝ) (n : ℕ) : ℝ :=
  T ^ 4 * (q : ℝ) ^ 3 / 4 * ∑ a, ∫ x, R.M n a x ^ 4 * chrW (R.φ n) x ∂R.ν n

/-- `ρₙ(T) → 0` by (F4). -/
theorem tendsto_rateS2 (hF4 : R.HF4) (T : ℝ) : Tendsto (R.rateS2 T) atTop (𝓝 0) := by
  unfold rateS2
  have := (tendsto_finsetSum Finset.univ fun a _ => hF4.2.2.1 a).const_mul (T ^ 4 * (q : ℝ) ^ 3 / 4)
  simpa using this

/-- **(S2)**: for all large `n` and `‖u‖ ≤ T`, `tr(Rₙ(u)²) ≤ ρₙ(T)`. -/
theorem S2 (hR : R.Reg) (T : ℝ) (hE : R.HE (fun _ => Metric.closedBall 0 T) {R.η₀}) :
    ∀ᶠ n in atTop, ∀ u : Fin q → ℝ, ‖u‖ ≤ T →
      (gRem R.E R.D n u * gRem R.E R.D n u).trace ≤ R.rateS2 T n := by
  filter_upwards [hE, hR.2.2] with n hE hn u hu
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, R.Ept n (t • u) R.η₀ := fun t ht => by
    refine hE _ ?_ R.η₀ rfl
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    nlinarith [ht.2, norm_nonneg u]
  choose Bm hBm using fun a => (hn a).1
  refine (R.trace_gRem_le n u hseg (hR.1 n u) (hR.2.1 n) Bm hBm fun a => (hn a).2.2).trans ?_
  have hs : 0 ≤ ∑ a, ∫ x, R.M n a x ^ 4 * chrW (R.φ n) x ∂R.ν n :=
    Finset.sum_nonneg fun a _ => integral_nonneg fun x => mul_nonneg (by positivity) (chrW_nonneg _ x)
  rw [rateS2]
  have : ‖u‖ ^ 4 ≤ T ^ 4 := pow_le_pow_left₀ (norm_nonneg u) hu 4
  have hq : (0 : ℝ) ≤ (q : ℝ) ^ 3 := by positivity
  gcongr

lemma E_symm (n : ℕ) (u : Fin q → ℝ) : (R.E n u)ᵀ = R.E n u := R.Eη_symm n u R.η₀

/-- **(H2)**: `tr(Rₙ(uₙ)²) → 0` for every bounded `uₙ`. -/
theorem H2 (hL : R.LocalM) (hR : R.Reg) (u : ℕ → Fin q → ℝ) (hu : ∃ T, ∀ n, ‖u n‖ ≤ T) :
    Tendsto (fun n => (gRem R.E R.D n (u n) * gRem R.E R.D n (u n)).trace) atTop (𝓝 0) := by
  obtain ⟨T, hT⟩ := hu
  refine squeeze_zero' (Eventually.of_forall fun n =>
    trace_gRem_mul_self_nonneg R.D_symm R.E_symm n (u n)) ?_ (R.tendsto_rateS2 hL.2.1 T)
  filter_upwards [R.S2 hR T (hL.2.2 T)] with n hn
  exact hn (u n) (hT n)

/-- **(H1)**: `‖Eₙ(uₙ)‖_op → 0` for every bounded `uₙ`. -/
theorem H1 (hL : R.LocalM) (hR : R.Reg) (u : ℕ → Fin q → ℝ) (hu : ∃ T, ∀ n, ‖u n‖ ≤ T) :
    Tendsto (fun n => ‖R.E n (u n)‖) atTop (𝓝 0) := by
  have h2 := R.H2 hL hR u hu
  obtain ⟨T, hT⟩ := hu
  have hD : Tendsto (fun n => ∑ a, ‖R.D n a‖) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ fun a _ => R.tendsto_norm_D hL.1 a
  have hb : Tendsto (fun n => T * ∑ a, ‖R.D n a‖ + √(gRem R.E R.D n (u n) * gRem R.E R.D n (u n)).trace)
      atTop (𝓝 0) := by
    simpa using (hD.const_mul T).add h2.sqrt
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) hb
  refine (norm_le_gLin_add_sqrt_trace_gRem R.D_symm R.E_symm n (u n)).trans (add_le_add_left ?_ _)
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_right ((norm_le_pi_norm (u n) a).trans (hT n))
    (norm_nonneg _)

/-- **`conditions_a_of_hyps`, `L²` form**: the local hypotheses (`LocalM`) and the regularity side conditions
(`Reg`) give exactly the hypotheses (H1), (H2), (H3), `‖Dₐ‖ → 0` of `likThm_a_of_gaussian` (same conclusion as
`FinRep.conditions_a_of_hyps`). -/
theorem conditions_a_of_hyps (hL : R.LocalM) (hR : R.Reg) :
    (∀ u : ℕ → Fin q → ℝ, (∃ T, ∀ n, ‖u n‖ ≤ T) → Tendsto (fun n => ‖R.E n (u n)‖) atTop (𝓝 0)) ∧
    (∀ u : ℕ → Fin q → ℝ, (∃ T, ∀ n, ‖u n‖ ≤ T) →
      Tendsto (fun n => (gRem R.E R.D n (u n) * gRem R.E R.D n (u n)).trace) atTop (𝓝 0)) ∧
    (∃ C, ∀ n a, (R.D n a * R.D n a).trace ≤ C) ∧
    (∀ a, Tendsto (fun n => ‖R.D n a‖) atTop (𝓝 0)) :=
  ⟨R.H1 hL hR, R.H2 hL hR, R.S1_trace hR hL.2.1 (hL.2.2 0), R.tendsto_norm_D hL.1⟩

end L2Rep

end MLEJets.Bridge
