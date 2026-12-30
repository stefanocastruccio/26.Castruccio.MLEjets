import MLEJets.DeriveScoreHSGen
import MLEJets.Bridge.L2ConditionsA
import GaussianLean.Matrices.L2CompressionWithin
import GaussianLean.Elementary.AEMeasDeriv
import GaussianLean.Lattice.FoldSumV

/-!
# The estimates (1)–(3) of the proof of (b) for the `L²(C_h)` representation

Mirror of `MLEJets.DeriveScoreHS.scoreSeqHyp_of_local` for the paper's representation `V ⊂ L²(νₙ)` (`L2Rep`): along a
bounded sequence `uₙ`, the matrices `Eₙ(uₙ) = ΠR_{uₙ}Π`, `Bₐ(uₙ) = Π(∂ₐR_{uₙ})Π`, `Ḃₐₖ(uₙ) = Π(∂ₖ∂ₐR_{uₙ})Π` and
`Dₐ = Bₐ(0)` satisfy `ScoreSeqHyp` under the local hypotheses `LocalM` and the side conditions `Reg`.

* `L2Rep.Bu`, `L2Rep.d2r`, `L2Rep.Bd`: the derivative compressions;
* `L2Rep.aesm_Dr`, `aesm_D2r`: measurability of `∂_ur`, `∂_u∂_ar` in the frequency, derived from that of `r`
  (difference quotients, `GaussianLean.aestronglyMeasurable_apply_of_hasFDerivAt`), so no new side condition;
* `L2Rep.abs_dr_sub_le`: `|∂ₐr_u - ∂ₐr_0| ≤ ‖u‖Mₐ∑_bM_b` (second-order (E) on the segment);
* `L2Rep.tendsto_hs2_Bu_sub_D`, `tendsto_hs2_Bd`, `tendsto_norm_Bu`: (2) and (3);
* `L2Rep.scoreSeqHyp`: **`ScoreSeqHyp`** along every bounded sequence.

All class 1 (no `sorry`, no `axiom`).
-/

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Set Matrix AsymptoticStats GaussianLean GaussianLean.L2Compression
open scoped Matrix.Norms.L2Operator

set_option linter.unusedSectionVars false

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {m : ℕ → ℕ} {X : Type*} [MeasurableSpace X]

/-- `g² ≤ T²q∑_b(Mₐ⁴ + M_b⁴)/2` from `|g| ≤ t·Mₐ∑_bM_b`, `0 ≤ t ≤ T`. -/
lemma sq_le_env_sum {g Ma t T : ℝ} {M : Fin q → ℝ} (hM : ∀ b, 0 ≤ M b) (hMa : 0 ≤ Ma) (ht : 0 ≤ t) (htT : t ≤ T)
    (hg : |g| ≤ t * (Ma * ∑ b, M b)) : g ^ 2 ≤ T ^ 2 * q * ∑ b, (Ma ^ 4 + M b ^ 4) / 2 := by
  have h0 : 0 ≤ t * (Ma * ∑ b, M b) := mul_nonneg ht (mul_nonneg hMa (Finset.sum_nonneg fun b _ => hM b))
  have h1 : g ^ 2 ≤ (t * (Ma * ∑ b, M b)) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hg 2
  have hs := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := M)
  simp only [Finset.card_univ, Fintype.card_fin] at hs
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have ht2 : t ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ ht htT 2
  calc g ^ 2 ≤ (t * (Ma * ∑ b, M b)) ^ 2 := h1
    _ = t ^ 2 * Ma ^ 2 * (∑ b, M b) ^ 2 := by ring
    _ ≤ T ^ 2 * Ma ^ 2 * (q * ∑ b, M b ^ 2) := by gcongr
    _ = T ^ 2 * q * ∑ b, Ma ^ 2 * M b ^ 2 := by rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]; ring_nf
    _ ≤ _ := by
        gcongr with b
        nlinarith [sq_nonneg (Ma ^ 2 - M b ^ 2)]

namespace L2Rep

variable (R : L2Rep q N m X)

/-- `Bₐ(u) = Π(∂_{u_a}R_{u,η₀})Π`. -/
noncomputable def Bu (n : ℕ) (a : Fin q) (u : Fin q → ℝ) : Matrix (Fin (m n)) (Fin (m n)) ℝ :=
  l2Mat (R.ν n) (R.φ n) (R.dr n a u R.η₀)

/-- `∂_{u_k}∂_{u_a}r_{u,η₀}`. -/
noncomputable def d2r (n : ℕ) (a k : Fin q) (u : Fin q → ℝ) : X → ℝ := fun x => R.D2r n a u R.η₀ x (Pi.single k 1)

/-- `Ḃₐₖ(u) = Π(∂_{u_k}∂_{u_a}R_{u,η₀})Π`. -/
noncomputable def Bd (n : ℕ) (a k : Fin q) (u : Fin q → ℝ) : Matrix (Fin (m n)) (Fin (m n)) ℝ :=
  l2Mat (R.ν n) (R.φ n) (R.d2r n a k u)

lemma Bu_zero (n : ℕ) (a : Fin q) : R.Bu n a 0 = R.D n a := rfl

lemma Bu_symm (n : ℕ) (a : Fin q) (u : Fin q → ℝ) : (R.Bu n a u)ᵀ = R.Bu n a u := l2Mat_transpose _ _

lemma Bd_symm (n : ℕ) (a k : Fin q) (u : Fin q → ℝ) : (R.Bd n a k u)ᵀ = R.Bd n a k u := l2Mat_transpose _ _

/-! ### Measurability of the derivative symbols -/

variable {R}

lemma aesm_Dr_apply {n : ℕ} (hrm : ∀ v, AEStronglyMeasurable (R.r n v R.η₀) (R.ν n)) {u : Fin q → ℝ}
    (hE : R.Ept n u R.η₀) (w : Fin q → ℝ) : AEStronglyMeasurable (fun x => R.Dr n u R.η₀ x w) (R.ν n) :=
  aestronglyMeasurable_apply_of_hasFDerivAt (g := fun v x => R.r n v R.η₀ x) (fun x => (hE x).1)
    (Eventually.of_forall hrm) w

lemma aesm_Dr {n : ℕ} (hrm : ∀ v, AEStronglyMeasurable (R.r n v R.η₀) (R.ν n)) {u : Fin q → ℝ}
    (hE : R.Ept n u R.η₀) : AEStronglyMeasurable (R.Dr n u R.η₀) (R.ν n) :=
  aestronglyMeasurable_clm_of_apply (R.aesm_Dr_apply hrm hE)

lemma aesm_dr {n : ℕ} (hrm : ∀ v, AEStronglyMeasurable (R.r n v R.η₀) (R.ν n)) {u : Fin q → ℝ}
    (hE : R.Ept n u R.η₀) (a : Fin q) : AEStronglyMeasurable (R.dr n a u R.η₀) (R.ν n) :=
  R.aesm_Dr_apply hrm hE _

lemma aesm_D2r_apply {n : ℕ} (hrm : ∀ v, AEStronglyMeasurable (R.r n v R.η₀) (R.ν n)) {u : Fin q → ℝ}
    {s : Set (Fin q → ℝ)} (hs : s ∈ 𝓝 u) (hE : ∀ v ∈ s, R.Ept n v R.η₀) (a : Fin q) (w : Fin q → ℝ) :
    AEStronglyMeasurable (fun x => R.D2r n a u R.η₀ x w) (R.ν n) :=
  aestronglyMeasurable_apply_of_hasFDerivAt (g := fun v x => R.Dr n v R.η₀ x (Pi.single a 1))
    (fun x => (hE u (mem_of_mem_nhds hs) x).2.1 a)
    (Filter.mem_of_superset hs fun v hv => R.aesm_Dr_apply hrm (hE v hv) _) w

lemma aesm_D2r {n : ℕ} (hrm : ∀ v, AEStronglyMeasurable (R.r n v R.η₀) (R.ν n)) {u : Fin q → ℝ}
    {s : Set (Fin q → ℝ)} (hs : s ∈ 𝓝 u) (hE : ∀ v ∈ s, R.Ept n v R.η₀) (a : Fin q) :
    AEStronglyMeasurable (R.D2r n a u R.η₀) (R.ν n) :=
  aestronglyMeasurable_clm_of_apply (R.aesm_D2r_apply hrm hs hE a)

/-! ### Pointwise symbol bounds -/

variable (R)

/-- **Symbol bound of the first derivative along a segment**: (E) at `(tu,η₀)`, `t ∈ [0,1]`, gives
`|∂ₐr_u - ∂ₐr_0| ≤ ‖u‖Mₐ∑_bM_b` at every frequency. -/
theorem abs_dr_sub_le (n : ℕ) (u : Fin q → ℝ) (hE : ∀ t ∈ Icc (0 : ℝ) 1, R.Ept n (t • u) R.η₀)
    (a : Fin q) (x : X) :
    |R.dr n a u R.η₀ x - R.dr n a 0 R.η₀ x| ≤ ‖u‖ * (R.M n a x * ∑ b, R.M n b x) := by
  set ψ : ℝ → ℝ := fun t => R.Dr n (t • u) R.η₀ x (Pi.single a 1)
  have hl : ∀ t : ℝ, HasDerivAt (fun t : ℝ => t • u) u t := fun t => by
    simpa using (hasDerivAt_id t).smul_const u
  have hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt ψ (R.D2r n a (t • u) R.η₀ x u) (Icc 0 1) t := fun t ht => by
    have h := ((hE t ht x).2.1 a).comp_hasDerivAt t (hl t)
    exact (h : HasDerivAt ψ _ t).hasDerivWithinAt
  have hb : ∀ t ∈ Ico (0 : ℝ) 1, ‖R.D2r n a (t • u) R.η₀ x u‖ ≤ ‖u‖ * (R.M n a x * ∑ b, R.M n b x) := by
    intro t ht
    have hB := (hE t (Ico_subset_Icc_self ht) x).2.2.2
    rw [Real.norm_eq_abs, clm_apply_eq_sum, Finset.mul_sum, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
    rw [abs_mul]
    exact mul_le_mul (norm_le_pi_norm u b) (hB a b) (abs_nonneg _) (norm_nonneg _)
  have := norm_image_sub_le_of_norm_deriv_le_segment' hd hb 1 (right_mem_Icc.2 zero_le_one)
  simpa [ψ, L2Rep.dr, Real.norm_eq_abs] using this

/-- `(E)` on `closedBall 0 (T+1)` gives `(E)` on the segment `[0,u]` and on a neighbourhood of `u`, `‖u‖ ≤ T`. -/
lemma ept_seg {n : ℕ} {T : ℝ} (hE : ∀ v ∈ Metric.closedBall (0 : Fin q → ℝ) (T + 1), ∀ η ∈ ({R.η₀} : Set N),
    R.Ept n v η) {u : Fin q → ℝ} (hu : ‖u‖ ≤ T) :
    (∀ t ∈ Icc (0 : ℝ) 1, R.Ept n (t • u) R.η₀) ∧ ∀ v ∈ Metric.ball u 1, R.Ept n v R.η₀ := by
  have hT : 0 ≤ T := (norm_nonneg _).trans hu
  refine ⟨fun t ht => hE _ ?_ R.η₀ rfl, fun v hv => hE v ?_ R.η₀ rfl⟩
  · rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    nlinarith [ht.2, norm_nonneg u]
  · rw [mem_closedBall_zero_iff]
    have := norm_le_of_mem_closedBall (Metric.ball_subset_closedBall hv)
    linarith

/-! ### The estimates (2), (3) -/

/-- The integrated envelope bound `∫(Mₐ⁴ + M_b⁴)/2·Π → 0` (F4). -/
lemma tendsto_int_M4 (h4 : R.HF4) (a b : Fin q) :
    Tendsto (fun n => (∫ x, R.M n a x ^ 4 * chrW (R.φ n) x ∂R.ν n) / 2 +
      (∫ x, R.M n b x ^ 4 * chrW (R.φ n) x ∂R.ν n) / 2) atTop (𝓝 0) := by
  simpa using ((h4.2.2.1 a).div_const 2).add ((h4.2.2.1 b).div_const 2)

/-- `∫ (Mₐ⁴+M_b⁴)/2·Π = ∫Mₐ⁴Π/2 + ∫M_b⁴Π/2` for integrable `Mₐ⁴Π`, `M_b⁴Π`. -/
lemma int_M4_eq {n : ℕ} {a b : Fin q} (ha : Integrable (fun x => R.M n a x ^ 4 * chrW (R.φ n) x) (R.ν n))
    (hb : Integrable (fun x => R.M n b x ^ 4 * chrW (R.φ n) x) (R.ν n)) :
    ∫ x, (R.M n a x ^ 4 + R.M n b x ^ 4) / 2 * chrW (R.φ n) x ∂R.ν n =
      (∫ x, R.M n a x ^ 4 * chrW (R.φ n) x ∂R.ν n) / 2 + (∫ x, R.M n b x ^ 4 * chrW (R.φ n) x ∂R.ν n) / 2 := by
  rw [← integral_div, ← integral_div, ← integral_add (ha.div_const 2) (hb.div_const 2)]
  congr 1; ext x; ring

/-- **(2)**: `‖Bₐ(uₙ) - Dₐ‖²_HS → 0` for bounded `uₙ`. -/
theorem tendsto_hs2_Bu_sub_D (hL : R.LocalM) (hR : R.Reg) (u : ℕ → Fin q → ℝ) {T : ℝ} (hu : ∀ n, ‖u n‖ ≤ T)
    (a : Fin q) : Tendsto (fun n => hs2 (R.Bu n a (u n) - R.D n a)) atTop (𝓝 0) := by
  have hT : 0 ≤ T := (norm_nonneg _).trans (hu 0)
  have h4 := hL.2.1
  have hb : Tendsto (fun n => T ^ 2 * q * ∑ b, ((∫ x, R.M n a x ^ 4 * chrW (R.φ n) x ∂R.ν n) / 2 +
      (∫ x, R.M n b x ^ 4 * chrW (R.φ n) x ∂R.ν n) / 2)) atTop (𝓝 0) := by
    simpa using (tendsto_finsetSum Finset.univ fun b _ => R.tendsto_int_M4 h4 a b).const_mul (T ^ 2 * q)
  refine squeeze_zero' (Eventually.of_forall fun n => hs2_nonneg _) ?_ hb
  filter_upwards [hR.2.2, hL.2.2 (T + 1)] with n hn hEn
  obtain ⟨hseg, hnb⟩ := R.ept_seg hEn (hu n)
  have hE0 : R.Ept n 0 R.η₀ := by simpa using hseg 0 ⟨le_rfl, zero_le_one⟩
  have hEu : R.Ept n (u n) R.η₀ := by simpa using hseg 1 ⟨zero_le_one, le_rfl⟩
  obtain ⟨⟨B, hB⟩, -, -⟩ := hn a
  have hM0 : ∀ b x, 0 ≤ R.M n b x := fun b x => h4.1 n b x
  have hbd : ∀ v, R.Ept n v R.η₀ → BddSymb (R.ν n) (R.dr n a v R.η₀) B := fun v hv =>
    ⟨R.aesm_dr (hR.1 n) hv a, ae_of_all _ fun x => ((hv x).2.2.1 a).trans (hB x)⟩
  have e : R.Bu n a (u n) - R.D n a = l2Mat (R.ν n) (R.φ n)
      (fun x => R.dr n a (u n) R.η₀ x - R.dr n a 0 R.η₀ x) :=
    (l2Mat_sub (R.ortho n) (hbd _ hEu) (hbd _ hE0)).symm
  have hgB : BddSymb (R.ν n) (fun x => R.dr n a (u n) R.η₀ x - R.dr n a 0 R.η₀ x) (B + B) :=
    ⟨(hbd _ hEu).meas.sub (hbd _ hE0).meas, ae_of_all _ fun x => (abs_sub _ _).trans
      (add_le_add (((hEu x).2.2.1 a).trans (hB x)) (((hE0 x).2.2.1 a).trans (hB x)))⟩
  rw [e, hs2_of_symm (l2Mat_transpose _ _)]
  refine (trace_sq_l2Mat_le (R.ortho n) hgB).trans ?_
  have hint : ∀ b, Integrable (fun x => (R.M n a x ^ 4 + R.M n b x ^ 4) / 2 * chrW (R.φ n) x) (R.ν n) := fun b => by
    have := ((hn a).2.2.add (hn b).2.2).div_const 2
    exact this.congr (ae_of_all _ fun x => by simp only [Pi.add_apply]; ring)
  calc ∫ x, (R.dr n a (u n) R.η₀ x - R.dr n a 0 R.η₀ x) ^ 2 * chrW (R.φ n) x ∂R.ν n
      ≤ ∫ x, T ^ 2 * q * ∑ b, (R.M n a x ^ 4 + R.M n b x ^ 4) / 2 * chrW (R.φ n) x ∂R.ν n := by
        refine integral_mono_of_nonneg (ae_of_all _ fun x => mul_nonneg (sq_nonneg _) (chrW_nonneg _ x))
          ((integrable_finsetSum _ fun b _ => hint b).const_mul _) (ae_of_all _ fun x => ?_)
        have h1 := sq_le_env_sum (fun b => hM0 b x) (hM0 a x) (norm_nonneg _) (hu n)
          (R.abs_dr_sub_le n (u n) hseg a x)
        have h2 := mul_le_mul_of_nonneg_right h1 (chrW_nonneg (R.φ n) x)
        refine h2.trans (le_of_eq ?_)
        simp only [Finset.sum_mul, mul_assoc]
    _ = T ^ 2 * q * ∑ b, ((∫ x, R.M n a x ^ 4 * chrW (R.φ n) x ∂R.ν n) / 2 +
          (∫ x, R.M n b x ^ 4 * chrW (R.φ n) x ∂R.ν n) / 2) := by
        rw [integral_const_mul, integral_finsetSum _ fun b _ => hint b]
        congr 1
        exact Finset.sum_congr rfl fun b _ => R.int_M4_eq (hn a).2.2 (hn b).2.2

/-- **(3)**: `‖Ḃₐₖ(uₙ)‖²_HS → 0` for bounded `uₙ`. -/
theorem tendsto_hs2_Bd (hL : R.LocalM) (hR : R.Reg) (u : ℕ → Fin q → ℝ) {T : ℝ} (hu : ∀ n, ‖u n‖ ≤ T)
    (a k : Fin q) : Tendsto (fun n => hs2 (R.Bd n a k (u n))) atTop (𝓝 0) := by
  have h4 := hL.2.1
  refine squeeze_zero' (Eventually.of_forall fun n => hs2_nonneg _) ?_ (R.tendsto_int_M4 h4 a k)
  filter_upwards [hR.2.2, hL.2.2 (T + 1)] with n hn hEn
  obtain ⟨-, hnb⟩ := R.ept_seg hEn (hu n)
  have hEu : R.Ept n (u n) R.η₀ := hnb _ (Metric.mem_ball_self one_pos)
  obtain ⟨⟨Ba, hBa⟩, -, -⟩ := hn a
  obtain ⟨⟨Bk, hBk⟩, -, -⟩ := hn k
  have hM0 : ∀ b x, 0 ≤ R.M n b x := fun b x => h4.1 n b x
  have hBd : BddSymb (R.ν n) (R.d2r n a k (u n)) (Ba * Bk) :=
    ⟨R.aesm_D2r_apply (hR.1 n) (Metric.ball_mem_nhds _ one_pos) hnb a _, ae_of_all _ fun x =>
      ((hEu x).2.2.2 a k).trans (mul_le_mul (hBa x) (hBk x) (hM0 k x) ((hM0 a x).trans (hBa x)))⟩
  rw [Bd, hs2_of_symm (l2Mat_transpose _ _)]
  refine (trace_sq_l2Mat_le (R.ortho n) hBd).trans ?_
  rw [← R.int_M4_eq (hn a).2.2 (hn k).2.2]
  have hint : Integrable (fun x => (R.M n a x ^ 4 + R.M n k x ^ 4) / 2 * chrW (R.φ n) x) (R.ν n) := by
    have := ((hn a).2.2.add (hn k).2.2).div_const 2
    exact this.congr (ae_of_all _ fun x => by simp only [Pi.add_apply]; ring)
  refine integral_mono_of_nonneg (ae_of_all _ fun x => mul_nonneg (sq_nonneg _) (chrW_nonneg _ x)) hint
    (ae_of_all _ fun x => mul_le_mul_of_nonneg_right ?_ (chrW_nonneg _ x))
  have hb := (hEu x).2.2.2 a k
  have h1 : R.d2r n a k (u n) x ^ 2 ≤ (R.M n a x * R.M n k x) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hb 2
  nlinarith [sq_nonneg (R.M n a x ^ 2 - R.M n k x ^ 2)]

/-- **(2), operator part**: `‖Bₐ(uₙ)‖ → 0` for bounded `uₙ` (F2). -/
theorem tendsto_norm_Bu (hL : R.LocalM) (u : ℕ → Fin q → ℝ) {T : ℝ} (hu : ∀ n, ‖u n‖ ≤ T) (a : Fin q) :
    Tendsto (fun n => ‖R.Bu n a (u n)‖) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (hL.1 T (ε / 2) (by linarith))
  refine ⟨N₀, fun n hn => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  exact lt_of_le_of_lt (hN₀ n hn (u n) (hu n) R.η₀ rfl a) (by linarith)

/-- **The estimates' hypotheses `ScoreSeqHyp` for the `L²` representation** along every bounded sequence. -/
theorem scoreSeqHyp (hL : R.LocalM) (hR : R.Reg) (u : ℕ → Fin q → ℝ) {T : ℝ} (hu : ∀ n, ‖u n‖ ≤ T) :
    MLEJets.DeriveScoreHS.ScoreSeqHyp (fun n => R.E n (u n)) (fun n a => R.Bu n a (u n)) R.D
      (fun n a k => R.Bd n a k (u n)) u := by
  refine ⟨fun n => R.E_symm n (u n), R.H1 hL hR u ⟨T, hu⟩, ?_, ⟨T, hu⟩, ?_,
    fun a => R.tendsto_hs2_Bu_sub_D hL hR u hu a, fun a => R.tendsto_norm_Bu hL u hu a,
    fun a k => R.tendsto_hs2_Bd hL hR u hu a k⟩
  · refine (R.H2 hL hR u ⟨T, hu⟩).congr fun n => ?_
    have hs : (gRem R.E R.D n (u n))ᵀ = gRem R.E R.D n (u n) := by
      rw [gRem, Matrix.transpose_sub, R.E_symm, gLin_transpose R.D_symm]
    rw [← hs2_of_symm hs]; rfl
  · obtain ⟨C, hC⟩ := R.trace_D_sq_le_C hR hL.2.1 (hL.2.2 0)
    exact ⟨C, hC.mono fun n hn a => by rw [hs2_of_symm (R.D_symm n a)]; exact hn a⟩

end L2Rep

end MLEJets.Bridge
