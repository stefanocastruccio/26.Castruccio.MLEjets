import MLEJets.Bridge.ConditionsA

/-!
# `lem:lk-bounds`(i), complete (finite form)

`supp/tool_lik.tex`, Lemma `lem:lk-bounds`(i): under the local hypotheses, for `|u| ≤ T`,
`R_u = ∑ₐ uₐ∂_{u_a}R_{0,η₀} + ϱ_u` with `‖ϱ_u‖²_μ ≤ ¼q|u|⁴∑ₐ∫Mₐ⁴dμ → 0`, and `σ(R_u) → 0` uniformly.
Previously only the pointwise bound `|ϱ_u| ≤ ½(∑|uₐ|Mₐ)²` (`FinRep.lk_bounds_i_symbol`) and the compressed trace bound
(`FinRep.trace_gRem_le`, sup norm on `u`, constant `q³`) were formalized. Here, in the finite representation
`FinRep` (`MLEJets.Bridge.ConditionsA`):

* `FinRep.lk_bounds_i_mu`: `‖ϱ_u‖²_μ = ∑ⱼ ϱ_u(j)²μⱼ ≤ ¼q|u|⁴∑ₐ∑ⱼMₐⱼ⁴μⱼ` with the Euclidean `|u|² = ∑uₐ²` (the paper's
  constant), and `FinRep.lk_bounds_i_mu_tendsto` (`→ 0` uniformly on `|u|² ≤ T²`, by (F4));
* `sig_le_of_bound`, `bound_of_sig`: `σ(G) = ‖diag(g)Φ‖_op` in terms of `|diag(g)Φx| ≤ B|x|`;
* `sig_lincomb_le`: `σ` is a seminorm, `σ(∑ cₐgₐ) ≤ ∑|cₐ|σ(gₐ)`;
* `FinRep.sig_r_le`: `σ(R_u) ≤ ∑ₐ|uₐ| sup_{t∈[0,1]} σ(∂_{u_a}R_{tu})` (mean value inequality for
  `t ↦ diag(r_{tu})Φx`, the paper's `σ(∫₀¹G_t dt) ≤ ∫₀¹σ(G_t)dt`);
* `FinRep.lk_bounds_i_sig`: `σ(R_u) → 0` uniformly on `‖u‖ ≤ T`, from (F2) and (E).

Class 1 (no `sorry`, no `axiom`).
-/

namespace MLEJets.Bridge

open Filter Topology Set Matrix
open scoped Matrix.Norms.L2Operator

set_option linter.unusedSectionVars false

section Sig

variable {K k : ℕ} (Φ : Matrix (Fin K) (Fin k) ℝ)

/-- `σ(G) ≤ B` from `|diag(g)Φx| ≤ B|x|` for every `x`. -/
lemma sig_le_of_bound (g : Fin K → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ x : Fin k → ℝ, ‖WithLp.toLp 2 ((diagonal g * Φ) *ᵥ x)‖ ≤ B * ‖WithLp.toLp 2 x‖) : sig Φ g ≤ B := by
  rw [sig, l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hB fun v => ?_
  have hv := h (WithLp.ofLp v)
  rw [WithLp.toLp_ofLp] at hv
  exact le_of_eq_of_le rfl hv

/-- `|diag(g)Φx| ≤ σ(G)|x|`. -/
lemma bound_of_sig (g : Fin K → ℝ) (x : Fin k → ℝ) :
    ‖WithLp.toLp 2 ((diagonal g * Φ) *ᵥ x)‖ ≤ sig Φ g * ‖WithLp.toLp 2 x‖ :=
  l2_opNorm_mulVec _ x

/-- `σ` is a seminorm in the symbol: `σ(∑ₐ cₐgₐ) ≤ ∑ₐ|cₐ|σ(gₐ)`. -/
lemma sig_lincomb_le {q : ℕ} (c : Fin q → ℝ) (g : Fin q → Fin K → ℝ) :
    sig Φ (fun j => ∑ a, c a * g a j) ≤ ∑ a, |c a| * sig Φ (g a) := by
  have hd : diagonal (fun j => ∑ a, c a * g a j) * Φ = ∑ a, c a • (diagonal (g a) * Φ) := by
    have : diagonal (fun j => ∑ a, c a * g a j) = ∑ a, c a • diagonal (g a) := by
      ext i j; simp [diagonal_apply]
    rw [this, Matrix.sum_mul]; simp [Matrix.smul_mul]
  rw [sig, hd]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [norm_smul, Real.norm_eq_abs, sig]

end Sig

namespace FinRep

variable {q : ℕ} {N : Type*} {m : ℕ → ℕ} (R : FinRep q N m)

/-- **`lem:lk-bounds`(i), the `μ`-norm of the remainder** (class 1): if (E) holds on the segment `[0,u]` at `η₀` and
`μ ≥ 0`, then `‖ϱ_u‖²_μ = ∑ⱼ ϱ_u(j)²μⱼ ≤ ¼q|u|⁴∑ₐ∑ⱼMₐⱼ⁴μⱼ`, `|u|² = ∑ₐuₐ²` (Euclidean, the paper's constant). -/
theorem lk_bounds_i_mu (n : ℕ) (u : Fin q → ℝ) (hE : ∀ t ∈ Icc (0 : ℝ) 1, R.Ept n (t • u) R.η₀)
    (hμ : ∀ j, 0 ≤ R.μ n j) (hM : ∀ a j, 0 ≤ R.M n a j) :
    ∑ j, (R.r n u R.η₀ j - ∑ a, u a * R.dr n a 0 R.η₀ j) ^ 2 * R.μ n j ≤
      (1 / 4) * q * (∑ a, u a ^ 2) ^ 2 * ∑ a, ∑ j, R.M n a j ^ 4 * R.μ n j := by
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have h1 := R.lk_bounds_i_symbol n u hE j
  set U2 := ∑ a, u a ^ 2
  set S2 := ∑ a, R.M n a j ^ 2
  -- Cauchy–Schwarz: `(∑|uₐ|Mₐ)² ≤ |u|² ∑Mₐ²`, and `(∑Mₐ²)² ≤ q∑Mₐ⁴`
  have hcs : (∑ a, |u a| * R.M n a j) ^ 2 ≤ U2 * S2 := by
    have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun a => |u a|) (fun a => R.M n a j)
    simpa [U2, S2, sq_abs] using this
  have hq : S2 ^ 2 ≤ q * ∑ a, R.M n a j ^ 4 := by
    have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ => (1 : ℝ)) (fun a => R.M n a j ^ 2)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one] at this
    calc S2 ^ 2 = (∑ a, R.M n a j ^ 2) ^ 2 := rfl
      _ ≤ q * ∑ a, (R.M n a j ^ 2) ^ 2 := this
      _ = q * ∑ a, R.M n a j ^ 4 := by congr 1; refine Finset.sum_congr rfl fun a _ => ?_; ring
  have hU0 : 0 ≤ U2 := Finset.sum_nonneg fun a _ => sq_nonneg _
  have hS0 : 0 ≤ S2 := Finset.sum_nonneg fun a _ => sq_nonneg _
  have h0 : 0 ≤ (∑ a, |u a| * R.M n a j) ^ 2 := sq_nonneg _
  have hϱ : (R.r n u R.η₀ j - ∑ a, u a * R.dr n a 0 R.η₀ j) ^ 2 ≤ (1 / 4) * q * U2 ^ 2 * ∑ a, R.M n a j ^ 4 := by
    have ha : |R.r n u R.η₀ j - ∑ a, u a * R.dr n a 0 R.η₀ j| ≤ U2 * S2 / 2 := h1.trans (by linarith)
    have hsq := pow_le_pow_left₀ (abs_nonneg _) ha 2
    rw [sq_abs] at hsq
    calc _ ≤ (U2 * S2 / 2) ^ 2 := hsq
      _ = (1 / 4) * U2 ^ 2 * S2 ^ 2 := by ring
      _ ≤ (1 / 4) * U2 ^ 2 * (q * ∑ a, R.M n a j ^ 4) := by gcongr
      _ = _ := by ring
  calc _ ≤ ((1 / 4) * q * U2 ^ 2 * ∑ a, R.M n a j ^ 4) * R.μ n j := mul_le_mul_of_nonneg_right hϱ (hμ j)
    _ = _ := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun a _ => by ring

/-- **`lem:lk-bounds`(i): `‖ϱ_u‖²_μ → 0` uniformly on `|u| ≤ T`** (class 1), under (F3) (which gives `μ ≥ 0`), (F4)
and (E) on the balls `{‖u‖ ≤ T}` at `η₀`. -/
theorem lk_bounds_i_mu_tendsto (hF3 : R.HF3) (hF4 : R.HF4) (T : ℝ) (hT : 0 ≤ T)
    (hE : R.HE (fun _ => Metric.closedBall 0 T) {R.η₀}) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ u : Fin q → ℝ, ∑ a, u a ^ 2 ≤ T ^ 2 →
      ∑ j, (R.r n u R.η₀ j - ∑ a, u a * R.dr n a 0 R.η₀ j) ^ 2 * R.μ n j ≤ ε := by
  have hlim : Tendsto (fun n => (1 / 4) * q * (T ^ 2) ^ 2 * ∑ a, ∑ j, R.M n a j ^ 4 * R.μ n j) atTop (𝓝 0) := by
    simpa using (tendsto_finsetSum Finset.univ fun a _ => hF4.2.2.1 a).const_mul ((1 / 4) * q * (T ^ 2) ^ 2)
  filter_upwards [hF3, hE, hlim.eventually (ge_mem_nhds hε)] with n h3 hEn hl u hu
  have hμ : ∀ j, 0 ≤ R.μ n j := fun j => (specW_nonneg _ j).trans (R.specW_le_μ_of_F3 (fun g => (h3 g).1) j)
  have hnorm : ‖u‖ ≤ T := by
    refine (pi_norm_le_iff_of_nonneg hT).2 fun a => ?_
    have : u a ^ 2 ≤ T ^ 2 :=
      (Finset.single_le_sum (f := fun b => u b ^ 2) (fun b _ => sq_nonneg _) (Finset.mem_univ a)).trans hu
    rw [Real.norm_eq_abs]; exact abs_le_of_sq_le_sq' this hT |>.2 |> fun h => abs_le.2 ⟨by
      nlinarith [abs_le_of_sq_le_sq' this hT], h⟩
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, R.Ept n (t • u) R.η₀ := fun t ht => hEn _ (by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    nlinarith [ht.2, norm_nonneg u]) R.η₀ rfl
  have hM : ∀ a j, 0 ≤ R.M n a j := hF4.1 n
  refine (R.lk_bounds_i_mu n u hseg hμ hM).trans (le_trans ?_ hl)
  have hU0 : 0 ≤ ∑ a, u a ^ 2 := Finset.sum_nonneg fun a _ => sq_nonneg _
  have hS : 0 ≤ ∑ a, ∑ j, R.M n a j ^ 4 * R.μ n j :=
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun j _ => mul_nonneg (by positivity) (hμ j)
  have : (∑ a, u a ^ 2) ^ 2 ≤ (T ^ 2) ^ 2 := pow_le_pow_left₀ hU0 hu 2
  gcongr

/-- **Mean value inequality for `σ(R_u)`** (class 1): if (E) holds on the segment `[0,u]` at `η₀` and
`σ(∂_{u_a}R_{tu}) ≤ B` for `t ∈ [0,1]` and every `a`, then `σ(R_u) ≤ B∑ₐ|uₐ|`. -/
theorem sig_r_le (n : ℕ) (u : Fin q → ℝ) (hE : ∀ t ∈ Icc (0 : ℝ) 1, R.Ept n (t • u) R.η₀) {B : ℝ} (hB : 0 ≤ B)
    (hσ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ a, sig (R.Φ n) (R.dr n a (t • u) R.η₀) ≤ B) :
    sig (R.Φ n) (R.r n u R.η₀) ≤ B * ∑ a, |u a| := by
  have hB' : 0 ≤ B * ∑ a, |u a| := mul_nonneg hB (Finset.sum_nonneg fun a _ => abs_nonneg _)
  refine sig_le_of_bound _ _ hB' fun x => ?_
  set y := R.Φ n *ᵥ x
  -- `G t = diag(r_{tu}) y` and its derivative `diag(∂_t r_{tu}) y`
  set G : ℝ → EuclideanSpace ℝ (Fin (R.K n)) := fun t => WithLp.toLp 2 (fun j => R.r n (t • u) R.η₀ j * y j)
  set G' : ℝ → EuclideanSpace ℝ (Fin (R.K n)) :=
    fun t => WithLp.toLp 2 (fun j => R.Dr n (t • u) R.η₀ j u * y j)
  have hG : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt G (G' t) (Icc 0 1) t := by
    intro t ht
    refine HasDerivAt.hasDerivWithinAt ?_
    have hpi : HasDerivAt (fun s => (fun j => R.r n (s • u) R.η₀ j * y j : Fin (R.K n) → ℝ))
        (fun j => R.Dr n (t • u) R.η₀ j u * y j) t := by
      rw [hasDerivAt_pi]
      intro j
      have hsm : HasDerivAt (fun s : ℝ => s • u) u t := by simpa using (hasDerivAt_id t).smul_const u
      have := ((hE t ht j).1.comp_hasDerivAt t hsm).mul_const (y j)
      simpa using this
    exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (R.K n) => ℝ)).symm.hasFDerivAt.comp_hasDerivAt t hpi
  have hG'b : ∀ t ∈ Ico (0 : ℝ) 1, ‖G' t‖ ≤ B * (∑ a, |u a|) * ‖WithLp.toLp 2 x‖ := by
    intro t ht
    have ht' : t ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self ht
    have e : G' t = WithLp.toLp 2 ((diagonal (fun j => ∑ a, u a * R.dr n a (t • u) R.η₀ j) * R.Φ n) *ᵥ x) := by
      simp only [G', ← mulVec_mulVec, y]
      congr 1; funext j; rw [mulVec_diagonal, clm_apply_eq_sum]; rfl
    rw [e]
    refine (bound_of_sig _ _ x).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    refine (sig_lincomb_le _ u _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [mul_comm B]
    exact mul_le_mul_of_nonneg_left (hσ t ht' a) (abs_nonneg _)
  have hmvt := norm_image_sub_le_of_norm_deriv_le_segment_01' hG hG'b
  have hG0 : G 0 = 0 := by
    simp only [G, zero_smul, R.r_zero, zero_mul]; rfl
  have hG1 : G 1 = WithLp.toLp 2 ((diagonal (R.r n u R.η₀) * R.Φ n) *ᵥ x) := by
    simp only [G, one_smul, ← mulVec_mulVec, y]
    congr 1; funext j; rw [mulVec_diagonal]
  rw [hG0, sub_zero, hG1] at hmvt
  exact hmvt

/-- **`lem:lk-bounds`(i), `σ(R_u) → 0` uniformly** (class 1): under (F2) at `η₀` and (E) on the balls at `η₀`, for
every `T` and `ε > 0`, eventually `σ(R_u) ≤ ε` for all `‖u‖ ≤ T`. -/
theorem lk_bounds_i_sig (hF2 : R.HF2 {R.η₀}) (T : ℝ) (hT : 0 ≤ T)
    (hE : R.HE (fun _ => Metric.closedBall 0 T) {R.η₀}) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ u : Fin q → ℝ, ‖u‖ ≤ T → sig (R.Φ n) (R.r n u R.η₀) ≤ ε := by
  set B := ε / ((q : ℝ) * T + 1)
  have hB : 0 < B := by positivity
  filter_upwards [hF2 T B hB, hE] with n h2 hEn u hu
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, R.Ept n (t • u) R.η₀ := fun t ht => hEn _ (by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    nlinarith [ht.2, norm_nonneg u]) R.η₀ rfl
  have hσ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ a, sig (R.Φ n) (R.dr n a (t • u) R.η₀) ≤ B := fun t ht a =>
    h2 (t • u) (by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]; nlinarith [ht.2, norm_nonneg u])
      R.η₀ rfl a
  refine (R.sig_r_le n u hseg hB.le hσ).trans ?_
  have hsum : ∑ a, |u a| ≤ q * T := by
    calc ∑ a, |u a| ≤ ∑ _a : Fin q, T := Finset.sum_le_sum fun a _ => (norm_le_pi_norm u a).trans hu
      _ = q * T := by simp
  calc B * ∑ a, |u a| ≤ B * (q * T) := mul_le_mul_of_nonneg_left hsum hB.le
    _ ≤ B * (q * T + 1) := by nlinarith
    _ = ε := by
        have hpos : (0 : ℝ) < q * T + 1 := by positivity
        simp only [B]; field_simp

end FinRep

end MLEJets.Bridge
