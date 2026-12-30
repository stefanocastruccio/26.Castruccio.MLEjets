import MLEJets.Bridge.P1CorVerifyPeriodicPosDef
import GaussianLean.Lattice.TsumDerivSymb

/-!
# `Ĩ^per_h` is dominated by `∫_{C_{h,Λ}} m_a²` (the upper half of Assumption C for `Ĩ^per`)

Paper: `supp/part1.tex`, proof of `thm:gdperiodic`, "excluded frequencies" (l.480: `‖𝓑(ω)‖_op ≤ sup_q|s(ω_q)| ≤
C m̄_u(ω)` on `C_{h,Λ}`, "every alias of a point of the cell has at least its modulus") and the domination in
`prop:gdpattern` (l.513).

General (namespace `MLEJets.Periodic.PerPattern`):
* **`summable_als`**: `Σ_{q∈Λ^*} g(ω_q)` converges for `|g(ξ)| ≤ B(1+|ξ|)^{-s}`, `s > d`, any lattice `B`;
* `norm_le_als`: for `ω ∈ C_{h,Λ}`, `|ω| ≤ |ω_q|` for every alias (Euclidean norm).

Paper-specific (`P1ScoreFamily`, `f₀ = e^{ℓ(θ₀,η₀)}`, `∂_af₀ = s_af₀`, `m_a = w_{γ_a}`):
* `f0R_le`, `g0R_abs_le_cell`: `f₀ ≤ C₀(1+|ξ|)^{-s}`; `|∂_af₀(ω_q)| ≤ C_ℓm_a(ω)f₀(ω_q)` for `ω` in the cell;
* `integrableOn_cell_wN_sq`;
* **`Iper_abs_le_cell`**: `|Ĩ^per_{h,ab}| ≤ |D|pC_ℓ²/(4(2π)^d)∫_{C_{h,Λ}}(m_a² + m_b²)`;
* **`Iper_diag_le_cell`**: `Ĩ^per_{h,aa} ≤ |D|pC_ℓ²/(2(2π)^d)∫_{C_{h,Λ}}m_a²`, the converse of the Assumption-C hypothesis
  `c∫_{C_{h,Λ}}m_a² ≤ Ĩ^per_{h,aa}` of `cor_verify_b_info_per`; `Iper_diag_nonneg_cell`.

All for offsets distinct modulo `Λ` (`PerPattern.Distinct`), `h > 0`, `|D| ≥ 0`. No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.Periodic

open Real MeasureTheory Matrix Set GaussianLean

variable {d p : ℕ}

namespace PerPattern

variable (P : PerPattern d p)

/-- **Summability over the dual lattice** `Λ^* = B^{-⊤}ℤ^d` for `|g(ξ)| ≤ B(1+|ξ|)^{-s}`, `s > d`. -/
lemma summable_als {g : (Fin d → ℝ) → ℝ} {Bc s h : ℝ} (hh : 0 < h) (hs : (d : ℝ) < s)
    (hg : ∀ ξ, |g ξ| ≤ Bc * (1 + ‖ξ‖) ^ (-s)) (ω : Fin d → ℝ) :
    Summable fun k => g (P.als h ω k) := by
  set M : ℝ := ∑ i, ∑ l, |P.Bᵀ i l|
  set c : ℝ := 2 * π / h
  have hc : 0 < c := by positivity
  have hM : 0 ≤ M := by positivity
  set A : ℝ := 1 + M / c * (1 + ‖ω‖)
  have hMc : 0 ≤ M / c := by positivity
  have hA : 1 ≤ A := by
    have : 0 ≤ M / c * (1 + ‖ω‖) := by positivity
    linarith
  have hA0 : 0 < A := by linarith
  have hBc : 0 ≤ Bc := by
    have h0 := (abs_nonneg _).trans (hg 0)
    have hp : 0 < (1 + ‖(0 : Fin d → ℝ)‖) ^ (-s) := by positivity
    exact nonneg_of_mul_nonneg_left h0 hp
  have hk : ∀ k, ‖intVec k‖ ≤ M * ‖P.dual k‖ := by
    intro k
    rw [← P.BT_dual k]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    rw [Real.norm_eq_abs]
    refine (abs_mulVec_le _ _ i).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    exact Finset.single_le_sum (f := fun i => ∑ l, |P.Bᵀ i l|) (fun i _ => by positivity) (Finset.mem_univ i)
  have hle : ∀ k, 1 + ‖intVec k‖ ≤ A * (1 + ‖P.als h ω k‖) := by
    intro k
    have h1 : c * ‖P.dual k‖ ≤ ‖P.als h ω k‖ + ‖ω‖ := by
      have e : c • P.dual k = P.als h ω k - ω := by simp [als, c]
      calc c * ‖P.dual k‖ = ‖c • P.dual k‖ := by rw [norm_smul, Real.norm_of_nonneg hc.le]
        _ = ‖P.als h ω k - ω‖ := by rw [e]
        _ ≤ ‖P.als h ω k‖ + ‖ω‖ := norm_sub_le _ _
    have h2 : M * ‖P.dual k‖ ≤ M / c * (‖P.als h ω k‖ + ‖ω‖) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hc]
      nlinarith [norm_nonneg (P.dual k)]
    have hx := norm_nonneg (P.als h ω k)
    have hw := norm_nonneg ω
    have h3 := mul_nonneg hMc (mul_nonneg hw hx)
    have h4 : M / c * (1 + ‖ω‖) * (1 + ‖P.als h ω k‖) =
        M / c * (‖P.als h ω k‖ + ‖ω‖) + M / c * 1 + M / c * (‖ω‖ * ‖P.als h ω k‖) := by ring
    have h5 : 0 ≤ M / c * 1 := by positivity
    have := hk k
    simp only [A]
    nlinarith
  have hmaj : Summable fun k : Fin d → ℤ => Bc * A ^ s * (1 + ‖intVec k‖) ^ (-s) := by
    have := summable_fold_dom (B := Bc * A ^ s) (h := 2 * π) (by positivity) hs 0
    have e : (2 * π / (2 * π)) = 1 := div_self (by positivity)
    simpa [e] using this
  refine Summable.of_norm_bounded hmaj fun k => ?_
  rw [Real.norm_eq_abs]
  refine (hg _).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hBc
  have hx : 0 < 1 + ‖P.als h ω k‖ := by positivity
  have e : (1 + ‖P.als h ω k‖) ^ (-s) = A ^ s * (A * (1 + ‖P.als h ω k‖)) ^ (-s) := by
    rw [Real.mul_rpow hA0.le hx.le, ← mul_assoc, ← Real.rpow_add hA0, add_neg_cancel, Real.rpow_zero, one_mul]
  rw [e]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact Real.rpow_le_rpow_of_nonpos (by positivity) (hle k) (by linarith [show (0 : ℝ) ≤ d from by positivity])

/-- **Every alias of a point of the cell has at least its modulus**. -/
lemma norm_le_als {h : ℝ} {ω : Fin d → ℝ} (hω : ω ∈ P.cell h) (k : Fin d → ℤ) :
    ‖(WithLp.toLp 2 ω : EuclideanSpace ℝ (Fin d))‖ ≤ ‖(WithLp.toLp 2 (P.als h ω k) : EuclideanSpace ℝ (Fin d))‖ := by
  have := hω k
  rw [← norm_toLp_sq, ← norm_toLp_sq] at this
  exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) this

end PerPattern

end MLEJets.Periodic

namespace MLEJets.Bridge.P1ScoreFamily

open Real MeasureTheory Matrix Set GaussianLean MLEJets.Periodic

variable {d : ℕ} {q p : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] (P : P1ScoreFamily q N d)

local notation "E" => EuclideanSpace ℝ (Fin d)

lemma f0R_pos (v : Fin d → ℝ) : 0 < P.f0R v := Real.exp_pos _

/-- `f₀(ξ) ≤ C₀(1+|ξ|)^{-s}` in the sup norm of `ℝ^d`. -/
lemma f0R_le (v : Fin d → ℝ) : |P.f0R v| ≤ P.C0 * (1 + ‖v‖) ^ (-P.s) := by
  rw [abs_of_pos (P.f0R_pos v)]
  have hup : (1 + ‖(WithLp.toLp 2 v : E)‖) ^ (-P.s) ≤ (1 + ‖v‖) ^ (-P.s) := by
    have : ‖v‖ ≤ ‖(WithLp.toLp 2 v : E)‖ := by simpa using MLEJets.PcLower.norm_ofLp_le (WithLp.toLp 2 v : E)
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith)
      (by linarith [P.s_gt, (Nat.cast_nonneg d : (0 : ℝ) ≤ d)])
  exact (P.hi _).trans (mul_le_mul_of_nonneg_left hup P.C0_nonneg)

/-- `|∂_af₀(ξ)| ≤ C_ℓm_a(ξ)f₀(ξ)`. -/
lemma g0R_abs_le (a : Fin q) (v : Fin d → ℝ) :
    |P.g0R a v| ≤ P.Cℓ * wN (P.γ a) ‖(WithLp.toLp 2 v : E)‖ * P.f0R v := by
  rw [g0R, abs_mul, abs_of_pos (P.f0R_pos v)]
  exact mul_le_mul_of_nonneg_right (P.sc_abs_le a _) (P.f0R_pos v).le

lemma g0R_le (a : Fin q) (v : Fin d → ℝ) : |P.g0R a v| ≤ P.Cℓ * P.C0 * (1 + ‖v‖) ^ (-P.s) := by
  refine (P.g0R_abs_le a v).trans ?_
  have h1 := wN_le_one (P.γ_nonneg a) ‖(WithLp.toLp 2 v : E)‖
  have h2 := P.f0R_le v
  rw [abs_of_pos (P.f0R_pos v)] at h2
  have h3 : P.Cℓ * wN (P.γ a) ‖(WithLp.toLp 2 v : E)‖ ≤ P.Cℓ := mul_le_of_le_one_right P.Cℓ_nonneg h1
  calc P.Cℓ * wN (P.γ a) ‖(WithLp.toLp 2 v : E)‖ * P.f0R v ≤ P.Cℓ * P.f0R v :=
        mul_le_mul_of_nonneg_right h3 (P.f0R_pos v).le
    _ ≤ P.Cℓ * (P.C0 * (1 + ‖v‖) ^ (-P.s)) := mul_le_mul_of_nonneg_left h2 P.Cℓ_nonneg
    _ = _ := by ring

lemma wN_anti {γ t t' : ℝ} (hγ : 0 ≤ γ) (h0 : 0 ≤ t) (htt : t ≤ t') : wN γ t' ≤ wN γ t := by
  unfold wN
  rw [abs_of_nonneg h0, abs_of_nonneg (h0.trans htt)]
  exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)

/-- **On the cell, `|∂_af₀(ω_q)| ≤ C_ℓm_a(ω)f₀(ω_q)` for every alias** (`m_a` decreasing, `|ω_q| ≥ |ω|`). -/
lemma g0R_abs_le_cell (Pat : PerPattern d p) {h : ℝ} {ω : Fin d → ℝ} (hω : ω ∈ Pat.cell h) (a : Fin q)
    (k : Fin d → ℤ) :
    |P.g0R a (Pat.als h ω k)| ≤ P.Cℓ * wN (P.γ a) ‖(WithLp.toLp 2 ω : E)‖ * P.f0R (Pat.als h ω k) :=
  (P.g0R_abs_le a _).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (wN_anti (P.γ_nonneg a) (norm_nonneg _) (Pat.norm_le_als hω k)) P.Cℓ_nonneg) (P.f0R_pos _).le)

lemma continuous_wN_toLp (γ : ℝ) : Continuous fun v : Fin d → ℝ => wN γ ‖(WithLp.toLp 2 v : E)‖ := by
  unfold wN
  exact (continuous_const.add (PiLp.continuous_toLp 2 _).norm.abs).rpow_const fun v => Or.inl (ne_of_gt (by
    show (0 : ℝ) < 1 + |‖(WithLp.toLp 2 v : E)‖|
    have := abs_nonneg ‖(WithLp.toLp 2 v : E)‖
    linarith))

lemma integrableOn_cell_wN_sq (Pat : PerPattern d p) {h : ℝ} (hh : 0 < h) (C γ : ℝ) :
    IntegrableOn (fun v : Fin d → ℝ => (C * wN γ ‖(WithLp.toLp 2 v : E)‖) ^ 2) (Pat.cell h) :=
  ((continuous_const.mul (continuous_wN_toLp γ)).pow 2).continuousOn.integrableOn_compact
    (Metric.isCompact_of_isClosed_isBounded (Pat.cell_closed h) (Pat.cell_bounded hh))

/-- **The domination of `Ĩ^per_{h,ab}`** by `∫_{C_{h,Λ}}(m_a² + m_b²)`. -/
theorem Iper_abs_le_cell (Pat : PerPattern d p) (hD : Pat.Distinct) {vD h : ℝ} (hh : 0 < h) (hvD : 0 ≤ vD)
    (a b : Fin q) :
    |Pat.Iper vD h P.f0R P.g0R a b| ≤ vD / (2 * (2 * π) ^ d) * ∫ ω in Pat.cell h,
      p * ((P.Cℓ * wN (P.γ a) ‖(WithLp.toLp 2 ω : E)‖) ^ 2 + (P.Cℓ * wN (P.γ b) ‖(WithLp.toLp 2 ω : E)‖) ^ 2) / 2 :=
  Pat.Iper_abs_le' hD hh.ne' hvD (fun _ω => P.f0R_pos _ω) (fun ω _ => Pat.summable_als hh P.s_gt P.f0R_le ω)
    (fun c ω _ => Pat.summable_als hh P.s_gt (P.g0R_le c) ω) (fun ω hω k => P.g0R_abs_le_cell Pat hω a k)
    (fun ω hω k => P.g0R_abs_le_cell Pat hω b k)
    ((integrableOn_cell_wN_sq Pat hh _ _).add (integrableOn_cell_wN_sq Pat hh _ _))

/-- **The upper half of Assumption C for `Ĩ^per`**: `Ĩ^per_{h,aa} ≤ |D|pC_ℓ²/(2(2π)^d)∫_{C_{h,Λ}}m_a²`. -/
theorem Iper_diag_le_cell (Pat : PerPattern d p) (hD : Pat.Distinct) {vD h : ℝ} (hh : 0 < h) (hvD : 0 ≤ vD)
    (a : Fin q) :
    Pat.Iper vD h P.f0R P.g0R a a ≤ vD * p * P.Cℓ ^ 2 / (2 * (2 * π) ^ d) *
      ∫ v in Pat.cell h, wN (P.γ a) ‖(WithLp.toLp 2 v : E)‖ ^ 2 := by
  have := Pat.Iper_diag_le' hD hh.ne' hvD (fun _ω => P.f0R_pos _ω) (fun ω _ => Pat.summable_als hh P.s_gt P.f0R_le ω)
    (fun c ω _ => Pat.summable_als hh P.s_gt (P.g0R_le c) ω) (fun ω hω k => P.g0R_abs_le_cell Pat hω a k)
    (integrableOn_cell_wN_sq Pat hh _ _)
  have e : (∫ v in Pat.cell h, (P.Cℓ * wN (P.γ a) ‖(WithLp.toLp 2 v : E)‖) ^ 2) =
      P.Cℓ ^ 2 * ∫ v in Pat.cell h, wN (P.γ a) ‖(WithLp.toLp 2 v : E)‖ ^ 2 := by
    rw [← integral_const_mul]; congr 1; funext v; ring
  rw [e] at this
  calc _ ≤ _ := this
    _ = _ := by ring

lemma Iper_diag_nonneg_cell (Pat : PerPattern d p) (hD : Pat.Distinct) {vD h : ℝ} (hh : 0 < h) (hvD : 0 ≤ vD)
    (a : Fin q) : 0 ≤ Pat.Iper vD h P.f0R P.g0R a a :=
  Pat.Iper_diag_nonneg' hD hh.ne' hvD a (fun _ω => P.f0R_pos _ω)
    (fun ω _ => Pat.summable_als hh P.s_gt P.f0R_le ω)

/-- `m̄_v(ω) = Σ_a|v_a|m_a(ω)`. -/
def mbar (v : Fin q → ℝ) (ω : Fin d → ℝ) : ℝ := ∑ a, |v a| * wN (P.γ a) ‖(WithLp.toLp 2 ω : E)‖

/-- `s_vf₀ = Σ_av_a∂_af₀`. -/
def gv (v : Fin q → ℝ) (ξ : Fin d → ℝ) : ℝ := ∑ a, v a * P.g0R a ξ

lemma gv_le (v : Fin q → ℝ) (ξ : Fin d → ℝ) : |P.gv v ξ| ≤ (∑ a, |v a|) * (P.Cℓ * P.C0) * (1 + ‖ξ‖) ^ (-P.s) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (by simpa [mul_assoc] using P.g0R_le a ξ) (abs_nonneg _)

lemma gv_abs_le_cell (Pat : PerPattern d p) {h : ℝ} {ω : Fin d → ℝ} (hω : ω ∈ Pat.cell h) (v : Fin q → ℝ)
    (k : Fin d → ℤ) : |P.gv v (Pat.als h ω k)| ≤ P.Cℓ * P.mbar v ω * P.f0R (Pat.als h ω k) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [mbar, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [abs_mul]
  have := P.g0R_abs_le_cell Pat hω a k
  calc |v a| * |P.g0R a (Pat.als h ω k)| ≤ |v a| * (P.Cℓ * wN (P.γ a) ‖(WithLp.toLp 2 ω : E)‖ *
      P.f0R (Pat.als h ω k)) := mul_le_mul_of_nonneg_left this (abs_nonneg _)
    _ = _ := by ring

lemma continuous_mbar (v : Fin q → ℝ) : Continuous (P.mbar v) :=
  continuous_finsetSum _ fun a _ => continuous_const.mul (continuous_wN_toLp _)

/-- **The excluded-frequency bound** (`supp/part1.tex` l.480-483, first inequality): on any measurable part `S` of the
Voronoi cell, `∫_S tr{(G_h⁻¹M_h)²} ≤ p∫_S (C_ℓm̄_v)²`, `M_h = G_h[s_vf₀]`, `m̄_v = Σ_a|v_a|m_a`. -/
theorem excluded_freq (Pat : PerPattern d p) (hD : Pat.Distinct) {h : ℝ} (hh : 0 < h) (v : Fin q → ℝ)
    {S : Set (Fin d → ℝ)} (hS : S ⊆ Pat.cell h) (hSm : MeasurableSet S) :
    ∫ ω in S, ((Pat.G h P.f0R ω)⁻¹ * Pat.G h (P.gv v) ω * (Pat.G h P.f0R ω)⁻¹ * Pat.G h (P.gv v) ω).trace.re ≤
      p * ∫ ω in S, (P.Cℓ * P.mbar v ω) ^ 2 := by
  rw [← integral_const_mul]
  have hint : IntegrableOn (fun ω => (p : ℝ) * (P.Cℓ * P.mbar v ω) ^ 2) S :=
    ((continuous_const.mul ((continuous_const.mul (P.continuous_mbar v)).pow 2)).continuousOn.integrableOn_compact
      (Metric.isCompact_of_isClosed_isBounded (Pat.cell_closed h) (Pat.cell_bounded hh))).mono_set hS
  refine integral_mono_of_nonneg (ae_restrict_of_forall_mem hSm fun ω hω => ?_) hint
    (ae_restrict_of_forall_mem hSm fun ω hω => ?_)
  · exact Pat.trace_G_sq_nonneg (Pat.G_posDef hD hh.ne' (Pat.summable_als hh P.s_gt P.f0R_le ω)
      fun _ => P.f0R_pos _)
  · exact Pat.trace_G_sq_le' hD hh.ne' (fun _ω => P.f0R_pos _ω) (Pat.summable_als hh P.s_gt P.f0R_le ω)
      (Pat.summable_als hh P.s_gt (P.gv_le v) ω) (P.gv_abs_le_cell Pat (hS hω) v)

end MLEJets.Bridge.P1ScoreFamily
