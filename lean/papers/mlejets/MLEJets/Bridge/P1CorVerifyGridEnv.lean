import MLEJets.Bridge.P1CorVerifyGridIdent
import MLEJets.GridTaper.FoldGridHyp
import MLEJets.Bridge.ComposePart3Env

/-!
# `cor:verify`(c) on grids: `GridHyp`, `GridGrad` and the `r_u` envelope bound from `ass:ellip`/Assumption B

Paper: `supp/part1.tex`, Corollary `cor:verify`(c) (l.243-262); `lem:fold`, `lem:pc-env`, `lem:pc-K` (Part 3).

On the Part 1 family `P1ScoreFamily`:
* `f0R_lo_sup`, `f0R_hi_sup`: `ass:ellip` for `f₀` on `ℝ^d` with the sup norm.
* `gridHyp_f0R`: **`GridHyp` for the folded truth `(f₀)_h`** (`lem:fold`(1), `gridHyp_foldE`).
* `gridGrad_f0R`: **`GridGrad` for `(f₀)_h`** from the `ω`-gradient bound of Assumption B at the truth
  (`lem:fold`(3), `gridGrad_foldE`).
* `ell_loc_sub_le`: `|log f_{ϑ₀+δ} - log f₀| ≤ C_ℓ ∑_a |δ_a| w_{γ_a}` (mean value theorem along the segment).
* `rGrid_abs_le`: **the envelope bound of `r_u`**, `|r_u| ≤ e^{K_r} C_ℓ ∑_a |u_a| |Δ_a| m_{γ_a}` at every `ω`
  (`m_γ = mEnv h γ`, the folded envelope).

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

open Real MeasureTheory Filter Topology GaussianLean GaussianLean.Skeleton Matrix Module
open GaussianLean.TaperGrid GaussianLean.Taper GaussianLean.Poisson MLEJets.PcLower

set_option linter.unusedSectionVars false

variable {d q : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- `w_γ(|ω + 2πp/h|) ≤ m_γ(ω)` for every alias (`γ ≥ 0`). -/
lemma wN_alias_le_mEnv {h γ : ℝ} (hγ : 0 ≤ γ) (ω : Fin d → ℝ) (p : Fin d → ℤ) :
    wN γ ‖(WithLp.toLp 2 (ω + (2 * π / h) • intVec p) : E)‖ ≤ mEnv h γ ω := by
  unfold wN mEnv
  have hmem : (2 * π / h) • intVec (-p) ∈ dualLattice (d := d) h := ⟨-p, rfl⟩
  have hD : Metric.infDist ω (dualLattice (d := d) h) ≤ ‖ω + (2 * π / h) • intVec p‖ := by
    have := Metric.infDist_le_dist_of_mem (x := ω) hmem
    rw [dist_eq_norm, intVec_neg, smul_neg, sub_neg_eq_add] at this
    exact this
  have hE : ‖ω + (2 * π / h) • intVec p‖ ≤ ‖(WithLp.toLp 2 (ω + (2 * π / h) • intVec p) : E)‖ := by
    simpa using MLEJets.PcLower.norm_ofLp_le (WithLp.toLp 2 (ω + (2 * π / h) • intVec p) : E)
  rw [abs_of_nonneg (norm_nonneg _)]
  exact rpow_le_rpow_of_nonpos (by have := Metric.infDist_nonneg (x := ω) (s := dualLattice (d := d) h); linarith)
    (by linarith) (by linarith)

/-- `|eˣ - 1| ≤ e^{|x|} |x|`. -/
lemma abs_exp_sub_one_le' (x : ℝ) : |Real.exp x - 1| ≤ Real.exp |x| * |x| := by
  rcases le_total 0 x with hx | hx
  · have h1 : 1 ≤ Real.exp x := Real.one_le_exp hx
    rw [abs_of_nonneg (by linarith), abs_of_nonneg hx]
    have h2 : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
    have h3 : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos x]
  · have h1 : Real.exp x ≤ 1 := Real.exp_le_one_iff.2 hx
    rw [abs_of_nonpos (by linarith), abs_of_nonpos hx]
    have h2 : x + 1 ≤ Real.exp x := Real.add_one_le_exp x
    have h3 : 1 ≤ Real.exp (-x) := Real.one_le_exp (by linarith)
    nlinarith


/-- `x^{-1/2} = 1/√x`. -/
lemma rpow_neg_half_eq {x : ℝ} (hx : 0 ≤ x) : x ^ (-(1 : ℝ) / 2) = 1 / √x := by
  rw [Real.sqrt_eq_rpow, one_div, ← Real.rpow_neg hx]; congr 1; ring

/-- **Comparison of the normings from the diagonal limit**: if `J_n > 0` and `J_n^{-1/2} I_n J_n^{-1/2} → g > 0`,
then eventually `1/√I_n ≤ K J_n^{-1/2}` and `J_n^{-1/2} ≤ K/√I_n`. -/
lemma norming_compare {I J : ℕ → ℝ} {g : ℝ} (hg : 0 < g) (hJ : ∀ n, 0 < J n)
    (ht : Tendsto (fun n => J n ^ (-(1 : ℝ) / 2) * I n * J n ^ (-(1 : ℝ) / 2)) atTop (𝓝 g)) :
    ∃ K, 0 ≤ K ∧ ∀ᶠ n in atTop, |1 / √(I n)| ≤ K * J n ^ (-(1 : ℝ) / 2) ∧
      J n ^ (-(1 : ℝ) / 2) ≤ K * (1 / √(I n)) := by
  have e : ∀ n, J n ^ (-(1 : ℝ) / 2) * I n * J n ^ (-(1 : ℝ) / 2) = I n / J n := fun n => by
    rw [rpow_neg_half_eq (hJ n).le]
    calc 1 / √(J n) * I n * (1 / √(J n)) = I n / (√(J n) * √(J n)) := by ring
      _ = I n / J n := by rw [Real.mul_self_sqrt (hJ n).le]
  simp only [e] at ht
  have hev := ht.eventually (Ioo_mem_nhds (by linarith : g / 2 < g) (by linarith : g < 2 * g))
  refine ⟨√(2 / g) + √(2 * g), by positivity, hev.mono fun n hn => ?_⟩
  obtain ⟨h1, h2⟩ := hn
  have hJn := hJ n
  have hI : 0 < I n := by
    have : 0 < I n / J n := by linarith
    exact (div_pos_iff_of_pos_right hJn).1 this
  have h1' : g / 2 * J n ≤ I n := by rw [lt_div_iff₀ hJn] at h1; linarith
  have h2' : I n ≤ 2 * g * J n := by rw [div_lt_iff₀ hJn] at h2; linarith
  have sI := Real.sqrt_pos.2 hI
  have sJ := Real.sqrt_pos.2 hJn
  rw [rpow_neg_half_eq hJn.le, abs_of_pos (by positivity)]
  constructor
  · -- `√J ≤ √(2/g) √I`
    have hk : √(J n) ≤ √(2 / g) * √(I n) := by
      rw [← Real.sqrt_mul (by positivity)]
      refine Real.sqrt_le_sqrt ?_
      rw [div_mul_eq_mul_div, le_div_iff₀ hg]; linarith
    have hk' : √(J n) ≤ (√(2 / g) + √(2 * g)) * √(I n) := hk.trans
      (mul_le_mul_of_nonneg_right (by linarith [Real.sqrt_nonneg (2 * g)]) sI.le)
    rw [div_le_iff₀ sI, mul_one_div, mul_comm, ← mul_div_assoc, le_div_iff₀ sJ]
    linarith
  · have hk : √(I n) ≤ √(2 * g) * √(J n) := by
      rw [← Real.sqrt_mul (by positivity)]; exact Real.sqrt_le_sqrt h2'
    have hk' : √(I n) ≤ (√(2 / g) + √(2 * g)) * √(J n) := hk.trans
      (mul_le_mul_of_nonneg_right (by linarith [Real.sqrt_nonneg (2 / g)]) sJ.le)
    rw [div_le_iff₀ sJ, mul_one_div, mul_comm, ← mul_div_assoc, le_div_iff₀ sI]
    linarith


/-- `m̄` is monotone in the norming: `Δ ≤ KΔ'` gives `m̄_{Δ} ≤ K m̄_{Δ'}`. -/
lemma envBar_le_mul {Me : Fin q → (Fin d → ℝ) → ℝ} (hM : ∀ a x, 0 ≤ Me a x) {Δ Δ' : Fin q → ℝ} {K : ℝ}
    (hΔ : ∀ a, Δ a ≤ K * Δ' a) (v : Fin q → ℝ) (ω : E) : envBar Me Δ v ω ≤ K * envBar Me Δ' v ω := by
  unfold envBar
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  have := mul_le_mul_of_nonneg_right (hΔ a) (hM a (WithLp.ofLp ω))
  have := mul_le_mul_of_nonneg_left this (abs_nonneg (v a))
  linarith

/-- A bounded nonnegative integrand on `S ∩ B(0,A)`: `∫ ≤ B |B(0,A)|`. -/
lemma setIntegral_inter_ball_le {f : E → ℝ} {S : Set E} (hS : MeasurableSet S) {A B : ℝ} (hB : 0 ≤ B)
    (hf0 : ∀ ω, 0 ≤ f ω) (hfB : ∀ ω ∈ S, f ω ≤ B) :
    ∫ ω in S ∩ Metric.ball 0 A, f ω ≤ B * volume.real (Metric.ball (0 : E) A) := by
  have hm : MeasurableSet (S ∩ Metric.ball (0 : E) A) := hS.inter Metric.isOpen_ball.measurableSet
  have hfin : volume (S ∩ Metric.ball (0 : E) A) ≠ ⊤ :=
    measure_ne_top_of_subset Set.inter_subset_right measure_ball_lt_top.ne
  calc ∫ ω in S ∩ Metric.ball 0 A, f ω ≤ ∫ _ in S ∩ Metric.ball 0 A, B :=
        integral_mono_of_nonneg (ae_of_all _ hf0) (integrableOn_const hfin)
          ((ae_restrict_iff' hm).2 (ae_of_all _ fun ω hω => hfB ω hω.1))
    _ = B * volume.real (S ∩ Metric.ball (0 : E) A) := by rw [setIntegral_const, smul_eq_mul, mul_comm]
    _ ≤ B * volume.real (Metric.ball (0 : E) A) :=
        mul_le_mul_of_nonneg_left (measureReal_mono Set.inter_subset_right measure_ball_lt_top.ne) hB


/-- A nonzero point of the closed cell has no zero alias: `ω + 2πp/h ≠ 0`. -/
lemma alias_ne_zero {h : ℝ} (hh : 0 < h) {w : Fin d → ℝ} (hw : ∀ i, |w i| ≤ π / h) (hw0 : w ≠ 0)
    (p : Fin d → ℤ) : w + (2 * π / h) • intVec p ≠ 0 := by
  intro h0
  apply hw0
  funext i
  have hi : w i + 2 * π / h * (p i : ℝ) = 0 := by
    have := congrFun h0 i; simpa [intVec] using this
  have hpi : p i = 0 := by
    by_contra hne
    have h1 : (1 : ℝ) ≤ |(p i : ℝ)| := by
      have : (1 : ℤ) ≤ |p i| := Int.one_le_abs hne
      exact_mod_cast this
    have h2 : |w i| = 2 * π / h * |(p i : ℝ)| := by
      rw [show w i = -(2 * π / h * (p i : ℝ)) by linarith, abs_neg, abs_mul, abs_of_pos (by positivity)]
    have h3 := hw i
    have : 2 * π / h ≤ π / h := by
      calc 2 * π / h = 2 * π / h * 1 := by ring
        _ ≤ 2 * π / h * |(p i : ℝ)| := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ ≤ π / h := h2 ▸ h3
    have : π / h < 2 * π / h := by
      rw [div_lt_div_iff_of_pos_right hh]; linarith [pi_pos]
    linarith
  rw [hpi] at hi; simpa using hi

namespace P1ScoreFamily

variable {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] (P : P1ScoreFamily q N d)

/-- `ass:ellip` for `f₀` on `ℝ^d` with the sup norm, lower bound. -/
lemma f0R_lo_sup (η : Fin d → ℝ) : P.c0 * (1 + d) ^ (-P.s) * (1 + ‖η‖) ^ (-P.s) ≤ P.f0R η := by
  have hs0 : 0 ≤ P.s := le_trans (Nat.cast_nonneg d) P.s_gt.le
  set ω : E := WithLp.toLp 2 η
  have hlo : (1 + d : ℝ) ^ (-P.s) * (1 + ‖η‖) ^ (-P.s) ≤ (1 + ‖ω‖) ^ (-P.s) := by
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by linarith)
    have := Microergodic.CompanionLoc.norm_toLp_le η
    nlinarith [norm_nonneg η, (Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
  have := P.lo ω
  calc P.c0 * (1 + d) ^ (-P.s) * (1 + ‖η‖) ^ (-P.s) = P.c0 * ((1 + d : ℝ) ^ (-P.s) * (1 + ‖η‖) ^ (-P.s)) := by
        ring
    _ ≤ P.c0 * (1 + ‖ω‖) ^ (-P.s) := mul_le_mul_of_nonneg_left hlo P.c0_pos.le
    _ ≤ P.f0R η := this

/-- `ass:ellip` for `f₀` on `ℝ^d` with the sup norm, upper bound. -/
lemma f0R_hi_sup (η : Fin d → ℝ) : P.f0R η ≤ P.C0 * (1 + ‖η‖) ^ (-P.s) := by
  have hs0 : 0 ≤ P.s := le_trans (Nat.cast_nonneg d) P.s_gt.le
  set ω : E := WithLp.toLp 2 η
  have hup : (1 + ‖ω‖) ^ (-P.s) ≤ (1 + ‖η‖) ^ (-P.s) := by
    have : ‖η‖ ≤ ‖ω‖ := by simpa [ω] using MLEJets.PcLower.norm_ofLp_le ω
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
  have hC : 0 ≤ P.C0 := by
    have h0 := (P.lo 0).trans (P.hi 0)
    rw [norm_zero, add_zero, Real.one_rpow, mul_one, mul_one] at h0
    linarith [P.c0_pos]
  exact (P.hi ω).trans (mul_le_mul_of_nonneg_left hup hC)

lemma c0sup_pos : 0 < P.c0 * (1 + d) ^ (-P.s) := by have := P.c0_pos; positivity

/-- **`GridHyp` for the folded truth `(f₀)_h`** (`lem:fold`(1)), from `ass:ellip`. -/
theorem gridHyp_f0R : ∃ β Cf c0 CI, GridHyp (fun t => foldE t P.f0R) β Cf c0 CI :=
  ⟨_, _, _, _, gridHyp_foldE P.c0sup_pos P.f0R_lo_sup P.f0R_hi_sup P.s_gt P.measurable_f0R⟩

/-- **`GridGrad` for the folded truth `(f₀)_h`** (`lem:fold`(3)), from the `ω`-gradient bound of Assumption B at
the truth, `‖∇f₀(η)‖ ≤ A (1+|η|)⁻¹ f₀(η)` (Euclidean norm, the form of `cor_verify_c_info`). -/
theorem gridGrad_f0R {f' : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ} {A : ℝ} (hA : 0 ≤ A)
    (hf : ∀ η, HasFDerivAt P.f0R (f' η) η)
    (hf' : ∀ η, ‖f' η‖ ≤ A * (1 + ‖(WithLp.toLp 2 η : E)‖)⁻¹ * P.f0R η) :
    ∃ Cg, GridGrad (fun t => foldE t P.f0R) Cg := by
  refine ⟨_, gridGrad_foldE P.c0sup_pos P.f0R_lo_sup P.f0R_hi_sup P.s_gt hA hf fun η => (hf' η).trans ?_⟩
  have hη : ‖η‖ ≤ ‖(WithLp.toLp 2 η : E)‖ := by
    simpa using MLEJets.PcLower.norm_ofLp_le (WithLp.toLp 2 η : E)
  have hw : (1 + ‖(WithLp.toLp 2 η : E)‖)⁻¹ ≤ GaussianLean.wEnv 1 η := by
    unfold GaussianLean.wEnv
    rw [Real.rpow_neg_one]
    exact inv_anti₀ (by positivity) (by linarith)
  have hf0 : 0 ≤ P.f0R η := (Real.exp_pos _).le
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw hA) hf0

/-- **Per-coordinate log-ratio bound**: `|log f_{ϑ₀+δ} - log f₀| ≤ C_ℓ ∑_a |δ_a| w_{γ_a}(|ω|)` when `ϑ₀+δ ∈ U`
(mean value theorem on the segment, score bound (b1)). -/
lemma ell_loc_sub_le {δ : Fin q → ℝ} (hθ : P.θ0 + δ ∈ P.U) (ω : E) :
    |P.ℓ (P.θ0 + δ) P.η0 ω - P.ℓ P.θ0 P.η0 ω| ≤ P.Cℓ * ∑ a, |δ a| * wN (P.γ a) ‖ω‖ := by
  set L : ℝ →L[ℝ] (Fin q → ℝ) := (ContinuousLinearMap.id ℝ ℝ).smulRight δ
  have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, P.θ0 + t • δ ∈ P.U := by
    intro t ht
    have := P.U_convex P.θ0_mem hθ (by linarith [ht.2] : (0 : ℝ) ≤ 1 - t) ht.1 (by ring)
    convert this using 1
    rw [smul_add, ← add_assoc, ← add_smul]; simp
  have hdec : ∀ (Λ : (Fin q → ℝ) →L[ℝ] ℝ), Λ δ = ∑ a, δ a * Λ (Pi.single a 1) := by
    intro Λ
    have e : δ = ∑ a, δ a • (Pi.single a (1 : ℝ) : Fin q → ℝ) := by
      ext i; simp [Pi.single_apply]
    conv_lhs => rw [e]
    simp [map_sum, map_smul]
  set B : ℝ := P.Cℓ * ∑ a, |δ a| * wN (P.γ a) ‖ω‖
  have hbd : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖(P.Dℓ (P.θ0 + t • δ) P.η0 ω).comp L‖ ≤ B := by
    intro t ht
    refine ContinuousLinearMap.opNorm_le_bound _ (by
      have := P.Cℓ_nonneg
      have : 0 ≤ ∑ a, |δ a| * wN (P.γ a) ‖ω‖ := Finset.sum_nonneg fun a _ =>
        mul_nonneg (abs_nonneg _) (by unfold wN; positivity)
      positivity) fun s => ?_
    simp only [ContinuousLinearMap.comp_apply, L, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.id_apply, map_smul, smul_eq_mul, Real.norm_eq_abs, abs_mul]
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    rw [hdec]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    simp only [B, Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [abs_mul]
    have := P.b1 _ (hseg t ht) P.η0 P.η0_mem a ω
    nlinarith [abs_nonneg (δ a)]
  have hder : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasFDerivWithinAt (fun t : ℝ => P.ℓ (P.θ0 + t • δ) P.η0 ω)
      ((P.Dℓ (P.θ0 + t • δ) P.η0 ω).comp L) (Set.Icc 0 1) t := by
    intro t _
    have hL : HasFDerivAt (fun t : ℝ => P.θ0 + t • δ) L t := by
      have := ((ContinuousLinearMap.id ℝ ℝ).smulRight δ).hasFDerivAt (x := t)
      simpa [L] using this.const_add P.θ0
    exact ((P.d1 _ P.η0 ω).comp t hL).hasFDerivWithinAt
  have := GaussianLean.R1.mvt_nuis (fun t : ℝ => P.ℓ (P.θ0 + t • δ) P.η0 ω) _ (Set.Icc 0 1) (convex_Icc 0 1)
    hder B hbd (Set.left_mem_Icc.2 zero_le_one) (Set.right_mem_Icc.2 zero_le_one)
  simpa using this

/-- **The envelope bound of `r_u`** (`lem:pc-K`, envelope hypothesis): for `ϑ = ϑ₀ + Δu ∈ U` and `0 < h ≤ 1`,
`|r_u(ω)| ≤ e^{K_r} C_ℓ ∑_a |u_a| |Δ_a| m_{γ_a}(ω)` at every `ω`. -/
theorem rGrid_abs_le {Δ : ℕ → Fin q → ℝ} {h : ℕ → ℝ} {n : ℕ} (hh : 0 < h n) (hh1 : h n ≤ 1) {v : P3Vec q}
    (hv : p3Loc P.θ0 (Δ n) (WithLp.ofLp v) ∈ P.U) (ω : E) :
    |P.rGrid Δ h n v ω| ≤ Real.exp P.Kr * P.Cℓ *
      envBar (fun a => mEnv (h n) (P.γ a)) (fun a => |Δ n a|) (WithLp.ofLp v) ω := by
  set u := WithLp.ofLp v
  set δ : Fin q → ℝ := fun a => Δ n a * u a
  have hδ : p3Loc P.θ0 (Δ n) u = P.θ0 + δ := rfl
  set Bω : ℝ := Real.exp P.Kr * P.Cℓ * envBar (fun a => mEnv (h n) (P.γ a)) (fun a => |Δ n a|) u ω
  have hF0 := P.foldDens_f0R hh hh1
  have hFu := P.foldDens_fLoc (Δ := Δ) (n := n) (u := u) hv hh hh1
  have hpos : 0 < foldE (h n) P.f0R ω := foldE_pos_of_foldDens hF0 (fun _ => Real.exp_pos _) ω
  set y : (Fin d → ℤ) → Fin d → ℝ := fun p => WithLp.ofLp ω + (2 * π / h n) • intVec p
  -- pointwise bound on the aliases
  have hpt : ∀ p, |P.fLoc Δ n u (y p) - P.f0R (y p)| ≤ Bω * P.f0R (y p) := by
    intro p
    set z : E := WithLp.toLp 2 (y p)
    have hx := P.ell_loc_sub_le (δ := δ) (hδ ▸ hv) z
    have hK := P.ell_sub_le hv P.η0_mem z
    rw [hδ] at hK
    set x := P.ℓ (P.θ0 + δ) P.η0 z - P.ℓ P.θ0 P.η0 z
    have e : P.fLoc Δ n u (y p) - P.f0R (y p) = P.f0R (y p) * (Real.exp x - 1) := by
      simp only [fLoc, f0R, hδ, x, z, mul_sub, mul_one, ← Real.exp_add]; ring_nf
    rw [e, abs_mul, abs_of_pos (show 0 < P.f0R (y p) from Real.exp_pos _), mul_comm Bω]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    refine (abs_exp_sub_one_le' x).trans ?_
    have hS : P.Cℓ * ∑ a, |δ a| * wN (P.γ a) ‖z‖ ≤
        P.Cℓ * envBar (fun a => mEnv (h n) (P.γ a)) (fun a => |Δ n a|) u ω := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => ?_) P.Cℓ_nonneg
      have hw := wN_alias_le_mEnv (h := h n) (P.γ_nonneg a) (WithLp.ofLp ω) p
      simp only [δ, abs_mul]
      have : |Δ n a| * |u a| * wN (P.γ a) ‖z‖ ≤ |Δ n a| * |u a| * mEnv (h n) (P.γ a) (WithLp.ofLp ω) :=
        mul_le_mul_of_nonneg_left hw (by positivity)
      linarith
    have hx0 : 0 ≤ |x| := abs_nonneg _
    calc Real.exp |x| * |x| ≤ Real.exp P.Kr * (P.Cℓ * envBar (fun a => mEnv (h n) (P.γ a))
          (fun a => |Δ n a|) u ω) :=
          mul_le_mul (Real.exp_le_exp.2 hK) (hx.trans hS) hx0 (Real.exp_pos _).le
      _ = Bω := by simp only [Bω]; ring
  have hs0 := hF0.summable (WithLp.ofLp ω)
  have hsu := hFu.summable (WithLp.ofLp ω)
  have hdiff : foldE (h n) (P.fLoc Δ n u) ω - foldE (h n) P.f0R ω =
      ∑' p, (P.fLoc Δ n u (y p) - P.f0R (y p)) := by
    unfold foldE foldSum; rw [hsu.tsum_sub hs0]
  have hsum : |∑' p, (P.fLoc Δ n u (y p) - P.f0R (y p))| ≤ Bω * foldE (h n) P.f0R ω := by
    have hsB : Summable fun p => Bω * P.f0R (y p) := hs0.mul_left Bω
    have e2 : Bω * foldE (h n) P.f0R ω = ∑' p, Bω * P.f0R (y p) := by
      unfold foldE foldSum; rw [tsum_mul_left]
    rw [e2, abs_le]
    constructor
    · rw [← tsum_neg]
      exact hsB.neg.tsum_le_tsum (fun p => by have := (abs_le.1 (hpt p)).1; linarith) (hsu.sub hs0)
    · exact (hsu.sub hs0).tsum_le_tsum (fun p => (abs_le.1 (hpt p)).2) hsB
  have e3 : P.rGrid Δ h n v ω = (foldE (h n) (P.fLoc Δ n u) ω - foldE (h n) P.f0R ω) / foldE (h n) P.f0R ω := by
    unfold rGrid; field_simp; rfl
  rw [e3, abs_div, abs_of_pos hpos, div_le_iff₀ hpos, hdiff]
  exact hsum


/-- The pointwise alias bound of the proof of `rGrid_abs_le`: `|f_ϑ - f₀| ≤ e^{K_r} C_ℓ m̄_u(ω) f₀` at every alias
of `ω`. -/
lemma fLoc_sub_alias_le {Δ : ℕ → Fin q → ℝ} {n : ℕ} {u : Fin q → ℝ} (hv : p3Loc P.θ0 (Δ n) u ∈ P.U) (hh : ℝ)
    (ω : E) (p : Fin d → ℤ) :
    |P.fLoc Δ n u (WithLp.ofLp ω + (2 * π / hh) • intVec p) - P.f0R (WithLp.ofLp ω + (2 * π / hh) • intVec p)| ≤
      Real.exp P.Kr * P.Cℓ * envBar (fun a => mEnv hh (P.γ a)) (fun a => |Δ n a|) u ω *
        P.f0R (WithLp.ofLp ω + (2 * π / hh) • intVec p) := by
  set δ : Fin q → ℝ := fun a => Δ n a * u a
  have hδ : p3Loc P.θ0 (Δ n) u = P.θ0 + δ := rfl
  set y := WithLp.ofLp ω + (2 * π / hh) • intVec p
  set z : E := WithLp.toLp 2 y
  have hx := P.ell_loc_sub_le (δ := δ) (hδ ▸ hv) z
  have hK := P.ell_sub_le hv P.η0_mem z
  rw [hδ] at hK
  set x := P.ℓ (P.θ0 + δ) P.η0 z - P.ℓ P.θ0 P.η0 z
  have e : P.fLoc Δ n u y - P.f0R y = P.f0R y * (Real.exp x - 1) := by
    simp only [fLoc, f0R, hδ, x, z, mul_sub, mul_one, ← Real.exp_add]; ring_nf
  rw [e, abs_mul, abs_of_pos (show 0 < P.f0R y from Real.exp_pos _), mul_comm _ (P.f0R y)]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  refine (abs_exp_sub_one_le' x).trans ?_
  have hS : P.Cℓ * ∑ a, |δ a| * wN (P.γ a) ‖z‖ ≤ P.Cℓ * envBar (fun a => mEnv hh (P.γ a)) (fun a => |Δ n a|) u ω := by
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => ?_) P.Cℓ_nonneg
    have hw := wN_alias_le_mEnv (h := hh) (P.γ_nonneg a) (WithLp.ofLp ω) p
    simp only [δ, abs_mul]
    have : |Δ n a| * |u a| * wN (P.γ a) ‖z‖ ≤ |Δ n a| * |u a| * mEnv hh (P.γ a) (WithLp.ofLp ω) :=
      mul_le_mul_of_nonneg_left hw (by positivity)
    linarith
  calc Real.exp |x| * |x| ≤ Real.exp P.Kr * (P.Cℓ * envBar (fun a => mEnv hh (P.γ a)) (fun a => |Δ n a|) u ω) :=
        mul_le_mul (Real.exp_le_exp.2 hK) (hx.trans hS) (abs_nonneg _) (Real.exp_pos _).le
    _ = _ := by ring

section Grad

variable (Lω : (Fin q → ℝ) → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ)

/-- **The `ω`-derivative of `r_u`** on `E`: with `F_u = (f_ϑ)_h`, `F₀ = (f₀)_h`, `D_u = ∑_p f_ϑ ∇log f_ϑ` and
`D₀ = ∑_p f₀ ∇log f₀` at the aliases, `∇r_u = F_u·(-F₀⁻²)D₀ + F₀⁻¹D_u`. -/
noncomputable def rGradE (Δ : ℕ → Fin q → ℝ) (h : ℕ → ℝ) (n : ℕ) (v : P3Vec q) (y : E) : E →L[ℝ] ℝ :=
  foldE (h n) (P.fLoc Δ n (WithLp.ofLp v)) y •
      ((-(foldE (h n) P.f0R y ^ 2)⁻¹) •
        (∑' p : Fin d → ℤ, P.f0R (WithLp.ofLp y + (2 * π / h n) • intVec p) •
          Lω P.θ0 (WithLp.ofLp y + (2 * π / h n) • intVec p)).comp ofLpCLM) +
    (foldE (h n) P.f0R y)⁻¹ •
      (∑' p : Fin d → ℤ, P.fLoc Δ n (WithLp.ofLp v) (WithLp.ofLp y + (2 * π / h n) • intVec p) •
        Lω (p3Loc P.θ0 (Δ n) (WithLp.ofLp v)) (WithLp.ofLp y + (2 * π / h n) • intVec p)).comp ofLpCLM

variable {Lω}

/-- **The gradient of `r_u`** (`lem:pc-K`, gradient hypothesis): under the `ω`-gradient bounds of Assumption B at
every parameter of `Θ` — `∇_ω log f_ϑ = L_ϑ` off `0`, `‖L_ϑ‖ ≤ A`, `‖L_{ϑ₀}(ω)‖ ≤ A w_1(ω)`, and
`‖L_ϑ - L_{ϑ₀}‖ ≤ A ∑_a |ϑ_a - ϑ₀_a| w_{γ_a} w_1` — `r_u` has derivative `rGradE` at every `ω ∈ C_h`, `ω ≠ 0`,
with `‖∇r_u(ω)‖ ≤ A e^{K_r}(1 + 2C_ℓ) m̄_u(ω) m_1(ω)`. -/
theorem rGrid_hasFDerivAt_bound {Θ : Set (Fin q → ℝ)} (hΘU : Θ ⊆ P.U) (hθ0 : P.θ0 ∈ Θ) {A : ℝ} (hA : 0 ≤ A)
    (hLd : ∀ θ ∈ Θ, ∀ w : Fin d → ℝ, w ≠ 0 →
      HasFDerivAt (fun w' : Fin d → ℝ => P.ℓ θ P.η0 (WithLp.toLp 2 w')) (Lω θ w) w)
    (hLb : ∀ θ ∈ Θ, ∀ w : Fin d → ℝ, w ≠ 0 → ‖Lω θ w‖ ≤ A)
    (hL0 : ∀ w : Fin d → ℝ, w ≠ 0 → ‖Lω P.θ0 w‖ ≤ A * wN 1 ‖(WithLp.toLp 2 w : E)‖)
    (hLdiff : ∀ θ ∈ Θ, ∀ w : Fin d → ℝ, w ≠ 0 → ‖Lω θ w - Lω P.θ0 w‖ ≤
      A * ∑ a, |θ a - P.θ0 a| * (wN (P.γ a) ‖(WithLp.toLp 2 w : E)‖ * wN 1 ‖(WithLp.toLp 2 w : E)‖))
    {Δ : ℕ → Fin q → ℝ} {h : ℕ → ℝ} {n : ℕ} (hh : 0 < h n) (hh1 : h n ≤ 1) {v : P3Vec q}
    (hv : p3Loc P.θ0 (Δ n) (WithLp.ofLp v) ∈ Θ) {y : E} (hy : y ∈ Ch (h n)) (hy0 : y ≠ 0) :
    HasFDerivAt (P.rGrid Δ h n v) (P.rGradE Lω Δ h n v y) y ∧
      ‖P.rGradE Lω Δ h n v y‖ ≤ A * Real.exp P.Kr * (1 + 2 * P.Cℓ) *
        envBar (fun a => mEnv (h n) (P.γ a)) (fun a => |Δ n a|) (WithLp.ofLp v) y * mEnv (h n) 1 (WithLp.ofLp y) := by
  set u := WithLp.ofLp v
  set θ := p3Loc P.θ0 (Δ n) u
  have hθU : θ ∈ P.U := hΘU hv
  set w := WithLp.ofLp y
  have hw : ∀ i, |w i| ≤ π / h n := hy
  have hw0 : w ≠ 0 := fun h0 => hy0 (by
    have : WithLp.toLp 2 w = (WithLp.toLp 2 (0 : Fin d → ℝ) : E) := by rw [h0]
    simpa [w] using this)
  have hwn : ‖w‖ ≤ π / h n := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => by
    rw [Real.norm_eq_abs]; exact hw i
  set c := 2 * π / h n
  have hs := P.s_gt
  have hC0 : 0 ≤ P.C0 := by
    have h0 := (P.lo 0).trans (P.hi 0)
    rw [norm_zero, add_zero, Real.one_rpow, mul_one, mul_one] at h0
    linarith [P.c0_pos]
  -- derivatives of the densities off `0`
  have hdu : ∀ η : Fin d → ℝ, η ≠ 0 → HasFDerivAt (P.fLoc Δ n u) (P.fLoc Δ n u η • Lω θ η) η :=
    fun η hη => (hLd θ hv η hη).exp
  have hd0 : ∀ η : Fin d → ℝ, η ≠ 0 → HasFDerivAt P.f0R (P.f0R η • Lω P.θ0 η) η :=
    fun η hη => (hLd P.θ0 hθ0 η hη).exp
  set Cd := Real.exp P.Kr * P.C0 * max A 1
  have hCd : 0 ≤ Cd := by positivity
  set Cz := P.C0 * max A 1
  have hCz : 0 ≤ Cz := by positivity
  have hM1 : (1 : ℝ) ≤ max A 1 := le_max_right _ _
  have hfu_le : ∀ η, P.fLoc Δ n u η ≤ Real.exp P.Kr * P.f0R η := fun η => (P.fLoc_bounds hθU η).2
  have hfu_pos : ∀ η, 0 < P.fLoc Δ n u η := fun η => Real.exp_pos _
  have hf0_pos : ∀ η, 0 < P.f0R η := fun η => Real.exp_pos _
  have hfu_hi : ∀ η, P.fLoc Δ n u η ≤ Real.exp P.Kr * P.C0 * (1 + ‖η‖) ^ (-P.s) := fun η => by
    have := mul_le_mul_of_nonneg_left (P.f0R_hi_sup η) (Real.exp_pos P.Kr).le
    linarith [hfu_le η]
  have hbu : ∀ η : Fin d → ℝ, η ≠ 0 → |P.fLoc Δ n u η| ≤ Cd * (1 + ‖η‖) ^ (-P.s) := by
    intro η _
    rw [abs_of_pos (hfu_pos η)]
    have hp : 0 ≤ Real.exp P.Kr * P.C0 * (1 + ‖η‖) ^ (-P.s) := by positivity
    calc P.fLoc Δ n u η ≤ Real.exp P.Kr * P.C0 * (1 + ‖η‖) ^ (-P.s) := hfu_hi η
      _ ≤ Real.exp P.Kr * P.C0 * (1 + ‖η‖) ^ (-P.s) * max A 1 := le_mul_of_one_le_right hp hM1
      _ = Cd * (1 + ‖η‖) ^ (-P.s) := by ring
  have hbu' : ∀ η : Fin d → ℝ, η ≠ 0 → ‖P.fLoc Δ n u η • Lω θ η‖ ≤ Cd * (1 + ‖η‖) ^ (-P.s) := by
    intro η hη
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hfu_pos η)]
    have hp : 0 ≤ Real.exp P.Kr * P.C0 * (1 + ‖η‖) ^ (-P.s) := by positivity
    calc P.fLoc Δ n u η * ‖Lω θ η‖ ≤ Real.exp P.Kr * P.C0 * (1 + ‖η‖) ^ (-P.s) * max A 1 :=
          mul_le_mul (hfu_hi η) ((hLb θ hv η hη).trans (le_max_left _ _)) (norm_nonneg _) hp
      _ = Cd * (1 + ‖η‖) ^ (-P.s) := by ring
  have hb0 : ∀ η : Fin d → ℝ, η ≠ 0 → |P.f0R η| ≤ Cz * (1 + ‖η‖) ^ (-P.s) := by
    intro η _
    rw [abs_of_pos (hf0_pos η)]
    have hp : 0 ≤ P.C0 * (1 + ‖η‖) ^ (-P.s) := by positivity
    calc P.f0R η ≤ P.C0 * (1 + ‖η‖) ^ (-P.s) := P.f0R_hi_sup η
      _ ≤ P.C0 * (1 + ‖η‖) ^ (-P.s) * max A 1 := le_mul_of_one_le_right hp hM1
      _ = Cz * (1 + ‖η‖) ^ (-P.s) := by ring
  have hb0' : ∀ η : Fin d → ℝ, η ≠ 0 → ‖P.f0R η • Lω P.θ0 η‖ ≤ Cz * (1 + ‖η‖) ^ (-P.s) := by
    intro η hη
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hf0_pos η)]
    have hp : 0 ≤ P.C0 * (1 + ‖η‖) ^ (-P.s) := by positivity
    calc P.f0R η * ‖Lω P.θ0 η‖ ≤ P.C0 * (1 + ‖η‖) ^ (-P.s) * max A 1 :=
          mul_le_mul (P.f0R_hi_sup η) ((hLb P.θ0 hθ0 η hη).trans (le_max_left _ _)) (norm_nonneg _) hp
      _ = Cz * (1 + ‖η‖) ^ (-P.s) := by ring
  obtain ⟨-, su', hDu⟩ := hasFDerivAt_foldSum hs hh hCd (fun η hη => hdu η hη) hbu hbu' hwn hw0
  obtain ⟨-, s0', hD0⟩ := hasFDerivAt_foldSum hs hh hCz (fun η hη => hd0 η hη) hb0 hb0' hwn hw0
  set Du := ∑' p : Fin d → ℤ, P.fLoc Δ n u (w + c • intVec p) • Lω θ (w + c • intVec p)
  set D0 := ∑' p : Fin d → ℤ, P.f0R (w + c • intVec p) • Lω P.θ0 (w + c • intVec p)
  have hFu : HasFDerivAt (foldE (h n) (P.fLoc Δ n u)) (Du.comp ofLpCLM) y := hDu.comp y ofLpCLM.hasFDerivAt
  have hF0 : HasFDerivAt (foldE (h n) P.f0R) (D0.comp ofLpCLM) y := hD0.comp y ofLpCLM.hasFDerivAt
  have hF0fold := P.foldDens_f0R hh hh1
  have hF0pos : 0 < foldE (h n) P.f0R y := foldE_pos_of_foldDens hF0fold hf0_pos y
  have hinv := (hasDerivAt_inv hF0pos.ne').comp_hasFDerivAt y hF0
  have hmul := hFu.fun_mul hinv
  have erg : P.rGrid Δ h n v = fun y => foldE (h n) (P.fLoc Δ n u) y * ((fun x => x⁻¹) ∘ foldE (h n) P.f0R) y - 1 := by
    funext y; simp [rGrid, div_eq_mul_inv, u]
  refine ⟨?_, ?_⟩
  · rw [erg]; exact hmul.sub_const 1
  -- the bound
  set Fu := foldE (h n) (P.fLoc Δ n u) y
  set F0 := foldE (h n) P.f0R y
  set ρ := Fu / F0
  set E0 := envBar (fun a => mEnv (h n) (P.γ a)) (fun a => |Δ n a|) u y
  set m1 := mEnv (h n) 1 w
  set G := A * Real.exp P.Kr * (1 + 2 * P.Cℓ) * E0 * m1
  have hE0 : 0 ≤ E0 := envBar_nonneg (fun a x => mEnv_nonneg _ _ _) (fun a => abs_nonneg _) _ _
  have hm1 : 0 ≤ m1 := mEnv_nonneg _ _ _
  have hC := P.Cℓ_nonneg
  have hr : |ρ - 1| ≤ Real.exp P.Kr * P.Cℓ * E0 := by
    have := P.rGrid_abs_le (Δ := Δ) (h := h) (n := n) hh hh1 (v := v) hθU y
    simpa [rGrid, ρ, Fu, F0, E0, u] using this
  have eraw : P.rGradE Lω Δ h n v y = (F0⁻¹ • (Du - ρ • D0)).comp ofLpCLM := by
    have hne : foldE (h n) P.f0R y ≠ 0 := hF0pos.ne'
    ext z
    simp only [rGradE, Fu, F0, ρ, Du, D0, u, w, c, θ]
    simp [smul_eq_mul]
    field_simp
    ring
  -- the terms
  have hterm : ∀ p : Fin d → ℤ, ‖P.fLoc Δ n u (w + c • intVec p) • Lω θ (w + c • intVec p) -
      ρ • (P.f0R (w + c • intVec p) • Lω P.θ0 (w + c • intVec p))‖ ≤ G * P.f0R (w + c • intVec p) := by
    intro p
    set wp := w + c • intVec p
    have hwp : wp ≠ 0 := alias_ne_zero hh hw hw0 p
    set fu := P.fLoc Δ n u wp
    set f0 := P.f0R wp
    have hf0 : 0 < f0 := hf0_pos wp
    have e : fu • Lω θ wp - ρ • (f0 • Lω P.θ0 wp) = fu • (Lω θ wp - Lω P.θ0 wp) + (fu - ρ * f0) • Lω P.θ0 wp := by
      module
    rw [e]
    have hw1 : wN 1 ‖(WithLp.toLp 2 wp : E)‖ ≤ m1 := wN_alias_le_mEnv zero_le_one w p
    -- first term
    have hsum : ∑ a, |θ a - P.θ0 a| * (wN (P.γ a) ‖(WithLp.toLp 2 wp : E)‖ * wN 1 ‖(WithLp.toLp 2 wp : E)‖) ≤
        E0 * m1 := by
      unfold E0 envBar
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun a _ => ?_
      have hθa : θ a - P.θ0 a = Δ n a * u a := by simp [θ, p3Loc]
      have hwa : wN (P.γ a) ‖(WithLp.toLp 2 wp : E)‖ ≤ mEnv (h n) (P.γ a) w :=
        wN_alias_le_mEnv (P.γ_nonneg a) w p
      have h0a : 0 ≤ wN (P.γ a) ‖(WithLp.toLp 2 wp : E)‖ := by unfold wN; positivity
      have h01 : 0 ≤ wN 1 ‖(WithLp.toLp 2 wp : E)‖ := by unfold wN; positivity
      rw [hθa, abs_mul]
      have : wN (P.γ a) ‖(WithLp.toLp 2 wp : E)‖ * wN 1 ‖(WithLp.toLp 2 wp : E)‖ ≤
          mEnv (h n) (P.γ a) w * m1 := mul_le_mul hwa hw1 h01 (mEnv_nonneg _ _ _)
      calc |Δ n a| * |u a| * (wN (P.γ a) ‖(WithLp.toLp 2 wp : E)‖ * wN 1 ‖(WithLp.toLp 2 wp : E)‖)
          ≤ |Δ n a| * |u a| * (mEnv (h n) (P.γ a) w * m1) := mul_le_mul_of_nonneg_left this (by positivity)
        _ = |u a| * (|Δ n a| * mEnv (h n) (P.γ a) (WithLp.ofLp y)) * m1 := by simp only [w]; ring
    have h1 : ‖fu • (Lω θ wp - Lω P.θ0 wp)‖ ≤ Real.exp P.Kr * f0 * (A * (E0 * m1)) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hfu_pos wp)]
      exact mul_le_mul (hfu_le wp) ((hLdiff θ hv wp hwp).trans (mul_le_mul_of_nonneg_left hsum hA))
        (norm_nonneg _) (by positivity)
    -- second term
    have hd := P.fLoc_sub_alias_le (Δ := Δ) (n := n) (u := u) hθU (h n) y p
    have h2 : |fu - ρ * f0| ≤ 2 * (Real.exp P.Kr * P.Cℓ * E0) * f0 := by
      have e2 : fu - ρ * f0 = (fu - f0) - (ρ - 1) * f0 := by ring
      rw [e2]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_of_pos hf0]
      have := mul_le_mul_of_nonneg_right hr hf0.le
      have hd' : |fu - f0| ≤ Real.exp P.Kr * P.Cℓ * E0 * f0 := hd
      linarith
    have h3 : ‖(fu - ρ * f0) • Lω P.θ0 wp‖ ≤ 2 * (Real.exp P.Kr * P.Cℓ * E0) * f0 * (A * m1) := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul h2 ((hL0 wp hwp).trans (mul_le_mul_of_nonneg_left hw1 hA)) (norm_nonneg _) (by positivity)
    calc _ ≤ ‖fu • (Lω θ wp - Lω P.θ0 wp)‖ + ‖(fu - ρ * f0) • Lω P.θ0 wp‖ := norm_add_le _ _
      _ ≤ Real.exp P.Kr * f0 * (A * (E0 * m1)) + 2 * (Real.exp P.Kr * P.Cℓ * E0) * f0 * (A * m1) := add_le_add h1 h3
      _ = G * f0 := by simp only [G]; ring
  have hsu := Summable.of_norm su'
  have hs0 := Summable.of_norm s0'
  have hdiff : Du - ρ • D0 = ∑' p : Fin d → ℤ, (P.fLoc Δ n u (w + c • intVec p) • Lω θ (w + c • intVec p) -
      ρ • (P.f0R (w + c • intVec p) • Lω P.θ0 (w + c • intVec p))) := by
    rw [(hsu).tsum_sub (hs0.const_smul ρ), Summable.tsum_const_smul ρ hs0]
  have hHas : HasSum (fun p : Fin d → ℤ => G * P.f0R (w + c • intVec p)) (G * F0) :=
    (hF0fold.summable w).hasSum.mul_left G
  have hbd : ‖Du - ρ • D0‖ ≤ G * F0 := by rw [hdiff]; exact tsum_of_norm_bounded hHas hterm
  rw [eraw]
  calc ‖(F0⁻¹ • (Du - ρ • D0)).comp ofLpCLM‖ ≤ ‖F0⁻¹ • (Du - ρ • D0)‖ * ‖(ofLpCLM : E →L[ℝ] (Fin d → ℝ))‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ F0⁻¹ * (G * F0) * 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hF0pos)]
        exact mul_le_mul (mul_le_mul_of_nonneg_left hbd (inv_pos.2 hF0pos).le) norm_ofLpCLM_le (norm_nonneg _)
          (by positivity)
    _ = G := by field_simp
    _ = _ := rfl

end Grad

end P1ScoreFamily

/-! ### `cor:verify`(c) on grids with `GridHyp`, `GridGrad`, the envelope system and the `r_u` bounds derived -/

open GaussianLean.Skeleton.LK Metric

namespace P1ScoreLocal'

variable {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] (P : P1ScoreLocal' q N d)

section Main

variable [Nontrivial (EuclideanSpace ℝ (Fin d))] {R : ℝ} (hR : 0 < R) {Θ : Set (Fin q → ℝ)} (hΘc : IsCompact Θ)
  (hΘcv : Convex ℝ Θ) (hΘU : Θ ⊆ P.U) (hΘ : Θ ∈ 𝓝 P.θ0)

local notation "Pe" => P1ScoreLocal.RetData.extend
  (P1ScoreLocal.retΘ (P1ScoreLocal'.toLocal P) hΘc hΘcv hΘU (mem_of_mem_nhds hΘ)) R hR

/-- **`cor:verify`(c) on grids: `ass:info`, `ass:ident` and `thm:main1`(b)**, with the `lem:pc-K` inputs derived
(`supp/part1.tex`, Corollary `cor:verify`(c), "under the conditions of Theorem `main2` (for Assumption `ass:ident`,
together with Assumption `ass:global`)"). Compared with `cor_verify_c_main1b_global`, the following are no longer
hypotheses:
* `GridHyp` for `(f₀)_h` (from `ass:ellip`, `lem:fold`(1));
* `GridGrad` for `(f₀)_h` (from the `ω`-gradient bound of Assumption B at the truth, `lem:fold`(3));
* the envelope system: `M_a = m_{γ_a}`, `Δ_a = J_{h,aa}^{-1/2}` (`lem:pc-env`, from the first part of
  Assumption C and `γ_a ≤ d/2`);
* the envelope bound `|r_u| ≤ C m̄_u` (`rGrid_abs_le`, from the score bound (b1), with the comparison
  `Iₙ,aa ≍ J_{h,aa}` from the Whittle limit) and the local `L²` bound of `r_u` (from `|Δₙu| ≤ R_U`).
Still hypotheses: the gradient of `r_u` on `{|ω| ≥ 1} ∩ C_h` (`hsd`, `hsdb`, with the envelope `m̄_u` of the
norming `Δₙ`; derived in `cor_verify_c_main1b_full`) and `ass:global` (`hglob`). -/
theorem cor_verify_c_main1b_env (hd : 1 ≤ d)
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd)
    (hDd0 : 0 < (volume (closure Dd)).toReal) (hDf : volume (frontier Dd) = 0)
    (Nn : ℕ → ℕ) (h : ℕ → ℝ) (m : ∀ n, Fin (Nn n) → Fin d → ℤ) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    {x : ∀ n, Fin (Nn n) → E} (hx : ∀ n, Function.Injective (x n)) (hxm : ∀ n, x n = fun j => h n • zE (m n j))
    (hN1 : ∀ n, 1 ≤ Nn n) (hNt : Tendsto Nn atTop atTop)
    (hC2 : P.ScoreC2)
    {f' : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ} {Aω : ℝ} (hAω : 0 ≤ Aω)
    (hfω : ∀ η, HasFDerivAt P.f0L (f' η) η)
    (hfω' : ∀ η, ‖f' η‖ ≤ Aω * (1 + ‖(WithLp.toLp 2 η : E)‖)⁻¹ * P.f0L η)
    {g' : Fin q → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ}
    (hgω : ∀ a η, η ≠ 0 → HasFDerivAt (P.g0L a) (g' a η) η)
    (hgω' : ∀ a η, η ≠ 0 → ‖g' a η‖ ≤ Aω * (1 + ‖(WithLp.toLp 2 η : E)‖) ^ (-P.γ a) *
      (1 + ‖(WithLp.toLp 2 η : E)‖)⁻¹ * P.f0L η)
    (hh0 : Tendsto h atTop (𝓝 0)) (hγd : ∀ a, 2 * P.γ a ≤ d)
    {cD : ℝ} (hcD : cD = (volume (closure Dd)).toReal / (2 * π) ^ d)
    (hC1 : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (h n) 0, mEnv (h n) (P.γ a) ω ^ 2 ≤ C * P.whJL cD h n a a)
    {Γ : Matrix (Fin q) (Fin q) ℝ} (hΓ : Γ.PosDef)
    (hW : ∀ a b, Tendsto (fun n => P.whJL cD h n a a ^ (-(1 : ℝ) / 2) * P.whJL cD h n a b *
      P.whJL cD h n b b ^ (-(1 : ℝ) / 2)) atTop (𝓝 (Γ a b)))
    [FiniteDimensional ℝ N] [MeasurableSpace N] [BorelSpace N] {H : Set N}
    (hHR' : H ⊆ P.toLocal.HR R) (hHc : IsCompact H) (hHv : Convex ℝ H) (hη₀ : P.η0 ∈ H)
    (hint : (intrinsicInterior ℝ H).Nonempty)
    (s' : ℕ → P3Vec q → E → E →L[ℝ] ℝ) {C2g : ℝ}
    (hsd : ∀ᶠ n in atTop, ∀ v : P3Vec q, WithLp.ofLp v ∈ (Pe).locSet ((Pe).Δn Nn x hx) Θ n →
      ∀ y ∈ {ω : E | ω ∈ Ch (h n) ∧ 1 ≤ ‖ω‖},
      HasFDerivWithinAt ((Pe).rGrid ((Pe).Δn Nn x hx) h n v) (s' n v y) {ω : E | ω ∈ Ch (h n) ∧ 1 ≤ ‖ω‖} y)
    (hsdb : ∀ᶠ n in atTop, ∀ v : P3Vec q, WithLp.ofLp v ∈ (Pe).locSet ((Pe).Δn Nn x hx) Θ n →
      ∀ y ∈ {ω : E | ω ∈ Ch (h n) ∧ 1 ≤ ‖ω‖},
      ‖s' n v y‖ ≤ C2g * envBar (fun a => mEnv (h n) (P.γ a)) (fun a => |(Pe).Δn Nn x hx n a|)
        (WithLp.ofLp v) y * mEnv (h n) 1 (WithLp.ofLp y))
    (hglob : ∃ c C : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ v : P3Vec q, WithLp.ofLp v ∈ (Pe).locSet ((Pe).Δn Nn x hx) Θ n →
      c * ‖v‖ ^ 2 - C ≤ ∫ ω in (Ch (h n) : Set E), (Pe).rGrid ((Pe).Δn Nn x hx) h n v ω ^ 2)
    (hH : H ⊆ P.H') (hHR : H ⊆ Metric.ball P.η0 R) {ηs : N} (hηs : ηs ∈ H) :
    let M := P1ScoreFamily.model (Pe) Nn x hx Θ Dd (P1ScoreFamily.fieldO (Pe) Nn x hx Dd)
      (P1ScoreFamily.trG (Pe) Nn x hx) (P1ScoreFamily.klG (Pe) Nn x hx) (P1ScoreFamily.klM' (Pe) Nn x hx)
    InfoAss M ∧ IdentAss M H ∧
    (∀ H₁ ∈ ({{ηs}, H} : Set (Set N)), ∀ S : ∀ n, EuclideanSpace ℝ (Fin (Nn n)) → (Fin q → ℝ) × N,
      MaxSel M.E.L (Pb M.E M.E.η₀) M.Uθ H₁ S →
      ConvP (Pb M.E M.E.η₀) (fun n ω => ‖(S n ω).1 - (M.E.Γ n M.E.η₀)⁻¹ *ᵥ M.E.Z n M.E.η₀ ω‖) ∧
      ∀ η ∈ H, ExpandsUnder M.E (fun n ω => (S n ω).1) η η ∧ AttainsAt M.E (fun n ω => (S n ω).1) η) := by
  intro M
  set Dr := P1ScoreLocal.retΘ P.toLocal hΘc hΘcv hΘU (mem_of_mem_nhds hΘ)
  have hΘW : Θ ⊆ Dr.W := fun θ hθ => by
    obtain ⟨ε, hε, hm'⟩ := P1ScoreLocal.retΘ_margin P.toLocal hΘc hΘcv hΘU (mem_of_mem_nhds hΘ)
    exact hm' θ hθ θ (by simpa using hε)
  have hD0 : volume Dd ≠ 0 := by
    rw [← volume_closure_eq_of_frontier hDf]
    intro h0; rw [h0] at hDd0; simp at hDd0
  have hf : (Pe).f0R = P.f0L := P.ret_f0R Dr hR
  have hg : (Pe).g0R = P.g0L := P.ret_g0R Dr hR
  have hJ : ∀ n a b, (Pe).whJ cD h n a b = P.whJL cD h n a b := fun n a b => by
    unfold P1ScoreFamily.whJ whJL; rw [hf, hg]
  -- the information limit `J^{-1/2} I J^{-1/2} → Γ`
  have hinfoL := ((Pe).cor_verify_c_info hd hDm hDd hDd0 hDf Nn h m hh hh1 hm hgrid hx hxm hAω
      (by rw [hf]; exact hfω) (by rw [hf]; exact hfω') (by rw [hg]; exact hgω) (by rw [hf]; exact hgω')
      hh0 hγd hcD (by simp only [hJ]; exact hC1) hΓ (by simp only [hJ]; exact hW) Θ Dd
      (P1ScoreFamily.fieldO (Pe) Nn x hx Dd) (P1ScoreFamily.trG (Pe) Nn x hx) (P1ScoreFamily.klG (Pe) Nn x hx)
      (P1ScoreFamily.klM' (Pe) Nn x hx)).1
  -- `GridHyp`, `GridGrad` for `(f₀)_h`
  obtain ⟨β, Cf, c0, CI, hFG⟩ := (Pe).gridHyp_f0R
  obtain ⟨Cg, hgr⟩ := (Pe).gridGrad_f0R hAω (by rw [hf]; exact hfω) (by rw [hf]; exact hfω')
  -- `J_{h,aa} > 0`
  obtain ⟨C1, hC1'⟩ := hC1
  have hcD0 : 0 ≤ cD := by rw [hcD]; positivity
  have hJpos : ∀ n a, 0 < P.whJL cD h n a a := by
    intro n a
    have hI0 : 0 < ∫ ω in gridCube (d := d) (h n) 0, mEnv (h n) (P.γ a) ω ^ 2 := by
      have hn := hh n
      have hL : 0 < (h n ^ P.γ a / (1 + π) ^ P.γ a) ^ 2 * (π / h n) ^ d := by
        have := pi_pos; positivity
      exact hL.trans_le (integral_mEnv_sq_lower hd (hh n) (hh1 n) (P.γ_nonneg a))
    have hJ0 : 0 ≤ P.whJL cD h n a a := by
      unfold whJL
      exact mul_nonneg (by positivity) (integral_nonneg fun ω => mul_self_nonneg _)
    rcases hJ0.lt_or_eq with hlt | heq
    · exact hlt
    · have := hC1' n a; rw [← heq, mul_zero] at this; linarith
  set Δe : ℕ → Fin q → ℝ := fun n a => P.whJL cD h n a a ^ (-(1 : ℝ) / 2) with hΔe
  have hΔe0 : ∀ n a, 0 ≤ Δe n a := fun n a => (rpow_pos_of_pos (hJpos n a) _).le
  -- comparison of the normings `Δₙ ≍ J^{-1/2}`
  have hcmp : ∀ a, ∃ K, 0 ≤ K ∧ ∀ᶠ n in atTop, |(Pe).Δn Nn x hx n a| ≤ K * Δe n a ∧
      Δe n a ≤ K * (Pe).Δn Nn x hx n a := fun a =>
    norming_compare (hΓ.diag_pos) (fun n => hJpos n a) (by
      have := hinfoL a a; simp only [hJ] at this; exact this)
  choose K hK0 hKev using hcmp
  set K' : ℝ := ∑ a, K a
  have hKK : ∀ a, K a ≤ K' := fun a => Finset.single_le_sum (fun b _ => hK0 b) (Finset.mem_univ a)
  have hK'0 : 0 ≤ K' := Finset.sum_nonneg fun b _ => hK0 b
  have hΔn0 : ∀ n a, 0 ≤ (Pe).Δn Nn x hx n a := fun n a => by
    show 0 ≤ 1 / √_; positivity
  have hev : ∀ᶠ n in atTop, ∀ a, |(Pe).Δn Nn x hx n a| ≤ K' * Δe n a ∧ Δe n a ≤ K' * (Pe).Δn Nn x hx n a := by
    refine Filter.eventually_all.2 fun a => (hKev a).mono fun n hn => ⟨?_, ?_⟩
    · exact hn.1.trans (mul_le_mul_of_nonneg_right (hKK a) (hΔe0 n a))
    · exact hn.2.trans (mul_le_mul_of_nonneg_right (hKK a) (hΔn0 n a))
  -- the envelope system (`lem:pc-env`)
  set Aγ : ℝ := ∑ a, P.γ a
  have hAγ : 0 ≤ Aγ := Finset.sum_nonneg fun a _ => P.γ_nonneg a
  have henv : ∀ a, GridEnvSys (d := d) h (fun n => mEnv (h n) (P.γ a)) (fun n => Δe n a) Aγ := by
    intro a
    refine pc_env hd (P.γ_nonneg a) (Finset.single_le_sum (fun b _ => P.γ_nonneg b) (Finset.mem_univ a)) hh hh1
      (fun n => rpow_pos_of_pos (hJpos n a) _) (C := C1) (fun n => ?_)
      (tendsto_integral_mEnv_sq hd (P.γ_nonneg a) (hγd a) hh hh1 hh0)
    have hJn := hJpos n a
    have e : (P.whJL cD h n a a ^ (-(1 : ℝ) / 2)) ^ 2 = (P.whJL cD h n a a)⁻¹ := by
      rw [← rpow_natCast, ← rpow_mul hJn.le]; norm_num; exact rpow_neg_one _
    show (P.whJL cD h n a a ^ (-(1 : ℝ) / 2)) ^ 2 * _ ≤ C1
    rw [e, inv_mul_le_iff₀ hJn, mul_comm]
    exact hC1' n a
  -- the constant
  set C2 : ℝ := max (max C2g 0 * K') (Real.exp (Pe).Kr * (Pe).Cℓ * K')
  have hC20 : 0 ≤ C2 := le_trans (by have := (Pe).Cℓ_nonneg; positivity) (le_max_right _ _)
  have hMe0 : ∀ n a ω, 0 ≤ mEnv (d := d) (h n) (P.γ a) ω := fun n a ω => mEnv_nonneg _ _ _
  -- the envelope bound of `r_u`
  have hsb : ∀ᶠ n in atTop, ∀ v : P3Vec q, WithLp.ofLp v ∈ (Pe).locSet ((Pe).Δn Nn x hx) Θ n → ∀ ω,
      |(Pe).rGrid ((Pe).Δn Nn x hx) h n v ω| ≤
        C2 * envBar (fun a => mEnv (h n) (P.γ a)) (fun a => Δe n a) (WithLp.ofLp v) ω := by
    filter_upwards [hev] with n hn v hv ω
    have h1 := (Pe).rGrid_abs_le (Δ := (Pe).Δn Nn x hx) (hh n) (hh1 n) (hΘW hv) ω
    have h2 := envBar_le_mul (Me := fun a => mEnv (h n) (P.γ a)) (fun a x => mEnv_nonneg _ _ _)
      (Δ := fun a => |(Pe).Δn Nn x hx n a|) (Δ' := fun a => Δe n a) (K := K') (fun a => (hn a).1)
      (WithLp.ofLp v) ω
    have h3 : 0 ≤ envBar (fun a => mEnv (h n) (P.γ a)) (fun a => Δe n a) (WithLp.ofLp v) ω :=
      envBar_nonneg (fun a x => mEnv_nonneg _ _ _) (fun a => hΔe0 n a) _ _
    have hE : 0 ≤ Real.exp (Pe).Kr * (Pe).Cℓ := by have := (Pe).Cℓ_nonneg; positivity
    calc _ ≤ Real.exp (Pe).Kr * (Pe).Cℓ * envBar (fun a => mEnv (h n) (P.γ a))
          (fun a => |(Pe).Δn Nn x hx n a|) (WithLp.ofLp v) ω := h1
      _ ≤ Real.exp (Pe).Kr * (Pe).Cℓ * (K' * envBar (fun a => mEnv (h n) (P.γ a)) (fun a => Δe n a)
          (WithLp.ofLp v) ω) := mul_le_mul_of_nonneg_left h2 hE
      _ = Real.exp (Pe).Kr * (Pe).Cℓ * K' * envBar (fun a => mEnv (h n) (P.γ a)) (fun a => Δe n a)
          (WithLp.ofLp v) ω := by ring
      _ ≤ C2 * _ := mul_le_mul_of_nonneg_right (le_max_right _ _) h3
  -- the gradient bound with the constant `C2`
  have hsdb' : ∀ᶠ n in atTop, ∀ v : P3Vec q, WithLp.ofLp v ∈ (Pe).locSet ((Pe).Δn Nn x hx) Θ n →
      ∀ y ∈ {ω : E | ω ∈ Ch (h n) ∧ 1 ≤ ‖ω‖},
      ‖s' n v y‖ ≤ C2 * envBar (fun a => mEnv (h n) (P.γ a)) (fun a => Δe n a) (WithLp.ofLp v) y *
        mEnv (h n) 1 (WithLp.ofLp y) := by
    filter_upwards [hsdb, hev] with n hn hevn v hv y hy
    refine (hn v hv y hy).trans ?_
    have h3 : 0 ≤ envBar (fun a => mEnv (h n) (P.γ a)) (fun a => Δe n a) (WithLp.ofLp v) y :=
      envBar_nonneg (fun a x => mEnv_nonneg _ _ _) (fun a => hΔe0 n a) _ _
    have h4 : 0 ≤ envBar (fun a => mEnv (h n) (P.γ a)) (fun a => |(Pe).Δn Nn x hx n a|) (WithLp.ofLp v) y :=
      envBar_nonneg (fun a x => mEnv_nonneg _ _ _) (fun a => abs_nonneg _) _ _
    have h2 := envBar_le_mul (Me := fun a => mEnv (h n) (P.γ a)) (fun a x => mEnv_nonneg _ _ _)
      (Δ := fun a => |(Pe).Δn Nn x hx n a|) (Δ' := fun a => Δe n a) (K := K') (fun a => (hevn a).1)
      (WithLp.ofLp v) y
    have hm := mEnv_nonneg (d := d) (h n) 1 (WithLp.ofLp y)
    have hC0 : 0 ≤ max C2g 0 := le_max_right _ _
    calc C2g * envBar (fun a => mEnv (h n) (P.γ a)) (fun a => |(Pe).Δn Nn x hx n a|) (WithLp.ofLp v) y *
          mEnv (h n) 1 (WithLp.ofLp y)
        ≤ max C2g 0 * envBar (fun a => mEnv (h n) (P.γ a)) (fun a => |(Pe).Δn Nn x hx n a|) (WithLp.ofLp v) y *
          mEnv (h n) 1 (WithLp.ofLp y) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) h4) hm
      _ ≤ max C2g 0 * (K' * envBar (fun a => mEnv (h n) (P.γ a)) (fun a => Δe n a) (WithLp.ofLp v) y) *
          mEnv (h n) 1 (WithLp.ofLp y) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hC0) hm
      _ = max C2g 0 * K' * envBar (fun a => mEnv (h n) (P.γ a)) (fun a => Δe n a) (WithLp.ofLp v) y *
          mEnv (h n) 1 (WithLp.ofLp y) := by ring
      _ ≤ C2 * envBar (fun a => mEnv (h n) (P.γ a)) (fun a => Δe n a) (WithLp.ofLp v) y *
          mEnv (h n) 1 (WithLp.ofLp y) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) h3) hm
  -- `m̄_u ≤ q K' R_U` on `Uₙ`
  have hbar : ∀ᶠ n in atTop, ∀ v : P3Vec q, WithLp.ofLp v ∈ (Pe).locSet ((Pe).Δn Nn x hx) Θ n → ∀ ω : E,
      envBar (fun a => mEnv (h n) (P.γ a)) (fun a => Δe n a) (WithLp.ofLp v) ω ≤ q * (K' * (Pe).RU) := by
    filter_upwards [hev] with n hn v hv ω
    have hU := (Pe).U_bd _ (hΘW hv)
    unfold envBar
    calc ∑ a, |WithLp.ofLp v a| * (Δe n a * mEnv (h n) (P.γ a) (WithLp.ofLp ω))
        ≤ ∑ _a : Fin q, K' * (Pe).RU := Finset.sum_le_sum fun a _ => by
          have hm1 : mEnv (d := d) (h n) (P.γ a) (WithLp.ofLp ω) ≤ 1 := by
            unfold mEnv
            exact rpow_le_one_of_one_le_of_nonpos
              (by have := Metric.infDist_nonneg (x := WithLp.ofLp ω) (s := dualLattice (d := d) (h n)); linarith)
              (by linarith [P.γ_nonneg a])
          have hcoord : |(Pe).Δn Nn x hx n a * WithLp.ofLp v a| ≤ (Pe).RU := by
            refine le_trans ?_ hU
            have e : p3Loc (Pe).θ0 ((Pe).Δn Nn x hx n) (WithLp.ofLp v) - (Pe).θ0 =
                fun b => (Pe).Δn Nn x hx n b * WithLp.ofLp v b := by
              unfold p3Loc; abel
            rw [e]
            exact norm_le_pi_norm (fun b => (Pe).Δn Nn x hx n b * WithLp.ofLp v b) a
          have h1 : |WithLp.ofLp v a| * Δe n a ≤ K' * (|WithLp.ofLp v a| * (Pe).Δn Nn x hx n a) := by
            have := mul_le_mul_of_nonneg_left (hn a).2 (abs_nonneg (WithLp.ofLp v a)); linarith
          have h2 : |WithLp.ofLp v a| * (Pe).Δn Nn x hx n a ≤ (Pe).RU := by
            rw [abs_mul, abs_of_nonneg (hΔn0 n a)] at hcoord; linarith
          calc |WithLp.ofLp v a| * (Δe n a * mEnv (h n) (P.γ a) (WithLp.ofLp ω))
              = |WithLp.ofLp v a| * Δe n a * mEnv (h n) (P.γ a) (WithLp.ofLp ω) := by ring
            _ ≤ |WithLp.ofLp v a| * Δe n a * 1 :=
                mul_le_mul_of_nonneg_left hm1 (mul_nonneg (abs_nonneg _) (hΔe0 n a))
            _ ≤ K' * (Pe).RU := by rw [mul_one]; exact h1.trans (mul_le_mul_of_nonneg_left h2 hK'0)
      _ = q * (K' * (Pe).RU) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  -- the local `L²` bound
  have hball : ∀ A : ℝ, ∃ CA : ℝ, ∀ᶠ n in atTop, ∀ v : P3Vec q,
      WithLp.ofLp v ∈ (Pe).locSet ((Pe).Δn Nn x hx) Θ n →
      ∫ ω in (Ch (h n) : Set E) ∩ Metric.ball 0 A,
        ((Pe).rGrid ((Pe).Δn Nn x hx) h n v ω ^ 2 +
          envBar (fun a => mEnv (h n) (P.γ a)) (fun a => Δe n a) (WithLp.ofLp v) ω ^ 2) ≤ CA := by
    intro A
    set B := (q : ℝ) * (K' * (Pe).RU)
    refine ⟨((C2 * B) ^ 2 + B ^ 2) * volume.real (Metric.ball (0 : E) A), ?_⟩
    filter_upwards [hsb, hbar] with n hsbn hbarn v hv
    refine setIntegral_inter_ball_le (measurableSet_Ch _) (by positivity)
      (fun ω => by positivity) fun ω _ => ?_
    have hb0 : 0 ≤ envBar (fun a => mEnv (h n) (P.γ a)) (fun a => Δe n a) (WithLp.ofLp v) ω :=
      envBar_nonneg (fun a x => mEnv_nonneg _ _ _) (fun a => hΔe0 n a) _ _
    have hb := hbarn v hv ω
    have hr := hsbn v hv ω
    have hr' : |(Pe).rGrid ((Pe).Δn Nn x hx) h n v ω| ≤ C2 * B :=
      hr.trans (mul_le_mul_of_nonneg_left hb hC20)
    have e1 : (Pe).rGrid ((Pe).Δn Nn x hx) h n v ω ^ 2 ≤ (C2 * B) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hr' 2
    have e2 : envBar (fun a => mEnv (h n) (P.γ a)) (fun a => Δe n a) (WithLp.ofLp v) ω ^ 2 ≤ B ^ 2 :=
      pow_le_pow_left₀ hb0 hb 2
    linarith
  have hkl := (Pe).klG_ge_grid Nn x hx (Θ := Θ) hΘW m hm hxm hDm hDd hD0 hDf (fun n k hk => (hgrid n k).1 hk)
    hh hh1 hh0 hFG hgr (Me := fun n a => mEnv (h n) (P.γ a)) (Δe := Δe) hΔe0 hMe0
    (fun n a => continuous_mEnv _ _) hAγ henv hC20 hsb s' hsd hsdb' hball hglob
  have hid : IdentAss M H := P.identAss_of_klG Dr hR hx hHR' hHc hHv hη₀ hint hkl
  have hmain := P.cor_verify_c_main1b hR hd hDm hDd hDd0 hDf Nn h m hh hh1 hm hgrid hx hxm hN1 hNt hΘc hΘcv hΘU hΘ
    hC2 hAω hfω hfω' hgω hgω' hh0 hγd hcD ⟨C1, hC1'⟩ hΓ hW hid hH hHR hηs
  exact ⟨hmain.1, hid, hmain.2⟩

/-- **`cor:verify`(c) on grids, `ass:ident` from `ass:global` with every `lem:pc-K` input derived**
(`supp/part1.tex`, Corollary `cor:verify`(c)). The hypotheses of `cor_verify_c_main1b_env` with the gradient of
`r_u` replaced by the `ω`-gradient bounds of Assumption B at every parameter of `Θ` (as in `cor:verify`(a),
"Assumption L(i)–(ii) holds on a neighbourhood of `Θ` (bounds on the `ω`-gradients at every parameter)"): off `0`,
`∇_ω log f_ϑ = L_ϑ` with `‖L_ϑ‖ ≤ A`, `‖L_{ϑ₀}(ω)‖ ≤ A (1+|ω|)⁻¹`, and
`‖L_ϑ(ω) - L_{ϑ₀}(ω)‖ ≤ A ∑_a |ϑ_a - ϑ₀_a| w_{γ_a}(ω)(1+|ω|)⁻¹` (the score-gradient bound of Assumption B,
integrated in `ϑ`). The only remaining identifiability input is `ass:global`, `∫_{C_h} r_u² ≥ c|u|² - C` (`hglob`). -/
theorem cor_verify_c_main1b_full (hd : 1 ≤ d)
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd)
    (hDd0 : 0 < (volume (closure Dd)).toReal) (hDf : volume (frontier Dd) = 0)
    (Nn : ℕ → ℕ) (h : ℕ → ℝ) (m : ∀ n, Fin (Nn n) → Fin d → ℤ) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    {x : ∀ n, Fin (Nn n) → E} (hx : ∀ n, Function.Injective (x n)) (hxm : ∀ n, x n = fun j => h n • zE (m n j))
    (hN1 : ∀ n, 1 ≤ Nn n) (hNt : Tendsto Nn atTop atTop)
    (hC2 : P.ScoreC2)
    {f' : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ} {Aω : ℝ} (hAω : 0 ≤ Aω)
    (hfω : ∀ η, HasFDerivAt P.f0L (f' η) η)
    (hfω' : ∀ η, ‖f' η‖ ≤ Aω * (1 + ‖(WithLp.toLp 2 η : E)‖)⁻¹ * P.f0L η)
    {g' : Fin q → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ}
    (hgω : ∀ a η, η ≠ 0 → HasFDerivAt (P.g0L a) (g' a η) η)
    (hgω' : ∀ a η, η ≠ 0 → ‖g' a η‖ ≤ Aω * (1 + ‖(WithLp.toLp 2 η : E)‖) ^ (-P.γ a) *
      (1 + ‖(WithLp.toLp 2 η : E)‖)⁻¹ * P.f0L η)
    (hh0 : Tendsto h atTop (𝓝 0)) (hγd : ∀ a, 2 * P.γ a ≤ d)
    {cD : ℝ} (hcD : cD = (volume (closure Dd)).toReal / (2 * π) ^ d)
    (hC1 : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (h n) 0, mEnv (h n) (P.γ a) ω ^ 2 ≤ C * P.whJL cD h n a a)
    {Γ : Matrix (Fin q) (Fin q) ℝ} (hΓ : Γ.PosDef)
    (hW : ∀ a b, Tendsto (fun n => P.whJL cD h n a a ^ (-(1 : ℝ) / 2) * P.whJL cD h n a b *
      P.whJL cD h n b b ^ (-(1 : ℝ) / 2)) atTop (𝓝 (Γ a b)))
    [FiniteDimensional ℝ N] [MeasurableSpace N] [BorelSpace N] {H : Set N}
    (hHR' : H ⊆ P.toLocal.HR R) (hHc : IsCompact H) (hHv : Convex ℝ H) (hη₀ : P.η0 ∈ H)
    (hint : (intrinsicInterior ℝ H).Nonempty)
    (Lω : (Fin q → ℝ) → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ) {AL : ℝ} (hAL : 0 ≤ AL)
    (hLd : ∀ θ ∈ Θ, ∀ w : Fin d → ℝ, w ≠ 0 →
      HasFDerivAt (fun w' : Fin d → ℝ => P.ℓ θ P.η0 (WithLp.toLp 2 w')) (Lω θ w) w)
    (hLb : ∀ θ ∈ Θ, ∀ w : Fin d → ℝ, w ≠ 0 → ‖Lω θ w‖ ≤ AL)
    (hL0 : ∀ w : Fin d → ℝ, w ≠ 0 → ‖Lω P.θ0 w‖ ≤ AL * wN 1 ‖(WithLp.toLp 2 w : E)‖)
    (hLdiff : ∀ θ ∈ Θ, ∀ w : Fin d → ℝ, w ≠ 0 → ‖Lω θ w - Lω P.θ0 w‖ ≤
      AL * ∑ a, |θ a - P.θ0 a| * (wN (P.γ a) ‖(WithLp.toLp 2 w : E)‖ * wN 1 ‖(WithLp.toLp 2 w : E)‖))
    (hglob : ∃ c C : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ v : P3Vec q, WithLp.ofLp v ∈ (Pe).locSet ((Pe).Δn Nn x hx) Θ n →
      c * ‖v‖ ^ 2 - C ≤ ∫ ω in (Ch (h n) : Set E), (Pe).rGrid ((Pe).Δn Nn x hx) h n v ω ^ 2)
    (hH : H ⊆ P.H') (hHR : H ⊆ Metric.ball P.η0 R) {ηs : N} (hηs : ηs ∈ H) :
    let M := P1ScoreFamily.model (Pe) Nn x hx Θ Dd (P1ScoreFamily.fieldO (Pe) Nn x hx Dd)
      (P1ScoreFamily.trG (Pe) Nn x hx) (P1ScoreFamily.klG (Pe) Nn x hx) (P1ScoreFamily.klM' (Pe) Nn x hx)
    InfoAss M ∧ IdentAss M H ∧
    (∀ H₁ ∈ ({{ηs}, H} : Set (Set N)), ∀ S : ∀ n, EuclideanSpace ℝ (Fin (Nn n)) → (Fin q → ℝ) × N,
      MaxSel M.E.L (Pb M.E M.E.η₀) M.Uθ H₁ S →
      ConvP (Pb M.E M.E.η₀) (fun n ω => ‖(S n ω).1 - (M.E.Γ n M.E.η₀)⁻¹ *ᵥ M.E.Z n M.E.η₀ ω‖) ∧
      ∀ η ∈ H, ExpandsUnder M.E (fun n ω => (S n ω).1) η η ∧ AttainsAt M.E (fun n ω => (S n ω).1) η) := by
  set Dr := P1ScoreLocal.retΘ P.toLocal hΘc hΘcv hΘU (mem_of_mem_nhds hΘ)
  have hΘW : Θ ⊆ Dr.W := fun θ hθ => by
    obtain ⟨ε, hε, hm'⟩ := P1ScoreLocal.retΘ_margin P.toLocal hΘc hΘcv hΘU (mem_of_mem_nhds hΘ)
    exact hm' θ hθ θ (by simpa using hε)
  have hℓ : ∀ θ ∈ Θ, ∀ ω, (Pe).ℓ θ (Pe).η0 ω = P.ℓ θ P.η0 ω := fun θ hθ ω =>
    Dr.ℓe_eq R hR (hΘW hθ) ⟨P.η0_mem, mem_ball_self hR⟩ ω
  have hLd' : ∀ θ ∈ Θ, ∀ w : Fin d → ℝ, w ≠ 0 →
      HasFDerivAt (fun w' : Fin d → ℝ => (Pe).ℓ θ (Pe).η0 (WithLp.toLp 2 w')) (Lω θ w) w := by
    intro θ hθ w hw
    have e : (fun w' : Fin d → ℝ => (Pe).ℓ θ (Pe).η0 (WithLp.toLp 2 w')) =
        fun w' => P.ℓ θ P.η0 (WithLp.toLp 2 w') := funext fun w' => hℓ θ hθ _
    rw [e]; exact hLd θ hθ w hw
  have hgrad : ∀ n, ∀ v : P3Vec q, WithLp.ofLp v ∈ (Pe).locSet ((Pe).Δn Nn x hx) Θ n →
      ∀ y ∈ {ω : E | ω ∈ Ch (h n) ∧ 1 ≤ ‖ω‖}, _ := fun n v hv y hy =>
    (Pe).rGrid_hasFDerivAt_bound (Lω := Lω) (Θ := Θ) hΘW (mem_of_mem_nhds hΘ) hAL hLd' hLb hL0 hLdiff (hh n)
      (hh1 n) hv hy.1 (fun h0 => by have := hy.2; rw [h0, norm_zero] at this; linarith)
  exact P.cor_verify_c_main1b_env (hR := hR) (hΘc := hΘc) (hΘcv := hΘcv) (hΘU := hΘU) (hΘ := hΘ) hd hDm hDd
    hDd0 hDf Nn h m hh hh1 hm hgrid hx hxm hN1 hNt hC2 hAω hfω hfω' hgω hgω' hh0 hγd hcD hC1 hΓ hW hHR' hHc hHv
    hη₀ hint (fun n v y => (Pe).rGradE Lω ((Pe).Δn Nn x hx) h n v y)
    (C2g := AL * Real.exp (Pe).Kr * (1 + 2 * (Pe).Cℓ))
    (Eventually.of_forall fun n v hv y hy => (hgrad n v hv y hy).1.hasFDerivWithinAt)
    (Eventually.of_forall fun n v hv y hy => (hgrad n v hv y hy).2) hglob hH hHR hηs

end Main

end P1ScoreLocal'

end MLEJets.Bridge
