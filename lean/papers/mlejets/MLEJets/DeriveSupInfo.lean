import MLEJets.Bridge.ComposeLikThm
import MLEJets.HSAnalysisInfo

/-!
# `Exper.InfoUnif` from the paper's hypotheses

The uniform information approximation `X.InfoUnif η*` (`MLEJets.GaussianB`):
`sup_{‖u‖≤T} |Iₙ(u,η*)ᵢⱼ - Γₙ(η₀)ᵢⱼ| → 0`, is derived for the concrete Gaussian experiment of `C` (`IsCovExper X C`)
from the paper's hypotheses: (b) at the base point `(ϑ₀,η*)` (`thm:lk-main`(b), second display) and (c1).

* (b) at `η*` (proof in `sec:lk-proofab`): with a representation `F'` of `C` whitened at `η*`
  (`F'.WhitensCov C.Sig V'`, `F'.η₀ = η*`) satisfying the local hypotheses `F'.LocalM`, the information field is
  `Iₙ(u,η*)ₐᵦ = ½tr((I+Eᵤ)⁻¹Bₐ(u)(I+Eᵤ)⁻¹Bᵦ(u))` (`infoField_eq_rep`, from `CovData.infoField_eq`), with
  `Eᵤ = Φᵀdiag(r_{u,η*})Φ`, `Bₐ(u) = Φᵀdiag(∂_{u_a}r_{u,η*})Φ`; `‖Eᵤ‖_op → 0` ((H1)), `tr((Bₐ(u) - Dₐ)²) → 0` by (E)
  (`|∂²_u r| ≤ MₐM_b`), (F3) and (F4) (`trace_Bu_sub_D_le`, `tendsto_trace_Bu_sub_D`), `tr(Dₐ²) ≤ C` (S1), and
  the deterministic trace estimate `info_core`; uniformity in `u` comes from sequences (`unif_of_seq`).
* (c1): `Γₙ(η*) - Γₙ(η₀) → 0` (`c1_of_cov_eigen`).

## Main results

* `unif_of_seq`: convergence along all sequences in a set ⇒ uniform convergence on the set.
* `info_core`: `‖Eₙ‖_op → 0`, `tr(B₀²) ≤ C`, `tr((B - B₀)²) → 0` ⇒ `½tr(S⁻¹BₐS⁻¹Bᵦ) - ½tr(B₀ₐB₀ᵦ) → 0`, `S = I + E`.
* `FinRep.trace_Bu_sub_D_le`, `FinRep.tendsto_trace_Bu_sub_D`: the second-order (E) bound in Hilbert–Schmidt form.
* `infoField_eq_rep`: the information field in the coordinates of a representation.
* `infoUnif_of_rep`: `X.InfoUnif η*` from `F'.LocalM` at `η*`, `C.IsDeriv` and (c1).
* `infoUnif_of_paperHyps`: **`∀ η*, HypC X R η* → X.InfoUnif η*`** from `PaperHyp0 C F V` and `RepMatches X R C F`
  (the hypothesis `hinfo` of `lkB_of_paperHyps` / `likThm_of_paperHyps`).

All class 1 (no `sorry`, no `axiom`).
-/

namespace MLEJets.DeriveSup

open MeasureTheory Filter Topology Matrix Set MLEJets.Bridge GaussianLean.Skeleton.LK
open scoped Matrix.Norms.L2Operator

/-! ### Uniformity from sequences -/

/-- **Uniform convergence from convergence along sequences**: if `fₙ(uₙ) → 0` for every sequence `uₙ` in `{P}`, then
for every `ε > 0`, eventually `|fₙ| ≤ ε` on `{P}`. -/
lemma unif_of_seq {α : Type*} {P : α → Prop} {f : ℕ → α → ℝ}
    (h : ∀ u : ℕ → α, (∀ n, P (u n)) → Tendsto (fun n => f n (u n)) atTop (𝓝 0)) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ x, P x → |f n x| ≤ ε := by
  classical
  by_cases hP : ∃ x, P x
  · obtain ⟨x0, hx0⟩ := hP
    let u : ℕ → α := fun n => if hb : ∃ x, P x ∧ ε < |f n x| then hb.choose else x0
    have hu : ∀ n, P (u n) := fun n => by
      simp only [u]; split_ifs with hb
      exacts [hb.choose_spec.1, hx0]
    have ht := (h u hu).abs
    rw [abs_zero] at ht
    filter_upwards [ht.eventually (gt_mem_nhds hε)] with n hn x hx
    by_contra hc
    push Not at hc
    have hb : ∃ x, P x ∧ ε < |f n x| := ⟨x, hx, hc⟩
    have e : u n = hb.choose := by simp only [u, hb, dite_true]
    have := hb.choose_spec.2
    rw [← e] at this
    linarith
  · exact Eventually.of_forall fun n x hx => absurd ⟨x, hx⟩ hP

/-! ### The deterministic trace estimate -/

section Core

variable {m : ℕ → ℕ} {q : ℕ}

private lemma tendsto_of_abs_le' {x b : ℕ → ℝ} (hb : Tendsto b atTop (𝓝 0)) (h : ∀ᶠ n in atTop, |x n| ≤ b n) :
    Tendsto x atTop (𝓝 0) :=
  squeeze_zero_norm' (by simpa [Real.norm_eq_abs] using h) hb

/-- **The information estimate of (b)** (`sec:lk-proofab`, deterministic part): for symmetric `Eₙ`, `Bₙₐ`, `B₀ₙₐ` with
`‖Eₙ‖_op → 0`, `tr(B₀ₙₐ²) ≤ C_B` eventually and `tr((Bₙₐ - B₀ₙₐ)²) → 0`, with `S = I + Eₙ`,
`½tr(S⁻¹BₙₐS⁻¹Bₙᵦ) - ½tr(B₀ₙₐB₀ₙᵦ) → 0`. -/
theorem info_core (E : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ) (B B₀ : ∀ n, Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ)
    (hEs : ∀ n, (E n)ᵀ = E n) (hBs : ∀ n a, (B n a)ᵀ = B n a) (hB₀s : ∀ n a, (B₀ n a)ᵀ = B₀ n a)
    (hEn : Tendsto (fun n => ‖E n‖) atTop (𝓝 0)) {CB : ℝ}
    (hB₀ : ∀ᶠ n in atTop, ∀ a, (B₀ n a * B₀ n a).trace ≤ CB)
    (hBB : ∀ a, Tendsto (fun n => ((B n a - B₀ n a) * (B n a - B₀ n a)).trace) atTop (𝓝 0)) :
    ∀ a b, Tendsto (fun n => ((1 + E n)⁻¹ * B n a * (1 + E n)⁻¹ * B n b).trace / 2 -
      (B₀ n a * B₀ n b).trace / 2) atTop (𝓝 0) := by
  set Si : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ := fun n => (1 + E n)⁻¹ with hSi
  have hSis : ∀ n, (Si n)ᵀ = Si n := fun n => inv_one_add_transpose (hEs n)
  have hWs : ∀ n a, (Si n * B n a * Si n - B₀ n a)ᵀ = Si n * B n a * Si n - B₀ n a := fun n a => by
    rw [Matrix.transpose_sub, sandwich_transpose (hSis n) (hBs n a), hB₀s]
  have hhalf : ∀ᶠ n in atTop, ‖E n‖ ≤ 1 / 2 := hEn.eventually (ge_mem_nhds (by norm_num))
  have hEv : ∀ᶠ n in atTop, ‖Si n‖ ≤ 2 ∧ IsUnit (1 + E n).det := by
    filter_upwards [hhalf] with n hn
    have hH := AsymptoticStats.isHermitian_of_transpose_eq (hEs n)
    have heig : ∀ i, (1 / 2 : ℝ) ≤ 1 + hH.eigenvalues i := fun i => by
      have := (abs_le.1 ((AsymptoticStats.abs_eigenvalues_le_norm hH i).trans hn)).1
      linarith
    refine ⟨?_, isUnit_det_one_add hH (by norm_num) heig⟩
    have := norm_inv_one_add_le hH (by norm_num) heig
    norm_num at this; exact this
  -- (i)
  have hi : ∀ a, Tendsto (fun n => ((Si n * B n a * Si n - B₀ n a) * (Si n * B n a * Si n - B₀ n a)).trace)
      atTop (𝓝 0) := by
    intro a
    have hb : Tendsto (fun n => 64 * ((B n a - B₀ n a) * (B n a - B₀ n a)).trace +
        72 * |CB| * ‖E n‖ ^ 2) atTop (𝓝 0) := by
      have h := ((hBB a).const_mul 64).add ((hEn.pow 2).const_mul (72 * |CB|))
      simpa using h
    refine tendsto_of_abs_le' hb ?_
    filter_upwards [hEv, hB₀] with n ⟨hn, hu⟩ hB0n
    have hBB' : hs2 (B n a - B₀ n a) = ((B n a - B₀ n a) * (B n a - B₀ n a)).trace :=
      hs2_of_symm (by rw [Matrix.transpose_sub, hBs, hB₀s])
    have hSi2 : ‖Si n‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg (Si n)]
    have hSi4 : ‖Si n‖ ^ 2 * ‖Si n‖ ^ 2 ≤ 16 := by nlinarith [sq_nonneg ‖Si n‖]
    have hB0 : hs2 (B₀ n a) ≤ |CB| := by rw [hs2_of_symm (hB₀s n a)]; exact (hB0n a).trans (le_abs_self _)
    have hEB : hs2 (E n * B₀ n a) ≤ |CB| * ‖E n‖ ^ 2 := by
      refine (hs2_mul_left _ _).trans ?_
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right hB0 (sq_nonneg _)
    have hX1 : hs2 (Si n * (B n a - B₀ n a) * Si n) ≤ 16 * hs2 (B n a - B₀ n a) := by
      calc _ ≤ ‖Si n‖ ^ 2 * hs2 ((B n a - B₀ n a) * Si n) := by rw [Matrix.mul_assoc]; exact hs2_mul_left _ _
        _ ≤ ‖Si n‖ ^ 2 * (hs2 (B n a - B₀ n a) * ‖Si n‖ ^ 2) := by gcongr; exact hs2_mul_right _ _
        _ ≤ _ := by nlinarith [hs2_nonneg (B n a - B₀ n a)]
    have hX2 : hs2 (Si n * (E n * B₀ n a) * Si n) ≤ 16 * (|CB| * ‖E n‖ ^ 2) := by
      calc _ ≤ ‖Si n‖ ^ 2 * hs2 ((E n * B₀ n a) * Si n) := by rw [Matrix.mul_assoc]; exact hs2_mul_left _ _
        _ ≤ ‖Si n‖ ^ 2 * (hs2 (E n * B₀ n a) * ‖Si n‖ ^ 2) := by gcongr; exact hs2_mul_right _ _
        _ ≤ 16 * hs2 (E n * B₀ n a) := by nlinarith [hs2_nonneg (E n * B₀ n a)]
        _ ≤ _ := by gcongr
    have hX3 : hs2 (B₀ n a * E n * Si n) ≤ 4 * (|CB| * ‖E n‖ ^ 2) := by
      have ht : hs2 (B₀ n a * E n) = hs2 (E n * B₀ n a) := by
        rw [← hs2_transpose, Matrix.transpose_mul, hEs, hB₀s]
      calc _ ≤ hs2 (B₀ n a * E n) * ‖Si n‖ ^ 2 := hs2_mul_right _ _
        _ ≤ hs2 (B₀ n a * E n) * 4 := by gcongr; exact hs2_nonneg _
        _ ≤ _ := by rw [ht]; nlinarith [hs2_nonneg (E n * B₀ n a)]
    rw [← hs2_of_symm (hWs n a), abs_of_nonneg (hs2_nonneg _)]
    have hW := W_sub_eq (B := B n a) (B₀ := B₀ n a) hu
    rw [show Si n * B n a * Si n - B₀ n a = (1 + E n)⁻¹ * B n a * (1 + E n)⁻¹ - B₀ n a from rfl, hW]
    have hsum := (hs2_sub_le _ (B₀ n a * E n * Si n)).trans (add_le_add (mul_le_mul_of_nonneg_left (hs2_sub_le
      (Si n * (B n a - B₀ n a) * Si n) (Si n * (E n * B₀ n a) * Si n)) (by norm_num : (0 : ℝ) ≤ 2)) le_rfl)
    refine hsum.trans ?_
    rw [hBB'] at hX1
    nlinarith [hX1, hX2, hX3]
  -- (iii)
  intro a b
  have hb : Tendsto (fun n => (√(((Si n * B n a * Si n - B₀ n a) * (Si n * B n a * Si n - B₀ n a)).trace)
      * √(2 * CB + 2 * ((B n b - B₀ n b) * (B n b - B₀ n b)).trace) +
      √CB * √(((B n b - B₀ n b) * (B n b - B₀ n b)).trace)) / 2) atTop (𝓝 0) := by
    have h1 := ((hi a).sqrt).mul (((hBB b).const_mul 2).const_add (2 * CB)).sqrt
    have h2 := ((hBB b).sqrt).const_mul √CB
    simpa using (h1.add h2).div_const 2
  refine tendsto_of_abs_le' hb ?_
  filter_upwards [hB₀] with n hB0n
  have hBBs : (B n b - B₀ n b)ᵀ = B n b - B₀ n b := by rw [Matrix.transpose_sub, hBs, hB₀s]
  have e : (Si n * B n a * Si n * B n b).trace - (B₀ n a * B₀ n b).trace =
      ((Si n * B n a * Si n - B₀ n a) * B n b).trace + (B₀ n a * (B n b - B₀ n b)).trace := by
    rw [Matrix.sub_mul, Matrix.mul_sub, trace_sub, trace_sub]; ring
  have hBb : hs2 (B n b) ≤ 2 * CB + 2 * ((B n b - B₀ n b) * (B n b - B₀ n b)).trace := by
    have := hs2_add_le (B₀ n b) (B n b - B₀ n b)
    rw [add_sub_cancel, hs2_of_symm (hB₀s n b), hs2_of_symm hBBs] at this
    linarith [hB0n b]
  rw [← sub_div, abs_div, abs_two, e]
  gcongr
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (abs_trace_mul_le_hs2 (hWs n a) (hBs n b)).trans ?_
    rw [hs2_of_symm (hWs n a)]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hBb) (Real.sqrt_nonneg _)
  · refine (abs_trace_mul_le_hs2 (hB₀s n a) hBBs).trans ?_
    rw [hs2_of_symm (hB₀s n a), hs2_of_symm hBBs]
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hB0n a)) (Real.sqrt_nonneg _)

end Core

/-! ### The second-order (E) bound in Hilbert–Schmidt form -/

section Symbol

set_option linter.unusedSectionVars false

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {m : ℕ → ℕ} (F : FinRep q N m)

/-- The derivative matrices at `(u, η₀)`: `Bₐ(u) = Φᵀdiag(∂_{u_a}r_{u,η₀})Φ` (`Bₐ(0) = Dₐ`). -/
noncomputable def repBu (n : ℕ) (a : Fin q) (u : Fin q → ℝ) : Matrix (Fin (m n)) (Fin (m n)) ℝ :=
  symMat (F.Φ n) (F.dr n a u F.η₀)

lemma repBu_symm (n : ℕ) (a : Fin q) (u : Fin q → ℝ) : (repBu F n a u)ᵀ = repBu F n a u := symMat_transpose _ _

lemma repBu_zero (n : ℕ) (a : Fin q) : repBu F n a 0 = F.D n a := rfl

/-- **Symbol bound of the first derivative along a segment**: if (E) holds at `(tu, η₀)`, `t ∈ [0,1]`, then
`|∂_{u_a}r_{u,η₀} - ∂_{u_a}r_{0,η₀}| ≤ ‖u‖ Mₐ ∑_b M_b` at every frequency. -/
theorem abs_dr_sub_le (n : ℕ) (u : Fin q → ℝ) (hE : ∀ t ∈ Icc (0 : ℝ) 1, F.Ept n (t • u) F.η₀)
    (a : Fin q) (j : Fin (F.K n)) :
    |F.dr n a u F.η₀ j - F.dr n a 0 F.η₀ j| ≤ ‖u‖ * (F.M n a j * ∑ b, F.M n b j) := by
  set ψ : ℝ → ℝ := fun t => F.Dr n (t • u) F.η₀ j (Pi.single a 1)
  have hl : ∀ t : ℝ, HasDerivAt (fun t : ℝ => t • u) u t := fun t => by
    simpa using (hasDerivAt_id t).smul_const u
  have hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt ψ (F.D2r n a (t • u) F.η₀ j u) (Icc 0 1) t := fun t ht => by
    have h := ((hE t ht j).2.1 a).comp_hasDerivAt t (hl t)
    exact (h : HasDerivAt ψ _ t).hasDerivWithinAt
  have hb : ∀ t ∈ Ico (0 : ℝ) 1, ‖F.D2r n a (t • u) F.η₀ j u‖ ≤ ‖u‖ * (F.M n a j * ∑ b, F.M n b j) := by
    intro t ht
    have hB := (hE t (Ico_subset_Icc_self ht) j).2.2.2
    rw [Real.norm_eq_abs, clm_apply_eq_sum, Finset.mul_sum, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
    rw [abs_mul]
    exact mul_le_mul (norm_le_pi_norm u b) (hB a b) (abs_nonneg _) (norm_nonneg _)
  have := norm_image_sub_le_of_norm_deriv_le_segment' hd hb 1 (right_mem_Icc.2 zero_le_one)
  simpa [ψ, FinRep.dr, Real.norm_eq_abs] using this

/-- **`lem:lk-bounds`(ii)-type bound** (second derivatives of (E) and (F3)): under (E) on the segment `[0,u]` at `η₀`
and the Bessel bound at `n`, `tr((Bₐ(u) - Dₐ)²) ≤ ‖u‖² q ∑_b ∑ⱼ Mₐ²M_b² μ`. -/
theorem trace_Bu_sub_D_le (n : ℕ) (u : Fin q → ℝ) (hE : ∀ t ∈ Icc (0 : ℝ) 1, F.Ept n (t • u) F.η₀)
    (hF3 : ∀ g : Fin (F.K n) → ℝ,
      ((diagonal g * F.Φ n)ᵀ * (diagonal g * F.Φ n)).trace ≤ ∑ j, g j ^ 2 * F.μ n j)
    (hM : ∀ a j, 0 ≤ F.M n a j) (a : Fin q) :
    ((repBu F n a u - F.D n a) * (repBu F n a u - F.D n a)).trace ≤
      ‖u‖ ^ 2 * q * ∑ b, ∑ j, F.M n a j ^ 2 * F.M n b j ^ 2 * F.μ n j := by
  set g : Fin (F.K n) → ℝ := fun j => F.dr n a u F.η₀ j - F.dr n a 0 F.η₀ j
  have hBg : repBu F n a u - F.D n a = symMat (F.Φ n) g := by
    rw [repBu, FinRep.D, ← symMat_sub]; rfl
  rw [hBg]
  refine (trace_symMat_sq_le _ (F.Φ_iso n) g).trans ((hF3 g).trans ?_)
  have hμ : ∀ j, 0 ≤ F.μ n j := fun j => (specW_nonneg _ j).trans (F.specW_le_μ_of_F3 hF3 j)
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have h1 := abs_dr_sub_le F n u hE a j
  have hs := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun b => F.M n b j)
  simp only [Finset.card_univ, Fintype.card_fin] at hs
  have hg2 : g j ^ 2 ≤ ‖u‖ ^ 2 * F.M n a j ^ 2 * (q * ∑ b, F.M n b j ^ 2) := by
    have h0 : 0 ≤ ‖u‖ * (F.M n a j * ∑ b, F.M n b j) :=
      mul_nonneg (norm_nonneg _) (mul_nonneg (hM a j) (Finset.sum_nonneg fun b _ => hM b j))
    have := pow_le_pow_left₀ (abs_nonneg _) h1 2
    rw [sq_abs] at this
    calc g j ^ 2 ≤ (‖u‖ * (F.M n a j * ∑ b, F.M n b j)) ^ 2 := this
      _ = ‖u‖ ^ 2 * F.M n a j ^ 2 * (∑ b, F.M n b j) ^ 2 := by ring
      _ ≤ _ := by gcongr
  calc g j ^ 2 * F.μ n j ≤ ‖u‖ ^ 2 * F.M n a j ^ 2 * (q * ∑ b, F.M n b j ^ 2) * F.μ n j :=
        mul_le_mul_of_nonneg_right hg2 (hμ j)
    _ = _ := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun b _ => by ring

/-- **`tr((Bₐ(uₙ) - Dₐ)²) → 0`** for bounded `uₙ`, under the local hypotheses ((E) on balls, (F3), (F4):
`∑ⱼMₐ²M_b²μ ≤ ½∑ⱼ(Mₐ⁴ + M_b⁴)μ → 0`). -/
theorem tendsto_trace_Bu_sub_D (hL : F.LocalM) (u : ℕ → Fin q → ℝ) {T : ℝ} (hu : ∀ n, ‖u n‖ ≤ T) (a : Fin q) :
    Tendsto (fun n => ((repBu F n a (u n) - F.D n a) * (repBu F n a (u n) - F.D n a)).trace) atTop (𝓝 0) := by
  obtain ⟨-, h3, h4, hE⟩ := hL
  have hT : 0 ≤ T := (norm_nonneg _).trans (hu 0)
  have h4' : ∀ b, Tendsto (fun n => ∑ j, (F.M n a j ^ 4 + F.M n b j ^ 4) / 2 * F.μ n j) atTop (𝓝 0) := by
    intro b
    have := ((h4.2.2.1 a).add (h4.2.2.1 b)).div_const 2
    simp only [zero_add, zero_div] at this
    refine this.congr fun n => ?_
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hb : Tendsto (fun n => T ^ 2 * q * ∑ b, ∑ j, (F.M n a j ^ 4 + F.M n b j ^ 4) / 2 * F.μ n j) atTop
      (𝓝 0) := by
    simpa using (tendsto_finsetSum Finset.univ fun b _ => h4' b).const_mul (T ^ 2 * q)
  refine squeeze_zero' ?_ ?_ hb
  · exact Eventually.of_forall fun n => AsymptoticStats.trace_mul_self_nonneg
      (AsymptoticStats.isHermitian_of_transpose_eq (by rw [Matrix.transpose_sub, repBu_symm, FinRep.D_symm]))
  filter_upwards [h3, hE T] with n h3n hEn
  have hμ : ∀ j, 0 ≤ F.μ n j := fun j => (specW_nonneg _ j).trans (F.specW_le_μ_of_F3 (fun g => (h3n g).1) j)
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, F.Ept n (t • u n) F.η₀ := fun t ht => by
    refine hEn _ ?_ F.η₀ rfl
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    nlinarith [ht.2, norm_nonneg (u n), hu n]
  refine (trace_Bu_sub_D_le F n (u n) hseg (fun g => (h3n g).1) (h4.1 n) a).trans ?_
  have hu2 : ‖u n‖ ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hu n) 2
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hs : ∑ b, ∑ j, F.M n a j ^ 2 * F.M n b j ^ 2 * F.μ n j ≤
      ∑ b, ∑ j, (F.M n a j ^ 4 + F.M n b j ^ 4) / 2 * F.μ n j :=
    Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (F.M n a j ^ 2 - F.M n b j ^ 2)]) (hμ j)
  have hs0 : 0 ≤ ∑ b, ∑ j, F.M n a j ^ 2 * F.M n b j ^ 2 * F.μ n j :=
    Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun j _ => mul_nonneg (by positivity) (hμ j)
  calc ‖u n‖ ^ 2 * q * ∑ b, ∑ j, F.M n a j ^ 2 * F.M n b j ^ 2 * F.μ n j
      ≤ T ^ 2 * q * ∑ b, ∑ j, F.M n a j ^ 2 * F.M n b j ^ 2 * F.μ n j := by gcongr
    _ ≤ _ := by gcongr

end Symbol


/-! ### The information field in the coordinates of a representation -/

section Info

set_option linter.unusedSectionVars false

/-- A compression as a combination of the compressions of the unit symbols. -/
lemma symMat_eq_sum {K k : ℕ} (Φ : Matrix (Fin K) (Fin k) ℝ) (g : Fin K → ℝ) :
    symMat Φ g = ∑ j, g j • symMat Φ (Pi.single j 1) := by
  rw [← symMat_lincomb]
  congr 1
  funext j
  simp [Pi.single_apply]

/-- **Directional derivative of a represented covariance**: if `Σ(v) = V(I + Φᵀdiag(r(v))Φ)Vᵀ` for all `v` and each
`v ↦ r(v)ⱼ` has Fréchet derivative `Drⱼ` at `u`, then `t ↦ Σ(u + teₐ)` has derivative `VΦᵀdiag(Drⱼ eₐ)ΦVᵀ` at `0`
(spectral norm on matrices). -/
lemma hasDerivAt_sig_dir {k K q : ℕ} (V : Matrix (Fin k) (Fin k) ℝ) (Φ : Matrix (Fin K) (Fin k) ℝ)
    (Sig : (Fin q → ℝ) → Matrix (Fin k) (Fin k) ℝ) (r : (Fin q → ℝ) → Fin K → ℝ)
    (Dr : Fin K → ((Fin q → ℝ) →L[ℝ] ℝ)) (u : Fin q → ℝ) (a : Fin q)
    (hrep : ∀ v, Sig v = V * (1 + symMat Φ (r v)) * Vᵀ) (hr : ∀ j, HasFDerivAt (fun v => r v j) (Dr j) u) :
    HasDerivAt (fun t : ℝ => Sig (u + t • Pi.single a 1))
      (V * symMat Φ (fun j => Dr j (Pi.single a 1)) * Vᵀ) 0 := by
  let L : Matrix (Fin k) (Fin k) ℝ →ₗ[ℝ] Matrix (Fin k) (Fin k) ℝ :=
    (LinearMap.mulRight ℝ Vᵀ).comp (LinearMap.mulLeft ℝ V)
  have hj : ∀ j, HasDerivAt (fun t : ℝ => r (u + t • Pi.single a 1) j) (Dr j (Pi.single a 1)) 0 := fun j => by
    have := (hr j).comp_hasDerivAt_of_eq (x := (0 : ℝ))
      (((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single a (1 : ℝ))).const_add u) (by simp)
    rw [one_smul] at this
    exact this
  have hs : HasDerivAt (fun t : ℝ => (1 : Matrix (Fin k) (Fin k) ℝ) +
      ∑ j, r (u + t • Pi.single a 1) j • symMat Φ (Pi.single j 1))
      (∑ j, Dr j (Pi.single a 1) • symMat Φ (Pi.single j 1)) 0 :=
    (HasDerivAt.fun_sum fun j _ => (hj j).smul_const (symMat Φ (Pi.single j 1))).const_add _
  have h := (LinearMap.toContinuousLinearMap L).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hs
  have e1 : ((LinearMap.toContinuousLinearMap L) ∘ fun t : ℝ => (1 : Matrix (Fin k) (Fin k) ℝ) +
      ∑ j, r (u + t • Pi.single a 1) j • symMat Φ (Pi.single j 1)) = fun t => Sig (u + t • Pi.single a 1) := by
    funext t
    simp only [Function.comp_apply, LinearMap.coe_toContinuousLinearMap', L, LinearMap.coe_comp,
      LinearMap.mulLeft_apply, LinearMap.mulRight_apply, hrep, ← symMat_eq_sum]
  rw [e1] at h
  convert h using 1
  simp only [LinearMap.coe_toContinuousLinearMap', L, LinearMap.coe_comp, Function.comp_apply,
    LinearMap.mulLeft_apply, LinearMap.mulRight_apply, ← symMat_eq_sum]

/-- `tr((VSVᵀ)⁻¹(VBVᵀ)(VSVᵀ)⁻¹(VB'Vᵀ)) = tr(S⁻¹BS⁻¹B')` for invertible `V`. -/
lemma trace_congr_inv {k : ℕ} {V : Matrix (Fin k) (Fin k) ℝ} (hV : IsUnit V.det) (S B B' : Matrix (Fin k) (Fin k) ℝ) :
    ((V * S * Vᵀ)⁻¹ * (V * B * Vᵀ) * (V * S * Vᵀ)⁻¹ * (V * B' * Vᵀ)).trace = (S⁻¹ * B * S⁻¹ * B').trace := by
  have hVt : IsUnit Vᵀ.det := by rwa [det_transpose]
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev]
  simp only [Matrix.mul_assoc]
  rw [nonsing_inv_mul_cancel_left _ _ hV, mul_nonsing_inv_cancel_left _ _ hVt, nonsing_inv_mul_cancel_left _ _ hV,
    Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]
  rw [mul_nonsing_inv _ hVt, Matrix.mul_one]

variable {m : ℕ → ℕ} {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N]

/-- A whitening representation gives `Σₙ(u,η₀') = Vₙ(I + Φᵀdiag(r_u)Φ)Vₙᵀ` at the base point `η₀' = F.η₀`. -/
lemma sig_eq_of_whitens {Sig : ∀ n, (Fin q → ℝ) → N → Matrix (Fin (m n)) (Fin (m n)) ℝ}
    {F : FinRep q N m} {V : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ} (hW : F.WhitensCov Sig V) (n : ℕ)
    (u : Fin q → ℝ) : Sig n u F.η₀ = V n * (1 + F.E n u) * (V n)ᵀ := by
  rw [FinRep.E, ← (hW n).2.2 u F.η₀]
  simpa using (conj_cancel (B := 1) (hW n).1 (Sig n u F.η₀)).symm

/-- **The information field in the coordinates of a representation**: if `F` represents `C` at its base point
(`F.WhitensCov C.Sig V`) and (E) holds at `(u, F.η₀)`, then
`Iₙ(u,F.η₀)ₐᵦ = ½tr((I+Eᵤ)⁻¹Bₐ(u)(I+Eᵤ)⁻¹Bᵦ(u))`. -/
theorem infoField_eq_rep (C : CovData m q N) {F : FinRep q N m} {V : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ}
    (hW : F.WhitensCov C.Sig V) {n : ℕ} {u : Fin q → ℝ} (hE : F.Ept n u F.η₀) (a b : Fin q) :
    C.infoField n u F.η₀ a b =
      ((1 + F.E n u)⁻¹ * repBu F n a u * (1 + F.E n u)⁻¹ * repBu F n b u).trace / 2 := by
  have hd : ∀ a, HasDerivAt (fun t : ℝ => C.Sig n (u + t • Pi.single a 1) F.η₀)
      (V n * repBu F n a u * (V n)ᵀ) 0 := fun a =>
    hasDerivAt_sig_dir (V n) (F.Φ n) (fun v => C.Sig n v F.η₀) (fun v => F.r n v F.η₀) (F.Dr n u F.η₀) u a
      (fun v => sig_eq_of_whitens hW n v) fun j => (hE j).1
  rw [C.infoField_eq n u F.η₀ _ hd, of_apply, sig_eq_of_whitens hW n u, trace_congr_inv (hW n).1]

/-- At `u = 0` the information field is `Γₙ(η)` when `Σ'` are the derivatives (`C.IsDeriv`). -/
lemma infoField_zero (C : CovData m q N) (hd : C.IsDeriv) (n : ℕ) (η : N) : C.infoField n 0 η = C.info n η := by
  rw [C.infoField_eq n 0 η (C.dSig n η) fun a => by simpa using hd n η a]
  rfl

end Info


/-! ### `InfoUnif` -/

section Unif

variable {m : ℕ → ℕ} {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N]
  {X : Exper (fun n => EuclideanSpace ℝ (Fin (m n))) q N} {C : CovData m q N}

/-- **(b) at the base point `η*`, information part, uniformly on balls**: if `F` represents `C` whitened at
`F.η₀ = η*` and satisfies the local hypotheses, and `Σ'` are the derivatives, then for every `T`, `ε > 0`, eventually
`|Iₙ(u,η*)ᵢⱼ - Γₙ(η*)ᵢⱼ| ≤ ε` for `‖u‖ ≤ T`. -/
theorem infoField_sub_info_unif (hX : IsCovExper X C) (hd : C.IsDeriv) {F : FinRep q N m}
    {V : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ} (hW : F.WhitensCov C.Sig V) (hL : F.LocalM) (T ε : ℝ)
    (hε : 0 < ε) (i j : Fin q) :
    ∀ᶠ n in atTop, ∀ u : Fin q → ℝ, ‖u‖ ≤ T → |X.I n u F.η₀ i j - X.Γ n F.η₀ i j| ≤ ε := by
  obtain ⟨CB, hCB⟩ := F.trace_D_sq_le hL.2.1 hL.2.2.1 (hL.2.2.2 0)
  refine unif_of_seq (P := fun u : Fin q → ℝ => ‖u‖ ≤ T)
    (f := fun n u => X.I n u F.η₀ i j - X.Γ n F.η₀ i j) (fun u hu => ?_) ε hε
  have hcore := info_core (fun n => F.E n (u n)) (fun n a => repBu F n a (u n)) F.D (fun n => F.E_symm n (u n))
    (fun n a => repBu_symm F n a (u n)) F.D_symm (F.H1 hL u ⟨T, hu⟩) hCB
    (fun a => tendsto_trace_Bu_sub_D F hL u hu a) i j
  refine hcore.congr' ?_
  have hT : 0 ≤ T := (norm_nonneg _).trans (hu 0)
  filter_upwards [hL.2.2.2 T] with n hn
  have hEu := hn (u n) (mem_closedBall_zero_iff.2 (hu n)) F.η₀ rfl
  have hE0 := hn 0 (mem_closedBall_zero_iff.2 (by simpa using hT)) F.η₀ rfl
  rw [hX.I_eq, hX.Γ_eq, ← infoField_zero C hd, infoField_eq_rep C hW hEu, infoField_eq_rep C hW hE0, F.E_zero]
  simp [repBu_zero]

/-- **`Exper.InfoUnif` from a representation at `η*` and (c1)**: `|Iₙ(u,η*) - Γₙ(η₀)| ≤ |Iₙ(u,η*) - Γₙ(η*)| +
|Γₙ(η*) - Γₙ(η₀)|`, the first uniformly small on balls (`infoField_sub_info_unif`), the second by (c1). -/
theorem infoUnif_of_rep (hX : IsCovExper X C) (hd : C.IsDeriv) {ηs : N} {F : FinRep q N m}
    {V : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ} (hη : F.η₀ = ηs) (hW : F.WhitensCov C.Sig V) (hL : F.LocalM)
    (hc1 : ∀ i j, Tendsto (fun n => X.Γ n ηs i j - X.Γ n X.η₀ i j) atTop (𝓝 0)) : X.InfoUnif ηs := by
  subst hη
  intro T ε hε
  have h1 : ∀ᶠ n in atTop, ∀ i j, ∀ u : Fin q → ℝ, ‖u‖ ≤ T → |X.I n u F.η₀ i j - X.Γ n F.η₀ i j| ≤ ε / 2 :=
    eventually_all.2 fun i => eventually_all.2 fun j =>
      infoField_sub_info_unif hX hd hW hL T (ε / 2) (by linarith) i j
  have h2 : ∀ᶠ n in atTop, ∀ i j, |X.Γ n F.η₀ i j - X.Γ n X.η₀ i j| ≤ ε / 2 :=
    eventually_all.2 fun i => eventually_all.2 fun j => by
      have := (hc1 i j).abs
      rw [abs_zero] at this
      exact this.eventually (ge_mem_nhds (by linarith))
  filter_upwards [h1, h2] with n hn1 hn2 u hu i j
  have := abs_sub_le (X.I n u F.η₀ i j) (X.Γ n F.η₀ i j) (X.Γ n X.η₀ i j)
  linarith [hn1 i j u hu, hn2 i j]

/-- **`hinfo` from the paper's hypotheses**: under `PaperHyp0 C F V` and the link `RepMatches X R C F`, the
skeleton's hypotheses of (c) at `η*` (`HypC X R η*`) give the uniform information approximation `X.InfoUnif η*`
((B) at `η*` through `RepMatches.bpt` for (b) at `η*`, and (c1) through `c1_of_cov_eigen`). This discharges the
named hypothesis `hinfo` of `lkB_of_paperHyps` and of the `_paper` theorems. -/
theorem infoUnif_of_paperHyps {d : ℕ} {F : FinRep q N m} {V : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ}
    {R : Rep q N d} (hX : IsCovExper X C) (h0 : PaperHyp0 C F V) (hM : RepMatches X R C F) :
    ∀ ηs, HypC X R ηs → X.InfoUnif ηs := by
  intro ηs hH
  have hP := hcond_of_repMatches hM (h0.η₀_eq.trans hX.η₀_eq.symm) ηs hH
  obtain ⟨F', V', hη', hW', hL'⟩ := hP.repB
  exact infoUnif_of_rep hX h0.deriv hη' hW' hL'
    (c1_of_cov_eigen hX (gaussCond0_of_paperHyps h0) (nuisCondEigen_of_paperHyps h0 hP) R hH)

end Unif


end MLEJets.DeriveSup
