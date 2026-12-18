import MLEJets.Bridge.ComposeP3
import MLEJets.Bridge.RepMatConcl

/-!
# Entry lemmas of the Part 3 consumers over `RepMatConcl` (FinRep fix, step 3b)

The consumers of `P3PaperHyp0` / `P3PaperHypNuis` use the finite representation `F` only through
`lanCond_of_rep_gen` (part (a)) and `nuisConds_of_rep_gen` (part (c)), whose proofs use only the conclusions of
`conditions_a_of_hyps` / `conditions_c_of_hyps` and the whitening equation. Here both are restated over the
matrix-level record `RepMatConcl` (proved from the paper's `L²(C_h)` representation by `L2Rep.repMatConcl` and, for
the concrete model, by `P3FoldModelAB.repMatConcl_of_paper`):

* `lanCond_of_conj_rm`, `lanCond_of_rep_rm`: (H1)–(H3), `‖Dₐ‖ → 0` for `BΣ(u)Bᵀ - I`, `BΣ'ₐBᵀ`;
* `tendsto_hs2_inv_mul_sub`: the `W`-invariant information limit `tr((S⁻¹B - D)ᵀ(S⁻¹B - D)) → 0` from the (c1)
  limit, the spectral bound and `tr(E_{0,η}²) ≤ C_E` (the FinRep proof used `tr((B - D)²) → 0` instead);
* `nuisConds_of_conj_rm`, `nuisConds_of_rep_rm`: the conclusions of `nuisConds_of_rep_gen`;
* `P3PaperHyp0L2`, `P3PaperHypNuisL2`: `P3PaperHyp0`, `P3PaperHypNuis` with `FinRep` replaced by `RepMatConcl` and
  the whitening equations; `p3GaussCond0_of_repMat`, `p3GaussianNearEigen_of_repMat`, `p3LkMain_c_of_repMat`.
-/

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton
open AsymptoticStats (gRem)
open scoped Matrix.Norms.L2Operator

set_option linter.unusedSectionVars false

section Generic

variable {q : ℕ} {N : Type*} {m : ℕ → ℕ}
  {E : ∀ n, (Fin q → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ} {D : ∀ n, Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ}
  {Eη : ∀ n, N → Matrix (Fin (m n)) (Fin (m n)) ℝ} {B : ∀ n, Fin q → N → Matrix (Fin (m n)) (Fin (m n)) ℝ}
  {H : Set N}

/-- **Part (a) transfer over `RepMatConcl`** (as `lanCond_of_conj`). -/
theorem lanCond_of_conj_rm (hR : RepMatConcl E D Eη B H) (Q : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ)
    (hQ : ∀ n, IsOrth (Q n)) {E' : ∀ n, (Fin q → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ}
    {D' : ∀ n, Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ} (hE : ∀ n u, E' n u = cj (Q n) (E n u))
    (hD : ∀ᶠ n in atTop, ∀ a, D' n a = cj (Q n) (D n a)) :
    LANCond E' D' ∧ ∀ a, Tendsto (fun n => ‖D' n a‖) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := hR.H3
  refine ⟨⟨fun u hu => ?_, fun u hu => ?_, ?_⟩, fun a => ?_⟩
  · exact squeeze_zero (fun n => norm_nonneg _) (fun n => by rw [hE]; exact norm_cj_le (hQ n) _) (hR.H1 u hu)
  · refine (hR.H2 u hu).congr' ?_
    filter_upwards [hD] with n hn
    have e : gRem E' D' n (u n) = cj (Q n) (gRem E D n (u n)) := by
      simp only [gRem, AsymptoticStats.gLin, hE, hn, ← cj_smul, ← cj_sum, ← cj_sub]
    rw [e, trace_mul_self_cj (hQ n)]
  · refine FinRep.exists_forall_le_of_eventually (fun n a => (D' n a * D' n a).trace) ⟨C, ?_⟩
    filter_upwards [hD] with n hn a
    rw [hn, trace_mul_self_cj (hQ n)]
    exact hC n a
  · refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_ (hR.normD a)
    filter_upwards [hD] with n hn
    rw [hn]; exact norm_cj_le (hQ n) _

/-- **Part (a) conditions from `RepMatConcl` and the whitening equation** (as `lanCond_of_rep_gen`): if
`VₙVₙᵀ = Σₙ(0)`, `Vₙ⁻¹Σₙ(u)Vₙ⁻ᵀ = I + Eₙ(u)` and (eventually) `Vₙ⁻¹Σ'ₐVₙ⁻ᵀ = Dₙₐ`, then for any whitening
`Bₙ` (`BₙΣₙ(0)Bₙᵀ = I`), `BΣ(u)Bᵀ - I`, `BΣ'ₐBᵀ` satisfy (H1)–(H3) and `‖BΣ'ₐBᵀ‖ → 0`. -/
theorem lanCond_of_rep_rm (hR : RepMatConcl E D Eη B H)
    (Sig : ∀ n, (Fin q → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ)
    (dS : ∀ n, Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ) (V Bw : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ)
    (hV : ∀ n, IsUnit (V n).det ∧ V n * (V n)ᵀ = Sig n 0)
    (hrep : ∀ n u, (V n)⁻¹ * Sig n u * ((V n)⁻¹)ᵀ = 1 + E n u)
    (hrepD : ∀ᶠ n in atTop, ∀ a, (V n)⁻¹ * dS n a * ((V n)⁻¹)ᵀ = D n a)
    (hB : ∀ n, Bw n * Sig n 0 * (Bw n)ᵀ = 1) :
    LANCond (fun n u => Bw n * Sig n u * (Bw n)ᵀ - 1) (fun n a => Bw n * dS n a * (Bw n)ᵀ) ∧
      ∀ a, Tendsto (fun n => ‖Bw n * dS n a * (Bw n)ᵀ‖) atTop (𝓝 0) := by
  have hQ : ∀ n, IsOrth (Bw n * V n) := fun n => isOrth_whiten (hB n) (hV n).2
  refine lanCond_of_conj_rm hR (fun n => Bw n * V n) hQ (fun n u => ?_) ?_
  · show Bw n * Sig n u * (Bw n)ᵀ - 1 = cj _ (E n u)
    rw [show E n u = (V n)⁻¹ * Sig n u * ((V n)⁻¹)ᵀ - 1 by rw [hrep]; abel, cj_sub,
      cj_one (hQ n), cj, conj_cancel (hV n).1]
  · filter_upwards [hrepD] with n hn a
    show Bw n * dS n a * (Bw n)ᵀ = cj _ (D n a)
    rw [← hn a, cj, conj_cancel (hV n).1]

/-- **The `W`-invariant information limit from `RepMatConcl`**: with `S = I + E_{0,η}`,
`tr((S⁻¹Bₐ - Dₐ)ᵀ(S⁻¹Bₐ - Dₐ)) → 0`, from `S⁻¹B - D = (S⁻¹BS⁻¹ - D)S + DE`, the (c1) limit, `‖E‖² ≤ tr(E²) ≤ C_E`
and `‖Dₐ‖ → 0`. -/
theorem tendsto_hs2_inv_mul_sub (hR : RepMatConcl E D Eη B H) {η : N} (hη : η ∈ H) (a : Fin q) :
    Tendsto (fun n => hs2 ((1 + Eη n η)⁻¹ * B n a η - D n a)) atTop (𝓝 0) := by
  obtain ⟨CE, hCE⟩ := hR.trEη η hη
  set X : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ := fun n =>
    (1 + Eη n η)⁻¹ * B n a η * (1 + Eη n η)⁻¹ - D n a
  have hXs : ∀ n, (X n)ᵀ = X n := fun n => by
    have hS : (1 + Eη n η)ᵀ = 1 + Eη n η := by rw [transpose_add, transpose_one, hR.Eη_symm]
    simp only [X, transpose_sub, Matrix.transpose_mul, transpose_nonsing_inv, hS, hR.B_symm, hR.D_symm,
      Matrix.mul_assoc]
  have hX : Tendsto (fun n => hs2 (X n)) atTop (𝓝 0) :=
    (hR.c1 η hη a).congr fun n => (hs2_of_symm (hXs n)).symm
  have hbound : Tendsto (fun n => 2 * (2 * hs2 (X n) + 2 * (hs2 (X n) * |CE|)) +
      2 * (‖D n a‖ ^ 2 * |CE|)) atTop (𝓝 0) := by
    have := ((hX.const_mul 2).add ((hX.mul_const |CE|).const_mul 2)).const_mul 2 |>.add
      (((hR.normD a).pow 2).mul_const |CE| |>.const_mul 2)
    simpa using this
  obtain ⟨c, C, hc, hev⟩ := hR.spec η hη
  refine squeeze_zero' (Eventually.of_forall fun n => hs2_nonneg _) ?_ hbound
  filter_upwards [hCE, hev] with n hCEn hevn
  set Em := Eη n η
  have hEh : Em.IsHermitian := AsymptoticStats.isHermitian_of_transpose_eq (hR.Eη_symm n η)
  have hU : IsUnit (1 + Em).det := by
    have := isUnit_det_one_add (E := Em) (AsymptoticStats.isHermitian_of_transpose_eq (hR.Eη_symm n η)) hc
      (fun i => (hevn i).1)
    exact this
  have hY : (1 + Em)⁻¹ * B n a η - D n a = (X n + X n * Em) - (-(D n a * Em)) := by
    have h1 : (1 + Em)⁻¹ * B n a η * (1 + Em)⁻¹ * (1 + Em) = (1 + Em)⁻¹ * B n a η := by
      rw [Matrix.mul_assoc _ (1 + Em)⁻¹, nonsing_inv_mul _ hU, Matrix.mul_one]
    have h2 : X n + X n * Em = X n * (1 + Em) := by rw [Matrix.mul_add, Matrix.mul_one]
    rw [h2]
    show _ = ((1 + Em)⁻¹ * B n a η * (1 + Em)⁻¹ - D n a) * (1 + Em) - -(D n a * Em)
    rw [Matrix.sub_mul, h1, Matrix.mul_add, Matrix.mul_one]
    abel
  have hEn : ‖Em‖ ^ 2 ≤ |CE| :=
    (AsymptoticStats.norm_sq_le_trace_mul_self (hR.Eη_symm n η)).trans (hCEn.trans (le_abs_self _))
  have hXE : hs2 (X n * Em) ≤ hs2 (X n) * |CE| :=
    (hs2_mul_right _ _).trans (mul_le_mul_of_nonneg_left hEn (hs2_nonneg _))
  have hDE : hs2 (D n a * Em) ≤ ‖D n a‖ ^ 2 * |CE| := by
    refine (hs2_mul_left _ _).trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
    rw [hs2_of_symm (hR.Eη_symm n η)]
    exact hCEn.trans (le_abs_self _)
  have hsum : hs2 (X n + X n * Em) ≤ 2 * hs2 (X n) + 2 * hs2 (X n * Em) := by
    have := hs2_sub_le (X n) (-(X n * Em))
    rwa [sub_neg_eq_add, hs2_neg] at this
  rw [hY]
  refine (hs2_sub_le _ _).trans ?_
  rw [hs2_neg]
  nlinarith [hs2_nonneg (X n), hs2_nonneg (X n * Em), hs2_nonneg (D n a * Em)]

/-- **Part (c) transfer over `RepMatConcl`** (as `nuisConds_of_conj`, same conclusion). -/
theorem nuisConds_of_conj_rm (hR : RepMatConcl E D Eη B H) {η : N} (hη : η ∈ H)
    (Q : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ) (hQ : ∀ n, IsOrth (Q n))
    (W : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ) (D' D'' : ∀ n, Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ)
    (hW : ∀ n, IsUnit (W n).det) (hS : ∀ n, W n * (W n)ᵀ = cj (Q n) (1 + Eη n η))
    (hB : ∀ᶠ n in atTop, ∀ a, W n * D' n a * (W n)ᵀ = cj (Q n) (B n a η))
    (hD : ∀ᶠ n in atTop, ∀ a, D'' n a = cj (Q n) (D n a)) :
    (∃ c₁ C₁ : ℝ, 0 < c₁ ∧ ∀ᶠ n in atTop, ∀ x : Fin (m n) → ℝ,
      c₁ * (x ⬝ᵥ x) ≤ x ⬝ᵥ ((W n * (W n)ᵀ) *ᵥ x) ∧ x ⬝ᵥ ((W n * (W n)ᵀ) *ᵥ x) ≤ C₁ * (x ⬝ᵥ x)) ∧
    (∃ C' : ℝ, ∀ᶠ n in atTop, ((W n * (W n)ᵀ - 1) * (W n * (W n)ᵀ - 1)).trace ≤ C') ∧
    (∀ a, Tendsto (fun n => ((((W n)⁻¹)ᵀ * D' n a * (W n)⁻¹ - D'' n a) *
      (((W n)⁻¹)ᵀ * D' n a * (W n)⁻¹ - D'' n a)).trace) atTop (𝓝 0)) ∧
    (∀ a, Tendsto (fun n => (D' n a).trace - (((W n)⁻¹)ᵀ * D' n a * (W n)⁻¹).trace) atTop (𝓝 0)) ∧
    (∀ a, Tendsto (fun n => (((W n * (W n)ᵀ)⁻¹ * (W n * D' n a * (W n)ᵀ) - D'' n a)ᵀ *
      ((W n * (W n)ᵀ)⁻¹ * (W n * D' n a * (W n)ᵀ) - D'' n a)).trace) atTop (𝓝 0)) := by
  obtain ⟨c, C, hc, hev⟩ := hR.spec η hη
  obtain ⟨CE, hCE⟩ := hR.trEη η hη
  have hSi : ∀ n, (W n * (W n)ᵀ)⁻¹ = cj (Q n) (1 + Eη n η)⁻¹ := fun n => by rw [hS, cj_inv (hQ n)]
  have hM : ∀ᶠ n in atTop, ∀ a, ((W n)⁻¹)ᵀ * D' n a * (W n)⁻¹ =
      cj (Q n) ((1 + Eη n η)⁻¹ * B n a η * (1 + Eη n η)⁻¹) := by
    filter_upwards [hB] with n hBn a
    rw [(FinRep.D'_identities (hW n) rfl (hBn a)).1, hSi, cj_mul (hQ n), cj_mul (hQ n)]
  refine ⟨⟨c, C, hc, ?_⟩, ⟨CE, ?_⟩, fun a => ?_, fun a => ?_, fun a => ?_⟩
  · filter_upwards [hev] with n hn x
    rw [hS, dotProduct_cj_mulVec, ← dotProduct_transpose_mulVec_self (hQ n) x]
    exact quad_of_eigen (E := Eη n η) (AsymptoticStats.isHermitian_of_transpose_eq (hR.Eη_symm n η)) hn _
  · filter_upwards [hCE] with n hn
    have e : W n * (W n)ᵀ - 1 = cj (Q n) (Eη n η) := by
      rw [hS, cj_add, cj_one (hQ n), add_sub_cancel_left]
    rw [e, trace_mul_self_cj (hQ n)]
    exact hn
  · refine (hR.c1 η hη a).congr' ?_
    filter_upwards [hM, hD] with n hMn hDn
    rw [hMn a, hDn a, ← cj_sub, trace_mul_self_cj (hQ n)]
  · refine (hR.c2 η hη a).congr' ?_
    filter_upwards [hM, hB] with n hMn hBn
    rw [hMn a, (FinRep.D'_identities (hW n) rfl (hBn a)).2, hSi, cj_mul (hQ n), trace_cj (hQ n),
      trace_cj (hQ n)]
  · refine (tendsto_hs2_inv_mul_sub hR hη a).congr' ?_
    filter_upwards [hB, hD] with n hBn hDn'
    have hY : (W n * (W n)ᵀ)⁻¹ * (W n * D' n a * (W n)ᵀ) - D'' n a =
        cj (Q n) ((1 + Eη n η)⁻¹ * B n a η - D n a) := by
      rw [hSi, hBn a, hDn' a, cj_mul (hQ n), ← cj_sub]
    rw [hY, trace_transpose_mul_cj (hQ n)]
    rfl

/-- **Part (c) conditions from `RepMatConcl` and the whitening equations** (as `nuisConds_of_rep_gen`): `Vₙ`
whitens `Σₙ(0)` (`VₙVₙᵀ = Σₙ(0)`), `Vₙ⁻¹Σₙ(0,η)Vₙ⁻ᵀ = I + E_{0,η}`, and (eventually) `Vₙ⁻¹Σ'ₐ(η₀)Vₙ⁻ᵀ = Dₙₐ`,
`Vₙ⁻¹Σ'ₐ(η)Vₙ⁻ᵀ = B_a(η)`. -/
theorem nuisConds_of_rep_rm (hR : RepMatConcl E D Eη B H) {η : N} (hη : η ∈ H)
    (Sig0 SigE : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ)
    (dS0 dSE : ∀ n, Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ) (V Bw Bη : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ)
    (hV : ∀ n, IsUnit (V n).det ∧ V n * (V n)ᵀ = Sig0 n)
    (hrepη : ∀ n, (V n)⁻¹ * SigE n * ((V n)⁻¹)ᵀ = 1 + Eη n η)
    (hrepD : ∀ᶠ n in atTop, ∀ a, (V n)⁻¹ * dS0 n a * ((V n)⁻¹)ᵀ = D n a)
    (hrepB : ∀ᶠ n in atTop, ∀ a, (V n)⁻¹ * dSE n a * ((V n)⁻¹)ᵀ = B n a η)
    (hB : ∀ n, Bw n * Sig0 n * (Bw n)ᵀ = 1) (hBη : ∀ n, Bη n * SigE n * (Bη n)ᵀ = 1)
    (W : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ) (D' D'' : ∀ n, Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ)
    (hWdef : ∀ n, W n = Bw n * (Bη n)⁻¹) (hD'def : ∀ n a, D' n a = Bη n * dSE n a * (Bη n)ᵀ)
    (hDdef : ∀ n a, D'' n a = Bw n * dS0 n a * (Bw n)ᵀ) :
    (∀ n, IsUnit (W n).det) ∧
    (∃ c₁ C₁ : ℝ, 0 < c₁ ∧ ∀ᶠ n in atTop, ∀ x : Fin (m n) → ℝ,
      c₁ * (x ⬝ᵥ x) ≤ x ⬝ᵥ ((W n * (W n)ᵀ) *ᵥ x) ∧ x ⬝ᵥ ((W n * (W n)ᵀ) *ᵥ x) ≤ C₁ * (x ⬝ᵥ x)) ∧
    (∃ C' : ℝ, ∀ᶠ n in atTop, ((W n * (W n)ᵀ - 1) * (W n * (W n)ᵀ - 1)).trace ≤ C') ∧
    (∀ a, Tendsto (fun n => ((((W n)⁻¹)ᵀ * D' n a * (W n)⁻¹ - D'' n a) *
      (((W n)⁻¹)ᵀ * D' n a * (W n)⁻¹ - D'' n a)).trace) atTop (𝓝 0)) ∧
    (∀ a, Tendsto (fun n => (D' n a).trace - (((W n)⁻¹)ᵀ * D' n a * (W n)⁻¹).trace) atTop (𝓝 0)) ∧
    (∀ a, Tendsto (fun n => (((W n * (W n)ᵀ)⁻¹ * (W n * D' n a * (W n)ᵀ) - D'' n a)ᵀ *
      ((W n * (W n)ᵀ)⁻¹ * (W n * D' n a * (W n)ᵀ) - D'' n a)).trace) atTop (𝓝 0)) := by
  have hQ : ∀ n, IsOrth (Bw n * V n) := fun n => isOrth_whiten (hB n) (hV n).2
  have hηu : ∀ n, IsUnit (Bη n).det := fun n => isUnit_det_of_whiten (hBη n)
  have key : ∀ n (X : Matrix (Fin (m n)) (Fin (m n)) ℝ),
      W n * (Bη n * X * (Bη n)ᵀ) * (W n)ᵀ = Bw n * X * (Bw n)ᵀ := fun n X => by
    have hu' : IsUnit ((Bη n)⁻¹).det := by rw [det_nonsing_inv]; exact (hηu n).ringInverse
    have := conj_cancel (B := Bw n) hu' X
    rwa [nonsing_inv_nonsing_inv _ (hηu n), ← hWdef] at this
  have hWu : ∀ n, IsUnit (W n).det := fun n => by
    rw [hWdef, det_mul, det_nonsing_inv]
    exact (isUnit_det_of_whiten (hB n)).mul (hηu n).ringInverse
  have hS : ∀ n, W n * (W n)ᵀ = cj (Bw n * V n) (1 + Eη n η) := fun n => by
    calc W n * (W n)ᵀ = W n * (Bη n * SigE n * (Bη n)ᵀ) * (W n)ᵀ := by rw [hBη n, Matrix.mul_one]
      _ = Bw n * SigE n * (Bw n)ᵀ := key n _
      _ = cj (Bw n * V n) ((V n)⁻¹ * SigE n * ((V n)⁻¹)ᵀ) := by rw [cj, conj_cancel (hV n).1]
      _ = _ := by rw [hrepη]
  obtain ⟨h1, h2, h3, h4, h5⟩ := nuisConds_of_conj_rm hR hη (fun n => Bw n * V n) hQ W D' D'' hWu hS
    (by
      filter_upwards [hrepB] with n hn a
      rw [hD'def, key, ← hn a, cj, conj_cancel (hV n).1])
    (by
      filter_upwards [hrepD] with n hn a
      rw [hDdef, ← hn a, cj, conj_cancel (hV n).1])
  exact ⟨hWu, h1, h2, h3, h4, h5⟩

end Generic

/-! ### Part 3: the paper's hypotheses in `RepMatConcl` form -/

/-- **`P3PaperHyp0` with `FinRep` replaced by `RepMatConcl`**: `Vₙ` whitens `Σₙ(0)`, `Vₙ⁻¹Σₙ(u)Vₙ⁻ᵀ = I + Eₙ(u)`,
eventually `Vₙ⁻¹(Δₙₐ Σ'ₐ)Vₙ⁻ᵀ = Dₙₐ`, `Σ'ₐ` is the `u_a`-derivative, and the matrix-level conclusions
`RepMatConcl E D Eη B H` (for the concrete model: `P3FoldModelAB.repMatConcl_of_paper`). -/
structure P3PaperHyp0L2 {q r : ℕ} (M : P3Model q r) (Sig : ∀ n, P3Vec q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ)
    (dSig : ∀ n, Fin q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ)
    (E : ∀ n, (Fin q → ℝ) → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ) (D : ∀ n, Fin q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ)
    (Eη : ∀ n, P3Vec r → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ)
    (B : ∀ n, Fin q → P3Vec r → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ) (H : Set (P3Vec r))
    (V : ∀ n, Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ) : Prop where
  whitens : ∀ n, IsUnit (V n).det ∧ V n * (V n)ᵀ = Sig n 0
  rep : ∀ n (u : Fin q → ℝ), (V n)⁻¹ * Sig n (WithLp.toLp 2 u) * ((V n)⁻¹)ᵀ = 1 + E n u
  repD : ∀ᶠ n in atTop, ∀ a, (V n)⁻¹ * (M.Δ n a • dSig n a) * ((V n)⁻¹)ᵀ = D n a
  deriv : ∀ n a, HasDerivAt (fun t : ℝ => Sig n (WithLp.toLp 2 (t • Pi.single a 1))) (M.Δ n a • dSig n a) 0
  concl : RepMatConcl E D Eη B H

/-- **`P3PaperHypNuis` with `FinRep` replaced by `RepMatConcl`** at `η`: `η ∈ H`; in the coordinates `Vₙ` of `η₀`,
`Vₙ⁻¹Σₙ(0,η)Vₙ⁻ᵀ = I + E_{0,η}` and (eventually) `Vₙ⁻¹Σ'ₐ(η)Vₙ⁻ᵀ = B_a(η)`; `Σₙ(0,η)` positive definite;
`Σ'ₐ(η)` the `u_a`-derivative; and (B) at `η`: a whitening `V'` of `Σₙ(0,η)` in whose coordinates the matrices
`E'`, `D'` satisfy the (a)-part of `RepMatConcl` (`H = ∅`). -/
structure P3PaperHypNuisL2 {q r : ℕ} (M : P3Model q r)
    (SigN : ∀ n, P3Vec q → P3Vec r → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ)
    (dSigN : ∀ n, P3Vec r → Fin q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ)
    (Eη : ∀ n, P3Vec r → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ)
    (B : ∀ n, Fin q → P3Vec r → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ) (H : Set (P3Vec r))
    (V : ∀ n, Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ) (η : P3Vec r) : Prop where
  mem : η ∈ H
  repη : ∀ n, (V n)⁻¹ * SigN n 0 η * ((V n)⁻¹)ᵀ = 1 + Eη n η
  repB : ∀ᶠ n in atTop, ∀ a, (V n)⁻¹ * dSigN n η a * ((V n)⁻¹)ᵀ = B n a η
  deriv : ∀ n a, HasDerivAt (fun t : ℝ => SigN n (WithLp.toLp 2 (t • Pi.single a 1)) η) (dSigN n η a) 0
  pd : ∀ n, (SigN n 0 η).PosDef
  lanη : ∃ (E' : ∀ n, (Fin q → ℝ) → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ)
    (D' : ∀ n, Fin q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ) (V' : ∀ n, Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ)
    (Eη' : ∀ n, P3Vec r → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ)
    (B' : ∀ n, Fin q → P3Vec r → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ),
    (∀ n, IsUnit (V' n).det ∧ V' n * (V' n)ᵀ = SigN n 0 η) ∧
    (∀ n (u : Fin q → ℝ), (V' n)⁻¹ * SigN n (WithLp.toLp 2 u) η * ((V' n)⁻¹)ᵀ = 1 + E' n u) ∧
    (∀ᶠ n in atTop, ∀ a, (V' n)⁻¹ * dSigN n η a * ((V' n)⁻¹)ᵀ = D' n a) ∧
    RepMatConcl E' D' Eη' B' ∅

section P3Main

variable {q r : ℕ} {M : P3Model q r} {Sig : ∀ n, P3Vec q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
  {dSig : ∀ n, Fin q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
  {E : ∀ n, (Fin q → ℝ) → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ} {D : ∀ n, Fin q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
  {Eη : ∀ n, P3Vec r → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
  {B : ∀ n, Fin q → P3Vec r → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ} {H : Set (P3Vec r)}
  {V : ∀ n, Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
  {SigN : ∀ n, P3Vec q → P3Vec r → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
  {dSigN : ∀ n, P3Vec r → Fin q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}

/-- **`P3GaussCond0` from `RepMatConcl`** (as `p3GaussCond0_of_paperHyps`, no `FinRep`). -/
theorem p3GaussCond0_of_repMat (hc : P3IsCovAt M Sig dSig) (h : P3PaperHyp0L2 M Sig dSig E D Eη B H V) :
    P3GaussCond0 M Sig dSig := by
  obtain ⟨hlan, hn⟩ := lanCond_of_rep_rm h.concl (fun n u => Sig n (WithLp.toLp 2 u))
    (fun n a => M.Δ n a • dSig n a) V (fun n => invSqrt (Sig n 0)) h.whitens h.rep h.repD
    (fun n => invSqrt_whiten (hc.Sig_pd n 0))
  have e : (fun n a => invSqrt (Sig n 0) * (M.Δ n a • dSig n a) * (invSqrt (Sig n 0))ᵀ) = p3CovD M Sig dSig := by
    funext n a; rw [p3CovD_eq]
  rw [e] at hlan
  exact ⟨hlan, fun a => (hn a).congr fun n => by rw [p3CovD_eq]⟩

/-- **The conditions of `P3LkMain.c` at `η` from `RepMatConcl`** (as `p3GaussianNearEigen_of_paperHyps`). -/
theorem p3GaussianNearEigen_of_repMat (hc : P3IsCovAt M Sig dSig) (h0 : P3PaperHyp0L2 M Sig dSig E D Eη B H V)
    {η : P3Vec r} (hη : P3PaperHypNuisL2 M SigN dSigN Eη B H V η) (hI : P3IdentAt M Sig dSig SigN dSigN η) :
    M.GaussianNearEigen (p3CovZ M Sig) (p3CovD M Sig dSig) η := by
  obtain ⟨E', D', V', Eη', B', hV', hrep', hrepD', hR'⟩ := hη.lanη
  obtain ⟨hlan, hnD⟩ := lanCond_of_rep_rm hR' (fun n u => SigN n (WithLp.toLp 2 u) η) (fun n a => dSigN n η a) V'
    (fun n => invSqrt (SigN n 0 η)) hV' hrep' hrepD' (fun n => invSqrt_whiten (hη.pd n))
  obtain ⟨-, hspec, htrF, htrM, hshift, hΔ⟩ := nuisConds_of_rep_rm h0.concl hη.mem (fun n => Sig n 0)
    (fun n => SigN n 0 η) (fun n a => M.Δ n a • dSig n a) (fun n a => dSigN n η a) V
    (fun n => invSqrt (Sig n 0)) (fun n => invSqrt (SigN n 0 η)) h0.whitens hη.repη h0.repD hη.repB
    (fun n => invSqrt_whiten (hc.Sig_pd n 0)) (fun n => invSqrt_whiten (hη.pd n))
    (p3W M Sig SigN η) (p3D' M SigN dSigN η) (p3CovD M Sig dSig) (fun _ => rfl) (fun _ _ => rfl)
    (fun n a => p3CovD_eq n a)
  exact ⟨p3G M Sig, p3W M Sig SigN η, p3E' M SigN η, p3D' M SigN dSigN η,
    { toIsGaussianAt := hI
      h1 := hlan.h1
      h2 := hlan.h2
      hC := hlan.h3
      hnormD := hnD
      hspec := hspec
      htrF := htrF
      hΔinv := ⟨_, _, fun _ => rfl, fun _ _ => rfl, hΔ⟩
      htrM := htrM
      hshift := hshift }⟩

/-- **Field `c` of `P3LkMain` from `RepMatConcl`** (as `p3LkMain_c_of_paperHyps`). -/
theorem p3LkMain_c_of_repMat (hc : P3IsCovModel M Sig dSig SigN dSigN)
    (h0 : P3PaperHyp0L2 M Sig dSig E D Eη B H V) {nobs : ℕ → ℝ}
    (hcond : ∀ η, M.HypC nobs η → P3PaperHypNuisL2 M SigN dSigN Eη B H V η)
    (hac : ∀ η ηs, M.HypC nobs η → M.HypC nobs ηs → M.QM η ≪ M.QM ηs) :
    ∀ η, M.HypC nobs η →
      Tendsto (fun n => M.Γn n η - M.Γn n M.η0) atTop (𝓝 0) ∧
      TendstoInMeasure (M.QM M.η0) (fun n ω => M.Z n η ω - M.Z n M.η0 ω) atTop 0 ∧
      P3MutContig (fun n => M.Pn n 0 η) (fun n => M.Pn n 0 M.η0) ∧
      M.LAN η ∧
      TendstoInMeasure (M.QM η) (fun n ω => M.Z n η ω - M.Z n M.η0 ω) atTop 0 ∧
      (∀ ηs, M.HypC nobs ηs → ∀ T : ℕ → M.Ω → P3Vec q, M.Expand T ηs → M.Expand T η) :=
  p3LkMain_c_of_gaussian_eigen hc.toP3IsCovAt.isGaussian.toModel
    (p3GaussCond0_of_repMat hc.toP3IsCovAt h0).lan.h3 nobs
    (fun η hH => p3GaussianNearEigen_of_repMat hc.toP3IsCovAt h0 (hcond η hH) (hc.identAt η)) hac

open P3Model P3Grid

/-- **`thm:lan`/`thm:lanS`** with `P3PaperHyp0` replaced by `P3PaperHyp0L2` (as `P3_thm_lan_paper`; no `FinRep`). -/
theorem P3_thm_lan_paper_L2 (hc : P3IsCovAt M Sig dSig) (h0 : P3PaperHyp0L2 M Sig dSig E D Eη B H V)
    (G : P3Grid M) (nobs : ℕ → ℝ) (Γ : Matrix (Fin q) (Fin q) ℝ) (hfold : G.HypFold) (henv : G.HypPcEnv)
    (hinfo : G.HypPcInfo) (hloc : G.HypPcLocal nobs Γ) (hnorm : G.normJ) (hA : G.AssAB M.η0) (hC1 : G.AssC1)
    (hC2 : G.AssC2 Γ) :
    Tendsto (fun n => M.Γn n M.η0) atTop (𝓝 Γ) ∧ M.Local nobs ∧ M.HypF5 ∧ M.baseB M.η0 ∧
    (∀ u : P3Vec q, TendstoInMeasure (M.QM M.η0) (fun n ω => M.L n u M.η0 ω - M.L n 0 M.η0 ω -
      (inner ℝ u (M.Z n M.η0 ω) - (1 / 2) * P3qf Γ u)) atTop 0) ∧
    TendstoInDistribution (fun n => M.Z n M.η0) atTop id (fun _ => M.QM M.η0)
      (ProbabilityTheory.multivariateGaussian 0 Γ) :=
  P3_thm_lan_gauss hc (p3GaussCond0_of_repMat hc h0) G nobs Γ hfold henv hinfo hloc hnorm hA hC1 hC2

/-- **`thm:nuislan`** with `P3PaperHyp0`, `P3RepMatches` replaced by `P3PaperHyp0L2` and the link
`hcond : HypC η → P3PaperHypNuisL2 η` (as `P3_thm_nuislan_paper`; no `FinRep`). -/
theorem P3_thm_nuislan_paper_L2 (hc : P3IsCovModel M Sig dSig SigN dSigN)
    (h0 : P3PaperHyp0L2 M Sig dSig E D Eη B H V) (G : P3Grid M) (nobs : ℕ → ℝ) (Γ : Matrix (Fin q) (Fin q) ℝ)
    (hcond : ∀ η, M.HypC nobs η → P3PaperHypNuisL2 M SigN dSigN Eη B H V η)
    (hac : ∀ η ηs, M.HypC nobs η → M.HypC nobs ηs → M.QM η ≪ M.QM ηs)
    (hfold : G.HypFold) (henv : G.HypPcEnv) (hinfo : G.HypPcInfo)
    (hloc : G.HypPcLocal nobs Γ) (hnorm : G.normJ) (hA : G.AssAB M.η0) (hC1 : G.AssC1)
    (hC2 : G.AssC2 Γ) (H₁ : Set (P3Vec r)) (hH : G.AssH H₁) (hnv : G.HypNuisVerif nobs H₁)
    (hwn : G.HypWhittleNuis H₁) :
    ∀ η ∈ H₁,
      Tendsto (fun n => P3norm (M.Δ n) (G.Jw n 0 η - G.Jw n 0 M.η0)) atTop (𝓝 0) ∧
      Tendsto (fun n => P3norm (M.Δ n) (M.Info n 0 η - G.Jw n 0 M.η0)) atTop (𝓝 0) ∧
      Tendsto (fun n => M.Γn n η) atTop (𝓝 Γ) ∧ M.LAN η ∧
      TendstoInDistribution (fun n => M.Z n η) atTop id (fun _ => M.QM η)
        (ProbabilityTheory.multivariateGaussian 0 Γ) ∧
      TendstoInMeasure (M.QM M.η0) (fun n ω => M.Z n η ω - M.Z n M.η0 ω) atTop 0 := by
  intro η hη
  have hI := P3_thm_info G hfold henv hinfo hnorm hA hC1
  obtain ⟨hΓn, -⟩ := P3_thm_lan_paper_L2 hc.toP3IsCovAt h0 G nobs Γ hfold henv hinfo hloc hnorm hA hC1 hC2
  obtain ⟨hc1, hc2, -, hc4, -, -⟩ := p3LkMain_c_of_repMat hc h0 hcond hac η (hnv hH η hη)
  have hIJ : Tendsto (fun n => P3norm (M.Δ n) (M.Info n 0 η - G.Jw n 0 M.η0)) atTop (𝓝 0) := by
    have := hc1.add hI
    rw [add_zero] at this
    refine this.congr fun n => ?_
    simp only [P3Model.Γn, P3norm_sub]; abel
  have hΓη : Tendsto (fun n => M.Γn n η) atTop (𝓝 Γ) := by
    have := hc1.add hΓn
    rw [zero_add] at this
    exact this.congr fun n => by abel
  exact ⟨hwn hH η hη, hIJ, hΓη, hc4, M.clt_of_LAN hc4 hΓη, hc2⟩

end P3Main

end MLEJets.Bridge
