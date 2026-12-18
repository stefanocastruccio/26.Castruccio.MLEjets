import MLEJets.DeriveScoreHS

/-!
# `ScoreHSBounds` from an abstract matrix representation at `η*`

`MLEJets.DeriveScoreHS.scoreHSBounds_of_rep` derives the uniform Hilbert–Schmidt bounds on the score-remainder fields
(the analytic content of the proof of `thm:lk-main`(b)) from a `FinRep` at `η*`. The `FinRep` enters only through
matrices: `Σₙ(u,η*) = V(I + Eᵤ)Vᵀ`, the derivative matrices `Bₐ(u)` (`Dσₐ = VBₐVᵀ`), `Ḃₐₖ(u)`, `Dₐ = Bₐ(0)`, the
congruence of the derivative fields `S'`, `A'` with `Bₖ`, `Ḃₐₖ`, and the estimates `ScoreSeqHyp` along bounded
sequences. This file states that interface (`ScoreMatRep`) and proves the bounds from it, so that the `L²`
representation of the paper (`L2Rep`) can use them (`MLEJets.Bridge.L2ScoreRep`).

* `ScoreMatRep`: the matrix interface;
* `ScoreMatRep.seq_bounds`, `ScoreMatRep.scoreHSBounds`: `ScoreHSBounds C η* Dσ S' A'` from `ScoreMatRep`,
  `NuisCondEigen C η*` and (c1) (same proof as `seq_bounds`, `scoreHSBounds_of_rep`).

All class 1 (no `sorry`, no `axiom`).
-/

namespace MLEJets.DeriveScoreHS

open MeasureTheory Filter Topology Matrix Set MLEJets.Bridge GaussianLean.Skeleton.LK
open MLEJets.HSAnalysis MLEJets.DeriveRes AsymptoticStats
open AsymptoticStats (dirMat gInfo gLin gRem)
open scoped Matrix.Norms.L2Operator

set_option linter.unusedSectionVars false

variable {m : ℕ → ℕ} {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N]

/-- **Matrix representation of `Σₙ(·,η*)` with derivative fields** (the part of a representation at `η*` used by the
score analysis of (b)): `V` invertible, `Σₙ(u,η*) = V(I + Eᵤ)Vᵀ`, `E₀ = 0`, `Dσₐ(u) = VBₐ(u)Vᵀ`, on every cube
eventually the derivative fields are congruent (`∂ₖS = QBₖQᵀ`, `∂ₖAₐ = QḂₐₖQᵀ`, `Q = Σ₀^{-1/2}V`), eventually
`Σ'ₐ(η*) = VDₐVᵀ`, and the estimates `ScoreSeqHyp` hold along every bounded sequence. -/
structure ScoreMatRep (C : CovData m q N) (ηs : N) (V : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ)
    (E : ∀ n, (Fin q → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ) (D : ∀ n, Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ)
    (Bu : ∀ n, Fin q → (Fin q → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ)
    (Bd : ∀ n, Fin q → Fin q → (Fin q → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ)
    (Dσ : ∀ n, Fin q → (Fin q → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ)
    (S' : ∀ n, (Fin q → ℝ) → Fin (m n) → Fin (m n) → (Fin q → ℝ) →L[ℝ] ℝ)
    (A' : ∀ n, Fin q → (Fin q → ℝ) → Fin (m n) → Fin (m n) → (Fin q → ℝ) →L[ℝ] ℝ) : Prop where
  unit : ∀ n, IsUnit (V n).det
  sig : ∀ n u, C.Sig n u ηs = V n * (1 + E n u) * (V n)ᵀ
  E_zero : ∀ n, E n 0 = 0
  Dσ_eq : ∀ n a u, Dσ n a u = V n * Bu n a u * (V n)ᵀ
  dS : ∀ T : ℝ, ∀ᶠ n in atTop, ∀ u ∈ qcube q T, ∀ k,
    dirMat (S' n u) (Pi.single k 1) = qMat C V n * Bu n k u * (qMat C V n)ᵀ
  dA : ∀ T : ℝ, ∀ᶠ n in atTop, ∀ u ∈ qcube q T, ∀ a k,
    dirMat (A' n a u) (Pi.single k 1) = qMat C V n * Bd n a k u * (qMat C V n)ᵀ
  dSig : ∀ᶠ n in atTop, ∀ b, C.dSig n ηs b = V n * D n b * (V n)ᵀ
  seq : ∀ (u : ℕ → Fin q → ℝ) (T : ℝ), (∀ n, ‖u n‖ ≤ T) →
    ScoreSeqHyp (fun n => E n (u n)) (fun n a => Bu n a (u n)) D (fun n a k => Bd n a k (u n)) u

namespace ScoreMatRep

variable {C : CovData m q N} {ηs : N} {V : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ}
  {E : ∀ n, (Fin q → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ} {D : ∀ n, Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ}
  {Bu : ∀ n, Fin q → (Fin q → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ}
  {Bd : ∀ n, Fin q → Fin q → (Fin q → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ}
  {Dσ : ∀ n, Fin q → (Fin q → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ}
  {S' : ∀ n, (Fin q → ℝ) → Fin (m n) → Fin (m n) → (Fin q → ℝ) →L[ℝ] ℝ}
  {A' : ∀ n, Fin q → (Fin q → ℝ) → Fin (m n) → Fin (m n) → (Fin q → ℝ) →L[ℝ] ℝ}
  (h : ScoreMatRep C ηs V E D Bu Bd Dσ S' A')
include h

lemma isUnit_q (n : ℕ) : IsUnit (qMat C V n).det := by
  rw [qMat, det_mul]; exact (C.isUnit_det_wh n C.η₀).mul (h.unit n)

/-- `S(u) = Q(I + Eᵤ)Qᵀ`. -/
lemma St_eq (n : ℕ) (u : Fin q → ℝ) : C.St n u ηs = qMat C V n * (1 + E n u) * (qMat C V n)ᵀ := by
  rw [CovData.St, h.sig n u, qMat]
  simp only [Matrix.transpose_mul, Matrix.mul_assoc]

/-- `Aₐ(u) = QBₐ(u)Qᵀ`. -/
lemma A_eq (n : ℕ) (a : Fin q) (u : Fin q → ℝ) :
    C.wh n C.η₀ * Dσ n a u * (C.wh n C.η₀)ᵀ = qMat C V n * Bu n a u * (qMat C V n)ᵀ := by
  rw [h.Dσ_eq]; simp only [qMat, Matrix.transpose_mul, Matrix.mul_assoc]

/-- `Γₙ(η*)ₐᵦ = ½tr(DₐDᵦ)`. -/
lemma info_eq {n : ℕ} (hd : ∀ a, C.dSig n ηs a = V n * D n a * (V n)ᵀ) (a b : Fin q) :
    C.info n ηs a b = (D n a * D n b).trace / 2 := by
  have hS : C.Sig n 0 ηs = V n * 1 * (V n)ᵀ := by rw [h.sig n 0, h.E_zero, add_zero]
  rw [CovData.info, of_apply, hS, hd a, hd b, DeriveSup.trace_congr_inv (h.unit n)]
  simp

/-- `S₀ = QQᵀ`. -/
lemma St0_eq (n : ℕ) : C.St n 0 ηs = qMat C V n * (qMat C V n)ᵀ := by
  rw [h.St_eq, h.E_zero, add_zero, Matrix.mul_one]

/-- **The change-of-base bounds** from (c) at `η*` (as `base_bounds`). -/
lemma base_bounds (hη : NuisCondEigen C ηs) :
    ∃ K CH : ℝ, ∀ᶠ n in atTop, ‖(qMat C V n)⁻¹‖ ≤ K ∧
      hs2 ((qMat C V n)⁻¹ * ((qMat C V n)⁻¹)ᵀ - 1) ≤ CH := by
  obtain ⟨c₁, C₁, hc₁, hspec⟩ := hη.hspec
  obtain ⟨C', hC'⟩ := hη.htrF
  refine ⟨√(c₁⁻¹), c₁⁻¹ ^ 2 * C', ?_⟩
  filter_upwards [hspec, hC'] with n hn hCn
  set Q := qMat C V n with hQdef
  have hQ : IsUnit Q.det := h.isUnit_q n
  have hS0 : C.W n ηs * (C.W n ηs)ᵀ = Q * Qᵀ := by
    rw [C.W_mul_transpose, ← h.St0_eq n]; rfl
  set S0 := Q * Qᵀ with hS0def
  have hSs : (S0 - 1)ᵀ = S0 - 1 := by
    rw [Matrix.transpose_sub, Matrix.transpose_one, hS0def, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hH := AsymptoticStats.isHermitian_of_transpose_eq hSs
  have heig : ∀ i, c₁ ≤ 1 + hH.eigenvalues i := fun i =>
    (AsymptoticStats.eigenvalues_one_add_mem_of_quad hH (c := c₁) (C := C₁) (fun x => by
      rw [add_sub_cancel, ← hS0]; exact hn x) i).1
  have hinv : ‖S0⁻¹‖ ≤ c₁⁻¹ := by
    have := norm_inv_one_add_le hH hc₁ heig
    rwa [add_sub_cancel] at this
  have hG : S0⁻¹ = (Q⁻¹)ᵀ * Q⁻¹ := by rw [hS0def, Matrix.mul_inv_rev, transpose_nonsing_inv]
  constructor
  · rw [Real.le_sqrt (norm_nonneg _) (by positivity), sq, ← Matrix.l2_opNorm_conjTranspose_mul_self,
      conjTranspose_eq_transpose_of_trivial, ← hG]
    exact hinv
  · have hHs : (Q⁻¹ * (Q⁻¹)ᵀ - 1)ᵀ = Q⁻¹ * (Q⁻¹)ᵀ - 1 := by
      rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul, Matrix.transpose_transpose]
    have hSis : (S0⁻¹ - 1)ᵀ = S0⁻¹ - 1 := by
      rw [Matrix.transpose_sub, Matrix.transpose_one, transpose_nonsing_inv, hS0def, Matrix.transpose_mul,
        Matrix.transpose_transpose]
    have hu : IsUnit S0.det := by rw [hS0def, det_mul, det_transpose]; exact hQ.mul hQ
    rw [hs2_of_symm hHs, trace_H_sub_sq hQ, ← hS0def, ← hs2_of_symm hSis]
    have e : S0⁻¹ - 1 = S0⁻¹ * (1 - S0) := by rw [Matrix.mul_sub, Matrix.mul_one, nonsing_inv_mul _ hu]
    rw [e]
    refine (hs2_mul_left _ _).trans ?_
    have h1 : hs2 (1 - S0) ≤ C' := by
      rw [← hs2_neg, neg_sub, hs2_of_symm hSs, ← hS0]; exact hCn
    have h2 : ‖S0⁻¹‖ ^ 2 ≤ c₁⁻¹ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hinv 2
    exact mul_le_mul h2 h1 (hs2_nonneg _) (by positivity)

/-- **The base matrix**: `W⁻ᵀΣ'(η*)W⁻¹ = Q⁻ᵀDQ⁻¹`. -/
lemma base_matrix {n : ℕ} (hdS : ∀ a, C.dSig n ηs a = V n * D n a * (V n)ᵀ) (a : Fin q) :
    ((C.W n ηs)⁻¹)ᵀ * C.Dw n ηs a * (C.W n ηs)⁻¹ = ((qMat C V n)⁻¹)ᵀ * D n a * (qMat C V n)⁻¹ := by
  rw [W_inv_Dw, hdS a, wh_V_rep, h.St_eq, h.E_zero, add_zero, W_cj (h.isUnit_q n)]
  simp

/-- **The base trace**: `tr Σ'(η*)_w = tr D`. -/
lemma base_trace {n : ℕ} (hdS : ∀ a, C.dSig n ηs a = V n * D n a * (V n)ᵀ) (a : Fin q) :
    (C.Dw n ηs a).trace = (D n a).trace := by
  rw [← trace_St_inv_A, hdS a, wh_V_rep, h.St_eq, h.E_zero, add_zero, congr_score_trace (h.isUnit_q n)]
  simp

/-- **The four score-remainder quantities of `ScoreHSBounds` tend to zero along every sequence in the cube** (as
`seq_bounds`, from the matrix interface). -/
theorem seq_bounds (hη : NuisCondEigen C ηs)
    (hc1 : ∀ i j, Tendsto (fun n => C.info n ηs i j - C.info n C.η₀ i j) atTop (𝓝 0))
    {T : ℝ} (u : ℕ → Fin q → ℝ) (hu : ∀ n, u n ∈ qcube q T) (a : Fin q) :
    Tendsto (fun n => (C.scoreMq n (u n) ηs a (Dσ n a (u n)) *
        C.scoreMq n (u n) ηs a (Dσ n a (u n))).trace) atTop (𝓝 0) ∧
    Tendsto (fun n => C.scoreC n (u n) ηs a (Dσ n a (u n))) atTop (𝓝 0) ∧
    ∀ k, Tendsto (fun n =>
      (dirMat (wDer (C.St n (u n) ηs) (C.wh n C.η₀ * Dσ n a (u n) * (C.wh n C.η₀)ᵀ)
          (S' n (u n)) (A' n a (u n))) (Pi.basisFun ℝ (Fin q) k) *
        dirMat (wDer (C.St n (u n) ηs) (C.wh n C.η₀ * Dσ n a (u n) * (C.wh n C.η₀)ᵀ)
          (S' n (u n)) (A' n a (u n))) (Pi.basisFun ℝ (Fin q) k)).trace) atTop (𝓝 0) ∧
      Tendsto (fun n => cDer (C.St n (u n) ηs) (C.wh n C.η₀ * Dσ n a (u n) * (C.wh n C.η₀)ᵀ)
          (S' n (u n)) (A' n a (u n))
          (rowCLM (gInfo (fun n a => C.Dw n C.η₀ a) n) a) (Pi.basisFun ℝ (Fin q) k)) atTop (𝓝 0) := by
  have hS := h.seq u |T| fun n => mem_closedBall_zero_iff.1 (qcube_subset_ball T (hu n))
  obtain ⟨K, CH, hKb⟩ := h.base_bounds hη
  have hK1 : ∀ᶠ n in atTop, ‖((qMat C V n)⁻¹)ᵀ‖ ≤ K := hKb.mono fun n hn => by rw [norm_transpose']; exact hn.1
  have hK2 : ∀ᶠ n in atTop, ‖(qMat C V n)⁻¹‖ ≤ K := hKb.mono fun n hn => hn.1
  have hCH : ∀ᶠ n in atTop, hs2 ((qMat C V n)⁻¹ * ((qMat C V n)⁻¹)ᵀ - 1) ≤ CH := hKb.mono fun n hn => hn.2
  have hdS := h.dSig
  have hU : ∀ᶠ n in atTop, IsUnit (1 + E n (u n)).det := hS.inv_bdd.mono fun n hn => hn.2
  obtain ⟨T', hT'⟩ := hS.u_bdd
  have hub : ∀ n b, |u n b| ≤ T' := fun n b => (norm_le_pi_norm (u n) b).trans (hT' n)
  have eW : ∀ n, C.scoreW n (u n) ηs (Dσ n a (u n)) = ((qMat C V n)⁻¹)ᵀ *
      ((1 + E n (u n))⁻¹ * Bu n a (u n) * (1 + E n (u n))⁻¹) * (qMat C V n)⁻¹ := fun n => by
    rw [CovData.scoreW, h.St_eq, h.A_eq, W_cj (h.isUnit_q n)]
  have hM0 : Tendsto (fun n => hs2 (((C.W n ηs)⁻¹)ᵀ * C.Dw n ηs a * (C.W n ηs)⁻¹ - C.Dw n C.η₀ a))
      atTop (𝓝 0) := by
    refine (hη.htrM a).congr fun n => (hs2_of_symm ?_).symm
    rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      C.Dw_symm, C.Dw_symm, Matrix.mul_assoc]
  have hMq : Tendsto (fun n => hs2 (C.scoreMq n (u n) ηs a (Dσ n a (u n)))) atTop (𝓝 0) := by
    refine (tendsto_hs2_add (tendsto_hs2_mul3 hK1 hK2 (hS.hs2_W_sub a)) hM0).congr' ?_
    filter_upwards [hdS] with n hn
    rw [CovData.scoreMq, eW, h.base_matrix hn]
    congr 1
    simp only [Matrix.mul_sub, Matrix.sub_mul]; abel
  refine ⟨tendsto_of_abs_le_tendsto hMq (Eventually.of_forall fun n => abs_trace_mul_self_le _), ?_, fun k => ?_⟩
  · have t1 := (tendsto_trace_mul_of (hS.hs2_W_sub a) hCH).const_mul (1 / 2)
    have t2 := (hη.hshift a).const_mul (-(1 / 2))
    have t3 := hS.scalar a
    have t4 : Tendsto (fun n => ∑ b, u n b * (C.info n C.η₀ a b - C.info n ηs a b)) atTop (𝓝 0) := by
      have := tendsto_finsetSum (Finset.univ : Finset (Fin q)) fun b _ =>
        tendsto_bdd_mul (fun n => hub n b) ((hc1 a b).neg)
      simpa [neg_sub] using this
    have hb := ((t1.add t2).add t3).add t4
    simp only [mul_zero, add_zero] at hb
    refine hb.congr' ?_
    filter_upwards [hdS, hU] with n hn hun
    set X := (1 + E n (u n))⁻¹
    have hX1 : X * (1 + E n (u n)) = 1 := nonsing_inv_mul _ hun
    have eB : (X * Bu n a (u n)).trace = (X * Bu n a (u n) * X).trace +
        (X * Bu n a (u n) * X * E n (u n)).trace := by
      rw [← trace_add]; congr 1
      calc X * Bu n a (u n) = X * Bu n a (u n) * (X * (1 + E n (u n))) := by
            rw [hX1, Matrix.mul_one]
        _ = _ := by simp only [Matrix.mul_add, Matrix.mul_one, Matrix.mul_assoc]
    have eA : ((C.St n (u n) ηs)⁻¹ * (C.wh n C.η₀ * Dσ n a (u n) * (C.wh n C.η₀)ᵀ)).trace =
        (X * Bu n a (u n)).trace := by
      rw [h.St_eq, h.A_eq, congr_score_trace (h.isUnit_q n)]
    have eG : (gInfo (fun n a => C.Dw n C.η₀ a) n *ᵥ u n) a = ∑ b, u n b * C.info n C.η₀ a b := by
      rw [← C.info_eq]; simp [mulVec, dotProduct, mul_comm]
    have eI : ∀ b, C.info n ηs a b = (D n a * D n b).trace / 2 := fun b => h.info_eq hn a b
    have eM := h.base_matrix hn a
    have eT := h.base_trace hn a
    rw [CovData.scoreC, eW, eA, eG, eM, eT, trace_cj_inv (h.isUnit_q n), trace_cj_inv (h.isUnit_q n)]
    simp only [eI]
    rw [eB]
    simp only [Matrix.sub_mul, Matrix.mul_one, trace_sub, mul_sub, Finset.sum_sub_distrib]
    ring
  · have hv : (Pi.basisFun ℝ (Fin q) k) = Pi.single k 1 := Pi.basisFun_apply ℝ (Fin q) k
    have hdSA : ∀ᶠ n in atTop, (∀ k, dirMat (S' n (u n)) (Pi.single k 1) =
          qMat C V n * Bu n k (u n) * (qMat C V n)ᵀ) ∧
        ∀ a k, dirMat (A' n a (u n)) (Pi.single k 1) = qMat C V n * Bd n a k (u n) * (qMat C V n)ᵀ := by
      filter_upwards [h.dS T, h.dA T] with n h1 h2
      exact ⟨h1 (u n) (hu n), h2 (u n) (hu n)⟩
    have eD : ∀ᶠ n in atTop, dirMat (wDer (C.St n (u n) ηs) (C.wh n C.η₀ * Dσ n a (u n) * (C.wh n C.η₀)ᵀ)
          (S' n (u n)) (A' n a (u n))) (Pi.basisFun ℝ (Fin q) k) =
        ((qMat C V n)⁻¹)ᵀ * dWf (1 + E n (u n))⁻¹ (Bd n a k (u n)) (Bu n k (u n))
          (Bu n a (u n)) * (qMat C V n)⁻¹ := by
      filter_upwards [hdSA] with n hn
      rw [h.St_eq, h.A_eq, hv]
      exact dirMat_wDer_cj (h.isUnit_q n) _ _ _ _ (hn.1 k) (hn.2 a k)
    have hdW : Tendsto (fun n => hs2 (dirMat (wDer (C.St n (u n) ηs)
        (C.wh n C.η₀ * Dσ n a (u n) * (C.wh n C.η₀)ᵀ) (S' n (u n)) (A' n a (u n)))
          (Pi.basisFun ℝ (Fin q) k))) atTop (𝓝 0) :=
      (tendsto_hs2_mul3 hK1 hK2 (hS.hs2_dW a k)).congr' (eD.mono fun n hn => (congrArg hs2 hn).symm)
    refine ⟨tendsto_of_abs_le_tendsto hdW (Eventually.of_forall fun n => abs_trace_mul_self_le _), ?_⟩
    have t1 := (tendsto_trace_mul_of (hS.hs2_dW a k) hCH).const_mul (1 / 2)
    have t2 := hS.dscalar a k
    have t3 := (hc1 a k).neg
    have hb := (t1.add t2).add t3
    simp only [mul_zero, add_zero, neg_zero] at hb
    refine hb.congr' ?_
    filter_upwards [hdS, hdSA, eD] with n hn hnSA hnD
    have eI : C.info n ηs a k = (D n a * D n k).trace / 2 := h.info_eq hn a k
    have eV : (dirMat (ivaDer (C.St n (u n) ηs) (C.wh n C.η₀ * Dσ n a (u n) * (C.wh n C.η₀)ᵀ)
        (S' n (u n)) (A' n a (u n))) (Pi.basisFun ℝ (Fin q) k)).trace =
        (ivf (1 + E n (u n))⁻¹ (Bd n a k (u n)) (Bu n k (u n)) (Bu n a (u n))).trace := by
      rw [h.St_eq, h.A_eq, hv]
      exact trace_dirMat_ivaDer_cj (h.isUnit_q n) _ _ _ _ (hnSA.1 k) (hnSA.2 a k)
    have eL : rowCLM (gInfo (fun n a => C.Dw n C.η₀ a) n) a (Pi.basisFun ℝ (Fin q) k) = C.info n C.η₀ a k := by
      rw [rowCLM_apply, hv, mulVec_single_one, ← C.info_eq]; rfl
    simp only [cDer, add_apply, sub_apply, smul_apply, trDer_apply, Matrix.one_mul, smul_eq_mul]
    rw [hnD, eV, eL, trace_cj_inv (h.isUnit_q n), eI]
    simp only [Matrix.mul_sub, Matrix.mul_one, trace_sub]
    ring

/-- **`ScoreHSBounds` at `η*` from the matrix interface**, `NuisCondEigen C η*` and (c1). -/
theorem scoreHSBounds (hη : NuisCondEigen C ηs)
    (hc1 : ∀ i j, Tendsto (fun n => C.info n ηs i j - C.info n C.η₀ i j) atTop (𝓝 0)) :
    ScoreHSBounds C ηs Dσ S' A' := by
  intro T
  have hseq : ∀ v : ℕ → Fin q → ℝ, (∀ n, v n ∈ qcube q T) → ∀ a, _ := fun v hv a =>
    h.seq_bounds hη hc1 v hv a
  exact rate_of_four hseq

end ScoreMatRep

end MLEJets.DeriveScoreHS
