import MLEJets.Bridge.L2InfoUnif
import MLEJets.DeriveP23Info
import MLEJets.Bridge.GridCoverageEst50f

/-!
# Equicontinuity in the nuisance of the normalised information, `L²` route (general part)

Towards deriving `P3Model.InfoEquicontOn H` (`GridCoverageEst50f`) from the paper's assumptions.

* `abs_trace_sandwich_le`, `abs_trace_sandwich_sub_le` (matrix perturbation): `|tr(PAQB)| ≤ ‖P‖‖Q‖‖A‖_HS‖B‖_HS`
  and the four-term telescoping bound for `tr(PAQB) - tr(P'A'Q'B')`.
* `info_rep_lip`: for `S = I+E`, `S' = I+E'` with spectra `≥ c > 0`,
  `|½tr(S⁻¹AS⁻¹B) - ½tr(S'⁻¹A'S'⁻¹B')| ≤ c⁻³K²‖E-E'‖ + ½c⁻²K(‖A-A'‖_HS + ‖B-B'‖_HS)` when all HS norms are `≤ K`.
* `L2Rep.sig_eq_of_whitensCov`, `L2Rep.hasFDerivAt_Eη_entry`, **`L2Rep.infoField_eq_repη`**: the information field
  at a general `(u,η)` in the coordinates of an `L²` representation whitening at `(0,η₀)`:
  `Iₙ(u,η)ₐᵦ = ½tr((I+Eₙ(u,η))⁻¹Bₐ(u,η)(I+Eₙ(u,η))⁻¹Bᵦ(u,η))`, `Bₐ(u,η) = Π(∂_{u_a}R_{u,η})Π`.
* `P3Model.infoEquicontOn_of_lip`: a uniform Lipschitz bound in `η` gives `InfoEquicontOn`.
* **`infoEquicontOn_of_rep`**: `InfoEquicontOn H` for any `P3Model` whose information is that of covariance data
  `C` (`P3InfoMatches`) with an `L²` representation `R` whitening `C` (`WhitensCov`), from: (E) near `{‖u‖ ≤ T} × H`,
  (F1) on `{‖u‖ ≤ T} × H` (spectrum of `I + Eₙ(u,η)` in `[c,∞)`), HS bounds on `Bₐ(u,η)`, and Lipschitz bounds in
  `η` for `‖Eₙ(u,η) - Eₙ(u,η')‖` and `‖Bₐ(u,η) - Bₐ(u,η')‖_HS` (all uniform in large `n`).

The verification of these representation-level inputs for the grid models of `grid_paper_F_known_ML_coverage_est`
is **not** done here.

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Set Matrix GaussianLean GaussianLean.L2Compression GaussianLean.Skeleton
open AsymptoticStats MLEJets.DeriveRes
open scoped Matrix.Norms.L2Operator

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

section MatrixPert

variable {k : ℕ}

/-- `|tr(PAQB)| ≤ ‖P‖‖Q‖‖A‖_HS‖B‖_HS`. -/
lemma abs_trace_sandwich_le (P A Q B : Matrix (Fin k) (Fin k) ℝ) :
    |(P * A * Q * B).trace| ≤ ‖P‖ * ‖Q‖ * (Real.sqrt (hs2 A) * Real.sqrt (hs2 B)) := by
  have e : P * A * Q * B = (P * A) * (Q * B) := by simp only [Matrix.mul_assoc]
  rw [e]
  refine (abs_trace_mul_le_hs2' _ _).trans ?_
  have h1 : Real.sqrt (hs2 (P * A)) ≤ ‖P‖ * Real.sqrt (hs2 A) := by
    rw [← Real.sqrt_sq (norm_nonneg P), ← Real.sqrt_mul (sq_nonneg _)]
    exact Real.sqrt_le_sqrt (hs2_mul_left _ _)
  have h2 : Real.sqrt (hs2 (Q * B)) ≤ ‖Q‖ * Real.sqrt (hs2 B) := by
    rw [← Real.sqrt_sq (norm_nonneg Q), ← Real.sqrt_mul (sq_nonneg _)]
    exact Real.sqrt_le_sqrt (hs2_mul_left _ _)
  calc Real.sqrt (hs2 (P * A)) * Real.sqrt (hs2 (Q * B))
      ≤ (‖P‖ * Real.sqrt (hs2 A)) * (‖Q‖ * Real.sqrt (hs2 B)) :=
        mul_le_mul h1 h2 (Real.sqrt_nonneg _) (by positivity)
    _ = _ := by ring

/-- **Four-term perturbation bound** for `tr(PAQB)`. -/
lemma abs_trace_sandwich_sub_le (P A Q B P' A' Q' B' : Matrix (Fin k) (Fin k) ℝ) :
    |(P * A * Q * B).trace - (P' * A' * Q' * B').trace| ≤
      ‖P - P'‖ * ‖Q‖ * (Real.sqrt (hs2 A) * Real.sqrt (hs2 B)) +
      ‖P'‖ * ‖Q‖ * (Real.sqrt (hs2 (A - A')) * Real.sqrt (hs2 B)) +
      ‖P'‖ * ‖Q - Q'‖ * (Real.sqrt (hs2 A') * Real.sqrt (hs2 B)) +
      ‖P'‖ * ‖Q'‖ * (Real.sqrt (hs2 A') * Real.sqrt (hs2 (B - B'))) := by
  have e : (P * A * Q * B).trace - (P' * A' * Q' * B').trace =
      ((P - P') * A * Q * B).trace + (P' * (A - A') * Q * B).trace + (P' * A' * (Q - Q') * B).trace +
        (P' * A' * Q' * (B - B')).trace := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, trace_sub]; ring
  rw [e]
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add ?_ ?_)) ?_)) ?_)
  · exact abs_trace_sandwich_le _ _ _ _
  · exact abs_trace_sandwich_le _ _ _ _
  · exact abs_trace_sandwich_le _ _ _ _
  · exact abs_trace_sandwich_le _ _ _ _

/-- `‖S⁻¹ - S'⁻¹‖ ≤ ‖S⁻¹‖‖S' - S‖‖S'⁻¹‖` for invertible `S`, `S'`. -/
lemma norm_inv_sub_inv_le {S S' : Matrix (Fin k) (Fin k) ℝ} (hS : IsUnit S.det) (hS' : IsUnit S'.det) :
    ‖S⁻¹ - S'⁻¹‖ ≤ ‖S⁻¹‖ * ‖S' - S‖ * ‖S'⁻¹‖ := by
  have e : S⁻¹ - S'⁻¹ = S⁻¹ * (S' - S) * S'⁻¹ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, mul_nonsing_inv _ hS', Matrix.mul_one,
      nonsing_inv_mul _ hS, Matrix.one_mul]
  rw [e]
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))

/-- **Lipschitz bound for the information in representation coordinates**: for symmetric `E`, `E'` with the
spectra of `I+E`, `I+E'` in `[c,∞)` and HS norms of `A, B, A', B'` at most `K`:
`|½tr(S⁻¹AS⁻¹B) - ½tr(S'⁻¹A'S'⁻¹B')| ≤ c⁻³K²‖E-E'‖ + c⁻²K(‖A-A'‖_HS + ‖B-B'‖_HS)/2`. -/
lemma info_rep_lip {E E' A B A' B' : Matrix (Fin k) (Fin k) ℝ} (hE : E.IsHermitian) (hE' : E'.IsHermitian)
    {c K : ℝ} (hc : 0 < c) (hK : 0 ≤ K) (hcE : ∀ i, c ≤ 1 + hE.eigenvalues i)
    (hcE' : ∀ i, c ≤ 1 + hE'.eigenvalues i)
    (hA : Real.sqrt (hs2 A) ≤ K) (hB : Real.sqrt (hs2 B) ≤ K) (hA' : Real.sqrt (hs2 A') ≤ K) :
    |((1 + E)⁻¹ * A * (1 + E)⁻¹ * B).trace / 2 - ((1 + E')⁻¹ * A' * (1 + E')⁻¹ * B').trace / 2| ≤
      c⁻¹ ^ 3 * K ^ 2 * ‖E - E'‖ +
        c⁻¹ ^ 2 * K * (Real.sqrt (hs2 (A - A')) + Real.sqrt (hs2 (B - B'))) / 2 := by
  set S := 1 + E
  set S' := 1 + E'
  have hu := isUnit_det_one_add hE hc hcE
  have hu' := isUnit_det_one_add hE' hc hcE'
  have hn := norm_inv_one_add_le hE hc hcE
  have hn' := norm_inv_one_add_le hE' hc hcE'
  have hci : 0 ≤ c⁻¹ := inv_nonneg.2 hc.le
  have hd : ‖S⁻¹ - S'⁻¹‖ ≤ c⁻¹ ^ 2 * ‖E - E'‖ := by
    have h := norm_inv_sub_inv_le hu hu'
    have e : S' - S = -(E - E') := by simp only [S, S']; abel
    rw [e, norm_neg] at h
    calc _ ≤ ‖S⁻¹‖ * ‖E - E'‖ * ‖S'⁻¹‖ := h
      _ ≤ c⁻¹ * ‖E - E'‖ * c⁻¹ := by gcongr
      _ = _ := by ring
  have h4 := abs_trace_sandwich_sub_le S⁻¹ A S⁻¹ B S'⁻¹ A' S'⁻¹ B'
  have hsA := Real.sqrt_nonneg (hs2 A)
  have hsB := Real.sqrt_nonneg (hs2 B)
  have hsA' := Real.sqrt_nonneg (hs2 A')
  have hdA := Real.sqrt_nonneg (hs2 (A - A'))
  have hdB := Real.sqrt_nonneg (hs2 (B - B'))
  have hEE := norm_nonneg (E - E')
  have t1 : ‖S⁻¹ - S'⁻¹‖ * ‖S⁻¹‖ * (Real.sqrt (hs2 A) * Real.sqrt (hs2 B)) ≤
      (c⁻¹ ^ 2 * ‖E - E'‖) * c⁻¹ * (K * K) := by
    gcongr
  have t2 : ‖S'⁻¹‖ * ‖S⁻¹‖ * (Real.sqrt (hs2 (A - A')) * Real.sqrt (hs2 B)) ≤
      c⁻¹ * c⁻¹ * (Real.sqrt (hs2 (A - A')) * K) := by gcongr
  have t3 : ‖S'⁻¹‖ * ‖S⁻¹ - S'⁻¹‖ * (Real.sqrt (hs2 A') * Real.sqrt (hs2 B)) ≤
      c⁻¹ * (c⁻¹ ^ 2 * ‖E - E'‖) * (K * K) := by gcongr
  have t4 : ‖S'⁻¹‖ * ‖S'⁻¹‖ * (Real.sqrt (hs2 A') * Real.sqrt (hs2 (B - B'))) ≤
      c⁻¹ * c⁻¹ * (K * Real.sqrt (hs2 (B - B'))) := by gcongr
  have e2 : ((S⁻¹ * A * S⁻¹ * B).trace / 2 - (S'⁻¹ * A' * S'⁻¹ * B').trace / 2) =
      ((S⁻¹ * A * S⁻¹ * B).trace - (S'⁻¹ * A' * S'⁻¹ * B').trace) / 2 := by ring
  rw [e2, abs_div, abs_two]
  have := h4.trans (add_le_add (add_le_add (add_le_add t1 t2) t3) t4)
  have e3 : c⁻¹ ^ 2 * ‖E - E'‖ * c⁻¹ * (K * K) + c⁻¹ * c⁻¹ * (Real.sqrt (hs2 (A - A')) * K) +
      c⁻¹ * (c⁻¹ ^ 2 * ‖E - E'‖) * (K * K) + c⁻¹ * c⁻¹ * (K * Real.sqrt (hs2 (B - B'))) =
      2 * (c⁻¹ ^ 3 * K ^ 2 * ‖E - E'‖) +
        c⁻¹ ^ 2 * K * (Real.sqrt (hs2 (A - A')) + Real.sqrt (hs2 (B - B'))) := by ring
  rw [e3] at this
  linarith

end MatrixPert

/-! ### The information field at a general `(u,η)` in representation coordinates -/

namespace L2Rep

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {m : ℕ → ℕ} {X : Type*}
  [MeasurableSpace X] {R : L2Rep q N m X}

/-- `Bₐ(u,η) = Π(∂_{u_a}R_{u,η})Π`. -/
noncomputable def Bη (R : L2Rep q N m X) (n : ℕ) (a : Fin q) (u : Fin q → ℝ) (η : N) :
    Matrix (Fin (m n)) (Fin (m n)) ℝ :=
  l2Mat (R.ν n) (R.φ n) (R.dr n a u η)

lemma Bη_symm (n : ℕ) (a : Fin q) (u : Fin q → ℝ) (η : N) : (R.Bη n a u η)ᵀ = R.Bη n a u η :=
  l2Mat_transpose _ _

lemma sig_eq_of_whitensCov {Sig : ∀ n, (Fin q → ℝ) → N → Matrix (Fin (m n)) (Fin (m n)) ℝ}
    {V : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ} (hW : R.WhitensCov Sig V) (n : ℕ) (u : Fin q → ℝ) (η : N) :
    Sig n u η = V n * (1 + R.Eη n u η) * (V n)ᵀ := by
  rw [← (hW n).2.2 u η]
  simpa using (conj_cancel (B := 1) (hW n).1 (Sig n u η)).symm

lemma aesm_Dr_applyη {n : ℕ} {η : N} (hrm : ∀ v, AEStronglyMeasurable (R.r n v η) (R.ν n)) {u : Fin q → ℝ}
    (hE : R.Ept n u η) (w : Fin q → ℝ) : AEStronglyMeasurable (fun x => R.Dr n u η x w) (R.ν n) :=
  aestronglyMeasurable_apply_of_hasFDerivAt (g := fun v x => R.r n v η x) (fun x => (hE x).1)
    (Eventually.of_forall hrm) w

lemma aesm_Drη {n : ℕ} {η : N} (hrm : ∀ v, AEStronglyMeasurable (R.r n v η) (R.ν n)) {u : Fin q → ℝ}
    (hE : R.Ept n u η) : AEStronglyMeasurable (R.Dr n u η) (R.ν n) :=
  aestronglyMeasurable_clm_of_apply (aesm_Dr_applyη hrm hE)

/-- **Entries of `Eₙ(u,η)` are differentiable in `u`** at a general nuisance `η`. -/
theorem hasFDerivAt_Eη_entry {n : ℕ} {u : Fin q → ℝ} {η : N}
    (hrm : ∀ v, AEStronglyMeasurable (R.r n v η) (R.ν n)) {B0 : ℝ} (hr0 : BddSymb (R.ν n) (R.r n u η) B0)
    (hnb : ∀ v ∈ Metric.ball u 1, R.Ept n v η) {B : Fin q → ℝ} (hB : ∀ a x, R.M n a x ≤ B a) (i l : Fin (m n)) :
    HasFDerivAt (fun v => R.Eη n v η i l) (l2MatDer (R.ν n) (R.φ n) (R.Dr n u η) i l) u := by
  have hEu : R.Ept n u η := hnb u (Metric.mem_ball_self one_pos)
  have hMb : BddSymb (R.ν n) (fun _ : X => ∑ b, B b) |∑ b, B b| :=
    ⟨aestronglyMeasurable_const, ae_of_all _ fun _ => le_rfl⟩
  exact hasFDerivAt_l2Mat_apply (R.ortho n) (F := fun v => R.r n v η) (F' := fun v => R.Dr n v η)
    (Metric.ball_mem_nhds u one_pos) (fun v _ => hrm v) hr0 (aesm_Drη hrm hEu) hMb
    (fun x v hv => (R.norm_Dr_le (hnb v hv) x).trans (Finset.sum_le_sum fun b _ => hB b x))
    (fun x v hv => (hnb v hv x).1) i l

lemma dirMat_l2MatDer_Drη {n : ℕ} {u : Fin q → ℝ} {η : N}
    (hrm : ∀ v, AEStronglyMeasurable (R.r n v η) (R.ν n))
    (hEu : R.Ept n u η) {B : Fin q → ℝ} (hB : ∀ a x, R.M n a x ≤ B a) (k : Fin q) :
    dirMat (l2MatDer (R.ν n) (R.φ n) (R.Dr n u η)) (Pi.single k 1) = R.Bη n k u η := by
  have hMb : BddSymb (R.ν n) (fun _ : X => ∑ b, B b) |∑ b, B b| :=
    ⟨aestronglyMeasurable_const, ae_of_all _ fun _ => le_rfl⟩
  ext i l
  exact l2MatDer_apply (R.ortho n) (aesm_Drη hrm hEu) hMb
    (ae_of_all _ fun x => (R.norm_Dr_le hEu x).trans (Finset.sum_le_sum fun b _ => hB b x)) i l _

/-- **The information field at a general `(u,η)`** in the coordinates of an `L²` representation whitening the
covariances (`WhitensCov`): `Iₙ(u,η)ₐᵦ = ½tr((I+Eₙ(u,η))⁻¹Bₐ(u,η)(I+Eₙ(u,η))⁻¹Bᵦ(u,η))`. -/
theorem infoField_eq_repη {C : CovData m q N} {V : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ}
    (hW : R.WhitensCov C.Sig V) {n : ℕ} {u : Fin q → ℝ} {η : N}
    (hrm : ∀ v, AEStronglyMeasurable (R.r n v η) (R.ν n)) {B0 : ℝ} (hr0 : BddSymb (R.ν n) (R.r n u η) B0)
    (hnb : ∀ v ∈ Metric.ball u 1, R.Ept n v η) {B : Fin q → ℝ} (hB : ∀ a x, R.M n a x ≤ B a) (a b : Fin q) :
    C.infoField n u η a b =
      ((1 + R.Eη n u η)⁻¹ * R.Bη n a u η * (1 + R.Eη n u η)⁻¹ * R.Bη n b u η).trace / 2 := by
  have hd : ∀ a, HasDerivAt (fun t : ℝ => C.Sig n (u + t • Pi.single a 1) η) (V n * R.Bη n a u η * (V n)ᵀ) 0 :=
    fun a => by
      have h1 := hasDerivAt_cj_dir (V n) (fun v => C.Sig n v η) (fun v => R.Eη n v η) _ u a
        (fun v => sig_eq_of_whitensCov hW n v η) (fun i l => hasFDerivAt_Eη_entry hrm hr0 hnb hB i l)
      rwa [dirMat_l2MatDer_Drη hrm (hnb u (Metric.mem_ball_self one_pos)) hB] at h1
  rw [C.infoField_eq n u η _ hd, of_apply, sig_eq_of_whitensCov hW n u η,
    DeriveSup.trace_congr_inv (hW n).1]

end L2Rep

/-! ### From a Lipschitz bound to `InfoEquicontOn` -/

namespace P3Model

variable {q r : ℕ} {P : P3Model q r}

/-- A uniform Lipschitz bound in `η ∈ H` of the normalised information (for every `T`, with a constant depending
on `T`) gives `InfoEquicontOn H`. -/
theorem infoEquicontOn_of_lip {H : Set (P3Vec r)}
    (h : ∀ T : ℝ, ∃ L : ℝ, ∀ᶠ n in atTop, ∀ u : P3Vec q, ‖u‖ ≤ T → ∀ η ∈ H, ∀ η' ∈ H, ∀ i j,
      |P3norm (P.Δ n) (P.Info n u η) i j - P3norm (P.Δ n) (P.Info n u η') i j| ≤ L * ‖η - η'‖) :
    P.InfoEquicontOn H := by
  intro T ε hε
  obtain ⟨L, hL⟩ := h T
  refine ⟨ε / (|L| + 1), by positivity, ?_⟩
  filter_upwards [hL] with n hn u hu η hη η' hη' hd i j
  have hd' : ‖η - η'‖ < ε / (|L| + 1) := by rwa [← dist_eq_norm]
  refine (hn u hu η hη η' hη' i j).trans ?_
  calc L * ‖η - η'‖ ≤ |L| * ‖η - η'‖ := mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _)
    _ ≤ (|L| + 1) * (ε / (|L| + 1)) := by
        gcongr
        · linarith [abs_nonneg L]
    _ = ε := by field_simp

end P3Model

/-! ### `InfoEquicontOn` from an `L²` representation -/

variable {q r : ℕ} {X : Type*} [MeasurableSpace X]

/-- **Equicontinuity in `η` of the normalised information from an `L²` representation.** `M` a `P3Model` whose
normalised information is the information field of covariance data `C` (`P3InfoMatches`), `R` an `L²`
representation whitening `C` at `(0,η₀)` (`WhitensCov`). Hypotheses, for every `T`, eventually in `n`, on
`{‖u‖_∞ ≤ T} × H`: measurable symbols, bounded `r_{u,η}`, (E) on the unit ball around `u` at `η`, bounded envelopes
(`hloc`); (F1): spectrum of `I + Eₙ(u,η)` in `[c,∞)`; `‖Bₐ(u,η)‖_HS ≤ K`; and the Lipschitz bounds
`‖Eₙ(u,η)-Eₙ(u,η')‖ ≤ L‖η-η'‖`, `‖Bₐ(u,η)-Bₐ(u,η')‖_HS ≤ L‖η-η'‖`. Conclusion: `M.InfoEquicontOn H`. -/
theorem infoEquicontOn_of_rep {M : P3Model q r} {C : CovData M.N q (P3Vec r)} (hIM : P3InfoMatches M C)
    {R : L2Rep q (P3Vec r) M.N X} {V : ∀ n, Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ} (hW : R.WhitensCov C.Sig V)
    {H : Set (P3Vec r)}
    (hloc : ∀ T : ℝ, ∀ᶠ n in atTop, ∀ u : Fin q → ℝ, ‖u‖ ≤ T → ∀ η ∈ H,
      (∀ v, AEStronglyMeasurable (R.r n v η) (R.ν n)) ∧ (∃ B0, BddSymb (R.ν n) (R.r n u η) B0) ∧
      (∀ v ∈ Metric.ball u 1, R.Ept n v η) ∧ ∃ B : Fin q → ℝ, ∀ a x, R.M n a x ≤ B a)
    (hF1 : ∀ T : ℝ, ∃ c > 0, ∀ᶠ n in atTop, ∀ u : Fin q → ℝ, ‖u‖ ≤ T → ∀ η ∈ H, ∀ i,
      c ≤ 1 + (l2Mat_isHermitian (ν := R.ν n) (R.φ n) (R.r n u η)).eigenvalues i)
    (hHS : ∀ T : ℝ, ∃ K, ∀ᶠ n in atTop, ∀ u : Fin q → ℝ, ‖u‖ ≤ T → ∀ η ∈ H, ∀ a,
      Real.sqrt (hs2 (R.Bη n a u η)) ≤ K)
    (hLip : ∀ T : ℝ, ∃ L, ∀ᶠ n in atTop, ∀ u : Fin q → ℝ, ‖u‖ ≤ T → ∀ η ∈ H, ∀ η' ∈ H,
      ‖R.Eη n u η - R.Eη n u η'‖ ≤ L * ‖η - η'‖ ∧
      ∀ a, Real.sqrt (hs2 (R.Bη n a u η - R.Bη n a u η')) ≤ L * ‖η - η'‖) :
    M.InfoEquicontOn H := by
  refine P3Model.infoEquicontOn_of_lip fun T => ?_
  obtain ⟨c, hc, hcF⟩ := hF1 T
  obtain ⟨K, hK⟩ := hHS T
  obtain ⟨L, hL⟩ := hLip T
  refine ⟨c⁻¹ ^ 3 * |K| ^ 2 * L + c⁻¹ ^ 2 * |K| * L, ?_⟩
  filter_upwards [hloc T, hcF, hK, hL] with n hln hcn hKn hLn u hu η hη η' hη' i j
  have hu' : ‖u.ofLp‖ ≤ T := (norm_le_norm_toLp u.ofLp).trans (by simpa using hu)
  obtain ⟨hrm, ⟨B0, hr0⟩, hnb, B, hB⟩ := hln u.ofLp hu' η hη
  obtain ⟨hrm', ⟨B0', hr0'⟩, hnb', B', hB'⟩ := hln u.ofLp hu' η' hη'
  rw [hIM n u η, hIM n u η', L2Rep.infoField_eq_repη hW hrm hr0 hnb hB,
    L2Rep.infoField_eq_repη hW hrm' hr0' hnb' hB']
  have hK' : ∀ η ∈ H, ∀ a, Real.sqrt (hs2 (R.Bη n a u.ofLp η)) ≤ |K| := fun η hη a =>
    (hKn u.ofLp hu' η hη a).trans (le_abs_self _)
  have hlip := info_rep_lip (E := R.Eη n u.ofLp η) (E' := R.Eη n u.ofLp η')
    (l2Mat_isHermitian (ν := R.ν n) (R.φ n) (R.r n u.ofLp η))
    (l2Mat_isHermitian (ν := R.ν n) (R.φ n) (R.r n u.ofLp η')) hc (abs_nonneg K)
    (hcn u.ofLp hu' η hη) (hcn u.ofLp hu' η' hη') (hK' η hη i) (hK' η hη j) (hK' η' hη' i)
    (A := R.Bη n i u.ofLp η) (B := R.Bη n j u.ofLp η) (A' := R.Bη n i u.ofLp η') (B' := R.Bη n j u.ofLp η')
  obtain ⟨hE, hBd⟩ := hLn u.ofLp hu' η hη η' hη'
  refine hlip.trans ?_
  have hci : 0 ≤ c⁻¹ := inv_nonneg.2 hc.le
  have hne := norm_nonneg (η - η')
  calc c⁻¹ ^ 3 * |K| ^ 2 * ‖R.Eη n u.ofLp η - R.Eη n u.ofLp η'‖ +
        c⁻¹ ^ 2 * |K| * (Real.sqrt (hs2 (R.Bη n i u.ofLp η - R.Bη n i u.ofLp η')) +
          Real.sqrt (hs2 (R.Bη n j u.ofLp η - R.Bη n j u.ofLp η'))) / 2
      ≤ c⁻¹ ^ 3 * |K| ^ 2 * (L * ‖η - η'‖) + c⁻¹ ^ 2 * |K| * (L * ‖η - η'‖ + L * ‖η - η'‖) / 2 := by
        gcongr
        exacts [hBd i, hBd j]
    _ = (c⁻¹ ^ 3 * |K| ^ 2 * L + c⁻¹ ^ 2 * |K| * L) * ‖η - η'‖ := by ring

end MLEJets.Bridge
