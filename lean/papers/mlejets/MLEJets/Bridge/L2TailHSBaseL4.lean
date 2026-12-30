import MLEJets.Bridge.L2TailHSL4
import MLEJets.Bridge.L2InfoUnifL4
import MLEJets.Bridge.L2ScoreUnifL4

/-!
# Step 2 of the proof of `thm:lk-main`(d) at the base point `H₁ = {η₀}`, unbounded symbols and envelopes

`lkTailHS_l2` (`MLEJets.Bridge.L2TailHS`) proves `TailHSBody` (the Hilbert–Schmidt growth form of Step 2, whose
consequence is the far chaos bound `LkFarChaos`, `lkFarChaos_of_lkTailHS`) for an `L²` representation with bounded
symbols, derivatives and envelopes (`BddOn`, `HC1on`, `RegEnv`). For the noiseless data with unknown smoothness none
of these is bounded: `1 + r ≍ (1+|ω|)^{2(β₀−β)}`, `|∂ᵦr| ≍ Δ_β log(1+|ω|)(1+|ω|)^{2(β₀−β)}`. At the base point
`H₁ = H = {η₀}` (no nuisance derivative) the proof only uses:

* (E) on `𝒰ₙ` (`|∂ₐr| ≤ Mₐ`, derivative of `u ↦ ∂ₐr`), hence `|r_u| ≤ ‖u‖∑ₐMₐ` along segments from `0`;
* (F1) on `𝒰ₙ × {η₀}`, (F4) and `Mₐ²Π`, `Mₐ⁴Π ∈ L¹` (`EnvInt`);
* differentiation of the compressions under the integral with an integrable envelope
  (`hasFDerivWithinAt_l2Mat_apply_convex_int`, `continuousOn_l2MatDer_int`) and Bessel for square-integrable symbols.

* `GaussianLean.L2Compression.hasFDerivWithinAt_l2Mat_apply_convex_int`;
* `L2Rep.continuousOn_Dr`;
* **`L2Rep.tailHSBody_base_L4`**: `TailHSBody C U {C.η₀}` under these hypotheses.

No `sorry`, no `axiom`.
-/

namespace GaussianLean.L2Compression

open MeasureTheory Filter Topology Matrix

variable {X : Type*} [MeasurableSpace X] {ν : Measure X} {k : ℕ} {φ : Fin k → X → ℝ}
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- **Differentiation of an entry of `l2Mat` within a convex set, integrable envelopes** (as
`hasFDerivWithinAt_l2Mat_apply_convex`, with `|F p₀|Π`, `|Mb|Π ∈ L¹` in place of bounds). -/
theorem hasFDerivWithinAt_l2Mat_apply_convex_int (hφ : L2Ortho ν φ) {F : P → X → ℝ}
    {F' : P → X → (P →L[ℝ] ℝ)} {s : Set P} (hs : Convex ℝ s) {p₀ : P} (hp₀ : p₀ ∈ s)
    (hFm : ∀ p ∈ s, AEStronglyMeasurable (F p) ν) (hF0 : Integrable (fun x => |F p₀ x| * chrW φ x) ν)
    (hF'm : AEStronglyMeasurable (F' p₀) ν) {Mb : X → ℝ} (hMbm : AEStronglyMeasurable Mb ν)
    (hMi : Integrable (fun x => |Mb x| * chrW φ x) ν) (hbound : ∀ x, ∀ p ∈ s, ‖F' p x‖ ≤ Mb x)
    (hdiff : ∀ x, ∀ p ∈ s, HasFDerivWithinAt (F · x) (F' p x) s p) (i l : Fin k) :
    HasFDerivWithinAt (fun p => l2Mat ν φ (F p) i l) (l2MatDer ν φ (F' p₀) i l) s p₀ := by
  have hp : AEStronglyMeasurable (fun x => φ i x * φ l x) ν :=
    (hφ.memLp i).aestronglyMeasurable.mul (hφ.memLp l).aestronglyMeasurable
  simp only [l2Mat, of_apply, l2MatDer]
  refine hasFDerivWithinAt_integral_of_dominated_of_fderiv_le_convex
    (F := fun p x => F p x * (φ i x * φ l x)) (F' := fun p x => (φ i x * φ l x) • F' p x)
    (bound := fun x : X => ‖Mb x * (φ i x * φ l x)‖) hs hp₀
    (fun p hp' => (hFm p hp').mul hp) (integrable_symb_mul_basis hφ (hFm p₀ hp₀) hF0 i l)
    (hp.smul hF'm) (ae_of_all _ fun x p hp' => ?_) (integrable_symb_mul_basis hφ hMbm hMi i l).norm
    (ae_of_all _ fun x p hp' => (hdiff x p hp').mul_const _)
  calc ‖(φ i x * φ l x) • F' p x‖ = ‖F' p x‖ * ‖φ i x * φ l x‖ := by rw [norm_smul, mul_comm]
    _ ≤ ‖Mb x‖ * ‖φ i x * φ l x‖ :=
        mul_le_mul_of_nonneg_right ((hbound x p hp').trans (Real.le_norm_self _)) (norm_nonneg _)
    _ = _ := (norm_mul _ _).symm

end GaussianLean.L2Compression

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Matrix Set GaussianLean GaussianLean.L2Compression GaussianLean.Skeleton.LK
open MLEJets.HSAnalysis AsymptoticStats MLEJets.DeriveSup MLEJets.DeriveRes
open scoped ENNReal Matrix.Norms.L2Operator

set_option linter.unusedSectionVars false

variable {m : ℕ → ℕ} {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {X : Type*} [MeasurableSpace X]

namespace L2Rep

variable {R : L2Rep q N m X}

/-- `u ↦ ∂_u r_{u,η₀}(x)` is continuous on every set where (E) holds at `η₀`. -/
lemma continuousOn_Dr {n : ℕ} {S : Set (Fin q → ℝ)} (hE : ∀ u ∈ S, R.Ept n u R.η₀) (x : X) :
    ContinuousOn (fun u => R.Dr n u R.η₀ x) S := by
  rw [continuousOn_clm_apply]
  intro y
  have e : (fun u => R.Dr n u R.η₀ x y) = fun u => ∑ a, y a * R.Dr n u R.η₀ x (Pi.single a 1) :=
    funext fun u => clm_apply_eq_sum _ y
  rw [e]
  exact continuousOn_finsetSum _ fun a _ => continuousOn_const.mul
    (fun u hu => ((hE u hu x).2.1 a).continuousAt.continuousWithinAt)

/-- The parameter space `ℝ⁰` of the trivial nuisance parametrization is a single point. -/
lemma euclid0_subsingleton : ∀ p p' : EuclideanSpace ℝ (Fin 0), p = p' := fun p p' => by
  ext i; exact i.elim0

set_option maxHeartbeats 2000000 in
/-- **`TailHSBody` at the base point `H₁ = {η₀}`, unbounded symbols and envelopes**: for an `L²` representation
`R` of `C` (`R.WhitensCov C.Sig V`, `R.η₀ = C.η₀`), `𝒰ₙ` convex containing the balls and the cube hull of `Uₙ`,
(F1) on `𝒰ₙ × {η₀}`, (F4), integrable envelopes (`EnvInt`), measurable symbols and (E) on `𝒰ₙ × {η₀}`, the
Hilbert–Schmidt growth form of Step 2 holds on `Uₙ × {η₀}` (trivial nuisance parametrization `ℝ⁰`). -/
theorem tailHSBody_base_L4 {C : CovData m q N} {V : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ}
    (hW : R.WhitensCov C.Sig V) (hη : R.η₀ = C.η₀) {U 𝒰 : ℕ → Set (Fin q → ℝ)}
    (h𝒰c : ∀ n, Convex ℝ (𝒰 n)) (h𝒰b : ∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : Fin q → ℝ) T ⊆ 𝒰 n)
    (hhull : ∀ᶠ n in atTop, cubeHull (U n) ⊆ 𝒰 n) {c₁ C₁ : ℝ} (hc₁ : 0 < c₁)
    (hF1 : R.SpecOn 𝒰 {R.η₀} c₁ C₁) (h4 : R.HF4) (hMm : ∀ n a, AEStronglyMeasurable (R.M n a) (R.ν n))
    (hI : ∀ᶠ n in atTop, R.EnvInt n) (hrm : ∀ n u, AEStronglyMeasurable (R.r n u R.η₀) (R.ν n))
    (hE : R.HE 𝒰 {R.η₀}) :
    TailHSBody C U {C.η₀} := by
  classical
  set P := EuclideanSpace ℝ (Fin 0)
  set L : P →L[ℝ] N := 0 with hLdef
  set C' := C.comp (fun p => L p + C.η₀) 0 with hC'
  have hLp : ∀ p : P, L p + C.η₀ = R.η₀ := fun p => by simp [hLdef, hη]
  set Q : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ := fun n => C.wh n C.η₀ * V n with hQdef
  have hQ : ∀ n, IsOrth (Q n) := fun n => (C.Ef_eq_cj_l2 hW hη n 0 C.η₀).1
  set G := ContinuousLinearMap.fst ℝ (Fin q → ℝ) P with hGdef
  have hG1 : ‖G‖ ≤ 1 := ContinuousLinearMap.norm_fst_le ℝ (Fin q → ℝ) P
  set F' : ∀ n, (Fin q → ℝ) × P → X → (((Fin q → ℝ) × P) →L[ℝ] ℝ) :=
    fun n w x => (R.Dr n w.1 R.η₀ x).comp G with hF'
  set stD : ∀ n, (Fin q → ℝ) × P → Fin (m n) → Fin (m n) → ((Fin q → ℝ) × P) →L[ℝ] ℝ :=
    fun n w => sDer2 (Q n) fun i l => l2MatDer (R.ν n) (R.φ n) (F' n w) i l with hstD
  set Np' : ∀ n, (Fin q → ℝ) × P → Fin (m n) → Fin (m n) → ((Fin q → ℝ) × P) →L[ℝ] ℝ :=
    fun n w => -invDer (C'.St n w.1 w.2) (stD n w) with hNp
  have hSt : ∀ n (w : (Fin q → ℝ) × P), C'.St n w.1 w.2 =
      Q n * (1 + l2Mat (R.ν n) (R.φ n) (R.r n w.1 R.η₀)) * (Q n)ᵀ := fun n w => by
    rw [L2Rep.St_comp_eq hW hη L n w.1 w.2, hLp]; rfl
  -- constants
  obtain ⟨Qm, hQm0, hQm⟩ := R.int_sumM_sq_le_of h4 hMm (hI.mono fun n hn a => (hn.2 a).1)
  set bE := stdBasis q 0
  set Bb := ∑ i, ‖bE i‖ with hBb
  have hBb0 : 0 ≤ Bb := Finset.sum_nonneg fun i _ => norm_nonneg _
  set s : ℝ := ((q + 0 : ℕ) : ℝ) + 2 with hs
  have hsN : (0 : ℝ) ≤ ((q + 0 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hsq : (q : ℝ) < s := by
    have : (q : ℝ) ≤ ((q + 0 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right q _
    linarith
  set Cg : ℝ := c₁⁻¹ ^ 2 * Qm + c₁⁻¹ ^ 4 * (Bb ^ 2 * Qm) with hCg
  have hc2 : 0 ≤ c₁⁻¹ ^ 2 := by positivity
  have hc4 : 0 ≤ c₁⁻¹ ^ 4 := by positivity
  -- pointwise facts at a point of `𝒰ₙ`, for large `n`
  have hseg : ∀ n, Metric.closedBall (0 : Fin q → ℝ) 1 ⊆ 𝒰 n → (∀ u ∈ 𝒰 n, R.Ept n u R.η₀) → ∀ u ∈ 𝒰 n,
      ∀ t ∈ Icc (0 : ℝ) 1, R.Ept n (t • u) R.η₀ := fun n hb hEn u hu t ht =>
    hEn _ ((h𝒰c n).smul_mem_of_zero_mem (hb (Metric.mem_closedBall_self zero_le_one)) hu ht)
  have hM0 : ∀ n, (∀ u ∈ 𝒰 n, R.Ept n u R.η₀) → (𝒰 n).Nonempty → ∀ x, 0 ≤ ∑ a, R.M n a x :=
    fun n hEn ⟨u, hu⟩ x => Finset.sum_nonneg fun a _ => (abs_nonneg _).trans ((hEn u hu x).2.2.1 a)
  have hSm : ∀ n, AEStronglyMeasurable (fun x => ∑ a, R.M n a x) (R.ν n) := fun n =>
    Finset.aestronglyMeasurable_fun_sum _ fun a _ => hMm n a
  refine ⟨0, L, univ, univ, s, fun n j => GaussianLean.TailLattice.ctrOf (U n) j, Np', Cg,
    ?_, subset_univ _, convex_univ, ?_, ?_, by linarith, by linarith,
    Eventually.of_forall fun n u hu => GaussianLean.TailLattice.exists_norm_sub_ctrOf_le hu, ?_, ?_, ?_⟩
  · intro η hη'
    exact ⟨0, mem_univ _, by rw [mem_singleton_iff.1 hη']; simp [hLdef]⟩
  · exact (show (univ : Set P).Subsingleton from fun a _ b _ => euclid0_subsingleton a b).isCompact
  · rw [interior_univ]; exact univ_nonempty
  · -- the `C¹` fields on the cylinders
    filter_upwards [h𝒰b 1, hhull, hE, hI] with n hb hh hEn' hIn j
    have hEn : ∀ u ∈ 𝒰 n, R.Ept n u R.η₀ := fun u hu => hEn' u hu R.η₀ (mem_singleton _)
    set K := cyl (GaussianLean.TailLattice.ctrOf (U n) j) (univ : Set P) with hK
    have hKs : K ⊆ 𝒰 n ×ˢ univ := cyl_ctrOf_subset hb hh univ j
    have hKc : Convex ℝ K := (convex_pi fun _ _ => convex_Icc _ _).prod convex_univ
    have hK1 : ∀ w ∈ K, w.1 ∈ 𝒰 n := fun w hw => (hKs hw).1
    have hS1 := R.int_sumM n hIn
    have hr0 : ∀ w ∈ K, Integrable (fun x => |R.r n w.1 R.η₀ x| * chrW (R.φ n) x) (R.ν n) := fun w hw => by
      refine (hS1.const_mul ‖w.1‖).mono' ((continuous_abs.comp_aestronglyMeasurable (hrm n w.1)).mul
        (integrable_chrW (R.ortho n)).aestronglyMeasurable) (ae_of_all _ fun x => ?_)
      have hc := chrW_nonneg (R.φ n) x
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) hc), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right ((R.abs_r_le n w.1 (hseg n hb hEn w.1 (hK1 w hw)) x).trans
        (mul_le_mul_of_nonneg_left (le_abs_self _) (norm_nonneg _))) hc
    have hF'm : ∀ w ∈ K, AEStronglyMeasurable (F' n w) (R.ν n) := fun w hw =>
      (continuous_id.clm_comp continuous_const : Continuous fun T : (Fin q → ℝ) →L[ℝ] ℝ => T.comp G).comp_aestronglyMeasurable
        (aesm_Dr (hrm n) (hEn w.1 (hK1 w hw)))
    have hF'b : ∀ x, ∀ w ∈ K, ‖F' n w x‖ ≤ ∑ a, R.M n a x := fun x w hw =>
      (ContinuousLinearMap.opNorm_comp_le _ _).trans ((mul_le_mul_of_nonneg_left hG1 (norm_nonneg _)).trans
        (by rw [mul_one]; exact R.norm_Dr_le (hEn w.1 (hK1 w hw)) x))
    have hF'd : ∀ x, ∀ w ∈ K, HasFDerivWithinAt (fun w : (Fin q → ℝ) × P => R.r n w.1 R.η₀ x) (F' n w x) K w :=
      fun x w hw => (((hEn w.1 (hK1 w hw)) x).1.comp w hasFDerivAt_fst).hasFDerivWithinAt
    have hS : ∀ w ∈ K, MatDerivWithin (fun w : (Fin q → ℝ) × P => C'.St n w.1 w.2) (stD n w) K w :=
      fun w hw => by
        rw [show (fun w : (Fin q → ℝ) × P => C'.St n w.1 w.2) = fun w =>
          Q n * (1 + l2Mat (R.ν n) (R.φ n) (R.r n w.1 R.η₀)) * (Q n)ᵀ from funext (hSt n)]
        intro a b
        have e : (fun w : (Fin q → ℝ) × P => (Q n * (1 + l2Mat (R.ν n) (R.φ n) (R.r n w.1 R.η₀)) * (Q n)ᵀ) a b) =
            fun w => (Q n * (Q n)ᵀ) a b + ∑ i, ∑ l, (Q n a i * Q n b l) *
              l2Mat (R.ν n) (R.φ n) (R.r n w.1 R.η₀) i l :=
          funext fun w => conj_one_add_apply _ _ a b
        rw [e]
        exact (HasFDerivWithinAt.fun_sum fun i _ => HasFDerivWithinAt.fun_sum fun l _ =>
          (hasFDerivWithinAt_l2Mat_apply_convex_int (R.ortho n) (F := fun w x => R.r n w.1 R.η₀ x)
            (F' := F' n) hKc hw (fun p _ => hrm n p.1) (hr0 w hw) (hF'm w hw) (hSm n) hS1 hF'b hF'd i l).const_mul
            _).const_add _ |>.congr_fderiv (by simp [hstD, sDer2])
    have hu : ∀ w ∈ K, IsUnit (C'.St n w.1 w.2).det := fun w _ => C'.isUnit_det_St n w.1 w.2
    have hFc : ∀ x, ContinuousOn (fun w => F' n w x) K := fun x =>
      ((continuousOn_Dr hEn x).comp continuous_fst.continuousOn fun w hw => hK1 w hw).clm_comp continuousOn_const
    have hSc : ∀ a b, ContinuousOn (fun w => stD n w a b) K := fun a b => by
      simp only [hstD, sDer2]
      exact continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun l _ =>
        contOn_const_smul_clm (continuousOn_l2MatDer_int (R.ortho n) hF'm (hSm n) hS1 hF'b hFc i l) _
    have hSinv_symm : ∀ w : (Fin q → ℝ) × P, ((C'.St n w.1 w.2)⁻¹)ᵀ = (C'.St n w.1 w.2)⁻¹ := fun w => by
      rw [transpose_nonsing_inv, C'.St_symm]
    refine
      { deriv_mat := fun a b w hw => ?_
        deriv_const := fun w _ => hasFDerivWithinAt_const _ _ _
        cont_mat := fun a b => ?_
        cont_const := continuousOn_const
        symm := fun w _ => ?_
        symm' := fun w _ a b => ?_ }
    · have h := ((hS w hw).inv (hu w hw)) a b
      have e : (fun w : (Fin q → ℝ) × P => C'.chaosMat n w.1 w.2 a b) =
          fun w => (1 : Matrix (Fin (m n)) (Fin (m n)) ℝ) a b - (C'.St n w.1 w.2)⁻¹ a b :=
        funext fun w => by rw [chaosMat_eq_one_sub_inv]; rfl
      rw [e]
      exact (h.const_sub _).congr_fderiv (by simp [hNp])
    · have := continuousOn_invDer hS hu hSc a b
      simpa [hNp] using this.neg
    · rw [chaosMat_eq_one_sub_inv, transpose_sub, transpose_one, hSinv_symm]
    · have hsym : ∀ c d, stD n w c d = stD n w d c := fun c d =>
        sDer2_symm _ (fun i l => l2MatDer_symm _ i l) c d
      have hI' := hSinv_symm w
      simp only [hNp, Pi.neg_apply, invDer]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
      rw [hsym d c]
      congr 2
      have h1 : (C'.St n w.1 w.2)⁻¹ a d = (C'.St n w.1 w.2)⁻¹ d a := by
        conv_lhs => rw [← hI']
        rfl
      have h2 : (C'.St n w.1 w.2)⁻¹ c b = (C'.St n w.1 w.2)⁻¹ b c := by
        conv_lhs => rw [← hI']
        rfl
      rw [h1, h2, mul_comm]
  · -- the growth bounds
    filter_upwards [hF1, h𝒰b 1, hhull, hE, hI, hQm] with n hF1n hb hh hEn' hIn hQmn j z hz
    have hEn : ∀ u ∈ 𝒰 n, R.Ept n u R.η₀ := fun u hu => hEn' u hu R.η₀ (mem_singleton _)
    obtain ⟨iS, hQmn'⟩ := hQmn
    have hz1 : z.1 ∈ 𝒰 n := (cyl_ctrOf_subset hb hh univ j hz).1
    have hsp : ∀ i, c₁ ≤ 1 + (l2Mat_isHermitian (ν := R.ν n) (R.φ n) (R.r n z.1 R.η₀)).eigenvalues i :=
      fun i => (hF1n z.1 hz1 R.η₀ (mem_singleton _) i).1
    have hsp' : ∀ i, c₁ ≤ 1 + (l2Mat_isHermitian (ν := R.ν n) (R.φ n)
        (R.r n z.1 (L z.2 + C.η₀))).eigenvalues i := by
      rw [hLp]; exact hsp
    constructor
    · -- `tr N² ≤ C_g(1+‖u‖)²`
      have hpt : ∀ x, |R.r n z.1 R.η₀ x| ≤ ‖z.1‖ * ∑ a, R.M n a x := fun x =>
        R.abs_r_le n z.1 (hseg n hb hEn z.1 hz1) x
      obtain ⟨ir, hir⟩ := R.int_sq_le_of_abs_le_mul (hrm n z.1) iS hpt
      have h1 := L2Rep.trace_chaosMat_comp_sq_le_int (R := R) hW hη L (u := z.1) (p := z.2) hc₁ hsp'
        (by rw [hLp]; exact hrm n z.1) (by rw [hLp]; exact ir)
      rw [hLp] at h1
      have e3 : ‖z.1‖ ^ 2 * ∫ x, (∑ a, R.M n a x) ^ 2 * chrW (R.φ n) x ∂R.ν n ≤ Qm * (1 + ‖z.1‖) ^ 2 := by
        have := mul_le_mul_of_nonneg_left hQmn' (sq_nonneg ‖z.1‖)
        nlinarith [norm_nonneg z.1]
      calc (C'.chaosMat n z.1 z.2 * C'.chaosMat n z.1 z.2).trace
          ≤ c₁⁻¹ ^ 2 * ∫ x, R.r n z.1 R.η₀ x ^ 2 * chrW (R.φ n) x ∂R.ν n := h1
        _ ≤ c₁⁻¹ ^ 2 * (Qm * (1 + ‖z.1‖) ^ 2) := mul_le_mul_of_nonneg_left (hir.trans e3) hc2
        _ ≤ Cg * (1 + ‖z.1‖) ^ 2 := by
            rw [hCg]; nlinarith [sq_nonneg (1 + ‖z.1‖), mul_nonneg hc4 (mul_nonneg (sq_nonneg Bb) hQm0)]
    · intro i
      set v := bE i
      have hv : ‖v‖ ≤ Bb := Finset.single_le_sum (f := fun i => ‖bE i‖) (fun i _ => norm_nonneg _)
        (Finset.mem_univ i)
      have hEz := hEn z.1 hz1
      have hmz : AEStronglyMeasurable (F' n z) (R.ν n) := (continuous_id.clm_comp continuous_const : Continuous fun T : (Fin q → ℝ) →L[ℝ] ℝ => T.comp G).comp_aestronglyMeasurable
        (aesm_Dr (hrm n) hEz)
      have hF'bz : ∀ x, ‖F' n z x‖ ≤ ∑ a, R.M n a x := fun x =>
        (ContinuousLinearMap.opNorm_comp_le _ _).trans ((mul_le_mul_of_nonneg_left hG1 (norm_nonneg _)).trans
          (by rw [mul_one]; exact R.norm_Dr_le hEz x))
      set A := l2Mat (R.ν n) (R.φ n) (fun x => F' n z x v) with hAdef
      have hdir : dirMat (Np' n z) v = (C'.St n z.1 z.2)⁻¹ * cj (Q n) A * (C'.St n z.1 z.2)⁻¹ := by
        have e : Matrix.of (fun i l => l2MatDer (R.ν n) (R.φ n) (F' n z) i l v) = A := by
          ext i l
          rw [of_apply, l2MatDer_apply_int (R.ortho n) hmz (R.int_sumM n hIn) (ae_of_all _ hF'bz)]
        rw [hNp]
        simp only
        rw [dirMat_neg, dirMat_invDer, neg_neg, hstD]
        simp only
        rw [dirMat_sDer2, e]; rfl
      have hDm : AEStronglyMeasurable (fun x => F' n z x v) (R.ν n) := hmz.apply_continuousLinearMap _
      have hD : ∀ x, |F' n z x v| ≤ ‖v‖ * ∑ a, R.M n a x := fun x => by
        rw [← Real.norm_eq_abs]
        have h' : ‖F' n z x‖ * ‖v‖ ≤ ‖v‖ * ∑ a, R.M n a x := by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_left (hF'bz x) (norm_nonneg _)
        exact ((F' n z x).le_opNorm v).trans h'
      have h1 := R.trace_sandwich_env_sq_le (hQ n) (S := C'.St n z.1 z.2) hc₁ hsp (hSt n z) hDm iS hD
      have hvB : ‖v‖ ^ 2 ≤ Bb ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hv 2
      rw [hdir]
      calc _ ≤ c₁⁻¹ ^ 4 * (‖v‖ ^ 2 * ∫ x, (∑ a, R.M n a x) ^ 2 * chrW (R.φ n) x ∂R.ν n) := h1
        _ ≤ c₁⁻¹ ^ 4 * (Bb ^ 2 * Qm) := by
            refine mul_le_mul_of_nonneg_left ?_ hc4
            exact (mul_le_mul_of_nonneg_left hQmn' (sq_nonneg _)).trans (mul_le_mul_of_nonneg_right hvB hQm0)
        _ ≤ Cg := by rw [hCg]; nlinarith [mul_nonneg hc2 hQm0]
  · intro ε hε
    obtain ⟨T, hT1, hT⟩ := GaussianLean.TailLattice.exists_tail_cubeCtr_le hsq hε
    exact ⟨T, hT1, Eventually.of_forall fun n =>
      (GaussianLean.TailLattice.tsum_ctrOf_le (U n) (by linarith)).trans hT⟩

end L2Rep

end MLEJets.Bridge
