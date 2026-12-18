import MLEJets.DeriveP23Sup
import MLEJets.Bridge.L2KLLower
import GaussianLean.Matrices.L2CompressionWithin

/-!
# `C¹` of the covariances within `K_T` from the `L²(C_h)` representation

Mirror of `sigC1Within_of_fin` (`MLEJets.DeriveSupReg`) for the paper's representation `V ⊂ L²(νₙ)` (`L2Rep`). A
whitening `R.WhitensCov C.Sig V` writes `Σₙ(u,η) = Vₙ(I + ΠR_{u,η}Π)Vₙᵀ`, whose entries are
`(VVᵀ)ₐᵦ + ∑ᵢₗ Vₐᵢ Vᵦₗ ∫ r_{u,η} φᵢφₗ dν`. In the affine parameter `ψ(p) = L p + η₀` of `H`, the entries are
differentiated within the convex `K_T = [-T,T]^q × ψ⁻¹(H)` under the integral
(`hasFDerivWithinAt_l2Mat_apply_convex`, from the general `hasFDerivWithinAt_integral_of_dominated_of_fderiv_le_convex`),
and the derivative is continuous on `K_T` by dominated convergence (`continuousOn_l2MatDer`).

The hypothesis is the joint `C¹` of the symbols on `𝒰ₙ × H`, pointwise in the frequency, with a bounded measurable
derivative field (`L2Rep.HC1on`; for `FinRep` the boundedness and measurability are vacuous), and bounded measurable
symbols on `𝒰ₙ × H` (`L2Rep.BddOn`, as in Step 1).

* `conj_one_add_apply`, `L2Rep.sig_apply`: the entries of a represented covariance;
* `L2Rep.HC1on`, `HC1on.hC1on_of_C2`: the joint `C¹` hypothesis;
* `L2Rep.entry_hasDeriv`, `L2Rep.entry_contOn`: an entry of `ΠR_{g(w)}Π` along a `C¹` map `g` into `𝒰ₙ × H`;
* `sigC1Within_of_l2`: `∃ S' S0', SigC1Within (C.comp ψ 0) ψ⁻¹(H) S' S0'`.

All class 1 (no `sorry`, no `axiom`).
-/

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Matrix Set GaussianLean.L2Compression GaussianLean.Skeleton.LK
open MLEJets.DeriveSup MLEJets.DeriveRes AsymptoticStats

set_option linter.unusedSectionVars false

/-- Entries of `W(I + E)Wᵀ`. -/
lemma conj_one_add_apply {k : ℕ} (W E : Matrix (Fin k) (Fin k) ℝ) (a b : Fin k) :
    (W * (1 + E) * Wᵀ) a b = (W * Wᵀ) a b + ∑ i, ∑ l, (W a i * W b l) * E i l := by
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.add_apply]
  congr 1
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by ring

/-- The derivative fields `∑ᵢₗ Wₐᵢ Wᵦₗ E'ᵢₗ` of `w ↦ (W(I + E(w))Wᵀ)ₐᵦ`. -/
noncomputable def sDer2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ} (W : Matrix (Fin k) (Fin k) ℝ)
    (E' : Fin k → Fin k → E →L[ℝ] ℝ) : Fin k → Fin k → E →L[ℝ] ℝ :=
  fun a b => ∑ i, ∑ l, (W a i * W b l) • E' i l

lemma sDer2_symm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ} (W : Matrix (Fin k) (Fin k) ℝ)
    {E' : Fin k → Fin k → E →L[ℝ] ℝ} (hE : ∀ i l, E' i l = E' l i) (a b : Fin k) :
    sDer2 W E' a b = sDer2 W E' b a := by
  simp only [sDer2]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by rw [hE, mul_comm]

namespace L2Rep

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {m : ℕ → ℕ} {X : Type*} [MeasurableSpace X]
  (R : L2Rep q N m X)

/-- **Entries of a represented covariance**, `L²` form. -/
lemma sig_apply {Sig : ∀ n, (Fin q → ℝ) → N → Matrix (Fin (m n)) (Fin (m n)) ℝ}
    {V : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ} (hW : R.WhitensCov Sig V) (n : ℕ) (u : Fin q → ℝ) (η : N)
    (a b : Fin (m n)) :
    Sig n u η a b = (V n * (V n)ᵀ) a b +
      ∑ i, ∑ l, (V n a i * V n b l) * l2Mat (R.ν n) (R.φ n) (R.r n u η) i l := by
  rw [eq_conj_of_inv (hW n).1 ((hW n).2.2 u η), conj_one_add_apply]; rfl

/-- **Joint `C¹` of `r` in `(u,η)` on `𝒰ₙ × H`, `L²` form** (the first-order part of (E), pointwise in the
frequency): for all large `n`, `(u,η) ↦ r_{u,η}(x)` has at every point of `𝒰ₙ × H` a Fréchet derivative `Dj w x`
within `𝒰ₙ × H`, continuous in `w` on `𝒰ₙ × H`, a.e. measurable in `x` and bounded (the regularity side condition
of dominated differentiation, vacuous for `FinRep`). -/
def HC1on (𝒰 : ℕ → Set (Fin q → ℝ)) (H : Set N) : Prop :=
  ∀ᶠ n in atTop, ∃ (Dj : (Fin q → ℝ) × N → X → ((Fin q → ℝ) × N) →L[ℝ] ℝ) (B : ℝ),
    (∀ x, ∀ w ∈ 𝒰 n ×ˢ H,
      HasFDerivWithinAt (fun w : (Fin q → ℝ) × N => R.r n w.1 w.2 x) (Dj w x) (𝒰 n ×ˢ H) w) ∧
    (∀ x, ContinuousOn (fun w => Dj w x) (𝒰 n ×ˢ H)) ∧
    (∀ w ∈ 𝒰 n ×ˢ H, AEStronglyMeasurable (Dj w) (R.ν n)) ∧
    ∀ x, ∀ w ∈ 𝒰 n ×ˢ H, ‖Dj w x‖ ≤ B

section Entry

variable {R} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ} {𝒰 : Set (Fin q → ℝ)} {H : Set N}
  {Dj : (Fin q → ℝ) × N → X → ((Fin q → ℝ) × N) →L[ℝ] ℝ} {B : ℝ}

/-- The precomposition `T ↦ T ∘ G` preserves a.e. measurability. -/
lemma aesm_comp_clm {ν : Measure X} {F : X → ((Fin q → ℝ) × N) →L[ℝ] ℝ} (hF : AEStronglyMeasurable F ν)
    (G : E →L[ℝ] (Fin q → ℝ) × N) : AEStronglyMeasurable (fun x => (F x).comp G) ν :=
  (continuous_id.clm_comp continuous_const : Continuous fun T : ((Fin q → ℝ) × N) →L[ℝ] ℝ => T.comp G)
    |>.comp_aestronglyMeasurable hF

lemma bddSymb_const (ν : Measure X) (c : ℝ) : BddSymb ν (fun _ : X => c) |c| :=
  ⟨aestronglyMeasurable_const, ae_of_all _ fun _ => le_rfl⟩

/-- **An entry of `ΠR_{g(w)}Π` along an affine map `g` into `𝒰ₙ × H`** has derivative
`∫ φᵢφₗ (Dj(g w) ∘ G) dν` within the convex `K`. -/
lemma entry_hasDeriv
    (hd : ∀ x, ∀ w ∈ 𝒰 ×ˢ H, HasFDerivWithinAt (fun w : (Fin q → ℝ) × N => R.r n w.1 w.2 x) (Dj w x) (𝒰 ×ˢ H) w)
    (hm : ∀ w ∈ 𝒰 ×ˢ H, AEStronglyMeasurable (Dj w) (R.ν n)) (hb : ∀ x, ∀ w ∈ 𝒰 ×ˢ H, ‖Dj w x‖ ≤ B)
    (hbdd : ∀ u ∈ 𝒰, ∀ η ∈ H, ∃ B, BddSymb (R.ν n) (R.r n u η) B)
    {K : Set E} (hK : Convex ℝ K) (g : E → (Fin q → ℝ) × N) (G : E →L[ℝ] (Fin q → ℝ) × N)
    (hg : ∀ w, HasFDerivAt g G w) (hmap : MapsTo g K (𝒰 ×ˢ H)) {w : E} (hw : w ∈ K) (i l : Fin (m n)) :
    HasFDerivWithinAt (fun w => l2Mat (R.ν n) (R.φ n) (R.r n (g w).1 (g w).2) i l)
      (l2MatDer (R.ν n) (R.φ n) (fun x => (Dj (g w) x).comp G) i l) K w := by
  obtain ⟨B0, hB0⟩ := hbdd _ (hmap hw).1 _ (hmap hw).2
  refine hasFDerivWithinAt_l2Mat_apply_convex (R.ortho n) (F := fun w x => R.r n (g w).1 (g w).2 x)
    (F' := fun w x => (Dj (g w) x).comp G) hK hw (fun p hp => ?_) hB0 (aesm_comp_clm (hm _ (hmap hw)) G)
    (bddSymb_const _ (B * ‖G‖)) (fun x p hp => ?_) (fun x p hp => ?_) i l
  · obtain ⟨B1, hB1⟩ := hbdd _ (hmap hp).1 _ (hmap hp).2
    exact hB1.meas
  · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right (hb x _ (hmap hp)) (norm_nonneg _))
  · exact (hd x (g p) (hmap hp)).comp p (hg p).hasFDerivWithinAt hmap

/-- **Continuity of the derivative of an entry** on `K` (dominated convergence). -/
lemma entry_contOn (hc : ∀ x, ContinuousOn (fun w => Dj w x) (𝒰 ×ˢ H))
    (hm : ∀ w ∈ 𝒰 ×ˢ H, AEStronglyMeasurable (Dj w) (R.ν n)) (hb : ∀ x, ∀ w ∈ 𝒰 ×ˢ H, ‖Dj w x‖ ≤ B)
    {K : Set E} (g : E → (Fin q → ℝ) × N) (hgc : Continuous g) (G : E →L[ℝ] (Fin q → ℝ) × N)
    (hmap : MapsTo g K (𝒰 ×ˢ H)) (i l : Fin (m n)) :
    ContinuousOn (fun w => l2MatDer (R.ν n) (R.φ n) (fun x => (Dj (g w) x).comp G) i l) K :=
  continuousOn_l2MatDer (R.ortho n) (F' := fun w x => (Dj (g w) x).comp G)
    (fun _p hp => aesm_comp_clm (hm _ (hmap hp)) G) (bddSymb_const _ (B * ‖G‖))
    (fun x _p hp => (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right (hb x _ (hmap hp)) (norm_nonneg _)))
    (fun x => ((hc x).comp hgc.continuousOn hmap).clm_comp continuousOn_const) i l

end Entry

end L2Rep

/-! ### `SigC1Within` in the affine parameter -/

section Sig

variable {m : ℕ → ℕ} {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {X : Type*} [MeasurableSpace X]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Scalar multiples of a continuous family of linear forms (explicit instance path). -/
lemma contOn_const_smul_clm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E}
    {f : E → E →L[ℝ] ℝ} (hf : ContinuousOn f K) (c : ℝ) : ContinuousOn (fun w => c • f w) K :=
  (continuous_const_smul c : Continuous fun T : E →L[ℝ] ℝ => c • T).comp_continuousOn hf

/-- The derivative of `(u,p) ↦ (0, L p + c)`. -/
lemma hasFDerivAt_affZero (L : P →L[ℝ] N) (c : N) (x : (Fin q → ℝ) × P) :
    HasFDerivAt (fun x : (Fin q → ℝ) × P => ((0 : Fin q → ℝ), L x.2 + c))
      ((0 : ((Fin q → ℝ) × P) →L[ℝ] (Fin q → ℝ)).prod (L.comp (ContinuousLinearMap.snd ℝ (Fin q → ℝ) P))) x :=
  (hasFDerivAt_const (0 : Fin q → ℝ) x).prodMk ((L.hasFDerivAt.comp x hasFDerivAt_snd).add_const c)

/-- **`C¹` of the covariances within `K_T` from the `L²` representation** (as `sigC1Within_of_fin`): a whitening
`R.WhitensCov C.Sig V`, balls in `𝒰ₙ`, the joint `C¹` of the symbols on `𝒰ₙ × H` (`R.HC1on`) and bounded
measurable symbols (`R.BddOn`) give, in the affine parameter `ψ(p) = L p + η₀` (with `ψ⁻¹(H)` convex), derivative
fields `S'`, `S0'` of `(u,p) ↦ Σₙ(u,ψ p)`, `(u,p) ↦ Σₙ(0,ψ p)` within every `K_T`, continuous and symmetric. -/
theorem sigC1Within_of_l2 {C : CovData m q N} {R : L2Rep q N m X} {V : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ}
    (hW : R.WhitensCov C.Sig V) {𝒰 : ℕ → Set (Fin q → ℝ)} {H : Set N}
    (hball : ∀ T, ∀ᶠ n in atTop, Metric.closedBall 0 T ⊆ 𝒰 n) (hC1 : R.HC1on 𝒰 H) (hbdd : R.BddOn 𝒰 H)
    {r : ℕ} (L : EuclideanSpace ℝ (Fin r) →L[ℝ] N) (hHc : Convex ℝ (parSet L C.η₀ H)) :
    ∃ S' S0', SigC1Within (C.comp (fun p => L p + C.η₀) 0) (parSet L C.η₀ H) S' S0' := by
  classical
  set P := EuclideanSpace ℝ (Fin r)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hC1
  have hex : ∀ n, ∃ (Dj : (Fin q → ℝ) × N → X → ((Fin q → ℝ) × N) →L[ℝ] ℝ) (B : ℝ), N₀ ≤ n →
      (∀ x, ∀ w ∈ 𝒰 n ×ˢ H,
        HasFDerivWithinAt (fun w : (Fin q → ℝ) × N => R.r n w.1 w.2 x) (Dj w x) (𝒰 n ×ˢ H) w) ∧
      (∀ x, ContinuousOn (fun w => Dj w x) (𝒰 n ×ˢ H)) ∧
      (∀ w ∈ 𝒰 n ×ˢ H, AEStronglyMeasurable (Dj w) (R.ν n)) ∧
      ∀ x, ∀ w ∈ 𝒰 n ×ˢ H, ‖Dj w x‖ ≤ B := fun n => by
    by_cases h : N₀ ≤ n
    · obtain ⟨Dj, B, hD⟩ := hN₀ n h
      exact ⟨Dj, B, fun _ => hD⟩
    · exact ⟨0, 0, fun h' => absurd h' h⟩
  choose Dj B hDj using hex
  set g : (Fin q → ℝ) × P → (Fin q → ℝ) × N := fun x => (x.1, L x.2 + C.η₀)
  set G := (ContinuousLinearMap.fst ℝ (Fin q → ℝ) P).prod (L.comp (ContinuousLinearMap.snd ℝ (Fin q → ℝ) P))
  set g0 : (Fin q → ℝ) × P → (Fin q → ℝ) × N := fun x => ((0 : Fin q → ℝ), L x.2 + C.η₀)
  set G0 := (0 : ((Fin q → ℝ) × P) →L[ℝ] (Fin q → ℝ)).prod (L.comp (ContinuousLinearMap.snd ℝ (Fin q → ℝ) P))
  have hg : ∀ x, HasFDerivAt g G x := hasFDerivAt_affProd L C.η₀
  have hg0 : ∀ x, HasFDerivAt g0 G0 x := hasFDerivAt_affZero L C.η₀
  have hgc : Continuous g := continuous_fst.prodMk ((L.continuous.comp continuous_snd).add continuous_const)
  have hg0c : Continuous g0 := continuous_const.prodMk ((L.continuous.comp continuous_snd).add continuous_const)
  refine ⟨fun n w => sDer2 (V n) fun i l => l2MatDer (R.ν n) (R.φ n) (fun x => (Dj n (g w) x).comp G) i l,
    fun n w => sDer2 (V n) fun i l => l2MatDer (R.ν n) (R.φ n) (fun x => (Dj n (g0 w) x).comp G0) i l, ?_⟩
  intro T
  filter_upwards [hball |T|, eventually_ge_atTop N₀, hbdd] with n hU hn hbn
  obtain ⟨hd, hc, hm, hb⟩ := hDj n hn
  have hK := kT_subset (q := q) (H := parSet L C.η₀ H) hU
  have h0 : (0 : Fin q → ℝ) ∈ 𝒰 n := hU (Metric.mem_closedBall_self (abs_nonneg T))
  have hconv : Convex ℝ (kT (q := q) T (parSet L C.η₀ H)) := (convex_pi fun _ _ => convex_Icc _ _).prod hHc
  have hmap : MapsTo g (kT T (parSet L C.η₀ H)) (𝒰 n ×ˢ H) := fun x hx => ⟨(hK hx).1, (hK hx).2⟩
  have hmap0 : MapsTo g0 (kT T (parSet L C.η₀ H)) (𝒰 n ×ˢ H) := fun x hx => ⟨h0, (hK hx).2⟩
  have hfun : ∀ a b, (fun w : (Fin q → ℝ) × P => (C.comp (fun p => L p + C.η₀) 0).Sig n w.1 w.2 a b) =
      fun w => (V n * (V n)ᵀ) a b +
        ∑ i, ∑ l, (V n a i * V n b l) * l2Mat (R.ν n) (R.φ n) (R.r n (g w).1 (g w).2) i l :=
    fun a b => funext fun w => R.sig_apply hW n w.1 _ a b
  have hfun0 : ∀ a b, (fun w : (Fin q → ℝ) × P => (C.comp (fun p => L p + C.η₀) 0).Sig n 0 w.2 a b) =
      fun w => (V n * (V n)ᵀ) a b +
        ∑ i, ∑ l, (V n a i * V n b l) * l2Mat (R.ν n) (R.φ n) (R.r n (g0 w).1 (g0 w).2) i l :=
    fun a b => funext fun w => R.sig_apply hW n 0 _ a b
  refine ⟨fun w hw a b => ?_, fun w hw a b => ?_, fun a b => ?_, fun a b => ?_,
    fun w _ a b => sDer2_symm _ (fun i l => l2MatDer_symm _ i l) a b,
    fun w _ a b => sDer2_symm _ (fun i l => l2MatDer_symm _ i l) a b⟩
  · rw [hfun a b]
    exact (HasFDerivWithinAt.fun_sum fun i _ => HasFDerivWithinAt.fun_sum fun l _ =>
      (L2Rep.entry_hasDeriv hd hm hb hbn hconv g G hg hmap hw i l).const_mul _).const_add _
        |>.congr_fderiv (by simp [sDer2])
  · rw [hfun0 a b]
    exact (HasFDerivWithinAt.fun_sum fun i _ => HasFDerivWithinAt.fun_sum fun l _ =>
      (L2Rep.entry_hasDeriv hd hm hb hbn hconv g0 G0 hg0 hmap0 hw i l).const_mul _).const_add _
        |>.congr_fderiv (by simp [sDer2])
  · simp only [sDer2]
    exact continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun l _ =>
      contOn_const_smul_clm (L2Rep.entry_contOn hc hm hb g hgc G hmap i l) _
  · simp only [sDer2]
    exact continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun l _ =>
      contOn_const_smul_clm (L2Rep.entry_contOn hc hm hb g0 hg0c G0 hmap0 i l) _

end Sig

end MLEJets.Bridge
