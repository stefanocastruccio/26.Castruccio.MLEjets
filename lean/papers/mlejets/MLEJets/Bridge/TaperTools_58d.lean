import MLEJets.Bridge.PropSecondOrderPaper_58d
import MLEJets.Bridge.StratCells_53i
import MLEJets.Bridge.P1CorVerifyGridWitnessFull

/-!
# The tapered test polynomial on a grid

Paper: `supp/part2.tex`, Step 2 of the proof of `prop:secondlimit`: the taper `ψ_w` of a Lipschitz domain, `w = |ω|^{-1/4}`,
and the trigonometric polynomial `p(η) = h^d∑_tψ_w(t)e^{i⟨t,ω-η⟩}`.

* `parseval_58d`: `∫_{C_h}|∑c_je_{m_j}|² = (2π/h)^d∑|c_j|²`;
* `gridFT_le_58d`: `|p(η)| ≤ C(1+wδ_h(η-ω))^{-K}`, `h ≤ w`, `δ_h` the distance to the dual lattice;
* `exists_rep_58d`: a representative of `η-ω` of norm at most `δ_h(η-ω)`, with a shift from a finite set;
* `inS_58d`, `taper_count_58d`: the inner set and the Riemann sum of the taper.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace MLEJets.SecondR58d

open MeasureTheory GaussianLean GaussianLean.TaperGrid GaussianLean.Poisson GaussianLean.Christoffel GaussianLean.Taper
open MLEJets.Bridge Set Metric
open scoped InnerProductSpace ComplexConjugate ENNReal Real

variable {d n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-! ### Parseval on the cell -/

lemma int_exp_58d {h : ℝ} (hh : 0 < h) {k : ℤ} (hk : k ≠ 0) :
    ∫ t in Icc (-(π / h)) (π / h), Complex.exp (((t * (h * k) : ℝ) : ℂ) * Complex.I) = 0 := by
  have hp : 0 < π / h := by positivity
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
  have hc : ((h * k : ℝ) : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.2 (mul_ne_zero hh.ne' (Int.cast_ne_zero.2 hk))) Complex.I_ne_zero
  have e : ∀ t : ℝ, Complex.exp (((t * (h * k) : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((h * k : ℝ) : ℂ) * Complex.I * t) := fun t => by congr 1; push_cast; ring
  simp only [e]
  rw [integral_exp_mul_complex hc, div_eq_zero_iff]
  refine Or.inl (sub_eq_zero.2 (Complex.exp_eq_exp_iff_exists_int.2 ⟨k, ?_⟩))
  have hh' : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hh.ne'
  push_cast; field_simp; ring

/-- `∫_{C_h}conj(e_a)e_b = (2π/h)^dδ_{ab}`. -/
lemma gwave_orth_58d {h : ℝ} (hh : 0 < h) (a b : Fin d → ℤ) :
    ∫ ω in Ch h, conj (gwave h a ω) * gwave h b ω = if a = b then (((2 * π / h) ^ d : ℝ) : ℂ) else 0 := by
  split_ifs with hab
  · subst hab
    have : ∀ ω : E, conj (gwave h a ω) * gwave h a ω = 1 := fun ω => by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_gwave]; simp
    simp only [this]
    rw [setIntegral_const, volume_real_Ch hh]; simp
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 hab
    have e : ∀ y : Fin d → ℝ, conj (gwave h a (WithLp.toLp 2 y)) * gwave h b (WithLp.toLp 2 y) =
        ∏ j, Complex.exp (((y j * (h * ((a j - b j : ℤ) : ℝ)) : ℝ) : ℂ) * Complex.I) := fun y => by
      rw [conj_gwave_mul, Complex.ofReal_cos, Complex.ofReal_sin, ← Complex.exp_mul_I, ← Complex.exp_sum]
      congr 1
      rw [← Finset.sum_mul, Complex.ofReal_sum]
      congr 1
    rw [setIntegral_Ch_eq_ccell]
    simp only [e]
    have hc : (ccell h : Set (Fin d → ℝ)) = univ.pi fun _ => Icc (-(π / h)) (π / h) := by
      ext y; simp only [ccell, abs_le, Set.mem_pi, Set.mem_setOf_eq, Set.mem_univ, true_implies, Set.mem_Icc]
    rw [hc, volume_pi, Measure.restrict_pi_pi,
      integral_fintype_prod_eq_prod (𝕜 := ℂ) (fun j (t : ℝ) => Complex.exp (((t * (h * ((a j - b j : ℤ) : ℝ)) : ℝ) : ℂ) * Complex.I))]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (int_exp_58d hh (sub_ne_zero.2 hi))

lemma isFin_Ch_58d (h : ℝ) : IsFiniteMeasure (volume.restrict (Ch h : Set E)) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact (volume_Ch_ne_top h).lt_top⟩

theorem parseval_58d {h : ℝ} (hh : 0 < h) {m : Fin n → Fin d → ℤ} (hm : Function.Injective m) (c : Fin n → ℂ) :
    ∫ ω in Ch h, ‖∑ j, c j * gwave h (m j) ω‖ ^ 2 = (2 * π / h) ^ d * ∑ j, ‖c j‖ ^ 2 := by
  have hi : ∀ j k, IntegrableOn (fun ω : E => conj (c j) * c k * (conj (gwave h (m j) ω) * gwave h (m k) ω)) (Ch h) :=
    fun j k => (continuous_const.mul ((Complex.continuous_conj.comp (continuous_gwave h _)).mul
      (continuous_gwave h _))).continuousOn.integrableOn_compact (isCompact_Ch h)
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  have e : ∀ ω : E, ((‖∑ j, c j * gwave h (m j) ω‖ ^ 2 : ℝ) : ℂ) =
      ∑ j, ∑ k, conj (c j) * c k * (conj (gwave h (m j) ω) * gwave h (m k) ω) := fun ω => by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [map_mul]; ring
  simp only [e]
  rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => hi j k]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_finsetSum _ fun k _ => hi j k, Finset.sum_eq_single j]
  · rw [integral_const_mul, gwave_orth_58d hh, if_pos rfl, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
    push_cast; ring
  · intro k _ hk
    rw [integral_const_mul, gwave_orth_58d hh, if_neg fun h' => hk (hm h').symm, mul_zero]
  · simp

/-! ### The dual lattice -/

/-- The finite set of shifts. -/
def box_58d (d : ℕ) : Finset (Fin d → ℤ) := Fintype.piFinset fun _ => Finset.Icc (-1) 1

lemma dualPt_add_58d (h : ℝ) (p q : Fin d → ℤ) : (dualPt h (p + q) : E) = dualPt h p + dualPt h q := by
  ext i; simp [dualPt, GaussianLean.latticePt]; ring

lemma exists_rep_58d {h : ℝ} (hh : 0 < h) {ω η : E} (hω : ω ∈ Ch h) (hη : η ∈ Ch h) :
    ∃ p ∈ box_58d d, ‖η - ω + dualPt h p‖ ≤ GaussianLean.distH h (η - ω) := by
  have hp : 0 < π / h := by positivity
  have h2 : 2 * π / h = 2 * (π / h) := by ring
  set q : Fin d → ℤ := fun i => if π / h < (η - ω) i then -1 else if (η - ω) i < -(π / h) then 1 else 0 with hq
  have hmem : η - ω + dualPt h q ∈ (Ch h : Set E) := fun i => by
    have h1 := abs_le.1 (hω i); have h3 := abs_le.1 (hη i)
    have e : (η - ω + dualPt h q) i = (η - ω) i + 2 * (π / h) * (q i : ℝ) := by
      simp [dualPt, GaussianLean.latticePt, h2]
    have e2 : (η - ω) i = η i - ω i := rfl
    rw [e, abs_le]
    simp only [hq]
    split_ifs with h4 h5 <;> push_cast <;> constructor <;> linarith
  refine ⟨q, ?_, (norm_le_distH_of_mem_Ch hh hmem).trans (le_ciInf fun p => ?_)⟩
  · refine Fintype.mem_piFinset.2 fun i => ?_
    simp only [hq]; split_ifs <;> simp
  · have := GaussianLean.distH_le h (η - ω + dualPt h q) (p - q)
    refine this.trans (le_of_eq ?_)
    congr 1
    have := dualPt_add_58d h q (p - q)
    rw [add_sub_cancel] at this
    rw [add_assoc, ← this]

lemma continuous_distH_58d (h : ℝ) : Continuous (GaussianLean.distH h : E → ℝ) := by
  refine (LipschitzWith.of_le_add_mul 1 fun x y => ?_).continuous
  rw [NNReal.coe_one, one_mul, dist_eq_norm]
  exact distH_le_add h x y

/-- The dominating function of the tail. -/
def gT_58d (h : ℝ) (ω η : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ p ∈ box_58d d, (1 + ‖η - ω + dualPt h p‖) ^ (-((d : ℝ) + 1))

lemma gT_int_58d : ∃ G : ℝ, 0 < G ∧ ∀ (h : ℝ) (ω : E), (Integrable (gT_58d h ω)) ∧
    (∀ η, 0 ≤ gT_58d h ω η) ∧ ∫ η, gT_58d h ω η ≤ G := by
  have h0 : Integrable (fun u : E => (1 + ‖u‖) ^ (-((d : ℝ) + 1))) := integrable_one_add_norm (by simp)
  have hJ : 0 ≤ ∫ u : E, (1 + ‖u‖) ^ (-((d : ℝ) + 1)) := integral_nonneg fun u => by positivity
  have hs : ∀ (h : ℝ) (ω : E) p, Integrable (fun η : E => (1 + ‖η - ω + dualPt h p‖) ^ (-((d : ℝ) + 1))) := fun h ω p => by
    have := h0.comp_add_right (-ω + dualPt h p)
    refine this.congr (ae_of_all _ fun η => ?_)
    simp only; rw [sub_eq_add_neg, add_assoc]
  refine ⟨(box_58d d).card * (∫ u : E, (1 + ‖u‖) ^ (-((d : ℝ) + 1))) + 1, by positivity, fun h ω =>
    ⟨integrable_finsetSum _ fun p _ => hs h ω p, fun η => Finset.sum_nonneg fun p _ => by positivity, ?_⟩⟩
  unfold gT_58d
  rw [integral_finsetSum _ fun p _ => hs h ω p]
  have : ∀ p, ∫ η : E, (1 + ‖η - ω + dualPt h p‖) ^ (-((d : ℝ) + 1)) = ∫ u : E, (1 + ‖u‖) ^ (-((d : ℝ) + 1)) := fun p => by
    rw [← integral_add_right_eq_self (fun u : E => (1 + ‖u‖) ^ (-((d : ℝ) + 1))) (-ω + dualPt h p)]
    refine integral_congr_ae (ae_of_all _ fun η => ?_)
    simp only; rw [sub_eq_add_neg, add_assoc]
  simp only [this, Finset.sum_const, nsmul_eq_mul]
  linarith

/-! ### Decay of the test polynomial -/

theorem gridFT_le_58d {φ : E → ℝ} (hφ : Moll_56e φ) {K : ℝ} (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : Set E) (w h : ℝ), MeasurableSet S → Bornology.IsBounded S → 0 < h → h ≤ w → ∀ ω η : E,
      ‖gridFT h (smInd_56e φ S w) ω η‖ ≤ volume.real S * C * (1 + w * GaussianLean.distH h (η - ω)) ^ (-K) := by
  have hL : (d : ℝ) < (d : ℝ) + 1 := by linarith
  obtain ⟨C, hC, hdec⟩ := smInd_decay_56e hφ (K + ((d : ℝ) + 1))
  have hF : 0 ≤ GaussianLean.foldOneConst 1 ((d : ℝ) + 1) d := GaussianLean.foldOneConst_nonneg zero_le_one
  refine ⟨C * GaussianLean.foldOneConst 1 ((d : ℝ) + 1) d, by positivity, fun S w h hS hSb hh hhw ω η => ?_⟩
  have hw : 0 < w := hh.trans_le hhw
  set δ := GaussianLean.distH h (η - ω)
  have hδ : 0 ≤ δ := GaussianLean.distH_nonneg _ _
  set P := volume.real S * C * (1 + w * δ) ^ (-K)
  have hP : 0 ≤ P := by positivity
  have hsum := hasSum_gridFT (smInd_taper_56e hφ hS hSb hw) hh ω η
  have hh' : 0 < h / w := by positivity
  have hh1 : h / w ≤ 1 := (div_le_one hw).2 hhw
  have hterm : ∀ q : Fin d → ℤ, ‖chiHat (smInd_56e φ S w) (η - ω + (2 * π / h) • zE q)‖ ≤
      P * (1 + ‖w • (η - ω) + dualPt (h / w) q‖) ^ (-((d : ℝ) + 1)) := fun q => by
    set ξ := η - ω + (2 * π / h) • (zE q : E)
    have h1 : δ ≤ ‖ξ‖ := by
      have := GaussianLean.distH_le h (η - ω) q
      rwa [latticePt_eq_smul_zE] at this
    have h2 : ‖w • (η - ω) + dualPt (h / w) q‖ = w * ‖ξ‖ := by
      have : w • (η - ω) + dualPt (h / w) q = w • ξ := by
        simp only [dualPt, latticePt_eq_smul_zE, ξ, smul_add, smul_smul]
        congr 2; field_simp
      rw [this, norm_smul, Real.norm_eq_abs, abs_of_pos hw]
    have h3 := hdec S w hS hSb hw (-ξ)
    rw [norm_neg] at h3
    rw [h2]
    refine h3.trans ?_
    have h4 : 0 < 1 + w * ‖ξ‖ := by positivity
    rw [neg_add, Real.rpow_add h4]
    have h5 : (1 + w * ‖ξ‖) ^ (-K) ≤ (1 + w * δ) ^ (-K) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by gcongr) (by linarith)
    calc (volume S).toReal * C * ((1 + w * ‖ξ‖) ^ (-K) * (1 + w * ‖ξ‖) ^ (-((d : ℝ) + 1)))
        = (volume S).toReal * C * (1 + w * ‖ξ‖) ^ (-K) * (1 + w * ‖ξ‖) ^ (-((d : ℝ) + 1)) := by ring
      _ ≤ _ := by simp only [P, Measure.real]; gcongr
  have hlat := tsum_lattice_rpow_le (d := d) hh' hh1 hL (w • (η - ω))
  have hE : ‖gridFT h (smInd_56e φ S w) ω η‖ₑ ≤ ENNReal.ofReal (P * GaussianLean.foldOneConst 1 ((d : ℝ) + 1) d) := by
    rw [← hsum.tsum_eq]
    refine enorm_tsum_le_tsum_enorm.trans ?_
    calc ∑' q : Fin d → ℤ, ‖chiHat (smInd_56e φ S w) (η - ω + (2 * π / h) • zE q)‖ₑ
        ≤ ∑' q : Fin d → ℤ, ENNReal.ofReal P * ENNReal.ofReal ((1 + ‖w • (η - ω) + dualPt (h / w) q‖) ^ (-((d : ℝ) + 1))) :=
          ENNReal.tsum_le_tsum fun q => by
            rw [← ENNReal.ofReal_mul hP, ← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hterm q)
      _ ≤ _ := by rw [ENNReal.tsum_mul_left, ENNReal.ofReal_mul hP]; gcongr
  rw [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (by positivity)] at hE
  refine hE.trans (le_of_eq ?_)
  simp only [P]; ring

/-! ### The taper -/

/-- The interior of the set of points whose closed `w`-ball lies in `D`. -/
def inS_58d (D : Set (EuclideanSpace ℝ (Fin d))) (w : ℝ) : Set (EuclideanSpace ℝ (Fin d)) := interior {x | closedBall x w ⊆ D}

lemma inS_sub_58d {D : Set E} {w : ℝ} (hw : 0 < w) : inS_58d D w ⊆ D := fun _ hx =>
  (interior_subset hx : closedBall _ w ⊆ D) (mem_closedBall_self hw.le)

lemma taper_zero_58d {φ : E → ℝ} (hφ : Moll_56e φ) {D : Set E} {w : ℝ} (hw : 0 < w) {y : E} (hy : y ∉ D) :
    smInd_56e φ (inS_58d D w) w y = 0 :=
  smInd_zero_56e hφ hw (Set.disjoint_left.2 fun z hz hzS =>
    hy ((interior_subset hzS : closedBall z w ⊆ D) (by rw [mem_closedBall, dist_comm]; exact hz)))

lemma taper_one_58d {φ : E → ℝ} (hφ : Moll_56e φ) {D : Set E} {w : ℝ} (hw : 0 < w) {y : E} (hy : closedBall y (3 * w) ⊆ D) :
    smInd_56e φ (inS_58d D w) w y = 1 := by
  refine smInd_one_56e hφ hw ((closedBall_subset_ball (by linarith : w < 2 * w)).trans (interior_maximal (fun x hx => ?_) isOpen_ball))
  refine (closedBall_subset_closedBall' ?_).trans hy
  have := mem_ball.1 hx
  linarith

/-- The Riemann sums of the taper over the grid points of `D`: `h^d∑ψ² ≥ |D̄| - C(3w + √d h)`. -/
theorem taper_count_58d {D : Set E} (hD : Bornology.IsBounded D) (hL : LipBoundary_56e D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (φ : E → ℝ), Moll_56e φ → ∀ w h : ℝ, 0 < w → 0 < h → 3 * w + √d * h ≤ 4 →
      ∀ (n : ℕ) (m : Fin n → Fin d → ℤ), (∀ z, (∃ k, m k = z) ↔ h • (zE z : E) ∈ D) →
      (volume (closure D)).toReal - C * (3 * w + √d * h) ≤ h ^ d * ∑ j, smInd_56e φ (inS_58d D w) w (h • zE (m j)) ^ 2 := by
  classical
  obtain ⟨C, hC, hvol⟩ := volume_inner_56e hD hL
  refine ⟨C, hC, fun φ hφ w h hw hh h4 n m hm => ?_⟩
  set ψ := smInd_56e φ (inS_58d D w) w
  have h1 := hvol (3 * w + √d * h) (by positivity) h4
  set J := Finset.univ.filter fun j : Fin n => ψ (h • zE (m j)) = 1
  have hsub : {x : E | closedBall x (3 * w + √d * h) ⊆ D} ⊆ ⋃ j ∈ J, AsymptoticStats.RandomDesign.cube h (m j) := by
    intro x hx
    have hxc := AsymptoticStats.RandomDesign.mem_cube_floor hh x
    set z : Fin d → ℤ := fun i => ⌊x i / h⌋
    have hzc : h • (zE z : E) ∈ AsymptoticStats.RandomDesign.cube h z := fun i => by
      simp only [zE, PiLp.smul_apply, smul_eq_mul]
      constructor
      · exact le_rfl
      · simp only [zvec]; nlinarith
    have hdist := AsymptoticStats.RandomDesign.dist_le_of_mem_cube hh hzc hxc
    have hb : closedBall (h • (zE z : E)) (3 * w) ⊆ D := (closedBall_subset_closedBall' (by linarith)).trans hx
    obtain ⟨j, hj⟩ := (hm z).2 (hb (mem_closedBall_self (by positivity)))
    refine mem_iUnion₂.2 ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, by rw [hj]; exact hxc⟩
    rw [hj]; exact taper_one_58d hφ hw hb
  have h2 : ENNReal.ofReal ((volume (closure D)).toReal - C * (3 * w + √d * h)) ≤ ENNReal.ofReal (J.card * h ^ d) := by
    refine h1.trans ((measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans (le_of_eq ?_)))
    simp only [MLEJets.StratInfoR53i.volume_cube_53i hh, Finset.sum_const, nsmul_eq_mul]
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at h2
  refine h2.trans ?_
  rw [mul_comm]
  gcongr
  calc (J.card : ℝ) = ∑ j ∈ J, ψ (h • zE (m j)) ^ 2 := by
        rw [Finset.sum_congr rfl fun j hj => by rw [(Finset.mem_filter.1 hj).2, one_pow]]; simp
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ => sq_nonneg _

end MLEJets.SecondR58d
