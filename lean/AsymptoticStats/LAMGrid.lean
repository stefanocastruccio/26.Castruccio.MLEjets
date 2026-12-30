import AsymptoticStats.LAMBayes
import AsymptoticStats.Profile
import GaussianLean.Densities.Density

/-!
# The Gaussian shift Bayes bound on grids, and the local asymptotic minimax theorem

Proves `LimitBayesBoundSets q` (see `LAMBayes.lean`), hence, via
`lamStatement_of_limitBayesBoundSets`, **`LAMStatement q` unconditionally** (`lamStatement_holds`).

Proof (in `x = Γ⁻¹z` coordinates, `φ` the density of `N(0, Γ⁻¹)`): the likelihood
`e^{⟪h,Γx⟫ - ½hᵀΓh} φ(x) = φ(x - h)` (`mvGaussianPDFReal_inv_mul_exp`), so
`|I| = ∫ ∑_h φ(x - h) dx ≤ ∫ φ G(Γ·) + ∫ sup_t ∑_{h ∈ I, t-h ∈ C} φ(x - h) dx`. On the grid
`I = (1/n)ℤ^q ∩ [-n², n²]^q` the open cells `h + Q` (`Q` the cube of side `1/n`) are disjoint;
by a symmetrisation (Jensen) argument `vol(Q) φ(y) ≤ e^{c/n²} ∫_Q φ(y - w) dw`, so the posterior
mass of `t - C` is at most `n^q e^{c/n²} N(0,Γ⁻¹)((x - t) + C + B̄_r) ≤ n^q e^{c/n²} N(C + B̄_r)`
by **Anderson's lemma**, uniformly in `x, t`. Integrating this bound over the cube of half-width
`n² + n` and the trivial bound outside it (Gaussian tails beyond distance `n`) gives
`1 ≤ |I|⁻¹ ∫ G dN(0,Γ) + e^{c/n²}(1+1/n)^q N(C + B̄_{q/(2n)}) + N(‖y‖ ≥ n)`
(`one_le_lamGrid_bayes`), and `N(C + B̄_r) → N(C)` for closed `C`.

Everything except the final two theorems is general (Gaussian densities, cubes, grids, limits).
-/

open MeasureTheory ProbabilityTheory Filter Matrix WithLp Set Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Pointwise

namespace AsymptoticStats

open GaussianLean.Density

variable {q : ℕ}

theorem dotProduct_mulVec_symm {Γ : Matrix (Fin q) (Fin q) ℝ} (hΓ : Γᵀ = Γ) (x h : Fin q → ℝ) :
    x ⬝ᵥ Γ *ᵥ h = h ⬝ᵥ Γ *ᵥ x := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hΓ, dotProduct_comm]

/-- Gaussian shift identity: `φ(x) e^{⟪h, Γx⟫ - ½ hᵀΓh} = φ(x - h)` for `φ` the density of
`N(0, Γ⁻¹)`. -/
theorem mvGaussianPDFReal_inv_mul_exp {Γ : Matrix (Fin q) (Fin q) ℝ} (hΓ : Γ.PosDef)
    (x h : EuclideanSpace ℝ (Fin q)) :
    mvGaussianPDFReal Γ⁻¹ x * Real.exp (⟪h, matCLM Γ x⟫ - h.ofLp ⬝ᵥ Γ *ᵥ h.ofLp / 2) =
      mvGaussianPDFReal Γ⁻¹ (x - h) := by
  have hT : Γᵀ = Γ := by simpa [conjTranspose_eq_transpose_of_trivial] using hΓ.isHermitian.eq
  unfold mvGaussianPDFReal
  rw [nonsing_inv_nonsing_inv Γ (isUnit_iff_ne_zero.2 hΓ.det_pos.ne'), mul_assoc, ← Real.exp_add]
  congr 2
  rw [EuclideanSpace.inner_eq_star_dotProduct, matCLM_ofLp, ofLp_sub]
  simp only [star_trivial, sub_dotProduct, mulVec_sub, dotProduct_sub]
  rw [dotProduct_comm (Γ *ᵥ x.ofLp), dotProduct_mulVec_symm hT h.ofLp x.ofLp]
  ring


theorem two_le_exp_add_exp_neg (s : ℝ) : 2 ≤ Real.exp s + Real.exp (-s) := by
  linarith [Real.add_one_le_exp s, Real.add_one_le_exp (-s)]

/-- **Symmetrisation (Jensen) bound**: for an odd function `f` and a symmetric set `Q`,
`vol(Q) ≤ ∫_Q e^f`. -/
theorem volume_le_setLIntegral_exp_of_odd {f : EuclideanSpace ℝ (Fin q) → ℝ} (hf : Measurable f)
    (hodd : ∀ w, f (-w) = -f w) {Q : Set (EuclideanSpace ℝ (Fin q))} (hQ : MeasurableSet Q)
    (hQs : ∀ w ∈ Q, -w ∈ Q) :
    volume Q ≤ ∫⁻ w in Q, ENNReal.ofReal (Real.exp (f w)) := by
  have hsym : ∫⁻ w in Q, ENNReal.ofReal (Real.exp (-f w)) =
      ∫⁻ w in Q, ENNReal.ofReal (Real.exp (f w)) := by
    rw [← lintegral_indicator hQ, ← lintegral_indicator hQ,
      ← lintegral_neg_eq_self (fun w => Q.indicator (fun w => ENNReal.ofReal (Real.exp (-f w))) w)]
    congr 1
    ext w
    by_cases hw : w ∈ Q
    · simp [hw, hQs w hw, hodd]
    · have : -w ∉ Q := fun h => hw (by simpa using hQs _ h)
      simp [hw, this]
  have hm1 : Measurable fun w => ENNReal.ofReal (Real.exp (f w)) := by fun_prop
  have h2 : 2 * volume Q ≤ 2 * ∫⁻ w in Q, ENNReal.ofReal (Real.exp (f w)) := by
    calc 2 * volume Q = ∫⁻ _w in Q, 2 := by rw [setLIntegral_const, mul_comm]
      _ ≤ ∫⁻ w in Q, (ENNReal.ofReal (Real.exp (f w)) + ENNReal.ofReal (Real.exp (-f w))) := by
          refine lintegral_mono fun w => ?_
          rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
          have := two_le_exp_add_exp_neg (f w)
          calc (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by simp
            _ ≤ _ := ENNReal.ofReal_le_ofReal this
      _ = 2 * ∫⁻ w in Q, ENNReal.ofReal (Real.exp (f w)) := by
          rw [lintegral_add_left hm1, hsym, two_mul]
  exact (ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top).1 h2


/-- **Cell-average bound for the Gaussian density**: if `wᵀΓw/2 ≤ c` on a symmetric set `Q`, then
`vol(Q) φ(y) ≤ e^c ∫_Q φ(y - w) dw` for `φ` the density of `N(0, Γ⁻¹)`. -/
theorem volume_mul_mvGaussianPDF_le {Γ : Matrix (Fin q) (Fin q) ℝ} (hΓ : Γ.PosDef)
    {Q : Set (EuclideanSpace ℝ (Fin q))} (hQ : MeasurableSet Q) (hQs : ∀ w ∈ Q, -w ∈ Q) {c : ℝ}
    (hc : ∀ w ∈ Q, w.ofLp ⬝ᵥ Γ *ᵥ w.ofLp / 2 ≤ c) (y : EuclideanSpace ℝ (Fin q)) :
    volume Q * mvGaussianPDF Γ⁻¹ y ≤
      ENNReal.ofReal (Real.exp c) * ∫⁻ w in Q, mvGaussianPDF Γ⁻¹ (y - w) := by
  set f : EuclideanSpace ℝ (Fin q) → ℝ := fun w => ⟪w, matCLM Γ y⟫ with hf
  have hfm : Measurable f := by fun_prop
  have hodd : ∀ w, f (-w) = -f w := fun w => by simp [hf, inner_neg_left]
  have hφ0 : 0 ≤ mvGaussianPDFReal Γ⁻¹ y := (mvGaussianPDFReal_pos hΓ.inv y).le
  calc volume Q * mvGaussianPDF Γ⁻¹ y
      ≤ (∫⁻ w in Q, ENNReal.ofReal (Real.exp (f w))) * mvGaussianPDF Γ⁻¹ y := by
        gcongr; exact volume_le_setLIntegral_exp_of_odd hfm hodd hQ hQs
    _ = ∫⁻ w in Q, ENNReal.ofReal (mvGaussianPDFReal Γ⁻¹ y * Real.exp (f w)) := by
        rw [← lintegral_mul_const' _ _ (mvGaussianPDF_ne_top _ _)]
        refine lintegral_congr fun w => ?_
        rw [mvGaussianPDF, ← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_comm]
    _ ≤ ∫⁻ w in Q, ENNReal.ofReal (Real.exp c * mvGaussianPDFReal Γ⁻¹ (y - w)) := by
        refine setLIntegral_mono' hQ fun w hw => ENNReal.ofReal_le_ofReal ?_
        rw [← mvGaussianPDFReal_inv_mul_exp hΓ y w]
        have h1 : Real.exp (f w) ≤
            Real.exp c * Real.exp (⟪w, matCLM Γ y⟫ - w.ofLp ⬝ᵥ Γ *ᵥ w.ofLp / 2) := by
          rw [← Real.exp_add]
          exact Real.exp_le_exp.2 (by have := hc w hw; simp only [hf]; linarith)
        calc mvGaussianPDFReal Γ⁻¹ y * Real.exp (f w)
            ≤ mvGaussianPDFReal Γ⁻¹ y *
              (Real.exp c * Real.exp (⟪w, matCLM Γ y⟫ - w.ofLp ⬝ᵥ Γ *ᵥ w.ofLp / 2)) :=
              mul_le_mul_of_nonneg_left h1 hφ0
          _ = _ := by ring
    _ = ENNReal.ofReal (Real.exp c) * ∫⁻ w in Q, mvGaussianPDF Γ⁻¹ (y - w) := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun w => ?_
        rw [mvGaussianPDF, ENNReal.ofReal_mul (Real.exp_pos _).le]


/-- **Lattice sum bound via Anderson's lemma**: if the cells `h + Q` (`h ∈ s`) are disjoint and
`t - h - w ∈ C'` for `h ∈ s`, `w ∈ Q`, with `C'` convex symmetric measurable, then
`vol(Q) ∑_{h ∈ s} φ(x - h) ≤ e^c N(0, Γ⁻¹)(C')` (`φ` the density of `N(0, Γ⁻¹)`), uniformly in
`x` and `t`. -/
theorem volume_mul_sum_mvGaussianPDF_le {Γ : Matrix (Fin q) (Fin q) ℝ} (hΓ : Γ.PosDef)
    {Q : Set (EuclideanSpace ℝ (Fin q))} (hQ : MeasurableSet Q) (hQs : ∀ w ∈ Q, -w ∈ Q) {c : ℝ}
    (hc : ∀ w ∈ Q, w.ofLp ⬝ᵥ Γ *ᵥ w.ofLp / 2 ≤ c) {C' : Set (EuclideanSpace ℝ (Fin q))}
    (hC'c : Convex ℝ C') (hC's : ∀ x ∈ C', -x ∈ C') (hC'm : MeasurableSet C')
    (s : Finset (EuclideanSpace ℝ (Fin q))) (t x : EuclideanSpace ℝ (Fin q))
    (hdisj : ∀ v, ∀ h ∈ s, ∀ h' ∈ s, v - h ∈ Q → v - h' ∈ Q → h = h')
    (hsub : ∀ h ∈ s, ∀ w ∈ Q, t - h - w ∈ C') :
    volume Q * ∑ h ∈ s, mvGaussianPDF Γ⁻¹ (x - h) ≤
      ENNReal.ofReal (Real.exp c) * multivariateGaussian 0 Γ⁻¹ C' := by
  set φ := mvGaussianPDF Γ⁻¹ with hφ
  have hφm : Measurable φ := measurable_mvGaussianPDF _
  set D := (x - t) +ᵥ C' with hD
  have hDm : MeasurableSet D := hC'm.const_vadd _
  have hmemD : ∀ v, x - v ∈ D ↔ t - v ∈ C' := fun v => by
    rw [hD, mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add]
    constructor <;> intro h <;> convert h using 1 <;> abel
  have hterm : ∀ h, ∫⁻ w in Q, φ (x - h - w) =
      ∫⁻ v, Q.indicator 1 (v - h) * φ (x - v) := fun h => by
    rw [← lintegral_indicator hQ, ← lintegral_sub_right_eq_self _ h]
    refine lintegral_congr fun v => ?_
    by_cases hv : v - h ∈ Q
    · simp [hv, sub_sub_sub_cancel_right]
    · simp [hv]
  have hpt : ∀ v, ∑ h ∈ s, Q.indicator 1 (v - h) * φ (x - v) ≤ D.indicator 1 (x - v) * φ (x - v) := by
    intro v
    rw [← Finset.sum_mul]
    gcongr
    by_cases hex : ∃ h0 ∈ s, v - h0 ∈ Q
    · obtain ⟨h0, hh0, hv0⟩ := hex
      have hvD : x - v ∈ D := by
        rw [hmemD]
        have := hsub h0 hh0 (v - h0) hv0
        convert this using 1; abel
      rw [Finset.sum_eq_single h0 (fun b hb hb0 => by
        have : v - b ∉ Q := fun hb' => hb0 (hdisj v b hb h0 hh0 hb' hv0)
        simp [this]) (fun h => absurd hh0 h)]
      simp [hv0, hvD]
    · push Not at hex
      rw [Finset.sum_eq_zero fun h hh => by simp [hex h hh]]
      exact zero_le
  rw [Finset.mul_sum]
  calc ∑ h ∈ s, volume Q * φ (x - h)
      ≤ ∑ h ∈ s, ENNReal.ofReal (Real.exp c) * ∫⁻ w in Q, φ (x - h - w) :=
        Finset.sum_le_sum fun h _ => volume_mul_mvGaussianPDF_le hΓ hQ hQs hc (x - h)
    _ = ENNReal.ofReal (Real.exp c) * ∫⁻ v, ∑ h ∈ s, Q.indicator 1 (v - h) * φ (x - v) := by
        rw [← Finset.mul_sum, lintegral_finsetSum _ fun h _ => by
          exact ((measurable_one.indicator hQ).comp (measurable_sub_const h)).mul
            (hφm.comp (measurable_const.sub measurable_id))]
        simp_rw [hterm]
    _ ≤ ENNReal.ofReal (Real.exp c) * ∫⁻ v, D.indicator 1 (x - v) * φ (x - v) := by
        gcongr with v; exact hpt v
    _ = ENNReal.ofReal (Real.exp c) * multivariateGaussian 0 Γ⁻¹ D := by
        rw [lintegral_sub_left_eq_self (fun y => D.indicator 1 y * φ y) x,
          multivariateGaussian_eq_withDensity hΓ.inv, withDensity_apply _ hDm,
          ← lintegral_indicator hDm]
        congr 1
        refine lintegral_congr fun y => ?_
        by_cases hy : y ∈ D <;> simp [hy, hφ]
    _ ≤ _ := mul_le_mul_right (anderson_multivariateGaussian _ hC'c hC's hC'm _) _


/-! ### Cubes and grids -/

/-- The open coordinate cube `{w | ∀ i, |wᵢ| < a}`. -/
def coordCube (q : ℕ) (a : ℝ) : Set (EuclideanSpace ℝ (Fin q)) := {w | ∀ i, |w i| < a}

theorem coordCube_eq (a : ℝ) :
    coordCube q a = (ofLp : EuclideanSpace ℝ (Fin q) → (Fin q → ℝ)) ⁻¹'
      (Set.pi univ fun _ => Ioo (-a) a) := by
  ext w; simp [coordCube, abs_lt]

theorem measurableSet_coordCube (a : ℝ) : MeasurableSet (coordCube q a) := by
  rw [coordCube_eq]
  exact (MeasurableSet.univ_pi fun _ => measurableSet_Ioo).preimage (by fun_prop)

theorem volume_coordCube (a : ℝ) : volume (coordCube q a) = ENNReal.ofReal (2 * a) ^ q := by
  rw [coordCube_eq, (PiLp.volume_preserving_ofLp (Fin q)).measure_preimage
    (MeasurableSet.univ_pi fun _ => measurableSet_Ioo).nullMeasurableSet, Real.volume_pi_Ioo]
  simp [two_mul]

theorem neg_mem_coordCube {a : ℝ} {w : EuclideanSpace ℝ (Fin q)} (hw : w ∈ coordCube q a) :
    -w ∈ coordCube q a := fun i => by simpa using hw i

theorem norm_le_of_mem_coordCube {a : ℝ} {w : EuclideanSpace ℝ (Fin q)} (hw : w ∈ coordCube q a) :
    ‖w‖ ≤ q * a := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp [Subsingleton.elim w 0]
  have ha : 0 ≤ a := (abs_nonneg _).trans (hw ⟨0, hq⟩).le
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  calc ∑ i, ‖w i‖ ^ 2 ≤ ∑ _i : Fin q, a ^ 2 := Finset.sum_le_sum fun i _ => by
        rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hw i).le 2
    _ = q * a ^ 2 := by simp
    _ ≤ (q * a) ^ 2 := by
        have : (1 : ℝ) ≤ q := by exact_mod_cast hq
        nlinarith [sq_nonneg a]

theorem quad_le_of_mem_coordCube (Γ : Matrix (Fin q) (Fin q) ℝ) {a : ℝ}
    {w : EuclideanSpace ℝ (Fin q)} (hw : w ∈ coordCube q a) :
    w.ofLp ⬝ᵥ Γ *ᵥ w.ofLp / 2 ≤ (∑ i, ∑ j, |Γ i j|) * a ^ 2 := by
  have hb : |w.ofLp ⬝ᵥ Γ *ᵥ w.ofLp| ≤ (∑ i, ∑ j, |Γ i j|) * a ^ 2 := by
    simp only [dotProduct, mulVec, Finset.mul_sum, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    have hi := hw i
    have hj := hw j
    simp only [abs_mul]
    have h1 : |w.ofLp i| ≤ a := (hw i).le
    have h2 : |w.ofLp j| ≤ a := (hw j).le
    have ha : 0 ≤ a := (abs_nonneg _).trans h1
    calc |w.ofLp i| * (|Γ i j| * |w.ofLp j|) ≤ a * (|Γ i j| * a) := by
          gcongr
      _ = |Γ i j| * a ^ 2 := by ring
  have := le_abs_self (w.ofLp ⬝ᵥ Γ *ᵥ w.ofLp)
  have h0 := abs_nonneg (w.ofLp ⬝ᵥ Γ *ᵥ w.ofLp)
  linarith


/-- The grid `(1/n)ℤ^q ∩ [-n², n²]^q`. -/
noncomputable def lamGrid (q n : ℕ) : Finset (EuclideanSpace ℝ (Fin q)) :=
  (Fintype.piFinset fun _ : Fin q => Finset.Icc (-((n : ℤ) ^ 3)) ((n : ℤ) ^ 3)).image
    fun m => toLp 2 fun i => (m i : ℝ) / n

theorem card_lamGrid {n : ℕ} (hn : 0 < n) : (lamGrid q n).card = (2 * n ^ 3 + 1) ^ q := by
  rw [lamGrid, Finset.card_image_of_injective, Fintype.card_piFinset]
  · simp only [Int.card_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1
    have : ((n : ℤ) ^ 3) = ((n ^ 3 : ℕ) : ℤ) := by push_cast; ring
    rw [this]
    omega
  · intro m m' hm
    have hn' : (n : ℝ) ≠ 0 := by positivity
    funext i
    have := congrFun (congrArg ofLp hm) i
    simp only at this
    exact_mod_cast (div_left_inj₀ hn').1 this

theorem abs_le_of_mem_lamGrid {n : ℕ} (hn : 0 < n) {h : EuclideanSpace ℝ (Fin q)}
    (hh : h ∈ lamGrid q n) (i : Fin q) : |h i| ≤ (n : ℝ) ^ 2 := by
  obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hh
  have hmi := Fintype.mem_piFinset.1 hm i
  rw [Finset.mem_Icc] at hmi
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have habs : |(m i : ℝ)| ≤ (n : ℝ) ^ 3 := by
    rw [abs_le]; constructor <;> [exact_mod_cast hmi.1; exact_mod_cast hmi.2]
  change |(m i : ℝ) / n| ≤ _
  rw [abs_div, abs_of_pos hn', div_le_iff₀ hn']
  calc |(m i : ℝ)| ≤ (n : ℝ) ^ 3 := habs
    _ = (n : ℝ) ^ 2 * n := by ring

theorem eq_of_mem_lamGrid {n : ℕ} (hn : 0 < n) {h h' v : EuclideanSpace ℝ (Fin q)}
    (hh : h ∈ lamGrid q n) (hh' : h' ∈ lamGrid q n) (hv : v - h ∈ coordCube q (1 / (2 * n)))
    (hv' : v - h' ∈ coordCube q (1 / (2 * n))) : h = h' := by
  obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hh
  obtain ⟨m', -, rfl⟩ := Finset.mem_image.1 hh'
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  congr 1
  funext i
  have h1 := hv i
  have h2 := hv' i
  simp only [PiLp.sub_apply] at h1 h2
  change |v i - (m i : ℝ) / n| < _ at h1
  change |v i - (m' i : ℝ) / n| < _ at h2
  have h3 : |((m i : ℝ) - m' i) / n| < 1 / n := by
    calc |((m i : ℝ) - m' i) / n| = |(v i - (m' i : ℝ) / n) - (v i - (m i : ℝ) / n)| := by
          congr 1; field_simp; ring
      _ ≤ |v i - (m' i : ℝ) / n| + |v i - (m i : ℝ) / n| := abs_sub _ _
      _ < 1 / (2 * n) + 1 / (2 * n) := add_lt_add h2 h1
      _ = 1 / n := by field_simp; ring
  rw [abs_div, abs_of_pos hn', div_lt_div_iff_of_pos_right hn'] at h3
  have h4 : |m i - m' i| < 1 := by exact_mod_cast h3
  rw [abs_lt] at h4
  have hm : m i = m' i := by omega
  rw [hm]


/-! ### The Gaussian shift Bayes risk in `x = Γ⁻¹z` coordinates -/

section Shift

variable {Γ : Matrix (Fin q) (Fin q) ℝ}

/-- `N(0, Γ)` is the image of `N(0, Γ⁻¹)` under `x ↦ Γx`. -/
theorem map_matCLM_multivariateGaussian_inv (hΓ : Γ.PosDef) :
    (multivariateGaussian 0 Γ⁻¹).map (matCLM Γ) = multivariateGaussian 0 Γ := by
  have hT : Γᵀ = Γ := by simpa [conjTranspose_eq_transpose_of_trivial] using hΓ.isHermitian.eq
  rw [map_multivariateGaussian_rect _ _ hΓ.inv.posSemidef, map_zero,
    mul_nonsing_inv Γ (isUnit_iff_ne_zero.2 hΓ.det_pos.ne'), one_mul, hT]

/-- The limit-experiment Bayes integral in `x = Γ⁻¹z` coordinates:
`∫ G(z) dN(0,Γ)(z) = ∫ φ(x) G(Γx) dx` with `φ` the density of `N(0, Γ⁻¹)`. -/
theorem lintegral_bayesInf_eq (hΓ : Γ.PosDef) (ℓ : EuclideanSpace ℝ (Fin q) → ℝ≥0∞)
    (I : Finset (EuclideanSpace ℝ (Fin q))) :
    ∫⁻ z, bayesInf ℓ I 1 (fun h => ⟪h, z⟫ - h.ofLp ⬝ᵥ Γ *ᵥ h.ofLp / 2)
        ∂(multivariateGaussian 0 Γ) =
      ∫⁻ x, mvGaussianPDF Γ⁻¹ x *
        bayesInf ℓ I 1 (fun h => ⟪h, matCLM Γ x⟫ - h.ofLp ⬝ᵥ Γ *ᵥ h.ofLp / 2) := by
  have hF := (lowerSemicontinuous_bayesInf_inner (ℓ := ℓ) (I := I) (π := 1)
    (fun h => h.ofLp ⬝ᵥ Γ *ᵥ h.ofLp / 2)).measurable
  rw [← map_matCLM_multivariateGaussian_inv hΓ, lintegral_map hF (matCLM Γ).continuous.measurable,
    multivariateGaussian_eq_withDensity hΓ.inv]
  exact lintegral_withDensity_eq_lintegral_mul _ (measurable_mvGaussianPDF _)
    (hF.comp (matCLM Γ).continuous.measurable)

/-- Pointwise: the total likelihood mass splits into the Bayes infimum and the largest mass of a
translate `t - C`: `∑_h φ(x - h) ≤ φ(x) G(Γx) + sup_t ∑_{h ∈ I} 1{t - h ∈ C} φ(x - h)`. -/
theorem sum_mvGaussianPDF_le_bayesInf_add (hΓ : Γ.PosDef) (C : Set (EuclideanSpace ℝ (Fin q)))
    (I : Finset (EuclideanSpace ℝ (Fin q))) (x : EuclideanSpace ℝ (Fin q)) :
    ∑ h ∈ I, mvGaussianPDF Γ⁻¹ (x - h) ≤
      mvGaussianPDF Γ⁻¹ x * bayesInf (Cᶜ.indicator 1) I 1
          (fun h => ⟪h, matCLM Γ x⟫ - h.ofLp ⬝ᵥ Γ *ᵥ h.ofLp / 2) +
        ⨆ t, ∑ h ∈ I, C.indicator 1 (t - h) * mvGaussianPDF Γ⁻¹ (x - h) := by
  have hterm : ∀ t h, mvGaussianPDF Γ⁻¹ x * ((1 : EuclideanSpace ℝ (Fin q) → ℝ≥0∞) h *
      Cᶜ.indicator 1 (t - h) * ENNReal.ofReal
      (Real.exp (⟪h, matCLM Γ x⟫ - h.ofLp ⬝ᵥ Γ *ᵥ h.ofLp / 2))) =
        Cᶜ.indicator 1 (t - h) * mvGaussianPDF Γ⁻¹ (x - h) := by
    intro t h
    rw [mvGaussianPDF, mvGaussianPDF, ← mvGaussianPDFReal_inv_mul_exp hΓ x h,
      ENNReal.ofReal_mul (mvGaussianPDFReal_pos hΓ.inv x).le]
    simp only [Pi.one_apply, one_mul]
    ring
  unfold bayesInf
  rw [ENNReal.mul_iInf_of_ne (mvGaussianPDF_pos hΓ.inv x).ne' (mvGaussianPDF_ne_top _ _),
    ENNReal.iInf_add]
  refine le_iInf fun t => ?_
  rw [Finset.mul_sum]
  simp_rw [hterm t]
  calc ∑ h ∈ I, mvGaussianPDF Γ⁻¹ (x - h)
      = ∑ h ∈ I, Cᶜ.indicator 1 (t - h) * mvGaussianPDF Γ⁻¹ (x - h) +
          ∑ h ∈ I, C.indicator 1 (t - h) * mvGaussianPDF Γ⁻¹ (x - h) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun h _ => ?_
        by_cases hh : t - h ∈ C <;> simp [hh]
    _ ≤ _ := add_le_add le_rfl
        (le_iSup (fun t => ∑ h ∈ I, C.indicator 1 (t - h) * mvGaussianPDF Γ⁻¹ (x - h)) t)

theorem lintegral_mvGaussianPDF_sub (hΓ : Γ.PosDef) (h : EuclideanSpace ℝ (Fin q)) :
    ∫⁻ x, mvGaussianPDF Γ⁻¹ (x - h) = 1 := by
  rw [lintegral_sub_right_eq_self (fun x => mvGaussianPDF Γ⁻¹ x) h]
  have := congrArg (fun μ : Measure (EuclideanSpace ℝ (Fin q)) => μ univ)
    (multivariateGaussian_eq_withDensity hΓ.inv)
  simp only [measure_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at this
  exact this.symm


/-- The closed `r`-neighbourhood `C + B̄(0, r)` of a closed convex symmetric set is closed, convex
and symmetric. -/
theorem add_closedBall_props {C : Set (EuclideanSpace ℝ (Fin q))} (hCcl : IsClosed C)
    (hCc : Convex ℝ C) (hCs : ∀ x ∈ C, -x ∈ C) (r : ℝ) :
    Convex ℝ (C + closedBall 0 r) ∧ (∀ x ∈ C + closedBall 0 r, -x ∈ C + closedBall 0 r) ∧
      MeasurableSet (C + closedBall 0 r) := by
  refine ⟨hCc.add (convex_closedBall _ _), fun x hx => ?_,
    (hCcl.add_right_of_isCompact (isCompact_closedBall _ _)).measurableSet⟩
  obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_add.1 hx
  rw [neg_add]
  exact Set.add_mem_add (hCs a ha) (by simpa using hb)

/-- **Uniform bound on the posterior mass of a translate**, on the grid `lamGrid q n`:
`∑_{h} 1{t - h ∈ C} φ(x - h) ≤ n^q e^{c} N(0,Γ⁻¹)(C + B̄(0, q/(2n)))`, uniformly in `t, x`. -/
theorem sum_indicator_mvGaussianPDF_lamGrid_le (hΓ : Γ.PosDef) {C : Set (EuclideanSpace ℝ (Fin q))}
    (hCcl : IsClosed C) (hCc : Convex ℝ C) (hCs : ∀ x ∈ C, -x ∈ C) {n : ℕ} (hn : 0 < n)
    (t x : EuclideanSpace ℝ (Fin q)) :
    ∑ h ∈ lamGrid q n, C.indicator 1 (t - h) * mvGaussianPDF Γ⁻¹ (x - h) ≤
      ENNReal.ofReal n ^ q * (ENNReal.ofReal (Real.exp ((∑ i, ∑ j, |Γ i j|) * (1 / (2 * n)) ^ 2)) *
        multivariateGaussian 0 Γ⁻¹ (C + closedBall 0 (q * (1 / (2 * n))))) := by
  classical
  obtain ⟨h1, h2, h3⟩ := add_closedBall_props hCcl hCc hCs (q * (1 / (2 * n)))
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hsum : ∑ h ∈ lamGrid q n, C.indicator 1 (t - h) * mvGaussianPDF Γ⁻¹ (x - h) =
      ∑ h ∈ lamGrid q n with t - h ∈ C, mvGaussianPDF Γ⁻¹ (x - h) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun h _ => ?_
    by_cases hh : t - h ∈ C <;> simp [hh]
  have key := volume_mul_sum_mvGaussianPDF_le hΓ (measurableSet_coordCube (1 / (2 * n)))
    (fun w hw => neg_mem_coordCube hw) (fun w hw => quad_le_of_mem_coordCube Γ hw) h1 h2 h3
    (lamGrid q n |>.filter fun h => t - h ∈ C) t x
    (fun v h hh h' hh' hv hv' => eq_of_mem_lamGrid hn (Finset.mem_filter.1 hh).1
      (Finset.mem_filter.1 hh').1 hv hv')
    (fun h hh w hw => by
      have : t - h - w = (t - h) + -w := sub_eq_add_neg _ _
      rw [this]
      refine Set.add_mem_add (Finset.mem_filter.1 hh).2 ?_
      rw [mem_closedBall_zero_iff, norm_neg]
      exact norm_le_of_mem_coordCube hw)
  have hvol : ENNReal.ofReal n ^ q * volume (coordCube q (1 / (2 * n))) = 1 := by
    rw [volume_coordCube, ← mul_pow, ← ENNReal.ofReal_mul hn'.le]
    have : (n : ℝ) * (2 * (1 / (2 * n))) = 1 := by field_simp
    rw [this]; simp
  rw [hsum]
  calc ∑ h ∈ lamGrid q n with t - h ∈ C, mvGaussianPDF Γ⁻¹ (x - h)
      = ENNReal.ofReal n ^ q * (volume (coordCube q (1 / (2 * n))) *
          ∑ h ∈ lamGrid q n with t - h ∈ C, mvGaussianPDF Γ⁻¹ (x - h)) := by
        rw [← mul_assoc, hvol, one_mul]
    _ ≤ _ := mul_le_mul_right key _


theorem lintegral_indicator_mvGaussianPDF_sub (hΓ : Γ.PosDef) {A : Set (EuclideanSpace ℝ (Fin q))}
    (hA : MeasurableSet A) (h : EuclideanSpace ℝ (Fin q)) :
    ∫⁻ x, A.indicator (mvGaussianPDF Γ⁻¹) (x - h) = multivariateGaussian 0 Γ⁻¹ A := by
  rw [lintegral_sub_right_eq_self (fun x => A.indicator (mvGaussianPDF Γ⁻¹) x) h,
    lintegral_indicator hA, multivariateGaussian_eq_withDensity hΓ.inv, withDensity_apply _ hA]

/-- **The grid Bayes bound at a fixed resolution**: for `n ≥ 1`,
`1 ≤ |I|⁻¹ ∫ G dN(0,Γ) + e^{c/(4n²)} (1 + 1/n)^q N(0,Γ⁻¹)(C + B̄(0, q/(2n))) + N(0,Γ⁻¹)(‖y‖ ≥ n)`
with `I = lamGrid q n`, `G` the Bayes infimum for the loss `1_{Cᶜ}`, `c = ∑|Γᵢⱼ|`. -/
theorem one_le_lamGrid_bayes (hΓ : Γ.PosDef) {C : Set (EuclideanSpace ℝ (Fin q))}
    (hCcl : IsClosed C) (hCc : Convex ℝ C) (hCs : ∀ x ∈ C, -x ∈ C) {n : ℕ} (hn : 0 < n) :
    1 ≤ ((lamGrid q n).card : ℝ≥0∞)⁻¹ *
        ∫⁻ z, bayesInf (Cᶜ.indicator 1) (lamGrid q n) 1
          (fun h => ⟪h, z⟫ - h.ofLp ⬝ᵥ Γ *ᵥ h.ofLp / 2) ∂(multivariateGaussian 0 Γ) +
      (ENNReal.ofReal (Real.exp ((∑ i, ∑ j, |Γ i j|) * (1 / (2 * n)) ^ 2)) *
          ENNReal.ofReal (1 + 1 / n) ^ q *
          multivariateGaussian 0 Γ⁻¹ (C + closedBall 0 (q * (1 / (2 * n)))) +
        multivariateGaussian 0 Γ⁻¹ {y | (n : ℝ) ≤ ‖y‖}) := by
  set I := lamGrid q n with hI
  set φ := mvGaussianPDF Γ⁻¹ with hφ
  have hφm : Measurable φ := measurable_mvGaussianPDF _
  set F : EuclideanSpace ℝ (Fin q) → ℝ≥0∞ := fun x => bayesInf (Cᶜ.indicator 1) I 1
    (fun h => ⟪h, matCLM Γ x⟫ - h.ofLp ⬝ᵥ Γ *ᵥ h.ofLp / 2) with hF
  have hFm : Measurable F := (lowerSemicontinuous_bayesInf_inner (ℓ := Cᶜ.indicator 1) (I := I)
    (π := 1) (fun h => h.ofLp ⬝ᵥ Γ *ᵥ h.ofLp / 2)).measurable.comp
      (matCLM Γ).continuous.measurable
  set c : ℝ := (∑ i, ∑ j, |Γ i j|) * (1 / (2 * n)) ^ 2 with hc
  set NC := multivariateGaussian 0 Γ⁻¹ (C + closedBall 0 (q * (1 / (2 * n)))) with hNC
  set K : ℝ≥0∞ := ENNReal.ofReal n ^ q * (ENNReal.ofReal (Real.exp c) * NC) with hK
  set G := coordCube q ((n : ℝ) ^ 2 + n) with hG
  have hGm : MeasurableSet G := measurableSet_coordCube _
  set tail := {y : EuclideanSpace ℝ (Fin q) | (n : ℝ) ≤ ‖y‖} with htail
  have htm : MeasurableSet tail := measurableSet_le measurable_const measurable_norm
  set T : EuclideanSpace ℝ (Fin q) → ℝ≥0∞ := fun x => ∑ h ∈ I, φ (x - h) with hT
  have hTm : ∀ h, Measurable fun x : EuclideanSpace ℝ (Fin q) => φ (x - h) :=
    fun h => hφm.comp (measurable_sub_const h)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  -- pointwise decomposition
  have hpt : ∀ x, T x ≤ φ x * F x + (G.indicator (fun _ => K) x + Gᶜ.indicator T x) := by
    intro x
    refine (sum_mvGaussianPDF_le_bayesInf_add hΓ C I x).trans (add_le_add le_rfl ?_)
    refine iSup_le fun t => ?_
    by_cases hx : x ∈ G
    · simp only [hx, indicator_of_mem, mem_compl_iff, not_true_eq_false, not_false_eq_true,
        indicator_of_notMem, add_zero]
      exact sum_indicator_mvGaussianPDF_lamGrid_le hΓ hCcl hCc hCs hn t x
    · simp only [hx, not_false_eq_true, indicator_of_notMem, mem_compl_iff, indicator_of_mem,
        zero_add, hT]
      refine Finset.sum_le_sum fun h _ => ?_
      by_cases hh : t - h ∈ C <;> simp [hh, hφ]
  -- total mass
  have hcard : (I.card : ℝ≥0∞) = ∫⁻ x, T x := by
    rw [lintegral_finsetSum _ fun h _ => hTm h]
    simp [hφ, lintegral_mvGaussianPDF_sub hΓ]
  -- the remainder
  have htailpt : ∀ x, Gᶜ.indicator T x ≤ ∑ h ∈ I, tail.indicator φ (x - h) := by
    intro x
    by_cases hx : x ∈ G
    · simp [hx]
    · rw [indicator_of_mem (show x ∈ Gᶜ from hx)]
      refine Finset.sum_le_sum fun h hh => ?_
      rw [indicator_of_mem]
      simp only [hG, coordCube, mem_ofPred_eq, not_forall, not_lt] at hx
      obtain ⟨i, hi⟩ := hx
      have h1 := abs_le_of_mem_lamGrid hn hh i
      have h2 : ‖(x - h) i‖ ≤ ‖x - h‖ := PiLp.norm_apply_le _ i
      simp only [PiLp.sub_apply, Real.norm_eq_abs] at h2
      have h3 : |x i| - |h i| ≤ |x i - h i| := abs_sub_abs_le_abs_sub _ _
      change (n : ℝ) ≤ ‖x - h‖
      linarith
  have hU : ∫⁻ x, (G.indicator (fun _ => K) x + Gᶜ.indicator T x) ≤
      K * volume G + I.card * multivariateGaussian 0 Γ⁻¹ tail := by
    rw [lintegral_add_left (measurable_const.indicator hGm), lintegral_indicator_const hGm]
    gcongr
    calc ∫⁻ x, Gᶜ.indicator T x ≤ ∫⁻ x, ∑ h ∈ I, tail.indicator φ (x - h) := lintegral_mono htailpt
      _ = I.card * multivariateGaussian 0 Γ⁻¹ tail := by
        rw [lintegral_finsetSum (f := fun h x => tail.indicator φ (x - h)) _ fun h _ =>
          (hφm.indicator htm).comp (measurable_sub_const h)]
        simp [hφ, lintegral_indicator_mvGaussianPDF_sub hΓ htm]
  have hKG : K * volume G ≤ I.card * (ENNReal.ofReal (Real.exp c) *
      ENNReal.ofReal (1 + 1 / n) ^ q * NC) := by
    rw [hI, card_lamGrid hn, volume_coordCube, hK]
    have hr : (n : ℝ) * (2 * ((n : ℝ) ^ 2 + n)) ≤ ((2 * n ^ 3 + 1 : ℕ) : ℝ) * (1 + 1 / n) := by
      push_cast
      have : (0 : ℝ) < 1 / n := by positivity
      have e : ((2 : ℝ) * n ^ 3 + 1) * (1 + 1 / n) = 2 * n ^ 3 + 2 * n ^ 2 + 1 + 1 / n := by
        field_simp; ring
      rw [e]; nlinarith
    have hp : ENNReal.ofReal n ^ q * ENNReal.ofReal (2 * ((n : ℝ) ^ 2 + n)) ^ q ≤
        ((2 * n ^ 3 + 1 : ℕ) : ℝ≥0∞) ^ q * ENNReal.ofReal (1 + 1 / n) ^ q := by
      rw [← mul_pow, ← mul_pow, ← ENNReal.ofReal_mul hn'.le, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (by positivity)]
      exact pow_le_pow_left₀ zero_le (ENNReal.ofReal_le_ofReal hr) q
    calc ENNReal.ofReal n ^ q * (ENNReal.ofReal (Real.exp c) * NC) *
          ENNReal.ofReal (2 * ((n : ℝ) ^ 2 + n)) ^ q
        = (ENNReal.ofReal n ^ q * ENNReal.ofReal (2 * ((n : ℝ) ^ 2 + n)) ^ q) *
            (ENNReal.ofReal (Real.exp c) * NC) := by ring
      _ ≤ (((2 * n ^ 3 + 1 : ℕ) : ℝ≥0∞) ^ q * ENNReal.ofReal (1 + 1 / n) ^ q) *
            (ENNReal.ofReal (Real.exp c) * NC) := mul_le_mul_left hp _
      _ = _ := by push_cast; ring
  -- combine
  have hmain : (I.card : ℝ≥0∞) ≤ (∫⁻ x, φ x * F x) + I.card *
      (ENNReal.ofReal (Real.exp c) * ENNReal.ofReal (1 + 1 / n) ^ q * NC +
        multivariateGaussian 0 Γ⁻¹ tail) := by
    calc (I.card : ℝ≥0∞) = ∫⁻ x, T x := hcard
      _ ≤ ∫⁻ x, (φ x * F x + (G.indicator (fun _ => K) x + Gᶜ.indicator T x)) :=
          lintegral_mono hpt
      _ = (∫⁻ x, φ x * F x) + ∫⁻ x, (G.indicator (fun _ => K) x + Gᶜ.indicator T x) :=
          lintegral_add_left (hφm.mul hFm) _
      _ ≤ (∫⁻ x, φ x * F x) + (K * volume G + I.card * multivariateGaussian 0 Γ⁻¹ tail) := by
          gcongr
      _ ≤ _ := by rw [mul_add]; gcongr
  have hc0 : (I.card : ℝ≥0∞) ≠ 0 := by
    rw [hI, card_lamGrid hn]; simp
  have hct : (I.card : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
  rw [lintegral_bayesInf_eq hΓ]
  calc (1 : ℝ≥0∞) = (I.card : ℝ≥0∞)⁻¹ * I.card := (ENNReal.inv_mul_cancel hc0 hct).symm
    _ ≤ (I.card : ℝ≥0∞)⁻¹ * ((∫⁻ x, φ x * F x) + I.card *
      (ENNReal.ofReal (Real.exp c) * ENNReal.ofReal (1 + 1 / n) ^ q * NC +
        multivariateGaussian 0 Γ⁻¹ tail)) := mul_le_mul_right hmain _
    _ = _ := by rw [mul_add, ← mul_assoc, ENNReal.inv_mul_cancel hc0 hct, one_mul]

end Shift


/-! ### Passage to the limit -/

/-- `μ(C + B̄(0, rₖ)) → μ(C)` for a closed set `C`, a finite measure `μ` and radii `rₖ ↓ 0`. -/
theorem tendsto_measure_add_closedBall {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {μ : Measure E} [IsFiniteMeasure μ] {C : Set E} (hC : IsClosed C)
    {r : ℕ → ℝ} (hr0 : ∀ k, 0 ≤ r k) (hr : Tendsto r atTop (𝓝 0)) :
    Tendsto (fun k => μ (C + closedBall 0 (r k))) atTop (𝓝 (μ C)) := by
  have hth := (tendsto_measure_cthickening_of_isClosed (μ := μ)
    ⟨1, one_pos, measure_ne_top _ _⟩ hC).comp hr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hth (fun k => ?_) fun k => ?_
  · exact measure_mono fun x hx => ⟨x, hx, 0, by simp [hr0 k], add_zero x⟩
  · refine measure_mono fun x hx => ?_
    obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_add.1 hx
    exact mem_cthickening_of_dist_le _ a _ C ha (by simpa [dist_eq_norm] using hb)

/-- Gaussian (indeed any finite-measure) tails: `μ{‖y‖ ≥ k + 1} → 0`. -/
theorem tendsto_measure_norm_ge {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [OpensMeasurableSpace E] (μ : Measure E) [IsFiniteMeasure μ] :
    Tendsto (fun k : ℕ => μ {y | ((k + 1 : ℕ) : ℝ) ≤ ‖y‖}) atTop (𝓝 0) := by
  have h := tendsto_measure_iInter_atTop (μ := μ) (s := fun k : ℕ => {y : E | ((k + 1 : ℕ) : ℝ) ≤ ‖y‖})
    (fun k => (measurableSet_le measurable_const measurable_norm).nullMeasurableSet)
    (fun i j hij y hy => by
      simp only [mem_ofPred_eq] at hy ⊢
      exact le_trans (by exact_mod_cast Nat.succ_le_succ hij) hy)
    ⟨0, measure_ne_top _ _⟩
  have he : (⋂ k : ℕ, {y : E | ((k + 1 : ℕ) : ℝ) ≤ ‖y‖}) = ∅ := by
    refine eq_empty_of_forall_notMem fun y hy => ?_
    obtain ⟨k, hk⟩ := exists_nat_gt ‖y‖
    have := mem_iInter.1 hy k
    simp only [mem_ofPred_eq] at this
    push_cast at this
    linarith
  rw [he, measure_empty] at h
  exact h


/-- **The Bayes bound in the Gaussian shift limit experiment** (for indicator losses of closed
convex symmetric sets), along the grids `I k = (1/(k+1))ℤ^q ∩ [-(k+1)², (k+1)²]^q`. -/
theorem limitBayesBoundSets_holds (q : ℕ) : LimitBayesBoundSets q := by
  intro Γ hΓ
  refine ⟨fun k => lamGrid q (k + 1), fun C hCcl hCc hCs => ?_⟩
  set c0 : ℝ := ∑ i, ∑ j, |Γ i j| with hc0
  set B : ℕ → ℝ≥0∞ := fun k =>
    ENNReal.ofReal (Real.exp (c0 * (1 / (2 * ((k + 1 : ℕ) : ℝ))) ^ 2)) *
        ENNReal.ofReal (1 + 1 / ((k + 1 : ℕ) : ℝ)) ^ q *
        multivariateGaussian 0 Γ⁻¹ (C + closedBall 0 (q * (1 / (2 * ((k + 1 : ℕ) : ℝ))))) +
      multivariateGaussian 0 Γ⁻¹ {y | ((k + 1 : ℕ) : ℝ) ≤ ‖y‖} with hB
  have hle : ∀ k, 1 - B k ≤ ((lamGrid q (k + 1)).card : ℝ≥0∞)⁻¹ *
      ∫⁻ z, bayesInf (Cᶜ.indicator 1) (lamGrid q (k + 1)) 1
        (fun h => ⟪h, z⟫ - h.ofLp ⬝ᵥ Γ *ᵥ h.ofLp / 2) ∂(multivariateGaussian 0 Γ) :=
    fun k => tsub_le_iff_right.2 (one_le_lamGrid_bayes hΓ hCcl hCc hCs k.succ_pos)
  have hr : Tendsto (fun k : ℕ => (1 : ℝ) / ((k + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
    refine (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).congr fun k => ?_
    push_cast; rfl
  have hr2 : Tendsto (fun k : ℕ => (1 : ℝ) / (2 * ((k + 1 : ℕ) : ℝ))) atTop (𝓝 0) := by
    have h := hr.div_const 2
    rw [zero_div] at h
    refine h.congr fun k => ?_
    ring
  have h1 : Tendsto (fun k : ℕ => ENNReal.ofReal (Real.exp (c0 * (1 / (2 * ((k + 1 : ℕ) : ℝ))) ^ 2)) *
      ENNReal.ofReal (1 + 1 / ((k + 1 : ℕ) : ℝ)) ^ q) atTop (𝓝 1) := by
    have hreal := (((hr2.pow 2).const_mul c0).rexp).mul ((tendsto_const_nhds (x := (1 : ℝ)).add hr).pow q)
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, Real.exp_zero,
      add_zero, one_pow, one_mul] at hreal
    have := ENNReal.tendsto_ofReal hreal
    rw [ENNReal.ofReal_one] at this
    refine this.congr fun k => ?_
    rw [ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_pow (by positivity)]
  have h2 := tendsto_measure_add_closedBall (μ := multivariateGaussian 0 Γ⁻¹) hCcl
    (r := fun k : ℕ => q * (1 / (2 * ((k + 1 : ℕ) : ℝ)))) (fun k => by positivity)
    (by simpa using hr2.const_mul (q : ℝ))
  have h3 := tendsto_measure_norm_ge (multivariateGaussian 0 Γ⁻¹)
  have hBt : Tendsto B atTop (𝓝 (multivariateGaussian 0 Γ⁻¹ C)) := by
    have := (ENNReal.Tendsto.mul h1 (Or.inl one_ne_zero) h2 (Or.inr ENNReal.one_ne_top)).add h3
    simpa only [one_mul, add_zero] using this
  have hsub := ENNReal.Tendsto.sub tendsto_const_nhds hBt (Or.inl ENNReal.one_ne_top)
  rw [prob_compl_eq_one_sub hCcl.measurableSet, ← hsub.liminf_eq]
  exact liminf_le_liminf (Eventually.of_forall hle)

/-- **The local asymptotic minimax theorem** (van der Vaart 1998, Thm 8.11), unconditionally. -/
theorem lamStatement_holds (q : ℕ) : LAMStatement q :=
  lamStatement_of_limitBayesBoundSets (limitBayesBoundSets_holds q)

end AsymptoticStats
