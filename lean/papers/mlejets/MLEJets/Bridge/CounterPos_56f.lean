import MLEJets.Bridge.WhittleRho_56f
import MLEJets.Bridge.NlRegularPerturb_55i
import MLEJets.Bridge.Part2LocReg_55i
import MLEJets.Bridge.NoisyHypsWitness_52v

/-!
# `I_{n,ττ} > 0` on the stacked design (`θ = 0`), and distinct locations

Paper: `supp/part2.tex`, `prop:densitycounter`. The normalised entries need `I_{n,ττ} > 0` for large `n`. For `θ > 0` this is
`prop:nlorders`. For `θ = 0`, `I_{n,ττ} = 0` for infinitely many `n` would give `∫cos⟨ω,u⟩ s_τ f = 0` for all `|uᵢ| ≤ 1`, hence
zero information for every design in the closed unit cube, against `prop:nlorders` for the cube grid.

* **`info_pos_stack_56f`**; `exists_distinct_56f` (distinct locations near a design, the injective block kept).

No `sorry`, no new axiom.
-/

noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Topology Matrix Set Metric GaussianLean
open scoped RealInnerProductSpace MatrixOrder

namespace MLEJets.DensCounterR56f

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- `tr(ΣMΣM) = 0` with `Σ ≻ 0`, `M` symmetric, forces `M = 0`. -/
lemma eq_zero_of_trace_56f {k : ℕ} {S M : Matrix (Fin k) (Fin k) ℝ} (hS : S.PosDef) (hM : Mᵀ = M)
    (h : (S * M * S * M).trace = 0) : M = 0 := by
  set R := CFC.sqrt S
  have hRR : R * R = S := CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg
  have hRt : Rᵀ = R := by
    have := (nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg S)).isHermitian.eq
    rwa [conjTranspose_eq_transpose_of_trivial] at this
  have hRu : IsUnit R.det := by
    have : R.det * R.det = S.det := by rw [← det_mul, hRR]
    exact isUnit_iff_ne_zero.2 fun h0 => hS.det_pos.ne' (by rw [← this, h0, zero_mul])
  set W := R * M * R
  have hWt : Wᵀ = W := by simp only [W, transpose_mul, hRt, hM, Matrix.mul_assoc]
  have hW : (Wᵀ * W).trace = 0 := by
    rw [hWt, ← h, ← hRR]
    calc (R * M * R * (R * M * R)).trace = (R * (M * R * (R * M * R))).trace := by simp only [Matrix.mul_assoc]
      _ = (M * R * (R * M * R) * R).trace := trace_mul_comm _ _
      _ = (M * (R * R * M * (R * R))).trace := by simp only [Matrix.mul_assoc]
      _ = ((R * R) * M * (R * R) * M).trace := trace_mul_comm _ _
  have hW0 : W = 0 := by
    ext i j
    rw [Matrix.trace] at hW
    simp only [diag_apply, Matrix.mul_apply, transpose_apply] at hW
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => Finset.sum_nonneg fun i _ => mul_self_nonneg _).1 hW j
      (Finset.mem_univ j)
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_self_nonneg _).1 h1 i (Finset.mem_univ i)
    simpa using h2
  calc M = R⁻¹ * (R * M * R) * R⁻¹ := by
        rw [Matrix.mul_assoc R, nonsing_inv_mul_cancel_left _ _ hRu, mul_nonsing_inv_cancel_right _ _ hRu]
    _ = 0 := by rw [show R * M * R = 0 from hW0]; simp

/-- **Distinct locations near a design**: the points in `A`, already distinct, stay; the others move inside the open set
`B`; any property holding near the design can be kept. -/
theorem exists_distinct_56f (hd : 1 ≤ d) {n : ℕ} (x : Fin n → E) {A B : Set E} (hB : IsOpen B) (hAB : Disjoint A B)
    (hx : ∀ j, x j ∈ A ∨ x j ∈ B) (hinj : Set.InjOn x {j | x j ∈ A}) {G : (Fin n → E) → Prop} (hG : ∀ᶠ y in 𝓝 x, G y) :
    ∃ y : Fin n → E, Function.Injective y ∧ (∀ j, x j ∈ A → y j = x j) ∧ (∀ j, x j ∈ B → y j ∈ B) ∧ G y := by
  classical
  let Φ : (Fin n → E) → Fin n → E := fun y j => if x j ∈ A then x j else y j
  have hin : ∀ y j, x j ∈ A → Φ y j = x j := fun y j h => by simp [Φ, h]
  have hout : ∀ y j, x j ∉ A → Φ y j = y j := fun y j h => by simp [Φ, h]
  have hΦc : Continuous Φ := by
    refine continuous_pi fun j => ?_
    by_cases h : x j ∈ A
    · simp only [Φ, h, ite_true]; exact continuous_const
    · simp only [Φ, h, ite_false]; exact continuous_apply j
  have hΦx : Φ x = x := by funext j; simp [Φ]
  have ht : Tendsto Φ (𝓝 x) (𝓝 x) := by simpa [hΦx] using hΦc.tendsto x
  have hBev : ∀ᶠ y in 𝓝 x, ∀ j, x j ∈ B → y j ∈ B := by
    refine eventually_all.2 fun j => ?_
    by_cases h : x j ∈ B
    · exact (((continuous_apply j).tendsto x).eventually (hB.mem_nhds h)).mono fun y hy _ => hy
    · exact Eventually.of_forall fun y h' => absurd h' h
  obtain ⟨p, hp, hpi⟩ := MLEJets.Part1Lower.exists_injective_path_55i hd x
  obtain ⟨s, ⟨h1, h2⟩, h3⟩ := ((hp.eventually ((ht.eventually hG).and (ht.eventually hBev))).and hpi).exists
  refine ⟨Φ (p s), ?_, fun j hj => hin _ j hj, h2, h1⟩
  intro j k hjk
  by_cases hj : x j ∈ A <;> by_cases hk : x k ∈ A
  · rw [hin _ _ hj, hin _ _ hk] at hjk; exact hinj hj hk hjk
  · have := h2 k ((hx k).resolve_left hk)
    rw [← hjk, hin _ _ hj] at this
    exact absurd this (Set.disjoint_left.1 hAB hj)
  · have := h2 j ((hx j).resolve_left hj)
    rw [hjk, hin _ _ hk] at this
    exact absurd this (Set.disjoint_left.1 hAB hk)
  · rw [hout _ _ hj, hout _ _ hk] at hjk; exact h3 hjk

end MLEJets.DensCounterR56f

namespace MLEJets.Bridge.P1ScoreFamily

open GaussianLean.Skeleton GaussianLean.R1 MLEJets.Part1Lower MLEJets.DensCounterR56f

variable {q r d : ℕ} (P : P1ScoreFamily q (P2Vec r) d) {σ0sq : ℝ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- `ĝ(u) = ∫ cos⟨ω,u⟩ s_J f`. -/
def scoreCov_56f (J : Fin q) (u : E) : ℝ := ∫ ω : E, Real.cos ⟪ω, u⟫ * P.rawDF (Fin.castSucc J) ω

lemma continuous_scoreCov_56f (J : Fin q) : Continuous (P.scoreCov_56f J) := by
  have hi := P.rawDF_integrable (Fin.castSucc J)
  refine continuous_of_dominated (bound := fun ω => ‖P.rawDF (Fin.castSucc J) ω‖) (fun u => ?_) (fun u => ?_) hi.norm
    (Eventually.of_forall fun ω => by fun_prop)
  · exact (Continuous.aestronglyMeasurable (by fun_prop)).mul hi.aestronglyMeasurable
  · refine Eventually.of_forall fun ω => ?_
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)

lemma rawDS_apply_56f (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → E) (n : ℕ) (J : Fin q) (j k : Fin (K n)) :
    P.rawDS K x n (Fin.castSucc J) j k = P.scoreCov_56f J (x n j - x n k) := by
  simp [rawDS, specCov, scoreCov_56f, Fin.castSucc_ne_last]

lemma rawInfo_zero_56f (hσ : 0 < σ0sq) (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → E) (n : ℕ) (J : Fin q)
    (h : P.rawInfo K x σ0sq n (Fin.castSucc J) (Fin.castSucc J) ≤ 0) : P.rawDS K x n (Fin.castSucc J) = 0 := by
  have h0 := P.rawInfo_quad_nonneg K x σ0sq hσ n (Pi.single (Fin.castSucc J) 1)
  have e : (Pi.single (Fin.castSucc J) (1 : ℝ) : Fin (q + 1) → ℝ) ⬝ᵥ
      (P.rawInfo K x σ0sq n *ᵥ Pi.single (Fin.castSucc J) 1) =
      P.rawInfo K x σ0sq n (Fin.castSucc J) (Fin.castSucc J) := by simp
  rw [e] at h0
  have h1 : ((P.S0 K x σ0sq n)⁻¹ * P.rawDS K x n (Fin.castSucc J) * (P.S0 K x σ0sq n)⁻¹ *
      P.rawDS K x n (Fin.castSucc J)).trace / 2 = 0 := le_antisymm h h0
  exact eq_zero_of_trace_56f (P.S0_posDef K x σ0sq hσ n).inv (P.rawDS_symm K x n _) (by linarith)

/-- **`I_{n,JJ} > 0` for all large `n` on the stacked design (`θ = 0`)**, under `ass:nlnondeg`. -/
theorem info_pos_stack_56f (hσ : 0 < σ0sq) (hd : 1 ≤ d) (hγd : ∀ j, 2 * P.γ j ≤ d) (hnd : P.NlNondegAt P.η0)
    (J : Fin q) (i0 : Fin d) {β : ℝ} (hβ : 0 < β) (hβd : (d : ℝ) < 2 * β) {x : ∀ n : ℕ, Fin n → E}
    (hx : ∀ᶠ n in atTop, IsCounterDesign_56f i0 0 β n (x n)) :
    ∀ᶠ n : ℕ in atTop, 0 < P.rawInfo (fun n => n) x σ0sq n (Fin.castSucc J) (Fin.castSucc J) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  by_contra hcon
  rw [not_eventually] at hcon
  have hcl : IsClosed {u : E | P.scoreCov_56f J u = 0} := isClosed_eq (P.continuous_scoreCov_56f J) continuous_const
  have hs0 := hn_tendsto_56f (by positivity : 0 < 1 / (4 * β))
  -- zero on the open cube of differences
  have hopen : ∀ u : E, (∀ i, |u i| < 1) → P.scoreCov_56f J u = 0 := by
    intro u hu
    set y : E := WithLp.toLp 2 fun i => (1 - u i) / 2
    have hy : ∀ v : E, Tendsto (fun n : ℕ => cellPt_56f ((n : ℝ) ^ (-(1 / (4 * β)))) v) atTop (𝓝 v) := fun v => by
      rw [tendsto_iff_dist_tendsto_zero]
      refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
        ((hn_pos_56f (-(1 / (4 * β)))).mono fun n hn => dist_cellPt_le_56f hn v) ?_
      simpa using hs0.const_mul (Real.sqrt d)
    have hyb : ∀ i, y i = (1 - u i) / 2 := fun _ => rfl
    have hy1 : y ∈ boxR_56f i0 0 := by
      have : ∀ i, y i ∈ Ioo (0 : ℝ) 1 := fun i => by
        have := abs_lt.1 (hu i); rw [hyb]; constructor <;> linarith [this.1, this.2]
      exact ⟨this, (this i0).1⟩
    have hy2 : y + u ∈ boxR_56f i0 0 := by
      have : ∀ i, (y + u) i ∈ Ioo (0 : ℝ) 1 := fun i => by
        have := abs_lt.1 (hu i); rw [PiLp.add_apply, hyb]; constructor <;> linarith [this.1, this.2]
      exact ⟨this, (this i0).1⟩
    have hmem1 := (hy y).eventually ((isOpen_boxR_56f i0 0).mem_nhds hy1)
    have hmem2 := (hy (y + u)).eventually ((isOpen_boxR_56f i0 0).mem_nhds hy2)
    have hmn := (mn_div_tendsto_56f i0 le_rfl zero_le_one hβ hβd).eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 2)
    have hn1 := (n1_div_tendsto_56f i0 le_rfl zero_le_one).eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 2)
    have hfreq : ∃ᶠ n : ℕ in atTop, cellPt_56f ((n : ℝ) ^ (-(1 / (4 * β)))) (y + u) -
        cellPt_56f ((n : ℝ) ^ (-(1 / (4 * β)))) y ∈ {u : E | P.scoreCov_56f J u = 0} := by
      refine (hcon.and_eventually (hx.and (hmem1.and (hmem2.and (hmn.and (hn1.and
        ((mn_pos_56f i0 le_rfl zero_lt_one hβ).and (eventually_gt_atTop 0)))))))).mono ?_
      rintro n ⟨hn0, hxn, h1, h2, h3, h4, h5, h6⟩
      have hn' : (0 : ℝ) < n := by exact_mod_cast h6
      have hm' : (0 : ℝ) < (gridR_56f i0 0 β n).ncard := by exact_mod_cast h5
      rw [div_lt_iff₀ hn'] at h3 h4
      have hc : 1 ≤ ((n : ℝ) - (gridL_56f i0 0 n).ncard) / (gridR_56f i0 0 β n).ncard := by
        rw [le_div_iff₀ hm']; linarith
      have hocc : ∀ t ∈ gridR_56f i0 0 β n, ∃ j, x n j = t := fun t ht => by
        refine Set.nonempty_of_ncard_ne_zero (s := {j | x n j = t}) ?_
        rcases hxn.stack t ht with h | h
        · rw [h]; exact (Nat.floor_pos.2 hc).ne'
        · rw [h]; exact (Nat.ceil_pos.2 (by linarith)).ne'
      obtain ⟨j, hj⟩ := hocc _ ⟨h2, _, rfl⟩
      obtain ⟨k, hk⟩ := hocc _ ⟨h1, _, rfl⟩
      have hz := P.rawInfo_zero_56f hσ (fun n => n) x n J (not_lt.1 hn0)
      have hz' := P.rawDS_apply_56f (fun n => n) x n J j k
      rw [hz, Matrix.zero_apply, hj, hk] at hz'
      exact hz'.symm
    have hlim : Tendsto (fun n : ℕ => cellPt_56f ((n : ℝ) ^ (-(1 / (4 * β)))) (y + u) -
        cellPt_56f ((n : ℝ) ^ (-(1 / (4 * β)))) y) atTop (𝓝 u) := by
      have := (hy (y + u)).sub (hy y)
      rwa [add_sub_cancel_left] at this
    exact hcl.mem_of_frequently_of_tendsto hfreq hlim
  -- zero on the closed cube
  have hclosed : ∀ u : E, (∀ i, |u i| ≤ 1) → P.scoreCov_56f J u = 0 := by
    intro u hu
    have ht : Tendsto (fun t : ℝ => t • u) (𝓝[<] 1) (𝓝 u) := by
      have : Tendsto (fun t : ℝ => t • u) (𝓝 1) (𝓝 ((1 : ℝ) • u)) := (continuous_id.smul continuous_const).tendsto 1
      rw [one_smul] at this; exact this.mono_left nhdsWithin_le_nhds
    have hev : ∀ᶠ t : ℝ in 𝓝[<] 1, t • u ∈ {u : E | P.scoreCov_56f J u = 0} := by
      filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with t ht
      refine hopen _ fun i => ?_
      rw [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos ht.1]
      calc t * |u i| ≤ t * 1 := mul_le_mul_of_nonneg_left (hu i) ht.1.le
        _ < 1 := by linarith [ht.2]
    exact hcl.mem_of_tendsto ht hev
  -- the cube grid has positive information
  have hIE := NoisyScaleR52v.infoEpsJet_of_nlNondeg_52v P (fun n => n) (cubePt d) hσ hd hγd hnd unitCube_bounded
    (NoisyScaleR52v.cube_quasiUnifK2_52v hd) NoisyScaleR52v.cube_tendsto_52v
  obtain ⟨⟨c, hc, hev⟩, -⟩ := hIE
  obtain ⟨n, hn, hn1⟩ := (hev.and (eventually_ge_atTop 1)).exists
  have hzero : P.rawDS (fun n => n) (cubePt d) n (Fin.castSucc J) = 0 := by
    ext j k
    rw [P.rawDS_apply_56f, Matrix.zero_apply]
    refine hclosed _ fun i => ?_
    have h1 := cubePt_mem (d := d) j i
    have h2 := cubePt_mem (d := d) k i
    rw [PiLp.sub_apply, abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hI0 : P.rawInfo (fun n => n) (cubePt d) σ0sq n (Fin.castSucc J) (Fin.castSucc J) = 0 := by
    simp [rawInfo, hzero]
  have h := hn J
  rw [hI0] at h
  have hJpos : 0 < P.Jε (fun n => n) n J := by
    have hN1 : (1 : ℝ) ≤ ((n : ℕ) : ℝ) ^ P.s⁻¹ :=
      Real.one_le_rpow (by exact_mod_cast hn1) (inv_nonneg.2 ((Nat.cast_nonneg d).trans P.s_gt.le))
    have hlow := rpow_le_lintegral_ball (volume : Measure E) (P.γ_nonneg J) hN1
    have hfin : ∫⁻ ω in closedBall (0 : E) (((n : ℕ) : ℝ) ^ P.s⁻¹), ENNReal.ofReal ((1 + ‖ω‖) ^ (-(2 * P.γ J))) ≠ ⊤ := by
      refine ((setLIntegral_mono' measurableSet_closedBall (g := fun _ => 1) fun ω _ => ?_).trans_lt ?_).ne
      · rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg ω])
          (by linarith [P.γ_nonneg J]))
      · rw [setLIntegral_const, one_mul]; exact measure_closedBall_lt_top
    refine ENNReal.toReal_pos (fun h0 => ?_) hfin
    rw [h0, mul_zero, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hlow
    exact absurd hlow (not_le.2 (Real.rpow_pos_of_pos (by linarith) _))
  linarith [mul_pos hc hJpos]

end MLEJets.Bridge.P1ScoreFamily
