import Mathlib
import MLEJets.Bridge.ContPathBoundary_52y
import MLEJets.Bridge.ContPathCLTJ0Full_52x
import GaussianLean.Fourier.ContPathGramPosDef_52x

/-!
# Companion `thm:clt` (Theorem 3, continuous path) for every `J`, interior and boundary

Companion paper, Theorem `thm:clt`, for the estimator computed from the observed continuous path, with any number
`J + 1` of basis functions and orders `0 = γ₀ < γ₁ < ⋯ < γ_J ≤ d/2` (the boundary case `γ_J = d/2` included).
All of Step 2 and Lemma `lem:G` are proved:

* **P14 for every `J`** (Step 2, item 3, completion): `step2_complete_gen_53b` (abstract: the weights `u_t(k)²` have
  bounded total mass and vanishing mass on the bad frequencies) and `step2_complete_cont_53b` (the continuous-path
  instance, `κ = ∑_{m ∈ ℤ^d} |ρ_χ(2πm/L)|²`, from `lem:loc` and the derivative-free `lem:locstat`);
* **P10 in all cases** (`G ≻ 0`): `posDef_of_lastBlock_53b` (block argument) and `gcContBd_posDef_53b`;
  `G = I` for `J = 1`, `γ₁ = d/2` (`gcContBd_J1_boundary_53b`);
* assembly with P11–P13: **`thm_clt_contPath_all_53b`** (value form of Assumptions A–C);
  **`thm_clt_contPath_all_paper_53b`** (formalized `AssC`, `AssAB`, the continuous modification constructed,
  `κ = κ_χ = L^d∫χ⁴/(∫χ²)²`); the interior form `thm_clt_contPath_interior_all_53b` (`G = GcCont_52s e γ`);
  the `J = 1` boundary form `thm_clt_contPath_J1_boundary_53b` (`G = I`).

No `sorry`, no new axiom.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Real Metric Matrix WithLp
open scoped Topology

namespace MLEJets.ContPathBridgeR53b

open GaussianLean GaussianLean.ContPathR52s GaussianLean.ContPathR52x MLEJets.ContPathBridgeR52y
open MLEJets.ContPathBridgeR52s MLEJets.ContPathBridgeR52x

/-- A nonnegative sequence that is eventually `≤ ε` for every `ε > 0` tends to `0`. -/
lemma tendsto_zero_of_eventually_le_53b {u : ℕ → ℝ} (h0 : ∀ N, 0 ≤ u N)
    (h : ∀ ε > 0, ∀ᶠ N in atTop, u N ≤ ε) : Tendsto u atTop (𝓝 0) := by
  rw [tendsto_order]
  refine ⟨fun b hb => Eventually.of_forall fun N => lt_of_lt_of_le hb (h0 N), fun b hb => ?_⟩
  filter_upwards [h (b / 2) (by positivity)] with N hN
  linarith

section Gen

variable {d p : ℕ} {L K₀ : ℝ} {R : ℕ → ℝ} {a : (Fin d → ℤ) → Fin p → ℝ} {γ : Fin p → ℝ}
  {G : Matrix (Fin p) (Fin p) ℝ}

/-- **The weights have bounded total mass**: `∑_{k ∈ 𝒦_N} u_t(k)² ≤ S` eventually. -/
lemma uW_sq_sum_bdd_53b (H : Step2GenHyp_52y L K₀ R a γ G) (t : Fin p → ℝ) :
    ∃ S, 0 ≤ S ∧ ∀ᶠ N in atTop,
      ∑ k ∈ freqSet d L K₀ (R N), uW (freqSet d L K₀ (R N)) a t k ^ 2 ≤ S := by
  obtain ⟨C, hC0, hev⟩ := Microergodic.CompanionLoc.uW_sq_le_sum (K := fun N => freqSet d L K₀ (R N))
    (a := fun _ => a) H.gram_posDef H.diag_tendsto_52y H.normGram_tendsto t
  refine ⟨C * p, by positivity, ?_⟩
  have hD : ∀ j, ∀ᶠ N in atTop, 0 < gramDiag (freqSet d L K₀ (R N)) a j := fun j =>
    (H.diag_tendsto_52y j).eventually_gt_atTop 0
  filter_upwards [hev, eventually_all.2 hD] with N hN hDN
  set KN := freqSet d L K₀ (R N)
  calc ∑ k ∈ KN, uW KN a t k ^ 2 ≤ ∑ k ∈ KN, C * ∑ j, a k j ^ 2 / gramDiag KN a j :=
        Finset.sum_le_sum fun k _ => hN k
    _ = C * ∑ j, (∑ k ∈ KN, a k j ^ 2) / gramDiag KN a j := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1
        exact Finset.sum_congr rfl fun j _ => by rw [Finset.sum_div]
    _ = C * ∑ _j : Fin p, (1 : ℝ) := by
        congr 1
        exact Finset.sum_congr rfl fun j _ => div_self (hDN j).ne'
    _ = C * p := by simp

/-- **Step 2, item 3 (completion), for any `J`** (abstract lattice form): if `0 ≤ R(k,ℓ) ≤ q(ℓ - k)` with `q`
summable, `R(k,ℓ) → ρ̃(ℓ - k)` uniformly on `|ℓ - k| ≤ r` as `|k| → ∞`, and `∑_m ρ̃(m) = κ`, then
`∑_{k ∈ 𝒦_N} u_t(k)² |∑_{ℓ ∈ 𝒦_N} R(k,ℓ) - κ| → 0`. -/
theorem step2_complete_gen_53b (H : Step2GenHyp_52y L K₀ R a γ G)
    (Rs : (Fin d → ℤ) → (Fin d → ℤ) → ℝ) (q ρt : (Fin d → ℤ) → ℝ) {κ : ℝ}
    (hR0 : ∀ k l, 0 ≤ Rs k l) (hq0 : ∀ m, 0 ≤ q m) (hqs : Summable q) (hRq : ∀ k l, Rs k l ≤ q (l - k))
    (hsum : HasSum ρt κ)
    (Hloc : ∀ η > 0, ∀ r : ℝ, ∃ ρ : ℝ, ∀ k l, ρ ≤ ‖freqPt L k‖ → ‖freqPt L (l - k)‖ ≤ r →
      |Rs k l - ρt (l - k)| ≤ η)
    (t : Fin p → ℝ) :
    Tendsto (fun N => ∑ k ∈ freqSet d L K₀ (R N), uW (freqSet d L K₀ (R N)) a t k ^ 2 *
      |∑ l ∈ freqSet d L K₀ (R N), Rs k l - κ|) atTop (𝓝 0) := by
  classical
  set K : ℕ → Finset (Fin d → ℤ) := fun N => freqSet d L K₀ (R N) with hK
  obtain ⟨S, hS0, hS⟩ := uW_sq_sum_bdd_53b H t
  have hgood := complete_good_52x H.L_pos K Rs q ρt (fun _ k _ l _ => hR0 k l) hq0 hqs
    (fun _ k _ l _ => hRq k l) hsum
    (fun η hη r => let ⟨ρ, h⟩ := Hloc η hη r; ⟨ρ, fun _ k _ l _ => h k l⟩)
  set Q := ∑' m, q m
  set B := Q + |κ|
  have hB0 : 0 ≤ B := add_nonneg (tsum_nonneg hq0) (abs_nonneg _)
  have hrowB : ∀ N, ∀ k, |∑ l ∈ K N, Rs k l - κ| ≤ B := by
    intro N k
    have h1 : ∑ l ∈ K N, Rs k l ≤ Q := by
      refine (Finset.sum_le_sum fun l _ => hRq k l).trans ?_
      rw [← Finset.sum_image (f := q) (g := fun l => l - k) (fun x _ y _ hxy => by simpa using hxy)]
      exact sum_le_hasSum _ (fun m _ => hq0 m) hqs.hasSum
    have h2 : 0 ≤ ∑ l ∈ K N, Rs k l := Finset.sum_nonneg fun l _ => hR0 k l
    rw [abs_le]
    constructor <;> linarith [abs_nonneg κ, le_abs_self κ, neg_abs_le κ]
  refine tendsto_zero_of_eventually_le_53b
    (fun N => Finset.sum_nonneg fun k _ => mul_nonneg (sq_nonneg _) (abs_nonneg _)) fun ε hε => ?_
  obtain ⟨ρ, r, hρr⟩ := hgood (ε / (2 * (S + 1))) (by positivity)
  have hbad := H.bad_uW_tendsto_52y t ρ r
  filter_upwards [hS, hbad.eventually (eventually_le_nhds (show (0 : ℝ) < ε / (2 * (B + 1)) by positivity))]
    with N hSN hbadN
  set P : (Fin d → ℤ) → Prop := fun k => ‖freqPt L k‖ < ρ ∨ k ∈ bdryLayer (2 * π / L) (K N) r
  have hsplit := Finset.sum_filter_add_sum_filter_not (K N) P
    (fun k => uW (K N) a t k ^ 2 * |∑ l ∈ K N, Rs k l - κ|)
  have h1 : ∑ k ∈ (K N).filter P, uW (K N) a t k ^ 2 * |∑ l ∈ K N, Rs k l - κ| ≤
      ε / (2 * (B + 1)) * B := by
    calc ∑ k ∈ (K N).filter P, uW (K N) a t k ^ 2 * |∑ l ∈ K N, Rs k l - κ|
        ≤ ∑ k ∈ (K N).filter P, uW (K N) a t k ^ 2 * B :=
          Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hrowB N k) (sq_nonneg _)
      _ = (∑ k ∈ (K N).filter P, uW (K N) a t k ^ 2) * B := by rw [Finset.sum_mul]
      _ ≤ ε / (2 * (B + 1)) * B := mul_le_mul_of_nonneg_right hbadN hB0
  have h2 : ∑ k ∈ (K N).filter (fun k => ¬ P k), uW (K N) a t k ^ 2 * |∑ l ∈ K N, Rs k l - κ| ≤
      S * (ε / (2 * (S + 1))) := by
    calc ∑ k ∈ (K N).filter (fun k => ¬ P k), uW (K N) a t k ^ 2 * |∑ l ∈ K N, Rs k l - κ|
        ≤ ∑ k ∈ (K N).filter (fun k => ¬ P k), uW (K N) a t k ^ 2 * (ε / (2 * (S + 1))) :=
          Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left
            (hρr N k (Finset.mem_filter.1 hk).1 (Finset.mem_filter.1 hk).2) (sq_nonneg _)
      _ = (∑ k ∈ (K N).filter (fun k => ¬ P k), uW (K N) a t k ^ 2) * (ε / (2 * (S + 1))) := by
          rw [Finset.sum_mul]
      _ ≤ S * (ε / (2 * (S + 1))) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ => sq_nonneg _).trans hSN
  have h3 : ε / (2 * (B + 1)) * B ≤ ε / 2 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have h4 : S * (ε / (2 * (S + 1))) ≤ ε / 2 := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  show ∑ k ∈ K N, uW (K N) a t k ^ 2 * |∑ l ∈ K N, Rs k l - κ| ≤ ε
  rw [← hsplit]
  linarith

end Gen

section Block

/-- **Block argument for `G ≻ 0`**: a matrix whose last row and column are those of the identity and whose
leading block is positive definite is positive definite. -/
lemma posDef_of_lastBlock_53b {n : ℕ} {M : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ}
    {M' : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hM' : M'.PosDef)
    (h1 : ∀ i j, M (Fin.castSucc i) (Fin.castSucc j) = M' i j)
    (h2 : ∀ i, M (Fin.castSucc i) (Fin.last _) = 0) (h3 : ∀ i, M (Fin.last _) (Fin.castSucc i) = 0)
    (h4 : M (Fin.last _) (Fin.last _) = 1) : M.PosDef := by
  have hH' := hM'.isHermitian
  have hsym : ∀ i j, M' j i = M' i j := fun i j => by
    have := congrFun (congrFun hH' i) j
    simpa [Matrix.conjTranspose_apply] using this
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_
  · ext i j
    rw [Matrix.conjTranspose_apply, star_trivial]
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => rfl
      | cast j => rw [h2, h3]
    | cast i =>
      induction j using Fin.lastCases with
      | last => rw [h2, h3]
      | cast j => rw [h1, h1, hsym]
  · intro x hx
    set y : Fin (n + 1) → ℝ := fun i => x (Fin.castSucc i) with hy_def
    have key : star x ⬝ᵥ (M *ᵥ x) = star y ⬝ᵥ (M' *ᵥ y) + x (Fin.last _) ^ 2 := by
      simp only [dotProduct, mulVec, Fin.sum_univ_castSucc, h1, h2, h3, h4, star_trivial, y]
      simp only [zero_mul, add_zero, zero_add, Finset.sum_const_zero, one_mul]
      ring
    rw [key]
    by_cases hy : y = 0
    · have hl : x (Fin.last _) ≠ 0 := by
        intro hl
        apply hx
        funext i
        induction i using Fin.lastCases with
        | last => exact hl
        | cast i => exact congrFun hy i
      have h0 : star y ⬝ᵥ (M' *ᵥ y) = 0 := by simp [hy]
      rw [h0]
      positivity
    · have := hM'.dotProduct_mulVec_pos hy
      nlinarith [sq_nonneg (x (Fin.last _))]

end Block

section PosDef

variable {d J : ℕ} {b e : Fin (J + 1) → Freq d → ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR : ℝ}

/-- The direction functions are bounded on the unit sphere. -/
lemma e_bound_53b (HV : ContBasisValue_52s b e β γ γR) :
    ∃ M : Fin (J + 1) → ℝ, (∀ j, 0 ≤ M j) ∧ ∀ j, ∀ y ∈ sphere (0 : Freq d) 1, |e j y| ≤ M j := by
  have hb : ∀ j, ∃ M, 0 ≤ M ∧ ∀ y ∈ sphere (0 : Freq d) 1, |e j y| ≤ M := fun j => by
    obtain ⟨M, hM⟩ := (isCompact_sphere (0 : Freq d) 1).exists_bound_of_continuousOn (HV.e_cont j)
    exact ⟨max M 0, le_max_right _ _, fun y hy =>
      (by simpa [Real.norm_eq_abs] using hM y hy : |e j y| ≤ M).trans (le_max_left _ _)⟩
  choose M hM0 hM using hb
  exact ⟨M, hM0, hM⟩

/-- **A model with the leading `J` profiles**: the profiles `(e_j, γ_j)_{j < J}` satisfy the value form of
Assumption C, with the basis `b'_j = homogCut(e_j, 2β + γ_j)` (only the profiles enter `G`). -/
lemma contBasisValue_castSucc_53b {J' : ℕ} {b e : Fin (J' + 2) → Freq d → ℝ} {γ : Fin (J' + 2) → ℝ}
    (HV : ContBasisValue_52s b e β γ γR) :
    ContBasisValue_52s (fun i => homogCut_52s (e (Fin.castSucc i)) (2 * β + γ (Fin.castSucc i)))
      (fun i => e (Fin.castSucc i)) β (fun i => γ (Fin.castSucc i)) γR := by
  obtain ⟨M, hM0, hM⟩ := e_bound_53b HV
  have hq : ∀ j : Fin (J' + 2), 0 ≤ 2 * β + γ j := fun j => by
    have := HV.gamma_nonneg j; have := HV.beta_nonneg; linarith
  refine
    { b_meas := fun j => measurable_homogCut_52s (HV.e_cont _) _
      b_bdd := ⟨∑ i, M i * 2 ^ (2 * β + γ i), fun j ω => ?_⟩
      e_cont := fun j => HV.e_cont _
      e0_pos := fun y hy => by simpa only [Fin.castSucc_zero] using HV.e0_pos y hy
      beta_nonneg := HV.beta_nonneg
      gamma_zero := by simpa only [Fin.castSucc_zero] using HV.gamma_zero
      gamma_mono := HV.gamma_mono.comp Fin.strictMono_castSucc
      gammaR := fun j => HV.gammaR _
      expansion := ⟨1, 0, fun j => by simp, fun i j hij => by simp [hij.ne'],
        fun j ω _ => ?_⟩ }
  · have hb := homogCut_bound_52s (hq (Fin.castSucc j)) (hM (Fin.castSucc j)) (hM0 _) ω
    have h1 : (1 + ‖ω‖) ^ (-(2 * β + γ (Fin.castSucc j))) ≤ 1 :=
      rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg ω]) (by linarith [hq (Fin.castSucc j)])
    have h2 : M (Fin.castSucc j) * 2 ^ (2 * β + γ (Fin.castSucc j)) ≤ ∑ i, M i * 2 ^ (2 * β + γ i) :=
      Finset.single_le_sum (f := fun i => M i * 2 ^ (2 * β + γ i))
        (fun i _ => mul_nonneg (hM0 i) (by positivity)) (Finset.mem_univ _)
    have h3 : 0 ≤ M (Fin.castSucc j) * 2 ^ (2 * β + γ (Fin.castSucc j)) := mul_nonneg (hM0 _) (by positivity)
    calc |homogCut_52s (e (Fin.castSucc j)) (2 * β + γ (Fin.castSucc j)) ω|
        ≤ M (Fin.castSucc j) * 2 ^ (2 * β + γ (Fin.castSucc j)) *
          (1 + ‖ω‖) ^ (-(2 * β + γ (Fin.castSucc j))) := hb
      _ ≤ M (Fin.castSucc j) * 2 ^ (2 * β + γ (Fin.castSucc j)) * 1 := mul_le_mul_of_nonneg_left h1 h3
      _ ≤ _ := by rw [mul_one]; exact h2
  · simp [Matrix.one_apply]

/-- The limit matrix of the leading profiles is the leading block of `GcCont_52s`. -/
lemma gcCont_castSucc_53b {J' : ℕ} (e : Fin (J' + 2) → Freq d → ℝ) (γ : Fin (J' + 2) → ℝ)
    (i j : Fin (J' + 1)) :
    GcCont_52s (fun i => e (Fin.castSucc i)) (fun i => γ (Fin.castSucc i)) i j =
      GcCont_52s e γ (Fin.castSucc i) (Fin.castSucc j) := by
  simp only [GcCont_52s, profC_52s, Fin.castSucc_zero]

/-- **P10, all cases**: `G = GcContBd_52y e γ ≻ 0` for `0 = γ₀ < ⋯ < γ_J ≤ d/2` (interior:,
`gcCont_posDef_52x`; boundary `γ_J = d/2`: block argument on the interior subfamily). -/
theorem gcContBd_posDef_53b (HV : ContBasisValue_52s b e β γ γR) (he_even : ∀ j y, e j (-y) = e j y)
    (hd : 0 < d) (hγle : ∀ j, γ j ≤ d / 2) (hne : ∀ j, ∃ y ∈ sphere (0 : Freq d) 1, e j y ≠ 0) :
    (GcContBd_52y e γ).PosDef := by
  have hd2 : (0 : ℝ) < d / 2 := by have : (0 : ℝ) < d := by exact_mod_cast hd
                                   linarith
  by_cases hint : ∀ j, γ j < d / 2
  · rw [GcContBd_eq_of_interior_52y hint]
    exact gcCont_posDef_52x HV he_even hd hint hne
  push Not at hint
  obtain ⟨j0, hj0⟩ := hint
  have hj0e : γ j0 = d / 2 := le_antisymm (hγle j0) hj0
  -- the boundary index is the last one
  have hlast : γ (Fin.last J) = d / 2 := by
    rcases (Fin.le_last j0).lt_or_eq with h | h
    · have := HV.gamma_mono h
      linarith [hγle (Fin.last J)]
    · rw [← h]; exact hj0e
  obtain _ | J' := J
  · exfalso
    have h0 : γ (Fin.last 0) = 0 := HV.gamma_zero
    linarith
  · set e' : Fin (J' + 1) → Freq d → ℝ := fun i => e (Fin.castSucc i)
    set γ' : Fin (J' + 1) → ℝ := fun i => γ (Fin.castSucc i)
    have HV' := contBasisValue_castSucc_53b HV
    have hint' : ∀ i, γ' i < d / 2 := fun i => by
      have := HV.gamma_mono (Fin.castSucc_lt_last i)
      simp only [γ']; linarith
    have hpd := gcCont_posDef_52x HV' (fun j y => he_even _ y) hd hint' (fun j => hne _)
    have hcs : ∀ i, γ (Fin.castSucc i) ≠ d / 2 := fun i => (hint' i).ne
    refine posDef_of_lastBlock_53b hpd (fun i j => ?_) (fun i => ?_) (fun i => ?_) ?_
    · rw [gcCont_castSucc_53b]
      simp [GcContBd_52y, hcs i, hcs j]
    · simp [GcContBd_52y, hlast, (Fin.castSucc_lt_last i).ne]
    · simp [GcContBd_52y, hlast, (Fin.castSucc_lt_last i).ne']
    · simp [GcContBd_52y, hlast]

/-- **`G = I` for `J = 1`, `γ₁ = d/2`** (Matérn `d = 4`, `cor:quad`(a) with `θ₁`). -/
lemma gcContBd_J1_boundary_53b {b e : Fin 2 → Freq d → ℝ} {γ : Fin 2 → ℝ}
    (HV : ContBasisValue_52s b e β γ γR) (he_even : ∀ j y, e j (-y) = e j y) (hd : 0 < d)
    (h1 : γ 1 = d / 2) (hne : ∀ j, ∃ y ∈ sphere (0 : Freq d) 1, e j y ≠ 0) :
    GcContBd_52y e γ = 1 := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have h0 : γ 0 = 0 := HV.gamma_zero
  have h00 : γ 0 ≠ d / 2 := by rw [h0]; linarith
  have hI := integral_profC_sq_pos_52s HV he_even hd 0 (by rw [h0]; linarith) (hne 0)
  ext i j
  fin_cases i <;> fin_cases j
  · simp only [Fin.zero_eta, Fin.isValue, GcContBd_52y, h00, or_self, ↓reduceIte, Matrix.one_apply_eq]
    rw [GcCont_52s, sqrt_mul_self hI.le, div_self hI.ne']
  · simp [GcContBd_52y, h1]
  · simp [GcContBd_52y, h1]
  · simp [GcContBd_52y, h1]

end PosDef

section Main

variable {d J : ℕ} {f χ : Freq d → ℝ} {b e : Fin (J + 1) → Freq d → ℝ} {μ : Fin (J + 1) → ℝ} {β : ℝ}
  {γ : Fin (J + 1) → ℝ} {γR L K₀ : ℝ}

/-- The common inputs of Step 2 for the continuous-path regressors, all cases `γ_j ≤ d/2`. -/
theorem step2GenHyp_cont_53b (HD : ContBasisDecay_52s f b μ β γ γR) (HV : ContBasisValue_52s b e β γ γR)
    (hd : 0 < d) (he_even : ∀ j y, e j (-y) = e j y) (hne : ∀ j, ∃ y ∈ sphere (0 : Freq d) 1, e j y ≠ 0)
    (hγle : ∀ j, γ j ≤ d / 2)
    (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t => (χ t : ℂ))) (hcs : HasCompactSupport (fun t => (χ t : ℂ)))
    (hχ0 : ∃ η, paperFT (fun t => (χ t : ℂ)) η ≠ 0) (hL : 0 < L) (hK : 0 < K₀) :
    Step2GenHyp_52y L K₀ (fun N : ℕ => (N : ℝ) + 1) (contReg_52s b χ (2 * π / L)) γ (GcContBd_52y e γ) := by
  obtain ⟨C, hC⟩ := contReg_C1_52y HD hχ hcs hχ0 (2 * π / L)
  exact
    { d_pos := hd
      L_pos := hL
      K0_pos := hK
      R_tendsto := tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
      gamma_nonneg := HV.gamma_nonneg
      gamma_le := fun j => by linarith [hγle j]
      reg_bdd := contReg_bdd_52y HD hχ hcs hχ0 _
      C1 := ⟨C, fun k j hk => hC k j (lt_of_lt_of_le hK hk)⟩
      diag_rate := diagRate_52y HV he_even hχ hcs hχ0 hd hL hK hγle hne
      gram_posDef := gcContBd_posDef_53b HV he_even hd hγle hne
      normGram_tendsto := normGram_tendsto_52y HD HV he_even hχ hcs hχ0 hd hL hK hγle hne }

/-- **P14 for every `J`, continuous path**: Step 2, item 3 (completion) with `κ = ∑_m |ρ_χ(2πm/L)|²`, from
`lem:loc` and the derivative-free `lem:locstat`. -/
theorem step2_complete_cont_53b (HD : ContBasisDecay_52s f b μ β γ γR) (HV : ContBasisValue_52s b e β γ γR)
    {G : Matrix (Fin (J + 1)) (Fin (J + 1)) ℝ}
    (H : Step2GenHyp_52y L K₀ (fun N : ℕ => (N : ℝ) + 1) (contReg_52s b χ (2 * π / L)) γ G)
    (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t => (χ t : ℂ))) (hcs : HasCompactSupport (fun t => (χ t : ℂ)))
    (hχ0 : ∃ η, paperFT (fun t => (χ t : ℂ)) η ≠ 0) (t : Fin (J + 1) → ℝ) :
    Tendsto (fun N => ∑ k ∈ KN_52s d L K₀ N, uW (KN_52s d L K₀ N) (contReg_52s b χ (2 * π / L)) t k ^ 2 *
      |∑ l ∈ KN_52s d L K₀ N, specRSq_52s (sgL_52s f χ (2 * π / L)) k l -
        kappaLat_52x (paperFT fun t => (χ t : ℂ)) (2 * π / L)|) atTop (𝓝 0) := by
  have hL := H.L_pos
  have ha : 0 < 2 * π / L := by positivity
  set A := paperFT fun t => (χ t : ℂ) with hAdef
  have hA : RapidDecay A := paperFT_rapidDecay hχ hcs
  have hAc : Continuous A := (contDiff_paperFT hχ hcs).continuous
  obtain ⟨q, hq0, hqs, hq⟩ := loc_q_52y HD hχ hcs hχ0 ha
  obtain ⟨cf, Cf, hcf, hfb⟩ := HD.f_bounds
  have hs : 0 ≤ 2 * β := by linarith [HD.beta_nonneg]
  have HLS := locStatUnif_of_model_52x HD HV hA hAc hχ0
  have hsum : HasSum (fun m => rhoSq A (latticePt d (2 * π / L) m)) (kappaLat_52x A (2 * π / L)) :=
    (summable_rhoSq_lattice_52x hA ha).hasSum
  refine step2_complete_gen_53b H (fun k l => specRSq_52s (sgL_52s f χ (2 * π / L)) k l) q
    (fun m => rhoSq A (latticePt d (2 * π / L) m)) (fun k l => (hq k l).1.1) hq0 hqs
    (fun k l => (hq k l).1.2) hsum (fun η hη r => ?_) t
  obtain ⟨ρ, hρ⟩ := HLS η hη r
  refine ⟨ρ, fun k l hk hlk => ?_⟩
  rw [specRSq_eq_corrSq_52x hcf (fun ω => (hfb ω).1) (fun ω => (hfb ω).2) hs HD.f_meas hχ hcs]
  exact hρ _ _ hk hlk

/-- **Step 2 and Lemma `lem:G` for every `J`** (continuous path, all cases `γ_j ≤ d/2`), packaged for
`thm_clt_contPath_model_52s`. -/
theorem contPathGramStep2_all_53b (HD : ContBasisDecay_52s f b μ β γ γR) (HV : ContBasisValue_52s b e β γ γR)
    (hd : 0 < d) (he_even : ∀ j y, e j (-y) = e j y) (hne : ∀ j, ∃ y ∈ sphere (0 : Freq d) 1, e j y ≠ 0)
    (hγle : ∀ j, γ j ≤ d / 2)
    (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t => (χ t : ℂ))) (hcs : HasCompactSupport (fun t => (χ t : ℂ)))
    (hχ0 : ∃ η, paperFT (fun t => (χ t : ℂ)) η ≠ 0) (hL : 0 < L) (hK : 0 < K₀) :
    ContPathGramStep2_52s f χ (2 * π / L) b (KN_52s d L K₀)
      (kappaLat_52x (paperFT fun t => (χ t : ℂ)) (2 * π / L)) (GcContBd_52y e γ) := by
  have H := step2GenHyp_cont_53b HD HV hd he_even hne hγle hχ hcs hχ0 hL hK
  have ha : 0 < 2 * π / L := by positivity
  obtain ⟨q, hq0, hqs, hq⟩ := loc_q_52y HD hχ hcs hχ0 ha
  exact
    { kappa_nonneg := tsum_nonneg fun m => rhoSq_nonneg_52x _ _
      gram_posDef := H.gram_posDef
      diag_tendsto := H.diag_tendsto_52y
      normGram_tendsto := H.normGram_tendsto
      step2_symm := fun t => H.step2_symm_gen_52y (regSlow_cont_52y HV hχ hcs hχ0 hL) hq0 hqs
        (fun _ k _ l _ => (hq k l).1) t
      step2_complete := step2_complete_cont_53b HD HV H hχ hcs hχ0
      step2_conj := fun t => H.step2_conj_gen_52y hq0 hqs (fun _ k _ l _ => (hq k l).2) t }

/-- **Companion Theorem `thm:clt` (Theorem 3, continuous path), every `J`, interior and boundary**:
`D_N^{1/2}(μ̂_N - μ) ⇒ N(0, μ₀² κ G⁻¹)` with `κ = ∑_{m ∈ ℤ^d} |ρ_χ(2πm/L)|²` and `G = GcContBd_52y e γ` (the
paper's `G` of Lemma `lem:G`; the boundary row and column, `γ_J = d/2`, those of the identity). Hypotheses: the
value form of Assumptions A–C with `d < 2γ_R`, orders `γ_j ≤ d/2`, `f` even, `e_j` even and not identically zero, a
real taper `χ ∈ C_c^∞` with `χ̂ ≢ 0`, and a continuous modification `Y'` of the field. -/
theorem thm_clt_contPath_all_53b [IsFiniteMeasure (specMeasure_52s f)]
    (HD : ContBasisDecay_52s f b μ β γ γR) (HV : ContBasisValue_52s b e β γ γR)
    (hd : 0 < d) (hγR : (d : ℝ) < 2 * γR) (hγle : ∀ j, γ j ≤ d / 2)
    (heven : ∀ ω, f (-ω) = f ω) (he_even : ∀ j y, e j (-y) = e j y)
    (hne : ∀ j, ∃ y ∈ sphere (0 : Freq d) 1, e j y ≠ 0)
    (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t => (χ t : ℂ))) (hcs : HasCompactSupport (fun t => (χ t : ℂ)))
    (hχ0 : ∃ η, paperFT (fun t => (χ t : ℂ)) η ≠ 0) (hL : 0 < L) (hK : 0 < K₀)
    {Y' : Freq d → (Freq d → ℝ) → ℝ} (hcont : ∀ ω, Continuous fun t => Y' t ω) (hm : ∀ t, Measurable (Y' t))
    (hmod : ∀ t, Y' t =ᵐ[gaussianField (specMeasure_52s f)] fun ω => ω t)
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Y : Ω' → EuclideanSpace ℝ (Fin (J + 1))}
    (hY : HasLaw Y (multivariateGaussian 0
      ((μ 0 ^ 2 * kappaLat_52x (paperFT fun t => (χ t : ℂ)) (2 * π / L)) • (GcContBd_52y e γ)⁻¹)) P') :
    TendstoInDistribution
      (fun N ω => Matrix.toEuclideanCLM (𝕜 := ℝ) (sqrtD (KN_52s d L K₀ N) (contReg_52s b χ (2 * π / L)))
        (toLp 2 (contEst_52s (KN_52s d L K₀ N) (contReg_52s b χ (2 * π / L)) (contB0_52s (b 0) χ (2 * π / L))
          (fun k => pathCoeff_52s volume χ Y' (freqPt L k) ω)) - toLp 2 μ))
      atTop Y (fun _ => gaussianField (specMeasure_52s f)) P' :=
  thm_clt_contPath_model_52s HD hγR heven hχ hcs hχ0 (by positivity) hcont hm hmod
    (contPathGramStep2_all_53b HD HV hd he_even hne hγle hχ hcs hχ0 hL hK) hY

/-- **Theorem 3, every `J`, from the paper's assumptions**: under the formalized Assumptions A–C (`AssC`, `AssAB`)
with `2β > d`, `γ₀ = 0 < γ₁ < ⋯ < γ_J ≤ d/2 < γ_R`, `f` even, for every real taper `χ ∈ C_c^∞`, `χ ≢ 0`, supported
in a cube of side `L`: the field has a continuous modification `Y'`, and for the estimator computed from its path
`D_N^{1/2}(μ̂_N - μ) ⇒ N(0, μ₀² κ_χ G⁻¹)`, `κ_χ = L^d∫χ⁴/(∫χ²)²`, `G = GcContBd_52y e γ`. -/
theorem thm_clt_contPath_all_paper_53b [IsFiniteMeasure (specMeasure_52s f)]
    (HC : Microergodic.AssC b e β γ γR) (HAB : Microergodic.AssAB f b μ β γR) (hd : 0 < d)
    (hβd : (d : ℝ) < 2 * β) (hγ0 : γ 0 = 0) (hmono : StrictMono γ) (hγle : ∀ j, γ j ≤ d / 2)
    (hγR : (d : ℝ) / 2 < γR) (heven : ∀ ω, f (-ω) = f ω)
    (hχ : Taper.IsTaper χ) (hχ0 : ∃ t, χ t ≠ 0) {a : Fin d → ℝ}
    (hbox : tsupport χ ⊆ {x : Freq d | ∀ i, a i ≤ x i ∧ x i ≤ a i + L}) (hL : 0 < L) (hK : 0 < K₀)
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Y : Ω' → EuclideanSpace ℝ (Fin (J + 1))}
    (hY : HasLaw Y (multivariateGaussian 0
      ((μ 0 ^ 2 * (L ^ d * (∫ x, χ x ^ 4) / (∫ x, χ x ^ 2) ^ 2)) • (GcContBd_52y e γ)⁻¹)) P') :
    ∃ Y' : Freq d → (Freq d → ℝ) → ℝ, (∀ ω, Continuous fun t => Y' t ω) ∧ (∀ t, Measurable (Y' t)) ∧
      (∀ t, Y' t =ᵐ[gaussianField (specMeasure_52s f)] fun ω => ω t) ∧
    TendstoInDistribution
      (fun N ω => Matrix.toEuclideanCLM (𝕜 := ℝ) (sqrtD (KN_52s d L K₀ N) (contReg_52s b χ (2 * π / L)))
        (toLp 2 (contEst_52s (KN_52s d L K₀ N) (contReg_52s b χ (2 * π / L)) (contB0_52s (b 0) χ (2 * π / L))
          (fun k => pathCoeff_52s volume χ Y' (freqPt L k) ω)) - toLp 2 μ))
      atTop Y (fun _ => gaussianField (specMeasure_52s f)) P' := by
  have hχC : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t => (χ t : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp hχ.smooth
  have hsC : HasCompactSupport (fun t => (χ t : ℂ)) := hχ.compact.comp_left Complex.ofReal_zero
  rw [← kappaLat_eq_52x hχ hL hbox] at hY
  obtain ⟨c₁, c₂, hc₁, hfb⟩ := HAB.asymp
  have hf0 : ∀ ω, 0 ≤ f ω := fun ω => le_trans (by positivity) (hfb ω).1
  obtain ⟨Y', hcont, hm, hmod⟩ := exists_contMod_specMeasure_52x hd hβd (fun ω => (hfb ω).2) hf0 HAB.meas
  have hdR : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hβ : 0 ≤ β := by linarith
  have hR : ∀ j, γ j < γR := fun j => lt_of_le_of_lt (hγle j) hγR
  exact ⟨Y', hcont, hm, hmod, thm_clt_contPath_all_53b (contBasisDecay_of_assAB_52s HAB HC hβ hγ0 hmono hR)
    (contBasisValue_of_assC_52s HC hβ hγ0 hmono hR) hd (by linarith) hγle heven HC.e_even HC.e_ne hχC hsC
    (paperFT_ne_zero_52x hχ hχ0) hL hK hcont hm hmod hY⟩

/-- **Theorem 3, interior case** (`γ_j < d/2` for all `j`, `cor:quad`(b)): `G = GcCont_52s e γ`. -/
theorem thm_clt_contPath_interior_all_53b [IsFiniteMeasure (specMeasure_52s f)]
    (HC : Microergodic.AssC b e β γ γR) (HAB : Microergodic.AssAB f b μ β γR) (hd : 0 < d)
    (hβd : (d : ℝ) < 2 * β) (hγ0 : γ 0 = 0) (hmono : StrictMono γ) (hint : ∀ j, γ j < d / 2)
    (hγR : (d : ℝ) / 2 < γR) (heven : ∀ ω, f (-ω) = f ω)
    (hχ : Taper.IsTaper χ) (hχ0 : ∃ t, χ t ≠ 0) {a : Fin d → ℝ}
    (hbox : tsupport χ ⊆ {x : Freq d | ∀ i, a i ≤ x i ∧ x i ≤ a i + L}) (hL : 0 < L) (hK : 0 < K₀)
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Y : Ω' → EuclideanSpace ℝ (Fin (J + 1))}
    (hY : HasLaw Y (multivariateGaussian 0
      ((μ 0 ^ 2 * (L ^ d * (∫ x, χ x ^ 4) / (∫ x, χ x ^ 2) ^ 2)) • (GcCont_52s e γ)⁻¹)) P') :
    ∃ Y' : Freq d → (Freq d → ℝ) → ℝ, (∀ ω, Continuous fun t => Y' t ω) ∧ (∀ t, Measurable (Y' t)) ∧
      (∀ t, Y' t =ᵐ[gaussianField (specMeasure_52s f)] fun ω => ω t) ∧
    TendstoInDistribution
      (fun N ω => Matrix.toEuclideanCLM (𝕜 := ℝ) (sqrtD (KN_52s d L K₀ N) (contReg_52s b χ (2 * π / L)))
        (toLp 2 (contEst_52s (KN_52s d L K₀ N) (contReg_52s b χ (2 * π / L)) (contB0_52s (b 0) χ (2 * π / L))
          (fun k => pathCoeff_52s volume χ Y' (freqPt L k) ω)) - toLp 2 μ))
      atTop Y (fun _ => gaussianField (specMeasure_52s f)) P' := by
  rw [← GcContBd_eq_of_interior_52y hint] at hY
  exact thm_clt_contPath_all_paper_53b HC HAB hd hβd hγ0 hmono (fun j => (hint j).le) hγR heven hχ hχ0 hbox
    hL hK hY

end Main

section J1

variable {d : ℕ} {f χ : Freq d → ℝ} {b e : Fin 2 → Freq d → ℝ} {μ : Fin 2 → ℝ} {β : ℝ}
  {γ : Fin 2 → ℝ} {γR L K₀ : ℝ}

/-- **Theorem 3 with one boundary coefficient** (`J = 1`, `γ₁ = d/2`; Matérn `d = 4`, `cor:quad`(a) with `θ₁`):
`G = I`, so `D_N^{1/2}(μ̂_N - μ) ⇒ N(0, μ₀² κ_χ I)`. -/
theorem thm_clt_contPath_J1_boundary_53b [IsFiniteMeasure (specMeasure_52s f)]
    (HC : Microergodic.AssC b e β γ γR) (HAB : Microergodic.AssAB f b μ β γR) (hd : 0 < d)
    (hβd : (d : ℝ) < 2 * β) (hγ0 : γ 0 = 0) (hγ1 : γ 1 = d / 2)
    (hγR : (d : ℝ) / 2 < γR) (heven : ∀ ω, f (-ω) = f ω)
    (hχ : Taper.IsTaper χ) (hχ0 : ∃ t, χ t ≠ 0) {a : Fin d → ℝ}
    (hbox : tsupport χ ⊆ {x : Freq d | ∀ i, a i ≤ x i ∧ x i ≤ a i + L}) (hL : 0 < L) (hK : 0 < K₀)
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Y : Ω' → EuclideanSpace ℝ (Fin 2)}
    (hY : HasLaw Y (multivariateGaussian 0
      ((μ 0 ^ 2 * (L ^ d * (∫ x, χ x ^ 4) / (∫ x, χ x ^ 2) ^ 2)) • (1 : Matrix (Fin 2) (Fin 2) ℝ))) P') :
    ∃ Y' : Freq d → (Freq d → ℝ) → ℝ, (∀ ω, Continuous fun t => Y' t ω) ∧ (∀ t, Measurable (Y' t)) ∧
      (∀ t, Y' t =ᵐ[gaussianField (specMeasure_52s f)] fun ω => ω t) ∧
    TendstoInDistribution
      (fun N ω => Matrix.toEuclideanCLM (𝕜 := ℝ) (sqrtD (KN_52s d L K₀ N) (contReg_52s b χ (2 * π / L)))
        (toLp 2 (contEst_52s (KN_52s d L K₀ N) (contReg_52s b χ (2 * π / L)) (contB0_52s (b 0) χ (2 * π / L))
          (fun k => pathCoeff_52s volume χ Y' (freqPt L k) ω)) - toLp 2 μ))
      atTop Y (fun _ => gaussianField (specMeasure_52s f)) P' := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hmono : StrictMono γ := by
    refine Fin.strictMono_iff_lt_succ.2 fun i => ?_
    fin_cases i
    simp only [Fin.zero_eta, Fin.isValue, Fin.castSucc_zero, Fin.succ_zero_eq_one, hγ0, hγ1]
    linarith
  have hdR : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hβ : 0 ≤ β := by linarith
  have hR : ∀ j, γ j < γR := fun j => by
    fin_cases j
    · simp only [Fin.zero_eta, Fin.isValue, hγ0]; linarith
    · simp only [Fin.mk_one, Fin.isValue, hγ1]; exact hγR
  have hG := gcContBd_J1_boundary_53b (contBasisValue_of_assC_52s HC hβ hγ0 hmono hR) HC.e_even hd hγ1 HC.e_ne
  have hγle : ∀ j, γ j ≤ d / 2 := fun j => by
    fin_cases j
    · simp only [Fin.zero_eta, Fin.isValue, hγ0]; linarith
    · simp only [Fin.mk_one, Fin.isValue, hγ1]; exact le_rfl
  have hI : (1 : Matrix (Fin 2) (Fin 2) ℝ) = (GcContBd_52y e γ)⁻¹ := by rw [hG, inv_one]
  rw [hI] at hY
  exact thm_clt_contPath_all_paper_53b HC HAB hd hβd hγ0 hmono hγle hγR heven hχ hχ0 hbox hL hK hY

end J1

end MLEJets.ContPathBridgeR53b
