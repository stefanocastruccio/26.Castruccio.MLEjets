import Mathlib
import MLEJets.Bridge.QuadleakPaper_57d
import MLEJets.Bridge.CorQuadStratConditional_53i
import MLEJets.QuadSharp

/-!
# `prop:quad`(d): sharpness in the mean, on the concrete field and both designs

`J = 0`. `(#𝒦_N)^{1/2}(E μ̂^T_{N,0} - E μ̂_{N,0}) → ∞` for `a_iid < a < 1` (design (I)) and `a_strat < a < 1` (design (II)):
**`quad_d_paper_57d`**. Steps: `E|X^T_k|² - v_k = e_k²` exactly (`second_moment_57d`), `μ̂_{N,0}` is the average of
`|X_k|²/B₀(k)` (`contEst_J0_57d`), `B₀(k) ≤ C|k|^{-2β}`, `Σ_{𝒦_N}|k|^r ≥ cN^{r+d}` (`lattice_lower_57d`), and the lower
bounds of `e_k²` (`integral_quadErrI_sq_eq_57d`, `v_k → 0`; `quadleakII_lower_57d`).

No `sorry`, no new axiom.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Real Metric WithLp Matrix
open scoped Topology ComplexConjugate NNReal

namespace MLEJets.QuadR57d

open GaussianLean GaussianLean.ContPathR52s MLEJets.ContPathBridgeR53b MLEJets.QuadCoupR53e MLEJets.ContPathBridgeR52y
open MLEJets.StratInfoR53i AsymptoticStats.RandomDesign MLEJets.ContPathBridgeR52x MLEJets.QuadleakR57d MLEJets.ContPathBridgeR52s

variable {d : ℕ}

/-- `E|X + E|² = E|X|² + E|E|²` when the section integrals of `E` vanish. -/
lemma second_moment_57d {Ω Θ : Type*} [MeasurableSpace Ω] [MeasurableSpace Θ] {P : Measure Ω} {Q : Measure Θ}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {X : Ω → ℂ} {G : Ω × Θ → ℂ} (hX : MemLp X 2 P)
    (hG : MemLp G 2 (P.prod Q)) (h0 : ∀ ω, ∫ θ, G (ω, θ) ∂Q = 0) :
    Integrable (fun ω => ‖X ω.1 + G ω‖ ^ 2) (P.prod Q) ∧
    ∫ ω, ‖X ω.1 + G ω‖ ^ 2 ∂(P.prod Q) = ∫ ω, ‖X ω‖ ^ 2 ∂P + ∫ ω, ‖G ω‖ ^ 2 ∂(P.prod Q) := by
  have hX' : MemLp (fun ω : Ω × Θ => X ω.1) 2 (P.prod Q) := hX.comp_measurePreserving measurePreserving_fst
  have hXc : MemLp (fun ω : Ω × Θ => conj (X ω.1)) 2 (P.prod Q) :=
    hX'.congr_norm (Complex.continuous_conj.comp_aestronglyMeasurable hX'.aestronglyMeasurable)
      (Eventually.of_forall fun ω => by simp)
  have hXG : Integrable (fun ω : Ω × Θ => conj (X ω.1) * G ω) (P.prod Q) := hXc.integrable_mul hG
  have i1 : Integrable (fun ω : Ω × Θ => ‖X ω.1‖ ^ 2) (P.prod Q) :=
    (memLp_two_iff_integrable_sq_norm hX'.aestronglyMeasurable).1 hX'
  have i2 : Integrable (fun ω => ‖G ω‖ ^ 2) (P.prod Q) := (memLp_two_iff_integrable_sq_norm hG.aestronglyMeasurable).1 hG
  have hs : MemLp (fun ω => X ω.1 + G ω) 2 (P.prod Q) := hX'.add hG
  refine ⟨(memLp_two_iff_integrable_sq_norm hs.aestronglyMeasurable).1 hs, ?_⟩
  have hz : ∫ ω, conj (X ω.1) * G ω ∂(P.prod Q) = 0 := by
    rw [integral_prod _ hXG]
    simp [integral_const_mul, h0]
  have hpt : ∀ ω : Ω × Θ, ‖X ω.1 + G ω‖ ^ 2 = (‖X ω.1‖ ^ 2 + ‖G ω‖ ^ 2) + 2 * (conj (X ω.1) * G ω).re := fun ω => by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.conj_re,
      Complex.conj_im]
    ring
  have i12 : Integrable (fun ω : Ω × Θ => ‖X ω.1‖ ^ 2 + ‖G ω‖ ^ 2) (P.prod Q) := i1.add i2
  have i3 : Integrable (fun ω : Ω × Θ => 2 * (conj (X ω.1) * G ω).re) (P.prod Q) := hXG.re.const_mul 2
  have hre : ∫ ω, (conj (X ω.1) * G ω).re ∂(P.prod Q) = 0 := by
    have : ∫ ω, (conj (X ω.1) * G ω).re ∂(P.prod Q) = (∫ ω, conj (X ω.1) * G ω ∂(P.prod Q)).re := integral_re hXG
    rw [this, hz, Complex.zero_re]
  simp_rw [hpt]
  rw [integral_add i12 i3, integral_add i1 i2, integral_const_mul, hre, integral_fun_fst (fun ω => ‖X ω‖ ^ 2),
    probReal_univ, one_smul]
  ring

/-- For `J = 0` and `a₀ ≡ 1` the estimator is the average of `|X_k|²/B₀(k)`. -/
lemma contEst_J0_57d {ι : Type*} (K : Finset ι) {a : ι → Fin 1 → ℝ} (ha : ∀ k, a k 0 = 1) (B0 : ι → ℝ) (X : ι → ℂ) :
    contEst_52s K a B0 X 0 = 1 / (K.card : ℝ) * ∑ k ∈ K, ‖X k‖ ^ 2 / B0 k := by
  have hH : gramOn K a 0 0 = K.card := by
    simp [gramOn, Matrix.sum_apply, vecMulVec_apply, ha]
  simp only [contEst_52s, mulVec, dotProduct, Finset.univ_unique, Finset.sum_singleton, Fin.default_eq_zero,
    Matrix.inv_subsingleton, Matrix.diagonal_apply_eq, hH, Ring.inverse_eq_inv', Finset.sum_apply, Pi.smul_apply, ha,
    smul_eq_mul, mul_one, one_div, Complex.normSq_eq_norm_sq]

/-- **`E μ̂^T_{N,0} - E μ̂_{N,0} = (1/#𝒦)Σ e_k²/B₀(k)`** for `J = 0` and centred square-integrable errors. -/
lemma mean_shift_57d {f χ : Freq d → ℝ} [IsFiniteMeasure (specMeasure_52s f)] {b : Fin 1 → Freq d → ℝ} {L K₀ : ℝ}
    (ha : ∀ k, contReg_52s b χ (2 * π / L) k 0 = 1)
    {Y' : Freq d → (Freq d → ℝ) → ℝ} {Ωd : Type*} [MeasurableSpace Ωd] (Q : Measure Ωd) [IsProbabilityMeasure Q]
    (G : (Fin d → ℤ) → (Freq d → ℝ) × Ωd → ℂ) (M : ℕ)
    (hX : ∀ k, MemLp (fun ω => pathCoeff_52s volume χ Y' (freqPt L k) ω) 2 (gaussianField (specMeasure_52s f)))
    (hG : ∀ k, MemLp (G k) 2 ((gaussianField (specMeasure_52s f)).prod Q)) (h0 : ∀ k y, ∫ θ, G k (y, θ) ∂Q = 0) :
    ∫ ω, quadMuHat_53e b χ L K₀ Y' G M ω 0 ∂((gaussianField (specMeasure_52s f)).prod Q) -
        ∫ y, contMuHat_53b b χ L K₀ Y' M y 0 ∂(gaussianField (specMeasure_52s f)) =
      1 / ((KN_52s d L K₀ M).card : ℝ) * ∑ k ∈ KN_52s d L K₀ M,
        (∫ ω, ‖G k ω‖ ^ 2 ∂((gaussianField (specMeasure_52s f)).prod Q)) / contB0_52s (b 0) χ (2 * π / L) k := by
  have e1 : ∀ ω, quadMuHat_53e b χ L K₀ Y' G M ω 0 = 1 / ((KN_52s d L K₀ M).card : ℝ) * ∑ k ∈ KN_52s d L K₀ M,
      ‖pathCoeff_52s volume χ Y' (freqPt L k) ω.1 + G k ω‖ ^ 2 / contB0_52s (b 0) χ (2 * π / L) k := fun ω =>
    contEst_J0_57d _ ha _ _
  have e2 : ∀ y, contMuHat_53b b χ L K₀ Y' M y 0 = 1 / ((KN_52s d L K₀ M).card : ℝ) * ∑ k ∈ KN_52s d L K₀ M,
      ‖pathCoeff_52s volume χ Y' (freqPt L k) y‖ ^ 2 / contB0_52s (b 0) χ (2 * π / L) k := fun y =>
    contEst_J0_57d _ ha _ _
  have h2 := fun k => second_moment_57d (hX k) (hG k) (h0 k)
  simp_rw [e1, e2]
  rw [integral_const_mul, integral_const_mul, ← mul_sub, integral_finsetSum _ fun k _ => (h2 k).1.div_const _,
    integral_finsetSum _ fun k _ =>
      ((memLp_two_iff_integrable_sq_norm (hX k).aestronglyMeasurable).1 (hX k)).div_const _, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_div, integral_div, (h2 k).2, ← sub_div, add_sub_cancel_left]

/-- **`Σ_{𝒦}|k|^r ≥ cN^{r+d}`** from `#𝒦 ≥ c₀N^d` (large frequencies carry at least half of the count). -/
lemma lattice_lower_57d (hd : 0 < d) {L : ℝ} (hL : 0 < L) {ι : Type*} {l : Filter ι} {N : ι → ℝ} (hN : Tendsto N l atTop)
    (K : ι → Finset (Fin d → ℤ)) {c₀ : ℝ} (hc₀ : 0 < c₀) (hK : ∀ᶠ i in l, c₀ * N i ^ (d : ℝ) ≤ (K i).card) {r : ℝ} (hr : 0 ≤ r) :
    ∃ c > 0, ∀ᶠ i in l, c * N i ^ (r + d) ≤ ∑ k ∈ K i, ‖freqPt L k‖ ^ r := by
  classical
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  set A := (L / π + 1) ^ d
  have hA : 0 < A := by positivity
  set δ := (c₀ / (2 * A)) ^ (1 / (d : ℝ))
  have hδ : 0 < δ := by positivity
  have hδd : A * δ ^ (d : ℝ) = c₀ / 2 := by
    simp only [δ]
    rw [← rpow_mul (by positivity), one_div_mul_cancel hdR.ne', rpow_one]; field_simp
  refine ⟨c₀ / 2 * δ ^ r, by positivity, ?_⟩
  filter_upwards [hK, hN.eventually_ge_atTop (1 / δ), hN.eventually_gt_atTop 0] with i hi h1 hN0
  have hδN : 1 ≤ δ * N i := by rw [div_le_iff₀ hδ] at h1; linarith
  have hlow := lattice_sum_rpow_le hL hδN le_rfl ((K i).filter fun k => ‖freqPt L k‖ ≤ δ * N i)
    (fun z hz => (Finset.mem_filter.1 hz).2)
  simp only [rpow_zero, Finset.sum_const, nsmul_eq_mul, mul_one, zero_add] at hlow
  rw [mul_rpow hδ.le hN0.le, ← mul_assoc, hδd] at hlow
  have hsplit := Finset.card_filter_add_card_filter_not (s := K i) (fun k => ‖freqPt L k‖ ≤ δ * N i)
  have hsplitR : (((K i).filter fun k => ‖freqPt L k‖ ≤ δ * N i).card : ℝ) +
      ((K i).filter fun k => ¬ ‖freqPt L k‖ ≤ δ * N i).card = (K i).card := by exact_mod_cast hsplit
  have hhigh : c₀ / 2 * N i ^ (d : ℝ) ≤ ((K i).filter fun k => ¬ ‖freqPt L k‖ ≤ δ * N i).card := by linarith
  calc c₀ / 2 * δ ^ r * N i ^ (r + d) = (c₀ / 2 * N i ^ (d : ℝ)) * (δ * N i) ^ r := by
        rw [mul_rpow hδ.le hN0.le, rpow_add hN0]; ring
    _ ≤ ((K i).filter fun k => ¬ ‖freqPt L k‖ ≤ δ * N i).card * (δ * N i) ^ r :=
        mul_le_mul_of_nonneg_right hhigh (by positivity)
    _ = ∑ _k ∈ (K i).filter (fun k => ¬ ‖freqPt L k‖ ≤ δ * N i), (δ * N i) ^ r := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ k ∈ (K i).filter (fun k => ¬ ‖freqPt L k‖ ≤ δ * N i), ‖freqPt L k‖ ^ r :=
        Finset.sum_le_sum fun k hk => rpow_le_rpow (by positivity) (not_le.1 (Finset.mem_filter.1 hk).2).le hr
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => rpow_nonneg (norm_nonneg _) _

/-- **`quad_d_iid` with the lower bound `e_k² ≥ ch^d` only for `|k| ≥ K₁`** (finitely many exceptions). -/
lemma quad_d_iid_57d (hd : 0 < d) {L : ℝ} (hL : 0 < L) {ι : Type*} {l : Filter ι} {β a : ℝ} (hβ : (d : ℝ) < 2 * β)
    (ha : MLEJets.Quad.aIid β d < a) {h N : ι → ℝ} (hh : Tendsto h l (𝓝[>] 0)) (hN : ∀ i, N i = h i ^ (-a))
    (K : ι → Finset (Fin d → ℤ)) (hnk : ∀ i, ∀ k ∈ K i, 0 < ‖freqPt L k‖)
    (hcard : ∃ C > 0, ∀ᶠ i in l, 0 < (K i).card ∧ ((K i).card : ℝ) ≤ C * N i ^ (d : ℝ))
    {B0 : (Fin d → ℤ) → ℝ} {CB cB : ℝ} (hCB : 0 < CB) (hcB : 0 < cB)
    (hB0 : ∀ i, ∀ k ∈ K i, cB * ‖freqPt L k‖ ^ (-(2 * β)) ≤ B0 k ∧ B0 k ≤ CB * ‖freqPt L k‖ ^ (-(2 * β)))
    (hsum : ∃ c > 0, ∀ᶠ i in l, c * N i ^ (2 * β + d) ≤ ∑ k ∈ K i, ‖freqPt L k‖ ^ (2 * β))
    (e2 : ι → (Fin d → ℤ) → ℝ) (he0 : ∀ i k, 0 ≤ e2 i k) {K₁ ce : ℝ} (hce : 0 < ce)
    (he : ∀ᶠ i in l, ∀ k ∈ K i, K₁ ≤ ‖freqPt L k‖ → ce * h i ^ (d : ℝ) ≤ e2 i k) :
    Tendsto (fun i => ((K i).card : ℝ) ^ (-(1 / 2 : ℝ)) * ∑ k ∈ K i, e2 i k / B0 k) l atTop := by
  classical
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hBpos : ∀ i, ∀ k ∈ K i, 0 < B0 k := fun i k hk =>
    lt_of_lt_of_le (mul_pos hcB (rpow_pos_of_pos (hnk i k hk) _)) (hB0 i k hk).1
  set e2' : ι → (Fin d → ℤ) → ℝ := fun i k => max (e2 i k) (ce * h i ^ (d : ℝ))
  have H := MLEJets.Quad.quad_d_iid (β := β) (d := (d : ℝ)) (a := a) hdR hβ ha hh hN K (fun k => ‖freqPt L k‖) hnk hcard
    (fun _ => B0) ⟨CB, hCB, Eventually.of_forall fun i k hk => ⟨hBpos i k hk, (hB0 i k hk).2⟩⟩ hsum e2'
    ⟨ce, hce, Eventually.of_forall fun i k _ => le_max_right _ _⟩
  set K₂ := max K₁ 1
  set W := (L / π + 1) ^ d * K₂ ^ ((0 : ℝ) + d) * (ce * (cB⁻¹ * K₂ ^ (2 * β)))
  have hbound : ∀ᶠ i in l, ((K i).card : ℝ) ^ (-(1 / 2 : ℝ)) * ∑ k ∈ K i, e2' i k / B0 k - W ≤
      ((K i).card : ℝ) ^ (-(1 / 2 : ℝ)) * ∑ k ∈ K i, e2 i k / B0 k := by
    obtain ⟨_, _, hc⟩ := hcard
    have hh1 : ∀ᶠ i in l, h i < 1 := (tendsto_nhdsWithin_iff.1 hh).1.eventually (gt_mem_nhds one_pos)
    filter_upwards [hc, he, hh self_mem_nhdsWithin, hh1] with i hci hei hhi hhi1
    have hhi0 : 0 < h i := hhi
    have hhd : h i ^ (d : ℝ) ≤ 1 := rpow_le_one hhi0.le hhi1.le hdR.le
    have hc1 : ((K i).card : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 1 :=
      rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hci.1) (by norm_num)
    have hc0 : 0 ≤ ((K i).card : ℝ) ^ (-(1 / 2 : ℝ)) := rpow_nonneg (Nat.cast_nonneg _) _
    have hdiff : ∑ k ∈ K i, e2' i k / B0 k ≤ ∑ k ∈ K i, e2 i k / B0 k + W := by
      have hterm : ∀ k ∈ K i, e2' i k / B0 k ≤ e2 i k / B0 k +
          (if ‖freqPt L k‖ ≤ K₂ then ce * (cB⁻¹ * K₂ ^ (2 * β)) else 0) := fun k hk => by
        have hB := hBpos i k hk
        have hn := hnk i k hk
        by_cases hk1 : K₁ ≤ ‖freqPt L k‖
        · have : e2' i k = e2 i k := max_eq_left (hei k hk hk1)
          rw [this]
          refine le_add_of_nonneg_right ?_
          split_ifs <;> positivity
        · have hk2 : ‖freqPt L k‖ ≤ K₂ := (not_le.1 hk1).le.trans (le_max_left _ _)
          rw [if_pos hk2]
          have h1 : e2' i k ≤ e2 i k + ce := max_le (by linarith)
            ((mul_le_of_le_one_right hce.le hhd).trans (by linarith [he0 i k]))
          have h2 : 1 / B0 k ≤ cB⁻¹ * K₂ ^ (2 * β) := by
            have h3 := (hB0 i k hk).1
            rw [rpow_neg hn.le] at h3
            have h4 : ‖freqPt L k‖ ^ (2 * β) ≤ K₂ ^ (2 * β) := rpow_le_rpow hn.le hk2 (by linarith)
            have h5 : 0 < ‖freqPt L k‖ ^ (2 * β) := rpow_pos_of_pos hn _
            calc 1 / B0 k ≤ 1 / (cB * (‖freqPt L k‖ ^ (2 * β))⁻¹) := one_div_le_one_div_of_le (by positivity) h3
              _ = cB⁻¹ * ‖freqPt L k‖ ^ (2 * β) := by field_simp
              _ ≤ _ := mul_le_mul_of_nonneg_left h4 (by positivity)
          calc e2' i k / B0 k ≤ (e2 i k + ce) / B0 k := div_le_div_of_nonneg_right h1 hB.le
            _ = e2 i k / B0 k + ce * (1 / B0 k) := by ring
            _ ≤ _ := by gcongr
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hcnt := lattice_sum_rpow_le hL (le_max_right K₁ 1) le_rfl ((K i).filter fun k => ‖freqPt L k‖ ≤ K₂)
        (fun z hz => (Finset.mem_filter.1 hz).2)
      simp only [rpow_zero, Finset.sum_const, nsmul_eq_mul, mul_one] at hcnt
      have : 0 ≤ ce * (cB⁻¹ * K₂ ^ (2 * β)) := by
        have : 0 < K₂ := lt_of_lt_of_le one_pos (le_max_right _ _)
        positivity
      linarith [mul_le_mul_of_nonneg_right hcnt this]
    have hW0 : 0 ≤ W := by
      have : 0 < K₂ := lt_of_lt_of_le one_pos (le_max_right _ _)
      positivity
    nlinarith [mul_le_mul_of_nonneg_left hdiff hc0, mul_le_mul_of_nonneg_right hc1 hW0]
  exact tendsto_atTop_mono' l hbound (tendsto_atTop_add_const_right _ (-W) H)

set_option maxHeartbeats 4000000 in
/-- **`prop:quad`(d), sharpness in the mean.** `J = 0`; the field satisfies the hypotheses of Theorem 3 (`AssC`, `AssAB`,
known smoothness), `χ ≢ 0` a `C_c^∞` taper, `Y'` any continuous version. With `N = h^{-a}`:
* design (I), `h = n^{-1/d}`, `a_iid < a < 1`: `(#𝒦_N)^{1/2}(E μ̂^T_{N,0} - E μ̂_{N,0}) → ∞`;
* design (II), `h_m → 0`, `a_strat < a < 1`, `supp χ ⊂ D°`, `D` bounded: the same.
`E μ̂^T` is over field and design. -/
theorem quad_d_paper_57d {f χ : Freq d → ℝ} {b e : Fin 1 → Freq d → ℝ} {μ : Fin 1 → ℝ} {β : ℝ}
    {γ : Fin 1 → ℝ} {γR L K₀ : ℝ} [IsFiniteMeasure (specMeasure_52s f)]
    (HC : Microergodic.AssC b e β γ γR) (HAB : Microergodic.AssAB f b μ β γR) (hd : 0 < d)
    (hβd : (d : ℝ) < 2 * β) (hγ0 : γ 0 = 0) (hγR : (d : ℝ) / 2 < γR) (heven : ∀ ω, f (-ω) = f ω)
    (hχ : Taper.IsTaper χ) (hχ0 : ∃ t, χ t ≠ 0) (hL : 0 < L) (hK : 0 < K₀)
    (Y' : Freq d → (Freq d → ℝ) → ℝ) (hYcont : ∀ ω, Continuous fun t => Y' t ω) (hm : ∀ t, Measurable (Y' t))
    (hmod : ∀ t, Y' t =ᵐ[gaussianField (specMeasure_52s f)] fun ω => ω t) :
    (∀ (ρ : Measure (Freq d)) [IsProbabilityMeasure ρ] (p : Freq d → ℝ≥0) (p₀ : ℝ), DesignI volume ρ p χ p₀ →
      ∀ a : ℝ, MLEJets.Quad.aIid β d < a → a < 1 →
      Tendsto (fun n : ℕ => ((KN_52s d L K₀ (cutoff_53b a ((n : ℝ) ^ (-(1 / (d : ℝ)))))).card : ℝ) ^ (1 / 2 : ℝ) *
        (∫ ω, quadMuHat_53e b χ L K₀ Y' (fun k => quadErrI_53e n p Y' χ (freqPt L k))
            (cutoff_53b a ((n : ℝ) ^ (-(1 / (d : ℝ))))) ω 0
            ∂((gaussianField (specMeasure_52s f)).prod (Measure.infinitePi fun _ : ℕ => ρ)) -
          ∫ y, contMuHat_53b b χ L K₀ Y' (cutoff_53b a ((n : ℝ) ^ (-(1 / (d : ℝ))))) y 0
            ∂(gaussianField (specMeasure_52s f)))) atTop atTop) ∧
    (∀ (D : Set (Freq d)), Bornology.IsBounded D → tsupport χ ⊆ interior D →
      ∀ h : ℕ → ℝ, Tendsto h atTop (𝓝[>] 0) → (∀ m, 0 < h m) → ∀ a : ℝ, MLEJets.Quad.aStrat β d < a → a < 1 →
      Tendsto (fun m : ℕ => ((KN_52s d L K₀ (cutoff_53b a (h m))).card : ℝ) ^ (1 / 2 : ℝ) *
        (∫ ω, quadMuHat_53e b χ L K₀ Y' (fun k => quadErrII_53i (D := D) (hs := h) m Y' χ (freqPt L k))
            (cutoff_53b a (h m)) ω 0 ∂((gaussianField (specMeasure_52s f)).prod (stratLaw_53i D h)) -
          ∫ y, contMuHat_53b b χ L K₀ Y' (cutoff_53b a (h m)) y 0 ∂(gaussianField (specMeasure_52s f)))) atTop atTop) := by
  classical
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hβ : 0 ≤ β := by linarith
  have hmono : StrictMono γ := fun i j hij => absurd hij (by rw [Subsingleton.elim i j]; exact lt_irrefl _)
  have hγle : ∀ j, γ j ≤ d / 2 := fun j => by rw [Subsingleton.elim j 0, hγ0]; positivity
  have hR : ∀ j, γ j < γR := fun j => lt_of_le_of_lt (hγle j) hγR
  have HD := contBasisDecay_of_assAB_52s HAB HC hβ hγ0 hmono hR
  have HV := contBasisValue_of_assC_52s HC hβ hγ0 hmono hR
  have hY := isContMod_53e hYcont hm hmod
  have hχc : Continuous χ := hχ.smooth.continuous
  have hχi : Integrable χ volume := hχc.integrable_of_hasCompactSupport hχ.compact
  have hχC : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t => (χ t : ℂ)) := Complex.ofRealCLM.contDiff.comp hχ.smooth
  have hsC : HasCompactSupport (fun t => (χ t : ℂ)) := hχ.compact.comp_left Complex.ofReal_zero
  have hχ0' := paperFT_ne_zero_52x hχ hχ0
  have hA : RapidDecay (paperFT fun t => (χ t : ℂ)) := paperFT_rapidDecay hχC hsC
  have hAc : Continuous (paperFT fun t => (χ t : ℂ)) := (contDiff_paperFT hχC hsC).continuous
  obtain ⟨cf, Cf, hcf, hfb⟩ := HAB.asymp
  have hX : ∀ k, MemLp (fun ω => pathCoeff_52s volume χ Y' (freqPt L k) ω) 2 (gaussianField (specMeasure_52s f)) := fun k =>
    (memLp_two_iff_integrable_sq_norm (stronglyMeasurable_pathCoeff_53e hYcont hm hχc.measurable
      (freqPt L k)).aestronglyMeasurable).2 (hY.gaussC_pathX hχi (freqPt L k)).integrable_normSq
  have hreg : ∀ k, contReg_52s b χ (2 * π / L) k 0 = 1 := contReg_zero_53b HD hχC hsC hχ0' _
  have hmemK : ∀ N : ℕ, ∀ k ∈ KN_52s d L K₀ N, K₀ ≤ ‖freqPt L k‖ := fun N k hk => ((mem_freqSet hL).1 hk).2.1
  -- `B₀(k) ≍ |k|^{-2β}` on `𝒦_N`
  obtain ⟨c0, hc0, hB0l⟩ := HD.B0_lower hA hAc hχ0'
  obtain ⟨cb, Cb, hcb, hbb⟩ := HD.b0_bounds
  have hb0abs : ∀ ω, |b 0 ω| ≤ Cb * (1 + ‖ω‖) ^ (-(2 * β)) := fun ω => by
    rw [abs_of_nonneg (le_trans (by positivity) (hbb ω).1)]; exact (hbb ω).2
  set CB₀ := Cb * (∫ η : Freq d, (1 + ‖η‖) ^ |2 * β| * ‖paperFT (fun t => (χ t : ℂ)) η‖ ^ 2)
  set CB := max CB₀ 1
  have hCB : 0 < CB := lt_of_lt_of_le one_pos (le_max_right _ _)
  set cB := c0 * (1 + 1 / K₀) ^ (-(2 * β))
  have hcB : 0 < cB := by positivity
  have hB0 : ∀ k : Fin d → ℤ, K₀ ≤ ‖freqPt L k‖ → cB * ‖freqPt L k‖ ^ (-(2 * β)) ≤ contB0_52s (b 0) χ (2 * π / L) k ∧
      contB0_52s (b 0) χ (2 * π / L) k ≤ CB * ‖freqPt L k‖ ^ (-(2 * β)) := fun k hk => by
    have hk0 : 0 < ‖freqPt L k‖ := lt_of_lt_of_le hK hk
    constructor
    · have h2 := bracket_lower_53e hK hk (by linarith : 0 ≤ 2 * β)
      calc cB * ‖freqPt L k‖ ^ (-(2 * β)) = c0 * ((1 + 1 / K₀) ^ (-(2 * β)) * ‖freqPt L k‖ ^ (-(2 * β))) := by
            simp only [cB]; ring
        _ ≤ c0 * (1 + ‖freqPt L k‖) ^ (-(2 * β)) := mul_le_mul_of_nonneg_left h2 hc0.le
        _ ≤ _ := hB0l (freqPt L k)
    · have h1 : contB0_52s (b 0) χ (2 * π / L) k ≤ CB₀ * (1 + ‖freqPt L k‖) ^ (-(2 * β)) :=
        le_of_abs_le (abs_locVar_le_of_decay_52s hb0abs hA hAc (freqPt L k))
      calc _ ≤ _ := h1
        _ ≤ CB * (1 + ‖freqPt L k‖) ^ (-(2 * β)) := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos hk0 (by linarith) (by linarith)) hCB.le
  -- counts and lattice sums
  have H := step2GenHyp_cont_53b HD HV hd HC.e_even HC.e_ne hγle hχC hsC hχ0' hL hK
  have hcounts : ∀ {a : ℝ}, 0 < a → ∀ {hs : ℕ → ℝ}, Tendsto hs atTop (𝓝[>] 0) →
      (∃ C > 0, ∀ᶠ i in atTop, 0 < (KN_52s d L K₀ (cutoff_53b a (hs i))).card ∧
        ((KN_52s d L K₀ (cutoff_53b a (hs i))).card : ℝ) ≤ C * (hs i ^ (-a)) ^ (d : ℝ)) ∧
      ∀ r : ℝ, 0 ≤ r → ∃ c > 0, ∀ᶠ i in atTop, c * (hs i ^ (-a)) ^ (r + d) ≤
        ∑ k ∈ KN_52s d L K₀ (cutoff_53b a (hs i)), ‖freqPt L k‖ ^ r := by
    intro a ha0 hs hhs
    have hNt : Tendsto (fun i => hs i ^ (-a)) atTop atTop :=
      (tendsto_rpow_neg_nhdsGT_zero (by linarith : -a < 0)).comp hhs
    obtain ⟨c, hc, hlow⟩ := diag_lower_rpow_53b H (cutoff_tendsto_53b ha0 hhs)
      ((cutoff_bounds_53b ha0 hhs).mono fun i hi => ⟨hi.1, hi.2.1⟩) 0
    have hlow' : ∀ᶠ i in atTop, c * (hs i ^ (-a)) ^ (d : ℝ) ≤ (KN_52s d L K₀ (cutoff_53b a (hs i))).card := by
      filter_upwards [hlow] with i hi
      rw [hγ0, mul_zero, sub_zero, gramDiag_zero_53b HD hχC hsC hχ0'] at hi
      exact hi
    obtain ⟨C, hC⟩ := hsum_KN_53b (K₀ := K₀) ha0 hhs hL _ (fun _ => Finset.Subset.refl _) 0 le_rfl
    refine ⟨⟨max C 1, lt_of_lt_of_le one_pos (le_max_right _ _), ?_⟩, fun r hr => lattice_lower_57d hd hL hNt _ hc hlow' hr⟩
    filter_upwards [hlow', hC, hNt.eventually_gt_atTop 0] with i h1 h2 h3
    have hp : 0 < (hs i ^ (-a)) ^ (d : ℝ) := rpow_pos_of_pos h3 _
    refine ⟨by exact_mod_cast lt_of_lt_of_le (mul_pos hc hp) h1, ?_⟩
    simp only [rpow_zero, Finset.sum_const, nsmul_eq_mul, mul_one, zero_add] at h2
    exact h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hp.le)
  refine ⟨?_, ?_⟩
  · intro ρ _ p p₀ hD a ha ha1
    have ha0 : 0 < a := (MLEJets.Quad.aIid_pos hdR hβd).trans ha
    have hhs := tendsto_hIid_53e hd
    obtain ⟨hcard, hsum⟩ := hcounts ha0 hhs
    set v : (Fin d → ℤ) → ℝ := fun k => ∫ ω, ‖pathCoeff_52s volume χ Y' (freqPt L k) ω‖ ^ 2 ∂(gaussianField (specMeasure_52s f))
    set S := spectralCov (specMeasure_52s f) 0 * ∫ t, χ t ^ 2 / p t
    have hvloc : ∀ k, v k = locVar f (paperFT fun t => (χ t : ℂ)) (freqPt L k) := fun k =>
      integral_norm_sq_pathCoeff_53e hcf (fun ω => (hfb ω).1) (fun ω => (hfb ω).2) hβ HAB.meas heven hχC hsC hχi hYcont hm hmod k
    have hvpos : 0 < v 0 := by
      rw [hvloc, ← specVar_eq_locVar'_52s hcf (fun ω => (hfb ω).1) (fun ω => (hfb ω).2) (by linarith) HAB.meas hχC hsC (freqPt L) 0]
      exact specVar_pos_52s hcf (fun ω => (hfb ω).1) (fun ω => (hfb ω).2) (by linarith) HAB.meas hχC hsC hχ0' (freqPt L) 0
    have hS : 0 < S := by
      have h1 := integral_quadErrI_sq_eq_57d hD one_pos hYcont hm hmod (freqPt L 0)
      have h2 : 0 ≤ ∫ ω, ‖quadErrI_53e 1 p Y' χ (freqPt L 0) ω‖ ^ 2
        ∂((gaussianField (specMeasure_52s f)).prod (Measure.infinitePi fun _ : ℕ => ρ)) := integral_nonneg fun _ => sq_nonneg _
      rw [h1, Nat.cast_one, inv_one, one_mul] at h2
      have h3 : 0 < ∫ ω, ‖pathCoeff_52s volume χ Y' (freqPt L 0) ω‖ ^ 2 ∂(gaussianField (specMeasure_52s f)) := hvpos
      simp only [S]; linarith
    -- `v_k ≤ S/2` for `|k| ≥ K₁`
    have hfabs : ∀ ω, |f ω| ≤ Cf * (1 + ‖ω‖) ^ (-(2 * β)) := fun ω => by
      rw [abs_of_nonneg (le_trans (by positivity) (hfb ω).1)]; exact (hfb ω).2
    set Cv := Cf * (∫ η : Freq d, (1 + ‖η‖) ^ |2 * β| * ‖paperFT (fun t => (χ t : ℂ)) η‖ ^ 2)
    have hv0 : Tendsto (fun x : ℝ => Cv * (1 + x) ^ (-(2 * β))) atTop (𝓝 0) := by
      have h1 := ((tendsto_rpow_neg_atTop (by linarith : 0 < 2 * β)).comp (tendsto_atTop_add_const_left _ (1 : ℝ) tendsto_id)).const_mul Cv
      rw [mul_zero] at h1; exact h1
    obtain ⟨K₁, hK₁⟩ := eventually_atTop.1 (hv0.eventually (ge_mem_nhds (half_pos hS)))
    have key := quad_d_iid_57d hd hL hβd ha hhs (fun _ => rfl) (fun n : ℕ => KN_52s d L K₀ (cutoff_53b a ((n : ℝ) ^ (-(1 / (d : ℝ))))))
      (fun i k hk => lt_of_lt_of_le hK (hmemK _ k hk)) hcard hCB hcB (fun i k hk => hB0 k (hmemK _ k hk))
      (hsum (2 * β) (by linarith))
      (fun n k => ∫ ω, ‖quadErrI_53e n p Y' χ (freqPt L k) ω‖ ^ 2
        ∂((gaussianField (specMeasure_52s f)).prod (Measure.infinitePi fun _ : ℕ => ρ)))
      (fun n k => integral_nonneg fun _ => sq_nonneg _) (K₁ := K₁) (half_pos hS) ?_
    · refine key.congr' ?_
      filter_upwards [hcard.choose_spec.2, eventually_gt_atTop 0] with n hn hn0
      rw [mean_shift_57d hreg (Measure.infinitePi fun _ : ℕ => ρ) (fun k => quadErrI_53e n p Y' χ (freqPt L k)) _ hX
        (fun k => (memLp_two_iff_integrable_sq_norm (measurable_quadErrI_53e hYcont hm hD.meas hD.cont.measurable n _).aestronglyMeasurable).2
          (integrable_quadErrI_sq_53e hD hn0 hYcont hm hmod _)) (fun k => (quadErrI_centred_57d hD hn0 hYcont hm hmod _).1)]
      have := MLEJets.Quad.shift_eq (KN_52s d L K₀ (cutoff_53b a ((n : ℝ) ^ (-(1 / (d : ℝ)))))) hn.1
        (fun k => ∫ ω, ‖quadErrI_53e n p Y' χ (freqPt L k) ω‖ ^ 2
          ∂((gaussianField (specMeasure_52s f)).prod (Measure.infinitePi fun _ : ℕ => ρ))) (fun _ => 0)
        (fun k => ∫ ω, ‖quadErrI_53e n p Y' χ (freqPt L k) ω‖ ^ 2
          ∂((gaussianField (specMeasure_52s f)).prod (Measure.infinitePi fun _ : ℕ => ρ)))
        (contB0_52s (b 0) χ (2 * π / L)) (fun k _ => sub_zero _)
      simp only [sub_zero] at this
      exact this.symm
    · filter_upwards [eventually_gt_atTop 0] with n hn0 k _ hk
      have hn : (0 : ℝ) < n := by exact_mod_cast hn0
      rw [integral_quadErrI_sq_eq_57d hD hn0 hYcont hm hmod, ← rpow_mul hn.le, show -(1 / (d : ℝ)) * d = -1 by field_simp,
        rpow_neg_one, mul_comm]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hn.le)
      have h1 : v k ≤ S / 2 := by
        rw [hvloc]
        exact (le_of_abs_le (abs_locVar_le_of_decay_52s hfabs hA hAc (freqPt L k))).trans (hK₁ _ hk)
      change S / 2 ≤ S - v k
      linarith
  · intro D hDb hsupp h hh hhpos a ha ha1
    have ha0 : 0 < a := (MLEJets.Quad.aStrat_pos hdR hβd).trans ha
    obtain ⟨hcard, hsum⟩ := hcounts ha0 hh
    obtain ⟨Lc, Mc, h₁, hLc, hh₁, hDII⟩ := designII_cellsF_53i hχ hDb hsupp
    obtain ⟨c, hc, h₂, hh₂, hlowII⟩ := quadleakII_lower_57d HAB.meas hcf hβ (fun ω => (hfb ω).1) heven hχ hχ0 hYcont hm hmod
      hDb hsupp hK
    have hh0 := (tendsto_nhdsWithin_iff.1 hh).1
    -- the estimator's band is `|k| ≤ ⌊N⌋`; restrict the bounds to the indices where it lies in `|k| ≤ N ≤ 1/(2h)`
    have hsmall : ∀ᶠ m in atTop, 2 * h m ^ (1 - a) ≤ 1 := by
      have := ((MLEJets.Quad.tendsto_rpow_nhdsGT_zero (by linarith : (0 : ℝ) < 1 - a)).comp hh).const_mul 2
      rw [mul_zero] at this
      exact this.eventually (ge_mem_nhds (by norm_num))
    have hKeq := KNh_eq_53b (d := d) (K₀ := K₀) ha0 hh hL
    have key := MLEJets.Quad.quad_d_strat (β := β) (d := (d : ℝ)) (a := a) hdR hβd ha ha1 hh (fun _ => rfl)
      (fun m => KNh_53b d L K₀ a (h m)) (fun k => ‖freqPt L k‖)
      (fun i k hk => lt_of_lt_of_le hK (hmemK _ k (Finset.mem_filter.1 hk).1)) (fun i k hk => (Finset.mem_filter.1 hk).2)
      (by obtain ⟨C, hC, hev⟩ := hcard
          exact ⟨C, hC, by filter_upwards [hev, hKeq] with m h1 h2; rw [h2]; exact h1⟩)
      (fun _ => contB0_52s (b 0) χ (2 * π / L))
      ⟨CB, hCB, Eventually.of_forall fun i k hk => by
        have hk' := hmemK _ k (Finset.mem_filter.1 hk).1
        exact ⟨lt_of_lt_of_le (mul_pos hcB (rpow_pos_of_pos (lt_of_lt_of_le hK hk') _)) (hB0 k hk').1, (hB0 k hk').2⟩⟩
      (fun r hr => by
        obtain ⟨c, hc, hev⟩ := hsum r hr
        exact ⟨c, hc, by filter_upwards [hev, hKeq] with m h1 h2; rw [h2]; exact h1⟩)
      (fun m k => ∫ ω, ‖quadErrII_53i (D := D) (hs := h) m Y' χ (freqPt L k) ω‖ ^ 2
        ∂((gaussianField (specMeasure_52s f)).prod (stratLaw_53i D h)))
      ⟨c, hc, by
        filter_upwards [hh0.eventually (gt_mem_nhds hh₂), hsmall] with m h1 h2 k hk
        rw [rpow_natCast]
        have hk1 := (Finset.mem_filter.1 hk).2
        refine hlowII h m (hhpos m) h1 (freqPt L k) (hmemK _ k (Finset.mem_filter.1 hk).1) (hk1.trans ?_)
        rw [le_div_iff₀ (by have := hhpos m; positivity)]
        have : h m ^ (-a) * h m = h m ^ (1 - a) := by
          rw [← rpow_add_one (hhpos m).ne']; ring_nf
        calc h m ^ (-a) * (2 * h m) = 2 * (h m ^ (-a) * h m) := by ring
          _ ≤ 1 := by rw [this]; exact h2⟩
    refine key.congr' ?_
    filter_upwards [hcard.choose_spec.2, hKeq, hh0.eventually (gt_mem_nhds hh₁)] with m hn hKm hm1
    rw [hKm]
    have hDm := hDII (h m) (hhpos m) hm1
    rw [mean_shift_57d hreg (stratLaw_53i D h) (fun k => quadErrII_53i (D := D) (hs := h) m Y' χ (freqPt L k)) _ hX
      (fun k => (memLp_two_iff_integrable_sq_norm (measurable_quadErrII_53i hYcont hm hχc.measurable m _).aestronglyMeasurable).2
        (integrable_quadErrII_sq_53i m hDm.bdd hχc hχ.compact hYcont hm hmod _))
      (fun k => (quadErrII_centred_57d m hDm hYcont hm hmod _).1)]
    have := MLEJets.Quad.shift_eq (KN_52s d L K₀ (cutoff_53b a (h m))) hn.1
      (fun k => ∫ ω, ‖quadErrII_53i (D := D) (hs := h) m Y' χ (freqPt L k) ω‖ ^ 2
        ∂((gaussianField (specMeasure_52s f)).prod (stratLaw_53i D h))) (fun _ => 0)
      (fun k => ∫ ω, ‖quadErrII_53i (D := D) (hs := h) m Y' χ (freqPt L k) ω‖ ^ 2
        ∂((gaussianField (specMeasure_52s f)).prod (stratLaw_53i D h)))
      (contB0_52s (b 0) χ (2 * π / L)) (fun k _ => sub_zero _)
    simp only [sub_zero] at this
    exact this.symm

end MLEJets.QuadR57d
