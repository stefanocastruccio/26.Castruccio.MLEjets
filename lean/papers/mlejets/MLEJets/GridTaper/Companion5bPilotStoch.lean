import MLEJets.GridTaper.Companion5bPilotVar
import MLEJets.GridTaper.CompanionLogShellJ
/-!
# Companion Theorem 5(b): the ratio pilot, stochastic part

(companion paper: `supplement_aos_flat.tex`, Section `app:gridbeta`, Lemma `gridpilot`, stochastic part:
"the summands are log-periodogram ordinates at frequencies in `𝓡''_M ∪ 2𝓡''_M`, whose covariances are controlled by
Arcones' inequality and Lemma `loc`; hence the centred pilot is `O_P(M^{-d/2})`".)

* `ae_coefVal_ne_zero`: `X^h_k ≠ 0` almost surely when `|Π_kk| < v_k` (the null set `{X_k = 0}`).
* `ratioSet_two_smul_not_mem`, `ratioSet_disjoint`: `𝓡''_M` and `2𝓡''_M` are disjoint (`|2k| > M/2 ≥ |k'|`).
* `ratioSet_card_lower`: `#𝓡''_M ≥ cM^d` for `M` large (the library's dyadic-shell bound `shell_lower`, `w ≡ 1`).
* `sum_ratio_eq`: `∑_{k∈𝓡} (F_{2k} - F_k) = ∑_{k∈𝓡∪2𝓡} c_k F_k`, `c = ±1`.
* `ratioPilot_ae_eq`: almost surely, the pilot is `κ ∑_{k∈𝓡}(log|X_{2k}|² - log|X_k|²)`, `κ = -(2 log 2 #𝓡)⁻¹`.
* **`GM.ratioPilot_var_le`**: `Var(β̃) ≤ C/#𝓡''_M` for all large `N` (`logPgram_var_le` on `𝓡 ∪ 2𝓡`).
-/

open MeasureTheory ProbabilityTheory Filter GaussianLean Metric Finset Matrix
open scoped Real Topology

noncomputable section

namespace Microergodic.C5b

variable {d J : ℕ}

/-! ### The null set `{X_k = 0}` -/

/-- `X_k ≠ 0` almost surely when `‖Π_kk‖ < v_k`. -/
theorem ae_coefVal_ne_zero {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef) (w : Fin n → ℂ)
    (h : ‖coefPCov S w w‖ < (coefCov S w w).re) :
    ∀ᵐ y ∂(multivariateGaussian 0 S), coefVal w (y : EuclideanSpace ℝ (Fin n)).ofLp ≠ 0 := by
  have H := gaussPair_coefPairLaw S w w
  have hre : 0 < ∫ z, (z.1.re) ^ 2 ∂(coefPairLaw S w w) := by
    have := H.lower_re_sq 1
    rw [pairLaw_v1 hS, pairLaw_P11 hS] at this
    simp only [norm_one, one_pow, one_mul] at this
    linarith
  have h1 := H.ae_fst_ne_zero hre
  rw [coefPairLaw] at h1
  have hmeas : MeasurableSet {z : ℂ × ℂ | z.1 ≠ 0} :=
    (measurableSet_singleton (0 : ℂ)).compl.preimage measurable_fst
  have h2 := (ae_map_iff (continuous_coefPair w w).aemeasurable (p := fun z : ℂ × ℂ => z.1 ≠ 0) hmeas).1 h1
  simpa [coefPair] using h2

/-! ### The index sets -/

variable {D : GridDesign d J}

lemma norm_freqPt_two_smul (L : ℝ) (m : Fin d → ℤ) : ‖freqPt L (2 • m)‖ = 2 * ‖freqPt L m‖ := by
  rw [freqPt_two_smul, norm_smul]; norm_num

lemma mem_ratioSet {hL : 0 < D.L} {η : ℝ} {N : ℕ} {m : Fin d → ℤ} :
    m ∈ ratioSet D η N ↔ lexPos m ∧ 0 ≤ ‖freqPt D.L m‖ ∧ ‖freqPt D.L m‖ ≤ (Mpil D η N : ℝ) / 2 ∧
      (Mpil D η N : ℝ) / 4 < ‖freqPt D.L m‖ := by
  rw [ratioSet, Finset.mem_filter, mem_freqSet hL]; tauto

/-- `2k ∉ 𝓡''_M` for `k ∈ 𝓡''_M`. -/
lemma ratioSet_two_smul_not_mem (hL : 0 < D.L) {η : ℝ} {N : ℕ} {m : Fin d → ℤ} (hm : m ∈ ratioSet D η N) :
    2 • m ∉ ratioSet D η N := by
  intro h2
  rw [mem_ratioSet (hL := hL)] at hm h2
  rw [norm_freqPt_two_smul] at h2
  linarith [hm.2.2.2, h2.2.2.1]

lemma ratioSet_disjoint (hL : 0 < D.L) (η : ℝ) (N : ℕ) :
    Disjoint (ratioSet D η N) ((ratioSet D η N).image (fun m => 2 • m)) := by
  rw [Finset.disjoint_right]
  intro k hk hk'
  obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hk
  exact ratioSet_two_smul_not_mem hL hm hk'

lemma two_smul_injective : Function.Injective (fun m : Fin d → ℤ => 2 • m) := by
  intro a b h
  funext i
  have := congr_fun h i
  simp only [Pi.smul_apply, nsmul_eq_mul, Nat.cast_ofNat] at this
  omega

/-- `∑_{k∈𝓡}(F_{2k} - F_k) = ∑_{k∈𝓡∪2𝓡} c_k F_k` with `c = -1` on `𝓡`, `+1` on `2𝓡`. -/
lemma sum_ratio_eq (hL : 0 < D.L) (η : ℝ) (N : ℕ) (F : (Fin d → ℤ) → ℝ) :
    ∑ m ∈ ratioSet D η N, (F (2 • m) - F m) =
      ∑ k ∈ ratioSet D η N ∪ (ratioSet D η N).image (fun m => 2 • m),
        (if k ∈ ratioSet D η N then (-1 : ℝ) else 1) * F k := by
  classical
  rw [Finset.sum_union (ratioSet_disjoint hL η N), Finset.sum_image (fun a _ b _ h => two_smul_injective h),
    Finset.sum_sub_distrib, sub_eq_neg_add, ← Finset.sum_neg_distrib]
  congr 1
  · exact Finset.sum_congr rfl fun m hm => by simp [hm]
  · exact Finset.sum_congr rfl fun m hm => by simp only [ratioSet_two_smul_not_mem hL hm, ite_false, one_mul]

/-- `∑ c_k² = 2#𝓡`. -/
lemma sum_ratio_coef_sq (hL : 0 < D.L) (η : ℝ) (N : ℕ) :
    ∑ k ∈ ratioSet D η N ∪ (ratioSet D η N).image (fun m => 2 • m),
      (if k ∈ ratioSet D η N then (-1 : ℝ) else 1) ^ 2 = 2 * (ratioSet D η N).card := by
  classical
  rw [Finset.sum_union (ratioSet_disjoint hL η N)]
  have h1 : ∀ k ∈ ratioSet D η N, (if k ∈ ratioSet D η N then (-1 : ℝ) else 1) ^ 2 = 1 := fun k hk => by simp [hk]
  have h2 : ∀ k ∈ (ratioSet D η N).image (fun m => 2 • m),
      (if k ∈ ratioSet D η N then (-1 : ℝ) else 1) ^ 2 = 1 := fun k _ => by split_ifs <;> norm_num
  rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_const, Finset.sum_const,
    Finset.card_image_of_injective _ two_smul_injective]
  simp; ring

/-- **Lower bound on `#𝓡''_M`**: `#𝓡''_M ≥ cM^d` for `M` large. -/
theorem ratioSet_card_lower (hd : 0 < d) (hL : 0 < D.L) (η : ℝ) :
    ∃ c > 0, ∃ M₀ : ℝ, ∀ N, M₀ ≤ (Mpil D η N : ℝ) → c * (Mpil D η N : ℝ) ^ d ≤ (ratioSet D η N).card := by
  classical
  have hd' : Nontrivial (Freq d) := nontrivial_freq hd
  obtain ⟨y₀, hy₀⟩ : ∃ y₀ : Freq d, y₀ ∈ sphere (0 : Freq d) 1 := by
    obtain ⟨v, hv⟩ := exists_ne (0 : Freq d)
    exact ⟨_, normalize_mem_sphere hv⟩
  obtain ⟨c, hc, r₀, hr₀, hlow⟩ := shell_lower (L := D.L) (K₀ := 1) hd hL one_pos (w := fun _ => 1)
    continuousOn_const (fun _ _ => zero_le_one) (fun _ => rfl) hy₀ one_pos
  refine ⟨c * 4⁻¹ ^ d, by positivity, 2 * r₀, fun N hN => ?_⟩
  set Mr : ℝ := (Mpil D η N : ℝ)
  set r := Mr / 2
  have hr : r₀ ≤ r := by simp only [r]; linarith
  have hrpos : 0 < r := lt_of_lt_of_le hr₀ hr
  have hMr : 0 < Mr := by simp only [r] at hrpos; linarith
  set Sh := (GaussianLean.freqSet d D.L 1 r).filter
      (fun k => r / 2 < ‖freqPt D.L k‖ ∧ ‖freqPt D.L k‖ < r)
  have hsub : Sh ⊆ ratioSet D η N := by
    intro k hk
    rw [Finset.mem_filter, GaussianLean.mem_freqSet hL] at hk
    rw [mem_ratioSet (hL := hL)]
    refine ⟨hk.1.1, norm_nonneg _, hk.2.2.le, ?_⟩
    have : r / 2 = Mr / 4 := by simp only [r]; ring
    linarith [hk.2.1]
  have hterm : ∀ k ∈ Sh, ‖freqPt D.L k‖ ^ (-(d : ℝ)) * (fun _ => (1 : ℝ)) (‖freqPt D.L k‖⁻¹ • freqPt D.L k) ≤
      (r / 2) ^ (-(d : ℝ)) := by
    intro k hk
    rw [Finset.mem_filter] at hk
    simp only [mul_one]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) hk.2.1.le (by simp)
  have h1 := (hlow r hr).trans (Finset.sum_le_sum hterm)
  rw [Finset.sum_const, nsmul_eq_mul] at h1
  have h2 : (Sh.card : ℝ) ≤ (ratioSet D η N).card := by exact_mod_cast Finset.card_le_card hsub
  have h3 : (r / 2) ^ (-(d : ℝ)) = ((Mr / 4) ^ d)⁻¹ := by
    rw [Real.rpow_neg (by positivity), Real.rpow_natCast]; congr 2; simp only [r]; ring
  rw [h3, ← div_eq_mul_inv, le_div_iff₀ (by positivity)] at h1
  calc c * 4⁻¹ ^ d * Mr ^ d = c * (Mr / 4) ^ d := by rw [div_eq_mul_inv, mul_pow]; ring
    _ ≤ Sh.card := h1
    _ ≤ _ := h2

/-! ### The pilot as a log-periodogram sum, and its variance -/

/-- Off the null set `{X_k = 0, k ∈ 𝓡∪2𝓡}`, the pilot is `κ∑_{k∈𝓡∪2𝓡} c_k log|X_k|²`. -/
lemma ratioPilot_eq_of_ne (hL : 0 < D.L) (η : ℝ) (N : ℕ) (y : EuclideanSpace ℝ (Fin (D.n N)))
    (hy : ∀ k ∈ ratioSet D η N ∪ (ratioSet D η N).image (fun m => 2 • m), coefVal (D.w N k) y.ofLp ≠ 0) :
    ratioPilot D η N y.ofLp = -(2 * Real.log 2)⁻¹ * ((ratioSet D η N).card : ℝ)⁻¹ *
      ∑ k ∈ ratioSet D η N ∪ (ratioSet D η N).image (fun m => 2 • m),
        (if k ∈ ratioSet D η N then (-1 : ℝ) else 1) * logNormSqCoef (D.w N k) y := by
  rw [← sum_ratio_eq hL η N (fun k => logNormSqCoef (D.w N k) y), ratioPilot]
  congr 1
  refine Finset.sum_congr rfl fun m hm => ?_
  have h1 := hy (2 • m) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hm))
  have h2 := hy m (Finset.mem_union_left _ hm)
  have h1' : Complex.normSq (coefVal (D.w N (2 • m)) y.ofLp) ≠ 0 := (Complex.normSq_pos.2 h1).ne'
  have h2' : Complex.normSq (coefVal (D.w N m) y.ofLp) ≠ 0 := (Complex.normSq_pos.2 h2).ne'
  rw [Real.log_div h1' h2']
  rfl

variable {f : Freq d → ℝ} {μ : Fin (J + 1) → ℝ} {e : Fin (J + 1) → Freq d → ℝ} {β : ℝ}
  {γ : Fin (J + 1) → ℝ} {γR : ℝ}

/-- **Variance of the ratio pilot**: there are `C, R₀, h₀` such that `Var(β̃) ≤ C/#𝓡''_M` whenever
`K₀ ≤ M/4`, `M ≤ cπ/h`, `h ≤ h₀` and `R₀ ≤ M/4`. -/
theorem GM.ratioPilot_var_le (M : GridModelPaper D f μ e β γ γR) (η : ℝ) :
    ∃ C R₀ h₀ : ℝ, 0 ≤ C ∧ 0 < h₀ ∧ ∀ N, D.K₀ ≤ (Mpil D η N : ℝ) / 4 → (Mpil D η N : ℝ) ≤ D.c * π / D.h N →
      D.h N ≤ h₀ → R₀ ≤ (Mpil D η N : ℝ) / 4 →
      Var[fun y => ratioPilot D η N (y : EuclideanSpace ℝ (Fin (D.n N))).ofLp; multivariateGaussian 0 (D.S f N)] ≤
        C / (ratioSet D η N).card := by
  classical
  have hL : 0 < D.L := M.design.L_pos
  obtain ⟨C, hC0, hC⟩ := GM.logPgram_var_le M
  obtain ⟨R₀, h₀, hh₀, hsmall⟩ := GM.pcov_diag_small M (ε := 1 / 2) (by norm_num)
  refine ⟨C * 2 / (2 * Real.log 2) ^ 2, R₀, h₀, by positivity, hh₀, fun N hK hMc hh hR => ?_⟩
  set R := ratioSet D η N
  set T := R ∪ R.image (fun m => 2 • m)
  have hT : T ⊆ D.K N := by
    intro k hk
    rcases Finset.mem_union.1 hk with hk | hk
    · exact (ratioSet_subset hL hK hMc hk).1
    · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hk
      exact (ratioSet_subset hL hK hMc hm).2
  have hfar : ∀ k ∈ T, R₀ ≤ ‖freqPt D.L k‖ := by
    intro k hk
    rcases Finset.mem_union.1 hk with hk | hk
    · have := ((mem_ratioSet (hL := hL)).1 hk).2.2.2; linarith
    · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hk
      have := ((mem_ratioSet (hL := hL)).1 hm).2.2.2
      rw [norm_freqPt_two_smul]; linarith [norm_nonneg (freqPt D.L m)]
  have hnd : ∀ k ∈ T, ‖coefPCov (D.S f N) (D.w N k) (D.w N k)‖ ≤ coefVar (D.S f N) (D.w N) k / 2 := by
    intro k hk
    have := hsmall N hh k (hT hk) (hfar k hk)
    linarith
  have hne : ∀ᵐ y ∂(multivariateGaussian 0 (D.S f N)), ∀ k ∈ T,
      coefVal (D.w N k) (y : EuclideanSpace ℝ (Fin (D.n N))).ofLp ≠ 0 := by
    refine (Filter.eventually_all_finset T).2 fun k hk => ?_
    have hv := M.positivity.var_pos N k (hT hk)
    exact ae_coefVal_ne_zero (GM.S_posSemidef M N) (D.w N k) (by
      have := hnd k hk; unfold coefVar at this hv; linarith)
  set κ := -(2 * Real.log 2)⁻¹ * ((R.card : ℝ))⁻¹
  set c : (Fin d → ℤ) → ℝ := fun k => if k ∈ R then (-1 : ℝ) else 1
  have hae : (fun y : EuclideanSpace ℝ (Fin (D.n N)) => ratioPilot D η N y.ofLp) =ᵐ[multivariateGaussian 0 (D.S f N)]
      fun y => κ * ∑ k ∈ T, c k * logNormSqCoef (D.w N k) y := by
    filter_upwards [hne] with y hy
    exact ratioPilot_eq_of_ne hL η N y hy
  rw [variance_congr hae, variance_const_mul]
  have hV := hC N T hT hnd c
  have hsq : ∑ k ∈ T, c k ^ 2 = 2 * R.card := sum_ratio_coef_sq hL η N
  rw [hsq] at hV
  have hκ2 : 0 ≤ κ ^ 2 := sq_nonneg _
  calc κ ^ 2 * Var[fun y => ∑ k ∈ T, c k * logNormSqCoef (D.w N k) y; multivariateGaussian 0 (D.S f N)]
      ≤ κ ^ 2 * (C * (2 * R.card)) := mul_le_mul_of_nonneg_left hV hκ2
    _ = C * 2 / (2 * Real.log 2) ^ 2 / R.card := by
        by_cases h0 : (R.card : ℝ) = 0
        · simp only [κ, h0, _root_.inv_zero, mul_zero, div_zero, zero_pow two_ne_zero]
        · simp only [κ]; field_simp

end Microergodic.C5b
