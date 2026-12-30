import MLEJets.Bridge.P2NoisyEig
import MLEJets.NlNoiseBoundary
import MLEJets.LowerHilbert
import GaussianLean.Lattice.LogGrowthIntegrals

/-!
# the rates of `prop:nlnoise` on the family's noisy model (review C, defects N1, N2, N3)

Paper: supp/part2.tex l.100–105 (`prop:nlnoise`): for every set of `n` locations in `D`,
`I_{n,εε} = n/(2σ⁴){1 + O(N_n^d/n)}`, `|I_{n,aε}| ≤ C∫_{|ω|≤N_n}(1+|ω|)^{-γ_a}`, and, if
`I_{n,aa} ≥ c∫_{|ω|≤N_n}(1+|ω|)^{-2γ_a}`, the correlation `I_{n,aε}/(I_{n,aa}I_{n,εε})^{1/2}` is `O{(N_n^d/n)^{1/2}}`
(`γ_a < d/2`) and `O[{N_n^d/(n log N_n)}^{1/2}]` (`γ_a = d/2`). With unknown smoothness,
`∫|s_β|dμ^ε ≤ CN_n^d log N_n` gives the same with an extra factor `log N_n`.

For a `P1ScoreFamily` `P` (applied to the paper's family through an extension in `PropNl_53x.lean`), locations in a
bounded `D`, `Kₙ → ∞`, `N_n = Kₙ^{1/s}` (`s = 2β`):

* **`rawInfo_ee_rate_53x`** (N1): `|I_{n,εε}/(Kₙ/(2σ⁴)) − 1| ≤ C N_n^d/Kₙ` eventually;
* **`rawInfo_cross_int_53x`** (N2, (b)): `|I_{n,jε}| ≤ C∫_{|ω|≤N_n}(1+|ω|)^{-γ_j}` (the integral explicit);
* **`rawInfo_corr_sq_rate_53x`** (N2, `γ_j ≤ d/2`, in particular `γ_j < d/2`): if `I_{n,jj} ≥ cJ^ε_{n,j}`, the squared
  correlation is at most `C N_n^d/Kₙ`;
* **`rawInfo_corr_sq_rate_half_53x`** (N2, `γ_j = d/2`): if `I_{n,jj} ≥ cJ^ε_{n,j}`, the squared correlation is at most
  `C N_n^d/(Kₙ log N_n)`; from `int_ball_wpow_half_le_53x` (`∫_{|ω|≤N}(1+|ω|)^{-d/2} ≤ C N^{d/2}`, `N ≥ 1`),
  `log_le_int_ball_wpow_53x` (`∫_{|ω|≤N}(1+|ω|)^{-d} ≥ c log N`) and `P2_nlnoise_rate_eq`;
* **`P2_nlnoise_beta_53x`** (N3, conditional, as in the paper): in the generic model of `P2_prop_nlnoise`, a coordinate
  `b` (the smoothness) whose split bound is `∫|s_b|dμ^ε ≤ C N_n^d log N_n` and whose information is at least `cN_n^d`
  has correlation with the noise variance at most `K{N_n^d/n}^{1/2}·log N_n`: the `γ = 0` rate with an extra `log N_n`.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Matrix Set Metric GaussianLean GaussianLean.Skeleton Module
open scoped ENNReal

/-! ### Two integrals of the weight -/

/-- **`∫_{|ω|≤N}(1+|ω|)^{-d/2} ≤ C N^{d/2}`** for `N ≥ 1` (`d ≥ 1`). -/
theorem int_ball_wpow_half_le_53x {d : ℕ} (hd : 1 ≤ d) : ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ N : ℝ, 1 ≤ N →
    ∫ ω in closedBall (0 : EuclideanSpace ℝ (Fin d)) N, (1 + ‖ω‖) ^ (-((d : ℝ) / 2)) ≤ C₁ * N ^ ((d : ℝ) / 2) := by
  set vB := volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1)
  have hvB : 0 ≤ vB := measureReal_nonneg
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hV := MLEJets.Part1Lower.Vd_nonneg d
  refine ⟨vB + MLEJets.Part1Lower.Vd d * 2 ^ d / ((d : ℝ) / 2), by positivity, fun N hN => ?_⟩
  have hcont : Continuous fun ω : EuclideanSpace ℝ (Fin d) => (1 + ‖ω‖) ^ (-((d : ℝ) / 2)) :=
    (continuous_const.add continuous_norm).rpow_const fun ω => Or.inl (by positivity : (0 : ℝ) < 1 + ‖ω‖).ne'
  have hint : ∀ A : Set (EuclideanSpace ℝ (Fin d)), A ⊆ closedBall 0 N →
      IntegrableOn (fun ω : EuclideanSpace ℝ (Fin d) => (1 + ‖ω‖) ^ (-((d : ℝ) / 2))) A :=
    fun A hA => (hcont.continuousOn.integrableOn_compact (isCompact_closedBall _ N)).mono_set hA
  have hsplit : closedBall (0 : EuclideanSpace ℝ (Fin d)) N = ball 0 1 ∪ GaussianLean.closedAnnulus 1 N := by
    ext ω
    simp only [mem_closedBall, mem_ball, dist_zero_right, mem_union, GaussianLean.closedAnnulus, mem_ofPred_eq]
    constructor
    · intro h
      by_cases h1 : ‖ω‖ < 1
      · exact Or.inl h1
      · exact Or.inr ⟨not_lt.1 h1, h⟩
    · rintro (h | ⟨-, h⟩) <;> linarith
  have hdisj : Disjoint (ball (0 : EuclideanSpace ℝ (Fin d)) 1) (GaussianLean.closedAnnulus 1 N) := by
    rw [Set.disjoint_left]
    intro ω h1 h2
    simp only [mem_ball, dist_zero_right] at h1
    exact absurd h2.1 (not_le.2 h1)
  have hmeasA : MeasurableSet (GaussianLean.closedAnnulus 1 N : Set (EuclideanSpace ℝ (Fin d))) := by
    have : (GaussianLean.closedAnnulus 1 N : Set (EuclideanSpace ℝ (Fin d))) =
        (fun ω : EuclideanSpace ℝ (Fin d) => ‖ω‖) ⁻¹' Icc 1 N := by
      ext ω; simp [GaussianLean.closedAnnulus]
    rw [this]
    exact measurable_norm measurableSet_Icc
  rw [hsplit, setIntegral_union hdisj hmeasA (hint _ (hsplit ▸ subset_union_left))
    (hint _ (hsplit ▸ subset_union_right))]
  have h1 : ∫ ω in ball (0 : EuclideanSpace ℝ (Fin d)) 1, (1 + ‖ω‖) ^ (-((d : ℝ) / 2)) ≤ 1 * vB := by
    refine le_trans (le_abs_self _) ?_
    rw [← Real.norm_eq_abs]
    refine norm_setIntegral_le_of_norm_le_const measure_ball_lt_top fun ω _ => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg ω]) (by linarith)
  have h2 := MLEJets.Part1Lower.integral_wpow_annulus_le_pow (d := d) (by omega) (p := (d : ℝ) / 2)
    (by positivity) (by linarith) hN
  rw [show (d : ℝ) - d / 2 = d / 2 by ring] at h2
  have hNp : 1 ≤ N ^ ((d : ℝ) / 2) := Real.one_le_rpow hN (by positivity)
  calc _ ≤ 1 * vB + MLEJets.Part1Lower.Vd d * 2 ^ d * N ^ ((d : ℝ) / 2) / ((d : ℝ) / 2) := add_le_add h1 h2
    _ ≤ vB * N ^ ((d : ℝ) / 2) + MLEJets.Part1Lower.Vd d * 2 ^ d * N ^ ((d : ℝ) / 2) / ((d : ℝ) / 2) := by
        have : 1 * vB ≤ vB * N ^ ((d : ℝ) / 2) := by rw [one_mul]; exact le_mul_of_one_le_right hvB hNp
        linarith
    _ = _ := by ring

/-- **`∫_{|ω|≤N}(1+|ω|)^{-d} ≥ c log N`** for `N ≥ 1` (`d ≥ 1`). -/
theorem log_le_int_ball_wpow_53x {d : ℕ} (hd : 1 ≤ d) : ∃ c₂ : ℝ, 0 < c₂ ∧ ∀ N : ℝ, 1 ≤ N →
    c₂ * Real.log N ≤ ∫ ω in closedBall (0 : EuclideanSpace ℝ (Fin d)) N, (1 + ‖ω‖) ^ (-(d : ℝ)) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  have hfin : (finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) = d := by rw [finrank_euclideanSpace_fin]
  have hvB : 0 < volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  refine ⟨d * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1) / 2 ^ d, by positivity, fun N hN => ?_⟩
  have h := GaussianLean.log_le_integral_annulus_wpow (E := EuclideanSpace ℝ (Fin d)) volume hN
  rw [hfin, finrank_euclideanSpace_fin] at h
  refine h.trans ?_
  have hcont : Continuous fun ω : EuclideanSpace ℝ (Fin d) => (1 + ‖ω‖) ^ (-(d : ℝ)) :=
    (continuous_const.add continuous_norm).rpow_const fun ω => Or.inl (by positivity : (0 : ℝ) < 1 + ‖ω‖).ne'
  refine setIntegral_mono_set (hcont.continuousOn.integrableOn_compact (isCompact_closedBall _ N))
    (Eventually.of_forall fun ω => by positivity) (Eventually.of_forall fun ω hω => ?_)
  exact mem_closedBall_zero_iff.2 (le_of_lt hω.2)

namespace P1ScoreFamily

variable {q r d : ℕ} (P : P1ScoreFamily q (P2Vec r) d) (K : ℕ → ℕ)
  (x : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (σ0sq : ℝ) (hσ : 0 < σ0sq)

local notation "E" => EuclideanSpace ℝ (Fin d)

lemma noisyNlMassHyp_Nd_53x {D : Set E} (hD : Bornology.IsBounded D) (hxD : ∀ n j, x n j ∈ D) (n : ℕ) :
    (P.noisyNlMassHyp K x (fun _ _ => 1) (fun _ _ => one_pos) σ0sq hσ hD hxD).Nd n =
      (((K n : ℕ) : ℝ) ^ P.s⁻¹) ^ d := by
  simp only [P2CovData.P2NlMassHyp.Nd, noisyNlMassHyp, finrank_euclideanSpace_fin]
  rw [show (2 * (P.s / 2))⁻¹ = P.s⁻¹ by ring]
  rfl

include hσ in
/-- **`prop:nlnoise`, rate of the noise information (N1)**: `|I_{n,εε}/(Kₙ/(2σ⁴)) − 1| ≤ C N_n^d/Kₙ` eventually,
`N_n = Kₙ^{1/s}`; every design in a bounded set, `Kₙ → ∞`. -/
theorem rawInfo_ee_rate_53x [Nontrivial E] {D : Set E} (hD : Bornology.IsBounded D) (hxD : ∀ n j, x n j ∈ D)
    (hK : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
      |P.rawInfo K x σ0sq n (Fin.last q) (Fin.last q) / (((K n : ℕ) : ℝ) / (2 * σ0sq ^ 2)) - 1| ≤
        C * ((((K n : ℕ) : ℝ) ^ P.s⁻¹) ^ d / ((K n : ℕ) : ℝ)) := by
  have hK1 : ∀ᶠ n in atTop, 1 ≤ K n :=
    (hK.eventually_ge_atTop 1).mono fun n hn => by exact_mod_cast hn
  set H := P.noisyNlMassHyp K x (fun _ _ => 1) (fun _ _ => one_pos) σ0sq hσ hD hxD
  obtain ⟨Cc, hCc, hN⟩ := P2CovData.nlMass_of_hyp H hK1
  obtain ⟨h1, -, -, -⟩ := (P.noisyCov K x (fun _ _ => 1) (fun _ _ => one_pos) σ0sq hσ).nlnoise
    (P2Atoms.triv (q + 1) r K) hN (hK1.mono fun n hn => hn) H.menv1_nonneg
  refine ⟨2 * Cc, by positivity, h1.mono fun n hn => ?_⟩
  rw [P.noisy_info_eq K x σ0sq hσ _ (fun _ _ => one_pos) (P2Atoms.triv (q + 1) r K) n,
    P.noisyNlMassHyp_Nd_53x K x σ0sq hσ hD hxD n] at hn
  exact hn

/-- `menv1` of the family's `lem:nlmass` input is the integral `∫_{|ω|≤N_n}(1+|ω|)^{-γ_j}`. -/
lemma noisyNlMassHyp_menv1_53x {D : Set E} (hD : Bornology.IsBounded D) (hxD : ∀ n j, x n j ∈ D) (n : ℕ)
    (j : Fin q) :
    (P.noisyNlMassHyp K x (fun _ _ => 1) (fun _ _ => one_pos) σ0sq hσ hD hxD).menv1 n (Fin.castSucc j) =
      ∫ ω in closedBall (0 : E) (((K n : ℕ) : ℝ) ^ P.s⁻¹), (1 + ‖ω‖) ^ (-P.γ j) := by
  have hcont : Continuous fun ω : E => (1 + ‖ω‖) ^ (-P.γ j) :=
    (continuous_const.add continuous_norm).rpow_const fun ω => Or.inl (by positivity : (0 : ℝ) < 1 + ‖ω‖).ne'
  have hint := hcont.continuousOn.integrableOn_compact (μ := volume)
    (isCompact_closedBall (0 : E) (((K n : ℕ) : ℝ) ^ P.s⁻¹))
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun ω => by positivity) hint.aestronglyMeasurable]
  simp only [P2CovData.P2NlMassHyp.menv1, noisyNlMassHyp, noisyγ, Fin.castSucc_ne_last, dite_false,
    Fin.castPred_castSucc]
  rw [show (2 * (P.s / 2))⁻¹ = P.s⁻¹ by ring]
  rfl

include hσ in
/-- **`prop:nlnoise`(b) with the integral explicit**: `|I_{n,jε}| ≤ C∫_{|ω|≤N_n}(1+|ω|)^{-γ_j}` eventually, every
jet coordinate, every design in a bounded set, `Kₙ → ∞`. -/
theorem rawInfo_cross_int_53x [Nontrivial E] {D : Set E} (hD : Bornology.IsBounded D) (hxD : ∀ n j, x n j ∈ D)
    (hK : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j : Fin q, ∀ᶠ n in atTop,
      |P.rawInfo K x σ0sq n (Fin.castSucc j) (Fin.last q)| ≤
        C * ∫ ω in closedBall (0 : E) (((K n : ℕ) : ℝ) ^ P.s⁻¹), (1 + ‖ω‖) ^ (-P.γ j) := by
  obtain ⟨Cc, hCc, -, hcr⟩ := P.noisy_nlnoise K x (fun _ _ => 1) (fun _ _ => one_pos) σ0sq hσ
    (P2Atoms.triv (q + 1) r K) hD hxD hK
  refine ⟨Cc / (2 * σ0sq), by positivity, fun j => (hcr j).mono fun n hn => ?_⟩
  rw [P.noisy_info_eq K x σ0sq hσ _ (fun _ _ => one_pos) (P2Atoms.triv (q + 1) r K) n,
    P.noisyNlMassHyp_menv1_53x K x σ0sq hσ hD hxD n j] at hn
  exact hn

include hσ in
/-- `I_{n,εε} ≥ Kₙ/(4σ⁴)` eventually. -/
lemma rawInfo_ee_lower_53x [Nontrivial E] {D : Set E} (hD : Bornology.IsBounded D) (hxD : ∀ n j, x n j ∈ D)
    (hK : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop) :
    ∀ᶠ n in atTop, ((K n : ℕ) : ℝ) / (2 * σ0sq ^ 2) / 2 ≤ P.rawInfo K x σ0sq n (Fin.last q) (Fin.last q) := by
  have hee := P.rawInfo_ee_tendsto K x σ0sq hσ hD hxD hK
  filter_upwards [hee.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)), hK.eventually_gt_atTop 0]
    with n hn hKn
  have hν : 0 < ((K n : ℕ) : ℝ) / (2 * σ0sq ^ 2) := by positivity
  rw [lt_div_iff₀ hν] at hn
  linarith

include hσ in
/-- **`prop:nlnoise`(c), the rate `O{(N_n^d/n)^{1/2}}`** (`γ_j ≤ d/2`; the paper's rate for `γ_j < d/2`): if
`I_{n,jj} ≥ cJ^ε_{n,j}` eventually, then `I_{n,jε}²/(I_{n,jj}I_{n,εε}) ≤ C N_n^d/Kₙ` eventually. -/
theorem rawInfo_corr_sq_rate_53x (hd : 1 ≤ d) {D : Set E} (hD : Bornology.IsBounded D) (hxD : ∀ n j, x n j ∈ D)
    (hK : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop) (j : Fin q) (hγj : 2 * P.γ j ≤ d)
    (hinfo : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, c * P.Jε K n j ≤ P.rawInfo K x σ0sq n (Fin.castSucc j) (Fin.castSucc j)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
      P.rawInfo K x σ0sq n (Fin.castSucc j) (Fin.last q) ^ 2 /
        (P.rawInfo K x σ0sq n (Fin.castSucc j) (Fin.castSucc j) * P.rawInfo K x σ0sq n (Fin.last q) (Fin.last q)) ≤
      C * ((((K n : ℕ) : ℝ) ^ P.s⁻¹) ^ d / ((K n : ℕ) : ℝ)) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  obtain ⟨c0, hc0, hlo⟩ := hinfo
  obtain ⟨Cx, hCx, hcr⟩ := P.rawInfo_cross_le K x σ0sq hσ hD hxD hK
  have hb := P.rawInfo_ee_lower_53x K x σ0sq hσ hD hxD hK
  have hJpos : ∀ᶠ n in atTop, 0 < P.Jε K n j := (P.Jε_tendsto K hK j hγj).eventually_gt_atTop 0
  set H := P.noisyNlMassHyp K x (fun _ _ => 1) (fun _ _ => one_pos) σ0sq hσ hD hxD
  set vB := (volume (ball (0 : E) 1)).toReal
  have hvB : 0 ≤ vB := ENNReal.toReal_nonneg
  have hV : ∀ n, volume.real (closedBall (0 : E) (((K n : ℕ) : ℝ) ^ P.s⁻¹)) = H.Nd n * vB := fun n => by
    rw [measureReal_def, Measure.addHaar_closedBall volume 0 (by positivity), ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity)]
    simp only [H, P2CovData.P2NlMassHyp.Nd, noisyNlMassHyp]
    rw [show (2 * (P.s / 2))⁻¹ = P.s⁻¹ by ring]
    rfl
  refine ⟨2 * Cx / c0 * (2 * σ0sq ^ 2) * vB, by positivity, ?_⟩
  filter_upwards [hcr j, hlo, hb, hJpos, hK.eventually_gt_atTop 0] with n hc hl hb' hJn hKn
  rw [hV] at hc
  have hν : 0 < ((K n : ℕ) : ℝ) / (2 * σ0sq ^ 2) / 2 := by positivity
  have hNd0 : 0 ≤ H.Nd n := by simp only [H, P2CovData.P2NlMassHyp.Nd]; positivity
  rw [← P.noisyNlMassHyp_Nd_53x K x σ0sq hσ hD hxD n]
  calc _ ≤ Cx * (H.Nd n * vB * P.Jε K n j) / (c0 * P.Jε K n j * (((K n : ℕ) : ℝ) / (2 * σ0sq ^ 2) / 2)) :=
        div_le_div₀ (mul_nonneg hCx (mul_nonneg (mul_nonneg hNd0 hvB) hJn.le)) hc
          (mul_pos (mul_pos hc0 hJn) hν) (mul_le_mul hl hb' hν.le ((mul_pos hc0 hJn).le.trans hl))
    _ = _ := by
        simp only [H]
        field_simp

include hσ in
/-- **`prop:nlnoise`(c), the rate `O[{N_n^d/(n log N_n)}^{1/2}]` at `γ_j = d/2`** (review N2): if
`I_{n,jj} ≥ cJ^ε_{n,j}` eventually, then `I_{n,jε}²/(I_{n,jj}I_{n,εε}) ≤ C N_n^d/(Kₙ log N_n)` eventually. From
`∫_{|ω|≤N}(1+|ω|)^{-d/2} ≤ C N^{d/2}`, `J^ε_{n,j} ≥ c log N_n` and `P2_nlnoise_rate_eq`. -/
theorem rawInfo_corr_sq_rate_half_53x (hd : 1 ≤ d) {D : Set E} (hD : Bornology.IsBounded D)
    (hxD : ∀ n j, x n j ∈ D) (hK : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop) (j : Fin q)
    (hγj : 2 * P.γ j = d)
    (hinfo : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, c * P.Jε K n j ≤ P.rawInfo K x σ0sq n (Fin.castSucc j) (Fin.castSucc j)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
      P.rawInfo K x σ0sq n (Fin.castSucc j) (Fin.last q) ^ 2 /
        (P.rawInfo K x σ0sq n (Fin.castSucc j) (Fin.castSucc j) * P.rawInfo K x σ0sq n (Fin.last q) (Fin.last q)) ≤
      C * ((((K n : ℕ) : ℝ) ^ P.s⁻¹) ^ d /
        (((K n : ℕ) : ℝ) * Real.log (((K n : ℕ) : ℝ) ^ P.s⁻¹))) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  obtain ⟨c0, hc0, hlo⟩ := hinfo
  obtain ⟨Cb, hCb, hcr⟩ := P.rawInfo_cross_int_53x K x σ0sq hσ hD hxD hK
  have hb := P.rawInfo_ee_lower_53x K x σ0sq hσ hD hxD hK
  obtain ⟨C₁, hC₁, hint1⟩ := int_ball_wpow_half_le_53x hd
  obtain ⟨c₂, hc₂, hint2⟩ := log_le_int_ball_wpow_53x hd
  have hs : 0 < P.s⁻¹ := inv_pos.2 (lt_of_le_of_lt (Nat.cast_nonneg d) P.s_gt)
  have hN : Tendsto (fun n => ((K n : ℕ) : ℝ) ^ P.s⁻¹) atTop atTop := (tendsto_rpow_atTop hs).comp hK
  have hγ : P.γ j = (d : ℝ) / 2 := by linarith
  refine ⟨Cb ^ 2 * (2 * (2 * σ0sq ^ 2)) / c0 * (C₁ ^ 2 / c₂), by positivity, ?_⟩
  filter_upwards [hcr j, hlo, hb, hN.eventually_gt_atTop 1, hK.eventually_gt_atTop 0] with n hc hl hb' hN1 hKn
  set N := ((K n : ℕ) : ℝ) ^ P.s⁻¹ with hNdef
  set m1 := ∫ ω in closedBall (0 : E) N, (1 + ‖ω‖) ^ (-P.γ j)
  set J := P.Jε K n j
  set Kn := ((K n : ℕ) : ℝ)
  have hm1 : 0 ≤ m1 := setIntegral_nonneg measurableSet_closedBall fun ω _ => by positivity
  have hm1le : m1 ≤ C₁ * N ^ ((d : ℝ) / 2) := by
    have := hint1 N hN1.le
    simp only [m1]; rw [hγ]; exact this
  have hJ : c₂ * Real.log N ≤ J := by
    have := hint2 N hN1.le
    simp only [J]
    rw [P.Jε_eq_integral K n j, show -(2 * P.γ j) = -(d : ℝ) by rw [hγj]]
    exact this
  have hJpos : 0 < J := lt_of_lt_of_le (mul_pos hc₂ (Real.log_pos hN1)) hJ
  have hν : 0 < Kn / (2 * σ0sq ^ 2) / 2 := by positivity
  have hrate := P2_nlnoise_rate_eq (N := N) (n := Kn) (d := d) hN1 hKn hc₂ hm1 hm1le hJ
  have hI2 : P.rawInfo K x σ0sq n (Fin.castSucc j) (Fin.last q) ^ 2 ≤ Cb ^ 2 * m1 ^ 2 := by
    rw [← sq_abs, ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hc 2
  have hden : c0 * J * (Kn / (2 * σ0sq ^ 2) / 2) ≤
      P.rawInfo K x σ0sq n (Fin.castSucc j) (Fin.castSucc j) * P.rawInfo K x σ0sq n (Fin.last q) (Fin.last q) :=
    mul_le_mul hl hb' hν.le ((mul_pos hc0 hJpos).le.trans hl)
  calc _ ≤ Cb ^ 2 * m1 ^ 2 / (c0 * J * (Kn / (2 * σ0sq ^ 2) / 2)) :=
        div_le_div₀ (by positivity) hI2 (by positivity) hden
    _ = Cb ^ 2 * (2 * (2 * σ0sq ^ 2)) / c0 * (m1 ^ 2 / (J * Kn)) := by field_simp
    _ ≤ Cb ^ 2 * (2 * (2 * σ0sq ^ 2)) / c0 * (C₁ ^ 2 / c₂ * (N ^ (d : ℝ) / (Kn * Real.log N))) :=
        mul_le_mul_of_nonneg_left hrate (by positivity)
    _ = _ := by rw [Real.rpow_natCast]; ring

end P1ScoreFamily

end MLEJets.Bridge

/-! ### Unknown smoothness (conditional, generic model) -/

namespace GaussianLean.Skeleton

open Filter Topology Matrix

variable {q r : ℕ} {M : P2Model q r} {Sig : ∀ n, P2Vec q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
  {dSig : ∀ n, Fin q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}

/-- **`prop:nlnoise`, the unknown-smoothness parenthetical (N3), conditionally as in the paper**: in the generic
model of `P2_prop_nlnoise` (`lem:nlmass` input with envelope integrals `menv1`), if the smoothness coordinate `b`
has `∫|s_b|dμ^ε ≤ C_bN_n^d log N_n` (`menv1 n b ≤ C_b·Nd n·L n`, `L n = log N_n`) and information `I_{n,bb} ≥ c·Nd n`,
and `N_n^d/n → 0`, then the correlation of `b` with the noise variance is at most `K{N_n^d/n}^{1/2}·|log N_n|`
eventually: the `γ = 0` rate `O{(N_n^d/n)^{1/2}}` with an extra factor `log N_n`. -/
theorem P2_nlnoise_beta_53x (hcov : MLEJets.Bridge.P2IsCovAt M Sig dSig) (e : Fin q)
    (F : ∀ n, Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ) {s : ℝ} (hs : 0 < s)
    (hSig : ∀ n, Sig n 0 = F n + s • 1) (hF : ∀ n, (F n).PosSemidef) (hde : ∀ n, dSig n e = 1)
    (Nd : ℕ → ℝ) (menv1 : ℕ → Fin q → ℝ) {C : ℝ} (hin : P2NlNoiseInputs M Sig dSig e F Nd menv1 C)
    (hNpos : ∀ᶠ n in atTop, 0 < M.N n) (hm1 : ∀ n a, 0 ≤ menv1 n a)
    (hNd : Tendsto (fun n => Nd n / M.N n) atTop (𝓝 0))
    (b : Fin q) (hb : b ≠ e) (L : ℕ → ℝ) {Cb c : ℝ} (hCb : 0 ≤ Cb) (hc : 0 < c)
    (hmb : ∀ᶠ n in atTop, menv1 n b ≤ Cb * Nd n * L n) (hNdpos : ∀ᶠ n in atTop, 0 < Nd n)
    (hIb : ∀ᶠ n in atTop, c * Nd n ≤ M.Info n 0 M.η0 b b) :
    ∀ᶠ n in atTop, |M.Info n 0 M.η0 b e / Real.sqrt (M.Info n 0 M.η0 b b * M.Info n 0 M.η0 e e)| ≤
      |C| / Real.sqrt c * Cb * (Real.sqrt (Nd n / M.N n) * |L n|) := by
  obtain ⟨-, -, -, h4⟩ := P2_prop_nlnoise hcov e F hs hSig hF hde Nd menv1 hin hNpos hm1
  have h := (h4 b hb Nd c hc hNdpos hIb hNd).1
  filter_upwards [h, hmb, hNdpos, hNpos] with n hn hm hNdn hNn
  refine hn.trans ?_
  have hN : (0 : ℝ) < M.N n := by exact_mod_cast hNn
  have hm0 := hm1 n b
  have hsq : Real.sqrt (menv1 n b ^ 2 / (Nd n * M.N n)) ≤ Cb * (Real.sqrt (Nd n / M.N n) * |L n|) := by
    have hle : menv1 n b ^ 2 / (Nd n * M.N n) ≤ (Cb * (Real.sqrt (Nd n / M.N n) * |L n|)) ^ 2 := by
      have hm' : menv1 n b ^ 2 ≤ (Cb * Nd n * |L n|) ^ 2 :=
        pow_le_pow_left₀ hm0 (hm.trans (by
          have := le_abs_self (L n)
          have : 0 ≤ Cb * Nd n := mul_nonneg hCb hNdn.le
          nlinarith)) 2
      calc menv1 n b ^ 2 / (Nd n * M.N n) ≤ (Cb * Nd n * |L n|) ^ 2 / (Nd n * M.N n) :=
            div_le_div_of_nonneg_right hm' (by positivity)
        _ = (Cb * (Real.sqrt (Nd n / M.N n) * |L n|)) ^ 2 := by
            rw [show (Cb * (Real.sqrt (Nd n / M.N n) * |L n|)) ^ 2 =
              Cb ^ 2 * (Real.sqrt (Nd n / M.N n)) ^ 2 * |L n| ^ 2 by ring, Real.sq_sqrt (by positivity)]
            field_simp
    calc Real.sqrt (menv1 n b ^ 2 / (Nd n * M.N n)) ≤
        Real.sqrt ((Cb * (Real.sqrt (Nd n / M.N n) * |L n|)) ^ 2) := Real.sqrt_le_sqrt hle
      _ = _ := Real.sqrt_sq (by positivity)
  calc |C| / Real.sqrt c * Real.sqrt (menv1 n b ^ 2 / (Nd n * M.N n)) ≤
      |C| / Real.sqrt c * (Cb * (Real.sqrt (Nd n / M.N n) * |L n|)) :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = _ := by ring

end GaussianLean.Skeleton
