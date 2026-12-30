import MLEJets.QuordersSep
import MLEJets.NlBetaFamily
import GaussianLean.Traces.GramChristoffel

/-!
# `prop:quorders`, the upper bound for the smoothness coordinate on separated designs

Paper: `supp/part1.tex` l.634-635 (proof of `prop:quorders`, *Assumption `ass:info`*): "`I_{n,aa} ≤ ½∫s_a²dμ_T ≤
C∫_{|ω|≤n^{1/d}}m_a²` (Lemma `gd-lem:bessel`(c), with Lemma `lem:gdhs`(d) for power envelopes and the moment bound for
`β`)", with `m_β = 1 + |log{(1+|ω|)n^{-1/d}}|` and the centred score `|s^c_β| ≤ Cm_β` (`ass:nlbeta`(i) with
Assumption F(i)).

* `mBeta_le_log`: `m_β ≤ (1 + log n/d)(1 + log(1+|ω|))`.
* **`info_beta_le_sep`**: for `f₀` even with `c₀(1+|ω|)^{-2β₀} ≤ f₀ ≤ C₀(1+|ω|)^{-2β₀}`, `2β₀ > d`, designs of `n ≥ 1`
  distinct points in a bounded `D`, at least `c_sn^{-1/d}` apart, and every measurable symbol `s` with
  `|s| ≤ C_sm_β`: `½tr(Σ⁻¹Σ̇Σ⁻¹Σ̇) ≤ CC_s²n` (`Σ = Σ(f₀)`, `Σ̇ = Σ(sf₀)`, the Fisher information in the direction
  with score `s`), `C` depending only on `f₀`, `c_s`, `D`, `d`.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option autoImplicit false

namespace MLEJets.Wendland

open MeasureTheory Filter Topology Set Metric GaussianLean GaussianLean.Christoffel
open scoped InnerProductSpace ENNReal

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

lemma mBeta_le_log {n : ℝ} (hn : 1 ≤ n) {dR : ℝ} (hdR : 0 < dR) (ω : E) :
    MLEJets.Part1Partials.mBeta n dR ω ≤ (1 + Real.log n / dR) * (1 + Real.log (1 + ‖ω‖)) := by
  have hn0 : 0 < n := by linarith
  have h1 : 0 < 1 + ‖ω‖ := by positivity
  have hl0 : 0 ≤ Real.log (1 + ‖ω‖) := Real.log_nonneg (by linarith [norm_nonneg ω])
  have hln : 0 ≤ Real.log n / dR := div_nonneg (Real.log_nonneg hn) hdR.le
  unfold MLEJets.Part1Partials.mBeta
  rw [Real.log_mul h1.ne' (Real.rpow_pos_of_pos hn0 _).ne', Real.log_rpow hn0]
  have : |Real.log (1 + ‖ω‖) + -(1 / dR) * Real.log n| ≤ Real.log (1 + ‖ω‖) + Real.log n / dR := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg hl0, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < 1 / dR),
      abs_of_nonneg (Real.log_nonneg hn)]
    rw [one_div_mul_eq_div]
  nlinarith [mul_nonneg hl0 hln]

/-- **The Fisher information in a direction whose score is bounded by the logarithmic envelope, on separated
designs**: `½tr(Σ⁻¹Σ̇Σ⁻¹Σ̇) ≤ CC_s²n` (the upper bound for `I_{n,ββ}` in the proof of `prop:quorders`). -/
theorem info_beta_le_sep [Nontrivial E] (hd : 0 < d) {β c0 C0 : ℝ} (hβd : (d : ℝ) < 2 * β)
    (hc0 : 0 < c0) {f : E → ℝ} (hfm : Measurable f) (hflo : ∀ ω, c0 * (1 + ‖ω‖) ^ (-(2 * β)) ≤ f ω)
    (hfhi : ∀ ω, f ω ≤ C0 * (1 + ‖ω‖) ^ (-(2 * β))) (hfe : ∀ ω, f (-ω) = f ω) {cs : ℝ} (hcs : 0 < cs)
    {D : Set E} (hD : Bornology.IsBounded D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ), 1 ≤ n → ∀ x : Fin n → E, Function.Injective x → (∀ j, x j ∈ D) →
      (∀ j k, j ≠ k → cs * (n : ℝ) ^ (-(1 / (d : ℝ))) ≤ dist (x j) (x k)) →
      ∀ (s : E → ℝ) (Cs : ℝ), Measurable s → (∀ ω, |s ω| ≤ Cs * MLEJets.Part1Partials.mBeta (n : ℝ) d ω) →
        (1 / 2 : ℝ) * ((specCov volume x f)⁻¹ * specCov volume x (fun ω => s ω * f ω) * (specCov volume x f)⁻¹ *
          specCov volume x (fun ω => s ω * f ω)).trace ≤ C * Cs ^ 2 * n := by
  classical
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  obtain ⟨C2, hC2⟩ := quorders_moment_sep hd hβd hc0 hfm hflo hfhi hcs hD (k := 2) (by norm_num)
  have hpos : ∀ ω, 0 < f ω := fun ω => lt_of_lt_of_le (by positivity) (hflo ω)
  have hf0 : ∀ ω, 0 ≤ f ω := fun ω => (hpos ω).le
  have hC00 : 0 ≤ C0 := by
    have h1 := hflo 0; have h2 := hfhi 0
    have h3 : 0 < (1 + ‖(0 : E)‖) ^ (-(2 * β)) := by positivity
    nlinarith
  have hpow : Integrable fun ω : E => (1 + ‖ω‖) ^ (-(2 * β)) :=
    integrable_one_add_norm (by rw [finrank_euclideanSpace_fin]; exact hβd)
  have hfi : Integrable f :=
    (hpow.const_mul C0).mono' hfm.aestronglyMeasurable (Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hf0 ω)]; exact hfhi ω)
  refine ⟨max C2 0 / 2, by positivity, fun n hn x hx hxD hsep s Cs hsm hsb => ?_⟩
  set nR : ℝ := (n : ℝ) with hnR
  have hn1 : 1 ≤ nR := by rw [hnR]; exact_mod_cast hn
  set T := Finset.univ.image x with hT
  have hTc : T.card = n := by rw [hT, Finset.card_image_of_injective _ hx, Finset.card_univ, Fintype.card_fin]
  have hT1 : 1 ≤ T.card := by rw [hTc]; exact hn
  have hTD : ∀ t ∈ T, t ∈ D := fun t ht => by
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 ht; exact hxD j
  have hTsep : ∀ t ∈ T, ∀ u ∈ T, t ≠ u → cs * (T.card : ℝ) ^ (-(1 / (d : ℝ))) ≤ dist t u := by
    intro t ht u hu htu
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 ht
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hu
    rw [hTc]; exact hsep j k fun h => htu (by rw [h])
  have hmom := hC2 T hT1 hTD hTsep
  rw [hTc] at hmom
  -- integrability of `s f`, `s² f`
  set A := 1 + Real.log nR / d
  have hA : 0 ≤ A := by have := div_nonneg (Real.log_nonneg hn1) hdR.le; positivity
  have hsb' : ∀ ω, |s ω| ≤ |Cs| * A * (1 + Real.log (1 + ‖ω‖)) := fun ω => by
    refine (hsb ω).trans ?_
    have hm0 : 0 ≤ MLEJets.Part1Partials.mBeta nR d ω := by unfold MLEJets.Part1Partials.mBeta; positivity
    calc Cs * MLEJets.Part1Partials.mBeta nR d ω ≤ |Cs| * MLEJets.Part1Partials.mBeta nR d ω :=
          mul_le_mul_of_nonneg_right (le_abs_self _) hm0
      _ ≤ |Cs| * (A * (1 + Real.log (1 + ‖ω‖))) :=
          mul_le_mul_of_nonneg_left (mBeta_le_log hn1 hdR ω) (abs_nonneg _)
      _ = _ := by ring
  have hlog0 : ∀ ω : E, 0 ≤ 1 + Real.log (1 + ‖ω‖) := fun ω => by
    have := Real.log_nonneg (show (1 : ℝ) ≤ 1 + ‖ω‖ by linarith [norm_nonneg ω]); linarith
  have hL1 := (MLEJets.NlBeta.integrable_logPow_mul (d := d) 1 (s := 2 * β) hβd).const_mul (|Cs| * A * C0)
  have hL2 := (MLEJets.NlBeta.integrable_logPow_mul (d := d) 2 (s := 2 * β) hβd).const_mul ((|Cs| * A) ^ 2 * C0)
  have hsf : Integrable (fun ω => s ω * f ω) := by
    refine hL1.mono' (hsm.mul hfm).aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf0 ω), pow_one]
    calc |s ω| * f ω ≤ (|Cs| * A * (1 + Real.log (1 + ‖ω‖))) * (C0 * (1 + ‖ω‖) ^ (-(2 * β))) :=
          mul_le_mul (hsb' ω) (hfhi ω) (hf0 ω) (mul_nonneg (mul_nonneg (abs_nonneg _) hA) (hlog0 ω))
      _ = _ := by ring
  have hssf : Integrable (fun ω => s ω ^ 2 * f ω) := by
    refine hL2.mono' ((hsm.pow_const 2).mul hfm).aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf0 ω), abs_of_nonneg (sq_nonneg _)]
    have hs2 : s ω ^ 2 ≤ (|Cs| * A * (1 + Real.log (1 + ‖ω‖))) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hsb' ω) 2
    calc s ω ^ 2 * f ω ≤ (|Cs| * A * (1 + Real.log (1 + ‖ω‖))) ^ 2 * (C0 * (1 + ‖ω‖) ^ (-(2 * β))) :=
          mul_le_mul hs2 (hfhi ω) (hf0 ω) (by positivity)
      _ = _ := by ring
  have hinfo := info_le_lintegral_gramDens (μ := volume) x hf0 hfm hsm hfi hsf hssf
  -- `μ_T` from `gramDens` is dominated by the Christoffel density of `T`
  have hdom : ∫⁻ ω, ENNReal.ofReal (s ω ^ 2) ∂(volume.withDensity fun ω => ENNReal.ofReal (gramDens volume x f ω)) ≤
      ENNReal.ofReal (Cs ^ 2) * ∫⁻ ω, ENNReal.ofReal (MLEJets.Part1Partials.mBeta nR d ω ^ 2)
        ∂(volume.withDensity (christDens f T)) := by
    have hm1 : Measurable fun ω => ENNReal.ofReal (gramDens volume x f ω) :=
      ENNReal.measurable_ofReal.comp (measurable_gramDens x hfm)
    have hm2 : Measurable fun ω => ENNReal.ofReal (s ω ^ 2) := ENNReal.measurable_ofReal.comp (hsm.pow_const 2)
    have hm3 : Measurable fun ω : E => ENNReal.ofReal (MLEJets.Part1Partials.mBeta nR d ω ^ 2) :=
      ENNReal.measurable_ofReal.comp ((continuous_mBeta (by linarith) _).pow 2).measurable
    rw [lintegral_withDensity_eq_lintegral_mul _ hm1 hm2,
      lintegral_withDensity_eq_lintegral_mul _ (measurable_christDens hfm T) hm3,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun ω => ?_
    simp only [Pi.mul_apply]
    have hg := gramDens_le_christDens hx hfi hpos hfe ω
    have hs2 : ENNReal.ofReal (s ω ^ 2) ≤ ENNReal.ofReal (Cs ^ 2) *
        ENNReal.ofReal (MLEJets.Part1Partials.mBeta nR d ω ^ 2) := by
      rw [← ENNReal.ofReal_mul (sq_nonneg _), ← mul_pow]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [← sq_abs (s ω)]
      have hm0 : 0 ≤ MLEJets.Part1Partials.mBeta nR d ω := by unfold MLEJets.Part1Partials.mBeta; positivity
      calc |s ω| ^ 2 ≤ (Cs * MLEJets.Part1Partials.mBeta nR d ω) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) (hsb ω) 2
        _ = _ := rfl
    calc ENNReal.ofReal (gramDens volume x f ω) * ENNReal.ofReal (s ω ^ 2)
        ≤ christDens f T ω * (ENNReal.ofReal (Cs ^ 2) * ENNReal.ofReal (MLEJets.Part1Partials.mBeta nR d ω ^ 2)) :=
          mul_le_mul' hg hs2
      _ = _ := by ring
  have htot : ENNReal.ofReal ((1 / 2 : ℝ) * ((specCov volume x f)⁻¹ * specCov volume x (fun ω => s ω * f ω) *
      (specCov volume x f)⁻¹ * specCov volume x (fun ω => s ω * f ω)).trace) ≤
      ENNReal.ofReal (max C2 0 / 2 * Cs ^ 2 * nR) := by
    refine hinfo.trans ?_
    refine (mul_le_mul' le_rfl hdom).trans ?_
    refine (mul_le_mul' le_rfl (mul_le_mul' le_rfl hmom)).trans ?_
    rw [← ENNReal.ofReal_mul (sq_nonneg _), show (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2) by
      rw [one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat], ← ENNReal.ofReal_mul (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    have : C2 ≤ max C2 0 := le_max_left _ _
    have hn0 : 0 ≤ nR := by linarith
    nlinarith [mul_le_mul_of_nonneg_right this (mul_nonneg (sq_nonneg Cs) hn0)]
  have hrhs : 0 ≤ max C2 0 / 2 * Cs ^ 2 * nR := by
    have : 0 ≤ nR := by linarith
    positivity
  exact (ENNReal.ofReal_le_ofReal_iff hrhs).1 htot

/-- **The unknown-smoothness clause of `ass:info` on separated designs** (`supp/notation.tex` l.53: "If the smoothness
is unknown, moreover `∫m_β⁴dμ_T ≤ Cn` and the points of `T_n` are at least `n^{-C}` apart"; `prop:quorders` l.616-618
"consequently `∫m_β^kdμ_T ≤ C_kn` for every `k`, the points are at least `n^{-C}` apart"): for `f₀` with two-sided
power bounds, `2β₀ > d`, and designs in a bounded `D` with the separation of `ass:quasi` (`c_sn^{-1/d}`), both hold,
the second for `n ≥ 1/c_s` with `C = 1/d + 1`. -/
theorem assInfo_beta_clause_sep [Nontrivial E] (hd : 0 < d) {β c0 C0 : ℝ} (hβd : (d : ℝ) < 2 * β)
    (hc0 : 0 < c0) {f : E → ℝ} (hfm : Measurable f) (hflo : ∀ ω, c0 * (1 + ‖ω‖) ^ (-(2 * β)) ≤ f ω)
    (hfhi : ∀ ω, f ω ≤ C0 * (1 + ‖ω‖) ^ (-(2 * β))) {cs : ℝ} (hcs : 0 < cs) {D : Set E}
    (hD : Bornology.IsBounded D) :
    ∃ C : ℝ, ∀ T : Finset E, 1 ≤ T.card → (∀ t ∈ T, t ∈ D) →
      (∀ t ∈ T, ∀ s ∈ T, t ≠ s → cs * (T.card : ℝ) ^ (-(1 / (d : ℝ))) ≤ dist t s) →
      ∫⁻ ω, ENNReal.ofReal (MLEJets.Part1Partials.mBeta (T.card : ℝ) d ω ^ 4)
          ∂(volume.withDensity (christDens f T)) ≤ ENNReal.ofReal (C * T.card) ∧
      (1 / cs ≤ (T.card : ℝ) →
        ∀ t ∈ T, ∀ s ∈ T, t ≠ s → (T.card : ℝ) ^ (-(1 / (d : ℝ) + 1)) ≤ dist t s) := by
  obtain ⟨C, hC⟩ := quorders_moment_sep hd hβd hc0 hfm hflo hfhi hcs hD (k := 4) (by norm_num)
  refine ⟨C, fun T hT hTD hsep => ⟨hC T hT hTD hsep, fun hncs t ht s hs hts => ?_⟩⟩
  have hn1 : (1 : ℝ) ≤ T.card := by exact_mod_cast hT
  exact MLEJets.Part1Partials.quorders_sep hcs hn1 hncs (hsep t ht s hs hts)

end MLEJets.Wendland
