import GaussianLean.Traces.DesignMeasureChristoffel
import GaussianLean.Lattice.AnnulusIntegrals

/-!
# Design-free rates (`gd-thm:bound`(c) with `ε`, `gd-cor:rates`)

For a spectral measure of a design `μ_T = k λ` with density `k ≤ k_T F` (`christDens`; e.g. `k = christDens` itself, or
`k = gramDens = F e*Σ⁻¹e`), `T ⊆ D`, `D` bounded, under `ass:f`(i)–(ii):

* `measure_annulus`: `|{ρ ≤ |ω| < R}| = (R^d - ρ^d)|B₁|`;
* `bathtubSup_le_annulus`: for `G ≤ A|ω|^{-2γ}` on `{|ω| ≥ ρ}` (`γ ≥ 0`), the bathtub supremum at volume `V ≤ |{ρ ≤ |ω| < R}|`
  is at most `A ∫_{ρ ≤ |ω| < R} |ω|^{-2γ}` (the rearrangement step of the proof of `gd-cor:rates`);
* `gdhs_c_christ_eps`: `gd-thm:bound`(c) with `c_ε = (1+ε)|D̄|(2π)^{-d}` for every `ε > 0` and every `ρ ≥ ρ₀(ε)`;
* `design_rate_bound`: the two combined, `∫ G dμ_T ≤ C₀∫_{|ω|<ρ}G + c_ε A ∫_{ρ ≤ |ω| < R_n}|ω|^{-2γ}`,
  `R_n^d = n/(c_ε|B₁|) + ρ^d`, uniformly over designs `T ⊆ D` of mass `≤ n`;
* `design_rate_gt`, `design_rate_lt`, `design_rate_lt_sharp`, `design_rate_eq`: the measure forms of `gd-cor:rates`(a),
  (b) (rate and sharp constant), (c), for `G ≤ A|ω|^{-2γ}` on `{|ω| ≥ 1}` with `∫_{|ω|<1}G < ∞`; the sharp forms are
  stated as "every `K'` above the constant bounds `∫G dμ_T / r_n` for all large `n`, uniformly over designs".
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace GaussianLean.Christoffel

open MeasureTheory Set Module Metric Filter
open scoped ENNReal Real

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- Volume of an annulus: `|{ρ ≤ |ω| < R}| = (R^d - ρ^d)|B₁|` for `0 ≤ ρ ≤ R`. -/
theorem measure_annulus [Nontrivial V] (μ : Measure V) [μ.IsAddHaarMeasure] {ρ R : ℝ} (hρ : 0 ≤ ρ) (hρR : ρ ≤ R) :
    μ (GaussianLean.annulus ρ R : Set V) =
      ENNReal.ofReal (R ^ finrank ℝ V - ρ ^ finrank ℝ V) * μ (ball (0 : V) 1) := by
  have hset : (GaussianLean.annulus ρ R : Set V) = ball (0 : V) R \ ball 0 ρ := by
    ext x; simp [GaussianLean.annulus, mem_ball, dist_zero_right, and_comm]
  have hsub : ball (0 : V) ρ ⊆ ball 0 R := ball_subset_ball hρR
  rw [hset, measure_sdiff hsub measurableSet_ball.nullMeasurableSet (measure_ball_lt_top).ne,
    Measure.addHaar_ball μ _ (hρ.trans hρR), Measure.addHaar_ball μ _ hρ, ← ENNReal.sub_mul (fun _ _ => measure_ball_lt_top.ne),
    ENNReal.ofReal_sub _ (by positivity)]

/-- **Rearrangement step of `gd-cor:rates`**: if `G ≤ A|ω|^{-2γ}` on `{|ω| ≥ ρ}` (`ρ > 0`, `γ ≥ 0`, `A ≥ 0`) and
`Vol ≤ |{ρ ≤ |ω| < R}|`, then `sup{∫_E G : E ⊆ {|ω| ≥ ρ}, |E| ≤ Vol} ≤ A ∫_{ρ ≤ |ω| < R} |ω|^{-2γ}`. -/
theorem bathtubSup_le_annulus [Nontrivial V] (μ : Measure V) [μ.IsAddHaarMeasure] {ρ R A γ : ℝ} (hρ : 0 < ρ)
    (hρR : ρ ≤ R) (hA : 0 ≤ A) (hγ : 0 ≤ γ) {G : V → ℝ≥0∞}
    (hG : ∀ x : V, ρ ≤ ‖x‖ → G x ≤ ENNReal.ofReal (A * ‖x‖ ^ (-2 * γ))) {Vol : ℝ≥0∞}
    (hVol : Vol ≤ μ (GaussianLean.annulus ρ R)) :
    bathtubSup μ {x : V | ρ ≤ ‖x‖} G Vol ≤
      ENNReal.ofReal (A * ∫ x in GaussianLean.annulus ρ R, ‖x‖ ^ (-2 * γ) ∂μ) := by
  set φ : ℝ → ℝ≥0∞ := fun r => ENNReal.ofReal (A * (max r ρ) ^ (-2 * γ)) with hφ
  have hanti : Antitone φ := by
    intro r r' hrr'
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hA)
    exact Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le hρ (le_max_right _ _)) (max_le_max hrr' le_rfl)
      (by linarith)
  have hφx : ∀ x : V, ρ ≤ ‖x‖ → φ ‖x‖ = ENNReal.ofReal (A * ‖x‖ ^ (-2 * γ)) := by
    intro x hx; simp only [hφ, max_eq_left hx]
  refine iSup_le fun E' => iSup_le fun hE' => iSup_le fun hEB => iSup_le fun hEV => ?_
  calc ∫⁻ x in E', G x ∂μ ≤ ∫⁻ x in E', φ ‖x‖ ∂μ := by
        refine setLIntegral_mono (hanti.measurable.comp measurable_norm) fun x hx => ?_
        rw [hφx x (hEB hx)]; exact hG x (hEB hx)
    _ ≤ ∫⁻ x in GaussianLean.annulus ρ R, φ ‖x‖ ∂μ :=
        GaussianLean.setLIntegral_radial_le_annulus μ hanti hE' hEB (hEV.trans hVol)
    _ = ∫⁻ x in GaussianLean.annulus ρ R, ENNReal.ofReal (A * ‖x‖ ^ (-2 * γ)) ∂μ := by
        refine setLIntegral_congr_fun (GaussianLean.measurableSet_annulus ρ R) fun x hx => hφx x hx.1
    _ = ENNReal.ofReal (A * ∫ x in GaussianLean.annulus ρ R, ‖x‖ ^ (-2 * γ) ∂μ) := by
        rw [← integral_const_mul, ofReal_integral_eq_lintegral_ofReal]
        · have hfin : μ (GaussianLean.annulus ρ R : Set V) < ∞ := by
            rw [measure_annulus μ hρ.le hρR]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top
          refine Measure.integrableOn_of_bounded (M := A * ρ ^ (-2 * γ)) hfin.ne ?_ ?_
          · exact (measurable_const.mul (measurable_norm.pow_const _)).aestronglyMeasurable
          · refine (ae_restrict_iff' (GaussianLean.measurableSet_annulus ρ R)).2 (Eventually.of_forall fun x hx => ?_)
            have hx1 : ρ ≤ ‖x‖ := hx.1
            rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
            exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hρ hx1 (by linarith)) hA
        · exact (ae_restrict_iff' (GaussianLean.measurableSet_annulus ρ R)).2
            (Eventually.of_forall fun x _ => by positivity)

/-- The constant `c_ε = (1+ε)|D̄|(2π)^{-d}` of `gd-thm:bound`(b),(c). -/
def cEps (D : Set V) (ε : ℝ) : ℝ := (1 + ε) * ((volume (closure D)).toReal / (2 * π) ^ finrank ℝ V)

lemma cEps_pos {D : Set V} (hD0 : 0 < (volume (closure D)).toReal) {ε : ℝ} (hε : 0 ≤ ε) : 0 < cEps D ε := by
  unfold cEps; positivity

/-- **`gd-thm:bound`(c) with `ε`** for `μ_T = k_T F λ` under `ass:f`(i)–(ii): for every `ε > 0` there are `C₀`, `ρ₀`
such that for every `ρ ≥ ρ₀`, every design `T ⊆ D` of mass `μ_T(ℝ^d) ≤ n` and `Vol ≥ n/c_ε`,
`∫ G dμ_T ≤ C₀ ∫_{|ω|<ρ} G + c_ε sup{∫_E G : E ⊆ {|ω| ≥ ρ}, |E| ≤ Vol}`. -/
theorem gdhs_c_christ_eps [Nontrivial V] {D : Set V} (hD : Bornology.IsBounded D)
    (hD0 : 0 < (volume (closure D)).toReal) (CF M : ℝ) (hCF : 0 ≤ CF) (F : V → ℝ) (hF : ∀ x, 0 < F x)
    (hFm : Measurable F) (hratio : ∀ ω ζ, F ω ≤ CF * (1 + ‖ζ‖) ^ M * F (ω - ζ))
    (hslow : ∀ R η : ℝ, 0 < η → ∃ ρ : ℝ, ∀ ω, ρ ≤ ‖ω‖ → ∀ ζ, ‖ζ‖ ≤ R → F ω ≤ (1 + η) * F (ω - ζ))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (C₀ ρ₀ : ℝ), 0 ≤ C₀ ∧ ∀ ρ, ρ₀ ≤ ρ → ∀ (T : Finset V), (∀ t ∈ T, t ∈ D) → ∀ (G : V → ℝ≥0∞), Measurable G →
      ∀ (n Vol : ℝ≥0∞), n ≠ ∞ → ∀ k : V → ℝ≥0∞, Measurable k → (∀ x, k x ≤ christDens F T x) → ∫⁻ x, k x ≤ n → n / ENNReal.ofReal (cEps D ε) ≤ Vol →
      ∫⁻ x, G x ∂(volume.withDensity k) ≤
        ENNReal.ofReal C₀ * (∫⁻ x in {x : V | ‖x‖ < ρ}, G x) +
          ENNReal.ofReal (cEps D ε) * bathtubSup volume {x : V | ρ ≤ ‖x‖} G Vol := by
  obtain ⟨C₀, hC₀, h1⟩ := christDens_le hD CF M hCF
  obtain ⟨ρ₀, hρ₀⟩ := christDens_le_far hD hD0 CF M hCF F hF hFm hratio hslow ε hε
  refine ⟨C₀, ρ₀, hC₀, fun ρ hρ T hT G hG n Vol hn k hk hkc hmass hV => ?_⟩
  exact GaussianLean.gdhs_c volume _ G hk hG _ _ n Vol
    (ENNReal.ofReal_pos.2 (cEps_pos hD0 hε.le)).ne' ENNReal.ofReal_ne_top hn
    (fun x => (hkc x).trans (h1 F hF hFm hratio T hT x))
    (fun x hx => (hkc x).trans (hρ₀ T hT x (hρ.trans hx))) hmass hV

lemma ball_real_pos [Nontrivial V] : 0 < volume.real (ball (0 : V) 1) :=
  ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne

/-- The radius `R_n = (n/(c|B₁|) + ρ^d)^{1/d}`, so that `|{ρ ≤ |ω| < R_n}| = n/c`. -/
def rateRadius (c n ρ : ℝ) : ℝ :=
  (n / (c * volume.real (ball (0 : V) 1)) + ρ ^ finrank ℝ V) ^ ((finrank ℝ V : ℝ)⁻¹)

lemma rateRadius_pow [Nontrivial V] {c n ρ : ℝ} (hc : 0 < c) (hn : 0 ≤ n) (hρ : 0 ≤ ρ) :
    (rateRadius (V := V) c n ρ) ^ finrank ℝ V = n / (c * volume.real (ball (0 : V) 1)) + ρ ^ finrank ℝ V := by
  have hB : 0 < volume.real (ball (0 : V) 1) := ball_real_pos
  exact Real.rpow_inv_natCast_pow (by positivity) finrank_pos.ne'

lemma le_rateRadius [Nontrivial V] {c n ρ : ℝ} (hc : 0 < c) (hn : 0 ≤ n) (hρ : 0 ≤ ρ) :
    ρ ≤ rateRadius (V := V) c n ρ := by
  have hB : 0 < volume.real (ball (0 : V) 1) := ball_real_pos
  calc ρ = (ρ ^ finrank ℝ V) ^ ((finrank ℝ V : ℝ)⁻¹) := (Real.pow_rpow_inv_natCast hρ finrank_pos.ne').symm
    _ ≤ _ := Real.rpow_le_rpow (by positivity) (by simp only [le_add_iff_nonneg_left]; positivity)
        (by positivity)

/-- **Design-free rate bound** (proof of `gd-cor:rates`): for `ε > 0` there are `C₀`, `ρ₀` such that for every `ρ ≥ ρ₀`,
`ρ > 0`, every `G ≤ A|ω|^{-2γ}` on `{|ω| ≥ ρ}` (`A, γ ≥ 0`) and every design `T ⊆ D` with `μ_T(ℝ^d) ≤ n`,
`∫ G dμ_T ≤ C₀ ∫_{|ω|<ρ} G + c_ε A ∫_{ρ ≤ |ω| < R_n} |ω|^{-2γ}`, `R_n^d = n/(c_ε|B₁|) + ρ^d`. -/
theorem design_rate_bound [Nontrivial V] {D : Set V} (hD : Bornology.IsBounded D)
    (hD0 : 0 < (volume (closure D)).toReal) (CF M : ℝ) (hCF : 0 ≤ CF) (F : V → ℝ) (hF : ∀ x, 0 < F x)
    (hFm : Measurable F) (hratio : ∀ ω ζ, F ω ≤ CF * (1 + ‖ζ‖) ^ M * F (ω - ζ))
    (hslow : ∀ R η : ℝ, 0 < η → ∃ ρ : ℝ, ∀ ω, ρ ≤ ‖ω‖ → ∀ ζ, ‖ζ‖ ≤ R → F ω ≤ (1 + η) * F (ω - ζ))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (C₀ ρ₀ : ℝ), 0 ≤ C₀ ∧ ∀ ρ, ρ₀ ≤ ρ → 0 < ρ → ∀ (A γ : ℝ), 0 ≤ A → 0 ≤ γ → ∀ (G : V → ℝ≥0∞), Measurable G →
      (∀ x : V, ρ ≤ ‖x‖ → G x ≤ ENNReal.ofReal (A * ‖x‖ ^ (-2 * γ))) →
      ∀ (T : Finset V), (∀ t ∈ T, t ∈ D) → ∀ n : ℝ, 0 ≤ n → ∀ k : V → ℝ≥0∞, Measurable k → (∀ x, k x ≤ christDens F T x) → ∫⁻ x, k x ≤ ENNReal.ofReal n →
      ∫⁻ x, G x ∂(volume.withDensity k) ≤
        ENNReal.ofReal C₀ * (∫⁻ x in {x : V | ‖x‖ < ρ}, G x) +
          ENNReal.ofReal (cEps D ε * (A * ∫ x in (GaussianLean.annulus ρ (rateRadius (V := V) (cEps D ε) n ρ) : Set V),
            ‖x‖ ^ (-2 * γ))) := by
  obtain ⟨C₀, ρ₀, hC₀, h⟩ := gdhs_c_christ_eps hD hD0 CF M hCF F hF hFm hratio hslow ε hε
  refine ⟨C₀, ρ₀, hC₀, fun ρ hρ₀ hρ A γ hA hγ G hG hGb T hT n hn k hk hkc hmass => ?_⟩
  have hc := cEps_pos hD0 hε.le
  set c := cEps D ε
  have hB : 0 < volume.real (ball (0 : V) 1) := ball_real_pos
  set R := rateRadius (V := V) c n ρ
  have hρR : ρ ≤ R := le_rateRadius hc hn hρ.le
  have hVol : ENNReal.ofReal n / ENNReal.ofReal c ≤ volume (GaussianLean.annulus ρ R : Set V) := by
    rw [measure_annulus volume hρ.le hρR, rateRadius_pow hc hn hρ.le, add_sub_cancel_right,
      ← ENNReal.ofReal_div_of_pos hc, ← ofReal_measureReal measure_ball_lt_top.ne, ← ENNReal.ofReal_mul (by positivity)]
    refine le_of_eq (congrArg ENNReal.ofReal ?_)
    field_simp
  refine (h ρ hρ₀ T hT G hG (ENNReal.ofReal n) _ ENNReal.ofReal_ne_top k hk hkc hmass le_rfl).trans ?_
  gcongr
  rw [ENNReal.ofReal_mul hc.le]
  gcongr
  exact bathtubSup_le_annulus volume hρ hρR hA hγ hGb hVol

/-- Local finiteness: if `∫_{|ω|<1} G < ∞` and `G ≤ A|ω|^{-2γ}` on `{|ω| ≥ 1}` (`γ ≥ 0`), then `∫_{|ω|<ρ} G < ∞` for
every `ρ`. -/
lemma lintegral_lt_norm_ne_top [Nontrivial V] {A γ : ℝ} (hγ : 0 ≤ γ) {G : V → ℝ≥0∞}
    (hG : ∀ x : V, 1 ≤ ‖x‖ → G x ≤ ENNReal.ofReal (A * ‖x‖ ^ (-2 * γ)))
    (h1 : ∫⁻ x in {x : V | ‖x‖ < 1}, G x ≠ ∞) (ρ : ℝ) : ∫⁻ x in {x : V | ‖x‖ < ρ}, G x ≠ ∞ := by
  have hsub : {x : V | ‖x‖ < ρ} ⊆ {x : V | ‖x‖ < 1} ∪ (ball (0 : V) ρ ∩ {x | 1 ≤ ‖x‖}) := by
    intro x hx
    by_cases h : ‖x‖ < 1
    · exact Or.inl h
    · exact Or.inr ⟨by simpa [mem_ball, dist_zero_right] using hx, le_of_not_gt h⟩
  refine ne_top_of_le_ne_top ?_ ((lintegral_mono_set hsub).trans (lintegral_union_le _ _ _))
  refine ENNReal.add_ne_top.2 ⟨h1, ne_top_of_le_ne_top ?_ (setLIntegral_mono (g := fun _ => ENNReal.ofReal |A|)
    measurable_const fun x hx => (hG x hx.2).trans (ENNReal.ofReal_le_ofReal ?_))⟩
  · rw [setLIntegral_const]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono inter_subset_left))
  · have h0 : ‖x‖ ^ (-2 * γ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx.2 (by linarith)
    have h0' : 0 ≤ ‖x‖ ^ (-2 * γ) := by positivity
    calc A * ‖x‖ ^ (-2 * γ) ≤ |A| * ‖x‖ ^ (-2 * γ) := mul_le_mul_of_nonneg_right (le_abs_self A) h0'
      _ ≤ |A| * 1 := mul_le_mul_of_nonneg_left h0 (abs_nonneg A)
      _ = |A| := mul_one _

/-- The annulus integral at the radius `R_n`: `∫_{ρ ≤ |ω| < R_n}|ω|^{-2γ} = d|B₁|(X^{(d-2γ)/d} - ρ^{d-2γ})/(d-2γ)` with
`X = n/(c|B₁|) + ρ^d`, for `2γ ≠ d`. -/
lemma integral_annulus_rateRadius [Nontrivial V] {c n ρ γ : ℝ} (hc : 0 < c) (hn : 0 ≤ n) (hρ : 0 < ρ)
    (hγ : 2 * γ ≠ finrank ℝ V) :
    ∫ x in (GaussianLean.annulus ρ (rateRadius (V := V) c n ρ) : Set V), ‖x‖ ^ (-2 * γ) =
      finrank ℝ V * volume.real (ball (0 : V) 1) *
        (((n / (c * volume.real (ball (0 : V) 1)) + ρ ^ finrank ℝ V) ^ (((finrank ℝ V : ℝ) - 2 * γ) / finrank ℝ V) -
          ρ ^ ((finrank ℝ V : ℝ) - 2 * γ)) / ((finrank ℝ V : ℝ) - 2 * γ)) := by
  have hB := ball_real_pos (V := V)
  rw [GaussianLean.integral_annulus_rpow volume hρ (le_rateRadius hc hn hρ.le) hγ]
  unfold rateRadius
  rw [← Real.rpow_mul (by positivity), inv_mul_eq_div]

/-- **`gd-cor:rates`(a), measure form**: for `γ > d/2`, `∫ G dμ_T ≤ C` for every design `T ⊆ D` (of any mass `n`). -/
theorem design_rate_gt [Nontrivial V] {D : Set V} (hD : Bornology.IsBounded D)
    (hD0 : 0 < (volume (closure D)).toReal) (CF M : ℝ) (hCF : 0 ≤ CF) (F : V → ℝ) (hF : ∀ x, 0 < F x)
    (hFm : Measurable F) (hratio : ∀ ω ζ, F ω ≤ CF * (1 + ‖ζ‖) ^ M * F (ω - ζ))
    (hslow : ∀ R η : ℝ, 0 < η → ∃ ρ : ℝ, ∀ ω, ρ ≤ ‖ω‖ → ∀ ζ, ‖ζ‖ ≤ R → F ω ≤ (1 + η) * F (ω - ζ))
    {A γ : ℝ} (hA : 0 ≤ A) (hγ : (finrank ℝ V : ℝ) < 2 * γ) {G : V → ℝ≥0∞} (hGm : Measurable G)
    (hG : ∀ x : V, 1 ≤ ‖x‖ → G x ≤ ENNReal.ofReal (A * ‖x‖ ^ (-2 * γ)))
    (h1 : ∫⁻ x in {x : V | ‖x‖ < 1}, G x ≠ ∞) :
    ∃ C : ℝ, ∀ (T : Finset V), (∀ t ∈ T, t ∈ D) → ∀ n : ℝ, 0 ≤ n → ∀ k : V → ℝ≥0∞, Measurable k → (∀ x, k x ≤ christDens F T x) → ∫⁻ x, k x ≤ ENNReal.ofReal n →
      ∫⁻ x, G x ∂(volume.withDensity k) ≤ ENNReal.ofReal C := by
  have hγ0 : 0 ≤ γ := by have := (Nat.cast_nonneg (finrank ℝ V) : (0 : ℝ) ≤ _); linarith
  obtain ⟨C₀, ρ₀, hC₀, h⟩ := design_rate_bound hD hD0 CF M hCF F hF hFm hratio hslow 1 one_pos
  set ρ := max ρ₀ 1
  have hρ1 : 1 ≤ ρ := le_max_right _ _
  have hρ : 0 < ρ := by linarith
  set c := cEps D 1
  have hc := cEps_pos hD0 zero_le_one (D := D)
  set d : ℝ := (finrank ℝ V : ℝ)
  have hB := ball_real_pos (V := V)
  set L := ∫⁻ x in {x : V | ‖x‖ < ρ}, G x
  have hL : L ≠ ∞ := lintegral_lt_norm_ne_top hγ0 hG h1 ρ
  refine ⟨C₀ * L.toReal + c * (A * (d * volume.real (ball (0 : V) 1) * (ρ ^ (d - 2 * γ) / (2 * γ - d)))),
    fun T hT n hn k hk hkc hmass => ?_⟩
  refine (h ρ (le_max_left _ _) hρ A γ hA hγ0 G hGm (fun x hx => hG x (hρ1.trans hx)) T hT n hn k hk hkc hmass).trans ?_
  rw [show (∫⁻ x in {x : V | ‖x‖ < ρ}, G x) = ENNReal.ofReal L.toReal from (ENNReal.ofReal_toReal hL).symm,
    ← ENNReal.ofReal_mul hC₀, ← ENNReal.ofReal_add (by positivity)
    (mul_nonneg hc.le (mul_nonneg hA (setIntegral_nonneg (GaussianLean.measurableSet_annulus _ _)
      fun x _ => by positivity)))]
  refine ENNReal.ofReal_le_ofReal (add_le_add le_rfl ?_)
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hA) hc.le
  rw [integral_annulus_rateRadius hc hn hρ (by linarith)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hX : 0 ≤ (n / (c * volume.real (ball (0 : V) 1)) + ρ ^ finrank ℝ V) ^ ((d - 2 * γ) / d) := by positivity
  rw [← neg_div_neg_eq, neg_sub, neg_sub]
  gcongr
  · linarith

/-- Helper: `f/r → L < K'` and `r > 0` eventually give `f ≤ K' r` eventually. -/
lemma eventually_le_mul_of_tendsto_div {f r : ℝ → ℝ} {L K' : ℝ} (h : Tendsto (fun n => f n / r n) atTop (nhds L))
    (hL : L < K') (hr : ∀ᶠ n in atTop, 0 < r n) : ∀ᶠ n in atTop, f n ≤ K' * r n := by
  filter_upwards [h.eventually (gt_mem_nhds hL), hr] with n h1 h2
  rw [div_lt_iff₀ h2] at h1; linarith

/-- Helper: a function continuous at `0` with `g 0 < K'` has `g t < K'` for some `t > 0`. -/
lemma exists_pos_lt_of_continuousAt {g : ℝ → ℝ} (hg : ContinuousAt g 0) {K' : ℝ} (h : g 0 < K') :
    ∃ t > 0, g t < K' := by
  have h1 : ∀ᶠ t in nhdsWithin (0 : ℝ) (Ioi 0), g t < K' :=
    (hg.tendsto.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds h)
  obtain ⟨t, ht1, ht2⟩ := (h1.and self_mem_nhdsWithin).exists
  exact ⟨t, ht2, ht1⟩

/-- The annulus term for `γ < d/2`: `c A ∫_{ρ ≤ |ω| < R_n}|ω|^{-2γ} ≤ c A d|B₁|/(d-2γ) X^{(d-2γ)/d}`. -/
lemma annulus_term_le_lt [Nontrivial V] {c n ρ A γ : ℝ} (hc : 0 < c) (hn : 0 ≤ n) (hρ : 0 < ρ) (hA : 0 ≤ A)
    (hγ : 2 * γ < finrank ℝ V) :
    c * (A * ∫ x in (GaussianLean.annulus ρ (rateRadius (V := V) c n ρ) : Set V), ‖x‖ ^ (-2 * γ)) ≤
      c * A * (finrank ℝ V * volume.real (ball (0 : V) 1) / ((finrank ℝ V : ℝ) - 2 * γ)) *
        (n / (c * volume.real (ball (0 : V) 1)) + ρ ^ finrank ℝ V) ^ (((finrank ℝ V : ℝ) - 2 * γ) / finrank ℝ V) := by
  have hB := ball_real_pos (V := V)
  rw [integral_annulus_rateRadius hc hn hρ hγ.ne]
  have hδ : 0 < (finrank ℝ V : ℝ) - 2 * γ := by linarith
  set Y := (n / (c * volume.real (ball (0 : V) 1)) + ρ ^ finrank ℝ V) ^ (((finrank ℝ V : ℝ) - 2 * γ) / finrank ℝ V)
  have hr : 0 ≤ ρ ^ ((finrank ℝ V : ℝ) - 2 * γ) := by positivity
  have h1 : (Y - ρ ^ ((finrank ℝ V : ℝ) - 2 * γ)) / ((finrank ℝ V : ℝ) - 2 * γ) ≤ Y / ((finrank ℝ V : ℝ) - 2 * γ) :=
    div_le_div_of_nonneg_right (by linarith) hδ.le
  calc _ ≤ c * (A * (finrank ℝ V * volume.real (ball (0 : V) 1) * (Y / ((finrank ℝ V : ℝ) - 2 * γ)))) := by gcongr
    _ = _ := by ring

/-- **`gd-cor:rates`(b), rate, measure form**: for `0 ≤ γ < d/2`, `∫ G dμ_T ≤ C n^{1-2γ/d}` for every design `T ⊆ D` of
mass `≤ n`, `n ≥ 1`. -/
theorem design_rate_lt [Nontrivial V] {D : Set V} (hD : Bornology.IsBounded D)
    (hD0 : 0 < (volume (closure D)).toReal) (CF M : ℝ) (hCF : 0 ≤ CF) (F : V → ℝ) (hF : ∀ x, 0 < F x)
    (hFm : Measurable F) (hratio : ∀ ω ζ, F ω ≤ CF * (1 + ‖ζ‖) ^ M * F (ω - ζ))
    (hslow : ∀ R η : ℝ, 0 < η → ∃ ρ : ℝ, ∀ ω, ρ ≤ ‖ω‖ → ∀ ζ, ‖ζ‖ ≤ R → F ω ≤ (1 + η) * F (ω - ζ))
    {A γ : ℝ} (hA : 0 ≤ A) (hγ0 : 0 ≤ γ) (hγ : 2 * γ < finrank ℝ V) {G : V → ℝ≥0∞} (hGm : Measurable G)
    (hG : ∀ x : V, 1 ≤ ‖x‖ → G x ≤ ENNReal.ofReal (A * ‖x‖ ^ (-2 * γ)))
    (h1 : ∫⁻ x in {x : V | ‖x‖ < 1}, G x ≠ ∞) :
    ∃ C : ℝ, ∀ (T : Finset V), (∀ t ∈ T, t ∈ D) → ∀ n : ℝ, 1 ≤ n → ∀ k : V → ℝ≥0∞, Measurable k → (∀ x, k x ≤ christDens F T x) → ∫⁻ x, k x ≤ ENNReal.ofReal n →
      ∫⁻ x, G x ∂(volume.withDensity k) ≤
        ENNReal.ofReal (C * n ^ (1 - 2 * γ / finrank ℝ V)) := by
  obtain ⟨C₀, ρ₀, hC₀, h⟩ := design_rate_bound hD hD0 CF M hCF F hF hFm hratio hslow 1 one_pos
  set ρ := max ρ₀ 1
  have hρ1 : 1 ≤ ρ := le_max_right _ _
  have hρ : 0 < ρ := by linarith
  set c := cEps D 1
  have hc := cEps_pos hD0 zero_le_one (D := D)
  set d : ℝ := (finrank ℝ V : ℝ)
  have hd0 : 0 < d := Nat.cast_pos.2 finrank_pos
  have hB := ball_real_pos (V := V)
  set B₁ := volume.real (ball (0 : V) 1)
  set L := ∫⁻ x in {x : V | ‖x‖ < ρ}, G x
  have hL : L ≠ ∞ := lintegral_lt_norm_ne_top hγ0 hG h1 ρ
  set p := (d - 2 * γ) / d
  have hp : p = 1 - 2 * γ / d := by simp only [p]; field_simp
  have hp0 : 0 ≤ p := div_nonneg (by linarith) hd0.le
  set K := 1 / (c * B₁) + ρ ^ finrank ℝ V
  refine ⟨C₀ * L.toReal + c * A * (d * B₁ / (d - 2 * γ)) * K ^ p, fun T hT n hn k hk hkc hmass => ?_⟩
  have hn0 : 0 ≤ n := by linarith
  refine (h ρ (le_max_left _ _) hρ A γ hA hγ0 G hGm (fun x hx => hG x (hρ1.trans hx)) T hT n hn0 k hk hkc hmass).trans ?_
  rw [show (∫⁻ x in {x : V | ‖x‖ < ρ}, G x) = ENNReal.ofReal L.toReal from (ENNReal.ofReal_toReal hL).symm,
    ← ENNReal.ofReal_mul hC₀, ← ENNReal.ofReal_add (by positivity)
    (mul_nonneg hc.le (mul_nonneg hA (setIntegral_nonneg (GaussianLean.measurableSet_annulus _ _)
      fun x _ => by positivity))), ← hp]
  refine ENNReal.ofReal_le_ofReal ?_
  have hnp : 1 ≤ n ^ p := Real.one_le_rpow hn hp0
  rw [add_mul]
  refine add_le_add (le_mul_of_one_le_right (mul_nonneg hC₀ ENNReal.toReal_nonneg) hnp) ((annulus_term_le_lt hc hn0 hρ hA hγ).trans ?_)
  rw [mul_assoc (c * A * (d * B₁ / (d - 2 * γ)))]
  have hδ : 0 < d - 2 * γ := by linarith
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← Real.mul_rpow (by positivity) (by positivity)]
  refine Real.rpow_le_rpow (by positivity) ?_ hp0
  have hρd : 0 ≤ ρ ^ finrank ℝ V := by positivity
  simp only [K, mul_add]
  have : n / (c * B₁) = n * (1 / (c * B₁)) := by ring
  rw [this]
  nlinarith

lemma ofReal_bound_aux {C₀ : ℝ} (hC₀ : 0 ≤ C₀) {L : ℝ≥0∞} (hL : L ≠ ∞) {x : ℝ} (hx : 0 ≤ x) :
    ENNReal.ofReal C₀ * L + ENNReal.ofReal x = ENNReal.ofReal (C₀ * L.toReal + x) := by
  rw [ENNReal.ofReal_add (mul_nonneg hC₀ ENNReal.toReal_nonneg) hx, ENNReal.ofReal_mul hC₀,
    ENNReal.ofReal_toReal hL]

/-- **`gd-cor:rates`(b), sharp constant, measure form**: for `0 ≤ γ < d/2`, if `G ≤ (A+η)|ω|^{-2γ}` far out for every
`η > 0` (e.g. `|ω|^{2γ}G → A`), then for every `K' > c₀ A d|B₁|/(d-2γ) (1/(c₀|B₁|))^{1-2γ/d}`, `c₀ = |D̄|(2π)^{-d}`,
`∫ G dμ_T ≤ K' n^{1-2γ/d}` for all large `n` and all designs `T ⊆ D` of mass `≤ n`. -/
theorem design_rate_lt_sharp [Nontrivial V] {D : Set V} (hD : Bornology.IsBounded D)
    (hD0 : 0 < (volume (closure D)).toReal) (CF M : ℝ) (hCF : 0 ≤ CF) (F : V → ℝ) (hF : ∀ x, 0 < F x)
    (hFm : Measurable F) (hratio : ∀ ω ζ, F ω ≤ CF * (1 + ‖ζ‖) ^ M * F (ω - ζ))
    (hslow : ∀ R η : ℝ, 0 < η → ∃ ρ : ℝ, ∀ ω, ρ ≤ ‖ω‖ → ∀ ζ, ‖ζ‖ ≤ R → F ω ≤ (1 + η) * F (ω - ζ))
    {A A₁ γ : ℝ} (hA : 0 ≤ A) (hγ0 : 0 ≤ γ) (hγ : 2 * γ < finrank ℝ V) {G : V → ℝ≥0∞} (hGm : Measurable G)
    (hG : ∀ x : V, 1 ≤ ‖x‖ → G x ≤ ENNReal.ofReal (A₁ * ‖x‖ ^ (-2 * γ)))
    (hGη : ∀ η > 0, ∃ ρ₁ : ℝ, ∀ x : V, ρ₁ ≤ ‖x‖ → G x ≤ ENNReal.ofReal ((A + η) * ‖x‖ ^ (-2 * γ)))
    (h1 : ∫⁻ x in {x : V | ‖x‖ < 1}, G x ≠ ∞) (K' : ℝ)
    (hK' : (volume (closure D)).toReal / (2 * π) ^ finrank ℝ V * A *
        (finrank ℝ V * volume.real (ball (0 : V) 1) / ((finrank ℝ V : ℝ) - 2 * γ)) *
        (1 / ((volume (closure D)).toReal / (2 * π) ^ finrank ℝ V * volume.real (ball (0 : V) 1))) ^
          (1 - 2 * γ / finrank ℝ V) < K') :
    ∃ N : ℝ, ∀ n : ℝ, N ≤ n → ∀ (T : Finset V), (∀ t ∈ T, t ∈ D) →
      ∀ k : V → ℝ≥0∞, Measurable k → (∀ x, k x ≤ christDens F T x) → ∫⁻ x, k x ≤ ENNReal.ofReal n →
      ∫⁻ x, G x ∂(volume.withDensity k) ≤
        ENNReal.ofReal (K' * n ^ (1 - 2 * γ / finrank ℝ V)) := by
  set d : ℝ := (finrank ℝ V : ℝ)
  have hd0 : 0 < d := Nat.cast_pos.2 finrank_pos
  have hB := ball_real_pos (V := V)
  set B₁ := volume.real (ball (0 : V) 1)
  set p := 1 - 2 * γ / d
  have hp : (d - 2 * γ) / d = p := by simp only [p]; field_simp
  have hp0 : 0 < p := by rw [← hp]; exact div_pos (by linarith) hd0
  have hδ : 0 < d - 2 * γ := by linarith
  set k := d * B₁ / (d - 2 * γ)
  have hk : 0 < k := by positivity
  set g : ℝ → ℝ := fun t => cEps D t * (A + t) * k * (1 / (cEps D t * B₁)) ^ p
  have hg : ContinuousAt g 0 := by
    have h0 : cEps D 0 * B₁ ≠ 0 := (mul_pos (cEps_pos hD0 le_rfl) hB).ne'
    have hc : Continuous fun t : ℝ => cEps D t := by unfold cEps; fun_prop
    refine (((hc.continuousAt.mul (continuousAt_const.add continuousAt_id)).mul continuousAt_const).mul ?_)
    exact ((continuousAt_const.div (hc.continuousAt.mul continuousAt_const) h0)).rpow_const (Or.inr hp0.le)
  have hg0 : g 0 < K' := by simpa [g, cEps] using hK'
  obtain ⟨t, ht, hgt⟩ := exists_pos_lt_of_continuousAt hg hg0
  obtain ⟨ρ₁, hρ₁⟩ := hGη t ht
  obtain ⟨C₀, ρ₀, hC₀, h⟩ := design_rate_bound hD hD0 CF M hCF F hF hFm hratio hslow t ht
  set ρ := max ρ₀ (max ρ₁ 1)
  have hρ1 : 1 ≤ ρ := (le_max_right _ _).trans (le_max_right _ _)
  have hρ : 0 < ρ := by linarith
  set c := cEps D t
  have hc := cEps_pos hD0 ht.le (D := D)
  set L := ∫⁻ x in {x : V | ‖x‖ < ρ}, G x
  have hL : L ≠ ∞ := lintegral_lt_norm_ne_top hγ0 hG h1 ρ
  set Bd : ℝ → ℝ := fun n => C₀ * L.toReal + c * (A + t) * k * (n / (c * B₁) + ρ ^ finrank ℝ V) ^ p
  have hlim : Tendsto (fun n => Bd n / n ^ p) atTop (nhds (g t)) := by
    have h1 := tendsto_const_nhds (x := C₀ * L.toReal) |>.div_atTop (tendsto_rpow_atTop hp0)
    have h2 := tendsto_rpow_affine_div (c := 1 / (c * B₁)) (b := ρ ^ finrank ℝ V) (p := p) (by positivity)
      (by positivity)
    have h3 := h1.add (h2.const_mul (c * (A + t) * k))
    rw [zero_add] at h3
    refine h3.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have : n ^ p ≠ 0 := (Real.rpow_pos_of_pos hn p).ne'
    simp only [Bd]
    rw [add_div, show 1 / (c * B₁) * n = n / (c * B₁) by ring]
    ring
  obtain ⟨N, hN⟩ := eventually_atTop.1 (eventually_le_mul_of_tendsto_div hlim hgt
    ((eventually_gt_atTop 0).mono fun n hn => Real.rpow_pos_of_pos hn p))
  refine ⟨max N 0, fun n hn T hT k hk hkc hmass => ?_⟩
  have hn0 : 0 ≤ n := (le_max_right _ _).trans hn
  have hAt : 0 ≤ A + t := by linarith
  refine (h ρ (le_max_left _ _) hρ (A + t) γ hAt hγ0 G hGm
    (fun x hx => hρ₁ x ((le_max_left _ _).trans ((le_max_right _ _).trans hx))) T hT n hn0 k hk hkc hmass).trans ?_
  rw [ofReal_bound_aux hC₀ hL (mul_nonneg hc.le (mul_nonneg hAt (setIntegral_nonneg
    (GaussianLean.measurableSet_annulus _ _) fun x _ => by positivity)))]
  refine ENNReal.ofReal_le_ofReal ((add_le_add le_rfl (annulus_term_le_lt hc hn0 hρ hAt hγ)).trans ?_)
  refine le_of_eq_of_le ?_ (hN n ((le_max_left _ _).trans hn))
  simp only [Bd]; rw [← hp]

/-- **`gd-cor:rates`(c), measure form**: for `γ = d/2` and `G ≤ A|ω|^{-d}` on `{|ω| ≥ 1}`, for every `K' > c₀ A |B₁|`,
`c₀ = |D̄|(2π)^{-d}`, `∫ G dμ_T ≤ K' log n` for all large `n` and all designs `T ⊆ D` of mass `≤ n`. -/
theorem design_rate_eq [Nontrivial V] {D : Set V} (hD : Bornology.IsBounded D)
    (hD0 : 0 < (volume (closure D)).toReal) (CF M : ℝ) (hCF : 0 ≤ CF) (F : V → ℝ) (hF : ∀ x, 0 < F x)
    (hFm : Measurable F) (hratio : ∀ ω ζ, F ω ≤ CF * (1 + ‖ζ‖) ^ M * F (ω - ζ))
    (hslow : ∀ R η : ℝ, 0 < η → ∃ ρ : ℝ, ∀ ω, ρ ≤ ‖ω‖ → ∀ ζ, ‖ζ‖ ≤ R → F ω ≤ (1 + η) * F (ω - ζ))
    {A : ℝ} (hA : 0 ≤ A) {G : V → ℝ≥0∞} (hGm : Measurable G)
    (hG : ∀ x : V, 1 ≤ ‖x‖ → G x ≤ ENNReal.ofReal (A * ‖x‖ ^ (-(finrank ℝ V : ℝ))))
    (h1 : ∫⁻ x in {x : V | ‖x‖ < 1}, G x ≠ ∞) (K' : ℝ)
    (hK' : (volume (closure D)).toReal / (2 * π) ^ finrank ℝ V * A * volume.real (ball (0 : V) 1) < K') :
    ∃ N : ℝ, ∀ n : ℝ, N ≤ n → ∀ (T : Finset V), (∀ t ∈ T, t ∈ D) →
      ∀ k : V → ℝ≥0∞, Measurable k → (∀ x, k x ≤ christDens F T x) → ∫⁻ x, k x ≤ ENNReal.ofReal n →
      ∫⁻ x, G x ∂(volume.withDensity k) ≤ ENNReal.ofReal (K' * Real.log n) := by
  set d : ℝ := (finrank ℝ V : ℝ)
  have hd0 : 0 < d := Nat.cast_pos.2 finrank_pos
  have hB := ball_real_pos (V := V)
  set B₁ := volume.real (ball (0 : V) 1)
  set γ := d / 2
  have hγ0 : 0 ≤ γ := by positivity
  have hγd : -2 * γ = -d := by simp only [γ]; ring
  have hG' : ∀ x : V, 1 ≤ ‖x‖ → G x ≤ ENNReal.ofReal (A * ‖x‖ ^ (-2 * γ)) := by rw [hγd]; exact hG
  set g : ℝ → ℝ := fun t => cEps D t * A * B₁
  have hg : ContinuousAt g 0 := by
    have hc : Continuous fun t : ℝ => cEps D t := by unfold cEps; fun_prop
    exact (hc.mul continuous_const).mul continuous_const |>.continuousAt
  have hg0 : g 0 < K' := by simpa [g, cEps] using hK'
  obtain ⟨t, ht, hgt⟩ := exists_pos_lt_of_continuousAt hg hg0
  obtain ⟨C₀, ρ₀, hC₀, h⟩ := design_rate_bound hD hD0 CF M hCF F hF hFm hratio hslow t ht
  set ρ := max ρ₀ 1
  have hρ1 : 1 ≤ ρ := le_max_right _ _
  have hρ : 0 < ρ := by linarith
  set c := cEps D t
  have hc := cEps_pos hD0 ht.le (D := D)
  set L := ∫⁻ x in {x : V | ‖x‖ < ρ}, G x
  have hL : L ≠ ∞ := lintegral_lt_norm_ne_top hγ0 hG' h1 ρ
  set Bd : ℝ → ℝ := fun n => C₀ * L.toReal + c * A * (d * B₁) * Real.log ((1 / (c * B₁) * n + ρ ^ finrank ℝ V) ^ (1 / d))
  have hlim : Tendsto (fun n => Bd n / Real.log n) atTop (nhds (g t)) := by
    have h1 := tendsto_const_nhds (x := C₀ * L.toReal) |>.div_atTop Real.tendsto_log_atTop
    have h2 := tendsto_log_root_div_log (c := 1 / (c * B₁)) (b := ρ ^ finrank ℝ V) (by positivity) (by positivity) hd0
    have h3 := h1.add (h2.const_mul (c * A * (d * B₁)))
    rw [zero_add, show c * A * (d * B₁) * (1 / d) = g t by simp only [g, c]; field_simp] at h3
    refine h3.congr' ?_
    filter_upwards [eventually_gt_atTop 1] with n hn
    simp only [Bd]
    rw [add_div]
    ring
  obtain ⟨N, hN⟩ := eventually_atTop.1 (eventually_le_mul_of_tendsto_div hlim hgt
    ((eventually_gt_atTop 1).mono fun n hn => Real.log_pos hn))
  refine ⟨max N 0, fun n hn T hT k hk hkc hmass => ?_⟩
  have hn0 : 0 ≤ n := (le_max_right _ _).trans hn
  refine (h ρ (le_max_left _ _) hρ A γ hA hγ0 G hGm (fun x hx => hG' x (hρ1.trans hx)) T hT n hn0 k hk hkc hmass).trans ?_
  rw [ofReal_bound_aux hC₀ hL (mul_nonneg hc.le (mul_nonneg hA (setIntegral_nonneg
    (GaussianLean.measurableSet_annulus _ _) fun x _ => by positivity)))]
  refine ENNReal.ofReal_le_ofReal (le_trans ?_ (hN n ((le_max_left _ _).trans hn)))
  simp only [Bd]
  refine add_le_add le_rfl ?_
  have hR := le_rateRadius (V := V) hc hn0 hρ.le
  rw [hγd, GaussianLean.integral_annulus_inv_dim volume hρ hR]
  have hR0 : 0 < rateRadius (V := V) c n ρ := hρ.trans_le hR
  have hlog : Real.log (rateRadius (V := V) c n ρ / ρ) ≤ Real.log ((1 / (c * B₁) * n + ρ ^ finrank ℝ V) ^ (1 / d)) := by
    rw [Real.log_div hR0.ne' hρ.ne']
    have : Real.log (rateRadius (V := V) c n ρ) = Real.log ((1 / (c * B₁) * n + ρ ^ finrank ℝ V) ^ (1 / d)) := by
      unfold rateRadius; congr 2 <;> [ring; ring]
    have := Real.log_nonneg hρ1
    linarith
  have : 0 ≤ c * A * (d * B₁) := by positivity
  calc c * (A * (d * B₁ * Real.log (rateRadius (V := V) c n ρ / ρ)))
      = c * A * (d * B₁) * Real.log (rateRadius (V := V) c n ρ / ρ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hlog this

end GaussianLean.Christoffel
