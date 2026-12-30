import MLEJets.WendlandGauss
import MLEJets.Part1Partials
import GaussianLean.Traces.DesignMeasureChristoffel
import GaussianLean.Lattice.RadialOrders
import GaussianLean.Lattice.LogEnvelopeIntegrals
import GaussianLean.Tapers.CloseRates

/-!
# `prop:quorders`, second part: the spectral measure of a separated design at high frequencies

Paper: `supp/part1.tex` l.613-618 (`prop:quorders`: "If `T_n` satisfies the whole of Assumption `ass:quasi`, then
`μ_T({|ω| > Mn^{1/d}}) ≤ CM^{d-2β₀}n` for `M ≥ 1`; consequently `∫m_β^k dμ_T ≤ C_kn` for every `k`, the points are
at least `n^{-C}` apart") and its proof l.629-631 ("With separation `c_sn^{-1/d}`, Lemma `lem:tr-sigma`(d) gives
`k_T ≤ Cn^{2β₀/d}` …"); `supp/tool_trace.tex` l.191-200 (`lem:tr-sigma`(d)).

* **`christDens_le_sep`** (`lem:tr-sigma`(d) for the density of `μ_T`): for `f ≥ c₀(1+|ω|)^{-2β}` integrable and a
  `ϱ`-separated design `T` (`0 < ϱ ≤ 1`), `k_T f ≤ #T(c_Wc₀ϱ^{2β-d})⁻¹ f`, from `wendland_gauss` and Cauchy–Schwarz.
* **`christDens_le_quasi`**: with separation `c_s n^{-1/d}` (`n = #T`), `k_T f ≤ C_k n^{2β/d} f`.
* **`quorders_mass_high_sep`**: the first claim of the second sentence of `prop:quorders`, with `μ_T = k_Tf₀λ`
  (`christDens`): `μ_T({|ω| > Mn^{1/d}}) ≤ CM^{d-2β₀}n` for every `c_sn^{-1/d}`-separated design of `n ≥ 1` points
  and `M ≥ 1`, from the two-sided power bound on `f₀` only (no condition on the domain).
* **`quorders_moment_sep`**: hence `∫m_β^k dμ_T ≤ C_kn`, given the low-frequency bound
  `∫_{|ω|≤n^{1/d}}m_β^k dμ_T ≤ C_{low}n` (named; `lem:gdhs`(b) with the log-envelope integral).

No `sorry`, no `axiom`.
-/

noncomputable section
set_option autoImplicit false

namespace MLEJets.Wendland

open MeasureTheory Filter Topology Set Metric Complex GaussianLean.Christoffel
open scoped InnerProductSpace ComplexConjugate ENNReal

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

lemma trigPoly_eq_trig (T : Finset E) (a : E → ℂ) (ω : E) :
    trigPoly T a ω = trig (fun i => (T.equivFin.symm i : E)) (fun i => a (T.equivFin.symm i)) ω := by
  unfold trigPoly trig wave
  rw [← Finset.sum_coe_sort T, ← Equiv.sum_comp T.equivFin.symm]
  exact Finset.sum_congr rfl fun i _ => by rw [mul_comm I]

/-- **`lem:tr-sigma`(d) for the density of the design measure**: `k_Tf ≤ #T(c_Wc₀ϱ^{2β-d})⁻¹f` for a
`ϱ`-separated design (`0 < ϱ ≤ 1`) and integrable `f ≥ c₀(1+|ω|)^{-2β}`, `c₀ > 0`. -/
theorem christDens_le_sep [Nontrivial E] {β : ℝ} (hβ : 0 ≤ β) :
    ∃ cW > (0 : ℝ), ∀ (F : E → ℝ), Integrable F → ∀ c0 : ℝ, 0 < c0 →
      (∀ ω, c0 * (1 + ‖ω‖) ^ (-(2 * β)) ≤ F ω) → ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 →
      ∀ T : Finset E, (∀ t ∈ T, ∀ s ∈ T, t ≠ s → ρ ≤ dist t s) → ∀ ω,
        christDens F T ω ≤ ENNReal.ofReal (F ω * (T.card / (cW * c0 * ρ ^ (2 * β - d)))) := by
  obtain ⟨cW, hcW, hW⟩ := wendland_gauss (d := d) hβ
  refine ⟨cW, hcW, fun F hF c0 hc0 hflo ρ hρ hρ1 T hsep ω => ?_⟩
  have hF0 : ∀ ω, 0 ≤ F ω := fun ω => le_trans (by positivity) (hflo ω)
  have hK : 0 < cW * c0 * ρ ^ (2 * β - d) := by positivity
  refine christDens_le_of fun a ha => ?_
  set x : Fin T.card → E := fun i => (T.equivFin.symm i : E)
  set c : Fin T.card → ℂ := fun i => a (T.equivFin.symm i)
  have hxsep : ∀ j k, j ≠ k → ρ ≤ dist (x j) (x k) := by
    intro j k hjk
    refine hsep _ (T.equivFin.symm j).2 _ (T.equivFin.symm k).2 fun h => hjk ?_
    exact T.equivFin.symm.injective (Subtype.ext h)
  have hW' := hW F hF c0 hc0.le hflo ρ hρ hρ1 T.card x hxsep c
  have hp : ∀ ω, trigPoly T a ω = trig x c ω := trigPoly_eq_trig T a
  -- `∫ F|p|² ≤ 1`
  have hint := integrable_mul_norm_trig_sq x c hF
  have hle1 : ∫ ω, F ω * ‖trig x c ω‖ ^ 2 ≤ 1 := by
    have h1 : ENNReal.ofReal (∫ ω, F ω * ‖trig x c ω‖ ^ 2) = wnorm F (trigPoly T a) := by
      rw [ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun ω => by
        have := hF0 ω; positivity)]
      unfold wnorm
      refine lintegral_congr fun ω => ?_
      rw [hp, ENNReal.ofReal_mul (hF0 ω), mul_comm, ← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
    have h2 := h1.le.trans ha
    exact (ENNReal.ofReal_le_ofReal_iff zero_le_one).1 h2
  have hS : ∑ j, ‖c j‖ ^ 2 ≤ 1 / (cW * c0 * ρ ^ (2 * β - d)) := by
    rw [le_div_iff₀ hK]; linarith
  -- `|p(ω)|² ≤ n∑|c_j|²`
  have hpt : ‖trig x c ω‖ ^ 2 ≤ T.card * ∑ j, ‖c j‖ ^ 2 := by
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_trig_le x c ω) 2).trans ?_
    have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin T.card))) (f := fun j => ‖c j‖)
    simpa using this
  rw [hp, mul_one]
  refine mul_le_mul_of_nonneg_left (hpt.trans ?_) (hF0 ω)
  rw [div_eq_mul_one_div (T.card : ℝ)]
  exact mul_le_mul_of_nonneg_left hS (Nat.cast_nonneg _)

/-- **`k_T ≤ C n^{2β/d}` under the separation of `ass:quasi`**: if the `n = #T ≥ 1` points are at least
`c_sn^{-1/d}` apart, `k_Tf ≤ (c_Wc₀ min(c_s,1)^{2β-d})⁻¹n^{2β/d}f` (`2β ≥ d`). -/
theorem christDens_le_quasi [Nontrivial E] (hd : 0 < d) {β : ℝ} (hβd : (d : ℝ) ≤ 2 * β) :
    ∃ cW > (0 : ℝ), ∀ (F : E → ℝ), Integrable F → ∀ c0 : ℝ, 0 < c0 →
      (∀ ω, c0 * (1 + ‖ω‖) ^ (-(2 * β)) ≤ F ω) → ∀ cs : ℝ, 0 < cs →
      ∀ T : Finset E, 1 ≤ T.card →
        (∀ t ∈ T, ∀ s ∈ T, t ≠ s → cs * (T.card : ℝ) ^ (-(1 / (d : ℝ))) ≤ dist t s) → ∀ ω,
        christDens F T ω ≤ ENNReal.ofReal (F ω * ((cW * c0 * min cs 1 ^ (2 * β - d))⁻¹ *
          (T.card : ℝ) ^ (2 * β / d))) := by
  have hβ : 0 ≤ β := by have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith
  obtain ⟨cW, hcW, h⟩ := christDens_le_sep (d := d) hβ
  refine ⟨cW, hcW, fun F hF c0 hc0 hflo cs hcs T hT hsep ω => ?_⟩
  set n : ℝ := (T.card : ℝ) with hn
  have hn1 : 1 ≤ n := by rw [hn]; exact_mod_cast hT
  have hn0 : 0 < n := by linarith
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  set m := min cs 1 with hm
  have hm0 : 0 < m := lt_min hcs one_pos
  have hm1 : m ≤ 1 := min_le_right _ _
  set ρ := m * n ^ (-(1 / (d : ℝ))) with hρ
  have hρ0 : 0 < ρ := mul_pos hm0 (Real.rpow_pos_of_pos hn0 _)
  have hnp : n ^ (-(1 / (d : ℝ))) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn1 (by
    have : 0 < 1 / (d : ℝ) := by positivity
    linarith)
  have hρ1 : ρ ≤ 1 := by
    calc ρ = m * n ^ (-(1 / (d : ℝ))) := rfl
      _ ≤ 1 * 1 := mul_le_mul hm1 hnp (by positivity) zero_le_one
      _ = 1 := one_mul 1
  have hsep' : ∀ t ∈ T, ∀ s ∈ T, t ≠ s → ρ ≤ dist t s := fun t ht s hs hts =>
    le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg hn0.le _)) (hsep t ht s hs hts)
  refine (h F hF c0 hc0 hflo ρ hρ0 hρ1 T hsep' ω).trans (ENNReal.ofReal_le_ofReal ?_)
  have hF0 : 0 ≤ F ω := le_trans (by positivity) (hflo ω)
  refine mul_le_mul_of_nonneg_left (le_of_eq ?_) hF0
  -- `n/(c ρ^{2β-d}) = c⁻¹m^{-(2β-d)}n^{2β/d}`
  rw [hρ, Real.mul_rpow hm0.le (Real.rpow_nonneg hn0.le _), ← Real.rpow_mul hn0.le]
  have e : n = n ^ (1 : ℝ) := (Real.rpow_one n).symm
  have e2 : n ^ (2 * β / d) = n ^ (1 : ℝ) / n ^ (-(1 / (d : ℝ)) * (2 * β - d)) := by
    rw [← Real.rpow_sub hn0]; congr 1; field_simp; ring
  rw [e2, ← e]
  field_simp
  exact hn.symm

/-- **`prop:quorders`, mass at high frequencies, for separated designs**: for `f₀` with
`c₀(1+|ω|)^{-2β₀} ≤ f₀ ≤ C₀(1+|ω|)^{-2β₀}`, `2β₀ > d`, there is `C` such that for every design `T` of `n ≥ 1` points at
least `c_sn^{-1/d}` apart and every `M ≥ 1`, the spectral measure `μ_T = k_Tf₀λ` has
`μ_T({|ω| > Mn^{1/d}}) ≤ CM^{d-2β₀}n`. -/
theorem quorders_mass_high_sep [Nontrivial E] (hd : 0 < d) {β c0 C0 : ℝ} (hβd : (d : ℝ) < 2 * β)
    (hc0 : 0 < c0) {f : E → ℝ} (hfm : Measurable f) (hflo : ∀ ω, c0 * (1 + ‖ω‖) ^ (-(2 * β)) ≤ f ω)
    (hfhi : ∀ ω, f ω ≤ C0 * (1 + ‖ω‖) ^ (-(2 * β))) {cs : ℝ} (hcs : 0 < cs) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : Finset E, 1 ≤ T.card →
      (∀ t ∈ T, ∀ s ∈ T, t ≠ s → cs * (T.card : ℝ) ^ (-(1 / (d : ℝ))) ≤ dist t s) → ∀ M : ℝ, 1 ≤ M →
      volume.withDensity (christDens f T) {ω | M * (T.card : ℝ) ^ (1 / (d : ℝ)) < ‖ω‖} ≤
        ENNReal.ofReal (C * M ^ ((d : ℝ) - 2 * β) * T.card) := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hfi : Integrable f := by
    have hint : Integrable fun ω : E => C0 * (1 + ‖ω‖) ^ (-(2 * β)) :=
      (integrable_one_add_norm (by rw [finrank_euclideanSpace_fin]; exact hβd)).const_mul C0
    refine hint.mono' hfm.aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (le_trans (by positivity) (hflo ω))]
    exact hfhi ω
  obtain ⟨cW, hcW, h⟩ := christDens_le_quasi (d := d) hd hβd.le
  set Ck := (cW * c0 * min cs 1 ^ (2 * β - d))⁻¹ with hCk
  have hCk0 : 0 ≤ Ck := by have : 0 < min cs 1 := lt_min hcs one_pos; positivity
  have hC00 : 0 ≤ C0 := by
    have h1 := hflo 0; have h2 := hfhi 0
    have : 0 < c0 * (1 + ‖(0 : E)‖) ^ (-(2 * β)) := by positivity
    have h3 : 0 < (1 + ‖(0 : E)‖) ^ (-(2 * β)) := by positivity
    nlinarith
  set V := volume.real (ball (0 : E) 1)
  set Cf := C0 * ((d : ℝ) * V * (1 / (2 * β - d))) with hCf
  have hV : 0 ≤ V := measureReal_nonneg
  have hCf0 : 0 ≤ Cf := by
    have : 0 < 2 * β - d := by linarith
    positivity
  refine ⟨Ck * Cf, mul_nonneg hCk0 hCf0, fun T hT hsep M hM => ?_⟩
  set n : ℝ := (T.card : ℝ) with hn
  have hn1 : 1 ≤ n := by rw [hn]; exact_mod_cast hT
  have hk : ∀ S, MeasurableSet S → volume.withDensity (christDens f T) S ≤
      ENNReal.ofReal (Ck * n ^ (2 * β / d)) * ∫⁻ ω in S, ENNReal.ofReal (f ω) := by
    intro S hS
    rw [withDensity_apply _ hS, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' hS fun ω _ => ?_
    refine (h f hfi c0 hc0 hflo cs hcs T hT hsep ω).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity), mul_comm]
  have htail : ∀ R : ℝ, 1 ≤ R → ∫⁻ ω in {ω : E | R < ‖ω‖}, ENNReal.ofReal (f ω) ≤
      ENNReal.ofReal (Cf * R ^ ((d : ℝ) - 2 * β)) := by
    intro R hR
    have ht := GaussianLean.lintegral_tail_rpow_le (volume : Measure E) (s := 2 * β) (N := R)
      (by rw [finrank_euclideanSpace_fin]; exact hβd) (by linarith)
    rw [finrank_euclideanSpace_fin] at ht
    calc ∫⁻ ω in {ω : E | R < ‖ω‖}, ENNReal.ofReal (f ω)
        ≤ ∫⁻ ω in {ω : E | R < ‖ω‖}, ENNReal.ofReal C0 * ENNReal.ofReal ((1 + ‖ω‖) ^ (-(2 * β))) :=
          lintegral_mono fun ω => by rw [← ENNReal.ofReal_mul hC00]; exact ENNReal.ofReal_le_ofReal (hfhi ω)
      _ = ENNReal.ofReal C0 * ∫⁻ ω in {ω : E | R < ‖ω‖}, ENNReal.ofReal ((1 + ‖ω‖) ^ (-(2 * β))) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal C0 * ENNReal.ofReal ((d : ℝ) * V * (R ^ ((d : ℝ) - 2 * β) / (2 * β - d))) := by
          gcongr
      _ = ENNReal.ofReal (Cf * R ^ ((d : ℝ) - 2 * β)) := by
          rw [← ENNReal.ofReal_mul hC00]; congr 1; rw [hCf]; ring
  have := MLEJets.Part1Partials.quorders_mass_high (volume.withDensity (christDens f T)) volume f
    (n := n) (d := (d : ℝ)) (β₀ := β) (Ck := Ck) (Cf := Cf) hn1 hdR hCk0 hk htail hM
  refine this.trans (le_of_eq ?_)
  congr 1

/-! ### The low-frequency integral of the logarithmic envelope -/

lemma abs_log_le_rpow {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) {k : ℕ} (hk : 1 ≤ k) :
    |Real.log x| ≤ 2 * k * x ^ (-(1 / (2 * (k : ℝ)))) := by
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  set a : ℝ := 1 / (2 * (k : ℝ)) with ha
  have ha0 : 0 < a := by positivity
  have hlog0 : Real.log x ≤ 0 := Real.log_nonpos hx.le hx1
  have h1 : Real.log (x ^ (-a)) ≤ x ^ (-a) - 1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx _)
  rw [Real.log_rpow hx] at h1
  rw [abs_of_nonpos hlog0]
  have e : 2 * (k : ℝ) = 1 / a := by rw [ha]; field_simp
  rw [e]
  rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ ha0]
  nlinarith

/-- `m_β(Rv)^k ≤ (2+2k)^k|v|^{-1/2}` on the punctured unit ball (`R = n^{1/d} ≥ 1`). -/
lemma mBeta_scaled_pow_le {n : ℝ} (hn : 1 ≤ n) {dR : ℝ} (hdR : 0 < dR) {k : ℕ} (hk : 1 ≤ k) {v : E}
    (hv0 : v ≠ 0) (hv1 : ‖v‖ ≤ 1) :
    MLEJets.Part1Partials.mBeta n dR (n ^ (1 / dR) • v) ^ k ≤ (2 + 2 * k) ^ k * ‖v‖ ^ (-(1 / 2 : ℝ)) := by
  have hn0 : 0 < n := by linarith
  set R := n ^ (1 / dR) with hR
  have hR1 : 1 ≤ R := Real.one_le_rpow hn (by positivity)
  have hR0 : 0 < R := by linarith
  have hRinv : n ^ (-(1 / dR)) = R⁻¹ := by rw [hR, Real.rpow_neg hn0.le]
  have hv : 0 < ‖v‖ := norm_pos_iff.2 hv0
  set y := (1 + ‖R • v‖) * n ^ (-(1 / dR)) with hy
  have hy_eq : y = R⁻¹ + ‖v‖ := by
    rw [hy, hRinv, norm_smul, Real.norm_of_nonneg hR0.le]; field_simp
  have hy0 : 0 < y := by rw [hy_eq]; positivity
  have hylo : ‖v‖ ≤ y := by rw [hy_eq]; have := inv_pos.2 hR0; linarith
  have hyhi : y ≤ 2 := by rw [hy_eq]; have := inv_le_one_of_one_le₀ hR1; linarith
  -- `|log y| ≤ 1 + |log|v||`
  have hlogy : |Real.log y| ≤ 1 + |Real.log ‖v‖| := by
    rcases le_or_gt 1 y with h1 | h1
    · rw [abs_of_nonneg (Real.log_nonneg h1)]
      have : Real.log y ≤ y - 1 := Real.log_le_sub_one_of_pos hy0
      have := abs_nonneg (Real.log ‖v‖)
      linarith
    · rw [abs_of_nonpos (Real.log_nonpos hy0.le h1.le), abs_of_nonpos (Real.log_nonpos hv.le hv1)]
      have := Real.log_le_log hv hylo
      linarith
  set a : ℝ := 1 / (2 * (k : ℝ)) with ha
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hva : 1 ≤ ‖v‖ ^ (-a) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hv hv1 (by
    have : 0 < a := by positivity
    linarith)
  have hlv := abs_log_le_rpow hv hv1 hk
  have hm : MLEJets.Part1Partials.mBeta n dR (R • v) ≤ (2 + 2 * k) * ‖v‖ ^ (-a) := by
    show 1 + |Real.log y| ≤ _
    nlinarith
  have hm0 : 0 ≤ MLEJets.Part1Partials.mBeta n dR (R • v) := by
    unfold MLEJets.Part1Partials.mBeta; positivity
  calc MLEJets.Part1Partials.mBeta n dR (R • v) ^ k ≤ ((2 + 2 * k) * ‖v‖ ^ (-a)) ^ k :=
        pow_le_pow_left₀ hm0 hm k
    _ = (2 + 2 * k) ^ k * ‖v‖ ^ (-(1 / 2 : ℝ)) := by
        rw [mul_pow, ← Real.rpow_natCast (‖v‖ ^ (-a)), ← Real.rpow_mul (norm_nonneg _)]
        congr 2
        rw [ha]; field_simp

lemma continuous_mBeta {n : ℝ} (hn : 0 < n) (dR : ℝ) :
    Continuous (MLEJets.Part1Partials.mBeta n dR : E → ℝ) := by
  unfold MLEJets.Part1Partials.mBeta
  refine continuous_const.add (Continuous.abs ?_)
  refine Continuous.log (by fun_prop) fun ω => ?_
  have : 0 < n ^ (-(1 / dR)) := Real.rpow_pos_of_pos hn _
  positivity

/-- **The log-envelope moment below the sampling rate**: `∫_{|ω|≤n^{1/d}}m_β^k dω ≤ C_kn` (`k ≥ 1`, `n ≥ 1`),
`C_k = (2+2k)^k∫_{|v|≤1}|v|^{-1/2}dv`. -/
theorem integral_mBeta_pow_le [Nontrivial E] (hd : 0 < d) {k : ℕ} (hk : 1 ≤ k) {n : ℝ} (hn : 1 ≤ n) :
    ∫ ω in closedBall (0 : E) (n ^ (1 / (d : ℝ))), MLEJets.Part1Partials.mBeta n d ω ^ k ≤
      (2 + 2 * k) ^ k * (∫ v in closedBall (0 : E) 1, ‖v‖ ^ (-(1 / 2 : ℝ))) * n := by
  have hn0 : 0 < n := by linarith
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  set R := n ^ (1 / (d : ℝ)) with hR
  have hR0 : 0 < R := Real.rpow_pos_of_pos hn0 _
  have hsc := GaussianLean.setIntegral_closedBall_scale (volume : Measure E) hR0 1
    (fun ω => MLEJets.Part1Partials.mBeta n d ω ^ k)
  rw [mul_one, finrank_euclideanSpace_fin] at hsc
  rw [hsc]
  have hRd : R ^ d = n := by
    rw [hR, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le, one_div_mul_cancel hdR.ne', Real.rpow_one]
  have hd1 : 1 ≤ Module.finrank ℝ E := by rw [finrank_euclideanSpace_fin]; exact hd
  have hint1 : IntegrableOn (fun v : E => MLEJets.Part1Partials.mBeta n d (R • v) ^ k) (closedBall (0 : E) 1) :=
    (((continuous_mBeta hn0 _).comp (continuous_const_smul R)).pow k).continuousOn.integrableOn_compact
      (isCompact_closedBall _ _)
  have hint2 := (GaussianLean.integrableOn_norm_rpow_neg_half (volume : Measure E) hd1 1).const_mul
    ((2 + 2 * (k : ℝ)) ^ k)
  have hne : ∀ᵐ v ∂(volume : Measure E), v ≠ 0 := by
    rw [ae_iff]; simp
  have hmono : ∫ v in closedBall (0 : E) 1, MLEJets.Part1Partials.mBeta n d (R • v) ^ k ≤
      ∫ v in closedBall (0 : E) 1, (2 + 2 * (k : ℝ)) ^ k * ‖v‖ ^ (-(1 / 2 : ℝ)) := by
    refine setIntegral_mono_on_ae hint1 hint2 measurableSet_closedBall ?_
    filter_upwards [hne] with v hv hvB
    exact mBeta_scaled_pow_le hn hdR hk hv (mem_closedBall_zero_iff.1 hvB)
  rw [integral_const_mul] at hmono
  calc R ^ d * ∫ v in closedBall (0 : E) 1, MLEJets.Part1Partials.mBeta n d (R • v) ^ k
      ≤ R ^ d * ((2 + 2 * (k : ℝ)) ^ k * ∫ v in closedBall (0 : E) 1, ‖v‖ ^ (-(1 / 2 : ℝ))) :=
        mul_le_mul_of_nonneg_left hmono (by positivity)
    _ = _ := by rw [hRd]; ring

/-- **`prop:quorders`, moments, for separated designs**: under the hypotheses of `quorders_mass_high_sep`, for
designs in a bounded `D` and every `k ≥ 1` there is `C_k` with `∫m_β^k dμ_T ≤ C_kn` (`μ_T = k_Tf₀λ`,
`m_β = 1 + |log{(1+|ω|)n^{-1/d}}|`). The low-frequency part uses `μ_T ≤ C₀λ` (`gd-lem:christ`(1),
`christDens_le`) and `integral_mBeta_pow_le`; the high-frequency part is `quorders_mass_high_sep` with the dyadic
summation `quorders_moment`. With `k = 4` this is the moment clause of `ass:info` with the smoothness unknown. -/
theorem quorders_moment_sep [Nontrivial E] (hd : 0 < d) {β c0 C0 : ℝ} (hβd : (d : ℝ) < 2 * β)
    (hc0 : 0 < c0) {f : E → ℝ} (hfm : Measurable f) (hflo : ∀ ω, c0 * (1 + ‖ω‖) ^ (-(2 * β)) ≤ f ω)
    (hfhi : ∀ ω, f ω ≤ C0 * (1 + ‖ω‖) ^ (-(2 * β))) {cs : ℝ} (hcs : 0 < cs) {D : Set E}
    (hD : Bornology.IsBounded D) {k : ℕ} (hk : 1 ≤ k) :
    ∃ Ck : ℝ, ∀ T : Finset E, 1 ≤ T.card → (∀ t ∈ T, t ∈ D) →
      (∀ t ∈ T, ∀ s ∈ T, t ≠ s → cs * (T.card : ℝ) ^ (-(1 / (d : ℝ))) ≤ dist t s) →
      ∫⁻ ω, ENNReal.ofReal (MLEJets.Part1Partials.mBeta (T.card : ℝ) d ω ^ k)
          ∂(volume.withDensity (christDens f T)) ≤ ENNReal.ofReal (Ck * T.card) := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hβ0 : 0 ≤ β := by linarith
  obtain ⟨C, hC, hmass⟩ := quorders_mass_high_sep hd hβd hc0 hfm hflo hfhi hcs
  have hDR := GaussianLean.Taper.densityRatio_of_power hc0 hβ0 hfm hflo hfhi
  obtain ⟨Cc, hCc, hbd⟩ := christDens_le hD (C0 / c0) (2 * β) (le_trans zero_le_one hDR.one_le_Cf)
  set Ib := ∫ v in closedBall (0 : E) 1, ‖v‖ ^ (-(1 / 2 : ℝ))
  have hIb : 0 ≤ Ib := setIntegral_nonneg measurableSet_closedBall fun v _ => Real.rpow_nonneg (norm_nonneg _) _
  set Clow := Cc * ((2 + 2 * (k : ℝ)) ^ k * Ib)
  have hClow : 0 ≤ Clow := by positivity
  refine ⟨Clow + 3 ^ k * C * ∑' j : ℕ, ((j : ℝ) + 1) ^ k * ((2 : ℝ) ^ ((d : ℝ) - 2 * β)) ^ j,
    fun T hT hTD hsep => ?_⟩
  set n : ℝ := (T.card : ℝ) with hn
  have hn1 : 1 ≤ n := by rw [hn]; exact_mod_cast hT
  have hn0 : 0 < n := by linarith
  set μT := volume.withDensity (christDens f T)
  have hmass' : ∀ M : ℝ, 1 ≤ M → μT {ω | M * n ^ (1 / (d : ℝ)) < ‖ω‖} ≤
      ENNReal.ofReal (C * M ^ ((d : ℝ) - 2 * β) * n) := fun M hM => hmass T hT hsep M hM
  have hS : {ω : E | ‖ω‖ ≤ n ^ (1 / (d : ℝ))} = closedBall (0 : E) (n ^ (1 / (d : ℝ))) := by
    ext ω; simp
  have hmk : Measurable fun ω : E => ENNReal.ofReal (MLEJets.Part1Partials.mBeta n d ω ^ k) :=
    ENNReal.measurable_ofReal.comp ((continuous_mBeta hn0 _).pow k).measurable
  have hlow : ∫⁻ ω in {ω : E | ‖ω‖ ≤ n ^ (1 / (d : ℝ))}, ENNReal.ofReal (MLEJets.Part1Partials.mBeta n d ω ^ k)
      ∂μT ≤ ENNReal.ofReal (Clow * n) := by
    rw [hS, setLIntegral_withDensity_eq_setLIntegral_mul _ (measurable_christDens hfm T) hmk
      measurableSet_closedBall]
    have hint : IntegrableOn (fun ω : E => MLEJets.Part1Partials.mBeta n d ω ^ k)
        (closedBall (0 : E) (n ^ (1 / (d : ℝ)))) :=
      ((continuous_mBeta hn0 _).pow k).continuousOn.integrableOn_compact (isCompact_closedBall _ _)
    calc ∫⁻ ω in closedBall (0 : E) (n ^ (1 / (d : ℝ))),
          christDens f T ω * ENNReal.ofReal (MLEJets.Part1Partials.mBeta n d ω ^ k)
        ≤ ∫⁻ ω in closedBall (0 : E) (n ^ (1 / (d : ℝ))),
          ENNReal.ofReal Cc * ENNReal.ofReal (MLEJets.Part1Partials.mBeta n d ω ^ k) :=
          lintegral_mono fun ω => mul_le_mul_left (hbd f hDR.pos hfm (fun ω ζ => by
            have := hDR.ratio ω (ω - ζ); rwa [sub_sub_cancel] at this) T hTD ω) _
      _ = ENNReal.ofReal Cc * ENNReal.ofReal (∫ ω in closedBall (0 : E) (n ^ (1 / (d : ℝ))),
          MLEJets.Part1Partials.mBeta n d ω ^ k) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ofReal_integral_eq_lintegral_ofReal hint
            (Eventually.of_forall fun ω => by
              have : 0 ≤ MLEJets.Part1Partials.mBeta n d ω := by
                unfold MLEJets.Part1Partials.mBeta; positivity
              positivity)]
      _ ≤ ENNReal.ofReal Cc * ENNReal.ofReal ((2 + 2 * k) ^ k * Ib * n) := by
          gcongr; exact integral_mBeta_pow_le hd hk hn1
      _ = ENNReal.ofReal (Clow * n) := by
          rw [← ENNReal.ofReal_mul hCc]; congr 1; ring
  exact MLEJets.Part1Partials.quorders_moment μT k hn1 hdR hβd hC hClow hmass' hlow

end MLEJets.Wendland
