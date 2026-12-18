import MLEJets.Partials19c
import GaussianLean.Traces.GramChristoffel

/-!
# `gd-thm:bound` and `gd-cor:rates` from the paper's assumptions (round 23a)

`RatesHyp` (`MLEJets/Partials19c.lean`) carried two named inputs, `Σ` invertible and `k_T f ≤ christDens`
(eq:christoffel, lower half), and the finiteness of `∫_{|ω|<1} s_v²`. On `ℝ^d` (`Freq d`) with `f` even (Assumption
`ass:tr-density`(i)) all three are derived:

* `RatesPaper`: Assumption `ass:tr-density`(i)–(iii) for `f` and the score `s = s_v`, and `D` bounded with `|D̄| > 0`;
* `RatesPaper.low_ball`: `∫_{|ω|<ρ} s_v² < ∞` for every `ρ` (from (i) and (iii), as in the paper);
* `RatesPaper.toRatesHyp`: `Σ` invertible by `specCov_det_isUnit`, `k_T f ≤ christDens` by `gramDens_le_christDens`
  (`GaussianLean/Traces/GramChristoffel.lean`);
* `gd_thm_bound_paper`: **`gd-thm:bound`**: (a) `vᵀI_Tv ≤ ½∫s_v²dμ_T`, `μ_T(ℝ^d) = n`, equality for constant `s_v`;
  (b) `k_Tf ≤ C` and `k_Tf ≤ (1+ε)|D̄|(2π)^{-d}` for `|ω| ≥ ρ(ε)`, every design; (c) the split bound with `c_ε`;
* `gd_cor_rates_a_paper`, `gd_cor_rates_b_paper`, `gd_cor_rates_b_sharp_paper`, `gd_cor_rates_c_paper`:
  **`gd-cor:rates`** with the paper's threshold `ρ₀ ≥ 1` for `s_v² ≤ A|ω|^{-2γ}` (the frequencies below `ρ₀` are
  absorbed by `k_Tf ≤ C₀`, `design_split`).
-/

namespace MLEJets.Partials19c

open MeasureTheory Set Module Metric Filter GaussianLean GaussianLean.Christoffel
open scoped ENNReal Real Classical

variable {d : ℕ} [Nontrivial (Freq d)]

/-- Assumption `ass:tr-density`(i)–(iii) for `f = f_θ` and `s = s_v` on `ℝ^d`, with `D` bounded and `|D̄| > 0`. -/
structure RatesPaper (D : Set (Freq d)) (f s : Freq d → ℝ) (CF M : ℝ) : Prop where
  bdd : Bornology.IsBounded D
  vol : 0 < (volume (closure D)).toReal
  hCF : 0 ≤ CF
  pos : ∀ x, 0 < f x
  even : ∀ ω, f (-ω) = f ω
  fm : Measurable f
  sm : Measurable s
  ratio : ∀ ω ζ, f ω ≤ CF * (1 + ‖ζ‖) ^ M * f (ω - ζ)
  slow : ∀ R η : ℝ, 0 < η → ∃ ρ : ℝ, ∀ ω, ρ ≤ ‖ω‖ → ∀ ζ, ‖ζ‖ ≤ R → f ω ≤ (1 + η) * f (ω - ζ)
  fi : Integrable f
  sfi : Integrable fun ω => s ω * f ω
  ssfi : Integrable fun ω => s ω ^ 2 * f ω

/-- `∫_{|ω|<ρ} s_v² < ∞`: on the ball `f ≥ f(0)/(C_F(1+ρ)^{|M|}) > 0`, and `∫ s_v² f < ∞`. -/
theorem RatesPaper.low_ball {D : Set (Freq d)} {f s : Freq d → ℝ} {CF M : ℝ} (H : RatesPaper D f s CF M)
    (ρ : ℝ) : ∫⁻ ω in {ω : Freq d | ‖ω‖ < ρ}, ENNReal.ofReal (s ω ^ 2) ≠ ∞ := by
  have hf0 := H.pos 0
  have hCF1 : 1 ≤ CF := by
    have h := H.ratio 0 0
    simp only [norm_zero, add_zero, Real.one_rpow, mul_one, sub_zero] at h
    nlinarith
  set ρ' := max ρ 0
  set m := f 0 / (CF * (1 + ρ') ^ |M|)
  have hm : 0 < m := by positivity
  have hlow : ∀ ω : Freq d, ‖ω‖ < ρ → m ≤ f ω := by
    intro ω hω
    have h := H.ratio 0 (-ω)
    simp only [norm_neg, zero_sub, neg_neg] at h
    have h1 : (1 + ‖ω‖) ^ M ≤ (1 + ρ') ^ |M| := by
      have hb : 1 ≤ 1 + ‖ω‖ := by linarith [norm_nonneg ω]
      calc (1 + ‖ω‖) ^ M ≤ (1 + ‖ω‖) ^ |M| := Real.rpow_le_rpow_of_exponent_le hb (le_abs_self M)
        _ ≤ (1 + ρ') ^ |M| := Real.rpow_le_rpow (by positivity)
            (by linarith [le_max_left ρ 0, norm_nonneg ω]) (abs_nonneg M)
    have h2 : f 0 ≤ CF * (1 + ρ') ^ |M| * f ω := h.trans (by gcongr; exact (H.pos ω).le)
    rw [div_le_iff₀ (by positivity)]; linarith
  have hfin : ∫⁻ ω, ENNReal.ofReal (s ω ^ 2 * f ω) ≠ ∞ := H.ssfi.lintegral_lt_top.ne
  have hpt : ∀ ω ∈ {ω : Freq d | ‖ω‖ < ρ},
      ENNReal.ofReal (s ω ^ 2) ≤ (ENNReal.ofReal m)⁻¹ * ENNReal.ofReal (s ω ^ 2 * f ω) := by
    intro ω hω
    have hfm := hlow ω hω
    rw [← ENNReal.ofReal_inv_of_pos hm, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← div_eq_inv_mul, le_div_iff₀ hm]
    nlinarith [sq_nonneg (s ω)]
  have hbd : ∫⁻ ω in {ω : Freq d | ‖ω‖ < ρ}, ENNReal.ofReal (s ω ^ 2) ≤
      (ENNReal.ofReal m)⁻¹ * ∫⁻ ω, ENNReal.ofReal (s ω ^ 2 * f ω) := by
    refine (setLIntegral_mono' (measurableSet_lt measurable_norm measurable_const) hpt).trans ?_
    rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hm).ne')]
    gcongr
    exact Measure.restrict_le_self
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hm).ne') hfin) hbd

set_option linter.unusedSectionVars false

/-- **The named inputs of `RatesHyp` are derived** from the paper's assumptions. -/
theorem RatesPaper.toRatesHyp {D : Set (Freq d)} {f s : Freq d → ℝ} {CF M : ℝ} (H : RatesPaper D f s CF M) :
    RatesHyp D f s CF M where
  bdd := H.bdd
  vol := H.vol
  hCF := H.hCF
  pos := H.pos
  fm := H.fm
  sm := H.sm
  ratio := H.ratio
  slow := H.slow
  fi := H.fi
  sfi := H.sfi
  ssfi := H.ssfi
  low := H.low_ball 1
  det x hx _ := specCov_det_isUnit hx H.fi H.pos
  christ x hx _ ω := @gramDens_le_christDens d _ (Classical.decEq _) x hx f H.fi H.pos H.even ω

/-- **`gd-thm:bound`** from the paper's assumptions: (a) Bessel bound, mass `n`, equality for constant scores;
(b) `k_Tf ≤ C₀` and `k_Tf ≤ (1+ε)|D̄|(2π)^{-d}` far out, for every design; (c) the split bound
`vᵀI_Tv ≤ ½{C₀∫_{|ω|<ρ}s_v² + c_ε Φ_v(Vol)}` for every `Vol ≥ n/c_ε` (in particular `Vol = V_n`). -/
theorem gd_thm_bound_paper {D : Set (Freq d)} {f s : Freq d → ℝ} {CF M : ℝ} (H : RatesPaper D f s CF M) :
    (∀ {n : ℕ} (x : Fin n → Freq d), Function.Injective x → (∀ j, x j ∈ D) →
      designInfo x f s ≤ (1 / 2 : ℝ) * ∫ ω, s ω ^ 2 * gramDens volume x f ω ∧
        ∫ ω, gramDens volume x f ω = n ∧
        ∀ c : ℝ, designInfo x f (fun _ => c) = n * c ^ 2 / 2 ∧
          (1 / 2 : ℝ) * ∫ ω, c ^ 2 * gramDens volume x f ω = n * c ^ 2 / 2) ∧
    (∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ {n : ℕ} (x : Fin n → Freq d), Function.Injective x → (∀ j, x j ∈ D) →
      ∀ ω, gramDens volume x f ω ≤ C₀) ∧
    (∀ ε > 0, ∃ ρ : ℝ, ∀ {n : ℕ} (x : Fin n → Freq d), Function.Injective x → (∀ j, x j ∈ D) →
      ∀ ω, ρ ≤ ‖ω‖ → gramDens volume x f ω ≤ cEps D ε) ∧
    (∀ ε > 0, ∃ C₀ ρ₀ : ℝ, 0 ≤ C₀ ∧ ∀ ρ, ρ₀ ≤ ρ → ∀ {n : ℕ} (x : Fin n → Freq d), Function.Injective x →
      (∀ j, x j ∈ D) → ∀ Vol : ℝ≥0∞, (n : ℝ≥0∞) / ENNReal.ofReal (cEps D ε) ≤ Vol →
      ENNReal.ofReal (designInfo x f s) ≤ 2⁻¹ * (ENNReal.ofReal C₀ *
        (∫⁻ ω in {ω : Freq d | ‖ω‖ < ρ}, ENNReal.ofReal (s ω ^ 2)) + ENNReal.ofReal (cEps D ε) *
          bathtubSup volume {ω : Freq d | ρ ≤ ‖ω‖} (fun ω => ENNReal.ofReal (s ω ^ 2)) Vol)) := by
  have HR := H.toRatesHyp
  refine ⟨fun x hx hxD => gd_thm_bound_a x (fun ω => (H.pos ω).le) H.fi H.sfi H.ssfi (HR.det x hx hxD), ?_, ?_, ?_⟩
  · obtain ⟨C₀, hC₀, h⟩ := christDens_le H.bdd CF M H.hCF
    refine ⟨C₀, hC₀, fun x hx hxD ω => ?_⟩
    have := (HR.christ x hx hxD ω).trans (h f H.pos H.fm H.ratio _ (HR.design x hx hxD).1 ω)
    exact (ENNReal.ofReal_le_ofReal_iff hC₀).1 this
  · intro ε hε
    obtain ⟨ρ, hρ⟩ := christDens_le_far H.bdd H.vol CF M H.hCF f H.pos H.fm H.ratio H.slow ε hε
    refine ⟨ρ, fun x hx hxD ω hω => ?_⟩
    have := (HR.christ x hx hxD ω).trans (hρ _ (HR.design x hx hxD).1 ω hω)
    exact (ENNReal.ofReal_le_ofReal_iff (cEps_pos H.vol hε.le).le).1 this
  · intro ε hε
    obtain ⟨C₀, ρ₀, hC₀, h⟩ := gdhs_c_christ_eps H.bdd H.vol CF M H.hCF f H.pos H.fm H.ratio H.slow ε hε
    refine ⟨C₀, ρ₀, hC₀, fun ρ hρ n x hx hxD Vol hV => ?_⟩
    obtain ⟨hT, hkm, hmass, hI⟩ := HR.design x hx hxD
    refine hI.trans ?_
    gcongr
    exact h ρ hρ _ hT _ (ENNReal.measurable_ofReal.comp (H.sm.pow_const 2)) _ Vol (ENNReal.natCast_ne_top n) _ hkm
      (HR.christ x hx hxD) (by rwa [ENNReal.ofReal_natCast] at hmass) hV

/-- The score above the threshold `ρ₀`: `1_{|ω| ≥ ρ₀} s_v²`. -/
noncomputable def sqAbove (ρ₀ : ℝ) (s : Freq d → ℝ) : Freq d → ℝ≥0∞ :=
  {ω : Freq d | ρ₀ ≤ ‖ω‖}.indicator fun ω => ENNReal.ofReal (s ω ^ 2)

lemma measurable_sqAbove {s : Freq d → ℝ} (hs : Measurable s) (ρ₀ : ℝ) : Measurable (sqAbove ρ₀ s) :=
  (ENNReal.measurable_ofReal.comp (hs.pow_const 2)).indicator (measurableSet_le measurable_const measurable_norm)

lemma sqAbove_le {s : Freq d → ℝ} {ρ₀ A γ : ℝ} (hA : 0 ≤ A)
    (hs : ∀ ω : Freq d, ρ₀ ≤ ‖ω‖ → s ω ^ 2 ≤ A * ‖ω‖ ^ (-2 * γ)) :
    ∀ ω : Freq d, 1 ≤ ‖ω‖ → sqAbove ρ₀ s ω ≤ ENNReal.ofReal (A * ‖ω‖ ^ (-2 * γ)) := by
  intro ω _
  by_cases h : ρ₀ ≤ ‖ω‖
  · simp only [sqAbove, Set.indicator_of_mem (show ω ∈ {ω : Freq d | ρ₀ ≤ ‖ω‖} from h)]
    exact ENNReal.ofReal_le_ofReal (hs ω h)
  · simp only [sqAbove, Set.indicator_of_notMem (show ω ∉ {ω : Freq d | ρ₀ ≤ ‖ω‖} from h)]
    exact bot_le

lemma sqAbove_low {s : Freq d → ℝ} {ρ₀ : ℝ} (hρ₀ : 1 ≤ ρ₀) :
    ∫⁻ ω in {ω : Freq d | ‖ω‖ < 1}, sqAbove ρ₀ s ω ≠ ∞ := by
  rw [setLIntegral_congr_fun (measurableSet_lt measurable_norm measurable_const) (g := fun _ => 0)
    (fun ω hω => ?_)]
  · simp
  · have : ω ∉ {ω : Freq d | ρ₀ ≤ ‖ω‖} := by simp only [Set.mem_ofPred_eq, not_le]; exact lt_of_lt_of_le hω hρ₀
    simp only [sqAbove, Set.indicator_of_notMem this]

/-- **The low frequencies are absorbed**: `vᵀI_Tv ≤ ½∫ 1_{|ω|≥ρ₀}s_v² dμ_T + C₁` for every design, by
`k_Tf ≤ C₀` and `∫_{|ω|<ρ₀}s_v² < ∞`. -/
theorem design_split {D : Set (Freq d)} {f s : Freq d → ℝ} {CF M : ℝ} (H : RatesPaper D f s CF M) (ρ₀ : ℝ) :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ {n : ℕ} (x : Fin n → Freq d), Function.Injective x → (∀ j, x j ∈ D) →
      ENNReal.ofReal (designInfo x f s) ≤ 2⁻¹ * ∫⁻ ω, sqAbove ρ₀ s ω
          ∂(volume.withDensity fun ω => ENNReal.ofReal (gramDens volume x f ω)) + ENNReal.ofReal C₁ := by
  have HR := H.toRatesHyp
  obtain ⟨C₀, hC₀, hch⟩ := christDens_le H.bdd CF M H.hCF
  set S := {ω : Freq d | ‖ω‖ < ρ₀}
  have hS : MeasurableSet S := measurableSet_lt measurable_norm measurable_const
  set L := ∫⁻ ω in S, ENNReal.ofReal (s ω ^ 2)
  have hL : L ≠ ∞ := H.low_ball ρ₀
  refine ⟨C₀ * L.toReal / 2, by positivity, fun x hx hxD => ?_⟩
  obtain ⟨hT, hkm, hmass, hI⟩ := HR.design x hx hxD
  set k := fun ω => ENNReal.ofReal (gramDens volume x f ω)
  set G := fun ω => ENNReal.ofReal (s ω ^ 2)
  have hGm : Measurable G := ENNReal.measurable_ofReal.comp (H.sm.pow_const 2)
  have hcompl : Sᶜ = {ω : Freq d | ρ₀ ≤ ‖ω‖} := by ext ω; simp [S]
  have hsplit : G = S.indicator G + sqAbove ρ₀ s := by
    funext ω; simp only [Pi.add_apply, sqAbove, ← hcompl]; exact (Set.indicator_self_add_compl_apply S G ω).symm
  have hk : ∀ ω, k ω ≤ ENNReal.ofReal C₀ := fun ω => (HR.christ x hx hxD ω).trans (hch f H.pos H.fm H.ratio _
    hT ω)
  have hlow : ∫⁻ ω, S.indicator G ω ∂(volume.withDensity k) ≤ ENNReal.ofReal C₀ * L := by
    refine (lintegral_withDensity_le_lintegral_mul volume hkm _).trans ?_
    calc ∫⁻ ω, (k * S.indicator G) ω ≤ ∫⁻ ω, ENNReal.ofReal C₀ * S.indicator G ω :=
          lintegral_mono fun ω => by simp only [Pi.mul_apply]; gcongr; exact hk ω
      _ = ENNReal.ofReal C₀ * L := by rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_indicator hS]
  have hsum : ∫⁻ ω, G ω ∂(volume.withDensity k) =
      ∫⁻ ω, S.indicator G ω ∂(volume.withDensity k) + ∫⁻ ω, sqAbove ρ₀ s ω ∂(volume.withDensity k) := by
    conv_lhs => rw [hsplit]
    exact lintegral_add_left (hGm.indicator hS) _
  refine hI.trans ?_
  rw [hsum, mul_add]
  have e : 2⁻¹ * (ENNReal.ofReal C₀ * L) = ENNReal.ofReal (C₀ * L.toReal / 2) := by
    rw [ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_mul hC₀, ENNReal.ofReal_toReal hL, ENNReal.ofReal_ofNat,
      ENNReal.div_eq_inv_mul]
  calc 2⁻¹ * ∫⁻ ω, S.indicator G ω ∂(volume.withDensity k) + 2⁻¹ * ∫⁻ ω, sqAbove ρ₀ s ω ∂(volume.withDensity k)
      ≤ 2⁻¹ * (ENNReal.ofReal C₀ * L) + 2⁻¹ * ∫⁻ ω, sqAbove ρ₀ s ω ∂(volume.withDensity k) := by gcongr
    _ = _ := by rw [e, add_comm]

lemma le_of_ofReal_split {a b c : ℝ} {X : ℝ≥0∞} (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h1 : ENNReal.ofReal a ≤ 2⁻¹ * X + ENNReal.ofReal c) (h2 : X ≤ ENNReal.ofReal b) : a ≤ b / 2 + c := by
  have h : ENNReal.ofReal a ≤ ENNReal.ofReal (b / 2 + c) := by
    refine h1.trans ?_
    rw [ENNReal.ofReal_add (by positivity) hc, ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_ofNat,
      ENNReal.div_eq_inv_mul]
    gcongr
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h

/-- **`gd-cor:rates`(a)**, paper form: `s_v² ≤ A|ω|^{-2γ}` for `|ω| ≥ ρ₀` (`ρ₀ ≥ 1`), `γ > d/2`: `vᵀI_Tv ≤ C` for
every design of distinct points of `D`. -/
theorem gd_cor_rates_a_paper {D : Set (Freq d)} {f s : Freq d → ℝ} {CF M : ℝ} (H : RatesPaper D f s CF M)
    {A γ ρ₀ : ℝ} (hA : 0 ≤ A) (hρ₀ : 1 ≤ ρ₀) (hγ : (finrank ℝ (Freq d) : ℝ) < 2 * γ)
    (hs : ∀ ω : Freq d, ρ₀ ≤ ‖ω‖ → s ω ^ 2 ≤ A * ‖ω‖ ^ (-2 * γ)) :
    ∃ C : ℝ, ∀ {n : ℕ} (x : Fin n → Freq d), Function.Injective x → (∀ j, x j ∈ D) → designInfo x f s ≤ C := by
  have HR := H.toRatesHyp
  obtain ⟨C, hC⟩ := design_rate_gt H.bdd H.vol CF M H.hCF f H.pos H.fm H.ratio H.slow hA hγ
    (measurable_sqAbove H.sm ρ₀) (sqAbove_le hA hs) (sqAbove_low hρ₀)
  obtain ⟨C₁, hC₁, hsp⟩ := design_split H ρ₀
  refine ⟨|C| / 2 + C₁, fun x hx hxD => ?_⟩
  obtain ⟨hT, hkm, hmass, -⟩ := HR.design x hx hxD
  exact le_of_ofReal_split (abs_nonneg C) hC₁ (hsp x hx hxD)
    ((hC _ hT _ (Nat.cast_nonneg _) _ hkm (HR.christ x hx hxD) hmass).trans
      (ENNReal.ofReal_le_ofReal (le_abs_self C)))

/-- **`gd-cor:rates`(b)**, paper form: `0 ≤ γ < d/2`: `vᵀI_Tv ≤ Cn^{1-2γ/d}` for every design of `n ≥ 1` points. -/
theorem gd_cor_rates_b_paper {D : Set (Freq d)} {f s : Freq d → ℝ} {CF M : ℝ} (H : RatesPaper D f s CF M)
    {A γ ρ₀ : ℝ} (hA : 0 ≤ A) (hρ₀ : 1 ≤ ρ₀) (hγ0 : 0 ≤ γ) (hγ : 2 * γ < finrank ℝ (Freq d))
    (hs : ∀ ω : Freq d, ρ₀ ≤ ‖ω‖ → s ω ^ 2 ≤ A * ‖ω‖ ^ (-2 * γ)) :
    ∃ C : ℝ, ∀ {n : ℕ} (x : Fin n → Freq d), 1 ≤ n → Function.Injective x → (∀ j, x j ∈ D) →
      designInfo x f s ≤ C * (n : ℝ) ^ (1 - 2 * γ / finrank ℝ (Freq d)) := by
  have HR := H.toRatesHyp
  obtain ⟨C, hC⟩ := design_rate_lt H.bdd H.vol CF M H.hCF f H.pos H.fm H.ratio H.slow hA hγ0 hγ
    (measurable_sqAbove H.sm ρ₀) (sqAbove_le hA hs) (sqAbove_low hρ₀)
  obtain ⟨C₁, hC₁, hsp⟩ := design_split H ρ₀
  refine ⟨|C| / 2 + C₁, fun {n} x hn hx hxD => ?_⟩
  obtain ⟨hT, hkm, hmass, -⟩ := HR.design x hx hxD
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hd : 0 < (finrank ℝ (Freq d) : ℝ) := Nat.cast_pos.2 finrank_pos
  have hp0 : 0 ≤ 1 - 2 * γ / finrank ℝ (Freq d) := by
    rw [sub_nonneg, div_le_one hd]; linarith
  have hp : 1 ≤ (n : ℝ) ^ (1 - 2 * γ / finrank ℝ (Freq d)) := Real.one_le_rpow hn1 hp0
  have := le_of_ofReal_split (mul_nonneg (abs_nonneg C) (by positivity)) hC₁ (hsp x hx hxD)
    ((hC _ hT _ hn1 _ hkm (HR.christ x hx hxD) hmass).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))))
  nlinarith [abs_nonneg C]

/-- **`gd-cor:rates`(b), sharp constant**, paper form (threshold `ρ₀`): every `K'` above
`|D̄|A|S^{d-1}|/{2(2π)^d(d-2γ)}((2π)^d/(|D̄||B₁|))^{1-2γ/d}` bounds `vᵀI_Tv/n^{1-2γ/d}` for all large `n`. -/
theorem gd_cor_rates_b_sharp_paper {D : Set (Freq d)} {f s : Freq d → ℝ} {CF M : ℝ} (H : RatesPaper D f s CF M)
    {A A₁ γ ρ₀ : ℝ} (hA : 0 ≤ A) (hA₁ : 0 ≤ A₁) (hρ₀ : 1 ≤ ρ₀) (hγ0 : 0 ≤ γ) (hγ : 2 * γ < finrank ℝ (Freq d))
    (hs : ∀ ω : Freq d, ρ₀ ≤ ‖ω‖ → s ω ^ 2 ≤ A₁ * ‖ω‖ ^ (-2 * γ))
    (hsη : ∀ η > 0, ∃ ρ₁ : ℝ, ∀ ω : Freq d, ρ₁ ≤ ‖ω‖ → s ω ^ 2 ≤ (A + η) * ‖ω‖ ^ (-2 * γ)) (K' : ℝ)
    (hK' : (volume (closure D)).toReal * A * (finrank ℝ (Freq d) * volume.real (ball (0 : Freq d) 1)) /
        (2 * (2 * π) ^ finrank ℝ (Freq d) * ((finrank ℝ (Freq d) : ℝ) - 2 * γ)) *
        ((2 * π) ^ finrank ℝ (Freq d) / ((volume (closure D)).toReal * volume.real (ball (0 : Freq d) 1))) ^
          (1 - 2 * γ / finrank ℝ (Freq d)) < K') :
    ∃ N : ℕ, ∀ {n : ℕ} (x : Fin n → Freq d), N ≤ n → Function.Injective x → (∀ j, x j ∈ D) →
      designInfo x f s ≤ K' * (n : ℝ) ^ (1 - 2 * γ / finrank ℝ (Freq d)) := by
  have HR := H.toRatesHyp
  set dd := finrank ℝ (Freq d)
  set K0 := (volume (closure D)).toReal * A * (dd * volume.real (ball (0 : Freq d) 1)) /
        (2 * (2 * π) ^ dd * ((dd : ℝ) - 2 * γ)) *
        ((2 * π) ^ dd / ((volume (closure D)).toReal * volume.real (ball (0 : Freq d) 1))) ^ (1 - 2 * γ / dd)
  set Km := (K0 + K') / 2
  have hKm1 : K0 < Km := by simp only [Km]; linarith
  have hKm2 : Km < K' := by simp only [Km]; linarith
  set c₀ := (volume (closure D)).toReal / (2 * π) ^ dd
  have hP : 0 < (2 * π) ^ dd := by positivity
  have hB := ball_real_pos (V := Freq d)
  have hK2 : c₀ * A * (dd * volume.real (ball (0 : Freq d) 1) / ((dd : ℝ) - 2 * γ)) *
      (1 / (c₀ * volume.real (ball (0 : Freq d) 1))) ^ (1 - 2 * γ / dd) < 2 * Km := by
    have e1 : 1 / (c₀ * volume.real (ball (0 : Freq d) 1)) =
        (2 * π) ^ dd / ((volume (closure D)).toReal * volume.real (ball (0 : Freq d) 1)) := by
      simp only [c₀]; field_simp
    rw [e1]
    have e2 : c₀ * A * (dd * volume.real (ball (0 : Freq d) 1) / ((dd : ℝ) - 2 * γ)) =
        2 * ((volume (closure D)).toReal * A * (dd * volume.real (ball (0 : Freq d) 1)) /
          (2 * (2 * π) ^ dd * ((dd : ℝ) - 2 * γ))) := by
      simp only [c₀]; field_simp
    rw [e2, mul_assoc]; linarith
  obtain ⟨N, hN⟩ := design_rate_lt_sharp H.bdd H.vol CF M H.hCF f H.pos H.fm H.ratio H.slow hA hγ0 hγ
    (measurable_sqAbove H.sm ρ₀) (sqAbove_le hA₁ hs)
    (fun η hη => let ⟨ρ₁, h⟩ := hsη η hη; ⟨max ρ₁ ρ₀, fun ω hω => by
      have h1 : ρ₀ ≤ ‖ω‖ := (le_max_right _ _).trans hω
      simp only [sqAbove, Set.indicator_of_mem (show ω ∈ {ω : Freq d | ρ₀ ≤ ‖ω‖} from h1)]
      exact ENNReal.ofReal_le_ofReal (h ω ((le_max_left _ _).trans hω))⟩)
    (sqAbove_low hρ₀) (2 * Km) hK2
  obtain ⟨C₁, hC₁, hsp⟩ := design_split H ρ₀
  have hK0 : 0 ≤ K0 := by
    have : 0 < (dd : ℝ) - 2 * γ := by linarith
    have := H.vol
    positivity
  have hd : 0 < (dd : ℝ) := Nat.cast_pos.2 finrank_pos
  have hp : 0 < 1 - 2 * γ / dd := by rw [sub_pos, div_lt_one hd]; exact hγ
  obtain ⟨N2, hN2⟩ := Filter.eventually_atTop.1
    ((tendsto_rpow_atTop hp).eventually_ge_atTop (C₁ / (K' - Km)))
  refine ⟨max ⌈N⌉₊ ⌈max N2 1⌉₊, fun {n} x hn hx hxD => ?_⟩
  obtain ⟨hT, hkm, hmass, -⟩ := HR.design x hx hxD
  have hNn : N ≤ (n : ℝ) := (Nat.le_ceil N).trans (by exact_mod_cast (le_max_left _ _).trans hn)
  have hN2n : max N2 1 ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hn)
  have hpn : 0 ≤ (n : ℝ) ^ (1 - 2 * γ / dd) := by positivity
  have h1 := le_of_ofReal_split (mul_nonneg (by linarith) hpn) hC₁ (hsp x hx hxD)
    (hN n hNn _ hT _ hkm (HR.christ x hx hxD) hmass)
  have h2 := hN2 n ((le_max_left _ _).trans hN2n)
  rw [div_le_iff₀ (by linarith)] at h2
  nlinarith

/-- **`gd-cor:rates`(c)**, paper form (threshold `ρ₀`): `s_v² ≤ A|ω|^{-d}` beyond `ρ₀`: every `K'` above
`|D̄|A|S^{d-1}|/{2d(2π)^d}` bounds `vᵀI_Tv/log n` for all large `n`. -/
theorem gd_cor_rates_c_paper {D : Set (Freq d)} {f s : Freq d → ℝ} {CF M : ℝ} (H : RatesPaper D f s CF M)
    {A ρ₀ : ℝ} (hA : 0 ≤ A) (hρ₀ : 1 ≤ ρ₀)
    (hs : ∀ ω : Freq d, ρ₀ ≤ ‖ω‖ → s ω ^ 2 ≤ A * ‖ω‖ ^ (-(finrank ℝ (Freq d) : ℝ))) (K' : ℝ)
    (hK' : (volume (closure D)).toReal * A * (finrank ℝ (Freq d) * volume.real (ball (0 : Freq d) 1)) /
        (2 * finrank ℝ (Freq d) * (2 * π) ^ finrank ℝ (Freq d)) < K') :
    ∃ N : ℕ, ∀ {n : ℕ} (x : Fin n → Freq d), N ≤ n → Function.Injective x → (∀ j, x j ∈ D) →
      designInfo x f s ≤ K' * Real.log n := by
  have HR := H.toRatesHyp
  set dd := finrank ℝ (Freq d)
  set K0 := (volume (closure D)).toReal * A * (dd * volume.real (ball (0 : Freq d) 1)) /
        (2 * dd * (2 * π) ^ dd)
  set Km := (K0 + K') / 2
  have hKm1 : K0 < Km := by simp only [Km]; linarith
  have hKm2 : Km < K' := by simp only [Km]; linarith
  have hP : 0 < (2 * π) ^ dd := by positivity
  have hd : 0 < (dd : ℝ) := Nat.cast_pos.2 finrank_pos
  have hK2 : (volume (closure D)).toReal / (2 * π) ^ dd * A * volume.real (ball (0 : Freq d) 1) < 2 * Km := by
    have e : (volume (closure D)).toReal / (2 * π) ^ dd * A * volume.real (ball (0 : Freq d) 1) = 2 * K0 := by
      simp only [K0]; field_simp
    rw [e]; linarith
  have hs' : ∀ ω : Freq d, ρ₀ ≤ ‖ω‖ → s ω ^ 2 ≤ A * ‖ω‖ ^ (-2 * ((dd : ℝ) / 2)) := by
    intro ω hω; rw [show -2 * ((dd : ℝ) / 2) = -(dd : ℝ) by ring]; exact hs ω hω
  obtain ⟨N, hN⟩ := design_rate_eq H.bdd H.vol CF M H.hCF f H.pos H.fm H.ratio H.slow hA
    (measurable_sqAbove H.sm ρ₀) (fun ω hω => by
      have := sqAbove_le hA hs' ω hω
      rwa [show -2 * ((dd : ℝ) / 2) = -(dd : ℝ) by ring] at this)
    (sqAbove_low hρ₀) (2 * Km) hK2
  obtain ⟨C₁, hC₁, hsp⟩ := design_split H ρ₀
  have hK0 : 0 ≤ K0 := by have := H.vol; have := ball_real_pos (V := Freq d); positivity
  obtain ⟨N2, hN2⟩ := Filter.eventually_atTop.1
    (Real.tendsto_log_atTop.eventually_ge_atTop (C₁ / (K' - Km)))
  refine ⟨max ⌈N⌉₊ (max ⌈N2⌉₊ 1), fun {n} x hn hx hxD => ?_⟩
  obtain ⟨hT, hkm, hmass, -⟩ := HR.design x hx hxD
  have hNn : N ≤ (n : ℝ) := (Nat.le_ceil N).trans (by exact_mod_cast (le_max_left _ _).trans hn)
  have hN2n : N2 ≤ (n : ℝ) := (Nat.le_ceil _).trans
    (by exact_mod_cast (le_max_left _ _).trans ((le_max_right _ _).trans hn))
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  have hl : 0 ≤ Real.log n := Real.log_nonneg hn1
  have h1 := le_of_ofReal_split (mul_nonneg (by linarith) hl) hC₁ (hsp x hx hxD)
    (hN n hNn _ hT _ hkm (HR.christ x hx hxD) hmass)
  have h2 := hN2 n hN2n
  rw [div_le_iff₀ (by linarith)] at h2
  nlinarith

end MLEJets.Partials19c
