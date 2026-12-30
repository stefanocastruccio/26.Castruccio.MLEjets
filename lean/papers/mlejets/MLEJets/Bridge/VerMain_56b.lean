import MLEJets.Bridge.VerCore_56b
import GaussianLean.Lattice.Peetre

/-!
# `verify_core_56b`: (F1)-(F5), (E), (N) at every base point; see `VerCore_56b.lean`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace MLEJets.Verify56b

open MeasureTheory Filter Topology Set GaussianLean MLEJets.Wendland MLEJets.TrSigmaR55e Metric
open scoped ENNReal ComplexConjugate

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

lemma sigma_mono_56b {f₀ : E → ℝ} (hf0 : ∀ ω, 0 ≤ f₀ ω) {n : ℕ} (t : Fin n → E) {g h : E → ℝ}
    (hgh : ∀ ω, |g ω| ≤ h ω) : sigmaG_55e f₀ 0 t g 0 ≤ sigmaG_55e f₀ 0 t h 0 := by
  refine iSup₂_mono fun c _ => ENNReal.rpow_le_rpow ?_ (by norm_num)
  rw [gNorm_56b, gNorm_56b]
  refine lintegral_mono fun ω => ENNReal.ofReal_le_ofReal ?_
  rw [mul_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (sq_nonneg _) (hf0 ω))
  rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hgh ω) 2

/-- The band and tail facts of the truncated case for a density `f₁` with `f₁ ≤ Cf(1+|ω|)^{-2β₀}`, `ϰ₁ ≤ n^{C₁}`. -/
theorem tails_56b {β₀ : ℝ} (hβ : (d : ℝ) < 2 * β₀) (Cf C₁ : ℝ) : ∃ C₂ : ℝ, ∀ n : ℕ, 2 ≤ n → ∀ (t : Fin n → E) (f₁ g : E → ℝ),
    Measurable f₁ → Measurable g → (∀ ω, 0 ≤ f₁ ω) → (∀ ω, f₁ ω ≤ Cf * (1 + ‖ω‖) ^ (-(2 * β₀))) →
    varkappa_55e f₁ 0 t ≤ ENNReal.ofReal ((n : ℝ) ^ C₁) →
    (∀ ω, |g ω| ≤ (n : ℝ) ^ (4 : ℝ) * (1 + ‖ω‖) ^ ((2 * β₀ - d) / 4)) →
      varkappa_55e f₁ 0 t * ∫⁻ ω in {ω | (n : ℝ) ^ C₂ < ‖ω‖}, ENNReal.ofReal (g ω ^ 2 * f₁ ω) ≤
        ENNReal.ofReal ((n : ℝ) ^ (-(1 : ℝ))) ∧
      ∫⁻ ω in {ω | (n : ℝ) ^ C₂ < ‖ω‖}, ENNReal.ofReal (g ω ^ 2) ∂(muT_55e f₁ 0 t) ≤
        ENNReal.ofReal ((n : ℝ) ^ (-(1 : ℝ))) := by
  obtain ⟨C₂, h⟩ := truncation_55e (d := d) (β₀ := β₀) (δ := (2 * β₀ - d) / 2) (by linarith) Cf C₁ 1 4
  exact ⟨C₂, fun n hn t f₁ g h1 h2 h3 h4 h5 h6 => h ((2 * β₀ - d) / 4) (by linarith) n hn t 0 f₁ g h1 h2 h3 h4 h5 h6⟩

/-- `W^κ ≤ exp(1 + |C₂|Cκ)` for `|ω| ≤ n^{C₂}`. -/
lemma band_56b {κ : ℕ → ℝ} (hκ0 : ∀ n, 0 ≤ κ n) (hκt : Tendsto κ atTop (𝓝 0)) {Cκ : ℝ}
    (hκl : ∀ᶠ n in atTop, κ n * Real.log n ≤ Cκ) (C₂ : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ ω : E, ‖ω‖ ≤ (n : ℝ) ^ C₂ → (1 + ‖ω‖) ^ κ n ≤ Real.exp (1 + |C₂| * Cκ) := by
  filter_upwards [hκl, hκt.eventually (gt_mem_nhds one_pos), eventually_ge_atTop 1] with n h1 h2 h3 ω hω
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast h3
  have hn0 : (0 : ℝ) < n := by linarith
  have h4 : (n : ℝ) ^ C₂ ≤ (n : ℝ) ^ |C₂| := Real.rpow_le_rpow_of_exponent_le hn1 (le_abs_self _)
  have h5 : 1 ≤ (n : ℝ) ^ |C₂| := Real.one_le_rpow hn1 (abs_nonneg _)
  have hW : 1 + ‖ω‖ ≤ 2 * (n : ℝ) ^ |C₂| := by linarith
  have hW1 : 1 ≤ 1 + ‖ω‖ := by linarith [norm_nonneg ω]
  rw [Real.rpow_def_of_pos (by linarith)]
  refine Real.exp_le_exp.2 ?_
  have h6 : Real.log (1 + ‖ω‖) ≤ Real.log 2 + |C₂| * Real.log n := by
    calc _ ≤ Real.log (2 * (n : ℝ) ^ |C₂|) := Real.log_le_log (by linarith) hW
      _ = _ := by rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow hn0]
  have hl2 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  calc Real.log (1 + ‖ω‖) * κ n ≤ (Real.log 2 + |C₂| * Real.log n) * κ n := mul_le_mul_of_nonneg_right h6 (hκ0 n)
    _ = Real.log 2 * κ n + |C₂| * (κ n * Real.log n) := by ring
    _ ≤ 1 * 1 + |C₂| * Cκ := by
        refine add_le_add (mul_le_mul hl2 h2.le (hκ0 n) zero_le_one) (mul_le_mul_of_nonneg_left h1 (abs_nonneg _))
    _ = _ := by ring

/-- Growth of the envelopes: `M ≤ n²(1+|ω|)^{κ̄/2}` eventually. -/
lemma growth_56b {κ : ℕ → ℝ} (hκt : Tendsto κ atTop (𝓝 0)) {kb : ℝ} (hkb : 0 < kb) (Cs Cm : ℝ) (hCs : 0 ≤ Cs)
    (hCm : 0 ≤ Cm) {Δ : ℕ → Fin q → ℝ} (hΔ0 : ∀ᶠ n in atTop, ∀ a, 0 < Δ n a) (hΔt : ∀ a, Tendsto (fun n => Δ n a) atTop (𝓝 0))
    {m : ℕ → Fin q → E → ℝ} (hm0 : ∀ n a ω, 0 ≤ m n a ω)
    (hmg : ∀ᶠ n : ℕ in atTop, ∀ a ω, m n a ω ≤ Cm * (1 + Real.log n + Real.log (1 + ‖ω‖))) :
    ∀ᶠ n : ℕ in atTop, ∀ a (ω : E), Cs * (Δ n a * m n a ω * (1 + ‖ω‖) ^ κ n) ≤ (n : ℝ) ^ 2 * (1 + ‖ω‖) ^ (kb / 2) := by
  have hΔ1 : ∀ᶠ n in atTop, ∀ a, Δ n a ≤ 1 := by
    rw [eventually_all]; exact fun a => (hΔt a).eventually (Iic_mem_nhds one_pos)
  set s := kb / 4
  have hs : 0 < s := by positivity
  filter_upwards [hΔ0, hΔ1, hmg, hκt.eventually (gt_mem_nhds hs), eventually_ge_atTop 1,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (Cs * Cm * (1 + 1 / s))] with n h1 h2 h3 h4 h5 h6 a ω
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast h5
  set W := 1 + ‖ω‖
  have hW : 1 ≤ W := by simp only [W]; linarith [norm_nonneg ω]
  have hW0 : 0 < W := by linarith
  have hWs : 1 ≤ W ^ s := Real.one_le_rpow hW hs.le
  have hlogn : 1 + Real.log n ≤ n := by have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < n); linarith
  have hlogW : Real.log W ≤ W ^ s / s := Real.log_le_rpow_div hW0.le hs
  have h7 : 1 + Real.log n + Real.log W ≤ n * ((1 + 1 / s) * W ^ s) := by
    calc _ ≤ n + W ^ s / s := add_le_add hlogn hlogW
      _ ≤ n * W ^ s + n * (W ^ s / s) := by
          refine add_le_add (le_mul_of_one_le_right (by linarith) hWs) (le_mul_of_one_le_left (by positivity) hn1)
      _ = _ := by ring
  have h8 : Δ n a * m n a ω ≤ 1 * (Cm * (n * ((1 + 1 / s) * W ^ s))) :=
    mul_le_mul (h2 a) ((h3 a ω).trans (mul_le_mul_of_nonneg_left h7 hCm)) (hm0 n a ω) zero_le_one
  have h9 : W ^ κ n ≤ W ^ s := Real.rpow_le_rpow_of_exponent_le hW h4.le
  calc Cs * (Δ n a * m n a ω * W ^ κ n) ≤ Cs * (1 * (Cm * (n * ((1 + 1 / s) * W ^ s))) * W ^ s) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul h8 h9 (by positivity) (by positivity)) hCs
    _ = (Cs * Cm * (1 + 1 / s)) * n * (W ^ s * W ^ s) := by ring
    _ ≤ n * n * (W ^ s * W ^ s) := by gcongr
    _ = _ := by rw [← Real.rpow_add hW0]; simp only [s]; ring_nf

set_option maxHeartbeats 2000000 in
/-- **(F1)-(F5), (E), (N) at every base point `(ϑ₀,b)`, `b ∈ H_∘`**; see the module docstring of `VerCore_56b`. -/
theorem verify_core_56b [Nontrivial E] {D : Set E} (hD : Bornology.IsBounded D) {f₀ : E → ℝ} (hfm : Measurable f₀)
    (hfe : ∀ ω, f₀ (-ω) = f₀ ω) {β₀ c0 C0 : ℝ} (hβ : (d : ℝ) < 2 * β₀) (hc0 : 0 < c0)
    (hlo : ∀ ω, c0 * (1 + ‖ω‖) ^ (-(2 * β₀)) ≤ f₀ ω) (hhi : ∀ ω, f₀ ω ≤ C0 * (1 + ‖ω‖) ^ (-(2 * β₀)))
    {t : ∀ n : ℕ, Fin n → E} (ht : ∀ n, Function.Injective (t n)) (htD : ∀ n j, t n j ∈ D)
    {Λ : ℕ → (Fin q → ℝ) → N → E → ℝ} {l0 : N → E → ℝ} {𝒰 : ℕ → Set (Fin q → ℝ)} {H' Hc : Set N}
    (h𝒰 : ∀ n, IsOpen (𝒰 n)) (hH' : IsOpen H') (hHc : Hc ⊆ H')
    (hballs : ∀ T, ∀ᶠ n in atTop, closedBall (0 : Fin q → ℝ) T ⊆ 𝒰 n)
    (hΛm : ∀ n, ∀ u ∈ 𝒰 n, ∀ η ∈ Hc, Measurable (Λ n u η)) (hlm : ∀ b ∈ Hc, Measurable (l0 b))
    (hC2 : ∀ n ω, ContDiffOn ℝ 2 (fun p : (Fin q → ℝ) × N => Λ n p.1 p.2 ω) (𝒰 n ×ˢ H'))
    {K C γ' γ'' : ℝ} (hK : 0 ≤ K) (hC : 1 ≤ C) (hγ' : 0 ≤ γ') (hl0 : ∀ b ∈ Hc, ∀ ω, |l0 b ω| ≤ K)
    {Δ : ℕ → Fin q → ℝ} {m : ℕ → Fin q → E → ℝ} (hΔ0 : ∀ᶠ n in atTop, ∀ a, 0 < Δ n a)
    (hΔt : ∀ a, Tendsto (fun n => Δ n a) atTop (𝓝 0)) (hm0 : ∀ n a ω, 0 ≤ m n a ω) (hmm : ∀ n a, Measurable (m n a))
    {κ : ℕ → ℝ} (hκ0 : ∀ n, 0 ≤ κ n) (hκt : Tendsto κ atTop (𝓝 0)) (hκl : ∃ Cκ, ∀ᶠ n in atTop, κ n * Real.log n ≤ Cκ)
    (hκγ : ∀ᶠ n in atTop, κ n ≤ γ' - γ'')
    (hV : ∀ᶠ n in atTop, LogV2_56b (Λ n) (𝒰 n) Hc (Δ n) (m n) K (κ n) C γ')
    (hV2 : ∃ C2, ∀ᶠ n in atTop, ∀ a, ∫⁻ ω, ENNReal.ofReal ((Δ n a * m n a ω) ^ 2) ∂(muT_55e f₀ 0 (t n)) ≤ ENNReal.ofReal C2)
    (hV4 : ∀ a, Tendsto (fun n => ∫⁻ ω, ENNReal.ofReal ((Δ n a * m n a ω) ^ 4) ∂(muT_55e f₀ 0 (t n))) atTop (𝓝 0))
    (hcase : ((∀ n, κ n = 0) ∧ ∀ a, ∀ ε > 0, ∀ᶠ n in atTop, ∀ ω, Δ n a * m n a ω ≤ ε) ∨
      ((∃ C₁ : ℝ, ∀ᶠ n : ℕ in atTop, varkappa_55e f₀ 0 (t n) ≤ ENNReal.ofReal ((n : ℝ) ^ C₁)) ∧
        (∃ Cm : ℝ, 0 ≤ Cm ∧ ∀ᶠ n : ℕ in atTop, ∀ a ω, m n a ω ≤ Cm * (1 + Real.log n + Real.log (1 + ‖ω‖))) ∧
        ∀ a (A : ℝ), ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ ω, ‖ω‖ ≤ (n : ℝ) ^ A → Δ n a * m n a ω ≤ ε))
    {Cs : ℝ} (hCs : csOf_56b K C ≤ Cs) :
    ∃ c₁ C₁ C₄ C₅ : ℝ, 0 < c₁ ∧ ∀ b ∈ Hc,
      let fb : E → ℝ := fun ω => f₀ ω * Real.exp (l0 b ω)
      let r : ℕ → (Fin q → ℝ) → N → E → ℝ := fun n u η ω => Real.exp (Λ n u η ω - l0 b ω) - 1
      let M : ℕ → Fin q → E → ℝ := fun n a ω => Cs * (Δ n a * m n a ω * (1 + ‖ω‖) ^ κ n)
      F1_56b fb t r 𝒰 Hc c₁ C₁ ∧ F2_56b fb t r Hc ∧ F3_56b fb t ∧ F4_56b fb t M C₄ ∧ F5_56b fb t C₅ ∧
        E_56b r 𝒰 Hc H' M ∧ N_56b r 𝒰 Hc M γ'' C₅ := by
  have hC0pos : 0 < C0 := by
    have h := (hlo 0).trans (hhi 0)
    simp only [norm_zero, add_zero, Real.one_rpow, mul_one] at h; linarith
  have hpos : ∀ ω, 0 < f₀ ω := fun ω => lt_of_lt_of_le (by positivity) (hlo ω)
  have hI : Integrable f₀ := MLEJets.TrSigmaR53y.integrable_of_powBound_53y hβ hfm (fun ω => (hpos ω).le) hhi
  have hCs1 : 1 ≤ Cs := (le_max_left _ _).trans hCs
  have hCs0 : 0 ≤ Cs := by linarith
  set G := Real.exp (2 * K) with hGdef
  have hG1 : 1 ≤ G := Real.one_le_exp (by linarith)
  have hG0 : 0 < G := by linarith
  -- base densities
  have hbase : ∀ b ∈ Hc, Measurable (fun ω => f₀ ω * Real.exp (l0 b ω)) ∧ (∀ ω, 0 < f₀ ω * Real.exp (l0 b ω)) ∧
      (∀ ω, Real.exp (-K) * f₀ ω ≤ f₀ ω * Real.exp (l0 b ω)) ∧ (∀ ω, f₀ ω * Real.exp (l0 b ω) ≤ Real.exp K * f₀ ω) :=
    fun b hb => ⟨hfm.mul (hlm b hb).exp, fun ω => mul_pos (hpos ω) (Real.exp_pos _), fun ω => by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (abs_le.1 (hl0 b hb ω)).1) (hpos ω).le, fun ω => by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (abs_le.1 (hl0 b hb ω)).2) (hpos ω).le⟩
  have hratio : Real.exp K / Real.exp (-K) = G := by rw [← Real.exp_sub]; congr 1; ring
  have hmu : ∀ b ∈ Hc, ∀ n, varkappa_55e (fun ω => f₀ ω * Real.exp (l0 b ω)) 0 (t n) ≤
        ENNReal.ofReal (Real.exp K) * varkappa_55e f₀ 0 (t n) ∧
      muT_55e (fun ω => f₀ ω * Real.exp (l0 b ω)) 0 (t n) ≤ ENNReal.ofReal G • muT_55e f₀ 0 (t n) := fun b hb n => by
    obtain ⟨h1, h2, h3, h4⟩ := hbase b hb
    have h := base_mono_56b hfm h1 (fun ω => (hpos ω).le) (Real.exp_pos (-K)) (Real.exp_pos K).le h3 h4 (t n)
    rwa [hratio, ← Real.exp_neg, neg_neg] at h
  have hint : ∀ b ∈ Hc, ∀ n, ∀ g : E → ℝ≥0∞, ∀ S : Set E,
      ∫⁻ ω in S, g ω ∂(muT_55e (fun ω => f₀ ω * Real.exp (l0 b ω)) 0 (t n)) ≤
        ENNReal.ofReal G * ∫⁻ ω in S, g ω ∂(muT_55e f₀ 0 (t n)) := fun b hb n g S => by
    refine (lintegral_mono' (Measure.restrict_mono le_rfl (hmu b hb n).2) le_rfl).trans ?_
    rw [Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul]
  have hint' : ∀ b ∈ Hc, ∀ n, ∀ g : E → ℝ≥0∞, ∫⁻ ω, g ω ∂(muT_55e (fun ω => f₀ ω * Real.exp (l0 b ω)) 0 (t n)) ≤
        ENNReal.ofReal G * ∫⁻ ω, g ω ∂(muT_55e f₀ 0 (t n)) := fun b hb n g => by
    simpa using hint b hb n g univ
  -- density bound
  obtain ⟨Cd, hCd0, hCd⟩ := dens_56b hD (C0 / c0) |2 * β₀| (by positivity)
  have hdens : ∀ n ω, ENNReal.ofReal (f₀ ω) * christK_55e f₀ 0 (t n) ω ≤ ENNReal.ofReal Cd := fun n ω =>
    hCd f₀ hfm hI hpos hfe (fun ω ζ => by
      have := peetre_upper_abs hc0 hlo hhi ω (ω - ζ); rwa [sub_sub_cancel] at this) (ht n) (htD n) ω
  have hmuD : ∀ n (g : E → ℝ≥0∞), Measurable g → ∀ S, MeasurableSet S →
      ∫⁻ ω in S, g ω ∂(muT_55e f₀ 0 (t n)) ≤ ENNReal.ofReal Cd * ∫⁻ ω in S, g ω := fun n g hg S hS => by
    rw [muT_eq_56b hfm, setLIntegral_withDensity_eq_setLIntegral_mul volume
      (f := fun ω => ENNReal.ofReal (f₀ ω) * christK_55e f₀ 0 (t n) ω) ((by fun_prop : Measurable fun ω => ENNReal.ofReal (f₀ ω)).mul measurable_christK_55e) hg hS,
      ← lintegral_const_mul _ hg]
    exact lintegral_mono fun ω => mul_le_mul_left (hdens n ω) _
  set C₅ := max (G * (Cd * volume.real (ball (0 : E) 1))) (max (G * Cd) Cs)
  -- pointwise bounds
  have hpt := fun b (hb : b ∈ Hc) => (hV.and (hΔ0.and hκγ)).mono fun n hn =>
    pointwise_56b (h𝒰 n) hH' hHc (hC2 n) (fun a => (hn.2.1 a).le) (hm0 n) hK (hκ0 n) hC hγ' hn.2.2 hn.1 (hl0 b hb) hCs
  have hMm : ∀ n a, Measurable fun ω : E => Cs * (Δ n a * m n a ω * (1 + ‖ω‖) ^ κ n) := fun n a => by
    have := hmm n a; fun_prop
  -- facts common to both cases
  have common : ∀ C₄ : ℝ, (∀ᶠ n in atTop, ∀ a, ∫⁻ ω, ENNReal.ofReal ((Cs * (Δ n a * m n a ω * (1 + ‖ω‖) ^ κ n)) ^ 2)
        ∂(muT_55e f₀ 0 (t n)) ≤ ENNReal.ofReal C₄) →
      (∀ a, Tendsto (fun n => ∫⁻ ω, ENNReal.ofReal ((Cs * (Δ n a * m n a ω * (1 + ‖ω‖) ^ κ n)) ^ 4)
        ∂(muT_55e f₀ 0 (t n))) atTop (𝓝 0)) →
      (∀ a (A ε : ℝ), 0 < ε → ∀ᶠ n in atTop, ∀ ω : E, ‖ω‖ ≤ A → Cs * (Δ n a * m n a ω * (1 + ‖ω‖) ^ κ n) ≤ ε) →
      ∀ b ∈ Hc, F3_56b (fun ω => f₀ ω * Real.exp (l0 b ω)) t ∧
        F4_56b (fun ω => f₀ ω * Real.exp (l0 b ω)) t (fun n a ω => Cs * (Δ n a * m n a ω * (1 + ‖ω‖) ^ κ n)) (G * C₄) ∧
        F5_56b (fun ω => f₀ ω * Real.exp (l0 b ω)) t C₅ ∧
        E_56b (fun n u η ω => Real.exp (Λ n u η ω - l0 b ω) - 1) 𝒰 Hc H'
          (fun n a ω => Cs * (Δ n a * m n a ω * (1 + ‖ω‖) ^ κ n)) ∧
        N_56b (fun n u η ω => Real.exp (Λ n u η ω - l0 b ω) - 1) 𝒰 Hc
          (fun n a ω => Cs * (Δ n a * m n a ω * (1 + ‖ω‖) ^ κ n)) γ'' C₅ := by
    intro C₄ hM2 hM4 hMs b hb
    obtain ⟨hbm, hbpos, hblo, hbhi⟩ := hbase b hb
    have hbI : Integrable fun ω => f₀ ω * Real.exp (l0 b ω) := by
      refine (hI.const_mul (Real.exp K)).mono' hbm.aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
      rw [Real.norm_eq_abs, abs_of_pos (hbpos ω)]; exact hbhi ω
    refine ⟨fun n A hA g hg => ⟨?_, ?_⟩, ⟨?_, ?_, fun a => ?_, hMs⟩, fun n A hA g hg => ⟨fun B hB => ?_, ?_⟩, ?_, ?_⟩
    · exact bessel_56b hbm hbI (fun ω => (hbpos ω).le) (t n) hA (h := fun ω => g ω ^ 2) (by fun_prop) (fun ω => sq_nonneg _)
    · exact bessel_56b hbm hbI (fun ω => (hbpos ω).le) (t n) hA (h := fun ω => |g ω|) (by fun_prop) (fun ω => abs_nonneg _)
    · filter_upwards [hΔ0] with n hn a ω
      have := (hn a).le; have := hm0 n a ω; positivity
    · filter_upwards [hM2] with n hn a
      refine (hint' b hb n _).trans ?_
      rw [ENNReal.ofReal_mul hG0.le]; exact mul_le_mul_right (hn a) _
    · have h := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal G) (hM4 a) (Or.inr ENNReal.ofReal_ne_top)
      rw [mul_zero] at h
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => bot_le) fun n => hint' b hb n _
    · have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 (by simpa using (by linarith : (0 : ℝ) ≤ A)))
      refine (hint b hb n _ _).trans ((mul_le_mul_right (hmuD n _ (by fun_prop) _ measurableSet_closedBall) _).trans ?_)
      have h1 : ∫⁻ ω in closedBall (0 : E) A, ENNReal.ofReal |g ω| ≤
          ENNReal.ofReal B * ENNReal.ofReal (A ^ d * volume.real (ball (0 : E) 1)) := by
        refine (setLIntegral_mono (g := fun _ => ENNReal.ofReal B) measurable_const fun ω hω =>
          ENNReal.ofReal_le_ofReal (hB ω (by simpa using hω))).trans ?_
        rw [setLIntegral_const, Measure.addHaar_closedBall volume 0 (by linarith : (0 : ℝ) ≤ A), finrank_euclideanSpace_fin,
          ENNReal.ofReal_mul (by positivity), ofReal_measureReal measure_ball_lt_top.ne]
      refine (mul_le_mul_right (mul_le_mul_right h1 _) _).trans ?_
      rw [← ENNReal.ofReal_mul hB0, ← ENNReal.ofReal_mul hCd0, ← ENNReal.ofReal_mul hG0.le]
      refine ENNReal.ofReal_le_ofReal ?_
      calc G * (Cd * (B * (A ^ d * volume.real (ball (0 : E) 1)))) =
            G * (Cd * volume.real (ball (0 : E) 1)) * A ^ d * B := by ring
        _ ≤ C₅ * A ^ d * B := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) hB0
    · refine (hint b hb n _ _).trans ((mul_le_mul_right (hmuD n _ (by fun_prop) _ measurableSet_closedBall.compl) _).trans ?_)
      rw [← mul_assoc, ← ENNReal.ofReal_mul hG0.le]
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal ((le_max_left _ _).trans (le_max_right _ _))) _
    · filter_upwards [hpt b hb] with n hn
      exact ⟨hn.1, fun u hu η hη ω => ⟨(hn.2 u hu η hη ω).2.2.1, (hn.2 u hu η hη ω).2.2.2.1⟩⟩
    · filter_upwards [hpt b hb] with n hn u hu η hη ω
      obtain ⟨-, -, -, -, h5, h6, h7⟩ := hn.2 u hu η hη ω
      have hCC : Cs ≤ C₅ := (le_max_right _ _).trans (le_max_right _ _)
      have hw : 0 ≤ (1 + ‖ω‖) ^ (-γ'') := by positivity
      exact ⟨h5.trans (mul_le_mul_of_nonneg_right hCC hw), h6, h7.trans (mul_le_mul_of_nonneg_right hCC hw)⟩
  rcases hcase with ⟨hκz, hsm⟩ | ⟨⟨C₁, hvk⟩, ⟨Cm, hCm, hmg⟩, hsm⟩
  · -- bounded case
    have hMz : ∀ n a (ω : E), Cs * (Δ n a * m n a ω * (1 + ‖ω‖) ^ κ n) = Cs * (Δ n a * m n a ω) := fun n a ω => by
      rw [hκz n, Real.rpow_zero, mul_one]
    have hsm' : ∀ a (ε : ℝ), 0 < ε → ∀ᶠ n in atTop, ∀ ω : E, Cs * (Δ n a * m n a ω * (1 + ‖ω‖) ^ κ n) ≤ ε := by
      intro a ε hε
      filter_upwards [hsm a (ε / Cs) (div_pos hε (by linarith))] with n hn ω
      rw [hMz]
      calc _ ≤ Cs * (ε / Cs) := mul_le_mul_of_nonneg_left (hn ω) hCs0
        _ = ε := by field_simp
    obtain ⟨C2, hC2'⟩ := hV2
    have hcom := common (Cs ^ 2 * C2) (by
        filter_upwards [hC2'] with n hn a
        simp only [hMz, mul_pow Cs]
        rw [show (fun ω => ENNReal.ofReal (Cs ^ 2 * (Δ n a * m n a ω) ^ 2)) = fun ω =>
          ENNReal.ofReal (Cs ^ 2) * ENNReal.ofReal ((Δ n a * m n a ω) ^ 2) from
          funext fun ω => ENNReal.ofReal_mul (sq_nonneg _), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          ENNReal.ofReal_mul (sq_nonneg _)]
        exact mul_le_mul_right (hn a) _)
      (fun a => by
        simp only [hMz, mul_pow Cs]
        have h := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (Cs ^ 4)) (hV4 a) (Or.inr ENNReal.ofReal_ne_top)
        rw [mul_zero] at h
        refine h.congr fun n => ?_
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact lintegral_congr fun ω => (ENNReal.ofReal_mul (by positivity)).symm)
      (fun a A ε hε => (hsm' a ε hε).mono fun n hn ω _ => hn ω)
    refine ⟨G⁻¹, G + 1, G * (Cs ^ 2 * C2), C₅, inv_pos.2 hG0, fun b hb => ?_⟩
    obtain ⟨hbm, hbpos, -, -⟩ := hbase b hb
    refine ⟨?_, fun T ε hε => ?_, hcom b hb⟩
    · filter_upwards [hpt b hb] with n hn u hu η hη
      have h1 : ∀ ω, G⁻¹ ≤ 1 + (Real.exp (Λ n u η ω - l0 b ω) - 1) ∧ 1 + (Real.exp (Λ n u η ω - l0 b ω) - 1) ≤ G := fun ω => by
        obtain ⟨h1, h2, -⟩ := hn.2 u hu η hη ω
        rw [hκz n, Real.rpow_zero] at h1 h2
        rw [inv_one, mul_one] at h1
        rw [mul_one] at h2
        exact ⟨h1, h2⟩
      have hGi : 0 < G⁻¹ := inv_pos.2 hG0
      have h2 := spec_of_range_56b (fun ω => (hbpos ω).le) (t n) hGi.le (by linarith : (0 : ℝ) ≤ G + 1)
        (fun ω => ⟨(h1 ω).1, (h1 ω).2.trans (by linarith)⟩)
      refine ⟨h2, sigma_le_56b (fun ω => (hbpos ω).le) (t n) (by linarith) fun ω => abs_le.2 ⟨?_, ?_⟩⟩
      · have := (h1 ω).1; linarith
      · have := (h1 ω).2; linarith
    · have hall : ∀ᶠ n in atTop, ∀ a, ∀ ω : E, Cs * (Δ n a * m n a ω * (1 + ‖ω‖) ^ κ n) ≤ ε := by
        rw [eventually_all]; exact fun a => hsm' a ε hε
      filter_upwards [hpt b hb, hall, hballs T] with n hn h1 h2 u hu η hη a
      exact sigma_le_56b (fun ω => (hbpos ω).le) (t n) hε.le fun ω =>
        ((hn.2 u (h2 (by simpa using hu)) η hη ω).2.2.1 a).trans (h1 a ω)
  · -- truncated case
    set kb := (2 * β₀ - d) / 4 with hkb
    have hkb0 : 0 < kb := by simp only [kb]; linarith
    obtain ⟨C₂, hT⟩ := tails_56b (d := d) hβ (Real.exp K * C0) (C₁ + 1)
    obtain ⟨Cκ, hCκ⟩ := hκl
    have hband := band_56b (d := d) hκ0 hκt hCκ C₂
    set Eb := Real.exp (1 + |C₂| * Cκ)
    have hEb0 : 0 < Eb := Real.exp_pos _
    have hgr := growth_56b (d := d) hκt hkb0 Cs Cm hCs0 hCm hΔ0 hΔt hm0 hmg
    have hnn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    -- base facts at stage `n`
    have hbvk : ∀ b ∈ Hc, ∀ᶠ n : ℕ in atTop, varkappa_55e (fun ω => f₀ ω * Real.exp (l0 b ω)) 0 (t n) ≤
        ENNReal.ofReal ((n : ℝ) ^ (C₁ + 1)) := fun b hb => by
      filter_upwards [hvk, hnn.eventually_ge_atTop (Real.exp K), eventually_ge_atTop 1] with n h1 h2 h3
      have hn0 : (0 : ℝ) < n := by exact_mod_cast h3
      refine (hmu b hb n).1.trans ((mul_le_mul_right h1 _).trans ?_)
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, Real.rpow_add hn0, Real.rpow_one, mul_comm ((n : ℝ) ^ C₁)]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right h2 (by positivity))
    have hbf : ∀ b ∈ Hc, ∀ ω, f₀ ω * Real.exp (l0 b ω) ≤ Real.exp K * C0 * (1 + ‖ω‖) ^ (-(2 * β₀)) := fun b hb ω => by
      refine ((hbase b hb).2.2.2 ω).trans ?_
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hhi ω) (Real.exp_pos _).le
    have h0vk : ∀ᶠ n : ℕ in atTop, varkappa_55e f₀ 0 (t n) ≤ ENNReal.ofReal ((n : ℝ) ^ (C₁ + 1)) := by
      filter_upwards [hvk, eventually_ge_atTop 1] with n h1 h3
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast h3
      exact h1.trans (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)))
    have h0f : ∀ ω, f₀ ω ≤ Real.exp K * C0 * (1 + ‖ω‖) ^ (-(2 * β₀)) := fun ω => by
      refine (hhi ω).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
      exact le_mul_of_one_le_left hC0pos.le (Real.one_le_exp hK)
    -- growth of `M`, `M²`
    have hW1 : ∀ ω : E, 1 ≤ 1 + ‖ω‖ := fun ω => by linarith [norm_nonneg ω]
    have hM0 : ∀ᶠ n in atTop, ∀ a (ω : E), 0 ≤ Cs * (Δ n a * m n a ω * (1 + ‖ω‖) ^ κ n) := by
      filter_upwards [hΔ0] with n hn a ω
      have := (hn a).le; have := hm0 n a ω; positivity
    have hgr1 : ∀ᶠ n : ℕ in atTop, ∀ a (ω : E), |Cs * (Δ n a * m n a ω * (1 + ‖ω‖) ^ κ n)| ≤
        (n : ℝ) ^ (4 : ℝ) * (1 + ‖ω‖) ^ kb ∧
        |(Cs * (Δ n a * m n a ω * (1 + ‖ω‖) ^ κ n)) ^ 2| ≤ (n : ℝ) ^ (4 : ℝ) * (1 + ‖ω‖) ^ kb := by
      filter_upwards [hgr, hM0, eventually_ge_atTop 1] with n h1 h2 h3 a ω
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast h3
      have hW := hW1 ω
      set x := Cs * (Δ n a * m n a ω * (1 + ‖ω‖) ^ κ n)
      set y := (n : ℝ) ^ 2 * (1 + ‖ω‖) ^ (kb / 2)
      have hy1 : 1 ≤ y := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hn1) (Real.one_le_rpow hW (by positivity))
      have hy2 : y ^ 2 = (n : ℝ) ^ (4 : ℝ) * (1 + ‖ω‖) ^ kb := by
        simp only [y]
        rw [mul_pow, ← pow_mul, ← Real.rpow_natCast ((1 + ‖ω‖) ^ (kb / 2)) 2, ← Real.rpow_mul (by linarith),
          show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        congr 2; push_cast; ring
      rw [abs_of_nonneg (h2 a ω), abs_of_nonneg (sq_nonneg _), ← hy2]
      exact ⟨(h1 a ω).trans (by nlinarith), pow_le_pow_left₀ (h2 a ω) (h1 a ω) 2⟩
    have hninv : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (-(1 : ℝ)) ≤ ε := fun ε hε =>
      ((tendsto_rpow_neg_atTop one_pos).comp hnn).eventually (Iic_mem_nhds hε)
    have hsplit : ∀ (n : ℕ) (g : E → ℝ≥0∞), ∫⁻ ω, g ω ∂(muT_55e f₀ 0 (t n)) =
        (∫⁻ ω in {ω : E | (n : ℝ) ^ C₂ < ‖ω‖}, g ω ∂(muT_55e f₀ 0 (t n))) +
          ∫⁻ ω in {ω : E | (n : ℝ) ^ C₂ < ‖ω‖}ᶜ, g ω ∂(muT_55e f₀ 0 (t n)) := fun n g =>
      (lintegral_add_compl _ (measurableSet_lt measurable_const measurable_norm)).symm
    -- `∫M^k` below the cut
    have hbelow : ∀ k : ℕ, ∀ᶠ n : ℕ in atTop, ∀ a, ∫⁻ ω in {ω : E | (n : ℝ) ^ C₂ < ‖ω‖}ᶜ,
        ENNReal.ofReal ((Cs * (Δ n a * m n a ω * (1 + ‖ω‖) ^ κ n)) ^ k) ∂(muT_55e f₀ 0 (t n)) ≤
          ENNReal.ofReal ((Cs * Eb) ^ k) * ∫⁻ ω, ENNReal.ofReal ((Δ n a * m n a ω) ^ k) ∂(muT_55e f₀ 0 (t n)) := by
      intro k
      filter_upwards [hband, hΔ0] with n h1 h2 a
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine le_trans (setLIntegral_mono' (measurableSet_lt measurable_const measurable_norm).compl fun ω hω => ?_)
        (setLIntegral_le_lintegral _ _)
      have hx : 0 ≤ Δ n a * m n a ω := mul_nonneg (h2 a).le (hm0 n a ω)
      rw [← ENNReal.ofReal_mul (by positivity), ← mul_pow]
      refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) ?_ k)
      calc _ ≤ Cs * (Δ n a * m n a ω * Eb) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h1 ω (not_lt.1 hω)) hx) hCs0
        _ = _ := by ring
    obtain ⟨C2, hC2'⟩ := hV2
    have hsup : ∀ a (A ε : ℝ), 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ ω : E, ‖ω‖ ≤ (n : ℝ) ^ C₂ →
        Cs * (Δ n a * m n a ω * (1 + ‖ω‖) ^ κ n) ≤ ε := by
      intro a A ε hε
      have hCE : 0 < Cs * Eb := by positivity
      filter_upwards [hsm a C₂ (ε / (Cs * Eb)) (by positivity), hband, hΔ0] with n h1 h2 h3 ω hω
      have hx : 0 ≤ Δ n a * m n a ω := mul_nonneg (h3 a).le (hm0 n a ω)
      calc _ ≤ Cs * ((ε / (Cs * Eb)) * Eb) :=
            mul_le_mul_of_nonneg_left (mul_le_mul (h1 ω hω) (h2 ω hω) (by positivity) (by positivity)) hCs0
        _ = ε := by field_simp
    have hcom := common ((Cs * Eb) ^ 2 * max C2 0 + 1) (by
        filter_upwards [hC2', hbelow 2, hgr1, h0vk, hninv 1 one_pos, eventually_ge_atTop 2] with n h1 h2 h3 h4 h5 h6 a
        rw [hsplit]
        have h7 := (hT n h6 (t n) f₀ _ hfm (hMm n a) (fun ω => (hpos ω).le) h0f h4 (fun ω => (h3 a ω).1)).2
        rw [add_comm]
        refine (add_le_add ((h2 a).trans (mul_le_mul_right ((h1 a).trans (ENNReal.ofReal_le_ofReal (le_max_left _ 0))) _))
          (h7.trans (ENNReal.ofReal_le_ofReal h5))).trans ?_
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) zero_le_one])
      (fun a => by
        have h8 : Tendsto (fun n : ℕ => ENNReal.ofReal ((Cs * Eb) ^ 4) *
            ∫⁻ ω, ENNReal.ofReal ((Δ n a * m n a ω) ^ 4) ∂(muT_55e f₀ 0 (t n)) + ENNReal.ofReal ((n : ℝ) ^ (-(1 : ℝ))))
            atTop (𝓝 0) := by
          have h9 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal ((Cs * Eb) ^ 4)) (hV4 a) (Or.inr ENNReal.ofReal_ne_top)
          have h10 := ENNReal.tendsto_ofReal ((tendsto_rpow_neg_atTop one_pos).comp hnn)
          have h11 := h9.add h10
          simpa using h11
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h8 (Eventually.of_forall fun _ => bot_le) ?_
        filter_upwards [hbelow 4, hgr1, h0vk, eventually_ge_atTop 2] with n h2 h3 h4 h6
        rw [hsplit]
        have h7 := (hT n h6 (t n) f₀ _ hfm ((hMm n a).pow_const 2) (fun ω => (hpos ω).le) h0f h4 (fun ω => (h3 a ω).2)).2
        simp only [← pow_mul] at h7
        rw [add_comm]
        exact add_le_add (h2 a) h7)
      (fun a A ε hε => by
        have hCE : 0 < Cs * (1 + |A|) := by positivity
        filter_upwards [hsm a 1 (ε / (Cs * (1 + |A|))) (by positivity), hnn.eventually_ge_atTop A, hΔ0,
          hκt.eventually (Iic_mem_nhds one_pos)] with n h1 h2 h3 h4 ω hω
        have hx : 0 ≤ Δ n a * m n a ω := mul_nonneg (h3 a).le (hm0 n a ω)
        have h5 : (1 + ‖ω‖) ^ κ n ≤ 1 + |A| := by
          calc _ ≤ (1 + ‖ω‖) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (hW1 ω) h4
            _ ≤ _ := by rw [Real.rpow_one]; linarith [le_abs_self A]
        calc _ ≤ Cs * ((ε / (Cs * (1 + |A|))) * (1 + |A|)) := by
              refine mul_le_mul_of_nonneg_left (mul_le_mul (h1 ω ?_) h5 (by positivity) (by positivity)) hCs0
              rw [Real.rpow_one]; exact hω.trans h2
          _ = ε := by field_simp)
    set GE := G * Eb
    have hGE0 : 0 < GE := by positivity
    refine ⟨GE⁻¹ / 2, GE + 2, G * ((Cs * Eb) ^ 2 * max C2 0 + 1), C₅, by positivity, fun b hb => ?_⟩
    obtain ⟨hbm, hbpos, hblo, hbhi⟩ := hbase b hb
    have hbI : Integrable fun ω => f₀ ω * Real.exp (l0 b ω) := by
      refine (hI.const_mul (Real.exp K)).mono' hbm.aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
      rw [Real.norm_eq_abs, abs_of_pos (hbpos ω)]; exact hbhi ω
    refine ⟨?_, fun T ε hε => ?_, hcom b hb⟩
    · -- (F1)
      filter_upwards [hpt b hb, hband, hbvk b hb, hninv (1 / 2) (by norm_num), eventually_ge_atTop 2,
        hκt.eventually (gt_mem_nhds hkb0), hnn.eventually_ge_atTop (G + 1)] with n h1 h2 h3 h4 h5 h6 h7 u hu η hη
      have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast h5
      have hn1 : (1 : ℝ) ≤ n := by linarith
      have hn4 : (n : ℝ) ≤ (n : ℝ) ^ (4 : ℝ) := by
        calc (n : ℝ) = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
      set r : E → ℝ := fun ω => Real.exp (Λ n u η ω - l0 b ω) - 1
      have hrm : Measurable r := ((((hΛm n u hu η hη).sub (hlm b hb)).exp).sub_const 1)
      have hr1 : ∀ ω, 0 < 1 + r ω := fun ω => by simp only [r]; rw [add_sub_cancel]; exact Real.exp_pos _
      have hrup : ∀ ω, 1 + r ω ≤ G * (1 + ‖ω‖) ^ κ n := fun ω => (h1.2 u hu η hη ω).2.1
      have hκb : ∀ ω : E, (1 + ‖ω‖) ^ κ n ≤ (1 + ‖ω‖) ^ kb := fun ω => Real.rpow_le_rpow_of_exponent_le (hW1 ω) h6.le
      have hkb1 : ∀ ω : E, 1 ≤ (1 + ‖ω‖) ^ kb := fun ω => Real.one_le_rpow (hW1 ω) hkb0.le
      have hZ : ∀ ω : E, 1 + G * (1 + ‖ω‖) ^ κ n ≤ (n : ℝ) ^ (4 : ℝ) * (1 + ‖ω‖) ^ kb := fun ω => by
        calc _ ≤ 1 * (1 + ‖ω‖) ^ kb + G * (1 + ‖ω‖) ^ kb :=
              add_le_add (by rw [one_mul]; exact hkb1 ω) (mul_le_mul_of_nonneg_left (hκb ω) hG0.le)
          _ = (G + 1) * (1 + ‖ω‖) ^ kb := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (h7.trans hn4) (by linarith [hkb1 ω])
      have hin : ∀ ω, ‖ω‖ ≤ (n : ℝ) ^ C₂ → GE⁻¹ ≤ 1 + r ω ∧ 1 + r ω ≤ GE := fun ω hω => by
        have he := h2 ω hω
        have he0 : 0 < (1 + ‖ω‖) ^ κ n := Real.rpow_pos_of_pos (by linarith [hW1 ω]) _
        refine ⟨le_trans ?_ (h1.2 u hu η hη ω).1, (hrup ω).trans (mul_le_mul_of_nonneg_left he hG0.le)⟩
        rw [← mul_inv]; exact inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left he hG0.le)
      have T1 := (hT n h5 (t n) _ (fun _ => 1) hbm measurable_const (fun ω => (hbpos ω).le) (hbf b hb) h3 (fun ω => by
        rw [abs_one]; exact one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hn1 (by norm_num)) (hkb1 ω))).1
      have T2 := (hT n h5 (t n) _ (fun ω => √(1 + r ω)) hbm (by fun_prop) (fun ω => (hbpos ω).le) (hbf b hb) h3 (fun ω => by
        rw [abs_of_nonneg (Real.sqrt_nonneg _)]
        have h8 : 1 ≤ (n : ℝ) ^ (4 : ℝ) * (1 + ‖ω‖) ^ kb :=
          one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hn1 (by norm_num)) (hkb1 ω)
        rw [Real.sqrt_le_left (by linarith)]
        have h9 : 1 + r ω ≤ (n : ℝ) ^ (4 : ℝ) * (1 + ‖ω‖) ^ kb := (hrup ω).trans (by linarith [hZ ω])
        nlinarith)).1
      have T3 := (hT n h5 (t n) _ r hbm hrm (fun ω => (hbpos ω).le) (hbf b hb) h3 (fun ω => by
        refine le_trans (abs_le.2 ⟨?_, ?_⟩) (hZ ω)
        · have := (hr1 ω).le
          have h8 : 0 ≤ G * (1 + ‖ω‖) ^ κ n := by positivity
          linarith
        · linarith [hrup ω])).1
      simp only [one_pow, one_mul] at T1
      simp only [Real.sq_sqrt (hr1 _).le] at T2
      have hS := spec_trunc_56b hbm hbI hbpos (t n) hrm (fun ω => (hr1 ω).le) (inv_pos.2 hGE0).le (by linarith : (0 : ℝ) ≤ GE + 1)
        (fun ω hω => ⟨(hin ω hω).1, (hin ω hω).2.trans (by linarith)⟩) (T1.trans (ENNReal.ofReal_le_ofReal h4))
        (T2.trans (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (h4.trans (by norm_num))))
      have e1 : GE + 1 + 1 = GE + 2 := by ring
      rw [e1] at hS
      refine ⟨hS, sigma_trunc_56b hbm (fun ω => (hbpos ω).le) (t n) hrm (B1 := (GE + 1) ^ 2) (B2 := 1) (by linarith)
        (fun ω hω => ?_) (T3.trans (ENNReal.ofReal_le_ofReal (h4.trans (by norm_num)))) ?_⟩
      · have h8 := (hin ω hω).2
        have h9 := (hr1 ω).le
        exact sq_le_sq' (by linarith) (by linarith)
      · rw [max_eq_left (sq_nonneg _), max_eq_left zero_le_one]; nlinarith
    · -- (F2)
      have hall : ∀ᶠ n : ℕ in atTop, ∀ a, ∀ ω : E, ‖ω‖ ≤ (n : ℝ) ^ C₂ →
          Cs * (Δ n a * m n a ω * (1 + ‖ω‖) ^ κ n) ≤ ε / 2 := by
        rw [eventually_all]; exact fun a => hsup a 0 (ε / 2) (by positivity)
      filter_upwards [hpt b hb, hall, hballs T, hbvk b hb, hgr1, hninv (ε ^ 2 / 2) (by positivity), eventually_ge_atTop 2,
        hM0] with n h1 h2 h3 h4 h5 h6 h7 h8 u hu η hη a
      refine (sigma_mono_56b (fun ω => (hbpos ω).le) (t n) (h := fun ω => Cs * (Δ n a * m n a ω * (1 + ‖ω‖) ^ κ n))
        fun ω => (h1.2 u (h3 (by simpa using hu)) η hη ω).2.2.1 a).trans ?_
      have T := (hT n h7 (t n) _ _ hbm (hMm n a) (fun ω => (hbpos ω).le) (hbf b hb) h4 (fun ω => (h5 a ω).1)).1
      refine sigma_trunc_56b hbm (fun ω => (hbpos ω).le) (t n) (hMm n a) (B1 := (ε / 2) ^ 2) (B2 := ε ^ 2 / 2) hε.le
        (fun ω hω => pow_le_pow_left₀ (h8 a ω) (h2 a ω hω) 2) (T.trans (ENNReal.ofReal_le_ofReal h6)) ?_
      rw [max_eq_left (by positivity), max_eq_left (by positivity)]; nlinarith [sq_nonneg ε]

end MLEJets.Verify56b
#print axioms MLEJets.Verify56b.verify_core_56b
