import GaussianLean.Tapers.GridTaperBounds

/-!
# Tapered exponentials on grids III: `lem:taper` (1), (2), (4) and `‖Φa^k‖ > 0` (route 4)

Family of folded densities `F_h` (`F h`), hypotheses of `sec:taper` (`GridHyp`):
(i) `F_h(ω) ≤ C_f (1+|ω-η|)^{2β} F_h(η)` (R3's `DensityRatio`), (iii) `F_h ≥ c₀ h^{2β}` on `C_h`, (iv) `∫_{C_h} F_h ≤ C_I`,
uniformly in `h`. The local form of (ii) used in the proof of (1) (`LocSlow`) is a separate hypothesis (see its
docstring). `k, l ∈ C_h^δ`, `χ` a nonzero real taper.

* `taper_lower`: `‖Φa^k‖² ≥ c F_h(k)` for `h ≤ h₀` (so `u_k` is defined): the paper's first claim;
* `taper_one`: **(1)** `‖Φa^k‖² = (2π)^d ‖χ‖₂² F_h(k) {1+o(1)}`, `o(1)` in the paper's sense (`lim_ρ limsup_{h→0} sup_k`);
* `taper_two`: **(2), first claim** `|⟨u_k,u_l⟩| ≤ C_M (1+|k-l|)^{-M} + C_M h^M`;
* `taper_four`: **(4)** `|⟨Su_k,u_k⟩ - s(k)| ≤ osc_R(s)(k) + C τ'_{R,A} m̄(k) + C_M ‖s‖_∞ h^M`.

The general bounds (`qnorm_ge_unif`, `qnorm_le`, `qnorm_lower_chi`, `integral_norm_sq_chiHat`, `Pkl`, `sQ`, …) are in
`GaussianLean.Tapers.GridTaperBounds`.
-/

noncomputable section
set_option linter.unusedSectionVars false
namespace GaussianLean.TaperGrid
open MeasureTheory Complex Set GaussianLean.Taper GaussianLean.Poisson
open scoped Real RealInnerProductSpace
set_option autoImplicit false

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-! ### Hypotheses on the family `F_h` -/

/-- Hypotheses (i), (iii), (iv) of `sec:taper` for a family `h ↦ F_h` (uniform constants), for `0 < h ≤ 1` (as in
`lem:fold`; (iii) and (iv) together with `2β > d` cannot hold for all `h > 0`). -/
structure GridHyp (F : ℝ → E → ℝ) (β Cf c0 CI : ℝ) : Prop where
  beta_nonneg : 0 ≤ β
  /-- (i): `F_h(ω+ξ) ≤ C (1+|ξ|)^{2β} F_h(ω)` (with positivity and measurability). -/
  ratio : ∀ h, 0 < h → h ≤ 1 → DensityRatio (F h) Cf (2 * β)
  c0_pos : 0 < c0
  /-- (iii): `F_h ≥ c₀ h^{2β}` on `C_h`. -/
  lower : ∀ h, 0 < h → h ≤ 1 → ∀ ω ∈ Ch h, c0 * h ^ (2 * β) ≤ F h ω
  /-- (iv): `∫_{C_h} F_h ≤ C_I`. -/
  intC : ∀ h, 0 < h → h ≤ 1 → ∫ ω in Ch h, F h ω ≤ CI

lemma GridHyp.Cf_pos {F : ℝ → E → ℝ} {β Cf c0 CI : ℝ} (hF : GridHyp F β Cf c0 CI) : 0 < Cf := by
  have := (hF.ratio 1 one_pos le_rfl).one_le_Cf; linarith

lemma GridHyp.CI_nonneg {F : ℝ → E → ℝ} {β Cf c0 CI : ℝ} (hF : GridHyp F β Cf c0 CI) : 0 ≤ CI :=
  le_trans (setIntegral_nonneg (measurableSet_Ch 1) fun ω _ => ((hF.ratio 1 one_pos le_rfl).pos ω).le)
    (hF.intC 1 one_pos le_rfl)

/-- **`‖Φa^k‖² ≥ c F_h(k)` for `h ≤ h₀`, uniformly over the class** (first claim of `lem:taper`): `c` and `h₀` depend
only on `β, C_f, c₀, C_I` (the constants of (i), (iii), (iv)), `χ` and `δ`, not on the family `F`. -/
theorem taper_lower_unif {β Cf c0 CI : ℝ} (hβ : 0 ≤ β) (hCf : 0 < Cf) (hc0 : 0 < c0) (hCI : 0 ≤ CI)
    {χ : E → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ c > 0, ∃ h0 > 0, ∀ F : ℝ → E → ℝ, GridHyp F β Cf c0 CI →
      ∀ h : ℝ, 0 < h → h ≤ h0 → ∀ k ∈ Chd h δ, c * F h k ≤ Nk (F h) h χ k := by
  obtain ⟨c1, hc1, hlow⟩ := qnorm_lower_chi hχ hne hCf (Mf := 2 * β)
  obtain ⟨CE, hCE, halias⟩ := alias_bound hχ hδ hδ1 (β + 1) (by linarith)
  obtain ⟨CT, hCT, htau⟩ := tauT_le hχ (2 * β) 1 zero_le_one
  set h1 := c1 * (δ * π) / (2 * Cf * (CT + 1))
  set h2 := c1 * c0 / (8 * (CE ^ 2 * CI + 1))
  have hh1 : 0 < h1 := by positivity
  have hh2 : 0 < h2 := by positivity
  refine ⟨c1 / 8, by positivity, min 1 (min h1 h2), by positivity, fun F hF h hh hh0 k hk => ?_⟩
  have hle1 : h ≤ 1 := hh0.trans (min_le_left _ _)
  have hle_h1 : h ≤ h1 := hh0.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hle_h2 : h ≤ h2 := hh0.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hFh := hF.ratio h hh hle1
  have hkC : k ∈ Ch h := Chd_subset_Ch hh hδ.le hk
  have hFk := hFh.pos k
  -- aliasing
  have hE : ∀ ω ∈ Ch h, ‖gridFT h χ k ω - chiHat χ (ω - k)‖ ≤ CE * h ^ (β + 1) :=
    fun ω hω => halias h hh hle1 ω k hω hk
  have hN := Nk_ge hFh hχ hh k hE
  obtain ⟨_, hT⟩ := qnorm_sub_Ik hFh hχ hk
  have hQ := hlow (F h) hFh k
  -- the tail is small
  have hR : 0 < δ * π / h := by positivity
  have hτ : tauT χ (2 * β) (δ * π / h) ≤ CT * (h / (δ * π)) := by
    refine (htau _ hR.le).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ hCT
    have := one_add_rpow_neg_one_le hR
    simpa [one_div, div_eq_mul_inv, mul_comm] using this
  have hτ2 : Cf * tauT χ (2 * β) (δ * π / h) ≤ c1 / 2 := by
    have : Cf * (CT * (h / (δ * π))) ≤ c1 / 2 := by
      have e : Cf * (CT * (h / (δ * π))) = h * (Cf * CT / (δ * π)) := by ring
      rw [e]
      calc h * (Cf * CT / (δ * π)) ≤ h1 * (Cf * CT / (δ * π)) :=
            mul_le_mul_of_nonneg_right hle_h1 (by positivity)
        _ ≤ c1 / 2 := by
            simp only [h1]
            rw [div_mul_div_comm, div_le_iff₀ (by positivity)]
            have : c1 * (δ * π) * (Cf * CT) ≤ c1 * (δ * π) * (Cf * (CT + 1)) := by
              gcongr; linarith
            nlinarith [Real.pi_pos]
    exact (mul_le_mul_of_nonneg_left hτ hCf.le).trans this
  -- the aliasing term is small
  have hIF := hF.intC h hh hle1
  have hEb : (CE * h ^ (β + 1)) ^ 2 * ∫ ω in Ch h, F h ω ≤ c1 / 8 * F h k := by
    have hpow : h ^ (β + 1) = h ^ β * h := by rw [Real.rpow_add hh, Real.rpow_one]
    have hFk' : c0 * h ^ (2 * β) ≤ F h k := hF.lower h hh hle1 k hkC
    have h2b : h ^ (2 * β) = (h ^ β) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hh.le]; ring_nf
    have hint0 : 0 ≤ ∫ ω in Ch h, F h ω := setIntegral_nonneg (measurableSet_Ch h) fun ω _ => (hFh.pos ω).le
    have hhb : 0 ≤ h ^ β := Real.rpow_nonneg hh.le β
    calc (CE * h ^ (β + 1)) ^ 2 * ∫ ω in Ch h, F h ω ≤ (CE * h ^ (β + 1)) ^ 2 * CI :=
          mul_le_mul_of_nonneg_left hIF (by positivity)
      _ = (h ^ β) ^ 2 * (h ^ 2 * (CE ^ 2 * CI)) := by rw [hpow]; ring
      _ ≤ (h ^ β) ^ 2 * (h * (CE ^ 2 * CI + 1)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have : h ^ 2 ≤ h := by nlinarith
          nlinarith [mul_nonneg (sq_nonneg CE) hCI]
      _ ≤ (h ^ β) ^ 2 * (c1 * c0 / 8) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          calc h * (CE ^ 2 * CI + 1) ≤ h2 * (CE ^ 2 * CI + 1) := by gcongr
            _ = c1 * c0 / 8 := by
                simp only [h2]; field_simp
      _ = c1 / 8 * (c0 * h ^ (2 * β)) := by rw [h2b]; ring
      _ ≤ c1 / 8 * F h k := by gcongr
  have hIk : c1 / 2 * F h k ≤ Ik (F h) h χ k := by
    have := mul_le_mul_of_nonneg_right hτ2 hFk.le
    nlinarith
  linarith

/-- **`‖Φa^k‖² ≥ c F_h(k)` for `h ≤ h₀`** (first claim of `lem:taper`; in particular `‖Φa^k‖ > 0` and `u_k` is
defined). Corollary of the uniform `taper_lower_unif`. -/
theorem taper_lower {F : ℝ → E → ℝ} {β Cf c0 CI : ℝ} (hF : GridHyp F β Cf c0 CI) {χ : E → ℝ} (hχ : IsTaper χ)
    (hne : ∃ x, χ x ≠ 0) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ c > 0, ∃ h0 > 0, ∀ h : ℝ, 0 < h → h ≤ h0 → ∀ k ∈ Chd h δ, c * F h k ≤ Nk (F h) h χ k := by
  obtain ⟨c, hc, h0, hh0, H⟩ :=
    taper_lower_unif hF.beta_nonneg hF.Cf_pos hF.c0_pos hF.CI_nonneg hχ hne hδ hδ1
  exact ⟨c, hc, h0, hh0, H F hF⟩

/-! ### `lem:taper` (1) -/

/-- The local form of hypothesis (ii) (`|∇ log F| ≤ C m₁`) used in the proof of `lem:taper`(1): on `B(k,R) ⊂ C_h`,
`F_h(ω)/F_h(k) ∈ [1-ε, 1+ε]` once `|k| ≥ ρ(ε,R)` ("by (ii) as in the proof of `lem:christoffel`"), uniformly in
`h ≤ h_R` (`h_R ≤ δπ/R` ensures `B(k,R) ⊂ C_h`). Derived from hypothesis (ii) (`GridGrad`) in
`MLEJets.GridTaper.TaperGrad` (`locSlow_of_grad`, via `locSlow_of_gridGrad`). -/
def LocSlow (F : ℝ → E → ℝ) (δ : ℝ) : Prop :=
  ∀ R : ℝ, 0 ≤ R → ∀ ε > 0, ∃ ρ : ℝ, ∃ hR > 0, ∀ h : ℝ, 0 < h → h ≤ hR → ∀ k ∈ Chd h δ, ρ ≤ ‖k‖ →
    ∀ ζ : E, ‖ζ‖ ≤ R → |F h (ζ + k) - F h k| ≤ ε * F h k

set_option maxHeartbeats 1000000 in
/-- **`lem:taper`(1)**: `‖Φa^k‖² = (2π)^d ‖χ‖₂² F_h(k) {1 + o(1)}`: for every `η > 0` there are `ρ` and `h₀ > 0` with
`|‖Φa^k‖² - (2π)^d ‖χ‖₂² F_h(k)| ≤ η (2π)^d ‖χ‖₂² F_h(k)` for all `h ≤ h₀` and `k ∈ C_h^δ`, `|k| ≥ ρ`. -/
theorem taper_one {F : ℝ → E → ℝ} {β Cf c0 CI δ : ℝ} (hF : GridHyp F β Cf c0 CI) (hii : LocSlow F δ)
    {χ : E → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∀ η > 0, ∃ ρ : ℝ, ∃ h0 > 0, ∀ h : ℝ, 0 < h → h ≤ h0 → ∀ k ∈ Chd h δ, ρ ≤ ‖k‖ →
      |Nk (F h) h χ k - (2 * π) ^ d * (∫ x, χ x ^ 2) * F h k| ≤
        η * ((2 * π) ^ d * (∫ x, χ x ^ 2) * F h k) := by
  intro η hη
  have hCf := hF.Cf_pos
  have hCI := hF.CI_nonneg
  have hβ := hF.beta_nonneg
  have hc0 := hF.c0_pos
  rw [← integral_norm_sq_chiHat hχ]
  set N0 := ∫ ζ, ‖chiHat χ ζ‖ ^ 2
  have hN0 : 0 < N0 := integral_norm_sq_chiHat_pos hχ hne
  set W := ∫ ζ, (1 + ‖ζ‖) ^ (2 * β) * ‖chiHat χ ζ‖ ^ 2
  have hW : 0 ≤ W := integral_nonneg fun ζ => by have := one_add_norm_pos' ζ; positivity
  obtain ⟨CE, hCE, halias⟩ := alias_bound hχ hδ hδ1 (β + 1) (by linarith)
  obtain ⟨CT, hCT, htau⟩ := tauT_le hχ (2 * β) 1 zero_le_one
  -- step A: the radius `R`
  set R := 4 * (Cf + 1) * (CT + 1) / (η * N0)
  have hRpos : 0 < R := by positivity
  have htailR : (Cf + 1) * tauT χ (2 * β) R ≤ η * N0 / 4 := by
    have h1 := htau R hRpos.le
    have h2 : CT * (1 + R) ^ (-(1 : ℝ)) ≤ (CT + 1) / R := by
      calc CT * (1 + R) ^ (-(1 : ℝ)) ≤ CT * (1 / R) :=
            mul_le_mul_of_nonneg_left (one_add_rpow_neg_one_le hRpos) hCT
        _ ≤ (CT + 1) / R := by rw [mul_one_div]; gcongr; linarith
    calc (Cf + 1) * tauT χ (2 * β) R ≤ (Cf + 1) * ((CT + 1) / R) := by gcongr; linarith
      _ = η * N0 / 4 := by simp only [R]; field_simp
  -- step B: `ρ` from the local slow variation
  obtain ⟨ρ, hR0, hhR, hslow⟩ := hii R hRpos.le (η / 4) (by positivity)
  -- step C/D: thresholds for `h`
  set hC := η * N0 * (δ * π) / (8 * Cf * (CT + 1))
  set ε' := η * N0 / (8 * (Cf * W + 1))
  have hε' : 0 < ε' := by positivity
  set hD := η * N0 * c0 / (8 * ((1 + 1 / ε') * CE ^ 2 * CI + 1))
  have hCpos : 0 < hC := by positivity
  have hDpos : 0 < hD := by positivity
  refine ⟨ρ, min (min 1 hR0) (min hC hD), by positivity, fun h hh hh0 k hk hkρ => ?_⟩
  have hle1 : h ≤ 1 := hh0.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hleR : h ≤ hR0 := hh0.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hleC : h ≤ hC := hh0.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hleD : h ≤ hD := hh0.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hFh := hF.ratio h hh hle1
  have hkC : k ∈ Ch h := Chd_subset_Ch hh hδ.le hk
  have hFk := hFh.pos k
  -- (a) `‖q_k‖²` versus `N0 F(k)`
  have hA : |qnorm (F h) (chiHat χ) k - F h k * N0| ≤ F h k * (η / 4 * N0 + η * N0 / 4) := by
    have := qnorm_sub_le hFh (chiHat_rapid hχ) (chiHat_continuous hχ) k R (η / 4) hRpos.le
      (hslow h hh hleR k hk hkρ)
    refine this.trans ?_
    apply mul_le_mul_of_nonneg_left _ hFk.le
    have : (Cf + 1) * ∫ ζ in {ζ : E | R < ‖ζ‖}, (1 + ‖ζ‖) ^ (2 * β) * ‖chiHat χ ζ‖ ^ 2 ≤ η * N0 / 4 :=
      htailR
    linarith
  -- (b) `∫_{C_h} F|q_k|²` versus `‖q_k‖²`
  obtain ⟨hB0, hB1⟩ := qnorm_sub_Ik hFh hχ hk
  have hRh : 0 < δ * π / h := by positivity
  have hB : qnorm (F h) (chiHat χ) k - Ik (F h) h χ k ≤ η * N0 / 8 * F h k := by
    refine hB1.trans ?_
    have h1 : tauT χ (2 * β) (δ * π / h) ≤ CT * (h / (δ * π)) := by
      refine (htau _ hRh.le).trans (mul_le_mul_of_nonneg_left ?_ hCT)
      have := one_add_rpow_neg_one_le hRh
      simpa [one_div, div_eq_mul_inv, mul_comm] using this
    have h2 : Cf * (CT * (h / (δ * π))) ≤ η * N0 / 8 := by
      have e : Cf * (CT * (h / (δ * π))) = h * (Cf * CT / (δ * π)) := by ring
      rw [e]
      calc h * (Cf * CT / (δ * π)) ≤ hC * (Cf * CT / (δ * π)) :=
            mul_le_mul_of_nonneg_right hleC (by positivity)
        _ ≤ η * N0 / 8 := by
            simp only [hC]
            rw [div_mul_div_comm, div_le_iff₀ (by positivity)]
            have : η * N0 * (δ * π) * (Cf * CT) ≤ η * N0 * (δ * π) * (Cf * (CT + 1)) := by
              gcongr; linarith
            nlinarith [Real.pi_pos]
    calc Cf * F h k * tauT χ (2 * β) (δ * π / h) = F h k * (Cf * tauT χ (2 * β) (δ * π / h)) := by ring
      _ ≤ F h k * (Cf * (CT * (h / (δ * π)))) := by gcongr
      _ ≤ F h k * (η * N0 / 8) := by gcongr
      _ = η * N0 / 8 * F h k := by ring
  -- (c) `‖Φa^k‖²` versus `∫_{C_h} F|q_k|²`
  have hE : ∀ ω ∈ Ch h, ‖gridFT h χ k ω - chiHat χ (ω - k)‖ ≤ CE * h ^ (β + 1) :=
    fun ω hω => halias h hh hle1 ω k hω hk
  have hC' := abs_Nk_sub_Ik hFh hχ hh k hE hε'
  have hQle := qnorm_le hFh (chiHat_rapid hχ) (chiHat_continuous hχ) k
  have hIkle : Ik (F h) h χ k ≤ Cf * F h k * W := by linarith
  have hc1 : ε' * Ik (F h) h χ k ≤ η * N0 / 8 * F h k := by
    have hIk0 : 0 ≤ Ik (F h) h χ k :=
      setIntegral_nonneg (measurableSet_Ch h) fun ω _ => by have := (hFh.pos ω).le; positivity
    calc ε' * Ik (F h) h χ k ≤ ε' * (Cf * F h k * W) := mul_le_mul_of_nonneg_left hIkle hε'.le
      _ = η * N0 / 8 * F h k * (Cf * W / (Cf * W + 1)) := by simp only [ε']; field_simp
      _ ≤ η * N0 / 8 * F h k * 1 := by
          gcongr; rw [div_le_one (by positivity)]; linarith
      _ = η * N0 / 8 * F h k := by ring
  have hc2 : (1 + 1 / ε') * (CE * h ^ (β + 1)) ^ 2 * (∫ ω in Ch h, F h ω) ≤ η * N0 / 8 * F h k := by
    have hpow : h ^ (β + 1) = h ^ β * h := by rw [Real.rpow_add hh, Real.rpow_one]
    have hFk' : c0 * h ^ (2 * β) ≤ F h k := hF.lower h hh hle1 k hkC
    have h2b : h ^ (2 * β) = (h ^ β) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hh.le]; ring_nf
    have hhb : 0 ≤ h ^ β := Real.rpow_nonneg hh.le β
    have hIF := hF.intC h hh hle1
    set A := (1 + 1 / ε') * CE ^ 2 * CI
    have hA0 : 0 ≤ A := by positivity
    calc (1 + 1 / ε') * (CE * h ^ (β + 1)) ^ 2 * (∫ ω in Ch h, F h ω)
        ≤ (1 + 1 / ε') * (CE * h ^ (β + 1)) ^ 2 * CI :=
          mul_le_mul_of_nonneg_left hIF (by positivity)
      _ = (h ^ β) ^ 2 * (h ^ 2 * A) := by rw [hpow]; simp only [A]; ring
      _ ≤ (h ^ β) ^ 2 * (h * (A + 1)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have : h ^ 2 ≤ h := by nlinarith
          nlinarith
      _ ≤ (h ^ β) ^ 2 * (η * N0 * c0 / 8) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          calc h * (A + 1) ≤ hD * (A + 1) := by gcongr
            _ = η * N0 * c0 / 8 := by simp only [hD, A]; field_simp
      _ = η * N0 / 8 * (c0 * h ^ (2 * β)) := by rw [h2b]; ring
      _ ≤ η * N0 / 8 * F h k := by gcongr
  have hCtot : |Nk (F h) h χ k - Ik (F h) h χ k| ≤ η * N0 / 8 * F h k + η * N0 / 8 * F h k := by
    refine hC'.trans ?_
    linarith
  -- combine
  have : |Nk (F h) h χ k - N0 * F h k| ≤ η * N0 * F h k * (7 / 8) := by
    have e : Nk (F h) h χ k - N0 * F h k = (Nk (F h) h χ k - Ik (F h) h χ k) -
        (qnorm (F h) (chiHat χ) k - Ik (F h) h χ k) + (qnorm (F h) (chiHat χ) k - F h k * N0) := by ring
    rw [e]
    have h1 := abs_le.mp hCtot
    have h2 := abs_le.mp hA
    rw [abs_le]; constructor <;> nlinarith
  calc |Nk (F h) h χ k - N0 * F h k| ≤ η * N0 * F h k * (7 / 8) := this
    _ ≤ η * (N0 * F h k) := by nlinarith [mul_pos (mul_pos hη hN0) hFk]

/-! ### `lem:taper` (2), first claim -/

/-- **`lem:taper`(2), first claim, uniformly over the class**: for every `M ≥ 0` there are `C` and `h₀ > 0`, depending
only on `β, C_f, c₀, C_I`, `χ`, `δ`, `M` (not on `F`), such that for every family `F` satisfying (i), (iii), (iv) with
these constants
`|⟨u_k, u_l⟩| = |⟨Φa^k,Φa^l⟩| / (‖Φa^k‖ ‖Φa^l‖) ≤ C (1+|k-l|)^{-M} + C h^M` for `h ≤ h₀`, `k, l ∈ C_h^δ`. -/
theorem taper_two_unif {β Cf c0 CI δ : ℝ} (hβ : 0 ≤ β) (hCf : 0 < Cf) (hc0 : 0 < c0) (hCI : 0 ≤ CI)
    {χ : E → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (M : ℝ) (hM : 0 ≤ M) :
    ∃ C, 0 ≤ C ∧ ∃ h0 > 0, ∀ F : ℝ → E → ℝ, GridHyp F β Cf c0 CI →
      ∀ h : ℝ, 0 < h → h ≤ h0 → ∀ k ∈ Chd h δ, ∀ l ∈ Chd h δ,
      ‖Pkl (F h) h χ k l‖ / Real.sqrt (Nk (F h) h χ k * Nk (F h) h χ l) ≤
        C * (1 + ‖k - l‖) ^ (-M) + C * h ^ M := by
  obtain ⟨c, hc, h0L, hh0L, hlow⟩ := taper_lower_unif hβ hCf hc0 hCI hχ hne hδ hδ1
  obtain ⟨CE, hCE, halias⟩ := alias_bound hχ hδ hδ1 (M + 2 * β) (by positivity)
  obtain ⟨B, hB, hBb⟩ := chiHat_bdd hχ
  obtain ⟨C1, hC1, hoff⟩ := (chiHat_rapid hχ).offdiag_le (2 * β / 2) M hM
  set Ca := Cf * C1 / c
  set Cb := CE * (2 * B + CE) * CI / (c * c0)
  refine ⟨max Ca Cb, by positivity, min 1 h0L, by positivity, fun F hF h hh hh0 k hk l hl => ?_⟩
  have hle1 : h ≤ 1 := hh0.trans (min_le_left _ _)
  have hleL : h ≤ h0L := hh0.trans (min_le_right _ _)
  have hFh := hF.ratio h hh hle1
  have hkC : k ∈ Ch h := Chd_subset_Ch hh hδ.le hk
  have hlC : l ∈ Ch h := Chd_subset_Ch hh hδ.le hl
  have hFk := hFh.pos k
  have hFl := hFh.pos l
  set Eb := CE * h ^ (M + 2 * β)
  have hEb0 : 0 ≤ Eb := by have := Real.rpow_nonneg hh.le (M + 2 * β); positivity
  have hEbCE : Eb ≤ CE := by
    have : h ^ (M + 2 * β) ≤ 1 := Real.rpow_le_one hh.le hle1 (by positivity)
    calc Eb ≤ CE * 1 := mul_le_mul_of_nonneg_left this hCE
      _ = CE := mul_one _
  have hEk : ∀ ω ∈ Ch h, ‖gridFT h χ k ω - chiHat χ (ω - k)‖ ≤ Eb :=
    fun ω hω => halias h hh hle1 ω k hω hk
  have hEl : ∀ ω ∈ Ch h, ‖gridFT h χ l ω - chiHat χ (ω - l)‖ ≤ Eb :=
    fun ω hω => halias h hh hle1 ω l hω hl
  set G : E → ℝ := fun ω => (1 + ‖ω - k‖) ^ (2 * β / 2) * ‖chiHat χ (ω - k)‖ *
    ((1 + ‖ω - l‖) ^ (2 * β / 2) * ‖chiHat χ (ω - l)‖)
  have hGi : Integrable G := (chiHat_rapid hχ).offdiag_integrable (chiHat_continuous hχ) _ k l
  have hG0 : ∀ ω, 0 ≤ G ω := fun ω => by
    have := one_add_norm_pos' (ω - k); have := one_add_norm_pos' (ω - l); positivity
  have hIF := integrableOn_F hFh h
  -- bound on the inner product
  have hP : ‖Pkl (F h) h χ k l‖ ≤
      Cf * Real.sqrt (F h k * F h l) * (C1 * (1 + ‖k - l‖) ^ (-M)) + Eb * (2 * B + Eb) * CI := by
    unfold Pkl
    refine (norm_integral_le_integral_norm _).trans ?_
    have hrhs : IntegrableOn (fun ω => Cf * Real.sqrt (F h k * F h l) * G ω + Eb * (2 * B + Eb) * F h ω)
        (Ch h) := (hGi.const_mul _).integrableOn.add (hIF.const_mul _)
    calc ∫ ω in Ch h, ‖((F h ω : ℝ) : ℂ) * ((starRingEnd ℂ) (gridFT h χ k ω) * gridFT h χ l ω)‖
        ≤ ∫ ω in Ch h, (Cf * Real.sqrt (F h k * F h l) * G ω + Eb * (2 * B + Eb) * F h ω) := by
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun ω => norm_nonneg _) hrhs
            ((ae_restrict_iff' (measurableSet_Ch h)).2 (Filter.Eventually.of_forall fun ω hω => ?_))
          have hFω := (hFh.pos ω).le
          simp only
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hFω, RCLike.norm_conj]
          have ek := hEk ω hω
          have el := hEl ω hω
          have hak : ‖gridFT h χ k ω‖ ≤ ‖chiHat χ (ω - k)‖ + Eb := by
            have := norm_le_norm_add_norm_sub' (gridFT h χ k ω) (chiHat χ (ω - k)); linarith
          have hal : ‖gridFT h χ l ω‖ ≤ ‖chiHat χ (ω - l)‖ + Eb := by
            have := norm_le_norm_add_norm_sub' (gridFT h χ l ω) (chiHat χ (ω - l)); linarith
          have hqk := hBb (ω - k)
          have hql := hBb (ω - l)
          have hpt := pt_offdiag hFh (chiHat χ) ω k l
          have hprod : ‖gridFT h χ k ω‖ * ‖gridFT h χ l ω‖ ≤
              ‖chiHat χ (ω - k)‖ * ‖chiHat χ (ω - l)‖ + Eb * (2 * B + Eb) := by
            calc ‖gridFT h χ k ω‖ * ‖gridFT h χ l ω‖
                ≤ (‖chiHat χ (ω - k)‖ + Eb) * (‖chiHat χ (ω - l)‖ + Eb) :=
                  mul_le_mul hak hal (norm_nonneg _) (by positivity)
              _ = ‖chiHat χ (ω - k)‖ * ‖chiHat χ (ω - l)‖ +
                    Eb * (‖chiHat χ (ω - k)‖ + ‖chiHat χ (ω - l)‖ + Eb) := by ring
              _ ≤ _ := by gcongr; linarith
          calc F h ω * (‖gridFT h χ k ω‖ * ‖gridFT h χ l ω‖)
              ≤ F h ω * (‖chiHat χ (ω - k)‖ * ‖chiHat χ (ω - l)‖ + Eb * (2 * B + Eb)) :=
                mul_le_mul_of_nonneg_left hprod hFω
            _ = F h ω * (‖chiHat χ (ω - k)‖ * ‖chiHat χ (ω - l)‖) + Eb * (2 * B + Eb) * F h ω := by ring
            _ ≤ Cf * Real.sqrt (F h k * F h l) * G ω + Eb * (2 * B + Eb) * F h ω := by
                gcongr
      _ = Cf * Real.sqrt (F h k * F h l) * (∫ ω in Ch h, G ω) +
            Eb * (2 * B + Eb) * ∫ ω in Ch h, F h ω := by
          rw [integral_add ((hGi.const_mul _).integrableOn) (hIF.const_mul _), integral_const_mul,
            integral_const_mul]
      _ ≤ Cf * Real.sqrt (F h k * F h l) * (C1 * (1 + ‖k - l‖) ^ (-M)) + Eb * (2 * B + Eb) * CI := by
          gcongr
          · exact (setIntegral_le_integral hGi (Filter.Eventually.of_forall hG0)).trans (hoff k l)
          · exact hF.intC h hh hle1
  -- lower bound on the normalization
  have hNk := hlow F hF h hh hleL k hk
  have hNl := hlow F hF h hh hleL l hl
  have hsq : c * Real.sqrt (F h k * F h l) ≤ Real.sqrt (Nk (F h) h χ k * Nk (F h) h χ l) := by
    have : c * Real.sqrt (F h k * F h l) = Real.sqrt ((c * F h k) * (c * F h l)) := by
      rw [show (c * F h k) * (c * F h l) = (c * c) * (F h k * F h l) by ring,
        Real.sqrt_mul (mul_self_nonneg c) _, Real.sqrt_mul_self hc.le]
    rw [this]
    exact Real.sqrt_le_sqrt (mul_le_mul hNk hNl (by positivity) (le_trans (by positivity) hNk))
  have hsF : c0 * h ^ (2 * β) ≤ Real.sqrt (F h k * F h l) := by
    have h1 := hF.lower h hh hle1 k hkC
    have h2 := hF.lower h hh hle1 l hlC
    have : c0 * h ^ (2 * β) = Real.sqrt ((c0 * h ^ (2 * β)) * (c0 * h ^ (2 * β))) := by
      rw [Real.sqrt_mul_self (by have := Real.rpow_nonneg hh.le (2 * β); positivity)]
    rw [this]
    exact Real.sqrt_le_sqrt (mul_le_mul h1 h2 (by have := Real.rpow_nonneg hh.le (2 * β); positivity)
      (by positivity))
  have hspos : 0 < Real.sqrt (F h k * F h l) := Real.sqrt_pos.2 (by positivity)
  have hden : 0 < c * Real.sqrt (F h k * F h l) := by positivity
  have hhp : 0 < h ^ (2 * β) := Real.rpow_pos_of_pos hh _
  rw [div_le_iff₀ (lt_of_lt_of_le hden hsq)]
  have hterm2 : Eb * (2 * B + Eb) * CI ≤ Cb * h ^ M * (c * Real.sqrt (F h k * F h l)) := by
    have e1 : Eb = CE * h ^ M * h ^ (2 * β) := by simp only [Eb]; rw [Real.rpow_add hh]; ring
    calc Eb * (2 * B + Eb) * CI ≤ Eb * (2 * B + CE) * CI := by gcongr
      _ = CE * (2 * B + CE) * CI * h ^ M * h ^ (2 * β) := by rw [e1]; ring
      _ = Cb * h ^ M * (c * (c0 * h ^ (2 * β))) := by simp only [Cb]; field_simp
      _ ≤ Cb * h ^ M * (c * Real.sqrt (F h k * F h l)) := by
          have : 0 ≤ Cb * h ^ M := by have := Real.rpow_nonneg hh.le M; positivity
          gcongr
  have hterm1 : Cf * Real.sqrt (F h k * F h l) * (C1 * (1 + ‖k - l‖) ^ (-M)) =
      Ca * (1 + ‖k - l‖) ^ (-M) * (c * Real.sqrt (F h k * F h l)) := by
    simp only [Ca]; field_simp
  have hrest : 0 ≤ (1 + ‖k - l‖) ^ (-M) := (Real.rpow_pos_of_pos (one_add_norm_pos' _) _).le
  have hhM : 0 ≤ h ^ M := Real.rpow_nonneg hh.le M
  have hS : 0 ≤ Real.sqrt (Nk (F h) h χ k * Nk (F h) h χ l) := Real.sqrt_nonneg _
  calc ‖Pkl (F h) h χ k l‖
      ≤ Ca * (1 + ‖k - l‖) ^ (-M) * (c * Real.sqrt (F h k * F h l)) +
          Cb * h ^ M * (c * Real.sqrt (F h k * F h l)) := by rw [← hterm1]; linarith
    _ ≤ (max Ca Cb * (1 + ‖k - l‖) ^ (-M) + max Ca Cb * h ^ M) *
          (c * Real.sqrt (F h k * F h l)) := by
        rw [add_mul]
        gcongr
        · exact le_max_left _ _
        · exact le_max_right _ _
    _ ≤ (max Ca Cb * (1 + ‖k - l‖) ^ (-M) + max Ca Cb * h ^ M) *
          Real.sqrt (Nk (F h) h χ k * Nk (F h) h χ l) := by
        have : 0 ≤ max Ca Cb := le_trans (by positivity) (le_max_left _ _)
        gcongr

/-- **`lem:taper`(2), first claim**: for every `M ≥ 0` there are `C` and `h₀ > 0` with
`|⟨u_k, u_l⟩| = |⟨Φa^k,Φa^l⟩| / (‖Φa^k‖ ‖Φa^l‖) ≤ C (1+|k-l|)^{-M} + C h^M` for `h ≤ h₀`, `k, l ∈ C_h^δ`.
Corollary of `taper_two_unif`. -/
theorem taper_two {F : ℝ → E → ℝ} {β Cf c0 CI δ : ℝ} (hF : GridHyp F β Cf c0 CI)
    {χ : E → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (M : ℝ) (hM : 0 ≤ M) :
    ∃ C, 0 ≤ C ∧ ∃ h0 > 0, ∀ h : ℝ, 0 < h → h ≤ h0 → ∀ k ∈ Chd h δ, ∀ l ∈ Chd h δ,
      ‖Pkl (F h) h χ k l‖ / Real.sqrt (Nk (F h) h χ k * Nk (F h) h χ l) ≤
        C * (1 + ‖k - l‖) ^ (-M) + C * h ^ M := by
  obtain ⟨C, hC, h0, hh0, H⟩ :=
    taper_two_unif hF.beta_nonneg hF.Cf_pos hF.c0_pos hF.CI_nonneg hχ hne hδ hδ1 M hM
  exact ⟨C, hC, h0, hh0, H F hF⟩

/-! ### `lem:taper` (4) -/

/-- **`lem:taper`(4)**. Fix `A ≥ 0` and `C_* ≥ 1`. There is `C` (depending only on `C_*`, `χ`, `δ`, `β` and the
constants of (i)–(iv)) such that for every `M ≥ 0` there are `C_M` and `h₀ > 0` with: for `h ≤ h₀`, `k ∈ C_h^δ`,
measurable real `s`, `m̄` with `|s| ≤ m̄`, `m̄(ω+ξ) ≤ C_*(1+|ξ|)^A m̄(ω)`, `|s| ≤ ‖s‖_∞`, every `R ≥ 0` and every bound
`O ≥ osc_R(s)(k) = sup_{|ξ|≤R} |s(k+ξ) - s(k)|`,
`|⟨Su_k,u_k⟩ - s(k)| ≤ O + C τ'_{R,A} m̄(k) + C_M ‖s‖_∞ h^M`, `τ'_{R,A} = ∫_{|ξ|>R} (1+|ξ|)^{A+2β} |\hat χ|²`.
(The paper also assumes `R ≤ δπ/h` and periodicity of `s`, `m̄`; neither is needed for this bound.) -/
theorem taper_four {F : ℝ → E → ℝ} {β Cf c0 CI δ : ℝ} (hF : GridHyp F β Cf c0 CI)
    {χ : E → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    {A Cs : ℝ} (hA : 0 ≤ A) (hCs : 1 ≤ Cs) :
    ∃ C, 0 ≤ C ∧ ∀ M : ℝ, 0 ≤ M → ∃ CM, 0 ≤ CM ∧ ∃ h0 > 0, ∀ h : ℝ, 0 < h → h ≤ h0 → ∀ k ∈ Chd h δ,
      ∀ (s mb : E → ℝ) (Sinf R O : ℝ), Measurable s → (∀ ω, |s ω| ≤ mb ω) →
        (∀ ω ξ, mb (ω + ξ) ≤ Cs * (1 + ‖ξ‖) ^ A * mb ω) → (∀ ω, |s ω| ≤ Sinf) → 0 ≤ R →
        (∀ ξ : E, ‖ξ‖ ≤ R → |s (k + ξ) - s k| ≤ O) →
        |sQ (F h) s h χ k / Nk (F h) h χ k - s k| ≤
          O + C * tauT χ (A + 2 * β) R * mb k + CM * Sinf * h ^ M := by
  have hCf := hF.Cf_pos
  have hCI := hF.CI_nonneg
  have hβ := hF.beta_nonneg
  have hc0 := hF.c0_pos
  obtain ⟨c, hc, h0L, hh0L, hlow⟩ := taper_lower hF hχ hne hδ hδ1
  refine ⟨4 * Cs * Cf / c, by positivity, fun M hM => ?_⟩
  obtain ⟨CE, hCE, halias⟩ := alias_bound hχ hδ hδ1 (M / 2 + β) (by positivity)
  refine ⟨4 * CE ^ 2 * CI / (c * c0), by positivity, min 1 h0L, by positivity,
    fun h hh hh0 k hk s mb Sinf R O hs hsm hmb hsinf hR hO => ?_⟩
  have hle1 : h ≤ 1 := hh0.trans (min_le_left _ _)
  have hleL : h ≤ h0L := hh0.trans (min_le_right _ _)
  have hFh := hF.ratio h hh hle1
  have hkC : k ∈ Ch h := Chd_subset_Ch hh hδ.le hk
  have hFk := hFh.pos k
  have hO0 : 0 ≤ O := by have := hO 0 (by simp [hR]); simpa using this
  have hmk : 0 ≤ mb k := (abs_nonneg _).trans (hsm k)
  have hS0 : 0 ≤ Sinf := (abs_nonneg _).trans (hsinf 0)
  set Eb := CE * h ^ (M / 2 + β)
  have hEk : ∀ ω ∈ Ch h, ‖gridFT h χ k ω - chiHat χ (ω - k)‖ ≤ Eb :=
    fun ω hω => halias h hh hle1 ω k hω hk
  -- integrability
  have ha : Continuous fun ω : E => ‖gridFT h χ k ω‖ ^ 2 := (continuous_gridFT hχ hh k).norm.pow 2
  have iN := integrableOn_F_mul hFh ha h
  have iF := integrableOn_F hFh h
  have iS : IntegrableOn (fun ω => s ω * (F h ω * ‖gridFT h χ k ω‖ ^ 2)) (Ch h) := by
    refine (iN.const_mul Sinf).mono' (hs.aestronglyMeasurable.mul iN.aestronglyMeasurable) ?_
    refine Filter.Eventually.of_forall fun ω => ?_
    rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (by have := (hFh.pos ω).le; positivity)]
    exact mul_le_mul_of_nonneg_right (hsinf ω) (by have := (hFh.pos ω).le; positivity)
  -- the tail function
  set T : E → ℝ := fun ω => (1 + ‖ω - k‖) ^ A * (F h ω * ‖chiHat χ (ω - k)‖ ^ 2)
  have hSk : MeasurableSet {ω : E | R < ‖ω - k‖} :=
    measurableSet_lt measurable_const (measurable_norm.comp (measurable_id.sub measurable_const))
  have hTi : Integrable T := by
    have hw := ((chiHat_rapid hχ).integrable_weight_sq (chiHat_continuous hχ) (A + 2 * β)).comp_sub_right k
    refine (hw.const_mul (Cf * F h k)).mono' ?_ (Filter.Eventually.of_forall fun ω => ?_)
    · have h1 : Continuous fun ω : E => (1 + ‖ω - k‖) ^ A :=
        (continuous_const.add (continuous_id.sub continuous_const).norm).rpow_const
          (fun ω => Or.inl (one_add_norm_pos' _).ne')
      have h2 : Continuous fun ω : E => ‖chiHat χ (ω - k)‖ ^ 2 :=
        ((chiHat_continuous hχ).comp (continuous_id.sub continuous_const)).norm.pow 2
      exact (h1.measurable.mul (hFh.meas.mul h2.measurable)).aestronglyMeasurable
    · have hp := one_add_norm_pos' (ω - k)
      have h1 := hFh.ratio ω k
      rw [Real.norm_of_nonneg (by have := (hFh.pos ω).le; positivity)]
      simp only [T]
      rw [Real.rpow_add hp]
      have : 0 ≤ (1 + ‖ω - k‖) ^ A * ‖chiHat χ (ω - k)‖ ^ 2 := by positivity
      calc (1 + ‖ω - k‖) ^ A * (F h ω * ‖chiHat χ (ω - k)‖ ^ 2)
          = F h ω * ((1 + ‖ω - k‖) ^ A * ‖chiHat χ (ω - k)‖ ^ 2) := by ring
        _ ≤ (Cf * (1 + ‖ω - k‖) ^ (2 * β) * F h k) * ((1 + ‖ω - k‖) ^ A * ‖chiHat χ (ω - k)‖ ^ 2) :=
            mul_le_mul_of_nonneg_right h1 this
        _ = _ := by ring
  have hT0 : ∀ ω, 0 ≤ T ω := fun ω => by
    have := one_add_norm_pos' (ω - k); have := (hFh.pos ω).le; positivity
  have hTint : ∫ ω in Ch h, {ω : E | R < ‖ω - k‖}.indicator T ω ≤ Cf * F h k * tauT χ (A + 2 * β) R := by
    calc ∫ ω in Ch h, {ω : E | R < ‖ω - k‖}.indicator T ω
        ≤ ∫ ω, {ω : E | R < ‖ω - k‖}.indicator T ω :=
          setIntegral_le_integral ((integrable_indicator_iff hSk).2 hTi.integrableOn)
            (Filter.Eventually.of_forall fun ω => Set.indicator_nonneg (fun ω _ => hT0 ω) ω)
      _ = ∫ ω in {ω : E | R < ‖ω - k‖}, T ω := integral_indicator hSk
      _ ≤ Cf * F h k * tauT χ (A + 2 * β) R :=
          tail_shift hFh (chiHat_rapid hχ) (chiHat_continuous hχ) A k R
  -- pointwise bound on `C_h`
  have hpt : ∀ ω ∈ Ch h, |s ω - s k| * (F h ω * ‖gridFT h χ k ω‖ ^ 2) ≤
      O * (F h ω * ‖gridFT h χ k ω‖ ^ 2) + 4 * Cs * mb k * {ω : E | R < ‖ω - k‖}.indicator T ω +
        4 * Sinf * Eb ^ 2 * F h ω := by
    intro ω hω
    have hFω := (hFh.pos ω).le
    have hA2 : 0 ≤ F h ω * ‖gridFT h χ k ω‖ ^ 2 := by positivity
    have hsplit := sq_add_le' (chiHat χ (ω - k)) (gridFT h χ k ω - chiHat χ (ω - k))
    simp only [add_sub_cancel] at hsplit
    have he2 : ‖gridFT h χ k ω - chiHat χ (ω - k)‖ ^ 2 ≤ Eb ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hEk ω hω) 2
    have hind0 : 0 ≤ {ω : E | R < ‖ω - k‖}.indicator T ω := Set.indicator_nonneg (fun ω _ => hT0 ω) ω
    have hss : |s ω - s k| ≤ 2 * Sinf := by
      have := abs_sub (s ω) (s k); linarith [hsinf ω, hsinf k]
    by_cases hin : R < ‖ω - k‖
    · rw [Set.indicator_of_mem (show ω ∈ {ω : E | R < ‖ω - k‖} from hin)]
      have hp := one_add_norm_pos' (ω - k)
      have hpow1 : 1 ≤ (1 + ‖ω - k‖) ^ A := Real.one_le_rpow (by linarith) hA
      have hmω : mb ω ≤ Cs * (1 + ‖ω - k‖) ^ A * mb k := by
        have := hmb k (ω - k); simpa using this
      have hsd : |s ω - s k| ≤ 2 * Cs * (1 + ‖ω - k‖) ^ A * mb k := by
        have h1 := abs_sub (s ω) (s k)
        have h2 : mb k ≤ Cs * (1 + ‖ω - k‖) ^ A * mb k := by
          have : 1 ≤ Cs * (1 + ‖ω - k‖) ^ A := by nlinarith
          nlinarith
        linarith [hsm ω, hsm k]
      have hq0 : 0 ≤ ‖chiHat χ (ω - k)‖ ^ 2 := by positivity
      have hsd0 : 0 ≤ |s ω - s k| := abs_nonneg _
      calc |s ω - s k| * (F h ω * ‖gridFT h χ k ω‖ ^ 2)
          ≤ |s ω - s k| * (F h ω * (2 * ‖chiHat χ (ω - k)‖ ^ 2 +
              2 * ‖gridFT h χ k ω - chiHat χ (ω - k)‖ ^ 2)) := by gcongr
        _ = 2 * (|s ω - s k| * (F h ω * ‖chiHat χ (ω - k)‖ ^ 2)) +
              2 * (|s ω - s k| * (F h ω * ‖gridFT h χ k ω - chiHat χ (ω - k)‖ ^ 2)) := by ring
        _ ≤ 2 * ((2 * Cs * (1 + ‖ω - k‖) ^ A * mb k) * (F h ω * ‖chiHat χ (ω - k)‖ ^ 2)) +
              2 * ((2 * Sinf) * (F h ω * Eb ^ 2)) := by gcongr
        _ = 4 * Cs * mb k * T ω + 4 * Sinf * Eb ^ 2 * F h ω := by simp only [T]; ring
        _ ≤ _ := by nlinarith [mul_nonneg hO0 hA2]
    · rw [Set.indicator_of_notMem (show ω ∉ {ω : E | R < ‖ω - k‖} from hin)]
      have hlt : ‖ω - k‖ ≤ R := not_lt.1 hin
      have hso : |s ω - s k| ≤ O := by
        have := hO (ω - k) hlt; simpa using this
      have : |s ω - s k| * (F h ω * ‖gridFT h χ k ω‖ ^ 2) ≤ O * (F h ω * ‖gridFT h χ k ω‖ ^ 2) :=
        mul_le_mul_of_nonneg_right hso hA2
      have : 0 ≤ 4 * Sinf * Eb ^ 2 * F h ω := by positivity
      linarith
  -- integrate
  have hdiff : sQ (F h) s h χ k - s k * Nk (F h) h χ k =
      ∫ ω in Ch h, (s ω - s k) * (F h ω * ‖gridFT h χ k ω‖ ^ 2) := by
    unfold sQ Nk
    rw [← integral_const_mul, ← integral_sub iS (iN.const_mul _)]
    congr 1; ext ω; ring
  have hrhsI : IntegrableOn (fun ω => O * (F h ω * ‖gridFT h χ k ω‖ ^ 2) +
      4 * Cs * mb k * {ω : E | R < ‖ω - k‖}.indicator T ω + 4 * Sinf * Eb ^ 2 * F h ω) (Ch h) :=
    ((iN.const_mul O).add (((integrable_indicator_iff hSk).2 hTi.integrableOn).integrableOn.const_mul _)).add
      (iF.const_mul _)
  have hbound : |sQ (F h) s h χ k - s k * Nk (F h) h χ k| ≤
      O * Nk (F h) h χ k + 4 * Cs * mb k * (Cf * F h k * tauT χ (A + 2 * β) R) +
        4 * Sinf * Eb ^ 2 * CI := by
    rw [hdiff]
    refine (abs_integral_le_integral_abs).trans ?_
    calc ∫ ω in Ch h, |(s ω - s k) * (F h ω * ‖gridFT h χ k ω‖ ^ 2)|
        ≤ ∫ ω in Ch h, (O * (F h ω * ‖gridFT h χ k ω‖ ^ 2) +
            4 * Cs * mb k * {ω : E | R < ‖ω - k‖}.indicator T ω + 4 * Sinf * Eb ^ 2 * F h ω) := by
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun ω => abs_nonneg _) hrhsI
            ((ae_restrict_iff' (measurableSet_Ch h)).2 (Filter.Eventually.of_forall fun ω hω => ?_))
          simp only
          have hpos : 0 ≤ F h ω * ‖gridFT h χ k ω‖ ^ 2 := by have := (hFh.pos ω).le; positivity
          rw [abs_mul, abs_of_nonneg hpos]
          exact hpt ω hω
      _ = O * Nk (F h) h χ k + 4 * Cs * mb k * (∫ ω in Ch h, {ω : E | R < ‖ω - k‖}.indicator T ω) +
            4 * Sinf * Eb ^ 2 * ∫ ω in Ch h, F h ω := by
          have i1 : IntegrableOn (fun ω => O * (F h ω * ‖gridFT h χ k ω‖ ^ 2)) (Ch h) := iN.const_mul O
          have i2 : IntegrableOn (fun ω => 4 * Cs * mb k * {ω : E | R < ‖ω - k‖}.indicator T ω) (Ch h) :=
            ((integrable_indicator_iff hSk).2 hTi.integrableOn).integrableOn.const_mul _
          have i3 : IntegrableOn (fun ω => 4 * Sinf * Eb ^ 2 * F h ω) (Ch h) := iF.const_mul _
          have e1 := integral_add (μ := volume.restrict (Ch h))
            (f := fun ω => O * (F h ω * ‖gridFT h χ k ω‖ ^ 2) +
              4 * Cs * mb k * {ω : E | R < ‖ω - k‖}.indicator T ω)
            (g := fun ω => 4 * Sinf * Eb ^ 2 * F h ω) (by exact i1.add i2) i3
          have e2 := integral_add (μ := volume.restrict (Ch h))
            (f := fun ω => O * (F h ω * ‖gridFT h χ k ω‖ ^ 2))
            (g := fun ω => 4 * Cs * mb k * {ω : E | R < ‖ω - k‖}.indicator T ω) i1 i2
          rw [e1, e2, integral_const_mul, integral_const_mul, integral_const_mul]
          rfl
      _ ≤ _ := by
          have hc4 : 0 ≤ 4 * Cs * mb k := by positivity
          have hc5 : 0 ≤ 4 * Sinf * Eb ^ 2 := by positivity
          gcongr
          exact hF.intC h hh hle1
  -- divide by `‖Φa^k‖² ≥ c F(k)`
  have hNk := hlow h hh hleL k hk
  have hNpos : 0 < Nk (F h) h χ k := lt_of_lt_of_le (by positivity) hNk
  have hFlow : c0 * h ^ (2 * β) ≤ F h k := hF.lower h hh hle1 k hkC
  have hhp : 0 < h ^ (2 * β) := Real.rpow_pos_of_pos hh _
  have hEb2 : Eb ^ 2 = CE ^ 2 * h ^ M * h ^ (2 * β) := by
    simp only [Eb]
    rw [mul_pow, ← Real.rpow_mul_natCast hh.le, mul_assoc, ← Real.rpow_add hh]
    congr 2; push_cast; ring
  rw [show sQ (F h) s h χ k / Nk (F h) h χ k - s k =
      (sQ (F h) s h χ k - s k * Nk (F h) h χ k) / Nk (F h) h χ k by field_simp,
    abs_div, abs_of_pos hNpos, div_le_iff₀ hNpos]
  have hτ0 := tauT_nonneg χ (A + 2 * β) R
  have hhM : 0 ≤ h ^ M := Real.rpow_nonneg hh.le M
  have t2 : 4 * Cs * mb k * (Cf * F h k * tauT χ (A + 2 * β) R) ≤
      4 * Cs * Cf / c * tauT χ (A + 2 * β) R * mb k * Nk (F h) h χ k := by
    have : 4 * Cs * mb k * (Cf * F h k * tauT χ (A + 2 * β) R) =
        4 * Cs * Cf / c * tauT χ (A + 2 * β) R * mb k * (c * F h k) := by field_simp
    rw [this]
    have : 0 ≤ 4 * Cs * Cf / c * tauT χ (A + 2 * β) R * mb k := by positivity
    exact mul_le_mul_of_nonneg_left hNk this
  have t3 : 4 * Sinf * Eb ^ 2 * CI ≤ 4 * CE ^ 2 * CI / (c * c0) * Sinf * h ^ M * Nk (F h) h χ k := by
    have : 4 * Sinf * Eb ^ 2 * CI = 4 * CE ^ 2 * CI / (c * c0) * Sinf * h ^ M * (c * (c0 * h ^ (2 * β))) := by
      rw [hEb2]; field_simp
    rw [this]
    have : 0 ≤ 4 * CE ^ 2 * CI / (c * c0) * Sinf * h ^ M := by positivity
    apply mul_le_mul_of_nonneg_left _ this
    calc c * (c0 * h ^ (2 * β)) ≤ c * F h k := by gcongr
      _ ≤ Nk (F h) h χ k := hNk
  nlinarith

end GaussianLean.TaperGrid
