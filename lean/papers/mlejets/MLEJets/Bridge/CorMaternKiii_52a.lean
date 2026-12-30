import MLEJets.Bridge.CorMaternKiiiPt_52a

/-!
# `ass:K`(iii) for the Matérn `(τ, a, β)` jet on the paper box

Paper: `supp/part3.tex`, `ass:K`(iii), `ex:globalmatern` (iii) (mean value theorem in `(β, a)`, uniform Gram
convergence of `(1, Λ̄, h²B̄)`).

* **`matKiiiBox_of_gram`**: for every `d ≥ 4`, `a₀ > 0`, any box `mBox4 τl τu al au βl βu` with `0 < al < au`,
  `d < 2βl`, `βl < β₀`, any `0 < hₙ ≤ 1`, `hₙ → 0`, `|D̄| > 0`, and any positive definite limit `Γ` of the normalised
  Whittle information `Δ_hJ_hΔ_h`: `matKiiiBox Dd h τ₀ a₀ β₀ τl τu al au βl βu`.
* **`matKiiiBox_d4`**, **`matKiiiBox_d5`**: the Gram input discharged by `gammaS_b_d4_full`, `gammaS_b_d5_full`.

Proof (as `ncentKiii`): on the near region `|δ_β| ≤ C₀/log(1/h)` the log ratio `ℓ` is bounded (`|ℓ| ≤ M`) and
`|ℓ - ℓ_lin| ≤ K₁δ_β² + K₂(δ_a/X)²` (`matKiii_pointwise`), so `(e^ℓ-1)² ≥ e^{-2M}(ℓ_lin²/2 - (ℓ-ℓ_lin)²)`;
`∫ℓ_lin² ≥ (2c/c_D)|u|²` (Gram), `|C_h|δ_β⁴ ≤ (C₀/L)²|C_g||u|²`, and
`δ_a⁴X⁻⁴ ≤ δ_a⁴(X⁻²/r + a₀⁻⁴1_{‖ω‖≤r})` with `X⁻² ≤ (K/β₀)²s_a²` and `δ_a²∫s_a² ≤ (2/c_D)|u|²`, `r` large: the
remainder is `≤ (c/(2c_D))|u|² + C₁`.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option autoImplicit false

namespace MLEJets.Bridge.MaternD4U

open Real MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton
open MLEJets.Partials19b MLEJets.Bridge MLEJets.Bridge.MaternInfoS MLEJets.Bridge.MaternNuisD3
open MLEJets.Bridge.Cumulant

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {d : ℕ}

local notation "EE" => EuclideanSpace ℝ (Fin d)

lemma measurable_exp_matL (x : Jet 1) : Measurable fun ξ : Fin d → ℝ => Real.exp (matL (d := d) x ξ) := by
  unfold matL
  exact (measurable_const.sub (measurable_const.mul (Real.measurable_log.comp
    (measurable_const.add (contDiff_nsq (n := 0)).continuous.measurable)))).exp

/-- Off the ball `‖ω‖ ≤ r` (sup norm, `r ≥ 1`): `X⁻⁴ ≤ X⁻²/r`; on it `X⁻⁴ ≤ a₀⁻⁴`. -/
lemma inv_X4_le {a₀ r : ℝ} (ha : 0 < a₀) (hr : 1 ≤ r) {h : ℝ} (ω : Fin d → ℝ) :
    ((a₀ + rhoH h ω 0) ^ 2)⁻¹ ^ 2 ≤ ((a₀ + rhoH h ω 0) ^ 2)⁻¹ / r +
      (a₀ ^ 4)⁻¹ * (Metric.closedBall (0 : Fin d → ℝ) r).indicator 1 ω := by
  have hr0 := rhoH_nonneg h ω 0
  set X := a₀ + rhoH h ω 0
  have hX : a₀ ≤ X := by simp only [X]; linarith
  have hX0 : 0 < X := by linarith
  by_cases hω : ω ∈ Metric.closedBall (0 : Fin d → ℝ) r
  · rw [Set.indicator_of_mem hω, Pi.one_apply, mul_one]
    have h1 : (X ^ 2)⁻¹ ^ 2 ≤ (a₀ ^ 4)⁻¹ := by
      have e : (X ^ 2)⁻¹ ^ 2 = (X ^ 4)⁻¹ := by rw [← inv_pow]; ring
      rw [e]; exact inv_anti₀ (by positivity) (pow_le_pow_left₀ ha.le hX 4)
    have h2 : 0 ≤ (X ^ 2)⁻¹ / r := by positivity
    linarith
  · rw [Set.indicator_of_notMem hω, mul_zero, add_zero]
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hω
    have hω' : ¬ ‖ω‖ ≤ r := not_le.2 hω
    rw [pi_norm_le_iff_of_nonneg (by linarith)] at hω'
    simp only [not_forall, not_le] at hω'
    obtain ⟨i, hi⟩ := hω'
    have hsq : r ^ 2 ≤ X := by
      have h1 : r ^ 2 ≤ ω i ^ 2 := by
        rw [Real.norm_eq_abs] at hi; rw [← sq_abs (ω i)]; exact pow_le_pow_left₀ (by linarith) hi.le 2
      have h2 : ω i ^ 2 ≤ rhoH h ω 0 := by
        have : rhoH h ω 0 = ∑ j, ω j ^ 2 := by simp [rhoH]
        rw [this]; exact Finset.single_le_sum (f := fun j => ω j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
      simp only [X]; linarith
    have hrX : r ≤ X := le_trans (by nlinarith) hsq
    rw [sq, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (by linarith) (le_trans hrX (by nlinarith))) (by positivity)

set_option maxHeartbeats 4000000 in
/-- **`ass:K`(iii) for the Matérn `(τ, a, β)` jet on the paper box** (`ex:globalmatern` (iii)), any `d ≥ 4`,
given the Gram limit `Δ_hJ_hΔ_h → Γ`, `Γ ≻ 0`. -/
theorem matKiiiBox_of_gram (hd : 4 ≤ d) {τ₀ a₀ β₀ τl τu al au βl βu : ℝ} (ha : 0 < a₀) (hal : 0 < al)
    (halu : al < au) (hβl : (d : ℝ) < 2 * βl) (hβlo : βl < β₀) {Dd : Set EE}
    (hDd0 : 0 < (volume (closure Dd)).toReal) {h : ℕ → ℝ} (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (htend : Tendsto h atTop (𝓝 0)) {Γ : Matrix (Fin 3) (Fin 3) ℝ}
    (hlim : Tendsto (fun n => P3norm (fun a => centDelta Dd (matL (d := d)) (matX0 τ₀ a₀ β₀) h n a)
      (p3JmatS h (fun n a => centSym (matL (d := d)) (matX0 τ₀ a₀ β₀) (h n) a)
        ((volume (closure Dd)).toReal / (2 * π) ^ d) n)) atTop (𝓝 Γ)) (hΓ : Γ.PosDef) :
    matKiiiBox Dd h τ₀ a₀ β₀ τl τu al au βl βu := by
  intro C0 hC0
  have hd' : (4 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hβ : (d : ℝ) < 2 * β₀ := by linarith
  have hβ0 : 0 < β₀ := by linarith
  set s := βl with hsdef
  have hs0 : 0 ≤ s := by linarith
  obtain ⟨K, hKb⟩ := rhoH_cum_bound (d := d) ha hβl
  have hK0 : 0 ≤ K := by
    have h0 : (0 : Fin d → ℝ) ∈ cellH d 1 :=
      ⟨fun i => by simp; positivity, fun i => by simp; positivity⟩
    obtain ⟨hs1, hs2⟩ := hKb 1 one_pos le_rfl 0 h0
    exact (tsum_nonneg fun q => mul_nonneg (Real.exp_pos _).le (by positivity)).trans hs2
  obtain ⟨K1, K2, Ma, hK1, hK2, hMa, hptw⟩ := matKiii_pointwise (τ₀ := τ₀) hd ha hβ hs0 hal halu hK0
  set V := (volume (closure Dd)).toReal with hV
  set cD := V / (2 * π) ^ d with hcDdef
  have hcD : 0 < cD := by have := pi_pos; positivity
  obtain ⟨c, Cu, hc, hev⟩ := P3_eig_of_tendsto hlim hΓ
  obtain ⟨Cg, hCg⟩ := matern_hG_seq_all (τ₀ := τ₀) hd ha hβ hDd0 hh hh1 htend
  obtain ⟨Kb, hKb0, hbd⟩ := centSym_bounds (matern_assE (τ₀ := τ₀) ha hβ) (matern_assF hd ha) (matU_isOpen a₀ β₀)
    (matX0_mem ha) matL_logScale
  set Lc := |Real.log a₀| + |Real.log (a₀ + d * π ^ 2)| with hLc
  have hLc0 : 0 ≤ Lc := by positivity
  set T := |τu - τ₀| + |τl - τ₀|
  set M := T + C0 * (Lc + K) + 2 * C0 + C0 ^ 2 * K + Ma with hM
  set Da := au + a₀
  have hDa : 0 ≤ Da := by linarith
  set Kβ := (K / β₀) ^ 2
  set r := 1 + 16 * K2 ^ 2 * Da ^ 2 * Kβ / c with hrdef
  have hr1 : 1 ≤ r := by have : 0 ≤ 16 * K2 ^ 2 * Da ^ 2 * Kβ / c := by positivity
                         linarith
  set Bl := Metric.closedBall (0 : Fin d → ℝ) r
  set VB := (volume Bl).toReal
  have hVB : 0 ≤ VB := ENNReal.toReal_nonneg
  set Xc := 8 * cD * C0 ^ 2 * K1 ^ 2 * |Cg| / c with hXc
  have hXc0 : 0 ≤ Xc := by positivity
  have hL := tendsto_log_inv_atTop hh htend
  have hgap : 0 < β₀ - βl := by linarith
  refine ⟨Real.exp (-(2 * M)) * c / (2 * cD), Real.exp (-(2 * M)) * (2 * K2 ^ 2 * Da ^ 4 * (a₀ ^ 4)⁻¹ * VB),
    by positivity, ?_⟩
  filter_upwards [hev, hL.eventually_ge_atTop (1 + Xc + C0 / (β₀ - βl))] with n hn hLn
  intro v hvΘ hvβ
  set hn' := h n
  have hhn := hh n
  have hhn1 := hh1 n
  set L := Real.log (1 / hn') with hLdef
  have hL1 : 1 ≤ L := by
    have : 0 ≤ C0 / (β₀ - βl) := div_nonneg (by linarith) hgap.le
    linarith
  have hL0 : 0 < L := by linarith
  -- the symbols and their integrability
  set S : ℕ → Fin (1 + 2) → (Fin d → ℝ) → ℝ := fun n a => centSym (matL (d := d)) (matX0 τ₀ a₀ β₀) (h n) a with hS
  have hGm : MeasurableSet (gridCube (d := d) hn' 0) := by
    rw [MaternInfoS.gridCube_zero_eq_cellH]; exact measurableSet_Icc
  have hmem : ∀ b, MemLp (S n b) 2 (volume.restrict (gridCube (d := d) hn' 0)) := fun b => by
    have hm : Measurable (S n b) := measurable_centSym (matern_assF hd ha) (matU_isOpen a₀ β₀) (matX0_mem ha) hn' b
    refine (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2 ?_
    refine Integrable.mono' (integrableOn_gridCube (((continuous_centEnv (d := d) (p := 1)
      (γ := fun _ => (2 : ℝ)) hhn b).pow 2).const_mul (Kb ^ 2)) _ _) (hm.pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    show S n b ω ^ 2 ≤ Kb ^ 2 * centEnv (fun _ => (2 : ℝ)) (h n) b ω ^ 2
    rw [← mul_pow]
    exact sq_le_sq.2 (by
      rw [abs_of_nonneg (mul_nonneg hKb0 (centEnv_nonneg _ _ _))]
      exact (hbd hn' hhn hhn1 b ω).1)
  -- the displacement
  obtain ⟨hτlo, hτhi, hal1, hau1, hβlo1, hβhi1⟩ := hvΘ
  set δb := v 2 - β₀ with hδbdef
  set δa := v 1 - a₀ with hδadef
  have hδL : |δb| ≤ C0 / L := hvβ
  have hCL : C0 / L ≤ β₀ - βl := by
    rw [div_le_iff₀ hL0]
    have : C0 / (β₀ - βl) ≤ L := by linarith
    rw [div_le_iff₀ hgap] at this; linarith
  have hδε : |δb| ≤ β₀ - s := hδL.trans hCL
  have hδC : |δb| ≤ C0 := hδL.trans (div_le_self (by linarith) hL1)
  have hδLm : |δb| * L ≤ C0 := by rwa [le_div_iff₀ hL0] at hδL
  have hal1' : al < v 1 := hal1
  have hau1' : v 1 < au := hau1
  have hδaD : |δa| ≤ Da := by rw [abs_le]; constructor <;> linarith
  set τc := (cent β₀ hn' v).1
  have hτ : |τc - τ₀| ≤ T := by
    have h1 : τl < τc := hτlo
    have h2 : τc < τu := hτhi
    rw [abs_le]; constructor
    · linarith [neg_abs_le (τl - τ₀), abs_nonneg (τu - τ₀)]
    · linarith [le_abs_self (τu - τ₀), abs_nonneg (τl - τ₀)]
  -- pointwise bounds
  set lin : (Fin d → ℝ) → ℝ := fun ω => (v 0 - τ₀) * S n 0 ω + δa * S n 1 ω + δb * S n 2 ω with hlin
  set rr : (Fin d → ℝ) → ℝ := fun ω => foldSum hn' (fun ξ => Real.exp (matL (d := d) (cent β₀ hn' v) ξ)) ω /
    foldSum hn' (fun ξ => Real.exp (matL (d := d) (matX0 τ₀ a₀ β₀) ξ)) ω with hrr
  set Wd := 2 * K2 ^ 2 * δa ^ 4 * Kβ / r
  set Wi := 2 * K2 ^ 2 * δa ^ 4 * (a₀ ^ 4)⁻¹
  set Rf : (Fin d → ℝ) → ℝ := fun ω => 2 * K1 ^ 2 * δb ^ 4 + Wd * S n 1 ω ^ 2 + Wi * Bl.indicator 1 ω with hRf
  have hpt : ∀ ω ∈ gridCube (d := d) hn' 0,
      Real.exp (-(2 * M)) / 2 * lin ω ^ 2 - Real.exp (-(2 * M)) * Rf ω * 1 ≤ (rr ω - 1) ^ 2 ∧
      (rr ω - 1) ^ 2 ≤ (Real.exp M + 1) ^ 2 := by
    intro ω hω
    rw [MaternInfoS.gridCube_zero_eq_cellH] at hω
    obtain ⟨hmin, -, -⟩ := rhoH_cell hhn hω
    obtain ⟨hF, hK⟩ := hKb hn' hhn hhn1 ω hω
    obtain ⟨ℓ, hℓ, hlinℓ, hτℓ⟩ := hptw hn' hhn ω hmin hF hK v hδε hal1' hau1'
    have hsa := matKiii_sa_lower (τ₀ := τ₀) hd ha hβ hβlo.le hhn hmin hF hK
    have hx0 := abs_log_x0_le ha hhn hhn1 hω
    have hℓM : |ℓ| ≤ M := by
      have h1 : |δb| * (|Real.log (a₀ + rhoH hn' ω 0)| + K) ≤ C0 * (Lc + K) + 2 * C0 := by
        have : |δb| * (|Real.log (a₀ + rhoH hn' ω 0)| + K) ≤ |δb| * (Lc + K) + 2 * (|δb| * L) := by
          have := mul_le_mul_of_nonneg_left hx0 (abs_nonneg δb); nlinarith
        have h2 : |δb| * (Lc + K) ≤ C0 * (Lc + K) := mul_le_mul_of_nonneg_right hδC (by positivity)
        linarith
      have h3 : δb ^ 2 * K ≤ C0 ^ 2 * K := by
        apply mul_le_mul_of_nonneg_right _ hK0
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hδC 2
      have h4 := abs_sub_abs_le_abs_sub ℓ (τc - τ₀)
      rw [hM]; linarith
    have hrℓ : rr ω = Real.exp ℓ := hℓ
    rw [hrℓ]
    refine kiii_sq_bounds hℓM ?_
    -- `(ℓ - lin)² ≤ Rf ω`
    set X := a₀ + rhoH hn' ω 0
    have hX0 : 0 < X := by have := rhoH_nonneg hn' ω 0; simp only [X]; linarith
    have hlinω : lin ω = (v 0 - τ₀) * centSym (matL (d := d)) (matX0 τ₀ a₀ β₀) hn' 0 ω +
        (v 1 - a₀) * centSym (matL (d := d)) (matX0 τ₀ a₀ β₀) hn' 1 ω +
        (v 2 - β₀) * centSym (matL (d := d)) (matX0 τ₀ a₀ β₀) hn' 2 ω := rfl
    rw [hlinω]
    set t := δa / X
    have h0 : 0 ≤ K1 * δb ^ 2 + K2 * t ^ 2 := by positivity
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hlinℓ 2
    rw [sq_abs] at hsq
    have h2 : (K1 * δb ^ 2 + K2 * t ^ 2) ^ 2 ≤ 2 * K1 ^ 2 * δb ^ 4 + 2 * K2 ^ 2 * t ^ 4 := by
      nlinarith [sq_nonneg (K1 * δb ^ 2 - K2 * t ^ 2)]
    have ht4 : t ^ 4 = δa ^ 4 * ((X ^ 2)⁻¹ ^ 2) := by simp only [t]; field_simp
    have hX4 := inv_X4_le (h := hn') ha hr1 ω
    have hS1 : S n 1 ω = centSym (matL (d := d)) (matX0 τ₀ a₀ β₀) hn' 1 ω := rfl
    have h3 : t ^ 4 ≤ δa ^ 4 * (Kβ * S n 1 ω ^ 2 / r + (a₀ ^ 4)⁻¹ * Bl.indicator 1 ω) := by
      rw [ht4]
      refine mul_le_mul_of_nonneg_left (hX4.trans ?_) (by positivity)
      rw [hS1]
      have := div_le_div_of_nonneg_right hsa (by linarith : (0 : ℝ) ≤ r)
      linarith
    have e : Rf ω = 2 * K1 ^ 2 * δb ^ 4 + 2 * K2 ^ 2 * (δa ^ 4 * (Kβ * S n 1 ω ^ 2 / r +
        (a₀ ^ 4)⁻¹ * Bl.indicator 1 ω)) := by simp only [Rf, Wd, Wi]; ring
    rw [e]
    have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 2 * K2 ^ 2)
    linarith
  -- integrability
  have hlinmem : MemLp lin 2 (volume.restrict (gridCube (d := d) hn' 0)) :=
    (((hmem 0).const_mul (v 0 - τ₀)).add ((hmem 1).const_mul δa)).add ((hmem 2).const_mul δb)
  have hlin2 : IntegrableOn (fun ω => lin ω ^ 2) (gridCube (d := d) hn' 0) := hlinmem.integrable_sq
  have hrmeas : Measurable rr :=
    (measurable_foldSum (measurable_exp_matL _) hn').div (measurable_foldSum (measurable_exp_matL _) hn')
  have hrint : IntegrableOn (fun ω => (rr ω - 1) ^ 2) (gridCube (d := d) hn' 0) := by
    refine Integrable.mono' (integrableOn_gridCube (continuous_const (y := (Real.exp M + 1) ^ 2)) _ _)
      ((hrmeas.sub_const 1).pow_const 2).aestronglyMeasurable (ae_restrict_of_forall_mem hGm fun ω hω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact (hpt ω hω).2
  have h1int : IntegrableOn (fun _ : Fin d → ℝ => (1 : ℝ)) (gridCube (d := d) hn' 0) :=
    integrableOn_gridCube continuous_const _ _
  have hBm : MeasurableSet Bl := Metric.isClosed_closedBall.measurableSet
  have hBfin : volume Bl ≠ ⊤ := (measure_closedBall_lt_top).ne
  have hind : Integrable (Bl.indicator (1 : (Fin d → ℝ) → ℝ)) := by
    rw [integrable_indicator_iff hBm]; exact integrableOn_const hBfin
  have hS1int : IntegrableOn (fun ω => S n 1 ω ^ 2) (gridCube (d := d) hn' 0) := (hmem 1).integrable_sq
  have hc1 : IntegrableOn (fun _ : Fin d → ℝ => 2 * K1 ^ 2 * δb ^ 4) (gridCube (d := d) hn' 0) :=
    integrableOn_gridCube continuous_const _ _
  have hRint : IntegrableOn Rf (gridCube (d := d) hn' 0) :=
    (hc1.add (hS1int.const_mul Wd)).add (hind.integrableOn.const_mul Wi)
  have hfint : IntegrableOn (fun ω => Real.exp (-(2 * M)) / 2 * lin ω ^ 2 - Real.exp (-(2 * M)) * Rf ω * 1)
      (gridCube (d := d) hn' 0) := by
    refine (hlin2.const_mul _).sub ?_
    simpa using hRint.const_mul (Real.exp (-(2 * M)))
  have hmono := setIntegral_mono_on hfint hrint hGm fun ω hω => (hpt ω hω).1
  rw [integral_sub (hlin2.const_mul _) (by simpa using hRint.const_mul (Real.exp (-(2 * M)))),
    integral_const_mul] at hmono
  simp only [mul_one] at hmono
  rw [integral_const_mul] at hmono
  set vol := ∫ _ in gridCube (d := d) hn' 0, (1 : ℝ) with hvol
  set I := ∫ ω in gridCube (d := d) hn' 0, lin ω ^ 2 with hI
  set I1 := ∫ ω in gridCube (d := d) hn' 0, S n 1 ω ^ 2 with hI1
  set Iind := ∫ ω in gridCube (d := d) hn' 0, Bl.indicator (1 : (Fin d → ℝ) → ℝ) ω with hIind
  have hRval : ∫ ω in gridCube (d := d) hn' 0, Rf ω = 2 * K1 ^ 2 * δb ^ 4 * vol + Wd * I1 + Wi * Iind := by
    have hcv : ∫ _ in gridCube (d := d) hn' 0, (2 * K1 ^ 2 * δb ^ 4 : ℝ) = 2 * K1 ^ 2 * δb ^ 4 * vol := by
      simp only [hvol, ← integral_const_mul, mul_one]
    have eR : Rf = ((fun _ : Fin d → ℝ => 2 * K1 ^ 2 * δb ^ 4) + fun ω => Wd * S n 1 ω ^ 2) +
        fun ω => Wi * Bl.indicator 1 ω := rfl
    rw [eR, integral_add' (hc1.add (hS1int.const_mul Wd)) (hind.integrableOn.const_mul Wi),
      integral_add' hc1 (hS1int.const_mul Wd)]
    show (∫ _ in gridCube (d := d) hn' 0, (2 * K1 ^ 2 * δb ^ 4 : ℝ)) +
      (∫ ω in gridCube (d := d) hn' 0, Wd * S n 1 ω ^ 2) +
      (∫ ω in gridCube (d := d) hn' 0, Wi * Bl.indicator 1 ω) = _
    rw [hcv, integral_const_mul, integral_const_mul]
  rw [hRval] at hmono
  -- the quadratic form
  set Δn := fun b => centDelta Dd (matL (d := d)) (matX0 τ₀ a₀ β₀) h n b with hΔn
  set J := fun b => cD / 2 * ∫ ω in gridCube (d := d) hn' 0, S n b ω * S n b ω with hJ
  have hJpos : ∀ b, 0 < J b := fun b =>
    mul_pos (by positivity) (integral_centSym_sq_pos hd ha hβ hhn hhn1 b)
  have hΔJ : ∀ b, Δn b = J b ^ (-(1 : ℝ) / 2) := fun b => rfl
  have hΔpos : ∀ b, 0 < Δn b := fun b => by rw [hΔJ]; exact Real.rpow_pos_of_pos (hJpos b) _
  have hΔsq : ∀ b, Δn b ^ 2 * J b = 1 := fun b => by
    rw [hΔJ, ← Real.rpow_natCast, ← Real.rpow_mul (hJpos b).le]
    norm_num
    rw [Real.rpow_neg_one, inv_mul_cancel₀ (hJpos b).ne']
  set u : P3Vec (1 + 2) := WithLp.toLp 2 fun b => (v b - ofJet (matX0 τ₀ a₀ β₀) b) /
    centDelta Dd (matL (d := d)) (matX0 τ₀ a₀ β₀) h n b with hu
  have hof0 : ofJet (matX0 τ₀ a₀ β₀) 0 = τ₀ := ofJet_tau _
  have hof1 : ofJet (matX0 τ₀ a₀ β₀) 1 = a₀ := ofJet_theta (matX0 τ₀ a₀ β₀) 0
  have hof2 : ofJet (matX0 τ₀ a₀ β₀) 2 = β₀ := ofJet_beta (matX0 τ₀ a₀ β₀)
  have hu1 : u 1 = δa / Δn 1 := by simp [u, hof1, Δn, δa]
  have hu2 : u 2 = δb / Δn 2 := by simp [u, hof2, Δn, δb]
  have hIS : I = p3SymSqS h S n (fun c => v c - ofJet (matX0 τ₀ a₀ β₀) c) := by
    simp only [I, p3SymSqS]
    refine congrArg _ (funext fun ω => ?_)
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, lin, δb, δa]
    rw [show ((ofJet (matX0 τ₀ a₀ β₀)).ofLp 0) = τ₀ from hof0,
      show ((ofJet (matX0 τ₀ a₀ β₀)).ofLp (Fin.succ 0)) = a₀ from hof1,
      show ((ofJet (matX0 τ₀ a₀ β₀)).ofLp (Fin.succ (Fin.succ 0))) = β₀ from hof2]
    simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
    ring
  have hQ : P3qf (P3norm Δn (p3JmatS h S cD n)) u = cD / 2 * I := by
    rw [hu, qf_norm_toLp (fun b => (hΔpos b).ne'), hIS, p3SymSqS_expand hmem, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [p3JmatS, Matrix.of_apply]; ring
  have hqf := (hn u).1
  rw [hQ] at hqf
  have hnorm3 : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
      sq_abs, sq_abs, sq_abs]
  -- `|C_h|δ_β² ≤ |Cg|·|u|²`
  have hvolJ : vol ≤ Cg * J 2 := by
    refine le_trans ?_ (hCg n 2)
    refine setIntegral_mono_on h1int (integrableOn_gridCube ((continuous_centEnv (d := d) (p := 1)
      (γ := fun _ => (2 : ℝ)) hhn 2).pow 2) _ _) hGm fun ω _ => ?_
    have h1 : 1 ≤ centEnv (p := 1) (fun _ => (2 : ℝ)) hn' 2 ω := by
      have := one_le_LambdaBar hn' (dualLattice (d := d) hn') ω
      rwa [← centEnv_beta (γ := fun _ => (2 : ℝ))] at this
    exact one_le_pow₀ h1
  have hu2sq : u 2 ^ 2 = δb ^ 2 * J 2 := by
    rw [hu2, div_pow, div_eq_iff (pow_ne_zero 2 (hΔpos 2).ne'), mul_assoc, mul_comm (J 2), hΔsq 2, mul_one]
  have hu1sq : u 1 ^ 2 = δa ^ 2 * J 1 := by
    rw [hu1, div_pow, div_eq_iff (pow_ne_zero 2 (hΔpos 1).ne'), mul_assoc, mul_comm (J 1), hΔsq 1, mul_one]
  have hn2 : u 2 ^ 2 ≤ ‖u‖ ^ 2 := by rw [hnorm3]; nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
  have hn1 : u 1 ^ 2 ≤ ‖u‖ ^ 2 := by rw [hnorm3]; nlinarith [sq_nonneg (u 0), sq_nonneg (u 2)]
  have hvol0 : 0 ≤ vol := integral_nonneg fun _ => zero_le_one
  have hvolδ : vol * δb ^ 2 ≤ |Cg| * ‖u‖ ^ 2 := by
    have h1 : vol * δb ^ 2 ≤ Cg * J 2 * δb ^ 2 := mul_le_mul_of_nonneg_right hvolJ (sq_nonneg _)
    have h2 : Cg * J 2 * δb ^ 2 = Cg * u 2 ^ 2 := by rw [hu2sq]; ring
    have h3 : Cg * u 2 ^ 2 ≤ |Cg| * ‖u‖ ^ 2 :=
      mul_le_mul (le_abs_self _) hn2 (sq_nonneg _) (abs_nonneg _)
    linarith
  have hδ2 : δb ^ 2 ≤ (C0 / L) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hδL 2
  -- remainder 1: `2K₁²δ_β⁴|C_h| ≤ c/(4c_D)|u|²`
  have hR1 : 2 * K1 ^ 2 * δb ^ 4 * vol ≤ c / (4 * cD) * ‖u‖ ^ 2 := by
    have e : 2 * K1 ^ 2 * δb ^ 4 * vol = 2 * K1 ^ 2 * δb ^ 2 * (vol * δb ^ 2) := by ring
    rw [e]
    have hXL : Xc ≤ L := by
      have : 0 ≤ C0 / (β₀ - βl) := div_nonneg (by linarith) hgap.le
      linarith
    have hLX : Xc ≤ L ^ 2 := by nlinarith
    have hsmall : 2 * K1 ^ 2 * (C0 / L) ^ 2 * |Cg| ≤ c / (4 * cD) := by
      rw [div_pow, show 2 * K1 ^ 2 * (C0 ^ 2 / L ^ 2) * |Cg| = (2 * K1 ^ 2 * C0 ^ 2 * |Cg|) / L ^ 2 by ring,
        div_le_div_iff₀ (by positivity) (by positivity)]
      calc 2 * K1 ^ 2 * C0 ^ 2 * |Cg| * (4 * cD) = c * Xc := by rw [hXc]; field_simp; ring
        _ ≤ c * L ^ 2 := mul_le_mul_of_nonneg_left hLX hc.le
    calc 2 * K1 ^ 2 * δb ^ 2 * (vol * δb ^ 2) ≤ 2 * K1 ^ 2 * (C0 / L) ^ 2 * (|Cg| * ‖u‖ ^ 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hδ2 (by positivity)) hvolδ (by positivity) (by positivity)
      _ = 2 * K1 ^ 2 * (C0 / L) ^ 2 * |Cg| * ‖u‖ ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hsmall (sq_nonneg _)
  -- remainder 2: `W_d ∫ s_a² ≤ c/(4c_D)|u|²`
  have hI1J : I1 = 2 / cD * J 1 := by
    simp only [I1, J, sq]; field_simp
  have hR2 : Wd * I1 ≤ c / (4 * cD) * ‖u‖ ^ 2 := by
    have hδa2 : δa ^ 2 ≤ Da ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hδaD 2
    have e : Wd * I1 = 2 * K2 ^ 2 * δa ^ 2 * Kβ / r * (2 / cD) * u 1 ^ 2 := by
      rw [hI1J, hu1sq]; simp only [Wd]; ring
    rw [e]
    have hr0 : 0 < r := by linarith
    have hkey : 2 * K2 ^ 2 * Da ^ 2 * Kβ / r * (2 / cD) ≤ c / (4 * cD) := by
      rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
      have : 16 * K2 ^ 2 * Da ^ 2 * Kβ ≤ c * r := by
        rw [hrdef, mul_add, mul_one, mul_div_cancel₀ _ hc.ne']; linarith [hc]
      nlinarith [hcD]
    calc 2 * K2 ^ 2 * δa ^ 2 * Kβ / r * (2 / cD) * u 1 ^ 2 ≤
          2 * K2 ^ 2 * Da ^ 2 * Kβ / r * (2 / cD) * ‖u‖ ^ 2 := by
          refine mul_le_mul ?_ hn1 (sq_nonneg _) (by positivity)
          have : 0 ≤ 2 * K2 ^ 2 * Kβ / r * (2 / cD) := by positivity
          calc 2 * K2 ^ 2 * δa ^ 2 * Kβ / r * (2 / cD) = 2 * K2 ^ 2 * Kβ / r * (2 / cD) * δa ^ 2 := by ring
            _ ≤ 2 * K2 ^ 2 * Kβ / r * (2 / cD) * Da ^ 2 := mul_le_mul_of_nonneg_left hδa2 this
            _ = _ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hkey (sq_nonneg _)
  -- remainder 3: `W_i ∫ 1_B ≤ 2K₂²D_a⁴a₀⁻⁴|B|`
  have hR3 : Wi * Iind ≤ 2 * K2 ^ 2 * Da ^ 4 * (a₀ ^ 4)⁻¹ * VB := by
    have hI0 : 0 ≤ Iind := integral_nonneg fun ω => Set.indicator_nonneg (fun _ _ => zero_le_one) ω
    have hIle : Iind ≤ VB := by
      refine (setIntegral_le_integral hind (Eventually.of_forall fun ω =>
        Set.indicator_nonneg (fun _ _ => zero_le_one) ω)).trans (le_of_eq ?_)
      rw [integral_indicator_one hBm]; rfl
    have hδa4 : δa ^ 4 ≤ Da ^ 4 := by
      rw [show δa ^ 4 = |δa| ^ 4 by rw [pow_abs, abs_of_nonneg (by positivity)]]
      exact pow_le_pow_left₀ (abs_nonneg _) hδaD 4
    simp only [Wi]
    calc 2 * K2 ^ 2 * δa ^ 4 * (a₀ ^ 4)⁻¹ * Iind ≤ 2 * K2 ^ 2 * Da ^ 4 * (a₀ ^ 4)⁻¹ * Iind := by
          gcongr
      _ ≤ _ := by gcongr
  have hIlow : 2 * c / cD * ‖u‖ ^ 2 ≤ I := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hcD]; nlinarith
  have he := Real.exp_pos (-(2 * M))
  show Real.exp (-(2 * M)) * c / (2 * cD) * ‖u‖ ^ 2 -
      Real.exp (-(2 * M)) * (2 * K2 ^ 2 * Da ^ 4 * (a₀ ^ 4)⁻¹ * VB) ≤
    ∫ ω in gridCube (d := d) hn' 0, (rr ω - 1) ^ 2
  refine le_trans ?_ hmono
  have hsum : 2 * K1 ^ 2 * δb ^ 4 * vol + Wd * I1 + Wi * Iind ≤
      c / (2 * cD) * ‖u‖ ^ 2 + 2 * K2 ^ 2 * Da ^ 4 * (a₀ ^ 4)⁻¹ * VB := by
    have : c / (4 * cD) * ‖u‖ ^ 2 + c / (4 * cD) * ‖u‖ ^ 2 = c / (2 * cD) * ‖u‖ ^ 2 := by field_simp; ring
    linarith
  have h4 : Real.exp (-(2 * M)) / 2 * (2 * c / cD * ‖u‖ ^ 2) ≤ Real.exp (-(2 * M)) / 2 * I :=
    mul_le_mul_of_nonneg_left hIlow (by positivity)
  have h5 := mul_le_mul_of_nonneg_left hsum he.le
  have e1 : Real.exp (-(2 * M)) / 2 * (2 * c / cD * ‖u‖ ^ 2) =
      Real.exp (-(2 * M)) * c / (2 * cD) * ‖u‖ ^ 2 + Real.exp (-(2 * M)) * (c / (2 * cD) * ‖u‖ ^ 2) := by
    field_simp; ring
  linarith

end MLEJets.Bridge.MaternD4U

namespace MLEJets.Bridge.MaternD4U

open Real MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton
open MLEJets.Partials19b MLEJets.Bridge MLEJets.Bridge.MaternInfoS

variable {d : ℕ}

/-- **R1 closed, `d = 4`**: `ass:K`(iii) for the Matérn `(τ, a, β)` jet on any paper box (`0 < al < au`,
`2 < βl < β₀`), any spacings `0 < hₙ ≤ 1`, `hₙ → 0`, `|D̄| > 0`. -/
theorem matKiiiBox_d4 {τ₀ a₀ β₀ τl τu al au βl βu : ℝ} (ha : 0 < a₀) (hal : 0 < al) (halu : al < au)
    (hβl : ((4 : ℕ) : ℝ) < 2 * βl) (hβlo : βl < β₀) {Dd : Set (EuclideanSpace ℝ (Fin 4))}
    (hDd0 : 0 < (volume (closure Dd)).toReal) {h : ℕ → ℝ} (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (htend : Tendsto h atTop (𝓝 0)) :
    matKiiiBox Dd h τ₀ a₀ β₀ τl τu al au βl βu := by
  have hβ : ((4 : ℕ) : ℝ) < 2 * β₀ := by linarith
  exact matKiiiBox_of_gram (le_refl 4) ha hal halu hβl hβlo hDd0 hh hh1 htend
    (matern_hG2 (τ₀ := τ₀) (le_refl 4) ha hβ (fun hs hpos hT a b => (gammaS_b_d4_full (τ₀ := τ₀) hDd0
      (by exact_mod_cast hβ) ha).2.2.2.2.2.1.limit hs hpos hT a b) hh htend)
    (gammaS_b_d4_full (τ₀ := τ₀) hDd0 (by exact_mod_cast hβ) ha).2.2.2.2.2.1.posDef

/-- **R1 closed, `d ≥ 5`**: `ass:K`(iii) for the Matérn `(τ, a, β)` jet on any paper box. -/
theorem matKiiiBox_d5 (hd5 : 5 ≤ d) {τ₀ a₀ β₀ τl τu al au βl βu : ℝ} (ha : 0 < a₀) (hal : 0 < al)
    (halu : al < au) (hβl : ((d : ℕ) : ℝ) < 2 * βl) (hβlo : βl < β₀) {Dd : Set (EuclideanSpace ℝ (Fin d))}
    (hDd0 : 0 < (volume (closure Dd)).toReal) {h : ℕ → ℝ} (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (htend : Tendsto h atTop (𝓝 0)) :
    matKiiiBox Dd h τ₀ a₀ β₀ τl τu al au βl βu := by
  have hβ : ((d : ℕ) : ℝ) < 2 * β₀ := by linarith
  exact matKiiiBox_of_gram (by omega) ha hal halu hβl hβlo hDd0 hh hh1 htend
    (matern_hG2 (τ₀ := τ₀) (by omega : 4 ≤ d) ha hβ (fun hs hpos hT a b =>
      (gammaS_b_d5_full (τ₀ := τ₀) hd5 hDd0 hβ ha).2.2.2.2.2.limit hs hpos hT a b) hh htend)
    (gammaS_b_d5_full (τ₀ := τ₀) hd5 hDd0 hβ ha).2.2.2.2.2.posDef

end MLEJets.Bridge.MaternD4U
