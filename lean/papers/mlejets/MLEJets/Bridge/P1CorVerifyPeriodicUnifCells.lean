import MLEJets.Bridge.P1CorVerifyPeriodicUnifRTh
import MLEJets.Bridge.P1CorVerifyPeriodicCellsEnv

/-!
# `cor:verify`(b), periodic designs: cell oscillation hypotheses for `r_ϑf₀`, uniformly in `ϑ`

Paper: `supp/part1.tex`, l.474 ("`O(osc_R)`") and l.494-497, for `g_ϑ = r_ϑf₀`. The relative oscillation
`|Re y^*(G'_h[g_ϑ](ω) − G'_h[g_ϑ](k))y| ≤ εm̄_{ϑ−ϑ₀}(k)Re y^*G'_h[f₀](k)y` for `|ω − k| ≤ R`, `|k| ≥ ρ + R`, with `ρ`
independent of `ϑ ∈ Θ` (`quad_Gp_rTh_osc_unif`, from `rThR_f0_slow_unif`), and the cell hypotheses `hGs`, `hMs`
of `taperCols_info_ge_integral_rTh` with `ε'_m = ε'm̄_{ϑ−ϑ₀}(k_m)` (`cell_slow_hyps_rTh`).

* `mbarD_abs_le`, `rThR_f0_abs_le_poly`;
* **`quad_Gp_rTh_osc_unif`**, **`cell_slow_hyps_rTh`**.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.Bridge.P1ScoreFamily

open Real MeasureTheory Matrix GaussianLean GaussianLean.Taper GaussianLean.Poisson MLEJets.Periodic
  MLEJets.Periodic.PerPattern
open GaussianLean.Skeleton GaussianLean.Skeleton.LK GaussianLean.R1 MLEJets.Part1Lower
open Set Pointwise

variable {d : ℕ} {q p : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] (P : P1ScoreFamily q N d)

local notation "E" => EuclideanSpace ℝ (Fin d)

lemma mbarD_abs_le (δ : Fin q → ℝ) (ξ : Fin d → ℝ) :
    |P.mbarD δ ξ| ≤ ((∑ a, |δ a|) * P.C0) * (1 + ‖ξ‖) ^ (-P.s) := by
  rw [mbarD, abs_mul, abs_of_nonneg (P.mbar_nonneg δ ξ), mul_assoc]
  exact mul_le_mul (P.mbar_le_sum δ ξ) (P.f0R_le ξ) (abs_nonneg _)
    (Finset.sum_nonneg fun a _ => abs_nonneg _)

lemma rThR_f0_abs_le_poly {θ : Fin q → ℝ} (hθ : θ ∈ P.U) (ξ : Fin d → ℝ) :
    |P.rThR θ ξ * P.f0R ξ| ≤
      ((Real.exp (P.Cℓ * (q * P.RU)) * P.Cℓ) * ((∑ a, |(θ - P.θ0) a|) * P.C0)) * (1 + ‖ξ‖) ^ (-P.s) := by
  have hCe : 0 ≤ Real.exp (P.Cℓ * (q * P.RU)) * P.Cℓ := mul_nonneg (Real.exp_pos _).le P.Cℓ_nonneg
  refine (P.rThR_f0_abs_le hθ ξ).trans ?_
  have := mul_le_mul_of_nonneg_left ((le_abs_self _).trans (P.mbarD_abs_le (θ - P.θ0) ξ)) hCe
  calc _ ≤ _ := this
    _ = _ := by ring

/-- **`O(osc_R)` relative to the envelope, for `r_ϑf₀`, uniformly in `ϑ ∈ Θ`**. -/
theorem quad_Gp_rTh_osc_unif (Pat : PerPattern d p) {Θ : Set (Fin q → ℝ)} (hΘU : Θ ⊆ P.U) (hθ0 : P.θ0 ∈ Θ)
    (Lω : (Fin q → ℝ) → E → (E →L[ℝ] ℝ)) {A : ℝ}
    (hLd : ∀ θ ∈ Θ, ∀ ω : E, ω ≠ 0 → HasFDerivAt (P.ℓ θ P.η0) (Lω θ ω) ω)
    (hLdiff : ∀ θ ∈ Θ, ∀ ω : E, ω ≠ 0 →
      ‖Lω θ ω - Lω P.θ0 ω‖ ≤ A * ∑ a, |θ a - P.θ0 a| * (wP (P.γ a) ω * wP 1 ω))
    (hslow : ∀ R η : ℝ, 0 < η → ∃ ρ : ℝ, ∀ ξ : E, ρ ≤ ‖ξ‖ → ∀ ζ, ‖ζ‖ ≤ R →
      P.f0R (WithLp.ofLp ξ) ≤ (1 + η) * P.f0R (WithLp.ofLp (ξ - ζ))) (R ε : ℝ) (hε : 0 < ε) :
    ∃ ρ : ℝ, ∀ θ ∈ Θ, ∀ h, 0 < h → ∀ k ω : Fin d → ℝ, k ∈ Pat.cell h → ρ + R ≤ ‖(WithLp.toLp 2 k : E)‖ →
      ‖(WithLp.toLp 2 (ω - k) : E)‖ ≤ R → ∀ y : Fin p → ℂ,
      |(star y ⬝ᵥ (Pat.Gp h (fun v => P.rThR θ v * P.f0R v) ω *ᵥ y)).re -
          (star y ⬝ᵥ (Pat.Gp h (fun v => P.rThR θ v * P.f0R v) k *ᵥ y)).re| ≤
        ε * P.mbar (θ - P.θ0) k * (star y ⬝ᵥ (Pat.Gp h P.f0R k *ᵥ y)).re := by
  obtain ⟨ρ, hρ⟩ := P.rThR_f0_slow_unif hΘU hθ0 Lω hLd hLdiff hslow R ε hε
  refine ⟨ρ, fun θ hθ h hh k ω hk hkρ hωk y => ?_⟩
  have hθU := hΘU hθ
  have hR0 : 0 ≤ R := (norm_nonneg _).trans hωk
  have hs1 := Pat.summable_als (g := fun v => P.rThR θ v * P.f0R v) hh P.s_gt (P.rThR_f0_abs_le_poly hθU) ω
  have hs2 := Pat.summable_als (g := fun v => P.rThR θ v * P.f0R v) hh P.s_gt (P.rThR_f0_abs_le_poly hθU) k
  have hs3 := Pat.summable_als hh P.s_gt P.f0R_le k
  refine Pat.abs_quad_Gp_sub_le (g := fun v => P.rThR θ v * P.f0R v) (f := P.f0R) hh.ne' hs1 hs2 hs3
    (fun l => ?_) y
  have e : (WithLp.toLp 2 (Pat.als h ω l) : E) = WithLp.toLp 2 (ω - k) + WithLp.toLp 2 (Pat.als h k l) := by
    rw [← WithLp.toLp_add]; congr 1; simp only [PerPattern.als]; abel
  have hkl := Pat.norm_als_ge hk l
  have hn : ρ ≤ ‖(WithLp.toLp 2 (Pat.als h k l) : E)‖ := by linarith
  have := hρ θ hθ _ _ hn hωk
  rw [← e, WithLp.ofLp_toLp, WithLp.ofLp_toLp] at this
  refine this.trans ?_
  rw [mbarD, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (P.mbar_anti _ hkl) hε.le) (P.f0R_pos _).le

/-- **The slow-variation hypotheses on the lattice cells for `r_ϑf₀`, uniformly in `ϑ ∈ Θ`**
(`cell_slow_hyps_rel` with `g_ϑ` and `ε'_m = ε'm̄_{ϑ−ϑ₀}(k_m)`). -/
theorem cell_slow_hyps_rTh (Pat : PerPattern d p) {Θ : Set (Fin q → ℝ)} (hΘU : Θ ⊆ P.U) (hθ0 : P.θ0 ∈ Θ)
    (Lω : (Fin q → ℝ) → E → (E →L[ℝ] ℝ)) {A : ℝ}
    (hLd : ∀ θ ∈ Θ, ∀ ω : E, ω ≠ 0 → HasFDerivAt (P.ℓ θ P.η0) (Lω θ ω) ω)
    (hLdiff : ∀ θ ∈ Θ, ∀ ω : E, ω ≠ 0 →
      ‖Lω θ ω - Lω P.θ0 ω‖ ≤ A * ∑ a, |θ a - P.θ0 a| * (wP (P.γ a) ω * wP 1 ω))
    (hslow : ∀ R η : ℝ, 0 < η → ∃ ρ : ℝ, ∀ ξ : E, ρ ≤ ‖ξ‖ → ∀ ζ, ‖ζ‖ ≤ R →
      P.f0R (WithLp.ofLp ξ) ≤ (1 + η) * P.f0R (WithLp.ofLp (ξ - ζ)))
    {L : ℝ} (hL : 0 < L) {η' ε' : ℝ} (hη' : 0 < η') (hε' : 0 < ε') :
    ∃ ρ₁ : ℝ, ∀ θ ∈ Θ, ∀ h, 0 < h → ∀ m : Fin d → ℤ, WithLp.ofLp (lat L m) ∈ Pat.cell h → ρ₁ ≤ ‖lat L m‖ →
      (∀ ω ∈ PerPattern.cellQ L m, ∀ y : Fin p → ℂ,
        (star y ⬝ᵥ (Pat.Gp h P.f0R (WithLp.ofLp (lat L m)) *ᵥ y)).re ≤
          (1 + η') * (star y ⬝ᵥ (Pat.Gp h P.f0R ω *ᵥ y)).re) ∧
      (∀ ω ∈ PerPattern.cellQ L m, ∀ y : Fin p → ℂ,
        |(star y ⬝ᵥ (Pat.Gp h (fun v => P.rThR θ v * P.f0R v) ω *ᵥ y)).re -
            (star y ⬝ᵥ (Pat.Gp h (fun v => P.rThR θ v * P.f0R v) (WithLp.ofLp (lat L m)) *ᵥ y)).re| ≤
          ε' * P.mbar (θ - P.θ0) (WithLp.ofLp (lat L m)) *
            (star y ⬝ᵥ (Pat.Gp h P.f0R (WithLp.ofLp (lat L m)) *ᵥ y)).re) := by
  set R := 2 * π / L * √d / 2
  obtain ⟨ρG, hρG⟩ := P.quad_Gp_slow_fam Pat hslow R η' hη'
  obtain ⟨ρM, hρM⟩ := P.quad_Gp_rTh_osc_unif Pat hΘU hθ0 Lω hLd hLdiff hslow R ε' hε'
  refine ⟨|ρG| + |ρM| + R, fun θ hθ h hh m hm hρ => ⟨fun ω hω y => ?_, fun ω hω y => ?_⟩⟩
  · have hn : ρG + R ≤ ‖(WithLp.toLp 2 (WithLp.ofLp (lat L m)) : E)‖ := by
      rw [WithLp.toLp_ofLp]; linarith [le_abs_self ρG, abs_nonneg ρM]
    exact (hρG h hh _ ω hm hn (PerPattern.cellQ_dist_le hL hω) y).2
  · have hn : ρM + R ≤ ‖(WithLp.toLp 2 (WithLp.ofLp (lat L m)) : E)‖ := by
      rw [WithLp.toLp_ofLp]; linarith [le_abs_self ρM, abs_nonneg ρG]
    exact hρM θ hθ h hh _ ω hm hn (PerPattern.cellQ_dist_le hL hω) y

/-- The envelope constant `C_e = e^{C_ℓqR_U}C_ℓ` of `rTh_env`. -/
def CeR : ℝ := Real.exp (P.Cℓ * (q * P.RU)) * P.Cℓ

lemma CeR_nonneg : 0 ≤ P.CeR := mul_nonneg (Real.exp_pos _).le P.Cℓ_nonneg

/-- `|r_ϑf₀(k_l(ω))| ≤ C_em̄_{ϑ−ϑ₀}(ω)f₀(k_l(ω))` for `ω` in the cell (every alias is at least as long). -/
lemma rTh_abs_le_cell (Pat : PerPattern d p) {h : ℝ} {ω : Fin d → ℝ} (hω : ω ∈ Pat.cell h) {θ : Fin q → ℝ}
    (hθ : θ ∈ P.U) (k : Fin d → ℤ) :
    |P.rThR θ (Pat.als h ω k) * P.f0R (Pat.als h ω k)| ≤ P.CeR * P.mbar (θ - P.θ0) ω * P.f0R (Pat.als h ω k) := by
  refine (P.rThR_f0_abs_le hθ _).trans ?_
  rw [mbarD, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (P.mbar_anti _ (Pat.norm_als_ge hω k)) P.CeR_nonneg)
    (P.f0R_pos _).le

/-- `(C m̄_v)² ≤ qC²Σ_av_a²m_a²` (Cauchy–Schwarz), any constant `C`. -/
lemma mbar_sq_le_const (C : ℝ) (v : Fin q → ℝ) (ω : Fin d → ℝ) :
    (C * P.mbar v ω) ^ 2 ≤ q * C ^ 2 * ∑ a, v a ^ 2 * wN (P.γ a) ‖(WithLp.toLp 2 ω : E)‖ ^ 2 := by
  have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun a => |v a| * wN (P.γ a) ‖(WithLp.toLp 2 ω : E)‖)
  simp only [Finset.card_univ, Fintype.card_fin, mul_pow, sq_abs] at this
  rw [mul_pow, mbar]
  calc C ^ 2 * (∑ a, |v a| * wN (P.γ a) ‖(WithLp.toLp 2 ω : E)‖) ^ 2 ≤
      C ^ 2 * (q * ∑ a, v a ^ 2 * wN (P.γ a) ‖(WithLp.toLp 2 ω : E)‖ ^ 2) :=
        mul_le_mul_of_nonneg_left this (sq_nonneg _)
    _ = _ := by ring

/-- **The excluded outer shell for `r_ϑf₀`** (`excluded_shell` with `C_e`, `v = ϑ−ϑ₀`; `C` independent of `h, δ, ϑ`). -/
theorem excluded_shell_rTh (Pat : PerPattern d p) (hD : Pat.Distinct) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ h δ : ℝ, 0 < h → 0 ≤ δ → δ ≤ 1 / 2 → ∀ θ ∈ P.U,
    ∫ ω in Pat.shell h δ, Pat.trI h P.f0R (fun v => P.rThR θ v * P.f0R v) (fun v => P.rThR θ v * P.f0R v) ω ≤
      C * δ * ∑ a, (θ - P.θ0) a ^ 2 * ∫ ω in Pat.cell h, wN (P.γ a) ‖(WithLp.toLp 2 ω : E)‖ ^ 2 := by
  choose Ca hCa hsh using fun a : Fin q => Pat.shell_integral_le (P.γ_nonneg a)
  set C0 := ∑ a, Ca a
  have hC0 : 0 ≤ C0 := Finset.sum_nonneg fun a _ => hCa a
  refine ⟨p * (q * P.CeR ^ 2) * C0, by positivity, fun h δ hh hδ0 hδ2 θ hθ => ?_⟩
  set v : Fin q → ℝ := θ - P.θ0 with hv
  have hS := Pat.measurableSet_shell hh δ
  have hsub := Pat.shell_subset h δ
  have h1 := P.excluded_freq_rTh Pat hD hh hθ P.CeR_nonneg (P.rTh_env θ hθ) hsub hS
  have hwi : ∀ a, IntegrableOn (fun ω : Fin d → ℝ => wN (P.γ a) ‖(WithLp.toLp 2 ω : E)‖ ^ 2) (Pat.cell h) :=
    fun a => by simpa using integrableOn_cell_wN_sq Pat hh 1 (P.γ a)
  have h2 : ∫ ω in Pat.shell h δ, (P.CeR * P.mbar v ω) ^ 2 ≤
      q * P.CeR ^ 2 * ∑ a, (θ - P.θ0) a ^ 2 * ∫ ω in Pat.shell h δ, wN (P.γ a) ‖(WithLp.toLp 2 ω : E)‖ ^ 2 := by
    have hint : IntegrableOn (fun ω => q * P.CeR ^ 2 * ∑ a, (θ - P.θ0) a ^ 2 * wN (P.γ a) ‖(WithLp.toLp 2 ω : E)‖ ^ 2)
        (Pat.shell h δ) :=
      ((integrable_finsetSum _ fun a _ => ((hwi a).mono_set hsub).const_mul ((θ - P.θ0) a ^ 2))).const_mul _
    have hint0 : IntegrableOn (fun ω => (P.CeR * P.mbar v ω) ^ 2) (Pat.shell h δ) :=
      ((continuous_const.mul (P.continuous_mbar v)).pow 2).continuousOn.integrableOn_compact
        (Pat.isCompact_cell hh) |>.mono_set hsub
    refine (setIntegral_mono_on hint0 hint hS fun ω _ => P.mbar_sq_le_const P.CeR v ω).trans (le_of_eq ?_)
    rw [integral_const_mul, integral_finsetSum _ fun a _ => ((hwi a).mono_set hsub).const_mul ((θ - P.θ0) a ^ 2)]
    simp only [integral_const_mul]
  have h3 : ∀ a, (θ - P.θ0) a ^ 2 * ∫ ω in Pat.shell h δ, wN (P.γ a) ‖(WithLp.toLp 2 ω : E)‖ ^ 2 ≤
      C0 * δ * ((θ - P.θ0) a ^ 2 * ∫ ω in Pat.cell h, wN (P.γ a) ‖(WithLp.toLp 2 ω : E)‖ ^ 2) := by
    intro a
    have hI0 : 0 ≤ ∫ ω in Pat.cell h, wN (P.γ a) ‖(WithLp.toLp 2 ω : E)‖ ^ 2 :=
      setIntegral_nonneg (Pat.cell_measurable h) fun ω _ => sq_nonneg _
    have hCaC : Ca a ≤ C0 := Finset.single_le_sum (f := Ca) (fun b _ => hCa b) (Finset.mem_univ a)
    calc (θ - P.θ0) a ^ 2 * ∫ ω in Pat.shell h δ, wN (P.γ a) ‖(WithLp.toLp 2 ω : E)‖ ^ 2 ≤
        (θ - P.θ0) a ^ 2 * (Ca a * δ * ∫ ω in Pat.cell h, wN (P.γ a) ‖(WithLp.toLp 2 ω : E)‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (hsh a h δ hh hδ0 hδ2) (sq_nonneg _)
      _ ≤ (θ - P.θ0) a ^ 2 * (C0 * δ * ∫ ω in Pat.cell h, wN (P.γ a) ‖(WithLp.toLp 2 ω : E)‖ ^ 2) := by
          gcongr
      _ = _ := by ring
  have h4 := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => h3 a
  rw [← Finset.mul_sum] at h4
  have hp : (0 : ℝ) ≤ p := Nat.cast_nonneg _
  have hq : (0 : ℝ) ≤ q * P.CeR ^ 2 := by positivity
  calc ∫ ω in Pat.shell h δ, Pat.trI h P.f0R (fun v => P.rThR θ v * P.f0R v) (fun v => P.rThR θ v * P.f0R v) ω
      ≤ p * ∫ ω in Pat.shell h δ, (P.CeR * P.mbar v ω) ^ 2 := h1
    _ ≤ p * (q * P.CeR ^ 2 * ∑ a, (θ - P.θ0) a ^ 2 * ∫ ω in Pat.shell h δ, wN (P.γ a) ‖(WithLp.toLp 2 ω : E)‖ ^ 2) :=
        mul_le_mul_of_nonneg_left h2 hp
    _ ≤ p * (q * P.CeR ^ 2 * (C0 * δ * ∑ a, (θ - P.θ0) a ^ 2 * ∫ ω in Pat.cell h,
          wN (P.γ a) ‖(WithLp.toLp 2 ω : E)‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h4 hq) hp
    _ = _ := by ring

/-- **The excluded ball for `r_ϑf₀`**. -/
theorem excluded_ball_rTh (Pat : PerPattern d p) (hD : Pat.Distinct) {h : ℝ} (hh : 0 < h) {θ : Fin q → ℝ} (hθ : θ ∈ P.U) (ρ : ℝ) :
    ∫ ω in Pat.cell h ∩ {ω | ‖(WithLp.toLp 2 ω : E)‖ < ρ}, Pat.trI h P.f0R (fun v => P.rThR θ v * P.f0R v) (fun v => P.rThR θ v * P.f0R v) ω ≤
      p * (q * P.CeR ^ 2 * ∑ a, (θ - P.θ0) a ^ 2) * (volume (Metric.ball (0 : E) ρ)).toReal := by
  set v : Fin q → ℝ := θ - P.θ0 with hv
  set S := Pat.cell h ∩ {ω | ‖(WithLp.toLp 2 ω : E)‖ < ρ}
  have hB : MeasurableSet {ω : Fin d → ℝ | ‖(WithLp.toLp 2 ω : E)‖ < ρ} :=
    measurableSet_lt (Continuous.measurable (by fun_prop)) measurable_const
  have hSm : MeasurableSet S := (Pat.cell_measurable h).inter hB
  have hSc : S ⊆ Pat.cell h := inter_subset_left
  have h1 := P.excluded_freq_rTh Pat hD hh hθ P.CeR_nonneg (P.rTh_env θ hθ) hSc hSm
  have hpre : {ω : Fin d → ℝ | ‖(WithLp.toLp 2 ω : E)‖ < ρ} =
      (WithLp.toLp 2 : (Fin d → ℝ) → E) ⁻¹' Metric.ball (0 : E) ρ := by
    ext ω; simp
  have hvolB : volume {ω : Fin d → ℝ | ‖(WithLp.toLp 2 ω : E)‖ < ρ} = volume (Metric.ball (0 : E) ρ) := by
    rw [hpre, (PiLp.volume_preserving_toLp (Fin d)).measure_preimage measurableSet_ball.nullMeasurableSet]
  have hSf : volume S < ⊤ :=
    (measure_mono hSc).trans_lt (Pat.volume_cell_lt_top hh)
  set Kc := q * P.CeR ^ 2 * ∑ a, (θ - P.θ0) a ^ 2
  have hK0 : 0 ≤ Kc := by positivity
  have h2 : ∫ ω in S, (P.CeR * P.mbar v ω) ^ 2 ≤ ∫ _ω in S, Kc := by
    refine setIntegral_mono_on ?_ (integrableOn_const hSf.ne) hSm fun ω _ => ?_
    · exact ((continuous_const.mul (P.continuous_mbar v)).pow 2).continuousOn.integrableOn_compact
        (Pat.isCompact_cell hh) |>.mono_set hSc
    · refine (P.mbar_sq_le_const P.CeR v ω).trans ?_
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => ?_) (by positivity)
      have hw0 := wN_nonneg (P.γ a) ‖(WithLp.toLp 2 ω : E)‖
      have hw1 := wN_le_one (P.γ_nonneg a) ‖(WithLp.toLp 2 ω : E)‖
      have : wN (P.γ a) ‖(WithLp.toLp 2 ω : E)‖ ^ 2 ≤ 1 := by nlinarith
      nlinarith [sq_nonneg (v a)]
  rw [setIntegral_const, smul_eq_mul] at h2
  have h3 : volume.real S ≤ (volume (Metric.ball (0 : E) ρ)).toReal := by
    rw [measureReal_def, ← hvolB]
    exact ENNReal.toReal_mono (by rw [hvolB]; exact measure_ball_lt_top.ne) (measure_mono inter_subset_right)
  have hp : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  calc ∫ ω in S, Pat.trI h P.f0R (fun v => P.rThR θ v * P.f0R v) (fun v => P.rThR θ v * P.f0R v) ω ≤ p * ∫ ω in S, (P.CeR * P.mbar v ω) ^ 2 := h1
    _ ≤ p * (volume.real S * Kc) := mul_le_mul_of_nonneg_left h2 hp
    _ ≤ p * ((volume (Metric.ball (0 : E) ρ)).toReal * Kc) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h3 hK0) hp
    _ = _ := by ring

/-- **The lattice-cell integral against the full cell integral, for `r_ϑf₀`** (`integral_cells_ge_fam`; `C` independent
of `ϑ ∈ U`). -/
theorem integral_cells_ge_rTh (Pat : PerPattern d p) (hD : Pat.Distinct) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {h c c' L ρ₀ : ℝ}, 0 < h → 1 / 2 ≤ c' → c' ≤ c → c < 1 → 0 < L →
      2 * (2 * π / L * √d / 2) ≤ (c - c') * (2 * π / h / √(frob Pat.Bᵀ)) →
      2 * π / L * √d / 2 ≤ (1 - c) * (π / (h * √(frob Pat.Bᵀ))) →
      ∀ K : Finset (Fin d → ℤ), (∀ m ∈ K, WithLp.ofLp (lat L m) ∈ c • Pat.cell h) →
      (∀ m, WithLp.ofLp (lat L m) ∈ c • Pat.cell h → ρ₀ ≤ ‖lat L m‖ → m ∈ K) → ∀ θ ∈ P.U,
      (∫ ω in Pat.cell h, Pat.trI h P.f0R (fun v => P.rThR θ v * P.f0R v) (fun v => P.rThR θ v * P.f0R v) ω) -
          C * (1 - c') * (∑ a, (θ - P.θ0) a ^ 2 * ∫ ω in Pat.cell h, wN (P.γ a) ‖(WithLp.toLp 2 ω : E)‖ ^ 2) -
          p * (q * P.CeR ^ 2 * ∑ a, (θ - P.θ0) a ^ 2) *
            (volume (Metric.ball (0 : E) (ρ₀ + 2 * π / L * √d / 2))).toReal ≤
        ∫ ω in ⋃ m ∈ K, PerPattern.cellQ L m, Pat.trI h P.f0R (fun v => P.rThR θ v * P.f0R v) (fun v => P.rThR θ v * P.f0R v) ω := by
  obtain ⟨C, hC0, hsh⟩ := P.excluded_shell_rTh Pat hD
  refine ⟨C, hC0, fun {h c c' L ρ₀} hh hc' hcc hc1 hL hr1 hr2 K hKc hK θ hθ => ?_⟩
  set v : Fin q → ℝ := θ - P.θ0 with hv
  set ρ' := ρ₀ + 2 * π / L * √d / 2
  set S₂ := Pat.cell h ∩ {ω | ‖(WithLp.toLp 2 ω : E)‖ < ρ'}
  set A := (c' • Pat.cell h) ∩ {ω : Fin d → ℝ | ρ' ≤ ‖(WithLp.toLp 2 ω : E)‖}
  set U := ⋃ m ∈ K, PerPattern.cellQ (d := d) L m
  have hc'0 : 0 < c' := by linarith
  have hAm : MeasurableSet A := (Pat.measurableSet_smul_cell hh c').inter
    (measurableSet_le measurable_const (Continuous.measurable (by fun_prop)))
  have hUm : MeasurableSet U := Finset.measurableSet_biUnion K fun m _ => PerPattern.measurableSet_cellQ L m
  have hCm := Pat.cell_measurable h
  have hS₁m := Pat.measurableSet_shell hh (1 - c')
  have hS₂m : MeasurableSet S₂ := hCm.inter (measurableSet_lt (Continuous.measurable (by fun_prop)) measurable_const)
  have hAU : A ⊆ U := by
    rintro ω ⟨hω, hωρ⟩
    obtain ⟨m, hm, hωm⟩ := Pat.exists_mem_cellQ hh hc'0 hcc hL hr1 K hK hω hωρ
    exact mem_biUnion hm hωm
  have hUC : U ⊆ Pat.cell h := iUnion₂_subset fun m hm => Pat.cellQ_subset_cell hh (by linarith) hc1 hL hr2 (hKc m hm)
  have hcov : Pat.cell h \ A ⊆ Pat.shell h (1 - c') ∪ S₂ := by
    rintro ω ⟨hω, hωA⟩
    by_cases h1 : ω ∈ c' • Pat.cell h
    · right
      refine ⟨hω, ?_⟩
      by_contra h2
      simp only [mem_ofPred_eq, not_lt] at h2
      exact hωA ⟨h1, h2⟩
    · left
      refine ⟨hω, ?_⟩
      rwa [sub_sub_cancel]
  have hsf : ∀ ω, Summable fun k => P.f0R (Pat.als h ω k) := fun ω => Pat.summable_als hh P.s_gt P.f0R_le ω
  have hsg : ∀ ω, Summable fun k => P.rThR θ (Pat.als h ω k) * P.f0R (Pat.als h ω k) := fun ω =>
    Pat.summable_als (g := fun v => P.rThR θ v * P.f0R v) hh P.s_gt (P.rThR_f0_abs_le_poly hθ) ω
  have hF : ∀ ω ∈ Pat.cell h, 0 ≤ Pat.trI h P.f0R (fun v => P.rThR θ v * P.f0R v) (fun v => P.rThR θ v * P.f0R v) ω := fun ω _ =>
    Pat.trace_G_sq_nonneg (Pat.G_posDef hD hh.ne' (hsf ω) fun _ => P.f0R_pos _)
  have hcpt : IsCompact (Pat.cell h) := Pat.isCompact_cell hh
  have hFi : IntegrableOn (Pat.trI h P.f0R (fun v => P.rThR θ v * P.f0R v) (fun v => P.rThR θ v * P.f0R v)) (Pat.cell h) :=
    Pat.integrableOn_trI (ga := (fun v => P.rThR θ v * P.f0R v)) (gb := (fun v => P.rThR θ v * P.f0R v)) hD hh.ne' P.measurable_f0R
      (P.measurable_rThR_f0R θ) (P.measurable_rThR_f0R θ)
      (fun _ => P.f0R_pos _) (fun ω _ => hsf ω) (fun ω _ => hsg ω) (fun ω _ => hsg ω)
      (fun ω hω k => P.rTh_abs_le_cell Pat hω hθ k) (fun ω hω k => P.rTh_abs_le_cell Pat hω hθ k)
      (((continuous_const.mul (P.continuous_mbar v)).pow 2).add
        ((continuous_const.mul (P.continuous_mbar v)).pow 2) |>.continuousOn.integrableOn_compact hcpt)
  have H := integral_ge_sub_excluded volume hAm hUm hCm hS₁m hS₂m hAU hUC (Pat.shell_subset h (1 - c'))
    inter_subset_left hcov hF hFi
  have hshell := hsh h (1 - c') hh (by linarith) (by linarith) θ hθ
  have hball : ∫ ω in S₂, Pat.trI h P.f0R (fun v => P.rThR θ v * P.f0R v) (fun v => P.rThR θ v * P.f0R v) ω ≤
      p * (q * P.CeR ^ 2 * ∑ a, (θ - P.θ0) a ^ 2) * (volume (Metric.ball (0 : E) ρ')).toReal := P.excluded_ball_rTh Pat hD hh hθ ρ'
  linarith

/-- **The fixed-`h` lower bound for `r_ϑf₀` against the full cell integral of the `Ĩ^per` integrand, uniformly in
`ϑ ∈ Θ ∖ {ϑ₀}`** (`taperCols_info_ge_cells_env` for the family; all constants before `ϑ`). -/
theorem taperCols_info_ge_cells_rTh (Pat : PerPattern d p) (hD : Pat.Distinct)
    {Θ : Set (Fin q → ℝ)} (hΘU : Θ ⊆ P.U) (hθ0 : P.θ0 ∈ Θ)
    (Lω : (Fin q → ℝ) → E → (E →L[ℝ] ℝ)) {A : ℝ}
    (hLd : ∀ θ ∈ Θ, ∀ ω : E, ω ≠ 0 → HasFDerivAt (P.ℓ θ P.η0) (Lω θ ω) ω)
    (hLdiff : ∀ θ ∈ Θ, ∀ ω : E, ω ≠ 0 →
      ‖Lω θ ω - Lω P.θ0 ω‖ ≤ A * ∑ a, |θ a - P.θ0 a| * (wP (P.γ a) ω * wP 1 ω))
    (hslow : ∀ R η : ℝ, 0 < η → ∃ ρ : ℝ, ∀ ξ : E, ρ ≤ ‖ξ‖ → ∀ ζ, ‖ζ‖ ≤ R →
      P.f0R (WithLp.ofLp ξ) ≤ (1 + η) * P.f0R (WithLp.ofLp (ξ - ζ)))
    {χ : E → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0)
    (a : Fin d → ℝ) {L : ℝ} (hL : 0 < L) (hsupp : Function.support χ ⊆ cube a L) {B : ℝ}
    (hB : ∀ x, |χ x| ≤ B) {r N Cχ : ℝ} (hr : (d : ℝ) < r) (hrN : r ≤ N) (hc : Continuous (cplx χ))
    (hN : (d : ℝ) < N) (hg : Decay (cplx χ) N) (hCχ : 0 ≤ Cχ)
    (hF : ∀ ξ, ‖angFT (cplx χ) ξ‖ ≤ Cχ * (1 + ‖ξ‖) ^ (-N))
    (hFc : Continuous (angFT (cplx χ))) (hFr : GaussianLean.Taper.RapidDecay (angFT (cplx χ))) (M' : ℝ)
    (hM' : 0 ≤ M') :
    ∃ C, 0 ≤ C ∧ ∃ Csh, 0 ≤ Csh ∧ ∃ κ, 0 < κ ∧ ∀ η > 0, ∀ η' > 0, ∀ ε' > 0, ∃ ρ₀ : ℝ, ∀ θ ∈ Θ, θ ≠ P.θ0 →
      ∀ {h : ℝ}, 0 < h → h ≤ 1 → ∀ {cs c' : ℝ}, 1 / 2 ≤ c' → c' ≤ cs → cs < 1 →
      2 * (2 * π / L * √d / 2) ≤ (cs - c') * (2 * π / h / √(frob Pat.Bᵀ)) →
      2 * π / L * √d / 2 ≤ (1 - cs) * (π / (h * √(frob Pat.Bᵀ))) →
      ∀ {n : ℕ} (rr : Fin n → Fin p) (lam : Fin n → Fin d → ℤ),
      (∀ r₀ l, cplx χ (WithLp.toLp 2 (Pat.tpt h r₀ l)) ≠ 0 → ∃ j, rr j = r₀ ∧ lam j = l) →
      (∀ i j, rr i = rr j → lam i = lam j → i = j) →
      (GaussianLean.specCov volume (fun j => (WithLp.toLp 2 (Pat.tpt h (rr j) (lam j)) : E))
        (fun ω => P.f0R (WithLp.ofLp ω))).PosDef →
      ∀ K : Finset (Fin d → ℤ), (∀ m ∈ K, WithLp.ofLp (lat L m) ∈ cs • Pat.cell h) →
      (∀ m ∈ K, ρ₀ ≤ ‖lat L m‖) →
      (∀ m, WithLp.ofLp (lat L m) ∈ cs • Pat.cell h → ρ₀ ≤ ‖lat L m‖ → m ∈ K) →
      ∀ {M : ℕ} (e : Fin M ≃ K × Fin p), ∀ {ε δ : ℝ}, ε ≤ 1 → 0 < δ →
      0 < ∑ m ∈ K, Pat.trI h P.f0R ((fun v => P.rThR θ v * P.f0R v)) ((fun v => P.rThR θ v * P.f0R v)) (WithLp.ofLp (lat L m)) →
      p / (κ * h ^ P.s) * Pat.qKapS h r N Cχ ((1 - cs) * π / (h * √(frob Pat.Bᵀ))) * (∫ ω, |P.rThR θ ω * P.f0R ω|) *
          √(p * K.card * ∑ m ∈ K, Pat.trI h P.f0R ((fun v => P.rThR θ v * P.f0R v)) ((fun v => P.rThR θ v * P.f0R v)) (WithLp.ofLp (lat L m))) +
          (h ^ d * |Pat.B.det|)⁻¹ ^ 2 * (C * (1 + (1 - cs) * π / (h * √(frob Pat.Bᵀ))) ^ (-M') + η) *
            √(p * (∑ m ∈ K, P.mbar (θ - P.θ0) (WithLp.ofLp (lat L m)) ^ 2) *
              ∑ m ∈ K, Pat.trI h P.f0R ((fun v => P.rThR θ v * P.f0R v)) ((fun v => P.rThR θ v * P.f0R v)) (WithLp.ofLp (lat L m))) ≤
        ε * ((h ^ d * |Pat.B.det|)⁻¹ ^ 2 * (∫ ζ, ‖angFT (cplx χ) ζ‖ ^ 2) *
          ∑ m ∈ K, Pat.trI h P.f0R ((fun v => P.rThR θ v * P.f0R v)) ((fun v => P.rThR θ v * P.f0R v)) (WithLp.ofLp (lat L m))) →
      (1 - ε) ^ 2 * ((h ^ d * |Pat.B.det|)⁻¹ ^ 2 * (∫ ζ, ‖angFT (cplx χ) ζ‖ ^ 2)) ^ 2 /
          (Pat.sharpGS h r N Cχ L B (∫ x, χ x ^ 2) η (∫ ω, |P.f0R ω|) K.card (κ * h ^ P.s)
              ((1 - cs) * π / (h * √(frob Pat.Bᵀ))) *
            Pat.sharpG1 h r N Cχ (∫ x, χ x ^ 2) η (∫ ω, |P.f0R ω|) (κ * h ^ P.s)
              ((1 - cs) * π / (h * √(frob Pat.Bᵀ)))) *
        ((((∫ ω in Pat.cell h, Pat.trI h P.f0R ((fun v => P.rThR θ v * P.f0R v)) ((fun v => P.rThR θ v * P.f0R v)) ω) -
              Csh * (1 - c') * (∑ a, (θ - P.θ0) a ^ 2 * ∫ ω in Pat.cell h, wN (P.γ a) ‖(WithLp.toLp 2 ω : E)‖ ^ 2) -
              p * (q * P.CeR ^ 2 * ∑ a, (θ - P.θ0) a ^ 2) * (volume (Metric.ball (0 : E) (ρ₀ + 2 * π / L * √d / 2))).toReal) /
            ((2 * π / L) ^ d * (1 + η') ^ 2) -
          (1 + δ⁻¹) * p * (ε' ^ 2 * ((q * ∑ a, (θ - P.θ0) a ^ 2 * ((2 ^ P.γ a) ^ 2 *
            ∫ ω in Pat.cell h, wN (P.γ a) ‖(WithLp.toLp 2 ω : E)‖ ^ 2)) / (2 * π / L) ^ d))) / (1 + δ)) ≤
      ((GaussianLean.specCov volume (fun j => (WithLp.toLp 2 (Pat.tpt h (rr j) (lam j)) : E))
          (fun ω => P.f0R (WithLp.ofLp ω)))⁻¹ *
        GaussianLean.specCov volume (fun j => (WithLp.toLp 2 (Pat.tpt h (rr j) (lam j)) : E))
          (fun ω => P.rThR θ (WithLp.ofLp ω) * P.f0R (WithLp.ofLp ω)) *
        (GaussianLean.specCov volume (fun j => (WithLp.toLp 2 (Pat.tpt h (rr j) (lam j)) : E))
          (fun ω => P.f0R (WithLp.ofLp ω)))⁻¹ *
        GaussianLean.specCov volume (fun j => (WithLp.toLp 2 (Pat.tpt h (rr j) (lam j)) : E))
          (fun ω => P.rThR θ (WithLp.ofLp ω) * P.f0R (WithLp.ofLp ω))).trace := by
  obtain ⟨C, hC0, H⟩ := P.taperCols_info_ge_integral_rTh Pat hΘU hθ0 Lω hLd hLdiff hslow hχ hne a hL hsupp hB hr hrN hc hN hg
    hCχ hF hFc hFr M' hM'
  obtain ⟨Csh, hCsh0, hcells⟩ := P.integral_cells_ge_rTh Pat hD
  obtain ⟨κ, hκ, hfloor⟩ := P.Gp_floor_fam Pat hD
  refine ⟨C, hC0, Csh, hCsh0, κ, hκ, fun η hη η' hη' ε' hε' => ?_⟩
  obtain ⟨ρ, hρ⟩ := H η hη
  obtain ⟨ρ₁, hρ₁⟩ := P.cell_slow_hyps_rTh Pat hΘU hθ0 Lω hLd hLdiff hslow hL hη' hε'
  set ρc := 2 * π / L * √d / 2
  refine ⟨max (max ρ ρ₁) ρc, fun θ hθ hne0 {h} hh hh1 {cs c'} hc' hcc hcs1 hr1 hr2 {n} rr lam hcov hinj hPD K hKin hKρ0 hKall
    {M} e {ε δ} hε hδ hT hrel => ?_⟩
  have hθU := hΘU hθ
  set v : Fin q → ℝ := θ - P.θ0 with hv
  have hcs0 : 0 < cs := by linarith
  have hKc : ∀ m ∈ K, WithLp.ofLp (lat L m) ∈ Pat.cell h := fun m hm => by
    obtain ⟨k', hk', hk⟩ := hKin m hm
    have hk2 : cs • k' = WithLp.ofLp (lat L m) := hk
    rw [← hk2]; exact Pat.smul_mem_cell hh hcs0.le hcs1.le hk'
  have hρ0 : ∀ m ∈ K, ρ ≤ ‖lat L m‖ := fun m hm =>
    (le_max_left _ _).trans ((le_max_left _ _).trans (hKρ0 m hm))
  have hρ1 : ∀ m ∈ K, ρ₁ ≤ ‖lat L m‖ := fun m hm =>
    (le_max_right _ _).trans ((le_max_left _ _).trans (hKρ0 m hm))
  have hρc : ∀ m ∈ K, ρc ≤ ‖lat L m‖ := fun m hm => (le_max_right _ _).trans (hKρ0 m hm)
  set t := (1 - cs) * π / (h * √(frob Pat.Bᵀ))
  have hF0 : 0 < √(frob Pat.Bᵀ) := Real.sqrt_pos.2 (frob_pos Pat.Bᵀ)
  have ht : 0 < t := by simp only [t]; have : 0 < 1 - cs := by linarith
                        positivity
  have hK : ∀ m ∈ K, Pat.KIn h t (WithLp.ofLp (lat L m)) := fun m hm => Pat.KIn_lat hh hcs0 hcs1 (hKin m hm)
  have hKρ : ∀ q' : Fin d → ℤ, ∀ m ∈ K, ρ ≤ ‖lat L m + WithLp.toLp 2 ((2 * Real.pi / h) • Pat.dual q')‖ :=
    fun q' m hm => Pat.le_norm_lat_add_dual hh hcs0.le hcs1.le (hKin m hm) (hρ0 m hm) q'
  have hsf : ∀ ω, Summable fun l => P.f0R (Pat.als h ω l) := fun ω => Pat.summable_als hh P.s_gt P.f0R_le ω
  choose S hS using fun m : Fin d → ℤ =>
    Pat.exists_whiten_Gp hD hh.ne' (hsf (WithLp.ofLp (lat L m))) (fun _ => P.f0R_pos _)
  have hc0 : 0 < κ * h ^ P.s := mul_pos hκ (Real.rpow_pos_of_pos hh _)
  have hSc : ∀ m ∈ K, ∀ y : Fin p → ℂ, κ * h ^ P.s * (star y ⬝ᵥ y).re ≤
      (star y ⬝ᵥ (Pat.Gp h P.f0R (WithLp.ofLp (lat L m)) *ᵥ y)).re := fun m hm y =>
    hfloor h hh hh1 _ (hKc m hm) y
  have hIχ := IsTaper.integral_sq_pos hχ hne
  have hIf : 0 ≤ ∫ ω, |P.f0R ω| := integral_nonneg fun _ => abs_nonneg _
  have hG0 := Pat.sharpGS_pos hh (r := r) (N := N) (Bχ := B) K.card hCχ ht.le hL.le hIχ hη hIf hc0
  have hG1 := Pat.sharpG1_pos hh (r := r) (N := N) hCχ ht.le hIχ hη.le hIf hc0
  -- the cells
  have hQsub : ∀ m ∈ K, PerPattern.cellQ L m ⊆ Pat.cell h := fun m hm =>
    Pat.cellQ_subset_cell hh hcs0.le hcs1 hL hr2 (hKin m hm)
  have hsg : ∀ ω, Summable fun l => P.rThR θ (Pat.als h ω l) * P.f0R (Pat.als h ω l) := fun ω =>
    Pat.summable_als (g := (fun v => P.rThR θ v * P.f0R v)) hh P.s_gt (P.rThR_f0_abs_le_poly hθU) ω
  have hTI : IntegrableOn (Pat.trI h P.f0R (fun v => P.rThR θ v * P.f0R v) (fun v => P.rThR θ v * P.f0R v)) (Pat.cell h) :=
    Pat.integrableOn_trI (ga := (fun v => P.rThR θ v * P.f0R v)) (gb := (fun v => P.rThR θ v * P.f0R v)) hD hh.ne' P.measurable_f0R
      (P.measurable_rThR_f0R θ) (P.measurable_rThR_f0R θ)
      (fun _ => P.f0R_pos _) (fun ω _ => hsf ω) (fun ω _ => hsg ω) (fun ω _ => hsg ω)
      (fun ω hω k => P.rTh_abs_le_cell Pat hω hθU k) (fun ω hω k => P.rTh_abs_le_cell Pat hω hθU k)
      (((continuous_const.mul (P.continuous_mbar v)).pow 2).add
        ((continuous_const.mul (P.continuous_mbar v)).pow 2) |>.continuousOn.integrableOn_compact
          (Pat.isCompact_cell hh))
  have hν0 : 0 < (2 * π / L) ^ d := by positivity
  set ε'm : (Fin d → ℤ) → ℝ := fun m => ε' * P.mbar v (WithLp.ofLp (lat L m))
  have hε'm : ∀ m ∈ K, 0 ≤ ε'm m := fun m _ => mul_nonneg hε'.le (P.mbar_nonneg v _)
  have hGs : ∀ m ∈ K, ∀ ω ∈ PerPattern.cellQ L m, ∀ y : Fin p → ℂ,
      (star y ⬝ᵥ (Pat.Gp h P.f0R (WithLp.ofLp (lat L m)) *ᵥ y)).re ≤
        (1 + η') * (star y ⬝ᵥ (Pat.Gp h P.f0R ω *ᵥ y)).re := fun m hm =>
    (hρ₁ θ hθ h hh m (hKc m hm) (hρ1 m hm)).1
  have hMs : ∀ m ∈ K, ∀ ω ∈ PerPattern.cellQ L m, ∀ y : Fin p → ℂ,
      |(star y ⬝ᵥ (Pat.Gp h ((fun v => P.rThR θ v * P.f0R v)) ω *ᵥ y)).re -
          (star y ⬝ᵥ (Pat.Gp h ((fun v => P.rThR θ v * P.f0R v)) (WithLp.ofLp (lat L m)) *ᵥ y)).re| ≤
        ε'm m * (star y ⬝ᵥ (Pat.Gp h P.f0R (WithLp.ofLp (lat L m)) *ᵥ y)).re := fun m hm => by
    exact (hρ₁ θ hθ h hh m (hKc m hm) (hρ1 m hm)).2
  have Hmain := hρ θ hθ hne0 hh hh1 rr lam hcov hinj K hKc ht hK hKρ hc0 S (fun m _ => hS m) hSc e hPD hT hG0 hG1 hε hrel
    (PerPattern.cellQ L) (fun m _ => PerPattern.measurableSet_cellQ L m) (PerPattern.cellQ_disjoint hL _) hν0
    (fun m _ => PerPattern.real_volume_cellQ hL m) (fun m _ => PerPattern.volume_cellQ_lt_top hL m)
    (fun m hm => hTI.mono_set (hQsub m hm)) ε'm hη'.le hε'm hδ hGs hMs
  -- the covered integral against the full cell integral
  have hcov' := hcells (h := h) (c := cs) (c' := c') (L := L) (ρ₀ := max (max ρ ρ₁) ρc) hh hc' hcc hcs1 hL hr1 hr2 K
    hKin hKall θ hθU
  -- the oscillation error
  have hmb := P.sum_mbar_sq_cells_le hL K hρc (Pat.cell_measurable h) (Pat.volume_cell_lt_top hh) hQsub v
  have hE2 : ∑ m ∈ K, ε'm m ^ 2 ≤ ε' ^ 2 * ((q * ∑ a, v a ^ 2 * ((2 ^ P.γ a) ^ 2 *
      ∫ ω in Pat.cell h, wN (P.γ a) ‖(WithLp.toLp 2 ω : E)‖ ^ 2)) / (2 * π / L) ^ d) := by
    have e1 : ∑ m ∈ K, ε'm m ^ 2 = ε' ^ 2 * ∑ m ∈ K, P.mbar v (WithLp.ofLp (lat L m)) ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => ?_; simp only [ε'm]; ring
    rw [e1]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    rw [le_div_iff₀ hν0, mul_comm]
    exact hmb
  -- monotonicity in the covered integral and in the oscillation error
  set Coef := (1 - ε) ^ 2 * ((h ^ d * |Pat.B.det|)⁻¹ ^ 2 * (∫ ζ, ‖angFT (cplx χ) ζ‖ ^ 2)) ^ 2 /
    (Pat.sharpGS h r N Cχ L B (∫ x, χ x ^ 2) η (∫ ω, |P.f0R ω|) K.card (κ * h ^ P.s) t *
      Pat.sharpG1 h r N Cχ (∫ x, χ x ^ 2) η (∫ ω, |P.f0R ω|) (κ * h ^ P.s) t)
  have hCoef : 0 ≤ Coef := by
    have := mul_pos hG0 hG1
    positivity
  refine le_trans (mul_le_mul_of_nonneg_left ?_ hCoef) Hmain
  have hD1 : 0 < (2 * π / L) ^ d * (1 + η') ^ 2 := by positivity
  have hδ1 : 0 < 1 + δ := by linarith
  rw [div_le_div_iff_of_pos_right hδ1]
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have hδi : 0 ≤ 1 + δ⁻¹ := by have := inv_pos.2 hδ; linarith
  have h1 := div_le_div_of_nonneg_right hcov' hD1.le
  have h2 := mul_le_mul_of_nonneg_left hE2 (mul_nonneg hδi hp0)
  linarith

end MLEJets.Bridge.P1ScoreFamily
