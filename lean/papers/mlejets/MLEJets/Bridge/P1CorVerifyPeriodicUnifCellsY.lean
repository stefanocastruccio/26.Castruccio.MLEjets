import MLEJets.Bridge.P1CorVerifyPeriodicUnifCells
import MLEJets.Bridge.P1CorVerifyPeriodicCellsY

/-!
# `cor:verify`(b), periodic designs: the fixed-`h` taper bound for `r_ϑf₀` with `hT` and `hrel` reduced, uniform in `ϑ`

Paper: `supp/part1.tex`, l.466-486 and l.494-497. `taperCols_info_ge_cells_env_Y` for the family `g_ϑ = r_ϑf₀`:
all constants (`C, C_sh, κ, ρ₀`) are chosen before `ϑ ∈ Θ ∖ {ϑ₀}`; the explicit lower bound is `YlowG` with
`X = ∫_Ctr𝓑_ϑ²`, `W = Σ_a(ϑ−ϑ₀)_a²∫_Cm_a²`, `W₂ = qΣ_a(ϑ−ϑ₀)_a²(2^{γ_a})²∫_Cm_a²` and the ball term
`p·qC_e²|ϑ−ϑ₀|²|B(0,ρ₀+ρ_c)|`. The error terms are thus *additive* multiples of `Σ_a(ϑ−ϑ₀)_a²∫_Cm_a²`
(`≲ |Δ_h⁻¹(ϑ−ϑ₀)|²` by Assumption C), as needed for `hOut`.

* `YlowG`, **`taperCols_info_ge_cells_rTh_Y`**;
* `mul_sub_sq_div_le_of_rel`, **`taperCols_info_ge_cells_rTh_Y0`** (no conditional hypotheses: additive threshold).

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.Periodic

/-- The explicit lower bound of the block sum for a general envelope: `((X − C_sh(1−c')W − Bl)/(ν(1+η')²) −
(1+δ⁻¹)p_cε'²W₂/ν)/(1+δ)` (`Ylow` with `q(2^γ)²W` replaced by a free `W₂`). -/
def YlowG (X W Bl ν η' δ ε' Csh c' pc W2 : ℝ) : ℝ :=
  ((X - Csh * (1 - c') * W - Bl) / (ν * (1 + η') ^ 2) - (1 + δ⁻¹) * pc * (ε' ^ 2 * (W2 / ν))) / (1 + δ)

end MLEJets.Periodic

namespace MLEJets.Bridge.P1ScoreFamily

open Real MeasureTheory Matrix Set GaussianLean GaussianLean.Taper GaussianLean.Poisson MLEJets.Periodic
  MLEJets.Periodic.PerPattern Pointwise
open GaussianLean.Skeleton GaussianLean.Skeleton.LK GaussianLean.R1 MLEJets.Part1Lower

variable {d : ℕ} {q p : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] (P : P1ScoreFamily q N d)

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **`taperCols_info_ge_cells_rTh` with `hT` and the relative-error condition reduced to the cell integral**, uniformly
in `ϑ ∈ Θ ∖ {ϑ₀}` (the analogue of `taperCols_info_ge_cells_env_Y` for `g_ϑ = r_ϑf₀`; `W = Σ_aδ_a²∫_Cm_a²`,
`W₂ = qΣ_aδ_a²(2^{γ_a})²∫_Cm_a²`, `δ = ϑ−ϑ₀`).
The block sum `T = Σ_mtrI_h(k_m)` is bounded below by the same expression `Y = Ylow(…)` that appears in the conclusion
(`trI_sum_ge_integral` + `integral_cells_ge_fam` + `sum_mbar_sq_cells_le`), and `Σ_mw_m² ≤ (2^γ)²∫_Cm_b²/ν`
(`sum_wN_sq_cells_le`), so the hypotheses become `Y > 0` and `κ√(p|K|) + X√(p(2^γ)²∫_Cm_b²/ν) ≤ εa√Y`
(`rel_of_sqrt`). -/
theorem taperCols_info_ge_cells_rTh_Y (Pat : PerPattern d p) (hD : Pat.Distinct)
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
      ∀ {M : ℕ} (e : Fin M ≃ K × Fin p), ∀ {ε δ : ℝ}, 0 ≤ ε → ε ≤ 1 → 0 < δ →
      0 < YlowG (∫ ω in Pat.cell h, Pat.trI h P.f0R (fun v => P.rThR θ v * P.f0R v) (fun v => P.rThR θ v * P.f0R v) ω)
          (∑ a, (θ - P.θ0) a ^ 2 * ∫ ω in Pat.cell h, wN (P.γ a) ‖(WithLp.toLp 2 ω : E)‖ ^ 2)
          (p * (q * P.CeR ^ 2 * ∑ a, (θ - P.θ0) a ^ 2) * (volume (Metric.ball (0 : E) (ρ₀ + 2 * π / L * √d / 2))).toReal)
          ((2 * π / L) ^ d) η' δ ε' Csh c' p (q * ∑ a, (θ - P.θ0) a ^ 2 * ((2 ^ P.γ a) ^ 2 * ∫ ω in Pat.cell h, wN (P.γ a) ‖(WithLp.toLp 2 ω : E)‖ ^ 2)) →
      p / (κ * h ^ P.s) * Pat.qKapS h r N Cχ ((1 - cs) * π / (h * √(frob Pat.Bᵀ))) * (∫ ω, |P.rThR θ ω * P.f0R ω|) *
          √(p * K.card) +
          (h ^ d * |Pat.B.det|)⁻¹ ^ 2 * (C * (1 + (1 - cs) * π / (h * √(frob Pat.Bᵀ))) ^ (-M') + η) *
            √(p * ((q * ∑ a, (θ - P.θ0) a ^ 2 * ((2 ^ P.γ a) ^ 2 * ∫ ω in Pat.cell h, wN (P.γ a) ‖(WithLp.toLp 2 ω : E)‖ ^ 2)) / (2 * π / L) ^ d)) ≤
        ε * ((h ^ d * |Pat.B.det|)⁻¹ ^ 2 * (∫ ζ, ‖angFT (cplx χ) ζ‖ ^ 2)) * √(YlowG (∫ ω in Pat.cell h, Pat.trI h P.f0R (fun v => P.rThR θ v * P.f0R v) (fun v => P.rThR θ v * P.f0R v) ω)
          (∑ a, (θ - P.θ0) a ^ 2 * ∫ ω in Pat.cell h, wN (P.γ a) ‖(WithLp.toLp 2 ω : E)‖ ^ 2)
          (p * (q * P.CeR ^ 2 * ∑ a, (θ - P.θ0) a ^ 2) * (volume (Metric.ball (0 : E) (ρ₀ + 2 * π / L * √d / 2))).toReal)
          ((2 * π / L) ^ d) η' δ ε' Csh c' p (q * ∑ a, (θ - P.θ0) a ^ 2 * ((2 ^ P.γ a) ^ 2 * ∫ ω in Pat.cell h, wN (P.γ a) ‖(WithLp.toLp 2 ω : E)‖ ^ 2))) →
      (1 - ε) ^ 2 * ((h ^ d * |Pat.B.det|)⁻¹ ^ 2 * (∫ ζ, ‖angFT (cplx χ) ζ‖ ^ 2)) ^ 2 /
          (Pat.sharpGS h r N Cχ L B (∫ x, χ x ^ 2) η (∫ ω, |P.f0R ω|) K.card (κ * h ^ P.s)
              ((1 - cs) * π / (h * √(frob Pat.Bᵀ))) *
            Pat.sharpG1 h r N Cχ (∫ x, χ x ^ 2) η (∫ ω, |P.f0R ω|) (κ * h ^ P.s)
              ((1 - cs) * π / (h * √(frob Pat.Bᵀ)))) *
        YlowG (∫ ω in Pat.cell h, Pat.trI h P.f0R (fun v => P.rThR θ v * P.f0R v) (fun v => P.rThR θ v * P.f0R v) ω)
          (∑ a, (θ - P.θ0) a ^ 2 * ∫ ω in Pat.cell h, wN (P.γ a) ‖(WithLp.toLp 2 ω : E)‖ ^ 2)
          (p * (q * P.CeR ^ 2 * ∑ a, (θ - P.θ0) a ^ 2) * (volume (Metric.ball (0 : E) (ρ₀ + 2 * π / L * √d / 2))).toReal)
          ((2 * π / L) ^ d) η' δ ε' Csh c' p (q * ∑ a, (θ - P.θ0) a ^ 2 * ((2 ^ P.γ a) ^ 2 * ∫ ω in Pat.cell h, wN (P.γ a) ‖(WithLp.toLp 2 ω : E)‖ ^ 2)) ≤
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
    {M} e {ε δ} hε0 hε hδ hY hrel0 => ?_⟩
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
  have hTY0 := Pat.trI_sum_ge_integral h P.f0R (fun v => P.rThR θ v * P.f0R v) K (PerPattern.cellQ L)
    (fun m _ => PerPattern.measurableSet_cellQ L m) (PerPattern.cellQ_disjoint hL _) hν0
    (fun m _ => PerPattern.real_volume_cellQ hL m) (fun m _ => PerPattern.volume_cellQ_lt_top hL m)
    (fun m hm => hTI.mono_set (hQsub m hm)) (fun m => WithLp.ofLp (lat L m)) S (fun m _ => hS m) ε'm hη'.le hε'm hδ
    hGs hMs
  have hD1 : 0 < (2 * π / L) ^ d * (1 + η') ^ 2 := by positivity
  have hδ1 : 0 < 1 + δ := by linarith
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have hδi : 0 ≤ 1 + δ⁻¹ := by have := inv_pos.2 hδ; linarith
  have hY1 : YlowG (∫ ω in Pat.cell h, Pat.trI h P.f0R (fun v => P.rThR θ v * P.f0R v) (fun v => P.rThR θ v * P.f0R v) ω)
          (∑ a, (θ - P.θ0) a ^ 2 * ∫ ω in Pat.cell h, wN (P.γ a) ‖(WithLp.toLp 2 ω : E)‖ ^ 2)
          (p * (q * P.CeR ^ 2 * ∑ a, (θ - P.θ0) a ^ 2) * (volume (Metric.ball (0 : E) (max (max ρ ρ₁) ρc + 2 * π / L * √d / 2))).toReal)
          ((2 * π / L) ^ d) η' δ ε' Csh c' p (q * ∑ a, (θ - P.θ0) a ^ 2 * ((2 ^ P.γ a) ^ 2 * ∫ ω in Pat.cell h, wN (P.γ a) ‖(WithLp.toLp 2 ω : E)‖ ^ 2)) ≤
      ((∫ ω in ⋃ m ∈ K, PerPattern.cellQ L m, Pat.trI h P.f0R ((fun v => P.rThR θ v * P.f0R v)) ((fun v => P.rThR θ v * P.f0R v)) ω) /
            ((2 * π / L) ^ d * (1 + η') ^ 2) - (1 + δ⁻¹) * p * ∑ m ∈ K, ε'm m ^ 2) / (1 + δ) := by
    unfold YlowG
    rw [div_le_div_iff_of_pos_right hδ1]
    have h1 := div_le_div_of_nonneg_right hcov' hD1.le
    have h2 := mul_le_mul_of_nonneg_left hE2 (mul_nonneg hδi hp0)
    linarith
  have hTY := hY1.trans hTY0
  have hT := hY.trans_le hTY
  -- the relative-error condition
  have hw' : ∑ m ∈ K, P.mbar v (WithLp.ofLp (lat L m)) ^ 2 ≤
      (q * ∑ a, v a ^ 2 * ((2 ^ P.γ a) ^ 2 * ∫ ω in Pat.cell h, wN (P.γ a) ‖(WithLp.toLp 2 ω : E)‖ ^ 2)) /
        (2 * π / L) ^ d := by
    rw [le_div_iff₀ hν0, mul_comm]; exact hmb
  have hX0 : 0 ≤ (h ^ d * |Pat.B.det|)⁻¹ ^ 2 * (C * (1 + t) ^ (-M') + η) := by
    have : 0 ≤ (1 + t) ^ (-M') := Real.rpow_nonneg (by linarith) _
    have : 0 ≤ C * (1 + t) ^ (-M') := mul_nonneg hC0 this
    have : 0 ≤ C * (1 + t) ^ (-M') + η := by linarith
    positivity
  have hA0 : 0 ≤ ε * ((h ^ d * |Pat.B.det|)⁻¹ ^ 2 * (∫ ζ, ‖angFT (cplx χ) ζ‖ ^ 2)) := by
    have : 0 ≤ ∫ ζ, ‖angFT (cplx χ) ζ‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
    positivity
  have hrel1 : p / (κ * h ^ P.s) * Pat.qKapS h r N Cχ t * (∫ ω, |P.rThR θ ω * P.f0R ω|) * √(p * K.card) +
      (h ^ d * |Pat.B.det|)⁻¹ ^ 2 * (C * (1 + t) ^ (-M') + η) *
        √(p * ∑ m ∈ K, P.mbar v (WithLp.ofLp (lat L m)) ^ 2) ≤
      ε * ((h ^ d * |Pat.B.det|)⁻¹ ^ 2 * (∫ ζ, ‖angFT (cplx χ) ζ‖ ^ 2)) *
        √(YlowG (∫ ω in Pat.cell h, Pat.trI h P.f0R (fun v => P.rThR θ v * P.f0R v) (fun v => P.rThR θ v * P.f0R v) ω)
          (∑ a, (θ - P.θ0) a ^ 2 * ∫ ω in Pat.cell h, wN (P.γ a) ‖(WithLp.toLp 2 ω : E)‖ ^ 2)
          (p * (q * P.CeR ^ 2 * ∑ a, (θ - P.θ0) a ^ 2) * (volume (Metric.ball (0 : E) (max (max ρ ρ₁) ρc + 2 * π / L * √d / 2))).toReal)
          ((2 * π / L) ^ d) η' δ ε' Csh c' p (q * ∑ a, (θ - P.θ0) a ^ 2 * ((2 ^ P.γ a) ^ 2 * ∫ ω in Pat.cell h, wN (P.γ a) ‖(WithLp.toLp 2 ω : E)‖ ^ 2))) := by
    refine le_trans ?_ hrel0
    have := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hw' hp0)) hX0
    linarith
  have hrel := rel_of_sqrt hY hTY (by positivity) (mul_nonneg hp0 (Finset.sum_nonneg fun _ _ => sq_nonneg _)) hA0
    hrel1
  have Hmain := hρ θ hθ hne0 hh hh1 rr lam hcov hinj K hKc ht hK hKρ hc0 S (fun m _ => hS m) hSc e hPD hT hG0 hG1 hε hrel
    (PerPattern.cellQ L) (fun m _ => PerPattern.measurableSet_cellQ L m) (PerPattern.cellQ_disjoint hL _) hν0
    (fun m _ => PerPattern.real_volume_cellQ hL m) (fun m _ => PerPattern.volume_cellQ_lt_top hL m)
    (fun m hm => hTI.mono_set (hQsub m hm)) ε'm hη'.le hε'm hδ hGs hMs
  -- monotonicity in the covered integral and in the oscillation error
  set Coef := (1 - ε) ^ 2 * ((h ^ d * |Pat.B.det|)⁻¹ ^ 2 * (∫ ζ, ‖angFT (cplx χ) ζ‖ ^ 2)) ^ 2 /
    (Pat.sharpGS h r N Cχ L B (∫ x, χ x ^ 2) η (∫ ω, |P.f0R ω|) K.card (κ * h ^ P.s) t *
      Pat.sharpG1 h r N Cχ (∫ x, χ x ^ 2) η (∫ ω, |P.f0R ω|) (κ * h ^ P.s) t)
  have hCoef : 0 ≤ Coef := by
    have := mul_pos hG0 hG1
    positivity
  exact le_trans (mul_le_mul_of_nonneg_left hY1 hCoef) Hmain


omit P in
/-- **Removing the positivity and relative-error hypotheses**: if `0 < Y` and `κ ≤ a√Y` give `Coef·Y ≤ T`, then
`Coef·(Y − (κ/a)²) ≤ T` unconditionally (`T ≥ 0`, `Coef ≥ 0`, `κ ≥ 0`, `a ≥ 0`, `Coef = 0` when `a = 0`): the threshold
`(κ/a)²` becomes an additive error. -/
lemma mul_sub_sq_div_le_of_rel {Coef Y T κ a : ℝ} (hCoef : 0 ≤ Coef) (hT : 0 ≤ T) (ha : 0 ≤ a) (hκ : 0 ≤ κ)
    (hzero : a = 0 → Coef = 0) (H : 0 < Y → κ ≤ a * √Y → Coef * Y ≤ T) : Coef * (Y - (κ / a) ^ 2) ≤ T := by
  rcases ha.lt_or_eq with ha' | ha'
  · by_cases hY : (κ / a) ^ 2 < Y
    · have hY0 : 0 < Y := lt_of_le_of_lt (sq_nonneg _) hY
      have h1 : κ / a ≤ √Y := by
        rw [← Real.sqrt_sq (div_nonneg hκ ha'.le)]
        exact Real.sqrt_le_sqrt hY.le
      have h2 : κ ≤ a * √Y := by
        rw [div_le_iff₀ ha'] at h1; linarith
      have h3 := H hY0 h2
      have h4 : Coef * (Y - (κ / a) ^ 2) ≤ Coef * Y :=
        mul_le_mul_of_nonneg_left (by linarith [sq_nonneg (κ / a)]) hCoef
      linarith
    · push Not at hY
      have : Coef * (Y - (κ / a) ^ 2) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hCoef (by linarith)
      linarith
  · rw [hzero ha'.symm, zero_mul]; exact hT

/-- **`taperCols_info_ge_cells_rTh_Y` without the conditional hypotheses** (`0 < Y` and the relative-error condition):
the threshold `((κ₁+κ₂)/(εa))²` of the relative-error condition is subtracted from `Y` (`mul_sub_sq_div_le_of_rel`),
uniformly in `ϑ ∈ Θ ∖ {ϑ₀}`. -/
theorem taperCols_info_ge_cells_rTh_Y0 (Pat : PerPattern d p) (hD : Pat.Distinct)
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
      ∀ {M : ℕ} (e : Fin M ≃ K × Fin p), ∀ {ε δ : ℝ}, 0 < ε → ε ≤ 1 → 0 < δ →
      (1 - ε) ^ 2 * ((h ^ d * |Pat.B.det|)⁻¹ ^ 2 * (∫ ζ, ‖angFT (cplx χ) ζ‖ ^ 2)) ^ 2 /
          (Pat.sharpGS h r N Cχ L B (∫ x, χ x ^ 2) η (∫ ω, |P.f0R ω|) K.card (κ * h ^ P.s)
              ((1 - cs) * π / (h * √(frob Pat.Bᵀ))) *
            Pat.sharpG1 h r N Cχ (∫ x, χ x ^ 2) η (∫ ω, |P.f0R ω|) (κ * h ^ P.s)
              ((1 - cs) * π / (h * √(frob Pat.Bᵀ)))) *
        (YlowG (∫ ω in Pat.cell h, Pat.trI h P.f0R (fun v => P.rThR θ v * P.f0R v) (fun v => P.rThR θ v * P.f0R v) ω)
          (∑ a, (θ - P.θ0) a ^ 2 * ∫ ω in Pat.cell h, wN (P.γ a) ‖(WithLp.toLp 2 ω : E)‖ ^ 2)
          (p * (q * P.CeR ^ 2 * ∑ a, (θ - P.θ0) a ^ 2) * (volume (Metric.ball (0 : E) (ρ₀ + 2 * π / L * √d / 2))).toReal)
          ((2 * π / L) ^ d) η' δ ε' Csh c' p (q * ∑ a, (θ - P.θ0) a ^ 2 * ((2 ^ P.γ a) ^ 2 * ∫ ω in Pat.cell h, wN (P.γ a) ‖(WithLp.toLp 2 ω : E)‖ ^ 2)) -
          ((
      p / (κ * h ^ P.s) * Pat.qKapS h r N Cχ ((1 - cs) * π / (h * √(frob Pat.Bᵀ))) * (∫ ω, |P.rThR θ ω * P.f0R ω|) *
          √(p * K.card) +
          (h ^ d * |Pat.B.det|)⁻¹ ^ 2 * (C * (1 + (1 - cs) * π / (h * √(frob Pat.Bᵀ))) ^ (-M') + η) *
            √(p * ((q * ∑ a, (θ - P.θ0) a ^ 2 * ((2 ^ P.γ a) ^ 2 * ∫ ω in Pat.cell h, wN (P.γ a) ‖(WithLp.toLp 2 ω : E)‖ ^ 2)) / (2 * π / L) ^ d))) /
          (ε * ((h ^ d * |Pat.B.det|)⁻¹ ^ 2 * (∫ ζ, ‖angFT (cplx χ) ζ‖ ^ 2)))) ^ 2) ≤
      ((GaussianLean.specCov volume (fun j => (WithLp.toLp 2 (Pat.tpt h (rr j) (lam j)) : E))
          (fun ω => P.f0R (WithLp.ofLp ω)))⁻¹ *
        GaussianLean.specCov volume (fun j => (WithLp.toLp 2 (Pat.tpt h (rr j) (lam j)) : E))
          (fun ω => P.rThR θ (WithLp.ofLp ω) * P.f0R (WithLp.ofLp ω)) *
        (GaussianLean.specCov volume (fun j => (WithLp.toLp 2 (Pat.tpt h (rr j) (lam j)) : E))
          (fun ω => P.f0R (WithLp.ofLp ω)))⁻¹ *
        GaussianLean.specCov volume (fun j => (WithLp.toLp 2 (Pat.tpt h (rr j) (lam j)) : E))
          (fun ω => P.rThR θ (WithLp.ofLp ω) * P.f0R (WithLp.ofLp ω))).trace := by
  obtain ⟨C, hC0, Csh, hCsh0, κ, hκ, H⟩ := P.taperCols_info_ge_cells_rTh_Y Pat hD hΘU hθ0 Lω hLd hLdiff hslow hχ hne a
    hL hsupp hB hr hrN hc hN hg hCχ hF hFc hFr M' hM'
  refine ⟨C, hC0, Csh, hCsh0, κ, hκ, fun η hη η' hη' ε' hε' => ?_⟩
  obtain ⟨ρ₀, hρ₀⟩ := H η hη η' hη' ε' hε'
  refine ⟨ρ₀, fun θ hθ hne0 {h} hh hh1 {cs c'} hc' hcc hcs1 hr1 hr2 {n} rr lam hcov hinj hPD K hKin hKρ0 hKall
    {M} e {ε δ} hε0 hε hδ => ?_⟩
  have hθU := hΘU hθ
  set t := (1 - cs) * π / (h * √(frob Pat.Bᵀ))
  have hF0 : 0 < √(frob Pat.Bᵀ) := Real.sqrt_pos.2 (frob_pos Pat.Bᵀ)
  have ht : 0 < t := by simp only [t]; have : 0 < 1 - cs := by linarith
                        positivity
  have hc0 : 0 < κ * h ^ P.s := mul_pos hκ (Real.rpow_pos_of_pos hh _)
  have hIχ := IsTaper.integral_sq_pos hχ hne
  have hIf : 0 ≤ ∫ ω, |P.f0R ω| := integral_nonneg fun _ => abs_nonneg _
  have hG0 := Pat.sharpGS_pos hh (r := r) (N := N) (Bχ := B) K.card hCχ ht.le hL.le hIχ hη hIf hc0
  have hG1 := Pat.sharpG1_pos hh (r := r) (N := N) hCχ ht.le hIχ hη.le hIf hc0
  have hAF : 0 ≤ ∫ ζ, ‖angFT (cplx χ) ζ‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have hX0 : 0 ≤ (h ^ d * |Pat.B.det|)⁻¹ ^ 2 * (C * (1 + t) ^ (-M') + η) := by
    have : 0 ≤ (1 + t) ^ (-M') := Real.rpow_nonneg (by linarith) _
    have : 0 ≤ C * (1 + t) ^ (-M') := mul_nonneg hC0 this
    have : 0 ≤ C * (1 + t) ^ (-M') + η := by linarith
    positivity
  have hq0 := Pat.qKapS_nonneg (r := r) (N := N) hh hCχ ht.le
  have hgI : 0 ≤ ∫ ω, |P.rThR θ ω * P.f0R ω| := integral_nonneg fun _ => abs_nonneg _
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  refine mul_sub_sq_div_le_of_rel ?_ ?_ ?_ ?_ ?_
    (fun hY hrel => hρ₀ θ hθ hne0 hh hh1 hc' hcc hcs1 hr1 hr2 rr lam hcov hinj hPD K hKin hKρ0 hKall e hε0.le hε hδ
      hY hrel)
  · have := mul_pos hG0 hG1
    positivity
  · exact GaussianLean.trace_inv_mul_self_nonneg hPD (GaussianLean.specCov_symm _ _)
  · positivity
  · positivity
  · intro h0
    have hA : (h ^ d * |Pat.B.det|)⁻¹ ^ 2 * (∫ ζ, ‖angFT (cplx χ) ζ‖ ^ 2) = 0 :=
      (mul_eq_zero.1 h0).resolve_left hε0.ne'
    rw [hA]; simp

end MLEJets.Bridge.P1ScoreFamily
