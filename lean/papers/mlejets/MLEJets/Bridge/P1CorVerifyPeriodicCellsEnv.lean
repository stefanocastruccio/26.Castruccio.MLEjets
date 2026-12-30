import MLEJets.Bridge.P1CorVerifyPeriodicRelEnv

/-!
# `cor:verify`(b), periodic designs, part 68: the fixed-`h` lower bound for `∂_bf₀` against the full cell integral

Paper: `supp/part1.tex`, proof of `thm:gdperiodic`, *lower bound* and "The excluded frequencies" (l.466-486), for the
fixed score `g = ∂_bf₀` (`gdPeriodicInfoConcl_of_diag_lower_fam`). `taperCols_info_ge_integral_env` instantiated with
the lattice cells `Q_m = cellQ L m` of the blocks `k_m ∈ c_sC_{h,Λ}`, `|k_m| ≥ ρ₀` (`KIn_lat`, `le_norm_lat_add_dual`),
the whitenings of `G'_h[f₀](k_m)` (`exists_whiten_Gp`), the eigenvalue floor `κh^s` (`Gp_floor_fam`), the cell
slow-variation bounds with `ε'_m = ε'm_b(k_m)` (`cell_slow_hyps_rel`), and then
* the covered integral against the full cell integral (`integral_cells_ge_fam`: shell `C(1−c')∫_Cm_b²` and ball
  `pqC_ℓ²|B(0,ρ₀+ρ_c)|`),
* the oscillation error `Σ_mε'_m² ≤ ε'²q(2^{γ_b})²∫_Cm_b²/ν` (`sum_mbar_sq_cells_le`).
The remaining hypotheses are the design (covering the taper support, injective, `Σ ≻ 0`), `T = Σ_mtrI_h(k_m) > 0` and
the relative-error condition (inputs: `trI_sum_ge_integral`, `rel_of_sqrt`).

* `IsTaper.integral_sq_pos`, `sum_single_sq_mul`;
* **`taperCols_info_ge_cells_env`**.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.Periodic

open MeasureTheory GaussianLean.Taper

/-- A nonzero taper has `∫χ² > 0`. -/
lemma IsTaper.integral_sq_pos {d : ℕ} {χ : EuclideanSpace ℝ (Fin d) → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0) :
    0 < ∫ x, χ x ^ 2 := by
  obtain ⟨x0, hx0⟩ := hne
  have hcs : HasCompactSupport (fun x => χ x ^ 2) :=
    HasCompactSupport.comp_left (g := fun t : ℝ => t ^ 2) hχ.compact (by simp)
  exact (hχ.smooth.continuous.pow 2).integral_pos_of_hasCompactSupport_nonneg_ne_zero hcs
    (fun x => sq_nonneg (χ x)) (pow_ne_zero 2 hx0)

lemma sum_single_sq_mul {q : ℕ} (b : Fin q) (X : Fin q → ℝ) :
    ∑ a, (Pi.single b (1 : ℝ) : Fin q → ℝ) a ^ 2 * X a = X b := by
  rw [Finset.sum_eq_single b (fun c _ hc => by simp [hc]) (by simp)]
  simp

end MLEJets.Periodic

namespace MLEJets.Bridge.P1ScoreFamily

open Real MeasureTheory Matrix Set GaussianLean GaussianLean.Taper GaussianLean.Poisson MLEJets.Periodic
  MLEJets.Periodic.PerPattern Pointwise

variable {d : ℕ} {q p : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] (P : P1ScoreFamily q N d)

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **The fixed-`h` lower bound for the score `∂_{b₀}f₀` against the full cell integral of the `Ĩ^per` integrand.** -/
theorem taperCols_info_ge_cells_env (Pat : PerPattern d p) (hD : Pat.Distinct)
    (hslow : ∀ R η : ℝ, 0 < η → ∃ ρ : ℝ, ∀ ξ : E, ρ ≤ ‖ξ‖ → ∀ ζ, ‖ζ‖ ≤ R →
      P.f0R (WithLp.ofLp ξ) ≤ (1 + η) * P.f0R (WithLp.ofLp (ξ - ζ)))
    (hsoscR : ∀ a, ∀ R ε : ℝ, 0 < ε → ∃ ρ : ℝ, ∀ ξ : E, ρ ≤ ‖ξ‖ → ∀ ζ : E, ‖ζ‖ ≤ R →
      |P.sc a (ξ + ζ) - P.sc a ξ| ≤ ε * wN (P.γ a) ‖ξ‖) (b0 : Fin q)
    {χ : E → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0)
    (a : Fin d → ℝ) {L : ℝ} (hL : 0 < L) (hsupp : Function.support χ ⊆ cube a L) {B : ℝ}
    (hB : ∀ x, |χ x| ≤ B) {r N Cχ : ℝ} (hr : (d : ℝ) < r) (hrN : r ≤ N) (hc : Continuous (cplx χ))
    (hN : (d : ℝ) < N) (hg : Decay (cplx χ) N) (hCχ : 0 ≤ Cχ)
    (hF : ∀ ξ, ‖angFT (cplx χ) ξ‖ ≤ Cχ * (1 + ‖ξ‖) ^ (-N))
    (hFc : Continuous (angFT (cplx χ))) (hFr : GaussianLean.Taper.RapidDecay (angFT (cplx χ))) (M' : ℝ)
    (hM' : 0 ≤ M') :
    ∃ C, 0 ≤ C ∧ ∃ Csh, 0 ≤ Csh ∧ ∃ κ, 0 < κ ∧ ∀ η > 0, ∀ η' > 0, ∀ ε' > 0, ∃ ρ₀ : ℝ,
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
      0 < ∑ m ∈ K, Pat.trI h P.f0R (P.g0R b0) (P.g0R b0) (WithLp.ofLp (lat L m)) →
      p / (κ * h ^ P.s) * Pat.qKapS h r N Cχ ((1 - cs) * π / (h * √(frob Pat.Bᵀ))) * (∫ ω, |P.g0R b0 ω|) *
          √(p * K.card * ∑ m ∈ K, Pat.trI h P.f0R (P.g0R b0) (P.g0R b0) (WithLp.ofLp (lat L m))) +
          (h ^ d * |Pat.B.det|)⁻¹ ^ 2 * (C * (1 + (1 - cs) * π / (h * √(frob Pat.Bᵀ))) ^ (-M') + η) *
            √(p * (∑ m ∈ K, wN (P.γ b0) ‖lat L m‖ ^ 2) *
              ∑ m ∈ K, Pat.trI h P.f0R (P.g0R b0) (P.g0R b0) (WithLp.ofLp (lat L m))) ≤
        ε * ((h ^ d * |Pat.B.det|)⁻¹ ^ 2 * (∫ ζ, ‖angFT (cplx χ) ζ‖ ^ 2) *
          ∑ m ∈ K, Pat.trI h P.f0R (P.g0R b0) (P.g0R b0) (WithLp.ofLp (lat L m))) →
      (1 - ε) ^ 2 * ((h ^ d * |Pat.B.det|)⁻¹ ^ 2 * (∫ ζ, ‖angFT (cplx χ) ζ‖ ^ 2)) ^ 2 /
          (Pat.sharpGS h r N Cχ L B (∫ x, χ x ^ 2) η (∫ ω, |P.f0R ω|) K.card (κ * h ^ P.s)
              ((1 - cs) * π / (h * √(frob Pat.Bᵀ))) *
            Pat.sharpG1 h r N Cχ (∫ x, χ x ^ 2) η (∫ ω, |P.f0R ω|) (κ * h ^ P.s)
              ((1 - cs) * π / (h * √(frob Pat.Bᵀ)))) *
        ((((∫ ω in Pat.cell h, Pat.trI h P.f0R (P.g0R b0) (P.g0R b0) ω) -
              Csh * (1 - c') * (∫ ω in Pat.cell h, wN (P.γ b0) ‖(WithLp.toLp 2 ω : E)‖ ^ 2) -
              p * (q * P.Cℓ ^ 2) * (volume (Metric.ball (0 : E) (ρ₀ + 2 * π / L * √d / 2))).toReal) /
            ((2 * π / L) ^ d * (1 + η') ^ 2) -
          (1 + δ⁻¹) * p * (ε' ^ 2 * (q * ((2 ^ P.γ b0) ^ 2 *
            ∫ ω in Pat.cell h, wN (P.γ b0) ‖(WithLp.toLp 2 ω : E)‖ ^ 2) / (2 * π / L) ^ d))) / (1 + δ)) ≤
      ((GaussianLean.specCov volume (fun j => (WithLp.toLp 2 (Pat.tpt h (rr j) (lam j)) : E))
          (fun ω => P.f0R (WithLp.ofLp ω)))⁻¹ *
        GaussianLean.specCov volume (fun j => (WithLp.toLp 2 (Pat.tpt h (rr j) (lam j)) : E))
          (fun ω => P.g0R b0 (WithLp.ofLp ω)) *
        (GaussianLean.specCov volume (fun j => (WithLp.toLp 2 (Pat.tpt h (rr j) (lam j)) : E))
          (fun ω => P.f0R (WithLp.ofLp ω)))⁻¹ *
        GaussianLean.specCov volume (fun j => (WithLp.toLp 2 (Pat.tpt h (rr j) (lam j)) : E))
          (fun ω => P.g0R b0 (WithLp.ofLp ω))).trace := by
  obtain ⟨C, hC0, H⟩ := P.taperCols_info_ge_integral_env Pat hslow hsoscR b0 hχ hne a hL hsupp hB hr hrN hc hN hg
    hCχ hF hFc hFr M' hM'
  obtain ⟨Csh, hCsh0, hcells⟩ := P.integral_cells_ge_fam Pat hD
  obtain ⟨κ, hκ, hfloor⟩ := P.Gp_floor_fam Pat hD
  refine ⟨C, hC0, Csh, hCsh0, κ, hκ, fun η hη η' hη' ε' hε' => ?_⟩
  obtain ⟨ρ, hρ⟩ := H η hη
  set v : Fin q → ℝ := Pi.single b0 1
  obtain ⟨ρ₁, hρ₁⟩ := P.cell_slow_hyps_rel Pat hslow hsoscR v hL hη' hε'
  set ρc := 2 * π / L * √d / 2
  refine ⟨max (max ρ ρ₁) ρc, fun {h} hh hh1 {cs c'} hc' hcc hcs1 hr1 hr2 {n} rr lam hcov hinj hPD K hKin hKρ0 hKall
    {M} e {ε δ} hε hδ hT hrel => ?_⟩
  have hgv : P.gv v = P.g0R b0 := funext (P.gv_single b0)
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
  have hsg : ∀ ω, Summable fun l => P.g0R b0 (Pat.als h ω l) := fun ω =>
    Pat.summable_als hh P.s_gt (P.g0R_le b0) ω
  have hgf : ∀ ω ∈ Pat.cell h, ∀ l, |P.g0R b0 (Pat.als h ω l)| ≤ (fun _ => P.Cℓ) ω * P.f0R (Pat.als h ω l) :=
    fun ω _ l => by
      rw [g0R, abs_mul, abs_of_pos (P.f0R_pos _)]
      exact mul_le_mul_of_nonneg_right (P.sc_le_Cℓ b0 _) (P.f0R_pos _).le
  have hTI : IntegrableOn (Pat.trI h P.f0R (P.g0R b0) (P.g0R b0)) (Pat.cell h) :=
    Pat.integrableOn_trI hD hh.ne' P.measurable_f0R (P.measurable_g0R b0) (P.measurable_g0R b0)
      (fun _ => P.f0R_pos _) (fun ω _ => hsf ω) (fun ω _ => hsg ω) (fun ω _ => hsg ω) hgf hgf
      (integrableOn_const (Pat.volume_cell_lt_top hh).ne)
  have hν0 : 0 < (2 * π / L) ^ d := by positivity
  set ε'm : (Fin d → ℤ) → ℝ := fun m => ε' * P.mbar v (WithLp.ofLp (lat L m))
  have hε'm : ∀ m ∈ K, 0 ≤ ε'm m := fun m _ => mul_nonneg hε'.le (P.mbar_nonneg v _)
  have hGs : ∀ m ∈ K, ∀ ω ∈ PerPattern.cellQ L m, ∀ y : Fin p → ℂ,
      (star y ⬝ᵥ (Pat.Gp h P.f0R (WithLp.ofLp (lat L m)) *ᵥ y)).re ≤
        (1 + η') * (star y ⬝ᵥ (Pat.Gp h P.f0R ω *ᵥ y)).re := fun m hm =>
    (hρ₁ h hh m (hKc m hm) (hρ1 m hm)).1
  have hMs : ∀ m ∈ K, ∀ ω ∈ PerPattern.cellQ L m, ∀ y : Fin p → ℂ,
      |(star y ⬝ᵥ (Pat.Gp h (P.g0R b0) ω *ᵥ y)).re -
          (star y ⬝ᵥ (Pat.Gp h (P.g0R b0) (WithLp.ofLp (lat L m)) *ᵥ y)).re| ≤
        ε'm m * (star y ⬝ᵥ (Pat.Gp h P.f0R (WithLp.ofLp (lat L m)) *ᵥ y)).re := fun m hm => by
    have := (hρ₁ h hh m (hKc m hm) (hρ1 m hm)).2
    rwa [hgv] at this
  have Hmain := hρ hh hh1 rr lam hcov hinj K hKc ht hK hKρ hc0 S (fun m _ => hS m) hSc e hPD hT hG0 hG1 hε hrel
    (PerPattern.cellQ L) (fun m _ => PerPattern.measurableSet_cellQ L m) (PerPattern.cellQ_disjoint hL _) hν0
    (fun m _ => PerPattern.real_volume_cellQ hL m) (fun m _ => PerPattern.volume_cellQ_lt_top hL m)
    (fun m hm => hTI.mono_set (hQsub m hm)) ε'm hη'.le hε'm hδ hGs hMs
  -- the covered integral against the full cell integral
  have hcov' := hcells (h := h) (c := cs) (c' := c') (L := L) (ρ₀ := max (max ρ ρ₁) ρc) hh hc' hcc hcs1 hL hr1 hr2 K
    hKin hKall v
  rw [hgv, sum_single_sq_mul] at hcov'
  have hv1 : ∑ a, v a ^ 2 = 1 := by
    have := sum_single_sq_mul b0 (fun _ => (1 : ℝ)); simpa using this
  rw [hv1, mul_one] at hcov'
  -- the oscillation error
  have hmb := P.sum_mbar_sq_cells_le hL K hρc (Pat.cell_measurable h) (Pat.volume_cell_lt_top hh) hQsub v
  rw [sum_single_sq_mul] at hmb
  have hE2 : ∑ m ∈ K, ε'm m ^ 2 ≤ ε' ^ 2 * (q * ((2 ^ P.γ b0) ^ 2 *
      ∫ ω in Pat.cell h, wN (P.γ b0) ‖(WithLp.toLp 2 ω : E)‖ ^ 2) / (2 * π / L) ^ d) := by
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
