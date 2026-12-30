import MLEJets.Bridge.P1CorVerifyPeriodicTaperDom

/-!
# `cor:verify`(b), periodic designs, part 67: the envelope-relative taper bound for `g = ∂_af₀`

Paper: `supp/part1.tex`, proof of `thm:gdperiodic`, *lower bound* (l.474-478), for the fixed score `g = ∂_af₀` (all
that is needed after `gdPeriodicInfoConcl_of_diag_lower_fam`): `taperCols_info_ge_rel_dom` with `f = f₀`, the
dominating density `φ = m_af₀` (`densityRatio_envD`, `g0R_abs_le_envD`, `g0R_slow_envD` from (B2) via `hsoscR`) and
block weights `w_m = m_a(k_m)` (`quad_Gp_envD_le`, blocks in the Voronoi cell). The relative-error condition is
`(p/c)qKapS∫|∂_af₀|√(p|K|T) + A^{-2}(C(1+t)^{-M'}+η)√(pΣ_mm_a(k_m)²·T) ≤ εaT`.

* **`taperCols_info_ge_rel_env`**, **`taperCols_info_ge_trI_env`** (`T = Σ_mtrI_h(k_m)`),
  **`taperCols_info_ge_integral_env`** (cell-integral form);
* `rel_of_sqrt`, **`trI_sum_ge_integral`** (general): inputs for `hrel` and `hT > 0`.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.Bridge.P1ScoreFamily

open Real MeasureTheory Matrix GaussianLean GaussianLean.Taper GaussianLean.Poisson MLEJets.Periodic
  MLEJets.Periodic.PerPattern

variable {d : ℕ} {q p : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] (P : P1ScoreFamily q N d)

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **The envelope-relative taper bound for the score `∂_{b₀}f₀`** (fixed `h`). -/
theorem taperCols_info_ge_rel_env (Pat : PerPattern d p)
    (hslow : ∀ R η : ℝ, 0 < η → ∃ ρ : ℝ, ∀ ξ : E, ρ ≤ ‖ξ‖ → ∀ ζ, ‖ζ‖ ≤ R →
      P.f0R (WithLp.ofLp ξ) ≤ (1 + η) * P.f0R (WithLp.ofLp (ξ - ζ)))
    (hsoscR : ∀ a, ∀ R ε : ℝ, 0 < ε → ∃ ρ : ℝ, ∀ ξ : E, ρ ≤ ‖ξ‖ → ∀ ζ : E, ‖ζ‖ ≤ R →
      |P.sc a (ξ + ζ) - P.sc a ξ| ≤ ε * wN (P.γ a) ‖ξ‖) (b0 : Fin q)
    {χ : E → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0)
    (a : Fin d → ℝ) {L : ℝ} (hL : 0 < L) (hsupp : Function.support χ ⊆ cube a L) {B : ℝ}
    (hB : ∀ x, |χ x| ≤ B) {r N Cχ : ℝ} (hr : (d : ℝ) < r) (hrN : r ≤ N) (hc : Continuous (cplx χ))
    (hN : (d : ℝ) < N) (hg : Decay (cplx χ) N) (hCχ : 0 ≤ Cχ)
    (hF : ∀ ξ, ‖angFT (cplx χ) ξ‖ ≤ Cχ * (1 + ‖ξ‖) ^ (-N))
    (hFc : Continuous (angFT (cplx χ))) (hFr : GaussianLean.Taper.RapidDecay (angFT (cplx χ))) (M' : ℝ) (hM' : 0 ≤ M') :
    ∃ C, 0 ≤ C ∧ ∀ η > 0, ∃ ρ : ℝ, ∀ {h : ℝ}, 0 < h → h ≤ 1 →
      ∀ {n : ℕ} (rr : Fin n → Fin p) (lam : Fin n → Fin d → ℤ),
      (∀ r₀ l, cplx χ (WithLp.toLp 2 (Pat.tpt h r₀ l)) ≠ 0 → ∃ j, rr j = r₀ ∧ lam j = l) →
      (∀ i j, rr i = rr j → lam i = lam j → i = j) →
      ∀ K : Finset (Fin d → ℤ), (∀ m ∈ K, WithLp.ofLp (lat L m) ∈ Pat.cell h) →
      ∀ {t : ℝ}, 0 < t → (∀ m ∈ K, Pat.KIn h t (WithLp.ofLp (lat L m))) →
      (∀ q : Fin d → ℤ, ∀ m ∈ K, ρ ≤ ‖lat L m + WithLp.toLp 2 ((2 * Real.pi / h) • Pat.dual q)‖) →
      ∀ {c : ℝ}, 0 < c → ∀ S : (Fin d → ℤ) → Matrix (Fin p) (Fin p) ℂ,
      (∀ m ∈ K, (S m)ᴴ * Pat.Gp h P.f0R (WithLp.ofLp (lat L m)) * S m = 1) →
      (∀ m ∈ K, ∀ v : Fin p → ℂ,
        c * (star v ⬝ᵥ v).re ≤ (star v ⬝ᵥ (Pat.Gp h P.f0R (WithLp.ofLp (lat L m)) *ᵥ v)).re) →
      ∀ {M : ℕ} (e : Fin M ≃ K × Fin p),
      (GaussianLean.specCov volume (fun j => (WithLp.toLp 2 (Pat.tpt h (rr j) (lam j)) : E))
        (fun ω => P.f0R (WithLp.ofLp ω))).PosDef →
      ∀ (Bm : (Fin d → ℤ) → Matrix (Fin p) (Fin p) ℂ) (hBm : ∀ m, (Bm m).IsHermitian),
      (∀ m ∈ K, Bm m = (S m)ᴴ * Pat.Gp h (P.g0R b0) (WithLp.ofLp (lat L m)) * S m) →
      0 < ∑ m ∈ K, (Bm m * Bm m).trace.re →
      0 < Pat.sharpGS h r N Cχ L B (∫ x, χ x ^ 2) η (∫ ω, |P.f0R ω|) K.card c t →
      0 < Pat.sharpG1 h r N Cχ (∫ x, χ x ^ 2) η (∫ ω, |P.f0R ω|) c t →
      ∀ {ε : ℝ}, ε ≤ 1 →
      p / c * Pat.qKapS h r N Cχ t * (∫ ω, |P.g0R b0 ω|) * √(p * K.card * ∑ m ∈ K, (Bm m * Bm m).trace.re) +
          (h ^ d * |Pat.B.det|)⁻¹ ^ 2 * (C * (1 + t) ^ (-M') + η) *
            √(p * (∑ m ∈ K, wN (P.γ b0) ‖lat L m‖ ^ 2) * ∑ m ∈ K, (Bm m * Bm m).trace.re) ≤
        ε * ((h ^ d * |Pat.B.det|)⁻¹ ^ 2 * (∫ ζ, ‖angFT (cplx χ) ζ‖ ^ 2) * ∑ m ∈ K, (Bm m * Bm m).trace.re) →
      (1 - ε) ^ 2 * ((h ^ d * |Pat.B.det|)⁻¹ ^ 2 * (∫ ζ, ‖angFT (cplx χ) ζ‖ ^ 2)) ^ 2 *
          (∑ m ∈ K, (Bm m * Bm m).trace.re) /
        (Pat.sharpGS h r N Cχ L B (∫ x, χ x ^ 2) η (∫ ω, |P.f0R ω|) K.card c t *
          Pat.sharpG1 h r N Cχ (∫ x, χ x ^ 2) η (∫ ω, |P.f0R ω|) c t) ≤
      ((GaussianLean.specCov volume (fun j => (WithLp.toLp 2 (Pat.tpt h (rr j) (lam j)) : E))
          (fun ω => P.f0R (WithLp.ofLp ω)))⁻¹ *
        GaussianLean.specCov volume (fun j => (WithLp.toLp 2 (Pat.tpt h (rr j) (lam j)) : E))
          (fun ω => P.g0R b0 (WithLp.ofLp ω)) *
        (GaussianLean.specCov volume (fun j => (WithLp.toLp 2 (Pat.tpt h (rr j) (lam j)) : E))
          (fun ω => P.f0R (WithLp.ofLp ω)))⁻¹ *
        GaussianLean.specCov volume (fun j => (WithLp.toLp 2 (Pat.tpt h (rr j) (lam j)) : E))
          (fun ω => P.g0R b0 (WithLp.ofLp ω))).trace := by
  have hfi : Integrable P.f0R := P.integrable_R P.measurable_f0R P.f0R_le
  have hgi : Integrable (P.g0R b0) := P.integrable_R (P.measurable_g0R b0) (P.g0R_le b0)
  obtain ⟨C, hC0, H⟩ := Pat.taperCols_info_ge_rel_dom P.densityRatio_f0R (P.slowVar_f0R hslow) P.measurable_f0R hfi
    P.f0R_even (P.densityRatio_envD b0) (P.measurable_g0R b0) P.Cℓ_nonneg (P.g0R_abs_le_envD b0)
    (P.g0R_slow_envD hslow hsoscR b0) hgi (P.g0R_even b0) hχ hne a hL hsupp hB hr hrN hc hN hg hCχ hF hFc hFr M' hM'
  refine ⟨C, hC0, fun η hη => ?_⟩
  obtain ⟨ρ, hρ⟩ := H η hη
  refine ⟨ρ, fun {h} hh hh1 {n} rr lam hcov hinj K hKc {t} ht hK hKρ {c} hc0 S hS hSc {M} e hPD
    Bm hBm hBmK hT hG0 hG1 {ε} hε hrel => ?_⟩
  have hs : ∀ ω, Summable fun q => P.f0R (Pat.als h ω q) := fun ω => Pat.summable_als hh P.s_gt P.f0R_le ω
  have hsa : ∀ ω, Summable fun q => |P.f0R (Pat.als h ω q)| := fun ω =>
    Pat.summable_als hh P.s_gt (g := fun ξ => |P.f0R ξ|) (fun ξ => by rw [abs_abs]; exact P.f0R_le ξ) ω
  have hsφ : ∀ ω, Summable fun q => P.envD b0 (Pat.als h ω q) := fun ω =>
    Pat.summable_als hh P.s_gt (g := P.envD b0) (fun ξ => by
      rw [abs_of_nonneg (P.envD_nonneg b0 ξ)]
      exact (P.envD_le_f0R b0 ξ).trans ((le_abs_self _).trans (P.f0R_le ξ))) ω
  have hw : ∀ m ∈ K, ∀ y : Fin p → ℂ,
      (star y ⬝ᵥ (Pat.Gp h (P.envD b0) (WithLp.ofLp (lat L m)) *ᵥ y)).re ≤
        wN (P.γ b0) ‖lat L m‖ * (star y ⬝ᵥ (Pat.Gp h P.f0R (WithLp.ofLp (lat L m)) *ᵥ y)).re := by
    intro m hm y
    have := P.quad_Gp_envD_le Pat hh b0 (hKc m hm) y
    rwa [WithLp.toLp_ofLp] at this
  exact hρ hh hh1 hs hsa hsφ rr lam hcov hinj K ht hK hKρ hc0 S hS hSc e hPD (fun m => wN (P.γ b0) ‖lat L m‖) hw
    Bm hBm hBmK hT hG0 hG1 hε hrel

/-- **The envelope-relative taper bound with the lattice sum of the `Ĩ^per` integrand** (`taperCols_info_ge_rel_env`
with the whitened blocks, `Re tr𝔅_m² = trI_h(f₀,∂_{b₀}f₀,∂_{b₀}f₀)(k_m)`). -/
theorem taperCols_info_ge_trI_env (Pat : PerPattern d p)
    (hslow : ∀ R η : ℝ, 0 < η → ∃ ρ : ℝ, ∀ ξ : E, ρ ≤ ‖ξ‖ → ∀ ζ, ‖ζ‖ ≤ R →
      P.f0R (WithLp.ofLp ξ) ≤ (1 + η) * P.f0R (WithLp.ofLp (ξ - ζ)))
    (hsoscR : ∀ a, ∀ R ε : ℝ, 0 < ε → ∃ ρ : ℝ, ∀ ξ : E, ρ ≤ ‖ξ‖ → ∀ ζ : E, ‖ζ‖ ≤ R →
      |P.sc a (ξ + ζ) - P.sc a ξ| ≤ ε * wN (P.γ a) ‖ξ‖) (b0 : Fin q)
    {χ : E → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0)
    (a : Fin d → ℝ) {L : ℝ} (hL : 0 < L) (hsupp : Function.support χ ⊆ cube a L) {B : ℝ}
    (hB : ∀ x, |χ x| ≤ B) {r N Cχ : ℝ} (hr : (d : ℝ) < r) (hrN : r ≤ N) (hc : Continuous (cplx χ))
    (hN : (d : ℝ) < N) (hg : Decay (cplx χ) N) (hCχ : 0 ≤ Cχ)
    (hF : ∀ ξ, ‖angFT (cplx χ) ξ‖ ≤ Cχ * (1 + ‖ξ‖) ^ (-N))
    (hFc : Continuous (angFT (cplx χ))) (hFr : GaussianLean.Taper.RapidDecay (angFT (cplx χ))) (M' : ℝ) (hM' : 0 ≤ M') :
    ∃ C, 0 ≤ C ∧ ∀ η > 0, ∃ ρ : ℝ, ∀ {h : ℝ}, 0 < h → h ≤ 1 →
      ∀ {n : ℕ} (rr : Fin n → Fin p) (lam : Fin n → Fin d → ℤ),
      (∀ r₀ l, cplx χ (WithLp.toLp 2 (Pat.tpt h r₀ l)) ≠ 0 → ∃ j, rr j = r₀ ∧ lam j = l) →
      (∀ i j, rr i = rr j → lam i = lam j → i = j) →
      ∀ K : Finset (Fin d → ℤ), (∀ m ∈ K, WithLp.ofLp (lat L m) ∈ Pat.cell h) →
      ∀ {t : ℝ}, 0 < t → (∀ m ∈ K, Pat.KIn h t (WithLp.ofLp (lat L m))) →
      (∀ q : Fin d → ℤ, ∀ m ∈ K, ρ ≤ ‖lat L m + WithLp.toLp 2 ((2 * Real.pi / h) • Pat.dual q)‖) →
      ∀ {c : ℝ}, 0 < c → ∀ S : (Fin d → ℤ) → Matrix (Fin p) (Fin p) ℂ,
      (∀ m ∈ K, (S m)ᴴ * Pat.Gp h P.f0R (WithLp.ofLp (lat L m)) * S m = 1) →
      (∀ m ∈ K, ∀ v : Fin p → ℂ,
        c * (star v ⬝ᵥ v).re ≤ (star v ⬝ᵥ (Pat.Gp h P.f0R (WithLp.ofLp (lat L m)) *ᵥ v)).re) →
      ∀ {M : ℕ} (e : Fin M ≃ K × Fin p),
      (GaussianLean.specCov volume (fun j => (WithLp.toLp 2 (Pat.tpt h (rr j) (lam j)) : E))
        (fun ω => P.f0R (WithLp.ofLp ω))).PosDef →
      0 < ∑ m ∈ K, Pat.trI h P.f0R (P.g0R b0) (P.g0R b0) (WithLp.ofLp (lat L m)) →
      0 < Pat.sharpGS h r N Cχ L B (∫ x, χ x ^ 2) η (∫ ω, |P.f0R ω|) K.card c t →
      0 < Pat.sharpG1 h r N Cχ (∫ x, χ x ^ 2) η (∫ ω, |P.f0R ω|) c t →
      ∀ {ε : ℝ}, ε ≤ 1 →
      p / c * Pat.qKapS h r N Cχ t * (∫ ω, |P.g0R b0 ω|) * √(p * K.card * ∑ m ∈ K, Pat.trI h P.f0R (P.g0R b0) (P.g0R b0) (WithLp.ofLp (lat L m))) +
          (h ^ d * |Pat.B.det|)⁻¹ ^ 2 * (C * (1 + t) ^ (-M') + η) *
            √(p * (∑ m ∈ K, wN (P.γ b0) ‖lat L m‖ ^ 2) * ∑ m ∈ K, Pat.trI h P.f0R (P.g0R b0) (P.g0R b0) (WithLp.ofLp (lat L m))) ≤
        ε * ((h ^ d * |Pat.B.det|)⁻¹ ^ 2 * (∫ ζ, ‖angFT (cplx χ) ζ‖ ^ 2) * ∑ m ∈ K, Pat.trI h P.f0R (P.g0R b0) (P.g0R b0) (WithLp.ofLp (lat L m))) →
      (1 - ε) ^ 2 * ((h ^ d * |Pat.B.det|)⁻¹ ^ 2 * (∫ ζ, ‖angFT (cplx χ) ζ‖ ^ 2)) ^ 2 *
          (∑ m ∈ K, Pat.trI h P.f0R (P.g0R b0) (P.g0R b0) (WithLp.ofLp (lat L m))) /
        (Pat.sharpGS h r N Cχ L B (∫ x, χ x ^ 2) η (∫ ω, |P.f0R ω|) K.card c t *
          Pat.sharpG1 h r N Cχ (∫ x, χ x ^ 2) η (∫ ω, |P.f0R ω|) c t) ≤
      ((GaussianLean.specCov volume (fun j => (WithLp.toLp 2 (Pat.tpt h (rr j) (lam j)) : E))
          (fun ω => P.f0R (WithLp.ofLp ω)))⁻¹ *
        GaussianLean.specCov volume (fun j => (WithLp.toLp 2 (Pat.tpt h (rr j) (lam j)) : E))
          (fun ω => P.g0R b0 (WithLp.ofLp ω)) *
        (GaussianLean.specCov volume (fun j => (WithLp.toLp 2 (Pat.tpt h (rr j) (lam j)) : E))
          (fun ω => P.f0R (WithLp.ofLp ω)))⁻¹ *
        GaussianLean.specCov volume (fun j => (WithLp.toLp 2 (Pat.tpt h (rr j) (lam j)) : E))
          (fun ω => P.g0R b0 (WithLp.ofLp ω))).trace := by
  obtain ⟨C, hC0, H⟩ := P.taperCols_info_ge_rel_env Pat hslow hsoscR b0 hχ hne a hL hsupp hB hr hrN hc hN hg hCχ hF
    hFc hFr M' hM'
  refine ⟨C, hC0, fun η hη => ?_⟩
  obtain ⟨ρ, hρ⟩ := H η hη
  refine ⟨ρ, fun {h} hh hh1 {n} rr lam hcov hinj K hKc {t} ht hK hKρ {c} hc0 S hS hSc {M} e hPD
    hT hG0 hG1 {ε} hε hrel => ?_⟩
  have hsum : ∑ m ∈ K, (Pat.wBlk h (P.g0R b0) L S m * Pat.wBlk h (P.g0R b0) L S m).trace.re =
      ∑ m ∈ K, Pat.trI h P.f0R (P.g0R b0) (P.g0R b0) (WithLp.ofLp (lat L m)) :=
    Finset.sum_congr rfl fun m hm => Pat.trace_wBlk_sq_eq_trI h P.f0R (P.g0R b0) L S m (hS m hm)
  have hT' : 0 < ∑ m ∈ K, (Pat.wBlk h (P.g0R b0) L S m * Pat.wBlk h (P.g0R b0) L S m).trace.re := by
    rw [hsum]; exact hT
  have H1 := hρ hh hh1 rr lam hcov hinj K hKc ht hK hKρ hc0 S hS hSc e hPD (Pat.wBlk h (P.g0R b0) L S)
    (Pat.wBlk_isHermitian h (P.g0R b0) L S) (fun m _ => rfl) hT' hG0 hG1 hε (by rw [hsum]; exact hrel)
  rw [hsum] at H1
  exact H1

/-- **The envelope-relative taper bound in integral form** (`taperCols_info_ge_trI_env` + `integral_trI_cells_le_var`):
the lattice sum is replaced by the cell integral of the `Ĩ^per` integrand, with per-cell oscillation constants `ε'_m`
(`cell_slow_hyps_rel`: `ε'_m = ε'm̄(k_m)`). -/
theorem taperCols_info_ge_integral_env (Pat : PerPattern d p)
    (hslow : ∀ R η : ℝ, 0 < η → ∃ ρ : ℝ, ∀ ξ : E, ρ ≤ ‖ξ‖ → ∀ ζ, ‖ζ‖ ≤ R →
      P.f0R (WithLp.ofLp ξ) ≤ (1 + η) * P.f0R (WithLp.ofLp (ξ - ζ)))
    (hsoscR : ∀ a, ∀ R ε : ℝ, 0 < ε → ∃ ρ : ℝ, ∀ ξ : E, ρ ≤ ‖ξ‖ → ∀ ζ : E, ‖ζ‖ ≤ R →
      |P.sc a (ξ + ζ) - P.sc a ξ| ≤ ε * wN (P.γ a) ‖ξ‖) (b0 : Fin q)
    {χ : E → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0)
    (a : Fin d → ℝ) {L : ℝ} (hL : 0 < L) (hsupp : Function.support χ ⊆ cube a L) {B : ℝ}
    (hB : ∀ x, |χ x| ≤ B) {r N Cχ : ℝ} (hr : (d : ℝ) < r) (hrN : r ≤ N) (hc : Continuous (cplx χ))
    (hN : (d : ℝ) < N) (hg : Decay (cplx χ) N) (hCχ : 0 ≤ Cχ)
    (hF : ∀ ξ, ‖angFT (cplx χ) ξ‖ ≤ Cχ * (1 + ‖ξ‖) ^ (-N))
    (hFc : Continuous (angFT (cplx χ))) (hFr : GaussianLean.Taper.RapidDecay (angFT (cplx χ))) (M' : ℝ) (hM' : 0 ≤ M') :
    ∃ C, 0 ≤ C ∧ ∀ η > 0, ∃ ρ : ℝ, ∀ {h : ℝ}, 0 < h → h ≤ 1 →
      ∀ {n : ℕ} (rr : Fin n → Fin p) (lam : Fin n → Fin d → ℤ),
      (∀ r₀ l, cplx χ (WithLp.toLp 2 (Pat.tpt h r₀ l)) ≠ 0 → ∃ j, rr j = r₀ ∧ lam j = l) →
      (∀ i j, rr i = rr j → lam i = lam j → i = j) →
      ∀ K : Finset (Fin d → ℤ), (∀ m ∈ K, WithLp.ofLp (lat L m) ∈ Pat.cell h) →
      ∀ {t : ℝ}, 0 < t → (∀ m ∈ K, Pat.KIn h t (WithLp.ofLp (lat L m))) →
      (∀ q : Fin d → ℤ, ∀ m ∈ K, ρ ≤ ‖lat L m + WithLp.toLp 2 ((2 * Real.pi / h) • Pat.dual q)‖) →
      ∀ {c : ℝ}, 0 < c → ∀ S : (Fin d → ℤ) → Matrix (Fin p) (Fin p) ℂ,
      (∀ m ∈ K, (S m)ᴴ * Pat.Gp h P.f0R (WithLp.ofLp (lat L m)) * S m = 1) →
      (∀ m ∈ K, ∀ v : Fin p → ℂ,
        c * (star v ⬝ᵥ v).re ≤ (star v ⬝ᵥ (Pat.Gp h P.f0R (WithLp.ofLp (lat L m)) *ᵥ v)).re) →
      ∀ {M : ℕ} (e : Fin M ≃ K × Fin p),
      (GaussianLean.specCov volume (fun j => (WithLp.toLp 2 (Pat.tpt h (rr j) (lam j)) : E))
        (fun ω => P.f0R (WithLp.ofLp ω))).PosDef →
      0 < ∑ m ∈ K, Pat.trI h P.f0R (P.g0R b0) (P.g0R b0) (WithLp.ofLp (lat L m)) →
      0 < Pat.sharpGS h r N Cχ L B (∫ x, χ x ^ 2) η (∫ ω, |P.f0R ω|) K.card c t →
      0 < Pat.sharpG1 h r N Cχ (∫ x, χ x ^ 2) η (∫ ω, |P.f0R ω|) c t →
      ∀ {ε : ℝ}, ε ≤ 1 →
      p / c * Pat.qKapS h r N Cχ t * (∫ ω, |P.g0R b0 ω|) * √(p * K.card * ∑ m ∈ K, Pat.trI h P.f0R (P.g0R b0) (P.g0R b0) (WithLp.ofLp (lat L m))) +
          (h ^ d * |Pat.B.det|)⁻¹ ^ 2 * (C * (1 + t) ^ (-M') + η) *
            √(p * (∑ m ∈ K, wN (P.γ b0) ‖lat L m‖ ^ 2) * ∑ m ∈ K, Pat.trI h P.f0R (P.g0R b0) (P.g0R b0) (WithLp.ofLp (lat L m))) ≤
        ε * ((h ^ d * |Pat.B.det|)⁻¹ ^ 2 * (∫ ζ, ‖angFT (cplx χ) ζ‖ ^ 2) * ∑ m ∈ K, Pat.trI h P.f0R (P.g0R b0) (P.g0R b0) (WithLp.ofLp (lat L m))) →
      ∀ (Q : (Fin d → ℤ) → Set (Fin d → ℝ)), (∀ m ∈ K, MeasurableSet (Q m)) → Set.PairwiseDisjoint (↑K) Q →
      ∀ {ν : ℝ}, 0 < ν → (∀ m ∈ K, volume.real (Q m) = ν) → (∀ m ∈ K, volume (Q m) < ⊤) →
      (∀ m ∈ K, IntegrableOn (Pat.trI h P.f0R (P.g0R b0) (P.g0R b0)) (Q m)) →
      ∀ {η' δ : ℝ} (ε' : (Fin d → ℤ) → ℝ), 0 ≤ η' → (∀ m ∈ K, 0 ≤ ε' m) → 0 < δ →
      (∀ m ∈ K, ∀ ω ∈ Q m, ∀ y : Fin p → ℂ, (star y ⬝ᵥ (Pat.Gp h P.f0R (WithLp.ofLp (lat L m)) *ᵥ y)).re ≤
        (1 + η') * (star y ⬝ᵥ (Pat.Gp h P.f0R ω *ᵥ y)).re) →
      (∀ m ∈ K, ∀ ω ∈ Q m, ∀ y : Fin p → ℂ,
        |(star y ⬝ᵥ (Pat.Gp h (P.g0R b0) ω *ᵥ y)).re -
            (star y ⬝ᵥ (Pat.Gp h (P.g0R b0) (WithLp.ofLp (lat L m)) *ᵥ y)).re| ≤
          ε' m * (star y ⬝ᵥ (Pat.Gp h P.f0R (WithLp.ofLp (lat L m)) *ᵥ y)).re) →
      (1 - ε) ^ 2 * ((h ^ d * |Pat.B.det|)⁻¹ ^ 2 * (∫ ζ, ‖angFT (cplx χ) ζ‖ ^ 2)) ^ 2 /
          (Pat.sharpGS h r N Cχ L B (∫ x, χ x ^ 2) η (∫ ω, |P.f0R ω|) K.card c t *
            Pat.sharpG1 h r N Cχ (∫ x, χ x ^ 2) η (∫ ω, |P.f0R ω|) c t) *
        (((∫ ω in ⋃ m ∈ K, Q m, Pat.trI h P.f0R (P.g0R b0) (P.g0R b0) ω) / (ν * (1 + η') ^ 2) -
          (1 + δ⁻¹) * p * ∑ m ∈ K, ε' m ^ 2) / (1 + δ)) ≤
      ((GaussianLean.specCov volume (fun j => (WithLp.toLp 2 (Pat.tpt h (rr j) (lam j)) : E))
          (fun ω => P.f0R (WithLp.ofLp ω)))⁻¹ *
        GaussianLean.specCov volume (fun j => (WithLp.toLp 2 (Pat.tpt h (rr j) (lam j)) : E))
          (fun ω => P.g0R b0 (WithLp.ofLp ω)) *
        (GaussianLean.specCov volume (fun j => (WithLp.toLp 2 (Pat.tpt h (rr j) (lam j)) : E))
          (fun ω => P.f0R (WithLp.ofLp ω)))⁻¹ *
        GaussianLean.specCov volume (fun j => (WithLp.toLp 2 (Pat.tpt h (rr j) (lam j)) : E))
          (fun ω => P.g0R b0 (WithLp.ofLp ω))).trace := by
  obtain ⟨C, hC0, H⟩ := P.taperCols_info_ge_trI_env Pat hslow hsoscR b0 hχ hne a hL hsupp hB hr hrN hc hN hg hCχ hF
    hFc hFr M' hM'
  refine ⟨C, hC0, fun η hη => ?_⟩
  obtain ⟨ρ, hρ⟩ := H η hη
  refine ⟨ρ, fun {h} hh hh1 {n} rr lam hcov hinj K hKc {t} ht hK hKρ {c} hc0 S hS hSc {M} e hPD
    hT hG0 hG1 {ε} hε hrel Q hQm hQd {ν} hν0 hν hQf hQi {η' δ} ε' hη' hε' hδ hGs hMs => ?_⟩
  have H1 := hρ hh hh1 rr lam hcov hinj K hKc ht hK hKρ hc0 S hS hSc e hPD hT hG0 hG1 hε hrel
  have H2 := Pat.integral_trI_cells_le_var h P.f0R (P.g0R b0) K Q hQm hQd hν hQf hQi
    (fun m => WithLp.ofLp (lat L m)) S hS ε' hη' hε' hδ hGs hMs
  set T := ∑ m ∈ K, Pat.trI h P.f0R (P.g0R b0) (P.g0R b0) (WithLp.ofLp (lat L m))
  set I := ∫ ω in ⋃ m ∈ K, Q m, Pat.trI h P.f0R (P.g0R b0) (P.g0R b0) ω
  set A := (h ^ d * |Pat.B.det|)⁻¹ ^ 2 * (∫ ζ, ‖angFT (cplx χ) ζ‖ ^ 2)
  set GG := Pat.sharpGS h r N Cχ L B (∫ x, χ x ^ 2) η (∫ ω, |P.f0R ω|) K.card c t *
    Pat.sharpG1 h r N Cχ (∫ x, χ x ^ 2) η (∫ ω, |P.f0R ω|) c t
  have hGG : 0 < GG := mul_pos hG0 hG1
  set E2 := ∑ m ∈ K, ε' m ^ 2
  have hsum : ∑ m ∈ K, (1 + η') ^ 2 * ((1 + δ) * Pat.trI h P.f0R (P.g0R b0) (P.g0R b0) (WithLp.ofLp (lat L m)) +
      (1 + δ⁻¹) * (ε' m ^ 2 * p)) = (1 + η') ^ 2 * ((1 + δ) * T + (1 + δ⁻¹) * p * E2) := by
    have e2 : ∑ m ∈ K, ε' m ^ 2 * (p : ℝ) = p * E2 := by rw [← Finset.sum_mul]; ring
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, e2]; ring
  rw [hsum] at H2
  have h1η : 0 < (1 + η') ^ 2 := by positivity
  have hT' : (I / (ν * (1 + η') ^ 2) - (1 + δ⁻¹) * p * E2) / (1 + δ) ≤ T := by
    rw [div_le_iff₀ (by linarith), sub_le_iff_le_add, div_le_iff₀ (by positivity)]
    nlinarith [H2]
  have hc : 0 ≤ (1 - ε) ^ 2 * A ^ 2 / GG := by positivity
  calc (1 - ε) ^ 2 * A ^ 2 / GG * ((I / (ν * (1 + η') ^ 2) - (1 + δ⁻¹) * p * E2) / (1 + δ))
      ≤ (1 - ε) ^ 2 * A ^ 2 / GG * T := mul_le_mul_of_nonneg_left hT' hc
    _ = (1 - ε) ^ 2 * A ^ 2 * T / GG := by ring
    _ ≤ _ := H1

end MLEJets.Bridge.P1ScoreFamily

namespace MLEJets.Periodic.PerPattern

open MeasureTheory Matrix

variable {d p : ℕ} (P : PerPattern d p)

omit P in
/-- **A sufficient form of the relative-error condition**: if `T ≥ T₀ > 0` and `κ√K' + X√W ≤ εA√T₀`, then
`κ√(K'T) + X√(WT) ≤ ε(AT)` (with `K' = p|K|`, `W = pΣ_mw_m²` this is the hypothesis of `taperCols_info_ge_rel_dom`). -/
lemma rel_of_sqrt {κ X A T T₀ K' W ε : ℝ} (hT₀ : 0 < T₀) (hT : T₀ ≤ T) (hK' : 0 ≤ K')
    (hW : 0 ≤ W) (hεA : 0 ≤ ε * A) (h : κ * √K' + X * √W ≤ ε * A * √T₀) :
    κ * √(K' * T) + X * √(W * T) ≤ ε * (A * T) := by
  have hT0 : 0 ≤ T := hT₀.le.trans hT
  rw [Real.sqrt_mul hK', Real.sqrt_mul hW]
  have h1 : √T₀ ≤ √T := Real.sqrt_le_sqrt hT
  have h2 : (κ * √K' + X * √W) * √T ≤ ε * A * √T₀ * √T := mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg _)
  have h3 : ε * A * √T₀ * √T ≤ ε * A * √T * √T :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hεA) (Real.sqrt_nonneg _)
  have h4 : √T * √T = T := Real.mul_self_sqrt hT0
  calc κ * (√K' * √T) + X * (√W * √T) = (κ * √K' + X * √W) * √T := by ring
    _ ≤ ε * A * √T * √T := h2.trans h3
    _ = ε * (A * T) := by rw [mul_assoc (ε * A), h4]; ring

/-- **The block sum of the `Ĩ^per` integrand from below by the cell integral** (the reverse use of
`integral_trI_cells_le_var`): `((∫_{⋃Q_m}trI)/(ν(1+η)²) − (1+δ⁻¹)pΣ_mε_m²)/(1+δ) ≤ Σ_mtrI(k_m)`; feeds `hT > 0` and the
relative-error condition of the taper bound. -/
theorem trI_sum_ge_integral (h : ℝ) (f g : (Fin d → ℝ) → ℝ) {ι : Type*} (K : Finset ι)
    (Q : ι → Set (Fin d → ℝ)) (hm : ∀ m ∈ K, MeasurableSet (Q m)) (hdisj : Set.PairwiseDisjoint (↑K) Q) {ν : ℝ}
    (hν0 : 0 < ν) (hν : ∀ m ∈ K, volume.real (Q m) = ν) (hfin : ∀ m ∈ K, volume (Q m) < ⊤)
    (hFi : ∀ m ∈ K, IntegrableOn (P.trI h f g g) (Q m)) (k : ι → Fin d → ℝ)
    (S : ι → Matrix (Fin p) (Fin p) ℂ) (hS : ∀ m ∈ K, (S m)ᴴ * P.Gp h f (k m) * S m = 1) {η δ : ℝ}
    (ε : ι → ℝ) (hη : 0 ≤ η) (hε : ∀ m ∈ K, 0 ≤ ε m) (hδ : 0 < δ)
    (hG : ∀ m ∈ K, ∀ ω ∈ Q m, ∀ y : Fin p → ℂ,
      (star y ⬝ᵥ (P.Gp h f (k m) *ᵥ y)).re ≤ (1 + η) * (star y ⬝ᵥ (P.Gp h f ω *ᵥ y)).re)
    (hM : ∀ m ∈ K, ∀ ω ∈ Q m, ∀ y : Fin p → ℂ,
      |(star y ⬝ᵥ (P.Gp h g ω *ᵥ y)).re - (star y ⬝ᵥ (P.Gp h g (k m) *ᵥ y)).re| ≤
        ε m * (star y ⬝ᵥ (P.Gp h f (k m) *ᵥ y)).re) :
    ((∫ ω in ⋃ m ∈ K, Q m, P.trI h f g g ω) / (ν * (1 + η) ^ 2) - (1 + δ⁻¹) * p * ∑ m ∈ K, ε m ^ 2) / (1 + δ) ≤
      ∑ m ∈ K, P.trI h f g g (k m) := by
  have H2 := P.integral_trI_cells_le_var h f g K Q hm hdisj hν hfin hFi k S hS ε hη hε hδ hG hM
  set T := ∑ m ∈ K, P.trI h f g g (k m)
  set I := ∫ ω in ⋃ m ∈ K, Q m, P.trI h f g g ω
  set E2 := ∑ m ∈ K, ε m ^ 2
  have hsum : ∑ m ∈ K, (1 + η) ^ 2 * ((1 + δ) * P.trI h f g g (k m) + (1 + δ⁻¹) * (ε m ^ 2 * p)) =
      (1 + η) ^ 2 * ((1 + δ) * T + (1 + δ⁻¹) * p * E2) := by
    have e2 : ∑ m ∈ K, ε m ^ 2 * (p : ℝ) = p * E2 := by rw [← Finset.sum_mul]; ring
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, e2]; ring
  rw [hsum] at H2
  have h1η : 0 < (1 + η) ^ 2 := by positivity
  rw [div_le_iff₀ (by linarith), sub_le_iff_le_add, div_le_iff₀ (by positivity)]
  nlinarith [H2]

end MLEJets.Periodic.PerPattern
