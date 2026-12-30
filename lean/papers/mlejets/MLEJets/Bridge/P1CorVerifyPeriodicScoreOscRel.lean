import MLEJets.Bridge.P1CorVerifyPeriodicGpFloor

/-!
# `cor:verify`(b), periodic designs, part 61: the score oscillation relative to the envelope

Paper: `supp/part1.tex`, proof of `thm:gdperiodic`, *lower bound* (l.474, "`O(osc_R)`") and the order of limits (l.487,
`ε_{h,R,ρ} → 0` relative to `|u|²`). With `v = Δ_hu → 0` the oscillation must be measured relative to the score
envelope `m̄_v = Σ_a|v_a|m_a` at the block frequency, not by a uniform constant: a uniform `ε'` costs `ε'²p|K|`, and
`|K| ≍ h^{-d}` while `∫_C m̄_v² ≍ |u|²` only after the normalisation, so for `γ_a > 0` a uniform bound does not close.
The paper's `ass:B`(B2) gives exactly the relative form: `|∇_ω∂_jf| ≤ Cw_j(1+|ω|)^{-1}f` and `|∇_ωf| ≤ C(1+|ω|)^{-1}f`
give `|∇s_j| ≤ C'w_j/(1+|ω|)` (`s_j = ∂_jf/f`), hence `|s_j(ξ+ζ) − s_j(ξ)| ≤ εw_j(ξ)` for `|ξ| ≥ ρ(R,ε)`, `|ζ| ≤ R`
(`osc_rel_small_of_fderiv_le`).

General:
* `wN_half_le`: `w_γ(t/2) ≤ 2^γw_γ(t)`;
* **`osc_rel_small_of_fderiv_le`**: `‖∇u(x)‖ ≤ Cw_γ(|x|)/(1+|x|)` ⇒ `|u(ξ+ζ) − u(ξ)| ≤ εw_γ(|ξ|)` for `|ξ| ≥ ρ`, `|ζ| ≤ R`;
* **`integral_trI_cells_le_var`**: `integral_trI_cells_le` with a per-cell oscillation constant `ε_m`;
* **`taperCols_info_ge_integral_diag_var`**: `taperCols_info_ge_integral_diag` with `ε_m`: error `(1+δ⁻¹)pΣ_mε_m²`.

Paper-specific (`P1ScoreFamily`):
* **`hsoscRel_of_fderiv_le`**: the relative score oscillation from (B2) for `s_a`;
* `abs_gv_sub_le_rel`, **`gv_slow_rel`**: `|g_v(ζ+k) − g_v(k)| ≤ εm̄_v(k)f₀(k)`;
* **`quad_Gp_gv_osc_rel`**: `|Re y^*(G'_h[g_v](ω) − G'_h[g_v](k))y| ≤ εm̄_v(k)Re y^*G'_h[f₀](k)y`;
* **`cell_slow_hyps_rel`**: `hGs` and `hMs` with `ε'_m = εm̄_v(k_m)` on the lattice cells.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.Periodic

open MLEJets.Bridge

/-- `w_γ(t/2) ≤ 2^γw_γ(t)` for `t ≥ 0`. -/
lemma wN_half_le {γ t : ℝ} (hγ : 0 ≤ γ) (ht : 0 ≤ t) : wN γ (t / 2) ≤ 2 ^ γ * wN γ t := by
  unfold wN
  rw [abs_of_nonneg (by linarith : 0 ≤ t / 2), abs_of_nonneg ht]
  have h1 : (1 + t) / 2 ≤ 1 + t / 2 := by linarith
  have h2 := Real.rpow_le_rpow_of_nonpos (by positivity : (0 : ℝ) < (1 + t) / 2) h1 (neg_nonpos.2 hγ)
  have e : ((1 + t) / 2) ^ (-γ) = 2 ^ γ * (1 + t) ^ (-γ) := by
    rw [Real.div_rpow (by positivity) (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul,
      mul_comm]
  rw [e] at h2
  exact h2

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Relative oscillation from a decaying gradient**: `‖∇u(x)‖ ≤ Cw_γ(|x|)/(1+|x|)` gives, for every `R` and `ε > 0`,
`|u(ξ+ζ) − u(ξ)| ≤ εw_γ(|ξ|)` for `|ξ| ≥ ρ`, `|ζ| ≤ R`. -/
theorem osc_rel_small_of_fderiv_le {u : F → ℝ} {γ C : ℝ} (hγ : 0 ≤ γ) (hC : 0 ≤ C)
    (hd : ∀ x, DifferentiableAt ℝ u x) (hb : ∀ x, ‖fderiv ℝ u x‖ ≤ C * wN γ ‖x‖ / (1 + ‖x‖)) (R ε : ℝ)
    (hε : 0 < ε) :
    ∃ ρ : ℝ, ∀ ξ : F, ρ ≤ ‖ξ‖ → ∀ ζ : F, ‖ζ‖ ≤ R → |u (ξ + ζ) - u ξ| ≤ ε * wN γ ‖ξ‖ := by
  set K := 2 ^ γ * C * 2 * |R|
  have hK : 0 ≤ K := by positivity
  refine ⟨2 * |R| + K / ε, fun ξ hξ ζ hζ => ?_⟩
  have hR : ‖ζ‖ ≤ |R| := hζ.trans (le_abs_self R)
  have hKε : 0 ≤ K / ε := by positivity
  have hξ2 : 2 * |R| ≤ ‖ξ‖ := by linarith
  set G := 2 ^ γ * C * wN γ ‖ξ‖ * (2 / (1 + ‖ξ‖))
  have hseg : ∀ x ∈ segment ℝ ξ (ξ + ζ), ‖fderiv ℝ u x‖ ≤ G := by
    intro x hx
    rw [segment_eq_image'] at hx
    obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hx
    have e : ξ + ζ - ξ = ζ := by abel
    rw [e]
    have hy : ‖ξ‖ / 2 ≤ ‖ξ + t • ζ‖ := by
      have := norm_sub_norm_le ξ (-(t • ζ))
      rw [sub_neg_eq_add, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0] at this
      have : t * ‖ζ‖ ≤ |R| := by nlinarith [norm_nonneg ζ]
      linarith
    have hw : wN γ ‖ξ + t • ζ‖ ≤ 2 ^ γ * wN γ ‖ξ‖ :=
      (MLEJets.Bridge.P1ScoreFamily.wN_anti hγ (by positivity) hy).trans (wN_half_le hγ (norm_nonneg _))
    have hd1 : 1 / (1 + ‖ξ + t • ζ‖) ≤ 2 / (1 + ‖ξ‖) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    refine (hb _).trans ?_
    have hw0 := wN_nonneg γ ‖ξ + t • ζ‖
    calc C * wN γ ‖ξ + t • ζ‖ / (1 + ‖ξ + t • ζ‖) = C * wN γ ‖ξ + t • ζ‖ * (1 / (1 + ‖ξ + t • ζ‖)) := by ring
      _ ≤ C * (2 ^ γ * wN γ ‖ξ‖) * (2 / (1 + ‖ξ‖)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hw hC) hd1 (by positivity)
            (mul_nonneg hC (mul_nonneg (by positivity) (wN_nonneg _ _)))
      _ = G := by simp only [G]; ring
  have H := (convex_segment ξ (ξ + ζ)).norm_image_sub_le_of_norm_fderiv_le (fun x _ => hd x) hseg
    (left_mem_segment ℝ ξ (ξ + ζ)) (right_mem_segment ℝ ξ (ξ + ζ))
  rw [Real.norm_eq_abs, add_sub_cancel_left] at H
  have hw0 := wN_nonneg γ ‖ξ‖
  have hG0 : 0 ≤ G := by positivity
  refine H.trans ?_
  have h1 : G * ‖ζ‖ ≤ G * |R| := mul_le_mul_of_nonneg_left hR hG0
  have h2 : G * |R| = wN γ ‖ξ‖ * (K / (1 + ‖ξ‖)) := by simp only [G, K]; ring
  have h3 : K / (1 + ‖ξ‖) ≤ ε := by
    rw [div_le_iff₀ (by positivity)]
    have : K / ε * ε = K := div_mul_cancel₀ _ hε.ne'
    have h4 := mul_le_mul_of_nonneg_left hξ hε.le
    nlinarith [abs_nonneg R]
  calc G * ‖ζ‖ ≤ wN γ ‖ξ‖ * (K / (1 + ‖ξ‖)) := h1.trans h2.le
    _ ≤ wN γ ‖ξ‖ * ε := mul_le_mul_of_nonneg_left h3 hw0
    _ = ε * wN γ ‖ξ‖ := mul_comm _ _

end MLEJets.Periodic

namespace MLEJets.Periodic.PerPattern

open MeasureTheory Complex Set GaussianLean.Taper GaussianLean.Poisson Matrix
open scoped Real RealInnerProductSpace

variable {d p : ℕ} (P : PerPattern d p)

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **`integral_trI_cells_le` with a per-cell oscillation constant**: `|Re y^*(G'_h[g](ω) − G'_h[g](k_m))y| ≤
ε_mRe y^*G'_h[f](k_m)y` on `Q_m` gives `∫_{⋃Q_m}trI_h ≤ νΣ_m(1+η)²((1+δ)trI_h(k_m) + (1+δ⁻¹)ε_m²p)`. -/
theorem integral_trI_cells_le_var (h : ℝ) (f g : (Fin d → ℝ) → ℝ) {ι : Type*} (K : Finset ι)
    (Q : ι → Set (Fin d → ℝ)) (hm : ∀ m ∈ K, MeasurableSet (Q m)) (hdisj : Set.PairwiseDisjoint (↑K) Q) {ν : ℝ}
    (hν : ∀ m ∈ K, volume.real (Q m) = ν) (hfin : ∀ m ∈ K, volume (Q m) < ⊤)
    (hFi : ∀ m ∈ K, IntegrableOn (P.trI h f g g) (Q m)) (k : ι → Fin d → ℝ)
    (S : ι → Matrix (Fin p) (Fin p) ℂ) (hS : ∀ m ∈ K, (S m)ᴴ * P.Gp h f (k m) * S m = 1) {η δ : ℝ}
    (ε : ι → ℝ) (hη : 0 ≤ η) (hε : ∀ m ∈ K, 0 ≤ ε m) (hδ : 0 < δ)
    (hG : ∀ m ∈ K, ∀ ω ∈ Q m, ∀ y : Fin p → ℂ,
      (star y ⬝ᵥ (P.Gp h f (k m) *ᵥ y)).re ≤ (1 + η) * (star y ⬝ᵥ (P.Gp h f ω *ᵥ y)).re)
    (hM : ∀ m ∈ K, ∀ ω ∈ Q m, ∀ y : Fin p → ℂ,
      |(star y ⬝ᵥ (P.Gp h g ω *ᵥ y)).re - (star y ⬝ᵥ (P.Gp h g (k m) *ᵥ y)).re| ≤
        ε m * (star y ⬝ᵥ (P.Gp h f (k m) *ᵥ y)).re) :
    ∫ ω in ⋃ m ∈ K, Q m, P.trI h f g g ω ≤
      ν * ∑ m ∈ K, (1 + η) ^ 2 * ((1 + δ) * P.trI h f g g (k m) + (1 + δ⁻¹) * (ε m ^ 2 * p)) := by
  refine MLEJets.Periodic.integral_biUnion_le_cell_sum volume K Q hm hdisj hν hfin hFi _ fun m hm' ω hω => ?_
  have h1 := P.trI_le_of_slow h f g (hS m hm') hη (hε m hm') (hG m hm' ω hω) (hM m hm' ω hω)
  have h0 := P.trI_nonneg_of_whiten h f g (hS m hm')
  have h2 := MLEJets.Periodic.sq_sqrt_add_le (b := ε m * √p) h0 hδ
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg p)] at h2
  calc P.trI h f g g ω ≤ (1 + η) ^ 2 * (√(P.trI h f g g (k m)) + ε m * √p) ^ 2 := h1
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)

/-- **The taper lower bound in integral form with per-cell oscillation constants** (`taperCols_info_ge_integral_diag`
with `ε'_m` in place of a uniform `ε'`): the error is `(1+δ⁻¹)pΣ_mε'_m²`. -/
theorem taperCols_info_ge_integral_diag_var {f g : (Fin d → ℝ) → ℝ} {Cf Mf : ℝ}
    (hf : DensityRatio (fun x : E => f (WithLp.ofLp x)) Cf Mf) (hii : SlowVar (fun x : E => f (WithLp.ofLp x)))
    (hfm : Measurable f) (hfi : Integrable f) (hfe : ∀ v, f (-v) = f v)
    (hgm : Measurable g) {Sg : ℝ} (hSg : 0 ≤ Sg) (hgf : ∀ ω, |g ω| ≤ Sg * f ω)
    (hslow : ∀ R : ℝ, ∀ ε > 0, ∃ ρ : ℝ, ∀ k ζ : E, ρ ≤ ‖k‖ → ‖ζ‖ ≤ R →
      |g (WithLp.ofLp (ζ + k)) - g (WithLp.ofLp k)| ≤ ε * f (WithLp.ofLp k))
    (hgi : Integrable g) (hge : ∀ v, g (-v) = g v)
    {χ : E → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0)
    (a : Fin d → ℝ) {L : ℝ} (hL : 0 < L) (hsupp : Function.support χ ⊆ cube a L) {B : ℝ}
    (hB : ∀ x, |χ x| ≤ B) {r N Cχ : ℝ} (hr : (d : ℝ) < r) (hrN : r ≤ N) (hc : Continuous (cplx χ))
    (hN : (d : ℝ) < N) (hg : Decay (cplx χ) N) (hCχ : 0 ≤ Cχ)
    (hF : ∀ ξ, ‖angFT (cplx χ) ξ‖ ≤ Cχ * (1 + ‖ξ‖) ^ (-N))
    (hFc : Continuous (angFT (cplx χ))) (hFr : GaussianLean.Taper.RapidDecay (angFT (cplx χ))) (M' : ℝ) (hM' : 0 ≤ M') :
    ∃ C, 0 ≤ C ∧ ∀ η > 0, ∃ ρ : ℝ, ∀ {h : ℝ}, 0 < h → h ≤ 1 →
      (∀ ω, Summable fun q => f (P.als h ω q)) → (∀ ω, Summable fun q => |f (P.als h ω q)|) →
      ∀ {n : ℕ} (rr : Fin n → Fin p) (lam : Fin n → Fin d → ℤ),
      (∀ r₀ l, cplx χ (WithLp.toLp 2 (P.tpt h r₀ l)) ≠ 0 → ∃ j, rr j = r₀ ∧ lam j = l) →
      (∀ i j, rr i = rr j → lam i = lam j → i = j) →
      ∀ K : Finset (Fin d → ℤ), ∀ {t : ℝ}, 0 < t → (∀ m ∈ K, P.KIn h t (WithLp.ofLp (lat L m))) →
      (∀ q : Fin d → ℤ, ∀ m ∈ K, ρ ≤ ‖lat L m + WithLp.toLp 2 ((2 * Real.pi / h) • P.dual q)‖) →
      ∀ {c : ℝ}, 0 < c → ∀ S : (Fin d → ℤ) → Matrix (Fin p) (Fin p) ℂ,
      (∀ m ∈ K, (S m)ᴴ * P.Gp h f (WithLp.ofLp (lat L m)) * S m = 1) →
      (∀ m ∈ K, ∀ v : Fin p → ℂ,
        c * (star v ⬝ᵥ v).re ≤ (star v ⬝ᵥ (P.Gp h f (WithLp.ofLp (lat L m)) *ᵥ v)).re) →
      ∀ {M : ℕ} (e : Fin M ≃ K × Fin p),
      (GaussianLean.specCov volume (fun j => (WithLp.toLp 2 (P.tpt h (rr j) (lam j)) : E))
        (fun ω => f (WithLp.ofLp ω))).PosDef →
      0 < ∑ m ∈ K, P.trI h f g g (WithLp.ofLp (lat L m)) →
      0 < P.sharpGS h r N Cχ L B (∫ x, χ x ^ 2) η (∫ ω, |f ω|) K.card c t →
      0 < P.sharpG1 h r N Cχ (∫ x, χ x ^ 2) η (∫ ω, |f ω|) c t →
      ∀ {ε τ : ℝ}, ε ≤ 1 → 0 < τ → τ * K.card ≤ ∑ m ∈ K, P.trI h f g g (WithLp.ofLp (lat L m)) →
      (p / c * P.qKapS h r N Cχ t * (∫ ω, |g ω|) +
          (h ^ d * |P.B.det|)⁻¹ ^ 2 * (C * (1 + t) ^ (-M') + η)) * √(p : ℝ) ≤
        ε * ((h ^ d * |P.B.det|)⁻¹ ^ 2 * ((2 * Real.pi) ^ d * ∫ x, χ x ^ 2)) * √τ →
      ∀ (Q : (Fin d → ℤ) → Set (Fin d → ℝ)), (∀ m ∈ K, MeasurableSet (Q m)) → Set.PairwiseDisjoint (↑K) Q →
      ∀ {ν : ℝ}, 0 < ν → (∀ m ∈ K, volume.real (Q m) = ν) → (∀ m ∈ K, volume (Q m) < ⊤) →
      (∀ m ∈ K, IntegrableOn (P.trI h f g g) (Q m)) → ∀ {η' δ : ℝ} (ε' : (Fin d → ℤ) → ℝ), 0 ≤ η' → (∀ m ∈ K, 0 ≤ ε' m) → 0 < δ →
      (∀ m ∈ K, ∀ ω ∈ Q m, ∀ y : Fin p → ℂ, (star y ⬝ᵥ (P.Gp h f (WithLp.ofLp (lat L m)) *ᵥ y)).re ≤
        (1 + η') * (star y ⬝ᵥ (P.Gp h f ω *ᵥ y)).re) →
      (∀ m ∈ K, ∀ ω ∈ Q m, ∀ y : Fin p → ℂ,
        |(star y ⬝ᵥ (P.Gp h g ω *ᵥ y)).re - (star y ⬝ᵥ (P.Gp h g (WithLp.ofLp (lat L m)) *ᵥ y)).re| ≤
          ε' m * (star y ⬝ᵥ (P.Gp h f (WithLp.ofLp (lat L m)) *ᵥ y)).re) →
      (1 - ε) ^ 2 * ((h ^ d * |P.B.det|)⁻¹ ^ 2 * ((2 * Real.pi) ^ d * ∫ x, χ x ^ 2)) ^ 2 /
          (P.sharpGS h r N Cχ L B (∫ x, χ x ^ 2) η (∫ ω, |f ω|) K.card c t *
            P.sharpG1 h r N Cχ (∫ x, χ x ^ 2) η (∫ ω, |f ω|) c t) *
        (((∫ ω in ⋃ m ∈ K, Q m, P.trI h f g g ω) / (ν * (1 + η') ^ 2) -
          (1 + δ⁻¹) * p * ∑ m ∈ K, ε' m ^ 2) / (1 + δ)) ≤
      ((GaussianLean.specCov volume (fun j => (WithLp.toLp 2 (P.tpt h (rr j) (lam j)) : E))
          (fun ω => f (WithLp.ofLp ω)))⁻¹ *
        GaussianLean.specCov volume (fun j => (WithLp.toLp 2 (P.tpt h (rr j) (lam j)) : E))
          (fun ω => g (WithLp.ofLp ω)) *
        (GaussianLean.specCov volume (fun j => (WithLp.toLp 2 (P.tpt h (rr j) (lam j)) : E))
          (fun ω => f (WithLp.ofLp ω)))⁻¹ *
        GaussianLean.specCov volume (fun j => (WithLp.toLp 2 (P.tpt h (rr j) (lam j)) : E))
          (fun ω => g (WithLp.ofLp ω))).trace := by
  obtain ⟨C, hC0, H⟩ := P.taperCols_info_ge_rate_diag_trI hf hii hfm hfi hfe hgm hSg hgf hslow hgi hge hχ hne a hL hsupp hB hr
    hrN hc hN hg hCχ hF hFc hFr M' hM'
  refine ⟨C, hC0, fun η hη => ?_⟩
  obtain ⟨ρ, hρ⟩ := H η hη
  refine ⟨ρ, fun {h} hh hh1 hs hsa {n} rr lam hcov hinj K {t} ht hK hKρ {c} hc0 S hS hSc {M} e hPD
    hT hG0 hG1 {ε τ} hε hτ hTτ hrel Q hQm hQd {ν} hν0 hν hQf hQi {η' δ} ε' hη' hε' hδ hGs hMs => ?_⟩
  have H1 := hρ hh hh1 hs hsa rr lam hcov hinj K ht hK hKρ hc0 S hS hSc e hPD hT hG0 hG1 hε hτ hTτ hrel
  have H2 := P.integral_trI_cells_le_var h f g K Q hQm hQd hν hQf hQi (fun m => WithLp.ofLp (lat L m)) S hS ε' hη'
    hε' hδ hGs hMs
  set T := ∑ m ∈ K, P.trI h f g g (WithLp.ofLp (lat L m))
  set I := ∫ ω in ⋃ m ∈ K, Q m, P.trI h f g g ω
  set a := (h ^ d * |P.B.det|)⁻¹ ^ 2 * ((2 * Real.pi) ^ d * ∫ x, χ x ^ 2)
  set GG := P.sharpGS h r N Cχ L B (∫ x, χ x ^ 2) η (∫ ω, |f ω|) K.card c t *
    P.sharpG1 h r N Cχ (∫ x, χ x ^ 2) η (∫ ω, |f ω|) c t
  have hGG : 0 < GG := mul_pos hG0 hG1
  set E2 := ∑ m ∈ K, ε' m ^ 2
  have hsum : ∑ m ∈ K, (1 + η') ^ 2 * ((1 + δ) * P.trI h f g g (WithLp.ofLp (lat L m)) + (1 + δ⁻¹) * (ε' m ^ 2 * p)) =
      (1 + η') ^ 2 * ((1 + δ) * T + (1 + δ⁻¹) * p * E2) := by
    have e2 : ∑ m ∈ K, ε' m ^ 2 * (p : ℝ) = p * E2 := by rw [← Finset.sum_mul]; ring
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, e2]; ring
  rw [hsum] at H2
  have h1η : 0 < (1 + η') ^ 2 := by positivity
  have hT' : (I / (ν * (1 + η') ^ 2) - (1 + δ⁻¹) * p * E2) / (1 + δ) ≤ T := by
    rw [div_le_iff₀ (by linarith), sub_le_iff_le_add, div_le_iff₀ (by positivity)]
    nlinarith [H2]
  have hc : 0 ≤ (1 - ε) ^ 2 * a ^ 2 / GG := by positivity
  calc (1 - ε) ^ 2 * a ^ 2 / GG * ((I / (ν * (1 + η') ^ 2) - (1 + δ⁻¹) * p * E2) / (1 + δ))
      ≤ (1 - ε) ^ 2 * a ^ 2 / GG * T := mul_le_mul_of_nonneg_left hT' hc
    _ = (1 - ε) ^ 2 * a ^ 2 * T / GG := by ring
    _ ≤ _ := H1

end MLEJets.Periodic.PerPattern

namespace MLEJets.Bridge.P1ScoreFamily

open Real MeasureTheory Matrix GaussianLean GaussianLean.Taper MLEJets.Periodic

variable {d : ℕ} {q p : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] (P : P1ScoreFamily q N d)

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **The relative score oscillation from (B2)**: `|∇s_a(x)| ≤ Cw_a(|x|)/(1+|x|)` (a consequence of `ass:B`(B2):
`∇s_a = ∇∂_af/f − s_a∇f/f`) gives `|s_a(ξ+ζ) − s_a(ξ)| ≤ εw_a(|ξ|)` for `|ξ| ≥ ρ(R,ε)`, `|ζ| ≤ R`. -/
theorem hsoscRel_of_fderiv_le {C : ℝ} (hC : 0 ≤ C) (hd : ∀ a x, DifferentiableAt ℝ (P.sc a) x)
    (hb : ∀ a x, ‖fderiv ℝ (P.sc a) x‖ ≤ C * wN (P.γ a) ‖x‖ / (1 + ‖x‖)) :
    ∀ a, ∀ R ε : ℝ, 0 < ε → ∃ ρ : ℝ, ∀ ξ : E, ρ ≤ ‖ξ‖ → ∀ ζ : E, ‖ζ‖ ≤ R →
      |P.sc a (ξ + ζ) - P.sc a ξ| ≤ ε * wN (P.γ a) ‖ξ‖ :=
  fun a R ε hε => osc_rel_small_of_fderiv_le (P.γ_nonneg a) hC (hd a) (hb a) R ε hε

/-- `m̄_v` is decreasing in `|ω|`. -/
lemma mbar_anti (v : Fin q → ℝ) {ω ω' : Fin d → ℝ}
    (h : ‖(WithLp.toLp 2 ω : E)‖ ≤ ‖(WithLp.toLp 2 ω' : E)‖) : P.mbar v ω' ≤ P.mbar v ω := by
  unfold mbar
  exact Finset.sum_le_sum fun a _ =>
    mul_le_mul_of_nonneg_left (wN_anti (P.γ_nonneg a) (norm_nonneg _) h) (abs_nonneg _)

/-- Pointwise relative oscillation of `g_v`: `|f₀(x) − f₀(y)| ≤ η'f₀(y)`, `f₀(x) ≤ 2f₀(y)`,
`|s_a(x) − s_a(y)| ≤ ε₀w_a(|y|)` ⇒ `|g_v(x) − g_v(y)| ≤ (2ε₀ + C_ℓη')m̄_v(y)f₀(y)`. -/
lemma abs_gv_sub_le_rel (v : Fin q → ℝ) (x y : E) {η' ε₀ : ℝ}
    (hf : |P.f0R (WithLp.ofLp x) - P.f0R (WithLp.ofLp y)| ≤ η' * P.f0R (WithLp.ofLp y))
    (hf2 : P.f0R (WithLp.ofLp x) ≤ 2 * P.f0R (WithLp.ofLp y))
    (hs : ∀ a, |P.sc a x - P.sc a y| ≤ ε₀ * wN (P.γ a) ‖y‖) :
    |P.gv v (WithLp.ofLp x) - P.gv v (WithLp.ofLp y)| ≤
      (2 * ε₀ + P.Cℓ * η') * P.mbar v (WithLp.ofLp y) * P.f0R (WithLp.ofLp y) := by
  simp only [gv, g0R, mbar, WithLp.toLp_ofLp]
  rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  have hfx := (P.f0R_pos (WithLp.ofLp x)).le
  have hfy := (P.f0R_pos (WithLp.ofLp y)).le
  have hw := wN_nonneg (P.γ a) ‖y‖
  have e : v a * (P.sc a x * P.f0R (WithLp.ofLp x)) - v a * (P.sc a y * P.f0R (WithLp.ofLp y)) =
      v a * ((P.sc a x - P.sc a y) * P.f0R (WithLp.ofLp x) +
        P.sc a y * (P.f0R (WithLp.ofLp x) - P.f0R (WithLp.ofLp y))) := by ring
  rw [e, abs_mul]
  have h1 : |(P.sc a x - P.sc a y) * P.f0R (WithLp.ofLp x)| ≤
      ε₀ * wN (P.γ a) ‖y‖ * (2 * P.f0R (WithLp.ofLp y)) := by
    rw [abs_mul, abs_of_nonneg hfx]
    exact mul_le_mul (hs a) hf2 hfx ((abs_nonneg _).trans (hs a))
  have h2 : |P.sc a y * (P.f0R (WithLp.ofLp x) - P.f0R (WithLp.ofLp y))| ≤
      P.Cℓ * wN (P.γ a) ‖y‖ * (η' * P.f0R (WithLp.ofLp y)) := by
    rw [abs_mul]
    exact mul_le_mul (P.sc_abs_le a y) hf (abs_nonneg _) (mul_nonneg P.Cℓ_nonneg hw)
  have h3 := (abs_add_le _ _).trans (add_le_add h1 h2)
  calc |v a| * |(P.sc a x - P.sc a y) * P.f0R (WithLp.ofLp x) +
        P.sc a y * (P.f0R (WithLp.ofLp x) - P.f0R (WithLp.ofLp y))| ≤
      |v a| * (ε₀ * wN (P.γ a) ‖y‖ * (2 * P.f0R (WithLp.ofLp y)) +
        P.Cℓ * wN (P.γ a) ‖y‖ * (η' * P.f0R (WithLp.ofLp y))) := mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
    _ = (2 * ε₀ + P.Cℓ * η') * (|v a| * wN (P.γ a) ‖y‖) * P.f0R (WithLp.ofLp y) := by ring

/-- **Relative slow variation of `g_v`**: under `hslow` and the relative score oscillation `hsoscR`
(`hsoscRel_of_fderiv_le`), `|g_v(ζ+k) − g_v(k)| ≤ εm̄_v(k)f₀(k)` for `|k| ≥ ρ`, `|ζ| ≤ R`. -/
theorem gv_slow_rel
    (hslow : ∀ R η : ℝ, 0 < η → ∃ ρ : ℝ, ∀ ξ : E, ρ ≤ ‖ξ‖ → ∀ ζ, ‖ζ‖ ≤ R →
      P.f0R (WithLp.ofLp ξ) ≤ (1 + η) * P.f0R (WithLp.ofLp (ξ - ζ)))
    (hsoscR : ∀ a, ∀ R ε : ℝ, 0 < ε → ∃ ρ : ℝ, ∀ ξ : E, ρ ≤ ‖ξ‖ → ∀ ζ : E, ‖ζ‖ ≤ R →
      |P.sc a (ξ + ζ) - P.sc a ξ| ≤ ε * wN (P.γ a) ‖ξ‖) (v : Fin q → ℝ) :
    ∀ R : ℝ, ∀ ε > 0, ∃ ρ : ℝ, ∀ k ζ : E, ρ ≤ ‖k‖ → ‖ζ‖ ≤ R →
      |P.gv v (WithLp.ofLp (ζ + k)) - P.gv v (WithLp.ofLp k)| ≤
        ε * P.mbar v (WithLp.ofLp k) * P.f0R (WithLp.ofLp k) := by
  intro R ε hε
  set ε₀ := ε / 4 with hε₀
  set η := min 1 (ε / (4 * (P.Cℓ + 1))) with hηd
  have hCl := P.Cℓ_nonneg
  have hε₀p : 0 < ε₀ := by positivity
  have hηp : 0 < η := lt_min one_pos (by positivity)
  obtain ⟨ρ1, hρ1⟩ := hslow R η hηp
  choose ρa hρa using fun a => hsoscR a R ε₀ hε₀p
  refine ⟨|ρ1| + |R| + ∑ a, |ρa a|, fun k ζ hk hζ => ?_⟩
  have hR : ‖ζ‖ ≤ |R| := hζ.trans (le_abs_self R)
  have hsum0 : 0 ≤ ∑ a, |ρa a| := Finset.sum_nonneg fun a _ => abs_nonneg _
  have hk1 : ρ1 ≤ ‖k‖ := by linarith [le_abs_self ρ1, abs_nonneg R]
  have hx1 : ρ1 ≤ ‖ζ + k‖ := by
    have := norm_sub_norm_le k (-ζ)
    rw [sub_neg_eq_add, norm_neg, add_comm k ζ] at this
    linarith [le_abs_self ρ1]
  have hA : P.f0R (WithLp.ofLp (ζ + k)) ≤ (1 + η) * P.f0R (WithLp.ofLp k) := by
    have := hρ1 (ζ + k) hx1 ζ hζ
    rwa [add_sub_cancel_left] at this
  have hB : P.f0R (WithLp.ofLp k) ≤ (1 + η) * P.f0R (WithLp.ofLp (ζ + k)) := by
    have := hρ1 k hk1 (-ζ) (by rwa [norm_neg])
    rwa [sub_neg_eq_add, add_comm k ζ] at this
  have hη1 : η ≤ 1 := min_le_left _ _
  have hfx := (P.f0R_pos (WithLp.ofLp (ζ + k))).le
  have hfk := (P.f0R_pos (WithLp.ofLp k)).le
  have hf : |P.f0R (WithLp.ofLp (ζ + k)) - P.f0R (WithLp.ofLp k)| ≤ (2 * η) * P.f0R (WithLp.ofLp k) := by
    rw [abs_le]; constructor <;> nlinarith
  have hf2 : P.f0R (WithLp.ofLp (ζ + k)) ≤ 2 * P.f0R (WithLp.ofLp k) := by nlinarith
  have hs : ∀ a, |P.sc a (ζ + k) - P.sc a k| ≤ ε₀ * wN (P.γ a) ‖k‖ := by
    intro a
    have hka : ρa a ≤ ‖k‖ := by
      have := Finset.single_le_sum (f := fun a => |ρa a|) (fun a _ => abs_nonneg _) (Finset.mem_univ a)
      linarith [le_abs_self (ρa a), abs_nonneg ρ1, abs_nonneg R]
    have := hρa a k hka ζ hζ
    rwa [add_comm k ζ] at this
  have H := P.abs_gv_sub_le_rel v (ζ + k) k hf hf2 hs
  have hm := P.mbar_nonneg v (WithLp.ofLp k)
  refine H.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hm) hfk)
  have hη2 : η * (4 * (P.Cℓ + 1)) ≤ ε := by
    have := min_le_right 1 (ε / (4 * (P.Cℓ + 1)))
    rw [← hηd] at this
    rwa [le_div_iff₀ (by positivity)] at this
  nlinarith

/-- **`O(osc_R)` relative to the envelope** (the hypothesis `hMs` of `taperCols_info_ge_integral_diag_var` with
`ε'_m = εm̄_v(k_m)`): for `k` in the cell, `|k| ≥ ρ + R`, `|ω − k| ≤ R`,
`|Re y^*(G'_h[g_v](ω) − G'_h[g_v](k))y| ≤ εm̄_v(k)Re y^*G'_h[f₀](k)y`. -/
theorem quad_Gp_gv_osc_rel (Pat : PerPattern d p)
    (hslow : ∀ R η : ℝ, 0 < η → ∃ ρ : ℝ, ∀ ξ : E, ρ ≤ ‖ξ‖ → ∀ ζ, ‖ζ‖ ≤ R →
      P.f0R (WithLp.ofLp ξ) ≤ (1 + η) * P.f0R (WithLp.ofLp (ξ - ζ)))
    (hsoscR : ∀ a, ∀ R ε : ℝ, 0 < ε → ∃ ρ : ℝ, ∀ ξ : E, ρ ≤ ‖ξ‖ → ∀ ζ : E, ‖ζ‖ ≤ R →
      |P.sc a (ξ + ζ) - P.sc a ξ| ≤ ε * wN (P.γ a) ‖ξ‖) (v : Fin q → ℝ) (R ε : ℝ) (hε : 0 < ε) :
    ∃ ρ : ℝ, ∀ h, 0 < h → ∀ k ω : Fin d → ℝ, k ∈ Pat.cell h → ρ + R ≤ ‖(WithLp.toLp 2 k : E)‖ →
      ‖(WithLp.toLp 2 (ω - k) : E)‖ ≤ R → ∀ y : Fin p → ℂ,
      |(star y ⬝ᵥ (Pat.Gp h (P.gv v) ω *ᵥ y)).re - (star y ⬝ᵥ (Pat.Gp h (P.gv v) k *ᵥ y)).re| ≤
        ε * P.mbar v k * (star y ⬝ᵥ (Pat.Gp h P.f0R k *ᵥ y)).re := by
  obtain ⟨ρ, hρ⟩ := P.gv_slow_rel hslow hsoscR v R ε hε
  refine ⟨ρ, fun h hh k ω hk hkρ hωk y => ?_⟩
  have hR0 : 0 ≤ R := (norm_nonneg _).trans hωk
  refine Pat.abs_quad_Gp_sub_le hh.ne' (Pat.summable_als hh P.s_gt (P.gv_le v) ω)
    (Pat.summable_als hh P.s_gt (P.gv_le v) k) (Pat.summable_als hh P.s_gt P.f0R_le k) (fun l => ?_) y
  have e : (WithLp.toLp 2 (Pat.als h ω l) : E) = WithLp.toLp 2 (ω - k) + WithLp.toLp 2 (Pat.als h k l) := by
    rw [← WithLp.toLp_add]; congr 1; simp only [PerPattern.als]; abel
  have hkl := Pat.norm_als_ge hk l
  have hn : ρ ≤ ‖(WithLp.toLp 2 (Pat.als h k l) : E)‖ := by linarith
  have := hρ _ _ hn hωk
  rw [← e, WithLp.ofLp_toLp, WithLp.ofLp_toLp] at this
  refine this.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (P.mbar_anti v hkl) hε.le)
    (P.f0R_pos _).le)

/-- **The slow-variation hypotheses on the lattice cells, relative form** (`cell_slow_hyps` with
`ε'_m = ε'm̄_v(k_m)`). -/
theorem cell_slow_hyps_rel (Pat : PerPattern d p)
    (hslow : ∀ R η : ℝ, 0 < η → ∃ ρ : ℝ, ∀ ξ : E, ρ ≤ ‖ξ‖ → ∀ ζ, ‖ζ‖ ≤ R →
      P.f0R (WithLp.ofLp ξ) ≤ (1 + η) * P.f0R (WithLp.ofLp (ξ - ζ)))
    (hsoscR : ∀ a, ∀ R ε : ℝ, 0 < ε → ∃ ρ : ℝ, ∀ ξ : E, ρ ≤ ‖ξ‖ → ∀ ζ : E, ‖ζ‖ ≤ R →
      |P.sc a (ξ + ζ) - P.sc a ξ| ≤ ε * wN (P.γ a) ‖ξ‖) (v : Fin q → ℝ) {L : ℝ} (hL : 0 < L) {η' ε' : ℝ}
    (hη' : 0 < η') (hε' : 0 < ε') :
    ∃ ρ₁ : ℝ, ∀ h, 0 < h → ∀ m : Fin d → ℤ, WithLp.ofLp (lat L m) ∈ Pat.cell h → ρ₁ ≤ ‖lat L m‖ →
      (∀ ω ∈ PerPattern.cellQ L m, ∀ y : Fin p → ℂ,
        (star y ⬝ᵥ (Pat.Gp h P.f0R (WithLp.ofLp (lat L m)) *ᵥ y)).re ≤
          (1 + η') * (star y ⬝ᵥ (Pat.Gp h P.f0R ω *ᵥ y)).re) ∧
      (∀ ω ∈ PerPattern.cellQ L m, ∀ y : Fin p → ℂ,
        |(star y ⬝ᵥ (Pat.Gp h (P.gv v) ω *ᵥ y)).re -
            (star y ⬝ᵥ (Pat.Gp h (P.gv v) (WithLp.ofLp (lat L m)) *ᵥ y)).re| ≤
          ε' * P.mbar v (WithLp.ofLp (lat L m)) *
            (star y ⬝ᵥ (Pat.Gp h P.f0R (WithLp.ofLp (lat L m)) *ᵥ y)).re) := by
  set R := 2 * π / L * √d / 2
  obtain ⟨ρG, hρG⟩ := P.quad_Gp_slow_fam Pat hslow R η' hη'
  obtain ⟨ρM, hρM⟩ := P.quad_Gp_gv_osc_rel Pat hslow hsoscR v R ε' hε'
  refine ⟨|ρG| + |ρM| + R, fun h hh m hm hρ => ⟨fun ω hω y => ?_, fun ω hω y => ?_⟩⟩
  · have hn : ρG + R ≤ ‖(WithLp.toLp 2 (WithLp.ofLp (lat L m)) : E)‖ := by
      rw [WithLp.toLp_ofLp]; linarith [le_abs_self ρG, abs_nonneg ρM]
    exact (hρG h hh _ ω hm hn (PerPattern.cellQ_dist_le hL hω) y).2
  · have hn : ρM + R ≤ ‖(WithLp.toLp 2 (WithLp.ofLp (lat L m)) : E)‖ := by
      rw [WithLp.toLp_ofLp]; linarith [le_abs_self ρM, abs_nonneg ρG]
    exact hρM h hh _ ω hm hn (PerPattern.cellQ_dist_le hL hω) y

end MLEJets.Bridge.P1ScoreFamily
