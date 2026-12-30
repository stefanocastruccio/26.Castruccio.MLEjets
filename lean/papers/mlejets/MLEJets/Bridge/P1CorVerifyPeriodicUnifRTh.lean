import MLEJets.Bridge.P1CorVerifyPeriodicBn
import MLEJets.Bridge.P1CorVerifyPeriodicRelEnv
import MLEJets.Bridge.P1CorVerifyPeriodicUnifDom

/-!
# `cor:verify`(b), periodic designs: the taper bound for `r_ϑf₀`, uniformly in `ϑ`

Paper: `supp/part1.tex`, l.494-497 (`tr𝓑_ϑ² = tr{(G₀⁻¹G_ϑ − I)²}` and the taper chain of `thm:gdperiodic` applied to
`g_ϑ = r_ϑf₀`, `r_ϑ = f_ϑ/f₀ − 1`). The dominating density is the envelope family `φ_ϑ = m̄_{ϑ−ϑ₀}f₀`,
`m̄_δ = Σ_a|δ_a|w_{γ_a}`, which is a `DensityRatio` with constants independent of `δ ≠ 0`
(`densityRatio_mbarD`, Peetre with the common exponent `Γ = Σ_aγ_a`). With `|r_ϑf₀| ≤ C_eφ_ϑ` (`rThR_f0_abs_le`,
from `rTh_env`) and the uniform slow variation `rTh_f0_osc_unif` ((B2) on `Θ'`), `taperCols_info_ge_rel_dom_loc`
gives the envelope-relative taper bound **uniformly in `ϑ ∈ Θ ∖ {ϑ₀}`** (`taperCols_info_ge_rel_rTh`).

* `mbarD`, `Γs`, `mbar_pos`, `mbar_le_sum`, `mbar_peetre`, **`densityRatio_mbarD`**;
* **`rThR_f0_abs_le`**, `rThR_f0_even`, `integrable_rThR_f0`, **`rThR_f0_slow_unif`**;
* **`quad_Gp_mbarD_le`** (`G'_h[m̄_δf₀](k) ≤ m̄_δ(k)G'_h[f₀](k)` on the Voronoi cell);
* **`taperCols_info_ge_rel_rTh`**, **`taperCols_info_ge_trI_rTh`**, **`taperCols_info_ge_integral_rTh`**.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.Bridge.P1ScoreFamily

open Real MeasureTheory Matrix GaussianLean GaussianLean.Taper GaussianLean.Poisson MLEJets.Periodic
  MLEJets.Periodic.PerPattern
open GaussianLean.Skeleton GaussianLean.Skeleton.LK GaussianLean.R1 MLEJets.Part1Lower

variable {d : ℕ} {q p : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] (P : P1ScoreFamily q N d)

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The envelope-family density `m̄_δf₀`. -/
def mbarD (δ : Fin q → ℝ) (v : Fin d → ℝ) : ℝ := P.mbar δ v * P.f0R v

/-- The common Peetre exponent `Γ = Σ_aγ_a ≥ γ_a`. -/
def Γs : ℝ := ∑ a, P.γ a

lemma Γs_nonneg : 0 ≤ P.Γs := Finset.sum_nonneg fun a _ => P.γ_nonneg a

lemma γ_le_Γs (a : Fin q) : P.γ a ≤ P.Γs :=
  Finset.single_le_sum (f := P.γ) (fun b _ => P.γ_nonneg b) (Finset.mem_univ a)

lemma mbar_pos {δ : Fin q → ℝ} (hδ : δ ≠ 0) (v : Fin d → ℝ) : 0 < P.mbar δ v := by
  obtain ⟨a, ha⟩ := Function.ne_iff.1 hδ
  unfold mbar
  refine Finset.sum_pos' (fun b _ => mul_nonneg (abs_nonneg _) (wN_nonneg _ _)) ⟨a, Finset.mem_univ _, ?_⟩
  exact mul_pos (abs_pos.2 ha) (by unfold wN; positivity)

lemma mbar_le_sum (δ : Fin q → ℝ) (v : Fin d → ℝ) : P.mbar δ v ≤ ∑ a, |δ a| :=
  Finset.sum_le_sum fun a _ => mul_le_of_le_one_right (abs_nonneg _) (wN_le_one (P.γ_nonneg a) _)

/-- **Peetre for `m̄_δ`** with the common exponent `Γ`. -/
lemma mbar_peetre (δ : Fin q → ℝ) (x y : E) :
    P.mbar δ (WithLp.ofLp x) ≤ 1 * (1 + ‖x - y‖) ^ P.Γs * P.mbar δ (WithLp.ofLp y) := by
  unfold mbar
  rw [one_mul, Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  simp only [WithLp.toLp_ofLp]
  have h1 := MLEJets.Bridge.wN_peetre (P.γ_nonneg a) x y
  have hb : 1 ≤ 1 + ‖x - y‖ := by linarith [norm_nonneg (x - y)]
  have h2 : (1 + ‖x - y‖) ^ P.γ a ≤ (1 + ‖x - y‖) ^ P.Γs := Real.rpow_le_rpow_of_exponent_le hb (P.γ_le_Γs a)
  have h3 : wN (P.γ a) ‖x‖ ≤ (1 + ‖x - y‖) ^ P.Γs * wN (P.γ a) ‖y‖ :=
    h1.trans (mul_le_mul_of_nonneg_right h2 (wN_nonneg _ _))
  have := abs_nonneg (δ a)
  calc |δ a| * wN (P.γ a) ‖x‖ ≤ |δ a| * ((1 + ‖x - y‖) ^ P.Γs * wN (P.γ a) ‖y‖) :=
        mul_le_mul_of_nonneg_left h3 this
    _ = _ := by ring

/-- **`m̄_δf₀` is a `DensityRatio`** with constants `(C₀/c₀, Γ + s)` independent of `δ ≠ 0`. -/
theorem densityRatio_mbarD {δ : Fin q → ℝ} (hδ : δ ≠ 0) :
    DensityRatio (fun x : E => P.mbarD δ (WithLp.ofLp x)) (1 * (P.C0 / P.c0)) (P.Γs + P.s) :=
  densityRatio_mul_weight P.densityRatio_f0R (W := fun x : E => P.mbar δ (WithLp.ofLp x))
    (fun _ => P.mbar_pos hδ _) ((P.continuous_mbar δ).measurable.comp (PiLp.continuous_ofLp 2 _).measurable)
    P.Γs_nonneg (fun ω η => P.mbar_peetre δ ω η)

/-- `|r_ϑf₀| ≤ C_em̄_{ϑ−ϑ₀}f₀` on `U` (`rTh_env`). -/
lemma rThR_f0_abs_le {θ : Fin q → ℝ} (hθ : θ ∈ P.U) (v : Fin d → ℝ) :
    |P.rThR θ v * P.f0R v| ≤ (Real.exp (P.Cℓ * (q * P.RU)) * P.Cℓ) * P.mbarD (θ - P.θ0) v := by
  have h := P.rTh_env θ hθ (WithLp.toLp 2 v)
  have e : ∑ a, |θ a - P.θ0 a| * wP (P.γ a) (WithLp.toLp 2 v : E) = P.mbar (θ - P.θ0) v := by
    unfold mbar
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [wP, wN, abs_norm, Pi.sub_apply]
  rw [e] at h
  rw [abs_mul, abs_of_pos (P.f0R_pos v), mbarD, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right h (P.f0R_pos v).le

lemma rThR_f0_even (θ : Fin q → ℝ) (v : Fin d → ℝ) :
    P.rThR θ (-v) * P.f0R (-v) = P.rThR θ v * P.f0R v := by
  have e : (WithLp.toLp 2 (-v) : E) = -WithLp.toLp 2 v := rfl
  simp only [rThR, rTh, e, P.even, P.f0R_even]

lemma integrable_rThR_f0 {θ : Fin q → ℝ} (hθ : θ ∈ P.U) : Integrable fun v => P.rThR θ v * P.f0R v := by
  obtain ⟨B, hB⟩ := P.fThR_le hθ
  have hm : Measurable (P.fThR θ) := by
    have hm : Measurable fun v : Fin d → ℝ => (WithLp.toLp 2 v : E) := (PiLp.continuous_toLp 2 _).measurable
    exact ((P.meas θ P.η0).comp hm).exp
  have h1 := P.integrable_R hm hB
  have h0 := P.integrable_R P.measurable_f0R P.f0R_le
  refine (h1.sub h0).congr (Filter.Eventually.of_forall fun v => ?_)
  simp only [Pi.sub_apply, P.fThR_sub_f0R]

/-- **Uniform slow variation of `r_ϑf₀` relative to `m̄_{ϑ−ϑ₀}f₀`** (`rTh_f0_osc_unif`, (B2) on `Θ'`). -/
theorem rThR_f0_slow_unif {Θ : Set (Fin q → ℝ)} (hΘU : Θ ⊆ P.U) (hθ0 : P.θ0 ∈ Θ)
    (Lω : (Fin q → ℝ) → E → (E →L[ℝ] ℝ)) {A : ℝ}
    (hLd : ∀ θ ∈ Θ, ∀ ω : E, ω ≠ 0 → HasFDerivAt (P.ℓ θ P.η0) (Lω θ ω) ω)
    (hLdiff : ∀ θ ∈ Θ, ∀ ω : E, ω ≠ 0 →
      ‖Lω θ ω - Lω P.θ0 ω‖ ≤ A * ∑ a, |θ a - P.θ0 a| * (wP (P.γ a) ω * wP 1 ω))
    (hslow : ∀ R η : ℝ, 0 < η → ∃ ρ : ℝ, ∀ ξ : E, ρ ≤ ‖ξ‖ → ∀ ζ, ‖ζ‖ ≤ R →
      P.f0R (WithLp.ofLp ξ) ≤ (1 + η) * P.f0R (WithLp.ofLp (ξ - ζ))) :
    ∀ R : ℝ, ∀ ε > 0, ∃ ρ : ℝ, ∀ θ ∈ Θ, ∀ k ζ : E, ρ ≤ ‖k‖ → ‖ζ‖ ≤ R →
      |P.rThR θ (WithLp.ofLp (ζ + k)) * P.f0R (WithLp.ofLp (ζ + k)) -
          P.rThR θ (WithLp.ofLp k) * P.f0R (WithLp.ofLp k)| ≤
        ε * P.mbarD (θ - P.θ0) (WithLp.ofLp k) := by
  intro R ε hε
  obtain ⟨ρ, hρ⟩ := P.rTh_f0_osc_unif hΘU hθ0 Lω hLd hLdiff hslow R ε hε
  refine ⟨ρ, fun θ hθ k ζ hk hζ => ?_⟩
  have h := hρ θ hθ k hk ζ hζ
  have e : ∑ a, |θ a - P.θ0 a| * wP (P.γ a) k = P.mbar (θ - P.θ0) (WithLp.ofLp k) := by
    unfold mbar
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [wP, wN, abs_norm, Pi.sub_apply, WithLp.toLp_ofLp]
  rw [e, add_comm k ζ] at h
  simpa only [rThR, mbarD, WithLp.toLp_ofLp, mul_assoc] using h

/-- **`G'_h[m̄_δf₀](k) ≤ m̄_δ(k)G'_h[f₀](k)`** on the Voronoi cell. -/
theorem quad_Gp_mbarD_le (Pat : PerPattern d p) {h : ℝ} (hh : 0 < h) (δ : Fin q → ℝ) {k : Fin d → ℝ}
    (hk : k ∈ Pat.cell h) (y : Fin p → ℂ) :
    (star y ⬝ᵥ (Pat.Gp h (P.mbarD δ) k *ᵥ y)).re ≤
      P.mbar δ k * (star y ⬝ᵥ (Pat.Gp h P.f0R k *ᵥ y)).re := by
  have hbd : ∀ ξ, |P.mbarD δ ξ| ≤ ((∑ a, |δ a|) * P.C0) * (1 + ‖ξ‖) ^ (-P.s) := fun ξ => by
    rw [mbarD, abs_mul, abs_of_nonneg (P.mbar_nonneg δ ξ), mul_assoc]
    exact mul_le_mul (P.mbar_le_sum δ ξ) (P.f0R_le ξ) (abs_nonneg _)
      (Finset.sum_nonneg fun a _ => abs_nonneg _)
  have hsE : Summable fun l => P.mbarD δ (Pat.als h k l) := Pat.summable_als hh P.s_gt hbd k
  have hsF := Pat.summable_als hh P.s_gt P.f0R_le k
  rw [Pat.quad_Gp hh.ne' hsE, Pat.quad_Gp hh.ne' hsF, Complex.ofReal_re, Complex.ofReal_re, ← tsum_mul_left]
  have hs1 : Summable fun l => P.mbarD δ (Pat.als h k l) * Complex.normSq (Pat.uq l y) := by
    simpa only [Pat.zq_Dph hh.ne'] using Pat.summable_quad hsE (Pat.Dph h k *ᵥ y)
  have hs2 : Summable fun l => P.f0R (Pat.als h k l) * Complex.normSq (Pat.uq l y) := by
    simpa only [Pat.zq_Dph hh.ne'] using Pat.summable_quad hsF (Pat.Dph h k *ᵥ y)
  refine Summable.tsum_le_tsum (fun l => ?_) hs1 (hs2.mul_left _)
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (Complex.normSq_nonneg _)
  unfold mbarD
  refine mul_le_mul_of_nonneg_right ?_ (P.f0R_pos _).le
  unfold mbar
  refine Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  exact wN_anti (P.γ_nonneg a) (norm_nonneg _) (Pat.norm_als_ge hk l)

/-- **The envelope-relative taper bound for `g_ϑ = r_ϑf₀`, uniformly in `ϑ ∈ Θ ∖ {ϑ₀}`** (fixed `h`): the constants
`C` and `ρ` do not depend on `ϑ`; the dominating density is `m̄_{ϑ−ϑ₀}f₀` and the block weights are
`w_m = m̄_{ϑ−ϑ₀}(k_m)`. -/
theorem taperCols_info_ge_rel_rTh (Pat : PerPattern d p) {Θ : Set (Fin q → ℝ)} (hΘU : Θ ⊆ P.U) (hθ0 : P.θ0 ∈ Θ)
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
    (hFc : Continuous (angFT (cplx χ))) (hFr : GaussianLean.Taper.RapidDecay (angFT (cplx χ))) (M' : ℝ) (hM' : 0 ≤ M') :
    ∃ C, 0 ≤ C ∧ ∀ η > 0, ∃ ρ : ℝ, ∀ θ ∈ Θ, θ ≠ P.θ0 → ∀ {h : ℝ}, 0 < h → h ≤ 1 →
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
      (∀ m ∈ K, Bm m = (S m)ᴴ * Pat.Gp h (fun v => P.rThR θ v * P.f0R v) (WithLp.ofLp (lat L m)) * S m) →
      0 < ∑ m ∈ K, (Bm m * Bm m).trace.re →
      0 < Pat.sharpGS h r N Cχ L B (∫ x, χ x ^ 2) η (∫ ω, |P.f0R ω|) K.card c t →
      0 < Pat.sharpG1 h r N Cχ (∫ x, χ x ^ 2) η (∫ ω, |P.f0R ω|) c t →
      ∀ {ε : ℝ}, ε ≤ 1 →
      p / c * Pat.qKapS h r N Cχ t * (∫ ω, |P.rThR θ ω * P.f0R ω|) *
            √(p * K.card * ∑ m ∈ K, (Bm m * Bm m).trace.re) +
          (h ^ d * |Pat.B.det|)⁻¹ ^ 2 * (C * (1 + t) ^ (-M') + η) *
            √(p * (∑ m ∈ K, P.mbar (θ - P.θ0) (WithLp.ofLp (lat L m)) ^ 2) *
              ∑ m ∈ K, (Bm m * Bm m).trace.re) ≤
        ε * ((h ^ d * |Pat.B.det|)⁻¹ ^ 2 * (∫ ζ, ‖angFT (cplx χ) ζ‖ ^ 2) * ∑ m ∈ K, (Bm m * Bm m).trace.re) →
      (1 - ε) ^ 2 * ((h ^ d * |Pat.B.det|)⁻¹ ^ 2 * (∫ ζ, ‖angFT (cplx χ) ζ‖ ^ 2)) ^ 2 *
          (∑ m ∈ K, (Bm m * Bm m).trace.re) /
        (Pat.sharpGS h r N Cχ L B (∫ x, χ x ^ 2) η (∫ ω, |P.f0R ω|) K.card c t *
          Pat.sharpG1 h r N Cχ (∫ x, χ x ^ 2) η (∫ ω, |P.f0R ω|) c t) ≤
      ((GaussianLean.specCov volume (fun j => (WithLp.toLp 2 (Pat.tpt h (rr j) (lam j)) : E))
          (fun ω => P.f0R (WithLp.ofLp ω)))⁻¹ *
        GaussianLean.specCov volume (fun j => (WithLp.toLp 2 (Pat.tpt h (rr j) (lam j)) : E))
          (fun ω => P.rThR θ (WithLp.ofLp ω) * P.f0R (WithLp.ofLp ω)) *
        (GaussianLean.specCov volume (fun j => (WithLp.toLp 2 (Pat.tpt h (rr j) (lam j)) : E))
          (fun ω => P.f0R (WithLp.ofLp ω)))⁻¹ *
        GaussianLean.specCov volume (fun j => (WithLp.toLp 2 (Pat.tpt h (rr j) (lam j)) : E))
          (fun ω => P.rThR θ (WithLp.ofLp ω) * P.f0R (WithLp.ofLp ω))).trace := by
  have hfi : Integrable P.f0R := P.integrable_R P.measurable_f0R P.f0R_le
  have hCe : 0 ≤ Real.exp (P.Cℓ * (q * P.RU)) * P.Cℓ := mul_nonneg (Real.exp_pos _).le P.Cℓ_nonneg
  obtain ⟨C, hC0, H⟩ := Pat.taperCols_info_ge_rel_dom_loc P.densityRatio_f0R (P.slowVar_f0R hslow)
    P.measurable_f0R hfi P.f0R_even (1 * (P.C0 / P.c0)) (P.Γs + P.s) hCe hχ hne a hL hsupp hB hr hrN hc hN hg hCχ
    hF hFc hFr M' hM'
  refine ⟨C, hC0, fun η hη => ?_⟩
  obtain ⟨ρ₁, R0, δ, hδ, hρ0⟩ := H η hη
  obtain ⟨ρ₂, hρ₂⟩ := P.rThR_f0_slow_unif hΘU hθ0 Lω hLd hLdiff hslow R0 δ hδ
  refine ⟨max ρ₁ ρ₂, fun θ hθ hne0 {h} hh hh1 {n} rr lam hcov hinj K hKc {t} ht hK hKρ {c} hc0 S hS hSc {M} e hPD
    Bm hBm hBmK hT hG0 hG1 {ε} hε hrel => ?_⟩
  have hθU := hΘU hθ
  have hδ0 : θ - P.θ0 ≠ 0 := sub_ne_zero.2 hne0
  have hs : ∀ ω, Summable fun q => P.f0R (Pat.als h ω q) := fun ω => Pat.summable_als hh P.s_gt P.f0R_le ω
  have hsa : ∀ ω, Summable fun q => |P.f0R (Pat.als h ω q)| := fun ω =>
    Pat.summable_als hh P.s_gt (g := fun ξ => |P.f0R ξ|) (fun ξ => by rw [abs_abs]; exact P.f0R_le ξ) ω
  have hbd : ∀ ξ, |P.mbarD (θ - P.θ0) ξ| ≤ ((∑ a, |(θ - P.θ0) a|) * P.C0) * (1 + ‖ξ‖) ^ (-P.s) := fun ξ => by
    rw [mbarD, abs_mul, abs_of_nonneg (P.mbar_nonneg _ ξ), mul_assoc]
    exact mul_le_mul (P.mbar_le_sum _ ξ) (P.f0R_le ξ) (abs_nonneg _)
      (Finset.sum_nonneg fun a _ => abs_nonneg _)
  have hsφ : ∀ ω, Summable fun q => P.mbarD (θ - P.θ0) (Pat.als h ω q) := fun ω =>
    Pat.summable_als hh P.s_gt hbd ω
  have hw : ∀ m ∈ K, ∀ y : Fin p → ℂ,
      (star y ⬝ᵥ (Pat.Gp h (P.mbarD (θ - P.θ0)) (WithLp.ofLp (lat L m)) *ᵥ y)).re ≤
        P.mbar (θ - P.θ0) (WithLp.ofLp (lat L m)) *
          (star y ⬝ᵥ (Pat.Gp h P.f0R (WithLp.ofLp (lat L m)) *ᵥ y)).re := fun m hm y =>
    P.quad_Gp_mbarD_le Pat hh (θ - P.θ0) (hKc m hm) y
  have hloc : ∀ m ∈ K, ∀ q, ∀ ζ : E, ‖ζ‖ ≤ R0 →
      |P.rThR θ (WithLp.ofLp (ζ + WithLp.toLp 2 (Pat.als h (WithLp.ofLp (lat L m)) q))) *
          P.f0R (WithLp.ofLp (ζ + WithLp.toLp 2 (Pat.als h (WithLp.ofLp (lat L m)) q))) -
        P.rThR θ (Pat.als h (WithLp.ofLp (lat L m)) q) * P.f0R (Pat.als h (WithLp.ofLp (lat L m)) q)| ≤
        δ * P.mbarD (θ - P.θ0) (Pat.als h (WithLp.ofLp (lat L m)) q) := by
    intro m hm q ζ hζ
    have hk : ρ₂ ≤ ‖(WithLp.toLp 2 (Pat.als h (WithLp.ofLp (lat L m)) q) : E)‖ := by
      have := (le_max_right _ _).trans (hKρ q m hm)
      simpa only [PerPattern.als, WithLp.toLp_add, WithLp.toLp_ofLp] using this
    exact hρ₂ θ hθ _ ζ hk hζ
  exact hρ0 (P.densityRatio_mbarD hδ0) (P.measurable_rThR_f0R θ) (P.rThR_f0_abs_le hθU)
    (P.integrable_rThR_f0 hθU) (P.rThR_f0_even θ) hh hh1 hs hsa hsφ rr lam hcov hinj K ht hK
    (fun q m hm => (le_max_left _ _).trans (hKρ q m hm)) hloc hc0 S hS hSc e hPD
    (fun m => P.mbar (θ - P.θ0) (WithLp.ofLp (lat L m))) hw Bm hBm hBmK hT hG0 hG1 hε hrel

/-- **The envelope-relative taper bound with the lattice sum of the `Ĩ^per` integrand** (`taperCols_info_ge_rel_rTh`, uniformly in `ϑ`;
with the whitened blocks, `Re tr𝔅_m² = trI_h(f₀,∂_{b₀}f₀,∂_{b₀}f₀)(k_m)`). -/
theorem taperCols_info_ge_trI_rTh (Pat : PerPattern d p) {Θ : Set (Fin q → ℝ)} (hΘU : Θ ⊆ P.U) (hθ0 : P.θ0 ∈ Θ)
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
    (hFc : Continuous (angFT (cplx χ))) (hFr : GaussianLean.Taper.RapidDecay (angFT (cplx χ))) (M' : ℝ) (hM' : 0 ≤ M') :
    ∃ C, 0 ≤ C ∧ ∀ η > 0, ∃ ρ : ℝ, ∀ θ ∈ Θ, θ ≠ P.θ0 → ∀ {h : ℝ}, 0 < h → h ≤ 1 →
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
      0 < ∑ m ∈ K, Pat.trI h P.f0R ((fun v => P.rThR θ v * P.f0R v)) ((fun v => P.rThR θ v * P.f0R v)) (WithLp.ofLp (lat L m)) →
      0 < Pat.sharpGS h r N Cχ L B (∫ x, χ x ^ 2) η (∫ ω, |P.f0R ω|) K.card c t →
      0 < Pat.sharpG1 h r N Cχ (∫ x, χ x ^ 2) η (∫ ω, |P.f0R ω|) c t →
      ∀ {ε : ℝ}, ε ≤ 1 →
      p / c * Pat.qKapS h r N Cχ t * (∫ ω, |P.rThR θ ω * P.f0R ω|) * √(p * K.card * ∑ m ∈ K, Pat.trI h P.f0R ((fun v => P.rThR θ v * P.f0R v)) ((fun v => P.rThR θ v * P.f0R v)) (WithLp.ofLp (lat L m))) +
          (h ^ d * |Pat.B.det|)⁻¹ ^ 2 * (C * (1 + t) ^ (-M') + η) *
            √(p * (∑ m ∈ K, P.mbar (θ - P.θ0) (WithLp.ofLp (lat L m)) ^ 2) * ∑ m ∈ K, Pat.trI h P.f0R ((fun v => P.rThR θ v * P.f0R v)) ((fun v => P.rThR θ v * P.f0R v)) (WithLp.ofLp (lat L m))) ≤
        ε * ((h ^ d * |Pat.B.det|)⁻¹ ^ 2 * (∫ ζ, ‖angFT (cplx χ) ζ‖ ^ 2) * ∑ m ∈ K, Pat.trI h P.f0R ((fun v => P.rThR θ v * P.f0R v)) ((fun v => P.rThR θ v * P.f0R v)) (WithLp.ofLp (lat L m))) →
      (1 - ε) ^ 2 * ((h ^ d * |Pat.B.det|)⁻¹ ^ 2 * (∫ ζ, ‖angFT (cplx χ) ζ‖ ^ 2)) ^ 2 *
          (∑ m ∈ K, Pat.trI h P.f0R ((fun v => P.rThR θ v * P.f0R v)) ((fun v => P.rThR θ v * P.f0R v)) (WithLp.ofLp (lat L m))) /
        (Pat.sharpGS h r N Cχ L B (∫ x, χ x ^ 2) η (∫ ω, |P.f0R ω|) K.card c t *
          Pat.sharpG1 h r N Cχ (∫ x, χ x ^ 2) η (∫ ω, |P.f0R ω|) c t) ≤
      ((GaussianLean.specCov volume (fun j => (WithLp.toLp 2 (Pat.tpt h (rr j) (lam j)) : E))
          (fun ω => P.f0R (WithLp.ofLp ω)))⁻¹ *
        GaussianLean.specCov volume (fun j => (WithLp.toLp 2 (Pat.tpt h (rr j) (lam j)) : E))
          (fun ω => P.rThR θ (WithLp.ofLp ω) * P.f0R (WithLp.ofLp ω)) *
        (GaussianLean.specCov volume (fun j => (WithLp.toLp 2 (Pat.tpt h (rr j) (lam j)) : E))
          (fun ω => P.f0R (WithLp.ofLp ω)))⁻¹ *
        GaussianLean.specCov volume (fun j => (WithLp.toLp 2 (Pat.tpt h (rr j) (lam j)) : E))
          (fun ω => P.rThR θ (WithLp.ofLp ω) * P.f0R (WithLp.ofLp ω))).trace := by
  obtain ⟨C, hC0, H⟩ := P.taperCols_info_ge_rel_rTh Pat hΘU hθ0 Lω hLd hLdiff hslow hχ hne a hL hsupp hB hr hrN hc hN hg hCχ hF
    hFc hFr M' hM'
  refine ⟨C, hC0, fun η hη => ?_⟩
  obtain ⟨ρ, hρ⟩ := H η hη
  refine ⟨ρ, fun θ hθ hne0 {h} hh hh1 {n} rr lam hcov hinj K hKc {t} ht hK hKρ {c} hc0 S hS hSc {M} e hPD
    hT hG0 hG1 {ε} hε hrel => ?_⟩
  have hsum : ∑ m ∈ K, (Pat.wBlk h ((fun v => P.rThR θ v * P.f0R v)) L S m * Pat.wBlk h ((fun v => P.rThR θ v * P.f0R v)) L S m).trace.re =
      ∑ m ∈ K, Pat.trI h P.f0R ((fun v => P.rThR θ v * P.f0R v)) ((fun v => P.rThR θ v * P.f0R v)) (WithLp.ofLp (lat L m)) :=
    Finset.sum_congr rfl fun m hm => Pat.trace_wBlk_sq_eq_trI h P.f0R ((fun v => P.rThR θ v * P.f0R v)) L S m (hS m hm)
  have hT' : 0 < ∑ m ∈ K, (Pat.wBlk h ((fun v => P.rThR θ v * P.f0R v)) L S m * Pat.wBlk h ((fun v => P.rThR θ v * P.f0R v)) L S m).trace.re := by
    rw [hsum]; exact hT
  have H1 := hρ θ hθ hne0 hh hh1 rr lam hcov hinj K hKc ht hK hKρ hc0 S hS hSc e hPD (Pat.wBlk h ((fun v => P.rThR θ v * P.f0R v)) L S)
    (Pat.wBlk_isHermitian h ((fun v => P.rThR θ v * P.f0R v)) L S) (fun m _ => rfl) hT' hG0 hG1 hε (by rw [hsum]; exact hrel)
  rw [hsum] at H1
  exact H1

/-- **The envelope-relative taper bound in integral form** (`taperCols_info_ge_trI_rTh` + `integral_trI_cells_le_var`), uniformly in `ϑ ∈ Θ ∖ {ϑ₀}`:
the lattice sum is replaced by the cell integral of the `Ĩ^per` integrand, with per-cell oscillation constants `ε'_m`
(`cell_slow_hyps_rel`: `ε'_m = ε'm̄(k_m)`). -/
theorem taperCols_info_ge_integral_rTh (Pat : PerPattern d p) {Θ : Set (Fin q → ℝ)} (hΘU : Θ ⊆ P.U) (hθ0 : P.θ0 ∈ Θ)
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
    (hFc : Continuous (angFT (cplx χ))) (hFr : GaussianLean.Taper.RapidDecay (angFT (cplx χ))) (M' : ℝ) (hM' : 0 ≤ M') :
    ∃ C, 0 ≤ C ∧ ∀ η > 0, ∃ ρ : ℝ, ∀ θ ∈ Θ, θ ≠ P.θ0 → ∀ {h : ℝ}, 0 < h → h ≤ 1 →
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
      0 < ∑ m ∈ K, Pat.trI h P.f0R ((fun v => P.rThR θ v * P.f0R v)) ((fun v => P.rThR θ v * P.f0R v)) (WithLp.ofLp (lat L m)) →
      0 < Pat.sharpGS h r N Cχ L B (∫ x, χ x ^ 2) η (∫ ω, |P.f0R ω|) K.card c t →
      0 < Pat.sharpG1 h r N Cχ (∫ x, χ x ^ 2) η (∫ ω, |P.f0R ω|) c t →
      ∀ {ε : ℝ}, ε ≤ 1 →
      p / c * Pat.qKapS h r N Cχ t * (∫ ω, |P.rThR θ ω * P.f0R ω|) * √(p * K.card * ∑ m ∈ K, Pat.trI h P.f0R ((fun v => P.rThR θ v * P.f0R v)) ((fun v => P.rThR θ v * P.f0R v)) (WithLp.ofLp (lat L m))) +
          (h ^ d * |Pat.B.det|)⁻¹ ^ 2 * (C * (1 + t) ^ (-M') + η) *
            √(p * (∑ m ∈ K, P.mbar (θ - P.θ0) (WithLp.ofLp (lat L m)) ^ 2) * ∑ m ∈ K, Pat.trI h P.f0R ((fun v => P.rThR θ v * P.f0R v)) ((fun v => P.rThR θ v * P.f0R v)) (WithLp.ofLp (lat L m))) ≤
        ε * ((h ^ d * |Pat.B.det|)⁻¹ ^ 2 * (∫ ζ, ‖angFT (cplx χ) ζ‖ ^ 2) * ∑ m ∈ K, Pat.trI h P.f0R ((fun v => P.rThR θ v * P.f0R v)) ((fun v => P.rThR θ v * P.f0R v)) (WithLp.ofLp (lat L m))) →
      ∀ (Q : (Fin d → ℤ) → Set (Fin d → ℝ)), (∀ m ∈ K, MeasurableSet (Q m)) → Set.PairwiseDisjoint (↑K) Q →
      ∀ {ν : ℝ}, 0 < ν → (∀ m ∈ K, volume.real (Q m) = ν) → (∀ m ∈ K, volume (Q m) < ⊤) →
      (∀ m ∈ K, IntegrableOn (Pat.trI h P.f0R ((fun v => P.rThR θ v * P.f0R v)) ((fun v => P.rThR θ v * P.f0R v))) (Q m)) →
      ∀ {η' δ : ℝ} (ε' : (Fin d → ℤ) → ℝ), 0 ≤ η' → (∀ m ∈ K, 0 ≤ ε' m) → 0 < δ →
      (∀ m ∈ K, ∀ ω ∈ Q m, ∀ y : Fin p → ℂ, (star y ⬝ᵥ (Pat.Gp h P.f0R (WithLp.ofLp (lat L m)) *ᵥ y)).re ≤
        (1 + η') * (star y ⬝ᵥ (Pat.Gp h P.f0R ω *ᵥ y)).re) →
      (∀ m ∈ K, ∀ ω ∈ Q m, ∀ y : Fin p → ℂ,
        |(star y ⬝ᵥ (Pat.Gp h ((fun v => P.rThR θ v * P.f0R v)) ω *ᵥ y)).re -
            (star y ⬝ᵥ (Pat.Gp h ((fun v => P.rThR θ v * P.f0R v)) (WithLp.ofLp (lat L m)) *ᵥ y)).re| ≤
          ε' m * (star y ⬝ᵥ (Pat.Gp h P.f0R (WithLp.ofLp (lat L m)) *ᵥ y)).re) →
      (1 - ε) ^ 2 * ((h ^ d * |Pat.B.det|)⁻¹ ^ 2 * (∫ ζ, ‖angFT (cplx χ) ζ‖ ^ 2)) ^ 2 /
          (Pat.sharpGS h r N Cχ L B (∫ x, χ x ^ 2) η (∫ ω, |P.f0R ω|) K.card c t *
            Pat.sharpG1 h r N Cχ (∫ x, χ x ^ 2) η (∫ ω, |P.f0R ω|) c t) *
        (((∫ ω in ⋃ m ∈ K, Q m, Pat.trI h P.f0R ((fun v => P.rThR θ v * P.f0R v)) ((fun v => P.rThR θ v * P.f0R v)) ω) / (ν * (1 + η') ^ 2) -
          (1 + δ⁻¹) * p * ∑ m ∈ K, ε' m ^ 2) / (1 + δ)) ≤
      ((GaussianLean.specCov volume (fun j => (WithLp.toLp 2 (Pat.tpt h (rr j) (lam j)) : E))
          (fun ω => P.f0R (WithLp.ofLp ω)))⁻¹ *
        GaussianLean.specCov volume (fun j => (WithLp.toLp 2 (Pat.tpt h (rr j) (lam j)) : E))
          (fun ω => P.rThR θ (WithLp.ofLp ω) * P.f0R (WithLp.ofLp ω)) *
        (GaussianLean.specCov volume (fun j => (WithLp.toLp 2 (Pat.tpt h (rr j) (lam j)) : E))
          (fun ω => P.f0R (WithLp.ofLp ω)))⁻¹ *
        GaussianLean.specCov volume (fun j => (WithLp.toLp 2 (Pat.tpt h (rr j) (lam j)) : E))
          (fun ω => P.rThR θ (WithLp.ofLp ω) * P.f0R (WithLp.ofLp ω))).trace := by
  obtain ⟨C, hC0, H⟩ := P.taperCols_info_ge_trI_rTh Pat hΘU hθ0 Lω hLd hLdiff hslow hχ hne a hL hsupp hB hr hrN hc hN hg hCχ hF
    hFc hFr M' hM'
  refine ⟨C, hC0, fun η hη => ?_⟩
  obtain ⟨ρ, hρ⟩ := H η hη
  refine ⟨ρ, fun θ hθ hne0 {h} hh hh1 {n} rr lam hcov hinj K hKc {t} ht hK hKρ {c} hc0 S hS hSc {M} e hPD
    hT hG0 hG1 {ε} hε hrel Q hQm hQd {ν} hν0 hν hQf hQi {η' δ} ε' hη' hε' hδ hGs hMs => ?_⟩
  have H1 := hρ θ hθ hne0 hh hh1 rr lam hcov hinj K hKc ht hK hKρ hc0 S hS hSc e hPD hT hG0 hG1 hε hrel
  have H2 := Pat.integral_trI_cells_le_var h P.f0R ((fun v => P.rThR θ v * P.f0R v)) K Q hQm hQd hν hQf hQi
    (fun m => WithLp.ofLp (lat L m)) S hS ε' hη' hε' hδ hGs hMs
  set T := ∑ m ∈ K, Pat.trI h P.f0R ((fun v => P.rThR θ v * P.f0R v)) ((fun v => P.rThR θ v * P.f0R v)) (WithLp.ofLp (lat L m))
  set I := ∫ ω in ⋃ m ∈ K, Q m, Pat.trI h P.f0R ((fun v => P.rThR θ v * P.f0R v)) ((fun v => P.rThR θ v * P.f0R v)) ω
  set A := (h ^ d * |Pat.B.det|)⁻¹ ^ 2 * (∫ ζ, ‖angFT (cplx χ) ζ‖ ^ 2)
  set GG := Pat.sharpGS h r N Cχ L B (∫ x, χ x ^ 2) η (∫ ω, |P.f0R ω|) K.card c t *
    Pat.sharpG1 h r N Cχ (∫ x, χ x ^ 2) η (∫ ω, |P.f0R ω|) c t
  have hGG : 0 < GG := mul_pos hG0 hG1
  set E2 := ∑ m ∈ K, ε' m ^ 2
  have hsum : ∑ m ∈ K, (1 + η') ^ 2 * ((1 + δ) * Pat.trI h P.f0R ((fun v => P.rThR θ v * P.f0R v)) ((fun v => P.rThR θ v * P.f0R v)) (WithLp.ofLp (lat L m)) +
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
