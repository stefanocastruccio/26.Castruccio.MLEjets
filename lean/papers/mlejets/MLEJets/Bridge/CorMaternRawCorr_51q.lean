import MLEJets.Bridge.CorMaternRate_51q
import MLEJets.Bridge.P3MaternNuisD3
import MLEJets.Bridge.GridCentNearSymb

/-!
# `cor:matern`(a), `ν` unknown: the raw estimates of `log φ` and `ν` are almost perfectly correlated

Paper: `sections/part1.tex` l.73 ("With `ν` unknown, the estimates of `log φ` and `ν` are almost perfectly correlated,
so we use a reparametrisation of `log φ` that removes this collinearity"). The efficient asymptotic covariance of the
centred coordinates `(τᶜ, β)` is `Σᶜ = Δ_hΓ⁻¹Δ_h`; the raw coordinate is `τ = τᶜ + 2β log(1/h)` (`cent`), so the raw
covariance has `Var τ = Σᶜ_ττ + 4LΣᶜ_τβ + 4L²Σᶜ_ββ`, `Cov(τ, β) = Σᶜ_τβ + 2LΣᶜ_ββ`, `L = log(1/h)`.

* **`raw_corr_tendsto`** (general): if `L → ∞`, `Δ_τ/Δ_β` converges and `G` is positive definite, the correlation of
  the raw coordinates tends to `1`.
* **`matern_d3_raw_corr`**: the Matérn instance (`1 ≤ d`, any range `a > 0`, `G = gram2⁻¹`): the efficient raw
  correlation of `(log(C_νφ), β)` tends to `1` (the ratio `Δ_τ/Δ_β` converges by `J̃_ττh^d → c₀`, `J̃_ββh^d → c₂ > 0`,
  `Jh_bb_rate_d1`).

No `sorry`, no `axiom`.
-/

noncomputable section
set_option autoImplicit false

namespace MLEJets.Bridge

open Real Filter Topology MeasureTheory Matrix

/-- The correlation of the raw coordinates `(τᶜ + 2Lβ, β)` under the covariance `diag(Δ)G diag(Δ)`. -/
def rawCorr (G : Matrix (Fin 2) (Fin 2) ℝ) (L Δt Δb : ℝ) : ℝ :=
  (Δt * Δb * G 0 1 + 2 * L * (Δb ^ 2 * G 1 1)) /
    Real.sqrt ((Δt ^ 2 * G 0 0 + 4 * L * (Δt * Δb * G 0 1) + 4 * L ^ 2 * (Δb ^ 2 * G 1 1)) * (Δb ^ 2 * G 1 1))

theorem raw_corr_tendsto {G : Matrix (Fin 2) (Fin 2) ℝ} (hG : G.PosDef) {L Δt Δb : ℕ → ℝ}
    (hL : Tendsto L atTop atTop) (hΔb : ∀ n, 0 < Δb n) {ρ : ℝ} (hr : Tendsto (fun n => Δt n / Δb n) atTop (𝓝 ρ)) :
    Tendsto (fun n => rawCorr G (L n) (Δt n) (Δb n)) atTop (𝓝 1) := by
  have hG11 : 0 < G 1 1 := hG.diag_pos
  set g : ℝ → ℝ := fun x => (G 0 1 * x + 2 * G 1 1) /
    Real.sqrt ((G 0 0 * x ^ 2 + 4 * G 0 1 * x + 4 * G 1 1) * G 1 1) with hg
  have hx : Tendsto (fun n => Δt n / Δb n / L n) atTop (𝓝 0) := hr.div_atTop hL
  have hg0 : g 0 = 1 := by
    simp only [hg]
    have : (G 0 0 * 0 ^ 2 + 4 * G 0 1 * 0 + 4 * G 1 1) * G 1 1 = (2 * G 1 1) ^ 2 := by ring
    rw [this, Real.sqrt_sq (by positivity)]
    simp [hG11.ne']
  have hgc : ContinuousAt g 0 := by
    have hden : Real.sqrt ((G 0 0 * (0 : ℝ) ^ 2 + 4 * G 0 1 * 0 + 4 * G 1 1) * G 1 1) ≠ 0 := by
      have : (G 0 0 * (0 : ℝ) ^ 2 + 4 * G 0 1 * 0 + 4 * G 1 1) * G 1 1 = (2 * G 1 1) ^ 2 := by ring
      rw [this, Real.sqrt_sq (by positivity)]; positivity
    exact ((continuous_const.mul continuous_id).add continuous_const).continuousAt.div
      (Real.continuous_sqrt.comp ((((continuous_const.mul (continuous_id.pow 2)).add
        (continuous_const.mul continuous_id)).add continuous_const).mul continuous_const)).continuousAt hden
  have hlim : Tendsto (fun n => g (Δt n / Δb n / L n)) atTop (𝓝 1) := by
    rw [← hg0]; exact hgc.tendsto.comp hx
  refine hlim.congr' ?_
  filter_upwards [hL.eventually_gt_atTop 0] with n hLn
  have hb := hΔb n
  set x := Δt n / Δb n / L n with hxdef
  have hA : 0 < Δb n ^ 2 * L n := by positivity
  have ht : Δt n = x * Δb n * L n := by
    simp only [hxdef]; field_simp
  simp only [rawCorr, hg]
  rw [ht]
  have hnum : x * Δb n * L n * Δb n * G 0 1 + 2 * L n * (Δb n ^ 2 * G 1 1) =
      (Δb n ^ 2 * L n) * (G 0 1 * x + 2 * G 1 1) := by ring
  have hin : ((x * Δb n * L n) ^ 2 * G 0 0 + 4 * L n * (x * Δb n * L n * Δb n * G 0 1) +
      4 * L n ^ 2 * (Δb n ^ 2 * G 1 1)) * (Δb n ^ 2 * G 1 1) =
      (Δb n ^ 2 * L n) ^ 2 * ((G 0 0 * x ^ 2 + 4 * G 0 1 * x + 4 * G 1 1) * G 1 1) := by ring
  rw [hnum, hin, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hA.le, mul_div_mul_left _ _ hA.ne']

end MLEJets.Bridge

namespace MLEJets.Bridge.MaternNuisD3

open Real MeasureTheory Filter Topology Matrix GaussianLean MLEJets.Partials19b MLEJets.Bridge
open GaussianLean.Skeleton GaussianLean.TaperGrid GaussianLean.Poisson

variable {d : ℕ}

local notation "EE" => EuclideanSpace ℝ (Fin d)

lemma Jh00_mul_pow {Dv a₀ β₀ h : ℝ} (hd : 0 < d) (hβ : (d : ℝ) < 2 * β₀) (ha : 0 ≤ a₀) (hh : 0 < h) :
    Jh d Dv a₀ β₀ h 0 0 * h ^ d = Dv / (2 * (2 * π) ^ d) * (2 * π) ^ d := by
  rw [Jh_eq hd hβ ha hh]
  have hs : scl h 0 = 1 := rfl
  have hg : (fun w : Fin d → ℝ => gSymb a₀ β₀ h w 0 * gSymb a₀ β₀ h w 0) = fun _ => (1 : ℝ) := by
    funext w; simp [gSymb]
  rw [hs, hg, integral_one_cell]
  have : h ^ d ≠ 0 := pow_ne_zero _ hh.ne'
  field_simp

/-- **`cor:matern`(a), `ν` unknown: the raw estimates of `log(C_νφ)` and `β` are almost perfectly correlated**: with
the efficient covariance `Δ_hΓ⁻¹Δ_h` of the centred coordinates (`Γ = gram2 d β₀`, `Δ_h = diag(Ĩ_h)^{-1/2}`), the
correlation of the raw coordinates `(τᶜ + 2β log(1/h), β)` tends to `1`. -/
theorem matern_d3_raw_corr (hd : 1 ≤ d) {e : P3Vec 1} (ha : 0 < e.ofLp 0) {τ₀ β₀ : ℝ} (hβ : (d : ℝ) < 2 * β₀)
    {Dd : Set EE} (hDd0 : 0 < (volume (closure Dd)).toReal) {h : ℕ → ℝ} (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (htend : Tendsto h atTop (𝓝 0)) :
    Tendsto (fun n => rawCorr (gram2 d β₀)⁻¹ (Real.log (1 / h n))
      (centDelta Dd (nL (d := d) e) (nX0 τ₀ β₀) h n 0) (centDelta Dd (nL (d := d) e) (nX0 τ₀ β₀) h n 1))
      atTop (𝓝 1) := by
  have hd0 : 0 < d := by omega
  set V := (volume (closure Dd)).toReal
  have hG : ((gram2 d β₀)⁻¹).PosDef := (gram2_posDef hd hβ).inv
  have hL := tendsto_log_inv_atTop hh htend
  have hJ : ∀ n (a : Fin 2), V / (2 * π) ^ d / 2 * ∫ ω in gridCube (d := d) (h n) 0,
      centSym (nL (d := d) e) (nX0 τ₀ β₀) (h n) a ω * centSym (nL (d := d) e) (nX0 τ₀ β₀) (h n) a ω =
      Jh d V (e.ofLp 0) β₀ (h n) (emb a) (emb a) := fun n a => by
    have := p3JmatS_nL (τ₀ := τ₀) ha hβ hh V n a a
    simpa [p3JmatS, Matrix.of_apply] using this
  have hΔ : ∀ n (a : Fin 2), centDelta Dd (nL (d := d) e) (nX0 τ₀ β₀) h n a =
      (Jh d V (e.ofLp 0) β₀ (h n) (emb a) (emb a)) ^ (-(1 : ℝ) / 2) := fun n a => by
    unfold centDelta; rw [hJ n a]
  have hJpos : ∀ n (a : Fin 2), 0 < Jh d V (e.ofLp 0) β₀ (h n) (emb a) (emb a) := fun n a => by
    rw [← hJ n a]
    have := integral_centSym_sq_pos_nL hd ha (τ₀ := τ₀) hβ (hh n) (hh1 n) a
    have := pi_pos
    positivity
  have hΔb : ∀ n, 0 < centDelta Dd (nL (d := d) e) (nX0 τ₀ β₀) h n 1 := fun n => by
    rw [hΔ n 1]; exact Real.rpow_pos_of_pos (hJpos n 1) _
  have htend' : Tendsto h atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.2 ⟨htend, Eventually.of_forall hh⟩
  obtain ⟨hc2, h2⟩ := Jh_bb_rate_d1 hd (Dv := V) hDd0 hβ ha.le hh htend'
  set c0 := V / (2 * (2 * π) ^ d) * (2 * π) ^ d
  have hc0 : 0 < c0 := by have := pi_pos; positivity
  set c2 := V / (2 * (2 * π) ^ d) * ∫ w, gLim (d := d) β₀ w 2 ^ 2 ∂μc d
  have hrat : Tendsto (fun n => (Jh d V (e.ofLp 0) β₀ (h n) 2 2 * h n ^ d) / c0) atTop (𝓝 (c2 / c0)) :=
    h2.div_const c0
  have hr : Tendsto (fun n => ((Jh d V (e.ofLp 0) β₀ (h n) 2 2 * h n ^ d) / c0) ^ (1 / 2 : ℝ)) atTop
      (𝓝 ((c2 / c0) ^ (1 / 2 : ℝ))) :=
    hrat.rpow_const (Or.inl (div_pos hc2 hc0).ne')
  refine raw_corr_tendsto hG hL hΔb (hr.congr fun n => ?_)
  rw [hΔ n 0, hΔ n 1]
  have e0 : emb 0 = 0 := rfl
  have e1 : emb 1 = 2 := rfl
  rw [e0, e1]
  have h00 := Jh00_mul_pow (Dv := V) (a₀ := e.ofLp 0) hd0 hβ ha.le (hh n)
  have hp0 := hJpos n 0
  have hp2 := hJpos n 1
  rw [e0] at hp0; rw [e1] at hp2
  have hpow : 0 < h n ^ d := pow_pos (hh n) d
  rw [show c0 = Jh d V (e.ofLp 0) β₀ (h n) 0 0 * h n ^ d from h00.symm, mul_div_mul_right _ _ hpow.ne',
    Real.div_rpow hp2.le hp0.le, show -(1 : ℝ) / 2 = -(1 / 2) by ring, Real.rpow_neg hp0.le,
    Real.rpow_neg hp2.le, inv_div_inv]

end MLEJets.Bridge.MaternNuisD3
