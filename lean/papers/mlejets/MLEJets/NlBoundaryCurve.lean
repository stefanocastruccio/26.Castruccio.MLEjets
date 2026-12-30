import MLEJets.NlBoundaryUpper
import MLEJets.DesignsLocal
import GaussianLean.Traces.InverseBlocks
import GaussianLean.Traces.DesignInfoSet

/-!
# `thm:part2`(a)(i), boundary order: the information along a curve through the truth, uniformly near the truth

Paper: `sections/part2.tex`, `thm:part2`(a)(i), last sentence ("no estimator of a term of the boundary order, on any
design, can have mean squared error below `2β/(dκ_J log n)`, the inverse of this bound, uniformly near the truth").
The van Trees route (`gaussian_minimax_any`) needs the information `½tr(Σ(x)⁻¹Σ'(x)Σ(x)⁻¹Σ'(x))` of the curve
`x ↦ Σ(x) = Σ[f_x] + σ²I` bounded by `(1+ε)κ log n + C` uniformly for `|x| ≤ M/√log n`.

General (any design, any `f > 0`):
* `trace_noisy_sq_le`: `tr(S⁻¹Σ[gf]S⁻¹Σ[gf]) ≤ ∫ g² k^ε_T f` for `S = Σ[f] + σ²I`, `g` bounded measurable
  (the Hilbert–Schmidt bound in the noisy whitened basis, `hs_l2Mat_noisyBasisN`).
* `trace_noisy_sq_mono`: if `f' ≥ e^{-c}f` (`c ≥ 0`) then for symmetric `B`,
  `tr(S'⁻¹BS'⁻¹B) ≤ e^{2c}tr(S⁻¹BS⁻¹B)` (`lem:pd-mono`, `trace_inv_mul_inv_antitone`, with `S' ⪰ e^{-c}S`).
* **`trace_noisy_curve_le`**: the two combined: for `f' ≥ e^{-c}f` and `g' = gf`,
  `tr(S'⁻¹Σ[g']S'⁻¹Σ[g']) ≤ e^{2c}∫g² k^ε_T f`. The information at a point `x` of the curve is bounded by an integral
  against the noisy design measure **of the truth**, so the rate bound of the truth (`noisy_design_rate_eq`) applies
  uniformly in `x`.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.NlMass

open MeasureTheory Set Module Metric Filter Matrix GaussianLean GaussianLean.L2Noisy GaussianLean.L2Compression
open scoped ENNReal Real MatrixOrder

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **`tr(S⁻¹Σ[gf]S⁻¹Σ[gf]) ≤ ∫ g² k^ε_T f`**, `S = Σ[f] + σ²I`, every design, `g` bounded measurable. -/
theorem trace_noisy_sq_le {m : ℕ} (x : Fin m → E) {f g : E → ℝ} (hf : ∀ ω, 0 < f ω) (hfm : Measurable f)
    (hfi : Integrable f) {σ2 : ℝ} (hσ : 0 < σ2) (hgm : Measurable g) {B : ℝ} (hg : ∀ ω, |g ω| ≤ B) :
    ((specCov volume x f + σ2 • (1 : Matrix (Fin m) (Fin m) ℝ))⁻¹ * specCov volume x (fun ω => g ω * f ω) *
      (specCov volume x f + σ2 • (1 : Matrix (Fin m) (Fin m) ℝ))⁻¹ * specCov volume x (fun ω => g ω * f ω)).trace ≤
      ∫ ω, g ω ^ 2 * gramDensEps volume x f σ2 ω := by
  set S := specCov volume x f + σ2 • (1 : Matrix (Fin m) (Fin m) ℝ)
  have hSpd : S.PosDef := posDef_add_noise (specCov_posSemidef x (fun ω => (hf ω).le) hfi) hσ
  set W := CFC.sqrt S
  have hW : IsUnit W.det := isUnit_det_sqrt hSpd
  have hWW : W * Wᵀ = S := by rw [transpose_sqrt, cfcSqrt_mul_cfcSqrt hSpd]
  have hwh := inv_whiten_eq hW hWW
  rw [trace_whiten₂ hwh]
  have hgw : Integrable (fun ω => g ω * f ω) :=
    hfi.bdd_mul (c := B) hgm.aestronglyMeasurable (Eventually.of_forall fun ω => by
      simpa [Real.norm_eq_abs] using hg ω)
  have hl := l2Mat_noisyBasisN (μ := volume) (fun ω => (hf ω).le) hfm hgm.aestronglyMeasurable hgw x W⁻¹ hσ.le 0
  rw [zero_mul, zero_smul, add_zero] at hl
  rw [← hl]
  set L := l2Mat (noisyMeasN volume m) (noisyBasisN f x W⁻¹ σ2) (Sum.elim (fun p => g p.1) fun _ => 0) with hL
  have hsymm : ∀ i l, L i l = L l i := fun i l => by
    simp only [hL, l2Mat, Matrix.of_apply]; congr 1; funext z; ring
  have htr : (L * L).trace = ∑ i, ∑ l, L i l ^ 2 := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, sq]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by rw [hsymm l i]
  have hhs := hs_l2Mat_noisyBasisN (μ := volume) hf hfm hfi x W hW hσ hWW hgm hg 0
  rw [← hL] at hhs
  rw [htr]
  have : (0 : ℝ) ^ 2 * σ2 * (S⁻¹).trace = 0 := by ring
  rw [this, add_zero] at hhs
  exact hhs

/-- **Comparison of the noisy information along a curve with the truth**: if `f' ≥ e^{-c}f` (`c ≥ 0`), then
`S' = Σ[f'] + σ²I ⪰ e^{-c}(Σ[f] + σ²I)`, hence `tr(S'⁻¹BS'⁻¹B) ≤ e^{2c}tr(S⁻¹BS⁻¹B)` for symmetric `B`. -/
theorem trace_noisy_sq_mono {m : ℕ} (x : Fin m → E) {f f' : E → ℝ} (hf : ∀ ω, 0 < f ω) (hfi : Integrable f)
    (hfi' : Integrable f') {c : ℝ} (hc : 0 ≤ c) (hle : ∀ ω, Real.exp (-c) * f ω ≤ f' ω)
    {σ2 : ℝ} (hσ : 0 < σ2) {B : Matrix (Fin m) (Fin m) ℝ} (hB : Bᵀ = B) :
    ((specCov volume x f' + σ2 • (1 : Matrix (Fin m) (Fin m) ℝ))⁻¹ * B *
      (specCov volume x f' + σ2 • (1 : Matrix (Fin m) (Fin m) ℝ))⁻¹ * B).trace ≤
      Real.exp (2 * c) * ((specCov volume x f + σ2 • (1 : Matrix (Fin m) (Fin m) ℝ))⁻¹ * B *
        (specCov volume x f + σ2 • (1 : Matrix (Fin m) (Fin m) ℝ))⁻¹ * B).trace := by
  set S := specCov volume x f + σ2 • (1 : Matrix (Fin m) (Fin m) ℝ)
  set S' := specCov volume x f' + σ2 • (1 : Matrix (Fin m) (Fin m) ℝ)
  have hSpd : S.PosDef := posDef_add_noise (specCov_posSemidef x (fun ω => (hf ω).le) hfi) hσ
  set a := Real.exp (-c)
  have ha : 0 < a := Real.exp_pos _
  have ha1 : a ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have haS : (a • S).PosDef := hSpd.smul ha
  have hdiff : (S' - a • S).PosSemidef := by
    have e : S' - a • S = specCov volume x (fun ω => f' ω - a * f ω) + (σ2 * (1 - a)) • 1 := by
      rw [specCov_sub' x hfi' (hfi.const_mul a), specCov_const_mul]
      simp only [S, S', smul_add, smul_smul]
      rw [show (σ2 * (1 - a)) • (1 : Matrix (Fin m) (Fin m) ℝ) = σ2 • 1 - (a * σ2) • 1 by
        rw [← sub_smul]; ring_nf]
      abel
    rw [e]
    refine (specCov_posSemidef x (fun ω => by show 0 ≤ f' ω - a * f ω; linarith [hle ω]) (hfi'.sub (hfi.const_mul a))).add ?_
    exact PosSemidef.one.smul (mul_nonneg hσ.le (by linarith))
  have h := trace_inv_mul_inv_antitone haS hdiff hB
  have hinv : (a • S)⁻¹ = a⁻¹ • S⁻¹ := by
    refine Matrix.inv_eq_left_inv ?_
    rw [smul_mul_smul_comm, inv_mul_cancel₀ ha.ne', one_smul, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 hSpd.isUnit)]
  rw [hinv] at h
  have e2 : (a⁻¹ • S⁻¹ * B * (a⁻¹ • S⁻¹) * B).trace = (a⁻¹ * a⁻¹) * (S⁻¹ * B * S⁻¹ * B).trace := by
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]; ring
  rw [e2] at h
  have e3 : a⁻¹ * a⁻¹ = Real.exp (2 * c) := by
    simp only [a, ← Real.exp_neg, neg_neg, ← Real.exp_add]; ring_nf
  rw [e3] at h
  exact h

/-- **The information along the curve, bounded by the truth's noisy design measure**: for `f' ≥ e^{-c}f`
(`c ≥ 0`) and `g' = g·f` with `g` bounded measurable,
`tr(S'⁻¹Σ[g']S'⁻¹Σ[g']) ≤ e^{2c}∫g² k^ε_T f`. -/
theorem trace_noisy_curve_le {m : ℕ} (x : Fin m → E) {f f' g : E → ℝ} (hf : ∀ ω, 0 < f ω) (hfm : Measurable f)
    (hfi : Integrable f) (hfi' : Integrable f') {c : ℝ} (hc : 0 ≤ c) (hle : ∀ ω, Real.exp (-c) * f ω ≤ f' ω)
    {σ2 : ℝ} (hσ : 0 < σ2) (hgm : Measurable g) {Bg : ℝ} (hg : ∀ ω, |g ω| ≤ Bg) :
    ((specCov volume x f' + σ2 • (1 : Matrix (Fin m) (Fin m) ℝ))⁻¹ * specCov volume x (fun ω => g ω * f ω) *
      (specCov volume x f' + σ2 • (1 : Matrix (Fin m) (Fin m) ℝ))⁻¹ * specCov volume x (fun ω => g ω * f ω)).trace ≤
      Real.exp (2 * c) * ∫ ω, g ω ^ 2 * gramDensEps volume x f σ2 ω :=
  (trace_noisy_sq_mono x hf hfi hfi' hc hle hσ (specCov_symm x _)).trans
    (mul_le_mul_of_nonneg_left (trace_noisy_sq_le x hf hfm hfi hσ hgm hg) (Real.exp_pos _).le)

end MLEJets.NlMass

namespace MLEJets.Bridge.P1ScoreFamily

open Filter Topology MeasureTheory Matrix Metric Set Module GaussianLean GaussianLean.Skeleton GaussianLean.R1
  GaussianLean.Taper MLEJets.Part1Lower MLEJets.NlMass
open scoped ENNReal

variable {q r d : ℕ} (P : P1ScoreFamily q (P2Vec r) d) (K : ℕ → ℕ)
  (x : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (σ0sq : ℝ)

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The curve `u ↦ θ₀ + u e_J` through the truth. -/
def thJ (J : Fin q) (u : ℝ) : Fin q → ℝ := P.θ0 + u • Pi.single J 1

lemma thJ_mem (J : Fin q) {δ : ℝ} (hδU : closedBall P.θ0 δ ⊆ P.U) {u : ℝ} (hu : |u| ≤ δ) : P.thJ J u ∈ P.U :=
  hδU (by rw [mem_closedBall, dist_eq_norm, thJ, add_sub_cancel_left, norm_smul_single]; exact hu)

lemma hasDerivAt_thJ (J : Fin q) (u : ℝ) : HasDerivAt (P.thJ J) (Pi.single J 1) u := by
  have h := ((hasDerivAt_id u).smul_const (Pi.single J 1 : Fin q → ℝ)).const_add P.θ0
  rw [one_smul] at h
  exact h

/-- Mean value bound on `[-δ, δ]`. -/
lemma abs_sub_le_of_deriv {h h' : ℝ → ℝ} {δ L : ℝ} (hd : ∀ u, |u| ≤ δ → HasDerivAt h (h' u) u)
    (hb : ∀ u, |u| ≤ δ → |h' u| ≤ L) {t : ℝ} (ht : |t| ≤ δ) : |h t - h 0| ≤ L * |t| := by
  have hδ : 0 ≤ δ := (abs_nonneg t).trans ht
  have hmv := (convex_Icc (-δ) δ).norm_image_sub_le_of_norm_hasDerivWithin_le (f := h) (f' := h') (C := L)
    (fun y hy => (hd y (abs_le.2 hy)).hasDerivWithinAt)
    (fun y hy => by rw [Real.norm_eq_abs]; exact hb y (abs_le.2 hy))
    (show (0 : ℝ) ∈ Icc (-δ) δ from ⟨by linarith, hδ⟩) (abs_le.1 ht)
  simpa [Real.norm_eq_abs] using hmv

/-- `|log f_{θ₀+te_J} - log f₀| ≤ Cℓ|t|` on the ball. -/
lemma ell_thJ_sub (J : Fin q) {δ : ℝ} (hδU : closedBall P.θ0 δ ⊆ P.U) {t : ℝ} (ht : |t| ≤ δ) (ω : E) :
    |P.ℓ (P.thJ J t) P.η0 ω - P.ℓ P.θ0 P.η0 ω| ≤ P.Cℓ * |t| := by
  have h0 : P.thJ J 0 = P.θ0 := by simp [thJ]
  have := abs_sub_le_of_deriv (h := fun u => P.ℓ (P.thJ J u) P.η0 ω)
    (h' := fun u => P.Dℓ (P.thJ J u) P.η0 ω (Pi.single J 1)) (δ := δ) (L := P.Cℓ)
    (fun u _ => (P.d1 _ P.η0 ω).comp_hasDerivAt u (P.hasDerivAt_thJ J u))
    (fun u hu => (P.b1 _ (P.thJ_mem J hδU hu) P.η0 P.η0_mem J ω).trans
      (by simpa using mul_le_mul_of_nonneg_left (wN_le_one (P.γ_nonneg J) ‖ω‖) P.Cℓ_nonneg)) ht
  simpa [h0] using this

/-- `|∂_Jℓ(θ₀+te_J) - ∂_Jℓ(θ₀)| ≤ Cℓ w_{γ_J}²|t|` on the ball. -/
lemma Dℓ_thJ_sub (J : Fin q) {δ : ℝ} (hδU : closedBall P.θ0 δ ⊆ P.U) {t : ℝ} (ht : |t| ≤ δ) (ω : E) :
    |P.Dℓ (P.thJ J t) P.η0 ω (Pi.single J 1) - P.Dℓ P.θ0 P.η0 ω (Pi.single J 1)| ≤
      P.Cℓ * (wN (P.γ J) ‖ω‖ * wN (P.γ J) ‖ω‖) * |t| := by
  have h0 : P.thJ J 0 = P.θ0 := by simp [thJ]
  have := abs_sub_le_of_deriv (h := fun u => P.Dℓ (P.thJ J u) P.η0 ω (Pi.single J 1))
    (h' := fun u => P.D2ℓ J (P.thJ J u) P.η0 ω (Pi.single J 1)) (δ := δ)
    (L := P.Cℓ * (wN (P.γ J) ‖ω‖ * wN (P.γ J) ‖ω‖))
    (fun u _ => (P.d2 J _ P.η0 ω).comp_hasDerivAt u (P.hasDerivAt_thJ J u))
    (fun u hu => P.b2 _ (P.thJ_mem J hδU hu) P.η0 P.η0_mem J J ω) ht
  simpa [h0] using this

/-- The density along the curve. -/
def fJ (J : Fin q) (t : ℝ) (ω : E) : ℝ := Real.exp (P.ℓ (P.thJ J t) P.η0 ω)

/-- The score along the curve. -/
def sJ (J : Fin q) (t : ℝ) (ω : E) : ℝ := P.Dℓ (P.thJ J t) P.η0 ω (Pi.single J 1)

lemma measurable_sJ (J : Fin q) (t : ℝ) : Measurable (P.sJ J t) := by
  have h : P.sJ J t = fun ω => (P.Dℓ (P.thJ J t) P.η0 ω) (Pi.single J 1) := rfl
  -- the derivative of a measurable family is measurable (limit of difference quotients)
  have hl : ∀ ω, Tendsto (fun k : ℕ => ((k : ℝ) + 1) * (P.ℓ (P.thJ J t + ((k : ℝ) + 1)⁻¹ • Pi.single J 1) P.η0 ω -
      P.ℓ (P.thJ J t) P.η0 ω)) atTop (𝓝 (P.sJ J t ω)) := fun ω => by
    have ha := ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single J 1 : Fin q → ℝ)).const_add (P.thJ J t)
    rw [one_smul] at ha
    have hd := (P.d1 (P.thJ J t) P.η0 ω).comp_hasDerivAt_of_eq (0 : ℝ) ha (by simp)
    have hs := hd.tendsto_slope_zero_right
    have hk : Tendsto (fun k : ℕ => ((k : ℝ) + 1)⁻¹) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (tendsto_one_div_add_atTop_nhds_zero_nat.congr fun k => by simp)
        (Eventually.of_forall fun k => by simp only [Set.mem_Ioi]; positivity)
    refine (hs.comp hk).congr fun k => ?_
    simp only [Function.comp, smul_eq_mul, inv_inv, zero_add, id, zero_smul, add_zero]
  rw [h]
  exact measurable_of_tendsto_metrizable (fun k => (measurable_const.mul
    ((P.meas _ _).sub (P.meas _ _)))) (tendsto_pi_nhds.2 hl)


lemma fJ_pos (J : Fin q) (t : ℝ) (ω : E) : 0 < P.fJ J t ω := Real.exp_pos _

lemma fJ_zero (J : Fin q) : P.fJ J 0 = fun ω => Real.exp (P.ℓ P.θ0 P.η0 ω) := by
  funext ω; simp [fJ, thJ]

lemma sJ_zero (J : Fin q) : P.sJ J 0 = fun ω => P.Dℓ P.θ0 P.η0 ω (Pi.single J 1) := by
  funext ω; simp [sJ, thJ]

lemma integrable_gramDensEps' {m : ℕ} (y : Fin m → E) {f : E → ℝ} (hf : ∀ ω, 0 < f ω) (hfm : Measurable f)
    (hfi : Integrable f) {σ2 : ℝ} (hσ : 0 < σ2) : Integrable (gramDensEps volume y f σ2) := by
  refine (hfi.const_mul ((m : ℝ) / σ2)).mono' (measurable_gramDensEps y hfm σ2).aestronglyMeasurable
    (Eventually.of_forall fun ω => ?_)
  rw [Real.norm_of_nonneg (gramDensEps_nonneg y (fun ω => (hf ω).le) hfi hσ ω)]
  have := gramDensEps_le_noise (μ := volume) y (fun ω => (hf ω).le) hfi hσ ω
  calc _ ≤ m * f ω / σ2 := this
    _ = (m : ℝ) / σ2 * f ω := by ring

/-- **The information along the curve, uniformly on the ball, against the truth's noisy design measure**:
for `|t| ≤ δ` (`B̄(θ₀,δ) ⊆ U`) and `ε > 0`, with `S_t = Σ[f_t] + σ²I`, `Σ'_t = Σ[∂_J f_t]`, `k₀ = k^ε_T f₀`:
`tr(S_t⁻¹Σ'_tS_t⁻¹Σ'_t) ≤ e^{4Cℓ|t|}((1+ε)∫ s_{J,0}² k₀ + (1+ε⁻¹)(Cℓt)²∫ w_{γ_J}⁴ k₀)`. -/
theorem trace_curve_le (J : Fin q) {δ : ℝ} (hδU : closedBall P.θ0 δ ⊆ P.U) {t : ℝ} (ht : |t| ≤ δ)
    {m : ℕ} (y : Fin m → E) (hσ : 0 < σ0sq) {ε : ℝ} (hε : 0 < ε) :
    ((specCov volume y (P.fJ J t) + σ0sq • (1 : Matrix (Fin m) (Fin m) ℝ))⁻¹ *
      specCov volume y (fun ω => P.sJ J t ω * P.fJ J t ω) *
      (specCov volume y (P.fJ J t) + σ0sq • (1 : Matrix (Fin m) (Fin m) ℝ))⁻¹ *
      specCov volume y (fun ω => P.sJ J t ω * P.fJ J t ω)).trace ≤
      Real.exp (4 * (P.Cℓ * |t|)) *
        ((1 + ε) * (∫ ω, P.Dℓ P.θ0 P.η0 ω (Pi.single J 1) ^ 2 *
            gramDensEps volume y (fun ω => Real.exp (P.ℓ P.θ0 P.η0 ω)) σ0sq ω) +
          (1 + ε⁻¹) * (P.Cℓ * t) ^ 2 * ∫ ω, (wN (P.γ J) ‖ω‖ * wN (P.γ J) ‖ω‖) ^ 2 *
            gramDensEps volume y (fun ω => Real.exp (P.ℓ P.θ0 P.η0 ω)) σ0sq ω) := by
  set f0 : E → ℝ := fun ω => Real.exp (P.ℓ P.θ0 P.η0 ω)
  set c := P.Cℓ * |t|
  have hc : 0 ≤ c := mul_nonneg P.Cℓ_nonneg (abs_nonneg _)
  have hf0 : ∀ ω, 0 < f0 ω := fun ω => Real.exp_pos _
  have hf0m : Measurable f0 := Real.measurable_exp.comp (P.meas _ _)
  have hf0i : Integrable f0 := P.integrable_exp _ _
  have hdl := P.ell_thJ_sub J hδU ht
  have hratio : ∀ ω, P.fJ J t ω / f0 ω ≤ Real.exp c ∧ Real.exp (-c) * f0 ω ≤ P.fJ J t ω := fun ω => by
    have h := abs_le.1 (hdl ω)
    constructor
    · rw [div_le_iff₀ (hf0 ω)]
      simp only [fJ, f0]; rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
    · simp only [fJ, f0]; rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
  set g : E → ℝ := fun ω => P.sJ J t ω * (P.fJ J t ω / f0 ω)
  have hgf : (fun ω => P.sJ J t ω * P.fJ J t ω) = fun ω => g ω * f0 ω := by
    funext ω; simp only [g]; field_simp [(hf0 ω).ne']
  have hsb : ∀ ω, |P.sJ J t ω| ≤ P.Cℓ := fun ω =>
    (P.b1 _ (P.thJ_mem J hδU ht) P.η0 P.η0_mem J ω).trans
      (by simpa using mul_le_mul_of_nonneg_left (wN_le_one (P.γ_nonneg J) ‖ω‖) P.Cℓ_nonneg)
  have hgm : Measurable g :=
    (P.measurable_sJ J t).mul ((Real.measurable_exp.comp (P.meas _ _)).div hf0m)
  have hrat0 : ∀ ω, 0 ≤ P.fJ J t ω / f0 ω := fun ω => (div_pos (P.fJ_pos J t ω) (hf0 ω)).le
  have hgb : ∀ ω, |g ω| ≤ P.Cℓ * Real.exp c := fun ω => by
    simp only [g]; rw [abs_mul, abs_of_nonneg (hrat0 ω)]
    exact mul_le_mul (hsb ω) (hratio ω).1 (hrat0 ω) P.Cℓ_nonneg
  have h1 := trace_noisy_curve_le y hf0 hf0m hf0i (P.integrable_exp _ _) hc (fun ω => (hratio ω).2) hσ hgm hgb
  rw [hgf]
  refine h1.trans ?_
  -- pointwise bound on `g² k₀`
  set k := gramDensEps volume y f0 σ0sq
  have hk0 : ∀ ω, 0 ≤ k ω := gramDensEps_nonneg y (fun ω => (hf0 ω).le) hf0i hσ
  have hki : Integrable k := integrable_gramDensEps' y hf0 hf0m hf0i hσ
  have hkm : Measurable k := measurable_gramDensEps y hf0m σ0sq
  set s0 : E → ℝ := fun ω => P.Dℓ P.θ0 P.η0 ω (Pi.single J 1)
  set w2 : E → ℝ := fun ω => wN (P.γ J) ‖ω‖ * wN (P.γ J) ‖ω‖
  have hs0m : Measurable s0 := by
    have := P.measurable_sJ J 0; rwa [P.sJ_zero J] at this
  have hw2m : Measurable w2 := by
    have : Measurable fun ω : E => wN (P.γ J) ‖ω‖ := by
      unfold wN; exact (measurable_const.add (continuous_abs.measurable.comp measurable_norm)).pow_const _
    exact this.mul this
  have hs0b : ∀ ω, |s0 ω| ≤ P.Cℓ := fun ω => by
    have := hsb ω; have h0 := P.measurable_sJ J 0
    have := (P.b1 _ P.θ0_mem P.η0 P.η0_mem J ω).trans
      (by simpa using mul_le_mul_of_nonneg_left (wN_le_one (P.γ_nonneg J) ‖ω‖) P.Cℓ_nonneg)
    exact this
  have hw2b : ∀ ω, |w2 ω| ≤ 1 := fun ω => by
    have h1 := wN_le_one (P.γ_nonneg J) ‖ω‖
    have h0 : 0 ≤ wN (P.γ J) ‖ω‖ := by unfold wN; positivity
    rw [abs_of_nonneg (mul_nonneg h0 h0)]; nlinarith
  have hpt : ∀ ω, g ω ^ 2 * k ω ≤ Real.exp (2 * c) *
      ((1 + ε) * (s0 ω ^ 2 * k ω) + (1 + ε⁻¹) * (P.Cℓ * t) ^ 2 * (w2 ω ^ 2 * k ω)) := fun ω => by
    have hr := hratio ω
    have hg2 : g ω ^ 2 ≤ P.sJ J t ω ^ 2 * Real.exp (2 * c) := by
      simp only [g]; rw [mul_pow]
      have : (P.fJ J t ω / f0 ω) ^ 2 ≤ Real.exp (2 * c) := by
        rw [show 2 * c = c + c by ring, Real.exp_add, sq]
        exact mul_le_mul hr.1 hr.1 (hrat0 ω) (Real.exp_pos _).le
      exact mul_le_mul_of_nonneg_left this (sq_nonneg _)
    have hds := P.Dℓ_thJ_sub J hδU ht ω
    set a := s0 ω
    set b := P.sJ J t ω - s0 ω
    have hb2 : b ^ 2 ≤ (P.Cℓ * t) ^ 2 * w2 ω ^ 2 := by
      have hw0 : 0 ≤ w2 ω := by simp only [w2]; unfold wN; positivity
      have hX : |b| ≤ |P.Cℓ * t| * |w2 ω| := by
        rw [abs_mul, abs_of_nonneg P.Cℓ_nonneg, abs_of_nonneg hw0]
        calc |b| ≤ P.Cℓ * w2 ω * |t| := hds
          _ = _ := by ring
      have := pow_le_pow_left₀ (abs_nonneg b) hX 2
      rwa [sq_abs, mul_pow, sq_abs, sq_abs] at this
    have hyoung : (a + b) ^ 2 ≤ (1 + ε) * a ^ 2 + (1 + ε⁻¹) * b ^ 2 := by
      have hεi : ε * ε⁻¹ = 1 := mul_inv_cancel₀ hε.ne'
      have : 0 ≤ (ε * a - b) ^ 2 * ε⁻¹ := mul_nonneg (sq_nonneg _) (inv_nonneg.2 hε.le)
      have e : (ε * a - b) ^ 2 * ε⁻¹ = ε * a ^ 2 - 2 * a * b + ε⁻¹ * b ^ 2 := by
        field_simp; ring
      nlinarith
    have hst : P.sJ J t ω = a + b := by simp only [a, b]; ring
    have hkω := hk0 ω
    have hE := Real.exp_pos (2 * c)
    calc g ω ^ 2 * k ω ≤ P.sJ J t ω ^ 2 * Real.exp (2 * c) * k ω := mul_le_mul_of_nonneg_right hg2 hkω
      _ ≤ ((1 + ε) * a ^ 2 + (1 + ε⁻¹) * ((P.Cℓ * t) ^ 2 * w2 ω ^ 2)) * Real.exp (2 * c) * k ω := by
          rw [hst]
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hE.le) hkω
          refine hyoung.trans ?_
          have : 0 ≤ 1 + ε⁻¹ := by positivity
          nlinarith
      _ = _ := by ring
  have hint1 : Integrable fun ω => s0 ω ^ 2 * k ω :=
    hki.bdd_mul (c := P.Cℓ ^ 2) (hs0m.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hs0b ω) 2)
  have hint2 : Integrable fun ω => w2 ω ^ 2 * k ω :=
    hki.bdd_mul (c := 1) (hw2m.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_pow]; simpa using pow_le_pow_left₀ (abs_nonneg _) (hw2b ω) 2)
  have hint : Integrable fun ω => Real.exp (2 * c) *
      ((1 + ε) * (s0 ω ^ 2 * k ω) + (1 + ε⁻¹) * (P.Cℓ * t) ^ 2 * (w2 ω ^ 2 * k ω)) :=
    ((hint1.const_mul _).add (hint2.const_mul _)).const_mul _
  have hmono := integral_mono_of_nonneg (Eventually.of_forall fun ω => mul_nonneg (sq_nonneg (g ω)) (hk0 ω))
    hint (Eventually.of_forall hpt)
  rw [integral_const_mul, integral_add (hint1.const_mul _) (hint2.const_mul _), integral_const_mul,
    integral_const_mul] at hmono
  calc Real.exp (2 * c) * ∫ ω, g ω ^ 2 * k ω
      ≤ Real.exp (2 * c) * (Real.exp (2 * c) * ((1 + ε) * (∫ ω, s0 ω ^ 2 * k ω) +
          (1 + ε⁻¹) * (P.Cℓ * t) ^ 2 * ∫ ω, w2 ω ^ 2 * k ω)) :=
        mul_le_mul_of_nonneg_left hmono (Real.exp_pos _).le
    _ = _ := by
        rw [← mul_assoc, ← Real.exp_add, show 2 * c + 2 * c = 4 * c by ring]


/-- **The rate of `∫ s² dμ^ε_T` of the truth, every design** (`noisy_design_rate_eq` on the family): for `s`
bounded measurable with `s² ≤ A|ω|^{-d}` beyond `ρ₀ ≥ 1` and every `K' > |D̄|(2π)^{-d}A|B₁|·d/(2β)`,
eventually in `K_n`, `∫ s² k^ε_T f₀ ≤ K' log K_n`. -/
theorem noisy_int_rate (hσ : 0 < σ0sq) [Nontrivial E] (hslow : SlowVar fun ω : E => Real.exp (P.ℓ P.θ0 P.η0 ω))
    {D : Set E} (hD : Bornology.IsBounded D) (hvol : 0 < (volume (closure D)).toReal) (hxD : ∀ n j, x n j ∈ D)
    {s : E → ℝ} (hsm : Measurable s) {Bs : ℝ} (hsb : ∀ ω, |s ω| ≤ Bs) {A ρ₀ : ℝ} (hA : 0 ≤ A) (hρ₀ : 1 ≤ ρ₀)
    (hs : ∀ ω : E, ρ₀ ≤ ‖ω‖ → s ω ^ 2 ≤ A * ‖ω‖ ^ (-(d : ℝ))) {K' : ℝ}
    (hK' : (volume (closure D)).toReal / (2 * Real.pi) ^ d * A * volume.real (ball (0 : E) 1) * (d / P.s) < K') :
    ∃ N : ℕ, ∀ n, N ≤ K n →
      ∫ ω, s ω ^ 2 * gramDensEps volume (x n) (fun ω => Real.exp (P.ℓ P.θ0 P.η0 ω)) σ0sq ω ≤
        K' * Real.log (K n) := by
  have hfr : finrank ℝ E = d := finrank_euclideanSpace_fin
  set f0 : E → ℝ := fun ω => Real.exp (P.ℓ P.θ0 P.η0 ω)
  have hfi : Integrable f0 := P.integrable_exp P.θ0 P.η0
  have hfm : Measurable f0 := Real.measurable_exp.comp (P.meas _ _)
  have hslow' : ∀ R' η' : ℝ, 0 < η' → ∃ ρ : ℝ, ∀ ω : E, ρ ≤ ‖ω‖ → ∀ ζ : E, ‖ζ‖ ≤ R' →
      f0 ω ≤ (1 + η') * f0 (ω - ζ) := by
    intro R' η' hη'
    obtain ⟨ρ, hρ⟩ := hslow R' η' hη'
    exact ⟨ρ, fun ω hω ζ hζ => by
      have := hρ ω (-ζ) hω (by rwa [norm_neg]); rwa [← sub_eq_add_neg] at this⟩
  have hdim : (finrank ℝ E : ℝ) < 2 * (P.s / 2) := by rw [hfr]; linarith [P.s_gt]
  have hs' : ∀ ω : E, ρ₀ ≤ ‖ω‖ → s ω ^ 2 ≤ A * ‖ω‖ ^ (-(finrank ℝ E : ℝ)) := by rw [hfr]; exact hs
  have hlow : ∫⁻ ω in {ω : E | ‖ω‖ < ρ₀}, ENNReal.ofReal (s ω ^ 2) ≠ ∞ := by
    have hS : {ω : E | ‖ω‖ < ρ₀} = ball 0 ρ₀ := by ext ω; simp
    refine ne_of_lt (lt_of_le_of_lt (setLIntegral_mono' (measurableSet_lt measurable_norm measurable_const)
      (fun ω _ => ENNReal.ofReal_le_ofReal (show s ω ^ 2 ≤ Bs ^ 2 from by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hsb ω) 2))) ?_)
    rw [setLIntegral_const, hS]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top
  have hK'' : (volume (closure D)).toReal / (2 * Real.pi) ^ finrank ℝ E * A * volume.real (ball (0 : E) 1) *
      ((finrank ℝ E : ℝ) / (2 * (P.s / 2))) < K' := by
    rw [hfr, show 2 * (P.s / 2) = P.s by ring]; exact hK'
  obtain ⟨N, hN⟩ := MLEJets.NlMass.noisy_design_rate_eq hD hvol (div_nonneg P.C0_pos.le P.c0_pos.le)
    (Cf := P.C0) hσ hdim (fun ω => Real.exp_pos _) (fun ω => by show Real.exp _ = Real.exp _; rw [P.even]) hfm hfi
    P.ratio0 hslow' (fun ω => by rw [show -(2 * (P.s / 2)) = -P.s by ring]; exact P.hi ω) hsm
    hA hρ₀ hs' hlow K' hK''
  refine ⟨max N 1, fun n hn => ?_⟩
  have hn1 : 1 ≤ K n := (le_max_right _ _).trans hn
  set k := fun ω => gramDensEps volume (x n) f0 σ0sq ω
  have hk0 : ∀ ω, 0 ≤ k ω := gramDensEps_nonneg (μ := volume) (x n) (fun ω => (Real.exp_pos _).le) hfi hσ
  have hkm : Measurable k := measurable_gramDensEps (x n) hfm σ0sq
  have hb := hN (x n) ((le_max_left _ _).trans hn) (hxD n)
  have hlogn : 0 ≤ Real.log (K n) := Real.log_nonneg (by exact_mod_cast hn1)
  have hK'0 : 0 ≤ K' := by
    refine le_trans ?_ hK'.le
    have := ENNReal.toReal_nonneg (a := volume (closure D))
    have : 0 ≤ volume.real (ball (0 : E) 1) := ENNReal.toReal_nonneg
    have := P.s_gt
    have : 0 < P.s := by linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
    positivity
  change (∫ ω, s ω ^ 2 * k ω) ≤ _
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun ω => mul_nonneg (sq_nonneg _) (hk0 ω))
    ((hsm.pow_const 2).mul hkm).aestronglyMeasurable]
  have hkm' : Measurable fun ω => ENNReal.ofReal (k ω) := ENNReal.measurable_ofReal.comp hkm
  have hGm' : Measurable fun ω => ENNReal.ofReal (s ω ^ 2) := ENNReal.measurable_ofReal.comp (hsm.pow_const 2)
  have hlw : ∫⁻ ω, ENNReal.ofReal (s ω ^ 2 * k ω) =
      ∫⁻ ω, ENNReal.ofReal (s ω ^ 2) ∂(volume.withDensity fun ω => ENNReal.ofReal (k ω)) := by
    rw [lintegral_withDensity_eq_lintegral_mul volume hkm' hGm']
    refine lintegral_congr fun ω => ?_
    simp only [Pi.mul_apply]
    rw [ENNReal.ofReal_mul (sq_nonneg _), mul_comm]
  rw [hlw]
  exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg hK'0 hlogn) hb


lemma w2_sq_le {γ : ℝ} (hγ : (d : ℝ) ≤ 2 * γ) {ω : E} (hω : 1 ≤ ‖ω‖) :
    (wN γ ‖ω‖ * wN γ ‖ω‖) ^ 2 ≤ 1 * ‖ω‖ ^ (-(d : ℝ)) := by
  have hpos : 0 < ‖ω‖ := lt_of_lt_of_le one_pos hω
  have hγ0 : 0 ≤ γ := by have := (Nat.cast_nonneg d : (0 : ℝ) ≤ d); linarith
  have h1 : wN γ ‖ω‖ ≤ ‖ω‖ ^ (-((d : ℝ) / 2)) := by
    have : wN γ ‖ω‖ ≤ ‖ω‖ ^ (-γ) := by
      unfold wN; rw [abs_norm]; exact Real.rpow_le_rpow_of_nonpos hpos (by linarith) (by linarith)
    exact this.trans (Real.rpow_le_rpow_of_exponent_le hω (by linarith))
  have h0 : 0 ≤ wN γ ‖ω‖ := by unfold wN; positivity
  set y := ‖ω‖ ^ (-((d : ℝ) / 2))
  have hyy : y * y = ‖ω‖ ^ (-(d : ℝ)) := by
    rw [← Real.rpow_add hpos]; ring_nf
  have hy1 : y * y ≤ 1 := by
    rw [hyy]; exact Real.rpow_le_one_of_one_le_of_nonpos hω (by linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)])
  have hy0 : 0 ≤ y * y := by positivity
  have h2 : wN γ ‖ω‖ * wN γ ‖ω‖ ≤ y * y := mul_le_mul h1 h1 h0 (by positivity)
  have h3 : (wN γ ‖ω‖ * wN γ ‖ω‖) ^ 2 ≤ (y * y) ^ 2 := pow_le_pow_left₀ (mul_nonneg h0 h0) h2 2
  rw [one_mul, ← hyy]
  nlinarith

/-- **The uniform information bound of the van Trees route**, `thm:part2`(a)(i) at the boundary order: for a
coordinate `J` of the boundary order (`d ≤ 2γ_J`, `limsup|ω|^d s_J² ≤ A`, `A > 0`), every `M, ε > 0` there are
`C`, `N` such that for every design in `D` with `K_n ≥ N` and every `|t| ≤ M/√log K_n`, the information of the
submodel `θ₀ + te_J` of the noisy model, `½tr(S_t⁻¹Σ'_tS_t⁻¹Σ'_t)`, is at most `(1+ε)κ log K_n + C`, with
`2κ = |D̄|(2π)^{-d}A|B₁|·d/(2β)` (i.e. `κ = κ_J d/(2β)`). -/
theorem noisy_curve_info_unif (hσ : 0 < σ0sq) [Nontrivial E] (J : Fin q) {δ : ℝ} (hδ : 0 < δ)
    (hδU : closedBall P.θ0 δ ⊆ P.U) (hγJ : (d : ℝ) ≤ 2 * P.γ J) {A : ℝ} (hA : 0 < A)
    (hlim : ∀ η > 0, ∃ R : ℝ, ∀ ω : E, R ≤ ‖ω‖ → ‖ω‖ ^ d * P.Dℓ P.θ0 P.η0 ω (Pi.single J 1) ^ 2 ≤ A + η)
    (hslow : SlowVar fun ω : E => Real.exp (P.ℓ P.θ0 P.η0 ω))
    {D : Set E} (hD : Bornology.IsBounded D) (hvol : 0 < (volume (closure D)).toReal) (hxD : ∀ n j, x n j ∈ D) :
    ∀ M > 0, ∀ ε > 0, ∃ C : ℝ, ∃ N : ℕ, ∀ n, N ≤ K n → ∀ t : ℝ, |t| ≤ M / √(Real.log (K n)) →
      (1 / 2) * ((specCov volume (x n) (P.fJ J t) + σ0sq • (1 : Matrix (Fin (K n)) (Fin (K n)) ℝ))⁻¹ *
        specCov volume (x n) (fun ω => P.sJ J t ω * P.fJ J t ω) *
        (specCov volume (x n) (P.fJ J t) + σ0sq • (1 : Matrix (Fin (K n)) (Fin (K n)) ℝ))⁻¹ *
        specCov volume (x n) (fun ω => P.sJ J t ω * P.fJ J t ω)).trace ≤
      (1 + ε) * ((volume (closure D)).toReal / (2 * Real.pi) ^ d * A * volume.real (ball (0 : E) 1) *
        (d / P.s) / 2) * Real.log (K n) + C := by
  intro M hM ε hε
  have hfr : finrank ℝ E = d := finrank_euclideanSpace_fin
  have hd : 0 < d := by have := (finrank_pos (R := ℝ) (M := E)); rwa [hfr] at this
  have hdR : (0 : ℝ) < d := Nat.cast_pos.2 hd
  have hsP : 0 < P.s := by have := P.s_gt; linarith
  set c1 := (volume (closure D)).toReal / (2 * Real.pi) ^ d * volume.real (ball (0 : E) 1) * (d / P.s)
  have hc1 : 0 ≤ c1 := by
    have : 0 ≤ volume.real (ball (0 : E) 1) := ENNReal.toReal_nonneg
    positivity
  set κ2 := (volume (closure D)).toReal / (2 * Real.pi) ^ d * A * volume.real (ball (0 : E) 1) * (d / P.s)
  have hκ2 : κ2 = c1 * A := by simp only [κ2, c1]; ring
  have hκ2pos : 0 < κ2 := by
    rw [hκ2]
    have : 0 < volume.real (ball (0 : E) 1) := GaussianLean.Christoffel.ball_real_pos
    simp only [c1]; positivity
  set η := min 1 (ε * κ2 / (4 * (κ2 + c1 + 1)))
  have hη : 0 < η := lt_min one_pos (by positivity)
  have hη1 : η ≤ 1 := min_le_left _ _
  have hηε : η * (4 * (κ2 + c1 + 1)) ≤ ε * κ2 := by
    have := min_le_right 1 (ε * κ2 / (4 * (κ2 + c1 + 1)))
    rwa [le_div_iff₀ (by positivity)] at this
  -- rate of `∫ s₀² k₀`
  obtain ⟨R, hR⟩ := hlim η hη
  set ρ₀ := max R 1
  have hs0 : ∀ ω : E, ρ₀ ≤ ‖ω‖ → P.Dℓ P.θ0 P.η0 ω (Pi.single J 1) ^ 2 ≤ (A + η) * ‖ω‖ ^ (-(d : ℝ)) := by
    intro ω hω
    have h1 : 0 < ‖ω‖ := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hω)
    have h2 := hR ω ((le_max_left _ _).trans hω)
    have hp : 0 < ‖ω‖ ^ d := pow_pos h1 d
    rw [Real.rpow_neg h1.le, Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ hp]
    linarith
  have hs0m : Measurable fun ω : E => P.Dℓ P.θ0 P.η0 ω (Pi.single J 1) := by
    have := P.measurable_sJ J 0; rwa [P.sJ_zero J] at this
  have hs0b : ∀ ω : E, |P.Dℓ P.θ0 P.η0 ω (Pi.single J 1)| ≤ P.Cℓ := fun ω =>
    (P.b1 _ P.θ0_mem P.η0 P.η0_mem J ω).trans
      (by simpa using mul_le_mul_of_nonneg_left (wN_le_one (P.γ_nonneg J) ‖ω‖) P.Cℓ_nonneg)
  set K1 := c1 * (A + η) + η
  obtain ⟨N1, hN1⟩ := P.noisy_int_rate K x σ0sq hσ hslow hD hvol hxD hs0m hs0b (by linarith) (le_max_right R 1)
    hs0 (K' := K1) (by simp only [K1, c1]; linarith)
  -- rate of `∫ w⁴ k₀`
  have hwm : Measurable fun ω : E => wN (P.γ J) ‖ω‖ * wN (P.γ J) ‖ω‖ := by
    have : Measurable fun ω : E => wN (P.γ J) ‖ω‖ := by
      unfold wN; exact (measurable_const.add (continuous_abs.measurable.comp measurable_norm)).pow_const _
    exact this.mul this
  have hwb : ∀ ω : E, |wN (P.γ J) ‖ω‖ * wN (P.γ J) ‖ω‖| ≤ 1 := fun ω => by
    have h1 := wN_le_one (P.γ_nonneg J) ‖ω‖
    have h0 : 0 ≤ wN (P.γ J) ‖ω‖ := by unfold wN; positivity
    rw [abs_of_nonneg (mul_nonneg h0 h0)]; nlinarith
  set K2 := c1 * 1 + 1
  obtain ⟨N2, hN2⟩ := P.noisy_int_rate K x σ0sq hσ hslow hD hvol hxD hwm hwb zero_le_one le_rfl
    (fun ω hω => w2_sq_le hγJ hω) (K' := K2) (by simp only [K2, c1]; linarith)
  -- the window lies in the ball and `e^{4Cℓ|t|} ≤ 1 + η`
  have hl1 : 0 < Real.log (1 + η) := Real.log_pos (by linarith)
  set L0 := (4 * P.Cℓ * M / Real.log (1 + η)) ^ 2 + (M / δ) ^ 2 + 1
  obtain ⟨N3, hN3⟩ : ∃ N3 : ℕ, Real.exp L0 ≤ N3 := ⟨⌈Real.exp L0⌉₊, Nat.le_ceil _⟩
  set C := (1 + η) * (1 + η⁻¹) * P.Cℓ ^ 2 * M ^ 2 * K2 / 2 with hCdef
  refine ⟨C, max N1 (max N2 (max N3 1)), fun n hn t ht => ?_⟩
  have hn1 : N1 ≤ K n := (le_max_left _ _).trans hn
  have hn2 : N2 ≤ K n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
  have hn3 : N3 ≤ K n := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hn
  have hnK : 1 ≤ K n := ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hn
  set Lg := Real.log (K n)
  have hKpos : (0 : ℝ) < K n := by exact_mod_cast hnK
  have hLg : L0 ≤ Lg := by
    have : Real.exp L0 ≤ (K n : ℝ) := hN3.trans (by exact_mod_cast hn3)
    rw [← Real.exp_le_exp, Real.exp_log hKpos]; exact this
  have hL0 : 1 ≤ L0 := by simp only [L0]; nlinarith [sq_nonneg (4 * P.Cℓ * M / Real.log (1 + η)), sq_nonneg (M / δ)]
  have hLgpos : 0 < Lg := by linarith
  have hsq : 0 < √Lg := Real.sqrt_pos.2 hLgpos
  have hsqge1 : 4 * P.Cℓ * M / Real.log (1 + η) ≤ √Lg := by
    refine Real.le_sqrt_of_sq_le ?_
    simp only [L0] at hLg; nlinarith [sq_nonneg (M / δ)]
  have hsqge2 : M / δ ≤ √Lg := by
    refine Real.le_sqrt_of_sq_le ?_
    simp only [L0] at hLg; nlinarith [sq_nonneg (4 * P.Cℓ * M / Real.log (1 + η))]
  have htδ : |t| ≤ δ := by
    refine ht.trans ?_
    rw [div_le_iff₀ hsq]
    have := (div_le_iff₀ hδ).1 hsqge2
    linarith
  have hexp : Real.exp (4 * (P.Cℓ * |t|)) ≤ 1 + η := by
    rw [← Real.exp_log (show (0 : ℝ) < 1 + η by linarith), Real.exp_le_exp]
    have h1 : 4 * P.Cℓ * M ≤ Real.log (1 + η) * √Lg := by
      have := (div_le_iff₀ hl1).1 hsqge1; linarith
    have h2 : |t| * √Lg ≤ M := by have := (le_div_iff₀ hsq).1 ht; linarith
    have hC := P.Cℓ_nonneg
    have : 4 * (P.Cℓ * |t|) * √Lg ≤ Real.log (1 + η) * √Lg := by nlinarith
    exact le_of_mul_le_mul_right this hsq
  have ht2 : t ^ 2 * Lg ≤ M ^ 2 := by
    have h2 : |t| * √Lg ≤ M := by have := (le_div_iff₀ hsq).1 ht; linarith
    have := pow_le_pow_left₀ (by positivity) h2 2
    rwa [mul_pow, sq_abs, Real.sq_sqrt hLgpos.le] at this
  have hmain := P.trace_curve_le σ0sq J hδU htδ (x n) hσ hη
  have hI1 := hN1 n hn1
  have hI2 := hN2 n hn2
  set I1 := ∫ ω, P.Dℓ P.θ0 P.η0 ω (Pi.single J 1) ^ 2 *
    gramDensEps volume (x n) (fun ω => Real.exp (P.ℓ P.θ0 P.η0 ω)) σ0sq ω
  set I2 := ∫ ω, (wN (P.γ J) ‖ω‖ * wN (P.γ J) ‖ω‖) ^ 2 *
    gramDensEps volume (x n) (fun ω => Real.exp (P.ℓ P.θ0 P.η0 ω)) σ0sq ω
  set Tr := ((specCov volume (x n) (P.fJ J t) + σ0sq • (1 : Matrix (Fin (K n)) (Fin (K n)) ℝ))⁻¹ *
        specCov volume (x n) (fun ω => P.sJ J t ω * P.fJ J t ω) *
        (specCov volume (x n) (P.fJ J t) + σ0sq • (1 : Matrix (Fin (K n)) (Fin (K n)) ℝ))⁻¹ *
        specCov volume (x n) (fun ω => P.sJ J t ω * P.fJ J t ω)).trace
  have hI10 : 0 ≤ I1 := integral_nonneg fun ω => mul_nonneg (sq_nonneg _)
    (gramDensEps_nonneg _ (fun ω => (Real.exp_pos _).le) (P.integrable_exp _ _) hσ ω)
  have hI20 : 0 ≤ I2 := integral_nonneg fun ω => mul_nonneg (sq_nonneg _)
    (gramDensEps_nonneg _ (fun ω => (Real.exp_pos _).le) (P.integrable_exp _ _) hσ ω)
  have hηi : 0 < 1 + η⁻¹ := by positivity
  have hB : (1 + η) * I1 + (1 + η⁻¹) * (P.Cℓ * t) ^ 2 * I2 ≤
      (1 + η) * (K1 * Lg) + (1 + η⁻¹) * P.Cℓ ^ 2 * M ^ 2 * K2 := by
    have hK2 : 0 ≤ K2 := by simp only [K2]; positivity
    have h0 : 0 ≤ (1 + η⁻¹) * P.Cℓ ^ 2 := by positivity
    have e1 : (1 + η⁻¹) * (P.Cℓ * t) ^ 2 * I2 ≤ (1 + η⁻¹) * P.Cℓ ^ 2 * (t ^ 2 * (K2 * Lg)) := by
      calc (1 + η⁻¹) * (P.Cℓ * t) ^ 2 * I2 = ((1 + η⁻¹) * P.Cℓ ^ 2 * t ^ 2) * I2 := by ring
        _ ≤ ((1 + η⁻¹) * P.Cℓ ^ 2 * t ^ 2) * (K2 * Lg) :=
          mul_le_mul_of_nonneg_left hI2 (by positivity)
        _ = _ := by ring
    have e2 : (1 + η⁻¹) * P.Cℓ ^ 2 * (t ^ 2 * (K2 * Lg)) ≤ (1 + η⁻¹) * P.Cℓ ^ 2 * M ^ 2 * K2 := by
      have : t ^ 2 * (K2 * Lg) ≤ M ^ 2 * K2 := by
        calc t ^ 2 * (K2 * Lg) = (t ^ 2 * Lg) * K2 := by ring
          _ ≤ M ^ 2 * K2 := mul_le_mul_of_nonneg_right ht2 hK2
      calc (1 + η⁻¹) * P.Cℓ ^ 2 * (t ^ 2 * (K2 * Lg)) ≤ (1 + η⁻¹) * P.Cℓ ^ 2 * (M ^ 2 * K2) :=
            mul_le_mul_of_nonneg_left this h0
        _ = _ := by ring
    have e3 : (1 + η) * I1 ≤ (1 + η) * (K1 * Lg) := mul_le_mul_of_nonneg_left hI1 (by linarith)
    linarith
  have hBpos : 0 ≤ (1 + η) * I1 + (1 + η⁻¹) * (P.Cℓ * t) ^ 2 * I2 := by positivity
  have hT : Tr ≤ (1 + η) * ((1 + η) * (K1 * Lg) + (1 + η⁻¹) * P.Cℓ ^ 2 * M ^ 2 * K2) :=
    hmain.trans (mul_le_mul hexp hB hBpos (by linarith))
  have hK1 : (1 + η) ^ 2 * K1 ≤ (1 + ε) * κ2 := by
    have hK1e : K1 = κ2 + η * (c1 + 1) := by simp only [K1]; rw [hκ2]; ring
    rw [hK1e]
    have hηη : η * η ≤ η := by
      have := mul_le_mul_of_nonneg_left hη1 hη.le; rwa [mul_one] at this
    have h3 : (1 + η) ^ 2 ≤ 1 + 3 * η := by
      calc (1 + η) ^ 2 = 1 + 2 * η + η * η := by ring
        _ ≤ 1 + 3 * η := by linarith
    have hpos : 0 ≤ κ2 + η * (c1 + 1) := by positivity
    have h5 : η * η * (c1 + 1) ≤ η * (c1 + 1) := mul_le_mul_of_nonneg_right hηη (by linarith)
    calc (1 + η) ^ 2 * (κ2 + η * (c1 + 1)) ≤ (1 + 3 * η) * (κ2 + η * (c1 + 1)) :=
          mul_le_mul_of_nonneg_right h3 hpos
      _ = κ2 + η * (c1 + 1) + 3 * (η * κ2) + 3 * (η * η * (c1 + 1)) := by ring
      _ ≤ κ2 + η * (c1 + 1) + 3 * (η * κ2) + 3 * (η * (c1 + 1)) := by linarith
      _ = κ2 + η * (4 * (κ2 + c1 + 1)) - η * κ2 := by ring
      _ ≤ κ2 + η * (4 * (κ2 + c1 + 1)) := by linarith [mul_nonneg hη.le hκ2pos.le]
      _ ≤ κ2 + ε * κ2 := by linarith
      _ = (1 + ε) * κ2 := by ring
  have hfin : (1 / 2) * Tr ≤ (1 / 2) * ((1 + η) ^ 2 * K1 * Lg) + C := by
    calc (1 / 2) * Tr ≤ (1 / 2) * ((1 + η) * ((1 + η) * (K1 * Lg) + (1 + η⁻¹) * P.Cℓ ^ 2 * M ^ 2 * K2)) := by
          linarith
      _ = _ := by rw [hCdef]; ring
  calc (1 / 2) * Tr ≤ (1 / 2) * ((1 + η) ^ 2 * K1 * Lg) + C := hfin
    _ ≤ (1 / 2) * ((1 + ε) * κ2 * Lg) + C := by
        have := mul_le_mul_of_nonneg_right hK1 hLgpos.le
        linarith
    _ = (1 + ε) * (κ2 / 2) * Lg + C := by ring

end MLEJets.Bridge.P1ScoreFamily
