import MLEJets.Bridge.BoundsSRates_56a
import MLEJets.Bridge.SubmodelBound_56a

/-!
# `cor:boundsS`: setting, the bound `N(0,Γ⁻¹)`, and the raw errors of `τ` and `β`

* `AssLanS_56a`: the hypotheses of `thm:lanS` (Assumptions E–G and the grid);
* `boundsS_header_56a`: the convolution and minimax bounds for `Δ_h⁻¹(T_h − ϑ₀ᶜ)`;
* `raw_errors_56a`: the raw errors `τ̂ − τ₀`, `β̂ − β₀` of an estimator attaining the bound.

No `sorry`, no `axiom`.
-/

noncomputable section

set_option autoImplicit false

namespace MLEJets.Bridge

open Real Set MeasureTheory Filter Topology Matrix ProbabilityTheory GaussianLean GaussianLean.Skeleton
open GaussianLean.Poisson MLEJets.Partials19b AsymptoticStats GaussianLean.TaperGrid GaussianLean.Density
open scoped ENNReal InnerProductSpace

set_option linter.unusedSectionVars false

variable {p d : ℕ}

/-- **The hypotheses of `thm:lanS`**: Assumptions E, F (`log f_ϑ(ω) = L ϑ ω`, `ϑ = (τ,θ,β)`, `U` an open convex
neighbourhood of `ϑ₀ = x₀`, `f = e^τ g_{θ,β}`), the grid `G_h = D ∩ hℤ^d = {h m_j : j ≤ n}` (`h → 0`, `D` bounded with
null boundary), and Assumption G with `Δ_h = diag(Ĩ_h)^{-1/2}` (`centDelta`) and limit `Γ`. -/
structure AssLanS_56a (L : Jet p → (Fin d → ℝ) → ℝ) (x₀ : Jet p) (U : Set (Jet p)) (γ : Fin p → ℝ)
    (Dd : Set (EuclideanSpace ℝ (Fin d))) (N : ℕ → ℕ) (h : ℕ → ℝ) (m : ∀ n, Fin (N n) → (Fin d → ℤ))
    (Γ : Matrix (Fin (p + 2)) (Fin (p + 2)) ℝ) : Prop where
  /-- Assumption E -/
  E : AssE L x₀ U
  /-- Assumption F -/
  F : AssF L x₀ U γ
  /-- `τ` is the log-scale: `f_ϑ = e^τ g_{θ,β}` -/
  logScale : ∀ x ω, L x ω = x.1 + L (0, x.2) ω
  isOpen : IsOpen U
  convex : Convex ℝ U
  mem : x₀ ∈ U
  dim : 1 ≤ d
  h_pos : ∀ n, 0 < h n
  h_le : ∀ n, h n ≤ 1
  h_lim : Tendsto h atTop (𝓝 0)
  inj : ∀ n, Function.Injective (m n)
  D_meas : MeasurableSet Dd
  D_bdd : Bornology.IsBounded Dd
  D_pos : 0 < (volume (closure Dd)).toReal
  D_null : volume (frontier Dd) = 0
  /-- the data points are exactly the points of `hℤ^d` in `D` -/
  grid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k
  /-- Assumption G, first part: `∫_{C_h}(M^h_a)² ≤ C Ĩ_{h,aa}` -/
  growth : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (h n) 0, centEnv γ (h n) a ω ^ 2 ≤
      C * ((volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
        ∫ ω in gridCube (d := d) (h n) 0, centSym L x₀ (h n) a ω * centSym L x₀ (h n) a ω)
  /-- Assumption G, second part: `Δ_hĨ_hΔ_h → Γ` -/
  limit : Tendsto (fun n => P3norm (fun a => centDelta Dd L x₀ h n a)
      (p3JmatS h (fun n a => centSym L x₀ (h n) a) ((volume (closure Dd)).toReal / (2 * π) ^ d) n)) atTop (𝓝 Γ)
  posDef : Γ.PosDef

/-- The law `N(0,Σ_h(x))` of the grid data at the raw jet parameter `x = (τ,θ,β)`. -/
def jetLaw_56a {N : ℕ → ℕ} (L : Jet p → (Fin d → ℝ) → ℝ) (h : ℕ → ℝ) (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (n : ℕ)
    (x : Jet p) : Measure (EuclideanSpace ℝ (Fin (N n))) :=
  multivariateGaussian 0 (gridSig_56a h m (fun ω => Real.exp (L x ω)) n)

instance {N : ℕ → ℕ} (L : Jet p → (Fin d → ℝ) → ℝ) (h : ℕ → ℝ) (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (n : ℕ)
    (x : Jet p) : IsProbabilityMeasure (jetLaw_56a L h m n x) := by
  unfold jetLaw_56a; infer_instance

/-- `Δ_h⁻¹(x^c − ϑ₀ᶜ)` for the raw jet `x = (τ,θ,β)`: `τ^c = τ − 2(β−β₀)log(1/h)`. -/
def centErr_56a (x₀ : Jet p) (h : ℕ → ℝ) (Δ : ℕ → Fin (p + 2) → ℝ) (n : ℕ) (x : Jet p) : P3Vec (p + 2) :=
  WithLp.toLp 2 fun a => ((ofJet (x.1 - 2 * (x.2.2 - x₀.2.2) * Real.log (1 / h n), x.2.1, x.2.2) : P3Vec (p + 2)) a -
    ofJet x₀ a) / Δ n a

lemma centErr_tau_56a (x₀ : Jet p) (h : ℕ → ℝ) (Δ : ℕ → Fin (p + 2) → ℝ) (n : ℕ) (x : Jet p) :
    centErr_56a x₀ h Δ n x 0 = (x.1 - x₀.1 - 2 * (x.2.2 - x₀.2.2) * Real.log (1 / h n)) / Δ n 0 := by
  show (_ - _) / _ = _
  congr 1
  simp only [ofJet, Fin.cons_zero]
  ring

lemma centErr_beta_56a (x₀ : Jet p) (h : ℕ → ℝ) (Δ : ℕ → Fin (p + 2) → ℝ) (n : ℕ) (x : Jet p) :
    centErr_56a x₀ h Δ n x (Fin.last (p + 1)) = (x.2.2 - x₀.2.2) / Δ n (Fin.last (p + 1)) := by
  show (_ - _) / _ = _
  congr 1
  simp only [ofJet, ← Fin.succ_last, Fin.cons_succ, Fin.snoc_last]

/-- `centErr` inverts `jetPt`: the local parameter of `ϑ(u)` is `u`. -/
lemma centErr_jetPt_56a (x₀ : Jet p) (h : ℕ → ℝ) {Δ : ℕ → Fin (p + 2) → ℝ} (n : ℕ) (hΔ : ∀ a, 0 < Δ n a)
    (u : P3Vec (p + 2)) : centErr_56a x₀ h Δ n (jetPt_56a x₀ h Δ n u) = u := by
  ext a
  show (_ - _) / _ = _
  rw [div_eq_iff (hΔ a).ne']
  refine Fin.cases ?_ (fun b => Fin.lastCases ?_ (fun j => ?_) b) a
  · simp [jetPt_56a, cent, jetOf, ofJet]
    ring
  · simp [jetPt_56a, cent, jetOf, ofJet]
    ring
  · simp [jetPt_56a, cent, jetOf, ofJet]
    ring

variable {L : Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    {Dd : Set (EuclideanSpace ℝ (Fin d))} {N : ℕ → ℕ} {h : ℕ → ℝ} {m : ∀ n, Fin (N n) → (Fin d → ℤ)}
    {Γ : Matrix (Fin (p + 2)) (Fin (p + 2)) ℝ}

/-- The covariance at the local parameter `u` (dummy nuisance). -/
abbrev sigL_56a (L : Jet p → (Fin d → ℝ) → ℝ) (x₀ : Jet p) (Dd : Set (EuclideanSpace ℝ (Fin d))) {N : ℕ → ℕ} (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) : ∀ n, P3Vec (p + 2) → P3Vec 0 → Matrix (Fin (N n)) (Fin (N n)) ℝ :=
  trueSigS_56a (fun _ : P3Vec 0 => L) x₀ h m (centDelta Dd L x₀ h)

namespace AssLanS_56a

variable (H : AssLanS_56a L x₀ U γ Dd N h m Γ)

include H

theorem delta_pos (n : ℕ) (a : Fin (p + 2)) : 0 < centDelta Dd L x₀ h n a :=
  centDelta_pos H.F H.dim H.h_pos H.h_le H.D_pos H.growth n a

theorem jetPt_zero (n : ℕ) : jetPt_56a x₀ h (centDelta Dd L x₀ h) n 0 = x₀ := by
  have h0 : (WithLp.toLp 2 fun b => centDelta Dd L x₀ h n b * (0 : P3Vec (p + 2)) b : P3Vec (p + 2)) = 0 := by
    ext b; simp
  unfold jetPt_56a
  rw [h0, add_zero]
  simp [cent]

set_option maxHeartbeats 1600000 in
/-- The bounds in the submodels `u = B_nw`. -/
theorem submodel {k : ℕ} {B : ℕ → Matrix (Fin (p + 2)) (Fin k) ℝ} {B0 : Matrix (Fin (p + 2)) (Fin k) ℝ}
    (hB : Tendsto B atTop (𝓝 B0)) (hpd : (B0ᵀ * Γ * B0).PosDef) :
    Bounds_56a (fun n => tLaw_56a (sigL_56a L x₀ Dd h m) n 0 0)
      (fun (w : EuclideanSpace ℝ (Fin k)) n => tLaw_56a (sigL_56a L x₀ Dd h m) n (WithLp.toLp 2 (B n *ᵥ w.ofLp)) 0)
      (B0ᵀ * Γ * B0) := by
  obtain ⟨h1, A, h2⟩ := unknown_facts_56a (assHS_of_EF_56a H.E H.F H.logScale) H.isOpen H.convex H.mem H.dim N h m
    H.h_pos H.h_le H.inj H.h_lim H.D_meas H.D_bdd H.D_pos H.D_null H.grid H.growth H.limit H.posDef
  exact P3CovData.submodel_bound_56a h1 h2 rfl hB hpd

theorem gamma_tau : Γ 0 0 = 1 := by
  have h1 := ((continuous_id.matrix_elem (0 : Fin (p + 2)) 0).tendsto _).comp H.limit
  refine tendsto_nhds_unique h1 (tendsto_const_nhds.congr fun n => ?_)
  show 1 = P3norm _ _ 0 0
  rw [P3norm_apply]
  have h2 := centDelta_tau_sq_56a H.E (assF_diff_56a H.F H.isOpen H.mem) H.logScale H.h_pos H.D_pos n
  have hn := H.h_pos n
  have hV := H.D_pos
  have hp := pi_pos
  simp only [p3JmatS, Matrix.of_apply, centSym_tau_56a H.E (assF_diff_56a H.F H.isOpen H.mem) H.logScale hn, mul_one]
  rw [setIntegral_const, smul_eq_mul, mul_one, measureReal_def, volume_gridCube_zero hn, mul_right_comm, ← pow_two, h2,
    div_pow]
  field_simp

set_option maxHeartbeats 1600000 in
/-- `n h^d → |D|` and `n Δ_ττ² → 2`. -/
theorem count : Tendsto (fun n => (N n : ℝ) * h n ^ d) atTop (𝓝 (volume (closure Dd)).toReal) ∧
    Tendsto (fun n => (N n : ℝ) * centDelta Dd L x₀ h n 0 ^ 2) atTop (𝓝 2) := by
  obtain ⟨h1, A, h2⟩ := unknown_facts_56a (assHS_of_EF_56a H.E H.F H.logScale) H.isOpen H.convex H.mem H.dim N h m
    H.h_pos H.h_le H.inj H.h_lim H.D_meas H.D_bdd H.D_pos H.D_null H.grid H.growth H.limit H.posDef
  have h3 := logscale_info_56a h1 h2 (η := 0) rfl (0 : Fin (p + 2)) (fun n t => by
    have e1 : jetPt_56a x₀ h (centDelta Dd L x₀ h) n (t • EuclideanSpace.single 0 1) =
        (x₀.1 + centDelta Dd L x₀ h n 0 * t, x₀.2) := by
      simp [jetPt_56a, cent, jetOf, ofJet, ← Fin.succ_last, Fin.succ_ne_zero]
    show gridSig_56a h m (fun ω => Real.exp (L (jetPt_56a x₀ h (centDelta Dd L x₀ h) n (t • EuclideanSpace.single 0 1)) ω)) n =
      Real.exp (centDelta Dd L x₀ h n 0 * t) • gridSig_56a h m (fun ω => Real.exp (L (jetPt_56a x₀ h (centDelta Dd L x₀ h) n 0) ω)) n
    rw [e1, H.jetPt_zero]
    unfold gridSig_56a
    rw [← specCov_const_mul]
    congr 1
    funext ω
    show Real.exp (L (x₀.1 + centDelta Dd L x₀ h n 0 * t, x₀.2) _) = _ * Real.exp (L x₀ _)
    rw [H.logScale (x₀.1 + _, x₀.2), H.logScale x₀, ← Real.exp_add]
    congr 1
    ring)
  have h4 : Tendsto (fun n => (N n : ℝ) * centDelta Dd L x₀ h n 0 ^ 2) atTop (𝓝 2) := by
    have h5 := h3.const_mul 2
    rw [H.gamma_tau, mul_one] at h5
    refine h5.congr fun n => ?_
    show 2 * (centDelta Dd L x₀ h n 0 ^ 2 * (N n : ℝ) / 2) = _
    ring
  refine ⟨?_, h4⟩
  have h5 := h4.mul_const ((volume (closure Dd)).toReal / 2)
  have hV := H.D_pos
  rw [mul_div_cancel₀ _ two_ne_zero] at h5
  refine h5.congr fun n => ?_
  rw [centDelta_tau_sq_56a H.E (assF_diff_56a H.F H.isOpen H.mem) H.logScale H.h_pos H.D_pos n]
  field_simp

/-- `n^{-1/2}`-rates: `h^{d/2}log(1/h)/(n^{-1/2}log n) → |D|^{1/2}/d`. -/
theorem order_n : Tendsto (fun n => h n ^ ((d : ℝ) / 2) * Real.log (1 / h n) / ((N n : ℝ) ^ (-(1 : ℝ) / 2) * Real.log (N n)))
    atTop (𝓝 ((volume (closure Dd)).toReal ^ ((1 : ℝ) / 2) * (1 / d))) := by
  have h1 := H.count.1.rpow_const (p := (1 : ℝ) / 2) (Or.inl H.D_pos.ne')
  have h2 := log_count_56a H.dim H.h_pos H.h_lim H.D_pos H.count.1
  refine (h1.mul h2).congr fun n => ?_
  have hn := H.h_pos n
  have hN : (0 : ℝ) ≤ N n := Nat.cast_nonneg _
  have e1 : ((N n : ℝ) * h n ^ d) ^ ((1 : ℝ) / 2) = (N n : ℝ) ^ ((1 : ℝ) / 2) * h n ^ ((d : ℝ) / 2) := by
    rw [Real.mul_rpow hN (by positivity), ← Real.rpow_natCast (h n), ← Real.rpow_mul hn.le]
    congr 2
    ring
  have e2 : (N n : ℝ) ^ (-(1 : ℝ) / 2) = ((N n : ℝ) ^ ((1 : ℝ) / 2))⁻¹ := by
    rw [neg_div, Real.rpow_neg hN]
  rw [e1, e2]
  generalize (N n : ℝ) ^ ((1 : ℝ) / 2) = s
  rw [div_mul_eq_div_div, div_inv_eq_mul]
  ring

/-- `n(log n)²δ_n² → d²/2` for `δ_n = Δ_ττ/(2log(1/h))`. -/
theorem order_beta : Tendsto (fun n => (N n : ℝ) * Real.log (N n) ^ 2 *
    (centDelta Dd L x₀ h n 0 / (2 * Real.log (1 / h n))) ^ 2) atTop (𝓝 ((d : ℝ) ^ 2 / 2)) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast H.dim
  have h2 := (log_count_56a H.dim H.h_pos H.h_lim H.D_pos H.count.1).inv₀ (by positivity)
  have h3 := (H.count.2.mul (h2.pow 2)).div_const 4
  have e : 2 * ((1 : ℝ) / d)⁻¹ ^ 2 / 4 = (d : ℝ) ^ 2 / 2 := by rw [one_div, inv_inv]; ring
  rw [e] at h3
  refine h3.congr fun n => ?_
  rw [inv_div, div_pow, div_pow, mul_pow]
  ring

/-- `Δ_ττ/Δ_ββ` is bounded. -/
theorem ratio_bdd : ∃ K : ℝ, ∀ n, |centDelta Dd L x₀ h n 0 / centDelta Dd L x₀ h n (Fin.last (p + 1))| ≤ K := by
  obtain ⟨c, C, hc, hC, hb⟩ := centDelta_beta_bounds_56a H.E H.F H.isOpen H.mem H.logScale H.dim H.h_pos H.h_le
    H.D_pos H.growth
  have hV := H.D_pos
  set V := (volume (closure Dd)).toReal
  refine ⟨√(2 / V) / c, fun n => ?_⟩
  have h0 := H.delta_pos n 0
  have h1 := H.delta_pos n (Fin.last (p + 1))
  have hn := H.h_pos n
  have hr : 0 < h n ^ ((d : ℝ) / 2) := Real.rpow_pos_of_pos hn _
  have h2 : centDelta Dd L x₀ h n 0 = √(2 / V) * h n ^ ((d : ℝ) / 2) := by
    rw [← Real.sqrt_sq h0.le, centDelta_tau_sq_56a H.E (assF_diff_56a H.F H.isOpen H.mem) H.logScale H.h_pos H.D_pos n,
      mul_div_right_comm, Real.sqrt_mul (by positivity)]
    congr 1
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hn.le]
    congr 1
    ring
  rw [abs_of_pos (div_pos h0 h1), div_le_div_iff₀ h1 hc, h2, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
  rw [mul_comm]
  exact (hb n).1

end AssLanS_56a

/-! ### Raw errors: the abstract statement -/

section RawAbs

variable {q : ℕ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]

/-- The coordinates of a Gaussian limit. -/
theorem coord_lim_56a {T : ∀ n, Ω n → EuclideanSpace ℝ (Fin q)} {G : Matrix (Fin q) (Fin q) ℝ} (hG : G.PosSemidef)
    (hT : TendstoInDistribution T atTop id P (multivariateGaussian 0 G)) (i : Fin q) :
    TendstoInDistribution (fun n y => T n y i) atTop id P (gaussianReal 0 (G i i).toNNReal) := by
  have hc : Continuous fun x : EuclideanSpace ℝ (Fin q) => x i := by fun_prop
  have h1 := hT.continuous_comp hc
  refine ⟨h1.forall_aemeasurable, aemeasurable_id, ?_⟩
  have h2 := h1.tendsto
  have e : (((multivariateGaussian 0 G).map ((fun x : EuclideanSpace ℝ (Fin q) => x i) ∘ id)).toProbabilityMeasure) =
      (((gaussianReal 0 (G i i).toNNReal).map id).toProbabilityMeasure) := by
    apply Subtype.ext
    show Measure.map (fun x : EuclideanSpace ℝ (Fin q) => x i) _ = Measure.map id _
    rw [Measure.map_id]
    simpa using (measurePreserving_eval_multivariateGaussian (μ := 0) hG (i := i)).map_eq
  rw [← e]
  exact h2

/-- With `X = a_nT_0 + 2ℓ_nb_nT_j`, `ℓ_n → ∞` and `a_n/b_n` bounded: `X/(2ℓ_nb_n) − T_j → 0` in probability, `X/(2ℓ_nb_n)`
has the limit law of `T_j`, and the pair converges to `(W,W)`. -/
theorem raw_abs_56a {T : ∀ n, Ω n → EuclideanSpace ℝ (Fin q)} {G : Matrix (Fin q) (Fin q) ℝ} (hG : G.PosSemidef)
    (hT : TendstoInDistribution T atTop id P (multivariateGaussian 0 G)) (i j : Fin q) {a b ℓ : ℕ → ℝ}
    (hℓ : Tendsto ℓ atTop atTop) (hb : ∀ n, 0 < b n) (hab : ∃ K, ∀ n, |a n / b n| ≤ K) :
    ConvP P (fun n y => (a n * T n y i + 2 * ℓ n * (b n * T n y j)) / (2 * ℓ n * b n) - T n y j) ∧
    TendstoInDistribution (fun n y => (a n * T n y i + 2 * ℓ n * (b n * T n y j)) / (2 * ℓ n * b n)) atTop id P
      (gaussianReal 0 (G j j).toNNReal) ∧
    TendstoInDistribution (fun n y => (WithLp.toLp 2 ![(a n * T n y i + 2 * ℓ n * (b n * T n y j)) / (2 * ℓ n * b n),
      T n y j] : EuclideanSpace ℝ (Fin 2))) atTop (fun w : ℝ => WithLp.toLp 2 ![w, w]) P
      (gaussianReal 0 (G j j).toNNReal) := by
  obtain ⟨K, hK⟩ := hab
  have hi := coord_lim_56a hG hT i
  have hj := coord_lim_56a hG hT j
  have hz : Tendsto (fun n => a n / b n / (2 * ℓ n)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => K / (2 * ℓ n)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (hℓ.const_mul_atTop two_pos)
    refine squeeze_zero_norm' ?_ h1
    filter_upwards [hℓ.eventually_gt_atTop 0] with n hn
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < 2 * ℓ n)]
    exact div_le_div_of_nonneg_right (hK n) (by positivity)
  have h1 : ConvP P (fun n y => (a n * T n y i + 2 * ℓ n * (b n * T n y j)) / (2 * ℓ n * b n) - T n y j) := by
    refine ((ConvP.of_tendsto (P := P) hz).mul_bddP (bddP_of_tendstoInDistribution hi)).congr_abs ?_
    filter_upwards [hℓ.eventually_gt_atTop 0] with n hn
    refine ae_of_all _ fun y => ?_
    have := hb n
    congr 1
    field_simp
    ring
  have hm : ∀ n, AEMeasurable (fun y => (a n * T n y i + 2 * ℓ n * (b n * T n y j)) / (2 * ℓ n * b n)) (P n) := fun n =>
    (((hi.forall_aemeasurable n).const_mul _).add (((hj.forall_aemeasurable n).const_mul _).const_mul _)).div_const _
  refine ⟨h1, tendstoInDistribution_of_convP_sub hj hm h1, ?_⟩
  have hc : Continuous fun w : ℝ => (WithLp.toLp 2 ![w, w] : EuclideanSpace ℝ (Fin 2)) :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => by fin_cases k <;> simpa using continuous_id')
  have h2 := hj.continuous_comp hc
  refine tendstoInDistribution_of_convP_norm_sub h2 (fun n => ?_) ?_
  · refine (WithLp.measurable_toLp 2 _).comp_aemeasurable (aemeasurable_pi_iff.2 fun k => ?_)
    fin_cases k
    · exact hm n
    · exact hj.forall_aemeasurable n
  · refine h1.abs.congr_abs (Eventually.of_forall fun n => ae_of_all _ fun y => ?_)
    rw [abs_abs, abs_norm]
    show ‖(WithLp.toLp 2 ![_, _] : EuclideanSpace ℝ (Fin 2)) - WithLp.toLp 2 ![T n y j, T n y j]‖ = _
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [Real.sqrt_sq_eq_abs]

end RawAbs

end MLEJets.Bridge
