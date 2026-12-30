import MLEJets.Bridge.CorAdaptivePaper_56a
import MLEJets.Bridge.GridCentNearSymb
import GaussianLean.Lattice.LogEnvelopeIntegrals

/-!
# Rates of the norming `Δ_h` with unknown smoothness (`cor:boundsS`)

* `assHS_of_EF_56a`: Assumptions E–F without nuisance are `AssHS` for the constant family over `P3Vec 0`;
* `centDelta_tau_sq_56a`: `Δ_ττ² = 2h^d/|D|`; `centDelta_beta_bounds_56a`: `c h^{d/2} ≤ Δ_ββ ≤ C h^{d/2}`;
* `grid_count_56a`: `n h^d → |D|`; `log_count_56a`: `log(1/h)/log n → 1/d`.

No `sorry`, no `axiom`.
-/

noncomputable section

set_option autoImplicit false

namespace MLEJets.Bridge

open Real Set MeasureTheory Filter Topology Matrix ProbabilityTheory GaussianLean GaussianLean.Skeleton
open GaussianLean.Poisson MLEJets.Partials19b AsymptoticStats GaussianLean.TaperGrid
open scoped ENNReal

set_option linter.unusedSectionVars false

variable {p q r d : ℕ}

local notation "EE" => EuclideanSpace ℝ (Fin d)

variable {L : Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}

/-- Assumptions E–F (no nuisance) as `AssHS` for the constant family. -/
theorem assHS_of_EF_56a (hE : AssE L x₀ U) (hF : AssF L x₀ U γ) (hLS : ∀ x ω, L x ω = x.1 + L (0, x.2) ω) :
    AssHS (fun _ : P3Vec 0 => L) x₀ U γ {0} univ 0 ((d : ℝ) / 2 + 1) 0 (fun _ _ _ => 0) (fun _ _ _ _ => 0) where
  isOpen := isOpen_univ
  convex := convex_univ
  H_compact := isCompact_singleton
  H_sub := subset_univ _
  η0_mem := rfl
  γ'_gt := by linarith
  CN_nonneg := le_rfl
  C2 ω := (hF.smooth ω).comp contDiffOn_fst (fun z hz => hz.1)
  hasDeriv_L x _ e _ ω := hasFDerivAt_const _ _
  hasDeriv_pd x _ e _ v ω := hasFDerivAt_const _ _
  bd_L _ _ _ _ _ := by simp
  bd_tau _ _ _ _ _ := by simp
  bd_th _ _ _ _ _ _ := by simp
  bd_be _ _ _ _ _ := by simp
  E _ _ := hE
  F _ _ := hF
  logScale _ _ x ω := hLS x ω

lemma centSym_tau_56a (hE : AssE L x₀ U) (hd0 : ∀ ω, DifferentiableAt ℝ (fun y => L y ω) x₀) (hLS : ∀ x ω, L x ω = x.1 + L (0, x.2) ω) {h : ℝ} (hh : 0 < h)
    (ω : Fin d → ℝ) : centSym L x₀ h 0 ω = 1 := by
  obtain ⟨c, C, hc, hC, hb⟩ := assE_sup hE
  have hs : (d : ℝ) < 2 * x₀.2.2 := by linarith [hE.decay]
  have hpos : 0 < foldSum h (fun η => Real.exp (L x₀ η)) ω :=
    foldSum_pos_of_pos (fun η => Real.exp_pos _) (fun η => (hb η).2) hs hh ω
  unfold centSym
  simp_rw [pd_centLin_tau (hd0 _) hLS, mul_one]
  exact div_self hpos.ne'

lemma centDelta_tau_sq_56a (hE : AssE L x₀ U) (hd0 : ∀ ω, DifferentiableAt ℝ (fun y => L y ω) x₀) (hLS : ∀ x ω, L x ω = x.1 + L (0, x.2) ω) {h : ℕ → ℝ}
    (hh : ∀ n, 0 < h n) {Dd : Set EE} (hDd0 : 0 < (volume (closure Dd)).toReal) (n : ℕ) :
    centDelta Dd L x₀ h n 0 ^ 2 = 2 * h n ^ d / (volume (closure Dd)).toReal := by
  have hp := pi_pos
  have hn := hh n
  unfold centDelta
  simp only [centSym_tau_56a hE hd0 hLS hn, mul_one]
  rw [setIntegral_const, smul_eq_mul, mul_one, measureReal_def, volume_gridCube_zero hn, ← Real.rpow_natCast,
    ← Real.rpow_mul (by positivity), show (-(1 : ℝ) / 2 * ((2 : ℕ) : ℝ)) = -1 by norm_num, Real.rpow_neg_one, div_pow]
  field_simp

lemma assF_diff_56a (hF : AssF L x₀ U γ) (hU : IsOpen U) (hx₀ : x₀ ∈ U) (ω : Fin d → ℝ) :
    DifferentiableAt ℝ (fun y => L y ω) x₀ :=
  ((hF.smooth ω).contDiffAt (hU.mem_nhds hx₀)).differentiableAt (by norm_num)

/-- `∫_{C_h} Λ̄_h² ≤ C h^{-d}` (`lem:intS`). -/
lemma integral_LambdaBar_sq_le_56a (hd : 1 ≤ d) : ∃ C : ℝ, 0 < C ∧ ∀ h : ℝ, 0 < h → h ≤ 1 →
    ∫ ω in gridCube (d := d) h 0, LambdaBar h (dualLattice h) ω ^ 2 ≤ C * (h ^ d)⁻¹ := by
  refine ⟨|intSConst (volume : Measure (Fin d → ℝ)) π| + 1, by positivity, fun h hh hh1 => ?_⟩
  have hp := pi_pos
  have hr : 0 ≤ (1 - 0) * π / h := by rw [sub_zero, one_mul]; positivity
  have hS : gridCube (d := d) h 0 = Metric.closedBall (0 : Fin d → ℝ) (π / h) := by
    ext ω
    rw [mem_gridCube hr, mem_closedBall_zero_iff, sub_zero, one_mul]
  have h1 := (intS_one (volume : Measure (Fin d → ℝ)) (by simpa using hd) hp hh hh1
    (gridCube_measurable (d := d) h 0) hS.ge hS.le).2
  rw [Module.finrank_fin_fun] at h1
  have h2 : ∫ ω in gridCube (d := d) h 0, LambdaBar h (dualLattice h) ω ^ 2 = ∫ ω in gridCube (d := d) h 0, lamE h ω ^ 2 := by
    refine setIntegral_congr_fun (gridCube_measurable h 0) fun ω hω => ?_
    have h3 : ‖ω‖ ≤ π / h := by rw [hS] at hω; exact mem_closedBall_zero_iff.1 hω
    show LambdaBar h (dualLattice h) ω ^ 2 = lamE h ω ^ 2
    rw [LambdaBar_eq_lamH hh h3]
    rfl
  rw [h2]
  refine h1.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  linarith [le_abs_self (intSConst (volume : Measure (Fin d → ℝ)) π)]

/-- **`Δ_ββ ≍ h^{d/2}`**. -/
theorem centDelta_beta_bounds_56a (hE : AssE L x₀ U) (hF : AssF L x₀ U γ) (hU : IsOpen U) (hx₀ : x₀ ∈ U)
    (hLS : ∀ x ω, L x ω = x.1 + L (0, x.2) ω) (hd : 1 ≤ d) {h : ℕ → ℝ} (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    {Dd : Set EE} (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hG : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (h n) 0, centEnv γ (h n) a ω ^ 2 ≤
      C * ((volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
        ∫ ω in gridCube (d := d) (h n) 0, centSym L x₀ (h n) a ω * centSym L x₀ (h n) a ω)) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n, c * h n ^ ((d : ℝ) / 2) ≤ centDelta Dd L x₀ h n (Fin.last (p + 1)) ∧
      centDelta Dd L x₀ h n (Fin.last (p + 1)) ≤ C * h n ^ ((d : ℝ) / 2) := by
  have hpos := centDelta_pos hF hd hh hh1 hDd0 hG
  obtain ⟨CG, hCG⟩ := hG
  obtain ⟨K, hK, hKb⟩ := centSym_bounds hE hF hU hx₀ hLS
  obtain ⟨C1, hC1, hI⟩ := integral_LambdaBar_sq_le_56a (d := d) hd
  have hp := pi_pos
  set V := (volume (closure Dd)).toReal
  set b : Fin (p + 2) := Fin.last (p + 1)
  have hb : b = Fin.succ (Fin.last p) := rfl
  set J : ℕ → ℝ := fun n => V / (2 * π) ^ d / 2 *
    ∫ ω in gridCube (d := d) (h n) 0, centSym L x₀ (h n) b ω * centSym L x₀ (h n) b ω with hJ
  have hJpos : ∀ n, 0 < J n := fun n =>
    centJ_pos (fun j => (hF.order j).1) hd (hh n) (hh1 n) (div_pos hDd0 (pow_pos (by positivity) _)) b (hCG n b)
  have hΔ : ∀ n, centDelta Dd L x₀ h n b ^ 2 = (J n)⁻¹ := fun n => by
    show (J n ^ (-(1 : ℝ) / 2)) ^ 2 = _
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hJpos n).le, show (-(1 : ℝ) / 2 * ((2 : ℕ) : ℝ)) = -1 by norm_num,
      Real.rpow_neg_one]
  have hs : ∀ n, √(h n ^ d) = h n ^ ((d : ℝ) / 2) := fun n => by
    rw [Real.sqrt_eq_rpow, ← rpow_natCast, ← rpow_mul (hh n).le]; ring_nf
  -- upper bound of the information
  set C2 := V / (2 * π) ^ d / 2 * (K ^ 2 * C1) + 1
  have hC2 : 0 < C2 := by positivity
  have hJle : ∀ n, J n ≤ C2 * (h n ^ d)⁻¹ := fun n => by
    have h1 : ∫ ω in gridCube (d := d) (h n) 0, centSym L x₀ (h n) b ω * centSym L x₀ (h n) b ω ≤
        ∫ ω in gridCube (d := d) (h n) 0, K ^ 2 * LambdaBar (h n) (dualLattice (h n)) ω ^ 2 := by
      refine integral_mono_of_nonneg (Eventually.of_forall fun ω => mul_self_nonneg _)
        (integrableOn_gridCube (((continuous_LambdaBar (hh n) _).pow 2).const_mul _) (h n) 0)
        (Eventually.of_forall fun ω => ?_)
      have h2 := (hKb (h n) (hh n) (hh1 n) b ω).1
      rw [hb, centEnv_beta] at h2
      have h3 := mul_self_le_mul_self (abs_nonneg _) h2
      rw [abs_mul_abs_self] at h3
      show centSym L x₀ (h n) b ω * centSym L x₀ (h n) b ω ≤ _
      calc _ ≤ _ := h3
        _ = _ := by ring
    rw [integral_const_mul] at h1
    have h4 := h1.trans (mul_le_mul_of_nonneg_left (hI (h n) (hh n) (hh1 n)) (sq_nonneg K))
    have h5 : (0 : ℝ) ≤ (h n ^ d)⁻¹ := by have := hh n; positivity
    calc J n ≤ V / (2 * π) ^ d / 2 * (K ^ 2 * (C1 * (h n ^ d)⁻¹)) := mul_le_mul_of_nonneg_left h4 (by positivity)
      _ ≤ C2 * (h n ^ d)⁻¹ := by simp only [C2]; nlinarith
  have hup : ∀ n, 0 ≤ CG ∧ centDelta Dd L x₀ h n b ≤ √CG * h n ^ ((d : ℝ) / 2) := fun n => by
    have h1 := hCG n b
    rw [hb] at h1
    simp only [centEnv_beta] at h1
    have h2 : centDelta Dd L x₀ h n b ^ 2 *
        ∫ ω in gridCube (d := d) (h n) 0, LambdaBar (h n) (dualLattice (h n)) ω ^ 2 ≤ CG := by
      rw [hΔ, inv_mul_le_iff₀ (hJpos n), mul_comm (J n)]
      exact h1
    have h3 := delta_le_of_LambdaBar (hh n) (hpos n b).le h2
    exact ⟨h3.1, h3.2.2⟩
  refine ⟨(√C2)⁻¹, √CG + 1, by positivity, by positivity, fun n => ⟨?_, ?_⟩⟩
  · have hn := hh n
    refine le_of_sq_le_sq ?_ (hpos n b).le
    rw [hΔ, mul_pow, inv_pow, Real.sq_sqrt hC2.le, ← hs n, Real.sq_sqrt (by positivity)]
    have h1 := inv_anti₀ (hJpos n) (hJle n)
    rwa [mul_inv, inv_inv] at h1
  · refine (hup n).2.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (hh n).le _))

open scoped Matrix.Norms.L2Operator in
/-- For a log-scale coordinate `a` the normalised information is `Δ_a² n/2`, so it tends to `Γ_aa`. -/
theorem logscale_info_56a {D : P3CovData q r} {A : P3Atoms q r D.N} {H : Set (P3Vec r)} {Γ : Matrix (Fin q) (Fin q) ℝ}
    {S : ∀ n, P3Vec q → P3Vec r → Matrix (Fin (D.N n)) (Fin (D.N n)) ℝ} (h : P3CovData.LocEq_56a D H S)
    (hF : D.NuisFacts_56a A H Γ) {η : P3Vec r} (hη : η ∈ H) (a : Fin q)
    (hlin : ∀ n (t : ℝ), S n (t • EuclideanSpace.single a 1) η = Real.exp (D.Δ n a * t) • S n 0 η) :
    Tendsto (fun n => D.Δ n a ^ 2 * D.N n / 2) atTop (𝓝 (Γ a a)) := by
  have h1 := ((continuous_id.matrix_elem a a).tendsto _).comp (hF.gam η hη)
  simp only [Function.comp_def, id] at h1
  refine h1.congr' ?_
  filter_upwards [h 0] with n hn
  have h2 := hn 0 (by simp) η hη
  have h0 : S n 0 η = D.Sig n 0 η := h2.self_of_nhds
  have hc : Continuous fun t : ℝ => t • (EuclideanSpace.single a 1 : P3Vec q) := by fun_prop
  have ht : Tendsto (fun t : ℝ => t • (EuclideanSpace.single a 1 : P3Vec q)) (𝓝 0) (𝓝 0) := by
    simpa using hc.tendsto 0
  have h3 : (fun t : ℝ => D.Sig n (t • EuclideanSpace.single a 1) η) =ᶠ[𝓝 0]
      fun t : ℝ => Real.exp (D.Δ n a * t) • D.Sig n 0 η :=
    (ht.eventually h2).mono fun t ht => by
      show D.Sig n (t • EuclideanSpace.single a 1) η = _
      rw [← ht, hlin, h0]
  have hS : D.Δ n a • D.dSig n η a = D.Δ n a • D.Sig n 0 η := by
    have h4 := (D.hasDeriv n η a).congr_of_eventuallyEq h3.symm
    have h5 : HasDerivAt (fun t : ℝ => Real.exp (D.Δ n a * t) • D.Sig n 0 η) (D.Δ n a • D.Sig n 0 η) 0 := by
      have := (((hasDerivAt_id (0 : ℝ)).const_mul (D.Δ n a)).exp).smul_const (D.Sig n 0 η)
      simpa using this
    exact h4.unique h5
  rw [← D.covData_info_eq_Γn A n η]
  show ((D.Sig n 0 η)⁻¹ * (D.Δ n a • D.dSig n η a) * (D.Sig n 0 η)⁻¹ * (D.Δ n a • D.dSig n η a)).trace / 2 = _
  rw [hS]
  have hinv : (D.Sig n 0 η)⁻¹ * D.Sig n 0 η = 1 :=
    Matrix.nonsing_inv_mul _ ((D.Sig_pd n 0 η).isUnit.map Matrix.detMonoidHom)
  simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, hinv, Matrix.one_mul]
  rw [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul, pow_two]

/-- `log(1/h)/log n → 1/d` if `n h^d → V > 0`. -/
theorem log_count_56a (hd : 1 ≤ d) {N : ℕ → ℕ} {h : ℕ → ℝ} (hh : ∀ n, 0 < h n) (htend : Tendsto h atTop (𝓝 0)) {V : ℝ}
    (hV : 0 < V) (hN : Tendsto (fun n => (N n : ℝ) * h n ^ d) atTop (𝓝 V)) :
    Tendsto (fun n => Real.log (1 / h n) / Real.log (N n)) atTop (𝓝 (1 / d)) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hL := tendsto_log_inv_atTop hh htend
  have h1 : Tendsto (fun n => Real.log ((N n : ℝ) * h n ^ d) / Real.log (1 / h n)) atTop (𝓝 0) :=
    (hN.log hV.ne').div_atTop hL
  have h2 : Tendsto (fun n => Real.log (N n) / Real.log (1 / h n)) atTop (𝓝 d) := by
    have h3 := h1.add_const (d : ℝ)
    rw [zero_add] at h3
    refine h3.congr' ?_
    filter_upwards [hN.eventually (lt_mem_nhds hV), hL.eventually_gt_atTop 0] with n h4 h5
    have hn := hh n
    have h6 : (N n : ℝ) ≠ 0 := by rintro h; rw [h, zero_mul] at h4; exact lt_irrefl _ h4
    rw [Real.log_mul h6 (by positivity), Real.log_pow, one_div, Real.log_inv]
    rw [one_div, Real.log_inv] at h5
    have h7 : Real.log (h n) ≠ 0 := by intro h8; rw [h8, neg_zero] at h5; exact lt_irrefl _ h5
    field_simp
    ring
  have h3 := h2.inv₀ hd0.ne'
  simpa [one_div] using h3

end MLEJets.Bridge
