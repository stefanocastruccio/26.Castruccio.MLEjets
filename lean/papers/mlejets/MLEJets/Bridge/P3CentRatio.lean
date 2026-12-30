import MLEJets.Bridge.P3CentModelV2
import MLEJets.Bridge.P3CentEnvSys
import GaussianLean.Lattice.FoldRatio

/-!
# `lem:pc-symb`(b) for the centred model off the truth: the ratio bounds of (V2)

Paper: `supp/part3.tex`, `lem:pc-symb`(b) (`|(∂_aF^c)_h| ≤ CM^h_af_h`, `|(∂_a∂_bF^c)_h| ≤ CM^h_aM^h_bf_h` uniformly on
a set `N_h` as in `lem:foldS`), used in `lem:pc-local` for (V2) in the E–G case.

* `cgam`, `ck`, `centEnv_eq`: `M^h_a = m_{γ'_a}Λ̄_h^{k_a}` (`γ'_τ = γ'_β = 0`, `γ'_j = γ_j`, `k_β = 1`, else `0`);
* `abs_pd_centLin_le`, `abs_pd2_centLin_le`: the unfolded bounds `|∂_aL^c| ≤ Aw_{γ'_a}Λ_h^{k_a}`,
  `|∂_a∂_bL^c| ≤ Aw_{γ'_a+γ'_b}` at every point of `U` (F(i)–(ii), log-scale structure, `|κ_h| ≤ CΛ_h`);
* `abs_log_centRatio_le`: `|log(F^c(·;ϑ^c)/f)| ≤ C₀ + 2|β-β₀|Λ_h` on `Θ'` when `|β-β₀|log(1/h) ≤ 1` (the factor
  `(h(1+|ω|))^{-2(β-β₀)}` of `lem:pc-symb`(b));
* `centFold_ratio_le`: `|(∂_aF^c)_h/f_h| ≤ KM^h_a`, `|(∂_a∂_bF^c)_h/f_h| ≤ KM^h_aM^h_b` (via `foldRatio_bound`);
* `measurable_pd_of_mem`: `ω ↦ ∂_wL(y,ω)` measurable at every `y ∈ U`;
* `centModel_ratio_bounds`, `centModel_DrN_measurable`, `centModel_ball_sub`: the ratio, measurability and ball
  clauses of (V2) for `centModel` on `𝒰ₙ = {u : ϑ₀+Δₙu ∈ Θ'ₙ, |Δ_ββu_β|log(1/h) ≤ 1}` (ball clause from `Δₙ → 0`,
  `Δ_ββlog(1/h) → 0`);
* `centModel_l2PcLocalSymbEnv`: **(V2) `L2PcLocalSymbEnv` for `centModel`**, all four clauses assembled.
-/

namespace MLEJets.Bridge

open Real Topology Filter MLEJets.Partials19b GaussianLean GaussianLean.Skeleton

set_option linter.unusedSectionVars false

variable {p d : ℕ}

/-- the weight exponents `γ'_a` of the centred envelopes -/
noncomputable def cgam (γ : Fin p → ℝ) (a : Fin (p + 2)) : ℝ :=
  Fin.cases 0 (fun b => Fin.lastCases (motive := fun _ => ℝ) 0 (fun j => γ j) b) a

/-- the `Λ`-powers `k_a` of the centred envelopes -/
def ck (a : Fin (p + 2)) : ℕ :=
  Fin.cases 0 (fun b => Fin.lastCases (motive := fun _ => ℕ) 1 (fun _ => 0) b) a

/-- the `τ`-free part of `A_he_a` -/
def cdir (a : Fin (p + 2)) : Jet p :=
  Fin.cases 0 (fun b => Fin.lastCases (motive := fun _ => Jet p) eBe (fun j => eTh j) b) a

@[simp] lemma cgam_tau (γ : Fin p → ℝ) : cgam γ 0 = 0 := rfl
@[simp] lemma cgam_theta (γ : Fin p → ℝ) (j : Fin p) : cgam γ (Fin.succ (Fin.castSucc j)) = γ j := by
  simp [cgam]
@[simp] lemma cgam_beta (γ : Fin p → ℝ) : cgam γ (Fin.succ (Fin.last p)) = 0 := by
  simp only [cgam, Fin.cases_succ, Fin.lastCases_last]
@[simp] lemma ck_tau : ck (p := p) 0 = 0 := rfl
@[simp] lemma ck_theta (j : Fin p) : ck (Fin.succ (Fin.castSucc j)) = 0 := by simp [ck]
@[simp] lemma ck_beta : ck (Fin.succ (Fin.last p)) = 1 := by
  simp only [ck, Fin.cases_succ, Fin.lastCases_last]
@[simp] lemma cdir_tau : cdir (p := p) 0 = 0 := rfl
@[simp] lemma cdir_theta (j : Fin p) : cdir (Fin.succ (Fin.castSucc j)) = eTh j := by simp [cdir]
@[simp] lemma cdir_beta : cdir (Fin.succ (Fin.last p)) = (eBe : Jet p) := by
  simp only [cdir, Fin.cases_succ, Fin.lastCases_last]

lemma cgam_nonneg {γ : Fin p → ℝ} (hγ : ∀ j, 0 ≤ γ j) (a : Fin (p + 2)) : 0 ≤ cgam γ a := by
  induction a using Fin.cases with
  | zero => simp
  | succ b =>
    induction b using Fin.lastCases with
    | last => rw [cgam_beta]
    | cast j => rw [cgam_theta]; exact hγ j

lemma ck_le_one (a : Fin (p + 2)) : ck a ≤ 1 := by
  induction a using Fin.cases with
  | zero => simp
  | succ b =>
    induction b using Fin.lastCases with
    | last => rw [ck_beta]
    | cast j => rw [ck_theta]; omega

/-- `M^h_a = m_{γ'_a}Λ̄_h^{k_a}`. -/
lemma centEnv_eq (γ : Fin p → ℝ) (h : ℝ) (a : Fin (p + 2)) (ω : Fin d → ℝ) :
    centEnv γ h a ω = mEnv h (cgam γ a) ω * LambdaBar h (dualLattice h) ω ^ ck a := by
  induction a using Fin.cases with
  | zero => simp [mEnv_zero']
  | succ b =>
    induction b using Fin.lastCases with
    | last => rw [centEnv_beta, cgam_beta, ck_beta, mEnv_zero', pow_one, one_mul]
    | cast j => rw [centEnv_theta, cgam_theta, ck_theta, pow_zero, mul_one]

/-- `A_he_a = cdir a + t•e_τ`. -/
lemma centLin_eq_cdir (h : ℝ) (a : Fin (p + 2)) :
    ∃ t : ℝ, centLin h (EuclideanSpace.single a (1 : ℝ)) = cdir a + t • eTau := by
  induction a using Fin.cases with
  | zero =>
    refine ⟨1, ?_⟩
    simp only [centLin, jetOf, cdir_tau, eTau, zero_add]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
      simp [PiLp.single_apply, (Fin.succ_ne_zero _).symm, funext_iff]
  | succ b =>
    induction b using Fin.lastCases with
    | last =>
      refine ⟨2 * Real.log (1 / h), ?_⟩
      simp only [centLin, jetOf, cdir_beta, eTau, eBe]
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
        simp [PiLp.single_apply, Fin.succ_ne_zero, Fin.succ_inj, Fin.castSucc_ne_last, funext_iff]
    | cast j =>
      refine ⟨0, ?_⟩
      simp only [centLin, jetOf, cdir_theta, eTau, eTh]
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
        simp [PiLp.single_apply, Fin.succ_ne_zero, Fin.succ_inj, Fin.castSucc_inj, Fin.castSucc_ne_last,
          funext_iff, Pi.single_apply]

section bounds

variable {L : Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}

/-- **The unfolded first-derivative bounds** at every point of `U`: `|∂_{A_he_a}L| ≤ Aw_{γ'_a}Λ_h^{k_a}`
(`∂_τ = 1`, F(i), `|κ_h| ≤ (C_b+2)Λ_h`). -/
theorem abs_pd_centLin_le (hF : AssF L x₀ U γ) (hU : IsOpen U) (hLS : ∀ x ω, L x ω = x.1 + L (0, x.2) ω) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ h, 0 < h → ∀ y ∈ U, ∀ a η,
      |pd L y (centLin h (EuclideanSpace.single a 1)) η| ≤
        A * GaussianLean.wEnv (cgam γ a) η * lamH h η ^ ck a := by
  obtain ⟨Aθ, hAθ, hθ⟩ := assF_theta_sup hF
  obtain ⟨Cb, hCb, hβ⟩ := assF_beta_sup hF
  refine ⟨1 + Aθ + (Cb + 2), by positivity, fun h hh y hy a η => ?_⟩
  have hd : DifferentiableAt ℝ (fun z => L z η) y :=
    ((hF.smooth η).contDiffAt (hU.mem_nhds hy)).differentiableAt (by norm_num)
  have hl := one_le_lamH h η
  induction a using Fin.cases with
  | zero =>
    rw [pd_centLin_tau hd hLS, cgam_tau, ck_tau, wEnv_zero', pow_zero, mul_one, mul_one, abs_one]; linarith
  | succ b =>
    induction b using Fin.lastCases with
    | last =>
      rw [pd_centLin_beta hd hLS, cgam_beta, ck_beta, wEnv_zero', pow_one, mul_one]
      exact (abs_kappa_le hh hCb (hβ y hy η)).trans (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
    | cast j =>
      rw [pd_centLin_theta hd hLS, cgam_theta, ck_theta, pow_zero, mul_one]
      exact (hθ y hy j η).trans (mul_le_mul_of_nonneg_right (by linarith) (GaussianLean.wEnv_nonneg _ _))

/-- the second derivatives in the `τ`-free directions (F(ii)) -/
lemma abs_pd2_cdir_le (hF : AssF L x₀ U γ) (hU : IsOpen U) {C : ℝ}
    (hC : ∀ x ∈ U, ∀ ω, (∀ j k, |pd2 L x (eTh j) (eTh k) ω| ≤ C * (Partials19b.wEnv (γ j) ω * Partials19b.wEnv (γ k) ω)) ∧
      (∀ j, |pd2 L x (eTh j) eBe ω| ≤ C * Partials19b.wEnv (γ j) ω ∧ |pd2 L x eBe (eTh j) ω| ≤ C * Partials19b.wEnv (γ j) ω) ∧
      |pd2 L x eBe eBe ω| ≤ C)
    {y : Jet p} (hy : y ∈ U) (a b : Fin (p + 2)) (η : Fin d → ℝ) :
    |pd2 L y (cdir b) (cdir a) η| ≤ |C| * GaussianLean.wEnv (cgam γ a + cgam γ b) η := by
  obtain ⟨hθθ, hθβ, hββ⟩ := hC y hy η
  have hD : ∀ z w, pd2 L y z w η = fderiv ℝ (fderiv ℝ (fun x => L x η)) y z w :=
    fun z w => pd2_eq_D2 hF.smooth hU hy z w η
  have hw : ∀ j, Partials19b.wEnv (γ j) η ≤ GaussianLean.wEnv (γ j) η := fun j => wEnvE_le_wEnv (hF.order j).1 η
  have hw0 : ∀ j, 0 ≤ Partials19b.wEnv (γ j) η := fun j => by
    unfold Partials19b.wEnv; exact Real.rpow_nonneg (by linarith [eNorm_nonneg η]) _
  have hC' : C ≤ |C| := le_abs_self C
  have hCa : 0 ≤ |C| := abs_nonneg C
  have hW0 : ∀ t, 0 ≤ GaussianLean.wEnv t η := fun t => GaussianLean.wEnv_nonneg _ _
  have z1 : ∀ w, pd2 L y 0 w η = 0 := fun w => by rw [hD]; simp
  have z2 : ∀ z, pd2 L y z 0 η = 0 := fun z => by rw [hD]; simp
  have one : ∀ t, |C| * GaussianLean.wEnv t η * 1 = |C| * GaussianLean.wEnv t η := fun t => mul_one _
  induction a using Fin.cases with
  | zero => rw [cdir_tau, z2, abs_zero]; exact mul_nonneg hCa (hW0 _)
  | succ a =>
    induction b using Fin.cases with
    | zero => rw [cdir_tau, z1, abs_zero]; exact mul_nonneg hCa (hW0 _)
    | succ b =>
      induction a using Fin.lastCases with
      | last =>
        induction b using Fin.lastCases with
        | last =>
          rw [cdir_beta, cgam_beta, add_zero, wEnv_zero', mul_one]; exact hββ.trans hC'
        | cast k =>
          rw [cdir_beta, cdir_theta, cgam_beta, cgam_theta, zero_add]
          exact (hθβ k).1.trans (mul_le_mul hC' (hw k) (hw0 k) hCa)
      | cast j =>
        induction b using Fin.lastCases with
        | last =>
          rw [cdir_beta, cdir_theta, cgam_beta, cgam_theta, add_zero]
          exact (hθβ j).2.trans (mul_le_mul hC' (hw j) (hw0 j) hCa)
        | cast k =>
          rw [cdir_theta, cdir_theta, cgam_theta, cgam_theta, GaussianLean.wEnv_add]
          refine (hθθ k j).trans (mul_le_mul hC' ?_ (mul_nonneg (hw0 k) (hw0 j)) hCa)
          rw [mul_comm]; exact mul_le_mul (hw j) (hw k) (hw0 k) (hW0 _)

/-- **The unfolded second-derivative bounds** at every point of `U`: `|∂_{A_he_b}∂_{A_he_a}L| ≤ Aw_{γ'_a+γ'_b}`
(the `τ`-terms vanish, F(ii)). -/
theorem abs_pd2_centLin_le (hF : AssF L x₀ U γ) (hU : IsOpen U) (hLS : ∀ x ω, L x ω = x.1 + L (0, x.2) ω) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ h, ∀ y ∈ U, ∀ a b η,
      |pd2 L y (centLin h (EuclideanSpace.single b 1)) (centLin h (EuclideanSpace.single a 1)) η| ≤
        A * GaussianLean.wEnv (cgam γ a + cgam γ b) η := by
  obtain ⟨C, hC⟩ := hF.second
  refine ⟨|C|, abs_nonneg C, fun h y hy a b η => ?_⟩
  obtain ⟨t, ht⟩ := centLin_eq_cdir h a
  obtain ⟨t', ht'⟩ := centLin_eq_cdir h b
  have hD : ∀ z w, pd2 L y z w η = fderiv ℝ (fderiv ℝ (fun x => L x η)) y z w :=
    fun z w => pd2_eq_D2 hF.smooth hU hy z w η
  have h1 : ∀ w, fderiv ℝ (fderiv ℝ (fun x => L x η)) y eTau w = 0 := fun w => by
    rw [← hD]; exact pd2_tau_left hLS y w η
  have h2 : ∀ z, fderiv ℝ (fderiv ℝ (fun x => L x η)) y z eTau = 0 := fun z => by
    rw [← hD]; exact pd2_tau_right hLS y z η
  have e : pd2 L y (centLin h (EuclideanSpace.single b 1)) (centLin h (EuclideanSpace.single a 1)) η =
      pd2 L y (cdir b) (cdir a) η := by
    rw [ht, ht', hD, hD]
    simp [h1, h2]
  rw [e]
  exact abs_pd2_cdir_le hF hU hC hy a b η

/-- `log(1+|η|_∞) ≤ Λ_h(η) + log(1/h)`. -/
lemma log_one_add_le_lamH {h : ℝ} (hh : 0 < h) (η : Fin d → ℝ) :
    Real.log (1 + ‖η‖) ≤ lamH h η + Real.log (1 / h) := by
  have e : Real.log (1 + ‖η‖) = Real.log (h * (1 + ‖η‖)) + Real.log (1 / h) := by
    rw [Real.log_mul hh.ne' (by positivity), one_div, Real.log_inv]; ring
  rw [e]; unfold lamH
  linarith [le_abs_self (Real.log (h * (1 + ‖η‖)))]

open Real MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton MLEJets.Partials19b in
/-- **`abs_log_centRatio_le` with `|β-β₀|log(1/h) ≤ K₀`** (any `K₀`): `|log(F^c(·;ϑ^c)/f)| ≤ C₀ + 2|β-β₀|Λ_h` on `Θ'`. -/
theorem abs_log_centRatio_le_K (K0 : ℝ) (hF : AssF L x₀ U γ) (hU : IsOpen U) (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U)
    (hLS : ∀ x ω, L x ω = x.1 + L (0, x.2) ω) :
    ∃ C₀ : ℝ, ∀ h, 0 < h → h ≤ 1 → ∀ v ∈ cmTheta d x₀ U h,
      |(jetOf v).2.2 - x₀.2.2| * Real.log (1 / h) ≤ K0 → ∀ η,
      |Real.log (Real.exp (L (cent x₀.2.2 h v) η) / Real.exp (L x₀ η))| ≤
        C₀ + 2 * |(jetOf v).2.2 - x₀.2.2| * lamH h η := by
  obtain ⟨C, hC0, hC⟩ := logL_mvt hF hU hUc hx₀ hLS
  refine ⟨1 + C * p + C + (Real.log 2 + Real.log (d + 1)) + 2 * K0, fun h hh hh1 v hv hδ η => ?_⟩
  set y := cent x₀.2.2 h v
  have hy : y ∈ U := hv.1.1
  have hyd : dist y x₀ < 1 := hv.1.2
  obtain ⟨h1, h2, h3⟩ := abs_sub_lt_of_dist hyd
  have hyβ : y.2.2 = (jetOf v).2.2 := rfl
  rw [hyβ] at h3
  set δ := (jetOf v).2.2 - x₀.2.2
  rw [← Real.exp_sub, Real.log_exp]
  have hm := hC y hy η
  rw [hyβ] at hm
  have hsum : C * ∑ j, |y.2.1 j - x₀.2.1 j| ≤ C * p := by
    refine mul_le_mul_of_nonneg_left ?_ hC0
    calc ∑ j, |y.2.1 j - x₀.2.1 j| ≤ ∑ _j : Fin p, (1 : ℝ) := Finset.sum_le_sum fun j _ => (h2 j).le
      _ = p := by simp
  have hβ : C * |δ| ≤ C := by nlinarith [abs_nonneg δ]
  have hn := abs_log_nsq_sub_le η
  set ℓ := Real.log (1 + nsq η)
  have hℓ0 : 0 ≤ ℓ := Real.log_nonneg (by linarith [nsq_nonneg η])
  have hl0 : 0 ≤ Real.log (1 + ‖η‖) := Real.log_nonneg (by linarith [norm_nonneg η])
  have hlam := log_one_add_le_lamH hh η
  have hlh : 0 ≤ Real.log (1 / h) := Real.log_nonneg (by rw [le_div_iff₀ hh]; linarith)
  have hcd : 0 ≤ Real.log 2 + Real.log (d + 1) := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)
    have := Real.log_nonneg (show (1 : ℝ) ≤ d + 1 by linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)])
    linarith
  have hℓb : ℓ ≤ (Real.log 2 + Real.log (d + 1)) + 2 * (lamH h η + Real.log (1 / h)) := by
    have := (abs_le.1 hn).2; linarith
  have hδ0 := abs_nonneg δ
  have hδℓ : |δ * ℓ| ≤ (Real.log 2 + Real.log (d + 1)) + 2 * K0 + 2 * |δ| * lamH h η := by
    rw [abs_mul, abs_of_nonneg hℓ0]
    calc |δ| * ℓ ≤ |δ| * ((Real.log 2 + Real.log (d + 1)) + 2 * (lamH h η + Real.log (1 / h))) :=
          mul_le_mul_of_nonneg_left hℓb hδ0
      _ = |δ| * (Real.log 2 + Real.log (d + 1)) + 2 * (|δ| * Real.log (1 / h)) + 2 * |δ| * lamH h η := by ring
      _ ≤ 1 * (Real.log 2 + Real.log (d + 1)) + 2 * K0 + 2 * |δ| * lamH h η := by gcongr
      _ = _ := by ring
  have := abs_sub_abs_le_abs_sub (L y η - L x₀ η + δ * ℓ) (δ * ℓ)
  have hT : |L y η - L x₀ η| ≤ |L y η - L x₀ η + δ * ℓ| + |δ * ℓ| := by
    have := abs_sub (L y η - L x₀ η + δ * ℓ) (δ * ℓ)
    simpa using this
  linarith [h1.le]

/-- **The log-ratio off the truth** (`lem:pc-symb`(b), hypothesis of `lem:foldS`): on `Θ'`, if
`|β-β₀|log(1/h) ≤ 1`, then `|log(F^c(·;ϑ^c)/f)| ≤ C₀ + 2|β-β₀|Λ_h`. -/
theorem abs_log_centRatio_le (hF : AssF L x₀ U γ) (hU : IsOpen U) (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U)
    (hLS : ∀ x ω, L x ω = x.1 + L (0, x.2) ω) :
    ∃ C₀ : ℝ, ∀ h, 0 < h → h ≤ 1 → ∀ v ∈ cmTheta d x₀ U h,
      |(jetOf v).2.2 - x₀.2.2| * Real.log (1 / h) ≤ 1 → ∀ η,
      |Real.log (Real.exp (L (cent x₀.2.2 h v) η) / Real.exp (L x₀ η))| ≤
        C₀ + 2 * |(jetOf v).2.2 - x₀.2.2| * lamH h η := by
  apply abs_log_centRatio_le_K (K0 := 1) <;> assumption

open Real MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton MLEJets.Partials19b in
/-- **`centFold_ratio_le` with `|β-β₀|log(1/h) ≤ K₀`** (any `K₀ ≥ 0`; `lem:pc-symb`(b) on the near region `|β-β₀| < C₀/log(1/h)`). -/
theorem centFold_ratio_le_K (K0 : ℝ) (hK0 : 0 ≤ K0) (hE : AssE L x₀ U) (hF : AssF L x₀ U γ) (hU : IsOpen U) (hUc : Convex ℝ U)
    (hx₀ : x₀ ∈ U) (hLS : ∀ x ω, L x ω = x.1 + L (0, x.2) ω) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ h, 0 < h → h ≤ 1 → ∀ v ∈ cmTheta d x₀ U h,
      |(jetOf v).2.2 - x₀.2.2| * Real.log (1 / h) ≤ K0 → ∀ ω,
      (∀ a, |foldSum h (fun η => Real.exp (L (cent x₀.2.2 h v) η) *
          pd L (cent x₀.2.2 h v) (centLin h (EuclideanSpace.single a 1)) η) ω /
          foldSum h (fun η => Real.exp (L x₀ η)) ω| ≤ K * centEnv γ h a ω) ∧
      (∀ a b, |foldSum h (centD2 L x₀.2.2 h v a b) ω / foldSum h (fun η => Real.exp (L x₀ η)) ω| ≤
          K * (centEnv γ h a ω * centEnv γ h b ω)) := by
  obtain ⟨c, C, hc, -, hb⟩ := assE_sup hE
  have hdec := hE.decay
  set ε := (2 * x₀.2.2 - d) / 8
  have hε : 0 < ε := by simp only [ε]; linarith
  have he₀ : 0 ≤ cmEps d x₀ := by unfold cmEps; linarith
  have has : (d : ℝ) < 2 * x₀.2.2 - (((2 : ℕ) : ℝ) * ε + cmEps d x₀) := by
    simp only [ε, cmEps]; push_cast; linarith
  obtain ⟨K', hK', hR⟩ := foldRatio_bound (s := 2 * x₀.2.2) (K := 2 * K0) 2 hc (fun η => (hb η).1)
    (fun η => (hb η).2) hε he₀ (by linarith) has
  obtain ⟨A, hA, hpd⟩ := abs_pd_centLin_le hF hU hLS
  obtain ⟨A₂, hA₂, hpd2⟩ := abs_pd2_centLin_le hF hU hLS
  obtain ⟨C₀, hC₀⟩ := abs_log_centRatio_le_K K0 hF hU hUc hx₀ hLS
  have hγ' := cgam_nonneg (fun j => (hF.order j).1)
  set B := A + A * A + A₂
  refine ⟨K' * (B * Real.exp C₀), by positivity, fun h hh hh1 v hv hδ ω => ?_⟩
  set y := cent x₀.2.2 h v
  have hy : y ∈ U := hv.1.1
  set δ := (jetOf v).2.2 - x₀.2.2
  have hδε : |δ| < cmEps d x₀ / 2 := hv.2
  have he : 0 ≤ 2 * |δ| := by positivity
  have hee : 2 * |δ| ≤ cmEps d x₀ := by linarith
  have heK : 2 * |δ| * Real.log (1 / h) ≤ 2 * K0 := by linarith
  have hlog := hC₀ h hh hh1 v hv hδ
  have hEnv : ∀ a, 0 ≤ centEnv γ h a ω := fun a => centEnv_nonneg h a ω
  have hBe : 0 ≤ Real.exp C₀ := (Real.exp_pos _).le
  refine ⟨fun a => ?_, fun a b => ?_⟩
  · have hk : ck a ≤ 2 := (ck_le_one a).trans (by norm_num)
    have := hR (ck a) hk h hh hh1 (2 * |δ|) he hee heK A (cgam γ a) C₀ hA (hγ' a)
      (fun η => Real.exp (L y η)) (fun η => Real.exp (L y η) * pd L y (centLin h (EuclideanSpace.single a 1)) η)
      (fun η => Real.exp_pos _) hlog (fun η => by
        rw [abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
        exact mul_le_mul_of_nonneg_right (hpd h hh y hy a η) (Real.exp_pos _).le) ω
    rw [← centEnv_eq] at this
    refine this.trans ?_
    have : A ≤ B := by have := mul_nonneg hA hA; simp only [B]; linarith
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right this hBe) hK')
      (hEnv a)
  · have hk : ck a + ck b ≤ 2 := by have := ck_le_one a; have := ck_le_one b; omega
    have hG : ∀ η, |centD2 L x₀.2.2 h v a b η| ≤
        (A * A + A₂) * GaussianLean.wEnv (cgam γ a + cgam γ b) η * lamH h η ^ (ck a + ck b) *
          Real.exp (L y η) := fun η => by
      unfold centD2
      rw [abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      have hl1 : 1 ≤ lamH h η ^ (ck a + ck b) := one_le_pow₀ (one_le_lamH h η)
      have hW := GaussianLean.wEnv_nonneg (cgam γ a + cgam γ b) η
      have h1 := hpd h hh y hy a η
      have h2 := hpd h hh y hy b η
      have h3 := hpd2 h y hy a b η
      have e1 : A * GaussianLean.wEnv (cgam γ a) η * lamH h η ^ ck a *
          (A * GaussianLean.wEnv (cgam γ b) η * lamH h η ^ ck b) =
          A * A * GaussianLean.wEnv (cgam γ a + cgam γ b) η * lamH h η ^ (ck a + ck b) := by
        rw [GaussianLean.wEnv_add, pow_add]; ring
      calc |pd L y (centLin h (EuclideanSpace.single a 1)) η * pd L y (centLin h (EuclideanSpace.single b 1)) η +
            pd2 L y (centLin h (EuclideanSpace.single b 1)) (centLin h (EuclideanSpace.single a 1)) η|
          ≤ |pd L y (centLin h (EuclideanSpace.single a 1)) η| * |pd L y (centLin h (EuclideanSpace.single b 1)) η| +
            |pd2 L y (centLin h (EuclideanSpace.single b 1)) (centLin h (EuclideanSpace.single a 1)) η| := by
            rw [← abs_mul]; exact abs_add_le _ _
        _ ≤ A * GaussianLean.wEnv (cgam γ a) η * lamH h η ^ ck a *
            (A * GaussianLean.wEnv (cgam γ b) η * lamH h η ^ ck b) +
            A₂ * GaussianLean.wEnv (cgam γ a + cgam γ b) η * 1 := by
            rw [mul_one]; exact add_le_add (mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)) h3
        _ ≤ _ := by
            rw [e1]
            have := mul_le_mul_of_nonneg_left hl1 (mul_nonneg hA₂ hW)
            nlinarith
    have := hR (ck a + ck b) hk h hh hh1 (2 * |δ|) he hee heK (A * A + A₂) (cgam γ a + cgam γ b) C₀
      (by positivity) (add_nonneg (hγ' a) (hγ' b)) (fun η => Real.exp (L y η)) (centD2 L x₀.2.2 h v a b)
      (fun η => Real.exp_pos _) hlog hG ω
    rw [mEnv_add, pow_add, show mEnv h (cgam γ a) ω * mEnv h (cgam γ b) ω *
        (LambdaBar h (dualLattice h) ω ^ ck a * LambdaBar h (dualLattice h) ω ^ ck b) =
        (mEnv h (cgam γ a) ω * LambdaBar h (dualLattice h) ω ^ ck a) *
        (mEnv h (cgam γ b) ω * LambdaBar h (dualLattice h) ω ^ ck b) by ring, ← centEnv_eq, ← centEnv_eq] at this
    refine this.trans ?_
    have : A * A + A₂ ≤ B := by simp only [B]; linarith
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right this hBe) hK')
      (mul_nonneg (hEnv a) (hEnv b))

/-- **`lem:pc-symb`(b) off the truth, folded ratio form**: one `K` such that, for `0 < h ≤ 1`, every `ϑ^c ∈ Θ'`
with `|β-β₀|log(1/h) ≤ 1` and every `ω`, `|(∂_aF^c)_h/f_h| ≤ KM^h_a` and `|(∂_a∂_bF^c)_h/f_h| ≤ KM^h_aM^h_b`. -/
theorem centFold_ratio_le (hE : AssE L x₀ U) (hF : AssF L x₀ U γ) (hU : IsOpen U) (hUc : Convex ℝ U)
    (hx₀ : x₀ ∈ U) (hLS : ∀ x ω, L x ω = x.1 + L (0, x.2) ω) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ h, 0 < h → h ≤ 1 → ∀ v ∈ cmTheta d x₀ U h,
      |(jetOf v).2.2 - x₀.2.2| * Real.log (1 / h) ≤ 1 → ∀ ω,
      (∀ a, |foldSum h (fun η => Real.exp (L (cent x₀.2.2 h v) η) *
          pd L (cent x₀.2.2 h v) (centLin h (EuclideanSpace.single a 1)) η) ω /
          foldSum h (fun η => Real.exp (L x₀ η)) ω| ≤ K * centEnv γ h a ω) ∧
      (∀ a b, |foldSum h (centD2 L x₀.2.2 h v a b) ω / foldSum h (fun η => Real.exp (L x₀ η)) ω| ≤
          K * (centEnv γ h a ω * centEnv γ h b ω)) := by
  apply centFold_ratio_le_K (K0 := 1) (hK0 := zero_le_one) <;> assumption

/-- `ω ↦ ∂_wL(y,ω)` is measurable at every `y ∈ U` (a limit of difference quotients of the continuous `L(y+tw,·)`). -/
lemma measurable_pd_of_mem (hE : AssE L x₀ U) (hF : AssF L x₀ U γ) (hU : IsOpen U) {y : Jet p} (hy : y ∈ U)
    (w : Jet p) : Measurable (fun ω => pd L y w ω) := by
  have hLm : ∀ x ∈ U, Measurable (L x) := fun x hx => by
    have : L x = fun ω => Real.log (Real.exp (L x ω)) := funext fun ω => (Real.log_exp _).symm
    rw [this]; exact (hE.cont x hx).measurable.log
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hU y hy
  set ε := r / (‖w‖ + 1)
  have hε : 0 < ε := by positivity
  set t : ℕ → ℝ := fun k => ε * (1 / ((k : ℝ) + 1))
  have ht0 : ∀ k, 0 < t k := fun k => by positivity
  have hmem : ∀ k, y + t k • w ∈ U := fun k => hball (by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (ht0 k).le]
    have h1 : 1 / ((k : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    have h2 : ε * ‖w‖ < r := by
      simp only [ε]; rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith [norm_nonneg w]
    calc t k * ‖w‖ ≤ ε * ‖w‖ := mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left h1 hε.le).trans_eq (mul_one ε))
          (norm_nonneg _)
      _ < r := h2)
  have htt : Tendsto t atTop (𝓝[≠] 0) := tendsto_nhdsWithin_iff.2
    ⟨by have h := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul ε; rwa [mul_zero] at h,
      Eventually.of_forall fun k => (ht0 k).ne'⟩
  refine measurable_of_tendsto_metrizable' atTop
    (f := fun k ω => (t k)⁻¹ * (L (y + t k • w) ω - L y ω)) (fun k => ((hLm _ (hmem k)).sub (hLm y hy)).const_mul _)
    (tendsto_pi_nhds.2 fun ω => ?_)
  have hd : DifferentiableAt ℝ (fun z => L z ω) y :=
    ((hF.smooth ω).contDiffAt (hU.mem_nhds hy)).differentiableAt (by norm_num)
  have hl : HasDerivAt (fun s : ℝ => y + s • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add y
  have hφ : DifferentiableAt ℝ (fun s : ℝ => L (y + s • w) ω) 0 :=
    (hd.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)).differentiableAt
  have := (hasDerivAt_iff_tendsto_slope_zero.1 hφ.hasDerivAt).comp htt
  refine this.congr fun k => ?_
  simp only [Function.comp_def, smul_eq_mul, zero_add, zero_smul, add_zero]

end bounds

section centModelRatio

open MeasureTheory

variable {r : ℕ} {L : Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    (hE : AssE L x₀ U) (hF : AssF L x₀ U γ) (hU : IsOpen U) (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U)
    (hLS : ∀ x ω, L x ω = x.1 + L (0, x.2) ω)
    (N : ℕ → ℕ) (η0 : P3Vec r) (Δ : ℕ → Fin (p + 2) → ℝ) (noise : Option (Fin (p + 2))) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hΔ : ∀ n a, 0 < Δ n a) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n))

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- `β - β₀` at `ϑ₀ + Δₙu` is `Δₙ_ββu_β`. -/
lemma centModel_beta_sub (n : ℕ) (u : Fin (p + 2) → ℝ) :
    (jetOf ((centModel hE hF hU hUc hx₀ hLS N η0 Δ noise h m hΔ hh hh1 hm).pt n (WithLp.toLp 2 u))).2.2 - x₀.2.2 =
      Δ n (Fin.succ (Fin.last p)) * u (Fin.succ (Fin.last p)) := by
  simp only [P3FoldModelN.pt, jetOf]
  show (ofJet x₀ : P3Vec (p + 2)) (Fin.succ (Fin.last p)) + Δ n (Fin.succ (Fin.last p)) * u (Fin.succ (Fin.last p)) -
    x₀.2.2 = _
  simp [ofJet]

open Real MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton MLEJets.Partials19b in
/-- **`centModel_ratio_bounds` with `|Δ_ββu_β|log(1/h) ≤ K₀`** (any `K₀ ≥ 0`). -/
theorem centModel_ratio_bounds_K (K0 : ℝ) (hK0 : 0 ≤ K0) :
    ∃ Cb : ℝ, 0 ≤ Cb ∧ ∀ n (u : Fin (p + 2) → ℝ),
      (centModel hE hF hU hUc hx₀ hLS N η0 Δ noise h m hΔ hh hh1 hm).pt n (WithLp.toLp 2 u) ∈
        (centModel hE hF hU hUc hx₀ hLS N η0 Δ noise h m hΔ hh hh1 hm).Θ' n →
      |Δ n (Fin.succ (Fin.last p)) * u (Fin.succ (Fin.last p))| * Real.log (1 / h n) ≤ K0 → ∀ x : E × Fin 2,
      (∀ a, |(centModel hE hF hU hUc hx₀ hLS N η0 Δ noise h m hΔ hh hh1 hm).DrN n u η0 x (Pi.single a 1)| ≤
        Cb * (Δ n a * centEnv γ (h n) a (WithLp.ofLp x.1))) ∧
      (∀ a b, |(centModel hE hF hU hUc hx₀ hLS N η0 Δ noise h m hΔ hh hh1 hm).D2rN (centD2N L x₀ h) n a u η0 x
          (Pi.single b 1)| ≤
        Cb * ((Δ n a * centEnv γ (h n) a (WithLp.ofLp x.1)) * (Δ n b * centEnv γ (h n) b (WithLp.ofLp x.1)))) := by
  obtain ⟨K, hK, hR⟩ := centFold_ratio_le_K K0 hK0 hE hF hU hUc hx₀ hLS
  refine ⟨K, hK, fun n u hu hδ x => ?_⟩
  set M := centModel hE hF hU hUc hx₀ hLS N η0 Δ noise h m hΔ hh hh1 hm
  set v := M.ptS n (WithLp.toLp 2 u)
  have hv : v ∈ cmTheta d x₀ U (h n) := M.ptS_mem n _
  have hvpt : v = M.pt n (WithLp.toLp 2 u) := by simp only [v, P3FoldModelN.ptS, ite_eq_left hu]
  have hδ' : |(jetOf v).2.2 - x₀.2.2| * Real.log (1 / h n) ≤ K0 := by
    rw [hvpt, centModel_beta_sub]; exact hδ
  obtain ⟨h1, h2⟩ := hR (h n) (hh n) (hh1 n) v hv hδ' (WithLp.ofLp x.1)
  have hF0 : M.toFoldCov.F n 0 M.toFoldCov.η0 = foldE (h n) (fun ω => Real.exp (L x₀ ω)) :=
    centModel_F_zero hE hF hU hUc hx₀ hLS N η0 Δ noise h m hΔ hh hh1 hm n _
  refine ⟨fun a => ?_, fun a b => ?_⟩
  · rw [P3FoldModelN.DrN_single, hF0]
    show |Δ n a * foldSum (h n) (fun η => Real.exp (L (cent x₀.2.2 (h n) v) η) *
      pd L (cent x₀.2.2 (h n) v) (centLin (h n) (EuclideanSpace.single a 1)) η) (WithLp.ofLp x.1) /
        foldSum (h n) (fun ω => Real.exp (L x₀ ω)) (WithLp.ofLp x.1)| ≤ _
    rw [mul_div_assoc, abs_mul, abs_of_pos (hΔ n a)]
    have := mul_le_mul_of_nonneg_left (h1 a) (hΔ n a).le
    linarith
  · rw [P3FoldModelN.D2rN_single, hF0]
    show |Δ n a * Δ n b * foldSum (h n) (centD2 L x₀.2.2 (h n) v a b) (WithLp.ofLp x.1) /
        foldSum (h n) (fun ω => Real.exp (L x₀ ω)) (WithLp.ofLp x.1)| ≤ _
    rw [mul_div_assoc, abs_mul, abs_of_pos (mul_pos (hΔ n a) (hΔ n b))]
    have := mul_le_mul_of_nonneg_left (h2 a b) (mul_pos (hΔ n a) (hΔ n b)).le
    linarith

/-- **`lem:pc-symb`(b) for `centModel`, the ratio clauses of (V2)**: one `C_b` such that on
`𝒰ₙ = {u : ϑ₀ + Δₙu ∈ Θ'ₙ, |Δ_ββu_β|log(1/h) ≤ 1}`, `|∂_ar_u| ≤ C_bΔ_aaM^h_a` and
`|∂_a∂_br_u| ≤ C_bΔ_aaΔ_bbM^h_aM^h_b`. -/
theorem centModel_ratio_bounds :
    ∃ Cb : ℝ, 0 ≤ Cb ∧ ∀ n (u : Fin (p + 2) → ℝ),
      (centModel hE hF hU hUc hx₀ hLS N η0 Δ noise h m hΔ hh hh1 hm).pt n (WithLp.toLp 2 u) ∈
        (centModel hE hF hU hUc hx₀ hLS N η0 Δ noise h m hΔ hh hh1 hm).Θ' n →
      |Δ n (Fin.succ (Fin.last p)) * u (Fin.succ (Fin.last p))| * Real.log (1 / h n) ≤ 1 → ∀ x : E × Fin 2,
      (∀ a, |(centModel hE hF hU hUc hx₀ hLS N η0 Δ noise h m hΔ hh hh1 hm).DrN n u η0 x (Pi.single a 1)| ≤
        Cb * (Δ n a * centEnv γ (h n) a (WithLp.ofLp x.1))) ∧
      (∀ a b, |(centModel hE hF hU hUc hx₀ hLS N η0 Δ noise h m hΔ hh hh1 hm).D2rN (centD2N L x₀ h) n a u η0 x
          (Pi.single b 1)| ≤
        Cb * ((Δ n a * centEnv γ (h n) a (WithLp.ofLp x.1)) * (Δ n b * centEnv γ (h n) b (WithLp.ofLp x.1)))) := by
  apply centModel_ratio_bounds_K (K0 := 1) (hK0 := zero_le_one)

/-- the measurability clause of (V2) for `centModel`: `x ↦ ∂_ar_u(x)` is measurable for every `u`. -/
lemma centModel_DrN_measurable (n : ℕ) (u : Fin (p + 2) → ℝ) (a : Fin (p + 2)) :
    Measurable (fun x : E × Fin 2 =>
      (centModel hE hF hU hUc hx₀ hLS N η0 Δ noise h m hΔ hh hh1 hm).DrN n u η0 x (Pi.single a 1)) := by
  set M := centModel hE hF hU hUc hx₀ hLS N η0 Δ noise h m hΔ hh hh1 hm
  simp_rw [P3FoldModelN.DrN_single]
  have hv : M.ptS n (WithLp.toLp 2 u) ∈ cmTheta d x₀ U (h n) := M.ptS_mem n _
  have hg : Measurable (M.dθ n (M.ptS n (WithLp.toLp 2 u)) a) := by
    show Measurable fun ω => Real.exp (L (cent x₀.2.2 (h n) (M.ptS n (WithLp.toLp 2 u))) ω) *
      pd L (cent x₀.2.2 (h n) (M.ptS n (WithLp.toLp 2 u))) (centLin (h n) (EuclideanSpace.single a 1)) ω
    exact (hE.cont _ hv.1.1).measurable.mul (measurable_pd_of_mem hE hF hU hv.1.1 _)
  exact (((P3FoldModelN.foldE_meas hg (M.h n)).comp measurable_fst).const_mul _).div
    ((M.F_zero_meas n).comp measurable_fst)

/-- coordinates of `ϑ₀ + Δₙu` -/
lemma centModel_pt_apply (n : ℕ) (u : Fin (p + 2) → ℝ) (i : Fin (p + 2)) :
    (centModel hE hF hU hUc hx₀ hLS N η0 Δ noise h m hΔ hh hh1 hm).pt n (WithLp.toLp 2 u) i =
      (ofJet x₀ : P3Vec (p + 2)) i + Δ n i * u i := rfl

lemma dist_lt_of_abs_sub {x x₀ : Jet p} {ρ : ℝ} (hρ : 0 < ρ) (h1 : |x.1 - x₀.1| < ρ)
    (h2 : ∀ j, |x.2.1 j - x₀.2.1 j| < ρ) (h3 : |x.2.2 - x₀.2.2| < ρ) : dist x x₀ < ρ := by
  rw [Prod.dist_eq, max_lt_iff, Prod.dist_eq, max_lt_iff, dist_pi_lt_iff hρ]
  simp only [Real.dist_eq]; exact ⟨h1, h2, h3⟩

/-- **(P)-type ball clause for the shrunken `𝒰ₙ`**: if `Δₙ → 0` and `Δ_ββlog(1/h) → 0`, every closed ball lies
eventually in `𝒰ₙ = {u : ϑ₀ + Δₙu ∈ Θ'ₙ, |Δ_ββu_β|log(1/h) ≤ 1}`. -/
theorem centModel_ball_sub (hΔ0 : ∀ a, Tendsto (fun n => Δ n a) atTop (𝓝 0))
    (hΔlog : Tendsto (fun n => Δ n (Fin.succ (Fin.last p)) * Real.log (1 / h n)) atTop (𝓝 0)) (T : ℝ) :
    ∀ᶠ n in atTop, Metric.closedBall (0 : Fin (p + 2) → ℝ) T ⊆
      {u | (centModel hE hF hU hUc hx₀ hLS N η0 Δ noise h m hΔ hh hh1 hm).pt n (WithLp.toLp 2 u) ∈
        (centModel hE hF hU hUc hx₀ hLS N η0 Δ noise h m hΔ hh hh1 hm).Θ' n ∧
        |Δ n (Fin.succ (Fin.last p)) * u (Fin.succ (Fin.last p))| * Real.log (1 / h n) ≤ 1} := by
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hU x₀ hx₀
  have heps : 0 < cmEps d x₀ := by have := hE.decay; unfold cmEps; linarith
  set κ := min (min ρ 1) (cmEps d x₀ / 2)
  have hκ : 0 < κ := lt_min (lt_min hρ one_pos) (by linarith)
  have hκρ : κ ≤ ρ := (min_le_left _ _).trans (min_le_left _ _)
  have hκ1 : κ ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hκε : κ ≤ cmEps d x₀ / 2 := min_le_right _ _
  set T' := max T 0
  set S : ℕ → ℝ := fun n => ∑ a, |Δ n a| + |Δ n (Fin.succ (Fin.last p)) * Real.log (1 / h n)|
  have hS : Tendsto S atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => ∑ a, |Δ n a|) atTop (𝓝 (∑ _a : Fin (p + 2), |(0 : ℝ)|)) :=
      tendsto_finsetSum _ fun a _ => (hΔ0 a).abs
    have := h1.add hΔlog.abs
    simp only [abs_zero, Finset.sum_const_zero, add_zero] at this
    exact this
  have hpos : 0 < κ / (3 * (T' + 1)) := div_pos hκ (by positivity)
  filter_upwards [hS.eventually (gt_mem_nhds hpos)] with n hn u hu
  rw [Metric.mem_closedBall, dist_zero_right] at hu
  have hT' : 0 ≤ T' := le_max_right _ _
  have hua : ∀ a, |u a| ≤ T' := fun a => ((norm_le_pi_norm u a).trans hu).trans (le_max_left _ _)
  have hS0 : ∀ a, |Δ n a| ≤ S n := fun a => by
    have := Finset.single_le_sum (f := fun a => |Δ n a|) (fun a _ => abs_nonneg _) (Finset.mem_univ a)
    simp only [S]; linarith [abs_nonneg (Δ n (Fin.succ (Fin.last p)) * Real.log (1 / h n))]
  have hSl : |Δ n (Fin.succ (Fin.last p)) * Real.log (1 / h n)| ≤ S n := by
    simp only [S]; linarith [Finset.sum_nonneg fun a (_ : a ∈ Finset.univ) => abs_nonneg (Δ n a)]
  have hST : S n * T' < κ / 3 := by
    have h1 : S n * T' ≤ S n * (T' + 1) := by
      have : 0 ≤ S n := (abs_nonneg _).trans (hS0 0)
      nlinarith
    have h2 : S n * (T' + 1) < κ / 3 := by
      have := (lt_div_iff₀ (by positivity : (0:ℝ) < 3 * (T' + 1))).1 hn
      linarith
    linarith
  have hb : ∀ a, |Δ n a * u a| < κ / 3 := fun a => by
    rw [abs_mul]
    have := mul_le_mul (hS0 a) (hua a) (abs_nonneg _) ((abs_nonneg _).trans (hS0 a))
    linarith
  have hbl : |Δ n (Fin.succ (Fin.last p)) * u (Fin.succ (Fin.last p)) * Real.log (1 / h n)| < κ / 3 := by
    rw [mul_right_comm, abs_mul]
    have := mul_le_mul hSl (hua (Fin.succ (Fin.last p))) (abs_nonneg _) ((abs_nonneg _).trans hSl)
    linarith
  have hlog0 : 0 ≤ Real.log (1 / h n) := Real.log_nonneg (by rw [le_div_iff₀ (hh n)]; linarith [hh1 n])
  refine ⟨?_, ?_⟩
  · set M := centModel hE hF hU hUc hx₀ hLS N η0 Δ noise h m hΔ hh hh1 hm
    set y := cent x₀.2.2 (h n) (M.pt n (WithLp.toLp 2 u))
    have hpt : ∀ i, WithLp.ofLp (M.pt n (WithLp.toLp 2 u)) i =
        WithLp.ofLp (ofJet x₀ : P3Vec (p + 2)) i + Δ n i * u i := fun i => rfl
    have j0 : WithLp.ofLp (ofJet x₀ : P3Vec (p + 2)) 0 = x₀.1 := by simp [ofJet]
    have jθ : ∀ j, WithLp.ofLp (ofJet x₀ : P3Vec (p + 2)) (Fin.succ (Fin.castSucc j)) = x₀.2.1 j := fun j => by
      simp [ofJet]
    have jβ : WithLp.ofLp (ofJet x₀ : P3Vec (p + 2)) (Fin.succ (Fin.last p)) = x₀.2.2 := by simp [ofJet]
    have e1 : y.1 - x₀.1 = Δ n 0 * u 0 +
        2 * (Δ n (Fin.succ (Fin.last p)) * u (Fin.succ (Fin.last p))) * Real.log (1 / h n) := by
      simp only [y, cent, jetOf, hpt, j0, jβ]; ring
    have e2 : ∀ j, y.2.1 j - x₀.2.1 j = Δ n (Fin.succ (Fin.castSucc j)) * u (Fin.succ (Fin.castSucc j)) := fun j => by
      simp only [y, cent, jetOf, hpt, jθ]; ring
    have e3 : y.2.2 - x₀.2.2 = Δ n (Fin.succ (Fin.last p)) * u (Fin.succ (Fin.last p)) := by
      simp only [y, cent, jetOf, hpt, jβ]; ring
    have hd : dist y x₀ < κ := by
      refine dist_lt_of_abs_sub hκ ?_ (fun j => ?_) ?_
      · rw [e1]
        have h1 := hb 0
        have h2 : |2 * (Δ n (Fin.succ (Fin.last p)) * u (Fin.succ (Fin.last p))) * Real.log (1 / h n)| < 2 * (κ / 3) := by
          rw [mul_assoc, abs_mul, abs_two]; linarith
        have := abs_add_le (Δ n 0 * u 0) (2 * (Δ n (Fin.succ (Fin.last p)) * u (Fin.succ (Fin.last p))) * Real.log (1 / h n))
        linarith
      · rw [e2]; linarith [hb (Fin.succ (Fin.castSucc j))]
      · rw [e3]; linarith [hb (Fin.succ (Fin.last p))]
    refine ⟨⟨hball (hd.trans_le hκρ), hd.trans_le hκ1⟩, ?_⟩
    show |(jetOf (M.pt n (WithLp.toLp 2 u))).2.2 - x₀.2.2| < cmEps d x₀ / 2
    rw [centModel_beta_sub]; linarith [hb (Fin.succ (Fin.last p))]
  · rw [← abs_of_nonneg hlog0, ← abs_mul]; linarith

/-- **(V2) of `lem:pc-local`, E–G case, for `centModel`** (`L2PcLocalSymbEnv`): with envelopes `M^h_a = centEnv`,
on `𝒰ₙ = {u : ϑ₀ + Δₙu ∈ Θ'ₙ, |Δ_ββu_β|log(1/h) ≤ 1}`, for any `C_s`, `ρ`, when `Δₙ → 0` and
`Δ_ββlog(1/h) → 0`. -/
theorem centModel_l2PcLocalSymbEnv (hΔ0 : ∀ a, Tendsto (fun n => Δ n a) atTop (𝓝 0))
    (hΔlog : Tendsto (fun n => Δ n (Fin.succ (Fin.last p)) * Real.log (1 / h n)) atTop (𝓝 0)) :
    ∃ Cb : ℝ, 0 ≤ Cb ∧ ∀ (Cs : ℝ) (ρ : ℕ → E × Fin 2 → ℝ),
      P3FoldCov.L2PcLocalSymbEnv
        ((centModel hE hF hU hUc hx₀ hLS N η0 Δ noise h m hΔ hh hh1 hm).l2Rep
          (centModel hE hF hU hUc hx₀ hLS N η0 Δ noise h m hΔ hh hh1 hm).DrN
          ((centModel hE hF hU hUc hx₀ hLS N η0 Δ noise h m hΔ hh hh1 hm).D2rN (centD2N L x₀ h))
          (fun n a x => Cs * (Δ n a * P3FoldCov.l2EnvG (fun n a ω => centEnv γ (h n) a ω) n a x)) ρ)
        Δ (fun n a ω => centEnv γ (h n) a ω) Cb
        (fun n => {u | (centModel hE hF hU hUc hx₀ hLS N η0 Δ noise h m hΔ hh hh1 hm).pt n (WithLp.toLp 2 u) ∈
          (centModel hE hF hU hUc hx₀ hLS N η0 Δ noise h m hΔ hh hh1 hm).Θ' n ∧
          |Δ n (Fin.succ (Fin.last p)) * u (Fin.succ (Fin.last p))| * Real.log (1 / h n) ≤ 1}) := by
  obtain ⟨Cb, hCb, hR⟩ := centModel_ratio_bounds hE hF hU hUc hx₀ hLS N η0 Δ noise h m hΔ hh hh1 hm
  refine ⟨Cb, hCb, fun Cs ρ => ⟨fun T => centModel_ball_sub hE hF hU hUc hx₀ hLS N η0 Δ noise h m hΔ hh hh1 hm
    hΔ0 hΔlog T, fun n a u => (centModel_DrN_measurable hE hF hU hUc hx₀ hLS N η0 Δ noise h m hΔ hh hh1 hm
      n u a).aestronglyMeasurable, Eventually.of_forall fun n u hu x => ?_⟩⟩
  obtain ⟨h1, h2⟩ := hR n u hu.1 hu.2 x
  exact ⟨centModel_r_hasFDerivAt hE hF hU hUc hx₀ hLS N η0 Δ noise h m hΔ hh hh1 hm _ _ ρ n u hu.1 x,
    fun a => centModel_DrN_hasFDerivAt hE hF hU hUc hx₀ hLS N η0 Δ noise h m hΔ hh hh1 hm n u hu.1 x a,
    h1, h2⟩

end centModelRatio

end MLEJets.Bridge
