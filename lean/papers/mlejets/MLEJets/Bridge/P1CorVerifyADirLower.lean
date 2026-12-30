import MLEJets.LowerIntegralCond
import MLEJets.Bridge.P1CorVerifyADir
import MLEJets.Bridge.P1CorVerifyA

/-!
# `cor:verify`(a) with several boundary coordinates: the lower bound along each direction

Paper: main text, Corollary `cor:verify`(a) (`ass:L`(iii): `|ω|^{d/2}s_j(ω) − σ_j(ω/|ω|) → 0`, `𝒜 = ∫_S σσᵀ`),
proof via `thm:gdlan`(a) and `gd-thm:lower` (`supp/part1.tex`).

General:
* `dir_lim_comb`: the directional expansion passes to `s_w = ∑w_js_j`, `σ_w = ∑w_jσ_j`.
* `boundaryScoreAssI_dir`: the score `s_w` satisfies the integral form of `gd-ass:boundary` (`BoundaryScoreAssI`,
  one coordinate, `γ = d/2`) with `A|S^{d-1}| = wᵀ𝒜w` (`logShell_dir_unif`, `env_of_dir`).
* `P2effInfo_fin_one`: for one coordinate the efficient information is the information.
* `embW`, `P1CovData.restrW`, `restrDrEW`: the one-parameter submodel `u ↦ F(u w)` along a direction `w`;
  `restrW_info`: its information is `wᵀIₙw` (`quad_info_eq_trace`).

Paper-specific:
* `P1ScoreFamily.Iθ_dir_lower`: on `ass:design` designs of `n` distinct points in `D`, for every direction `w` and
  `ε > 0`, eventually `(1 − ε)κ(w) log n ≤ wᵀIₙw`, `κ(w) = |D̄|wᵀ𝒜w/{2d(2π)^d}` (`gd_thm_lower_paperI` on the
  submodel along `w`).

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.Part1Lower

open Filter Topology MeasureTheory Set GaussianLean GaussianLean.R1
open scoped Matrix

variable {d q : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The directional expansion `|ω|^{d/2}s_j − σ_j(ω̂) → 0` passes to linear combinations (here with error `≤ 1`). -/
lemma dir_lim_comb {s σ : Fin q → E → ℝ}
    (hlim : ∀ η > 0, ∃ R : ℝ, ∀ j ω, R ≤ ‖ω‖ → |‖ω‖ ^ ((d : ℝ) / 2) * s j ω - dirN (σ j) ω| ≤ η)
    (w : Fin q → ℝ) :
    ∃ R : ℝ, ∀ ω : E, R ≤ ‖ω‖ →
      |‖ω‖ ^ ((d : ℝ) / 2) * (∑ j, w j * s j ω) - dirN (fun x => ∑ j, w j * σ j x) ω| ≤ 1 := by
  have hS : 0 ≤ ∑ j, |w j| := Finset.sum_nonneg fun j _ => abs_nonneg _
  obtain ⟨R, hR⟩ := hlim (1 / (1 + ∑ j, |w j|)) (by positivity)
  refine ⟨R, fun ω hω => ?_⟩
  have e : ‖ω‖ ^ ((d : ℝ) / 2) * (∑ j, w j * s j ω) - dirN (fun x => ∑ j, w j * σ j x) ω =
      ∑ j, w j * (‖ω‖ ^ ((d : ℝ) / 2) * s j ω - dirN (σ j) ω) := by
    simp only [dirN, Finset.mul_sum, mul_sub, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [e]
  calc |∑ j, w j * (‖ω‖ ^ ((d : ℝ) / 2) * s j ω - dirN (σ j) ω)|
      ≤ ∑ j, |w j| * (1 / (1 + ∑ j, |w j|)) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hR j ω hω) (abs_nonneg _)
    _ = (∑ j, |w j|) / (1 + ∑ j, |w j|) := by rw [← Finset.sum_mul]; ring
    _ ≤ 1 := by rw [div_le_one (by positivity)]; linarith

/-- **`gd-ass:boundary` (integral form) for a directional boundary score.** If the scores `s_j` are differentiable,
bounded, with `‖∇s_j‖ ≤ C_g w_{d/2+1}`, and `|ω|^{d/2}s_j(ω) − σ_j(ω/|ω|) → 0` uniformly in `j` with `σ_j` bounded
measurable (`ass:L`(iii)), then for every direction `w` the score `s_w = ∑w_js_j` satisfies `BoundaryScoreAssI` (one
coordinate, `γ = d/2`) with `A = wᵀ𝒜w/|S^{d-1}|`, `𝒜 = gramDir σ`. -/
theorem boundaryScoreAssI_dir (hd : 0 < d) {s σ : Fin q → E → ℝ} (hdiff : ∀ j, Differentiable ℝ (s j))
    {Cb M Cg : ℝ} (hsb : ∀ j ω, |s j ω| ≤ Cb)
    (hgrad : ∀ j ω, ‖fderiv ℝ (s j) ω‖ ≤ Cg * wP ((d : ℝ) / 2 + 1) ω)
    (hσm : ∀ j, Measurable (σ j)) (hσb : ∀ j ω, |σ j ω| ≤ M)
    (hlim : ∀ η > 0, ∃ R : ℝ, ∀ j ω, R ≤ ‖ω‖ → |‖ω‖ ^ ((d : ℝ) / 2) * s j ω - dirN (σ j) ω| ≤ η)
    (w : Fin q → ℝ) :
    BoundaryScoreAssI d 1 0 (fun _ ω => ∑ j, w j * s j ω) (fun _ => (d : ℝ) / 2)
      (w ⬝ᵥ (gramDir σ *ᵥ w) / Vd d) := by
  have hV := Vd_pos hd
  have hS : 0 ≤ ∑ j, |w j| := Finset.sum_nonneg fun j _ => abs_nonneg _
  have hdw : Differentiable ℝ (fun ω => ∑ j, w j * s j ω) :=
    Differentiable.fun_sum fun j _ => (hdiff j).const_mul (w j)
  have hbw : ∀ ω, |∑ j, w j * s j ω| ≤ ∑ j, |w j| * Cb := fun ω =>
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hsb j ω) (abs_nonneg _))
  have hσw : ∀ ω, |∑ j, w j * σ j ω| ≤ ∑ j, |w j| * M := fun ω =>
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hσb j ω) (abs_nonneg _))
  refine
    { diff := fun _ => hdw
      bdd := ⟨∑ j, |w j| * Cb, fun _ ω => hbw ω⟩
      γJ := rfl
      γa := fun a ha => (ha (Subsingleton.elim a 0)).elim
      grad := ⟨∑ j, |w j| * Cg, fun _ ω => ?_⟩
      envJ := ?_
      logJ := ?_
      env := ⟨0, fun a ha => (ha (Subsingleton.elim a 0)).elim⟩
      blow := ⟨1, one_pos, Eventually.of_forall fun K a ha => (ha (Subsingleton.elim a 0)).elim⟩
      gram := ⟨1, one_pos, Eventually.of_forall fun K x => by
        have : IsEmpty {i : Fin 1 // i ≠ 0} := ⟨fun i => i.2 (Subsingleton.elim _ _)⟩
        simp [dotProduct, Finset.univ_eq_empty]⟩ }
  · -- gradient
    have hF : HasFDerivAt (fun ω => ∑ j, w j * s j ω) (∑ j, w j • fderiv ℝ (s j) ω) ω :=
      HasFDerivAt.fun_sum fun j _ => ((hdiff j ω).hasFDerivAt.const_mul (w j))
    rw [hF.fderiv]
    have hw0 : 0 ≤ wP ((d : ℝ) / 2 + 1) ω := by unfold wP; positivity
    calc ‖∑ j, w j • fderiv ℝ (s j) ω‖ ≤ ∑ j, ‖w j • fderiv ℝ (s j) ω‖ := norm_sum_le _ _
      _ ≤ ∑ j, |w j| * (Cg * wP ((d : ℝ) / 2 + 1) ω) := Finset.sum_le_sum fun j _ => by
          rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left (hgrad j ω) (abs_nonneg _)
      _ = (∑ j, |w j| * Cg) * wP ((d : ℝ) / 2 + 1) ω := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring
  · -- envelope
    obtain ⟨C, hC0, hC⟩ := env_of_dir (g := fun ω => ∑ j, w j * s j ω) hbw hσw (dir_lim_comb hlim w)
    exact ⟨C, hC0, fun ω => hC ω⟩
  · -- log-shell lower bound
    intro ε hε
    set S : ℝ := ∑ j, w j ^ 2
    have hS0 : 0 ≤ S := Finset.sum_nonneg fun j _ => sq_nonneg _
    have hsm : ∀ j, Measurable (s j) := fun j => (hdiff j).continuous.measurable
    have h := logShell_dir_unif hd hsm hsb hσm hσb hlim (ε / (1 + S)) (by positivity)
    filter_upwards [h, eventually_ge_atTop 1] with K hK hK1
    have hL : 0 ≤ Real.log K := Real.log_nonneg hK1
    have h1 := (abs_le.1 (hK w)).1
    have hAV : w ⬝ᵥ (gramDir σ *ᵥ w) / Vd d * Vd d = w ⬝ᵥ (gramDir σ *ᵥ w) := div_mul_cancel₀ _ hV.ne'
    have h2 : ε / (1 + S) * S ≤ ε := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
    have h3 : ε / (1 + S) * S * Real.log K ≤ ε * Real.log K := mul_le_mul_of_nonneg_right h2 hL
    rw [hAV]
    change (w ⬝ᵥ (gramDir σ *ᵥ w) - ε) * Real.log K ≤
      ∫ ω in (closedAnnulus 1 K : Set E), (∑ j, w j * s j ω) ^ 2
    nlinarith

/-- For one coordinate the efficient information is the information. -/
lemma P2effInfo_fin_one (I : Matrix (Fin 1) (Fin 1) ℝ) : GaussianLean.Skeleton.P2effInfo I 0 = I 0 0 := by
  have h : ∀ w : {w : Fin 1 → ℝ // w 0 = 1}, w.1 ⬝ᵥ (I *ᵥ w.1) = I 0 0 := fun w => by
    have hw : w.1 = fun _ => 1 := funext fun i => by rw [Subsingleton.elim i 0, w.2]
    rw [hw]; simp [dotProduct, Matrix.mulVec]
  have : Nonempty {w : Fin 1 → ℝ // w 0 = 1} := ⟨⟨fun _ => 1, rfl⟩⟩
  unfold GaussianLean.Skeleton.P2effInfo
  simp only [h, ciInf_const]

end MLEJets.Part1Lower

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Set Real Matrix GaussianLean Metric

variable {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- `t ↦ t w` as a continuous linear map `ℝ¹ → ℝ^q`. -/
noncomputable def embW {q : ℕ} (w : Fin q → ℝ) : (Fin 1 → ℝ) →L[ℝ] (Fin q → ℝ) :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).smulRight w

@[simp] lemma embW_apply {q : ℕ} (w : Fin q → ℝ) (u : Fin 1 → ℝ) : embW w u = u 0 • w := rfl

namespace P1CovData

variable {q : ℕ} (C : P1CovData q N d)

/-- **The submodel along a direction `w`**: `F'(u) = F(u₀w)`. -/
noncomputable def restrW (w : Fin q → ℝ) : P1CovData 1 N d where
  K := C.K
  x := C.x
  η0 := C.η0
  F n u η := C.F n (embW w u) η
  f0 := C.f0
  F_zero n := by simp only [map_zero]; exact C.F_zero n
  f0_pos := C.f0_pos
  f0_meas := C.f0_meas
  F_int n u η := C.F_int n _ η
  F_meas n u η := C.F_meas n _ η

/-- The derivative symbols of the submodel along `w`. -/
noncomputable def restrDrEW (w : Fin q → ℝ) (DrE : ℕ → (Fin q → ℝ) → N → E → ((Fin q → ℝ) →L[ℝ] ℝ)) :
    ℕ → (Fin 1 → ℝ) → N → E → ((Fin 1 → ℝ) →L[ℝ] ℝ) :=
  fun n u η ω => (DrE n (embW w u) η ω).comp (embW w)

lemma restrDrEW_single (w : Fin q → ℝ) (DrE : ℕ → (Fin q → ℝ) → N → E → ((Fin q → ℝ) →L[ℝ] ℝ)) (n : ℕ)
    (u : Fin 1 → ℝ) (η : N) (ω : E) (b : Fin 1) :
    restrDrEW w DrE n u η ω (Pi.single b 1) = DrE n (embW w u) η ω w := by
  rw [Subsingleton.elim b 0]; simp [restrDrEW]

/-- **The information of the submodel along `w` is `wᵀIₙw`.** -/
theorem restrW_info (w : Fin q → ℝ) (hx : ∀ n, Function.Injective (C.x n)) (hpos : ∀ n u η ω, 0 < C.F n u η ω)
    {DrE : ℕ → (Fin q → ℝ) → N → E → ((Fin q → ℝ) →L[ℝ] ℝ)}
    (hdri : ∀ n η a, Integrable fun ω => DrE n 0 η ω (Pi.single a 1) * C.f0 ω) (n : ℕ) :
    ((C.restrW w).toCovData hx (fun n u η ω => hpos n _ η ω) (restrDrEW w DrE)).info n C.η0 0 0 =
      w ⬝ᵥ ((C.toCovData hx hpos DrE).info n C.η0 *ᵥ w) := by
  rw [quad_info_eq_trace hx hpos hdri]
  have hS : (C.restrW w).Sig n 0 C.η0 = specCov volume (C.x n) C.f0 := by
    simp only [P1CovData.Sig, restrW, map_zero]; rw [C.F_zero n]
  have hdS : (C.restrW w).dSigE (restrDrEW w DrE) n C.η0 0 =
      specCov volume (C.x n) (fun ω => sv DrE n C.η0 w ω * C.f0 ω) := by
    simp only [P1CovData.dSigE, restrDrEW_single, map_zero]; rfl
  simp only [CovData.info, of_apply, P1CovData.toCovData]
  rw [hS, hdS]
  rfl

end P1CovData

namespace P1ScoreFamily

variable {q : ℕ} (P : P1ScoreFamily q N d)

set_option maxHeartbeats 1000000 in
/-- **`cor:verify`(a), several boundary coordinates: the lower bound along each direction.** On designs of `n`
distinct points in a bounded `D` (`|∂D| = 0`, `|D̄| > 0`) satisfying `ass:design`, with `f₀` satisfying the density
part of `gd-ass:boundary`, and boundary scores `s_j = ∂_j log f` (differentiable, `‖∇s_j‖ ≤ C_g w_{d/2+1}`) with the
directional expansion `|ω|^{d/2}s_j(ω) − σ_j(ω/|ω|) → 0` (`ass:L`(iii), `σ_j` bounded measurable, uniformly in `j`):
for every direction `w` and `ε > 0`, eventually `(1 − ε)κ(w) log n ≤ wᵀIₙw` with `κ(w) = |D̄|wᵀ𝒜w/{2d(2π)^d}`,
`𝒜 = ∫_S σσᵀ` (`gramDir`). -/
theorem Iθ_dir_lower (hd : 0 < d) {x : ∀ n, Fin n → E} (hx : ∀ n, Function.Injective (x n))
    {D : Set E} (hD : Bornology.IsBounded D) (hfr : volume (frontier D) = 0)
    (hvol : 0 < (volume (closure D)).toReal) (hdes : Part1Lower.AssDesign D x)
    {β : ℝ} (hDen : Part1Lower.BoundaryDensityAss d (fun ω => Real.exp (P.ℓ P.θ0 P.η0 ω)) β)
    (hdiff : ∀ j, Differentiable ℝ (P.sc j)) {Cg : ℝ}
    (hgrad : ∀ j ω, ‖fderiv ℝ (P.sc j) ω‖ ≤ Cg * GaussianLean.R1.wP ((d : ℝ) / 2 + 1) ω)
    {σ : Fin q → E → ℝ} {M : ℝ} (hσm : ∀ j, Measurable (σ j)) (hσb : ∀ j ω, |σ j ω| ≤ M)
    (hlim : ∀ η > 0, ∃ R : ℝ, ∀ j ω, R ≤ ‖ω‖ → |‖ω‖ ^ ((d : ℝ) / 2) * P.sc j ω - Part1Lower.dirN (σ j) ω| ≤ η)
    (w : Fin q → ℝ) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      (1 - ε) * ((volume (closure D)).toReal * (w ⬝ᵥ (Part1Lower.gramDir σ *ᵥ w)) / (2 * d * (2 * π) ^ d) *
        Real.log n) ≤ w ⬝ᵥ (P.Iθ (fun n => n) x hx n *ᵥ w) := by
  intro ε hε
  have hV := Part1Lower.Vd_pos hd
  have hsb : ∀ j ω, |P.sc j ω| ≤ P.Cℓ := fun j ω =>
    (P.sc_abs_le j ω).trans (mul_le_of_le_one_right P.Cℓ_nonneg (wN_le_one (P.γ_nonneg j) _))
  have hB := Part1Lower.boundaryScoreAssI_dir hd hdiff hsb hgrad hσm hσb hlim w
  have hA0 : 0 ≤ w ⬝ᵥ (Part1Lower.gramDir σ *ᵥ w) := by
    rw [← Part1Lower.integral_sphere_sq_eq_gram hσm hσb w]
    exact integral_nonneg fun y => sq_nonneg _
  set C := P.cov (fun n => n) x one
  have hdri0 : ∀ n η a, Integrable fun ω => P.DrE one n 0 η ω (Pi.single a 1) * C.f0 ω :=
    P1CovData.integrable_dSig_of_dom (C := C) (P.DrE one) (fun n η a => P.hdr one n a 0 η)
      (P.hdom (fun n => n) x one)
  have hsum : ∀ n η ω, P.DrE one n 0 η ω w = ∑ j, w j * P.DrE one n 0 η ω (Pi.single j 1) := fun n η ω =>
    P1CovData.sv_eq_sum (P.DrE one) n η w ω
  have H := Part1Lower.gd_thm_lower_paperI hd 0 hB (div_nonneg hA0 hV.le)
    (fun _ ω => by simp only [P.sc_even]) (C.restrW w) hDen
    (fun ω => by show Real.exp _ = Real.exp _; rw [P.even]) hx (fun n u η ω => exp_pos _)
    (DrE := P1CovData.restrDrEW w (P.DrE one))
    (fun n η a => by
      simp only [P1CovData.restrDrEW_single, map_zero, hsum]
      exact Finset.measurable_sum _ fun j _ => (P.hdr one n j 0 η).const_mul _)
    (fun n η a => by
      simp only [P1CovData.restrDrEW_single, map_zero, hsum, Finset.sum_mul]
      refine integrable_finsetSum _ fun j _ => ?_
      simp only [mul_assoc]
      exact (hdri0 n η j).const_mul _)
    (fun n b ω => by
      simp only [P1CovData.restrDrEW_single, map_zero, hsum]
      exact Finset.sum_congr rfl fun j _ => congrArg (w j * ·) (P.DrE_one_truth n j ω))
    hD hfr hvol hdes (eventually_gt_atTop 0) ε hε
  filter_upwards [H] with n hn
  rw [Part1Lower.P2effInfo_fin_one] at hn
  have hI := C.restrW_info w hx (fun _ _ _ _ => exp_pos _) hdri0 n
  have e : (volume (closure D)).toReal * (w ⬝ᵥ (Part1Lower.gramDir σ *ᵥ w) / Part1Lower.Vd d) *
      Part1Lower.Vd d = (volume (closure D)).toReal * (w ⬝ᵥ (Part1Lower.gramDir σ *ᵥ w)) := by
    rw [mul_assoc, div_mul_cancel₀ _ hV.ne']
  rw [e] at hn
  exact hn.trans (le_of_eq hI)

end P1ScoreFamily

end MLEJets.Bridge

namespace MLEJets.Part1Lower

open Filter Topology Matrix

/-- Polarization: for a symmetric matrix, `M_ij = ½((e_i+e_j)ᵀM(e_i+e_j) − e_iᵀMe_i − e_jᵀMe_j)`. -/
lemma entry_eq_polar {q : ℕ} (M : Matrix (Fin q) (Fin q) ℝ) (hM : M.IsSymm) (i j : Fin q) :
    M i j = ((Pi.single i 1 + Pi.single j 1 : Fin q → ℝ) ⬝ᵥ (M *ᵥ (Pi.single i 1 + Pi.single j 1)) -
      (Pi.single i 1 : Fin q → ℝ) ⬝ᵥ (M *ᵥ Pi.single i 1) - (Pi.single j 1 : Fin q → ℝ) ⬝ᵥ (M *ᵥ Pi.single j 1)) / 2 := by
  have hji : M j i = M i j := by
    have := congrFun (congrFun hM i) j
    simpa [Matrix.transpose_apply] using this
  simp only [mulVec_add, dotProduct_add, add_dotProduct, mulVec_single_one, single_one_dotProduct,
    Matrix.col_apply, Matrix.transpose_apply]
  rw [hji]; ring

/-- `wᵀMw = ∑_i∑_j w_iM_ijw_j` bounded by `max|M_ij|·(∑|w_i|)²`. -/
lemma abs_quad_le {q : ℕ} (M : Matrix (Fin q) (Fin q) ℝ) {δ : ℝ} (hM : ∀ i j, |M i j| ≤ δ) (w : Fin q → ℝ) :
    |w ⬝ᵥ (M *ᵥ w)| ≤ δ * (∑ j, |w j|) ^ 2 := by
  have e : w ⬝ᵥ (M *ᵥ w) = ∑ i, ∑ j, w i * M i j * w j := by
    simp only [dotProduct, mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [e, sq, Finset.sum_mul_sum, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul, abs_mul]
  have := hM i j
  calc |w i| * |M i j| * |w j| ≤ |w i| * δ * |w j| := by gcongr
    _ = δ * (|w i| * |w j|) := by ring

/-- **Pointwise to uniform for quadratic forms.** If for every direction `w`,
`|wᵀIₙw − (wᵀBw)Lₙ| ≤ εLₙ` eventually (for every `ε > 0`), with `Iₙ`, `B` symmetric and `Lₙ ≥ 0`, then
`|wᵀIₙw − (wᵀBw)Lₙ| ≤ ε|w|²Lₙ` eventually, uniformly in `w` (polarization on the finitely many `e_i`, `e_i + e_j`).
This turns per-direction two-sided bounds into the uniform inputs `hup`, `hlo` of `gdlan_a_assembly`. -/
theorem quad_unif_of_pointwise {q : ℕ} (I : ℕ → Matrix (Fin q) (Fin q) ℝ) (hI : ∀ n, (I n).IsSymm)
    (B : Matrix (Fin q) (Fin q) ℝ) (hB : B.IsSymm) (L : ℕ → ℝ) (hL : ∀ᶠ n in atTop, 0 ≤ L n)
    (h : ∀ w : Fin q → ℝ, ∀ ε > 0, ∀ᶠ n in atTop, |w ⬝ᵥ (I n *ᵥ w) - (w ⬝ᵥ (B *ᵥ w)) * L n| ≤ ε * L n) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ w : Fin q → ℝ,
      |w ⬝ᵥ (I n *ᵥ w) - (w ⬝ᵥ (B *ᵥ w)) * L n| ≤ ε * (∑ j, w j ^ 2) * L n := by
  intro ε hε
  set δ : ℝ := ε / (2 * (q + 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  have hall : ∀ᶠ n in atTop, ∀ v : Fin q × Fin q,
      |(Pi.single v.1 1 + Pi.single v.2 1 : Fin q → ℝ) ⬝ᵥ (I n *ᵥ (Pi.single v.1 1 + Pi.single v.2 1)) -
        ((Pi.single v.1 1 + Pi.single v.2 1 : Fin q → ℝ) ⬝ᵥ (B *ᵥ (Pi.single v.1 1 + Pi.single v.2 1))) * L n| ≤
        δ * L n ∧
      |(Pi.single v.1 1 : Fin q → ℝ) ⬝ᵥ (I n *ᵥ Pi.single v.1 1) -
        ((Pi.single v.1 1 : Fin q → ℝ) ⬝ᵥ (B *ᵥ Pi.single v.1 1)) * L n| ≤ δ * L n :=
    eventually_all.2 fun v => (h _ δ hδ0).and (h _ δ hδ0)
  filter_upwards [hall, hL] with n hn hLn w
  -- entrywise bound
  have hent : ∀ i j, |(I n - L n • B) i j| ≤ 3 / 2 * δ * L n := by
    intro i j
    rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, entry_eq_polar _ (hI n), entry_eq_polar _ hB]
    have h1 := (hn (i, j)).1
    have h2 := (hn (i, i)).2
    have h3 := (hn (j, j)).2
    simp only at h1 h2 h3
    rw [abs_le] at h1 h2 h3 ⊢
    constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
  have e : w ⬝ᵥ (I n *ᵥ w) - (w ⬝ᵥ (B *ᵥ w)) * L n = w ⬝ᵥ ((I n - L n • B) *ᵥ w) := by
    rw [sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, smul_eq_mul, mul_comm]
  rw [e]
  refine (abs_quad_le _ hent w).trans ?_
  have hq := sum_abs_sq_le w
  have hS : 0 ≤ ∑ j, w j ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
  have hc : 3 / 2 * δ * L n * (q : ℝ) ≤ ε * L n := by
    have : 3 / 2 * δ * (q : ℝ) ≤ ε := by
      rw [hδ, show 3 / 2 * (ε / (2 * ((q : ℝ) + 1))) * (q : ℝ) = ε * (3 * q / (4 * (q + 1))) by field_simp; ring]
      refine mul_le_of_le_one_right hε.le ?_
      rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg q : (0 : ℝ) ≤ q)]
    nlinarith
  calc 3 / 2 * δ * L n * (∑ j, |w j|) ^ 2 ≤ 3 / 2 * δ * L n * (q * ∑ j, w j ^ 2) :=
        mul_le_mul_of_nonneg_left hq (by positivity)
    _ = 3 / 2 * δ * L n * q * ∑ j, w j ^ 2 := by ring
    _ ≤ ε * L n * ∑ j, w j ^ 2 := mul_le_mul_of_nonneg_right hc hS
    _ = ε * (∑ j, w j ^ 2) * L n := by ring

end MLEJets.Part1Lower

namespace MLEJets.Bridge.P1ScoreFamily

open MeasureTheory Filter Topology Real Matrix GaussianLean

variable {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {d q : ℕ} (P : P1ScoreFamily q N d)

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The information matrix of the family is symmetric (trace cyclicity). -/
lemma Iθ_isSymm (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → E) (hx : ∀ n, Function.Injective (x n)) (n : ℕ) :
    (P.Iθ K x hx n).IsSymm :=
  Matrix.IsSymm.ext fun a b => by
    simp only [Iθ, CovData.info, of_apply]
    set S := ((P.cov K x one).toCovData hx (fun _ _ _ _ => Real.exp_pos _) (P.DrE one)).Sig n 0 P.η0
    set X := ((P.cov K x one).toCovData hx (fun _ _ _ _ => Real.exp_pos _) (P.DrE one)).dSig n P.η0 a
    set Y := ((P.cov K x one).toCovData hx (fun _ _ _ _ => Real.exp_pos _) (P.DrE one)).dSig n P.η0 b
    rw [show S⁻¹ * Y * S⁻¹ * X = (S⁻¹ * Y) * (S⁻¹ * X) by simp only [Matrix.mul_assoc], trace_mul_comm]
    simp only [Matrix.mul_assoc]

set_option maxHeartbeats 1000000 in
/-- **`cor:verify`(a), several boundary coordinates: from per-direction upper bounds to the uniform two-sided
bound.** Under the hypotheses of `Iθ_dir_lower`, if for every direction `w` the upper bound
`wᵀIₙw ≤ (κ_Dwᵀ𝒜w + ε)log n` holds eventually (`κ_D = |D̄|/{2d(2π)^d}`; the named input `hupw`, step 2 of the plan:
`gd-cor:rates`(c) for a directional score), then uniformly in `w`,
`|wᵀIₙw − κ_D(wᵀ𝒜w)log n| ≤ ε|w|² log n` eventually: the inputs `hup`, `hlo` of `gdlan_a_assembly` (with
`t_n(w) = 2wᵀIₙw`, `c_D = 2κ_D`). -/
theorem Iθ_dir_unif_of_upper (hd : 0 < d) {x : ∀ n, Fin n → E} (hx : ∀ n, Function.Injective (x n))
    {D : Set E} (hD : Bornology.IsBounded D) (hfr : volume (frontier D) = 0)
    (hvol : 0 < (volume (closure D)).toReal) (hdes : Part1Lower.AssDesign D x)
    {β : ℝ} (hDen : Part1Lower.BoundaryDensityAss d (fun ω => Real.exp (P.ℓ P.θ0 P.η0 ω)) β)
    (hdiff : ∀ j, Differentiable ℝ (P.sc j)) {Cg : ℝ}
    (hgrad : ∀ j ω, ‖fderiv ℝ (P.sc j) ω‖ ≤ Cg * GaussianLean.R1.wP ((d : ℝ) / 2 + 1) ω)
    {σ : Fin q → E → ℝ} {M : ℝ} (hσm : ∀ j, Measurable (σ j)) (hσb : ∀ j ω, |σ j ω| ≤ M)
    (hlim : ∀ η > 0, ∃ R : ℝ, ∀ j ω, R ≤ ‖ω‖ → |‖ω‖ ^ ((d : ℝ) / 2) * P.sc j ω - Part1Lower.dirN (σ j) ω| ≤ η)
    (hupw : ∀ w : Fin q → ℝ, ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      w ⬝ᵥ (P.Iθ (fun n => n) x hx n *ᵥ w) ≤
        ((volume (closure D)).toReal / (2 * d * (2 * π) ^ d) * (w ⬝ᵥ (Part1Lower.gramDir σ *ᵥ w)) + ε) *
          Real.log n) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ w : Fin q → ℝ,
      |w ⬝ᵥ (P.Iθ (fun n => n) x hx n *ᵥ w) -
        (volume (closure D)).toReal / (2 * d * (2 * π) ^ d) * (w ⬝ᵥ (Part1Lower.gramDir σ *ᵥ w)) * Real.log n| ≤
        ε * (∑ j, w j ^ 2) * Real.log n := by
  set κD : ℝ := (volume (closure D)).toReal / (2 * d * (2 * π) ^ d) with hκD
  have hκ0 : 0 ≤ κD := by positivity
  have hB : (κD • Part1Lower.gramDir σ).IsSymm := (Part1Lower.gramDir_symm σ).smul κD
  have hquad : ∀ w : Fin q → ℝ, w ⬝ᵥ ((κD • Part1Lower.gramDir σ) *ᵥ w) =
      κD * (w ⬝ᵥ (Part1Lower.gramDir σ *ᵥ w)) := fun w => by
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
  have hlogn : ∀ᶠ n : ℕ in atTop, 0 ≤ Real.log n :=
    (eventually_ge_atTop 1).mono fun n hn => Real.log_nonneg (by exact_mod_cast hn)
  have H := Part1Lower.quad_unif_of_pointwise (fun n => P.Iθ (fun n => n) x hx n)
    (fun n => P.Iθ_isSymm _ x hx n) _ hB (fun n => Real.log n) hlogn (fun w ε hε => by
      have hA0 : 0 ≤ w ⬝ᵥ (Part1Lower.gramDir σ *ᵥ w) := by
        rw [← Part1Lower.integral_sphere_sq_eq_gram hσm hσb w]
        exact integral_nonneg fun y => sq_nonneg _
      set a := κD * (w ⬝ᵥ (Part1Lower.gramDir σ *ᵥ w))
      have ha0 : 0 ≤ a := mul_nonneg hκ0 hA0
      filter_upwards [hupw w ε hε, P.Iθ_dir_lower hd hx hD hfr hvol hdes hDen hdiff hgrad hσm hσb hlim w
        (ε / (a + 1)) (by positivity), hlogn] with n hu hl hL
      have e : (volume (closure D)).toReal * (w ⬝ᵥ (Part1Lower.gramDir σ *ᵥ w)) / (2 * d * (2 * π) ^ d) = a := by
        simp only [a, hκD]; ring
      rw [e] at hl
      rw [hquad, abs_le]
      have h1 : ε / (a + 1) * a ≤ ε := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
      have h2 : ε / (a + 1) * a * Real.log n ≤ ε * Real.log n := mul_le_mul_of_nonneg_right h1 hL
      constructor <;> nlinarith)
  intro ε hε
  filter_upwards [H ε hε] with n hn w
  have := hn w
  rwa [hquad] at this

end MLEJets.Bridge.P1ScoreFamily
