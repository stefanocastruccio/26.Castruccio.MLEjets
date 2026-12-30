import MLEJets.Bridge.QuadPaper_57d
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Real Metric Matrix Set
open scoped Topology
namespace RvS
open GaussianLean GaussianLean.R1 MLEJets MLEJets.Bridge MLEJets.Bridge.P1ScoreFamily MLEJets.QuadR57d MLEJets.QuadCoupR53e
open GaussianLean.Skeleton (P2effInfo)
variable {d q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N]

/-- Increasing nonnegative quadratic forms, each direction eventually positive: eventually positive definite. -/
theorem posDef_of_mono {I : ℕ → Matrix (Fin q) (Fin q) ℝ} (hs : ∀ n, (I n).IsSymm)
    (hmono : ∀ m n, m ≤ n → ∀ v, v ⬝ᵥ (I m *ᵥ v) ≤ v ⬝ᵥ (I n *ᵥ v))
    (hpos : ∀ v, v ≠ 0 → ∃ n, 0 < v ⬝ᵥ (I n *ᵥ v)) : ∀ᶠ n in atTop, (I n).PosDef := by
  have hc : ∀ n, Continuous fun v : Fin q → ℝ => v ⬝ᵥ (I n *ᵥ v) := fun n => by
    unfold dotProduct mulVec dotProduct; fun_prop
  let U : ℕ → Set (Fin q → ℝ) := fun n => {v | 0 < v ⬝ᵥ (I n *ᵥ v)}
  obtain ⟨n0, hn0⟩ := (isCompact_sphere (0 : Fin q → ℝ) 1).elim_directed_cover U
    (fun n => isOpen_lt continuous_const (hc n))
    (fun v hv => by
      have h0 : v ≠ 0 := by rintro rfl; simp at hv
      obtain ⟨n, hn⟩ := hpos v h0
      exact mem_iUnion.2 ⟨n, hn⟩)
    (directed_of_isDirected_le fun m n hmn v (hv : 0 < _) => lt_of_lt_of_le hv (hmono m n hmn v))
  filter_upwards [eventually_ge_atTop n0] with n hn
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (by rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]; exact hs n) fun v hv => ?_
  have hv' : 0 < ‖v‖ := norm_pos_iff.2 hv
  have h1 : 0 < (‖v‖⁻¹ • v) ⬝ᵥ (I n0 *ᵥ (‖v‖⁻¹ • v)) :=
    hn0 (by rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hv'.ne'])
  rw [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul] at h1
  have h2 := pos_of_mul_pos_right (pos_of_mul_pos_right h1 (inv_pos.2 hv').le) (inv_pos.2 hv').le
  simpa [star_trivial] using lt_of_lt_of_le h2 (hmono n0 n hn v)

/-- `vᵀI_nv = ½tr(Σ⁻¹Σ_vΣ⁻¹Σ_v)`, `Σ_v` the matrix of `s_vf₀`, `s_v = ∑v_as_a`. -/
lemma quad_Iθ (P : P1ScoreFamily q N d) {x : ∀ n, Fin n → EuclideanSpace ℝ (Fin d)}
    (hx : ∀ n, Function.Injective (x n)) (n : ℕ) (v : Fin q → ℝ) :
    v ⬝ᵥ (P.Iθ (fun n => n) x hx n *ᵥ v) =
      ((specCov volume (x n) fun ω => Real.exp (P.ℓ P.θ0 P.η0 ω))⁻¹ *
        specCov volume (x n) (fun ω => (∑ a, v a * P.sc a ω) * Real.exp (P.ℓ P.θ0 P.η0 ω)) *
        (specCov volume (x n) fun ω => Real.exp (P.ℓ P.θ0 P.η0 ω))⁻¹ *
        specCov volume (x n) (fun ω => (∑ a, v a * P.sc a ω) * Real.exp (P.ℓ P.θ0 P.η0 ω))).trace / 2 := by
  set C := P.cov (fun n => n) x one
  have hpos : ∀ n u η ω, 0 < C.F n u η ω := fun _ _ _ _ => Real.exp_pos _
  have hdri : ∀ (n : ℕ) (_ : N) b, Integrable fun ω => P.DrE one n 0 P.η0 ω (Pi.single b 1) * C.f0 ω := fun n _ b => by
    have e : (fun ω => P.DrE one n 0 P.η0 ω (Pi.single b 1) * C.f0 ω) =
        fun ω => P.sc b ω * Real.exp (P.ℓ P.θ0 P.η0 ω) := funext fun ω => by rw [P.DrE_one_truth]; rfl
    rw [e]; exact P.integrable_sc_mul b
  have h := P1CovData.quad_info_eq_trace (C := C) hx hpos (DrE := fun n u _ ω => P.DrE one n u P.η0 ω) hdri n v
  have e2 : (fun ω => P1CovData.sv (fun n u (_ : N) ω => P.DrE one n u P.η0 ω) n C.η0 v ω * C.f0 ω) =
      fun ω => (∑ a, v a * P.sc a ω) * Real.exp (P.ℓ P.θ0 P.η0 ω) := funext fun ω => by
    rw [P1CovData.sv_eq_sum]; simp only [P.DrE_one_truth]; rfl
  rw [e2] at h
  rw [← info_frozen_57d P hx n]
  exact h

lemma quad_mono (P : P1ScoreFamily q N d) {Θ' : ℕ → EuclideanSpace ℝ (Fin d)}
    (hx : ∀ n, Function.Injective (firstN_53e n Θ')) (m n : ℕ) (hmn : m ≤ n) (v : Fin q → ℝ) :
    v ⬝ᵥ (P.Iθ (fun n => n) (fun n => firstN_53e n Θ') hx m *ᵥ v) ≤
      v ⬝ᵥ (P.Iθ (fun n => n) (fun n => firstN_53e n Θ') hx n *ᵥ v) := by
  rw [quad_Iθ, quad_Iθ]
  have e : firstN_53e m Θ' = firstN_53e n Θ' ∘ Fin.castLE hmn := rfl
  rw [e, GaussianLean.specCov_comp, GaussianLean.specCov_comp]
  exact div_le_div_of_nonneg_right (trace_info_submatrix_le _ _
    (specCov_posDef (hx n) (P.integrable_exp _ _) fun _ => Real.exp_pos _) (specCov_symm _ _) _
    (Fin.castLE_injective hmn)) (by norm_num)

lemma wP_anti {g g' : ℝ} (h : g ≤ g') (ω : EuclideanSpace ℝ (Fin d)) : R1.wP g' ω ≤ R1.wP g ω := by
  unfold R1.wP; exact Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg ω]) (by linarith)

set_option maxHeartbeats 4000000 in
/-- A direction `v ≠ 0` supported on coordinates of order `< d/2` has positive information for large `n`. -/
lemma dir_pos (P : P1ScoreFamily q N d) (hd : 0 < d) {v : Fin q → ℝ} (hv : v ≠ 0)
    (hγv : ∀ a, v a ≠ 0 → P.γ a < (d : ℝ) / 2)
    (hdiff : ∀ a, Differentiable ℝ (P.sc a)) {Cg : ℝ} (hgrad : ∀ a ω, ‖fderiv ℝ (P.sc a) ω‖ ≤ Cg * R1.wP (P.γ a + 1) ω)
    (hfd : Differentiable ℝ fun ω => Real.exp (P.ℓ P.θ0 P.η0 ω)) {Cl : ℝ}
    (hlog : ∀ ω (k : Fin d), |fderiv ℝ (fun ξ => Real.log (Real.exp (P.ℓ P.θ0 P.η0 ξ))) ω
      (EuclideanSpace.single k 1)| ≤ Cl / (1 + ‖ω‖))
    (hbl : ∃ cb > 0, ∀ᶠ K' : ℝ in atTop, ∀ a,
      cb * ∫ ω in (closedAnnulus 1 K' : Set (EuclideanSpace ℝ (Fin d))), (1 + ‖ω‖) ^ (-(2 * P.γ a)) ≤
      ∫ ω in (closedAnnulus 1 K' : Set (EuclideanSpace ℝ (Fin d))), P.sc a ω ^ 2)
    (hgr : ∃ lam > 0, ∀ᶠ K' : ℝ in atTop, ∀ v : Fin q → ℝ,
      lam * ∑ a, v a ^ 2 * ∫ ω in (closedAnnulus 1 K' : Set (EuclideanSpace ℝ (Fin d))), P.sc a ω ^ 2 ≤
        ∫ ω in (closedAnnulus 1 K' : Set (EuclideanSpace ℝ (Fin d))), (∑ a, v a * P.sc a ω) ^ 2)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hfr : volume (frontier D) = 0)
    (hvol : 0 < (volume (closure D)).toReal)
    {x : ∀ n, Fin n → EuclideanSpace ℝ (Fin d)} (hx : ∀ n, Function.Injective (x n)) (hxD : ∀ n j, x n j ∈ D)
    (hdes : Part1Lower.AssDesign D x) : ∃ n, 0 < v ⬝ᵥ (P.Iθ (fun n => n) x hx n *ᵥ v) := by
  classical
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  obtain ⟨a₀, ha₀⟩ : ∃ a, v a ≠ 0 := by by_contra h; push Not at h; exact hv (funext h)
  obtain ⟨b, hbm, hbmin⟩ := (Finset.univ.filter fun a => v a ≠ 0).exists_min_image P.γ ⟨a₀, by simp [ha₀]⟩
  have hb : v b ≠ 0 := by simpa using hbm
  have hmin : ∀ a, v a ≠ 0 → P.γ b ≤ P.γ a := fun a ha => hbmin a (by simp [ha])
  set C := P.cov (fun n => n) x one
  have hpos : ∀ n u η ω, 0 < C.F n u η ω := fun _ _ _ _ => Real.exp_pos _
  have hE : Part1Lower.AssEllipP d C.f0 (P.s / 2) :=
    ⟨by linarith [P.s_gt], fun ω => by simp only [C, cov, P.even], hfd.continuous,
      ⟨P.c0, P.C0, P.c0_pos, fun ω => ⟨by rw [show 2 * (P.s / 2) = P.s by ring]; exact P.lo ω,
        by rw [show 2 * (P.s / 2) = P.s by ring]; exact P.hi ω⟩⟩⟩
  set sv : EuclideanSpace ℝ (Fin d) → ℝ := fun ω => ∑ a, v a * P.sc a ω with hsv
  have henv0 : ∀ a ω, |P.sc a ω| ≤ P.Cℓ * R1.wP (P.γ a) ω := fun a ω => by
    have h := P.b1 P.θ0 P.θ0_mem P.η0 P.η0_mem a ω
    simp only [wN, abs_norm] at h
    exact h
  have hwP : ∀ g (ω : EuclideanSpace ℝ (Fin d)), 0 ≤ R1.wP g ω := fun g ω => by unfold R1.wP; positivity
  have henv : ∀ ω, |sv ω| ≤ (∑ a, |v a| * P.Cℓ) * R1.wP (P.γ b) ω := fun ω => by
    rw [Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
    rw [abs_mul, mul_assoc]
    by_cases ha : v a = 0
    · simp [ha]
    · exact mul_le_mul_of_nonneg_left ((henv0 a ω).trans
        (mul_le_mul_of_nonneg_left (wP_anti (hmin a ha) ω) P.Cℓ_nonneg)) (abs_nonneg _)
  have hsd : Differentiable ℝ sv := by
    have : ∀ a ∈ Finset.univ, Differentiable ℝ fun ω => v a * P.sc a ω := fun a _ => (hdiff a).const_mul _
    exact Differentiable.fun_sum this
  have hgr' : ∀ ω, ‖fderiv ℝ sv ω‖ ≤ (∑ a, |v a| * |Cg|) * R1.wP (P.γ b + 1) ω := fun ω => by
    have e : fderiv ℝ sv ω = ∑ a, v a • fderiv ℝ (P.sc a) ω := by
      rw [hsv, fderiv_fun_sum fun a _ => ((hdiff a) ω).const_mul _]
      exact Finset.sum_congr rfl fun a _ => fderiv_const_mul ((hdiff a) ω) _
    rw [e, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
    rw [norm_smul, Real.norm_eq_abs, mul_assoc]
    by_cases ha : v a = 0
    · simp [ha]
    · refine mul_le_mul_of_nonneg_left ((hgrad a ω).trans ?_) (abs_nonneg _)
      exact (mul_le_mul_of_nonneg_right (le_abs_self _) (hwP _ _)).trans
        (mul_le_mul_of_nonneg_left (wP_anti (by linarith [hmin a ha]) ω) (abs_nonneg _))
  have hbl' : ∃ cb > 0, ∀ᶠ K : ℝ in atTop,
      cb * ∫ ω in (closedAnnulus 1 K : Set (EuclideanSpace ℝ (Fin d))), (1 + ‖ω‖) ^ (-(2 * P.γ b)) ≤
      ∫ ω in (closedAnnulus 1 K : Set (EuclideanSpace ℝ (Fin d))), sv ω ^ 2 := by
    obtain ⟨cb, hcb, h1⟩ := hbl
    obtain ⟨lam, hlam, h2⟩ := hgr
    refine ⟨lam * (v b ^ 2 * cb), by positivity, ?_⟩
    filter_upwards [h1, h2] with K h1 h2
    refine le_trans ?_ (h2 v)
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hlam.le
    refine le_trans ?_ (Finset.single_le_sum (f := fun a => v a ^ 2 *
      ∫ ω in (closedAnnulus 1 K : Set (EuclideanSpace ℝ (Fin d))), P.sc a ω ^ 2)
      (fun a _ => mul_nonneg (sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _)) (Finset.mem_univ b))
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (h1 b) (sq_nonneg _)
  let A : (Fin q → ℝ) →L[ℝ] (Fin q → ℝ) := (ContinuousLinearMap.proj b : (Fin q → ℝ) →L[ℝ] ℝ).smulRight v
  let Dr : ℕ → (Fin q → ℝ) → N → EuclideanSpace ℝ (Fin d) → ((Fin q → ℝ) →L[ℝ] ℝ) :=
    fun n u _ ω => (P.DrE one n u P.η0 ω).comp A
  have hDr : ∀ (n : ℕ) (η : N) ω, Dr n 0 η ω (Pi.single b 1) = sv ω := fun n η ω => by
    have hA : A (Pi.single b 1) = v := by simp [A]
    show P.DrE one n 0 P.η0 ω (A (Pi.single b 1)) = _
    rw [hA]
    have := P1CovData.sv_eq_sum (DrE := fun n u (_ : N) ω => P.DrE one n u P.η0 ω) n P.η0 v ω
    simp only [P.DrE_one_truth] at this
    exact this
  have hsvi : Integrable fun ω => sv ω * C.f0 ω := by
    have e : (fun ω => sv ω * C.f0 ω) = fun ω => ∑ a, v a * (P.sc a ω * Real.exp (P.ℓ P.θ0 P.η0 ω)) := funext fun ω => by
      simp only [sv, Finset.sum_mul, mul_assoc]; rfl
    rw [e]; exact integrable_finsetSum _ fun a _ => (P.integrable_sc_mul a).const_mul _
  have h := Part1Lower.IntR53k.designs_ii_intermediate_nl_53k hd (s := fun _ => sv) (γ := fun _ => P.γ b) C hE hfd hlog b
    (P.γ_nonneg b) (hγv b hb) henv hsd hgr' hbl' (fun ω => by simp only [sv, P.sc_even]) hx hpos (DrE := Dr)
    (fun n η => by simp only [hDr]; exact hsd.continuous.measurable) (fun n η => by simp only [hDr]; exact hsvi)
    (fun n ω => hDr n P.η0 ω) hD hfr hvol (fun n => rfl) hxD hdes
  have hq : ∀ n, (C.toCovData hx hpos Dr).info n C.η0 b b = v ⬝ᵥ (P.Iθ (fun n => n) x hx n *ᵥ v) := fun n => by
    rw [quad_Iθ]
    have e : (fun ω => Dr n 0 C.η0 ω (Pi.single b 1) * C.f0 ω) = fun ω => sv ω * Real.exp (P.ℓ P.θ0 P.η0 ω) :=
      funext fun ω => by rw [hDr n P.η0]; rfl
    have e0 : C.F n 0 C.η0 = fun ω => Real.exp (P.ℓ P.θ0 P.η0 ω) := C.F_zero n
    simp only [CovData.info, P1CovData.toCovData, P1CovData.dSigE, P1CovData.Sig, Matrix.of_apply]
    rw [e, e0]
    rfl
  have hlim : 0 < 1 - 2 * P.γ b / d := by
    have := hγv b hb
    rw [sub_pos, div_lt_one hdR]; linarith
  obtain ⟨n, hn, hn1⟩ := ((h.eventually (lt_mem_nhds hlim)).and (eventually_ge_atTop 0)).exists
  refine ⟨n, lt_of_le_of_ne ?_ fun h0 => ?_⟩
  · rw [quad_Iθ]
    exact div_nonneg (trace_inv_mul_inv_self_nonneg _ _ (specCov_posDef (hx n) (P.integrable_exp _ _) fun _ => Real.exp_pos _)
      (specCov_symm _ _)) (by norm_num)
  · rw [hq, ← h0] at hn; simp at hn
end RvS

namespace RvS
open GaussianLean GaussianLean.Skeleton.LK MLEJets.Bridge MLEJets.Bridge.P1ScoreFamily MLEJets.StratInfoR53i
open MLEJets.QuadCoupR53e AsymptoticStats.RandomDesign
open GaussianLean.ContPathR52s GaussianLean.ContPathR52x MLEJets.ContPathBridgeR52y MLEJets.ContPathBridgeR52s
open MLEJets.ContPathBridgeR52x MLEJets.ContPathBridgeR53b MLEJets.PolarR53e MLEJets.CorQuadR53q MLEJets.CorQuadR53s
open MLEJets.CorQuadR53t MLEJets.NRateR53s
open GaussianLean.Skeleton (P2effInfo)


open scoped NNReal
open MLEJets.QuadR57d
variable {d : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N]
local notation "E" => EuclideanSpace ℝ (Fin d)
set_option maxHeartbeats 8000000 in
/-- `prop:quad`(c), `γ_J = d/2`, design (I), almost surely: `I_n ≻ 0` for large `n`, and the limits for `1/(I_n⁻¹)_{JJ}`. -/
theorem quad_c_boundary_designI_inv {J : ℕ} {f χ : E → ℝ} {b e : Fin (J + 1) → E → ℝ}
    {μ : Fin (J + 1) → ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR L K₀ : ℝ}
    (HC : Microergodic.AssC b e β γ γR) (HAB : Microergodic.AssAB f b μ β γR) (hd : 0 < d)
    (hβd : (d : ℝ) < 2 * β) (hγ0 : γ 0 = 0) (hmono : StrictMono γ) (hγle : ∀ j, γ j ≤ d / 2)
    (hγR : (d : ℝ) / 2 < γR)
    (hχ : Taper.IsTaper χ) (hχ0 : ∃ t, χ t ≠ 0) (hL : 0 < L) (hK : 0 < K₀)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hDb : Bornology.IsBounded D) (hfr : volume (frontier D) = 0)
    (hvol : 0 < (volume (closure D)).toReal)
    -- design (I): density `ρ`, `ρ ≥ c·vol` on `D`, supported on `D`
    {ρ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure ρ] (hρac : ρ ≪ volume)
    (hρD : ρ Dᶜ = 0) {c : ℝ} (hc : 0 < c) (hlow : ENNReal.ofReal c • volume.restrict D ≤ ρ)
    -- design (II)
    {h : ℕ → ℝ} (hh : Tendsto h atTop (𝓝[>] 0)) (hhpos : ∀ m, 0 < h m)
    -- the family
    {q : ℕ} (P : P1ScoreLocal' q N d) {R : ℝ} (hR : 0 < R) {Θ : Set (Fin q → ℝ)} (hΘc : IsCompact Θ)
    (hΘcv : Convex ℝ Θ) (hΘU : Θ ⊆ P.U) (hΘ : Θ ∈ 𝓝 P.θ0)
    (hdiff : ∀ a, Differentiable ℝ fun ω : EuclideanSpace ℝ (Fin d) => P.Dℓ P.θ0 P.η0 ω (Pi.single a 1))
    (hgrad : ∃ Cg : ℝ, ∀ a (ω : EuclideanSpace ℝ (Fin d)),
      ‖fderiv ℝ (fun ω : EuclideanSpace ℝ (Fin d) => P.Dℓ P.θ0 P.η0 ω (Pi.single a 1)) ω‖ ≤ Cg * GaussianLean.R1.wP (P.γ a + 1) ω)
    (hfd : Differentiable ℝ fun ω => Real.exp (P.ℓ P.θ0 P.η0 ω)) {Cl : ℝ}
    (hlog : ∀ ω (k : Fin d), |fderiv ℝ (fun ξ => Real.log (Real.exp (P.ℓ P.θ0 P.η0 ξ))) ω
      (EuclideanSpace.single k 1)| ≤ Cl / (1 + ‖ω‖))
    (hbl : ∃ cb > 0, ∀ᶠ K' : ℝ in atTop, ∀ a,
      cb * ∫ ω in (closedAnnulus 1 K' : Set (EuclideanSpace ℝ (Fin d))), (1 + ‖ω‖) ^ (-(2 * P.γ a)) ≤
      ∫ ω in (closedAnnulus 1 K' : Set (EuclideanSpace ℝ (Fin d))), P.Dℓ P.θ0 P.η0 ω (Pi.single a 1) ^ 2)
    (hgr : ∃ lam > 0, ∀ᶠ K' : ℝ in atTop, ∀ v : Fin q → ℝ,
      lam * ∑ a, v a ^ 2 * ∫ ω in (closedAnnulus 1 K' : Set (EuclideanSpace ℝ (Fin d))), P.Dℓ P.θ0 P.η0 ω (Pi.single a 1) ^ 2 ≤
        ∫ ω in (closedAnnulus 1 K' : Set (EuclideanSpace ℝ (Fin d))), (∑ a, v a * P.Dℓ P.θ0 P.η0 ω (Pi.single a 1)) ^ 2)
    [FiniteDimensional ℝ N] [MeasurableSpace N] [BorelSpace N]
    -- the boundary coordinate, isotropic basis, `|ω|^{d/2}s_J → 1`
    (j : Fin (J + 1)) (hj : γ j = d / 2) (hiso : ∀ y ∈ sphere (0 : EuclideanSpace ℝ (Fin d)) 1, e j y / e 0 y = 1)
    (bI : Fin q) (hγb : P.γ bI = d / 2) (hγa : ∀ a, a ≠ bI → P.γ a < d / 2)
    (hlim : Tendsto (fun ω : EuclideanSpace ℝ (Fin d) => ‖ω‖ ^ ((d : ℝ) / 2) * P.Dℓ P.θ0 P.η0 ω (Pi.single bI 1))
      (Bornology.cobounded (EuclideanSpace ℝ (Fin d))) (𝓝 1))
    {aI aII : ℝ} (haI0 : 0 < aI) (haII0 : 0 < aII) {VI VII : ℕ → ℝ}
    (hVI : ∀ n : ℕ, VI n = kappaChi_53b L χ * ((GcContBd_52y e γ)⁻¹) j j /
      contD_53b b χ L K₀ (cutoff_53b aI ((n : ℝ) ^ (-(1 / (d : ℝ))))) j)
    (hVII : ∀ m, VII m = kappaChi_53b L χ * ((GcContBd_52y e γ)⁻¹) j j /
      contD_53b b χ L K₀ (cutoff_53b aII (h m)) j) :
    let eff := MLEJets.TaperEff.effTap volume χ D
    let Pe := (P1ScoreLocal.retΘ P.toLocal hΘc hΘcv hΘU (mem_of_mem_nhds hΘ)).extend R hR
    ∀ᵐ Θ' ∂(Measure.infinitePi fun _ : ℕ => ρ), ∃ hx : ∀ n, Function.Injective (firstN_53e n Θ'),
      (∀ᶠ n in atTop, (Pe.Iθ (fun n => n) (fun n => firstN_53e n Θ') hx n).PosDef) ∧
      Tendsto (fun n : ℕ => 1 / (Pe.Iθ (fun n => n) (fun n => firstN_53e n Θ') hx n)⁻¹ bI bI * VI n) atTop
        (𝓝 (1 / (aI * eff))) ∧
      Tendsto (fun n : ℕ => 1 / (Pe.Iθ (fun n => n) (fun n => firstN_53e n Θ') hx n)⁻¹ bI bI / Real.log n) atTop
        (𝓝 (kappaJ_57d D)) := by
  intro eff Pe
  set Dr := P1ScoreLocal.retΘ P.toLocal hΘc hΘcv hΘU (mem_of_mem_nhds hΘ)
  have hsc : ∀ a, Pe.sc a = fun ω => P.Dℓ P.θ0 P.η0 ω (Pi.single a 1) := fun a =>
    funext (P1ScoreLocal'.ret_sc_q P Dr hR a)
  have hℓ : ∀ ω, Pe.ℓ Pe.θ0 Pe.η0 ω = P.ℓ P.θ0 P.η0 ω := fun ω => P1ScoreLocal'.ret_ℓ_truth_q P Dr hR ω
  have hfd' : Differentiable ℝ fun ω => Real.exp (Pe.ℓ Pe.θ0 Pe.η0 ω) := by simp_rw [hℓ]; exact hfd
  have hlog' : ∀ ω (k : Fin d), |fderiv ℝ (fun ξ => Real.log (Real.exp (Pe.ℓ Pe.θ0 Pe.η0 ξ))) ω
      (EuclideanSpace.single k 1)| ≤ Cl / (1 + ‖ω‖) := by simp_rw [hℓ]; exact hlog
  have hκ : 0 < kappaJ_57d D := by
    have hB1 : 0 < (volume : Measure (EuclideanSpace ℝ (Fin d))).real (ball 0 1) :=
      ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
    have hdR : (0 : ℝ) < d := by exact_mod_cast hd
    unfold kappaJ_57d; positivity
  obtain ⟨hae, -, -⟩ := quad_c_boundary_paper_57d HC HAB hd hβd hγ0 hmono hγle hγR hχ hχ0 hL hK hDb hfr hvol hρac hρD hc hlow
    hh hhpos P hR hΘc hΘcv hΘU hΘ hdiff hgrad hfd hlog hbl hgr j hj hiso bI hγb hγa hlim haI0 haII0 hVI hVII
  obtain ⟨Cg, hCg⟩ := hgrad
  filter_upwards [hae, ae_mem_firstN_53e hρD, ae_assDesign_53e hd hDb hc hlow] with Θ' h0 hxD hdes
  obtain ⟨hx, h1, h2⟩ := h0
  have hq0 : ∀ n v, 0 ≤ v ⬝ᵥ (Pe.Iθ (fun n => n) (fun n => firstN_53e n Θ') hx n *ᵥ v) := fun n v => by
    rw [quad_Iθ]
    exact div_nonneg (trace_inv_mul_inv_self_nonneg _ _ (specCov_posDef (hx n) (Pe.integrable_exp _ _) fun _ => Real.exp_pos _)
      (specCov_symm _ _)) (by norm_num)
  have hPD : ∀ᶠ n in atTop, (Pe.Iθ (fun n => n) (fun n => firstN_53e n Θ') hx n).PosDef := by
    refine posDef_of_mono (fun n => Pe.Iθ_isSymm _ _ hx n) (fun m n hmn v => quad_mono Pe hx m n hmn v) fun v hv => ?_
    by_cases hvb : v bI = 0
    · exact dir_pos Pe hd hv (fun a ha => hγa a (by rintro rfl; exact ha hvb)) (fun a => by rw [hsc]; exact hdiff a) (Cg := Cg)
        (fun a ω => by rw [hsc]; exact hCg a ω) hfd' hlog' (by simp_rw [hsc]; exact hbl) (by simp_rw [hsc]; exact hgr)
        hDb hfr hvol hx hxD hdes
    · obtain ⟨n, hn, hn1⟩ := ((h2.eventually (lt_mem_nhds hκ)).and (eventually_ge_atTop 2)).exists
      have hl : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
      have he : 0 < P2effInfo (Pe.Iθ (fun n => n) (fun n => firstN_53e n Θ') hx n) bI := (div_pos_iff_of_pos_right hl).1 hn
      refine ⟨n, ?_⟩
      have h3 : P2effInfo (Pe.Iθ (fun n => n) (fun n => firstN_53e n Θ') hx n) bI ≤
          ((v bI)⁻¹ • v) ⬝ᵥ (Pe.Iθ (fun n => n) (fun n => firstN_53e n Θ') hx n *ᵥ ((v bI)⁻¹ • v)) :=
        ciInf_le ⟨0, by rintro _ ⟨w, rfl⟩; exact hq0 n w.1⟩
          (⟨(v bI)⁻¹ • v, by simp [hvb]⟩ : {w : Fin q → ℝ // w bI = 1})
      have h4 := he.trans_le h3
      rw [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, ← mul_assoc] at h4
      exact pos_of_mul_pos_right h4 (mul_self_nonneg _)
  refine ⟨hx, hPD, h1.congr' ?_, h2.congr' ?_⟩ <;> filter_upwards [hPD] with n hn <;> rw [p2effInfo_eq_57d hn bI]
end RvS
