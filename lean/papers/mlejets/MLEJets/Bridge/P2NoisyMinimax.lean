import MLEJets.NlPbConcrete
import MLEJets.Bridge.LamMinimax
import MLEJets.DeriveP23Score

/-!
# Part 2: the noisy model as covariance data, and the local asymptotic minimax bound at `η₀`

Paper: `sections/part2.tex`, `thm:part2`(b) ("no estimator of the jet and the noise variance does better than the
bound of Theorem `thm:efficiency`") at the true nuisance, and the minimax half of (a)(i) in its local form.

* `P2CovData.covData`: **the bridge** from the Part 2 noisy covariance data to the generic `CovData` of Part 1
  (`Σₙ(u,η) = Σ[f_{u,η}] + σ_ε²(u)I` in the coordinates `u`, `Σ'ₐ = ΔₙₐdSig`, the noise variance is one more
  coordinate), so that the Part 1 machinery (`CovData.toExper`, `LamMinimaxAt`, `onestep_of_l2RepAt`) applies.
  `covData_eq_cov`: it is the covariance data `P2IsCovModel.cov` of the skeleton model.
* `P2CovData.gaussCond0_covData`: `GaussCond0` for it from the skeleton conditions `P2GaussCond0`.
* `P2CovData.gaussCond0_of_l2Rep_localM`: `P2GaussCond0` from the `L²` form `LocalM` (as `lan_of_l2Rep_localM`).
* `P2CovData.covData_info`: `Γₙ(η₀)ₐ_b = ΔₙₐΔₙ_b Iₙ,ₐ_b`.
* `P2Atoms.triv`: placeholder atoms (the covariance data does not depend on them).
* `PosDef.one_le_diag_mul_inv_diag`: `Γ_JJ (Γ⁻¹)_JJ ≥ 1` for `Γ ≻ 0` (general).
* On the family: `noisy_gaussCond0`, `noisy_gaussCond0_natural` (copies of `noisy_lan`, `noisy_lan_natural` ending in
  `P2GaussCond0`), and **`noisy_lamMinimax_paper`**: `thm:part2`(b) at `η₀`, the local asymptotic minimax bound for
  **every** estimator and every bowl-shaped loss, on quasi-uniform designs from the paper's assumptions, with the
  norming `diag(Iₙ)^{-1/2}`; **`noisy_mse_paper`**: its squared-error form for each coordinate (the jet terms and the
  noise variance): the worst-case local MSE of `Δₙₐ⁻¹(ϑ̂ₐ - ϑₐ)` is asymptotically at least `1`, i.e. the MSE of
  `ϑ̂ₐ` is at least `Iₙ,ₐₐ⁻¹(1 + o(1))`.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton Metric
open GaussianLean.L2Noisy GaussianLean.L2Compression MLEJets.NlMass Module Set GaussianLean.R1 GaussianLean.Taper
  MLEJets.Part1Lower
open scoped ENNReal Matrix.Norms.L2Operator

/-! ### A general matrix fact -/

/-- For `Γ ≻ 0`: `1 ≤ Γ_JJ (Γ⁻¹)_JJ` (Cauchy–Schwarz for the form `xᵀΓy` at `e_J`, `Γ⁻¹e_J`). -/
theorem PosDef.one_le_diag_mul_inv_diag {ι : Type*} [Fintype ι] [DecidableEq ι] {Γ : Matrix ι ι ℝ}
    (hΓ : Γ.PosDef) (J : ι) : 1 ≤ Γ J J * Γ⁻¹ J J := by
  have hu : IsUnit Γ.det := hΓ.isUnit.map Matrix.detMonoidHom
  have hb : 0 < Γ⁻¹ J J := by
    have := hΓ.inv.diag_pos (i := J)
    simpa using this
  set b := Γ⁻¹ J J
  set e : ι → ℝ := Pi.single J 1
  set y : ι → ℝ := Γ⁻¹ *ᵥ e
  set z : ι → ℝ := e - b⁻¹ • y
  have hz := hΓ.posSemidef.dotProduct_mulVec_nonneg z
  have hsymm : Γᵀ = Γ := by
    have := hΓ.isHermitian.eq; rwa [conjTranspose_eq_transpose_of_trivial] at this
  have hΓy : Γ *ᵥ y = e := by simp only [y, mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec]
  have h1 : e ⬝ᵥ (Γ *ᵥ e) = Γ J J := by simp [e, dotProduct, mulVec, Pi.single_apply]
  have hee : e ⬝ᵥ e = 1 := by simp [e, dotProduct, Pi.single_apply]
  have hye : y ⬝ᵥ e = b := by simp [y, e, b, dotProduct, Pi.single_apply]
  have hyΓe : y ⬝ᵥ (Γ *ᵥ e) = 1 := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hsymm, hΓy, hee]
  have hexp : star z ⬝ᵥ (Γ *ᵥ z) = Γ J J - b⁻¹ := by
    simp only [star_trivial, z, mulVec_sub, mulVec_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, hΓy, h1, hee, hye, hyΓe]
    field_simp
    ring
  rw [hexp] at hz
  have : b⁻¹ ≤ Γ J J := by linarith
  calc (1 : ℝ) = b⁻¹ * b := (inv_mul_cancel₀ hb.ne').symm
    _ ≤ Γ J J * b := mul_le_mul_of_nonneg_right this hb.le

/-! ### Placeholder atoms -/

/-- Placeholder atoms of `P2Model` (the covariance data and the Gaussian laws do not depend on them). -/
def P2Atoms.triv (q r : ℕ) (N : ℕ → ℕ) : P2Atoms q r N where
  Lreml _ _ _ _ := 0
  specLo _ _ _ := 0
  specHi _ _ _ := 0
  sigR _ _ _ := 0
  sigD _ _ _ _ := 0
  bessel _ := True
  envL2 _ _ := 0
  envL4 _ _ := 0
  envSup _ _ _ := 0
  lowFreq _ _ := True
  envE _ _ _ := True
  nuis1 _ _ _ := True
  nuis2 _ _ _ := True
  baseB _ := True

namespace P2CovData

variable {q r d : ℕ} (C : P2CovData q r d)

/-- **The bridge**: the noisy covariance data as generic covariance data (`sec:lk-setting`), in the coordinates
`u ∈ ℝ^q` (jet and noise variance): `Σₙ(u,η) = Σ[f_{u,η}] + σ_ε²(u)I`, `Σ'ₐ(η) = ∂_{u_a}Σₙ = ΔₙₐdSig`. -/
def covData : CovData C.K q (P2Vec r) where
  Sig n u η := C.Sig n (WithLp.toLp 2 u) η
  dSig n η a := C.Δ n a • C.dSig n η a
  η₀ := C.η0
  Sig_pd n _ η := C.Sig_pd n _ η
  dSig_symm n η a := by rw [transpose_smul, C.dSig_symm]

/-- The bridge is the covariance data of the skeleton model (`P2IsCovModel.cov`). -/
lemma covData_eq_cov (A : P2Atoms q r C.K) : (C.isCovModel A).cov = C.covData := rfl

/-- `Σ'ₐ` of the bridge is the derivative of `t ↦ Σₙ(teₐ,η)` (`hasDeriv_Sig`). -/
lemma covData_isDeriv : C.covData.IsDeriv := by
  intro n η a
  have h := C.hasDeriv_Sig n η a
  refine h.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  show C.Sig n (WithLp.toLp 2 (t • Pi.single a 1)) η = C.Sig n (t • EuclideanSpace.single a 1) η
  congr 1

/-- **`Γₙ(η₀)` of the bridge** is the normed information of the skeleton: `ΔₙₐΔₙ_b Iₙ,ₐ_b`. -/
lemma covData_info (A : P2Atoms q r C.K) (n : ℕ) (a b : Fin q) :
    C.covData.info n C.covData.η₀ a b = C.Δ n a * C.Δ n b * (C.toModel A).Info n 0 (C.toModel A).η0 a b := by
  rw [(C.isCovModel A).Info_eq n]
  simp only [CovData.info, of_apply]
  show ((C.Sig n (WithLp.toLp 2 0) C.η0)⁻¹ * (C.Δ n a • C.dSig n C.η0 a) * (C.Sig n (WithLp.toLp 2 0) C.η0)⁻¹ *
      (C.Δ n b • C.dSig n C.η0 b)).trace / 2 = C.Δ n a * C.Δ n b *
      (((C.Sig n 0 C.η0)⁻¹ * C.dSig n C.η0 a * (C.Sig n 0 C.η0)⁻¹ * C.dSig n C.η0 b).trace / 2)
  rw [WithLp.toLp_zero]
  simp only [Matrix.mul_smul, Matrix.smul_mul, trace_smul, smul_eq_mul]
  ring

/-- **`GaussCond0` for the bridge** from the skeleton conditions `P2GaussCond0`. -/
theorem gaussCond0_covData (A : P2Atoms q r C.K)
    (h : P2GaussCond0 (C.toModel A) (fun n u => C.Sig n u C.η0) (fun n a => C.dSig n C.η0 a)) :
    GaussCond0 C.covData := by
  have eE : p2CovE (C.toModel A) (fun n u => C.Sig n u C.η0) = fun n u => C.covData.Ew n C.covData.η₀ u := by
    funext n u
    simp only [p2CovE, CovData.Ew, CovData.wh]
    show invSqrt (C.Sig n 0 C.η0) * C.Sig n (WithLp.toLp 2 u) C.η0 * (invSqrt (C.Sig n 0 C.η0))ᵀ - 1 =
      invSqrt (C.Sig n (WithLp.toLp 2 0) C.η0) * C.Sig n (WithLp.toLp 2 u) C.η0 *
        (invSqrt (C.Sig n (WithLp.toLp 2 0) C.η0))ᵀ - 1
    rw [WithLp.toLp_zero]
  have eD : p2CovD (C.toModel A) (fun n u => C.Sig n u C.η0) (fun n a => C.dSig n C.η0 a) =
      fun n a => C.covData.Dw n C.covData.η₀ a := by
    funext n a
    simp only [p2CovD, CovData.Dw, CovData.wh]
    show C.Δ n a • (invSqrt (C.Sig n 0 C.η0) * C.dSig n C.η0 a * (invSqrt (C.Sig n 0 C.η0))ᵀ) =
      invSqrt (C.Sig n (WithLp.toLp 2 0) C.η0) * (C.Δ n a • C.dSig n C.η0 a) *
        (invSqrt (C.Sig n (WithLp.toLp 2 0) C.η0))ᵀ
    rw [WithLp.toLp_zero, Matrix.mul_smul, Matrix.smul_mul]
  have hl := h.lan
  have hn := h.hnorm
  rw [eE, eD] at hl
  rw [eD] at hn
  exact ⟨hl, hn⟩

/-- **The minimax bound at `η₀` for the bridge** from `P2GaussCond0`. -/
theorem lamMinimaxAt_covData (A : P2Atoms q r C.K)
    (h : P2GaussCond0 (C.toModel A) (fun n u => C.Sig n u C.η0) (fun n a => C.dSig n C.η0 a)) :
    LamMinimaxAt C.covData.toExper C.covData.η₀ :=
  lamMinimaxAt_η₀_of_cov C.covData.isCovExper_toExper (C.gaussCond0_covData A h)

variable {C}

/-- **`P2GaussCond0` from the `L²` form `LocalM`** (the matrix conditions behind `lan_of_l2Rep_localM`). -/
theorem gaussCond0_of_l2Rep_localM (A : P2Atoms q r C.K) (Bs : C.RepBase)
    (DrE : ℕ → (Fin q → ℝ) → P2Vec r → (EuclideanSpace ℝ (Fin d) × Fin 2) ⊕ ℕ → ((Fin q → ℝ) →L[ℝ] ℝ))
    (D2rE : ℕ → Fin q → (Fin q → ℝ) → P2Vec r → (EuclideanSpace ℝ (Fin d) × Fin 2) ⊕ ℕ → ((Fin q → ℝ) →L[ℝ] ℝ))
    (Me : ℕ → Fin q → (EuclideanSpace ℝ (Fin d) × Fin 2) ⊕ ℕ → ℝ)
    (Dr0 : ∀ n a z, DrE n 0 C.η0 z (Pi.single a 1) = dSymb Bs n a z)
    (hFm : ∀ n u, Measurable (C.F n u C.η0)) (hdm : ∀ n a, Measurable (C.dF n C.η0 a))
    (K : ℝ) (hK : ∀ n a ω, |C.dF n C.η0 a ω| ≤ K * Bs.f0 ω)
    (hMm : ∀ n a, Measurable (Me n a)) (hMb : ∀ n a, ∃ B, ∀ z, |Me n a z| ≤ B)
    (hL : (C.l2Rep Bs DrE D2rE Me).LocalM) :
    P2GaussCond0 (C.toModel A) (fun n u => C.Sig n u C.η0) (fun n a => C.dSig n C.η0 a) := by
  have hR := l2Rep_Reg Bs DrE D2rE Me Dr0 hFm hdm hMm hMb
  set R := C.l2Rep Bs DrE D2rE Me
  have hRM : RepMatConcl R.E R.D R.Eeta R.Beta (∅ : Set (P2Vec r)) :=
    R.repMatConcl (w := fun _ => 0) (C₀ := 0) (d := 0) hL hR (fun η hη => absurd hη (Set.notMem_empty η))
  have hc := (C.isCovModel A).toP2IsCovAt
  have hW := C.l2Rep_whitens Bs DrE D2rE Me
  exact p2GaussCond0_of_repMat (M := C.toModel A) (Sig := fun n u => C.Sig n u C.η0)
    (dSig := fun n a => C.dSig n C.η0 a) hc hRM Bs.W (fun n => ⟨Bs.unit n, Bs.eq n⟩)
    (fun n u => (hW n).2.2 u C.η0)
    (Eventually.of_forall fun n a => by
      have e : R.D n a = l2Mat (noisyMeasN volume (C.K n)) (noisyBasisN Bs.f0 (C.x n) (Bs.W n)⁻¹ C.σ0sq)
          (dSymb Bs n a) := by
        simp only [L2Rep.D, L2Rep.dr]
        congr 1
        funext z
        exact Dr0 n a z
      rw [e, ← l2Rep_repD Bs n a (hdm n a) (hK n a)]
      rfl)

end P2CovData

namespace P1ScoreFamily

variable {q r d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

section Copies

variable (P : P1ScoreFamily q (P2Vec r) d) (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
  (Δ : ℕ → Fin (q + 1) → ℝ) (hΔ : ∀ n a, 0 < Δ n a) (σ0sq : ℝ) (hσ : 0 < σ0sq)

/-- `noisy_lan` with conclusion the matrix conditions `P2GaussCond0` (same proof). -/
theorem noisy_gaussCond0 [Nontrivial E] (A : P2Atoms (q + 1) r K) (hU : P.U ∈ 𝓝 P.θ0) {D : Set E}
    (hD : Bornology.IsBounded D) (hxD : ∀ n j, x n j ∈ D) (hK : ∀ᶠ n in atTop, 1 ≤ K n)
    (hΔ0 : ∀ a, Tendsto (fun n => Δ n a) atTop (𝓝 0))
    (hnJ : ∃ Cn : ℝ, ∀ᶠ n in atTop, ∀ j : Fin q, Δ n (Fin.castSucc j) ^ 2 * P.Jε K n j ≤ Cn)
    (hnE : ∃ Cn : ℝ, ∀ᶠ n in atTop, Δ n (Fin.last q) ^ 2 * (K n : ℝ) ≤ Cn) :
    P2GaussCond0 ((P.noisyCov K x Δ hΔ σ0sq hσ).toModel A)
      (fun n u => (P.noisyCov K x Δ hΔ σ0sq hσ).Sig n u (P.noisyCov K x Δ hΔ σ0sq hσ).η0)
      (fun n a => (P.noisyCov K x Δ hΔ σ0sq hσ).dSig n (P.noisyCov K x Δ hΔ σ0sq hσ).η0 a) := by
  set C := P.noisyCov K x Δ hΔ σ0sq hσ
  set Bs := P.noisyBase K x Δ hΔ σ0sq hσ
  -- `Δ` is bounded (it converges)
  have hbdd : ∃ B : ℝ, ∀ n a, Δ n a ≤ B := by
    have : ∀ a, ∃ B : ℝ, ∀ n, Δ n a ≤ B := fun a => by
      obtain ⟨B, hB⟩ := (hΔ0 a).bddAbove_range
      exact ⟨B, fun n => hB ⟨n, rfl⟩⟩
    choose B hB using this
    exact ⟨∑ a, |B a|, fun n a => (hB a n).trans ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun a => |B a|) (fun _ _ => abs_nonneg _) (Finset.mem_univ a)))⟩
  obtain ⟨B, hB⟩ := hbdd
  have hdm : ∀ n a, Measurable (C.dF n C.η0 a) := fun n a => by
    show Measurable (P.noisyDF Δ n P.η0 a)
    unfold noisyDF
    split_ifs with h
    · exact measurable_const
    · exact (P.hdr (jetΔ Δ) n _ 0 P.η0).mul (Real.measurable_exp.comp (P.meas _ _))
  have hKb : ∀ n a ω, |C.dF n C.η0 a ω| ≤ (|B| * P.Cb) * Bs.f0 ω := fun n a ω => by
    show |P.noisyDF Δ n P.η0 a ω| ≤ (|B| * P.Cb) * Real.exp (P.ℓ P.θ0 P.η0 ω)
    unfold noisyDF
    by_cases h : a = Fin.last q
    · simp only [h, dite_true, Pi.zero_apply, abs_zero]
      have := P.Cb_nonneg; positivity
    · simp only [h, dite_false]
      have hu : (0 : Fin (q + 1) → ℝ) ∈ P.noisyU Δ σ0sq n := by
        refine ⟨by rw [map_zero, p3Loc_zero]; exact P.θ0_mem, by simp [hσ.le]⟩
      have hb := (P.symb_at Δ σ0sq hΔ n hu).1 (a.castPred h) ω
      rw [map_zero] at hb
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      refine mul_le_mul_of_nonneg_right (hb.trans ?_) (Real.exp_pos _).le
      have hm := P.m_bd (a.castPred h) ω
      have hΔa : jetΔ Δ n (a.castPred h) ≤ |B| := (hB n _).trans (le_abs_self _)
      have h0 : 0 ≤ jetΔ Δ n (a.castPred h) := (hΔ n _).le
      calc P.Cb * (jetΔ Δ n (a.castPred h) * P.m (a.castPred h) ω) ≤ P.Cb * (|B| * 1) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hΔa hm.2 hm.1 (abs_nonneg _)) P.Cb_nonneg
        _ = |B| * P.Cb := by ring
  have hFm : ∀ n u, Measurable (C.F n u C.η0) := fun n u => Real.measurable_exp.comp (P.meas _ _)
  exact P2CovData.gaussCond0_of_l2Rep_localM A Bs (P.noisyDr Δ σ0sq) (P.noisyD2r Δ σ0sq)
    (fun n a z => P.nCs * (Δ n a * P.noisyEnv σ0sq n a z)) (P.noisy_Dr0 K x Δ hΔ σ0sq hσ) hFm hdm _ hKb
    (fun n a => ((P.measurable_noisyEnv σ0sq n a).const_mul _).const_mul _)
    (fun n a => ⟨P.nCs * (Δ n a * max 1 σ0sq⁻¹), fun z => by
      have hCs : 0 ≤ P.nCs := zero_le_one.trans (le_max_right _ _)
      rw [abs_of_nonneg (mul_nonneg hCs (mul_nonneg (hΔ n a).le (P.noisyEnv_nonneg hσ n a z)))]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (P.noisyEnv_le σ0sq n a z) (hΔ n a).le) hCs⟩)
    (P.noisy_localM K x Δ hΔ σ0sq hσ hU hD hxD hK hΔ0 hnJ hnE)


/-- `noisy_lan_natural` with conclusion `P2GaussCond0` (same proof). -/
theorem noisy_gaussCond0_natural [Nontrivial E] (A : P2Atoms (q + 1) r K) (hU : P.U ∈ 𝓝 P.θ0) {D : Set E}
    (hD : Bornology.IsBounded D) (hxD : ∀ n j, x n j ∈ D) (hK : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop)
    (hγd : ∀ j, 2 * P.γ j ≤ d)
    (hinfo : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ j : Fin q,
      c * P.Jε K n j ≤ P.rawInfo K x σ0sq n (Fin.castSucc j) (Fin.castSucc j)) :
    let C := P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ
    let M := C.toModel A
    P2GaussCond0 M (fun n u => C.Sig n u C.η0) (fun n a => C.dSig n C.η0 a) ∧
      ∀ᶠ n in atTop, ∀ a, M.Δ n a = (Real.sqrt (M.Info n 0 M.η0 a a))⁻¹ := by
  intro C M
  obtain ⟨c, hc, hI⟩ := hinfo
  have hinfoM : ∀ n, M.Info n 0 M.η0 = P.rawInfo K x σ0sq n := fun n =>
    P.noisy_info_eq K x σ0sq hσ _ (P.natΔ_pos K x σ0sq) A n
  -- the noise coordinate: `I_{n,εε} ~ Kₙ/(2σ₀⁴)`
  obtain ⟨-, -, hee, -⟩ := P.noisy_nlnoise K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ A hD hxD hK
  have hee' : ∀ᶠ n in atTop, ((K n : ℕ) : ℝ) / (4 * σ0sq ^ 2) ≤ P.rawInfo K x σ0sq n (Fin.last q) (Fin.last q) := by
    filter_upwards [hee.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
      hK.eventually_gt_atTop 0] with n hn hKn
    rw [hinfoM] at hn
    have hN : ((M.N n : ℕ) : ℝ) = ((K n : ℕ) : ℝ) := rfl
    rw [hN] at hn
    have hpos : 0 < ((K n : ℕ) : ℝ) / (2 * σ0sq ^ 2) := by positivity
    rw [lt_div_iff₀ hpos] at hn
    have : ((K n : ℕ) : ℝ) / (4 * σ0sq ^ 2) = 1 / 2 * (((K n : ℕ) : ℝ) / (2 * σ0sq ^ 2)) := by
      field_simp; ring
    linarith
  have hee_top : Tendsto (fun n => P.rawInfo K x σ0sq n (Fin.last q) (Fin.last q)) atTop atTop :=
    tendsto_atTop_mono' atTop hee' (hK.atTop_div_const (by positivity))
  -- the jet coordinates: `I_{n,aa} ≥ cJ^ε → ∞`
  have hjet_top : ∀ j : Fin q,
      Tendsto (fun n => P.rawInfo K x σ0sq n (Fin.castSucc j) (Fin.castSucc j)) atTop atTop := fun j =>
    tendsto_atTop_mono' atTop (hI.mono fun n h => h j) ((P.Jε_tendsto K hK j (hγd j)).const_mul_atTop hc)
  have hall_top : ∀ a, Tendsto (fun n => P.rawInfo K x σ0sq n a a) atTop atTop := fun a => by
    rcases Fin.eq_castSucc_or_eq_last a with ⟨j, rfl⟩ | rfl
    · exact hjet_top j
    · exact hee_top
  have hpos : ∀ᶠ n in atTop, ∀ a, 0 < P.rawInfo K x σ0sq n a a :=
    eventually_all.2 fun a => (hall_top a).eventually_gt_atTop 0
  have hnat : ∀ᶠ n in atTop, ∀ a, P.natΔ K x σ0sq n a = (Real.sqrt (P.rawInfo K x σ0sq n a a))⁻¹ :=
    hpos.mono fun n h a => by simp only [natΔ, ite_eq_left (h a)]
  -- `Δ → 0`
  have hΔ0 : ∀ a, Tendsto (fun n => P.natΔ K x σ0sq n a) atTop (𝓝 0) := fun a => by
    have h1 : Tendsto (fun n => (Real.sqrt (P.rawInfo K x σ0sq n a a))⁻¹) atTop (𝓝 0) :=
      (Real.tendsto_sqrt_atTop.comp (hall_top a)).inv_tendsto_atTop
    exact h1.congr' (hnat.mono fun n h => (h a).symm)
  -- (V3)
  have hnJ : ∃ Cn : ℝ, ∀ᶠ n in atTop, ∀ j : Fin q,
      P.natΔ K x σ0sq n (Fin.castSucc j) ^ 2 * P.Jε K n j ≤ Cn := by
    refine ⟨c⁻¹, ?_⟩
    filter_upwards [hpos, hI] with n hp hIn j
    rw [P.natΔ_sq K x σ0sq (hp _)]
    have hp' := hp (Fin.castSucc j)
    rw [inv_mul_le_iff₀ hp']
    have := hIn j
    rw [show P.rawInfo K x σ0sq n (Fin.castSucc j) (Fin.castSucc j) * c⁻¹ =
      c⁻¹ * P.rawInfo K x σ0sq n (Fin.castSucc j) (Fin.castSucc j) by ring]
    rw [le_inv_mul_iff₀ hc]; linarith
  have hnE : ∃ Cn : ℝ, ∀ᶠ n in atTop, P.natΔ K x σ0sq n (Fin.last q) ^ 2 * (K n : ℝ) ≤ Cn := by
    refine ⟨4 * σ0sq ^ 2, ?_⟩
    filter_upwards [hpos, hee'] with n hp he
    rw [P.natΔ_sq K x σ0sq (hp _), inv_mul_le_iff₀ (hp _)]
    have h4 : 0 < 4 * σ0sq ^ 2 := by positivity
    rw [div_le_iff₀ h4] at he
    linarith
  refine ⟨P.noisy_gaussCond0 K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ A hU hD hxD
    (hK.eventually_ge_atTop 1 |>.mono fun n hn => by exact_mod_cast hn) hΔ0 hnJ hnE, ?_⟩
  filter_upwards [hnat] with n h a
  rw [hinfoM]
  exact h a


end Copies

section Paper

variable (P : P1ScoreFamily q (P2Vec r) d) (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (σ0sq : ℝ)

/-- **`thm:part2`(b) at `η₀`, local asymptotic minimax form, on quasi-uniform designs, from the paper's assumptions**
(the hypotheses of `noisy_lan_paper`): the Gaussian experiment `N(0, Σ[f_{θ₀+Δu,η}] + σ_ε²(u)I)` of the noisy data
(the bridge `covData`, coordinates `u` = jet and noise variance, norming `Δₙ = diag(Iₙ)^{-1/2}`) satisfies the local
asymptotic minimax bound at `η₀` for **every** estimator and every bowl-shaped lower semicontinuous loss
(`LamMinimaxAt`); its normed information has unit diagonal eventually, and the norming is eventually exactly
`diag(Iₙ)^{-1/2}`. -/
theorem noisy_lamMinimax_paper (hσ : 0 < σ0sq) (hU : P.U ∈ 𝓝 P.θ0) (hd : 1 ≤ d) (hγd : ∀ j, 2 * P.γ j ≤ d)
    (hslow : SlowVar fun ω : E => Real.exp (P.ℓ P.θ0 P.η0 ω))
    (hdiff : ∀ b, Differentiable ℝ fun ω : E => P.Dℓ P.θ0 P.η0 ω (Pi.single b 1))
    (hgrad : ∃ Cg : ℝ, ∀ b (ω : E),
      ‖fderiv ℝ (fun ω : E => P.Dℓ P.θ0 P.η0 ω (Pi.single b 1)) ω‖ ≤ Cg * wP (P.γ b + 1) ω)
    (hbl : ∃ cb > 0, ∀ᶠ K' : ℝ in atTop, ∀ b, cb * ∫ ω in (closedAnnulus 1 K' : Set E), (1 + ‖ω‖) ^ (-(2 * P.γ b)) ≤
      ∫ ω in (closedAnnulus 1 K' : Set E), P.Dℓ P.θ0 P.η0 ω (Pi.single b 1) ^ 2)
    (hgr : ∃ lam > 0, ∀ᶠ K' : ℝ in atTop, ∀ vj : Fin q → ℝ,
      lam * ∑ b, vj b ^ 2 * ∫ ω in (closedAnnulus 1 K' : Set E), P.Dℓ P.θ0 P.η0 ω (Pi.single b 1) ^ 2 ≤
        ∫ ω in (closedAnnulus 1 K' : Set E), (∑ b, vj b * P.Dℓ P.θ0 P.η0 ω (Pi.single b 1)) ^ 2)
    {D : Set E} (hDi : (interior D).Nonempty) (hx : ∀ n, Function.Injective (x n))
    (hK : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D, ∃ i, dist (x n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))))
    (hD : Bornology.IsBounded D) (hxD : ∀ n j, x n j ∈ D) :
    let C := P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ
    LamMinimaxAt C.covData.toExper C.covData.η₀ ∧
      (∀ᶠ n in atTop, ∀ a, C.covData.info n C.covData.η₀ a a = 1) ∧
      ∀ᶠ n in atTop, ∀ a, C.Δ n a = (Real.sqrt (P.rawInfo K x σ0sq n a a))⁻¹ := by
  intro C
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  set A := P2Atoms.triv (q + 1) r K
  obtain ⟨h0, hnat⟩ := P.noisy_gaussCond0_natural K x σ0sq hσ A hU hD hxD hK hγd
    (P.noisy_hinfo K x σ0sq hσ hd hγd hslow hdiff hgrad hbl hgr hDi hx hK hfill)
  have hinfoM : ∀ n, (C.toModel A).Info n 0 (C.toModel A).η0 = P.rawInfo K x σ0sq n := fun n =>
    P.noisy_info_eq K x σ0sq hσ _ (P.natΔ_pos K x σ0sq) A n
  refine ⟨C.lamMinimaxAt_covData A h0, ?_, ?_⟩
  · filter_upwards [hnat] with n h a
    have ha := h a
    rw [hinfoM] at ha
    rw [C.covData_info A n a a, hinfoM]
    have hΔa : C.Δ n a = (Real.sqrt (P.rawInfo K x σ0sq n a a))⁻¹ := ha
    have hpos : 0 < C.Δ n a := C.Δ_pos n a
    have hI : 0 < P.rawInfo K x σ0sq n a a := by
      by_contra hle
      rw [Real.sqrt_eq_zero'.2 (not_lt.1 hle), _root_.inv_zero] at hΔa
      linarith
    rw [hΔa, ← mul_inv, Real.mul_self_sqrt hI.le, inv_mul_cancel₀ hI.ne']
  · filter_upwards [hnat] with n h a
    have ha := h a
    rw [hinfoM] at ha
    exact ha

/-- **The squared-error form** (`thm:part2`(b), and the minimax half of (a)(i) in local form): under the hypotheses
of `noisy_lamMinimax_paper`, for every coordinate `a` (jet term or noise variance), along every subsequence on which
the normed information converges, every a.e.-measurable estimator `T_k` of the local parameter
`Δₙ⁻¹(ϑ - ϑ₀)` has worst-case local mean squared error in coordinate `a` asymptotically at least `1`; that is, the
mean squared error of `ϑ̂ₐ` is at least `Δₙₐ² = Iₙ,ₐₐ⁻¹` to first order, uniformly near the truth. -/
theorem noisy_mse_paper (hσ : 0 < σ0sq) (hU : P.U ∈ 𝓝 P.θ0) (hd : 1 ≤ d) (hγd : ∀ j, 2 * P.γ j ≤ d)
    (hslow : SlowVar fun ω : E => Real.exp (P.ℓ P.θ0 P.η0 ω))
    (hdiff : ∀ b, Differentiable ℝ fun ω : E => P.Dℓ P.θ0 P.η0 ω (Pi.single b 1))
    (hgrad : ∃ Cg : ℝ, ∀ b (ω : E),
      ‖fderiv ℝ (fun ω : E => P.Dℓ P.θ0 P.η0 ω (Pi.single b 1)) ω‖ ≤ Cg * wP (P.γ b + 1) ω)
    (hbl : ∃ cb > 0, ∀ᶠ K' : ℝ in atTop, ∀ b, cb * ∫ ω in (closedAnnulus 1 K' : Set E), (1 + ‖ω‖) ^ (-(2 * P.γ b)) ≤
      ∫ ω in (closedAnnulus 1 K' : Set E), P.Dℓ P.θ0 P.η0 ω (Pi.single b 1) ^ 2)
    (hgr : ∃ lam > 0, ∀ᶠ K' : ℝ in atTop, ∀ vj : Fin q → ℝ,
      lam * ∑ b, vj b ^ 2 * ∫ ω in (closedAnnulus 1 K' : Set E), P.Dℓ P.θ0 P.η0 ω (Pi.single b 1) ^ 2 ≤
        ∫ ω in (closedAnnulus 1 K' : Set E), (∑ b, vj b * P.Dℓ P.θ0 P.η0 ω (Pi.single b 1)) ^ 2)
    {D : Set E} (hDi : (interior D).Nonempty) (hx : ∀ n, Function.Injective (x n))
    (hK : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D, ∃ i, dist (x n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))))
    (hD : Bornology.IsBounded D) (hxD : ∀ n j, x n j ∈ D) :
    let C := P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ
    ∀ (φ : ℕ → ℕ) (Γ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ), StrictMono φ →
      Tendsto (fun k => C.covData.info (φ k) C.covData.η₀) atTop (𝓝 Γ) → Γ.PosDef →
      ∀ T : ∀ k, EuclideanSpace ℝ (Fin (K (φ k))) → Fin (q + 1) → ℝ,
        (∀ k, AEMeasurable (T k) (C.covData.toExper.P (φ k) 0 C.covData.η₀)) → ∀ a : Fin (q + 1),
        (1 : ℝ≥0∞) ≤ ⨆ I : Finset (EuclideanSpace ℝ (Fin (q + 1))),
          liminf (fun k => I.sup fun h => ∫⁻ ω, ENNReal.ofReal ((T k ω a - h.ofLp a) ^ 2)
            ∂(C.covData.toExper.P (φ k) h.ofLp C.covData.η₀)) atTop := by
  intro C φ Γ hφ hΓ hpd T hT a
  obtain ⟨hL, hdiag, -⟩ := P.noisy_lamMinimax_paper K x σ0sq hσ hU hd hγd hslow hdiff hgrad hbl hgr hDi hx hK
    hfill hD hxD
  have hP := (C.covData.isCovExper_toExper).isProbabilityMeasure_all
  have hm := hL.mse (fun n u => hP n u _) hφ hΓ hpd T hT (Pi.single a 1)
  have hΓaa : Γ a a = 1 := by
    have h1 : Tendsto (fun k => C.covData.info (φ k) C.covData.η₀ a a) atTop (𝓝 (Γ a a)) :=
      ((continuous_apply a).comp (continuous_apply a) :
        Continuous fun M : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ => M a a).continuousAt.tendsto.comp hΓ
    have h2 : Tendsto (fun k => C.covData.info (φ k) C.covData.η₀ a a) atTop (𝓝 1) :=
      tendsto_const_nhds.congr' ((hφ.tendsto_atTop.eventually hdiag).mono fun k hk => (hk a).symm)
    exact tendsto_nhds_unique h1 h2
  have hinv : 1 ≤ Γ⁻¹ a a := by
    have := PosDef.one_le_diag_mul_inv_diag hpd a
    rwa [hΓaa, one_mul] at this
  have hq : (Pi.single a (1 : ℝ) : Fin (q + 1) → ℝ) ⬝ᵥ Γ⁻¹ *ᵥ Pi.single a 1 = Γ⁻¹ a a := by
    simp [dotProduct, mulVec, Pi.single_apply]
  have hd2 : ∀ (v w : Fin (q + 1) → ℝ), (Pi.single a (1 : ℝ) : Fin (q + 1) → ℝ) ⬝ᵥ (v - w) = v a - w a := by
    intro v w; simp [dotProduct, Pi.single_apply]
  simp only [hq, hd2] at hm
  calc (1 : ℝ≥0∞) = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
    _ ≤ ENNReal.ofReal (Γ⁻¹ a a) := ENNReal.ofReal_le_ofReal hinv
    _ ≤ _ := hm

end Paper

end P1ScoreFamily

end MLEJets.Bridge
