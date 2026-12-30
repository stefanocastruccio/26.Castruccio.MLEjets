import MLEJets.GridTaper.Companion5bStatement
import GaussianLean.Moments.ArconesCoefficients
/-!
# Companion Theorem 5(b): the stochastic part of the gridded ratio pilot (variance via Arcones + Schur)

(companion paper: `supplement_aos_flat.tex`, proof of Lemma `lem:pilot`, "Stochastic part", reused in Lemmas
`lem:ratiopilot` and `lem:gridpilot`: "`|Cov(log E_k, log E_ℓ)| ≤ C(|r_{kℓ}| + |p_{kℓ}|)²`. Hence, by Lemma `lem:loc`
and the Schur test, `Var(∑_k w_k log E_k) ≤ C∑_k w_k²`", with the uniform-in-`h` Lemma `lem:loc` of `app:grid`.)

* `var_sum_le_schur` (general): `|Cov(F_k, F_ℓ)| ≤ A W_{kℓ}`, `W ≥ 0` symmetric with row sums `≤ ρ` ⇒
  `Var(∑_k c_k F_k) ≤ Aρ∑_k c_k²`.
* `GridModelPaper.pcov_diag_small` (uniform `lem:loc` on the diagonal): `|Π^h_{kk}| ≤ ε v^h_k` for `|k| ≥ R`, `h ≤ h₀`.
* `GridModelPaper.logPgram_var_le`: for `T ⊆ 𝒦_N` with `|Π^h_{kk}| ≤ v^h_k/2` on `T`,
  `Var(∑_{k∈T} c_k log|X^h_k|²) ≤ C∑_k c_k²`, `C` independent of `N`, `T`, `c`
  (Arcones: `abs_cov_logNormSqCoef_le'`; uniform `lem:loc`: `loc_rowSum`; Schur).
* `ratioSet_subset`: for small `h`, `𝓡''_M` and `2𝓡''_M` lie in `𝒦_N`, so the bound applies to the ratio pilot.
-/

open MeasureTheory ProbabilityTheory Filter GaussianLean Metric Finset Matrix
open scoped Real Topology

noncomputable section

namespace Microergodic.C5b

/-- **Variance of a weighted sum by the Schur test.** -/
theorem var_sum_le_schur {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (s : Finset ι) (F : ι → Ω → ℝ) (hF : ∀ i ∈ s, MemLp (F i) 2 P) (c : ι → ℝ) (W : ι → ι → ℝ) {A ρ : ℝ}
    (hA : 0 ≤ A) (hW0 : ∀ k l, 0 ≤ W k l) (hWs : ∀ k l, W k l = W l k)
    (hrow : ∀ k ∈ s, ∑ l ∈ s, W k l ≤ ρ)
    (hcov : ∀ k ∈ s, ∀ l ∈ s, |cov[F k, F l; P]| ≤ A * W k l) :
    Var[fun ω => ∑ k ∈ s, c k * F k ω; P] ≤ A * ρ * ∑ k ∈ s, c k ^ 2 := by
  rw [variance_fun_sum' (X := fun k ω => c k * F k ω) (fun i hi => (hF i hi).const_mul (c i))]
  simp only [covariance_const_mul_left, covariance_const_mul_right]
  calc ∑ i ∈ s, ∑ j ∈ s, c j * (c i * cov[F i, F j; P])
      ≤ ∑ i ∈ s, ∑ j ∈ s, |c i| * |c j| * (A * W i j) := by
        refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
        calc c j * (c i * cov[F i, F j; P]) ≤ |c j * (c i * cov[F i, F j; P])| := le_abs_self _
          _ = |c i| * |c j| * |cov[F i, F j; P]| := by rw [abs_mul, abs_mul]; ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (hcov i hi j hj) (by positivity)
    _ = A * ∑ i ∈ s, ∑ j ∈ s, |c i| * |c j| * W i j := by
        rw [mul_sum]; refine sum_congr rfl fun i _ => ?_
        rw [mul_sum]; refine sum_congr rfl fun j _ => ?_; ring
    _ ≤ A * (ρ * ∑ k ∈ s, c k ^ 2) :=
        mul_le_mul_of_nonneg_left (sum_mul_mul_le_schur s c W hW0 hWs hrow) hA
    _ = A * ρ * ∑ k ∈ s, c k ^ 2 := by ring

lemma arcConst_nonneg (θ : ℝ) : 0 ≤ arcConst θ := by
  have := varTheta_nonneg θ
  unfold arcConst; positivity

variable {d J : ℕ} {D : GridDesign d J} {f : Freq d → ℝ} {μ : Fin (J + 1) → ℝ}
  {e : Fin (J + 1) → Freq d → ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR : ℝ}

namespace GM

variable (M : GridModelPaper D f μ e β γ γR)
include M

lemma S_posSemidef (N : ℕ) : (D.S f N).PosSemidef :=
  gridCov_posSemidef (fun ω => (M.positivity.f_pos ω).le) M.positivity.f_int (D.t N)

lemma S_transpose (N : ℕ) : (D.S f N)ᵀ = D.S f N := by
  have h := (S_posSemidef M N).isHermitian
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at h
  exact h

/-- **Uniform `lem:loc` on the diagonal**: `|Π^h_{kk}| ≤ ε v^h_k` for `|k| ≥ R` and `h ≤ h₀`. -/
theorem pcov_diag_small {ε : ℝ} (hε : 0 < ε) : ∃ R h₀ : ℝ, 0 < h₀ ∧ ∀ N, D.h N ≤ h₀ → ∀ k ∈ D.K N,
    R ≤ ‖freqPt D.L k‖ →
      ‖coefPCov (D.S f N) (D.w N k) (D.w N k)‖ ≤ ε * coefVar (D.S f N) (D.w N) k := by
  obtain ⟨C, hC, h0, hh0, -, H⟩ := M.loc_bound 1 zero_le_one
  refine ⟨(C + 1) / ε, min h0 (ε / (2 * (C + 1))), lt_min hh0 (div_pos hε (by linarith)), fun N hN k hk hR => ?_⟩
  have hv := M.positivity.var_pos N k hk
  have h1 := (H N (hN.trans (min_le_left _ _)) k hk k hk).2
  rw [Real.sqrt_mul_self hv.le, div_le_iff₀ hv] at h1
  have hk2 : ‖freqPt D.L k + freqPt D.L k‖ = 2 * ‖freqPt D.L k‖ := by
    rw [← two_smul ℝ (freqPt D.L k), norm_smul]; norm_num
  rw [hk2, Real.rpow_neg_one, Real.rpow_one] at h1
  have hpos : 0 < 1 + 2 * ‖freqPt D.L k‖ := by positivity
  have hRk : 2 * (C + 1) / ε ≤ 1 + 2 * ‖freqPt D.L k‖ := by
    have : 2 * (C + 1) / ε = 2 * ((C + 1) / ε) := by ring
    rw [this]; linarith
  have t1 : C * (1 + 2 * ‖freqPt D.L k‖)⁻¹ ≤ ε / 2 := by
    rw [← div_eq_mul_inv, div_le_iff₀ hpos]
    have h2 : C * 2 / ε ≤ C * 2 / ε + 2 / ε := by have : 0 ≤ 2 / ε := div_nonneg (by norm_num) hε.le; linarith
    have h3 : ε / 2 * (2 * (C + 1) / ε) = C + 1 := by field_simp
    nlinarith [mul_le_mul_of_nonneg_left hRk (by linarith : (0:ℝ) ≤ ε / 2)]
  have t2 : C * D.h N ≤ ε / 2 := by
    have hh : D.h N ≤ ε / (2 * (C + 1)) := hN.trans (min_le_right _ _)
    have hhp := (M.design.h_pos N).le
    calc C * D.h N ≤ (C + 1) * (ε / (2 * (C + 1))) := mul_le_mul (by linarith) hh hhp (by linarith)
      _ = ε / 2 := by field_simp
  calc ‖coefPCov (D.S f N) (D.w N k) (D.w N k)‖
      ≤ (C * (1 + 2 * ‖freqPt D.L k‖)⁻¹ + C * D.h N) * coefVar (D.S f N) (D.w N) k := h1
    _ ≤ (ε / 2 + ε / 2) * coefVar (D.S f N) (D.w N) k := by gcongr
    _ = ε * coefVar (D.S f N) (D.w N) k := by ring

/-- **Variance of a weighted log-periodogram sum** (Arcones + uniform `lem:loc` + Schur): uniformly in `N`, in
`T ⊆ 𝒦_N` with `|Π^h_{kk}| ≤ v^h_k/2` on `T`, and in the weights `c`. -/
theorem logPgram_var_le : ∃ C, 0 ≤ C ∧ ∀ N, ∀ T ⊆ D.K N,
    (∀ k ∈ T, ‖coefPCov (D.S f N) (D.w N k) (D.w N k)‖ ≤ coefVar (D.S f N) (D.w N) k / 2) →
    ∀ c : (Fin d → ℤ) → ℝ,
      Var[fun y => ∑ k ∈ T, c k * logNormSqCoef (D.w N k) y; multivariateGaussian 0 (D.S f N)] ≤
        C * ∑ k ∈ T, c k ^ 2 := by
  obtain ⟨ρ, hρ⟩ := M.loc_rowSum
  set ρ' := max ρ 0
  refine ⟨arcConst (1 / 2) * 2 * (4 * ρ'), by have := arcConst_nonneg (1 / 2); positivity, ?_⟩
  intro N T hT hnd c
  have hS := S_posSemidef M N
  have hST := S_transpose M N
  set W : (Fin d → ℤ) → (Fin d → ℤ) → ℝ := fun k l => rSq (D.S f N) (D.w N) k l + pSq (D.S f N) (D.w N) k l
  have hW0 : ∀ k l, 0 ≤ W k l := fun k l => add_nonneg (rSq_nonneg hS _ k l) (pSq_nonneg hS _ k l)
  have hWs : ∀ k l, W k l = W l k := fun k l => by
    simp only [W]; rw [rSq_symm hST, pSq_symm hST]
  have hrow : ∀ k ∈ T, ∑ l ∈ T, W k l ≤ 4 * ρ' := by
    intro k hk
    calc ∑ l ∈ T, W k l ≤ ∑ l ∈ D.K N, W k l := sum_le_sum_of_subset_of_nonneg hT fun l _ _ => hW0 k l
      _ ≤ 4 * locRowSum (D.S f N) (D.w N) (D.K N) k :=
          sqRowSum_le_rowSum hS (D.w N) (D.K N) (M.positivity.var_pos N) k (hT hk)
      _ ≤ 4 * ρ' := by have := hρ N k (hT hk); have : ρ ≤ ρ' := le_max_left _ _; linarith
  have hcov : ∀ k ∈ T, ∀ l ∈ T, |cov[logNormSqCoef (D.w N k), logNormSqCoef (D.w N l);
      multivariateGaussian 0 (D.S f N)]| ≤ arcConst (1 / 2) * 2 * W k l := by
    intro k hk l hl
    have hvk := M.positivity.var_pos N k (hT hk)
    have hvl := M.positivity.var_pos N l (hT hl)
    have h := abs_cov_logNormSqCoef_le' hS (θ := 1 / 2) (by norm_num) (by norm_num) (D.w N) hvk hvl
      (by have := hnd k hk; linarith) (by have := hnd l hl; linarith)
    refine h.trans ?_
    have hr := rSq_nonneg hS (D.w N) k l
    have hp := pSq_nonneg hS (D.w N) k l
    have hsq : (Real.sqrt (rSq (D.S f N) (D.w N) k l) + Real.sqrt (pSq (D.S f N) (D.w N) k l)) ^ 2 ≤
        2 * W k l := by
      simp only [W]
      nlinarith [Real.sq_sqrt hr, Real.sq_sqrt hp,
        sq_nonneg (Real.sqrt (rSq (D.S f N) (D.w N) k l) - Real.sqrt (pSq (D.S f N) (D.w N) k l))]
    have := arcConst_nonneg (1 / 2)
    calc arcConst (1 / 2) * (Real.sqrt (rSq (D.S f N) (D.w N) k l) +
          Real.sqrt (pSq (D.S f N) (D.w N) k l)) ^ 2 ≤ arcConst (1 / 2) * (2 * W k l) :=
          mul_le_mul_of_nonneg_left hsq this
      _ = arcConst (1 / 2) * 2 * W k l := by ring
  have := var_sum_le_schur T (fun k => logNormSqCoef (D.w N k)) (fun i _ => memLp_logNormSqCoef _ _) c W
    (by have := arcConst_nonneg (1 / 2); positivity) hW0 hWs hrow hcov
  simpa [mul_assoc] using this

end GM

/-! ### The pilot frequencies lie in the band -/

lemma lexPos_two_smul {m : Fin d → ℤ} (hm : lexPos m) : lexPos (2 • m) := by
  obtain ⟨i, hi, hj⟩ := hm
  exact ⟨i, by simp; omega, fun j hji => by simp [hj j hji]⟩

lemma freqPt_two_smul (L : ℝ) (m : Fin d → ℤ) : freqPt L (2 • m) = (2 : ℝ) • freqPt L m := by
  ext i
  simp [freqPt, latticePt_apply]; ring

/-- `𝓡''_M ⊆ 𝒦_N` and `2𝓡''_M ⊆ 𝒦_N` once `K₀ ≤ M/4` and `M ≤ cπ/h`. -/
theorem ratioSet_subset (hL : 0 < D.L) {η : ℝ} {N : ℕ} (hK : D.K₀ ≤ (Mpil D η N : ℝ) / 4)
    (hM : (Mpil D η N : ℝ) ≤ D.c * π / D.h N) {m : Fin d → ℤ} (hm : m ∈ ratioSet D η N) :
    m ∈ D.K N ∧ 2 • m ∈ D.K N := by
  rw [ratioSet, Finset.mem_filter, mem_freqSet hL] at hm
  obtain ⟨⟨hlex, -, hle⟩, hlt⟩ := hm
  have hn : ‖freqPt D.L (2 • m)‖ = 2 * ‖freqPt D.L m‖ := by
    rw [freqPt_two_smul, norm_smul]; norm_num
  refine ⟨?_, ?_⟩
  · show m ∈ freqSet d D.L D.K₀ (D.c * π / D.h N)
    rw [mem_freqSet hL]
    exact ⟨hlex, by linarith, by linarith [show (0:ℝ) ≤ Mpil D η N from Nat.cast_nonneg _]⟩
  · show 2 • m ∈ freqSet d D.L D.K₀ (D.c * π / D.h N)
    rw [mem_freqSet hL, hn]
    exact ⟨lexPos_two_smul hlex, by linarith [norm_nonneg (freqPt D.L m)], by linarith⟩

end Microergodic.C5b
