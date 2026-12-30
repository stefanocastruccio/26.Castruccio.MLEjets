import MLEJets.NlPbBook
import MLEJets.Bridge.NlBetaMixedInfo_53d

/-!
# the old `prop:nlbeta`(a) chain as the special case `S = ∅`, and the band ratios of the power weights

* **`nlbeta_jet_lower_of_53d`**, **`hnd_of_nondeg_of_53d`**, **`nlbeta_infoConcl_paper_of_53d`**: the statements of
  `nlbeta_jet_lower_K2r`, `hnd_of_nondeg` and `nlbeta_infoConcl_paper_K2r` (every non-`τ` coordinate logarithmic),
  re-derived from the per-coordinate versions `nlbeta_jet_lower_53d`, `hnd_of_nondeg_53d`,
  `nlbeta_infoConcl_paper_53d` with no power coordinate (`S = ∅`).
* The band ratios of a power weight `b_γ(K)² = powW_53d d γ K` (`0 ≤ 2γ ≤ d`), from the library's `bSqP`
  (`b_γ(K)² = ∫_{1≤|ω|≤K}w_γ²`): `bSqP_le_powW_53d`, `powW_le_bSqP_53d`,
  **`powLat_ratio_53d`** (the input `hPrat` of `nlbeta_jet_lower_53d`, for any `ρ_n → ∞`, `ρ_n ≤ K'_n`),
  **`powW_ratio_of_bSqP_53d`** (the input `hρP` of `hnd_of_nondeg_53d` from the `bSqP` ratio, e.g. for
  `ρ_n = max(2, log K'_n)` by `bSqP_logRho_ratio`), `powW_logRho_ratio_53d`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBeta

open MeasureTheory Filter Topology Set Metric GaussianLean Module Matrix
open MLEJets.Bridge GaussianLean.Skeleton GaussianLean.R1 GaussianLean.Taper

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-! ### The power weights and `bSqP` -/

lemma wP_sq_53d (γ : ℝ) (ω : E) : wP γ ω ^ 2 = (1 + ‖ω‖) ^ (-(2 * γ)) := by
  have h1 : (0 : ℝ) ≤ 1 + ‖ω‖ := by positivity
  simp only [wP]
  rw [← Real.rpow_natCast ((1 + ‖ω‖) ^ (-γ)), ← Real.rpow_mul h1]
  congr 1; push_cast; ring

lemma bSqP_eq_53d (γ K : ℝ) :
    bSqP d γ K = ∫ ω in (closedAnnulus 1 K : Set E), (1 + ‖ω‖) ^ (-(2 * γ)) := by
  unfold bSqP
  simp_rw [wP_sq_53d]

lemma bSqP_le_powW_53d (γ K : ℝ) : bSqP d γ K ≤ powW_53d d γ K := by
  rw [bSqP_eq_53d]
  exact setIntegral_wpow_le_powW_53d γ fun ω hω => mem_closedBall_zero_iff.2 hω.2

lemma powW_le_bSqP_53d (γ : ℝ) {K : ℝ} (hK : 1 ≤ K) : powW_53d d γ K ≤ powW_53d d γ 1 + bSqP d γ K := by
  have hset : ∀ R : ℝ, (closedBall (0 : E) R) = closedAnnulus 0 R := fun R => by
    ext ω; simp [closedAnnulus, mem_closedBall_zero_iff]
  have h := setIntegral_closedAnnulus_split_le (μ := (volume : Measure E))
    (f := fun ω : E => (1 + ‖ω‖) ^ (-(2 * γ))) (fun ω => by positivity)
    (by rw [← hset]; exact integrableOn_wpow_53d _ (isCompact_closedBall 0 K)) zero_le_one hK
  rw [bSqP_eq_53d]
  unfold powW_53d
  rw [hset K, hset 1]
  exact h

/-- **The `E_lat`/`E_diag` ratios of a power weight** (input `hPrat` of `nlbeta_jet_lower_53d`): for `0 ≤ 2γ ≤ d`,
`K'_n → ∞`, `ρ_n → ∞`, `ρ_n ≤ K'_n` and fixed `r₀ ≥ 0`, `powLat_γ(r₀, ρ_n, K'_n)/b_γ(K'_n)² → 0`. -/
theorem powLat_ratio_53d (hd : 1 ≤ d) {γ : ℝ} (hγ : 0 ≤ γ) (hγd : 2 * γ ≤ d) {Kp ρ : ℕ → ℝ}
    (hKpT : Tendsto Kp atTop atTop) (hρT : Tendsto ρ atTop atTop) (hρK : ∀ᶠ n in atTop, ρ n ≤ Kp n)
    (r0 : ℝ) (hr0 : 0 ≤ r0) :
    Tendsto (fun n => powLat_53d d γ r0 (ρ n) (Kp n) / powW_53d d γ (Kp n)) atTop (𝓝 0) := by
  have hd0 : 0 < d := by omega
  have hρK' : ∀ᶠ n in atTop, r0 < ρ n ∧ ρ n ≤ Kp n := (hρT.eventually_gt_atTop r0).and hρK
  have h3 := (Part1Lower.wpow_ratio_tendsto hd0 hγ hγd hKpT hr0 hρK').2.2
  have hb := (Part1Lower.bSqP_tendsto_atTop hd0 hγ hγd).comp hKpT
  have hρinv : Tendsto (fun n => (1 + ρ n / 2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ 1 (hρT.atTop_div_const two_pos))
  have hup := (hρinv.const_mul (1 + 2 ^ d)).add h3
  rw [mul_zero, add_zero] at hup
  refine squeeze_zero' ?_ ?_ hup
  · filter_upwards [hρT.eventually_ge_atTop 0] with n hn
    refine div_nonneg ?_ (powW_nonneg_53d _ _)
    unfold powLat_53d
    have := powW_nonneg_53d (d := d) γ (2 * Kp n)
    have : 0 ≤ ∫ ω in latN d (ρ n) (Kp n) r0, (1 + ‖ω‖) ^ (-(2 * γ)) :=
      setIntegral_nonneg (Part1Lower.latN_isCompact _ _ _).isClosed.measurableSet fun ω _ => by positivity
    have : 0 ≤ (1 + ρ n / 2)⁻¹ := by positivity
    positivity
  · filter_upwards [hKpT.eventually_gt_atTop 0, hb.eventually_gt_atTop 0, hρT.eventually_ge_atTop 0]
      with n hn hbn hρn
    have hpW : 0 < powW_53d d γ (Kp n) := powW_pos_53d hγ hn hd
    have hbW : bSqP d γ (Kp n) ≤ powW_53d d γ (Kp n) := bSqP_le_powW_53d γ _
    have h2 := powW_two_le_53d (d := d) hγ hn.le
    set J := ∫ ω in latN d (ρ n) (Kp n) r0, (1 + ‖ω‖) ^ (-(2 * γ))
    have hJ : 0 ≤ J := setIntegral_nonneg (Part1Lower.latN_isCompact _ _ _).isClosed.measurableSet
      fun ω _ => by positivity
    have hρi : 0 ≤ (1 + ρ n / 2)⁻¹ := by positivity
    unfold powLat_53d
    rw [add_div]
    refine add_le_add ?_ ?_
    · rw [div_le_iff₀ hpW]
      calc (1 + ρ n / 2)⁻¹ * powW_53d d γ (2 * Kp n) ≤ (1 + ρ n / 2)⁻¹ * ((1 + 2 ^ d) * powW_53d d γ (Kp n)) :=
            mul_le_mul_of_nonneg_left h2 hρi
        _ = _ := by ring
    · exact div_le_div_of_nonneg_left hJ hbn hbW

/-- **The band ratio of a power weight** (input `hρP` of `hnd_of_nondeg_53d`) from the `bSqP` ratio. -/
theorem powW_ratio_of_bSqP_53d (hd : 1 ≤ d) {γ : ℝ} (hγ : 0 ≤ γ) (hγd : 2 * γ ≤ d) {Kp ρ : ℕ → ℝ}
    (hKpT : Tendsto Kp atTop atTop) (hρ1 : ∀ᶠ n in atTop, 1 ≤ ρ n)
    (hb : Tendsto (fun n => bSqP d γ (ρ n) / bSqP d γ (Kp n)) atTop (𝓝 0)) :
    Tendsto (fun n => powW_53d d γ (ρ n) / powW_53d d γ (Kp n)) atTop (𝓝 0) := by
  have hd0 : 0 < d := by omega
  have hbT := (Part1Lower.bSqP_tendsto_atTop hd0 hγ hγd).comp hKpT
  have h1 : Tendsto (fun n => powW_53d d γ 1 * (bSqP d γ (Kp n))⁻¹) atTop (𝓝 0) := by
    simpa using hbT.inv_tendsto_atTop.const_mul (powW_53d d γ 1)
  have hup := h1.add hb
  rw [add_zero] at hup
  refine squeeze_zero' ?_ ?_ hup
  · filter_upwards [hKpT.eventually_gt_atTop 0] with n hn
    exact div_nonneg (powW_nonneg_53d _ _) (powW_nonneg_53d _ _)
  · filter_upwards [hKpT.eventually_gt_atTop 0, hbT.eventually_gt_atTop 0, hρ1] with n hn hbn hρn
    have hbW : bSqP d γ (Kp n) ≤ powW_53d d γ (Kp n) := bSqP_le_powW_53d γ _
    have hpW : 0 < powW_53d d γ (Kp n) := lt_of_lt_of_le hbn hbW
    have hρW := powW_le_bSqP_53d (d := d) γ hρn
    have hbρ : 0 ≤ bSqP d γ (ρ n) := by
      rw [bSqP_eq_53d]
      exact setIntegral_nonneg (closedAnnulus_measurableSet _ _) fun ω _ => by positivity
    calc powW_53d d γ (ρ n) / powW_53d d γ (Kp n) ≤ (powW_53d d γ 1 + bSqP d γ (ρ n)) / bSqP d γ (Kp n) :=
          div_le_div₀ (by linarith [powW_nonneg_53d (d := d) γ 1]) hρW hbn hbW
      _ = _ := by rw [add_div, div_eq_mul_inv]

/-- For `ρ_n = max(2, log K'_n)`: `b_γ(ρ_n)²/b_γ(K'_n)² → 0` (`bSqP_logRho_ratio`). -/
theorem powW_logRho_ratio_53d (hd : 1 ≤ d) {γ : ℝ} (hγ : 0 ≤ γ) (hγd : 2 * γ ≤ d) {Kp : ℕ → ℝ}
    (hKpT : Tendsto Kp atTop atTop) :
    Tendsto (fun n => powW_53d d γ (max 2 (Real.log (Kp n))) / powW_53d d γ (Kp n)) atTop (𝓝 0) :=
  powW_ratio_of_bSqP_53d hd hγ hγd hKpT (Eventually.of_forall fun n => le_trans (by norm_num) (le_max_left _ _))
    (Part1Lower.bSqP_logRho_ratio (by omega) hγ hγd hKpT)

/-! ### The old theorems as the special case `S = ∅` -/

namespace NlBetaFamily

variable {q r : ℕ} (P : NlBetaFamily q r d)
variable (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (Δ : ℕ → Fin (q + 1) → ℝ)
  (hΔ : ∀ n a, 0 < Δ n a) (σ0sq : ℝ) (hσ : 0 < σ0sq)

lemma jetB_empty_svL_53d (cc : ℝ) (vj : Fin q → ℝ) (Kf : ℝ) :
    jetB_53d d ∅ (fun _ => (0 : ℝ)) cc (P.svL_53d ∅ vj) vj Kf =
      (cc ^ 2 + (∑ b ∈ Finset.univ.erase P.iτ, |vj b|) ^ 2) * Kf ^ d := by
  rw [jetB_empty_53d, svL_empty_53d]

/-- **`nlbeta_jet_lower` is the case `S = ∅` of `nlbeta_jet_lower_53d`** (same statement as
`nlbeta_jet_lower_K2r`, without its unused design hypothesis). -/
theorem nlbeta_jet_lower_of_53d (hd : 1 ≤ d) (A : P2Atoms (q + 1) r K) (hii : SlowVar P.f0)
    {D : Set E} (hDi : (interior D).Nonempty)
    (m : ℕ) (hmd : d ≤ m) (hβm : 2 * P.β0 < 2 * (m : ℝ) + 2)
    (h : ℕ → ℝ) (hh : ∀ n, 0 < h n) (hh0 : Tendsto h atTop (𝓝 0))
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D, ∃ i, dist (xd n i) y ≤ h n)
    (Kp : ℕ → ℝ) (hKp : ∀ᶠ n in atTop, Kp n ≤ h n ^ (-(1 - GaussianLean.Taper.closeExp d m)))
    (hKpT : Tendsto Kp atTop atTop)
    {CK : ℝ} (hKpN : ∀ᶠ n in atTop, h n ^ d * (1 + Kp n) ^ (2 * P.β0) ≤ CK)
    (ρ : ℕ → ℝ) (hρT : Tendsto ρ atTop atTop) (hρK : ∀ᶠ n in atTop, ρ n ≤ Kp n)
    (Cs : ℝ) (c : ℕ → (Fin (q + 1) → ℝ) → ℝ) (g' mm o : ℕ → (Fin (q + 1) → ℝ) → E → ℝ)
    (hgm : ∀ n v, Measurable (g' n v)) (hmm : ∀ n v, Measurable (mm n v)) (hom : ∀ n v, Measurable (o n v))
    (henv : ∀ n v (S : Set E), EnvSys S (g' n v) (mm n v) (o n v) Cs)
    (hcg : ∀ n v ω, c n v + g' n v ω = P.symb L n (fun b => v (Fin.castSucc b)) ω)
    {cm CA : ℝ} (hcm : 0 < cm)
    (hmlow : ∀ n v (ω : E), ‖ω‖ ≤ Kp n → cm * ∑ b ∈ Finset.univ.erase P.iτ, |v (Fin.castSucc b)| ≤ mm n v ω)
    (hmA : ∀ n v (ω : E), ‖ω‖ ≤ 2 * Kp n →
      mm n v ω ≤ CA * (∑ b ∈ Finset.univ.erase P.iτ, |v (Fin.castSucc b)|) * lamE (Kp n)⁻¹ ω)
    (hoA : ∀ n v (ω : E), ‖ω‖ ≤ 2 * Kp n →
      o n v ω ≤ CA * (∑ b ∈ Finset.univ.erase P.iτ, |v (Fin.castSucc b)|) * lamE (Kp n)⁻¹ ω * (1 + ‖ω‖)⁻¹)
    {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hnd : ∀ᶠ n in atTop, ∀ v : Fin (q + 1) → ℝ, v (Fin.last q) = 0 →
      c₀ * ((c n v) ^ 2 + (∑ b ∈ Finset.univ.erase P.iτ, |v (Fin.castSucc b)|) ^ 2) * Kp n ^ d ≤
        ∫ ω in closedAnnulus (ρ n) (Kp n), P.symb L n (fun b => v (Fin.castSucc b)) ω ^ 2) :
    ∃ c' : ℝ, 0 < c' ∧ ∀ᶠ n in atTop, ∀ v : Fin (q + 1) → ℝ, v (Fin.last q) = 0 →
      c' * ((c n v) ^ 2 + (∑ b ∈ Finset.univ.erase P.iτ, |v (Fin.castSucc b)|) ^ 2) * Kp n ^ d ≤
        v ⬝ᵥ (((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).Info n 0
          ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).η0 *ᵥ v) := by
  set CA' := max CA 0
  have hSv : ∀ v : Fin (q + 1) → ℝ, 0 ≤ ∑ b ∈ Finset.univ.erase P.iτ, |v (Fin.castSucc b)| := fun v =>
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hCAle : ∀ x : ℝ, 0 ≤ x → CA * x ≤ CA' * x := fun x hx => mul_le_mul_of_nonneg_right (le_max_left _ _) hx
  obtain ⟨c', hc', hjet⟩ := P.nlbeta_jet_lower_53d L K xd Δ hΔ σ0sq hσ hd A hii hDi m hmd hβm h hh hh0 hfill Kp hKp
    hKpT hKpN ρ hρT hρK ∅ (Finset.notMem_empty _) (fun _ => 0) (fun b hb => absurd hb (Finset.notMem_empty b))
    le_rfl (fun b hb => absurd hb (Finset.notMem_empty b)) Cs c g' mm o hgm hmm hom henv hcg hcm (le_max_right CA 0)
    (fun n v ω hω => by rw [svL_empty_53d, powEnv_empty_53d, add_zero]; exact hmlow n v ω hω)
    (fun n v ω hω => by
      rw [svL_empty_53d, powEnv_empty_53d, mul_zero, add_zero]
      exact (hmA n v ω hω).trans (mul_le_mul_of_nonneg_right (hCAle _ (hSv v)) (by
        have := one_le_lamE (Kp n)⁻¹ ω; linarith)))
    (fun n v ω hω => by
      rw [svL_empty_53d, powEnv_empty_53d, mul_zero, add_zero]
      exact (hoA n v ω hω).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hCAle _ (hSv v)) (by
        have := one_le_lamE (Kp n)⁻¹ ω; linarith)) (by positivity)))
    (fun b hb => absurd hb (Finset.notMem_empty b)) hc₀
    (by filter_upwards [hnd] with n hn v hv
        rw [jetB_empty_svL_53d, ← mul_assoc]; exact hn v hv)
  refine ⟨c', hc', ?_⟩
  filter_upwards [hjet] with n hn v hv
  have := hn v hv
  rw [jetB_empty_svL_53d, ← mul_assoc] at this
  exact this

/-- **`hnd_of_nondeg` is the case `S = ∅` of `hnd_of_nondeg_53d`.** -/
theorem hnd_of_nondeg_of_53d (hd : 1 ≤ d)
    (hND : AssNlBetaNondeg (fun Kf => (closedAnnulus 1 Kf : Set E)) P.phiK)
    {cφ : ℝ} (hcφ : 0 < cφ)
    (hφlow : ∀ᶠ Kf in atTop, ∀ b, cφ * Kf ^ d ≤ ∫ ω in (closedAnnulus 1 Kf : Set E), P.phiK Kf b ω ^ 2)
    (Kp ρ : ℕ → ℝ) (hKpT : Tendsto Kp atTop atTop) (hρ1 : ∀ᶠ n in atTop, 1 ≤ ρ n)
    (hρK : ∀ᶠ n in atTop, ρ n ≤ Kp n)
    (hρr : Tendsto (fun n => ρ n ^ d * (1 + Real.log (Kp n) + Real.log (1 + ρ n)) ^ 2 / Kp n ^ d) atTop (𝓝 0)) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ᶠ n in atTop, ∀ v : Fin (q + 1) → ℝ, v (Fin.last q) = 0 →
      c₀ * ((P.yK (L n) (Kp n) (fun b => v (Fin.castSucc b)) P.iτ) ^ 2 +
          (∑ b ∈ Finset.univ.erase P.iτ, |v (Fin.castSucc b)|) ^ 2) * Kp n ^ d ≤
        ∫ ω in (closedAnnulus (ρ n) (Kp n) : Set E), P.symb L n (fun b => v (Fin.castSucc b)) ω ^ 2 := by
  obtain ⟨c₀, hc₀, hev⟩ := P.hnd_of_nondeg_53d L hd ∅ (Finset.notMem_empty _) (Finset.notMem_empty _)
    (fun _ => 0) (fun b hb => absurd hb (Finset.notMem_empty b)) le_rfl
    (fun b hb => absurd hb (Finset.notMem_empty b)) hND hcφ
    (by filter_upwards [hφlow] with Kf hK b
        simp only [wtK_53d, Finset.notMem_empty, ite_false]; exact hK b)
    Kp ρ hKpT hρ1 hρK hρr (fun b hb => absurd hb (Finset.notMem_empty b))
  refine ⟨c₀, hc₀, ?_⟩
  filter_upwards [hev] with n hn v hv
  have := hn v hv
  rw [jetB_empty_svL_53d, ← mul_assoc] at this
  exact this

/-- **`nlbeta_infoConcl_paper` is the case `S = ∅` of `nlbeta_infoConcl_paper_53d`** (same statement as
`nlbeta_infoConcl_paper_K2r`, without its unused design hypothesis). -/
theorem nlbeta_infoConcl_paper_of_53d (hd : 1 ≤ d) (hL : ∀ n, L n = Lsc P.β0 (K n))
    {D D₂ : Set E} (hD : Bornology.IsBounded D) (hDi : (interior D₂).Nonempty) (hxD : ∀ n j, xd n j ∈ D)
    (A : P2Atoms (q + 1) r K) (hK : Tendsto K atTop atTop)
    (hii : SlowVar P.f0)
    (m : ℕ) (hmd : d ≤ m) (hβm : 2 * P.β0 < 2 * (m : ℝ) + 2)
    (h : ℕ → ℝ) (hh : ∀ n, 0 < h n) (hh0 : Tendsto h atTop (𝓝 0))
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D₂, ∃ i, dist (xd n i) y ≤ h n)
    (Kp : ℕ → ℝ) (hKp : ∀ᶠ n in atTop, Kp n ≤ h n ^ (-(1 - GaussianLean.Taper.closeExp d m)))
    (hKpT : Tendsto Kp atTop atTop)
    {CK : ℝ} (hKpN : ∀ᶠ n in atTop, h n ^ d * (1 + Kp n) ^ (2 * P.β0) ≤ CK)
    {cK Λ : ℝ} (hcK : 0 < cK) (hKpN' : ∀ᶠ n in atTop, cK * noiseFreq P.β0 (K n) ≤ Kp n)
    (hLK : ∀ n, |2 * (L n - Real.log (Kp n))| ≤ Λ)
    (ρ : ℕ → ℝ) (hρT : Tendsto ρ atTop atTop) (hρK : ∀ᶠ n in atTop, ρ n ≤ Kp n)
    (hρr : Tendsto (fun n => ρ n ^ d * (1 + Real.log (Kp n) + Real.log (1 + ρ n)) ^ 2 / Kp n ^ d) atTop (𝓝 0))
    (Cs : ℝ) (g' mm o : ℕ → (Fin (q + 1) → ℝ) → E → ℝ)
    (hgm : ∀ n v, Measurable (g' n v)) (hmm : ∀ n v, Measurable (mm n v)) (hom : ∀ n v, Measurable (o n v))
    (henv : ∀ n v (S : Set E), EnvSys S (g' n v) (mm n v) (o n v) Cs)
    (hcg : ∀ n v ω, P.yK (L n) (Kp n) (fun b => v (Fin.castSucc b)) P.iτ + g' n v ω =
      P.symb L n (fun b => v (Fin.castSucc b)) ω)
    {cm CA : ℝ} (hcm : 0 < cm)
    (hmlow : ∀ n v (ω : E), ‖ω‖ ≤ Kp n → cm * ∑ b ∈ Finset.univ.erase P.iτ, |v (Fin.castSucc b)| ≤ mm n v ω)
    (hmA : ∀ n v (ω : E), ‖ω‖ ≤ 2 * Kp n →
      mm n v ω ≤ CA * (∑ b ∈ Finset.univ.erase P.iτ, |v (Fin.castSucc b)|) * lamE (Kp n)⁻¹ ω)
    (hoA : ∀ n v (ω : E), ‖ω‖ ≤ 2 * Kp n →
      o n v ω ≤ CA * (∑ b ∈ Finset.univ.erase P.iτ, |v (Fin.castSucc b)|) * lamE (Kp n)⁻¹ ω * (1 + ‖ω‖)⁻¹)
    (hND : AssNlBetaNondeg (fun Kf => (closedAnnulus 1 Kf : Set E)) P.phiK)
    {cφ : ℝ} (hcφ : 0 < cφ)
    (hφlow : ∀ᶠ Kf in atTop, ∀ b, cφ * Kf ^ d ≤ ∫ ω in (closedAnnulus 1 Kf : Set E), P.phiK Kf b ω ^ 2)
    {ce Cj : ℝ} (hce : 0 < ce)
    (hee : ∀ᶠ n in atTop, ce * (((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).N n : ℝ) ≤
      ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).Info n 0 ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).η0
        (Fin.last q) (Fin.last q))
    (hcross : ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, ∀ a, a ≠ Fin.last q →
      |((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).Info n 0 ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).η0
          a (Fin.last q) +
        ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).Info n 0 ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).η0
          (Fin.last q) a| ≤
        2 * δ * Real.sqrt (noiseFreq P.β0 (K n) ^ d * (((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).N n : ℝ)))
    (hupJ : ∀ᶠ n in atTop, ∀ b : Fin q, b ≠ P.iτ → b ≠ P.iβ →
      ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).Info n 0 ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).η0
        (Fin.castSucc b) (Fin.castSucc b) ≤ Cj * noiseFreq P.β0 (K n) ^ d) :
    NlBetaInfoConcl (fun n => ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).Info n 0
        ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).η0) (Fin.castSucc P.iτ) (Fin.castSucc P.iβ)
      (fun n => noiseFreq P.β0 (K n)) d := by
  have hw : ∀ (Kf : ℝ) (b : Fin q), wtK_53d d (∅ : Finset (Fin q)) (fun _ => (0 : ℝ)) Kf b = Kf ^ d := fun Kf b => by
    simp only [wtK_53d, Finset.notMem_empty, ite_false]
  set CA' := max CA 0
  have hSv : ∀ v : Fin (q + 1) → ℝ, 0 ≤ ∑ b ∈ Finset.univ.erase P.iτ, |v (Fin.castSucc b)| := fun v =>
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hCAle : ∀ x : ℝ, 0 ≤ x → CA * x ≤ CA' * x := fun x hx => mul_le_mul_of_nonneg_right (le_max_left _ _) hx
  refine (P.nlbeta_infoConcl_paper_53d L K xd Δ hΔ σ0sq hσ hd hL hD hDi hxD A hK hii m hmd hβm h hh hh0 hfill Kp hKp
    hKpT hKpN hcK hKpN' hLK ρ hρT hρK hρr ∅ (Finset.notMem_empty _) (Finset.notMem_empty _) (fun _ => 0)
    (fun b hb => absurd hb (Finset.notMem_empty b)) le_rfl (fun b hb => absurd hb (Finset.notMem_empty b))
    (fun b hb => absurd hb (Finset.notMem_empty b)) (fun b hb => absurd hb (Finset.notMem_empty b))
    Cs g' mm o hgm hmm hom henv hcg hcm (le_max_right CA 0)
    (fun n v ω hω => by rw [svL_empty_53d, powEnv_empty_53d, add_zero]; exact hmlow n v ω hω)
    (fun n v ω hω => by
      rw [svL_empty_53d, powEnv_empty_53d, mul_zero, add_zero]
      exact (hmA n v ω hω).trans (mul_le_mul_of_nonneg_right (hCAle _ (hSv v)) (by
        have := one_le_lamE (Kp n)⁻¹ ω; linarith)))
    (fun n v ω hω => by
      rw [svL_empty_53d, powEnv_empty_53d, mul_zero, add_zero]
      exact (hoA n v ω hω).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hCAle _ (hSv v)) (by
        have := one_le_lamE (Kp n)⁻¹ ω; linarith)) (by positivity)))
    hND hcφ (by filter_upwards [hφlow] with Kf hK b; rw [hw]; exact hK b) (Cj := Cj) hce hee
    (fun δ hδ => by
      filter_upwards [hcross δ hδ] with n hn b
      rw [hw]; exact hn _ (Fin.castSucc_ne_last b))
    (by filter_upwards [hupJ] with n hn b h1 h2; rw [hw]; exact hn b h1 h2)).1

end NlBetaFamily

end MLEJets.NlBeta
