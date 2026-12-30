import MLEJets.Bridge.ThmNuggetPaper_56d
import MLEJets.Skeleton.Part1
import MLEJets.Bridge.ThmPart2_55j
noncomputable section
set_option autoImplicit false
namespace MLEJets.Bridge
open Real MeasureTheory Filter Topology Matrix Set GaussianLean GaussianLean.Skeleton GaussianLean.Skeleton.LK Metric
open GaussianLean.TaperGrid GaussianLean.Poisson GaussianLean.Christoffel ProbabilityTheory
variable {q r d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
namespace P1ScoreLocal'
variable (P : P1ScoreLocal' q (P2Vec r) d)

/-- `thm:gridnoise`: from the hypotheses of `thm:nugget`: the diagonal entries of `I_h` and `Ĩ^ε_h` are equivalent; `ass:infoeps`
holds on the grid; `Γ_n = diag(I)^{-1/2} I diag(I)^{-1/2} → Γ`. -/
theorem gridnoise_56w (hd : 1 ≤ d)
    (hB : GradB2_56d (P.ℓ P.θ0 P.η0) (fun a ω => P.Dℓ P.θ0 P.η0 ω (Pi.single a 1)) P.γ) (hγd : ∀ j, 2 * P.γ j ≤ d)
    {σ : ℝ} (hσ : 0 < σ) {Dd : Set E} {h : ℕ → ℝ} {K : ℕ → ℕ} {m : ∀ n, Fin (K n) → Fin d → ℤ} {x : ∀ n, Fin (K n) → E}
    (G : GridDesign_56d Dd h K m x) {N : ℕ → ℝ} {c₁ c₂ : ℝ} (hN : NoiseFreq_56d d P.s h N c₁ c₂)
    {Γ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ} (hC : P.AssCNoise_56d Dd σ h N Γ) :
    (∀ a, Tendsto (fun n => P.rawInfo_53x K x σ n a a / P.whittle_56d Dd σ (h n) a a) atTop (𝓝 1)) ∧
    P.InfoEps_53x K x σ ∧
    (∀ a b, Tendsto (fun n => P.rawInfo_53x K x σ n a b /
      (√(P.rawInfo_53x K x σ n a a) * √(P.rawInfo_53x K x σ n b b))) atTop (𝓝 (Γ a b))) ∧
    (∀ j, 2 * P.γ j < d → ∃ c > (0 : ℝ), ∃ C : ℝ, ∀ᶠ n in atTop,
      c * (K n : ℝ) ^ (((d : ℝ) - 2 * P.γ j) / P.s) ≤ P.rawInfo_53x K x σ n (Fin.castSucc j) (Fin.castSucc j) ∧
      P.rawInfo_53x K x σ n (Fin.castSucc j) (Fin.castSucc j) ≤ C * (K n : ℝ) ^ (((d : ℝ) - 2 * P.γ j) / P.s)) ∧
    (∀ j, 2 * P.γ j = d → ∃ c > (0 : ℝ), ∃ C : ℝ, ∀ᶠ n in atTop,
      c * Real.log (K n) ≤ P.rawInfo_53x K x σ n (Fin.castSucc j) (Fin.castSucc j) ∧
      P.rawInfo_53x K x σ n (Fin.castSucc j) (Fin.castSucc j) ≤ C * Real.log (K n)) ∧
    Tendsto (fun n => P.rawInfo_53x K x σ n (Fin.last q) (Fin.last q) / ((K n : ℝ) / (2 * σ ^ 2))) atTop (𝓝 1) := by
  obtain ⟨h1, -, h3, ⟨cN, hcN, CN, h4⟩, h5, h6, -⟩ := P.thm_nugget_paper_56d hd hB hγd hσ G hN hC
  have hs0 : 0 < P.s := lt_of_le_of_lt (Nat.cast_nonneg d) P.s_gt
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hKt := card_grid_56d hd G.pos G.tendsto G.bdd G.vol G.frontier G.grid
  -- positivity and `Δ²J^ε ≤ C`, through an extension
  have hext : (∀ n a, 0 < P.whittle_56d Dd σ (h n) a a) ∧ ∃ Cn : ℝ, ∀ᶠ n in atTop, ∀ j : Fin q,
      P.whittleΔ_56d Dd σ (h n) (Fin.castSucc j) ^ 2 * P.Jε_53x K n j ≤ Cn := by
    obtain ⟨D⟩ := P.exists_ext_53x
    have hR : (0 : ℝ) < 1 := one_pos
    set Q := P1ScoreLocal.RetData.extend D 1 hR
    have ef : Q.f0R = P.f0L_56d := funext fun v => congrArg Real.exp (ext_ell0_53x P D hR (WithLp.toLp 2 v))
    have eg : Q.g0R = P.g0L_56d := funext fun a => funext fun v => by
      show Q.sc a (WithLp.toLp 2 v) * Q.f0R v = _
      rw [ef]; exact congrArg (· * P.f0L_56d v) (ext_Dell0_53x P D hR (WithLp.toLp 2 v) a)
    have hB' : GradB2_56d (Q.ℓ Q.θ0 Q.η0) Q.sc Q.γ := by
      have e1 : Q.ℓ Q.θ0 Q.η0 = P.ℓ P.θ0 P.η0 := funext fun ω => ext_ell0_53x P D hR ω
      have e2 : Q.sc = fun a ω => P.Dℓ P.θ0 P.η0 ω (Pi.single a 1) :=
        funext fun a => funext fun ω => ext_Dell0_53x P D hR ω a
      rw [e1, e2]; exact hB
    have hgr' : ∃ C : ℝ, ∀ n (j : Fin q), ∫ ω in gridCube (d := d) (h n) 0, (mEnv (h n) (Q.γ j) ω * phi_56d Q.s (N n) (h n) ω) ^ 2 ≤
        C * whitN_56d Dd Q.f0R Q.g0R σ (h n) (Fin.castSucc j) (Fin.castSucc j) := by rw [ef, eg]; exact hC.growth
    have hN' : NoiseFreq_56d d Q.s h N c₁ c₂ := hN
    have hI := Q.nugget_info_56d hB' hd hγd hσ G.pos G.le_one G.tendsto hN' K x m G.inj G.x_eq G.meas G.bdd G.vol G.frontier G.grid hgr'
    have hnz := Q.nugget_noise_56d hB' hd hγd hσ G.pos G.le_one G.tendsto hN' K x m G.inj G.x_eq G.meas G.bdd G.vol G.frontier G.grid hgr'
    rw [ef, eg] at hI hnz
    exact ⟨hI.1, hnz.2.2⟩
  obtain ⟨hpos, Cn, hCn⟩ := hext
  set J := fun n => P.whittle_56d Dd σ (h n) with hJ
  set Δ := fun n => P.whittleΔ_56d Dd σ (h n) with hΔ
  set I := fun n => P.rawInfo_53x K x σ n with hI
  have hΔpos : ∀ n a, 0 < Δ n a := fun n a => rpow_pos_of_pos (hpos n a) _
  have hΔsq : ∀ n a, Δ n a ^ 2 = (J n a a)⁻¹ := fun n a => by
    have h0 : 0 < P.whittle_56d Dd σ (h n) a a := hpos n a
    simp only [hΔ, whittleΔ_56d, hJ]
    rw [← rpow_natCast, ← rpow_mul h0.le, show (-(1:ℝ) / 2 * ((2:ℕ):ℝ)) = -1 by norm_num, rpow_neg_one]
  have hGm : Tendsto (fun n => P3norm (Δ n) (I n)) atTop (𝓝 Γ) := P3_Gamma_tendsto Δ I J Γ h1 hC.lim
  have hG : ∀ a b, Tendsto (fun n => Δ n a * I n a b * Δ n b) atTop (𝓝 (Γ a b)) := fun a b => by
    have := (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hGm a)) b
    exact this.congr fun n => P3norm_apply _ _ _ _
  have hΓ1 : ∀ a, Γ a a = 1 := fun a => by
    have h2 := (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hC.lim a)) a
    refine tendsto_nhds_unique h2 (tendsto_const_nhds.congr fun n => ?_)
    rw [P3norm_apply, mul_right_comm, ← sq]
    have := hΔsq n a
    show (1 : ℝ) = Δ n a ^ 2 * J n a a
    rw [this, inv_mul_cancel₀ (hpos n a).ne']
  have hdiag : ∀ a, Tendsto (fun n => Δ n a ^ 2 * I n a a) atTop (𝓝 1) := fun a => by
    have := hG a a; rw [hΓ1] at this
    exact this.congr fun n => by ring
  have hrat : ∀ a, Tendsto (fun n => I n a a / J n a a) atTop (𝓝 1) := fun a =>
    (hdiag a).congr fun n => by rw [hΔsq, div_eq_inv_mul]
  have hGn : ∀ a b, Tendsto (fun n => I n a b / (√(I n a a) * √(I n b b))) atTop (𝓝 (Γ a b)) := fun a b => by
    have h2 := (hG a b).div (((hdiag a).sqrt).mul ((hdiag b).sqrt)) (by simp)
    simp only [Real.sqrt_one, mul_one, div_one] at h2
    refine h2.congr fun n => ?_
    show Δ n a * I n a b * Δ n b / (√(Δ n a ^ 2 * I n a a) * √(Δ n b ^ 2 * I n b b)) = _
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (hΔpos n a).le, Real.sqrt_sq (hΔpos n b).le]
    have ha := (hΔpos n a).ne'; have hb := (hΔpos n b).ne'
    rw [show Δ n a * √(I n a a) * (Δ n b * √(I n b b)) = (Δ n a * Δ n b) * (√(I n a a) * √(I n b b)) by ring,
      show Δ n a * I n a b * Δ n b = (Δ n a * Δ n b) * I n a b by ring, mul_div_mul_left _ _ (mul_ne_zero ha hb)]
  have hbnd : ∀ a, ∀ᶠ n in atTop, J n a a / 2 ≤ I n a a ∧ I n a a ≤ 2 * J n a a := fun a => by
    filter_upwards [(hrat a).eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
      (hrat a).eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 2))] with n a1 a2
    have h0 := hpos n a
    rw [lt_div_iff₀ h0] at a1; rw [div_lt_iff₀ h0] at a2
    exact ⟨by linarith, a2.le⟩
  have hεε : Tendsto (fun n => I n (Fin.last q) (Fin.last q) / ((K n : ℝ) / (2 * σ ^ 2))) atTop (𝓝 1) := by
    have := (hrat (Fin.last q)).mul h6
    rw [one_mul] at this
    refine this.congr fun n => ?_
    show _ / _ * (J n (Fin.last q) (Fin.last q) / _) = _
    rw [div_mul_div_cancel₀ (hpos n _).ne']
  refine ⟨hrat, ⟨⟨⟨(2 * max Cn 1)⁻¹, by positivity, ?_⟩, ?_⟩, ?_⟩, hGn, fun j hj => ?_, fun j hj => ?_, hεε⟩
  · filter_upwards [hCn, eventually_all.2 fun j : Fin q => hbnd (Fin.castSucc j)] with n a1 a2 j
    have h0 : 0 < J n (Fin.castSucc j) (Fin.castSucc j) := hpos n _
    have b1 : (J n (Fin.castSucc j) (Fin.castSucc j))⁻¹ * P.Jε_53x K n j ≤ max Cn 1 := by
      rw [← hΔsq]; exact (a1 j).trans (le_max_left _ _)
    rw [inv_mul_le_iff₀ h0] at b1
    have hm : 0 < max Cn 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
    refine le_trans ?_ (a2 j).1
    rw [inv_mul_le_iff₀ (by positivity)]
    calc _ ≤ _ := b1
      _ = _ := by ring
  · obtain ⟨mm, hm, hq⟩ := P3_posDef_lower Γ hC.posDef
    refine ⟨mm / 2, by positivity, ?_⟩
    have hconv : ∀ a b, Tendsto (fun n => (diagonal (fun a => 1 / √(I n a a)) * I n * diagonal (fun a => 1 / √(I n a a))) a b)
        atTop (𝓝 (Γ a b)) := fun a b => (hGn a b).congr fun n => by
      rw [mul_diagonal, diagonal_mul]
      rw [div_eq_mul_inv, mul_inv]; ring
    refine (eig_lower_of_tendsto hconv (c := mm / 2) (by positivity) fun u => ?_).mono fun n hn u => hn u
    have := hq (WithLp.toLp 2 u)
    rw [EuclideanSpace.norm_sq_eq] at this
    simp only [Real.norm_eq_abs, sq_abs] at this
    calc 2 * (mm / 2) * (u ⬝ᵥ u) = mm * ∑ i, u i ^ 2 := by simp only [dotProduct, sq]; ring
      _ ≤ _ := this
  · refine ⟨1 / (4 * σ ^ 2), by positivity, ?_⟩
    filter_upwards [hεε.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)), hKt.eventually_gt_atTop 0] with n a1 a2
    rw [lt_div_iff₀ (by positivity)] at a1
    refine le_trans (le_of_eq ?_) a1.le
    field_simp; ring
  · obtain ⟨c, hc, C, hj'⟩ := h3 j hj
    set e := ((d : ℝ) - 2 * P.γ j) / d with he
    have he0 : 0 ≤ e := div_nonneg (by linarith) hd0.le
    have hCN : 0 < CN := by
      obtain ⟨n, hn, hk⟩ := (h4.and (hKt.eventually_gt_atTop 0)).exists
      by_contra hcon
      have a1 : 0 < N n ^ (d : ℝ) := rpow_pos_of_pos (hN.pos n) _
      have a2 : 0 < (K n : ℝ) ^ ((d : ℝ) / P.s) := rpow_pos_of_pos hk _
      nlinarith [hn.2]
    refine ⟨c * cN ^ e / 2, by positivity, 2 * max C 0 * CN ^ e, ?_⟩
    filter_upwards [h4, hbnd (Fin.castSucc j), hKt.eventually_gt_atTop 0] with n a1 a2 a3
    have hNp := hN.pos n
    have e1 : (N n ^ (d : ℝ)) ^ e = N n ^ ((d : ℝ) - 2 * P.γ j) := by
      rw [← rpow_mul hNp.le]; congr 1; rw [he]; field_simp
    have e2 : ((K n : ℝ) ^ ((d : ℝ) / P.s)) ^ e = (K n : ℝ) ^ (((d : ℝ) - 2 * P.γ j) / P.s) := by
      rw [← rpow_mul a3.le]; congr 1; rw [he]; field_simp
    have b1 := rpow_le_rpow (by positivity) a1.1 he0
    have b2 := rpow_le_rpow (by positivity) a1.2 he0
    rw [mul_rpow hcN.le (by positivity), e1, e2] at b1
    rw [mul_rpow hCN.le (by positivity), e1, e2] at b2
    have c1 : c * N n ^ ((d : ℝ) - 2 * P.γ j) ≤ J n (Fin.castSucc j) (Fin.castSucc j) := (hj' n).1
    have c2 : J n (Fin.castSucc j) (Fin.castSucc j) ≤ C * N n ^ ((d : ℝ) - 2 * P.γ j) := (hj' n).2
    constructor
    · have := mul_le_mul_of_nonneg_left b1 hc.le
      linarith [a2.1]
    · have h7 : C * N n ^ ((d : ℝ) - 2 * P.γ j) ≤ max C 0 * (CN ^ e * (K n : ℝ) ^ (((d : ℝ) - 2 * P.γ j) / P.s)) :=
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)).trans (mul_le_mul_of_nonneg_left b2 (le_max_right _ _))
      linarith [a2.2]
  · obtain ⟨c, hc, C, hj'⟩ := (h5 j hj).2
    have hCN : 0 < CN := by
      obtain ⟨n, hn, hk⟩ := (h4.and (hKt.eventually_gt_atTop 0)).exists
      by_contra hcon
      have a1 : 0 < N n ^ (d : ℝ) := rpow_pos_of_pos (hN.pos n) _
      have a2 : 0 < (K n : ℝ) ^ ((d : ℝ) / P.s) := rpow_pos_of_pos hk _
      nlinarith [hn.2]
    have hlog : Tendsto (fun n => Real.log (K n : ℝ)) atTop atTop := Real.tendsto_log_atTop.comp hKt
    refine ⟨c / (4 * P.s), by positivity, 4 * max C 0 / P.s, ?_⟩
    filter_upwards [h4, hbnd (Fin.castSucc j), hKt.eventually_gt_atTop 0, hj',
      hlog.eventually_ge_atTop (2 * P.s / d * |Real.log cN|), hlog.eventually_ge_atTop (P.s / d * |Real.log CN|)] with n a1 a2 a3 a4 a5 a6
    have hNp := hN.pos n
    have b1 := Real.log_le_log (by positivity) a1.1
    have b2 := Real.log_le_log (by positivity) a1.2
    rw [Real.log_mul hcN.ne' (by positivity), Real.log_rpow a3, Real.log_rpow hNp] at b1
    rw [Real.log_mul hCN.ne' (by positivity), Real.log_rpow a3, Real.log_rpow hNp] at b2
    have a5' : 2 * |Real.log cN| ≤ d / P.s * Real.log (K n) := by
      have := mul_le_mul_of_nonneg_left a5 (by positivity : (0:ℝ) ≤ d / P.s)
      calc _ = d / P.s * (2 * P.s / d * |Real.log cN|) := by field_simp
        _ ≤ _ := this
    have a6' : |Real.log CN| ≤ d / P.s * Real.log (K n) := by
      have := mul_le_mul_of_nonneg_left a6 (by positivity : (0:ℝ) ≤ d / P.s)
      calc _ = d / P.s * (P.s / d * |Real.log CN|) := by field_simp
        _ ≤ _ := this
    have l1 : Real.log (K n) / (2 * P.s) ≤ Real.log (N n) := by
      have : d * (Real.log (K n) / (2 * P.s)) ≤ d * Real.log (N n) := by
        have e : (d : ℝ) * (Real.log (K n) / (2 * P.s)) = d / P.s * Real.log (K n) / 2 := by field_simp
        rw [e]; linarith [neg_abs_le (Real.log cN)]
      exact le_of_mul_le_mul_left this hd0
    have l2 : Real.log (N n) ≤ 2 * Real.log (K n) / P.s := by
      have : d * Real.log (N n) ≤ d * (2 * Real.log (K n) / P.s) := by
        have e : (d : ℝ) * (2 * Real.log (K n) / P.s) = 2 * (d / P.s * Real.log (K n)) := by field_simp
        rw [e]; linarith [le_abs_self (Real.log CN)]
      exact le_of_mul_le_mul_left this hd0
    have hl0 : 0 ≤ Real.log (N n) := by
      refine le_trans ?_ l1
      have : 0 ≤ Real.log (K n) := le_trans (by positivity) a5
      positivity
    have c1 : c * Real.log (N n) ≤ J n (Fin.castSucc j) (Fin.castSucc j) := a4.1
    have c2 : J n (Fin.castSucc j) (Fin.castSucc j) ≤ C * Real.log (N n) := a4.2
    constructor
    · have := mul_le_mul_of_nonneg_left l1 hc.le
      have e : c / (4 * P.s) * Real.log (K n) = c * (Real.log (K n) / (2 * P.s)) / 2 := by field_simp; ring
      rw [e]; linarith [a2.1]
    · have h7 : C * Real.log (N n) ≤ max C 0 * (2 * Real.log (K n) / P.s) :=
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hl0).trans (mul_le_mul_of_nonneg_left l2 (le_max_right _ _))
      have e : 4 * max C 0 / P.s * Real.log (K n) = 2 * (max C 0 * (2 * Real.log (K n) / P.s)) := by ring
      rw [e]; linarith [a2.2]

end P1ScoreLocal'
/-- The minimax bound of `thm:part2`(b) applies on the noisy grid: `ass:infoeps` is derived, not assumed. -/
theorem gridnoise_bound_56w (P : P1ScoreLocal' q (P2Vec r) d) (hd : 1 ≤ d)
    (hB : GradB2_56d (P.ℓ P.θ0 P.η0) (fun a ω => P.Dℓ P.θ0 P.η0 ω (Pi.single a 1)) P.γ) (hγd : ∀ j, 2 * P.γ j ≤ d)
    {σ : ℝ} (hσ : 0 < σ) {Dd : Set E} {h : ℕ → ℝ} {K : ℕ → ℕ} {m : ∀ n, Fin (K n) → Fin d → ℤ} {x : ∀ n, Fin (K n) → E}
    (G : GridDesign_56d Dd h K m x) {N : ℕ → ℝ} {c₁ c₂ : ℝ} (hN : NoiseFreq_56d d P.s h N c₁ c₂)
    {Γ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ} (hC : P.AssCNoise_56d Dd σ h N Γ)
    (D : P1ScoreLocal.RetData (P1ScoreLocal'.toLocal P)) {R : ℝ} (hR : 0 < R) :
    let Q := P1ScoreLocal.RetData.extend D R hR
    ∀ η ∈ Q.H', LamMinimaxAt (Q.noisyCov K x (Q.natΔ K x σ) (Q.natΔ_pos K x σ) σ hσ).linExper_55i η := by
  intro Q
  have hi : Q.InfoEpsJet K x σ := (P1ScoreLocal'.infoEpsJet_ext_53x P K x σ D hR).2
    (P.gridnoise_56w hd hB hγd hσ G hN hC).2.1.1
  exact Q.part2_b_lamMin_lin_55i K x σ hσ (D.W_open.mem_nhds D.θ0_mem) hd hγd
    (card_grid_56d hd G.pos G.tendsto G.bdd G.vol G.frontier G.grid) G.bdd
    (fun n j => by rw [G.x_eq n]; exact (G.grid n _).2 ⟨j, rfl⟩) hi
end MLEJets.Bridge
