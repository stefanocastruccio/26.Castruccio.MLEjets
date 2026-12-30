import MLEJets.NlBetaLowerAsymp
import MLEJets.Bridge.LRc.Data

/-! Generated (version 51m): the theorems of `NlBetaLowerAsymp.lean` used by
`thm:part2`(c) (a)(iii)+(b) (`affFamilyK_nlbeta_b`), restated on locally regular designs (`ass:nlregular`, bundled as
`NlRegData`; Construction 4 via `constr4_mixed_concrete`); names `…_LR51`. -/
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false
namespace MLEJets.NlBeta
open MeasureTheory Filter Topology Set Metric GaussianLean Module Matrix
open MLEJets.Bridge GaussianLean.Skeleton MLEJets.QuClose
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
namespace NlBetaFamily
variable {q r : ℕ} (P : NlBetaFamily q r d)
variable (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (Δ : ℕ → Fin (q + 1) → ℝ)
  (hΔ : ∀ n a, 0 < Δ n a) (σ0sq : ℝ) (hσ : 0 < σ0sq)
open MLEJets.Part1Lower GaussianLean.R1 GaussianLean.Taper GaussianLean.L2CosSin GaussianLean.L2Compression in

open MLEJets.Part1Lower GaussianLean.R1 GaussianLean.Taper GaussianLean.L2CosSin GaussianLean.L2Compression in
set_option maxHeartbeats 2000000 in
/-- **`prop:nlbeta`(a), lower bound, asymptotic form** on the noisy model with the smoothness as a coordinate: the
Construction 2 data at `K'_n` (`constr2_mixed_concrete`, logarithmic Rayleigh error `ϵ^L_nB(v,k)`, `symb_logOsc`)
fed into `nlbeta_pb_lower_fixed`. For any family of envelope systems of `s_v − c_{n,v}` whose `m` dominates
`c_m∑_{b≠τ}|v_b|` on `|k| ≤ K'_n`, eventually for every jet direction:
`κ{(1−η)(∫_{ρ_n≤|ω|≤K'_n}s_v² − E_lat) − η⁻¹E_diag(ε'_n)} ≤ 2vᵀIₙv`, `ε'_n → 0`. The design hypotheses are fill
distance `h_n → 0` on a set with nonempty interior, `K'_n ≤ h_n^{-(1-a)}` (`a = closeExp d m`), and
`h_n^d(1+K'_n)^{2β₀}` bounded (`lem:tv-noise`, `K' = N_n/M`). -/
theorem nlbeta_pb_lower_asymp_LR51 (hd : 1 ≤ d) (A : P2Atoms (q + 1) r K) (hii : SlowVar P.f0)
    {K₁ : Set E} (hK₁c : IsCompact K₁) (hK₁i : (interior K₁).Nonempty) (hx : ∀ n, Function.Injective (xd n))
    (m : ℕ) (hmd : d ≤ m) (hβm : 2 * P.β0 < 2 * (m : ℝ) + 2)
    (h : ℕ → ℝ) (hh : ∀ n, 0 < h n) (hh0 : Tendsto h atTop (𝓝 0))
    {c₁r C₁r : ℝ} (hc₁r : 0 < c₁r)
    (hreg : ∀ᶠ n in atTop, MLEJets.Part1Lower.NlRegularAt m (xd n) ((K n : ℕ) : ℝ) (h n) c₁r C₁r K₁)
    (Kp : ℕ → ℝ) (hKp : ∀ᶠ n in atTop, Kp n ≤ h n ^ (-(1 - closeExp d m))) (hKp0 : ∀ᶠ n in atTop, 0 ≤ Kp n)
    {CK : ℝ} (hKpN : ∀ᶠ n in atTop, (1 + Kp n) ^ (2 * P.β0) / ((K n : ℕ) : ℝ) ≤ CK)
    (ρ : ℕ → ℝ) (hρT : Tendsto ρ atTop atTop)
    (Cs : ℝ) (c : ℕ → (Fin (q + 1) → ℝ) → ℝ) (g' mm o : ℕ → (Fin (q + 1) → ℝ) → E → ℝ)
    (hgm : ∀ n v, Measurable (g' n v)) (hmm : ∀ n v, Measurable (mm n v)) (hom : ∀ n v, Measurable (o n v))
    (henv : ∀ n v (S : Set E), EnvSys S (g' n v) (mm n v) (o n v) Cs)
    (hcg : ∀ n v ω, c n v + g' n v ω = P.symb L n (fun b => v (Fin.castSucc b)) ω)
    {cm : ℝ} (hcm : 0 < cm)
    (hmlow : ∀ n v (ω : E), ‖ω‖ ≤ Kp n → cm * ∑ b ∈ Finset.univ.erase P.iτ, |v (Fin.castSucc b)| ≤ mm n v ω) :
    ∃ (χ : E → ℝ) (Lc κ Cb Cc : ℝ) (ε' : ℕ → ℝ), IsTaper χ ∧ 0 < Lc ∧ 0 < κ ∧ 0 ≤ Cb ∧ 0 ≤ Cc ∧
      Tendsto ε' atTop (𝓝 0) ∧ ∀ R : ℝ, 0 ≤ R → ∀ η : ℝ, 0 < η → η ≤ 1 → ∀ᶠ n in atTop,
      ∀ v : Fin (q + 1) → ℝ, v (Fin.last q) = 0 →
      κ * ((1 - η) * ((∫ ω in closedAnnulus (ρ n) (Kp n), P.symb L n (fun b => v (Fin.castSucc b)) ω ^ 2) -
              ElatC d Cc (√d * (2 * Real.pi / Lc)) (ρ n) (Kp n) (c n v) (mm n v) (o n v)) -
            η⁻¹ * EdiagC d Cb R (tauR (angFT (cplx χ)) (2 * P.β0 + (d : ℝ) / 2) R) (ε' n) (ρ n) (Kp n)
              (mm n v) (o n v)) ≤
        2 * (v ⬝ᵥ (((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).Info n 0
          ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).η0 *ᵥ v)) := by
  classical
  -- the taper
  obtain ⟨c0, hc0⟩ := hK₁i
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isOpen_interior c0 hc0
  obtain ⟨χ, hχ, hχs, hχ01, hχc, -⟩ := exists_taper c0 (r := ε / 4) (by positivity)
  have hχK : tsupport χ ⊆ K₁ := hχs.trans ((ball_subset_ball (by linarith)).trans (hball.trans interior_subset))
  obtain ⟨a0, Lc, hLc, hcube⟩ :=
    GaussianLean.TaperChristoffel.exists_cube_of_isBounded hχ.compact.isCompact.isBounded
  have hsupp : Function.support χ ⊆ cube a0 Lc := (subset_tsupport _).trans hcube
  have h1 : ∀ y, |χ y| ≤ 1 := fun y => abs_le.2 ⟨by linarith [(hχ01 y).1], (hχ01 y).2⟩
  have hne : ∃ y, χ y ≠ 0 := ⟨c0, by rw [hχc]; exact one_ne_zero⟩
  have hC0 : 0 < P.C0 := by
    have h := (P.lo 0).trans (P.hi 0)
    have : (0 : ℝ) < (1 + ‖(0 : E)‖) ^ (-(2 * P.β0)) := by positivity
    nlinarith [P.c0_pos]
  -- Construction 2 with the logarithmic Rayleigh clause
  obtain ⟨k, e, he, Wh', ε'p, εU, ϵL, CN, -, hεU0, hεU, hϵL0, hϵL, hϵLh, hCN, hC2⟩ :=
    MLEJets.Part1Lower.constr4_mixed_concrete (P.p1Cov K xd) hd P.c0_pos hC0 P.dim_lt P.lo P.hi P.f0_even P.integrable_logW_f0
      hχ hne h1 a0 hLc hsupp hK₁c hχK m hmd hβm (ι := Fin 0) (fun b => b.elim0) (fun b => b.elim0)
      (fun b => b.elim0) hx h hh hh0 hc₁r hreg ρ Kp hKp hKp0
  obtain ⟨Cl, hCl, hosc⟩ := P.symb_logOsc L
  -- `eq:pb-lower` at fixed `R`, `η`
  set CN' : ℝ := Real.sqrt (CN * CK)
  obtain ⟨κ, Cb, Cc, ρ₁, hκ, hCb, hCc, hfix⟩ := P.nlbeta_pb_lower_fixed L K xd Δ hΔ σ0sq hσ A hii hχ hne a0 hLc
    hsupp h1 (aτ := 2 * P.β0 + (d : ℝ) / 2) le_rfl Cs CN'
  -- `ε'_n = ϵ^L_n C_l(1 + log 2 + log(1/h_n))/c_m`
  set ε' : ℕ → ℝ := fun n => Cl / cm * ((1 + Real.log 2) * ϵL n + ϵL n * Real.log (1 / h n))
  have hε' : Tendsto ε' atTop (𝓝 0) := by
    have := ((hϵL.const_mul (1 + Real.log 2)).add hϵLh).const_mul (Cl / cm)
    simp only [mul_zero, add_zero] at this
    exact this
  refine ⟨χ, Lc, κ, Cb, Cc, ε', hχ, hLc, hκ, hCb, hCc, hε', fun R hR η hη0 hη1 => ?_⟩
  filter_upwards [hC2, hεU.eventually (ge_mem_nhds one_pos), hKpN,
    hρT.eventually_ge_atTop (max (max ρ₁ (2 * R)) (max (2 * (√d * (2 * Real.pi / Lc))) 1)),
    hh0.eventually (ge_mem_nhds one_pos), hKp, hKp0] with n ⟨M', u, ut, hu1, hgram, hclose, hray, hnoise⟩ hεUn
    hKpNn hρn hh1 hKpn hKp0n v hv
  set vj : Fin q → ℝ := fun b => v (Fin.castSucc b)
  set Sv := ∑ b ∈ Finset.univ.erase P.iτ, |vj b|
  have hSv : 0 ≤ Sv := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hhn := hh n
  have hl0 : 0 ≤ Real.log (1 / h n) := Real.log_nonneg (by rw [le_div_iff₀ hhn]; linarith)
  set dk : E → ℝ := fun ω => ϵL n * (Cl * (1 + Real.log (1 + ‖ω‖)) * Sv)
  -- the whitening
  have hWu := Wh'.unit n
  have hWW : Wh'.W n * (Wh'.W n)ᵀ = specCov volume (xd n ∘ e n) P.f0 := Wh'.eq_f0 n
  -- the noise level
  have hεN : Real.sqrt (CN / ((K n : ℕ) : ℝ) * (1 + Kp n) ^ (2 * P.β0)) ≤ CN' := by
    refine Real.sqrt_le_sqrt ?_
    rw [div_mul_eq_mul_div, mul_div_assoc]; exact mul_le_mul_of_nonneg_left hKpNn hCN
  refine hfix n v hv (k n) (e n) (he n) (Wh'.W n) (Wh'.W n)⁻¹ (Matrix.nonsing_inv_mul _ hWu)
    (Matrix.mul_nonsing_inv _ hWu) hWW M' (ρ n) (Kp n) R hR hρn u ut _ (εU n) hu1 hgram hclose hnoise
    (Real.sqrt_nonneg _) hεN (hεU0 n) hεUn (c n v) (ε' n) (g' n v) (mm n v) (o n v) dk (hgm n v) (hmm n v)
    (hom n v) (henv n v _) ?_ (hcg n v) ?_ η hη0 hη1
  · -- `d_k ≤ ε'_n m(k)` on the lattice
    rintro _ ⟨i, hi, rfl⟩
    have hik : ‖lcPt d (2 * Real.pi / Lc) i‖ ≤ Kp n := ((mem_annIdx (by positivity) i).1 hi).2
    have hm := hmlow n v _ hik
    have hKh : Kp n ≤ (h n)⁻¹ := by
      refine hKpn.trans ?_
      have := Real.rpow_le_rpow_of_exponent_ge hhn hh1 (show (-1 : ℝ) ≤ -(1 - closeExp d m) by
        have : 0 ≤ closeExp d m := by unfold closeExp; positivity
        linarith)
      rwa [Real.rpow_neg_one] at this
    have hlog : Real.log (1 + ‖lcPt d (2 * Real.pi / Lc) i‖) ≤ Real.log 2 + Real.log (1 / h n) := by
      rw [← Real.log_mul (by norm_num) (by positivity)]
      refine Real.log_le_log (by positivity) ?_
      have : 1 ≤ (h n)⁻¹ := one_le_inv_iff₀.2 ⟨hhn, hh1⟩
      rw [one_div]; linarith
    have hϵ := hϵL0 n
    calc dk (lcPt d (2 * Real.pi / Lc) i) = ϵL n * (Cl * (1 + Real.log (1 + ‖lcPt d (2 * Real.pi / Lc) i‖)) * Sv) :=
          rfl
      _ ≤ ϵL n * (Cl * (1 + Real.log 2 + Real.log (1 / h n)) * Sv) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hCl) hSv) hϵ
      _ = ε' n * (cm * Sv) := by simp only [ε']; field_simp
      _ ≤ ε' n * mm n v (lcPt d (2 * Real.pi / Lc) i) := by
          refine mul_le_mul_of_nonneg_left hm ?_
          simp only [ε']; positivity
  · -- the Rayleigh clause
    intro i
    have hk := hosc n vj (lat Lc i.1)
    have hlk : 0 ≤ Real.log (1 + ‖lat Lc i.1‖) := Real.log_nonneg (by linarith [norm_nonneg (lat Lc i.1)])
    have hBpos : 0 ≤ Cl * (1 + Real.log (1 + ‖lat Lc i.1‖)) * Sv :=
      mul_nonneg (mul_nonneg hCl (by linarith)) hSv
    have H := hray i (fun _ => 0) (P.symb L n vj) (fun b => b.elim0)
      (Cl * (1 + Real.log (1 + ‖lat Lc i.1‖)) * Sv) measurable_const (P.symb_meas L n vj) (fun _ => rfl)
      (P.symb_even L n vj) (fun b => b.elim0) (fun ω => by simp) hBpos (hk · )
    simp only [zero_add, Finset.univ_eq_empty, Finset.sum_empty, mul_zero] at H
    refine H.trans (le_of_eq ?_)
    simp only [dk]
    rfl

end NlBetaFamily
end MLEJets.NlBeta
end
