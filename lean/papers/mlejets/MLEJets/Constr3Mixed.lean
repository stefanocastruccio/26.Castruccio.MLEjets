import MLEJets.Constr2NoiseLog
import MLEJets.Constr3Concrete

/-!
# Construction 3 with the Rayleigh clause for mixed (power + logarithmic) symbols

Paper: `supp/part1.tex` l.607-611 (*Construction 3 on quasi-uniform designs*): "By Lemma `lem:quclose`(c),
`ε_U ≤ Cϵ` and `d_k(g) ≤ Cϵm(k)` for power envelope systems **and the logarithmic one**,
`ϵ = Cε^{β₀}log(e/ε) ≤ ¼`", used in the proof of `prop:quorders` (l.620-623) for the centred score of the smoothness
(`|s_β^{(K)} − 2log{K/(1+|ω|)}| ≤ C`, `|∇s_β^{(K)}| ≤ Cw₁`).

`constr3HypC_concrete` (Constr3Concrete) has the Rayleigh clause for symbols with power envelopes only. Here the same
test vectors (maximal `h`-separated sub-design, LPR coefficients of `χe^{-i⟨k,·⟩}`, whitened), at `K = ε/h`, are
shown to satisfy the Rayleigh clause for every **mixed** symbol `g₁ + g₂`, `|g₁| ≤ Σ_bB_bw_{γ_b}`,
`|g₂(ω) − g₂(k)| ≤ 2BW_k(ω)^{1/2}` (`W_k = logW k`, `W_k^{1/2} = 1 + |log{(1+|ω|)/(1+|k|)}|`):

  `|Rayleigh_k(g₁ + g₂) − (g₁ + g₂)(k)| ≤ e_k(g₁ + g₂) + C_pϵ Σ_bB_bw_{γ_b}(k) + C₂ϵ_L B`,

with `ϵ = (Aε^{2β})^{1/2}` (power part, `lem:quclose`(a),(b)), `ϵ_L = C₁ε^β(1 + log(1/ε))` (logarithmic part,
`lem_quclose_c_log_paper`) and closeness `ε_U = 2(1+√γ_G)ϵ`, for every fixed `ε ∈ (0,½]` small enough that
`Aε^{2β} ≤ 1/16`, `ϵ_L ≤ ¼`.

* **`constr3_mixed_concrete`**.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.Part1Lower

open Filter Topology MeasureTheory Matrix GaussianLean GaussianLean.R1 GaussianLean.Taper GaussianLean.L2CosSin
  GaussianLean.WeightedL2 GaussianLean.WaveCoords GaussianLean.ModelCoords GaussianLean.L2Compression MLEJets.TvClose
  MLEJets.QuClose MLEJets.QuCloseC
open scoped InnerProductSpace

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

set_option maxHeartbeats 4000000 in
/-- **Construction 3 at `K = ε/h` with the mixed Rayleigh clause** (see the module docstring). -/
theorem constr3_mixed_concrete {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N]
    (C : Bridge.P1CovData q N d) (hd : 1 ≤ d) {cf Cf β : ℝ} (hcf : 0 < cf)
    (hCf : 0 < Cf) (hβ : (d : ℝ) < 2 * β)
    (hflo : ∀ ω, cf * (1 + ‖ω‖) ^ (-(2 * β)) ≤ C.f0 ω) (hfup : ∀ ω, C.f0 ω ≤ Cf * (1 + ‖ω‖) ^ (-(2 * β)))
    (heven : ∀ ω, C.f0 (-ω) = C.f0 ω) (hWi : ∀ k : E, Integrable fun ω => logW k ω * C.f0 ω)
    {χ : E → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0)
    (h1 : ∀ x, |χ x| ≤ 1) (a0 : Fin d → ℝ) {L : ℝ} (hL : 0 < L) (hsupp : Function.support χ ⊆ cube a0 L)
    {K₂ : Set E} (hK₂ : tsupport χ ⊆ interior K₂) (m : ℕ)
    (hβm : 2 * β + d < 2 * (m : ℝ) + 2)
    {ι : Type} [Fintype ι] (γ : ι → ℝ) (hγ : ∀ b, 0 ≤ γ b) (hγd : ∀ b, 2 * γ b ≤ d)
    (hx : ∀ n, Function.Injective (C.x n)) (h : ℕ → ℝ) (hh : ∀ n, 0 < h n) (hh0 : Tendsto h atTop (𝓝 0))
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ K₂, ∃ i, dist (C.x n i) y ≤ h n) (ρ : ℕ → ℝ) :
    ∃ A C₁ Cp C₂ γG : ℝ, 0 ≤ A ∧ 0 ≤ C₁ ∧ 0 ≤ Cp ∧ 0 ≤ C₂ ∧ 0 ≤ γG ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → A * ε ^ (2 * β) ≤ 1 / 16 →
        C₁ * ε ^ β * (1 + Real.log (1 / ε)) ≤ 1 / 4 →
      ∃ (k : ℕ → ℕ) (e : ∀ n, Fin (k n) → Fin (C.K n)) (_ : ∀ n, Function.Injective (e n))
        (Wh' : (C.sub k e).Whitening),
      ∀ᶠ n in atTop, ∃ (M' : ℕ) (u : ↥(annIdx d (2 * Real.pi / L) (ρ n) (ε / h n)) → Fin (k n) → ℂ)
        (ut : ↥(annIdx d (2 * Real.pi / L) (ρ n) (ε / h n)) → (Fin (k n) ⊕ Fin M') → ℂ),
      (∀ i, star (u i) ⬝ᵥ u i = 1) ∧
      (∀ i l, star (ut i) ⬝ᵥ ut l = TaperGrid.gramT C.f0 χ (lat L i.1) (lat L l.1)) ∧
      (∀ c : ↥(annIdx d (2 * Real.pi / L) (ρ n) (ε / h n)) → ℂ,
        (star (∑ i, c i • ((Sum.elim (u i) 0 : Fin (k n) ⊕ Fin M' → ℂ) - ut i)) ⬝ᵥ
          (∑ i, c i • ((Sum.elim (u i) 0 : Fin (k n) ⊕ Fin M' → ℂ) - ut i))).re ≤
          (2 * (1 + Real.sqrt γG) * Real.sqrt (A * ε ^ (2 * β))) ^ 2 * ∑ i, ‖c i‖ ^ 2) ∧
      (∀ i (g₁ g₂ : E → ℝ) (Bw : ι → ℝ) (B : ℝ), Measurable g₁ → Measurable g₂ →
        (∀ ω, g₁ (-ω) = g₁ ω) → (∀ ω, g₂ (-ω) = g₂ ω) → (∀ b, 0 ≤ Bw b) →
        (∀ ω, |g₁ ω| ≤ ∑ b, Bw b * (1 + ‖ω‖) ^ (-γ b)) → 0 ≤ B →
        (∀ ω, |g₂ ω - g₂ (lat L i.1)| ≤ 2 * B * Real.sqrt (logW (lat L i.1) ω)) →
        |(star (u i) ⬝ᵥ ((l2Mat (csMeas volume) (csBasis C.f0 ((C.sub k e).x n) (Wh'.W n)⁻¹)
            (fun p => g₁ p.1 + g₂ p.1)).map (fun x : ℝ => (x : ℂ)) *ᵥ u i)).re -
          (g₁ (lat L i.1) + g₂ (lat L i.1))| ≤
        ekC C.f0 χ (fun ω => g₁ ω + g₂ ω) (lat L i.1) +
          (Cp * Real.sqrt (A * ε ^ (2 * β)) * ∑ b, Bw b * (1 + ‖lat L i.1‖) ^ (-γ b) +
            C₂ * (C₁ * ε ^ β * (1 + Real.log (1 / ε))) * B)) := by
  classical
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hβ0 : 0 < β := by linarith
  have hf : DensityRatio C.f0 (Cf / cf) (2 * β) :=
    densityRatio_of_power hcf hβ0.le C.f0_meas hflo hfup
  have hfi : Integrable C.f0 := C.f0_int
  set CW := lprCW d m
  have hne' : ∃ x, cplx χ x ≠ 0 := by
    obtain ⟨x, hx⟩ := hne; exact ⟨x, by simpa [cplx] using hx⟩
  obtain ⟨cq, hcq, Hq⟩ := qnorm_ge hf hχ.cplx hne'
  -- `lem:quclose`(a) for the weights `w_{γ_b}²` and `1`, and (b)
  have hMd : (d : ℝ) < 2 * β + d := by linarith
  have hKa : ∀ b, ∃ K : ℝ, 0 ≤ K ∧ _ := fun b =>
    QuCloseC.quclose_a_tv_power.{0} CW m hχ (γ := γ b) (b := β) (cf := cf) (Cf := Cf) (M := 2 * β + d) (hγ b)
      hβ (by linarith [hγd b]) hcf hCf.le (by linarith [hγd b]) hMd
  choose Ka hKa0 HA using hKa
  obtain ⟨Ka0, hKa00, HA0⟩ := QuCloseC.quclose_a_tv_power.{0} CW m hχ (γ := 0) (b := β) (cf := cf) (Cf := Cf)
    (M := 2 * β + d) le_rfl hβ (by linarith) hcf hCf.le (by linarith) hMd
  obtain ⟨Kb, hKb0, HB⟩ := QuClose.lem_quclose_b_tv.{0} CW m hχ hne a0 hL h1 hsupp (Cr := Cf / cf)
    (Mr := 2 * β) (b := β) (cf := cf) (Cf := Cf) (M := 2 * β + d) (by positivity) hβ (by linarith) hcf hCf.le
    le_rfl hMd
  set A : ℝ := (Ka0 + ∑ b, Ka b + Kb) * (1 + 1 / cq) with hA
  have hSa : 0 ≤ ∑ b, Ka b := Finset.sum_nonneg fun b _ => hKa0 b
  have hA0 : 0 ≤ A := by positivity
  have hAa : ∀ b, Ka b ≤ A := fun b => by
    have : Ka b ≤ ∑ b, Ka b := Finset.single_le_sum (f := Ka) (fun b _ => hKa0 b) (Finset.mem_univ b)
    have : 0 ≤ (Ka0 + ∑ b, Ka b + Kb) * (1 / cq) := by positivity
    simp only [hA]; nlinarith
  have hAb : Kb ≤ A := by
    have : 0 ≤ (Ka0 + ∑ b, Ka b + Kb) * (1 / cq) := by positivity
    simp only [hA]; nlinarith
  have hA0' : Ka0 ≤ A * cq := by
    have e : A * cq = (Ka0 + ∑ b, Ka b + Kb) * (cq + 1) := by simp only [hA]; field_simp
    rw [e]; nlinarith
  -- the power and logarithmic `d_k` constants
  obtain ⟨Cp, hCp, Hp⟩ := tv_close_a_power_paper hf hfi hχ hne (Finset.univ : Finset ι) γ (fun b _ => hγ b)
  obtain ⟨C₁, C₂, hC₁, hC₂, Hl⟩ := lem_quclose_c_log_paper.{0} CW m hχ hne hf hfi (β₀ := β) (cf := cf) (Cf := Cf)
    (M := 2 * β + 1 + d) hβ (by linarith) hcf hCf.le (by linarith) (by linarith) hflo hfup
  obtain ⟨γG, hγG, HG⟩ := TaperGrid.norm_sum_nrmz_qVec_le hf hfi hχ hne hL
  -- the sub-designs
  obtain ⟨δ, hδ, hball⟩ := exists_closedBall_subset_of_compact hχ.compact.isCompact hK₂
  have hsel : ∀ n, ∃ (k : ℕ) (e : Fin k → Fin (C.K n)) (uw : Fin k → E → ℝ), Function.Injective e ∧
      (((∀ y ∈ K₂, ∃ j, dist (C.x n j) y ≤ h n) ∧
        ∀ x ∈ tsupport χ, Metric.closedBall x (4 * markovConst d m * h n) ⊆ K₂) →
        IsLPRWeights (fun i => C.x n (e i)) uw (tsupport χ) (h n) CW (lprKappa d m * h n ^ d) m) := by
    intro n
    by_cases hP : ((∀ y ∈ K₂, ∃ j, dist (C.x n j) y ≤ h n) ∧
        ∀ x ∈ tsupport χ, Metric.closedBall x (4 * markovConst d m * h n) ⊆ K₂)
    · obtain ⟨k, e, uw, he, -, hW⟩ := exists_isLPRWeights_sub m (C.x n) (hh n) (tsupport χ) K₂
        (isClosed_tsupport χ).measurableSet hP.1 hP.2
      exact ⟨k, e, uw, he, fun _ => hW⟩
    · exact ⟨0, Fin.elim0, fun _ _ => 0, fun i => Fin.elim0 i, fun h' => absurd h' hP⟩
  choose k e uw he hW using hsel
  set Wh' := (C.sub k e).sqrtWhitening (C.sub_inj hx he)
  refine ⟨A, C₁, Cp, C₂, γG, hA0, hC₁, hCp, hC₂, hγG, fun ε hε0 hε2 hAε hϵl4 => ⟨k, e, he, Wh', ?_⟩⟩
  set ϵ : ℝ := Real.sqrt (A * ε ^ (2 * β)) with hϵ
  have hϵ0 : 0 ≤ ϵ := Real.sqrt_nonneg _
  have hϵ2 : ϵ ^ 2 = A * ε ^ (2 * β) := Real.sq_sqrt (by positivity)
  have hϵ4 : ϵ ≤ 1 / 4 := by
    rw [hϵ, show (1 / 4 : ℝ) = Real.sqrt (1 / 16) by
      rw [show (1 / 16 : ℝ) = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hAε
  have hP : ∀ᶠ n in atTop, ((∀ y ∈ K₂, ∃ j, dist (C.x n j) y ≤ h n) ∧
      ∀ x ∈ tsupport χ, Metric.closedBall x (4 * markovConst d m * h n) ⊆ K₂) := by
    have h4 : Tendsto (fun n => 4 * markovConst d m * h n) atTop (𝓝 0) := by
      simpa using hh0.const_mul (4 * markovConst d m)
    filter_upwards [hfill, h4.eventually (ge_mem_nhds hδ)] with n hn1 hn2
    exact ⟨hn1, fun x hx => (Metric.closedBall_subset_closedBall hn2).trans (hball x hx)⟩
  filter_upwards [hP, hh0.eventually (ge_mem_nhds hε0)] with n hPn hhε
  have hK₁ : ∀ x, x ∉ tsupport χ → χ x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport hx
  have hK₁c : IsCompact (tsupport χ) := hχ.compact.isCompact
  have hhn := hh n
  have hWn := hW n hPn
  set S := annIdx d (2 * Real.pi / L) (ρ n) (ε / h n)
  have hSp : ∀ i ∈ S, ‖lat L i‖ ≤ ε / h n := fun i hi =>
    ((mem_annIdx (by positivity) i).1 hi).2
  set x' := (C.sub k e).x n
  have hx' : x' = fun i => C.x n (e n i) := rfl
  -- closeness of the combinations and of each `p_k`
  have hb : ∀ c : (Fin d → ℤ) → ℂ, ∫⁻ ω, ENNReal.ofReal (C.f0 ω) *
      ‖lprM x' (uw n) (tvComb χ L S (tvCoef C.f0 χ L c)) ω - angFT (tvComb χ L S (tvCoef C.f0 χ L c)) ω‖ₑ ^ 2 ≤
      ENNReal.ofReal (ϵ ^ 2 * ∑ i ∈ S, ‖c i‖ ^ 2) := fun c => by
    have hB := HB (fun i => C.x n (e n i)) (uw n) (tsupport χ) (h n) (lprKappa d m * h n ^ d) hWn hK₁c hK₁ hhn
      hhε hε2 S hSp c hf hflo hfup
    refine le_trans (le_of_eq (lintegral_congr fun ω => ?_)) (hB.trans (ENNReal.ofReal_le_ofReal ?_))
    · exact congrArg (fun z => ENNReal.ofReal (C.f0 ω) * ‖z‖ₑ ^ 2)
        (lprM_sub_angFT_tvComb hWn hχ.smooth.continuous hχ.compact hK₁ L _ (tvCoef C.f0 χ L c) ω)
    · rw [hϵ2]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hAb (by positivity))
        (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have H0 : ∀ i : ↥S, ∫⁻ ω, ENNReal.ofReal (C.f0 ω) * ‖lprM x' (uw n) (modul (lat L i.1) (cplx χ)) ω -
      angFT (cplx χ) (ω - lat L i.1)‖ₑ ^ 2 ≤
      ENNReal.ofReal ((ϵ * (eLpNorm (fun ω => angFT (cplx χ) (ω - lat L i.1)) 2
        (wμ volume C.f0)).toReal) ^ 2) := fun i => by
    have hk := hSp i.1 i.2
    have H0 := HA0 (fun i => C.x n (e n i)) (uw n) (tsupport χ) (h n) (lprKappa d m * h n ^ d) hWn hK₁c hK₁ hhn
      hhε hε2 hk C.f0_meas hflo hfup
    simp only [mul_zero, neg_zero, Real.rpow_zero, one_mul] at H0
    refine H0.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [mul_pow, taper_qnorm_eq hf C.f0_int hχ, hϵ2]
    have hq := Hq (lat L i.1)
    have hfk : 0 ≤ C.f0 (lat L i.1) := (hf.pos _).le
    have hεb : 0 ≤ ε ^ (2 * β) := by positivity
    calc Ka0 * ε ^ (2 * β) * C.f0 (lat L i.1) ≤ A * cq * ε ^ (2 * β) * C.f0 (lat L i.1) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA0' hεb) hfk
      _ = A * ε ^ (2 * β) * (cq * C.f0 (lat L i.1)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hq (by positivity)
  have Hγ : ∀ i : ↥S, ∀ b ∈ (Finset.univ : Finset ι), ∫⁻ ω,
      ENNReal.ofReal ((1 + ‖ω‖) ^ (-(2 * γ b)) * C.f0 ω) *
      ‖lprM x' (uw n) (modul (lat L i.1) (cplx χ)) ω - angFT (cplx χ) (ω - lat L i.1)‖ₑ ^ 2 ≤
      ENNReal.ofReal (ϵ ^ 2 * (1 + ‖lat L i.1‖) ^ (-(2 * γ b)) * C.f0 (lat L i.1)) := fun i b _ => by
    have hk := hSp i.1 i.2
    have Hγ := HA b (fun i => C.x n (e n i)) (uw n) (tsupport χ) (h n) (lprKappa d m * h n ^ d) hWn hK₁c hK₁ hhn
      hhε hε2 hk C.f0_meas hflo hfup
    refine Hγ.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [hϵ2]
    have := (hf.pos (lat L i.1)).le
    have hX0 : 0 ≤ ε ^ (2 * β) * ((1 + ‖lat L i.1‖) ^ (-(2 * γ b)) * C.f0 (lat L i.1)) := by positivity
    calc Ka b * ε ^ (2 * β) * ((1 + ‖lat L i.1‖) ^ (-(2 * γ b)) * C.f0 (lat L i.1))
        = Ka b * (ε ^ (2 * β) * ((1 + ‖lat L i.1‖) ^ (-(2 * γ b)) * C.f0 (lat L i.1))) := by ring
      _ ≤ A * (ε ^ (2 * β) * ((1 + ‖lat L i.1‖) ^ (-(2 * γ b)) * C.f0 (lat L i.1))) :=
          mul_le_mul_of_nonneg_right (hAa b) hX0
      _ = _ := by ring
  obtain ⟨hp0, hpu, hpc⟩ := pVec_close_coords hWn hf C.f0_int hχ hne hK₁ L S hϵ0 hϵ4 hb hγG
    (fun c => HG S c)
  -- the whitened test vectors
  set W := Wh'.W n
  have hWu : IsUnit W.det := Wh'.unit n
  have hWW : W⁻¹ * specCov volume x' C.f0 * W⁻¹ᵀ = 1 := Wh'.inv_eq n
  have hf0 : ∀ ω, 0 ≤ C.f0 ω := fun ω => (C.f0_pos ω).le
  set acoef : ↥S → Fin (k n) → ℂ := fun i => pCoef C.f0 χ x' (uw n) (lat L i.1)
  set φ : Fin (k n) → Lp ℂ 2 (wμ volume C.f0) := fun i => ∑ t, ((W⁻¹ i t : ℝ) : ℂ) • waveVec C.f0 (x' t)
  have hφ : Orthonormal ℂ φ := orthonormal_whiten_wave C.f0_meas hf0 hfi heven x' W⁻¹ hWW
  set u : ↥S → Fin (k n) → ℂ := fun i => (Wᵀ.map (fun r : ℝ => (r : ℂ))) *ᵥ acoef i
  have hsyn : ∀ i, ∑ j, u i j • φ j = ∑ t, acoef i t • waveVec C.f0 (x' t) := fun i =>
    synth_whiten (fun t => waveVec C.f0 (x' t)) W hWu (acoef i)
  obtain ⟨M', ut, hgram, hclose⟩ :=
    exists_model_coords hφ (fun i : ↥S => ModelClose.nrmz ℂ (qVec C.f0 χ (lat L i.1)))
  refine ⟨M', u, ut, fun i => ?_, fun i l => ?_, fun c => ?_,
    fun i g₁ g₂ Bw B hg₁ hg₂ he₁ he₂ hBw hg₁B hB hg₂B => ?_⟩
  · -- unit vectors
    have h1 : ⟪∑ j, u i j • φ j, ∑ j, u i j • φ j⟫_ℂ = star (u i) ⬝ᵥ u i := by
      rw [hφ.inner_sum (u i) (u i) Finset.univ]; simp [dotProduct]
    have hu1 : ‖∑ t, acoef i t • waveVec C.f0 (x' t)‖ = 1 := hpu i
    rw [← h1, hsyn, inner_self_eq_norm_sq_to_K, hu1]
    simp
  · rw [hgram]; exact inner_nrmz_qVec hf hfi hχ _ _
  · rw [hclose u c]
    simp_rw [hsyn]
    exact hpc c
  · -- the mixed Rayleigh clause
    have hA : ∀ ω, |g₁ ω| ≤ ∑ b, Bw b := fun ω => (hg₁B ω).trans (Finset.sum_le_sum fun b _ => by
        have : (1 + ‖ω‖) ^ (-γ b) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg ω]) (by linarith [hγ b])
        nlinarith [hBw b])
    have hgi : Integrable fun ω => (g₁ ω + g₂ ω) * C.f0 ω := by
      refine ((hfi.const_mul (∑ b, Bw b + |g₂ (lat L i.1)|)).add ((hWi (lat L i.1)).const_mul (2 * B))).mono'
        ((hg₁.add hg₂).aestronglyMeasurable.mul C.f0_meas.aestronglyMeasurable)
        (Filter.Eventually.of_forall fun ω => ?_)
      have h2 := abs_le_of_logEnv hB (lat L i.1) hg₂B ω
      have hf0' := hf0 ω
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hf0']
      simp only [Pi.add_apply]
      have := abs_add_le (g₁ ω) (g₂ ω)
      nlinarith [hA ω]
    have hray := rayleigh_whiten C.f0_meas hf0 heven x' W hWu (hg₁.add hg₂)
      (fun ω => by simp only [Pi.add_apply, he₁, he₂]) hgi (acoef i)
    have hval : (star (u i) ⬝ᵥ ((l2Mat (csMeas volume) (csBasis C.f0 x' W⁻¹)
        (fun p => g₁ p.1 + g₂ p.1)).map (fun x : ℝ => (x : ℂ)) *ᵥ u i)).re =
        ∫ ω, (g₁ ω + g₂ ω) * C.f0 ω * ‖∑ t, acoef i t * Christoffel.wave (x' t) ω‖ ^ 2 := hray
    rw [hval]
    have hD₁ : dqTV C.f0 χ (lprM x' (uw n) (modul (lat L i.1) (cplx χ))) (lat L i.1) g₁ ≤
        Cp * ϵ * ∑ b, Bw b * (1 + ‖lat L i.1‖) ^ (-γ b) :=
      Hp (lat L i.1) Bw (fun b _ => hBw b) hϵ0 hϵ4 hg₁ (by simpa using hg₁B) _
        (memLp_p hfi χ x' (uw n) (lat L i.1)) (H0 i) (Hγ i)
    have hD₂ : dqTV C.f0 χ (lprM x' (uw n) (modul (lat L i.1) (cplx χ))) (lat L i.1) g₂ ≤
        C₂ * B * (C₁ * ε ^ β * (1 + Real.log (1 / ε))) :=
      Hl x' (uw n) (tsupport χ) (h n) (lprKappa d m * h n ^ d) hWn hK₁c hK₁ hhn hhε hε2
        hϵl4 (lat L i.1) (hSp i.1 i.2) hB hg₂ hg₂B
    have hmix := quad_pCoef_mixed hf hfi hχ hne x' (uw n) (lat L i.1) hg₁ hg₂ hA hB hg₂B (hWi _) hD₁ hD₂
      (hp0 i)
    refine hmix.trans (add_le_add le_rfl (add_le_add le_rfl (le_of_eq ?_)))
    ring

end MLEJets.Part1Lower
