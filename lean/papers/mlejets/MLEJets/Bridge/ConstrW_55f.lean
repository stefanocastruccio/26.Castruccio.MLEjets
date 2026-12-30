import MLEJets.Bridge.QuCloseLog_55f
import MLEJets.Bridge.Constr4Noise_51m

/-!
# the noisy test vectors with the mixed Rayleigh clause from abstract local-polynomial weights

Paper: `supp/part2.tex` (`prop:nlregular`: "These are the only properties of the construction used").
Constructions 2 and 4 enter the lower bounds only through a (sub-)design carrying weights with (W1)-(W4)
(`IsLPRWeights`), so both are one statement here.

* `LprAt_55f m K₁ h CW κ x`: some sub-design of `x` with DISTINCT locations carries weights
  `IsLPRWeights _ _ K₁ h CW κ m`;
* **`constrW_mixed_55f`**: `constr2_mixed_concrete_K2r`, `constr4_mixed_concrete` from `LprAt_55f` at every large `n`,
  noise bound `ε_N² = Cκ_n(1+K')^{2β}`, under the paper's degree condition `2β < 2m + 2 + d`.
Generated from `Constr4Mixed_51m`.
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

/-- A sub-design of `x` with distinct locations carrying local-polynomial weights (W1)-(W4) of degree `m` on `K₁` at
bandwidth `h`, noise constant `κ`. -/
def LprAt_55f (m : ℕ) (K₁ : Set E) (h CW κ : ℝ) {N : ℕ} (x : Fin N → E) : Prop :=
  ∃ (k : ℕ) (e : Fin k → Fin N) (u : Fin k → E → ℝ), Function.Injective e ∧
    Function.Injective (fun i => x (e i)) ∧ IsLPRWeights (fun i => x (e i)) u K₁ h CW κ m

set_option maxHeartbeats 2000000 in
/-- **The test vectors with noise and the mixed Rayleigh clause from abstract weights** (`LprAt_55f` for all large `n`),
on any annulus radius `K'_n ≤ h_n^{-(1-a)}`, `ε_N² = Cκ_n(1+K')^{2β}`. -/
theorem constrW_mixed_55f {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N]
    (C : Bridge.P1CovData q N d) (hd : 1 ≤ d) {cf Cf β : ℝ} (hcf : 0 < cf)
    (hCf : 0 < Cf) (hβ : (d : ℝ) < 2 * β)
    (hflo : ∀ ω, cf * (1 + ‖ω‖) ^ (-(2 * β)) ≤ C.f0 ω) (hfup : ∀ ω, C.f0 ω ≤ Cf * (1 + ‖ω‖) ^ (-(2 * β)))
    (heven : ∀ ω, C.f0 (-ω) = C.f0 ω) (hWi : ∀ k : E, Integrable fun ω => logW k ω * C.f0 ω)
    {χ : E → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0)
    (h1 : ∀ x, |χ x| ≤ 1) (a0 : Fin d → ℝ) {L : ℝ} (hL : 0 < L) (hsupp : Function.support χ ⊆ cube a0 L)
    {K₁ : Set E} (hχK : tsupport χ ⊆ K₁) (m : ℕ) (hmd : d ≤ m)
    (hβm : 2 * β < 2 * (m : ℝ) + 2 + d)
    {ι : Type} [Fintype ι] (γ : ι → ℝ) (hγ : ∀ b, 0 ≤ γ b) (hγd : ∀ b, 2 * γ b ≤ d)
    (h : ℕ → ℝ) (hh : ∀ n, 0 < h n) (hh0 : Tendsto h atTop (𝓝 0))
    {CW : ℝ} (κ : ℕ → ℝ) (hκ0 : ∀ n, 0 ≤ κ n) (hreg : ∀ᶠ n in atTop, LprAt_55f m K₁ (h n) CW (κ n) (C.x n))
    (ρ : ℕ → ℝ) (Kp : ℕ → ℝ)
    (hKp : ∀ᶠ n in atTop, Kp n ≤ h n ^ (-(1 - closeExp d m))) (hKp0 : ∀ᶠ n in atTop, 0 ≤ Kp n) :
    ∃ (k : ℕ → ℕ) (e : ∀ n, Fin (k n) → Fin (C.K n)) (_ : ∀ n, Function.Injective (e n))
      (Wh' : (C.sub k e).Whitening) (ε' εU ϵL : ℕ → ℝ) (CN : ℝ),
      Tendsto ε' atTop (𝓝 0) ∧ (∀ n, 0 ≤ εU n) ∧ Tendsto εU atTop (𝓝 0) ∧ (∀ n, 0 ≤ ϵL n) ∧
      Tendsto ϵL atTop (𝓝 0) ∧ Tendsto (fun n => ϵL n * Real.log (1 / h n)) atTop (𝓝 0) ∧ 0 ≤ CN ∧
      ∀ᶠ n in atTop, ∃ (M' : ℕ) (u : ↥(annIdx d (2 * Real.pi / L) (ρ n) (Kp n)) → Fin (k n) → ℂ)
        (ut : ↥(annIdx d (2 * Real.pi / L) (ρ n) (Kp n)) → (Fin (k n) ⊕ Fin M') → ℂ),
      (∀ i, star (u i) ⬝ᵥ u i = 1) ∧
      (∀ i l, star (ut i) ⬝ᵥ ut l = TaperGrid.gramT C.f0 χ (lat L i.1) (lat L l.1)) ∧
      (∀ c : ↥(annIdx d (2 * Real.pi / L) (ρ n) (Kp n)) → ℂ,
        (star (∑ i, c i • ((Sum.elim (u i) 0 : Fin (k n) ⊕ Fin M' → ℂ) - ut i)) ⬝ᵥ
          (∑ i, c i • ((Sum.elim (u i) 0 : Fin (k n) ⊕ Fin M' → ℂ) - ut i))).re ≤ εU n ^ 2 * ∑ i, ‖c i‖ ^ 2) ∧
      (∀ i (g₁ g₂ : E → ℝ) (Bw : ι → ℝ) (B : ℝ), Measurable g₁ → Measurable g₂ →
        (∀ ω, g₁ (-ω) = g₁ ω) → (∀ ω, g₂ (-ω) = g₂ ω) → (∀ b, 0 ≤ Bw b) →
        (∀ ω, |g₁ ω| ≤ ∑ b, Bw b * (1 + ‖ω‖) ^ (-γ b)) → 0 ≤ B →
        (∀ ω, |g₂ ω - g₂ (lat L i.1)| ≤ 2 * B * Real.sqrt (logW (lat L i.1) ω)) →
        |(star (u i) ⬝ᵥ ((l2Mat (csMeas volume) (csBasis C.f0 ((C.sub k e).x n) (Wh'.W n)⁻¹)
            (fun p => g₁ p.1 + g₂ p.1)).map (fun x : ℝ => (x : ℂ)) *ᵥ u i)).re -
          (g₁ (lat L i.1) + g₂ (lat L i.1))| ≤
        ekC C.f0 χ (fun ω => g₁ ω + g₂ ω) (lat L i.1) +
          (ε' n * ∑ b, Bw b * (1 + ‖lat L i.1‖) ^ (-γ b) + ϵL n * B)) ∧
      ∀ c : ↥(annIdx d (2 * Real.pi / L) (ρ n) (Kp n)) → ℂ,
        (star (∑ i, c i • (((Wh'.W n)⁻¹ᵀ.map (fun x : ℝ => (x : ℂ))) *ᵥ u i)) ⬝ᵥ
          (∑ i, c i • (((Wh'.W n)⁻¹ᵀ.map (fun x : ℝ => (x : ℂ))) *ᵥ u i))).re ≤
          Real.sqrt (CN * κ n * (1 + Kp n) ^ (2 * β)) ^ 2 * ∑ i, ‖c i‖ ^ 2 := by
  classical
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hβ0 : 0 < β := by linarith
  have hf : DensityRatio C.f0 (Cf / cf) (2 * β) :=
    densityRatio_of_power hcf hβ0.le C.f0_meas hflo hfup
  have hfi : Integrable C.f0 := C.f0_int
  obtain ⟨C', hC', HC⟩ := gd_lem_close.{0} hχ hne h1 a0 hL hsupp (CW := CW) (m := m) hcf hCf hd hβ hβm
  have hne' : ∃ x, cplx χ x ≠ 0 := by
    obtain ⟨x, hx⟩ := hne; exact ⟨x, by simpa [cplx] using hx⟩
  obtain ⟨cq, hcq, Hq⟩ := qnorm_ge hf hχ.cplx hne'
  -- the power and logarithmic `d_k` constants
  obtain ⟨Cp, hCp, Hp⟩ := tv_close_a_power_paper hf hfi hχ hne (Finset.univ : Finset ι) γ (fun b _ => hγ b)
  obtain ⟨ϵf, hϵf0, hϵfT, hϵfl, Hl⟩ := tv_close_log_rate_55f CW m hχ hne h1 a0 hL hsupp hf hfi (β := β) (cf := cf)
    (Cf := Cf) hd hmd hβ hβm hcf hCf hflo hfup
  obtain ⟨γG, hγG, HG⟩ := TaperGrid.norm_sum_nrmz_qVec_le hf hfi hχ hne hL
  set Cε := C' * (1 + 1 / cq) with hCε
  set a := closeExp d m with ha
  have hpos : (0 : ℝ) < (m : ℝ) + 1 + d := by positivity
  have ha0 : 0 < a := by simp only [a, closeExp]; positivity
  have ha1 : a < 1 := by
    have hmd' : (d : ℝ) ≤ m := by exact_mod_cast hmd
    simp only [a, closeExp]; rw [div_lt_one hpos]; linarith
  set K : ℕ → ℝ := fun n => h n ^ (-(1 - a)) with hK
  set lam : ℕ → ℝ := fun n => Real.log (1 / h n) with hlam
  set ε : ℕ → ℝ := fun n => Real.sqrt (closeEpsSq d Cε β (h n) (K n) (lam n) m) with hε
  have hhW : Tendsto h atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.2 ⟨hh0, Eventually.of_forall hh⟩
  obtain ⟨hev1, hlim⟩ := close_eps_tendsto (C := Cε) hd hmd hβ0
  have hKe : ∀ n, K n = h n ^ (-1 + a) := fun n => by simp only [K]; congr 1; ring
  have hlimε : Tendsto ε atTop (𝓝 0) := by
    have := (hlim.comp hhW).sqrt
    rw [Real.sqrt_zero] at this
    refine this.congr fun n => ?_
    simp only [Function.comp, ε, hKe, lam, a]
  set ϵL : ℕ → ℝ := fun n => ϵf (h n) with hϵL
  have hϵL0 : ∀ n, 0 ≤ ϵL n := fun n => hϵf0 _
  have hϵLT : Tendsto ϵL atTop (𝓝 0) := hϵfT.comp hhW
  have hϵLh : Tendsto (fun n => ϵL n * Real.log (1 / h n)) atTop (𝓝 0) := hϵfl.comp hhW
  -- the sub-designs with their weights
  have hsel : ∀ n, ∃ (k : ℕ) (e : Fin k → Fin (C.K n)) (uw : Fin k → E → ℝ), Function.Injective e ∧
      Function.Injective (fun i => C.x n (e i)) ∧ (LprAt_55f m K₁ (h n) CW (κ n) (C.x n) →
        IsLPRWeights (fun i => C.x n (e i)) uw K₁ (h n) CW (κ n) m) := by
    intro n
    by_cases hP : LprAt_55f m K₁ (h n) CW (κ n) (C.x n)
    · obtain ⟨k, e, uw, he, hxe, hW⟩ := hP
      exact ⟨k, e, uw, he, hxe, fun _ => hW⟩
    · exact ⟨0, Fin.elim0, fun _ _ => 0, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun h' => absurd h' hP⟩
  choose k e uw he hxe hW using hsel
  have hε0 : ∀ n, 0 ≤ ε n := fun n => Real.sqrt_nonneg _
  set CNq : ℝ := 1 ^ 2 * L ^ d / (9 / 16 * cq) with hCNq
  have hCNq0 : 0 ≤ CNq := by positivity
  have hCN : 0 ≤ CNq / cf := div_nonneg hCNq0 hcf.le
  set Wh' := (C.sub k e).sqrtWhitening (fun n => hxe n)
  refine ⟨k, e, he, Wh', fun n => Cp * ε n, fun n => 2 * (1 + Real.sqrt γG) * ε n, ϵL,
    CNq / cf, ?_, fun n => mul_nonneg (by positivity) (hε0 n), ?_, hϵL0, hϵLT, hϵLh, hCN, ?_⟩
  · simpa using hlimε.const_mul Cp
  · simpa using hlimε.const_mul (2 * (1 + Real.sqrt γG))
  have hh1 : ∀ᶠ n in atTop, h n ≤ 1 := hh0.eventually (ge_mem_nhds one_pos)
  filter_upwards [hreg, hhW.eventually hev1, hlimε.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)),
    hKp, hKp0, hhW.eventually Hl, hh1] with n hPn hn hε4 hKpn hKp0n Hln hh1n
  obtain ⟨hK1, hlam2, hlamKh⟩ := hn
  rw [← hKe n] at hK1 hlamKh
  have hK₁ : ∀ x, x ∉ K₁ → χ x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport fun h' => hx (hχK h')
  have hWn := hW n hPn
  obtain ⟨Ha, -, Hb⟩ := HC (fun i => C.x n (e n i)) (uw n) K₁ (h n) (κ n)
    hWn hK₁ hK1 hlam2 hlamKh C.f0_meas hflo hfup
  -- comparison of the two `ε²`
  have hhn := hh n
  have hKn : 0 < K n := by simp only [K]; exact Real.rpow_pos_of_pos hhn _
  set X := (h n * K n) ^ (2 * m + 2) * lam n ^ (2 * (m : ℝ) + 2 + d) * K n ^ (2 * (d : ℝ)) +
    lam n ^ (-(2 * β)) with hX
  have hlam0 : 0 < lam n := by linarith
  have hX0 : 0 ≤ X := by positivity
  have hE1 : closeEpsSq d C' β (h n) (K n) (lam n) m = C' * X := rfl
  have hE2 : ε n ^ 2 = Cε * X := by
    simp only [ε]
    rw [Real.sq_sqrt (by unfold closeEpsSq; positivity)]
    rfl
  have hC'ε : C' * X ≤ ε n ^ 2 := by
    rw [hE2]
    refine mul_le_mul_of_nonneg_right ?_ hX0
    have : 0 ≤ C' * (1 / cq) := by positivity
    simp only [Cε]; nlinarith
  have hSp : ∀ i ∈ annIdx d (2 * Real.pi / L) (ρ n) (Kp n), ‖lat L i‖ ≤ Kp n := fun i hi =>
    ((mem_annIdx (by positivity) i).1 hi).2
  have hS : ∀ i ∈ annIdx d (2 * Real.pi / L) (ρ n) (Kp n), ‖lat L i‖ ≤ K n := fun i hi =>
    (hSp i hi).trans (by rw [hKe n]; convert hKpn using 2; ring)
  have hKp1 : 0 < 1 + Kp n := by linarith
  set S := annIdx d (2 * Real.pi / L) (ρ n) (Kp n)
  set x' := (C.sub k e).x n
  have hx' : x' = fun i => C.x n (e n i) := rfl
  -- closeness of the combinations and of each `p_k`
  have hb : ∀ c : (Fin d → ℤ) → ℂ, ∫⁻ ω, ENNReal.ofReal (C.f0 ω) *
      ‖lprM x' (uw n) (tvComb χ L S (tvCoef C.f0 χ L c)) ω - angFT (tvComb χ L S (tvCoef C.f0 χ L c)) ω‖ₑ ^ 2 ≤
      ENNReal.ofReal (ε n ^ 2 * ∑ i ∈ S, ‖c i‖ ^ 2) := fun c => by
    refine (Hb _ hS c).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [hE1]
    exact mul_le_mul_of_nonneg_right hC'ε (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have H0 : ∀ i : ↥S, ∫⁻ ω, ENNReal.ofReal (C.f0 ω) * ‖lprM x' (uw n) (modul (lat L i.1) (cplx χ)) ω -
      angFT (cplx χ) (ω - lat L i.1)‖ₑ ^ 2 ≤
      ENNReal.ofReal ((ε n * (eLpNorm (fun ω => angFT (cplx χ) (ω - lat L i.1)) 2
        (wμ volume C.f0)).toReal) ^ 2) := fun i => by
    have hk := hS i.1 i.2
    have H0 := Ha 0 le_rfl (by rw [mul_zero]; positivity) (lat L i.1) hk
    simp only [mul_zero, neg_zero, Real.rpow_zero, one_mul, angFT_modul] at H0
    refine H0.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [mul_pow, taper_qnorm_eq hf C.f0_int hχ, hE1]
    have hq := Hq (lat L i.1)
    have hfk : 0 ≤ C.f0 (lat L i.1) := (hf.pos _).le
    have hq0 : 0 ≤ qnorm C.f0 (angFT (cplx χ)) (lat L i.1) := le_trans (by positivity) hq
    rw [hE2]
    have h2 : C' * X * C.f0 (lat L i.1) ≤ Cε * X * (cq * C.f0 (lat L i.1)) := by
      have e : Cε * X * (cq * C.f0 (lat L i.1)) = C' * X * C.f0 (lat L i.1) * (cq + 1) := by
        simp only [Cε]; field_simp
      rw [e]
      have : 0 ≤ C' * X * C.f0 (lat L i.1) := by positivity
      nlinarith
    refine h2.trans (mul_le_mul_of_nonneg_left hq ?_)
    simp only [Cε]; positivity
  have Hγ : ∀ i : ↥S, ∀ b ∈ (Finset.univ : Finset ι), ∫⁻ ω, ENNReal.ofReal ((1 + ‖ω‖) ^ (-(2 * γ b)) * C.f0 ω) *
      ‖lprM x' (uw n) (modul (lat L i.1) (cplx χ)) ω - angFT (cplx χ) (ω - lat L i.1)‖ₑ ^ 2 ≤
      ENNReal.ofReal (ε n ^ 2 * (1 + ‖lat L i.1‖) ^ (-(2 * γ b)) * C.f0 (lat L i.1)) := fun i b _ => by
    have hk := hS i.1 i.2
    have Hγ := Ha (γ b) (hγ b) (hγd b) (lat L i.1) hk
    simp only [angFT_modul] at Hγ
    refine Hγ.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [hE1, mul_assoc (ε n ^ 2)]
    exact mul_le_mul_of_nonneg_right hC'ε (by have := (hf.pos (lat L i.1)).le; positivity)
  obtain ⟨hp0, hpu, hpc⟩ := pVec_close_coords hWn hf C.f0_int hχ hne hK₁ L S (hε0 n) hε4 hb hγG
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
  refine ⟨M', u, ut, fun i => ?_, fun i l => ?_, fun c => ?_, fun i g₁ g₂ Bw B hg₁ hg₂ he₁ he₂ hBw hg₁B hB hg₂B => ?_,
    fun c => ?_⟩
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
    have hgi : Integrable fun ω => (g₁ ω + g₂ ω) * C.f0 ω := by
      have hA : ∀ ω, |g₁ ω| ≤ ∑ b, Bw b := fun ω => (hg₁B ω).trans (Finset.sum_le_sum fun b _ => by
        have : (1 + ‖ω‖) ^ (-γ b) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg ω]) (by linarith [hγ b])
        nlinarith [hBw b])
      have hk := lat L i.1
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
    -- the two `dqTV` bounds
    have hA : ∀ ω, |g₁ ω| ≤ ∑ b, Bw b := fun ω => (hg₁B ω).trans (Finset.sum_le_sum fun b _ => by
        have : (1 + ‖ω‖) ^ (-γ b) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg ω]) (by linarith [hγ b])
        nlinarith [hBw b])
    have hD₁ : dqTV C.f0 χ (lprM x' (uw n) (modul (lat L i.1) (cplx χ))) (lat L i.1) g₁ ≤
        Cp * ε n * ∑ b, Bw b * (1 + ‖lat L i.1‖) ^ (-γ b) :=
      Hp (lat L i.1) Bw (fun b _ => hBw b) (hε0 n) hε4 hg₁ (by simpa using hg₁B) _
        (memLp_p hfi χ x' (uw n) (lat L i.1)) (H0 i) (Hγ i)
    have hD₂ : dqTV C.f0 χ (lprM x' (uw n) (modul (lat L i.1) (cplx χ))) (lat L i.1) g₂ ≤
        ϵL n * B :=
      Hln x' (uw n) K₁ (κ n) hWn hK₁ (lat L i.1) ((hSp i.1 i.2).trans hKpn) hB hg₂ hg₂B
    have hmix := quad_pCoef_mixed hf hfi hχ hne x' (uw n) (lat L i.1) hg₁ hg₂ hA hB hg₂B (hWi _) hD₁ hD₂
      (hp0 i)
    exact hmix
  · -- the noise coordinates `W⁻ᵀu_k = a_k` (`lem:tv-noise`)
    have hu : ∀ i, ((W⁻¹)ᵀ.map (fun x : ℝ => (x : ℂ))) *ᵥ u i = acoef i := fun i =>
      whiten_noise_coords W hWu (acoef i)
    simp_rw [hu]
    rw [re_star_dot_self]
    have hP₀ : 0 < 9 / 16 * cq * (cf * (1 + Kp n) ^ (-(2 * β))) := by positivity
    have hlow : ∀ i : ↥S, 9 / 16 * cq * (cf * (1 + Kp n) ^ (-(2 * β))) ≤ ‖pVec C.f0 χ x' (uw n) (lat L i.1)‖ ^ 2 :=
      fun i => by
        have h1 : 9 / 16 * qnorm C.f0 (angFT (cplx χ)) (lat L i.1) ≤ ‖pVec C.f0 χ x' (uw n) (lat L i.1)‖ ^ 2 :=
          pVec_norm_sq_ge hWn hf C.f0_int hχ hK₁ L S (hε0 n) hε4 hb i.1 i.2
        have h2 := Hq (lat L i.1)
        have h3 : cf * (1 + Kp n) ^ (-(2 * β)) ≤ C.f0 (lat L i.1) := by
          refine le_trans ?_ (hflo _)
          refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by linarith)) hcf.le
          linarith [hSp i.1 i.2]
        nlinarith
    have hN := pCoef_noise hWn a0 hL hχ.smooth.continuous hχ.compact h1 hsupp hK₁ C.f0 S hP₀ hlow c
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun t _ => ?_)) (hN.trans
      (mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun i _ => sq_nonneg _)))
    · simp only [Finset.sum_apply, acoef]
      rfl
    have hκn := hκ0 n
    have hX' : 0 ≤ CNq / cf * κ n * (1 + Kp n) ^ (2 * β) := by positivity
    rw [Real.sq_sqrt hX', Real.rpow_neg hKp1.le, div_le_iff₀ (by rw [← Real.rpow_neg hKp1.le]; exact hP₀)]
    have h2 : (1 + Kp n) ^ (2 * β) * ((1 + Kp n) ^ (2 * β))⁻¹ = 1 :=
      mul_inv_cancel₀ (Real.rpow_pos_of_pos hKp1 _).ne'
    have e : CNq / cf * κ n * (1 + Kp n) ^ (2 * β) *
        (9 / 16 * cq * (cf * ((1 + Kp n) ^ (2 * β))⁻¹)) =
        κ n * 1 ^ 2 * L ^ d * ((1 + Kp n) ^ (2 * β) * ((1 + Kp n) ^ (2 * β))⁻¹) := by
      simp only [CNq]; field_simp
    rw [e, h2, mul_one]

end MLEJets.Part1Lower
