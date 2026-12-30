import MLEJets.Constr3Lower
import MLEJets.Constr2Noise
import MLEJets.QuCloseCPaper
import MLEJets.QuCloseTV

/-!
# Construction 3 on the concrete model (`K = ε/h`, `lem:quclose`)

Paper: `supp/part1.tex`, *Construction 3 on quasi-uniform designs*; `supp/tool_test.tex`, `lem:quclose`(a),(b),(c).

`constr3HypC_concrete`: for `f₀` with two-sided power bounds `c(1+|ω|)^{-2β} ≤ f₀ ≤ C(1+|ω|)^{-2β}`, `2β > d`, even,
a taper `χ ≢ 0` with `|χ| ≤ 1`, supported in a cube, `supp χ ⊆ K₂°`, an LPR degree `m ≥ d` with
`2β + d < 2m + 2`, score symbols `s_b` with power envelopes `|s_b| ≤ C_ew_{γ_b}`, `0 ≤ 2γ_b ≤ d`, and scales
`h_n → 0` at which `K₂` is filled by the design, there is `A ≥ 0` such that for every `ε ∈ (0, 1/2]` with
`Aε^{2β} ≤ 1/16`, sub-designs `T'_n` (maximal `h_n`-separated subsets, LPR weights) carry `Constr3HypC` at
`K_n = ε/h_n` with constant closeness `ε_U = 2(1+√γ_G)ϵ` and `ε' = C_q(C_e/C₀)ϵ`, `ϵ = (Aε^{2β})^{1/2}`
(the paper's `ϵ = Cε^{β₀}`; no logarithm is needed for power envelopes).

The closeness inputs are `lem:quclose`(a) for the power weights `w_{γ_b}²` and `w_0 = 1`
(`quclose_a_tv_power`, with `‖q_k‖² ≥ c_qf₀(k)`, `qnorm_ge`) and `lem:quclose`(b) (`lem_quclose_b_tv`, with the
linearity `lprM_sub_angFT_tvComb`); the rest of the construction is `constr2HypCN_of_lpr` (the noise clause, with an
explicit `ε_N`, is dropped).

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.Part1Lower

open Filter Topology MeasureTheory Matrix GaussianLean GaussianLean.R1 GaussianLean.Taper
  GaussianLean.WeightedL2 MLEJets.TvClose
open scoped InnerProductSpace

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

set_option maxHeartbeats 1000000 in
/-- **`Constr3HypC` on the concrete model** (Construction 3 at `K = ε/h`, `lem:quclose`). -/
theorem constr3HypC_concrete (C : Bridge.P1CovData q N d) (hd : 1 ≤ d) {cf Cf β : ℝ} (hcf : 0 < cf)
    (hCf : 0 < Cf) (hβ : (d : ℝ) < 2 * β)
    (hflo : ∀ ω, cf * (1 + ‖ω‖) ^ (-(2 * β)) ≤ C.f0 ω) (hfup : ∀ ω, C.f0 ω ≤ Cf * (1 + ‖ω‖) ^ (-(2 * β)))
    (heven : ∀ ω, C.f0 (-ω) = C.f0 ω) {χ : E → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0)
    (h1 : ∀ x, |χ x| ≤ 1) (a0 : Fin d → ℝ) {L : ℝ} (hL : 0 < L) (hsupp : Function.support χ ⊆ cube a0 L)
    {K₂ : Set E} (hK₂ : tsupport χ ⊆ interior K₂) (m : ℕ)
    (hβm : 2 * β + d < 2 * (m : ℝ) + 2)
    (s : Fin q → E → ℝ) (γ : Fin q → ℝ) (hγ : ∀ b, 0 ≤ γ b) (hγd : ∀ b, 2 * γ b ≤ d) {Ce : ℝ} (hCe : 0 ≤ Ce)
    (hsenv : ∀ b ω, |s b ω| ≤ Ce * wP (γ b) ω) (hsm : ∀ b, Measurable (s b))
    (hseven : ∀ b ω, s b (-ω) = s b ω) {C₀ : ℝ} (hC₀ : 0 < C₀)
    (hx : ∀ n, Function.Injective (C.x n)) (h : ℕ → ℝ) (hh : ∀ n, 0 < h n) (hh0 : Tendsto h atTop (𝓝 0))
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ K₂, ∃ i, dist (C.x n i) y ≤ h n)
    (DrE : ℕ → (Fin q → ℝ) → N → E → ((Fin q → ℝ) →L[ℝ] ℝ)) (ρ : ℕ → ℝ)
    (hdri : ∀ n η a, Integrable fun ω => DrE n 0 η ω (Pi.single a 1) * C.f0 ω)
    (hDs : ∀ n b ω, DrE n 0 C.η0 ω (Pi.single b 1) = s b ω) :
    ∃ A Cq γG : ℝ, 0 ≤ A ∧ 0 ≤ Cq ∧ 0 ≤ γG ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → A * ε ^ (2 * β) ≤ 1 / 16 →
      ∃ (k : ℕ → ℕ) (e : ∀ n, Fin (k n) → Fin (C.K n)) (_ : ∀ n, Function.Injective (e n))
        (Wh' : (C.sub k e).Whitening),
        Constr3HypC C k e Wh' DrE s γ C₀ χ L (fun n => ε / h n) ρ
          (fun _ => Cq * (Ce / C₀) * Real.sqrt (A * ε ^ (2 * β)))
          (fun _ => 2 * (1 + Real.sqrt γG) * Real.sqrt (A * ε ^ (2 * β))) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hβ0 : 0 < β := by linarith
  have hf : DensityRatio C.f0 (Cf / cf) (2 * β) :=
    densityRatio_of_power hcf hβ0.le C.f0_meas hflo hfup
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
  -- the sub-designs
  obtain ⟨δ, hδ, hball⟩ := exists_closedBall_subset_of_compact hχ.compact.isCompact hK₂
  have hsel : ∀ n, ∃ (k : ℕ) (e : Fin k → Fin (C.K n)) (u : Fin k → E → ℝ), Function.Injective e ∧
      (((∀ y ∈ K₂, ∃ j, dist (C.x n j) y ≤ h n) ∧
        ∀ x ∈ tsupport χ, Metric.closedBall x (4 * markovConst d m * h n) ⊆ K₂) →
        IsLPRWeights (fun i => C.x n (e i)) u (tsupport χ) (h n) CW (lprKappa d m * h n ^ d) m) := by
    intro n
    by_cases hP : ((∀ y ∈ K₂, ∃ j, dist (C.x n j) y ≤ h n) ∧
        ∀ x ∈ tsupport χ, Metric.closedBall x (4 * markovConst d m * h n) ⊆ K₂)
    · obtain ⟨k, e, u, he, -, hW⟩ := exists_isLPRWeights_sub m (C.x n) (hh n) (tsupport χ) K₂
        (isClosed_tsupport χ).measurableSet hP.1 hP.2
      exact ⟨k, e, u, he, fun _ => hW⟩
    · exact ⟨0, Fin.elim0, fun _ _ => 0, fun i => Fin.elim0 i, fun h' => absurd h' hP⟩
  choose k e u he hW using hsel
  obtain ⟨Cq, γG, CNq, hCq, hγG, hCNq, H⟩ :=
    constr2HypCN_of_lpr C hf heven hχ hne hL a0 hsupp h1 s γ hγ hCe hsenv hsm hseven hC₀
  refine ⟨A, Cq, γG, hA0, hCq, hγG, fun ε hε0 hε2 hAε => ?_⟩
  set ϵ : ℝ := Real.sqrt (A * ε ^ (2 * β)) with hϵ
  have hϵ0 : 0 ≤ ϵ := Real.sqrt_nonneg _
  have hϵ2 : ϵ ^ 2 = A * ε ^ (2 * β) := Real.sq_sqrt (by positivity)
  have hϵ4 : ϵ ≤ 1 / 4 := by
    rw [hϵ, show (1 / 4 : ℝ) = Real.sqrt (1 / 16) by
      rw [show (1 / 16 : ℝ) = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hAε
  set Kp : ℕ → ℝ := fun n => ε / h n with hKpdef
  set CN : ℝ := lprKappa d m * CNq / cf
  have hCN : 0 ≤ CN := div_nonneg (mul_nonneg (lprKappa_nonneg d m) hCNq) hcf.le
  have hC3 := H k e ((C.sub k e).sqrtWhitening (C.sub_inj hx he)) DrE Kp ρ (fun _ => ϵ)
    (fun n => Real.sqrt (CN * h n ^ d * (1 + Kp n) ^ (2 * β))) hdri hDs ?_
  · refine ⟨k, e, he, (C.sub k e).sqrtWhitening (C.sub_inj hx he), ?_⟩
    filter_upwards [hC3] with n ⟨M', uu, ut, h1', h2', h3', h4', _⟩
    exact ⟨M', uu, ut, h1', h2', h3', h4'⟩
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
  have hKp0 : 0 ≤ Kp n := by simp only [Kp]; positivity
  have hSp : ∀ i ∈ annIdx d (2 * Real.pi / L) (ρ n) (Kp n), ‖lat L i‖ ≤ ε / h n := fun i hi =>
    ((mem_annIdx (by positivity) i).1 hi).2
  have hKp1 : 0 < 1 + Kp n := by linarith
  have hWn := hW n hPn
  refine ⟨hϵ0, hϵ4, u n, tsupport χ, h n, CW, _, m, hWn, hK₁, fun c => ?_, fun i => ⟨?_, fun b => ?_⟩,
    cf * (1 + Kp n) ^ (-(2 * β)), by positivity, fun i hi => ?_, ?_⟩
  · have hB := HB (fun i => C.x n (e n i)) (u n) (tsupport χ) (h n) (lprKappa d m * h n ^ d) hWn hK₁c hK₁ hhn
      hhε hε2 (annIdx d (2 * Real.pi / L) (ρ n) (Kp n)) hSp c hf hflo hfup
    refine le_trans (le_of_eq (lintegral_congr fun ω => ?_)) (hB.trans (ENNReal.ofReal_le_ofReal ?_))
    · exact congrArg (fun z => ENNReal.ofReal (C.f0 ω) * ‖z‖ₑ ^ 2)
        (lprM_sub_angFT_tvComb hWn hχ.smooth.continuous hχ.compact hK₁ L _ (tvCoef C.f0 χ L c) ω)
    · rw [hϵ2]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hAb (by positivity))
        (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  · have hk := hSp i.1 i.2
    have H0 := HA0 (fun i => C.x n (e n i)) (u n) (tsupport χ) (h n) (lprKappa d m * h n ^ d) hWn hK₁c hK₁ hhn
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
  · have hk := hSp i.1 i.2
    have Hγ := HA b (fun i => C.x n (e n i)) (u n) (tsupport χ) (h n) (lprKappa d m * h n ^ d) hWn hK₁c hK₁ hhn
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
  · refine le_trans ?_ (hflo _)
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by linarith)) hcf.le
    linarith [hSp i hi]
  · have hX : 0 ≤ CN * h n ^ d * (1 + Kp n) ^ (2 * β) := by positivity
    rw [Real.sq_sqrt hX, Real.rpow_neg hKp1.le]
    have h2 : (1 + Kp n) ^ (2 * β) * ((1 + Kp n) ^ (2 * β))⁻¹ = 1 :=
      mul_inv_cancel₀ (Real.rpow_pos_of_pos hKp1 _).ne'
    have e : CN * h n ^ d * (1 + Kp n) ^ (2 * β) * (cf * ((1 + Kp n) ^ (2 * β))⁻¹) =
        lprKappa d m * h n ^ d * CNq * ((1 + Kp n) ^ (2 * β) * ((1 + Kp n) ^ (2 * β))⁻¹) := by
      simp only [CN]; field_simp
    rw [e, h2, mul_one]

end MLEJets.Part1Lower
