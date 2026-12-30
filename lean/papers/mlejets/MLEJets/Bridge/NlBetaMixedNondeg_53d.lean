import MLEJets.NlBetaNondegBand
import MLEJets.Bridge.NlBetaMixedJet_53d

/-!
# `prop:nlbeta`(a): `∫_{ρ_n≤|ω|≤K'_n}s_v² ≥ c₀B(v)` from `ass:nlbeta`(ii) with per-coordinate weights

Paper: `supp/part2.tex`, proof of `prop:nlbeta`(a): "`∫_{1≤|ω|≤K'} s_v² ≥ cB(v)` [from `ass:nlbeta`(ii) at
`K = K'`], the band `|ω| ≤ ρ` costing `o(B(v))`", with `B(v) = (v'^2_τ + v_β²)K'^d + Σ_a v_a²b_a(K')²`.

`hnd_of_nondeg` (`NlBetaNondegBand`) needs `∫_{1≤|ω|≤K}φ_{K,b}² ≥ c_φK^d` for EVERY coordinate (false for a range
score, whose `∫s_a²` is `≍ log K` in `d = 4`). Here the coordinates in `S` have the weight `b_{γ_b}(K)²`:

* `wtK_53d`: the weight of coordinate `b` at `K` (`b_{γ_b}(K)²` on `S`, `K^d` otherwise).
* `symb_band_mixed_53d`: on `|ω| ≤ ρ`, `s_v² ≤ 4(1 + G²)(c_v² + Σ_L²) + 2|S|C_p²Σ_{b∈S}v_b²w_{γ_b}²`.
* **`hnd_of_nondeg_53d`**: `AssNlBetaNondeg` for `phiK` on `{1 ≤ |ω| ≤ K}` with `∫φ_{K,b}² ≥ c_φ wt_b(K)`, the
  band ratios `ρ_n^d(1 + log K'_n + log(1+ρ_n))²/K'^d_n → 0` and `b_{γ_b}(ρ_n)²/b_{γ_b}(K'_n)² → 0` give the
  hypothesis `hnd` of `nlbeta_jet_lower_53d`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBeta

open MeasureTheory Filter Topology Set Metric GaussianLean Module Matrix
open MLEJets.Bridge GaussianLean.Skeleton GaussianLean.R1

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The weight of coordinate `b` at frequency `K`: `b_{γ_b}(K)²` on the power coordinates `S`, `K^d` otherwise. -/
def wtK_53d (d : ℕ) {q : ℕ} (S : Finset (Fin q)) (γ : Fin q → ℝ) (K : ℝ) (b : Fin q) : ℝ :=
  if b ∈ S then powW_53d d (γ b) K else K ^ d

namespace NlBetaFamily

variable {q r : ℕ} (P : NlBetaFamily q r d)

variable (L : ℕ → ℝ)

/-- `Σ_{b∈T}v_bφ_{K,b} = Σ_{b∈T}v_bs_b + 2v_β log K` for `τ ∉ T ∋ β`. -/
lemma sum_phiK_eq_53d (T : Finset (Fin q)) (hτ : P.iτ ∉ T) (hβ : P.iβ ∈ T) (Kf : ℝ) (vj : Fin q → ℝ) (ω : E) :
    ∑ b ∈ T, vj b * P.phiK Kf b ω =
      ∑ b ∈ T, vj b * P.Dℓ P.ϑ0 P.η0 ω (Pi.single b 1) + 2 * vj P.iβ * Real.log Kf := by
  have e : ∀ b ∈ T, vj b * P.phiK Kf b ω =
      vj b * P.Dℓ P.ϑ0 P.η0 ω (Pi.single b 1) + (if b = P.iβ then 2 * vj P.iβ * Real.log Kf else 0) := by
    intro b hb
    have hbτ : b ≠ P.iτ := fun h => hτ (h ▸ hb)
    simp only [phiK, if_neg hbτ]
    by_cases h : b = P.iβ
    · subst h; simp only [if_true]; ring
    · simp only [if_neg h, add_zero]
  rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, Finset.sum_ite_eq' T P.iβ, if_pos hβ]

/-- **The band, mixed form**: on `|ω| ≤ ρ`,
`s_v² ≤ 4(1 + G²)(c_v² + Σ_L²) + 2|S|C_p²Σ_{b∈S}v_b²(1+|ω|)^{-2γ_b}`, `G = 2|log K| + K_l(1 + log(1+ρ))`. -/
theorem symb_band_mixed_53d (S : Finset (Fin q)) (hSτ : P.iτ ∉ S) (hSβ : P.iβ ∉ S) (γ : Fin q → ℝ)
    {Cp : ℝ} (hCp : 0 ≤ Cp)
    (hpow : ∀ b ∈ S, ∀ ω : E, |P.Dℓ P.ϑ0 P.η0 ω (Pi.single b 1)| ≤ Cp * (1 + ‖ω‖) ^ (-γ b)) :
    ∃ Kl : ℝ, 0 ≤ Kl ∧ ∀ (n : ℕ) (Kf ρ : ℝ) (vj : Fin q → ℝ) (ω : E), ‖ω‖ ≤ ρ →
    P.symb L n vj ω ^ 2 ≤ 4 * (1 + (2 * |Real.log Kf| + Kl * (1 + Real.log (1 + ρ))) ^ 2) *
      (P.yK (L n) Kf vj P.iτ ^ 2 + P.svL_53d S vj ^ 2) +
      2 * (S.card : ℝ) * Cp ^ 2 * ∑ b ∈ S, vj b ^ 2 * (1 + ‖ω‖) ^ (-(2 * γ b)) := by
  obtain ⟨ε, hε, Kl, s', hs', hK⟩ := P.locDom P.ϑ0 P.η0
  have hK0 : 0 ≤ Kl := by
    have := (Real.exp_pos (P.ℓ P.ϑ0 P.η0 0)).le.trans (hK P.ϑ0 (mem_ball_self hε) 0).1
    have h1 : 0 < (1 + ‖(0 : E)‖) ^ (-s') := by positivity
    exact nonneg_of_mul_nonneg_left this h1
  refine ⟨Kl, hK0, fun n Kf ρ vj ω hω => ?_⟩
  set G := 2 * |Real.log Kf| + Kl * (1 + Real.log (1 + ρ))
  set T := Finset.univ.erase P.iτ \ S
  have hβT : P.iβ ∈ T := Finset.mem_sdiff.2 ⟨Finset.mem_erase.2 ⟨P.τβ.symm, Finset.mem_univ _⟩, hSβ⟩
  have hτT : P.iτ ∉ T := fun h => (Finset.mem_erase.1 (Finset.mem_sdiff.1 h).1).1 rfl
  have hlogω : Real.log (1 + ‖ω‖) ≤ Real.log (1 + ρ) :=
    Real.log_le_log (by positivity) (by linarith)
  have hl0 : 0 ≤ Real.log (1 + ‖ω‖) := Real.log_nonneg (by linarith [norm_nonneg ω])
  have hG0 : 0 ≤ G := by
    have : 0 ≤ Real.log (1 + ρ) := hl0.trans hlogω
    positivity
  have hφ : ∀ b ∈ T, |P.phiK Kf b ω| ≤ G := fun b hb => by
    have hbτ : b ≠ P.iτ := fun h => hτT (h ▸ hb)
    have hs := (hK P.ϑ0 (mem_ball_self hε) ω).2
    have hKl : Kl * (1 + Real.log (1 + ‖ω‖)) ≤ Kl * (1 + Real.log (1 + ρ)) :=
      mul_le_mul_of_nonneg_left (by linarith) hK0
    simp only [phiK, if_neg hbτ]
    by_cases h : b = P.iβ
    · subst h; simp only [if_true]
      have := hs P.iβ
      have h2 := abs_add_le (P.Dℓ P.ϑ0 P.η0 ω (Pi.single P.iβ 1)) (2 * Real.log Kf)
      rw [abs_mul, abs_two] at h2
      simp only [G]; linarith
    · simp only [if_neg h]
      have := hs b
      have : 0 ≤ 2 * |Real.log Kf| := by positivity
      simp only [G]; linarith
  set c := P.yK (L n) Kf vj P.iτ
  set Sv := P.svL_53d S vj
  have hSv : 0 ≤ Sv := P.svL_nonneg_53d S vj
  set PE := ∑ b ∈ S, |vj b| * (Cp * (1 + ‖ω‖) ^ (-γ b))
  have hPE0 : 0 ≤ PE := Finset.sum_nonneg fun b _ => mul_nonneg (abs_nonneg _) (by positivity)
  -- `s_v = c_v + Σ_{b∈T}v_bφ_b + Σ_{b∈S}v_bs_b`
  have hsplit : P.symb L n vj ω = c + ∑ b ∈ T, vj b * P.phiK Kf b ω +
      ∑ b ∈ S, vj b * P.Dℓ P.ϑ0 P.η0 ω (Pi.single b 1) := by
    have h1 := P.symb_sub_pow_53d L S hSτ n vj ω
    have h2 := P.sum_phiK_eq_53d T hτT hβT Kf vj ω
    simp only [c, yK, ite_true]
    linarith
  have hb1 : |c + ∑ b ∈ T, vj b * P.phiK Kf b ω| ≤ |c| + G * Sv := by
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [show Sv = ∑ b ∈ T, |vj b| from rfl, Finset.mul_sum]
    refine Finset.sum_le_sum fun b hb => ?_
    rw [abs_mul]
    calc |vj b| * |P.phiK Kf b ω| ≤ |vj b| * G := mul_le_mul_of_nonneg_left (hφ b hb) (abs_nonneg _)
      _ = G * |vj b| := by ring
  have hb2 : |∑ b ∈ S, vj b * P.Dℓ P.ϑ0 P.η0 ω (Pi.single b 1)| ≤ PE := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b hb => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hpow b hb ω) (abs_nonneg _)
  have hPE2 : PE ^ 2 ≤ (S.card : ℝ) * (Cp ^ 2 * ∑ b ∈ S, vj b ^ 2 * (1 + ‖ω‖) ^ (-(2 * γ b))) := by
    have h := sq_sum_le_card_mul_sum_sq (s := S) (f := fun b => |vj b| * (Cp * (1 + ‖ω‖) ^ (-γ b)))
    refine h.trans (le_of_eq ?_)
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    have h1 : (0 : ℝ) ≤ 1 + ‖ω‖ := by positivity
    have : ((1 + ‖ω‖) ^ (-γ b)) ^ 2 = (1 + ‖ω‖) ^ (-(2 * γ b)) := by
      rw [← Real.rpow_natCast ((1 + ‖ω‖) ^ (-γ b)), ← Real.rpow_mul h1]
      congr 1; push_cast; ring
    rw [mul_pow, mul_pow, sq_abs, this]; ring
  have hab : |P.symb L n vj ω| ≤ (|c| + G * Sv) + PE := by
    rw [hsplit]
    exact (abs_add_le _ _).trans (add_le_add hb1 hb2)
  have hsq : P.symb L n vj ω ^ 2 ≤ ((|c| + G * Sv) + PE) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hab 2
  have hx0 : 0 ≤ |c| + G * Sv := by positivity
  have h3 : ((|c| + G * Sv) + PE) ^ 2 ≤ 2 * (|c| + G * Sv) ^ 2 + 2 * PE ^ 2 := by
    nlinarith [sq_nonneg (|c| + G * Sv - PE)]
  have h4 : (|c| + G * Sv) ^ 2 ≤ 2 * (1 + G ^ 2) * (c ^ 2 + Sv ^ 2) := by
    have hc2 : |c| ^ 2 = c ^ 2 := sq_abs c
    nlinarith [sq_nonneg (|c| - G * Sv), sq_nonneg G, mul_nonneg (sq_nonneg G) (sq_nonneg Sv),
      sq_nonneg c, sq_nonneg Sv]
  nlinarith

/-- **`hnd` of `nlbeta_jet_lower_53d` from `ass:nlbeta`(ii) and the band** (see the module docstring). -/
theorem hnd_of_nondeg_53d (hd : 1 ≤ d) (S : Finset (Fin q)) (hSτ : P.iτ ∉ S) (hSβ : P.iβ ∉ S)
    (γ : Fin q → ℝ) (hγ : ∀ b ∈ S, 0 ≤ γ b) {Cp : ℝ} (hCp : 0 ≤ Cp)
    (hpow : ∀ b ∈ S, ∀ ω : E, |P.Dℓ P.ϑ0 P.η0 ω (Pi.single b 1)| ≤ Cp * (1 + ‖ω‖) ^ (-γ b))
    (hND : AssNlBetaNondeg (fun Kf => (closedAnnulus 1 Kf : Set E)) P.phiK)
    {cφ : ℝ} (hcφ : 0 < cφ)
    (hφlow : ∀ᶠ Kf in atTop, ∀ b, cφ * wtK_53d d S γ Kf b ≤
      ∫ ω in (closedAnnulus 1 Kf : Set E), P.phiK Kf b ω ^ 2)
    (Kp ρ : ℕ → ℝ) (hKpT : Tendsto Kp atTop atTop) (hρ1 : ∀ᶠ n in atTop, 1 ≤ ρ n)
    (hρK : ∀ᶠ n in atTop, ρ n ≤ Kp n)
    (hρr : Tendsto (fun n => ρ n ^ d * (1 + Real.log (Kp n) + Real.log (1 + ρ n)) ^ 2 / Kp n ^ d) atTop (𝓝 0))
    (hρP : ∀ b ∈ S, Tendsto (fun n => powW_53d d (γ b) (ρ n) / powW_53d d (γ b) (Kp n)) atTop (𝓝 0)) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ᶠ n in atTop, ∀ v : Fin (q + 1) → ℝ, v (Fin.last q) = 0 →
      c₀ * jetB_53d d S γ (P.yK (L n) (Kp n) (fun b => v (Fin.castSucc b)) P.iτ)
          (P.svL_53d S (fun b => v (Fin.castSucc b))) (fun b => v (Fin.castSucc b)) (Kp n) ≤
        ∫ ω in (closedAnnulus (ρ n) (Kp n) : Set E), P.symb L n (fun b => v (Fin.castSucc b)) ω ^ 2 := by
  classical
  obtain ⟨cN, K₀, hcN, hN⟩ := hND
  obtain ⟨Kl, hKl, hband⟩ := P.symb_band_mixed_53d L S hSτ hSβ γ hCp hpow
  set Q : ℝ := (q : ℝ)
  have hQ : 1 ≤ Q := by
    have : 0 < q := Fin.pos P.iτ
    simp only [Q]; exact_mod_cast this
  set V := (volume : Measure E).real (ball (0 : E) 1)
  have hV : 0 ≤ V := measureReal_nonneg
  set CG := 4 * (1 + (2 + Kl) ^ 2) * V
  have hCG : 0 ≤ CG := by positivity
  set CQ : ℝ := 2 * (S.card : ℝ) * Cp ^ 2
  have hCQ : 0 ≤ CQ := by positivity
  set c₁ := cN * cφ / Q
  have hc₁ : 0 < c₁ := by positivity
  refine ⟨c₁ / 2, by positivity, ?_⟩
  set ratP : ℕ → ℝ := fun n => ∑ b ∈ S, powW_53d d (γ b) (ρ n) / powW_53d d (γ b) (Kp n)
  have hratP : Tendsto ratP atTop (𝓝 0) := by
    have := tendsto_finsetSum S fun b hb => hρP b hb
    simpa only [Finset.sum_const_zero] using this
  have hsmall : ∀ᶠ n in atTop, CG * (ρ n ^ d * (1 + Real.log (Kp n) + Real.log (1 + ρ n)) ^ 2 / Kp n ^ d) ≤
      c₁ / 4 := by
    have := hρr.const_mul CG
    rw [mul_zero] at this
    exact this.eventually (ge_mem_nhds (by positivity))
  have hsmallP : ∀ᶠ n in atTop, CQ * ratP n ≤ c₁ / 4 := by
    have := hratP.const_mul CQ
    rw [mul_zero] at this
    exact this.eventually (ge_mem_nhds (by positivity))
  filter_upwards [hsmall, hsmallP, hρ1, hρK, hKpT.eventually_ge_atTop (max K₀ 1), hKpT.eventually (hφlow)]
    with n hsn hsPn hρ1n hρKn hKn hφn v hv
  have hK1 : 1 ≤ Kp n := (le_max_right _ _).trans hKn
  have hK0 : 0 < Kp n := by linarith
  have hρ0 : 0 < ρ n := by linarith
  set vj : Fin q → ℝ := fun b => v (Fin.castSucc b)
  set c := P.yK (L n) (Kp n) vj P.iτ
  set Sv := P.svL_53d S vj
  have hSv : 0 ≤ Sv := P.svL_nonneg_53d S vj
  set g : E → ℝ := fun ω => P.symb L n vj ω ^ 2
  have hgm : Measurable g := (P.symb_meas L n vj).pow_const 2
  set BL := (c ^ 2 + Sv ^ 2) * Kp n ^ d
  have hKd : 0 < Kp n ^ d := by positivity
  have hBL : 0 ≤ BL := by positivity
  have hpW : ∀ b ∈ S, 0 < powW_53d d (γ b) (Kp n) := fun b hb => powW_pos_53d (hγ b hb) hK0 hd
  set PB := ∑ b ∈ S, vj b ^ 2 * powW_53d d (γ b) (Kp n)
  have hPB : 0 ≤ PB := Finset.sum_nonneg fun b hb => mul_nonneg (sq_nonneg _) (hpW b hb).le
  set B := jetB_53d d S γ c Sv vj (Kp n)
  have hBe : B = BL + PB := rfl
  -- the band integral
  have hlK : 0 ≤ Real.log (Kp n) := Real.log_nonneg hK1
  have hlρ : 0 ≤ Real.log (1 + ρ n) := Real.log_nonneg (by linarith)
  set ℓ := 1 + Real.log (Kp n) + Real.log (1 + ρ n)
  have hℓ1 : 1 ≤ ℓ := by simp only [ℓ]; linarith
  have hG : 1 + (2 * |Real.log (Kp n)| + Kl * (1 + Real.log (1 + ρ n))) ^ 2 ≤ (1 + (2 + Kl) ^ 2) * ℓ ^ 2 := by
    rw [abs_of_nonneg hlK]
    have h1 : 2 * Real.log (Kp n) + Kl * (1 + Real.log (1 + ρ n)) ≤ (2 + Kl) * ℓ := by
      simp only [ℓ]; nlinarith
    have h2 : 0 ≤ 2 * Real.log (Kp n) + Kl * (1 + Real.log (1 + ρ n)) := by positivity
    have h3 := pow_le_pow_left₀ h2 h1 2
    have h4 : 1 ≤ ℓ ^ 2 := by nlinarith
    rw [mul_pow] at h3
    nlinarith
  set w : Fin q → E → ℝ := fun b ω => (1 + ‖ω‖) ^ (-(2 * γ b))
  have hwi : ∀ b (R : ℝ), IntegrableOn (w b) (closedBall (0 : E) R) := fun b R =>
    integrableOn_wpow_53d _ (isCompact_closedBall 0 R)
  set Pw : E → ℝ := fun ω => ∑ b ∈ S, vj b ^ 2 * w b ω
  have hPwi : ∀ R : ℝ, IntegrableOn Pw (closedBall (0 : E) R) := fun R =>
    integrable_finsetSum _ fun b _ => (hwi b R).const_mul _
  have hball : ∀ ω ∈ (closedAnnulus 1 (ρ n) : Set E), g ω ≤ 4 * ((1 + (2 + Kl) ^ 2) * ℓ ^ 2) * (c ^ 2 + Sv ^ 2) +
      CQ * Pw ω := by
    intro ω hω
    have := hband n (Kp n) (ρ n) vj ω hω.2
    refine this.trans (add_le_add ?_ le_rfl)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hG (by norm_num)) (by positivity)
  have hPw0 : ∀ ω, 0 ≤ Pw ω := fun ω => Finset.sum_nonneg fun b _ => mul_nonneg (sq_nonneg _) (by positivity)
  have hgint : ∀ R : ℝ, IntegrableOn g (closedAnnulus 1 R : Set E) := fun R => by
    have hsub : (closedAnnulus 1 R : Set E) ⊆ closedBall 0 R := fun ω hω => mem_closedBall_zero_iff.2 hω.2
    have hfin : volume (closedBall (0 : E) R) < ⊤ := measure_closedBall_lt_top
    have hdom : IntegrableOn (fun ω => 4 * (1 + (2 * |Real.log (Kp n)| + Kl * (1 + Real.log (1 + R))) ^ 2) *
        (c ^ 2 + Sv ^ 2) + CQ * Pw ω) (closedBall (0 : E) R) :=
      (integrableOn_const hfin.ne).add ((hPwi R).const_mul _)
    refine (hdom.mono_set hsub).mono' hgm.aestronglyMeasurable ?_
    refine (ae_restrict_iff' (closedAnnulus_measurableSet _ _)).2 (Eventually.of_forall fun ω hω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hband n (Kp n) R vj ω hω.2
  have hI1 : ∫ ω in (closedAnnulus 1 (ρ n) : Set E), g ω ≤ CG * (ρ n ^ d * ℓ ^ 2) * (c ^ 2 + Sv ^ 2) +
      CQ * PB * ratP n := by
    have hsub : (closedAnnulus 1 (ρ n) : Set E) ⊆ closedBall 0 (ρ n) := fun ω hω => mem_closedBall_zero_iff.2 hω.2
    have hfin : volume (closedBall (0 : E) (ρ n)) < ⊤ := measure_closedBall_lt_top
    set G2 : E → ℝ := fun ω => 4 * ((1 + (2 + Kl) ^ 2) * ℓ ^ 2) * (c ^ 2 + Sv ^ 2) + CQ * Pw ω
    have hiG2 : IntegrableOn G2 (closedBall (0 : E) (ρ n)) :=
      (integrableOn_const hfin.ne).add ((hPwi (ρ n)).const_mul _)
    have hG20 : ∀ ω, 0 ≤ G2 ω := fun ω => by simp only [G2]; positivity [hPw0 ω]
    have hPwint : ∫ ω in closedBall (0 : E) (ρ n), Pw ω = ∑ b ∈ S, vj b ^ 2 * powW_53d d (γ b) (ρ n) := by
      simp only [Pw]
      rw [integral_finsetSum _ fun b _ => (hwi b (ρ n)).const_mul _]
      exact Finset.sum_congr rfl fun b _ => integral_const_mul _ _
    have hPrat : ∑ b ∈ S, vj b ^ 2 * powW_53d d (γ b) (ρ n) ≤ PB * ratP n := by
      simp only [PB, ratP]
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun b hb => ?_
      have hrat0 : ∀ b' ∈ S, 0 ≤ powW_53d d (γ b') (ρ n) / powW_53d d (γ b') (Kp n) := fun b' hb' =>
        div_nonneg (powW_nonneg_53d _ _) (hpW b' hb').le
      have hle := Finset.single_le_sum hrat0 hb
      have hy := (hpW b hb).ne'
      calc vj b ^ 2 * powW_53d d (γ b) (ρ n)
          = (powW_53d d (γ b) (ρ n) / powW_53d d (γ b) (Kp n)) * (vj b ^ 2 * powW_53d d (γ b) (Kp n)) := by
            field_simp
        _ ≤ (∑ b' ∈ S, powW_53d d (γ b') (ρ n) / powW_53d d (γ b') (Kp n)) *
              (vj b ^ 2 * powW_53d d (γ b) (Kp n)) :=
            mul_le_mul_of_nonneg_right hle (mul_nonneg (sq_nonneg _) (hpW b hb).le)
        _ = _ := by ring
    have hvol : (volume : Measure E).real (closedBall 0 (ρ n)) = ρ n ^ d * V := vol_closedBall_53d hρ0.le
    calc ∫ ω in (closedAnnulus 1 (ρ n) : Set E), g ω
        ≤ ∫ ω in (closedAnnulus 1 (ρ n) : Set E), G2 ω :=
          setIntegral_mono_on (hgint _) (hiG2.mono_set hsub) (closedAnnulus_measurableSet _ _) hball
      _ ≤ ∫ ω in closedBall (0 : E) (ρ n), G2 ω :=
          setIntegral_mono_set hiG2 (Eventually.of_forall hG20) (Eventually.of_forall hsub)
      _ = 4 * ((1 + (2 + Kl) ^ 2) * ℓ ^ 2) * (c ^ 2 + Sv ^ 2) * (ρ n ^ d * V) +
            CQ * ∑ b ∈ S, vj b ^ 2 * powW_53d d (γ b) (ρ n) := by
          simp only [G2]
          rw [integral_add (integrableOn_const hfin.ne) ((hPwi (ρ n)).const_mul _), setIntegral_const,
            smul_eq_mul, integral_const_mul, hPwint, hvol]
          ring
      _ ≤ CG * (ρ n ^ d * ℓ ^ 2) * (c ^ 2 + Sv ^ 2) + CQ * PB * ratP n := by
          have := mul_le_mul_of_nonneg_left hPrat hCQ
          have e : 4 * ((1 + (2 + Kl) ^ 2) * ℓ ^ 2) * (c ^ 2 + Sv ^ 2) * (ρ n ^ d * V) =
              CG * (ρ n ^ d * ℓ ^ 2) * (c ^ 2 + Sv ^ 2) := by simp only [CG]; ring
          rw [e]; linarith
  -- the full annulus
  have hfull : c₁ * B ≤ ∫ ω in (closedAnnulus 1 (Kp n) : Set E), g ω := by
    have h := hN (Kp n) ((le_max_left _ _).trans hKn) (P.yK (L n) (Kp n) vj)
    have hg : ∀ ω, g ω = (∑ i, P.yK (L n) (Kp n) vj i * P.phiK (Kp n) i ω) ^ 2 := fun ω => by
      simp only [g]; rw [P.symb_eq_phiK L n (Kp n) vj ω]
    simp_rw [← hg] at h
    refine le_trans ?_ h
    set wt : Fin q → ℝ := fun b => wtK_53d d S γ (Kp n) b
    have hwt : ∀ b, 0 ≤ wt b := fun b => by
      simp only [wt, wtK_53d]; split_ifs
      · exact powW_nonneg_53d _ _
      · positivity
    set T := Finset.univ.erase P.iτ \ S
    have hτS : ∀ b ∈ S, b ≠ P.iτ := fun b hb h => hSτ (h ▸ hb)
    -- `Σ_b y_b²wt_b ≥ B/Q`
    have hy : B / Q ≤ ∑ i, P.yK (L n) (Kp n) vj i ^ 2 * wt i := by
      have hsplit : ∑ i, P.yK (L n) (Kp n) vj i ^ 2 * wt i = c ^ 2 * Kp n ^ d +
          (∑ b ∈ T, vj b ^ 2 * Kp n ^ d + ∑ b ∈ S, vj b ^ 2 * powW_53d d (γ b) (Kp n)) := by
        have hsub : S ⊆ Finset.univ.erase P.iτ := fun b hb =>
          Finset.mem_erase.2 ⟨hτS b hb, Finset.mem_univ _⟩
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ P.iτ), ← Finset.sum_sdiff hsub]
        have hτw : wt P.iτ = Kp n ^ d := by simp only [wt, wtK_53d, if_neg hSτ]
        congr 1
        · rw [hτw]
        congr 1
        · refine Finset.sum_congr rfl fun b hb => ?_
          have hbτ : b ≠ P.iτ := (Finset.mem_erase.1 (Finset.mem_sdiff.1 hb).1).1
          have hbS : b ∉ S := (Finset.mem_sdiff.1 hb).2
          simp only [yK, if_neg hbτ, wt, wtK_53d, if_neg hbS]
        · refine Finset.sum_congr rfl fun b hb => ?_
          simp only [yK, if_neg (hτS b hb), wt, wtK_53d, if_pos hb]
      have hS : Sv ^ 2 ≤ Q * ∑ b ∈ T, vj b ^ 2 := by
        have := sq_sum_le_card_mul_sum_sq (s := T) (f := fun b => |vj b|)
        refine this.trans ?_
        have hcard : (T.card : ℝ) ≤ Q := by
          simp only [Q]; exact_mod_cast (Finset.card_le_univ T).trans (by simp)
        refine mul_le_mul hcard (le_of_eq (Finset.sum_congr rfl fun b _ => sq_abs _))
          (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by linarith)
      rw [hsplit, hBe, div_le_iff₀ (by linarith)]
      simp only [BL, PB]
      have hT : ∑ b ∈ T, vj b ^ 2 * Kp n ^ d = (∑ b ∈ T, vj b ^ 2) * Kp n ^ d := by rw [Finset.sum_mul]
      rw [hT]
      have h1 : Sv ^ 2 * Kp n ^ d ≤ Q * (∑ b ∈ T, vj b ^ 2) * Kp n ^ d :=
        mul_le_mul_of_nonneg_right (by linarith) hKd.le
      have h2 : c ^ 2 * Kp n ^ d ≤ Q * (c ^ 2 * Kp n ^ d) := le_mul_of_one_le_left (by positivity) hQ
      have h3 : PB ≤ Q * PB := le_mul_of_one_le_left hPB hQ
      nlinarith
    calc c₁ * B = cN * cφ * (B / Q) := by simp only [c₁]; field_simp
      _ ≤ cN * cφ * ∑ i, P.yK (L n) (Kp n) vj i ^ 2 * wt i :=
          mul_le_mul_of_nonneg_left hy (by positivity)
      _ = cN * ∑ i, P.yK (L n) (Kp n) vj i ^ 2 * (cφ * wt i) := by
          rw [mul_assoc, Finset.mul_sum]
          congr 1
          exact Finset.sum_congr rfl fun i _ => by ring
      _ ≤ cN * ∑ i, P.yK (L n) (Kp n) vj i ^ 2 * ∫ ω in (closedAnnulus 1 (Kp n) : Set E), P.phiK (Kp n) i ω ^ 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_left (hφn i) (sq_nonneg _)) hcN.le
  -- split off the band
  have hsplit := setIntegral_closedAnnulus_split_le (μ := (volume : Measure E)) (fun ω => sq_nonneg _)
    (hgint (Kp n)) hρ1n hρKn
  have hsn' : CG * (ρ n ^ d * ℓ ^ 2) ≤ c₁ / 4 * Kp n ^ d := by
    have := hsn
    rw [mul_div_assoc', div_le_iff₀ hKd] at this
    linarith
  have hI1' : ∫ ω in (closedAnnulus 1 (ρ n) : Set E), g ω ≤ c₁ / 2 * B := by
    have e1 : CG * (ρ n ^ d * ℓ ^ 2) * (c ^ 2 + Sv ^ 2) ≤ c₁ / 4 * BL := by
      have := mul_le_mul_of_nonneg_right hsn' (by positivity : (0 : ℝ) ≤ c ^ 2 + Sv ^ 2)
      calc _ ≤ c₁ / 4 * Kp n ^ d * (c ^ 2 + Sv ^ 2) := this
        _ = c₁ / 4 * BL := by simp only [BL]; ring
    have e2 : CQ * PB * ratP n ≤ c₁ / 4 * PB := by
      have := mul_le_mul_of_nonneg_right hsPn hPB
      calc CQ * PB * ratP n = CQ * ratP n * PB := by ring
        _ ≤ _ := this
    rw [hBe]; linarith [hI1, e1, e2, mul_nonneg hc₁.le hBL, mul_nonneg hc₁.le hPB]
  show c₁ / 2 * B ≤ ∫ ω in (closedAnnulus (ρ n) (Kp n) : Set E), g ω
  linarith [hsplit, hfull, hI1']

end NlBetaFamily

end MLEJets.NlBeta
