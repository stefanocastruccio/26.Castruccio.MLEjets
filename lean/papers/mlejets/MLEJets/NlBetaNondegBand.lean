import MLEJets.NlBetaLowerAsymp
import MLEJets.NlBetaNondeg
import GaussianLean.Lattice.PowerShells

/-!
# `prop:nlbeta`(a): `∫_{ρ_n≤|ω|≤K'_n} s_v² ≥ c(c_v² + Σ_v²)K'^d` from `ass:nlbeta`(ii) and the band

Paper: `supp/part2.tex`, proof of `prop:nlbeta`(a): "`∫_{1≤|ω|≤K'} s_v² ≥ cB(v)` [from Assumption `ass:nlbeta`(ii)
at `K = K'`], the band `|ω| ≤ ρ` costing `o(B(v))`."

The functions of `ass:nlbeta`(ii) at frequency `K` are `φ_{K,τ} = 1`, `φ_{K,β} = s_β^{(K)} = s_β + 2 log K` and
`φ_{K,b} = s_b` (`phiK`); in direction `v`, `s_v = Σ_b y_bφ_{K,b}` with `y_τ = c_v = v_τ + 2v_β(L_n − log K)` and
`y_b = v_b` otherwise (`symb_eq_phiK`, the linear change `v'_τ = v_τ + 2v_β log M` of the paper).

* `symb_band_sq_le`: on `|ω| ≤ ρ`, `s_v² ≤ 2(1 + G²)(c_v² + Σ_v²)`, `G = 2 log K + K_l(1 + log(1+ρ))`, from `locDom`.
* **`hnd_of_nondeg`**: `AssNlBetaNondeg` for `phiK` on `{1 ≤ |ω| ≤ K}` with `∫φ_{K,b}² ≥ c_φK^d`, `ρ_n ≤ K'_n` and
  `ρ_n^d(1 + log K'_n + log(1+ρ_n))²/K'^d_n → 0` give the hypothesis `hnd` of `nlbeta_jet_lower`, with
  `c_{n,v} = v_τ + 2v_β(L_n − log K'_n)`.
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

namespace NlBetaFamily

variable {q r : ℕ} (P : NlBetaFamily q r d)

/-- The functions of `ass:nlbeta`(ii) at frequency `K`: `1`, `s_β^{(K)} = s_β + 2 log K`, and the other scores. -/
def phiK (K : ℝ) (b : Fin q) (ω : E) : ℝ :=
  if b = P.iτ then 1 else if b = P.iβ then P.Dℓ P.ϑ0 P.η0 ω (Pi.single P.iβ 1) + 2 * Real.log K
    else P.Dℓ P.ϑ0 P.η0 ω (Pi.single b 1)

/-- The coefficients of `s_v` in the `phiK` basis. -/
def yK (Ln K : ℝ) (vj : Fin q → ℝ) (b : Fin q) : ℝ :=
  if b = P.iτ then vj P.iτ + 2 * vj P.iβ * (Ln - Real.log K) else vj b

variable (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (Δ : ℕ → Fin (q + 1) → ℝ)
  (hΔ : ∀ n a, 0 < Δ n a) (σ0sq : ℝ) (hσ : 0 < σ0sq)

/-- `s_v = Σ_b y_bφ_{K,b}`. -/
lemma symb_eq_phiK (n : ℕ) (Kf : ℝ) (vj : Fin q → ℝ) (ω : E) :
    P.symb L n vj ω = ∑ b, P.yK (L n) Kf vj b * P.phiK Kf b ω := by
  rw [P.symb_eq_split, ← Finset.add_sum_erase _ _ (Finset.mem_univ P.iτ)]
  have hβ : P.iβ ∈ Finset.univ.erase P.iτ := Finset.mem_erase.2 ⟨P.τβ.symm, Finset.mem_univ _⟩
  have e1 : ∑ b ∈ Finset.univ.erase P.iτ, P.yK (L n) Kf vj b * P.phiK Kf b ω =
      ∑ b ∈ Finset.univ.erase P.iτ, (vj b * P.Dℓ P.ϑ0 P.η0 ω (Pi.single b 1) +
        if b = P.iβ then 2 * vj P.iβ * Real.log Kf else 0) := by
    refine Finset.sum_congr rfl fun b hb => ?_
    have hbτ : b ≠ P.iτ := (Finset.mem_erase.1 hb).1
    simp only [yK, phiK, ite_eq_right hbτ]
    by_cases h : b = P.iβ
    · subst h; simp only [ite_true]; ring
    · simp only [ite_eq_right h, add_zero]
  rw [e1, Finset.sum_add_distrib, Finset.sum_ite_eq' _ _ (fun _ => 2 * vj P.iβ * Real.log Kf), ite_eq_left hβ]
  simp only [yK, phiK, ite_true]
  ring

/-- **The band**: on `|ω| ≤ ρ` (`ρ ≥ 0`), `s_v² ≤ 2(1 + G²)(c_v² + Σ_v²)`, `G = 2|log K| + K_l(1 + log(1+ρ))`. -/
theorem symb_band_sq_le : ∃ Kl : ℝ, 0 ≤ Kl ∧ ∀ (n : ℕ) (Kf ρ : ℝ) (vj : Fin q → ℝ) (ω : E), ‖ω‖ ≤ ρ →
    P.symb L n vj ω ^ 2 ≤ 2 * (1 + (2 * |Real.log Kf| + Kl * (1 + Real.log (1 + ρ))) ^ 2) *
      (P.yK (L n) Kf vj P.iτ ^ 2 + (∑ b ∈ Finset.univ.erase P.iτ, |vj b|) ^ 2) := by
  obtain ⟨ε, hε, Kl, s', hs', hK⟩ := P.locDom P.ϑ0 P.η0
  have hK0 : 0 ≤ Kl := by
    have := (Real.exp_pos (P.ℓ P.ϑ0 P.η0 0)).le.trans (hK P.ϑ0 (mem_ball_self hε) 0).1
    have h1 : 0 < (1 + ‖(0 : E)‖) ^ (-s') := by positivity
    exact nonneg_of_mul_nonneg_left this h1
  refine ⟨Kl, hK0, fun n Kf ρ vj ω hω => ?_⟩
  set G := 2 * |Real.log Kf| + Kl * (1 + Real.log (1 + ρ))
  have hlogω : Real.log (1 + ‖ω‖) ≤ Real.log (1 + ρ) :=
    Real.log_le_log (by positivity) (by linarith)
  have hl0 : 0 ≤ Real.log (1 + ‖ω‖) := Real.log_nonneg (by linarith [norm_nonneg ω])
  have hφ : ∀ b ∈ Finset.univ.erase P.iτ, |P.phiK Kf b ω| ≤ G := fun b hb => by
    have hbτ : b ≠ P.iτ := (Finset.mem_erase.1 hb).1
    have hs := (hK P.ϑ0 (mem_ball_self hε) ω).2
    have hKl : Kl * (1 + Real.log (1 + ‖ω‖)) ≤ Kl * (1 + Real.log (1 + ρ)) :=
      mul_le_mul_of_nonneg_left (by linarith) hK0
    simp only [phiK, ite_eq_right hbτ]
    by_cases h : b = P.iβ
    · subst h; simp only [ite_true]
      have := hs P.iβ
      have h2 := abs_add_le (P.Dℓ P.ϑ0 P.η0 ω (Pi.single P.iβ 1)) (2 * Real.log Kf)
      rw [abs_mul, abs_two] at h2
      simp only [G]; linarith
    · simp only [ite_eq_right h]
      have := hs b
      have : 0 ≤ 2 * |Real.log Kf| := by positivity
      simp only [G]; linarith
  have hG0 : 0 ≤ G := by
    have : 0 ≤ Real.log (1 + ρ) := hl0.trans hlogω
    positivity
  set c := P.yK (L n) Kf vj P.iτ
  set Sv := ∑ b ∈ Finset.univ.erase P.iτ, |vj b|
  have hSv : 0 ≤ Sv := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hbound : |P.symb L n vj ω| ≤ |c| + G * Sv := by
    rw [P.symb_eq_phiK L n Kf vj ω, ← Finset.add_sum_erase _ _ (Finset.mem_univ P.iτ)]
    have hτ : P.phiK Kf P.iτ ω = 1 := by simp [phiK]
    rw [hτ, mul_one]
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun b hb => ?_
    have hbτ : b ≠ P.iτ := (Finset.mem_erase.1 hb).1
    rw [abs_mul]
    simp only [yK, ite_eq_right hbτ]
    calc |vj b| * |P.phiK Kf b ω| ≤ |vj b| * G := mul_le_mul_of_nonneg_left (hφ b hb) (abs_nonneg _)
      _ = G * |vj b| := by ring
  have hsq : P.symb L n vj ω ^ 2 ≤ (|c| + G * Sv) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hbound 2
  refine hsq.trans ?_
  have hc2 : |c| ^ 2 = c ^ 2 := sq_abs c
  nlinarith [sq_nonneg (|c| - G * Sv), sq_nonneg G, mul_nonneg (sq_nonneg G) (sq_nonneg Sv),
    sq_nonneg c, sq_nonneg Sv]

/-- **`hnd` of `nlbeta_jet_lower` from `ass:nlbeta`(ii) and the band** (see the module docstring). -/
theorem hnd_of_nondeg (hd : 1 ≤ d)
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
  obtain ⟨cN, K₀, hcN, hN⟩ := hND
  obtain ⟨Kl, hKl, hband⟩ := P.symb_band_sq_le L
  set Q : ℝ := (q : ℝ)
  have hQ : 1 ≤ Q := by
    have : 0 < q := Fin.pos P.iτ
    simp only [Q]; exact_mod_cast this
  set V := (volume : Measure E).real (ball (0 : E) 1)
  have hV : 0 ≤ V := measureReal_nonneg
  set CG := 2 * (1 + (2 + Kl) ^ 2) * V
  have hCG : 0 ≤ CG := by positivity
  set c₁ := cN * cφ / Q
  have hc₁ : 0 < c₁ := by positivity
  refine ⟨c₁ / 2, by positivity, ?_⟩
  have hsmall : ∀ᶠ n in atTop, CG * (ρ n ^ d * (1 + Real.log (Kp n) + Real.log (1 + ρ n)) ^ 2 / Kp n ^ d) ≤
      c₁ / 2 := by
    have := hρr.const_mul CG
    rw [mul_zero] at this
    exact this.eventually (ge_mem_nhds (by positivity))
  filter_upwards [hsmall, hρ1, hρK, hKpT.eventually_ge_atTop (max K₀ 1), hKpT.eventually (hφlow)]
    with n hsn hρ1n hρKn hKn hφn v hv
  have hK1 : 1 ≤ Kp n := (le_max_right _ _).trans hKn
  have hK0 : 0 < Kp n := by linarith
  set vj : Fin q → ℝ := fun b => v (Fin.castSucc b)
  set c := P.yK (L n) (Kp n) vj P.iτ
  set Sv := ∑ b ∈ Finset.univ.erase P.iτ, |vj b|
  set g : E → ℝ := fun ω => P.symb L n vj ω ^ 2
  have hgm : Measurable g := (P.symb_meas L n vj).pow_const 2
  set B := c ^ 2 + Sv ^ 2
  have hB : 0 ≤ B := by positivity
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
  have hball : ∀ ω ∈ (closedAnnulus 1 (ρ n) : Set E), g ω ≤ 2 * ((1 + (2 + Kl) ^ 2) * ℓ ^ 2) * B := by
    intro ω hω
    have := hband n (Kp n) (ρ n) vj ω hω.2
    refine this.trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hG zero_le_two) hB
  have hgint : ∀ R : ℝ, IntegrableOn g (closedAnnulus 1 R : Set E) := fun R => by
    refine Measure.integrableOn_of_bounded (M := 2 * (1 + (2 * |Real.log (Kp n)| + Kl * (1 + Real.log (1 + R))) ^ 2) * B)
      ((measure_mono (fun ω (hω : ω ∈ (closedAnnulus 1 R : Set E)) =>
        (mem_closedBall_zero_iff.2 hω.2 : ω ∈ closedBall (0 : E) R))).trans_lt measure_closedBall_lt_top).ne
      hgm.aestronglyMeasurable ?_
    refine (ae_restrict_iff' (closedAnnulus_measurableSet _ _)).2 (Eventually.of_forall fun ω hω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hband n (Kp n) R vj ω hω.2
  have hI1 : ∫ ω in (closedAnnulus 1 (ρ n) : Set E), g ω ≤ CG * (ρ n ^ d * ℓ ^ 2) * B := by
    have hvol : (volume : Measure E).real (closedAnnulus 1 (ρ n)) ≤ ρ n ^ d * V := by
      have h1 : (volume : Measure E).real (closedAnnulus 1 (ρ n)) ≤ (volume : Measure E).real (closedBall 0 (ρ n)) :=
        measureReal_mono (fun ω hω => mem_closedBall_zero_iff.2 hω.2) measure_closedBall_lt_top.ne
      refine h1.trans (le_of_eq ?_)
      rw [Measure.real, Measure.addHaar_closedBall _ _ (by linarith), finrank_euclideanSpace_fin,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
      rfl
    have hfin : volume (closedAnnulus 1 (ρ n) : Set E) < ⊤ :=
      (measure_mono (fun ω (hω : ω ∈ (closedAnnulus 1 (ρ n) : Set E)) =>
        (mem_closedBall_zero_iff.2 hω.2 : ω ∈ closedBall (0 : E) (ρ n)))).trans_lt measure_closedBall_lt_top
    calc ∫ ω in (closedAnnulus 1 (ρ n) : Set E), g ω
        ≤ ∫ ω in (closedAnnulus 1 (ρ n) : Set E), 2 * ((1 + (2 + Kl) ^ 2) * ℓ ^ 2) * B :=
          setIntegral_mono_on (hgint _) (integrableOn_const hfin.ne) (closedAnnulus_measurableSet _ _) hball
      _ = 2 * ((1 + (2 + Kl) ^ 2) * ℓ ^ 2) * B * (volume : Measure E).real (closedAnnulus 1 (ρ n)) := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ 2 * ((1 + (2 + Kl) ^ 2) * ℓ ^ 2) * B * (ρ n ^ d * V) :=
          mul_le_mul_of_nonneg_left hvol (by positivity)
      _ = _ := by simp only [CG]; ring
  -- the full annulus
  have hfull : c₁ * B * Kp n ^ d ≤ ∫ ω in (closedAnnulus 1 (Kp n) : Set E), g ω := by
    have h := hN (Kp n) ((le_max_left _ _).trans hKn) (P.yK (L n) (Kp n) vj)
    have hg : ∀ ω, g ω = (∑ i, P.yK (L n) (Kp n) vj i * P.phiK (Kp n) i ω) ^ 2 := fun ω => by
      simp only [g]; rw [P.symb_eq_phiK L n (Kp n) vj ω]
    simp_rw [← hg] at h
    refine le_trans ?_ h
    have hy : B / Q ≤ ∑ i, P.yK (L n) (Kp n) vj i ^ 2 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ P.iτ)]
      have hS : Sv ^ 2 ≤ Q * ∑ i ∈ Finset.univ.erase P.iτ, P.yK (L n) (Kp n) vj i ^ 2 := by
        have := sq_sum_le_card_mul_sum_sq (s := Finset.univ.erase P.iτ) (f := fun b => |vj b|)
        refine this.trans ?_
        have hcard : ((Finset.univ.erase P.iτ).card : ℝ) ≤ Q := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
          simp only [Q]; exact_mod_cast Nat.sub_le q 1
        refine mul_le_mul hcard (le_of_eq (Finset.sum_congr rfl fun b hb => ?_))
          (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by linarith)
        have hbτ : b ≠ P.iτ := (Finset.mem_erase.1 hb).1
        simp only [yK, ite_eq_right hbτ, sq_abs]
      have hc : c ^ 2 ≤ Q * P.yK (L n) (Kp n) vj P.iτ ^ 2 := le_mul_of_one_le_left (sq_nonneg _) hQ
      rw [div_le_iff₀ (by linarith)]
      simp only [B]
      nlinarith
    calc c₁ * B * Kp n ^ d = cN * (cφ * Kp n ^ d) * (B / Q) := by simp only [c₁]; field_simp
      _ ≤ cN * (cφ * Kp n ^ d) * ∑ i, P.yK (L n) (Kp n) vj i ^ 2 :=
          mul_le_mul_of_nonneg_left hy (by positivity)
      _ = cN * ∑ i, P.yK (L n) (Kp n) vj i ^ 2 * (cφ * Kp n ^ d) := by
          simp only [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
      _ ≤ cN * ∑ i, P.yK (L n) (Kp n) vj i ^ 2 * ∫ ω in (closedAnnulus 1 (Kp n) : Set E), P.phiK (Kp n) i ω ^ 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_left (hφn i) (sq_nonneg _)) hcN.le
  -- split off the band
  have hsplit := setIntegral_closedAnnulus_split_le (μ := (volume : Measure E)) (fun ω => sq_nonneg _)
    (hgint (Kp n)) hρ1n hρKn
  have hKd : 0 < Kp n ^ d := by positivity
  have hsn' : CG * (ρ n ^ d * ℓ ^ 2) ≤ c₁ / 2 * Kp n ^ d := by
    have := hsn
    rw [mul_div_assoc', div_le_iff₀ hKd] at this
    linarith
  have hI1' : ∫ ω in (closedAnnulus 1 (ρ n) : Set E), g ω ≤ c₁ / 2 * Kp n ^ d * B :=
    hI1.trans (mul_le_mul_of_nonneg_right hsn' hB)
  show c₁ / 2 * B * Kp n ^ d ≤ ∫ ω in (closedAnnulus (ρ n) (Kp n) : Set E), g ω
  nlinarith

end NlBetaFamily

end MLEJets.NlBeta
