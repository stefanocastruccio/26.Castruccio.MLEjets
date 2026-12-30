import MLEJets.Bridge.CounterTrace_56f
import MLEJets.Bridge.LocalTruth_53x

/-!
# the noisy Whittle information with a local noise level (`eq:Jrho`), and its lower bound

Paper: `supp/part2.tex`, *Designs with a density*, display `eq:Jrho`, and the step *Lower bound* of the proof of
`prop:densitycounter`.

* **`locFrac_56f`** `φ_ϱ = f/{f+σ²/((2π)^d nϱ)}`; **`whittleRho_56f`** `Ĩ^ρ_n = (2(2π)^d)⁻¹∫_D∫ s_a s_b φ_{ρ(x)}² dω dx`.
* **`whittleRho_ge_56f`**: for a coordinate of order `0`, `Ĩ^ρ_{n,ττ} ≥ cN_n^d` for large `n`, `ρ ≡ 1` on `D = (0,1)^d`, with
  `c = whittleLow_56f` explicit in `d, σ², β` and the constants of `ass:nlnondeg`.

No `sorry`, no new axiom.
-/

noncomputable section
set_option autoImplicit false

namespace MLEJets.Bridge.P1ScoreLocal'

open MeasureTheory Filter Topology Matrix Set Metric GaussianLean GaussianLean.Skeleton GaussianLean.Skeleton.LK
  GaussianLean.R1 MLEJets.NlMass MLEJets.Part1Lower MLEJets.DensCounterR56f

variable {q r d : ℕ} (P : P1ScoreLocal' q (P2Vec r) d) (σ0sq : ℝ)

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- `φ_ϱ(ω) = f/{f+σ_ε²/((2π)^d nϱ)}`, the signal fraction with `nϱ` observations per unit volume. -/
def locFrac_56f (n : ℕ) (ϱ : ℝ) (ω : E) : ℝ :=
  Real.exp (P.ℓ P.θ0 P.η0 ω) / (Real.exp (P.ℓ P.θ0 P.η0 ω) + σ0sq / ((2 * Real.pi) ^ d * n * ϱ))

/-- **`eq:Jrho`**: the noisy Whittle information with the local noise level of the density `ρ` on `D`,
`(Ĩ^ρ_n)_{ab} = (2(2π)^d)⁻¹∫_D∫ s_a s_b φ_{ρ(x)}² dω dx`. -/
def whittleRho_56f (D : Set E) (ρ : E → ℝ) (n : ℕ) : Matrix (Fin q) (Fin q) ℝ :=
  Matrix.of fun a b => 1 / (2 * (2 * Real.pi) ^ d) * ∫ x in D, ∫ ω : E,
    P.Dℓ P.θ0 P.η0 ω (Pi.single a 1) * P.Dℓ P.θ0 P.η0 ω (Pi.single b 1) * P.locFrac_56f σ0sq n (ρ x) ω ^ 2

/-- The explicit constant of the lower bound of `Ĩ^ρ_{n,ττ}`. -/
def _root_.MLEJets.DensCounterR56f.whittleLow_56f (d : ℕ) (σ2 s c0 cb : ℝ) : ℝ :=
  cb / (8 * (2 * Real.pi) ^ d) *
    (volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1) * ((c0 * (2 * Real.pi) ^ d / σ2) ^ s⁻¹ / 2) ^ d)

lemma locFrac_nonneg_56f (hσ : 0 < σ0sq) (n : ℕ) {ϱ : ℝ} (hϱ : 0 ≤ ϱ) (ω : E) : 0 ≤ P.locFrac_56f σ0sq n ϱ ω := by
  unfold locFrac_56f; positivity

lemma locFrac_le_one_56f (hσ : 0 < σ0sq) (n : ℕ) {ϱ : ℝ} (hϱ : 0 ≤ ϱ) (ω : E) : P.locFrac_56f σ0sq n ϱ ω ≤ 1 := by
  unfold locFrac_56f
  have h : 0 ≤ σ0sq / ((2 * Real.pi) ^ d * n * ϱ) := by positivity
  rw [div_le_one (by have := Real.exp_pos (P.ℓ P.θ0 P.η0 ω); linarith)]; linarith

lemma measurable_locFrac_56f (n : ℕ) (ϱ : ℝ) : Measurable (P.locFrac_56f σ0sq n ϱ) := by
  have h : Measurable fun ω => Real.exp (P.ℓ P.θ0 P.η0 ω) :=
    Real.measurable_exp.comp (P.meas P.θ0 P.θ0_mem P.η0 P.η0_mem)
  exact h.div (h.add_const _)

lemma score_sq_le_local_56f (J : Fin q) (ω : E) : P.Dℓ P.θ0 P.η0 ω (Pi.single J 1) ^ 2 ≤ P.Cℓ ^ 2 := by
  have h := P.b1 P.θ0 P.θ0_mem P.η0 P.η0_mem J ω
  have h1 : |P.Dℓ P.θ0 P.η0 ω (Pi.single J 1)| ≤ P.Cℓ :=
    h.trans (mul_le_of_le_one_right P.Cℓ_nonneg (wN_le_one (P.γ_nonneg J) _))
  rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2

lemma integrable_f0_56f (hd : 1 ≤ d) : Integrable fun ω : E => Real.exp (P.ℓ P.θ0 P.η0 ω) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  obtain ⟨Dr⟩ := P.exists_ext_53x
  have h := (Dr.extend 1 one_pos).integrable_exp (Dr.extend 1 one_pos).θ0 (Dr.extend 1 one_pos).η0
  exact h.congr (Eventually.of_forall fun ω => by simp only [P.ext_ell0_53x Dr one_pos])

/-- `s_J²φ_ϱ²` is integrable for `n ≥ 1`, `ϱ > 0`. -/
lemma integrable_whittle_56f (hσ : 0 < σ0sq) (hd : 1 ≤ d) {n : ℕ} (hn : 1 ≤ n) {ϱ : ℝ} (hϱ : 0 < ϱ) (a b : Fin q) :
    Integrable fun ω : E => P.Dℓ P.θ0 P.η0 ω (Pi.single a 1) * P.Dℓ P.θ0 P.η0 ω (Pi.single b 1) *
      P.locFrac_56f σ0sq n ϱ ω ^ 2 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set τ := σ0sq / ((2 * Real.pi) ^ d * n * ϱ) with hτ
  have hτ0 : 0 < τ := by positivity
  refine (((P.integrable_f0_56f hd).const_mul (P.Cℓ ^ 2 / τ))).mono'
    (((P.measD P.θ0 P.θ0_mem P.η0 P.η0_mem a).mul (P.measD P.θ0 P.θ0_mem P.η0 P.η0_mem b)).mul
      ((P.measurable_locFrac_56f σ0sq n ϱ).pow_const 2)).aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
  have h0 := P.locFrac_nonneg_56f σ0sq hσ n hϱ.le ω
  have h1 := P.locFrac_le_one_56f σ0sq hσ n hϱ.le ω
  have hf := Real.exp_pos (P.ℓ P.θ0 P.η0 ω)
  have h2 : P.locFrac_56f σ0sq n ϱ ω ≤ Real.exp (P.ℓ P.θ0 P.η0 ω) / τ := by
    unfold locFrac_56f; rw [← hτ]
    exact div_le_div_of_nonneg_left hf.le hτ0 (by linarith)
  have hab : |P.Dℓ P.θ0 P.η0 ω (Pi.single a 1) * P.Dℓ P.θ0 P.η0 ω (Pi.single b 1)| ≤ P.Cℓ ^ 2 := by
    have ha := P.score_sq_le_local_56f a ω
    have hb := P.score_sq_le_local_56f b ω
    rw [abs_le]; constructor <;>
      nlinarith [sq_nonneg (P.Dℓ P.θ0 P.η0 ω (Pi.single a 1) + P.Dℓ P.θ0 P.η0 ω (Pi.single b 1)),
        sq_nonneg (P.Dℓ P.θ0 P.η0 ω (Pi.single a 1) - P.Dℓ P.θ0 P.η0 ω (Pi.single b 1))]
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (P.locFrac_56f σ0sq n ϱ ω))]
  calc _ ≤ P.Cℓ ^ 2 * (Real.exp (P.ℓ P.θ0 P.η0 ω) / τ) := by
        refine mul_le_mul hab ?_ (sq_nonneg _) (sq_nonneg _)
        nlinarith
    _ = P.Cℓ ^ 2 / τ * Real.exp (P.ℓ P.θ0 P.η0 ω) := by ring

/-- For `ρ ≡ 1` on `D = (0,1)^d`: `Ĩ^ρ_{n,ab} = (2(2π)^d)⁻¹∫ s_a s_b φ₁²`. -/
lemma whittleRho_one_56f (n : ℕ) (a b : Fin q) :
    P.whittleRho_56f σ0sq (unitBox_56f d) (fun _ => 1) n a b = 1 / (2 * (2 * Real.pi) ^ d) * ∫ ω : E,
      P.Dℓ P.θ0 P.η0 ω (Pi.single a 1) * P.Dℓ P.θ0 P.η0 ω (Pi.single b 1) * P.locFrac_56f σ0sq n 1 ω ^ 2 := by
  simp only [whittleRho_56f, Matrix.of_apply]
  rw [setIntegral_const, Measure.real, volume_unitBox_56f, one_smul]

/-- **`Ĩ^ρ_{n,ττ} ≥ cN_n^d`** for large `n` (`ρ ≡ 1`, a coordinate of order `0`), `c = whittleLow_56f`. -/
theorem whittleRho_ge_56f (hσ : 0 < σ0sq) (hd : 1 ≤ d) {J : Fin q} (hγ : P.γ J = 0) {cb : ℝ} (hcb : 0 < cb)
    (hlow : ∀ᶠ K' : ℝ in atTop, cb * ∫ ω in (closedAnnulus 1 K' : Set E), (1 + ‖ω‖) ^ (-(2 * P.γ J)) ≤
      ∫ ω in (closedAnnulus 1 K' : Set E), P.Dℓ P.θ0 P.η0 ω (Pi.single J 1) ^ 2) :
    ∀ᶠ n : ℕ in atTop, whittleLow_56f d σ0sq P.s P.c0 cb * ((n : ℝ) ^ P.s⁻¹) ^ d ≤
      P.whittleRho_56f σ0sq (unitBox_56f d) (fun _ => 1) n J J := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hs : 0 < P.s := hdR.trans P.s_gt
  have hc0 := P.c0_pos
  have hvB := vB_pos_56f d
  set vB := volume.real (ball (0 : E) 1) with hvBd
  set κ := (P.c0 * (2 * Real.pi) ^ d / σ0sq) ^ P.s⁻¹ with hκ
  have hκ0 : 0 < κ := by positivity
  have hN : Tendsto (fun n : ℕ => (n : ℝ) ^ P.s⁻¹) atTop atTop :=
    (tendsto_rpow_atTop (inv_pos.2 hs)).comp tendsto_natCast_atTop_atTop
  have hX : Tendsto (fun n : ℕ => κ * (n : ℝ) ^ P.s⁻¹) atTop atTop := hN.const_mul_atTop hκ0
  have hR : Tendsto (fun n : ℕ => κ * (n : ℝ) ^ P.s⁻¹ - 1) atTop atTop :=
    tendsto_atTop_add_const_right _ (-1) hX
  filter_upwards [hR.eventually hlow, hX.eventually_ge_atTop 4, eventually_ge_atTop 1] with n hlo hX4 hn1
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn1
  set X := κ * (n : ℝ) ^ P.s⁻¹ with hXd
  set R := X - 1 with hRd
  set Ann : Set E := closedAnnulus 1 R
  have hAm : MeasurableSet Ann := closedAnnulus_measurableSet 1 R
  have hAB : Ann ⊆ closedBall 0 R := fun ω hω => mem_closedBall_zero_iff.2 hω.2
  have hAfin : volume Ann < ⊤ := (measure_mono hAB).trans_lt measure_closedBall_lt_top
  set F : E → ℝ := fun ω => P.Dℓ P.θ0 P.η0 ω (Pi.single J 1) * P.Dℓ P.θ0 P.η0 ω (Pi.single J 1) *
    P.locFrac_56f σ0sq n 1 ω ^ 2 with hF
  have hFi : Integrable F := P.integrable_whittle_56f σ0sq hσ hd hn1 one_pos J J
  -- the signal fraction on the annulus
  have hφ : ∀ ω ∈ Ann, 1 / 2 ≤ P.locFrac_56f σ0sq n 1 ω := by
    intro ω hω
    have hw : 0 < 1 + ‖ω‖ := by positivity
    have h1 : 1 + ‖ω‖ ≤ X := by linarith [hω.2]
    have h2 : (1 + ‖ω‖) ^ P.s ≤ P.c0 * (2 * Real.pi) ^ d / σ0sq * n := by
      calc (1 + ‖ω‖) ^ P.s ≤ X ^ P.s := Real.rpow_le_rpow hw.le h1 hs.le
        _ = _ := by
          rw [hXd, Real.mul_rpow hκ0.le (by positivity), hκ, Real.rpow_inv_rpow (by positivity) hs.ne',
            Real.rpow_inv_rpow hn'.le hs.ne']
    have h3 : σ0sq / ((2 * Real.pi) ^ d * n * 1) ≤ Real.exp (P.ℓ P.θ0 P.η0 ω) := by
      refine le_trans ?_ (P.lo ω)
      rw [Real.rpow_neg hw.le, mul_one, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
      calc σ0sq * (1 + ‖ω‖) ^ P.s ≤ σ0sq * (P.c0 * (2 * Real.pi) ^ d / σ0sq * n) := mul_le_mul_of_nonneg_left h2 hσ.le
        _ = P.c0 * ((2 * Real.pi) ^ d * n) := by field_simp
    have hf := Real.exp_pos (P.ℓ P.θ0 P.η0 ω)
    have hτ : 0 ≤ σ0sq / ((2 * Real.pi) ^ d * n * 1) := by positivity
    unfold locFrac_56f
    rw [div_le_div_iff₀ two_pos (by linarith)]; linarith
  have hsi : IntegrableOn (fun ω => P.Dℓ P.θ0 P.η0 ω (Pi.single J 1) ^ 2) Ann :=
    IntegrableOn.of_bound hAfin ((P.measD P.θ0 P.θ0_mem P.η0 P.η0_mem J).pow_const 2).aestronglyMeasurable
      (P.Cℓ ^ 2) (Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact P.score_sq_le_local_56f J ω)
  have hF0 : ∀ ω, 0 ≤ F ω := fun ω => mul_nonneg (mul_self_nonneg _) (sq_nonneg _)
  have hstep : 1 / 4 * ∫ ω in Ann, P.Dℓ P.θ0 P.η0 ω (Pi.single J 1) ^ 2 ≤ ∫ ω, F ω := by
    rw [← integral_const_mul]
    refine (setIntegral_mono_on (hsi.const_mul _) hFi.integrableOn hAm fun ω hω => ?_).trans
      (setIntegral_le_integral hFi (Eventually.of_forall hF0))
    have h1 := hφ ω hω
    have h2 : 1 / 4 ≤ P.locFrac_56f σ0sq n 1 ω ^ 2 := by nlinarith
    calc _ ≤ P.locFrac_56f σ0sq n 1 ω ^ 2 * P.Dℓ P.θ0 P.η0 ω (Pi.single J 1) ^ 2 :=
          mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
      _ = F ω := by rw [hF]; ring
  -- the volume of the annulus
  have hvolA : vB * (X / 2) ^ d ≤ ∫ ω in Ann, (1 + ‖ω‖) ^ (-(2 * P.γ J)) := by
    rw [hγ]
    simp only [mul_zero, neg_zero, Real.rpow_zero]
    rw [setIntegral_const, smul_eq_mul, mul_one]
    have hR0 : 0 ≤ R := by linarith
    have hcov : closedBall (0 : E) R ⊆ Ann ∪ ball 0 1 := fun ω hω => by
      by_cases h : ‖ω‖ < 1
      · exact Or.inr (mem_ball_zero_iff.2 h)
      · exact Or.inl ⟨not_lt.1 h, mem_closedBall_zero_iff.1 hω⟩
    have hsub : volume.real (closedBall (0 : E) R) ≤ volume.real Ann + vB :=
      (measureReal_mono hcov (measure_union_lt_top hAfin measure_ball_lt_top).ne).trans (measureReal_union_le _ _)
    have hbR : volume.real (closedBall (0 : E) R) = R ^ d * vB := by
      rw [Measure.real, Measure.addHaar_closedBall _ _ hR0, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (by positivity), finrank_euclideanSpace_fin]; rfl
    rw [hbR] at hsub
    have hpow : (X / 2) ^ d + 1 ≤ R ^ d := by
      obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
      have h1 : (X / 2) ^ k ≤ R ^ k := pow_le_pow_left₀ (by linarith) (by linarith) k
      have h2 : (1 : ℝ) ≤ (X / 2) ^ k := one_le_pow₀ (by linarith)
      rw [pow_succ, pow_succ]
      have h3 : X / 2 + 1 ≤ R := by linarith
      calc (X / 2) ^ k * (X / 2) + 1 ≤ (X / 2) ^ k * (X / 2) + (X / 2) ^ k := by linarith
        _ = (X / 2) ^ k * (X / 2 + 1) := by ring
        _ ≤ R ^ k * R := mul_le_mul h1 h3 (by linarith) (by positivity)
    nlinarith
  rw [P.whittleRho_one_56f σ0sq]
  have hpi : 0 < 1 / (2 * (2 * Real.pi) ^ d) := by positivity
  calc _ = 1 / (2 * (2 * Real.pi) ^ d) * (1 / 4 * (cb * (vB * (X / 2) ^ d))) := by
        unfold whittleLow_56f
        rw [← hκ, ← hvBd, hXd, show κ * (n : ℝ) ^ P.s⁻¹ / 2 = κ / 2 * (n : ℝ) ^ P.s⁻¹ by ring, mul_pow (κ / 2)]
        field_simp; ring
    _ ≤ 1 / (2 * (2 * Real.pi) ^ d) * ∫ ω, F ω := by
        refine mul_le_mul_of_nonneg_left (le_trans ?_ hstep) hpi.le
        exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hvolA hcb.le).trans hlo) (by norm_num)

end MLEJets.Bridge.P1ScoreLocal'
