import MLEJets.Bridge.SemiparRowBundle_52q
import MLEJets.Bridge.P2CNuisKLH_52c
import MLEJets.Bridge.NoisyBvmPaper_52h

/-!
# `ass:identeps` (both Kullback–Leibler directions) for a noisy scale family, from `ass:infoeps`

For a family with one jet coordinate that is a log-scale at the truth of the nuisance,
`f_{ϑ,η₀} = e^{ϑ-ϑ₀}f_{ϑ₀,η₀}` (the Matérn model with known smoothness: `ϑ = log(σ²α^{2ν})`), the noisy covariance at
`(ϑ, σ_ε²)` is `Σ = e^{ϑ-ϑ₀}Σ[f₀] + σ_ε²I`, so `Σ - Σ₀ = (e^{ϑ-ϑ₀}-1)Σ'_ϑ + (σ_ε²-σ₀²)Σ'_ε` exactly, and
`tr((Σ₀⁻¹Σ - I)²) = 2wᵀIₙw`, `w = (e^{ϑ-ϑ₀}-1, σ_ε²-σ₀²)`, `Iₙ` the Fisher information at the truth. With the
spectrum bracket `Σ ∈ [c₀Σ₀, C₀Σ₀]` (`Θ`, `S` compact, `S ⊂ (0,∞)`), both divergences are `≥ m·tr((Σ₀⁻¹Σ-I)²)`
(`kl_ge_trace_of_bracket_52v`); the eigenvalue clause of `ass:infoeps` (`InfoEpsJet`) gives
`wᵀIₙw ≥ c∑(w_a/Δₙₐ)²`, hence `ass:identeps` with `C₀ = 0`:

* `kl_ge_trace_of_bracket_52v` (generic Gaussian);
* `abs_exp_sub_one_ge_52v`: `|e^y - 1| ≥ e^{-M}|y|` for `|y| ≤ M`;
* `quad_ge_of_infoEpsJet_52v`: `wᵀIₙw ≥ c∑(w_a/Δₙₐ)²` from the eigenvalue clause of `InfoEpsJet`;
* `scale_kl_core_52v`: the bound for `Σ = e^xΣ[f₀] + σ²I`, `|x| ≤ M`, `σ² ∈ [sLo,sHi]`;
* **`scale_hkl_lin_52v`**: `ass:identeps` in the paper's direction `KL(P_ϑ ‖ P₀)` on `noisyLinSet Θ S` (the form of
  `noisy_bvm_lin_paper_52h`, `semipar_noisy_{ii,iii}_klfwd_52l`);
* **`scale_hkl_log_52v`**: the bound on `klM = KL(P₀ ‖ P_u)` on `noisyLocSetS Θ S` (the form of the ML clauses of
  `thm_part2_ab_paper_52f`).

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.Bridge.NoisyScaleR52v

open MeasureTheory Filter Topology Matrix Set GaussianLean GaussianLean.Skeleton ProbabilityTheory
open MLEJets.Bridge MLEJets.Bridge.P1ScoreFamily

/-- **Both Gaussian Kullback–Leibler divergences dominate the whitened trace** under a Loewner bracket. -/
theorem kl_ge_trace_of_bracket_52v {k : ℕ} {S₀ S₁ : Matrix (Fin k) (Fin k) ℝ} (h₀ : S₀.PosDef) (h₁ : S₁.PosDef)
    {c₀ C₀ : ℝ} (hc₀ : 0 < c₀)
    (hbr : ∀ y : Fin k → ℝ, c₀ * (y ⬝ᵥ (S₀ *ᵥ y)) ≤ y ⬝ᵥ (S₁ *ᵥ y) ∧ y ⬝ᵥ (S₁ *ᵥ y) ≤ C₀ * (y ⬝ᵥ (S₀ *ᵥ y))) :
    (1 / 2) / max ((Real.sqrt C₀ + 1) ^ 2) (C₀ ^ 2 * (Real.sqrt c₀⁻¹ + 1) ^ 2) *
        ((S₀⁻¹ * S₁ - 1) * (S₀⁻¹ * S₁ - 1)).trace ≤
      (InformationTheory.klDiv (multivariateGaussian 0 S₁) (multivariateGaussian 0 S₀)).toReal ∧
    (1 / 2) / max ((Real.sqrt C₀ + 1) ^ 2) (C₀ ^ 2 * (Real.sqrt c₀⁻¹ + 1) ^ 2) *
        ((S₀⁻¹ * S₁ - 1) * (S₀⁻¹ * S₁ - 1)).trace ≤
      (InformationTheory.klDiv (multivariateGaussian 0 S₀) (multivariateGaussian 0 S₁)).toReal := by
  obtain ⟨B, lam, hB, hB0, hB1, hlam, hsum⟩ := exists_whiten_diag_bracket h₀ h₁ hbr
  have h := GaussianLean.R1.kl_ID_klDiv S₀ S₁ B h₀ h₁ hB lam hc₀ hlam hB0 hB1 (c := 1) (C := 0)
    (Y := ((S₀⁻¹ * S₁ - 1) * (S₀⁻¹ * S₁ - 1)).trace) (by rw [hsum]; ring_nf; exact le_rfl)
  simp only [mul_one, mul_zero, sub_zero] at h
  exact h

/-- `|e^y - 1| ≥ e^{-M}|y|` for `|y| ≤ M`. -/
lemma abs_exp_sub_one_ge_52v {y M : ℝ} (hy : |y| ≤ M) : Real.exp (-M) * |y| ≤ |Real.exp y - 1| := by
  have hM : -M ≤ y := by linarith [neg_abs_le y]
  rcases le_or_gt 0 y with h | h
  · have h1 : y + 1 ≤ Real.exp y := Real.add_one_le_exp y
    have h2 : Real.exp (-M) ≤ 1 := by
      rw [Real.exp_le_one_iff]; linarith [abs_nonneg y]
    rw [abs_of_nonneg h, abs_of_nonneg (by linarith)]
    nlinarith
  · have h1 : -y + 1 ≤ Real.exp (-y) := Real.add_one_le_exp (-y)
    have h2 : Real.exp (-M) ≤ Real.exp y := Real.exp_le_exp.2 hM
    have h3 : Real.exp y < 1 := Real.exp_lt_one_iff.2 h
    have hey : Real.exp y * Real.exp (-y) = 1 := by rw [← Real.exp_add]; simp
    rw [abs_of_neg h, abs_of_neg (by linarith)]
    have hpos := Real.exp_pos y
    -- `1 - e^y = e^y(e^{-y} - 1) ≥ e^y(-y) ≥ e^{-M}(-y)`
    have : Real.exp y * (-y) ≤ 1 - Real.exp y := by nlinarith
    nlinarith

/-- **The eigenvalue clause of `ass:infoeps` in the form used for identification**: eventually every diagonal entry of
`Iₙ` is positive and `wᵀIₙw ≥ c∑_a(w_a/Δₙₐ)²` for the natural norming `Δₙ = diag(Iₙ)^{-1/2}`. -/
theorem quad_ge_of_infoEpsJet_52v {q r d : ℕ} (P : P1ScoreFamily q (P2Vec r) d) (K : ℕ → ℕ)
    (x : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (σ0sq : ℝ) (h : P.InfoEpsJet K x σ0sq) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, (∀ a, 0 < P.rawInfo K x σ0sq n a a) ∧ ∀ w : Fin (q + 1) → ℝ,
      c * ∑ a, (w a / P.natΔ K x σ0sq n a) ^ 2 ≤ w ⬝ᵥ (P.rawInfo K x σ0sq n *ᵥ w) := by
  obtain ⟨-, c2, hc2, h2⟩ := h
  refine ⟨c2, hc2, h2.mono fun n hn => ?_⟩
  set I := P.rawInfo K x σ0sq n with hI
  set δ : Fin (q + 1) → ℝ := fun a => 1 / Real.sqrt (I a a) with hδ
  have hpos : ∀ a, 0 < I a a := by
    intro a
    by_contra hle
    push Not at hle
    have hs : Real.sqrt (I a a) = 0 := Real.sqrt_eq_zero'.2 hle
    have := hn (Pi.single a 1)
    have e1 : (Pi.single a (1 : ℝ) : Fin (q + 1) → ℝ) ⬝ᵥ Pi.single a 1 = 1 := by simp
    have e2 : (Pi.single a (1 : ℝ) : Fin (q + 1) → ℝ) ⬝ᵥ
        ((diagonal δ * I * diagonal δ) *ᵥ Pi.single a 1) = δ a * I a a * δ a := by
      simp [mulVec_single, diagonal_mul, mul_diagonal]
    rw [e1, e2] at this
    simp only [hδ, hs, div_zero, zero_mul, mul_zero] at this
    linarith
  refine ⟨hpos, fun w => ?_⟩
  have hΔ : ∀ a, P.natΔ K x σ0sq n a = δ a := fun a => by
    have h' : 0 < P.rawInfo K x σ0sq n a a := hpos a
    simp only [natΔ, h', ite_true, hδ, one_div, hI]
  set u : Fin (q + 1) → ℝ := fun a => w a / P.natΔ K x σ0sq n a with hu
  have hDu : diagonal δ *ᵥ u = w := by
    funext a
    rw [mulVec_diagonal]
    simp only [hu, ← hΔ a]
    field_simp [(P.natΔ_pos K x σ0sq n a).ne']
  have hDu' : u ᵥ* diagonal δ = w := by
    funext a
    rw [vecMul_diagonal, mul_comm]
    exact congrFun hDu a |>.symm.trans (by rw [mulVec_diagonal]) |>.symm
  have hquad : u ⬝ᵥ ((diagonal δ * I * diagonal δ) *ᵥ u) = w ⬝ᵥ (I *ᵥ w) := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, hDu, dotProduct_mulVec, hDu']
  have huu : u ⬝ᵥ u = ∑ a, (w a / P.natΔ K x σ0sq n a) ^ 2 := by
    simp only [dotProduct, hu, sq]
  have := hn u
  rw [hquad, huu] at this
  exact this

section Scale

variable {r d : ℕ} (Q : P1ScoreFamily 1 (P2Vec r) d) (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
  (σ0sq : ℝ)

/-- `Σ[f₀]` on the design (no noise). -/
def Sf_52v (n : ℕ) : Matrix (Fin (K n)) (Fin (K n)) ℝ :=
  specCov volume (x n) (fun ω => Real.exp (Q.ℓ Q.θ0 Q.η0 ω))

lemma Sf_posSemidef_52v (n : ℕ) : (Sf_52v Q K x n).PosSemidef :=
  specCov_posSemidef (μ := volume) (x n) (fun ω => (Real.exp_pos _).le) (Q.integrable_exp _ _)

lemma S0_eq_52v (n : ℕ) : Q.S0 K x σ0sq n = Sf_52v Q K x n + σ0sq • 1 := rfl

lemma S0_posDef_52v (hσ : 0 < σ0sq) (n : ℕ) : (Q.S0 K x σ0sq n).PosDef := by
  rw [S0_eq_52v]; exact posDef_add_noise (Sf_posSemidef_52v Q K x n) hσ

lemma rawDS_jet_52v (hD1 : ∀ ω, Q.Dℓ Q.θ0 Q.η0 ω (Pi.single 0 1) = 1) (n : ℕ) :
    Q.rawDS K x n (Fin.castSucc 0) = Sf_52v Q K x n := by
  have hne : (Fin.castSucc (0 : Fin 1) : Fin (1 + 1)) ≠ Fin.last 1 := Fin.castSucc_ne_last 0
  have hf : Q.rawDF (Fin.castSucc 0) = fun ω => Real.exp (Q.ℓ Q.θ0 Q.η0 ω) := by
    funext ω
    simp only [rawDF, hne, dite_false]
    rw [show (Fin.castSucc (0 : Fin 1)).castPred hne = 0 from rfl, hD1, one_mul]
  simp only [rawDS, hf, hne, ite_false, zero_smul, add_zero]
  rfl

lemma rawDS_last_52v (n : ℕ) : Q.rawDS K x n (Fin.last 1) = 1 := by
  have hf : Q.rawDF (Fin.last 1) = fun _ => 0 := by
    funext ω; simp [rawDF]
  have h0 : specCov volume (x n) (fun _ : EuclideanSpace ℝ (Fin d) => (0 : ℝ)) = 0 := by
    ext i j; simp [specCov]
  simp only [rawDS, hf, h0, ite_true, one_smul, zero_add]

/-- **The whitened trace is twice the information quadratic form** for `Σ = Σ₀ + w_ϑΣ[f₀] + w_εI`. -/
lemma trace_eq_two_quad_52v (hσ : 0 < σ0sq) (hD1 : ∀ ω, Q.Dℓ Q.θ0 Q.η0 ω (Pi.single 0 1) = 1) (n : ℕ)
    (w : Fin (1 + 1) → ℝ) :
    let S₀ := Q.S0 K x σ0sq n
    let S₁ := S₀ + w (Fin.castSucc 0) • Sf_52v Q K x n + w (Fin.last 1) • (1 : Matrix (Fin (K n)) (Fin (K n)) ℝ)
    ((S₀⁻¹ * S₁ - 1) * (S₀⁻¹ * S₁ - 1)).trace = 2 * (w ⬝ᵥ (Q.rawInfo K x σ0sq n *ᵥ w)) := by
  intro S₀ S₁
  have hU : IsUnit (Q.S0 K x σ0sq n).det :=
    (Matrix.isUnit_iff_isUnit_det _).1 (S0_posDef_52v Q K x σ0sq hσ n).isUnit
  have hX : S₀⁻¹ * S₁ - 1 = w (Fin.castSucc 0) • ((Q.S0 K x σ0sq n)⁻¹ * Sf_52v Q K x n) +
      w (Fin.last 1) • (Q.S0 K x σ0sq n)⁻¹ := by
    simp only [S₁, S₀, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, nonsing_inv_mul _ hU]
    abel
  have hI : ∀ a b, Q.rawInfo K x σ0sq n a b =
      (((Q.S0 K x σ0sq n)⁻¹ * Q.rawDS K x n a) * ((Q.S0 K x σ0sq n)⁻¹ * Q.rawDS K x n b)).trace / 2 := by
    intro a b
    rw [show Q.rawInfo K x σ0sq n a b = ((Q.S0 K x σ0sq n)⁻¹ * Q.rawDS K x n a * (Q.S0 K x σ0sq n)⁻¹ *
      Q.rawDS K x n b).trace / 2 from rfl, Matrix.mul_assoc ((Q.S0 K x σ0sq n)⁻¹ * Q.rawDS K x n a)]
  have h00 := hI (Fin.castSucc 0) (Fin.castSucc 0)
  have h01 := hI (Fin.castSucc 0) (Fin.last 1)
  have h10 := hI (Fin.last 1) (Fin.castSucc 0)
  have h11 := hI (Fin.last 1) (Fin.last 1)
  simp only [rawDS_jet_52v Q K x hD1, rawDS_last_52v Q K x, Matrix.mul_one] at h00 h01 h10 h11
  rw [hX]
  simp only [dotProduct, mulVec, Fin.sum_univ_castSucc, Fin.last_zero]
  simp only [h00, h01, h10, h11]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, trace_add, trace_smul,
    smul_eq_mul]
  ring

/-- **Identification for the noisy scale family, core bound**: eventually, for `Σ = e^tΣ[f₀] + σ²I` with `|t| ≤ M` and
`σ² ∈ [sLo,sHi]`, both Kullback–Leibler divergences between `N(0,Σ)` and `N(0,Σₙ(0,η₀))` are at least
`c'(((e^t-1)/Δₙ,ϑ)² + ((σ²-σ₀²)/Δₙ,ε)²)`. Inputs: `∂_ϑ log f = 1` at the truth and the eigenvalue clause of
`ass:infoeps`. -/
theorem scale_kl_core_52v (hσ : 0 < σ0sq) (hD1 : ∀ ω, Q.Dℓ Q.θ0 Q.η0 ω (Pi.single 0 1) = 1)
    (hjet : Q.InfoEpsJet K x σ0sq) (M sLo sHi : ℝ) (hsLo : 0 < sLo) :
    ∃ c' : ℝ, 0 < c' ∧ ∀ᶠ n in atTop, ∀ t σ2 : ℝ, |t| ≤ M → sLo ≤ σ2 → σ2 ≤ sHi →
      c' * (((Real.exp t - 1) / Q.natΔ K x σ0sq n (Fin.castSucc 0)) ^ 2 +
          ((σ2 - σ0sq) / Q.natΔ K x σ0sq n (Fin.last 1)) ^ 2) ≤
        (InformationTheory.klDiv (multivariateGaussian 0 (Real.exp t • Sf_52v Q K x n + σ2 • 1))
          (multivariateGaussian 0 (Q.S0 K x σ0sq n))).toReal ∧
      c' * (((Real.exp t - 1) / Q.natΔ K x σ0sq n (Fin.castSucc 0)) ^ 2 +
          ((σ2 - σ0sq) / Q.natΔ K x σ0sq n (Fin.last 1)) ^ 2) ≤
        (InformationTheory.klDiv (multivariateGaussian 0 (Q.S0 K x σ0sq n))
          (multivariateGaussian 0 (Real.exp t • Sf_52v Q K x n + σ2 • 1))).toReal := by
  obtain ⟨c, hc, hev⟩ := quad_ge_of_infoEpsJet_52v Q K x σ0sq hjet
  set c₀ := min (Real.exp (-M)) (sLo / σ0sq) with hc₀def
  set C₀ := max (Real.exp M) (sHi / σ0sq) with hC₀def
  have hc₀ : 0 < c₀ := lt_min (Real.exp_pos _) (div_pos hsLo hσ)
  set m := (1 / 2) / max ((Real.sqrt C₀ + 1) ^ 2) (C₀ ^ 2 * (Real.sqrt c₀⁻¹ + 1) ^ 2) with hmdef
  have hm : 0 < m := by
    have : 0 < (Real.sqrt C₀ + 1) ^ 2 := by positivity
    exact div_pos (by norm_num) (lt_of_lt_of_le this (le_max_left _ _))
  refine ⟨m * 2 * c, by positivity, hev.mono fun n hn t σ2 ht h1 h2 => ?_⟩
  obtain ⟨-, hq⟩ := hn
  have hσ2 : 0 < σ2 := lt_of_lt_of_le hsLo h1
  have hne : (Fin.castSucc (0 : Fin 1) : Fin (1 + 1)) ≠ Fin.last 1 := Fin.castSucc_ne_last 0
  set w : Fin (1 + 1) → ℝ := fun a => if a = Fin.last 1 then σ2 - σ0sq else Real.exp t - 1 with hwdef
  have hw0 : w (Fin.castSucc 0) = Real.exp t - 1 := by simp only [hwdef, hne, ite_false]
  have hw1 : w (Fin.last 1) = σ2 - σ0sq := by simp only [hwdef, ite_true]
  set F := Sf_52v Q K x n with hF
  have hS1 : Real.exp t • F + σ2 • (1 : Matrix (Fin (K n)) (Fin (K n)) ℝ) =
      Q.S0 K x σ0sq n + w (Fin.castSucc 0) • F + w (Fin.last 1) • 1 := by
    rw [S0_eq_52v, hw0, hw1, sub_smul, sub_smul, one_smul]
    abel
  have htr := trace_eq_two_quad_52v Q K x σ0sq hσ hD1 n w
  dsimp only at htr
  rw [← hS1] at htr
  have hsum : ∑ a, (w a / Q.natΔ K x σ0sq n a) ^ 2 =
      ((Real.exp t - 1) / Q.natΔ K x σ0sq n (Fin.castSucc 0)) ^ 2 +
        ((σ2 - σ0sq) / Q.natΔ K x σ0sq n (Fin.last 1)) ^ 2 := by
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_zero, Fin.last_zero, hw0, hw1, zero_add]
  have hqw := hq w
  rw [hsum] at hqw
  have hF0 : F.PosSemidef := Sf_posSemidef_52v Q K x n
  have h₀ : (Q.S0 K x σ0sq n).PosDef := S0_posDef_52v Q K x σ0sq hσ n
  have h₁ : (Real.exp t • F + σ2 • (1 : Matrix (Fin (K n)) (Fin (K n)) ℝ)).PosDef :=
    posDef_add_noise (hF0.smul (Real.exp_pos t).le) hσ2
  have hbr : ∀ y : Fin (K n) → ℝ,
      c₀ * (y ⬝ᵥ (Q.S0 K x σ0sq n *ᵥ y)) ≤ y ⬝ᵥ ((Real.exp t • F + σ2 • 1) *ᵥ y) ∧
        y ⬝ᵥ ((Real.exp t • F + σ2 • 1) *ᵥ y) ≤ C₀ * (y ⬝ᵥ (Q.S0 K x σ0sq n *ᵥ y)) := by
    intro y
    have hA : 0 ≤ y ⬝ᵥ (F *ᵥ y) := by
      have := (posSemidef_iff_dotProduct_mulVec.1 hF0).2 y
      simpa using this
    have hB : 0 ≤ y ⬝ᵥ y := by
      simp only [dotProduct]; exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
    have e1 : y ⬝ᵥ ((Real.exp t • F + σ2 • 1) *ᵥ y) = Real.exp t * (y ⬝ᵥ (F *ᵥ y)) + σ2 * (y ⬝ᵥ y) := by
      simp [add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul]
    have e0 : y ⬝ᵥ (Q.S0 K x σ0sq n *ᵥ y) = y ⬝ᵥ (F *ᵥ y) + σ0sq * (y ⬝ᵥ y) := by
      rw [S0_eq_52v]
      simp [add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, hF]
    rw [e1, e0]
    have hM : -M ≤ t ∧ t ≤ M := abs_le.1 ht
    have k1 : c₀ ≤ Real.exp t := (min_le_left _ _).trans (Real.exp_le_exp.2 hM.1)
    have k2 : c₀ * σ0sq ≤ σ2 := by
      have := mul_le_mul_of_nonneg_right (min_le_right (Real.exp (-M)) (sLo / σ0sq)) hσ.le
      rw [div_mul_cancel₀ _ hσ.ne'] at this; linarith
    have k3 : Real.exp t ≤ C₀ := (Real.exp_le_exp.2 hM.2).trans (le_max_left _ _)
    have k4 : σ2 ≤ C₀ * σ0sq := by
      have := mul_le_mul_of_nonneg_right (le_max_right (Real.exp M) (sHi / σ0sq)) hσ.le
      rw [div_mul_cancel₀ _ hσ.ne'] at this; linarith
    constructor
    · have := mul_le_mul_of_nonneg_right k1 hA
      have := mul_le_mul_of_nonneg_right k2 hB
      nlinarith
    · have := mul_le_mul_of_nonneg_right k3 hA
      have := mul_le_mul_of_nonneg_right k4 hB
      nlinarith
  obtain ⟨k1, k2⟩ := kl_ge_trace_of_bracket_52v h₀ h₁ hc₀ hbr
  rw [htr] at k1 k2
  have hlow : m * 2 * c * (((Real.exp t - 1) / Q.natΔ K x σ0sq n (Fin.castSucc 0)) ^ 2 +
      ((σ2 - σ0sq) / Q.natΔ K x σ0sq n (Fin.last 1)) ^ 2) ≤ m * (2 * (w ⬝ᵥ (Q.rawInfo K x σ0sq n *ᵥ w))) := by
    have := mul_le_mul_of_nonneg_left hqw (by positivity : (0 : ℝ) ≤ m * 2)
    linarith
  exact ⟨hlow.trans k1, hlow.trans k2⟩

/-- `‖v‖² ≤ v_ϑ² + v_ε²` (sup norm on `ℝ²`). -/
lemma norm_sq_le_52v (v : Fin (1 + 1) → ℝ) : ‖v‖ ^ 2 ≤ v (Fin.castSucc 0) ^ 2 + v (Fin.last 1) ^ 2 := by
  have h : ‖v‖ ≤ Real.sqrt (v (Fin.castSucc 0) ^ 2 + v (Fin.last 1) ^ 2) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
    rw [Real.norm_eq_abs]
    refine Real.abs_le_sqrt ?_
    refine Fin.lastCases ?_ (fun j => ?_) i
    · nlinarith [sq_nonneg (v (Fin.castSucc 0))]
    · rw [Subsingleton.elim j 0]; nlinarith [sq_nonneg (v (Fin.last 1))]
  calc ‖v‖ ^ 2 ≤ Real.sqrt (v (Fin.castSucc 0) ^ 2 + v (Fin.last 1) ^ 2) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h 2
    _ = _ := Real.sq_sqrt (by positivity)

/-- `((e^{Δy}-1)/Δ)² ≥ e^{-2M}y²` for `|Δy| ≤ M`, `Δ > 0`. -/
lemma sq_exp_sub_one_div_ge_52v {Δ y M : ℝ} (hΔ : 0 < Δ) (h : |Δ * y| ≤ M) :
    Real.exp (-(2 * M)) * y ^ 2 ≤ ((Real.exp (Δ * y) - 1) / Δ) ^ 2 := by
  have h1 := abs_exp_sub_one_ge_52v h
  have h2 : (Real.exp (-M) * |Δ * y|) ^ 2 ≤ |Real.exp (Δ * y) - 1| ^ 2 :=
    pow_le_pow_left₀ (by positivity) h1 2
  rw [sq_abs, mul_pow, sq_abs, ← Real.exp_natCast_mul] at h2
  have e : ((2 : ℕ) : ℝ) * -M = -(2 * M) := by push_cast; ring
  rw [e] at h2
  rw [div_pow, le_div_iff₀ (by positivity)]
  calc Real.exp (-(2 * M)) * y ^ 2 * Δ ^ 2 = Real.exp (-(2 * M)) * (Δ * y) ^ 2 := by ring
    _ ≤ _ := h2

variable {Q K x σ0sq} in
/-- **The noisy covariance of a scale family** at a model coordinate `u` whose jet part lies in `Θ`:
`Σₙ(u,η₀) = e^{ϑ-ϑ₀}Σ[f₀] + σ_ε²(u)I`. -/
lemma noisyCov_Sig_scale_52v (hσ : 0 < σ0sq) {Δ : ℕ → Fin (1 + 1) → ℝ} (hΔ : ∀ n a, 0 < Δ n a)
    {Θ : Set (Fin 1 → ℝ)} (hscale : ∀ θ ∈ Θ, ∀ ω, Q.ℓ θ Q.η0 ω = Q.ℓ Q.θ0 Q.η0 ω + (θ 0 - Q.θ0 0)) (n : ℕ)
    (u : Fin (1 + 1) → ℝ) (hu : p3Loc Q.θ0 (jetΔ Δ n) (jetRest 1 u) ∈ Θ) :
    ((Q.noisyCov K x Δ hΔ σ0sq hσ).covData.Sig n u Q.η0 : Matrix (Fin (K n)) (Fin (K n)) ℝ) =
      Real.exp (Δ n (Fin.castSucc 0) * u (Fin.castSucc 0)) • Sf_52v Q K x n +
        (σ0sq * Real.exp (Δ n (Fin.last 1) * u (Fin.last 1) / σ0sq)) • (1 : Matrix (Fin (K n)) (Fin (K n)) ℝ) := by
  set θ := p3Loc Q.θ0 (jetΔ Δ n) (jetRest 1 u) with hθ
  have ht : θ 0 - Q.θ0 0 = Δ n (Fin.castSucc 0) * u (Fin.castSucc 0) := by
    simp only [hθ, p3Loc, jetΔ, jetRest_apply, Pi.add_apply]; ring
  have hfun : (fun ω => Real.exp (Q.ℓ θ Q.η0 ω)) =
      fun ω => Real.exp (Δ n (Fin.castSucc 0) * u (Fin.castSucc 0)) * Real.exp (Q.ℓ Q.θ0 Q.η0 ω) := by
    funext ω
    rw [hscale θ hu ω, Real.exp_add, ht, mul_comm]
  show specCov volume (x n) (fun ω => Real.exp (Q.ℓ θ Q.η0 ω)) +
      (σ0sq * Real.exp (Δ n (Fin.last 1) * u (Fin.last 1) / σ0sq)) • 1 = _
  rw [hfun, specCov_const_mul]
  rfl

variable {Q K x σ0sq} in
lemma noisyCov_Sig_zero_52v (hσ : 0 < σ0sq) {Δ : ℕ → Fin (1 + 1) → ℝ} (hΔ : ∀ n a, 0 < Δ n a) (n : ℕ) :
    ((Q.noisyCov K x Δ hΔ σ0sq hσ).covData.Sig n 0 Q.η0 : Matrix (Fin (K n)) (Fin (K n)) ℝ) =
      Q.S0 K x σ0sq n := by
  show P2CovData.Sig _ n (WithLp.toLp 2 0) Q.η0 = _
  rw [WithLp.toLp_zero]
  exact Q.noisyCov_Sig_zero K x σ0sq hσ Δ hΔ n

lemma exists_bound_of_bounded_52v {Θ : Set (Fin 1 → ℝ)} (hΘ : Bornology.IsBounded Θ) (θ0 : Fin 1 → ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ θ ∈ Θ, |θ 0 - θ0 0| ≤ M := by
  obtain ⟨R, hR⟩ := hΘ.subset_closedBall θ0
  refine ⟨max R 0, le_max_right _ _, fun θ hθ => ?_⟩
  have h1 := hR hθ
  rw [Metric.mem_closedBall, dist_eq_norm] at h1
  have h2 : ‖(θ - θ0) 0‖ ≤ ‖θ - θ0‖ := norm_le_pi_norm _ 0
  rw [Real.norm_eq_abs, Pi.sub_apply] at h2
  exact (h2.trans h1).trans (le_max_left _ _)

/-- **`ass:identeps` for a noisy scale family, in the paper's direction and coordinates** (the hypothesis `hkl` of
`noisy_bvm_lin_paper_52h` and `semipar_noisy_{ii,iii}_klfwd_52l`): on `Δₙ⁻¹(Θ × S - (ϑ₀,σ₀²))`,
`KL(P_{ϑ,σ²} ‖ P₀) ≥ c‖v‖²`, for any bounded `Θ` on which `f_{ϑ,η₀} = e^{ϑ-ϑ₀}f₀` and any compact `S ⊂ (0,∞)`;
inputs: `∂_ϑ log f₀ = 1` and `ass:infoeps` (`InfoEpsJet`). -/
theorem scale_hkl_lin_52v (hσ : 0 < σ0sq) (hD1 : ∀ ω, Q.Dℓ Q.θ0 Q.η0 ω (Pi.single 0 1) = 1)
    (hjet : Q.InfoEpsJet K x σ0sq) {Θ : Set (Fin 1 → ℝ)}
    (hscale : ∀ θ ∈ Θ, ∀ ω, Q.ℓ θ Q.η0 ω = Q.ℓ Q.θ0 Q.η0 ω + (θ 0 - Q.θ0 0)) (hΘb : Bornology.IsBounded Θ)
    {Sσ : Set ℝ} (hSc : IsCompact Sσ) (hSpos : Sσ ⊆ Ioi 0) :
    ∃ c C₀ : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ v ∈ Q.noisyLinSet (Q.natΔ K x σ0sq) σ0sq Θ Sσ n,
      c * ‖v‖ ^ 2 - C₀ ≤ (InformationTheory.klDiv
        (multivariateGaussian 0 ((Q.noisyCov K x (Q.natΔ K x σ0sq) (Q.natΔ_pos K x σ0sq) σ0sq hσ).covData.Sig n
          (noisyLinG (Q.natΔ K x σ0sq) σ0sq n v) Q.η0))
        (multivariateGaussian 0 ((Q.noisyCov K x (Q.natΔ K x σ0sq) (Q.natΔ_pos K x σ0sq) σ0sq hσ).covData.Sig n 0
          Q.η0))).toReal := by
  obtain ⟨M, hM0, hM⟩ := exists_bound_of_bounded_52v hΘb Q.θ0
  obtain ⟨sLo, sHi, hsLo, hSI⟩ := exists_Icc_of_isCompact hSc hSpos
  obtain ⟨c', hc', hev⟩ := scale_kl_core_52v Q K x σ0sq hσ hD1 hjet M sLo sHi hsLo
  refine ⟨c' * Real.exp (-(2 * M)), 0, by positivity, hev.mono fun n hn v hv => ?_⟩
  set Δ := Q.natΔ K x σ0sq
  have hΔ := Q.natΔ_pos K x σ0sq
  obtain ⟨hvΘ, hvS⟩ := hv
  have hvS' := hSI hvS
  have hpos : 0 < σ0sq + Δ n (Fin.last 1) * v (Fin.last 1) := hSpos hvS
  have hθ : p3Loc Q.θ0 (jetΔ Δ n) (jetRest 1 (noisyLinG Δ σ0sq n v)) ∈ Θ := by
    rwa [jetRest_noisyLinG]
  rw [noisyCov_Sig_scale_52v hσ hΔ hscale n _ hθ, noisyCov_Sig_zero_52v hσ hΔ n,
    noisyLinG_noise Δ hσ (hΔ n _) hpos, noisyLinG_castSucc]
  have ht : |Δ n (Fin.castSucc 0) * v (Fin.castSucc 0)| ≤ M := by
    have := hM _ hθ
    rw [jetRest_noisyLinG] at this
    simpa [p3Loc, jetΔ, jetRest_apply] using this
  obtain ⟨k1, -⟩ := hn _ _ ht hvS'.1 hvS'.2
  have hv1 : (σ0sq + Δ n (Fin.last 1) * v (Fin.last 1) - σ0sq) / Δ n (Fin.last 1) = v (Fin.last 1) := by
    rw [add_sub_cancel_left, mul_div_cancel_left₀ _ (hΔ n _).ne']
  rw [hv1] at k1
  have hA := sq_exp_sub_one_div_ge_52v (hΔ n (Fin.castSucc 0)) ht
  have hN := norm_sq_le_52v v
  have hE : Real.exp (-(2 * M)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have : c' * Real.exp (-(2 * M)) * ‖v‖ ^ 2 ≤ c' * (((Real.exp (Δ n (Fin.castSucc 0) * v (Fin.castSucc 0)) - 1) /
      Δ n (Fin.castSucc 0)) ^ 2 + v (Fin.last 1) ^ 2) := by
    have h3 : Real.exp (-(2 * M)) * v (Fin.last 1) ^ 2 ≤ v (Fin.last 1) ^ 2 :=
      mul_le_of_le_one_left (sq_nonneg _) hE
    have h4 : Real.exp (-(2 * M)) * ‖v‖ ^ 2 ≤ Real.exp (-(2 * M)) * (v (Fin.castSucc 0) ^ 2 + v (Fin.last 1) ^ 2) :=
      mul_le_mul_of_nonneg_left hN (Real.exp_pos _).le
    have h5 : Real.exp (-(2 * M)) * ‖v‖ ^ 2 ≤ ((Real.exp (Δ n (Fin.castSucc 0) * v (Fin.castSucc 0)) - 1) /
        Δ n (Fin.castSucc 0)) ^ 2 + v (Fin.last 1) ^ 2 := by nlinarith
    have := mul_le_mul_of_nonneg_left h5 hc'.le
    linarith
  refine le_trans ?_ k1
  linarith

/-- **`ass:identeps` for a noisy scale family in the model coordinates, `KL(P₀ ‖ P_u)` form** (the hypothesis `hkl`
of the ML clauses of `thm_part2_ab_paper_52f`, `noisy_mle_*_Sc_paper_52f`): on `noisyLocSetS Θ S`,
`𝒦ₙ(u,η₀) ≥ c‖u‖²`. -/
theorem scale_hkl_log_52v (hσ : 0 < σ0sq) (hD1 : ∀ ω, Q.Dℓ Q.θ0 Q.η0 ω (Pi.single 0 1) = 1)
    (hjet : Q.InfoEpsJet K x σ0sq) {Θ : Set (Fin 1 → ℝ)}
    (hscale : ∀ θ ∈ Θ, ∀ ω, Q.ℓ θ Q.η0 ω = Q.ℓ Q.θ0 Q.η0 ω + (θ 0 - Q.θ0 0)) (hΘb : Bornology.IsBounded Θ)
    {Sσ : Set ℝ} (hSc : IsCompact Sσ) (hSpos : Sσ ⊆ Ioi 0) :
    ∃ c C₀ : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u ∈ Q.noisyLocSetS (Q.natΔ K x σ0sq) σ0sq Θ Sσ n,
      c * ‖u‖ ^ 2 - C₀ ≤
        (Q.noisyCov K x (Q.natΔ K x σ0sq) (Q.natΔ_pos K x σ0sq) σ0sq hσ).covData.klM n u Q.η0 := by
  obtain ⟨M, hM0, hM⟩ := exists_bound_of_bounded_52v hΘb Q.θ0
  obtain ⟨sLo, sHi, hsLo, hSI⟩ := exists_Icc_of_isCompact hSc hSpos
  set M' := |Real.log (sLo / σ0sq)| + |Real.log (sHi / σ0sq)| with hM'def
  have hM'0 : 0 ≤ M' := by positivity
  obtain ⟨c', hc', hev⟩ := scale_kl_core_52v Q K x σ0sq hσ hD1 hjet M sLo sHi hsLo
  set M₂ := max M M'
  refine ⟨c' * Real.exp (-(2 * M₂)), 0, by positivity, hev.mono fun n hn u hu => ?_⟩
  set Δ := Q.natΔ K x σ0sq
  have hΔ := Q.natΔ_pos K x σ0sq
  obtain ⟨huΘ, huS⟩ := hu
  have huS' := hSI huS
  rw [← (Q.noisyCov K x Δ hΔ σ0sq hσ).covData.toReal_klDiv_eq_klM_eta n u Q.η0]
  have hz : (Q.noisyCov K x Δ hΔ σ0sq hσ).covData.Sig n 0 (Q.noisyCov K x Δ hΔ σ0sq hσ).covData.η₀ =
      Q.S0 K x σ0sq n := noisyCov_Sig_zero_52v hσ hΔ n
  rw [hz, noisyCov_Sig_scale_52v hσ hΔ hscale n u huΘ]
  have ht : |Δ n (Fin.castSucc 0) * u (Fin.castSucc 0)| ≤ M := by
    have := hM _ huΘ
    simpa [p3Loc, jetΔ, jetRest_apply] using this
  obtain ⟨-, k2⟩ := hn _ _ ht huS'.1 huS'.2
  set y := Δ n (Fin.last 1) * u (Fin.last 1) / σ0sq with hy
  have hyb : |y| ≤ M' := by
    have hey : Real.exp y = σ0sq * Real.exp y / σ0sq := by field_simp
    have hl : y = Real.log (σ0sq * Real.exp y / σ0sq) := by rw [← hey, Real.log_exp]
    have h1 : Real.log (sLo / σ0sq) ≤ y := by
      rw [hl]; exact Real.log_le_log (div_pos hsLo hσ) (div_le_div_of_nonneg_right huS'.1 hσ.le)
    have h2 : y ≤ Real.log (sHi / σ0sq) := by
      rw [hl]; exact Real.log_le_log (by positivity) (div_le_div_of_nonneg_right huS'.2 hσ.le)
    rw [abs_le]
    constructor
    · have := neg_abs_le (Real.log (sLo / σ0sq)); have := abs_nonneg (Real.log (sHi / σ0sq)); linarith
    · have := le_abs_self (Real.log (sHi / σ0sq)); have := abs_nonneg (Real.log (sLo / σ0sq)); linarith
  have hu1 : (σ0sq * Real.exp y - σ0sq) / Δ n (Fin.last 1) =
      (Real.exp ((Δ n (Fin.last 1) / σ0sq) * u (Fin.last 1)) - 1) / (Δ n (Fin.last 1) / σ0sq) := by
    have : y = Δ n (Fin.last 1) / σ0sq * u (Fin.last 1) := by rw [hy]; ring
    rw [← this]
    field_simp [(hΔ n (Fin.last 1)).ne', hσ.ne']
  rw [hu1] at k2
  have hA := sq_exp_sub_one_div_ge_52v (hΔ n (Fin.castSucc 0)) (ht.trans (le_max_left M M'))
  have hB := sq_exp_sub_one_div_ge_52v (div_pos (hΔ n (Fin.last 1)) hσ)
    (show |Δ n (Fin.last 1) / σ0sq * u (Fin.last 1)| ≤ M₂ by
      rw [show Δ n (Fin.last 1) / σ0sq * u (Fin.last 1) = y by rw [hy]; ring]
      exact hyb.trans (le_max_right _ _))
  have hN := norm_sq_le_52v u
  have : c' * Real.exp (-(2 * M₂)) * ‖u‖ ^ 2 ≤ c' * (((Real.exp (Δ n (Fin.castSucc 0) * u (Fin.castSucc 0)) - 1) /
      Δ n (Fin.castSucc 0)) ^ 2 + ((Real.exp (Δ n (Fin.last 1) / σ0sq * u (Fin.last 1)) - 1) /
        (Δ n (Fin.last 1) / σ0sq)) ^ 2) := by
    have h4 : Real.exp (-(2 * M₂)) * ‖u‖ ^ 2 ≤
        Real.exp (-(2 * M₂)) * (u (Fin.castSucc 0) ^ 2 + u (Fin.last 1) ^ 2) :=
      mul_le_mul_of_nonneg_left hN (Real.exp_pos _).le
    have h5 : Real.exp (-(2 * M₂)) * ‖u‖ ^ 2 ≤ ((Real.exp (Δ n (Fin.castSucc 0) * u (Fin.castSucc 0)) - 1) /
        Δ n (Fin.castSucc 0)) ^ 2 + ((Real.exp (Δ n (Fin.last 1) / σ0sq * u (Fin.last 1)) - 1) /
          (Δ n (Fin.last 1) / σ0sq)) ^ 2 := by linarith
    have := mul_le_mul_of_nonneg_left h5 hc'.le
    linarith
  refine le_trans ?_ k2
  linarith

end Scale

end MLEJets.Bridge.NoisyScaleR52v
