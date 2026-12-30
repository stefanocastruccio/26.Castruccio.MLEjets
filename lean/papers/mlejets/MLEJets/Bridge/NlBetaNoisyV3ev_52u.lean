import MLEJets.Bridge.NlBetaNoisyLocalEv_52u
import MLEJets.Bridge.NlBetaNoisyVacuous_52u

/-!
# repair: (V3) for the general family with eventual integrability (`k = 2, 4`)

* `V3ev_52u`: `V3_52m` with the integrability of `(Δm)²Π`, `(Δm)⁴Π` for large `n` only;
* **`V3ev_of_orders_52u`**: `V3_of_orders_52m` with the frequency-domain integrability asked for `k = 2, 4` and
  large `n` only (the 52m form, every `k` and every `n`, is false: `hω_52m_false_52u`). Proof as in the original.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBeta

open MeasureTheory Filter Topology Set Metric GaussianLean GaussianLean.Skeleton MLEJets.Bridge
open GaussianLean.L2Compression ProbabilityTheory
open AsymptoticStats (UnifQuadApproxOn)
open MLEJets.Bridge.P1ScoreFamily (jetΔ nc)
open scoped ENNReal Matrix
open Matrix

variable {d : ℕ}

namespace NlBetaFamily

variable {q r : ℕ} (P : NlBetaFamily q r d)
  (D2ℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ))
  (w : Fin q → EuclideanSpace ℝ (Fin d) → ℝ)
  (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (Δ : ℕ → Fin (q + 1) → ℝ)
  (hΔ : ∀ n a, 0 < Δ n a) (σ0sq : ℝ) (hσ : 0 < σ0sq) (κ Cs : ℝ)

/-- The (V3) integrals of `repG_52m` with EVENTUAL integrability (`V3_52m` asks it for every `n`, which fails for
the small `n`, see `NlBetaNoisyVacuous_52u`). -/
def V3ev_52u : Prop :=
  (∀ᶠ n in atTop, ∀ a, Integrable (fun x => (Δ n a * P.noisyEnvB_52m w L (fun n => max (2 * 2 / L n) 0) σ0sq κ n a x) ^ 2 *
      chrW ((P.repG_52m D2ℓ w L K xd Δ hΔ σ0sq hσ κ Cs).φ n) x) ((P.repG_52m D2ℓ w L K xd Δ hΔ σ0sq hσ κ Cs).ν n)) ∧
  (∀ᶠ n in atTop, ∀ a, Integrable (fun x => (Δ n a * P.noisyEnvB_52m w L (fun n => max (2 * 2 / L n) 0) σ0sq κ n a x) ^ 4 *
      chrW ((P.repG_52m D2ℓ w L K xd Δ hΔ σ0sq hσ κ Cs).φ n) x) ((P.repG_52m D2ℓ w L K xd Δ hΔ σ0sq hσ κ Cs).ν n)) ∧
  (∃ C' : ℝ, ∀ᶠ n in atTop, ∀ a, ∫ x, (Δ n a * P.noisyEnvB_52m w L (fun n => max (2 * 2 / L n) 0) σ0sq κ n a x) ^ 2 *
      chrW ((P.repG_52m D2ℓ w L K xd Δ hΔ σ0sq hσ κ Cs).φ n) x ∂(P.repG_52m D2ℓ w L K xd Δ hΔ σ0sq hσ κ Cs).ν n ≤ C') ∧
  ∀ a, Tendsto (fun n => ∫ x, (Δ n a * P.noisyEnvB_52m w L (fun n => max (2 * 2 / L n) 0) σ0sq κ n a x) ^ 4 *
      chrW ((P.repG_52m D2ℓ w L K xd Δ hΔ σ0sq hσ κ Cs).φ n) x ∂(P.repG_52m D2ℓ w L K xd Δ hΔ σ0sq hσ κ Cs).ν n)
    atTop (𝓝 0)

end NlBetaFamily

end MLEJets.NlBeta

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBeta

open MeasureTheory Filter Topology Set Metric GaussianLean GaussianLean.Skeleton MLEJets.Bridge
open GaussianLean.L2Compression GaussianLean.L2Noisy
open MLEJets.Bridge.P1ScoreFamily (jetΔ nc)

variable {d : ℕ}

namespace NlBetaFamily

variable {q r : ℕ} (P : NlBetaFamily q r d)
  (D2ℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ))
  (w : Fin q → EuclideanSpace ℝ (Fin d) → ℝ)
  (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (Δ : ℕ → Fin (q + 1) → ℝ)
  (hΔ : ∀ n a, 0 < Δ n a) (σ0sq : ℝ) (hσ : 0 < σ0sq) (κ Cs : ℝ)

/-- **(V3) from the frequency-domain orders, integrability for `k = 2, 4` and large `n` only** (`V3_of_orders_52m`). -/
theorem V3ev_of_orders_52u {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D)
    (hxD : ∀ n j, xd n j ∈ D) (hwm : ∀ j, Measurable (w j)) (hw0 : ∀ j ω, 0 ≤ w j ω)
    (hω : ∀ C₀ : ℝ, 0 ≤ C₀ →
      (∀ᶠ n in atTop, ∀ a, Integrable (fun ω => P.envF_52m w L (fun n => max (2 * 2 / L n) 0) n a ω ^ 2 *
        min C₀ ((K n : ℝ) * P.f0 ω / σ0sq)) ∧ Integrable (fun ω => P.envF_52m w L (fun n => max (2 * 2 / L n) 0) n a ω ^ 4 *
        min C₀ ((K n : ℝ) * P.f0 ω / σ0sq))) ∧
      (∃ C' : ℝ, ∀ᶠ n in atTop, ∀ a, Δ n a ^ 2 * ∫ ω, P.envF_52m w L (fun n => max (2 * 2 / L n) 0) n a ω ^ 2 *
        min C₀ ((K n : ℝ) * P.f0 ω / σ0sq) ≤ C') ∧
      (∀ a, Tendsto (fun n => Δ n a ^ 4 * ∫ ω, P.envF_52m w L (fun n => max (2 * 2 / L n) 0) n a ω ^ 4 *
        min C₀ ((K n : ℝ) * P.f0 ω / σ0sq)) atTop (𝓝 0)))
    {Cnz : ℝ} (hnz : (∀ᶠ n in atTop, Δ n (Fin.last q) ^ 2 * (K n : ℝ) ≤ Cnz) ∧
      Tendsto (fun n => Δ n (Fin.last q)) atTop (𝓝 0)) :
    P.V3ev_52u D2ℓ w L K xd Δ hΔ σ0sq hσ κ Cs := by
  set b : ℕ → ℝ := fun n => max (2 * 2 / L n) 0 with hb
  set Rg := P.repG_52m D2ℓ w L K xd Δ hΔ σ0sq hσ κ Cs
  have hb0 : ∀ n, 0 ≤ b n := fun n => le_max_right _ _
  have hF0 : ∀ n a ω, 0 ≤ P.envF_52m w L b n a ω := fun n a ω => by
    unfold envF_52m; split_ifs
    · exact le_rfl
    · exact mul_nonneg (P.menvC_nonneg w hw0 L n _ ω) (by positivity)
  have hN0 : ∀ a, 0 ≤ envN_52m (q := q) σ0sq κ a := fun a => by
    unfold envN_52m; split_ifs
    · exact div_nonneg (Real.exp_pos _).le hσ.le
    · exact le_rfl
  have hFm : ∀ n a, Measurable (P.envF_52m w L b n a) := fun n a => by
    unfold envF_52m
    by_cases h : a = Fin.last q
    · simp only [h, dite_true]; exact measurable_const
    · simp only [h, dite_false]
      exact (P.measurable_menvC w hwm L n _).mul ((measurable_const.add measurable_norm).pow_const _)
  obtain ⟨C₁, hC₁, hch⟩ := P.noisyRepM_chrW_le L K xd Δ hΔ σ0sq hσ (P.noisyDrB_52m L Δ σ0sq)
    (P.noisyD2rB_52m D2ℓ L Δ σ0sq) (fun n a z => Cs * (Δ n a * P.noisyEnvB_52m w L b σ0sq κ n a z)) hD hxD
  obtain ⟨C₀, hC₀, hI⟩ := P.noisyRepM_integral_pow_le L K xd Δ hΔ σ0sq hσ (P.noisyDrB_52m L Δ σ0sq)
    (P.noisyD2rB_52m D2ℓ L Δ σ0sq) (fun n a z => Cs * (Δ n a * P.noisyEnvB_52m w L b σ0sq κ n a z)) hD hxD
  obtain ⟨hint₁, -, -⟩ := hω C₁ hC₁
  obtain ⟨hint₀, ⟨C', hC'⟩, hL4⟩ := hω C₀ hC₀
  -- integrability of `(Δm)^kΠ`
  have hintk : ∀ (k : ℕ) n a, Integrable (fun ω => P.envF_52m w L b n a ω ^ k *
      min C₁ ((K n : ℝ) * P.f0 ω / σ0sq)) → Integrable (fun x => (Δ n a * P.noisyEnvB_52m w L b σ0sq κ n a x) ^ k *
      chrW (Rg.φ n) x) (Rg.ν n) := by
    intro k n a hik
    rw [P.noisyEnvB_eq_52m w L σ0sq κ b n a]
    have hG : Integrable (Sum.elim (fun p : EuclideanSpace ℝ (Fin d) × Fin 2 =>
        Δ n a ^ k * (P.envF_52m w L b n a p.1 ^ k * min C₁ ((K n : ℝ) * P.f0 p.1 / σ0sq)))
        (fun _ : ℕ => (Δ n a * envN_52m (q := q) σ0sq κ a) ^ k)) (noisyMeasN volume (K n)) :=
      integrable_sumMeas (L2CosSin.integrable_csMeas (hik.const_mul _) (hik.const_mul _))
        (integrable_natMeas _)
    refine hG.mono' ((((Measurable.sumElim ((hFm n a).comp measurable_fst) measurable_const).const_mul
      (Δ n a)).pow_const k).aestronglyMeasurable.mul (integrable_chrW (Rg.ortho n)).aestronglyMeasurable)
      (ae_of_all _ fun z => ?_)
    have hc0 := chrW_nonneg (Rg.φ n) z
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hc0]
    cases z with
    | inl p =>
      simp only [Sum.elim_inl]
      have hx : 0 ≤ Δ n a * P.envF_52m w L b n a p.1 := mul_nonneg (hΔ n a).le (hF0 n a p.1)
      rw [abs_of_nonneg (pow_nonneg hx k), mul_pow, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (((hch n).1 p).trans le_rfl)
        (pow_nonneg (hF0 n a p.1) k)) (pow_nonneg (hΔ n a).le k)
    | inr j =>
      simp only [Sum.elim_inr]
      have hx : 0 ≤ Δ n a * envN_52m (q := q) σ0sq κ a := mul_nonneg (hΔ n a).le (hN0 a)
      rw [abs_of_nonneg (pow_nonneg hx k)]
      exact mul_le_of_le_one_right (pow_nonneg hx k) ((hch n).2 j)
  -- the bound of `noisyRepM_integral_pow_le`
  have hbd : ∀ (k : ℕ) n a, Integrable (fun ω => P.envF_52m w L b n a ω ^ k *
      min C₀ ((K n : ℝ) * P.f0 ω / σ0sq)) → ∫ x, (Δ n a * P.noisyEnvB_52m w L b σ0sq κ n a x) ^ k * chrW (Rg.φ n) x ∂Rg.ν n ≤
      2 * (Δ n a ^ k * ∫ ω, P.envF_52m w L b n a ω ^ k * min C₀ ((K n : ℝ) * P.f0 ω / σ0sq)) +
        Δ n a ^ k * envN_52m (q := q) σ0sq κ a ^ k * (K n : ℝ) := by
    intro k n a hik
    rw [P.noisyEnvB_eq_52m w L σ0sq κ b n a]
    exact hI n k (Δ n a) (P.envF_52m w L b n a) (envN_52m (q := q) σ0sq κ a) (hΔ n a).le (hF0 n a) (hN0 a)
      hik
  have hE : ∀ a, envN_52m (q := q) σ0sq κ a ≤ Real.exp κ / σ0sq := fun a => by
    unfold envN_52m; split_ifs
    · exact le_rfl
    · exact div_nonneg (Real.exp_pos _).le hσ.le
  set e := Real.exp κ / σ0sq with he
  have he0 : 0 ≤ e := div_nonneg (Real.exp_pos _).le hσ.le
  -- the noise terms: `Δₐ^k c_a^k K_n`, nonzero only for the noise coordinate
  have hnoise_eq : ∀ (k : ℕ), 0 < k → ∀ n a, Δ n a ^ k * envN_52m (q := q) σ0sq κ a ^ k * (K n : ℝ) =
      if a = Fin.last q then Δ n (Fin.last q) ^ k * e ^ k * (K n : ℝ) else 0 := by
    intro k hk n a
    unfold envN_52m
    split_ifs with h
    · rw [h]
    · rw [zero_pow hk.ne', mul_zero, zero_mul]
  refine ⟨hint₁.mono fun n hn a => hintk 2 n a (hn a).1, hint₁.mono fun n hn a => hintk 4 n a (hn a).2,
    ⟨2 * C' + e ^ 2 * Cnz, ?_⟩, fun a => ?_⟩
  · filter_upwards [hC', hnz.1, hint₀] with n hn hnz' hi0 a
    refine (hbd 2 n a (hi0 a).1).trans ?_
    rw [hnoise_eq 2 two_pos n a]
    have h1 : 2 * (Δ n a ^ 2 * ∫ ω, P.envF_52m w L b n a ω ^ 2 * min C₀ ((K n : ℝ) * P.f0 ω / σ0sq)) ≤ 2 * C' :=
      by linarith [hn a]
    split_ifs
    · have h2 : Δ n (Fin.last q) ^ 2 * e ^ 2 * (K n : ℝ) ≤ e ^ 2 * Cnz := by
        have := mul_le_mul_of_nonneg_left hnz' (sq_nonneg e)
        linarith
      linarith
    · have : 0 ≤ e ^ 2 * Cnz := by
        have hC0 : 0 ≤ Cnz := le_trans (mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _)) hnz'
        positivity
      linarith
  · have hpos : ∀ n, 0 ≤ ∫ x, (Δ n a * P.noisyEnvB_52m w L b σ0sq κ n a x) ^ 4 * chrW (Rg.φ n) x ∂Rg.ν n :=
      fun n => integral_nonneg fun x => mul_nonneg (by
        have : 0 ≤ Δ n a * P.noisyEnvB_52m w L b σ0sq κ n a x :=
          mul_nonneg (hΔ n a).le (P.noisyEnvB_nonneg_52m w L σ0sq hσ b κ hw0 hb0 n a x)
        positivity) (chrW_nonneg _ _)
    have hnz4 : Tendsto (fun n => Δ n (Fin.last q) ^ 4 * e ^ 4 * (K n : ℝ)) atTop (𝓝 0) := by
      have h2 : Tendsto (fun n => Δ n (Fin.last q) ^ 2 * (e ^ 4 * Cnz)) atTop (𝓝 0) := by
        simpa using ((hnz.2.pow 2).mul_const (e ^ 4 * Cnz))
      refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_ h2
      filter_upwards [hnz.1] with n hn
      have : Δ n (Fin.last q) ^ 4 * e ^ 4 * (K n : ℝ) =
          Δ n (Fin.last q) ^ 2 * e ^ 4 * (Δ n (Fin.last q) ^ 2 * (K n : ℝ)) := by ring
      rw [this]
      have h0 : 0 ≤ Δ n (Fin.last q) ^ 2 * e ^ 4 := by positivity
      calc Δ n (Fin.last q) ^ 2 * e ^ 4 * (Δ n (Fin.last q) ^ 2 * (K n : ℝ))
          ≤ Δ n (Fin.last q) ^ 2 * e ^ 4 * Cnz := mul_le_mul_of_nonneg_left hn h0
        _ = Δ n (Fin.last q) ^ 2 * (e ^ 4 * Cnz) := by ring
    have hup : Tendsto (fun n => 2 * (Δ n a ^ 4 * ∫ ω, P.envF_52m w L b n a ω ^ 4 *
        min C₀ ((K n : ℝ) * P.f0 ω / σ0sq)) + (if a = Fin.last q then Δ n (Fin.last q) ^ 4 * e ^ 4 * (K n : ℝ)
          else 0)) atTop (𝓝 0) := by
      have h1 := (hL4 a).const_mul 2
      split_ifs
      · simpa using h1.add hnz4
      · simpa using h1
    refine squeeze_zero' (Eventually.of_forall hpos) (hint₀.mono fun n hi0 => ?_) hup
    refine (hbd 4 n a (hi0 a).2).trans (le_of_eq ?_)
    rw [hnoise_eq 4 (by norm_num) n a]

end NlBetaFamily

end MLEJets.NlBeta
