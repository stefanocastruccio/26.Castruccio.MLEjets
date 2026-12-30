import MLEJets.Bridge.RemlAffKContig_53j
import MLEJets.Bridge.NlBetaNoisyLocalEv_52u

/-!
# `cor:reml` clause F: admissibility of the profile term `Dpr` on the near part `× H` (53j)

Paper: `supp/tool_lik.tex` l.357–361 (the profile term `D_n`: `|∂_{u_a}D_n| ≤ C r₀ σ(∂_{u_a}R_{u,η}) → 0`
uniformly in `|u| ≤ T`, `η ∈ H`, by (F2)).

The representations `affL2RepNat`/`affRepK_53f` carry the symbol derivative of the truth `η₀` only
(`affDrE` uses `λ₀ = log(a(η₀)+|ω|²)`). Here the symbol derivative is made `η`-dependent:

* `affCR_53j η`: the factor `f_{ϑ₀,η}/f_{ϑ₀,η₀} ⊕ 1`; **`affRep_r_eq_53j`**: the symbol of the representation based at
  `η₀` is `c_η(R^η + 1) − 1`, `R^η` the symbol of the family rebased at `η` (same norming);
* `affDrH_53j`, `affD2rH_53j`: `c_η·affDrE(λ_η)`, `c_η·affD2rE(λ_η)` (the true `u`-derivatives at `η`);
* `lamA_sub_le_53j`, `affE_le_53j`, **`affEnv_le_53j`**: `|λ_η − λ₀| ≤ |a(η)−a(η₀)|/min(a(η),a(η₀))` and the
  envelope at `η` is `≤ e^{κC_a}(envelope at η₀ + [b = β]·C_a·(τ-envelope at η₀))`;
* **`affRepH_ept_53j`**: (E) of the `η`-dependent representation at `(n,u,η)` (`affRep_V2K` of the family rebased at
  `η`, transported by `affRep_r_eq_53j`);
* **`affK_dadm_H_53j`**: `Dpr` is eventually admissible on the near part `× H` for any compact `H ∋ η₀` on which
  `a` is continuous (`MeanData.dAdm_Dpr_ev_L4` with the `η`-dependent representation: (F1) from the Loewner bracket,
  (E) by `affRepH_ept_53j`, (F2) by `hF2_of_L4_ev_52u` from the `L⁴` envelope bound, `Δ_β ≲ Δ_τ` from the orders of
  the natural norming).

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBetaW

open MLEJets.NlBeta
open MeasureTheory Filter Topology Set GaussianLean GaussianLean.Skeleton MLEJets.Bridge GaussianLean.L2Compression
open GaussianLean.Skeleton.LK MLEJets.MeanE
open scoped ENNReal Matrix

variable {d : ℕ} {r : ℕ} (a : P2Vec r → ℝ) {βm β0 : ℝ} (ha : ∀ η, 0 < a η) (hdm : (d : ℝ) < 2 * βm)
  (hmβ : βm < β0) (Wq : WPar βm β0) (τ0 : ℝ) (η0 : P2Vec r)

/-- The factor `f_{ϑ₀,η}/f_{ϑ₀,η₀}` on the field part, `1` on the noise atoms. -/
def affCR_53j (η : P2Vec r) : (EuclideanSpace ℝ (Fin d) × Fin 2) ⊕ ℕ → ℝ :=
  Sum.elim (fun p => (linkNlBeta a Wq.data ha hdm hmβ τ0 η).f0 p.1 /
    (linkNlBeta a Wq.data ha hdm hmβ τ0 η0).f0 p.1) fun _ => 1

/-- **The symbol based at `η₀` from the symbol of the family rebased at `η`** (same norming `Δ`):
`r(u,η) = c_η(r^η(u,η) + 1) − 1`. -/
theorem affRep_r_eq_53j (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (Δ : ℕ → Fin (2 + 1) → ℝ) (hΔ : ∀ n a, 0 < Δ n a) (σ0sq : ℝ) (hσ : 0 < σ0sq)
    (D1 D1' : ℕ → (Fin (2 + 1) → ℝ) → P2Vec r → (EuclideanSpace ℝ (Fin d) × Fin 2) ⊕ ℕ → ((Fin (2 + 1) → ℝ) →L[ℝ] ℝ))
    (D2 D2' : ℕ → Fin (2 + 1) → (Fin (2 + 1) → ℝ) → P2Vec r → (EuclideanSpace ℝ (Fin d) × Fin 2) ⊕ ℕ → ((Fin (2 + 1) → ℝ) →L[ℝ] ℝ))
    (M M' : ℕ → Fin (2 + 1) → (EuclideanSpace ℝ (Fin d) × Fin 2) ⊕ ℕ → ℝ) (η : P2Vec r) (n : ℕ)
    (v : Fin (2 + 1) → ℝ) (z : (EuclideanSpace ℝ (Fin d) × Fin 2) ⊕ ℕ) :
    ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).noisyRepM L K xd Δ hΔ σ0sq hσ D1 D2 M).r n v η z =
      affCR_53j a ha hdm hmβ Wq τ0 η0 η z *
        (((linkNlBeta a Wq.data ha hdm hmβ τ0 η).noisyRepM L K xd Δ hΔ σ0sq hσ D1' D2' M').r n v η z + 1) - 1 := by
  cases z with
  | inl p =>
    show Real.exp ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).ℓ ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).cpt L Δ n (WithLp.toLp 2 v)) η p.1) /
        (linkNlBeta a Wq.data ha hdm hmβ τ0 η0).f0 p.1 - 1 =
      (linkNlBeta a Wq.data ha hdm hmβ τ0 η).f0 p.1 / (linkNlBeta a Wq.data ha hdm hmβ τ0 η0).f0 p.1 *
        (Real.exp ((linkNlBeta a Wq.data ha hdm hmβ τ0 η).ℓ ((linkNlBeta a Wq.data ha hdm hmβ τ0 η).cpt L Δ n (WithLp.toLp 2 v)) η p.1) /
          (linkNlBeta a Wq.data ha hdm hmβ τ0 η).f0 p.1 - 1 + 1) - 1
    have h1 : (0 : ℝ) < (linkNlBeta a Wq.data ha hdm hmβ τ0 η).f0 p.1 := Real.exp_pos _
    have h2 : (0 : ℝ) < (linkNlBeta a Wq.data ha hdm hmβ τ0 η0).f0 p.1 := Real.exp_pos _
    have e : (linkNlBeta a Wq.data ha hdm hmβ τ0 η).cpt L Δ n (WithLp.toLp 2 v) =
      (linkNlBeta a Wq.data ha hdm hmβ τ0 η0).cpt L Δ n (WithLp.toLp 2 v) := rfl
    have e2 : (linkNlBeta a Wq.data ha hdm hmβ τ0 η).ℓ = (linkNlBeta a Wq.data ha hdm hmβ τ0 η0).ℓ := rfl
    rw [e, e2]
    field_simp
    ring
  | inr j =>
    show ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).noisyCov L K xd Δ hΔ σ0sq hσ).nv n (WithLp.toLp 2 v) / ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).noisyCov L K xd Δ hΔ σ0sq hσ).σ0sq - 1 =
      1 * (((linkNlBeta a Wq.data ha hdm hmβ τ0 η).noisyCov L K xd Δ hΔ σ0sq hσ).nv n (WithLp.toLp 2 v) / ((linkNlBeta a Wq.data ha hdm hmβ τ0 η).noisyCov L K xd Δ hΔ σ0sq hσ).σ0sq - 1 + 1) - 1
    have e : ((linkNlBeta a Wq.data ha hdm hmβ τ0 η).noisyCov L K xd Δ hΔ σ0sq hσ).nv n (WithLp.toLp 2 v) / ((linkNlBeta a Wq.data ha hdm hmβ τ0 η).noisyCov L K xd Δ hΔ σ0sq hσ).σ0sq = ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).noisyCov L K xd Δ hΔ σ0sq hσ).nv n (WithLp.toLp 2 v) / ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).noisyCov L K xd Δ hΔ σ0sq hσ).σ0sq := rfl
    rw [e]; ring

include ha in
/-- `|λ_η − λ₀| ≤ |a(η) − a(η₀)|/min(a(η), a(η₀))`, `λ_η(ω) = log(a(η) + |ω|²)`. -/
lemma lamA_sub_le_53j (η : P2Vec r) (ω : EuclideanSpace ℝ (Fin d)) :
    |lamA a η ω - lamA a η0 ω| ≤ |a η - a η0| / min (a η) (a η0) := by
  unfold lamA
  have hu : 0 < a η + ‖ω‖ ^ 2 := by have := ha η; positivity
  have hv : 0 < a η0 + ‖ω‖ ^ 2 := by have := ha η0; positivity
  refine (abs_log_sub_log_le_div_min hu hv).trans ?_
  have e : a η + ‖ω‖ ^ 2 - (a η0 + ‖ω‖ ^ 2) = a η - a η0 := by ring
  rw [e]
  refine div_le_div_of_nonneg_left (abs_nonneg _) (lt_min (ha η) (ha η0)) ?_
  exact le_min ((min_le_left _ _).trans (by nlinarith [sq_nonneg ‖ω‖]))
    ((min_le_right _ _).trans (by nlinarith [sq_nonneg ‖ω‖]))

/-- `E_η ≤ e^{εₙC_a}E_{η₀}` when `|λ_η − λ₀| ≤ C_a`. -/
lemma affE_le_53j {η : P2Vec r} {εn : ℕ → ℝ} (hε : ∀ n, 0 ≤ εn n) {Ca : ℝ}
    (hC : ∀ ω : EuclideanSpace ℝ (Fin d), |lamA a η ω - lamA a η0 ω| ≤ Ca) (n : ℕ) (ω : EuclideanSpace ℝ (Fin d)) :
    affE a η εn n ω ≤ Real.exp (εn n * Ca) * affE a η0 εn n ω := by
  unfold affE
  have h1 : |lamA a η ω| ≤ |lamA a η0 ω| + Ca := by
    have := abs_sub_abs_le_abs_sub (lamA a η ω) (lamA a η0 ω)
    linarith [hC ω]
  have h2 : εn n * |lamA a η ω| ≤ εn n * Ca + εn n * |lamA a η0 ω| := by
    nlinarith [mul_le_mul_of_nonneg_left h1 (hε n)]
  calc Real.exp 2 * Real.exp (εn n * |lamA a η ω|) ≤ Real.exp 2 * Real.exp (εn n * Ca + εn n * |lamA a η0 ω|) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h2) (Real.exp_pos _).le
    _ = Real.exp (εn n * Ca) * (Real.exp 2 * Real.exp (εn n * |lamA a η0 ω|)) := by
        rw [Real.exp_add]; ring

/-- **The envelope at `η` from the envelope at `η₀`**: `affEnv_η ≤ e^{εₙC_a}(affEnv_{η₀} + [b = β]·C_a·affEnv_{η₀,τ})`. -/
lemma affEnv_le_53j {η : P2Vec r} (L : ℕ → ℝ) (σ0sq : ℝ) (hσ : 0 < σ0sq) {εn : ℕ → ℝ} (hε : ∀ n, 0 ≤ εn n)
    {Ca : ℝ} (hCa : 0 ≤ Ca)
    (hC : ∀ ω : EuclideanSpace ℝ (Fin d), |lamA a η ω - lamA a η0 ω| ≤ Ca) (n : ℕ) (b : Fin (2 + 1))
    (z : (EuclideanSpace ℝ (Fin d) × Fin 2) ⊕ ℕ) :
    affEnv a η L σ0sq εn n b z ≤ Real.exp (εn n * Ca) * (affEnv a η0 L σ0sq εn n b z +
      (if b = 1 then Ca * affEnv a η0 L σ0sq εn n 0 z else 0)) := by
  have hex : 1 ≤ Real.exp (εn n * Ca) := Real.one_le_exp (mul_nonneg (hε n) hCa)
  cases z with
  | inl p =>
    show affFieldEnv a η L εn n b p.1 ≤ Real.exp (εn n * Ca) * (affFieldEnv a η0 L εn n b p.1 +
      (if b = 1 then Ca * affFieldEnv a η0 L εn n 0 p.1 else 0))
    have hE := affE_le_53j a η0 hε hC n p.1
    have hE0 := one_le_affE a η0 εn hε n p.1
    have hEη := one_le_affE a η εn hε n p.1
    fin_cases b
    · simp only [affFieldEnv, Fin.zero_eta, ite_true, show ((0 : Fin (2 + 1)) = 1) = False from by decide,
        ite_false, add_zero]
      exact hE
    · simp only [affFieldEnv, Fin.mk_one, show ((1 : Fin (2 + 1)) = 0) = False from by decide, ite_false, ite_true]
      have h1 : |2 * L n - lamA a η p.1| ≤ |2 * L n - lamA a η0 p.1| + Ca := by
        have := abs_sub_le (2 * L n) (lamA a η0 p.1) (lamA a η p.1)
        have h2 := hC p.1
        rw [abs_sub_comm (lamA a η0 p.1)] at this
        linarith
      calc affE a η εn n p.1 * |2 * L n - lamA a η p.1|
          ≤ (Real.exp (εn n * Ca) * affE a η0 εn n p.1) * (|2 * L n - lamA a η0 p.1| + Ca) :=
            mul_le_mul hE h1 (abs_nonneg _) (by positivity)
        _ = Real.exp (εn n * Ca) * (affE a η0 εn n p.1 * |2 * L n - lamA a η0 p.1| +
              Ca * affE a η0 εn n p.1) := by ring
    · simp only [affFieldEnv]
      simp only [show ((⟨2, by norm_num⟩ : Fin (2 + 1)) = 0) = False from by decide,
        show ((⟨2, by norm_num⟩ : Fin (2 + 1)) = 1) = False from by decide, ite_false, add_zero, mul_zero, le_refl]
  | inr j =>
    show affNoiseEnv σ0sq b ≤ Real.exp (εn n * Ca) * (affNoiseEnv σ0sq b +
      (if b = 1 then Ca * affNoiseEnv σ0sq 0 else 0))
    have h0 : affNoiseEnv σ0sq 0 = 0 := by simp [affNoiseEnv]
    have hn : 0 ≤ affNoiseEnv σ0sq b := by
      unfold affNoiseEnv; split_ifs
      · positivity
      · exact le_rfl
    rw [h0, mul_zero, ite_self, add_zero]
    nlinarith

/-- **The `η`-dependent symbol derivative** `c_η·affDrE(λ_η)` (the true `u`-derivative of the symbol at `η`). -/
def affDrH_53j (L : ℕ → ℝ) (Δ : ℕ → Fin (2 + 1) → ℝ) (σ0sq : ℝ) (n : ℕ) (u : Fin (2 + 1) → ℝ) (η : P2Vec r) :
    (EuclideanSpace ℝ (Fin d) × Fin 2) ⊕ ℕ → ((Fin (2 + 1) → ℝ) →L[ℝ] ℝ) :=
  fun z => affCR_53j a ha hdm hmβ Wq τ0 η0 η z • affDrE a η L Δ σ0sq n u η z

/-- The `η`-dependent second symbol derivative `c_η·affD2rE(λ_η)`. -/
def affD2rH_53j (L : ℕ → ℝ) (Δ : ℕ → Fin (2 + 1) → ℝ) (σ0sq : ℝ) (n : ℕ) (b : Fin (2 + 1)) (u : Fin (2 + 1) → ℝ)
    (η : P2Vec r) : (EuclideanSpace ℝ (Fin d) × Fin 2) ⊕ ℕ → ((Fin (2 + 1) → ℝ) →L[ℝ] ℝ) :=
  fun z => affCR_53j a ha hdm hmβ Wq τ0 η0 η z • affD2rE a η L Δ σ0sq n b u η z

set_option maxHeartbeats 1000000 in
/-- **(E) of the `η`-dependent representation at `(n,u,η)`** for `u ∈ affUK` (`affRep_V2K` of the family rebased
at `η`, transported by `affRep_r_eq_53j`), with any envelope `MH ≥ K_r·e^s·Δ·affEnv_η`, `0 ≤ c_η ≤ K_r`. -/
theorem affRepH_ept_53j (s : ℝ) (hs : 0 ≤ s) (L : ℕ → ℝ) (K : ℕ → ℕ)
    (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (Δ : ℕ → Fin (2 + 1) → ℝ) (hΔ : ∀ n a, 0 < Δ n a) (σ0sq : ℝ) (hσ : 0 < σ0sq)
    (MH : ℕ → Fin (2 + 1) → (EuclideanSpace ℝ (Fin d) × Fin 2) ⊕ ℕ → ℝ) (εn : ℕ → ℝ)
    (hε0 : ∀ n, 0 ≤ εn n) (n : ℕ) (hεh : εn n < Wq.h) (η : P2Vec r) {Kr : ℝ} (hKr : 1 ≤ Kr)
    (hcR : ∀ z, 0 ≤ affCR_53j a ha hdm hmβ Wq τ0 η0 η z ∧ affCR_53j a ha hdm hmβ Wq τ0 η0 η z ≤ Kr)
    (hM : ∀ b z, Kr * (Real.exp s * (Δ n b * affEnv a η L σ0sq εn n b z)) ≤ MH n b z)
    (u : Fin (2 + 1) → ℝ) (hu : u ∈ affUK L Δ σ0sq s εn n) :
    ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).noisyRepM L K xd Δ hΔ σ0sq hσ
      (affDrH_53j a ha hdm hmβ Wq τ0 η0 L Δ σ0sq) (affD2rH_53j a ha hdm hmβ Wq τ0 η0 L Δ σ0sq) MH).Ept n u η := by
  intro z
  obtain ⟨h1, h2, h3, h4⟩ := affRep_V2K a ha hdm hmβ Wq τ0 η s hs L K xd Δ hΔ σ0sq hσ (fun _ _ _ => 0) εn hε0 n
    hεh u hu z
  set c := affCR_53j a ha hdm hmβ Wq τ0 η0 η z with hc
  obtain ⟨hc0, hcK⟩ := hcR z
  have hes : 1 ≤ Real.exp s := Real.one_le_exp hs
  have hX : ∀ b, 0 ≤ Δ n b * affEnv a η L σ0sq εn n b z := fun b =>
    mul_nonneg (hΔ n b).le (affEnv_nonneg a η L σ0sq hσ εn hε0 n b z)
  have hr : (fun v => ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).noisyRepM L K xd Δ hΔ σ0sq hσ
      (affDrH_53j a ha hdm hmβ Wq τ0 η0 L Δ σ0sq) (affD2rH_53j a ha hdm hmβ Wq τ0 η0 L Δ σ0sq) MH).r n v η z) =
      fun v => c * (((linkNlBeta a Wq.data ha hdm hmβ τ0 η).noisyRepM L K xd Δ hΔ σ0sq hσ
        (affDrE a η L Δ σ0sq) (affD2rE a η L Δ σ0sq) (fun _ _ _ => 0)).r n v η z + 1) - 1 :=
    funext fun v => affRep_r_eq_53j a ha hdm hmβ Wq τ0 η0 L K xd Δ hΔ σ0sq hσ _ _ _ _ _ _ η n v z
  refine ⟨?_, fun b => ?_, fun b => ?_, fun b b' => ?_⟩
  · rw [hr]
    exact ((h1.add_const 1).const_mul c).sub_const 1
  · have e : (fun v => ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).noisyRepM L K xd Δ hΔ σ0sq hσ
        (affDrH_53j a ha hdm hmβ Wq τ0 η0 L Δ σ0sq) (affD2rH_53j a ha hdm hmβ Wq τ0 η0 L Δ σ0sq) MH).Dr n v η z
          (Pi.single b 1)) = fun v => c * (affDrE a η L Δ σ0sq n v η z (Pi.single b 1)) := rfl
    rw [e]
    exact (h2 b).const_mul c
  · show |c * affDrE a η L Δ σ0sq n u η z (Pi.single b 1)| ≤ MH n b z
    rw [abs_mul, abs_of_nonneg hc0]
    have h := h3 b
    calc c * |affDrE a η L Δ σ0sq n u η z (Pi.single b 1)| ≤ Kr * (Real.exp s * (Δ n b * affEnv a η L σ0sq εn n b z)) :=
          mul_le_mul hcK h (abs_nonneg _) (by linarith)
      _ ≤ MH n b z := hM b z
  · show |c * affD2rE a η L Δ σ0sq n b u η z (Pi.single b' 1)| ≤ MH n b z * MH n b' z
    rw [abs_mul, abs_of_nonneg hc0]
    have h := h4 b b'
    have hb := hM b z
    have hb' := hM b' z
    have hXb := hX b
    have hXb' := hX b'
    have hp : 0 ≤ Kr * (Real.exp s * (Δ n b * affEnv a η L σ0sq εn n b z)) := by positivity
    have hp' : 0 ≤ Kr * (Real.exp s * (Δ n b' * affEnv a η L σ0sq εn n b' z)) := by positivity
    calc c * |affD2rE a η L Δ σ0sq n b u η z (Pi.single b' 1)|
        ≤ Kr * (Real.exp s * ((Δ n b * affEnv a η L σ0sq εn n b z) * (Δ n b' * affEnv a η L σ0sq εn n b' z))) :=
          mul_le_mul hcK h (abs_nonneg _) (by linarith)
      _ ≤ (Kr * (Real.exp s * (Δ n b * affEnv a η L σ0sq εn n b z))) *
            (Kr * (Real.exp s * (Δ n b' * affEnv a η L σ0sq εn n b' z))) := by
          have : 0 ≤ (Δ n b * affEnv a η L σ0sq εn n b z) * (Δ n b' * affEnv a η L σ0sq εn n b' z) :=
            mul_nonneg hXb hXb'
          have hk1 : 1 ≤ Kr * Real.exp s := by nlinarith
          have hk : Kr * Real.exp s ≤ (Kr * Real.exp s) * (Kr * Real.exp s) := by nlinarith
          have := mul_le_mul_of_nonneg_right hk this
          calc Kr * (Real.exp s * ((Δ n b * affEnv a η L σ0sq εn n b z) * (Δ n b' * affEnv a η L σ0sq εn n b' z)))
              = (Kr * Real.exp s) * ((Δ n b * affEnv a η L σ0sq εn n b z) * (Δ n b' * affEnv a η L σ0sq εn n b' z)) := by ring
            _ ≤ ((Kr * Real.exp s) * (Kr * Real.exp s)) * ((Δ n b * affEnv a η L σ0sq εn n b z) * (Δ n b' * affEnv a η L σ0sq εn n b' z)) := this
            _ = _ := by ring
      _ ≤ MH n b z * MH n b' z := mul_le_mul hb hb' hp' (hp.trans hb)

/-- `(K·max(x,y))ᵏΠ ≤ Kᵏ(xᵏΠ + yᵏΠ)` for nonnegative reals. -/
lemma maxpow_le_53j {x y Kc w : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hK : 0 ≤ Kc) (hw : 0 ≤ w) (k : ℕ) :
    (Kc * max x y) ^ k * w ≤ Kc ^ k * (x ^ k * w + y ^ k * w) := by
  rw [mul_pow]
  have h : max x y ^ k ≤ x ^ k + y ^ k := by
    rcases le_total x y with h | h
    · rw [max_eq_right h]; have := pow_nonneg hx k; linarith
    · rw [max_eq_left h]; have := pow_nonneg hy k; linarith
  have hk := pow_nonneg hK k
  calc Kc ^ k * max x y ^ k * w ≤ Kc ^ k * (x ^ k + y ^ k) * w :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h hk) hw
    _ = _ := by ring

/-- Integrability and the integral bound for `(K·max(f,g))ᵏΠ`. -/
lemma int_maxpow_53j {X : Type*} [MeasurableSpace X] {ν : Measure X} {f g w : X → ℝ}
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) (hw : ∀ x, 0 ≤ w x)
    (hfm : AEStronglyMeasurable f ν) (hgm : AEStronglyMeasurable g ν) (hwm : AEStronglyMeasurable w ν)
    {Kc : ℝ} (hK : 0 ≤ Kc) (k : ℕ)
    (hfi : Integrable (fun x => f x ^ k * w x) ν) (hgi : Integrable (fun x => g x ^ k * w x) ν) :
    Integrable (fun x => (Kc * max (f x) (g x)) ^ k * w x) ν ∧
      ∫ x, (Kc * max (f x) (g x)) ^ k * w x ∂ν ≤
        Kc ^ k * (∫ x, f x ^ k * w x ∂ν + ∫ x, g x ^ k * w x ∂ν) := by
  have hb := (hfi.add hgi).const_mul (Kc ^ k)
  have hm : AEStronglyMeasurable (fun x => (Kc * max (f x) (g x)) ^ k * w x) ν :=
    ((aestronglyMeasurable_const.mul (hfm.sup hgm)).pow k).mul hwm
  have hI : Integrable (fun x => (Kc * max (f x) (g x)) ^ k * w x) ν :=
    hb.mono' hm (ae_of_all _ fun x => by
      have h0 : 0 ≤ (Kc * max (f x) (g x)) ^ k * w x := by
        have := hf x; have := hg x; have := hw x; positivity
      rw [Real.norm_eq_abs, abs_of_nonneg h0]
      exact maxpow_le_53j (hf x) (hg x) hK (hw x) k)
  refine ⟨hI, ?_⟩
  rw [← integral_add hfi hgi, ← integral_const_mul]
  exact integral_mono hI hb fun x => maxpow_le_53j (hf x) (hg x) hK (hw x) k

set_option maxHeartbeats 8000000 in
/-- **The profile term `Dpr` is eventually admissible on the near part `× H`** (`H` compact, `η₀ ∈ H`, `a`
continuous on `H`; any `d`; `s` large as in `affK_dadm_fix0_53f`). -/
theorem affK_dadm_H_53j (s : ℝ) (hs : 0 ≤ s) (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ)
    (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (hL : ∀ n, L n = Lsc β0 (K n))
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hDi : (interior D).Nonempty)
    (hxD : ∀ n j, xd n j ∈ D)
    (hx : ∀ n, Function.Injective (xd n)) (A0 : P2Atoms (2 + 1) r K) (hK : Tendsto K atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D, ∃ i, dist (xd n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))))
    (w : ℝ → ℝ) (Cn : ℝ)
    (Θr : Set (Fin 3 → ℝ)) {tlo thi blo bhi slo shi : ℝ} (hslo : 0 < slo)
    (hΘr : ∀ v ∈ Θr, tlo ≤ v 0 ∧ v 0 ≤ thi ∧ -blo ≤ v 1 ∧ v 1 ≤ bhi ∧ slo ≤ v 2 ∧ v 2 ≤ shi)
    (hΘ0 : Θr ∈ 𝓝 ![0, 0, σ0sq])
    (hsτ : max |tlo| |thi| + 4 + 6 ≤ s)
    (hsσ : (σ0sq * (|Real.log (slo / σ0sq)| + |Real.log (shi / σ0sq)|) + 1) / σ0sq ≤ s + 1)
    {H : Set (P2Vec r)} (hHc : IsCompact H) (hη0 : η0 ∈ H) (haH : ContinuousOn a H)
    {r₀ : ℕ} {k : ℕ → ℕ} (X : ∀ n, Matrix (Fin (K n)) (Fin r₀) ℝ) (hX : ∀ n, Function.Injective (X n).mulVec)
    (Ac : ∀ n, Matrix (Fin (K n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = K n)
    {Dm : MeanData K (2 + 1) (P2Vec r) r₀}
    (hDm : Dm = meanDataOfSpan (affCovK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn) X hX Ac hspan hk) :
    ∃ D' : ℕ → (Fin (2 + 1) → ℝ) → P2Vec r → ℝ, DAdm D' (fun n => {u : Fin (2 + 1) → ℝ | WithLp.toLp 2 u ∈
        P2near (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn) 1 L 2
          (fun n => {v : P2Vec (2 + 1) |
            rawV ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) σ0sq L n v.ofLp ∈ Θr}) n})
        H ∧ ∀ᶠ n in atTop, D' n = Dm.Dpr n := by
  subst hDm
  set M := affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn
  set P := linkNlBeta a Wq.data ha hdm hmβ τ0 η0
  set Δ := P.natΔ L K xd σ0sq
  have hΔ := P.natΔ_pos L K xd σ0sq
  have hβ0 : 0 < β0 := by
    have h1 := P.dim_lt
    have : (0 : ℝ) < d := by exact_mod_cast hd
    have e : P.β0 = β0 := rfl
    rw [e] at h1; linarith
  have hdlt : (d : ℝ) < 2 * β0 := by have := P.dim_lt; simpa [P, linkNlBeta] using this
  have hLt := affNat_L_tendsto hd L K hL hK hβ0
  set εb := (2 * β0 - (d : ℝ)) / 16 with hεbdef
  have hεb : 0 < εb := by simp only [εb]; linarith
  set κ := affKap Δ L εb with hκdef
  have hκ0 : ∀ n, 0 ≤ κ n := fun n => affKap_nonneg Δ L hεb.le n
  have hh : 0 < Wq.h := by (have := Wq.pos; have := Wq.lt; linarith)
  set Bv : Fin (2 + 1) → ℝ := ![max |tlo| |thi| + 4, max blo bhi + 1,
      σ0sq * (|Real.log (slo / σ0sq)| + |Real.log (shi / σ0sq)|) + 1] with hBv
  set 𝒰 : ℕ → Set (Fin (2 + 1) → ℝ) := fun n => {u | WithLp.toLp 2 u ∈ P2near M 1 L 4 (P2box Δ Bv) n} with h𝒰
  set Un : ℕ → Set (Fin (2 + 1) → ℝ) := fun n => {u : Fin (2 + 1) → ℝ | WithLp.toLp 2 u ∈
      P2near M 1 L 2 (fun n => {v : P2Vec (2 + 1) | rawV Δ σ0sq L n v.ofLp ∈ Θr}) n} with hUn
  -- bounds on `a` over `H`
  obtain ⟨alo, ahi, halo, hah, haB⟩ := exists_a_bounds a ha hHc ⟨η0, hη0⟩ haH
  set Ca := ahi / alo with hCadef
  have hCa0 : 0 ≤ Ca := div_nonneg (halo.le.trans hah) halo.le
  have hlam : ∀ η ∈ H, ∀ ω : EuclideanSpace ℝ (Fin d), |lamA a η ω - lamA a η0 ω| ≤ Ca := by
    intro η hη ω
    refine (lamA_sub_le_53j a ha η0 η ω).trans ?_
    obtain ⟨h1, h2⟩ := haB η hη
    obtain ⟨h3, h4⟩ := haB η0 hη0
    have hm : alo ≤ min (a η) (a η0) := le_min h1 h3
    have hab : |a η - a η0| ≤ ahi := by rw [abs_le]; constructor <;> linarith
    calc |a η - a η0| / min (a η) (a η0) ≤ ahi / min (a η) (a η0) :=
          div_le_div_of_nonneg_right hab (lt_min (ha η) (ha η0)).le
      _ ≤ ahi / alo := div_le_div_of_nonneg_left (halo.le.trans hah) halo hm
  -- the factor `c_η`
  set Kr := max 1 (Real.exp (|β0| * Ca)) with hKrdef
  have hKr : 1 ≤ Kr := le_max_left _ _
  have hcR : ∀ η ∈ H, ∀ z, 0 ≤ affCR_53j a ha hdm hmβ Wq τ0 η0 η z ∧
      affCR_53j a ha hdm hmβ Wq τ0 η0 η z ≤ Kr := by
    intro η hη z
    cases z with
    | inl p =>
      have e : affCR_53j a ha hdm hmβ Wq τ0 η0 η (Sum.inl p) =
          Real.exp (-(β0 * (lamA a η p.1 - lamA a η0 p.1))) := by
        show Real.exp (linkEll a Wq.data ![τ0, β0] η p.1) / Real.exp (linkEll a Wq.data ![τ0, β0] η0 p.1) = _
        rw [← Real.exp_sub]
        congr 1
        simp only [linkEll, Matrix.cons_val_zero, Matrix.cons_val_one, Wq.data.self, lamA]
        ring
      rw [e]
      refine ⟨(Real.exp_pos _).le, le_trans (Real.exp_le_exp.2 ?_) (le_max_right _ _)⟩
      have h1 := hlam η hη p.1
      have h2 : |β0 * (lamA a η p.1 - lamA a η0 p.1)| ≤ |β0| * Ca := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
      linarith [neg_abs_le (β0 * (lamA a η p.1 - lamA a η0 p.1)), le_abs_self (β0 * (lamA a η p.1 - lamA a η0 p.1)),
        neg_le_abs (β0 * (lamA a η p.1 - lamA a η0 p.1))]
    | inr j => exact ⟨zero_le_one, hKr⟩
  -- `Δ_β ≤ C_Δ Δ_τ`
  obtain ⟨⟨c₁, C₁, hc₁, hord⟩, hlog⟩ := linkNlBeta_natΔ_orders a Wq.data ha hdm hmβ τ0 η0 hd L K xd σ0sq hσ hL hD
    hDi hxD hx A0 hK hfill
  set CΔ := max 1 (C₁ / c₁) with hCΔdef
  have hCΔ1 : 1 ≤ CΔ := le_max_left _ _
  have hΔ10 : ∀ᶠ n in atTop, Δ n 1 ≤ CΔ * Δ n 0 := by
    filter_upwards [hord] with n hn
    have h0lo : c₁ ≤ Δ n 0 ^ 2 * noiseFreq β0 (K n) ^ d := (hn 0).1
    have h1hi : Δ n 1 ^ 2 * noiseFreq β0 (K n) ^ d ≤ C₁ := (hn 1).2
    set N := noiseFreq β0 (K n) ^ d
    have hx0 := hΔ n 0
    have hx1 := hΔ n 1
    have hN : 0 < N := by
      by_contra hN'
      have hN : N ≤ 0 := not_lt.1 hN'
      have : Δ n 0 ^ 2 * N ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hN
      linarith
    have hCc : C₁ ≤ CΔ * c₁ := by
      have : C₁ / c₁ ≤ CΔ := le_max_right _ _
      rwa [div_le_iff₀ hc₁] at this
    by_contra hlt'
    have hlt : CΔ * Δ n 0 < Δ n 1 := not_le.1 hlt'
    have h2 : (CΔ * Δ n 0) ^ 2 < Δ n 1 ^ 2 := by
      have : 0 ≤ CΔ * Δ n 0 := by positivity
      nlinarith
    have h3 : CΔ * Δ n 0 ^ 2 ≤ (CΔ * Δ n 0) ^ 2 := by nlinarith [sq_nonneg (Δ n 0)]
    have h4 : CΔ * (Δ n 0 ^ 2 * N) < Δ n 1 ^ 2 * N := by nlinarith
    nlinarith
  -- envelopes
  set Me0 : ℕ → Fin (2 + 1) → (EuclideanSpace ℝ (Fin d) × Fin 2) ⊕ ℕ → ℝ :=
    fun n b z => Real.exp s * (Δ n b * affEnv a η0 L σ0sq κ n b z) with hMe0def
  have hMe0 : ∀ n b z, 0 ≤ Me0 n b z := fun n b z =>
    mul_nonneg (Real.exp_pos _).le (mul_nonneg (hΔ n b).le (affEnv_nonneg a η0 L σ0sq hσ κ hκ0 n b z))
  set Kc := Kr * Real.exp (εb * Ca) * (1 + Ca * CΔ) with hKcdef
  have hKc : 0 ≤ Kc := by positivity
  set MH : ℕ → Fin (2 + 1) → (EuclideanSpace ℝ (Fin d) × Fin 2) ⊕ ℕ → ℝ :=
    fun n b z => Kc * max (Me0 n b z) (Me0 n 0 z) with hMHdef
  have hMH0 : ∀ n b z, 0 ≤ MH n b z := fun n b z => mul_nonneg hKc ((hMe0 n b z).trans (le_max_left _ _))
  have hM : ∀ᶠ n in atTop, ∀ η ∈ H, ∀ b z,
      Kr * (Real.exp s * (Δ n b * affEnv a η L σ0sq κ n b z)) ≤ MH n b z := by
    filter_upwards [hΔ10] with n hn η hη b z
    have h1 := affEnv_le_53j a η0 L σ0sq hσ hκ0 hCa0 (hlam η hη) n b z
    have hexp : Real.exp (κ n * Ca) ≤ Real.exp (εb * Ca) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (affKap_le Δ L εb n) hCa0)
    have hA0 := affEnv_nonneg a η0 L σ0sq hσ κ hκ0 n b z
    have hA00 := affEnv_nonneg a η0 L σ0sq hσ κ hκ0 n 0 z
    set Xb := Δ n b * affEnv a η0 L σ0sq κ n b z with hXb
    set Y0 := Δ n 0 * affEnv a η0 L σ0sq κ n 0 z with hY0
    have hXb0 : 0 ≤ Xb := mul_nonneg (hΔ n b).le hA0
    have hY00 : 0 ≤ Y0 := mul_nonneg (hΔ n 0).le hA00
    have hkey : Δ n b * (affEnv a η0 L σ0sq κ n b z +
        (if b = 1 then Ca * affEnv a η0 L σ0sq κ n 0 z else 0)) ≤ (1 + Ca * CΔ) * max Xb Y0 := by
      have hmX : Xb ≤ max Xb Y0 := le_max_left _ _
      have hmY : Y0 ≤ max Xb Y0 := le_max_right _ _
      have hCC : 0 ≤ Ca * CΔ := by positivity
      split_ifs with hb
      · subst hb
        have h2 : Δ n 1 * affEnv a η0 L σ0sq κ n 0 z ≤ CΔ * Y0 := by
          rw [hY0, ← mul_assoc]; exact mul_le_mul_of_nonneg_right hn hA00
        have e : Δ n 1 * (affEnv a η0 L σ0sq κ n 1 z + Ca * affEnv a η0 L σ0sq κ n 0 z) =
            Xb + Ca * (Δ n 1 * affEnv a η0 L σ0sq κ n 0 z) := by rw [hXb]; ring
        rw [e]
        have h3 : Ca * (Δ n 1 * affEnv a η0 L σ0sq κ n 0 z) ≤ Ca * CΔ * max Xb Y0 := by
          calc Ca * (Δ n 1 * affEnv a η0 L σ0sq κ n 0 z) ≤ Ca * (CΔ * Y0) := mul_le_mul_of_nonneg_left h2 hCa0
            _ ≤ Ca * (CΔ * max Xb Y0) := by gcongr
            _ = Ca * CΔ * max Xb Y0 := by ring
        nlinarith
      · rw [add_zero]
        have := mul_nonneg hCC ((hXb0).trans hmX)
        nlinarith
    have hDb := mul_le_mul_of_nonneg_left h1 (hΔ n b).le
    have hpos : 0 ≤ affEnv a η0 L σ0sq κ n b z +
        (if b = 1 then Ca * affEnv a η0 L σ0sq κ n 0 z else 0) := by
      split_ifs
      · have := mul_nonneg hCa0 hA00; linarith
      · linarith
    have hmax : max (Me0 n b z) (Me0 n 0 z) = Real.exp s * max Xb Y0 :=
      (mul_max_of_nonneg _ _ (Real.exp_pos _).le).symm
    show Kr * (Real.exp s * (Δ n b * affEnv a η L σ0sq κ n b z)) ≤ Kc * max (Me0 n b z) (Me0 n 0 z)
    rw [hmax, hKcdef]
    have hes := (Real.exp_pos s).le
    have hee := (Real.exp_pos (εb * Ca)).le
    have hKr0 : 0 ≤ Kr := by linarith
    calc Kr * (Real.exp s * (Δ n b * affEnv a η L σ0sq κ n b z))
        ≤ Kr * (Real.exp s * (Δ n b * (Real.exp (κ n * Ca) * (affEnv a η0 L σ0sq κ n b z +
            (if b = 1 then Ca * affEnv a η0 L σ0sq κ n 0 z else 0))))) := by gcongr
      _ = Kr * (Real.exp s * (Real.exp (κ n * Ca) * (Δ n b * (affEnv a η0 L σ0sq κ n b z +
            (if b = 1 then Ca * affEnv a η0 L σ0sq κ n 0 z else 0))))) := by ring
      _ ≤ Kr * (Real.exp s * (Real.exp (εb * Ca) * ((1 + Ca * CΔ) * max Xb Y0))) := by
          gcongr
          · exact mul_nonneg (hΔ n b).le hpos
      _ = Kr * Real.exp (εb * Ca) * (1 + Ca * CΔ) * (Real.exp s * max Xb Y0) := by ring
  -- the `η`-dependent representation
  set R := P.noisyRepM L K xd Δ hΔ σ0sq hσ (affDrH_53j a ha hdm hmβ Wq τ0 η0 L Δ σ0sq)
    (affD2rH_53j a ha hdm hmβ Wq τ0 η0 L Δ σ0sq) MH with hRdef
  set R0 := affRepK_53f a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ with hR0def
  have hW : R.WhitensCov (affCovK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).Sig
      (P.noisyBase L K xd Δ (P.natΔ_pos L K xd σ0sq) σ0sq hσ).W :=
    P.noisyRepM_whitens L K xd Δ _ σ0sq hσ _ _ _
  -- (F1) on `𝒰 × H` from the bracket
  obtain ⟨cb, Cb, hcb, hbr⟩ := affModelK_bracket_near4H_52j a ha hdm hmβ Wq τ0 η0 s hd L K xd σ0sq hσ hL hK A0 w Cn
    Bv halo hah haB
  have hspec : R.SpecOn 𝒰 H cb Cb :=
    R53f.specOn_of_bracket_53f hW (hbr.mono fun n hn u hu η hη x => hn u hu η hη x)
  -- (E) on `𝒰 × H`
  have hNT : Tendsto (fun n => noiseFreq β0 (K n)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity)).comp (tendsto_natCast_atTop_atTop.comp hK)
  have hlogT : ∀ᶠ n in atTop, 1 ≤ Real.log (noiseFreq β0 (K n)) :=
    (Real.tendsto_log_atTop.comp hNT).eventually_ge_atTop 1
  have hΔ1 : Tendsto (fun n => Δ n 1) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun n => (hΔ n _).le) ?_ (hlog 1)
    filter_upwards [hlogT] with n hn
    have := hΔ n 1
    have e : (Fin.castSucc (1 : Fin 2) : Fin (2 + 1)) = 1 := rfl
    rw [e]
    nlinarith
  have hsq : Tendsto (fun n => Real.sqrt (Δ n 1)) atTop (𝓝 0) := by simpa using hΔ1.sqrt
  have h8 : Tendsto (fun n => 8 / L n) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using hLt.inv_tendsto_atTop.const_mul 8
  have hmax : Tendsto (fun n => max (Real.sqrt (Δ n 1)) (8 / L n)) atTop (𝓝 0) := by
    simpa using hsq.max h8
  have hE : R.HE 𝒰 H := by
    filter_upwards [hM, hmax.eventually (gt_mem_nhds hh), h8.eventually (gt_mem_nhds hεb),
      hLt.eventually_gt_atTop 0] with n hMn hmx h8n hLn u hu η hη
    have hu0 : |Δ n 0 * u 0| ≤ Bv 0 := hu.1 0
    have hu2 : |Δ n 2 * u 2| ≤ Bv 2 := hu.1 2
    have hu1 : |Δ n 1 * u 1| < 4 / L n := hu.2
    have h48 : 4 / L n ≤ 8 / L n := div_le_div_of_nonneg_right (by norm_num) hLn.le
    have hκ : 4 / L n ≤ κ n := le_min (h48.trans (le_max_right _ _)) (h48.trans h8n.le)
    have hκh : κ n < Wq.h := (min_le_left _ _).trans_lt hmx
    have hb1 : |2 * L n * Δ n 1 * u 1| ≤ 8 := by
      have e : |2 * L n * Δ n 1 * u 1| = 2 * L n * |Δ n 1 * u 1| := by
        rw [mul_assoc (2 * L n), abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * L n)]
      rw [e]
      have := (lt_div_iff₀ hLn).1 hu1
      nlinarith
    have huK : u ∈ affUK L Δ σ0sq s κ n := by
      refine ⟨?_, hu1.le.trans hκ, ?_⟩
      · show |Δ n 0 * u 0| + |2 * L n * Δ n 1 * u 1| ≤ s + 2
        have : Bv 0 = max |tlo| |thi| + 4 := rfl
        linarith
      · show |Δ n 2 / σ0sq * u 2| ≤ s + 1
        have e : Δ n 2 / σ0sq * u 2 = Δ n 2 * u 2 / σ0sq := by ring
        rw [e, abs_div, abs_of_pos hσ]
        have : Bv 2 = σ0sq * (|Real.log (slo / σ0sq)| + |Real.log (shi / σ0sq)|) + 1 := rfl
        calc |Δ n 2 * u 2| / σ0sq ≤ Bv 2 / σ0sq := div_le_div_of_nonneg_right hu2 hσ.le
          _ ≤ s + 1 := by rw [this]; exact hsσ
    exact affRepH_ept_53j a ha hdm hmβ Wq τ0 η0 s hs L K xd Δ hΔ σ0sq hσ MH κ hκ0 n hκh η hKr (hcR η hη)
      (hMn η hη) u huK
  -- balls and the near part
  have hU : ∀ᶠ n in atTop, Un n ⊆ 𝒰 n := by
    filter_upwards [hLt.eventually_gt_atTop 0] with n hLn u hu
    refine ⟨fun b => rawV_near_box hσ hslo hΘr n u hu.1 hu.2 b, ?_⟩
    have h2 : |Δ n 1 * u 1| < 2 / L n := hu.2
    have h24 : 2 / L n ≤ 4 / L n := div_le_div_of_nonneg_right (by norm_num) hLn.le
    exact lt_of_lt_of_le h2 h24
  have hball : ∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : Fin (2 + 1) → ℝ) T ⊆ 𝒰 n := fun T => by
    filter_upwards [rawNear_ball_53f a ha hdm hmβ Wq τ0 η0 s hd L K xd σ0sq hσ hL hD hDi hxD hx A0 hK hfill w Cn Θr
      hΘ0 T, hU] with n h1 h2
    exact h1.trans h2
  -- measurability
  have hrm : ∀ n u η, AEStronglyMeasurable (R.r n u η) (R.ν n) := fun n u η => by
    refine (measurable_fun_sum ?_ measurable_const).aestronglyMeasurable
    exact ((((Real.measurable_exp.comp (P.meas _ _)).div (Real.measurable_exp.comp (P.meas _ _))).sub_const
      1).comp measurable_fst)
  have hcRm : ∀ η, Measurable (affCR_53j a ha hdm hmβ Wq τ0 η0 η (d := d)) := fun η =>
    Measurable.sumElim (((linkNlBeta a Wq.data ha hdm hmβ τ0 η).f0_meas.div P.f0_meas).comp measurable_fst)
      measurable_const
  have hdm' : ∀ n b u η, AEStronglyMeasurable (R.dr n b u η) (R.ν n) := fun n b u η =>
    ((hcRm η).mul (measurable_affDr a η L Δ σ0sq n u η b)).aestronglyMeasurable
  have hchr : ∀ n, AEStronglyMeasurable (chrW (R.φ n)) (R.ν n) := fun n => aestronglyMeasurable_chrW (R.ortho n)
  have hMe0m : ∀ n b, AEStronglyMeasurable (Me0 n b) (R.ν n) := fun n b =>
    (((measurable_affEnv a η0 L σ0sq κ n b).const_mul (Δ n b)).const_mul (Real.exp s)).aestronglyMeasurable
  -- envelope integrals
  have hI0 : ∀ᶠ n in atTop, R0.EnvInt n :=
    L2Rep.envInt_of_regL4 (affL2RepK_regL4 a ha hdm hmβ Wq τ0 η0 s L K xd Δ (P.natΔ_pos L K xd σ0sq) σ0sq hσ hD
      hxD κ hκ0 (fun n => affKap_le Δ L _ n))
  have hIk : ∀ n, R0.EnvInt n → ∀ b (k : ℕ), (k = 2 ∨ k = 4) →
      Integrable (fun x => MH n b x ^ k * chrW (R.φ n) x) (R.ν n) ∧
      ∫ x, MH n b x ^ k * chrW (R.φ n) x ∂R.ν n ≤ Kc ^ k * (∫ x, Me0 n b x ^ k * chrW (R.φ n) x ∂R.ν n +
        ∫ x, Me0 n 0 x ^ k * chrW (R.φ n) x ∂R.ν n) := by
    intro n hn b k hk
    have i1 : Integrable (fun x => Me0 n b x ^ k * chrW (R.φ n) x) (R.ν n) := by
      rcases hk with rfl | rfl
      · exact (hn.2 b).1
      · exact (hn.2 b).2
    have i2 : Integrable (fun x => Me0 n 0 x ^ k * chrW (R.φ n) x) (R.ν n) := by
      rcases hk with rfl | rfl
      · exact (hn.2 0).1
      · exact (hn.2 0).2
    exact int_maxpow_53j (hMe0 n b) (hMe0 n 0) (chrW_nonneg _) (hMe0m n b) (hMe0m n 0) (hchr n) hKc k i1 i2
  have hEI : ∀ᶠ n in atTop, R.EnvInt n := by
    filter_upwards [hI0] with n hn
    exact ⟨fun b => aestronglyMeasurable_const.mul ((hMe0m n b).sup (hMe0m n 0)),
      fun b => ⟨(hIk n hn b 2 (Or.inl rfl)).1, (hIk n hn b 4 (Or.inr rfl)).1⟩⟩
  -- (F2) on `H`
  have hF4 := (affRepK_localM_nat a ha hdm hmβ Wq τ0 η0 s hs hd L K xd σ0sq hσ hL hD hDi hxD hx A0 hK hfill).2.1
  have hΔMH : ∀ n b x, Δ n b * (MH n b x / Δ n b) = MH n b x := fun n b x => mul_div_cancel₀ _ (hΔ n b).ne'
  have hF2 : R.HF2 H := by
    refine R.hF2_of_L4_ev_52u (𝒰 := 𝒰) hball (fun n b u η _ => hdm' n b u η) (Δ := Δ)
      (mₑ := fun n b x => MH n b x / Δ n b) (Cb := 1) zero_le_one
      (fun n b x => by rw [hΔMH]; exact hMH0 n b x) (fun n b => ?_) ?_ ?_ ?_
    · have e : (fun x => Δ n b * (MH n b x / Δ n b)) = MH n b := funext fun x => hΔMH n b x
      rw [e]
      exact aestronglyMeasurable_const.mul ((hMe0m n b).sup (hMe0m n 0))
    · filter_upwards [hE] with n hn u hu η hη b x
      rw [hΔMH, one_mul]
      exact (hn u hu η hη x).2.2.1 b
    · filter_upwards [hI0] with n hn b
      have e : (fun x => (Δ n b * (MH n b x / Δ n b)) ^ 4 * chrW (R.φ n) x) =
          fun x => MH n b x ^ 4 * chrW (R.φ n) x := funext fun x => by rw [hΔMH]
      rw [e]
      exact (hIk n hn b 4 (Or.inr rfl)).1
    · intro b
      have e : (fun n => ∫ x, (Δ n b * (MH n b x / Δ n b)) ^ 4 * chrW (R.φ n) x ∂R.ν n) =
          fun n => ∫ x, MH n b x ^ 4 * chrW (R.φ n) x ∂R.ν n :=
        funext fun n => by simp_rw [hΔMH]
      rw [e]
      have hlim := ((hF4.2.2.1 b).add (hF4.2.2.1 0)).const_mul (Kc ^ 4)
      rw [add_zero, mul_zero] at hlim
      refine squeeze_zero' (Eventually.of_forall fun n => integral_nonneg fun x =>
        mul_nonneg (pow_nonneg (hMH0 n b x) 4) (chrW_nonneg _ x)) ?_ hlim
      filter_upwards [hI0] with n hn
      exact (hIk n hn b 4 (Or.inr rfl)).2
  -- `r(0,η)` is bounded
  have hr0 : ∀ᶠ n in atTop, ∀ η ∈ H, Integrable (fun x => |R.r n 0 η x| * chrW (R.φ n) x) (R.ν n) := by
    refine Eventually.of_forall fun n η hη => ?_
    have hbd : ∀ z, |R.r n 0 η z| ≤ Kr + 1 := fun z => by
      have e := affRep_r_eq_53j a ha hdm hmβ Wq τ0 η0 L K xd Δ hΔ σ0sq hσ
        (affDrH_53j a ha hdm hmβ Wq τ0 η0 L Δ σ0sq) (affDrE a η L Δ σ0sq)
        (affD2rH_53j a ha hdm hmβ Wq τ0 η0 L Δ σ0sq) (affD2rE a η L Δ σ0sq) MH (fun _ _ _ => 0) η n 0 z
      have h0 : ((linkNlBeta a Wq.data ha hdm hmβ τ0 η).noisyRepM L K xd Δ hΔ σ0sq hσ (affDrE a η L Δ σ0sq)
          (affD2rE a η L Δ σ0sq) (fun _ _ _ => 0)).r n 0 η z = 0 :=
        ((linkNlBeta a Wq.data ha hdm hmβ τ0 η).noisyRepM L K xd Δ hΔ σ0sq hσ (affDrE a η L Δ σ0sq)
          (affD2rE a η L Δ σ0sq) (fun _ _ _ => 0)).r_zero n z
      rw [e, h0, zero_add, mul_one]
      obtain ⟨h1, h2⟩ := hcR η hη z
      rw [abs_le]; constructor <;> linarith
    refine ((integrable_chrW (R.ortho n)).const_mul (Kr + 1)).mono' ((hrm n 0 η).norm.mul (hchr n))
      (ae_of_all _ fun x => ?_)
    have hc := chrW_nonneg (R.φ n) x
    rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_nonneg hc]
    exact mul_le_mul_of_nonneg_right (hbd x) hc
  exact (meanDataOfSpan (affCovK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn) X hX Ac hspan hk).dAdm_Dpr_ev_L4
    hW rfl hcb hspec hE hF2 hrm hdm' hEI hr0 hball hU

end MLEJets.NlBetaW
