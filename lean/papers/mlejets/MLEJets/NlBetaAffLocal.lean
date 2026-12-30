import MLEJets.NlBetaAffSymb

/-!
# `prop:nlbeta`(b): `LocalM` for the affine-link Matérn representation, from scalar integral asymptotics

Paper: `supp/part2.tex`, proof of `prop:nlbeta`(b), (V2)–(V3) and (F4) for the smoothness score.
`L2Rep.localM_of_logBounds` is fed with the sharp envelope of `NlBetaAffSymb` (`affEnv`, `C_b = 1`), the integrals
of `(Δm)^kΠ` over the noisy space being bounded by `2Δ^k∫h^k min(C₀,K_nf₀/σ₀²) + Δ^kc^kK_n`
(`noisyRepM_integral_pow_le`). The remaining inputs are scalar statements on `ℝ^d`.

* `NlBetaFamily.noisyRepM_integrable_pow` (general): `(δ(h ⊕ c))^kΠ ∈ L¹(ν)` from `h^k min(C₀,K_nf₀/σ₀²) ∈ L¹`;
* `measurable_affFieldEnv`, `measurable_affDr`: measurability of the envelopes and symbol derivatives;
* **`affRep_localM`**: `LocalM` of `noisyRepM … affDrE affD2rE (Δ·affEnv)` for any norming `Δ` from
  - balls in `affU` (`hball`), `εₙ < h` eventually;
  - the field integrals: `h^k min(C₀,·) ∈ L¹` (`k ≤ 4`), `Δ²∫m² min(C₀,·) ≤ C`, `Δ⁴∫m⁴ min(C₀,·) → 0` for every `C₀ ≥ 0`;
  - the noise clause `Δₑ²K_n ≤ C_n`, `Δₑ → 0`;
  - the local sup of the field envelope on `|ω| ≤ A`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBeta

open MeasureTheory Filter Topology Set GaussianLean GaussianLean.Skeleton MLEJets.Bridge
  GaussianLean.L2Compression GaussianLean.L2Noisy

variable {d : ℕ}

namespace NlBetaFamily

variable {q r : ℕ} (P : NlBetaFamily q r d) (L : ℕ → ℝ) (K : ℕ → ℕ)
  (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
  (Δ : ℕ → Fin (q + 1) → ℝ) (hΔ : ∀ n a, 0 < Δ n a) (σ0sq : ℝ) (hσ : 0 < σ0sq)
  (DrE : ℕ → (Fin (q + 1) → ℝ) → P2Vec r → (EuclideanSpace ℝ (Fin d) × Fin 2) ⊕ ℕ → ((Fin (q + 1) → ℝ) →L[ℝ] ℝ))
  (D2rE : ℕ → Fin (q + 1) → (Fin (q + 1) → ℝ) → P2Vec r → (EuclideanSpace ℝ (Fin d) × Fin 2) ⊕ ℕ →
    ((Fin (q + 1) → ℝ) →L[ℝ] ℝ))
  (Me : ℕ → Fin (q + 1) → (EuclideanSpace ℝ (Fin d) × Fin 2) ⊕ ℕ → ℝ)

/-- **Integrability of envelope powers on the concrete representation**: `(δ(h ⊕ c))^kΠ ∈ L¹(ν)` when `h` is
measurable and `h^k min(C₀,K_nf₀/σ₀²) ∈ L¹` (`C₀` of `noisyRepM_chrW_le`). -/
theorem noisyRepM_integrable_pow {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D)
    (hxD : ∀ n j, xd n j ∈ D) : ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ n (k : ℕ) (δ : ℝ) (h : EuclideanSpace ℝ (Fin d) → ℝ) (c : ℝ),
      Measurable h → (∀ ω, 0 ≤ h ω) → 0 ≤ c →
      Integrable (fun ω => h ω ^ k * min C₀ ((K n : ℝ) * P.f0 ω / σ0sq)) →
      Integrable (fun z => (δ * Sum.elim (fun p : EuclideanSpace ℝ (Fin d) × Fin 2 => h p.1) (fun _ => c) z) ^ k *
          chrW ((P.noisyRepM L K xd Δ hΔ σ0sq hσ DrE D2rE Me).φ n) z)
        ((P.noisyRepM L K xd Δ hΔ σ0sq hσ DrE D2rE Me).ν n) := by
  obtain ⟨C₀, hC₀, hc⟩ := P.noisyRepM_chrW_le L K xd Δ hΔ σ0sq hσ DrE D2rE Me hD hxD
  refine ⟨C₀, hC₀, fun n k δ h c hm hh hc0 hint => ?_⟩
  set R := P.noisyRepM L K xd Δ hΔ σ0sq hσ DrE D2rE Me
  set G : (EuclideanSpace ℝ (Fin d) × Fin 2) ⊕ ℕ → ℝ :=
    Sum.elim (fun p => |δ| ^ k * (h p.1 ^ k * min C₀ ((K n : ℝ) * P.f0 p.1 / σ0sq))) fun _ => |δ| ^ k * c ^ k
  have hG : Integrable G (R.ν n) := by
    show Integrable G (noisyMeasN volume (K n))
    exact integrable_sumMeas (L2CosSin.integrable_csMeas (hint.const_mul _) (hint.const_mul _))
      (integrable_natMeas _)
  have hHm : Measurable (Sum.elim (fun p : EuclideanSpace ℝ (Fin d) × Fin 2 => h p.1) (fun _ : ℕ => c)) :=
    Measurable.sumElim (hm.comp measurable_fst) measurable_const
  refine hG.mono' (((hHm.const_mul δ).pow_const k).aestronglyMeasurable.mul
    (integrable_chrW (R.ortho n)).aestronglyMeasurable) (ae_of_all _ fun z => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (chrW_nonneg _ _), abs_pow, abs_mul]
  cases z with
  | inl p =>
    simp only [Sum.elim_inl, G, abs_of_nonneg (hh p.1)]
    rw [mul_pow, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ((hc n).1 p) (by have := hh p.1; positivity))
      (by positivity)
  | inr j =>
    simp only [Sum.elim_inr, G, abs_of_nonneg hc0]
    rw [mul_pow]
    calc |δ| ^ k * c ^ k * chrW (R.φ n) (Sum.inr j) ≤ |δ| ^ k * c ^ k * 1 :=
          mul_le_mul_of_nonneg_left ((hc n).2 j) (by positivity)
      _ = _ := mul_one _

end NlBetaFamily

section Aff

variable {r : ℕ} (a : P2Vec r → ℝ) {βm β0 : ℝ} (ha : ∀ η, 0 < a η) (hdm : (d : ℝ) < 2 * βm) (hmβ : βm < β0)
  (τ0 : ℝ) (η0 : P2Vec r)

lemma measurable_lamA : Measurable (lamA (d := d) a η0) :=
  Real.measurable_log.comp (measurable_const.add (measurable_norm.pow_const 2))

lemma measurable_affFieldEnv (L : ℕ → ℝ) (εn : ℕ → ℝ) (n : ℕ) (b : Fin (2 + 1)) :
    Measurable (affFieldEnv (d := d) a η0 L εn n b) := by
  have hE : Measurable (affE (d := d) a η0 εn n) :=
    measurable_const.mul (Real.measurable_exp.comp (measurable_const.mul (measurable_lamA a η0).abs))
  unfold affFieldEnv
  split_ifs
  · exact hE
  · exact hE.mul (measurable_const.sub (measurable_lamA a η0)).abs
  · exact measurable_const

lemma measurable_affEnv (L : ℕ → ℝ) (σ0sq : ℝ) (εn : ℕ → ℝ) (n : ℕ) (b : Fin (2 + 1)) :
    Measurable (affEnv (d := d) a η0 L σ0sq εn n b) :=
  Measurable.sumElim ((measurable_affFieldEnv a η0 L εn n b).comp measurable_fst) measurable_const

lemma measurable_affDr (L : ℕ → ℝ) (Δ : ℕ → Fin (2 + 1) → ℝ) (σ0sq : ℝ) (n : ℕ) (u : Fin (2 + 1) → ℝ)
    (η : P2Vec r) (b : Fin (2 + 1)) :
    Measurable fun z => affDrE (d := d) a η0 L Δ σ0sq n u η z (Pi.single b 1) := by
  have hl : Measurable fun p : EuclideanSpace ℝ (Fin d) × Fin 2 => lamA a η0 p.1 :=
    (measurable_lamA (d := d) a η0).comp measurable_fst
  have e : (fun z => affDrE (d := d) a η0 L Δ σ0sq n u η z (Pi.single b 1)) = Sum.elim
      (fun p => Real.exp (Δ n 0 * u 0 + Δ n 1 * (2 * L n - lamA a η0 p.1) * u 1) *
        (Δ n 0 * (Pi.single b (1 : ℝ) : Fin 3 → ℝ) 0 +
          Δ n 1 * (2 * L n - lamA a η0 p.1) * (Pi.single b (1 : ℝ) : Fin 3 → ℝ) 1))
      (fun _ => affDrE (d := d) a η0 L Δ σ0sq n u η (Sum.inr 0) (Pi.single b 1)) := by
    funext z
    cases z with
    | inl p => simp only [affDrE, Sum.elim_inl, linDr_apply, linGD_apply, linG]; rfl
    | inr j => rfl
  rw [e]
  exact Measurable.sumElim (by fun_prop) measurable_const

/-- **`LocalM` for the affine-link Matérn representation** (any norming `Δ`), with `M = Δ·affEnv`, from scalar
integral asymptotics of the field envelope against `min(C₀, K_nf₀/σ₀²)`, the noise clause and the local sup. -/
theorem affRep_localM (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (Δ : ℕ → Fin (2 + 1) → ℝ) (hΔ : ∀ n a, 0 < Δ n a) (σ0sq : ℝ) (hσ : 0 < σ0sq) (εn : ℕ → ℝ)
    (hε0 : ∀ n, 0 ≤ εn n) (hεh : ∀ᶠ n in atTop, εn n < (β0 - βm) / 2)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hxD : ∀ n j, xd n j ∈ D)
    (hball : ∀ T : ℝ, ∀ᶠ n in atTop, Metric.closedBall (0 : Fin (2 + 1) → ℝ) T ⊆ affU L Δ σ0sq εn n)
    (hint : ∀ C₀ : ℝ, 0 ≤ C₀ → ∀ n (b : Fin (2 + 1)) (k : ℕ), k ≤ 4 → Integrable (fun ω =>
      affFieldEnv a η0 L εn n b ω ^ k * min C₀ ((K n : ℝ) *
        (linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).f0 ω / σ0sq)))
    (hI2 : ∀ C₀ : ℝ, 0 ≤ C₀ → ∃ C : ℝ, ∀ᶠ n in atTop, ∀ b : Fin (2 + 1), Δ n b ^ 2 * ∫ ω,
      affFieldEnv a η0 L εn n b ω ^ 2 * min C₀ ((K n : ℝ) *
        (linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).f0 ω / σ0sq) ≤ C)
    (hI4 : ∀ C₀ : ℝ, 0 ≤ C₀ → ∀ b : Fin (2 + 1), Tendsto (fun n => Δ n b ^ 4 * ∫ ω,
      affFieldEnv a η0 L εn n b ω ^ 4 * min C₀ ((K n : ℝ) *
        (linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).f0 ω / σ0sq)) atTop (𝓝 0))
    {Cn : ℝ} (hnz : (∀ᶠ n in atTop, Δ n 2 ^ 2 * (K n : ℝ) ≤ Cn) ∧ Tendsto (fun n => Δ n 2) atTop (𝓝 0))
    (hloc : ∀ b (A ε : ℝ), 0 < ε → ∀ᶠ n in atTop, ∀ ω : EuclideanSpace ℝ (Fin d), ‖ω‖ ≤ A →
      Δ n b * affFieldEnv a η0 L εn n b ω ≤ ε) :
    ((linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).noisyRepM L K xd Δ hΔ σ0sq hσ
      (affDrE a η0 L Δ σ0sq) (affD2rE a η0 L Δ σ0sq)
      (fun n b z => Δ n b * affEnv a η0 L σ0sq εn n b z)).LocalM := by
  set P := linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0
  set Me : ℕ → Fin (2 + 1) → (EuclideanSpace ℝ (Fin d) × Fin 2) ⊕ ℕ → ℝ :=
    fun n b z => Δ n b * affEnv a η0 L σ0sq εn n b z
  set R := P.noisyRepM L K xd Δ hΔ σ0sq hσ (affDrE a η0 L Δ σ0sq) (affD2rE a η0 L Δ σ0sq) Me
  have hnn : ∀ n b (z : (EuclideanSpace ℝ (Fin d) × Fin 2) ⊕ ℕ), 0 ≤ Δ n b * affEnv a η0 L σ0sq εn n b z :=
    fun n b z =>
    mul_nonneg (hΔ n b).le (affEnv_nonneg a η0 L σ0sq hσ εn hε0 n b z)
  have hcnn : ∀ b : Fin (2 + 1), 0 ≤ affNoiseEnv σ0sq b := fun b => by
    unfold affNoiseEnv; split_ifs <;> positivity
  have hfnn : ∀ n b ω, 0 ≤ affFieldEnv (d := d) a η0 L εn n b ω := fun n b ω =>
    affFieldEnv_nonneg a η0 L εn hε0 n b ω
  -- the envelope in the `h ⊕ c` form
  have hform : ∀ n b (z : (EuclideanSpace ℝ (Fin d) × Fin 2) ⊕ ℕ), Δ n b * affEnv a η0 L σ0sq εn n b z = Δ n b *
      Sum.elim (fun p : EuclideanSpace ℝ (Fin d) × Fin 2 => affFieldEnv a η0 L εn n b p.1)
        (fun _ => affNoiseEnv σ0sq b) z := fun n b z => rfl
  obtain ⟨C₁, hC₁, hIp⟩ := P.noisyRepM_integral_pow_le L K xd Δ hΔ σ0sq hσ (affDrE a η0 L Δ σ0sq)
    (affD2rE a η0 L Δ σ0sq) Me hD hxD
  obtain ⟨C₂, hC₂, hL4⟩ := P.noisyRepM_hL4 L K xd Δ hΔ σ0sq hσ (affDrE a η0 L Δ σ0sq)
    (affD2rE a η0 L Δ σ0sq) Me hD hxD
  obtain ⟨C₃, hC₃, hIi⟩ := P.noisyRepM_integrable_pow L K xd Δ hΔ σ0sq hσ (affDrE a η0 L Δ σ0sq)
    (affD2rE a η0 L Δ σ0sq) Me hD hxD
  obtain ⟨C2, hC2⟩ := hI2 C₁ hC₁
  have hnoise4 : ∀ b : Fin (2 + 1), Tendsto (fun n => Δ n b ^ 4 * affNoiseEnv σ0sq b ^ 4 * (K n : ℝ)) atTop
      (𝓝 0) := by
    intro b
    by_cases hb : b = 2
    · subst hb
      have h2 : Tendsto (fun n => Δ n 2 ^ 2 * affNoiseEnv σ0sq 2 ^ 4) atTop (𝓝 0) := by
        simpa using (hnz.2.pow 2).mul_const (affNoiseEnv σ0sq 2 ^ 4)
      have h3 := h2.mul_const (max Cn 0)
      rw [zero_mul] at h3
      refine squeeze_zero' (Eventually.of_forall fun n => by have := hΔ n 2; have := hcnn 2; positivity) ?_ h3
      filter_upwards [hnz.1] with n hn
      have hc4 : 0 ≤ Δ n 2 ^ 2 * affNoiseEnv σ0sq 2 ^ 4 := by have := hcnn 2; positivity
      calc Δ n 2 ^ 4 * affNoiseEnv σ0sq 2 ^ 4 * (K n : ℝ)
          = (Δ n 2 ^ 2 * affNoiseEnv σ0sq 2 ^ 4) * (Δ n 2 ^ 2 * (K n : ℝ)) := by ring
        _ ≤ (Δ n 2 ^ 2 * affNoiseEnv σ0sq 2 ^ 4) * max Cn 0 :=
            mul_le_mul_of_nonneg_left (hn.trans (le_max_left _ _)) hc4
    · simp [affNoiseEnv, hb]
  refine R.localM_of_logBounds (𝒰 := affU L Δ σ0sq εn) hball (Δ := Δ)
    (mₑ := fun n b z => affEnv a η0 L σ0sq εn n b z) (Cb := 1) (Cs := 1) zero_le_one (by simp)
    (fun n b z => (one_mul _).symm) hnn
    (fun n b => ((measurable_affEnv a η0 L σ0sq εn n b).const_mul _).aestronglyMeasurable)
    (fun n b u => (measurable_affDr a η0 L Δ σ0sq n u R.η₀ b).aestronglyMeasurable)
    ?_ ?_ ?_ ?_ ?_
  · -- (V2)
    filter_upwards [hεh] with n hn u hu z
    exact affRep_V2 a ha hdm hmβ τ0 η0 L K xd Δ hΔ σ0sq hσ Me εn hε0 n hn u hu z
  · -- `(Δm)⁴Π ∈ L¹`
    intro n b
    simp_rw [hform]
    exact hIi n 4 (Δ n b) _ _ (measurable_affFieldEnv a η0 L εn n b) (hfnn n b) (hcnn b) (hint C₃ hC₃ n b 4 le_rfl)
  · -- `L²` bound
    refine ⟨2 * max C2 0 + (Real.exp 1 / σ0sq) ^ 2 * max Cn 0, ?_⟩
    filter_upwards [hC2, hnz.1] with n hn hk b
    simp_rw [hform]
    refine (hIp n 2 (Δ n b) _ _ (hΔ n b).le (hfnn n b) (hcnn b) (hint C₁ hC₁ n b 2 (by norm_num))).trans ?_
    refine add_le_add (mul_le_mul_of_nonneg_left ((hn b).trans (le_max_left _ _)) zero_le_two) ?_
    by_cases hb : b = 2
    · subst hb
      have e : affNoiseEnv σ0sq 2 = Real.exp 1 / σ0sq := by simp [affNoiseEnv]
      rw [e]
      calc Δ n 2 ^ 2 * (Real.exp 1 / σ0sq) ^ 2 * (K n : ℝ) = (Real.exp 1 / σ0sq) ^ 2 * (Δ n 2 ^ 2 * (K n : ℝ)) := by
            ring
        _ ≤ (Real.exp 1 / σ0sq) ^ 2 * max Cn 0 :=
            mul_le_mul_of_nonneg_left (hk.trans (le_max_left _ _)) (sq_nonneg _)
    · simp only [affNoiseEnv, hb, ite_false]
      have : 0 ≤ (Real.exp 1 / σ0sq) ^ 2 * max Cn 0 := by positivity
      simpa using this
  · -- (V3)
    intro b
    simp_rw [hform]
    exact hL4 (fun n b ω => affFieldEnv a η0 L εn n b ω) (fun n b => affNoiseEnv σ0sq b) 4 hfnn
      (fun n b => hcnn b) (fun n b => hint C₂ hC₂ n b 4 le_rfl) b (hI4 C₂ hC₂ b) (hnoise4 b)
  · -- local sup
    intro b A ε hε
    have hnz0 : ∀ᶠ n in atTop, Δ n 2 * (Real.exp 1 / σ0sq) ≤ ε := by
      have := (hnz.2.mul_const (Real.exp 1 / σ0sq)).eventually (gt_mem_nhds (a := ε) (by simpa using hε))
      exact this.mono fun n hn => hn.le
    filter_upwards [hloc b A ε hε, hnz0] with n hn hn2 z hz
    cases z with
    | inl p => exact hn p.1 hz
    | inr j =>
      show Δ n b * affNoiseEnv σ0sq b ≤ ε
      by_cases hb : b = 2
      · subst hb; simpa [affNoiseEnv] using hn2
      · simp [affNoiseEnv, hb, hε.le]

end Aff

end MLEJets.NlBeta
