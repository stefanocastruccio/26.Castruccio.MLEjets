import MLEJets.Bridge.L2LogEnvelope
import MLEJets.Bridge.NlBetaNoisyLocal_52m

/-!
# repair: `LocalM` with EVENTUAL integrability of the (V3) envelopes

The library lemmas `L2Rep.hF2_of_L4` / `L2Rep.localM_of_logBounds` and the 52m lemma `noisyRepB_localM_52m` ask the
integrability of `(Δₐmₐ)⁴Π` for EVERY `n`; their proofs use it only for large `n`. For the general family with the
band `bₙ = max(4/Lₙ, 0)` the envelope `(1+|ω|)^{2bₙ}` is not `L⁴(Π)` for the small `n` with `8bₙ ≥ 2β₀ − d`, so the
all-`n` form cannot be supplied (see `NlBetaNoisyVacuous_52u.lean`). Restated with eventual integrability:

* `L2Rep.hF2_of_L4_ev_52u`, **`L2Rep.localM_of_logBounds_ev_52u`**;
* **`NlBetaFamily.noisyRepB_localM_ev_52u`**.

Proofs as in the originals. No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Matrix AsymptoticStats GaussianLean.L2Compression
open scoped Matrix.Norms.L2Operator

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace L2Rep

variable {q : ℕ} {N : Type*} {m : ℕ → ℕ} {X : Type*} [MeasurableSpace X] (R : L2Rep q N m X)

/-- **(F2) from (V3)**, with the `L⁴` integrability only for large `n` (`hF2_of_L4`). -/
theorem hF2_of_L4_ev_52u {𝒰 : ℕ → Set (Fin q → ℝ)} {H : Set N} (hball : ∀ T : ℝ, ∀ᶠ n in atTop,
      Metric.closedBall (0 : Fin q → ℝ) T ⊆ 𝒰 n)
    (hdm : ∀ n a u, ∀ η ∈ H, AEStronglyMeasurable (R.dr n a u η) (R.ν n))
    {Δ : ℕ → Fin q → ℝ} {mₑ : ℕ → Fin q → X → ℝ} {Cb : ℝ} (hCb : 0 ≤ Cb)
    (hΔm : ∀ n a x, 0 ≤ Δ n a * mₑ n a x)
    (hmm : ∀ n a, AEStronglyMeasurable (fun x => Δ n a * mₑ n a x) (R.ν n))
    (hd : ∀ᶠ n in atTop, ∀ u ∈ 𝒰 n, ∀ η ∈ H, ∀ a x, |R.dr n a u η x| ≤ Cb * (Δ n a * mₑ n a x))
    (hint4 : ∀ᶠ n in atTop, ∀ a, Integrable (fun x => (Δ n a * mₑ n a x) ^ 4 * chrW (R.φ n) x) (R.ν n))
    (hL4 : ∀ a, Tendsto (fun n => ∫ x, (Δ n a * mₑ n a x) ^ 4 * chrW (R.φ n) x ∂R.ν n) atTop (𝓝 0)) :
    R.HF2 H := by
  intro T ε hε
  set δ : ℝ := ε / (2 * (Cb + 1)) with hδdef
  have hδ : 0 < δ := by positivity
  set κ : ℝ := ε * δ ^ 3 / (2 * (Cb + 1)) with hκdef
  have hκ : 0 < κ := by positivity
  have hsmall : ∀ᶠ n in atTop, ∀ a, ∫ x, (Δ n a * mₑ n a x) ^ 4 * chrW (R.φ n) x ∂R.ν n ≤ κ := by
    rw [eventually_all]; intro a; exact (hL4 a).eventually (ge_mem_nhds hκ)
  filter_upwards [hball T, hd, hsmall, hint4] with n hb hn hs hi4 u hu η hη a
  have hu' : u ∈ 𝒰 n := hb (by simpa using hu)
  set h : X → ℝ := fun x => Cb * (Δ n a * mₑ n a x) ^ 4 / δ ^ 3 with hhdef
  have hh0 : ∀ x, 0 ≤ h x := fun x => by have := hΔm n a x; positivity
  have hhi : Integrable (fun x => h x * chrW (R.φ n) x) (R.ν n) :=
    ((hi4 a).const_mul (Cb / δ ^ 3)).congr (ae_of_all _ fun x => by simp only [h]; ring)
  have hgh : ∀ x, |R.dr n a u η x| ≤ Cb * δ + h x := fun x => by
    refine (hn u hu' η hη a x).trans ?_
    have := mul_le_mul_of_nonneg_left (le_add_pow_four_div (hΔm n a x) hδ) hCb
    have e : Cb * (δ + (Δ n a * mₑ n a x) ^ 4 / δ ^ 3) = Cb * δ + h x := by simp only [h]; ring
    linarith
  have hI : ∫ x, h x * chrW (R.φ n) x ∂R.ν n = Cb / δ ^ 3 *
      ∫ x, (Δ n a * mₑ n a x) ^ 4 * chrW (R.φ n) x ∂R.ν n := by
    rw [← integral_const_mul]; congr 1; funext x; simp only [h]; ring
  refine (norm_l2Mat_le_split (R.ortho n) (hdm n a u η hη) (((hmm n a).pow 4).const_mul (Cb / δ ^ 3)
    |>.congr (ae_of_all _ fun x => by simp only [h, Pi.pow_apply]; ring)) hh0 hhi (by positivity) hgh).trans ?_
  rw [hI]
  have h1 : Cb / δ ^ 3 * ∫ x, (Δ n a * mₑ n a x) ^ 4 * chrW (R.φ n) x ∂R.ν n ≤ Cb / δ ^ 3 * κ :=
    mul_le_mul_of_nonneg_left (hs a) (by positivity)
  have h2 : Cb / δ ^ 3 * κ = Cb * ε / (2 * (Cb + 1)) := by
    rw [hκdef]; field_simp
  have h3 : Cb * δ = Cb * ε / (2 * (Cb + 1)) := by rw [hδdef]; ring
  have h4 : Cb * ε / (2 * (Cb + 1)) ≤ ε / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  linarith


/-- **`LocalM` with unbounded envelopes**, with the `L⁴` integrability only for large `n`
(`localM_of_logBounds`). -/
theorem localM_of_logBounds_ev_52u {𝒰 : ℕ → Set (Fin q → ℝ)}
    (hball : ∀ T : ℝ, ∀ᶠ n in atTop, Metric.closedBall (0 : Fin q → ℝ) T ⊆ 𝒰 n)
    {Δ : ℕ → Fin q → ℝ} {mₑ : ℕ → Fin q → X → ℝ} {Cb Cs : ℝ} (hCb : 0 ≤ Cb) (hCs : max Cb 1 ≤ Cs)
    (hM : ∀ n a x, R.M n a x = Cs * (Δ n a * mₑ n a x)) (hΔm : ∀ n a x, 0 ≤ Δ n a * mₑ n a x)
    (hmm : ∀ n a, AEStronglyMeasurable (fun x => Δ n a * mₑ n a x) (R.ν n))
    (hdm : ∀ n a u, AEStronglyMeasurable (R.dr n a u R.η₀) (R.ν n))
    (hV2 : ∀ᶠ n in atTop, ∀ u ∈ 𝒰 n, ∀ x,
      HasFDerivAt (fun v => R.r n v R.η₀ x) (R.Dr n u R.η₀ x) u ∧
      (∀ a, HasFDerivAt (fun v => R.Dr n v R.η₀ x (Pi.single a 1)) (R.D2r n a u R.η₀ x) u) ∧
      (∀ a, |R.Dr n u R.η₀ x (Pi.single a 1)| ≤ Cb * (Δ n a * mₑ n a x)) ∧
      (∀ a b, |R.D2r n a u R.η₀ x (Pi.single b 1)| ≤ Cb * ((Δ n a * mₑ n a x) * (Δ n b * mₑ n b x))))
    (hint4 : ∀ᶠ n in atTop, ∀ a, Integrable (fun x => (Δ n a * mₑ n a x) ^ 4 * chrW (R.φ n) x) (R.ν n))
    (hL2 : ∃ C' : ℝ, ∀ᶠ n in atTop, ∀ a, ∫ x, (Δ n a * mₑ n a x) ^ 2 * chrW (R.φ n) x ∂R.ν n ≤ C')
    (hL4 : ∀ a, Tendsto (fun n => ∫ x, (Δ n a * mₑ n a x) ^ 4 * chrW (R.φ n) x ∂R.ν n) atTop (𝓝 0))
    (hloc : ∀ a (A ε : ℝ), 0 < ε → ∀ᶠ n in atTop, ∀ x, R.ρ n x ≤ A → Δ n a * mₑ n a x ≤ ε) :
    R.LocalM := by
  have hV2' : ∀ᶠ n in atTop, ∀ u ∈ 𝒰 n, ∀ η ∈ ({R.η₀} : Set N), ∀ x,
      HasFDerivAt (fun v => R.r n v η x) (R.Dr n u η x) u ∧
      (∀ a, HasFDerivAt (fun v => R.Dr n v η x (Pi.single a 1)) (R.D2r n a u η x) u) ∧
      (∀ a, |R.Dr n u η x (Pi.single a 1)| ≤ Cb * (Δ n a * mₑ n a x)) ∧
      (∀ a b, |R.D2r n a u η x (Pi.single b 1)| ≤ Cb * ((Δ n a * mₑ n a x) * (Δ n b * mₑ n b x))) :=
    hV2.mono fun n hn u hu η hη x => by rw [Set.mem_singleton_iff.1 hη]; exact hn u hu x
  have hE := R.hE_of_bounds hCs hM hΔm hV2'
  refine ⟨?_, R.hF4_of_L4 (zero_le_one.trans ((le_max_right _ _).trans hCs)) hM hΔm hL2 hL4 hloc,
    fun T => ?_⟩
  · exact R.hF2_of_L4_ev_52u hball (fun n a u η hη => by rw [Set.mem_singleton_iff.1 hη]; exact hdm n a u) hCb hΔm
      hmm (hV2'.mono fun n hn u hu η hη a x => (hn u hu η hη x).2.2.1 a) hint4 hL4
  · filter_upwards [hE, hball T] with n hn hb u hu η hη
    exact hn u (hb (by simpa using hu)) η hη

end L2Rep

end MLEJets.Bridge

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBeta

open MeasureTheory Filter Topology Set Metric GaussianLean GaussianLean.Skeleton MLEJets.Bridge
open GaussianLean.L2Compression
open MLEJets.Bridge.P1ScoreFamily (jetΔ nc)

variable {d : ℕ}

namespace NlBetaFamily

variable {q r : ℕ} (P : NlBetaFamily q r d)
  (D2ℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ))
  (w : Fin q → EuclideanSpace ℝ (Fin d) → ℝ)
  (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (Δ : ℕ → Fin (q + 1) → ℝ)
  (hΔ : ∀ n a, 0 < Δ n a) (σ0sq : ℝ) (hσ : 0 < σ0sq) (b : ℕ → ℝ) (κ Cs : ℝ)

/-- **`LocalM` of the concrete noisy representation of a general `NlBetaFamily`, eventual `L⁴` integrability**
(`noisyRepB_localM_52m`) (`prop:nlbeta`(b), (V1)–(V3) of
`thm:lk-verify`, truncated case, on balls at `η₀`): from ass:F(i)–(ii) on `Θ_c × H` (`QuNearF`, `QuNearF2`,
`η₀ ∈ H`), `Θ_c ⊇ B(ϑ₀,ρ)`, the norming rates `Δₙ → 0`, `Δₙ_βLₙ → 0`, the band `bₙ → 0` with `T|Δₙ_β| ≤ bₙ`, and the
(V3) envelope integrals: `Δ²∫m²Π ≤ C` and `Δ⁴∫m⁴Π → 0`. -/
theorem noisyRepB_localM_ev_52u {Θc : Set (Fin q → ℝ)} {H : Set (P2Vec r)} {R CF BH : ℝ}
    (hN : P.QuNearF Θc H w R CF BH) (hN2 : P.QuNearF2 Θc H w CF D2ℓ) (hwm : ∀ j, Measurable (w j))
    (hb0 : ∀ n, 0 ≤ b n) (hκ : 0 < κ) (hCs : max (CsN R CF BH) 1 ≤ Cs)
    {ρ : ℝ} (hρ : 0 < ρ) (hΘρ : ball P.ϑ0 ρ ⊆ Θc)
    (hΔ0 : ∀ a, Tendsto (fun n => Δ n a) atTop (𝓝 0))
    (hβL : Tendsto (fun n => Δ n (Fin.castSucc P.iβ) * L n) atTop (𝓝 0))
    (hbΔ : ∀ T : ℝ, ∀ᶠ n in atTop, T * |Δ n (Fin.castSucc P.iβ)| ≤ b n) (hbt : Tendsto b atTop (𝓝 0))
    (hint4 : ∀ᶠ n in atTop, ∀ a, Integrable (fun x => (Δ n a * P.noisyEnvB_52m w L b σ0sq κ n a x) ^ 4 *
      chrW ((P.noisyRepB_52m D2ℓ w L K xd Δ hΔ σ0sq hσ b κ Cs).φ n) x)
      ((P.noisyRepB_52m D2ℓ w L K xd Δ hΔ σ0sq hσ b κ Cs).ν n))
    (hL2 : ∃ C' : ℝ, ∀ᶠ n in atTop, ∀ a, ∫ x, (Δ n a * P.noisyEnvB_52m w L b σ0sq κ n a x) ^ 2 *
      chrW ((P.noisyRepB_52m D2ℓ w L K xd Δ hΔ σ0sq hσ b κ Cs).φ n) x
        ∂(P.noisyRepB_52m D2ℓ w L K xd Δ hΔ σ0sq hσ b κ Cs).ν n ≤ C')
    (hL4 : ∀ a, Tendsto (fun n => ∫ x, (Δ n a * P.noisyEnvB_52m w L b σ0sq κ n a x) ^ 4 *
      chrW ((P.noisyRepB_52m D2ℓ w L K xd Δ hΔ σ0sq hσ b κ Cs).φ n) x
        ∂(P.noisyRepB_52m D2ℓ w L K xd Δ hΔ σ0sq hσ b κ Cs).ν n) atTop (𝓝 0)) :
    (P.noisyRepB_52m D2ℓ w L K xd Δ hΔ σ0sq hσ b κ Cs).LocalM := by
  set Rp := P.noisyRepB_52m D2ℓ w L K xd Δ hΔ σ0sq hσ b κ Cs
  have hCb0 : 0 ≤ CsN R CF BH := le_trans zero_le_one (le_max_right _ _)
  have hmeasEnv : ∀ n a, Measurable (P.noisyEnvB_52m w L b σ0sq κ n a) := by
    intro n a
    refine measurable_fun_sum ?_ measurable_const
    show Measurable fun p : EuclideanSpace ℝ (Fin d) × Fin 2 => if h : a = Fin.last q then (0 : ℝ) else
      P.menvC w L n (a.castPred h) p.1 * (1 + ‖p.1‖) ^ (2 * b n)
    by_cases h : a = Fin.last q
    · simp only [h, dite_true]; exact measurable_const
    · simp only [h, dite_false]
      exact ((P.measurable_menvC w hwm L n _).comp measurable_fst).mul
        (((measurable_const.add measurable_norm).pow_const _).comp measurable_fst)
  refine Rp.localM_of_logBounds_ev_52u (𝒰 := P.noisyCalU_52m L Δ σ0sq Θc b κ)
    (P.noisyRepB_balls_52m L Δ hΔ σ0sq hσ b κ hρ hΘρ hΔ0 hβL hbΔ hκ) (Cb := CsN R CF BH) hCb0 hCs
    (fun n a z => rfl)
    (fun n a z => mul_nonneg (hΔ n a).le (P.noisyEnvB_nonneg_52m w L σ0sq hσ b κ hN.w0 hb0 n a z))
    (fun n a => ((hmeasEnv n a).const_mul _).aestronglyMeasurable) ?_ ?_ hint4 hL2 hL4
    (P.noisyRepB_hloc_52m D2ℓ w L K xd Δ hΔ σ0sq hσ b κ Cs hN.w0 hN.w1 hb0 hΔ0 hβL hbt)
  · intro n a u
    refine Measurable.aestronglyMeasurable ?_
    refine measurable_fun_sum ?_ measurable_const
    · show Measurable fun p : EuclideanSpace ℝ (Fin d) × Fin 2 =>
        P.noisyDrB_52m L Δ σ0sq n u P.η0 (Sum.inl p) (Pi.single a 1)
      simp_rw [P.noisyDrB_inl_52m]
      by_cases h : a = Fin.last q
      · simp only [h, dite_true]; exact measurable_const
      · simp only [h, dite_false]
        exact (P.DrC_meas_at L (jetΔ Δ) n _ _ P.η0).comp measurable_fst
  · exact Eventually.of_forall fun n u hu z =>
      P.noisyRepB_V2full_52m D2ℓ w L K xd Δ hΔ σ0sq hσ b κ Cs hN hN2 hb0 hκ.le n u hu P.η0 hN.η0mem z

end NlBetaFamily

end MLEJets.NlBeta
