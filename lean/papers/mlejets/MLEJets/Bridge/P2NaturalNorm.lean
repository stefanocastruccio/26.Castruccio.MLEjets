import MLEJets.Bridge.P2ScoreFamily

/-!
# Part 2: LAN of the noisy model with the natural norming `Δₙ = diag(Iₙ)^{-1/2}`

Paper: `sections/part2.tex` (`thm:part2`(b)), supplement `supp/part2.tex`, Section `sec:nuggetlan`:

> "`Δ_n=\diag(I_n)^{-1/2}`" … "(V3): by Lemma `lem:gdhs`(d) and Assumption `ass:infoeps`,
> `∫w_{γ_a}²dμ ≤ C∫_{|ω|≤N_n}w_{γ_a}² ≤ CΔ_{n,aa}^{-2}`, `Δ_{n,aa} → 0` as `∫_{|ω|≤N_n}w_{γ_a}² → ∞` (`γ_a ≤ d/2`),
> `Δ_{n,εε}^{-2} = I_{n,εε} ≥ cn`."

and `supp/notation.tex`, Assumption `ass:infoeps`: "For all large `n` and every jet coordinate `a`,
`I_{n,aa} ≥ c∫_{|ω|≤N_n}m_a²dω`; `I_{n,εε} ≥ cn`; …".

In the concrete model `P1ScoreFamily.noisyCov` the norming `Δ` is a parameter of the model, but the information matrix
`Iₙ` at the truth does not depend on it:
* `noisyCov_Sig_zero`, `noisyCov_dSig`: `Σₙ(0,η₀) = Σ[f₀] + σ₀²I` and `Σ'ₐ = Σ[∂_{θ_a}ℓ₀ f₀]` (jet), `Σ'ₑ = I`
  for every norming;
* `P1ScoreFamily.rawInfo`: `Iₙ = ½tr(Σ⁻¹Σ'ₐΣ⁻¹Σ'_b)`, and **`noisy_info_eq`**: the model's `Info n 0 η₀` equals it
  for every norming `Δ`.

So the paper's norming is a well-defined choice:
* `P1ScoreFamily.natΔ`: `Δₙₐ = Iₙ,ₐₐ^{-1/2}` (and `1` in the degenerate case `Iₙ,ₐₐ = 0`, which does not occur for
  large `n` under `ass:infoeps`);
* **`noisy_lan_natural`**: `thm:part2`(b), LAN at `η₀` with `Δₙ = diag(Iₙ)^{-1/2}` (eventually exactly), from the
  family's conditions, `γ_a ≤ d/2`, `Kₙ → ∞`, locations in a bounded set, and the jet part of `ass:infoeps`
  (`I_{n,aa} ≥ cJ^ε_{n,a}`). The norming conditions (V3) of `noisy_lan` are derived: `Δₙₐ²J^ε ≤ 1/c`,
  `Δₙₑ²Kₙ ≤ 4σ₀⁴` (from `I_{n,εε} ~ Kₙ/(2σ₀⁴)`, `noisy_nlnoise`, i.e. the noise part of `ass:infoeps` is a theorem),
  `Δₙ → 0` (from `J^ε → ∞`, `tendsto_integral_ball_wpow_atTop`, and `Kₙ → ∞`).

All class 1 (no `sorry`, no `axiom`).
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton Metric Module
open scoped ENNReal

variable {q r d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

namespace P1ScoreFamily

variable (P : P1ScoreFamily q (P2Vec r) d) (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
  (σ0sq : ℝ) (hσ : 0 < σ0sq)

/-- `Σₙ(0,η₀) = Σ[f₀] + σ₀²I`, independent of the norming. -/
def S0 (n : ℕ) : Matrix (Fin (K n)) (Fin (K n)) ℝ :=
  specCov volume (x n) (fun ω => Real.exp (P.ℓ P.θ0 P.η0 ω)) + σ0sq • 1

/-- The `θ_a`-derivative of the field density at the truth, `∂_{θ_a}ℓ₀ f₀` (`0` for the noise). -/
def rawDF (a : Fin (q + 1)) : E → ℝ :=
  if h : a = Fin.last q then 0 else
    fun ω => P.Dℓ P.θ0 P.η0 ω (Pi.single (a.castPred h) 1) * Real.exp (P.ℓ P.θ0 P.η0 ω)

/-- `Σ'ₐ = Σ[∂_{θ_a}ℓ₀ f₀]` for a jet coordinate, `Σ'ₑ = I`; independent of the norming. -/
def rawDS (n : ℕ) (a : Fin (q + 1)) : Matrix (Fin (K n)) (Fin (K n)) ℝ :=
  specCov volume (x n) (P.rawDF a) + (if a = Fin.last q then (1 : ℝ) else 0) • 1

/-- **The Fisher information of the noisy data at the truth**, `Iₙ,ₐ_b = ½tr(Σ⁻¹Σ'ₐΣ⁻¹Σ'_b)`. -/
def rawInfo (n : ℕ) : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ :=
  Matrix.of fun a b => ((P.S0 K x σ0sq n)⁻¹ * P.rawDS K x n a * (P.S0 K x σ0sq n)⁻¹ * P.rawDS K x n b).trace / 2

variable (Δ : ℕ → Fin (q + 1) → ℝ) (hΔ : ∀ n a, 0 < Δ n a)

lemma noisyCov_Sig_zero (n : ℕ) :
    (P.noisyCov K x Δ hΔ σ0sq hσ).Sig n 0 P.η0 = P.S0 K x σ0sq n := by
  simp only [P2CovData.Sig, S0, noisyCov]
  congr 2
  · funext ω; exact P.at_zero Δ n P.η0 ω
  · simp

lemma noisyDF_eq (n : ℕ) (a : Fin (q + 1)) :
    P.noisyDF Δ n P.η0 a = fun ω => Δ n a * P.rawDF a ω := by
  funext ω
  by_cases h : a = Fin.last q
  · simp [noisyDF, rawDF, h]
  · simp only [noisyDF, rawDF, h, dite_false]
    rw [DrE_single, p3Loc_zero, div_self (Real.exp_pos _).ne', one_mul]
    simp only [jetΔ, Fin.castSucc_castPred]
    ring

lemma noisyCov_dSig (n : ℕ) (a : Fin (q + 1)) :
    (P.noisyCov K x Δ hΔ σ0sq hσ).dSig n P.η0 a = P.rawDS K x n a := by
  have hΔa := (hΔ n a).ne'
  simp only [P2CovData.dSig, rawDS]
  show (Δ n a)⁻¹ • (specCov volume (x n) (P.noisyDF Δ n P.η0 a) +
    (if a = Fin.last q then Δ n (Fin.last q) else 0) • 1) = _
  rw [P.noisyDF_eq Δ n a, specCov_const_mul, smul_add, smul_smul, inv_mul_cancel₀ hΔa, one_smul, smul_smul]
  congr 2
  split_ifs with h
  · subst h; exact inv_mul_cancel₀ hΔa
  · simp

/-- **The information of the noisy model does not depend on the norming**: `Info n 0 η₀ = Iₙ` for every `Δ`. -/
theorem noisy_info_eq (A : P2Atoms (q + 1) r K) (n : ℕ) :
    ((P.noisyCov K x Δ hΔ σ0sq hσ).toModel A).Info n 0 ((P.noisyCov K x Δ hΔ σ0sq hσ).toModel A).η0 =
      P.rawInfo K x σ0sq n := by
  rw [((P.noisyCov K x Δ hΔ σ0sq hσ).isCovModel A).Info_eq n]
  ext a b
  simp only [rawInfo, of_apply]
  show (((P.noisyCov K x Δ hΔ σ0sq hσ).Sig n 0 P.η0)⁻¹ * (P.noisyCov K x Δ hΔ σ0sq hσ).dSig n P.η0 a *
    ((P.noisyCov K x Δ hΔ σ0sq hσ).Sig n 0 P.η0)⁻¹ * (P.noisyCov K x Δ hΔ σ0sq hσ).dSig n P.η0 b).trace / 2 = _
  rw [P.noisyCov_Sig_zero, P.noisyCov_dSig, P.noisyCov_dSig]
  rfl

/-- **The natural norming** `Δₙₐ = Iₙ,ₐₐ^{-1/2}` of `sec:nuggetlan` (`1` if `Iₙ,ₐₐ = 0`, which does not happen for
large `n` under `ass:infoeps`). -/
def natΔ (n : ℕ) (a : Fin (q + 1)) : ℝ :=
  if 0 < P.rawInfo K x σ0sq n a a then (Real.sqrt (P.rawInfo K x σ0sq n a a))⁻¹ else 1

lemma natΔ_pos : ∀ n a, 0 < P.natΔ K x σ0sq n a := fun n a => by
  unfold natΔ
  split_ifs with h
  · exact inv_pos.2 (Real.sqrt_pos.2 h)
  · exact one_pos

lemma natΔ_sq {n : ℕ} {a : Fin (q + 1)} (h : 0 < P.rawInfo K x σ0sq n a a) :
    P.natΔ K x σ0sq n a ^ 2 = (P.rawInfo K x σ0sq n a a)⁻¹ := by
  simp only [natΔ, ite_eq_left h, inv_pow, Real.sq_sqrt h.le]

/-- `J^ε_{n,j} → ∞` when `2γ_j ≤ d` and `Kₙ → ∞`. -/
lemma Jε_tendsto [Nontrivial E] (hK : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop) (j : Fin q)
    (hγd : 2 * P.γ j ≤ d) : Tendsto (fun n => P.Jε K n j) atTop atTop := by
  have hs : 0 < P.s⁻¹ := inv_pos.2 (lt_of_le_of_lt (Nat.cast_nonneg d) P.s_gt)
  have hR : Tendsto (fun n => ((K n : ℕ) : ℝ) ^ P.s⁻¹) atTop atTop := (tendsto_rpow_atTop hs).comp hK
  have hdim : 2 * P.γ j ≤ (finrank ℝ E : ℝ) := by rw [finrank_euclideanSpace_fin]; exact hγd
  have hball := (tendsto_integral_ball_wpow_atTop (volume : Measure E) (P.γ_nonneg j) hdim).comp hR
  refine tendsto_atTop_mono (fun n => ?_) hball
  simp only [Function.comp_apply, Jε]
  set R := ((K n : ℕ) : ℝ) ^ P.s⁻¹
  have hcont : Continuous fun ω : E => (1 + ‖ω‖) ^ (-(2 * P.γ j)) :=
    (continuous_const.add continuous_norm).rpow_const fun ω => Or.inl (by positivity : (0 : ℝ) < 1 + ‖ω‖).ne'
  have hint : IntegrableOn (fun ω : E => (1 + ‖ω‖) ^ (-(2 * P.γ j))) (closedBall 0 R) :=
    hcont.continuousOn.integrableOn_compact (isCompact_closedBall 0 R)
  have hnn : ∀ ω : E, 0 ≤ (1 + ‖ω‖) ^ (-(2 * P.γ j)) := fun ω => by positivity
  rw [← integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hnn) hint.aestronglyMeasurable]
  exact setIntegral_mono_set hint (Eventually.of_forall hnn) (Eventually.of_forall ball_subset_closedBall)

/-- **`thm:part2`(b), LAN at `η₀` with the natural norming `Δₙ = diag(Iₙ)^{-1/2}`**, on the family's noisy model:
the paper's conditions (`P`, `U ∈ 𝓝 θ₀`, locations in a bounded set, `Kₙ → ∞`, `γ_a ≤ d/2`) and the jet part of
`ass:infoeps`, `I_{n,aa} ≥ cJ^ε_{n,a}`. The norming of the model is `diag(Iₙ)^{-1/2}` for all large `n`, and (V3)
is derived (the noise part of `ass:infoeps` is `noisy_nlnoise`). -/
theorem noisy_lan_natural [Nontrivial E] (A : P2Atoms (q + 1) r K) (hU : P.U ∈ 𝓝 P.θ0) {D : Set E}
    (hD : Bornology.IsBounded D) (hxD : ∀ n j, x n j ∈ D) (hK : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop)
    (hγd : ∀ j, 2 * P.γ j ≤ d)
    (hinfo : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ j : Fin q,
      c * P.Jε K n j ≤ P.rawInfo K x σ0sq n (Fin.castSucc j) (Fin.castSucc j)) :
    let M := (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).toModel A
    M.LAN M.η0 ∧ ∀ᶠ n in atTop, ∀ a, M.Δ n a = (Real.sqrt (M.Info n 0 M.η0 a a))⁻¹ := by
  intro M
  obtain ⟨c, hc, hI⟩ := hinfo
  have hinfoM : ∀ n, M.Info n 0 M.η0 = P.rawInfo K x σ0sq n := fun n =>
    P.noisy_info_eq K x σ0sq hσ _ (P.natΔ_pos K x σ0sq) A n
  -- the noise coordinate: `I_{n,εε} ~ Kₙ/(2σ₀⁴)`
  obtain ⟨-, -, hee, -⟩ := P.noisy_nlnoise K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ A hD hxD hK
  have hee' : ∀ᶠ n in atTop, ((K n : ℕ) : ℝ) / (4 * σ0sq ^ 2) ≤ P.rawInfo K x σ0sq n (Fin.last q) (Fin.last q) := by
    filter_upwards [hee.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
      hK.eventually_gt_atTop 0] with n hn hKn
    rw [hinfoM] at hn
    have hN : ((M.N n : ℕ) : ℝ) = ((K n : ℕ) : ℝ) := rfl
    rw [hN] at hn
    have hpos : 0 < ((K n : ℕ) : ℝ) / (2 * σ0sq ^ 2) := by positivity
    rw [lt_div_iff₀ hpos] at hn
    have : ((K n : ℕ) : ℝ) / (4 * σ0sq ^ 2) = 1 / 2 * (((K n : ℕ) : ℝ) / (2 * σ0sq ^ 2)) := by
      field_simp; ring
    linarith
  have hee_top : Tendsto (fun n => P.rawInfo K x σ0sq n (Fin.last q) (Fin.last q)) atTop atTop :=
    tendsto_atTop_mono' atTop hee' (hK.atTop_div_const (by positivity))
  -- the jet coordinates: `I_{n,aa} ≥ cJ^ε → ∞`
  have hjet_top : ∀ j : Fin q,
      Tendsto (fun n => P.rawInfo K x σ0sq n (Fin.castSucc j) (Fin.castSucc j)) atTop atTop := fun j =>
    tendsto_atTop_mono' atTop (hI.mono fun n h => h j) ((P.Jε_tendsto K hK j (hγd j)).const_mul_atTop hc)
  have hall_top : ∀ a, Tendsto (fun n => P.rawInfo K x σ0sq n a a) atTop atTop := fun a => by
    rcases Fin.eq_castSucc_or_eq_last a with ⟨j, rfl⟩ | rfl
    · exact hjet_top j
    · exact hee_top
  have hpos : ∀ᶠ n in atTop, ∀ a, 0 < P.rawInfo K x σ0sq n a a :=
    eventually_all.2 fun a => (hall_top a).eventually_gt_atTop 0
  have hnat : ∀ᶠ n in atTop, ∀ a, P.natΔ K x σ0sq n a = (Real.sqrt (P.rawInfo K x σ0sq n a a))⁻¹ :=
    hpos.mono fun n h a => by simp only [natΔ, ite_eq_left (h a)]
  -- `Δ → 0`
  have hΔ0 : ∀ a, Tendsto (fun n => P.natΔ K x σ0sq n a) atTop (𝓝 0) := fun a => by
    have h1 : Tendsto (fun n => (Real.sqrt (P.rawInfo K x σ0sq n a a))⁻¹) atTop (𝓝 0) :=
      (Real.tendsto_sqrt_atTop.comp (hall_top a)).inv_tendsto_atTop
    exact h1.congr' (hnat.mono fun n h => (h a).symm)
  -- (V3)
  have hnJ : ∃ Cn : ℝ, ∀ᶠ n in atTop, ∀ j : Fin q,
      P.natΔ K x σ0sq n (Fin.castSucc j) ^ 2 * P.Jε K n j ≤ Cn := by
    refine ⟨c⁻¹, ?_⟩
    filter_upwards [hpos, hI] with n hp hIn j
    rw [P.natΔ_sq K x σ0sq (hp _)]
    have hp' := hp (Fin.castSucc j)
    rw [inv_mul_le_iff₀ hp']
    have := hIn j
    rw [show P.rawInfo K x σ0sq n (Fin.castSucc j) (Fin.castSucc j) * c⁻¹ =
      c⁻¹ * P.rawInfo K x σ0sq n (Fin.castSucc j) (Fin.castSucc j) by ring]
    rw [le_inv_mul_iff₀ hc]; linarith
  have hnE : ∃ Cn : ℝ, ∀ᶠ n in atTop, P.natΔ K x σ0sq n (Fin.last q) ^ 2 * (K n : ℝ) ≤ Cn := by
    refine ⟨4 * σ0sq ^ 2, ?_⟩
    filter_upwards [hpos, hee'] with n hp he
    rw [P.natΔ_sq K x σ0sq (hp _), inv_mul_le_iff₀ (hp _)]
    have h4 : 0 < 4 * σ0sq ^ 2 := by positivity
    rw [div_le_iff₀ h4] at he
    linarith
  refine ⟨P.noisy_lan K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ A hU hD hxD
    (hK.eventually_ge_atTop 1 |>.mono fun n hn => by exact_mod_cast hn) hΔ0 hnJ hnE, ?_⟩
  filter_upwards [hnat] with n h a
  rw [hinfoM]
  exact h a

end P1ScoreFamily

end MLEJets.Bridge
