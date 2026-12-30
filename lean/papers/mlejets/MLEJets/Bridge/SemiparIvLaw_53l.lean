import MLEJets.Bridge.SemiparIvWitness_53l

/-!
# `thm:semipar` branch (iv)(c): the limit law of the working ML under `f_⋆`

`thm:semipar`(c), "for example `Δₙ⁻¹(ϑ̂−ϑ₀) ⇒ N(0,Γ⁻¹)` along every subsequence on which `Γₙ → Γ`", for the working
maximum likelihood estimator (nuisance fixed at `η₀`) under the truth `f_⋆`, branch (iv).

Route: the expansion `ûₙ = Γₙ⁻¹Z⋆ₙ + o_P(1)` (`semipar_iv_working_star_53l`) with `Z⋆ₙ` the score at the truth on
the WORKING scale; `Z⋆ₙ ⇒ N(0,Γ)` from LAN of the model `ϑ ↦ f_{ϑ,η₀}(1+h_⋆)` with the working norming `Δₙ`
(`nlbeta_lan_gen_53l`: LAN at the truth for ANY norming with the rates and (V3) orders; the orders of the h⋆-model
on the working scale follow from those of the working family since `f_⋆ ≤ (1+C_⋆)f₀`, `aug_V3Orders_53l`) and
`Γ⋆ₙ − Γₙ → 0` (c1); then `P2_asN_of_expansion`.

* `nlbeta_lan_gen_53l`, `V3Orders_53l`, `aug_V3Orders_53l`, `augT_logLikY_53l`, `augT_score_53l`, `augT_Info_53l`;
* **`semipar_iv_working_law_53l`** (`(τ,β)` jets) and **`semipar_iv_working_law_J_53l`** (general jets,
  `ass:infoeps` of the working family as input).

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBeta

open MeasureTheory Filter Topology Set Metric GaussianLean GaussianLean.Taper GaussianLean.Skeleton MLEJets.Bridge
open GaussianLean.L2Compression GaussianLean.L2Noisy ProbabilityTheory
open MLEJets.Bridge.SemiparGrid52e (augJ augP augL augSet augP_J augL_J augJ_mem_augSet)

variable {d : ℕ}

namespace NlBetaFamily

variable {q r : ℕ} (P : NlBetaFamily q r d)
  (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (σ0sq : ℝ) (hσ : 0 < σ0sq)

/-- The (V3) orders of `prop:nlbeta`(b) for the norming `Δ` (the output of `hω_of_infoEps_52u` for the natural
norming; the input of `V3ev_of_orders_52u`). -/
def V3Orders_53l (γ : Fin q → ℝ) (Δ : ℕ → Fin (q + 1) → ℝ) : Prop :=
  ∀ C₀ : ℝ, 0 ≤ C₀ →
    (∀ᶠ n in atTop, ∀ a, Integrable (fun ω => P.envF_52m (fun j => GaussianLean.R1.wP (γ j)) L
      (fun n => max (2 * 2 / L n) 0) n a ω ^ 2 * min C₀ ((K n : ℝ) * P.f0 ω / σ0sq)) ∧
      Integrable (fun ω => P.envF_52m (fun j => GaussianLean.R1.wP (γ j)) L
      (fun n => max (2 * 2 / L n) 0) n a ω ^ 4 * min C₀ ((K n : ℝ) * P.f0 ω / σ0sq))) ∧
    (∃ C' : ℝ, ∀ᶠ n in atTop, ∀ a, Δ n a ^ 2 * ∫ ω, P.envF_52m (fun j => GaussianLean.R1.wP (γ j)) L
      (fun n => max (2 * 2 / L n) 0) n a ω ^ 2 * min C₀ ((K n : ℝ) * P.f0 ω / σ0sq) ≤ C') ∧
    (∀ a, Tendsto (fun n => Δ n a ^ 4 * ∫ ω, P.envF_52m (fun j => GaussianLean.R1.wP (γ j)) L
      (fun n => max (2 * 2 / L n) 0) n a ω ^ 4 * min C₀ ((K n : ℝ) * P.f0 ω / σ0sq)) atTop (𝓝 0))

set_option maxHeartbeats 1600000 in
/-- **LAN at `(ϑ₀,η₀)` for a general `NlBetaFamily` and ANY norming `Δ`** with `Δₙ → 0`, `Δₙ_βLₙ → 0`, the noise
rate and the (V3) orders (`nlbeta_lan_53l` is the natural-norming case). -/
theorem nlbeta_lan_gen_53l
    (D2ℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ))
    {Θ Θ' : Set (Fin q → ℝ)} {H H' : Set (P2Vec r)} {βlo βhi : ℝ}
    {γ : Fin q → ℝ} {γ' c C : ℝ} (h : P.NlBetaAss_52m Θ Θ' H H' βlo βhi γ γ' D2ℓ c C)
    (hLn : ∀ n, L n = Lsc P.β0 (K n)) (hK : Tendsto K atTop atTop)
    (Δ : ℕ → Fin (q + 1) → ℝ) (hΔ : ∀ n a, 0 < Δ n a)
    (hΔ0 : ∀ a, Tendsto (fun n => Δ n a) atTop (𝓝 0))
    (hβL : Tendsto (fun n => Δ n (Fin.castSucc P.iβ) * L n) atTop (𝓝 0))
    {Cnz : ℝ} (hnz : (∀ᶠ n in atTop, Δ n (Fin.last q) ^ 2 * (K n : ℝ) ≤ Cnz) ∧
      Tendsto (fun n => Δ n (Fin.last q)) atTop (𝓝 0))
    (hω : P.V3Orders_53l L K σ0sq γ Δ)
    (A : P2Atoms (q + 1) r K) {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D)
    (hxD : ∀ n j, xd n j ∈ D) :
    ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).LAN ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).η0 := by
  obtain ⟨hLt, -, -, -⟩ := trunc_natural_52m P.dim_lt hLn hK
  obtain ⟨hbΔ, hbt⟩ := P.band_props_52m L Δ hLt hβL
  have hwm : ∀ j, Measurable (fun ω : EuclideanSpace ℝ (Fin d) => GaussianLean.R1.wP (γ j) ω) := fun j => by
    unfold GaussianLean.R1.wP; exact (measurable_const.add measurable_norm).pow_const _
  obtain ⟨hint2, hint4, hL2, hL4⟩ := P.V3ev_of_orders_52u D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd
    Δ hΔ σ0sq hσ 1 1 hD hxD hwm (fun j ω => wP_nonneg _ ω) hω hnz
  obtain ⟨R, BH, hN⟩ := h.quNearF_52m
  have hN2 := h.quNearF2log_52m
  obtain ⟨ρ, hρ, hΘρ⟩ := Metric.isOpen_iff.1 h.isOpen' P.ϑ0 h.ϑ0_mem_52m
  set Cs := max (CsN R (C + Real.log 2) BH) 1 with hCsdef
  have hloc := P.noisyRepB_localM_ev_52u D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd Δ hΔ σ0sq hσ
    (fun n => max (2 * 2 / L n) 0) 1 Cs hN hN2 hwm (fun n => le_max_right _ _)
    one_pos le_rfl hρ hΘρ hΔ0 hβL hbΔ hbt hint4 hL2 hL4
  have hreg := P.noisyRepB_regL4_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd Δ hΔ σ0sq hσ
    (fun n => max (2 * 2 / L n) 0) 1 Cs hwm hint2 hint4
  refine lan_of_rep_53l _ A (P.noisyBase L K xd Δ hΔ σ0sq hσ) _ rfl
    (P.noisyRepM_whitens L K xd Δ hΔ σ0sq hσ _ _ _) (fun n a => ?_)
    (fun n a => (P.noisyDF_meas_int L Δ n P.η0 a).1)
    (fun n a => (P.noisyDF_meas_int L Δ n P.η0 a).2) hloc hreg
  simp only [L2Rep.D]
  congr 1
  funext z
  exact P.noisyDrB_zero_52m L K xd Δ hΔ σ0sq hσ n a z

variable {γ' : ℝ} (hs : HStar d γ') (hγ : 0 ≤ γ')

/-- `min(C₀, λx) ≤ λ min(C₀, x)` for `λ ≥ 1`, `x ≥ 0`. -/
lemma min_mul_le_53l {C₀ lam x : ℝ} (hC₀ : 0 ≤ C₀) (hl : 1 ≤ lam) (hx : 0 ≤ x) :
    min C₀ (lam * x) ≤ lam * min C₀ x := by
  rcases le_total x C₀ with h | h
  · rw [min_eq_right h]; exact min_le_right _ _
  · rw [min_eq_left h]; exact (min_le_left _ _).trans (by nlinarith)

include hσ in
/-- **The (V3) orders transfer to the augmented family** (any reference `t₀`, same norming): the envelopes are
the same and `f_{ϑ₀,η₀,t₀} = f₀(1+t₀h_⋆) ≤ (1+C_⋆)f₀`. -/
theorem aug_V3Orders_53l (t0 : ℝ) (ht0 : t0 ∈ Icc (0 : ℝ) 1) (γ : Fin q → ℝ) (Δ : ℕ → Fin (q + 1) → ℝ)
    (hω : P.V3Orders_53l L K σ0sq γ Δ) : (P.aug_52o hs hγ t0 ht0).V3Orders_53l L K σ0sq γ Δ := by
  set lam : ℝ := 1 + hs.C with hlam
  have hl : 1 ≤ lam := by linarith [hs.C_nonneg]
  have hf : ∀ ω, 0 ≤ (P.aug_52o hs hγ t0 ht0).f0 ω ∧ (P.aug_52o hs hγ t0 ht0).f0 ω ≤ lam * P.f0 ω := fun ω => by
    obtain ⟨g1, g2⟩ := hs.one_add_Icc_52o hγ ht0 ω
    have hpos : 0 < 1 + augL (augJ P.η0 t0) * hs.h ω := by
      rw [augL_J]; exact lt_of_lt_of_le hs.m0_pos g1
    have e : (P.aug_52o hs hγ t0 ht0).f0 ω = P.f0 ω * (1 + t0 * hs.h ω) := by
      show Real.exp ((P.aug_52o hs hγ t0 ht0).ℓ P.ϑ0 (augJ P.η0 t0) ω) = _
      rw [P.aug_exp_ℓ_52o hs hγ t0 ht0 _ _ ω hpos, augP_J, augL_J]; rfl
    refine ⟨(Real.exp_pos _).le, ?_⟩
    rw [e, mul_comm lam]
    exact mul_le_mul_of_nonneg_left g2 (Real.exp_pos _).le
  have hm : ∀ (C₀ : ℝ), 0 ≤ C₀ → ∀ (n : ℕ) ω, 0 ≤ min C₀ ((K n : ℝ) * (P.aug_52o hs hγ t0 ht0).f0 ω / σ0sq) ∧
      min C₀ ((K n : ℝ) * (P.aug_52o hs hγ t0 ht0).f0 ω / σ0sq) ≤ lam * min C₀ ((K n : ℝ) * P.f0 ω / σ0sq) :=
    fun C₀ hC₀ n ω => by
      have hσ' := hσ
      have hx0 : 0 ≤ (K n : ℝ) * P.f0 ω / σ0sq := by
        have := (Real.exp_pos (P.ℓ P.ϑ0 P.η0 ω)).le; unfold f0; positivity
      refine ⟨le_min hC₀ (by have := (hf ω).1; positivity), ?_⟩
      refine le_trans (min_le_min_left _ ?_) (min_mul_le_53l hC₀ hl hx0)
      rw [mul_div_assoc', mul_left_comm]
      gcongr
      exact (hf ω).2
  have hFm : ∀ n a, Measurable (P.envF_52m (fun j => GaussianLean.R1.wP (γ j)) L
      (fun n => max (2 * 2 / L n) 0) n a) := fun n a => by
    unfold envF_52m
    by_cases h : a = Fin.last q
    · simp only [h, dite_true]; exact measurable_const
    · simp only [h, dite_false]
      exact (P.measurable_menvC _ (fun j => by
        unfold GaussianLean.R1.wP; exact (measurable_const.add measurable_norm).pow_const _) L n _).mul
        ((measurable_const.add measurable_norm).pow_const _)
  have hmm : ∀ (C₀ : ℝ) (n : ℕ), Measurable fun ω =>
      min C₀ ((K n : ℝ) * (P.aug_52o hs hγ t0 ht0).f0 ω / σ0sq) := fun C₀ n =>
    measurable_const.min ((measurable_const.mul (P.aug_52o hs hγ t0 ht0).f0_meas).div_const _)
  intro C₀ hC₀
  obtain ⟨hint, ⟨C', hC'⟩, hlim⟩ := hω C₀ hC₀
  -- pointwise domination for even powers
  have hdom : ∀ (k : ℕ), Even k → ∀ n a ω,
      0 ≤ P.envF_52m (fun j => GaussianLean.R1.wP (γ j)) L (fun n => max (2 * 2 / L n) 0) n a ω ^ k *
        min C₀ ((K n : ℝ) * (P.aug_52o hs hγ t0 ht0).f0 ω / σ0sq) ∧
      P.envF_52m (fun j => GaussianLean.R1.wP (γ j)) L (fun n => max (2 * 2 / L n) 0) n a ω ^ k *
        min C₀ ((K n : ℝ) * (P.aug_52o hs hγ t0 ht0).f0 ω / σ0sq) ≤
      lam * (P.envF_52m (fun j => GaussianLean.R1.wP (γ j)) L (fun n => max (2 * 2 / L n) 0) n a ω ^ k *
        min C₀ ((K n : ℝ) * P.f0 ω / σ0sq)) := fun k hk n a ω => by
    have he := hk.pow_nonneg (P.envF_52m (fun j => GaussianLean.R1.wP (γ j)) L
      (fun n => max (2 * 2 / L n) 0) n a ω)
    obtain ⟨m1, m2⟩ := hm C₀ hC₀ n ω
    refine ⟨mul_nonneg he m1, ?_⟩
    calc _ ≤ P.envF_52m (fun j => GaussianLean.R1.wP (γ j)) L (fun n => max (2 * 2 / L n) 0) n a ω ^ k *
          (lam * min C₀ ((K n : ℝ) * P.f0 ω / σ0sq)) := mul_le_mul_of_nonneg_left m2 he
      _ = _ := by ring
  have hintA : ∀ (k : ℕ), Even k → ∀ n a, Integrable (fun ω =>
      P.envF_52m (fun j => GaussianLean.R1.wP (γ j)) L (fun n => max (2 * 2 / L n) 0) n a ω ^ k *
        min C₀ ((K n : ℝ) * P.f0 ω / σ0sq)) → Integrable (fun ω =>
      P.envF_52m (fun j => GaussianLean.R1.wP (γ j)) L (fun n => max (2 * 2 / L n) 0) n a ω ^ k *
        min C₀ ((K n : ℝ) * (P.aug_52o hs hγ t0 ht0).f0 ω / σ0sq)) := fun k hk n a hI =>
    (hI.const_mul lam).mono' (((hFm n a).pow_const k).mul (hmm C₀ n)).aestronglyMeasurable
      (Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hdom k hk n a ω).1]; exact (hdom k hk n a ω).2)
  have hintle : ∀ (k : ℕ), Even k → ∀ n a, Integrable (fun ω =>
      P.envF_52m (fun j => GaussianLean.R1.wP (γ j)) L (fun n => max (2 * 2 / L n) 0) n a ω ^ k *
        min C₀ ((K n : ℝ) * P.f0 ω / σ0sq)) →
      0 ≤ ∫ ω, P.envF_52m (fun j => GaussianLean.R1.wP (γ j)) L (fun n => max (2 * 2 / L n) 0) n a ω ^ k *
        min C₀ ((K n : ℝ) * (P.aug_52o hs hγ t0 ht0).f0 ω / σ0sq) ∧
      ∫ ω, P.envF_52m (fun j => GaussianLean.R1.wP (γ j)) L (fun n => max (2 * 2 / L n) 0) n a ω ^ k *
        min C₀ ((K n : ℝ) * (P.aug_52o hs hγ t0 ht0).f0 ω / σ0sq) ≤
      lam * ∫ ω, P.envF_52m (fun j => GaussianLean.R1.wP (γ j)) L (fun n => max (2 * 2 / L n) 0) n a ω ^ k *
        min C₀ ((K n : ℝ) * P.f0 ω / σ0sq) := fun k hk n a hI => by
    refine ⟨integral_nonneg fun ω => (hdom k hk n a ω).1, ?_⟩
    rw [← integral_const_mul]
    exact integral_mono (hintA k hk n a hI) (hI.const_mul lam) fun ω => (hdom k hk n a ω).2
  refine ⟨hint.mono fun n hn a => ⟨hintA 2 even_two n a (hn a).1, hintA 4 (by decide) n a (hn a).2⟩,
    ⟨lam * C', ?_⟩, fun a => ?_⟩
  · filter_upwards [hC', hint] with n hn hi a
    obtain ⟨i1, i2⟩ := hintle 2 even_two n a (hi a).1
    calc Δ n a ^ 2 * ∫ ω, _ ≤ Δ n a ^ 2 * (lam * ∫ ω, P.envF_52m (fun j => GaussianLean.R1.wP (γ j)) L
          (fun n => max (2 * 2 / L n) 0) n a ω ^ 2 * min C₀ ((K n : ℝ) * P.f0 ω / σ0sq)) :=
          mul_le_mul_of_nonneg_left i2 (sq_nonneg _)
      _ = lam * (Δ n a ^ 2 * ∫ ω, P.envF_52m (fun j => GaussianLean.R1.wP (γ j)) L
          (fun n => max (2 * 2 / L n) 0) n a ω ^ 2 * min C₀ ((K n : ℝ) * P.f0 ω / σ0sq)) := by ring
      _ ≤ lam * C' := mul_le_mul_of_nonneg_left (hn a) (by linarith)
  · have h0 := (hlim a).const_mul lam
    rw [mul_zero] at h0
    refine squeeze_zero' ?_ ?_ h0
    · filter_upwards [hint] with n hi
      exact mul_nonneg (by positivity) (hintle 4 (by decide) n a (hi a).2).1
    · filter_upwards [hint] with n hi
      obtain ⟨i1, i2⟩ := hintle 4 (by decide) n a (hi a).2
      calc Δ n a ^ 4 * ∫ ω, _ ≤ Δ n a ^ 4 * (lam * ∫ ω, P.envF_52m (fun j => GaussianLean.R1.wP (γ j)) L
            (fun n => max (2 * 2 / L n) 0) n a ω ^ 4 * min C₀ ((K n : ℝ) * P.f0 ω / σ0sq)) :=
            mul_le_mul_of_nonneg_left i2 (by positivity)
        _ = _ := by ring


/-! ### The h⋆-model (`t₀ = 1`) and the augmented model at `(η₀,1)` share likelihood ratios, scores, informations -/

variable (Δ : ℕ → Fin (q + 1) → ℝ) (hΔ : ∀ n a, 0 < Δ n a)

lemma augT_deriv_53l (n : ℕ) (v : P2Vec (q + 1)) (e : P2Vec (r + 1)) (a : Fin (q + 1))
    (y : EuclideanSpace ℝ (Fin (((P.aug_52o hs hγ 1 ⟨zero_le_one, le_rfl⟩).noisyCov L K xd Δ hΔ σ0sq
      hσ).toGauss.N n))) :
    deriv (fun t : ℝ => ((P.aug_52o hs hγ 1 ⟨zero_le_one, le_rfl⟩).noisyCov L K xd Δ hΔ σ0sq hσ).toGauss.logLikY
      n (v + t • EuclideanSpace.single a 1) e y) 0 =
    deriv (fun t : ℝ => ((P.augW_53l hs hγ).noisyCov L K xd Δ hΔ σ0sq hσ).toGauss.logLikY
      n (v + t • EuclideanSpace.single a 1) e y) 0 := by
  have hf : (fun t : ℝ => ((P.aug_52o hs hγ 1 ⟨zero_le_one, le_rfl⟩).noisyCov L K xd Δ hΔ σ0sq hσ).toGauss.logLikY
      n (v + t • EuclideanSpace.single a 1) e y) =
      fun t : ℝ => ((P.augW_53l hs hγ).noisyCov L K xd Δ hΔ σ0sq hσ).toGauss.logLikY
        n (v + t • EuclideanSpace.single a 1) e y +
        (Real.log (GaussianLean.Density.mvGaussianPDFReal
          (((P.augW_53l hs hγ).noisyCov L K xd Δ hΔ σ0sq hσ).toGauss.Sig n 0 (augJ P.η0 0)) y) -
         Real.log (GaussianLean.Density.mvGaussianPDFReal
          (((P.augW_53l hs hγ).noisyCov L K xd Δ hΔ σ0sq hσ).toGauss.Sig n 0 (augJ P.η0 1)) y)) := by
    funext t
    show Real.log (GaussianLean.Density.mvGaussianPDFReal
        (((P.augW_53l hs hγ).noisyCov L K xd Δ hΔ σ0sq hσ).toGauss.Sig n (v + t • EuclideanSpace.single a 1) e) y) -
      Real.log (GaussianLean.Density.mvGaussianPDFReal
        (((P.augW_53l hs hγ).noisyCov L K xd Δ hΔ σ0sq hσ).toGauss.Sig n 0 (augJ P.η0 1)) y) =
      (Real.log (GaussianLean.Density.mvGaussianPDFReal
        (((P.augW_53l hs hγ).noisyCov L K xd Δ hΔ σ0sq hσ).toGauss.Sig n (v + t • EuclideanSpace.single a 1) e) y) -
      Real.log (GaussianLean.Density.mvGaussianPDFReal
        (((P.augW_53l hs hγ).noisyCov L K xd Δ hΔ σ0sq hσ).toGauss.Sig n 0 (augJ P.η0 0)) y)) + _
    ring
  rw [hf, deriv_add_const]

variable (A1 : P2Atoms (q + 1) (r + 1) K) (A0 : P2Atoms (q + 1) (r + 1) K)

/-- The score of the h⋆-model at its truth is the augmented score at `(η₀,1)` (same norming). -/
lemma augT_score_53l (n : ℕ) (u : P2Vec (q + 1)) (e : P2Vec (r + 1)) (ω : ∀ n, Fin (K n) → ℝ) :
    (((P.aug_52o hs hγ 1 ⟨zero_le_one, le_rfl⟩).noisyCov L K xd Δ hΔ σ0sq hσ).toModel A1).score n u e ω =
      (((P.augW_53l hs hγ).noisyCov L K xd Δ hΔ σ0sq hσ).toModel A0).score n u e ω := by
  show WithLp.toLp 2 (fun a => deriv (fun t : ℝ => ((P.aug_52o hs hγ 1 ⟨zero_le_one, le_rfl⟩).noisyCov L K xd Δ hΔ
      σ0sq hσ).toGauss.logLikY n (u + t • EuclideanSpace.single a 1) e (WithLp.toLp 2 (ω n))) 0) =
    WithLp.toLp 2 (fun a => deriv (fun t : ℝ => ((P.augW_53l hs hγ).noisyCov L K xd Δ hΔ σ0sq hσ).toGauss.logLikY
      n (u + t • EuclideanSpace.single a 1) e (WithLp.toLp 2 (ω n))) 0)
  simp only [augT_deriv_53l]
  rfl

/-- The information of the h⋆-model is the augmented information at the same nuisance (same norming). -/
lemma augT_Info_53l (n : ℕ) (u : P2Vec (q + 1)) (e : P2Vec (r + 1)) :
    (((P.aug_52o hs hγ 1 ⟨zero_le_one, le_rfl⟩).noisyCov L K xd Δ hΔ σ0sq hσ).toModel A1).Info n u e =
      (((P.augW_53l hs hγ).noisyCov L K xd Δ hΔ σ0sq hσ).toModel A0).Info n u e := by
  show Matrix.of (fun a b => ((P.aug_52o hs hγ 1 ⟨zero_le_one, le_rfl⟩).noisyCov L K xd Δ hΔ σ0sq
      hσ).toGauss.infoU n u e a b / (Δ n a * Δ n b)) =
    Matrix.of (fun a b => ((P.augW_53l hs hγ).noisyCov L K xd Δ hΔ σ0sq hσ).toGauss.infoU n u e a b /
      (Δ n a * Δ n b))
  simp only [P2GaussCovData.infoU, augT_deriv_53l]
  rfl


/-! ### The limit law -/

/-- `starLaw_53l` is a probability measure (it is the law `seqLaw` of the augmented model at `(η₀,1)`). -/
instance starLaw_isProb_53l : IsProbabilityMeasure (P.starLaw_53l hs hγ L K xd σ0sq hσ Δ hΔ) :=
  (((P.augW_53l hs hγ).noisyCov L K xd Δ hΔ σ0sq hσ).toGauss.seqLaw (augJ P.η0 1)).2

/-- **From the `Z⋆`-centred expansion, (c1) and LAN of the h⋆-model on the working scale to the limit law.** -/
theorem law_of_star_53l (A0 : P2Atoms (q + 1) (r + 1) K) (Aw : P2Atoms (q + 1) r K)
    (uh : ℕ → (∀ n, Fin (K n) → ℝ) → P2Vec (q + 1))
    (hSt : P.AugStabConcl_53l L K xd hs hγ σ0sq hσ (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) A0)
    (hLAN : (((P.aug_52o hs hγ 1 ⟨zero_le_one, le_rfl⟩).noisyCov L K xd (P.natΔ L K xd σ0sq)
      (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toModel A0).LAN
      (((P.aug_52o hs hγ 1 ⟨zero_le_one, le_rfl⟩).noisyCov L K xd (P.natΔ L K xd σ0sq)
        (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toModel A0).η0)
    (h1 : TendstoInMeasure (P.starLaw_53l hs hγ L K xd σ0sq hσ (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq))
      (fun n ω => uh n ω -
        P2act (((P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toModel Aw).Γn n
          P.η0)⁻¹
        ((((P.augW_53l hs hγ).noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toModel
          A0).Z n (augJ P.η0 1) ω)) atTop 0)
    (hm : ∀ n, AEMeasurable (uh n)
      (P.starLaw_53l hs hγ L K xd σ0sq hσ (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq)))
    (φ : ℕ → ℕ) (Γ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ) (hφ : StrictMono φ)
    (hΓ : Tendsto (fun k => ((P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq
      hσ).toModel Aw).Γn (φ k) P.η0) atTop (𝓝 Γ)) (hΓpd : Γ.PosDef) :
    TendstoInDistribution (fun k => uh (φ k)) atTop id
      (fun _ => P.starLaw_53l hs hγ L K xd σ0sq hσ (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq))
      (multivariateGaussian 0 Γ⁻¹) := by
  set M1 := ((P.aug_52o hs hγ 1 ⟨zero_le_one, le_rfl⟩).noisyCov L K xd (P.natΔ L K xd σ0sq)
    (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toModel A0 with hM1
  set Ma := ((P.augW_53l hs hγ).noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toModel
    A0 with hMa
  set Mw := (P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toModel Aw with hMw
  have eΓ : ∀ n, M1.Γn n M1.η0 = Ma.Γn n (augJ P.η0 1) := fun n => by
    unfold P2Model.Γn
    exact congrArg _ (P.augT_Info_53l L K xd σ0sq hσ hs hγ (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq)
      A0 A0 n 0 (augJ P.η0 1))
  have eΓw : ∀ n, Ma.Γn n Ma.η0 = Mw.Γn n P.η0 := fun n =>
    P.augW_Γn_53l hs hγ L K xd σ0sq hσ (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) A0 Aw n
  have hΓ1 : Tendsto (fun k => M1.Γn (φ k) M1.η0) atTop (𝓝 Γ) := by
    have hd := hSt.1.comp hφ.tendsto_atTop
    have hw : Tendsto (fun k => Ma.Γn (φ k) Ma.η0) atTop (𝓝 Γ) := by
      simp only [eΓw]; exact hΓ
    have h2 : (fun k => M1.Γn (φ k) M1.η0) =
        fun k => (Ma.Γn (φ k) (augJ P.η0 1) - Ma.Γn (φ k) Ma.η0) + Ma.Γn (φ k) Ma.η0 := by
      funext k; rw [eΓ, sub_add_cancel]
    rw [h2]
    have := hd.add hw
    rw [zero_add] at this
    exact this
  have hZ := hLAN.2 φ Γ hφ hΓ1
  have eZ : ∀ n ω, M1.Z n M1.η0 ω = Ma.Z n (augJ P.η0 1) ω := fun n ω =>
    P.augT_score_53l L K xd σ0sq hσ hs hγ (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) A0 A0 n 0
      (augJ P.η0 1) ω
  have hX : TendstoInMeasure (M1.QM M1.η0)
      (fun k ω => uh (φ k) ω - P2act (Mw.Γn (φ k) P.η0)⁻¹ (M1.Z (φ k) M1.η0 ω)) atTop 0 := by
    refine TendstoInMeasure.congr_left (fun k => Eventually.of_forall fun ω => ?_) (h1.comp hφ.tendsto_atTop)
    exact congrArg (fun z => uh (φ k) ω - P2act (Mw.Γn (φ k) P.η0)⁻¹ z) (eZ (φ k) ω).symm
  have hm' : ∀ k, AEMeasurable (uh (φ k)) (M1.QM M1.η0) := fun k => hm (φ k)
  have := P2_asN_of_expansion (M1.QM M1.η0) (fun k => M1.Z (φ k) M1.η0) (fun k => uh (φ k))
    (fun k => Mw.Γn (φ k) P.η0) Γ hZ hΓ hΓpd hX hm'
  exact this

/-- **`thm:semipar`(iv)(c), the limit law, general jets**: under `f_⋆`, every measurable exact maximiser of the
working likelihood (nuisance fixed at `η₀`, stage statistic) satisfies `ûₙ ⇒ N(0,Γ⁻¹)` along every subsequence on
which the working `Γₙ → Γ` (`Γ ≻ 0`). Input beyond `nlbeta_c_paper_J_53h`'s: the gradient bound of `h_⋆`. -/
theorem semipar_iv_working_law_J_53l
    (D2ℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ))
    {Θ Θ' : Set (Fin q → ℝ)} {H H' : Set (P2Vec r)} {βlo βhi : ℝ}
    {γ : Fin q → ℝ} {c C : ℝ} (h : P.NlBetaAss_52m Θ Θ' H H' βlo βhi γ γ' D2ℓ c C)
    {Cg : ℝ} (hCg : 0 ≤ Cg)
    (hg : ∀ ω : EuclideanSpace ℝ (Fin d), ∃ G : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ, HasFDerivAt hs.h G ω ∧
      ‖G‖ ≤ Cg * (GaussianLean.R1.wP γ' ω * (1 + ‖ω‖)⁻¹))
    {CG : ℝ} (hF3 : P.QuNearF3w Θ' γ CG)
    {S : Set ℝ} (hS : S ∈ 𝓝 σ0sq) {κ0 : ℝ} (hSκ : ∀ s ∈ S, |Real.log (s / σ0sq)| ≤ κ0)
    (hLn : ∀ n, L n = Lsc P.β0 (K n)) (hK : Tendsto K atTop atTop)
    (hIE : P.NlBetaInfoEps_52u L K xd σ0sq (fun j => GaussianLean.R1.wP (γ j))) :
    ∃ Cs0 : ℝ, ∀ Cs κ : ℝ, Cs0 ≤ Cs → κ0 < κ →
    ∀ (A0 : P2Atoms (q + 1) (r + 1) K) (wN : ℝ → ℝ) (Cn : ℝ), (∀ t, 0 ≤ wN t) → 0 ≤ Cn →
    1 ≤ d → ∀ {D : Set (EuclideanSpace ℝ (Fin d))}, Bornology.IsBounded D → (∀ n j, xd n j ∈ D) →
    ∀ (Ds : P2Design ((P.augW_53l hs hγ).modelG_52m (augD2ℓ_52o D2ℓ) (fun j => GaussianLean.R1.wP (γ j)) L K xd
      ((P.augW_53l hs hγ).natΔ L K xd σ0sq) ((P.augW_53l hs hγ).natΔ_pos L K xd σ0sq) σ0sq hσ κ Cs A0 wN Cn)),
    ∀ {D₂ : Set (EuclideanSpace ℝ (Fin d))}, (interior D₂).Nonempty → ∀ (m : ℕ), d ≤ m →
    2 * P.β0 < 2 * (m : ℝ) + 2 → closeExp d m < 1 - d / (2 * P.β0) → ∀ {Ch : ℝ}, 0 < Ch →
    (∀ᶠ n in atTop, ∀ y ∈ D₂, ∃ i, dist (xd n i) y ≤ Ch * max (K n : ℝ) 1 ^ (-(1 / (d : ℝ)))) →
    Ds.nlbeta → (Ds.fill ∨ Ds.locregBeta) →
    ∀ (Aw : P2Atoms (q + 1) r K) (uh : ℕ → (∀ n, Fin (K n) → ℝ) → P2Vec (q + 1))
      (eh : ℕ → (∀ n, Fin (K n) → ℝ) → P2Vec r),
      ((P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toModel Aw).IsMax
        ((P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toModel Aw).L
        (P.noisyRawSet_52m L (P.natΔ L K xd σ0sq) σ0sq Θ S) {P.η0} uh eh →
      (P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toGauss.IsStageStat uh →
      (∀ n, AEMeasurable (uh n)
        (P.starLaw_53l hs hγ L K xd σ0sq hσ (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq))) →
      ∀ (φ : ℕ → ℕ) (Γ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ), StrictMono φ →
      Tendsto (fun k => ((P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toModel
        Aw).Γn (φ k) P.η0) atTop (𝓝 Γ) → Γ.PosDef →
      TendstoInDistribution (fun k => uh (φ k)) atTop id
        (fun _ => P.starLaw_53l hs hγ L K xd σ0sq hσ (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq))
        (multivariateGaussian 0 Γ⁻¹) := by
  obtain ⟨Cs0, hW⟩ := P.semipar_iv_working_star_J_53l hs hγ L K xd σ0sq hσ D2ℓ h hCg hg hF3 hS hSκ hLn hK hIE
  refine ⟨Cs0, fun Cs κ hCs hκ A0 wN Cn hwN hCn hd D hD hxD Ds D₂ hD₂ m hmd hβm hm Ch hCh hfill hb hdes
    Aw uh eh hmax hst hmeas φ Γ hφ hΓ hΓpd => ?_⟩
  obtain ⟨h1, hSt⟩ := hW Cs κ hCs hκ A0 wN Cn hwN hCn hd hD hxD Ds hD₂ m hmd hβm hm hCh hfill hb hdes Aw uh eh
    hmax hst
  have hγj : ∀ j, 0 ≤ γ j ∧ 2 * γ j ≤ d := fun j => ⟨h.γ_nonneg j, by linarith [h.γ_le j]⟩
  obtain ⟨hΔj, hβL, -⟩ := P.nlbeta_infoEps_rates_52u (L := L) (K := K) (xd := xd) (σ0sq := σ0sq) (hσ := hσ)
    hd γ hγj hLn hK hIE
  have hω := P.hω_of_infoEps_52u (L := L) (K := K) (σ0sq := σ0sq) (hσ := hσ) (xd := xd) hd γ hγj hLn hK hIE
  have hnz := P.natΔ_noise L K xd σ0sq hσ hd hD hxD Aw hK
  have hΔ0 : ∀ a, Tendsto (fun n => P.natΔ L K xd σ0sq n a) atTop (𝓝 0) := by
    intro a
    induction a using Fin.lastCases with
    | last => exact hnz.2
    | cast i => exact hΔj i
  have hωa := P.aug_V3Orders_53l L K σ0sq hσ hs hγ 1 ⟨zero_le_one, le_rfl⟩ γ (P.natΔ L K xd σ0sq) hω
  have hA1 := NlBetaAss_52m.aug_53l P hs hγ 1 ⟨zero_le_one, le_rfl⟩ h hCg hg
  have hLAN := (P.aug_52o hs hγ 1 ⟨zero_le_one, le_rfl⟩).nlbeta_lan_gen_53l L K xd σ0sq hσ (augD2ℓ_52o D2ℓ) hA1
    hLn hK (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) hΔ0 hβL hnz hωa A0 hD hxD
  exact P.law_of_star_53l L K xd σ0sq hσ hs hγ A0 Aw uh hSt hLAN h1 hmeas φ Γ hφ hΓ hΓpd

/-- **`thm:semipar`(iv)(c), the limit law, `(τ,β)` jets** ("for example `Δₙ⁻¹(ϑ̂−ϑ₀) ⇒ N(0,Γ⁻¹)` along every
subsequence on which `Γₙ → Γ`"), for the working maximum likelihood estimator with the nuisance fixed at `η₀`,
under the truth `f_⋆`; no input beyond those of `nlbeta_c_paper_53h` and the gradient bound of `h_⋆`. -/
theorem semipar_iv_working_law_53l
    (D2ℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ))
    {Θ Θ' : Set (Fin q → ℝ)} {H H' : Set (P2Vec r)} {βlo βhi : ℝ}
    {γ : Fin q → ℝ} {c C : ℝ} (h : P.NlBetaAss_52m Θ Θ' H H' βlo βhi γ γ' D2ℓ c C)
    {Cg : ℝ} (hCg : 0 ≤ Cg)
    (hg : ∀ ω : EuclideanSpace ℝ (Fin d), ∃ G : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ, HasFDerivAt hs.h G ω ∧
      ‖G‖ ≤ Cg * (GaussianLean.R1.wP γ' ω * (1 + ‖ω‖)⁻¹))
    {CG : ℝ} (hF3 : P.QuNearF3w Θ' γ CG) (h2 : ∀ b : Fin q, b = P.iτ ∨ b = P.iβ)
    {S : Set ℝ} (hS : S ∈ 𝓝 σ0sq) {κ0 : ℝ} (hSκ : ∀ s ∈ S, |Real.log (s / σ0sq)| ≤ κ0)
    (hLn : ∀ n, L n = Lsc P.β0 (K n)) (hK : Tendsto K atTop atTop) :
    ∃ Cs0 : ℝ, ∀ Cs κ : ℝ, Cs0 ≤ Cs → κ0 < κ →
    ∀ (A0 : P2Atoms (q + 1) (r + 1) K) (wN : ℝ → ℝ) (Cn : ℝ), (∀ t, 0 ≤ wN t) → 0 ≤ Cn →
    1 ≤ d → ∀ {D : Set (EuclideanSpace ℝ (Fin d))}, Bornology.IsBounded D → (∀ n j, xd n j ∈ D) →
    ∀ (Ds : P2Design ((P.augW_53l hs hγ).modelG_52m (augD2ℓ_52o D2ℓ) (fun j => GaussianLean.R1.wP (γ j)) L K xd
      ((P.augW_53l hs hγ).natΔ L K xd σ0sq) ((P.augW_53l hs hγ).natΔ_pos L K xd σ0sq) σ0sq hσ κ Cs A0 wN Cn)),
    ∀ {D₂ : Set (EuclideanSpace ℝ (Fin d))}, (interior D₂).Nonempty → ∀ (m : ℕ), d ≤ m →
    2 * P.β0 < 2 * (m : ℝ) + 2 → closeExp d m < 1 - d / (2 * P.β0) → ∀ {Ch : ℝ}, 0 < Ch →
    (∀ᶠ n in atTop, ∀ y ∈ D₂, ∃ i, dist (xd n i) y ≤ Ch * max (K n : ℝ) 1 ^ (-(1 / (d : ℝ)))) →
    Ds.nlbeta → (Ds.fill ∨ Ds.locregBeta) →
    ∀ (Aw : P2Atoms (q + 1) r K) (uh : ℕ → (∀ n, Fin (K n) → ℝ) → P2Vec (q + 1))
      (eh : ℕ → (∀ n, Fin (K n) → ℝ) → P2Vec r),
      ((P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toModel Aw).IsMax
        ((P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toModel Aw).L
        (P.noisyRawSet_52m L (P.natΔ L K xd σ0sq) σ0sq Θ S) {P.η0} uh eh →
      (P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toGauss.IsStageStat uh →
      (∀ n, AEMeasurable (uh n)
        (P.starLaw_53l hs hγ L K xd σ0sq hσ (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq))) →
      ∀ (φ : ℕ → ℕ) (Γ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ), StrictMono φ →
      Tendsto (fun k => ((P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toModel
        Aw).Γn (φ k) P.η0) atTop (𝓝 Γ) → Γ.PosDef →
      TendstoInDistribution (fun k => uh (φ k)) atTop id
        (fun _ => P.starLaw_53l hs hγ L K xd σ0sq hσ (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq))
        (multivariateGaussian 0 Γ⁻¹) := by
  obtain ⟨Cs0, hW⟩ := P.semipar_iv_working_star_53l hs hγ L K xd σ0sq hσ D2ℓ h hCg hg hF3 h2 hS hSκ hLn hK
  refine ⟨Cs0, fun Cs κ hCs hκ A0 wN Cn hwN hCn hd D hD hxD Ds D₂ hD₂ m hmd hβm hm Ch hCh hfill hb hdes
    Aw uh eh hmax hst hmeas φ Γ hφ hΓ hΓpd => ?_⟩
  obtain ⟨h1, hSt⟩ := hW Cs κ hCs hκ A0 wN Cn hwN hCn hd hD hxD Ds hD₂ m hmd hβm hm hCh hfill hb hdes Aw uh eh
    hmax hst
  have hIE := NlBetaAss_52m.infoEps_TB_53l P L K xd D2ℓ σ0sq hσ h hF3 h2 hLn hK Aw hd hD hxD hD₂ m hmd hβm hm
    hCh hfill
  have hγj : ∀ j, 0 ≤ γ j ∧ 2 * γ j ≤ d := fun j => ⟨h.γ_nonneg j, by linarith [h.γ_le j]⟩
  obtain ⟨hΔj, hβL, -⟩ := P.nlbeta_infoEps_rates_52u (L := L) (K := K) (xd := xd) (σ0sq := σ0sq) (hσ := hσ)
    hd γ hγj hLn hK hIE
  have hω := P.hω_of_infoEps_52u (L := L) (K := K) (σ0sq := σ0sq) (hσ := hσ) (xd := xd) hd γ hγj hLn hK hIE
  have hnz := P.natΔ_noise L K xd σ0sq hσ hd hD hxD Aw hK
  have hΔ0 : ∀ a, Tendsto (fun n => P.natΔ L K xd σ0sq n a) atTop (𝓝 0) := by
    intro a
    induction a using Fin.lastCases with
    | last => exact hnz.2
    | cast i => exact hΔj i
  have hωa := P.aug_V3Orders_53l L K σ0sq hσ hs hγ 1 ⟨zero_le_one, le_rfl⟩ γ (P.natΔ L K xd σ0sq) hω
  have hA1 := NlBetaAss_52m.aug_53l P hs hγ 1 ⟨zero_le_one, le_rfl⟩ h hCg hg
  have hLAN := (P.aug_52o hs hγ 1 ⟨zero_le_one, le_rfl⟩).nlbeta_lan_gen_53l L K xd σ0sq hσ (augD2ℓ_52o D2ℓ) hA1
    hLn hK (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) hΔ0 hβL hnz hωa A0 hD hxD
  exact P.law_of_star_53l L K xd σ0sq hσ hs hγ A0 Aw uh hSt hLAN h1 hmeas φ Γ hφ hΓ hΓpd


/-- **`thm:semipar`(iv)(a) in the paper's form, general jets**: the model `ϑ ↦ f_{ϑ,η₀}(1+h_⋆)` is LAN at the truth
`f_⋆` WITH THE SAME `Δₙ` as the working family (its natural norming), and its normalised information differs from
the working `Γₙ` by `o(1)`. Inputs: the working package, `ass:infoeps` of the working family, the gradient bound of
`h_⋆`, locations in a bounded set. -/
theorem semipar_iv_lan_same_J_53l
    (D2ℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ))
    {Θ Θ' : Set (Fin q → ℝ)} {H H' : Set (P2Vec r)} {βlo βhi : ℝ}
    {γ : Fin q → ℝ} {c C : ℝ} (h : P.NlBetaAss_52m Θ Θ' H H' βlo βhi γ γ' D2ℓ c C)
    {Cg : ℝ} (hCg : 0 ≤ Cg)
    (hg : ∀ ω : EuclideanSpace ℝ (Fin d), ∃ G : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ, HasFDerivAt hs.h G ω ∧
      ‖G‖ ≤ Cg * (GaussianLean.R1.wP γ' ω * (1 + ‖ω‖)⁻¹))
    (hLn : ∀ n, L n = Lsc P.β0 (K n)) (hK : Tendsto K atTop atTop)
    (hIE : P.NlBetaInfoEps_52u L K xd σ0sq (fun j => GaussianLean.R1.wP (γ j)))
    (A0 : P2Atoms (q + 1) (r + 1) K) (Aw : P2Atoms (q + 1) r K) (hd : 1 ≤ d) {D : Set (EuclideanSpace ℝ (Fin d))}
    (hD : Bornology.IsBounded D) (hxD : ∀ n j, xd n j ∈ D) :
    (((P.aug_52o hs hγ 1 ⟨zero_le_one, le_rfl⟩).noisyCov L K xd (P.natΔ L K xd σ0sq)
      (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toModel A0).LAN
      (((P.aug_52o hs hγ 1 ⟨zero_le_one, le_rfl⟩).noisyCov L K xd (P.natΔ L K xd σ0sq)
        (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toModel A0).η0 ∧
    Tendsto (fun n => (((P.aug_52o hs hγ 1 ⟨zero_le_one, le_rfl⟩).noisyCov L K xd (P.natΔ L K xd σ0sq)
      (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toModel A0).Γn n
      (((P.aug_52o hs hγ 1 ⟨zero_le_one, le_rfl⟩).noisyCov L K xd (P.natΔ L K xd σ0sq)
        (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toModel A0).η0 -
      ((P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toModel Aw).Γn n P.η0)
      atTop (𝓝 0) := by
  have hγj : ∀ j, 0 ≤ γ j ∧ 2 * γ j ≤ d := fun j => ⟨h.γ_nonneg j, by linarith [h.γ_le j]⟩
  obtain ⟨hΔj, hβL, -⟩ := P.nlbeta_infoEps_rates_52u (L := L) (K := K) (xd := xd) (σ0sq := σ0sq) (hσ := hσ)
    hd γ hγj hLn hK hIE
  have hω := P.hω_of_infoEps_52u (L := L) (K := K) (σ0sq := σ0sq) (hσ := hσ) (xd := xd) hd γ hγj hLn hK hIE
  have hnz := P.natΔ_noise L K xd σ0sq hσ hd hD hxD Aw hK
  have hΔ0 : ∀ a, Tendsto (fun n => P.natΔ L K xd σ0sq n a) atTop (𝓝 0) := by
    intro a
    induction a using Fin.lastCases with
    | last => exact hnz.2
    | cast i => exact hΔj i
  have hωa := P.aug_V3Orders_53l L K σ0sq hσ hs hγ 1 ⟨zero_le_one, le_rfl⟩ γ (P.natΔ L K xd σ0sq) hω
  have hA1 := NlBetaAss_52m.aug_53l P hs hγ 1 ⟨zero_le_one, le_rfl⟩ h hCg hg
  refine ⟨(P.aug_52o hs hγ 1 ⟨zero_le_one, le_rfl⟩).nlbeta_lan_gen_53l L K xd σ0sq hσ (augD2ℓ_52o D2ℓ) hA1
    hLn hK (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) hΔ0 hβL hnz hωa A0 hD hxD, ?_⟩
  have hSt := P.augW_stab_53l L K xd hs hγ σ0sq hσ D2ℓ h hCg hg hLn hK hIE A0 hd hD hxD
  set M1 := ((P.aug_52o hs hγ 1 ⟨zero_le_one, le_rfl⟩).noisyCov L K xd (P.natΔ L K xd σ0sq)
    (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toModel A0 with hM1
  set Ma := ((P.augW_53l hs hγ).noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toModel
    A0 with hMa
  set Mw := (P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toModel Aw with hMw
  have eΓ : ∀ n, M1.Γn n M1.η0 = Ma.Γn n (augJ P.η0 1) := fun n => by
    unfold P2Model.Γn
    exact congrArg _ (P.augT_Info_53l L K xd σ0sq hσ hs hγ (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq)
      A0 A0 n 0 (augJ P.η0 1))
  have eΓw : ∀ n, Ma.Γn n Ma.η0 = Mw.Γn n P.η0 := fun n =>
    P.augW_Γn_53l hs hγ L K xd σ0sq hσ (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) A0 Aw n
  refine hSt.1.congr fun n => ?_
  show Ma.Γn n (augJ P.η0 1) - Ma.Γn n Ma.η0 = M1.Γn n M1.η0 - Mw.Γn n P.η0
  rw [eΓ, eΓw]

/-- **`thm:semipar`(iv)(a) in the paper's form, `(τ,β)` jets**: as `semipar_iv_lan_same_J_53l`, with
`ass:infoeps` of the working family derived (quasi-uniform design). -/
theorem semipar_iv_lan_same_53l
    (D2ℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ))
    {Θ Θ' : Set (Fin q → ℝ)} {H H' : Set (P2Vec r)} {βlo βhi : ℝ}
    {γ : Fin q → ℝ} {c C : ℝ} (h : P.NlBetaAss_52m Θ Θ' H H' βlo βhi γ γ' D2ℓ c C)
    {Cg : ℝ} (hCg : 0 ≤ Cg)
    (hg : ∀ ω : EuclideanSpace ℝ (Fin d), ∃ G : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ, HasFDerivAt hs.h G ω ∧
      ‖G‖ ≤ Cg * (GaussianLean.R1.wP γ' ω * (1 + ‖ω‖)⁻¹))
    {CG : ℝ} (hF3 : P.QuNearF3w Θ' γ CG) (h2 : ∀ b : Fin q, b = P.iτ ∨ b = P.iβ)
    (hLn : ∀ n, L n = Lsc P.β0 (K n)) (hK : Tendsto K atTop atTop)
    (A0 : P2Atoms (q + 1) (r + 1) K) (Aw : P2Atoms (q + 1) r K) (hd : 1 ≤ d) {D : Set (EuclideanSpace ℝ (Fin d))}
    (hD : Bornology.IsBounded D) (hxD : ∀ n j, xd n j ∈ D)
    {D₂ : Set (EuclideanSpace ℝ (Fin d))} (hD₂ : (interior D₂).Nonempty) (m : ℕ) (hmd : d ≤ m)
    (hβm : 2 * P.β0 < 2 * (m : ℝ) + 2) (hm : closeExp d m < 1 - d / (2 * P.β0)) {Ch : ℝ} (hCh : 0 < Ch)
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D₂, ∃ i, dist (xd n i) y ≤ Ch * max (K n : ℝ) 1 ^ (-(1 / (d : ℝ)))) :
    (((P.aug_52o hs hγ 1 ⟨zero_le_one, le_rfl⟩).noisyCov L K xd (P.natΔ L K xd σ0sq)
      (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toModel A0).LAN
      (((P.aug_52o hs hγ 1 ⟨zero_le_one, le_rfl⟩).noisyCov L K xd (P.natΔ L K xd σ0sq)
        (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toModel A0).η0 ∧
    Tendsto (fun n => (((P.aug_52o hs hγ 1 ⟨zero_le_one, le_rfl⟩).noisyCov L K xd (P.natΔ L K xd σ0sq)
      (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toModel A0).Γn n
      (((P.aug_52o hs hγ 1 ⟨zero_le_one, le_rfl⟩).noisyCov L K xd (P.natΔ L K xd σ0sq)
        (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toModel A0).η0 -
      ((P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toModel Aw).Γn n P.η0)
      atTop (𝓝 0) :=
  P.semipar_iv_lan_same_J_53l L K xd σ0sq hσ hs hγ D2ℓ h hCg hg hLn hK
    (NlBetaAss_52m.infoEps_TB_53l P L K xd D2ℓ σ0sq hσ h hF3 h2 hLn hK Aw hd hD hxD hD₂ m hmd hβm hm hCh hfill)
    A0 Aw hd hD hxD


end NlBetaFamily

end MLEJets.NlBeta
