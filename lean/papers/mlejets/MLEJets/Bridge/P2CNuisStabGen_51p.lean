import MLEJets.Bridge.P2NuisStab_51p
import MLEJets.Bridge.P2CNuisC3_51p
import MLEJets.NlBetaLower

/-!
# `thm:lk-main`(c1)–(c3) for the noisy data of an `NlBetaFamily` at a nuisance value

Paper: `supp/part2.tex` l.545 (`ass:nlbeta`(i): the nuisance bounds of sec:nuggetlan hold uniformly), l.570–571
(`prop:nlbeta`(b): stability in the nuisance, `thm:lk-main` (c1)–(c3)), l.596–602 (the verification at `(ϑ₀,η)`);
`supp/notation.tex` l.33–37 (`ass:scorebounds`: `|∂_η log f| ≤ Cw_{γ'}`, second derivatives `≤ Cw_aw_b`, with
`w_a = 1` for `τ` and `β`).

* `NlBetaFamily.NuisDecayScore P η γ' C`: the paper's nuisance bounds at the truth, integrated along `[η₀,η]`:
  `|log f_{ϑ₀,η} − log f_{ϑ₀,η₀}| ≤ Cw_{γ'}` and `|∂ⱼlog f_{ϑ₀,η} − ∂ⱼlog f_{ϑ₀,η₀}| ≤ Cw_{γ'}` for every coordinate
  `j` (the mixed bound `|∂_η∂ⱼlog f| ≤ Cw_jw_{γ'} ≤ Cw_{γ'}`); `2γ' > d`.
* `NlBetaFamily.noisyRepM_hW'`: `HW w_{γ'}` for the concrete noisy representation (copy of `noisyRepM_hW`).
* **`NlBetaFamily.noisy_hypCL4`**: `HypCL4` at `η` for the concrete representation `noisyRepM` with ANY envelopes
  satisfying (E) at `(0,η₀)` (from `LocalM`), derivative symbol at `η` the true one (`dSymbη`), `cₙₐ = ∑ⱼ|cdirₙₐⱼ|`.
* **`NlBetaFamily.noisy_stab_eta`**: (c1), (c2), (c3) and the score transfer under `P_{ϑ₀,η}` for the noisy model
  `(noisyCov …).toModel A` of any `NlBetaFamily`, from `LocalM` and `RegL4` of the representation at `η₀`, `Dr0`
  (the representation's derivative at `(0,η₀)` is the noisy symbol derivative), `cₙₐ → 0`, and `NuisDecayScore` at `η`.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBeta

open Filter Topology MeasureTheory Matrix Metric Set GaussianLean GaussianLean.Skeleton MLEJets.Bridge
open GaussianLean.L2Compression GaussianLean.L2Noisy GaussianLean.L2CosSin
open scoped ENNReal

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

namespace NlBetaFamily

variable {q r : ℕ} (P : NlBetaFamily q r d)

/-- **The paper's nuisance bounds at the truth, integrated along `[η₀,η]`** (`ass:scorebounds`, `ass:nlbeta`(i)). -/
structure NuisDecayScore (η : P2Vec r) (γ' C : ℝ) : Prop where
  gt : (d : ℝ) < 2 * γ'
  dec : ∀ ω : E, |P.ℓ P.ϑ0 η ω - P.ℓ P.ϑ0 P.η0 ω| ≤ C * GaussianLean.R1.wP γ' ω
  score : ∀ (ω : E) (j : Fin q),
    |P.Dℓ P.ϑ0 η ω (Pi.single j 1) - P.Dℓ P.ϑ0 P.η0 ω (Pi.single j 1)| ≤ C * GaussianLean.R1.wP γ' ω

/-- `wP γ ω = wN γ ‖ω‖`. -/
lemma wP_eq_wN (γ : ℝ) (ω : E) : GaussianLean.R1.wP γ ω = wN γ ‖ω‖ := by
  unfold GaussianLean.R1.wP wN; rw [abs_of_nonneg (norm_nonneg ω)]

/-- The noise atoms at radius `t = K^{1/d} > A ≥ 1`: `K w_{γ'}(t)² ≤ A^{d-2γ'}` (copy of `noise_tail_le`). -/
lemma noise_tail_le' (hd : 1 ≤ d) {γ' : ℝ} (hγ' : (d : ℝ) < 2 * γ') (K' : ℕ) {A : ℝ} (hA : 1 ≤ A)
    (hAt : A < ((K' : ℕ) : ℝ) ^ (1 / (d : ℝ))) :
    (K' : ℝ) * wN γ' (((K' : ℕ) : ℝ) ^ (1 / (d : ℝ))) ^ 2 ≤ A ^ ((d : ℝ) - 2 * γ') := by
  set t := ((K' : ℕ) : ℝ) ^ (1 / (d : ℝ))
  have hA0 : 0 < A := zero_lt_one.trans_le hA
  have ht0 : 0 < t := hA0.trans hAt
  have hγ : (d : ℝ) - 2 * γ' ≤ 0 := by linarith
  have hγ0 : 0 ≤ γ' := by have := (Nat.cast_nonneg d : (0 : ℝ) ≤ d); linarith
  have hK : (K' : ℝ) = t ^ (d : ℝ) := by
    rw [← Real.rpow_mul (Nat.cast_nonneg _), one_div_mul_cancel (by exact_mod_cast (show d ≠ 0 by omega)),
      Real.rpow_one]
  have hw : wN γ' t ^ 2 ≤ t ^ (-(2 * γ')) := by
    rw [wN_sq_eq γ' ht0.le]
    exact Real.rpow_le_rpow_of_nonpos ht0 (by linarith) (by linarith)
  calc (K' : ℝ) * wN γ' t ^ 2 ≤ t ^ (d : ℝ) * t ^ (-(2 * γ')) := by
        rw [hK]; exact mul_le_mul_of_nonneg_left hw (by positivity)
    _ = t ^ ((d : ℝ) - 2 * γ') := by rw [← Real.rpow_add ht0]; ring_nf
    _ ≤ A ^ ((d : ℝ) - 2 * γ') := Real.rpow_le_rpow_of_nonpos hA0 hAt.le hγ

variable (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (Δ : ℕ → Fin (q + 1) → ℝ)
  (hΔ : ∀ n a, 0 < Δ n a) (σ0sq : ℝ) (hσ : 0 < σ0sq)
  (DrE : ℕ → (Fin (q + 1) → ℝ) → P2Vec r → (EuclideanSpace ℝ (Fin d) × Fin 2) ⊕ ℕ → ((Fin (q + 1) → ℝ) →L[ℝ] ℝ))
  (D2rE : ℕ → Fin (q + 1) → (Fin (q + 1) → ℝ) → P2Vec r → (EuclideanSpace ℝ (Fin d) × Fin 2) ⊕ ℕ →
    ((Fin (q + 1) → ℝ) →L[ℝ] ℝ))
  (Me : ℕ → Fin (q + 1) → (EuclideanSpace ℝ (Fin d) × Fin 2) ⊕ ℕ → ℝ)

/-- **`HW` for the concrete noisy representation and `w_{γ'}`** (`d ≥ 1`, `2γ' > d`; copy of
`P1ScoreFamily.noisyRepM_hW`). -/
lemma noisyRepM_hW' (hd : 1 ≤ d) {γ' : ℝ} (hγ' : (d : ℝ) < 2 * γ') :
    (P.noisyRepM L K xd Δ hΔ σ0sq hσ DrE D2rE Me).HW (wN γ') := by
  set R := P.noisyRepM L K xd Δ hΔ σ0sq hσ DrE D2rE Me
  have hpos : 0 < γ' := by have := (Nat.cast_nonneg d : (0 : ℝ) ≤ d); linarith
  have hr : (Module.finrank ℝ E : ℝ) < 2 * γ' := by rw [finrank_euclideanSpace_fin]; exact hγ'
  set G : ℝ → E → ℝ := fun A => Set.indicator {ω | A < ‖ω‖} (fun ω => (1 + ‖ω‖) ^ (-(2 * γ'))) with hG
  have hI := integrable_one_add_norm (μ := (volume : Measure E)) hr
  refine ⟨fun t => ⟨wN_nonneg _ t, wN_le_one hpos.le t⟩, (tendsto_rpow_neg_atTop hpos).comp
      (tendsto_atTop_add_const_left _ 1 tendsto_abs_atTop_atTop),
      fun A => 2 * (∫ ω, G A ω) + A ^ ((d : ℝ) - 2 * γ'), ?_, Eventually.of_forall fun n A hA => ?_⟩
  · have h1 := (tendsto_integral_tail_one_add_norm (μ := (volume : Measure E)) hr).const_mul 2
    have h2 : Tendsto (fun A : ℝ => A ^ ((d : ℝ) - 2 * γ')) atTop (𝓝 0) := by
      have := tendsto_rpow_neg_atTop (show 0 < 2 * γ' - d by linarith)
      refine this.congr fun A => ?_; rw [neg_sub]
    have h3 := h1.add h2
    rw [mul_zero, add_zero] at h3
    exact h3
  set t := ((K n : ℕ) : ℝ) ^ (1 / (d : ℝ))
  set S := {z | A < R.ρ n z}
  have hS : MeasurableSet S := measurableSet_lt measurable_const (measurable_radius _)
  have hfull : Integrable (fun p : E × Fin 2 => wN γ' ‖p.1‖ ^ 2) (csMeas volume) := by
    have e : ∀ i : Fin 2, (fun ω : E => wN γ' ‖(ω, i).1‖ ^ 2) = fun ω => (1 + ‖ω‖) ^ (-(2 * γ')) := fun i => by
      funext ω; exact wN_sq_eq γ' (norm_nonneg _)
    exact integrable_csMeas (by rw [e]; exact hI) (by rw [e]; exact hI)
  have hint : Integrable (fun z => wN γ' (R.ρ n z) ^ 2) (R.ν n) :=
    integrable_sumMeas (f := fun z => wN γ' (R.ρ n z) ^ 2) hfull (integrable_natMeas _)
  refine ⟨hint.restrict, ?_⟩
  rw [← integral_indicator hS]
  have hind : Integrable (S.indicator fun z => wN γ' (R.ρ n z) ^ 2) (R.ν n) := hint.indicator hS
  have hi1 : Integrable (fun p : E × Fin 2 => S.indicator (fun z => wN γ' (R.ρ n z) ^ 2) (Sum.inl p))
      (csMeas volume) := (measEmb_inl (Y := ℕ)).integrable_map_iff.1 (hind.mono_measure
        (Measure.le_add_right le_rfl))
  have hint2 : ∫ z, S.indicator (fun z => wN γ' (R.ρ n z) ^ 2) z ∂R.ν n =
      ∫ p, S.indicator (fun z => wN γ' (R.ρ n z) ^ 2) (Sum.inl p) ∂csMeas volume +
        ∫ j, S.indicator (fun z => wN γ' (R.ρ n z) ^ 2) (Sum.inr j) ∂natMeas (K n) :=
    integral_sumMeas (f := S.indicator fun z => wN γ' (R.ρ n z) ^ 2) hi1 (integrable_natMeas _)
  rw [hint2]
  have e2 : ∀ i : Fin 2, (fun ω : E => S.indicator (fun z => wN γ' (R.ρ n z) ^ 2) (Sum.inl (ω, i))) = G A :=
    fun i => by
      funext ω
      show _ = Set.indicator {ω : E | A < ‖ω‖} (fun ω => (1 + ‖ω‖) ^ (-(2 * γ'))) ω
      by_cases hω : A < ‖ω‖
      · rw [Set.indicator_of_mem (show Sum.inl (ω, i) ∈ S from hω),
          Set.indicator_of_mem (show ω ∈ {ω : E | A < ‖ω‖} from hω)]
        exact wN_sq_eq γ' (norm_nonneg _)
      · rw [Set.indicator_of_notMem (show Sum.inl (ω, i) ∉ S from hω),
          Set.indicator_of_notMem (show ω ∉ {ω : E | A < ‖ω‖} from hω)]
  have hGi : Integrable (G A) := hI.indicator (measurableSet_lt measurable_const measurable_norm)
  have h0 : Integrable (fun ω : E => S.indicator (fun z => wN γ' (R.ρ n z) ^ 2) (Sum.inl (ω, 0))) := by
    rw [e2]; exact hGi
  have h1 : Integrable (fun ω : E => S.indicator (fun z => wN γ' (R.ρ n z) ^ 2) (Sum.inl (ω, 1))) := by
    rw [e2]; exact hGi
  have hf : ∫ p, S.indicator (fun z => wN γ' (R.ρ n z) ^ 2) (Sum.inl p) ∂csMeas volume = 2 * ∫ ω, G A ω := by
    rw [integral_csMeas (f := fun p => S.indicator (fun z => wN γ' (R.ρ n z) ^ 2) (Sum.inl p)) h0 h1,
      integral_add h0 h1, e2, e2]; ring
  have hconst : (fun j => S.indicator (fun z => wN γ' (R.ρ n z) ^ 2) (Sum.inr j)) =
      fun _ : ℕ => if A < t then wN γ' t ^ 2 else 0 := by
    funext j
    by_cases h : A < t
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h), Set.indicator_of_mem (show Sum.inr j ∈ S from h)]; rfl
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h), Set.indicator_of_notMem (show Sum.inr j ∉ S from h)]
  have hcount : (natMeas (K n)).real univ = K n := by
    rw [Measure.real, natMeas, Measure.map_apply measurable_from_top MeasurableSet.univ, preimage_univ,
      Measure.count_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin]; simp
  have hn : ∫ j, S.indicator (fun z => wN γ' (R.ρ n z) ^ 2) (Sum.inr j) ∂natMeas (K n) ≤
      A ^ ((d : ℝ) - 2 * γ') := by
    rw [hconst, integral_const, smul_eq_mul, hcount]
    by_cases h : A < t
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h)]; exact noise_tail_le' hd hγ' (K n) hA h
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h), mul_zero]
      exact (Real.rpow_pos_of_pos (zero_lt_one.trans_le hA) _).le
  rw [hf]
  show _ ≤ 2 * (∫ ω, G A ω) + A ^ ((d : ℝ) - 2 * γ')
  linarith

/-- The constants `cₙₐ = ∑ⱼ|cdirₙₐⱼ|` (`0` for the noise coordinate). -/
def cdirSum (n : ℕ) (a : Fin (q + 1)) : ℝ :=
  if h : a = Fin.last q then 0 else ∑ j, |P.cdir L Δ n (a.castPred h) j|

lemma cdirSum_nonneg (n : ℕ) (a : Fin (q + 1)) : 0 ≤ P.cdirSum L Δ n a := by
  unfold cdirSum; split_ifs
  · exact le_rfl
  · exact Finset.sum_nonneg fun _ _ => abs_nonneg _

/-- `|e^t − 1| ≤ e^{|t|}|t|`. -/
lemma abs_exp_sub_one_le' (t : ℝ) : |Real.exp t - 1| ≤ Real.exp |t| * |t| := by
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht, abs_of_nonneg (by linarith [Real.add_one_le_exp t])]
    have h1 := Real.add_one_le_exp (-t)
    have h2 : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos t]
  · rw [abs_of_nonpos ht, abs_of_nonpos (by linarith [Real.exp_le_one_iff.2 ht])]
    have h1 := Real.add_one_le_exp t
    have h2 : 1 ≤ Real.exp (-t) := Real.one_le_exp (by linarith)
    nlinarith

/-- `∂_{u_a}f_{0,η}` is measurable and integrable at every `η` (from `locDom` at `(ϑ₀,η)`). -/
lemma noisyDF_meas_int (n : ℕ) (η : P2Vec r) (a : Fin (q + 1)) :
    Measurable (P.noisyDF L Δ n η a) ∧ Integrable (P.noisyDF L Δ n η a) := by
  unfold noisyDF
  split_ifs with h
  · exact ⟨measurable_const, integrable_zero _ _ _⟩
  · set w := P.cdir L Δ n (a.castPred h)
    refine ⟨(P.measurable_Dℓ _ _ _).mul (Real.measurable_exp.comp (P.meas _ _)), ?_⟩
    obtain ⟨ε, hε, K, s', hs', hK⟩ := P.locDom P.ϑ0 η
    have hK0 : 0 ≤ K := by
      have := (Real.exp_pos (P.ℓ P.ϑ0 η 0)).le.trans (hK P.ϑ0 (mem_ball_self hε) 0).1
      have h1 : 0 < (1 + ‖(0 : E)‖) ^ (-s') := by positivity
      exact nonneg_of_mul_nonneg_left this h1
    refine ((((integrable_logPow_mul 1 hs').const_mul K).const_mul K).const_mul (∑ i, |w i|)).mono'
      ((P.measurable_Dℓ _ _ _).mul (Real.measurable_exp.comp (P.meas _ _))).aestronglyMeasurable
      (Eventually.of_forall fun ω => ?_)
    obtain ⟨hf, hd⟩ := hK P.ϑ0 (mem_ball_self hε) ω
    have hD := abs_clm_le hd w
    have hl0 : 0 ≤ 1 + Real.log (1 + ‖ω‖) := by
      have := Real.log_nonneg (by linarith [norm_nonneg ω] : (1 : ℝ) ≤ 1 + ‖ω‖); linarith
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), pow_one]
    calc |P.Dℓ P.ϑ0 η ω w| * Real.exp (P.ℓ P.ϑ0 η ω)
        ≤ ((∑ i, |w i|) * (K * (1 + Real.log (1 + ‖ω‖)))) * (K * (1 + ‖ω‖) ^ (-s')) :=
          mul_le_mul hD hf (Real.exp_pos _).le (mul_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)
            (mul_nonneg hK0 hl0))
      _ = _ := by ring

/-- **`HypCL4` at `η` for the concrete noisy representation** (any envelopes `Me` with (E) at `(0,η₀)` eventually,
`Dr0` at `(0,η₀)`), with the TRUE derivative symbol at `(0,η)` and `cₙₐ = ∑ⱼ|cdirₙₐⱼ| → 0`. -/
theorem noisy_hypCL4 (hd : 1 ≤ d) {D : Set E} (hD : Bornology.IsBounded D) (hxD : ∀ n j, xd n j ∈ D)
    (hDr0 : ∀ n a z, DrE n 0 P.η0 z (Pi.single a 1) =
      P2CovData.dSymb (P.noisyBase L K xd Δ hΔ σ0sq hσ) n a z)
    (hE0 : (P.noisyRepM L K xd Δ hΔ σ0sq hσ DrE D2rE Me).HE (fun _ => Metric.closedBall 0 0)
      {(P.noisyRepM L K xd Δ hΔ σ0sq hσ DrE D2rE Me).η₀})
    (hc0 : ∀ a, Tendsto (fun n => P.cdirSum L Δ n a) atTop (𝓝 0))
    {η : P2Vec r} {γ' Cη : ℝ} (hN : P.NuisDecayScore η γ' Cη) :
    ∃ C₀ : ℝ, (P.noisyRepM L K xd Δ hΔ σ0sq hσ DrE D2rE Me).HypCL4 (wN γ') C₀ d η
      (P2CovData.dSymbη (P.noisyBase L K xd Δ hΔ σ0sq hσ) η) (P.cdirSum L Δ) := by
  set R := P.noisyRepM L K xd Δ hΔ σ0sq hσ DrE D2rE Me with hRdef
  set Bs := P.noisyBase L K xd Δ hΔ σ0sq hσ
  obtain ⟨C₀, h5⟩ := P.noisyRepM_hF5 L K xd Δ hΔ σ0sq hσ DrE D2rE Me hd hD hxD
  have hw0 : ∀ ω : E, 0 ≤ GaussianLean.R1.wP γ' ω := fun ω => by unfold GaussianLean.R1.wP; positivity
  have hγ0 : 0 ≤ γ' := by have := (Nat.cast_nonneg d : (0 : ℝ) ≤ d); linarith [hN.gt]
  have hw1 : ∀ ω : E, GaussianLean.R1.wP γ' ω ≤ 1 := fun ω => by
    unfold GaussianLean.R1.wP
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg ω]) (by linarith)
  have hCη : 0 ≤ Cη := by
    have h := (abs_nonneg _).trans (hN.dec 0)
    have : 0 < GaussianLean.R1.wP γ' (0 : E) := by unfold GaussianLean.R1.wP; positivity
    exact nonneg_of_mul_nonneg_left h this
  set g : E → ℝ := fun ω => P.ℓ P.ϑ0 η ω - P.ℓ P.ϑ0 P.η0 ω with hg
  have hg1 : ∀ ω, |g ω| ≤ Cη := fun ω => (hN.dec ω).trans (mul_le_of_le_one_right hCη (hw1 ω))
  set K1 : ℝ := Real.exp Cη * Cη
  have hK10 : 0 ≤ K1 := by positivity
  have hrb : ∀ ω : E, |Real.exp (g ω) - 1| ≤ K1 * GaussianLean.R1.wP γ' ω := fun ω =>
    (abs_exp_sub_one_le' _).trans (by
      rw [mul_assoc]
      exact mul_le_mul (Real.exp_le_exp.2 (hg1 ω)) (hN.dec ω) (abs_nonneg _) (Real.exp_pos _).le)
  have hgm : Measurable g := (P.meas _ _).sub (P.meas _ _)
  have hr : ∀ n z, R.r n 0 η z = Sum.elim (fun p : E × Fin 2 => Real.exp (g p.1) - 1) (fun _ => (0 : ℝ)) z :=
    fun n z => by
      cases z with
      | inl p =>
        show Real.exp (P.ℓ (P.cpt L Δ n (WithLp.toLp 2 0)) η p.1) / P.f0 p.1 - 1 = _
        rw [WithLp.toLp_zero, P.cpt_zero, f0, ← Real.exp_sub]
        rfl
      | inr j =>
        show σ0sq * Real.exp (Δ n (Fin.last q) * (0 : Fin (q + 1) → ℝ) (Fin.last q) / σ0sq) / σ0sq - 1 = 0
        simp [hσ.ne']
  have hrm : ∀ n, AEStronglyMeasurable (R.r n 0 η) (R.ν n) := fun n =>
    (((Real.measurable_exp.comp hgm).sub_const 1).comp measurable_fst |>.sumElim
      measurable_const).aestronglyMeasurable.congr (Eventually.of_forall fun z => (hr n z).symm)
  refine ⟨C₀, ⟨fun n => measurable_radius _, hrm, fun n a => ?_, h5,
    P.noisyRepM_hW' L K xd Δ hΔ σ0sq hσ DrE D2rE Me hd hN.gt, ?_, hc0, P.cdirSum_nonneg L Δ, ?_⟩⟩
  · -- measurability of the derivative symbol at `η`
    exact (Measurable.sumElim (((P.noisyDF_meas_int L Δ n η a).1.div P.f0_meas).comp measurable_fst)
      measurable_const).aestronglyMeasurable
  · -- spectrum
    refine ⟨Real.exp (-Cη), Real.exp Cη, Real.exp_pos _, Eventually.of_forall fun n i => ?_⟩
    have hb : BddSymb (R.ν n) (R.r n 0 η) K1 := ⟨hrm n, ae_of_all _ fun z => by
      rw [hr n z]
      cases z with
      | inl p => exact (hrb p.1).trans (mul_le_of_le_one_right hK10 (hw1 _))
      | inr j => simp [hK10]⟩
    refine R.eigen_of_range hb (ae_of_all _ fun z => ?_) i
    rw [hr n z]
    cases z with
    | inl p =>
      show Real.exp (-Cη) ≤ 1 + (Real.exp (g p.1) - 1) ∧ 1 + (Real.exp (g p.1) - 1) ≤ Real.exp Cη
      rw [add_sub_cancel]
      exact ⟨Real.exp_le_exp.2 (by linarith [(abs_le.1 (hg1 p.1)).1]),
        Real.exp_le_exp.2 (by linarith [(abs_le.1 (hg1 p.1)).2])⟩
    | inr j =>
      show Real.exp (-Cη) ≤ 1 + 0 ∧ 1 + 0 ≤ Real.exp Cη
      rw [add_zero]
      exact ⟨Real.exp_le_one_iff.2 (by linarith), Real.one_le_exp (by linarith)⟩
  · -- the integrated nuisance bounds
    refine ⟨max K1 (Cη * Real.exp Cη), le_max_of_le_left hK10, ?_⟩
    filter_upwards [hE0] with n hEn z
    have hE' := hEn 0 (Metric.mem_closedBall_self le_rfl) R.η₀ rfl
    set Kx := max K1 (Cη * Real.exp Cη)
    have hKx1 : K1 ≤ Kx := le_max_left _ _
    have hKx2 : Cη * Real.exp Cη ≤ Kx := le_max_right _ _
    refine ⟨?_, fun a => ?_⟩
    · rw [hr n z]
      cases z with
      | inl p =>
        show |Real.exp (g p.1) - 1| ≤ Kx * wN γ' ‖p.1‖
        rw [← wP_eq_wN]
        exact (hrb p.1).trans (mul_le_mul_of_nonneg_right hKx1 (hw0 _))
      | inr j =>
        show |(0 : ℝ)| ≤ Kx * wN γ' (((K n : ℕ) : ℝ) ^ (1 / (d : ℝ)))
        rw [abs_zero]; exact mul_nonneg (hK10.trans hKx1) (wN_nonneg _ _)
    · have hdr : R.dr n a 0 R.η₀ z = P2CovData.dSymb Bs n a z := hDr0 n a z
      have hM : |P2CovData.dSymb Bs n a z| ≤ R.M n a z := by rw [← hdr]; exact (hE' z).2.2.1 a
      rw [hdr]
      have hM0 : 0 ≤ R.M n a z := (abs_nonneg _).trans hM
      cases z with
      | inr j =>
        show |(if a = Fin.last q then Δ n (Fin.last q) else 0) / σ0sq -
            (if a = Fin.last q then Δ n (Fin.last q) else 0) / σ0sq| ≤ _
        rw [sub_self, abs_zero]
        exact mul_nonneg (hK10.trans hKx1) (mul_nonneg (add_nonneg hM0 (P.cdirSum_nonneg L Δ n a))
          (wN_nonneg _ _))
      | inl p =>
        set ω := p.1
        have hwe : R.ρ n (Sum.inl p) = ‖ω‖ := rfl
        rw [hwe, ← wP_eq_wN]
        show |P.noisyDF L Δ n η a ω / P.f0 ω - P.noisyDF L Δ n P.η0 a ω / P.f0 ω| ≤
          Kx * ((R.M n a (Sum.inl p) + P.cdirSum L Δ n a) * GaussianLean.R1.wP γ' ω)
        have hM' : |P.noisyDF L Δ n P.η0 a ω / P.f0 ω| ≤ R.M n a (Sum.inl p) := hM
        by_cases ha : a = Fin.last q
        · subst ha
          simp only [noisyDF, dite_true, Pi.zero_apply, zero_div, sub_zero, abs_zero]
          exact mul_nonneg (hK10.trans hKx1) (mul_nonneg (add_nonneg hM0 (P.cdirSum_nonneg L Δ n _))
            (hw0 _))
        · set v := P.cdir L Δ n (a.castPred ha)
          have hcs : P.cdirSum L Δ n a = ∑ j, |v j| := by simp [cdirSum, ha, v]
          have e1 : P.noisyDF L Δ n η a ω / P.f0 ω = P.Dℓ P.ϑ0 η ω v * Real.exp (g ω) := by
            simp only [noisyDF, ha, dite_false, f0, v, hg, Real.exp_sub]; ring
          have e0 : P.noisyDF L Δ n P.η0 a ω / P.f0 ω = P.Dℓ P.ϑ0 P.η0 ω v := by
            simp only [noisyDF, ha, dite_false, f0, v]
            field_simp
          rw [e0] at hM'
          rw [e1, e0, hcs]
          -- the score difference
          have hdiff : |P.Dℓ P.ϑ0 η ω v - P.Dℓ P.ϑ0 P.η0 ω v| ≤ (∑ j, |v j|) * (Cη * GaussianLean.R1.wP γ' ω) := by
            have := abs_clm_le (L := P.Dℓ P.ϑ0 η ω - P.Dℓ P.ϑ0 P.η0 ω) (K := Cη * GaussianLean.R1.wP γ' ω)
              (fun j => by simpa using hN.score ω j) v
            simpa using this
          have hsplit : P.Dℓ P.ϑ0 η ω v * Real.exp (g ω) - P.Dℓ P.ϑ0 P.η0 ω v =
              P.Dℓ P.ϑ0 P.η0 ω v * (Real.exp (g ω) - 1) +
                (P.Dℓ P.ϑ0 η ω v - P.Dℓ P.ϑ0 P.η0 ω v) * Real.exp (g ω) := by ring
          rw [hsplit]
          have hexp : Real.exp (g ω) ≤ Real.exp Cη := Real.exp_le_exp.2 ((le_abs_self _).trans (hg1 ω))
          have hS0 : 0 ≤ ∑ j, |v j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
          calc |P.Dℓ P.ϑ0 P.η0 ω v * (Real.exp (g ω) - 1) +
                (P.Dℓ P.ϑ0 η ω v - P.Dℓ P.ϑ0 P.η0 ω v) * Real.exp (g ω)|
              ≤ |P.Dℓ P.ϑ0 P.η0 ω v| * |Real.exp (g ω) - 1| +
                  |P.Dℓ P.ϑ0 η ω v - P.Dℓ P.ϑ0 P.η0 ω v| * Real.exp (g ω) := by
                refine (abs_add_le _ _).trans ?_
                rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
            _ ≤ R.M n a (Sum.inl p) * (K1 * GaussianLean.R1.wP γ' ω) +
                  ((∑ j, |v j|) * (Cη * GaussianLean.R1.wP γ' ω)) * Real.exp Cη := by
                gcongr
                · exact hrb ω
                · exact mul_nonneg hS0 (mul_nonneg hCη (hw0 _))
            _ ≤ Kx * ((R.M n a (Sum.inl p) + ∑ j, |v j|) * GaussianLean.R1.wP γ' ω) := by
                have h1 : R.M n a (Sum.inl p) * (K1 * GaussianLean.R1.wP γ' ω) ≤
                    Kx * (R.M n a (Sum.inl p) * GaussianLean.R1.wP γ' ω) := by
                  rw [show R.M n a (Sum.inl p) * (K1 * GaussianLean.R1.wP γ' ω) =
                    K1 * (R.M n a (Sum.inl p) * GaussianLean.R1.wP γ' ω) by ring]
                  exact mul_le_mul_of_nonneg_right hKx1 (mul_nonneg hM0 (hw0 _))
                have h2 : ((∑ j, |v j|) * (Cη * GaussianLean.R1.wP γ' ω)) * Real.exp Cη ≤
                    Kx * ((∑ j, |v j|) * GaussianLean.R1.wP γ' ω) := by
                  rw [show ((∑ j, |v j|) * (Cη * GaussianLean.R1.wP γ' ω)) * Real.exp Cη =
                    (Cη * Real.exp Cη) * ((∑ j, |v j|) * GaussianLean.R1.wP γ' ω) by ring]
                  exact mul_le_mul_of_nonneg_right hKx2 (mul_nonneg hS0 (hw0 _))
                nlinarith

set_option maxHeartbeats 800000 in
/-- **`thm:lk-main`(c1), (c2), (c3) at a nuisance value `η` for the noisy data of an `NlBetaFamily`**: if the concrete
noisy representation (envelopes `Me`) satisfies `LocalM` and `RegL4` at `η₀`, its derivative at `(0,η₀)` is the noisy
symbol derivative (`Dr0`), `cₙₐ = ∑ⱼ|cdirₙₐⱼ| → 0`, and the paper's nuisance bounds hold at `η` (`NuisDecayScore`,
`2γ' > d`), then for the model `(noisyCov …).toModel A`: `Γₙ(η) − Γₙ(η₀) → 0`, `Zₙ(η) − Zₙ(η₀) → 0` under `P₀` and
under `P_{ϑ₀,η}`, and the data laws at `(ϑ₀,η)` and `(ϑ₀,η₀)` are mutually contiguous. -/
theorem noisy_stab_eta (A : P2Atoms (q + 1) r K) (hd : 1 ≤ d) {D : Set E} (hD : Bornology.IsBounded D)
    (hxD : ∀ n j, xd n j ∈ D)
    (hDr0 : ∀ n a z, DrE n 0 P.η0 z (Pi.single a 1) =
      P2CovData.dSymb (P.noisyBase L K xd Δ hΔ σ0sq hσ) n a z)
    (hL : (P.noisyRepM L K xd Δ hΔ σ0sq hσ DrE D2rE Me).LocalM)
    (hR : (P.noisyRepM L K xd Δ hΔ σ0sq hσ DrE D2rE Me).RegL4)
    (hc0 : ∀ a, Tendsto (fun n => P.cdirSum L Δ n a) atTop (𝓝 0))
    {η : P2Vec r} {γ' Cη : ℝ} (hN : P.NuisDecayScore η γ' Cη) :
    let M := (P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A
    Tendsto (fun n => M.Γn n η - M.Γn n M.η0) atTop (𝓝 0) ∧
    TendstoInMeasure (M.QM M.η0) (fun n ω => M.Z n η ω - M.Z n M.η0 ω) atTop 0 ∧
    P2MutContig (fun n => M.Pn n 0 η) (fun n => M.Pn n 0 M.η0) ∧
    TendstoInMeasure (M.QM η) (fun n ω => M.Z n η ω - M.Z n M.η0 ω) atTop 0 := by
  intro M
  set C := P.noisyCov L K xd Δ hΔ σ0sq hσ
  set Bs := P.noisyBase L K xd Δ hΔ σ0sq hσ
  set R := P.noisyRepM L K xd Δ hΔ σ0sq hσ DrE D2rE Me
  obtain ⟨C₀, hH⟩ := P.noisy_hypCL4 L K xd Δ hΔ σ0sq hσ DrE D2rE Me hd hD hxD hDr0 (hL.2.2 0) hc0 hN
  have hRM := R.repMatConcl_L4c (H := {η}) (fun e => P2CovData.dSymbη Bs e) (fun _ => P.cdirSum L Δ) hL hR
    (fun e he => by rw [Set.mem_singleton_iff.1 he]; exact hH)
  have hW := P.noisyRepM_whitens L K xd Δ hΔ σ0sq hσ DrE D2rE Me
  have hrepD : ∀ᶠ n in atTop, ∀ a, (Bs.W n)⁻¹ * (M.Δ n a • C.dSig n C.η0 a) * ((Bs.W n)⁻¹)ᵀ = R.D n a :=
    Eventually.of_forall fun n a => by
      have e : R.D n a = l2Mat (noisyMeasN volume (C.K n)) (noisyBasisN Bs.f0 (C.x n) (Bs.W n)⁻¹ C.σ0sq)
          (P2CovData.dSymb Bs n a) := by
        simp only [L2Rep.D]
        congr 1
        funext z
        exact hDr0 n a z
      rw [e, ← P2CovData.l2Rep_repD_int Bs n a (P.noisyDF_meas_int L Δ n P.η0 a).1
        (P.noisyDF_meas_int L Δ n P.η0 a).2]
      rfl
  refine p2_stab_of_repMat (M := M) (Sig := fun n u => C.Sig n u C.η0) (dSig := fun n a => C.dSig n C.η0 a)
    (SigN := C.Sig) (dSigN := fun n η a => C.Δ n a • C.dSig n η a) (Eη := R.Eeta)
    (B := fun n a e => l2Mat (R.ν n) (R.φ n) (P2CovData.dSymbη Bs e n a)) (H := {η})
    (C.isCovModel A) hRM (V := Bs.W) (fun n => ⟨Bs.unit n, Bs.eq n⟩)
    (fun n u => (hW n).2.2 u C.η0) hrepD (Set.mem_singleton η) (fun n => ?_)
    (Eventually.of_forall fun n a => ?_)
  · have h := (hW n).2.2 0 η
    simp only [WithLp.toLp_zero] at h
    exact h
  · exact P2CovData.l2Rep_repD_int_eta Bs η n a (P.noisyDF_meas_int L Δ n η a).1 (P.noisyDF_meas_int L Δ n η a).2

end NlBetaFamily

end MLEJets.NlBeta
