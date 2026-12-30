import MLEJets.NlBetaQuC3
import MLEJets.NlBetaRep
import MLEJets.Bridge.Part2CNlOrders_51m

/-!
# `thm:part2`(c): mutual contiguity at every nuisance value (`thm:lk-main`(c3)) for the noisy data

Paper: `supp/part2.tex` l.538 (`H` a compact convex set "with the nuisance bounds of Section sec:nuggetlan"),
l.545 (`ass:nlbeta`(i): "the nuisance satisfies the bounds of Section sec:nuggetlan uniformly"), l.570–571
(`prop:nlbeta`(b): "the stability in the nuisance on which they rest (Theorem thm:lk-main (a), (c1)–(c3))"),
`supp/notation.tex` l.35 (`ass:scorebounds`: `|∂_η log f| ≤ Cw_{γ'}`), sec:nuggetlan l.62.

* `NlBetaFamily.NuisDecay`: the paper's nuisance bound at the truth in integrated form,
  `|log f_{ϑ₀,η} − log f_{ϑ₀,η₀}| ≤ C w_{γ'}` on `H`, `2γ' > d`;
  `NlBetaFamily.NuisScoreBound`: the paper's form (`ass:scorebounds`, the `η`-derivative of `log f_{ϑ₀,·}` on an
  open convex `H' ⊇ H` bounded by `C w_{γ'}`), and **`NuisScoreBound.nuisDecay`** (mean value inequality on `H'`).
* **`NlBetaFamily.noisy_mutContig_eta`**: `thm:lk-main`(c3) for the noisy data of ANY `NlBetaFamily` (any centring,
  any norming, locations in a bounded set, repeats allowed): `P_{ϑ₀,η}` and `P₀` are mutually contiguous at every `η`
  of the nuisance bound (`mutContig_of_l2_bdd` on the concrete noisy representation `noisyRepM`; the Christoffel
  weight is bounded on the field part, `noisyRepM_chrW_le`, and the noise symbol vanishes at `u = 0`).
* `NlBetaFamily.noisy_p2MutContig_eta`: the same as `P2MutContig` of the skeleton model `toModel A`.
* **`linkNlBeta_nuisDecay`**: the affine-link (any link) Matérn family satisfies the nuisance bound with `γ' = 2` at
  EVERY nuisance value (`|log(a+|ω|²) − log(a₀+|ω|²)| ≤ |a−a₀|/(min(a,a₀)+|ω|²)`), so `2γ' > d` iff `d ≤ 3`: the
  paper's case where the range is a nuisance (supp/part2.tex l.556–557: "For (iv) with `d ≤ 3`, where the range is a
  nuisance").
* **`MLEJets.NlBetaW.affModelK_p2MutContig_eta`**: for the model of `thm:part2`(c) (`affModelK`, link `Wq.data`) in
  `d ≤ 3`: `P2MutContig (P_{ϑ₀,η}) (P_{ϑ₀,η₀})` for EVERY `η` (the third conjunct of `P2LkMain.c`), no hypothesis
  beyond the design in a bounded set.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBeta

open Filter Topology MeasureTheory Matrix Metric Set GaussianLean GaussianLean.Skeleton MLEJets.Bridge
open GaussianLean.Skeleton.LK GaussianLean.R1 GaussianLean.L2Compression GaussianLean.L2Noisy
open scoped ENNReal

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

namespace NlBetaFamily

variable {q r : ℕ} (P : NlBetaFamily q r d)

/-- **The paper's nuisance bound at the truth, integrated form**: on `H`, `|log f_{ϑ₀,η} − log f_{ϑ₀,η₀}| ≤ C w_{γ'}`
with `2γ' > d` (`ass:scorebounds`, `|∂_η log f| ≤ Cw_{γ'}`, integrated over the bounded convex `H ∋ η₀`). -/
structure NuisDecay (H : Set (P2Vec r)) (γ' C : ℝ) : Prop where
  gt : (d : ℝ) < 2 * γ'
  dec : ∀ η ∈ H, ∀ ω : E, |P.ℓ P.ϑ0 η ω - P.ℓ P.ϑ0 P.η0 ω| ≤ C * GaussianLean.R1.wP γ' ω

/-- **The paper's nuisance score bound at the truth** (`ass:scorebounds`, supp/notation.tex l.35): on an open convex
`H'` containing `η₀` and `H`, `η ↦ log f_{ϑ₀,η}(ω)` is differentiable with `‖∂_η log f‖ ≤ C w_{γ'}`, `2γ' > d`, and
`H'` is bounded (radius `RH`). -/
structure NuisScoreBound (H H' : Set (P2Vec r)) (γ' C RH : ℝ) : Prop where
  gt : (d : ℝ) < 2 * γ'
  convex : Convex ℝ H'
  sub : H ⊆ H'
  mem : P.η0 ∈ H'
  bd : ∀ η ∈ H', ‖η - P.η0‖ ≤ RH
  deriv : ∀ η ∈ H', ∀ ω : E, ∃ D : P2Vec r →L[ℝ] ℝ, HasFDerivWithinAt (fun e => P.ℓ P.ϑ0 e ω) D H' η ∧
    ‖D‖ ≤ C * GaussianLean.R1.wP γ' ω

/-- The score form of the nuisance bound gives the integrated form (mean value inequality on the convex `H'`). -/
theorem NuisScoreBound.nuisDecay {H H' : Set (P2Vec r)} {γ' C RH : ℝ} (h : P.NuisScoreBound H H' γ' C RH) :
    P.NuisDecay H γ' (C * RH) := by
  refine ⟨h.gt, fun η hη ω => ?_⟩
  classical
  choose D hD hDb using fun e he => h.deriv e he ω
  have hmv := h.convex.norm_image_sub_le_of_norm_hasFDerivWithin_le (f := fun e => P.ℓ P.ϑ0 e ω)
    (f' := fun e => if he : e ∈ H' then D e he else 0) (C := C * GaussianLean.R1.wP γ' ω)
    (fun e he => by simpa [he] using hD e he) (fun e he => by simpa [he] using hDb e he) h.mem (h.sub hη)
  rw [Real.norm_eq_abs] at hmv
  have hC : 0 ≤ C * GaussianLean.R1.wP γ' ω := (norm_nonneg _).trans (hDb _ h.mem)
  calc _ ≤ C * GaussianLean.R1.wP γ' ω * ‖η - P.η0‖ := hmv
    _ ≤ C * GaussianLean.R1.wP γ' ω * RH := mul_le_mul_of_nonneg_left (h.bd η (h.sub hη)) hC
    _ = C * RH * GaussianLean.R1.wP γ' ω := by ring

variable (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (Δ : ℕ → Fin (q + 1) → ℝ) (hΔ : ∀ n a, 0 < Δ n a)
  (σ0sq : ℝ) (hσ : 0 < σ0sq)

/-- **`thm:lk-main`(c3) for the noisy data, at a nuisance value with the paper's nuisance bound**: if
`|log f_{ϑ₀,η} − log f_{ϑ₀,η₀}| ≤ C_ηw_{γ'}` with `2γ' > d` and the locations lie in a bounded set (repeats allowed),
then `P₀` and `P_{ϑ₀,η}` are mutually contiguous (any centring `Lₙ`, any norming `Δₙ`). -/
theorem noisy_mutContig_eta {D : Set E} (hD : Bornology.IsBounded D) (hxD : ∀ n j, xd n j ∈ D) {η : P2Vec r}
    {Cη γ' : ℝ} (hγ' : (d : ℝ) < 2 * γ') (hdec : ∀ ω, |P.ℓ P.ϑ0 η ω - P.ℓ P.ϑ0 P.η0 ω| ≤ Cη * GaussianLean.R1.wP γ' ω) :
    AsymptoticStats.MutContig (Pb (P.noisyCov L K xd Δ hΔ σ0sq hσ).covData.toExper
      (P.noisyCov L K xd Δ hΔ σ0sq hσ).covData.toExper.η₀)
      (Pb (P.noisyCov L K xd Δ hΔ σ0sq hσ).covData.toExper η) := by
  have hw0 : ∀ ω : E, 0 ≤ GaussianLean.R1.wP γ' ω := fun ω => by unfold GaussianLean.R1.wP; positivity
  have hw1 : ∀ ω : E, GaussianLean.R1.wP γ' ω ≤ 1 := fun ω => by
    have hγ0 : 0 ≤ γ' := by have := (Nat.cast_nonneg d : (0 : ℝ) ≤ d); linarith
    unfold GaussianLean.R1.wP
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg ω]) (by linarith)
  have hCη : 0 ≤ Cη := by
    have h := (abs_nonneg _).trans (hdec 0)
    have : 0 < GaussianLean.R1.wP γ' (0 : E) := by unfold GaussianLean.R1.wP; positivity
    exact nonneg_of_mul_nonneg_left h this
  have hΔ1 : ∀ ω, |P.ℓ P.ϑ0 η ω - P.ℓ P.ϑ0 P.η0 ω| ≤ Cη := fun ω =>
    (hdec ω).trans (mul_le_of_le_one_right hCη (hw1 ω))
  have hexp : ∀ t : ℝ, |Real.exp t - 1| ≤ Real.exp |t| * |t| := fun t => by
    rcases le_total 0 t with ht | ht
    · rw [abs_of_nonneg ht, abs_of_nonneg (by linarith [Real.add_one_le_exp t])]
      have h1 := Real.add_one_le_exp (-t)
      have h2 : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add]; simp
      nlinarith [Real.exp_pos t]
    · rw [abs_of_nonpos ht, abs_of_nonpos (by linarith [Real.exp_le_one_iff.2 ht])]
      have h1 := Real.add_one_le_exp t
      have h2 : 1 ≤ Real.exp (-t) := Real.one_le_exp (by linarith)
      nlinarith
  set K1 : ℝ := Real.exp Cη * Cη with hK1
  have hK10 : 0 ≤ K1 := by positivity
  set R := P.noisyRepM L K xd Δ hΔ σ0sq hσ (fun _ _ _ _ => 0) (fun _ _ _ _ _ => 0) (fun _ _ _ => 0) with hRdef
  obtain ⟨C₀, hC₀, hchr⟩ := P.noisyRepM_chrW_le L K xd Δ hΔ σ0sq hσ (fun _ _ _ _ => 0) (fun _ _ _ _ _ => 0)
    (fun _ _ _ => 0) hD hxD
  set g : E → ℝ := fun ω => Real.exp (P.ℓ P.ϑ0 η ω - P.ℓ P.ϑ0 P.η0 ω) - 1 with hg
  have hr : ∀ n z, R.r n 0 η z = Sum.elim (fun p : E × Fin 2 => g p.1) (fun _ => (0 : ℝ)) z := fun n z => by
    cases z with
    | inl p =>
      show Real.exp (P.ℓ (P.cpt L Δ n (WithLp.toLp 2 0)) η p.1) / P.f0 p.1 - 1 = g p.1
      rw [WithLp.toLp_zero, P.cpt_zero, f0, ← Real.exp_sub]
    | inr j =>
      show σ0sq * Real.exp (Δ n (Fin.last q) * (0 : Fin (q + 1) → ℝ) (Fin.last q) / σ0sq) / σ0sq - 1 = 0
      simp [hσ.ne']
  have hrb : ∀ ω : E, |g ω| ≤ K1 * GaussianLean.R1.wP γ' ω := fun ω => (hexp _).trans (by
    rw [hK1, mul_assoc]
    exact mul_le_mul (Real.exp_le_exp.2 (hΔ1 ω)) (hdec ω) (abs_nonneg _) (Real.exp_pos _).le)
  have hgm : Measurable g := (Real.measurable_exp.comp ((P.meas _ _).sub (P.meas _ _))).sub_const 1
  have hwsq : Integrable fun ω : E => (1 + ‖ω‖) ^ (-(2 * γ')) :=
    integrable_one_add_norm (by rw [finrank_euclideanSpace_fin]; exact hγ')
  have hwsq' : ∀ ω : E, GaussianLean.R1.wP γ' ω ^ 2 = (1 + ‖ω‖) ^ (-(2 * γ')) := fun ω => by
    unfold GaussianLean.R1.wP
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith [norm_nonneg ω])]
    ring_nf
  have hpt : ∀ ω : E, g ω ^ 2 ≤ K1 ^ 2 * (1 + ‖ω‖) ^ (-(2 * γ')) := fun ω => by
    rw [← hwsq', ← mul_pow, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hrb ω) 2
  refine mutContig_of_l2_bdd (CovData.isCovExper_toExper _) (R := R)
    (P.noisyRepM_whitens L K xd Δ hΔ σ0sq hσ _ _ _) rfl (B := K1)
    (c := Real.exp (-Cη)) (C' := Real.exp Cη) (K := 2 * (K1 ^ 2 * ∫ ω : E, (1 + ‖ω‖) ^ (-(2 * γ')) * C₀))
    (Real.exp_pos _) (Eventually.of_forall fun n => ⟨⟨?_, ae_of_all _ fun z => ?_⟩, ae_of_all _ fun z => ?_, ?_⟩)
  · have hm : Measurable (Sum.elim (fun p : E × Fin 2 => g p.1) (fun _ : ℕ => (0 : ℝ))) :=
      (hgm.comp measurable_fst).sumElim measurable_const
    exact hm.aestronglyMeasurable.congr (Eventually.of_forall fun z => (hr n z).symm)
  · rw [hr n z]
    cases z with
    | inl p => exact (hrb p.1).trans (mul_le_of_le_one_right hK10 (hw1 _))
    | inr j => simp [hK10]
  · rw [hr n z]
    cases z with
    | inl p =>
      show Real.exp (-Cη) ≤ 1 + g p.1 ∧ 1 + g p.1 ≤ Real.exp Cη
      simp only [hg, add_sub_cancel]
      exact ⟨Real.exp_le_exp.2 (by linarith [(abs_le.1 (hΔ1 p.1)).1]),
        Real.exp_le_exp.2 (by linarith [(abs_le.1 (hΔ1 p.1)).2])⟩
    | inr j =>
      show Real.exp (-Cη) ≤ 1 + 0 ∧ 1 + 0 ≤ Real.exp Cη
      rw [add_zero]
      exact ⟨Real.exp_le_one_iff.2 (by linarith), Real.one_le_exp (by linarith)⟩
  · have hfun : (fun z => R.r n 0 η z ^ 2 * chrW (R.φ n) z) =
        fun z => Sum.elim (fun p : E × Fin 2 => g p.1 ^ 2) (fun _ => (0 : ℝ)) z * chrW (R.φ n) z := by
      funext z; rw [hr n z]; cases z <;> simp
    rw [hfun]
    have hint : Integrable (fun ω : E => g ω ^ 2 * C₀) := by
      refine (hwsq.const_mul (K1 ^ 2) |>.mul_const C₀).mono' ((hgm.pow_const 2).mul_const C₀).aestronglyMeasurable
        (Eventually.of_forall fun ω => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) hC₀)]
      exact mul_le_mul_of_nonneg_right (hpt ω) hC₀
    have key := integral_elim_mul_chrW_noisyMeasN_le (μ := (volume : Measure E)) (N := K n) (R.φ n)
      (h := fun ω => g ω ^ 2) (Pf := fun _ => C₀) (c := 0) (fun ω => sq_nonneg _) le_rfl
      (fun p => ((hchr n).1 p).trans (min_le_left _ _)) (hchr n).2 hint
    refine (le_of_eq_of_le rfl key).trans ?_
    rw [zero_mul, add_zero]
    refine mul_le_mul_of_nonneg_left ?_ zero_le_two
    calc ∫ ω, g ω ^ 2 * C₀ ≤ ∫ ω : E, K1 ^ 2 * (1 + ‖ω‖) ^ (-(2 * γ')) * C₀ :=
          integral_mono hint ((hwsq.const_mul (K1 ^ 2)).mul_const C₀) fun ω =>
            mul_le_mul_of_nonneg_right (hpt ω) hC₀
      _ = K1 ^ 2 * ∫ ω : E, (1 + ‖ω‖) ^ (-(2 * γ')) * C₀ := by
          rw [← integral_const_mul]; congr 1; funext ω; ring

/-- **(c3) as `P2MutContig` of the skeleton model** `(noisyCov …).toModel A`: the laws `P_{ϑ₀,η}` and `P_{ϑ₀,η₀}` of
the data vectors are mutually contiguous. -/
theorem noisy_p2MutContig_eta (A : P2Atoms (q + 1) r K) {D : Set E} (hD : Bornology.IsBounded D)
    (hxD : ∀ n j, xd n j ∈ D) {η : P2Vec r} {Cη γ' : ℝ} (hγ' : (d : ℝ) < 2 * γ')
    (hdec : ∀ ω, |P.ℓ P.ϑ0 η ω - P.ℓ P.ϑ0 P.η0 ω| ≤ Cη * GaussianLean.R1.wP γ' ω) :
    P2MutContig (fun n => ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).Pn n 0 η)
      (fun n => ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).Pn n 0 ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).η0) := by
  have h := P.noisy_mutContig_eta L K xd Δ hΔ σ0sq hσ hD hxD hγ' hdec
  have hm : ∀ n, Measurable (WithLp.ofLp : EuclideanSpace ℝ (Fin (K n)) → (Fin (K n) → ℝ)) := fun n =>
    (PiLp.continuous_ofLp 2 _).measurable
  have e : ∀ n (e' : P2Vec r) (A' : Set (Fin (K n) → ℝ)), MeasurableSet A' →
      ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).Pn n 0 e' A' =
        Pb (P.noisyCov L K xd Δ hΔ σ0sq hσ).covData.toExper e' n (WithLp.ofLp ⁻¹' A') := fun n e' A' hA' => by
    show (ProbabilityTheory.multivariateGaussian 0 _).map WithLp.ofLp A' = ProbabilityTheory.multivariateGaussian 0 _ _
    rw [Measure.map_apply (hm n) hA']
    rfl
  constructor
  · intro A' hA' hlim
    simp only [e _ _ _ (hA' _)] at hlim ⊢
    exact h.2 (fun n => WithLp.ofLp ⁻¹' A' n) hlim
  · intro A' hA' hlim
    simp only [e _ _ _ (hA' _)] at hlim ⊢
    exact h.1 (fun n => WithLp.ofLp ⁻¹' A' n) hlim

end NlBetaFamily

end MLEJets.NlBeta

namespace MLEJets.NlBeta

open Filter Topology MeasureTheory Set GaussianLean GaussianLean.Skeleton MLEJets.Bridge

variable {d : ℕ}

/-- `|log u − log v| ≤ |u − v|/min(u,v)` for `u, v > 0`. -/
lemma abs_log_sub_log_le_div_min {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    |Real.log u - Real.log v| ≤ |u - v| / min u v := by
  have hm : 0 < min u v := lt_min hu hv
  rw [abs_le]
  constructor
  · -- log v − log u ≤ (v − u)/u
    have h := Real.log_le_sub_one_of_pos (div_pos hv hu)
    rw [Real.log_div hv.ne' hu.ne'] at h
    have h2 : v / u - 1 = (v - u) / u := by field_simp
    have h3 : (v - u) / u ≤ |u - v| / min u v := by
      rw [abs_sub_comm]
      exact div_le_div₀ (abs_nonneg _) (le_abs_self _) hm (min_le_left _ _)
    linarith
  · have h := Real.log_le_sub_one_of_pos (div_pos hu hv)
    rw [Real.log_div hu.ne' hv.ne'] at h
    have h2 : u / v - 1 = (u - v) / v := by field_simp
    have h3 : (u - v) / v ≤ |u - v| / min u v :=
      div_le_div₀ (abs_nonneg _) (le_abs_self _) hm (min_le_right _ _)
    linarith

variable {r : ℕ} (a : P2Vec r → ℝ) {βm β0 : ℝ} (B : SmLinkData βm β0) (ha : ∀ η, 0 < a η)
  (hdm : (d : ℝ) < 2 * βm) (hmβ : βm < β0) (τ0 : ℝ) (η0 : P2Vec r)

/-- **The nuisance bound for the link Matérn family, at every nuisance value**: with `f = e^τ(a(η)+|ω|²)^{-b(β)}`,
`|log f_{ϑ₀,η} − log f_{ϑ₀,η₀}| ≤ C_η(1+|ω|)^{-2}`, `C_η = β₀|a(η) − a(η₀)|/(min(a(η),a(η₀),1)/2)` (the paper's
`|∂_α log f| ≤ Cw_{γ'}` with `γ' = 2`). -/
theorem linkNlBeta_nuisDecay (η : P2Vec r) (ω : EuclideanSpace ℝ (Fin d)) :
    |(linkNlBeta a B ha hdm hmβ τ0 η0).ℓ (linkNlBeta a B ha hdm hmβ τ0 η0).ϑ0 η ω -
      (linkNlBeta a B ha hdm hmβ τ0 η0).ℓ (linkNlBeta a B ha hdm hmβ τ0 η0).ϑ0
        (linkNlBeta a B ha hdm hmβ τ0 η0).η0 ω| ≤
      (|β0| * |a η - a η0| / (min (min (a η) (a η0)) 1 / 2)) * GaussianLean.R1.wP 2 ω := by
  show |linkEll a B ![τ0, β0] η ω - linkEll a B ![τ0, β0] η0 ω| ≤ _
  simp only [linkEll, Matrix.cons_val_zero, Matrix.cons_val_one, B.self]
  set x := ‖ω‖
  have hx : 0 ≤ x := norm_nonneg _
  have hm0 : 0 < min (a η) (a η0) := lt_min (ha η) (ha η0)
  have hc : 0 < min (min (a η) (a η0)) 1 / 2 := by have := lt_min hm0 one_pos; positivity
  obtain ⟨hlo, -⟩ := sq_two_sided hm0 x hx
  have hu : 0 < a η + x ^ 2 := by have := ha η; positivity
  have hv : 0 < a η0 + x ^ 2 := by have := ha η0; positivity
  have hlog := abs_log_sub_log_le_div_min hu hv
  have hmin : min (min (a η) (a η0)) 1 / 2 * (1 + x) ^ 2 ≤ min (a η + x ^ 2) (a η0 + x ^ 2) := by
    refine hlo.trans ?_
    rw [min_add_add_right]
  have hw : GaussianLean.R1.wP 2 ω = ((1 + x) ^ 2)⁻¹ := by
    unfold GaussianLean.R1.wP
    rw [Real.rpow_neg (by positivity), Real.rpow_two]
  have hdiff : (a η + x ^ 2) - (a η0 + x ^ 2) = a η - a η0 := by ring
  rw [hdiff] at hlog
  have e : τ0 - β0 * Real.log (a η + x ^ 2) - (τ0 - β0 * Real.log (a η0 + x ^ 2)) =
      -(β0 * (Real.log (a η + x ^ 2) - Real.log (a η0 + x ^ 2))) := by ring
  rw [e, abs_neg, abs_mul, hw]
  have hp : 0 < (1 + x) ^ 2 := by positivity
  calc |β0| * |Real.log (a η + x ^ 2) - Real.log (a η0 + x ^ 2)|
      ≤ |β0| * (|a η - a η0| / min (a η + x ^ 2) (a η0 + x ^ 2)) :=
        mul_le_mul_of_nonneg_left hlog (abs_nonneg _)
    _ ≤ |β0| * (|a η - a η0| / (min (min (a η) (a η0)) 1 / 2 * (1 + x) ^ 2)) := by
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hmin
    _ = |β0| * |a η - a η0| / (min (min (a η) (a η0)) 1 / 2) * ((1 + x) ^ 2)⁻¹ := by
        field_simp

/-- **`ass:scorebounds` nuisance bound for the link Matérn family in `d ≤ 3`**: `NuisDecay` on every bounded-`a` set,
with `γ' = 2` (`2γ' = 4 > d`). -/
theorem linkNlBeta_nuisDecay_le3 (hd3 : d ≤ 3) (η : P2Vec r) :
    (linkNlBeta a B ha hdm hmβ τ0 η0).NuisDecay {η} 2
      (|β0| * |a η - a η0| / (min (min (a η) (a η0)) 1 / 2)) :=
  ⟨by have : (d : ℝ) ≤ 3 := by exact_mod_cast hd3
      linarith, fun e he ω => by
    rw [Set.mem_singleton_iff.1 he]; exact linkNlBeta_nuisDecay a B ha hdm hmβ τ0 η0 η ω⟩

end MLEJets.NlBeta

namespace MLEJets.NlBetaW

open MLEJets.NlBeta
open Filter Topology MeasureTheory Set GaussianLean GaussianLean.Skeleton MLEJets.Bridge

variable {d : ℕ} {r : ℕ} (a : P2Vec r → ℝ) {βm β0 : ℝ} (ha : ∀ η, 0 < a η) (hdm : (d : ℝ) < 2 * βm)
  (hmβ : βm < β0) (Wq : WPar βm β0) (τ0 : ℝ) (η0 : P2Vec r)

/-- **`thm:part2`(c), `thm:lk-main`(c3) at every nuisance value, `d ≤ 3`**: for the model of `thm:part2`(c)
(`affModelK`, the range-type nuisance `a(η)` held as a nuisance, as the paper does for `d ≤ 3`), the laws of the data
at `(ϑ₀,η)` and `(ϑ₀,η₀)` are mutually contiguous for EVERY `η`, on every design with locations in a bounded set
(repeats allowed). -/
theorem affModelK_p2MutContig_eta (hd3 : d ≤ 3) (s : ℝ) (L : ℕ → ℝ) (K : ℕ → ℕ)
    (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (σ0sq : ℝ) (hσ : 0 < σ0sq)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hxD : ∀ n j, xd n j ∈ D)
    (A0 : P2Atoms (2 + 1) r K) (w : ℝ → ℝ) (Cn : ℝ) (η : P2Vec r) :
    P2MutContig (fun n => (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).Pn n 0 η)
      (fun n => (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).Pn n 0
        (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).η0) :=
  (linkNlBeta a Wq.data ha hdm hmβ τ0 η0).noisy_p2MutContig_eta L K xd _ _ σ0sq hσ _ hD hxD
    (linkNlBeta_nuisDecay_le3 a Wq.data ha hdm hmβ τ0 η0 hd3 η).gt
    (fun ω => linkNlBeta_nuisDecay a Wq.data ha hdm hmβ τ0 η0 η ω)

end MLEJets.NlBetaW
