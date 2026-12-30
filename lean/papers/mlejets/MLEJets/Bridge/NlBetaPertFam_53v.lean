import MLEJets.Bridge.NlBetaAssH2_53o

/-!
# a GENUINE nuisance — the perturbed family `ℓ'(ϑ,η,ω) = ℓ(ϑ,ω) + η·g(ω)` satisfies the package

Paper: `supp/part2.tex` l.540–560 (`ass:nlbeta` (i)–(iv)), `supp/notation.tex` ass:scorebounds (l.33–37).

For any family `P` with a trivial nuisance (`r = 0`) under `NlBetaAss_52m`, and any even measurable `g` with
`|g| ≤ C_g w_{γ'}` and `|∇g| ≤ C_g(1+|ω|)^{-1}`, the family `pertFam P g` (`r = 1`, `η₀ = 0`,
`ℓ'(ϑ,η,ω) = ℓ(ϑ,ω) + η₁g(ω)`) is a genuine one-parameter nuisance family:

* `min_sq_pert_53v`, `sep_int_53v`, `decay_53v`: the analytic inputs of the band separation under perturbation:
  `min((x+δ)²,1) ≥ min(x²,1)/2 − δ²`; on the band `{K/2 ≤ |ω| ≤ K}`, `|δ| ≤ ρC_g(K/2)^{-γ'}`, whose square times
  `(log K)²` tends to `0`;
* **`pert_nlBetaAss_53v`**: `NlBetaAss_52m` for `pertFam P g` on `H = B̄(0,ρ)`, `H' = B(0,2ρ)` (`ass:nlbeta`(iii)
  `sep` at every `η ∈ H` by perturbation of `sep` at `η₀`; the two-sided bound with `e^{±2ρC_g}`; the nuisance score
  `g·e₁*`; everything at `η₀` unchanged);
* **`pert_nlBetaAssH2_53v`**: the extended package `NlBetaAssH2_53o` with `Dηℓ = g·e₁*` (non-zero whenever `g ≠ 0`);
* `pert_quNearF3w_53v`, `pert_rawInfo_53v`, **`pert_infoEps_53v`**: `QuNearF3w` and ass:infoeps transfer from `P`
  (the model at `η₀` is that of `P`).

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.Bridge.R53v

open MeasureTheory Filter Topology Set Metric GaussianLean GaussianLean.Skeleton MLEJets.NlBeta MLEJets.NlBeta.NlBetaFamily

/-! ### Analytic lemmas -/

lemma min_sq_pert (x δ : ℝ) : min (x ^ 2) 1 / 2 - δ ^ 2 ≤ min ((x + δ) ^ 2) 1 := by
  have h0 : x ^ 2 / 2 - δ ^ 2 ≤ (x + δ) ^ 2 := by nlinarith [sq_nonneg (x + 2 * δ)]
  rcases le_total (x ^ 2) 1 with h | h
  · rw [min_eq_left h]
    exact le_min h0 (by nlinarith [sq_nonneg δ])
  · rw [min_eq_right h]
    exact le_min (by linarith) (by nlinarith [sq_nonneg δ])

lemma decay {s : ℝ} (hs : 0 < s) (A ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ K : ℝ in atTop, A * ((K / 2) ^ (-(2 * s))) ^ 2 * Real.log K ^ 2 ≤ ε := by
  set B := |A| * (1 + 1 / s) ^ 2 with hB
  have hB0 : 0 ≤ B := by positivity
  have ht : Tendsto (fun K : ℝ => (K / 2) ^ s) atTop atTop :=
    (tendsto_rpow_atTop hs).comp (tendsto_id.atTop_div_const two_pos)
  filter_upwards [ht.eventually_ge_atTop (max 1 (Real.sqrt (B / ε))), eventually_ge_atTop (2 : ℝ)] with K hu hK
  set t := K / 2 with htdef
  have ht1 : 1 ≤ t := by rw [htdef]; linarith
  have ht0 : 0 < t := by linarith
  set u := t ^ s with hudef
  have hu1 : 1 ≤ u := le_trans (le_max_left _ _) hu
  have hu0 : 0 < u := by linarith
  have hsq : Real.sqrt (B / ε) ≤ u := le_trans (le_max_right _ _) hu
  have hBu : B / ε ≤ u ^ 2 := by
    have := Real.sq_sqrt (div_nonneg hB0 hε.le)
    nlinarith [Real.sqrt_nonneg (B / ε)]
  have hpow : t ^ (-(2 * s)) = (u ^ 2)⁻¹ := by
    rw [Real.rpow_neg ht0.le, hudef, ← Real.rpow_natCast, ← Real.rpow_mul ht0.le]
    ring_nf
  have hlogK : Real.log K = Real.log 2 + Real.log t := by
    rw [htdef, Real.log_div (by linarith) (by norm_num)]; ring
  have hlt : Real.log t ≤ u / s := by rw [hudef]; exact Real.log_le_rpow_div ht0.le hs
  have hlt0 : 0 ≤ Real.log t := Real.log_nonneg ht1
  have hl2 : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9; linarith
  have hl20 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hlog : Real.log K ≤ (1 + 1 / s) * u := by
    rw [hlogK]
    have : u / s = (1 / s) * u := by ring
    nlinarith
  have hlogK0 : 0 ≤ Real.log K := by rw [hlogK]; positivity
  have hlogsq : Real.log K ^ 2 ≤ (1 + 1 / s) ^ 2 * u ^ 2 := by
    have := pow_le_pow_left₀ hlogK0 hlog 2
    rw [mul_pow] at this; exact this
  rw [hpow]
  have hu2 : 0 < u ^ 2 := by positivity
  calc A * ((u ^ 2)⁻¹) ^ 2 * Real.log K ^ 2 ≤ |A| * ((u ^ 2)⁻¹) ^ 2 * ((1 + 1 / s) ^ 2 * u ^ 2) := by
        have h1 : A * ((u ^ 2)⁻¹) ^ 2 ≤ |A| * ((u ^ 2)⁻¹) ^ 2 :=
          mul_le_mul_of_nonneg_right (le_abs_self A) (by positivity)
        calc A * ((u ^ 2)⁻¹) ^ 2 * Real.log K ^ 2 ≤ |A| * ((u ^ 2)⁻¹) ^ 2 * Real.log K ^ 2 :=
              mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
          _ ≤ _ := mul_le_mul_of_nonneg_left hlogsq (by positivity)
    _ = B / u ^ 2 := by rw [hB]; field_simp
    _ ≤ ε := by
        rw [div_le_iff₀ hu2]
        rw [div_le_iff₀ hε] at hBu
        linarith

lemma sep_int {d : ℕ} {K e : ℝ} (hK : 0 < K) (he : 0 ≤ e) (x δ : EuclideanSpace ℝ (Fin d) → ℝ)
    (hx : Measurable x) (hδ : Measurable δ) (hδe : ∀ ω : EuclideanSpace ℝ (Fin d), K / 2 ≤ ‖ω‖ → |δ ω| ≤ e) :
    K ^ (-(d : ℝ)) * (∫ ω in {ω : EuclideanSpace ℝ (Fin d) | K / 2 ≤ ‖ω‖ ∧ ‖ω‖ ≤ K}, min (x ω ^ 2) 1) / 2 -
        e ^ 2 * (volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal ≤
      K ^ (-(d : ℝ)) * ∫ ω in {ω : EuclideanSpace ℝ (Fin d) | K / 2 ≤ ‖ω‖ ∧ ‖ω‖ ≤ K},
        min ((x ω + δ ω) ^ 2) 1 := by
  set S := {ω : EuclideanSpace ℝ (Fin d) | K / 2 ≤ ‖ω‖ ∧ ‖ω‖ ≤ K} with hSdef
  have hS : MeasurableSet S :=
    (measurableSet_le measurable_const measurable_norm).inter (measurableSet_le measurable_norm measurable_const)
  have hSsub : S ⊆ closedBall 0 K := fun ω hω => by simpa using hω.2
  have hball : volume (closedBall (0 : EuclideanSpace ℝ (Fin d)) K) =
      ENNReal.ofReal (K ^ d) * volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
    rw [Measure.addHaar_closedBall volume 0 hK.le, finrank_euclideanSpace_fin]
  have hV1 : volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1) < ⊤ := measure_ball_lt_top
  have hμ : volume S ≤ ENNReal.ofReal (K ^ d) * volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    (measure_mono hSsub).trans_eq hball
  have hfin : volume S < ⊤ := hμ.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hV1)
  have : IsFiniteMeasure (volume.restrict S) := isFiniteMeasure_restrict.2 hfin.ne
  have hint : ∀ f : EuclideanSpace ℝ (Fin d) → ℝ, Measurable f → (∀ ω, 0 ≤ f ω ∧ f ω ≤ 1) →
      Integrable f (volume.restrict S) := fun f hf hb =>
    (integrable_const (1 : ℝ)).mono' hf.aestronglyMeasurable (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hb ω).1]; exact (hb ω).2)
  have hm1 : Measurable fun ω => min (x ω ^ 2) 1 := (hx.pow_const 2).min measurable_const
  have hm2 : Measurable fun ω => min ((x ω + δ ω) ^ 2) 1 := ((hx.add hδ).pow_const 2).min measurable_const
  have hi1 := hint _ hm1 fun ω => ⟨le_min (sq_nonneg _) zero_le_one, min_le_right _ _⟩
  have hi2 := hint _ hm2 fun ω => ⟨le_min (sq_nonneg _) zero_le_one, min_le_right _ _⟩
  have hlow : ∫ ω in S, (min (x ω ^ 2) 1 / 2 - e ^ 2) ≤ ∫ ω in S, min ((x ω + δ ω) ^ 2) 1 := by
    refine setIntegral_mono_on ((hi1.div_const 2).sub (integrable_const _)) hi2 hS fun ω hω => ?_
    have h1 := min_sq_pert (x ω) (δ ω)
    have h2 : δ ω ^ 2 ≤ e ^ 2 := by
      have := hδe ω hω.1
      nlinarith [abs_nonneg (δ ω), sq_abs (δ ω)]
    linarith
  have heq : ∫ ω in S, (min (x ω ^ 2) 1 / 2 - e ^ 2) =
      (∫ ω in S, min (x ω ^ 2) 1) / 2 - e ^ 2 * (volume S).toReal := by
    rw [integral_sub (hi1.div_const 2) (integrable_const _), integral_div, integral_const]
    simp [Measure.real, Measure.restrict_apply MeasurableSet.univ, mul_comm]
  have hμr : (volume S).toReal ≤ K ^ d * (volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal := by
    have := ENNReal.toReal_mono (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hV1).ne hμ
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at this
  have hKd : K ^ (-(d : ℝ)) * K ^ d = 1 := by
    rw [Real.rpow_neg hK.le, Real.rpow_natCast, inv_mul_cancel₀ (by positivity)]
  have hKpos : 0 < K ^ (-(d : ℝ)) := Real.rpow_pos_of_pos hK _
  have key : (∫ ω in S, min (x ω ^ 2) 1) / 2 - e ^ 2 * (K ^ d *
      (volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal) ≤ ∫ ω in S, min ((x ω + δ ω) ^ 2) 1 := by
    have : e ^ 2 * (volume S).toReal ≤ e ^ 2 * (K ^ d *
        (volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal) :=
      mul_le_mul_of_nonneg_left hμr (sq_nonneg e)
    rw [heq] at hlow
    linarith
  have := mul_le_mul_of_nonneg_left key hKpos.le
  calc K ^ (-(d : ℝ)) * (∫ ω in S, min (x ω ^ 2) 1) / 2 -
        e ^ 2 * (volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal
      = K ^ (-(d : ℝ)) * ((∫ ω in S, min (x ω ^ 2) 1) / 2 - e ^ 2 * (K ^ d *
        (volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal)) := by
        have : K ^ (-(d : ℝ)) * (e ^ 2 * (K ^ d * (volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal)) =
          e ^ 2 * (volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal * (K ^ (-(d : ℝ)) * K ^ d) := by ring
        rw [mul_sub, this, hKd]; ring
    _ ≤ _ := this

/-! ### The perturbed family -/

variable {d q : ℕ}

/-- **The perturbed family** `ℓ'(ϑ,η,ω) = ℓ(ϑ,ω) + η₁g(ω)` (`r = 1`, `η₀ = 0`): the scores in `ϑ` are those of `P`,
the nuisance score is `g`. -/
def pertFam (P : NlBetaFamily q 0 d) (g : EuclideanSpace ℝ (Fin d) → ℝ) (hgm : Measurable g)
    (hge : ∀ ω, g (-ω) = g ω) {Cb : ℝ} (hgb : ∀ ω, |g ω| ≤ Cb) : NlBetaFamily q 1 d where
  ℓ θ η ω := P.ℓ θ P.η0 ω + η 0 * g ω
  Dℓ θ _ ω := P.Dℓ θ P.η0 ω
  ϑ0 := P.ϑ0
  η0 := 0
  iτ := P.iτ
  iβ := P.iβ
  τβ := P.τβ
  β0 := P.β0
  β0_eq := P.β0_eq
  dim_lt := P.dim_lt
  d1 θ η ω := (P.d1 θ P.η0 ω).add_const _
  meas θ η := (P.meas θ P.η0).add (measurable_const.mul hgm)
  measD θ η a := P.measD θ P.η0 a
  even θ η ω := by simp only [P.even, hge]
  c0 := P.c0
  C0 := P.C0
  c0_pos := P.c0_pos
  lo ω := by simpa using P.lo ω
  hi ω := by simpa using P.hi ω
  score_τ θ η ω := P.score_τ θ P.η0 ω
  Cβ := P.Cβ
  score_β ω := P.score_β ω
  locDom θ η := by
    obtain ⟨ε, hε, K, s', hs', hK⟩ := P.locDom θ P.η0
    have hK0 : 0 ≤ K := by
      have h1 := (hK θ (mem_ball_self hε) 0).1
      have h2 : 0 < (1 + ‖(0 : EuclideanSpace ℝ (Fin d))‖) ^ (-s') := by positivity
      nlinarith [Real.exp_pos (P.ℓ θ P.η0 0)]
    refine ⟨ε, hε, K * Real.exp (|η 0| * Cb), s', hs', fun t ht ω => ⟨?_, fun a => ?_⟩⟩
    · show Real.exp (P.ℓ t P.η0 ω + η 0 * g ω) ≤ _
      rw [Real.exp_add]
      have e1 := (hK t ht ω).1
      have e2 : Real.exp (η 0 * g ω) ≤ Real.exp (|η 0| * Cb) := by
        refine Real.exp_le_exp.2 ((le_abs_self _).trans ?_)
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hgb ω) (abs_nonneg _)
      have hp : 0 ≤ (1 + ‖ω‖) ^ (-s') := by positivity
      calc Real.exp (P.ℓ t P.η0 ω) * Real.exp (η 0 * g ω)
          ≤ (K * (1 + ‖ω‖) ^ (-s')) * Real.exp (|η 0| * Cb) :=
            mul_le_mul e1 e2 (Real.exp_pos _).le (mul_nonneg hK0 hp)
        _ = K * Real.exp (|η 0| * Cb) * (1 + ‖ω‖) ^ (-s') := by ring
    · have hl : 0 ≤ 1 + Real.log (1 + ‖ω‖) := by
        have := Real.log_nonneg (by linarith [norm_nonneg ω] : (1 : ℝ) ≤ 1 + ‖ω‖); linarith
      have hCb : 0 ≤ |η 0| * Cb := mul_nonneg (abs_nonneg _) ((abs_nonneg _).trans (hgb 0))
      exact ((hK t ht ω).2 a).trans (mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right hK0 (Real.one_le_exp hCb)) hl)

variable (P : NlBetaFamily q 0 d) (g : EuclideanSpace ℝ (Fin d) → ℝ) (hgm : Measurable g)
  (hge : ∀ ω, g (-ω) = g ω) {Cb : ℝ} (hgb : ∀ ω, |g ω| ≤ Cb)

lemma pert_ℓ (θ : Fin q → ℝ) (η : P2Vec 1) (ω : EuclideanSpace ℝ (Fin d)) :
    (pertFam P g hgm hge hgb).ℓ θ η ω = P.ℓ θ P.η0 ω + η 0 * g ω := rfl

lemma pert_ℓ0 (θ : Fin q → ℝ) (ω : EuclideanSpace ℝ (Fin d)) :
    (pertFam P g hgm hge hgb).ℓ θ (pertFam P g hgm hge hgb).η0 ω = P.ℓ θ P.η0 ω := by
  rw [pert_ℓ]
  show P.ℓ θ P.η0 ω + (0 : P2Vec 1) 0 * g ω = P.ℓ θ P.η0 ω
  simp

/-- The nuisance score `g(ω)·e₁*`. -/
def pertDη (g : EuclideanSpace ℝ (Fin d) → ℝ) : (Fin q → ℝ) → P2Vec 1 → EuclideanSpace ℝ (Fin d) →
    (P2Vec 1 →L[ℝ] ℝ) := fun _ _ ω => g ω • EuclideanSpace.proj (0 : Fin 1)

lemma norm_proj_le : ‖(EuclideanSpace.proj (0 : Fin 1) : P2Vec 1 →L[ℝ] ℝ)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
    rw [one_mul]
    exact PiLp.norm_apply_le x 0

lemma norm_pertDη_le (θ : Fin q → ℝ) (η : P2Vec 1) (ω : EuclideanSpace ℝ (Fin d)) :
    ‖pertDη (q := q) g θ η ω‖ ≤ |g ω| := by
  unfold pertDη
  rw [norm_smul, Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left norm_proj_le (abs_nonneg _)).trans_eq (mul_one _)

lemma hasFDerivAt_pert_eta (θ : Fin q → ℝ) (η : P2Vec 1) (ω : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun e : P2Vec 1 => P.ℓ θ P.η0 ω + e 0 * g ω) (pertDη (q := q) g θ η ω) η := by
  have h := ((EuclideanSpace.proj (0 : Fin 1) : P2Vec 1 →L[ℝ] ℝ).hasFDerivAt (x := η)).mul_const (g ω)
  exact h.const_add _

lemma abs_eta0_le (η : P2Vec 1) : |η 0| ≤ ‖η‖ := by
  have := PiLp.norm_apply_le η 0
  rwa [Real.norm_eq_abs] at this

lemma wP_le_one {γ' : ℝ} (hγ : 0 ≤ γ') (ω : EuclideanSpace ℝ (Fin d)) : GaussianLean.R1.wP γ' ω ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg ω]) (by linarith)

lemma wP_nonneg' (γ' : ℝ) (ω : EuclideanSpace ℝ (Fin d)) : 0 ≤ GaussianLean.R1.wP γ' ω := by
  unfold GaussianLean.R1.wP; positivity

set_option maxHeartbeats 4000000 in
/-- **`NlBetaAss_52m` for the perturbed family** on `H = B̄(0,ρ)`, `H' = B(0,2ρ)`: a genuine one-parameter nuisance
`ℓ'(ϑ,η,ω) = ℓ(ϑ,ω) + η₁g(ω)` with `|g| ≤ C_g w_{γ'}`, `|∇g| ≤ C_g(1+|ω|)^{-1}`, `g` even. -/
theorem pert_nlBetaAss {Θ Θ' : Set (Fin q → ℝ)} {H0 H0' : Set (P2Vec 0)} {βlo βhi : ℝ} {γ : Fin q → ℝ}
    {γ' c C : ℝ} {D2ℓ : (Fin q → ℝ) → P2Vec 0 → EuclideanSpace ℝ (Fin d) → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ)}
    (h : P.NlBetaAss_52m Θ Θ' H0 H0' βlo βhi γ γ' D2ℓ c C) {Cg : ℝ} (hCg : 0 ≤ Cg)
    (hgw : ∀ ω, |g ω| ≤ Cg * GaussianLean.R1.wP γ' ω)
    (hgd : ∀ ω, ∃ G : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ, HasFDerivAt g G ω ∧ ‖G‖ ≤ Cg * (1 + ‖ω‖)⁻¹)
    {ρ : ℝ} (hρ : 0 < ρ) :
    (pertFam P g hgm hge hgb).NlBetaAss_52m Θ Θ' (closedBall 0 ρ) (ball 0 (2 * ρ)) βlo βhi γ γ'
      (fun θ _ ω a => D2ℓ θ P.η0 ω a) (min (c * Real.exp (-(2 * ρ * Cg))) (c / 4))
      ((C + 2 * ρ * Cg + Cg + 1) * Real.exp (2 * ρ * Cg)) := by
  obtain ⟨Cη, RH, hnb⟩ := h.nuis
  have hη0' : P.η0 ∈ H0' := hnb.sub h.η0mem
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hγ' : 0 < γ' := by have := hnb.gt; linarith
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (h.Fβ _ h.ϑ0_mem_52m _ hη0' 0)
  have hc0 : 0 < c := h.c_pos
  set B := 2 * ρ * Cg with hB
  have hB0 : 0 ≤ B := by positivity
  set c' := min (c * Real.exp (-B)) (c / 4) with hc'
  set C' := (C + 2 * ρ * Cg + Cg + 1) * Real.exp B with hC'
  have hexpB : 1 ≤ Real.exp B := Real.one_le_exp hB0
  have hCC' : C ≤ C' := by
    rw [hC']; nlinarith [mul_nonneg hρ.le hCg]
  have hC'0 : 0 ≤ C' := hC0.trans hCC'
  have hcc' : c' ≤ c := (min_le_right _ _).trans (by linarith)
  have hc'pos : 0 < c' := lt_min (mul_pos hc0 (Real.exp_pos _)) (by linarith)
  have hgb' : ∀ ω, |g ω| ≤ Cg := fun ω =>
    (hgw ω).trans (by
      have := wP_le_one hγ'.le ω
      nlinarith [wP_nonneg' γ' ω])
  have hηg : ∀ η ∈ ball (0 : P2Vec 1) (2 * ρ), ∀ ω, |η 0 * g ω| ≤ B := fun η hη ω => by
    have h1 : |η 0| ≤ 2 * ρ := (abs_eta0_le η).trans (le_of_lt (by simpa using hη))
    rw [abs_mul, hB]
    exact mul_le_mul h1 (hgb' ω) (abs_nonneg _) (by positivity)
  have hwn : ∀ j (ω : EuclideanSpace ℝ (Fin d)), 0 ≤ GaussianLean.R1.wP (γ j) ω := fun j ω => wP_nonneg' _ ω
  refine
    { box := h.box
      mem_int := h.mem_int
      sub := h.sub
      isOpen' := h.isOpen'
      convex' := h.convex'
      bdd' := h.bdd'
      βrange := h.βrange
      βlo_gt := h.βlo_gt
      Hcpt := isCompact_closedBall _ _
      Hconv := convex_closedBall _ _
      η0mem := mem_closedBall_self hρ.le
      c_pos := hc'pos
      twoSided := fun θ hθ η hη ω => ?_
      γ_nonneg := h.γ_nonneg
      γ_le := h.γ_le
      Fβ := fun θ hθ η hη ω => (h.Fβ θ hθ P.η0 hη0' ω).trans hCC'
      Fj := fun θ hθ η hη j hj1 hj2 ω =>
        (h.Fj θ hθ P.η0 hη0' j hj1 hj2 ω).trans (mul_le_mul_of_nonneg_right hCC' (hwn j ω))
      D2 := fun θ hθ η hη ω a => h.D2 θ hθ P.η0 hη0' ω a
      F2jk := fun θ hθ η hη ω j k hj1 hj2 hk1 hk2 =>
        (h.F2jk θ hθ P.η0 hη0' ω j k hj1 hj2 hk1 hk2).trans
          (mul_le_mul_of_nonneg_right hCC' (mul_nonneg (hwn j ω) (hwn k ω)))
      F2jβ := fun θ hθ η hη ω j hj1 hj2 =>
        ⟨(h.F2jβ θ hθ P.η0 hη0' ω j hj1 hj2).1.trans (mul_le_mul_of_nonneg_right hCC' (hwn j ω)),
          (h.F2jβ θ hθ P.η0 hη0' ω j hj1 hj2).2.trans (mul_le_mul_of_nonneg_right hCC' (hwn j ω))⟩
      F2ββ := fun θ hθ η hη ω => (h.F2ββ θ hθ P.η0 hη0' ω).trans hCC'
      D2cont := fun η hη ω a => h.D2cont P.η0 hη0' ω a
      nuis := ⟨Cg, 2 * ρ, ?_⟩
      nuisMixed := fun η hη ω a => ⟨0, (hasFDerivAt_const (P.Dℓ P.ϑ0 P.η0 ω (Pi.single a 1)) η).hasFDerivWithinAt, by
        rw [norm_zero]; exact mul_nonneg hC'0 (wP_nonneg' _ ω)⟩
      gradω := fun θ hθ η hη ω => ?_
      nondeg_b := h.nondeg_b.mono fun K hK j hj1 hj2 =>
        le_trans (mul_le_mul_of_nonneg_right hcc' (integral_nonneg fun ω => sq_nonneg _)) (hK j hj1 hj2)
      gram := h.gram.mono fun K hK v =>
        le_trans (mul_le_mul_of_nonneg_right hcc' (Finset.sum_nonneg fun a _ =>
          mul_nonneg (sq_nonneg _) (integral_nonneg fun ω => sq_nonneg _))) (hK v)
      sep := ?_
      nearID := fun C0 => ?_ }
  · -- two-sided bound
    obtain ⟨h1, h2⟩ := h.twoSided θ hθ P.η0 hη0' ω
    have hb := abs_le.1 (hηg η hη ω)
    have hp : 0 ≤ (1 + ‖ω‖) ^ (-(2 * θ P.iβ)) := by positivity
    show c' * (1 + ‖ω‖) ^ (-(2 * θ P.iβ)) ≤ Real.exp (P.ℓ θ P.η0 ω + η 0 * g ω) ∧
      Real.exp (P.ℓ θ P.η0 ω + η 0 * g ω) ≤ C' * (1 + ‖ω‖) ^ (-(2 * θ P.iβ))
    rw [Real.exp_add]
    have e1 : Real.exp (-B) ≤ Real.exp (η 0 * g ω) := Real.exp_le_exp.2 hb.1
    have e2 : Real.exp (η 0 * g ω) ≤ Real.exp B := Real.exp_le_exp.2 hb.2
    constructor
    · calc c' * (1 + ‖ω‖) ^ (-(2 * θ P.iβ)) ≤ c * Real.exp (-B) * (1 + ‖ω‖) ^ (-(2 * θ P.iβ)) :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) hp
        _ = c * (1 + ‖ω‖) ^ (-(2 * θ P.iβ)) * Real.exp (-B) := by ring
        _ ≤ Real.exp (P.ℓ θ P.η0 ω) * Real.exp (η 0 * g ω) :=
            mul_le_mul h1 e1 (Real.exp_pos _).le (Real.exp_pos _).le
    · calc Real.exp (P.ℓ θ P.η0 ω) * Real.exp (η 0 * g ω) ≤ C * (1 + ‖ω‖) ^ (-(2 * θ P.iβ)) * Real.exp B :=
            mul_le_mul h2 e2 (Real.exp_pos _).le (mul_nonneg hC0 hp)
        _ = (C * Real.exp B) * (1 + ‖ω‖) ^ (-(2 * θ P.iβ)) := by ring
        _ ≤ C' * (1 + ‖ω‖) ^ (-(2 * θ P.iβ)) := by
            refine mul_le_mul_of_nonneg_right ?_ hp
            rw [hC']
            exact mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg hρ.le hCg]) (Real.exp_pos _).le
  · -- the nuisance score bound
    refine ⟨hnb.gt, convex_ball _ _, closedBall_subset_ball (by linarith), mem_ball_self (by positivity),
      fun η hη => ?_, fun η hη ω => ⟨pertDη (q := q) g P.ϑ0 η ω, ?_, ?_⟩⟩
    · have : ‖η‖ < 2 * ρ := by simpa using hη
      show ‖η - 0‖ ≤ 2 * ρ
      rw [sub_zero]; exact this.le
    · exact (hasFDerivAt_pert_eta P g P.ϑ0 η ω).hasFDerivWithinAt
    · exact (norm_pertDη_le g P.ϑ0 η ω).trans (hgw ω)
  · -- the frequency gradient
    obtain ⟨G, hG, hGn⟩ := h.gradω θ hθ P.η0 hη0' ω
    obtain ⟨Gg, hGg, hGgn⟩ := hgd ω
    refine ⟨G + η 0 • Gg, hG.add (hGg.const_mul (η 0)), ?_⟩
    have h1 : |η 0| ≤ 2 * ρ := (abs_eta0_le η).trans (le_of_lt (by simpa using hη))
    have hi : 0 ≤ (1 + ‖ω‖)⁻¹ := by positivity
    calc ‖G + η 0 • Gg‖ ≤ ‖G‖ + |η 0| * ‖Gg‖ := by
          refine (norm_add_le _ _).trans_eq ?_
          rw [norm_smul, Real.norm_eq_abs]
      _ ≤ C * (1 + ‖ω‖)⁻¹ + 2 * ρ * (Cg * (1 + ‖ω‖)⁻¹) :=
          add_le_add hGn (mul_le_mul h1 hGgn (norm_nonneg _) (by positivity))
      _ = (C + 2 * ρ * Cg) * (1 + ‖ω‖)⁻¹ := by ring
      _ ≤ C' * (1 + ‖ω‖)⁻¹ := by
          refine mul_le_mul_of_nonneg_right ?_ hi
          rw [hC']; nlinarith [mul_nonneg hρ.le hCg]
  · -- separation on bands, by perturbation
    set V1 := (volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal with hV1
    have hV0 : 0 ≤ V1 := ENNReal.toReal_nonneg
    have hdec := decay (s := γ' / 2) (by positivity) ((ρ * Cg) ^ 2 * V1) (c / 4) (by positivity)
    filter_upwards [h.sep, hdec, eventually_ge_atTop (Real.exp 1), eventually_ge_atTop (2 : ℝ)]
      with K hK hdK hKe hK2 θ hθ η hη hβ a
    have hK0 : 0 < K := by linarith
    have hlogK : 1 ≤ Real.log K := (Real.le_log_iff_exp_le hK0).2 hKe
    have hlogpos : 0 < Real.log K := by linarith
    have hP := hK θ hθ P.η0 h.η0mem hβ a
    set e := ρ * Cg * (K / 2) ^ (-γ') with he
    have he0 : 0 ≤ e := by positivity
    have hδe : ∀ ω : EuclideanSpace ℝ (Fin d), K / 2 ≤ ‖ω‖ → |η 0 * g ω| ≤ e := fun ω hω => by
      have h1 : |η 0| ≤ ρ := (abs_eta0_le η).trans (by simpa using hη)
      have h2 : GaussianLean.R1.wP γ' ω ≤ (K / 2) ^ (-γ') :=
        Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith [norm_nonneg ω]) (by linarith)
      have h3 : |g ω| ≤ Cg * (K / 2) ^ (-γ') := (hgw ω).trans (mul_le_mul_of_nonneg_left h2 hCg)
      rw [abs_mul, he, mul_assoc]
      exact mul_le_mul h1 h3 (abs_nonneg _) hρ.le
    have hint := sep_int (K := K) hK0 he0 (fun ω => P.ℓ θ P.η0 ω - P.ℓ P.ϑ0 P.η0 ω - a)
      (fun ω => η 0 * g ω) (((P.meas θ P.η0).sub (P.meas P.ϑ0 P.η0)).sub measurable_const)
      (measurable_const.mul hgm) hδe
    set m := min ((θ P.iβ - P.β0) ^ 2) 1 with hm
    have hm0 : 0 ≤ m := le_min (sq_nonneg _) zero_le_one
    have hmlog : (1 / Real.log K) ^ 2 ≤ m := by
      refine le_min ?_ ?_
      · have h0 : 0 ≤ 1 / Real.log K := by positivity
        have := pow_le_pow_left₀ h0 hβ 2
        rwa [sq_abs] at this
      · have : 1 / Real.log K ≤ 1 := by rw [div_le_one hlogpos]; exact hlogK
        have h0 : 0 ≤ 1 / Real.log K := by positivity
        nlinarith
    have hE : e ^ 2 * V1 ≤ c / 4 * (1 / Real.log K) ^ 2 := by
      have e1 : (K / 2) ^ (-(2 * (γ' / 2))) = (K / 2) ^ (-γ') := by ring_nf
      rw [e1] at hdK
      have hl2 : 0 < Real.log K ^ 2 := by positivity
      have : e ^ 2 * V1 * Real.log K ^ 2 ≤ c / 4 := by
        calc e ^ 2 * V1 * Real.log K ^ 2 = (ρ * Cg) ^ 2 * V1 * ((K / 2) ^ (-γ')) ^ 2 * Real.log K ^ 2 := by
              rw [he]; ring
          _ ≤ c / 4 := hdK
      rw [div_pow, one_pow, ← div_eq_mul_one_div, le_div_iff₀ hl2]
      exact this
    have hfin : c' * m ≤ K ^ (-(d : ℝ)) * ∫ ω in {ω : EuclideanSpace ℝ (Fin d) | K / 2 ≤ ‖ω‖ ∧ ‖ω‖ ≤ K},
        min ((P.ℓ θ P.η0 ω - P.ℓ P.ϑ0 P.η0 ω - a + η 0 * g ω) ^ 2) 1 := by
      have h1 : c' * m ≤ c / 4 * m := mul_le_mul_of_nonneg_right (min_le_right _ _) hm0
      have h2 : c / 4 * (1 / Real.log K) ^ 2 ≤ c / 4 * m := mul_le_mul_of_nonneg_left hmlog (by positivity)
      have h3 := hint
      beta_reduce at h3
      have h4 : c * m / 2 ≤ K ^ (-(d : ℝ)) * (∫ ω in {ω : EuclideanSpace ℝ (Fin d) | K / 2 ≤ ‖ω‖ ∧ ‖ω‖ ≤ K},
          min ((P.ℓ θ P.η0 ω - P.ℓ P.ϑ0 P.η0 ω - a) ^ 2) 1) / 2 := by linarith
      linarith
    refine hfin.trans_eq ?_
    congr 1
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    show min ((P.ℓ θ P.η0 ω - P.ℓ P.ϑ0 P.η0 ω - a + η 0 * g ω) ^ 2) 1 =
      min ((P.ℓ θ P.η0 ω + η 0 * g ω - (P.ℓ P.ϑ0 P.η0 ω + (0 : P2Vec 1) 0 * g ω) - a) ^ 2) 1
    simp only [PiLp.zero_apply, zero_mul, add_zero]
    ring_nf
  · -- identifiability near the truth (nuisance at `η₀`: unchanged)
    obtain ⟨c1, C1, hc1, hC1, hev⟩ := h.nearID C0
    refine ⟨c1, C1, hc1, hC1, hev.mono fun K hK θ hθ hβ => (hK θ hθ hβ).trans_eq ?_⟩
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    show (Real.exp (P.ℓ θ P.η0 ω - P.ℓ P.ϑ0 P.η0 ω) - 1) ^ 2 =
      (Real.exp (P.ℓ θ P.η0 ω + (0 : P2Vec 1) 0 * g ω - (P.ℓ P.ϑ0 P.η0 ω + (0 : P2Vec 1) 0 * g ω)) - 1) ^ 2
    simp only [PiLp.zero_apply, zero_mul, add_zero]

set_option maxHeartbeats 4000000 in
/-- **The extended package `NlBetaAssH2_53o` for the perturbed family**, with the nuisance score `Dηℓ = g·e₁*`
(`ass:scorebounds` on `Θ' × H'`: `ℓ'` is `C¹` jointly, `|∂_ηℓ'| = |g| ≤ C_g w_{γ'}`, `∂_η∂_aℓ' = 0`,
`∂²_ηℓ' = 0`). -/
theorem pert_nlBetaAssH2 {Θ Θ' : Set (Fin q → ℝ)} {H0 H0' : Set (P2Vec 0)} {βlo βhi : ℝ} {γ : Fin q → ℝ}
    {γ' c C : ℝ} {D2ℓ : (Fin q → ℝ) → P2Vec 0 → EuclideanSpace ℝ (Fin d) → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ)}
    (h : P.NlBetaAss_52m Θ Θ' H0 H0' βlo βhi γ γ' D2ℓ c C) {Cg : ℝ} (hCg : 0 ≤ Cg)
    (hgw : ∀ ω, |g ω| ≤ Cg * GaussianLean.R1.wP γ' ω)
    (hgd : ∀ ω, ∃ G : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ, HasFDerivAt g G ω ∧ ‖G‖ ≤ Cg * (1 + ‖ω‖)⁻¹)
    {ρ : ℝ} (hρ : 0 < ρ) :
    (pertFam P g hgm hge hgb).NlBetaAssH2_53o Θ Θ' (closedBall 0 ρ) (ball 0 (2 * ρ)) βlo βhi γ γ'
      (fun θ _ ω a => D2ℓ θ P.η0 ω a) (pertDη g) (min (c * Real.exp (-(2 * ρ * Cg))) (c / 4))
      ((C + 2 * ρ * Cg + Cg + 1) * Real.exp (2 * ρ * Cg)) := by
  have hb := pert_nlBetaAss P g hgm hge hgb h hCg hgw hgd hρ
  obtain ⟨Cη, RH, hnb⟩ := h.nuis
  have hη0' : P.η0 ∈ H0' := hnb.sub h.η0mem
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (h.Fβ _ h.ϑ0_mem_52m _ hη0' 0)
  have hexp : 1 ≤ Real.exp (2 * ρ * Cg) := Real.one_le_exp (by positivity)
  have hCgC' : Cg ≤ (C + 2 * ρ * Cg + Cg + 1) * Real.exp (2 * ρ * Cg) := by
    nlinarith [mul_nonneg hρ.le hCg]
  have hC'0 : 0 ≤ (C + 2 * ρ * Cg + Cg + 1) * Real.exp (2 * ρ * Cg) := hCg.trans hCgC'
  have hcDθ : ∀ ω, ContinuousOn (fun θ => P.Dℓ θ P.η0 ω) Θ' := fun ω => by
    refine continuousOn_clm_apply.2 fun y => ?_
    have hy : y = ∑ a, y a • (Pi.single a 1 : Fin q → ℝ) := by
      ext i; simp [Pi.single_apply, Finset.sum_apply]
    have e : (fun θ => P.Dℓ θ P.η0 ω y) = fun θ => ∑ a, y a * P.Dℓ θ P.η0 ω (Pi.single a 1) := by
      funext θ; conv_lhs => rw [hy]
      simp [map_sum, smul_eq_mul]
    rw [e]
    refine continuousOn_finsetSum _ fun a _ => continuousOn_const.mul ?_
    exact fun θ hθ => (h.D2 θ hθ P.η0 hη0' ω a).continuousAt.continuousWithinAt
  refine
    { base := hb
      isOpenH := isOpen_ball
      jointD := fun θ hθ η hη ω => ?_
      etaD_le := fun θ hθ η hη ω =>
        (norm_pertDη_le g θ η ω).trans ((hgw ω).trans (mul_le_mul_of_nonneg_right hCgC' (wP_nonneg' _ ω)))
      etaMixed := fun θ hθ η hη ω a => ⟨0, hasFDerivAt_const (P.Dℓ θ P.η0 ω (Pi.single a 1)) η, by
        simpa using mul_nonneg hC'0 (wP_nonneg' γ' ω)⟩
      etaEta := fun θ hθ η hη ω => ⟨0, hasFDerivAt_const (pertDη (q := q) g θ η ω) η, by
        first
          | (rw [ContinuousLinearMap.opNorm_zero]; exact mul_nonneg hC'0 (wP_nonneg' γ' ω))
          | exact (le_of_eq (norm_zero (E := P2Vec 1 →L[ℝ] (P2Vec 1 →L[ℝ] ℝ)))).trans
              (mul_nonneg hC'0 (wP_nonneg' γ' ω))⟩
      contD := fun ω => (hcDθ ω).comp continuousOn_fst fun z hz => (Set.mem_prod.1 hz).1
      contDη := fun ω => continuousOn_const }
  have h1 := (P.d1 θ P.η0 ω).comp (θ, η) (hasFDerivAt_fst (p := (θ, η)))
  have h2 := (((EuclideanSpace.proj (0 : Fin 1) : P2Vec 1 →L[ℝ] ℝ).hasFDerivAt).comp (θ, η)
    (hasFDerivAt_snd (p := (θ, η)))).mul_const (g ω)
  refine (h1.add h2).congr_fderiv ?_
  ext v <;> simp [pertDη, pertFam]

/-- `QuNearF3w` (the frequency gradients of the scores at `η₀`) transfers: the scores are those of `P`. -/
theorem pert_quNearF3w {Θc : Set (Fin q → ℝ)} {γ : Fin q → ℝ} {CG : ℝ} (hF : P.QuNearF3w Θc γ CG) :
    (pertFam P g hgm hge hgb).QuNearF3w Θc γ CG :=
  ⟨hF.nonneg, hF.diffs, hF.gradβ, hF.gradj⟩

variable (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (σ0sq : ℝ)

/-- The information at the truth is that of `P`. -/
theorem pert_rawInfo :
    (pertFam P g hgm hge hgb).rawInfo L K xd σ0sq = P.rawInfo L K xd σ0sq := by
  have h0 : ∀ ω, (pertFam P g hgm hge hgb).ℓ (pertFam P g hgm hge hgb).ϑ0 (pertFam P g hgm hge hgb).η0 ω =
      P.ℓ P.ϑ0 P.η0 ω := fun ω => pert_ℓ0 P g hgm hge hgb P.ϑ0 ω
  funext n
  ext a b
  simp only [MLEJets.NlBeta.NlBetaFamily.rawInfo, MLEJets.NlBeta.NlBetaFamily.rawDS,
    MLEJets.NlBeta.NlBetaFamily.rawDF, MLEJets.NlBeta.NlBetaFamily.rawS0, h0]
  rfl

theorem pert_natΔ :
    (pertFam P g hgm hge hgb).natΔ L K xd σ0sq = P.natΔ L K xd σ0sq := by
  funext n a
  simp only [MLEJets.NlBeta.NlBetaFamily.natΔ, pert_rawInfo]

/-- **ass:infoeps transfers** to the perturbed family (it only involves the model at `η₀`). -/
theorem pert_infoEps (w : Fin q → EuclideanSpace ℝ (Fin d) → ℝ)
    (hIE : P.NlBetaInfoEps_52u L K xd σ0sq w) :
    (pertFam P g hgm hge hgb).NlBetaInfoEps_52u L K xd σ0sq w := by
  unfold MLEJets.NlBeta.NlBetaFamily.NlBetaInfoEps_52u
  rw [pert_natΔ, pert_rawInfo]
  exact hIE

end MLEJets.Bridge.R53v
