import MLEJets.Bridge.P2L2Lan
import MLEJets.Bridge.P2InfoJet
import MLEJets.Bridge.P1ScoreModel
import MLEJets.Bridge.P3L2RepLocal

/-!
# Part 2: a parametric family with measurement error, and `LocalM` of the noisy representation

Paper: `sections/part2.tex` (`thm:part2`), supplement `supp/part2.tex`, Section `sec:nuggetlan`:

> "The smoothness is known; `ϑ^ε = (ϑ, σ_ε²)`; a nuisance `η` satisfies the bounds of Assumption `ass:scorebounds`
> (used on `U × H`, `U` a bounded convex neighbourhood of `ϑ₀`, `H` compact convex) and does not act on the noise;
> `Δₙ = diag(Iₙ)^{-1/2}`; `R_p = r_p ⊕ r_n` with `r_p = f_{ϑ,η}/f_{ϑ₀,η₀} - 1`, `r_n = σ_ε²/σ_{ε,0}² - 1`;
> `μ = μ^ε_T`."
> "(V3): by Lemma `lem:gdhs`(d) and Assumption `ass:infoeps`, `∫w_{γ_a}²dμ ≤ C∫_{|ω|≤N_n}w_{γ_a}² ≤ CΔ_{n,aa}^{-2}`,
> `Δ_{n,aa} → 0` …, `Δ_{n,εε}^{-2} = I_{n,εε} ≥ cn`."

The field family is the Part 1 family `P1ScoreFamily` (`ass:ellip` at the truth and `ass:score`(a), with
`f_{θ,η} = exp ℓ_{θ,η}`, `β = s/2`, `2β > d`) on the jet coordinates `Fin q`; the noise variance is the extra
coordinate `e = Fin.last q`, `σ_ε²(u) = σ_{ε,0}² exp(Δₙₑuₑ/σ_{ε,0}²)` (the paper's coordinate `σ_ε²` to first order at
the truth; positive for every `u`, as the skeleton requires).

* `P1ScoreFamily.noisyCov`: the concrete noisy data `P2CovData (q+1) r d` of the family on a design with norming `Δ`
  (all fields derived: domination, derivatives).
* `P1ScoreFamily.noisyBase`: the `RepBase` (`f₀ = exp ℓ₀`, `W = Σ^{1/2}`).
* `P1ScoreFamily.noisyDr`, `noisyD2r`, `noisyEnv`: the explicit `C²` noisy symbol derivatives
  (`∂ₐR = (∂_{u_a}f/f₀) ⊕ 1_{a=e}∂ₑ(σ_ε²/σ₀²)`) and the envelopes `m_a = w_{γ_a} ⊕ 0`, `m_e = 0 ⊕ σ₀⁻²`.
* **`P1ScoreFamily.noisy_localM`**: `LocalM` of the noisy representation (`L2Rep.localM_of_bounds`), from the norming
  conditions (V3) of the paper: `Δₙₐ²∫_{|ω|≤N_n}w_{γ_a}² ≤ C`, `Δₙₑ²n ≤ C`, `Δₙ → 0`. `hL2` is derived from the trace
  link (`trace_l2Mat_noisyBasisN`) and `lem_nlmass_paper`.
* **`P1ScoreFamily.noisy_lan`**: `thm:part2`(b), LAN at `η₀`, on the family's model with nothing named but the
  paper's conditions (`Dr0` is now a lemma).
* `P1ScoreFamily.noisyNlMassHyp`: the conditions `P2NlMassHyp`, so `info_jet_le` and `nlnoise_paper`
  (`thm:part2`(a)(i), (a)(ii)) hold on the family's model (`noisy_info_jet_le`, `noisy_nlnoise`).
* `inst2Family`: a non-degenerate family (any `d`, `s > d`, jet `(θ₀, θ₁)` of orders `(0, γ₁)`, inert nuisance
  `ℝ^r`); `inst2_noisy_lan`: LAN of its noisy model in `d = 1`, `s = 2`, `γ₁ = 1/2`.

All class 1 (no `sorry`, no `axiom`).
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton Metric Module
open GaussianLean.L2Noisy GaussianLean.L2Compression MLEJets.NlMass
open scoped ENNReal

variable {q r d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-! ### Restriction to the jet coordinates -/

/-- The restriction `u ↦ (u_a)_{a<q}` of `ℝ^{q+1}` to the jet coordinates. -/
def jetRest (q : ℕ) : (Fin (q + 1) → ℝ) →L[ℝ] (Fin q → ℝ) :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (Fin.castSucc i)

lemma jetRest_apply (u : Fin (q + 1) → ℝ) (i : Fin q) : jetRest q u i = u (Fin.castSucc i) := rfl

lemma jetRest_single_last : jetRest q (Pi.single (Fin.last q) 1) = 0 := by
  ext i; simp [jetRest_apply, Pi.single_apply, Fin.castSucc_ne_last]

lemma jetRest_single_castSucc (j : Fin q) : jetRest q (Pi.single (Fin.castSucc j) 1) = Pi.single j 1 := by
  ext i; by_cases h : i = j
  · subst h; simp [jetRest_apply]
  · simp [jetRest_apply, Pi.single_apply, h, Fin.castSucc_inj]

lemma jetRest_single_ne {a : Fin (q + 1)} (h : a ≠ Fin.last q) :
    jetRest q (Pi.single a 1) = Pi.single (a.castPred h) 1 := by
  conv_lhs => rw [← Fin.castSucc_castPred a h]
  exact jetRest_single_castSucc _

lemma norm_jetRest_le (u : Fin (q + 1) → ℝ) : ‖jetRest q u‖ ≤ ‖u‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg u)).2 fun i => norm_le_pi_norm u _

/-- The jet part of `t • eₐ` in `P2Vec (q+1)`. -/
lemma rest_smul_single (a : Fin (q + 1)) (t : ℝ) :
    (fun i : Fin q => (t • EuclideanSpace.single a (1 : ℝ) : P2Vec (q + 1)) (Fin.castSucc i)) =
      t • jetRest q (Pi.single a 1) := by
  ext i; simp [jetRest_apply, Pi.single_apply, PiLp.single_apply, eq_comm]

namespace P1ScoreFamily

variable (P : P1ScoreFamily q (P2Vec r) d)

/-- The jet part of the norming. -/
def jetΔ (Δ : ℕ → Fin (q + 1) → ℝ) : ℕ → Fin q → ℝ := fun n i => Δ n (Fin.castSucc i)

/-- `t ↦ f_{θ₀+Δ(teⱼ),η}(ω)` has derivative `∂ⱼr_{teⱼ,η}(ω) f₀(ω)`. -/
lemma hasDerivAt_line (Δ : ℕ → Fin q → ℝ) (n : ℕ) (η : P2Vec r) (j : Fin q) (ω : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ => Real.exp (P.ℓ (p3Loc P.θ0 (Δ n) (s • Pi.single j 1)) η ω))
      (P.DrE Δ n (t • Pi.single j 1) η ω (Pi.single j 1) * Real.exp (P.ℓ P.θ0 P.η0 ω)) t := by
  have h := (P.hC2 (fun _ => 0) (fun _ => Fin.elim0) Δ n (t • Pi.single j 1) η ω).1
  have hl : HasDerivAt (fun s : ℝ => s • (Pi.single j 1 : Fin q → ℝ)) (Pi.single j 1) t := by
    simpa using (hasDerivAt_id t).smul_const (Pi.single j (1 : ℝ) : Fin q → ℝ)
  have hc := ((h.comp_hasDerivAt t hl).add_const 1).mul_const (Real.exp (P.ℓ P.θ0 P.η0 ω))
  refine hc.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
  simp only [Function.comp_apply, cov]
  have := (Real.exp_pos (P.ℓ P.θ0 P.η0 ω)).ne'
  field_simp
  ring

lemma rest_zero : (fun i : Fin q => (0 : P2Vec (q + 1)) (Fin.castSucc i)) = 0 := by ext; simp

lemma line_ne (Δ : ℕ → Fin (q + 1) → ℝ) (n : ℕ) {a : Fin (q + 1)} (h : a ≠ Fin.last q) (s : ℝ) (η : P2Vec r)
    (ω : E) :
    Real.exp (P.ℓ (p3Loc P.θ0 (jetΔ Δ n) fun i => (s • EuclideanSpace.single a (1 : ℝ) : P2Vec (q + 1))
      (Fin.castSucc i)) η ω) = Real.exp (P.ℓ (p3Loc P.θ0 (jetΔ Δ n) (s • Pi.single (a.castPred h) 1)) η ω) := by
  rw [rest_smul_single, jetRest_single_ne h]

lemma line_last (Δ : ℕ → Fin (q + 1) → ℝ) (n : ℕ) (s : ℝ) (η : P2Vec r) (ω : E) :
    Real.exp (P.ℓ (p3Loc P.θ0 (jetΔ Δ n) fun i => (s • EuclideanSpace.single (Fin.last q) (1 : ℝ) : P2Vec (q + 1))
      (Fin.castSucc i)) η ω) = Real.exp (P.ℓ P.θ0 η ω) := by
  rw [rest_smul_single, jetRest_single_last, smul_zero, p3Loc_zero]

lemma at_zero (Δ : ℕ → Fin (q + 1) → ℝ) (n : ℕ) (η : P2Vec r) (ω : E) :
    Real.exp (P.ℓ (p3Loc P.θ0 (jetΔ Δ n) fun i => (0 : P2Vec (q + 1)) (Fin.castSucc i)) η ω) =
      Real.exp (P.ℓ P.θ0 η ω) := by
  rw [rest_zero, p3Loc_zero]

/-- The `u`-derivatives of the field density at `u = 0`: `∂_{u_a}f = ∂ₐr_{0,η}f₀` (`0` for the noise). -/
def noisyDF (Δ : ℕ → Fin (q + 1) → ℝ) (n : ℕ) (η : P2Vec r) (a : Fin (q + 1)) : E → ℝ :=
  if h : a = Fin.last q then 0 else
    fun ω => P.DrE (jetΔ Δ) n 0 η ω (Pi.single (a.castPred h) 1) * Real.exp (P.ℓ P.θ0 P.η0 ω)

lemma noisy_hasDerivF (Δ : ℕ → Fin (q + 1) → ℝ) (n : ℕ) (η : P2Vec r) (a : Fin (q + 1)) (ω : E) :
    HasDerivAt (fun t : ℝ => Real.exp (P.ℓ (p3Loc P.θ0 (jetΔ Δ n) fun i =>
      (t • EuclideanSpace.single a (1 : ℝ) : P2Vec (q + 1)) (Fin.castSucc i)) η ω)) (P.noisyDF Δ n η a ω) 0 := by
  by_cases h : a = Fin.last q
  · subst h
    simp only [noisyDF, dite_eq_left, Pi.zero_apply]
    simp_rw [P.line_last]
    exact hasDerivAt_const _ _
  · simp only [noisyDF, dite_eq_right h]
    simp_rw [P.line_ne Δ n h]
    simpa using P.hasDerivAt_line (jetΔ Δ) n η (a.castPred h) ω 0

lemma noisy_dom (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → E) (Δ : ℕ → Fin (q + 1) → ℝ) (n : ℕ) (η : P2Vec r)
    (a : Fin (q + 1)) :
    ∃ ε > 0, ∃ b : E → ℝ, Integrable b ∧ ∀ᵐ ω, ∀ t ∈ ball (0 : ℝ) ε,
      |Real.exp (P.ℓ (p3Loc P.θ0 (jetΔ Δ n) fun i =>
          (t • EuclideanSpace.single a (1 : ℝ) : P2Vec (q + 1)) (Fin.castSucc i)) η ω) -
        Real.exp (P.ℓ (p3Loc P.θ0 (jetΔ Δ n) fun i => (0 : P2Vec (q + 1)) (Fin.castSucc i)) η ω)| ≤ b ω * |t| := by
  by_cases h : a = Fin.last q
  · subst h
    refine ⟨1, one_pos, 0, integrable_zero _ _ _, ae_of_all _ fun ω t _ => ?_⟩
    rw [P.line_last, P.at_zero]; simp
  · obtain ⟨ε, hε, b, hb, hbd⟩ := P.hdom K x (jetΔ Δ) n η (a.castPred h)
    refine ⟨ε, hε, b, hb, ae_of_all _ fun ω t ht => ?_⟩
    rw [P.line_ne Δ n h, P.at_zero]
    set g : ℝ → ℝ := fun s => Real.exp (P.ℓ (p3Loc P.θ0 (jetΔ Δ n) (s • Pi.single (a.castPred h) 1)) η ω)
    have hg0 : g 0 = Real.exp (P.ℓ P.θ0 η ω) := by simp [g, p3Loc_zero]
    rw [← hg0]
    have hmvt := (convex_ball (0 : ℝ) ε).norm_image_sub_le_of_norm_hasDerivWithin_le (f := g)
      (fun y _ => (P.hasDerivAt_line (jetΔ Δ) n η (a.castPred h) ω y).hasDerivWithinAt)
      (fun y hy => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        exact hbd ω y hy) (mem_ball_self hε) ht
    simpa [Real.norm_eq_abs] using hmvt

lemma noisy_nv_deriv (Δ : ℕ → Fin (q + 1) → ℝ) {σ0sq : ℝ} (hσ : 0 < σ0sq) (n : ℕ) (a : Fin (q + 1)) :
    HasDerivAt (fun t : ℝ => σ0sq * Real.exp (Δ n (Fin.last q) *
      (t • EuclideanSpace.single a (1 : ℝ) : P2Vec (q + 1)) (Fin.last q) / σ0sq))
      (if a = Fin.last q then Δ n (Fin.last q) else 0) 0 := by
  by_cases ha : a = Fin.last q
  · subst ha
    simp only [PiLp.smul_apply, PiLp.single_apply, ite_true, smul_eq_mul, mul_one]
    have h := (((hasDerivAt_id (0 : ℝ)).const_mul (Δ n (Fin.last q))).div_const σ0sq).exp.const_mul σ0sq
    have e : σ0sq * (Real.exp (Δ n (Fin.last q) * id 0 / σ0sq) * (Δ n (Fin.last q) * 1 / σ0sq)) =
        Δ n (Fin.last q) := by
      simp only [id_eq, mul_zero, zero_div, Real.exp_zero, one_mul, mul_one]; field_simp
    rw [e] at h
    exact h
  · simp only [PiLp.smul_apply, PiLp.single_apply, Ne.symm ha, ite_false, smul_eq_mul, mul_zero, zero_div,
      ha]
    exact hasDerivAt_const _ _

/-- **The concrete noisy data of the family** on a design `x` with norming `Δ` (`Δₙₑ` for the noise variance):
`F n u η = f_{θ₀+Δₙu,η} = exp ℓ`, `σ_ε²(u) = σ₀²exp(Δₙₑuₑ/σ₀²)`, noise coordinate `e = Fin.last q`. -/
def noisyCov (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → E) (Δ : ℕ → Fin (q + 1) → ℝ) (hΔ : ∀ n a, 0 < Δ n a)
    (σ0sq : ℝ) (hσ : 0 < σ0sq) : P2CovData (q + 1) r d where
  K := K
  x := x
  η0 := P.η0
  Δ := Δ
  Δ_pos := hΔ
  e := Fin.last q
  σ0sq := σ0sq
  σ0sq_pos := hσ
  F n u η ω := Real.exp (P.ℓ (p3Loc P.θ0 (jetΔ Δ n) fun i => u (Fin.castSucc i)) η ω)
  F_nonneg n u η ω := (Real.exp_pos _).le
  F_int n u η := P.integrable_exp _ η
  F_meas n u η := (Real.measurable_exp.comp (P.meas _ _)).aestronglyMeasurable
  dF := P.noisyDF Δ
  dF_meas n η a := by
    unfold noisyDF
    split_ifs with h
    · exact aestronglyMeasurable_const
    · exact ((P.hdr (jetΔ Δ) n _ 0 η).mul (Real.measurable_exp.comp (P.meas _ _))).aestronglyMeasurable
  dom n η a := P.noisy_dom K x Δ n η a
  hasDerivF n η a := ae_of_all _ fun ω => P.noisy_hasDerivF Δ n η a ω
  dF_noise n η := by simp [noisyDF]
  nv n u := σ0sq * Real.exp (Δ n (Fin.last q) * u (Fin.last q) / σ0sq)
  nv_pos n u := by positivity
  nv_zero n := by simp
  nv_deriv n a := noisy_nv_deriv Δ hσ n a

variable (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (Δ : ℕ → Fin (q + 1) → ℝ) (hΔ : ∀ n a, 0 < Δ n a)
  (σ0sq : ℝ) (hσ : 0 < σ0sq)

/-- **The representation base of the family's noisy data**: `f₀ = exp ℓ_{θ₀,η₀}`, `W = Σₙ(0,η₀)^{1/2}`. -/
def noisyBase : (P.noisyCov K x Δ hΔ σ0sq hσ).RepBase where
  f0 ω := Real.exp (P.ℓ P.θ0 P.η0 ω)
  F_zero n := by funext ω; exact P.at_zero Δ n P.η0 ω
  f0_pos ω := Real.exp_pos _
  f0_meas := Real.measurable_exp.comp (P.meas _ _)
  W n := (P.noisyCov K x Δ hΔ σ0sq hσ).whitenSqrt n
  unit n := P2CovData.whitenSqrt_unit n
  eq n := by rw [P2CovData.whitenSqrt, transpose_sqrt, cfcSqrt_mul_cfcSqrt ((P.noisyCov K x Δ hΔ σ0sq hσ).Sig_pd n 0 (P.noisyCov K x Δ hΔ σ0sq hσ).η0)]

/-- The noise rate `cₙ = Δₙₑ/σ₀²`. -/
def nc (n : ℕ) : ℝ := Δ n (Fin.last q) / σ0sq

/-- **The noisy symbol derivative** `∂_u R_{u,η} = (∂_u r_p) ⊕ (∂_u r_n)`, with `r_n = exp(cₙuₑ) - 1`. -/
def noisyDr (n : ℕ) (u : Fin (q + 1) → ℝ) (η : P2Vec r) : (E × Fin 2) ⊕ ℕ → ((Fin (q + 1) → ℝ) →L[ℝ] ℝ) :=
  Sum.elim (fun p => (P.DrE (jetΔ Δ) n (jetRest q u) η p.1).comp (jetRest q))
    fun _ => (Real.exp (nc Δ σ0sq n * u (Fin.last q)) * nc Δ σ0sq n) • ContinuousLinearMap.proj (Fin.last q)

/-- **The second noisy symbol derivative** `∂_u∂_{u_a}R_{u,η}`. -/
def noisyD2r (n : ℕ) (a : Fin (q + 1)) (u : Fin (q + 1) → ℝ) (η : P2Vec r) :
    (E × Fin 2) ⊕ ℕ → ((Fin (q + 1) → ℝ) →L[ℝ] ℝ) :=
  Sum.elim (fun p => if h : a = Fin.last q then 0 else
      (P.D2rE (jetΔ Δ) n (a.castPred h) (jetRest q u) η p.1).comp (jetRest q))
    fun _ => if a = Fin.last q then
      (Real.exp (nc Δ σ0sq n * u (Fin.last q)) * nc Δ σ0sq n * nc Δ σ0sq n) • ContinuousLinearMap.proj (Fin.last q)
      else 0

/-- **The envelopes**: `m_a = w_{γ_a} ⊕ 0` for a jet coordinate, `m_e = 0 ⊕ σ₀⁻²` for the noise variance. -/
def noisyEnv (n : ℕ) (a : Fin (q + 1)) : (E × Fin 2) ⊕ ℕ → ℝ :=
  Sum.elim (fun p => if h : a = Fin.last q then 0 else P.m (a.castPred h) p.1)
    fun _ => if a = Fin.last q then σ0sq⁻¹ else 0

/-- The symbol constant `C_b = max(C_b(P), e)`. -/
def nCb : ℝ := max P.Cb (Real.exp 1)

/-- `C_* = max(C_b, 1)`. -/
def nCs : ℝ := max P.nCb 1

/-- **The noisy `L²` representation of the family**, envelopes `M_a = C_*Δₐm_a`. -/
def noisyRep : L2Rep (q + 1) (P2Vec r) K ((E × Fin 2) ⊕ ℕ) :=
  (P.noisyCov K x Δ hΔ σ0sq hσ).l2Rep (P.noisyBase K x Δ hΔ σ0sq hσ) (P.noisyDr Δ σ0sq) (P.noisyD2r Δ σ0sq)
    (fun n a z => P.nCs * (Δ n a * P.noisyEnv σ0sq n a z))

lemma noisyDr_inl (n : ℕ) (u : Fin (q + 1) → ℝ) (η : P2Vec r) (p : E × Fin 2) (a : Fin (q + 1)) :
    P.noisyDr Δ σ0sq n u η (Sum.inl p) (Pi.single a 1) = if h : a = Fin.last q then 0 else
      P.DrE (jetΔ Δ) n (jetRest q u) η p.1 (Pi.single (a.castPred h) 1) := by
  by_cases h : a = Fin.last q
  · subst h; simp [noisyDr, jetRest_single_last]
  · simp [noisyDr, h, jetRest_single_ne h]

lemma noisyDr_inr (n : ℕ) (u : Fin (q + 1) → ℝ) (η : P2Vec r) (j : ℕ) (a : Fin (q + 1)) :
    P.noisyDr Δ σ0sq n u η (Sum.inr j) (Pi.single a 1) = if a = Fin.last q then
      Real.exp (nc Δ σ0sq n * u (Fin.last q)) * nc Δ σ0sq n else 0 := by
  by_cases h : a = Fin.last q
  · subst h; simp [noisyDr]
  · simp [noisyDr, h, Pi.single_apply, Ne.symm h]

lemma noisyD2r_inl (n : ℕ) (a : Fin (q + 1)) (u : Fin (q + 1) → ℝ) (η : P2Vec r) (p : E × Fin 2)
    (b : Fin (q + 1)) :
    P.noisyD2r Δ σ0sq n a u η (Sum.inl p) (Pi.single b 1) = if h : a = Fin.last q then 0 else
      if h' : b = Fin.last q then 0 else
        P.D2rE (jetΔ Δ) n (a.castPred h) (jetRest q u) η p.1 (Pi.single (b.castPred h') 1) := by
  by_cases h : a = Fin.last q
  · simp [noisyD2r, h]
  · by_cases h' : b = Fin.last q
    · subst h'; simp [noisyD2r, h, jetRest_single_last]
    · simp [noisyD2r, h, h', jetRest_single_ne h']

lemma noisyD2r_inr (n : ℕ) (a : Fin (q + 1)) (u : Fin (q + 1) → ℝ) (η : P2Vec r) (j : ℕ) (b : Fin (q + 1)) :
    P.noisyD2r Δ σ0sq n a u η (Sum.inr j) (Pi.single b 1) = if a = Fin.last q ∧ b = Fin.last q then
      Real.exp (nc Δ σ0sq n * u (Fin.last q)) * nc Δ σ0sq n * nc Δ σ0sq n else 0 := by
  by_cases h : a = Fin.last q
  · by_cases h' : b = Fin.last q
    · subst h h'; simp [noisyD2r]
    · simp [noisyD2r, h, h', Pi.single_apply, Ne.symm h']
  · simp [noisyD2r, h]

lemma noisyEnv_nonneg {σ0sq : ℝ} (hσ : 0 < σ0sq) (n : ℕ) (a : Fin (q + 1)) (z : (E × Fin 2) ⊕ ℕ) :
    0 ≤ P.noisyEnv σ0sq n a z := by
  cases z with
  | inl p => by_cases h : a = Fin.last q <;> simp [noisyEnv, h, (P.m_bd _ _).1]
  | inr j => by_cases h : a = Fin.last q <;> simp [noisyEnv, h]; exact hσ.le

lemma noisyEnv_le (n : ℕ) (a : Fin (q + 1)) (z : (E × Fin 2) ⊕ ℕ) :
    P.noisyEnv σ0sq n a z ≤ max 1 σ0sq⁻¹ := by
  cases z with
  | inl p => by_cases h : a = Fin.last q <;> simp [noisyEnv, h, (P.m_bd _ _).2]
  | inr j => by_cases h : a = Fin.last q <;> simp [noisyEnv, h]

lemma measurable_noisyEnv (n : ℕ) (a : Fin (q + 1)) : Measurable (P.noisyEnv σ0sq n a) := by
  refine measurable_fun_sum ?_ measurable_const
  show Measurable fun p : E × Fin 2 => if h : a = Fin.last q then (0 : ℝ) else P.m (a.castPred h) p.1
  by_cases h : a = Fin.last q
  · simp only [h, dite_true]; exact measurable_const
  · simp only [h, dite_false]; exact (P.measurable_m _).comp measurable_fst

/-- The local parameter sets `𝒰ₙ = {u : θ₀ + Δₙu ∈ U, |Δₙₑuₑ| ≤ σ₀²}` (the paper's
`Δₙ⁻¹(U × [σ₀²/2, 2σ₀²] − ϑ₀)` in the exponential coordinate). -/
def noisyU (n : ℕ) : Set (Fin (q + 1) → ℝ) :=
  {u | p3Loc P.θ0 (jetΔ Δ n) (jetRest q u) ∈ P.U ∧ |Δ n (Fin.last q) * u (Fin.last q)| ≤ σ0sq}

lemma noisy_r_hasFDerivAt (n : ℕ) (u : Fin (q + 1) → ℝ) (z : (E × Fin 2) ⊕ ℕ) :
    HasFDerivAt (fun v => (P.noisyRep K x Δ hΔ σ0sq hσ).r n v P.η0 z)
      ((P.noisyRep K x Δ hΔ σ0sq hσ).Dr n u P.η0 z) u := by
  cases z with
  | inl p =>
    exact (P.hC2 K x (jetΔ Δ) n (jetRest q u) P.η0 p.1).1.comp u (jetRest q).hasFDerivAt
  | inr j =>
    show HasFDerivAt (fun v : Fin (q + 1) → ℝ => σ0sq * Real.exp (Δ n (Fin.last q) * v (Fin.last q) / σ0sq) /
        σ0sq - 1) ((Real.exp (nc Δ σ0sq n * u (Fin.last q)) * nc Δ σ0sq n) •
          ContinuousLinearMap.proj (Fin.last q)) u
    have hp := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (q + 1) => ℝ) (Fin.last q)).hasFDerivAt
      (x := u)
    have h := ((hp.const_mul (nc Δ σ0sq n)).exp).sub_const 1
    refine (h.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun v => ?_)
    · ext w; simp; ring
    · simp only [ContinuousLinearMap.proj_apply, nc]
      rw [mul_div_cancel_left₀ _ hσ.ne']
      ring_nf

lemma noisy_Dr_hasFDerivAt (n : ℕ) (u : Fin (q + 1) → ℝ) (z : (E × Fin 2) ⊕ ℕ) (a : Fin (q + 1)) :
    HasFDerivAt (fun v => (P.noisyRep K x Δ hΔ σ0sq hσ).Dr n v P.η0 z (Pi.single a 1))
      ((P.noisyRep K x Δ hΔ σ0sq hσ).D2r n a u P.η0 z) u := by
  cases z with
  | inl p =>
    show HasFDerivAt (fun v => P.noisyDr Δ σ0sq n v P.η0 (Sum.inl p) (Pi.single a 1))
      (P.noisyD2r Δ σ0sq n a u P.η0 (Sum.inl p)) u
    simp_rw [P.noisyDr_inl]
    by_cases h : a = Fin.last q
    · simp only [h, dite_true, noisyD2r, Sum.elim_inl]; exact hasFDerivAt_const _ _
    · simp only [h, dite_false, noisyD2r, Sum.elim_inl]
      exact ((P.hC2 K x (jetΔ Δ) n (jetRest q u) P.η0 p.1).2 (a.castPred h)).comp u (jetRest q).hasFDerivAt
  | inr j =>
    show HasFDerivAt (fun v => P.noisyDr Δ σ0sq n v P.η0 (Sum.inr j) (Pi.single a 1))
      (P.noisyD2r Δ σ0sq n a u P.η0 (Sum.inr j)) u
    simp_rw [P.noisyDr_inr]
    by_cases h : a = Fin.last q
    · simp only [h, ite_true, noisyD2r, Sum.elim_inr]
      have hp := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (q + 1) => ℝ) (Fin.last q)).hasFDerivAt
        (x := u)
      have h2 := ((hp.const_mul (nc Δ σ0sq n)).exp).mul_const (nc Δ σ0sq n)
      refine h2.congr_fderiv ?_
      ext w; simp; ring
    · simp only [h, ite_false, noisyD2r, Sum.elim_inr]; exact hasFDerivAt_const _ _

variable {Δ} in
lemma jetΔ_nonneg (hΔ : ∀ n a, 0 < Δ n a) : ∀ n i, 0 ≤ jetΔ Δ n i := fun n i => (hΔ n _).le

lemma symb_at (hΔ : ∀ n a, 0 < Δ n a) (n : ℕ) {u : Fin (q + 1) → ℝ} (hu : u ∈ P.noisyU Δ σ0sq n) :
    (∀ a ω, |P.DrE (jetΔ Δ) n (jetRest q u) P.η0 ω (Pi.single a 1)| ≤
      P.Cb * (jetΔ Δ n a * P.m a ω)) ∧
    ∀ a b ω, |P.D2rE (jetΔ Δ) n a (jetRest q u) P.η0 ω (Pi.single b 1)| ≤
      P.Cb * ((jetΔ Δ n a * P.m a ω) * (jetΔ Δ n b * P.m b ω)) :=
  P.symb_bd (jetΔ Δ) (jetΔ_nonneg hΔ) (𝒰 := fun n => {w | p3Loc P.θ0 (jetΔ Δ n) w ∈ P.U})
    (fun _ _ hw => hw) (H := {P.η0}) (by simpa using P.η0_mem) n (jetRest q u) hu.1 P.η0 rfl

include hσ in
lemma exp_nc_le (n : ℕ) {u : Fin (q + 1) → ℝ} (hu : u ∈ P.noisyU Δ σ0sq n) :
    Real.exp (nc Δ σ0sq n * u (Fin.last q)) ≤ Real.exp 1 := by
  refine Real.exp_le_exp.2 ?_
  have h2 := hu.2
  rw [nc, div_mul_eq_mul_div, div_le_one hσ]
  exact (le_abs_self _).trans h2

include hΔ hσ in
lemma nc_nonneg (n : ℕ) : 0 ≤ nc Δ σ0sq n := div_nonneg (hΔ n _).le hσ.le

lemma Cb_le_nCb : P.Cb ≤ P.nCb := le_max_left _ _

lemma exp1_le_nCb : Real.exp 1 ≤ P.nCb := le_max_right _ _

lemma noisy_bd1 (n : ℕ) {u : Fin (q + 1) → ℝ} (hu : u ∈ P.noisyU Δ σ0sq n) (z : (E × Fin 2) ⊕ ℕ)
    (a : Fin (q + 1)) :
    |(P.noisyRep K x Δ hΔ σ0sq hσ).Dr n u P.η0 z (Pi.single a 1)| ≤
      P.nCb * (Δ n a * P.noisyEnv σ0sq n a z) := by
  show |P.noisyDr Δ σ0sq n u P.η0 z (Pi.single a 1)| ≤ _
  cases z with
  | inl p =>
    rw [P.noisyDr_inl]
    by_cases h : a = Fin.last q
    · simp [h, noisyEnv]
    · simp only [h, dite_false, noisyEnv, Sum.elim_inl]
      have hb := (P.symb_at Δ σ0sq hΔ n hu).1 (a.castPred h) p.1
      have e : jetΔ Δ n (a.castPred h) = Δ n a := by simp [jetΔ]
      rw [e] at hb
      exact hb.trans (mul_le_mul_of_nonneg_right P.Cb_le_nCb
        (mul_nonneg (hΔ n a).le (P.m_bd _ _).1))
  | inr j =>
    rw [P.noisyDr_inr]
    by_cases h : a = Fin.last q
    · subst h
      simp only [ite_true, noisyEnv, Sum.elim_inr]
      have hc := nc_nonneg Δ hΔ σ0sq hσ n
      rw [abs_of_nonneg (mul_nonneg (Real.exp_pos _).le hc)]
      have e : Δ n (Fin.last q) * σ0sq⁻¹ = nc Δ σ0sq n := by rw [nc, div_eq_mul_inv]
      rw [e]
      exact mul_le_mul ((P.exp_nc_le Δ σ0sq hσ n hu).trans P.exp1_le_nCb) le_rfl hc
        ((Real.exp_pos _).le.trans P.exp1_le_nCb)
    · simp [h, noisyEnv]

lemma noisy_bd2 (n : ℕ) {u : Fin (q + 1) → ℝ} (hu : u ∈ P.noisyU Δ σ0sq n) (z : (E × Fin 2) ⊕ ℕ)
    (a b : Fin (q + 1)) :
    |(P.noisyRep K x Δ hΔ σ0sq hσ).D2r n a u P.η0 z (Pi.single b 1)| ≤
      P.nCb * ((Δ n a * P.noisyEnv σ0sq n a z) * (Δ n b * P.noisyEnv σ0sq n b z)) := by
  show |P.noisyD2r Δ σ0sq n a u P.η0 z (Pi.single b 1)| ≤ _
  have hCb0 : 0 ≤ P.nCb := (Real.exp_pos 1).le.trans P.exp1_le_nCb
  cases z with
  | inl p =>
    rw [P.noisyD2r_inl]
    by_cases h : a = Fin.last q
    · simp only [h, dite_true, abs_zero]
      exact mul_nonneg hCb0 (mul_nonneg (mul_nonneg (hΔ n _).le (P.noisyEnv_nonneg hσ n _ _))
        (mul_nonneg (hΔ n _).le (P.noisyEnv_nonneg hσ n _ _)))
    · by_cases h' : b = Fin.last q
      · simp only [h, h', dite_true, dite_false, abs_zero]
        exact mul_nonneg hCb0 (mul_nonneg (mul_nonneg (hΔ n _).le (P.noisyEnv_nonneg hσ n _ _))
          (mul_nonneg (hΔ n _).le (P.noisyEnv_nonneg hσ n _ _)))
      · simp only [h, h', dite_false, noisyEnv, Sum.elim_inl]
        have hb := (P.symb_at Δ σ0sq hΔ n hu).2 (a.castPred h) (b.castPred h') p.1
        have e : ∀ c (hc : c ≠ Fin.last q), jetΔ Δ n (c.castPred hc) = Δ n c := fun c hc => by simp [jetΔ]
        rw [e a h, e b h'] at hb
        exact hb.trans (mul_le_mul_of_nonneg_right P.Cb_le_nCb
          (mul_nonneg (mul_nonneg (hΔ n a).le (P.m_bd _ _).1) (mul_nonneg (hΔ n b).le (P.m_bd _ _).1)))
  | inr j =>
    rw [P.noisyD2r_inr]
    by_cases h : a = Fin.last q ∧ b = Fin.last q
    · obtain ⟨rfl, rfl⟩ := h
      simp only [and_self, ite_true, noisyEnv, Sum.elim_inr]
      have hc := nc_nonneg Δ hΔ σ0sq hσ n
      have e : Δ n (Fin.last q) * σ0sq⁻¹ = nc Δ σ0sq n := by rw [nc, div_eq_mul_inv]
      rw [e, abs_of_nonneg (by positivity), mul_assoc]
      exact mul_le_mul ((P.exp_nc_le Δ σ0sq hσ n hu).trans P.exp1_le_nCb) le_rfl (by positivity) hCb0
    · rw [ite_eq_right h, abs_zero]
      exact mul_nonneg hCb0 (mul_nonneg (mul_nonneg (hΔ n _).le (P.noisyEnv_nonneg hσ n _ _))
        (mul_nonneg (hΔ n _).le (P.noisyEnv_nonneg hσ n _ _)))

/-- `J^ε_{n,j} = ∫_{|ω|≤N_n} w_{γ_j}²`, `N_n = K_n^{1/(2β)}`, `2β = s` (the order of the information about a
jet coordinate allowed by the model, `thm:part2`(a)(i)). -/
def Jε (n : ℕ) (j : Fin q) : ℝ :=
  (∫⁻ ω in closedBall (0 : E) (((K n : ℕ) : ℝ) ^ P.s⁻¹), ENNReal.ofReal ((1 + ‖ω‖) ^ (-(2 * P.γ j)))).toReal

lemma integral_chrW_eq {X : Type*} [MeasurableSpace X] {ν : Measure X} {k : ℕ} {φ : Fin k → X → ℝ}
    (hφ : L2Ortho ν φ) : ∫ z, chrW φ z ∂ν = k := by
  simp only [chrW]
  rw [integral_finsetSum _ fun i _ => (hφ.memLp i).integrable_sq]
  simp [sq, hφ.orth]

lemma m_sq (j : Fin q) (ω : E) : P.m j ω ^ 2 = (1 + ‖ω‖) ^ (-(2 * P.γ j)) := by
  simp only [m, wN, abs_norm]
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; ring_nf

/-- **(V3), `L²` part, for the noisy representation of the family**: from the norming conditions of the paper
(`Δₙₐ²J^ε_{n,a} ≤ C`, `Δₙₑ²Kₙ ≤ C`), via the trace link `trace_l2Mat_noisyBasisN` and `lem_nlmass_paper`. -/
theorem noisy_hL2 [Nontrivial E] {D : Set E} (hD : Bornology.IsBounded D) (hxD : ∀ n j, x n j ∈ D)
    (hK : ∀ᶠ n in atTop, 1 ≤ K n)
    (hnJ : ∃ Cn : ℝ, ∀ᶠ n in atTop, ∀ j : Fin q, Δ n (Fin.castSucc j) ^ 2 * P.Jε K n j ≤ Cn)
    (hnE : ∃ Cn : ℝ, ∀ᶠ n in atTop, Δ n (Fin.last q) ^ 2 * (K n : ℝ) ≤ Cn) :
    ∃ C' : ℝ, ∀ᶠ n in atTop, ∀ a, ∫ z, (Δ n a * P.noisyEnv σ0sq n a z) ^ 2 *
      chrW ((P.noisyRep K x Δ hΔ σ0sq hσ).φ n) z ∂(P.noisyRep K x Δ hΔ σ0sq hσ).ν n ≤ C' := by
  set R := P.noisyRep K x Δ hΔ σ0sq hσ
  set Bs := P.noisyBase K x Δ hΔ σ0sq hσ
  obtain ⟨CJ, hCJ⟩ := hnJ
  obtain ⟨CE, hCE⟩ := hnE
  have hdim : (finrank ℝ E : ℝ) < 2 * (P.s / 2) := by
    rw [finrank_euclideanSpace_fin]; linarith [P.s_gt]
  obtain ⟨C0, hC0, hL⟩ := lem_nlmass_paper hD (P.C0 / P.c0) P.s
    (div_nonneg P.C0_pos.le P.c0_pos.le) (Cf := P.C0) hσ hdim
  set d' := finrank ℝ E
  set vB := volume.real (ball (0 : E) 1)
  have hvB : 0 ≤ vB := ENNReal.toReal_nonneg
  have hK0 : ∀ γ : ℝ, 0 ≤ γ → 0 ≤ nlmassK d' vB (P.s / 2) γ := fun γ hγ => by
    unfold nlmassK
    have : 0 < 2 * (P.s / 2) + γ - d' := by linarith
    have : 0 ≤ (2 : ℝ) ^ γ / vB := div_nonneg (by positivity) hvB
    positivity
  have hterm : ∀ j : Fin q, 0 ≤ nlmassK d' vB (P.s / 2) (2 * P.γ j) := fun j =>
    hK0 _ (by linarith [P.γ_nonneg j])
  set SK := ∑ j, nlmassK d' vB (P.s / 2) (2 * P.γ j)
  have hSK : 0 ≤ SK := Finset.sum_nonneg fun j _ => hterm j
  refine ⟨σ0sq⁻¹ ^ 2 * max CE 0 + C0 * SK * max CJ 0, ?_⟩
  have hA : 0 ≤ σ0sq⁻¹ ^ 2 * max CE 0 := by positivity
  have hB : 0 ≤ C0 * SK * max CJ 0 := by positivity
  have hf0i : Integrable Bs.f0 := Bs.f0_int
  filter_upwards [hK, hCJ, hCE] with n hn hnJ' hnE' a
  have hφ := R.ortho n
  have hchr0 : ∀ z, 0 ≤ chrW (R.φ n) z := chrW_nonneg _
  by_cases ha : a = Fin.last q
  · subst ha
    -- the noise coordinate: `≤ (Δₑ/σ₀²)²Kₙ`
    set c := Δ n (Fin.last q) * σ0sq⁻¹
    have hc0 : 0 ≤ c := mul_nonneg (hΔ n _).le (inv_nonneg.2 hσ.le)
    have hle : ∀ z, (Δ n (Fin.last q) * P.noisyEnv σ0sq n (Fin.last q) z) ^ 2 * chrW (R.φ n) z ≤
        c ^ 2 * chrW (R.φ n) z := fun z => by
      refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg (hΔ n _).le
        (P.noisyEnv_nonneg hσ n _ z)) ?_ 2) (hchr0 z)
      cases z <;> simp [noisyEnv, c, hσ.le, (hΔ n _).le] <;> exact hc0
    have hi1 : Integrable (fun z => (Δ n (Fin.last q) * P.noisyEnv σ0sq n (Fin.last q) z) ^ 2 *
        chrW (R.φ n) z) (R.ν n) :=
      integrable_bdd_mul_chrW hφ (B := c ^ 2) ⟨(((P.measurable_noisyEnv σ0sq n _).const_mul _).pow_const
        2).aestronglyMeasurable, ae_of_all _ fun z => by
          rw [abs_of_nonneg (sq_nonneg _)]
          refine pow_le_pow_left₀ (mul_nonneg (hΔ n _).le (P.noisyEnv_nonneg hσ n _ z)) ?_ 2
          cases z <;> simp [noisyEnv, c, hσ.le, (hΔ n _).le] <;> exact hc0⟩
    have hi2 : Integrable (fun z => c ^ 2 * chrW (R.φ n) z) (R.ν n) :=
      (integrable_chrW hφ).const_mul _
    refine (integral_mono hi1 hi2 hle).trans ?_
    rw [integral_const_mul, integral_chrW_eq hφ]
    have : c ^ 2 * (K n : ℝ) = σ0sq⁻¹ ^ 2 * (Δ n (Fin.last q) ^ 2 * K n) := by simp only [c]; ring
    rw [this]
    calc _ ≤ σ0sq⁻¹ ^ 2 * max CE 0 := mul_le_mul_of_nonneg_left (hnE'.trans (le_max_left _ _)) (by positivity)
      _ ≤ _ := le_add_of_nonneg_right hB
  · -- a jet coordinate `a = castSucc j`
    set j := a.castPred ha
    set g : E → ℝ := fun ω => (Δ n a * P.m j ω) ^ 2
    have hgm : Measurable g := ((P.measurable_m j).const_mul _).pow_const 2
    have hgB : ∀ ω, |g ω| ≤ Δ n a ^ 2 * (1 + ‖ω‖) ^ (-(2 * P.γ j)) := fun ω => by
      show |(Δ n a * P.m j ω) ^ 2| ≤ _
      rw [abs_of_nonneg (sq_nonneg _), mul_pow, P.m_sq]
    have hgB' : ∀ ω, |g ω| ≤ Δ n a ^ 2 := fun ω => (hgB ω).trans (by
      have : (1 + ‖ω‖) ^ (-(2 * P.γ j)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos
        (by have := norm_nonneg ω; linarith) (by linarith [P.γ_nonneg j])
      nlinarith [sq_nonneg (Δ n a)])
    have hfun : (fun z => (Δ n a * P.noisyEnv σ0sq n a z) ^ 2) =
        Sum.elim (fun p : E × Fin 2 => g p.1) fun _ => (0 : ℝ) := by
      funext z; cases z <;> simp [noisyEnv, ha, g, j]
    have hBd : BddSymb (R.ν n) (Sum.elim (fun p : E × Fin 2 => g p.1) fun _ => (0 : ℝ)) (Δ n a ^ 2) :=
      ⟨(measurable_fun_sum (hgm.comp measurable_fst) measurable_const).aestronglyMeasurable,
        ae_of_all _ fun z => by cases z with
          | inl p => exact hgB' p.1
          | inr _ => simp only [Sum.elim_inr, abs_zero]; positivity⟩
    have hfz : ∀ z, (Δ n a * P.noisyEnv σ0sq n a z) ^ 2 =
        Sum.elim (fun p : E × Fin 2 => g p.1) (fun _ => (0 : ℝ)) z := fun z => congrFun hfun z
    simp_rw [hfz]
    rw [← trace_l2Mat hφ hBd]
    have htr := trace_l2Mat_noisyBasisN (μ := volume) Bs.f0_pos Bs.f0_meas hf0i (x n) (Bs.W n) (Bs.unit n) hσ
      (Bs.eq' n) hgm hgB' 0
    have e1 : R.ν n = noisyMeasN volume (K n) := rfl
    have e2 : R.φ n = noisyBasisN Bs.f0 (x n) (Bs.W n)⁻¹ σ0sq := rfl
    rw [e1, e2, htr, zero_mul, zero_mul, add_zero]
    -- `∫ g dμ^ε_T ≤ C₀Δ²K(2γ)J`
    have hf0even : ∀ ω, Bs.f0 (-ω) = Bs.f0 ω := fun ω => by
      show Real.exp (P.ℓ P.θ0 P.η0 (-ω)) = Real.exp (P.ℓ P.θ0 P.η0 ω); rw [P.even]
    have hdecay : ∀ ω, Bs.f0 ω ≤ P.C0 * (1 + ‖ω‖) ^ (-(2 * (P.s / 2))) := fun ω => by
      rw [show -(2 * (P.s / 2)) = -P.s by ring]; exact P.hi ω
    obtain ⟨-, -, h3⟩ := hL Bs.f0 Bs.f0_pos hf0even Bs.f0_meas hf0i P.ratio0 hdecay (x n) (hxD n) hn
    have hb := h3 g hgm (by linarith [P.γ_nonneg j]) (sq_nonneg (Δ n a)) hgB
    rw [show 2 * (P.s / 2) = P.s by ring] at hb
    have hk0 := gramDensEps_nonneg (μ := volume) (x n) (fun ω => (Bs.f0_pos ω).le) hf0i hσ
    have hkm := measurable_gramDensEps (μ := volume) (x n) Bs.f0_meas σ0sq
    have hint : (∫ ω, g ω * gramDensEps volume (x n) Bs.f0 σ0sq ω) =
        (∫⁻ ω, ENNReal.ofReal |g ω|
          ∂(volume.withDensity fun ω => ENNReal.ofReal (gramDensEps volume (x n) Bs.f0 σ0sq ω))).toReal := by
      rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun ω => mul_nonneg (sq_nonneg _) (hk0 ω))
        ((hgm.mul hkm).aestronglyMeasurable), lintegral_withDensity_eq_lintegral_mul₀
        (f := fun ω => ENNReal.ofReal (gramDensEps volume (x n) Bs.f0 σ0sq ω))
        (ENNReal.measurable_ofReal.comp hkm).aemeasurable
        (g := fun ω => ENNReal.ofReal |g ω|) (ENNReal.measurable_ofReal.comp hgm.abs).aemeasurable]
      congr 1
      refine lintegral_congr fun ω => ?_
      simp only [Pi.mul_apply]
      rw [← ENNReal.ofReal_mul (hk0 ω), mul_comm, abs_of_nonneg (sq_nonneg _)]
    have hfin : (∫⁻ ω in closedBall (0 : E) (((K n : ℕ) : ℝ) ^ P.s⁻¹),
        ENNReal.ofReal ((1 + ‖ω‖) ^ (-(2 * P.γ j)))) ≠ ∞ := by
      refine ne_top_of_le_ne_top (measure_closedBall_lt_top (μ := volume) (x := (0 : E))
        (r := ((K n : ℕ) : ℝ) ^ P.s⁻¹)).ne ?_
      calc _ ≤ ∫⁻ _ in closedBall (0 : E) (((K n : ℕ) : ℝ) ^ P.s⁻¹), (1 : ℝ≥0∞) :=
            lintegral_mono fun ω => by
              rw [← ENNReal.ofReal_one]
              exact ENNReal.ofReal_le_ofReal (Real.rpow_le_one_of_one_le_of_nonpos (by
                have := norm_nonneg ω; linarith) (by linarith [P.γ_nonneg j]))
        _ = _ := by rw [lintegral_one, Measure.restrict_apply_univ]
    have hle := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) hb
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg hC0 (sq_nonneg _))
      (hterm j))] at hle
    rw [hint]
    have hJ := hnJ' j
    have ea : Δ n (Fin.castSucc j) = Δ n a := by simp [j]
    rw [ea] at hJ
    change _ ≤ C0 * Δ n a ^ 2 * nlmassK d' vB (P.s / 2) (2 * P.γ j) * P.Jε K n j at hle
    have hJ0 : 0 ≤ P.Jε K n j := ENNReal.toReal_nonneg
    have hsingle : nlmassK d' vB (P.s / 2) (2 * P.γ j) ≤ SK :=
      Finset.single_le_sum (fun b _ => hterm b) (Finset.mem_univ j)
    calc _ ≤ C0 * Δ n a ^ 2 * nlmassK d' vB (P.s / 2) (2 * P.γ j) * P.Jε K n j := hle
      _ = C0 * nlmassK d' vB (P.s / 2) (2 * P.γ j) * (Δ n a ^ 2 * P.Jε K n j) := by ring
      _ ≤ C0 * SK * max CJ 0 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hsingle hC0) (hJ.trans (le_max_left _ _))
            (mul_nonneg (sq_nonneg _) hJ0) (mul_nonneg hC0 hSK)
      _ ≤ _ := le_add_of_nonneg_left hA

lemma measurable_noisyDr (n : ℕ) (a : Fin (q + 1)) (u : Fin (q + 1) → ℝ) (η : P2Vec r) :
    Measurable fun z => P.noisyDr Δ σ0sq n u η z (Pi.single a 1) := by
  refine measurable_fun_sum ?_ ?_
  · have e : ((fun z => P.noisyDr Δ σ0sq n u η z (Pi.single a 1)) ∘ Sum.inl) = fun p : E × Fin 2 =>
        if h : a = Fin.last q then 0 else P.DrE (jetΔ Δ) n (jetRest q u) η p.1 (Pi.single (a.castPred h) 1) := by
      funext p; exact P.noisyDr_inl Δ σ0sq n u η p a
    rw [e]
    by_cases h : a = Fin.last q
    · simp only [h, dite_true]; exact measurable_const
    · simp only [h, dite_false]; exact (P.hdr (jetΔ Δ) n _ _ η).comp measurable_fst
  · have e : ((fun z => P.noisyDr Δ σ0sq n u η z (Pi.single a 1)) ∘ Sum.inr) = fun _ : ℕ =>
        if a = Fin.last q then Real.exp (nc Δ σ0sq n * u (Fin.last q)) * nc Δ σ0sq n else 0 := by
      funext j; exact P.noisyDr_inr Δ σ0sq n u η j a
    rw [e]; exact measurable_const

/-- **`LocalM` for the noisy representation of the family** (`thm:lk-verify`, bounded case, with
`μ = μ^ε_T`, `m_a = w_{γ_a}`, constant envelope for `σ_ε²`): from the paper's conditions — `ass:ellip`,
`ass:score`(a) (the family `P`), `U` a neighbourhood of `θ₀`, locations in a bounded set, `Kₙ ≥ 1` — and the
norming conditions (V3) `Δₙ → 0`, `Δₙₐ²J^ε_{n,a} ≤ C`, `Δₙₑ²Kₙ ≤ C`. -/
theorem noisy_localM [Nontrivial E] (hU : P.U ∈ 𝓝 P.θ0) {D : Set E} (hD : Bornology.IsBounded D)
    (hxD : ∀ n j, x n j ∈ D) (hK : ∀ᶠ n in atTop, 1 ≤ K n)
    (hΔ0 : ∀ a, Tendsto (fun n => Δ n a) atTop (𝓝 0))
    (hnJ : ∃ Cn : ℝ, ∀ᶠ n in atTop, ∀ j : Fin q, Δ n (Fin.castSucc j) ^ 2 * P.Jε K n j ≤ Cn)
    (hnE : ∃ Cn : ℝ, ∀ᶠ n in atTop, Δ n (Fin.last q) ^ 2 * (K n : ℝ) ≤ Cn) :
    (P.noisyRep K x Δ hΔ σ0sq hσ).LocalM := by
  set R := P.noisyRep K x Δ hΔ σ0sq hσ
  have hMx : 0 < max 1 σ0sq⁻¹ := lt_max_of_lt_left one_pos
  -- balls
  have hball : ∀ T : ℝ, ∀ᶠ n in atTop, closedBall (0 : Fin (q + 1) → ℝ) T ⊆ P.noisyU Δ σ0sq n := by
    intro T
    have h1 := P.balls_locSet (Δ := jetΔ Δ) (fun i => hΔ0 _) hU T
    have hT1 : 0 < |T| + 1 := by positivity
    have h2 : ∀ᶠ n in atTop, |Δ n (Fin.last q)| ≤ σ0sq / (|T| + 1) := by
      have := (hΔ0 (Fin.last q)).abs
      rw [abs_zero] at this
      exact this.eventually (ge_mem_nhds (by positivity))
    filter_upwards [h1, h2] with n hn1 hn2 u hu
    have hu' : ‖u‖ ≤ T := mem_closedBall_zero_iff.1 hu
    refine ⟨hn1 (mem_closedBall_zero_iff.2 ((norm_jetRest_le u).trans hu')), ?_⟩
    have hue : |u (Fin.last q)| ≤ |T| := by
      have := norm_le_pi_norm u (Fin.last q); rw [Real.norm_eq_abs] at this
      exact this.trans (hu'.trans (le_abs_self T))
    rw [abs_mul]
    calc |Δ n (Fin.last q)| * |u (Fin.last q)| ≤ σ0sq / (|T| + 1) * |T| :=
          mul_le_mul hn2 hue (abs_nonneg _) (by positivity)
      _ ≤ σ0sq / (|T| + 1) * (|T| + 1) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = σ0sq := by field_simp
  refine R.localM_of_bounds (𝒰 := P.noisyU Δ σ0sq) hball (Δ := Δ) (mₑ := P.noisyEnv σ0sq)
    (Cb := P.nCb) (Cs := P.nCs) ((Real.exp_pos 1).le.trans P.exp1_le_nCb) le_rfl (fun _ _ _ => rfl)
    (fun n a z => mul_nonneg (hΔ n a).le (P.noisyEnv_nonneg hσ n a z))
    (fun n a u => (P.measurable_noisyDr Δ σ0sq n a u _).aestronglyMeasurable)
    (Eventually.of_forall fun n u hu z => ⟨P.noisy_r_hasFDerivAt K x Δ hΔ σ0sq hσ n u z,
      fun a => P.noisy_Dr_hasFDerivAt K x Δ hΔ σ0sq hσ n u z a,
      fun a => P.noisy_bd1 K x Δ hΔ σ0sq hσ n hu z a, fun a b => P.noisy_bd2 K x Δ hΔ σ0sq hσ n hu z a b⟩)
    (fun n a => integrable_bdd_mul_chrW (R.ortho n) (B := (Δ n a * max 1 σ0sq⁻¹) ^ 2)
      ⟨(((P.measurable_noisyEnv σ0sq n a).const_mul _).pow_const 2).aestronglyMeasurable,
        ae_of_all _ fun z => by
          rw [abs_of_nonneg (sq_nonneg _)]
          exact pow_le_pow_left₀ (mul_nonneg (hΔ n a).le (P.noisyEnv_nonneg hσ n a z))
            (mul_le_mul_of_nonneg_left (P.noisyEnv_le σ0sq n a z) (hΔ n a).le) 2⟩)
    (P.noisy_hL2 K x Δ hΔ σ0sq hσ hD hxD hK hnJ hnE) (fun a ε hε => ?_)
  have := (hΔ0 a).eventually (ge_mem_nhds (div_pos hε hMx))
  filter_upwards [this] with n hn z
  calc Δ n a * P.noisyEnv σ0sq n a z ≤ ε / max 1 σ0sq⁻¹ * max 1 σ0sq⁻¹ :=
        mul_le_mul hn (P.noisyEnv_le σ0sq n a z) (P.noisyEnv_nonneg hσ n a z) (by positivity)
    _ = ε := by field_simp

/-- **`Dr0`**: the symbol derivative of the family's noisy representation at `(0,η₀)` is the noisy symbol
derivative `dSymb` of `P2L2Lan`. -/
lemma noisy_Dr0 (n : ℕ) (a : Fin (q + 1)) (z : (E × Fin 2) ⊕ ℕ) :
    P.noisyDr Δ σ0sq n 0 P.η0 z (Pi.single a 1) =
      P2CovData.dSymb (C := P.noisyCov K x Δ hΔ σ0sq hσ) (P.noisyBase K x Δ hΔ σ0sq hσ) n a z := by
  cases z with
  | inl p =>
    rw [P.noisyDr_inl]
    by_cases h : a = Fin.last q
    · subst h; simp [P2CovData.dSymb, noisyCov, noisyDF]
    · simp only [h, dite_false, P2CovData.dSymb, Sum.elim_inl, noisyCov, noisyDF, map_zero]
      have := Real.exp_pos (P.ℓ P.θ0 P.η0 p.1)
      show _ = _ / Real.exp (P.ℓ P.θ0 P.η0 p.1)
      field_simp
  | inr j =>
    rw [P.noisyDr_inr]
    by_cases h : a = Fin.last q
    · subst h; simp [P2CovData.dSymb, noisyCov, nc]
    · simp [P2CovData.dSymb, noisyCov, h]

/-- **`thm:part2`(b), local asymptotic normality at `η₀`, on the model of a family satisfying the paper's
conditions with measurement error**: `ass:ellip`, `ass:score`(a) (`P`), `U` a neighbourhood of `θ₀`, `σ_{ε,0}² > 0`,
locations in a bounded set, `Kₙ ≥ 1`, and the norming conditions (V3) of `sec:nuggetlan`. Nothing else is named:
`LocalM` (`noisy_localM`), `Reg` (`l2Rep_Reg`) and the consistency `Dr0` (`noisy_Dr0`) are derived. -/
theorem noisy_lan [Nontrivial E] (A : P2Atoms (q + 1) r K) (hU : P.U ∈ 𝓝 P.θ0) {D : Set E}
    (hD : Bornology.IsBounded D) (hxD : ∀ n j, x n j ∈ D) (hK : ∀ᶠ n in atTop, 1 ≤ K n)
    (hΔ0 : ∀ a, Tendsto (fun n => Δ n a) atTop (𝓝 0))
    (hnJ : ∃ Cn : ℝ, ∀ᶠ n in atTop, ∀ j : Fin q, Δ n (Fin.castSucc j) ^ 2 * P.Jε K n j ≤ Cn)
    (hnE : ∃ Cn : ℝ, ∀ᶠ n in atTop, Δ n (Fin.last q) ^ 2 * (K n : ℝ) ≤ Cn) :
    ((P.noisyCov K x Δ hΔ σ0sq hσ).toModel A).LAN ((P.noisyCov K x Δ hΔ σ0sq hσ).toModel A).η0 := by
  set C := P.noisyCov K x Δ hΔ σ0sq hσ
  set Bs := P.noisyBase K x Δ hΔ σ0sq hσ
  -- `Δ` is bounded (it converges)
  have hbdd : ∃ B : ℝ, ∀ n a, Δ n a ≤ B := by
    have : ∀ a, ∃ B : ℝ, ∀ n, Δ n a ≤ B := fun a => by
      obtain ⟨B, hB⟩ := (hΔ0 a).bddAbove_range
      exact ⟨B, fun n => hB ⟨n, rfl⟩⟩
    choose B hB using this
    exact ⟨∑ a, |B a|, fun n a => (hB a n).trans ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun a => |B a|) (fun _ _ => abs_nonneg _) (Finset.mem_univ a)))⟩
  obtain ⟨B, hB⟩ := hbdd
  have hdm : ∀ n a, Measurable (C.dF n C.η0 a) := fun n a => by
    show Measurable (P.noisyDF Δ n P.η0 a)
    unfold noisyDF
    split_ifs with h
    · exact measurable_const
    · exact (P.hdr (jetΔ Δ) n _ 0 P.η0).mul (Real.measurable_exp.comp (P.meas _ _))
  have hKb : ∀ n a ω, |C.dF n C.η0 a ω| ≤ (|B| * P.Cb) * Bs.f0 ω := fun n a ω => by
    show |P.noisyDF Δ n P.η0 a ω| ≤ (|B| * P.Cb) * Real.exp (P.ℓ P.θ0 P.η0 ω)
    unfold noisyDF
    by_cases h : a = Fin.last q
    · simp only [h, dite_true, Pi.zero_apply, abs_zero]
      have := P.Cb_nonneg; positivity
    · simp only [h, dite_false]
      have hu : (0 : Fin (q + 1) → ℝ) ∈ P.noisyU Δ σ0sq n := by
        refine ⟨by rw [map_zero, p3Loc_zero]; exact P.θ0_mem, by simp [hσ.le]⟩
      have hb := (P.symb_at Δ σ0sq hΔ n hu).1 (a.castPred h) ω
      rw [map_zero] at hb
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      refine mul_le_mul_of_nonneg_right (hb.trans ?_) (Real.exp_pos _).le
      have hm := P.m_bd (a.castPred h) ω
      have hΔa : jetΔ Δ n (a.castPred h) ≤ |B| := (hB n _).trans (le_abs_self _)
      have h0 : 0 ≤ jetΔ Δ n (a.castPred h) := (hΔ n _).le
      calc P.Cb * (jetΔ Δ n (a.castPred h) * P.m (a.castPred h) ω) ≤ P.Cb * (|B| * 1) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hΔa hm.2 hm.1 (abs_nonneg _)) P.Cb_nonneg
        _ = |B| * P.Cb := by ring
  have hFm : ∀ n u, Measurable (C.F n u C.η0) := fun n u => Real.measurable_exp.comp (P.meas _ _)
  exact P2CovData.lan_of_l2Rep_localM A Bs (P.noisyDr Δ σ0sq) (P.noisyD2r Δ σ0sq)
    (fun n a z => P.nCs * (Δ n a * P.noisyEnv σ0sq n a z)) (P.noisy_Dr0 K x Δ hΔ σ0sq hσ) hFm hdm _ hKb
    (fun n a => ((P.measurable_noisyEnv σ0sq n a).const_mul _).const_mul _)
    (fun n a => ⟨P.nCs * (Δ n a * max 1 σ0sq⁻¹), fun z => by
      have hCs : 0 ≤ P.nCs := zero_le_one.trans (le_max_right _ _)
      rw [abs_of_nonneg (mul_nonneg hCs (mul_nonneg (hΔ n a).le (P.noisyEnv_nonneg hσ n a z)))]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (P.noisyEnv_le σ0sq n a z) (hΔ n a).le) hCs⟩)
    (P.noisy_localM K x Δ hΔ σ0sq hσ hU hD hxD hK hΔ0 hnJ hnE)

/-- The orders of the coordinates: `γ_a` for a jet coordinate, `0` for the noise variance. -/
def noisyγ (a : Fin (q + 1)) : ℝ := if h : a = Fin.last q then 0 else P.γ (a.castPred h)

/-- **The conditions `P2NlMassHyp` of `lem:nlmass`** on the family's noisy model (`ass:tr-density`(i) from
`ass:ellip` by Peetre's inequality, `f₀ ≤ C(1+|ω|)^{-2β}`, `2β = s > d`, and `|s_a| ≤ C_bw_{γ_a}` from
`ass:score`(a)), for locations in a bounded set. -/
def noisyNlMassHyp {D : Set E} (hD : Bornology.IsBounded D) (hxD : ∀ n j, x n j ∈ D) :
    (P.noisyCov K x Δ hΔ σ0sq hσ).P2NlMassHyp where
  D := D
  D_bdd := hD
  x_mem := hxD
  f0 ω := Real.exp (P.ℓ P.θ0 P.η0 ω)
  F_zero n := by funext ω; exact P.at_zero Δ n P.η0 ω
  f0_pos ω := Real.exp_pos _
  f0_even ω := by rw [P.even]
  f0_meas := Real.measurable_exp.comp (P.meas _ _)
  CF := P.C0 / P.c0
  M := P.s
  CF_nonneg := div_nonneg P.C0_pos.le P.c0_pos.le
  ratio := P.ratio0
  β := P.s / 2
  Cf := P.C0
  decay ω := by rw [show -(2 * (P.s / 2)) = -P.s by ring]; exact P.hi ω
  dim_lt := by rw [finrank_euclideanSpace_fin]; linarith [P.s_gt]
  γ := P.noisyγ
  γ_nonneg a := by unfold noisyγ; split_ifs <;> [exact le_rfl; exact P.γ_nonneg _]
  Cs := P.Cb
  Cs_nonneg := P.Cb_nonneg
  dF_meas' n a := by
    show Measurable (P.noisyDF Δ n P.η0 a)
    unfold noisyDF
    split_ifs with h
    · exact measurable_const
    · exact (P.hdr (jetΔ Δ) n _ 0 P.η0).mul (Real.measurable_exp.comp (P.meas _ _))
  symb n a ha ω := by
    show |P.noisyDF Δ n P.η0 a ω| ≤ Δ n a * (P.Cb * (1 + ‖ω‖) ^ (-P.noisyγ a)) * Real.exp (P.ℓ P.θ0 P.η0 ω)
    have h : a ≠ Fin.last q := ha
    have hu : (0 : Fin (q + 1) → ℝ) ∈ P.noisyU Δ σ0sq n := by
      refine ⟨by rw [map_zero, p3Loc_zero]; exact P.θ0_mem, by simp [hσ.le]⟩
    have hb := (P.symb_at Δ σ0sq hΔ n hu).1 (a.castPred h) ω
    rw [map_zero] at hb
    simp only [noisyDF, noisyγ, h, dite_false]
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    refine mul_le_mul_of_nonneg_right (hb.trans (le_of_eq ?_)) (Real.exp_pos _).le
    simp only [m, wN, abs_norm, jetΔ, Fin.castSucc_castPred]
    ring

/-- **`thm:part2`(a)(i), jet part, on the family's noisy model**: for every design in `D` and every `n` with
`Kₙ ≥ 1`, `I_{n,aa} ≤ C∫_{|ω|≤N_n}(1+|ω|)^{-2γ_a}` for every jet coordinate (`info_jet_le`). -/
theorem noisy_info_jet_le [Nontrivial E] (A : P2Atoms (q + 1) r K) {D : Set E} (hD : Bornology.IsBounded D)
    (hxD : ∀ n j, x n j ∈ D) :
    ∃ Cc : ℝ, 0 ≤ Cc ∧ ∀ n, 1 ≤ K n → ∀ j : Fin q,
      ((P.noisyCov K x Δ hΔ σ0sq hσ).toModel A).Info n 0 ((P.noisyCov K x Δ hΔ σ0sq hσ).toModel A).η0
        (Fin.castSucc j) (Fin.castSucc j) ≤
        Cc * (∫⁻ ω in closedBall (0 : E) (((K n : ℕ) : ℝ) ^ (2 * (P.s / 2))⁻¹),
          ENNReal.ofReal ((1 + ‖ω‖) ^ (-(2 * P.γ j)))).toReal := by
  obtain ⟨Cc, hCc, h⟩ := P2CovData.info_jet_le A (P.noisyNlMassHyp K x Δ hΔ σ0sq hσ hD hxD)
  refine ⟨Cc, hCc, fun n hn j => ?_⟩
  have := h n hn (Fin.castSucc j) (Fin.castSucc_ne_last j)
  have e : (P.noisyNlMassHyp K x Δ hΔ σ0sq hσ hD hxD).γ (Fin.castSucc j) = P.γ j := by
    simp [noisyNlMassHyp, noisyγ, Fin.castSucc_ne_last]
  rw [e] at this
  exact this

/-- **`thm:part2`(a)(ii) on the family's noisy model** (`nlnoise_paper`): with `Kₙ → ∞`,
`I_{n,εε}/(Kₙ/(2σ⁴)) → 1`, and the cross entries are at most `C∫_{|ω|≤N_n}(1+|ω|)^{-γ_a}`. -/
theorem noisy_nlnoise [Nontrivial E] (A : P2Atoms (q + 1) r K) {D : Set E} (hD : Bornology.IsBounded D)
    (hxD : ∀ n j, x n j ∈ D) (hK : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop) :
    let M := (P.noisyCov K x Δ hΔ σ0sq hσ).toModel A
    ∃ Cc : ℝ, 0 ≤ Cc ∧
    Tendsto (fun n => M.Info n 0 M.η0 (Fin.last q) (Fin.last q) / ((M.N n : ℝ) / (2 * σ0sq ^ 2))) atTop (𝓝 1) ∧
    (∀ j : Fin q, ∀ᶠ n in atTop, |M.Info n 0 M.η0 (Fin.castSucc j) (Fin.last q)| ≤
      Cc / (2 * σ0sq) * (P.noisyNlMassHyp K x Δ hΔ σ0sq hσ hD hxD).menv1 n (Fin.castSucc j)) := by
  intro M
  obtain ⟨Cc, hCc, h1, h2, -⟩ := P2CovData.nlnoise_paper A (P.noisyNlMassHyp K x Δ hΔ σ0sq hσ hD hxD) hK
  exact ⟨Cc, hCc, h1, fun j => h2 _ (Fin.castSucc_ne_last j)⟩

end P1ScoreFamily

/-! ### A non-degenerate instance -/

section Instance

/-- The log-density `log f_θ(ω) = θ₀ + θ₁w_{γ₁}(ω) − s log(1+|ω|)` (the nuisance `η ∈ ℝ^r` is inert). -/
def inst2ℓ (s γ₁ : ℝ) (θ : Fin 2 → ℝ) (_η : P2Vec r) (ω : E) : ℝ :=
  θ 0 + θ 1 * wN γ₁ ‖ω‖ - s * Real.log (1 + ‖ω‖)

/-- **A family satisfying `ass:ellip` and `ass:score`(a)** with any nuisance space `ℝ^r` (inert), the leading term
`θ₀` (order `0`) and a jet coordinate `θ₁` of order `γ₁` (`f_θ = e^{θ₀}(1+|ω|)^{-s}exp(θ₁w_{γ₁})`). -/
def inst2Family (s γ₁ γ' : ℝ) (hs : (d : ℝ) < s) (hγ₁ : 0 ≤ γ₁) (hγ' : (d : ℝ) < 2 * γ') :
    P1ScoreFamily 2 (P2Vec r) d where
  ℓ := inst2ℓ s γ₁
  Dℓ _ _ ω := instDℓ γ₁ ω
  D2ℓ _ _ _ _ := 0
  Dηℓ _ _ _ := 0
  DηDℓ _ _ _ _ := 0
  θ0 := 0
  η0 := 0
  s := s
  γ := ![0, γ₁]
  γ' := γ'
  U := Metric.closedBall 0 1
  H' := Metric.closedBall 0 1
  Cℓ := 1
  RU := 1
  RH := 1
  s_gt := hs
  γ_nonneg a := by fin_cases a <;> simp [hγ₁]
  γ'_gt := hγ'
  U_convex := convex_closedBall _ _
  H'_convex := convex_closedBall _ _
  θ0_mem := Metric.mem_closedBall_self zero_le_one
  η0_mem := Metric.mem_closedBall_self zero_le_one
  U_bd θ h := by simpa [dist_eq_norm] using h
  H'_bd η h := by simpa [dist_eq_norm] using h
  Cℓ_nonneg := zero_le_one
  d1 θ η ω := by
    have e : (fun t : Fin 2 → ℝ => inst2ℓ s γ₁ t η ω) = fun t =>
        instDℓ γ₁ ω t + (- (s * Real.log (1 + ‖ω‖))) := by
      funext t; simp [inst2ℓ, instDℓ]; ring
    rw [e]; exact (instDℓ γ₁ ω).hasFDerivAt.add_const _
  d2 a θ η ω := hasFDerivAt_const _ _
  dη θ _ η _ ω := hasFDerivAt_const _ _
  dηd a θ _ η _ ω := hasFDerivAt_const _ _
  meas θ η := by
    unfold inst2ℓ
    exact (measurable_const.add (measurable_const.mul (measurable_wN γ₁))).sub
      (measurable_const.mul (Real.measurable_log.comp (measurable_const.add measurable_norm)))
  measD θ η a := by
    simp only [instDℓ_single]
    split_ifs
    · exact measurable_const
    · exact measurable_wN γ₁
  even θ η ω := by simp [inst2ℓ]
  c0 := 1
  C0 := 1
  c0_pos := one_pos
  lo ω := by
    have : Real.exp (inst2ℓ s γ₁ 0 (0 : P2Vec r) ω) = (1 + ‖ω‖) ^ (-s) := by
      rw [Real.rpow_def_of_pos (by positivity)]; simp [inst2ℓ]; ring_nf
    rw [this, one_mul]
  hi ω := by
    have : Real.exp (inst2ℓ s γ₁ 0 (0 : P2Vec r) ω) = (1 + ‖ω‖) ^ (-s) := by
      rw [Real.rpow_def_of_pos (by positivity)]; simp [inst2ℓ]; ring_nf
    rw [this, one_mul]
  b1 θ _ η _ a ω := by
    rw [instDℓ_single]
    fin_cases a
    · simp [wN]
    · simp [abs_of_nonneg (wN_nonneg _ _)]
  b2 θ _ η _ a b ω := by
    have : |((0 : (Fin 2 → ℝ) →L[ℝ] ℝ) (Pi.single b 1))| = 0 := by simp
    refine this.le.trans ?_
    exact mul_nonneg zero_le_one (mul_nonneg (wN_nonneg _ _) (wN_nonneg _ _))
  bη θ _ η _ ω := by
    rw [norm_zero]; exact mul_nonneg zero_le_one (wN_nonneg _ _)
  bηd a θ _ η _ ω := by
    rw [norm_zero]; exact mul_nonneg zero_le_one (mul_nonneg (wN_nonneg _ _) (wN_nonneg _ _))
  locDom θ η := by
    refine ⟨1, one_pos, max (Real.exp (2 * (‖θ‖ + 1))) 1, fun t ht ω => ⟨?_, fun a => ?_⟩⟩
    · have ht' : ‖t‖ ≤ ‖θ‖ + 1 := by
        have := norm_le_norm_add_norm_sub' t θ
        rw [Metric.mem_ball, dist_eq_norm] at ht; linarith
      have h0 : |t 0| ≤ ‖θ‖ + 1 := by
        have := norm_le_pi_norm t 0; rw [Real.norm_eq_abs] at this; linarith
      have h1 : |t 1| ≤ ‖θ‖ + 1 := by
        have := norm_le_pi_norm t 1; rw [Real.norm_eq_abs] at this; linarith
      have w1 := wN_nonneg γ₁ ‖ω‖
      have w1' := wN_le_one hγ₁ ‖ω‖
      have hb : t 0 + t 1 * wN γ₁ ‖ω‖ ≤ 2 * (‖θ‖ + 1) := by
        have a1 : t 1 * wN γ₁ ‖ω‖ ≤ |t 1| := by
          calc t 1 * wN γ₁ ‖ω‖ ≤ |t 1| * wN γ₁ ‖ω‖ := mul_le_mul_of_nonneg_right (le_abs_self _) w1
            _ ≤ |t 1| * 1 := mul_le_mul_of_nonneg_left w1' (abs_nonneg _)
            _ = |t 1| := mul_one _
        linarith [le_abs_self (t 0)]
      have e : Real.exp (inst2ℓ s γ₁ t η ω) = Real.exp (t 0 + t 1 * wN γ₁ ‖ω‖) * (1 + ‖ω‖) ^ (-s) := by
        rw [Real.rpow_def_of_pos (by positivity), ← Real.exp_add]; unfold inst2ℓ; ring_nf
      rw [e]
      exact mul_le_mul_of_nonneg_right ((Real.exp_le_exp.2 hb).trans (le_max_left _ _)) (by positivity)
    · show |instDℓ γ₁ ω (Pi.single a 1)| ≤ _
      rw [instDℓ_single]
      refine le_trans ?_ (le_max_right _ _)
      split_ifs
      · simp
      · rw [abs_of_nonneg (wN_nonneg _ _)]; exact wN_le_one hγ₁ _

/-- The instance is non-degenerate in the jet: `θ₁` changes the spectral density at every `ω`. -/
lemma inst2Family_nondeg (s γ₁ γ' : ℝ) (hs : (d : ℝ) < s) (hγ₁ : 0 ≤ γ₁) (hγ' : (d : ℝ) < 2 * γ') (ω : E) :
    (inst2Family (r := r) s γ₁ γ' hs hγ₁ hγ').ℓ ![0, 1] 0 ω ≠ (inst2Family (r := r) s γ₁ γ' hs hγ₁ hγ').ℓ 0 0 ω := by
  have h1 : 0 < wN γ₁ ‖ω‖ := Real.rpow_pos_of_pos (by positivity) _
  simp only [inst2Family, inst2ℓ]
  simp; exact h1.ne'

/-- `U = B̄(0,1)` is a neighbourhood of `θ₀ = 0` (the hypothesis `hU` of `noisy_lan`). -/
lemma inst2Family_U (s γ₁ γ' : ℝ) (hs : (d : ℝ) < s) (hγ₁ : 0 ≤ γ₁) (hγ' : (d : ℝ) < 2 * γ') :
    (inst2Family (r := r) s γ₁ γ' hs hγ₁ hγ').U ∈ 𝓝 (inst2Family (r := r) s γ₁ γ' hs hγ₁ hγ').θ0 :=
  Metric.closedBall_mem_nhds _ one_pos

/-- **`thm:part2`(b), LAN, on the noisy model of the instance** (`d = 1`, `s = 2`, `γ₁ = 1/2`, Ornstein–Uhlenbeck
type decay, the jet `(θ₀, θ₁)` and the noise variance, any bounded design): the only inputs are the norming
conditions (V3). -/
theorem inst2_noisy_lan (K : ℕ → ℕ) (A : P2Atoms 3 r K) (x : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin 1))
    (Δ : ℕ → Fin 3 → ℝ) (hΔ : ∀ n a, 0 < Δ n a) (σ0sq : ℝ) (hσ : 0 < σ0sq)
    {D : Set (EuclideanSpace ℝ (Fin 1))} (hD : Bornology.IsBounded D) (hxD : ∀ n j, x n j ∈ D)
    (hK : ∀ᶠ n in atTop, 1 ≤ K n) (hΔ0 : ∀ a, Tendsto (fun n => Δ n a) atTop (𝓝 0))
    (hnJ : ∃ Cn : ℝ, ∀ᶠ n in atTop, ∀ j : Fin 2, Δ n (Fin.castSucc j) ^ 2 *
      (inst2Family (r := r) (d := 1) 2 (1 / 2) 1 (by norm_num) (by norm_num) (by norm_num)).Jε K n j ≤ Cn)
    (hnE : ∃ Cn : ℝ, ∀ᶠ n in atTop, Δ n (Fin.last 2) ^ 2 * (K n : ℝ) ≤ Cn) :
    let C := (inst2Family (r := r) (d := 1) 2 (1 / 2) 1 (by norm_num) (by norm_num) (by norm_num)).noisyCov
      K x Δ hΔ σ0sq hσ
    (C.toModel A).LAN (C.toModel A).η0 :=
  (inst2Family (r := r) (d := 1) 2 (1 / 2) 1 (by norm_num) (by norm_num) (by norm_num)).noisy_lan K x Δ hΔ
    σ0sq hσ A (inst2Family_U _ _ _ _ _ _) hD hxD hK hΔ0 hnJ hnE

end Instance

end MLEJets.Bridge
