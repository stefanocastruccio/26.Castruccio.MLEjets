import MLEJets.Bridge.PropNl_53x
import MLEJets.Bridge.TrSigmaD_53y
import MLEJets.NlBetaCross

/-!
# `prop:nlnoise`, faithful paper form

Paper: `supp/part2.tex`, Proposition `prop:nlnoise`: "Let `c(1+|ω|)^{-2β} ≤ f ≤ C(1+|ω|)^{-2β}` with `2β > d`, and let each
jet coordinate have a score symbol with `|s_a| ≤ C(1+|ω|)^{-γ_a}`, `γ_a ∈ [0,d/2]` (known smoothness). For every set of `n`
locations in `D`, `I_{n,εε} = n/(2σ_ε⁴){1+O(N_n^d/n)}` and `|I_{n,aε}| ≤ C∫_{|ω|≤N_n}(1+|ω|)^{-γ_a}` for every jet
coordinate `a`. Consequently, if `I_{n,aa} ≥ c∫_{|ω|≤N_n}(1+|ω|)^{-2γ_a}`, then `I_{n,aε}/(I_{n,aa}I_{n,εε})^{1/2} =
O{(N_n^d/n)^{1/2}} → 0` if `γ_a < d/2`, and `O[{N_n^d/(n log N_n)}^{1/2}]` if `γ_a = d/2`. (With unknown smoothness,
`∫|s_β|dμ^ε_T ≤ CN_n^d log N_n` gives the same conclusion with an extra factor `log N_n`.)"

**The objects** are built from the density `f₀`, the score symbols `s_a` at the truth, `σ² = σ_ε²` and the locations
`y₁,…,yₙ` (not necessarily distinct) only; no parametric family, no assumption away from the truth:

* `NlDens_55e c0 Cf β f₀`: `f₀` measurable, even, `c0(1+|ω|)^{-2β} ≤ f₀ ≤ Cf(1+|ω|)^{-2β}`;
* `nlInfo_55e y f₀ σ² s`: the Fisher information about `(θ, σ_ε²)` at the truth, `I_{ab} = ½tr(Σ⁻¹Σ'ₐΣ⁻¹Σ'_b)`,
  `Σ = Σ[f₀] + σ²I`, `Σ'ₐ = Σ[s_af₀]` for a jet coordinate `a < q`, `Σ'_ε = I` (last coordinate). For a family
  `P : P1ScoreLocal'` it is `rawInfo_53x` (`rawInfo_eq_55e`);
* `muEps_55e y f₀ σ² = μ^ε_T`, `dμ^ε_T = f₀(ω)e(ω)*Σ⁻¹e(ω)dω` (`gramDensEps`);
* `Nn_55e β n = N_n = n^{1/(2β)}`.

**`prop_nlnoise_paper_55e`**: all constants depend on `d, D, β, c0, Cf, σ²` and the envelope constants only; they are chosen
BEFORE `n`, the locations, `f₀` and the symbols (D2). (a), (b) hold for every `n ≥ 1`. (c): the two rates, and the
convergence to zero, uniformly over all sets of `n` locations in `D` (D3). (d), unknown smoothness: for a symbol with
`|s_β + 2log(1+|ω|)| ≤ C_β` (`ass:score`(a) at the truth), the bound `∫|s_β|dμ^ε_T ≤ CN_n^d log N_n` is PROVED, hence
`|I_{n,βε}| ≤ CN_n^d log N_n`, and, if `I_{n,ββ} ≥ cN_n^d`, the correlation is at most `C(N_n^d/n)^{1/2}log N_n → 0` (D1); no
`lem:nlmass`-type hypothesis and no `N_n^d/n → 0` is assumed.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace MLEJets.NlNoiseR55e

open MeasureTheory Filter Topology Matrix Set Metric GaussianLean GaussianLean.Skeleton Module MLEJets.Bridge MLEJets.NlBeta
open MLEJets.NlMass (lem_nlmass_paper nlmassK)
open scoped ENNReal

variable {d : ℕ}

/-- `f₀` is measurable, even, with `c0(1+|ω|)^{-2β} ≤ f₀ ≤ Cf(1+|ω|)^{-2β}`. -/
structure NlDens_55e (c0 Cf β : ℝ) (f₀ : EuclideanSpace ℝ (Fin d) → ℝ) : Prop where
  meas : Measurable f₀
  even : ∀ ω, f₀ (-ω) = f₀ ω
  lo : ∀ ω, c0 * (1 + ‖ω‖) ^ (-(2 * β)) ≤ f₀ ω
  hi : ∀ ω, f₀ ω ≤ Cf * (1 + ‖ω‖) ^ (-(2 * β))

/-- `Σ = Σ[f₀] + σ²I`. -/
def nlSig_55e {n : ℕ} (y : Fin n → EuclideanSpace ℝ (Fin d)) (f₀ : EuclideanSpace ℝ (Fin d) → ℝ) (σ2 : ℝ) :
    Matrix (Fin n) (Fin n) ℝ := specCov volume y f₀ + σ2 • 1

/-- `Σ'ₐ = Σ[s_af₀]` for a jet coordinate, `Σ'_ε = I` (last coordinate). -/
def nlDSig_55e {n q : ℕ} (y : Fin n → EuclideanSpace ℝ (Fin d)) (f₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (s : Fin q → EuclideanSpace ℝ (Fin d) → ℝ) (a : Fin (q + 1)) : Matrix (Fin n) (Fin n) ℝ :=
  if h : a = Fin.last q then 1 else specCov volume y fun ω => s (a.castPred h) ω * f₀ ω

/-- **The Fisher information about `(θ, σ_ε²)` at the truth**, `I_{ab} = ½tr(Σ⁻¹Σ'ₐΣ⁻¹Σ'_b)`. -/
def nlInfo_55e {n q : ℕ} (y : Fin n → EuclideanSpace ℝ (Fin d)) (f₀ : EuclideanSpace ℝ (Fin d) → ℝ) (σ2 : ℝ)
    (s : Fin q → EuclideanSpace ℝ (Fin d) → ℝ) : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ :=
  Matrix.of fun a b => ((nlSig_55e y f₀ σ2)⁻¹ * nlDSig_55e y f₀ s a * (nlSig_55e y f₀ σ2)⁻¹ * nlDSig_55e y f₀ s b).trace / 2

/-- **The spectral measure with noise**, `dμ^ε_T = f₀ e*Σ⁻¹e dω`. -/
def muEps_55e {n : ℕ} (y : Fin n → EuclideanSpace ℝ (Fin d)) (f₀ : EuclideanSpace ℝ (Fin d) → ℝ) (σ2 : ℝ) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  volume.withDensity fun ω => ENNReal.ofReal (gramDensEps volume y f₀ σ2 ω)

/-- `N_n = n^{1/(2β)}`. -/
def Nn_55e (β : ℝ) (n : ℕ) : ℝ := (n : ℝ) ^ (2 * β)⁻¹

/-- `∫_{|ω|≤N_n}(1+|ω|)^{-γ}dω`. -/
def envInt_55e (d : ℕ) (β γ : ℝ) (n : ℕ) : ℝ :=
  ∫ ω in closedBall (0 : EuclideanSpace ℝ (Fin d)) (Nn_55e β n), (1 + ‖ω‖) ^ (-γ)

/-- For a family, the information of the raw score symbols at the truth is `rawInfo_53x`. -/
theorem rawInfo_eq_55e {q r : ℕ} (P : P1ScoreLocal' q (P2Vec r) d) (K : ℕ → ℕ)
    (x : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (σ2 : ℝ) (n : ℕ) :
    P.rawInfo_53x K x σ2 n = nlInfo_55e (x n) (fun ω => Real.exp (P.ℓ P.θ0 P.η0 ω)) σ2
      fun a ω => P.Dℓ P.θ0 P.η0 ω (Pi.single a 1) := by
  have hD : ∀ a, P.rawDS_53x K x n a = nlDSig_55e (x n) (fun ω => Real.exp (P.ℓ P.θ0 P.η0 ω))
      (fun a ω => P.Dℓ P.θ0 P.η0 ω (Pi.single a 1)) a := by
    intro a
    unfold P1ScoreLocal'.rawDS_53x P1ScoreLocal'.rawDF_53x nlDSig_55e
    by_cases h : a = Fin.last q
    · simp only [h, dite_true, ite_true, one_smul]
      have : specCov volume (x n) (0 : EuclideanSpace ℝ (Fin d) → ℝ) = 0 := by ext j k; simp [specCov]
      rw [this, zero_add]
    · simp only [h, dite_false, ite_false, zero_smul, add_zero]
  unfold P1ScoreLocal'.rawInfo_53x nlInfo_55e
  simp only [hD]
  rfl

namespace NlDens_55e

variable {c0 Cf β : ℝ} {f₀ : EuclideanSpace ℝ (Fin d) → ℝ}

lemma pos (H : NlDens_55e c0 Cf β f₀) (hc0 : 0 < c0) (ω : EuclideanSpace ℝ (Fin d)) : 0 < f₀ ω :=
  lt_of_lt_of_le (by positivity) (H.lo ω)

lemma Cf_pos (H : NlDens_55e c0 Cf β f₀) (hc0 : 0 < c0) : 0 < Cf := by
  have := (H.pos hc0 0).trans_le (H.hi 0); simpa using this

lemma integrable (H : NlDens_55e c0 Cf β f₀) (hc0 : 0 < c0) (hβ : (d : ℝ) < 2 * β) : Integrable f₀ :=
  MLEJets.TrSigmaR53y.integrable_of_powBound_53y hβ H.meas (fun ω => (H.pos hc0 ω).le) H.hi

lemma ratio (H : NlDens_55e c0 Cf β f₀) (hc0 : 0 < c0) (hβ : (d : ℝ) < 2 * β) (ω ζ : EuclideanSpace ℝ (Fin d)) :
    f₀ ω ≤ Cf / c0 * (1 + ‖ζ‖) ^ (2 * β) * f₀ (ω - ζ) := by
  have hs : 0 ≤ 2 * β := (Nat.cast_nonneg d).trans hβ.le
  have hp := GaussianLean.peetre_rpow ω (ω - ζ) hs
  rw [sub_sub_cancel] at hp
  have hC := H.Cf_pos hc0
  calc f₀ ω ≤ Cf * (1 + ‖ω‖) ^ (-(2 * β)) := H.hi ω
    _ ≤ Cf * ((1 + ‖ζ‖) ^ (2 * β) * (1 + ‖ω - ζ‖) ^ (-(2 * β))) := mul_le_mul_of_nonneg_left hp hC.le
    _ = Cf / c0 * (1 + ‖ζ‖) ^ (2 * β) * (c0 * (1 + ‖ω - ζ‖) ^ (-(2 * β))) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (H.lo _) (by positivity)

end NlDens_55e

section Finite

variable {n q : ℕ} (y : Fin n → EuclideanSpace ℝ (Fin d)) {f₀ : EuclideanSpace ℝ (Fin d) → ℝ} {σ2 : ℝ}
  (s : Fin q → EuclideanSpace ℝ (Fin d) → ℝ)

lemma info_ee_55e : nlInfo_55e y f₀ σ2 s (Fin.last q) (Fin.last q) =
    ((nlSig_55e y f₀ σ2)⁻¹ * (nlSig_55e y f₀ σ2)⁻¹).trace / 2 := by
  simp [nlInfo_55e, nlDSig_55e]

/-- `|I_{n,aε}| ≤ (2σ²)⁻¹∫|s_a|dμ^ε_T` (every design, every `n`). -/
theorem cross_le_55e (hfm : Measurable f₀) (hf : ∀ ω, 0 < f₀ ω) (hfi : Integrable f₀) (hσ : 0 < σ2) (a : Fin q)
    (hsm : Measurable (s a)) (hg : Integrable fun ω => s a ω * f₀ ω) :
    |nlInfo_55e y f₀ σ2 s (Fin.castSucc a) (Fin.last q)| ≤
      (2 * σ2)⁻¹ * (∫⁻ ω, ENNReal.ofReal |s a ω| ∂(muEps_55e y f₀ σ2)).toReal := by
  set g := fun ω => s a ω * f₀ ω
  have hF := specCov_posSemidef (μ := volume) y (fun ω => (hf ω).le) hfi
  have hp := specCov_posSemidef (μ := volume) y (f := fun ω => max (g ω) 0) (fun ω => le_max_right _ _) hg.pos_part
  have hm := specCov_posSemidef (μ := volume) y (f := fun ω => max (-g ω) 0) (fun ω => le_max_right _ _) hg.neg.pos_part
  have hcos : ∀ (h : EuclideanSpace ℝ (Fin d) → ℝ), Integrable h → ∀ j k : Fin n,
      Integrable (fun ω => Real.cos (inner ℝ ω (y j - y k)) * h ω) := fun h hh j k =>
    hh.bdd_mul (c := 1) (continuous_cos_inner _).aestronglyMeasurable
      (Eventually.of_forall fun ω => by simpa using Real.abs_cos_le_one _)
  have hsplit : specCov volume y g =
      specCov volume y (fun ω => max (g ω) 0) - specCov volume y (fun ω => max (-g ω) 0) := by
    ext j k
    simp only [specCov, Matrix.sub_apply, Matrix.of_apply]
    rw [← integral_sub (hcos (fun ω => max (g ω) 0) hg.pos_part j k)
      (hcos (fun ω => max (-g ω) 0) hg.neg.pos_part j k)]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only
    rcases le_total 0 (g ω) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  have hS : (nlSig_55e y f₀ σ2).PosDef := posDef_add_noise hF hσ
  have h := abs_trace_inv_mul_inv_sub_le hσ hS (by unfold nlSig_55e; rwa [add_sub_cancel_right]) hp hm
  have htr := trace_inv_mul_specCov_posneg_eq (μ := volume) y hf hfi hfm hσ hg hsm (fun ω => rfl)
  have e : nlInfo_55e y f₀ σ2 s (Fin.castSucc a) (Fin.last q) =
      ((nlSig_55e y f₀ σ2)⁻¹ * specCov volume y g * (nlSig_55e y f₀ σ2)⁻¹).trace / 2 := by
    simp [nlInfo_55e, nlDSig_55e, g, Fin.castSucc_ne_last]
  rw [e, hsplit, abs_div, abs_two]
  unfold muEps_55e
  rw [← htr]
  unfold nlSig_55e at h ⊢
  rw [mul_inv]
  calc _ ≤ σ2⁻¹ * _ / 2 := div_le_div_of_nonneg_right h (by norm_num)
    _ = _ := by ring

end Finite

/-! ### The sequence `N_n^d/n` -/

section Rates

variable {β : ℝ}

lemma Nn_ge_one_55e (hβ : (d : ℝ) < 2 * β) {n : ℕ} (hn : 1 ≤ n) : 1 ≤ Nn_55e β n := by
  have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  exact Real.one_le_rpow (by exact_mod_cast hn) (inv_nonneg.2 (by linarith))

/-- `N_n^d/n → 0`, from `2β > d`. -/
theorem rate_tendsto_55e (hβ : (d : ℝ) < 2 * β) :
    Tendsto (fun n : ℕ => Nn_55e β n ^ d / (n : ℝ)) atTop (𝓝 0) := by
  have hs0 : 0 < 2 * β := lt_of_le_of_lt (Nat.cast_nonneg d) hβ
  have hy : 0 < 1 - (2 * β)⁻¹ * d := by
    have : (2 * β)⁻¹ * d < 1 := by rw [inv_mul_lt_iff₀ hs0, mul_one]; exact hβ
    linarith
  refine ((tendsto_rpow_neg_atTop hy).comp tendsto_natCast_atTop_atTop).congr'
    ((eventually_ge_atTop 1).mono fun n hn => ?_)
  have hx : (0 : ℝ) < n := by exact_mod_cast hn
  simp only [Function.comp_apply, Nn_55e]
  rw [← Real.rpow_mul_natCast hx.le, neg_sub, Real.rpow_sub hx, Real.rpow_one]

/-- `(N_n^d/n)^{1/2}log N_n → 0`. -/
theorem rate_log_tendsto_55e (hβ : (d : ℝ) < 2 * β) :
    Tendsto (fun n : ℕ => Real.sqrt (Nn_55e β n ^ d / (n : ℝ)) * Real.log (Nn_55e β n)) atTop (𝓝 0) := by
  have hs0 : 0 < 2 * β := lt_of_le_of_lt (Nat.cast_nonneg d) hβ
  set p := (1 - (2 * β)⁻¹ * d) / 2
  have hp : 0 < p := by
    have : (2 * β)⁻¹ * d < 1 := by rw [inv_mul_lt_iff₀ hs0, mul_one]; exact hβ
    simp only [p]; linarith
  have h1 : Tendsto (fun x : ℝ => (2 * β)⁻¹ * (Real.log x / x ^ p)) atTop (𝓝 ((2 * β)⁻¹ * 0)) :=
    (isLittleO_log_rpow_atTop hp).tendsto_div_nhds_zero.const_mul _
  rw [mul_zero] at h1
  refine (h1.comp tendsto_natCast_atTop_atTop).congr' ((eventually_ge_atTop 1).mono fun n hn => ?_)
  have hx : (0 : ℝ) < n := by exact_mod_cast hn
  simp only [Function.comp_apply, Nn_55e]
  rw [Real.log_rpow hx, Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hx.le]
  have e : ((n : ℝ) ^ ((2 * β)⁻¹ * (d : ℝ)) / (n : ℝ)) ^ (1 / 2 : ℝ) = ((n : ℝ) ^ p)⁻¹ := by
    nth_rewrite 2 [← Real.rpow_one (n : ℝ)]
    rw [← Real.rpow_sub hx, ← Real.rpow_mul hx.le, ← Real.rpow_neg hx.le]
    congr 1; simp only [p]; ring
  rw [e]; ring

/-- `(∫_{|ω|≤N}w_γ)² ≤ |B_N|∫_{|ω|≤N}w_γ²` (Cauchy–Schwarz), and `∫_{|ω|≤N}w_γ² > 0`. -/
theorem env_cs_55e (hd : 1 ≤ d) {γ : ℝ} (hγ : 0 ≤ γ) (hβ : (d : ℝ) < 2 * β) {n : ℕ} (hn : 1 ≤ n) :
    0 ≤ envInt_55e d β γ n ∧ 0 < envInt_55e d β (2 * γ) n ∧ envInt_55e d β γ n ^ 2 ≤
      Nn_55e β n ^ d * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1) * envInt_55e d β (2 * γ) n := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  set N := Nn_55e β n
  have hN1 : 1 ≤ N := Nn_ge_one_55e hβ hn
  set B := closedBall (0 : EuclideanSpace ℝ (Fin d)) N
  have hcts : ∀ g : ℝ, Continuous fun ω : EuclideanSpace ℝ (Fin d) => (1 + ‖ω‖) ^ (-g) := fun g =>
    (continuous_const.add continuous_norm).rpow_const fun ω => Or.inl (by positivity : (0 : ℝ) < 1 + ‖ω‖).ne'
  have hint : ∀ g : ℝ, IntegrableOn (fun ω : EuclideanSpace ℝ (Fin d) => (1 + ‖ω‖) ^ (-g)) B := fun g =>
    (hcts g).continuousOn.integrableOn_compact (isCompact_closedBall _ N)
  have hBfin : volume B ≠ ∞ := measure_closedBall_lt_top.ne
  set V := volume.real B
  have hV : V = N ^ d * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
    simp only [V, B, measureReal_def]
    rw [Measure.addHaar_closedBall volume 0 (by linarith), ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
      finrank_euclideanSpace_fin]
  have hvB : 0 < volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne
  have hV0 : 0 < V := by rw [hV]; positivity
  have h1 : 0 ≤ envInt_55e d β γ n := setIntegral_nonneg measurableSet_closedBall fun ω _ => by positivity
  have h2 : 0 < envInt_55e d β (2 * γ) n := by
    have hle : ∫ ω in B, (1 + N) ^ (-(2 * γ)) ≤ envInt_55e d β (2 * γ) n := by
      refine setIntegral_mono_on (integrableOn_const hBfin) (hint _) measurableSet_closedBall fun ω hω => ?_
      exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith [mem_closedBall_zero_iff.1 hω]) (by linarith)
    rw [setIntegral_const, smul_eq_mul] at hle
    exact lt_of_lt_of_le (by positivity) hle
  refine ⟨h1, h2, ?_⟩
  set m1 := envInt_55e d β γ n
  set m2 := envInt_55e d β (2 * γ) n
  have h3 : 0 ≤ ∫ ω in B, ((1 + ‖ω‖) ^ (-γ) - m1 / V) ^ 2 := setIntegral_nonneg measurableSet_closedBall fun ω _ => sq_nonneg _
  have h4 : ∫ ω in B, ((1 + ‖ω‖) ^ (-γ) - m1 / V) ^ 2 = m2 - 2 * (m1 / V) * m1 + (m1 / V) ^ 2 * V := by
    have e : ∀ ω : EuclideanSpace ℝ (Fin d), ((1 + ‖ω‖) ^ (-γ) - m1 / V) ^ 2 =
        ((1 + ‖ω‖) ^ (-(2 * γ)) - 2 * (m1 / V) * (1 + ‖ω‖) ^ (-γ)) + (m1 / V) ^ 2 := fun ω => by
      have hp : (0 : ℝ) < 1 + ‖ω‖ := by positivity
      have : (1 + ‖ω‖) ^ (-(2 * γ)) = ((1 + ‖ω‖) ^ (-γ)) ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hp.le]; congr 1; push_cast; ring
      rw [this]; ring
    simp_rw [e]
    have i1 : Integrable (fun ω : EuclideanSpace ℝ (Fin d) => (1 + ‖ω‖) ^ (-(2 * γ))) (volume.restrict B) := hint _
    have i2 : Integrable (fun ω : EuclideanSpace ℝ (Fin d) => 2 * (m1 / V) * (1 + ‖ω‖) ^ (-γ)) (volume.restrict B) :=
      (hint _).const_mul _
    have i3 : Integrable (fun _ : EuclideanSpace ℝ (Fin d) => (m1 / V) ^ 2) (volume.restrict B) := integrableOn_const hBfin
    have e1 := integral_add (i1.sub i2) i3
    have e2 := integral_sub i1 i2
    simp only [Pi.sub_apply] at e1 e2
    rw [e1, e2, integral_const_mul, setIntegral_const, smul_eq_mul]
    simp only [m1, m2, envInt_55e, B, N, V]; ring
  rw [h4] at h3
  have h5 : m1 ^ 2 / V ≤ m2 := by
    have : m2 - 2 * (m1 / V) * m1 + (m1 / V) ^ 2 * V = m2 - m1 ^ 2 / V := by field_simp; ring
    linarith
  rw [div_le_iff₀ hV0] at h5
  rw [← hV]; linarith

end Rates

/-! ### (a), (b) -/

section Main

variable {D : Set (EuclideanSpace ℝ (Fin d))} {β c0 Cf σ2 : ℝ}

/-- **(a)**: `|I_{n,εε}/(n/(2σ⁴)) - 1| ≤ C N_n^d/n` for every `n ≥ 1` and every set of `n` locations in `D`. -/
theorem ee_rate_55e (hd : 1 ≤ d) (hD : Bornology.IsBounded D) (hβ : (d : ℝ) < 2 * β) (hc0 : 0 < c0) (hσ : 0 < σ2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f₀ : EuclideanSpace ℝ (Fin d) → ℝ), NlDens_55e c0 Cf β f₀ → ∀ (n : ℕ), 1 ≤ n →
      ∀ (y : Fin n → EuclideanSpace ℝ (Fin d)), (∀ j, y j ∈ D) → ∀ (q : ℕ) (s : Fin q → EuclideanSpace ℝ (Fin d) → ℝ),
        |nlInfo_55e y f₀ σ2 s (Fin.last q) (Fin.last q) / ((n : ℝ) / (2 * σ2 ^ 2)) - 1| ≤ C * (Nn_55e β n ^ d / n) := by
  rcases le_or_gt Cf 0 with hCf | hCf
  · exact ⟨0, le_rfl, fun f₀ H => absurd (H.Cf_pos hc0) (not_lt.2 hCf)⟩
  have hfr : finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [hfr]; omega)
  obtain ⟨C, hC, hL⟩ := lem_nlmass_paper hD (Cf / c0) (2 * β) (by positivity) (β := β) (Cf := Cf) hσ (by rw [hfr]; exact hβ)
  set C' := C * nlmassK (finrank ℝ (EuclideanSpace ℝ (Fin d)))
    (volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1)) β 0 * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1)
  refine ⟨2 * |C'|, by positivity, fun f₀ H n hn y hy q s => ?_⟩
  have hfi := H.integrable hc0 hβ
  obtain ⟨-, h2, -⟩ := hL f₀ (H.pos hc0) H.even H.meas hfi (H.ratio hc0 hβ) H.hi y hy hn
  rw [hfr] at h2
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨g0, g1⟩ := noise_trace_gap (specCov_posSemidef (μ := volume) y (fun ω => (H.pos hc0 ω).le) hfi) hσ
  rw [info_ee_55e]
  unfold nlSig_55e
  set tr := ((specCov volume y f₀ + σ2 • 1)⁻¹ * (specCov volume y f₀ + σ2 • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹).trace
  set X := Nn_55e β n ^ d
  have hX : 0 ≤ X := pow_nonneg (Real.rpow_nonneg hn0.le _) _
  have h3 : (n : ℝ) / σ2 ^ 2 - tr ≤ 2 / σ2 ^ 2 * (|C'| * X) :=
    g1.trans (mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hX)) (by positivity))
  have e : tr / 2 / ((n : ℝ) / (2 * σ2 ^ 2)) - 1 = -(((n : ℝ) / σ2 ^ 2 - tr) * (σ2 ^ 2 / n)) := by field_simp; ring
  rw [e, abs_neg, abs_of_nonneg (mul_nonneg g0 (by positivity))]
  calc _ ≤ 2 / σ2 ^ 2 * (|C'| * X) * (σ2 ^ 2 / n) := mul_le_mul_of_nonneg_right h3 (by positivity)
    _ = 2 * |C'| * (X / n) := by field_simp

/-- **(b)**: `|I_{n,aε}| ≤ C∫_{|ω|≤N_n}(1+|ω|)^{-γ}` for every `n ≥ 1` and every set of `n` locations in `D`. -/
theorem cross_env_55e (hd : 1 ≤ d) (hD : Bornology.IsBounded D) (hβ : (d : ℝ) < 2 * β) (hc0 : 0 < c0) (hσ : 0 < σ2)
    {γ : ℝ} (hγ : 0 ≤ γ) (Cs : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f₀ : EuclideanSpace ℝ (Fin d) → ℝ), NlDens_55e c0 Cf β f₀ → ∀ (n : ℕ), 1 ≤ n →
      ∀ (y : Fin n → EuclideanSpace ℝ (Fin d)), (∀ j, y j ∈ D) → ∀ (q : ℕ) (s : Fin q → EuclideanSpace ℝ (Fin d) → ℝ)
        (a : Fin q), Measurable (s a) → (∀ ω, |s a ω| ≤ Cs * (1 + ‖ω‖) ^ (-γ)) →
        |nlInfo_55e y f₀ σ2 s (Fin.castSucc a) (Fin.last q)| ≤ C * envInt_55e d β γ n := by
  rcases le_or_gt Cf 0 with hCf | hCf
  · exact ⟨0, le_rfl, fun f₀ H => absurd (H.Cf_pos hc0) (not_lt.2 hCf)⟩
  have hfr : finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [hfr]; omega)
  obtain ⟨C, hC, hL⟩ := lem_nlmass_paper hD (Cf / c0) (2 * β) (by positivity) (β := β) (Cf := Cf) hσ (by rw [hfr]; exact hβ)
  set C' := C * |Cs| * nlmassK (finrank ℝ (EuclideanSpace ℝ (Fin d)))
    (volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1)) β γ
  refine ⟨(2 * σ2)⁻¹ * |C'|, by positivity, fun f₀ H n hn y hy q s a hsm hs => ?_⟩
  have hfi := H.integrable hc0 hβ
  obtain ⟨-, -, h2⟩ := hL f₀ (H.pos hc0) H.even H.meas hfi (H.ratio hc0 hβ) H.hi y hy hn
  have hs' : ∀ ω, |s a ω| ≤ |Cs| * (1 + ‖ω‖) ^ (-γ) := fun ω =>
    (hs ω).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
  have h3 := h2 (s a) hsm hγ (abs_nonneg Cs) hs'
  have hg : Integrable fun ω => s a ω * f₀ ω :=
    hfi.bdd_mul (c := |Cs|) hsm.aestronglyMeasurable (Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs]
      exact (hs' ω).trans (mul_le_of_le_one_right (abs_nonneg _)
        (Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg ω]) (by linarith))))
  have hcts : Continuous fun ω : EuclideanSpace ℝ (Fin d) => (1 + ‖ω‖) ^ (-γ) :=
    (continuous_const.add continuous_norm).rpow_const fun ω => Or.inl (by positivity : (0 : ℝ) < 1 + ‖ω‖).ne'
  have henv : ∫⁻ ω in closedBall (0 : EuclideanSpace ℝ (Fin d)) ((n : ℝ) ^ (2 * β)⁻¹),
      ENNReal.ofReal ((1 + ‖ω‖) ^ (-γ)) = ENNReal.ofReal (envInt_55e d β γ n) :=
    (ofReal_integral_eq_lintegral_ofReal
      (hcts.continuousOn.integrableOn_compact (isCompact_closedBall _ _))
      (Eventually.of_forall fun ω => by positivity)).symm
  have hE0 : 0 ≤ envInt_55e d β γ n := setIntegral_nonneg measurableSet_closedBall fun ω _ => by positivity
  rw [henv] at h3
  have h4 : ∫⁻ ω, ENNReal.ofReal |s a ω| ∂(muEps_55e y f₀ σ2) ≤ ENNReal.ofReal (|C'| * envInt_55e d β γ n) := by
    rw [ENNReal.ofReal_mul (abs_nonneg _)]
    exact h3.trans (by gcongr; exact le_abs_self _)
  refine (cross_le_55e y s H.meas (H.pos hc0) hfi hσ a hsm hg).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (ENNReal.toReal_le_of_le_ofReal (by positivity) h4) (by positivity)

/-- `I_{n,εε} ≥ n/(4σ⁴)` for `n ≥ n₀`, uniformly over the locations. -/
theorem ee_lower_55e (hd : 1 ≤ d) (hD : Bornology.IsBounded D) (hβ : (d : ℝ) < 2 * β) (hc0 : 0 < c0) (hσ : 0 < σ2) :
    ∃ n₀ : ℕ, 2 ≤ n₀ ∧ ∀ (f₀ : EuclideanSpace ℝ (Fin d) → ℝ), NlDens_55e c0 Cf β f₀ → ∀ (n : ℕ), n₀ ≤ n →
      ∀ (y : Fin n → EuclideanSpace ℝ (Fin d)), (∀ j, y j ∈ D) → ∀ (q : ℕ) (s : Fin q → EuclideanSpace ℝ (Fin d) → ℝ),
        (n : ℝ) / (4 * σ2 ^ 2) ≤ nlInfo_55e y f₀ σ2 s (Fin.last q) (Fin.last q) := by
  obtain ⟨C, hC, h⟩ := ee_rate_55e (Cf := Cf) hd hD hβ hc0 hσ
  have hlim := (rate_tendsto_55e (d := d) hβ).const_mul C
  rw [mul_zero] at hlim
  obtain ⟨n₁, hn₁⟩ := eventually_atTop.1 ((tendsto_order.1 hlim).2 (1 / 2) (by norm_num))
  refine ⟨max n₁ 2, le_max_right _ _, fun f₀ H n hn y hy q s => ?_⟩
  have hn2 : 2 ≤ n := (le_max_right _ _).trans hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h1 := (h f₀ H n (by omega) y hy q s).trans (hn₁ n ((le_max_left _ _).trans hn)).le
  have h2 := (abs_le.1 h1).1
  have hν : 0 < (n : ℝ) / (2 * σ2 ^ 2) := by positivity
  have h3 : 1 / 2 ≤ nlInfo_55e y f₀ σ2 s (Fin.last q) (Fin.last q) / ((n : ℝ) / (2 * σ2 ^ 2)) := by linarith
  rw [le_div_iff₀ hν] at h3
  refine le_trans (le_of_eq ?_) h3
  field_simp; ring

/-- **(c), rate `(N_n^d/n)^{1/2}`** (`γ ≥ 0`; the paper's rate for `γ < d/2`). -/
theorem corr_rate_55e (hd : 1 ≤ d) (hD : Bornology.IsBounded D) (hβ : (d : ℝ) < 2 * β) (hc0 : 0 < c0) (hσ : 0 < σ2)
    {γ : ℝ} (hγ : 0 ≤ γ) (Cs : ℝ) {c : ℝ} (hc : 0 < c) :
    ∃ (C : ℝ) (n₀ : ℕ), 0 ≤ C ∧ ∀ (f₀ : EuclideanSpace ℝ (Fin d) → ℝ), NlDens_55e c0 Cf β f₀ → ∀ (n : ℕ), n₀ ≤ n →
      ∀ (y : Fin n → EuclideanSpace ℝ (Fin d)), (∀ j, y j ∈ D) → ∀ (q : ℕ) (s : Fin q → EuclideanSpace ℝ (Fin d) → ℝ)
        (a : Fin q), Measurable (s a) → (∀ ω, |s a ω| ≤ Cs * (1 + ‖ω‖) ^ (-γ)) →
        c * envInt_55e d β (2 * γ) n ≤ nlInfo_55e y f₀ σ2 s (Fin.castSucc a) (Fin.castSucc a) →
        |nlInfo_55e y f₀ σ2 s (Fin.castSucc a) (Fin.last q) / Real.sqrt
          (nlInfo_55e y f₀ σ2 s (Fin.castSucc a) (Fin.castSucc a) * nlInfo_55e y f₀ σ2 s (Fin.last q) (Fin.last q))| ≤
          C * Real.sqrt (Nn_55e β n ^ d / n) := by
  obtain ⟨Cb, hCb, h1⟩ := cross_env_55e (Cf := Cf) hd hD hβ hc0 hσ hγ Cs
  obtain ⟨n₀, hn₀, h2⟩ := ee_lower_55e (Cf := Cf) hd hD hβ hc0 hσ
  set vB := volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1)
  have hvB : 0 ≤ vB := measureReal_nonneg
  refine ⟨Real.sqrt (Cb ^ 2 * vB * (4 * σ2 ^ 2) / c), n₀, Real.sqrt_nonneg _, fun f₀ H n hn y hy q s a hsm hs hI => ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  obtain ⟨m0, m1, m2⟩ := env_cs_55e hd hγ hβ hn1
  have hb : 0 < c * envInt_55e d β (2 * γ) n * ((n : ℝ) / (4 * σ2 ^ 2)) := by positivity
  refine (abs_div_sqrt_le_of_le (h1 f₀ H n hn1 y hy q s a hsm hs) hb
    (mul_le_mul hI (h2 f₀ H n hn y hy q s) (by positivity) ((mul_pos hc m1).le.trans hI))).trans ?_
  rw [← Real.sqrt_mul (by positivity)]
  refine Real.sqrt_le_sqrt ?_
  rw [div_le_iff₀ hb, mul_pow]
  calc Cb ^ 2 * envInt_55e d β γ n ^ 2 ≤ Cb ^ 2 * (Nn_55e β n ^ d * vB * envInt_55e d β (2 * γ) n) :=
        mul_le_mul_of_nonneg_left m2 (sq_nonneg _)
    _ = _ := by field_simp

/-- **(c), rate `{N_n^d/(n log N_n)}^{1/2}`** at `γ = d/2`. -/
theorem corr_rate_half_55e (hd : 1 ≤ d) (hD : Bornology.IsBounded D) (hβ : (d : ℝ) < 2 * β) (hc0 : 0 < c0) (hσ : 0 < σ2)
    (Cs : ℝ) {c : ℝ} (hc : 0 < c) :
    ∃ (C : ℝ) (n₀ : ℕ), 0 ≤ C ∧ ∀ (f₀ : EuclideanSpace ℝ (Fin d) → ℝ), NlDens_55e c0 Cf β f₀ → ∀ (n : ℕ), n₀ ≤ n →
      ∀ (y : Fin n → EuclideanSpace ℝ (Fin d)), (∀ j, y j ∈ D) → ∀ (q : ℕ) (s : Fin q → EuclideanSpace ℝ (Fin d) → ℝ)
        (a : Fin q), Measurable (s a) → (∀ ω, |s a ω| ≤ Cs * (1 + ‖ω‖) ^ (-((d : ℝ) / 2))) →
        c * envInt_55e d β (2 * ((d : ℝ) / 2)) n ≤ nlInfo_55e y f₀ σ2 s (Fin.castSucc a) (Fin.castSucc a) →
        |nlInfo_55e y f₀ σ2 s (Fin.castSucc a) (Fin.last q) / Real.sqrt
          (nlInfo_55e y f₀ σ2 s (Fin.castSucc a) (Fin.castSucc a) * nlInfo_55e y f₀ σ2 s (Fin.last q) (Fin.last q))| ≤
          C * Real.sqrt (Nn_55e β n ^ d / (n * Real.log (Nn_55e β n))) := by
  have hγ : (0 : ℝ) ≤ (d : ℝ) / 2 := by positivity
  obtain ⟨Cb, hCb, h1⟩ := cross_env_55e (Cf := Cf) hd hD hβ hc0 hσ hγ Cs
  obtain ⟨n₀, hn₀, h2⟩ := ee_lower_55e (Cf := Cf) hd hD hβ hc0 hσ
  obtain ⟨C₁, hC₁, hint1⟩ := int_ball_wpow_half_le_53x hd
  obtain ⟨c₂, hc₂, hint2⟩ := log_le_int_ball_wpow_53x hd
  refine ⟨Real.sqrt (Cb ^ 2 * (4 * σ2 ^ 2) / c * (C₁ ^ 2 / c₂)), n₀, Real.sqrt_nonneg _,
    fun f₀ H n hn y hy q s a hsm hs hI => ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hs0 : 0 < 2 * β := lt_of_le_of_lt (Nat.cast_nonneg d) hβ
  have hN1 : 1 < Nn_55e β n := Real.one_lt_rpow (by exact_mod_cast (by omega : 1 < n)) (inv_pos.2 hs0)
  have hl : 0 < Real.log (Nn_55e β n) := Real.log_pos hN1
  obtain ⟨m0, m1, -⟩ := env_cs_55e hd hγ hβ hn1
  have hb : 0 < c * envInt_55e d β (2 * ((d : ℝ) / 2)) n * ((n : ℝ) / (4 * σ2 ^ 2)) := by positivity
  have h3 : c₂ * Real.log (Nn_55e β n) ≤ envInt_55e d β (2 * ((d : ℝ) / 2)) n := by
    have := hint2 _ hN1.le
    unfold envInt_55e
    rw [mul_div_cancel₀ _ (two_ne_zero)]; exact this
  have hrate := P2_nlnoise_rate_eq (N := Nn_55e β n) (n := (n : ℝ)) (d := d) hN1 hn0 hc₂ m0 (hint1 _ hN1.le) h3
  refine (abs_div_sqrt_le_of_le (h1 f₀ H n hn1 y hy q s a hsm hs) hb
    (mul_le_mul hI (h2 f₀ H n hn y hy q s) (by positivity) ((mul_pos hc m1).le.trans hI))).trans ?_
  rw [← Real.sqrt_mul (by positivity)]
  refine Real.sqrt_le_sqrt ?_
  rw [mul_pow]
  calc Cb ^ 2 * envInt_55e d β ((d : ℝ) / 2) n ^ 2 / (c * envInt_55e d β (2 * ((d : ℝ) / 2)) n * ((n : ℝ) / (4 * σ2 ^ 2)))
      = Cb ^ 2 * (4 * σ2 ^ 2) / c * (envInt_55e d β ((d : ℝ) / 2) n ^ 2 / (envInt_55e d β (2 * ((d : ℝ) / 2)) n * n)) := by
        field_simp
    _ ≤ Cb ^ 2 * (4 * σ2 ^ 2) / c * (C₁ ^ 2 / c₂ * (Nn_55e β n ^ (d : ℝ) / (n * Real.log (Nn_55e β n)))) :=
        mul_le_mul_of_nonneg_left hrate (by positivity)
    _ = _ := by rw [Real.rpow_natCast]; ring

/-! ### Unknown smoothness -/

/-- **`∫|s_β|dμ^ε_T ≤ CN_n^d log N_n`** for a symbol with `|s_β + 2log(1+|ω|)| ≤ C_β`, `n ≥ 2`, every set of `n`
locations in `D`; and `s_βf₀` is integrable. -/
theorem beta_moment_55e (hd : 1 ≤ d) (hD : Bornology.IsBounded D) (hβ : (d : ℝ) < 2 * β) (hc0 : 0 < c0) (hσ : 0 < σ2)
    (Cβ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f₀ : EuclideanSpace ℝ (Fin d) → ℝ), NlDens_55e c0 Cf β f₀ → ∀ (n : ℕ), 2 ≤ n →
      ∀ (y : Fin n → EuclideanSpace ℝ (Fin d)), (∀ j, y j ∈ D) → ∀ (sβ : EuclideanSpace ℝ (Fin d) → ℝ), Measurable sβ →
        (∀ ω, |sβ ω + 2 * Real.log (1 + ‖ω‖)| ≤ Cβ) →
        ∫⁻ ω, ENNReal.ofReal |sβ ω| ∂(muEps_55e y f₀ σ2) ≤
          ENNReal.ofReal (C * (Nn_55e β n ^ d * Real.log (Nn_55e β n))) := by
  rcases le_or_gt Cf 0 with hCf | hCf
  · exact ⟨0, le_rfl, fun f₀ H => absurd (H.Cf_pos hc0) (not_lt.2 hCf)⟩
  have hfr : (finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) = d := by rw [finrank_euclideanSpace_fin]
  have hs0 : 0 < 2 * β := lt_of_le_of_lt (Nat.cast_nonneg d) hβ
  obtain ⟨C₀, hC₀, hch⟩ := Christoffel.christDens_le hD (Cf / c0) (2 * β) (by positivity)
  obtain ⟨Cm, hCm⟩ := logEnv_sq_moment (volume : Measure (EuclideanSpace ℝ (Fin d)))
    (by rw [finrank_euclideanSpace_fin]; exact hd) (β₀ := β) (by rw [hfr]; exact hβ) hC₀ (CA := Cf / σ2) (by positivity)
  set l₀ := Real.log 2 / (2 * β)
  have hl₀ : 0 < l₀ := div_pos (Real.log_pos (by norm_num)) hs0
  refine ⟨(max Cβ 2 / l₀ + 2) * max Cm 0, by positivity, fun f₀ H n hn y hy s hsm hs => ?_⟩
  have hfi := H.integrable hc0 hβ
  have hf0 := H.pos hc0
  have hn1 : 1 ≤ n := by omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  set N := Nn_55e β n
  have hN1 : 1 ≤ N := Nn_ge_one_55e hβ hn1
  have hN0 : 0 < N := by linarith
  have hNpow : N ^ (2 * β) = n := by
    simp only [N, Nn_55e]
    rw [← Real.rpow_mul hn0.le, inv_mul_cancel₀ hs0.ne', Real.rpow_one]
  have hlN : l₀ ≤ Real.log N := by
    simp only [N, Nn_55e, l₀]
    rw [Real.log_rpow hn0, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num) (by exact_mod_cast hn)) (inv_nonneg.2 hs0.le)
  have hlN0 : 0 < Real.log N := hl₀.trans_le hlN
  -- the density of `μ^ε_T`
  set k : EuclideanSpace ℝ (Fin d) → ℝ := fun ω => gramDensEps volume y f₀ σ2 ω
  set μT := muEps_55e y f₀ σ2
  have hkC : ∀ ω, ENNReal.ofReal (k ω) ≤ ENNReal.ofReal C₀ := fun ω =>
    (gramDensEps_le_christDens y hfi (fun ω => (hf0 ω).le) H.even hσ ω).trans
      (hch f₀ hf0 H.meas (H.ratio hc0 hβ) _ (fun t ht => by
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 ht; exact hy j) ω)
  set Aₙ := (n : ℝ) * Cf / σ2
  have hkA : ∀ ω, k ω ≤ Aₙ * (1 + ‖ω‖) ^ (-(2 * β)) := fun ω => by
    refine (gramDensEps_le_noise (μ := volume) y (fun ω => (hf0 ω).le) hfi hσ ω).trans ?_
    simp only [Aₙ]
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hσ, mul_assoc]
    exact mul_le_mul_of_nonneg_left (H.hi ω) (by positivity)
  have hlo : ∀ S, MeasurableSet S → μT S ≤ ENNReal.ofReal C₀ * volume S := fun S hS => by
    simp only [μT, muEps_55e]
    rw [withDensity_apply _ hS]
    calc ∫⁻ ω in S, ENNReal.ofReal (k ω) ≤ ∫⁻ ω in S, ENNReal.ofReal C₀ := lintegral_mono fun ω => hkC ω
      _ = _ := setLIntegral_const _ _
  have hhi : ∀ S, MeasurableSet S → μT S ≤ ∫⁻ ω in S, ENNReal.ofReal (Aₙ * (1 + ‖ω‖) ^ (-(2 * β))) := fun S hS => by
    simp only [μT, muEps_55e]
    rw [withDensity_apply _ hS]
    exact lintegral_mono fun ω => ENNReal.ofReal_le_ofReal (hkA ω)
  have hAN : Aₙ ≤ Cf / σ2 * N ^ (2 * β) := by rw [hNpow]; exact le_of_eq (by simp only [Aₙ]; ring)
  have hmom := hCm μT N Aₙ hN1 hAN hlo hhi
  rw [hfr, Real.rpow_natCast] at hmom
  -- `|s_β| ≤ (max(C_β,2) + 2log N) m_β²`
  set B := max Cβ 2 + 2 * Real.log N
  have hB : 0 ≤ B := by have : (0 : ℝ) ≤ max Cβ 2 := le_max_of_le_right (by norm_num); positivity
  have hpt : ∀ ω, ENNReal.ofReal |s ω| ≤ ENNReal.ofReal B * ENNReal.ofReal (lamE N⁻¹ ω ^ 2) := fun ω => by
    rw [← ENNReal.ofReal_mul hB]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 := one_le_lamE N⁻¹ ω
    have h2 := centredScore_env hN0 hs ω
    have h3 : |s ω| ≤ |s ω + 2 * Real.log N| + 2 * Real.log N := by
      have := abs_sub_abs_le_abs_sub (s ω) (-(2 * Real.log N))
      rw [sub_neg_eq_add, abs_neg, abs_of_pos (by positivity : 0 < 2 * Real.log N)] at this
      linarith
    have h4 : lamE N⁻¹ ω ≤ lamE N⁻¹ ω ^ 2 := by nlinarith
    have h5 : (0 : ℝ) ≤ max Cβ 2 := le_max_of_le_right (by norm_num)
    have h6 : max Cβ 2 * lamE N⁻¹ ω ≤ max Cβ 2 * lamE N⁻¹ ω ^ 2 := mul_le_mul_of_nonneg_left h4 h5
    have h7 : 2 * Real.log N * 1 ≤ 2 * Real.log N * lamE N⁻¹ ω ^ 2 :=
      mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    simp only [B]; nlinarith
  calc ∫⁻ ω, ENNReal.ofReal |s ω| ∂μT
      ≤ ∫⁻ ω, ENNReal.ofReal B * ENNReal.ofReal (lamE N⁻¹ ω ^ 2) ∂μT := lintegral_mono hpt
    _ = ENNReal.ofReal B * ∫⁻ ω, ENNReal.ofReal (lamE N⁻¹ ω ^ 2) ∂μT :=
        lintegral_const_mul _ (ENNReal.measurable_ofReal.comp (continuous_lamE_sq (inv_pos.2 hN0)).measurable)
    _ ≤ ENNReal.ofReal B * ENNReal.ofReal (max Cm 0 * N ^ d) := by
        gcongr
        exact hmom.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
    _ = ENNReal.ofReal (B * (max Cm 0 * N ^ d)) := (ENNReal.ofReal_mul hB).symm
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        have h5 : (0 : ℝ) ≤ max Cβ 2 := le_max_of_le_right (by norm_num)
        have h8 : B ≤ (max Cβ 2 / l₀ + 2) * Real.log N := by
          have : max Cβ 2 ≤ max Cβ 2 / l₀ * Real.log N := by
            rw [div_mul_eq_mul_div, le_div_iff₀ hl₀]; exact mul_le_mul_of_nonneg_left hlN h5
          simp only [B]; linarith
        calc B * (max Cm 0 * N ^ d) ≤ (max Cβ 2 / l₀ + 2) * Real.log N * (max Cm 0 * N ^ d) :=
              mul_le_mul_of_nonneg_right h8 (mul_nonneg (le_max_right _ _) (by positivity))
          _ = _ := by ring

/-- `s_βf₀` is integrable. -/
lemma beta_integrable_55e (hβ : (d : ℝ) < 2 * β) (hc0 : 0 < c0) {f₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (H : NlDens_55e c0 Cf β f₀) {Cβ : ℝ} {s : EuclideanSpace ℝ (Fin d) → ℝ} (hsm : Measurable s)
    (hs : ∀ ω, |s ω + 2 * Real.log (1 + ‖ω‖)| ≤ Cβ) : Integrable fun ω => s ω * f₀ ω := by
  set ε := (2 * β - d) / 2
  have hε : 0 < ε := by simp only [ε]; linarith
  have hCβ : 0 ≤ Cβ := (abs_nonneg _).trans (hs 0)
  have hCf := H.Cf_pos hc0
  have hI : Integrable fun ω : EuclideanSpace ℝ (Fin d) => (Cβ + 2 / ε) * Cf * (1 + ‖ω‖) ^ (-(2 * β - ε)) :=
    (integrable_one_add_norm (by rw [finrank_euclideanSpace_fin]; simp only [ε]; linarith)).const_mul _
  refine hI.mono' (hsm.mul H.meas).aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
  have hp : (1 : ℝ) ≤ 1 + ‖ω‖ := by linarith [norm_nonneg ω]
  have hp0 : (0 : ℝ) < 1 + ‖ω‖ := by linarith
  have hl0 := Real.log_nonneg hp
  have hl : Real.log (1 + ‖ω‖) ≤ (1 + ‖ω‖) ^ ε / ε := Real.log_le_rpow_div hp0.le hε
  have hX : 1 ≤ (1 + ‖ω‖) ^ ε := Real.one_le_rpow hp hε.le
  have h1 : |s ω| ≤ (Cβ + 2 / ε) * (1 + ‖ω‖) ^ ε := by
    have h2 : |s ω| ≤ Cβ + 2 * Real.log (1 + ‖ω‖) := by
      have := abs_sub_abs_le_abs_sub (s ω) (-(2 * Real.log (1 + ‖ω‖)))
      rw [sub_neg_eq_add, abs_neg, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.log (1 + ‖ω‖))] at this
      linarith [hs ω]
    calc |s ω| ≤ Cβ * (1 + ‖ω‖) ^ ε + 2 * ((1 + ‖ω‖) ^ ε / ε) := by nlinarith
      _ = _ := by ring
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (H.pos hc0 ω)]
  calc |s ω| * f₀ ω ≤ (Cβ + 2 / ε) * (1 + ‖ω‖) ^ ε * (Cf * (1 + ‖ω‖) ^ (-(2 * β))) :=
        mul_le_mul h1 (H.hi ω) (H.pos hc0 ω).le (by positivity)
    _ = _ := by rw [show -(2 * β - ε) = ε + -(2 * β) by ring, Real.rpow_add hp0]; ring

/-- **(d), unknown smoothness**: `∫|s_β|dμ^ε_T ≤ CN_n^d log N_n`, `|I_{n,βε}| ≤ CN_n^d log N_n`, and the correlation rate
`(N_n^d/n)^{1/2}log N_n` if `I_{n,ββ} ≥ cN_n^d`. -/
theorem beta_55e (hd : 1 ≤ d) (hD : Bornology.IsBounded D) (hβ : (d : ℝ) < 2 * β) (hc0 : 0 < c0) (hσ : 0 < σ2)
    (Cβ : ℝ) {c : ℝ} (hc : 0 < c) :
    ∃ (C : ℝ) (n₀ : ℕ), 0 ≤ C ∧ ∀ (f₀ : EuclideanSpace ℝ (Fin d) → ℝ), NlDens_55e c0 Cf β f₀ → ∀ (n : ℕ), 2 ≤ n →
      ∀ (y : Fin n → EuclideanSpace ℝ (Fin d)), (∀ j, y j ∈ D) → ∀ (q : ℕ) (s : Fin q → EuclideanSpace ℝ (Fin d) → ℝ)
        (b : Fin q), Measurable (s b) → (∀ ω, |s b ω + 2 * Real.log (1 + ‖ω‖)| ≤ Cβ) →
        ∫⁻ ω, ENNReal.ofReal |s b ω| ∂(muEps_55e y f₀ σ2) ≤
          ENNReal.ofReal (C * (Nn_55e β n ^ d * Real.log (Nn_55e β n))) ∧
        |nlInfo_55e y f₀ σ2 s (Fin.castSucc b) (Fin.last q)| ≤ C * (Nn_55e β n ^ d * Real.log (Nn_55e β n)) ∧
        (n₀ ≤ n → c * Nn_55e β n ^ d ≤ nlInfo_55e y f₀ σ2 s (Fin.castSucc b) (Fin.castSucc b) →
          |nlInfo_55e y f₀ σ2 s (Fin.castSucc b) (Fin.last q) / Real.sqrt
            (nlInfo_55e y f₀ σ2 s (Fin.castSucc b) (Fin.castSucc b) * nlInfo_55e y f₀ σ2 s (Fin.last q) (Fin.last q))| ≤
            C * (Real.sqrt (Nn_55e β n ^ d / n) * Real.log (Nn_55e β n))) := by
  obtain ⟨C₁, hC₁, h1⟩ := beta_moment_55e (Cf := Cf) hd hD hβ hc0 hσ Cβ
  obtain ⟨n₀, hn₀, h2⟩ := ee_lower_55e (Cf := Cf) hd hD hβ hc0 hσ
  set C₂ := (2 * σ2)⁻¹ * C₁
  have hC₂ : 0 ≤ C₂ := by positivity
  set C₃ := Real.sqrt (C₂ ^ 2 * (4 * σ2 ^ 2) / c)
  refine ⟨max C₁ (max C₂ C₃), n₀, hC₁.trans (le_max_left _ _), fun f₀ H n hn y hy q s b hsm hs => ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hN1 : 1 ≤ Nn_55e β n := Nn_ge_one_55e hβ hn1
  have hl : 0 ≤ Real.log (Nn_55e β n) := Real.log_nonneg hN1
  have hN0 : 0 < Nn_55e β n := by linarith
  have hX : 0 ≤ Nn_55e β n ^ d * Real.log (Nn_55e β n) := by positivity
  have hm := h1 f₀ H n hn y hy (s b) hsm hs
  have hcr : |nlInfo_55e y f₀ σ2 s (Fin.castSucc b) (Fin.last q)| ≤ C₂ * (Nn_55e β n ^ d * Real.log (Nn_55e β n)) := by
    refine (cross_le_55e y s H.meas (H.pos hc0) (H.integrable hc0 hβ) hσ b hsm (beta_integrable_55e hβ hc0 H hsm hs)).trans ?_
    simp only [C₂]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (ENNReal.toReal_le_of_le_ofReal (by positivity) hm) (by positivity)
  refine ⟨hm.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) hX)),
    hcr.trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hX), fun hnn hI => ?_⟩
  have hb : 0 < c * Nn_55e β n ^ d * ((n : ℝ) / (4 * σ2 ^ 2)) := by positivity
  refine (abs_div_sqrt_le_of_le hcr hb (mul_le_mul hI (h2 f₀ H n hnn y hy q s) (by positivity)
    ((by positivity : (0 : ℝ) ≤ c * Nn_55e β n ^ d).trans hI))).trans ?_
  have e : (C₂ * (Nn_55e β n ^ d * Real.log (Nn_55e β n))) ^ 2 / (c * Nn_55e β n ^ d * ((n : ℝ) / (4 * σ2 ^ 2))) =
      C₂ ^ 2 * (4 * σ2 ^ 2) / c * (Nn_55e β n ^ d / n * Real.log (Nn_55e β n) ^ 2) := by field_simp
  rw [e, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq hl]
  exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (by positivity)

/-- **`prop:nlnoise`, paper form**; see the module docstring. -/
theorem prop_nlnoise_paper_55e (hd : 1 ≤ d) (hD : Bornology.IsBounded D) (hβ : (d : ℝ) < 2 * β) (hc0 : 0 < c0)
    (hσ : 0 < σ2) :
    -- the rates tend to zero
    Tendsto (fun n : ℕ => Nn_55e β n ^ d / (n : ℝ)) atTop (𝓝 0) ∧
    -- (a) `I_{n,εε} = n/(2σ⁴){1+O(N_n^d/n)}`, every set of `n` locations in `D`
    (∃ C : ℝ, 0 ≤ C ∧ ∀ (f₀ : EuclideanSpace ℝ (Fin d) → ℝ), NlDens_55e c0 Cf β f₀ → ∀ (n : ℕ), 1 ≤ n →
      ∀ (y : Fin n → EuclideanSpace ℝ (Fin d)), (∀ j, y j ∈ D) → ∀ (q : ℕ) (s : Fin q → EuclideanSpace ℝ (Fin d) → ℝ),
        |nlInfo_55e y f₀ σ2 s (Fin.last q) (Fin.last q) / ((n : ℝ) / (2 * σ2 ^ 2)) - 1| ≤ C * (Nn_55e β n ^ d / n)) ∧
    -- (b) `|I_{n,aε}| ≤ C∫_{|ω|≤N_n}(1+|ω|)^{-γ_a}`
    (∀ γ Cs : ℝ, 0 ≤ γ → ∃ C : ℝ, 0 ≤ C ∧ ∀ (f₀ : EuclideanSpace ℝ (Fin d) → ℝ), NlDens_55e c0 Cf β f₀ → ∀ (n : ℕ), 1 ≤ n →
      ∀ (y : Fin n → EuclideanSpace ℝ (Fin d)), (∀ j, y j ∈ D) → ∀ (q : ℕ) (s : Fin q → EuclideanSpace ℝ (Fin d) → ℝ)
        (a : Fin q), Measurable (s a) → (∀ ω, |s a ω| ≤ Cs * (1 + ‖ω‖) ^ (-γ)) →
        |nlInfo_55e y f₀ σ2 s (Fin.castSucc a) (Fin.last q)| ≤ C * envInt_55e d β γ n) ∧
    -- (c) `γ_a < d/2`: the correlation is `O{(N_n^d/n)^{1/2}}`
    (∀ γ Cs c : ℝ, 0 ≤ γ → γ < (d : ℝ) / 2 → 0 < c → ∃ (C : ℝ) (n₀ : ℕ), 0 ≤ C ∧
      ∀ (f₀ : EuclideanSpace ℝ (Fin d) → ℝ), NlDens_55e c0 Cf β f₀ → ∀ (n : ℕ), n₀ ≤ n →
      ∀ (y : Fin n → EuclideanSpace ℝ (Fin d)), (∀ j, y j ∈ D) → ∀ (q : ℕ) (s : Fin q → EuclideanSpace ℝ (Fin d) → ℝ)
        (a : Fin q), Measurable (s a) → (∀ ω, |s a ω| ≤ Cs * (1 + ‖ω‖) ^ (-γ)) →
        c * envInt_55e d β (2 * γ) n ≤ nlInfo_55e y f₀ σ2 s (Fin.castSucc a) (Fin.castSucc a) →
        |nlInfo_55e y f₀ σ2 s (Fin.castSucc a) (Fin.last q) / Real.sqrt
          (nlInfo_55e y f₀ σ2 s (Fin.castSucc a) (Fin.castSucc a) * nlInfo_55e y f₀ σ2 s (Fin.last q) (Fin.last q))| ≤
          C * Real.sqrt (Nn_55e β n ^ d / n)) ∧
    -- (c) `γ_a = d/2`: the correlation is `O[{N_n^d/(n log N_n)}^{1/2}]`
    (∀ Cs c : ℝ, 0 < c → ∃ (C : ℝ) (n₀ : ℕ), 0 ≤ C ∧
      ∀ (f₀ : EuclideanSpace ℝ (Fin d) → ℝ), NlDens_55e c0 Cf β f₀ → ∀ (n : ℕ), n₀ ≤ n →
      ∀ (y : Fin n → EuclideanSpace ℝ (Fin d)), (∀ j, y j ∈ D) → ∀ (q : ℕ) (s : Fin q → EuclideanSpace ℝ (Fin d) → ℝ)
        (a : Fin q), Measurable (s a) → (∀ ω, |s a ω| ≤ Cs * (1 + ‖ω‖) ^ (-((d : ℝ) / 2))) →
        c * envInt_55e d β (2 * ((d : ℝ) / 2)) n ≤ nlInfo_55e y f₀ σ2 s (Fin.castSucc a) (Fin.castSucc a) →
        |nlInfo_55e y f₀ σ2 s (Fin.castSucc a) (Fin.last q) / Real.sqrt
          (nlInfo_55e y f₀ σ2 s (Fin.castSucc a) (Fin.castSucc a) * nlInfo_55e y f₀ σ2 s (Fin.last q) (Fin.last q))| ≤
          C * Real.sqrt (Nn_55e β n ^ d / (n * Real.log (Nn_55e β n)))) ∧
    -- (c) `→ 0`, uniformly over the sets of `n` locations in `D` (`γ_a ≤ d/2`)
    (∀ γ Cs c : ℝ, 0 ≤ γ → γ ≤ (d : ℝ) / 2 → 0 < c → ∀ ε > (0 : ℝ), ∃ n₀ : ℕ,
      ∀ (f₀ : EuclideanSpace ℝ (Fin d) → ℝ), NlDens_55e c0 Cf β f₀ → ∀ (n : ℕ), n₀ ≤ n →
      ∀ (y : Fin n → EuclideanSpace ℝ (Fin d)), (∀ j, y j ∈ D) → ∀ (q : ℕ) (s : Fin q → EuclideanSpace ℝ (Fin d) → ℝ)
        (a : Fin q), Measurable (s a) → (∀ ω, |s a ω| ≤ Cs * (1 + ‖ω‖) ^ (-γ)) →
        c * envInt_55e d β (2 * γ) n ≤ nlInfo_55e y f₀ σ2 s (Fin.castSucc a) (Fin.castSucc a) →
        |nlInfo_55e y f₀ σ2 s (Fin.castSucc a) (Fin.last q) / Real.sqrt
          (nlInfo_55e y f₀ σ2 s (Fin.castSucc a) (Fin.castSucc a) * nlInfo_55e y f₀ σ2 s (Fin.last q) (Fin.last q))| ≤ ε) ∧
    -- (d) unknown smoothness, `|s_β + 2log(1+|ω|)| ≤ C_β`: an extra factor `log N_n`, and `→ 0`
    (∀ Cβ c : ℝ, 0 < c → ∃ (C : ℝ) (n₀ : ℕ), 0 ≤ C ∧
      ∀ (f₀ : EuclideanSpace ℝ (Fin d) → ℝ), NlDens_55e c0 Cf β f₀ → ∀ (n : ℕ), 2 ≤ n →
      ∀ (y : Fin n → EuclideanSpace ℝ (Fin d)), (∀ j, y j ∈ D) → ∀ (q : ℕ) (s : Fin q → EuclideanSpace ℝ (Fin d) → ℝ)
        (b : Fin q), Measurable (s b) → (∀ ω, |s b ω + 2 * Real.log (1 + ‖ω‖)| ≤ Cβ) →
        ∫⁻ ω, ENNReal.ofReal |s b ω| ∂(muEps_55e y f₀ σ2) ≤
          ENNReal.ofReal (C * (Nn_55e β n ^ d * Real.log (Nn_55e β n))) ∧
        |nlInfo_55e y f₀ σ2 s (Fin.castSucc b) (Fin.last q)| ≤ C * (Nn_55e β n ^ d * Real.log (Nn_55e β n)) ∧
        (n₀ ≤ n → c * Nn_55e β n ^ d ≤ nlInfo_55e y f₀ σ2 s (Fin.castSucc b) (Fin.castSucc b) →
          |nlInfo_55e y f₀ σ2 s (Fin.castSucc b) (Fin.last q) / Real.sqrt
            (nlInfo_55e y f₀ σ2 s (Fin.castSucc b) (Fin.castSucc b) * nlInfo_55e y f₀ σ2 s (Fin.last q) (Fin.last q))| ≤
            C * (Real.sqrt (Nn_55e β n ^ d / n) * Real.log (Nn_55e β n)))) ∧
    Tendsto (fun n : ℕ => Real.sqrt (Nn_55e β n ^ d / (n : ℝ)) * Real.log (Nn_55e β n)) atTop (𝓝 0) := by
  refine ⟨rate_tendsto_55e hβ, ee_rate_55e hd hD hβ hc0 hσ, fun γ Cs hγ => cross_env_55e hd hD hβ hc0 hσ hγ Cs,
    fun γ Cs c hγ _ hc => corr_rate_55e hd hD hβ hc0 hσ hγ Cs hc, fun Cs c hc => corr_rate_half_55e hd hD hβ hc0 hσ Cs hc,
    fun γ Cs c hγ _ hc ε hε => ?_, fun Cβ c hc => beta_55e hd hD hβ hc0 hσ Cβ hc, rate_log_tendsto_55e hβ⟩
  obtain ⟨C, n₀, hC, h⟩ := corr_rate_55e (Cf := Cf) hd hD hβ hc0 hσ hγ Cs hc
  have hlim := ((Real.continuous_sqrt.tendsto _).comp (rate_tendsto_55e (d := d) hβ)).const_mul C
  rw [Real.sqrt_zero, mul_zero] at hlim
  obtain ⟨n₁, hn₁⟩ := eventually_atTop.1 ((tendsto_order.1 hlim).2 ε hε)
  exact ⟨max n₀ n₁, fun f₀ H n hn y hy q s a hsm hs hI =>
    (h f₀ H n ((le_max_left _ _).trans hn) y hy q s a hsm hs hI).trans (hn₁ n ((le_max_right _ _).trans hn)).le⟩

end Main

end MLEJets.NlNoiseR55e
