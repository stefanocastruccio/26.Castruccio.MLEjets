import MLEJets.Bridge.P1ScoreLocal
import MLEJets.DeriveResPoint

/-!
# Part 1: `ass:score`(a) on `U × H'` without the local-domination field

`P1ScoreLocal'` is `P1ScoreLocal` without `locDom`: the local domination on `U × H'` follows from the first-derivative
bounds `b1`, `bη` and the upper bound `hi` of `ass:ellip` at the truth by the mean value inequality along the
segments `(ϑ₀,η₀) → (t,η₀) → (t,η)` (inside `U × H'` by convexity), since the envelopes `w_γ ≤ 1`:
`|ℓ(t,η,ω) − ℓ(ϑ₀,η₀,ω)| ≤ qC_ℓ|t − ϑ₀| + C_ℓ|η − η₀|` (`P1ScoreLocal'.locDom`, `P1ScoreLocal'.toLocal`).

* `P1ScoreFamily.toLocal'`: any `P1ScoreFamily` restricted to open convex `U₁ ⊆ U`, `H₁ ⊆ H'` around the truth;
  `instLocal`: the power-law instance on the open unit balls, non-degenerate (`instLocal_nondeg`: the jet coefficient
  `θ₁` and the nuisance `η` change the spectral density at points of `U × H'`).
* `genlan_paper_F`: `thm:genlan` for `P : P1ScoreLocal'` (the paper's assumptions only), for any `Θ` (the
  conclusion does not depend on `Θ`; `genlan_paper_P1Local` fixed `Θ = B̄(ϑ₀,r/2)`).

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Set Real GaussianLean Metric GaussianLean.Skeleton.LK
open scoped ENNReal

set_option linter.unusedSectionVars false

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **A family satisfying `ass:ellip` (at the truth) and `ass:score`(a) on `U × H'`**: the fields of `P1ScoreLocal`
without the local domination (derived, `P1ScoreLocal'.locDom`). -/
structure P1ScoreLocal' (q : ℕ) (N : Type*) [NormedAddCommGroup N] [NormedSpace ℝ N] (d : ℕ) where
  ℓ : (Fin q → ℝ) → N → EuclideanSpace ℝ (Fin d) → ℝ
  Dℓ : (Fin q → ℝ) → N → EuclideanSpace ℝ (Fin d) → ((Fin q → ℝ) →L[ℝ] ℝ)
  D2ℓ : Fin q → (Fin q → ℝ) → N → EuclideanSpace ℝ (Fin d) → ((Fin q → ℝ) →L[ℝ] ℝ)
  Dηℓ : (Fin q → ℝ) → N → EuclideanSpace ℝ (Fin d) → (N →L[ℝ] ℝ)
  DηDℓ : Fin q → (Fin q → ℝ) → N → EuclideanSpace ℝ (Fin d) → (N →L[ℝ] ℝ)
  θ0 : Fin q → ℝ
  η0 : N
  s : ℝ
  γ : Fin q → ℝ
  γ' : ℝ
  U : Set (Fin q → ℝ)
  H' : Set N
  Cℓ : ℝ
  s_gt : (d : ℝ) < s
  γ_nonneg : ∀ a, 0 ≤ γ a
  γ'_gt : (d : ℝ) < 2 * γ'
  U_open : IsOpen U
  U_convex : Convex ℝ U
  H'_open : IsOpen H'
  H'_convex : Convex ℝ H'
  θ0_mem : θ0 ∈ U
  η0_mem : η0 ∈ H'
  Cℓ_nonneg : 0 ≤ Cℓ
  d1 : ∀ θ ∈ U, ∀ η ∈ H', ∀ ω, HasFDerivAt (fun t => ℓ t η ω) (Dℓ θ η ω) θ
  d2 : ∀ a, ∀ θ ∈ U, ∀ η ∈ H', ∀ ω, HasFDerivAt (fun t => Dℓ t η ω (Pi.single a 1)) (D2ℓ a θ η ω) θ
  dη : ∀ θ ∈ U, ∀ η ∈ H', ∀ ω, HasFDerivAt (fun e => ℓ θ e ω) (Dηℓ θ η ω) η
  dηd : ∀ a, ∀ θ ∈ U, ∀ η ∈ H', ∀ ω, HasFDerivAt (fun e => Dℓ θ e ω (Pi.single a 1)) (DηDℓ a θ η ω) η
  meas : ∀ θ ∈ U, ∀ η ∈ H', Measurable (ℓ θ η)
  measD : ∀ θ ∈ U, ∀ η ∈ H', ∀ a, Measurable fun ω => Dℓ θ η ω (Pi.single a 1)
  even : ∀ θ ∈ U, ∀ η ∈ H', ∀ ω, ℓ θ η (-ω) = ℓ θ η ω
  c0 : ℝ
  C0 : ℝ
  c0_pos : 0 < c0
  lo : ∀ ω, c0 * (1 + ‖ω‖) ^ (-s) ≤ Real.exp (ℓ θ0 η0 ω)
  hi : ∀ ω, Real.exp (ℓ θ0 η0 ω) ≤ C0 * (1 + ‖ω‖) ^ (-s)
  b1 : ∀ θ ∈ U, ∀ η ∈ H', ∀ a ω, |Dℓ θ η ω (Pi.single a 1)| ≤ Cℓ * wN (γ a) ‖ω‖
  b2 : ∀ θ ∈ U, ∀ η ∈ H', ∀ a b ω, |D2ℓ a θ η ω (Pi.single b 1)| ≤ Cℓ * (wN (γ a) ‖ω‖ * wN (γ b) ‖ω‖)
  bη : ∀ θ ∈ U, ∀ η ∈ H', ∀ ω, ‖Dηℓ θ η ω‖ ≤ Cℓ * wN γ' ‖ω‖
  bηd : ∀ a, ∀ θ ∈ U, ∀ η ∈ H', ∀ ω, ‖DηDℓ a θ η ω‖ ≤ Cℓ * (wN (γ a) ‖ω‖ * wN γ' ‖ω‖)

namespace P1ScoreLocal'

variable (P : P1ScoreLocal' q N d)

lemma γ'_nonneg : 0 ≤ P.γ' := by
  have := P.γ'_gt; have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith

/-- The `θ`-gradient is bounded by `qC_ℓ` on `U × H'` (`w_γ ≤ 1`). -/
lemma norm_Dℓ_le {θ : Fin q → ℝ} (hθ : θ ∈ P.U) {η : N} (hη : η ∈ P.H') (ω : E) :
    ‖P.Dℓ θ η ω‖ ≤ q * P.Cℓ := by
  refine (MLEJets.DeriveRes.opNorm_le_sum_single _).trans ?_
  calc ∑ a, ‖P.Dℓ θ η ω (Pi.single a 1)‖ ≤ ∑ _a : Fin q, P.Cℓ := Finset.sum_le_sum fun a _ => by
        rw [Real.norm_eq_abs]
        exact (P.b1 θ hθ η hη a ω).trans
          (mul_le_of_le_one_right P.Cℓ_nonneg (wN_le_one (P.γ_nonneg a) _))
    _ = q * P.Cℓ := by simp

/-- **Mean value bound on `U × H'`**: `|ℓ(t,η,ω) − ℓ(ϑ₀,η₀,ω)| ≤ qC_ℓ|t − ϑ₀| + C_ℓ|η − η₀|`. -/
lemma ℓ_sub_le {t : Fin q → ℝ} (ht : t ∈ P.U) {η : N} (hη : η ∈ P.H') (ω : E) :
    |P.ℓ t η ω - P.ℓ P.θ0 P.η0 ω| ≤ q * P.Cℓ * ‖t - P.θ0‖ + P.Cℓ * ‖η - P.η0‖ := by
  have hθpart : ‖P.ℓ t P.η0 ω - P.ℓ P.θ0 P.η0 ω‖ ≤ q * P.Cℓ * ‖t - P.θ0‖ :=
    P.U_convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := fun u => P.ℓ u P.η0 ω) (f' := fun u => P.Dℓ u P.η0 ω)
      (fun u hu => (P.d1 u hu P.η0 P.η0_mem ω).hasFDerivWithinAt)
      (fun u hu => P.norm_Dℓ_le hu P.η0_mem ω) P.θ0_mem ht
  have hηpart : ‖P.ℓ t η ω - P.ℓ t P.η0 ω‖ ≤ P.Cℓ * ‖η - P.η0‖ :=
    P.H'_convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := fun e => P.ℓ t e ω) (f' := fun e => P.Dηℓ t e ω)
      (fun e he => (P.dη t ht e he ω).hasFDerivWithinAt)
      (fun e he => (P.bη t ht e he ω).trans
        (mul_le_of_le_one_right P.Cℓ_nonneg (wN_le_one P.γ'_nonneg _))) P.η0_mem hη
  rw [Real.norm_eq_abs] at hθpart hηpart
  calc |P.ℓ t η ω - P.ℓ P.θ0 P.η0 ω|
      = |(P.ℓ t η ω - P.ℓ t P.η0 ω) + (P.ℓ t P.η0 ω - P.ℓ P.θ0 P.η0 ω)| := by ring_nf
    _ ≤ |P.ℓ t η ω - P.ℓ t P.η0 ω| + |P.ℓ t P.η0 ω - P.ℓ P.θ0 P.η0 ω| := abs_add_le _ _
    _ ≤ _ := by linarith

/-- **`locDom` on `U × H'`, derived** (from `b1`, `bη`, `hi` and the convexity of `U`, `H'`). -/
theorem locDom : ∀ θ ∈ P.U, ∀ η ∈ P.H', ∃ ε > 0, ∃ K : ℝ, ∀ t ∈ Metric.ball θ ε, ∀ ω,
    Real.exp (P.ℓ t η ω) ≤ K * (1 + ‖ω‖) ^ (-P.s) ∧ ∀ a, |P.Dℓ t η ω (Pi.single a 1)| ≤ K := by
  intro θ hθ η hη
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 P.U_open θ hθ
  set M := q * P.Cℓ * (‖θ - P.θ0‖ + ε) + P.Cℓ * ‖η - P.η0‖
  have hC0 : 0 ≤ P.C0 := by
    have h := P.hi 0
    have h1 : 0 < (1 + ‖(0 : E)‖) ^ (-P.s) := by positivity
    by_contra hneg
    push Not at hneg
    linarith [Real.exp_pos (P.ℓ P.θ0 P.η0 0), mul_neg_of_neg_of_pos hneg h1]
  refine ⟨ε, hε, max (Real.exp M * P.C0) P.Cℓ, fun t ht ω => ⟨?_, fun a => ?_⟩⟩
  · have htU := hεU ht
    have hdist : ‖t - P.θ0‖ ≤ ‖θ - P.θ0‖ + ε := by
      have h1 : ‖t - θ‖ < ε := by rwa [Metric.mem_ball, dist_eq_norm] at ht
      calc ‖t - P.θ0‖ = ‖(t - θ) + (θ - P.θ0)‖ := by rw [sub_add_sub_cancel]
        _ ≤ ‖t - θ‖ + ‖θ - P.θ0‖ := norm_add_le _ _
        _ ≤ _ := by linarith
    have hb : P.ℓ t η ω ≤ M + P.ℓ P.θ0 P.η0 ω := by
      have h := (abs_le.1 (P.ℓ_sub_le htU hη ω)).2
      have : q * P.Cℓ * ‖t - P.θ0‖ ≤ q * P.Cℓ * (‖θ - P.θ0‖ + ε) :=
        mul_le_mul_of_nonneg_left hdist (mul_nonneg (Nat.cast_nonneg q) P.Cℓ_nonneg)
      simp only [M]; linarith
    calc Real.exp (P.ℓ t η ω) ≤ Real.exp M * Real.exp (P.ℓ P.θ0 P.η0 ω) := by
          rw [← Real.exp_add]; exact Real.exp_le_exp.2 hb
      _ ≤ Real.exp M * (P.C0 * (1 + ‖ω‖) ^ (-P.s)) :=
          mul_le_mul_of_nonneg_left (P.hi ω) (Real.exp_pos _).le
      _ = (Real.exp M * P.C0) * (1 + ‖ω‖) ^ (-P.s) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · exact ((P.b1 t (hεU ht) η hη a ω).trans
      (mul_le_of_le_one_right P.Cℓ_nonneg (wN_le_one (P.γ_nonneg a) _))).trans (le_max_right _ _)

/-- **`P1ScoreLocal` from `P1ScoreLocal'`** (`locDom` derived). -/
noncomputable def toLocal : P1ScoreLocal q N d where
  ℓ := P.ℓ
  Dℓ := P.Dℓ
  D2ℓ := P.D2ℓ
  Dηℓ := P.Dηℓ
  DηDℓ := P.DηDℓ
  θ0 := P.θ0
  η0 := P.η0
  s := P.s
  γ := P.γ
  γ' := P.γ'
  U := P.U
  H' := P.H'
  Cℓ := P.Cℓ
  s_gt := P.s_gt
  γ_nonneg := P.γ_nonneg
  γ'_gt := P.γ'_gt
  U_open := P.U_open
  U_convex := P.U_convex
  H'_open := P.H'_open
  H'_convex := P.H'_convex
  θ0_mem := P.θ0_mem
  η0_mem := P.η0_mem
  Cℓ_nonneg := P.Cℓ_nonneg
  d1 := P.d1
  d2 := P.d2
  dη := P.dη
  dηd := P.dηd
  meas := P.meas
  measD := P.measD
  even := P.even
  c0 := P.c0
  C0 := P.C0
  c0_pos := P.c0_pos
  lo := P.lo
  hi := P.hi
  b1 := P.b1
  b2 := P.b2
  bη := P.bη
  bηd := P.bηd
  locDom := P.locDom

end P1ScoreLocal'

/-! ### Satisfiability: restriction of a `P1ScoreFamily`, and the power-law instance on open balls -/

/-- A `P1ScoreFamily` restricted to open convex `U₁ ⊆ U`, `H₁ ⊆ H'` containing the truth is a `P1ScoreLocal'`. -/
noncomputable def P1ScoreFamily.toLocal' (P : P1ScoreFamily q N d) (U₁ : Set (Fin q → ℝ)) (H₁ : Set N)
    (hU₁ : IsOpen U₁ ∧ Convex ℝ U₁ ∧ P.θ0 ∈ U₁ ∧ U₁ ⊆ P.U)
    (hH₁ : IsOpen H₁ ∧ Convex ℝ H₁ ∧ P.η0 ∈ H₁ ∧ H₁ ⊆ P.H') : P1ScoreLocal' q N d where
  ℓ := P.ℓ
  Dℓ := P.Dℓ
  D2ℓ := P.D2ℓ
  Dηℓ := P.Dηℓ
  DηDℓ := P.DηDℓ
  θ0 := P.θ0
  η0 := P.η0
  s := P.s
  γ := P.γ
  γ' := P.γ'
  U := U₁
  H' := H₁
  Cℓ := P.Cℓ
  s_gt := P.s_gt
  γ_nonneg := P.γ_nonneg
  γ'_gt := P.γ'_gt
  U_open := hU₁.1
  U_convex := hU₁.2.1
  H'_open := hH₁.1
  H'_convex := hH₁.2.1
  θ0_mem := hU₁.2.2.1
  η0_mem := hH₁.2.2.1
  Cℓ_nonneg := P.Cℓ_nonneg
  d1 θ _ η _ ω := P.d1 θ η ω
  d2 a θ _ η _ ω := P.d2 a θ η ω
  dη θ hθ η hη ω := P.dη θ (hU₁.2.2.2 hθ) η (hH₁.2.2.2 hη) ω
  dηd a θ hθ η hη ω := P.dηd a θ (hU₁.2.2.2 hθ) η (hH₁.2.2.2 hη) ω
  meas θ _ η _ := P.meas θ η
  measD θ _ η _ a := P.measD θ η a
  even θ _ η _ ω := P.even θ η ω
  c0 := P.c0
  C0 := P.C0
  c0_pos := P.c0_pos
  lo := P.lo
  hi := P.hi
  b1 θ hθ η hη := P.b1 θ (hU₁.2.2.2 hθ) η (hH₁.2.2.2 hη)
  b2 θ hθ η hη := P.b2 θ (hU₁.2.2.2 hθ) η (hH₁.2.2.2 hη)
  bη θ hθ η hη := P.bη θ (hU₁.2.2.2 hθ) η (hH₁.2.2.2 hη)
  bηd a θ hθ η hη := P.bηd a θ (hU₁.2.2.2 hθ) η (hH₁.2.2.2 hη)

/-- **The power-law instance on the open unit balls** (`U = B(0,1) ⊆ ℝ²`, `H' = B(0,1) ⊆ ℝ`, any `d`, `s > d`,
`γ₁ ≥ 0`, `2γ' > d`). -/
noncomputable def instLocal (s γ₁ γ' : ℝ) (hs : (d : ℝ) < s) (hγ₁ : 0 ≤ γ₁) (hγ' : (d : ℝ) < 2 * γ') :
    P1ScoreLocal' 2 ℝ d :=
  (instFamily s γ₁ γ' hs hγ₁ hγ').toLocal' (ball 0 1) (ball 0 1)
    ⟨isOpen_ball, convex_ball _ _, mem_ball_self one_pos, ball_subset_closedBall⟩
    ⟨isOpen_ball, convex_ball _ _, mem_ball_self one_pos, ball_subset_closedBall⟩

/-- **The instance is non-degenerate on `U × H'`**: moving the jet coefficient `θ₁` to `1/2` (inside `U`) or the
nuisance to `1/2` (inside `H'`) changes the log spectral density at every frequency. -/
lemma instLocal_nondeg (s γ₁ γ' : ℝ) (hs : (d : ℝ) < s) (hγ₁ : 0 ≤ γ₁) (hγ' : (d : ℝ) < 2 * γ')
    (ω : EuclideanSpace ℝ (Fin d)) :
    (![0, 1 / 2] : Fin 2 → ℝ) ∈ (instLocal s γ₁ γ' hs hγ₁ hγ').U ∧ (1 / 2 : ℝ) ∈ (instLocal s γ₁ γ' hs hγ₁ hγ').H' ∧
    (instLocal s γ₁ γ' hs hγ₁ hγ').ℓ ![0, 1 / 2] 0 ω ≠ (instLocal s γ₁ γ' hs hγ₁ hγ').ℓ 0 0 ω ∧
      (instLocal s γ₁ γ' hs hγ₁ hγ').ℓ 0 (1 / 2) ω ≠ (instLocal s γ₁ γ' hs hγ₁ hγ').ℓ 0 0 ω := by
  have h1 : 0 < wN γ₁ ‖ω‖ := Real.rpow_pos_of_pos (by positivity) _
  have h2 : 0 < wN γ' ‖ω‖ := Real.rpow_pos_of_pos (by positivity) _
  refine ⟨?_, ?_, ?_, ?_⟩
  · show (![0, 1 / 2] : Fin 2 → ℝ) ∈ ball 0 1
    rw [mem_ball_zero_iff, pi_norm_lt_iff one_pos]
    intro i; fin_cases i <;> norm_num
  · show (1 / 2 : ℝ) ∈ ball 0 1
    rw [mem_ball_zero_iff]; norm_num [abs_of_pos]
  · simp only [instLocal, P1ScoreFamily.toLocal', instFamily, instℓ]
    simp; exact h1.ne'
  · simp only [instLocal, P1ScoreFamily.toLocal', instFamily, instℓ]
    simp; exact h2.ne'

/-! ### `thm:genlan` from the paper's assumptions only -/

section GenlanF

variable [Nontrivial (EuclideanSpace ℝ (Fin d))] (P : P1ScoreLocal' q N d) {R : ℝ} (hR : 0 < R) {K : ℕ → ℕ}
  {x : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)} (hx : ∀ n, Function.Injective (x n))
  {Dset : Set (EuclideanSpace ℝ (Fin d))} {trE2 kl₁ kl₂ : ℕ → (Fin q → ℝ) → ℝ} (Θ : Set (Fin q → ℝ))

local notation "𝓜" => P1ScoreFamily.model (P.toLocal.extend R hR) K x hx Θ Dset
  (P1ScoreFamily.fieldO (P.toLocal.extend R hR) K x hx Dset) trE2 kl₁ kl₂

/-- **`thm:genlan` (`sections/part1.tex`, Theorem 2(b), LAN part) from the paper's assumptions only**: for a family
`P : P1ScoreLocal'` (`ass:ellip` at the truth, `ass:score`(a) on `U × H'`, `U`, `H'` open convex, no local-domination
field: derived), on the model of the extension of `P` (equal to `P` with its derivatives on
`B(ϑ₀,r) × (H' ∩ B(η₀,R))`), for **any** parameter set `Θ` (the conclusion and `ass:info` do not depend on it).
Hypotheses: the design (`hD`, `hxD`, `hx`, `hK`, `hKt`; `ass:design`), jet coordinates (`hγd`, `2γ_a ≤ d`), `ass:info`
(`hinfo`), the nuisance values (`η₀ ∈ H₂ ⊆ Hc ⊆ H'`, `Hc` compact convex, inside `B(η₀,R)` for the chosen `R`). -/
theorem genlan_paper_F (hD : Bornology.IsBounded Dset) (hxD : ∀ n j, x n j ∈ Dset) (hK : ∀ n, 1 ≤ K n)
    (hKt : Tendsto K atTop atTop) (hγd : ∀ a, 2 * P.γ a ≤ d) {H₂ Hc : Set N}
    (hHc : IsCompact Hc ∧ Convex ℝ Hc ∧ H₂ ⊆ Hc ∧ Hc ⊆ P.H') (hHcR : Hc ⊆ ball P.η0 R) (hη₀ : P.η0 ∈ H₂)
    (hinfo : InfoAss (𝓜)) :
    (LANAt (𝓜).E (𝓜).E.η₀ ∧ ScoreMoments (𝓜).E ∧ ScoreCLT (𝓜).E ∧ LamAt (𝓜).E (𝓜).E.η₀) ∧
    (∀ η ∈ H₂, (∀ i j, Tendsto (fun n => (𝓜).E.Γ n η i j - (𝓜).E.Γ n (𝓜).E.η₀ i j) atTop (𝓝 0)) ∧
      ConvP (Pb (𝓜).E (𝓜).E.η₀) (fun n ω => ‖(𝓜).E.Z n η ω - (𝓜).E.Z n (𝓜).E.η₀ ω‖) ∧
      MutContig (Pb (𝓜).E (𝓜).E.η₀) (Pb (𝓜).E η)) ∧
    ((𝓜).Dense → (𝓜).O.indep ∧ (𝓜).O.expConv H₂) :=
  genlan_paper_P1Local P.toLocal hR hx (trE2 := trE2) (kl₁ := kl₁) (kl₂ := kl₂) hD hxD hK hKt hγd hHc hHcR hη₀ hinfo

end GenlanF

end MLEJets.Bridge
