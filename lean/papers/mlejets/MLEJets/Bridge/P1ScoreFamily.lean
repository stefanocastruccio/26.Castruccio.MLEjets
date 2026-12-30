import MLEJets.Bridge.P1L2Hyp
import MLEJets.Bridge.Part3SymbDiff
import GaussianLean.Lattice.Peetre

/-!
# Part 1: the family side of `thm:genlan` from the paper's Section 2 conditions

* `P1EtaReg C DrE Me w Hη`: the **η-regularity** of the Part 1 covariance data `C : P1CovData` (a wrapper, `C` is not
  edited): on a convex `Hη ∋ η₀`, `η ↦ f_{0,η}(ω)` and `η ↦ ∂_{u_a}r_{0,η}(ω)` are differentiable, with
  `‖∂_ηf_{0,η}‖ ≤ C_n w(|ω|) f₀(ω)` and `‖∂_η∂_{u_a}r_{0,η}‖ ≤ M_a(ω) w(|ω|)`; `hN1seg_of_etaReg`: (N) in the form
  `HN1seg w η` of `C.l2Rep` for every `η ∈ Hη`.
* `P1ScoreFamily`: a parametric family `f_{θ,η} = exp ℓ_{θ,η}` with the paper's `ass:ellip` (at the truth) and
  `ass:score`(a) (score bounds on `U × H'`); `P1ScoreFamily.cov`: the Part 1 data `F n u η = f_{θ₀+Δₙu,η}` on a
  design; `DrE`, `D2rE`: the explicit symbol derivatives. Derived: `hC2`, `hdr`, `hdom`, `hmm`, `hFη`, (N)
  (`P1EtaReg`, hence `HN1seg (wN γ')`), and the symbol bounds `range`, `symb` of `P1SymbInputs`.

All class 1 (no `sorry`, no `axiom`).
-/

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Set Real GaussianLean GaussianLean.Skeleton.LK
open scoped ENNReal

set_option linter.unusedSectionVars false

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-! ### (N) from η-regularity of the covariance data -/

/-- **η-regularity of the Part 1 data** on a convex set `Hη ∋ η₀` (first-order part of (N), `ass:score`(a)
`|∂_{η} log f| ≤ Cw_{γ'}`): eventually in `n`, for every `ω`, `η ↦ f_{0,η}(ω)` has derivatives `L η` on `Hη` with
`‖L η‖ ≤ C_n w(|ω|) f₀(ω)`, and `η ↦ ∂_{u_a}r_{0,η}(ω)` has derivatives bounded by `M_a(ω)w(|ω|)`. -/
structure P1EtaReg (C : P1CovData q N d) (DrE : ℕ → (Fin q → ℝ) → N → E → ((Fin q → ℝ) →L[ℝ] ℝ))
    (Me : ℕ → Fin q → E → ℝ) (w : ℝ → ℝ) (Hη : Set N) : Prop where
  convex : Convex ℝ Hη
  mem : C.η0 ∈ Hη
  bd : ∃ Cn : ℝ, ∀ᶠ n in atTop, ∀ ω : E,
    (∃ L : N → N →L[ℝ] ℝ, ∀ η ∈ Hη, HasFDerivAt (fun e => C.F n 0 e ω) (L η) η ∧
      ‖L η‖ ≤ Cn * w ‖ω‖ * C.f0 ω) ∧
    ∀ a, ∃ L : N → N →L[ℝ] ℝ, ∀ η ∈ Hη, HasFDerivAt (fun e => DrE n 0 e ω (Pi.single a 1)) (L η) η ∧
      ‖L η‖ ≤ Me n a ω * w ‖ω‖

/-- **(N), first-order bounds `HN1seg`, from the η-regularity** of the data, at every `η ∈ Hη`. -/
theorem hN1seg_of_etaReg {C : P1CovData q N d} {Wh : C.Whitening}
    {DrE : ℕ → (Fin q → ℝ) → N → E → ((Fin q → ℝ) →L[ℝ] ℝ)}
    {D2rE : ℕ → Fin q → (Fin q → ℝ) → N → E → ((Fin q → ℝ) →L[ℝ] ℝ)} {Me : ℕ → Fin q → E → ℝ}
    {w : ℝ → ℝ} {Hη : Set N} (h : P1EtaReg C DrE Me w Hη) {η : N} (hη : η ∈ Hη) :
    (C.l2Rep Wh DrE D2rE Me).HN1seg w η := by
  obtain ⟨Cn, hev⟩ := h.bd
  have hseg : segment ℝ C.η0 η ⊆ Hη := h.convex.segment_subset h.mem hη
  refine ⟨Cn, hev.mono fun n hn x => ⟨?_, fun a => ?_⟩⟩
  · obtain ⟨L, hL⟩ := (hn x.1).1
    refine ⟨fun e => (C.f0 x.1)⁻¹ • L e, fun e he => ⟨?_, ?_⟩⟩
    · have := ((hL e (hseg he)).1.mul_const (C.f0 x.1)⁻¹).sub_const 1
      refine (this.congr_fderiv ?_).hasFDerivWithinAt
      ext v; simp [mul_comm]
    · have hf0 := C.f0_pos x.1
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hf0]
      calc (C.f0 x.1)⁻¹ * ‖L e‖ ≤ (C.f0 x.1)⁻¹ * (Cn * w ‖x.1‖ * C.f0 x.1) :=
            mul_le_mul_of_nonneg_left (hL e (hseg he)).2 (inv_nonneg.2 hf0.le)
        _ = Cn * w ‖x.1‖ := by field_simp
  · obtain ⟨L, hL⟩ := (hn x.1).2 a
    exact ⟨L, fun e he => ⟨(hL e (hseg he)).1.hasFDerivWithinAt, (hL e (hseg he)).2⟩⟩

/-! ### The paper's Section 2 conditions on a parametric family -/

/-- **A parametric family satisfying `ass:ellip` and `ass:score`(a)** (`supp/notation.tex`), with `f_{θ,η} = exp ℓ_{θ,η}`,
`θ ∈ ℝ^q` the jet coordinates (smoothness known), `η ∈ N` the nuisance:

> `ass:ellip`: "`β₀ > d/2`, the spectral densities are even and continuous, and
> `c(1+|ω|)^{-2β₀} ≤ f_{θ₀,η₀}(ω) ≤ C(1+|ω|)^{-2β₀}`."
> `ass:score`(a): "On `U × H'`, where `U` is a convex neighbourhood of `θ₀` and `H'` an open convex set containing
> the set `H` of nuisance values considered, `log f` is twice continuously differentiable in the parameters, with
> `|∂_{θ_j} log f| ≤ Cw_{γ_j}`, …, `|∂_{η} log f| ≤ Cw_{γ'}`, and second derivatives bounded by `Cw_aw_b`, where
> `w_a = w_{γ_j}` for `a = θ_j` and `w_a = 1` for `τ` …"

Here `s = 2β₀`, `w_γ(ω) = (1+|ω|)^{-γ}` (`wN γ ‖ω‖`), the leading term `τ` has `γ_τ = 0`. The mixed derivative
`∂_η∂_{θ_a} log f` is bounded by `Cw_aw_{γ'}` (the paper's `Cw_aw_b` with `w_η = w_{γ'}`). Two readings are stronger
than the paper's text: `U`, `H'` are bounded (radii `RU`, `RH`; they can always be shrunk), and `θ ↦ ℓ` is
differentiable twice at every `θ` with a local power-law domination `locDom` (the Part 1 data `P1CovData` ask for
`F_int`, `F_meas` and the `C²` symbol `hC2` at every parameter, not only on `U × H'`). -/
structure P1ScoreFamily (q : ℕ) (N : Type*) [NormedAddCommGroup N] [NormedSpace ℝ N] (d : ℕ) where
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
  RU : ℝ
  RH : ℝ
  s_gt : (d : ℝ) < s
  γ_nonneg : ∀ a, 0 ≤ γ a
  γ'_gt : (d : ℝ) < 2 * γ'
  U_convex : Convex ℝ U
  H'_convex : Convex ℝ H'
  θ0_mem : θ0 ∈ U
  η0_mem : η0 ∈ H'
  U_bd : ∀ θ ∈ U, ‖θ - θ0‖ ≤ RU
  H'_bd : ∀ η ∈ H', ‖η - η0‖ ≤ RH
  Cℓ_nonneg : 0 ≤ Cℓ
  d1 : ∀ θ η ω, HasFDerivAt (fun t => ℓ t η ω) (Dℓ θ η ω) θ
  d2 : ∀ a θ η ω, HasFDerivAt (fun t => Dℓ t η ω (Pi.single a 1)) (D2ℓ a θ η ω) θ
  dη : ∀ θ ∈ U, ∀ η ∈ H', ∀ ω, HasFDerivAt (fun e => ℓ θ e ω) (Dηℓ θ η ω) η
  dηd : ∀ a, ∀ θ ∈ U, ∀ η ∈ H', ∀ ω, HasFDerivAt (fun e => Dℓ θ e ω (Pi.single a 1)) (DηDℓ a θ η ω) η
  meas : ∀ θ η, Measurable (ℓ θ η)
  measD : ∀ θ η a, Measurable fun ω => Dℓ θ η ω (Pi.single a 1)
  even : ∀ θ η ω, ℓ θ η (-ω) = ℓ θ η ω
  c0 : ℝ
  C0 : ℝ
  c0_pos : 0 < c0
  lo : ∀ ω, c0 * (1 + ‖ω‖) ^ (-s) ≤ Real.exp (ℓ θ0 η0 ω)
  hi : ∀ ω, Real.exp (ℓ θ0 η0 ω) ≤ C0 * (1 + ‖ω‖) ^ (-s)
  b1 : ∀ θ ∈ U, ∀ η ∈ H', ∀ a ω, |Dℓ θ η ω (Pi.single a 1)| ≤ Cℓ * wN (γ a) ‖ω‖
  b2 : ∀ θ ∈ U, ∀ η ∈ H', ∀ a b ω, |D2ℓ a θ η ω (Pi.single b 1)| ≤ Cℓ * (wN (γ a) ‖ω‖ * wN (γ b) ‖ω‖)
  bη : ∀ θ ∈ U, ∀ η ∈ H', ∀ ω, ‖Dηℓ θ η ω‖ ≤ Cℓ * wN γ' ‖ω‖
  bηd : ∀ a, ∀ θ ∈ U, ∀ η ∈ H', ∀ ω, ‖DηDℓ a θ η ω‖ ≤ Cℓ * (wN (γ a) ‖ω‖ * wN γ' ‖ω‖)
  locDom : ∀ θ η, ∃ ε > 0, ∃ K : ℝ, ∀ t ∈ Metric.ball θ ε, ∀ ω,
    Real.exp (ℓ t η ω) ≤ K * (1 + ‖ω‖) ^ (-s) ∧ ∀ a, |Dℓ t η ω (Pi.single a 1)| ≤ K

namespace P1ScoreFamily

variable (P : P1ScoreFamily q N d)

lemma integrable_exp (θ : Fin q → ℝ) (η : N) : Integrable fun ω : E => Real.exp (P.ℓ θ η ω) := by
  obtain ⟨ε, hε, K, hK⟩ := P.locDom θ η
  have hint : Integrable fun ω : E => K * (1 + ‖ω‖) ^ (-P.s) :=
    (integrable_one_add_norm (by rw [finrank_euclideanSpace_fin]; exact P.s_gt)).const_mul K
  refine hint.mono' (Real.measurable_exp.comp (P.meas θ η)).aestronglyMeasurable
    (Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact (hK θ (Metric.mem_ball_self hε) ω).1

/-- **The Part 1 data of the family** on a design `x` with norming `Δ`: `F n u η = f_{θ₀+Δₙu,η}`. -/
noncomputable def cov (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → E) (Δ : ℕ → Fin q → ℝ) : P1CovData q N d where
  K := K
  x := x
  η0 := P.η0
  F n u η ω := Real.exp (P.ℓ (p3Loc P.θ0 (Δ n) u) η ω)
  f0 ω := Real.exp (P.ℓ P.θ0 P.η0 ω)
  F_zero n := by funext ω; rw [p3Loc_zero]
  f0_pos ω := Real.exp_pos _
  f0_meas := Real.measurable_exp.comp (P.meas _ _)
  F_int n u η := P.integrable_exp _ η
  F_meas n u η := Real.measurable_exp.comp (P.meas _ _)

/-- `∂_u r_{u,η}(ω)` for `r = f_{θ₀+Δu,η}/f₀ − 1`. -/
noncomputable def DrE (Δ : ℕ → Fin q → ℝ) (n : ℕ) (u : Fin q → ℝ) (η : N) (ω : E) : (Fin q → ℝ) →L[ℝ] ℝ :=
  (Real.exp (P.ℓ (p3Loc P.θ0 (Δ n) u) η ω) / Real.exp (P.ℓ P.θ0 P.η0 ω)) •
    (P.Dℓ (p3Loc P.θ0 (Δ n) u) η ω).comp (diagCLM (Δ n))

/-- `∂_u ∂_{u_a} r_{u,η}(ω)`. -/
noncomputable def D2rE (Δ : ℕ → Fin q → ℝ) (n : ℕ) (a : Fin q) (u : Fin q → ℝ) (η : N) (ω : E) :
    (Fin q → ℝ) →L[ℝ] ℝ :=
  (Real.exp (P.ℓ (p3Loc P.θ0 (Δ n) u) η ω) / Real.exp (P.ℓ P.θ0 P.η0 ω) * Δ n a) •
    ((P.Dℓ (p3Loc P.θ0 (Δ n) u) η ω (Pi.single a 1) • P.Dℓ (p3Loc P.θ0 (Δ n) u) η ω +
      P.D2ℓ a (p3Loc P.θ0 (Δ n) u) η ω).comp (diagCLM (Δ n)))

lemma diagCLM_single (δ : Fin q → ℝ) (a : Fin q) :
    diagCLM δ (Pi.single a 1) = δ a • (Pi.single a 1 : Fin q → ℝ) := by
  ext b; by_cases h : b = a
  · subst h; simp [diagCLM]
  · simp [diagCLM, Pi.single_apply, h]

lemma DrE_single (Δ : ℕ → Fin q → ℝ) (n : ℕ) (u : Fin q → ℝ) (η : N) (ω : E) (a : Fin q) :
    P.DrE Δ n u η ω (Pi.single a 1) = Real.exp (P.ℓ (p3Loc P.θ0 (Δ n) u) η ω) /
      Real.exp (P.ℓ P.θ0 P.η0 ω) * (Δ n a * P.Dℓ (p3Loc P.θ0 (Δ n) u) η ω (Pi.single a 1)) := by
  simp [DrE, diagCLM_single]

lemma D2rE_single (Δ : ℕ → Fin q → ℝ) (n : ℕ) (a b : Fin q) (u : Fin q → ℝ) (η : N) (ω : E) :
    P.D2rE Δ n a u η ω (Pi.single b 1) = Real.exp (P.ℓ (p3Loc P.θ0 (Δ n) u) η ω) /
      Real.exp (P.ℓ P.θ0 P.η0 ω) * Δ n a * (Δ n b *
        (P.Dℓ (p3Loc P.θ0 (Δ n) u) η ω (Pi.single a 1) * P.Dℓ (p3Loc P.θ0 (Δ n) u) η ω (Pi.single b 1) +
          P.D2ℓ a (p3Loc P.θ0 (Δ n) u) η ω (Pi.single b 1))) := by
  simp [D2rE, diagCLM_single]
  ring

/-- **`hC2`**: the symbol `r_{u,η} = f_{θ₀+Δu,η}/f₀ − 1` is differentiable twice in `u` with derivatives `DrE`,
`D2rE` (chain rule from `d1`, `d2`). -/
theorem hC2 (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → E) (Δ : ℕ → Fin q → ℝ) :
    ∀ n u η ω, HasFDerivAt (fun v => (P.cov K x Δ).F n v η ω / (P.cov K x Δ).f0 ω - 1) (P.DrE Δ n u η ω) u ∧
      ∀ a, HasFDerivAt (fun v => P.DrE Δ n v η ω (Pi.single a 1)) (P.D2rE Δ n a u η ω) u := by
  intro n u η ω
  have hl := (P.d1 (p3Loc P.θ0 (Δ n) u) η ω).comp u (hasFDerivAt_p3Loc P.θ0 (Δ n) u)
  have he := hl.exp
  refine ⟨?_, fun a => ?_⟩
  · have e : (fun v => (P.cov K x Δ).F n v η ω / (P.cov K x Δ).f0 ω - 1) = fun v =>
        Real.exp (P.ℓ (p3Loc P.θ0 (Δ n) v) η ω) * (Real.exp (P.ℓ P.θ0 P.η0 ω))⁻¹ - 1 := by
      funext v; simp [cov, div_eq_mul_inv]
    rw [e]
    have := (HasFDerivAt.mul_const he (Real.exp (P.ℓ P.θ0 P.η0 ω))⁻¹).sub_const 1
    refine this.congr_fderiv ?_
    ext v; simp [DrE, Function.comp_def, div_eq_mul_inv]; ring
  · have hd := (P.d2 a (p3Loc P.θ0 (Δ n) u) η ω).comp u (hasFDerivAt_p3Loc P.θ0 (Δ n) u)
    have := (HasFDerivAt.mul_const he (Real.exp (P.ℓ P.θ0 P.η0 ω))⁻¹).mul (hd.const_mul (Δ n a))
    have e : (fun v => P.DrE Δ n v η ω (Pi.single a 1)) = fun v =>
        Real.exp (P.ℓ (p3Loc P.θ0 (Δ n) v) η ω) * (Real.exp (P.ℓ P.θ0 P.η0 ω))⁻¹ *
          (Δ n a * P.Dℓ (p3Loc P.θ0 (Δ n) v) η ω (Pi.single a 1)) := by
      funext v; rw [P.DrE_single Δ n v η ω a, div_eq_mul_inv]
    rw [e]
    refine this.congr_fderiv ?_
    ext v
    simp [D2rE, Function.comp_def, div_eq_mul_inv]
    ring

/-- The envelopes `m_a = w_{γ_a}(|ω|)`. -/
noncomputable def m (a : Fin q) (ω : E) : ℝ := wN (P.γ a) ‖ω‖

lemma m_bd : ∀ a ω, 0 ≤ P.m a ω ∧ P.m a ω ≤ 1 := fun a ω =>
  ⟨wN_nonneg _ _, wN_le_one (P.γ_nonneg a) _⟩

/-- **`hmm`**: the envelopes are measurable. -/
lemma measurable_m (a : Fin q) : Measurable (P.m a) := by
  unfold m wN; fun_prop

/-- **`hFη`**: `f_{θ₀,η}` does not depend on `n`. -/
lemma hFη (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → E) (Δ : ℕ → Fin q → ℝ) :
    ∀ η, ∀ n, (P.cov K x Δ).F n 0 η = (P.cov K x Δ).F 0 0 η := by
  intro η n; funext ω; simp [cov, p3Loc_zero]

/-- **`hdr`**: `ω ↦ ∂_{u_a}r_{u,η}(ω)` is measurable. -/
lemma hdr (Δ : ℕ → Fin q → ℝ) : ∀ n a u η, Measurable fun ω => P.DrE Δ n u η ω (Pi.single a 1) := by
  intro n a u η
  simp_rw [P.DrE_single]
  have h1 := Real.measurable_exp.comp (P.meas (p3Loc P.θ0 (Δ n) u) η)
  have h0 := Real.measurable_exp.comp (P.meas P.θ0 P.η0)
  exact (h1.div h0).mul ((P.measD _ η a).const_mul _)

lemma p3Loc_single_sub (θ0 δ : Fin q → ℝ) (a : Fin q) (t : ℝ) :
    p3Loc θ0 δ (t • Pi.single a 1) - θ0 = (δ a * t) • (Pi.single a 1 : Fin q → ℝ) := by
  ext b; by_cases h : b = a
  · subst h; simp [p3Loc]
  · simp [p3Loc, Pi.single_apply, h]

/-- **`hdom`**: the local domination `|∂_{u_a}r_{teₐ,η}|f₀ ≤ b ∈ L¹` near `t = 0` (from `locDom`). -/
lemma hdom (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → E) (Δ : ℕ → Fin q → ℝ) :
    ∀ n η a, ∃ ε > 0, ∃ b : E → ℝ, Integrable b ∧
      ∀ ω, ∀ t ∈ Metric.ball (0 : ℝ) ε,
        |P.DrE Δ n (t • Pi.single a 1) η ω (Pi.single a 1)| * (P.cov K x Δ).f0 ω ≤ b ω := by
  intro n η a
  obtain ⟨ε, hε, Kd, hK⟩ := P.locDom P.θ0 η
  have hpos : 0 < |Δ n a| + 1 := by positivity
  refine ⟨ε / (|Δ n a| + 1), div_pos hε hpos, fun ω => |Δ n a| * Kd * (Kd * (1 + ‖ω‖) ^ (-P.s)),
    ((integrable_one_add_norm (by rw [finrank_euclideanSpace_fin]; exact P.s_gt)).const_mul Kd).const_mul _,
    fun ω t ht => ?_⟩
  set θt := p3Loc P.θ0 (Δ n) (t • Pi.single a 1)
  have hθt : θt ∈ Metric.ball P.θ0 ε := by
    rw [Metric.mem_ball, dist_eq_norm, p3Loc_single_sub, norm_smul]
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, lt_div_iff₀ hpos] at ht
    have h1 : ‖(Pi.single a 1 : Fin q → ℝ)‖ ≤ 1 := by
      refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun b => ?_
      by_cases h : b = a
      · subst h; simp
      · simp [Pi.single_apply, h]
    calc ‖Δ n a * t‖ * ‖(Pi.single a 1 : Fin q → ℝ)‖ ≤ ‖Δ n a * t‖ * 1 :=
          mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
      _ = |Δ n a| * |t| := by rw [mul_one, Real.norm_eq_abs, abs_mul]
      _ ≤ |t| * (|Δ n a| + 1) := by nlinarith [abs_nonneg t, abs_nonneg (Δ n a)]
      _ < ε := ht
  obtain ⟨hf, hd⟩ := hK θt hθt ω
  have hKd : 0 ≤ Kd := (abs_nonneg _).trans (hd a)
  rw [P.DrE_single]
  have hf0 : 0 < Real.exp (P.ℓ P.θ0 P.η0 ω) := Real.exp_pos _
  have e : |Real.exp (P.ℓ θt η ω) / Real.exp (P.ℓ P.θ0 P.η0 ω) * (Δ n a * P.Dℓ θt η ω (Pi.single a 1))| *
      (P.cov K x Δ).f0 ω = |Δ n a| * |P.Dℓ θt η ω (Pi.single a 1)| * Real.exp (P.ℓ θt η ω) := by
    simp only [cov]
    rw [abs_mul, abs_mul, abs_div, abs_of_pos (Real.exp_pos _), abs_of_pos hf0]
    field_simp
  rw [e]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (hd a) (abs_nonneg _)) hf (Real.exp_pos _).le
    (mul_nonneg (abs_nonneg _) hKd)

/-! #### Symbol bounds on `U × H'` -/

/-- `‖L‖ ≤ q K` when `|L eₐ| ≤ K` for every coordinate vector. -/
lemma norm_clm_le_of_single {L : (Fin q → ℝ) →L[ℝ] ℝ} {K : ℝ} (h : ∀ a, |L (Pi.single a 1)| ≤ K) :
    ‖L‖ ≤ q * K := by
  have e : L = ∑ a, L (Pi.single a 1) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin q => ℝ) a := by
    refine GaussianLean.clm_ext_single fun a => ?_
    simp [Pi.single_apply]
  rw [e]; exact GaussianLean.norm_sum_smul_proj_le h

/-- The log-ratio bound `K_r = C_ℓ(q R_U + R_H)`. -/
noncomputable def Kr : ℝ := P.Cℓ * (q * P.RU + P.RH)

/-- **`|log f_{θ,η} − log f₀| ≤ K_r` on `U × H'`** (mean value theorem in `η`, then in `θ`). -/
lemma ell_sub_le {θ : Fin q → ℝ} (hθ : θ ∈ P.U) {η : N} (hη : η ∈ P.H') (ω : E) :
    |P.ℓ θ η ω - P.ℓ P.θ0 P.η0 ω| ≤ P.Kr := by
  have hA : |P.ℓ θ η ω - P.ℓ θ P.η0 ω| ≤ P.Cℓ * P.RH := by
    have := GaussianLean.R1.mvt_nuis (fun e => P.ℓ θ e ω) (fun e => P.Dηℓ θ e ω) P.H' P.H'_convex
      (fun e he => (P.dη θ hθ e he ω).hasFDerivWithinAt) P.Cℓ
      (fun e he => (P.bη θ hθ e he ω).trans (by
        simpa using mul_le_mul_of_nonneg_left (wN_le_one (by linarith [P.γ'_gt, (Nat.cast_nonneg d : (0:ℝ) ≤ d)]) ‖ω‖) P.Cℓ_nonneg))
      P.η0_mem hη
    exact this.trans (mul_le_mul_of_nonneg_left (P.H'_bd η hη) P.Cℓ_nonneg)
  have hB : |P.ℓ θ P.η0 ω - P.ℓ P.θ0 P.η0 ω| ≤ q * P.Cℓ * P.RU := by
    have := GaussianLean.R1.mvt_nuis (fun t => P.ℓ t P.η0 ω) (fun t => P.Dℓ t P.η0 ω) P.U P.U_convex
      (fun t _ => (P.d1 t P.η0 ω).hasFDerivWithinAt) (q * P.Cℓ)
      (fun t ht => norm_clm_le_of_single fun a => (P.b1 t ht P.η0 P.η0_mem a ω).trans (by
        simpa using mul_le_mul_of_nonneg_left (wN_le_one (P.γ_nonneg a) ‖ω‖) P.Cℓ_nonneg))
      P.θ0_mem hθ
    exact this.trans (mul_le_mul_of_nonneg_left (P.U_bd θ hθ) (by have := P.Cℓ_nonneg; positivity))
  calc |P.ℓ θ η ω - P.ℓ P.θ0 P.η0 ω| ≤ |P.ℓ θ η ω - P.ℓ θ P.η0 ω| + |P.ℓ θ P.η0 ω - P.ℓ P.θ0 P.η0 ω| := by
        rw [← sub_add_sub_cancel _ (P.ℓ θ P.η0 ω)]; exact abs_add_le _ _
    _ ≤ P.Cℓ * P.RH + q * P.Cℓ * P.RU := add_le_add hA hB
    _ = P.Kr := by unfold Kr; ring

/-- The ratio `f_{θ,η}/f₀ ∈ [e^{-K_r}, e^{K_r}]` on `U × H'`. -/
lemma ratio_bd {θ : Fin q → ℝ} (hθ : θ ∈ P.U) {η : N} (hη : η ∈ P.H') (ω : E) :
    Real.exp (-P.Kr) ≤ Real.exp (P.ℓ θ η ω) / Real.exp (P.ℓ P.θ0 P.η0 ω) ∧
      Real.exp (P.ℓ θ η ω) / Real.exp (P.ℓ P.θ0 P.η0 ω) ≤ Real.exp P.Kr := by
  rw [← Real.exp_sub]
  have := abs_le.1 (P.ell_sub_le hθ hη ω)
  exact ⟨Real.exp_le_exp.2 this.1, Real.exp_le_exp.2 this.2⟩

/-- The symbol constant `C_b = e^{K_r}(C_ℓ + C_ℓ²)`. -/
noncomputable def Cb : ℝ := Real.exp P.Kr * (P.Cℓ + P.Cℓ ^ 2)

lemma Cb_nonneg : 0 ≤ P.Cb := by unfold Cb; have := P.Cℓ_nonneg; positivity

lemma wN_le_one' (γ : ℝ) (hγ : 0 ≤ γ) (ω : E) : wN γ ‖ω‖ ≤ 1 := wN_le_one hγ _

/-- **The symbol bounds (V2) of `P1SymbInputs`** on any `𝒰 × H` mapped into `U × H'`. -/
theorem symb_bd (Δ : ℕ → Fin q → ℝ) (hΔ : ∀ n a, 0 ≤ Δ n a) {𝒰 : ℕ → Set (Fin q → ℝ)} {H : Set N}
    (h𝒰 : ∀ n, ∀ u ∈ 𝒰 n, p3Loc P.θ0 (Δ n) u ∈ P.U) (hH : H ⊆ P.H') :
    ∀ n, ∀ u ∈ 𝒰 n, ∀ η ∈ H,
      (∀ a ω, |P.DrE Δ n u η ω (Pi.single a 1)| ≤ P.Cb * (Δ n a * P.m a ω)) ∧
      ∀ a b ω, |P.D2rE Δ n a u η ω (Pi.single b 1)| ≤ P.Cb * ((Δ n a * P.m a ω) * (Δ n b * P.m b ω)) := by
  intro n u hu η hη
  have hθ := h𝒰 n u hu
  have hη' := hH hη
  have hC := P.Cℓ_nonneg
  refine ⟨fun a ω => ?_, fun a b ω => ?_⟩
  · rw [P.DrE_single]
    have hr := P.ratio_bd hθ hη' ω
    have hr0 : 0 ≤ Real.exp (P.ℓ (p3Loc P.θ0 (Δ n) u) η ω) / Real.exp (P.ℓ P.θ0 P.η0 ω) := by positivity
    rw [abs_mul, abs_of_nonneg hr0, abs_mul, abs_of_nonneg (hΔ n a)]
    have h1 := P.b1 _ hθ η hη' a ω
    have hm := P.m_bd a ω
    unfold Cb m at *
    calc _ ≤ Real.exp P.Kr * (Δ n a * (P.Cℓ * wN (P.γ a) ‖ω‖)) :=
          mul_le_mul hr.2 (mul_le_mul_of_nonneg_left h1 (hΔ n a)) (mul_nonneg (hΔ n a) (abs_nonneg _))
            (Real.exp_pos _).le
      _ ≤ Real.exp P.Kr * (P.Cℓ + P.Cℓ ^ 2) * (Δ n a * wN (P.γ a) ‖ω‖) := by
          have := hΔ n a; have := hm.1
          nlinarith [Real.exp_pos P.Kr, mul_nonneg (mul_nonneg (Real.exp_pos P.Kr).le this) (hΔ n a),
            sq_nonneg P.Cℓ]
  · rw [P.D2rE_single]
    have hr := P.ratio_bd hθ hη' ω
    have hr0 : 0 ≤ Real.exp (P.ℓ (p3Loc P.θ0 (Δ n) u) η ω) / Real.exp (P.ℓ P.θ0 P.η0 ω) := by positivity
    have ha := P.b1 _ hθ η hη' a ω
    have hb := P.b1 _ hθ η hη' b ω
    have h2 := P.b2 _ hθ η hη' a b ω
    have hma := P.m_bd a ω
    have hmb := P.m_bd b ω
    unfold m at hma hmb
    set A := P.Dℓ (p3Loc P.θ0 (Δ n) u) η ω (Pi.single a 1)
    set B := P.Dℓ (p3Loc P.θ0 (Δ n) u) η ω (Pi.single b 1)
    set D := P.D2ℓ a (p3Loc P.θ0 (Δ n) u) η ω (Pi.single b 1)
    set wa := wN (P.γ a) ‖ω‖
    set wb := wN (P.γ b) ‖ω‖
    have hAB : |A * B + D| ≤ (P.Cℓ + P.Cℓ ^ 2) * (wa * wb) := by
      calc |A * B + D| ≤ |A| * |B| + |D| := by rw [← abs_mul]; exact abs_add_le _ _
        _ ≤ (P.Cℓ * wa) * (P.Cℓ * wb) + P.Cℓ * (wa * wb) :=
            add_le_add (mul_le_mul ha hb (abs_nonneg _) (mul_nonneg hC (wN_nonneg _ _))) h2
        _ = _ := by ring
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hr0, abs_of_nonneg (hΔ n a), abs_of_nonneg (hΔ n b)]
    unfold Cb m
    calc _ ≤ Real.exp P.Kr * Δ n a * (Δ n b * ((P.Cℓ + P.Cℓ ^ 2) * (wa * wb))) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_right hr.2 (hΔ n a)) (mul_le_mul_of_nonneg_left hAB (hΔ n b))
            (mul_nonneg (hΔ n b) (abs_nonneg _)) (mul_nonneg (Real.exp_pos _).le (hΔ n a))
      _ = _ := by ring

/-- **The range bound (V2) of `P1SymbInputs`**: `1 + r_{u,η} ∈ [e^{-K_r}, e^{K_r}]` on `𝒰 × H`. -/
theorem range_bd (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → E) (Δ : ℕ → Fin q → ℝ) {𝒰 : ℕ → Set (Fin q → ℝ)} {H : Set N}
    (h𝒰 : ∀ n, ∀ u ∈ 𝒰 n, p3Loc P.θ0 (Δ n) u ∈ P.U) (hH : H ⊆ P.H') :
    ∀ n, ∀ u ∈ 𝒰 n, ∀ η ∈ H, ∀ ω,
      Real.exp (-P.Kr) ≤ 1 + (P.cov K x Δ).rE n u η ω ∧ 1 + (P.cov K x Δ).rE n u η ω ≤ Real.exp P.Kr := by
  intro n u hu η hη ω
  have := P.ratio_bd (h𝒰 n u hu) (hH hη) ω
  simp only [P1CovData.rE, cov, add_sub_cancel]
  exact this

/-- **η-regularity of the family's data** (`ass:score`(a): `|∂_η log f| ≤ Cw_{γ'}`, `|∂_η∂_a log f| ≤ Cw_aw_{γ'}`
on `U × H'`): `P1EtaReg` on `H'` with `w = wN γ'` and the envelopes `Mₐ = C_*Δₐm_a`, as soon as `C_* ≥ C_b`. -/
theorem etaReg (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → E) (Δ : ℕ → Fin q → ℝ) (hΔ : ∀ n a, 0 ≤ Δ n a) {Cs : ℝ}
    (hCs : P.Cb ≤ Cs) : P1EtaReg (P.cov K x Δ) (P.DrE Δ) (envP1 Δ P.m Cs) (wN P.γ') P.H' where
  convex := P.H'_convex
  mem := P.η0_mem
  bd := by
    have hC := P.Cℓ_nonneg
    refine ⟨Real.exp P.Kr * P.Cℓ, Eventually.of_forall fun n ω => ⟨?_, fun a => ?_⟩⟩
    · refine ⟨fun e => Real.exp (P.ℓ P.θ0 e ω) • P.Dηℓ P.θ0 e ω, fun e he => ⟨?_, ?_⟩⟩
      · have e1 : (fun e => (P.cov K x Δ).F n 0 e ω) = fun e => Real.exp (P.ℓ P.θ0 e ω) := by
          funext e; simp [cov, p3Loc_zero]
        rw [e1]; exact (P.dη P.θ0 P.θ0_mem e he ω).exp
      · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        have hr := (P.ratio_bd P.θ0_mem he ω).2
        rw [div_le_iff₀ (Real.exp_pos _)] at hr
        have hb := P.bη P.θ0 P.θ0_mem e he ω
        change _ ≤ _ * _ * Real.exp (P.ℓ P.θ0 P.η0 ω)
        calc Real.exp (P.ℓ P.θ0 e ω) * ‖P.Dηℓ P.θ0 e ω‖
            ≤ (Real.exp P.Kr * Real.exp (P.ℓ P.θ0 P.η0 ω)) * (P.Cℓ * wN P.γ' ‖ω‖) :=
              mul_le_mul hr hb (norm_nonneg _) (by positivity)
          _ = _ := by ring
    · refine ⟨fun e => (Real.exp (P.ℓ P.θ0 e ω) * (Real.exp (P.ℓ P.θ0 P.η0 ω))⁻¹) •
            (Δ n a • P.DηDℓ a P.θ0 e ω) + (Δ n a * P.Dℓ P.θ0 e ω (Pi.single a 1)) •
            ((Real.exp (P.ℓ P.θ0 P.η0 ω))⁻¹ • (Real.exp (P.ℓ P.θ0 e ω) • P.Dηℓ P.θ0 e ω)),
          fun e he => ⟨?_, ?_⟩⟩
      · have e1 : (fun e => P.DrE Δ n 0 e ω (Pi.single a 1)) = fun e =>
            Real.exp (P.ℓ P.θ0 e ω) * (Real.exp (P.ℓ P.θ0 P.η0 ω))⁻¹ *
              (Δ n a * P.Dℓ P.θ0 e ω (Pi.single a 1)) := by
          funext e; rw [P.DrE_single, p3Loc_zero, div_eq_mul_inv]
        rw [e1]
        exact (HasFDerivAt.mul_const (P.dη P.θ0 P.θ0_mem e he ω).exp _).mul
          ((P.dηd a P.θ0 P.θ0_mem e he ω).const_mul (Δ n a))
      · have hr := (P.ratio_bd P.θ0_mem he ω).2
        rw [div_eq_mul_inv] at hr
        have hX := P.bηd a P.θ0 P.θ0_mem e he ω
        have hY := P.b1 P.θ0 P.θ0_mem e he a ω
        have hZ := P.bη P.θ0 P.θ0_mem e he ω
        have hΔa := hΔ n a
        have hwa := wN_nonneg (P.γ a) ‖ω‖
        have hw' := wN_nonneg P.γ' ‖ω‖
        have hi := inv_pos.2 (Real.exp_pos (P.ℓ P.θ0 P.η0 ω))
        have he0 := Real.exp_pos (P.ℓ P.θ0 e ω)
        refine (norm_add_le _ _).trans ?_
        simp only [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hΔa, abs_of_pos he0, abs_of_pos hi]
        calc Real.exp (P.ℓ P.θ0 e ω) * (Real.exp (P.ℓ P.θ0 P.η0 ω))⁻¹ * (Δ n a * ‖P.DηDℓ a P.θ0 e ω‖) +
              Δ n a * |P.Dℓ P.θ0 e ω (Pi.single a 1)| *
                ((Real.exp (P.ℓ P.θ0 P.η0 ω))⁻¹ * (Real.exp (P.ℓ P.θ0 e ω) * ‖P.Dηℓ P.θ0 e ω‖))
            ≤ Real.exp P.Kr * (Δ n a * (P.Cℓ * (wN (P.γ a) ‖ω‖ * wN P.γ' ‖ω‖))) +
              Δ n a * (P.Cℓ * wN (P.γ a) ‖ω‖) * (Real.exp P.Kr * (P.Cℓ * wN P.γ' ‖ω‖)) := by
              refine add_le_add (mul_le_mul hr (mul_le_mul_of_nonneg_left hX hΔa)
                (mul_nonneg hΔa (norm_nonneg _)) (Real.exp_pos _).le)
                (mul_le_mul (mul_le_mul_of_nonneg_left hY hΔa) ?_ (by positivity)
                  (mul_nonneg hΔa (mul_nonneg hC hwa)))
              rw [← mul_assoc, mul_comm (Real.exp (P.ℓ P.θ0 P.η0 ω))⁻¹]
              exact mul_le_mul hr hZ (norm_nonneg _) (Real.exp_pos _).le
          _ = P.Cb * (Δ n a * wN (P.γ a) ‖ω‖) * wN P.γ' ‖ω‖ := by unfold Cb; ring
          _ ≤ Cs * (Δ n a * P.m a ω) * wN P.γ' ‖ω‖ :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCs (mul_nonneg hΔa hwa)) hw'

/-- **(N), `HN1seg (wN γ')`, for the family's data** at every `η ∈ H'`. -/
theorem hN1seg (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → E) (Δ : ℕ → Fin q → ℝ) (hΔ : ∀ n a, 0 ≤ Δ n a) {Cs : ℝ}
    (hCs : P.Cb ≤ Cs) {Wh : (P.cov K x Δ).Whitening} {D2rE} {η : N} (hη : η ∈ P.H') :
    ((P.cov K x Δ).l2Rep Wh (P.DrE Δ) D2rE (envP1 Δ P.m Cs)).HN1seg (wN P.γ') η :=
  hN1seg_of_etaReg (P.etaReg K x Δ hΔ hCs) hη

/-! #### The density bound and `P1SymbInputs` -/

lemma C0_pos : 0 < P.C0 := by
  have h := (P.lo 0).trans (P.hi 0)
  have hp : 0 < (1 + ‖(0 : E)‖) ^ (-P.s) := by positivity
  exact pos_of_mul_pos_left ((mul_pos P.c0_pos hp).trans_le h) hp.le

/-- The ratio bound `f₀(ω) ≤ (C/c)(1+|ζ|)^{2β₀}f₀(ω−ζ)` of `gd-lem:christ` from `ass:ellip` (Peetre). -/
lemma ratio0 (ω ζ : E) : Real.exp (P.ℓ P.θ0 P.η0 ω) ≤
    P.C0 / P.c0 * (1 + ‖ζ‖) ^ P.s * Real.exp (P.ℓ P.θ0 P.η0 (ω - ζ)) := by
  have hs : 0 ≤ P.s := (Nat.cast_nonneg d).trans P.s_gt.le
  have hp := GaussianLean.peetre_rpow ω (ω - ζ) hs
  rw [sub_sub_cancel] at hp
  have hlo := P.lo (ω - ζ)
  calc Real.exp (P.ℓ P.θ0 P.η0 ω) ≤ P.C0 * (1 + ‖ω‖) ^ (-P.s) := P.hi ω
    _ ≤ P.C0 * ((1 + ‖ζ‖) ^ P.s * (1 + ‖ω - ζ‖) ^ (-P.s)) :=
        mul_le_mul_of_nonneg_left hp P.C0_pos.le
    _ = P.C0 / P.c0 * (1 + ‖ζ‖) ^ P.s * (P.c0 * (1 + ‖ω - ζ‖) ^ (-P.s)) := by
        field_simp [P.c0_pos.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left hlo (by have := P.C0_pos; have := P.c0_pos; positivity)

/-- **`hdens`** (`k_{T_n}f₀ ≤ C₀`) for designs in a bounded set (`dens_of_christ`, `ass:ellip`). -/
theorem hdens [Nontrivial E] (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → E) (Δ : ℕ → Fin q → ℝ) {Dset : Set E}
    (hD : Bornology.IsBounded Dset) (hx : ∀ n, Function.Injective (x n)) (hxD : ∀ n j, x n j ∈ Dset) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ n ω, (P.cov K x Δ).DT n ω ≤ ENNReal.ofReal C₀ :=
  (P.cov K x Δ).dens_of_christ hD (P.C0 / P.c0) P.s (div_nonneg P.C0_pos.le P.c0_pos.le) P.ratio0
    (fun ω => by simp only [cov]; rw [P.even]) hx hxD

/-- **`P1SymbInputs` from the family** on `𝒰 × H` mapped into `U × H'` (`ass:score`(a)): `range`, `symb`, `m_bd`
derived; (N), (B) from the construction (`nuis_base_toRep`); kept: the balls `B_T ⊆ 𝒰ₙ`, `Δ ≥ 0`, `C_b ≤ C_*`,
`1 ≤ C_*` and the norming bound `L2` (`lem:gdhs`(d), `P1CovData.L2_of_gdhs`). -/
theorem symbInputs {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (M : Model Ω q N d) (K : ℕ → ℕ)
    (x : ∀ n, Fin (K n) → E) {Cs : ℝ} {𝒰 : ℕ → Set (Fin q → ℝ)} {H : Set N}
    (hΔ : ∀ n a, 0 ≤ M.Δ n a) (hCs1 : 1 ≤ Cs) (hCs : P.Cb ≤ Cs)
    (h𝒰 : ∀ n, ∀ u ∈ 𝒰 n, p3Loc P.θ0 (M.Δ n) u ∈ P.U) (hH : H ⊆ P.H')
    (hballs : ∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : Fin q → ℝ) T ⊆ 𝒰 n)
    (hL2 : ∃ C' : ℝ, ∀ᶠ n in atTop, ∀ a,
      ∫⁻ ω, ENNReal.ofReal ((M.Δ n a * P.m a ω) ^ 2) ∂(volume.withDensity ((P.cov K x M.Δ).DT n)) ≤
        ENNReal.ofReal C')
    (hnb : (HN1 M.R 𝒰 H ∧ HN2 M.R 𝒰 H) ∧ HB M.R H) :
    P1SymbInputs M (P.cov K x M.Δ) (P.DrE M.Δ) (P.D2rE M.Δ) P.m Cs 𝒰 H where
  balls := hballs
  range := ⟨Real.exp (-P.Kr), Real.exp P.Kr, Real.exp_pos _,
    Eventually.of_forall (P.range_bd K x M.Δ h𝒰 hH)⟩
  one_le_Cs := hCs1
  symb := ⟨P.Cb, P.Cb_nonneg, hCs, Eventually.of_forall (P.symb_bd M.Δ hΔ h𝒰 hH)⟩
  m_bd := P.m_bd
  Δ_nonneg := hΔ
  L2 := hL2
  nuis := hnb.1
  base := hnb.2

/-- (N), (B) atoms of `toRep … 𝒰 Hs` on smaller sets `𝒰₁ ⊆ 𝒰`, `H₁ ⊆ Hs` (as `nuis_base_toRep`). -/
lemma nuis_base_mono {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {M : Model Ω q N d} {C : P1CovData q N d}
    {Wh : C.Whitening} {DrE : ℕ → (Fin q → ℝ) → N → E → ((Fin q → ℝ) →L[ℝ] ℝ)}
    {D2rE : ℕ → Fin q → (Fin q → ℝ) → N → E → ((Fin q → ℝ) →L[ℝ] ℝ)} {m : Fin q → E → ℝ} {Cs : ℝ}
    {𝒰 𝒰₁ : ℕ → Set (Fin q → ℝ)} {Hs H₁ : Set N} {kl₁ kl₂ : ℕ → (Fin q → ℝ) → ℝ}
    (hR : M.R = C.toRep Wh DrE D2rE M.Δ m Cs 𝒰 Hs kl₁ kl₂) (h𝒰 : ∀ n, 𝒰₁ n ⊆ 𝒰 n) (hH : H₁ ⊆ Hs) :
    (HN1 M.R 𝒰₁ H₁ ∧ HN2 M.R 𝒰₁ H₁) ∧ HB M.R H₁ := by
  rw [hR]
  exact ⟨⟨⟨0, Eventually.of_forall fun n u hu η hη => ⟨h𝒰 n hu, hH hη⟩⟩,
    ⟨0, Eventually.of_forall fun n u hu η hη => ⟨h𝒰 n hu, hH hη⟩⟩⟩, fun η hη => hH hη⟩

end P1ScoreFamily


section Genlan

variable [Nontrivial (EuclideanSpace ℝ (Fin d))] (P : P1ScoreFamily q N d) {K : ℕ → ℕ}
  {x : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)} {hx : ∀ n, Function.Injective (x n)}
  (M : Model (fun n => EuclideanSpace ℝ (Fin (K n))) q N d)
  {Wh : (P.cov K x M.Δ).Whitening} {Cs : ℝ} {𝒰 : ℕ → Set (Fin q → ℝ)} {Hs : Set N}
  {kl₁ kl₂ : ℕ → (Fin q → ℝ) → ℝ}

/-- **`thm:genlan` for a parametric family satisfying the paper's Section 2 conditions** (`ass:ellip`,
`ass:score`(a), `P1ScoreFamily`) on a design in a bounded set: `genlan_P1L2_wN` with `F n u η = f_{θ₀+Δₙu,η}`, the
family-side inputs `hdr`, `hC2`, `hdom`, `hmm`, `hFη`, `hdens`, (N) `HN1seg` and the symbol part of `hmain`/`hglob`
(`P1SymbInputs`: `range`, `symb`, `m_bd`, (N)/(B) atoms) **derived**. Kept, model/design side: the representation
link `hR` (with `M.𝒰, M.𝒰θ ⊆ 𝒰`, `M.H' ⊆ Hs`), the parametrization stays in `U` (`h𝒰`, `h𝒰θ`), `M.H' ⊆ H'`, the
balls in `𝒰ₙ`, `𝒰θₙ`, `Δ ≥ 0`, `C_b ≤ C_*`, `1 ≤ C_*`, the norming bound `L2`, (P) of `ass:ident` (`hP`), and the
skeleton inputs. -/
theorem genlan_P1Score (hR : M.R = (P.cov K x M.Δ).toRep Wh (P.DrE M.Δ) (P.D2rE M.Δ) M.Δ P.m Cs 𝒰 Hs kl₁ kl₂)
    (hX : IsCovExper M.E ((P.cov K x M.Δ).toCovData hx (fun _ _ _ _ => Real.exp_pos _) (P.DrE M.Δ)))
    {Dset : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded Dset) (hxD : ∀ n j, x n j ∈ Dset)
    (hR𝒰 : ∀ n, M.𝒰 n ⊆ 𝒰 n ∧ M.𝒰θ n ⊆ 𝒰 n) (hRH : M.H' ⊆ Hs) (hH' : M.H' ⊆ P.H')
    (h𝒰 : ∀ n, ∀ u ∈ M.𝒰 n, p3Loc P.θ0 (M.Δ n) u ∈ P.U) (h𝒰θ : ∀ n, ∀ u ∈ M.𝒰θ n, p3Loc P.θ0 (M.Δ n) u ∈ P.U)
    (hballs : ∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : Fin q → ℝ) T ⊆ M.𝒰 n)
    (hballsθ : ∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : Fin q → ℝ) T ⊆ M.𝒰θ n)
    (hΔ0 : ∀ n a, 0 ≤ M.Δ n a) (hCs1 : 1 ≤ Cs) (hCs : P.Cb ≤ Cs)
    (hL2 : ∃ C' : ℝ, ∀ᶠ n in atTop, ∀ a,
      ∫⁻ ω, ENNReal.ofReal ((M.Δ n a * P.m a ω) ^ 2) ∂(volume.withDensity ((P.cov K x M.Δ).DT n)) ≤
        ENNReal.ofReal C')
    (hP : ∀ H H₁ : Set N, IdentAss M H → H ⊆ M.H' → H₁ ⊆ H → IsClosed H₁ → H₁.Nonempty → M.Ellip →
      M.ScoreA → Norming M → HypP M.Uθ M.𝒰θ H H₁ M.E.η₀)
    {H₂ Hc : Set N}
    (hF : FieldThm M.E M.R M.O M.Dense M.Equiv)
    (hΓ : GammaLink M) (hΔ : ∀ n a, M.Δ n a = 1 / √(M.I n a a)) (hpsd : ∀ n, (M.I n).PosSemidef)
    (hJ : ∀ a, Tendsto (fun n => M.Jm n a) atTop atTop) (hel : M.Ellip) (hsc : M.ScoreA) (hinfo : InfoAss M)
    (hHc : IsCompact Hc ∧ Convex ℝ Hc ∧ H₂ ⊆ Hc ∧ Hc ⊆ M.H') (hη₀ : M.E.η₀ ∈ H₂)
    (hFH : M.Ellip → M.ScoreA → M.Equiv H₂) :
    (LANAt M.E M.E.η₀ ∧ ScoreMoments M.E ∧ ScoreCLT M.E ∧
      LamAt M.E M.E.η₀) ∧
    (∀ η ∈ H₂, (∀ i j, Tendsto (fun n => M.E.Γ n η i j - M.E.Γ n M.E.η₀ i j) atTop (𝓝 0)) ∧
      ConvP (Pb M.E M.E.η₀) (fun n ω => ‖M.E.Z n η ω - M.E.Z n M.E.η₀ ω‖) ∧
      MutContig (Pb M.E M.E.η₀) (Pb M.E η)) ∧
    (M.Dense → M.O.indep ∧ M.O.expConv H₂) := by
  have hdens := P.hdens K x M.Δ hD hx hxD
  have hmain : ∀ Hc : Set N, IsCompact Hc → Convex ℝ Hc → M.E.η₀ ∈ Hc → Hc ⊆ M.H' → M.Ellip → M.ScoreA →
      Norming M → P1SymbInputs M (P.cov K x M.Δ) (P.DrE M.Δ) (P.D2rE M.Δ) P.m Cs M.𝒰 Hc :=
    fun Hc _ _ _ hHcH _ _ _ => P.symbInputs M K x hΔ0 hCs1 hCs h𝒰 (hHcH.trans hH') hballs hL2
      (P1ScoreFamily.nuis_base_mono hR (fun n => (hR𝒰 n).1) (hHcH.trans hRH))
  have hglob : ∀ H H₁ : Set N, IdentAss M H → H ⊆ M.H' → H₁ ⊆ H → IsClosed H₁ → H₁.Nonempty → M.Ellip →
      M.ScoreA → Norming M → HypP M.Uθ M.𝒰θ H H₁ M.E.η₀ ∧
        P1SymbInputs M (P.cov K x M.Δ) (P.DrE M.Δ) (P.D2rE M.Δ) P.m Cs M.𝒰θ H :=
    fun H H₁ h1 h2 h3 h4 h5 h6 h7 h8 => ⟨hP H H₁ h1 h2 h3 h4 h5 h6 h7 h8,
      P.symbInputs M K x hΔ0 hCs1 hCs h𝒰θ (h2.trans hH') hballsθ hL2
        (P1ScoreFamily.nuis_base_mono hR (fun n => (hR𝒰 n).2) (h2.trans hRH))⟩
  have hN : ∀ η ∈ Hc, ((P.cov K x M.Δ).l2Rep Wh (P.DrE M.Δ) (P.D2rE M.Δ) (envP1 M.Δ P.m Cs)).HN1seg
      (wN P.γ') η := fun η hη => P.hN1seg K x M.Δ hΔ0 hCs (hH' (hHc.2.2.2 hη))
  have hFη : ∀ η ∈ H₂, ∀ n, (P.cov K x M.Δ).F n 0 η = (P.cov K x M.Δ).F 0 0 η :=
    fun η _ n => P.hFη K x M.Δ η n
  exact genlan_P1L2_wN (C := P.cov K x M.Δ) (hx := hx) (hpos := fun _ _ _ _ => Real.exp_pos _)
    (DrE := P.DrE M.Δ) (D2rE := P.D2rE M.Δ) (Wh := Wh) (m := P.m) (Cs := Cs) M hR hX (P.hdr M.Δ) (P.hC2 K x M.Δ) hdens hmain hglob (P.hdom K x M.Δ)
    P.measurable_m P.γ'_gt hN hFη hF hΓ hΔ hpsd hJ hel hsc hinfo hHc hη₀ hFH

end Genlan

/-! ### A non-degenerate instance: a power-law (Matérn-type) family with a varying jet coefficient -/

section Instance

/-- The log-density of the instance: `log f_{θ,η}(ω) = θ₀ + θ₁w_{γ₁}(ω) + ηw_{γ'}(ω) − s log(1+|ω|)`, i.e.
`f_{θ,η}(ω) = e^{θ₀}(1+|ω|)^{-s}exp(θ₁w_{γ₁}(ω) + ηw_{γ'}(ω))`: leading term `τ = θ₀` (order 0), a jet coordinate
`θ₁` of order `γ₁`, a nuisance `η` of order `γ'`. -/
noncomputable def instℓ (s γ₁ γ' : ℝ) (θ : Fin 2 → ℝ) (η : ℝ) (ω : EuclideanSpace ℝ (Fin d)) : ℝ :=
  θ 0 + θ 1 * wN γ₁ ‖ω‖ + η * wN γ' ‖ω‖ - s * Real.log (1 + ‖ω‖)

/-- Its `θ`-gradient `e₀* + w_{γ₁}(ω)e₁*` (constant in `θ`). -/
noncomputable def instDℓ (γ₁ : ℝ) (ω : EuclideanSpace ℝ (Fin d)) : (Fin 2 → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0 +
    wN γ₁ ‖ω‖ • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1

lemma instDℓ_single (γ₁ : ℝ) (ω : EuclideanSpace ℝ (Fin d)) (a : Fin 2) :
    instDℓ γ₁ ω (Pi.single a 1) = if a = 0 then 1 else wN γ₁ ‖ω‖ := by
  fin_cases a <;> simp [instDℓ]

lemma measurable_wN (γ : ℝ) : Measurable fun ω : EuclideanSpace ℝ (Fin d) => wN γ ‖ω‖ := by
  unfold wN; fun_prop

/-- **The instance** (any `d`, `s > d`, `γ₁ ≥ 0`, `2γ' > d`; `θ₀ = 0`, `η₀ = 0`, `U`, `H'` the closed unit balls,
`C_ℓ = 1`). -/
noncomputable def instFamily (s γ₁ γ' : ℝ) (hs : (d : ℝ) < s) (hγ₁ : 0 ≤ γ₁) (hγ' : (d : ℝ) < 2 * γ') :
    P1ScoreFamily 2 ℝ d where
  ℓ := instℓ s γ₁ γ'
  Dℓ _ _ ω := instDℓ γ₁ ω
  D2ℓ _ _ _ _ := 0
  Dηℓ _ _ ω := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (wN γ' ‖ω‖)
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
    have e : (fun t : Fin 2 → ℝ => instℓ s γ₁ γ' t η ω) = fun t =>
        instDℓ γ₁ ω t + (η * wN γ' ‖ω‖ - s * Real.log (1 + ‖ω‖)) := by
      funext t; simp [instℓ, instDℓ]; ring
    rw [e]; exact (instDℓ γ₁ ω).hasFDerivAt.add_const _
  d2 a θ η ω := hasFDerivAt_const _ _
  dη θ _ η _ ω := by
    have e : (fun e : ℝ => instℓ s γ₁ γ' θ e ω) = fun e =>
        (θ 0 + θ 1 * wN γ₁ ‖ω‖ - s * Real.log (1 + ‖ω‖)) + e * wN γ' ‖ω‖ := by
      funext e; simp [instℓ]; ring
    rw [e]
    have := ((hasDerivAt_id η).mul_const (wN γ' ‖ω‖)).const_add
      (θ 0 + θ 1 * wN γ₁ ‖ω‖ - s * Real.log (1 + ‖ω‖))
    refine this.hasFDerivAt.congr_fderiv ?_
    ext; simp
  dηd a θ _ η _ ω := hasFDerivAt_const _ _
  meas θ η := by
    unfold instℓ
    exact ((measurable_const.add (measurable_const.mul (measurable_wN γ₁))).add
      (measurable_const.mul (measurable_wN γ'))).sub
      (measurable_const.mul (Real.measurable_log.comp (measurable_const.add measurable_norm)))
  measD θ η a := by
    simp only [instDℓ_single]
    split_ifs
    · exact measurable_const
    · exact measurable_wN γ₁
  even θ η ω := by simp [instℓ]
  c0 := 1
  C0 := 1
  c0_pos := one_pos
  lo ω := by
    have : Real.exp (instℓ s γ₁ γ' 0 0 ω) = (1 + ‖ω‖) ^ (-s) := by
      rw [Real.rpow_def_of_pos (by positivity)]; simp [instℓ]; ring_nf
    rw [this, one_mul]
  hi ω := by
    have : Real.exp (instℓ s γ₁ γ' 0 0 ω) = (1 + ‖ω‖) ^ (-s) := by
      rw [Real.rpow_def_of_pos (by positivity)]; simp [instℓ]; ring_nf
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
    rw [ContinuousLinearMap.norm_smulRight_apply, Real.norm_eq_abs, abs_of_nonneg (wN_nonneg _ _), one_mul]
    exact mul_le_of_le_one_left (wN_nonneg _ _) ContinuousLinearMap.norm_id_le
  bηd a θ _ η _ ω := by
    have : ‖(0 : ℝ →L[ℝ] ℝ)‖ = 0 := norm_zero
    refine this.le.trans ?_
    exact mul_nonneg zero_le_one (mul_nonneg (wN_nonneg _ _) (wN_nonneg _ _))
  locDom θ η := by
    refine ⟨1, one_pos, max (Real.exp (2 * (‖θ‖ + 1) + |η|)) 1, fun t ht ω => ⟨?_, fun a => ?_⟩⟩
    · have ht' : ‖t‖ ≤ ‖θ‖ + 1 := by
        have := norm_le_norm_add_norm_sub' t θ
        rw [Metric.mem_ball, dist_eq_norm] at ht; linarith
      have h0 : |t 0| ≤ ‖θ‖ + 1 := by
        have := norm_le_pi_norm t 0; rw [Real.norm_eq_abs] at this; linarith
      have h1 : |t 1| ≤ ‖θ‖ + 1 := by
        have := norm_le_pi_norm t 1; rw [Real.norm_eq_abs] at this; linarith
      have w1 := wN_nonneg γ₁ ‖ω‖
      have w1' := wN_le_one hγ₁ ‖ω‖
      have w2 := wN_nonneg γ' ‖ω‖
      have hγ'0 : 0 ≤ γ' := by have := (Nat.cast_nonneg d : (0 : ℝ) ≤ d); linarith
      have w2' := wN_le_one hγ'0 ‖ω‖
      have hb : t 0 + t 1 * wN γ₁ ‖ω‖ + η * wN γ' ‖ω‖ ≤ 2 * (‖θ‖ + 1) + |η| := by
        have a1 : t 1 * wN γ₁ ‖ω‖ ≤ |t 1| := by
          calc t 1 * wN γ₁ ‖ω‖ ≤ |t 1| * wN γ₁ ‖ω‖ := mul_le_mul_of_nonneg_right (le_abs_self _) w1
            _ ≤ |t 1| * 1 := mul_le_mul_of_nonneg_left w1' (abs_nonneg _)
            _ = |t 1| := mul_one _
        have a2 : η * wN γ' ‖ω‖ ≤ |η| := by
          calc η * wN γ' ‖ω‖ ≤ |η| * wN γ' ‖ω‖ := mul_le_mul_of_nonneg_right (le_abs_self _) w2
            _ ≤ |η| * 1 := mul_le_mul_of_nonneg_left w2' (abs_nonneg _)
            _ = |η| := mul_one _
        linarith [le_abs_self (t 0)]
      have e : Real.exp (instℓ s γ₁ γ' t η ω) = Real.exp (t 0 + t 1 * wN γ₁ ‖ω‖ + η * wN γ' ‖ω‖) *
          (1 + ‖ω‖) ^ (-s) := by
        rw [Real.rpow_def_of_pos (by positivity), ← Real.exp_add]; unfold instℓ; ring_nf
      rw [e]
      exact mul_le_mul_of_nonneg_right ((Real.exp_le_exp.2 hb).trans (le_max_left _ _)) (by positivity)
    · show |instDℓ γ₁ ω (Pi.single a 1)| ≤ _
      rw [instDℓ_single]
      refine le_trans ?_ (le_max_right _ _)
      split_ifs
      · simp
      · rw [abs_of_nonneg (wN_nonneg _ _)]; exact wN_le_one hγ₁ _

/-- The instance is non-degenerate: the jet coordinate `θ₁` changes the spectral density (at every `ω`, when
`γ₁`-envelope is positive), and so does the nuisance `η`. -/
lemma instFamily_nondeg (s γ₁ γ' : ℝ) (hs : (d : ℝ) < s) (hγ₁ : 0 ≤ γ₁) (hγ' : (d : ℝ) < 2 * γ')
    (ω : EuclideanSpace ℝ (Fin d)) :
    (instFamily s γ₁ γ' hs hγ₁ hγ').ℓ ![0, 1] 0 ω ≠ (instFamily s γ₁ γ' hs hγ₁ hγ').ℓ 0 0 ω ∧
      (instFamily s γ₁ γ' hs hγ₁ hγ').ℓ 0 1 ω ≠ (instFamily s γ₁ γ' hs hγ₁ hγ').ℓ 0 0 ω := by
  have h1 : 0 < wN γ₁ ‖ω‖ := Real.rpow_pos_of_pos (by positivity) _
  have h2 : 0 < wN γ' ‖ω‖ := Real.rpow_pos_of_pos (by positivity) _
  simp only [instFamily, instℓ]
  constructor <;> simp <;> [exact h1.ne'; exact h2.ne']

/-- A concrete witness in `d = 1`: `s = 2` (`β₀ = 1 > 1/2`), `γ₁ = 1/2`, `γ' = 1`. -/
noncomputable example : P1ScoreFamily 2 ℝ 1 :=
  instFamily 2 (1 / 2) 1 (by norm_num) (by norm_num) (by norm_num)

end Instance

end MLEJets.Bridge
