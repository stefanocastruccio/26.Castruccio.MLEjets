import MLEJets.Skeleton.Part3
import MLEJets.Bridge.ComposeLikThm
import AsymptoticStats.ArgmaxSet
import AsymptoticStats.ProbLimits

/-!
# `thm:lk-field`(iv): uniform convergence of the nuisance log-likelihood and consistency for the argmax set

Paper: `tool_lik.tex`, `thm:lk-field`(iv) and its proof. Under the hypotheses of `thm:lk-main`(d) with `Dₙ = 0`:
`sup_H |Lₙ - L| → 0` in probability, `L(η̂) ≥ sup_{H₁} L - o_P(1)`, and `dist(η̂, M) → 0` in (outer) probability, `M`
the set of maximizers of `L` on `H₁`; `η̂ → η̂_∞` if `M = {η̂_∞}` a.s. The proof uses `thm:lk-main`(d) only through
(d1) and (d3).

The general arguments are in `AsymptoticStats.ArgmaxSet` (`unifConv_and_argmax_of_expansion`): pointwise convergence
plus Lipschitz-in-probability ⇒ uniform convergence on the compact `H` (finite `δ`-net); (d3) and the tightness of `û`
⇒ `η̂` is a near maximizer of `Lₙ(0,·)` on `H₁`, hence of `L`; the `G_ε` argument ⇒ `infDist(η̂, M) → 0`.

## What the skeleton's (d1), (d3) supply, and what is added

* (d1): `P3LkMain.d1` (Part 3) / `LkRate` (Tools; `ûₙ = O_P(1)`, Step 2 of the proof of (d)). In Part 3, `û = O_P(1)`
  is derived from (d1) and the tightness of `Γₙ⁻¹Zₙ` (`hΓZ`, a consequence of (a) and (F4)).
* (d3), expansion part: `LkD3` (Tools, `UnifQuadApproxOn` on `H₁`); for Part 3 the same statement in Euclidean form,
  `P3LkD3Exp` (new named hypothesis; Part 3 has no (d3) field).
* (d3), Lipschitz part: **not in the skeleton** (it only has `LkNuisBdd`, `sup_H|Lₙ(0,·)| = O_P(1)`, which is too weak
  for the net argument). Added as the named hypotheses `LkNuisLip` (Tools) and `P3LkNuisLip` (Part 3):
  `η ↦ Lₙ(0,η)` is Lipschitz on `H` with an `O_P(1)` constant (`AsymptoticStats.LipInProb`), exactly the paper's
  "`η ↦ Lₙ(η)` is Lipschitz on `H` with an `O_P(1)` constant".
* The field `L`: the skeleton's `Lfield` is an arbitrary function; the conclusion `sup_H|Lₙ - Lfield| → 0` needs the
  version with continuous paths (the skeleton docstring of `P3LkField` says `Lfield` is "a version continuous in `η`").
  We assume it: measurable marginals and continuous paths on `H` (`FieldRegular`). The paper derives the existence of
  such a version from the same net argument; this is not formalized (the statement is about the given `Lfield`).
* (i): the pointwise convergence, `P3LkField.i` (proved elsewhere), taken as hypothesis.

## Main results

* `P3_lkField_iv`: the field `P3LkField.iv` from `P3LkField.i`, `P3LkMain.d1`, `P3LkD3Exp`, `P3LkNuisLip`, `hΓZ` and
  the regularity of `Lfield`; `P3LkField.of_iv_hyps` assembles `P3LkField` from `i`, `ii` and these.
* `P3_lkField_iv_singleton`: `η̂ₙ → η̂_∞` in probability when the argmax set is a.s. `{η̂_∞}`.
* `fieldThm_iv_concrete` (Tools form, `FieldThm.iv` with the opaque `Opq.etaConv` made concrete as `FieldEtaConv`):
  from (i), `LkD3`, `LkNuisLip`, `LkRate`, on one probability space carrying the data at every stage and the field.

No `sorry`, no `axiom`.
-/

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal

namespace MLEJets

open GaussianLean.Skeleton

open AsymptoticStats (ConvP BddP LipInProb argmaxSet unifConv_and_argmax_of_expansion
  tendsto_dist_of_argmaxSet_singleton)

/-! ### A tightness lemma -/

/-- If `Aₙ - Bₙ → 0` in measure and `Bₙ = O_P(1)` (`P3OP`), then `‖Aₙ‖ = O_P(1)` (`BddP`). -/
lemma fieldArgmax_bddP_of_tendstoInMeasure_sub {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {V : Type*} [NormedAddCommGroup V] {A B : ℕ → Ω → V}
    (hAB : TendstoInMeasure μ (fun n ω => A n ω - B n ω) atTop 0) (hB : P3OP μ B) :
    BddP (Ω := fun _ => Ω) (fun _ => μ) (fun n ω => ‖A n ω‖) := by
  intro γ hγ
  rcases eq_or_ne γ ⊤ with rfl | hγt
  · exact ⟨0, Eventually.of_forall fun _ => le_top⟩
  have hγ2 : 0 < γ / 2 := ENNReal.half_pos hγ.ne'
  obtain ⟨K, hK⟩ := hB (γ / 2).toReal (ENNReal.toReal_pos hγ2.ne' (ENNReal.div_ne_top hγt (by norm_num)))
  have h1 := ENNReal.tendsto_nhds_zero.1 ((tendstoInMeasure_iff_norm.1 hAB) 1 one_pos) _ hγ2
  refine ⟨K + 1, ?_⟩
  filter_upwards [hK, h1] with n hn h1n
  rw [ENNReal.ofReal_toReal (ENNReal.div_ne_top hγt (by norm_num))] at hn
  calc μ {ω | K + 1 < |‖A n ω‖|}
      ≤ μ ({ω | 1 ≤ ‖A n ω - B n ω - (0 : Ω → V) ω‖} ∪ {ω | K < ‖B n ω‖}) := by
        apply measure_mono
        intro ω hω
        simp only [mem_ofPred_eq, abs_norm, mem_union, Pi.zero_apply, sub_zero] at hω ⊢
        by_contra hc
        push Not at hc
        have h2 : ‖A n ω‖ ≤ ‖B n ω‖ + ‖A n ω - B n ω‖ := by
          have := norm_add_le (B n ω) (A n ω - B n ω)
          simpa using this
        linarith [hc.1, hc.2]
    _ ≤ γ / 2 + γ / 2 := (measure_union_le _ _).trans (add_le_add h1n hn)
    _ = γ := ENNReal.add_halves γ

/-! ### Part 3 form: the field `P3LkField.iv` -/

section P3

variable {q r : ℕ} (M : P3Model q r)

/-- **Named hypothesis: (d3), expansion part, for Part 3** (`thm:lk-main`(d3), restricted to `H₁`): under all the
hypotheses, `sup_{‖u‖≤T, η∈H₁}|Lₙ(u,η) - Lₙ(0,η) - (uᵀZₙ - ½uᵀΓₙu)| → 0` in `P₀`-(outer) probability for every
`T` (`Zₙ`, `Γₙ` at `η₀`; Euclidean `u`). The Part 3 analogue of `MLEJets.Bridge.LkD3`. -/
def P3LkD3Exp (nobs : ℕ → ℝ) : Prop :=
  ∀ (calU U : ℕ → Set (P3Vec q)) (H H1 : Set (P3Vec r)), M.AllHyp nobs calU U H H1 →
    ∀ T ε : ℝ, 0 < ε → Tendsto (fun n => M.QM M.η0 {ω | ∃ u : P3Vec q, ‖u‖ ≤ T ∧ ∃ η ∈ H1,
      ε ≤ |M.L n u η ω - M.L n 0 η ω -
        (inner ℝ u (M.Z n M.η0 ω) - (1 / 2) * P3qf (M.Γn n M.η0) u)|}) atTop (𝓝 0)

/-- **Named hypothesis: (d3), Lipschitz part, for Part 3** (`thm:lk-main`(d3): "`η ↦ Lₙ(η)` is Lipschitz on `H`
with an `O_P(1)` constant"): under all the hypotheses, for every `γ > 0` there is `K` with
`P₀(∃ η, η' ∈ H, K|η - η'| < |Lₙ(0,η) - Lₙ(0,η')|) ≤ γ` for large `n`. -/
def P3LkNuisLip (nobs : ℕ → ℝ) : Prop :=
  ∀ (calU U : ℕ → Set (P3Vec q)) (H H1 : Set (P3Vec r)), M.AllHyp nobs calU U H H1 →
    LipInProb (Ω := fun _ => M.Ω) (fun _ => M.QM M.η0) (fun n η ω => M.L n 0 η ω) H

/-- **Regularity of the field log-likelihood `Lfield` on `H`** (the "version with continuous paths" of
`thm:lk-field`(iv)): measurable marginals `Lfield η`, `η ∈ H`, and continuous paths on `H`. -/
def FieldRegular {Ω E : Type*} [MeasurableSpace Ω] [TopologicalSpace E] (Lfield : E → Ω → ℝ) (H : Set E) : Prop :=
  (∀ η ∈ H, Measurable (Lfield η)) ∧ ∀ ω, ContinuousOn (fun η => Lfield η ω) H

/-- **`thm:lk-field`(iv), Part 3 form (conditionally verified)**: the field `P3LkField.iv`, from
* `hi`: `thm:lk-field`(i) (`P3LkField.i`, pointwise `Lₙ(0,η) → Lfield(η)` in `P₀`-probability);
* `hmain`: `thm:lk-main`, used only through its field (d1);
* `hd3`, `hlip`: the expansion and Lipschitz parts of (d3) (`P3LkD3Exp`, `P3LkNuisLip`);
* `hΓZ`: `Γₙ⁻¹Zₙ = O_P(1)` (from (a) and (F4));
* `hreg`: `Lfield` has measurable marginals and continuous paths on `H` (the version of the paper).
Conclusion: `sup_H|Lₙ(0,·) - Lfield| → 0` and `infDist(η̂ₙ, argmax_{H₁} Lfield) → 0` in `P₀`-probability, for every
asymptotic maximizer `(ûₙ, η̂ₙ)` of `Lₙ` over `Uₙ × H₁`. -/
theorem P3_lkField_iv {nobs : ℕ → ℝ} {Lfield : P3Vec r → M.Ω → ℝ} {fieldEquiv : P3Vec r → Prop}
    (hi : ∀ η, fieldEquiv η →
      TendstoInMeasure (M.QM M.η0) (fun n ω => M.L n 0 η ω - Lfield η ω) atTop 0)
    (hmain : P3LkMain M nobs) (hd3 : P3LkD3Exp M nobs) (hlip : P3LkNuisLip M nobs)
    (hΓZ : P3OP (M.QM M.η0) (fun n ω => P3act (M.Γn n M.η0)⁻¹ (M.Z n M.η0 ω)))
    (hreg : ∀ (calU U : ℕ → Set (P3Vec q)) (H H1 : Set (P3Vec r)), M.AllHyp nobs calU U H H1 →
      FieldRegular Lfield H) :
    ∀ (calU U : ℕ → Set (P3Vec q)) (H H1 : Set (P3Vec r)), M.AllHyp nobs calU U H H1 →
    (∀ η ∈ H, fieldEquiv η) → ∀ (uh : ℕ → M.Ω → P3Vec q) (eh : ℕ → M.Ω → P3Vec r),
      M.IsAsMax M.L U H1 uh eh →
      (∀ ε > 0, Tendsto (fun n => M.QM M.η0 {ω | ∃ η ∈ H, ε ≤ |M.L n 0 η ω - Lfield η ω|}) atTop (𝓝 0)) ∧
      TendstoInMeasure (M.QM M.η0) (fun n ω => Metric.infDist (eh n ω)
        {η | η ∈ H1 ∧ ∀ η' ∈ H1, Lfield η' ω ≤ Lfield η ω}) atTop 0 := by
  intro calU U H H1 hAll hequiv uh eh hmax
  have hP := hAll.1
  have htight : BddP (Ω := fun _ => M.Ω) (fun _ => M.QM M.η0) (fun n ω => ‖uh n ω‖) :=
    fieldArgmax_bddP_of_tendstoInMeasure_sub (hmain.d1 calU U H H1 hAll uh eh hmax) hΓZ
  have hpt : ∀ η ∈ H, ConvP (Ω := fun _ => M.Ω) (fun _ => M.QM M.η0)
      (fun n ω => M.L n 0 η ω - Lfield η ω) := fun η hη =>
    (AsymptoticStats.convP_const_iff_tendstoInMeasure _ _).2 (hi η (hequiv η hη))
  obtain ⟨h1, h2⟩ := unifConv_and_argmax_of_expansion (μ := M.QM M.η0) (U := U)
    (Q := fun n u ω => inner ℝ u (M.Z n M.η0 ω) - (1 / 2) * P3qf (M.Γn n M.η0) u)
    hP.H_compact hP.H1_closed hP.H1_sub hpt (hlip calU U H H1 hAll) (hreg calU U H H1 hAll).1
    (hreg calU U H H1 hAll).2 (hd3 calU U H H1 hAll) htight hmax
  refine ⟨h1, ?_⟩
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  simpa only [Pi.zero_apply, sub_zero, Real.norm_eq_abs, abs_of_nonneg infDist_nonneg, argmaxSet] using h2 ε hε

/-- **`P3LkField` with (iv) derived**: the named hypothesis `P3LkField` follows from its fields (i), (ii) and the
hypotheses of `P3_lkField_iv`. -/
theorem P3LkField.of_iv_hyps {nobs : ℕ → ℝ} {FD : (M.Ω → ℝ) → Prop} {Lfield : P3Vec r → M.Ω → ℝ}
    {fieldEquiv : P3Vec r → Prop}
    (hi : ∀ η, fieldEquiv η →
      TendstoInMeasure (M.QM M.η0) (fun n ω => M.L n 0 η ω - Lfield η ω) atTop 0)
    (hii : M.Local nobs → ∀ (u : P3Vec q) (t : ℝ) (V : M.Ω → ℝ), FD V → (∃ B, ∀ ω, |V ω| ≤ B) →
      Tendsto (fun n => (∫ ω, Complex.exp (Complex.I * t * inner ℝ u (M.Z n M.η0 ω)) * V ω ∂(M.QM M.η0)) -
        Complex.exp (-(t ^ 2 / 2 * P3qf (M.Γn n M.η0) u)) * ∫ ω, (V ω : ℂ) ∂(M.QM M.η0)) atTop (𝓝 0))
    (hmain : P3LkMain M nobs) (hd3 : P3LkD3Exp M nobs) (hlip : P3LkNuisLip M nobs)
    (hΓZ : P3OP (M.QM M.η0) (fun n ω => P3act (M.Γn n M.η0)⁻¹ (M.Z n M.η0 ω)))
    (hreg : ∀ (calU U : ℕ → Set (P3Vec q)) (H H1 : Set (P3Vec r)), M.AllHyp nobs calU U H H1 →
      FieldRegular Lfield H) :
    P3LkField M nobs FD Lfield fieldEquiv :=
  ⟨hi, hii, P3_lkField_iv M hi hmain hd3 hlip hΓZ hreg⟩

/-- **Singleton argmax (Part 3)**: under the hypotheses of `P3_lkField_iv`, if the set of maximizers of `Lfield` on
`H₁` is almost surely `{η̂_∞}`, then `η̂ₙ → η̂_∞` in `P₀`-probability. -/
theorem P3_lkField_iv_singleton {nobs : ℕ → ℝ} {Lfield : P3Vec r → M.Ω → ℝ} {fieldEquiv : P3Vec r → Prop}
    (hi : ∀ η, fieldEquiv η →
      TendstoInMeasure (M.QM M.η0) (fun n ω => M.L n 0 η ω - Lfield η ω) atTop 0)
    (hmain : P3LkMain M nobs) (hd3 : P3LkD3Exp M nobs) (hlip : P3LkNuisLip M nobs)
    (hΓZ : P3OP (M.QM M.η0) (fun n ω => P3act (M.Γn n M.η0)⁻¹ (M.Z n M.η0 ω)))
    (hreg : ∀ (calU U : ℕ → Set (P3Vec q)) (H H1 : Set (P3Vec r)), M.AllHyp nobs calU U H H1 →
      FieldRegular Lfield H)
    {calU U : ℕ → Set (P3Vec q)} {H H1 : Set (P3Vec r)} (hAll : M.AllHyp nobs calU U H H1)
    (hequiv : ∀ η ∈ H, fieldEquiv η) {uh : ℕ → M.Ω → P3Vec q} {eh : ℕ → M.Ω → P3Vec r}
    (hmax : M.IsAsMax M.L U H1 uh eh) {etaInf : M.Ω → P3Vec r}
    (hsing : ∀ᵐ ω ∂(M.QM M.η0), {η | η ∈ H1 ∧ ∀ η' ∈ H1, Lfield η' ω ≤ Lfield η ω} = {etaInf ω}) :
    TendstoInMeasure (M.QM M.η0) eh atTop etaInf := by
  have h := (P3_lkField_iv M hi hmain hd3 hlip hΓZ hreg calU U H H1 hAll hequiv uh eh hmax).2
  rw [tendstoInMeasure_iff_dist] at h ⊢
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h ε hε) (fun _ => bot_le)
    fun n => measure_mono_ae ?_
  filter_upwards [hsing] with ω hω hmem
  change ε ≤ dist (eh n ω) (etaInf ω) at hmem
  change ε ≤ dist (Metric.infDist (eh n ω) _) (0 : ℝ)
  rw [hω, infDist_singleton, Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg]
  exact hmem

end P3

/-! ### Tools form: `FieldThm.iv` with a concrete `etaConv` -/

section Tools

open GaussianLean.Skeleton.LK MLEJets.Bridge

variable {Ω₀ : Type*} [MeasurableSpace Ω₀] {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ}

/-- **Named hypothesis: (d3), Lipschitz part** (`thm:lk-main`(d3)): under all the hypotheses, `η ↦ Lₙ(0,η)` is
Lipschitz on `H` with an `O_P(1)` constant under `P₀`. (The skeleton's `LkNuisBdd`, `sup_H|Lₙ(0,·)| = O_P(1)`, is the
other half of the nuisance part of (d3).) -/
def LkNuisLip {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (E : Exper Ω q N) (R : Rep q N d) : Prop :=
  ∀ (U 𝒰 : ℕ → Set (Fin q → ℝ)) (H H₁ : Set N), AllHyp E R U 𝒰 H H₁ →
    LipInProb (Pb E E.η₀) (fun n η ω => E.L n 0 η ω) H

/-- The concrete conclusion of `thm:lk-field`(iv) for a selection `S = (ûₙ, η̂ₙ)` (a concrete instance of the opaque
`Opq.etaConv`): on the probability space `(Ω₀, μ)` carrying the data and the field, `infDist(η̂ₙ, M) → 0` in outer
probability, `M(ω)` the set of maximizers of `Lfield(·, ω)` on `H₁`. -/
def FieldEtaConv (μ : Measure Ω₀) (Lfield : N → Ω₀ → ℝ) (H₁ : Set N)
    (S : ℕ → Ω₀ → (Fin q → ℝ) × N) : Prop :=
  AsymptoticStats.ConvP (Ω := fun _ => Ω₀) (fun _ => μ) (fun n ω => infDist (S n ω).2 (argmaxSet Lfield H₁ ω))

/-- **`thm:lk-field`(iv), Tools form (conditionally verified)**. The experiment `E` is realized on one space `Ω₀` with
`P₀ = Pb E E.η₀ n = μ` for every `n` (the data sequence and the field on `D` on one probability space, as in the
paper). From
* `hi`: `thm:lk-field`(i), `Lₙ(0,η) → Lfield(η)` in probability for `η ∈ H` when `equiv H`;
* `hd3`: (d3), expansion part (`LkD3`); `hlip`: (d3), Lipschitz part (`LkNuisLip`);
* `hrate`: `ûₙ = O_P(1)` for maximizer selections (`LkRate`, Step 2 of the proof of (d));
* `hreg`: `Lfield` has measurable marginals and continuous paths on `H`;
for every selection `S` of maximizers of `Lₙ` over `Uₙ × H₁`: `sup_H|Lₙ(0,·) - Lfield| → 0` and
`FieldEtaConv μ Lfield H₁ S`. -/
theorem fieldThm_iv_concrete {E : Exper (fun _ => Ω₀) q N} {R : Rep q N d} {μ : Measure Ω₀}
    [IsFiniteMeasure μ] (hPμ : ∀ n, Pb E E.η₀ n = μ) {Lfield : N → Ω₀ → ℝ} {equiv : Set N → Prop}
    (hi : ∀ H : Set N, equiv H → ∀ η ∈ H,
      AsymptoticStats.ConvP (Ω := fun _ => Ω₀) (fun _ => μ) (fun n ω => E.L n 0 η ω - Lfield η ω))
    (hd3 : LkD3 E R) (hlip : LkNuisLip E R) (hrate : LkRate E R)
    (hreg : ∀ (U 𝒰 : ℕ → Set (Fin q → ℝ)) (H H₁ : Set N), AllHyp E R U 𝒰 H H₁ → FieldRegular Lfield H) :
    ∀ (U 𝒰 : ℕ → Set (Fin q → ℝ)) (H H₁ : Set N), equiv H → AllHyp E R U 𝒰 H H₁ →
      ∀ S : ℕ → Ω₀ → (Fin q → ℝ) × N, MaxSel E.L (Pb E E.η₀) U H₁ S →
        (∀ ε > (0 : ℝ), Tendsto (fun n => μ {ω | ∃ η ∈ H, ε ≤ |E.L n 0 η ω - Lfield η ω|}) atTop (𝓝 0)) ∧
        FieldEtaConv μ Lfield H₁ S := by
  intro U 𝒰 H H₁ hequiv hAll S hS
  have hPf : Pb E E.η₀ = fun _ => μ := funext hPμ
  obtain ⟨-, -, -, -, hHc, -, -, -, hH₁H, hH₁c, -⟩ := hAll.1
  have hDA : DAdm (fun (_ : ℕ) (_ : Fin q → ℝ) (_ : N) => (0 : ℝ)) U H :=
    ⟨⟨0, fun _ _ _ _ _ => by simp⟩, fun T ε hε => Eventually.of_forall fun n u v _ _ η _ => by
      simp only [sub_self, abs_zero]; positivity⟩
  have hS0 : MaxSel (fun n u η ω => E.L n u η ω + (fun (_ : ℕ) (_ : Fin q → ℝ) (_ : N) => (0 : ℝ)) n u η)
      (Pb E E.η₀) U H₁ S := by simpa only [add_zero] using hS
  have htight := hrate U 𝒰 H H₁ hAll _ hDA S hS0
  have hd3' := hd3 U 𝒰 H H₁ hAll
  have hlip' := hlip U 𝒰 H H₁ hAll
  rw [hPf] at htight hd3' hlip' hS
  obtain ⟨h1, h2⟩ := unifConv_and_argmax_of_expansion (μ := μ) (Ln := E.L) (U := U)
    (Q := fun n u ω => AsymptoticStats.quadCrit (E.Γ n E.η₀) (E.Z n E.η₀ ω) u)
    (uh := fun n ω => (S n ω).1) (eh := fun n ω => (S n ω).2)
    hHc hH₁c hH₁H (hi H hequiv) hlip' (hreg U 𝒰 H H₁ hAll).1 (hreg U 𝒰 H H₁ hAll).2 hd3' htight hS
  refine ⟨h1, ?_⟩
  show AsymptoticStats.ConvP _ _
  intro ε hε
  simpa only [abs_of_nonneg infDist_nonneg] using h2 ε hε

end Tools

end MLEJets
