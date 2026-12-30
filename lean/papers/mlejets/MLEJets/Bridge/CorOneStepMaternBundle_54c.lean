import MLEJets.Bridge.CorMaternBundle_54a
import MLEJets.GridTaper.ClosedformAnyRef_54c
import MLEJets.Bridge.RawCoordinates_54c

/-!
# `cor:onestepmatern`: bundle with the `1/eff(χ)` sentence for any reference range

Review 54a, defect D-A: the `1/eff(χ)` clauses of `cor_onestepmatern_paper_54a` (`closedform_a1_ev_53z`, `ν` known;
`closedform_a1_d4_unknown_{ev,log}_54a`, `ν` unknown) lived on `MaternParams`, whose reference range lies below every
admissible truth (`α_r < α₀`). **`cor_onestepmatern_paper_54c`** replaces them by the any-reference versions on the
general-reference companion models (`ClosedformAnyRef_54c.lean`) and adds the raw-coordinate lemmas
(`RawCoordinates_54c.lean`).

## Clause → declaration map (supp. `part3.tex` l.871–874, `cor:onestepmatern`)

"Let `d = 4` and let `α̂²` be the one-step estimator from the spectral moment estimator, with `ν` known, or with `ν`
unknown and the gridded ratio pilot of [C2026, Theorem 5(b)]. Then `√log(1/h)(α̂² − α²) ⇒ N(0, 16π²/(|D|β²))`."

* (a), `ν` known — conjunct 1, `OneStepMaternR53z.range_onestep_d4_alpha2_scalar_53z`: model `RangeParams 4`, pilot
  `rangePilot_52n` (`α̃² = a_r − μ̂₁/(βμ̂₀)`, any `a_r > 0`), `Î` exact or Whittle.
* (a), `ν` unknown — conjunct 2, `MaternBoxR54a.matern_d4_companion5b_alpha2_scalar_box_54a`: truth `matX0 τ₀ a₀ β₀`,
  guard a box fixed before the truth, pilot the clamped raw companion estimate
  `centPilotRaw5bFB_52r … (mB1 a_r b₀) (mB1 a_r) η (d/2) hi b₀ (rawLinkD4_52r a_r β₀ h)` (any `a_r > 0`), `Î` exact or
  any admissible stage statistic.

"The asymptotic variance of the spectral moment estimator is larger by the factor `1/eff(χ)`."

* (b), `ν` known — conjuncts 3–4, **`AnyRefR54c.closedform_a1_ev_anyref_54c`** (CLT
  `√D_{N,11}(α̃² − α₀²) ⇒ N(0, κ_χ/β²)`, `0 < eff(χ) < 1`, var/bound `→ 1/eff(χ)` and bound/var `→ eff(χ)` for the bound
  `16π²/(|D|β²log(1/h))` and for the exact ML bound `Δ_{h,11}²` of the clause-(a) model) and
  **`AnyRefR54c.closedform_a1_log_anyref_54c`** (`√log(1/h)(α̃² − α₀²) ⇒ N(0, 16π²/(|D|β²eff(χ)))`). Same model
  (`RangeParams 4`), design (`desR_52n`, any `a_r > 0`) and estimator (`pilotR_52n`) as conjunct 1.
* (b), `ν` unknown — conjuncts 5–6, **`AnyRefR54c.closedform_a1_d4_unknown_anyref_ev_54c`** and
  **`AnyRefR54c.closedform_a1_d4_unknown_anyref_log_54c`**: same statements for the truth `matX0 τ₀ a₀ β₀`, the grid
  `h, N, m` of conjunct 2, the design `gridDes … (mB1 a_r b₀)`, any `a_r > 0`, and **the same clamped pilot**
  `x = gnStep(clampB(d/2, hi, b₀, ratioPilot_η))` with the same `b₀`, `hi`, `η` (`α̃² = (rawD4_52r a_r x).2.1 0`).
* Link (a) ↔ (b), conjunct 7, `RawR54c.pilot_raw_d4_range_54c`: the clause-(a) pilot read in raw coordinates has range
  coordinate exactly the clause-(b) statistic (m-C). Conjunct 8, `RawR54c.hasLaw_stage_centU_54c`: on the probability
  space `P_{ϑ₀,η₀}` of conjunct 2 the stage data `ω n` have the law `N(0, (gridDes …).S f n)` assumed by conjuncts 5–6
  (so (b) applies there with `ξₙ(ω) = ω n`). The `|D|` of every clause is `(volume (closure D)).toReal`, with
  `volume (frontier D) = 0` assumed in (b) as in (a) (m-B).
* Every ingredient of (b) is a free choice: `a_r > 0` (no order relation with `α₀²`, review D-A), the taper (smooth,
  compactly supported in `D`, nonzero somewhere), `η` in the Theorem 5(b) window, `b₀ ∈ (d/2, hi)`, `hi > β₀`.
  The identity `α₀² = a_r − μ₁/(βμ₀)` is `range_eq_muD4_52k` (either sign of `α₀² − a_r`).

"[The step] may be computed in the raw coordinates" (l.833–835; review m-F):

* conjunct 9, `RawR54c.guard_raw_54c`: the guard test is the raw test "raw statistic `∈ U`";
* conjunct 10, `RawR54c.onestep_exact_raw_54c`: with the exact information the centred one step equals the raw
  Fisher-scoring step `raw pilot + I_raw⁻¹∇ℓ_raw` (chain rules `score_chain_54c`, `info_chain_54c`, equivariance
  `fisher_step_reparam_54c`, under the factorisation of the log-likelihood through the raw coordinates).

This file sets `autoImplicit false`. No `sorry`, no `axiom`.
-/

noncomputable section
set_option autoImplicit false

namespace MLEJets.Bridge.OneStepMaternR54c

universe u v

/-- **`cor:onestepmatern`, bundled**: (a) `ν` known and `ν` unknown (as); (b) the
`1/eff(χ)` sentence with `ν` known and `ν` unknown for **any** reference range `a_r > 0`, on the models, grids and
pilots of (a); the link lemmas (same pilot, same probability space); the raw-coordinate guard and exact-information
step. -/
theorem cor_onestepmatern_paper_54c :
    type_of% @MLEJets.Bridge.OneStepMaternR53z.range_onestep_d4_alpha2_scalar_53z ∧
    type_of% @MLEJets.Bridge.MaternBoxR54a.matern_d4_companion5b_alpha2_scalar_box_54a ∧
    type_of% @MLEJets.Bridge.AnyRefR54c.closedform_a1_ev_anyref_54c.{u, v} ∧
    type_of% @MLEJets.Bridge.AnyRefR54c.closedform_a1_log_anyref_54c.{u, v} ∧
    type_of% @MLEJets.Bridge.AnyRefR54c.closedform_a1_d4_unknown_anyref_ev_54c ∧
    type_of% @MLEJets.Bridge.AnyRefR54c.closedform_a1_d4_unknown_anyref_log_54c ∧
    type_of% @MLEJets.Bridge.RawR54c.pilot_raw_d4_range_54c ∧
    type_of% @MLEJets.Bridge.RawR54c.hasLaw_stage_centU_54c ∧
    type_of% @MLEJets.Bridge.RawR54c.guard_raw_54c ∧
    type_of% @MLEJets.Bridge.RawR54c.onestep_exact_raw_54c :=
  ⟨@MLEJets.Bridge.OneStepMaternR53z.range_onestep_d4_alpha2_scalar_53z,
    @MLEJets.Bridge.MaternBoxR54a.matern_d4_companion5b_alpha2_scalar_box_54a,
    @MLEJets.Bridge.AnyRefR54c.closedform_a1_ev_anyref_54c.{u, v},
    @MLEJets.Bridge.AnyRefR54c.closedform_a1_log_anyref_54c.{u, v},
    @MLEJets.Bridge.AnyRefR54c.closedform_a1_d4_unknown_anyref_ev_54c,
    @MLEJets.Bridge.AnyRefR54c.closedform_a1_d4_unknown_anyref_log_54c,
    @MLEJets.Bridge.RawR54c.pilot_raw_d4_range_54c,
    @MLEJets.Bridge.RawR54c.hasLaw_stage_centU_54c,
    @MLEJets.Bridge.RawR54c.guard_raw_54c,
    @MLEJets.Bridge.RawR54c.onestep_exact_raw_54c⟩

end MLEJets.Bridge.OneStepMaternR54c
