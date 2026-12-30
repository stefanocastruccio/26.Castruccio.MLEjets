import MLEJets.Bridge.CorOneStepMaternScalar_53z
import MLEJets.GridTaper.ClosedformA1Ev_53z

/-!
# `cor:onestepmatern` (supp. part 3), bundled (review 53z, defects M1, M2)

* (a), `ν` known: `range_onestep_d4_alpha2_scalar_53z` — `√log(1/h)(α̂² − α₀²) ⇒ N(0, 16π²/(|D̄|β²))` for the one
  step from the spectral-moment pilot (exact or Whittle information, any admissible taper `χ ≢ 0`).
* (a), `ν` unknown: `matern_d4_companion5b_alpha2_scalar_53z` — the same limit (`β = β₀`) for the one step from the
  raw Theorem 5(b) ratio pilot (any admissible stage-statistic `Î`, or the exact information).
* (b), `ν` known: `closedform_a1_ev_53z` — the spectral-moment estimator `α̃²` has
  `√D_{N,11}(α̃² − α₀²) ⇒ N(0, κ_χ/β²)` and its variance over the ML bound tends to `1/eff(χ)`, `0 < eff(χ) < 1`,
  for every taper with `χ(x₀) ≠ 0` at some `x₀` (no `0 ∈ D`).

Scope of (b): the paper's sentence "The asymptotic variance of the spectral moment estimator is larger by the factor
`1/eff(χ)`" is formalised for `ν` known only. For `ν` unknown no CLT/variance statement for the spectral-moment `α̃²`
with `β̃` plugged in is proved (see the hand-off note); the paper is not changed.

No `sorry`, no `axiom`.
-/

set_option autoImplicit false

namespace MLEJets.Bridge.OneStepMaternR53z

universe u v

/-- **`cor:onestepmatern`, bundled**: (a) with `ν` known, (a) with `ν` unknown, (b) with `ν` known
(taper nonzero somewhere). -/
theorem cor_onestepmatern_paper_53z :
    type_of% @range_onestep_d4_alpha2_scalar_53z ∧
    type_of% @matern_d4_companion5b_alpha2_scalar_53z ∧
    type_of% @MLEJets.Bridge.MaternGrid.MaternParams.closedform_a1_ev_53z.{u, v} :=
  ⟨@range_onestep_d4_alpha2_scalar_53z, @matern_d4_companion5b_alpha2_scalar_53z,
    @MLEJets.Bridge.MaternGrid.MaternParams.closedform_a1_ev_53z.{u, v}⟩

end MLEJets.Bridge.OneStepMaternR53z
