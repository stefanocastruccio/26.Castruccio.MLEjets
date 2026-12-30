import AsymptoticStats.Basic
import AsymptoticStats.Rates.StochasticOrder

/-!
# `ConvP`/`BddP` versus `TendstoInProb`/`IsLittleOP`/`IsBigOP`

`AsymptoticStats.Basic` defines `o_P(1)` and `O_P(1)` for real sequences along `atTop` (`ConvP`, `BddP`);
`AsymptoticStats.Rates.StochasticOrder` defines `o_P(rₙ)`, `O_P(rₙ)` and convergence in probability for random
elements of any seminormed group along any filter (`IsLittleOP`, `IsBigOP`, `TendstoInProb`). At rate `1` along `atTop`
the two coincide, and results transfer through the equivalences below:

* `convP_iff_tendstoInProb`, `convP_iff_isLittleOP`, `convP_sub_iff_tendstoInProb`: `Xₙ = o_P(1)` in either sense;
* `bddP_iff_isBigOP`: `Xₙ = O_P(1)` in either sense;
* `convP_norm_iff_tendstoInProb`, `bddP_norm_iff_isBigOP`: the same for `‖Xₙ‖`, `Xₙ` in a seminormed group.
-/

open MeasureTheory Filter
open scoped Topology

namespace AsymptoticStats

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}

/-- `ConvP` is `TendstoInProb … 0` along `atTop`. -/
theorem convP_iff_tendstoInProb {X : ∀ n, Ω n → ℝ} : ConvP P X ↔ TendstoInProb P atTop X 0 := by
  simp only [ConvP, TendstoInProb, sub_zero, Real.norm_eq_abs]

/-- `ConvP` is `IsLittleOP` at rate `1` along `atTop`. -/
theorem convP_iff_isLittleOP {X : ∀ n, Ω n → ℝ} : ConvP P X ↔ IsLittleOP P atTop X 1 :=
  convP_iff_tendstoInProb.trans tendstoInProb_zero_iff

/-- `Xₙ - c = o_P(1)` iff `Xₙ → c` in probability. -/
theorem convP_sub_iff_tendstoInProb {X : ∀ n, Ω n → ℝ} {c : ℝ} :
    ConvP P (fun n ω => X n ω - c) ↔ TendstoInProb P atTop X c := by
  simp only [ConvP, TendstoInProb, Real.norm_eq_abs]

/-- `BddP` is `IsBigOP` at rate `1` along `atTop`. -/
theorem bddP_iff_isBigOP {X : ∀ n, Ω n → ℝ} : BddP P X ↔ IsBigOP P atTop X 1 := by
  simp only [BddP, IsBigOP, Pi.one_apply, norm_one, mul_one, Real.norm_eq_abs]

variable {E : Type*} [SeminormedAddCommGroup E]

/-- `‖Xₙ‖ = o_P(1)` iff `Xₙ → 0` in probability. -/
theorem convP_norm_iff_tendstoInProb {X : ∀ n, Ω n → E} :
    ConvP P (fun n ω => ‖X n ω‖) ↔ TendstoInProb P atTop X 0 := by
  simp only [ConvP, TendstoInProb, sub_zero, abs_norm]

/-- `‖Xₙ‖ = O_P(1)` iff `Xₙ = O_P(1)`. -/
theorem bddP_norm_iff_isBigOP {X : ∀ n, Ω n → E} :
    BddP P (fun n ω => ‖X n ω‖) ↔ IsBigOP P atTop X 1 := by
  simp only [BddP, IsBigOP, Pi.one_apply, norm_one, mul_one, abs_norm]

end AsymptoticStats
